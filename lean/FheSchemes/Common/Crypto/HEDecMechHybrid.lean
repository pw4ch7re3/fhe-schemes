/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Crypto.HEDecMech
import FheSchemes.Common.Crypto.HEHybrid

/-!
# `G₁` of [LMSS22] reduced to single-challenge IND-CPA

[LMSS22, proof of Theorem 2]: in `G₁` the decryption oracle answers `M_c(m₀)`, which the
adversary can simulate itself, so `G₁` is an IND-CPA game ([LMSS22, Definition 13]).
`HEDecMech.adv_ideal_eq` gives the simulated adversary `A.sim`, which makes no `D` query.
Here we count `E` queries through the simulation and apply the hybrid argument of
`HEHybrid`: the `G₁` advantage of an adversary making at most `n` queries to `E` (and any
number to `D`) is at most the sum of `n` single-challenge IND-CPA advantages of the
underlying `(KeyGen, Enc)` with public `(pk, ek)`.
-/

namespace FheSchemes

open PMF

variable {PK SK EK M C G : Type*}

/-- **Definition.** At most `n` queries to `E` on every path (`D` queries allowed). -/
def EncBoundD : ℕ → Query M C G → Prop
  | _, .guess _ => True
  | 0, .enc _ _ _ => False
  | n + 1, .enc _ _ k => ∀ c, EncBoundD n (k c)
  | n, .eval _ _ k => ∀ c, EncBoundD n (k c)
  | n, .dec _ k => ∀ r, EncBoundD n (k r)
  | n, .sample _ k => ∀ m, EncBoundD n (k m)

/-- The simulator of [LMSS22] makes no `D` query and no extra `E` query. -/
theorem encBound_sim (E : HEScheme PK SK EK M C G) (mech : C → M → PMF M) :
    ∀ (n : ℕ) (Q : Query M C G) (S : List (M × M × C)), EncBoundD n Q →
      EncBound n (sim E mech S Q)
  | _, .guess _, _, _ => by simp [sim, EncBound]
  | 0, .enc _ _ _, _, h => h.elim
  | n + 1, .enc _ _ k, S, h => fun c => encBound_sim E mech n (k c) _ (h c)
  | n, .eval g J k, S, h => by
      simp only [sim]
      split
      · cases n <;> exact fun _ => encBound_sim E mech _ (k none) S (h none)
      · cases n <;> rintro (_ | c)
        all_goals first
          | exact encBound_sim E mech _ (k none) S (h none)
          | exact encBound_sim E mech _ (k (some c)) _ (h (some c))
  | n, .dec j k, S, h => by
      simp only [sim]
      split
      · split
        · cases n <;> exact fun m => encBound_sim E mech _ (k (some m)) S (h (some m))
        · cases n <;> exact encBound_sim E mech _ (k none) S (h none)
      · cases n <;> exact encBound_sim E mech _ (k none) S (h none)
  | n, .sample _ k, S, h => by
      cases n <;> exact fun m => encBound_sim E mech _ (k m) S (h m)

/-- **Theorem** ([LMSS22, proof of Theorem 2], `G₁` is IND-CPA). If every strategy of `A`
makes at most `n` queries to `E`, its advantage in `G₁` is at most
`Σ_{i<n} cpaAdv(hybAdversary (A.sim) i)`, a sum of `n` single-challenge IND-CPA advantages of
`(KeyGen, Enc)`. -/
theorem adv_ideal_le_sum_cpaAdv [Inhabited M] (E : HEScheme PK SK EK M C G)
    (mech : C → M → PMF M) (A : CPADAdversary PK EK M C G) (n : ℕ)
    (hA : ∀ pk ek, ∀ Q ∈ (A pk ek).support, EncBoundD n Q) :
    |probTrue (expWith E (idealAns mech) A false) - probTrue (expWith E (idealAns mech) A true)|
      ≤ ∑ i ∈ Finset.range n, cpaAdv E.toPKE (hybAdversary E (A.sim E mech) i) := by
  rw [(adv_ideal_eq E mech A).1]
  refine indcpaDAdv_le_sum_cpaAdv E _ n fun pk ek Q hQ => ?_
  simp only [CPADAdversary.sim, PMF.support_map, Set.mem_image] at hQ
  obtain ⟨Q', hQ', rfl⟩ := hQ
  exact encBound_sim E mech n Q' [] (hA pk ek Q' hQ')

end FheSchemes
