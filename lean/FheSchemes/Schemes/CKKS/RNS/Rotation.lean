/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CKKS.RNS.HybridKeySwitch
import FheSchemes.Common.NegacyclicRingAut

/-!
# Homomorphic automorphisms (rotations) for full-RNS CKKS ([CKKS17, §3.4]; [CHKKS18, §4.2]; [HK20, §3.1])

[CKKS17, §3.4, "Permutations over the Plaintext Slots"]: for `ct = (b, a)` encrypting `m` under `s`,
`(κ_t(b), κ_t(a))` encrypts `κ_t(m)` under `κ_t(s)`, and key switching from `κ_t(s)` back to
`s` gives `ct_rot = (κ_t(b), 0) + KS_{κ_t(s) → s}(κ_t(a))`. With `t = 5^r` this is
[CHKKS18, §4.2] `Rot(ct; r) = KS_{rk_r}(κ_{5^r}(ct))` with `rk_r = KSGen(κ_{5^r}(s))`, which
rotates the plaintext slots; `t = 2N − 1` gives `Conj` (§4.2) (`Canonical.embedR_autR`). We use the
generalized key switching of [HK20, §3.1] (`Hybrid.keySwitch`, `Hybrid.keySwitch_spec`), whose
switching keys `KSGen(κ_t(s), s)` are the rotation keys.

## Main results

* `liftZ_autR` : `[κ_t(c)]_Q ≡ κ_t([c]_Q) (mod Q)`.
* `rot_valid` (worst case): if `(ct, Q, ν, B)` is a valid encryption of `m`, then
  `(Rot_t(ct), Q, ν, B + B_ks)` is a valid encryption of `κ_t(m)`, with the `B_ks` of
  `Hybrid.keySwitch_spec`.
-/

namespace FheSchemes.CKKS.Hybrid

open NegacyclicRing Canonical IntLift RNS Finset Function

variable {N : ℕ} [NeZero N]

/-- `ι : ℤ[X]/(X^N+1) → ℝ[X]/(X^N+1)`. -/
local notation "ι" => NegacyclicRing.map (N := N) (Int.castRingHom ℝ)

/-- Reduction `ℤ[X]/(X^N+1) → ℤ_n[X]/(X^N+1)`. -/
local notation "π" n => NegacyclicRing.map (N := N) (Int.castRingHom (ZMod n))

/-- **Theorem.** `[κ_t(c)]_Q = κ_t([c]_Q) + Q·k`. -/
theorem liftZ_autR {Q : ℕ} [Fact (1 < Q)] (t : ℕ) (ht : Odd t) (c : Rq Q N) :
    ∃ k, liftZ (autR t ht c) = autR t ht (liftZ c) + (Q : NegacyclicRing ℤ N) * k := by
  have h : autR t ht c = (π Q) (autR t ht (liftZ c)) := by rw [map_autR, map_liftZ]
  rw [h]
  exact liftZ_map _

variable {β : ℕ} {α : Fin β → ℕ} (q : ∀ j, Fin (α j) → ℕ) {k : ℕ} (p : Fin k → ℕ)

/-- **Algorithm** (homomorphic automorphism `Rot_t`, [CKKS17, §3.4, "Permutations over the Plaintext Slots"]):
`(κ_t(b), 0) + KS_{κ_t(s) → s}(κ_t(a))`. -/
noncomputable def rot {Q M : ℕ} (t : ℕ) (ht : Odd t) (rk : Fin β → Ct M N) (c : Ct Q N) :
    Ct Q N :=
  ⟨autR t ht c.c0 + (keySwitch q p rk (autR t ht c.c1)).c0,
    (keySwitch q p rk (autR t ht c.c1)).c1⟩

variable {q p}

/-- **Theorem** (rotation, [CKKS17, §3.4, "Permutations over the Plaintext Slots"], worst case). With rotation keys
`rk_j = KSGen(κ_t(s), s)` over `R_{P·Q}` ([HK20, §3.1]), `Rot_t` maps a valid encryption of `m`
with bounds `(ν, B)` to a valid encryption of `κ_t(m)` with bounds `(ν, B + B_ks)`. -/
theorem rot_valid {Q P : ℕ} [Fact (1 < Q)] [Fact (1 < P * Q)]
    (hq : ∀ j i, 0 < q j i) (hcopq : ∀ j, Pairwise (Nat.Coprime on q j))
    (hQcop : Pairwise (Nat.Coprime on blockMod q)) (hQ : topMod q = Q)
    (hp : ∀ i, 0 < p i) (hcopp : Pairwise (Nat.Coprime on p)) (hP : ∏ i, p i = P)
    (t : ℕ) (ht : Odd t)
    {S : NegacyclicRing ℤ N} {E : Fin β → NegacyclicRing ℤ N} {h Be : ℝ}
    (hS : canNorm S ≤ h) (hE : ∀ j, canNorm (E j) ≤ Be) (a : Fin β → Rq (P * Q) N)
    {c : Ct Q N} {m : NegacyclicRing ℝ N} {ν B : ℝ} (hc : Valid S c m ν B) :
    Valid S (rot q p t ht (fun j => ksGen P (qHat (blockMod q) j)
          ((π (P * Q)) (autR t ht S)) ((π (P * Q)) S) (a j) ((π (P * Q)) (E j))) c)
      (autR t ht m) ν (B + ((P : ℝ)⁻¹ * ∑ j, N * (α j * (blockMod q j : ℝ) / 2) * Be
        + N * (k / 2) * (1 + h))) := by
  obtain ⟨hm, e, kc, he, hph⟩ := hc
  obtain ⟨ε, K, hu, hε⟩ := keySwitch_spec (q := q) (p := p) hq hcopq hQcop hQ hp hcopp hP
    (S₁ := autR t ht S) hS hE a (autR t ht c.c1)
  set u := keySwitch q p (fun j => ksGen P (qHat (blockMod q) j)
    ((π (P * Q)) (autR t ht S)) ((π (P * Q)) S) (a j) ((π (P * Q)) (E j))) (autR t ht c.c1)
    with hud
  obtain ⟨k0, hk0⟩ := liftZ_autR t ht c.c0
  obtain ⟨k1, hk1⟩ := liftZ_autR t ht c.c1
  obtain ⟨a0, ha0⟩ := liftZ_add (autR t ht c.c0) u.c0
  refine ⟨(canNormR_autR_le ht m).trans hm, autR t ht e + ε,
    a0 + k0 + K + k1 * autR t ht S + autR t ht kc, ?_, ?_⟩
  · exact (canNormR_add_le _ _).trans (add_le_add ((canNormR_autR_le ht e).trans he) hε)
  · have hr : rot q p t ht (fun j => ksGen P (qHat (blockMod q) j)
        ((π (P * Q)) (autR t ht S)) ((π (P * Q)) S) (a j) ((π (P * Q)) (E j))) c
        = ⟨autR t ht c.c0 + u.c0, u.c1⟩ := rfl
    rw [hr]
    have I := fun {x y : NegacyclicRing ℤ N} (hxy : x = y) => congrArg ι hxy
    have f0 := I ha0; have g0 := I hk0; have g1 := I hk1
    have hA := congrArg (autR t ht) hph
    simp only [phaseZ, map_add, map_mul, map_natCast] at hA hu
    simp only [map_add, map_mul, map_natCast] at f0 g0 g1
    simp only [← map_autR] at hA
    simp only [phaseZ, map_add, map_mul]
    linear_combination f0 + g0 + hu + ι (autR t ht S) * g1 + hA

end FheSchemes.CKKS.Hybrid
