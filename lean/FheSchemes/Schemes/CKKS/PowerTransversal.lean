/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CKKS.Encoding
import FheSchemes.Common.NegacyclicRingAut

/-!
# The slot set `{ζ^{5^j}}` and slot rotation ([CKKS17, §3.2, §3.4]; [CHKKS18, §4.1])

[CKKS17, §3.2]: decoding evaluates at `ζ^j`, `j ∈ T`, for a subgroup `T ⊆ ℤ_M^*` with
`ℤ_M^*/T = {±1}`; for `M = 2N` a power of two, [CHKKS18, §4.1] takes `T = ⟨5⟩`
(`ζ_j = ζ^{5^j}`, `0 ≤ j < N/2`). [CKKS17, §3.4] ("Permutations over the
Plaintext Slots"): `κ_k` with `k = j⁻¹·i` moves slot `i` to slot `j`.

With `N = 2^{n+1}` we build this slot set as a `Transversal N (2^n)` (`fiveTransversal`):
slot `a` is the root `ζ^{5^a}` and its conjugate slot is `ζ^{−5^a}`. That these `2^{n+1}`
roots are all distinct (so that they are all the roots of `X^N + 1`) is proved from
`orderOf (5 : ZMod 2^{n+2}) = 2^n` (Mathlib's `ZMod.orderOf_five`) and `5^a ≡ 1 (mod 4)`.

## Main results

* `fiveTransversal n` : the slot set `{5^a}` of [CKKS17, §3.2].
* `embedR_autR_five` ([CKKS17, §3.4, "Permutations over the Plaintext Slots"]): `σ_{slot a}(κ_{5^k}(m)) = σ_{slot (a + k)}(m)`:
  `κ_{5^k}` rotates the slots by `k` (indices mod `2^n`).
-/

namespace FheSchemes.CKKS

open NegacyclicRing Canonical

variable (n : ℕ)

instance : NeZero (2 ^ (n + 1)) := ⟨by positivity⟩

/-- **Definition.** The index of the root `ζ^{5^a}` of `X^{2^{n+1}} + 1`. -/
def fiveIdx (a : ℕ) : Fin (2 ^ (n + 1)) := rootIdx (5 ^ a) ⟨0, by positivity⟩

lemma odd_five_pow (a : ℕ) : Odd (5 ^ a) := Odd.pow (by decide)

lemma two_mul_fiveIdx_add_one (a : ℕ) :
    2 * (fiveIdx n a : ℕ) + 1 = 5 ^ a % 2 ^ (n + 2) := by
  rw [fiveIdx, two_mul_rootIdx_add_one (odd_five_pow a)]
  simp [pow_succ]
  ring_nf

lemma five_pow_mod_four (a : ℕ) : 5 ^ a % 4 = 1 := by
  rw [Nat.pow_mod]; norm_num

lemma fiveIdx_injective {a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : fiveIdx n a = fiveIdx n b) : a = b := by
  have h1 := two_mul_fiveIdx_add_one n a
  have h2 := two_mul_fiveIdx_add_one n b
  rw [h] at h1
  have hz : (5 : ZMod (2 ^ (n + 2))) ^ a = 5 ^ b := by
    have : ((5 ^ a : ℕ) : ZMod (2 ^ (n + 2))) = ((5 ^ b : ℕ) : ZMod (2 ^ (n + 2))) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 (h1.symm.trans h2)
    exact_mod_cast this
  have hfin : IsOfFinOrder (5 : ZMod (2 ^ (n + 2))) := by
    rw [← orderOf_pos_iff, ZMod.orderOf_five]; positivity
  rw [hfin.pow_inj_mod, ZMod.orderOf_five, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hz
  exact hz

lemma fiveIdx_ne_rev (a b : ℕ) : fiveIdx n a ≠ (fiveIdx n b).rev := by
  intro h
  have h1 := two_mul_fiveIdx_add_one n a
  have h2 := two_mul_fiveIdx_add_one n b
  have hr : ((fiveIdx n b).rev : ℕ) = 2 ^ (n + 1) - ((fiveIdx n b : ℕ) + 1) := Fin.val_rev _
  have hlt := (fiveIdx n b).isLt
  rw [h, hr] at h1
  have h4 : 4 ∣ 2 ^ (n + 2) := pow_dvd_pow_of_dvd (by norm_num : 2 ∣ 2) 2 |>.trans
    (pow_dvd_pow 2 (by omega))
  have ha4 := five_pow_mod_four a
  have hb4 := five_pow_mod_four b
  have hma := Nat.mod_mod_of_dvd (5 ^ a) h4
  have hmb := Nat.mod_mod_of_dvd (5 ^ b) h4
  have hpow : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
  omega

/-- The map `slot a ↦ ζ^{5^a}`, `conjugate slot a ↦ ζ^{−5^a}`. -/
def fiveMap : Fin (2 ^ n) ⊕ Fin (2 ^ n) → Fin (2 ^ (n + 1))
  | Sum.inl a => fiveIdx n a
  | Sum.inr a => (fiveIdx n a).rev

lemma fiveMap_injective : Function.Injective (fiveMap n) := by
  rintro (a | a) (b | b) h <;> simp only [fiveMap] at h
  · exact congrArg Sum.inl (Fin.ext (fiveIdx_injective n a.2 b.2 h))
  · exact absurd h (fiveIdx_ne_rev n a b)
  · exact absurd h.symm (fiveIdx_ne_rev n b a)
  · exact congrArg Sum.inr (Fin.ext (fiveIdx_injective n a.2 b.2 (Fin.rev_injective h)))

/-- **Definition** (the slot set `T = ⟨5⟩` of [CKKS17, §3.2]). -/
noncomputable def fiveTransversal : Transversal (2 ^ (n + 1)) (2 ^ n) where
  e := Equiv.ofBijective (fiveMap n) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨fiveMap_injective n, by simp [Fintype.card_sum, pow_succ]; ring⟩)
  inr_eq a := rfl

lemma fiveTransversal_inl (a : Fin (2 ^ n)) :
    (fiveTransversal n).e (Sum.inl a) = fiveIdx n a := rfl

/-- **Theorem.** `ζ^{5^a}` raised to `5^k` is `ζ^{5^{(a + k) mod 2^n}}`. -/
theorem rootIdx_fiveIdx (a k : ℕ) :
    rootIdx (5 ^ k) (fiveIdx n a) = fiveIdx n ((a + k) % 2 ^ n) := by
  rw [fiveIdx, rootIdx_rootIdx (odd_five_pow a), ← pow_add, fiveIdx]
  refine rootIdx_eq_of_mod ?_
  simp only [mul_zero, zero_add, one_mul]
  have hz : (5 : ZMod (2 ^ (n + 2))) ^ (a + k) = 5 ^ ((a + k) % 2 ^ n) := by
    have hfin : IsOfFinOrder (5 : ZMod (2 ^ (n + 2))) := by
      rw [← orderOf_pos_iff, ZMod.orderOf_five]; positivity
    rw [hfin.pow_inj_mod, ZMod.orderOf_five, Nat.mod_mod]
  have : ((5 ^ (a + k) : ℕ) : ZMod (2 ^ (n + 2))) = ((5 ^ ((a + k) % 2 ^ n) : ℕ) : ZMod _) := by
    exact_mod_cast hz
  rw [ZMod.natCast_eq_natCast_iff'] at this
  rw [show 2 * 2 ^ (n + 1) = 2 ^ (n + 2) by ring]
  exact this

/-- **Theorem** (`5^{2^n} ≡ 1 (mod 2N)`, `N = 2^{n+1}`): `κ_{5^{2^n}}` is the identity. -/
theorem five_pow_two_pow_mod (g : ℕ) : (5 ^ (2 ^ n * g)) % (2 * 2 ^ (n + 1)) = 1 := by
  have hz : (5 : ZMod (2 ^ (n + 2))) ^ (2 ^ n * g) = 1 := by
    have h1 : (5 : ZMod (2 ^ (n + 2))) ^ (2 ^ n) = 1 := by
      have := pow_orderOf_eq_one (5 : ZMod (2 ^ (n + 2)))
      rwa [ZMod.orderOf_five] at this
    rw [pow_mul, h1, one_pow]
  have : ((5 ^ (2 ^ n * g) : ℕ) : ZMod (2 ^ (n + 2))) = ((1 : ℕ) : ZMod _) := by
    exact_mod_cast hz
  rw [ZMod.natCast_eq_natCast_iff'] at this
  rw [show 2 * 2 ^ (n + 1) = 2 ^ (n + 2) by ring, this]
  exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))

/-- **Theorem** (slot rotation, [CKKS17, §3.4, "Permutations over the Plaintext Slots"]). `κ_{5^k}` moves the value of slot `a + k`
into slot `a`. -/
theorem embedR_autR_five (k : ℕ) (a : Fin (2 ^ n)) (m : NegacyclicRing ℝ (2 ^ (n + 1))) :
    embedR ((fiveTransversal n).e (Sum.inl a)) (autR (5 ^ k) (odd_five_pow k) m)
      = embedR ((fiveTransversal n).e
          (Sum.inl ⟨((a : ℕ) + k) % 2 ^ n, Nat.mod_lt _ (by positivity)⟩)) m := by
  rw [embedR_autR, fiveTransversal_inl, fiveTransversal_inl, rootIdx_fiveIdx]

end FheSchemes.CKKS
