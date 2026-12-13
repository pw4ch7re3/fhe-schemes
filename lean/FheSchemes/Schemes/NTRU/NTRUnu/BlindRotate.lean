/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.NTRUnu.KeySwitch

/-!
# NTRU-ν-um: blind rotation ([Klu22, Figure 1, proof of Theorem 1])

`BlindRotate(c, Bk, c_acc)` for an LWE ciphertext `c = (a, b)` modulo `2N` under a binary key
`s`: `c_acc,1 = c_acc·X^b`, then for each `i`

  `c_acc,i+1 = GMul(Bk[i], c_acc,i·X^{-a_i} - c_acc,i) + c_acc,i`,

where `Bk[i] = G-NTRU(f, s_i)`. With our phase convention `b - ⟨a, s⟩` the rotation is by
`X^{-a_i}` (the paper's `c[i+1]` is our `-a_i`, see `NTRUnu.KeySwitch`).

* `IsNtru.bkStep` : one iteration ([Klu22, proof of Theorem 1], cases `s_i = 0, 1`): the noise
  becomes `X^{-a_i s_i}·e + Σ_k G⁻¹(·)_k e_k`, at most `E + ℓ N (L-1) E_G`.
* `IsNtru.blindRotate` : the output encrypts `X^{φ_s(c)}·M` with noise at most
  `E_acc + n ℓ N (L-1) E_G` ([Klu22, Theorem 1], blind rotation part:
  `σ²_acc,n+1 ≤ σ²_acc + n N ℓ_Bk L²_Bk/4 σ²_Bk`).
-/

namespace FheSchemes.NTRU.NTRUnu

open NegacyclicRing NTRU RLWE

variable {P N n : ℕ} [NeZero N]

/-- **Algorithm** ([Klu22, Figure 1], loop body). -/
noncomputable def bkStep (L : ℕ) {ℓ : ℕ} (bk : Fin ℓ → Rq P N) (a : ZMod (2 * N))
    (acc : Rq P N) : Rq P N :=
  NTRUnu.gmul L bk (red P (mono N (-a).val) * acc - acc) + acc

/-- **Algorithm** ([Klu22, Figure 1] `BlindRotate`), the first `i` iterations. -/
noncomputable def blindRotateAux (L : ℕ) {ℓ : ℕ} (bk : Fin n → Fin ℓ → Rq P N)
    (c : LWE.Ciphertext n (2 * N)) (acc : Rq P N) : ℕ → Rq P N
  | 0 => red P (mono N c.b.val) * acc
  | i + 1 =>
    if h : i < n then bkStep L (bk ⟨i, h⟩) (c.a ⟨i, h⟩) (blindRotateAux L bk c acc i)
    else blindRotateAux L bk c acc i

/-- **Algorithm** ([Klu22, Figure 1] `BlindRotate`). -/
noncomputable def blindRotate (L : ℕ) {ℓ : ℕ} (bk : Fin n → Fin ℓ → Rq P N)
    (c : LWE.Ciphertext n (2 * N)) (acc : Rq P N) : Rq P N :=
  blindRotateAux L bk c acc n

omit [NeZero N] in
lemma mono_add (j k : ℕ) : mono N (j + k) = mono N j * mono N k := pow_add _ _ _

omit [NeZero N] in
lemma mono_zero : mono N 0 = 1 := pow_zero _

omit [NeZero N] in
/-- `X^{2N} = 1`. -/
lemma mono_two_mul : mono N (2 * N) = 1 := by
  rw [mono, mul_comm, pow_mul]
  have : AdjoinRoot.root (negacyclicPoly ℤ N) ^ N = -1 := root_pow_N
  rw [this]; norm_num

omit [NeZero N] in
/-- `X^k` only depends on `k mod 2N`. -/
lemma mono_mod (k : ℕ) : mono N k = mono N (k % (2 * N)) := by
  conv_lhs => rw [← Nat.mod_add_div k (2 * N)]
  have h1 : mono N (2 * N * (k / (2 * N))) = 1 := by
    rw [mono, pow_mul, ← mono, mono_two_mul, one_pow]
  rw [mono_add, h1, mul_one]

/-- The binary key bit `s_i ∈ {0, 1}` as an integer. -/
def bit (b : Bool) : ℤ := if b then 1 else 0

/-- **Theorem** (one blind-rotation step, [Klu22, proof of Theorem 1]). If `Bk[i]` encrypts the
key bit `s_i` with gadget noise `E_G`, the step multiplies the message by `X^{-a s_i}` and
adds at most `ℓ N (L-1) E_G` to the noise. -/
theorem IsNtru.bkStep [Fact (1 < P)] {L ℓ : ℕ} (hL : 0 < L) (hP : P ≤ L ^ ℓ) {f : Rz N}
    {bk : Fin ℓ → Rq P N} {σ : Bool} {EG : ℤ}
    (hbk : IsGadget L f bk (red P f * red P (bit σ : Rz N)) EG) {acc W : Rq P N} {E : ℤ}
    (h : IsNtru f acc W E) (a : ZMod (2 * N)) :
    IsNtru f (NTRUnu.bkStep L bk a acc)
      (red P (mono N (if σ then (-a).val else 0)) * W) (E + ℓ * (N * (L - 1) * EG)) := by
  set k := (-a).val
  obtain ⟨e, he, hb⟩ := h
  obtain ⟨eg, heg, hbg⟩ := hbk.gmul hL hP (red P (mono N k) * acc - acc)
  have hdiff : red P f * (red P (mono N k) * acc - acc)
      = red P (mono N k) * W - W + red P (mono N k * e - e) := by
    rw [mul_sub, mul_left_comm, he, map_sub, map_mul]; ring
  cases σ with
  | false =>
    refine ⟨e + eg, ?_, fun i => ?_⟩
    · rw [NTRUnu.bkStep, mul_add, heg, he]
      simp only [bit, Bool.false_eq_true, ↓reduceIte, mono_zero, map_one, Int.cast_zero, map_zero,
        mul_zero, zero_mul, map_add]
      ring
    · rw [map_add, Pi.add_apply]
      exact le_trans (abs_add_le _ _) (add_le_add (hb i) (hbg i))
  | true =>
    refine ⟨mono N k * e + eg, ?_, fun i => ?_⟩
    · rw [NTRUnu.bkStep, mul_add, heg, he]
      simp only [bit, ↓reduceIte, Int.cast_one, map_one, mul_one]
      rw [hdiff]
      simp only [map_add, map_sub, map_mul]
      ring
    · rw [map_add, Pi.add_apply]
      exact le_trans (abs_add_le _ _) (add_le_add (abs_coeff_mono_mul_le k hb i) (hbg i))

/-- The exponent after `i` steps: `b + Σ_{j<i} (-a_j)·s_j`, as a natural number. -/
def brExp (c : LWE.Ciphertext n (2 * N)) (σ : Fin n → Bool) : ℕ → ℕ
  | 0 => c.b.val
  | i + 1 => if h : i < n then (if σ ⟨i, h⟩ then (-c.a ⟨i, h⟩).val else 0) + brExp c σ i
      else brExp c σ i

/-- **Theorem** (blind rotation, prefix form). -/
theorem IsNtru.blindRotateAux [Fact (1 < P)] {L ℓ : ℕ} (hL : 0 < L) (hP : P ≤ L ^ ℓ)
    {f : Rz N} {σ : Fin n → Bool} {bk : Fin n → Fin ℓ → Rq P N} {EG : ℤ}
    (hbk : ∀ i, IsGadget L f (bk i) (red P f * red P (bit (σ i) : Rz N)) EG)
    {acc W : Rq P N} {E : ℤ} (h : IsNtru f acc W E) (c : LWE.Ciphertext n (2 * N)) :
    ∀ i, i ≤ n → IsNtru f (NTRUnu.blindRotateAux L bk c acc i)
      (red P (mono N (brExp c σ i)) * W) (E + i * (ℓ * (N * (L - 1) * EG)))
  | 0, _ => by
    simpa [NTRUnu.blindRotateAux, brExp] using h.mul_mono c.b.val
  | i + 1, hi => by
    have hin : i < n := hi
    have ih := IsNtru.blindRotateAux hL hP hbk h c i hin.le
    have := ih.bkStep hL hP (hbk ⟨i, hin⟩) (c.a ⟨i, hin⟩)
    simp only [NTRUnu.blindRotateAux, brExp, hin, ↓reduceDIte]
    rw [← mul_assoc, ← map_mul, ← mono_add] at this
    have eq : E + ((i + 1 : ℕ) : ℤ) * (ℓ * (N * (L - 1) * EG))
        = E + i * (ℓ * (N * (L - 1) * EG)) + ℓ * (N * (L - 1) * EG) := by push_cast; ring
    rw [eq]
    exact this

/-- The exponent is the phase: `brExp ≡ b - ⟨a, s⟩ (mod 2N)`. -/
lemma brExp_cast (c : LWE.Ciphertext n (2 * N)) (σ : Fin n → Bool) :
    ∀ i, i ≤ n → ((brExp c σ i : ℕ) : ZMod (2 * N))
      = c.b - ∑ j : Fin n, if (j : ℕ) < i then c.a j * (bit (σ j) : ZMod (2 * N)) else 0
  | 0, _ => by simp [brExp]
  | i + 1, hi => by
    have hin : i < n := hi
    simp only [brExp, hin, ↓reduceDIte]
    rw [Nat.cast_add, brExp_cast c σ i hin.le]
    have hsplit : (∑ j : Fin n, if (j : ℕ) < i + 1 then c.a j * (bit (σ j) : ZMod (2 * N)) else 0)
        = (∑ j : Fin n, if (j : ℕ) < i then c.a j * (bit (σ j) : ZMod (2 * N)) else 0)
          + c.a ⟨i, hin⟩ * (bit (σ ⟨i, hin⟩) : ZMod (2 * N)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨i, hin⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨i, hin⟩)]
      simp only [lt_add_one, ite_true, lt_irrefl, ite_false, zero_add]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : (j : ℕ) ≠ i := fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)
      have : ((j : ℕ) < i + 1 ↔ (j : ℕ) < i) := by omega
      simp only [this]
    rw [hsplit]
    cases σ ⟨i, hin⟩ <;> simp [bit, ZMod.natCast_val, ZMod.cast_id'] ; ring

/-- **Theorem** (blind rotation, [Klu22, Figure 1 and proof of Theorem 1], worst case). If the
accumulator encrypts `M` (`f·c_acc = W + e_acc`, `‖e_acc‖_∞ ≤ E`) and `Bk[i] = G-NTRU(f, s_i)`
with noise `E_G`, then `BlindRotate(c, Bk, c_acc)` encrypts `X^{φ_s(c)}·M`, with noise at most
`E + n ℓ N (L-1) E_G`. -/
theorem IsNtru.blindRotate [Fact (1 < P)] {L ℓ : ℕ} (hL : 0 < L) (hP : P ≤ L ^ ℓ)
    {f : Rz N} {σ : Fin n → Bool} {bk : Fin n → Fin ℓ → Rq P N} {EG : ℤ}
    (hbk : ∀ i, IsGadget L f (bk i) (red P f * red P (bit (σ i) : Rz N)) EG)
    {acc W : Rq P N} {E : ℤ} (h : IsNtru f acc W E) (c : LWE.Ciphertext n (2 * N)) :
    IsNtru f (NTRUnu.blindRotate L bk c acc)
      (red P (mono N (LWE.phase (fun j => (bit (σ j) : ZMod (2 * N))) c).val) * W)
      (E + n * (ℓ * (N * (L - 1) * EG))) := by
  have := h.blindRotateAux hL hP hbk c n le_rfl
  rw [mono_mod] at this
  have hph : brExp c σ n % (2 * N) = (LWE.phase (fun j => (bit (σ j) : ZMod (2 * N))) c).val := by
    rw [← ZMod.val_natCast, brExp_cast c σ n le_rfl]
    congr 1
    simp only [LWE.phase, dotProduct, Fin.is_lt, ite_true]
  rw [hph] at this
  exact this

end FheSchemes.NTRU.NTRUnu
