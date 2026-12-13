/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.TFHE.Variants.FINALBase

/-!
# FINAL: decryption of the matrix-NTRU base scheme over `ℤ_q`  ([BIPPS22, §3, Lemma 2, Theorem 1])

[BIPPS22, §3]: `MNTRU.Dec(c, sk)` computes `r = c · col₀(F) mod q` and outputs `⌊2r/q⌉ mod 2`;
`MNTRU.Nand(c₀, c₁, evk) = evk − c₀ − c₁` with `evk = (g + ⌊5q/8⌉·(1, 0))·F⁻¹` and
`c_i = (g_i + ⌊q/4⌉·(m_i, 0))·F⁻¹`.

Only `col₀(F)` enters decryption, and `c·F = g + Δ(m, 0)` gives `c·col₀(F) = g₀ + Δ m`. We
state everything in terms of these scalars: `G`, `G₀`, `G₁` are the first components of the
noise vectors `g`, `g₀`, `g₁`.

* `mntruDec` : `⌊2 r/q⌉ mod 2`, with `r` read in `[0, q)`; any other representative gives the
  same bit (`mntruDec_intCast`).
* `dec_nand` : [BIPPS22, Lemma 2]. If `|G| ≤ 1` (ternary noise of `evk`) and
  `|G₀ + G₁| < (q − 20)/8`, decryption of `MNTRU.Nand(c₀, c₁, evk)` is `NAND(m₀, m₁)`. As in the
  proof, the round-off errors of `⌊q/4⌉` and `⌊5q/8⌉` add at most `3/2`.
* `dec_nand_of_refreshed` : the correctness condition of [BIPPS22, Theorem 1]: two inputs
  with noise `< (q − 20)/16` each.
-/

namespace FheSchemes

namespace TFHE

/-- **Algorithm** ([BIPPS22, §3] `MNTRU.Dec`, after `r = c · col₀(F)`). -/
noncomputable def mntruDec (q : ℕ) (r : ZMod q) : ZMod 2 :=
  ((round (2 * (r.val : ℚ) / q) : ℤ) : ZMod 2)

/-- **Algorithm** (`c · col₀(F)` for `c ∈ ℤ_q^n`). -/
def dotCol0 {q n : ℕ} (c : Fin n → ZMod q) (F : Fin n → Fin n → ℤ) (j₀ : Fin n) : ZMod q :=
  ∑ j, c j * (F j j₀ : ZMod q)

/-- **Algorithm** ([BIPPS22, §3] `MNTRU.Nand`). -/
def mntruNandZ {q n : ℕ} (evk c₀ c₁ : Fin n → ZMod q) : Fin n → ZMod q := evk - c₀ - c₁

lemma dotCol0_nand {q n : ℕ} (evk c₀ c₁ : Fin n → ZMod q) (F : Fin n → Fin n → ℤ)
    (j₀ : Fin n) :
    dotCol0 (mntruNandZ evk c₀ c₁) F j₀ = dotCol0 evk F j₀ - dotCol0 c₀ F j₀ - dotCol0 c₁ F j₀ := by
  simp only [dotCol0, mntruNandZ, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Decryption of the class of an integer `X`: `⌊2X/q⌉ mod 2`. -/
lemma mntruDec_intCast {q : ℕ} [NeZero q] (X : ℤ) :
    mntruDec q (X : ZMod q) = ((round (2 * (X : ℚ) / q) : ℤ) : ZMod 2) := by
  have hq : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  unfold mntruDec
  have hv : (((X : ZMod q)).val : ℤ) = X - q * (X / q) := by
    rw [ZMod.val_intCast, Int.emod_def]
  have : 2 * ((((X : ZMod q)).val : ℕ) : ℚ) / q = 2 * (X : ℚ) / q - ((2 * (X / q) : ℤ) : ℚ) := by
    have h' : ((((X : ZMod q)).val : ℕ) : ℚ) = (((((X : ZMod q)).val : ℕ) : ℤ) : ℚ) :=
      (Int.cast_natCast _).symm
    rw [h', hv]; push_cast; field_simp
  rw [this, round_sub_intCast, Int.cast_sub, Int.cast_mul]
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, sub_zero]

/-- `round x = k` when `|x − k| < 1/2`. -/
lemma round_eq_of_abs_sub_lt {x : ℚ} {k : ℤ} (h : |x - k| < 1 / 2) : round x = k := by
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> linarith [(abs_lt.1 h).1, (abs_lt.1 h).2]

/-- **Theorem** ([BIPPS22, Lemma 2], correctness of decryption after NAND). -/
theorem dec_nand {q n : ℕ} [NeZero q] {evk c₀ c₁ : Fin n → ZMod q} {F : Fin n → Fin n → ℤ}
    {j₀ : Fin n} {G G₀ G₁ m₀ m₁ : ℤ} (hm₀ : m₀ = 0 ∨ m₀ = 1) (hm₁ : m₁ = 0 ∨ m₁ = 1)
    (hevk : dotCol0 evk F j₀ = ((G + round (5 * (q : ℚ) / 8) : ℤ) : ZMod q))
    (hc₀ : dotCol0 c₀ F j₀ = ((G₀ + round ((q : ℚ) / 4) * m₀ : ℤ) : ZMod q))
    (hc₁ : dotCol0 c₁ F j₀ = ((G₁ + round ((q : ℚ) / 4) * m₁ : ℤ) : ZMod q))
    (hG : |G| ≤ 1) (hG01 : 8 * |G₀ + G₁| + 20 < q) :
    mntruDec q (dotCol0 (mntruNandZ evk c₀ c₁) F j₀) = ((1 - m₀ * m₁ : ℤ) : ZMod 2) := by
  have hq : (0 : ℚ) < q := by exact_mod_cast Nat.pos_of_neZero q
  rw [dotCol0_nand, hevk, hc₀, hc₁, ← Int.cast_sub, ← Int.cast_sub, mntruDec_intCast]
  congr 1
  apply round_eq_of_abs_sub_lt
  set a := round ((q : ℚ) / 4)
  set b := round (5 * (q : ℚ) / 8)
  have ha := abs_sub_round ((q : ℚ) / 4)
  have hb := abs_sub_round (5 * (q : ℚ) / 8)
  rw [abs_sub_comm] at ha hb
  have hG' : |(G : ℚ)| ≤ 1 := by exact_mod_cast hG
  have hG01' : 8 * |(G₀ : ℚ) + G₁| + 20 < q := by exact_mod_cast hG01
  -- the noise `x = G − G₀ − G₁ + (b − 5q/8) − (a − q/4)(m₀ + m₁)`
  have key : ∀ s : ℚ, (s = 0 ∨ s = 1 ∨ s = 2) →
      |(G : ℚ) - G₀ - G₁ + ((b : ℚ) - 5 * q / 8) - ((a : ℚ) - q / 4) * s| < q / 8 := by
    intro s hs
    have hs0 : 0 ≤ s := by rcases hs with rfl | rfl | rfl <;> norm_num
    have hs2 : s ≤ 2 := by rcases hs with rfl | rfl | rfl <;> norm_num
    have e1 := abs_add_le ((G : ℚ) - G₀ - G₁ + ((b : ℚ) - 5 * q / 8)) (-(((a : ℚ) - q / 4) * s))
    have e2 := abs_add_le ((G : ℚ) - G₀ - G₁) ((b : ℚ) - 5 * q / 8)
    have e3 : |(G : ℚ) - G₀ - G₁| ≤ |(G : ℚ)| + |(G₀ : ℚ) + G₁| := by
      rw [show (G : ℚ) - G₀ - G₁ = G + -((G₀ : ℚ) + G₁) by ring]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    have e4 : |-(((a : ℚ) - q / 4) * s)| ≤ 1 / 2 * 2 := by
      rw [abs_neg, abs_mul, abs_of_nonneg hs0]
      exact mul_le_mul ha hs2 hs0 (by norm_num)
    rw [← sub_eq_add_neg] at e1
    linarith
  have aux : ∀ y k : ℚ, |y - k * q| < q / 2 → |y / q - k| < 1 / 2 := by
    intro y k h
    rw [show y / q - k = (y - k * q) / q by field_simp, abs_div, abs_of_pos hq,
      div_lt_iff₀ hq]
    linarith
  rcases hm₀ with rfl | rfl <;> rcases hm₁ with rfl | rfl
  · have := key 0 (by norm_num)
    push_cast; apply aux; rw [abs_lt] at this ⊢; constructor <;> linarith
  · have := key 1 (by norm_num)
    push_cast; apply aux; rw [abs_lt] at this ⊢; constructor <;> linarith
  · have := key 1 (by norm_num)
    push_cast; apply aux; rw [abs_lt] at this ⊢; constructor <;> linarith
  · have := key 2 (by norm_num)
    push_cast; apply aux; rw [abs_lt] at this ⊢; constructor <;> linarith

/-- **Theorem** ([BIPPS22, Theorem 1], correctness condition). If both inputs of a NAND gate
are (re)freshed ciphertexts with noise `< (q − 20)/16` and `evk` has ternary noise, the gate
decrypts to `NAND(m₀, m₁)`. -/
theorem dec_nand_of_refreshed {q n : ℕ} [NeZero q] {evk c₀ c₁ : Fin n → ZMod q}
    {F : Fin n → Fin n → ℤ} {j₀ : Fin n} {G G₀ G₁ m₀ m₁ : ℤ} (hm₀ : m₀ = 0 ∨ m₀ = 1)
    (hm₁ : m₁ = 0 ∨ m₁ = 1)
    (hevk : dotCol0 evk F j₀ = ((G + round (5 * (q : ℚ) / 8) : ℤ) : ZMod q))
    (hc₀ : dotCol0 c₀ F j₀ = ((G₀ + round ((q : ℚ) / 4) * m₀ : ℤ) : ZMod q))
    (hc₁ : dotCol0 c₁ F j₀ = ((G₁ + round ((q : ℚ) / 4) * m₁ : ℤ) : ZMod q))
    (hG : |G| ≤ 1) (hG₀ : 16 * |G₀| + 20 < q) (hG₁ : 16 * |G₁| + 20 < q) :
    mntruDec q (dotCol0 (mntruNandZ evk c₀ c₁) F j₀) = ((1 - m₀ * m₁ : ℤ) : ZMod 2) :=
  dec_nand hm₀ hm₁ hevk hc₀ hc₁ hG (by have := abs_add_le G₀ G₁; linarith)

end TFHE

end FheSchemes
