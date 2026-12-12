/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Algorithms
import FheSchemes.Lattice.Decomp.Correctness

/-!
# Modulus switching for DGHV ([CNT12, §5.2–5.3])

"We cannot apply this technique directly to DGHV since in DGHV the moduli `p` and `p'` must
remain secret." Instead a ciphertext `c = q·p + r` is first *expanded* with a subset-sum
sharing `2^k/p = ⟨s, y⟩ + ε mod 2^{k+1}`, then *collapsed* under `p'` with an encryption `σ`
of the bits of `s`.

* `IsSharing`: "`2^k/p = Σ_{i=1}^Θ s_i·y_i + ε mod 2^{k+1}` where the `y_i`'s have `κ` bits of
  precision after the binary point, with `|ε| ≤ 2^{−κ}`" (`s` = indicator of `S`).
* `expandCt`: "`c⃗ = (⌊c·y_i⌉ mod 2^{k+1})_{1≤i≤Θ}`".
* `lemma4` — **Lemma 4**: `c' = ⟨s, c⃗⟩ = q'·2^k + r'` with `[q']_2 = [q]_2` and
  `r' = ⌊r·2^k/p⌉ + δ`, `|δ| ≤ Θ/2 + 2`.
* `bits`/`sPow`: `BitDecomp(c⃗, k)` and `Powersof2(s, k)`; `sum_sPow_mul_bits` is
  "`⟨BitDecomp(x, k), Powersof2(z, k)⟩ = ⟨x, z⟩`".
* `sigma`: "`σ = p'·q + r + ⌊s'·p'/2^{k+1}⌉` ... an encryption of the secret-key
  `s' = Powersof2(s, k)`" (eq. (6)).
* `switchKey` — **SwitchKey**: "Output `c'' = 2⟨σ, c'⟩ + [c]_2`."
* `lemma5` — **Lemma 5**: `c'' = q''·p' + r''` with `r'' = ⌊r·p'/p⌉ + δ'`,
  `|δ'| ≤ 2^{ρ+2}·Θ·(k+1)`, and `[r]_2 = [r'']_2`.

Conventions: `y_i ∈ ℚ` (the `κ`-bit precision is only used through `|c·ε| < 1`); `[c]_2`
is `c mod 2 ∈ {0, 1}`; we state the noise bounds as `|r' − r·2^k/p|` and `|r'' − r·p'/p|`,
from which the paper's `⌊·⌉ + δ` forms follow (`lemma4_round`, `lemma5_round`).
-/

namespace FheSchemes.DGHV.CNT12

open Finset

variable {Θ : ℕ}

/-- **Definition** (subset-sum sharing of `2^k/p`, [CNT12, §5.2]). -/
def IsSharing (k κ p : ℕ) (S : Finset (Fin Θ)) (y : Fin Θ → ℚ) : Prop :=
  ∃ ε : ℚ, ∃ μ : ℤ, (2 ^ k : ℚ) / p = ∑ i ∈ S, y i + ε + μ * 2 ^ (k + 1) ∧ |ε| ≤ 1 / 2 ^ κ

/-- **Algorithm** (expanded ciphertext, [CNT12, §5.2]): `c_i = ⌊c·y_i⌉ mod 2^{k+1}`. -/
noncomputable def expandCt (k : ℕ) (y : Fin Θ → ℚ) (c : ℤ) : Fin Θ → ℤ :=
  fun i => round ((c : ℚ) * y i) % 2 ^ (k + 1)

lemma expandCt_mem (k : ℕ) (y : Fin Θ → ℚ) (c : ℤ) (i : Fin Θ) :
    0 ≤ expandCt k y c i ∧ expandCt k y c i < 2 ^ (k + 1) :=
  ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩

/-- **Lemma 4** ([CNT12, §5.2]). If `c = q·p + r`, `|c| < 2^κ` and `y` is a sharing of
`2^k/p`, then `⟨s, c⃗⟩ = q'·2^k + r'` with `q' ≡ q (mod 2)` and
`|r' − r·2^k/p| < |S|/2 + 1`. -/
theorem lemma4 {k κ p : ℕ} (hp : 0 < p) {S : Finset (Fin Θ)} {y : Fin Θ → ℚ}
    (hy : IsSharing k κ p S y) {c q r : ℤ} (hc : c = q * p + r) (hcκ : |c| < 2 ^ κ) :
    ∃ q' r' : ℤ, ∑ i ∈ S, expandCt k y c i = q' * 2 ^ k + r' ∧ (q' : ZMod 2) = q ∧
      |(r' : ℚ) - r * 2 ^ k / p| < S.card / 2 + 1 := by
  obtain ⟨ε, μ, hsh, hε⟩ := hy
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  set d : Fin Θ → ℚ := fun i => (round ((c : ℚ) * y i) : ℚ) - c * y i with hd
  set t : Fin Θ → ℤ := fun i => round ((c : ℚ) * y i) / 2 ^ (k + 1) with ht
  set T : ℤ := ∑ i ∈ S, t i
  set q' : ℤ := q - 2 * (c * μ + T) with hq'
  set r' : ℤ := ∑ i ∈ S, expandCt k y c i - q' * 2 ^ k with hr'
  refine ⟨q', r', by rw [hr']; ring, ?_, ?_⟩
  · rw [hq']; push_cast; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, sub_zero]
  -- `r' − r·2^k/p = Σ d_i − c·ε`
  have hexp : ∀ i, (expandCt k y c i : ℚ) = c * y i + d i - 2 ^ (k + 1) * t i := fun i => by
    have := Int.emod_add_mul_ediv (round ((c : ℚ) * y i)) (2 ^ (k + 1))
    simp only [expandCt, hd, ht]
    have h2 : ((round ((c : ℚ) * y i) % 2 ^ (k + 1) : ℤ) : ℚ) =
        (round ((c : ℚ) * y i) : ℚ) - 2 ^ (k + 1) * ((round ((c : ℚ) * y i) / 2 ^ (k + 1) : ℤ)) := by
      have h := congrArg (Int.cast (R := ℚ)) this
      push_cast at h ⊢; linarith
    rw [h2]; ring
  have key : (r' : ℚ) - r * 2 ^ k / p = ∑ i ∈ S, d i - c * ε := by
    rw [hr', hq']
    simp only [T]
    push_cast
    simp_rw [hexp]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hy' : ∑ i ∈ S, y i = (2 ^ k : ℚ) / p - ε - μ * 2 ^ (k + 1) := by linarith
    rw [hy', hc]
    push_cast
    field_simp
    ring
  rw [key]
  have hD : |∑ i ∈ S, d i| ≤ S.card / 2 := by
    calc |∑ i ∈ S, d i| ≤ ∑ i ∈ S, |d i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, (1 / 2 : ℚ) := Finset.sum_le_sum fun i _ => by
          simp only [hd]; rw [abs_sub_comm]; exact abs_sub_round _
      _ = S.card / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hcε : |(c : ℚ) * ε| < 1 := by
    rw [abs_mul]
    have h1 : |(c : ℚ)| < 2 ^ κ := by rw [← Int.cast_abs]; exact_mod_cast hcκ
    have h2 : (0 : ℚ) < 2 ^ κ := by positivity
    calc |(c : ℚ)| * |ε| ≤ |(c : ℚ)| * (1 / 2 ^ κ) := mul_le_mul_of_nonneg_left hε (abs_nonneg _)
      _ < 2 ^ κ * (1 / 2 ^ κ) := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = 1 := by field_simp
  have := abs_sub (∑ i ∈ S, d i) (c * ε)
  linarith

/-- [CNT12, Lemma 4] in the paper's form: `r' = ⌊r·2^k/p⌉ + δ` with `|δ| ≤ Θ/2 + 2`. -/
theorem lemma4_round {k κ p : ℕ} (hp : 0 < p) {S : Finset (Fin Θ)} {y : Fin Θ → ℚ}
    (hy : IsSharing k κ p S y) {c q r : ℤ} (hc : c = q * p + r) (hcκ : |c| < 2 ^ κ) :
    ∃ q' δ : ℤ, ∑ i ∈ S, expandCt k y c i =
        q' * 2 ^ k + (round ((r : ℚ) * 2 ^ k / p) + δ) ∧
      (q' : ZMod 2) = q ∧ |(δ : ℚ)| ≤ Θ / 2 + 2 := by
  obtain ⟨q', r', h1, h2, h3⟩ := lemma4 hp hy hc hcκ
  refine ⟨q', r' - round ((r : ℚ) * 2 ^ k / p), by rw [h1]; ring, h2, ?_⟩
  have hS : (S.card : ℚ) ≤ Θ := by exact_mod_cast (card_le_univ S).trans (by simp)
  have hr := abs_sub_round ((r : ℚ) * 2 ^ k / p)
  push_cast
  have := abs_sub_le (r' : ℚ) ((r : ℚ) * 2 ^ k / p) (round ((r : ℚ) * 2 ^ k / p))
  linarith

/-! ### `BitDecomp`, `Powersof2` and `SwitchKey` -/

/-- **Algorithm** (`BitDecomp(c⃗, k)`, [CNT12, §5.2]): bit `l` of the `i`-th entry. -/
def bits (k : ℕ) (cv : Fin Θ → ℤ) : Fin Θ × Fin (k + 1) → ℤ :=
  fun j => (Decomp.digitNat 2 (cv j.1).toNat j.2 : ℤ)

/-- **Algorithm** (`Powersof2(s, k)`, [CNT12, §5.2]) for `s` the indicator of `S`. -/
def sPow (k : ℕ) (S : Finset (Fin Θ)) : Fin Θ × Fin (k + 1) → ℤ :=
  fun j => if j.1 ∈ S then 2 ^ (j.2 : ℕ) else 0

lemma bits_mem (k : ℕ) (cv : Fin Θ → ℤ) (j : Fin Θ × Fin (k + 1)) :
    0 ≤ bits k cv j ∧ bits k cv j ≤ 1 := by
  have := Decomp.digitNat_lt (B := 2) two_pos (cv j.1).toNat j.2
  simp only [bits]; omega

/-- "`⟨BitDecomp(x, k), Powersof2(z, k)⟩ = ⟨x, z⟩`" for `x ∈ [0, 2^{k+1})^Θ`. -/
theorem sum_sPow_mul_bits {k : ℕ} (S : Finset (Fin Θ)) {cv : Fin Θ → ℤ}
    (hcv : ∀ i, 0 ≤ cv i ∧ cv i < 2 ^ (k + 1)) :
    ∑ j, sPow k S j * bits k cv j = ∑ i ∈ S, cv i := by
  rw [Fintype.sum_prod_type, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ S)]
  have h0 : ∑ i ∈ univ.filter (· ∉ S), ∑ l : Fin (k + 1), sPow k S (i, l) * bits k cv (i, l) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp [sPow, (Finset.mem_filter.mp hi).2]
  rw [h0, add_zero, show univ.filter (· ∈ S) = S by ext; simp]
  refine Finset.sum_congr rfl fun i hi => ?_
  · have h2 : ((cv i).toNat : ℤ) = cv i := Int.toNat_of_nonneg (hcv i).1
    have hlt : (cv i).toNat < 2 ^ (k + 1) := by
      have h3 := (hcv i).2; rw [← h2] at h3; exact_mod_cast h3
    have := Decomp.sum_digitNat_mul_pow 2 (cv i).toNat (k + 1)
    rw [Nat.mod_eq_of_lt hlt] at this
    rw [← h2, ← this]
    push_cast
    simp only [sPow, bits, hi, ite_true]
    refine Finset.sum_congr rfl fun l _ => by ring

/-- **Algorithm** (eq. (6), [CNT12, §5.3]): `σ = p'·Q + R + ⌊s'·p'/2^{k+1}⌉`. -/
noncomputable def sigma (k p' : ℕ) (S : Finset (Fin Θ)) (Q R : Fin Θ × Fin (k + 1) → ℤ) :
    Fin Θ × Fin (k + 1) → ℤ :=
  fun j => p' * Q j + R j + round ((sPow k S j * p' : ℚ) / 2 ^ (k + 1))

/-- **Algorithm** (SwitchKey, [CNT12, §5.3]): `c'' = 2⟨σ, BitDecomp(c⃗, k)⟩ + [c]_2`. -/
noncomputable def switchKey (k : ℕ) (y : Fin Θ → ℚ) (σ : Fin Θ × Fin (k + 1) → ℤ) (c : ℤ) : ℤ :=
  2 * ∑ j, σ j * bits k (expandCt k y c) j + c % 2

/-- **Lemma 5** ([CNT12, §5.2]). Let `p, p'` be odd, `p' < 2^k`, `y` a sharing of `2^k/p`,
`c = q·p + r` with `|c| < 2^κ`, and `σ` as in eq. (6) with `|R_j| < 2^ρ` (`ρ ≥ 1`). Then
`c'' = q''·p' + r''` with `r'' ≡ r (mod 2)` and `|r'' − r·p'/p| ≤ 2^{ρ+2}·Θ·(k+1) − 1/2`. -/
theorem lemma5 {k κ p p' ρ : ℕ} (hp : Odd p) (hp' : Odd p') (hp'k : p' < 2 ^ k) (hρ : 1 ≤ ρ)
    (hΘ : 1 ≤ Θ) {S : Finset (Fin Θ)} {y : Fin Θ → ℚ} (hy : IsSharing k κ p S y)
    {c q r : ℤ} (hc : c = q * p + r) (hcκ : |c| < 2 ^ κ) (Q R : Fin Θ × Fin (k + 1) → ℤ)
    (hR : ∀ j, |R j| < 2 ^ ρ) :
    ∃ q'' r'' : ℤ, switchKey k y (sigma k p' S Q R) c = q'' * p' + r'' ∧
      (r'' : ZMod 2) = r ∧
      |(r'' : ℚ) - r * p' / p| ≤ 2 ^ (ρ + 2) * Θ * (k + 1) - 1 / 2 := by
  obtain ⟨q', r', h4, hq', hr'⟩ := lemma4 hp.pos hy hc hcκ
  set b := bits k (expandCt k y c) with hb
  set ν : Fin Θ × Fin (k + 1) → ℚ := fun j =>
    2 * (round ((sPow k S j * p' : ℚ) / 2 ^ (k + 1)) : ℚ) - sPow k S j * p' / 2 ^ k with hν
  set q'' : ℤ := q' + 2 * ∑ j, Q j * b j with hq''
  set r'' : ℤ := switchKey k y (sigma k p' S Q R) c - q'' * p' with hr''
  refine ⟨q'', r'', by rw [hr'']; ring, ?_, ?_⟩
  · -- parity
    obtain ⟨u, hu⟩ := hp
    obtain ⟨u', hu'⟩ := hp'
    have hcz : ((c % 2 : ℤ) : ZMod 2) = c := ZMod.intCast_mod c 2
    have hpz : ((p : ℤ) : ZMod 2) = 1 := by rw [hu]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; ring
    have hp'z : ((p' : ℤ) : ZMod 2) = 1 := by
      rw [hu']; push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; ring
    have := congrArg (fun z : ℤ => (z : ZMod 2)) hc
    simp only [Int.cast_add, Int.cast_mul, hpz, mul_one] at this
    rw [hr'', hq'', switchKey]
    push_cast
    rw [hcz, show (2 : ZMod 2) = 0 from rfl, hq', ← Int.cast_natCast (R := ZMod 2) p', hp'z, this]
    ring
  · -- the noise
    have hb01 := bits_mem k (expandCt k y c)
    have hsum := sum_sPow_mul_bits S (expandCt_mem k y c)
    -- `2·round(x/2) = x + ν` with `|ν| ≤ 1`
    have hνb : ∀ j, |ν j| ≤ 1 := fun j => by
      have := abs_sub_round ((sPow k S j * p' : ℚ) / 2 ^ (k + 1))
      have e : ν j = -2 * ((sPow k S j * p' : ℚ) / 2 ^ (k + 1) -
          round ((sPow k S j * p' : ℚ) / 2 ^ (k + 1))) := by
        simp only [hν]; rw [pow_succ]; field_simp; ring
      rw [e, abs_mul]; norm_num; linarith
    have key : (r'' : ℚ) - r * p' / p = 2 * ∑ j, (R j : ℚ) * b j +
        (p' / 2 ^ k) * ((r' : ℚ) - r * 2 ^ k / p) + ∑ j, ν j * b j + (c % 2 : ℤ) := by
      have hσ : ∀ j, (sigma k p' S Q R j : ℚ) * b j = p' * Q j * b j + R j * b j +
          (sPow k S j * p' / 2 ^ k) * b j / 2 + ν j * b j / 2 := fun j => by
        simp only [sigma, hν]; push_cast; ring
      have hsumQ : (∑ j, (sPow k S j : ℚ) * b j) = q' * 2 ^ k + r' := by
        have := congrArg (Int.cast (R := ℚ)) (hsum.trans h4)
        push_cast at this; exact this
      rw [hr'', hq'', switchKey, ← hb]
      push_cast
      simp_rw [hσ]
      simp only [Finset.sum_add_distrib, ← Finset.sum_div]
      have e1 : ∑ j, (sPow k S j : ℚ) * p' / 2 ^ k * b j = p' / 2 ^ k * ∑ j, (sPow k S j : ℚ) * b j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      have e2 : ∑ j, (p' : ℚ) * Q j * b j = p' * ∑ j, (Q j : ℚ) * b j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e1, e2, hsumQ]
      field_simp
      ring
    rw [key]
    set X : ℚ := Θ * (k + 1) with hX
    have hcard : (Fintype.card (Fin Θ × Fin (k + 1)) : ℚ) = X := by simp [hX]
    have hX1 : 1 ≤ X := by
      have : (1 : ℚ) ≤ Θ := by exact_mod_cast hΘ
      simp only [hX]; nlinarith
    have hΘX : (Θ : ℚ) ≤ X := by simp only [hX]; nlinarith
    have h1 : |2 * ∑ j, (R j : ℚ) * b j| ≤ 2 * 2 ^ ρ * X := by
      rw [abs_mul, abs_two, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc |∑ j, (R j : ℚ) * b j| ≤ ∑ j, |(R j : ℚ) * b j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin Θ × Fin (k + 1), (2 : ℚ) ^ ρ := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            have hb1 : |(b j : ℚ)| ≤ 1 := by
              rw [← Int.cast_abs, abs_of_nonneg (hb01 j).1]; exact_mod_cast (hb01 j).2
            have : |(R j : ℚ)| ≤ 2 ^ ρ := by rw [← Int.cast_abs]; exact_mod_cast (hR j).le
            nlinarith [abs_nonneg (R j : ℚ), abs_nonneg (b j : ℚ)]
        _ = 2 ^ ρ * X := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]; ring
    have h2 : |(p' / 2 ^ k : ℚ) * ((r' : ℚ) - r * 2 ^ k / p)| ≤ Θ / 2 + 1 := by
      have hpk : (p' : ℚ) / 2 ^ k ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hp'k.le
      have hS : (S.card : ℚ) ≤ Θ := by exact_mod_cast (card_le_univ S).trans (by simp)
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (p' : ℚ) / 2 ^ k * |(r' : ℚ) - r * 2 ^ k / p| ≤ 1 * (S.card / 2 + 1) :=
            mul_le_mul hpk hr'.le (abs_nonneg _) (by norm_num)
        _ ≤ Θ / 2 + 1 := by linarith
    have h3 : |∑ j, ν j * b j| ≤ X := by
      calc |∑ j, ν j * b j| ≤ ∑ j, |ν j * b j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin Θ × Fin (k + 1), (1 : ℚ) := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            have hb1 : |(b j : ℚ)| ≤ 1 := by
              rw [← Int.cast_abs, abs_of_nonneg (hb01 j).1]; exact_mod_cast (hb01 j).2
            nlinarith [hνb j, abs_nonneg (ν j), abs_nonneg (b j : ℚ)]
        _ = X := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard, mul_one]
    have h4' : |((c % 2 : ℤ) : ℚ)| ≤ 1 := by
      have h0 := Int.emod_nonneg c (two_ne_zero)
      have h1 := Int.emod_lt_of_pos c two_pos
      rw [← Int.cast_abs, abs_of_nonneg h0]; exact_mod_cast (by omega : c % 2 ≤ 1)
    have hρ' : (4 : ℚ) ≤ 2 ^ (ρ + 1) := by
      have : (2 : ℚ) ^ 2 ≤ 2 ^ (ρ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have := abs_add_le (2 * ∑ j, (R j : ℚ) * b j + (p' / 2 ^ k) * ((r' : ℚ) - r * 2 ^ k / p) +
      ∑ j, ν j * b j) ((c % 2 : ℤ) : ℚ)
    have := abs_add_le (2 * ∑ j, (R j : ℚ) * b j + (p' / 2 ^ k) * ((r' : ℚ) - r * 2 ^ k / p))
      (∑ j, ν j * b j)
    have := abs_add_le (2 * ∑ j, (R j : ℚ) * b j) ((p' / 2 ^ k) * ((r' : ℚ) - r * 2 ^ k / p))
    have e : (2 : ℚ) ^ (ρ + 2) * Θ * (k + 1) = 2 * 2 ^ (ρ + 1) * X := by rw [hX]; ring
    have e2 : (2 : ℚ) * 2 ^ ρ = 2 ^ (ρ + 1) := by ring
    rw [e]
    nlinarith

end FheSchemes.DGHV.CNT12
