/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CS15.Correctness
import FheSchemes.Lattice.Decomp.Correctness

/-!
# SHE: homomorphic multiplication ([CS15, §4.1–4.2])

"We adapt some notations from [BGV12] to our context. Let `n` be a positive integer. Given
`x ∈ ℤ ∩ [0, 2^n)` and `y ∈ ℝ`, define `BD_n(x) = (x_0, …, x_{n−1}) ∈ {0,1}^n` with
`x = Σ x_i 2^i`, `P_n(y) = (y, 2y, …, 2^{n−1}y)`. Then `⟨BD_n(x), P_n(y)⟩ = xy`."

* **SHE.MultKeyGen**`(sk)`: "sample `q*_{i,j}, r*_{i,j}` as in `A^{AGCD}_{X,⌊D_α⌉}(p)` and publish
  `y = (p q*_{i,j} + r*_{i,j})_{0≤i,j<γ} + (p/2)([P_γ(2/p)]_2 ⊗ [P_γ(2/p)]_2)`."
* **SHE.Mult**`_{x_0,y}(c_1, c_2) = [⟨BD_γ(c_1) ⊗ BD_γ(c_2), y⟩]_{x_0}`.

Two points the paper leaves open, fixed here as its own proofs require:
* As printed, `y` has non-integer entries, yet the proof of Lemma 9 writes
  `y = (p q* + r**) + (p/2)(…)` with `r** ∈ r* + [−1/2, 1/2]` and concludes "`r` is an integer
  because all of `BD_γ(c_1)`, `BD_γ(c_2)` and `y` have only integer components". So `y` is
  rounded: `y_{i,j} = p q*_{i,j} + r*_{i,j} + ⌊(p/2)·[2^{i+1}/p]_2·[2^{j+1}/p]_2⌉`.
* Ciphertexts live in `(−x_0/2, x_0/2]` and may be negative (Lemma 9 takes
  `c_1, c_2 ∈ ℤ ∩ (−x_0/2, x_0/2]`), but `BD_γ` is only defined on `[0, 2^γ)`. We extend it by
  sign, `BD_γ(c) = −BD_γ(−c)` for `c < 0`: then `⟨BD_γ(c), P_γ(y)⟩ = cy` still holds and the
  entries are in `{−1, 0, 1}`, which is all that Lemmas 8 and 9 use. (Taking the bits of
  `c mod 2^γ` instead would break Lemma 8: `2^{γ+1}/p` is not `0 mod 2`.)
-/

namespace FheSchemes.CS15

open scoped Classical

/-- **Definition** (`BD_γ(c)`, [CS15, §4], extended by sign to negative `c`). -/
def bd (γ : ℕ) (c : ℤ) : Fin γ → ℤ := fun i =>
  if 0 ≤ c then (Decomp.digitNat 2 c.toNat i : ℤ) else -(Decomp.digitNat 2 (-c).toNat i : ℤ)

lemma abs_bd_le (γ : ℕ) (c : ℤ) (i : Fin γ) : |bd γ c i| ≤ 1 := by
  have h := fun v : ℕ => Decomp.digitNat_lt (B := 2) (by norm_num) v i
  unfold bd
  split_ifs
  · have := h c.toNat; rw [abs_le]; constructor <;> omega
  · have := h (-c).toNat; rw [abs_le]; constructor <;> omega

/-- `⟨BD_γ(c), P_γ(1)⟩ = Σ BD_γ(c)_i 2^i = c` for `|c| < 2^γ`. -/
theorem sum_bd_mul_pow {γ : ℕ} {c : ℤ} (hc : |c| < 2 ^ γ) : ∑ i : Fin γ, bd γ c i * 2 ^ (i : ℕ) = c := by
  have key : ∀ v : ℕ, v < 2 ^ γ → ∑ i : Fin γ, (Decomp.digitNat 2 v i : ℤ) * 2 ^ (i : ℕ) = v := by
    intro v hv
    have := Decomp.sum_digitNat_mul_pow 2 v γ
    rw [Nat.mod_eq_of_lt hv] at this
    exact_mod_cast this
  unfold bd
  rcases le_or_gt 0 c with h | h
  · simp only [h, if_true]
    have h2 : ((c.toNat : ℕ) : ℤ) < ((2 ^ γ : ℕ) : ℤ) := by
      rw [abs_of_nonneg h] at hc; push_cast; omega
    rw [key c.toNat (by exact_mod_cast h2)]; omega
  · simp only [show ¬ 0 ≤ c by omega, if_false, neg_mul, Finset.sum_neg_distrib]
    have h2 : (((-c).toNat : ℕ) : ℤ) < ((2 ^ γ : ℕ) : ℤ) := by
      rw [abs_of_neg h] at hc; push_cast; omega
    rw [key (-c).toNat (by exact_mod_cast h2)]; omega

/-- `u_i = [2^{i+1}/p]_2`, the `i`-th entry of `[P_γ(2/p)]_2`. -/
def u (p : ℕ) (i : ℕ) : ℚ := cmod ((2 : ℚ) ^ (i + 1) / p) 2

/-- **Algorithm** (SHE.MultKeyGen, [CS15, §4.1]) with coins `q*, r*` (entries rounded, see the
module docstring). -/
def multKey {γ : ℕ} (p : ℕ) (qs rs : Fin γ → Fin γ → ℤ) : Fin γ → Fin γ → ℤ :=
  fun i j => qs i j * p + rs i j + round ((p : ℚ) / 2 * (u p i * u p j))

/-- **Algorithm** (SHE.Mult, [CS15, §4.1]): `[⟨BD_γ(c_1) ⊗ BD_γ(c_2), y⟩]_{x_0}`, where
`⟨u ⊗ v, w⟩ = Σ_{i,j} u_i v_j w_{i,j}`. -/
def mult {γ : ℕ} (x0 : ℤ) (y : Fin γ → Fin γ → ℤ) (c₁ c₂ : ℤ) : ℤ :=
  centered ((∑ i, ∑ j, bd γ c₁ i * bd γ c₂ j * y i j : ℤ) : ZMod x0.toNat)

/-- `Σ_{i<n} 2^{i+1} = 2^{n+1} − 2`. -/
lemma sum_range_two_pow_succ (n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℚ) ^ (i + 1) = 2 ^ (n + 1) - 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- `Σ_{i<γ} |[2^{i+1}/p]_2| < γ − η + 3` (proof of [CS15, Lemma 8]): the first `η − 2` terms are
`2^{i+1}/p` and add up to `(2^{η−1} − 2)/p < 1`, the others are at most `1`. -/
theorem sum_abs_u_lt {p γ η : ℕ} (hη : 2 ≤ η) (hηγ : η ≤ γ + 2) (hp : 2 ^ (η - 1) ≤ p) :
    ∑ i : Fin γ, |u p i| < (γ : ℚ) - η + 3 := by
  set n := η - 2
  have hpq : (2 : ℚ) ^ (n + 1) ≤ p := by
    rw [show n + 1 = η - 1 by omega]; exact_mod_cast hp
  have hp0 : (0 : ℚ) < p := lt_of_lt_of_le (by positivity) hpq
  rw [Fin.sum_univ_eq_sum_range (fun i => |u p i|), ← Finset.sum_range_add_sum_Ico _ (by omega : n ≤ γ)]
  have h1 : ∑ i ∈ Finset.range n, |u p i| = ∑ i ∈ Finset.range n, (2 : ℚ) ^ (i + 1) / p := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i + 1 ≤ n := Finset.mem_range.mp hi
    have hle : (2 : ℚ) ^ (i + 1) / p ≤ 1 := by
      rw [div_le_one hp0]
      calc (2 : ℚ) ^ (i + 1) ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ p := hpq
    have hpos : 0 < (2 : ℚ) ^ (i + 1) / p := by positivity
    rw [u, cmod_eq_self (by norm_num) (by linarith) (by linarith), abs_of_pos hpos]
  have h2 : ∑ i ∈ Finset.Ico n γ, |u p i| ≤ ∑ _i ∈ Finset.Ico n γ, (1 : ℚ) :=
    Finset.sum_le_sum fun i _ =>
      (abs_cmod_le (show (0 : ℚ) < 2 by norm_num) ((2 : ℚ) ^ (i + 1) / p)).trans (by norm_num)
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at h2
  rw [h1, ← Finset.sum_div, sum_range_two_pow_succ]
  have h3 : ((2 : ℚ) ^ (n + 1) - 2) / p < 1 := by rw [div_lt_one hp0]; linarith
  have h4 : ((γ - n : ℕ) : ℚ) = γ - η + 2 := by rw [Nat.cast_sub (by omega)]; push_cast [n, Nat.cast_sub hη]; ring
  linarith

/-- **Lemma 8** ([CS15, §4.2]): "Let `p` be a positive integer. If `c = pq + r + ⌊p/2⌉m ∈
ℤ ∩ [0, 2^γ − 2]` with `q, r ∈ ℤ` and `m ∈ {0,1}`, then `⟨BD_γ(c), [P_γ(2/p)]_2⟩ = 2a + m + ε`
for an integer `a` with `|a| ≤ (γ − η + 4)/2` and a real `ε` with `|ε| < (2|r| + 1)/p`."

The proof uses `2/p + ⋯ + 2^{η−2}/p < 1`, i.e. `p ≥ 2^{η−1}` (`p` has `η` bits), and the bound
on `a` needs `|ε| < 1`, i.e. `2|r| + 1 < p` (the paper leaves both implicit). The strict
inequality on `ε` is wrong: `ε = (2r + b)/p` with `b = p mod 2`, so `|ε| = (2|r| + 1)/p` when
`r ≥ 0` and `p` is odd (e.g. `p = 3`, `r = 0`, `m = 0`, `c = 3q`: `ε = 1/3`); we prove `≤`.
`c` may be negative (`BD_γ` extended by sign); `|c| < 2^γ`. -/
theorem lemma_8 {p γ η : ℕ} (hη : 2 ≤ η) (hηγ : η ≤ γ + 2) (hp : 2 ^ (η - 1) ≤ p) {c q r : ℤ}
    {m : ZMod 2} (hc : c = q * p + r + halfP p * (m.val : ℤ)) (hcγ : |c| < 2 ^ γ)
    (hr : 2 * |r| + 1 < p) :
    ∃ (a : ℤ) (ε : ℚ), ∑ i : Fin γ, (bd γ c i : ℚ) * u p i = 2 * a + (m.val : ℚ) + ε ∧
      2 * |a| ≤ (γ : ℤ) - η + 4 ∧ |ε| ≤ (2 * |(r : ℚ)| + 1) / p := by
  have hp0 : (0 : ℚ) < p := by
    have : (0 : ℤ) < p := by have := abs_nonneg r; linarith
    exact_mod_cast this
  -- `u_i = 2^{i+1}/p − 2 k_i`
  have hk : ∀ i : ℕ, ∃ k : ℤ, u p i = (2 : ℚ) ^ (i + 1) / p - 2 * k := fun i => cmod_eq_sub _ _
  choose k hk using hk
  set mv : ℤ := (m.val : ℤ)
  have hmv0 : 0 ≤ mv := by positivity
  have hmv1 : mv ≤ 1 := by simp only [mv]; exact_mod_cast val_le_one m
  have hb := two_mul_halfP p
  set b := (p : ℤ) % 2
  have hb0 : 0 ≤ b := Int.emod_nonneg _ (by norm_num)
  have hb1 : b ≤ 1 := by omega
  set K : ℤ := ∑ i : Fin γ, bd γ c i * k i
  set ε : ℚ := (2 * r + b * mv : ℤ) / p
  refine ⟨q - K, ε, ?_, ?_, ?_⟩
  · have hsum : ∑ i : Fin γ, (bd γ c i : ℚ) * u p i
        = 2 * (∑ i : Fin γ, (bd γ c i : ℚ) * 2 ^ (i : ℕ)) / p - 2 * K := by
      simp only [hk, K]; push_cast
      rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp; ring
    have hc' : (∑ i : Fin γ, (bd γ c i : ℚ) * 2 ^ (i : ℕ)) = c := by
      exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) (sum_bd_mul_pow hcγ)
    rw [hsum, hc', hc]
    have : (2 * halfP p : ℚ) = p + b := by exact_mod_cast hb
    simp only [ε, mv]; push_cast
    field_simp
    linear_combination (m.val : ℚ) * this
  · -- `|2a| ≤ |U| + m + |ε| < (γ − η + 3) + 1 + 1`
    have hε1 : |ε| < 1 := by
      simp only [ε]
      rw [abs_div, abs_of_pos hp0, div_lt_one hp0]
      have : |2 * r + b * mv| ≤ 2 * |r| + 1 := by
        calc _ ≤ |2 * r| + |b * mv| := abs_add_le _ _
          _ ≤ _ := by
            rw [abs_mul, abs_two, abs_mul, abs_of_nonneg hb0, abs_of_nonneg hmv0]
            nlinarith
      exact_mod_cast lt_of_le_of_lt this hr
    have hU : |∑ i : Fin γ, (bd γ c i : ℚ) * u p i| < (γ : ℚ) - η + 3 := by
      calc _ ≤ ∑ i : Fin γ, |(bd γ c i : ℚ) * u p i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin γ, |u p i| := Finset.sum_le_sum fun i _ => by
            rw [abs_mul]
            have : |(bd γ c i : ℚ)| ≤ 1 := by exact_mod_cast abs_bd_le γ c i
            nlinarith [abs_nonneg (u p i)]
        _ < _ := sum_abs_u_lt hη hηγ hp
    -- the identity from the first part
    have hid : ∑ i : Fin γ, (bd γ c i : ℚ) * u p i = 2 * ((q - K : ℤ) : ℚ) + mv + ε := by
      have hsum : ∑ i : Fin γ, (bd γ c i : ℚ) * u p i
          = 2 * (∑ i : Fin γ, (bd γ c i : ℚ) * 2 ^ (i : ℕ)) / p - 2 * K := by
        simp only [hk, K]; push_cast
        rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp; ring
      have hc' : (∑ i : Fin γ, (bd γ c i : ℚ) * 2 ^ (i : ℕ)) = c := by
        exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) (sum_bd_mul_pow hcγ)
      rw [hsum, hc', hc]
      have : (2 * halfP p : ℚ) = p + b := by exact_mod_cast hb
      simp only [ε, mv]; push_cast
      field_simp
      linear_combination (m.val : ℚ) * this
    have h2a : 2 * |((q - K : ℤ) : ℚ)| < (γ : ℚ) - η + 5 := by
      have : 2 * ((q - K : ℤ) : ℚ) = (∑ i : Fin γ, (bd γ c i : ℚ) * u p i) - mv - ε := by
        rw [hid]; ring
      have hmvq : |(mv : ℚ)| ≤ 1 := by
        rw [abs_of_nonneg (by exact_mod_cast hmv0)]; exact_mod_cast hmv1
      calc 2 * |((q - K : ℤ) : ℚ)| = |(∑ i : Fin γ, (bd γ c i : ℚ) * u p i) - mv - ε| := by
            rw [← this, abs_mul, abs_two]
        _ ≤ |∑ i : Fin γ, (bd γ c i : ℚ) * u p i| + |(mv : ℚ)| + |ε| := by
            calc _ ≤ |(∑ i : Fin γ, (bd γ c i : ℚ) * u p i) - mv| + |ε| := abs_sub _ _
              _ ≤ _ := by gcongr; exact abs_sub _ _
        _ < _ := by linarith
    have : 2 * |q - K| < (γ : ℤ) - η + 5 := by exact_mod_cast h2a
    omega
  · simp only [ε]
    rw [abs_div, abs_of_pos hp0]
    gcongr
    push_cast
    have hbm : (0 : ℤ) ≤ b * mv ∧ b * mv ≤ 1 := ⟨mul_nonneg hb0 hmv0, by nlinarith⟩
    have hbm' : |(b : ℚ) * mv| ≤ 1 := by
      rw [abs_le]; constructor
      · have : (0 : ℚ) ≤ b * mv := by exact_mod_cast hbm.1
        linarith
      · exact_mod_cast hbm.2
    calc |2 * (r : ℚ) + b * mv| ≤ |2 * (r : ℚ)| + |(b : ℚ) * mv| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_two]; linarith

lemma zmod2_val_mul (m₁ m₂ : ZMod 2) : ((m₁ * m₂).val : ℤ) = (m₁.val : ℤ) * m₂.val := by
  rcases zmod2_cases m₁ with rfl | rfl <;> rcases zmod2_cases m₂ with rfl | rfl <;> rfl

lemma abs_add_sub_add_le (a b c d : ℚ) : |a + b - c + d| ≤ |a| + |b| + |c| + |d| := by
  calc _ ≤ |a + b - c| + |d| := abs_add_le _ _
    _ ≤ |a + b| + |c| + |d| := by gcongr; exact abs_sub _ _
    _ ≤ _ := by gcongr; exact abs_add_le _ _

lemma abs_double_sum_le {γ : ℕ} (f : Fin γ → Fin γ → ℚ) {B : ℚ} (h : ∀ i j, |f i j| ≤ B) :
    |∑ i, ∑ j, f i j| ≤ γ ^ 2 * B := by
  calc _ ≤ ∑ i, |∑ j, f i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin γ, ∑ _j : Fin γ, B :=
        Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => h i j)
    _ = _ := by simp; ring

set_option maxHeartbeats 1600000 in
/-- **Lemma 9, general form** (multiplication noise, [CS15, §4.2]). For any `y` output by
SHE.MultKeyGen (`|r*_{i,j}| < 2^ρ`) with entries `|y_{i,j}| ≤ Y`, and inputs as in Lemma 8,
`SHE.Mult_{x_0,y}(c_1, c_2) = pq + r + ⌊p/2⌉m_1m_2` with
`|r| ≤ γ²(2^ρ − 1/2) + (γ − η + 6)(|r_1| + |r_2|) + (γ − η + 6) + |k|(2^ρ − 1)`, where `k` is the
multiple of `x_0` removed by the reduction, `2|k|·x_0 ≤ x_0 + 2γ²Y`. -/
theorem mult_noise {p γ η ρ : ℕ} (hη : 2 ≤ η) (hηγ : η ≤ γ + 2) (hp : 2 ^ (η - 1) ≤ p)
    {x0 q0 r0 : ℤ} (hx0 : 0 < x0) (h0 : x0 = q0 * p + r0) (hr0 : |r0| < 2 ^ ρ)
    {qs rs : Fin γ → Fin γ → ℤ} (hrs : ∀ i j, |rs i j| < 2 ^ ρ) {Y : ℚ}
    (hY : ∀ i j, |(multKey p qs rs i j : ℚ)| ≤ Y)
    {c₁ c₂ Q₁ Q₂ r₁ r₂ : ℤ} {m₁ m₂ : ZMod 2}
    (hc₁ : c₁ = Q₁ * p + r₁ + halfP p * (m₁.val : ℤ)) (hc₂ : c₂ = Q₂ * p + r₂ + halfP p * (m₂.val : ℤ))
    (hγ₁ : |c₁| < 2 ^ γ) (hγ₂ : |c₂| < 2 ^ γ) (hr₁ : 2 * |r₁| + 1 < p) (hr₂ : 2 * |r₂| + 1 < p) :
    ∃ r k : ℤ, IsEncOf p (mult x0 (multKey p qs rs) c₁ c₂) r (m₁ * m₂) ∧
      2 * |(k : ℚ)| * x0 ≤ x0 + 2 * γ ^ 2 * Y ∧
      (|r| : ℚ) ≤ γ ^ 2 * (2 ^ ρ - 1 / 2) + ((γ : ℚ) - η + 6) * (|(r₁ : ℚ)| + |(r₂ : ℚ)|)
        + ((γ : ℚ) - η + 6) + |(k : ℚ)| * (2 ^ ρ - 1) := by
  obtain ⟨a₁, ε₁, hU₁, ha₁, hε₁⟩ := lemma_8 hη hηγ hp hc₁ hγ₁ hr₁
  obtain ⟨a₂, ε₂, hU₂, ha₂, hε₂⟩ := lemma_8 hη hηγ hp hc₂ hγ₂ hr₂
  set y := multKey p qs rs
  set β : Fin γ → Fin γ → ℤ := fun i j => bd γ c₁ i * bd γ c₂ j
  set S : ℤ := ∑ i, ∑ j, β i j * y i j with hS
  obtain ⟨k, hk, hk1, hk2⟩ := centered_x0 hx0 S
  have hp0 : (0 : ℚ) < p := by
    have : (0 : ℤ) < p := by have := abs_nonneg r₁; linarith
    exact_mod_cast this
  set mv₁ : ℤ := (m₁.val : ℤ)
  set mv₂ : ℤ := (m₂.val : ℤ)
  have hmv₁ : 0 ≤ mv₁ ∧ mv₁ ≤ 1 := ⟨by positivity, by simp only [mv₁]; exact_mod_cast val_le_one m₁⟩
  have hmv₂ : 0 ≤ mv₂ ∧ mv₂ ≤ 1 := ⟨by positivity, by simp only [mv₂]; exact_mod_cast val_le_one m₂⟩
  have hb := two_mul_halfP p
  set b := (p : ℤ) % 2
  have hb0 : 0 ≤ b := Int.emod_nonneg _ (by norm_num)
  have hb1 : b ≤ 1 := by omega
  -- rounding errors of the key entries
  set δ : Fin γ → Fin γ → ℚ := fun i j =>
    (round ((p : ℚ) / 2 * (u p i * u p j)) : ℚ) - (p : ℚ) / 2 * (u p i * u p j)
  have hδ : ∀ i j, |δ i j| ≤ 1 / 2 := fun i j => by
    simp only [δ]; rw [abs_sub_comm]; exact abs_sub_round _
  set A : ℤ := 2 * a₁ * a₂ + a₁ * mv₂ + a₂ * mv₁
  set Qint : ℤ := (∑ i, ∑ j, β i j * qs i j) + A + k * q0
  refine ⟨mult x0 y c₁ c₂ - Qint * p - halfP p * ((m₁ * m₂).val : ℤ), k,
    ⟨Qint, by ring⟩, ?_, ?_⟩
  · -- the reduction multiple
    have hSY : |(S : ℚ)| ≤ γ ^ 2 * Y := by
      simp only [hS]; push_cast
      refine abs_double_sum_le _ fun i j => ?_
      rw [abs_mul]
      have hβ : |((β i j : ℤ) : ℚ)| ≤ 1 := by
        have : |β i j| ≤ 1 := by
          simp only [β]; rw [abs_mul]
          exact mul_le_one₀ (abs_bd_le γ c₁ i) (abs_nonneg _) (abs_bd_le γ c₂ j)
        exact_mod_cast this
      have := hY i j
      nlinarith [abs_nonneg ((y i j : ℤ) : ℚ)]
    have e1 : ((k * x0 : ℤ) : ℚ) = (centered ((S : ℤ) : ZMod x0.toNat) : ℚ) - S := by
      rw [hk]; push_cast; ring
    have hx0q : (0 : ℚ) < x0 := by exact_mod_cast hx0
    have hk1q : -(x0 : ℚ) < 2 * (centered ((S : ℤ) : ZMod x0.toNat) : ℚ) := by exact_mod_cast hk1
    have hk2q : 2 * (centered ((S : ℤ) : ZMod x0.toNat) : ℚ) ≤ x0 := by exact_mod_cast hk2
    push_cast at e1
    have : 2 * |(k : ℚ)| * x0 = |2 * ((k : ℚ) * x0)| := by
      rw [abs_mul, abs_mul, abs_two, abs_of_pos hx0q]; ring
    rw [this, e1]
    rw [abs_le] at hSY
    rw [abs_le]; constructor <;> linarith
  · -- the noise
    have hy : ∀ i j, (y i j : ℚ) = qs i j * p + rs i j + (p : ℚ) / 2 * (u p i * u p j) + δ i j := by
      intro i j; simp only [y, multKey, δ]; push_cast; ring
    have hSq : (S : ℚ) = p * (∑ i, ∑ j, (β i j : ℚ) * qs i j)
        + (∑ i, ∑ j, (β i j : ℚ) * (rs i j + δ i j))
        + (p : ℚ) / 2 * ((∑ i : Fin γ, (bd γ c₁ i : ℚ) * u p i) * (∑ j : Fin γ, (bd γ c₂ j : ℚ) * u p j)) := by
      simp only [hS]; push_cast
      rw [Finset.sum_mul_sum]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hy]; simp only [β]; push_cast; ring
    rw [hU₁, hU₂] at hSq
    have hmult : (mult x0 y c₁ c₂ : ℚ) = S + k * x0 := by
      unfold mult; rw [show (∑ i, ∑ j, bd γ c₁ i * bd γ c₂ j * y i j : ℤ) = S from rfl, hk]; push_cast; ring
    have hbq : (2 * halfP p : ℚ) = p + b := by exact_mod_cast hb
    have hval : (((m₁ * m₂).val : ℕ) : ℚ) = (m₁.val : ℚ) * m₂.val := by
      have := zmod2_val_mul m₁ m₂; exact_mod_cast this
    -- the rational expression of the noise
    have hexpr : ((mult x0 y c₁ c₂ - Qint * p - halfP p * ((m₁ * m₂).val : ℤ) : ℤ) : ℚ)
        = (∑ i, ∑ j, (β i j : ℚ) * (rs i j + δ i j))
          + (p : ℚ) / 2 * (ε₁ * (2 * a₂ + mv₂) + ε₂ * (2 * a₁ + mv₁) + ε₁ * ε₂)
          - (b : ℚ) / 2 * (mv₁ * mv₂) + k * r0 := by
      have hhalf : (halfP p : ℚ) = (p + b) / 2 := by linarith
      simp only [Qint, A, mv₁, mv₂]
      push_cast
      rw [hmult, hSq, hval, h0, hhalf]
      push_cast
      ring
    rw [hexpr]
    -- bounds on the pieces
    have hB : (1 : ℚ) ≤ 2 ^ ρ := one_le_pow₀ (by norm_num)
    have P1 : |∑ i, ∑ j, (β i j : ℚ) * (rs i j + δ i j)| ≤ γ ^ 2 * (2 ^ ρ - 1 / 2) := by
      refine abs_double_sum_le _ fun i j => ?_
      have hβ : |(β i j : ℚ)| ≤ 1 := by
        have : |β i j| ≤ 1 := by
          simp only [β]; rw [abs_mul]
          exact mul_le_one₀ (abs_bd_le γ c₁ i) (abs_nonneg _) (abs_bd_le γ c₂ j)
        exact_mod_cast this
      have hrs' : |(rs i j : ℚ)| ≤ 2 ^ ρ - 1 := by
        have : |rs i j| ≤ 2 ^ ρ - 1 := by linarith [Int.lt_iff_add_one_le.mp (hrs i j)]
        exact_mod_cast this
      have : |(rs i j : ℚ) + δ i j| ≤ 2 ^ ρ - 1 / 2 := by
        calc _ ≤ |(rs i j : ℚ)| + |δ i j| := abs_add_le _ _
          _ ≤ _ := by linarith [hδ i j]
      rw [abs_mul]; nlinarith [abs_nonneg ((rs i j : ℚ) + δ i j)]
    have hA' : (0 : ℚ) < (γ : ℚ) - η + 5 := by
      have : (η : ℚ) ≤ γ + 2 := by exact_mod_cast hηγ
      linarith
    have ha₁q : |(2 * a₁ + mv₁ : ℚ)| ≤ (γ : ℚ) - η + 5 := by
      have : |2 * a₁ + mv₁| ≤ (γ : ℤ) - η + 5 := by
        have h1 := hmv₁
        rcases abs_cases a₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at ha₁ <;> rw [abs_le] <;>
          constructor <;> omega
      exact_mod_cast this
    have ha₂q : |(2 * a₂ + mv₂ : ℚ)| ≤ (γ : ℚ) - η + 5 := by
      have : |2 * a₂ + mv₂| ≤ (γ : ℤ) - η + 5 := by
        have h1 := hmv₂
        rcases abs_cases a₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at ha₂ <;> rw [abs_le] <;>
          constructor <;> omega
      exact_mod_cast this
    have hr₁q : 2 * |(r₁ : ℚ)| + 1 < p := by exact_mod_cast hr₁
    have hr₂q : 2 * |(r₂ : ℚ)| + 1 < p := by exact_mod_cast hr₂
    have hpε₁ : (p : ℚ) / 2 * |ε₁| ≤ |(r₁ : ℚ)| + 1 / 2 := by
      rw [le_div_iff₀ hp0] at hε₁; nlinarith
    have hpε₂ : (p : ℚ) / 2 * |ε₂| ≤ |(r₂ : ℚ)| + 1 / 2 := by
      rw [le_div_iff₀ hp0] at hε₂; nlinarith
    have hε₂1 : |ε₂| ≤ 1 := by
      rw [le_div_iff₀ hp0] at hε₂
      by_contra h; push Not at h; nlinarith [abs_nonneg ε₂]
    have P2 : (p : ℚ) / 2 * |ε₁ * (2 * a₂ + mv₂) + ε₂ * (2 * a₁ + mv₁) + ε₁ * ε₂|
        ≤ (|(r₁ : ℚ)| + 1 / 2) * ((γ : ℚ) - η + 5) + (|(r₂ : ℚ)| + 1 / 2) * ((γ : ℚ) - η + 5)
          + (|(r₁ : ℚ)| + 1 / 2) := by
      have t1 : |ε₁ * (2 * a₂ + mv₂) + ε₂ * (2 * a₁ + mv₁) + ε₁ * ε₂|
          ≤ |ε₁| * ((γ : ℚ) - η + 5) + |ε₂| * ((γ : ℚ) - η + 5) + |ε₁| := by
        calc _ ≤ |ε₁ * (2 * a₂ + mv₂) + ε₂ * (2 * a₁ + mv₁)| + |ε₁ * ε₂| := abs_add_le _ _
          _ ≤ |ε₁ * (2 * a₂ + mv₂)| + |ε₂ * (2 * a₁ + mv₁)| + |ε₁ * ε₂| := by
              gcongr; exact abs_add_le _ _
          _ ≤ _ := by
              rw [abs_mul, abs_mul, abs_mul]
              gcongr
              · exact mul_le_of_le_one_right (abs_nonneg _) hε₂1
      have hp2 : (0 : ℚ) ≤ p / 2 := by positivity
      calc _ ≤ (p : ℚ) / 2 * (|ε₁| * ((γ : ℚ) - η + 5) + |ε₂| * ((γ : ℚ) - η + 5) + |ε₁|) :=
            mul_le_mul_of_nonneg_left t1 hp2
        _ = ((p : ℚ) / 2 * |ε₁|) * ((γ : ℚ) - η + 5) + ((p : ℚ) / 2 * |ε₂|) * ((γ : ℚ) - η + 5)
            + (p : ℚ) / 2 * |ε₁| := by ring
        _ ≤ _ := by gcongr
    have P3 : |(b : ℚ) / 2 * (mv₁ * mv₂)| ≤ 1 / 2 := by
      have h1 : (0 : ℤ) ≤ b * (mv₁ * mv₂) := mul_nonneg hb0 (mul_nonneg hmv₁.1 hmv₂.1)
      have h2 : b * (mv₁ * mv₂) ≤ 1 := by nlinarith [mul_le_one₀ hmv₁.2 hmv₂.1 hmv₂.2]
      have h1' : (0 : ℚ) ≤ b * (mv₁ * mv₂) := by exact_mod_cast h1
      have h2' : (b : ℚ) * (mv₁ * mv₂) ≤ 1 := by exact_mod_cast h2
      rw [abs_le]; constructor <;> nlinarith
    have P4 : |(k : ℚ) * r0| ≤ |(k : ℚ)| * (2 ^ ρ - 1) := by
      rw [abs_mul]
      have : |(r0 : ℚ)| ≤ 2 ^ ρ - 1 := by
        have : |r0| ≤ 2 ^ ρ - 1 := by linarith [Int.lt_iff_add_one_le.mp hr0]
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    have hp2 : (0 : ℚ) ≤ p / 2 := by positivity
    have tri := abs_add_sub_add_le (∑ i, ∑ j, (β i j : ℚ) * (rs i j + δ i j))
      ((p : ℚ) / 2 * (ε₁ * (2 * a₂ + mv₂) + ε₂ * (2 * a₁ + mv₁) + ε₁ * ε₂))
      ((b : ℚ) / 2 * (mv₁ * mv₂)) ((k : ℚ) * r0)
    rw [abs_mul (p / 2 : ℚ), abs_of_nonneg hp2] at tri
    have := abs_nonneg (r₁ : ℚ)
    have := abs_nonneg (r₂ : ℚ)
    linarith

/-- **Lemma 9** ([CS15, §4.2]): "Given `c_1, c_2 ∈ ℤ ∩ (−x_0/2, x_0/2]` satisfying
`c_i = r_i + ⌊p/2⌉m_i mod p`, we have `[⟨BD_γ(c_1) ⊗ BD_γ(c_2), y⟩]_{x_0} = pq + r + ⌊p/2⌉m_1m_2`
for some `q, r ∈ ℤ` with `|r| < (γ − η + 6)(|r_1| + |r_2|) + γ²·2^{ρ+1}`."

The proof takes the reduction multiple `k ∈ [−1, γ²]`, which needs the entries of `y` to be at
most `x_0` (we assume `|y_{i,j}| ≤ x_0`); the paper's `y_{i,j}` are AGCD samples of size up to `X`
and are not reduced mod `x_0`, so this fails in general. **Counterexample** to the lemma
without it (and to Theorem 4): `p = 2^16 − 3` (`η = 16`), `ρ = 1`, `γ = 23`, `X = 2^23`,
`τ = 1`, `x_0 = x_1 = p + 1` (`q_0 = q_1 = 1`, `r_0 = r_1 = 1`), `q*_{i,j} = ⌊(X − 1)/p⌋ = 128`,
`r*_{i,j} = 0`; `c_1 = c_2 = ⌊p/2⌉ = 2^15 − 1 = AHE.Enc_pk(1)` with `S = ∅` (`r_i = 0`). Then
`k = −28800` and the noise of `SHE.Mult` is `−28800 mod p`, while the bound is
`γ²·2^{ρ+1} = 2116`; the product decrypts to `0`, although the condition of Theorem 4 holds for
`L = 1` (`η − ρ = 15 ≥ 13.12`). `mult_noise` is the correct general statement. -/
theorem lemma_9 {p γ η ρ : ℕ} (hη : 2 ≤ η) (hηγ : η ≤ γ + 2) (hγ : 3 ≤ γ) (hp : 2 ^ (η - 1) ≤ p)
    {x0 q0 r0 : ℤ} (hx0 : 0 < x0) (h0 : x0 = q0 * p + r0) (hr0 : |r0| < 2 ^ ρ)
    {qs rs : Fin γ → Fin γ → ℤ} (hrs : ∀ i j, |rs i j| < 2 ^ ρ)
    (hY : ∀ i j, |multKey p qs rs i j| ≤ x0)
    {c₁ c₂ Q₁ Q₂ r₁ r₂ : ℤ} {m₁ m₂ : ZMod 2}
    (hc₁ : c₁ = Q₁ * p + r₁ + halfP p * (m₁.val : ℤ)) (hc₂ : c₂ = Q₂ * p + r₂ + halfP p * (m₂.val : ℤ))
    (hγ₁ : |c₁| < 2 ^ γ) (hγ₂ : |c₂| < 2 ^ γ) (hr₁ : 2 * |r₁| + 1 < p) (hr₂ : 2 * |r₂| + 1 < p) :
    ∃ r : ℤ, IsEncOf p (mult x0 (multKey p qs rs) c₁ c₂) r (m₁ * m₂) ∧
      (|r| : ℚ) < ((γ : ℚ) - η + 6) * (|(r₁ : ℚ)| + |(r₂ : ℚ)|) + γ ^ 2 * 2 ^ (ρ + 1) := by
  obtain ⟨r, k, hr, hk, hrb⟩ := mult_noise (Y := x0) hη hηγ hp hx0 h0 hr0 hrs
    (fun i j => by exact_mod_cast hY i j) hc₁ hc₂ hγ₁ hγ₂ hr₁ hr₂
  refine ⟨r, hr, lt_of_le_of_lt hrb ?_⟩
  have hx0q : (0 : ℚ) < x0 := by exact_mod_cast hx0
  have hk' : 2 * |(k : ℚ)| ≤ 1 + 2 * γ ^ 2 := by
    have : 2 * |(k : ℚ)| * x0 ≤ (1 + 2 * γ ^ 2) * x0 := by linarith
    exact le_of_mul_le_mul_right this hx0q
  have hk'' : |(k : ℚ)| ≤ γ ^ 2 := by
    have : 2 * |k| ≤ 1 + 2 * (γ : ℤ) ^ 2 := by exact_mod_cast hk'
    have : |k| ≤ (γ : ℤ) ^ 2 := by omega
    exact_mod_cast this
  have hB : (1 : ℚ) ≤ 2 ^ ρ := one_le_pow₀ (by norm_num)
  have hγq : (3 : ℚ) ≤ γ := by exact_mod_cast hγ
  have hηq : (2 : ℚ) ≤ η := by exact_mod_cast hη
  have : |(k : ℚ)| * (2 ^ ρ - 1) ≤ γ ^ 2 * (2 ^ ρ - 1) :=
    mul_le_mul_of_nonneg_right hk'' (by linarith)
  have hγ2 : 3 * (γ : ℚ) ≤ γ ^ 2 := by nlinarith
  rw [pow_succ (2 : ℚ) ρ]
  nlinarith [abs_nonneg (r₁ : ℚ), abs_nonneg (r₂ : ℚ)]

end FheSchemes.CS15
