/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Chebyshev

/-!
# A special case of the leftover hash lemma ([Reg05, Claim 5.3])

Let `G` be a finite abelian group and `g = (g_1, …, g_l) ∈ G^l`. Let `P_g` be the distribution of
the sum of a uniformly random subset of `g_1, …, g_l`:
`P_g(h) = 2^{-l}·#{b ∈ {0,1}^l | Σ b_i g_i = h}`.

**[Reg05, Claim 5.3].** `Exp_g [ Σ_h |P_g(h) - 1/|G|| ] ≤ √(|G| / 2^l)`, the expectation being
over uniform `g ∈ G^l`.

We follow the paper's proof: compute the collision probability `Σ_h P_g(h)²`, use that two
different subsets collide with probability exactly `1/|G|` over `g`, and apply
Cauchy–Schwarz twice. Everything here is a statement about finite sums of reals; the
`PMF` form is derived where it is used.
-/

open Finset

namespace FheSchemes.LeftoverHash

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {l : ℕ}

/-- **Definition.** `Σ_i b_i·g_i`, the sum of the subset of `g` selected by `b`. -/
def subsetSum (g : Fin l → G) (b : Fin l → Bool) : G := ∑ i, if b i then g i else 0

/-- **Definition** (`P_g` of [Reg05, Claim 5.3]). -/
noncomputable def dist (g : Fin l → G) (h : G) : ℝ :=
  (#{b | subsetSum g b = h} : ℝ) / 2 ^ l

lemma card_bool_fun : Fintype.card (Fin l → Bool) = 2 ^ l := by simp

omit [AddCommGroup G] in
lemma sum_card_fiber {α : Type*} [Fintype α] (f : α → G) :
    ∑ h : G, (#{a | f a = h} : ℝ) = Fintype.card α := by
  have := (card_eq_sum_card_fiberwise (s := (univ : Finset α)) (t := (univ : Finset G))
    (f := f) (fun _ _ => mem_univ _))
  rw [card_univ] at this
  rw [this]; push_cast
  rfl

/-- `P_g` is a probability distribution. -/
lemma sum_dist (g : Fin l → G) : ∑ h, dist g h = 1 := by
  simp only [dist]
  rw [← Finset.sum_div, sum_card_fiber, card_bool_fun]
  push_cast
  exact div_self (by positivity)

/-- `Σ_h #{b | Σ b g = h}² = #{(b, b') | Σ b g = Σ b' g}`. -/
lemma sum_card_sq (g : Fin l → G) :
    ∑ h, (#{b | subsetSum g b = h} : ℝ) ^ 2
      = #{p : (Fin l → Bool) × (Fin l → Bool) | subsetSum g p.1 = subsetSum g p.2} := by
  have := card_eq_sum_card_fiberwise
    (s := ({p : (Fin l → Bool) × (Fin l → Bool) | subsetSum g p.1 = subsetSum g p.2} : Finset _))
    (t := (univ : Finset G)) (f := fun p => subsetSum g p.1) (fun _ _ => mem_univ _)
  rw [this]; push_cast
  refine sum_congr rfl fun h _ => ?_
  rw [sq]
  norm_cast
  rw [← card_product]
  congr 1
  ext p
  simp only [mem_product, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm.trans h2⟩

omit [Fintype G] [DecidableEq G] in
lemma subsetSum_add (g g' : Fin l → G) (b : Fin l → Bool) :
    subsetSum (g + g') b = subsetSum g b + subsetSum g' b := by
  simp only [subsetSum, ← sum_add_distrib, Pi.add_apply]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

omit [Fintype G] [DecidableEq G] in
lemma subsetSum_single (i₀ : Fin l) (δ : G) (b : Fin l → Bool) :
    subsetSum (Pi.single i₀ δ) b = if b i₀ then δ else 0 := by
  simp only [subsetSum]
  rw [sum_eq_single i₀]
  · simp
  · intro i _ hi; simp [hi]
  · simp

/-- **Lemma** ([Reg05, Claim 5.3, proof]). For `b ≠ b'`, `Pr_g[Σ b_i g_i = Σ b'_i g_i] = 1/|G|`,
stated as a count: `#{g | collision} · |G| = |G|^l`. -/
theorem card_collide_mul (b b' : Fin l → Bool) (hb : b ≠ b') :
    #{g : Fin l → G | subsetSum g b = subsetSum g b'} * Fintype.card G
      = Fintype.card G ^ l := by
  obtain ⟨i₀, hi⟩ : ∃ i, b i ≠ b' i := Function.ne_iff.mp hb
  set f : (Fin l → G) → G := fun g => subsetSum g b - subsetSum g b' with hfdef
  have hf : ∀ g δ, f (g + Pi.single i₀ δ) = f g + (if b i₀ then δ else -δ) := by
    intro g δ
    simp only [hfdef, subsetSum_add, subsetSum_single]
    cases hb₀ : b i₀ <;> cases hb₀' : b' i₀ <;> simp_all <;> abel
  have hfib : ∀ y, #{g | f g = y} = #{g | f g = 0} := by
    intro y
    set v : Fin l → G := Pi.single i₀ (if b i₀ then y else -y)
    have hv : ∀ g, f (g + v) = f g + y := by
      intro g; rw [hf]; congr 1; split_ifs <;> simp
    refine card_bij (fun g _ => g - v) ?_ ?_ ?_
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg ⊢
      have := hv (g - v); rw [sub_add_cancel, hg] at this
      exact (add_eq_right.mp this.symm)
    · intro g _ g' _ h; exact sub_left_inj.mp h
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg
      exact ⟨g + v, by simp [hv, hg], by simp⟩
  have htot : ∑ y : G, #{g | f g = y} = Fintype.card G ^ l := by
    have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin l → G))) (t := (univ : Finset G))
      (f := f) (fun _ _ => mem_univ _)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin] at this
    rw [this]
  have hset : #{g : Fin l → G | subsetSum g b = subsetSum g b'} = #{g | f g = 0} := by
    congr 1; ext g; simp [hfdef, sub_eq_zero]
  rw [hset, ← htot]
  simp_rw [hfib]
  rw [sum_const, card_univ, smul_eq_mul, mul_comm]


/-- The number of pairs `(b, b')` with `b = b'` is `2^l`. -/
lemma card_diag_pairs :
    #{p : (Fin l → Bool) × (Fin l → Bool) | p.1 = p.2} = 2 ^ l := by
  have := Finset.diag_card (univ : Finset (Fin l → Bool))
  rw [diag_eq_filter, univ_product_univ, card_univ, card_bool_fun] at this
  exact this

/-- **Lemma** ([Reg05, Claim 5.3, proof], summed collision count). Summed over all `g ∈ G^l`,
the number of colliding pairs `(b, b')` satisfies
`(Σ_g #{(b,b') | Σ b g = Σ b' g})·|G| ≤ 2^l·|G|^l·|G| + 4^l·|G|^l`. -/
theorem sum_card_collide_mul_le :
    (∑ g : Fin l → G,
        #{p : (Fin l → Bool) × (Fin l → Bool) | subsetSum g p.1 = subsetSum g p.2})
        * Fintype.card G
      ≤ 2 ^ l * Fintype.card G ^ l * Fintype.card G
          + 2 ^ l * 2 ^ l * Fintype.card G ^ l := by
  set K := Fintype.card G
  -- swap the two counts
  have hswap : (∑ g : Fin l → G,
      #{p : (Fin l → Bool) × (Fin l → Bool) | subsetSum g p.1 = subsetSum g p.2})
      = ∑ p : (Fin l → Bool) × (Fin l → Bool), #{g : Fin l → G | subsetSum g p.1 = subsetSum g p.2} := by
    simp only [card_filter]
    exact sum_comm
  rw [hswap, sum_mul]
  have hterm : ∀ p : (Fin l → Bool) × (Fin l → Bool),
      #{g : Fin l → G | subsetSum g p.1 = subsetSum g p.2} * K
        ≤ (if p.1 = p.2 then K ^ l * K else 0) + K ^ l := by
    intro p
    by_cases hp : p.1 = p.2
    · have hc : #{g : Fin l → G | subsetSum g p.1 = subsetSum g p.2} = K ^ l := by
        rw [hp]; simp [K]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hp), hc]; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hp), zero_add, card_collide_mul _ _ hp]
  refine (sum_le_sum fun p _ => hterm p).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_diag_pairs, card_univ,
    Fintype.card_prod, card_bool_fun, smul_eq_mul, smul_eq_mul]
  ring_nf; exact le_rfl

/-- **Lemma** ([Reg05, Claim 5.3, proof]). The expected collision probability:
`Σ_g Σ_h P_g(h)² ≤ |G|^l·(1/2^l + 1/|G|)`. -/
theorem sum_sum_dist_sq_le :
    ∑ g : Fin l → G, ∑ h, dist g h ^ 2
      ≤ (Fintype.card G : ℝ) ^ l * (1 / 2 ^ l + 1 / Fintype.card G) := by
  have hK : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hN : (0 : ℝ) < 2 ^ l := by positivity
  have hrw : ∀ g : Fin l → G, ∑ h, dist g h ^ 2
      = (#{p : (Fin l → Bool) × (Fin l → Bool) | subsetSum g p.1 = subsetSum g p.2} : ℝ)
          / (2 ^ l * 2 ^ l) := by
    intro g
    simp only [dist, div_pow]
    rw [← Finset.sum_div, sum_card_sq]; ring
  simp_rw [hrw]
  rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
  have hnat := sum_card_collide_mul_le (G := G) (l := l)
  have hreal : (∑ g : Fin l → G,
      (#{p : (Fin l → Bool) × (Fin l → Bool) | subsetSum g p.1 = subsetSum g p.2} : ℝ))
        * Fintype.card G
      ≤ 2 ^ l * (Fintype.card G : ℝ) ^ l * Fintype.card G
          + 2 ^ l * 2 ^ l * (Fintype.card G : ℝ) ^ l := by exact_mod_cast hnat
  have key : (∑ g : Fin l → G,
      (#{p : (Fin l → Bool) × (Fin l → Bool) | subsetSum g p.1 = subsetSum g p.2} : ℝ))
      ≤ 2 ^ l * (Fintype.card G : ℝ) ^ l
          + 2 ^ l * 2 ^ l * (Fintype.card G : ℝ) ^ l / Fintype.card G := by
    rw [← sub_nonneg] at hreal ⊢
    have : 2 ^ l * (Fintype.card G : ℝ) ^ l
          + 2 ^ l * 2 ^ l * (Fintype.card G : ℝ) ^ l / Fintype.card G
          - ∑ g : Fin l → G,
            (#{p : (Fin l → Bool) × (Fin l → Bool) | subsetSum g p.1 = subsetSum g p.2} : ℝ)
        = (2 ^ l * (Fintype.card G : ℝ) ^ l * Fintype.card G
            + 2 ^ l * 2 ^ l * (Fintype.card G : ℝ) ^ l
            - (∑ g : Fin l → G,
              (#{p : (Fin l → Bool) × (Fin l → Bool) | subsetSum g p.1 = subsetSum g p.2} : ℝ))
              * Fintype.card G) / Fintype.card G := by
      field_simp
    rw [this]; positivity
  refine key.trans (le_of_eq ?_)
  field_simp

/-- `Σ_h (P_g(h) - 1/|G|)² = Σ_h P_g(h)² - 1/|G|`. -/
lemma sum_sq_sub_eq (g : Fin l → G) :
    ∑ h, (dist g h - 1 / Fintype.card G) ^ 2 = ∑ h, dist g h ^ 2 - 1 / Fintype.card G := by
  have hK : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_dist,
    sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- `Σ_{i ∈ s} f i ≤ √(#s · Σ_{i ∈ s} f i²)` (Cauchy–Schwarz). -/
lemma sum_le_sqrt_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, f i ≤ √(#s * ∑ i ∈ s, f i ^ 2) :=
  (le_abs_self _).trans (Real.abs_le_sqrt (sq_sum_le_card_mul_sum_sq))

/-- **Theorem** ([Reg05, Claim 5.3], a special case of the leftover hash lemma).
`Exp_g [ Σ_h |P_g(h) - 1/|G|| ] ≤ √(|G|/2^l)` for uniform `g ∈ G^l`. -/
theorem expected_statDist_le :
    (∑ g : Fin l → G, ∑ h, |dist g h - 1 / Fintype.card G|) / (Fintype.card G : ℝ) ^ l
      ≤ √(Fintype.card G / 2 ^ l) := by
  set K : ℝ := (Fintype.card G : ℝ) with hKdef
  have hK : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have hKl : 0 < K ^ l := by positivity
  set X : (Fin l → G) → ℝ := fun g => ∑ h, (dist g h - 1 / K) ^ 2 with hX
  have hX0 : ∀ g, 0 ≤ X g := fun g => sum_nonneg fun _ _ => sq_nonneg _
  -- first Cauchy–Schwarz, over `h`
  have h1 : ∀ g : Fin l → G, ∑ h, |dist g h - 1 / K| ≤ √(K * X g) := by
    intro g
    have := sum_le_sqrt_card_mul_sum_sq (univ : Finset G) (fun h => |dist g h - 1 / K|)
    simpa [sq_abs, hX, hKdef] using this
  -- second Cauchy–Schwarz, over `g`
  have h2 : ∑ g : Fin l → G, √(K * X g) ≤ √(K ^ l * ∑ g : Fin l → G, K * X g) := by
    have := sum_le_sqrt_card_mul_sum_sq (univ : Finset (Fin l → G)) (fun g => √(K * X g))
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at this
    rwa [sum_congr rfl fun g _ => Real.sq_sqrt (mul_nonneg hK.le (hX0 g))] at this
  -- the collision bound
  have h3 : ∑ g : Fin l → G, K * X g ≤ K * (K ^ l / 2 ^ l) := by
    rw [← mul_sum]
    gcongr
    have hXeq : ∀ g, X g = ∑ h, dist g h ^ 2 - 1 / K := fun g => sum_sq_sub_eq g
    rw [sum_congr rfl fun g _ => hXeq g, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    have := sum_sum_dist_sq_le (G := G) (l := l)
    rw [← hKdef] at this
    have e : K ^ l * (1 / 2 ^ l + 1 / K) = K ^ l / 2 ^ l + K ^ l * (1 / K) := by ring
    linarith
  rw [div_le_iff₀ hKl]
  calc ∑ g : Fin l → G, ∑ h, |dist g h - 1 / K|
      ≤ ∑ g : Fin l → G, √(K * X g) := sum_le_sum fun g _ => h1 g
    _ ≤ √(K ^ l * ∑ g : Fin l → G, K * X g) := h2
    _ ≤ √(K ^ l * (K * (K ^ l / 2 ^ l))) := by gcongr
    _ = √(K / 2 ^ l) * K ^ l := by
      rw [show K ^ l * (K * (K ^ l / 2 ^ l)) = (K / 2 ^ l) * (K ^ l) ^ 2 by ring,
        Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hKl.le]

/-- Grouping a sum over subsets by the value of the subset sum. -/
lemma sum_subsetSum_eq (g : Fin l → G) (d : G → ℝ) :
    ∑ b, d (subsetSum g b) = 2 ^ l * ∑ h, dist g h * d h := by
  rw [← sum_fiberwise univ (fun b => subsetSum g b) (fun b => d (subsetSum g b)), mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2], sum_const, nsmul_eq_mul, dist]
  field_simp

/-- `Σ_h (P_g(h) - 1/|G|) = 0`. -/
lemma sum_dist_sub (g : Fin l → G) : ∑ h, (dist g h - 1 / Fintype.card G) = 0 := by
  have hK : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  rw [sum_sub_distrib, sum_dist, sum_const, card_univ, nsmul_eq_mul]
  field_simp; ring

/-- **Theorem** ([Reg05, Claim 5.3] applied to a test). For any `[0,1]`-valued test `d`,
the average of `d(g, Σ_{i∈S} g_i)` over uniform `g ∈ G^l` and uniform `S ⊆ [l]` is within
`½·√(|G|/2^l)` of the average of `d(g, h)` over uniform `g ∈ G^l`, `h ∈ G`. -/
theorem abs_avg_sub_le (d : (Fin l → G) → G → ℝ) (hd0 : ∀ g h, 0 ≤ d g h)
    (hd1 : ∀ g h, d g h ≤ 1) :
    |(∑ g : Fin l → G, ∑ b : Fin l → Bool, d g (subsetSum g b))
          / ((Fintype.card G : ℝ) ^ l * 2 ^ l)
        - (∑ g : Fin l → G, ∑ h, d g h) / ((Fintype.card G : ℝ) ^ l * Fintype.card G)|
      ≤ √(Fintype.card G / 2 ^ l) / 2 := by
  set K : ℝ := (Fintype.card G : ℝ) with hKdef
  have hK : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have hKl : 0 < K ^ l := by positivity
  have hN : (0 : ℝ) < 2 ^ l := by positivity
  have hdiff : (∑ g : Fin l → G, ∑ b : Fin l → Bool, d g (subsetSum g b)) / (K ^ l * 2 ^ l)
        - (∑ g : Fin l → G, ∑ h, d g h) / (K ^ l * K)
      = (∑ g : Fin l → G, ∑ h, (dist g h - 1 / K) * (d g h - 1 / 2)) / K ^ l := by
    have e1 : ∀ g : Fin l → G, ∑ h, (dist g h - 1 / K) * (d g h - 1 / 2)
        = ∑ h, dist g h * d g h - (∑ h, d g h) / K := by
      intro g
      have h0 := sum_dist_sub (G := G) g
      rw [← hKdef] at h0
      have : ∑ h, (dist g h - 1 / K) * (d g h - 1 / 2)
          = ∑ h, (dist g h - 1 / K) * d g h - (∑ h, (dist g h - 1 / K)) / 2 := by
        rw [sum_div, ← sum_sub_distrib]; refine sum_congr rfl fun h _ => by ring
      rw [this, h0, sum_div, ← sum_sub_distrib, zero_div, sub_zero]
      refine sum_congr rfl fun h _ => by ring
    simp_rw [e1, fun g => sum_subsetSum_eq (G := G) g (d g)]
    rw [sum_sub_distrib, ← mul_sum, ← sum_div]
    field_simp
  rw [hdiff, abs_div, abs_of_pos hKl, div_le_iff₀ hKl]
  have hmain := expected_statDist_le (G := G) (l := l)
  rw [← hKdef, div_le_iff₀ hKl] at hmain
  calc |∑ g : Fin l → G, ∑ h, (dist g h - 1 / K) * (d g h - 1 / 2)|
      ≤ ∑ g : Fin l → G, ∑ h, |dist g h - 1 / K| * (1 / 2) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ => ?_)
        rw [abs_mul]
        gcongr
        rw [abs_le]; constructor <;> linarith [hd0 g h, hd1 g h]
    _ = (∑ g : Fin l → G, ∑ h, |dist g h - 1 / K|) / 2 := by
        rw [sum_div]; refine sum_congr rfl fun g _ => ?_
        rw [sum_div]; refine sum_congr rfl fun h _ => by ring
    _ ≤ √(K / 2 ^ l) / 2 * K ^ l := by linarith

end FheSchemes.LeftoverHash
