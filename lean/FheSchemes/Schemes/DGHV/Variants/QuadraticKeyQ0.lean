/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Variants.QuadraticKeyLemmaD1Avg
import FheSchemes.Common.PrimeCountLower

/-!
# The modulus `q_0` of the quadratic-key variant ([CMNT11, §3.1, App. D])

The proof of [CMNT11, Theorem 4.1] uses three properties of `q_0` that the paper does not
spell out:

* the hash `h_{u,v}` must be `ε`-pairwise independent modulo `q_0` (Corollary 4.1):
  `q_0 = Π_{ℓ ∣ q_0} ℓ` with at most `γ/λ` prime factors, all `≥ 2^λ` (`pairwise_q0`, with the
  explicit `ε = epsQ`);
* `p` must be invertible modulo `q_0` (`p ∤ q_0`) for `σ` to reduce to the hash
  (`Variants/QuadraticKeyLemmaD1Avg`), and `q_0` must not be too small for the binary GCD
  and the final check: `prob_q0_bad_le` bounds `Pr[p ∣ q_0 ∨ q_0 < M]` by
  `(⌊2^γ/p²⌋ + 1 + M)/(2^{γ−η}/(γ−η) − 2^λ)`, counting the admissible `q_0` from below by the
  primes in `[2^λ, 2^{γ−η}]` (`card_q0Set_ge`, Chebyshev);
* `q_0` is odd for `λ ≥ 2` (`odd_of_mem_q0Set`).
-/

namespace FheSchemes.DGHV.CMNT11

open ApproxGCD Finset QuadraticHash

variable {γ lam η p : ℕ}

lemma pos_of_mem_q0Set {q : ℕ} (hq : q ∈ q0Set γ lam p) : 0 < q := by
  rw [Nat.pos_iff_ne_zero]
  rintro rfl
  simp [q0Set] at hq

lemma prime_mem_q0Set (hp : 0 < p) {ℓ : ℕ} (hℓ : ℓ.Prime) (hlo : 2 ^ lam ≤ ℓ)
    (hlt : ℓ * p < 2 ^ γ) : ℓ ∈ q0Set γ lam p := by
  rw [mem_q0Set hp]
  refine ⟨hlt, (Nat.prime_iff.mp hℓ).squarefree, fun l hl => ?_⟩
  rw [hℓ.primeFactors, mem_singleton] at hl
  exact hl ▸ hlo

/-- **The admissible `q_0` are many**: at least `2^{γ−η}/(γ−η) − 2^λ` of them. -/
theorem card_q0Set_ge (hp : 0 < p) (hpη : p < 2 ^ η) (hηγ : η ≤ γ) (hk : 3 ≤ γ - η) :
    (2 : ℝ) ^ (γ - η) / (γ - η : ℕ) - 2 ^ lam ≤ #(q0Set γ lam p) := by
  set k := γ - η
  obtain ⟨S, hSdef⟩ : ∃ S, S = (Nat.primesLE (2 ^ k)).filter fun ℓ => 2 ^ lam ≤ ℓ := ⟨_, rfl⟩
  have hS : S ⊆ q0Set γ lam p := by
    intro ℓ hℓ
    rw [hSdef] at hℓ
    obtain ⟨hℓ1, hℓ2⟩ := mem_filter.mp hℓ
    obtain ⟨hℓlt, hℓp⟩ := Nat.mem_primesBelow.mp hℓ1
    refine prime_mem_q0Set hp hℓp hℓ2 ?_
    have he : 2 ^ γ = 2 ^ k * 2 ^ η := by rw [← pow_add]; congr 1; omega
    rw [he]
    calc ℓ * p ≤ 2 ^ k * p := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ k * 2 ^ η := Nat.mul_lt_mul_of_pos_left hpη (by positivity)
  have hsmall : #((Nat.primesLE (2 ^ k)).filter fun ℓ => ¬ 2 ^ lam ≤ ℓ) ≤ 2 ^ lam := by
    have : ((Nat.primesLE (2 ^ k)).filter fun ℓ => ¬ 2 ^ lam ≤ ℓ) ⊆ range (2 ^ lam) := by
      intro ℓ hℓ; simp only [mem_filter, not_le] at hℓ; exact mem_range.mpr hℓ.2
    exact (card_le_card this).trans (by simp)
  have hsplit := card_filter_add_card_filter_not (s := Nat.primesLE (2 ^ k))
    (p := fun ℓ => 2 ^ lam ≤ ℓ)
  rw [Nat.primesLE_card_eq_primeCounting, ← hSdef] at hsplit
  have hpi := two_pow_div_le_primeCounting hk
  have h1 : ((Nat.primeCounting (2 ^ k) : ℕ) : ℝ) ≤ #S + 2 ^ lam := by
    have : Nat.primeCounting (2 ^ k) ≤ #S + 2 ^ lam := by omega
    exact_mod_cast this
  have h2 : (#S : ℝ) ≤ #(q0Set γ lam p) := by exact_mod_cast card_le_card hS
  linarith

/-- The `q_0` with `p ∣ q_0` or `q_0 < M` are at most `⌊2^γ/p²⌋ + 1 + M`. -/
theorem card_q0_bad_le (hp : 0 < p) (M : ℕ) :
    #((q0Set γ lam p).filter fun q => p ∣ q ∨ q < M) ≤ 2 ^ γ / (p * p) + 1 + M := by
  have hsub : ((q0Set γ lam p).filter fun q => p ∣ q ∨ q < M) ⊆
      (range (2 ^ γ / (p * p) + 1)).image (p * ·) ∪ range M := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
    have hqp := ((mem_q0Set hp).mp hq1).1
    rcases hq2 with ⟨m, rfl⟩ | hlt
    · refine mem_union_left _ (mem_image.mpr ⟨m, mem_range.mpr ?_, rfl⟩)
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by positivity)]
      have : p * m * p = m * (p * p) := by ring
      omega
    · exact mem_union_right _ (mem_range.mpr hlt)
  calc _ ≤ #((range (2 ^ γ / (p * p) + 1)).image (p * ·) ∪ range M) := card_le_card hsub
    _ ≤ #((range (2 ^ γ / (p * p) + 1)).image (p * ·)) + #(range M) := card_union_le _ _
    _ ≤ (2 ^ γ / (p * p) + 1) + M := by
        gcongr
        · exact card_image_le.trans (by simp)
        · simp

/-- **`Pr[p ∣ q_0 ∨ q_0 < M] ≤ (⌊2^γ/p²⌋ + 1 + M)/(2^{γ−η}/(γ−η) − 2^λ)`.** -/
theorem prob_q0_bad_le (hp : 0 < p) (hpη : p < 2 ^ η) (hηγ : η ≤ γ) (hk : 3 ≤ γ - η)
    (hpos : 0 < (2 : ℝ) ^ (γ - η) / (γ - η : ℕ) - 2 ^ lam) (M : ℕ) :
    prob (q0Dist γ lam p) {q | p ∣ q ∨ q < M} ≤
      ((2 ^ γ / (p * p) + 1 + M : ℕ) : ℝ) / ((2 : ℝ) ^ (γ - η) / (γ - η : ℕ) - 2 ^ lam) := by
  classical
  have hcard := card_q0Set_ge (lam := lam) hp hpη hηγ hk
  have hne : (q0Set γ lam p).Nonempty := by
    rw [← card_pos]; exact_mod_cast hpos.trans_le hcard
  unfold q0Dist
  rw [prob_unifFinset _ _ hne]
  have hb : (#((q0Set γ lam p).filter (· ∈ {q | p ∣ q ∨ q < M})) : ℝ) ≤
      ((2 ^ γ / (p * p) + 1 + M : ℕ) : ℝ) := by
    exact_mod_cast card_q0_bad_le (lam := lam) hp M
  calc _ ≤ ((2 ^ γ / (p * p) + 1 + M : ℕ) : ℝ) / #(q0Set γ lam p) :=
        div_le_div_of_nonneg_right hb (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hpos hcard

/-! ### Structure of an admissible `q_0` -/

lemma odd_of_mem_q0Set (hp : 0 < p) (hlam : 2 ≤ lam) {q : ℕ} (hq : q ∈ q0Set γ lam p) :
    Odd q := by
  have hq0 := pos_of_mem_q0Set hq
  have hr := ((mem_q0Set hp).mp hq).2.2
  rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
  intro h2
  have := hr 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hq0.ne'⟩)
  have : 4 ≤ 2 ^ lam := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ lam := Nat.pow_le_pow_right (by norm_num) hlam
  omega

lemma prod_primeFactors_of_mem {q : ℕ} (hp : 0 < p) (hq : q ∈ q0Set γ lam p) :
    q = ∏ ℓ ∈ q.primeFactors, ℓ :=
  (Nat.prod_primeFactors_of_squarefree ((mem_q0Set hp).mp hq).2.1).symm

/-- At most `γ/λ` prime factors: `(2^λ)^k ≤ q_0 < 2^γ`. -/
lemma card_primeFactors_le {q : ℕ} (hp : 0 < p) (hlam : 1 ≤ lam) (hq : q ∈ q0Set γ lam p) :
    #q.primeFactors ≤ γ / lam := by
  obtain ⟨hqp, hsq, hr⟩ := (mem_q0Set hp).mp hq
  have hlt : q < 2 ^ γ := lt_of_le_of_lt (Nat.le_mul_of_pos_right q hp) hqp
  have hle : (2 ^ lam) ^ #q.primeFactors ≤ q := by
    calc (2 ^ lam) ^ #q.primeFactors = ∏ _ℓ ∈ q.primeFactors, 2 ^ lam := by
          rw [prod_const]
      _ ≤ ∏ ℓ ∈ q.primeFactors, ℓ := prod_le_prod' fun ℓ hℓ => hr ℓ hℓ
      _ = q := Nat.prod_primeFactors_of_squarefree hsq
  have : 2 ^ (lam * #q.primeFactors) < 2 ^ γ := by rw [pow_mul]; omega
  rw [Nat.pow_lt_pow_iff_right (by norm_num)] at this
  rw [Nat.le_div_iff_mul_le (by omega)]
  linarith

/-- The pairwise-independence error of the hash modulo `q_0` (Corollary 4.1, sharp form, with
`p₀ = 2^λ` and `k ≤ ⌊γ/λ⌋` prime factors). -/
noncomputable def epsQ (β α γ lam : ℕ) : ℝ :=
  ((1 + 1 / (2 ^ lam : ℝ)) ^ (γ / lam) - 1) +
    (γ / lam : ℕ) * (β ^ 2 * 2 ^ (2 * α * β)) * (2 ^ (γ / lam) - 1) / 2 ^ (α * β ^ 2)

/-- **Corollary 4.1 for an admissible `q_0`**: the shifted quadratic hash modulo `q_0` is
`epsQ`-pairwise independent, for every offset (`α ≤ λ`). -/
theorem pairwise_q0 {β α : ℕ} (hp : 0 < p) (hlam : 1 ≤ lam) (hα : α ≤ lam) {q : ℕ} [NeZero q]
    (hq : q ∈ q0Set γ lam p) (off : Input β α → ℤ) :
    PairwiseIndep (qhash (q := q) off) (epsQ β α γ lam) := by
  set s := q.primeFactors
  have hs : ∀ ℓ ∈ s, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have hr := ((mem_q0Set hp).mp hq).2.2
  have h2 : ∀ ℓ ∈ s, 2 ^ α ≤ ℓ := fun ℓ hℓ =>
    (Nat.pow_le_pow_right (by norm_num) hα).trans (hr ℓ hℓ)
  have hc := cor_4_1_sharp off s hs h2 (prod_primeFactors_of_mem hp hq) (p0 := 2 ^ lam)
    (fun ℓ hℓ => hr ℓ hℓ) (by positivity)
  refine hc.mono ?_
  have hk := card_primeFactors_le hp hlam hq
  unfold epsQ
  have hb1 : (1 : ℝ) ≤ 1 + 1 / ((2 ^ lam : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ 1 / ((2 ^ lam : ℕ) : ℝ) := by positivity
    linarith
  push_cast at hb1 ⊢
  have e1 : (1 + 1 / (2 : ℝ) ^ lam) ^ #s ≤ (1 + 1 / (2 : ℝ) ^ lam) ^ (γ / lam) :=
    pow_le_pow_right₀ hb1 hk
  have e2 : ((#s : ℕ) : ℝ) ≤ ((γ / lam : ℕ) : ℝ) := by exact_mod_cast hk
  have e3 : (2 : ℝ) ^ #s - 1 ≤ 2 ^ (γ / lam) - 1 := by
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hk
    linarith
  have e4 : (0 : ℝ) ≤ 2 ^ #s - 1 := by
    have := one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := #s)
    linarith
  have e5 : (#s : ℝ) * (β ^ 2 * 2 ^ (2 * α * β)) * (2 ^ #s - 1) ≤
      ((γ / lam : ℕ) : ℝ) * (β ^ 2 * 2 ^ (2 * α * β)) * (2 ^ (γ / lam) - 1) := by
    gcongr
  have e6 := div_le_div_of_nonneg_right e5 (show (0 : ℝ) ≤ 2 ^ (α * β ^ 2) by positivity)
  linarith

end FheSchemes.DGHV.CMNT11
