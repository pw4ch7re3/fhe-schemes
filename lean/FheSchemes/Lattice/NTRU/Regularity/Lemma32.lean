/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.NTRU.Regularity.UnionBound

/-!
# [SS11, Lemma 3.2]: `L(a, I_S)` has no unusually short vectors

**[SS11, Lemma 3.2].** "Let `n ≥ 8` be a power of 2 and `q ≥ 5`. Assume that `Φ = x^n + 1`
splits into `k_q` distinct irreducible factors modulo `q`, each of degree `d_q = n/k_q`. Then,
for `m ≥ 2` and `ε > 0`, we have

  `λ_1^∞(L(a, I_S)) ≥ (1/√n)·q^{(1 − 1/m)|S|/k_q − ε}` for any `0 ≤ |S| ≤ k_q`,
  `λ_1^∞(L(a, I_S)) ≥ q^{1 − 1/m − k_q ε}` for `|S| = k_q`,

except with probability `≤ 2^{4mn} q^{−εmn}` over the uniformly random choice of `a` in
`(R_q^×)^m`."

Here the failure event is `badSet F m S B` (a nonzero `t ∈ L(a, I_S) mod q` with `‖t_i‖_∞ < B`
for all `i`), and the probability is `#badSet / |(R_q^×)^m|` (`lemma3_2_first`,
`lemma3_2_second`). The hypotheses `n ≥ 8`, `q ≥ 5` are not needed; "`n` a power of 2" is used
only through the irreducibility of `x^n + 1` over `ℚ` (`hirr`), and only for the first bound.

The proof follows [SS11]: union bound (`card_bad_le`), then the two bounds on `N(B, k)`
(`card_shortIdeal_le_first`, `card_shortIdeal_le_second`). Constants: the union bound here
gives `2^{m|S|}·3^{mn} ≤ 2^{4mn}` (the factor `3` instead of [SS11]'s `4` comes from
`2x + 1 ≤ 3x` for `x ≥ 1`).
-/

open Polynomial

namespace FheSchemes.NTRU.Regularity

open NegacyclicRing Gaussian

variable {q n : ℕ} [Fact q.Prime] [NeZero n] (F : Factorization q n)

lemma one_lt_q : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt

lemma two_le_qd : 2 ≤ q ^ F.d :=
  (Fact.out : q.Prime).two_le.trans (Nat.le_self_pow F.d_pos.ne' q)

lemma D_pos : 0 < F.D := by have := two_le_qd F; simp only [Factorization.D]; omega

/-- `q^{d_q}/2 ≤ D`. -/
lemma half_qd_le_D : ((q : ℝ) ^ F.d) / 2 ≤ F.D := by
  have h := two_le_qd F
  have : ((F.D : ℕ) : ℝ) = (q : ℝ) ^ F.d - 1 := by
    rw [Factorization.D, Nat.cast_sub (by omega)]; push_cast; ring
  rw [this]
  have : (2 : ℝ) ≤ (q : ℝ) ^ F.d := by exact_mod_cast h
  linarith

lemma card_unitsVec (m : ℕ) :
    Fintype.card (Fin m → (Rq q n)ˣ) = (F.D ^ F.k) ^ m := by
  rw [Fintype.card_fun, card_units, Fintype.card_fin]

lemma k_le_n : F.k ≤ n := by
  have := F.d_mul_k; have := F.d_pos; nlinarith

/-- Exponent bookkeeping of the union bound. -/
lemma exp_identity {m s k k' : ℕ} (hm : 1 ≤ m) (hk' : k' ≤ s) (hs : s ≤ k) :
    (s - k') + m * (k - s + k') + (m - 1) * (s - k') = m * k := by
  obtain ⟨a, rfl⟩ : ∃ a, s = k' + a := ⟨s - k', by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, k = k' + a + r := ⟨k - (k' + a), by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel]
  ring

/-- **Lemma.** The normalized union bound:
`#bad ≤ D^{m k_q} · Σ_{S' ⊆ S} (2/q^{d_q})^{(m−1)(|S|−|S'|)} · #{short t ∈ (I_{S'})^m ∖ 0}`. -/
theorem card_bad_le_real {m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin F.k)) (B : ℝ) :
    ((badSet F m S B).card : ℝ) ≤ (F.D : ℝ) ^ (m * F.k) * ∑ S' ∈ S.powerset,
      (2 / (q : ℝ) ^ F.d) ^ ((m - 1) * (S.card - S'.card)) * (shortVecs F m S' B).card := by
  have h := card_bad_le F m S B
  have hD : (0 : ℝ) < F.D := by exact_mod_cast D_pos F
  have hqd : (0 : ℝ) < (q : ℝ) ^ F.d := by have := one_lt_q (q := q); positivity
  calc ((badSet F m S B).card : ℝ)
      ≤ ((∑ S' ∈ S.powerset, F.D ^ (S.card - S'.card) * (shortVecs F m S' B).card *
          F.D ^ (m * (F.k - S.card + S'.card)) : ℕ) : ℝ) := by exact_mod_cast h
    _ = ∑ S' ∈ S.powerset, (F.D : ℝ) ^ (m * F.k) *
          ((F.D : ℝ) ^ ((m - 1) * (S.card - S'.card)))⁻¹ * (shortVecs F m S' B).card := by
        push_cast
        refine Finset.sum_congr rfl fun S' hS' => ?_
        have hS'S := Finset.card_le_card (Finset.mem_powerset.mp hS')
        have hSk : S.card ≤ F.k := by simpa using S.card_le_univ
        rw [← exp_identity hm hS'S hSk, pow_add, pow_add]
        field_simp
    _ ≤ ∑ S' ∈ S.powerset, (F.D : ℝ) ^ (m * F.k) *
          (2 / (q : ℝ) ^ F.d) ^ ((m - 1) * (S.card - S'.card)) * (shortVecs F m S' B).card := by
        refine Finset.sum_le_sum fun S' _ => ?_
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (by positivity)
        rw [← inv_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        rw [inv_le_comm₀ hD (by positivity), inv_div]
        exact half_qd_le_D F
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- `#{short t ∈ (I_S)^m ∖ 0} ≤ N(B, |S|)^m`. -/
lemma card_shortVecs_le (m : ℕ) (S : Finset (Fin F.k)) (B : ℝ) :
    (shortVecs F m S B).card ≤ (shortIdeal F S B).card ^ m := by
  classical
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- If `I_S` has no nonzero element of norm `< B`, there is no short nonzero `t ∈ (I_S)^m`. -/
lemma shortVecs_eq_empty {m : ℕ} {S : Finset (Fin F.k)} {B : ℝ}
    (h : ∀ t ∈ shortIdeal F S B, t = 0) : shortVecs F m S B = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  simp only [shortVecs, Finset.mem_filter, Fintype.mem_piFinset] at hu
  exact hu.2 (funext fun i => h _ (hu.1 i))

lemma d_real : (F.d : ℝ) = n / F.k := by
  have := F.d_mul_k
  have hk : (0 : ℝ) < F.k := by exact_mod_cast F.k_pos
  field_simp
  exact_mod_cast this

omit [NeZero n] in
/-- Sum of a bound over the subsets of `S`. -/
lemma sum_powerset_le {S : Finset (Fin F.k)} {f : Finset (Fin F.k) → ℝ} {c : ℝ}
    (h : ∀ S' ∈ S.powerset, f S' ≤ c) : ∑ S' ∈ S.powerset, f S' ≤ 2 ^ S.card * c := by
  calc ∑ S' ∈ S.powerset, f S' ≤ ∑ _S' ∈ S.powerset, c := Finset.sum_le_sum h
    _ = 2 ^ S.card * c := by
      rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; ring

/-- **Lemma 3.2, first bound** ([SS11]). With `β = (1 − 1/m)|S|/k_q − ε` and
`B = q^β/√n`, `Pr_a[λ_1^∞(L(a, I_S)) < B] ≤ 2^{4mn} q^{−εmn}`. -/
theorem lemma3_2_first (hirr : Irreducible (negacyclicPoly ℚ n)) {m : ℕ} (hm : 1 ≤ m)
    (S : Finset (Fin F.k)) (ε : ℝ) :
    ((badSet F m S ((q : ℝ) ^ ((1 - 1 / (m : ℝ)) * S.card / F.k - ε) / Real.sqrt n)).card : ℝ)
      ≤ 2 ^ (4 * m * n) * (q : ℝ) ^ (-(ε * m * n)) * Fintype.card (Fin m → (Rq q n)ˣ) := by
  set β := (1 - 1 / (m : ℝ)) * S.card / F.k - ε
  set B := (q : ℝ) ^ β / Real.sqrt n
  have hq1 := one_lt_q (q := q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hk : (0 : ℝ) < F.k := by exact_mod_cast F.k_pos
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hB0 : 0 ≤ B := by positivity
  have hSk : S.card ≤ F.k := by simpa using S.card_le_univ
  have hkn := k_le_n F
  -- per-subset bound
  have hterm : ∀ S' ∈ S.powerset,
      (2 / (q : ℝ) ^ F.d) ^ ((m - 1) * (S.card - S'.card)) * (shortVecs F m S' B).card ≤
        2 ^ ((m - 1) * S.card) * 3 ^ (n * m) * (q : ℝ) ^ (-(ε * m * n)) := by
    intro S' hS'
    have hS'S := Finset.card_le_card (Finset.mem_powerset.mp hS')
    set a := S.card - S'.card
    by_cases hcase : β ≤ (S'.card : ℝ) / F.k
    · -- no short nonzero vector at all
      have hBle : B ≤ (q : ℝ) ^ ((S'.card : ℝ) / F.k) / Real.sqrt n :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq1.le hcase) hsn.le
      rw [shortVecs_eq_empty F fun t ht => eq_zero_of_short F hirr hBle ht]
      simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
      positivity
    · push Not at hcase
      set γ := β - (S'.card : ℝ) / F.k
      have hγ : 0 < γ := by simp only [γ]; linarith
      set lam := (q : ℝ) ^ ((S'.card : ℝ) / F.k) / Real.sqrt n
      have hlam : 0 < lam := by positivity
      have hN := card_shortIdeal_le_first F hirr S' hB0 hlam le_rfl
      have h2B : 2 * B / lam = 2 * (q : ℝ) ^ γ := by
        have : B / lam = (q : ℝ) ^ β / (q : ℝ) ^ ((S'.card : ℝ) / F.k) :=
          div_div_div_cancel_right₀ hsn.ne' _ _
        rw [mul_div_assoc, this, ← Real.rpow_sub hq0]
      have hx : 1 ≤ (q : ℝ) ^ γ := Real.one_le_rpow hq1.le hγ.le
      have hN3 : ((shortIdeal F S' B).card : ℝ) ≤ (3 * (q : ℝ) ^ γ) ^ n := by
        refine hN.trans (pow_le_pow_left₀ (by positivity) ?_ n)
        rw [h2B]; linarith
      have hSV : ((shortVecs F m S' B).card : ℝ) ≤ 3 ^ (n * m) * (q : ℝ) ^ (γ * (n * m)) := by
        calc ((shortVecs F m S' B).card : ℝ) ≤ ((shortIdeal F S' B).card : ℝ) ^ m := by
              exact_mod_cast card_shortVecs_le F m S' B
          _ ≤ ((3 * (q : ℝ) ^ γ) ^ n) ^ m := pow_le_pow_left₀ (by positivity) hN3 m
          _ = 3 ^ (n * m) * (q : ℝ) ^ (γ * (n * m)) := by
              rw [← pow_mul, mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ γ), ← Real.rpow_mul hq0.le]
              push_cast; ring_nf
      have h2q : (2 / (q : ℝ) ^ F.d) ^ ((m - 1) * a) =
          2 ^ ((m - 1) * a) * (q : ℝ) ^ (-((F.d : ℝ) * ((m - 1) * a : ℕ))) := by
        rw [div_pow, ← pow_mul, div_eq_mul_inv,
          show ((F.d : ℝ) * ((m - 1) * a : ℕ)) = (((F.d * ((m - 1) * a)) : ℕ) : ℝ) by
            push_cast; ring,
          Real.rpow_neg hq0.le, Real.rpow_natCast]
      -- exponent inequality
      have hexp : -((F.d : ℝ) * ((m - 1) * a : ℕ)) + γ * (n * m) ≤ -(ε * m * n) := by
        have hm1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm]; simp
        have ha : (a : ℝ) = S.card - S'.card := by rw [Nat.cast_sub hS'S]
        have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
        push_cast
        rw [hm1, ha, d_real F]
        simp only [γ, β]
        have : -(n / F.k * ((m - 1) * (S.card - S'.card))) +
            ((1 - 1 / m) * S.card / F.k - ε - S'.card / F.k) * (n * m) + ε * m * n =
            -(n / F.k * S'.card) := by
          field_simp; ring
        have hpos : 0 ≤ (n : ℝ) / F.k * S'.card := by positivity
        linarith
      calc (2 / (q : ℝ) ^ F.d) ^ ((m - 1) * a) * (shortVecs F m S' B).card
          ≤ 2 ^ ((m - 1) * a) * (q : ℝ) ^ (-((F.d : ℝ) * ((m - 1) * a : ℕ))) *
              (3 ^ (n * m) * (q : ℝ) ^ (γ * (n * m))) := by
            rw [h2q]; exact mul_le_mul_of_nonneg_left hSV (by positivity)
        _ = 2 ^ ((m - 1) * a) * 3 ^ (n * m) *
              (q : ℝ) ^ (-((F.d : ℝ) * ((m - 1) * a : ℕ)) + γ * (n * m)) := by
            rw [Real.rpow_add hq0]; ring
        _ ≤ 2 ^ ((m - 1) * S.card) * 3 ^ (n * m) * (q : ℝ) ^ (-(ε * m * n)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity))
              (Real.rpow_le_rpow_of_exponent_le hq1.le hexp) (by positivity) (by positivity)
            exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hmain := card_bad_le_real F hm S B
  rw [card_unitsVec, ← pow_mul]
  push_cast
  calc ((badSet F m S B).card : ℝ)
      ≤ (F.D : ℝ) ^ (m * F.k) * (2 ^ S.card *
          (2 ^ ((m - 1) * S.card) * 3 ^ (n * m) * (q : ℝ) ^ (-(ε * m * n)))) :=
        hmain.trans (mul_le_mul_of_nonneg_left (sum_powerset_le F hterm) (by positivity))
    _ = (2 : ℝ) ^ (m * S.card) * 3 ^ (n * m) * (q : ℝ) ^ (-(ε * m * n)) *
          (F.D : ℝ) ^ (F.k * m) := by
        have h2 : (2 : ℝ) ^ S.card * 2 ^ ((m - 1) * S.card) = 2 ^ (m * S.card) := by
          rw [← pow_add]; congr 1
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩; simp; ring
        rw [← h2]; ring
    _ ≤ 2 ^ (4 * m * n) * (q : ℝ) ^ (-(ε * m * n)) * (F.D : ℝ) ^ (F.k * m) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (by positivity)
        calc (2 : ℝ) ^ (m * S.card) * 3 ^ (n * m) ≤ 2 ^ (m * n) * 4 ^ (n * m) :=
              mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (hSk.trans hkn)))
                (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)
          _ ≤ 2 ^ (4 * m * n) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
              exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

lemma natDegree_ΦS_eq (S : Finset (Fin F.k)) : (ΦS F S).natDegree = S.card * F.d := by
  have h := natDegree_ΦS F S
  exact Nat.eq_of_mul_eq_mul_right F.k_pos (h.trans (by rw [mul_assoc, F.d_mul_k]))

/-- `I_{univ} = 0`. -/
lemma eq_zero_of_mem_idealS_univ {t : Rq q n} (ht : t ∈ idealS F Finset.univ) : t = 0 := by
  rw [mem_idealS_iff] at ht
  apply (crt F).injective
  funext j; rw [map_zero]; exact ht j (Finset.mem_univ j)

/-- Below norm `1` only `0` is short. -/
lemma eq_zero_of_infNorm_lt_one {t : Rq q n} (ht : (Rq.infNorm t : ℝ) < 1) : t = 0 := by
  have h0 : Rq.infNorm t = 0 := by exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast ht)
  apply cLift_eq_zero
  funext i
  have := abs_cLift_le t i
  rw [h0, Nat.cast_zero] at this
  exact_mod_cast abs_nonpos_iff.mp this

/-- **Lemma 3.2, second bound** ([SS11]). For `S = {1, …, k_q}` and `B = q^{1 − 1/m − k_q ε}`,
`Pr_a[λ_1^∞(L(a, I_S)) < B] ≤ 2^{4mn} q^{−εmn}`. -/
theorem lemma3_2_second {m : ℕ} (hm : 1 ≤ m) (ε : ℝ) :
    ((badSet F m Finset.univ ((q : ℝ) ^ (1 - 1 / (m : ℝ) - F.k * ε))).card : ℝ)
      ≤ 2 ^ (4 * m * n) * (q : ℝ) ^ (-(ε * m * n)) * Fintype.card (Fin m → (Rq q n)ˣ) := by
  set B := (q : ℝ) ^ (1 - 1 / (m : ℝ) - F.k * ε)
  have hq1 := one_lt_q (q := q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hk : (0 : ℝ) < F.k := by exact_mod_cast F.k_pos
  have hkn := k_le_n F
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  -- trivial case `ε ≤ 0`
  rcases le_or_gt ε 0 with hε | hε
  · have h1 : (1 : ℝ) ≤ 2 ^ (4 * m * n) * (q : ℝ) ^ (-(ε * m * n)) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (Real.one_le_rpow hq1.le (by nlinarith [mul_nonneg hm0.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]))
    calc ((badSet F m Finset.univ B).card : ℝ) ≤ Fintype.card (Fin m → (Rq q n)ˣ) := by
          exact_mod_cast Finset.card_le_univ _
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h1
  have hterm : ∀ S' ∈ (Finset.univ : Finset (Fin F.k)).powerset,
      (2 / (q : ℝ) ^ F.d) ^ ((m - 1) * ((Finset.univ : Finset (Fin F.k)).card - S'.card)) *
        (shortVecs F m S' B).card ≤
        2 ^ ((m - 1) * F.k) * 3 ^ (n * m) * (q : ℝ) ^ (-(ε * m * n)) := by
    intro S' _
    rw [Finset.card_univ, Fintype.card_fin]
    have hrhs : 0 ≤ 2 ^ ((m - 1) * F.k) * 3 ^ (n * m) * (q : ℝ) ^ (-(ε * m * n)) := by positivity
    by_cases hfull : S' = Finset.univ
    · subst hfull
      rw [shortVecs_eq_empty F fun t ht =>
        eq_zero_of_mem_idealS_univ F ((mem_shortIdeal F).mp ht).1]
      simpa using hrhs
    by_cases hB1 : B ≤ 1
    · rw [shortVecs_eq_empty F fun t ht =>
        eq_zero_of_infNorm_lt_one ((((mem_shortIdeal F).mp ht).2).trans_le hB1)]
      simpa using hrhs
    push Not at hB1
    have hk' : S'.card < F.k := by
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hfull)
      simpa using this
    set e := n - (ΦS F S').natDegree
    have he : e = (F.k - S'.card) * F.d := by
      simp only [e]; rw [natDegree_ΦS_eq, Nat.sub_mul, mul_comm F.k F.d, F.d_mul_k]
    have hN := card_shortIdeal_le_second F S' (B := B) (by positivity)
    have hN3 : ((shortIdeal F S' B).card : ℝ) ≤ (3 * B) ^ e :=
      hN.trans (pow_le_pow_left₀ (by positivity) (by linarith) e)
    set a := F.k - S'.card
    have hSV : ((shortVecs F m S' B).card : ℝ) ≤ 3 ^ (e * m) * B ^ (e * m) := by
      calc ((shortVecs F m S' B).card : ℝ) ≤ ((shortIdeal F S' B).card : ℝ) ^ m := by
            exact_mod_cast card_shortVecs_le F m S' B
        _ ≤ ((3 * B) ^ e) ^ m := pow_le_pow_left₀ (by positivity) hN3 m
        _ = 3 ^ (e * m) * B ^ (e * m) := by rw [← pow_mul, mul_pow]
    have h2q : (2 / (q : ℝ) ^ F.d) ^ ((m - 1) * a) =
        2 ^ ((m - 1) * a) * (q : ℝ) ^ (-((F.d : ℝ) * ((m - 1) * a : ℕ))) := by
      rw [div_pow, ← pow_mul, div_eq_mul_inv,
        show ((F.d : ℝ) * ((m - 1) * a : ℕ)) = (((F.d * ((m - 1) * a)) : ℕ) : ℝ) by
            push_cast; ring,
        Real.rpow_neg hq0.le, Real.rpow_natCast]
    have hBe : B ^ (e * m) = (q : ℝ) ^ ((1 - 1 / (m : ℝ) - F.k * ε) * ((e * m : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast B, ← Real.rpow_mul hq0.le]
    have hexp : -((F.d : ℝ) * ((m - 1) * a : ℕ)) + (1 - 1 / (m : ℝ) - F.k * ε) * ((e * m : ℕ) : ℝ)
        ≤ -(ε * m * n) := by
      have hm1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm]; simp
      have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
      have hnd : (n : ℝ) = F.d * F.k := by exact_mod_cast F.d_mul_k.symm
      rw [he]
      push_cast
      rw [hm1, hnd]
      have hd : (0 : ℝ) < F.d := by exact_mod_cast F.d_pos
      have : -(F.d * ((m - 1) * a)) + (1 - 1 / m - F.k * ε) * (a * F.d * m) =
          -(a * F.d * m * F.k * ε) := by field_simp; ring
      rw [this]
      have : ε * m * (F.d * F.k) ≤ a * F.d * m * F.k * ε := by
        have := mul_le_mul_of_nonneg_right ha1
          (show 0 ≤ ε * m * (F.d * F.k) by positivity)
        linarith
      linarith
    calc (2 / (q : ℝ) ^ F.d) ^ ((m - 1) * a) * (shortVecs F m S' B).card
        ≤ 2 ^ ((m - 1) * a) * (q : ℝ) ^ (-((F.d : ℝ) * ((m - 1) * a : ℕ))) *
            (3 ^ (e * m) * B ^ (e * m)) := by
          rw [h2q]; exact mul_le_mul_of_nonneg_left hSV (by positivity)
      _ = 2 ^ ((m - 1) * a) * 3 ^ (e * m) * (q : ℝ) ^ (-((F.d : ℝ) * ((m - 1) * a : ℕ)) +
            (1 - 1 / (m : ℝ) - F.k * ε) * ((e * m : ℕ) : ℝ)) := by
          rw [hBe, Real.rpow_add hq0]; ring
      _ ≤ 2 ^ ((m - 1) * F.k) * 3 ^ (n * m) * (q : ℝ) ^ (-(ε * m * n)) := by
          refine mul_le_mul (mul_le_mul (pow_le_pow_right₀ (by norm_num)
            (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) (pow_le_pow_right₀ (by norm_num)
              (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) (by positivity) (by positivity))
            (Real.rpow_le_rpow_of_exponent_le hq1.le hexp) (by positivity) (by positivity)
  have hmain := card_bad_le_real F hm Finset.univ B
  rw [card_unitsVec, ← pow_mul]
  push_cast
  calc ((badSet F m Finset.univ B).card : ℝ)
      ≤ (F.D : ℝ) ^ (m * F.k) * (2 ^ (Finset.univ : Finset (Fin F.k)).card *
          (2 ^ ((m - 1) * F.k) * 3 ^ (n * m) * (q : ℝ) ^ (-(ε * m * n)))) :=
        hmain.trans (mul_le_mul_of_nonneg_left (sum_powerset_le F hterm) (by positivity))
    _ = (2 : ℝ) ^ (m * F.k) * 3 ^ (n * m) * (q : ℝ) ^ (-(ε * m * n)) *
          (F.D : ℝ) ^ (F.k * m) := by
        have h2 : (2 : ℝ) ^ F.k * 2 ^ ((m - 1) * F.k) = 2 ^ (m * F.k) := by
          rw [← pow_add]; congr 1
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩; simp; ring
        rw [Finset.card_univ, Fintype.card_fin, ← h2, mul_comm m F.k]; ring
    _ ≤ 2 ^ (4 * m * n) * (q : ℝ) ^ (-(ε * m * n)) * (F.D : ℝ) ^ (F.k * m) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (by positivity)
        calc (2 : ℝ) ^ (m * F.k) * 3 ^ (n * m) ≤ 2 ^ (m * n) * 4 ^ (n * m) :=
              mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hkn))
                (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)
          _ ≤ 2 ^ (4 * m * n) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
              exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

/-! ### From integer vectors to `badSet` -/

lemma coeff_redHom (x : Fin n → ℤ) (j : Fin n) : coeff (redHom q n x) j = (x j : ZMod q) := by
  simp [redHom, modq]

/-- `‖x mod q‖_∞ ≤ ‖x‖_∞`. -/
lemma infNorm_redHom_le {x : Fin n → ℤ} {B : ℝ} (hx : ∀ j, |((x j : ℤ) : ℝ)| < B) :
    (Rq.infNorm (redHom q n x) : ℝ) < B := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n))
    ⟨0, Finset.mem_univ _⟩ fun i => (centered (coeff (redHom q n x) i)).natAbs
  rw [Rq.infNorm, hj, coeff_redHom]
  have hle : (centered ((x j : ℤ) : ZMod q)).natAbs ≤ (x j).natAbs :=
    ZMod.natAbs_min_of_le_div_two q _ _ (centered_cast _) (ZMod.natAbs_valMinAbs_le _)
  have : ((centered ((x j : ℤ) : ZMod q)).natAbs : ℝ) ≤ |((x j : ℤ) : ℝ)| := by
    calc ((centered ((x j : ℤ) : ZMod q)).natAbs : ℝ) ≤ ((x j).natAbs : ℝ) := by
          exact_mod_cast hle
      _ = |((x j : ℤ) : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  exact this.trans_lt (hx j)

/-- **Lemma.** For `B ≤ q`, a nonzero integer vector `x ∈ L(a, I_S)` with `‖x‖_∞ < B` puts `a`
in `badSet`: `λ_1^∞(L(a, I_S)) < B ⇒ a ∈ badSet F m S B`. -/
theorem mem_badSet_of_short {m : ℕ} {S : Finset (Fin F.k)} {B : ℝ} (hBq : B ≤ q)
    (a : Fin m → (Rq q n)ˣ) (x : Fin m → Fin n → ℤ) (hx0 : x ≠ 0)
    (hx : (fun i => redHom q n (x i)) ∈ latA (fun i => (a i : Rq q n)) (idealS F S))
    (hxB : ∀ i j, |((x i j : ℤ) : ℝ)| < B) : a ∈ badSet F m S B := by
  classical
  simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨_, hx, ?_, fun i => infNorm_redHom_le (hxB i)⟩
  intro h0
  apply hx0
  funext i j
  have h := congrArg (fun u => coeff (u i) j) h0
  simp only [coeff_redHom, Pi.zero_apply, map_zero] at h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have hlt : |x i j| < (q : ℤ) := by
    have := (hxB i j).trans_le hBq
    exact_mod_cast this
  exact Int.eq_zero_of_abs_lt_dvd h hlt

end FheSchemes.NTRU.Regularity
