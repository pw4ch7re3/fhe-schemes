/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# A tail bound for the Euler product of [CNT12, §6] (Lemma 6)

[CNT12, §6] analyses the attack on the approximate-GCD problem through the Euler product
`P_{s,ρ}(B) = ∏_{p ≥ B, p ≠ p₀} (1 − 2^{sρ}/p^s)`.

* **Lemma 6** ([CNT12]): "For any `B > 2^{ρ+1/s}`, we have
  `1 − P_{s,ρ}(B) < (2s/(s−1))·2^{sρ}/(B^{s−1} log B)`" (`lemma_6`).

**Proof.** As in the paper: `1 − P ≤ −log P = Σ −log(1 − 2^{sρ}/p^s)` and
`−log x ≤ 2 log 2·(1 − x)` on `[1/2, 1]`. The paper then bounds `Σ_{p ≥ B} p^{−s}` with
`π(x) < 1.3x/log x` (Rosser–Schoenfeld), which is not in Mathlib. We use instead Chebyshev's
`θ(x) ≤ x·log 4` (Mathlib's `Chebyshev.theta_le_log4_mul_x`) and a discrete summation by parts
(`sum_lp_div_pow_le`): `Σ_{N ≤ p ≤ M} log p/p^s ≤ log 4·(s/(s−1))/N^{s−1}`, so
`Σ_{p ≥ B} p^{−s} ≤ (s/(s−1))·log 4/(B^{s−1} log B)` (`tsum_inv_pow_le`). This gives
`1 − P ≤ 4(log 2)²·(s/(s−1))·2^{sρ}/(B^{s−1} log B)`, and `4(log 2)² < 2` is the paper's
"`1.3 log 2 < 1`" step.

The corollaries stated after the proof are `lemma_6_cor1` (`B = 2^{sρ/(s−1)}`:
`P > 1 − 2/(ρ log 2)`) and `lemma_6_cor2` (`B = 2^{(s+1)ρ/(s−1)}`: `P > 1 − 2^{−ρ}`, which needs
`ρ ≥ 3`; the paper does not state a condition).
-/

namespace FheSchemes.EulerProduct

open Finset Real

/-- `(n+1)^{k+1} ≥ n^{k+1} + (k+1)·n^k`. -/
lemma pow_succ_ge (n : ℝ) (hn : 0 ≤ n) (k : ℕ) :
    n ^ (k + 1) + (k + 1) * n ^ k ≤ (n + 1) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 0 ≤ n ^ k := pow_nonneg hn k
    calc n ^ (k + 1 + 1) + ((k + 1 : ℕ) + 1 : ℝ) * n ^ (k + 1)
        ≤ (n + 1) * (n ^ (k + 1) + (k + 1) * n ^ k) := by
          push_cast; ring_nf; nlinarith [pow_nonneg hn (k + 1)]
      _ ≤ (n + 1) * (n + 1) ^ (k + 1) := by gcongr
      _ = (n + 1) ^ (k + 1 + 1) := by ring

/-- `1/(n+1)^s ≤ (1/n^{s−1} − 1/(n+1)^{s−1})/(s−1)` for `n ≥ 1`, `s ≥ 2`. -/
lemma inv_pow_le_telescope {s : ℕ} (hs : 2 ≤ s) {n : ℝ} (hn : 1 ≤ n) :
    1 / (n + 1) ^ s ≤ (1 / n ^ (s - 1) - 1 / (n + 1) ^ (s - 1)) / ((s : ℝ) - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
  have hk : (k + 2 - 1 : ℕ) = k + 1 := by omega
  rw [hk]
  have hn0 : 0 < n := by linarith
  have hb := pow_succ_ge n hn0.le (k + 1)
  have e : ((k + 2 : ℕ) : ℝ) - 1 = (k : ℝ) + 1 := by push_cast; ring
  rw [e]
  have p1 : 0 < n ^ (k + 1) := pow_pos hn0 _
  have p2 : 0 < (n + 1) ^ (k + 1) := pow_pos (by linarith) _
  rw [div_sub_div _ _ p1.ne' p2.ne', div_div, div_le_div_iff₀ (pow_pos (by linarith) _)
    (by positivity)]
  have : (n + 1) ^ (k + 2) = (n + 1) * (n + 1) ^ (k + 1) := by ring
  rw [this]
  push_cast at hb
  have e2 : n ^ (k + 1 + 1) = n * n ^ (k + 1) := by ring
  rw [e2] at hb
  nlinarith [mul_pos p1 p2]

/-- `a(n) = log n` if `n` is prime, `0` otherwise. -/
noncomputable def lp (n : ℕ) : ℝ := if n.Prime then log n else 0

lemma lp_nonneg (n : ℕ) : 0 ≤ lp n := by
  unfold lp; split_ifs
  · exact log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (by
      rintro rfl; exact Nat.not_prime_zero ‹_›)))
  · rfl

/-- `Σ_{N ≤ n ≤ M} a(n) ≤ θ(M) ≤ M·log 4`. -/
lemma sum_lp_le (N M : ℕ) : ∑ n ∈ Icc N M, lp n ≤ log 4 * M := by
  refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg M))
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (Nat.zero_le N))
    fun n _ _ => lp_nonneg n).trans (le_of_eq ?_)
  rfl

/-- **Discrete summation by parts** (the potential `Σ a(n)/n^s + (M log 4 − A(M))/M^s`). -/
lemma sum_lp_div_pow_aux {s : ℕ} (hs : 2 ≤ s) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ∑ n ∈ Icc N (N + k), lp n / (n : ℝ) ^ s +
        (log 4 * (N + k : ℕ) - ∑ n ∈ Icc N (N + k), lp n) / ((N + k : ℕ) : ℝ) ^ s ≤
      log 4 * (1 / (N : ℝ) ^ (s - 1) +
        (1 / (N : ℝ) ^ (s - 1) - 1 / ((N + k : ℕ) : ℝ) ^ (s - 1)) / ((s : ℝ) - 1)) := by
  have hl4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  induction k with
  | zero =>
    simp only [add_zero, Icc_self, sum_singleton, sub_self, zero_div, add_zero]
    have hp : (0 : ℝ) < (N : ℝ) ^ s := pow_pos (by linarith) _
    have e : (N : ℝ) ^ s = N * (N : ℝ) ^ (s - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [show lp N / (N : ℝ) ^ s + (log 4 * N - lp N) / (N : ℝ) ^ s = log 4 * N / (N : ℝ) ^ s by
      field_simp; ring, e]
    have hN0 : (N : ℝ) ≠ 0 := by linarith
    apply le_of_eq; field_simp
  | succ k ih =>
    set M : ℕ := N + k
    have hM : N + (k + 1) = M + 1 := by omega
    rw [hM]
    have hMR : (1 : ℝ) ≤ M := by simp only [M]; push_cast; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
    have hsplit : ∑ n ∈ Icc N (M + 1), lp n = ∑ n ∈ Icc N M, lp n + lp (M + 1) := by
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp)]; ring
    have hsplit' : ∑ n ∈ Icc N (M + 1), lp n / (n : ℝ) ^ s =
        ∑ n ∈ Icc N M, lp n / (n : ℝ) ^ s + lp (M + 1) / ((M + 1 : ℕ) : ℝ) ^ s := by
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp)]; ring
    rw [hsplit, hsplit']
    have hA : ∑ n ∈ Icc N M, lp n ≤ log 4 * M := sum_lp_le N M
    have tele := inv_pow_le_telescope hs hMR
    have hdec : 1 / ((M : ℝ) + 1) ^ s ≤ 1 / (M : ℝ) ^ s := by
      gcongr; linarith
    push_cast at ih ⊢
    have hc : 0 ≤ log 4 * M - ∑ n ∈ Icc N M, lp n := by linarith
    -- step: increment ≤ log 4 / (M+1)^s ≤ log 4·(telescope)
    have step : lp (M + 1) / ((M : ℝ) + 1) ^ s +
        (log 4 * ((M : ℝ) + 1) - (∑ n ∈ Icc N M, lp n + lp (M + 1))) / ((M : ℝ) + 1) ^ s ≤
        (log 4 * M - ∑ n ∈ Icc N M, lp n) / (M : ℝ) ^ s + log 4 * (1 / ((M : ℝ) + 1) ^ s) := by
      have e1 : lp (M + 1) / ((M : ℝ) + 1) ^ s +
          (log 4 * ((M : ℝ) + 1) - (∑ n ∈ Icc N M, lp n + lp (M + 1))) / ((M : ℝ) + 1) ^ s =
          (log 4 * M - ∑ n ∈ Icc N M, lp n) * (1 / ((M : ℝ) + 1) ^ s) +
            log 4 * (1 / ((M : ℝ) + 1) ^ s) := by ring
      have e2 : (log 4 * M - ∑ n ∈ Icc N M, lp n) / (M : ℝ) ^ s =
          (log 4 * M - ∑ n ∈ Icc N M, lp n) * (1 / (M : ℝ) ^ s) := by ring
      rw [e1, e2]
      have := mul_le_mul_of_nonneg_left hdec hc
      linarith
    have := mul_le_mul_of_nonneg_left tele hl4
    calc _ = ∑ n ∈ Icc N M, lp n / (n : ℝ) ^ s +
          (lp (M + 1) / ((M : ℝ) + 1) ^ s + (log 4 * ((M : ℝ) + 1) -
            (∑ n ∈ Icc N M, lp n + lp (M + 1))) / ((M : ℝ) + 1) ^ s) := by ring
      _ ≤ log 4 * (1 / (N : ℝ) ^ (s - 1) + (1 / (N : ℝ) ^ (s - 1) - 1 / (M : ℝ) ^ (s - 1)) /
            ((s : ℝ) - 1)) +
          log 4 * ((1 / (M : ℝ) ^ (s - 1) - 1 / ((M : ℝ) + 1) ^ (s - 1)) / ((s : ℝ) - 1)) := by
          linarith
      _ = _ := by ring

/-- `Σ_{N ≤ p ≤ M, p prime} log p/p^s ≤ log 4·(s/(s−1))/N^{s−1}`. -/
theorem sum_lp_div_pow_le {s : ℕ} (hs : 2 ≤ s) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) :
    ∑ n ∈ Icc N M, lp n / (n : ℝ) ^ s ≤
      log 4 * ((s : ℝ) / ((s : ℝ) - 1)) / (N : ℝ) ^ (s - 1) := by
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hl4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases Nat.lt_or_ge M N with hMN | hMN
  · rw [Icc_eq_empty (by omega), sum_empty]; positivity
  obtain ⟨k, rfl⟩ : ∃ k, M = N + k := ⟨M - N, by omega⟩
  have h := sum_lp_div_pow_aux hs hN k
  have hc : 0 ≤ (log 4 * (N + k : ℕ) - ∑ n ∈ Icc N (N + k), lp n) / ((N + k : ℕ) : ℝ) ^ s := by
    have := sum_lp_le N (N + k)
    apply div_nonneg (by linarith) (by positivity)
  have hpos : 0 ≤ 1 / ((N + k : ℕ) : ℝ) ^ (s - 1) := by positivity
  have e : log 4 * ((s : ℝ) / ((s : ℝ) - 1)) / (N : ℝ) ^ (s - 1) =
      log 4 * (1 / (N : ℝ) ^ (s - 1) + (1 / (N : ℝ) ^ (s - 1)) / ((s : ℝ) - 1)) := by
    field_simp; ring
  rw [e]
  have : (1 / (N : ℝ) ^ (s - 1) - 1 / ((N + k : ℕ) : ℝ) ^ (s - 1)) / ((s : ℝ) - 1) ≤
      (1 / (N : ℝ) ^ (s - 1)) / ((s : ℝ) - 1) := by
    gcongr; linarith
  have := mul_le_mul_of_nonneg_left this hl4
  linarith [mul_add (log 4) (1 / (N : ℝ) ^ (s - 1))
    ((1 / (N : ℝ) ^ (s - 1) - 1 / ((N + k : ℕ) : ℝ) ^ (s - 1)) / ((s : ℝ) - 1))]

/-- The primes `p ≥ B`, `p ≠ p₀`. -/
abbrev PS (B : ℝ) (p₀ : ℕ) := {p : ℕ // p.Prime ∧ B ≤ p ∧ p ≠ p₀}

/-- **The prime tail** `Σ_{p ≥ B, p ≠ p₀} p^{−s} ≤ (s/(s−1))·log 4/(B^{s−1} log B)` (finite
sums). -/
lemma sum_inv_pow_le {s : ℕ} (hs : 2 ≤ s) {B : ℝ} (hB : 1 < B) (p₀ : ℕ) (F : Finset (PS B p₀)) :
    ∑ p ∈ F, 1 / ((p : ℕ) : ℝ) ^ s ≤
      log 4 * ((s : ℝ) / ((s : ℝ) - 1)) / (B ^ (s - 1) * log B) := by
  have hlB : 0 < log B := log_pos hB
  set N := ⌈B⌉₊
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (by
    simp only [N, ne_eq, Nat.ceil_eq_zero, not_le]; linarith)
  have hNB : B ≤ N := Nat.le_ceil B
  set G := F.map (Function.Embedding.subtype _)
  set M := G.sup id
  have hsub : G ⊆ Icc N M := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_map.1 hn
    simp only [Function.Embedding.coe_subtype, mem_Icc]
    exact ⟨Nat.ceil_le.2 p.2.2.1, le_sup (f := id) hn⟩
  have step1 : ∑ p ∈ F, 1 / ((p : ℕ) : ℝ) ^ s ≤ ∑ p ∈ F, lp p / ((p : ℕ) : ℝ) ^ s / log B := by
    refine sum_le_sum fun p _ => ?_
    have hp := p.2
    have hpB : log B ≤ log (p : ℕ) := log_le_log (by linarith) hp.2.1
    have hpos : 0 < ((p : ℕ) : ℝ) ^ s := pow_pos (by linarith [hp.2.1]) _
    simp only [lp, hp.1, ↓reduceIte]
    rw [div_div, div_le_div_iff₀ hpos (by positivity)]
    nlinarith
  have step2 : ∑ p ∈ F, lp p / ((p : ℕ) : ℝ) ^ s = ∑ n ∈ G, lp n / (n : ℝ) ^ s := by
    rw [sum_map]; rfl
  rw [← sum_div, step2] at step1
  have step3 : ∑ n ∈ G, lp n / (n : ℝ) ^ s ≤ ∑ n ∈ Icc N M, lp n / (n : ℝ) ^ s :=
    sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => div_nonneg (lp_nonneg n) (by positivity)
  have step4 := sum_lp_div_pow_le hs hN M
  have hNs : B ^ (s - 1) ≤ (N : ℝ) ^ (s - 1) := pow_le_pow_left₀ (by linarith) hNB _
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hl4 : 0 ≤ log 4 * ((s : ℝ) / ((s : ℝ) - 1)) := by
    have : 0 ≤ log 4 := log_nonneg (by norm_num)
    positivity
  calc _ ≤ _ := step1
    _ ≤ (log 4 * ((s : ℝ) / ((s : ℝ) - 1)) / (N : ℝ) ^ (s - 1)) / log B := by
        gcongr; exact step3.trans step4
    _ ≤ (log 4 * ((s : ℝ) / ((s : ℝ) - 1)) / B ^ (s - 1)) / log B := by
        gcongr
    _ = _ := by rw [div_div]

lemma summable_inv_pow {s : ℕ} (hs : 2 ≤ s) {B : ℝ} (hB : 1 < B) (p₀ : ℕ) :
    Summable fun p : PS B p₀ => 1 / ((p : ℕ) : ℝ) ^ s :=
  summable_of_sum_le (fun _ => by positivity) (sum_inv_pow_le hs hB p₀)

lemma tsum_inv_pow_le {s : ℕ} (hs : 2 ≤ s) {B : ℝ} (hB : 1 < B) (p₀ : ℕ) :
    ∑' p : PS B p₀, 1 / ((p : ℕ) : ℝ) ^ s ≤
      log 4 * ((s : ℝ) / ((s : ℝ) - 1)) / (B ^ (s - 1) * log B) :=
  Real.tsum_le_of_sum_le (fun _ => by positivity) (sum_inv_pow_le hs hB p₀)

/-- `−log(1 − y) ≤ 2 log 2·y` for `0 ≤ y ≤ 1/2` (concavity of `log`). -/
lemma neg_log_one_sub_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    -log (1 - y) ≤ 2 * log 2 * y := by
  have hc := strictConcaveOn_log_Ioi.concaveOn
  have := hc.2 (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < 1 / 2))
    (by linarith : (0 : ℝ) ≤ 1 - 2 * y) (by linarith : (0 : ℝ) ≤ 2 * y)
    (by ring : (1 - 2 * y) + 2 * y = 1)
  simp only [smul_eq_mul, log_one, mul_zero, zero_add] at this
  have e : (1 - 2 * y) * 1 + 2 * y * (1 / 2) = 1 - y := by ring
  rw [e, one_div, log_inv] at this
  linarith

/-- **The Euler product** `P_{s,ρ}(B) = ∏_{p ≥ B, p ≠ p₀} (1 − 2^{sρ}/p^s)` ([CNT12, §6]). -/
noncomputable def eulerP (s ρ : ℕ) (B : ℝ) (p₀ : ℕ) : ℝ :=
  ∏' p : PS B p₀, (1 - (2 : ℝ) ^ (s * ρ) / ((p : ℕ) : ℝ) ^ s)

/-- **Lemma 6** ([CNT12, §6]), sharp form: for `s ≥ 2` and `B > 2^{ρ+1/s}`,
`1 − P_{s,ρ}(B) ≤ 4(log 2)²·(s/(s−1))·2^{sρ}/(B^{s−1} log B)`. -/
theorem lemma_6_sharp {s ρ : ℕ} (hs : 2 ≤ s) {B : ℝ} (hB : (2 : ℝ) ^ ((ρ : ℝ) + 1 / s) < B)
    (p₀ : ℕ) :
    1 - eulerP s ρ B p₀ ≤
      4 * log 2 ^ 2 * ((s : ℝ) / ((s : ℝ) - 1)) * (2 : ℝ) ^ (s * ρ) / (B ^ (s - 1) * log B) := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hB1 : 1 < B := by
    refine lt_of_le_of_lt ?_ hB
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have hB0 : 0 < B := by linarith
  -- `2^{sρ}/B^s < 1/2`
  have hBs : (2 : ℝ) * 2 ^ (s * ρ) < B ^ s := by
    have h1 : ((2 : ℝ) ^ ((ρ : ℝ) + 1 / s)) ^ s < B ^ s :=
      pow_lt_pow_left₀ hB (by positivity) (by omega)
    have h2 : ((2 : ℝ) ^ ((ρ : ℝ) + 1 / s)) ^ s = 2 * 2 ^ (s * ρ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have : ((ρ : ℝ) + 1 / s) * (s : ℝ) = ((s * ρ : ℕ) : ℝ) + 1 := by
        push_cast; field_simp
      rw [this, Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one]; ring
    linarith
  set y : PS B p₀ → ℝ := fun p => (2 : ℝ) ^ (s * ρ) / ((p : ℕ) : ℝ) ^ s
  have hy0 : ∀ p, 0 ≤ y p := fun p => by positivity
  have hy1 : ∀ p, y p ≤ 1 / 2 := by
    intro p
    have hpB : B ≤ ((p : ℕ) : ℝ) := p.2.2.1
    have : B ^ s ≤ ((p : ℕ) : ℝ) ^ s := pow_le_pow_left₀ hB0.le hpB _
    simp only [y]
    rw [div_le_div_iff₀ (pow_pos (by linarith) _) (by norm_num)]
    linarith
  have hsum : Summable y := by
    have := (summable_inv_pow hs hB1 p₀).mul_left ((2 : ℝ) ^ (s * ρ))
    refine this.congr fun p => ?_
    simp only [y]; ring
  have hlog : Summable fun p => log (1 + -y p) :=
    Real.summable_log_one_add_of_summable hsum.neg
  have hpos : ∀ p, 0 < 1 + -y p := fun p => by linarith [hy1 p]
  have hP : eulerP s ρ B p₀ = rexp (∑' p, log (1 + -y p)) := by
    rw [Real.rexp_tsum_eq_tprod hpos hlog]
    unfold eulerP
    congr 1
  -- `S = Σ −log(1 − y) ≤ 2 log 2 · Σ y`
  set S := ∑' p, -log (1 + -y p)
  have hS : S ≤ 2 * log 2 * ∑' p, y p := by
    rw [← tsum_mul_left]
    refine hlog.neg.tsum_le_tsum (fun p => ?_) (hsum.mul_left _)
    have := neg_log_one_sub_le (hy0 p) (hy1 p)
    simpa [sub_eq_add_neg] using this
  have hSy : ∑' p, y p ≤ (2 : ℝ) ^ (s * ρ) *
      (log 4 * ((s : ℝ) / ((s : ℝ) - 1)) / (B ^ (s - 1) * log B)) := by
    have e : (fun p => y p) = fun p : PS B p₀ => (2 : ℝ) ^ (s * ρ) * (1 / ((p : ℕ) : ℝ) ^ s) := by
      funext p; simp only [y]; ring
    rw [e, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (tsum_inv_pow_le hs hB1 p₀) (by positivity)
  have h1P : 1 - eulerP s ρ B p₀ ≤ S := by
    rw [hP]
    have := Real.add_one_le_exp (∑' p, log (1 + -y p))
    have hS' : S = -(∑' p, log (1 + -y p)) := tsum_neg
    linarith
  have hl4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  calc 1 - eulerP s ρ B p₀ ≤ S := h1P
    _ ≤ 2 * log 2 * ((2 : ℝ) ^ (s * ρ) *
          (log 4 * ((s : ℝ) / ((s : ℝ) - 1)) / (B ^ (s - 1) * log B))) := by
        refine hS.trans ?_
        exact mul_le_mul_of_nonneg_left hSy (by positivity)
    _ = _ := by rw [hl4]; ring

/-- **Lemma 6** ([CNT12, §6]): for `s ≥ 2` and `B > 2^{ρ+1/s}`,
`1 − P_{s,ρ}(B) < (2s/(s−1))·2^{sρ}/(B^{s−1} log B)`. -/
theorem lemma_6 {s ρ : ℕ} (hs : 2 ≤ s) {B : ℝ} (hB : (2 : ℝ) ^ ((ρ : ℝ) + 1 / s) < B)
    (p₀ : ℕ) :
    1 - eulerP s ρ B p₀ <
      2 * (s : ℝ) / ((s : ℝ) - 1) * ((2 : ℝ) ^ (s * ρ) / (B ^ (s - 1) * log B)) := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hB1 : 1 < B := by
    refine lt_of_le_of_lt ?_ hB
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have hK : 0 < (s : ℝ) / ((s : ℝ) - 1) * ((2 : ℝ) ^ (s * ρ) / (B ^ (s - 1) * log B)) := by
    have : 0 < log B := log_pos hB1
    have : (0 : ℝ) < (s : ℝ) - 1 := by linarith
    have : 0 < B ^ (s - 1) := pow_pos (by linarith) _
    positivity
  have h := lemma_6_sharp hs hB p₀
  have hl2 : log 2 < 0.6931471808 := log_two_lt_d9
  have hl2' : 0 < log 2 := log_pos (by norm_num)
  have hc : 4 * log 2 ^ 2 < 2 := by nlinarith
  calc 1 - eulerP s ρ B p₀ ≤ _ := h
    _ = 4 * log 2 ^ 2 * ((s : ℝ) / ((s : ℝ) - 1) *
          ((2 : ℝ) ^ (s * ρ) / (B ^ (s - 1) * log B))) := by ring
    _ < 2 * ((s : ℝ) / ((s : ℝ) - 1) * ((2 : ℝ) ^ (s * ρ) / (B ^ (s - 1) * log B))) := by
        gcongr
    _ = _ := by ring

/-- `B = 2^e` with `e·(s−1) = t`: the bound of Lemma 6 becomes
`(2s/(s−1))·2^{sρ}/(2^t·e·log 2)`. -/
lemma bound_at_pow {s ρ : ℕ} (hs : 2 ≤ s) {e : ℝ} (t : ℕ) (he : e * ((s : ℝ) - 1) = t) :
    2 * (s : ℝ) / ((s : ℝ) - 1) * ((2 : ℝ) ^ (s * ρ) /
      (((2 : ℝ) ^ e) ^ (s - 1) * log ((2 : ℝ) ^ e))) =
      2 * (s : ℝ) / ((s : ℝ) - 1) * ((2 : ℝ) ^ (s * ρ) / ((2 : ℝ) ^ t * (e * log 2))) := by
  have hs1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [← Real.rpow_natCast ((2 : ℝ) ^ e), ← Real.rpow_mul (by norm_num), hs1, he,
    Real.rpow_natCast, Real.log_rpow (by norm_num)]

/-- [CNT12, §6], after Lemma 6: with `B = 2^{sρ/(s−1)}`, `P_{s,ρ}(B) > 1 − 2/(ρ log 2)`
(`ρ ≥ 1`). -/
theorem lemma_6_cor1 {s ρ : ℕ} (hs : 2 ≤ s) (hρ : 1 ≤ ρ) (p₀ : ℕ) :
    1 - 2 / (ρ * log 2) < eulerP s ρ ((2 : ℝ) ^ ((s * ρ : ℕ) / ((s : ℝ) - 1))) p₀ := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hρR : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  set e : ℝ := (s * ρ : ℕ) / ((s : ℝ) - 1)
  have hB : (2 : ℝ) ^ ((ρ : ℝ) + 1 / s) < (2 : ℝ) ^ e := by
    refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
    simp only [e]; push_cast
    rw [lt_div_iff₀ hs1]
    have : ((ρ : ℝ) + 1 / s) * ((s : ℝ) - 1) = s * ρ - ρ + 1 - 1 / s := by field_simp; ring
    rw [this]
    have : (0 : ℝ) < 1 / s := by positivity
    nlinarith
  have h := lemma_6 hs hB p₀
  rw [bound_at_pow hs (s * ρ) (by simp only [e]; field_simp)] at h
  have : 2 * (s : ℝ) / ((s : ℝ) - 1) * ((2 : ℝ) ^ (s * ρ) / ((2 : ℝ) ^ (s * ρ) * (e * log 2))) =
      2 / (ρ * log 2) := by
    simp only [e]; push_cast; field_simp
  linarith

/-- [CNT12, §6], after Lemma 6: with `B = 2^{(s+1)ρ/(s−1)}`, `P_{s,ρ}(B) > 1 − 2^{−ρ}`.
The bound of Lemma 6 gives this for `ρ ≥ 3` (it needs `2s ≤ (s+1)ρ log 2`); the paper states
no condition. -/
theorem lemma_6_cor2 {s ρ : ℕ} (hs : 2 ≤ s) (hρ : 3 ≤ ρ) (p₀ : ℕ) :
    1 - 1 / (2 : ℝ) ^ ρ < eulerP s ρ ((2 : ℝ) ^ (((s + 1) * ρ : ℕ) / ((s : ℝ) - 1))) p₀ := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hρR : (3 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  have hl2 : 0.6931471803 < log 2 := log_two_gt_d9
  set e : ℝ := ((s + 1) * ρ : ℕ) / ((s : ℝ) - 1)
  have hB : (2 : ℝ) ^ ((ρ : ℝ) + 1 / s) < (2 : ℝ) ^ e := by
    refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
    simp only [e]; push_cast
    rw [lt_div_iff₀ hs1]
    have : ((ρ : ℝ) + 1 / s) * ((s : ℝ) - 1) = s * ρ - ρ + 1 - 1 / s := by field_simp; ring
    rw [this]
    have : (0 : ℝ) < 1 / s := by positivity
    nlinarith
  have h := lemma_6 hs hB p₀
  rw [bound_at_pow hs ((s + 1) * ρ) (by simp only [e]; field_simp)] at h
  have h2 : (0 : ℝ) < 2 ^ ρ := by positivity
  have e1 : 2 * (s : ℝ) / ((s : ℝ) - 1) * ((2 : ℝ) ^ (s * ρ) /
      ((2 : ℝ) ^ ((s + 1) * ρ) * (e * log 2))) =
      (2 * s / ((s + 1) * ρ * log 2)) * (1 / (2 : ℝ) ^ ρ) := by
    simp only [e]
    rw [show (s + 1) * ρ = s * ρ + ρ by ring, pow_add]
    push_cast
    field_simp
  have hle : 2 * (s : ℝ) / ((s + 1) * ρ * log 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h3 : 3 * ((s : ℝ) + 1) ≤ ((s : ℝ) + 1) * ρ := by
      have := mul_le_mul_of_nonneg_left hρR (by positivity : (0 : ℝ) ≤ (s : ℝ) + 1)
      linarith
    have h4 : 3 * ((s : ℝ) + 1) * 0.6931471803 ≤ ((s : ℝ) + 1) * ρ * log 2 := by
      calc 3 * ((s : ℝ) + 1) * 0.6931471803 ≤ ((s : ℝ) + 1) * ρ * 0.6931471803 :=
            mul_le_mul_of_nonneg_right h3 (by norm_num)
        _ ≤ ((s : ℝ) + 1) * ρ * log 2 :=
            mul_le_mul_of_nonneg_left hl2.le (by positivity)
    linarith
  have : (2 * s / ((s + 1) * ρ * log 2)) * (1 / (2 : ℝ) ^ ρ) ≤ 1 / (2 : ℝ) ^ ρ :=
    mul_le_of_le_one_left (by positivity) hle
  linarith

end FheSchemes.EulerProduct
