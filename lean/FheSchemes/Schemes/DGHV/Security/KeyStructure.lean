/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Algorithms
import FheSchemes.Schemes.DGHV.Correctness
import FheSchemes.Common.Probability.Event

/-!
# The KeyGen distribution and the shape of its keys ([DGHV10, §3 and §4.1, Step 1])

* `pkOf`, `keyGood`, `keyGen_eq`: KeyGen on coins `xs` outputs `pkOf xs` exactly when
  "`x_0` is odd and `r_p(x_0)` is even" (after relabeling).
* `keyGenDist`: KeyGen with its restarts, i.e. the coins `xs ← D_{γ,ρ}(p)^{τ+1}` conditioned
  on `keyGood` (`PMF.filter`), mapped by `pkOf`.
* `simKeyDist` ([DGHV10, §4.1, Step 1]): the solver's key, "`B` draws `τ + 1` samples ...
  relabels so that `x_0` is the largest. It restarts unless `x_0` is odd".
  `simKeyDist_filter`: "if `r_p(x_0)` happens to be even then the distribution induced on the
  public key is identical to that of the scheme".
* `pk_structure`: every key in the support has the form required by Lemma 4.3:
  `x_0 = q_0·p + 2h_0` with `q_0` odd, `|h_0| ≤ 2^ρ`, `x_i = q_i·p + r_i` with
  `0 ≤ q_i ≤ q_0` and `|r_i| < 2^ρ`, when `4·2^ρ < p`.
-/

namespace FheSchemes.DGHV

open PMF ApproxGCD
open scoped Classical

variable {τ : ℕ}

/-- The public key read off the relabeled coins. -/
noncomputable def pkOf (xs : Fin (τ + 1) → ℤ) : PublicKey τ :=
  ⟨relabel xs 0, fun i => relabel xs i.succ⟩

/-- KeyGen does not restart: "`x_0` is odd and `r_p(x_0)` is even". -/
def keyGood (p : ℕ) (xs : Fin (τ + 1) → ℤ) : Prop :=
  Odd (relabel xs 0) ∧ Even (rp p (relabel xs 0))

lemma keyGen_eq (p : ℕ) (xs : Fin (τ + 1) → ℤ) :
    keyGen p xs = if keyGood p xs then some (pkOf xs) else none := by
  unfold keyGen keyGood pkOf
  split_ifs <;> simp_all

lemma mem_support_iid {α : Type*} (P : PMF α) :
    ∀ (n : ℕ) {xs : Fin n → α}, xs ∈ (iid P n).support → ∀ i, xs i ∈ P.support
  | 0, _, _, i => i.elim0
  | n + 1, xs, h, i => by
    rw [iid, mem_support_bind_iff] at h
    obtain ⟨x, hx, h⟩ := h
    rw [mem_support_bind_iff] at h
    obtain ⟨ys, hys, h⟩ := h
    rw [mem_support_pure_iff] at h
    subst h
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hx
    · simpa using mem_support_iid P n hys j

lemma iid_const_mem_support {α : Type*} (P : PMF α) {x : α} (hx : x ∈ P.support) :
    ∀ n : ℕ, (fun _ : Fin n => x) ∈ (iid P n).support
  | 0 => by
    rw [iid, mem_support_pure_iff]; funext i; exact i.elim0
  | n + 1 => by
    rw [iid, mem_support_bind_iff]
    refine ⟨x, hx, ?_⟩
    rw [mem_support_bind_iff]
    refine ⟨fun _ => x, iid_const_mem_support P hx n, ?_⟩
    rw [mem_support_pure_iff]
    funext i; refine Fin.cases rfl (fun j => rfl) i

lemma p_mem_support_dist {γ ρ p : ℕ} (hp : 0 < p) (hpγ : 2 * p ≤ 2 ^ γ) :
    (p : ℤ) ∈ (dist γ ρ p).support := by
  rw [ApproxGCD.dist, mem_support_bind_iff]
  have h1 : 1 < qCount γ p := (lt_qCount_iff hp 1).mpr (by omega)
  refine ⟨⟨1, h1⟩, by simp, ?_⟩
  rw [support_map]
  refine ⟨noiseOf ρ ⟨2 ^ ρ - 1, ?_⟩, ?_, ?_⟩
  · unfold rCount; have := Nat.one_le_two_pow (n := ρ); omega
  · rw [noise, support_map]
    exact ⟨_, by rw [PMF.mem_support_iff, uniform_apply]; exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _), rfl⟩
  · simp only [noiseOf]
    push_cast [Nat.cast_sub (Nat.one_le_two_pow)]
    ring

/-- KeyGen succeeds with positive probability (needed for the restart loop to be a
distribution): all coins equal to `p` give a good key. -/
lemma keyGood_exists {γ ρ p : ℕ} (hp : Odd p) (hpγ : 2 * p ≤ 2 ^ γ) :
    ∃ xs ∈ {xs | keyGood p xs}, xs ∈ (iid (dist γ ρ p) (τ + 1)).support := by
  refine ⟨fun _ => (p : ℤ), ?_, iid_const_mem_support _ (p_mem_support_dist hp.pos hpγ) _⟩
  have hp0 : NeZero p := ⟨hp.pos.ne'⟩
  simp only [Set.mem_setOf_eq, keyGood, relabel, Function.comp_apply]
  refine ⟨by exact_mod_cast hp, ?_⟩
  have := rp_mul_add (p := p) 1 0 (by simp; exact hp.pos)
  simp only [one_mul, add_zero] at this
  rw [this]; exact ⟨0, by simp⟩

/-- **Definition** (KeyGen with restarts, [DGHV10, §3]). -/
noncomputable def keyGenDist (γ ρ p : ℕ) (h : ∃ xs ∈ {xs | keyGood p xs},
    xs ∈ (iid (dist γ ρ p) (τ + 1)).support) : PMF (PublicKey τ) :=
  ((iid (dist γ ρ p) (τ + 1)).filter {xs | keyGood p xs} h).map pkOf

/-- The solver's restart condition: "It restarts unless `x_0` is odd". -/
def simGood (xs : Fin (τ + 1) → ℤ) : Prop := Odd (relabel xs 0)

/-- **Algorithm** (Step 1 of the solver, [DGHV10, §4.1]): the coins of the solver's key. -/
noncomputable def simCoins (γ ρ p : ℕ) (h : ∃ xs ∈ {xs | simGood xs},
    xs ∈ (iid (dist γ ρ p) (τ + 1)).support) : PMF (Fin (τ + 1) → ℤ) :=
  (iid (dist γ ρ p) (τ + 1)).filter {xs | simGood xs} h

lemma filter_filter {α : Type*} (P : PMF α) (s t : Set α)
    (hs : ∃ a ∈ s, a ∈ P.support) (hst : ∃ a ∈ t, a ∈ (P.filter s hs).support)
    (h : ∃ a ∈ s ∩ t, a ∈ P.support) :
    (P.filter s hs).filter t hst = P.filter (s ∩ t) h := by
  set Zs := ∑' a, s.indicator P a
  set Zst := ∑' a, (s ∩ t).indicator P a
  have hZs0 : Zs ≠ 0 := by
    obtain ⟨b, hbs, hb⟩ := hs
    exact ENNReal.summable.tsum_ne_zero_iff.mpr ⟨b, by
      rw [Set.indicator_of_mem hbs]; exact (PMF.mem_support_iff _ _).mp hb⟩
  have hZsT : Zs ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by
    rw [← P.tsum_coe]; exact ENNReal.tsum_le_tsum fun a => Set.indicator_le_self _ _ a)
  have key : ∀ a, t.indicator (fun a => s.indicator P a * Zs⁻¹) a =
      (s ∩ t).indicator P a * Zs⁻¹ := by
    intro a
    by_cases ha : a ∈ s <;> by_cases hb : a ∈ t <;> simp [Set.indicator, ha, hb]
  ext a
  simp only [filter_apply]
  have e1 : (fun a => t.indicator (fun a => s.indicator P a * Zs⁻¹) a) =
      fun a => (s ∩ t).indicator P a * Zs⁻¹ := funext key
  change t.indicator (fun a => s.indicator P a * Zs⁻¹) a *
      (∑' a, t.indicator (fun a => s.indicator P a * Zs⁻¹) a)⁻¹ = _
  rw [e1, key, ENNReal.tsum_mul_right, ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr hZs0))
    (Or.inr (ENNReal.inv_ne_zero.mpr hZsT)), inv_inv, mul_assoc, mul_comm (Zst⁻¹), ← mul_assoc
    (Zs⁻¹), ENNReal.inv_mul_cancel hZs0 hZsT, one_mul]

/-- **Step 1** ([DGHV10, §4.1]): conditioned on `r_p(x_0)` being even, the solver's key has
exactly the KeyGen distribution. -/
theorem simKeyDist_filter {γ ρ p : ℕ}
    (hs : ∃ xs ∈ {xs | simGood xs}, xs ∈ (iid (dist γ ρ p) (τ + 1)).support)
    (ht : ∃ xs ∈ {xs | Even (rp p (relabel xs 0))}, xs ∈ (simCoins γ ρ p hs).support)
    (hk : ∃ xs ∈ {xs | keyGood p xs}, xs ∈ (iid (dist γ ρ p) (τ + 1)).support) :
    ((simCoins γ ρ p hs).filter {xs | Even (rp p (relabel xs 0))} ht).map pkOf =
      keyGenDist γ ρ p hk := by
  unfold simCoins keyGenDist
  rw [filter_filter _ _ _ hs ht hk]
  rfl

/-- **The shape of the keys** ([DGHV10, §3, Lemma 4.3]): every key KeyGen can output satisfies
the hypotheses of Lemma 4.3, with `q_0 = q_p(x_0)` odd, `q_i ≤ q_0` and `x_0 > 0`. -/
theorem pk_structure {γ ρ p : ℕ} (hp : Odd p) (hρp : 4 * 2 ^ ρ < p)
    {xs : Fin (τ + 1) → ℤ} (hxs : xs ∈ (iid (dist γ ρ p) (τ + 1)).support)
    (hgood : keyGood p xs) :
    ∃ (q0 h0 : ℤ) (q rr : Fin τ → ℤ),
      0 < (pkOf xs).x0 ∧ (pkOf xs).x0 = q0 * p + 2 * h0 ∧
      (∀ i, (pkOf xs).x i = q i * p + rr i) ∧ Odd q0 ∧ |h0| ≤ 2 ^ ρ ∧
      (∀ i, 0 ≤ q i ∧ q i ≤ q0) ∧ (∀ i, |rr i| ≤ 2 ^ ρ) ∧ 0 < q0 ∧ (q0 : ℤ) * p < 2 ^ γ := by
  have hp0 : 0 < p := hp.pos
  have : NeZero p := ⟨hp0.ne'⟩
  have hmem : ∀ i, relabel xs i ∈ (dist γ ρ p).support := fun i =>
    mem_support_iid _ _ hxs _
  choose Q R hQR hQγ hR using fun i => mem_support_dist hp0 (hmem i)
  have hρp' : 4 * (2 : ℤ) ^ ρ < p := by exact_mod_cast hρp
  have hRs : ∀ i, 2 * |R i| < p := fun i => by have := hR i; linarith
  obtain ⟨hodd, heven⟩ := hgood
  have hrp0 : rp p (relabel xs 0) = R 0 := by rw [hQR 0]; exact rp_mul_add _ _ (hRs 0)
  rw [hrp0] at heven
  obtain ⟨h0, hh0⟩ := heven
  have hQodd : Odd (Q 0 : ℤ) := by
    rw [hQR 0, hh0] at hodd
    have hpo : Odd (p : ℤ) := by exact_mod_cast hp
    by_contra hne
    rw [Int.not_odd_iff_even] at hne
    have : Even ((Q 0 : ℤ) * p + (h0 + h0)) := Even.add (hne.mul_right _) ⟨h0, rfl⟩
    exact (Int.not_even_iff_odd.mpr hodd) this
  have hmax : ∀ i, relabel xs i ≤ relabel xs 0 := by
    intro i
    simp only [relabel, Function.comp_apply, Equiv.swap_apply_left]
    exact le_argmax xs _
  have hqle : ∀ i, (Q i : ℤ) ≤ Q 0 := by
    intro i
    have h := hmax i
    rw [hQR i, hQR 0] at h
    by_contra hlt
    push Not at hlt
    have h1 : (Q 0 : ℤ) + 1 ≤ Q i := by omega
    have := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℤ) p)
    have := abs_le.mp (hR i).le; have := abs_le.mp (hR 0).le
    nlinarith
  have hQ0 : (0 : ℤ) < Q 0 := by
    obtain ⟨k, hk⟩ := hQodd; omega
  refine ⟨Q 0, h0, fun i => Q i.succ, fun i => R i.succ, ?_, ?_, fun i => hQR i.succ, hQodd,
    ?_, fun i => ⟨Nat.cast_nonneg _, hqle i.succ⟩, fun i => (hR i.succ).le, hQ0, ?_⟩
  · show 0 < relabel xs 0
    rw [hQR 0]
    have := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ Q 0 by omega) (Nat.cast_nonneg (α := ℤ) p)
    have := abs_le.mp (hR 0).le
    nlinarith
  · show relabel xs 0 = _; rw [hQR 0, hh0]; ring
  · have := hR 0; rw [hh0] at this
    have h2 : |h0 + h0| = 2 * |h0| := by rw [← two_mul, abs_mul]; norm_num
    rw [h2] at this
    have := abs_nonneg h0; have : (0 : ℤ) ≤ 2 ^ ρ := by positivity
    linarith
  · exact_mod_cast hQγ 0

end FheSchemes.DGHV
