/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.MultilinearFactor
import FheSchemes.Common.LinearZeros

/-!
# Zeros of an irreducible block-multilinear form ([CNT12, §4.1])

[CNT12, §4.1] bounds `#V_a(𝔽_q)` for the form
`P_a = Σ_I a_I·x^{(1)}_{I_1} ⋯ x^{(d)}_{I_d}` by the Cafure–Matera explicit Lang–Weil bound
(Lemma 2): if `P_a` is absolutely irreducible, `#V_a ≤ q^{N−1} + (d−1)(d−2)q^{N−3/2} +
5d^{13/3}q^{N−2}` (`N = dβ`). That bound rests on the Riemann hypothesis for curves over
finite fields. For the block-multilinear forms of Theorem 2 we prove instead, with linear
algebra and the Schwartz–Zippel bound only:

  **`card_zeros_le`**: if `P_a` is irreducible over `F` (a finite field), then
  `#V_a(F) ≤ |F|^{N−1} + (d−1)²·|F|^{N−2}`.

This is stronger than what Lemma 2 gives in the proof of Theorem 2 (irreducibility over `F`
instead of over `F̄`, and no `q^{N−3/2}` term).

**Proof.** For a set `S` of blocks, the slice `slice a S I = Σ_{J|_S = I|_S} a_J·x_{J,S^c}`
is the coefficient of `∏_{s∈S} x_{s,I_s}` in `P_a`. Let `Z(S)` be the number of points where
every slice of level `S` vanishes, so `Z(∅) = #V_a` and `Z(all) = 0`. For `j ∉ S`,
`slice a S I = Σ_i x_{j,i}·slice a (S∪{j}) (I[j↦i])` (`slice_peel`), so with the other
coordinates fixed the slices of level `S` vanish on the kernel of the matrix
`N_{I,i} = slice a (S∪{j}) (I[j↦i])`. Counting the kernel (`LinearZeros.card_ker_one`,
`card_ker_two`): `Z(S) ≤ Z(S∪{j}) + #{minor = 0}/q + q^{N−2}` for any `2 × 2` minor of `N`.

If `S ≠ ∅` and every `2 × 2` minor of `N` vanishes as a polynomial, then
`N_{r₀,c₀}·P_a = A·B` with `A = Σ_r x_{r,S}·N_{r,c₀}` (no block `j`) and
`B = Σ_i x_{j,i}·N_{r₀,i}` (no block of `S`). As `P_a` is prime (`MvPolynomial` is a UFD) and
has degree `1` in every block, it divides neither (`not_dvd_of_psi`): so `P_a` irreducible
gives a nonzero minor (`exists_minor_ne_zero`), of total degree `≤ 2(#S^c − 1)`, and
Schwartz–Zippel bounds its zeros. Summing, `Z({j₀}) ≤ (d−1)²q^{N−2}`, and the first step
(`S = ∅`, a `1 × β` matrix) adds `q^{N−1}`.
-/

namespace FheSchemes.MultilinearForm

open MvPolynomial Finset

variable {K : Type*} [Field K] {d β : ℕ}

/-- The slice of level `S` at `I`: the coefficient of `∏_{s ∈ S} x_{s, I_s}` in `P_a`. -/
noncomputable def slice (a : (Fin d → Fin β) → K) (S : Finset (Fin d)) (I : Fin d → Fin β) :
    MvPolynomial (Fin d × Fin β) K :=
  ∑ J ∈ univ.filter (fun J : Fin d → Fin β => ∀ s ∈ S, J s = I s), monomial (monoT Sᶜ J) (a J)

lemma slice_empty (a : (Fin d → Fin β) → K) (I : Fin d → Fin β) : slice a ∅ I = form a := by
  unfold slice form mono
  simp

lemma slice_univ (a : (Fin d → Fin β) → K) (I : Fin d → Fin β) :
    slice a univ I = C (a I) := by
  unfold slice
  rw [sum_eq_single I]
  · simp [monoT]
  · intro J hJ hne
    simp only [mem_filter, mem_univ, true_and] at hJ
    exact absurd (funext fun s => by simpa using hJ s) hne
  · simp

lemma monoT_insert (T : Finset (Fin d)) (I : Fin d → Fin β) {j : Fin d} (hj : j ∉ T) :
    monoT (insert j T) I = Finsupp.single (j, I j) 1 + monoT T I := by
  unfold monoT; rw [sum_insert hj]

/-- **Peeling block `j`**: `slice a S I = Σ_i x_{j,i}·slice a (S ∪ {j}) (I[j ↦ i])`. -/
lemma slice_peel (a : (Fin d → Fin β) → K) {S : Finset (Fin d)} {j : Fin d} (hj : j ∉ S)
    (I : Fin d → Fin β) :
    slice a S I = ∑ i, X (j, i) * slice a (insert j S) (Function.update I j i) := by
  unfold slice
  rw [← sum_fiberwise (univ.filter (fun J : Fin d → Fin β => ∀ s ∈ S, J s = I s))
    (fun J => J j)]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  have hset : (univ.filter (fun J : Fin d → Fin β => ∀ s ∈ S, J s = I s)).filter
      (fun J => J j = i) =
      univ.filter (fun J : Fin d → Fin β => ∀ s ∈ insert j S, J s = Function.update I j i s) := by
    ext J
    simp only [mem_filter, mem_univ, true_and, mem_insert, forall_eq_or_imp,
      Function.update_self]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2, fun s hs => ?_⟩
      rw [Function.update_of_ne (by rintro rfl; exact hj hs)]; exact h1 s hs
    · rintro ⟨h2, h1⟩
      refine ⟨fun s hs => ?_, h2⟩
      have := h1 s hs
      rwa [Function.update_of_ne (by rintro rfl; exact hj hs)] at this
  rw [hset]
  refine sum_congr rfl fun J hJ => ?_
  simp only [mem_filter, mem_univ, true_and, mem_insert, forall_eq_or_imp,
    Function.update_self] at hJ
  have hc : Sᶜ = insert j (insert j S)ᶜ := by
    ext t; by_cases h : t = j <;> simp_all
  have hnot : j ∉ (insert j S)ᶜ := by simp
  rw [hc, monoT_insert _ _ hnot, X, monomial_mul_monomial, one_mul, hJ.1]

/-- Every slice is homogeneous of degree `[j ∉ S]` in block `j`. -/
lemma psi_slice (j : Fin d) (a : (Fin d → Fin β) → K) (S : Finset (Fin d)) (I : Fin d → Fin β) :
    psi j (slice a S I) = Polynomial.C (slice a S I) * Polynomial.X ^ (if j ∈ S then 0 else 1) := by
  unfold slice
  rw [map_sum, map_sum, sum_mul]
  refine sum_congr rfl fun J _ => ?_
  rw [psi_monomial, weight_monoT]
  simp [mem_compl]

lemma psi_X (j : Fin d) (s : Fin d × Fin β) :
    psi (K := K) j (X s) = Polynomial.C (X s) * Polynomial.X ^ (wt j s) := by
  simp [psi]

/-- `P_a = Σ_r x_{r,S}·slice a S r` over representatives `r` of the restrictions to `S`. -/
lemma form_eq_sum_slice (a : (Fin d → Fin β) → K) (S : Finset (Fin d)) (I₀ : Fin d → Fin β) :
    form a = ∑ r ∈ univ.filter (fun r : Fin d → Fin β => ∀ t ∉ S, r t = I₀ t),
      monomial (monoT S r) 1 * slice a S r := by
  classical
  have hmaps : ∀ J ∈ (univ : Finset (Fin d → Fin β)),
      mix S J I₀ ∈ univ.filter (fun r : Fin d → Fin β => ∀ t ∉ S, r t = I₀ t) := by
    intro J _; simp only [mem_filter, mem_univ, true_and]; intro t ht; simp [mix, ht]
  unfold form
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun r hr => ?_
  simp only [mem_filter, mem_univ, true_and] at hr
  unfold slice
  rw [mul_sum]
  have hset : univ.filter (fun J : Fin d → Fin β => mix S J I₀ = r) =
      univ.filter (fun J : Fin d → Fin β => ∀ s ∈ S, J s = r s) := by
    ext J
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro rfl s hs; simp [mix, hs]
    · intro h; funext k; unfold mix; split_ifs with hk
      · exact h k hk
      · exact (hr k hk).symm
  rw [hset]
  refine sum_congr rfl fun J hJ => ?_
  simp only [mem_filter, mem_univ, true_and] at hJ
  have hm : monoT S r = monoT S J := by
    unfold monoT; exact sum_congr rfl fun k hk => by rw [hJ k hk]
  rw [monomial_mul_monomial, one_mul, mono_eq_add S J, hm]

/-- A polynomial of degree `1` in block `j` divides no nonzero polynomial of degree `0`
there. -/
lemma not_dvd_of_psi (j : Fin d) {P f : MvPolynomial (Fin d × Fin β) K} (hP0 : P ≠ 0)
    (hP : psi j P = Polynomial.C P * Polynomial.X) (hf0 : f ≠ 0)
    (hf : psi j f = Polynomial.C f) : ¬ P ∣ f := by
  rintro ⟨g, rfl⟩
  have hg : g ≠ 0 := right_ne_zero_of_mul hf0
  have h := congrArg Polynomial.natDegree hf
  have h1 : Polynomial.C P * Polynomial.X ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.2 hP0) Polynomial.X_ne_zero
  rw [map_mul, hP, Polynomial.natDegree_C, Polynomial.natDegree_mul h1 (psi_ne_zero j hg),
    Polynomial.natDegree_C_mul_X _ hP0] at h
  omega

lemma form_ne_zero_of_irreducible {a : (Fin d → Fin β) → K} (h : Irreducible (form a)) :
    a ≠ 0 := by
  rintro rfl; apply h.ne_zero; simp [form]

/-- **Key step.** If `P_a` is irreducible, `S ≠ ∅` and `j ∉ S`, the matrix
`N_{I,i} = slice a (S ∪ {j}) (I[j ↦ i])` has a `2 × 2` minor that is a nonzero polynomial. -/
theorem exists_minor_ne_zero {a : (Fin d → Fin β) → K} (hirr : Irreducible (form a))
    {S : Finset (Fin d)} (hS : S.Nonempty) {j : Fin d} (hj : j ∉ S) :
    ∃ I₁ I₂ : Fin d → Fin β, ∃ i₁ i₂ : Fin β,
      slice a (insert j S) (Function.update I₁ j i₁) *
          slice a (insert j S) (Function.update I₂ j i₂) -
        slice a (insert j S) (Function.update I₁ j i₂) *
          slice a (insert j S) (Function.update I₂ j i₁) ≠ 0 := by
  classical
  obtain ⟨G, hG⟩ : ∃ G : (Fin d → Fin β) → Fin β → MvPolynomial (Fin d × Fin β) K,
      G = fun I i => slice a (insert j S) (Function.update I j i) := ⟨_, rfl⟩
  have hGe : ∀ I i, slice a (insert j S) (Function.update I j i) = G I i := by
    intro I i; rw [hG]
  simp only [hGe]
  by_contra hall
  push_neg at hall
  have hall' : ∀ I₁ I₂ i₁ i₂, G I₁ i₁ * G I₂ i₂ = G I₁ i₂ * G I₂ i₁ :=
    fun I₁ I₂ i₁ i₂ => sub_eq_zero.1 (hall I₁ I₂ i₁ i₂)
  have hP0 : form a ≠ 0 := hirr.ne_zero
  obtain ⟨I₀, -⟩ : ∃ I₀ : Fin d → Fin β, a I₀ ≠ 0 := by
    by_contra h; push_neg at h; exact form_ne_zero_of_irreducible hirr (funext h)
  have hform := form_eq_sum_slice a S I₀
  have hpeel : ∀ r, slice a S r = ∑ i, X (j, i) * G r i := by
    intro r; rw [slice_peel a hj r]; simp only [hGe]
  -- a nonzero entry of `N`
  obtain ⟨r₀, c₀, hg⟩ : ∃ r₀ c₀, G r₀ c₀ ≠ 0 := by
    by_contra h; push_neg at h
    apply hP0
    rw [hform]
    refine sum_eq_zero fun r _ => ?_
    rw [hpeel r]
    simp [h]
  obtain ⟨A, hA⟩ : ∃ A : MvPolynomial (Fin d × Fin β) K,
      A = ∑ r ∈ univ.filter (fun r : Fin d → Fin β => ∀ t ∉ S, r t = I₀ t),
        monomial (monoT S r) (1 : K) * G r c₀ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : MvPolynomial (Fin d × Fin β) K,
      B = ∑ i, X (j, i) * G r₀ i := ⟨_, rfl⟩
  have hAB : G r₀ c₀ * form a = A * B := by
    rw [hform, hA, hB, mul_sum, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [hpeel r, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have := hall' r₀ r c₀ i
    linear_combination (monomial (monoT S r) (1 : K) * X (j, i)) * this
  have hABne : A * B ≠ 0 := by rw [← hAB]; exact mul_ne_zero hg hP0
  have hprime : Prime (form a) := hirr.prime
  have hdvd : form a ∣ A * B := ⟨G r₀ c₀, by rw [← hAB, mul_comm]⟩
  have hpG : ∀ j' I i, j' ∈ insert j S → psi j' (G I i) = Polynomial.C (G I i) := by
    intro j' I i hj'
    rw [← hGe, psi_slice, if_pos hj', pow_zero, mul_one]
  rcases hprime.dvd_or_dvd hdvd with hdA | hdB
  · refine not_dvd_of_psi j hP0 (psi_form j a) (left_ne_zero_of_mul hABne) ?_ hdA
    rw [hA, map_sum, map_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [map_mul, map_mul, psi_monomial, weight_monoT, if_neg hj, pow_zero, mul_one,
      hpG j r c₀ (mem_insert_self _ _)]
  · obtain ⟨j₀, hj₀⟩ := hS
    have hne : j ≠ j₀ := fun h => hj (h ▸ hj₀)
    refine not_dvd_of_psi j₀ hP0 (psi_form j₀ a) (right_ne_zero_of_mul hABne) ?_ hdB
    rw [hB, map_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, psi_X, hpG j₀ r₀ i (mem_insert_of_mem hj₀)]
    simp [wt, hne]

/-! ### Counting over a finite field -/

section Count

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `F^{[d]×[β]} ≃ F^β × F^{rest}`: split off block `j`. -/
def blockSplit (j : Fin d) :
    (Fin d × Fin β → F) ≃ (Fin β → F) × ({s : Fin d × Fin β // s.1 ≠ j} → F) where
  toFun u := (fun i => u (j, i), fun s => u s.1)
  invFun p := fun s => if h : s.1 = j then p.1 s.2 else p.2 ⟨s, h⟩
  left_inv u := by
    funext ⟨k, i⟩
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  right_inv p := by
    obtain ⟨x, w⟩ := p
    refine Prod.ext (funext fun i => by simp) (funext fun ⟨s, h⟩ => by simp [h])

lemma blockSplit_symm_block (j : Fin d) (x : Fin β → F) (w) (i : Fin β) :
    (blockSplit j).symm (x, w) (j, i) = x i := by
  simp [blockSplit]

lemma blockSplit_symm_off (j : Fin d) (x x' : Fin β → F) (w) (s : Fin d × Fin β) (hs : s.1 ≠ j) :
    (blockSplit j).symm (x, w) s = (blockSplit j).symm (x', w) s := by
  simp [blockSplit, hs]

lemma card_split (j : Fin d) (P : (Fin d × Fin β → F) → Prop) [DecidablePred P] :
    #{u | P u} = ∑ w, #{x : Fin β → F | P ((blockSplit j).symm (x, w))} := by
  simp only [card_filter]
  rw [← (blockSplit j).symm.sum_comp, Fintype.sum_prod_type, sum_comm]

lemma card_fun_split (j : Fin d) :
    Fintype.card (Fin d × Fin β → F) =
      ∑ _w : ({s : Fin d × Fin β // s.1 ≠ j} → F), Fintype.card (Fin β → F) := by
  rw [← card_univ, ← filter_true_of_mem (s := (univ : Finset (Fin d × Fin β → F)))
    (p := fun _ => True) (fun _ _ => trivial), card_split j]
  simp

lemma card_const (c : Prop) [Decidable c] :
    #{x : Fin β → F | c} = if c then Fintype.card (Fin β → F) else 0 := by
  by_cases hc : c <;> simp [hc]

variable {O : Type*} [Fintype O]

/-- **The general counting step** (peeling block `j` when some `2 × 2` minor is given):
`q²·#{∀ o, Σ_i u_{j,i}·g_{o,i}(u) = 0} ≤ q²·#{g ≡ 0} + q·#{minor = 0} + q^N`, for `g`
independent of block `j`. -/
theorem fiber_step (j : Fin d) (g : O → Fin β → (Fin d × Fin β → F) → F)
    (hg : ∀ o i u u', (∀ s : Fin d × Fin β, s.1 ≠ j → u s = u' s) → g o i u = g o i u')
    (o₁ o₂ : O) (i₁ i₂ : Fin β) :
    Fintype.card F ^ 2 * #{u | ∀ o, ∑ i, u (j, i) * g o i u = 0} ≤
      Fintype.card F ^ 2 * #{u | ∀ o i, g o i u = 0} +
        Fintype.card F * #{u | g o₁ i₁ u * g o₂ i₂ u - g o₁ i₂ u * g o₂ i₁ u = 0} +
          Fintype.card (Fin d × Fin β → F) := by
  classical
  rw [card_split j, card_split j, card_split j, card_fun_split j, mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  set N : O → Fin β → F := fun o i => g o i ((blockSplit j).symm (0, w))
  have hN : ∀ x o i, g o i ((blockSplit j).symm (x, w)) = N o i := fun x o i =>
    hg o i _ _ fun s hs => blockSplit_symm_off j x 0 w s hs
  simp only [hN, blockSplit_symm_block, card_const]
  by_cases h0 : ∀ o i, N o i = 0
  · rw [if_pos h0]
    have : #{x : Fin β → F | ∀ o, ∑ i, x i * N o i = 0} ≤ Fintype.card (Fin β → F) :=
      card_le_univ _
    exact le_add_right (le_add_right (Nat.mul_le_mul_left (Fintype.card F ^ 2) this))
  rw [if_neg h0]
  push_neg at h0
  obtain ⟨o, i, hoi⟩ := h0
  by_cases hm : N o₁ i₁ * N o₂ i₂ - N o₁ i₂ * N o₂ i₁ = 0
  · rw [if_pos hm]
    have := LinearZeros.card_ker_one N hoi
    have h2 : Fintype.card F ^ 2 * #{x : Fin β → F | ∀ o, ∑ i, x i * N o i = 0} ≤
        Fintype.card F * Fintype.card (Fin β → F) := by
      calc _ = Fintype.card F * (Fintype.card F * #{x : Fin β → F | ∀ o, ∑ i, x i * N o i = 0}) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ this
    linarith
  · rw [if_neg hm]
    have := LinearZeros.card_ker_two N hm
    linarith

/-- **The first counting step** (a single linear form in block `j`). -/
theorem fiber_step_one (j : Fin d) (g : O → Fin β → (Fin d × Fin β → F) → F)
    (hg : ∀ o i u u', (∀ s : Fin d × Fin β, s.1 ≠ j → u s = u' s) → g o i u = g o i u') :
    Fintype.card F * #{u | ∀ o, ∑ i, u (j, i) * g o i u = 0} ≤
      Fintype.card F * #{u | ∀ o i, g o i u = 0} + Fintype.card (Fin d × Fin β → F) := by
  classical
  rw [card_split j, card_split j, card_fun_split j, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  set N : O → Fin β → F := fun o i => g o i ((blockSplit j).symm (0, w))
  have hN : ∀ x o i, g o i ((blockSplit j).symm (x, w)) = N o i := fun x o i =>
    hg o i _ _ fun s hs => blockSplit_symm_off j x 0 w s hs
  simp only [hN, blockSplit_symm_block, card_const]
  by_cases h0 : ∀ o i, N o i = 0
  · rw [if_pos h0]
    have : #{x : Fin β → F | ∀ o, ∑ i, x i * N o i = 0} ≤ Fintype.card (Fin β → F) :=
      card_le_univ _
    exact le_add_right (Nat.mul_le_mul_left (Fintype.card F) this)
  rw [if_neg h0]
  push_neg at h0
  obtain ⟨o, i, hoi⟩ := h0
  have := LinearZeros.card_ker_one N hoi
  linarith

end Count

/-! ### The zero count of an irreducible form -/

section Zeros

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma eval_slice_congr (a : (Fin d → Fin β) → F) {T : Finset (Fin d)} {j : Fin d} (hj : j ∈ T)
    (I : Fin d → Fin β) (u u' : Fin d × Fin β → F)
    (h : ∀ s : Fin d × Fin β, s.1 ≠ j → u s = u' s) :
    eval u (slice a T I) = eval u' (slice a T I) := by
  unfold slice
  simp only [map_sum, eval_monomial]
  refine sum_congr rfl fun J _ => ?_
  congr 1
  refine Finsupp.prod_congr fun s hs => ?_
  rw [Finsupp.mem_support_iff, monoT_apply] at hs
  have : s.1 ∈ Tᶜ := by by_contra h'; exact hs (if_neg (fun h'' => h' h''.1))
  rw [h s (fun e => (mem_compl.1 this) (e ▸ hj))]

lemma sum_monoT (T : Finset (Fin d)) (I : Fin d → Fin β) :
    (monoT T I).sum (fun _ e => e) = #T := by
  induction T using Finset.induction_on with
  | empty => simp [monoT]
  | insert j T hj ih =>
    rw [monoT_insert _ _ hj, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, ih, card_insert_of_notMem hj, add_comm]

lemma totalDegree_slice_le (a : (Fin d → Fin β) → F) (T : Finset (Fin d)) (I : Fin d → Fin β) :
    (slice a T I).totalDegree ≤ #Tᶜ := by
  unfold slice
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun J _ => ?_)
  exact (totalDegree_monomial_le _ _).trans (sum_monoT _ _).le

/-- `Z(S)`: the number of points where all slices of level `S` vanish. -/
noncomputable def zc (a : (Fin d → Fin β) → F) (S : Finset (Fin d)) : ℕ :=
  #{u : Fin d × Fin β → F | ∀ I, eval u (slice a S I) = 0}

lemma zc_univ {a : (Fin d → Fin β) → F} (ha : a ≠ 0) : zc a univ = 0 := by
  unfold zc
  rw [card_eq_zero, filter_eq_empty_iff]
  intro u _ h
  apply ha; funext I
  have := h I
  rwa [slice_univ, eval_C] at this

/-- **The recursion**: for `S ≠ ∅`, `q²·Z(S) ≤ (#S^c)²·q^N`. -/
theorem zc_le {a : (Fin d → Fin β) → F} (hirr : Irreducible (form a)) :
    ∀ (n : ℕ) (S : Finset (Fin d)), S.Nonempty → #Sᶜ = n →
      Fintype.card F ^ 2 * zc a S ≤ n ^ 2 * Fintype.card (Fin d × Fin β → F) := by
  classical
  have ha := form_ne_zero_of_irreducible hirr
  intro n
  induction n with
  | zero =>
    intro S _ hS
    rw [card_eq_zero, compl_eq_empty_iff] at hS
    subst hS
    simp [zc_univ ha]
  | succ n ih =>
    intro S hSne hS
    obtain ⟨j, hj⟩ : (Sᶜ).Nonempty := card_pos.1 (by omega)
    have hjS : j ∉ S := mem_compl.1 hj
    set S' := insert j S
    have hS' : #S'ᶜ = n := by
      have : S'ᶜ = Sᶜ.erase j := by ext t; simp [S', and_comm]
      rw [this, card_erase_of_mem hj, hS]; rfl
    obtain ⟨I₁, I₂, i₁, i₂, hM⟩ := exists_minor_ne_zero hirr hSne hjS
    set g : (Fin d → Fin β) → Fin β → (Fin d × Fin β → F) → F :=
      fun I i u => eval u (slice a S' (Function.update I j i))
    have hg : ∀ I i u u', (∀ s : Fin d × Fin β, s.1 ≠ j → u s = u' s) → g I i u = g I i u' :=
      fun I i u u' h => eval_slice_congr a (mem_insert_self j S) _ u u' h
    have step := fiber_step j g hg I₁ I₂ i₁ i₂
    have hL : zc a S = #{u | ∀ I, ∑ i, u (j, i) * g I i u = 0} := by
      unfold zc
      congr 1; ext u
      simp only [mem_filter, mem_univ, true_and, slice_peel a hjS, map_sum, map_mul, eval_X, g,
        S']
    have hZ : #{u | ∀ I i, g I i u = 0} ≤ zc a S' := by
      unfold zc
      refine card_le_card fun u hu => ?_
      simp only [mem_filter, mem_univ, true_and, g] at hu ⊢
      intro I
      simpa using hu I (I j)
    set M := slice a S' (Function.update I₁ j i₁) * slice a S' (Function.update I₂ j i₂) -
      slice a S' (Function.update I₁ j i₂) * slice a S' (Function.update I₂ j i₁)
    have hMc : #{u | g I₁ i₁ u * g I₂ i₂ u - g I₁ i₂ u * g I₂ i₁ u = 0} =
        #{u : Fin d × Fin β → F | eval u M = 0} := by
      congr 1; ext u; simp [g, M]
    have hMdeg : M.totalDegree ≤ 2 * n := by
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
      refine (totalDegree_mul _ _).trans ?_ <;>
      have := totalDegree_slice_le a S' <;> rw [hS'] at this <;>
      linarith [this (Function.update I₁ j i₁), this (Function.update I₂ j i₂),
        this (Function.update I₁ j i₂), this (Function.update I₂ j i₁)]
    have hSZ := LinearZeros.card_eval_eq_zero_le hM
    have hSZ' : Fintype.card F * #{u : Fin d × Fin β → F | eval u M = 0} ≤
        2 * n * Fintype.card (Fin d × Fin β → F) :=
      hSZ.trans (Nat.mul_le_mul_right _ hMdeg)
    have ih' := ih S' (insert_nonempty _ _) hS'
    rw [hL]
    rw [hMc] at step
    have h1 : Fintype.card F ^ 2 * #{u | ∀ I i, g I i u = 0} ≤
        n ^ 2 * Fintype.card (Fin d × Fin β → F) :=
      (Nat.mul_le_mul_left _ hZ).trans ih'
    calc _ ≤ _ := step
      _ ≤ n ^ 2 * Fintype.card (Fin d × Fin β → F) + 2 * n * Fintype.card (Fin d × Fin β → F) +
          Fintype.card (Fin d × Fin β → F) := Nat.add_le_add (Nat.add_le_add h1 hSZ') le_rfl
      _ = (n + 1) ^ 2 * Fintype.card (Fin d × Fin β → F) := by ring

/-- **Zeros of an irreducible block-multilinear form.** If `P_a` is irreducible over the
finite field `F` (`q = |F|`, `N = dβ`), then `#V_a(F) ≤ q^{N−1} + (d−1)²·q^{N−2}`, stated as
`q²·#V_a ≤ q·q^N + (d−1)²·q^N`. -/
theorem card_zeros_le (hd : 1 ≤ d) {a : (Fin d → Fin β) → F} (hirr : Irreducible (form a)) :
    Fintype.card F ^ 2 * #{u : Fin d × Fin β → F | eval u (form a) = 0} ≤
      Fintype.card F * Fintype.card (Fin d × Fin β → F) +
        (d - 1) ^ 2 * Fintype.card (Fin d × Fin β → F) := by
  classical
  have ha := form_ne_zero_of_irreducible hirr
  obtain ⟨I₀, -⟩ : ∃ I₀ : Fin d → Fin β, a I₀ ≠ 0 := by
    by_contra h; push_neg at h; exact ha (funext h)
  set j₀ : Fin d := ⟨0, hd⟩
  set g : (Fin d → Fin β) → Fin β → (Fin d × Fin β → F) → F :=
    fun I i u => eval u (slice a {j₀} (Function.update I j₀ i))
  have hg : ∀ I i u u', (∀ s : Fin d × Fin β, s.1 ≠ j₀ → u s = u' s) → g I i u = g I i u' :=
    fun I i u u' h => eval_slice_congr a (mem_singleton_self j₀) _ u u' h
  have step := fiber_step_one j₀ g hg
  have hL : #{u : Fin d × Fin β → F | eval u (form a) = 0} =
      #{u | ∀ I, ∑ i, u (j₀, i) * g I i u = 0} := by
    congr 1; ext u
    simp only [mem_filter, mem_univ, true_and, g]
    have hval : ∀ I, eval u (form a) =
        ∑ i, u (j₀, i) * eval u (slice a {j₀} (Function.update I j₀ i)) := by
      intro I
      rw [← slice_empty a I, slice_peel a (notMem_empty j₀)]
      simp [map_sum, map_mul, eval_X]
    constructor
    · intro h I; rw [← hval I]; exact h
    · intro h; rw [hval I₀]; exact h I₀
  have hZ : #{u | ∀ I i, g I i u = 0} ≤ zc a {j₀} := by
    unfold zc
    refine card_le_card fun u hu => ?_
    simp only [mem_filter, mem_univ, true_and, g] at hu ⊢
    intro I
    simpa using hu I (I j₀)
  have hc : #({j₀} : Finset (Fin d))ᶜ = d - 1 := by
    rw [card_compl, card_singleton, Fintype.card_fin]
  have ih := zc_le hirr (d - 1) {j₀} (singleton_nonempty _) hc
  rw [hL]
  have h2 : Fintype.card F ^ 2 * #{u | ∀ I i, g I i u = 0} ≤
      (d - 1) ^ 2 * Fintype.card (Fin d × Fin β → F) :=
    (Nat.mul_le_mul_left _ hZ).trans ih
  calc _ = Fintype.card F * (Fintype.card F * #{u | ∀ I, ∑ i, u (j₀, i) * g I i u = 0}) := by
        ring
    _ ≤ Fintype.card F * (Fintype.card F * #{u | ∀ I i, g I i u = 0} +
          Fintype.card (Fin d × Fin β → F)) := Nat.mul_le_mul_left _ step
    _ = Fintype.card F ^ 2 * #{u | ∀ I i, g I i u = 0} +
          Fintype.card F * Fintype.card (Fin d × Fin β → F) := by ring
    _ ≤ (d - 1) ^ 2 * Fintype.card (Fin d × Fin β → F) +
          Fintype.card F * Fintype.card (Fin d × Fin β → F) := Nat.add_le_add_right h2 _
    _ = _ := by ring

end Zeros

end FheSchemes.MultilinearForm
