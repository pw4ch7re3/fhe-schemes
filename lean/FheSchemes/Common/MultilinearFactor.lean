/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Factorizations of block-multilinear forms ([CNT12, §4.1])

[CNT12, §4.1, proof of Theorem 2]: for `a : [β]^d → K`, the form
`P_a = Σ_{i_1,…,i_d} a_{i_1,…,i_d}·x^{(1)}_{i_1} ⋯ x^{(d)}_{i_d}` (`form`) is multilinear in the
blocks `x^{(1)}, …, x^{(d)}`. "Since `P` is multilinear in `x^{(1)}, …, x^{(d)}` and not
absolutely irreducible, it factors over `F̄_q` as a product of two polynomials `Q, R` which
are multilinear in two complementary subsets of these variables", and then
`a_{i_1,…,i_d} = u_{i_1,…,i_ℓ}·v_{i_{ℓ+1},…,i_d}`.

`split_of_not_irreducible` proves this over any field `K`: if `P_a = Q·R` with `Q`, `R` not
units, there is a nonempty proper set `T` of blocks with `a_I·a_{I'} = a_{(I_T, I'_{T^c})}·
a_{(I'_T, I_{T^c})}` for all `I, I'` (`Split`). This is the form of the statement used to
count the bad `a` (it determines `a` from two slices through any nonzero entry).

The proof: `ψ_j` (`psi`) sends `x_s ↦ x_s·t^{[s ∈ block j]}` into `K[x][t]`; `P_a` is
homogeneous of degree `1` in each block, so `ψ_j(Q)·ψ_j(R) = P_a·t`. Comparing degree and
trailing degree in `t` (a domain) shows `ψ_j(Q) = Q·t^{e_j}`, `ψ_j(R) = R·t^{1−e_j}`, i.e. `Q`
is homogeneous of degree `e_j ∈ {0, 1}` in block `j` and `R` of degree `1 − e_j`; `T` is the
set of `j` with `e_j = 1`, and the coefficient of `∏_k x_{k, I_k}` in `Q·R` is
`coeff(Q, I_T)·coeff(R, I_{T^c})`.
-/

namespace FheSchemes.MultilinearForm

open MvPolynomial Finset

variable {K : Type*} [Field K] {d β : ℕ}

/-- The monomial `∏_k x_{k, I_k}` restricted to the blocks in `T`. -/
noncomputable def monoT (T : Finset (Fin d)) (I : Fin d → Fin β) : (Fin d × Fin β) →₀ ℕ :=
  ∑ k ∈ T, Finsupp.single (k, I k) 1

/-- The monomial `∏_k x_{k, I_k}`. -/
noncomputable def mono (I : Fin d → Fin β) : (Fin d × Fin β) →₀ ℕ := monoT univ I

/-- **Definition** (the form `P_a`, [CNT12, §4.1, (3)]). -/
noncomputable def form (a : (Fin d → Fin β) → K) : MvPolynomial (Fin d × Fin β) K :=
  ∑ I, monomial (mono I) (a I)

/-- The indicator weight of block `j`. -/
def wt (j : Fin d) : Fin d × Fin β → ℕ := fun s => if s.1 = j then 1 else 0

/-- `(I_T, I'_{T^c})`. -/
def mix (T : Finset (Fin d)) (I I' : Fin d → Fin β) : Fin d → Fin β :=
  fun k => if k ∈ T then I k else I' k

/-- **Definition** (`a` splits along the blocks `T`). -/
def Split (T : Finset (Fin d)) (a : (Fin d → Fin β) → K) : Prop :=
  ∀ I I', a I * a I' = a (mix T I I') * a (mix T I' I)

lemma monoT_apply (T : Finset (Fin d)) (I : Fin d → Fin β) (s : Fin d × Fin β) :
    monoT T I s = if s.1 ∈ T ∧ s.2 = I s.1 then 1 else 0 := by
  classical
  unfold monoT
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  by_cases h : s.1 ∈ T
  · rw [sum_eq_single s.1]
    · by_cases h2 : s.2 = I s.1
      · simp [h, h2, Prod.ext_iff]
      · rw [if_neg, if_neg]
        · rintro ⟨-, h'⟩; exact h2 h'
        · intro h'; exact h2 (by rw [← h'])
    · intro k _ hk
      rw [if_neg]; intro h'; exact hk (congrArg Prod.fst h')
    · intro h'; exact absurd h h'
  · rw [sum_eq_zero, if_neg]
    · rintro ⟨h', -⟩; exact h h'
    · intro k hk
      rw [if_neg]; intro h'; exact h (by rw [← h']; exact hk)

lemma mono_apply (I : Fin d → Fin β) (s : Fin d × Fin β) :
    mono I s = if s.2 = I s.1 then 1 else 0 := by
  simp [mono, monoT_apply]

lemma mono_injective : Function.Injective (mono (d := d) (β := β)) := by
  intro I I' h
  funext k
  have := congrArg (fun m => m (k, I k)) h
  simp only [mono_apply] at this
  by_contra hne
  simp [hne] at this

lemma coeff_form (a : (Fin d → Fin β) → K) (I : Fin d → Fin β) :
    ((form a)).coeff (mono I) = a I := by
  classical
  unfold form
  rw [coeff_sum, sum_eq_single I]
  · rw [coeff_monomial, if_pos rfl]
  · intro I' _ hI'
    rw [coeff_monomial, if_neg]
    intro h; exact hI' (mono_injective h)
  · intro h; exact absurd (mem_univ I) h

lemma weight_single' (w : Fin d × Fin β → ℕ) (s : Fin d × Fin β) (e : ℕ) :
    Finsupp.weight w (Finsupp.single s e) = e * w s := by
  rw [Finsupp.weight_apply, Finsupp.sum_single_index] <;> simp

lemma weight_monoT (j : Fin d) (T : Finset (Fin d)) (I : Fin d → Fin β) :
    Finsupp.weight (wt j) (monoT T I) = if j ∈ T then 1 else 0 := by
  classical
  unfold monoT
  rw [map_sum]
  simp only [weight_single', wt, one_mul]
  rw [sum_ite_eq']

/-- `ψ_j : x_s ↦ x_s·t^{[s ∈ block j]}`. -/
noncomputable def psi (j : Fin d) :
    MvPolynomial (Fin d × Fin β) K →ₐ[K] Polynomial (MvPolynomial (Fin d × Fin β) K) :=
  aeval fun s => Polynomial.C (X s) * Polynomial.X ^ (wt j s)

lemma psi_monomial (j : Fin d) (m : (Fin d × Fin β) →₀ ℕ) : ∀ c : K,
    psi j (monomial m c) =
      Polynomial.C (monomial m c) * Polynomial.X ^ (Finsupp.weight (wt j) m) := by
  induction m using Finsupp.induction_linear with
  | zero =>
    intro c
    rw [← C_apply, psi, aeval_C, map_zero, pow_zero, mul_one, Polynomial.algebraMap_apply,
      algebraMap_eq]
  | add f g hf hg =>
    intro c
    rw [show monomial (f + g) c = monomial f (1 : K) * monomial g c by
      rw [monomial_mul, one_mul], map_mul, hf, hg, map_add, pow_add, map_mul]
    ring
  | single s e =>
    intro c
    rw [show monomial (Finsupp.single s e) c = C c * X s ^ e by
      rw [X_pow_eq_monomial, C_mul_monomial, mul_one], map_mul, map_pow, psi, aeval_C,
      aeval_X, weight_single', Polynomial.algebraMap_apply, algebraMap_eq,
      mul_pow, ← pow_mul, map_mul, map_pow]
    ring

lemma psi_eq_sum (j : Fin d) (f : MvPolynomial (Fin d × Fin β) K) :
    psi j f = ∑ m ∈ f.support,
      Polynomial.C (monomial m ((f).coeff m)) * Polynomial.X ^ (Finsupp.weight (wt j) m) := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  exact sum_congr rfl fun m _ => psi_monomial j m _

lemma coeff_psi (j : Fin d) (f : MvPolynomial (Fin d × Fin β) K) (k : ℕ) :
    (psi j f).coeff k = weightedHomogeneousComponent (wt j) k f := by
  classical
  rw [psi_eq_sum, Polynomial.finsetSum_coeff, weightedHomogeneousComponent_apply, sum_filter]
  refine sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : Finsupp.weight (wt j) m = k
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

lemma eval_one_psi (j : Fin d) (f : MvPolynomial (Fin d × Fin β) K) :
    Polynomial.eval 1 (psi j f) = f := by
  rw [psi_eq_sum, Polynomial.eval_finsetSum]
  conv_rhs => rw [f.as_sum]
  refine sum_congr rfl fun m _ => ?_
  simp

lemma psi_form (j : Fin d) (a : (Fin d → Fin β) → K) :
    psi j (form a) = Polynomial.C (form a) * Polynomial.X := by
  unfold form
  rw [map_sum, map_sum, sum_mul]
  refine sum_congr rfl fun I _ => ?_
  rw [psi_monomial, mono, weight_monoT, if_pos (mem_univ j), pow_one]

/-- A polynomial whose trailing degree is its degree is a monomial. -/
lemma eq_C_mul_X_pow_of_trailing {A : Type*} [CommRing A] (p : Polynomial A)
    (h : p.natTrailingDegree = p.natDegree) :
    p = Polynomial.C (p.leadingCoeff) * Polynomial.X ^ p.natDegree := by
  ext n
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hn
  · rw [hn]; rfl
  · rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (h ▸ hlt)
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt

lemma psi_ne_zero (j : Fin d) {f : MvPolynomial (Fin d × Fin β) K} (hf : f ≠ 0) :
    psi j f ≠ 0 := by
  intro h; apply hf; rw [← eval_one_psi j f, h, Polynomial.eval_zero]

/-- **Per block**: a factor of `P_a` is homogeneous of degree `0` or `1` in block `j`. -/
lemma block_degrees (j : Fin d) (a : (Fin d → Fin β) → K) {Q R : MvPolynomial (Fin d × Fin β) K}
    (hP : form a ≠ 0) (hQR : form a = Q * R) :
    ∃ e ≤ 1, psi j Q = Polynomial.C Q * Polynomial.X ^ e ∧
      psi j R = Polynomial.C R * Polynomial.X ^ (1 - e) := by
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQR; exact hP hQR
  have hR : R ≠ 0 := by rintro rfl; simp at hQR; exact hP hQR
  set p := psi j Q
  set r := psi j R
  have hp := psi_ne_zero j hQ
  have hr := psi_ne_zero j hR
  have hpr : p * r = Polynomial.C (form a) * Polynomial.X := by
    rw [← map_mul, ← hQR, psi_form]
  have hdeg : p.natDegree + r.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul hp hr, hpr, Polynomial.C_mul_X_eq_monomial,
      Polynomial.natDegree_monomial_eq _ hP]
  have htr : p.natTrailingDegree + r.natTrailingDegree = 1 := by
    rw [← Polynomial.natTrailingDegree_mul hp hr, hpr, Polynomial.C_mul_X_eq_monomial,
      Polynomial.natTrailingDegree_monomial hP]
  have h1 := Polynomial.natTrailingDegree_le_natDegree (p := p)
  have h2 := Polynomial.natTrailingDegree_le_natDegree (p := r)
  have ep := eq_C_mul_X_pow_of_trailing p (by omega)
  have er := eq_C_mul_X_pow_of_trailing r (by omega)
  have lp : p.leadingCoeff = Q := by
    have := eval_one_psi j Q
    rw [show psi j Q = p from rfl, ep] at this; simpa using this
  have lr : r.leadingCoeff = R := by
    have := eval_one_psi j R
    rw [show psi j R = r from rfl, er] at this; simpa using this
  refine ⟨p.natDegree, by omega, ?_, ?_⟩
  · calc psi j Q = p := rfl
      _ = _ := ep
      _ = _ := by rw [lp]
  · calc psi j R = r := rfl
      _ = _ := er
      _ = _ := by rw [lr, show r.natDegree = 1 - p.natDegree by omega]

/-- `ψ_j(f) = f·t^e` means every monomial of `f` has degree `e` in block `j`. -/
lemma weight_of_psi (j : Fin d) {f : MvPolynomial (Fin d × Fin β) K} {e : ℕ}
    (h : psi j f = Polynomial.C f * Polynomial.X ^ e) :
    ∀ m ∈ f.support, Finsupp.weight (wt j) m = e := by
  classical
  intro m hm
  by_contra hne
  have hc := coeff_psi j f (Finsupp.weight (wt j) m)
  rw [h, Polynomial.coeff_C_mul_X_pow, if_neg hne] at hc
  have := congrArg (fun p => p.coeff m) hc
  rw [coeff_weightedHomogeneousComponent, if_pos rfl, MvPolynomial.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply] at this
  exact (mem_support_iff.mp hm) this.symm

lemma apply_le_weight (j : Fin d) (m : (Fin d × Fin β) →₀ ℕ) (i : Fin β) :
    m (j, i) ≤ Finsupp.weight (wt j) m := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum]
  by_cases h : (j, i) ∈ m.support
  · refine le_trans ?_ (single_le_sum (f := fun s => m s • wt j s) (fun _ _ => Nat.zero_le _) h)
    simp [wt]
  · rw [Finsupp.notMem_support_iff.mp h]; exact Nat.zero_le _

/-- A polynomial whose monomials have degree `0` in every block is a nonzero constant, hence a
unit. -/
lemma isUnit_of_weights_zero {f : MvPolynomial (Fin d × Fin β) K} (hf : f ≠ 0)
    (h : ∀ m ∈ f.support, ∀ j, Finsupp.weight (wt j) m = 0) : IsUnit f := by
  have hm : ∀ m ∈ f.support, m = 0 := fun m hm => by
    ext ⟨k, i⟩
    have := apply_le_weight k m i
    rw [h m hm k] at this
    simpa using this
  have hfC : f = C ((f).coeff 0) := by
    ext m
    rw [coeff_C]
    split_ifs with h0
    · rw [h0]
    · by_contra hne
      exact h0 (hm m (mem_support_iff.mpr hne)).symm
  have hc : (f).coeff 0 ≠ 0 := by
    intro h0; apply hf; rw [hfC, h0, map_zero]
  rw [hfC]; exact (Ne.isUnit hc).map C

lemma form_ne_zero {a : (Fin d → Fin β) → K} (ha : a ≠ 0) : form a ≠ 0 := by
  intro h
  apply ha
  funext I
  rw [← coeff_form a I, h, MvPolynomial.coeff_zero]; rfl

lemma not_isUnit_form (hd : 1 ≤ d) {a : (Fin d → Fin β) → K} (ha : a ≠ 0) :
    ¬ IsUnit (form a) := by
  intro hu
  have := (hu.map (psi (⟨0, hd⟩ : Fin d)))
  rw [psi_form] at this
  have h0 := Polynomial.natDegree_eq_zero_of_isUnit this
  rw [Polynomial.C_mul_X_eq_monomial, Polynomial.natDegree_monomial_eq _ (form_ne_zero ha)] at h0
  exact one_ne_zero h0

lemma monoT_mix_left (T : Finset (Fin d)) (I I' : Fin d → Fin β) :
    monoT T (mix T I I') = monoT T I := by
  unfold monoT
  exact sum_congr rfl fun k hk => by simp [mix, hk]

lemma monoT_mix_right (T : Finset (Fin d)) (I I' : Fin d → Fin β) :
    monoT Tᶜ (mix T I I') = monoT Tᶜ I' := by
  unfold monoT
  exact sum_congr rfl fun k hk => by simp [mix, mem_compl.mp hk]

lemma mono_eq_add (T : Finset (Fin d)) (I : Fin d → Fin β) :
    mono I = monoT T I + monoT Tᶜ I := by
  unfold mono monoT
  rw [sum_add_sum_compl]

/-- **Factorization structure** ([CNT12, §4.1]): if `P_a = Q·R` with `Q`, `R` not units, then
`a` splits along a nonempty proper set of blocks. -/
theorem split_of_factor (a : (Fin d → Fin β) → K) (ha : a ≠ 0)
    {Q R : MvPolynomial (Fin d × Fin β) K} (hQR : form a = Q * R)
    (hQ : ¬ IsUnit Q) (hR : ¬ IsUnit R) :
    ∃ T : Finset (Fin d), T.Nonempty ∧ T ≠ univ ∧ Split T a := by
  classical
  have hP := form_ne_zero ha
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQR; exact hP hQR
  have hR0 : R ≠ 0 := by rintro rfl; simp at hQR; exact hP hQR
  choose e he hpQ hpR using fun j => block_degrees j a hP hQR
  set T : Finset (Fin d) := univ.filter fun j => e j = 1
  have wQ : ∀ m ∈ Q.support, ∀ j, Finsupp.weight (wt j) m = if j ∈ T then 1 else 0 := by
    intro m hm j
    rw [weight_of_psi j (hpQ j) m hm]
    have := he j
    by_cases h : e j = 1 <;> simp [T, h] <;> omega
  have wR : ∀ m ∈ R.support, ∀ j, Finsupp.weight (wt j) m = if j ∈ T then 0 else 1 := by
    intro m hm j
    rw [weight_of_psi j (hpR j) m hm]
    have := he j
    by_cases h : e j = 1 <;> simp [T, h] <;> omega
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [nonempty_iff_ne_empty]
    intro hT
    exact hQ (isUnit_of_weights_zero hQ0 fun m hm j => by rw [wQ m hm j, hT]; simp)
  · intro hT
    exact hR (isUnit_of_weights_zero hR0 fun m hm j => by rw [wR m hm j, hT]; simp)
  -- the coefficients
  have zero_of : ∀ (m : (Fin d × Fin β) →₀ ℕ) (k : Fin d),
      Finsupp.weight (wt k) m = 0 → ∀ i, m (k, i) = 0 := fun m k h i => by
    have := apply_le_weight k m i; omega
  have hcoef : ∀ I, a I = (Q).coeff (monoT T I) * (R).coeff (monoT Tᶜ I) := by
    intro I
    rw [← coeff_form a I, hQR, coeff_mul,
      sum_eq_single (⟨monoT T I, monoT Tᶜ I⟩ : _ × _)]
    · rintro ⟨m1, m2⟩ hx hne
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      by_contra hprod
      have h1 : (Q).coeff m1 ≠ 0 := left_ne_zero_of_mul hprod
      have h2 : (R).coeff m2 ≠ 0 := right_ne_zero_of_mul hprod
      have s1 := mem_support_iff.mpr h1
      have s2 := mem_support_iff.mpr h2
      apply hne
      have hpt : ∀ s, m1 s + m2 s = mono I s := fun s => by rw [← hx]; rfl
      have e1 : m1 = monoT T I := by
        ext ⟨k, i⟩
        rw [monoT_apply]
        by_cases hk : k ∈ T
        · have := zero_of m2 k (by rw [wR m2 s2 k, if_pos hk]) i
          have h := hpt (k, i)
          rw [this, add_zero, mono_apply] at h
          rw [h]; simp [hk]
        · rw [zero_of m1 k (by rw [wQ m1 s1 k, if_neg hk]) i]; simp [hk]
      have e2 : m2 = monoT Tᶜ I := by
        ext ⟨k, i⟩
        rw [monoT_apply]
        by_cases hk : k ∈ T
        · rw [zero_of m2 k (by rw [wR m2 s2 k, if_pos hk]) i]; simp [hk]
        · have := zero_of m1 k (by rw [wQ m1 s1 k, if_neg hk]) i
          have h := hpt (k, i)
          rw [this, zero_add, mono_apply] at h
          rw [h]; simp [hk]
      rw [e1, e2]
    · intro h
      exfalso; apply h
      rw [HasAntidiagonal.mem_antidiagonal]
      exact (mono_eq_add T I).symm
  intro I I'
  rw [hcoef, hcoef, hcoef (mix T I I'), hcoef (mix T I' I), monoT_mix_left, monoT_mix_right,
    monoT_mix_left, monoT_mix_right]
  ring

/-- **[CNT12, §4.1]**: if `P_a` (`d ≥ 1`) is not irreducible, `a` splits along a nonempty
proper set of blocks. -/
theorem split_of_not_irreducible (hd : 1 ≤ d) (a : (Fin d → Fin β) → K) (ha : a ≠ 0)
    (hirr : ¬ Irreducible (form a)) :
    ∃ T : Finset (Fin d), T.Nonempty ∧ T ≠ univ ∧ Split T a := by
  rw [irreducible_iff] at hirr
  push Not at hirr
  obtain ⟨Q, R, hQR, hQ, hR⟩ := hirr (not_isUnit_form hd ha)
  exact split_of_factor a ha hQR hQ hR

/-- `form` commutes with a change of field. -/
lemma map_form {L : Type*} [Field L] (φ : K →+* L) (a : (Fin d → Fin β) → K) :
    (form a).map φ = form (fun I => φ (a I)) := by
  unfold form
  rw [map_sum]
  exact sum_congr rfl fun I _ => map_monomial _ _ _

/-- **Absolute irreducibility** ([CNT12, §4.1]): `P_a` stays irreducible over an algebraic
closure. -/
def AbsIrreducible (q : ℕ) [Fact q.Prime] (a : (Fin d → Fin β) → ZMod q) : Prop :=
  Irreducible ((form a).map (algebraMap (ZMod q) (AlgebraicClosure (ZMod q))))

/-- **[CNT12, §4.1]** over `𝔽_q`: if `P_a` is not absolutely irreducible, `a` splits (over
`𝔽_q`) along a nonempty proper set of blocks. -/
theorem split_of_not_absIrreducible {q : ℕ} [Fact q.Prime] (hd : 1 ≤ d)
    (a : (Fin d → Fin β) → ZMod q) (ha : a ≠ 0) (hirr : ¬ AbsIrreducible q a) :
    ∃ T : Finset (Fin d), T.Nonempty ∧ T ≠ univ ∧ Split T a := by
  set φ := algebraMap (ZMod q) (AlgebraicClosure (ZMod q))
  have ha' : (fun I => φ (a I)) ≠ 0 := by
    intro h; apply ha; funext I
    have : φ (a I) = 0 := congrFun h I
    exact φ.injective (by rw [this, Pi.zero_apply, map_zero])
  unfold AbsIrreducible at hirr
  rw [map_form] at hirr
  obtain ⟨T, h1, h2, hs⟩ := split_of_not_irreducible hd _ ha' hirr
  refine ⟨T, h1, h2, fun I I' => φ.injective ?_⟩
  simp only [map_mul]
  exact hs I I'

end FheSchemes.MultilinearForm
