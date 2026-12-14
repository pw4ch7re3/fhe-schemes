/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LangWeil.Basic

/-!
# The `q`-Frobenius of `𝔽̄_q` acting on polynomials

Tools for the proof of [Sch74, Lemma 5] ([CM06, Lemma 5.1]):

* `frobK : 𝔽̄_q ≃+* 𝔽̄_q`, `a ↦ a^q`, fixes exactly `𝔽_q` (`mem_range_of_frobK`);
* `frobMap` applies it to the coefficients of a polynomial over `𝔽̄_q`; a polynomial fixed by
  `frobMap` is defined over `𝔽_q` (`exists_eq_map_of_frobMap`);
* divisibility descends from `𝔽̄_q` to `𝔽_q` (`dvd_of_map_dvd_map`).
-/

namespace FheSchemes.LangWeil

open MvPolynomial

variable (F : Type*) [Field F] [Fintype F]

local notation "K" => AlgebraicClosure F

lemma exists_frob : ∃ e : K ≃+* K, ∀ a, e a = a ^ Fintype.card F := by
  obtain ⟨p, hchar⟩ := CharP.exists F
  have hp : p.Prime :=
    (CharP.char_is_prime_or_zero F p).resolve_right (CharP.char_ne_zero_of_finite F p)
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  obtain ⟨n, -, hn⟩ := FiniteField.card F p
  exact ⟨iterateFrobeniusEquiv K p n, fun a ↦ by
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def, hn]⟩

/-- The `q`-power Frobenius automorphism of `𝔽̄_q`. -/
noncomputable def frobK : K ≃+* K := (exists_frob F).choose

variable {F}

lemma frobK_apply (a : K) : frobK F a = a ^ Fintype.card F := (exists_frob F).choose_spec a

lemma frobK_algebraMap (c : F) : frobK F (algebraMap F K c) = algebraMap F K c := by
  rw [frobK_apply, ← map_pow, FiniteField.pow_card]

/-- The fixed points of the Frobenius are the elements of `𝔽_q`. -/
lemma mem_range_of_frobK {a : K} (h : frobK F a = a) : a ∈ Set.range (algebraMap F K) := by
  classical
  by_contra ha
  rw [frobK_apply] at h
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  set P : Polynomial K := Polynomial.X ^ q - Polynomial.X
  have hP : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hq
  set S : Finset K := insert a ((Finset.univ : Finset F).image (algebraMap F K))
  have hroot : ∀ z ∈ S, Polynomial.IsRoot P z := by
    intro z hz
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hz
    simp only [Polynomial.IsRoot, P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      sub_eq_zero]
    rcases hz with rfl | ⟨c, rfl⟩
    · exact h
    · rw [← map_pow, FiniteField.pow_card]
  have hsub : S.val ⊆ P.roots := fun z hz ↦ (Polynomial.mem_roots hP).mpr (hroot z hz)
  have hcard := Polynomial.card_le_degree_of_subset_roots hsub
  rw [Polynomial.natDegree_X_pow_sub_X hq] at hcard
  have hS : S.card = q + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _
      (algebraMap F K).injective, Finset.card_univ]
    intro hmem
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hmem
    exact ha hmem
  omega

variable (σ : Type*)

/-- Frobenius on the coefficients. -/
noncomputable def frobMap : MvPolynomial σ K ≃+* MvPolynomial σ K := mapEquiv σ (frobK F)

variable {σ}

lemma frobMap_apply (k : MvPolynomial σ K) : frobMap σ k = map (frobK F : K →+* K) k := rfl

lemma frobMap_map (p : MvPolynomial σ F) :
    frobMap σ (map (algebraMap F K) p) = map (algebraMap F K) p := by
  have : (frobK F : K →+* K).comp (algebraMap F K) = algebraMap F K :=
    RingHom.ext frobK_algebraMap
  rw [frobMap_apply, map_map, this]

/-- A polynomial over `𝔽̄_q` fixed by the Frobenius is defined over `𝔽_q`. -/
lemma exists_eq_map_of_frobMap {k : MvPolynomial σ K} (h : frobMap σ k = k) :
    ∃ k0 : MvPolynomial σ F, map (algebraMap F K) k0 = k := by
  have : k ∈ Set.range (map (algebraMap F K)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hc
    refine mem_range_of_frobK ?_
    have := congrArg (fun p ↦ p.coeff m) h
    simpa [frobMap_apply, coeff_map] using this
  obtain ⟨k0, hk0⟩ := this
  exact ⟨k0, hk0⟩

/-- **Divisibility descends** from `𝔽̄_q` to `𝔽_q`. -/
lemma dvd_of_map_dvd_map {a b : MvPolynomial σ F} (ha : a ≠ 0)
    (h : map (algebraMap F K) a ∣ map (algebraMap F K) b) : a ∣ b := by
  obtain ⟨k, hk⟩ := h
  have ha' : map (algebraMap F K) a ≠ 0 := by
    intro h0
    exact ha (map_injective _ (algebraMap F K).injective (h0.trans (map_zero _).symm))
  have hfix : frobMap σ k = k := by
    have h1 := congrArg (frobMap σ) hk
    rw [frobMap_map, map_mul, frobMap_map] at h1
    exact mul_left_cancel₀ ha' (h1.symm.trans hk)
  obtain ⟨k0, rfl⟩ := exists_eq_map_of_frobMap hfix
  refine ⟨k0, map_injective _ (algebraMap F K).injective ?_⟩
  rw [hk, map_mul]

lemma eval_frobMap (x : σ → F) (k : MvPolynomial σ K) :
    eval (fun i ↦ algebraMap F K (x i)) (frobMap σ k) =
      frobK F (eval (fun i ↦ algebraMap F K (x i)) k) := by
  rw [frobMap_apply, eval_map, eval, MvPolynomial.coe_eval₂Hom,
    show (frobK F) (eval₂ (RingHom.id K) (fun i ↦ algebraMap F K (x i)) k) =
      (frobK F : K →+* K) (eval₂ (RingHom.id K) (fun i ↦ algebraMap F K (x i)) k) from rfl,
    hom_eval₂]
  simp only [RingHom.comp_id, RingHom.coe_coe, frobK_algebraMap]

lemma totalDegree_frobMap (k : MvPolynomial σ K) : (frobMap σ k).totalDegree = k.totalDegree := by
  rw [frobMap_apply, totalDegree, totalDegree,
    support_map_of_injective _ (frobK F : K →+* K).injective]

end FheSchemes.LangWeil
