/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.LangWeil.Basic

/-!
# Averaging the point count over planes ([CM06, §5.1, proof of Theorem 5.2])

The proof of [CM06, Theorem 5.2] estimates `N = #(V(f) ∩ 𝔽_qⁿ)` through the counts
`N(f_L)` of the restrictions of `f` to the `𝔽_q`-planes `L`, using that every point of
`𝔽_qⁿ` lies on the same number `E` of planes, so that
`N − q^{n−1} = E⁻¹ · Σ_L (N(f_L) − q)`.

We work with parametrizations `(s, t) ↦ ν + s·u + t·v` of planes instead of the planes
themselves ([CM06, §4] also counts planes through their parametrizations (“equation:paramet”, §4)). For a set
`I` of direction pairs `(u, v)`, translation invariance in `ν` gives the exact identity
`Σ_{ν ∈ 𝔽_qⁿ} Σ_{(u,v) ∈ I} N(f_{ν,u,v}) = q²·#I·N` (`sum_planeCount`) for *any* `I`, and so

  `q²·#I·(N − q^{n−1}) = Σ_{ν, (u,v) ∈ I} (N(f_{ν,u,v}) − q)` (`avg_identity`).

Taking for `I` the directions of the parametrizations (“equation:paramet”, §4), `u = (1, ω)`, `v = (0, η)`
with `η ≠ 0`, gives the paper's average over `M^{(2)}` directly, without the correction
term `D = #M_T^{(2)} − #M^{(2)}` of §5.1; this only removes a nonnegative term from the
paper's bound in the proof of Theorem 5.2.
-/

namespace FheSchemes.LangWeil

open MvPolynomial Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- The point `ν + s·u + t·v` of the plane parametrized by `(ν, u, v)` [CM06, (“equation:paramet”, §4)]. -/
def planePt (ν u v : Fin n → F) (s t : F) : Fin n → F := fun i ↦ ν i + s * u i + t * v i

/-- `N(f_L)`: the number of `(s, t) ∈ 𝔽_q²` with `f(ν + s·u + t·v) = 0` [CM06, §5.1]. -/
def planeCount (f : MvPolynomial (Fin n) F) (ν u v : Fin n → F) : ℕ :=
  #{st : F × F | eval (planePt ν u v st.1 st.2) f = 0}

omit [Fintype F] [DecidableEq F] in
lemma planePt_eq_add (ν u v : Fin n → F) (s t : F) :
    planePt ν u v s t = ν + (fun i ↦ s * u i + t * v i) := by
  ext i; simp [planePt, add_assoc]

/-- Translation invariance: for fixed `(u, v, s, t)` the map `ν ↦ ν + s·u + t·v` is a
bijection of `𝔽_qⁿ`, so exactly `N` translates `ν` put the point on `V(f)`. -/
lemma card_nu (f : MvPolynomial (Fin n) F) (u v : Fin n → F) (s t : F) :
    #{ν : Fin n → F | eval (planePt ν u v s t) f = 0} = zeroCount f := by
  set w : Fin n → F := fun i ↦ s * u i + t * v i
  unfold zeroCount zeroSet
  refine card_bij (fun ν _ ↦ ν + w) ?_ ?_ ?_
  · intro ν hν; simpa [planePt_eq_add, w] using hν
  · intro a _ b _ h; simpa using h
  · intro x hx
    refine ⟨x - w, ?_, by simp⟩
    simpa [planePt_eq_add, w] using hx

/-- **Double counting** [CM06, §5.1]: `Σ_ν Σ_{(u,v)∈I} N(f_{ν,u,v}) = q²·#I·N`. -/
theorem sum_planeCount (f : MvPolynomial (Fin n) F) (I : Finset ((Fin n → F) × (Fin n → F))) :
    ∑ ν : Fin n → F, ∑ uv ∈ I, planeCount f ν uv.1 uv.2 =
      Fintype.card F ^ 2 * #I * zeroCount f := by
  have h1 : ∀ ν : Fin n → F, ∀ uv : (Fin n → F) × (Fin n → F),
      planeCount f ν uv.1 uv.2 = ∑ st : F × F,
        if eval (planePt ν uv.1 uv.2 st.1 st.2) f = 0 then 1 else 0 := by
    intro ν uv; rw [planeCount, card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (univ : Finset (Fin n → F)))]
  have h2 : ∀ uv : (Fin n → F) × (Fin n → F), ∀ st : F × F,
      (∑ ν : Fin n → F, if eval (planePt ν uv.1 uv.2 st.1 st.2) f = 0 then 1 else 0) =
        zeroCount f := by
    intro uv st; rw [← card_filter]; exact card_nu f uv.1 uv.2 st.1 st.2
  simp_rw [h2, sum_const, card_univ, Fintype.card_prod, smul_eq_mul]
  ring

/-- **The averaging identity** [CM06, §5.1, first display of the proof of Theorem 5.2]:
`q²·#I·(N − q^{n−1}) = Σ_{ν, (u,v) ∈ I} (N(f_{ν,u,v}) − q)` (over `ℤ`, `n ≥ 1`). -/
theorem avg_identity (f : MvPolynomial (Fin n) F) (I : Finset ((Fin n → F) × (Fin n → F)))
    (hn : 1 ≤ n) :
    ((Fintype.card F : ℤ) ^ 2 * #I) * ((zeroCount f : ℤ) - (Fintype.card F : ℤ) ^ (n - 1)) =
      ∑ ν : Fin n → F, ∑ uv ∈ I,
        ((planeCount f ν uv.1 uv.2 : ℤ) - Fintype.card F) := by
  simp only [Finset.sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]
  have := sum_planeCount f I
  have h' : (∑ ν : Fin n → F, ∑ uv ∈ I, (planeCount f ν uv.1 uv.2 : ℤ)) =
      (Fintype.card F : ℤ) ^ 2 * #I * zeroCount f := by exact_mod_cast this
  rw [h']
  have hq : (Fintype.card F : ℤ) ^ n = (Fintype.card F : ℤ) ^ (n - 1) * Fintype.card F := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  push_cast
  rw [hq]; ring

/-- **[CM06, §5.1, proof of Theorem 5.2, first display]** as an inequality: `q²·#I·|N − q^{n−1}| ≤ Σ_{ν,(u,v)∈I} |N(f_{ν,u,v}) − q|`. -/
theorem avg_abs_le (f : MvPolynomial (Fin n) F) (I : Finset ((Fin n → F) × (Fin n → F)))
    (hn : 1 ≤ n) :
    ((Fintype.card F : ℤ) ^ 2 * #I) * |(zeroCount f : ℤ) - (Fintype.card F : ℤ) ^ (n - 1)| ≤
      ∑ ν : Fin n → F, ∑ uv ∈ I,
        |(planeCount f ν uv.1 uv.2 : ℤ) - Fintype.card F| := by
  have hpos : (0 : ℤ) ≤ (Fintype.card F : ℤ) ^ 2 * #I := by positivity
  rw [← abs_of_nonneg hpos, ← abs_mul, avg_identity f I hn]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun ν _ ↦ Finset.abs_sum_le_sum_abs _ _)

end FheSchemes.LangWeil
