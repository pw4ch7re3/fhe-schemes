/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.TvIid

/-!
# Adding a uniform element of a subgroup

For a finite abelian group `G` with subgroup `K`, adding an independent uniform element of `K`
to a sample `x ← X` gives a distribution whose distance to uniform on `G` is at most the distance
of `x mod K` to uniform on `G/K` (`tv_add_uniform_subgroup`). This is the step "the first
coefficient of the `x_i`'s is uniform modulo `q_0` and independent of the other coefficients,
therefore it is distributed as the first coefficient of a random vector modulo `Π'`" of
[CLT13, App. B.5].
-/

namespace FheSchemes

open PMF

variable {G : Type*} [AddCommGroup G] (K : AddSubgroup G)

/-- `G ≃ (G/K) × K`, `g ↦ (g mod K, g − out(g mod K))`. -/
noncomputable def quotProdEquiv : (G ⧸ K) × K ≃ G where
  toFun ck := (Quotient.out ck.1 : G) + ck.2
  invFun g := (QuotientAddGroup.mk g, ⟨g - Quotient.out (QuotientAddGroup.mk g : G ⧸ K), by
    have : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk g : G ⧸ K)) : G ⧸ K) =
        QuotientAddGroup.mk g := QuotientAddGroup.out_eq' _
    rw [QuotientAddGroup.eq] at this
    simpa [sub_eq_neg_add, add_comm] using this⟩)
  left_inv ck := by
    obtain ⟨c, k⟩ := ck
    have hc : (QuotientAddGroup.mk ((Quotient.out c : G) + k) : G ⧸ K) = c := by
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).2 k.2, add_zero]
      exact QuotientAddGroup.out_eq' c
    ext
    · exact hc
    · simp [hc]
  right_inv g := by simp

lemma mk_out_add (c : G ⧸ K) (k : K) :
    (QuotientAddGroup.mk ((Quotient.out c : G) + k) : G ⧸ K) = c := by
  rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).2 k.2, add_zero]
  exact QuotientAddGroup.out_eq' c

variable [Fintype G] [Fintype K] [Fintype (G ⧸ K)]

/-- `x + k` for `k ← U(K)` depends only on `x mod K`. -/
lemma map_add_uniform (x : G) :
    (uniform K).map (fun k : K => x + (k : G)) =
      (uniform K).map (fun k : K => (Quotient.out (QuotientAddGroup.mk x : G ⧸ K) : G) + (k : G)) := by
  set y := (Quotient.out (QuotientAddGroup.mk x : G ⧸ K) : G)
  have hk : y - x ∈ K := by
    have : (QuotientAddGroup.mk x : G ⧸ K) = QuotientAddGroup.mk y :=
      (QuotientAddGroup.out_eq' _).symm
    rw [QuotientAddGroup.eq, neg_add_eq_sub] at this
    exact this
  conv_lhs => rw [← uniform_map_equiv (Equiv.addLeft (⟨y - x, hk⟩ : K)), map_comp]
  congr 1
  funext k
  simp only [Function.comp, Equiv.coe_addLeft, AddSubgroup.coe_add]
  abel

/-- **Adding a uniform element of `K`**: `Δ(x + U(K), U(G)) ⩽ Δ(x mod K, U(G/K))`. -/
theorem tv_add_uniform_subgroup (X : PMF G) :
    tv (X.bind fun x => (uniform K).map fun k : K => x + (k : G)) (uniform G) ≤
      tv (X.map (QuotientAddGroup.mk : G → G ⧸ K)) (uniform (G ⧸ K)) := by
  have hL : (X.bind fun x => (uniform K).map fun k : K => x + (k : G)) =
      (X.map (QuotientAddGroup.mk : G → G ⧸ K)).bind fun c : G ⧸ K => (uniform K).map fun k : K => (Quotient.out c : G) + (k : G) := by
    rw [bind_map]
    congr 1; funext x
    exact map_add_uniform K x
  have hR : uniform G =
      (uniform (G ⧸ K)).bind fun c : G ⧸ K => (uniform K).map fun k : K => (Quotient.out c : G) + (k : G) := by
    rw [← uniform_map_equiv (quotProdEquiv K), uniform_prod, map_bind]
    congr 1; funext c
    rw [map_comp]; rfl
  rw [hL, hR]
  exact tv_bind_left _ _ _

end FheSchemes
