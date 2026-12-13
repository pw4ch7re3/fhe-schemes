/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Rational points of hypersurfaces over `𝔽_q`: definitions ([CM06, §2])

Root module of the formalization of Cafure–Matera's explicit Lang–Weil bound
[CM06, Theorem 5.2] (`theorem:est_pol_abs_irr` in arXiv math/0405302), the bound cited as
the second part of [CNT12, Lemma 2].

* `zeroSet f`, `zeroCount f`: the `𝔽_q`-rational points `V(f) ∩ 𝔽_qⁿ` of the hypersurface
  defined by `f ∈ 𝔽_q[X₁,…,Xₙ]` and their number `N = #(V(f) ∩ 𝔽_qⁿ)`.
* `AbsIrreducible f`: `f` is irreducible in `𝔽̄_q[X₁,…,Xₙ]` [CM06, §2: an `𝔽_q`-variety is
  absolutely irreducible if it is irreducible as an `𝔽̄_q`-variety; for a hypersurface `V(f)`
  with `f` squarefree this is irreducibility of `f` over `𝔽̄_q`].
* `zeroCount_le` ([CM06, Lemma 2.1] for hypersurfaces, `r = n − 1`): a nonzero `f` of degree
  `δ` has at most `δ·q^{n−1}` rational zeros. The paper deduces this from the Bézout
  inequality [HS82, Prop. 2.3]; for a hypersurface it is the Schwartz–Zippel lemma
  (`MvPolynomial.schwartz_zippel_totalDegree`), which is what we use.
-/

namespace FheSchemes.LangWeil

open MvPolynomial Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- The rational points `V(f) ∩ 𝔽_qⁿ` of the hypersurface `V(f)` [CM06, §1]. -/
def zeroSet (f : MvPolynomial (Fin n) F) : Finset (Fin n → F) :=
  {x | eval x f = 0}

/-- `N = #(V(f) ∩ 𝔽_qⁿ)`, the number of `q`-rational points of `V(f)` [CM06, §1]. -/
def zeroCount (f : MvPolynomial (Fin n) F) : ℕ := #(zeroSet f)

/-- **Absolute irreducibility** [CM06, §2]: `f` stays irreducible over the algebraic closure
`𝔽̄_q`. -/
def AbsIrreducible (f : MvPolynomial (Fin n) F) : Prop :=
  Irreducible (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f)

/-- **[CM06, Lemma 2.1]** for a hypersurface: a nonzero `f ∈ 𝔽_q[X₁,…,Xₙ]` of total degree
`δ` has at most `δ·q^{n−1}` zeros in `𝔽_qⁿ` (`n ≥ 1`). -/
theorem zeroCount_le {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) (hn : 1 ≤ n) :
    zeroCount f ≤ f.totalDegree * Fintype.card F ^ (n - 1) := by
  have hSZ := schwartz_zippel_totalDegree hf (Finset.univ : Finset F)
  have hq : (0 : ℚ≥0) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hset : ({x ∈ Fintype.piFinset fun _ ↦ (univ : Finset F) | eval x f = 0} :
      Finset (Fin n → F)) = zeroSet f := by
    ext x; simp [zeroSet]
  rw [hset, card_univ] at hSZ
  rw [div_le_div_iff₀ (by positivity) hq] at hSZ
  have key : (zeroCount f : ℚ≥0) * Fintype.card F ≤
      (f.totalDegree * Fintype.card F ^ (n - 1) : ℕ) * Fintype.card F := by
    have : (Fintype.card F : ℚ≥0) ^ n = Fintype.card F ^ (n - 1) * Fintype.card F := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    push_cast
    calc (zeroCount f : ℚ≥0) * Fintype.card F ≤ f.totalDegree * Fintype.card F ^ n := hSZ
      _ = _ := by rw [this]; ring
  have := le_of_mul_le_mul_right key hq
  exact_mod_cast this

end FheSchemes.LangWeil
