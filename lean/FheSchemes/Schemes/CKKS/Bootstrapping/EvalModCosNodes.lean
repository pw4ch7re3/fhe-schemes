/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CKKS.Bootstrapping.EvalModCos
import FheSchemes.Common.Approx.ChebyshevNodes

/-!
# Cosine EvalMod with the optimized nodes of [HK20, §4.1, §4.3]

Combines `abs_evalModCos_sub_le` with the node bound `abs_hkW_le`: interpolating
`cos(2π·)` at the scaled nodes `t̃_{l,j} = 2^{−r}(l − 1/4 + ε cos((2j − 1)π/(2d_l)))`,
`l ∈ L` ([HK20, §4.3]), the EvalMod output for `t = qI + m` (`I ∈ L`, `|m/q| ≤ ε < 1/2`) is
within

  `(q/2π)(|2πm/q|³/6) + (q/2π)·cosErr r((2π)^{n+1}/(n+1)! · 2^{−r(n+1)} · ε^{d_I}/2^{d_I−1} ·
     Π_{l≠I} (|I − l| + ε)^{d_l})`

of `m`, with `n + 1 = Σ d_l` nodes in total.
-/

namespace FheSchemes.CKKS.Bootstrapping

open Real Polynomial Finset FheSchemes.Approx

/-- The node set of [HK20, §4.3] with `σ = 2^{−r}`, `c_l = l − 1/4`. -/
noncomputable def hkNodes (L : Finset ℤ) (dd : ℤ → ℕ) (r : ℕ) (ε : ℝ) : Finset ℝ :=
  (L.sigma fun l => range (dd l)).image (hkNode dd ((2 : ℝ) ^ r)⁻¹ (-1 / 4) ε)

/-- **Theorem** ([HK20, §4.1–4.3], EvalMod accuracy with the optimized nodes). -/
theorem abs_evalModCos_sub_le_hk {q : ℝ} (hq : 0 < q) (r n : ℕ) (L : Finset ℤ) (dd : ℤ → ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (hn : ∑ l ∈ L, dd l = n + 1)
    {I : ℤ} (hI : I ∈ L) {m : ℝ} (hm : |m / q| ≤ ε)
    {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (hinterp : ∀ x ∈ hkNodes L dd r ε, p.eval x = cos (2 * π * x)) :
    |evalModCos q r p (q * I + m) - m| ≤
      q / (2 * π) * (|2 * π * m / q| ^ 3 / 6) +
        q / (2 * π) * cosErr r ((2 * π) ^ (n + 1) / (n + 1).factorial *
          (((2 : ℝ) ^ r)⁻¹ ^ (n + 1) *
            (ε ^ dd I / 2 ^ (dd I - 1) * ∏ l ∈ L.erase I, (|(I : ℝ) - l| + ε) ^ dd l))) := by
  set σ : ℝ := ((2 : ℝ) ^ r)⁻¹ with hσ
  have hσ0 : 0 < σ := by positivity
  have hinj := hkNode_injOn L dd (δ := -1 / 4) hσ0.ne' hε hε2
  have hcard : (hkNodes L dd r ε).card = n + 1 := by
    rw [hkNodes, card_image_of_injOn hinj, card_sigma]
    simp only [card_range]; exact hn
  -- an interval containing all nodes and the input
  set a := σ * ((L.min' ⟨I, hI⟩ : ℝ) - 1 / 4 - ε)
  set b := σ * ((L.max' ⟨I, hI⟩ : ℝ) - 1 / 4 + ε)
  have hmin : ∀ l ∈ L, ((L.min' ⟨I, hI⟩ : ℤ) : ℝ) ≤ l := fun l hl => by
    exact_mod_cast L.min'_le l hl
  have hmax : ∀ l ∈ L, (l : ℝ) ≤ L.max' ⟨I, hI⟩ := fun l hl => by
    exact_mod_cast L.le_max' l hl
  have hTab : ((hkNodes L dd r ε : Finset ℝ) : Set ℝ) ⊆ Set.Icc a b := by
    intro x hx
    simp only [hkNodes, coe_image, Set.mem_image, mem_coe] at hx
    obtain ⟨⟨l, k⟩, hlk, rfl⟩ := hx
    have hl := (mem_sigma.1 hlk).1
    have hc := abs_le.1 (abs_cos_le_one ((2 * k + 1) * π / (2 * dd l)))
    have h1 := hmin l hl; have h2 := hmax l hl
    simp only [hkNode, chebNode, a, b]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hc.1 hε.le,
      mul_le_mul_of_nonneg_left hc.2 hε.le]
  have hs_eq : hkInput q r (q * I + m) = σ * ((I - 1 / 4 + m / q : ℝ)) := by
    rw [hkInput, hσ]; field_simp; ring
  have hmq := abs_le.1 hm
  have hs : hkInput q r (q * I + m) ∈ Set.Icc a b := by
    rw [hs_eq]
    have h1 := hmin I hI; have h2 := hmax I hI
    simp only [a, b]
    constructor <;> apply mul_le_mul_of_nonneg_left _ hσ0.le <;> linarith [hmq.1, hmq.2]
  have hab : a ≤ b := hs.1.trans hs.2
  have hmain := abs_evalModCos_sub_le hq r n I m hab hcard hTab hp hinterp hs
  -- bound `|w(s)|`
  have hw : |(nodePoly (hkNodes L dd r ε)).eval (hkInput q r (q * I + m))| ≤
      σ ^ (n + 1) * (ε ^ dd I / 2 ^ (dd I - 1) *
        ∏ l ∈ L.erase I, (|(I : ℝ) - l| + ε) ^ dd l) := by
    rw [eval_nodePoly, hkNodes, prod_image hinj, prod_hkNode_eq, hs_eq,
      show σ * ((I : ℝ) - 1 / 4 + m / q) = σ * ((I - 1 / 4 + m / q : ℝ)) from rfl,
      show (fun l : ℤ => σ * ((l : ℝ) + -1 / 4)) = fun l : ℤ => σ * ((l : ℝ) + -1 / 4) from rfl,
      hkW_scale, hn, abs_mul, abs_of_pos (by positivity : 0 < σ ^ (n + 1))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine abs_hkW_le L (-1 / 4) dd hε hε2.le hI ?_
    rw [show (I : ℝ) - 1 / 4 + m / q - (I + -1 / 4) = m / q by ring]
    exact hm
  refine hmain.trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine cosErr_mono r (by positivity) ?_
  exact mul_le_mul_of_nonneg_left hw (by positivity)

end FheSchemes.CKKS.Bootstrapping
