/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.TwoPowUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The hypercube for power-of-two cyclotomics ([GV23, §5.2, Lemma 2])

For `m = 2^k` and plaintext modulus `p` (odd), let `d` be the order of `p` in `ℤ*_m` and
`ℓ = φ(m)/d` the number of slots. [GV23, §5.2] builds the slot index set

  `S = {g₁^{e₁} g₂^{e₂} | 0 ⩽ e_i < ℓ_i}`, `ℓ₁ = 2`, `ℓ₂ = ℓ/2`,

by: "1. Choose `g₁` of order 2 in `ℤ*_m/⟨p⟩` such that the quotient group `ℤ*_m/⟨p, g₁⟩` is
cyclic. From all possible options, we take one such that `g₁ − 1` has a 2-adic valuation equal
to 1. 2. Choose `g₂` as a generator of the quotient group `ℤ*_m/⟨p, g₁⟩`."
(`IsHypercube` records exactly these conditions; `g₁ − 1` has 2-adic valuation 1 iff
`g₁ ≡ 3 (mod 4)`.)

**Lemma 2** ([GV23, §5.2]) says the coefficient-to-slot map can be written as Eq. (22); its
proof reduces this to the invertibility of the transposed Vandermonde matrix in
`ζ^{h₁d}, …, ζ^{h_ℓ d}`, i.e. to `ζ^{h_i d} ≠ ζ^{h_j d}` for `i ≠ j`, equivalently
`h_i ≢ h_j (mod m/d)`. That number-theoretic core is `lemma2`:

* `IsHypercube.inj`: `S` is a set of representatives of `ℤ*_m/⟨p⟩` (distinct cosets).
* `lemma2` (**[GV23, Lemma 2]**): `h·d ≡ h'·d (mod m)` for `h, h' ∈ S` forces `h = h'`.
* `lemma2_root`: the same for `ζ^{h·d}` with `ζ` a primitive `m`-th root of unity, so the
  Vandermonde matrix of the proof is invertible.

The paper's proof argues with pictures (Figure 6). We prove it algebraically: an `h ≡ 1
(mod m/d)` lies in `⟨5⟩` with `h^d = 1`, so it lies in the unique subgroup of order `d` of
the cyclic group `⟨5⟩`; that subgroup is `⟨p⟩` when `p ≡ 1 (mod 4)` and `⟨g₁ p⟩` when
`p ≡ 3 (mod 4)`, hence `h ∈ ⟨p, g₁⟩`, and `g₁ ≡ 3 (mod 4)` excludes the coset `g₁⟨p⟩`.
-/

namespace FheSchemes

namespace Bootstrapping

open Subgroup ZMod TwoPowUnits

variable {k : ℕ}

-- Normalize an identity in a commutative group (via `Additive` and `abel`).
local macro "comm_group" : tactic => `(tactic| (apply Additive.ofMul.injective; simp only [pow_zero, pow_one, one_mul, mul_one, ofMul_mul, ofMul_inv, ofMul_pow, ofMul_zpow, ofMul_div, ofMul_one]; abel))

/-- The slot index `g₁^{e₁} g₂^{e₂}` ([GV23, §5.2]). -/
def hyp (g1 g2 : (ZMod (2 ^ k))ˣ) (e : ℕ × ℕ) : (ZMod (2 ^ k))ˣ := g1 ^ e.1 * g2 ^ e.2

/-- **Definition** ([GV23, §5.2], hypercube generation for `m = 2^k`). `ℓ = φ(m)/d` with
`d = ord_m(p)`; `g₁` has order 2 in `ℤ*_m/⟨p⟩` and `g₁ ≡ 3 (mod 4)`; `g₂` has order `ℓ/2` in
`ℤ*_m/⟨p, g₁⟩` (a group of order `ℓ/2`, so `g₂` generates it and the quotient is cyclic). -/
structure IsHypercube (hk : 2 ≤ k) (p g1 g2 : (ZMod (2 ^ k))ˣ) (ℓ : ℕ) : Prop where
  card : ℓ * orderOf p = 2 ^ (k - 1)
  g1_mod4 : mod4 hk g1 = -1
  g1_not_mem : g1 ∉ zpowers p
  g1_sq_mem : g1 ^ 2 ∈ zpowers p
  g2_ord : ∀ a b : ℕ, a < ℓ / 2 → b < ℓ / 2 →
    g2 ^ a * (g2 ^ b)⁻¹ ∈ zpowers p ⊔ zpowers g1 → a = b

/-- `IsHypercube.inj`: distinct elements of `S` lie in distinct cosets of `⟨p⟩`. -/
theorem IsHypercube.inj {hk : 2 ≤ k} {p g1 g2 : (ZMod (2 ^ k))ˣ} {ℓ : ℕ}
    (hH : IsHypercube hk p g1 g2 ℓ) (e f : ℕ × ℕ) (he1 : e.1 < 2) (hf1 : f.1 < 2)
    (he2 : e.2 < ℓ / 2) (hf2 : f.2 < ℓ / 2)
    (h : hyp g1 g2 e * (hyp g1 g2 f)⁻¹ ∈ zpowers p) : e = f := by
  obtain ⟨e1, e2⟩ := e
  obtain ⟨f1, f2⟩ := f
  simp only [hyp] at h he1 hf1 he2 hf2
  have h2 : e2 = f2 := by
    refine hH.g2_ord e2 f2 he2 hf2 (mem_sup.2 ⟨_, h, g1 ^ f1 * (g1 ^ e1)⁻¹,
      mul_mem (pow_mem (mem_zpowers g1) _) (inv_mem (pow_mem (mem_zpowers g1) _)), ?_⟩)
    comm_group
  subst h2
  have h1 : g1 ^ e1 * (g1 ^ f1)⁻¹ ∈ zpowers p := by
    convert h using 1
    comm_group
  interval_cases e1 <;> interval_cases f1
  · rfl
  · exact absurd (by simpa using inv_mem h1) hH.g1_not_mem
  · exact absurd (by simpa using h1) hH.g1_not_mem
  · rfl

lemma units_four (u : (ZMod (2 ^ 2))ˣ) : u = 1 ∨ u = -1 := by
  revert u; decide

/-- The key step: an `x` with `x ≡ 1 (mod m/d)` lies in `⟨p⟩ ∪ g₁⟨p⟩`. -/
theorem mem_or_mem_g1_of_mod {hk : 2 ≤ k} {p g1 g2 : (ZMod (2 ^ k))ˣ} {ℓ : ℕ}
    (hH : IsHypercube hk p g1 g2 ℓ) {j : ℕ} (hdj : orderOf p = 2 ^ j) (hjk : j + 2 ≤ k)
    (x : (ZMod (2 ^ k))ˣ) (hx : unitsMap (pow_dvd_pow 2 (Nat.sub_le k j)) x = 1) :
    x ∈ zpowers unitFive ∧ (x ∈ zpowers p ∨ ∃ h ∈ zpowers p, x = g1 * h) := by
  obtain ⟨hx5, hxpow⟩ := pow_eq_one_of_unitsMap_eq_one (s := k - j) (by omega) (Nat.sub_le k j) x hx
  rw [show k - (k - j) = j by omega] at hxpow
  refine ⟨hx5, ?_⟩
  rcases units_four (mod4 hk p) with hp4 | hp4
  · left
    exact mem_zpowers_of_pow_eq_one hx5 ((mem_zpowers_five_iff hk p).2 hp4) hdj hxpow
  · -- `p ≡ 3 (mod 4)`: the element `z = g₁ p ∈ ⟨5⟩` has order `d`.
    set z := g1 * p with hz
    have hz5 : z ∈ zpowers unitFive := by
      rw [mem_zpowers_five_iff hk, map_mul, hH.g1_mod4, hp4]
      simp
    obtain ⟨c, hc⟩ := mem_zpowers_iff.1 hH.g1_sq_mem
    have hceven : Even c := by
      have := congrArg (mod4 hk) hc
      rw [map_zpow, map_pow, hp4, hH.g1_mod4] at this
      rcases Int.even_or_odd c with hc' | ⟨c', rfl⟩
      · exact hc'
      · exfalso
        rw [zpow_add, zpow_mul] at this
        simp at this
        exact neg_one_ne_one_four this
    obtain ⟨c', rfl⟩ := hceven
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [pow_zero, orderOf_eq_one_iff] at hdj
      rw [hdj, map_one] at hp4
      exact neg_one_ne_one_four hp4.symm
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hz2 : z ^ 2 = p ^ (c' + c' + 2) := by
      rw [hz, mul_pow, ← hc, ← zpow_natCast p 2, ← zpow_add]
      norm_num
    have hzord : orderOf z = 2 ^ (j' + 1) := by
      refine orderOf_eq_prime_pow (p := 2) ?_ ?_
      · intro hz1
        have hp2 : orderOf (p ^ 2) = 2 ^ j' := by
          rw [orderOf_pow' p two_ne_zero, hdj, Nat.gcd_eq_right (dvd_pow_self 2 (by omega)),
            pow_succ, Nat.mul_div_cancel _ two_pos]
        have hp25 : p ^ 2 ∈ zpowers unitFive := by
          rw [mem_zpowers_five_iff hk, map_pow, hp4]; simp
        have hzp := mem_zpowers_of_pow_eq_one hz5 hp25 hp2 hz1
        have hzp' : z ∈ zpowers p := zpowers_le.2 (pow_mem (mem_zpowers p) 2) hzp
        apply hH.g1_not_mem
        have : g1 = z * p⁻¹ := by rw [hz, mul_inv_cancel_right]
        rw [this]
        exact mul_mem hzp' (inv_mem (mem_zpowers p))
      · rw [pow_succ', pow_mul, hz2, ← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one,
          hdj]
        exact ⟨c' + 1, by push_cast; rw [Nat.succ_eq_add_one, pow_succ]; ring⟩
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 (mem_zpowers_of_pow_eq_one hx5 hz5 hzord hxpow)
    have hg1n : ∀ a : ℤ, g1 ^ (2 * a) ∈ zpowers p := fun a => by
      rw [zpow_mul, zpow_two]
      exact zpow_mem (by rw [← pow_two]; exact hH.g1_sq_mem) a
    rcases Int.even_or_odd n with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · left
      rw [hz, mul_zpow, ← two_mul]
      exact mul_mem (hg1n a) (zpow_mem (mem_zpowers p) _)
    · right
      refine ⟨g1 ^ (2 * a) * p ^ (2 * a + 1), mul_mem (hg1n a) (zpow_mem (mem_zpowers p) _), ?_⟩
      rw [hz, mul_zpow, zpow_add_one, ← mul_assoc, mul_comm g1]

/-- **Lemma 2** ([GV23, §5.2], number-theoretic core). For `h = g₁^{e₁}g₂^{e₂}` and
`h' = g₁^{f₁}g₂^{f₂}` in the hypercube `S`, `h·d ≡ h'·d (mod m)` (`d = ord_m(p)`) forces
`(e₁, e₂) = (f₁, f₂)`. -/
theorem lemma2 {hk : 2 ≤ k} {p g1 g2 : (ZMod (2 ^ k))ˣ} {ℓ : ℕ}
    (hH : IsHypercube hk p g1 g2 ℓ) (e f : ℕ × ℕ) (he1 : e.1 < 2) (hf1 : f.1 < 2)
    (he2 : e.2 < ℓ / 2) (hf2 : f.2 < ℓ / 2)
    (h : (hyp g1 g2 e : ZMod (2 ^ k)) * (orderOf p : ZMod (2 ^ k)) =
      (hyp g1 g2 f : ZMod (2 ^ k)) * (orderOf p : ZMod (2 ^ k))) : e = f := by
  -- `d = 2^j` with `j + 2 ≤ k` (since `ℓ ≥ 2`).
  have hd : orderOf p ∣ 2 ^ (k - 1) := ⟨ℓ, by rw [← hH.card, mul_comm]⟩
  obtain ⟨j, -, hdj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  have hℓ : 2 ≤ ℓ := by omega
  have hjk : j + 2 ≤ k := by
    have h1 : 2 ^ (j + 1) ≤ 2 ^ (k - 1) := by
      rw [← hH.card, hdj, pow_succ, mul_comm]
      exact Nat.mul_le_mul_right _ hℓ
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h1
    omega
  -- `x = h h'⁻¹ ≡ 1 (mod m/d)`.
  rw [hdj, Nat.cast_pow, Nat.cast_ofNat] at h
  have hcast := cast_eq_of_mul_two_pow (by omega : j ≤ k) h
  set x := hyp g1 g2 e * (hyp g1 g2 f)⁻¹ with hxdef
  have hx : unitsMap (pow_dvd_pow 2 (Nat.sub_le k j)) x = 1 := by
    have : unitsMap (pow_dvd_pow 2 (Nat.sub_le k j)) (hyp g1 g2 e) =
        unitsMap (pow_dvd_pow 2 (Nat.sub_le k j)) (hyp g1 g2 f) := by
      ext
      simpa [unitsMap_val, castHom_apply] using hcast
    rw [hxdef, map_mul, map_inv, this, mul_inv_cancel]
  obtain ⟨hx5, hmem | ⟨u, hu, hxu⟩⟩ := mem_or_mem_g1_of_mod hH hdj hjk x hx
  · exact hH.inj e f he1 hf1 he2 hf2 hmem
  · -- `x ∈ g₁⟨p⟩` is impossible: it forces `x = g₁^{±1}`, but `x ≡ 1` and `g₁ ≡ 3 (mod 4)`.
    exfalso
    have hx4 := (mem_zpowers_five_iff hk x).1 hx5
    obtain ⟨e1, e2⟩ := e
    obtain ⟨f1, f2⟩ := f
    simp only at he1 hf1 he2 hf2
    interval_cases f1
    · have := hH.inj (e1, e2) (1, f2) he1 (by norm_num) he2 hf2 (by
        have h1 : hyp g1 g2 (e1, e2) * (hyp g1 g2 (1, f2))⁻¹ = x * g1⁻¹ := by
          rw [hxdef]; simp only [hyp]; comm_group
        have h2 : hyp g1 g2 (e1, e2) * (hyp g1 g2 (1, f2))⁻¹ = u := by
          rw [h1, hxu]; comm_group
        exact h2 ▸ hu)
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      have hxg : x = g1 := by rw [hxdef]; simp only [hyp]; comm_group
      rw [hxg, hH.g1_mod4] at hx4
      exact neg_one_ne_one_four hx4
    · have := hH.inj (e1, e2) (0, f2) he1 (by norm_num) he2 hf2 (by
        have h1 : hyp g1 g2 (e1, e2) * (hyp g1 g2 (0, f2))⁻¹ = x * g1 := by
          rw [hxdef]; simp only [hyp]; comm_group
        have h2 : hyp g1 g2 (e1, e2) * (hyp g1 g2 (0, f2))⁻¹ = g1 ^ 2 * u := by
          rw [h1, hxu]; comm_group
        exact h2 ▸ mul_mem hH.g1_sq_mem hu)
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      have hxg : x = g1⁻¹ := by rw [hxdef]; simp only [hyp]; comm_group
      rw [hxg, map_inv, hH.g1_mod4] at hx4
      exact neg_one_ne_one_four (by simpa using hx4)

/-- **Lemma 2** ([GV23, §5.2]) in the form used by its proof: for a primitive `m`-th root of unity
`ζ` (`m = 2^k`), the nodes `ζ^{h·d}`, `h ∈ S`, of the transposed Vandermonde matrix are
pairwise distinct, so that matrix is invertible. -/
theorem lemma2_root {M : Type*} [CommMonoid M] {ζ : M} (hζ : IsPrimitiveRoot ζ (2 ^ k))
    {hk : 2 ≤ k} {p g1 g2 : (ZMod (2 ^ k))ˣ} {ℓ : ℕ}
    (hH : IsHypercube hk p g1 g2 ℓ) (e f : ℕ × ℕ) (he1 : e.1 < 2) (hf1 : f.1 < 2)
    (he2 : e.2 < ℓ / 2) (hf2 : f.2 < ℓ / 2)
    (h : ζ ^ ((hyp g1 g2 e : ZMod (2 ^ k)).val * orderOf p) =
      ζ ^ ((hyp g1 g2 f : ZMod (2 ^ k)).val * orderOf p)) : e = f := by
  refine lemma2 hH e f he1 hf1 he2 hf2 ?_
  set a := (hyp g1 g2 e : ZMod (2 ^ k)).val * orderOf p
  set b := (hyp g1 g2 f : ZMod (2 ^ k)).val * orderOf p
  rw [← pow_mod_orderOf ζ a, ← pow_mod_orderOf ζ b, ← hζ.eq_orderOf] at h
  have h' := hζ.pow_inj (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) h
  have := congrArg (fun n : ℕ => (n : ZMod (2 ^ k))) h'
  simpa only [a, b, natCast_mod, Nat.cast_mul, natCast_zmod_val] using this

/-- The `i`-th element of `S`, for `i < 2·(ℓ/2)`, via `Fin 2 × Fin (ℓ/2) ≃ Fin (2·(ℓ/2))`. -/
def hypIdx (ℓ : ℕ) (i : Fin (2 * (ℓ / 2))) : ℕ × ℕ :=
  ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2)

/-- The Vandermonde nodes `ζ^{h·d}`, `h ∈ S`, of the proof of [GV23, Lemma 2]. -/
noncomputable def nodes {E : Type*} [CommRing E] (ζ : E) (p g1 g2 : (ZMod (2 ^ k))ˣ) (ℓ : ℕ)
    (i : Fin (2 * (ℓ / 2))) : E :=
  ζ ^ ((hyp g1 g2 (hypIdx ℓ i) : ZMod (2 ^ k)).val * orderOf p)

/-- **Lemma 2** ([GV23, §5.2]): the system of linear equations for the constants `κ_h` of
Eq. (22) is consistent in each slot. The slot ring `E` (a Galois ring over `ℤ_{p^e}`) has a
residue map `π : E → F` to a domain in which `π ζ` is a primitive `m`-th root of unity, and an
element of `E` is a unit as soon as its residue is non-zero (`E` is local). Then for every
right-hand side `b` there are `κ` with `Σ_h κ_h ζ^{h·d·j} = b_j` for all `j < ℓ`: the
transposed Vandermonde matrix in the nodes `ζ^{h·d}` is invertible. (The paper's system for
the first slot has `b = (1, 0, …, 0)`; the other slots replace `ζ` by `ζ^h`, again a primitive
root.) -/
theorem lemma2_consistent {E F : Type*} [CommRing E] [CommRing F] [IsDomain F]
    (π : E →+* F) (hunit : ∀ x : E, π x ≠ 0 → IsUnit x) {ζ : E}
    (hζ : IsPrimitiveRoot (π ζ) (2 ^ k))
    {hk : 2 ≤ k} {p g1 g2 : (ZMod (2 ^ k))ˣ} {ℓ : ℕ} (hH : IsHypercube hk p g1 g2 ℓ)
    (b : Fin (2 * (ℓ / 2)) → E) :
    ∃ κ : Fin (2 * (ℓ / 2)) → E, ∀ j : Fin (2 * (ℓ / 2)),
      ∑ i, κ i * nodes ζ p g1 g2 ℓ i ^ (j : ℕ) = b j := by
  set V := Matrix.vandermonde (nodes ζ p g1 g2 ℓ)
  have hinj : ∀ i i', π (nodes ζ p g1 g2 ℓ i) = π (nodes ζ p g1 g2 ℓ i') → i = i' := by
    intro i i' h
    simp only [nodes, map_pow] at h
    have he := lemma2_root hζ hH (hypIdx ℓ i) (hypIdx ℓ i')
      (finProdFinEquiv.symm i).1.2 (finProdFinEquiv.symm i').1.2
      (finProdFinEquiv.symm i).2.2 (finProdFinEquiv.symm i').2.2 h
    have : finProdFinEquiv.symm i = finProdFinEquiv.symm i' := by
      simp only [hypIdx, Prod.mk.injEq] at he
      exact Prod.ext (Fin.ext he.1) (Fin.ext he.2)
    exact finProdFinEquiv.symm.injective this
  have hdet : IsUnit V.det := by
    refine hunit _ ?_
    rw [Matrix.det_vandermonde, map_prod]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
    rw [map_sub, sub_ne_zero]
    intro h
    have := hinj j i h
    subst this
    simp at hj
  refine ⟨Matrix.vecMul b V⁻¹, fun j => ?_⟩
  have : Matrix.vecMul (Matrix.vecMul b V⁻¹) V = b := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]
  have hj := congrFun this j
  simpa only [Matrix.vecMul, dotProduct, V, Matrix.vandermonde_apply] using hj

end Bootstrapping

end FheSchemes
