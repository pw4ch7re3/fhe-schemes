/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.GLWE.Tensor
import FheSchemes.Lattice.ModSwitch.Ring

/-!
# `FHE.Refresh`: Expand, Switch Moduli, Switch Keys ([BGV12, §3.4, §4.3])

`FHE.Refresh(c, τ_{s''_j → s_{j-1}}, q_j, q_{j-1})` takes `c` under `s'_j = s_j ⊗ s_j` modulo
`q_j` and

1. **Expand** (`expand`): `c₁ ← Powersof2(c, q_j)`, so that `⟨c₁, s''_j⟩ = ⟨c, s'_j⟩ mod q_j`
   with `s''_j = BitDecomp(s'_j, q_j)` ([BGV12, Lemma 2]; `expand_dotProduct`);
2. **Switch Moduli** (`scaleCt`): `c₂ ← Scale(c₁, q_j, q_{j-1}, 2)` ([BGV12, Lemma 8];
   `scaleCt_spec`);
3. **Switch Keys**: `c₃ ← SwitchKey(τ_{s''_j → s_{j-1}}, c₂, q_{j-1})` ([BGV12, Lemma 9];
   `switchKey_noise`).

`refresh_spec` composes the three steps.

**Bases and plaintext modulus.** As in `Lattice/GLWE/KeySwitch` we use base-`B` digits and a
plaintext modulus `r` (`B = r = 2` in the paper; [BGV12, §5.4]: "For modulus switching, we
use `Scale(c₁, q_j, q_{j-1}, p)` rather than `Scale(c₁, q_j, q_{j-1}, 2)`" for plaintext
modulus `p`). Decryption is `[[⟨c, s⟩]_q]_r` (`decodeLSBPoly r`).

**The key `s''_j` at two moduli.** `s''_j` is a vector of digit polynomials with coefficients in
`[0, B)`. It is used modulo `q_j` (Expand) and modulo `q_{j-1}` (Scale, SwitchKeyGen); we keep
it as an integer vector `digitKey B ℓ s'` (Fin `a·ℓ` entries) and map it to `R_q` by
`ofIntCoeffs` (`ofIntCoeffs_digitKey`).

**Norms.** We use the coefficient infinity norm, for which the expansion factor is `γ_R = N`
(`Rq.expansionBound_N`), in place of the paper's `γ_R·√d` with the Euclidean norm. Bounds are
stated without division: `2q·‖e'‖ ≤ 2p·‖e‖ + q·r·N·ℓ₁(s'')` for Lemma 4/8.
-/

namespace FheSchemes.GLWE

open NegacyclicRing Rq Finset RLWE Decomp Matrix

variable {q p N : ℕ} [NeZero N]

/-! ### Flattening `Fin k → Fin ℓ → R` to `Fin (k·ℓ) → R` -/

/-- **Definition.** The vector `(x_{i,j})` in the order `(i, j) ↦ ℓ·i + j` of
`BitDecomp`/`Powersof2` ([BGV12, §3.2]). -/
def flat {R : Type*} {k ℓ : ℕ} (x : Fin k → Fin ℓ → R) : Fin (k * ℓ) → R :=
  fun m => x (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2

omit [NeZero N] in
lemma flat_dotProduct_flat {k ℓ : ℕ} (x y : Fin k → Fin ℓ → Rq q N) :
    flat x ⬝ᵥ flat y = ∑ i, ∑ j, x i j * y i j := by
  rw [dotProduct, ← (finProdFinEquiv (m := k) (n := ℓ)).sum_comp, Fintype.sum_prod_type]
  simp only [flat, Equiv.symm_apply_apply]

/-! ### Step 1: Expand -/

/-- **Algorithm** (Expand, [BGV12, §3.4 `FHE.Refresh` step 1]). `c₁ = Powersof_B(c)`. -/
noncomputable def expand {a : ℕ} (B ℓ : ℕ) (c : Fin a → Rq q N) : Fin (a * ℓ) → Rq q N :=
  flat (powersVec B ℓ c)

/-- **Definition** (`s'' = BitDecomp_B(s')` as integer digit polynomials). Coefficient `i`
of entry `(k, j)` is the `j`-th base-`B` digit of `[s'_k]_i ∈ [0, q)`. -/
noncomputable def digitKey {a : ℕ} (B ℓ : ℕ) (s : Fin a → Rq q N) : Fin (a * ℓ) → Fin N → ℤ :=
  fun m i => (digitNat B (coeff (s (finProdFinEquiv.symm m).1) i).val (finProdFinEquiv.symm m).2 : ℤ)

/-- `s''` modulo `q` is `BitDecomp_B(s')`. -/
lemma ofIntCoeffs_digitKey {a : ℕ} (B ℓ : ℕ) (s : Fin a → Rq q N) :
    (fun m => ofIntCoeffs (q := q) (digitKey B ℓ s m)) = flat (digitsVec B ℓ s) := by
  funext m
  simp [ofIntCoeffs, digitKey, flat, digitsVec, digits]

/-- `s''` is short: its coefficients lie in `[0, B)`. -/
lemma abs_digitKey_le {a : ℕ} {B : ℕ} (hB : 0 < B) (ℓ : ℕ) (s : Fin a → Rq q N) (m : Fin (a * ℓ))
    (i : Fin N) : |digitKey B ℓ s m i| ≤ ((B - 1 : ℕ) : ℤ) := by
  have := digitNat_lt hB (coeff (s (finProdFinEquiv.symm m).1) i).val (finProdFinEquiv.symm m).2
  rw [digitKey, abs_of_nonneg (by positivity)]
  exact_mod_cast (by omega)

/-- **Theorem** ([BGV12, §4.3, Expand step], by Lemma 2).
`⟨Powersof_B(c, q), BitDecomp_B(s', q)⟩ = ⟨c, s'⟩ mod q`: "the noise has not been affected
at all". -/
theorem expand_dotProduct [Fact (1 < q)] {a B ℓ : ℕ} (hB : q ≤ B ^ ℓ) (c s : Fin a → Rq q N) :
    expand B ℓ c ⬝ᵥ (fun m => ofIntCoeffs (q := q) (digitKey B ℓ s m)) = c ⬝ᵥ s := by
  rw [ofIntCoeffs_digitKey, expand, flat_dotProduct_flat, dotProduct,
    show ∑ i, c i * s i = ∑ i, s i * c i from sum_congr rfl fun i _ => mul_comm _ _,
    ← sum_sum_digitsVec_mul_powersVec hB s c]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _

/-! ### Step 2: Switch Moduli -/

/-- **Definition.** Centered integer lifts of the coefficients of `c ∈ R_q^u`. -/
noncomputable def liftVec {u : ℕ} (c : Fin u → Rq q N) : Fin u → Fin N → ℤ :=
  fun j i => centered (coeff (c j) i)

lemma ofIntCoeffs_liftVec [Fact (1 < q)] {u : ℕ} (c : Fin u → Rq q N) (j : Fin u) :
    ofIntCoeffs (q := q) (liftVec c j) = c j :=
  ofCoeffs_centered (c j)

/-- **Algorithm** (Switch Moduli, [BGV12, §3.4 `FHE.Refresh` step 2]).
`c₂ = Scale(c₁, q, p, r)` (`ModSwitch.scale`, [BGV12, Definition 6]) applied to the centered
coefficients of each entry. -/
noncomputable def scaleCt {u : ℕ} (q p r : ℕ) (c : Fin u → Rq q N) : Fin u → Rq p N :=
  fun j => ofIntCoeffs (ModSwitch.scale q p r (liftVec c j))

/-- `⟨c, s⟩` of integer lifts is the integer inner product `ModSwitch.ip` modulo `q`. -/
lemma ofIntCoeffs_dotProduct {u : ℕ} (c s : Fin u → Fin N → ℤ) :
    (fun j => ofIntCoeffs (q := q) (c j)) ⬝ᵥ (fun j => ofIntCoeffs (s j))
      = ofIntCoeffs (ModSwitch.ip c s) := by
  let f : (Fin N → ℤ) →+ Rq q N := AddMonoidHom.mk' ofIntCoeffs ofIntCoeffs_add
  have : ofIntCoeffs (q := q) (ModSwitch.ip c s) = f (ModSwitch.ip c s) := rfl
  rw [this, ModSwitch.ip, map_sum, dotProduct]
  exact sum_congr rfl fun j _ => ofIntCoeffs_mul _ _

/-- From a coefficient-wise bound `2q·|x_i| ≤ M` to `2q·‖x‖ ≤ M`. -/
lemma two_mul_infNorm_le {x : Rq p N} {q M : ℕ} (hq : 0 < q)
    (h : ∀ i, 2 * q * |centered (coeff x i)| ≤ (M : ℤ)) : 2 * q * infNorm x ≤ M := by
  have hle : infNorm x ≤ M / (2 * q) := (infNorm_le_iff x _).2 fun i => by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have := h i
    rw [Int.abs_eq_natAbs] at this
    rw [mul_comm]; exact_mod_cast this
  calc 2 * q * infNorm x ≤ 2 * q * (M / (2 * q)) := Nat.mul_le_mul_left _ hle
    _ ≤ M := Nat.mul_div_le M (2 * q)

/-- **Theorem** ([BGV12, Lemma 8] = [BGV12, Corollary 1] for `s''`). Let `s''` have integer
coefficients `|s''_{j,i}| ≤ S` and let `e = ⟨c, s''⟩` in `R_q`. If
`2p·‖e‖ + q·r·N·(u·S) < p·q`, then `c' = Scale(c, q, p, r)` satisfies, for `e' = ⟨c', s''⟩`
in `R_p`: `[[e']_p]_r = [[e]_q]_r` and `2q·‖e'‖ ≤ 2p·‖e‖ + q·r·N·(u·S)`.

(The paper's `ℓ₁(s'') ≤ d·t_j` becomes `u·S` with `u` entries; [BGV12, Lemma 4] assumes
`q ≡ p ≡ 1 (mod r)`; only `r ∣ q − p` is used.) -/
theorem scaleCt_spec [NeZero p] [Fact (1 < q)] [Fact (1 < p)] {r u : ℕ} [Fact (1 < r)] (hr : 0 < r)
    (hqp : (r : ℤ) ∣ (q : ℤ) - p) (S : Fin u → Fin N → ℤ) {Sb : ℕ}
    (hS : ∀ j i, |S j i| ≤ Sb) (c : Fin u → Rq q N)
    (hsmall : 2 * p * infNorm (c ⬝ᵥ fun j => ofIntCoeffs (q := q) (S j)) + q * r * N * (u * Sb)
      < p * q) :
    decodeLSBPoly r (scaleCt q p r c ⬝ᵥ fun j => ofIntCoeffs (q := p) (S j))
        = decodeLSBPoly r (c ⬝ᵥ fun j => ofIntCoeffs (q := q) (S j)) ∧
      2 * q * infNorm (scaleCt q p r c ⬝ᵥ fun j => ofIntCoeffs (q := p) (S j))
        ≤ 2 * p * infNorm (c ⬝ᵥ fun j => ofIntCoeffs (q := q) (S j)) + q * r * N * (u * Sb) := by
  have : NeZero q := ⟨by have := (Fact.out : 1 < q); omega⟩
  set c' : Fin u → Fin N → ℤ := fun j => ModSwitch.scale q p r (liftVec c j) with hc'
  have hold : (c ⬝ᵥ fun j => ofIntCoeffs (q := q) (S j)) = ofIntCoeffs (ModSwitch.ip (liftVec c) S) := by
    rw [← ofIntCoeffs_dotProduct]
    congr 1; funext j; exact (ofIntCoeffs_liftVec c j).symm
  have hnew : (scaleCt q p r c ⬝ᵥ fun j => ofIntCoeffs (q := p) (S j))
      = ofIntCoeffs (ModSwitch.ip c' S) := by
    rw [← ofIntCoeffs_dotProduct]; rfl
  have hsc := fun j => (ModSwitch.isScale_iff (Nat.pos_of_ne_zero (NeZero.ne q)) _ _).1
    (ModSwitch.scale_isScale q p r hr (liftVec c j))
  have hsum : ∑ _j : Fin u, (Sb : ℤ) = u * Sb := by simp
  rw [hold] at hsmall ⊢
  rw [hnew]
  have key : ∀ i, (r : ℤ) ∣ centered ((ModSwitch.ip c' S i : ℤ) : ZMod p)
        - centered ((ModSwitch.ip (liftVec c) S i : ℤ) : ZMod q) ∧
      2 * q * |centered ((ModSwitch.ip c' S i : ℤ) : ZMod p)|
        ≤ 2 * p * |centered ((ModSwitch.ip (liftVec c) S i : ℤ) : ZMod q)|
          + q * r * N * ∑ _j : Fin u, (Sb : ℤ) := by
    intro i
    refine ModSwitch.centered_scale_ip hqp (fun j l => (hsc j).1 l) (fun j l => (hsc j).2 l)
      (S := fun _ => (Sb : ℤ)) hS i ?_
    have h1 := abs_centered_coeff_le (ofIntCoeffs (q := q) (ModSwitch.ip (liftVec c) S)) i
    rw [coeff_ofIntCoeffs] at h1
    rw [hsum]
    have : (2 * p * infNorm (ofIntCoeffs (q := q) (ModSwitch.ip (liftVec c) S))
        + q * r * N * (u * Sb) : ℤ) < p * q := by exact_mod_cast hsmall
    nlinarith
  refine ⟨?_, ?_⟩
  · refine decodeLSBPoly_eq_of_coeff fun i => ?_
    rw [decodeLSB, coeff_ofIntCoeffs, decodeLSBPoly, coeff_ofCoeffs, decodeLSB, coeff_ofIntCoeffs]
    have h := (key i).1
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero] at h
    exact h
  · refine two_mul_infNorm_le (Nat.pos_of_ne_zero (NeZero.ne q)) fun i => ?_
    have h := (key i).2
    have h1 := abs_centered_coeff_le (ofIntCoeffs (q := q) (ModSwitch.ip (liftVec c) S)) i
    rw [coeff_ofIntCoeffs] at h1
    rw [coeff_ofIntCoeffs]
    rw [hsum] at h
    push_cast
    nlinarith

/-! ### Step 3: Switch Keys -/

lemma infNorm_sum_le [NeZero p] {ι : Type*} (s : Finset ι) (f : ι → Rq p N) :
    infNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, infNorm (f i) :=
  Finset.le_sum_of_subadditive _ infNorm_zero.le infNorm_add_le _ _

/-- `[[r·X + Y]_p]_r = [[Y]_p]_r` when `2·(r·‖X‖ + ‖Y‖) < p`. -/
lemma decodeLSBPoly_natCast_mul_add [NeZero p] {r : ℕ} [Fact (1 < r)] (X Y : Rq p N)
    (h : 2 * (r * infNorm X + infNorm Y) < p) :
    decodeLSBPoly r ((r : Rq p N) * X + Y) = decodeLSBPoly r Y := by
  refine decodeLSBPoly_eq_of_coeff fun i => ?_
  have hc : coeff ((r : Rq p N) * X + Y) i
      = ((r * centered (coeff X i) + centered (coeff Y i) : ℤ) : ZMod p) := by
    rw [map_add, Pi.add_apply, NegacyclicRing.coeff_natCast_mul]; push_cast; simp
  have hsmall : 2 * |(r : ℤ) * centered (coeff X i) + centered (coeff Y i)| < p := by
    have h1 := abs_centered_coeff_le X i
    have h2 := abs_centered_coeff_le Y i
    have h3 := abs_add_le ((r : ℤ) * centered (coeff X i)) (centered (coeff Y i))
    have h4 : |(r : ℤ) * centered (coeff X i)| ≤ r * infNorm X := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have : (2 * (r * infNorm X + infNorm Y) : ℤ) < p := by exact_mod_cast h
    linarith
  rw [decodeLSB, hc, centered_intCast_of_small hsmall, decodeLSBPoly, coeff_ofCoeffs, decodeLSB]
  push_cast; simp

/-- **Theorem** ([BGV12, Lemma 9], base `B`, plaintext modulus `r`). Let
`τ = SwitchKeyGen(s₁, s₂)` modulo `p` with errors `|e| ≤ B_χ` and `p ≤ B^ℓ`, and let
`c₃ = SwitchKey(τ, c)` for `c ∈ R_p^{n₁}`. Then the noise grows by at most
`r·n₁·ℓ·N·(B−1)·B_χ`, and if the result is `< p/2` the message is unchanged.

(The paper's `2·γ_R·binom(n_j+1, 2)·⌈log q_j⌉²·√d·B_χ` with `B = r = 2`, `n₁ = binom(n_j+1,2)·
⌈log q_j⌉`, `ℓ = ⌈log q_j⌉`, Euclidean `√d·B_χ` and `γ_R`; here `‖·‖_∞` and `γ_R = N`.) -/
theorem switchKey_noise [Fact (1 < p)] {r : ℕ} [Fact (1 < r)] {n₁ n₂ B ℓ : ℕ} (hB0 : 0 < B)
    (hB : p ≤ B ^ ℓ) (s₁ : Fin n₁ → Rq p N) (s₂ : Secret n₂ p N)
    (A : Fin n₁ → Fin ℓ → Fin n₂ → Rq p N) (e : Fin n₁ → Fin ℓ → Fin N → ℤ) {Bχ : ℕ}
    (he : ∀ i j l, (e i j l).natAbs ≤ Bχ) (c : Fin n₁ → Rq p N) :
    infNorm (switchKey (B := B) (switchKeyGen r B ℓ s₁ s₂ A e) c ⬝ᵥ vecCons 1 s₂)
        ≤ infNorm (c ⬝ᵥ s₁) + r * (n₁ * (ℓ * (N * ((B - 1) * Bχ)))) ∧
      (2 * (infNorm (c ⬝ᵥ s₁) + r * (n₁ * (ℓ * (N * ((B - 1) * Bχ))))) < p →
        decodeLSBPoly r (switchKey (B := B) (switchKeyGen r B ℓ s₁ s₂ A e) c ⬝ᵥ vecCons 1 s₂)
          = decodeLSBPoly r (c ⬝ᵥ s₁)) := by
  have : NeZero p := ⟨by have := (Fact.out : 1 < p); omega⟩
  rw [switchKey_spec r hB]
  set X := ∑ i, ∑ j, digitsVec B ℓ c i j * ofIntCoeffs (q := p) (e i j)
  have hX : infNorm X ≤ n₁ * (ℓ * (N * ((B - 1) * Bχ))) := by
    refine (infNorm_sum_le _ _).trans ?_
    have : ∀ i : Fin n₁, infNorm (∑ j, digitsVec B ℓ c i j * ofIntCoeffs (q := p) (e i j))
        ≤ ℓ * (N * ((B - 1) * Bχ)) := fun i => by
      refine (infNorm_sum_le _ _).trans ?_
      have : ∀ j : Fin ℓ, infNorm (digitsVec B ℓ c i j * ofIntCoeffs (q := p) (e i j))
          ≤ N * ((B - 1) * Bχ) := fun j => by
        refine (expansionBound_N _ _).trans ?_
        have h1 := infNorm_digits_le hB0 ℓ (c i) j
        have h2 := infNorm_ofIntCoeffs_le (q := p) (e i j) (he i j)
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      refine (sum_le_sum fun j _ => this j).trans ?_
      simp
    refine (sum_le_sum fun i _ => this i).trans ?_
    simp
  refine ⟨?_, fun h => ?_⟩
  · refine (infNorm_add_le _ _).trans ?_
    have := infNorm_natCast_mul_le r X
    have : r * infNorm X ≤ r * (n₁ * (ℓ * (N * ((B - 1) * Bχ)))) := Nat.mul_le_mul_left _ hX
    omega
  · refine decodeLSBPoly_natCast_mul_add X _ ?_
    have : r * infNorm X ≤ r * (n₁ * (ℓ * (N * ((B - 1) * Bχ)))) := Nat.mul_le_mul_left _ hX
    omega

/-! ### `FHE.Refresh` -/

/-- **Algorithm** (`FHE.Refresh(c, τ_{s''_j → s_{j-1}}, q_j, q_{j-1})`, [BGV12, §3.4]).
Expand (`Powersof_B`), Switch Moduli (`Scale(·, q, p, r)`), Switch Keys (`SwitchKey(τ, ·)`). -/
noncomputable def refresh {a n₂ : ℕ} (B ℓ B' ℓ' r q p : ℕ)
    (τ : Fin (a * ℓ) → Fin ℓ' → Fin (n₂ + 1) → Rq p N) (c : Fin a → Rq q N) :
    Fin (n₂ + 1) → Rq p N :=
  switchKey (B := B') τ (scaleCt q p r (expand B ℓ c))

/-- **Theorem** (correctness of `FHE.Refresh`, [BGV12, §4.3], Lemmas 2, 8, 9 composed). Let
`c` be a ciphertext under `s'` modulo `q` with noise `e = ⟨c, s'⟩`, and let
`τ = SwitchKeyGen(s'', s₂)` modulo `p` for `s'' = BitDecomp_B(s', q)` (`digitKey`), with key
errors `|e_τ| ≤ B_χ`. Write `K₈ = q·r·N·(a·ℓ)·(B−1)` (Scale) and
`K₉ = (a·ℓ)·ℓ'·N·(B'−1)·B_χ` (SwitchKey). If `2p·‖e‖ + K₈ + 2q·r·K₉ < p·q`, then
`c₃ = FHE.Refresh(c)` decrypts under `(1, s₂)` modulo `p` to the same message and
`2q·‖⟨c₃, (1, s₂)⟩‖ ≤ 2p·‖e‖ + K₈ + 2q·r·K₉`, i.e.
`‖e₃‖ ≤ (p/q)·‖e‖ + η_Scale + η_SwitchKey` as in [BGV12, §4.4]. -/
theorem refresh_spec [Fact (1 < q)] [Fact (1 < p)] {r : ℕ} [Fact (1 < r)] {a n₂ B ℓ B' ℓ' : ℕ}
    (hB0 : 0 < B) (hB : q ≤ B ^ ℓ) (hB0' : 0 < B') (hB' : p ≤ B' ^ ℓ')
    (hqp : (r : ℤ) ∣ (q : ℤ) - p) (s' : Fin a → Rq q N) (s₂ : Secret n₂ p N)
    (A : Fin (a * ℓ) → Fin ℓ' → Fin n₂ → Rq p N) (e : Fin (a * ℓ) → Fin ℓ' → Fin N → ℤ) {Bχ : ℕ}
    (he : ∀ i j l, (e i j l).natAbs ≤ Bχ) (c : Fin a → Rq q N)
    (hsmall : 2 * p * infNorm (c ⬝ᵥ s') + q * r * N * (a * ℓ * (B - 1))
      + 2 * q * (r * (a * ℓ * (ℓ' * (N * ((B' - 1) * Bχ))))) < p * q) :
    decodeLSBPoly r (refresh B ℓ B' ℓ' r q p
        (switchKeyGen r B' ℓ' (fun m => ofIntCoeffs (q := p) (digitKey B ℓ s' m)) s₂ A e) c
          ⬝ᵥ vecCons 1 s₂) = decodeLSBPoly r (c ⬝ᵥ s') ∧
      2 * q * infNorm (refresh B ℓ B' ℓ' r q p
        (switchKeyGen r B' ℓ' (fun m => ofIntCoeffs (q := p) (digitKey B ℓ s' m)) s₂ A e) c
          ⬝ᵥ vecCons 1 s₂)
        ≤ 2 * p * infNorm (c ⬝ᵥ s') + q * r * N * (a * ℓ * (B - 1))
          + 2 * q * (r * (a * ℓ * (ℓ' * (N * ((B' - 1) * Bχ))))) := by
  have hr : 0 < r := by have := (Fact.out : 1 < r); omega
  have : NeZero p := ⟨by have := (Fact.out : 1 < p); omega⟩
  have hq0 : 0 < q := by have := (Fact.out : 1 < q); omega
  set K₉ := a * ℓ * (ℓ' * (N * ((B' - 1) * Bχ)))
  have hexp := expand_dotProduct hB c s'
  have hsc := scaleCt_spec hr hqp (digitKey B ℓ s') (Sb := B - 1) (abs_digitKey_le hB0 ℓ s')
    (expand B ℓ c) (by rw [hexp]; omega)
  rw [hexp] at hsc
  set c₂ := scaleCt q p r (expand B ℓ c)
  have hsk := switchKey_noise (r := r) hB0' hB' (fun m => ofIntCoeffs (q := p) (digitKey B ℓ s' m))
    s₂ A e he c₂
  set E₁ := infNorm (c₂ ⬝ᵥ fun m => ofIntCoeffs (q := p) (digitKey B ℓ s' m))
  have hE₁ : 2 * q * E₁ ≤ 2 * p * infNorm (c ⬝ᵥ s') + q * r * N * (a * ℓ * (B - 1)) := hsc.2
  have hbound : 2 * q * (E₁ + r * K₉) ≤ 2 * p * infNorm (c ⬝ᵥ s')
      + q * r * N * (a * ℓ * (B - 1)) + 2 * q * (r * K₉) := by
    rw [mul_add]; omega
  refine ⟨?_, ?_⟩
  · have hwrap : 2 * (E₁ + r * K₉) < p := by
      have h : q * (2 * (E₁ + r * K₉)) < q * p := by
        calc q * (2 * (E₁ + r * K₉)) = 2 * q * (E₁ + r * K₉) := by ring
          _ < p * q := lt_of_le_of_lt hbound hsmall
          _ = q * p := mul_comm _ _
      exact lt_of_mul_lt_mul_left h (Nat.zero_le _)
    rw [refresh, hsk.2 hwrap, hsc.1]
  · calc 2 * q * infNorm (refresh B ℓ B' ℓ' r q p
          (switchKeyGen r B' ℓ' (fun m => ofIntCoeffs (q := p) (digitKey B ℓ s' m)) s₂ A e) c
            ⬝ᵥ vecCons 1 s₂) ≤ 2 * q * (E₁ + r * K₉) := Nat.mul_le_mul_left _ hsk.1
      _ ≤ _ := hbound

end FheSchemes.GLWE
