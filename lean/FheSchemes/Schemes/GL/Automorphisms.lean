/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.GL.Scheme

/-!
# Rotations, transposes and conjugation ([GL25, §3.6])

Every operation of [GL25, §3.6] besides addition and products applies a ring automorphism
`f` of `R'`: then `f(b) + f(a)·f(s) = f(b + a·s)` (`phase_mapCt`), so `(f(b), f(a))` decrypts
under the key `f(s)`, and key switching `f(s) ↦ s`
(`(f(b), 0) + Switch(f(a), ksk_{f(s)→s})`, [GL25, Eq. (2)]) returns to `s`
(`phase_autSwitchPre`, before the division by `q_o`).

The automorphisms (`mkHom g x y`: coefficients along `g`, `X ↦ x`, `Y ↦ y`):

| operation | map | key `f(s)` | `dec(f m)_{jk}` |
|---|---|---|---|
| row rotation | `X ↦ X^{5^ν}` (`rotRow`) | `s(X^{5^ν})` | `U_{[j+ν]_n, k}` (`dec_rotRow`) |
| column rotation | `Y ↦ Y^{5^ν}` (`rotCol`) | `s` (no switching) | `U_{j, [k+ν]_n}` (`dec_rotCol`) |
| transpose | `X ↔ Y` (`transposeHom`) | `s(Y)` | `U_{kj}` (`dec_transpose`) |
| conjugation | `(I, X, Y) ↦ (−I, X⁻¹, Y⁻¹)` (`conjHom`) | `s(−I, X⁻¹)` | `conj U_{jk}` (`dec_conj`) |
| conjugate transpose | `(I, X, Y) ↦ (−I, Y⁻¹, X⁻¹)` (`conjTransposeHom`) | `s(−I, Y⁻¹)` | `conj U_{kj}` (`dec_conjTranspose`) |
| inter-matrix rotation | `W ↦ W^{γ^ν}` on `S` (`mapS τ`) | `s(X, W^{γ^ν})` | `φ ↦ φ ∘ τ` (`eval_mapS`) |

For conjugate transpose the key is `ψ(s) = s(−I, Y⁻¹)`, the key of matrix multiplication
([GL25, §3.6]: "no additional switching key is required"; `conjTransposeHom_iota`).
-/

set_option linter.unusedSectionVars false

namespace FheSchemes.GL

open TracePairing TwistedRing Finset

variable {S : Type*} [CommRing S] {i : S} {n : ℕ} [NeZero n]

/-! ### Building endomorphisms of `R'` -/

/-- **Definition.** The ring homomorphism `R' → R'` with `S` mapped along `g`, `X ↦ x`,
`Y ↦ y` (for `x^n = y^n = g(i)`). -/
noncomputable def mkHom (g : S →+* RY i n) (x y : RY i n) (hx : x ^ n = g i) (hy : y ^ n = g i) :
    RY i n →+* RY i n :=
  TwistedRing.lift (TwistedRing.lift g x hx) y (by simp [hy])

@[simp] lemma mkHom_iota (g : S →+* RY i n) (x y : RY i n) (hx : x ^ n = g i) (hy : y ^ n = g i)
    (r : RX i n) : mkHom g x y hx hy (ι r) = TwistedRing.lift g x hx r := by
  simp [mkHom]

@[simp] lemma mkHom_Y (g : S →+* RY i n) (x y : RY i n) (hx : x ^ n = g i) (hy : y ^ n = g i) :
    mkHom g x y hx hy X' = y := by
  simp [mkHom]

@[simp] lemma mkHom_X (g : S →+* RY i n) (x y : RY i n) (hx : x ^ n = g i) (hy : y ^ n = g i) :
    mkHom g x y hx hy (ι X') = x := by
  simp [mkHom]

@[simp] lemma mkHom_S (g : S →+* RY i n) (x y : RY i n) (hx : x ^ n = g i) (hy : y ^ n = g i)
    (a : S) : mkHom g x y hx hy (ιS a) = g a := by
  simp [mkHom, ιS]

variable {K : Type*} [Field K]

/-- **Lemma.** Evaluating `mkHom g x y m` at `(x₀, z₀)` is evaluating `m` at
`(x(x₀, z₀), y(x₀, z₀))` along `eval ∘ g`. -/
lemma eval_mkHom (φ : S →+* K) {x₀ z₀ : K} (hx₀ : x₀ ^ n = φ i) (hz₀ : z₀ ^ n = φ i)
    (g : S →+* RY i n) (x y : RY i n) (hx : x ^ n = g i) (hy : y ^ n = g i) (m : RY i n) :
    eval φ x₀ z₀ hx₀ hz₀ (mkHom g x y hx hy m)
      = eval ((eval φ x₀ z₀ hx₀ hz₀).comp g) (eval φ x₀ z₀ hx₀ hz₀ x)
          (eval φ x₀ z₀ hx₀ hz₀ y) (by rw [← map_pow, hx]; rfl) (by rw [← map_pow, hy]; rfl) m := by
  have := congrArg (fun f => f m) (TwistedRing.ringHom_ext'
    (f := (eval φ x₀ z₀ hx₀ hz₀).comp (mkHom g x y hx hy))
    (g := eval ((eval φ x₀ z₀ hx₀ hz₀).comp g) (eval φ x₀ z₀ hx₀ hz₀ x)
          (eval φ x₀ z₀ hx₀ hz₀ y) (by rw [← map_pow, hx]; rfl) (by rw [← map_pow, hy]; rfl))
    (fun r => by
      have := congrArg (fun f => f r) (TwistedRing.ringHom_ext'
        (f := ((eval φ x₀ z₀ hx₀ hz₀).comp (mkHom g x y hx hy)).comp ι)
        (g := TwistedRing.lift ((eval φ x₀ z₀ hx₀ hz₀).comp g) (eval φ x₀ z₀ hx₀ hz₀ x)
          (by rw [← map_pow, hx]; rfl))
        (fun a => by simp [mkHom]) (by simp [mkHom]))
      simpa [eval] using this)
    (by simp [eval]))
  simpa using this

/-! ### Decryption under automorphisms -/

/-- **Definition.** `f` applied to both components. -/
def mapCt (f : RY i n →+* RY i n) (ct : Ct i n) : Ct i n := ⟨f ct.b, f ct.a⟩

/-- **Theorem** ([GL25, §3.6]). `f(b) + f(a)·f(s) = f(b + a·s)`: `(f(b), f(a))` decrypts
under the key `f(s)`. -/
theorem phase_mapCt (f : RY i n →+* RY i n) (s : RX i n) (ct : Ct i n) :
    (mapCt f ct).b + (mapCt f ct).a * f (ι s) = f (phase s ct) := by
  simp [mapCt, phase]

variable {d : ℕ}

/-- **Algorithm** (key switching after an automorphism, [GL25, §2.3 Eq. (2), §3.6], before the
division by `q_o`). `(q_o·f(b), 0) + f(a) ⊙ ksk_{f(s)→s}`. -/
noncomputable def autSwitchPre (qo : ℕ) (f : RY i n →+* RY i n) (h : RY i n → Fin d → RY i n)
    (ks : Fin d → Ct i n) (ct : Ct i n) : Ct i n :=
  addCt ⟨(qo : RY i n) * f ct.b, 0⟩ (outer (h (f ct.a)) ks)

/-- **Theorem** ([GL25, §3.6]). With `ksk = RLWE'_s(q_o·f(s))`, the switched ciphertext
decrypts to `q_o·f(b + a·s) + Σ_j h(f(a))_j e_j` under `s`. -/
theorem phase_autSwitchPre (qo : ℕ) (f : RY i n →+* RY i n) (s : RX i n) (g : Fin d → RY i n)
    (h : RY i n → Fin d → RY i n) (hg : ∀ a, ∑ j, h a j * g j = a) (ks : Fin d → Ct i n)
    (e : Fin d → RY i n) (hks : ∀ j, phase s (ks j) = g j * ((qo : RY i n) * f (ι s)) + e j)
    (ct : Ct i n) :
    phase s (autSwitchPre qo f h ks ct) = (qo : RY i n) * f (phase s ct) + ∑ j, h (f ct.a) j * e j := by
  rw [autSwitchPre, phase_addCt, phase_outer s g _ _ (hg _) _ ks e hks, ← phase_mapCt f s ct]
  simp only [phase, mapCt]
  ring

/-! ### The automorphisms -/

variable (hi : i * i = -1)

include hi in
lemma i_pow_five_pow (ν : ℕ) : i ^ (5 ^ ν) = i := by
  have h4 : i ^ 4 = 1 := by
    have : i ^ 4 = (i * i) * (i * i) := by ring
    rw [this, hi]; ring
  rw [five_pow_eq ν, pow_add, pow_one, pow_mul, h4, one_pow, mul_one]

/-- `X^{5^ν}` satisfies `(X^{5^ν})^n = i`. -/
lemma pow_five_pow_pow (ν : ℕ) {x : RY i n} {c : RY i n} (hx : x ^ n = c) (hc : c ^ 4 = 1) :
    (x ^ (5 ^ ν)) ^ n = c := by
  rw [← pow_mul, mul_comm, pow_mul, hx, five_pow_eq ν, pow_add, pow_one, pow_mul, hc, one_pow,
    mul_one]

include hi in
lemma iotaS_i_pow_four : (ιS i : RY i n) ^ 4 = 1 := by
  rw [← map_pow, ← map_pow, show i ^ 4 = (i * i) * (i * i) by ring, hi]; simp

lemma X_pow_n : (ι X' : RY i n) ^ n = ιS i := by
  rw [← map_pow, root_pow]

lemma Y_pow_n : (X' : RY i n) ^ n = ιS i := root_pow

/-- **Definition** (row rotation, [GL25, §3.6]). `X ↦ X^{5^ν}`. -/
noncomputable def rotRow (ν : ℕ) : RY i n →+* RY i n :=
  mkHom (ι.comp (AdjoinRoot.of _)) ((ι X') ^ (5 ^ ν)) X'
    (pow_five_pow_pow ν X_pow_n (iotaS_i_pow_four hi)) Y_pow_n

/-- **Definition** (column rotation, [GL25, §3.6]). `Y ↦ Y^{5^ν}`. -/
noncomputable def rotCol (ν : ℕ) : RY i n →+* RY i n :=
  mkHom (ι.comp (AdjoinRoot.of _)) (ι X') (X' ^ (5 ^ ν)) X_pow_n
    (pow_five_pow_pow ν Y_pow_n (iotaS_i_pow_four hi))

/-- **Definition** (transpose, [GL25, §3.6]). `(X, Y) ↦ (Y, X)`. -/
noncomputable def transposeHom : RY i n →+* RY i n :=
  mkHom (ι.comp (AdjoinRoot.of _)) X' (ι X') Y_pow_n X_pow_n

/-- Column rotation fixes the key: "column rotation does not require key switching, as the
secret key has no `Y`-component" ([GL25, §3.6]). -/
lemma rotCol_iota (ν : ℕ) (s : RX i n) : rotCol hi ν (ι s) = ι s := by
  rw [rotCol, mkHom_iota]
  have := congrArg (fun f => f s) (TwistedRing.ringHom_ext'
    (f := TwistedRing.lift (ι.comp (AdjoinRoot.of _)) (ι X') X_pow_n) (g := ι)
    (fun a => by simp) (by simp))
  simpa using this

/-- **Theorem** ([GL25, §3.6], column rotation). `(b(X, Y^{5^ν}), a(X, Y^{5^ν}))` decrypts to
`u(X, Y^{5^ν})` under the same key `s`. -/
theorem phase_rotCol (ν : ℕ) (s : RX i n) (ct : Ct i n) :
    phase s (mapCt (rotCol hi ν) ct) = rotCol hi ν (phase s ct) := by
  rw [← phase_mapCt, rotCol_iota, phase]

variable {σ : S →+* S} (hσ : σ i = -i)

/-- `X⁻¹ = −i·X^{n−1}` in `R`. -/
noncomputable def xInvR : RX i n := AdjoinRoot.of _ (-i) * X' ^ (n - 1)

/-- `X⁻¹ = −i·X^{n−1}` in `R'`. -/
noncomputable def xInv : RY i n := ι xInvR

include hi in
lemma xInvR_pow : (xInvR : RX i n) ^ n = AdjoinRoot.of _ (-i) := by
  have hn : n = (n - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne n))).symm
  have h0 : (X' : RX i n) * xInvR = 1 := by
    rw [xInvR, mul_left_comm, ← pow_succ', ← hn, root_pow, ← map_mul,
      show -i * i = 1 by rw [neg_mul, hi, neg_neg], map_one]
  have h1 : (X' : RX i n) ^ n * xInvR ^ n = 1 := by rw [← mul_pow, h0, one_pow]
  rw [root_pow] at h1
  have h2 : (AdjoinRoot.of (twistPoly S i n) (-i)) * AdjoinRoot.of _ i = 1 := by
    rw [← map_mul, show -i * i = 1 by rw [neg_mul, hi, neg_neg], map_one]
  calc (xInvR : RX i n) ^ n = (AdjoinRoot.of _ (-i) * AdjoinRoot.of _ i) * xInvR ^ n := by
        rw [h2, one_mul]
    _ = AdjoinRoot.of _ (-i) * (AdjoinRoot.of _ i * xInvR ^ n) := by ring
    _ = AdjoinRoot.of _ (-i) := by rw [h1, mul_one]

include hi in
lemma xInv_pow : (xInv : RY i n) ^ n = ιS (-i) := by
  show (ι xInvR : RY i n) ^ n = _
  rw [← map_pow, xInvR_pow hi]

/-- **Definition** (conjugation, [GL25, §3.6]). `(I, X, Y) ↦ (I⁻¹, X⁻¹, Y⁻¹)`. -/
noncomputable def conjHom : RY i n →+* RY i n :=
  mkHom ((ι.comp (AdjoinRoot.of _)).comp σ) xInv yInv (by rw [xInv_pow hi]; simp [hσ, ιS])
    (by rw [yInv_pow hi]; simp [hσ])

/-- **Definition** (conjugate transpose, [GL25, §3.6]). `(I, X, Y) ↦ (I⁻¹, Y⁻¹, X⁻¹)`. -/
noncomputable def conjTransposeHom : RY i n →+* RY i n :=
  mkHom ((ι.comp (AdjoinRoot.of _)).comp σ) yInv xInv (by rw [yInv_pow hi]; simp [hσ])
    (by rw [xInv_pow hi]; simp [hσ, ιS])

/-- The key after conjugate transpose is `ψ(s) = s(−I, Y⁻¹)`, the key `s(Y⁻¹, W⁻¹)` of matrix
multiplication ([GL25, §3.6]). -/
lemma conjTransposeHom_iota (s : RX i n) : conjTransposeHom hi hσ (ι s) = psi σ hi hσ s := by
  rw [conjTransposeHom, mkHom_iota]
  rfl

/-- **Definition** (inter-matrix rotation, [GL25, §3.6]). An endomorphism `τ` of `S` with
`τ(i) = i` (`W ↦ W^{γ^ν}` for `S = ℤ[i][W]/Φ_p(W)`), applied to all coefficients. -/
noncomputable def mapS (τ : S →+* S) (hτ : τ i = i) : RY i n →+* RY i n :=
  mkHom ((ι.comp (AdjoinRoot.of _)).comp τ) (ι X') X' (by rw [X_pow_n]; simp [hτ])
    (by rw [Y_pow_n]; simp [hτ])

/-! ### Matrix semantics -/

section Semantics

variable {m : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ (4 * 2 ^ m)) {φ : S →+* K}
  (hφi : φ i = ζ ^ (2 ^ m))

omit [Field K] in
lemma iotaS_eval {n' : ℕ} [NeZero n'] {K' : Type*} [Field K'] (φ : S →+* K') {x₀ z₀ : K'}
    (hx₀ : x₀ ^ n' = φ i) (hz₀ : z₀ ^ n' = φ i) (a : S) :
    eval φ x₀ z₀ hx₀ hz₀ (ιS a : RY i n') = φ a := by
  simp [eval, ιS]

lemma eval_X {x₀ z₀ : K} (hx₀ : x₀ ^ n = φ i) (hz₀ : z₀ ^ n = φ i) :
    eval φ x₀ z₀ hx₀ hz₀ (ι X' : RY i n) = x₀ := by simp [eval]

lemma eval_Y {x₀ z₀ : K} (hx₀ : x₀ ^ n = φ i) (hz₀ : z₀ ^ n = φ i) :
    eval φ x₀ z₀ hx₀ hz₀ (X' : RY i n) = z₀ := by simp [eval]

lemma eval_comp_of {x₀ z₀ : K} (hx₀ : x₀ ^ n = φ i) (hz₀ : z₀ ^ n = φ i) :
    (eval φ x₀ z₀ hx₀ hz₀).comp (ι.comp (AdjoinRoot.of (twistPoly S i n))) = φ := by
  ext a; simp [eval]

include hζ in
/-- `ζ_j^{5^ν} = ζ_{[j+ν]_n}` ([GL25, §3.6]: "the evaluation of `u(X^{5^ν}, Y, W)` at
`(ζ_j, ζ_k, η_ℓ)` is `u(ζ_{[j+ν]_n}, ζ_k, η_ℓ)`"). -/
lemma zeta_rot (j ν : ℕ) : (ζ ^ (5 ^ j)) ^ (5 ^ ν) = ζ ^ (5 ^ ((j + ν) % 2 ^ m)) := by
  have hmod : ∀ a : ℕ, ζ ^ a = ζ ^ (a % (4 * 2 ^ m)) := fun a => by
    conv_lhs => rw [← Nat.div_add_mod a (4 * 2 ^ m), pow_add, pow_mul, hζ.pow_eq_one, one_pow,
      one_mul]
  rw [← pow_mul, ← pow_add, hmod, hmod (5 ^ ((j + ν) % 2 ^ m))]
  congr 1
  have h5 : (5 : ZMod (2 ^ (m + 2))) ^ (j + ν) = 5 ^ ((j + ν) % 2 ^ m) := by
    rw [← ZMod.orderOf_five m, pow_mod_orderOf]
  have := (ZMod.natCast_eq_natCast_iff' (5 ^ (j + ν)) (5 ^ ((j + ν) % 2 ^ m)) (2 ^ (m + 2))).1
    (by push_cast; exact h5)
  rwa [show 4 * 2 ^ m = 2 ^ (m + 2) by ring]

include hζ hφi in
/-- **Theorem** ([GL25, §3.6], row rotation). `u(X^{5^ν}, Y)` encodes `U` with rows shifted:
`(u(X^{5^ν}, Y))(ζ_j, ζ_k) = u(ζ_{[j+ν]_n}, ζ_k)`. -/
theorem eval_rotRow (ν : ℕ) (j k : Fin (2 ^ m)) (u : RY i (2 ^ m)) :
    eval φ (ζ ^ (5 ^ (j : ℕ))) (ζ ^ (5 ^ (k : ℕ))) (zetaK_pow_n hζ hφi j) (zetaK_pow_n hζ hφi k)
        (rotRow hi ν u)
      = eval φ (ζ ^ (5 ^ (((j : ℕ) + ν) % 2 ^ m))) (ζ ^ (5 ^ (k : ℕ)))
          (zetaK_pow_n hζ hφi ⟨_, Nat.mod_lt _ (by positivity)⟩) (zetaK_pow_n hζ hφi k) u := by
  rw [rotRow, eval_mkHom]
  refine DFunLike.congr_fun (eval_congr (eval_comp_of _ _) ?_ (eval_Y _ _) _ _ _ _) u
  rw [map_pow, eval_X, zeta_rot hζ]

include hζ hφi in
/-- **Theorem** ([GL25, §3.6], column rotation). `u(X, Y^{5^ν})(ζ_j, ζ_k) = u(ζ_j, ζ_{[k+ν]_n})`. -/
theorem eval_rotCol (ν : ℕ) (j k : Fin (2 ^ m)) (u : RY i (2 ^ m)) :
    eval φ (ζ ^ (5 ^ (j : ℕ))) (ζ ^ (5 ^ (k : ℕ))) (zetaK_pow_n hζ hφi j) (zetaK_pow_n hζ hφi k)
        (rotCol hi ν u)
      = eval φ (ζ ^ (5 ^ (j : ℕ))) (ζ ^ (5 ^ (((k : ℕ) + ν) % 2 ^ m)))
          (zetaK_pow_n hζ hφi j) (zetaK_pow_n hζ hφi ⟨_, Nat.mod_lt _ (by positivity)⟩) u := by
  rw [rotCol, eval_mkHom]
  refine DFunLike.congr_fun (eval_congr (eval_comp_of _ _) (eval_X _ _) ?_ _ _ _ _) u
  rw [map_pow, eval_Y, zeta_rot hζ]

/-- **Theorem** ([GL25, §3.6], transpose). `u(Y, X)(x₀, z₀) = u(z₀, x₀)`. -/
theorem eval_transpose {x₀ z₀ : K} (hx₀ : x₀ ^ n = φ i) (hz₀ : z₀ ^ n = φ i) (u : RY i n) :
    eval φ x₀ z₀ hx₀ hz₀ (transposeHom u) = eval φ z₀ x₀ hz₀ hx₀ u := by
  rw [transposeHom, eval_mkHom]
  exact DFunLike.congr_fun (eval_congr (eval_comp_of _ _) (eval_Y _ _) (eval_X _ _) _ _ _ _) u

include hi in
lemma eval_yInv {x₀ z₀ : K} (hx₀ : x₀ ^ n = φ i) (hz₀ : z₀ ^ n = φ i) :
    eval φ x₀ z₀ hx₀ hz₀ (yInv : RY i n) = z₀⁻¹ := by
  have hz0 : z₀ ≠ 0 := fun h => by
    rw [h, zero_pow (NeZero.ne n)] at hz₀; exact phi_i_ne_zero hi φ hz₀.symm
  have h1 : φ i * φ i = -1 := by rw [← map_mul, hi, map_neg, map_one]
  have hzn : z₀ ^ n * z₀⁻¹ = z₀ ^ (n - 1) := by
    have hn : n = (n - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne n))).symm
    conv_lhs => rw [hn, pow_succ, mul_assoc, mul_inv_cancel₀ hz0, mul_one]
  simp only [yInv, map_mul, map_pow, iotaS_eval, eval_Y, map_neg]
  rw [← hzn, hz₀]
  linear_combination (-z₀⁻¹) * h1

include hi in
lemma eval_xInv {x₀ z₀ : K} (hx₀ : x₀ ^ n = φ i) (hz₀ : z₀ ^ n = φ i) :
    eval φ x₀ z₀ hx₀ hz₀ (xInv : RY i n) = x₀⁻¹ := by
  have hx0 : x₀ ≠ 0 := fun h => by
    rw [h, zero_pow (NeZero.ne n)] at hx₀; exact phi_i_ne_zero hi φ hx₀.symm
  have h1 : φ i * φ i = -1 := by rw [← map_mul, hi, map_neg, map_one]
  have hxn : x₀ ^ n * x₀⁻¹ = x₀ ^ (n - 1) := by
    have hn : n = (n - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne n))).symm
    conv_lhs => rw [hn, pow_succ, mul_assoc, mul_inv_cancel₀ hx0, mul_one]
  show eval φ x₀ z₀ hx₀ hz₀ (ι (AdjoinRoot.of _ (-i) * X' ^ (n - 1))) = x₀⁻¹
  simp only [eval, TwistedRing.lift_of, map_mul, map_pow, lift_root, map_neg]
  rw [← hxn, hx₀]
  linear_combination (-x₀⁻¹) * h1

include hi hσ in
/-- **Theorem** ([GL25, §3.6], conjugation). `u(I⁻¹, X⁻¹, Y⁻¹)(x₀, z₀) = u^{φσ}(x₀⁻¹, z₀⁻¹)`. -/
theorem eval_conjHom {x₀ z₀ : K} (hx₀ : x₀ ^ n = φ i) (hz₀ : z₀ ^ n = φ i) (u : RY i n) :
    eval φ x₀ z₀ hx₀ hz₀ (conjHom hi hσ u)
      = eval (φ.comp σ) x₀⁻¹ z₀⁻¹ (inv_pow_eq hi hσ φ hx₀) (inv_pow_eq hi hσ φ hz₀) u := by
  rw [conjHom, eval_mkHom]
  refine DFunLike.congr_fun (eval_congr ?_ (eval_xInv hi _ _) (eval_yInv hi _ _) _ _ _ _) u
  rw [← RingHom.comp_assoc, eval_comp_of]

include hi hσ in
/-- **Theorem** ([GL25, §3.6], conjugate transpose).
`u(I⁻¹, Y⁻¹, X⁻¹)(x₀, z₀) = u^{φσ}(z₀⁻¹, x₀⁻¹)`. -/
theorem eval_conjTransposeHom {x₀ z₀ : K} (hx₀ : x₀ ^ n = φ i) (hz₀ : z₀ ^ n = φ i) (u : RY i n) :
    eval φ x₀ z₀ hx₀ hz₀ (conjTransposeHom hi hσ u)
      = eval (φ.comp σ) z₀⁻¹ x₀⁻¹ (inv_pow_eq hi hσ φ hz₀) (inv_pow_eq hi hσ φ hx₀) u := by
  rw [conjTransposeHom, eval_mkHom]
  refine DFunLike.congr_fun (eval_congr ?_ (eval_yInv hi _ _) (eval_xInv hi _ _) _ _ _ _) u
  rw [← RingHom.comp_assoc, eval_comp_of]

/-- **Theorem** ([GL25, §3.6], inter-matrix rotation). `u(X, Y, W^{γ^ν})` evaluated along `φ`
is `u` evaluated along `φ ∘ τ` (for `S = ℤ[i][W]/Φ_p`, `W ↦ η_ℓ^{γ^ν} = η_{ℓ+ν}`). -/
theorem eval_mapS (τ : S →+* S) (hτ : τ i = i) {x₀ z₀ : K} (hx₀ : x₀ ^ n = φ i)
    (hz₀ : z₀ ^ n = φ i) (u : RY i n) :
    eval φ x₀ z₀ hx₀ hz₀ (mapS τ hτ u)
      = eval (φ.comp τ) x₀ z₀ (by rw [hx₀]; simp [hτ]) (by rw [hz₀]; simp [hτ]) u := by
  rw [mapS, eval_mkHom]
  refine DFunLike.congr_fun (eval_congr ?_ (eval_X _ _) (eval_Y _ _) _ _ _ _) u
  rw [← RingHom.comp_assoc, eval_comp_of]

end Semantics

/-! ### Complex matrices -/

section Complex

variable {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (4 * 2 ^ m)) {φ : S →+* ℂ}
  (hφi : φ i = ζ ^ (2 ^ m)) (hconj : φ.comp σ = (starRingEnd ℂ).comp φ)

/-- **Theorem** ([GL25, §3.6], transpose). `u(Y, X)` encodes `Uᵀ`. -/
theorem dec_transpose (u : RY i (2 ^ m)) (j k : Fin (2 ^ m)) :
    dec hζ hφi (transposeHom u) j k = dec hζ hφi u k j :=
  eval_transpose _ _ u

include hconj in
/-- **Theorem** ([GL25, §3.6], conjugation). `u(I⁻¹, X⁻¹, Y⁻¹)` encodes `Ū`. -/
theorem dec_conj (u : RY i (2 ^ m)) (j k : Fin (2 ^ m)) :
    dec hζ hφi (conjHom hi hσ u) j k = (starRingEnd ℂ) (dec hζ hφi u j k) := by
  rw [dec, eval_conjHom, dec, comp_eval]
  exact DFunLike.congr_fun (eval_congr hconj (conj_zeta hζ j).symm (conj_zeta hζ k).symm _ _ _ _) u

include hconj in
/-- **Theorem** ([GL25, §3.6], conjugate transpose). `u(I⁻¹, Y⁻¹, X⁻¹)` encodes `U*`. -/
theorem dec_conjTranspose (u : RY i (2 ^ m)) (j k : Fin (2 ^ m)) :
    dec hζ hφi (conjTransposeHom hi hσ u) j k = (starRingEnd ℂ) (dec hζ hφi u k j) := by
  rw [dec, eval_conjTransposeHom, dec, comp_eval]
  exact DFunLike.congr_fun (eval_congr hconj (conj_zeta hζ k).symm (conj_zeta hζ j).symm _ _ _ _) u

/-- **Theorem** ([GL25, §3.6], row rotation). `u(X^{5^ν}, Y)` encodes `U` with rows shifted by
`ν`: `dec(u(X^{5^ν}))_{jk} = U_{[j+ν]_n, k}`. -/
theorem dec_rotRow (ν : ℕ) (u : RY i (2 ^ m)) (j k : Fin (2 ^ m)) :
    dec hζ hφi (rotRow hi ν u) j k
      = dec hζ hφi u ⟨((j : ℕ) + ν) % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ k :=
  eval_rotRow hi hζ hφi ν j k u

/-- **Theorem** ([GL25, §3.6], column rotation). `dec(u(X, Y^{5^ν}))_{jk} = U_{j, [k+ν]_n}`. -/
theorem dec_rotCol (ν : ℕ) (u : RY i (2 ^ m)) (j k : Fin (2 ^ m)) :
    dec hζ hφi (rotCol hi ν u) j k
      = dec hζ hφi u j ⟨((k : ℕ) + ν) % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ :=
  eval_rotCol hi hζ hφi ν j k u

end Complex

end FheSchemes.GL
