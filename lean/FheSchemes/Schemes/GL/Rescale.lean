/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.GL.Automorphisms
import FheSchemes.Schemes.GL.BaseRing
import FheSchemes.Common.AdjoinRootCoeff
import FheSchemes.Lattice.Bootstrapping.RoundDown

/-!
# Rescaling by `q_o` after key switching ([GL25, §2.3, §3.5, §3.6])

[GL25, §2.3]: "we temporarily increase the modulus to `q·q_o` … and scale down the ciphertext
after the outer product":

  `(1/q_o)·ct_s(a s' q_o) = (⌊b'/q_o⌉, ⌊a'/q_o⌉) = ct_s(a s') mod q`,

"reduc[ing] the noise approximately by `1/q_o`".

**Generic form.** Ciphertexts live in the exact ring `R'` (over `S = ℤ[i]` or
`ℤ[i][W]/Φ_p`), and "mod `Q`" is an explicit multiple `Q·K`. A rounding is any pair `(F, G)` with
`q_o·F(x) + G(x) = x` (`G` = rounding residue). `rescaleCt F (b, a) = (F b, F a)`.

* `phase_rescaleCt`: if `b + a s = q_o·M + E + q q_o·K`, then
  `q_o·(Decrypt(rescaleCt F ct) − M − q·K) = E − G(b) − G(a)·s`: the new noise is
  `(E − G(b) − G(a)s)/q_o`.
* `phase_relin` ([GL25, §3.5]) and `phase_autSwitch` ([GL25, §2.3 Eq. (2), §3.6]): the full
  key-switching procedures (`relinPre` / `autSwitchPre` followed by `rescaleCt`) with keys
  `RLWE'_s(q_o·s') ∈ R'_{q q_o}`.

**Concrete rounding.** On `ℤ[i]`, `roundG q_o a = ⌊Re a/q_o⌉ + ⌊Im a/q_o⌉·i` (`roundDivInt`) with
residue `remG`, `2|Re|, 2|Im| ≤ q_o` (`smallG_remG`). `AdjoinRootCoeff.mapCoeff` lifts it to
`S_p = ℤ[i][W]/Φ_p`, `R = S_p[X]/(Xⁿ − i)` and `R' = R[Y]/(Yⁿ − i)` coefficientwise
(`roundY`, `remY`, `roundY_decomp`), and every nested Gaussian-integer coefficient of the residue
is at most `q_o/2` in real and imaginary part (`smallY_remY`).
-/

set_option linter.unusedSectionVars false

namespace FheSchemes.GL

open TracePairing Finset

/-! ### Generic rescaling -/

section Generic

variable {S : Type*} [CommRing S] {i : S} {n : ℕ} [NeZero n] {σ : S →+* S}
  (hi : i * i = -1) (hσ : σ i = -i)

/-- **Algorithm** (rescaling, [GL25, §2.3]). `(b, a) ↦ (F b, F a)` for a rounding
`F ≈ ·/q_o`. -/
def rescaleCt (F : RY i n → RY i n) (ct : Ct i n) : Ct i n := ⟨F ct.b, F ct.a⟩

/-- **Theorem** ([GL25, §2.3]). If `q_o·F + G = id` and `b + a s = q_o·M + E + q q_o·K`, then
`q_o·(Decrypt(rescaleCt F ct) − M − q·K) = E − G(b) − G(a)·s`. -/
theorem phase_rescaleCt (qo q : ℕ) (F G : RY i n → RY i n)
    (hFG : ∀ x, (qo : RY i n) * F x + G x = x) (s : RX i n) (ct : Ct i n) {M E K : RY i n}
    (h : phase s ct = (qo : RY i n) * M + E + ((q * qo : ℕ) : RY i n) * K) :
    (qo : RY i n) * (phase s (rescaleCt F ct) - M - (q : RY i n) * K)
      = E - G ct.b - G ct.a * ι s := by
  have hb := hFG ct.b
  have ha := hFG ct.a
  simp only [phase, rescaleCt] at h ⊢
  push_cast at h
  linear_combination hb + ι s * ha + h

variable {d : ℕ}

/-- **Algorithm** (relinearization for matrix multiplication, [GL25, §3.5]):
`relinPre` followed by the division by `q_o`. -/
noncomputable def relin (qo : ℕ) (F : RY i n → RY i n) (h : RY i n → Fin d → RY i n)
    (ks₁ ks₂ : Fin d → Ct i n) (D : Ct4 i n) : Ct i n :=
  rescaleCt F (relinPre qo h ks₁ ks₂ D)

/-- **Theorem** ([GL25, §3.5]). With keys `ksk₁ = RLWE'_s(q_o·s(−I, Y⁻¹))`,
`ksk₂ = RLWE'_s(q_o·s·s(−I, Y⁻¹))` modulo `q q_o`, the relinearized ciphertext of
`ct(u) ⊗ ct(v)` decrypts modulo `q` to `Decrypt(ct(u) ⊗ ct(v))` plus `E'/q_o`, where
`E' = Σ_j h(d₁)_j e₁_j + Σ_j h(d₃)_j e₂_j − G(b) − G(a)·s`. -/
theorem phase_relin (qo q : ℕ) (F G : RY i n → RY i n)
    (hFG : ∀ x, (qo : RY i n) * F x + G x = x) (s : RX i n) (g : Fin d → RY i n)
    (h : RY i n → Fin d → RY i n) (hg : ∀ a, ∑ j, h a j * g j = a) (ks₁ ks₂ : Fin d → Ct i n)
    (e₁ e₂ k₁ k₂ : Fin d → RY i n)
    (hk₁ : ∀ j, phase s (ks₁ j)
      = g j * ((qo : RY i n) * psi σ hi hσ s) + e₁ j + ((q * qo : ℕ) : RY i n) * k₁ j)
    (hk₂ : ∀ j, phase s (ks₂ j)
      = g j * ((qo : RY i n) * (ι s * psi σ hi hσ s)) + e₂ j + ((q * qo : ℕ) : RY i n) * k₂ j)
    (D : Ct4 i n) :
    let ct := relinPre qo h ks₁ ks₂ D
    (qo : RY i n) * (phase s (relin qo F h ks₁ ks₂ D) - phase4 hi hσ s D
        - (q : RY i n) * (∑ j, h D.d1 j * k₁ j + ∑ j, h D.d3 j * k₂ j))
      = ∑ j, h D.d1 j * e₁ j + ∑ j, h D.d3 j * e₂ j - G ct.b - G ct.a * ι s := by
  intro ct
  have hpre := phase_relinPre hi hσ qo s g h hg ks₁ ks₂ (fun j => e₁ j + _ * k₁ j)
    (fun j => e₂ j + _ * k₂ j) (fun j => by rw [hk₁, add_assoc])
    (fun j => by rw [hk₂, add_assoc]) D
  refine phase_rescaleCt qo q F G hFG s ct ?_
  rw [hpre]
  simp only [mul_add, sum_add_distrib, mul_sum]
  push_cast
  simp only [mul_left_comm _ ((q : RY i n) * (qo : RY i n))]
  ring

/-- **Algorithm** (key switching after an automorphism `f`, [GL25, §2.3 Eq. (2), §3.6]):
`(f(b), 0) + Switch(f(a), ksk_{f(s)→s})`, i.e. `autSwitchPre` followed by the division by
`q_o`. -/
noncomputable def autSwitch (qo : ℕ) (F : RY i n → RY i n) (f : RY i n →+* RY i n)
    (h : RY i n → Fin d → RY i n) (ks : Fin d → Ct i n) (ct : Ct i n) : Ct i n :=
  rescaleCt F (autSwitchPre qo f h ks ct)

/-- **Theorem** ([GL25, §2.3 Eq. (2), §3.6]). With `ksk = RLWE'_s(q_o·f(s))` modulo `q q_o`, the
switched ciphertext decrypts modulo `q` to `f(Decrypt(ct))` plus `E'/q_o`, where
`E' = Σ_j h(f(a))_j e_j − G(b'') − G(a'')·s`. -/
theorem phase_autSwitch (qo q : ℕ) (F G : RY i n → RY i n)
    (hFG : ∀ x, (qo : RY i n) * F x + G x = x) (f : RY i n →+* RY i n) (s : RX i n)
    (g : Fin d → RY i n) (h : RY i n → Fin d → RY i n) (hg : ∀ a, ∑ j, h a j * g j = a)
    (ks : Fin d → Ct i n) (e k : Fin d → RY i n)
    (hks : ∀ j, phase s (ks j) = g j * ((qo : RY i n) * f (ι s)) + e j
      + ((q * qo : ℕ) : RY i n) * k j)
    (ct : Ct i n) :
    let ct' := autSwitchPre qo f h ks ct
    (qo : RY i n) * (phase s (autSwitch qo F f h ks ct) - f (phase s ct)
        - (q : RY i n) * ∑ j, h (f ct.a) j * k j)
      = ∑ j, h (f ct.a) j * e j - G ct'.b - G ct'.a * ι s := by
  intro ct'
  have hpre := phase_autSwitchPre qo f s g h hg ks (fun j => e j + _ * k j)
    (fun j => by rw [hks, add_assoc]) ct
  refine phase_rescaleCt qo q F G hFG s ct' ?_
  rw [hpre]
  simp only [mul_add, sum_add_distrib, mul_sum]
  push_cast
  simp only [mul_left_comm _ ((q : RY i n) * (qo : RY i n))]
  ring

end Generic

/-! ### Rounding on `ℤ[i]` and its coefficientwise lifts -/

section Concrete

open Polynomial GaussianInt AdjoinRootCoeff

/-- **Algorithm** (`⌊a/q_o⌉` on `ℤ[i]`, componentwise). -/
def roundG (qo : ℕ) (a : GaussianInt) : GaussianInt :=
  ⟨roundDivInt qo a.re, roundDivInt qo a.im⟩

/-- The rounding residue `a − q_o·⌊a/q_o⌉`. -/
def remG (qo : ℕ) (a : GaussianInt) : GaussianInt := a - (qo : GaussianInt) * roundG qo a

lemma roundG_decomp (qo : ℕ) (a : GaussianInt) :
    (qo : GaussianInt) * roundG qo a + remG qo a = a := by
  rw [remG]; ring

/-- `2|z − a·⌊z/a⌉| ≤ a`. -/
lemma two_mul_abs_sub_roundDivInt_le {a : ℕ} (ha : 0 < a) (z : ℤ) :
    2 * |z - a * roundDivInt a z| ≤ a := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have h := abs_sub_round ((z : ℚ) / a)
  have : ((z - a * roundDivInt a z : ℤ) : ℚ) = a * ((z : ℚ) / a - round ((z : ℚ) / a)) := by
    rw [roundDivInt]; push_cast; field_simp
  have h2 : 2 * |((z - a * roundDivInt a z : ℤ) : ℚ)| ≤ a := by
    rw [this, abs_mul, abs_of_pos ha']
    nlinarith
  exact_mod_cast h2

/-- Both parts of a Gaussian integer are at most `B/2` in absolute value. -/
def SmallG (B : ℕ) (a : GaussianInt) : Prop := 2 * |a.re| ≤ B ∧ 2 * |a.im| ≤ B

lemma smallG_remG {qo : ℕ} (hqo : 0 < qo) (a : GaussianInt) : SmallG qo (remG qo a) := by
  refine ⟨?_, ?_⟩
  · have : (remG qo a).re = a.re - qo * roundDivInt qo a.re := by
      simp [remG, roundG]
    rw [this]; exact two_mul_abs_sub_roundDivInt_le hqo _
  · have : (remG qo a).im = a.im - qo * roundDivInt qo a.im := by
      simp [remG, roundG]
    rw [this]; exact two_mul_abs_sub_roundDivInt_le hqo _

variable {p : ℕ} [NeZero p] {n : ℕ} [NeZero n]

lemma baseRing_monic (p : ℕ) : (map (Int.castRingHom GaussianInt) (cyclotomic p ℤ)).Monic :=
  (cyclotomic.monic p ℤ).map _

lemma baseRing_natDegree_pos :
    0 < (map (Int.castRingHom GaussianInt) (cyclotomic p ℤ)).natDegree := by
  rw [map_cyclotomic, natDegree_cyclotomic]
  exact Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))

lemma twist_natDegree_pos {S : Type*} [CommRing S] [Nontrivial S] (c : S) :
    0 < (twistPoly S c n).natDegree := by
  rw [TwistedRing.natDegree_twistPoly]
  exact Nat.pos_of_ne_zero (NeZero.ne n)

/-- Rounding on `S_p` and its residue, coefficientwise in the power basis of `W`. -/
noncomputable def roundS (p : ℕ) [NeZero p] (qo : ℕ) : BaseRing p → BaseRing p :=
  mapCoeff (baseRing_monic p) (roundG qo)
/-- The residue on `S_p`. -/
noncomputable def remS (p : ℕ) [NeZero p] (qo : ℕ) : BaseRing p → BaseRing p :=
  mapCoeff (baseRing_monic p) (remG qo)

/-- Rounding on `R = S_p[X]/(Xⁿ − i)`. -/
noncomputable def roundX (p : ℕ) [NeZero p] (qo : ℕ) :
    RX (BaseRing.iS : BaseRing p) n → RX (BaseRing.iS : BaseRing p) n :=
  mapCoeff (twistPoly_monic _ _ n) (roundS p qo)
/-- The residue on `R`. -/
noncomputable def remX (p : ℕ) [NeZero p] (qo : ℕ) :
    RX (BaseRing.iS : BaseRing p) n → RX (BaseRing.iS : BaseRing p) n :=
  mapCoeff (twistPoly_monic _ _ n) (remS p qo)

/-- **Algorithm** (`⌊·/q_o⌉` on `R' = R[Y]/(Yⁿ − i)`, coefficientwise). -/
noncomputable def roundY (p : ℕ) [NeZero p] (qo : ℕ) :
    RY (BaseRing.iS : BaseRing p) n → RY (BaseRing.iS : BaseRing p) n :=
  mapCoeff (twistPoly_monic _ _ n) (roundX p qo)
/-- The rounding residue on `R'`. -/
noncomputable def remY (p : ℕ) [NeZero p] (qo : ℕ) :
    RY (BaseRing.iS : BaseRing p) n → RY (BaseRing.iS : BaseRing p) n :=
  mapCoeff (twistPoly_monic _ _ n) (remX p qo)

lemma roundS_decomp (qo : ℕ) (x : BaseRing p) :
    (qo : BaseRing p) * roundS p qo x + remS p qo x = x := by
  have := mapCoeff_decomp (baseRing_monic p) baseRing_natDegree_pos (qo : GaussianInt) _ _
    (roundG_decomp qo) x
  rwa [map_natCast] at this

lemma roundX_decomp (qo : ℕ) (x : RX (BaseRing.iS : BaseRing p) n) :
    (qo : RX (BaseRing.iS : BaseRing p) n) * roundX p qo x + remX p qo x = x := by
  have := mapCoeff_decomp (twistPoly_monic _ _ n) (twist_natDegree_pos _)
    (qo : BaseRing p) _ _ (roundS_decomp qo) x
  rwa [map_natCast] at this

/-- **Lemma.** `q_o·⌊x/q_o⌉ + residue = x` on `R'`: the hypothesis `hFG` of `phase_rescaleCt`. -/
theorem roundY_decomp (qo : ℕ) (x : RY (BaseRing.iS : BaseRing p) n) :
    (qo : RY (BaseRing.iS : BaseRing p) n) * roundY p qo x + remY p qo x = x := by
  have := mapCoeff_decomp (twistPoly_monic _ _ n) (twist_natDegree_pos _)
    (qo : RX (BaseRing.iS : BaseRing p) n) _ _ (roundX_decomp qo) x
  rwa [map_natCast] at this

/-- Every nested `ℤ[i]` coefficient of `x ∈ R'` (in the basis `W^ℓ X^j Y^k`) satisfies `P`. -/
def AllCoeffY (p : ℕ) [NeZero p] (P : GaussianInt → Prop)
    (x : RY (BaseRing.iS : BaseRing p) n) : Prop :=
  ∀ k < n, ∀ j < n, ∀ ℓ < (map (Int.castRingHom GaussianInt) (cyclotomic p ℤ)).natDegree,
    P (coeff (baseRing_monic p)
      (coeff (twistPoly_monic _ _ n)
        (coeff (twistPoly_monic _ _ n) x k) j) ℓ)

/-- **Lemma.** Every nested Gaussian-integer coefficient of the rounding residue has real and
imaginary parts at most `q_o/2` in absolute value. -/
theorem smallY_remY {qo : ℕ} (hqo : 0 < qo) (x : RY (BaseRing.iS : BaseRing p) n) :
    AllCoeffY p (SmallG qo) (remY p qo x) := by
  intro k hk j hj ℓ hℓ
  rw [remY, coeff_mapCoeff _ _ _ (by rwa [TwistedRing.natDegree_twistPoly]), remX,
    coeff_mapCoeff _ _ _ (by rwa [TwistedRing.natDegree_twistPoly]), remS,
    coeff_mapCoeff _ _ _ hℓ]
  exact smallG_remG hqo _

end Concrete

end FheSchemes.GL
