import FheSchemes.Schemes.TFHE.Security

/-!
# CPA security with public evaluation keys under a circular-security assumption
([CGGI20, §5 footnote 12, §5.3, §8])

TFHE publishes key material that encrypts the secret key under itself (the key-switching key
`KS_{K→K}` of [CGGI20, §5.3], and the keys of one level when, as in [CGGI20, §8], "we assume
circular security" and use one key per level). The
paper *assumes* circular security; it cannot be derived from LWE. We make the assumption
explicit and prove what it buys.

* Key material: `m` TLWE encryptions under `s` of key-dependent messages `kdm s : Fin m → ℤ_q`
  (e.g. `s_i · g_j` for a key-switching key), on the discretized torus ([CJP21, §3.2]).
* `circAdv` (**assumption, not an axiom**): distinguish (key material, `k` LWE samples under the
  same `s`) from (uniform samples, `k` LWE samples under `s`).
* `cpaKeysExp`, `cpaKeysAdv` : multi-message left-or-right CPA where the adversary first sees
  the key material.
* `cpaKeysAdv_le` : `cpaKeysAdv ≤ circAdv(D₁) + circAdv(D₀) + Adv_LWE(D₁′) + Adv_LWE(D₀′)`
  with explicit reductions.
-/

namespace FheSchemes

namespace TFHE

open PMF LWE

variable {n q : ℕ} [NeZero q]

/-- **Definition.** Key material: `m` encryptions of the key-dependent messages `kdm s`. -/
noncomputable def keyDist (χ : PMF ℤ) (s : Secret n q) {m : ℕ} (kdm : Secret n q → Fin m → ZMod q) :
    PMF (Fin m → Ciphertext n q) :=
  (iid (sampleDist χ s) m).bind fun e => PMF.pure fun i => addMsg (kdm s i) (e i)

/-- **Definition.** The real world of the circular-security game. -/
noncomputable def circReal (S : PMF (Secret n q)) (χ : PMF ℤ) {m : ℕ}
    (kdm : Secret n q → Fin m → ZMod q) (k : ℕ) :
    PMF ((Fin m → Ciphertext n q) × (Fin k → Ciphertext n q)) :=
  S.bind fun s => (keyDist χ s kdm).bind fun keys =>
    (iid (sampleDist χ s) k).bind fun cs => PMF.pure (keys, cs)

/-- **Definition.** The ideal world: uniform key material, real samples. -/
noncomputable def circIdeal (S : PMF (Secret n q)) (χ : PMF ℤ) (m k : ℕ) :
    PMF ((Fin m → Ciphertext n q) × (Fin k → Ciphertext n q)) :=
  S.bind fun s => (idealDist m).bind fun keys =>
    (iid (sampleDist χ s) k).bind fun cs => PMF.pure (keys, cs)

/-- **Definition** (circular-security advantage; the assumption is that it is small). -/
noncomputable def circAdv (S : PMF (Secret n q)) (χ : PMF ℤ) {m : ℕ}
    (kdm : Secret n q → Fin m → ZMod q) (k : ℕ)
    (D : (Fin m → Ciphertext n q) × (Fin k → Ciphertext n q) → PMF Bool) : ℝ :=
  distAdv D (circReal S χ kdm k) (circIdeal S χ m k)

/-- **Definition.** A CPA adversary that first sees the key material. -/
structure CPAKeysAdversary (n q m k : ℕ) (σ : Type*) where
  choose : (Fin m → Ciphertext n q) → PMF (σ × (Fin k → ZMod q) × (Fin k → ZMod q))
  guess : σ → (Fin k → Ciphertext n q) → PMF Bool

/-- The adversary's view given key material and challenge samples. -/
noncomputable def keysView {m k : ℕ} {σ : Type*} (A : CPAKeysAdversary n q m k σ) (b : Bool)
    (keys : Fin m → Ciphertext n q) (cs : Fin k → Ciphertext n q) : PMF Bool :=
  (A.choose keys).bind fun x => A.guess x.1 fun i => addMsg (pick b x.2.1 x.2.2 i) (cs i)

/-- **Definition.** The experiment: `s ← S`, key material, then encryptions of `m_b`. -/
noncomputable def cpaKeysExp (S : PMF (Secret n q)) (χ : PMF ℤ) {m k : ℕ}
    (kdm : Secret n q → Fin m → ZMod q) {σ : Type*} (A : CPAKeysAdversary n q m k σ)
    (b : Bool) : PMF Bool :=
  S.bind fun s => (keyDist χ s kdm).bind fun keys =>
    (iid (sampleDist χ s) k).bind fun cs => keysView A b keys cs

/-- **Definition** (CPA advantage with public key material). -/
noncomputable def cpaKeysAdv (S : PMF (Secret n q)) (χ : PMF ℤ) {m k : ℕ}
    (kdm : Secret n q → Fin m → ZMod q) {σ : Type*} (A : CPAKeysAdversary n q m k σ) : ℝ :=
  |probTrue (cpaKeysExp S χ kdm A true) - probTrue (cpaKeysExp S χ kdm A false)|

/-- **Definition.** The circular-security distinguisher. -/
noncomputable def circReduction {m k : ℕ} {σ : Type*} (A : CPAKeysAdversary n q m k σ)
    (b : Bool) (v : (Fin m → Ciphertext n q) × (Fin k → Ciphertext n q)) : PMF Bool :=
  keysView A b v.1 v.2

/-- **Definition.** The LWE distinguisher used once the key material is uniform. -/
noncomputable def lweReduction {m k : ℕ} {σ : Type*} (A : CPAKeysAdversary n q m k σ)
    (b : Bool) (cs : Fin k → Ciphertext n q) : PMF Bool :=
  (idealDist m).bind fun keys => keysView A b keys cs

theorem cpaKeysExp_eq (S : PMF (Secret n q)) (χ : PMF ℤ) {m k : ℕ}
    (kdm : Secret n q → Fin m → ZMod q) {σ : Type*} (A : CPAKeysAdversary n q m k σ)
    (b : Bool) : cpaKeysExp S χ kdm A b = (circReal S χ kdm k).bind (circReduction A b) := by
  simp [cpaKeysExp, circReal, circReduction, bind_bind, PMF.pure_bind]

theorem circIdeal_bind (S : PMF (Secret n q)) (χ : PMF ℤ) {m k : ℕ} {σ : Type*}
    (A : CPAKeysAdversary n q m k σ) (b : Bool) :
    (circIdeal S χ m k).bind (circReduction A b) = (realDist S χ k).bind (lweReduction A b) := by
  simp only [circIdeal, realDist, circReduction, bind_bind, PMF.pure_bind]
  congr 1; funext s
  rw [PMF.bind_comm]
  rfl

theorem idealDist_bind_lweReduction {m k : ℕ} {σ : Type*} (A : CPAKeysAdversary n q m k σ)
    (b : Bool) :
    (idealDist (n := n) (q := q) k).bind (lweReduction A b) =
      (idealDist m).bind fun keys => (A.choose keys).bind fun x =>
        (idealDist k).bind (A.guess x.1) := by
  unfold lweReduction keysView
  rw [PMF.bind_comm]
  congr 1; funext keys
  rw [PMF.bind_comm]
  congr 1; funext x
  exact idealDist_bind_addMsg (pick b x.2.1 x.2.2) (A.guess x.1)

/-- **Theorem** (our statement of [CGGI20]'s "assuming circular security"): the CPA advantage
with public key material is at most two circular-security advantages plus two decision-LWE
advantages (with `k` samples), for explicit reductions. -/
theorem cpaKeysAdv_le (S : PMF (Secret n q)) (χ : PMF ℤ) {m k : ℕ}
    (kdm : Secret n q → Fin m → ZMod q) {σ : Type*} (A : CPAKeysAdversary n q m k σ) :
    cpaKeysAdv S χ kdm A ≤
      circAdv S χ kdm k (circReduction A true) + circAdv S χ kdm k (circReduction A false) +
        (LWE.advantage S χ k (lweReduction A true) +
          LWE.advantage S χ k (lweReduction A false)) := by
  unfold cpaKeysAdv circAdv LWE.advantage distAdv
  rw [cpaKeysExp_eq, cpaKeysExp_eq, circIdeal_bind, circIdeal_bind]
  have hid : probTrue ((idealDist (n := n) (q := q) k).bind (lweReduction A true)) =
      probTrue ((idealDist k).bind (lweReduction A false)) := by
    rw [idealDist_bind_lweReduction, idealDist_bind_lweReduction]
  set a1 := probTrue ((circReal S χ kdm k).bind (circReduction A true))
  set a0 := probTrue ((circReal S χ kdm k).bind (circReduction A false))
  set b1 := probTrue ((realDist S χ k).bind (lweReduction A true))
  set b0 := probTrue ((realDist S χ k).bind (lweReduction A false))
  set c1 := probTrue ((idealDist (n := n) (q := q) k).bind (lweReduction A true))
  set c0 := probTrue ((idealDist (n := n) (q := q) k).bind (lweReduction A false))
  calc |a1 - a0| = |(a1 - b1) - (a0 - b0) + ((b1 - c1) - (b0 - c0))| := by
        rw [hid]; ring_nf
    _ ≤ |a1 - b1| + |a0 - b0| + (|b1 - c1| + |b0 - c0|) := by
        refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))

end TFHE

end FheSchemes
