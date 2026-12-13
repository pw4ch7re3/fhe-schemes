/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BGV.KeySwitch

/-!
# BGV: homomorphic evaluation of integer polynomials (Horner)

Digit extraction ([GV23, §6.1, Algorithm 1]) applies the lifting polynomials `F_j ∈ ℤ[X]` to
ciphertexts. With the BGV operations of [KPZ21, §2.2.1] (addition, multiplication +
relinearization, Remark 2.1) and addition of a plaintext constant, a polynomial
`f = f₀ + X·divX(f)` is evaluated by Horner's rule:

* `addConst`, `addConst_encrypts`: `(c₀ + [c]_t, c₁)` encrypts `m + c` (noise `+1`);
* `homHorner f n ct`: `n` Horner steps, each `addConst f₀ (relin (mul (homHorner (divX f)) ct))`;
* `homHorner_encrypts`: if `deg f < n`, the result encrypts `f(m)` with noise `hornerNoise n`,
  where one step maps `H ↦ ⌊(δ·t·(2HB + H + B) + N·t)/2⌋ + K + 1`
  (`mul_encrypts`, `relin_encrypts`, `addConst_encrypts`).
-/

namespace FheSchemes.BGV

open PubKeyRLWE Rq KeySwitch Polynomial

variable {Q t N : ℕ} [NeZero N] [NeZero Q] [Fact (1 < Q)] [NeZero t] [Fact (1 < t)]

omit [NeZero Q] [Fact (1 < Q)] [NeZero t] [Fact (1 < t)] in
/-- Weakening the noise bound. -/
lemma Encrypts.mono {s : Rq Q N} {m : Rq t N} {ct : Ct Q N} {B B' : ℕ} (h : Encrypts t s m ct B)
    (hB : B ≤ B') : Encrypts t s m ct B' := by
  obtain ⟨v, hv, hvB⟩ := h
  exact ⟨v, hv, hvB.trans hB⟩

/-- **Algorithm** (addition of a plaintext constant). -/
noncomputable def addConst (c : Rq t N) (ct : Ct Q N) : Ct Q N :=
  ⟨ct.c0 + liftCentered Q c, ct.c1⟩

omit [NeZero Q] [Fact (1 < t)] in
theorem addConst_encrypts {s : Rq Q N} (c : Rq t N) {m : Rq t N} {ct : Ct Q N} {B : ℕ}
    (h : Encrypts t s m ct B) : Encrypts t s (m + c) (addConst c ct) (B + 1) := by
  obtain ⟨v, hv, hvB⟩ := h
  obtain ⟨u, hu, hu1⟩ := liftCentered_add (Q := Q) m c
  refine ⟨v + u, ?_, (infNorm_add_le _ _).trans (Nat.add_le_add hvB hu1)⟩
  have : eval s (addConst c ct) = eval s ct + liftCentered Q c := by
    simp only [PubKeyRLWE.eval, addConst]; ring
  rw [this, hv]
  linear_combination hu

omit [NeZero N] [NeZero Q] [Fact (1 < Q)] [NeZero t] [Fact (1 < t)] in
lemma centered_zero_zmod {n : ℕ} : centered (0 : ZMod n) = 0 := ZMod.valMinAbs_zero n

omit [NeZero Q] [NeZero t] [Fact (1 < t)] in
/-- The encryption `(0, 0)` of `0`. -/
lemma zero_encrypts (s : Rq Q N) : Encrypts t s 0 (⟨0, 0⟩ : Ct Q N) 0 := by
  have : Nontrivial (ZMod Q) := ZMod.nontrivial_iff.2 (Fact.out : 1 < Q).ne'
  have h0 : liftCentered Q (0 : Rq t N) = 0 := by
    refine NegacyclicRing.coeff_injective (funext fun i => ?_)
    simp [liftCentered, NegacyclicRing.coeff_ofCoeffs, centered_zero_zmod]
  exact ⟨0, by simp [PubKeyRLWE.eval, h0], by simp [infNorm, centered_zero_zmod]⟩

/-- **Algorithm** (Horner evaluation of `f ∈ ℤ[X]` with `n` steps; `rlk` is the
relinearization key). -/
noncomputable def homHorner (ω ℓ : ℕ) (rlk : Fin ℓ → Ct Q N) (ct : Ct Q N) :
    ℤ[X] → ℕ → Ct Q N
  | _, 0 => ⟨0, 0⟩
  | f, n + 1 => addConst ((f.coeff 0 : ℤ) : Rq t N)
      (relin ω ℓ rlk (mul (homHorner ω ℓ rlk ct f.divX n) ct))

/-- Noise after `n` Horner steps on an input with noise `B`, with key-switching noise `K`. -/
def hornerNoise (δ t N K B : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (δ * t * (2 * hornerNoise δ t N K B n * B + hornerNoise δ t N K B n + B) + N * t) / 2
      + K + 1

/-- **Theorem** (Horner evaluation on BGV ciphertexts). With the relinearization key
`rlk = KSGen(s², s)` ([KPZ21, Remark 2.1]) and `K = ℓ·δ·(ω−1)·B_err`: if `ct` encrypts `m` with
noise `B` and `f_i = 0` for `i ≥ n`, then `homHorner f n ct` encrypts `f(m)` with noise
`hornerNoise δ t N K B n`. -/
theorem homHorner_encrypts {δ ω ℓ Berr : ℕ} (hδ : ExpansionBound Q N δ) (hω : Q ≤ ω ^ ℓ)
    (hω0 : 0 < ω) {s : Rq Q N} {a e : Fin ℓ → Rq Q N} (he : ∀ j, infNorm (e j) ≤ Berr)
    {m : Rq t N} {ct : Ct Q N} {B : ℕ} (h : Encrypts t s m ct B) :
    ∀ (n : ℕ) (f : ℤ[X]), (∀ i, n ≤ i → f.coeff i = 0) →
      Encrypts t s (f.eval₂ (Int.castRingHom (Rq t N)) m)
        (homHorner (t := t) ω ℓ (KeySwitch.keyGen t ω ℓ (s ^ 2) s a e) ct f n)
        (hornerNoise δ t N (ℓ * (δ * (ω - 1) * Berr)) B n)
  | 0, f, hf => by
      have : f = 0 := by ext i; rw [hf i (Nat.zero_le i), coeff_zero]
      subst this
      simpa [homHorner, hornerNoise] using zero_encrypts (t := t) s
  | n + 1, f, hf => by
      have hd : ∀ i, n ≤ i → f.divX.coeff i = 0 := fun i hi => by
        rw [coeff_divX]; exact hf _ (by omega)
      have ih := homHorner_encrypts hδ hω hω0 (a := a) he h n f.divX hd
      obtain ⟨Bm, hBm, hBmle⟩ := mul_encrypts hδ ih h
      have hr := relin_encrypts hδ hω hω0 (a := a) he hBm
      have hc := addConst_encrypts ((f.coeff 0 : ℤ) : Rq t N) hr
      have hmsg : f.eval₂ (Int.castRingHom (Rq t N)) m
          = f.divX.eval₂ (Int.castRingHom (Rq t N)) m * m + ((f.coeff 0 : ℤ) : Rq t N) := by
        conv_lhs => rw [← divX_mul_X_add f]
        rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, eq_intCast]
      rw [hmsg]
      refine hc.mono ?_
      simp only [hornerNoise]
      have : Bm ≤ (δ * t * (2 * hornerNoise δ t N (ℓ * (δ * (ω - 1) * Berr)) B n * B
          + hornerNoise δ t N (ℓ * (δ * (ω - 1) * Berr)) B n + B) + N * t) / 2 :=
        (Nat.le_div_iff_mul_le (by norm_num)).2 (by linarith)
      omega

end FheSchemes.BGV
