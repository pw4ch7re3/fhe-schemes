/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CKKS.Bootstrapping.EvalMod
import FheSchemes.Schemes.CKKS.Correctness

/-!
# Homomorphic squaring stage of `EvalMod` with CKKS noise ([CHKKS18, §3.2], [CKKS17, §3.4])

[CHKKS18, §3.2] evaluates `P_{j+1} = Δ⁻¹ · P_j²` homomorphically: a CKKS multiplication
(`Mult_evk`, [CKKS17, Lemma 3]) followed by a rescaling by `Δ` (`RS_{q_j → q_{j+1}}` with
`q_{j+1}/q_j = Δ⁻¹`, [CKKS17, Lemma 2]). `EvalMod` (`abs_evalModSin_sub_le`) bounds the error of
the exact values; here we add the noise of the homomorphic operations.

* `sqMsg`, `sqNu`, `sqB` : message, message bound and noise bound after `j` squarings
  (`B_{j+1} = Δ⁻¹(2ν_j B_j + B_j² + B_mult(q_j)) + B_scale`).
* `sqChain_valid` : by `mult_valid` and `rescale_valid`, the `j`-th ciphertext is a valid
  encryption of `sqMsg j` with noise `sqB j`.
* `embedR_sqMsg` : in each slot, `sqMsg` is the plaintext iteration `sqIter` of [CHKKS18, §3.2].
* `abs_evalMod_hom_sub_le` : the composition. If slot `i` of the initial message is
  `P₀(t)` (`evalExpInit`; the error of evaluating `P₀` homomorphically is part of the initial
  noise `B₀`), `t = q I + m`, then the decrypted slot `i` after `r` squarings gives
  `|(q/2πΔ) Im − m| ≤ (q/2π)|2πm/q|³/6 + (q/2π)((1 + e₀)^{2^r} − 1) + (q/2πΔ) B_r`.
-/

namespace FheSchemes.CKKS.Bootstrapping

open NegacyclicRing Canonical Complex FheSchemes.Approx

variable {N : ℕ} [NeZero N]

/-- `(r : S)` for `r : ℝ`. -/
local notation "⟪" r "⟫" => algebraMap ℝ (NegacyclicRing ℝ N) r

/-- Message after `j` squarings: `M_{j+1} = Δ⁻¹ · M_j²`. -/
noncomputable def sqMsg (Δ : ℝ) (M : NegacyclicRing ℝ N) : ℕ → NegacyclicRing ℝ N
  | 0 => M
  | j + 1 => ⟪Δ⁻¹⟫ * (sqMsg Δ M j * sqMsg Δ M j)

/-- Message bound after `j` squarings. -/
noncomputable def sqNu (Δ ν : ℝ) : ℕ → ℝ
  | 0 => ν
  | j + 1 => Δ⁻¹ * (sqNu Δ ν j * sqNu Δ ν j)

/-- Noise bound after `j` squarings ([CKKS17, Lemmas 2, 3], worst case). -/
noncomputable def sqB (N : ℕ) (Δ ν : ℝ) (qs : ℕ → ℕ) (P : ℕ) (Be h B₀ : ℝ) : ℕ → ℝ
  | 0 => B₀
  | j + 1 => Δ⁻¹ * (sqNu Δ ν j * sqB N Δ ν qs P Be h B₀ j + sqNu Δ ν j * sqB N Δ ν qs P Be h B₀ j +
      sqB N Δ ν qs P Be h B₀ j * sqB N Δ ν qs P Be h B₀ j +
      ((P : ℝ)⁻¹ * qs j * (N * (1 / 2) * Be) + N * (1 / 2) * (1 + h))) + N * (1 / 2) * (1 + h)

/-- **Theorem** (homomorphic squarings, [CHKKS18, §3.2 step 2] with [CKKS17, Lemmas 2, 3]).
With `c_{j+1} = RS_{q_j → q_{j+1}}(Mult_{evk_j}(c_j, c_j))` and `q_{j+1}/q_j = Δ⁻¹`, each `c_j`
is a valid encryption of `sqMsg j` with message bound `sqNu j` and noise `sqB j`. -/
theorem sqChain_valid {qs : ℕ → ℕ} {P : ℕ} [NeZero P] [∀ j, NeZero (qs j)]
    [∀ j, Fact (1 < qs j)] [∀ j, Fact (1 < P * qs j)] {Δ : ℝ}
    (hratio : ∀ j, (qs (j + 1) : ℝ) / qs j = Δ⁻¹)
    {S E' : NegacyclicRing ℤ N} {h Be : ℝ} (hS : canNorm S ≤ h) (hE' : canNorm E' ≤ Be)
    (a' : ∀ j, Rq (P * qs j) N) (c : (j : ℕ) → Ct (qs j) N)
    (hstep : ∀ j, c (j + 1) = rescale (qs j) (qs (j + 1))
      (mult P (evkGen P (NegacyclicRing.map (Int.castRingHom (ZMod (P * qs j))) S) (a' j)
        (NegacyclicRing.map (Int.castRingHom (ZMod (P * qs j))) E')) (c j) (c j)))
    {M : NegacyclicRing ℝ N} {ν B₀ : ℝ} (h0 : Valid S (c 0) M ν B₀) :
    ∀ j, Valid S (c j) (sqMsg Δ M j) (sqNu Δ ν j) (sqB N Δ ν qs P Be h B₀ j)
  | 0 => h0
  | j + 1 => by
    have ih := sqChain_valid hratio hS hE' a' c hstep h0 j
    have hm := mult_valid hS hE' (a' j) ih ih
    have hr := rescale_valid (q := qs j) (q' := qs (j + 1)) hS hm
    rw [hratio j, ← hstep j] at hr
    simpa [sqMsg, sqNu, sqB] using hr

theorem sqIter_succ' (Δ : ℝ) : ∀ (j : ℕ) (z : ℂ), sqIter Δ (j + 1) z = sqIter Δ j z ^ 2 / Δ
  | 0, z => rfl
  | j + 1, z => by
    rw [sqIter, sqIter_succ' Δ j]; rfl

/-- **Theorem.** Slot `i` of `sqMsg j` is `sqIter Δ j` applied to slot `i` of `M`. -/
theorem embedR_sqMsg (Δ : ℝ) (M : NegacyclicRing ℝ N) (i : Fin N) :
    ∀ j, embedR i (sqMsg Δ M j) = sqIter Δ j (embedR i M)
  | 0 => rfl
  | j + 1 => by
    rw [sqMsg, map_mul, map_mul, embedR_algebraMap, embedR_sqMsg Δ M i j, sqIter_succ']
    push_cast
    ring

/-- **Theorem** (composition of [CHKKS18, §3.2] with the CKKS noise, worst case; our bound). -/
theorem abs_evalMod_hom_sub_le {qs : ℕ → ℕ} {P : ℕ} [NeZero P] [∀ j, NeZero (qs j)]
    [∀ j, Fact (1 < qs j)] [∀ j, Fact (1 < P * qs j)] {Δ : ℝ} (hΔ : 0 < Δ)
    (hratio : ∀ j, (qs (j + 1) : ℝ) / qs j = Δ⁻¹)
    {S E' : NegacyclicRing ℤ N} {h Be : ℝ} (hS : canNorm S ≤ h) (hE' : canNorm E' ≤ Be)
    (a' : ∀ j, Rq (P * qs j) N) (c : (j : ℕ) → Ct (qs j) N)
    (hstep : ∀ j, c (j + 1) = rescale (qs j) (qs (j + 1))
      (mult P (evkGen P (NegacyclicRing.map (Int.castRingHom (ZMod (P * qs j))) S) (a' j)
        (NegacyclicRing.map (Int.castRingHom (ZMod (P * qs j))) E')) (c j) (c j)))
    {M : NegacyclicRing ℝ N} {ν B₀ : ℝ} (h0 : Valid S (c 0) M ν B₀)
    (d₀ r : ℕ) {q : ℝ} (hq : 0 < q) (I' : ℤ) (m : ℝ) (i : Fin N)
    (hM : embedR i M = evalExpInit Δ d₀ r q (q * I' + m)) :
    ∃ (e : NegacyclicRing ℝ N) (k : NegacyclicRing ℤ N),
      NegacyclicRing.map (Int.castRingHom ℝ) (phaseZ S (c r))
        = sqMsg Δ M r + e + (qs r : NegacyclicRing ℝ N) * NegacyclicRing.map (Int.castRingHom ℝ) k ∧
      |q / (2 * Real.pi * Δ) * (embedR i (sqMsg Δ M r + e)).im - m| ≤
        q / (2 * Real.pi) * (|2 * Real.pi * m / q| ^ 3 / 6) +
          q / (2 * Real.pi) * ((1 + initErr d₀ r q (q * I' + m)) ^ (2 ^ r) - 1) +
          q / (2 * Real.pi * Δ) * sqB N Δ ν qs P Be h B₀ r := by
  obtain ⟨-, e, k, he, hph⟩ := sqChain_valid hratio hS hE' a' c hstep h0 r
  refine ⟨e, k, hph, ?_⟩
  have hslot : embedR i (sqMsg Δ M r + e) = evalExp Δ d₀ r q (q * I' + m) + embedR i e := by
    rw [map_add, embedR_sqMsg, hM, evalExp]
  have hsin := abs_evalModSin_sub_le hΔ d₀ r hq I' m
  have hc : 0 < q / (2 * Real.pi * Δ) := by positivity
  have hsplit : q / (2 * Real.pi * Δ) * (embedR i (sqMsg Δ M r + e)).im - m =
      (evalModSin Δ d₀ r q (q * I' + m) - m) + q / (2 * Real.pi * Δ) * (embedR i e).im := by
    rw [hslot, add_im, evalModSin]; ring
  have hei : |(embedR i e).im| ≤ sqB N Δ ν qs P Be h B₀ r :=
    (abs_im_le_norm _).trans ((norm_embedR_le e i).trans he)
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hc]
  have := mul_le_mul_of_nonneg_left hei hc.le
  linarith

end FheSchemes.CKKS.Bootstrapping
