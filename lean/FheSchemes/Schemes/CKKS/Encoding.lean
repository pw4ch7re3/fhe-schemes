/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CKKS.Correctness
import FheSchemes.Common.CanonicalEmbeddingInverse
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# CKKS encoding and decoding ([CKKS17, §3.2, §3.4, Lemma 1])

[CKKS17, §3.2]: the image of `σ` is `H = {(z_j) : z_j = conj(z_{-j})}`; "let `T` be a
multiplicative subgroup of `ℤ*_M` satisfying `ℤ*_M/T = {±1}`", so `H ≅ ℂ^{N/2}` via
`π : (z_j)_j ↦ (z_j)_{j∈T}`, and `π⁻¹(z)[j] = z_j` if `j ∈ T`, `conj(z_{-j})` otherwise.
[CKKS17, §3.4]: for `z ∈ ℤ[i]^{N/2}`,

* `Ecd(z; Δ)`: "compute the vector `⌊Δ·π⁻¹(z)⌉_{σ(R)}`. Return its inverse with respect to
  canonical embedding map"; for power-of-two `M` "the encoding of plaintext can be efficiently
  done by rounding coefficients to the nearest integers after multiplication with the matrix
  `CRT_M⁻¹`", i.e. `Ecd(z; Δ) = ⌊σ⁻¹(Δ·π⁻¹(z))⌉` coefficientwise;
* `Dcd(m; Δ)`: "return the closest vector of Gaussian integers `z_j = Δ⁻¹·m(ζ_M^j)`, `j ∈ T`".

Our roots are `ζ_j = exp(iπ(2j+1)/N)` with `conj ζ_j = ζ_{N-1-j}`, so a slot set is a
`Transversal`: `n` indices `t a` such that `{t a} ∪ {N-1-t a}` is all of `Fin N`. Lemma 1 uses
no group structure of `T`; the subgroup `⟨5⟩` matters only for slot rotations.

## Main results

* `dcd_ecd_add` : `Dcd(Ecd(z; Δ) + E; Δ) = z` whenever `‖E‖^can < Δ/2 - N/2`;
* `dcd_dec_of_valid` ([CKKS17, Lemma 1], decoding part): if `(c, q, ν, B)` is a valid
  encryption of `Ecd(z; Δ)`, `Δ > N + 2B` and `2(ν + B) < q`, then `Dcd(Dec(c)) = z`;
* `dcd_dec_enc` : the same for `c = Enc(Ecd(z; Δ))` with `B = B_clean` (`enc_valid`).

The condition `2(ν + B) < q` (so that `[m + e]_q = m + e`) is implicit in [CKKS17].
-/

namespace FheSchemes.CKKS

open NegacyclicRing Canonical IntLift Complex

variable {N : ℕ} [NeZero N]

/-- `ι : ℤ[X]/(X^N+1) → ℝ[X]/(X^N+1)`. -/
local notation "ι" => NegacyclicRing.map (N := N) (Int.castRingHom ℝ)

/-- Reduction `ℤ[X]/(X^N+1) → ℤ_n[X]/(X^N+1)`. -/
local notation "π" n => NegacyclicRing.map (N := N) (Int.castRingHom (ZMod n))

/-- **Definition** (slot indices `T`, [CKKS17, §3.2]). `e (inl a) = t a`, `e (inr a) = N-1-t a`
enumerate `Fin N`. -/
structure Transversal (N n : ℕ) where
  /-- The enumeration of all roots by slot and conjugate slot. -/
  e : Fin n ⊕ Fin n ≃ Fin N
  inr_eq : ∀ a, e (Sum.inr a) = (e (Sum.inl a)).rev

variable {n : ℕ}

/-- **Definition** (`π⁻¹`, [CKKS17, §3.2]). -/
def Transversal.expand (T : Transversal N n) (z : Fin n → ℂ) (j : Fin N) : ℂ :=
  match T.e.symm j with
  | Sum.inl a => z a
  | Sum.inr a => (starRingEnd ℂ) (z a)

omit [NeZero N] in
lemma Transversal.expand_inl (T : Transversal N n) (z : Fin n → ℂ) (a : Fin n) :
    T.expand z (T.e (Sum.inl a)) = z a := by
  simp [Transversal.expand]

omit [NeZero N] in
lemma Transversal.expand_rev (T : Transversal N n) (z : Fin n → ℂ) (j : Fin N) :
    T.expand z j.rev = (starRingEnd ℂ) (T.expand z j) := by
  obtain ⟨x, rfl⟩ := T.e.surjective j
  cases x with
  | inl a =>
    rw [← T.inr_eq]; simp [Transversal.expand]
  | inr a =>
    have h1 : (T.e (Sum.inr a)).rev = T.e (Sum.inl a) := by rw [T.inr_eq, Fin.rev_rev]
    rw [h1]; simp [Transversal.expand]

/-- **Algorithm** (rounding to the nearest Gaussian integer). -/
noncomputable def roundG (w : ℂ) : GaussianInt := ⟨round w.re, round w.im⟩

lemma roundG_add (x : GaussianInt) {δ : ℂ} (hδ : ‖δ‖ < 1 / 2) : roundG ((x : ℂ) + δ) = x := by
  have h0 : ∀ r : ℝ, |r| < 1 / 2 → round r = 0 := fun r hr =>
    round_eq_zero_iff.2 ⟨by linarith [neg_abs_le r], by linarith [le_abs_self r]⟩
  have hre : round δ.re = 0 := h0 _ ((abs_re_le_norm δ).trans_lt hδ)
  have him : round δ.im = 0 := h0 _ ((abs_im_le_norm δ).trans_lt hδ)
  obtain ⟨a, b⟩ := x
  simp only [roundG, add_re, add_im, GaussianInt.re_toComplex, GaussianInt.im_toComplex,
    round_intCast_add, hre, him, add_zero]

/-- **Algorithm** (`Ecd(z; Δ)`, [CKKS17, §3.2, §3.4]). -/
noncomputable def ecd (T : Transversal N n) (Δ : ℝ) (z : Fin n → GaussianInt) :
    NegacyclicRing ℤ N :=
  ofCoeffs fun i =>
    round (coeff (invEmbedR fun j => (Δ : ℂ) * T.expand (fun a => (z a : ℂ)) j) i)

/-- **Algorithm** (`Dcd(m; Δ)`, [CKKS17, §3.2, §3.4]). -/
noncomputable def dcd (T : Transversal N n) (Δ : ℝ) (m : NegacyclicRing ℤ N) :
    Fin n → GaussianInt :=
  fun a => roundG ((Δ : ℂ)⁻¹ * embed (T.e (Sum.inl a)) m)

/-- **Theorem** (encoding error). `Ecd(z; Δ) = σ⁻¹(Δ·π⁻¹(z)) + ε` with `‖ε‖^can ≤ N/2`. -/
theorem ecd_eq (T : Transversal N n) (Δ : ℝ) (z : Fin n → GaussianInt) :
    ∃ ε, ι (ecd T Δ z) = invEmbedR (fun j => (Δ : ℂ) * T.expand (fun a => (z a : ℂ)) j) + ε ∧
      canNormR ε ≤ N * (1 / 2) := by
  set p := invEmbedR fun j => (Δ : ℂ) * T.expand (fun a => (z a : ℂ)) j
  refine ⟨ι (ecd T Δ z) - p, by ring, canNormR_le_of_coeff fun i => ?_⟩
  rw [map_sub, Pi.sub_apply, coeff_map, ecd, coeff_ofCoeffs, eq_intCast]
  generalize coeff p i = r
  rw [abs_sub_comm]; exact abs_sub_round r

/-- **Theorem** (decoding a perturbed encoding). If `‖E‖^can_∞ + N/2 < Δ/2` then
`Dcd(Ecd(z; Δ) + E; Δ) = z`. -/
theorem dcd_ecd_add (T : Transversal N n) {Δ : ℝ} (hΔ : 0 < Δ) (z : Fin n → GaussianInt)
    (E : NegacyclicRing ℤ N) (hE : canNorm E + N * (1 / 2) < Δ / 2) :
    dcd T Δ (ecd T Δ z + E) = z := by
  funext a
  obtain ⟨ε, hε, hεb⟩ := ecd_eq T Δ z
  have hsym : ∀ j : Fin N, (fun j => (Δ : ℂ) * T.expand (fun a => (z a : ℂ)) j) j.rev
      = (starRingEnd ℂ) ((fun j => (Δ : ℂ) * T.expand (fun a => (z a : ℂ)) j) j) := by
    intro j
    simp only [T.expand_rev, map_mul, Complex.conj_ofReal]
  have hemb : embed (T.e (Sum.inl a)) (ecd T Δ z + E)
      = (Δ : ℂ) * (z a : ℂ) + embedR (T.e (Sum.inl a)) (ε + ι E) := by
    rw [← embedR_map, map_add, hε, map_add, map_add, embedR_invEmbedR hsym, T.expand_inl,
      map_add]
    ring
  have hΔ0 : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
  rw [dcd, hemb, mul_add, ← mul_assoc, inv_mul_cancel₀ hΔ0, one_mul]
  refine roundG_add _ ?_
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ]
  have h1 : ‖embedR (T.e (Sum.inl a)) (ε + ι E)‖ ≤ N * (1 / 2) + canNorm E := by
    refine (norm_embedR_le _ _).trans ((canNormR_add_le _ _).trans ?_)
    rw [canNormR_map]; exact add_le_add hεb le_rfl
  rw [inv_mul_lt_iff₀ hΔ]
  linarith

/-- **Theorem** ([CKKS17, Lemma 1], decoding part). Let `(c, q, ν, B)` be a valid encryption of
`Ecd(z; Δ)` under the integer secret `S`. If `Δ > N + 2B` and `2(ν + B) < q`, then
`Dcd([Dec(c)]_q; Δ) = z`. -/
theorem dcd_dec_of_valid {q : ℕ} [Fact (1 < q)] (T : Transversal N n) {Δ : ℝ}
    (z : Fin n → GaussianInt) {S : NegacyclicRing ℤ N} {c : Ct q N} {ν B : ℝ}
    (hc : Valid S c (ι (ecd T Δ z)) ν B) (hΔ : N + 2 * B < Δ) (hq : 2 * (ν + B) < q) :
    dcd T Δ (liftZ (dec ((π q) S) c)) = z := by
  obtain ⟨hm, e, k, he, hph⟩ := hc
  set m := ecd T Δ z
  -- the noise is an integer polynomial
  set Ei := phaseZ S c - m - (q : NegacyclicRing ℤ N) * k with hEi
  have hEe : ι Ei = e := by
    rw [hEi, map_sub, map_sub, hph, map_mul, map_natCast]; ring
  -- `[Dec(c)]_q ≡ ⟨c, sk⟩ (mod q)`
  have hdec : dec ((π q) S) c = (π q) (phaseZ S c) := by
    rw [dec, phaseZ, map_add, map_mul, map_liftZ, map_liftZ]
  obtain ⟨k', hk'⟩ := liftZ_map (q := q) (phaseZ S c)
  rw [← hdec] at hk'
  -- `[Dec(c)]_q = m + E` exactly, since both sides are `< q/2`
  have hexact : liftZ (dec ((π q) S) c) = m + Ei := by
    have hval : ι (m + Ei) = ι m + e := by rw [map_add, hEe]
    have hk0 : k + k' = 0 := by
      refine ext_coeff fun i => ?_
      have hsum : liftZ (dec ((π q) S) c) = m + Ei + (q : NegacyclicRing ℤ N) * (k + k') := by
        rw [hk', hEi]; ring
      have hc1 := congrArg (fun x => coeff x i) hsum
      simp only [map_add, Pi.add_apply, NegacyclicRing.coeff_natCast_mul, coeff_liftZ] at hc1
      have hl := natAbs_centered_le (coeff (dec ((π q) S) c) i)
      have h3 : |((coeff (m + Ei) i : ℤ) : ℝ)| ≤ canNormR (ι m + e) := by
        have := abs_coeff_le_canNormR (ι (m + Ei)) i
        rwa [coeff_map, eq_intCast, hval] at this
      have h4 := canNormR_add_le (ι m) e
      have hme : (2 : ℝ) * |((coeff (m + Ei) i : ℤ) : ℝ)| < q := by linarith
      have hme' : 2 * |coeff m i + coeff Ei i| < q := by
        rw [← Int.cast_abs] at hme
        have : 2 * |coeff (m + Ei) i| < q := by exact_mod_cast hme
        simpa only [map_add, Pi.add_apply] using this
      have hl' : 2 * |centered (coeff (dec ((π q) S) c) i)| ≤ q := by
        rw [Int.abs_eq_natAbs]; omega
      have hx : |(q : ℤ) * (coeff k i + coeff k' i)| < q := by
        rw [show (q : ℤ) * (coeff k i + coeff k' i)
            = centered (coeff (dec ((π q) S) c) i) - (coeff m i + coeff Ei i) by linarith]
        refine (abs_sub _ _).trans_lt ?_
        omega
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ q)] at hx
      have hq0 : (0 : ℤ) < q := by have := (Fact.out : 1 < q); omega
      have : |coeff k i + coeff k' i| < 1 := by
        by_contra hc; push Not at hc; nlinarith
      simp only [map_add, Pi.add_apply, map_zero, Pi.zero_apply]
      rw [abs_lt] at this; omega
    rw [hk', hEi]; linear_combination (q : NegacyclicRing ℤ N) * hk0
  rw [hexact]
  refine dcd_ecd_add T (by linarith [canNormR_nonneg e]) z Ei ?_
  rw [← canNormR_map, hEe]; linarith

/-- **Theorem** ([CKKS17, Lemma 1]). If `c ← Enc_pk(m)` and `m ← Ecd(z; Δ)` with
`Δ > N + 2·B_clean` (`B_clean = B_v·B_e + B_{e₀} + B_{e₁}·h`, `enc_valid`) and
`2(‖m‖^can + B_clean) < q`, then `Dcd(Dec_sk(c)) = z`. -/
theorem dcd_dec_enc {q : ℕ} [Fact (1 < q)] (T : Transversal N n) {Δ : ℝ}
    (z : Fin n → GaussianInt) {S E V E₀ E₁ : NegacyclicRing ℤ N} (a : Rq q N)
    {h Be Bv Be₀ Be₁ : ℝ} (hS : canNorm S ≤ h) (hE : canNorm E ≤ Be) (hV : canNorm V ≤ Bv)
    (hE₀ : canNorm E₀ ≤ Be₀) (hE₁ : canNorm E₁ ≤ Be₁)
    (hΔ : N + 2 * (Bv * Be + Be₀ + Be₁ * h) < Δ)
    (hq : 2 * (canNorm (ecd T Δ z) + (Bv * Be + Be₀ + Be₁ * h)) < q) :
    dcd T Δ (liftZ (dec ((π q) S) (enc (keyGen ((π q) S) a ((π q) E)) ((π q) (ecd T Δ z))
      ((π q) V) ((π q) E₀) ((π q) E₁)))) = z :=
  dcd_dec_of_valid T z (enc_valid a hS hE hV hE₀ hE₁) hΔ hq

end FheSchemes.CKKS
