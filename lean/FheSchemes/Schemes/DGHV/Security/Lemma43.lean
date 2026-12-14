/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Security.Reduction
import FheSchemes.Schemes.DGHV.Algorithms
import FheSchemes.Common.Probability.StatDist
import FheSchemes.Lattice.ApproxGCD.Defs

/-!
# The ciphertexts of Learn-LSB are almost fresh encryptions ([DGHV10, Lemma 4.3])

[DGHV10, §4.1.1, Lemma 4.3]: "Fix the parameters, fix any `sk = p`, and let
`pk = ⟨x_0, …, x_τ⟩` be chosen at random as in the KeyGen. For every integer `x* ∈ [0, 2^γ]`
which is at most `2^ρ` away from a multiple of `p`, consider the distribution
`C_pk(x*) = {S ⊆_R {1,…,τ}, r ← (−2^{ρ'}, 2^{ρ'}) : c' ← [x* + 2r + Σ_{i∈S} x_i]_{x_0}}`.
Then with overwhelming probability (over the choice of `(sk, pk)`), every distribution
`C_pk(x*)` is statistically close to the distribution `Encrypt(pk, m = [x*]_2)`." The paper
gives only a proof sketch ("the argument boils to separate arguments that `q'` and `r'` are
distributed as in the scheme").

We prove a precise version for a **fixed** public key (`lemma_4_3`), with the summation
`2Σ_{i∈S} x_i` of Encrypt and of Learn-LSB line 3 and the bit `m` of the remainder
`r* = m + 2s` of `x* = q*·p + r*` (the paper's `[x*]_2` should be `[r_p(x*)]_2`, as in
Learn-LSB line 5). Writing `x_0 = q_0·p + r_0` (`r_0 = 2h_0` even, `q_0` odd) and
`x_i = q_i·p + r_i`, the reduction mod `x_0` acts on `A·p + e` as
`A·p + e ≡ (A mod q_0)·p + (e − ⌊A/q_0⌋·r_0)` (`cls_mul_add`). Both distributions are then
`b·p + m + 2(r + t)` with `b` a function of `S` and a small shift `t` of the noise:

1. the shifts `t` (`|t| ≤ (3τ+2)·2^ρ`) are drowned by `r ← (−2^{ρ'}, 2^{ρ'})`
   (`tv_icoU_translate`);
2. the quotients `b = (2Σ_S q_i) mod q_0` and `b' = (q* + 2Σ_S q_i) mod q_0` are bijective
   images (`q_0` odd) of `σ_S = Σ_{i∈S} q_i mod q_0`, so each is within
   `δ = d(σ_S, U_{ℤ_{q_0}})` of uniform.

Result: `d(C_pk(x*), Encrypt(pk, m)) ≤ 2δ + 4(6τ+2)·2^ρ / (2^{ρ'+1} − 1)`.

**On "with overwhelming probability over pk".** The sketch obtains `δ` small from
Lemma 4.4, which assumes `q_1, …, q_τ` uniform in `ℤ_{q_0}`. In KeyGen the `q_i` are
uniform in `[0, 2^γ/p)` and conditioned on `x_0` being the largest sample, so they are
uniform mod `q_0` only approximately; the lemma above isolates `δ` as the quantity that must
be bounded for a given key distribution (Lemma 4.4 bounds its average when the `q_i` are
uniform mod `q_0`).
-/

namespace FheSchemes.DGHV

open PMF ApproxGCD Finset

variable {τ : ℕ}

/-- The noise `r ← ℤ ∩ (−2^ρ, 2^ρ)` is the interval `[−(2^ρ − 1), 2^ρ)`. -/
theorem noise_eq_icoU (ρ : ℕ) : noise ρ = icoU (-(2 ^ ρ - 1)) (rCount ρ) := by
  unfold noise icoU noiseOf; congr 1; funext j; ring

/-- Shifting the noise inside any post-processing: distance `≤ 4T/(2^{ρ+1} − 1)` when every
shift has `|t| ≤ T`. -/
theorem tv_noise_shift {γ α : Type*} (ρ : ℕ) (P : PMF γ) (B t : γ → ℤ) (T : ℕ)
    (ht : ∀ x, (t x).natAbs ≤ T) (F : ℤ → ℤ → α) :
    tv (P.bind fun x => (noise ρ).map fun r => F (B x) (r + t x))
      ((P.map B).bind fun b => (noise ρ).map fun r => F b r) ≤
      ((4 * T : ℕ) : ENNReal) / (rCount ρ : ℕ) := by
  rw [bind_map]
  refine tv_bind_right _ _ _ fun x _ => ?_
  have e : (noise ρ).map (fun r => F (B x) (r + t x)) =
      ((noise ρ).map (· + t x)).map (F (B x)) := by rw [map_comp]; rfl
  rw [e, Function.comp_apply]
  refine (tv_map _ _ _).trans ?_
  rw [noise_eq_icoU, icoU_map_add]
  refine (tv_icoU_translate _ _ _).trans ?_
  exact ENNReal.div_le_div_right (by exact_mod_cast (by have := ht x; omega)) _

/-- Reduction mod `x_0 = q_0·p + r_0`: `A·p + e ≡ (A mod q_0)·p + (e − ⌊A/q_0⌋·r_0)`. -/
lemma cls_mul_add {x0 q0 r0 : ℤ} {p : ℕ} (hx0 : x0 = q0 * p + r0) (hx0pos : 0 < x0)
    (A e : ℤ) : ((A * p + e : ℤ) : ZMod x0.toNat) =
      (((A % q0) * p + (e - (A / q0) * r0) : ℤ) : ZMod x0.toNat) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Int.toNat_of_nonneg hx0pos.le]
  refine ⟨-(A / q0), ?_⟩
  have := Int.emod_add_mul_ediv A q0
  rw [hx0]
  linear_combination (p : ℤ) * this

/-- **Definition** (`Encrypt(pk, m)` as a distribution: `S ⊆_R {1,…,τ}`,
`r ← (−2^{ρ'}, 2^{ρ'})`). -/
noncomputable def encDist (pk : PublicKey τ) (ρ' : ℕ) (m : ZMod 2) : PMF ℤ :=
  (uniform (Finset (Fin τ))).bind fun S => (noise ρ').map fun r => enc pk m S r

/-- **Definition** (`C_pk(x*)`, [DGHV10, Lemma 4.3] with the `2Σ x_i` of Learn-LSB line 3). -/
noncomputable def cDist (pk : PublicKey τ) (ρ' : ℕ) (xs : ℤ) : PMF ℤ :=
  (uniform (Finset (Fin τ))).bind fun S => (noise ρ').map fun r =>
    centered (((xs + 2 * r + 2 * ∑ i ∈ S, pk.x i : ℤ)) : ZMod pk.x0.toNat)

section

variable {p : ℕ} (pk : PublicKey τ) (q0 h0 : ℤ) (q rr : Fin τ → ℤ)

/-- `Σ_{i∈S} q_i ∈ ℤ_{q_0}`: the quantity whose uniformity Lemma 4.4 controls. -/
noncomputable def sigmaDist [NeZero q0.toNat] : PMF (ZMod q0.toNat) :=
  (uniform (Finset (Fin τ))).map fun S => ∑ i ∈ S, (q i : ZMod q0.toNat)

lemma abs_sum_le_card (S : Finset (Fin τ)) {ρ : ℕ} (hr : ∀ i, |rr i| ≤ 2 ^ ρ) :
    |∑ i ∈ S, rr i| ≤ τ * 2 ^ ρ := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => hr i).trans ?_)
  rw [nsmul_eq_mul]
  have : (#S : ℤ) ≤ τ := by exact_mod_cast (card_le_univ S).trans (by simp)
  exact mul_le_mul_of_nonneg_right this (by positivity)

lemma sum_q_bounds (S : Finset (Fin τ)) (hq0 : 0 ≤ q0) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ q0) :
    0 ≤ ∑ i ∈ S, q i ∧ ∑ i ∈ S, q i ≤ τ * q0 := by
  refine ⟨sum_nonneg fun i _ => (hq i).1, (sum_le_card_nsmul _ _ _ fun i _ => (hq i).2).trans ?_⟩
  rw [nsmul_eq_mul]
  have : (#S : ℤ) ≤ τ := by exact_mod_cast (card_le_univ S).trans (by simp)
  exact mul_le_mul_of_nonneg_right this hq0

/-- `⌊A/q_0⌋ ∈ [0, k]` for `0 ≤ A ≤ k·q_0`. -/
lemma ediv_bounds {A q0 k : ℤ} (hq0 : 0 < q0) (h0 : 0 ≤ A) (h1 : A ≤ k * q0) :
    0 ≤ A / q0 ∧ A / q0 ≤ k := by
  refine ⟨Int.ediv_nonneg h0 hq0.le, ?_⟩
  have := Int.ediv_mul_le A hq0.ne'
  exact le_of_mul_le_mul_right (this.trans h1) hq0

/-- The quotient `(c + u·Σ_S q_i) mod q_0` for a unit `u` is within `δ` of uniform. -/
lemma tv_quot_le [NeZero q0.toNat] (hq0 : 0 < q0) (c : ℤ) (u : (ZMod q0.toNat)ˣ) (uz : ℤ)
    (hu : ((uz : ℤ) : ZMod q0.toNat) = u) :
    tv ((uniform (Finset (Fin τ))).map fun S => (c + uz * ∑ i ∈ S, q i) % q0)
      (icoU 0 q0.toNat) ≤ tv (sigmaDist q0 q) (uniform (ZMod q0.toNat)) := by
  have hq0' : ((q0.toNat : ℕ) : ℤ) = q0 := Int.toNat_of_nonneg hq0.le
  let e : ZMod q0.toNat ≃ ZMod q0.toNat := (Units.mulLeft u).trans (Equiv.addLeft (c : ZMod q0.toNat))
  have h1 : (uniform (Finset (Fin τ))).map (fun S => (c + uz * ∑ i ∈ S, q i) % q0) =
      ((sigmaDist q0 q).map e).map fun z => ((z.val : ℕ) : ℤ) := by
    rw [sigmaDist, map_comp, map_comp]
    congr 1; funext S
    simp only [Function.comp_apply, e, Equiv.trans_apply, Units.mulLeft_apply, Equiv.coe_addLeft]
    have : ((c : ZMod q0.toNat) + (u : ZMod q0.toNat) * ∑ i ∈ S, (q i : ZMod q0.toNat)) =
        (((c + uz * ∑ i ∈ S, q i : ℤ)) : ZMod q0.toNat) := by rw [← hu]; push_cast; ring
    rw [this, ZMod.val_intCast, hq0']
  rw [h1, ← uniform_zmod_map_val]
  exact (tv_map _ _ _).trans (tv_map_equiv_uniform _ e)

/-- **Lemma 4.3** ([DGHV10, §4.1.1], precise form for a fixed public key; see the module
docstring). Let `x_0 = q_0·p + 2h_0 > 0` with `q_0` odd, `x_i = q_i·p + r_i` with
`0 ≤ q_i ≤ q_0`, `|r_i|, |h_0| ≤ 2^ρ`, and `x* = q*·p + (m + 2s)` with `0 ≤ q* ≤ q_0`,
`|s| ≤ 2^ρ`. Then
`d(C_pk(x*), Encrypt(pk, m)) ≤ 2·d(σ_S, U_{ℤ_{q_0}}) + 4(6τ+2)·2^ρ/(2^{ρ'+1} − 1)`. -/
theorem lemma_4_3 [NeZero q0.toNat] {ρ ρ' : ℕ} (hx0pos : 0 < pk.x0)
    (hx0 : pk.x0 = q0 * p + 2 * h0) (hx : ∀ i, pk.x i = q i * p + rr i) (hodd : Odd q0)
    (hh0 : |h0| ≤ 2 ^ ρ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ q0) (hr : ∀ i, |rr i| ≤ 2 ^ ρ)
    (m : ZMod 2) (qs s : ℤ) (hqs : 0 ≤ qs ∧ qs ≤ q0) (hs : |s| ≤ 2 ^ ρ) :
    tv (cDist pk ρ' (qs * p + ((m.val : ℤ) + 2 * s))) (encDist pk ρ' m) ≤
      2 * tv (sigmaDist q0 q) (uniform (ZMod q0.toNat)) +
        ((4 * ((6 * τ + 2) * 2 ^ ρ) : ℕ) : ENNReal) / (rCount ρ' : ℕ) := by
  have hq0 : 0 < q0 := by
    have := NeZero.ne q0.toNat; omega
  -- the common post-processing
  set Φ : ℤ → ℤ → ℤ := fun b e =>
    centered (((b * p + ((m.val : ℤ) + 2 * e)) : ℤ) : ZMod pk.x0.toNat) with hΦ
  set A : Finset (Fin τ) → ℤ := fun S => 2 * ∑ i ∈ S, q i
  set A' : Finset (Fin τ) → ℤ := fun S => qs + 2 * ∑ i ∈ S, q i
  set tE : Finset (Fin τ) → ℤ := fun S => ∑ i ∈ S, rr i - A S / q0 * h0
  set tC : Finset (Fin τ) → ℤ := fun S => s + ∑ i ∈ S, rr i - A' S / q0 * h0
  have hsumx : ∀ S : Finset (Fin τ), ∑ i ∈ S, pk.x i = (∑ i ∈ S, q i) * p + ∑ i ∈ S, rr i :=
    fun S => by rw [sum_congr rfl fun i _ => hx i, sum_add_distrib, sum_mul]
  have hE : encDist pk ρ' m = (uniform (Finset (Fin τ))).bind fun S =>
      (noise ρ').map fun r => Φ (A S % q0) (r + tE S) := by
    unfold encDist
    congr 1; funext S; congr 1; funext r
    simp only [enc, hΦ]
    congr 1
    rw [hsumx, show ((m.val : ℤ) + 2 * r + 2 * ((∑ i ∈ S, q i) * p + ∑ i ∈ S, rr i)) =
      A S * p + ((m.val : ℤ) + 2 * r + 2 * ∑ i ∈ S, rr i) by simp only [A]; ring,
      cls_mul_add hx0 hx0pos]
    congr 1; simp only [tE]; ring
  have hC : cDist pk ρ' (qs * p + ((m.val : ℤ) + 2 * s)) = (uniform (Finset (Fin τ))).bind
      fun S => (noise ρ').map fun r => Φ (A' S % q0) (r + tC S) := by
    unfold cDist
    congr 1; funext S; congr 1; funext r
    simp only [hΦ]
    congr 1
    rw [hsumx, show (qs * p + ((m.val : ℤ) + 2 * s) + 2 * r +
        2 * ((∑ i ∈ S, q i) * p + ∑ i ∈ S, rr i)) =
      A' S * p + ((m.val : ℤ) + 2 * s + 2 * r + 2 * ∑ i ∈ S, rr i) by simp only [A']; ring,
      cls_mul_add hx0 hx0pos]
    congr 1; simp only [tC]; ring
  -- bounds on the shifts
  have h2ρ : (0 : ℤ) ≤ 2 ^ ρ := by positivity
  have hTE : ∀ S, (tE S).natAbs ≤ 3 * τ * 2 ^ ρ := fun S => by
    have hsq := sum_q_bounds q0 q S hq0.le hq
    have hk := ediv_bounds hq0 (by simp only [A]; linarith) (show A S ≤ (2 * τ) * q0 by
      simp only [A]; linarith)
    have hrs := abs_sum_le_card rr S hr
    have hkh : |A S / q0 * h0| ≤ (2 * τ) * 2 ^ ρ := by
      rw [abs_mul, abs_of_nonneg hk.1]
      exact mul_le_mul hk.2 hh0 (abs_nonneg _) (by positivity)
    have : |tE S| ≤ 3 * τ * 2 ^ ρ := by
      simp only [tE]; refine (abs_sub _ _).trans ?_; linarith
    have h' : ((tE S).natAbs : ℤ) ≤ 3 * τ * 2 ^ ρ := by rw [Int.natCast_natAbs]; exact this
    exact_mod_cast h'
  have hTC : ∀ S, (tC S).natAbs ≤ (3 * τ + 2) * 2 ^ ρ := fun S => by
    have hsq := sum_q_bounds q0 q S hq0.le hq
    have hk := ediv_bounds hq0 (by simp only [A']; linarith) (show A' S ≤ (2 * τ + 1) * q0 by
      simp only [A']; linarith)
    have hrs := abs_sum_le_card rr S hr
    have hkh : |A' S / q0 * h0| ≤ (2 * τ + 1) * 2 ^ ρ := by
      rw [abs_mul, abs_of_nonneg hk.1]
      exact mul_le_mul hk.2 hh0 (abs_nonneg _) (by positivity)
    have : |tC S| ≤ (3 * τ + 2) * 2 ^ ρ := by
      simp only [tC]
      refine (abs_sub _ _).trans ?_
      have := abs_add_le s (∑ i ∈ S, rr i)
      linarith
    have h' : ((tC S).natAbs : ℤ) ≤ (3 * τ + 2) * 2 ^ ρ := by rw [Int.natCast_natAbs]; exact this
    exact_mod_cast h'
  -- the hybrids
  set K : ℤ → PMF ℤ := fun b => (noise ρ').map fun r => Φ b r
  have s1 := tv_noise_shift ρ' (uniform (Finset (Fin τ))) (fun S => A' S % q0) tC _ hTC Φ
  have s3 := tv_noise_shift ρ' (uniform (Finset (Fin τ))) (fun S => A S % q0) tE _ hTE Φ
  have hunit : IsUnit ((2 : ℤ) : ZMod q0.toNat) := by
    rw [Int.cast_ofNat, ← Nat.cast_ofNat, ZMod.isUnit_iff_coprime]
    obtain ⟨k, hk⟩ := hodd
    exact Nat.coprime_two_left.mpr ⟨k.toNat, by omega⟩
  have hB : tv ((uniform (Finset (Fin τ))).map fun S => A S % q0) (icoU 0 q0.toNat) ≤
      tv (sigmaDist q0 q) (uniform (ZMod q0.toNat)) := by
    have := tv_quot_le q0 q hq0 0 hunit.unit 2 (by simp)
    simpa [A] using this
  have hB' : tv ((uniform (Finset (Fin τ))).map fun S => A' S % q0) (icoU 0 q0.toNat) ≤
      tv (sigmaDist q0 q) (uniform (ZMod q0.toNat)) :=
    tv_quot_le q0 q hq0 qs hunit.unit 2 (by simp)
  have smid : tv (((uniform (Finset (Fin τ))).map fun S => A' S % q0).bind K)
      (((uniform (Finset (Fin τ))).map fun S => A S % q0).bind K) ≤
      2 * tv (sigmaDist q0 q) (uniform (ZMod q0.toNat)) := by
    refine (tv_bind_left _ _ _).trans ?_
    refine (tv_triangle _ (icoU 0 q0.toNat) _).trans ?_
    rw [two_mul, tv_comm (icoU 0 q0.toNat)]
    exact add_le_add hB' hB
  rw [hC, hE]
  calc _ ≤ tv _ (((uniform (Finset (Fin τ))).map fun S => A' S % q0).bind K) +
        tv (((uniform (Finset (Fin τ))).map fun S => A' S % q0).bind K) _ := tv_triangle _ _ _
    _ ≤ tv _ (((uniform (Finset (Fin τ))).map fun S => A' S % q0).bind K) +
        (tv (((uniform (Finset (Fin τ))).map fun S => A' S % q0).bind K)
          (((uniform (Finset (Fin τ))).map fun S => A S % q0).bind K) +
         tv (((uniform (Finset (Fin τ))).map fun S => A S % q0).bind K) _) := by
        gcongr; exact tv_triangle _ _ _
    _ ≤ ((4 * ((3 * τ + 2) * 2 ^ ρ) : ℕ) : ENNReal) / (rCount ρ' : ℕ) +
        (2 * tv (sigmaDist q0 q) (uniform (ZMod q0.toNat)) +
          ((4 * (3 * τ * 2 ^ ρ) : ℕ) : ENNReal) / (rCount ρ' : ℕ)) := by
        exact add_le_add s1 (add_le_add smid (by rw [tv_comm]; exact s3))
    _ = _ := by
        rw [add_left_comm, ENNReal.div_add_div_same, ← Nat.cast_add]
        congr 3; ring

end

end FheSchemes.DGHV
