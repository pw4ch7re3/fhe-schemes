/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Leveled.Security
import FheSchemes.Schemes.DGHV.Security.Lemma43

/-!
# The statistical steps of [CNT12, Theorem 4]

[CNT12, §5.5, proof of Theorem 4]: "The output of `Encrypt'(sk, j, m)` is simulated by
returning `c = m·z + r + 2Σ_{i∈S} x_i mod x_0` where `r ← ℤ ∩ (−2^{ρ'}, 2^{ρ'})` and `z` is
from the Decisional Approximate GCD instance. As in [9] one can show using the left-over hash
lemma that this provides a statistically close simulation of `Encrypt'(sk, j, m)` when
`b = 1`. With the same argument we have that the adversary gets no information about `m` when
`b = 0`."

`Encrypt'(sk, j, m) = m·⌊2^j·p/2^{η+1}⌉ + r + q·p` with `q ← [0, q_0)` (`encSpecialDist`)
is not reduced mod `x_0`, so "mod `x_0`" must return a representative that `Encrypt'` itself
could output: we take the one in the window `[1 − 2^{ρ'}, 1 − 2^{ρ'} + x_0)` (`liftW`), which
contains every output of `Encrypt'` once `off + 2·2^{ρ'} + 2·2^ρ ≤ p` (`liftW_encSpecial`).

`sim_close` (fixed public key, as in [DGHV10, Lemma 4.3]): for an instance
`z = q_z·p + r_z + off` (`off = b·⌊2^j·p/2^{η+1}⌉`),
`d(Sim(z, m), Encrypt'_{off}(m)) ≤ d(σ_S, U_{ℤ_{q_0}}) + 4T/(2^{ρ'+1} − 1)` with
`T = (2K + 6τ + 1)·2^ρ` (`0 ≤ q_z ≤ K·q_0`). The two steps are those of the paper: the
quotient `(m·q_z + 2Σ_S q_i) mod q_0` is a bijective image of `σ_S = Σ_S q_i mod q_0`
(left-over hash lemma, `tv_quot_le`), and the noise `r` drowns `m·r_z + 2Σ_S r_i` and the
correction `−2⌊A/q_0⌋·h_0` from reducing mod `x_0 = q_0·p + 2h_0` (`tv_noise_shift`).

* `b = 1` (`off = ⌊2^j·p/2^{η+1}⌉`): the simulation is close to `Encrypt'(sk, j, m)`;
* `b = 0` (`off = 0`): `Encrypt'_0(m) = r + q·p` does not depend on `m`, so
  `d(Sim(z, 0), Sim(z, 1)) ≤ 2(d(σ_S, U) + 4T/(2^{ρ'+1} − 1))` (`sim_indist`).
-/

namespace FheSchemes.DGHV.CNT12

open PMF ApproxGCD Finset

variable {τ : ℕ}

/-- The representative of `v mod x_0` in the window `[lo, lo + x_0)`. -/
def liftW (x0 lo v : ℤ) : ℤ := lo + (((v - lo : ℤ) : ZMod x0.toNat).val : ℤ)

lemma liftW_congr {x0 lo v v' : ℤ} (h : ((v : ℤ) : ZMod x0.toNat) = ((v' : ℤ) : ZMod x0.toNat)) :
    liftW x0 lo v = liftW x0 lo v' := by
  unfold liftW; push_cast; rw [h]

lemma liftW_self {x0 lo v : ℤ} (h0 : lo ≤ v) (h1 : v < lo + x0) : liftW x0 lo v = v := by
  unfold liftW
  have hx0 : 0 < x0 := by omega
  have : NeZero x0.toNat := ⟨by omega⟩
  rw [ZMod.val_intCast, Int.toNat_of_nonneg hx0.le, Int.emod_eq_of_lt (by omega) (by omega)]
  ring

/-- **Definition** (`Encrypt'` as a distribution, [CNT12, §5.5]): `q ← ℤ ∩ [0, q_0)`,
`r ← ℤ ∩ (−2^{ρ'}, 2^{ρ'})`, `c = m·off + r + q·p`. -/
noncomputable def encSpecialDist (p : ℕ) (q0 : ℤ) [NeZero q0.toNat] (ρ' : ℕ) (off m : ℤ) :
    PMF ℤ :=
  (icoU 0 q0.toNat).bind fun q => (noise ρ').map fun r => encSpecial p off m r q

/-- **Definition** (the simulator of [CNT12, Theorem 4, proof]): `S ⊆_R {1,…,τ}`,
`r ← ℤ ∩ (−2^{ρ'}, 2^{ρ'})`, `c = m·z + r + 2Σ_{i∈S} x_i mod x_0`, returned in the window
`[1 − 2^{ρ'}, 1 − 2^{ρ'} + x_0)`. -/
noncomputable def simDist (pk : DGHV.PublicKey τ) (ρ' : ℕ) (z m : ℤ) : PMF ℤ :=
  (uniform (Finset (Fin τ))).bind fun S => (noise ρ').map fun r =>
    liftW pk.x0 (1 - 2 ^ ρ') (m * z + r + 2 * ∑ i ∈ S, pk.x i)

lemma bind_congr_supp {α β : Type*} (P : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ P.support, f a = g a) : P.bind f = P.bind g := by
  ext b
  rw [bind_apply, bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ P.support
  · rw [h a ha]
  · rw [(P.apply_eq_zero_iff a).mpr ha, zero_mul, zero_mul]

lemma map_congr_supp {α β : Type*} (P : PMF α) (f g : α → β)
    (h : ∀ a ∈ P.support, f a = g a) : P.map f = P.map g := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact bind_congr_supp P _ _ fun a ha => by rw [Function.comp_apply, Function.comp_apply, h a ha]

lemma mem_support_icoU {n : ℕ} [NeZero n] {q : ℤ} (h : q ∈ (icoU 0 n).support) :
    0 ≤ q ∧ q < n := by
  rw [icoU, support_map] at h
  obtain ⟨i, -, rfl⟩ := h
  simp only [zero_add]
  exact ⟨by positivity, by exact_mod_cast i.isLt⟩

/-- Every output of `Encrypt'` lies in the window, so it is its own representative. -/
lemma liftW_encSpecial {p : ℕ} {q0 h0 x0 : ℤ} {ρ ρ' : ℕ} (hx0 : x0 = q0 * p + 2 * h0)
    (hh0 : |h0| ≤ 2 ^ ρ) {off m q r : ℤ} (hoff : 0 ≤ off) (hm : 0 ≤ m ∧ m ≤ 1)
    (hwin : off + 2 * 2 ^ ρ' + 2 * 2 ^ ρ ≤ p) (hq : 0 ≤ q ∧ q < q0) (hr : |r| < 2 ^ ρ') :
    liftW x0 (1 - 2 ^ ρ') (encSpecial p off m r q) = encSpecial p off m r q := by
  unfold encSpecial
  have hmo : 0 ≤ m * off ∧ m * off ≤ off :=
    ⟨mul_nonneg hm.1 hoff, by nlinarith⟩
  have hqp : 0 ≤ q * p ∧ q * p ≤ (q0 - 1) * p :=
    ⟨mul_nonneg hq.1 (by positivity), mul_le_mul_of_nonneg_right (by omega) (by positivity)⟩
  have := abs_lt.mp hr
  have := abs_le.mp hh0
  refine liftW_self (by linarith) ?_
  rw [hx0]
  nlinarith

/-- **The simulation is statistically close** ([CNT12, Theorem 4, proof], fixed public key):
`d(Sim(z, m), Encrypt'_{off}(m)) ≤ d(σ_S, U_{ℤ_{q_0}}) + 4T/(2^{ρ'+1} − 1)`,
`T = (2K + 6τ + 1)·2^ρ`, for `z = q_z·p + r_z + off`. -/
theorem sim_close {p : ℕ} (pk : DGHV.PublicKey τ) (q0 h0 : ℤ) [NeZero q0.toNat]
    (q rr : Fin τ → ℤ) {ρ ρ' K : ℕ} (hx0pos : 0 < pk.x0)
    (hx0 : pk.x0 = q0 * p + 2 * h0) (hx : ∀ i, pk.x i = q i * p + rr i) (hodd : Odd q0)
    (hh0 : |h0| ≤ 2 ^ ρ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ q0) (hr : ∀ i, |rr i| ≤ 2 ^ ρ)
    (m : ℤ) (hm : 0 ≤ m ∧ m ≤ 1) (qz rz off : ℤ) (hqz : 0 ≤ qz ∧ qz ≤ K * q0)
    (hrz : |rz| ≤ 2 ^ ρ) (hoff : 0 ≤ off) (hwin : off + 2 * 2 ^ ρ' + 2 * 2 ^ ρ ≤ p) :
    tv (simDist pk ρ' (qz * p + rz + off) m) (encSpecialDist p q0 ρ' off m) ≤
      tv (DGHV.sigmaDist q0 q) (uniform (ZMod q0.toNat)) +
        ((4 * ((2 * K + 6 * τ + 1) * 2 ^ ρ) : ℕ) : ENNReal) / (rCount ρ' : ℕ) := by
  have hq0 : 0 < q0 := by
    have := NeZero.ne q0.toNat; omega
  set Φ : ℤ → ℤ → ℤ := fun b e => liftW pk.x0 (1 - 2 ^ ρ') (b * p + (m * off + e)) with hΦ
  set A : Finset (Fin τ) → ℤ := fun S => m * qz + 2 * ∑ i ∈ S, q i
  set t : Finset (Fin τ) → ℤ := fun S => m * rz + 2 * ∑ i ∈ S, rr i - A S / q0 * (2 * h0)
  have hsumx : ∀ S : Finset (Fin τ), ∑ i ∈ S, pk.x i = (∑ i ∈ S, q i) * p + ∑ i ∈ S, rr i :=
    fun S => by rw [sum_congr rfl fun i _ => hx i, sum_add_distrib, sum_mul]
  have hS : simDist pk ρ' (qz * p + rz + off) m = (uniform (Finset (Fin τ))).bind fun S =>
      (noise ρ').map fun r => Φ (A S % q0) (r + t S) := by
    unfold simDist
    congr 1; funext S; congr 1; funext r
    simp only [hΦ]
    refine liftW_congr ?_
    rw [hsumx, show m * (qz * p + rz + off) + r + 2 * ((∑ i ∈ S, q i) * p + ∑ i ∈ S, rr i) =
      A S * p + (m * off + r + m * rz + 2 * ∑ i ∈ S, rr i) by simp only [A]; ring,
      DGHV.cls_mul_add hx0 hx0pos]
    congr 1; simp only [t]; ring
  have hE : encSpecialDist p q0 ρ' off m = (icoU 0 q0.toNat).bind fun b =>
      (noise ρ').map fun r => Φ b r := by
    unfold encSpecialDist
    refine bind_congr_supp _ _ _ fun b hb => map_congr_supp _ _ _ fun r hr => ?_
    have hb' := mem_support_icoU hb
    rw [Int.toNat_of_nonneg hq0.le] at hb'
    simp only [hΦ]
    rw [show b * p + (m * off + r) = encSpecial p off m r b by unfold encSpecial; ring]
    exact (liftW_encSpecial hx0 hh0 hoff hm hwin hb' (mem_support_noise hr)).symm
  -- the shift bound
  have hT : ∀ S, (t S).natAbs ≤ (2 * K + 6 * τ + 1) * 2 ^ ρ := fun S => by
    have hsq := DGHV.sum_q_bounds q0 q S hq0.le hq
    have hmq : 0 ≤ m * qz ∧ m * qz ≤ K * q0 := ⟨mul_nonneg hm.1 hqz.1, by nlinarith⟩
    have hk := DGHV.ediv_bounds hq0 (show 0 ≤ A S by simp only [A]; linarith)
      (show A S ≤ (K + 2 * τ) * q0 by simp only [A]; linarith)
    have hrs := DGHV.abs_sum_le_card rr S hr
    have hkh : |A S / q0 * (2 * h0)| ≤ 2 * ((K + 2 * τ) * 2 ^ ρ) := by
      rw [abs_mul, abs_of_nonneg hk.1, abs_mul, abs_two]
      have := mul_le_mul hk.2 hh0 (abs_nonneg _) (by positivity)
      linarith
    have hmr : |m * rz| ≤ 2 ^ ρ := by
      rw [abs_mul, abs_of_nonneg hm.1]; nlinarith [abs_nonneg rz]
    have : |t S| ≤ (2 * K + 6 * τ + 1) * 2 ^ ρ := by
      simp only [t]
      refine (abs_sub _ _).trans ?_
      have := abs_add_le (m * rz) (2 * ∑ i ∈ S, rr i)
      rw [abs_mul (2 : ℤ), abs_two] at this
      linarith
    have h' : ((t S).natAbs : ℤ) ≤ (2 * K + 6 * τ + 1) * 2 ^ ρ := by
      rw [Int.natCast_natAbs]; exact this
    exact_mod_cast h'
  have s1 := DGHV.tv_noise_shift ρ' (uniform (Finset (Fin τ))) (fun S => A S % q0) t _ hT Φ
  have hunit : IsUnit ((2 : ℤ) : ZMod q0.toNat) := by
    rw [Int.cast_ofNat, ← Nat.cast_ofNat, ZMod.isUnit_iff_coprime]
    obtain ⟨k, hk⟩ := hodd
    exact Nat.coprime_two_left.mpr ⟨k.toNat, by omega⟩
  have hB : tv ((uniform (Finset (Fin τ))).map fun S => A S % q0) (icoU 0 q0.toNat) ≤
      tv (DGHV.sigmaDist q0 q) (uniform (ZMod q0.toNat)) :=
    DGHV.tv_quot_le q0 q hq0 (m * qz) hunit.unit 2 (by simp)
  rw [hS, hE]
  calc _ ≤ tv _ (((uniform (Finset (Fin τ))).map fun S => A S % q0).bind fun b =>
          (noise ρ').map fun r => Φ b r) +
        tv (((uniform (Finset (Fin τ))).map fun S => A S % q0).bind fun b =>
          (noise ρ').map fun r => Φ b r) _ := tv_triangle _ _ _
    _ ≤ _ := by
        rw [add_comm]
        exact add_le_add ((tv_bind_left _ _ _).trans hB) s1

/-- **`b = 0`: the adversary gets no information about `m`** ([CNT12, Theorem 4, proof]):
for `z = q_z·p + r_z`, `d(Sim(z, 0), Sim(z, 1)) ≤ 2(d(σ_S, U) + 4T/(2^{ρ'+1} − 1))`. -/
theorem sim_indist {p : ℕ} (pk : DGHV.PublicKey τ) (q0 h0 : ℤ) [NeZero q0.toNat]
    (q rr : Fin τ → ℤ) {ρ ρ' K : ℕ} (hx0pos : 0 < pk.x0)
    (hx0 : pk.x0 = q0 * p + 2 * h0) (hx : ∀ i, pk.x i = q i * p + rr i) (hodd : Odd q0)
    (hh0 : |h0| ≤ 2 ^ ρ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ q0) (hr : ∀ i, |rr i| ≤ 2 ^ ρ)
    (qz rz : ℤ) (hqz : 0 ≤ qz ∧ qz ≤ K * q0) (hrz : |rz| ≤ 2 ^ ρ)
    (hwin : (2 * 2 ^ ρ' + 2 * 2 ^ ρ : ℤ) ≤ p) :
    tv (simDist pk ρ' (qz * p + rz) 0) (simDist pk ρ' (qz * p + rz) 1) ≤
      2 * (tv (DGHV.sigmaDist q0 q) (uniform (ZMod q0.toNat)) +
        ((4 * ((2 * K + 6 * τ + 1) * 2 ^ ρ) : ℕ) : ENNReal) / (rCount ρ' : ℕ)) := by
  have hw : (0 : ℤ) + 2 * 2 ^ ρ' + 2 * 2 ^ ρ ≤ p := by simpa using hwin
  have e0 := sim_close pk q0 h0 q rr hx0pos hx0 hx hodd hh0 hq hr 0 (by norm_num) qz rz 0
    hqz hrz le_rfl hw
  have e1 := sim_close pk q0 h0 q rr hx0pos hx0 hx hodd hh0 hq hr 1 (by norm_num) qz rz 0
    hqz hrz le_rfl hw
  have he : encSpecialDist p q0 ρ' 0 0 = encSpecialDist p q0 ρ' 0 1 := by
    simp [encSpecialDist, encSpecial]
  simp only [add_zero] at e0 e1
  rw [he] at e0
  refine (tv_triangle _ (encSpecialDist p q0 ρ' 0 1) _).trans ?_
  rw [two_mul, tv_comm (encSpecialDist p q0 ρ' 0 1)]
  exact add_le_add e0 e1

end FheSchemes.DGHV.CNT12
