/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Security.L12Sim
import FheSchemes.Schemes.DGHV.Variants.QuadraticKeyTheorem41

/-!
# The solver of [CLT13, Lemma 12]: Learn-LSB with `A_1`, binary GCD, check

"From an algorithm `A_1` solving the 1-decisional-Approximate-GCD problem one can build a
similar 'high-accuracy LSB predictor' for given `z` computing `[z mod p]_2`. Then such
'high-accuracy LSB predictor' is used to obtain a Binary GCD algorithm for integers of the form
`z = q·p + r` for small `r`, which eventually enables to recover `p`." ([CLT13, App. C])

As for [CMNT11, Theorem 4.1] (whose runs and sample layout we reuse): one run takes a block of
`2β` pool samples, a pair `(z_1, z_2)` and `L` check samples; Learn-LSB votes with
`A_1`'s bit guess on the simulated view (`simView`) of `z + m`.

* `learnLSB_errL12`: on a pool with `d(Σ_S q_j mod q_0, U) ≤ t` and an `A_1` whose bit guess
  succeeds with probability `≥ 1/2 + η_A + δ`, Learn-LSB errs with probability `≤ (1 − 2η_A²)^k`
  on every `q·p + r`, `|r| ≤ R`, provided `(N + 1)(t + 4(R + 2β·2^{ρ_s})/(2^{ρ+1} − 1)) ≤ δ`.
-/

namespace FheSchemes.BatchDGHV.L12

open PMF Finset ApproxGCD FheSchemes.DGHV FheSchemes.DGHV.CMNT11 BinaryGCD OComp

variable {β N : ℕ} {σ : Type*}

/-- The `2β` key samples of a run as one pool `x_0, …, x_{2β−1}`. -/
def pool (key : Fin β → Fin 2 → ℤ) (j : Fin (β * 2)) : ℤ :=
  key (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

/-- The Learn-LSB oracle of a run. -/
noncomputable def lsbL12 (ρ k : ℕ) (A : EFDecAdversary 1 N σ) (flip : Bool) (x0 : ℤ)
    (key : Fin β → Fin 2 → ℤ) : ℤ → PMF (ZMod 2) :=
  learnLSBOf (simView ρ x0 (pool key) A) (guessBit A flip x0) k

/-- **Learn-LSB with `A_1` is a reliable parity oracle** on a good pool. -/
theorem learnLSB_errL12 {q0 p : ℕ} (hm : CRTModuli (mods q0 (fun _ : Fin 1 => p))) [NeZero q0]
    (hodd : Odd q0) (hp : Odd p) {ρ ρs R : ℕ} (hR1 : 1 ≤ R) (hR : 2 * R < p)
    {key : Fin β → Fin 2 → ℤ} {q rr : Fin (β * 2) → ℤ}
    (hx : ∀ j, pool key j = q j * p + rr j) (hr : ∀ j, |rr j| ≤ 2 ^ ρs)
    (A : EFDecAdversary 1 N σ) (flip : Bool) {t δ ηA : ℝ}
    (ht : (tv (sigmaDist (q0 : ℤ) q) (uniform (ZMod (q0 : ℤ).toNat))).toReal ≤ t)
    (htδ : (N + 1) * (t + 4 * (R + β * 2 * 2 ^ ρs) / (rCount ρ : ℝ)) ≤ δ)
    (hηA0 : 0 ≤ ηA) (hηA1 : ηA ≤ 1 / 2)
    (hsucc : 1 / 2 + ηA + δ ≤ succOf (realView ρ q0 p A) (guessBit A flip ((q0 : ℤ) * p)))
    (k Q : ℕ) (z : ℤ) (hz : GoodQ p R Q z) :
    prob (lsbL12 ρ k A flip ((q0 * p : ℕ) : ℤ) key z) {b | b ≠ ((qp p z : ℤ) : ZMod 2)} ≤
      (1 - 2 * ηA ^ 2) ^ k := by
  obtain ⟨qn, -, r, rfl, hrR⟩ := hz
  have hpos : 0 < p := hp.pos
  rw [qp_mul_add hpos (qn : ℤ) r (by
    have : 2 * (R : ℤ) < p := by exact_mod_cast hR
    linarith)]
  have hx0 : ((q0 * p : ℕ) : ℤ) = (q0 : ℤ) * p := by push_cast; ring
  unfold lsbL12
  rw [hx0]
  refine learnLSBOf_correct (realView ρ q0 p A) (simView ρ ((q0 : ℤ) * p) (pool key) A)
    (guessBit A flip ((q0 : ℤ) * p)) hp (qn : ℤ) r (fun m => ?_) hηA0 hηA1 hsucc k
  set m' : ZMod 2 := (r : ZMod 2) + m
  have hcast : (((m'.val : ℤ)) : ZMod 2) = ((r + (m.val : ℤ) : ℤ) : ZMod 2) := by
    push_cast; simp [m']
  obtain ⟨s, hs⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp hcast
  push_cast at hs
  have hmv : m.val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt m)
  have hmv' : m'.val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt m')
  have hsR : s.natAbs ≤ R := by
    obtain ⟨a, b⟩ := abs_le.mp hrR
    have : |s| ≤ R := by rw [abs_le]; constructor <;> omega
    have h' : ((s.natAbs : ℕ) : ℤ) ≤ R := by rw [Int.natCast_natAbs]; exact this
    exact_mod_cast h'
  have heq : (qn : ℤ) * p + r + (m.val : ℤ) = (qn : ℤ) * p + ((m'.val : ℤ) + 2 * s) := by
    linarith
  rw [heq]
  have hV := tv_view (τ := β * 2) hm hodd hx hr A (qn : ℤ) s m' (ρ := ρ) (N := N)
  rw [hx0] at hV
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg.trans ht
  refine ENNReal.toReal_le_of_le_ofReal
    (le_trans (mul_nonneg (by positivity) (add_nonneg ht0 (by positivity))) htδ) (hV.trans ?_)
  have hM : (0 : ℝ) < rCount ρ := by
    have : 0 < rCount ρ := by simp [rCount]
    exact_mod_cast this
  have h1 : tv (sigmaDist (q0 : ℤ) q) (uniform (ZMod (q0 : ℤ).toNat)) ≤ ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (tv_le_one _ _))]
    exact ENNReal.ofReal_le_ofReal ht
  have h2 : ((4 * (s.natAbs + β * 2 * 2 ^ ρs) : ℕ) : ENNReal) / (rCount ρ : ℕ) ≤
      ENNReal.ofReal (4 * (R + β * 2 * 2 ^ ρs) / (rCount ρ : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos hM, ENNReal.ofReal_natCast]
    refine ENNReal.div_le_div_right ?_ _
    rw [show (4 * ((R : ℝ) + β * 2 * 2 ^ ρs)) = ((4 * (R + β * 2 * 2 ^ ρs) : ℕ) : ℝ) by push_cast; ring,
      ENNReal.ofReal_natCast]
    exact_mod_cast Nat.mul_le_mul_left 4 (Nat.add_le_add_right hsR _)
  calc (N + 1 : ENNReal) * (tv (sigmaDist (q0 : ℤ) q) (uniform (ZMod (q0 : ℤ).toNat)) +
        ((4 * (s.natAbs + β * 2 * 2 ^ ρs) : ℕ) : ENNReal) / (rCount ρ : ℕ))
      ≤ ENNReal.ofReal (N + 1) * (ENNReal.ofReal t +
          ENNReal.ofReal (4 * (R + β * 2 * 2 ^ ρs) / (rCount ρ : ℝ))) := by
        rw [show ENNReal.ofReal ((N : ℝ) + 1) = (N + 1 : ENNReal) by
          rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
            ENNReal.ofReal_one]]
        gcongr
    _ = ENNReal.ofReal ((N + 1) * (t + 4 * (R + β * 2 * 2 ^ ρs) / (rCount ρ : ℝ))) := by
        rw [← ENNReal.ofReal_add ht0 (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal htδ

end FheSchemes.BatchDGHV.L12
