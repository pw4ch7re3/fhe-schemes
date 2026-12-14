/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Leveled.ModSwitch

/-!
# The simulation step of [CNT12, Theorem 4]

[CNT12, §5.5]: the switching keys contain "special" encryptions
`Encrypt'(sk, j, m) = m·⌊2^j·p/2^{η+1}⌉ + r + q·p`. In the proof of Theorem 4 they are
simulated from a decisional approximate-GCD instance `z = x + b·⌊2^j·p/2^{η+1}⌉`
(`ApproxGCD.decExp`) by `c = m·z + r + 2Σ_{i∈S} x_i mod x_0`.

`simulate_shape` is the algebra behind "this provides a statistically close simulation of
`Encrypt'(sk, j, m)` when `b = 1`" and "the adversary gets no information about `m` when
`b = 0`": with `x = q_x·p + r_x`, `x_i = q_i·p + r_i` and `x_0 = q_0·p`, the simulated `c` is
`b·m·⌊2^j·p/2^{η+1}⌉ + (r + m·r_x + 2Σ r_i) + Q·p`. The remaining, statistical, steps (the
quotient `Q` is close to uniform by the leftover hash lemma, `DGHV10` Lemma 4.4 =
`LeftoverHash.subsetSum_statDist_le`; the noise `r` drowns `m·r_x + 2Σ r_i`) are in
`Leveled/SecuritySim`.
-/

namespace FheSchemes.DGHV.CNT12

variable {τ : ℕ}

/-- **Algorithm** (`Encrypt'`, [CNT12, §5.5]). -/
def encSpecial (p : ℕ) (off : ℤ) (m : ℤ) (r q : ℤ) : ℤ := m * off + r + q * p

/-- **Algorithm** (the simulator of [CNT12, Theorem 4, proof]): `c = m·z + r + 2Σ_{i∈S} x_i
mod x_0`, reduced to the centered residue as in DGHV. -/
noncomputable def simulate (x0 : ℤ) (x : Fin τ → ℤ) (S : Finset (Fin τ)) (z m r : ℤ) : ℤ :=
  centered (((m * z + r + 2 * ∑ i ∈ S, x i : ℤ)) : ZMod x0.toNat)

/-- **Lemma** (shape of the simulated ciphertext, [CNT12, Theorem 4, proof]). -/
theorem simulate_shape {p : ℕ} {q0 : ℤ} (hq0 : 0 < q0) (hp : 0 < p) (x : Fin τ → ℤ)
    (qx rx : Fin τ → ℤ) (hx : ∀ i, x i = qx i * p + rx i) (S : Finset (Fin τ))
    (qz rz off : ℤ) (b : ℤ) (m r : ℤ) :
    ∃ Q : ℤ, simulate (q0 * p) x S (qz * p + rz + b * off) m r =
      encSpecial p off (b * m) (r + m * rz + 2 * ∑ i ∈ S, rx i) Q := by
  have hx0 : 0 < q0 * p := mul_pos hq0 (by exact_mod_cast hp)
  have hcast : (((q0 * p).toNat : ℕ) : ℤ) = q0 * p := Int.toNat_of_nonneg hx0.le
  obtain ⟨k, hk⟩ := centered_eq_add_mul (q := (q0 * p).toNat)
    (m * (qz * p + rz + b * off) + r + 2 * ∑ i ∈ S, x i)
  rw [hcast] at hk
  refine ⟨m * qz + 2 * ∑ i ∈ S, qx i + k * q0, ?_⟩
  rw [simulate, hk, encSpecial]
  simp_rw [hx]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

end FheSchemes.DGHV.CNT12
