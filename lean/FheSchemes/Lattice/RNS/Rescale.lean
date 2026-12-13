/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.RNS

/-!
# Rescaling on RNS components ([CHKKS19, §4 `RS`; App. A "Rescaling"])

[CHKKS19, §4]: "For a level-`ℓ` ciphertext … compute `c'^{(j)}_i ← q_ℓ⁻¹·(c^{(j)}_i − c^{(ℓ)}_i)
(mod q_j)` for `0 ≤ j < ℓ`." [CHKKS19, App. A]: then `[c'_i]_{C_{ℓ−1}} = (c'^{(0)}_i, …)` for
`c'_i = q_ℓ⁻¹·(c_i − [c_i]_{q_ℓ}) = ⌊q_ℓ⁻¹·c_i⌉`, i.e. the RNS rescaling computes exactly the
rescaling of the original scheme.

We prove this for one coefficient (`rsRNS_spec`): with the centered representative
`[c]_{q_ℓ} ∈ (−q_ℓ/2, q_ℓ/2]`, the output is the RNS representation of the integer
`(c − [c]_{q_ℓ})/q_ℓ`, which is within `1/2` of `c/q_ℓ` (it equals `⌊c/q_ℓ⌉` except that ties
round down). The `c^{(ℓ)}` subtracted modulo `q_j` is the centered lift of the last residue.
-/

namespace FheSchemes.RNS

open Finset Function

variable {ℓ : ℕ}

/-- **Algorithm** (RNS rescaling of one coefficient, [CHKKS19, §4 `RS`]). -/
def rsRNS (q : Fin (ℓ + 1) → ℕ) (r : ∀ j, ZMod (q j)) : ∀ j : Fin ℓ, ZMod (q j.castSucc) :=
  fun j => ((q (Fin.last ℓ) : ℕ) : ZMod (q j.castSucc))⁻¹ *
    (r j.castSucc - (centered (r (Fin.last ℓ)) : ZMod (q j.castSucc)))

/-- **Theorem** ([CHKKS19, App. A, Rescaling]). -/
theorem rsRNS_spec {q : Fin (ℓ + 1) → ℕ} (hq : 0 < q (Fin.last ℓ))
    (hcop : ∀ j : Fin ℓ, Nat.Coprime (q (Fin.last ℓ)) (q j.castSucc)) (c : ℤ) :
    let c' := (c - centered ((c : ZMod (q (Fin.last ℓ))))) / q (Fin.last ℓ)
    rsRNS q (toRNS q c) = (fun j : Fin ℓ => (c' : ZMod (q j.castSucc))) ∧
      |(c' : ℚ) - c / q (Fin.last ℓ)| ≤ 1 / 2 := by
  intro c'
  set ql := q (Fin.last ℓ)
  have : NeZero ql := ⟨hq.ne'⟩
  have hdvd : (ql : ℤ) ∣ c - centered ((c : ZMod ql)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
  obtain ⟨d, hd⟩ := hdvd
  have hql0 : (ql : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hc' : c' = d := by simp only [c', hd]; exact Int.mul_ediv_cancel_left _ hql0
  constructor
  · funext j
    have hu := ZMod.coe_mul_inv_eq_one (n := q j.castSucc) ql (hcop j)
    simp only [rsRNS, toRNS]
    rw [← Int.cast_sub, hd, hc']
    push_cast
    rw [← mul_assoc, mul_comm _ ((ql : ℕ) : ZMod (q j.castSucc)), hu, one_mul]
  · rw [hc']
    have hcen := centered_mul_two_mem_Ioc ((c : ZMod ql))
    simp only [Set.mem_Ioc] at hcen
    have hqlq : (0 : ℚ) < ql := by exact_mod_cast hq
    have e : (d : ℚ) - c / ql = -((centered ((c : ZMod ql)) : ℤ) : ℚ) / ql := by
      have : (c : ℚ) = ql * d + centered ((c : ZMod ql)) := by
        have := congrArg (fun z : ℤ => (z : ℚ)) hd; push_cast at this; linarith
      rw [this]; field_simp; ring
    rw [e, abs_div, abs_neg, abs_of_pos hqlq, div_le_iff₀ hqlq, abs_le]
    have h1 : -(ql : ℚ) < (centered ((c : ZMod ql)) : ℚ) * 2 := by exact_mod_cast hcen.1
    have h2 : (centered ((c : ZMod ql)) : ℚ) * 2 ≤ ql := by exact_mod_cast hcen.2
    constructor <;> linarith

end FheSchemes.RNS
