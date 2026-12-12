/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.StatDist
import FheSchemes.Schemes.DGHV.Variants.CompressedKey

/-!
# The compressed public key is statistically close to the simulated one ([CNT12, Lemma 1])

[CNT12, §3.2, Lemma 1]: "The following two distributions have statistical distance
`O(2^{−λ})`:
`D = {(χ, δ, x); χ ← ℤ ∩ [0, 2^γ), δ = ⟨χ⟩_p + ξ·p − r, x = χ − δ,
       ξ ← ℤ ∩ [0, 2^{λ+η}/p), r ← ℤ ∩ (−2^ρ, 2^ρ)}`
`D' = {(χ, δ, x); x = q·p + r, δ ← ℤ ∩ [0, 2^{λ+η}), χ = x + δ,
       q ← ℤ ∩ [0, 2^γ/p), r ← ℤ ∩ (−2^ρ, 2^ρ)}`."

`D` is the key generation of `CompressedKey` (one index `i`), `D'` is what the reduction of
[CNT12, §3.2, Step 1] produces from a sample `x ← D_{γ,ρ}(p)`.

**On the proof in [CNT12, §3.3].** The paper passes to `D_1` (`χ ← ℤ ∩ [0, p·q_0)`,
`q_0 = ⌊2^γ/p⌋`, at distance `≤ p/2^γ`), writes `x = (q' − ξ)·p + r` and
`δ = α + ξ·p − r`, and concludes
`d(D_1, D') ≤ d(D_q, U_{[0, 2^γ/p)}) + d(D_δ, U_{[0, 2^{λ+η})})` with
`D_q = q' − ξ` and `D_δ = α + ξ·p − r`. That step treats `x` and `δ` as independent, but in
`D_1` both depend on the same `ξ` and `r`, so the bound does not follow from the two marginal
distances. We prove the lemma with a hybrid argument that conditions on the shared coins:

1. `D → D_1` (`χ` from a sub-interval): `≤ (2^γ − p·q_0)/2^γ ≤ p/2^γ`.
2. Conditioned on `(r, ξ)`: replace `q' − ξ` (`q' ← [0, q_0)`) by `q ← [0, Q)`,
   `Q = ⌈2^γ/p⌉`; the two intervals lie in `[−ξ_0, Q)` (`ξ_0 = ⌈2^{λ+η}/p⌉`), so the cost is
   `≤ (2ξ_0 + 1)/Q`. After this `x = q·p + r` and `δ = α + ξ·p − r`.
3. Conditioned on `(q, r)`: `α + ξ·p` is uniform on `[0, p·ξ_0)`, so `δ` is uniform on
   `[−r, p·ξ_0 − r)`; it and `[0, 2^{λ+η})` lie in `[−2^ρ, p·ξ_0 + 2^ρ)`, costing
   `≤ (4·2^ρ + p)/2^{λ+η}`.

The total, `p/2^γ + (2ξ_0 + 1)/Q + (4·2^ρ + p)/2^{λ+η}` (`lemma1`), has the same terms as
the paper's bound `2^{η−γ} + 2^{λ+η−γ+2} + 2^{ρ−η−λ+2} + 2^{−λ}` for an `η`-bit `p` (the
middle term is `≈ 2^{λ+η−γ+1}`, the last `≈ 2^{ρ−λ−η+2} + 2^{−λ}`), so Lemma 1 holds as
stated. The conversion to powers of two is left informal.

Here `λ` is written `lam` (`λ` is a Lean keyword).
-/

namespace FheSchemes.DGHV.CNT12

open PMF ApproxGCD

/-- The output `(χ, δ, x)` with `χ = x + δ`. -/
def out (x δ : ℤ) : ℤ × ℤ × ℤ := (x + δ, δ, x)

/-- **Definition** (`D` of [CNT12, Lemma 1]: one compressed public-key element). -/
noncomputable def lemma1D (γ ρ η lam p : ℕ) : PMF (ℤ × ℤ × ℤ) :=
  (uniform (Fin (2 ^ γ))).bind fun χ : Fin (2 ^ γ) =>
    (uniform (Fin (qCount (lam + η) p))).bind fun ξ : Fin (qCount (lam + η) p) =>
      (noise ρ).map fun r : ℤ =>
        (((χ : ℕ) : ℤ), delta p (χ : ℕ) (ξ : ℕ) r, ((χ : ℕ) : ℤ) - delta p (χ : ℕ) (ξ : ℕ) r)

/-- **Definition** (`D'` of [CNT12, Lemma 1]: the simulated element built from
`x ← D_{γ,ρ}(p)`). -/
noncomputable def lemma1D' (γ ρ η lam p : ℕ) : PMF (ℤ × ℤ × ℤ) :=
  (uniform (Fin (qCount γ p))).bind fun q : Fin (qCount γ p) => (noise ρ).bind fun r : ℤ =>
    (uniform (Fin (2 ^ (lam + η)))).map fun δ : Fin (2 ^ (lam + η)) =>
      (((q : ℕ) : ℤ) * p + r + ((δ : ℕ) : ℤ), ((δ : ℕ) : ℤ), ((q : ℕ) : ℤ) * p + r)

/-- `lemma1D'` with the explicit sample `x = q·p + r` of `D_{γ,ρ}(p)`. -/
theorem lemma1D'_eq_dist (γ ρ η lam p : ℕ) :
    lemma1D' γ ρ η lam p = (dist γ ρ p).bind fun x =>
      (uniform (Fin (2 ^ (lam + η)))).map fun δ : Fin (2 ^ (lam + η)) =>
        (x + ((δ : ℕ) : ℤ), ((δ : ℕ) : ℤ), x) := by
  unfold lemma1D' ApproxGCD.dist
  simp only [bind_bind, bind_map]
  rfl

section Proof

variable (γ ρ η lam p : ℕ) [NeZero p]

omit [NeZero p] in
/-- `D` as `χ ← U_{[0,2^γ)}` followed by the kernel `G χ`. -/
noncomputable def kerG (χ : ℤ) : PMF (ℤ × ℤ × ℤ) :=
  (uniform (Fin (qCount (lam + η) p))).bind fun ξ : Fin (qCount (lam + η) p) =>
    (noise ρ).map fun r : ℤ => out (χ - delta p χ (ξ : ℕ) r) (delta p χ (ξ : ℕ) r)

omit [NeZero p] in
theorem lemma1D_eq : lemma1D γ ρ η lam p = (icoU 0 (2 ^ γ)).bind (kerG ρ η lam p) := by
  rw [lemma1D, icoU, bind_map]
  congr 1; funext χ
  simp only [Function.comp_apply, zero_add, kerG, out, sub_add_cancel]

/-- Hybrid `H_1` (after step 1, coins reordered): `r, ξ, q' ← [0, ⌊2^γ/p⌋), α ← [0, p)`. -/
noncomputable def hyb1 [NeZero (2 ^ γ / p)] : PMF (ℤ × ℤ × ℤ) :=
  (noise ρ).bind fun r : ℤ =>
    (uniform (Fin (qCount (lam + η) p))).bind fun ξ : Fin (qCount (lam + η) p) =>
      (icoU (-((ξ : ℕ) : ℤ)) (2 ^ γ / p)).bind fun q : ℤ =>
        (uniform (Fin p)).map fun α : Fin p =>
          out (q * p + r) (-r + (((α : ℕ) : ℤ) + p * ((ξ : ℕ) : ℤ)))

/-- Hybrid `H_2` (after step 2): `q ← [0, ⌈2^γ/p⌉)` independent of `ξ`. -/
noncomputable def hyb2 : PMF (ℤ × ℤ × ℤ) :=
  (noise ρ).bind fun r : ℤ =>
    (uniform (Fin (qCount (lam + η) p))).bind fun ξ : Fin (qCount (lam + η) p) =>
      (icoU 0 (qCount γ p)).bind fun q : ℤ =>
        (uniform (Fin p)).map fun α : Fin p =>
          out (q * p + r) (-r + (((α : ℕ) : ℤ) + p * ((ξ : ℕ) : ℤ)))

omit [NeZero p] in
/-- For `χ = α + p·q'` with `0 ≤ α < p`: `δ = α + ξ·p − r` and `x = χ − δ = (q' − ξ)·p + r`. -/
theorem kerG_split (a b : ℕ) (hb : b < p) :
    kerG ρ η lam p (0 + ((b : ℤ) + p * (a : ℤ))) =
      (uniform (Fin (qCount (lam + η) p))).bind fun ξ : Fin (qCount (lam + η) p) =>
        (noise ρ).map fun r : ℤ =>
          out ((-((ξ : ℕ) : ℤ) + a) * p + r) (-r + ((b : ℤ) + p * ((ξ : ℕ) : ℤ))) := by
  have hmod : (0 + ((b : ℤ) + p * (a : ℤ))) % p = b := by
    rw [zero_add, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by positivity) (by omega)
  unfold kerG
  congr 1; funext ξ; congr 1; funext r
  rw [delta, hmod]; congr 1 <;> ring

/-- Step 1 of the proof, restated: `χ ← [0, p·⌊2^γ/p⌋)` gives `H_1`. -/
theorem bind_kerG_eq_hyb1 [NeZero (2 ^ γ / p)] :
    (icoU 0 (2 ^ γ / p * p)).bind (kerG ρ η lam p) = hyb1 γ ρ η lam p := by
  rw [icoU_mul, bind_bind]
  simp only [bind_map, Function.comp_def]
  simp only [kerG_split ρ η lam p _ _ (Fin.isLt _)]
  unfold hyb1
  simp only [icoU, bind_map, Function.comp_def]
  simp only [← bind_pure_comp, Function.comp_def]
  simp only [bind_comm _ (uniform (Fin (qCount (lam + η) p)))]
  simp only [bind_comm _ (noise ρ)]

/-- Hybrid `H_3` (`H_2` with coins reordered): `δ ← [−r, p·ξ_0 − r)`. -/
noncomputable def hyb3 : PMF (ℤ × ℤ × ℤ) :=
  (icoU 0 (qCount γ p)).bind fun q : ℤ => (noise ρ).bind fun r : ℤ =>
    (icoU (-r) (qCount (lam + η) p * p)).map fun δ : ℤ => out (q * p + r) δ

theorem hyb2_eq_hyb3 : hyb2 γ ρ η lam p = hyb3 γ ρ η lam p := by
  unfold hyb2 hyb3
  simp only [icoU_mul, map_bind, map_comp, Function.comp_def]
  simp only [← bind_pure_comp, Function.comp_def]
  simp only [bind_comm _ (icoU 0 (qCount γ p))]

omit [NeZero p] in
theorem lemma1D'_eq : lemma1D' γ ρ η lam p = (icoU 0 (qCount γ p)).bind fun q : ℤ =>
    (noise ρ).bind fun r : ℤ => (icoU 0 (2 ^ (lam + η))).map fun δ : ℤ => out (q * p + r) δ := by
  unfold lemma1D' icoU
  simp only [bind_map, map_comp, Function.comp_def, out, zero_add]

omit [NeZero p] in
/-- `⌊2^γ/p⌋ ≤ ⌈2^γ/p⌉ ≤ ⌊2^γ/p⌋ + 1`. -/
theorem qCount_bounds (hp : 0 < p) (k : ℕ) :
    2 ^ k / p ≤ qCount k p ∧ qCount k p ≤ 2 ^ k / p + 1 := by
  constructor
  · rcases Nat.eq_zero_or_pos (2 ^ k / p) with h | h
    · omega
    · have : 2 ^ k / p - 1 < qCount k p := (lt_qCount_iff hp _).mpr (by
        have := Nat.div_mul_le_self (2 ^ k) p
        have : (2 ^ k / p - 1) * p < 2 ^ k / p * p :=
          Nat.mul_lt_mul_of_pos_right (by omega) hp
        omega)
      omega
  · have : (qCount k p - 1) * p < 2 ^ k := (lt_qCount_iff hp _).mp (Nat.sub_lt (Nat.succ_pos _) Nat.one_pos)
    have := (Nat.le_div_iff_mul_le hp).mpr this.le
    omega

omit [NeZero p] in
/-- `2^k ≤ p·⌈2^k/p⌉ ≤ 2^k + p`. -/
theorem qCount_mul_bounds (hp : 0 < p) (k : ℕ) :
    2 ^ k ≤ qCount k p * p ∧ qCount k p * p ≤ 2 ^ k + p := by
  constructor
  · by_contra h
    exact lt_irrefl _ ((lt_qCount_iff hp (qCount k p)).mpr (by omega))
  · have : (qCount k p - 1) * p < 2 ^ k := (lt_qCount_iff hp _).mp (Nat.sub_lt (Nat.succ_pos _) Nat.one_pos)
    have h2 : qCount k p * p = (qCount k p - 1) * p + p := by
      simp only [qCount, Nat.add_sub_cancel]; ring
    omega

/-- **Step 1**: `d(D, H_1) ≤ p/2^γ`. -/
theorem tv_step1 [NeZero (2 ^ γ / p)] :
    tv (lemma1D γ ρ η lam p) (hyb1 γ ρ η lam p) ≤ (p : ENNReal) / (2 ^ γ : ℕ) := by
  rw [lemma1D_eq, ← bind_kerG_eq_hyb1]
  refine (tv_bind_left _ _ _).trans ?_
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have := tv_icoU_prefix (N := 2 ^ γ) (t := 2 ^ γ / p * p) (d := p) (Nat.div_mul_le_self _ _)
    (Nat.lt_div_mul_add hp).le
  simpa using this

/-- **Step 2**: conditioned on `(r, ξ)`, `q' − ξ` versus `q`: `d(H_1, H_2) ≤ (2ξ_0 + 1)/Q`. -/
theorem tv_step2 [NeZero (2 ^ γ / p)] :
    tv (hyb1 γ ρ η lam p) (hyb2 γ ρ η lam p) ≤
      ((2 * qCount (lam + η) p + 1 : ℕ) : ENNReal) / (qCount γ p : ℕ) := by
  unfold hyb1 hyb2
  refine tv_bind_right _ _ _ fun r _ => tv_bind_right _ _ _ fun ξ _ => ?_
  refine (tv_bind_left _ _ _).trans ?_
  have hQ := qCount_bounds p (Nat.pos_of_ne_zero (NeZero.ne p)) γ
  exact tv_icoU_shift_down (by positivity) (by exact_mod_cast ξ.isLt.le) hQ.1 hQ.2

/-- **Step 3**: conditioned on `(q, r)`, `δ ← [−r, p·ξ_0 − r)` versus `[0, 2^{λ+η})`:
`d(H_3, D') ≤ (4·2^ρ + p)/2^{λ+η}`. -/
theorem tv_step3 :
    tv (hyb3 γ ρ η lam p) (lemma1D' γ ρ η lam p) ≤
      ((4 * 2 ^ ρ + p : ℕ) : ENNReal) / (2 ^ (lam + η) : ℕ) := by
  rw [lemma1D'_eq]
  unfold hyb3
  refine tv_bind_right _ _ _ fun q _ => tv_bind_right _ _ _ fun r hr => ?_
  refine (tv_map _ _ _).trans ?_
  have hr' : |r| ≤ ((2 ^ ρ : ℕ) : ℤ) := by push_cast; exact (mem_support_noise hr).le
  have hX := qCount_mul_bounds p (Nat.pos_of_ne_zero (NeZero.ne p)) (lam + η)
  have := tv_icoU_shift (m := 2 ^ (lam + η)) (n := qCount (lam + η) p * p) (d := p) hr' hX.1 hX.2
  simpa using this

/-- **Lemma 1** of [CNT12] (corrected proof, see the module docstring):
`d(D, D') ≤ p/2^γ + (2ξ_0 + 1)/⌈2^γ/p⌉ + (4·2^ρ + p)/2^{λ+η}` with
`ξ_0 = ⌈2^{λ+η}/p⌉`, for any `p` with `0 < p ≤ 2^γ`. -/
theorem lemma1 (hpγ : p ≤ 2 ^ γ) :
    tv (lemma1D γ ρ η lam p) (lemma1D' γ ρ η lam p) ≤
      (p : ENNReal) / (2 ^ γ : ℕ) +
        ((2 * qCount (lam + η) p + 1 : ℕ) : ENNReal) / (qCount γ p : ℕ) +
        ((4 * 2 ^ ρ + p : ℕ) : ENNReal) / (2 ^ (lam + η) : ℕ) := by
  have : NeZero (2 ^ γ / p) := ⟨(Nat.div_pos hpγ (Nat.pos_of_ne_zero (NeZero.ne p))).ne'⟩
  calc tv (lemma1D γ ρ η lam p) (lemma1D' γ ρ η lam p)
      ≤ tv (lemma1D γ ρ η lam p) (hyb1 γ ρ η lam p) + tv (hyb1 γ ρ η lam p) (lemma1D' γ ρ η lam p) :=
        tv_triangle _ _ _
    _ ≤ tv (lemma1D γ ρ η lam p) (hyb1 γ ρ η lam p) + (tv (hyb1 γ ρ η lam p) (hyb2 γ ρ η lam p) +
          tv (hyb3 γ ρ η lam p) (lemma1D' γ ρ η lam p)) := by
        gcongr; rw [← hyb2_eq_hyb3]; exact tv_triangle _ _ _
    _ ≤ _ := by
        rw [← add_assoc]
        gcongr
        · exact tv_step1 γ ρ η lam p
        · exact tv_step2 γ ρ η lam p
        · exact tv_step3 γ ρ η lam p

end Proof

end FheSchemes.DGHV.CNT12
