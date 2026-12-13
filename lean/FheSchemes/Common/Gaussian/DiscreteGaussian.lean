/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Gaussian.Smoothing
import FheSchemes.Common.Probability.StatDistFinite
import FheSchemes.Common.Probability.Advantage

/-!
# The discrete Gaussian over `ℤ^N` modulo a `q`-ary lattice ([SS11, Lemma 2.4])

[SS11, §2.1]: "we define the lattice Gaussian distribution of support `L`, deviation `σ` and
center `c` by `D_{L,σ,c}(b) = ρ_{σ,c}(b)/ρ_{σ,c}(L)`, for any `b ∈ L`."

**[SS11, Lemma 2.4]** ([GPV08, Cor. 2.8]). "Let `L′ ⊆ L ⊆ ℝⁿ` be two full-rank lattices. For
any `c ∈ ℝⁿ`, `δ ∈ (0, 1/2)` and `σ ≥ η_δ(L′)`, we have
`Δ(D_{L,σ,c} mod L′; U(L/L′)) ≤ 2δ`."

[SS11, §3] uses it with `L = ℤ^{mn}` and `L′ = a^⊥(I_S)`, a `q`-ary lattice; this file proves
it for `L = ℤ^N` and every `q`-ary `L′ = L_H = {x : x mod q ∈ H}` (`lemma2_4`). Here
`ℤ^N/L_H ≅ (ℤ/qℤ)^N ⧸ H` through `x ↦ (x mod q) + H`. The proof is that of [GPV08, Cor. 2.8]:
by [SS11, Lemma 2.2] (`lemma2_2`) every coset has Gaussian mass `(σ^N/det L_H)(1 + ε)` and the
whole of `ℤ^N` has mass `σ^N(1 + ε₀)` (`ℤ^N = L_⊤` and `L̂_⊤ ⊆ L̂_H`), `|ε|, |ε₀| ≤ δ`.

* `gw σ c x = ρ_{σ,c}(x)`, `dgauss σ c = D_{ℤ^N,σ,c}`, `dgauss_apply`.
* `tsum_coset_eq`: `ρ_{σ,c}(g̃ + L_H) = Σ_{x ≡ g mod L_H} ρ_σ(x − c) = cosetLatSum σ H g (−c)`.
* `dgauss_mod_apply`: `Pr[x mod L_H = g + H] = ρ_{σ,c}(g̃ + L_H)/ρ_{σ,c}(ℤ^N)`.
* `lemma2_4`: `Δ(D_{ℤ^N,σ,c} mod L_H; U(ℤ^N/L_H)) ≤ 2δ` for `ρ_{1/σ}(L̂_H \ 0) ≤ δ < 1/2`.
-/

namespace FheSchemes.Gaussian

set_option linter.unusedSectionVars false

open Real PMF

variable {q N : ℕ} [NeZero q]

/-- **Definition.** `ρ_{σ,c}(x) = ρ_σ(x − c)` on `ℤ^N`. -/
noncomputable def gw (σ : ℝ) (c : Fin N → ℝ) (x : Fin N → ℤ) : ℝ :=
  rho σ (fun i => (x i : ℝ) - c i)

lemma gw_pos (σ : ℝ) (c : Fin N → ℝ) (x : Fin N → ℤ) : 0 < gw σ c x := rho_pos _ _

lemma summable_gw {σ : ℝ} (hσ : 0 < σ) (c : Fin N → ℝ) : Summable (gw σ c) := by
  have : gw σ c = fun x => ∏ i, rho1 σ ((x i : ℝ) - c i) := funext fun x => rho_eq_prod _ _
  rw [this]
  refine summable_pi_prod (R := ℝ) (fun i (n : ℤ) => rho1 σ ((n : ℝ) - c i)) fun i => ?_
  exact (summable_rho1_int hσ.ne' (-c i)).congr fun n => by
    rw [Real.norm_of_nonneg (rho1_nonneg _ _), sub_eq_add_neg]

/-- `ρ_{σ,c}(ℤ^N)`. -/
noncomputable def gwTotal (σ : ℝ) (c : Fin N → ℝ) : ℝ := ∑' x, gw σ c x

lemma gwTotal_pos {σ : ℝ} (hσ : 0 < σ) (c : Fin N → ℝ) : 0 < gwTotal (N := N) σ c :=
  (summable_gw hσ c).tsum_pos (fun x => (gw_pos σ c x).le) 0 (gw_pos σ c 0)

lemma tsum_ofReal_gw {σ : ℝ} (hσ : 0 < σ) (c : Fin N → ℝ) :
    ∑' x, ENNReal.ofReal (gw σ c x) = ENNReal.ofReal (gwTotal σ c) :=
  (ENNReal.ofReal_tsum_of_nonneg (fun x => (gw_pos σ c x).le) (summable_gw hσ c)).symm

/-- **Definition** ([SS11, §2.1]). The discrete Gaussian `D_{ℤ^N,σ,c}`. -/
noncomputable def dgauss {σ : ℝ} (hσ : 0 < σ) (c : Fin N → ℝ) : PMF (Fin N → ℤ) :=
  PMF.normalize (fun x => ENNReal.ofReal (gw σ c x))
    (by rw [tsum_ofReal_gw hσ c]; exact (ENNReal.ofReal_pos.mpr (gwTotal_pos hσ c)).ne')
    (by rw [tsum_ofReal_gw hσ c]; exact ENNReal.ofReal_ne_top)

lemma dgauss_apply {σ : ℝ} (hσ : 0 < σ) (c : Fin N → ℝ) (x : Fin N → ℤ) :
    dgauss hσ c x = ENNReal.ofReal (gw σ c x / gwTotal σ c) := by
  rw [dgauss, PMF.normalize_apply, tsum_ofReal_gw hσ c,
    ENNReal.ofReal_div_of_pos (gwTotal_pos hσ c), div_eq_mul_inv]

lemma modq_qaryEquiv (p : (Fin N → ZMod q) × (Fin N → ℤ)) : modq (qaryEquiv q N p) = p.1 := by
  funext i; simp [qaryEquiv, modq, liftZ]

/-- Summing over `ℤ^N` = summing over `(ℤ/qℤ)^N` and the cosets of `qℤ^N`. -/
lemma tsum_gw_ite {σ : ℝ} (hσ : 0 < σ) (c : Fin N → ℝ) (P : (Fin N → ZMod q) → Prop)
    [DecidablePred P] :
    ∑' x, (if P (modq x) then gw σ c x else 0)
      = ∑ k, if P k then cosetSum σ k (fun i => -c i) else 0 := by
  have hs : Summable fun x => if P (modq x) then gw σ c x else 0 :=
    (summable_gw hσ c).of_nonneg_of_le (fun x => by split_ifs <;> simp [(gw_pos σ c x).le])
      (fun x => by split_ifs <;> simp [(gw_pos σ c x).le])
  have hterm : ∀ p : (Fin N → ZMod q) × (Fin N → ℤ),
      (if P (modq (qaryEquiv q N p)) then gw σ c (qaryEquiv q N p) else 0)
        = if P p.1 then rho σ (fun i => (liftZ p.1 i : ℝ) + q * p.2 i + -c i) else 0 := by
    intro p
    rw [modq_qaryEquiv]
    congr 1
    simp only [gw, qaryEquiv, Equiv.coe_fn_mk]
    congr 1; funext i; push_cast; ring
  rw [← (qaryEquiv q N).tsum_eq, tsum_congr hterm]
  have hs' : Summable fun p : (Fin N → ZMod q) × (Fin N → ℤ) =>
      if P p.1 then rho σ (fun i => (liftZ p.1 i : ℝ) + q * p.2 i + -c i) else 0 := by
    rw [← funext hterm]
    exact (qaryEquiv q N).summable_iff.mpr hs
  rw [hs'.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · rfl
  · simp

open Classical in
/-- Sum over a coset `g + H` of `(ℤ/qℤ)^N`. -/
lemma sum_coset_eq (H : AddSubgroup (Fin N → ZMod q)) (g : Fin N → ZMod q)
    (f : (Fin N → ZMod q) → ℝ) :
    ∑ k, (if (QuotientAddGroup.mk k : (Fin N → ZMod q) ⧸ H) = QuotientAddGroup.mk g
      then f k else 0) = ∑ h : H, f (g + h.1) := by
  have h1 : ∑ h : H, f (g + h.1) = ∑ h, if h ∈ H then f (g + h) else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun x => by simp) (fun h => f (g + h))).symm
  rw [h1]
  symm
  refine Fintype.sum_equiv (Equiv.addLeft g) _ _ fun h => ?_
  simp only [Equiv.coe_addLeft, QuotientAddGroup.eq, neg_add_rev, neg_add_cancel_right,
    neg_mem_iff]

open Classical in
/-- **Lemma.** `Σ_{x ≡ g mod L_H} ρ_σ(x − c) = ρ_σ(L_H + g̃ − c)`. -/
theorem tsum_coset_eq {σ : ℝ} (hσ : 0 < σ) (c : Fin N → ℝ) (H : AddSubgroup (Fin N → ZMod q))
    (g : Fin N → ZMod q) :
    ∑' x, (if (QuotientAddGroup.mk (modq x) : (Fin N → ZMod q) ⧸ H) = QuotientAddGroup.mk g
      then gw σ c x else 0) = cosetLatSum σ H g (fun i => -c i) := by
  rw [tsum_gw_ite hσ c (fun k => (QuotientAddGroup.mk k : (Fin N → ZMod q) ⧸ H)
    = QuotientAddGroup.mk g), sum_coset_eq H g, cosetLatSum]

open Classical in
lemma gwTotal_eq {σ : ℝ} (hσ : 0 < σ) (c : Fin N → ℝ) :
    gwTotal σ c = cosetLatSum (q := q) σ ⊤ 0 (fun i => -c i) := by
  rw [← tsum_coset_eq hσ c ⊤ 0]
  refine tsum_congr fun x => ?_
  rw [ite_eq_left_of_eq_true]
  exact eq_true <| (QuotientAddGroup.eq_iff_sub_mem).mpr (AddSubgroup.mem_top _)

/-- **Definition.** `x ↦ x mod L_H ∈ ℤ^N/L_H ≅ (ℤ/qℤ)^N ⧸ H`. -/
def modLat (H : AddSubgroup (Fin N → ZMod q)) (x : Fin N → ℤ) : (Fin N → ZMod q) ⧸ H :=
  QuotientAddGroup.mk (modq x)

open Classical in
/-- **Lemma.** `Pr_{x ← D_{ℤ^N,σ,c}}[x mod L_H = g + H] = ρ_σ(L_H + g̃ − c)/ρ_σ(ℤ^N − c)`. -/
theorem dgauss_mod_apply {σ : ℝ} (hσ : 0 < σ) (c : Fin N → ℝ) (H : AddSubgroup (Fin N → ZMod q))
    (g : Fin N → ZMod q) :
    (dgauss hσ c).map (modLat H) (QuotientAddGroup.mk g)
      = ENNReal.ofReal (cosetLatSum σ H g (fun i => -c i) / gwTotal σ c) := by
  have hZ := gwTotal_pos hσ c
  rw [PMF.map_apply, ← tsum_coset_eq hσ c H g, ← tsum_div_const,
    ENNReal.ofReal_tsum_of_nonneg]
  · refine tsum_congr fun x => ?_
    simp only [modLat, dgauss_apply, eq_comm (a := (QuotientAddGroup.mk g :
      (Fin N → ZMod q) ⧸ H))]
    split_ifs <;> simp
  · intro x; split_ifs <;> simp [div_nonneg (gw_pos σ c x).le hZ.le]
  · refine ((summable_gw hσ c).div_const (gwTotal σ c)).of_nonneg_of_le
      (fun x => by split_ifs <;> simp [div_nonneg (gw_pos σ c x).le hZ.le])
      (fun x => by split_ifs <;> simp [div_nonneg (gw_pos σ c x).le hZ.le])

/-- The arithmetic of [GPV08, Cor. 2.8]: masses `M = A(1 + ε)`, `Z = S(1 + ε₀)` with `kA = S`
give `|M/Z − 1/k| ≤ (2δ/(1 − δ))/k`. -/
lemma abs_div_sub_inv_le {M Z A S δ k : ℝ} (hk : 0 < k) (hS : 0 < S) (hAk : A * k = S)
    (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hM : |M - A| ≤ A * δ) (hZ : |Z - S| ≤ S * δ) :
    |M / Z - 1 / k| ≤ 2 * δ / (1 - δ) / k := by
  have hZ1 := abs_le.mp hZ
  have hZpos : 0 < Z := by nlinarith
  have heq : M / Z - 1 / k = (k * (M - A) + (S - Z)) / (k * Z) := by
    field_simp; rw [← hAk]; ring
  have hnum : |k * (M - A) + (S - Z)| ≤ 2 * S * δ := by
    calc |k * (M - A) + (S - Z)| ≤ |k * (M - A)| + |S - Z| := abs_add_le _ _
      _ = k * |M - A| + |Z - S| := by rw [abs_mul, abs_of_pos hk, abs_sub_comm S Z]
      _ ≤ k * (A * δ) + S * δ := by gcongr
      _ = 2 * S * δ := by rw [← hAk]; ring
  rw [heq, abs_div, abs_of_pos (mul_pos hk hZpos), div_le_iff₀ (mul_pos hk hZpos)]
  have h1 : 2 * δ / (1 - δ) / k * (k * Z) = 2 * δ * Z / (1 - δ) := by
    field_simp
  rw [h1, le_div_iff₀ (by linarith)]
  nlinarith

open Classical in
/-- **Lemma** ([SS11, Lemma 2.4] = [GPV08, Cor. 2.8], for `L = ℤ^N` and a `q`-ary `L′ = L_H`).
For `σ ≥ η_δ(L_H)` (i.e. `ρ_{1/σ}(L̂_H \ 0) ≤ δ`) and `δ ≤ 1/2`,
`Δ(D_{ℤ^N,σ,c} mod L_H; U(ℤ^N/L_H)) ≤ 2δ`. -/
theorem lemma2_4 {σ δ : ℝ} (hσ : 0 < σ) (c : Fin N → ℝ) (H : AddSubgroup (Fin N → ZMod q))
    (hδ : dualTail σ H ≤ δ) (hδ2 : δ ≤ 1 / 2) :
    tv ((dgauss hσ c).map (modLat H)) (uniform ((Fin N → ZMod q) ⧸ H))
      ≤ ENNReal.ofReal (2 * δ) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hδ0 : 0 ≤ δ := (dualTail_nonneg σ H).trans hδ
  set k : ℕ := Fintype.card ((Fin N → ZMod q) ⧸ H) with hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Fintype.card_pos
  have hcard : (k : ℝ) * Nat.card H = (q : ℝ) ^ N := by
    have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    have hG : Nat.card (Fin N → ZMod q) = q ^ N := by simp
    rw [hG, Nat.card_eq_fintype_card (α := (Fin N → ZMod q) ⧸ H)] at h
    rw [hk]; exact_mod_cast h.symm
  have hAk : (σ / q) ^ N * Nat.card H * k = σ ^ N := by
    rw [mul_assoc, mul_comm (Nat.card H : ℝ), hcard, div_pow]; field_simp
  have hcardTop : (Nat.card (⊤ : AddSubgroup (Fin N → ZMod q)) : ℝ) = (q : ℝ) ^ N := by
    rw [AddSubgroup.card_top]; simp
  have hZ : |gwTotal σ c - σ ^ N| ≤ σ ^ N * δ := by
    have h := lemma2_2 hσ (⊤ : AddSubgroup (Fin N → ZMod q)) 0 (fun i => -c i)
    rw [← gwTotal_eq hσ c, hcardTop, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hq.ne')] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((dualTail_anti hσ le_top).trans hδ) (pow_nonneg hσ.le _))
  refine tv_le_of_sum_abs_le _ _ ?_
  have hpt : ∀ C : (Fin N → ZMod q) ⧸ H,
      |(((dgauss hσ c).map (modLat H)) C).toReal - (uniform _ C).toReal|
        ≤ 2 * δ / (1 - δ) / k := by
    intro C
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective C
    rw [dgauss_mod_apply hσ c H g, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (div_nonneg (cosetLatSum_pos hσ _ _ _).le (gwTotal_pos hσ c).le),
      ← one_div]
    refine abs_div_sub_inv_le hkpos (pow_pos hσ N) hAk hδ0 (by linarith) ?_ hZ
    exact (lemma2_2 hσ H g _).trans (mul_le_mul_of_nonneg_left hδ (by positivity))
  calc ∑ C, |(((dgauss hσ c).map (modLat H)) C).toReal - (uniform _ C).toReal|
      ≤ ∑ _C : (Fin N → ZMod q) ⧸ H, 2 * δ / (1 - δ) / k := Finset.sum_le_sum fun C _ => hpt C
    _ = 2 * δ / (1 - δ) := by
        rw [Finset.sum_const, Finset.card_univ, ← hk, nsmul_eq_mul]; field_simp
    _ ≤ 2 * (2 * δ) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith

/-- **Lemma** (pointwise form of [SS11, Lemma 2.4] = [GPV08, Cor. 2.8]). For `σ ≥ η_δ(L_H)` and
`δ ≤ 1/2`, every coset `C` of `ℤ^N/L_H` has
`|Pr_{x ← D_{ℤ^N,σ,c}}[x mod L_H = C] − 1/|ℤ^N/L_H|| ≤ 4δ/|ℤ^N/L_H|`. -/
theorem lemma2_4_pointwise {σ δ : ℝ} (hσ : 0 < σ) (c : Fin N → ℝ)
    (H : AddSubgroup (Fin N → ZMod q)) (hδ : dualTail σ H ≤ δ) (hδ2 : δ ≤ 1 / 2)
    (C : (Fin N → ZMod q) ⧸ H) :
    |(((dgauss hσ c).map (modLat H)) C).toReal - 1 / Nat.card ((Fin N → ZMod q) ⧸ H)|
      ≤ 4 * δ / Nat.card ((Fin N → ZMod q) ⧸ H) := by
  classical
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hδ0 : 0 ≤ δ := (dualTail_nonneg σ H).trans hδ
  set k : ℕ := Nat.card ((Fin N → ZMod q) ⧸ H) with hk
  have hkpos : (0 : ℝ) < k := by
    rw [hk, Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos
  have hcard : (k : ℝ) * Nat.card H = (q : ℝ) ^ N := by
    have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    have hG : Nat.card (Fin N → ZMod q) = q ^ N := by simp
    rw [hG] at h
    rw [hk]; exact_mod_cast h.symm
  have hAk : (σ / q) ^ N * Nat.card H * k = σ ^ N := by
    rw [mul_assoc, mul_comm (Nat.card H : ℝ), hcard, div_pow]; field_simp
  have hcardTop : (Nat.card (⊤ : AddSubgroup (Fin N → ZMod q)) : ℝ) = (q : ℝ) ^ N := by
    rw [AddSubgroup.card_top]; simp
  have hZ : |gwTotal σ c - σ ^ N| ≤ σ ^ N * δ := by
    have h := lemma2_2 hσ (⊤ : AddSubgroup (Fin N → ZMod q)) 0 (fun i => -c i)
    rw [← gwTotal_eq hσ c, hcardTop, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hq.ne')] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((dualTail_anti hσ le_top).trans hδ) (pow_nonneg hσ.le _))
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective C
  rw [dgauss_mod_apply hσ c H g,
    ENNReal.toReal_ofReal (div_nonneg (cosetLatSum_pos hσ _ _ _).le (gwTotal_pos hσ c).le)]
  refine (abs_div_sub_inv_le hkpos (pow_pos hσ N) hAk hδ0 (by linarith) ?_ hZ).trans ?_
  · exact (lemma2_2 hσ H g _).trans (mul_le_mul_of_nonneg_left hδ (by positivity))
  · rw [div_le_div_iff_of_pos_right hkpos, div_le_iff₀ (by linarith)]
    nlinarith

end FheSchemes.Gaussian
