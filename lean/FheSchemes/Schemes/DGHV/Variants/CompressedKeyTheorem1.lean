/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.CondTV
import FheSchemes.Common.Probability.Amplify
import FheSchemes.Schemes.DGHV.Variants.CompressedKeySecurity
import FheSchemes.Schemes.DGHV.Security.Theorem42

/-!
# [CNT12, Theorem 1]: semantic security of the compressed-key scheme in the ROM

"**Theorem 1.** The previous encryption scheme is semantically secure under the Approximate
GCD assumption with noise-free `x_0 = q_0·p`, in the random oracle model."

The proof in [CNT12, §3.2] treats "the variant without noise-free `x_0`, as in [9]": all of
`x_0, …, x_τ` are generated as `x_i = χ_i − δ_i` with `χ_i = H(se‖i)`, the `x_i` are relabeled
so that `x_0` is the largest, and KeyGen restarts unless `x_0` is odd and `[x_0]_p` is even;
`pk = (se, δ_0, …, δ_τ)`. "The rest of the proof is the same as in [9]", i.e. encryption and
the attack are those of [DGHV10, Theorem 4.2]. We formalize exactly this statement.

**The random oracle.** `H` is a random function to `ℤ ∩ [0, 2^γ)`. The adversary knows `se`,
so it learns `χ_i = H(se‖i)`; the oracle answers on all other inputs are independent of the
key and of the challenge, so an adversary with oracle access is an adversary that receives the
`χ_i` (`RomKey`) and draws the other answers itself (inside its own randomness `A pk c`).

**The reduction** (Step 1 of the proof): from DGHV public key `x_0, …, x_τ`, the solver draws
`δ_i ← ℤ ∩ [0, 2^{λ+η})` and programs `H(se‖i) = x_i + δ_i` (`redA`). The paper attaches `δ_i`
before relabeling; drawing them after relabeling gives the same key distribution
(`iid_map_perm`).

* `romKeyGen`: the variant's KeyGen; `romAttackExp`, `romAttackAdv`: the attack;
* `simKeyGen_eq`: in the simulated key (`lemma1D'`, `x ← D_{γ,ρ}(p)`), the `x_i` are a DGHV
  key and the `δ_i` are independent and uniform: the simulated attack is the DGHV attack on
  `redA A`;
* `tv_romKeyGen_le`: real and simulated keys are `2(τ+1)·d(D, D')/Pr[G]` close (conditioning on
  the restart event `G` and a hybrid over the `τ + 1` pairs, with [CNT12, Lemma 1]);
* `romAttackAdv_le`: `Adv(A) ≤ Adv_DGHV(redA A) + Δ` with an explicit `Δ = romDelta`;
* `theorem_1`: `Adv(A) ≥ ε + Δ` gives the approximate-GCD solver of `theorem_4_2`.

As in [DGHV10, Theorem 4.2], encryption is the subset sum `c = [m + 2r + 2Σ_{i∈S} x_i]_{x_0}`
(coefficients `b_i ∈ {0, 1}`, `α = 1`), which is what "the rest of the proof is the same as in
[9]" covers; the paper does not treat `α > 1`, nor the noise-free `x_0` ("straightforward").
-/

namespace FheSchemes.DGHV.CNT12

open PMF ApproxGCD
open scoped Classical

variable {τ : ℕ}

/-! ### The scheme of the proof -/

/-- **Definition** (public key of the variant in the ROM): the oracle values
`χ_i = H(se‖i)` and the corrections `δ_i`, `0 ≤ i ≤ τ`, after relabeling. -/
structure RomKey (τ : ℕ) where
  /-- `χ_i = H(se‖i)`. -/
  χ : Fin (τ + 1) → ℤ
  /-- `δ_i`. -/
  δ : Fin (τ + 1) → ℤ

/-- The recomputed `x_i = χ_i − δ_i`. -/
def RomKey.x (pk : RomKey τ) (i : Fin (τ + 1)) : ℤ := pk.χ i - pk.δ i

/-- The integers `x_0, …, x_τ` used by Encrypt, as a DGHV public key. -/
def RomKey.toDGHV (pk : RomKey τ) : DGHV.PublicKey τ := ⟨pk.x 0, fun i => pk.x i.succ⟩

/-- The `x`-components of KeyGen triples `(χ_i, δ_i, x_i)`. -/
def xsOf (ts : Fin (τ + 1) → ℤ × ℤ × ℤ) : Fin (τ + 1) → ℤ := fun i => (ts i).2.2

/-- **Algorithm** (relabeling, [CNT12, §3.2]): permute the pairs `(χ_i, δ_i)` so that `x_0` is
the largest. -/
noncomputable def romKeyOf (ts : Fin (τ + 1) → ℤ × ℤ × ℤ) : RomKey τ :=
  ⟨fun i => (ts (Equiv.swap 0 (argmax (xsOf ts)) i)).1,
    fun i => (ts (Equiv.swap 0 (argmax (xsOf ts)) i)).2.1⟩

/-- **Algorithm** (KeyGen of the variant, [CNT12, §3.2]): `τ + 1` triples `(χ, δ, x)` of
`lemma1D` (`χ = H(se‖i)` uniform), restart unless the relabeled `x_0` is odd with even
`[x_0]_p`, output the relabeled pairs. -/
noncomputable def romKeyGen (γ ρ η lam τ p : ℕ) : PMF (RomKey τ) :=
  (condOr (iid (lemma1D γ ρ η lam p) (τ + 1)) (xsOf ⁻¹' {xs | keyGood p xs})).map romKeyOf

/-- One round of the attack on a fixed key: `m ← {0,1}`, `c ← Encrypt(pk, m)`, `A` wins if it
outputs `m`. -/
noncomputable def romGame (ρ' : ℕ) (A : RomKey τ → ℤ → PMF (ZMod 2)) (pk : RomKey τ) :
    PMF Bool :=
  (uniform (ZMod 2)).bind fun m => (encDist pk.toDGHV ρ' m).bind fun c =>
    (A pk c).map fun a => decide (a = m)

/-- **Definition** (the attack, as in [DGHV10, Theorem 4.2]): `p` a random odd `η`-bit
integer, `pk ← KeyGen`, `m ← {0,1}`, `c ← Encrypt(pk, m)`. -/
noncomputable def romAttackExp (γ ρ η lam τ ρ' : ℕ) (A : RomKey τ → ℤ → PMF (ZMod 2)) :
    PMF Bool :=
  (keyDist η).bind fun p => (romKeyGen γ ρ η lam τ p).bind (romGame ρ' A)

/-- **Definition** (advantage). -/
noncomputable def romAttackAdv (γ ρ η lam τ ρ' : ℕ) (A : RomKey τ → ℤ → PMF (ZMod 2)) : ℝ :=
  probTrue (romAttackExp γ ρ η lam τ ρ' A) - 1 / 2

/-! ### The reduction -/

/-- `δ ← ℤ ∩ [0, 2^{λ+η})`. -/
noncomputable def deltaD (lam η : ℕ) : PMF ℤ :=
  (uniform (Fin (2 ^ (lam + η)))).map fun d : Fin (2 ^ (lam + η)) => ((d : ℕ) : ℤ)

/-- `(x_0, …, x_τ)` of a DGHV public key. -/
def xvec (pk : DGHV.PublicKey τ) : Fin (τ + 1) → ℤ := Fin.cons pk.x0 pk.x

/-- **Algorithm** (Step 1 of [CNT12, §3.2]): program `H(se‖i) = x_i + δ_i`. -/
def simKey (pk : DGHV.PublicKey τ) (δ : Fin (τ + 1) → ℤ) : RomKey τ :=
  ⟨fun i => xvec pk i + δ i, δ⟩

/-- **Algorithm** (the DGHV adversary built from `A`): draw the `δ_i`, program the oracle and
run `A`. -/
noncomputable def redA (lam η : ℕ) (A : RomKey τ → ℤ → PMF (ZMod 2)) (pk : DGHV.PublicKey τ)
    (c : ℤ) : PMF (ZMod 2) :=
  (iid (deltaD lam η) (τ + 1)).bind fun δ => A (simKey pk δ) c

lemma toDGHV_simKey (pk : DGHV.PublicKey τ) (δ : Fin (τ + 1) → ℤ) :
    (simKey pk δ).toDGHV = pk := by
  cases pk
  simp [simKey, RomKey.toDGHV, RomKey.x, xvec]

lemma xvec_pkOf (xs : Fin (τ + 1) → ℤ) (i : Fin (τ + 1)) :
    xvec (pkOf xs) i = xs (Equiv.swap 0 (argmax xs) i) := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [xvec, pkOf, relabel]

/-! ### The simulated key -/

/-- `D'` of [CNT12, Lemma 1] with `δ ← deltaD`. -/
lemma lemma1D'_eq_bind (γ ρ η lam p : ℕ) :
    lemma1D' γ ρ η lam p = (dist γ ρ p).bind fun x =>
      (deltaD lam η).map fun d => (x + d, d, x) := by
  rw [lemma1D'_eq_dist]
  congr 1; funext x
  unfold deltaD
  rw [PMF.map_comp]; rfl

lemma iid_lemma1D' (γ ρ η lam p : ℕ) :
    iid (lemma1D' γ ρ η lam p) (τ + 1) = (iid (dist γ ρ p) (τ + 1)).bind fun xs =>
      (iid (deltaD lam η) (τ + 1)).map fun ds i => (xs i + ds i, ds i, xs i) := by
  rw [lemma1D'_eq_bind, iid_bind_map]

lemma xsOf_mem_support (xs : Fin (τ + 1) → ℤ) (D : PMF (Fin (τ + 1) → ℤ)) :
    ∀ ts ∈ (D.map fun ds i => (xs i + ds i, ds i, xs i)).support, xsOf ts = xs := by
  intro ts hts
  obtain ⟨ds, -, rfl⟩ := (mem_support_map_iff _ _ _).mp hts
  rfl

lemma xsOf_mk (xs ds : Fin (τ + 1) → ℤ) :
    xsOf (fun i => (xs i + ds i, ds i, xs i)) = xs := rfl

lemma keyGenD_eq (γ ρ τ p : ℕ) :
    keyGenD γ ρ τ p = (condOr (iid (dist γ ρ p) (τ + 1)) {xs | keyGood p xs}).map pkOf := by
  unfold keyGenD condOr keyGenDist
  split_ifs <;> rfl

/-- **The simulated key** (Step 1 of [CNT12, §3.2]): with `x ← D_{γ,ρ}(p)` in place of
`χ ← [0, 2^γ)`, the key is a DGHV key with independent uniform `δ_i` attached. -/
theorem simKeyGen_eq (γ ρ η lam p : ℕ) :
    (condOr (iid (lemma1D' γ ρ η lam p) (τ + 1)) (xsOf ⁻¹' {xs | keyGood p xs})).map romKeyOf =
      (keyGenD γ ρ τ p).bind fun pk => (iid (deltaD lam η) (τ + 1)).map (simKey pk) := by
  rw [iid_lemma1D', condOr_bind _ _ xsOf (fun xs => xsOf_mem_support xs _), keyGenD_eq,
    map_bind, bind_map]
  congr 1; funext xs
  rw [map_comp]
  have : (romKeyOf ∘ fun ds (i : Fin (τ + 1)) => (xs i + ds i, ds i, xs i)) =
      simKey (pkOf xs) ∘ fun ds => ds ∘ Equiv.swap 0 (argmax xs) := by
    funext ds
    simp only [Function.comp_apply, romKeyOf, simKey, xsOf_mk]
    congr 1; funext i; rw [xvec_pkOf]
  rw [this, ← PMF.map_comp, iid_map_perm]; rfl

lemma prob_iid_lemma1D' (γ ρ η lam p : ℕ) :
    (iid (lemma1D' γ ρ η lam p) (τ + 1)).toOuterMeasure (xsOf ⁻¹' {xs | keyGood p xs}) =
      (iid (dist γ ρ p) (τ + 1)).toOuterMeasure {xs | keyGood p xs} := by
  rw [← toOuterMeasure_map_apply]
  congr 2
  rw [iid_lemma1D', map_bind]
  conv_rhs => rw [← PMF.bind_pure (iid (dist γ ρ p) (τ + 1))]
  congr 1; funext xs
  rw [PMF.map_comp]
  exact map_eq_pure_of _ _ _ (fun _ _ => rfl)

/-- The simulated attack is the DGHV attack on `redA A`. -/
theorem simGame_eq (γ ρ η lam τ ρ' : ℕ) (A : RomKey τ → ℤ → PMF (ZMod 2)) (p : ℕ) :
    ((keyGenD γ ρ τ p).bind fun pk => (iid (deltaD lam η) (τ + 1)).map (simKey pk)).bind
        (romGame ρ' A) =
      (keyGenD γ ρ τ p).bind fun pk => (uniform (ZMod 2)).bind fun m =>
        (encDist pk ρ' m).bind fun c => (redA lam η A pk c).map fun a => decide (a = m) := by
  rw [bind_bind]
  congr 1; funext pk
  simp only [bind_map, Function.comp_def, romGame, toDGHV_simKey, redA, map_bind]
  rw [bind_comm]
  congr 1; funext m
  rw [bind_comm]

/-! ### Distance between the real and the simulated key -/

/-- **Real vs. simulated key**: `d ≤ 2(τ+1)·d(D, D')/Pr[G]`, `G` the restart event over
`τ + 1` samples of `D_{γ,ρ}(p)`. -/
theorem tv_romKeyGen_le (γ ρ η lam τ p : ℕ) (hG : (iid (dist γ ρ p) (τ + 1)).toOuterMeasure
      {xs | keyGood p xs} ≠ 0) :
    tv (condOr (iid (lemma1D γ ρ η lam p) (τ + 1)) (xsOf ⁻¹' {xs | keyGood p xs}))
        (condOr (iid (lemma1D' γ ρ η lam p) (τ + 1)) (xsOf ⁻¹' {xs | keyGood p xs})) ≤
      2 * ((τ + 1 : ℕ) * tv (lemma1D γ ρ η lam p) (lemma1D' γ ρ η lam p)) /
        (iid (dist γ ρ p) (τ + 1)).toOuterMeasure {xs | keyGood p xs} := by
  rw [tv_comm, ← prob_iid_lemma1D' γ ρ η lam p] at *
  refine (tv_condOr_le _ _ _ hG).trans ?_
  gcongr
  rw [tv_comm]
  exact tv_iid_le _ _ _

/-! ### Explicit constants -/

/-- Upper bound on the bound of [CNT12, Lemma 1] for every odd `η`-bit `p`. -/
noncomputable def lemma1Hi (γ ρ η lam : ℕ) : ℝ :=
  2 ^ η / 2 ^ γ + (2 * 2 ^ (lam + 1) + 1) / 2 ^ (γ - η) + (4 * 2 ^ ρ + 2 ^ η) / 2 ^ (lam + η)

/-- **The loss `Δ` of Theorem 1**: `2(τ+1)·lemma1Hi/gLo`. -/
noncomputable def romDelta (γ ρ η lam τ : ℕ) : ℝ :=
  2 * (τ + 1) * lemma1Hi γ ρ η lam / gLo γ ρ η τ

lemma tv_lemma1_toReal_le {γ ρ η lam p : ℕ} [NeZero p] (hlo : 2 ^ (η - 1) ≤ p)
    (hhi : p < 2 ^ η) (hη : 1 ≤ η) (hγ : η ≤ γ) :
    (tv (lemma1D γ ρ η lam p) (lemma1D' γ ρ η lam p)).toReal ≤ lemma1Hi γ ρ η lam := by
  have hpγ : p ≤ 2 ^ γ := hhi.le.trans (Nat.pow_le_pow_right (by norm_num) hγ)
  have h := lemma1 γ ρ η lam p hpγ
  have hne : ∀ a b : ℕ, b ≠ 0 → (a : ENNReal) / (b : ENNReal) ≠ ⊤ := fun a b hb =>
    ENNReal.div_ne_top (ENNReal.natCast_ne_top a) (by exact_mod_cast hb)
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hq1 := qCount_ge hp0 hhi hγ
  have hq2 := qCount_le (γ := lam + η) hlo hη (by omega)
  have hqpos : 0 < qCount γ p := lt_of_lt_of_le Nat.one_le_two_pow hq1
  have e1 := hne p (2 ^ γ) (by positivity)
  have e2 := hne (2 * qCount (lam + η) p + 1) (qCount γ p) hqpos.ne'
  have e3 := hne (4 * 2 ^ ρ + p) (2 ^ (lam + η)) (by positivity)
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨e1, e2⟩, e3⟩)
    h).trans ?_
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨e1, e2⟩) e3, ENNReal.toReal_add e1 e2]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  unfold lemma1Hi
  have hpR : (p : ℝ) ≤ 2 ^ η := by exact_mod_cast hhi.le
  have hq1R : (2 : ℝ) ^ (γ - η) ≤ qCount γ p := by exact_mod_cast hq1
  have hq2R : (qCount (lam + η) p : ℝ) ≤ 2 ^ (lam + 1) := by
    have : lam + η - η + 1 = lam + 1 := by omega
    rw [this] at hq2; exact_mod_cast hq2
  generalize qCount (lam + η) p = A at *
  generalize qCount γ p = B at *
  push_cast
  gcongr

/-- **`Pr[G] ≥ gLo`** for odd `η`-bit `p` (from `prob_keyGood_ge`). -/
lemma gLo_le_prob {γ ρ η τ p : ℕ} (hp : Odd p) (hhi : p < 2 ^ η) (hγ : η ≤ γ)
    (h2 : 2 * 2 ^ ρ < p) (hρ : 1 ≤ ρ) :
    gLo γ ρ η τ ≤ prob (iid (ApproxGCD.dist γ ρ p) (τ + 1)) {xs | keyGood p xs} := by
  refine le_trans ?_ (prob_keyGood_ge τ hp h2 hρ)
  unfold gLo
  have h1 : 1 / (2 : ℝ) ^ ρ ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  refine mul_le_mul_of_nonneg_left ?_ (by nlinarith)
  have rNlo : nLo γ η ≤ (qCount γ p : ℝ) := by
    unfold nLo; exact_mod_cast qCount_ge hp.pos hhi hγ
  have : 2 * ((τ : ℝ) + 1) / qCount γ p ≤ 2 * (τ + 1) / nLo γ η :=
    div_le_div_of_nonneg_left (by positivity) (by unfold nLo; positivity) rNlo
  linarith

/-! ### Theorem 1 -/

/-- **Real vs. simulated attack**: `Adv(A) ≤ Adv_DGHV(redA A) + Δ`. -/
theorem romAttackAdv_le {γ ρ η lam τ ρ' : ℕ} (A : RomKey τ → ℤ → PMF (ZMod 2))
    (hη : 2 ≤ η) (hγ : η ≤ γ) (hρ : 1 ≤ ρ) (h2 : 2 * 2 ^ ρ < 2 ^ (η - 1))
    (hg : 0 < gLo γ ρ η τ) :
    romAttackAdv γ ρ η lam τ ρ' A ≤ attackAdv γ ρ η τ ρ' (redA lam η A) + romDelta γ ρ η lam τ := by
  have hΔ : 0 ≤ romDelta γ ρ η lam τ := by
    unfold romDelta lemma1Hi; positivity
  set X := romAttackExp γ ρ η lam τ ρ' A
  set Y := attackExp γ ρ η τ ρ' (redA lam η A)
  have hY : Y = (keyDist η).bind fun p =>
      ((condOr (iid (lemma1D' γ ρ η lam p) (τ + 1)) (xsOf ⁻¹' {xs | keyGood p xs})).map
        romKeyOf).bind (romGame ρ' A) := by
    simp only [Y, attackExp, simKeyGen_eq, simGame_eq]
  have htv : tv X Y ≤ ENNReal.ofReal (romDelta γ ρ η lam τ) := by
    rw [hY]
    refine tv_bind_right _ _ _ fun p hp => ?_
    obtain ⟨j, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    have hodd := oddKey_odd hη j
    obtain ⟨hlo, hhi⟩ := oddKey_mem hη j
    set p := oddKey η j
    have : NeZero p := ⟨hodd.pos.ne'⟩
    have hGp := gLo_le_prob (τ := τ) hodd hhi hγ (by omega) hρ
    have hG0 : (iid (dist γ ρ p) (τ + 1)).toOuterMeasure {xs | keyGood p xs} ≠ 0 := by
      intro h0; unfold prob at hGp; rw [h0] at hGp; simp at hGp; linarith
    rw [romKeyGen, bind_map, bind_map]
    refine (tv_bind_left _ _ _).trans ((tv_romKeyGen_le γ ρ η lam τ p hG0).trans ?_)
    have hfin : 2 * ((τ + 1 : ℕ) * tv (lemma1D γ ρ η lam p) (lemma1D' γ ρ η lam p)) /
        (iid (dist γ ρ p) (τ + 1)).toOuterMeasure {xs | keyGood p xs} ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp)
        (ne_top_of_le_ne_top ENNReal.one_ne_top (tv_le_one _ _)))) hG0
    rw [ENNReal.le_ofReal_iff_toReal_le hfin hΔ]
    simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat]
    have ht := tv_lemma1_toReal_le (lam := lam) (ρ := ρ) hlo hhi (by omega) hγ
    unfold romDelta
    have hGp' : gLo γ ρ η τ ≤
        ((iid (dist γ ρ p) (τ + 1)).toOuterMeasure {xs | keyGood p xs}).toReal := hGp
    push_cast
    rw [← mul_assoc]
    exact div_le_div₀ (by unfold lemma1Hi; positivity) (by gcongr) hg hGp'
  have h1 := probTrue_bind_le_add_tv X Y PMF.pure
  rw [PMF.bind_pure, PMF.bind_pure] at h1
  have h2 : (tv X Y).toReal ≤ romDelta γ ρ η lam τ :=
    ENNReal.toReal_le_of_le_ofReal hΔ htv
  unfold romAttackAdv attackAdv
  linarith

/-- **Theorem 1** of [CNT12] (variant of the proof, see the module docstring): an attack with
advantage `ε + Δ` on the compressed-key scheme in the ROM gives the approximate-GCD solver of
[DGHV10, Theorem 4.2] (`solverB` run with `redA A`), with the same success bound. -/
theorem theorem_1 {γ ρ η lam τ ρ' n fuel k K Kz L T : ℕ} (A : RomKey τ → ℤ → PMF (ZMod 2))
    (hη : 2 ≤ η) (hγ : η + 1 ≤ γ) (hρ : 1 ≤ ρ) (h4 : 4 * 2 ^ ρ < 2 ^ (η - 1))
    (hn2 : 2 * γ < n) (hf2 : γ < fuel) {ε σ : ℝ} (hε0 : 0 < ε) (hσ0 : 0 < σ)
    (hσδ : 2 * σ + (4 * ((6 * τ + 2) * 2 ^ ρ) : ℕ) / (rCount ρ' : ℝ) ≤ ε / 8)
    (herr : errB n fuel k ε ≤ 1)
    (hpz0 : 0 ≤ 7 / 18 - 2 * (2 * 2 ^ ρ + 4) / (nLo γ η - 1))
    (hg : 0 < gLo γ ρ η τ)
    (hA : ε + romDelta γ ρ η lam τ ≤ romAttackAdv γ ρ η lam τ ρ' A) :
    ε * (1 - (1 - sOne γ ρ η τ n fuel k ε σ) ^ T - T * betaOne γ ρ η ^ L) ≤
      searchAdv γ ρ η (nSamples τ K Kz L T) (solverB η ρ ρ' n fuel k K Kz L T (redA lam η A)) := by
  have := romAttackAdv_le (ρ' := ρ') A hη (by omega) hρ (by omega) hg (lam := lam)
  exact theorem_4_2 (redA lam η A) hη hγ hρ h4 hn2 hf2 hε0 hσ0 hσδ herr hpz0 (by linarith)

end FheSchemes.DGHV.CNT12
