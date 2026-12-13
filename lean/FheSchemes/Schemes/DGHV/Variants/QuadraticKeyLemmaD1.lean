/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Variants.QuadraticKey
import FheSchemes.Schemes.DGHV.Security.Lemma43
import FheSchemes.Common.Probability.QuadraticHash

/-!
# Learn-LSB ciphertexts are almost fresh encryptions ([CMNT11, Lemma D.1])

"**Lemma D.1.** Fix the parameters `(ρ, ρ', η, γ, τ)` and the secret key `sk = p`. Let
`pk = (x_0, x_{1,0}, x_{1,1}, …, x_{β,0}, x_{β,1})` be generated at random as in the KeyGen.
For every integer `x* ∈ [0, 2^γ)` that is at most `2^ρ` away from a multiple of `p`, consider
`C_pk(x*) = {b_{i,j} ← [0, 2^α), r ← (−2^{ρ'}, 2^{ρ'}) : output
c = [x* + 2r + 2·Σ b_{i,j}·x_{i,0}·x_{j,1}]_{x_0}}`. Then with overwhelming probability (over
the choice of `sk, pk`), every distribution `C_pk(x*)` is statistically close to
`Encrypt(pk, m = [x*]_2)`."

`lemma_D_1` is the precise version for a **fixed** key `x_0 = q_0·p`, `x_{i,b} = p·q_{i,b} +
r_{i,b}` (the "with overwhelming probability over pk" part is `QuadraticKeyLemmaD1Avg`). With
`x* = q*·p + (m + 2s)`:

* `x_{i,0}·x_{j,1} = Y_{ij}·p + r_{i,0}·r_{j,1}` with
  `Y_{ij} = p·q_{i,0}·q_{j,1} + q_{i,0}·r_{j,1} + r_{i,0}·q_{j,1}` (`x_mul_x`);
* the reduction mod the exact `x_0 = q_0·p` acts on `A·p + e` as `(A mod q_0)·p + e`;
* both distributions are `(quotient mod q_0)·p + m + 2(r + t)` with small shifts `t`
  (drowned by `r`, as in [DGHV10, Lemma 4.3]) and quotients that are bijective images
  (`q_0` odd) of `σ(b) = Σ b_{ij}·Y_{ij} mod q_0`.

Result: `d(C_pk(x*), Encrypt(pk, m)) ≤ 2·d(σ, U_{ℤ_{q_0}}) + 4(2β²·2^{α+2ρ} + 2^ρ)/(2^{ρ'+1} − 1)`.

**Note.** The paper writes the quotient of a regular ciphertext as
"`q_p(c) = Σ b_{i,j}·q_{i,0}·q_{j,1} mod q_0`"; the actual quotient is `2·Σ b_{ij}·Y_{ij}`,
which involves the noise `r_{i,b}` of the key. Its uniformity is reduced to Lemma 4.2/Cor 4.1
for the shifted hash `Σ b_{ij}·u_i·v_j − Σ b_{ij}·r_{i,0}·r_{j,1}`, `u_i = [x_{i,0}]_{q_0}`, in
`QuadraticKeyLemmaD1Avg`.
-/

namespace FheSchemes.DGHV.CMNT11

open PMF ApproxGCD Finset QuadraticHash

variable {β α : ℕ}

/-- The coins `b ∈ [0, 2^α)^{β×β}` as integers. -/
def bZ (b : Input β α) : Fin β → Fin β → ℤ := fun i j => ((b i j : ℕ) : ℤ)

/-- **Definition** (`Encrypt(pk, m)` as a distribution, [CMNT11, §3.1]). -/
noncomputable def encDist (pk : PublicKey β) (α ρ' : ℕ) (m : ZMod 2) : PMF ℤ :=
  (uniform (Input β α)).bind fun b => (noise ρ').map fun r => enc pk m (bZ b) r

/-- **Definition** (`C_pk(x*)`, [CMNT11, Lemma D.1]; Learn-LSB line 3 with `x* = z + m_k`). -/
noncomputable def cDist (pk : PublicKey β) (α ρ' : ℕ) (xs : ℤ) : PMF ℤ :=
  (uniform (Input β α)).bind fun b => (noise ρ').map fun r =>
    centered (((xs + 2 * r + 2 * ∑ i, ∑ j, bZ b i j * pk.x i 0 * pk.x j 1 : ℤ)) :
      ZMod pk.x0.toNat)

/-- `Y_{ij} = p·q_{i,0}·q_{j,1} + q_{i,0}·r_{j,1} + r_{i,0}·q_{j,1}`. -/
def Ymat (p : ℕ) (q rr : Fin β → Fin 2 → ℤ) (i j : Fin β) : ℤ :=
  p * q i 0 * q j 1 + q i 0 * rr j 1 + rr i 0 * q j 1

lemma x_mul_x (p : ℕ) (q0 : ℤ) (q rr : Fin β → Fin 2 → ℤ) (i j : Fin β) :
    (keyGen p q0 q rr).x i 0 * (keyGen p q0 q rr).x j 1 = Ymat p q rr i j * p + rr i 0 * rr j 1 := by
  simp only [keyGen, Ymat]; ring

/-- `σ(b) = Σ b_{ij}·Y_{ij} ∈ ℤ_{q_0}` for uniform `b`: the quantity whose uniformity the
leftover hash lemma controls. -/
noncomputable def sigmaDist (q0 : ℤ) [NeZero q0.toNat] (Y : Fin β → Fin β → ℤ) :
    PMF (ZMod q0.toNat) :=
  (uniform (Input β α)).map fun b => ∑ i, ∑ j, ((bZ b i j * Y i j : ℤ) : ZMod q0.toNat)

/-- The quotient `(c + u·S(b)) mod q_0` for a unit `u` is within `d(S mod q_0, U)` of uniform. -/
lemma tv_quot_le {X : Type*} [Fintype X] [Nonempty X] (q0 : ℤ) [NeZero q0.toNat] (hq0 : 0 < q0)
    (S : X → ℤ) (c : ℤ) (u : (ZMod q0.toNat)ˣ) (uz : ℤ) (hu : ((uz : ℤ) : ZMod q0.toNat) = u) :
    tv ((uniform X).map fun b => (c + uz * S b) % q0) (icoU 0 q0.toNat) ≤
      tv ((uniform X).map fun b => ((S b : ℤ) : ZMod q0.toNat)) (uniform (ZMod q0.toNat)) := by
  have hq0' : ((q0.toNat : ℕ) : ℤ) = q0 := Int.toNat_of_nonneg hq0.le
  let e : ZMod q0.toNat ≃ ZMod q0.toNat :=
    (Units.mulLeft u).trans (Equiv.addLeft (c : ZMod q0.toNat))
  have h1 : (uniform X).map (fun b => (c + uz * S b) % q0) =
      (((uniform X).map fun b => ((S b : ℤ) : ZMod q0.toNat)).map e).map
        fun z => ((z.val : ℕ) : ℤ) := by
    rw [map_comp, map_comp]
    congr 1; funext b
    simp only [Function.comp_apply, e, Equiv.trans_apply, Units.mulLeft_apply, Equiv.coe_addLeft]
    have : ((c : ZMod q0.toNat) + (u : ZMod q0.toNat) * ((S b : ℤ) : ZMod q0.toNat)) =
        (((c + uz * S b : ℤ)) : ZMod q0.toNat) := by rw [← hu]; push_cast; ring
    rw [this, ZMod.val_intCast, hq0']
  rw [h1, ← uniform_zmod_map_val]
  exact (tv_map _ _ _).trans (tv_map_equiv_uniform _ e)

lemma abs_sum_rr_le {ρ : ℕ} (rr : Fin β → Fin 2 → ℤ) (hr : ∀ i b, |rr i b| ≤ 2 ^ ρ)
    (b : Input β α) :
    |∑ i, ∑ j, bZ b i j * (rr i 0 * rr j 1)| ≤ β ^ 2 * (2 ^ α * 2 ^ ρ * 2 ^ ρ) := by
  have hterm : ∀ i j, |bZ b i j * (rr i 0 * rr j 1)| ≤ 2 ^ α * 2 ^ ρ * 2 ^ ρ := by
    intro i j
    have hb0 : 0 ≤ bZ b i j := by simp [bZ]
    have hb1 : bZ b i j ≤ 2 ^ α := by
      simp only [bZ]; exact_mod_cast (b i j).isLt.le
    rw [abs_mul, abs_mul, abs_of_nonneg hb0, mul_assoc]
    exact mul_le_mul hb1 (mul_le_mul (hr i 0) (hr j 1) (abs_nonneg _) (by positivity))
      (by positivity) (by positivity)
  calc |∑ i, ∑ j, bZ b i j * (rr i 0 * rr j 1)|
      ≤ ∑ i, ∑ j, |bZ b i j * (rr i 0 * rr j 1)| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin β, ∑ _j : Fin β, (2 : ℤ) ^ α * 2 ^ ρ * 2 ^ ρ :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hterm i j
    _ = β ^ 2 * (2 ^ α * 2 ^ ρ * 2 ^ ρ) := by simp [sum_const]; ring

/-- **Lemma D.1** ([CMNT11, App. D], precise form for a fixed key; see the module docstring).
For `x_0 = q_0·p` with `q_0 > 0` odd, `x_{i,b} = p·q_{i,b} + r_{i,b}` with `|r_{i,b}| ≤ 2^ρ`,
and `x* = q*·p + (m + 2s)` with `|s| ≤ 2^ρ`:
`d(C_pk(x*), Encrypt(pk, m)) ≤ 2·d(σ, U) + 4(2β²·2^{α+2ρ} + 2^ρ)/(2^{ρ'+1} − 1)`. -/
theorem lemma_D_1 {p ρ ρ' : ℕ} (hp : 0 < p) (q0 : ℤ) [NeZero q0.toNat] (hodd : Odd q0)
    (q rr : Fin β → Fin 2 → ℤ) (hr : ∀ i b, |rr i b| ≤ 2 ^ ρ) (m : ZMod 2) (qs s : ℤ)
    (hs : |s| ≤ 2 ^ ρ) :
    tv (cDist (keyGen p q0 q rr) α ρ' (qs * p + ((m.val : ℤ) + 2 * s)))
        (encDist (keyGen p q0 q rr) α ρ' m) ≤
      2 * tv (sigmaDist (α := α) q0 (Ymat p q rr)) (uniform (ZMod q0.toNat)) +
        ((4 * (2 * (β ^ 2 * (2 ^ α * 2 ^ ρ * 2 ^ ρ)) + 2 ^ ρ) : ℕ) : ENNReal) /
          (rCount ρ' : ℕ) := by
  have hq0 : 0 < q0 := by have := NeZero.ne q0.toNat; omega
  set pk := keyGen p q0 q rr
  have hx0pos : 0 < pk.x0 := by simp only [pk, keyGen]; positivity
  have hx0 : pk.x0 = q0 * p + 0 := by simp [pk, keyGen]
  set Φ : ℤ → ℤ → ℤ := fun a e =>
    centered (((a * p + ((m.val : ℤ) + 2 * e)) : ℤ) : ZMod pk.x0.toNat) with hΦ
  set SY : Input β α → ℤ := fun b => ∑ i, ∑ j, bZ b i j * Ymat p q rr i j
  set tE : Input β α → ℤ := fun b => ∑ i, ∑ j, bZ b i j * (rr i 0 * rr j 1)
  set tC : Input β α → ℤ := fun b => s + tE b
  have hsum : ∀ b : Input β α, ∑ i, ∑ j, bZ b i j * pk.x i 0 * pk.x j 1 = SY b * p + tE b := by
    intro b
    have h : ∀ i j, bZ b i j * pk.x i 0 * pk.x j 1 =
        bZ b i j * Ymat p q rr i j * p + bZ b i j * (rr i 0 * rr j 1) := by
      intro i j; rw [mul_assoc, x_mul_x]; ring
    simp only [h, sum_add_distrib, SY, tE, sum_mul]
  have hE : encDist pk α ρ' m = (uniform (Input β α)).bind fun b =>
      (noise ρ').map fun r => Φ ((2 * SY b) % q0) (r + tE b) := by
    unfold encDist
    congr 1; funext b; congr 1; funext r
    simp only [enc, hΦ]
    congr 1
    rw [hsum, show ((m.val : ℤ) + 2 * r + 2 * (SY b * p + tE b)) =
      (2 * SY b) * p + ((m.val : ℤ) + 2 * r + 2 * tE b) by ring, cls_mul_add hx0 hx0pos]
    congr 1; ring
  have hC : cDist pk α ρ' (qs * p + ((m.val : ℤ) + 2 * s)) = (uniform (Input β α)).bind
      fun b => (noise ρ').map fun r => Φ ((qs + 2 * SY b) % q0) (r + tC b) := by
    unfold cDist
    congr 1; funext b; congr 1; funext r
    simp only [hΦ]
    congr 1
    rw [hsum, show (qs * p + ((m.val : ℤ) + 2 * s) + 2 * r + 2 * (SY b * p + tE b)) =
      (qs + 2 * SY b) * p + ((m.val : ℤ) + 2 * s + 2 * r + 2 * tE b) by ring,
      cls_mul_add hx0 hx0pos]
    congr 1; simp only [tC]; ring
  -- bounds on the shifts
  set T0 : ℕ := β ^ 2 * (2 ^ α * 2 ^ ρ * 2 ^ ρ)
  have hTE : ∀ b, (tE b).natAbs ≤ T0 := fun b => by
    have := abs_sum_rr_le rr hr b
    have h' : ((tE b).natAbs : ℤ) ≤ T0 := by
      rw [Int.natCast_natAbs]; simp only [T0]; push_cast; exact this
    exact_mod_cast h'
  have hTC : ∀ b, (tC b).natAbs ≤ T0 + 2 ^ ρ := fun b => by
    have := abs_sum_rr_le rr hr b
    have h1 : |tC b| ≤ T0 + 2 ^ ρ := by
      simp only [tC, T0]; push_cast
      refine (abs_add_le _ _).trans ?_; linarith
    have h' : ((tC b).natAbs : ℤ) ≤ T0 + 2 ^ ρ := by rw [Int.natCast_natAbs]; exact h1
    exact_mod_cast h'
  set K : ℤ → PMF ℤ := fun a => (noise ρ').map fun r => Φ a r
  have s1 := tv_noise_shift ρ' (uniform (Input β α)) (fun b => (qs + 2 * SY b) % q0) tC _ hTC Φ
  have s3 := tv_noise_shift ρ' (uniform (Input β α)) (fun b => (2 * SY b) % q0) tE _ hTE Φ
  have hunit : IsUnit ((2 : ℤ) : ZMod q0.toNat) := by
    rw [Int.cast_ofNat, ← Nat.cast_ofNat, ZMod.isUnit_iff_coprime]
    obtain ⟨k, hk⟩ := hodd
    exact Nat.coprime_two_left.mpr ⟨k.toNat, by omega⟩
  have hσ : (uniform (Input β α)).map (fun b => ((SY b : ℤ) : ZMod q0.toNat)) =
      sigmaDist (α := α) q0 (Ymat p q rr) := by
    unfold sigmaDist; congr 1; funext b; simp only [SY]; push_cast; rfl
  have hB : tv ((uniform (Input β α)).map fun b => (2 * SY b) % q0) (icoU 0 q0.toNat) ≤
      tv (sigmaDist (α := α) q0 (Ymat p q rr)) (uniform (ZMod q0.toNat)) := by
    have := tv_quot_le q0 hq0 SY 0 hunit.unit 2 (by simp)
    rw [hσ] at this; simpa using this
  have hB' : tv ((uniform (Input β α)).map fun b => (qs + 2 * SY b) % q0) (icoU 0 q0.toNat) ≤
      tv (sigmaDist (α := α) q0 (Ymat p q rr)) (uniform (ZMod q0.toNat)) := by
    have := tv_quot_le q0 hq0 SY qs hunit.unit 2 (by simp)
    rwa [hσ] at this
  have smid : tv (((uniform (Input β α)).map fun b => (qs + 2 * SY b) % q0).bind K)
      (((uniform (Input β α)).map fun b => (2 * SY b) % q0).bind K) ≤
      2 * tv (sigmaDist (α := α) q0 (Ymat p q rr)) (uniform (ZMod q0.toNat)) := by
    refine (tv_bind_left _ _ _).trans ?_
    refine (tv_triangle _ (icoU 0 q0.toNat) _).trans ?_
    rw [two_mul, tv_comm (icoU 0 q0.toNat)]
    exact add_le_add hB' hB
  rw [hC, hE]
  calc _ ≤ tv _ (((uniform (Input β α)).map fun b => (qs + 2 * SY b) % q0).bind K) +
        tv (((uniform (Input β α)).map fun b => (qs + 2 * SY b) % q0).bind K) _ :=
        tv_triangle _ _ _
    _ ≤ tv _ (((uniform (Input β α)).map fun b => (qs + 2 * SY b) % q0).bind K) +
        (tv (((uniform (Input β α)).map fun b => (qs + 2 * SY b) % q0).bind K)
          (((uniform (Input β α)).map fun b => (2 * SY b) % q0).bind K) +
         tv (((uniform (Input β α)).map fun b => (2 * SY b) % q0).bind K) _) := by
        gcongr; exact tv_triangle _ _ _
    _ ≤ ((4 * (T0 + 2 ^ ρ) : ℕ) : ENNReal) / (rCount ρ' : ℕ) +
        (2 * tv (sigmaDist (α := α) q0 (Ymat p q rr)) (uniform (ZMod q0.toNat)) +
          ((4 * T0 : ℕ) : ENNReal) / (rCount ρ' : ℕ)) := by
        exact add_le_add s1 (add_le_add smid (by rw [tv_comm]; exact s3))
    _ = _ := by
        rw [add_left_comm, ENNReal.div_add_div_same, ← Nat.cast_add]
        congr 3; simp only [T0]; ring

end FheSchemes.DGHV.CMNT11
