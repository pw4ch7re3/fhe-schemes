import FheSchemes.Schemes.TFHE.Bootstrapping.Programmable

/-!
# Generalized programmable bootstrapping and PBSmanyLUT  ([CLOT21, §3.2, §4.3, Algorithms 3, 6,
Theorems 4, 7])

Chillotti–Ligier–Orfila–Tap generalize the modulus switching of the TFHE bootstrapping with two
parameters `κ ∈ ℤ` (number of MSBs dropped) and `ϑ ∈ ℕ` (number of LSBs set to `0`):
[CLOT21, Algorithm 3 lines 2–3] `a'_i = ⌊a_i · 2N · 2^{κ−ϑ} / q⌉ · 2^ϑ mod 2N`. We work on the torus
(`ℤ_q ≅ q⁻¹ℤ/ℤ`, [CLOT21, Remark 1]), so `a_i / q` becomes a real lift of `a_i ∈ 𝕋`.

* `msRound`, `genRotExp` : the modulus switching and the rotation exponent
  `z = b' − ∑ K_i a'_i`.
* `genPbsAcc`, `genPbsAt`, `IsSample.genPbsAt` : blind rotation of the LUT and sample extraction
  at position `j` ([CLOT21, Algorithm 3 line 6] for `j = 0`, Algorithm 6 line 7 for `j < 2^ϑ`);
  the output encrypts `aext 𝓋 (z + j)` with the error of [CGGI20, Theorem 6.2].
* `genRotExp_approx` : the plaintext modulus switching ([CLOT21, §3.2, PTModSwitch]):
  `|z − 2N·2^κ (φ̂ + t)| ≤ 2^ϑ (n+1)/2` for a lift `φ̂` of the phase and some `t ∈ ℤ`.
* `manyLUT` : the `r`-redundant LUT of `2^ϑ` functions with the shift `X^{−r/2}`
  ([CLOT21, §2 footnote 1, §4.3]); `aext_manyLUT_of_near` reads it off.
* `IsSample.genPbsAt_of_nat` : [CLOT21, Theorems 4 and 7] for `κ ≥ 0` (worst case; our bound):
  if `‖2^κ φ − m/(2p)‖ ≤ A` and `2N A + 2^ϑ (n+1)/2 < r/2`, output `j` encrypts
  `(−1)^β f_j(m')` with `β = ⌊m/p⌋ mod 2`, `m' = m mod p`.
* `IsSample.genPbsAt_neg_one` : the case `κ = −1` used by the WoP-PBS ([CLOT21, Algorithm 4]):
  the sign `β` is not determined by the plaintext ("a random bit"), but it does not depend on the
  LUT, so all LUTs rotated by the same input share it.
* `pbsManyLUT`, `IsSample.pbsManyLUT` : [CLOT21, Algorithm 6, Theorem 7], `2^ϑ` outputs from one
  blind rotation.

Remark (our analysis): [CLOT21, §3.2] states that for `κ < 0`, `m' = m` and only the sign bit is
random. This holds for `κ = −1`; for `κ ≤ −2` the unknown integer `t` above shifts the rotation by
`2N·2^κ t`, a multiple of `N/2^{−κ−1}` that is not a (signed) period of the LUT. We formalize
`κ ∈ ℕ` and `κ = −1`. Our bounds are worst-case; the paper gives variances.
-/

namespace FheSchemes

namespace TFHE

open Polynomial NegacyclicPoly Torus

variable {n N kbar ℓ : ℕ} [NeZero N] {g : Fin ℓ → TN N}

/-- **Algorithm.** [CLOT21, Algorithm 3 lines 2–3]: `a' = 2^ϑ ⌊â · 2N · 2^{κ−ϑ}⌉` for a lift `â`
of `a ∈ 𝕋` (only its class modulo `2N` matters when `κ ≥ 0`). -/
noncomputable def msRound (N : ℕ) (κ : ℤ) (ϑ : ℕ) (x : Torus) : ℤ :=
  2 ^ ϑ * round (lift x * (2 * N * (2 : ℝ) ^ κ / 2 ^ ϑ))

/-- **Definition.** The rotation exponent `z = b' − ∑ K_i a'_i` of the generalized PBS. -/
noncomputable def genRotExp (N : ℕ) (κ : ℤ) (ϑ : ℕ) (K : Fin n → ℤ) (c : Fin (n + 1) → Torus) :
    ℤ :=
  msRound N κ ϑ (c (Fin.last n)) - ∑ i, K i * msRound N κ ϑ (c i.castSucc)

/-- **Algorithm.** [CLOT21, Algorithm 3 line 5]: `CT ← BlindRotate(CT_f, {a'_i}, BSK)` with the
trivial encryption `CT_f = (0, P_f)`. -/
noncomputable def genPbsAcc (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) (v : TN N)
    (BK : Fin n → TGSWSample (TN N) kbar ℓ) (κ : ℤ) (ϑ : ℕ) (c : Fin (n + 1) → Torus) :
    Fin (kbar + 1) → TN N :=
  blindRotate (monoAction N) D (trivialSample v) (fun i => msRound N κ ϑ (c i.castSucc))
    (msRound N κ ϑ (c (Fin.last n))) BK

/-- **Algorithm.** [CLOT21, Algorithm 3 line 6] (`j = 0`, `GenPBS`) and Algorithm 6 line 7
(`PBSmanyLUT`, `j < 2^ϑ`): `SampleExtract_j(CT)`. -/
noncomputable def genPbsAt (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) (v : TN N)
    (BK : Fin n → TGSWSample (TN N) kbar ℓ) (κ : ℤ) (ϑ : ℕ) (j : Fin N)
    (c : Fin (n + 1) → Torus) : Fin (kbar * N + 1) → Torus :=
  sampleExtract j (genPbsAcc D v BK κ ϑ c)

/-- **Theorem.** The output of `genPbsAt` at position `j` encrypts `aext 𝓋 (z + j)` with the
bootstrapping error of [CGGI20, Theorem 6.2]. -/
theorem IsSample.genPbsAt (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) (v : TN N)
    {K : Fin n → ℤ} (hK : ∀ i, K i = 0 ∨ K i = 1)
    {Kbar : Fin (kbar * N) → ℤ} (hKbar : ∀ x, Kbar x = 0 ∨ Kbar x = 1)
    {BK : Fin n → TGSWSample (TN N) kbar ℓ} {ABK : ℝ}
    (hBK : ∀ i, IsTGSW (trlweKey Kbar) g (BK i) (K i : ℤ[X]) ABK) (κ : ℤ) (ϑ : ℕ) (j : Fin N)
    (c : Fin (n + 1) → Torus) :
    IsSample Kbar (TFHE.genPbsAt D v BK κ ϑ j c) (aext v (genRotExp N κ ϑ K c + j))
      (bootstrapNoise D n ABK) := by
  have hBR := IsSample.blindRotate (monoAction N) D (s := trlweKey Kbar) (κs := N)
    (by positivity) (norm_trlweKey_smul_le Kbar hKbar) (IsSample.trivial _ v)
    (fun i => msRound N κ ϑ (c i.castSucc)) (msRound N κ ϑ (c (Fin.last n))) K hK hBK
  have hSE := hBR.sampleExtract j
  have hmsg : ((monoAction N).mono (-(msRound N κ ϑ (c (Fin.last n)) -
      ∑ i, K i * msRound N κ ϑ (c i.castSucc))) • v).coeff j =
      aext v (genRotExp N κ ϑ K c + j) := by
    change (NegacyclicPoly.mono N _ • v).coeff j = _
    rw [mono_smul_coeff]
    simp only [genRotExp]
    congr 1; ring
  rw [hmsg] at hSE
  refine hSE.mono (le_of_eq ?_)
  simp [bootstrapNoise]

/-- **Theorem.** [CLOT21, §3.2] plaintext modulus switching: for a binary key,
`|z − 2N·2^κ (φ̂ + t)| ≤ 2^ϑ (n+1)/2` for the lift `φ̂` of the phase and some integer `t`. -/
theorem genRotExp_approx (N : ℕ) (κ : ℤ) (ϑ : ℕ) {K : Fin n → ℤ} (hK : ∀ i, K i = 0 ∨ K i = 1)
    (c : Fin (n + 1) → Torus) :
    ∃ t : ℤ, |(genRotExp N κ ϑ K c : ℝ) - 2 * N * (2 : ℝ) ^ κ * (lift (phase K c) + t)| ≤
      2 ^ ϑ * (n + 1) / 2 := by
  set ρ : ℝ := 2 * N * (2 : ℝ) ^ κ / 2 ^ ϑ with hρdef
  have hρ : (2 : ℝ) ^ ϑ * ρ = 2 * N * (2 : ℝ) ^ κ := by
    rw [hρdef]; field_simp
  set e : Torus → ℝ := fun x => (round (lift x * ρ) : ℝ) - lift x * ρ with hedef
  have he : ∀ x, |e x| ≤ 1 / 2 := fun x => by
    have := abs_sub_round (lift x * ρ); rw [abs_sub_comm] at this; exact this
  set lb := lift (c (Fin.last n))
  set la : Fin n → ℝ := fun i => lift (c i.castSucc)
  have hcoe : (((lb - ∑ i, (K i : ℝ) * la i - lift (phase K c) : ℝ)) : Torus) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_sub, coe_lift, Torus.coe_sum, phase_apply]
    simp only [la, coe_lift]
    rw [sub_eq_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← zsmul_eq_mul, AddCircle.coe_zsmul, coe_lift]
  obtain ⟨t, ht⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 hcoe
  simp only [zsmul_eq_mul, mul_one] at ht
  refine ⟨t, ?_⟩
  have hz : (genRotExp N κ ϑ K c : ℝ) =
      2 ^ ϑ * ρ * (lb - ∑ i, (K i : ℝ) * la i) + 2 ^ ϑ * (e (c (Fin.last n)) -
        ∑ i, (K i : ℝ) * e (c i.castSucc)) := by
    simp only [genRotExp, msRound, e, lb, la]
    push_cast
    rw [← hρdef]
    have h1 : ∑ x, (K x : ℝ) * ((2:ℝ) ^ ϑ * (round (lift (c x.castSucc) * ρ) : ℝ)) =
        2 ^ ϑ * ∑ x, (K x : ℝ) * (round (lift (c x.castSucc) * ρ) : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ x, (K x : ℝ) * ((round (lift (c x.castSucc) * ρ) : ℝ) - lift (c x.castSucc) * ρ) =
        ∑ x, (K x : ℝ) * (round (lift (c x.castSucc) * ρ) : ℝ) -
          ρ * ∑ x, (K x : ℝ) * lift (c x.castSucc) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2]; ring
  have ht' : lb - ∑ i, (K i : ℝ) * la i = lift (phase K c) + t := by linarith
  rw [hz, hρ, ht', add_sub_cancel_left]
  have hsum : |∑ i, (K i : ℝ) * e (c i.castSucc)| ≤ n * (1 / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |(K i : ℝ) * e (c i.castSucc)| ≤ ∑ _i : Fin n, (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun i _ => by
            rcases hK i with h | h <;> simp only [h, Int.cast_zero, Int.cast_one, zero_mul,
              one_mul, abs_zero]
            · norm_num
            · exact he _
      _ = n * (1 / 2) := by simp
  have hb := he (c (Fin.last n))
  have h2pos : (0 : ℝ) < 2 ^ ϑ := by positivity
  rw [abs_mul, abs_of_pos h2pos]
  have := abs_sub (e (c (Fin.last n))) (∑ i, (K i : ℝ) * e (c i.castSucc))
  have : |e (c (Fin.last n)) - ∑ i, (K i : ℝ) * e (c i.castSucc)| ≤ (n + 1) / 2 := by
    linarith
  calc (2:ℝ) ^ ϑ * |e (c (Fin.last n)) - ∑ i, (K i : ℝ) * e (c i.castSucc)|
      ≤ 2 ^ ϑ * ((n + 1) / 2) := mul_le_mul_of_nonneg_left this h2pos.le
    _ = 2 ^ ϑ * (n + 1) / 2 := by ring

/-- **Definition.** `(−1)^t · y`. -/
def signed (t : ℤ) (y : Torus) : Torus := if Even t then y else -y

theorem signed_signed (s t : ℤ) (y : Torus) : signed s (signed t y) = signed (s + t) y := by
  unfold signed
  by_cases hs : Even s <;> by_cases ht : Even t <;> simp [hs, ht, Int.even_add]

/-- **Definition.** The unshifted `r`-redundant LUT of `2^ϑ` functions ([CLOT21, §4.3]): the
coefficient of `X^u` is `f_{u mod 2^ϑ}(⌊u / r⌋)`, i.e. each block of `r` coefficients holds the
values of the `2^ϑ` functions at one input, interleaved. -/
def manyLUTBase (r ϑ : ℕ) (F : ℕ → ℕ → Torus) : TN N := ofFun fun u => F (u % 2 ^ ϑ) (u / r)

/-- **Definition.** [CLOT21, §2 footnote 1, §4.3]: the redundant LUT `P = X^{−r/2} · ∑ …` with
`r = 2h` (the shift centers each block on its input). For `ϑ = 0` it is the `r`-redundant LUT
of one function `f = F 0` used by `GenPBS`. -/
noncomputable def manyLUT (h ϑ : ℕ) (F : ℕ → ℕ → Torus) : TN N :=
  NegacyclicPoly.mono N (-(h : ℤ)) • manyLUTBase (2 * h) ϑ F

theorem aext_add_mul_signed (v : TN N) (w q : ℤ) : aext v (w + N * q) = signed q (aext v w) :=
  aext_add_mul v w q

/-- **Theorem.** Reading the redundant LUT: if `z` is a multiple of `2^ϑ` and
`|z − r m − N Q| < h` (`r = 2h`, `h = 2^ϑ b`, `N = p r`), then for `j < 2^ϑ`
`aext P (z + j) = (−1)^{Q + ⌊m/p⌋} f_j(m mod p)`. -/
theorem aext_manyLUT_of_near {p b ϑ : ℕ} (hN : N = p * (2 * (2 ^ ϑ * b)))
    (F : ℕ → ℕ → Torus) {j : ℕ} (hj : j < 2 ^ ϑ) {z m Q : ℤ} (hz : (2 ^ ϑ : ℤ) ∣ z)
    (hnear : |z - 2 * (2 ^ ϑ * b) * m - N * Q| < 2 ^ ϑ * b) :
    aext (manyLUT (N := N) (2 ^ ϑ * b) ϑ F) (z + j) =
      signed (Q + m / p) (F j (m % p).toNat) := by
  set P2 : ℤ := 2 ^ ϑ with hP2
  have hP2pos : 0 < P2 := by positivity
  have hNpos : (0 : ℤ) < N := by have := NeZero.pos N; exact_mod_cast this
  have hNz : (N : ℤ) = p * (2 * (P2 * b)) := by rw [hN]; push_cast; ring
  have hp : (0 : ℤ) < p := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · rw [h0] at hN; simp at hN; exact absurd hN (NeZero.ne N)
    · exact_mod_cast h0
  have hb : (0 : ℤ) < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0] at hN; simp at hN; exact absurd hN (NeZero.ne N)
    · exact_mod_cast h0
  -- shift by `h`
  have hshift : ∀ w : ℤ, aext (manyLUT (N := N) (2 ^ ϑ * b) ϑ F) w =
      aext (manyLUTBase (N := N) (2 * (2 ^ ϑ * b)) ϑ F) (w + P2 * b) := by
    intro w
    have := aext_of_forall (k := -((2 ^ ϑ * b : ℕ) : ℤ))
      (v := manyLUTBase (N := N) (2 * (2 ^ ϑ * b)) ϑ F)
      (w := manyLUT (N := N) (2 ^ ϑ * b) ϑ F) (fun i => by
        rw [manyLUT, mono_smul_coeff]) w
    rw [this]; congr 1; push_cast; ring
  obtain ⟨a, rfl⟩ := hz
  -- the position inside the window
  set d : ℤ := a + b - 2 * b * m - 2 * b * p * Q with hd
  have hdpos : 0 < P2 * d := by
    have := (abs_lt.1 hnear).1
    have e : P2 * d = P2 * a - 2 * (P2 * b) * m - N * Q + P2 * b := by
      rw [hd, hNz]; ring
    rw [e]; linarith
  have hdlt : P2 * d < P2 * (2 * b) := by
    have := (abs_lt.1 hnear).2
    have e : P2 * d = P2 * a - 2 * (P2 * b) * m - N * Q + P2 * b := by
      rw [hd, hNz]; ring
    rw [e]; linarith
  have hd0 : 0 < d := pos_of_mul_pos_right hdpos hP2pos.le
  have hd1 : d < 2 * b := lt_of_mul_lt_mul_left hdlt hP2pos.le
  have hd1' : d + 1 ≤ 2 * b := by omega
  have hjP : (j : ℤ) < P2 := by rw [hP2]; exact_mod_cast hj
  have hwin : P2 * d + j < 2 * (P2 * b) := by
    have : P2 * (d + 1) ≤ P2 * (2 * b) := mul_le_mul_of_nonneg_left hd1' hP2pos.le
    nlinarith
  set u : ℤ := P2 * d + j + 2 * (P2 * b) * (m % p) with hu
  have hmp0 : 0 ≤ m % p := Int.emod_nonneg _ hp.ne'
  have hmp1 : m % p < p := Int.emod_lt_of_pos _ hp
  have hu0 : 0 ≤ u := by positivity
  have huN : u < N := by
    rw [hNz]
    have : 2 * (P2 * b) * (m % p) ≤ 2 * (P2 * b) * (p - 1) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    nlinarith
  have hwrite : P2 * a + j + P2 * b = u + N * (Q + m / p) := by
    have hm := Int.emod_add_mul_ediv m p
    rw [hu, hNz, hd]
    linear_combination (-2 * P2 * b) * hm
  rw [hshift, hwrite, aext_add_mul_signed]
  congr 1
  -- read the coefficient
  have hmod : ((modIdx N u : ℕ) : ℤ) = u := by
    rw [modIdx_val]; exact Int.emod_eq_of_lt hu0 huN
  have hdiv0 : u / N = 0 := Int.ediv_eq_zero_of_lt hu0 huN
  have he0 : Even (0 : ℤ) := ⟨0, rfl⟩
  rw [aext, hdiv0]
  simp only [he0, ↓reduceIte, manyLUTBase, ofFun_coeff]
  have h1 : (modIdx N u : ℕ) % 2 ^ ϑ = j := by
    have : (((modIdx N u : ℕ) % 2 ^ ϑ : ℕ) : ℤ) = j := by
      push_cast
      rw [hmod, ← hP2, hu,
        show P2 * d + j + 2 * (P2 * b) * (m % p) = j + P2 * (d + 2 * b * (m % p)) by ring,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) hjP]
    exact_mod_cast this
  have h2 : (modIdx N u : ℕ) / (2 * (2 ^ ϑ * b)) = (m % p).toNat := by
    have : (((modIdx N u : ℕ) / (2 * (2 ^ ϑ * b)) : ℕ) : ℤ) = m % p := by
      push_cast
      rw [hmod, ← hP2, hu, Int.add_mul_ediv_left _ _ (by positivity),
        Int.ediv_eq_zero_of_lt (by positivity) hwin, zero_add]
    omega
  rw [h1, h2]

theorem genRotExp_dvd (N : ℕ) (κ : ℤ) (ϑ : ℕ) (K : Fin n → ℤ) (c : Fin (n + 1) → Torus) :
    (2 ^ ϑ : ℤ) ∣ genRotExp N κ ϑ K c :=
  (dvd_mul_right _ _).sub (Finset.dvd_sum fun _ _ => (dvd_mul_right _ _).mul_left _)

/-- **Theorem.** If the rotation exponent is within `h` of `r m + N Q`, output `j < 2^ϑ` of the
generalized PBS on the redundant LUT encrypts `(−1)^{Q + ⌊m/p⌋} f_j(m mod p)`. -/
theorem IsSample.genPbsAt_of_near (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) {p b ϑ : ℕ}
    (hN : N = p * (2 * (2 ^ ϑ * b))) (F : ℕ → ℕ → Torus)
    {K : Fin n → ℤ} (hK : ∀ i, K i = 0 ∨ K i = 1)
    {Kbar : Fin (kbar * N) → ℤ} (hKbar : ∀ x, Kbar x = 0 ∨ Kbar x = 1)
    {BK : Fin n → TGSWSample (TN N) kbar ℓ} {ABK : ℝ}
    (hBK : ∀ i, IsTGSW (trlweKey Kbar) g (BK i) (K i : ℤ[X]) ABK) (κ : ℤ) (j : Fin N)
    (hj : (j : ℕ) < 2 ^ ϑ) {c : Fin (n + 1) → Torus} {m Q : ℤ}
    (hnear : |(genRotExp N κ ϑ K c : ℝ) - 2 * (2 ^ ϑ * b) * m - N * Q| < 2 ^ ϑ * b) :
    IsSample Kbar (TFHE.genPbsAt D (manyLUT (2 ^ ϑ * b) ϑ F) BK κ ϑ j c)
      (signed (Q + m / p) (F j (m % p).toNat)) (bootstrapNoise D n ABK) := by
  have key := IsSample.genPbsAt D (manyLUT (2 ^ ϑ * b) ϑ F) hK hKbar hBK κ ϑ j c
  have hnear' : |genRotExp N κ ϑ K c - 2 * (2 ^ ϑ * b) * m - N * Q| < 2 ^ ϑ * b := by
    exact_mod_cast hnear
  rwa [aext_manyLUT_of_near hN F hj (genRotExp_dvd N κ ϑ K c) hnear'] at key

/-- **Theorem.** [CLOT21, Theorems 4 and 7] for `κ ≥ 0` (worst case; our bound): if
`‖2^κ φ − m/(2p)‖ ≤ A` and `2N A + 2^ϑ (n+1)/2 < h` (`h = r/2 = 2^ϑ b`, `N = p r`), output
`j < 2^ϑ` encrypts `(−1)^β f_j(m')` with `(β, m') = (⌊m/p⌋ mod 2, m mod p)` (PTModSwitch), with
the error of [CGGI20, Theorem 6.2]. -/
theorem IsSample.genPbsAt_of_nat (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) {p b ϑ : ℕ}
    (hN : N = p * (2 * (2 ^ ϑ * b))) (F : ℕ → ℕ → Torus)
    {K : Fin n → ℤ} (hK : ∀ i, K i = 0 ∨ K i = 1)
    {Kbar : Fin (kbar * N) → ℤ} (hKbar : ∀ x, Kbar x = 0 ∨ Kbar x = 1)
    {BK : Fin n → TGSWSample (TN N) kbar ℓ} {ABK : ℝ}
    (hBK : ∀ i, IsTGSW (trlweKey Kbar) g (BK i) (K i : ℤ[X]) ABK) (κ : ℕ) (j : Fin N)
    (hj : (j : ℕ) < 2 ^ ϑ) {c : Fin (n + 1) → Torus} {m : ℤ} {A : ℝ}
    (hc : ‖(2 ^ κ : ℕ) • phase K c - (((m : ℝ) / (2 * p) : ℝ) : Torus)‖ ≤ A)
    (hA : 2 * N * A + 2 ^ ϑ * (n + 1) / 2 < 2 ^ ϑ * b) :
    IsSample Kbar (TFHE.genPbsAt D (manyLUT (2 ^ ϑ * b) ϑ F) BK κ ϑ j c)
      (signed (m / p) (F j (m % p).toNat)) (bootstrapNoise D n ABK) := by
  obtain ⟨t, ht⟩ := genRotExp_approx N κ ϑ hK c
  have hp : (p : ℝ) ≠ 0 := by
    rintro h; have : p = 0 := by exact_mod_cast h
    rw [this, zero_mul] at hN; exact NeZero.ne N hN
  set x : ℝ := (2 : ℝ) ^ κ * lift (phase K c) - m / (2 * p)
  have hx : |x - round x| ≤ A := by
    rw [← norm_coe_eq]
    convert hc using 2
    simp only [x, AddCircle.coe_sub]
    congr 1
    rw [← coe_lift (phase K c), ← AddCircle.coe_nsmul, coe_lift, nsmul_eq_mul]
    push_cast; ring_nf
  have key := IsSample.genPbsAt_of_near D hN F hK hKbar hBK κ j hj
    (m := m) (Q := 2 * (round x + 2 ^ κ * t)) (by
      have hNr : (N : ℝ) = p * (2 * (2 ^ ϑ * b)) := by rw [hN]; push_cast; ring
      have e : (genRotExp N (κ : ℤ) ϑ K c : ℝ) - 2 * (2 ^ ϑ * b) * m -
          N * ((2 * (round x + 2 ^ κ * t) : ℤ) : ℝ) =
          ((genRotExp N κ ϑ K c : ℝ) - 2 * N * (2 : ℝ) ^ (κ : ℤ) * (lift (phase K c) + t)) +
            2 * N * (x - round x) := by
        simp only [x, zpow_natCast]
        push_cast
        rw [hNr]; field_simp; ring
      rw [e]
      have hN0 : (0 : ℝ) ≤ N := by positivity
      calc _ ≤ |(genRotExp N κ ϑ K c : ℝ) - 2 * N * (2 : ℝ) ^ (κ : ℤ) * (lift (phase K c) + t)| +
            |2 * N * (x - round x)| := abs_add_le _ _
        _ ≤ 2 ^ ϑ * (n + 1) / 2 + 2 * N * A := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * N)]
            exact add_le_add ht (mul_le_mul_of_nonneg_left hx (by positivity))
        _ < _ := by linarith)
  have hsign : signed (2 * (round x + 2 ^ κ * t) + m / p) (F j (m % p).toNat) =
      signed (m / p) (F j (m % p).toNat) := by
    unfold signed
    have : Even (2 * (round x + 2 ^ κ * t) + m / p) ↔ Even (m / p) := by
      rw [Int.even_add]; simp
    simp only [this]
  rwa [hsign] at key

/-- **Theorem.** [CLOT21, §3.2, Theorem 4] for `κ = −1` (worst case; our bound): if
`‖φ − m/p‖ ≤ A` and `N A + 2^ϑ (n+1)/2 < h`, there is one sign `β` (an unknown bit fixed by the
input ciphertext, not by the LUT) such that output `j < 2^ϑ` of the generalized PBS on any
redundant LUT encrypts `(−1)^β f_j(m mod p)`. -/
theorem IsSample.genPbsAt_neg_one (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) {p b ϑ : ℕ}
    (hN : N = p * (2 * (2 ^ ϑ * b)))
    {K : Fin n → ℤ} (hK : ∀ i, K i = 0 ∨ K i = 1)
    {Kbar : Fin (kbar * N) → ℤ} (hKbar : ∀ x, Kbar x = 0 ∨ Kbar x = 1)
    {BK : Fin n → TGSWSample (TN N) kbar ℓ} {ABK : ℝ}
    (hBK : ∀ i, IsTGSW (trlweKey Kbar) g (BK i) (K i : ℤ[X]) ABK)
    {c : Fin (n + 1) → Torus} {m : ℤ} {A : ℝ}
    (hc : ‖phase K c - (((m : ℝ) / p : ℝ) : Torus)‖ ≤ A)
    (hA : N * A + 2 ^ ϑ * (n + 1) / 2 < 2 ^ ϑ * b) :
    ∃ β : ℤ, ∀ (F : ℕ → ℕ → Torus) (j : Fin N), (j : ℕ) < 2 ^ ϑ →
      IsSample Kbar (TFHE.genPbsAt D (manyLUT (2 ^ ϑ * b) ϑ F) BK (-1) ϑ j c)
        (signed β (F j (m % p).toNat)) (bootstrapNoise D n ABK) := by
  obtain ⟨t, ht⟩ := genRotExp_approx N (-1) ϑ hK c
  have hp : (p : ℝ) ≠ 0 := by
    rintro h; have : p = 0 := by exact_mod_cast h
    rw [this, zero_mul] at hN; exact NeZero.ne N hN
  set x : ℝ := lift (phase K c) - m / p
  have hx : |x - round x| ≤ A := by
    rw [← norm_coe_eq]
    convert hc using 2
    simp only [x, AddCircle.coe_sub, coe_lift]
  refine ⟨round x + t + m / p, fun F j hj => ?_⟩
  refine IsSample.genPbsAt_of_near D hN F hK hKbar hBK (-1) j hj
    (m := m) (Q := round x + t) ?_
  have hNr : (N : ℝ) = p * (2 * (2 ^ ϑ * b)) := by rw [hN]; push_cast; ring
  have e : (genRotExp N (-1) ϑ K c : ℝ) - 2 * (2 ^ ϑ * b) * m - N * ((round x + t : ℤ) : ℝ) =
      ((genRotExp N (-1) ϑ K c : ℝ) - 2 * N * (2 : ℝ) ^ (-1 : ℤ) * (lift (phase K c) + t)) +
        N * (x - round x) := by
    simp only [x]
    push_cast
    rw [hNr]; field_simp; ring
  rw [e]
  calc _ ≤ |(genRotExp N (-1) ϑ K c : ℝ) - 2 * N * (2 : ℝ) ^ (-1 : ℤ) * (lift (phase K c) + t)| +
        |N * (x - round x)| := abs_add_le _ _
    _ ≤ 2 ^ ϑ * (n + 1) / 2 + N * A := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ N)]
        exact add_le_add ht (mul_le_mul_of_nonneg_left hx (by positivity))
    _ < _ := by linarith

/-- **Algorithm.** [CLOT21, Algorithm 6] `PBSmanyLUT`: one blind rotation, then
`ct_j ← SampleExtract_{j}(CT)` for `j < 2^ϑ`. -/
noncomputable def pbsManyLUT (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) (v : TN N)
    (BK : Fin n → TGSWSample (TN N) kbar ℓ) (κ : ℤ) (ϑ : ℕ) (hϑ : 2 ^ ϑ ≤ N)
    (c : Fin (n + 1) → Torus) (j : Fin (2 ^ ϑ)) : Fin (kbar * N + 1) → Torus :=
  genPbsAt D v BK κ ϑ ⟨j, lt_of_lt_of_le j.2 hϑ⟩ c

/-- **Theorem.** [CLOT21, Theorem 7] (worst case; our bound): for `κ ≥ 0`, under the hypotheses
of `IsSample.genPbsAt_of_nat`, the `j`-th output of `PBSmanyLUT` encrypts `(−1)^β f_j(m')`; the
error is that of a single bootstrapping. -/
theorem IsSample.pbsManyLUT (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) {p b ϑ : ℕ}
    (hN : N = p * (2 * (2 ^ ϑ * b))) (hϑ : 2 ^ ϑ ≤ N) (F : ℕ → ℕ → Torus)
    {K : Fin n → ℤ} (hK : ∀ i, K i = 0 ∨ K i = 1)
    {Kbar : Fin (kbar * N) → ℤ} (hKbar : ∀ x, Kbar x = 0 ∨ Kbar x = 1)
    {BK : Fin n → TGSWSample (TN N) kbar ℓ} {ABK : ℝ}
    (hBK : ∀ i, IsTGSW (trlweKey Kbar) g (BK i) (K i : ℤ[X]) ABK) (κ : ℕ)
    {c : Fin (n + 1) → Torus} {m : ℤ} {A : ℝ}
    (hc : ‖(2 ^ κ : ℕ) • phase K c - (((m : ℝ) / (2 * p) : ℝ) : Torus)‖ ≤ A)
    (hA : 2 * N * A + 2 ^ ϑ * (n + 1) / 2 < 2 ^ ϑ * b) (j : Fin (2 ^ ϑ)) :
    IsSample Kbar (TFHE.pbsManyLUT D (manyLUT (2 ^ ϑ * b) ϑ F) BK κ ϑ hϑ c j)
      (signed (m / p) (F j (m % p).toNat)) (bootstrapNoise D n ABK) :=
  IsSample.genPbsAt_of_nat D hN F hK hKbar hBK κ ⟨j, lt_of_lt_of_le j.2 hϑ⟩ j.2 hc hA

end TFHE

end FheSchemes
