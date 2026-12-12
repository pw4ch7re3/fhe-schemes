import FheSchemes.Schemes.TFHE.Bootstrapping.WoP
import FheSchemes.Schemes.TFHE.KeySwitch

/-!
# LWE multiplication by tensoring and relinearization  ([CLOT21, §3.1, Algorithm 1,
Theorem 1], with `N = 1`)

[CLOT21, §2]: "a GLWE ciphertext with `N = 1` is an LWE ciphertext"; Algorithm 1 (GLWE
multiplication, after [FV12, BGV12]) with `N = 1`, `k = n` multiplies two LWE ciphertexts
directly. On the torus (`ℤ_q ≅ q⁻¹ℤ/ℤ`, [CLOT21, Remark 1]) the products `[A₁ A₂]_Q / Δ` of
lifts become `γ â₁ â₂` with `γ = q/Δ` and centered lifts `â ∈ [−1/2, 1/2]`; no rounding is
needed on `𝕋`.

```
Algorithm 1 (N = 1):  T_i = γ a₁ᵢ a₂ᵢ,  R_{i,j} = γ (a₁ᵢ a₂ⱼ + a₁ⱼ a₂ᵢ) (j < i),
                      A'_i = γ (a₁ᵢ b₂ + b₁ a₂ᵢ),  B' = γ b₁ b₂,
                      CT = (A', B') + ∑ ⟨RLK_{i,i}, dec(T_i)⟩ + ∑_{j<i} ⟨RLK_{i,j}, dec(R_{i,j})⟩
```

The relinearization (line 12) is the key switching of the quadratic part `(−T, −R; 0)` from the
key `(s_i s_j)_{j ≤ i}` to `s` with `RLK_{i,j} = Lev(s_i s_j)`; we reuse [CGGI20, Algorithm 2]
(`keySwitch`, unsigned base-`B` digits) indexed by all pairs `(i, j)`, the pairs `j > i` carrying
`0`.

* `clift`, `tensorQuad`, `quadCt`, `linCt`, `quadKey`, `glweMult1` : the algorithm.
* `phase_linCt_add_phase_quadCt` : before relinearization the phase is exactly `γ φ̂₁ φ̂₂`.
* `IsSample.glweMult1` : [CLOT21, Theorem 1] (worst case; our bound): for a binary key, messages
  `m₁ u₁ / γ`, `m₂ u₂ / γ` (`Δ_i = u_i Δ` multiples of `Δ = q/γ`) with errors `A₁, A₂`, the
  output encrypts `m₁ m₂ u₁ u₂ / γ` with error
  `γ ((n+1)/2 (A₁ + A₂) + 3 A₁ A₂) + n² / (2 B^t) + n² t (B − 1) A_RLK`. The term
  `(n+1)/2` bounds `|φ̂|` (`‖s‖₁ + 1` over 2), the source of the `‖S‖` terms of Formula (1).
* `lweMultOfTensor` : the `LWEMult` interface of `TFHE/Bootstrapping/WoP` instantiated.
-/

namespace FheSchemes

namespace TFHE

open Gadget Torus

variable {n : ℕ}

/-- **Definition.** The centered lift `x̂ ∈ [−1/2, 1/2]` of `x ∈ 𝕋`. -/
noncomputable def clift (x : Torus) : ℝ := lift x - round (lift x)

@[simp] theorem coe_clift (x : Torus) : ((clift x : ℝ) : Torus) = x := by
  rw [clift, AddCircle.coe_sub, coe_lift, coe_intCast, sub_zero]

theorem abs_clift_le (x : Torus) : |clift x| ≤ 1 / 2 := abs_sub_round _

/-- **Definition.** The real phase `φ̂ = b̂ − ∑ K_i âᵢ` on centered lifts. -/
noncomputable def phaseR (K : Fin n → ℤ) (c : Fin (n + 1) → Torus) : ℝ :=
  clift (c (Fin.last n)) - ∑ i, (K i : ℝ) * clift (c i.castSucc)

theorem coe_phaseR (K : Fin n → ℤ) (c : Fin (n + 1) → Torus) :
    ((phaseR K c : ℝ) : Torus) = phase K c := by
  rw [phaseR, AddCircle.coe_sub, coe_clift, Torus.coe_sum, phase_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← zsmul_eq_mul, AddCircle.coe_zsmul, coe_clift]

theorem abs_phaseR_le {K : Fin n → ℤ} (hK : ∀ i, K i = 0 ∨ K i = 1) (c : Fin (n + 1) → Torus) :
    |phaseR K c| ≤ (n + 1) / 2 := by
  have h1 : |∑ i, (K i : ℝ) * clift (c i.castSucc)| ≤ n * (1 / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |(K i : ℝ) * clift (c i.castSucc)| ≤ ∑ _i : Fin n, (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun i _ => by
            rcases hK i with h | h <;> simp only [h, Int.cast_zero, Int.cast_one, zero_mul,
              one_mul, abs_zero]
            · norm_num
            · exact abs_clift_le _
      _ = n * (1 / 2) := by simp
  have h2 := abs_clift_le (c (Fin.last n))
  have := abs_sub (clift (c (Fin.last n))) (∑ i, (K i : ℝ) * clift (c i.castSucc))
  rw [phaseR]; linarith

/-- **Definition.** The quadratic coefficient at the pair `(i, j)`: `T_i` on the diagonal,
`R_{i,j}` for `j < i`, `0` for `j > i` ([CLOT21, Algorithm 1 lines 2–7]). -/
noncomputable def tensorQuadR (γ : ℕ) (c₁ c₂ : Fin (n + 1) → Torus) (i j : Fin n) : ℝ :=
  if i = j then γ * (clift (c₁ i.castSucc) * clift (c₂ i.castSucc))
  else if j < i then γ * (clift (c₁ i.castSucc) * clift (c₂ j.castSucc) +
    clift (c₁ j.castSucc) * clift (c₂ i.castSucc))
  else 0

/-- **Definition.** The quadratic part as an LWE ciphertext `(−T, −R; 0)` under the key
`(s_i s_j)_{(i,j)}`, pairs indexed by `finProdFinEquiv`. -/
noncomputable def quadCt (γ : ℕ) (c₁ c₂ : Fin (n + 1) → Torus) : Fin (n * n + 1) → Torus :=
  Fin.snoc (fun x => -((tensorQuadR γ c₁ c₂ (finProdFinEquiv.symm x).1
    (finProdFinEquiv.symm x).2 : ℝ) : Torus)) 0

/-- **Definition.** The key `(s_i s_j)_{(i,j)}` of the quadratic part. -/
def quadKey (K : Fin n → ℤ) (x : Fin (n * n)) : ℤ :=
  K (finProdFinEquiv.symm x).1 * K (finProdFinEquiv.symm x).2

theorem quadKey_binary {K : Fin n → ℤ} (hK : ∀ i, K i = 0 ∨ K i = 1) (x : Fin (n * n)) :
    quadKey K x = 0 ∨ quadKey K x = 1 := by
  unfold quadKey
  rcases hK (finProdFinEquiv.symm x).1 with h | h <;> rcases hK (finProdFinEquiv.symm x).2 with
    h' | h' <;> rw [h, h'] <;> norm_num

/-- **Definition.** The linear part `(A', B')` ([CLOT21, Algorithm 1 lines 8–11]). -/
noncomputable def linCt (γ : ℕ) (c₁ c₂ : Fin (n + 1) → Torus) : Fin (n + 1) → Torus :=
  Fin.snoc (fun i => ((γ * (clift (c₁ i.castSucc) * clift (c₂ (Fin.last n)) +
      clift (c₁ (Fin.last n)) * clift (c₂ i.castSucc)) : ℝ) : Torus))
    ((γ * (clift (c₁ (Fin.last n)) * clift (c₂ (Fin.last n))) : ℝ) : Torus)

/-- **Algorithm.** [CLOT21, Algorithm 1] with `N = 1`: tensor product, then relinearization by
key switching the quadratic part with `RLK (i,j) l = Lev(s_i s_j)`. -/
noncomputable def glweMult1 (γ B t : ℕ) (RLK : Fin (n * n) → Fin t → Fin (n + 1) → Torus)
    (c₁ c₂ : Fin (n + 1) → Torus) : Fin (n + 1) → Torus :=
  linCt γ c₁ c₂ + TFHE.keySwitch B t RLK (quadCt γ c₁ c₂)

/-- **Theorem.** Merging the symmetric terms: `∑_{i,j} [T or R or 0] = ∑_{i,j} f i j`. -/
theorem sum_sym (f : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, (if i = j then f i i else if j < i then f i j + f j i else 0) =
      ∑ i, ∑ j, f i j := by
  have hsplit : ∀ i j, (if i = j then f i i else if j < i then f i j + f j i else 0) =
      ((if i = j then f i j else 0) + (if j < i then f i j else 0)) +
        (if j < i then f j i else 0) := by
    intro i j
    by_cases h : i = j
    · subst h; simp
    · by_cases h' : j < i <;> simp [h, h']
  have hswap : ∑ i, ∑ j, (if j < i then f j i else 0) = ∑ i, ∑ j, (if i < j then f i j else 0) :=
    Finset.sum_comm
  simp only [hsplit, Finset.sum_add_distrib]
  rw [hswap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, not_lt.2 h.le]
  · subst h; simp
  · simp [h, h.ne', not_lt.2 h.le]

/-- **Theorem.** Before relinearization the (two-key) phase is exactly `γ φ̂₁ φ̂₂`. -/
theorem phase_linCt_add_phase_quadCt (γ : ℕ) (K : Fin n → ℤ) (c₁ c₂ : Fin (n + 1) → Torus) :
    phase K (linCt γ c₁ c₂) + phase (quadKey K) (quadCt γ c₁ c₂) =
      (((γ : ℝ) * phaseR K c₁ * phaseR K c₂ : ℝ) : Torus) := by
  set a : Fin n → ℝ := fun i => clift (c₁ i.castSucc)
  set a' : Fin n → ℝ := fun i => clift (c₂ i.castSucc)
  set b := clift (c₁ (Fin.last n))
  set b' := clift (c₂ (Fin.last n))
  -- the quadratic part
  have hq : phase (quadKey K) (quadCt γ c₁ c₂) =
      (((γ : ℝ) * ∑ i, ∑ j, (K i : ℝ) * K j * (a i * a' j) : ℝ) : Torus) := by
    rw [phase_apply]
    simp only [quadCt, Fin.snoc_last, Fin.snoc_castSucc, smul_neg, Finset.sum_neg_distrib,
      zero_sub, neg_neg]
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun p : Fin n × Fin n => quadKey K (finProdFinEquiv p) •
        ((tensorQuadR γ c₁ c₂ p.1 p.2 : ℝ) : Torus))
      (fun x => by simp only [Equiv.apply_symm_apply]),
      Fintype.sum_prod_type]
    simp only [quadKey, Equiv.symm_apply_apply]
    have : ∀ i j, (K i * K j) • ((tensorQuadR γ c₁ c₂ i j : ℝ) : Torus) =
        (((K i : ℝ) * K j * tensorQuadR γ c₁ c₂ i j : ℝ) : Torus) := fun i j => by
      rw [← AddCircle.coe_zsmul, zsmul_eq_mul]; push_cast; ring_nf
    simp only [this, ← Torus.coe_sum]
    congr 1
    have hpt : ∀ i j, (K i : ℝ) * K j * tensorQuadR γ c₁ c₂ i j =
        if i = j then (γ : ℝ) * ((K i : ℝ) * K i * (a i * a' i)) else if j < i then
          (γ : ℝ) * ((K i : ℝ) * K j * (a i * a' j)) + (γ : ℝ) * ((K j : ℝ) * K i * (a j * a' i))
        else 0 := fun i j => by
      unfold tensorQuadR
      by_cases h : i = j
      · subst h; simp [a, a']; ring
      · by_cases h' : j < i
        · simp [h, h', a, a']; ring
        · simp [h, h']
    simp only [hpt]
    rw [sum_sym (fun i j => (γ : ℝ) * ((K i : ℝ) * K j * (a i * a' j))), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have hl : phase K (linCt γ c₁ c₂) =
      (((γ : ℝ) * (b * b') - ∑ i, (K i : ℝ) * ((γ : ℝ) * (a i * b' + b * a' i)) : ℝ) : Torus) := by
    rw [phase_apply]
    simp only [linCt, Fin.snoc_last, Fin.snoc_castSucc]
    rw [AddCircle.coe_sub, Torus.coe_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← zsmul_eq_mul, AddCircle.coe_zsmul]
  rw [hq, hl, ← AddCircle.coe_add]
  congr 1
  simp only [phaseR]
  change (γ : ℝ) * (b * b') - ∑ i, (K i : ℝ) * ((γ : ℝ) * (a i * b' + b * a' i)) +
      (γ : ℝ) * ∑ i, ∑ j, (K i : ℝ) * K j * (a i * a' j) =
    (γ : ℝ) * (b - ∑ i, (K i : ℝ) * a i) * (b' - ∑ i, (K i : ℝ) * a' i)
  have e1 : ∑ i, (K i : ℝ) * ((γ : ℝ) * (a i * b' + b * a' i)) =
      (γ : ℝ) * ((∑ i, (K i : ℝ) * a i) * b' + b * ∑ i, (K i : ℝ) * a' i) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, ∑ j, (K i : ℝ) * K j * (a i * a' j) =
      (∑ i, (K i : ℝ) * a i) * ∑ i, (K i : ℝ) * a' i := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2]; ring

/-- **Theorem.** [CLOT21, Theorem 1] with `N = 1` (worst case; our bound). -/
theorem IsSample.glweMult1 {γ : ℕ} (hγ : 0 < γ) (B : ℕ) (hB : 0 < B) (t : ℕ)
    {K : Fin n → ℤ} (hK : ∀ i, K i = 0 ∨ K i = 1)
    {RLK : Fin (n * n) → Fin t → Fin (n + 1) → Torus} {ARLK : ℝ}
    (hRLK : ∀ x l, IsSample K (RLK x l) (quadKey K x • gadgetVal B l) ARLK)
    {c₁ c₂ : Fin (n + 1) → Torus} {m₁ m₂ u₁ u₂ : ℤ} {A₁ A₂ : ℝ}
    (h₁ : IsSample K c₁ ((((m₁ * u₁ : ℤ) : ℝ) / γ : ℝ) : Torus) A₁)
    (h₂ : IsSample K c₂ ((((m₂ * u₂ : ℤ) : ℝ) / γ : ℝ) : Torus) A₂) :
    IsSample K (TFHE.glweMult1 γ B t RLK c₁ c₂)
      ((((m₁ * m₂ * (u₁ * u₂) : ℤ) : ℝ) / γ : ℝ) : Torus)
      (γ * ((n + 1) / 2 * (A₁ + A₂) + 3 * (A₁ * A₂)) +
        (n * n : ℕ) * (1 / (2 * (B : ℝ) ^ t)) + (n * n : ℕ) * t * ((B : ℝ) - 1) * ARLK) := by
  have hγ' : (0 : ℝ) < γ := by exact_mod_cast hγ
  -- real errors
  set μ₁ : ℝ := ((m₁ * u₁ : ℤ) : ℝ) / γ
  set μ₂ : ℝ := ((m₂ * u₂ : ℤ) : ℝ) / γ
  set x₁ := phaseR K c₁ - μ₁
  set x₂ := phaseR K c₂ - μ₂
  have he₁ : |x₁ - round x₁| ≤ A₁ := by
    rw [← norm_coe_eq]
    have h := h₁; unfold IsSample at h
    convert h using 2
    simp only [x₁, AddCircle.coe_sub, coe_phaseR]
  have he₂ : |x₂ - round x₂| ≤ A₂ := by
    rw [← norm_coe_eq]
    have h := h₂; unfold IsSample at h
    convert h using 2
    simp only [x₂, AddCircle.coe_sub, coe_phaseR]
  set e₁ := x₁ - round x₁
  set e₂ := x₂ - round x₂
  have hA₁ : 0 ≤ A₁ := (abs_nonneg _).trans he₁
  have hA₂ : 0 ≤ A₂ := (abs_nonneg _).trans he₂
  have hP₁ := abs_phaseR_le hK c₁
  have hP₂ := abs_phaseR_le hK c₂
  -- before relinearization
  have hq0 : IsSample (quadKey K) (quadCt γ c₁ c₂) (phase (quadKey K) (quadCt γ c₁ c₂)) 0 := by
    simp [IsSample]
  have hks := IsSample.keySwitch B hB t (quadKey_binary hK) hRLK hq0
  have hlin : IsSample K (linCt γ c₁ c₂) (phase K (linCt γ c₁ c₂)) 0 := by simp [IsSample]
  have hsum := hlin.add hks
  rw [phase_linCt_add_phase_quadCt, zero_add, zero_add] at hsum
  -- the tensor error
  have hmain : ‖((((γ : ℝ) * phaseR K c₁ * phaseR K c₂ : ℝ)) : Torus) -
      ((((m₁ * m₂ * (u₁ * u₂) : ℤ) : ℝ) / γ : ℝ) : Torus)‖ ≤
      γ * ((n + 1) / 2 * (A₁ + A₂) + 3 * (A₁ * A₂)) := by
    rw [← AddCircle.coe_sub, norm_coe_eq]
    set I : ℤ := m₁ * u₁ * round x₂ + round x₁ * (m₂ * u₂) + γ * round x₁ * round x₂
    have hφ₁ : phaseR K c₁ = μ₁ + round x₁ + e₁ := by simp only [e₁, x₁]; ring
    have hφ₂ : phaseR K c₂ = μ₂ + round x₂ + e₂ := by simp only [e₂, x₂]; ring
    have hdecomp : (γ : ℝ) * phaseR K c₁ * phaseR K c₂ - ((m₁ * m₂ * (u₁ * u₂) : ℤ) : ℝ) / γ =
        I + γ * ((phaseR K c₁ - e₁) * e₂ + e₁ * (phaseR K c₂ - e₂) + e₁ * e₂) := by
      have : (phaseR K c₁ - e₁) = μ₁ + round x₁ := by rw [hφ₁]; ring
      have : (phaseR K c₂ - e₂) = μ₂ + round x₂ := by rw [hφ₂]; ring
      rw [hφ₁, hφ₂]
      simp only [I, μ₁, μ₂]
      push_cast
      field_simp
      ring
    refine (round_le _ I).trans ?_
    rw [hdecomp, add_sub_cancel_left, abs_mul, abs_of_pos hγ']
    refine mul_le_mul_of_nonneg_left ?_ hγ'.le
    have b₁ : |phaseR K c₁ - e₁| ≤ (n + 1) / 2 + A₁ := (abs_sub _ _).trans (add_le_add hP₁ he₁)
    have b₂ : |phaseR K c₂ - e₂| ≤ (n + 1) / 2 + A₂ := (abs_sub _ _).trans (add_le_add hP₂ he₂)
    have t₁ : |(phaseR K c₁ - e₁) * e₂| ≤ ((n + 1) / 2 + A₁) * A₂ := by
      rw [abs_mul]; exact mul_le_mul b₁ he₂ (abs_nonneg _) (by positivity)
    have t₂ : |e₁ * (phaseR K c₂ - e₂)| ≤ A₁ * ((n + 1) / 2 + A₂) := by
      rw [abs_mul]; exact mul_le_mul he₁ b₂ (abs_nonneg _) hA₁
    have t₃ : |e₁ * e₂| ≤ A₁ * A₂ := by
      rw [abs_mul]; exact mul_le_mul he₁ he₂ (abs_nonneg _) hA₁
    calc |(phaseR K c₁ - e₁) * e₂ + e₁ * (phaseR K c₂ - e₂) + e₁ * e₂|
        ≤ |(phaseR K c₁ - e₁) * e₂ + e₁ * (phaseR K c₂ - e₂)| + |e₁ * e₂| := abs_add_le _ _
      _ ≤ |(phaseR K c₁ - e₁) * e₂| + |e₁ * (phaseR K c₂ - e₂)| + |e₁ * e₂| := by
          gcongr; exact abs_add_le _ _
      _ ≤ ((n + 1) / 2 + A₁) * A₂ + A₁ * ((n + 1) / 2 + A₂) + A₁ * A₂ := by linarith
      _ = (n + 1) / 2 * (A₁ + A₂) + 3 * (A₁ * A₂) := by ring
  unfold IsSample at hsum ⊢
  unfold TFHE.glweMult1
  calc ‖phase K (linCt γ c₁ c₂ + TFHE.keySwitch B t RLK (quadCt γ c₁ c₂)) -
        ((((m₁ * m₂ * (u₁ * u₂) : ℤ) : ℝ) / γ : ℝ) : Torus)‖
      ≤ ‖phase K (linCt γ c₁ c₂ + TFHE.keySwitch B t RLK (quadCt γ c₁ c₂)) -
          ((((γ : ℝ) * phaseR K c₁ * phaseR K c₂ : ℝ)) : Torus)‖ +
        ‖((((γ : ℝ) * phaseR K c₁ * phaseR K c₂ : ℝ)) : Torus) -
          ((((m₁ * m₂ * (u₁ * u₂) : ℤ) : ℝ) / γ : ℝ) : Torus)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith

theorem zsmul_zsmul_inv (γ : ℕ) (m u : ℤ) :
    m • u • ((((1 : ℝ) / γ : ℝ)) : Torus) = ((((m * u : ℤ) : ℝ) / γ : ℝ) : Torus) := by
  rw [smul_smul, ← AddCircle.coe_zsmul, zsmul_eq_mul]; push_cast; ring_nf

/-- **Definition.** The `LWEMult` interface of `TFHE/Bootstrapping/WoP` realized by
[CLOT21, Algorithm 1] with `N = 1`: scales `Δ₁ = u₁/γ`, `Δ₂ = u₂/γ`, `Δ = u₁ u₂ / γ` (any
message bounds). -/
noncomputable def lweMultOfTensor {γ : ℕ} (hγ : 0 < γ) (B : ℕ) (hB : 0 < B) (t : ℕ)
    {K : Fin n → ℤ} (hK : ∀ i, K i = 0 ∨ K i = 1)
    (RLK : Fin (n * n) → Fin t → Fin (n + 1) → Torus) {ARLK : ℝ}
    (hRLK : ∀ x l, IsSample K (RLK x l) (quadKey K x • gadgetVal B l) ARLK)
    (u₁ u₂ : ℤ) (M₁ M₂ : ℕ) : LWEMult K where
  mult := glweMult1 γ B t RLK
  Δ₁ := u₁ • ((((1 : ℝ) / γ : ℝ)) : Torus)
  Δ₂ := u₂ • ((((1 : ℝ) / γ : ℝ)) : Torus)
  Δ := (u₁ * u₂) • ((((1 : ℝ) / γ : ℝ)) : Torus)
  M₁ := M₁
  M₂ := M₂
  E A₁ A₂ := γ * ((n + 1) / 2 * (A₁ + A₂) + 3 * (A₁ * A₂)) +
    (n * n : ℕ) * (1 / (2 * (B : ℝ) ^ t)) + (n * n : ℕ) * t * ((B : ℝ) - 1) * ARLK
  isSample := fun {c₁ c₂ m₁ m₂ A₁ A₂} _ _ h₁ h₂ => by
    rw [zsmul_zsmul_inv] at h₁ h₂
    rw [zsmul_zsmul_inv]
    exact IsSample.glweMult1 hγ B hB t hK hRLK h₁ h₂

end TFHE

end FheSchemes
