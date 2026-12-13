/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CKKS.RNS.LinearTransform
import FheSchemes.Schemes.CKKS.Bootstrapping.CoeffToSlot

/-!
# Homomorphic CoeffToSlot and SlotToCoeff ([CHKKS18, §4.3, §5.1])

[CHKKS18, §4.3]: a linear map `z ↦ A·z + B·z̄` on the slots is evaluated as
`MatMult(ct, A) + MatMult(Conj(ct), B)` (Algorithm 1 with the diagonals `u_j` of `A` and `B`).
[CHKKS18, §5.1] CoeffToSlot is such a map: block `k` is `z ↦ (1/N)(Ū_k^T z + U_k^T z̄)`
(`Bootstrapping.coeffToSlot`).

With the slot set `⟨5⟩` (`fiveTransversal n`, `N = 2^{n+1}`, `2^n` slots) we take the
diagonal polynomials `δ^A_v = σ⁻¹(u^A_v)`, `δ^B_v = σ⁻¹(u^B_v)` (real polynomials, `σ⁻¹` from
`Common.CanonicalEmbeddingInverse`) and prove (`embedR_c2sMsg`) that the message
`Σ_v δ^A_v·κ_{5^v}(m) + Σ_v δ^B_v·κ_{5^v}(κ_{−1}(m))` computed homomorphically has exactly the
slots `CoeffToSlot_k(z)`, `z` the slots of `m`. The homomorphic evaluation with integer
plaintexts `δ̃_v` (`homC2S`, `homC2S_valid`) encrypts the same message with `δ̃_v` in place of
`δ_v`; `norm_embedR_c2sMsg_sub_le` bounds the slot error caused by `δ̃_v ≠ Δ·δ_v`.

Homomorphic SlotToCoeff (`z = U₀ z₀ + U₁ z₁`, [CHKKS18, §5.1]) is the same construction on
two input ciphertexts without the conjugation term: `s2cMsg`, `embedR_s2cMsg`,
`norm_embedR_s2cMsg_sub_le`, `homS2C`, `homS2C_valid`.

With the diagonals encoded as `⌊Δ·σ⁻¹(u_v)⌉` (`diagRound`), the slots are `Δ·CoeffToSlot_k(z)`
up to `N·(N/2)·‖m‖^can_∞` (`norm_embedR_c2sMsg_round_sub_le`) and `Δ·SlotToCoeff(z₀, z₁)` up to
`(N/2)·(N/2)·(‖m₀‖ + ‖m₁‖)` (`norm_embedR_s2cMsg_round_sub_le`).
-/

namespace FheSchemes.CKKS.Bootstrapping

open NegacyclicRing Canonical Complex Finset

variable (n : ℕ)

instance instNeZeroTwoPow : NeZero (2 ^ n) := ⟨by positivity⟩

/-- The slots `z_b = m(ζ^{5^b})` of `m` for the slot set `⟨5⟩`. -/
noncomputable def sl (m : NegacyclicRing ℝ (2 ^ (n + 1))) (b : Fin (2 ^ n)) : ℂ :=
  embedR ((fiveTransversal n).e (Sum.inl b)) m

/-- Entry `(a, b)` of the matrix `A_k = (1/N)·Ū_k^T` of CoeffToSlot block `k`. -/
noncomputable def c2sA (k : Fin 2) (a b : Fin (2 ^ n)) : ℂ :=
  ((2 ^ (n + 1) : ℕ) : ℂ)⁻¹ * (starRingEnd ℂ) (sroot (fiveTransversal n) b) ^ ((k : ℕ) * 2 ^ n + a)

/-- Entry `(a, b)` of the matrix `B_k = (1/N)·U_k^T` of CoeffToSlot block `k`. -/
noncomputable def c2sB (k : Fin 2) (a b : Fin (2 ^ n)) : ℂ :=
  ((2 ^ (n + 1) : ℕ) : ℂ)⁻¹ * sroot (fiveTransversal n) b ^ ((k : ℕ) * 2 ^ n + a)

/-- **Definition** (the real polynomial `σ⁻¹(u)` with slots `u`). -/
noncomputable def slotPoly (u : Fin (2 ^ n) → ℂ) : NegacyclicRing ℝ (2 ^ (n + 1)) :=
  invEmbedR ((fiveTransversal n).expand u)

lemma embedR_slotPoly (u : Fin (2 ^ n) → ℂ) (a : Fin (2 ^ n)) :
    embedR ((fiveTransversal n).e (Sum.inl a)) (slotPoly n u) = u a := by
  rw [slotPoly, embedR_invEmbedR (Transversal.expand_rev _ _), Transversal.expand_inl]

/-- **Definition** (the `v`-th shifted diagonal `u_v = (M_{a, a+v})_a`, [CHKKS18, §4.3]). -/
def shiftedDiag (M : Fin (2 ^ n) → Fin (2 ^ n) → ℂ) (v : ℕ) (a : Fin (2 ^ n)) : ℂ :=
  M a (a + ⟨v % 2 ^ n, Nat.mod_lt _ (by positivity)⟩)

/-- The message computed by homomorphic CoeffToSlot with diagonal polynomials `δA`, `δB`. -/
noncomputable def c2sMsg (δA δB : ℕ → NegacyclicRing ℝ (2 ^ (n + 1)))
    (m : NegacyclicRing ℝ (2 ^ (n + 1))) : NegacyclicRing ℝ (2 ^ (n + 1)) :=
  ∑ v ∈ range (2 ^ n), δA v * autR (5 ^ v) (odd_five_pow v) m
    + ∑ v ∈ range (2 ^ n), δB v * autR (5 ^ v) (odd_five_pow v)
        (autR (2 * 2 ^ (n + 1) - 1) odd_two_mul_sub_one m)

lemma fin_add_mk (a : Fin (2 ^ n)) (v : ℕ) (hv : v < 2 ^ n) :
    (⟨((a : ℕ) + v) % 2 ^ n, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ n))
      = a + ⟨v % 2 ^ n, Nat.mod_lt _ (by positivity)⟩ := by
  ext; simp only [Fin.val_add, Nat.mod_eq_of_lt hv]

/-- **Theorem** (homomorphic CoeffToSlot is exact on the slots, [CHKKS18, §4.3, §5.1]).
With `δA_v = σ⁻¹(u^{A_k}_v)` and `δB_v = σ⁻¹(u^{B_k}_v)`, slot `a` of `c2sMsg` is
`CoeffToSlot_k(z)_a`. -/
theorem embedR_c2sMsg (k : Fin 2) (m : NegacyclicRing ℝ (2 ^ (n + 1))) (a : Fin (2 ^ n)) :
    embedR ((fiveTransversal n).e (Sum.inl a))
        (c2sMsg n (fun v => slotPoly n (shiftedDiag n (c2sA n k) v))
          (fun v => slotPoly n (shiftedDiag n (c2sB n k) v)) m)
      = coeffToSlot (fiveTransversal n) k (sl n m) a := by
  rw [c2sMsg, map_add, embedR_linTrans, embedR_linTrans]
  simp only [embedR_slotPoly, embedR_autR_conj]
  rw [← sum_add_distrib, Finset.sum_range]
  simp only [fun (v : Fin (2 ^ n)) => fin_add_mk n a v v.isLt, shiftedDiag]
  have hre : ∀ v : Fin (2 ^ n), (⟨(v : ℕ) % 2 ^ n, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ n))
      = v := fun v => Fin.ext (Nat.mod_eq_of_lt v.isLt)
  simp only [hre]
  rw [Fintype.sum_equiv (Equiv.addLeft a) _
    (fun b => c2sA n k a b * sl n m b + c2sB n k a b * (starRingEnd ℂ) (sl n m b))
    (fun v => by simp [sl])]
  rw [coeffToSlot, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [c2sA, c2sB, sroot]
  ring

/-- `c2sMsg` is linear in the diagonal polynomials: scaling them by `Δ` scales the message. -/
lemma c2sMsg_smul (Δ : ℝ) (δA δB : ℕ → NegacyclicRing ℝ (2 ^ (n + 1)))
    (m : NegacyclicRing ℝ (2 ^ (n + 1))) :
    c2sMsg n (fun v => algebraMap ℝ _ Δ * δA v) (fun v => algebraMap ℝ _ Δ * δB v) m
      = algebraMap ℝ _ Δ * c2sMsg n δA δB m := by
  simp only [c2sMsg, mul_add, mul_sum, mul_assoc]

lemma canNormR_sum_le {κ : Type*} (s : Finset κ) (f : κ → NegacyclicRing ℝ (2 ^ (n + 1))) :
    canNormR (∑ v ∈ s, f v) ≤ ∑ v ∈ s, canNormR (f v) :=
  Finset.le_sum_of_subadditive _ canNormR_zero.le canNormR_add_le s f

/-- **Theorem** (slot error from the plaintext diagonals). Replacing `δ` by `δ'` changes each
slot of the CoeffToSlot message by at most `(Σ_v ‖δ'^A_v − δ^A_v‖ + Σ_v ‖δ'^B_v − δ^B_v‖)·‖m‖`
(all norms `‖·‖^can_∞`). With `δ = Δ·σ⁻¹(u_v)` and `δ' = ⌊Δ·σ⁻¹(u_v)⌉` ([CHKKS18, §4.3,
Algorithm 1]) each difference is at most `N/2` (`IntLift.map_roundScale`). -/
theorem norm_embedR_c2sMsg_sub_le (δA δB δA' δB' : ℕ → NegacyclicRing ℝ (2 ^ (n + 1)))
    (m : NegacyclicRing ℝ (2 ^ (n + 1))) (j : Fin (2 ^ (n + 1))) :
    ‖embedR j (c2sMsg n δA' δB' m) - embedR j (c2sMsg n δA δB m)‖
      ≤ (∑ v ∈ range (2 ^ n), canNormR (δA' v - δA v)
          + ∑ v ∈ range (2 ^ n), canNormR (δB' v - δB v)) * canNormR m := by
  rw [← map_sub]
  have hd : c2sMsg n δA' δB' m - c2sMsg n δA δB m = c2sMsg n (fun v => δA' v - δA v)
      (fun v => δB' v - δB v) m := by
    simp only [c2sMsg, sub_mul, sum_sub_distrib]; ring
  rw [hd]
  refine (norm_embedR_le _ _).trans ?_
  have term : ∀ (d : NegacyclicRing ℝ (2 ^ (n + 1))) (x : NegacyclicRing ℝ (2 ^ (n + 1))),
      canNormR x ≤ canNormR m → canNormR (d * x) ≤ canNormR d * canNormR m := fun d x hx =>
    (canNormR_mul_le _ _).trans (mul_le_mul_of_nonneg_left hx (canNormR_nonneg _))
  refine (canNormR_add_le _ _).trans ?_
  rw [add_mul, sum_mul, sum_mul]
  refine add_le_add ((canNormR_sum_le n _ _).trans (sum_le_sum fun v _ =>
    term _ _ (canNormR_autR_le _ _))) ((canNormR_sum_le n _ _).trans (sum_le_sum fun v _ =>
    term _ _ ((canNormR_autR_le _ _).trans (canNormR_autR_le _ _))))

/-- Entry `(b, a)` of the matrix `U_k` of SlotToCoeff, `(U_k)_{b,a} = ζ_b^{k·N/2 + a}`
([CHKKS18, §5.1]). -/
noncomputable def s2cU (k : Fin 2) (b a : Fin (2 ^ n)) : ℂ :=
  sroot (fiveTransversal n) b ^ ((k : ℕ) * 2 ^ n + a)

/-- The message computed by homomorphic SlotToCoeff with diagonal polynomials `δ₀`, `δ₁` on
the two inputs `m₀`, `m₁`. -/
noncomputable def s2cMsg (δ₀ δ₁ : ℕ → NegacyclicRing ℝ (2 ^ (n + 1)))
    (m₀ m₁ : NegacyclicRing ℝ (2 ^ (n + 1))) : NegacyclicRing ℝ (2 ^ (n + 1)) :=
  ∑ v ∈ range (2 ^ n), δ₀ v * autR (5 ^ v) (odd_five_pow v) m₀
    + ∑ v ∈ range (2 ^ n), δ₁ v * autR (5 ^ v) (odd_five_pow v) m₁

/-- **Theorem** (homomorphic SlotToCoeff is exact on the slots, [CHKKS18, §4.3, §5.1]).
With `δ_k,v = σ⁻¹(u^{U_k}_v)`, slot `b` of `s2cMsg` is `SlotToCoeff(z₀, z₁)_b`, `z_k` the slots
of `m_k`. -/
theorem embedR_s2cMsg (m₀ m₁ : NegacyclicRing ℝ (2 ^ (n + 1))) (b : Fin (2 ^ n)) :
    embedR ((fiveTransversal n).e (Sum.inl b))
        (s2cMsg n (fun v => slotPoly n (shiftedDiag n (s2cU n 0) v))
          (fun v => slotPoly n (shiftedDiag n (s2cU n 1) v)) m₀ m₁)
      = slotToCoeff (fiveTransversal n) (sl n m₀) (sl n m₁) b := by
  rw [s2cMsg, map_add, embedR_linTrans, embedR_linTrans]
  simp only [embedR_slotPoly]
  rw [← sum_add_distrib, Finset.sum_range]
  simp only [fun (v : Fin (2 ^ n)) => fin_add_mk n b v v.isLt, shiftedDiag]
  have hre : ∀ v : Fin (2 ^ n), (⟨(v : ℕ) % 2 ^ n, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ n))
      = v := fun v => Fin.ext (Nat.mod_eq_of_lt v.isLt)
  simp only [hre]
  rw [Fintype.sum_equiv (Equiv.addLeft b) _
    (fun a => s2cU n 0 b a * sl n m₀ a + s2cU n 1 b a * sl n m₁ a)
    (fun v => by simp [sl])]
  rw [slotToCoeff]
  refine sum_congr rfl fun a _ => ?_
  simp [s2cU]

/-- **Theorem** (slot error of SlotToCoeff from the plaintext diagonals), as
`norm_embedR_c2sMsg_sub_le`: the bound is `Σ_v ‖δ'₀_v − δ₀_v‖·‖m₀‖ + Σ_v ‖δ'₁_v − δ₁_v‖·‖m₁‖`. -/
theorem norm_embedR_s2cMsg_sub_le (δ₀ δ₁ δ₀' δ₁' : ℕ → NegacyclicRing ℝ (2 ^ (n + 1)))
    (m₀ m₁ : NegacyclicRing ℝ (2 ^ (n + 1))) (j : Fin (2 ^ (n + 1))) :
    ‖embedR j (s2cMsg n δ₀' δ₁' m₀ m₁) - embedR j (s2cMsg n δ₀ δ₁ m₀ m₁)‖
      ≤ (∑ v ∈ range (2 ^ n), canNormR (δ₀' v - δ₀ v)) * canNormR m₀
          + (∑ v ∈ range (2 ^ n), canNormR (δ₁' v - δ₁ v)) * canNormR m₁ := by
  rw [← map_sub]
  have hd : s2cMsg n δ₀' δ₁' m₀ m₁ - s2cMsg n δ₀ δ₁ m₀ m₁ = s2cMsg n (fun v => δ₀' v - δ₀ v)
      (fun v => δ₁' v - δ₁ v) m₀ m₁ := by
    simp only [s2cMsg, sub_mul, sum_sub_distrib]; ring
  rw [hd]
  refine (norm_embedR_le _ _).trans ?_
  have term : ∀ (d m x : NegacyclicRing ℝ (2 ^ (n + 1))),
      canNormR x ≤ canNormR m → canNormR (d * x) ≤ canNormR d * canNormR m := fun d m x hx =>
    (canNormR_mul_le _ _).trans (mul_le_mul_of_nonneg_left hx (canNormR_nonneg _))
  refine (canNormR_add_le _ _).trans ?_
  rw [sum_mul, sum_mul]
  exact add_le_add ((canNormR_sum_le n _ _).trans (sum_le_sum fun v _ =>
    term _ _ _ (canNormR_autR_le _ _))) ((canNormR_sum_le n _ _).trans (sum_le_sum fun v _ =>
    term _ _ _ (canNormR_autR_le _ _)))

/-- **Algorithm** (integer diagonal plaintext `⌊Δ·σ⁻¹(u)⌉`, [CHKKS18, §4.3, Algorithm 1]:
the diagonals are encoded with `Ecd(u; Δ)`, i.e. `σ⁻¹` followed by coefficientwise rounding). -/
noncomputable def diagRound (Δ : ℝ) (u : Fin (2 ^ n) → ℂ) : NegacyclicRing ℤ (2 ^ (n + 1)) :=
  ofCoeffs fun i => round (Δ * coeff (slotPoly n u) i)

/-- **Lemma** (encoding error of a diagonal). `‖⌊Δ·σ⁻¹(u)⌉ − Δ·σ⁻¹(u)‖^can_∞ ≤ N/2`. -/
lemma canNormR_diagRound_sub_le (Δ : ℝ) (u : Fin (2 ^ n) → ℂ) :
    canNormR (NegacyclicRing.map (Int.castRingHom ℝ) (diagRound n Δ u)
      - algebraMap ℝ _ Δ * slotPoly n u) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) * (1 / 2) := by
  refine canNormR_le_of_coeff fun i => ?_
  rw [map_sub, Pi.sub_apply, coeff_algebraMap_mul, coeff_map, diagRound, coeff_ofCoeffs,
    eq_intCast]
  generalize Δ * coeff (slotPoly n u) i = r
  rw [abs_sub_comm]; exact abs_sub_round r

/-- **Theorem** (homomorphic CoeffToSlot with rounded diagonals, [CHKKS18, §4.3, §5.1]). With the
integer diagonals `⌊Δ·σ⁻¹(u_v)⌉` the computed message has slots `Δ·CoeffToSlot_k(z)` up to an
error `N·N/2·‖m‖^can_∞` (`N/2` slots, two matrices, each rounding error `≤ N/2`). -/
theorem norm_embedR_c2sMsg_round_sub_le (Δ : ℝ) (k : Fin 2) (m : NegacyclicRing ℝ (2 ^ (n + 1)))
    (a : Fin (2 ^ n)) :
    ‖embedR ((fiveTransversal n).e (Sum.inl a))
        (c2sMsg n (fun v => NegacyclicRing.map (Int.castRingHom ℝ)
            (diagRound n Δ (shiftedDiag n (c2sA n k) v)))
          (fun v => NegacyclicRing.map (Int.castRingHom ℝ)
            (diagRound n Δ (shiftedDiag n (c2sB n k) v))) m)
        - Δ * coeffToSlot (fiveTransversal n) k (sl n m) a‖
      ≤ ((2 ^ (n + 1) : ℕ) : ℝ) * (((2 ^ (n + 1) : ℕ) : ℝ) * (1 / 2)) * canNormR m := by
  have h := norm_embedR_c2sMsg_sub_le n
    (fun v => algebraMap ℝ _ Δ * slotPoly n (shiftedDiag n (c2sA n k) v))
    (fun v => algebraMap ℝ _ Δ * slotPoly n (shiftedDiag n (c2sB n k) v))
    (fun v => NegacyclicRing.map (Int.castRingHom ℝ) (diagRound n Δ (shiftedDiag n (c2sA n k) v)))
    (fun v => NegacyclicRing.map (Int.castRingHom ℝ) (diagRound n Δ (shiftedDiag n (c2sB n k) v)))
    m ((fiveTransversal n).e (Sum.inl a))
  rw [c2sMsg_smul, map_mul, embedR_algebraMap, embedR_c2sMsg] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (canNormR_nonneg _))
  have hs : ∀ u : ℕ → Fin (2 ^ n) → ℂ, ∑ v ∈ range (2 ^ n), canNormR
      (NegacyclicRing.map (Int.castRingHom ℝ) (diagRound n Δ (u v))
        - algebraMap ℝ _ Δ * slotPoly n (u v)) ≤ (2 ^ n : ℕ) * (((2 ^ (n + 1) : ℕ) : ℝ) * (1 / 2)) :=
    fun u => (sum_le_sum fun v _ => canNormR_diagRound_sub_le n Δ (u v)).trans
      (by rw [sum_const, card_range, nsmul_eq_mul])
  refine (add_le_add (hs _) (hs _)).trans (le_of_eq ?_)
  push_cast; ring

/-- **Theorem** (homomorphic SlotToCoeff with rounded diagonals, [CHKKS18, §4.3, §5.1]). Slots
`Δ·SlotToCoeff(z₀, z₁)` up to `(N/2)·(N/2)·(‖m₀‖ + ‖m₁‖)`. -/
theorem norm_embedR_s2cMsg_round_sub_le (Δ : ℝ) (m₀ m₁ : NegacyclicRing ℝ (2 ^ (n + 1)))
    (b : Fin (2 ^ n)) :
    ‖embedR ((fiveTransversal n).e (Sum.inl b))
        (s2cMsg n (fun v => NegacyclicRing.map (Int.castRingHom ℝ)
            (diagRound n Δ (shiftedDiag n (s2cU n 0) v)))
          (fun v => NegacyclicRing.map (Int.castRingHom ℝ)
            (diagRound n Δ (shiftedDiag n (s2cU n 1) v))) m₀ m₁)
        - Δ * slotToCoeff (fiveTransversal n) (sl n m₀) (sl n m₁) b‖
      ≤ (2 ^ n : ℕ) * (((2 ^ (n + 1) : ℕ) : ℝ) * (1 / 2)) * (canNormR m₀ + canNormR m₁) := by
  have h := norm_embedR_s2cMsg_sub_le n
    (fun v => algebraMap ℝ _ Δ * slotPoly n (shiftedDiag n (s2cU n 0) v))
    (fun v => algebraMap ℝ _ Δ * slotPoly n (shiftedDiag n (s2cU n 1) v))
    (fun v => NegacyclicRing.map (Int.castRingHom ℝ) (diagRound n Δ (shiftedDiag n (s2cU n 0) v)))
    (fun v => NegacyclicRing.map (Int.castRingHom ℝ) (diagRound n Δ (shiftedDiag n (s2cU n 1) v)))
    m₀ m₁ ((fiveTransversal n).e (Sum.inl b))
  have hsm : s2cMsg n (fun v => algebraMap ℝ _ Δ * slotPoly n (shiftedDiag n (s2cU n 0) v))
      (fun v => algebraMap ℝ _ Δ * slotPoly n (shiftedDiag n (s2cU n 1) v)) m₀ m₁
      = algebraMap ℝ _ Δ * s2cMsg n (fun v => slotPoly n (shiftedDiag n (s2cU n 0) v))
        (fun v => slotPoly n (shiftedDiag n (s2cU n 1) v)) m₀ m₁ := by
    simp only [s2cMsg, mul_add, mul_sum, mul_assoc]
  rw [hsm, map_mul, embedR_algebraMap, embedR_s2cMsg] at h
  refine h.trans ?_
  have hs : ∀ u : ℕ → Fin (2 ^ n) → ℂ, ∑ v ∈ range (2 ^ n), canNormR
      (NegacyclicRing.map (Int.castRingHom ℝ) (diagRound n Δ (u v))
        - algebraMap ℝ _ Δ * slotPoly n (u v)) ≤ (2 ^ n : ℕ) * (((2 ^ (n + 1) : ℕ) : ℝ) * (1 / 2)) :=
    fun u => (sum_le_sum fun v _ => canNormR_diagRound_sub_le n Δ (u v)).trans
      (by rw [sum_const, card_range, nsmul_eq_mul])
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (hs _) (canNormR_nonneg _))
    (mul_le_mul_of_nonneg_right (hs _) (canNormR_nonneg _))

end FheSchemes.CKKS.Bootstrapping

namespace FheSchemes.CKKS.Hybrid

open NegacyclicRing Canonical IntLift RNS Finset Function Bootstrapping

variable (n : ℕ) {β : ℕ} {α : Fin β → ℕ} (q : ∀ j, Fin (α j) → ℕ) {k : ℕ} (p : Fin k → ℕ)

/-- **Algorithm** (homomorphic CoeffToSlot block, [CHKKS18, §4.3, §5.1]):
`MatMult(ct, A) + MatMult(Conj(ct), B)` with integer diagonal plaintexts `δA`, `δB`, rotation
keys `rk v` for `κ_{5^v}` and conjugation key `ck` for `κ_{−1}`. -/
noncomputable def homC2S {Q M : ℕ} (δA δB : ℕ → NegacyclicRing ℤ (2 ^ (n + 1)))
    (rk : ℕ → Fin β → Ct M (2 ^ (n + 1))) (ck : Fin β → Ct M (2 ^ (n + 1)))
    (c : Ct Q (2 ^ (n + 1))) : Ct Q (2 ^ (n + 1)) :=
  add (linTrans q p (range (2 ^ n)) δA rk c)
    (linTrans q p (range (2 ^ n)) δB rk
      (rot q p (2 * 2 ^ (n + 1) - 1) odd_two_mul_sub_one ck c))

variable {n q p}

/-- **Theorem** (homomorphic CoeffToSlot, worst case). With rotation keys
`rk_v = KSGen(κ_{5^v}(s), s)` and conjugation key `ck = KSGen(κ_{−1}(s), s)`, `homC2S` maps a
valid encryption of `m` with bounds `(ν, B)` to a valid encryption of
`c2sMsg (ι ∘ δA) (ι ∘ δB) m` (whose slots are given by `embedR_c2sMsg`,
`norm_embedR_c2sMsg_sub_le`), with bounds
`(Σ_v (‖δA_v‖ + ‖δB_v‖)·ν, Σ_v ‖δA_v‖(B + [v≠0]B_ks) + Σ_v ‖δB_v‖(B + B_ks + [v≠0]B_ks))`. -/
theorem homC2S_valid {Q P : ℕ} [Fact (1 < Q)] [Fact (1 < P * Q)]
    (hq : ∀ j i, 0 < q j i) (hcopq : ∀ j, Pairwise (Nat.Coprime on q j))
    (hQcop : Pairwise (Nat.Coprime on blockMod q)) (hQ : topMod q = Q)
    (hp : ∀ i, 0 < p i) (hcopp : Pairwise (Nat.Coprime on p)) (hP : ∏ i, p i = P)
    (δA δB : ℕ → NegacyclicRing ℤ (2 ^ (n + 1)))
    {S : NegacyclicRing ℤ (2 ^ (n + 1))} {E : ℕ → Fin β → NegacyclicRing ℤ (2 ^ (n + 1))}
    {Ec : Fin β → NegacyclicRing ℤ (2 ^ (n + 1))} {h Be : ℝ}
    (hS : canNorm S ≤ h) (hE : ∀ v j, canNorm (E v j) ≤ Be) (hEc : ∀ j, canNorm (Ec j) ≤ Be)
    (a : ℕ → Fin β → Rq (P * Q) (2 ^ (n + 1))) (ac : Fin β → Rq (P * Q) (2 ^ (n + 1)))
    {c : Ct Q (2 ^ (n + 1))} {m : NegacyclicRing ℝ (2 ^ (n + 1))} {ν B : ℝ}
    (hc : Valid S c m ν B) :
    Valid S (homC2S n q p δA δB (fun v j => ksGen P (qHat (blockMod q) j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (autR (5 ^ v) (odd_five_pow v) S)) ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) S) (a v j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (E v j)))
        (fun j => ksGen P (qHat (blockMod q) j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (autR (2 * 2 ^ (n + 1) - 1) odd_two_mul_sub_one S)) ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) S) (ac j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (Ec j))) c)
      (c2sMsg n (fun v => NegacyclicRing.map (Int.castRingHom ℝ) (δA v)) (fun v => NegacyclicRing.map (Int.castRingHom ℝ) (δB v)) m)
      (∑ v ∈ range (2 ^ n), canNorm (δA v) * ν + ∑ v ∈ range (2 ^ n), canNorm (δB v) * ν)
      (∑ v ∈ range (2 ^ n), canNorm (δA v) * (B + if v = 0 then 0 else ((P : ℝ)⁻¹ * ∑ j, ((2 ^ (n + 1) : ℕ) : ℝ) * (α j * (blockMod q j : ℝ) / 2) * Be
          + ((2 ^ (n + 1) : ℕ) : ℝ) * (k / 2) * (1 + h)))
        + ∑ v ∈ range (2 ^ n), canNorm (δB v) * ((B + ((P : ℝ)⁻¹ * ∑ j, ((2 ^ (n + 1) : ℕ) : ℝ) * (α j * (blockMod q j : ℝ) / 2) * Be
          + ((2 ^ (n + 1) : ℕ) : ℝ) * (k / 2) * (1 + h))) + if v = 0 then 0 else ((P : ℝ)⁻¹ * ∑ j, ((2 ^ (n + 1) : ℕ) : ℝ) * (α j * (blockMod q j : ℝ) / 2) * Be
          + ((2 ^ (n + 1) : ℕ) : ℝ) * (k / 2) * (1 + h)))) := by
  have hrot := rot_valid hq hcopq hQcop hQ hp hcopp hP (2 * 2 ^ (n + 1) - 1)
    odd_two_mul_sub_one hS hEc ac hc
  have hh : homC2S n q p δA δB (fun v j => ksGen P (qHat (blockMod q) j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (autR (5 ^ v) (odd_five_pow v) S)) ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) S) (a v j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (E v j)))
        (fun j => ksGen P (qHat (blockMod q) j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (autR (2 * 2 ^ (n + 1) - 1) odd_two_mul_sub_one S)) ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) S) (ac j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (Ec j))) c
      = add (linTrans q p (range (2 ^ n)) δA (fun v j => ksGen P (qHat (blockMod q) j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (autR (5 ^ v) (odd_five_pow v) S)) ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) S) (a v j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (E v j))) c)
        (linTrans q p (range (2 ^ n)) δB (fun v j => ksGen P (qHat (blockMod q) j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (autR (5 ^ v) (odd_five_pow v) S)) ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) S) (a v j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (E v j)))
          (rot q p (2 * 2 ^ (n + 1) - 1) odd_two_mul_sub_one (fun j => ksGen P (qHat (blockMod q) j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (autR (2 * 2 ^ (n + 1) - 1) odd_two_mul_sub_one S)) ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) S) (ac j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (Ec j))) c)) := rfl
  rw [hh, c2sMsg]
  exact add_valid
    (linTrans_valid hq hcopq hQcop hQ hp hcopp hP (range (2 ^ n)) δA hS hE a hc)
    (linTrans_valid hq hcopq hQcop hQ hp hcopp hP (range (2 ^ n)) δB hS hE a hrot)

variable (n q p) in
/-- **Algorithm** (homomorphic SlotToCoeff, [CHKKS18, §4.3, §5.1]):
`MatMult(ct₀, U₀) + MatMult(ct₁, U₁)` with integer diagonal plaintexts `δ₀`, `δ₁`. -/
noncomputable def homS2C {Q M : ℕ} (δ₀ δ₁ : ℕ → NegacyclicRing ℤ (2 ^ (n + 1)))
    (rk : ℕ → Fin β → Ct M (2 ^ (n + 1))) (c₀ c₁ : Ct Q (2 ^ (n + 1))) : Ct Q (2 ^ (n + 1)) :=
  add (linTrans q p (range (2 ^ n)) δ₀ rk c₀) (linTrans q p (range (2 ^ n)) δ₁ rk c₁)

/-- **Theorem** (homomorphic SlotToCoeff, worst case). With rotation keys
`rk_v = KSGen(κ_{5^v}(s), s)`, `homS2C` maps valid encryptions of `m₀`, `m₁` to a valid
encryption of `s2cMsg (ι ∘ δ₀) (ι ∘ δ₁) m₀ m₁` (slots: `embedR_s2cMsg`,
`norm_embedR_s2cMsg_sub_le`) with bounds `Σ_v ‖δ_k,v‖·ν_k` and `Σ_v ‖δ_k,v‖(B_k + [v≠0]B_ks)`. -/
theorem homS2C_valid {Q P : ℕ} [Fact (1 < Q)] [Fact (1 < P * Q)]
    (hq : ∀ j i, 0 < q j i) (hcopq : ∀ j, Pairwise (Nat.Coprime on q j))
    (hQcop : Pairwise (Nat.Coprime on blockMod q)) (hQ : topMod q = Q)
    (hp : ∀ i, 0 < p i) (hcopp : Pairwise (Nat.Coprime on p)) (hP : ∏ i, p i = P)
    (δ₀ δ₁ : ℕ → NegacyclicRing ℤ (2 ^ (n + 1)))
    {S : NegacyclicRing ℤ (2 ^ (n + 1))} {E : ℕ → Fin β → NegacyclicRing ℤ (2 ^ (n + 1))}
    {h Be : ℝ} (hS : canNorm S ≤ h) (hE : ∀ v j, canNorm (E v j) ≤ Be)
    (a : ℕ → Fin β → Rq (P * Q) (2 ^ (n + 1)))
    {c₀ c₁ : Ct Q (2 ^ (n + 1))} {m₀ m₁ : NegacyclicRing ℝ (2 ^ (n + 1))} {ν₀ ν₁ B₀ B₁ : ℝ}
    (hc₀ : Valid S c₀ m₀ ν₀ B₀) (hc₁ : Valid S c₁ m₁ ν₁ B₁) :
    Valid S (homS2C n q p δ₀ δ₁ (fun v j => ksGen P (qHat (blockMod q) j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (autR (5 ^ v) (odd_five_pow v) S)) ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) S) (a v j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (E v j))) c₀ c₁)
      (s2cMsg n (fun v => NegacyclicRing.map (Int.castRingHom ℝ) (δ₀ v)) (fun v => NegacyclicRing.map (Int.castRingHom ℝ) (δ₁ v)) m₀ m₁)
      (∑ v ∈ range (2 ^ n), canNorm (δ₀ v) * ν₀ + ∑ v ∈ range (2 ^ n), canNorm (δ₁ v) * ν₁)
      (∑ v ∈ range (2 ^ n), canNorm (δ₀ v) * (B₀ + if v = 0 then 0 else ((P : ℝ)⁻¹ * ∑ j, ((2 ^ (n + 1) : ℕ) : ℝ) * (α j * (blockMod q j : ℝ) / 2) * Be
          + ((2 ^ (n + 1) : ℕ) : ℝ) * (k / 2) * (1 + h)))
        + ∑ v ∈ range (2 ^ n), canNorm (δ₁ v) * (B₁ + if v = 0 then 0 else ((P : ℝ)⁻¹ * ∑ j, ((2 ^ (n + 1) : ℕ) : ℝ) * (α j * (blockMod q j : ℝ) / 2) * Be
          + ((2 ^ (n + 1) : ℕ) : ℝ) * (k / 2) * (1 + h)))) := by
  have hh : homS2C n q p δ₀ δ₁ (fun v j => ksGen P (qHat (blockMod q) j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (autR (5 ^ v) (odd_five_pow v) S)) ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) S) (a v j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (E v j))) c₀ c₁
      = add (linTrans q p (range (2 ^ n)) δ₀ (fun v j => ksGen P (qHat (blockMod q) j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (autR (5 ^ v) (odd_five_pow v) S)) ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) S) (a v j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (E v j))) c₀)
        (linTrans q p (range (2 ^ n)) δ₁ (fun v j => ksGen P (qHat (blockMod q) j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (autR (5 ^ v) (odd_five_pow v) S)) ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) S) (a v j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (E v j))) c₁) := rfl
  rw [hh, s2cMsg]
  exact add_valid
    (linTrans_valid hq hcopq hQcop hQ hp hcopp hP (range (2 ^ n)) δ₀ hS hE a hc₀)
    (linTrans_valid hq hcopq hQcop hQ hp hcopp hP (range (2 ^ n)) δ₁ hS hE a hc₁)

end FheSchemes.CKKS.Hybrid
