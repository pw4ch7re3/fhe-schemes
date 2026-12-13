/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Variants.QuadraticKeyLemmaD1
import FheSchemes.Common.Probability.QuadraticHashCRT
import FheSchemes.Common.Probability.OddCoprime
import FheSchemes.Lattice.ApproxGCD.ErrorFree

/-!
# Lemma D.1 over the choice of the public key ([CMNT11, App. D])

"Then with overwhelming probability (over the choice of `sk, pk`), every distribution `C_pk(x*)`
is statistically close to the distribution `Encrypt(pk, m = [x*]_2)`. ... Corollary 4.1, together
with our generalization of the leftover hash lemma (Lemma 4.1), implies that the statistical
distance between the distribution of `q_p(c)` ... and the uniform distribution in `ℤ_{q_0}` is
negligible."

`lemma_D_1` reduces everything to `d(σ, U)` with `σ(b) = Σ b_{ij}·Y_{ij} mod q_0`. Here, for fixed
`p`, `q_0` with `p` invertible mod `q_0` and fixed key noises `r_{i,b}`:

* `p_mul_sigma`: `p·σ(b) = h_{u,v}(b) − Σ b_{ij} r_{i,0} r_{j,1}`, where `h_{u,v}` is the
  quadratic hash of Lemma 4.2 with `u_i = [p·q_{i,0} + r_{i,0}]_{q_0}`,
  `v_j = [p·q_{j,1} + r_{j,1}]_{q_0}` (these are the public key elements mod `q_0`);
* `uvOf_bijective`: `q ↦ (u, v)` is a bijection of `ℤ_{q_0}^{2β}`;
* `avg_sigmaTV_le`: averaged over uniform quotients `q_{i,b} ∈ [0, q_0)`, `d(σ, U) ≤
  ½·√(q_0/2^{αβ²} + ε)` for an `ε`-pairwise independent family (Lemma 4.1 averaged,
  `avg_tv_hash_le`; `ε` from Corollary 4.1);
* `prob_keyTV_gt_le` (**Markov**): a public key of `2β` such samples has `d(σ, U) > t` with
  probability at most `½·√(q_0/2^{αβ²} + ε)/t`.

`p` invertible mod `q_0` is not mentioned in the paper; it holds unless `p ∣ q_0`
(`Variants/QuadraticKeyProblem`).
-/

namespace FheSchemes.DGHV.CMNT11

open PMF ApproxGCD Finset QuadraticHash

variable {β α : ℕ}

/-! ### `σ` as a shifted quadratic hash -/

/-- Quotient coins as integers in `[0, n)`. -/
def qOf {n : ℕ} (qc : Fin β → Fin 2 → ZMod n) : Fin β → Fin 2 → ℤ :=
  fun i b => ((qc i b).val : ℤ)

/-- The offset `Σ b_{ij}·r_{i,0}·r_{j,1}`. -/
def offR (rr : Fin β → Fin 2 → ℤ) (b : Input β α) : ℤ :=
  ∑ i, ∑ j, bZ b i j * (rr i 0 * rr j 1)

/-- `u_i = [p·q_{i,0} + r_{i,0}]_{q_0}`, `v_j = [p·q_{j,1} + r_{j,1}]_{q_0}`. -/
def uvOf (n p : ℕ) (rr : Fin β → Fin 2 → ℤ) (qc : Fin β → Fin 2 → ZMod n) : Key n β :=
  (fun i => (p : ZMod n) * qc i 0 + ((rr i 0 : ℤ) : ZMod n),
    fun j => (p : ZMod n) * qc j 1 + ((rr j 1 : ℤ) : ZMod n))

lemma cast_qOf {n : ℕ} [NeZero n] (qc : Fin β → Fin 2 → ZMod n) (i : Fin β) (b : Fin 2) :
    ((qOf qc i b : ℤ) : ZMod n) = qc i b := by
  simp [qOf]

/-- `p·σ(b) = h_{u,v}(b) − Σ b_{ij} r_{i,0} r_{j,1}` in `ℤ_{q_0}`. -/
lemma p_mul_sigma (n p : ℕ) [NeZero n] (rr : Fin β → Fin 2 → ℤ) (qc : Fin β → Fin 2 → ZMod n)
    (b : Input β α) :
    (p : ZMod n) * ∑ i, ∑ j, ((bZ b i j * Ymat p (qOf qc) rr i j : ℤ) : ZMod n) =
      qhash (offR rr) (uvOf n p rr qc) b := by
  simp only [qhash, offR, uvOf, Ymat, Int.cast_sum]
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  push_cast
  rw [cast_qOf, cast_qOf]
  simp only [bZ, Int.cast_natCast]
  ring

/-- `q ↦ (u, v)` is a bijection for `p` invertible mod `q_0`. -/
lemma uvOf_bijective (n p : ℕ) [NeZero n] (hu : IsUnit (p : ZMod n))
    (rr : Fin β → Fin 2 → ℤ) : Function.Bijective (uvOf (β := β) n p rr) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun qc qc' h => ?_, ?_⟩
  · simp only [uvOf, Prod.mk.injEq] at h
    obtain ⟨h0, h1⟩ := h
    funext i b
    fin_cases b
    · have := congrFun h0 i
      exact hu.mul_left_cancel (add_right_cancel this)
    · have := congrFun h1 i
      exact hu.mul_left_cancel (add_right_cancel this)
  · simp only [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    ring

/-- `d(σ, U) = d(h_{u,v} − off, U)`: multiplication by the unit `p` is a bijection. -/
lemma tv_sigma_eq (q0 : ℤ) [NeZero q0.toNat] {p : ℕ} (hu : IsUnit (p : ZMod q0.toNat))
    (rr : Fin β → Fin 2 → ℤ) (qc : Fin β → Fin 2 → ZMod q0.toNat) :
    tv (sigmaDist (α := α) q0 (Ymat p (qOf qc) rr)) (uniform (ZMod q0.toNat)) =
      tv ((uniform (Input β α)).map (qhash (offR rr) (uvOf q0.toNat p rr qc)))
        (uniform (ZMod q0.toNat)) := by
  set e : ZMod q0.toNat ≃ ZMod q0.toNat := Units.mulLeft hu.unit
  rw [← tv_map_equiv _ _ e, uniform_map_equiv]
  congr 1
  unfold sigmaDist
  rw [PMF.map_comp]
  congr 1; funext b
  simp only [Function.comp_apply, e, Units.mulLeft_apply, IsUnit.unit_spec]
  exact p_mul_sigma _ _ rr qc b

/-- **Lemma D.1's hash bound, averaged over the quotients of the key**: for every choice of the
key noises, `E_q[d(σ, U)] ≤ ½·√(q_0/2^{αβ²} + ε)`. -/
theorem avg_sigmaTV_le (q0 : ℤ) [NeZero q0.toNat] {p : ℕ} (hu : IsUnit (p : ZMod q0.toNat))
    (rr : Fin β → Fin 2 → ℤ) {ε : ℝ}
    (hε : PairwiseIndep (qhash (q := q0.toNat) (β := β) (α := α) (offR rr)) ε) :
    (∑ qc : Fin β → Fin 2 → ZMod q0.toNat,
        (tv (sigmaDist (α := α) q0 (Ymat p (qOf qc) rr)) (uniform (ZMod q0.toNat))).toReal) /
        Fintype.card (Fin β → Fin 2 → ZMod q0.toNat) ≤
      (1 / 2) * √(q0.toNat / 2 ^ (α * β ^ 2) + ε) := by
  have hb := uvOf_bijective (β := β) q0.toNat p hu rr
  have hcard : Fintype.card (Fin β → Fin 2 → ZMod q0.toNat) = Fintype.card (Key q0.toNat β) :=
    Fintype.card_of_bijective hb
  simp only [tv_sigma_eq q0 hu rr]
  rw [hb.sum_comp (fun uv => (tv ((uniform (Input β α)).map (qhash (offR rr) uv))
    (uniform (ZMod q0.toNat))).toReal), hcard]
  have := avg_tv_hash_le _ hε
  rwa [ZMod.card, card_input, Nat.cast_pow, Nat.cast_ofNat] at this

/-! ### Error-free samples `D'_ρ(p, q_0)` -/

lemma qp_xEF {p ρ n : ℕ} (h2 : 2 * 2 ^ ρ < p) (c : CoinEF n ρ) :
    qp p (xEF p ρ c) = ((c.1.val : ℕ) : ℤ) := by
  have hp : 0 < p := by have := Nat.one_le_two_pow (n := ρ); omega
  have := abs_noiseOf_lt ρ c.2
  have h2' : 2 * (2 : ℤ) ^ ρ < p := by exact_mod_cast h2
  exact qp_mul_add hp _ _ (by linarith)

lemma rp_xEF {p ρ n : ℕ} (h2 : 2 * 2 ^ ρ < p) (c : CoinEF n ρ) :
    rp p (xEF p ρ c) = noiseOf ρ c.2 := by
  have hp : 0 < p := by have := Nat.one_le_two_pow (n := ρ); omega
  haveI : NeZero p := ⟨hp.ne'⟩
  have := abs_noiseOf_lt ρ c.2
  have h2' : 2 * (2 : ℤ) ^ ρ < p := by exact_mod_cast h2
  exact rp_mul_add _ _ (by linarith)

/-- The distance `d(σ, U)` of Lemma D.1 for a public key, read off the key with `q_p`, `r_p`. -/
noncomputable def keyTV (p : ℕ) (q0 : ℤ) [NeZero q0.toNat] (xs : Fin β → Fin 2 → ℤ) : ℝ :=
  (tv (sigmaDist (α := α) q0 (Ymat p (fun i b => qp p (xs i b)) (fun i b => rp p (xs i b))))
    (uniform (ZMod q0.toNat))).toReal

/-- The key coins, split into quotients and noises. -/
def splitKey (n ρ : ℕ) :
    (Fin β → Fin 2 → CoinEF n ρ) ≃ (Fin β → Fin 2 → ZMod n) × (Fin β → Fin 2 → Fin (rCount ρ)) where
  toFun c := (fun i b => (c i b).1, fun i b => (c i b).2)
  invFun c i b := (c.1 i b, c.2 i b)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Markov** ([CMNT11, App. D], "with overwhelming probability over `pk`"): for `2β`
samples of `D'_ρ(p, q_0)`, `d(σ, U) > t` with probability `≤ ½·√(q_0/2^{αβ²} + ε)/t`. -/
theorem prob_keyTV_gt_le (q0 : ℤ) [NeZero q0.toNat] {p ρ : ℕ} (h2 : 2 * 2 ^ ρ < p)
    (hu : IsUnit (p : ZMod q0.toNat)) {ε : ℝ}
    (hε : ∀ off : Input β α → ℤ, PairwiseIndep (qhash (q := q0.toNat) off) ε)
    {t : ℝ} (ht : 0 < t) :
    prob ((uniform (Fin β → Fin 2 → CoinEF q0.toNat ρ)).map fun c i b => xEF p ρ (c i b))
        {xs | t < keyTV (α := α) p q0 xs} ≤
      (1 / 2) * √(q0.toNat / 2 ^ (α * β ^ 2) + ε) / t := by
  classical
  set n := q0.toNat
  set Kb : ℝ := (1 / 2) * √(n / 2 ^ (α * β ^ 2) + ε)
  set QC := Fin β → Fin 2 → ZMod n
  set RC := Fin β → Fin 2 → Fin (rCount ρ)
  set f : QC × RC → ℝ := fun c =>
    (tv (sigmaDist (α := α) q0 (Ymat p (qOf c.1) (fun i b => noiseOf ρ (c.2 i b))))
      (uniform (ZMod n))).toReal
  have hf0 : ∀ c, 0 ≤ f c := fun _ => ENNReal.toReal_nonneg
  have hkey : ∀ c : Fin β → Fin 2 → CoinEF n ρ,
      keyTV (α := α) p q0 (fun i b => xEF p ρ (c i b)) = f (splitKey n ρ c) := by
    intro c
    simp only [keyTV, f, splitKey, Equiv.coe_fn_mk, qp_xEF h2, rp_xEF h2]
    rfl
  rw [prob_map, prob_uniform]
  simp only [Set.mem_preimage, Set.mem_setOf_eq, hkey]
  have hsumf : ∑ c : QC × RC, f c ≤ Fintype.card RC * (Fintype.card QC * Kb) := by
    rw [Fintype.sum_prod_type_right]
    calc ∑ r : RC, ∑ q : QC, f (q, r) ≤ ∑ _r : RC, Fintype.card QC * Kb := by
          refine sum_le_sum fun r _ => ?_
          have := avg_sigmaTV_le (α := α) q0 hu (fun i b => noiseOf ρ (r i b)) (hε _)
          have hQ : (0 : ℝ) < Fintype.card QC := by exact_mod_cast Fintype.card_pos
          rw [div_le_iff₀ hQ] at this
          exact this.trans_eq (by simp only [Kb, n]; ring)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hcount : t * ((univ.filter fun c : Fin β → Fin 2 → CoinEF n ρ =>
      t < f (splitKey n ρ c)).card : ℝ) ≤ ∑ c : QC × RC, f c := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    calc ∑ _c ∈ univ.filter (fun c : Fin β → Fin 2 → CoinEF n ρ => t < f (splitKey n ρ c)), t
        ≤ ∑ c ∈ univ.filter (fun c : Fin β → Fin 2 → CoinEF n ρ => t < f (splitKey n ρ c)),
            f (splitKey n ρ c) := sum_le_sum fun c hc => (mem_filter.mp hc).2.le
      _ ≤ ∑ c : Fin β → Fin 2 → CoinEF n ρ, f (splitKey n ρ c) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ => hf0 _
      _ = ∑ c : QC × RC, f c := Equiv.sum_comp (splitKey n ρ) f
  have hcardC : (Fintype.card (Fin β → Fin 2 → CoinEF n ρ) : ℝ) =
      Fintype.card QC * Fintype.card RC := by
    rw [Fintype.card_congr (splitKey n ρ), Fintype.card_prod]; push_cast; ring
  have hQ : (0 : ℝ) < Fintype.card QC := by exact_mod_cast Fintype.card_pos
  have hR : (0 : ℝ) < Fintype.card RC := by exact_mod_cast Fintype.card_pos
  rw [hcardC, div_le_div_iff₀ (by positivity) ht]
  nlinarith

end FheSchemes.DGHV.CMNT11
