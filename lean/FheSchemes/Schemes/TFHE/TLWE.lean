import Mathlib

/-!
# TLWE samples and their phase  ([CGGI20, §2.3, §3.1])

We work with the abstract setting of [CGGI20, Definition 3.1]: a commutative ring `R` of scalars and
an `R`-module `M` of messages, carrying the torus "norm" of [CGGI20, §2.2]. A T(R)LWE sample
with `k` mask components is a vector `c = (a_1, …, a_k, b = a_{k+1}) ∈ M^{k+1}`
(the indexing of [CGGI20, Algorithm 1]), and the phase for a secret `s ∈ R^k` is

  `φ_s(a, b) = b - s · a`            ([CGGI20, Definition 2.5, Definition 3.2]).

Instances used later:
* scalar TLWE ([CGGI20, Definition 2.5]): `R = ℤ`, `M = T`, `k = n`;
* TRLWE ([CGGI20, Definition 3.2]): `R = ℤ[X]`, `M = T_N[X]`.

## Worst-case reading of "valid sample"
[CGGI20, Definition 3.4] defines `msg(c)` as the expectation of `φ_s(c)` and `Err(c) = φ_s(c) - msg(c)`
over the probability space of Definition 3.3, and `‖Err(c)‖∞` as its maximal amplitude. All worst-case
theorems of the paper only use the deterministic statement "`‖φ_s(c) - μ‖∞ ≤ η`". We formalize
exactly that, as `IsSample s c μ η` ("`c` is a sample of `μ` with `‖Err(c)‖∞ ≤ η`"), and do not
formalize the probabilistic/average-case statements (variances, Heuristic 3.11).
-/

namespace FheSchemes

namespace TFHE

variable {R M : Type*} [CommRing R] [SeminormedAddCommGroup M] [Module R M] {k : ℕ}

/-- **Definition.** The phase `φ_s(a, b) = b - ∑ s_i a_i`, an `R`-linear map `M^{k+1} → M`
([CGGI20, Definition 2.5 / Definition 3.2]). -/
def phase (s : Fin k → R) : (Fin (k + 1) → M) →ₗ[R] M where
  toFun c := c (Fin.last k) - ∑ i, s i • c i.castSucc
  map_add' c d := by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]; abel
  map_smul' r c := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sub, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem phase_apply (s : Fin k → R) (c : Fin (k + 1) → M) :
    phase s c = c (Fin.last k) - ∑ i, s i • c i.castSucc := rfl

/-- **Definition.** The trivial sample `(0, μ)` ([CGGI20, Definition 3.2]: mask `0`); a preimage of `μ` by every phase. -/
def trivialSample (μ : M) : Fin (k + 1) → M := Pi.single (Fin.last k) μ

@[simp] theorem phase_trivialSample (s : Fin k → R) (μ : M) :
    phase s (trivialSample (k := k) μ) = μ := by
  simp [phase_apply, trivialSample, Fin.castSucc_ne_last]

/-- **Definition.** `c` is a sample of message `μ` under key `s` with worst-case error amplitude at most `η`:
`‖φ_s(c) - μ‖∞ ≤ η` (deterministic reading of [CGGI20, Definition 3.4]). -/
def IsSample (s : Fin k → R) (c : Fin (k + 1) → M) (μ : M) (η : ℝ) : Prop :=
  ‖phase s c - μ‖ ≤ η

namespace IsSample

variable {s : Fin k → R} {c d : Fin (k + 1) → M} {μ ν : M} {η θ : ℝ}

theorem nonneg (h : IsSample s c μ η) : 0 ≤ η := (norm_nonneg _).trans h

theorem mono (h : IsSample s c μ η) (hle : η ≤ θ) : IsSample s c μ θ := h.trans hle

theorem trivial (s : Fin k → R) (μ : M) : IsSample s (trivialSample μ) μ 0 := by
  simp [IsSample]

theorem add (hc : IsSample s c μ η) (hd : IsSample s d ν θ) :
    IsSample s (c + d) (μ + ν) (η + θ) := by
  unfold IsSample at *
  rw [map_add, add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add hc hd)

theorem sub (hc : IsSample s c μ η) (hd : IsSample s d ν θ) :
    IsSample s (c - d) (μ - ν) (η + θ) := by
  unfold IsSample at *
  rw [map_sub, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add hc hd)

/-- **Theorem.** [CGGI20, Fact 3.5] (one term): multiplying by a scalar `r` acting with operator norm `≤ L`
(e.g. `L = ‖r‖₁` for `r ∈ ℤ_N[X]`) multiplies the error amplitude by `L`. -/
theorem smul {r : R} {L : ℝ} (hr : ∀ m : M, ‖r • m‖ ≤ L * ‖m‖) (hc : IsSample s c μ η)
    (hL : 0 ≤ L) : IsSample s (r • c) (r • μ) (L * η) := by
  unfold IsSample at *
  rw [map_smul, ← smul_sub]
  exact (hr _).trans (mul_le_mul_of_nonneg_left hc hL)

theorem zsmul (z : ℤ) (hc : IsSample s c μ η) :
    IsSample s (z • c) (z • μ) (|(z : ℝ)| * η) := by
  unfold IsSample at *
  rw [map_zsmul, ← smul_sub]
  have := norm_zsmul_le z (phase s c - μ)
  rw [Int.norm_eq_abs] at this
  exact this.trans (mul_le_mul_of_nonneg_left hc (abs_nonneg _))

theorem sum {ι : Type*} (t : Finset ι) {c : ι → Fin (k + 1) → M} {μ : ι → M} {η : ι → ℝ}
    (h : ∀ i ∈ t, IsSample s (c i) (μ i) (η i)) :
    IsSample s (∑ i ∈ t, c i) (∑ i ∈ t, μ i) (∑ i ∈ t, η i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [IsSample]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end IsSample

/-- **Theorem.** [CGGI20, Fact 3.10]: if each key component acts with operator norm `≤ κs`
(for a binary key in `B_N[X]`, `κs = N`), the phase is `(1 + k κs)`-Lipschitz. -/
theorem norm_phase_le (s : Fin k → R) {κs : ℝ} (hκ : 0 ≤ κs)
    (hs : ∀ i (m : M), ‖s i • m‖ ≤ κs * ‖m‖)
    (w : Fin (k + 1) → M) : ‖phase s w‖ ≤ (1 + k * κs) * ‖w‖ := by
  rw [phase_apply]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖w (Fin.last k)‖ ≤ ‖w‖ := norm_le_pi_norm w _
  have h2 : ‖∑ i, s i • w i.castSucc‖ ≤ k * κs * ‖w‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖s i • w i.castSucc‖ ≤ ∑ _i : Fin k, κs * ‖w‖ :=
          Finset.sum_le_sum fun i _ =>
            (hs i _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm w _) hκ)
      _ = k * κs * ‖w‖ := by simp; ring
  linarith

end TFHE

end FheSchemes
