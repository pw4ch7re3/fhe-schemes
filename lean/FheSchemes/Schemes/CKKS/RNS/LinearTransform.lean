/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CKKS.RNS.Rotation
import FheSchemes.Schemes.CKKS.PowerTransversal

/-!
# Homomorphic linear transforms by the diagonal method ([CHKKS18, §4.3, Algorithm 1]; [GV23, §4.1])

[CHKKS18, §4.3, Eq. (1)]: `A·z = Σ_{0≤j<N/2} u_j ⊙ ρ(z; j)` with `u_j` the shifted diagonal
of `A`, and Algorithm 1 (`MatMult`) computes it as `Σ_j ⌊τ⁻¹(u_j)⌉·Rot(ct; j)` and `ρ(z; v)` the rotation by
`v` (the slot identity is `Common.DiagonalMethod`, [GV23, Eqs. (14), (15)]). Homomorphically,
`ρ(·; v)` is `Rot_{5^v}` (`Hybrid.rot`) and `u_v ⊙ ·` is multiplication by a plaintext
polynomial `δ_v` whose slots are `u_v`.

## Main results

* `pmul_valid` : plaintext multiplication by `δ ∈ R`, bounds `(‖δ‖ν, ‖δ‖B)`.
* `ctSum_valid` : sums of valid encryptions ([CKKS17, Lemma 3], `Add`, iterated).
* `rot5_valid` : `Rot(ct; v)`, the identity for `v = 0` as in Algorithm 1.
* `linTrans_valid` (worst case): `LT(ct) = Σ_v δ_v ⊙ Rot(ct; v)` is a valid encryption of
  `Σ_v δ_v·κ_{5^v}(m)` with bounds `(Σ_v ‖δ_v‖ ν, Σ_v ‖δ_v‖ (B + [v ≠ 0]·B_ks))`.
* `embedR_linTrans` ([CHKKS18, §4.3, Algorithm 1]): slot `a` of that message is
  `Σ_v σ_a(δ_v)·z_{a+v}`, i.e. `(A·z)_a` when `σ_a(δ_v) = A_{a, a+v}`.
-/

namespace FheSchemes.CKKS.Hybrid

open NegacyclicRing Canonical IntLift RNS Finset Function

variable {N : ℕ} [NeZero N]

/-- `ι : ℤ[X]/(X^N+1) → ℝ[X]/(X^N+1)`. -/
local notation "ι" => NegacyclicRing.map (N := N) (Int.castRingHom ℝ)

/-- Reduction `ℤ[X]/(X^N+1) → ℤ_n[X]/(X^N+1)`. -/
local notation "π" n => NegacyclicRing.map (N := N) (Int.castRingHom (ZMod n))

/-- **Algorithm** (multiplication by a plaintext `δ ∈ R`). -/
noncomputable def pmul {Q : ℕ} (δ : NegacyclicRing ℤ N) (c : Ct Q N) : Ct Q N :=
  ⟨(π Q) δ * c.c0, (π Q) δ * c.c1⟩

/-- **Theorem** (plaintext multiplication). -/
theorem pmul_valid {Q : ℕ} [Fact (1 < Q)] {S : NegacyclicRing ℤ N} (δ : NegacyclicRing ℤ N)
    {c : Ct Q N} {m : NegacyclicRing ℝ N} {ν B : ℝ} (hc : Valid S c m ν B) :
    Valid S (pmul δ c) (ι δ * m) (canNorm δ * ν) (canNorm δ * B) := by
  obtain ⟨hm, e, k, he, hph⟩ := hc
  have h0 : (π Q) δ * c.c0 = (π Q) (δ * liftZ c.c0) := by rw [map_mul, map_liftZ]
  have h1 : (π Q) δ * c.c1 = (π Q) (δ * liftZ c.c1) := by rw [map_mul, map_liftZ]
  obtain ⟨k0, hk0⟩ := liftZ_map (q := Q) (δ * liftZ c.c0)
  obtain ⟨k1, hk1⟩ := liftZ_map (q := Q) (δ * liftZ c.c1)
  refine ⟨?_, ι δ * e, k0 + k1 * S + δ * k, ?_, ?_⟩
  · refine (canNormR_mul_le _ _).trans ?_
    rw [canNormR_ι]; exact mul_le_mul_of_nonneg_left hm (canNorm_nonneg _)
  · refine (canNormR_mul_le _ _).trans ?_
    rw [canNormR_ι]; exact mul_le_mul_of_nonneg_left he (canNorm_nonneg _)
  · simp only [phaseZ, pmul] at hph ⊢
    rw [h0, h1, hk0, hk1]
    simp only [map_add, map_mul, map_natCast] at hph ⊢
    linear_combination ι δ * hph

/-- **Algorithm** (sum of ciphertexts, iterated `Add`). -/
noncomputable def ctSum {Q : ℕ} {κ : Type*} (s : Finset κ) (c : κ → Ct Q N) : Ct Q N :=
  ⟨∑ v ∈ s, (c v).c0, ∑ v ∈ s, (c v).c1⟩

/-- **Theorem** (sums, [CKKS17, Lemma 3] iterated). -/
theorem ctSum_valid {Q : ℕ} [Fact (1 < Q)] {S : NegacyclicRing ℤ N} {κ : Type*}
    [DecidableEq κ] (s : Finset κ) {c : κ → Ct Q N} {m : κ → NegacyclicRing ℝ N}
    {ν B : κ → ℝ} (hc : ∀ v ∈ s, Valid S (c v) (m v) (ν v) (B v)) :
    Valid S (ctSum s c) (∑ v ∈ s, m v) (∑ v ∈ s, ν v) (∑ v ∈ s, B v) := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨k, hk⟩ := liftZ_map (q := Q) (N := N) 0
    simp only [map_zero, zero_add] at hk
    refine ⟨by simp [canNormR_zero], 0, k + k * S, by simp [canNormR_zero], ?_⟩
    simp only [ctSum, Finset.sum_empty, phaseZ, hk, add_zero]
    simp only [map_add, map_mul, map_natCast]
    ring
  | insert v s hv ih =>
    have h := add_valid (hc v (mem_insert_self v s)) (ih fun w hw => hc w (mem_insert_of_mem hw))
    have heq : ctSum (insert v s) c = add (c v) (ctSum s c) := by
      simp only [ctSum, add, Finset.sum_insert hv]
    rw [heq, Finset.sum_insert hv, Finset.sum_insert hv, Finset.sum_insert hv]
    exact h

variable {β : ℕ} {α : Fin β → ℕ} (q : ∀ j, Fin (α j) → ℕ) {k : ℕ} (p : Fin k → ℕ)

/-- **Algorithm** (`Rot(ct; v)` for `v ≥ 0`, [CHKKS18, §4.2–4.3]): the identity for `v = 0`
(Algorithm 1, line 2 uses `ct` itself), `Rot_{5^v}` with key `rk` otherwise. -/
noncomputable def rot5 {Q M : ℕ} (v : ℕ) (rk : Fin β → Ct M N) (c : Ct Q N) : Ct Q N :=
  if v = 0 then c else rot q p (5 ^ v) (odd_five_pow v) rk c

/-- **Algorithm** (homomorphic linear transform by the diagonal method, [CHKKS18, §4.3, Algorithm 1]).
`LT(ct) = Σ_{v ∈ V} δ_v ⊙ Rot(ct; v)`, with rotation keys `rk v` (no rotation for `v = 0`). -/
noncomputable def linTrans {Q M : ℕ} (V : Finset ℕ) (δ : ℕ → NegacyclicRing ℤ N)
    (rk : ℕ → Fin β → Ct M N) (c : Ct Q N) : Ct Q N :=
  ctSum V fun v => pmul (δ v) (rot5 q p v (rk v) c)

variable {q p}

/-- **Theorem** (`Rot(ct; v)`, worst case). Valid encryption of `κ_{5^v}(m)` with bounds
`(ν, B)` for `v = 0` and `(ν, B + B_ks)` otherwise (`rot_valid`). -/
theorem rot5_valid {Q P : ℕ} [Fact (1 < Q)] [Fact (1 < P * Q)]
    (hq : ∀ j i, 0 < q j i) (hcopq : ∀ j, Pairwise (Nat.Coprime on q j))
    (hQcop : Pairwise (Nat.Coprime on blockMod q)) (hQ : topMod q = Q)
    (hp : ∀ i, 0 < p i) (hcopp : Pairwise (Nat.Coprime on p)) (hP : ∏ i, p i = P)
    (v : ℕ) {S : NegacyclicRing ℤ N} {E : Fin β → NegacyclicRing ℤ N} {h Be : ℝ}
    (hS : canNorm S ≤ h) (hE : ∀ j, canNorm (E j) ≤ Be) (a : Fin β → Rq (P * Q) N)
    {c : Ct Q N} {m : NegacyclicRing ℝ N} {ν B : ℝ} (hc : Valid S c m ν B) :
    Valid S (rot5 q p v (fun j => ksGen P (qHat (blockMod q) j)
          ((π (P * Q)) (autR (5 ^ v) (odd_five_pow v) S)) ((π (P * Q)) S) (a j)
          ((π (P * Q)) (E j))) c)
      (autR (5 ^ v) (odd_five_pow v) m) ν (B + if v = 0 then 0 else
        ((P : ℝ)⁻¹ * ∑ j, N * (α j * (blockMod q j : ℝ) / 2) * Be + N * (k / 2) * (1 + h))) := by
  by_cases hv : v = 0
  · subst hv
    have h1 : (5 ^ 0) % (2 * N) = 1 := by
      have := NeZero.pos N; rw [pow_zero]; exact Nat.mod_eq_of_lt (by omega)
    simp only [rot5, ↓reduceIte, add_zero]
    rw [autR_eq_self_of_mod _ h1]
    exact hc
  · simp only [rot5, hv, ↓reduceIte]
    exact rot_valid hq hcopq hQcop hQ hp hcopp hP (5 ^ v) (odd_five_pow v) hS hE a hc

/-- **Theorem** (homomorphic linear transform, worst case). With rotation keys
`rk_v = KSGen(κ_{5^v}(s), s)` ([HK20, §3.1]), `LT(ct)` is a valid encryption of
`Σ_v δ_v·κ_{5^v}(m)` with bounds `(Σ_v ‖δ_v‖·ν, Σ_v ‖δ_v‖·(B + [v ≠ 0]·B_ks))`. -/
theorem linTrans_valid {Q P : ℕ} [Fact (1 < Q)] [Fact (1 < P * Q)]
    (hq : ∀ j i, 0 < q j i) (hcopq : ∀ j, Pairwise (Nat.Coprime on q j))
    (hQcop : Pairwise (Nat.Coprime on blockMod q)) (hQ : topMod q = Q)
    (hp : ∀ i, 0 < p i) (hcopp : Pairwise (Nat.Coprime on p)) (hP : ∏ i, p i = P)
    (V : Finset ℕ) (δ : ℕ → NegacyclicRing ℤ N)
    {S : NegacyclicRing ℤ N} {E : ℕ → Fin β → NegacyclicRing ℤ N} {h Be : ℝ}
    (hS : canNorm S ≤ h) (hE : ∀ v j, canNorm (E v j) ≤ Be) (a : ℕ → Fin β → Rq (P * Q) N)
    {c : Ct Q N} {m : NegacyclicRing ℝ N} {ν B : ℝ} (hc : Valid S c m ν B) :
    Valid S (linTrans q p V δ (fun v j => ksGen P (qHat (blockMod q) j)
          ((π (P * Q)) (autR (5 ^ v) (odd_five_pow v) S)) ((π (P * Q)) S) (a v j)
          ((π (P * Q)) (E v j))) c)
      (∑ v ∈ V, ι (δ v) * autR (5 ^ v) (odd_five_pow v) m)
      (∑ v ∈ V, canNorm (δ v) * ν)
      (∑ v ∈ V, canNorm (δ v) * (B + if v = 0 then 0 else
        ((P : ℝ)⁻¹ * ∑ j, N * (α j * (blockMod q j : ℝ) / 2) * Be + N * (k / 2) * (1 + h)))) :=
  ctSum_valid V fun v _ => pmul_valid (δ v)
    (rot5_valid hq hcopq hQcop hQ hp hcopp hP v hS (hE v) (a v) hc)

end FheSchemes.CKKS.Hybrid

namespace FheSchemes.CKKS

open NegacyclicRing Canonical Finset

/-- **Theorem** (slots of the transformed message, [CHKKS18, §4.3, Algorithm 1]). With the slot set `⟨5⟩`,
slot `a` of `Σ_v δ_v·κ_{5^v}(m)` is `Σ_v σ_a(δ_v)·z_{(a+v) mod 2^n}`: the diagonal method
computes `(A·z)_a` when `σ_a(δ_v) = A_{a, a+v}`. -/
theorem embedR_linTrans (n : ℕ) (V : Finset ℕ) (δ : ℕ → NegacyclicRing ℝ (2 ^ (n + 1)))
    (m : NegacyclicRing ℝ (2 ^ (n + 1))) (a : Fin (2 ^ n)) :
    embedR ((fiveTransversal n).e (Sum.inl a)) (∑ v ∈ V, δ v * autR (5 ^ v) (odd_five_pow v) m)
      = ∑ v ∈ V, embedR ((fiveTransversal n).e (Sum.inl a)) (δ v) *
          embedR ((fiveTransversal n).e
            (Sum.inl ⟨((a : ℕ) + v) % 2 ^ n, Nat.mod_lt _ (by positivity)⟩)) m := by
  rw [map_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [map_mul, embedR_autR_five]

end FheSchemes.CKKS
