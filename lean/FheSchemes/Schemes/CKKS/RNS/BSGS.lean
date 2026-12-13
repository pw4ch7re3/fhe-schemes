/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CKKS.RNS.LinearTransform

/-!
# Baby-step giant-step homomorphic linear transforms ([CHKKS18, §4.3])

[CHKKS18, §4.3] (citing Halevi–Shoup): with `N₁·N₂` diagonals,
`A·z = Σ_{j<N₂} ρ(Σ_{i<N₁} ρ(u_{N₁j+i}; −N₁j) ⊙ ρ(z; i); N₁j)`, so the homomorphic evaluation
needs the baby-step rotations `ρ(z; i)`, `i < N₁`, and one giant-step rotation per `j`:
`(N₁ − 1) + (N₂ − 1)` rotations instead of `N₁N₂ − 1`.

On polynomials, `ρ(·; v)` is `κ_{5^v}` (`Canonical.embedR_autR_five`), and the pre-rotated
diagonal `ρ(u; −N₁j)` is `κ_{5^{N₁j(2^n − 1)}}(δ)`, since `5^{2^n} ≡ 1 (mod 2N)`
(`five_pow_two_pow_mod`).

## Main results

* `bsgs` : the algorithm, `Σ_j Rot_{5^{N₁j}}(LT_j(ct))` with `LT_j` the baby-step diagonal sum.
* `bsgs_valid` : worst-case validity for any baby-step plaintexts `δ'_{j,i}`.
* `bsgsMsg_eq` : if `κ_{5^{N₁j}}(δ'_{j,i}) = δ_{N₁j+i}`, the BSGS message equals the plain
  diagonal-method message `Σ_{v<N₁N₂} δ_v·κ_{5^v}(m)` (the polynomial form of the identity above).
* `bsgsDiag`, `autR_bsgsDiag` : the pre-rotated diagonals satisfy this.

As in `linTrans`, the terms `i = 0` and `j = 0` are written with `Rot_{5^0}`, a key switch from
`κ_1(s) = s` to `s`: it leaves the message unchanged and only adds key-switching noise, where
the paper skips it.
-/

namespace FheSchemes.CKKS.Hybrid

open NegacyclicRing Canonical IntLift RNS Finset Function

variable {N : ℕ} [NeZero N]

variable {β : ℕ} {α : Fin β → ℕ} (q : ∀ j, Fin (α j) → ℕ) {k : ℕ} (p : Fin k → ℕ)

/-- **Algorithm** (baby-step giant-step linear transform, [CHKKS18, §4.3]).
`Σ_{j<N₂} Rot_{5^{N₁j}}(Σ_{i<N₁} δ'_{j,i} ⊙ Rot_{5^i}(ct))`, with rotation keys `rk v` for
`κ_{5^v}`. -/
noncomputable def bsgs {Q M : ℕ} (N₁ N₂ : ℕ) (δ' : ℕ → ℕ → NegacyclicRing ℤ N)
    (rk : ℕ → Fin β → Ct M N) (c : Ct Q N) : Ct Q N :=
  ctSum (range N₂) fun j =>
    rot q p (5 ^ (N₁ * j)) (odd_five_pow _) (rk (N₁ * j)) (linTrans q p (range N₁) (δ' j) rk c)

variable {q p}

/-- **Theorem** (BSGS linear transform, worst case). With rotation keys
`rk_v = KSGen(κ_{5^v}(s), s)`, `bsgs` maps a valid encryption of `m` with bounds `(ν, B)` to a
valid encryption of `Σ_j κ_{5^{N₁j}}(Σ_i δ'_{j,i}·κ_{5^i}(m))` with bounds
`(Σ_j Σ_i ‖δ'_{j,i}‖·ν, Σ_j (Σ_i ‖δ'_{j,i}‖·(B + B_ks) + B_ks))`. -/
theorem bsgs_valid {Q P : ℕ} [Fact (1 < Q)] [Fact (1 < P * Q)]
    (hq : ∀ j i, 0 < q j i) (hcopq : ∀ j, Pairwise (Nat.Coprime on q j))
    (hQcop : Pairwise (Nat.Coprime on blockMod q)) (hQ : topMod q = Q)
    (hp : ∀ i, 0 < p i) (hcopp : Pairwise (Nat.Coprime on p)) (hP : ∏ i, p i = P)
    (N₁ N₂ : ℕ) (δ' : ℕ → ℕ → NegacyclicRing ℤ N)
    {S : NegacyclicRing ℤ N} {E : ℕ → Fin β → NegacyclicRing ℤ N} {h Be : ℝ}
    (hS : canNorm S ≤ h) (hE : ∀ v j, canNorm (E v j) ≤ Be) (a : ℕ → Fin β → Rq (P * Q) N)
    {c : Ct Q N} {m : NegacyclicRing ℝ N} {ν B : ℝ} (hc : Valid S c m ν B) :
    Valid S (bsgs q p N₁ N₂ δ' (fun v j => ksGen P (qHat (blockMod q) j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (autR (5 ^ v) (odd_five_pow v) S))
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) S) (a v j)
          ((NegacyclicRing.map (Int.castRingHom (ZMod (P * Q)))) (E v j))) c)
      (∑ j ∈ range N₂, autR (5 ^ (N₁ * j)) (odd_five_pow _)
        (∑ i ∈ range N₁, NegacyclicRing.map (Int.castRingHom ℝ) (δ' j i) *
          autR (5 ^ i) (odd_five_pow i) m))
      (∑ j ∈ range N₂, ∑ i ∈ range N₁, canNorm (δ' j i) * ν)
      (∑ j ∈ range N₂, (∑ i ∈ range N₁, canNorm (δ' j i) * (B + ((P : ℝ)⁻¹ * ∑ l, N * (α l * (blockMod q l : ℝ) / 2) * Be
        + N * (k / 2) * (1 + h))) + ((P : ℝ)⁻¹ * ∑ l, N * (α l * (blockMod q l : ℝ) / 2) * Be
        + N * (k / 2) * (1 + h)))) :=
  ctSum_valid (range N₂) fun j _ =>
    rot_valid hq hcopq hQcop hQ hp hcopp hP (5 ^ (N₁ * j)) (odd_five_pow _) hS (hE (N₁ * j))
      (a (N₁ * j)) (linTrans_valid hq hcopq hQcop hQ hp hcopp hP (range N₁) (δ' j) hS hE a hc)

/-- Splitting `range (N₁·N₂)` as `v = N₁j + i`. -/
lemma sum_range_mul_split {M : Type*} [AddCommMonoid M] (N₁ N₂ : ℕ) (f : ℕ → M) :
    ∑ v ∈ range (N₁ * N₂), f v = ∑ j ∈ range N₂, ∑ i ∈ range N₁, f (N₁ * j + i) := by
  induction N₂ with
  | zero => simp
  | succ N₂ ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

omit [NeZero N] in
/-- **Theorem** (BSGS computes the diagonal-method message, [CHKKS18, §4.3]). If the
baby-step plaintexts are the diagonals rotated back by the giant step,
`κ_{5^{N₁j}}(δ'_{j,i}) = δ_{N₁j+i}`, then
`Σ_j κ_{5^{N₁j}}(Σ_i δ'_{j,i}·κ_{5^i}(m)) = Σ_{v<N₁N₂} δ_v·κ_{5^v}(m)`. -/
theorem bsgsMsg_eq (N₁ N₂ : ℕ) (δ : ℕ → NegacyclicRing ℝ N) (δ' : ℕ → ℕ → NegacyclicRing ℝ N)
    (hδ : ∀ j < N₂, ∀ i < N₁, autR (5 ^ (N₁ * j)) (odd_five_pow _) (δ' j i) = δ (N₁ * j + i))
    (m : NegacyclicRing ℝ N) :
    ∑ j ∈ range N₂, autR (5 ^ (N₁ * j)) (odd_five_pow _)
        (∑ i ∈ range N₁, δ' j i * autR (5 ^ i) (odd_five_pow i) m)
      = ∑ v ∈ range (N₁ * N₂), δ v * autR (5 ^ v) (odd_five_pow v) m := by
  rw [sum_range_mul_split]
  refine sum_congr rfl fun j hj => ?_
  rw [map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_mul, hδ j (mem_range.1 hj) i (mem_range.1 hi), autR_autR,
    autR_congr (pow_add 5 _ _).symm]

end FheSchemes.CKKS.Hybrid

namespace FheSchemes.CKKS

open NegacyclicRing Finset

variable (n : ℕ)

/-- **Definition** (pre-rotated diagonal `ρ(u_{N₁j+i}; −N₁j)`, [CHKKS18, §4.3]):
`κ_{5^{N₁j(2^n−1)}}(δ_{N₁j+i})`. -/
noncomputable def bsgsDiag {R : Type*} [CommRing R] (N₁ : ℕ) (δ : ℕ → NegacyclicRing R (2 ^ (n + 1)))
    (j i : ℕ) : NegacyclicRing R (2 ^ (n + 1)) :=
  autR (5 ^ (N₁ * j * (2 ^ n - 1))) (odd_five_pow _) (δ (N₁ * j + i))

/-- **Theorem.** The pre-rotated diagonals are rotated back by the giant step:
`κ_{5^{N₁j}}(bsgsDiag j i) = δ_{N₁j+i}`. -/
theorem autR_bsgsDiag {R : Type*} [CommRing R] (N₁ : ℕ) (δ : ℕ → NegacyclicRing R (2 ^ (n + 1)))
    (j i : ℕ) :
    autR (5 ^ (N₁ * j)) (odd_five_pow _) (bsgsDiag n N₁ δ j i) = δ (N₁ * j + i) := by
  rw [bsgsDiag, autR_autR, autR_congr (pow_add 5 _ _).symm _ (odd_five_pow _)]
  refine autR_eq_self_of_mod _ ?_ _
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have : N₁ * j + N₁ * j * (2 ^ n - 1) = 2 ^ n * (N₁ * j) := by
    obtain ⟨d, hd⟩ : ∃ d, 2 ^ n = d + 1 := ⟨2 ^ n - 1, by omega⟩
    rw [hd, Nat.add_sub_cancel]; ring
  rw [this]
  exact five_pow_two_pow_mod n _

/-- **Theorem** (homomorphic BSGS with pre-rotated integer diagonals, [CHKKS18, §4.3]). The
BSGS evaluation with `bsgsDiag δ` encrypts the same message as the diagonal method
`Σ_{v<N₁N₂} δ_v·κ_{5^v}(m)` (`Hybrid.linTrans_valid`), whose slots are `embedR_linTrans`. -/
theorem bsgsMsg_bsgsDiag (N₁ N₂ : ℕ) (δ : ℕ → NegacyclicRing ℤ (2 ^ (n + 1)))
    (m : NegacyclicRing ℝ (2 ^ (n + 1))) :
    ∑ j ∈ range N₂, autR (5 ^ (N₁ * j)) (odd_five_pow _)
        (∑ i ∈ range N₁, NegacyclicRing.map (Int.castRingHom ℝ) (bsgsDiag n N₁ δ j i) *
          autR (5 ^ i) (odd_five_pow i) m)
      = ∑ v ∈ range (N₁ * N₂), NegacyclicRing.map (Int.castRingHom ℝ) (δ v) *
          autR (5 ^ v) (odd_five_pow v) m := by
  refine Hybrid.bsgsMsg_eq N₁ N₂ _ _ (fun j _ i _ => ?_) m
  rw [← autR_bsgsDiag n N₁ δ j i, map_autR]

end FheSchemes.CKKS
