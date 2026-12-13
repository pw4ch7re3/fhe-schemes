/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Security.Lemma8

/-!
# Lemma 9 of [CLT13] (App. B.4, B.6)

"**Lemma 9.** The distribution of `(G, G·b mod Π')` is `ε₂`-statistically close to uniform modulo
`Π'`, with `ε₂ = √(2^{γ−α·τ} + ℓ·ρ'·2^{ℓ·(ρ'+2)−τ})`", for `G` uniform over the matrices with
`τ` columns in `Y = ℤ^{ℓ+1}/(Π')` and `b ← (−2^α, 2^α)^τ`.

We follow the paper's proof (pairwise independence of `h_G(b) = G·b mod Π'`, then the leftover
hash lemma, Lemma 10 = [CMNT11, Lemma 4.1]) and obtain
`Δ ⩽ ½·√(|Y|/|X| + |Y/K|·m·(2^α/(2^{α+1} − 1))^τ)` with `|X| = (2^{α+1} − 1)^τ`, `m` the number of
prime factors of `|Y/K| ⩽ N := (2^{ρ'} + ℓ·2^ρ)^ℓ`, hence `m ⩽ log₂ N`. Differences from the paper:
* `|X| = (2^{α+1} − 1)^τ` (open interval), and a residue class modulo a prime `β` meets
  `(−2^α, 2^α)` in at most `2^α` points (the paper's `2^{α+1}/β` can fail);
* `gcd(a_1, …, a_τ)` is coprime to `q_0` because every prime factor of `q_0` exceeds
  `2^{α+1} − 2` (the paper: "`2^λ > 2^{α+1} > a_j`"); this is the hypothesis `hrough`;
* `Y` is not `ℤ_{q_0} × ℤ^ℓ/(Π'')` in general; the kernel count uses the extension
  `0 → K → Y → Y/K → 0` (`card_ker_le`).
-/

namespace FheSchemes.BatchDGHV

open Finset Matrix PMF ApproxGCD

variable {ℓ τ : ℕ}

/-- `card(primeFactors n) ⩽ log₂ n`. -/
lemma card_primeFactors_le_log (n : ℕ) : n.primeFactors.card ≤ Nat.log 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p :=
        prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

/-- If every prime factor of `q_0` exceeds `2A`, the hash `h_G` meets the hypothesis of
`linHash_pairwiseIndep` for `K = ⟨e_0⟩`. -/
theorem coprime_exponent_genK {n q0 : ℕ} (c : Fin n → ℤ) (B : Matrix (Fin n) (Fin n) ℤ) (A : ℕ)
    (hrough : ∀ p, p.Prime → p ∣ q0 → 2 * A < p) (a : Fin τ → ℤ) (ha : a ≠ 0)
    (haA : ∀ i, |a i| ≤ 2 * A) :
    IsCoprime (gcdFam a) (AddMonoid.exponent (genK q0 c B) : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  set p := (Int.gcd (gcdFam a) (AddMonoid.exponent (genK q0 c B))).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hpg : p ∣ Int.gcd (gcdFam a) (AddMonoid.exponent (genK q0 c B)) := Nat.minFac_dvd _
  have hpa : (p : ℤ) ∣ gcdFam a := (Int.natCast_dvd_natCast.2 hpg).trans (Int.gcd_dvd_left _ _)
  have hpK : p ∣ AddMonoid.exponent (genK q0 c B) :=
    Int.natCast_dvd_natCast.1 ((Int.natCast_dvd_natCast.2 hpg).trans (Int.gcd_dvd_right _ _))
  have hpq := hpK.trans (exponent_genK_dvd q0 c B)
  have hlt := hrough p hp hpq
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h; push Not at h; exact ha (funext h)
  have hdi : (p : ℤ) ∣ a i := hpa.trans (gcdFam_dvd a i)
  have := Int.le_of_dvd (abs_pos.2 hi) ((dvd_abs _ _).2 hdi)
  have := haA i
  omega

/-- The bound of Lemma 9 before simplification. -/
noncomputable def eps9 (Ycard YKcard m A : ℕ) (τ : ℕ) : ℝ :=
  (1 / 2) * √((Ycard : ℝ) / (2 * A + 1) ^ τ + YKcard * m * ((A + 1 : ℝ) / (2 * A + 1)) ^ τ)

/-- **Lemma 9** ([CLT13, App. B.6]) for `Y = ℤ^{n+1}/(Π')` with `Π' = [[q_0, c], [0, Π'']]`,
`Π''` diagonally dominant, and `b ∈ [−A, A]^τ` (`A = 2^α − 1`). -/
theorem lemma_9 {n q0 : ℕ} (c : Fin n → ℤ) (B : Matrix (Fin n) (Fin n) ℤ) (hB : DiagDom B)
    (hq : 0 < q0) (A : ℕ) (hτ : 1 ≤ τ) (hrough : ∀ p, p.Prime → p ∣ q0 → 2 * A < p)
    [Fintype (ZQuot (blockMat q0 c B))] [DecidableEq (ZQuot (blockMat q0 c B))] :
    (tv (hashPair (linHash (Y := ZQuot (blockMat q0 c B)) (t := τ) A))
        (uniform ((Fin τ → ZQuot (blockMat q0 c B)) × ZQuot (blockMat q0 c B)))).toReal ≤
      eps9 (Fintype.card (ZQuot (blockMat q0 c B)))
        (Nat.card (ZQuot (blockMat q0 c B) ⧸ genK q0 c B))
        (Nat.card (ZQuot (blockMat q0 c B) ⧸ genK q0 c B)).primeFactors.card A τ := by
  have hpi := linHash_pairwiseIndep (Y := ZQuot (blockMat q0 c B)) (t := τ) (genK q0 c B) A hτ
    (fun a ha haA => coprime_exponent_genK c B A hrough a ha haA)
  have hlhl := lemma_4_1 _ hpi
  refine hlhl.trans (le_of_eq ?_)
  have hK : (0 : ℝ) < Nat.card (genK q0 c B) := by exact_mod_cast Nat.card_pos
  have hcardY : (Fintype.card (ZQuot (blockMat q0 c B)) : ℝ) =
      Nat.card (genK q0 c B) * Nat.card (ZQuot (blockMat q0 c B) ⧸ genK q0 c B) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _).trans
      (mul_comm _ _)
  have hX : (Fintype.card (Fin τ → Fin (2 * A + 1)) : ℝ) = (2 * A + 1) ^ τ := by simp
  rw [eps9, hX, div_pow]
  congr 3
  rw [hcardY]
  field_simp

/-- Lemma 9 with the sizes bounded: `|Y| ⩽ q_0·|box|`, `|Y/K| ⩽ |box|`, `m ⩽ log₂|box|`. -/
theorem lemma_9_bound {n q0 : ℕ} (c : Fin n → ℤ) (B : Matrix (Fin n) (Fin n) ℤ) (hB : DiagDom B)
    (hq : 0 < q0) (A : ℕ) (hτ : 1 ≤ τ) (hrough : ∀ p, p.Prime → p ∣ q0 → 2 * A < p)
    [Fintype (ZQuot (blockMat q0 c B))] [DecidableEq (ZQuot (blockMat q0 c B))] :
    (tv (hashPair (linHash (Y := ZQuot (blockMat q0 c B)) (t := τ) A))
        (uniform ((Fin τ → ZQuot (blockMat q0 c B)) × ZQuot (blockMat q0 c B)))).toReal ≤
      eps9 (q0 * #(ibox (repWidth B))) #(ibox (repWidth B)) (Nat.log 2 #(ibox (repWidth B))) A τ := by
  refine (lemma_9 c B hB hq A hτ hrough).trans ?_
  unfold eps9
  gcongr
  · rw [← Nat.card_eq_fintype_card]; exact_mod_cast card_blockQuot_le q0 c B hB hq
  · exact_mod_cast card_quot_genK_le q0 c B hB
  · exact_mod_cast (card_primeFactors_le_log _).trans
      (Nat.log_mono_right (card_quot_genK_le q0 c B hB))

end FheSchemes.BatchDGHV
