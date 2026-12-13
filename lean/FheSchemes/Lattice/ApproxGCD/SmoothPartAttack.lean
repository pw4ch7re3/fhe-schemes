/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# The `Õ(2^ρ)` attack on approximate GCD ([CNT12, §6])

[CNT12, §6]: given `s` near-multiples `x_j = p₀ q_j + r_j` with `r_j ∈ [0, 2^ρ)`,
"For `j = 1, …, s`, let `y_j = ∏_{i=0}^{2^ρ−1} (x_j − i)`. Clearly, `p₀` divides the GCD
`g = gcd(y_1, …, y_s)`. […] the GCD can be evaluated as `gcd(⋯gcd(gcd(y_1, y_2), y_3), …, y_s)`
[…]. Then, `p₀` can be recovered as `g/g'`, where `g'` is the `B`-smooth part of `g`."

* `yPoly ρ x` is `y_j`; `gcdSeq` is the left-to-right GCD of the paper; `smoothPart B g` is
  the part of `g` made of primes `< B`, and `attack ρ B x = g / smoothPart B g`.
* `dvd_gcdSeq_of_near`: `p₀ ∣ g`.
* `prime_dvd_gcdSeq_iff`: a prime `p ≥ 2^ρ` divides `g` iff `x_j mod p < 2^ρ` for every `j`;
  this is the event "`not all the x_j's are congruent to one of 0, …, 2^ρ−1 mod p`" whose
  probability the paper approximates by `1 − (2^ρ/p)^s` (a heuristic, not proved in the paper),
  which leads to the Euler product of `Common/EulerProductBound`.
* `attack_eq`: if `p₀ ≥ B` and every prime factor of `g` other than `p₀` is `< B`, the output
  is `p₀^{v}` with `v = v_{p₀}(g) ≥ 1`. (The paper writes `p₀`; `v = 1` needs in addition
  `p₀² ∤ g`, about which the paper is silent.)
* `attack_eq_of_residues`: the same conclusion from the residue condition of the paper.
* Time–memory trade-off: `blockProd` is a sub-product `z` of `y_1` over `[lo, hi)`, and
  `dvd_blockProd` says `p₀ ∣ z` for the block containing `r_1`.

Complexities (`Õ(s·2^ρ)` with product trees, Bernstein's smooth-part algorithm) are not
modelled; `smoothPart` is the mathematical function the algorithm computes.
-/

namespace FheSchemes.ApproxGCD.SmoothAttack

open Finset

/-- `y = ∏_{i=0}^{2^ρ−1} (x − i)` ([CNT12, §6]). -/
def yPoly (ρ : ℕ) (x : ℤ) : ℤ := ∏ i ∈ range (2 ^ ρ), (x - i)

/-- The paper's sequential GCD `gcd(⋯gcd(gcd(y_1, y_2), y_3), …, y_s)` (starting from
`gcd(0, y_1) = |y_1|`). -/
def gcdSeq (l : List ℤ) : ℕ := l.foldl (fun a b => Int.gcd a b) 0

lemma dvd_foldl_gcd (d : ℤ) (l : List ℤ) (a : ℕ) :
    d ∣ ((l.foldl (fun a b => Int.gcd a b) a : ℕ) : ℤ) ↔ d ∣ (a : ℤ) ∧ ∀ b ∈ l, d ∣ b := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons, ih, Int.dvd_coe_gcd_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

lemma dvd_gcdSeq_iff (d : ℤ) (l : List ℤ) : d ∣ (gcdSeq l : ℤ) ↔ ∀ b ∈ l, d ∣ b := by
  rw [gcdSeq, dvd_foldl_gcd]; simp

/-- `g` for the samples `x : Fin s → ℤ`. -/
def gOf {s : ℕ} (ρ : ℕ) (x : Fin s → ℤ) : ℕ := gcdSeq (List.ofFn fun j => yPoly ρ (x j))

lemma dvd_gOf_iff {s : ℕ} (ρ : ℕ) (x : Fin s → ℤ) (d : ℤ) :
    d ∣ (gOf ρ x : ℤ) ↔ ∀ j, d ∣ yPoly ρ (x j) := by
  rw [gOf, dvd_gcdSeq_iff]; simp [List.mem_ofFn]

/-- "Clearly, `p₀` divides `g`": `x − r = p₀ q` is one of the factors. -/
lemma dvd_yPoly_of_near {ρ : ℕ} {p₀ q r : ℤ} (hr0 : 0 ≤ r) (hr : r < 2 ^ ρ) :
    p₀ ∣ yPoly ρ (p₀ * q + r) := by
  have hmem : r.toNat ∈ range (2 ^ ρ) := by
    rw [mem_range]; zify; rw [Int.toNat_of_nonneg hr0]; exact_mod_cast hr
  refine Dvd.dvd.trans ?_ (dvd_prod_of_mem (fun i : ℕ => p₀ * q + r - i) hmem)
  rw [Int.toNat_of_nonneg hr0]; exact ⟨q, by ring⟩

lemma dvd_gOf_of_near {s ρ : ℕ} {p₀ : ℤ} (q r : Fin s → ℤ) (hr0 : ∀ j, 0 ≤ r j)
    (hr : ∀ j, r j < 2 ^ ρ) : p₀ ∣ (gOf ρ (fun j => p₀ * q j + r j) : ℤ) :=
  (dvd_gOf_iff _ _ _).2 fun j => dvd_yPoly_of_near (hr0 j) (hr j)

/-- A prime `p ≥ 2^ρ` divides `y` iff `x mod p < 2^ρ`. -/
lemma prime_dvd_yPoly_iff {ρ p : ℕ} (hp : p.Prime) (hpB : 2 ^ ρ ≤ p) (x : ℤ) :
    (p : ℤ) ∣ yPoly ρ x ↔ x % p < 2 ^ ρ := by
  have hpI : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  rw [yPoly, Prime.dvd_finsetProd_iff hpI]
  constructor
  · rintro ⟨i, hi, hdvd⟩
    rw [mem_range] at hi
    have hi' : (i : ℤ) < p := by exact_mod_cast lt_of_lt_of_le hi hpB
    have : x % p = i := by
      rw [← Int.emod_emod_of_dvd x (dvd_refl _)]
      have h := Int.emod_emod_of_dvd x (dvd_refl (p : ℤ))
      rw [Int.emod_emod_of_dvd x (dvd_refl _)]
      have := (Int.emod_eq_emod_iff_emod_sub_eq_zero).2 (Int.emod_eq_zero_of_dvd hdvd)
      rw [this, Int.emod_eq_of_lt (by positivity) hi']
    rw [this]; exact_mod_cast hi
  · intro h
    have h0 : 0 ≤ x % p := Int.emod_nonneg _ hp0.ne'
    refine ⟨(x % p).toNat, ?_, ?_⟩
    · rw [mem_range]; zify; rw [Int.toNat_of_nonneg h0]; exact_mod_cast h
    · rw [Int.toNat_of_nonneg h0]; exact ⟨x / p, by rw [Int.emod_def]; ring⟩

/-- A prime `p ≥ 2^ρ` divides `g` iff all `x_j mod p < 2^ρ` ([CNT12, §6]). -/
lemma prime_dvd_gOf_iff {s ρ p : ℕ} (hp : p.Prime) (hpB : 2 ^ ρ ≤ p) (x : Fin s → ℤ) :
    p ∣ gOf ρ x ↔ ∀ j, x j % p < 2 ^ ρ := by
  rw [← Int.natCast_dvd_natCast, dvd_gOf_iff]
  exact forall_congr' fun j => prime_dvd_yPoly_iff hp hpB _

open Classical in
/-- The `B`-smooth part of `g`: the product of its prime powers `p^{v_p(g)}` with `p < B`. -/
noncomputable def smoothPart (B g : ℕ) : ℕ :=
  g.factorization.prod fun p k => if p < B then p ^ k else 1

open Classical in
/-- The complementary part (primes `≥ B`). -/
noncomputable def roughPart (B g : ℕ) : ℕ :=
  g.factorization.prod fun p k => if p < B then 1 else p ^ k

lemma smoothPart_mul_roughPart (B g : ℕ) (hg : g ≠ 0) : smoothPart B g * roughPart B g = g := by
  classical
  rw [smoothPart, roughPart, ← Finsupp.prod_mul]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hg]
  refine Finsupp.prod_congr fun p _ => ?_
  split_ifs <;> simp

lemma smoothPart_pos (B g : ℕ) (hg : g ≠ 0) : 0 < smoothPart B g := by
  have := smoothPart_mul_roughPart B g hg
  rcases Nat.eq_zero_or_pos (smoothPart B g) with h | h
  · rw [h, zero_mul] at this; exact absurd this.symm hg
  · exact h

/-- The attack's output `g / g'`. -/
noncomputable def attack {s : ℕ} (ρ B : ℕ) (x : Fin s → ℤ) : ℕ :=
  gOf ρ x / smoothPart B (gOf ρ x)

lemma div_smoothPart (B g : ℕ) (hg : g ≠ 0) : g / smoothPart B g = roughPart B g := by
  refine Nat.div_eq_of_eq_mul_left (smoothPart_pos B g hg) ?_
  rw [mul_comm, smoothPart_mul_roughPart B g hg]

/-- If every prime factor `≥ B` of `g` is `p₀`, then `roughPart B g = p₀^{v_{p₀}(g)}`. -/
lemma roughPart_eq {B g p₀ : ℕ} (hB : B ≤ p₀)
    (hsm : ∀ p, p.Prime → p ∣ g → p ≠ p₀ → p < B) :
    roughPart B g = p₀ ^ g.factorization p₀ := by
  classical
  rw [roughPart, Finsupp.prod]
  by_cases h0 : p₀ ∈ g.factorization.support
  · rw [← Finset.prod_erase_mul _ _ h0]
    simp only [show ¬ p₀ < B by omega, ↓reduceIte]
    rw [Finset.prod_eq_one, one_mul]
    intro p hp
    rw [Finset.mem_erase, Nat.support_factorization] at hp
    simp only [hsm p (Nat.prime_of_mem_primeFactors hp.2)
      (Nat.dvd_of_mem_primeFactors hp.2) hp.1, ↓reduceIte]
  · rw [Finsupp.notMem_support_iff.1 h0, pow_zero]
    refine Finset.prod_eq_one fun p hp => ?_
    have hp' := hp
    rw [Nat.support_factorization] at hp
    have hne : p ≠ p₀ := fun h => h0 (h ▸ hp')
    simp only [hsm p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) hne,
      ↓reduceIte]

/-- [CNT12, §6]: if all prime factors of `g` other than `p₀` are `< B ≤ p₀`, then `g / g'` is
`p₀^{v}`, `v = v_{p₀}(g)`; with `p₀ ∣ g` (`dvd_gOf_of_near`) and `g ≠ 0`, `v ≥ 1`. -/
theorem attack_eq {s ρ B p₀ : ℕ} (x : Fin s → ℤ) (hg : gOf ρ x ≠ 0) (hB : B ≤ p₀)
    (hsm : ∀ p, p.Prime → p ∣ gOf ρ x → p ≠ p₀ → p < B) :
    attack ρ B x = p₀ ^ (gOf ρ x).factorization p₀ := by
  rw [attack, div_smoothPart _ _ hg, roughPart_eq hB hsm]

lemma one_le_factorization {g p₀ : ℕ} (hp : p₀.Prime) (hg : g ≠ 0) (hd : p₀ ∣ g) :
    1 ≤ g.factorization p₀ :=
  (hp.dvd_iff_one_le_factorization hg).1 hd

/-- `g ≠ 0` as soon as one sample lies outside `[0, 2^ρ)`. -/
lemma gOf_ne_zero {s ρ : ℕ} (x : Fin s → ℤ) (j : Fin s) (hx : x j < 0 ∨ 2 ^ ρ ≤ x j) :
    gOf ρ x ≠ 0 := by
  intro h
  have h1 : (0 : ℤ) ∣ yPoly ρ (x j) := (dvd_gOf_iff ρ x 0).1 (by rw [h]; simp) j
  rw [zero_dvd_iff, yPoly, prod_eq_zero_iff] at h1
  obtain ⟨i, hi, he⟩ := h1
  rw [mem_range] at hi
  have : (i : ℤ) < 2 ^ ρ := by exact_mod_cast hi
  omega

/-- [CNT12, §6], the event of the Euler product: if `B ≥ 2^ρ`, `B ≤ p₀` and for every prime
`p ≥ B`, `p ≠ p₀`, some `x_j mod p ≥ 2^ρ`, then the attack outputs `p₀^{v}` with `v ≥ 1`. -/
theorem attack_eq_of_residues {s ρ B p₀ : ℕ} (hp₀ : p₀.Prime) (hρB : 2 ^ ρ ≤ B) (hB : B ≤ p₀)
    (q r : Fin s → ℤ) (hr0 : ∀ j, 0 ≤ r j) (hr : ∀ j, r j < 2 ^ ρ) (j₀ : Fin s)
    (hx : 2 ^ ρ ≤ (p₀ : ℤ) * q j₀ + r j₀)
    (hres : ∀ p, p.Prime → B ≤ p → p ≠ p₀ → ∃ j, 2 ^ ρ ≤ ((p₀ : ℤ) * q j + r j) % p) :
    ∃ v, 1 ≤ v ∧ attack ρ B (fun j => (p₀ : ℤ) * q j + r j) = p₀ ^ v := by
  set x : Fin s → ℤ := fun j => (p₀ : ℤ) * q j + r j
  have hg : gOf ρ x ≠ 0 := gOf_ne_zero x j₀ (Or.inr hx)
  refine ⟨_, one_le_factorization hp₀ hg ?_, attack_eq x hg hB ?_⟩
  · exact Int.natCast_dvd_natCast.1 (dvd_gOf_of_near q r hr0 hr)
  · intro p hp hdvd hne
    by_contra hlt
    push Not at hlt
    obtain ⟨j, hj⟩ := hres p hp hlt hne
    have := (prime_dvd_gOf_iff hp (hρB.trans hlt) x).1 hdvd j
    exact absurd this (not_lt.2 hj)

/-- Time–memory trade-off ([CNT12, §6]): a sub-product `z` of `y_1` over `[lo, hi)`. -/
def blockProd (lo hi : ℕ) (x : ℤ) : ℤ := ∏ i ∈ Ico lo hi, (x - i)

lemma dvd_blockProd {lo hi : ℕ} {p₀ q : ℤ} (r : ℕ) (hlo : lo ≤ r) (hhi : r < hi) :
    p₀ ∣ blockProd lo hi (p₀ * q + r) :=
  Dvd.dvd.trans ⟨q, by ring⟩ (dvd_prod_of_mem (fun i : ℕ => p₀ * q + r - i) (mem_Ico.2 ⟨hlo, hhi⟩))

lemma prod_blocks (w d : ℕ) (x : ℤ) :
    ∏ k ∈ range d, blockProd (k * w) ((k + 1) * w) x = blockProd 0 (d * w) x := by
  induction d with
  | zero => simp [blockProd]
  | succ n ih =>
    rw [prod_range_succ, ih, blockProd, blockProd, blockProd,
      prod_Ico_consecutive _ (Nat.zero_le _) (Nat.mul_le_mul_right _ (Nat.le_succ n))]

/-- The sub-products over `d` blocks of width `⌊2^ρ/d⌋` (and the last partial block)
multiply back to `y_1`. -/
lemma prod_blockProd (ρ d : ℕ) (x : ℤ) :
    (∏ k ∈ range d, blockProd (k * (2 ^ ρ / d)) ((k + 1) * (2 ^ ρ / d)) x) *
      blockProd (d * (2 ^ ρ / d)) (2 ^ ρ) x = yPoly ρ x := by
  rw [prod_blocks, blockProd, blockProd, yPoly, range_eq_Ico,
    prod_Ico_consecutive _ (Nat.zero_le _) (Nat.mul_div_le _ _)]

end FheSchemes.ApproxGCD.SmoothAttack
