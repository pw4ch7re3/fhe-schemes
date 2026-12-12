/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CKKS.Correctness
import FheSchemes.Lattice.RNS.ModSwitch

/-!
# Generalized (hybrid) key switching for full-RNS CKKS ([HK20, §3.1, App. A])

[HK20, §3] interpolates between the HEAAN-RNS key switching of [CHKKS19, §4] (one key, `k ≈ L`
special primes) and the RNS-decomposition of SEAL (`L + 1` keys, one special prime). The
moduli `C = {q₀, …, q_L}` are cut into `dnum` blocks `C'_j` with products
`Q_j = ∏_{i ∈ C'_j} q_i`, `Q̂_j = ∏_{j' ≠ j} Q_{j'}`, and `P = ∏_{i<k} p_i`.

* `KSGen(s₁, s₂, dnum)` ([HK20, §3.1]): `swk_j = (−a'_j·s₂ + P·Q̂_j·s₁ + e'_j, a'_j) mod P·Q`
  (`ksGen`). The paper samples one `(a', e')` for all `j`; its App. A uses an error `E_i`
  per key, and with a shared `a'` the difference `swk_j − swk_{j'}` would be
  `(P(Q̂_j − Q̂_{j'})·s₁, 0)`, so we sample `(a'_j, e'_j)` per key.
* `Mult_evk` steps 2–5 ([HK20, §3.1]): RNS-Decompose `d₂ ↦ ([d₂·Q̂_j⁻¹]_{q_i})_{i ∈ C'_j}`
  (`digitRes`), `ModUp_{C'_j → D}` ([CHKKS19, Alg. 1]; the integer `d̃₂^{(j)}` is `digitUp`,
  `modUp_digitRes`), the inner product `Σ_j d̃₂^{(j)}·swk_j mod P·Q` (`innerProd`) and
  `ModDown_{D → C}` ([CHKKS19, Alg. 2]; the integer is `RNS.modDownZ`,
  `RNS.modDown_eq_toRNS`).

We model an RNS polynomial by the integer polynomial whose residues it holds (the CRT is a
ring isomorphism, [CHKKS19, §2.2]); the link lemmas `modUp_digitRes` and
`RNS.modDown_eq_toRNS` show that the RNS algorithms output exactly these residues.

## Main results

* `sum_decompUp` (`⟨RNS-Decomp_{C'}(a), RNS-Power_{C'}(b)⟩ = a·b mod Q` after `ModUp`,
  [HK20, §3] and Eq. (A.4)): `Σ_j Q̂_j·d̃₂^{(j)} ≡ d₂ (mod Q)` with `|d̃₂^{(j)}| ≤ (α_j/2)·Q_j`.
* `keySwitch_spec` ([HK20, App. A, Theorem 2], key-switching part, worst case):
  `⟨KS(d), (1, s)⟩ = d·s₁ + ε (mod Q)` with
  `‖ε‖^can ≤ P⁻¹·Σ_j N·(α_j Q_j/2)·B_e + N·(k/2)·(1 + h)`.
* `multHybrid_valid` ([HK20, App. A, Theorem 2]): `Mult_evk` maps valid encryptions of
  `m, m'` to a valid encryption of `m·m'` with noise `ν·B' + ν'·B + B·B' + B_ks`.

## Findings on [HK20, App. A]

* Theorem 2 claims `‖ε‖_∞ < ‖s‖₁`. This is false as stated: it is `< 0` for `s = 0`, and it
  drops the `ModDown` error of Eq. (A.3), which is `< k` per coefficient for each of the two
  components, so `‖ε‖_∞` can reach about `k·(1 + ‖s‖₁)/2` (here `(k/2)(1 + h)`) plus `‖E'‖/P`.
  The proof's step "each coefficient of `E'/P` is in `(−1/2, 1/2)`, and thus rounding of the
  polynomial becomes a zero polynomial" treats `ModDown` as rounding `E'/P` alone, but
  `ModDown` rounds the whole `B' + A'·s`, and its error `(ã₀ + ã₁·s)/P` multiplies `s`.
* The proof bounds `‖E'‖_∞ < N·Σ_j Q_j·e_fresh` although Eq. (A.4) gives
  `‖d̃₂^{(j)}‖_∞ ≤ (α + 1)·Q_j`; the factor coming from `ModUp` (`α_j/2` with centered
  `Conv`, [CHKKS19, §2.3]) is missing, so the condition `P > 2Nβ·e_fresh·max Q_j` does not
  make `‖E'/P‖_∞ < 1/2`. We keep the factor: the `P⁻¹·Σ_j N(α_j Q_j/2)B_e` term.
* We prove the case `ℓ = L` with blocks of any sizes `α_j`, as the paper's proof does. For
  `ℓ < L` the paper's zero-padding multiplies by `[Q']_{q_i}` and its `ModDown_{D_β → C_ℓ}`
  then divides by `P·Q'` (it also drops the padded primes), which is the same computation with
  special modulus `P·Q'`.
-/

namespace FheSchemes.CKKS.Hybrid

open NegacyclicRing Canonical IntLift RNS Finset Function

variable {N : ℕ} [NeZero N]

/-- `ι : ℤ[X]/(X^N+1) → ℝ[X]/(X^N+1)`. -/
local notation "ι" => NegacyclicRing.map (N := N) (Int.castRingHom ℝ)

/-- Reduction `ℤ[X]/(X^N+1) → ℤ_n[X]/(X^N+1)`. -/
local notation "π" n => NegacyclicRing.map (N := N) (Int.castRingHom (ZMod n))

/-- `(r : S)` for `r : ℝ`. -/
local notation "⟪" r "⟫" => algebraMap ℝ (NegacyclicRing ℝ N) r

/-! ### Integer level: RNS-Decompose and ModUp -/

section Digits

variable {β : ℕ} {α : Fin β → ℕ} (q : ∀ j, Fin (α j) → ℕ)

/-- **Definition** (`Q_j = ∏_{i ∈ C'_j} q_i`, [HK20, §3.1]). -/
def blockMod (j : Fin β) : ℕ := ∏ i, q j i

/-- **Definition** (`Q = ∏_j Q_j`). -/
def topMod : ℕ := ∏ j, blockMod q j

/-- **Algorithm** (RNS-Decompose, [HK20, §3.1] step 2-2). The residues
`([c·Q̂_j⁻¹]_{q_i})_{i ∈ C'_j}` of the `j`-th digit. -/
def digitRes (j : Fin β) (c : ℤ) : ∀ i, ZMod (q j i) :=
  fun i => (c : ZMod (q j i)) * ((qHat (blockMod q) j : ℕ) : ZMod (q j i))⁻¹

/-- **Algorithm** (the integer `d̃^{(j)}` produced by `ModUp_{C'_j → D}`, [HK20, §3.1] step 3,
[CHKKS19, Alg. 1]). -/
def digitUp (j : Fin β) (c : ℤ) : ℤ := convZ (q j) (digitRes q j c)

/-- **Theorem** ([CHKKS19, Alg. 1]). The RNS algorithm `ModUp_{C'_j → B ∪ C'_j}` applied to the
digit outputs the residues of `digitUp q j c`. -/
theorem modUp_digitRes {j : Fin β} (hcop : Pairwise (Nat.Coprime on q j)) {k : ℕ}
    (p : Fin k → ℕ) (c : ℤ) :
    modUp (q j) p (digitRes q j c) = (toRNS p (digitUp q j c), toRNS (q j) (digitUp q j c)) := by
  refine Prod.ext rfl (funext fun i => ?_)
  exact (convZ_cast hcop _ i).symm

/-- **Theorem** ([HK20, Eq. (A.4)]). `d̃^{(j)} ≡ c·Q̂_j⁻¹ (mod Q_j)` and
`|d̃^{(j)}| ≤ (α_j/2)·Q_j`. -/
theorem digitUp_spec {q : ∀ j, Fin (α j) → ℕ} (hq : ∀ j i, 0 < q j i)
    (hcopq : ∀ j, Pairwise (Nat.Coprime on q j)) (hQcop : Pairwise (Nat.Coprime on blockMod q))
    (j : Fin β) (c : ℤ) :
    (blockMod q j : ℤ) ∣ (qHat (blockMod q) j : ℤ) * digitUp q j c - c ∧
      2 * |digitUp q j c| ≤ α j * (blockMod q j : ℤ) := by
  refine ⟨?_, two_mul_abs_convZ_le (hq j) _⟩
  rw [blockMod, Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime
    (fun i _ i' _ h => Nat.isCoprime_iff_coprime.2 (hcopq j h)) fun i _ => ?_
  have hc : Nat.Coprime (qHat (blockMod q) j) (q j i) :=
    (coprime_qHat hQcop j).coprime_dvd_right (Finset.dvd_prod_of_mem _ (mem_univ i))
  have hu := ZMod.coe_mul_inv_eq_one _ hc
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [digitUp, convZ_cast (hcopq j), digitRes]
  linear_combination (c : ZMod (q j i)) * hu

/-- **Theorem** (recombination, [HK20, §3]:
`⟨RNS-Decomp_{C'}(a), RNS-Power_{C'}(b)⟩ = a·b ∈ R_Q`). `Σ_j Q̂_j·d̃^{(j)} ≡ c (mod Q)`. -/
theorem sum_digitUp {q : ∀ j, Fin (α j) → ℕ} (hq : ∀ j i, 0 < q j i)
    (hcopq : ∀ j, Pairwise (Nat.Coprime on q j)) (hQcop : Pairwise (Nat.Coprime on blockMod q))
    (c : ℤ) : (topMod q : ℤ) ∣ ∑ j, (qHat (blockMod q) j : ℤ) * digitUp q j c - c := by
  rw [topMod, Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime
    (fun j _ j' _ h => Nat.isCoprime_iff_coprime.2 (hQcop h)) fun j _ => ?_
  rw [← Finset.add_sum_erase _ _ (mem_univ j), add_sub_right_comm]
  refine dvd_add (digitUp_spec hq hcopq hQcop j c).1 (Finset.dvd_sum fun j' hj' => ?_)
  refine Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 ?_) _
  exact Finset.dvd_prod_of_mem _ (mem_erase.2 ⟨(mem_erase.1 hj').1.symm, mem_univ _⟩)

end Digits

/-! ### Polynomial level -/

/-- `‖x‖^can ≤ N·B/2` when every coefficient satisfies `2|x_i| ≤ B`. -/
lemma canNorm_ofCoeffs_le_of {c : Fin N → ℤ} {B : ℝ} (h : ∀ n, 2 * |(c n : ℝ)| ≤ B) :
    canNorm (ofCoeffs c) ≤ N * (B / 2) := by
  refine (canNorm_ofCoeffs_le c).trans ?_
  refine (Finset.sum_le_sum fun n _ => (show |(c n : ℝ)| ≤ B / 2 by linarith [h n])).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `‖Σ_j x_j·y_j‖^can ≤ Σ_j ‖x_j‖^can·‖y_j‖^can`. -/
lemma canNorm_sum_mul_le {ι' : Type*} (s : Finset ι') (x y : ι' → NegacyclicRing ℤ N) :
    canNorm (∑ j ∈ s, x j * y j) ≤ ∑ j ∈ s, canNorm (x j) * canNorm (y j) :=
  (canNorm_le_iff _ _).mpr fun n => by
    rw [map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [map_mul, norm_mul]
    exact mul_le_mul (norm_embed_le _ n) (norm_embed_le _ n) (norm_nonneg _) (canNorm_nonneg _)

section Poly

variable {β : ℕ} {α : Fin β → ℕ} (q : ∀ j, Fin (α j) → ℕ) {k : ℕ} (p : Fin k → ℕ)

/-- **Algorithm** (RNS-Decompose + ModUp of `d ∈ R_Q`, [HK20, §3.1] steps 2–3),
coefficientwise on the centered lift. -/
noncomputable def decompUp {Q : ℕ} (j : Fin β) (d : Rq Q N) : NegacyclicRing ℤ N :=
  ofCoeffs fun n => digitUp q j (centered (coeff d n))

/-- **Algorithm** (`ModDown_{D → C}` of `x ∈ R_{P·Q}`, [CHKKS19, Alg. 2]), the integer
polynomial `P⁻¹·([x] − ã)`. -/
noncomputable def modDownPoly {M : ℕ} (x : Rq M N) : NegacyclicRing ℤ N :=
  ofCoeffs fun n => modDownZ p (centered (coeff x n))

/-- The error polynomial `ã` of `ModDown` ([CHKKS19, §3.2]). -/
noncomputable def modDownErr {M : ℕ} (x : Rq M N) : NegacyclicRing ℤ N :=
  ofCoeffs fun n => convZ p (toRNS p (centered (coeff x n)))

/-- **Algorithm** (`KSGen`, [HK20, §3.1]). Over `R_{P·Q}`:
`swk_j = (−a'_j·s₂ + e'_j + P·Q̂_j·s₁, a'_j)`. -/
noncomputable def ksGen {M : ℕ} (P Qh : ℕ) (s₁ s₂ a e : Rq M N) : Ct M N :=
  ⟨-a * s₂ + e + ((P * Qh : ℕ) : Rq M N) * s₁, a⟩

/-- **Algorithm** (inner product, [HK20, §3.1] step 4). `Σ_j d̃^{(j)}·swk_j mod P·Q`. -/
noncomputable def innerProd {Q M : ℕ} (swk : Fin β → Ct M N) (d : Rq Q N) : Ct M N :=
  ⟨∑ j, (π M) (decompUp q j d) * (swk j).c0, ∑ j, (π M) (decompUp q j d) * (swk j).c1⟩

/-- **Algorithm** (generalized key switching of `d`, [HK20, §3.1] steps 2–5). -/
noncomputable def keySwitch {Q M : ℕ} (swk : Fin β → Ct M N) (d : Rq Q N) : Ct Q N :=
  ⟨(π Q) (modDownPoly p (innerProd q swk d).c0), (π Q) (modDownPoly p (innerProd q swk d).c1)⟩

/-- **Algorithm** (`Mult_evk`, [HK20, §3.1]). Tensor (step 1), key switching of `d₂` (steps 2–5)
and addition (step 6). -/
noncomputable def multHybrid {Q M : ℕ} (evk : Fin β → Ct M N) (c c' : Ct Q N) : Ct Q N :=
  let u := keySwitch q p evk (c.c1 * c'.c1)
  ⟨c.c0 * c'.c0 + u.c0, c.c1 * c'.c0 + c'.c1 * c.c0 + u.c1⟩

variable {q}

/-- **Theorem** ([HK20, §3] and Eq. (A.4), polynomial form). `Σ_j Q̂_j·d̃^{(j)} ≡ [d]_Q (mod Q)`
and `‖d̃^{(j)}‖^can ≤ N·(α_j/2)·Q_j`. -/
theorem sum_decompUp (hq : ∀ j i, 0 < q j i) (hcopq : ∀ j, Pairwise (Nat.Coprime on q j))
    (hQcop : Pairwise (Nat.Coprime on blockMod q)) {Q : ℕ} (hQ : topMod q = Q) (d : Rq Q N) :
    ∃ K, ∑ j, (qHat (blockMod q) j : NegacyclicRing ℤ N) * decompUp q j d
      = liftZ d + (Q : NegacyclicRing ℤ N) * K := by
  refine ⟨ofCoeffs fun n => (∑ j, (qHat (blockMod q) j : ℤ) * digitUp q j (centered (coeff d n))
    - centered (coeff d n)) / Q, ext_coeff fun n => ?_⟩
  have hd := sum_digitUp hq hcopq hQcop (centered (coeff d n))
  rw [hQ] at hd
  rw [map_sum, Finset.sum_apply, map_add, Pi.add_apply, coeff_natCast_mul, coeff_ofCoeffs,
    coeff_liftZ, Int.mul_ediv_cancel' hd]
  simp only [coeff_natCast_mul, decompUp, coeff_ofCoeffs]
  ring

theorem canNorm_decompUp_le (hq : ∀ j i, 0 < q j i) {Q : ℕ} (j : Fin β) (d : Rq Q N) :
    canNorm (decompUp q j d) ≤ N * (α j * (blockMod q j : ℝ) / 2) :=
  canNorm_ofCoeffs_le_of fun n => by exact_mod_cast two_mul_abs_convZ_le (hq j) _

variable {p}

/-- **Theorem** ([CHKKS19, §3.2], polynomial form). `P·ModDown(x) = [x] − ã`. -/
theorem modDownPoly_spec (hcopp : Pairwise (Nat.Coprime on p)) (hp : ∀ i, 0 < p i) {M : ℕ}
    (x : Rq M N) :
    ((∏ i, p i : ℕ) : NegacyclicRing ℤ N) * modDownPoly p x = liftZ x - modDownErr p x := by
  refine ext_coeff fun n => ?_
  rw [coeff_natCast_mul, map_sub, Pi.sub_apply, coeff_liftZ, modDownPoly, modDownErr,
    coeff_ofCoeffs, coeff_ofCoeffs]
  exact (modDownZ_spec hcopp hp _).1

theorem canNorm_modDownErr_le (hcopp : Pairwise (Nat.Coprime on p)) (hp : ∀ i, 0 < p i)
    {M : ℕ} (x : Rq M N) :
    canNorm (modDownErr p x) ≤ N * (k * ((∏ i, p i : ℕ) : ℝ) / 2) :=
  canNorm_ofCoeffs_le_of fun n => by exact_mod_cast (modDownZ_spec hcopp hp _).2

end Poly

section Spec

variable {β : ℕ} {α : Fin β → ℕ} {q : ∀ j, Fin (α j) → ℕ} {k : ℕ} {p : Fin k → ℕ}

/-- **Theorem** (phase of a switching key). `⟨swk_j, (1, S)⟩ ≡ P·Q̂_j·S₁ + E_j (mod P·Q)`. -/
theorem phaseZ_ksGen {M : ℕ} [Fact (1 < M)] (P Qh : ℕ) {S S₁ E : NegacyclicRing ℤ N}
    (a : Rq M N) :
    ∃ K, liftZ (ksGen P Qh ((π M) S₁) ((π M) S) a ((π M) E)).c0
        + liftZ (ksGen P Qh ((π M) S₁) ((π M) S) a ((π M) E)).c1 * S
      = ((P * Qh : ℕ) : NegacyclicRing ℤ N) * S₁ + E + (M : NegacyclicRing ℤ N) * K := by
  have ha : a = (π M) (liftZ a) := (map_liftZ a).symm
  have hc0 : (ksGen P Qh ((π M) S₁) ((π M) S) a ((π M) E)).c0
      = (π M) (-liftZ a * S + E + ((P * Qh : ℕ) : NegacyclicRing ℤ N) * S₁) := by
    simp only [ksGen, map_add, map_mul, map_neg, map_natCast]; rw [← ha]
  obtain ⟨K, hK⟩ := liftZ_map (q := M) (-liftZ a * S + E + ((P * Qh : ℕ) : NegacyclicRing ℤ N) * S₁)
  refine ⟨K, ?_⟩
  rw [hc0, hK]
  simp only [ksGen]
  ring

/-- **Theorem** (the inner product is computed modulo `M`). -/
theorem phaseZ_innerProd {Q M : ℕ} [Fact (1 < M)] (S : NegacyclicRing ℤ N)
    (swk : Fin β → Ct M N) (d : Rq Q N) :
    ∃ K, liftZ (innerProd q swk d).c0 + liftZ (innerProd q swk d).c1 * S
      = ∑ j, decompUp q j d * (liftZ (swk j).c0 + liftZ (swk j).c1 * S)
        + (M : NegacyclicRing ℤ N) * K := by
  obtain ⟨K, hK⟩ := IntLift.exists_eq_natCast_mul (q := M)
    (liftZ (innerProd q swk d).c0 + liftZ (innerProd q swk d).c1 * S
      - ∑ j, decompUp q j d * (liftZ (swk j).c0 + liftZ (swk j).c1 * S)) (by
    simp only [map_sub, map_add, map_mul, map_sum, map_liftZ, innerProd]
    rw [sub_eq_zero, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring)
  exact ⟨K, by linear_combination hK⟩

/-- **Theorem** (generalized key switching, [HK20, App. A, Theorem 2], key-switching part,
worst case). With `swk_j = KSGen(s₁, s)` over `R_{P·Q}` and `‖e'_j‖^can ≤ B_e`,
`⟨KS(d), (1, S)⟩ ≡ [d]_Q·S₁ + ε (mod Q)` with
`‖ε‖^can ≤ P⁻¹·Σ_j N·(α_j Q_j/2)·B_e + N·(k/2)·(1 + h)`. -/
theorem keySwitch_spec {Q P : ℕ} [Fact (1 < Q)] [Fact (1 < P * Q)]
    (hq : ∀ j i, 0 < q j i) (hcopq : ∀ j, Pairwise (Nat.Coprime on q j))
    (hQcop : Pairwise (Nat.Coprime on blockMod q)) (hQ : topMod q = Q)
    (hp : ∀ i, 0 < p i) (hcopp : Pairwise (Nat.Coprime on p)) (hP : ∏ i, p i = P)
    {S S₁ : NegacyclicRing ℤ N} {E : Fin β → NegacyclicRing ℤ N} {h Be : ℝ}
    (hS : canNorm S ≤ h) (hE : ∀ j, canNorm (E j) ≤ Be) (a : Fin β → Rq (P * Q) N)
    (d : Rq Q N) :
    ∃ ε K, ι (phaseZ S (keySwitch q p (fun j => ksGen P (qHat (blockMod q) j)
          ((π (P * Q)) S₁) ((π (P * Q)) S) (a j) ((π (P * Q)) (E j))) d))
        = ι (liftZ d) * ι S₁ + ε + (Q : NegacyclicRing ℝ N) * ι K ∧
      canNormR ε ≤ (P : ℝ)⁻¹ * ∑ j, N * (α j * (blockMod q j : ℝ) / 2) * Be
        + N * (k / 2) * (1 + h) := by
  set swk : Fin β → Ct (P * Q) N := fun j => ksGen P (qHat (blockMod q) j)
    ((π (P * Q)) S₁) ((π (P * Q)) S) (a j) ((π (P * Q)) (E j)) with hswk
  have hφ := fun j => phaseZ_ksGen (M := P * Q) P (qHat (blockMod q) j) (S := S) (S₁ := S₁)
    (E := E j) (a j)
  choose Kφ hKφ using hφ
  set u := fun j => decompUp q j d with hu
  set X := innerProd q swk d with hX
  obtain ⟨K5, hK5⟩ := phaseZ_innerProd (q := q) S swk d
  obtain ⟨K2, hK2⟩ := sum_decompUp hq hcopq hQcop hQ d
  have hbig : liftZ X.c0 + liftZ X.c1 * S
      = (P : NegacyclicRing ℤ N) * S₁ * (liftZ d + (Q : NegacyclicRing ℤ N) * K2)
        + ∑ j, u j * E j
        + ((P * Q : ℕ) : NegacyclicRing ℤ N) * (K5 + ∑ j, u j * Kφ j) := by
    rw [hK5, ← hK2]
    have hs : ∑ j, decompUp q j d * (liftZ (swk j).c0 + liftZ (swk j).c1 * S)
        = ∑ j, ((P : NegacyclicRing ℤ N) * S₁ * ((qHat (blockMod q) j : NegacyclicRing ℤ N) * u j)
          + u j * E j + ((P * Q : ℕ) : NegacyclicRing ℤ N) * (u j * Kφ j)) :=
      Finset.sum_congr rfl fun j _ => by
        rw [hKφ j]; simp only [hu]; push_cast; ring
    rw [hs, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  set M0 := modDownPoly p X.c0 with hM0d
  set M1 := modDownPoly p X.c1 with hM1d
  set A0 := modDownErr p X.c0 with hA0d
  set A1 := modDownErr p X.c1 with hA1d
  have hM0 := modDownPoly_spec hcopp hp X.c0
  have hM1 := modDownPoly_spec hcopp hp X.c1
  rw [hP] at hM0 hM1
  obtain ⟨k0, hk0⟩ := liftZ_map (q := Q) M0
  obtain ⟨k1, hk1⟩ := liftZ_map (q := Q) M1
  have hP0 : (P : ℝ) ≠ 0 := by
    have : 0 < P := hP ▸ Finset.prod_pos fun i _ => hp i
    exact_mod_cast this.ne'
  have HP : ⟪(P : ℝ)⁻¹⟫ * (P : NegacyclicRing ℝ N) = 1 := by
    rw [← map_natCast (algebraMap ℝ (NegacyclicRing ℝ N)), ← map_mul, inv_mul_cancel₀ hP0,
      map_one]
  refine ⟨⟪(P : ℝ)⁻¹⟫ * (ι (∑ j, u j * E j) - ι A0 - ι A1 * ι S),
    k0 + k1 * S + K2 * S₁ + (K5 + ∑ j, u j * Kφ j), ?_, ?_⟩
  · have hks : keySwitch q p swk d = ⟨(π Q) M0, (π Q) M1⟩ := rfl
    rw [hks]
    simp only [phaseZ]
    rw [hk0, hk1]
    have I := fun {x y : NegacyclicRing ℤ N} (hxy : x = y) => congrArg ι hxy
    have e0 := I hM0; have e1 := I hM1; have eb := I hbig
    simp only [map_add, map_mul, map_sub, map_natCast, Nat.cast_mul] at e0 e1 eb ⊢
    linear_combination ⟪(P : ℝ)⁻¹⟫ * (e0 + ι S * e1 + eb)
      - (ι M0 + ι M1 * ι S - ι (liftZ d) * ι S₁ - (Q : NegacyclicRing ℝ N) * ι K2 * ι S₁
        - (Q : NegacyclicRing ℝ N) * (ι K5 + ι (∑ j, u j * Kφ j))) * HP
  · have hPi : 0 ≤ (P : ℝ)⁻¹ := by positivity
    have hE' : canNorm (∑ j, u j * E j) ≤ ∑ j, N * (α j * (blockMod q j : ℝ) / 2) * Be :=
      (canNorm_sum_mul_le _ _ _).trans (Finset.sum_le_sum fun j _ =>
        mul_le_mul (canNorm_decompUp_le hq j d) (hE j) (canNorm_nonneg _) (by positivity))
    have hPc : ((∏ i, p i : ℕ) : ℝ) = P := by rw [hP]
    have hA0 := canNorm_modDownErr_le hcopp hp X.c0
    have hA1 := canNorm_modDownErr_le hcopp hp X.c1
    rw [hPc] at hA0 hA1
    have hS' : canNormR (ι S) ≤ h := by rwa [canNormR_ι]
    have hA1S : canNormR (ι A1 * ι S) ≤ N * (k * (P : ℝ) / 2) * h := by
      refine (canNormR_mul_le _ _).trans ?_
      rw [canNormR_ι]
      exact mul_le_mul hA1 hS' (canNormR_nonneg _) (by positivity)
    have hZ : canNormR (ι (∑ j, u j * E j) - ι A0 - ι A1 * ι S)
        ≤ ∑ j, N * (α j * (blockMod q j : ℝ) / 2) * Be + N * (k * (P : ℝ) / 2)
          + N * (k * (P : ℝ) / 2) * h := by
      refine (canNormR_sub_le _ _).trans (add_le_add ((canNormR_sub_le _ _).trans
        (add_le_add ?_ ?_)) hA1S)
      · rw [canNormR_ι]; exact hE'
      · rw [canNormR_ι]; exact hA0
    rw [canNormR_smul, abs_of_nonneg hPi]
    refine (mul_le_mul_of_nonneg_left hZ hPi).trans (le_of_eq ?_)
    generalize ∑ j, (N : ℝ) * (α j * (blockMod q j : ℝ) / 2) * Be = T
    field_simp
    ring

/-- **Theorem** (tensoring followed by any relinearization of `d₂`). If
`⟨u, (1, S)⟩ ≡ [d₂]·S² + ε (mod Q)` with `‖ε‖^can ≤ B_ks`, then
`(d₀ + u₀, d₁ + u₁)` is a valid encryption of `m·m'` with noise `ν·B' + ν'·B + B·B' + B_ks`
([CKKS17, Lemma 3]; [HK20, App. A, Theorem 2], last step). -/
theorem valid_tensor_relin {Q : ℕ} [Fact (1 < Q)] {S : NegacyclicRing ℤ N} {c c' u : Ct Q N}
    {m m' ε : NegacyclicRing ℝ N} {K : NegacyclicRing ℤ N} {ν ν' B B' Bks : ℝ}
    (hu : ι (phaseZ S u) = ι (liftZ (c.c1 * c'.c1)) * ι S ^ 2 + ε + (Q : NegacyclicRing ℝ N) * ι K)
    (hε : canNormR ε ≤ Bks) (hc : Valid S c m ν B) (hc' : Valid S c' m' ν' B') :
    Valid S (⟨c.c0 * c'.c0 + u.c0, c.c1 * c'.c0 + c'.c1 * c.c0 + u.c1⟩ : Ct Q N) (m * m') (ν * ν')
      (ν * B' + ν' * B + B * B' + Bks) := by
  obtain ⟨hm, e, k, he, hph⟩ := hc
  obtain ⟨hm', e₂, k', he₂, hph'⟩ := hc'
  obtain ⟨j₀, hj₀⟩ := liftZ_mul c.c0 c'.c0
  obtain ⟨j₁a, hj₁a⟩ := liftZ_mul c.c1 c'.c0
  obtain ⟨j₁b, hj₁b⟩ := liftZ_mul c'.c1 c.c0
  obtain ⟨j₁, hj₁⟩ := liftZ_add (c.c1 * c'.c0) (c'.c1 * c.c0)
  obtain ⟨j₂, hj₂⟩ := liftZ_mul c.c1 c'.c1
  obtain ⟨a₀, ha₀⟩ := liftZ_add (c.c0 * c'.c0) u.c0
  obtain ⟨a₁, ha₁⟩ := liftZ_add (c.c1 * c'.c0 + c'.c1 * c.c0) u.c1
  have hν : 0 ≤ ν := (canNormR_nonneg _).trans hm
  have hB : 0 ≤ B := (canNormR_nonneg _).trans he
  refine ⟨(canNormR_mul_le _ _).trans (mul_le_mul hm hm' (canNormR_nonneg _) hν),
    m * e₂ + e * m' + e * e₂ + ε,
    j₀ + (j₁a + j₁b + j₁) * S + j₂ * S ^ 2 + K + a₀ + a₁ * S
      + k * (phaseZ S c' - (Q : NegacyclicRing ℤ N) * k')
      + (phaseZ S c - (Q : NegacyclicRing ℤ N) * k) * k' + (Q : NegacyclicRing ℤ N) * k * k',
    ?_, ?_⟩
  · have t1 : canNormR (m * e₂) ≤ ν * B' :=
      (canNormR_mul_le _ _).trans (mul_le_mul hm he₂ (canNormR_nonneg _) hν)
    have t2 : canNormR (e * m') ≤ ν' * B := by
      refine (canNormR_mul_le _ _).trans ?_
      rw [mul_comm ν']; exact mul_le_mul he hm' (canNormR_nonneg _) hB
    have t3 : canNormR (e * e₂) ≤ B * B' :=
      (canNormR_mul_le _ _).trans (mul_le_mul he he₂ (canNormR_nonneg _) hB)
    have s1 := canNormR_add_le (m * e₂ + e * m' + e * e₂) ε
    have s2 := canNormR_add_le (m * e₂ + e * m') (e * e₂)
    have s3 := canNormR_add_le (m * e₂) (e * m')
    linarith
  · have I := fun {x y : NegacyclicRing ℤ N} (hxy : x = y) => congrArg ι hxy
    have e₀ := I ha₀; have e₁ := I ha₁; have f₀ := I hj₀; have f₁ := I hj₁
    have f₁a := I hj₁a; have f₁b := I hj₁b; have f₂ := I hj₂
    simp only [map_add, map_mul, map_natCast] at e₀ e₁ f₀ f₁ f₁a f₁b f₂
    simp only [phaseZ, map_add, map_mul] at hph hph' hu
    simp only [phaseZ, map_add, map_mul, map_natCast, map_pow, map_sub]
    linear_combination e₀ + ι S * e₁ + f₀ + ι S * f₁ + ι S * f₁a + ι S * f₁b + ι S ^ 2 * f₂ + hu
      + (ι (liftZ c'.c0) + ι (liftZ c'.c1) * ι S - (Q : NegacyclicRing ℝ N) * ι k') * hph
      + (m + e) * hph'

theorem multHybrid_eq {Q M : ℕ} (evk : Fin β → Ct M N) (c c' : Ct Q N) :
    multHybrid q p evk c c' = ⟨c.c0 * c'.c0 + (keySwitch q p evk (c.c1 * c'.c1)).c0,
      c.c1 * c'.c0 + c'.c1 * c.c0 + (keySwitch q p evk (c.c1 * c'.c1)).c1⟩ := rfl

/-- **Theorem** (homomorphic multiplication with generalized key switching, [HK20, App. A,
Theorem 2], worst case). With `evk_j = KSGen(s², s)` over `R_{P·Q}` and `‖e'_j‖^can ≤ B_e`,
`Mult_evk(c, c')` is a valid encryption of `m·m'` with noise `ν·B' + ν'·B + B·B' + B_ks`,
`B_ks = P⁻¹·Σ_j N·(α_j Q_j/2)·B_e + N·(k/2)·(1 + h)`. -/
theorem multHybrid_valid {Q P : ℕ} [Fact (1 < Q)] [Fact (1 < P * Q)]
    (hq : ∀ j i, 0 < q j i) (hcopq : ∀ j, Pairwise (Nat.Coprime on q j))
    (hQcop : Pairwise (Nat.Coprime on blockMod q)) (hQ : topMod q = Q)
    (hp : ∀ i, 0 < p i) (hcopp : Pairwise (Nat.Coprime on p)) (hP : ∏ i, p i = P)
    {S : NegacyclicRing ℤ N} {E : Fin β → NegacyclicRing ℤ N} {h Be : ℝ}
    (hS : canNorm S ≤ h) (hE : ∀ j, canNorm (E j) ≤ Be) (a : Fin β → Rq (P * Q) N)
    {c c' : Ct Q N} {m m' : NegacyclicRing ℝ N} {ν ν' B B' : ℝ}
    (hc : Valid S c m ν B) (hc' : Valid S c' m' ν' B') :
    Valid S (multHybrid q p (fun j => ksGen P (qHat (blockMod q) j)
          ((π (P * Q)) (S ^ 2)) ((π (P * Q)) S) (a j) ((π (P * Q)) (E j))) c c')
      (m * m') (ν * ν') (ν * B' + ν' * B + B * B'
        + ((P : ℝ)⁻¹ * ∑ j, N * (α j * (blockMod q j : ℝ) / 2) * Be + N * (k / 2) * (1 + h))) := by
  obtain ⟨ε, K, hu, hε⟩ := keySwitch_spec (q := q) (p := p) hq hcopq hQcop hQ hp hcopp hP
    (S₁ := S ^ 2) hS hE a (c.c1 * c'.c1)
  rw [show ι (S ^ 2) = ι S ^ 2 from map_pow _ _ _] at hu
  rw [multHybrid_eq]
  exact valid_tensor_relin hu hε hc hc'

end Spec

end FheSchemes.CKKS.Hybrid
