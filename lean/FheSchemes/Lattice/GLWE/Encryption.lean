/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.GLWE.Defs
import FheSchemes.Lattice.PolyEncoding.Correctness
import FheSchemes.Common.InfNorm

/-!
# The basic GLWE-based encryption scheme `E` ([BGV12, §3.1])

[BGV12, §3.1], "Basic GLWE-Based Encryption Scheme", with `R = ℤ[x]/(x^d + 1)` (here `d = N`),
dimension `n` (here `k`) and plaintext space `R_t` (`t = 2` in the paper: "larger plaintext
spaces are certainly possible"):

* `E.SecretKeyGen`: `s = (1, s')` with `s' ← χ^n`. In the convention of `Lattice/GLWE/Defs`
  (ciphertext `(a, b)`, phase `b − ⟨a, s'⟩`) the secret is `s'`.
* `E.PublicKeyGen` (`publicKeyGen`): `A' ← R_q^{N×n}`, `e ← χ^N`, `b ← A's' + 2e`;
  `A = (b | −A')`, so `A·s = 2e`. We keep the rows `(a_i, b_i) = (A'_i, b_i)`.
* `E.Enc` (`enc`): `c ← m + Aᵀr` with `r ← R_2^N`, i.e. `(a, b) = (Σ_i r_i·A'_i, m + Σ_i r_i·b_i)`.
  `r_i ∈ R_2` is a polynomial with coefficients in `{0, 1}` (`binPoly`).
* `E.Dec` (`dec`): `[[⟨c, s⟩]_q]_t`.

"Correctness is easy to see": `phase_enc` (`⟨c, s⟩ = m + t·Σ_i r_i e_i`) and `dec_enc`
(decryption is correct when `‖e_i‖_∞ ≤ B` and `2t·(N_pk·N·B) + t < q`, `N_pk` the number of
public-key rows). The LWE case `N = 1` is the scheme of `Lattice/LWE/PublicKey` on the base
branch (other thread); the RLWE case is `k = 1`.
-/

namespace FheSchemes.GLWE

open NegacyclicRing Rq Finset RLWE

variable {k q N m : ℕ} [NeZero N]

/-- **Definition** (public key `A = (b | −A')`, stored as its rows `(A'_i, b_i)`). -/
structure PublicKey (k m q N : ℕ) where
  /-- the rows `A'_i ∈ R_q^k` -/
  a : Fin m → Fin k → Rq q N
  /-- the column `b = A's' + t·e` -/
  b : Fin m → Rq q N

/-- **Algorithm** (`E.PublicKeyGen`, [BGV12, §3.1]). `b_i = ⟨A'_i, s'⟩ + t·e_i`. -/
noncomputable def publicKeyGen (t : ℕ) (s : Secret k q N) (a : Fin m → Fin k → Rq q N)
    (e : Fin m → Fin N → ℤ) : PublicKey k m q N :=
  ⟨a, fun i => a i ⬝ᵥ s + (t : Rq q N) * ofIntCoeffs (e i)⟩

/-- **Definition** (an element of `R_2`, coefficients in `{0, 1}`, as an element of `R_q`). -/
noncomputable def binPoly (r : Fin N → Bool) : Rq q N :=
  ofCoeffs fun i => if r i then 1 else 0

/-- **Algorithm** (`E.Enc`, [BGV12, §3.1]). `c = m + Aᵀr`, `r ∈ R_2^m`. -/
noncomputable def enc (t : ℕ) (pk : PublicKey k m q N) (msg : Rq t N) (r : Fin m → Fin N → Bool) :
    Ciphertext k q N :=
  ⟨∑ i, binPoly (q := q) (r i) • pk.a i, liftCentered q msg + ∑ i, binPoly (r i) * pk.b i⟩

/-- **Algorithm** (`E.Dec`, [BGV12, §3.1]). `[[⟨c, s⟩]_q]_t`. -/
noncomputable def dec (t : ℕ) (s : Secret k q N) (c : Ciphertext k q N) : Rq t N :=
  decodeLSBPoly t (phase s c)

/-- **Theorem** ([BGV12, §3.1], "correctness is easy to see"). `⟨c, s⟩ = m + t·Σ_i r_i e_i`. -/
theorem phase_enc (t : ℕ) (s : Secret k q N) (a : Fin m → Fin k → Rq q N)
    (e : Fin m → Fin N → ℤ) (msg : Rq t N) (r : Fin m → Fin N → Bool) :
    phase s (enc t (publicKeyGen t s a e) msg r)
      = liftCentered q msg + (t : Rq q N) * ∑ i, binPoly (q := q) (r i) * ofIntCoeffs (e i) := by
  simp only [phase, enc, publicKeyGen, sum_dotProduct, smul_dotProduct, smul_eq_mul, mul_add,
    sum_add_distrib, mul_sum]
  have h : ∀ L X Y : Rq q N, L + (X + Y) - X = L + Y := fun L X Y => by ring
  rw [h]
  exact congrArg _ (sum_congr rfl fun i _ => by ring)

lemma infNorm_binPoly_le [NeZero q] [Fact (1 < q)] (r : Fin N → Bool) : infNorm (binPoly (q := q) r) ≤ 1 :=
  infNorm_le_of_coeff (fun i => if r i then 1 else 0)
    (fun i => by rw [binPoly, coeff_ofCoeffs]; split_ifs <;> simp)
    (fun i => by split_ifs <;> simp)

lemma infNorm_ofIntCoeffs_le [NeZero q] [Fact (1 < q)] {B : ℕ} (e : Fin N → ℤ) (he : ∀ j, (e j).natAbs ≤ B) :
    infNorm (ofIntCoeffs (q := q) e) ≤ B :=
  infNorm_le_of_coeff e (fun i => by rw [RLWE.ofIntCoeffs, coeff_ofCoeffs]) he

/-- **Theorem** (correctness of `E`, [BGV12, §3.1]). If every error coefficient satisfies
`|e_{i,j}| ≤ B` and `2t·(m·N·B) + t < q`, then `E.Dec(s, E.Enc(pk, msg)) = msg`. -/
theorem dec_enc [Fact (1 < q)] (t : ℕ) [NeZero t] [Fact (1 < t)] (s : Secret k q N) (a : Fin m → Fin k → Rq q N)
    (e : Fin m → Fin N → ℤ) {B : ℕ} (he : ∀ i j, (e i j).natAbs ≤ B)
    (hq : 2 * t * (m * (N * B)) + t < q) (msg : Rq t N) (r : Fin m → Fin N → Bool) :
    dec t s (enc t (publicKeyGen t s a e) msg r) = msg := by
  have : NeZero q := ⟨by have := (Fact.out : 1 < q); omega⟩
  rw [dec, phase_enc]
  refine decodeLSBPoly_liftCentered_add msg _ (lt_of_le_of_lt ?_ hq)
  have hsum : infNorm (∑ i, binPoly (q := q) (r i) * ofIntCoeffs (e i)) ≤ m * (N * B) := by
    have hterm : ∀ i, infNorm (binPoly (q := q) (r i) * ofIntCoeffs (e i)) ≤ N * B := fun i =>
      (expansionBound_N _ _).trans (by
        have h1 := infNorm_binPoly_le (q := q) (r i)
        have h2 := infNorm_ofIntCoeffs_le (q := q) (e i) (he i)
        calc N * infNorm (binPoly (q := q) (r i)) * infNorm (ofIntCoeffs (q := q) (e i))
            ≤ N * 1 * B := by gcongr
          _ = N * B := by ring)
    calc infNorm (∑ i, binPoly (q := q) (r i) * ofIntCoeffs (e i))
        ≤ ∑ i, infNorm (binPoly (q := q) (r i) * ofIntCoeffs (e i)) :=
          Finset.le_sum_of_subadditive _ infNorm_zero.le infNorm_add_le _ _
      _ ≤ ∑ _i : Fin m, N * B := sum_le_sum fun i _ => hterm i
      _ = m * (N * B) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  gcongr

end FheSchemes.GLWE
