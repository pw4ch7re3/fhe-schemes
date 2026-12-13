/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CS15.Algorithms
import Mathlib.Data.Fin.VecNotation

/-!
# Why Theorem 3 is not reduced to `AGCD_{X,φ}(D)` ([CS15, §3.3])

`theorem_3` (`Security/Theorem3`) keeps the first step of the paper's proof — genuine public
keys are indistinguishable from keys built the same way from uniform samples — as an
assumption (`relAdv`). This file records, as theorems, why the two natural ways of deriving it
from [CS15, Definition 1] do not go through for the scheme as specified.

1. **Decision route.** A distinguisher for `AGCD_{X,φ}(D)` receives samples but not `p`; to
   turn them into a public key it must perform the relabeling "`x_1` has an odd `⌊x_1/p⌉`",
   which depends on `p`. `keyGen_depends_on_p`: the same coins give different public keys
   (different `x_1`) for `p = 1` and `p = 3`. A reduction that guesses the position of `x_1`
   gets the genuine key distribution only when its guess is right, and an adversary that is
   not efficient can recognize the wrong guesses and cancel its advantage there.
2. **Search route** ([DGHV10, §4.1]: learn `[q_p(z)]_2` with the IND-CPA adversary and run
   binary GCD). The query for a sample `z` would be `c = [⌊z/2⌉ + Σ_{i∈S} x_i + ⌊x_1/2⌉·m]_{x_0}`,
   an "encryption" of `[q_p(z)]_2 ⊕ m`. DGHV's Encrypt adds fresh noise `2r` that drowns the
   extra noise of `z` ([DGHV10, Lemma 4.3]); AHE.Enc adds none. `query_disjoint_enc`: for
   the noise distribution `φ` uniform on even integers in `(−4, 4)` (a distribution over `ℤ`,
   as Definition 1 allows), `p = 7`, the key `x_0 = 70 = 10·7`, `x_1 = 23 = 3·7 + 2`,
   `x_2 = 26 = 4·7 − 2` (a KeyGen output, `keyGen_example`) and the sample `z = 37 = 5·7 + 2`,
   no query ciphertext equals any AHE ciphertext: the two distributions are at statistical
   distance `1`, so an unbounded adversary answers the queries arbitrarily.
-/

namespace FheSchemes.CS15

open scoped Classical

/-- KeyGen on coins whose first coin is the largest and whose first odd `⌊y_i/p⌉` (among the
other coins `y`) is at position `f`. -/
lemma keyGen_eq_of {τ : ℕ} [NeZero τ] (p : ℕ) (xs : Fin (τ + 1) → ℤ) (h0 : ∀ j, xs j ≤ xs 0)
    (f : Fin τ) (hf : Odd (round ((xs f.succ : ℚ) / p)))
    (hlt : ∀ j < f, ¬ Odd (round ((xs j.succ : ℚ) / p))) :
    keyGen p xs = some ⟨xs 0, fun j => xs (Equiv.swap 0 f j).succ⟩ := by
  have htop : topIdx xs = 0 := by
    unfold topIdx
    rw [Fin.find_eq_iff]
    exact ⟨h0, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
  unfold keyGen keyOf
  simp only [htop, Fin.succAbove_zero]
  have hex : ∃ i : Fin τ, Odd (round ((xs i.succ : ℚ) / p)) := ⟨f, hf⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hfind : Fin.find (fun i : Fin τ => Odd (round ((xs i.succ : ℚ) / p))) hex = f := by
    rw [Fin.find_eq_iff]; exact ⟨hf, hlt⟩
  rw [hfind]

/-- **The relabeling depends on `p`**: the coins `(5, 1, 2)` give `x_1 = 1` for `p = 1` and
`x_1 = 2` for `p = 3`. -/
theorem keyGen_depends_on_p :
    keyGen 1 ![5, 1, 2] = some ⟨5, ![1, 2]⟩ ∧ keyGen 3 ![5, 1, 2] = some ⟨5, ![2, 1]⟩ := by
  constructor
  · rw [keyGen_eq_of 1 ![5, 1, 2] (by decide) 0 (by norm_num [round_eq, Int.floor_eq_iff])
      (fun j hj => absurd hj (Fin.not_lt_zero j))]
    congr; funext j; fin_cases j <;> rfl
  · rw [keyGen_eq_of 3 ![5, 1, 2] (by decide) 1 ?_ ?_]
    · congr; funext j; fin_cases j <;> rfl
    · norm_num
    · intro j hj
      have hj0 : j = 0 := by fin_cases j <;> simp_all
      subst hj0
      norm_num

/-- The public key of the example: `x_0 = 10·7`, `x_1 = 3·7 + 2`, `x_2 = 4·7 − 2`. -/
def pkEx : PublicKey 2 := ⟨70, ![23, 26]⟩

/-- `pkEx` is output by KeyGen with `p = 7` on the coins `(70, 23, 26)`, all of the form
`q·7 + r` with `r ∈ {−2, 0, 2}`. -/
theorem keyGen_example : keyGen 7 ![70, 23, 26] = some pkEx := by
  rw [keyGen_eq_of 7 ![70, 23, 26] (by decide) 0 ?_ (fun j hj => absurd hj (Fin.not_lt_zero j))]
  · unfold pkEx; congr; funext j; fin_cases j <;> rfl
  · norm_num

lemma round_23 : round (((23 : ℤ) : ℚ) / 2) = 12 := by rw [round_eq, Int.floor_eq_iff]; norm_num

lemma round_37 : round (((37 : ℤ) : ℚ) / 2) = 19 := by rw [round_eq, Int.floor_eq_iff]; norm_num

/-- The Learn-LSB-style query for `z` with coins `S`, `m`. -/
noncomputable def query (pk : PublicKey 2) (z : ℤ) (m : ZMod 2) (S : Finset (Fin 2)) : ℤ :=
  centered (((round ((z : ℚ) / 2) + ∑ i ∈ S, pk.x i + round ((pk.x1 : ℚ) / 2) * (m.val : ℤ) : ℤ))
    : ZMod pk.x0.toNat)

/-- **The queries miss every ciphertext**: for `z = 37 = 5·7 + 2`, no query equals any AHE
encryption under `pkEx`. -/
theorem query_disjoint_enc (m m' : ZMod 2) (S S' : Finset (Fin 2)) :
    enc pkEx m S ≠ query pkEx 37 m' S' := by
  unfold enc query PublicKey.x1
  have h1 : (pkEx.x 0 : ℚ) = ((23 : ℤ) : ℚ) := rfl
  have h2 : ((37 : ℤ) : ℚ) = ((37 : ℤ) : ℚ) := rfl
  rw [h1, show ((37 : ℤ) : ℚ) / 2 = (((37 : ℤ) : ℚ) / 2) from rfl, round_23]
  rw [show (((37 : ℤ) : ℚ) / 2) = ((37 : ℚ) / 2) by norm_num] at *
  have h37 : round ((37 : ℚ) / 2) = 19 := by rw [round_eq, Int.floor_eq_iff]; norm_num
  rw [h37]
  change centered ((((∑ i ∈ S, (![23, 26] : Fin 2 → ℤ) i) + 12 * (m.val : ℤ) : ℤ)) : ZMod 70)
    ≠ centered (((19 + ∑ i ∈ S', (![23, 26] : Fin 2 → ℤ) i + 12 * (m'.val : ℤ) : ℤ)) : ZMod 70)
  revert m m' S S'
  decide

end FheSchemes.CS15
