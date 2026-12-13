/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Chinese remaindering for a tuple of moduli

[CLT13, §1, footnote 5]: "We denote by `CRT_{p_0,…,p_{ℓ−1}}(a_0, …, a_{ℓ−1})` the unique integer
`u` smaller than `∏ p_i` such that `u mod p_i = a_i` for all `0 ⩽ i < ℓ`." (For a
non-negative representative `u ∈ [0, ∏ p_i)`.)

* `crt p a`: that integer (defined by its specification, `0` when the moduli are not pairwise
  coprime and positive);
* `crt_spec`: `0 ≤ crt p a < ∏ p_i` and `crt p a ≡ a_i (mod p_i)`;
* `modEq_prod_of_forall`, `crt_unique`: two integers congruent modulo every `p_i` are congruent modulo `∏ p_i`
  (uniqueness).
-/

namespace FheSchemes

open Finset Function

variable {ι : Type*} [Fintype ι]

/-- The moduli are positive and pairwise coprime. -/
def CRTModuli (p : ι → ℕ) : Prop := (∀ i, 0 < p i) ∧ Pairwise (Nat.Coprime on p)

lemma CRTModuli.prod_pos {p : ι → ℕ} (h : CRTModuli p) : 0 < ∏ i, p i :=
  Finset.prod_pos fun i _ => h.1 i

/-- Existence of the CRT representative. -/
theorem exists_crt {p : ι → ℕ} (h : CRTModuli p) (a : ι → ℤ) :
    ∃ u : ℤ, 0 ≤ u ∧ u < ∏ i, (p i : ℤ) ∧ ∀ i, u ≡ a i [ZMOD p i] := by
  classical
  let a' : ι → ℕ := fun i => (a i % (p i : ℤ)).toNat
  have hs : ∀ i ∈ (univ : Finset ι), p i ≠ 0 := fun i _ => (h.1 i).ne'
  have pp : Set.Pairwise (univ : Finset ι) (Nat.Coprime on p) := fun i _ j _ hij => h.2 hij
  let k := Nat.chineseRemainderOfFinset a' p univ hs pp
  refine ⟨((k : ℕ) : ℤ), by positivity, ?_, fun i => ?_⟩
  · have := Nat.chineseRemainderOfFinset_lt_prod a' p hs pp
    exact_mod_cast this
  · have hk := k.2 i (mem_univ i)
    have h1 : ((k : ℕ) : ℤ) ≡ (a' i : ℤ) [ZMOD p i] := (Int.natCast_modEq_iff).2 hk
    have hp : (0 : ℤ) < p i := by exact_mod_cast h.1 i
    have h2 : ((a' i : ℕ) : ℤ) = a i % (p i : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')
    rw [h2] at h1
    exact h1.trans (Int.mod_modEq _ _)

/-- **Definition** (`CRT_{p_0,…,p_{ℓ−1}}(a_0, …, a_{ℓ−1})`, [CLT13, §1, footnote 5]). -/
noncomputable def crt (p : ι → ℕ) (a : ι → ℤ) : ℤ :=
  open Classical in
  if h : ∃ u : ℤ, 0 ≤ u ∧ u < ∏ i, (p i : ℤ) ∧ ∀ i, u ≡ a i [ZMOD p i] then h.choose else 0

theorem crt_spec {p : ι → ℕ} (h : CRTModuli p) (a : ι → ℤ) :
    0 ≤ crt p a ∧ crt p a < ∏ i, (p i : ℤ) ∧ ∀ i, crt p a ≡ a i [ZMOD p i] := by
  have he := exists_crt h a
  unfold crt; rw [dite_cond_eq_true (eq_true he)]; exact he.choose_spec

lemma crt_modEq {p : ι → ℕ} (h : CRTModuli p) (a : ι → ℤ) (i : ι) :
    crt p a ≡ a i [ZMOD p i] := (crt_spec h a).2.2 i

/-- Uniqueness: integers congruent modulo every `p_i` are congruent modulo `∏ p_i`. -/
theorem modEq_prod_of_forall {p : ι → ℕ} (h : CRTModuli p) {u v : ℤ}
    (huv : ∀ i, u ≡ v [ZMOD p i]) : u ≡ v [ZMOD ∏ i, (p i : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => ?_) fun i _ => ?_
  · exact (Nat.isCoprime_iff_coprime).2 (h.2 hij)
  · exact Int.modEq_iff_dvd.1 (huv i)

/-- The CRT representative is the only one in `[0, ∏ p_i)`. -/
theorem crt_unique {p : ι → ℕ} (h : CRTModuli p) {a : ι → ℤ} {u : ℤ} (hu0 : 0 ≤ u)
    (hu1 : u < ∏ i, (p i : ℤ)) (hu : ∀ i, u ≡ a i [ZMOD p i]) : crt p a = u := by
  obtain ⟨c0, c1, hc⟩ := crt_spec h a
  have hm := modEq_prod_of_forall h fun i => (hc i).trans (hu i).symm
  unfold Int.ModEq at hm
  rwa [Int.emod_eq_of_lt c0 c1, Int.emod_eq_of_lt hu0 hu1] at hm

end FheSchemes
