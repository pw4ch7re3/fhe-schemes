/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.GradeSchoolAddition
import FheSchemes.Common.EvalBound

/-!
# Size bounds for the grade-school addition circuit ([CMNT11, §5.2])

Over `ℤ`, the grade-school addition of `Common/GradeSchoolAddition` is an arithmetic circuit,
and [CMNT11, Remark 3.3] needs a bound `|f(x)| ≤ L·B^d` on it. We carry such bounds
(`MvPoly.EvalBound`) through the algorithm:

* `evalBound_esymm_multiset`: `e_k` of `m` inputs bounded by `(L, D)` is bounded by
  `(C(m, k)·L^k, k·D)`.
* `length_state_le`: before column `c` is processed, every column holds at most `c` carries.
* `evalBound_state`: if every bit `a_{k,c}` is bounded by `(1, e)`, every entry of column `c`
  is bounded by `((Θ+c)^{2^{c+1}−2}, 2^c·e)`.
* `evalBound_out`: the result bit of column `c` is bounded by `((Θ+c)^{2^{c+1}−1}, 2^c·e)`.
-/

namespace FheSchemes.GradeSchool

open MvPolynomial FheSchemes.MvPoly

variable {σ : Type*} {Θ : ℕ}

lemma evalBound_zero {L : ℝ} (hL : 0 ≤ L) (d : ℕ) : EvalBound (0 : MvPolynomial σ ℤ) L d :=
  fun B hB _ _ => by simpa using mul_nonneg hL (pow_nonneg (by linarith) d)

lemma evalBound_one : EvalBound (1 : MvPolynomial σ ℤ) 1 0 := by
  simpa using evalBound_C (σ := σ) 1

/-- `e_k` of `m` inputs each bounded by `(L, D)` is bounded by `(C(m, k)·L^k, k·D)`. -/
theorem evalBound_esymm_multiset {L : ℝ} {D : ℕ} :
    ∀ (s : Multiset (MvPolynomial σ ℤ)), (∀ x ∈ s, EvalBound x L D) → ∀ k,
      EvalBound (s.esymm k) ((s.card.choose k : ℝ) * L ^ k) (k * D) := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro _ k
    cases k with
    | zero => simpa using evalBound_one (σ := σ)
    | succ k =>
      rw [Multiset.esymm_of_card_lt (by simp)]
      simpa using evalBound_zero (σ := σ) (le_refl (0 : ℝ)) ((k + 1) * D)
  | cons a s ih =>
    intro h k
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    cases k with
    | zero => simpa using evalBound_one (σ := σ)
    | succ k =>
      have he : (a ::ₘ s).esymm (k + 1) = a * s.esymm k + s.esymm (k + 1) := by
        simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add,
          Multiset.sum_add, Multiset.map_map, Function.comp_def, Multiset.prod_cons,
          Multiset.sum_map_mul_left]
        ring
      rw [he]
      have := (ha.mul (hs k)).add (hs (k + 1))
      refine this.mono (le_of_eq ?_) (by rw [show D + k * D = (k + 1) * D by ring, max_self])
      rw [Multiset.card_cons, Nat.choose_succ_succ', Nat.cast_add]
      ring

variable {R : Type*} [CommRing R]

/-- Before column `c` is processed, every column holds at most `c` carries. -/
lemma length_state_le (a : Fin Θ → ℕ → R) : ∀ c c'', (state a c c'').length ≤ c
  | 0, _ => by simp [state]
  | c + 1, c'' => by
    have := length_state_le a c c''
    simp only [state, push]
    split_ifs <;> simp <;> omega

/-- The entry bound of column `c`: `(Θ + c)^{2^{c+1} − 2}`. -/
noncomputable def entryL (Θ c : ℕ) : ℝ := ((Θ + c : ℕ) : ℝ) ^ (2 ^ (c + 1) - 2)

lemma one_le_entryL (hΘ : 1 ≤ Θ) (c : ℕ) : 1 ≤ entryL Θ c :=
  one_le_pow₀ (by exact_mod_cast (show 1 ≤ Θ + c by omega))

lemma exp_le (c j : ℕ) (hj : 1 ≤ j) :
    2 ^ j * (2 ^ (c + 1) - 1) ≤ 2 ^ (c + j + 1) - 2 := by
  have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  have h2 : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have e : 2 ^ (c + j + 1) = 2 ^ j * (2 * 2 ^ c) := by ring
  rw [e, pow_succ, Nat.mul_sub, mul_one]
  have : 2 ^ j * (2 ^ c * 2) = 2 ^ j * (2 * 2 ^ c) := by ring
  omega

lemma exp_eq (c j : ℕ) :
    2 ^ j + (2 ^ (c + 1) - 2) * 2 ^ j = 2 ^ j * (2 ^ (c + 1) - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ (c + 1) = m + 2 :=
    ⟨2 ^ (c + 1) - 2, by have : 2 ≤ 2 ^ (c + 1) := by
                           calc 2 = 2 ^ 1 := rfl
                             _ ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
                         omega⟩
  rw [hm, Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
  ring

lemma choose_bound {m k N : ℕ} (h : m ≤ N) : ((m.choose k : ℕ) : ℝ) ≤ (N : ℝ) ^ k := by
  have : m.choose k ≤ N ^ k := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left h _)
  exact_mod_cast this

/-- The bound of `e_k` of column `c`, if every entry is bounded by `(entryL Θ c, 2^c·e)` and
there are at most `c` carries: `((Θ + c)^k·entryL Θ c^k, k·2^c·e)`. -/
lemma evalBound_W (e : ℕ) (a : Fin Θ → ℕ → MvPolynomial σ ℤ)
    (P : ℕ → List (MvPolynomial σ ℤ)) (c j : ℕ) (hlen : (P c).length ≤ c)
    (h : ∀ x ∈ entries a P c, EvalBound x (entryL Θ c) (2 ^ c * e)) :
    EvalBound (W a P c j) (((Θ + c : ℕ) : ℝ) ^ 2 ^ j * entryL Θ c ^ 2 ^ j)
      (2 ^ j * (2 ^ c * e)) := by
  have hb := evalBound_esymm_multiset (entries a P c : Multiset (MvPolynomial σ ℤ))
    (fun x hx => h x hx) (2 ^ j)
  have hcard : (entries a P c : Multiset (MvPolynomial σ ℤ)).card ≤ Θ + c := by
    simp only [entries, Multiset.coe_card, List.length_append, List.length_ofFn]; omega
  refine hb.mono ?_ le_rfl
  have h0 : 0 ≤ entryL Θ c ^ 2 ^ j := pow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _
  exact mul_le_mul_of_nonneg_right (choose_bound hcard) h0

/-- The carry `W_j` (`j ≥ 1`) of column `c` fits the entry bound of column `c + j`. -/
lemma evalBound_W_carry (hΘ : 1 ≤ Θ) (e : ℕ) (a : Fin Θ → ℕ → MvPolynomial σ ℤ)
    (P : ℕ → List (MvPolynomial σ ℤ)) (c j : ℕ) (hj : 1 ≤ j) (hlen : (P c).length ≤ c)
    (h : ∀ x ∈ entries a P c, EvalBound x (entryL Θ c) (2 ^ c * e)) :
    EvalBound (W a P c j) (entryL Θ (c + j)) (2 ^ (c + j) * e) := by
  refine (evalBound_W e a P c j hlen h).mono ?_ (le_of_eq (by rw [pow_add]; ring))
  have hb1 : (1 : ℝ) ≤ ((Θ + c : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ Θ + c by omega)
  rw [entryL, entryL, ← pow_mul, ← pow_add, exp_eq]
  calc ((Θ + c : ℕ) : ℝ) ^ (2 ^ j * (2 ^ (c + 1) - 1))
      ≤ ((Θ + c : ℕ) : ℝ) ^ (2 ^ (c + j + 1) - 2) := pow_le_pow_right₀ hb1 (exp_le c j hj)
    _ ≤ ((Θ + (c + j) : ℕ) : ℝ) ^ (2 ^ (c + j + 1) - 2) := by
        gcongr; omega

variable {e : ℕ} (a : Fin Θ → ℕ → MvPolynomial σ ℤ)

/-- Every pending carry of column `c''` (with `c ≤ c''`) fits the entry bound of `c''`. -/
theorem evalBound_state (hΘ : 1 ≤ Θ) (ha : ∀ k c, EvalBound (a k c) 1 e) :
    ∀ c c'', c ≤ c'' → ∀ x ∈ state a c c'', EvalBound x (entryL Θ c'') (2 ^ c'' * e)
  | 0, _, _, x, hx => by simp [state] at hx
  | c + 1, c'', hc, x, hx => by
    have hprev := evalBound_state hΘ ha c
    simp only [state, push, show c < c'' by omega, ↓reduceIte, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hprev c'' (by omega) x hx
    · have hent : ∀ y ∈ entries a (state a c) c, EvalBound y (entryL Θ c) (2 ^ c * e) := by
        intro y hy
        simp only [entries, List.mem_append, List.mem_ofFn] at hy
        rcases hy with ⟨k, rfl⟩ | hy
        · exact (ha k c).mono (one_le_entryL hΘ c)
            (Nat.le_mul_of_pos_left e (Nat.two_pow_pos c))
        · exact hprev c le_rfl y hy
      have := evalBound_W_carry hΘ e a (state a c) c (c'' - c) (by omega)
        (length_state_le a c c) hent
      rwa [show c + (c'' - c) = c'' by omega] at this

/-- **The result bit of column `c`** is bounded by `((Θ + c)^{2^{c+1} − 1}, 2^c·e)`. -/
theorem evalBound_out (hΘ : 1 ≤ Θ) (ha : ∀ k c, EvalBound (a k c) 1 e) (c : ℕ) :
    EvalBound (out a c) (((Θ + c : ℕ) : ℝ) ^ (2 ^ (c + 1) - 1)) (2 ^ c * e) := by
  have hent : ∀ y ∈ entries a (state a c) c, EvalBound y (entryL Θ c) (2 ^ c * e) := by
    intro y hy
    simp only [entries, List.mem_append, List.mem_ofFn] at hy
    rcases hy with ⟨k, rfl⟩ | hy
    · exact (ha k c).mono (one_le_entryL hΘ c) (Nat.le_mul_of_pos_left e (Nat.two_pow_pos c))
    · exact evalBound_state a hΘ ha c c le_rfl y hy
  refine (evalBound_W e a (state a c) c 0 (length_state_le a c c) hent).mono
    (le_of_eq ?_) (by simp)
  have : 2 ≤ 2 ^ (c + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [entryL, pow_zero, pow_one, pow_one, ← pow_succ']
  congr 1
  omega

end FheSchemes.GradeSchool
