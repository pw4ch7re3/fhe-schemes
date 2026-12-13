/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.HammingWeightBits

/-!
# Grade-school addition of `Θ` bit vectors via Hamming weights ([CMNT11, §5.2])

[CMNT11, §5.2, proof of Theorem 5.1]: the bits of the `a_k` are arranged in `Θ` rows and
`n + 1` columns. "Adding all `Θ` bits from [the rightmost] column produces a bit of result and
a certain number of bits of carry. […] this amounts to computing the rightmost bits
`W_0, W_1, …, W_n` of the Hamming weight `W^{(−n)}` of column `−n` […]. Now, push carry bit `W_1`
to column `−n + 1`, carry bit `W_2` to column `−n + 2` and so on. We can then continue the
grade-school addition process from column `−n + 1` […] including the possible carry bit[s]."

**Lemma 5.2** ([CMNT11], = [DGHV10, Lemma 6.3]): bit `W_j` of the Hamming weight is the
elementary symmetric polynomial `e_{2^j}` (`Common/HammingWeightBits`); `lemma_5_2` restates it
for lists of bits (`esymm_two_pow_val`).

Here columns are numbered `c = 0, 1, …` from the right (`c = 0` is the paper's column `−n`):
* `W a P c j = e_{2^j}(column c)`, the column being the bits `a_k c` and the carries `P c`;
* `push`: carry `W_j` of column `c` goes to column `c + j`; `state c` holds the carries after
  columns `< c`; `out c = W_0` of column `c`.
* `out_val`: over `ZMod 2`, `Σ_{c ≤ n} 2^c·out_c ≡ Σ_k Σ_{c ≤ n} 2^c·a_{k,c} (mod 2^{n+1})`.
* `totalDegree_out_le`: for polynomial inputs of degree `≤ 1`, every carry into column `c` and
  `out c` have degree `≤ 2^c`; so the `n+1` output bits have degree `≤ 2^n`, as the paper states
  ("the degree of `Q` as a polynomial in the bits of the `a_i`'s is `2^n`"). The invariant
  used is `deg W_j^{(c)} ≤ 2^{c+j}` (the paper states the sharper-looking `2^j + 2^{c+1} − 3`
  for `c ≥ 1` without proof; only the `2^n` conclusion is used).
* `map_out`: the algorithm commutes with ring homomorphisms (evaluation of the polynomials).
-/

namespace FheSchemes.GradeSchool

open Finset

variable {R : Type*} [CommRing R] {Θ : ℕ}

/-- The entries of column `c`: the bits `a_k c` and the carries `P c`. -/
def entries (a : Fin Θ → ℕ → R) (P : ℕ → List R) (c : ℕ) : List R :=
  List.ofFn (fun k => a k c) ++ P c

/-- `W_j` of column `c`: `e_{2^j}` of its entries (Lemma 5.2). -/
def W (a : Fin Θ → ℕ → R) (P : ℕ → List R) (c j : ℕ) : R :=
  ((entries a P c : List R) : Multiset R).esymm (2 ^ j)

/-- Push the carries `W_j` of column `c` to the columns `c + j`, `j ≥ 1`. -/
def push (a : Fin Θ → ℕ → R) (c : ℕ) (P : ℕ → List R) : ℕ → List R := fun c'' =>
  if c < c'' then P c'' ++ [W a P c (c'' - c)] else P c''

/-- **Algorithm** ([CMNT11, §5.2]): the carries pending after processing columns `< c`. -/
def state (a : Fin Θ → ℕ → R) : ℕ → ℕ → List R
  | 0 => fun _ => []
  | c + 1 => push a c (state a c)

/-- The result bit of column `c`. -/
def out (a : Fin Θ → ℕ → R) (c : ℕ) : R := W a (state a c) c 0

/-! ### Commuting with ring homomorphisms -/

lemma map_esymm {S : Type*} [CommRing S] (φ : R →+* S) (s : Multiset R) (k : ℕ) :
    φ (s.esymm k) = (s.map φ).esymm k := by
  simp only [Multiset.esymm, map_multiset_sum, Multiset.map_map, Function.comp_def,
    map_multiset_prod, Multiset.powersetCard_map]

lemma map_state {S : Type*} [CommRing S] (φ : R →+* S) (a : Fin Θ → ℕ → R) :
    ∀ c c'', (state a c c'').map φ = state (fun k c => φ (a k c)) c c''
  | 0, _ => rfl
  | c + 1, c'' => by
    simp only [state, push]
    split_ifs
    · rw [List.map_append, map_state φ a c c'', List.map_singleton, W, W, map_esymm,
        entries, entries, Multiset.map_coe, List.map_append, List.map_ofFn, map_state φ a c c]
      rfl
    · exact map_state φ a c c''

/-- The algorithm commutes with ring homomorphisms. -/
theorem map_out {S : Type*} [CommRing S] (φ : R →+* S) (a : Fin Θ → ℕ → R) (c : ℕ) :
    φ (out a c) = out (fun k c => φ (a k c)) c := by
  rw [out, out, W, W, map_esymm, entries, entries, Multiset.map_coe, List.map_append,
    List.map_ofFn, map_state φ a c c]
  rfl

/-! ### Lemma 5.2 over `ZMod 2` -/

lemma esymm_zmod2 (s : Multiset (ZMod 2)) : ∀ k, s.esymm k = ((s.count 1).choose k : ZMod 2) := by
  induction s using Multiset.induction_on with
  | empty =>
    intro k
    cases k with
    | zero => simp [Multiset.esymm, Multiset.powersetCard_zero_left]
    | succ k =>
      rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simp)]
      simp
  | cons x s ih =>
    intro k
    cases k with
    | zero => simp [Multiset.esymm, Multiset.powersetCard_zero_left]
    | succ k =>
      rw [HammingWeight.multiset_esymm_cons, ih, ih]
      rcases (show x = 0 ∨ x = 1 by fin_cases x; exact Or.inl rfl; exact Or.inr rfl) with rfl | rfl
      · simp
      · rw [Multiset.count_cons_self, Nat.choose_succ_succ']
        push_cast; ring

/-- **Lemma 5.2** ([CMNT11], = [DGHV10, Lemma 6.3]): for a list of bits with Hamming weight
`W`, `e_{2^j}` is the bit `W_j = ⌊W/2^j⌋ mod 2`. -/
theorem lemma_5_2 (l : List (ZMod 2)) (j : ℕ) :
    ((l : Multiset (ZMod 2)).esymm (2 ^ j)).val = l.count 1 / 2 ^ j % 2 := by
  rw [esymm_zmod2, Multiset.coe_count, ZMod.val_natCast, HammingWeight.choose_two_pow_mod_two]

/-! ### Correctness over `ZMod 2` -/

lemma count_one_singleton (x : ZMod 2) : [x].count 1 = x.val := by
  fin_cases x <;> rfl

lemma count_one_cons (x : ZMod 2) (l : List (ZMod 2)) : (x :: l).count 1 = x.val + l.count 1 := by
  rw [List.count_cons]
  rcases (show x = 0 ∨ x = 1 by fin_cases x; exact Or.inl rfl; exact Or.inr rfl) with rfl | rfl
  · simp
  · simp [ZMod.val_one]; ring

lemma count_one_ofFn {n : ℕ} (f : Fin n → ZMod 2) :
    (List.ofFn f).count 1 = ∑ k, (f k).val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, count_one_cons, ih, Fin.sum_univ_succ]

/-- Binary digits: `Σ_{j ≤ m} 2^j·(H/2^j mod 2) = H mod 2^{m+1}`. -/
lemma sum_digits (z : ℕ) : ∀ m, ∑ k ∈ range (m + 1), z / 2 ^ k % 2 * 2 ^ k = z % 2 ^ (m + 1)
  | 0 => by simp
  | m + 1 => by
    rw [sum_range_succ, sum_digits z m, pow_succ 2 (m + 1), Nat.mod_mul, add_comm]
    ring_nf

/-- The invariant of the column loop, modulo `2^{n+1}`. -/
lemma invariant (a : Fin Θ → ℕ → ZMod 2) (n : ℕ) : ∀ c, c ≤ n + 1 →
    (∑ c' ∈ range c, 2 ^ c' * ((out a c').val : ℤ) +
      ∑ c'' ∈ Ico c (n + 1), 2 ^ c'' * (((state a c c'').count 1 : ℕ) : ℤ)) ≡
    ∑ c' ∈ range c, 2 ^ c' * (∑ k, ((a k c').val : ℤ)) [ZMOD 2 ^ (n + 1)]
  | 0, _ => by simp [state]
  | c + 1, hc => by
    have ih := invariant a n c (by omega)
    set P := state a c
    set H := (entries a P c).count 1
    have hH : H = ∑ k, (a k c).val + (P c).count 1 := by
      simp only [H, entries, List.count_append, count_one_ofFn]
    have hW : ∀ j, (W a P c j).val = H / 2 ^ j % 2 := fun j => lemma_5_2 _ j
    have hout : (out a c).val = H % 2 := by rw [out, hW]; simp
    -- the new pending counts
    have hst : ∀ c'' ∈ Ico (c + 1) (n + 1), ((state a (c + 1) c'').count 1 : ℤ) =
        (P c'').count 1 + (H / 2 ^ (c'' - c) % 2 : ℕ) := by
      intro c'' hc''
      rw [mem_Ico] at hc''
      simp only [state, push, show c < c'' by omega, ↓reduceIte, List.count_append,
        count_one_singleton]
      rw [hW]; push_cast; rfl
    have hcn : c ≤ n := by omega
    -- the binary digits of `H`
    have hdig : H % 2 + ∑ k ∈ range (n - c), H / 2 ^ (k + 1) % 2 * 2 ^ (k + 1) =
        H % 2 ^ (n - c + 1) := by
      rw [← sum_digits H (n - c), sum_range_succ', pow_zero, Nat.div_one, mul_one, add_comm]
    have hd : ∑ c'' ∈ Ico (c + 1) (n + 1), (2 : ℤ) ^ c'' * ((H / 2 ^ (c'' - c) % 2 : ℕ) : ℤ) =
        2 ^ c * ∑ k ∈ range (n - c), ((H / 2 ^ (k + 1) % 2 * 2 ^ (k + 1) : ℕ) : ℤ) := by
      rw [sum_Ico_eq_sum_range, mul_sum, show n + 1 - (c + 1) = n - c by omega]
      refine sum_congr rfl fun k _ => ?_
      rw [show c + 1 + k - c = k + 1 by omega, show c + 1 + k = c + (k + 1) by ring, pow_add]
      push_cast; ring
    have hmod : (2 : ℤ) ^ c * ((H % 2 ^ (n - c + 1) : ℕ) : ℤ) ≡ 2 ^ c * (H : ℤ)
        [ZMOD 2 ^ (n + 1)] := by
      have e : (2 : ℤ) ^ (n + 1) = 2 ^ c * 2 ^ (n - c + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [e]
      refine Int.ModEq.mul_left' ?_
      push_cast
      exact Int.emod_emod_of_dvd _ (dvd_refl _)
    have hsplit : ∑ c'' ∈ Ico c (n + 1), (2 : ℤ) ^ c'' * (((P c'').count 1 : ℕ) : ℤ) =
        2 ^ c * ((P c).count 1 : ℤ) +
          ∑ c'' ∈ Ico (c + 1) (n + 1), 2 ^ c'' * (((P c'').count 1 : ℕ) : ℤ) :=
      sum_eq_sum_Ico_succ_bot (by omega) _
    rw [hsplit, ← add_assoc] at ih
    have hnew : ∑ c'' ∈ Ico (c + 1) (n + 1), (2 : ℤ) ^ c'' * (((state a (c + 1) c'').count 1 : ℕ) : ℤ) =
        ∑ c'' ∈ Ico (c + 1) (n + 1), 2 ^ c'' * (((P c'').count 1 : ℕ) : ℤ) +
          ∑ c'' ∈ Ico (c + 1) (n + 1), (2 : ℤ) ^ c'' * ((H / 2 ^ (c'' - c) % 2 : ℕ) : ℤ) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun c'' h => by rw [hst c'' h]; ring
    rw [hnew, sum_range_succ (fun c' => (2 : ℤ) ^ c' * ((out a c').val : ℤ)),
      sum_range_succ (fun c' => (2 : ℤ) ^ c' * ∑ k, ((a k c').val : ℤ)), hout, hd]
    have hH' : ((H : ℕ) : ℤ) = ∑ k, ((a k c).val : ℤ) + ((P c).count 1 : ℤ) := by
      rw [hH]; push_cast; ring
    have key := (Int.ModEq.add_left (2 ^ c * ((P c).count 1 : ℤ)) hmod).symm
    have hcast : ((H % 2 ^ (n - c + 1) : ℕ) : ℤ) =
        ((H % 2 : ℕ) : ℤ) + ∑ k ∈ range (n - c), ((H / 2 ^ (k + 1) % 2 * 2 ^ (k + 1) : ℕ) : ℤ) := by
      rw [← hdig]; push_cast; rfl
    calc _ = (∑ c' ∈ range c, 2 ^ c' * ((out a c').val : ℤ) + 2 ^ c * ((P c).count 1 : ℤ) +
          ∑ c'' ∈ Ico (c + 1) (n + 1), 2 ^ c'' * (((P c'').count 1 : ℕ) : ℤ)) +
          (2 ^ c * ((H % 2 ^ (n - c + 1) : ℕ) : ℤ) - 2 ^ c * ((P c).count 1 : ℤ)) := by
            rw [hcast]; push_cast; ring
      _ ≡ (∑ c' ∈ range c, 2 ^ c' * (∑ k, ((a k c').val : ℤ))) +
          (2 ^ c * (H : ℤ) - 2 ^ c * ((P c).count 1 : ℤ)) [ZMOD 2 ^ (n + 1)] :=
            Int.ModEq.add ih (Int.ModEq.sub_right _ hmod)
      _ = _ := by rw [hH']; ring

/-- **Correctness** ([CMNT11, §5.2]): the `n + 1` result bits are those of
`(Σ_k a_k) mod 2^{n+1}`, with `a_k = Σ_{c ≤ n} 2^c·a_{k,c}`. -/
theorem out_val (a : Fin Θ → ℕ → ZMod 2) (n : ℕ) :
    (∑ c ∈ range (n + 1), 2 ^ c * ((out a c).val : ℤ)) ≡
      ∑ k, ∑ c ∈ range (n + 1), 2 ^ c * ((a k c).val : ℤ) [ZMOD 2 ^ (n + 1)] := by
  have h := invariant a n (n + 1) le_rfl
  rw [Ico_self, sum_empty, add_zero] at h
  rw [sum_comm]
  simpa only [mul_sum] using h

/-! ### Degrees -/

section Degree

variable {σ : Type*}

lemma totalDegree_multiset_sum_le (s : Multiset (MvPolynomial σ (ZMod 2))) {D : ℕ}
    (h : ∀ x ∈ s, x.totalDegree ≤ D) : s.sum.totalDegree ≤ D := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.sum_cons]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (h x (Multiset.mem_cons_self _ _))
      (ih fun y hy => h y (Multiset.mem_cons_of_mem hy)))

/-- `deg e_k(s) ≤ k·D` if every entry has degree `≤ D`. -/
lemma totalDegree_esymm_le (s : Multiset (MvPolynomial σ (ZMod 2))) (k : ℕ) {D : ℕ}
    (h : ∀ x ∈ s, x.totalDegree ≤ D) : (s.esymm k).totalDegree ≤ k * D := by
  refine totalDegree_multiset_sum_le _ fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
  rw [Multiset.mem_powersetCard] at ht
  refine (MvPolynomial.totalDegree_multiset_prod _).trans ?_
  calc (t.map MvPolynomial.totalDegree).sum ≤ (t.map fun _ => D).sum :=
        Multiset.sum_map_le_sum_map _ _ fun y hy => h y (Multiset.mem_of_le ht.1 hy)
    _ = k * D := by rw [Multiset.map_const', Multiset.sum_replicate, ht.2, smul_eq_mul]

/-- Every carry pending for column `c''` has degree `≤ e·2^{c''}` (inputs of degree `≤ e`). -/
lemma totalDegree_state_le (a : Fin Θ → ℕ → MvPolynomial σ (ZMod 2)) {e : ℕ}
    (ha : ∀ k c, (a k c).totalDegree ≤ e) :
    ∀ c c'', ∀ x ∈ state a c c'', x.totalDegree ≤ e * 2 ^ c''
  | 0, _, x, hx => by simp [state] at hx
  | c + 1, c'', x, hx => by
    simp only [state, push] at hx
    split_ifs at hx with hcc
    · rcases List.mem_append.1 hx with hx | hx
      · exact totalDegree_state_le a ha c c'' x hx
      · rw [List.mem_singleton] at hx
        subst hx
        have hent : ∀ y ∈ (Multiset.ofList (entries a (state a c) c)),
            y.totalDegree ≤ e * 2 ^ c := by
          intro y hy
          rcases List.mem_append.1 (Multiset.mem_coe.1 hy) with hy | hy
          · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hy
            exact (ha k c).trans (Nat.le_mul_of_pos_right _ (by positivity))
          · exact totalDegree_state_le a ha c c y hy
        refine (totalDegree_esymm_le _ _ hent).trans (le_of_eq ?_)
        rw [mul_left_comm, ← pow_add]; congr 2; omega
    · exact totalDegree_state_le a ha c c'' x hx

/-- **[CMNT11, §5.2]**: for inputs of degree `≤ e`, the result bit of column `c` has degree
`≤ e·2^c`; with `e = 1`, the top bit (column `n`, the paper's column `0`) has degree `≤ 2^n`
("the degree of `Q` as a polynomial in the bits of the `a_i`'s is `2^n`"). -/
theorem totalDegree_out_le (a : Fin Θ → ℕ → MvPolynomial σ (ZMod 2)) {e : ℕ}
    (ha : ∀ k c, (a k c).totalDegree ≤ e) (c : ℕ) : (out a c).totalDegree ≤ e * 2 ^ c := by
  have h := totalDegree_esymm_le (Multiset.ofList (entries a (state a c) c)) (2 ^ 0)
    (D := e * 2 ^ c) fun y hy => by
      rcases List.mem_append.1 (Multiset.mem_coe.1 hy) with hy | hy
      · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hy
        exact (ha k c).trans (Nat.le_mul_of_pos_right _ (by positivity))
      · exact totalDegree_state_le a ha c c y hy
  simpa [out, W] using h

end Degree

end FheSchemes.GradeSchool
