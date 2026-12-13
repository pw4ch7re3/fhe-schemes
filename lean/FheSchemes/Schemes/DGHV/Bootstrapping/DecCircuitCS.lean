/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Bootstrapping.DecCircuit
import FheSchemes.Common.CarrySaveTree
import FheSchemes.Common.MvPolyDegree

/-!
# The squashed decryption circuit with three-for-two adders ([DGHV10, Theorem 6.2])

The paper's own step 3 of the proof of Theorem 6.2: "For `j = 0, 1, …, n` we set
`w_j = (2^{−j}·W_{−j}) mod 2` … We can now sum-up the `w_j`'s using the three-for-two trick as
above, this time with `k = n + 1`, thus obtaining the sum of the `a_i`'s mod 2", followed by
the rounding polynomial under the promise that `Σ s_i z_i` is within `1/4` of an integer.

With `Z_i = z_i·2^n`, the number `w_j·2^n` has the bits of the column weight `W_j`
(`colPoly`) at positions `j, …, j + K − 1`; reducing `w_j` mod 2 keeps the positions `≤ n`
(`wBits`). The paper does not spell out the rounding polynomial ("degree 4 and only nine
terms"); `CarrySave.rndBit` has eight terms of degree `≤ 3`, and by
`CarrySave.rndPoly_unique` it is the only polynomial over `𝔽₂` of degree `≤ 1` in each
variable that computes the rounding under the promise.

* `decPolyCS`: `c* + csRound n [w_0, …, w_n]`.
* `decPolyCS_correct`: under the promise, `decPolyCS` computes the squashed Decrypt.
* `promise_of_near`: the promise in the form of [DGHV10] (`|Σ z_i − m| ≤ 1/4`) gives the
  bit-level promise used by `csRound_correct`.
* `decPolyCS_dec`: on `(S, expandBits …, c*)` under the hypotheses of Lemma 6.1
  (`squash_correct`, which supplies the promise), `decPolyCS` computes `Decrypt(p, c*)`.
* `totalDegree_decPolyCS_le`: degree `≤ 3·2^{lv(n+1)}·2^K` (the paper: `2θ·32(n+1)^{1.71}`),
  with `2^{lv(n+1)} ≤ 2(n+1)^{1/log₂(3/2)}` by `CarrySave.two_pow_lv_le`.
-/

namespace FheSchemes.DGHV.Squash

open MvPolynomial Finset CarrySave

variable {Θ : ℕ} (n K : ℕ)

/-- The bits of `w_j·2^n = (2^{−j} W_j mod 2)·2^n`: bit `j + k` is bit `k` of `W_j`
(`k < K`), kept only at positions `≤ n`. -/
noncomputable def wBits (j : ℕ) : ℕ → MvPolynomial (DecVar Θ n) ℤ := fun i =>
  if h : j ≤ i ∧ i - j < K ∧ i < n + 1 then colPoly n ⟨j, by omega⟩ (i - j) else 0

/-- **Algorithm** ([DGHV10, §6.2], step 3 with three-for-two adders). -/
noncomputable def decPolyCS : MvPolynomial (DecVar Θ n) ℤ :=
  X (Sum.inr (Sum.inr ())) + csRound n ((List.range (n + 1)).map (wBits (Θ := Θ) n K))

/-! ### Values -/

lemma val_add_eq (a : ℕ → ZMod 2) (j : ℕ) : ∀ K : ℕ,
    val (j + K) a = val j a + 2 ^ j * val K (fun k => a (j + k))
  | 0 => by simp [CarrySave.val]
  | K + 1 => by
    rw [← add_assoc, val_succ, val_add_eq a j K, val_succ, pow_add]; ring

lemma val_bits (W : ℕ) : ∀ K : ℕ, val K (fun k => ((W / 2 ^ k % 2 : ℕ) : ZMod 2)) = W % 2 ^ K
  | 0 => by simp [CarrySave.val, Nat.mod_one]
  | K + 1 => by
    rw [val_succ, val_bits W K, Nat.mod_pow_succ, ZMod.val_natCast,
      Nat.mod_mod_of_dvd _ (dvd_refl 2)]
    ring

lemma val_zero_of_lt {a : ℕ → ZMod 2} {j : ℕ} (h : ∀ i < j, a i = 0) : val j a = 0 := by
  simp only [CarrySave.val]
  exact sum_eq_zero fun i hi => by simp [h i (mem_range.mp hi)]

/-- `round (N / 2^n) = ⌊(N + 2^{n−1}) / 2^n⌋`. -/
lemma round_div_pow (N : ℕ) (hn : 1 ≤ n) :
    round ((N : ℚ) / 2 ^ n) = (((N + 2 ^ (n - 1)) / 2 ^ n : ℕ) : ℤ) := by
  rw [round_eq]
  have e : (N : ℚ) / 2 ^ n + 1 / 2 = ((N + 2 ^ (n - 1) : ℕ) : ℚ) / ((2 ^ n : ℕ) : ℚ) := by
    have : (2 : ℚ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    push_cast; rw [this]; field_simp
  rw [e, Int.floor_div_natCast, Int.floor_natCast]
  push_cast
  rfl

/-- The promise "`Σ z_i` is within `1/4` of an integer" at the bit level. -/
theorem promise_of_near (N : ℕ) (hn : 2 ≤ n) (m : ℤ) (h : |(N : ℚ) / 2 ^ n - m| ≤ 1 / 4) :
    N / 2 ^ (n - 2) % 4 ≠ 2 := by
  set u := 2 ^ (n - 2) with hu
  have hu0 : 0 < u := by positivity
  have h4 : (2 : ℚ) ^ n = 4 * u := by
    rw [hu]; push_cast; rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  rw [abs_le, h4] at h
  have hu' : (0 : ℚ) < u := by exact_mod_cast hu0
  obtain ⟨h1, h2⟩ := h
  have a1 : ((4 * m - 1) * u : ℚ) ≤ N := by
    have := (le_div_iff₀ (by positivity : (0 : ℚ) < 4 * u)).mp
      (by linarith : (m : ℚ) - 1 / 4 ≤ N / (4 * u))
    nlinarith
  have a2 : (N : ℚ) ≤ (4 * m + 1) * u := by
    have := (div_le_iff₀ (by positivity : (0 : ℚ) < 4 * u)).mp
      (by linarith : (N : ℚ) / (4 * u) ≤ m + 1 / 4)
    nlinarith
  set q := N / u
  have q1 : q * u ≤ N := Nat.div_mul_le_self N u
  have q2 : N < (q + 1) * u := by
    have := Nat.lt_div_mul_add hu0 (a := N); rw [add_mul, one_mul]; exact this
  have b1 : (q : ℚ) * u ≤ (4 * m + 1) * u := le_trans (by exact_mod_cast q1) a2
  have b2 : ((4 * m - 1 : ℤ) : ℚ) * u < ((q : ℚ) + 1) * u := by
    push_cast; exact lt_of_le_of_lt a1 (by exact_mod_cast q2)
  have c1 : (q : ℤ) ≤ 4 * m + 1 := by
    have : ((q : ℤ) : ℚ) ≤ ((4 * m + 1 : ℤ) : ℚ) := by
      push_cast; exact le_of_mul_le_mul_right b1 hu'
    exact_mod_cast this
  have c2 : 4 * m - 1 < (q : ℤ) + 1 := by
    have : ((4 * m - 1 : ℤ) : ℚ) < (((q : ℤ) + 1 : ℤ) : ℚ) := by
      push_cast; exact lt_of_mul_lt_mul_right (by simpa using b2) hu'.le
    exact_mod_cast this
  omega

/-- Numbers that agree mod `8u` have the same bits at positions `u`, `2u` and the same
rounding mod 2. -/
lemma div_mod_congr {S S' u : ℕ} (hu : 0 < u) (h : S % (8 * u) = S' % (8 * u)) :
    S / u % 4 = S' / u % 4 ∧ (S + 2 * u) / (4 * u) % 2 = (S' + 2 * u) / (4 * u) % 2 := by
  have a := Nat.div_add_mod S (8 * u)
  have b := Nat.div_add_mod S' (8 * u)
  set r := S % (8 * u)
  rw [← h] at b
  set x := S / (8 * u); set y := S' / (8 * u)
  have d1 : ∀ z, (8 * u * z + r) / u = r / u + 8 * z := fun z => by
    rw [show 8 * u * z + r = r + u * (8 * z) by ring, Nat.add_mul_div_left _ _ hu]
  have d2 : ∀ z, (8 * u * z + r + 2 * u) / (4 * u) = (r + 2 * u) / (4 * u) + 2 * z := fun z => by
    rw [show 8 * u * z + r + 2 * u = r + 2 * u + 4 * u * (2 * z) by ring,
      Nat.add_mul_div_left _ _ (by omega)]
  rw [← a, ← b, d1, d1, d2, d2]
  omega

/-! ### Correctness -/

/-- **Correctness of the three-for-two circuit** ([DGHV10, §6.2]): on the bits of
`(S, z⃗ = Z⃗/2^n, c*)` with `|S| < 2^K`, `Z_i < 2^{n+1}`, `n ≥ 2` and the promise that
`Σ_{i∈S} z_i` is within `1/4` of an integer, `decPolyCS` computes the squashed Decrypt. -/
theorem decPolyCS_correct (hn : 2 ≤ n) (S : Finset (Fin Θ)) (hS : #S < 2 ^ K) (Z : Fin Θ → ℕ)
    (hZ : ∀ i, Z i < 2 ^ (n + 1)) (c : ℤ) {m : ℤ}
    (hprom : |∑ i ∈ S, (Z i : ℚ) / 2 ^ n - m| ≤ 1 / 4) :
    ((MvPolynomial.eval (decInput n S Z c) (decPolyCS n K) : ℤ) : ZMod 2) =
      squashDec S (fun i => (Z i : ℚ) / 2 ^ n) c := by
  set φ : MvPolynomial (DecVar Θ n) ℤ →+* ZMod 2 :=
    (Int.castRingHom (ZMod 2)).comp (MvPolynomial.eval (decInput n S Z c))
  have hφ : ∀ q, φ q = ((MvPolynomial.eval (decInput n S Z c) q : ℤ) : ZMod 2) := fun _ => rfl
  rw [← hφ, decPolyCS, map_add, map_csRound, hφ, eval_X, List.map_map]
  -- the evaluated bit vectors
  set W : ℕ → ℕ := fun j => colWeight S Z j
  have hW : ∀ j, W j < 2 ^ K := fun j =>
    lt_of_le_of_lt (card_le_card (filter_subset _ _)) hS
  set v : ℕ → ℕ → ZMod 2 := fun j i => if j ≤ i ∧ i - j < K then
    ((W j / 2 ^ (i - j) % 2 : ℕ) : ZMod 2) else 0
  set v' : ℕ → ℕ → ZMod 2 := fun j i => if i < n + 1 then v j i else 0
  have hv : ∀ j ∈ List.range (n + 1), (φ ∘ ·) (wBits n K j) = v' j := by
    intro j _
    funext i
    simp only [Function.comp, wBits, v', v]
    by_cases hi : i < n + 1
    · rw [if_pos hi]
      by_cases h : j ≤ i ∧ i - j < K
      · rw [dif_pos ⟨h.1, h.2, hi⟩, if_pos h, hφ, eval_colPoly, Int.cast_natCast,
          ← ZMod.natCast_mod, HammingWeight.choose_two_pow_mod_two]
      · rw [dif_neg (fun h' => h ⟨h'.1, h'.2.1⟩), if_neg h, map_zero]
    · rw [if_neg hi, dif_neg (fun h' => hi h'.2.2), map_zero]
  rw [show (List.range (n + 1)).map ((fun x => ⇑φ ∘ x) ∘ wBits n K) =
      (List.range (n + 1)).map v' from List.map_congr_left hv]
  set L := n + 1 + K
  have hvan' : ∀ a ∈ (List.range (n + 1)).map v', Vanish (n + 1) a := by
    intro a ha i hi
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
    simp only [v']; rw [if_neg (by omega)]
  have hvan : ∀ a ∈ (List.range (n + 1)).map v, Vanish L a := by
    intro a ha i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    have := List.mem_range.mp hj
    simp only [v]; rw [if_neg (by omega)]
  have hval : ∀ j < n + 1, val L (v j) = W j * 2 ^ j := by
    intro j hj
    have e : L = j + (K + (n + 1 - j)) := by omega
    rw [e, val_add_eq, val_zero_of_lt (fun i hi => by simp only [v]; rw [if_neg (by omega)]),
      zero_add, val_add_eq, val_zero_of_lt (a := fun k => v j (j + (K + k)))
        (fun i _ => by simp only [v]; rw [if_neg (by omega)]), mul_zero, add_zero]
    rw [mul_comm]
    congr 1
    rw [← Nat.mod_eq_of_lt (hW j), ← val_bits (W j) K]
    simp only [CarrySave.val]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    simp [v, hk']
  have hsum : (((List.range (n + 1)).map v).map (val L)).sum = ∑ i ∈ S, Z i := by
    rw [List.map_map]
    have : ((List.range (n + 1)).map (val L ∘ v)) = (List.range (n + 1)).map
        (fun j => W j * 2 ^ j) :=
      List.map_congr_left fun j hj => hval j (List.mem_range.mp hj)
    rw [this]
    have hl : ((List.range (n + 1)).map (fun j => W j * 2 ^ j)).sum =
        ∑ j ∈ range (n + 1), W j * 2 ^ j := by
      rw [Finset.sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]
    rw [hl, ← Fin.sum_univ_eq_sum_range (fun j => W j * 2 ^ j)]
    have hq := sum_eq_sum_colWeight n S Z hZ
    rw [← sum_div, ← sum_div] at hq
    have h2 : (2 : ℚ) ^ n ≠ 0 := by positivity
    have := (div_left_inj₀ h2).mp hq
    exact_mod_cast this.symm
  have hN : ∑ i ∈ S, (Z i : ℚ) / 2 ^ n = ((∑ i ∈ S, Z i : ℕ) : ℚ) / 2 ^ n := by
    push_cast; rw [sum_div]
  -- the reduced numbers agree with the full ones mod `2^{n+1}`
  have hlist : ∀ g : ℕ → ℕ, ((List.range (n + 1)).map g).sum = ∑ j ∈ range (n + 1), g j :=
    fun g => by
      rw [Finset.sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]
  have hred : ∀ j, val (n + 1) (v' j) = val L (v j) % 2 ^ (n + 1) := fun j => by
    have e1 : val (n + 1) (v' j) = val (n + 1) (v j) := by
      simp only [CarrySave.val]
      exact sum_congr rfl fun i hi => by simp only [v']; rw [if_pos (mem_range.mp hi)]
    have e2 := val_add_eq (v j) (n + 1) K
    rw [e1, e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (val_lt _ _)]
  set S' := (((List.range (n + 1)).map v').map (val (n + 1))).sum
  have hS' : (∑ i ∈ S, Z i) % 2 ^ (n + 1) = S' % 2 ^ (n + 1) := by
    rw [← hsum]
    simp only [S', List.map_map, hlist]
    rw [Finset.sum_nat_mod]
    simp only [Function.comp, hred]
  have hu0 : 0 < 2 ^ (n - 2) := by positivity
  have e8 : 2 ^ (n + 1) = 8 * 2 ^ (n - 2) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  have e2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
  have e4 : 2 ^ n = 4 * 2 ^ (n - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  rw [e8] at hS'
  obtain ⟨hc1, hc2⟩ := div_mod_congr hu0 hS'
  rw [hN] at hprom
  have hp := promise_of_near n _ hn m hprom
  rw [hc1] at hp
  rw [← csRound_correct hn (by omega : n < n + 1) _ hvan' hp, squashDec, hN,
    round_div_pow n _ (by omega), Int.cast_sub, sub_eq_add_neg, ZMod.neg_eq_self_mod_two,
    Int.cast_natCast, e2, e4, ← ZMod.natCast_mod, ← hc2, ZMod.natCast_mod]
  rfl

/-- **[DGHV10, Theorem 6.2]** with the paper's three-for-two circuit: under the hypotheses of
Lemma 6.1 (`squash_correct`, which supplies the `1/4` promise) and `|S| < 2^K`, `decPolyCS` on
`(S, expandBits …, c*)` computes `Decrypt(p, c*)`. -/
theorem decPolyCS_dec (hn2 : 2 ≤ n) {p κ θ : ℕ} (hp : Odd p) {S : Finset (Fin Θ)}
    (hSθ : #S ≤ θ) (hSK : #S < 2 ^ K) (hn : 8 * θ ≤ 2 ^ n) {u : Fin Θ → ℤ}
    (hu : HintValid κ p S u) {c a N : ℤ} (hc : c = a * p + N) (hN : 8 * |N| ≤ p)
    (hcκ : 16 * |c| ≤ 2 ^ κ) :
    ((MvPolynomial.eval (decInput n S (expandBits n κ u c) c) (decPolyCS n K) : ℤ) : ZMod 2) =
      dec p c := by
  obtain ⟨⟨Mi, hMi⟩, hdec⟩ := squash_correct hp hSθ hn hu hc hN hcκ
  have hpos : (0 : ℤ) < 2 ^ (n + 1) := by positivity
  set R : Fin Θ → ℤ := fun i => round (frac2 ((c : ℚ) * hint κ u i) * 2 ^ n)
  have hcast : ∀ i, ((expandBits n κ u c i : ℕ) : ℚ) = ((R i % 2 ^ (n + 1) : ℤ) : ℚ) :=
    fun i => by
      simp only [expandBits, R]
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]
  have hlt : ∀ i, expandBits n κ u c i < 2 ^ (n + 1) := fun i => by
    simp only [expandBits]
    have h1 := Int.emod_lt_of_pos (round (frac2 ((c : ℚ) * hint κ u i) * 2 ^ n)) hpos
    have h0 := Int.emod_nonneg (round (frac2 ((c : ℚ) * hint κ u i) * 2 ^ n)) hpos.ne'
    rw [Int.toNat_lt h0]
    exact_mod_cast h1
  have hz : ∀ i, ((expandBits n κ u c i : ℕ) : ℚ) / 2 ^ n =
      expand n κ u c i - 2 * ((R i / 2 ^ (n + 1) : ℤ) : ℚ) := fun i => by
    rw [hcast, Int.emod_def]
    simp only [expand, roundBits, R]
    push_cast
    have : (2 : ℚ) ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [this]; field_simp
  have hprom : |∑ i ∈ S, ((expandBits n κ u c i : ℕ) : ℚ) / 2 ^ n -
      ((Mi - 2 * ∑ i ∈ S, R i / 2 ^ (n + 1) : ℤ) : ℚ)| ≤ 1 / 4 := by
    simp only [hz, sum_sub_distrib, ← mul_sum]
    push_cast
    convert hMi using 2; ring
  rw [decPolyCS_correct n K hn2 S hSK _ hlt c hprom, ← hdec]
  have h2 : ∀ i, ((expandBits n κ u c i : ℕ) : ℚ) =
      ((round (frac2 ((c : ℚ) * hint κ u i) * 2 ^ n) % 2 ^ (n + 1) : ℤ) : ℚ) := hcast
  simp only [h2]
  rw [squashDec_emod]
  rfl

/-! ### Degree -/

lemma totalDegree_colPoly_le (j : Fin (n + 1)) (k : ℕ) :
    (colPoly (Θ := Θ) n j k).totalDegree ≤ 2 * 2 ^ k := by
  rw [colPoly]
  refine (MvPoly.totalDegree_bind₁_le _ _ (D := 2) fun i => ?_).trans ?_
  · refine (totalDegree_mul _ _).trans ?_
    simp [totalDegree_X]
  · rw [mul_comm]
    exact Nat.mul_le_mul_left _ (HammingWeight.totalDegree_esymm_le _ _ _)

/-- **[DGHV10, §6.2]**: the degree of the three-for-two decryption circuit is at most
`3·2^{lv(n+1)}·2^{K+1}`. -/
theorem totalDegree_decPolyCS_le :
    (decPolyCS (Θ := Θ) n K).totalDegree ≤ 3 * (2 ^ lv (n + 1) * 2 ^ K) := by
  have hb : ∀ a ∈ (List.range (n + 1)).map (wBits (Θ := Θ) n K), ∀ i,
      (a i).totalDegree ≤ 2 ^ K := by
    intro a ha i
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
    simp only [wBits]
    split_ifs with h
    · refine (totalDegree_colPoly_le n _ _).trans ?_
      rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos (by omega)
    · simp
  have := totalDegree_csRound_le n _ hb
  rw [List.length_map, List.length_range] at this
  refine (totalDegree_add _ _).trans (max_le ?_ this)
  rw [totalDegree_X]
  have : 1 ≤ 2 ^ lv (n + 1) * 2 ^ K := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

end FheSchemes.DGHV.Squash
