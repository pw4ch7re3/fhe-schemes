/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Discrete logarithms modulo a smooth order: baby-step giant-step and CRT

Used by [DGHV10, App. D] (`DecryptComp`): "For each prime divisor `p_i` of `p`, set
`x_i ← DL_{g^{n_g/p_i}}(c*^{n_g/p_i}) mod p_i`. Use CRT to compute `x = DL_g(c*) mod p` from the
`x_i`'s." and Remark D.2: "Computing `DL_{g^{n_g/p_i}}(c*^{n_g/p_i}) mod p_i` takes only `√p_i`
arithmetic operations using the baby-step-giant-step method."

* `bsgs h y m`: search `i < m` (giant steps `y·(h^m)^{−i}`) and `j < m` (baby steps `h^j`)
  and return `i·m + j`. `bsgs_sound`: any output `k` has `h^k = y`; `bsgs_complete`: if
  `y = h^k` with `k < m²`, there is an output.
* `dlog_modEq`: an output for `h = g^{n/q}`, `y = (g^c)^{n/q}`, where `orderOf g = n` and
  `q ∣ n`, is `≡ c (mod q)`.
* `dlogCRT`: the CRT combination over pairwise coprime `q_i` with `∏ q_i = p`, `≡ c (mod p)`.
-/

namespace FheSchemes.DLog

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- **Algorithm** (baby-step giant-step, [DGHV10, Remark D.2]). -/
def bsgs (h y : G) (m : ℕ) : Option ℕ :=
  (List.range m).findSome? fun i =>
    ((List.range m).find? fun j => h ^ j = y * ((h ^ m)⁻¹) ^ i).map fun j => i * m + j

lemma bsgs_sound {h y : G} {m k : ℕ} (hk : bsgs h y m = some k) : h ^ k = y := by
  rw [bsgs, List.findSome?_eq_some_iff] at hk
  obtain ⟨_, i, _, _, hi, _⟩ := hk
  rw [Option.map_eq_some_iff] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  have := List.find?_some hj
  simp only [decide_eq_true_eq] at this
  rw [pow_add, this, inv_pow, mul_comm i m, pow_mul, mul_comm y, ← mul_assoc, mul_inv_cancel,
    one_mul]

lemma bsgs_complete {h y : G} {m k : ℕ} (hy : y = h ^ k) (hk : k < m * m) :
    ∃ k', bsgs h y m = some k' := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  rw [← Option.isSome_iff_exists, bsgs, List.findSome?_isSome_iff]
  refine ⟨k / m, List.mem_range.2 (Nat.div_lt_of_lt_mul hk), ?_⟩
  rw [Option.isSome_map, List.find?_isSome]
  refine ⟨k % m, List.mem_range.2 (Nat.mod_lt _ hm), ?_⟩
  simp only [decide_eq_true_eq]
  have e : h ^ k = h ^ (k % m) * (h ^ m) ^ (k / m) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [hy, e, mul_assoc, inv_pow, mul_inv_cancel, mul_one]

omit [DecidableEq G] in
/-- A discrete log of `(g^c)^{n/q}` to base `g^{n/q}` is `≡ c (mod q)` when `orderOf g = n`
and `q ∣ n`. -/
lemma dlog_modEq {g : G} {n q k : ℕ} (hn : orderOf g = n) (hq : q ∣ n) (hn0 : 0 < n) (c : ℤ)
    (hk : (g ^ (n / q)) ^ k = (g ^ c) ^ (n / q)) : (k : ℤ) ≡ c [ZMOD q] := by
  obtain ⟨d, rfl⟩ := hq
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hn0)
  have hd0 : d ≠ 0 := by rintro rfl; simp at hn0
  rw [Nat.mul_div_cancel_left d hq0, ← pow_mul, ← zpow_natCast, ← zpow_natCast,
    ← zpow_mul, zpow_eq_zpow_iff_modEq, hn] at hk
  push_cast at hk
  apply Int.modEq_of_dvd
  have h1 := hk.dvd
  rw [show c * d - d * k = (c - k) * d by ring] at h1
  exact (mul_dvd_mul_iff_right (by exact_mod_cast hd0)).1 h1

omit [DecidableEq G] in
/-- `(g^c)^{n/q} = (g^{n/q})^{c mod q}` when `orderOf g = n`, `q ∣ n`. -/
lemma pow_div_eq {g : G} {n q : ℕ} (hn : orderOf g = n) (hq : q ∣ n) (hq0 : 0 < q) (c : ℤ) :
    (g ^ c) ^ (n / q) = (g ^ (n / q)) ^ (c % q).toNat := by
  have h1 : (g ^ (n / q)) ^ q = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hq, ← hn, pow_orderOf_eq_one]
  rw [← zpow_natCast (g ^ (n / q)), Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq0.ne')),
    ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  conv_lhs => rw [← Int.emod_add_ediv_mul c q]
  rw [zpow_add, mul_comm (c / q), zpow_mul, zpow_natCast _ q, h1, one_zpow, mul_one]

/-- One CRT component of `DecryptComp`: `x_i = BSGS(g^{n/q}, c*^{n/q})` with `m = ⌊√q⌋ + 1`
giant/baby steps (`√q` operations, [DGHV10, Remark D.2]). -/
def dlogComp (g cs : G) (n q : ℕ) : ℕ :=
  (bsgs (g ^ (n / q)) (cs ^ (n / q)) (Nat.sqrt q + 1)).getD 0

lemma dlogComp_modEq {g : G} {n q : ℕ} (hn : orderOf g = n) (hq : q ∣ n) (hn0 : 0 < n)
    (hq0 : 0 < q) (c : ℤ) : (dlogComp g (g ^ c) n q : ℤ) ≡ c [ZMOD q] := by
  have hlt : (c % q).toNat < (Nat.sqrt q + 1) * (Nat.sqrt q + 1) := by
    have : (c % q).toNat < q := by
      have := Int.emod_lt_of_pos c (by exact_mod_cast hq0 : (0 : ℤ) < q)
      omega
    exact this.trans (Nat.lt_succ_sqrt q)
  obtain ⟨k, hk⟩ := bsgs_complete (pow_div_eq hn hq hq0 c) hlt
  rw [dlogComp, hk, Option.getD_some]
  exact dlog_modEq hn hq hn0 c (bsgs_sound hk)

/-- **Algorithm** (`DecryptComp` without the final reduction, [DGHV10, App. D]): the `x_i` for
the prime factors `q i`, `i ∈ t`, combined by CRT into `x < ∏ q_i`. -/
def dlogCRT {ι : Type*} (g cs : G) (n : ℕ) (t : Finset ι) (q : ι → ℕ) (hq : ∀ i ∈ t, q i ≠ 0)
    (pp : Set.Pairwise t (Function.onFun Nat.Coprime q)) : ℕ :=
  Nat.chineseRemainderOfFinset (fun i => dlogComp g cs n (q i)) q t hq pp

/-- `DL_g(c*) mod p` is recovered: `x ≡ c (mod ∏ q_i)`. -/
theorem dlogCRT_modEq {ι : Type*} {g : G} {n : ℕ} (hn : orderOf g = n) (hn0 : 0 < n)
    (t : Finset ι) (q : ι → ℕ) (hq : ∀ i ∈ t, q i ≠ 0) (pp : Set.Pairwise t (Function.onFun Nat.Coprime q))
    (hdvd : ∀ i ∈ t, q i ∣ n) (c : ℤ) :
    (dlogCRT g (g ^ c) n t q hq pp : ℤ) ≡ c [ZMOD (∏ i ∈ t, q i : ℕ)] := by
  apply Int.modEq_of_dvd
  push_cast
  refine Finset.prod_dvd_of_coprime ?_ fun i hi => ?_
  · intro i hi j hj hij
    exact Nat.isCoprime_iff_coprime.2 (pp hi hj hij)
  · have h1 := (Nat.chineseRemainderOfFinset (fun i => dlogComp g (g ^ c) n (q i)) q t hq pp).2 i hi
    have h2 := dlogComp_modEq hn (hdvd i hi) hn0 (Nat.pos_of_ne_zero (hq i hi)) c
    have h1' : ((dlogCRT g (g ^ c) n t q hq pp : ℕ) : ℤ) ≡ (dlogComp g (g ^ c) n (q i) : ℤ)
        [ZMOD q i] := Int.natCast_modEq_iff.2 h1
    exact (h1'.trans h2).dvd

end FheSchemes.DLog
