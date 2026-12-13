/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.CarrySaveCirc

/-!
# Rounding the sum of two numbers with a logarithmic-depth binary circuit

The last step of the decryption circuit of [CS15, §4.3] rounds `s₁ + s₂` (the two outputs of
the three-for-two tree) to the nearest multiple of `2^F` and takes the parity:
`⌊(s₁ + s₂)/2^F⌉ mod 2`. Unlike the DGHV rounding (`CarrySave.rndBit`, which needs a promise
on the fractional part), CS15 only assumes the value is within `1/2` of an integer, so the
carry into position `F − 1` must be computed exactly. We use the standard carry-lookahead
(generate/propagate) adder, built as a balanced tree:

* the carry map of one position, `c ↦ maj(a, b, c) = a b + (a + b) c` (mod 2), is affine in
  `c`, given by the pair `(G, P) = (a b, a + b)`; composing affine maps is
  `(G₂, P₂) ∘ (G₁, P₁) = (G₂ + P₂ G₁, P₂ P₁)` (`gpTree`, `run_gpTree`);
* the carry into position `k` of `A + B` is the composition of the maps of positions
  `0, …, k − 1` applied to `0` (`carry_eq_chain`);
* `rndCirc F a b`: `⌊(A + B)/2^F⌉ mod 2 = a_F + b_F + x + y + c + x y + c (x + y)` with
  `x = a_{F−1}`, `y = b_{F−1}`, `c` the carry into `F − 1` (`rndCirc_correct`, no promise);
* depth: `depth (gpTree) ≤ d + 1 + 2k` on `≤ 2^k` positions (`depth_gpTree_le`), so
  `rndCirc` has depth `≤ d + 2k + 4` when `F − 1 ≤ 2^k` (`depth_rndCirc_le`).
-/

namespace FheSchemes.BCirc

open CarrySave

variable {t : ℕ}

/-! ### The ring-level carry chain -/

/-- The carry map of one position: `maj(a, b, c) = a b + (a + b) c`. -/
def maj {R : Type*} [CommRing R] (a b c : R) : R := a * b + (a + b) * c

/-- The carry after positions `lo, …, lo + len − 1`, starting from carry-in `c`. -/
def chain {R : Type*} [CommRing R] (a b : ℕ → R) (lo : ℕ) : ℕ → R → R
  | 0, c => c
  | len + 1, c => maj (a (lo + len)) (b (lo + len)) (chain a b lo len c)

lemma chain_add {R : Type*} [CommRing R] (a b : ℕ → R) (lo h : ℕ) :
    ∀ k c, chain a b lo (h + k) c = chain a b (lo + h) k (chain a b lo h c)
  | 0, c => rfl
  | k + 1, c => by
    rw [← add_assoc, chain, chain_add a b lo h k c, chain, add_assoc]

lemma map_chain {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : ℕ → R) (lo : ℕ) :
    ∀ len c, φ (chain a b lo len c) = chain (φ ∘ a) (φ ∘ b) lo len (φ c)
  | 0, c => rfl
  | len + 1, c => by simp [chain, maj, map_chain φ a b lo len c]

/-! ### The generate/propagate tree -/

/-- **Algorithm** (carry-lookahead): the pair `(G, P)` of the positions
`lo, …, lo + n` (`n + 1` positions), as a balanced tree. -/
def gpTree (a b : ℕ → BCirc t) (lo : ℕ) (n : ℕ) : BCirc t × BCirc t :=
  if _h : n = 0 then (mul (a lo) (b lo), add (a lo) (b lo))
  else
    let lo' := (n + 1) / 2
    let L := gpTree a b lo (lo' - 1)
    let H := gpTree a b (lo + lo') (n - lo')
    (add H.1 (mul H.2 L.1), mul H.2 L.2)
termination_by n
decreasing_by all_goals omega

/-- **What the tree computes**: the carry map of the `n + 1` positions is
`c ↦ G + P c`. -/
theorem run_gpTree {R : Type*} [CommRing R] (x : Fin t → R) (a b : ℕ → BCirc t) (lo n : ℕ)
    (c : R) : (gpTree a b lo n).1.run x + (gpTree a b lo n).2.run x * c =
      chain (runV x a) (runV x b) lo (n + 1) c := by
  induction n using Nat.strong_induction_on generalizing lo c with
  | _ n ih =>
    rw [gpTree]
    split_ifs with h
    · subst h; simp [chain, maj, runV]
    · simp only [run_add, run_mul]
      set h' := (n + 1) / 2
      have e : n + 1 = (h' - 1 + 1) + (n - h' + 1) := by omega
      rw [e, chain_add, ← ih (h' - 1) (by omega), ← ih (n - h') (by omega),
        show lo + (h' - 1 + 1) = lo + h' by omega]
      ring

/-- **Depth**: on `n + 1 ≤ 2^k` positions with inputs of depth `≤ d`, `G` and `P` have depth
`≤ d + 1 + 2k`. -/
theorem depth_gpTree_le {d : ℕ} {a b : ℕ → BCirc t} (ha : DepthLe d a) (hb : DepthLe d b) :
    ∀ (k lo n : ℕ), n + 1 ≤ 2 ^ k →
      (gpTree a b lo n).1.depth ≤ d + 1 + 2 * k ∧ (gpTree a b lo n).2.depth ≤ d + 1 + 2 * k
  | k, lo, n, hn => by
    rw [gpTree]
    split_ifs with h
    · subst h; simp only [depth_mul, depth_add]
      have := ha lo; have := hb lo; omega
    · cases k with
      | zero => simp at hn; omega
      | succ k =>
        simp only [depth_add, depth_mul]
        have hk : (n + 1) / 2 - 1 + 1 ≤ 2 ^ k ∧ n - (n + 1) / 2 + 1 ≤ 2 ^ k := by
          rw [pow_succ] at hn; omega
        obtain ⟨h1, h2⟩ := depth_gpTree_le ha hb k lo ((n + 1) / 2 - 1) hk.1
        obtain ⟨h3, h4⟩ := depth_gpTree_le ha hb k (lo + (n + 1) / 2) (n - (n + 1) / 2) hk.2
        omega

/-! ### The carry of `A + B` -/

lemma val_mod_pow {L k : ℕ} (hk : k ≤ L) (a : ℕ → ZMod 2) : val L a % 2 ^ k = val k a := by
  induction L, hk using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (val_lt k a)
  | succ L hkL ih =>
    rw [val_succ, show (a L).val * 2 ^ L = 2 ^ k * ((a L).val * 2 ^ (L - k)) by
      rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hkL], Nat.add_mul_mod_self_left, ih]

/-- One step of the ripple: the carry into `k + 1` is `maj(a_k, b_k, carry into k)`. -/
lemma carry_succ (a b : ℕ → ZMod 2) (k : ℕ) :
    (((val (k + 1) a + val (k + 1) b) / 2 ^ (k + 1) : ℕ) : ZMod 2) =
      maj (a k) (b k) (((val k a + val k b) / 2 ^ k : ℕ) : ZMod 2) := by
  have hA := val_lt k a; have hB := val_lt k b
  set u := 2 ^ k with hu
  have hu0 : 0 < u := by positivity
  set C := (val k a + val k b) / u
  have hC : C ≤ 1 := by
    have : val k a + val k b < 2 * u := by omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by linarith))
  have hsplit : u * C + (val k a + val k b) % u = val k a + val k b := Nat.div_add_mod _ _
  have hr := Nat.mod_lt (val k a + val k b) hu0
  rw [val_succ, val_succ, pow_succ]
  set x := (a k).val; set y := (b k).val
  have hx : x ≤ 1 := by have := ZMod.val_lt (a k); simp only [x]; omega
  have hy : y ≤ 1 := by have := ZMod.val_lt (b k); simp only [y]; omega
  have e : (val k a + x * u + (val k b + y * u)) / (u * 2) = (x + y + C) / 2 := by
    rw [← Nat.div_div_eq_div_mul]
    have : val k a + x * u + (val k b + y * u) =
        (val k a + val k b) % u + u * (x + y + C) := by nlinarith [hsplit]
    rw [this, Nat.add_mul_div_left _ _ hu0, Nat.div_eq_of_lt hr, zero_add]
  rw [e]
  have ha : a k = (x : ZMod 2) := (ZMod.natCast_zmod_val (a k)).symm
  have hb : b k = (y : ZMod 2) := (ZMod.natCast_zmod_val (b k)).symm
  rw [ha, hb]
  clear_value C x y
  interval_cases x <;> interval_cases y <;> interval_cases C <;> simp [maj] <;> rfl

/-- **The carry into position `k`** of `A + B` is the chain from carry-in `0`. -/
theorem carry_eq_chain (a b : ℕ → ZMod 2) :
    ∀ k, (((val k a + val k b) / 2 ^ k : ℕ) : ZMod 2) = chain a b 0 k 0
  | 0 => by simp [val, chain]
  | k + 1 => by rw [carry_succ, carry_eq_chain a b k, chain, zero_add]

/-! ### The rounding circuit -/

/-- **Algorithm** (`⌊(A + B)/2^F⌉ mod 2`, `F ≥ 2`): with `x = a_{F−1}`, `y = b_{F−1}` and `c`
the carry into position `F − 1` (`G` of positions `0, …, F − 2`),
`a_F + b_F + x + y + c + x y + c (x + y)`. -/
def rndCirc (F : ℕ) (a b : ℕ → BCirc t) : BCirc t :=
  let x := a (F - 1)
  let y := b (F - 1)
  let c := (gpTree a b 0 (F - 2)).1
  add (add (add (a F) (b F)) (add (add x y) (mul x y))) (add c (mul c (add x y)))

/-- The arithmetic of the rounding step. -/
lemma rnd_arith (A B u : ℕ) (hu : 0 < u) :
    (A + B + u) / (2 * u) % 2 = (A / (2 * u) % 2 + B / (2 * u) % 2 +
      (A / u % 2 + B / u % 2 + 1 + (A % u + B % u) / u) / 2) % 2 := by
  set A2 := A / (2 * u); set B2 := B / (2 * u)
  set xa := A / u % 2; set xb := B / u % 2
  set ra := A % u; set rb := B % u
  have hA : A = 2 * u * A2 + u * xa + ra := by
    have h1 := Nat.div_add_mod A u
    have h2 := Nat.div_add_mod (A / u) 2
    rw [Nat.div_div_eq_div_mul, mul_comm u 2] at h2
    simp only [A2, xa, ra]; nlinarith [h1, h2]
  have hB : B = 2 * u * B2 + u * xb + rb := by
    have h1 := Nat.div_add_mod B u
    have h2 := Nat.div_add_mod (B / u) 2
    rw [Nat.div_div_eq_div_mul, mul_comm u 2] at h2
    simp only [B2, xb, rb]; nlinarith [h1, h2]
  have hra : ra < u := Nat.mod_lt _ hu
  have hrb : rb < u := Nat.mod_lt _ hu
  set C := (ra + rb) / u
  have hC : u * C + (ra + rb) % u = ra + rb := Nat.div_add_mod _ _
  have hr' := Nat.mod_lt (ra + rb) hu
  set s := xa + xb + 1 + C
  have hS : 2 * (s / 2) + s % 2 = s := Nat.div_add_mod _ _
  have hs2 := Nat.mod_lt s two_pos
  have key : A + B + u = 2 * u * (A2 + B2 + s / 2) + (u * (s % 2) + (ra + rb) % u) := by
    have h1 : u * s = u * (2 * (s / 2)) + u * (s % 2) := by rw [← mul_add, hS]
    have h2 : u * s = u * xa + u * xb + u + u * C := by simp only [s]; ring
    rw [hA, hB]; nlinarith [hC, h1, h2]
  have hlt : u * (s % 2) + (ra + rb) % u < 2 * u := by
    have : u * (s % 2) ≤ u * 1 := Nat.mul_le_mul_left u (by omega)
    omega
  rw [key, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, add_zero]
  omega

/-- **Correctness of the rounding circuit** (no promise needed): for bit vectors vanishing
from position `L` on and `F ≥ 2`, `rndCirc F` computes `⌊(A + B)/2^F + 1/2⌋ mod 2`. -/
theorem rndCirc_correct {F L : ℕ} (hF : 2 ≤ F) (x : Fin t → ZMod 2) (a b : ℕ → BCirc t)
    (ha : Vanish L (runV x a)) (hb : Vanish L (runV x b)) :
    (((val L (runV x a) + val L (runV x b) + 2 ^ (F - 1)) / 2 ^ F : ℕ) : ZMod 2) =
      (rndCirc F a b).run x := by
  set a' := runV x a; set b' := runV x b
  set M := max L (F + 1)
  have ext : ∀ v : ℕ → ZMod 2, Vanish L v → val L v = val M v := fun v hv => by
    rw [show M = L + (M - L) by omega, val_mono_of_vanish hv]
  have hM : val L a' = val M a' ∧ val L b' = val M b' := ⟨ext a' ha, ext b' hb⟩
  rw [hM.1, hM.2]
  set u := 2 ^ (F - 1)
  have hu : 0 < u := by positivity
  have h2u : 2 ^ F = 2 * u := by
    simp only [u]; rw [← pow_succ']; congr 1; omega
  rw [h2u, ← ZMod.natCast_mod, rnd_arith _ _ _ hu]
  have hFM : F < M := by omega
  have bitF : ∀ v : ℕ → ZMod 2, val M v / (2 * u) % 2 = (v F).val := fun v => by
    rw [← h2u]; exact val_div_pow_mod_two M v hFM
  have bitF1 : ∀ v : ℕ → ZMod 2, val M v / u % 2 = (v (F - 1)).val := fun v =>
    val_div_pow_mod_two M v (by omega)
  have modF1 : ∀ v : ℕ → ZMod 2, val M v % u = val (F - 1) v := fun v =>
    val_mod_pow (by omega) v
  rw [bitF, bitF, bitF1, bitF1, modF1, modF1]
  have hcarry := carry_eq_chain a' b' (F - 1)
  have hG := run_gpTree x a b 0 (F - 2) 0
  rw [mul_zero, add_zero, show F - 2 + 1 = F - 1 by omega] at hG
  set c := (gpTree a b 0 (F - 2)).1
  simp only [rndCirc, run_add, run_mul]
  rw [ZMod.natCast_mod]
  set C := (val (F - 1) a' + val (F - 1) b') / u
  have hC1 : C ≤ 1 := by
    have := val_lt (F - 1) a'; have := val_lt (F - 1) b'
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have hcC : c.run x = (C : ZMod 2) := by rw [hG, ← hcarry]
  have eF : ∀ v : ℕ → BCirc t, (v F).run x = (((runV x v F).val : ℕ) : ZMod 2) := fun v =>
    (ZMod.natCast_zmod_val _).symm
  have eF1 : ∀ v : ℕ → BCirc t, (v (F - 1)).run x = (((runV x v (F - 1)).val : ℕ) : ZMod 2) :=
    fun v => (ZMod.natCast_zmod_val _).symm
  rw [hcC, eF a, eF b, eF1 a, eF1 b]
  set p := (a' F).val; set q := (b' F).val
  set xa := (a' (F - 1)).val; set xb := (b' (F - 1)).val
  have hxa : xa ≤ 1 := by have := ZMod.val_lt (a' (F - 1)); simp only [xa]; omega
  have hxb : xb ≤ 1 := by have := ZMod.val_lt (b' (F - 1)); simp only [xb]; omega
  clear_value C p q xa xb
  interval_cases xa <;> interval_cases xb <;> interval_cases C <;> push_cast <;> ring_nf <;>
    (generalize (p : ZMod 2) = P; generalize (q : ZMod 2) = Q; revert P Q; decide)

/-- **Depth of the rounding circuit**: with inputs of depth `≤ d` and `F − 1 ≤ 2^k`,
`depth (rndCirc F a b) ≤ d + 2k + 4`. -/
theorem depth_rndCirc_le {d k F : ℕ} (hF : 2 ≤ F) (hk : F - 1 ≤ 2 ^ k) {a b : ℕ → BCirc t}
    (ha : DepthLe d a) (hb : DepthLe d b) : (rndCirc F a b).depth ≤ d + 2 * k + 4 := by
  obtain ⟨h1, -⟩ := depth_gpTree_le ha hb k 0 (F - 2) (by omega)
  simp only [rndCirc, depth_add, depth_mul]
  have := ha F; have := hb F; have := ha (F - 1); have := hb (F - 1)
  omega

end FheSchemes.BCirc
