/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.BoolCircuit
import FheSchemes.Common.CarrySaveTree

/-!
# The three-for-two reduction tree as a binary circuit

`Common/CarrySaveTree` builds the three-for-two tree ([DGHV10, §6.2]) on bit vectors over any
commutative ring and proves what it computes. To bound the *depth* of a decryption circuit
([CS15, §4.3]: "adding up to `γ` integers ... can be implemented with a binary circuit of
`O(log γ)` depth") we build the same tree out of `BCirc` gates:

* `bcsSum`, `bcsCarry`, `bcsLevel`, `bcsTree`: the gate-level versions; `runV` evaluates a
  vector of circuits;
* `runV_bcsLevel`, `runV_bcsTree`: evaluating the gate-level tree is the ring-level tree
  (`CarrySave.csLevel`, `CarrySave.csTree`), so every correctness statement transfers;
* `depth_bcsTree`: one level adds `3` to the depth (`a b + b c + c a`), the tree adds
  `3 · lv k` (`lv k ≤ ⌈log_{3/2} k⌉`, `CarrySave.lv_le_ceil_log`).
-/

namespace FheSchemes.BCirc

open CarrySave

variable {t : ℕ}

/-- Evaluate a vector of circuits. -/
def runV {R : Type*} [CommRing R] (x : Fin t → R) (a : ℕ → BCirc t) : ℕ → R :=
  fun i => (a i).run x

/-- All entries have depth `≤ d`. -/
def DepthLe (d : ℕ) (a : ℕ → BCirc t) : Prop := ∀ i, (a i).depth ≤ d

lemma DepthLe.mono {d e : ℕ} {a : ℕ → BCirc t} (h : DepthLe d a) (hde : d ≤ e) : DepthLe e a :=
  fun i => (h i).trans hde

/-- Sum bits as gates: `(a_i + b_i) + c_i`. -/
def bcsSum (a b c : ℕ → BCirc t) : ℕ → BCirc t := fun i => add (add (a i) (b i)) (c i)

/-- Carry bits as gates: `t_0 = 0`, `t_{i+1} = (a_i b_i + b_i c_i) + c_i a_i`. -/
def bcsCarry (a b c : ℕ → BCirc t) : ℕ → BCirc t
  | 0 => zero
  | i + 1 => add (add (mul (a i) (b i)) (mul (b i) (c i))) (mul (c i) (a i))

/-- **Algorithm** (one level of three-for-two adders, as gates). -/
def bcsLevel : List (ℕ → BCirc t) → List (ℕ → BCirc t)
  | a :: b :: c :: rest => bcsSum a b c :: bcsCarry a b c :: bcsLevel rest
  | xs => xs

/-- **Algorithm** (the reduction tree, as gates): `lv k` levels. -/
def bcsTree (xs : List (ℕ → BCirc t)) : List (ℕ → BCirc t) := bcsLevel^[lv xs.length] xs

/-- The two outputs of the tree, padded with `zero`. -/
def bout0 (xs : List (ℕ → BCirc t)) : ℕ → BCirc t := (bcsTree xs).getD 0 fun _ => zero
/-- See `bout0`. -/
def bout1 (xs : List (ℕ → BCirc t)) : ℕ → BCirc t := (bcsTree xs).getD 1 fun _ => zero

variable {R : Type*} [CommRing R]

lemma runV_bcsSum (x : Fin t → R) (a b c : ℕ → BCirc t) :
    runV x (bcsSum a b c) = csSum (runV x a) (runV x b) (runV x c) := rfl

lemma runV_bcsCarry (x : Fin t → R) (a b c : ℕ → BCirc t) :
    runV x (bcsCarry a b c) = csCarry (runV x a) (runV x b) (runV x c) := by
  funext i; cases i <;> simp [runV, bcsCarry, csCarry]

lemma length_bcsLevel : ∀ xs : List (ℕ → BCirc t), (bcsLevel xs).length = lvStep xs.length
  | a :: b :: c :: rest => by
    simp only [bcsLevel, List.length_cons, length_bcsLevel rest, lvStep]; omega
  | [] => by simp [bcsLevel, lvStep]
  | [_] => by simp [bcsLevel, lvStep]
  | [_, _] => by simp [bcsLevel, lvStep]

/-- Evaluating one gate level is one ring level. -/
lemma runV_bcsLevel (x : Fin t → R) : ∀ xs : List (ℕ → BCirc t),
    (bcsLevel xs).map (runV x) = csLevel (xs.map (runV x))
  | a :: b :: c :: rest => by
    simp only [bcsLevel, List.map_cons, runV_bcsSum, runV_bcsCarry, runV_bcsLevel x rest,
      csLevel]
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl

lemma runV_bcsLevel_iterate (x : Fin t → R) (m : ℕ) (xs : List (ℕ → BCirc t)) :
    (bcsLevel^[m] xs).map (runV x) = csLevel^[m] (xs.map (runV x)) := by
  induction m generalizing xs with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, runV_bcsLevel]

/-- Evaluating the gate-level tree is the ring-level tree. -/
theorem runV_bcsTree (x : Fin t → R) (xs : List (ℕ → BCirc t)) :
    (bcsTree xs).map (runV x) = csTree (xs.map (runV x)) := by
  rw [bcsTree, csTree, List.length_map, runV_bcsLevel_iterate]

lemma runV_zero (x : Fin t → R) : runV x (fun _ => (zero : BCirc t)) = 0 := by
  funext i; simp [runV]

lemma runV_getD (x : Fin t → R) (xs : List (ℕ → BCirc t)) (j : ℕ) :
    runV x (xs.getD j fun _ => zero) = (xs.map (runV x)).getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[j]? with
  | none => exact runV_zero x
  | some a => rfl

theorem runV_bout0 (x : Fin t → R) (xs : List (ℕ → BCirc t)) :
    runV x (bout0 xs) = out0 (xs.map (runV x)) := by
  rw [bout0, runV_getD, runV_bcsTree]; rfl

theorem runV_bout1 (x : Fin t → R) (xs : List (ℕ → BCirc t)) :
    runV x (bout1 xs) = out1 (xs.map (runV x)) := by
  rw [bout1, runV_getD, runV_bcsTree]; rfl

/-! ### Depth -/

lemma depthLe_bcsSum {d : ℕ} {a b c : ℕ → BCirc t} (ha : DepthLe d a) (hb : DepthLe d b)
    (hc : DepthLe d c) : DepthLe (d + 3) (bcsSum a b c) := fun i => by
  simp only [bcsSum, depth_add]
  have := ha i; have := hb i; have := hc i
  omega

lemma depthLe_bcsCarry {d : ℕ} {a b c : ℕ → BCirc t} (ha : DepthLe d a) (hb : DepthLe d b)
    (hc : DepthLe d c) : DepthLe (d + 3) (bcsCarry a b c) := fun i => by
  cases i with
  | zero => simp [bcsCarry]
  | succ i =>
    simp only [bcsCarry, depth_add, depth_mul]
    have := ha i; have := hb i; have := hc i
    omega

lemma depthLe_bcsLevel {d : ℕ} : ∀ xs : List (ℕ → BCirc t), (∀ a ∈ xs, DepthLe d a) →
    ∀ a ∈ bcsLevel xs, DepthLe (d + 3) a
  | a :: b :: c :: rest, h => by
    have ha := h a (by simp); have hb := h b (by simp); have hc := h c (by simp)
    have hr := depthLe_bcsLevel rest fun x hx => h x (by simp [hx])
    intro x hx
    simp only [bcsLevel, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact depthLe_bcsSum ha hb hc
    · exact depthLe_bcsCarry ha hb hc
    · exact hr x hx
  | [], _ => by simp [bcsLevel]
  | [a], h => fun x hx => (h x (by simpa [bcsLevel] using hx)).mono (by omega)
  | [a, b], h => fun x hx => (h x (by simpa [bcsLevel] using hx)).mono (by omega)

lemma depthLe_bcsLevel_iterate {d : ℕ} (m : ℕ) (xs : List (ℕ → BCirc t))
    (h : ∀ a ∈ xs, DepthLe d a) : ∀ a ∈ bcsLevel^[m] xs, DepthLe (d + 3 * m) a := by
  induction m generalizing d xs with
  | zero => simpa using h
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    intro a ha
    exact (ih _ (depthLe_bcsLevel xs h) a ha).mono (by omega)

/-- **Depth of the tree**: inputs of depth `≤ d` give outputs of depth `≤ d + 3·lv k`. -/
theorem depthLe_bout {d : ℕ} (xs : List (ℕ → BCirc t)) (h : ∀ a ∈ xs, DepthLe d a) :
    DepthLe (d + 3 * lv xs.length) (bout0 xs) ∧ DepthLe (d + 3 * lv xs.length) (bout1 xs) := by
  have hT := depthLe_bcsLevel_iterate (lv xs.length) xs h
  have hz : DepthLe (d + 3 * lv xs.length) (fun _ => (zero : BCirc t)) := fun _ => by simp
  have hg : ∀ j, DepthLe (d + 3 * lv xs.length)
      ((bcsTree xs).getD j fun _ => zero) := fun j => by
    rw [List.getD_eq_getElem?_getD]
    cases hj : (bcsTree xs)[j]? with
    | none => exact hz
    | some a => exact hT a (List.mem_of_getElem? hj)
  exact ⟨hg 0, hg 1⟩

end FheSchemes.BCirc
