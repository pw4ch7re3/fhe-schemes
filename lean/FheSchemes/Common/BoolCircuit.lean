/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Binary circuits and their depth

[CS15, Definition 5] speaks of "any depth `L` binary circuit `C`": a circuit of addition and
multiplication gates mod 2 on input bits. We represent a circuit with `t` inputs by its
expression tree (`BCirc t`): an input wire, the constant `0`, or an add/mul gate on two
sub-circuits. Sharing is irrelevant for what a circuit computes and for its depth (the longest
input-to-output path), which is what [CS15, Theorem 4] bounds.

* `BCirc.eval z fa fm x C`: evaluation in any type with a zero and two binary operations —
  on bits (`ZMod 2`) this is what the circuit computes (`BCirc.run`), on ciphertexts it is a
  scheme's Evaluate.
* `BCirc.depth`.
-/

namespace FheSchemes

/-- **Definition** (a binary circuit with `t` input wires). -/
inductive BCirc (t : ℕ)
  | inp (i : Fin t)
  | zero
  | add (a b : BCirc t)
  | mul (a b : BCirc t)
  deriving Inhabited

namespace BCirc

variable {t : ℕ}

/-- Evaluation with a zero and two operations. -/
def eval {α : Type*} (z : α) (fa fm : α → α → α) (x : Fin t → α) : BCirc t → α
  | inp i => x i
  | zero => z
  | add a b => fa (eval z fa fm x a) (eval z fa fm x b)
  | mul a b => fm (eval z fa fm x a) (eval z fa fm x b)

/-- **Definition** (what the circuit computes, in a commutative ring; for bits, `ZMod 2`). -/
def run {R : Type*} [CommRing R] (C : BCirc t) (x : Fin t → R) : R := eval 0 (· + ·) (· * ·) x C

@[simp] lemma run_inp {R : Type*} [CommRing R] (i : Fin t) (x : Fin t → R) : (inp i).run x = x i := rfl
@[simp] lemma run_zero {R : Type*} [CommRing R] (x : Fin t → R) : (zero : BCirc t).run x = 0 := rfl
@[simp] lemma run_add {R : Type*} [CommRing R] (a b : BCirc t) (x : Fin t → R) :
    (add a b).run x = a.run x + b.run x := rfl
@[simp] lemma run_mul {R : Type*} [CommRing R] (a b : BCirc t) (x : Fin t → R) :
    (mul a b).run x = a.run x * b.run x := rfl

/-- **Definition** (depth: the longest path from an input to the output). -/
def depth : BCirc t → ℕ
  | inp _ => 0
  | zero => 0
  | add a b => max a.depth b.depth + 1
  | mul a b => max a.depth b.depth + 1

@[simp] lemma depth_inp (i : Fin t) : (inp i).depth = 0 := rfl
@[simp] lemma depth_zero : (zero : BCirc t).depth = 0 := rfl
@[simp] lemma depth_add (a b : BCirc t) : (add a b).depth = max a.depth b.depth + 1 := rfl
@[simp] lemma depth_mul (a b : BCirc t) : (mul a b).depth = max a.depth b.depth + 1 := rfl

/-- Relabel the inputs. -/
def rename {s : ℕ} (f : Fin t → Fin s) : BCirc t → BCirc s
  | inp i => inp (f i)
  | zero => zero
  | add a b => add (rename f a) (rename f b)
  | mul a b => mul (rename f a) (rename f b)

lemma eval_rename {α : Type*} {s : ℕ} (z : α) (fa fm : α → α → α) (f : Fin t → Fin s)
    (x : Fin s → α) (C : BCirc t) : (rename f C).eval z fa fm x = C.eval z fa fm (x ∘ f) := by
  induction C with
  | inp i => rfl
  | zero => rfl
  | add a b iha ihb => simp only [rename, eval, iha, ihb]
  | mul a b iha ihb => simp only [rename, eval, iha, ihb]

lemma depth_rename {s : ℕ} (f : Fin t → Fin s) (C : BCirc t) : (rename f C).depth = C.depth := by
  induction C with
  | inp i => rfl
  | zero => rfl
  | add a b iha ihb => simp only [rename, depth, iha, ihb]
  | mul a b iha ihb => simp only [rename, depth, iha, ihb]

/-- A ring homomorphism commutes with `run`. -/
lemma map_run {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (C : BCirc t)
    (x : Fin t → R) : φ (C.run x) = C.run (φ ∘ x) := by
  induction C with
  | inp i => rfl
  | zero => simp
  | add a b iha ihb => simp [iha, ihb]
  | mul a b iha ihb => simp [iha, ihb]

end BCirc

end FheSchemes
