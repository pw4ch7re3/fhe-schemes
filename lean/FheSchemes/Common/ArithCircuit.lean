/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import Mathlib

/-!
# Arithmetic circuits with reduction after every gate

[CMNT11, §3.1]: "Evaluate and Decrypt: same as in the original scheme, except that
ciphertexts are reduced modulo `x_0` after addition and multiplication." An arithmetic
circuit is a tree of addition and multiplication gates over `t` inputs; `evalRed red`
evaluates it over the integers and applies `red` after every gate.

`evalRed_cast`: if `red z ≡ z (mod n)` for all `z`, then the result is congruent mod `n` to
the polynomial `toPoly` evaluated over the integers (no reduction).
-/

namespace FheSchemes

/-- **Definition** (arithmetic circuit with `t` inputs, [DGHV10, §3], [CMNT11, §3.1]). -/
inductive ACirc (t : ℕ) where
  | input (i : Fin t)
  | add (a b : ACirc t)
  | mul (a b : ACirc t)

namespace ACirc

variable {t : ℕ}

/-- The polynomial the circuit computes. -/
noncomputable def toPoly : ACirc t → MvPolynomial (Fin t) ℤ
  | input i => MvPolynomial.X i
  | add a b => a.toPoly + b.toPoly
  | mul a b => a.toPoly * b.toPoly

/-- **Algorithm** (gate-by-gate evaluation with reduction `red` after every gate). -/
def evalRed (red : ℤ → ℤ) (c : Fin t → ℤ) : ACirc t → ℤ
  | input i => c i
  | add a b => red (a.evalRed red c + b.evalRed red c)
  | mul a b => red (a.evalRed red c * b.evalRed red c)

/-- Reduction after every gate does not change the result modulo `n`. -/
theorem evalRed_cast {n : ℕ} (red : ℤ → ℤ) (hred : ∀ z, (red z : ZMod n) = z) (c : Fin t → ℤ) :
    ∀ C : ACirc t, (C.evalRed red c : ZMod n) = ((MvPolynomial.eval c C.toPoly : ℤ) : ZMod n)
  | input i => by simp [evalRed, toPoly]
  | add a b => by
    simp only [evalRed, toPoly, hred, map_add, Int.cast_add, evalRed_cast red hred c a,
      evalRed_cast red hred c b]
  | mul a b => by
    simp only [evalRed, toPoly, hred, map_mul, Int.cast_mul, evalRed_cast red hred c a,
      evalRed_cast red hred c b]

end ACirc

end FheSchemes
