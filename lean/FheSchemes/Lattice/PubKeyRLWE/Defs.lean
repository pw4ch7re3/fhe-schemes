/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Lattice.RLWE.Defs

/-!
# Degree-1 RLWE ciphertexts `(c₀, c₁)` and their evaluation at the secret key

BGV and BFV write a ciphertext as `ct = (c₀, c₁) ∈ R_Q²`, "a degree 1 polynomial whose
coefficients lie in `R_Q`", and evaluate it at the secret key: `ct(s) = c₀ + c₁·s`
([KPZ21, §2.2.1–2.2.2]). [KPZ21, Appendix A] views BGV and BFV as two modes of one scheme;
this file and `Lattice.PubKeyRLWE.Algorithms` are that shared part.

This is the same object as `RLWE.Ciphertext` (`(a, b)` with phase `b - a·s`) under
`(c₀, c₁) = (b, -a)`; see `eval_eq_phase`.
-/

namespace FheSchemes.PubKeyRLWE

/-- **Definition** (degree-1 ciphertext, [KPZ21, §2.2.1]). `ct = (c₀, c₁) ∈ R_Q²`. -/
@[ext] structure Ct (Q N : ℕ) where
  /-- the constant coefficient `c₀` -/
  c0 : Rq Q N
  /-- the linear coefficient `c₁` -/
  c1 : Rq Q N

variable {Q N : ℕ}

/-- **Definition** (evaluation at the key, [KPZ21, §2.2.1]). `ct(s) = c₀ + c₁·s ∈ R_Q`. -/
noncomputable def eval (s : Rq Q N) (ct : Ct Q N) : Rq Q N := ct.c0 + ct.c1 * s

/-- `ct(s)` is the RLWE phase of `(a, b) = (-c₁, c₀)`. -/
lemma eval_eq_phase (s : Rq Q N) (ct : Ct Q N) :
    eval s ct = RLWE.phase s ⟨-ct.c1, ct.c0⟩ := by
  simp [eval, RLWE.phase]

/-- **Definition** (degree-2 ciphertext, [KPZ21, §2.2.1]: "`ct_mult = (…) ∈ R_Q³` is a degree-2
ciphertext"). -/
@[ext] structure Ct2 (Q N : ℕ) where
  /-- the coefficient of `1` -/
  d0 : Rq Q N
  /-- the coefficient of `s` -/
  d1 : Rq Q N
  /-- the coefficient of `s²` -/
  d2 : Rq Q N

/-- **Definition** (evaluation of a degree-2 ciphertext). `ct(s) = d₀ + d₁·s + d₂·s²`. -/
noncomputable def eval2 (s : Rq Q N) (ct : Ct2 Q N) : Rq Q N := ct.d0 + ct.d1 * s + ct.d2 * s ^ 2

end FheSchemes.PubKeyRLWE
