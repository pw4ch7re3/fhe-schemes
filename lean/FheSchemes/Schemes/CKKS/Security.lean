/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CKKS.Algorithms
import FheSchemes.Common.Crypto.HE

/-!
# CKKS is not IND-CPA^D: the linear key-recovery attack ([LM21, §4.1, Theorem 1])

[LM21, §4.1]: the adversary asks for an encryption `ct = (b, a)` (here `c = (c₀, c₁)` with
`Dec(c) = c₀ + c₁·s`), then for its decryption `m'`, and "the linear equation becomes an
equation `a·s = c` in the cyclotomic ring modulo `q`, which can be solved (even using a single
ciphertext) by computing the (ring) inverse of `a`" ([LM21, Eq. (2)]).
[LM21, Theorem 1] assumes that the adversary sees `Dec_sk(ct)` exactly, i.e.
`Encode(Decode(Dec_sk(ct))) = Dec_sk(ct)`; we therefore take the message space of the scheme to
be the decrypted ring elements `R_q` (`Dec(c) = c₀ + c₁·s`, [CKKS17, §3.4]).

## Main results

* `recoverKey_eq` ([LM21, Eq. (2)]): if `c₁` is a unit, `c₁⁻¹·(Dec_s(c) - c₀) = s`;
* `indcpaDAdv_attack` ([LM21, Theorem 1], distinguishing form): the adversary
  `E(x, x)`, `D(0)`, recover `s`, `E(m₀, m₁)`, decrypt with the recovered key and apply a test
  `f`, has IND-CPA^D advantage `1` whenever the first ciphertext's `c₁` is a unit and `f`
  separates decryptions of `m₀` and `m₁` (e.g. noise below half their distance). For prime `q`,
  [LM21] notes that a random `a` is a unit with probability close to `1`; the bound
  `Pr[a ∉ R_q^×] ≤ N/q` is `NegacyclicRing.card_nonunit_div_le` (`Common/NegacyclicRingUnits`).
-/

namespace FheSchemes.CKKS

open PMF

variable {q N : ℕ}

/-- **Algorithm** ([LM21, Eq. (2)]). `s' = c₁⁻¹·(m' - c₀)`. -/
noncomputable def recoverKey (c : Ct q N) (m' : Rq q N) : Rq q N := Ring.inverse c.c1 * (m' - c.c0)

/-- **Theorem** ([LM21, Eq. (2)]). If `c₁` is a unit, the key is recovered from one decryption. -/
theorem recoverKey_eq {s : Rq q N} {c : Ct q N} (hu : IsUnit c.c1) :
    recoverKey c (c.c0 + c.c1 * s) = s := by
  rw [recoverKey, add_sub_cancel_left, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

lemma bind_congr_support {α β : Type*} {p : PMF α} {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).2 ha, zero_mul, zero_mul]

variable {PK EK G : Type*}

/-- **Definition** (the attacker of [LM21, §4.1]). -/
noncomputable def attacker (x m₀ m₁ : Rq q N) (f : Rq q N → Bool) :
    CPADAdversary PK EK (Rq q N) (Ct q N) G :=
  fun _ _ => PMF.pure <|
    .enc x x fun c => .dec 0 fun r =>
      match r with
      | none => .guess (PMF.pure false)
      | some m' => .enc m₀ m₁ fun c' => .guess (PMF.pure (f (c'.c0 + c'.c1 * recoverKey c m')))

/-- **Theorem** ([LM21, Theorem 1], distinguishing form). Let `E` be a homomorphic scheme with
CKKS decryption `Dec_s(c) = c₀ + c₁·s`. If, for every key, every encryption of `x` has a unit
`c₁`, and `f` returns `false` on decryptions of encryptions of `m₀` and `true` on those of `m₁`,
then `attacker x m₀ m₁ f` has IND-CPA^D advantage `1`. -/
theorem indcpaDAdv_attack (E : HEScheme PK (Rq q N) EK (Rq q N) (Ct q N) G)
    (hdec : ∀ s c, E.dec s c = c.c0 + c.c1 * s) (x m₀ m₁ : Rq q N) (f : Rq q N → Bool)
    (hu : ∀ k ∈ E.keyGen.support, ∀ c ∈ (E.enc k.1 x).support, IsUnit c.c1)
    (hf₀ : ∀ k ∈ E.keyGen.support, ∀ c ∈ (E.enc k.1 m₀).support, f (E.dec k.2.1 c) = false)
    (hf₁ : ∀ k ∈ E.keyGen.support, ∀ c ∈ (E.enc k.1 m₁).support, f (E.dec k.2.1 c) = true) :
    indcpaDAdv E (attacker (G := G) x m₀ m₁ f) = 1 := by
  have hexp : ∀ b, indcpaDExp E (attacker (G := G) x m₀ m₁ f) b = PMF.pure b := by
    intro b
    rw [indcpaDExp]
    conv_rhs => rw [← PMF.bind_const E.keyGen (PMF.pure b)]
    refine bind_congr_support fun k hk => ?_
    simp only [attacker, PMF.pure_bind, runOracles, ite_self]
    conv_rhs => rw [← PMF.bind_const (E.enc k.1 x) (PMF.pure b)]
    refine bind_congr_support fun c hc => ?_
    simp only [List.nil_append, List.getElem?_cons_zero, ite_true]
    rw [hdec, recoverKey_eq (hu k hk c hc)]
    conv_rhs => rw [← PMF.bind_const (E.enc k.1 (if b = true then m₁ else m₀)) (PMF.pure b)]
    refine bind_congr_support fun c' hc' => ?_
    rw [← hdec]
    cases b
    · simp only [Bool.false_eq_true, ite_false] at hc'; rw [hf₀ k hk c' hc']
    · simp only [ite_true] at hc'; rw [hf₁ k hk c' hc']
  simp [indcpaDAdv, hexp, probTrue]

end FheSchemes.CKKS
