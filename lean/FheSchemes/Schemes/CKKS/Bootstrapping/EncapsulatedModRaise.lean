/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CKKS.Bootstrapping.ModRaise

/-!
# Encapsulated ModRaise ([BTH22, §3.2, Algorithm 1])

[BTH22, Algorithm 1] keep a dense secret `s` (density `h`) for the whole bootstrapping circuit
and switch to a sparse secret `s̃` (density `h̃ < h`) only around ModRaise:

1. `ct^{s̃}_q ← KeySwitch(ct^s_q, swk^{s→s̃}_{qp})`;
2. `ct^{s̃}_Q ← ModRaise(ct^{s̃}_q, Q)`;
3. `ct^s_Q ← KeySwitch(ct^{s̃}_Q, swk^{s̃→s}_{QP})`.

Hence "the unwanted polynomial `q·I(Y)` depends on the distribution of `s̃`, but the
bootstrapping circuit remains evaluated under `s`" ([BTH22, §3.2]).

Key switching is taken abstractly through its correctness property `KSCorrect` (the phase under
the new key is the phase under the old key plus a key-switching error `e` with `|e_i| ≤ E`,
modulo the ciphertext modulus); its instantiation (hybrid key switching with `P`) is not needed
for this statement. ModRaise of a ciphertext (`modRaiseCt`) lifts both components to `ℤ` and
reads them modulo `Q`.

`encapsulatedModRaise_spec`: the output satisfies `⟨ct_out, (1, s)⟩ = t + e₂ (mod Q)` where
`t ≡ ⟨ct, (1, s)⟩ + e₁ (mod q)` and `t = [t]_q + q·I` with `2|I_i| ≤ h̃ + 2` — the bound on `I`
involves only the sparse `h̃` ([CHKKS18, §5.3] bound from `ModRaise`).
-/

namespace FheSchemes.CKKS.Bootstrapping

open NegacyclicRing Canonical Finset

variable {N : ℕ} [NeZero N]

local notation "π" n => NegacyclicRing.map (N := N) (Int.castRingHom (ZMod n))

/-- **Algorithm** (ModRaise of a ciphertext, [CHKKS18, §5.1]): `(b, a) ↦ ([b]_q, [a]_q) mod Q`. -/
noncomputable def modRaiseCt {q : ℕ} (Q : ℕ) (c : Ct q N) : Ct Q N :=
  ⟨(π Q) (liftZ c.c0), (π Q) (liftZ c.c1)⟩

/-- Lifting is unchanged by ModRaise when `q < Q`. -/
lemma liftZ_map_liftZ {q Q : ℕ} [NeZero q] [Fact (1 < Q)] (hqQ : q < Q) (x : Rq q N) :
    liftZ ((π Q) (liftZ x)) = liftZ x := by
  refine ext_coeff fun i => ?_
  rw [IntLift.coeff_liftZ, coeff_map, IntLift.coeff_liftZ, eq_intCast]
  refine centered_intCast_of_small ?_
  obtain ⟨h1, h2⟩ := centered_mul_two_mem_Ioc (coeff x i)
  have hq : (q : ℤ) < Q := by exact_mod_cast hqQ
  rcases abs_cases (centered (coeff x i)) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h3] <;> omega

/-- **Lemma** ([CHKKS18, §5.1]): ModRaise does not change the phase over `ℤ`. -/
theorem phaseZ_modRaiseCt {q Q : ℕ} [NeZero q] [Fact (1 < Q)] (hqQ : q < Q)
    (S : NegacyclicRing ℤ N) (c : Ct q N) : phaseZ S (modRaiseCt Q c) = phaseZ S c := by
  simp only [phaseZ, modRaiseCt, liftZ_map_liftZ hqQ]

/-- **Definition** (correct key switching from `S` to `S'` at modulus `M` with error `E`). -/
def KSCorrect {M : ℕ} (S S' : NegacyclicRing ℤ N) (ks : Ct M N → Ct M N) (E : ℤ) : Prop :=
  ∀ c, ∃ e k : NegacyclicRing ℤ N, (∀ i, |coeff e i| ≤ E) ∧
    phaseZ S' (ks c) = phaseZ S c + e + (M : NegacyclicRing ℤ N) * k

/-- **Algorithm** ([BTH22, Algorithm 1], Encapsulated ModRaise). -/
noncomputable def encapsulatedModRaise {q Q : ℕ} (ks₁ : Ct q N → Ct q N) (ks₂ : Ct Q N → Ct Q N)
    (c : Ct q N) : Ct Q N :=
  ks₂ (modRaiseCt Q (ks₁ c))

/-- **Theorem** ([BTH22, §3.2]): correctness of Encapsulated ModRaise, with the bound on `I`
depending only on the sparse secret `s̃`. -/
theorem encapsulatedModRaise_spec {q Q : ℕ} [NeZero q] [Fact (1 < q)] [Fact (1 < Q)]
    (hqQ : q < Q) (s s' : NegacyclicRing ℤ N) {h' E₁ E₂ : ℤ}
    (hs' : ∑ i, |coeff s' i| ≤ h') {ks₁ : Ct q N → Ct q N} {ks₂ : Ct Q N → Ct Q N}
    (h₁ : KSCorrect s s' ks₁ E₁) (h₂ : KSCorrect s' s ks₂ E₂) (c : Ct q N) :
    ∃ (t e₁ e₂ k₂ : NegacyclicRing ℤ N),
      (∀ i, |coeff e₁ i| ≤ E₁) ∧ (∀ i, |coeff e₂ i| ≤ E₂) ∧
      (π q) t = (π q) (phaseZ s c + e₁) ∧
      (∀ i, 2 * |modRaiseI q (coeff t) i| ≤ h' + 2) ∧
      phaseZ s (encapsulatedModRaise ks₁ ks₂ c) = t + e₂ + (Q : NegacyclicRing ℤ N) * k₂ := by
  obtain ⟨e₁, k₁, he₁, hk₁⟩ := h₁ c
  obtain ⟨e₂, k₂, he₂, hk₂⟩ := h₂ (modRaiseCt Q (ks₁ c))
  refine ⟨phaseZ s' (ks₁ c), e₁, e₂, k₂, he₁, he₂, ?_, ?_, ?_⟩
  · rw [hk₁, map_add, map_mul, map_natCast, ← map_natCast (algebraMap (ZMod q) (Rq q N)),
      ZMod.natCast_self, map_zero, zero_mul, add_zero]
  · exact fun i => (two_mul_abs_modRaiseI_le s' (ks₁ c) hs' i).1
  · rw [encapsulatedModRaise, hk₂, phaseZ_modRaiseCt hqQ]

end FheSchemes.CKKS.Bootstrapping
