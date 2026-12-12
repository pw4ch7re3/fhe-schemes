/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CKKS.Bootstrapping.EncapsulatedModRaise
import FheSchemes.Schemes.CKKS.KeySwitch

/-!
# Encapsulated ModRaise with the key switching of [BTH22, §2]  ([BTH22, §3.2, Algorithm 1])

`CKKS.Bootstrapping.encapsulatedModRaise_spec` takes the two key switchings through their
correctness property `KSCorrect`. Here that property is discharged for the concrete
`KeySwitch` of [BTH22, §2] (`CKKS.keySwitch`, special modulus `P`, base-`ω` decomposition):

* `keySwitch_ksCorrect` : `KeySwitch` with `swk^{S→S'}_{P·M}` satisfies `KSCorrect S S'` with
  error bound `⌊ksBound⌋`;
* `encapsulatedModRaise_bth22` : [BTH22, Algorithm 1] with `swk^{s→s̃}_{qp}` and
  `swk^{s̃→s}_{QP}` ([BTH22, §3.2]: "Let `swk^{s→s̃}_{qp}` be a switching key at modulus `qp`
  … `swk^{s̃→s}_{QP}` … at modulus `QP`"): the output phase under `s` is `t + e₂ (mod Q)` where
  `t ≡ ⟨ct, (1, s)⟩ + e₁ (mod q)`, `t = [t]_q + q·I` and `2|I_i| ≤ h̃ + 2`.
-/

namespace FheSchemes.CKKS.Bootstrapping

open NegacyclicRing Canonical

variable {N : ℕ} [NeZero N]

local notation "π" n => NegacyclicRing.map (N := N) (Int.castRingHom (ZMod n))

/-- **Theorem.** The key switching of [BTH22, §2] is a correct key switching (`KSCorrect`) with
error `⌊ksBound⌋`. -/
theorem keySwitch_ksCorrect {M P ω β : ℕ} [NeZero M] [NeZero P] [Fact (1 < M)]
    [Fact (1 < P * M)] (hω : M ≤ ω ^ β) (hω0 : 0 < ω) {S S' : NegacyclicRing ℤ N}
    {E : Fin β → NegacyclicRing ℤ N} {h Be : ℝ} (hS' : canNorm S' ≤ h)
    (hE : ∀ j, canNorm (E j) ≤ Be) (a : Fin β → Rq (P * M) N) :
    KSCorrect S S' (keySwitch P ω β (swkGen P ω β ((π (P * M)) S) ((π (P * M)) S') a
      (fun j => (π (P * M)) (E j)))) ⌊ksBound N P ω β Be h⌋ := by
  intro c
  obtain ⟨e, k, he, hk⟩ := keySwitch_phase hω hω0 hS' hE a c
  refine ⟨e, k, fun i => ?_, hk⟩
  rw [abs_le]
  have h1 := he i
  rw [abs_le] at h1
  constructor
  · have : -(ksBound N P ω β Be h) ≤ ((coeff e i : ℤ) : ℝ) := h1.1
    have h2 : (-(coeff e i) : ℤ) ≤ ⌊ksBound N P ω β Be h⌋ :=
      Int.le_floor.2 (by push_cast; linarith)
    omega
  · exact Int.le_floor.2 h1.2

/-- **Theorem** ([BTH22, §3.2, Algorithm 1] with the key switching of [BTH22, §2]). For
`swk₁ = swk^{s→s̃}_{p·q}` (errors `‖e_j‖^can ≤ B₁`, `‖s̃‖^can ≤ h̃'`) and
`swk₂ = swk^{s̃→s}_{P·Q}` (errors `‖e'_j‖^can ≤ B₂`, `‖s‖^can ≤ h'`), Encapsulated ModRaise maps
`ct` at modulus `q` to a ciphertext at modulus `Q` whose phase under `s` is `t + e₂ (mod Q)`, with
`t ≡ ⟨ct, (1, s)⟩ + e₁ (mod q)`, `|e₁_i| ≤ ⌊ksBound₁⌋`, `|e₂_i| ≤ ⌊ksBound₂⌋`, and the ModRaise
overflow `I` of `t` bounded through the sparse key only: `2|I_i| ≤ h̃ + 2` where `‖s̃‖₁ ≤ h̃`. -/
theorem encapsulatedModRaise_bth22 {q Q p P ω β ω' β' : ℕ} [NeZero q] [NeZero Q] [NeZero p]
    [NeZero P] [Fact (1 < q)] [Fact (1 < Q)] [Fact (1 < p * q)] [Fact (1 < P * Q)]
    (hqQ : q < Q) (hω : q ≤ ω ^ β) (hω0 : 0 < ω) (hω' : Q ≤ ω' ^ β') (hω0' : 0 < ω')
    (s s' : NegacyclicRing ℤ N) {hs hs' B₁ B₂ : ℝ} (hsc : canNorm s ≤ hs)
    (hs'c : canNorm s' ≤ hs') {hw : ℤ} (hs'1 : ∑ i, |coeff s' i| ≤ hw)
    {E₁ : Fin β → NegacyclicRing ℤ N} {E₂ : Fin β' → NegacyclicRing ℤ N}
    (hE₁ : ∀ j, canNorm (E₁ j) ≤ B₁) (hE₂ : ∀ j, canNorm (E₂ j) ≤ B₂)
    (a₁ : Fin β → Rq (p * q) N) (a₂ : Fin β' → Rq (P * Q) N) (c : Ct q N) :
    ∃ (t e₁ e₂ k₂ : NegacyclicRing ℤ N),
      (∀ i, |coeff e₁ i| ≤ ⌊ksBound N p ω β B₁ hs'⌋) ∧
      (∀ i, |coeff e₂ i| ≤ ⌊ksBound N P ω' β' B₂ hs⌋) ∧
      (π q) t = (π q) (phaseZ s c + e₁) ∧
      (∀ i, 2 * |modRaiseI q (coeff t) i| ≤ hw + 2) ∧
      phaseZ s (encapsulatedModRaise
          (keySwitch p ω β (swkGen p ω β ((π (p * q)) s) ((π (p * q)) s') a₁
            (fun j => (π (p * q)) (E₁ j))))
          (keySwitch P ω' β' (swkGen P ω' β' ((π (P * Q)) s') ((π (P * Q)) s) a₂
            (fun j => (π (P * Q)) (E₂ j)))) c)
        = t + e₂ + (Q : NegacyclicRing ℤ N) * k₂ :=
  encapsulatedModRaise_spec hqQ s s' hs'1 (keySwitch_ksCorrect hω hω0 hs'c hE₁ a₁)
    (keySwitch_ksCorrect hω' hω0' hsc hE₂ a₂) c

end FheSchemes.CKKS.Bootstrapping
