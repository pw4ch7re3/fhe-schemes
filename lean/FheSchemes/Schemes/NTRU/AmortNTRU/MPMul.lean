/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.NTRU.AmortNTRU.Ops

/-!
# Lin–Wu amortized NTRU bootstrapping: `MPMul` ([LW26, §4.1, Algorithm 1])

A list `c = (c_0, …, c_{n−1})` of accumulators with `c_t` encrypting `Δ·X^{u_t}`
(`u ∈ ℤ_{2N}^n`) is multiplied by a monomial `X^v` of the *list* ring `ℤ_{2N}[Y]/(Y^n+1)`:
the output encrypts the coefficient vector of `u ⊙ Y^v`, i.e. `negShift^[v] u`. The shift
`v = Σ_i v_i 2^i` is applied bit by bit ([LW26, §4.1] "Decomposition of the shift"); round `i`
rotates the list by `2^i`, applying the automorphism key switching to the `2^i` wrapped entries
(their exponents are negated), and keeps or takes the rotated entry with `bsk^rot_{i}`
encrypting `v_i`.

* `rotList`, `rotList_neg` : the list rotation of [LW26, §4.1] "Power-of-two list rotation";
  on exponents it is `negShift^[s]`.
* `mpRound`, `mpmul` : [LW26, Algorithm 1] (lines 2–4 for `t < 2^i`, lines 5–7 for `t ≥ 2^i`).
* `isNtru_mpmul` : correctness. With input noise `E`, an `ACC.EncV` noise bound `E_B` and an
  automorphism-key noise bound `E_K`, the output noise is at most
  `E + ℓ_pos·ℓ N (L−1) E_B + ℓ_aut N (L_aut−1) E_K` when `v < n`: each output entry passes
  through at most one automorphism key switching on its selected path. This is the worst-case
  form of [LW26, §5.4] `E_MPMul ≤ ℓ_pos·ΔE_ep + E_ks^aut`.

As in `AmortNTRU.Ops`, the accumulators are in the base-scheme form `f_Q c_t = Δ X^{u_t} + e`
(see `AmortNTRU.Bootstrap` for why the paper's `ACC.EncS` form fails at line 3).
-/

namespace FheSchemes.NTRU.AmortNTRU

open NegacyclicRing NTRU NTRUnu

variable {Q N n : ℕ} [NeZero N] [NeZero n]

omit [NeZero n] in
lemma isNtru_self {f : Rz N} (x : Rq Q N) : IsNtru f x (red Q f * x) 0 :=
  ⟨0, by simp, by simp⟩

/-- **Definition** ([LW26, §4.1] "Power-of-two list rotation"). Entry `t` of the list rotated
by `s` is `c_{t−s}` if `s ≤ t`, and `φ(c_{n−s+t})` for the wrapped entries `t < s`. -/
def rotList {α : Type*} (φ : α → α) (s : Fin n) (c : Fin n → α) : Fin n → α :=
  fun t => if (s : ℕ) ≤ t then c (t - s) else φ (c (t - s))

omit [NeZero N] in
/-- On exponent vectors the list rotation is multiplication by `Y^s` in `ℤ_{2N}[Y]/(Y^n+1)`. -/
theorem rotList_neg (s : Fin n) (u : Fin n → ZMod (2 * N)) :
    rotList Neg.neg s u = negShift^[s] u := by
  funext t
  rw [negShift_iterate_apply, rotList, negSign]
  split_ifs <;> simp

omit [NeZero N] [NeZero n] in
lemma val_sub_of_le {s t : Fin n} (h : (s : ℕ) ≤ t) : ((t - s : Fin n) : ℕ) = t - s := by
  rw [Fin.sub_def]; simp only
  rw [show n - (s : ℕ) + t = (t - s) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

omit [NeZero N] [NeZero n] in
lemma val_sub_of_lt {s t : Fin n} (h : (t : ℕ) < s) : ((t - s : Fin n) : ℕ) = n - s + t := by
  rw [Fin.sub_def]; simp only
  rw [Nat.mod_eq_of_lt (by omega)]

/-- **Algorithm** ([LW26, Algorithm 1], one iteration `i` with `s = 2^i`). Lines 3–4 (`t < s`):
`ĉ_t = (Automorphism(c_{n−s+t}) − c_t) ⊡ bsk + c_t`; lines 6–7 (`t ≥ s`):
`ĉ_t = (c_{t−s} − c_t) ⊡ bsk + c_t`. -/
noncomputable def mpRound (L : ℕ) {ℓ : ℕ} (LK : ℕ) {ℓK : ℕ} (K : Fin ℓK → Rq Q N)
    (B : Fin ℓ → Rq Q N) (s : Fin n) (c : Fin n → Rq Q N) : Fin n → Rq Q N :=
  fun t => select L B (c t) (rotList (autKS LK K) s c t)

/-- **Algorithm** ([LW26, Algorithm 1]), the first `i` iterations. -/
noncomputable def mpmulAux (L : ℕ) {ℓ ℓp : ℕ} (LK : ℕ) {ℓK : ℕ} (K : Fin ℓK → Rq Q N)
    (B : Fin ℓp → Fin ℓ → Rq Q N) (c : Fin n → Rq Q N) : ℕ → Fin n → Rq Q N
  | 0 => c
  | i + 1 =>
    if h : i < ℓp then mpRound L LK K (B ⟨i, h⟩) (Fin.ofNat n (2 ^ i)) (mpmulAux L LK K B c i)
    else mpmulAux L LK K B c i

/-- **Algorithm** ([LW26, Algorithm 1] `MPMul(c, bsk^rot_j, ksk^aut)`). -/
noncomputable def mpmul (L : ℕ) {ℓ ℓp : ℕ} (LK : ℕ) {ℓK : ℕ} (K : Fin ℓK → Rq Q N)
    (B : Fin ℓp → Fin ℓ → Rq Q N) (c : Fin n → Rq Q N) : Fin n → Rq Q N :=
  mpmulAux L LK K B c ℓp

/-- **Definition** ([LW26, §4.1] `Decomp(v)`). The `i`-th binary digit of `v`. -/
def vbit (v i : ℕ) : Bool := decide (v / 2 ^ i % 2 = 1)

omit [NeZero N] [NeZero n] in
lemma mod_two_pow_succ (v i : ℕ) :
    v % 2 ^ (i + 1) = v % 2 ^ i + (if vbit v i then 2 ^ i else 0) := by
  rw [Nat.mod_pow_succ, vbit]
  rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ i) with h | h <;> simp [h]

/-- The invariant of `MPMul` after `i` rounds: entry `t` encrypts `Δ X^{(Y^{v mod 2^i} u)_t}` and
has passed through a key switching iff it has wrapped (`t < v mod 2^i`). -/
theorem isNtru_mpmulAux [Fact (1 < Q)] {L ℓ ℓp LK ℓK : ℕ} (hL : 0 < L) (hQ : Q ≤ L ^ ℓ)
    (hLK : 0 < LK) (hQK : Q ≤ LK ^ ℓK) {f : Rz N} {K : Fin ℓK → Rq Q N} {EK : ℤ}
    (hK : IsGadget LK f K (red Q (autNeg f)) EK) {v : ℕ} (hv : v < n)
    {B : Fin ℓp → Fin ℓ → Rq Q N} {EB : ℤ}
    (hB : ∀ i, IsGadget L f (B i) (red Q f * red Q (bit (vbit v i))) EB)
    {Δ : ℤ} {c : Fin n → Rq Q N} {u : Fin n → ZMod (2 * N)} {E : ℤ}
    (hc : ∀ t, IsNtru f (c t) (accMsg Q Δ (u t)) E) :
    ∀ i, i ≤ ℓp → ∀ t, IsNtru f (mpmulAux L LK K B c i t)
      (accMsg Q Δ ((negShift^[v % 2 ^ i] u) t))
      (E + i * (ℓ * (N * (L - 1) * EB)) +
        if (t : ℕ) < v % 2 ^ i then ℓK * (N * (LK - 1) * EK) else 0) := by
  intro i
  induction i with
  | zero =>
    intro _ t
    simpa [mpmulAux, Nat.mod_one] using hc t
  | succ i ih =>
    intro hi t
    have hi' : i < ℓp := hi
    set gB : ℤ := ℓ * (N * (L - 1) * EB)
    set gK : ℤ := ℓK * (N * (LK - 1) * EK)
    have hsel := fun c₁ W₁ E₁ (h₁ : IsNtru f c₁ W₁ E₁) =>
      isNtru_select hL hQ (hB ⟨i, hi'⟩) (ih (le_of_lt hi') t) h₁
    simp only [mpmulAux, hi', ↓reduceDIte, mpRound]
    have hmod := mod_two_pow_succ v i
    have ha : v % 2 ^ (i + 1) < n := lt_of_le_of_lt (Nat.mod_le _ _) hv
    cases hb : vbit v i
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero] at hmod
      have := hsel _ _ _ (isNtru_self (f := f) (rotList (autKS LK K) (Fin.ofNat n (2 ^ i))
        (mpmulAux L LK K B c i) t))
      rw [hb] at this
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      rw [hmod]
      refine this.mono_le ?_
      push_cast; linarith
    · simp only [hb, ↓reduceIte] at hmod
      set a := v % 2 ^ i
      have hs : ((Fin.ofNat n (2 ^ i) : Fin n) : ℕ) = 2 ^ i := by
        simp only [Fin.ofNat]; exact Nat.mod_eq_of_lt (by omega)
      set s : Fin n := Fin.ofNat n (2 ^ i)
      -- exponents after the rotation
      have hexp : negShift^[v % 2 ^ (i + 1)] u = rotList Neg.neg s (negShift^[a] u) := by
        rw [rotList_neg, hmod, ← hs, add_comm, Function.iterate_add_apply]
      have hrot : IsNtru f (rotList (autKS LK K) s (mpmulAux L LK K B c i) t)
          (accMsg Q Δ ((negShift^[v % 2 ^ (i + 1)] u) t))
          (E + i * gB + if (t : ℕ) < v % 2 ^ (i + 1) then gK else 0) := by
        rw [hexp]
        by_cases hst : (s : ℕ) ≤ t
        · simp only [rotList, hst, ↓reduceIte]
          have h1 := ih (le_of_lt hi') (t - s)
          rw [val_sub_of_le hst] at h1
          have : ((t : ℕ) - s < a) ↔ ((t : ℕ) < v % 2 ^ (i + 1)) := by rw [hmod, ← hs]; omega
          simp only [this] at h1
          exact h1
        · rw [not_le] at hst
          simp only [rotList, not_le.mpr hst, ↓reduceIte]
          have h1 := ih (le_of_lt hi') (t - s)
          rw [val_sub_of_lt hst] at h1
          have hn1 : ¬ (n - (s : ℕ) + t < a) := by rw [hs]; omega
          have hn2 : (t : ℕ) < v % 2 ^ (i + 1) := by rw [hmod, ← hs]; omega
          simp only [hn1, ↓reduceIte, add_zero] at h1
          have := isNtru_autKS_accMsg hLK hQK hK h1
          simpa [hn2] using this
      have := hsel _ _ _ hrot
      rw [hb] at this
      simp only [↓reduceIte] at this
      refine this.mono_le ?_
      push_cast; linarith

/-- **Theorem** ([LW26, Algorithm 1] correctness, worst case; [LW26, §5.4]
`E_MPMul ≤ ℓ_pos·ΔE_ep + E_ks^aut`). If `v < min(n, 2^{ℓ_pos})`, `bsk^rot_i = ACC.EncV(v_i)`
and every `c_t` encrypts `Δ X^{u_t}` with noise at most `E`, then `MPMul` outputs a list whose
`t`-th entry encrypts `Δ X^{(u ⊙ Y^v)_t}` with noise at most
`E + ℓ_pos ℓ N (L−1) E_B + ℓ_aut N (L_aut − 1) E_K`. -/
theorem isNtru_mpmul [Fact (1 < Q)] {L ℓ ℓp LK ℓK : ℕ} (hL : 0 < L) (hQ : Q ≤ L ^ ℓ)
    (hLK : 0 < LK) (hQK : Q ≤ LK ^ ℓK) {f : Rz N} {K : Fin ℓK → Rq Q N} {EK : ℤ}
    (hK : IsGadget LK f K (red Q (autNeg f)) EK) {v : ℕ} (hv : v < n) (hvp : v < 2 ^ ℓp)
    {B : Fin ℓp → Fin ℓ → Rq Q N} {EB : ℤ}
    (hB : ∀ i, IsGadget L f (B i) (red Q f * red Q (bit (vbit v i))) EB)
    (hEK : 0 ≤ ℓK * (N * (LK - 1) * EK))
    {Δ : ℤ} {c : Fin n → Rq Q N} {u : Fin n → ZMod (2 * N)} {E : ℤ}
    (hc : ∀ t, IsNtru f (c t) (accMsg Q Δ (u t)) E) (t : Fin n) :
    IsNtru f (mpmul L LK K B c t) (accMsg Q Δ ((negShift^[v] u) t))
      (E + ℓp * (ℓ * (N * (L - 1) * EB)) + ℓK * (N * (LK - 1) * EK)) := by
  have := isNtru_mpmulAux hL hQ hLK hQK hK hv hB hc ℓp le_rfl t
  rw [Nat.mod_eq_of_lt hvp] at this
  refine this.mono_le ?_
  split_ifs <;> linarith

end FheSchemes.NTRU.AmortNTRU
