/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BGV.Automorphism
import FheSchemes.Schemes.BGV.Correctness

/-!
# BGV: constant-ciphertext multiplication and the diagonal method on ciphertexts

[GV23, §4.1]: a one-dimensional linear map `L(α) = Σ_{v<ℓ} κ_v · ρ^v(α)` (Eq. (15),
`Common.DiagonalMethod`) is implemented "with `ℓ` constant-ciphertext multiplications and
`ℓ − 1` rotations"; in a good dimension each rotation `ρ^v` is one automorphism `τ_{k_v}`
([GV23, §2.4]), computed on ciphertexts by `homAut`.

* `pmul`, `pmul_encrypts`: multiplication by a plaintext constant `c ∈ R_t`, encoded as `[c]_t`;
  noise `2B' ≤ δ·t·B + N·t` (the `r_m` term of [KPZ21, §2.2.1] plus `[c]_t·v`).
* `homDiag`, `homDiag_encrypts`: the naive evaluation of Eq. (15): term `v = 0` uses `ct`
  itself, terms `v ≥ 1` use `homAut k_v ct` (so `n` rotations for `n + 1` diagonals), and the
  result encrypts `diagMsg n = κ_0·m + Σ_{1≤v≤n} κ_v·τ_{k_v}(m)`.
-/

namespace FheSchemes.BGV

open PubKeyRLWE Rq NegacyclicRing

variable {Q t N : ℕ} [NeZero N] [NeZero Q] [Fact (1 < Q)] [Fact (1 < t)]

/-- **Algorithm** (constant-ciphertext multiplication, [GV23, §4.1]). -/
noncomputable def pmul (c : Rq t N) (ct : Ct Q N) : Ct Q N :=
  ⟨liftCentered Q c * ct.c0, liftCentered Q c * ct.c1⟩

/-- **Theorem** (constant-ciphertext multiplication). If `ct` encrypts `m` with noise `B`, then
`pmul c ct` encrypts `c·m` with noise `B'`, `2B' ≤ δ·t·B + N·t`. -/
theorem pmul_encrypts {δ : ℕ} (hδ : ExpansionBound Q N δ) {s : Rq Q N} (c : Rq t N)
    {m : Rq t N} {ct : Ct Q N} {B : ℕ} (h : Encrypts t s m ct B) :
    ∃ B', Encrypts t s (c * m) (pmul c ct) B' ∧ 2 * B' ≤ δ * t * B + N * t := by
  obtain ⟨v, hv, hvB⟩ := h
  obtain ⟨r, hr, hrB⟩ := liftCentered_mul (Q := Q) c m
  set w := r + liftCentered Q c * v
  refine ⟨infNorm w, ⟨w, ?_, le_rfl⟩, ?_⟩
  · have : eval s (pmul c ct) = liftCentered Q c * eval s ct := by
      simp only [eval, pmul]; ring
    rw [this, hv]
    linear_combination hr
  · have hc := infNorm_liftCentered_le (Q := Q) c
    have ht2 : 2 * (t / 2) ≤ t := Nat.mul_div_le t 2
    have h1 : 2 * infNorm (liftCentered Q c * v) ≤ δ * t * B :=
      calc 2 * infNorm (liftCentered Q c * v)
          ≤ 2 * (δ * infNorm (liftCentered Q c) * infNorm v) := Nat.mul_le_mul_left _ (hδ _ _)
        _ ≤ 2 * (δ * (t / 2) * B) := by gcongr
        _ = δ * (2 * (t / 2)) * B := by ring
        _ ≤ δ * t * B := by gcongr
    have : infNorm w ≤ infNorm r + infNorm (liftCentered Q c * v) := infNorm_add_le _ _
    omega

/-- **Definition.** The message of Eq. (15) with `n + 1` diagonals:
`κ_0·m + Σ_{1≤v≤n} κ_v·τ_{k_v}(m)`. -/
noncomputable def diagMsg (κ : ℕ → Rq t N) (k : ℕ → ℕ) (hk : ∀ v, Odd (k v)) (m : Rq t N) :
    ℕ → Rq t N
  | 0 => κ 0 * m
  | n + 1 => diagMsg κ k hk m n + κ (n + 1) * autR (k (n + 1)) (hk _) m

/-- **Algorithm** (naive evaluation of [GV23, Eq. (15)] on ciphertexts). `ksk v` is the
key-switching key `τ_{k_v}(s) → s`; diagonal `0` needs no rotation. -/
noncomputable def homDiag (ω ℓ : ℕ) (κ : ℕ → Rq t N) (k : ℕ → ℕ) (hk : ∀ v, Odd (k v))
    (ksk : ℕ → Fin ℓ → Ct Q N) (ct : Ct Q N) : ℕ → Ct Q N
  | 0 => pmul (κ 0) ct
  | n + 1 => add (homDiag ω ℓ κ k hk ksk ct n)
      (pmul (κ (n + 1)) (homAut ω ℓ (k (n + 1)) (hk _) (ksk (n + 1)) ct))

/-- **Theorem** ([GV23, §4.1, Eq. (15)] on BGV ciphertexts). If `ct` encrypts `m` under `s`
with noise `B`, and `ksk v` is a key-switching key `τ_{k_v}(s) → s` ([KPZ21, App. B.1.1]) with
`gcd(k_v, N) = 1`, then `homDiag n ct` encrypts `diagMsg n` with noise `B_n`,
`2B_n ≤ (n+1)·(δ·t·(B + K) + N·t) + 2n`, `K = ℓ·δ·(ω−1)·B_err`. -/
theorem homDiag_encrypts (ht : Odd t) {δ ω ℓ Berr : ℕ} (hδ : ExpansionBound Q N δ)
    (hω : Q ≤ ω ^ ℓ) (hω0 : 0 < ω) {s : Rq Q N} {a e : ℕ → Fin ℓ → Rq Q N}
    (he : ∀ i j, infNorm (e i j) ≤ Berr) (κ : ℕ → Rq t N) {k : ℕ → ℕ} (hk : ∀ v, Odd (k v))
    (hcop : ∀ v, (k v).Coprime N) {ksk : ℕ → Fin ℓ → Ct Q N}
    (hksk : ∀ v, ksk v = KeySwitch.keyGen t ω ℓ (autR (k v) (hk v) s) s (a v) (e v))
    {m : Rq t N} {ct : Ct Q N} {B : ℕ} (h : Encrypts t s m ct B) :
    ∀ n, ∃ Bn, Encrypts t s (diagMsg κ k hk m n) (homDiag ω ℓ κ k hk ksk ct n) Bn ∧
      2 * Bn ≤ (n + 1) * (δ * t * (B + ℓ * (δ * (ω - 1) * Berr)) + N * t) + 2 * n
  | 0 => by
      obtain ⟨B', hB', hB'le⟩ := pmul_encrypts hδ (κ 0) h
      refine ⟨B', hB', ?_⟩
      have : δ * t * B ≤ δ * t * (B + ℓ * (δ * (ω - 1) * Berr)) := by gcongr; omega
      simp only [zero_add, one_mul, mul_zero, add_zero]
      omega
  | n + 1 => by
      obtain ⟨Bn, hBn, hBnle⟩ :=
        homDiag_encrypts ht hδ hω hω0 he κ hk hcop hksk h n
      have ha := homAut_encrypts ht hδ hω hω0 (hk (n + 1)) (hcop (n + 1)) (a := a (n + 1))
        (he (n + 1)) h
      rw [← hksk (n + 1)] at ha
      obtain ⟨B', hB', hB'le⟩ := pmul_encrypts hδ (κ (n + 1)) ha
      refine ⟨Bn + B' + 1, add_encrypts hBn hB', ?_⟩
      have e1 : (n + 1 + 1) * (δ * t * (B + ℓ * (δ * (ω - 1) * Berr)) + N * t) + 2 * (n + 1)
          = ((n + 1) * (δ * t * (B + ℓ * (δ * (ω - 1) * Berr)) + N * t) + 2 * n)
            + (δ * t * (B + ℓ * (δ * (ω - 1) * Berr)) + N * t) + 2 := by ring
      rw [e1]
      omega

end FheSchemes.BGV
