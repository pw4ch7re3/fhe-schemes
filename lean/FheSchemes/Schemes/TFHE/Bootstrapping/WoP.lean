import FheSchemes.Schemes.TFHE.Bootstrapping.GeneralizedPBS

/-!
# Programmable bootstrapping without padding  ([CLOT21, §4.1–4.2, Algorithms 4–5,
Theorems 5–6])

The TFHE PBS needs a padding bit because the rotation is negacyclic: the second half of the
torus reads the LUT with a sign `(−1)^β`. [CLOT21] remove it by multiplying ciphertexts:

* Algorithm 4 (`wopPbs1`): two generalized PBS on the same input with `κ − 1`, one on the LUT of
  `f` and one on the constant LUT `1`, return `(−1)^β f(m')` and `(−1)^β`; their product is
  `f(m')` whatever the (unknown) bit `β`.
* Algorithm 5 (`wopPbs2`): three generalized PBS with `κ` give `(−1)^β f_0(m')`, `(−1)^β f_1(m')`
  and `(−1)^β Δ/2`; adding `±Δ/2` to the last gives `(1 − β) Δ` and `−β Δ`, and
  `f_0 · (1 − β) + f_1 · (−β)` (two products) is `f_β(m')`.

The LWE multiplication of [CLOT21, Algorithms 1–2, Theorems 1–3] (BFV-style tensoring over `ℤ_q`,
relinearization, packing key switch, sample extraction) is used through its correctness
statement only: `LWEMult` packages an operation on LWE samples under `K̄` that multiplies integer
messages `m₁ Δ₁, m₂ Δ₂ ↦ m₁ m₂ Δ` for `|m_i| ≤ M_i`, with an error bound `E`. It is instantiated
by Algorithm 1 with `N = 1` (tensor product and relinearization of LWE ciphertexts) in
`TFHE/Bootstrapping/LWEMultTensor` (`lweMultOfTensor`); Algorithm 2 (packing into a GLWE of
larger `N` before multiplying, for FFT speed) is `TFHE/Bootstrapping/LWEMultPacked`
(`lweMultOfPacking`). Our bounds are worst-case; the paper gives variances.
-/

namespace FheSchemes

namespace TFHE

open Polynomial NegacyclicPoly Torus

/-- **Definition.** [CLOT21, Theorem 3] (correctness only, worst case): an LWE multiplication
under the key `K`, multiplying integer messages scaled by `Δ₁` and `Δ₂` into the scale `Δ`. -/
structure LWEMult {d : ℕ} (K : Fin d → ℤ) where
  mult : (Fin (d + 1) → Torus) → (Fin (d + 1) → Torus) → Fin (d + 1) → Torus
  Δ₁ : Torus
  Δ₂ : Torus
  Δ : Torus
  M₁ : ℕ
  M₂ : ℕ
  E : ℝ → ℝ → ℝ
  isSample : ∀ {c₁ c₂ : Fin (d + 1) → Torus} {m₁ m₂ : ℤ} {A₁ A₂ : ℝ}, |m₁| ≤ M₁ → |m₂| ≤ M₂ →
    IsSample K c₁ (m₁ • Δ₁) A₁ → IsSample K c₂ (m₂ • Δ₂) A₂ →
    IsSample K (mult c₁ c₂) ((m₁ * m₂) • Δ) (E A₁ A₂)

/-- **Definition.** The sign `(−1)^β ∈ {±1}`. -/
def signZ (β : ℤ) : ℤ := if Even β then 1 else -1

theorem signed_zsmul (β z : ℤ) (y : Torus) : signed β (z • y) = (signZ β * z) • y := by
  unfold signed signZ; split_ifs <;> simp [neg_smul]

theorem signZ_mul_self (β : ℤ) : signZ β * signZ β = 1 := by
  unfold signZ; split_ifs <;> norm_num

theorem abs_signZ_mul (β z : ℤ) : |signZ β * z| = |z| := by
  unfold signZ; split_ifs <;> simp

/-- **Theorem.** The sign cancels in the product of `(−1)^β f Δ₁` and `(−1)^β Δ₂`. -/
theorem LWEMult.isSample_signed {d : ℕ} {K : Fin d → ℤ} (L : LWEMult K) {c₁ c₂ : Fin (d + 1) → Torus}
    {β f : ℤ} {A₁ A₂ : ℝ} (hf : |f| ≤ L.M₁) (h1 : 1 ≤ L.M₂)
    (hc₁ : IsSample K c₁ (signed β (f • L.Δ₁)) A₁)
    (hc₂ : IsSample K c₂ (signed β ((1 : ℤ) • L.Δ₂)) A₂) :
    IsSample K (L.mult c₁ c₂) (f • L.Δ) (L.E A₁ A₂) := by
  rw [signed_zsmul] at hc₁ hc₂
  have := L.isSample (by rw [abs_signZ_mul]; exact hf) (by rw [abs_signZ_mul]; exact_mod_cast h1)
    hc₁ hc₂
  rwa [show signZ β * f * (signZ β * 1) = f by
    rw [mul_one, mul_comm, ← mul_assoc, signZ_mul_self, one_mul]] at this

variable {n N kbar ℓ : ℕ} [NeZero N] {g : Fin ℓ → TN N}

/-- The position `0` of `Fin N`. -/
def pos0 (N : ℕ) [NeZero N] : Fin N := ⟨0, NeZero.pos N⟩

/-- **Algorithm.** [CLOT21, Algorithm 4] `WoP-PBS₁`: `ct_f ← GenPBS(ct, BSK, P_f, κ−1, ϑ)`,
`ct_Sign ← GenPBS(ct, BSK, P_1, κ−1, ϑ)`, return `LWEMult(ct_f, ct_Sign)`. -/
noncomputable def wopPbs1 (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g)
    (BK : Fin n → TGSWSample (TN N) kbar ℓ) {Kbar : Fin (kbar * N) → ℤ} (L : LWEMult Kbar)
    (h ϑ : ℕ) (f : ℕ → ℤ) (κ : ℤ) (c : Fin (n + 1) → Torus) : Fin (kbar * N + 1) → Torus :=
  L.mult (genPbsAt D (manyLUT h ϑ fun _ x => f x • L.Δ₁) BK (κ - 1) ϑ (pos0 N) c)
    (genPbsAt D (manyLUT h ϑ fun _ _ => (1 : ℤ) • L.Δ₂) BK (κ - 1) ϑ (pos0 N) c)

/-- **Theorem.** [CLOT21, Theorem 5] for `κ = 0` (no padding bit; worst case, our bound): if
`‖φ − m/p‖ ≤ A` (the plaintext space is the whole torus, cut into `p` boxes) and
`N A + 2^ϑ (n+1)/2 < h`, `WoP-PBS₁` returns a sample of `f(m mod p) · Δ`. -/
theorem IsSample.wopPbs1 (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) {p b ϑ : ℕ}
    (hN : N = p * (2 * (2 ^ ϑ * b)))
    {K : Fin n → ℤ} (hK : ∀ i, K i = 0 ∨ K i = 1)
    {Kbar : Fin (kbar * N) → ℤ} (hKbar : ∀ x, Kbar x = 0 ∨ Kbar x = 1)
    {BK : Fin n → TGSWSample (TN N) kbar ℓ} {ABK : ℝ}
    (hBK : ∀ i, IsTGSW (trlweKey Kbar) g (BK i) (K i : ℤ[X]) ABK) (L : LWEMult Kbar)
    (f : ℕ → ℤ) {c : Fin (n + 1) → Torus} {m : ℤ} {A : ℝ}
    (hc : ‖phase K c - (((m : ℝ) / p : ℝ) : Torus)‖ ≤ A)
    (hA : N * A + 2 ^ ϑ * (n + 1) / 2 < 2 ^ ϑ * b)
    (hf : |f (m % p).toNat| ≤ L.M₁) (h1 : 1 ≤ L.M₂) :
    IsSample Kbar (TFHE.wopPbs1 D BK L (2 ^ ϑ * b) ϑ f 0 c) (f (m % p).toNat • L.Δ)
      (L.E (bootstrapNoise D n ABK) (bootstrapNoise D n ABK)) := by
  obtain ⟨β, hβ⟩ := IsSample.genPbsAt_neg_one D hN hK hKbar hBK hc hA
  have h0 : ((pos0 N : Fin N) : ℕ) < 2 ^ ϑ := by simp [pos0]
  exact L.isSample_signed hf h1 (hβ _ (pos0 N) h0) (hβ _ (pos0 N) h0)

/-- **Theorem.** [CLOT21, Theorem 5] for `κ = k + 1 ≥ 1` (worst case, our bound): if
`‖2^k φ − m/(2p)‖ ≤ A` and `2N A + 2^ϑ (n+1)/2 < h`, `WoP-PBS₁` returns a sample of
`f(m mod p) · Δ`: the bit above the window is cancelled. -/
theorem IsSample.wopPbs1_succ (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) {p b ϑ : ℕ}
    (hN : N = p * (2 * (2 ^ ϑ * b)))
    {K : Fin n → ℤ} (hK : ∀ i, K i = 0 ∨ K i = 1)
    {Kbar : Fin (kbar * N) → ℤ} (hKbar : ∀ x, Kbar x = 0 ∨ Kbar x = 1)
    {BK : Fin n → TGSWSample (TN N) kbar ℓ} {ABK : ℝ}
    (hBK : ∀ i, IsTGSW (trlweKey Kbar) g (BK i) (K i : ℤ[X]) ABK) (L : LWEMult Kbar)
    (f : ℕ → ℤ) (k : ℕ) {c : Fin (n + 1) → Torus} {m : ℤ} {A : ℝ}
    (hc : ‖(2 ^ k : ℕ) • phase K c - (((m : ℝ) / (2 * p) : ℝ) : Torus)‖ ≤ A)
    (hA : 2 * N * A + 2 ^ ϑ * (n + 1) / 2 < 2 ^ ϑ * b)
    (hf : |f (m % p).toNat| ≤ L.M₁) (h1 : 1 ≤ L.M₂) :
    IsSample Kbar (TFHE.wopPbs1 D BK L (2 ^ ϑ * b) ϑ f ((k : ℤ) + 1) c) (f (m % p).toNat • L.Δ)
      (L.E (bootstrapNoise D n ABK) (bootstrapNoise D n ABK)) := by
  have h0 : ((pos0 N : Fin N) : ℕ) < 2 ^ ϑ := by simp [pos0]
  have e : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
  unfold TFHE.wopPbs1
  rw [e]
  exact L.isSample_signed hf h1
    (IsSample.genPbsAt_of_nat D hN _ hK hKbar hBK k (pos0 N) h0 hc hA)
    (IsSample.genPbsAt_of_nat D hN _ hK hKbar hBK k (pos0 N) h0 hc hA)

/-- **Algorithm.** [CLOT21, Algorithm 5] `WoP-PBS₂`: three generalized PBS with `κ` on the LUTs of
`f_0`, `f_1` and the constant `Δ/2`; `ct_{β0} = ct_Sign + (0, Δ/2)`, `ct_{β1} = ct_Sign − (0, Δ/2)`;
return `LWEMult(ct_{f0}, ct_{β0}) + LWEMult(ct_{f1}, ct_{β1})`. Here `Δ/2` is any `δ` with
`δ + δ = Δ₂`. -/
noncomputable def wopPbs2 (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g)
    (BK : Fin n → TGSWSample (TN N) kbar ℓ) {Kbar : Fin (kbar * N) → ℤ} (L : LWEMult Kbar)
    (δ : Torus) (h ϑ : ℕ) (f₀ f₁ : ℕ → ℤ) (κ : ℤ) (c : Fin (n + 1) → Torus) :
    Fin (kbar * N + 1) → Torus :=
  let ctf0 := genPbsAt D (manyLUT h ϑ fun _ x => f₀ x • L.Δ₁) BK κ ϑ (pos0 N) c
  let ctf1 := genPbsAt D (manyLUT h ϑ fun _ x => f₁ x • L.Δ₁) BK κ ϑ (pos0 N) c
  let ctSign := genPbsAt D (manyLUT h ϑ fun _ _ => δ) BK κ ϑ (pos0 N) c
  L.mult ctf0 (ctSign + trivialSample δ) + L.mult ctf1 (ctSign - trivialSample δ)

/-- **Theorem.** [CLOT21, Theorem 6] (worst case; our bound): for `κ ≥ 0`, if
`‖2^κ φ − m/(2p)‖ ≤ A` and `2N A + 2^ϑ (n+1)/2 < h`, `WoP-PBS₂` returns a sample of
`f_β(m') · Δ` with `β = ⌊m/p⌋ mod 2`, `m' = m mod p`: for `0 ≤ m < 2p` this is `f(m)` with
`f(x) = f_0(x)` on `[0, p)` and `f(x) = f_1(x − p)` on `[p, 2p)`. -/
theorem IsSample.wopPbs2 (D : GadgetDecomp ℤ[X] (TN N) kbar ℓ g) {p b ϑ : ℕ}
    (hN : N = p * (2 * (2 ^ ϑ * b)))
    {K : Fin n → ℤ} (hK : ∀ i, K i = 0 ∨ K i = 1)
    {Kbar : Fin (kbar * N) → ℤ} (hKbar : ∀ x, Kbar x = 0 ∨ Kbar x = 1)
    {BK : Fin n → TGSWSample (TN N) kbar ℓ} {ABK : ℝ}
    (hBK : ∀ i, IsTGSW (trlweKey Kbar) g (BK i) (K i : ℤ[X]) ABK) (L : LWEMult Kbar)
    {δ : Torus} (hδ : δ + δ = L.Δ₂) (f₀ f₁ : ℕ → ℤ) (κ : ℕ) {c : Fin (n + 1) → Torus} {m : ℤ}
    {A : ℝ} (hc : ‖(2 ^ κ : ℕ) • phase K c - (((m : ℝ) / (2 * p) : ℝ) : Torus)‖ ≤ A)
    (hA : 2 * N * A + 2 ^ ϑ * (n + 1) / 2 < 2 ^ ϑ * b)
    (hf₀ : |f₀ (m % p).toNat| ≤ L.M₁) (hf₁ : |f₁ (m % p).toNat| ≤ L.M₁) (h1 : 1 ≤ L.M₂) :
    IsSample Kbar (TFHE.wopPbs2 D BK L δ (2 ^ ϑ * b) ϑ f₀ f₁ κ c)
      ((if Even (m / p) then f₀ (m % p).toNat else f₁ (m % p).toNat) • L.Δ)
      (L.E (bootstrapNoise D n ABK) (bootstrapNoise D n ABK) +
        L.E (bootstrapNoise D n ABK) (bootstrapNoise D n ABK)) := by
  have h0 : ((pos0 N : Fin N) : ℕ) < 2 ^ ϑ := by simp [pos0]
  set B := bootstrapNoise D n ABK
  have hf0 := IsSample.genPbsAt_of_nat D hN (fun _ x => f₀ x • L.Δ₁) hK hKbar hBK κ (pos0 N) h0
    hc hA
  have hf1 := IsSample.genPbsAt_of_nat D hN (fun _ x => f₁ x • L.Δ₁) hK hKbar hBK κ (pos0 N) h0
    hc hA
  have hs := IsSample.genPbsAt_of_nat D hN (fun _ _ => δ) hK hKbar hBK κ (pos0 N) h0 hc hA
  have hb0 := hs.add (IsSample.trivial Kbar δ)
  have hb1 := hs.sub (IsSample.trivial Kbar δ)
  rw [add_zero] at hb0 hb1
  unfold TFHE.wopPbs2
  set m' := (m % p).toNat
  rw [signed_zsmul] at hf0 hf1
  unfold signed at hb0 hb1
  by_cases hβ : Even (m / p)
  · have e1 : signZ (m / p) = 1 := by simp [signZ, hβ]
    rw [e1, one_mul] at hf0 hf1
    simp only [hβ, ↓reduceIte] at hb0 hb1
    rw [hδ, ← one_zsmul L.Δ₂] at hb0
    rw [sub_self, ← zero_smul ℤ L.Δ₂] at hb1
    have p0 := L.isSample (m₁ := f₀ m') (m₂ := 1) hf₀ (by exact_mod_cast h1) hf0 hb0
    have p1 := L.isSample (m₁ := f₁ m') (m₂ := 0) hf₁ (by simp) hf1 hb1
    have := p0.add p1
    simp only [hβ, ↓reduceIte]
    simpa using this
  · have e1 : signZ (m / p) = -1 := by simp [signZ, hβ]
    rw [e1, neg_one_mul] at hf0 hf1
    simp only [hβ, ↓reduceIte] at hb0 hb1
    rw [neg_add_cancel, ← zero_smul ℤ L.Δ₂] at hb0
    rw [show -δ - δ = (-1 : ℤ) • L.Δ₂ by rw [← hδ, neg_one_smul]; abel] at hb1
    have a0 : |-f₀ m'| ≤ (L.M₁ : ℤ) := by rw [abs_neg]; exact hf₀
    have a1 : |-f₁ m'| ≤ (L.M₁ : ℤ) := by rw [abs_neg]; exact hf₁
    have z0 : |(0 : ℤ)| ≤ (L.M₂ : ℤ) := by simp
    have z1 : |(-1 : ℤ)| ≤ (L.M₂ : ℤ) := by rw [abs_neg, abs_one]; exact_mod_cast h1
    have p0 := L.isSample (m₁ := -f₀ m') (m₂ := 0) a0 z0 hf0 hb0
    have p1 := L.isSample (m₁ := -f₁ m') (m₂ := -1) a1 z1 hf1 hb1
    have := p0.add p1
    simp only [hβ, ↓reduceIte]
    simpa using this

end TFHE

end FheSchemes
