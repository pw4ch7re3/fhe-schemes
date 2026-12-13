/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.GL.MatrixEncoding

/-!
# The Gentry–Lee matrix FHE scheme: encryption and homomorphic operations ([GL25, §2.3, §3.2,
§3.4–3.6, §4.2–4.3])

Setting of `Common/TracePairing` with `S = ℤ_q[i]` (or `ℤ_q[i][W]/Φ_p(W)`): ciphertexts are
pairs `(b, a) ∈ R'_q²` under a secret `s ∈ R_q` ("We emphasize that the key is sampled from
`R`, not `R'`", [GL25, §3.2]), and `Decrypt(ct) = ⟨ct, (1, s)⟩ = b + a·s` (`phase`).

* `encrypt` / `phase_encrypt` ([GL25, §3.2] `Encrypt`): `b = −a·s + m + e`;
  `encryptInt` / `phase_encryptInt` ([GL25, §4.2] `EncryptInt`): `b = −a·s + m + t·e`.
* `addCt` ([GL25, §3.6] Addition), `ptMul` ([GL25, §3.6] plaintext-ciphertext matrix
  multiplication `(b_u ⊛ v, a_u ⊛ v)`), `hadamard` ([GL25, §3.6] Hadamard product, key
  `(1, s, s²)`).
* `matMul` ([GL25, §3.4] `ct(u) ⊗ ct(v) = (b_u⊛b_v, b_u⊛a_v, a_u⊛b_v, a_u⊛a_v)`) with
  `phase4_matMul` ([GL25, Theorem 3.12]) and `phase4_matMul_int` ([GL25, §4.3]:
  `u⊛v + t·(u⊛e_v + e_u⊛v + t·e_u⊛e_v)`).
* `outer` / `phase_outer` ([GL25, §2.3], `a ⊙ RLWE'(m) = ct(a·m)` up to `Σ h(a)_i e_i`),
  `relinPre` / `phase_relinPre` ([GL25, §3.5], before the division by `q_o`).

*Remark* (order of the four components). [GL25, Theorem 3.12] states
`Decrypt(ct(u) ⊗ ct(v)) = d₀ + (a_u⊛b_v)·s(X) + (b_u⊛a_v)·s(Y⁻¹) + d₃·s(X)·s(Y⁻¹)` for
`(d₀, d₁, d₂, d₃) = (b_u⊛b_v, b_u⊛a_v, a_u⊛b_v, a_u⊛a_v)`: `d₂` goes with `s(X)` and `d₁` with
`s(−I, Y⁻¹)`. [GL25, §3.5] then relinearizes `(d₀, d₁) + Switch_big(d₂, ksk_{s(Y⁻¹)→s}) + …`
and [GL25, §4.3] pairs `(d₀, …, d₃)` with `(1, s(X), s(−I, Y⁻¹), s·s(−I,Y⁻¹))`, i.e. `d₁` with
`s(X)`; both swap `d₁` and `d₂`. We follow Theorem 3.12 (`phase4`), and `relinPre` uses
`(d₀, d₂) + Switch_big(d₁, ksk_{s(−I,Y⁻¹)→s}) + Switch_big(d₃, …)`.
-/

set_option linter.unusedSectionVars false

namespace FheSchemes.GL

open TracePairing TwistedRing Finset

variable {S : Type*} [CommRing S] {i : S} {n : ℕ} [NeZero n] {σ : S →+* S}
  (hi : i * i = -1) (hσ : σ i = -i)

/-- **Definition** ([GL25, §3.2]). A ciphertext `(b, a) ∈ R'_q²`. -/
structure Ct (i : S) (n : ℕ) where
  /-- `b` -/
  b : RY i n
  /-- `a` -/
  a : RY i n

/-- **Algorithm** (`Decrypt`, [GL25, §3.2]). `⟨ct, (1, s)⟩ = b + a·s`. -/
noncomputable def phase (s : RX i n) (ct : Ct i n) : RY i n := ct.b + ct.a * ι s

/-- **Algorithm** (`Encrypt`, [GL25, §3.2]). `(−a·s + m + e, a)`. -/
noncomputable def encrypt (s : RX i n) (msg a e : RY i n) : Ct i n := ⟨-a * ι s + msg + e, a⟩

theorem phase_encrypt (s : RX i n) (msg a e : RY i n) : phase s (encrypt s msg a e) = msg + e := by
  simp only [phase, encrypt]; ring

/-- **Algorithm** (`EncryptInt`, [GL25, §4.2]). `(−a·s + m + t·e, a)`. -/
noncomputable def encryptInt (t : ℕ) (s : RX i n) (msg a e : RY i n) : Ct i n :=
  ⟨-a * ι s + msg + (t : RY i n) * e, a⟩

theorem phase_encryptInt (t : ℕ) (s : RX i n) (msg a e : RY i n) :
    phase s (encryptInt t s msg a e) = msg + (t : RY i n) * e := by
  simp only [phase, encryptInt]; ring

/-- **Algorithm** (Addition, [GL25, §3.6]). -/
noncomputable def addCt (cu cv : Ct i n) : Ct i n := ⟨cu.b + cv.b, cu.a + cv.a⟩

theorem phase_addCt (s : RX i n) (cu cv : Ct i n) :
    phase s (addCt cu cv) = phase s cu + phase s cv := by
  simp only [phase, addCt]; ring

/-- `(b + a·s) ⊛ v = b ⊛ v + (a ⊛ v)·s`. -/
lemma tmul_phase_left (s : RX i n) (ct : Ct i n) (v : RY i n) :
    tmul hi hσ (phase s ct) v = tmul hi hσ ct.b v + tmul hi hσ ct.a v * ι s := by
  rw [phase, tmul_add_left, mul_comm ct.a, tmul_mul_left, mul_comm]

/-- **Algorithm** (plaintext-ciphertext matrix multiplication, [GL25, §3.6]).
`(b_u ⊛ v, a_u ⊛ v)`. -/
noncomputable def ptMul (ct : Ct i n) (v : RY i n) : Ct i n :=
  ⟨tmul hi hσ ct.b v, tmul hi hσ ct.a v⟩

/-- **Theorem** ([GL25, §3.6]: "decrypts to `u ⊛ v`, as the secret key can be taken out of
trace"). -/
theorem phase_ptMul (s : RX i n) (ct : Ct i n) (v : RY i n) :
    phase s (ptMul hi hσ ct v) = tmul hi hσ (phase s ct) v := by
  rw [tmul_phase_left, phase, ptMul]

/-! ### Hadamard product -/

/-- **Definition.** A three-component ciphertext, decrypted with `(1, s, s²)`. -/
structure Ct3 (i : S) (n : ℕ) where
  /-- `d₀` -/ d0 : RY i n
  /-- `d₁` -/ d1 : RY i n
  /-- `d₂` -/ d2 : RY i n

/-- `⟨(d₀, d₁, d₂), (1, s, s²)⟩`. -/
noncomputable def phase3 (s : RX i n) (d : Ct3 i n) : RY i n :=
  d.d0 + d.d1 * ι s + d.d2 * ι s ^ 2

/-- **Algorithm** (Hadamard product, [GL25, §3.6]). `(b_u b_v, b_u a_v + b_v a_u, a_u a_v)`. -/
noncomputable def hadamard (cu cv : Ct i n) : Ct3 i n :=
  ⟨cu.b * cv.b, cu.b * cv.a + cv.b * cu.a, cu.a * cv.a⟩

/-- **Theorem** ([GL25, §3.6]). `d₀ + d₁·s + d₂·s² = (b_u + a_u s)(b_v + a_v s)`. -/
theorem phase3_hadamard (s : RX i n) (cu cv : Ct i n) :
    phase3 s (hadamard cu cv) = phase s cu * phase s cv := by
  simp only [phase3, hadamard, phase]; ring

/-! ### Encrypted matrix multiplication -/

/-- **Definition.** A four-component ciphertext. -/
structure Ct4 (i : S) (n : ℕ) where
  /-- `d₀` -/ d0 : RY i n
  /-- `d₁` -/ d1 : RY i n
  /-- `d₂` -/ d2 : RY i n
  /-- `d₃` -/ d3 : RY i n

/-- **Algorithm** ([GL25, §3.4]). `ct(u) ⊗ ct(v) = (b_u⊛b_v, b_u⊛a_v, a_u⊛b_v, a_u⊛a_v)`. -/
noncomputable def matMul (cu cv : Ct i n) : Ct4 i n :=
  ⟨tmul hi hσ cu.b cv.b, tmul hi hσ cu.b cv.a, tmul hi hσ cu.a cv.b, tmul hi hσ cu.a cv.a⟩

/-- **Algorithm** (decryption of `ct(u) ⊗ ct(v)`, [GL25, Theorem 3.12]).
`d₀ + d₂·s(X) + d₁·s(−I, Y⁻¹) + d₃·s(X)·s(−I, Y⁻¹)`. -/
noncomputable def phase4 (s : RX i n) (d : Ct4 i n) : RY i n :=
  d.d0 + d.d2 * ι s + d.d1 * psi σ hi hσ s + d.d3 * ι s * psi σ hi hσ s

/-- **Theorem** ([GL25, Theorem 3.12]). `Decrypt(ct(u) ⊗ ct(v)) = (u + e_u) ⊛ (v + e_v)`, where
`u + e_u = Decrypt(ct(u))`. -/
theorem phase4_matMul (s : RX i n) (cu cv : Ct i n) :
    phase4 hi hσ s (matMul hi hσ cu cv) = tmul hi hσ (phase s cu) (phase s cv) := by
  rw [phase, phase, mul_comm cu.a, mul_comm cv.a, tmul_decrypt, phase4, matMul]

/-- **Theorem** ([GL25, §4.3]). If `Decrypt(ct(u)) = u + t·e_u` and `Decrypt(ct(v)) = v + t·e_v`,
`Decrypt(ct(u) ⊗ ct(v)) = u⊛v + t·(u⊛e_v + e_u⊛v + t·e_u⊛e_v)`. -/
theorem phase4_matMul_int (t : ℕ) (s : RX i n) (cu cv : Ct i n) (u v eu ev : RY i n)
    (hu : phase s cu = u + (t : RY i n) * eu) (hv : phase s cv = v + (t : RY i n) * ev) :
    phase4 hi hσ s (matMul hi hσ cu cv)
      = tmul hi hσ u v + (t : RY i n) * (tmul hi hσ u ev + tmul hi hσ eu v
          + (t : RY i n) * tmul hi hσ eu ev) := by
  have ht : (t : RY i n) = ι (t : RX i n) := by simp
  have hψ : psi σ hi hσ (t : RX i n) = (t : RY i n) := by simp
  rw [phase4_matMul, hu, hv, tmul_add_left, tmul_add_right, tmul_add_right, ht,
    tmul_mul_left, tmul_mul_left, tmul_mul_right, tmul_mul_right, hψ, ← ht]
  ring

/-! ### Outer product and relinearization -/

variable {d : ℕ}

/-- **Algorithm** (outer product `a ⊙ RLWE'(m) = Σ_i a_i·ct(g_i m)`, [GL25, §2.3]), for a
decomposition `h(a) = (a_0, …, a_{d−1})`. -/
noncomputable def outer (ha : Fin d → RY i n) (ks : Fin d → Ct i n) : Ct i n :=
  ⟨∑ j, ha j * (ks j).b, ∑ j, ha j * (ks j).a⟩

/-- **Theorem** ([GL25, §2.3]). If `⟨h(a), g⟩ = a` and `Decrypt(ks_j) = g_j·m + e_j`, then
`Decrypt(a ⊙ ks) = a·m + Σ_j a_j·e_j`. -/
theorem phase_outer (s : RX i n) (g ha : Fin d → RY i n) (a : RY i n) (hg : ∑ j, ha j * g j = a)
    (msg : RY i n) (ks : Fin d → Ct i n) (e : Fin d → RY i n)
    (hks : ∀ j, phase s (ks j) = g j * msg + e j) :
    phase s (outer ha ks) = a * msg + ∑ j, ha j * e j := by
  have : ∀ j, ha j * (ks j).b + ha j * (ks j).a * ι s = ha j * (g j * msg + e j) := fun j => by
    rw [← hks j, phase]; ring
  simp only [phase, outer, sum_mul, ← sum_add_distrib, this, mul_add, ← hg]
  exact sum_congr rfl fun j _ => by ring

/-- **Algorithm** (relinearization for matrix multiplication, [GL25, §3.5], before the
division by `q_o`). With `ksk₁ = RLWE'_s(q_o·s(−I, Y⁻¹))`, `ksk₂ = RLWE'_s(q_o·s·s(−I, Y⁻¹))`:
`(q_o d₀, q_o d₂) + d₁ ⊙ ksk₁ + d₃ ⊙ ksk₂` (see the remark on the order of `d₁`, `d₂`). -/
noncomputable def relinPre (qo : ℕ) (h : RY i n → Fin d → RY i n) (ks₁ ks₂ : Fin d → Ct i n)
    (D : Ct4 i n) : Ct i n :=
  addCt (addCt ⟨(qo : RY i n) * D.d0, (qo : RY i n) * D.d2⟩ (outer (h D.d1) ks₁)) (outer (h D.d3) ks₂)

/-- **Theorem** ([GL25, §3.5]). The relinearized ciphertext decrypts to
`q_o·(d₀ + d₂ s + d₁ s(−I,Y⁻¹) + d₃ s s(−I,Y⁻¹)) + Σ_j h(d₁)_j e₁_j + Σ_j h(d₃)_j e₂_j`;
dividing by `q_o` (rescaling, [GL25, §2.3]) gives an encryption of `u ⊛ v` under `s`. -/
theorem phase_relinPre (qo : ℕ) (s : RX i n) (g : Fin d → RY i n) (h : RY i n → Fin d → RY i n)
    (hg : ∀ a, ∑ j, h a j * g j = a) (ks₁ ks₂ : Fin d → Ct i n) (e₁ e₂ : Fin d → RY i n)
    (hk₁ : ∀ j, phase s (ks₁ j) = g j * ((qo : RY i n) * psi σ hi hσ s) + e₁ j)
    (hk₂ : ∀ j, phase s (ks₂ j) = g j * ((qo : RY i n) * (ι s * psi σ hi hσ s)) + e₂ j)
    (D : Ct4 i n) :
    phase s (relinPre qo h ks₁ ks₂ D)
      = (qo : RY i n) * phase4 hi hσ s D + ∑ j, h D.d1 j * e₁ j + ∑ j, h D.d3 j * e₂ j := by
  rw [relinPre, phase_addCt, phase_addCt, phase_outer s g _ _ (hg _) _ ks₁ e₁ hk₁,
    phase_outer s g _ _ (hg _) _ ks₂ e₂ hk₂, phase4]
  simp only [phase]
  ring

end FheSchemes.GL
