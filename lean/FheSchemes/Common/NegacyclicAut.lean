import FheSchemes.Common.NegacyclicPoly

/-!
# Automorphisms `ψ_t : X ↦ X^t` of `A_N[X]`  ([LMKCDEY23, §2.1])

For `t` invertible modulo `2N`, `ψ_t(a(X)) = a(X^t)` is a ring automorphism of
`ℤ[X]/(X^N + 1)` and acts on `A_N[X]` by a signed permutation of the coefficients
([LMKCDEY23, §2.1]: "`ψ` is a permutation on the coefficients … norm-preserving").

We define it on coefficients through the antiperiodic extension: with `u = t⁻¹ mod 2N`,
`ψ_t(v)_j = aext v (u j)`. Then

* `aut_smul` : `ψ_t(r • v) = r(X^t) • ψ_t(v)` for `r ∈ ℤ[X]` (`autRing t r = r ∘ X^t`),
* `aut_mono_smul` : `ψ_t(X^e v) = X^{t e} ψ_t(v)`,
* `norm_aut_le` : `‖ψ_t(v)‖ ≤ ‖v‖`.
-/

namespace FheSchemes

open Polynomial

namespace NegacyclicPoly

variable {A : Type*} [SeminormedAddCommGroup A] {N : ℕ} [NeZero N]

/-- **Definition.** `u = t⁻¹ mod 2N` (a representative in `[0, 2N)`). -/
noncomputable def autInv (N : ℕ) (t : ℤ) : ℤ := (((t : ZMod (2 * N))⁻¹).val : ℤ)

theorem mul_autInv {t : ℤ} (ht : IsCoprime t (2 * N : ℕ)) :
    t * autInv N t ≡ 1 [ZMOD (2 * N : ℕ)] := by
  rw [← ZMod.intCast_eq_intCast_iff, autInv]
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact ZMod.intCast_mul_inv_eq_one ht

theorem odd_autInv {t : ℤ} (ht : IsCoprime t (2 * N : ℕ)) : Odd (autInv N t) := by
  have h := mul_autInv (N := N) ht
  push_cast at h
  have h2 : t * autInv N t ≡ 1 [ZMOD 2] := h.of_mul_right _
  have hodd : Odd (t * autInv N t) := Int.odd_iff.2 h2
  exact (Int.odd_mul.1 hodd).2

theorem aext_add (v w : NegacyclicPoly A N) (m : ℤ) : aext (v + w) m = aext v m + aext w m := by
  unfold aext; split_ifs <;> simp only [add_coeff] <;> abel

theorem aext_zero (m : ℤ) : aext (0 : NegacyclicPoly A N) m = 0 := by
  unfold aext; split_ifs <;> simp

theorem aext_zsmul (a : ℤ) (v : NegacyclicPoly A N) (m : ℤ) : aext (a • v) m = a • aext v m := by
  unfold aext; split_ifs <;> simp [smul_neg]

/-- **Theorem.** If `w_i = aext v (u i)` for `0 ≤ i < N` and `u` is odd, then
`aext w m = aext v (u m)` for all `m`. -/
theorem aext_of_forall_mul {v w : NegacyclicPoly A N} {u : ℤ} (hu : Odd u)
    (h : ∀ i : Fin N, w.coeff i = aext v (u * i)) (m : ℤ) : aext w m = aext v (u * m) := by
  have hm : m = m % N + N * (m / N) := (Int.emod_add_mul_ediv m N).symm
  have hr : aext w (m % N) = aext v (u * (m % N)) := by
    have := h (modIdx N m)
    rw [← aext_of_mem, modIdx_val] at this
    exact this
  rw [hm, aext_add_mul, hr, show u * (m % N + N * (m / N)) = u * (m % N) + N * (u * (m / N)) by
    ring, aext_add_mul]
  have : Even (u * (m / N)) ↔ Even (m / N) := by
    rw [Int.even_mul]; constructor
    · rintro (h | h)
      · exact absurd h (Int.not_even_iff_odd.2 hu)
      · exact h
    · exact Or.inr
  by_cases he : Even (m / N)
  · rw [if_pos he, if_pos (this.2 he)]
  · rw [if_neg he, if_neg (fun h => he (this.1 h))]

/-- **Definition.** `ψ_t` on `A_N[X]`: `ψ_t(v)_j = aext v (t⁻¹ j)` ([LMKCDEY23, §2.1]). -/
noncomputable def aut (N : ℕ) [NeZero N] (t : ℤ) : NegacyclicPoly A N →+ NegacyclicPoly A N where
  toFun v := ofFun fun j => aext v (autInv N t * j)
  map_zero' := by ext j; simp [aext_zero]
  map_add' v w := by ext j; simp [aext_add]

theorem aut_coeff (t : ℤ) (v : NegacyclicPoly A N) (j : Fin N) :
    (aut N t v).coeff j = aext v (autInv N t * j) := rfl

theorem aext_aut {t : ℤ} (ht : IsCoprime t (2 * N : ℕ)) (v : NegacyclicPoly A N) (m : ℤ) :
    aext (aut N t v) m = aext v (autInv N t * m) :=
  aext_of_forall_mul (odd_autInv ht) (fun i => aut_coeff t v i) m

/-- **Theorem.** `ψ_t` does not increase the norm. -/
theorem norm_aut_le (t : ℤ) (v : NegacyclicPoly A N) : ‖aut N t v‖ ≤ ‖v‖ :=
  norm_le_of_forall (norm_nonneg _) fun j => by rw [aut_coeff]; exact norm_aext_le _ _

/-- **Theorem.** `X^k` acts like `X^m` when `k ≡ m (mod 2N)`. -/
theorem X_pow_smul_eq_mono_smul (k : ℕ) (m : ℤ) (h : (k : ℤ) ≡ m [ZMOD (2 * N : ℕ)])
    (v : NegacyclicPoly A N) : (X ^ k : ℤ[X]) • v = mono N m • v := by
  ext i
  rw [X_pow_smul_coeff, mono_smul_coeff]
  obtain ⟨z, hz⟩ := (Int.ModEq.dvd h.symm)
  push_cast at hz
  rw [show (i : ℤ) - k = (i : ℤ) - m + 2 * N * (-z) by linarith, aext_add_two_mul]

/-- **Definition.** `ψ_t` on `ℤ[X]`: `r(X) ↦ r(X^t)` (with `X^t = X^{t mod 2N}`). -/
noncomputable def autRing (N : ℕ) (t : ℤ) : ℤ[X] →+* ℤ[X] := Polynomial.compRingHom (mono N t)

theorem aut_X_smul {t : ℤ} (ht : IsCoprime t (2 * N : ℕ)) (v : NegacyclicPoly A N) :
    aut N t ((X : ℤ[X]) • v) = mono N t • aut N t v := by
  ext j
  rw [aut_coeff, mono_smul_coeff, aext_aut ht]
  have hX : ∀ i : Fin N, ((X : ℤ[X]) • v).coeff i = aext v ((i : ℤ) - 1) := fun i => by
    rw [← pow_one (X : ℤ[X]), X_pow_smul_coeff]; push_cast; rfl
  rw [aext_of_forall hX]
  obtain ⟨z, hz⟩ := Int.ModEq.dvd (mul_autInv (N := N) ht).symm
  push_cast at hz
  rw [show autInv N t * ((j : ℤ) - t) = autInv N t * j - 1 + 2 * N * (-z) by linarith,
    aext_add_two_mul]

/-- **Theorem.** `ψ_t(r • v) = ψ_t(r) • ψ_t(v)` for `t ∈ ℤ_{2N}^*`. -/
theorem aut_smul {t : ℤ} (ht : IsCoprime t (2 * N : ℕ)) (r : ℤ[X]) (v : NegacyclicPoly A N) :
    aut N t (r • v) = autRing N t r • aut N t v := by
  induction r using Polynomial.induction_on generalizing v with
  | C a =>
    rw [C_smul, autRing, Polynomial.coe_compRingHom_apply, C_comp, C_smul]
    ext j; simp [aut_coeff, aext_zsmul]
  | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_smul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, mul_smul, ih, aut_X_smul ht, ← mul_smul,
      map_mul (autRing N t) _ X]
    congr 2
    simp [autRing]

/-- **Theorem.** `ψ_t(X^e v) = X^{t e} ψ_t(v)` for `t ∈ ℤ_{2N}^*`. -/
theorem aut_mono_smul {t : ℤ} (ht : IsCoprime t (2 * N : ℕ)) (e : ℤ) (v : NegacyclicPoly A N) :
    aut N t (mono N e • v) = mono N (t * e) • aut N t v := by
  rw [aut_smul ht, autRing, Polynomial.coe_compRingHom_apply, mono, X_pow_comp, mono, ← pow_mul]
  apply X_pow_smul_eq_mono_smul
  have h2N : (0 : ℤ) < (2 * N : ℕ) := by have := N_pos (N := N); push_cast; omega
  have ht' : ((monoExp N t : ℕ) : ℤ) ≡ t [ZMOD (2 * N : ℕ)] := by
    rw [monoExp, Int.toNat_of_nonneg (Int.emod_nonneg _ (by push_cast at h2N ⊢; omega))]
    push_cast; exact Int.mod_modEq _ _
  have he' : ((monoExp N e : ℕ) : ℤ) ≡ e [ZMOD (2 * N : ℕ)] := by
    rw [monoExp, Int.toNat_of_nonneg (Int.emod_nonneg _ (by push_cast at h2N ⊢; omega))]
    push_cast; exact Int.mod_modEq _ _
  push_cast
  exact ht'.mul he'

theorem autInv_mul_modEq {a b : ℤ} (ha : IsCoprime a (2 * N : ℕ)) (hb : IsCoprime b (2 * N : ℕ)) :
    autInv N (a * b) ≡ autInv N a * autInv N b [ZMOD (2 * N : ℕ)] := by
  have hab : IsCoprime (a * b) (2 * N : ℕ) := ha.mul_left hb
  have h1 := mul_autInv (N := N) hab
  have h2 := mul_autInv (N := N) ha
  have h3 := mul_autInv (N := N) hb
  rw [← ZMod.intCast_eq_intCast_iff] at h1 h2 h3 ⊢
  push_cast at h1 h2 h3 ⊢
  set x := ((autInv N (a * b) : ℤ) : ZMod (2 * N))
  set ia := ((autInv N a : ℤ) : ZMod (2 * N))
  set ib := ((autInv N b : ℤ) : ZMod (2 * N))
  calc x = x * ((a : ZMod (2 * N)) * ia) * ((b : ZMod (2 * N)) * ib) := by rw [h2, h3]; ring
    _ = ((a : ZMod (2 * N)) * b * x) * (ia * ib) := by ring
    _ = ia * ib := by rw [h1, one_mul]

/-- **Theorem.** `ψ_a ∘ ψ_b = ψ_{ab}`. -/
theorem aut_aut {a b : ℤ} (ha : IsCoprime a (2 * N : ℕ)) (hb : IsCoprime b (2 * N : ℕ))
    (v : NegacyclicPoly A N) : aut N a (aut N b v) = aut N (a * b) v := by
  ext j
  rw [aut_coeff, aext_aut hb, aut_coeff]
  obtain ⟨z, hz⟩ := Int.ModEq.dvd (autInv_mul_modEq (N := N) ha hb)
  push_cast at hz
  rw [show autInv N b * (autInv N a * j) = autInv N (a * b) * j + 2 * N * (z * j) by
    linear_combination (j : ℤ) * hz, aext_add_two_mul]

/-- **Theorem.** `ψ_c = id` for `c ≡ 1 (mod 2N)`. -/
theorem aut_of_modEq_one {c : ℤ} (hc : c ≡ 1 [ZMOD (2 * N : ℕ)]) (v : NegacyclicPoly A N) :
    aut N c v = v := by
  have hcop : IsCoprime c (2 * N : ℕ) := by
    obtain ⟨z, hz⟩ := Int.ModEq.dvd hc.symm
    exact ⟨1, -z, by linear_combination hz⟩
  have hu := mul_autInv (N := N) hcop
  have hu1 : autInv N c ≡ 1 [ZMOD (2 * N : ℕ)] := by
    have := (hc.mul_right (autInv N c)).symm.trans hu
    rwa [one_mul] at this
  ext j
  rw [aut_coeff]
  obtain ⟨z, hz⟩ := Int.ModEq.dvd hu1.symm
  push_cast at hz
  rw [show autInv N c * j = (j : ℤ) + 2 * N * (z * j) by linear_combination (j : ℤ) * hz,
    aext_add_two_mul, aext_of_mem]

/-- **Theorem.** `ψ_g^m = ψ_{g^m}`. -/
theorem aut_iterate {g : ℤ} (hg : IsCoprime g (2 * N : ℕ)) (m : ℕ) (v : NegacyclicPoly A N) :
    (aut N g)^[m] v = aut N (g ^ m) v := by
  induction m with
  | zero => simp [aut_of_modEq_one (Int.ModEq.refl 1)]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, aut_aut hg (hg.pow_left), pow_succ', ]

end NegacyclicPoly

end FheSchemes
