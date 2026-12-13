/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Algorithms

/-!
# Batch DGHV: correctness ([CLT13, §3.2, App. A])

* `keyOf_keyInv`, `keyGen_keyInv`: KeyGen's output satisfies `KeyInv`.
* `enc_noise` — eq. (15): for every slot `j`, a fresh ciphertext is `c ≡ N_j (mod p_j)` with
  `N_j ≡ m_j (mod 2)` and `|N_j| ≤ ℓ·2^{ρ+1} + τ·2^{α+ρ'} + 2^{α'}·(ℓ·2^{ρ+1} + 2^{ρ'+1})`.
* `lemma_1` — **Lemma 1** ("The above scheme is correct for `C_E`"), in the form of
  **Definition 4** (correct batch homomorphic decryption): for every permitted circuit `C`,
  `Decrypt(sk, Evaluate(pk, C, c⃗)) = (C(m⃗_1[j], …, m⃗_t[j]))_j`.

**Differences from the paper (eq. (15)).** The paper bounds
`|c mod p_j| ⩽ ℓ·2^{ρ+1} + τ·2^{α+ρ'+1} + ℓ·2^{α'+ρ'+1} ⩽ ℓ·2^{α'+ρ'+2}`. The middle sum is
correct (our bound is slightly sharper), but the last inequality needs
`ℓ·2^{ρ+1} + τ·2^{α+ρ'+1} ⩽ ℓ·2^{α'+ρ'+1}`, i.e. roughly `τ·2^α ⩽ ℓ·2^{α'}`, which none of
the constraints of §3.2 states (they ask `α' ⩾ α + λ` but not `τ ⩽ ℓ·2^λ`):
`paper_eq15_last_step_fails` is a counterexample. We therefore keep the exact bound and assume
it is below the input bound of permitted circuits (`hpar` in `lemma_1`); with the parameters of
§3.2 (`τ = Õ(λ³) ⩽ 2^λ`) this holds.
-/

namespace FheSchemes.BatchDGHV

open Finset ApproxGCD

variable {ℓ τ t : ℕ}

/-! ### KeyGen -/

/-- `crt` reduces to its argument modulo each `p_j`, and `π ≡ 0`. -/
lemma keyOf_modEq {p : Fin ℓ → ℕ} (hp : CRTModuli p) (q : ℤ) (a : Fin ℓ → ℤ) (j : Fin ℓ) :
    q * ∏ k, (p k : ℤ) + crt p a ≡ a j [ZMOD p j] := by
  have h0 : q * ∏ k, (p k : ℤ) ≡ 0 [ZMOD p j] :=
    (Int.modEq_zero_iff_dvd).2 (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (mem_univ j)) _)
  simpa using h0.add (crt_modEq hp a j)

/-- **Lemma** (KeyGen on explicit coins satisfies `KeyInv`). -/
theorem keyOf_keyInv {ρ ρ' q0 : ℕ} {p : Fin ℓ → ℕ} (hp : CRTModuli p) (hq0 : 0 < q0)
    (k : KeyCoins ℓ τ) (hrx : ∀ i j, 2 * |k.rx i j| < 2 ^ ρ') (hrx' : ∀ i j, |k.rx' i j| < 2 ^ ρ)
    (hw : ∀ i j, |k.w i j| < 2 ^ ρ) : KeyInv ρ ρ' p (keyOf ρ' p q0 k) where
  x0_pos := by
    have : (0 : ℤ) < ∏ j, (p j : ℤ) := by exact_mod_cast hp.prod_pos
    simp only [keyOf]; positivity
  dvd_x0 j := Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (mem_univ j)) _
  x i j := ⟨k.rx i j, hrx i j, keyOf_modEq hp _ _ j⟩
  x' i j := ⟨k.rx' i j, hrx' i j, keyOf_modEq hp _ _ j⟩
  Pi i j := ⟨k.w i j, hw i j, keyOf_modEq hp _ _ j⟩

/-- Distinct primes are pairwise coprime. -/
lemma crtModuli_of_mem {η : ℕ} {p : Fin ℓ → ℕ} (hp : p ∈ primeTuples η ℓ) : CRTModuli p := by
  simp only [primeTuples, mem_filter, Fintype.mem_piFinset] at hp
  have hpr : ∀ j, (p j).Prime := fun j => (ApproxGCD.mem_etaPrimes.1 (hp.1 j)).2
  refine ⟨fun j => (hpr j).pos, fun i j hij => ?_⟩
  exact (Nat.coprime_primes (hpr i) (hpr j)).2 fun h => hij (hp.2 h)

/-- **Lemma** (KeyGen's output satisfies `KeyInv`). Assumes `ρ' ⩾ 1` (so that
`(−2^{ρ'−1}, 2^{ρ'−1})` is the range of the `r_{i,j}`) and that there are `ℓ` distinct
`η`-bit primes and an admissible `q_0` (otherwise KeyGen is not defined). -/
theorem keyGen_keyInv {γ η ρ ρ' lam : ℕ} (hρ' : 1 ≤ ρ') (hP : (primeTuples η ℓ).Nonempty)
    (hQ : ∀ p ∈ primeTuples η ℓ, (roughSet γ lam (∏ j, p j)).Nonempty)
    {pk : PublicKey ℓ τ} {p : Fin ℓ → ℕ} (h : (pk, p) ∈ (keyGen γ η ρ ρ' lam ℓ τ).support) :
    KeyInv ρ ρ' p pk := by
  simp only [keyGen, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  obtain ⟨p', hp', q0, hq0, k, hk, he⟩ := h
  have hp'm := mem_support_unifFinset hP hp'
  have hq0m := mem_support_unifFinset (hQ _ hp'm) hq0
  simp only [roughSet, mem_filter] at hq0m
  have hq0pos : 0 < q0 := hq0m.2.1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  have : NeZero q0 := ⟨hq0pos.ne'⟩
  unfold keyCoinsDist at hk
  rw [dite_cond_eq_false (eq_false hq0pos.ne'), PMF.mem_support_map_iff] at hk
  obtain ⟨c, -, rfl⟩ := hk
  refine keyOf_keyInv (crtModuli_of_mem hp'm) hq0pos _ (fun i j => ?_) (fun i j => ?_)
    fun i j => ?_
  · have := ApproxGCD.abs_noiseOf_lt (ρ' - 1) (c.1.2 i j)
    have h2 : (2 : ℤ) * 2 ^ (ρ' - 1) = 2 ^ ρ' := by
      rw [← pow_succ']; congr 1; omega
    simp only [coinsOf]; linarith
  · exact ApproxGCD.abs_noiseOf_lt ρ _
  · exact ApproxGCD.abs_noiseOf_lt ρ _

/-! ### Fresh ciphertexts (eq. (15)) -/

/-- The noise bound of a fresh ciphertext (sharpened eq. (15)). -/
def noiseB (ℓ τ ρ ρ' α α' : ℕ) : ℤ :=
  ℓ * 2 ^ (ρ + 1) + τ * 2 ^ (α + ρ') + 2 ^ α' * (ℓ * 2 ^ (ρ + 1) + 2 ^ (ρ' + 1))

lemma redX0_modEq {pk : PublicKey ℓ τ} (hx0 : 0 < pk.x0) {n : ℤ} (hn : n ∣ pk.x0) (z : ℤ) :
    redX0 pk z ≡ z [ZMOD n] := by
  obtain ⟨k, hk⟩ := centered_eq_add_mul (q := pk.x0.toNat) z
  rw [Int.toNat_of_nonneg hx0.le] at hk
  rw [redX0, hk]
  have : k * pk.x0 ≡ 0 [ZMOD n] := (Int.modEq_zero_iff_dvd).2 (hn.mul_left k)
  simpa using (Int.ModEq.refl z).add this

lemma val_le_one (m : ZMod 2) : ((m.val : ℤ)) ≤ 1 := by
  have := ZMod.val_lt m; omega

lemma sum_abs_delta (j : Fin ℓ) : ∑ i, |δ i j| = 1 := by
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [δ, hij]) (by simp)]
  simp [δ]

lemma sum_delta_mul (j : Fin ℓ) (f : Fin ℓ → ℤ) : ∑ i, f i * δ i j = f j := by
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [δ, hij]) (by simp)]
  simp [δ]

/-- **Eq. (15)** ([CLT13, App. A], sharpened). -/
theorem enc_noise {ρ ρ' α α' : ℕ} {p : Fin ℓ → ℕ} {pk : PublicKey ℓ τ} (hk : KeyInv ρ ρ' p pk)
    (m : Fin ℓ → ZMod 2) {b : Fin τ → ℤ} {b' : Fin ℓ → ℤ} (hb : ∀ i, |b i| < 2 ^ α)
    (hb' : ∀ i, |b' i| < 2 ^ α') (j : Fin ℓ) :
    ∃ N : ℤ, enc pk m b b' ≡ N [ZMOD p j] ∧ (N : ZMod 2) = m j ∧
      |N| ≤ noiseB ℓ τ ρ ρ' α α' := by
  choose r hr hrc using fun i => hk.x i j
  choose r' hr' hr'c using fun i => hk.x' i j
  choose w hw hwc using fun i => hk.Pi i j
  set A := ∑ i, ((m i).val : ℤ) * (2 * r' i + δ i j)
  set B := ∑ i, b' i * (2 * w i + δ i j * 2 ^ (ρ' + 1))
  set D := ∑ i, b i * (2 * r i)
  refine ⟨A + B + D, ?_, ?_, ?_⟩
  · refine (redX0_modEq hk.x0_pos (hk.dvd_x0 j) _).trans ?_
    refine Int.ModEq.add (Int.ModEq.add ?_ ?_) ?_
    · exact Int.ModEq.sum fun i _ => (hr'c i).mul_left _
    · exact Int.ModEq.sum fun i _ => (hwc i).mul_left _
    · exact Int.ModEq.sum fun i _ => (hrc i).mul_left _
  · have hA : (A : ZMod 2) = m j := by
      simp only [A, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
        show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add, ZMod.natCast_val]
      rw [Finset.sum_eq_single j (fun i _ hij => by simp [δ, hij]) (by simp)]
      simp [δ]
    have hB : (B : ZMod 2) = 0 := by
      simp only [B, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat,
        show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add, zero_pow (Nat.succ_ne_zero _),
        mul_zero, Finset.sum_const_zero]
    have hD : (D : ZMod 2) = 0 := by
      simp only [D, Int.cast_sum, Int.cast_mul, Int.cast_ofNat,
        show (2 : ZMod 2) = 0 from rfl, zero_mul, mul_zero, Finset.sum_const_zero]
    push_cast; rw [hA, hB, hD]; ring
  · have hA : |A| ≤ ℓ * 2 ^ (ρ + 1) := by
      calc |A| ≤ ∑ i, |((m i).val : ℤ) * (2 * r' i + δ i j)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin ℓ, (2 : ℤ) ^ (ρ + 1) := Finset.sum_le_sum fun i _ => by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (m i).val)]
            have h1 := val_le_one (m i)
            have h2 : |2 * r' i + δ i j| ≤ 2 * |r' i| + 1 := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_two]
              have : |δ i j| ≤ 1 := by unfold δ; split_ifs <;> simp
              linarith
            have h3 := hr' i
            have : (2 : ℤ) ^ (ρ + 1) = 2 * 2 ^ ρ := by ring
            have h4 : |2 * r' i + δ i j| ≤ 2 ^ (ρ + 1) := by linarith
            calc ((m i).val : ℤ) * |2 * r' i + δ i j| ≤ 1 * |2 * r' i + δ i j| :=
                  mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
              _ ≤ 2 ^ (ρ + 1) := by linarith
        _ = ℓ * 2 ^ (ρ + 1) := by simp
    have hB : |B| ≤ 2 ^ α' * (ℓ * 2 ^ (ρ + 1) + 2 ^ (ρ' + 1)) := by
      calc |B| ≤ ∑ i, |b' i * (2 * w i + δ i j * 2 ^ (ρ' + 1))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, (2 : ℤ) ^ α' * (2 ^ (ρ + 1) + |δ i j| * 2 ^ (ρ' + 1)) :=
            Finset.sum_le_sum fun i _ => by
              rw [abs_mul]
              have h2 : |2 * w i + δ i j * 2 ^ (ρ' + 1)| ≤ 2 ^ (ρ + 1) + |δ i j| * 2 ^ (ρ' + 1) := by
                refine (abs_add_le _ _).trans ?_
                rw [abs_mul, abs_mul, abs_two, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ (ρ' + 1))]
                have : (2 : ℤ) ^ (ρ + 1) = 2 * 2 ^ ρ := by ring
                linarith [hw i]
              exact mul_le_mul (hb' i).le h2 (abs_nonneg _) (by positivity)
        _ = 2 ^ α' * (ℓ * 2 ^ (ρ + 1) + 2 ^ (ρ' + 1)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, sum_abs_delta]
            simp
    have hD : |D| ≤ τ * 2 ^ (α + ρ') := by
      calc |D| ≤ ∑ i, |b i * (2 * r i)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin τ, (2 : ℤ) ^ (α + ρ') := Finset.sum_le_sum fun i _ => by
            rw [abs_mul, pow_add]
            have : |2 * r i| ≤ 2 ^ ρ' := by rw [abs_mul, abs_two]; exact (hr i).le
            exact mul_le_mul (hb i).le this (abs_nonneg _) (by positivity)
        _ = τ * 2 ^ (α + ρ') := by simp
    calc |A + B + D| ≤ |A| + |B| + |D| := abs_add_three _ _ _
      _ ≤ noiseB ℓ τ ρ ρ' α α' := by unfold noiseB; linarith

/-- The last step of eq. (15) fails in general: with `ℓ = 1`, `τ = 2^{λ+2}`, `ρ = 0`,
`ρ' = λ`, `α = 0`, `α' = λ` (so `ρ' ⩾ ρ + λ`, `α' ⩾ α + λ` hold, for `λ = 1`), the middle sum
`ℓ·2^{ρ+1} + τ·2^{α+ρ'+1} + ℓ·2^{α'+ρ'+1}` exceeds `ℓ·2^{α'+ρ'+2}`; so does our sharpened
bound (the term `τ·2^{α+ρ'}` dominates). -/
theorem paper_eq15_last_step_fails :
    let ℓ := 1; let τ := 2 ^ 3; let ρ := 0; let ρ' := 1; let α := 0; let α' := 1
    ℓ * 2 ^ (α' + ρ' + 2) < ℓ * 2 ^ (ρ + 1) + τ * 2 ^ (α + ρ' + 1) + ℓ * 2 ^ (α' + ρ' + 1) ∧
      ((ℓ * 2 ^ (α' + ρ' + 2) : ℕ) : ℤ) < noiseB ℓ τ ρ ρ' α α' := by
  decide

/-! ### Lemma 1 -/

/-- Evaluation commutes with congruences. -/
lemma eval_modEq {σ : Type*} {n : ℕ} (f : MvPolynomial σ ℤ) {c c' : σ → ℤ}
    (h : ∀ i, c i ≡ c' i [ZMOD n]) :
    MvPolynomial.eval c f ≡ MvPolynomial.eval c' f [ZMOD n] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  have e : ∀ d : σ → ℤ, ((MvPolynomial.eval d f : ℤ) : ZMod n) =
      MvPolynomial.eval₂ (Int.castRingHom (ZMod n)) (fun i => (d i : ZMod n)) f :=
    fun d => MvPolynomial.eval₂_comp (Int.castRingHom (ZMod n)) d f
  rw [e, e]; congr 1; funext i; exact (ZMod.intCast_eq_intCast_iff _ _ _).2 (h i)

/-- **The core of Lemma 1** ([CLT13, App. A], eq. (16) and the step after it), for one slot.
If `v ≡ f(N⃗) (mod p_j)` with `|N_k| < ℓ·2^{α'+ρ'+2}`, `N_k ≡ m_k (mod 2)` and `f` permitted,
then `[v]_{p_j} = f(N⃗)` and `[v]_{p_j} mod 2 = f(m⃗)`. -/
theorem slot_dec {ρ' α' η n pj : ℕ} {f : MvPolynomial (Fin t) ℤ}
    (hf : Permitted ℓ α' ρ' η n f) (hp : 2 ^ (η - 1) ≤ pj) (hn : 1 ≤ n) (hη : n + 4 ≤ η) {v : ℤ}
    {N : Fin t → ℤ} {m : Fin t → ZMod 2} (hv : v ≡ MvPolynomial.eval N f [ZMOD pj])
    (hN : ∀ k, |N k| < (ℓ : ℤ) * 2 ^ (α' + ρ' + 2)) (hm : ∀ k, (N k : ZMod 2) = m k) :
    centered (v : ZMod pj) = MvPolynomial.eval N f ∧
      (centered (v : ZMod pj) : ZMod 2) =
        MvPolynomial.eval m (MvPolynomial.map (Int.castRingHom (ZMod 2)) f) := by
  have hbd := hf 1 le_rfl N fun k => by simpa using hN k
  rw [one_mul] at hbd
  set F := MvPolynomial.eval N f
  have hpj : (2 : ℤ) ^ (η - 1) ≤ pj := by exact_mod_cast hp
  have hsmall : 2 * |F| < pj := by
    have h3 : (2 : ℤ) ^ (η - 3 - n) ≤ 2 ^ (η - 4) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (show η - 3 - n ≤ η - 4 by omega)
    have h4 : (2 : ℤ) ^ (η - 1) = 8 * 2 ^ (η - 4) := by
      rw [show η - 1 = (η - 4) + 3 by omega, pow_add]; ring
    have : (0 : ℤ) < 2 ^ (η - 4) := by positivity
    linarith
  have : NeZero pj := ⟨by
    have : (0 : ℤ) < pj := lt_of_lt_of_le (by positivity) hpj
    exact_mod_cast this.ne'⟩
  have hcen : centered (v : ZMod pj) = F := by
    rw [(ZMod.intCast_eq_intCast_iff _ _ _).2 hv]
    exact centered_intCast_of_small hsmall
  refine ⟨hcen, ?_⟩
  rw [hcen, MvPolynomial.eval_map]
  rw [show ((F : ℤ) : ZMod 2) = Int.castRingHom (ZMod 2) F from rfl,
    MvPolynomial.eval₂_comp (Int.castRingHom (ZMod 2))]
  congr 1; funext k; exact hm k

/-- **Lemma 1** ([CLT13, §3.2, proof in App. A]) in the form of **Definition 4**: Batch DGHV
is correct for permitted circuits. Encrypt plaintext vectors `m⃗_1, …, m⃗_t` with any coins
in range, evaluate a circuit `C` whose generalization `C.toPoly` is permitted, decrypt: slot
`j` holds `C(m⃗_1[j], …, m⃗_t[j])`. Parameter conditions: `p_j ⩾ 2^{η−1}` (`η`-bit primes),
`1 ⩽ n`, `n + 4 ⩽ η`, and `hpar`: the fresh noise bound (15) is below the input bound `ℓ·2^{α'+ρ'+2}`
of permitted circuits. -/
theorem lemma_1 {ρ ρ' α α' η n : ℕ} {p : Fin ℓ → ℕ} {pk : PublicKey ℓ τ}
    (hk : KeyInv ρ ρ' p pk) (hp : ∀ j, 2 ^ (η - 1) ≤ p j) (hn : 1 ≤ n) (hη : n + 4 ≤ η)
    (hpar : noiseB ℓ τ ρ ρ' α α' < (ℓ : ℤ) * 2 ^ (α' + ρ' + 2))
    {C : ACirc t} (hC : Permitted ℓ α' ρ' η n C.toPoly) (m : Fin t → Fin ℓ → ZMod 2)
    {b : Fin t → Fin τ → ℤ} {b' : Fin t → Fin ℓ → ℤ} (hb : ∀ k i, |b k i| < 2 ^ α)
    (hb' : ∀ k i, |b' k i| < 2 ^ α') :
    dec p (eval pk C fun k => enc pk (m k) (b k) (b' k)) = fun j => evalPlain C fun k => m k j := by
  funext j
  choose N hN hNm hNb using fun k => enc_noise hk (m k) (hb k) (hb' k) j
  set c : Fin t → ℤ := fun k => enc pk (m k) (b k) (b' k)
  have h1 : eval pk C c ≡ MvPolynomial.eval c C.toPoly [ZMOD p j] := by
    have := ACirc.evalRed_cast (n := p j) (redX0 pk) (fun z => (ZMod.intCast_eq_intCast_iff _ _ _).2
      (redX0_modEq hk.x0_pos (hk.dvd_x0 j) z)) c C
    exact (ZMod.intCast_eq_intCast_iff _ _ _).1 this
  exact (slot_dec hC (hp j) hn hη (h1.trans (eval_modEq _ fun k => hN k))
    (fun k => (hNb k).trans_lt hpar) hNm).2

end FheSchemes.BatchDGHV
