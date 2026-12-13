/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Correctness
import FheSchemes.Schemes.DGHV.Bootstrapping.Squash

/-!
# Batch DGHV: the squashed scheme ([CLT13, §4.1, App. D.1])

"We add to the public key a set `y = {y_0, …, y_{Θ−1}}` of rational numbers in `[0, 2)` with
`κ` bits of precision after the binary point, such that for all `0 ⩽ j ⩽ ℓ − 1` there exists a
sparse subset `S_j ⊂ [0, Θ − 1]` of size `θ` with `Σ_{i∈S_j} y_i ≃ 1/p_j mod 2`."

* **KeyGen**: "Set `x_{p_j} ← ⌊2^κ/p_j⌉` … Choose at random `Θ` integers `u_i ∈ [0, 2^{κ+1})`
  fulfilling the condition that `x_{p_j} = Σ_i s_{j,i}·u_i mod 2^{κ+1}` for all `j`. Set
  `y_i = u_i/2^κ`." The condition for slot `j` is `DGHV.Squash.HintValid κ p_j S_j u`.
  Algorithm `hintGenB` follows [CLT13, App. D.1]: "such that `s_{j,j} = 1` for each `j` …
  generate integers `u_i` … Then set `u_0, …, u_{ℓ−1}` such that `x_{p_j} = Σ s_{j,i}·u_i mod
  2^{κ+1}`": the coordinate `i₀ j ∈ S_j` is solved for, the others are random. This needs
  `i₀ k ∉ S_j` for `k ≠ j` (in App. D.1, the `S_j` have one element in each box and the first
  box contains `0, …, ℓ−1`, with `s_{j,j} = 1`).
* **Expand**: "`z_i = ⌊c·y_i⌉ mod 2` with `n = ⌈log₂(θ+1)⌉` bits of precision after the
  binary point" — `DGHV.Squash.expand n κ u c`.
* **Decrypt**: "`m_j ← [⌊Σ_i s_{j,i}·z_i⌉]_2 ⊕ (c mod 2)`" — `DGHV.Squash.squashDec (S j)`.
* `squash_slot` (the per-slot argument of [CMNT11, App. E], which [CLT13] cites for Lemma 4):
  with `2^n ⩾ θ + 1` the rounding error of the `z_i` is `θ·2^{−n−1} < 1/2 − 2^{−n−1}`, so the
  squashed decryption is correct when `|N_j/p_j| + |c·Δ_j| < 2^{−n−1}`.
* `lemma_4` — **Lemma 4**: "The BDGHV encryption scheme is correct for the set `C(P_E)` of
  circuits that compute permitted polynomials" (with the squashed Decrypt).

The precision `κ` is not constrained in [CLT13]; we assume `x_0·2^n < 2^κ`, which bounds the
error `c·Δ_j` from `|Δ_j| ⩽ 2^{−κ−1}` (as in [DGHV10, §6.1], `κ` must exceed the size of `c`).
-/

namespace FheSchemes.BatchDGHV

open Finset DGHV.Squash

variable {ℓ τ t Θ : ℕ}

/-! ### KeyGen of the hint -/

/-- **Algorithm** (KeyGen of `u⃗`, [CLT13, App. D.1]) from coins `v : Fin Θ → ℤ`: for each
slot `j`, the coordinate `i₀ j ∈ S_j` is solved for. -/
noncomputable def hintGenB (κ : ℕ) (p : Fin ℓ → ℕ) (S : Fin ℓ → Finset (Fin Θ))
    (i₀ : Fin ℓ → Fin Θ) (v : Fin Θ → ℤ) : Fin Θ → ℤ := fun i =>
  open Classical in
  if h : ∃ j, i₀ j = i then
    (xp κ (p h.choose) - ∑ k ∈ (S h.choose).erase i, v k % M κ) % M κ
  else v i % M κ

/-- The hint satisfies KeyGen's condition for every slot. -/
theorem hintGenB_valid (κ : ℕ) (p : Fin ℓ → ℕ) (S : Fin ℓ → Finset (Fin Θ))
    {i₀ : Fin ℓ → Fin Θ} (hinj : Function.Injective i₀) (hmem : ∀ j, i₀ j ∈ S j)
    (hout : ∀ j k, k ≠ j → i₀ k ∉ S j) (v : Fin Θ → ℤ) (j : Fin ℓ) :
    HintValid κ (p j) (S j) (hintGenB κ p S i₀ v) := by
  classical
  have hM : (0 : ℤ) < M κ := by positivity
  refine ⟨fun i => ?_, ?_⟩
  · unfold hintGenB
    split_ifs
    · exact ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩
    · exact ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩
  · have hex : ∃ j', i₀ j' = i₀ j := ⟨j, rfl⟩
    have hch : hex.choose = j := hinj hex.choose_spec
    rw [M, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← Finset.add_sum_erase (S j) _ (hmem j)]
    have h1 : ∀ i ∈ (S j).erase (i₀ j), hintGenB κ p S i₀ v i = v i % M κ := fun i hi => by
      have hne : ¬ ∃ k, i₀ k = i := by
        rintro ⟨k, rfl⟩
        have hkj : k ≠ j := fun h => (Finset.ne_of_mem_erase hi) (by rw [h])
        exact hout j k hkj (Finset.mem_of_mem_erase hi)
      simp [hintGenB, hne]
    rw [Finset.sum_congr rfl h1]
    have hmod : ∀ z : ℤ, ((z % M κ : ℤ) : ZMod (2 ^ (κ + 1))) = z := fun z =>
      ZMod.intCast_mod z _
    have h0 : hintGenB κ p S i₀ v (i₀ j) =
        (xp κ (p j) - ∑ k ∈ (S j).erase (i₀ j), v k % M κ) % M κ := by
      simp only [hintGenB, dif_pos hex, hch]
    rw [h0]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_sum, hmod]
    ring

/-! ### The squashed decryption, one slot -/

/-- **Squashed decryption for one slot** ([CMNT11, App. E] with `n = ⌈log₂(θ+1)⌉`, as used
for [CLT13, Lemma 4]). Let `c = a·p + N`, `p` odd, `|S| ⩽ θ`, `θ + 1 ⩽ 2^n`, and
`2^{n+2}·|N| ⩽ p`, `2^{n+1}·|c| < 2^κ`. Then the squashed decryption is `[c]_p mod 2`. -/
theorem squash_slot {p κ n θ : ℕ} (hp : Odd p) {S : Finset (Fin Θ)} (hS : #S ≤ θ)
    (hn : θ + 1 ≤ 2 ^ n) {u : Fin Θ → ℤ} (hu : HintValid κ p S u) {c a N : ℤ}
    (hc : c = a * p + N) (hN : 2 ^ (n + 2) * |N| ≤ p) (hcκ : 2 ^ (n + 1) * |c| < 2 ^ κ) :
    squashDec S (expand n κ u c) c = DGHV.dec p c := by
  have hp0 : 0 < p := hp.pos
  have : NeZero p := ⟨hp0.ne'⟩
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp0
  obtain ⟨J, hJ⟩ := hu.2
  set Δ : ℚ := 1 / p - xp κ p / 2 ^ κ with hΔ
  set L : ℤ := ∑ i ∈ S, ⌊(c : ℚ) * hint κ u i / 2⌋ with hL
  set e : Fin Θ → ℚ := fun i => expand n κ u c i - frac2 ((c : ℚ) * hint κ u i) with he
  set Mi : ℤ := a + 2 * c * J - 2 * L with hMi
  have key : ∑ i ∈ S, expand n κ u c i - Mi = N / p - c * Δ + ∑ i ∈ S, e i := by
    have h1 : ∀ i ∈ S, expand n κ u c i = (c : ℚ) * (u i) / 2 ^ κ
        - 2 * ⌊(c : ℚ) * hint κ u i / 2⌋ + e i := fun i _ => by
      simp only [he, frac2, hint]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum : (∑ i ∈ S, (u i : ℚ)) = xp κ p + M κ * J := by
      have := congrArg (fun z : ℤ => (z : ℚ)) hJ
      push_cast at this ⊢; linarith
    rw [hsum, hMi, hL, hΔ, hc]
    push_cast
    field_simp
    ring
  have h2n : (0 : ℚ) < 2 ^ n := by positivity
  have hNp : |(N : ℚ) / p| ≤ 1 / 2 ^ (n + 2) := by
    rw [abs_div, abs_of_pos hpQ, div_le_div_iff₀ hpQ (by positivity), one_mul]
    have : ((2 ^ (n + 2) * |N| : ℤ) : ℚ) ≤ p := by exact_mod_cast hN
    push_cast at this; linarith
  have hΔb : |Δ| ≤ 1 / 2 ^ (κ + 1) := by
    have h := abs_sub_round ((2 ^ κ : ℚ) / p)
    have e2 : Δ = ((2 ^ κ : ℚ) / p - xp κ p) / 2 ^ κ := by
      rw [hΔ]; field_simp
    rw [e2, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ κ), div_le_div_iff₀
      (by positivity) (by positivity), pow_succ]
    rw [xp]; nlinarith [pow_pos (two_pos (α := ℚ)) κ]
  have hcΔ : |(c : ℚ) * Δ| < 1 / 2 ^ (n + 2) := by
    rw [abs_mul]
    have hc' : (2 : ℚ) ^ (n + 1) * |(c : ℚ)| < 2 ^ κ := by
      rw [← Int.cast_abs]; exact_mod_cast hcκ
    have hcabs : |(c : ℚ)| < 2 ^ κ / 2 ^ (n + 1) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    calc |(c : ℚ)| * |Δ| ≤ |(c : ℚ)| * (1 / 2 ^ (κ + 1)) :=
          mul_le_mul_of_nonneg_left hΔb (abs_nonneg _)
      _ < (2 ^ κ / 2 ^ (n + 1)) * (1 / 2 ^ (κ + 1)) :=
          mul_lt_mul_of_pos_right hcabs (by positivity)
      _ = 1 / 2 ^ (n + 2) := by rw [pow_succ, pow_succ, pow_succ]; field_simp; ring
  have hE : |∑ i ∈ S, e i| ≤ θ / 2 ^ (n + 1) := by
    calc |∑ i ∈ S, e i| ≤ ∑ i ∈ S, |e i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, (1 : ℚ) / 2 ^ (n + 1) :=
          Finset.sum_le_sum fun i _ => abs_roundBits_sub_le n _
      _ = #S / 2 ^ (n + 1) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ θ / 2 ^ (n + 1) := by
          gcongr
  have hθ : (θ : ℚ) + 1 ≤ 2 ^ n := by exact_mod_cast hn
  have herr : |∑ i ∈ S, expand n κ u c i - Mi| < 1 / 2 := by
    rw [key]
    have h1 := abs_add_le ((N : ℚ) / p - c * Δ) (∑ i ∈ S, e i)
    have h2 := abs_sub ((N : ℚ) / p) (c * Δ)
    have h3 : (1 : ℚ) / 2 ^ (n + 2) + 1 / 2 ^ (n + 2) + θ / 2 ^ (n + 1) ≤ 1 / 2 := by
      rw [show (1 : ℚ) / 2 ^ (n + 2) + 1 / 2 ^ (n + 2) + θ / 2 ^ (n + 1) =
        (θ + 1) / 2 ^ (n + 1) by rw [pow_succ _ (n + 1)]; field_simp; ring,
        div_le_iff₀ (by positivity), pow_succ]
      linarith
    linarith
  have hround : round (∑ i ∈ S, expand n κ u c i) = Mi := by
    have := round_intCast_add_of_abs_lt Mi (δ := ∑ i ∈ S, expand n κ u c i - Mi) herr
    rwa [add_sub_cancel] at this
  have hsmall : 2 * |N| < p := by
    have h4 : (4 : ℤ) ≤ 2 ^ (n + 2) := by
      rw [pow_add]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2) (n := n)]
    have : (0 : ℤ) < p := by exact_mod_cast hp0
    rcases (abs_nonneg N).lt_or_eq with h | h
    · nlinarith
    · rw [← h]; linarith
  obtain ⟨k, hk⟩ := hp
  rw [squashDec, hround, DGHV.dec, hc, DGHV.rp_mul_add a N hsmall, hMi]
  have hk' : (p : ℤ) = 2 * k + 1 := by exact_mod_cast hk
  rw [hk']
  push_cast
  rw [show (2 : ZMod 2) = 0 from rfl]
  ring

/-! ### Lemma 4 -/

lemma abs_redX0_le {pk : PublicKey ℓ τ} (hx0 : 0 < pk.x0) (z : ℤ) : 2 * |redX0 pk z| ≤ pk.x0 := by
  have : NeZero pk.x0.toNat := ⟨by omega⟩
  have h := centered_mul_two_mem_Ioc (z : ZMod pk.x0.toNat)
  rw [Int.toNat_of_nonneg hx0.le] at h
  obtain ⟨h1, h2⟩ := h
  unfold redX0
  rcases abs_cases (centered (z : ZMod pk.x0.toNat)) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith

/-- Ciphertexts reduced modulo `x_0` stay reduced through Evaluate. -/
lemma abs_eval_le {pk : PublicKey ℓ τ} (hx0 : 0 < pk.x0) (c : Fin t → ℤ)
    (hc : ∀ k, 2 * |c k| ≤ pk.x0) : ∀ C : ACirc t, 2 * |eval pk C c| ≤ pk.x0
  | .input k => hc k
  | .add _ _ => abs_redX0_le hx0 _
  | .mul _ _ => abs_redX0_le hx0 _

/-- **Lemma 4** ([CLT13, §4.1]): the squashed scheme is correct for circuits computing
permitted polynomials. Fresh ciphertexts of `m⃗_1, …, m⃗_t`, a circuit `C` with
`C.toPoly` permitted, and the expanded output `(c, z⃗)`: the squashed decryption of slot `j`
(with the subset `S_j` of the hint `u⃗`) is `C(m⃗_1[j], …, m⃗_t[j])`. Conditions as in
`lemma_1`, plus: the `p_j` are odd, `|S_j| ⩽ θ`, `θ + 1 ⩽ 2^n`, `x_0·2^n < 2^κ`. -/
theorem lemma_4 {ρ ρ' α α' η n κ θ : ℕ} {p : Fin ℓ → ℕ} {pk : PublicKey ℓ τ}
    (hk : KeyInv ρ ρ' p pk) (hp : ∀ j, 2 ^ (η - 1) ≤ p j) (hodd : ∀ j, Odd (p j))
    (hn : 1 ≤ n) (hη : n + 4 ≤ η)
    (hpar : noiseB ℓ τ ρ ρ' α α' < (ℓ : ℤ) * 2 ^ (α' + ρ' + 2))
    {S : Fin ℓ → Finset (Fin Θ)} (hS : ∀ j, #(S j) ≤ θ) (hθ : θ + 1 ≤ 2 ^ n)
    {u : Fin Θ → ℤ} (hu : ∀ j, HintValid κ (p j) (S j) u) (hκ : pk.x0 * 2 ^ n < 2 ^ κ)
    {C : ACirc t} (hC : Permitted ℓ α' ρ' η n C.toPoly) (m : Fin t → Fin ℓ → ZMod 2)
    {b : Fin t → Fin τ → ℤ} {b' : Fin t → Fin ℓ → ℤ} (hb : ∀ k i, |b k i| < 2 ^ α)
    (hb' : ∀ k i, |b' k i| < 2 ^ α') (j : Fin ℓ) :
    let c := eval pk C fun k => enc pk (m k) (b k) (b' k)
    squashDec (S j) (expand n κ u c) c = evalPlain C fun k => m k j := by
  intro c
  choose N hN hNm hNb using fun k => enc_noise hk (m k) (hb k) (hb' k) j
  have h1 : c ≡ MvPolynomial.eval (fun k => enc pk (m k) (b k) (b' k)) C.toPoly [ZMOD p j] := by
    have := ACirc.evalRed_cast (n := p j) (redX0 pk) (fun z =>
      (ZMod.intCast_eq_intCast_iff _ _ _).2 (redX0_modEq hk.x0_pos (hk.dvd_x0 j) z)) (fun k => enc pk (m k) (b k) (b' k)) C
    exact (ZMod.intCast_eq_intCast_iff _ _ _).1 this
  have hv := h1.trans (eval_modEq _ fun k => hN k)
  obtain ⟨hcen, hpar2⟩ := slot_dec hC (hp j) hn hη hv (fun k => (hNb k).trans_lt hpar) hNm
  set F := MvPolynomial.eval N C.toPoly
  -- `c = a·p_j + F`
  have hdvd : (p j : ℤ) ∣ c - F := by
    have := centered_eq_add_mul (q := p j) c
    obtain ⟨k', hk'⟩ := this
    rw [hcen] at hk'
    exact ⟨-k', by linarith⟩
  obtain ⟨a, ha⟩ := hdvd
  -- size bounds
  have hbd := hC 1 le_rfl N fun k => by simpa using (hNb k).trans_lt hpar
  rw [one_mul] at hbd
  have hF : 2 ^ (n + 2) * |F| ≤ p j := by
    have hpj : (2 : ℤ) ^ (η - 1) ≤ p j := by exact_mod_cast hp j
    have : (2 : ℤ) ^ (n + 2) * 2 ^ (η - 3 - n) = 2 ^ (η - 1) := by
      rw [← pow_add]; congr 1; omega
    nlinarith [pow_pos (two_pos (α := ℤ)) (n + 2)]
  have hcabs : 2 ^ (n + 1) * |c| < 2 ^ κ := by
    have hc2 : 2 * |c| ≤ pk.x0 := abs_eval_le hk.x0_pos _ (fun k => abs_redX0_le hk.x0_pos _) C
    have : (2 : ℤ) ^ (n + 1) * |c| = 2 ^ n * (2 * |c|) := by ring
    rw [this]
    calc (2 : ℤ) ^ n * (2 * |c|) ≤ 2 ^ n * pk.x0 := by gcongr
      _ < 2 ^ κ := by linarith
  have hca : c = a * (p j : ℤ) + F := by linarith
  have := squash_slot (hodd j) (hS j) hθ (hu j) hca hF hcabs
  rw [this, DGHV.dec, DGHV.rp, evalPlain]
  exact hpar2

end FheSchemes.BatchDGHV
