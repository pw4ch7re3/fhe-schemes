/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CKKS.Algorithms

/-!
# CKKS noise lemmas ([CKKS17, §3.4, Lemmas 1–3]), worst case

[CKKS17, §3.4] states Lemmas 1–3 with constants that hold "with an overwhelming probability"
for Gaussian/ternary samples (`B_clean = 8√2·σN + 6σ√N + 16σ√(hN)`,
`B_scale = √(N/3)·(3 + 8√h)`, `B_ks = 8σN/√3`), proved in [CKKS17, App. B] from heuristic
canonical-norm estimates. We prove the same statements with deterministic (worst-case)
constants, in terms of canonical-norm bounds of the secret and of the sampled polynomials:

* `‖S‖^can ≤ h` (for `s ∈ HWT(h)`, `‖s‖^can ≤ ‖s‖_1 = h`);
* `B_scale = N/2·(1 + h)` (`phaseZ_rescale`): the rounding error `τ` of `RS` has coefficients
  `≤ 1/2`, so `‖⟨τ, sk⟩‖^can ≤ N/2 + N/2·h`;
* `B_clean = B_v·B_e + B_{e₀} + B_{e₁}·h` (`enc_valid`, the noise part of Lemma 1);
* `B_mult(ℓ) = P⁻¹·q_ℓ·B_ks + B_scale` with `B_ks = N/2·B_{e'}` (`mult_valid`, Lemma 3).

Main results:

* `enc_valid` ([CKKS17, Lemma 1], noise part): `(Enc(m), q_L, ‖m‖^can, B_clean)` is valid;
* `rescale_valid` ([CKKS17, Lemma 2]): `(RS(c), ℓ', p^{ℓ'-ℓ}ν, p^{ℓ'-ℓ}B + B_scale)` encrypts
  `p^{ℓ'-ℓ}·m`; we state it for any `q'` with ratio `r = q'/q`;
* `add_valid`, `mult_valid` ([CKKS17, Lemma 3]).

The decoding part of Lemma 1 (`Dcd(Dec(c)) = z` for `Δ > N + 2B_clean`) needs `Ecd`/`Dcd`
and is left to the encoding module.
-/

namespace FheSchemes.CKKS

open NegacyclicRing Canonical IntLift

variable {N : ℕ} [NeZero N]

/-- `ι : ℤ[X]/(X^N+1) → ℝ[X]/(X^N+1)`. -/
local notation "ι" => NegacyclicRing.map (N := N) (Int.castRingHom ℝ)

/-- Reduction `ℤ[X]/(X^N+1) → ℤ_n[X]/(X^N+1)`. -/
local notation "π" n => NegacyclicRing.map (N := N) (Int.castRingHom (ZMod n))

/-- `(r : S)` for `r : ℝ`. -/
local notation "⟪" r "⟫" => algebraMap ℝ (NegacyclicRing ℝ N) r

lemma canNormR_ι (x : NegacyclicRing ℤ N) : canNormR (ι x) = canNorm x := canNormR_map x

/-- **Theorem** (phase after rescaling). `⟨RS_{q→q'}(c), sk⟩ = (q'/q)·⟨c, sk⟩ + τ (mod q')`
with `‖τ‖^can ≤ N/2·(1 + h)` (`B_scale`, [CKKS17, §3.3]: "`e_scale = ⟨τ, sk⟩` is bounded by
some constant `B_scale`"). -/
theorem phaseZ_rescale {q q' : ℕ} [Fact (1 < q')] {S : NegacyclicRing ℤ N} {h : ℝ}
    (hS : canNorm S ≤ h) (c : Ct q N) :
    ∃ τ k, ι (phaseZ S (rescale q q' c))
        = ⟪(q' : ℝ) / q⟫ * ι (phaseZ S c) + τ + (q' : NegacyclicRing ℝ N) * ι k ∧
      canNormR τ ≤ N * (1 / 2) * (1 + h) := by
  obtain ⟨τ₀, h₀, hb₀⟩ := map_roundScale ((q' : ℝ) / q) (liftZ c.c0)
  obtain ⟨τ₁, h₁, hb₁⟩ := map_roundScale ((q' : ℝ) / q) (liftZ c.c1)
  obtain ⟨k₀, hk₀⟩ := liftZ_map (q := q') (roundScale ((q' : ℝ) / q) (liftZ c.c0))
  obtain ⟨k₁, hk₁⟩ := liftZ_map (q := q') (roundScale ((q' : ℝ) / q) (liftZ c.c1))
  refine ⟨τ₀ + τ₁ * ι S, k₀ + k₁ * S, ?_, ?_⟩
  · simp only [phaseZ, rescale]
    rw [hk₀, hk₁]
    simp only [map_add, map_mul, map_natCast]
    rw [h₀, h₁]; ring
  · have hS' : canNormR (ι S) ≤ h := by rwa [canNormR_ι]
    have h0h : 0 ≤ h := (canNormR_nonneg _).trans hS'
    calc canNormR (τ₀ + τ₁ * ι S) ≤ canNormR τ₀ + canNormR τ₁ * canNormR (ι S) :=
          (canNormR_add_le _ _).trans (add_le_add le_rfl (canNormR_mul_le _ _))
      _ ≤ N * (1 / 2) + N * (1 / 2) * h :=
          add_le_add hb₀ (mul_le_mul hb₁ hS' (canNormR_nonneg _) (by positivity))
      _ = N * (1 / 2) * (1 + h) := by ring

/-- **Theorem** (rescaling, [CKKS17, Lemma 2]). If `(c, q, ν, B)` is a valid encryption of `m`
then `(RS_{q→q'}(c), q', r·ν, r·B + B_scale)` is a valid encryption of `r·m`, `r = q'/q`,
`B_scale = N/2·(1 + h)`. -/
theorem rescale_valid {q q' : ℕ} [NeZero q] [Fact (1 < q')] {S : NegacyclicRing ℤ N} {h : ℝ}
    (hS : canNorm S ≤ h) {c : Ct q N} {m : NegacyclicRing ℝ N} {ν B : ℝ}
    (hc : Valid S c m ν B) :
    Valid S (rescale q q' c) (⟪(q' : ℝ) / q⟫ * m) ((q' : ℝ) / q * ν)
      ((q' : ℝ) / q * B + N * (1 / 2) * (1 + h)) := by
  obtain ⟨hm, e, k, he, hph⟩ := hc
  obtain ⟨τ, k', hτ, hτb⟩ := phaseZ_rescale (q' := q') hS c
  have hr : 0 ≤ (q' : ℝ) / q := by positivity
  have Hr : ⟪(q' : ℝ) / q⟫ * (q : NegacyclicRing ℝ N) = (q' : NegacyclicRing ℝ N) := by
    rw [← map_natCast (algebraMap ℝ (NegacyclicRing ℝ N)), ← map_mul,
      ← map_natCast (algebraMap ℝ (NegacyclicRing ℝ N)) q']
    congr 1; field_simp [Nat.cast_ne_zero.2 (NeZero.ne q)]
  refine ⟨?_, ⟪(q' : ℝ) / q⟫ * e + τ, k + k', ?_, ?_⟩
  · rw [canNormR_smul, abs_of_nonneg hr]; exact mul_le_mul_of_nonneg_left hm hr
  · refine (canNormR_add_le _ _).trans (add_le_add ?_ hτb)
    rw [canNormR_smul, abs_of_nonneg hr]; exact mul_le_mul_of_nonneg_left he hr
  · rw [hτ, hph, map_add]
    linear_combination ι k * Hr

/-- **Theorem** (addition, [CKKS17, Lemma 3]). -/
theorem add_valid {q : ℕ} [Fact (1 < q)] {S : NegacyclicRing ℤ N} {c c' : Ct q N}
    {m m' : NegacyclicRing ℝ N} {ν ν' B B' : ℝ} (hc : Valid S c m ν B) (hc' : Valid S c' m' ν' B') :
    Valid S (add c c') (m + m') (ν + ν') (B + B') := by
  obtain ⟨hm, e, k, he, hph⟩ := hc
  obtain ⟨hm', e', k', he', hph'⟩ := hc'
  obtain ⟨j₀, hj₀⟩ := liftZ_add c.c0 c'.c0
  obtain ⟨j₁, hj₁⟩ := liftZ_add c.c1 c'.c1
  refine ⟨(canNormR_add_le _ _).trans (add_le_add hm hm'), e + e', k + k' + j₀ + j₁ * S,
    (canNormR_add_le _ _).trans (add_le_add he he'), ?_⟩
  simp only [phaseZ, add] at hph hph' ⊢
  rw [hj₀, hj₁]
  simp only [map_add, map_mul, map_natCast] at hph hph' ⊢
  linear_combination hph + hph'

/-- **Theorem** (encryption noise, [CKKS17, Lemma 1], worst case). With `pk = KeyGen(s, a, e)`,
`c = Enc_pk(m; v, e₀, e₁)` is a valid encryption of `m` with noise
`B_clean = B_v·B_e + B_{e₀} + B_{e₁}·h`. All small polynomials are given as integer
polynomials and reduced mod `q`. -/
theorem enc_valid {q : ℕ} [Fact (1 < q)] {S E V E₀ E₁ M : NegacyclicRing ℤ N} (a : Rq q N)
    {h Be Bv Be₀ Be₁ : ℝ} (hS : canNorm S ≤ h) (hE : canNorm E ≤ Be) (hV : canNorm V ≤ Bv)
    (hE₀ : canNorm E₀ ≤ Be₀) (hE₁ : canNorm E₁ ≤ Be₁) :
    Valid S (enc (keyGen ((π q) S) a ((π q) E)) ((π q) M) ((π q) V) ((π q) E₀) ((π q) E₁))
      (ι M) (canNorm M) (Bv * Be + Be₀ + Be₁ * h) := by
  have ha : a = (π q) (liftZ a) := (map_liftZ a).symm
  have hc0 : (enc (keyGen ((π q) S) a ((π q) E)) ((π q) M) ((π q) V) ((π q) E₀)
      ((π q) E₁)).c0 = (π q) (V * (-liftZ a * S + E) + M + E₀) := by
    simp only [enc, keyGen, map_add, map_mul, map_neg]; rw [← ha]
  have hc1 : (enc (keyGen ((π q) S) a ((π q) E)) ((π q) M) ((π q) V) ((π q) E₀)
      ((π q) E₁)).c1 = (π q) (V * liftZ a + E₁) := by
    simp only [enc, keyGen, map_add, map_mul]; rw [← ha]
  obtain ⟨k₀, hk₀⟩ := liftZ_map (q := q) (V * (-liftZ a * S + E) + M + E₀)
  obtain ⟨k₁, hk₁⟩ := liftZ_map (q := q) (V * liftZ a + E₁)
  refine ⟨(canNormR_ι M).le, ι (V * E + E₀ + E₁ * S), k₀ + k₁ * S, ?_, ?_⟩
  · rw [canNormR_ι]
    have h1 := canNorm_mul_le V E
    have h2 := canNorm_mul_le E₁ S
    have h3 := canNorm_add_le (V * E + E₀) (E₁ * S)
    have h4 := canNorm_add_le (V * E) E₀
    have hm1 : canNorm V * canNorm E ≤ Bv * Be :=
      mul_le_mul hV hE (canNorm_nonneg _) ((canNorm_nonneg _).trans hV)
    have hm2 : canNorm E₁ * canNorm S ≤ Be₁ * h :=
      mul_le_mul hE₁ hS (canNorm_nonneg _) ((canNorm_nonneg _).trans hE₁)
    linarith
  · simp only [phaseZ]
    rw [hc0, hc1, hk₀, hk₁]
    simp only [map_add, map_mul, map_neg, map_natCast]
    ring

/-- **Theorem** (phase of the evaluation key). Over `R_{P·q}`, `⟨evk, sk⟩ = e' + P·s²`. -/
theorem phaseZ_evkGen {Pq : ℕ} [Fact (1 < Pq)] (P : ℕ) {S E : NegacyclicRing ℤ N}
    (a : Rq Pq N) :
    ∃ k, ι (phaseZ S (evkGen P ((π Pq) S) a ((π Pq) E)))
      = ι E + (P : NegacyclicRing ℝ N) * ι S ^ 2 + (Pq : NegacyclicRing ℝ N) * ι k := by
  have ha : a = (π Pq) (liftZ a) := (map_liftZ a).symm
  have hc0 : (evkGen P ((π Pq) S) a ((π Pq) E)).c0
      = (π Pq) (-liftZ a * S + E + (P : NegacyclicRing ℤ N) * S ^ 2) := by
    simp only [evkGen, map_add, map_mul, map_neg, map_pow, map_natCast]; rw [← ha]
  obtain ⟨k₀, hk₀⟩ := liftZ_map (q := Pq) (-liftZ a * S + E + (P : NegacyclicRing ℤ N) * S ^ 2)
  refine ⟨k₀, ?_⟩
  simp only [phaseZ]
  rw [hc0, hk₀]
  simp only [evkGen, map_add, map_mul, map_neg, map_pow, map_natCast]
  ring

/-- **Theorem** (multiplication, [CKKS17, Lemma 3], worst case). With
`evk = KeyGen_evk(s, a', e')` over `R_{P·q}` and `‖e'‖^can ≤ B_{e'}`, `Mult_evk(c, c')` is a valid
encryption of `m·m'` with message bound `ν·ν'` and noise `ν·B' + ν'·B + B·B' + B_mult`, where
`B_mult = P⁻¹·q·B_ks + B_scale`, `B_ks = N/2·B_{e'}`, `B_scale = N/2·(1 + h)`. -/
theorem mult_valid {q P : ℕ} [NeZero q] [NeZero P] [Fact (1 < q)] [Fact (1 < P * q)]
    {S E' : NegacyclicRing ℤ N} {h Be : ℝ} (hS : canNorm S ≤ h) (hE' : canNorm E' ≤ Be)
    (a' : Rq (P * q) N) {c c' : Ct q N} {m m' : NegacyclicRing ℝ N} {ν ν' B B' : ℝ}
    (hc : Valid S c m ν B) (hc' : Valid S c' m' ν' B') :
    Valid S (mult P (evkGen P ((π (P * q)) S) a' ((π (P * q)) E')) c c') (m * m') (ν * ν')
      (ν * B' + ν' * B + B * B' + ((P : ℝ)⁻¹ * q * (N * (1 / 2) * Be) + N * (1 / 2) * (1 + h))) := by
  obtain ⟨hm, e, k, he, hph⟩ := hc
  obtain ⟨hm', e₂, k', he₂, hph'⟩ := hc'
  set evk := evkGen P ((π (P * q)) S) a' ((π (P * q)) E') with hevk
  obtain ⟨ke, hke⟩ := phaseZ_evkGen (Pq := P * q) P (S := S) (E := E') a'
  rw [← hevk] at hke
  set d₂ := c.c1 * c'.c1 with hd₂
  set D₂ := (π (P * q)) (liftZ d₂) with hD₂
  obtain ⟨kd, hkd⟩ := liftZ_map (q := P * q) (liftZ d₂)
  rw [← hD₂] at hkd
  obtain ⟨ju₀, hju₀⟩ := liftZ_mul (q := P * q) D₂ evk.c0
  obtain ⟨ju₁, hju₁⟩ := liftZ_mul (q := P * q) D₂ evk.c1
  obtain ⟨τ, kr, hτ, hτb⟩ := phaseZ_rescale (q := P * q) (q' := q) hS
    (⟨D₂ * evk.c0, D₂ * evk.c1⟩ : Ct (P * q) N)
  set u := rescale (P * q) q (⟨D₂ * evk.c0, D₂ * evk.c1⟩ : Ct (P * q) N) with hu
  obtain ⟨j₀, hj₀⟩ := liftZ_mul c.c0 c'.c0
  obtain ⟨j₁a, hj₁a⟩ := liftZ_mul c.c1 c'.c0
  obtain ⟨j₁b, hj₁b⟩ := liftZ_mul c'.c1 c.c0
  obtain ⟨j₁, hj₁⟩ := liftZ_add (c.c1 * c'.c0) (c'.c1 * c.c0)
  obtain ⟨j₂, hj₂⟩ := liftZ_mul c.c1 c'.c1
  obtain ⟨a₀, ha₀⟩ := liftZ_add (c.c0 * c'.c0) u.c0
  obtain ⟨a₁, ha₁⟩ := liftZ_add (c.c1 * c'.c0 + c'.c1 * c.c0) u.c1
  have hPq0 : ((P * q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_ne_zero (NeZero.ne P) (NeZero.ne q))
  have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne P)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have Hc : ⟪(q : ℝ) / ((P * q : ℕ) : ℝ)⟫ = ⟪(P : ℝ)⁻¹⟫ := by
    congr 1; push_cast; field_simp
  have HP : ⟪(P : ℝ)⁻¹⟫ * (P : NegacyclicRing ℝ N) = 1 := by
    rw [← map_natCast (algebraMap ℝ (NegacyclicRing ℝ N)), ← map_mul, inv_mul_cancel₀ hP0,
      map_one]
  rw [Hc] at hτ
  set K : NegacyclicRing ℤ N := j₀ + (j₁a + j₁b + j₁) * S + j₂ * S ^ 2 + kr + liftZ d₂ * ke
    + kd * (E' + (P : NegacyclicRing ℤ N) * S ^ 2 + ((P * q : ℕ) : NegacyclicRing ℤ N) * ke)
    + ju₀ + ju₁ * S + a₀ + a₁ * S + k * (phaseZ S c' - (q : NegacyclicRing ℤ N) * k')
    + (phaseZ S c - (q : NegacyclicRing ℤ N) * k) * k' + (q : NegacyclicRing ℤ N) * k * k'
    with hK
  have hν : 0 ≤ ν := (canNormR_nonneg _).trans hm
  have hB : 0 ≤ B := (canNormR_nonneg _).trans he
  refine ⟨(canNormR_mul_le _ _).trans (mul_le_mul hm hm' (canNormR_nonneg _) hν),
    m * e₂ + e * m' + e * e₂ + ⟪(P : ℝ)⁻¹⟫ * ι (liftZ d₂) * ι E' + τ, K, ?_, ?_⟩
  · have hB' : 0 ≤ B' := (canNormR_nonneg _).trans he₂
    have hBe : 0 ≤ Be := (canNorm_nonneg _).trans hE'
    have t1 : canNormR (m * e₂) ≤ ν * B' :=
      (canNormR_mul_le _ _).trans (mul_le_mul hm he₂ (canNormR_nonneg _) hν)
    have t2 : canNormR (e * m') ≤ ν' * B := by
      refine (canNormR_mul_le _ _).trans ?_
      rw [mul_comm ν']; exact mul_le_mul he hm' (canNormR_nonneg _) hB
    have t3 : canNormR (e * e₂) ≤ B * B' :=
      (canNormR_mul_le _ _).trans (mul_le_mul he he₂ (canNormR_nonneg _) hB)
    have hd : canNorm (liftZ d₂) ≤ N * ((q : ℝ) / 2) := canNorm_liftZ_le d₂
    have t4 : canNormR (⟪(P : ℝ)⁻¹⟫ * ι (liftZ d₂) * ι E') ≤ (P : ℝ)⁻¹ * q * (N * (1 / 2) * Be) := by
      refine (canNormR_mul_le _ _).trans ?_
      rw [canNormR_smul, canNormR_ι, canNormR_ι, abs_of_nonneg (by positivity)]
      have hPi : 0 ≤ (P : ℝ)⁻¹ := by positivity
      calc (P : ℝ)⁻¹ * canNorm (liftZ d₂) * canNorm E'
          ≤ (P : ℝ)⁻¹ * (N * ((q : ℝ) / 2)) * Be :=
            mul_le_mul (mul_le_mul_of_nonneg_left hd hPi) hE' (canNorm_nonneg _) (by positivity)
        _ = (P : ℝ)⁻¹ * q * (N * (1 / 2) * Be) := by ring
    have s1 := canNormR_add_le (m * e₂ + e * m' + e * e₂ + ⟪(P : ℝ)⁻¹⟫ * ι (liftZ d₂) * ι E') τ
    have s2 := canNormR_add_le (m * e₂ + e * m' + e * e₂) (⟪(P : ℝ)⁻¹⟫ * ι (liftZ d₂) * ι E')
    have s3 := canNormR_add_le (m * e₂ + e * m') (e * e₂)
    have s4 := canNormR_add_le (m * e₂) (e * m')
    linarith
  · have I := fun {x y : NegacyclicRing ℤ N} (hxy : x = y) => congrArg ι hxy
    have e₀ := I ha₀; have e₁ := I ha₁; have f₀ := I hj₀; have f₁ := I hj₁
    have f₁a := I hj₁a; have f₁b := I hj₁b; have f₂ := I hj₂; have g₀ := I hju₀
    have g₁ := I hju₁; have g₂ := I hkd
    simp only [map_add, map_mul, map_natCast, Nat.cast_mul] at e₀ e₁ f₀ f₁ f₁a f₁b f₂ g₀ g₁ g₂
    simp only [phaseZ, map_add, map_mul, Nat.cast_mul] at hph hph' hτ hke
    rw [hK]
    simp only [phaseZ, mult, map_add, map_mul, map_natCast, map_pow, map_sub, Nat.cast_mul]
    rw [← hd₂] at f₂
    linear_combination e₀ + ι S * e₁ + f₀ + ι S * f₁ + ι S * f₁a + ι S * f₁b + ι S ^ 2 * f₂
      + hτ + ⟪(P : ℝ)⁻¹⟫ * g₀ + ⟪(P : ℝ)⁻¹⟫ * ι S * g₁
      + ⟪(P : ℝ)⁻¹⟫ * (ι (liftZ evk.c0) + ι (liftZ evk.c1) * ι S) * g₂
      + ⟪(P : ℝ)⁻¹⟫ * (ι (liftZ d₂) + (P : NegacyclicRing ℝ N) * q * ι kd) * hke
      + (ι (liftZ c'.c0) + ι (liftZ c'.c1) * ι S - q * ι k') * hph + (m + e + q * ι k - q * ι k) * hph'
      + (ι (liftZ d₂) * ι S ^ 2 + q * (ι ju₀ + ι ju₁ * ι S
          + ι kd * (ι E' + P * ι S ^ 2 + P * q * ι ke) + ι (liftZ d₂) * ι ke)) * HP

end FheSchemes.CKKS
