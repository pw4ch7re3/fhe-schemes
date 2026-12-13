/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Probability.QuadraticHash

/-!
# The quadratic hash modulo a squarefree integer ([CMNT11, Corollary 4.1, Appendix C])

"**Corollary 4.1.** When `q` is a product of distinct primes greater than `2^α`, the hash
function family `H` is `ε`-pairwise independent, with
`ε = (log q / log p)·(e/p + β²·2^{(log q)/(log p)}/2^{αβ² − 2(α+1)β})` where `p` is the smallest
prime factor of `q`."

The proof is Appendix C's:
* the Chinese remainder theorem makes the collision probability multiplicative
  (`collFrac_mul`, `collFrac_prod`);
* if `b − b'` has rank `≥ 2` modulo every `p_ℓ`, `Pr[h(b) = h(b')] ≤ (1/q)·(1 + 1/p)^k`;
  otherwise `Pr ≤ 2^k/q`;
* at most `k·β²·2^{2αβ}` inputs `b'` give rank `1` modulo some `p_ℓ` (`card_bad_le`).

`cor_4_1_sharp` gives `ε = ((1 + 1/p)^k − 1) + k·β²·2^{2αβ}·(2^k − 1)/2^{αβ²}` for `k` primes
all `≥ p`; `cor_4_1` derives the paper's form. **Note.** The step
"`(1 + 1/p)^k ≤ 1 + e·k/p`" of Appendix C needs `k ≤ p`; we assume
`log q / log p ≤ p` (in the application `p > 2^λ` and `k ≤ γ`).
-/

namespace FheSchemes.QuadraticHash

open Finset BilinearZeros

variable {β α : ℕ}

/-- `qhash` commutes with ring homomorphisms. -/
lemma map_qhash {n m : ℕ} (off : Input β α → ℤ) (f : ZMod n →+* ZMod m) (uv : Key n β)
    (b : Input β α) : f (qhash off uv b) = qhash off (f ∘ uv.1, f ∘ uv.2) b := by
  simp [qhash, map_sum, map_mul, map_natCast, map_sub, map_intCast]

/-- The CRT bijection on keys. -/
def crtKey {m k : ℕ} (h : m.Coprime k) : Key (m * k) β ≃ Key m β × Key k β :=
  let E : (Fin β → ZMod (m * k)) ≃ (Fin β → ZMod m) × (Fin β → ZMod k) :=
    (Equiv.arrowCongr (Equiv.refl _) (ZMod.chineseRemainder h).toEquiv).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)
  (E.prodCongr E).trans (Equiv.prodProdProdComm _ _ _ _)

/-- The collision probability `Pr_{h←H}[h(b) = h(b')]` modulo `n` (`0` for `n = 0`). -/
noncomputable def collFrac (off : Input β α → ℤ) (n : ℕ) (b b' : Input β α) : ℝ :=
  if h : n = 0 then 0 else
    haveI : NeZero n := ⟨h⟩
    collProb (qhash (q := n) off) b b'

lemma collFrac_eq (off : Input β α → ℤ) {n : ℕ} [NeZero n] (b b' : Input β α) :
    collFrac off n b b' = collProb (qhash (q := n) off) b b' := by
  rw [collFrac, dif_neg (NeZero.ne n)]

lemma collFrac_nonneg (off : Input β α → ℤ) (n : ℕ) (b b' : Input β α) :
    0 ≤ collFrac off n b b' := by
  unfold collFrac; split_ifs; · rfl
  · unfold collProb; positivity

/-- **CRT**: the collision probability is multiplicative over coprime moduli. -/
theorem collFrac_mul (off : Input β α → ℤ) {m k : ℕ} [NeZero m] [NeZero k] (h : m.Coprime k)
    (b b' : Input β α) :
    haveI : NeZero (m * k) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne k)⟩
    collFrac off (m * k) b b' = collFrac off m b b' * collFrac off k b b' := by
  haveI : NeZero (m * k) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne k)⟩
  rw [collFrac_eq, collFrac_eq, collFrac_eq]
  unfold collProb
  set e := ZMod.chineseRemainder h
  have hiff : ∀ uv : Key (m * k) β, qhash off uv b = qhash off uv b' ↔
      qhash off (crtKey h uv).1 b = qhash off (crtKey h uv).1 b' ∧
      qhash off (crtKey h uv).2 b = qhash off (crtKey h uv).2 b' := by
    intro uv
    have h1 := map_qhash off ((RingHom.fst _ _).comp e.toRingHom) uv b
    have h1' := map_qhash off ((RingHom.fst _ _).comp e.toRingHom) uv b'
    have h2 := map_qhash off ((RingHom.snd _ _).comp e.toRingHom) uv b
    have h2' := map_qhash off ((RingHom.snd _ _).comp e.toRingHom) uv b'
    have hc1 : (crtKey h uv).1 = (((RingHom.fst _ _).comp e.toRingHom) ∘ uv.1,
        ((RingHom.fst _ _).comp e.toRingHom) ∘ uv.2) := rfl
    have hc2 : (crtKey h uv).2 = (((RingHom.snd _ _).comp e.toRingHom) ∘ uv.1,
        ((RingHom.snd _ _).comp e.toRingHom) ∘ uv.2) := rfl
    rw [hc1, hc2, ← h1, ← h1', ← h2, ← h2']
    simp only [RingHom.comp_apply, RingHom.coe_fst, RingHom.coe_snd, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom]
    rw [← Prod.ext_iff, e.injective.eq_iff]
  have hcard : #{uv : Key (m * k) β | qhash off uv b = qhash off uv b'} =
      #{a : Key m β | qhash off a b = qhash off a b'} * #{c : Key k β | qhash off c b = qhash off c b'} := by
    rw [← card_product, ← filter_product, univ_product_univ]
    exact card_equiv (crtKey h) fun uv => by simp [hiff]
  rw [hcard, card_key, card_key, card_key]
  push_cast
  field_simp
  ring

lemma collFrac_one (off : Input β α → ℤ) (b b' : Input β α) : collFrac off 1 b b' = 1 := by
  rw [collFrac_eq]
  unfold collProb
  have : (univ.filter fun uv : Key 1 β => qhash off uv b = qhash off uv b') = univ := by
    ext uv; simp only [mem_filter, mem_univ, true_and, iff_true]; exact Subsingleton.elim _ _
  rw [this, card_univ]
  simp

/-- **CRT, `k` primes**: `Pr = Π_ℓ Pr_ℓ` for `q = Π_ℓ p_ℓ` with distinct primes. -/
theorem collFrac_prod (off : Input β α → ℤ) (b b' : Input β α) :
    ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      collFrac off (∏ p ∈ s, p) b b' = ∏ p ∈ s, collFrac off p b b' := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp [collFrac_one off]
  | insert a s ha ih =>
    intro hs
    have hpa : a.Prime := hs a (mem_insert_self _ _)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (mem_insert_of_mem hp)
    rw [prod_insert ha, prod_insert ha, ← ih hs']
    haveI : NeZero a := ⟨hpa.ne_zero⟩
    haveI : NeZero (∏ p ∈ s, p) := ⟨(prod_pos fun p hp => (hs' p hp).pos).ne'⟩
    have hcop : a.Coprime (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes hpa (hs' p hp)).mpr fun e => ha (e ▸ hp)
    exact collFrac_mul off hcop b b'

/-! ### Bounds -/

section Bounds

variable (off : Input β α → ℤ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (h2 : ∀ p ∈ s, 2 ^ α ≤ p)

/-- `b' ≠ b` gives rank `≤ 1` modulo some `p_ℓ`. -/
def Bad (b b' : Input β α) : Prop := ∃ p ∈ s, Minor0 (diffA (q := p) b b')

instance (b b' : Input β α) : Decidable (Bad s b b') := by unfold Bad; infer_instance

include hs h2 in
lemma collFrac_le_one_prime {b b' : Input β α} (hb : b ≠ b') {p : ℕ} (hp : p ∈ s) :
    collFrac off p b b' ≤ 1 / p +
      if Minor0 (diffA (q := p) b b') then (1 : ℝ) / p else 1 / (p : ℝ) ^ 2 := by
  haveI : Fact p.Prime := ⟨hs p hp⟩
  rw [collFrac_eq]
  have := collProb_sub_le (q := p) off (h2 p hp) hb
  linarith

include hs h2 in
/-- If `b − b'` has rank `≥ 2` modulo every `p_ℓ`: `Pr ≤ (1/q)·(1 + 1/p₀)^k`. -/
lemma collFrac_good_le {p0 : ℕ} (hp0 : ∀ p ∈ s, p0 ≤ p) (hp00 : 0 < p0) {b b' : Input β α}
    (hb : b ≠ b') (hg : ¬ Bad s b b') :
    collFrac off (∏ p ∈ s, p) b b' ≤ (1 / (∏ p ∈ s, p : ℕ)) * (1 + 1 / (p0 : ℝ)) ^ #s := by
  rw [collFrac_prod off b b' s hs]
  have hb1 : ∀ p ∈ s, collFrac off p b b' ≤ (1 / (p : ℝ)) * (1 + 1 / p0) := by
    intro p hp
    have hpos : (0 : ℝ) < p := by exact_mod_cast (hs p hp).pos
    have h := collFrac_le_one_prime off s hs h2 hb hp
    have hm : ¬ Minor0 (diffA (q := p) b b') := fun hm => hg ⟨p, hp, hm⟩
    rw [if_neg hm] at h
    have hpp : (p0 : ℝ) ≤ p := by exact_mod_cast hp0 p hp
    have hp0r : (0 : ℝ) < p0 := by exact_mod_cast hp00
    calc collFrac off p b b' ≤ 1 / p + 1 / (p : ℝ) ^ 2 := h
      _ = (1 / (p : ℝ)) * (1 + 1 / p) := by ring
      _ ≤ (1 / (p : ℝ)) * (1 + 1 / p0) := by gcongr
  calc ∏ p ∈ s, collFrac off p b b' ≤ ∏ p ∈ s, ((1 / (p : ℝ)) * (1 + 1 / p0)) :=
        Finset.prod_le_prod₀ (fun p _ => collFrac_nonneg _ _ _ _) hb1
    _ = _ := by
        rw [prod_mul_distrib, prod_const]; push_cast
        simp [one_div, Finset.prod_inv_distrib]

include hs h2 in
/-- In general (`b ≠ b'`): `Pr ≤ 2^k/q`. -/
lemma collFrac_bad_le {b b' : Input β α} (hb : b ≠ b') :
    collFrac off (∏ p ∈ s, p) b b' ≤ 2 ^ #s / (∏ p ∈ s, p : ℕ) := by
  rw [collFrac_prod off b b' s hs]
  have hb1 : ∀ p ∈ s, collFrac off p b b' ≤ 2 / (p : ℝ) := by
    intro p hp
    have hpos : (1 : ℝ) ≤ p := by exact_mod_cast (hs p hp).one_lt.le
    have h := collFrac_le_one_prime off s hs h2 hb hp
    have e : (2 : ℝ) / p = 1 / p + 1 / p := by ring
    split_ifs at h
    · linarith
    · have : 1 / (p : ℝ) ^ 2 ≤ 1 / p := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
  calc ∏ p ∈ s, collFrac off p b b' ≤ ∏ p ∈ s, (2 / (p : ℝ)) :=
        Finset.prod_le_prod₀ (fun p _ => collFrac_nonneg _ _ _ _) hb1
    _ = _ := by rw [prod_div_distrib, prod_const]; push_cast; rfl

include h2 in
/-- **Count of bad `b'`** ([CMNT11, App. C], sharpened): at most `k·β²·2^{2αβ}`. -/
lemma card_bad_le (hs : ∀ p ∈ s, p.Prime) (b : Input β α) :
    #{b' ∈ univ.erase b | Bad s b b'} ≤ #s * (β ^ 2 * (2 ^ α) ^ (2 * β)) := by
  have hsub : (univ.erase b).filter (fun b' => Bad s b b') ⊆
      s.biUnion fun p => (univ.erase b).filter fun b' => Minor0 (diffA (q := p) b b') := by
    intro b' hb'
    rw [mem_filter] at hb'
    obtain ⟨hb', p, hp, hm⟩ := hb'
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hb', hm⟩⟩
  refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  haveI : Fact p.Prime := ⟨hs p hp⟩
  exact card_minor0_le (h2 p hp) b

include hs h2 in
/-- **Corollary 4.1** ([CMNT11, App. C]), sharp form: for `q = Π_{p∈s} p` (distinct primes,
all `≥ 2^α` and `≥ p₀`), the family is `ε`-pairwise independent with
`ε = ((1 + 1/p₀)^k − 1) + k·β²·2^{2αβ}·(2^k − 1)/2^{αβ²}`, `k = #s`. -/
theorem cor_4_1_sharp {q : ℕ} [NeZero q] (hq : q = ∏ p ∈ s, p) {p0 : ℕ}
    (hp0 : ∀ p ∈ s, p0 ≤ p) (hp00 : 0 < p0) :
    PairwiseIndep (qhash (q := q) (β := β) (α := α) off)
      (((1 + 1 / (p0 : ℝ)) ^ #s - 1) +
        #s * (β ^ 2 * 2 ^ (2 * α * β)) * (2 ^ #s - 1) / 2 ^ (α * β ^ 2)) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (NeZero.pos q)
  set k := #s
  set G : ℝ := (1 + 1 / (p0 : ℝ)) ^ k - 1
  have hG : 0 ≤ G := by
    simp only [G]
    have h0 : (0 : ℝ) ≤ 1 / (p0 : ℝ) := by positivity
    have h1 : (1 : ℝ) ≤ 1 + 1 / (p0 : ℝ) := by linarith
    have : (1 : ℝ) ≤ (1 + 1 / (p0 : ℝ)) ^ k := one_le_pow₀ h1
    linarith
  have h2k : (0 : ℝ) ≤ 2 ^ k - 1 := by have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num); linarith
  set R : ℝ := k * (β ^ 2 * 2 ^ (2 * α * β))
  set nX : ℝ := (Fintype.card (Input β α) : ℝ)
  have hX : nX = 2 ^ (α * β ^ 2) := by simp only [nX, card_input]; push_cast; rfl
  have hcp : ∀ b b' : Input β α, collProb (qhash (q := q) off) b b' = collFrac off q b b' := by
    intro b b'; rw [← collFrac_eq]
  have hbad : ∀ b : Input β α, (#{b' ∈ univ.erase b | Bad s b b'} : ℝ) ≤ R := by
    intro b
    have := card_bad_le s h2 hs b
    have e : ((k * (β ^ 2 * (2 ^ α) ^ (2 * β)) : ℕ) : ℝ) = R := by
      simp only [R]; push_cast; rw [← pow_mul]; ring_nf
    rw [← e]; exact_mod_cast this
  unfold PairwiseIndep
  rw [ZMod.card]
  have hrow : ∀ b : Input β α, ∑ b' ∈ univ.erase b, (collProb (qhash (q := q) off) b b' - 1 / q) ≤
      R * (2 ^ k - 1) / q + nX * G / q := by
    intro b
    calc ∑ b' ∈ univ.erase b, (collProb (qhash (q := q) off) b b' - 1 / q)
        ≤ ∑ b' ∈ univ.erase b, ((if Bad s b b' then (2 ^ k - 1 : ℝ) / q else 0) + G / q) := by
          refine sum_le_sum fun b' hb' => ?_
          have hne : b ≠ b' := (ne_of_mem_erase hb').symm
          rw [hcp]
          split_ifs with hB
          · have := collFrac_bad_le off s hs h2 hne
            rw [← hq] at this
            have : G / q ≥ 0 := by positivity
            have e : (2 ^ k - 1 : ℝ) / q = 2 ^ k / q - 1 / q := by ring
            linarith
          · have := collFrac_good_le off s hs h2 hp0 hp00 hne hB
            rw [← hq] at this
            have e : G / q = 1 / q * (1 + 1 / (p0 : ℝ)) ^ k - 1 / q := by simp only [G]; ring
            linarith
      _ = #{b' ∈ univ.erase b | Bad s b b'} * ((2 ^ k - 1 : ℝ) / q) +
            #(univ.erase b) * (G / q) := by
          rw [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, sum_const,
            nsmul_eq_mul, nsmul_eq_mul, filter_erase]
      _ ≤ R * ((2 ^ k - 1 : ℝ) / q) + nX * (G / q) := by
          gcongr
          · exact hbad b
          · simp only [nX]; exact_mod_cast (card_erase_le).trans (card_univ).le
      _ = R * (2 ^ k - 1) / q + nX * G / q := by ring
  refine (sum_le_sum fun b _ => hrow b).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  have hX' : (Fintype.card (Input β α) : ℝ) = 2 ^ (α * β ^ 2) := hX
  rw [hX', hX]
  have : (2 : ℝ) ^ (α * β ^ 2) ≠ 0 := by positivity
  field_simp
  ring

include hs h2 in
/-- **Corollary 4.1** ([CMNT11, §4.3, App. C]) in the paper's form: for `q = Π_{p∈s} p`
(distinct primes `> 2^α`), with `p₀ = min s` and `L = log q / log p₀ ≤ p₀`,
`ε = L·(e/p₀ + β²·2^L/2^{αβ² − 2(α+1)β})`. -/
theorem cor_4_1 {q : ℕ} [NeZero q] (hq : q = ∏ p ∈ s, p) {p0 : ℕ} (hp0s : p0 ∈ s)
    (hp0 : ∀ p ∈ s, p0 ≤ p) (hL : Real.log q / Real.log p0 ≤ p0) :
    PairwiseIndep (qhash (q := q) (β := β) (α := α) off)
      (Real.log q / Real.log p0 * (Real.exp 1 / p0 +
        β ^ 2 * (2 : ℝ) ^ (Real.log q / Real.log p0) /
          (2 : ℝ) ^ ((α * β ^ 2 : ℕ) - (2 * (α + 1) * β : ℕ) : ℝ))) := by
  have hp0p : p0.Prime := hs p0 hp0s
  have hp00 : 0 < p0 := hp0p.pos
  refine (cor_4_1_sharp off s hs h2 hq hp0 hp00).mono ?_
  set k := #s
  set L := Real.log q / Real.log p0
  have hlog0 : 0 < Real.log p0 := Real.log_pos (by exact_mod_cast hp0p.one_lt)
  have hkL : (k : ℝ) ≤ L := by
    rw [le_div_iff₀ hlog0, ← Real.log_pow]
    refine Real.log_le_log (by have := hp0p.pos; positivity) ?_
    rw [hq]
    have : p0 ^ k ≤ ∏ p ∈ s, p := by
      rw [← prod_const]; exact Finset.prod_le_prod hp0
    exact_mod_cast this
  have hp0r : (0 : ℝ) < p0 := by exact_mod_cast hp00
  have hkp : (k : ℝ) / p0 ≤ 1 := by rw [div_le_one hp0r]; linarith
  -- first term: `(1 + 1/p₀)^k − 1 ≤ 2k/p₀ ≤ e·L/p₀`
  have hG : (1 + 1 / (p0 : ℝ)) ^ k - 1 ≤ L * (Real.exp 1 / p0) := by
    have h1 : (1 + 1 / (p0 : ℝ)) ^ k ≤ Real.exp (k / p0) := by
      calc (1 + 1 / (p0 : ℝ)) ^ k ≤ Real.exp (1 / p0) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (p0 : ℝ))]) k
        _ = Real.exp (k / p0) := by rw [← Real.exp_nat_mul]; ring_nf
    have h2' := Real.abs_exp_sub_one_le (x := (k : ℝ) / p0)
      (by rw [abs_of_nonneg (by positivity)]; exact hkp)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ k / p0)] at h2'
    have h3 := (le_abs_self _).trans h2'
    have he : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
    calc (1 + 1 / (p0 : ℝ)) ^ k - 1 ≤ 2 * (k / p0) := by linarith
      _ ≤ Real.exp 1 * (L / p0) := by gcongr
      _ = L * (Real.exp 1 / p0) := by ring
  -- second term
  have hS : (k : ℝ) * (β ^ 2 * 2 ^ (2 * α * β)) * (2 ^ k - 1) / 2 ^ (α * β ^ 2) ≤
      L * (β ^ 2 * (2 : ℝ) ^ L / (2 : ℝ) ^ ((α * β ^ 2 : ℕ) - (2 * (α + 1) * β : ℕ) : ℝ)) := by
    have e1 : (2 : ℝ) ^ ((α * β ^ 2 : ℕ) - (2 * (α + 1) * β : ℕ) : ℝ) =
        2 ^ (α * β ^ 2) / 2 ^ (2 * (α + 1) * β) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
    rw [e1]
    have h2L : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ L := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hkL
    have h22 : (2 : ℝ) ^ (2 * α * β) ≤ 2 ^ (2 * (α + 1) * β) :=
      pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have hpos : (0 : ℝ) < 2 ^ (α * β ^ 2) := by positivity
    rw [div_div_eq_mul_div, mul_div_assoc', div_le_div_iff_of_pos_right hpos]
    have hL0 : (0 : ℝ) ≤ L := (Nat.cast_nonneg k).trans hkL
    have : (2 : ℝ) ^ k - 1 ≤ 2 ^ L := by linarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (0 : ℝ) ≤ 2 ^ k - 1 := by have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num); linarith
    calc (k : ℝ) * (β ^ 2 * 2 ^ (2 * α * β)) * (2 ^ k - 1)
        ≤ L * (β ^ 2 * 2 ^ (2 * (α + 1) * β)) * (2 : ℝ) ^ L := by gcongr
      _ = L * (β ^ 2 * (2 : ℝ) ^ L * 2 ^ (2 * (α + 1) * β)) := by ring
  rw [mul_add]
  linarith

end Bounds

end FheSchemes.QuadraticHash
