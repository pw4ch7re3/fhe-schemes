/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Security.SolverB

/-!
# The success probability of one run of `B` ([DGHV10, §4.1.1])

"Consider now a single run of `B` when it is given access to `D_{γ,ρ}(p)` for some `p ∈ P`."
The paper's count ("with probability `1/2` the good event `G` happens ... `B` generates some
`pk ∈ PK_p` with probability `ε′ ≥ ε/4 − negl`") leaves out the pair `z*_1, z*_2` and the size of
`q_p(x_0)`. We bound one run from below using only its first key attempt and its first pair:

* `pairD`, `pairD_eq`: a pair of fresh samples, as uniform coins;
* `pairGood`, `prob_pairGood_ge`: if `q_p(x_0) ≥ v_0`, the pair has quotients
  `2^{ρ+1} < m_1`, `m_1, m_2 < v_0` with no common odd divisor `> 1` with probability
  `≥ (v_0/N)²·(7/18 − (2^{ρ+1} + 4)/v_0)` (`prob_oddCoprime_ge` on `[0, v_0)`);
* `prob_qp_lt_le`: `q_p(x_0) < v_0` (all `τ + 1` quotients `< v_0`) with probability
  `(v_0/N)^{τ+1}`.
-/

namespace FheSchemes.DGHV

open PMF ApproxGCD Finset OComp
open scoped Classical

/-- A pair of independent samples. -/
noncomputable def pairD (D : PMF ℤ) : PMF (ℤ × ℤ) := D.bind fun a => D.map fun b => (a, b)

variable {γ ρ p : ℕ}

theorem pairD_eq [Nonempty (Coin γ ρ p)] :
    pairD (ApproxGCD.dist γ ρ p) =
      (uniform (Coin γ ρ p × Coin γ ρ p)).map fun c => (xOf γ ρ p c.1, xOf γ ρ p c.2) := by
  rw [pairD, dist_eq_map, uniform_prod (α := Coin γ ρ p) (β := Coin γ ρ p), PMF.map_bind,
    PMF.bind_map]
  congr 1; funext a
  simp only [Function.comp_apply]
  rw [PMF.map_comp, PMF.map_comp]; rfl

/-- The first pair is good for a key with `q_p(x_0) = q0` (the hypotheses of `runB_correct`). -/
def pairGood (p R n fuel : ℕ) (q0 : ℤ) (z : ℤ × ℤ) : Prop :=
  ∃ m₁ m₂ : ℕ, Rep p R z.1 m₁ ∧ Rep p R z.2 m₂ ∧ (m₁ : ℤ) < q0 ∧ (m₂ : ℤ) < q0 ∧
    (∀ d, Odd d → d ∣ m₁ → d ∣ m₂ → d = 1) ∧ 2 * R < m₁ ∧
    Nat.size m₁ + Nat.size m₂ < n ∧ Nat.size m₁ < fuel

lemma size_lt_of_lt_qCount (hp : 0 < p) {m : ℕ} (hm : m < qCount γ p) : Nat.size m ≤ γ := by
  rw [Nat.size_le]
  have := (lt_qCount_iff hp m).mp hm
  nlinarith

/-- **The first pair is good with constant probability** when `q_p(x_0) ≥ v_0`, for samples
`q·p + r` with uniform coins `q ∈ [0, N)`, `r ∈ (−2^ρ, 2^ρ)`, `N ≤ 2^γ`. -/
theorem prob_pairGood_ge_coins {N : ℕ} [Nonempty (Fin N × Fin (rCount ρ))] (hNγ : N ≤ 2 ^ γ)
    {n fuel v0 : ℕ} (hn : 2 * γ < n) (hf : γ < fuel)
    (hv0 : 0 < v0) (hvN : v0 ≤ N) {q0 : ℤ} (hq0 : (v0 : ℤ) ≤ q0) :
    ((v0 : ℝ) / N) ^ 2 * (7 / 18 - (2 * 2 ^ ρ + 4) / v0) ≤
      prob ((uniform ((Fin N × Fin (rCount ρ)) × (Fin N × Fin (rCount ρ)))).map fun c =>
        (((c.1.1 : ℕ) : ℤ) * p + noiseOf ρ c.1.2, ((c.2.1 : ℕ) : ℤ) * p + noiseOf ρ c.2.2))
        {z | pairGood p (2 ^ ρ) n fuel q0 z} := by
  set M := rCount ρ
  have hM : 0 < M := by simp [M, rCount]
  have hN : 0 < N := by omega
  haveI : NeZero v0 := ⟨hv0.ne'⟩
  have hsz : ∀ m, m < N → Nat.size m ≤ γ := fun m hm => by
    rw [Nat.size_le]; omega
  rw [prob_map, prob_uniform]
  set S : Finset (Fin v0 × Fin v0) := univ.filter fun x =>
    2 * 2 ^ ρ < (x.1 : ℕ) ∧ ∀ d, Odd d → d ∣ (x.1 : ℕ) → d ∣ (x.2 : ℕ) → d = 1
  -- the good coins contain an injective image of `S × noise²`
  have hinj : (S ×ˢ (univ : Finset (Fin M × Fin M))).card ≤
      (univ.filter fun c : (Fin N × Fin M) × (Fin N × Fin M) => c ∈ (fun c : (Fin N × Fin M) ×
        (Fin N × Fin M) => (((c.1.1 : ℕ) : ℤ) * p + noiseOf ρ c.1.2,
          ((c.2.1 : ℕ) : ℤ) * p + noiseOf ρ c.2.2)) ⁻¹' {z | pairGood p (2 ^ ρ) n fuel q0 z}).card := by
    refine card_le_card_of_injOn
      (fun x => ((⟨x.1.1, x.1.1.isLt.trans_le hvN⟩, x.2.1), (⟨x.1.2, x.1.2.isLt.trans_le hvN⟩,
        x.2.2))) ?_ ?_
    · intro x hx
      simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and, Set.mem_setOf_eq,
        coe_univ, Set.mem_univ, and_true, S] at hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, Set.mem_preimage]
      have hv1 : ((x.1.1 : ℕ) : ℤ) < q0 := by have := x.1.1.isLt; omega
      have hv2 : ((x.1.2 : ℕ) : ℤ) < q0 := by have := x.1.2.isLt; omega
      have hs1 := hsz _ (x.1.1.isLt.trans_le hvN)
      have hs2 := hsz _ (x.1.2.isLt.trans_le hvN)
      refine ⟨x.1.1, x.1.2, ⟨noiseOf ρ x.2.1, rfl, (abs_noiseOf_lt ρ _).le⟩,
        ⟨noiseOf ρ x.2.2, rfl, (abs_noiseOf_lt ρ _).le⟩, hv1, hv2, hx.2, hx.1, by omega,
        by omega⟩
    · intro x _ y _ hxy
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hxy
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hxy
      ext <;> simp_all
  -- counting `S`
  have hodd := prob_oddCoprime_ge v0
  rw [prob_uniform] at hodd
  simp only [Fintype.card_prod, Fintype.card_fin, Set.mem_setOf_eq] at hodd
  have hsmall : ((univ.filter fun x : Fin v0 × Fin v0 => (x.1 : ℕ) ≤ 2 * 2 ^ ρ).card : ℝ) ≤
      (2 * 2 ^ ρ + 1) * v0 := by
    have h1 : (univ.filter fun x : Fin v0 × Fin v0 => (x.1 : ℕ) ≤ 2 * 2 ^ ρ) ⊆
        (univ.filter fun u : Fin v0 => (u : ℕ) < 2 * 2 ^ ρ + 1) ×ˢ univ := by
      intro x hx; simp only [mem_filter, mem_univ, true_and] at hx; simp; omega
    have h2 : (univ.filter fun u : Fin v0 => (u : ℕ) < 2 * 2 ^ ρ + 1).card ≤ 2 * 2 ^ ρ + 1 := by
      have : (univ.filter fun u : Fin v0 => (u : ℕ) < 2 * 2 ^ ρ + 1).map Fin.valEmbedding ⊆
          range (2 * 2 ^ ρ + 1) := by
        intro x hx; simp only [mem_map, mem_filter, mem_univ, true_and,
          Fin.valEmbedding_apply] at hx; obtain ⟨u, hu, rfl⟩ := hx; simpa using hu
      simpa using card_le_card this
    have h3 : ((univ.filter fun u : Fin v0 => (u : ℕ) < 2 * 2 ^ ρ + 1) ×ˢ
        (univ : Finset (Fin v0))).card ≤ (2 * 2 ^ ρ + 1) * v0 := by
      rw [card_product, card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ h2
    have := (card_le_card h1).trans h3
    exact_mod_cast this
  have hS : ((univ.filter fun x : Fin v0 × Fin v0 =>
      ∀ d, Odd d → d ∣ (x.1 : ℕ) → d ∣ (x.2 : ℕ) → d = 1).card : ℝ) ≤
      S.card + (univ.filter fun x : Fin v0 × Fin v0 => (x.1 : ℕ) ≤ 2 * 2 ^ ρ).card := by
    have : (univ.filter fun x : Fin v0 × Fin v0 =>
        ∀ d, Odd d → d ∣ (x.1 : ℕ) → d ∣ (x.2 : ℕ) → d = 1) ⊆
        S ∪ univ.filter fun x : Fin v0 × Fin v0 => (x.1 : ℕ) ≤ 2 * 2 ^ ρ := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and, mem_union, S] at hx ⊢
      by_cases h : 2 * 2 ^ ρ < (x.1 : ℕ)
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr (by omega)
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  have hv0r : (0 : ℝ) < v0 := by exact_mod_cast hv0
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hScard : (v0 : ℝ) ^ 2 * (7 / 18 - (2 * 2 ^ ρ + 4) / v0) ≤ S.card := by
    rw [le_div_iff₀ (by positivity)] at hodd
    push_cast at hodd
    have e : (v0 : ℝ) ^ 2 * (7 / 18 - (2 * 2 ^ ρ + 4) / v0) =
        (7 / 18 - 3 / v0) * (v0 * v0) - (2 * 2 ^ ρ + 1) * v0 := by
      field_simp; ring
    rw [e]; linarith
  have hcard : ((S ×ˢ (univ : Finset (Fin M × Fin M))).card : ℝ) = S.card * (M * M) := by
    rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hcC : (Fintype.card ((Fin N × Fin M) × (Fin N × Fin M)) : ℝ) = (N * M) * (N * M) := by
    simp [Fintype.card_prod, M]
  rw [hcC, le_div_iff₀ (by positivity)]
  have hinj' := (Nat.cast_le (α := ℝ)).mpr hinj
  rw [hcard] at hinj'
  refine le_trans ?_ hinj'
  have e2 : ((v0 : ℝ) / N) ^ 2 * (7 / 18 - (2 * 2 ^ ρ + 4) / v0) * (N * M * (N * M)) =
      (v0 : ℝ) ^ 2 * (7 / 18 - (2 * 2 ^ ρ + 4) / v0) * (M * M) := by
    field_simp
  rw [e2]
  exact mul_le_mul_of_nonneg_right hScard (by positivity)

/-- **The first pair is good with constant probability** when `q_p(x_0) ≥ v_0`. -/
theorem prob_pairGood_ge (hp : 0 < p) {n fuel v0 : ℕ} (hn : 2 * γ < n) (hf : γ < fuel)
    (hv0 : 0 < v0) (hvN : v0 ≤ qCount γ p) {q0 : ℤ} (hq0 : (v0 : ℤ) ≤ q0) :
    ((v0 : ℝ) / qCount γ p) ^ 2 * (7 / 18 - (2 * 2 ^ ρ + 4) / v0) ≤
      prob (pairD (ApproxGCD.dist γ ρ p)) {z | pairGood p (2 ^ ρ) n fuel q0 z} := by
  haveI : Nonempty (Coin γ ρ p) := ⟨(⟨0, by omega⟩, ⟨0, by simp [rCount]⟩)⟩
  have hNγ : qCount γ p ≤ 2 ^ γ := by
    have := Nat.div_le_self (2 ^ γ - 1) p
    have : 1 ≤ 2 ^ γ := Nat.one_le_two_pow
    simp only [qCount]; omega
  rw [pairD_eq]
  exact prob_pairGood_ge_coins hNγ hn hf hv0 hvN hq0

/-- **`q_p(x_0)` is small only if all `τ + 1` quotients are**: probability `(v_0/N)^{τ+1}`. -/
theorem prob_qp_lt_le (τ : ℕ) (h2 : 2 * 2 ^ ρ < p) {v0 : ℕ} (hvN : v0 ≤ qCount γ p) :
    prob (iid (ApproxGCD.dist γ ρ p) (τ + 1)) {xs | qp p (pkOf xs).x0 < v0} ≤
      ((v0 : ℝ) / qCount γ p) ^ (τ + 1) := by
  set N := qCount γ p
  set M := rCount ρ
  rw [prob_iid_dist]
  simp only [Set.mem_setOf_eq]
  have hsub : (univ.filter fun c : Fin (τ + 1) → Coin γ ρ p =>
      qp p (pkOf fun i => xOf γ ρ p (c i)).x0 < v0) ⊆
      univ.filter fun c : Fin (τ + 1) → Coin γ ρ p =>
        ∀ i, c i ∈ univ.filter fun a : Coin γ ρ p => (a.1 : ℕ) < v0 := by
    intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    have e : (pkOf fun i => xOf γ ρ p (c i)).x0 = xOf γ ρ p (c (am γ ρ p c)) := rfl
    rw [e, qp_xOf h2] at hc
    intro i
    have := le_am h2.le c i
    omega
  have hc := card_le_card hsub
  rw [MaxDecomp.card_pi_filter, card_coin_lt hvN] at hc
  rcases Nat.eq_zero_or_pos (N * M) with h0 | hpos
  · rw [h0]; simp; positivity
  · rw [div_le_iff₀ (by positivity)]
    have hNM : (0 : ℝ) < N * M := by exact_mod_cast hpos
    have hN : (0 : ℝ) < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · simp [h] at hpos
      · exact_mod_cast h
    calc (_ : ℝ) ≤ ((v0 * M : ℕ) : ℝ) ^ (τ + 1) := by exact_mod_cast hc
      _ = _ := by
          rw [Nat.cast_mul, mul_pow, div_pow, Nat.cast_mul, mul_pow]; field_simp
          simp only [N, M]; ring

/-- `Pr[keyGood ∧ pk ∈ E] = Pr[keyGood]·Pr_{KeyGen}[E]`. -/
theorem prob_keyGood_inter {τ : ℕ}
    (hk : ∃ xs ∈ {xs | keyGood p xs}, xs ∈ (iid (ApproxGCD.dist γ ρ p) (τ + 1)).support)
    (E : Set (PublicKey τ)) :
    prob (iid (ApproxGCD.dist γ ρ p) (τ + 1)) {xs | keyGood p xs ∧ pkOf xs ∈ E} =
      prob (iid (ApproxGCD.dist γ ρ p) (τ + 1)) {xs | keyGood p xs} *
        prob (keyGenDist γ ρ p hk) E := by
  unfold keyGenDist
  rw [prob_map, prob_filter]
  have hpos : 0 < prob (iid (ApproxGCD.dist γ ρ p) (τ + 1)) {xs | keyGood p xs} := by
    obtain ⟨xs, hxs, hsup⟩ := hk
    unfold prob
    refine ENNReal.toReal_pos ?_ (toOuterMeasure_ne_top _ _)
    rw [Ne, PMF.toOuterMeasure_apply_eq_zero_iff]
    exact Set.not_disjoint_iff.mpr ⟨xs, hsup, hxs⟩
  rw [mul_div_cancel₀ _ hpos.ne']
  rfl

/-- The samples of one run: `K + 1` key attempts, `Kz + 1` pairs, `L` check samples. -/
noncomputable def blkD (D : PMF ℤ) (τ K Kz L : ℕ) :
    PMF ((Fin (K + 1) → Fin (τ + 1) → ℤ) × (Fin (Kz + 1) → ℤ × ℤ) × (Fin L → ℤ)) :=
  (iid (iid D (τ + 1)) (K + 1)).bind fun ks => (iid (pairD D) (Kz + 1)).bind fun zs =>
    (iid D L).map fun ys => (ks, zs, ys)

lemma iid_bind_head {α β : Type*} (P : PMF α) (n : ℕ) (f : α → PMF β) :
    (iid P (n + 1)).bind (fun xs => f (xs 0)) = P.bind f := by
  rw [iid, PMF.bind_bind]
  congr 1; funext x
  rw [PMF.bind_bind]
  simp only [PMF.pure_bind, Fin.cons_zero, PMF.bind_const]

/-- The first key attempt and the first pair of a run are a fresh key sample and a fresh pair. -/
theorem blkD_map_first (D : PMF ℤ) (τ K Kz L : ℕ) :
    (blkD D τ K Kz L).map (fun b => (b.1 0, b.2.1 0)) =
      (iid D (τ + 1)).bind fun k => (pairD D).map fun z => (k, z) := by
  unfold blkD
  simp only [PMF.map_bind, PMF.map_comp]
  have e0 : ∀ (a : Fin (K + 1) → Fin (τ + 1) → ℤ) (a1 : Fin (Kz + 1) → ℤ × ℤ),
      ((fun b : (Fin (K + 1) → Fin (τ + 1) → ℤ) × (Fin (Kz + 1) → ℤ × ℤ) × (Fin L → ℤ) =>
        (b.1 0, b.2.1 0)) ∘ fun ys => (a, a1, ys)) = Function.const _ (a 0, a1 0) :=
    fun _ _ => rfl
  simp only [e0, PMF.map_const]
  have e1 : ∀ ks : Fin (K + 1) → Fin (τ + 1) → ℤ, ((iid (pairD D) (Kz + 1)).bind fun zs =>
      PMF.pure (ks 0, zs 0)) = (pairD D).map fun z => (ks 0, z) :=
    fun ks => (iid_bind_head (pairD D) Kz (fun z => PMF.pure (ks 0, z))).trans
      (PMF.bind_pure_comp _ _)
  simp only [e1]
  exact iid_bind_head (iid D (τ + 1)) K (fun k => (pairD D).map fun z => (k, z))

lemma mem_support_blkD {D : PMF ℤ} {τ K Kz L : ℕ} {b} (hb : b ∈ (blkD D τ K Kz L).support) :
    b.1 0 ∈ (iid D (τ + 1)).support ∧ b.2.2 ∈ (iid D L).support := by
  unfold blkD at hb
  rw [PMF.mem_support_bind_iff] at hb
  obtain ⟨ks, hks, hb⟩ := hb
  rw [PMF.mem_support_bind_iff] at hb
  obtain ⟨zs, -, hb⟩ := hb
  rw [PMF.support_map] at hb
  obtain ⟨ys, hys, rfl⟩ := hb
  exact ⟨mem_support_iid _ (K + 1) hks 0, hys⟩

/-- The good event of one run, read off its first key attempt `k` and first pair `z`. -/
def goodKZ (p ρ ρ' n fuel : ℕ) {τ : ℕ} (A : PublicKey τ → ℤ → PMF (ZMod 2)) (σ δ ηA : ℝ)
    (kz : (Fin (τ + 1) → ℤ) × (ℤ × ℤ)) : Prop :=
  keyGood p kz.1 ∧ pkTV p (pkOf kz.1) ≤ σ ∧
    1 / 2 + ηA + δ ≤ succ (pkOf kz.1) ρ' (A (pkOf kz.1)) ∧
    pairGood p (2 ^ ρ) n fuel (qp p (pkOf kz.1).x0) kz.2

/-- **One run outputs `p` with probability at least `(1 − err)·Pr[good first key and pair]`.** -/
theorem runB_succ_ge {τ γ ρ η ρ' n fuel k K Kz L p : ℕ} (A : PublicKey τ → ℤ → PMF (ZMod 2))
    (hp : Odd p) (hlo : 2 ^ (η - 1) ≤ p) (hhi : p < 2 ^ η) (h4 : 4 * 2 ^ ρ < p)
    {σ δ ηA : ℝ} (hσδ : 2 * σ + (4 * ((6 * τ + 2) * 2 ^ ρ) : ℕ) / (rCount ρ' : ℝ) ≤ δ)
    (hδ0 : 0 ≤ δ) (hηA0 : 0 ≤ ηA) (hηA1 : ηA ≤ 1 / 2)
    (herr : (2 * n + 3 * fuel) * (1 - 2 * ηA ^ 2) ^ k ≤ 1) :
    prob ((iid (ApproxGCD.dist γ ρ p) (τ + 1)).bind fun k =>
        (pairD (ApproxGCD.dist γ ρ p)).map fun z => (k, z))
        {kz | goodKZ p ρ ρ' n fuel A σ δ ηA kz} * (1 - (2 * n + 3 * fuel) * (1 - 2 * ηA ^ 2) ^ k)
      ≤ prob ((blkD (ApproxGCD.dist γ ρ p) τ K Kz L).bind (runB η ρ ρ' n fuel k A))
          {some (p : ℤ)} := by
  rw [← blkD_map_first (ApproxGCD.dist γ ρ p) τ K Kz L, prob_map]
  refine prob_bind_ge_mul _ _ _ _ (by linarith) fun b hb hsup => ?_
  obtain ⟨hks, hys⟩ := mem_support_blkD hsup
  obtain ⟨hkg, hσ, hsucc, m₁, m₂, h₁, h₂, hm₁, hm₂, hcop, hRm, hn, hf⟩ := hb
  have := runB_correct (n := n) (fuel := fuel) (k := k) (ρ' := ρ') A hp hlo hhi h4 b hks hkg hσ hσδ hδ0 hηA0 hηA1 hsucc h₁ h₂ hm₁ hm₂ hcop
    hRm hn hf hys
  have hc : prob (runB η ρ ρ' n fuel k A b) {some (p : ℤ)} =
      1 - prob (runB η ρ ρ' n fuel k A b) {o | o ≠ some (p : ℤ)} := by
    rw [← prob_compl]; congr 1; ext o; simp
  rw [hc]; linarith

/-- The candidate of one run before the check. -/
noncomputable def candB {τ : ℕ} (η ρ ρ' n fuel k : ℕ) (A : PublicKey τ → ℤ → PMF (ZMod 2))
    {K Kz : ℕ} (ks : Fin K → Fin (τ + 1) → ℤ) (zs : Fin Kz → ℤ × ℤ) : PMF (Option ℤ) :=
  match pickKey K ks with
  | none => PMF.pure none
  | some pk => runR (learnLSB pk ρ' (A pk) k) (retryC η (2 ^ ρ) n fuel pk.x0 Kz zs)

/-- The check of a candidate. -/
noncomputable def checkB (η ρ : ℕ) {L : ℕ} (ys : Fin L → ℤ) (o : Option ℤ) : Option ℤ :=
  o.bind fun c => if verifyOK η ρ c ys then some c else none

lemma runB_eq {τ : ℕ} (η ρ ρ' n fuel k : ℕ) (A : PublicKey τ → ℤ → PMF (ZMod 2)) {K Kz L : ℕ}
    (blk : (Fin K → Fin (τ + 1) → ℤ) × (Fin Kz → ℤ × ℤ) × (Fin L → ℤ)) :
    runB η ρ ρ' n fuel k A blk = (candB η ρ ρ' n fuel k A blk.1 blk.2.1).map (checkB η ρ blk.2.2) := by
  unfold runB candB checkB
  cases pickKey K blk.1 with
  | none => simp [PMF.pure_map]
  | some pk => rfl

/-- **One run outputs a wrong accepted candidate with probability at most `β^L`.** -/
theorem runB_wrong_le {τ γ ρ η ρ' n fuel k K Kz L p : ℕ} (A : PublicKey τ → ℤ → PMF (ZMod 2))
    (hp : Odd p) (hhi : p < 2 ^ η) (hN : 0 < qCount γ p) :
    prob ((blkD (ApproxGCD.dist γ ρ p) τ K Kz L).bind (runB η ρ ρ' n fuel k A))
        {o | o ≠ some (p : ℤ) ∧ o ≠ none} ≤
      (1 / 3 + 2 ^ (ρ + 2) / 2 ^ (η - 1) + (2 ^ (ρ + 2) + 1) / (qCount γ p : ℝ)) ^ L := by
  set β : ℝ := 1 / 3 + 2 ^ (ρ + 2) / 2 ^ (η - 1) + (2 ^ (ρ + 2) + 1) / (qCount γ p : ℝ)
  have hβ : 0 ≤ β ^ L := by positivity
  unfold blkD
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, runB_eq]
  refine prob_bind_le _ _ _ hβ fun ks => prob_bind_le _ _ _ hβ fun zs => ?_
  have e : ((iid (ApproxGCD.dist γ ρ p) L).bind fun ys =>
      (candB η ρ ρ' n fuel k A ks zs).map (checkB η ρ ys)) =
      (candB η ρ ρ' n fuel k A ks zs).bind fun o =>
        (iid (ApproxGCD.dist γ ρ p) L).map fun ys => checkB η ρ ys o := by
    simp only [← PMF.bind_pure_comp]
    exact PMF.bind_comm _ _ _
  rw [e]
  have hempty : ∀ S : Set (Fin L → ℤ), S ⊆ ∅ → prob (iid (ApproxGCD.dist γ ρ p) L) S ≤ β ^ L :=
    fun S hS => by rw [Set.subset_empty_iff.mp hS]; simpa [prob] using hβ
  refine prob_bind_le _ _ _ hβ fun o => ?_
  rw [prob_map]
  cases o with
  | none =>
    refine hempty _ fun ys hys => ?_
    simp [checkB] at hys
  | some c =>
    by_cases hc : c = p
    · subst hc
      refine hempty _ fun ys hys => ?_
      simp only [Set.mem_preimage, Set.mem_setOf_eq, checkB, Option.bind_some] at hys
      split_ifs at hys <;> simp at hys
    · refine (prob_mono _ fun ys hys => ?_).trans (prob_verify_wrong_le L hp hhi hN hc)
      simp only [Set.mem_preimage, Set.mem_setOf_eq, checkB, Option.bind_some] at hys ⊢
      split_ifs at hys with hv
      · exact hv
      · simp at hys

/-- `Pr[A \ B] ≥ Pr[A] − Pr[B]`. -/
lemma prob_diff_ge {α : Type*} (P : PMF α) (A B : Set α) : prob P A - prob P B ≤ prob P (A \ B) := by
  have := (prob_mono P (show A ⊆ (A \ B) ∪ B by intro x hx; by_cases h : x ∈ B <;> simp [hx, h])).trans
    (prob_union_le P (A \ B) B)
  linarith

/-- **One run succeeds with probability**
`≥ (1 − err)·p_z·(Pr[G]·Pr_{KeyGen}[A guesses well] − Markov − (v_0/N)^{τ+1})`. -/
theorem prob_run_succ_ge {τ γ ρ η ρ' n fuel k K Kz L p v0 : ℕ}
    (A : PublicKey τ → ℤ → PMF (ZMod 2))
    (hp : Odd p) (hlo : 2 ^ (η - 1) ≤ p) (hhi : p < 2 ^ η) (h4 : 4 * 2 ^ ρ < p)
    (hn2 : 2 * γ < n) (hf2 : γ < fuel) (hv0 : 0 < v0) (hvN : v0 ≤ qCount γ p)
    (hk : ∃ xs ∈ {xs | keyGood p xs}, xs ∈ (iid (ApproxGCD.dist γ ρ p) (τ + 1)).support)
    {σ δ ηA : ℝ} (hσ0 : 0 < σ)
    (hσδ : 2 * σ + (4 * ((6 * τ + 2) * 2 ^ ρ) : ℕ) / (rCount ρ' : ℝ) ≤ δ)
    (hδ0 : 0 ≤ δ) (hηA0 : 0 ≤ ηA) (hηA1 : ηA ≤ 1 / 2)
    (herr : (2 * n + 3 * fuel) * (1 - 2 * ηA ^ 2) ^ k ≤ 1)
    (hpz : 0 ≤ ((v0 : ℝ) / qCount γ p) ^ 2 * (7 / 18 - (2 * 2 ^ ρ + 4) / v0)) :
    (1 - (2 * n + 3 * fuel) * (1 - 2 * ηA ^ 2) ^ k) *
      (((v0 : ℝ) / qCount γ p) ^ 2 * (7 / 18 - (2 * 2 ^ ρ + 4) / v0)) *
      (prob (iid (ApproxGCD.dist γ ρ p) (τ + 1)) {xs | keyGood p xs} *
          prob (keyGenDist γ ρ p hk) {pk | 1 / 2 + ηA + δ ≤ succ pk ρ' (A pk)} -
        (τ + 1) * ((1 / 2) * √(qCount γ p / 2 ^ τ) + τ / qCount γ p) / σ -
        ((v0 : ℝ) / qCount γ p) ^ (τ + 1)) ≤
      prob ((blkD (ApproxGCD.dist γ ρ p) τ K Kz L).bind (runB η ρ ρ' n fuel k A))
        {some (p : ℤ)} := by
  set KD := iid (ApproxGCD.dist γ ρ p) (τ + 1)
  set pz := ((v0 : ℝ) / qCount γ p) ^ 2 * (7 / 18 - (2 * 2 ^ ρ + 4) / v0)
  set er := (2 * n + 3 * fuel) * (1 - 2 * ηA ^ 2) ^ k
  have hp0 : 0 < p := hp.pos
  have h2 : 2 * 2 ^ ρ < p := by omega
  have hrun := runB_succ_ge (K := K) (Kz := Kz) (L := L) (γ := γ) A hp hlo hhi h4 hσδ hδ0 hηA0
    hηA1 herr (n := n) (fuel := fuel) (k := k)
  refine le_trans ?_ hrun
  -- the pair given a good key
  set Gk : Set (Fin (τ + 1) → ℤ) := {xs | keyGood p xs ∧ pkTV p (pkOf xs) ≤ σ ∧
    1 / 2 + ηA + δ ≤ succ (pkOf xs) ρ' (A (pkOf xs)) ∧ (v0 : ℤ) ≤ qp p (pkOf xs).x0}
  have hkz : prob KD Gk * pz ≤ prob (KD.bind fun k => (pairD (ApproxGCD.dist γ ρ p)).map
      fun z => (k, z)) {kz | goodKZ p ρ ρ' n fuel A σ δ ηA kz} := by
    refine prob_bind_ge_mul _ _ _ _ hpz fun xs hxs _ => ?_
    rw [prob_map]
    obtain ⟨hg, hs, hsu, hv⟩ := hxs
    refine (prob_pairGood_ge hp0 hn2 hf2 hv0 hvN hv).trans (prob_mono _ ?_)
    intro z hz
    exact ⟨hg, hs, hsu, hz⟩
  -- the key part
  have hG : prob KD {xs | keyGood p xs} *
      prob (keyGenDist γ ρ p hk) {pk | 1 / 2 + ηA + δ ≤ succ pk ρ' (A pk)} -
      (τ + 1) * ((1 / 2) * √(qCount γ p / 2 ^ τ) + τ / qCount γ p) / σ -
      ((v0 : ℝ) / qCount γ p) ^ (τ + 1) ≤ prob KD Gk := by
    have e1 := prob_keyGood_inter hk {pk | 1 / 2 + ηA + δ ≤ succ pk ρ' (A pk)}
    have hM := prob_pkTV_gt_le (γ := γ) (ρ := ρ) (p := p) τ h2 hσ0
    have hq := prob_qp_lt_le (γ := γ) τ h2 hvN
    have hsub : ({xs | keyGood p xs ∧ pkOf xs ∈ {pk | 1 / 2 + ηA + δ ≤ succ pk ρ' (A pk)}} \
        {xs | σ < pkTV p (pkOf xs)}) \ {xs | qp p (pkOf xs).x0 < v0} ⊆ Gk := by
      intro xs hxs
      simp only [Set.mem_diff, Set.mem_setOf_eq, not_lt] at hxs
      exact ⟨hxs.1.1.1, hxs.1.2, hxs.1.1.2, hxs.2⟩
    have := (prob_diff_ge KD _ _).trans (prob_mono KD hsub)
    have := prob_diff_ge KD {xs | keyGood p xs ∧ pkOf xs ∈ {pk | 1 / 2 + ηA + δ ≤ succ pk ρ' (A pk)}}
      {xs | σ < pkTV p (pkOf xs)}
    linarith
  have her : 0 ≤ 1 - er := by linarith
  calc (1 - er) * pz * (prob KD {xs | keyGood p xs} *
          prob (keyGenDist γ ρ p hk) {pk | 1 / 2 + ηA + δ ≤ succ pk ρ' (A pk)} -
        (τ + 1) * ((1 / 2) * √(qCount γ p / 2 ^ τ) + τ / qCount γ p) / σ -
        ((v0 : ℝ) / qCount γ p) ^ (τ + 1))
      ≤ (1 - er) * pz * prob KD Gk := mul_le_mul_of_nonneg_left hG (mul_nonneg her hpz)
    _ = prob KD Gk * pz * (1 - er) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hkz her

end FheSchemes.DGHV
