/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.KernelCard
import FheSchemes.Common.LatticeQuotient
import FheSchemes.Common.Probability.PairwiseHash

/-!
# Pairwise independence of `h_G(b) = G·b` over a finite abelian group ([CLT13, App. B.6])

For a finite abelian group `Y`, keys `g ∈ Y^τ` and inputs `b ∈ [−A, A]^τ`, let
`h_g(b) = Σ_i b_i·g_i`. [CLT13, App. B.6] shows (for `Y = ℤ^{ℓ+1}/(Π')`) that this family is
`ε`-pairwise independent (Definition 6 = [CMNT11, Def. 4.1]). We prove it for any `Y` with a
subgroup `K` (the paper's `ℤ_{q_0}` component) such that every nonzero difference `a = b − b'`
has `gcd(a_1, …, a_τ)` coprime to the exponent of `K`:

* `exponent_dvd_mul_card_quotient`: `exp(Y) ∣ exp(K)·|Y/K|`;
* `card_ker_le`: `|ker φ_a| ⩽ |ker φ_a|_{K^τ}|·|Y/K|^τ` — the paper's split of `h(a) = 0` into a
  condition modulo `q_0` and a condition modulo `Π''`, made rigorous for a non-split `Y`;
* `card_filter_dvd_sub_le`: at most `A + 1` integers of `[−A, A]` lie in a residue class modulo a
  prime `β ⩾ 2` (the paper writes `2^{α+1}/β`, which fails e.g. for `A = 3`, `β = 3`);
* `linHash_pairwiseIndep`: `ε = |Y|·m·(A+1)^τ/(|K|·(2A+1)^τ)` where `m` is the number of prime
  factors of `|Y/K|` (the paper's `ℓ(ρ' + 1)·2^{ατ}·|det Π''|/|X|`, with `|X| = (2A+1)^τ`).
-/

namespace FheSchemes

open Finset

variable {Y : Type*} [AddCommGroup Y]

/-- `exp(Y) ∣ exp(K)·|Y/K|`. -/
theorem exponent_dvd_mul_card_quotient [Finite Y] (K : AddSubgroup Y) :
    AddMonoid.exponent Y ∣ AddMonoid.exponent K * Nat.card (Y ⧸ K) := by
  refine AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun y => ?_
  have hmem : Nat.card (Y ⧸ K) • y ∈ K := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
    exact card_nsmul_eq_zero'
  have := AddMonoid.exponent_nsmul_eq_zero (⟨_, hmem⟩ : K)
  rw [mul_comm, mul_nsmul]
  exact congrArg Subtype.val this

variable {t : ℕ}

/-- `|ker φ_a| ⩽ |ker φ_a|_{K^t}|·|Y/K|^t`. -/
theorem card_ker_le [Finite Y] (K : AddSubgroup Y) (a : Fin t → ℤ) :
    Nat.card (linMap Y a).ker ≤ Nat.card (linMap K a).ker * Nat.card (Y ⧸ K) ^ t := by
  -- project the kernel to `(Y/K)^t`
  let π : (linMap Y a).ker →+ (Fin t → Y ⧸ K) :=
    (AddMonoidHom.pi fun i => (QuotientAddGroup.mk' K).comp (Pi.evalAddMonoidHom _ i)).comp
      (linMap Y a).ker.subtype
  -- its kernel embeds into `ker φ_a|_{K^t}`
  have hinj : Nat.card π.ker ≤ Nat.card (linMap K a).ker := by
    refine Nat.card_le_card_of_injective
      (fun g => ⟨fun i => ⟨g.1.1 i, ?_⟩, ?_⟩) fun g g' h => ?_
    · have h0 : (QuotientAddGroup.mk (g.1.1 i) : Y ⧸ K) = 0 :=
        congrFun ((AddMonoidHom.mem_ker).1 g.2) i
      exact (QuotientAddGroup.eq_zero_iff _).1 h0
    · rw [AddMonoidHom.mem_ker, linMap_apply]
      apply Subtype.ext
      have := (AddMonoidHom.mem_ker).1 g.1.2
      simpa [linMap_apply] using this
    · apply Subtype.ext; apply Subtype.ext; funext i
      have := congrArg (fun x : (linMap K a).ker => (x.1 i : Y)) h
      simpa using this
  have hrange : Nat.card π.range ≤ Nat.card (Y ⧸ K) ^ t := by
    calc Nat.card π.range ≤ Nat.card (Fin t → Y ⧸ K) := Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = _ := by rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin t), Fintype.card_fin]
  have h := AddSubgroup.card_mul_index π.ker
  rw [AddSubgroup.index_ker] at h
  calc Nat.card (linMap Y a).ker = Nat.card π.ker * Nat.card π.range := h.symm
    _ ≤ _ := Nat.mul_le_mul hinj hrange

/-- At most `A + 1` elements of `[0, 2A]` lie in one residue class modulo `β ⩾ 2`. -/
theorem card_filter_dvd_sub_le (A : ℕ) {β : ℕ} (hβ : 2 ≤ β) (j₀ : ℤ) :
    #{j : Fin (2 * A + 1) | (β : ℤ) ∣ (j : ℤ) - j₀} ≤ A + 1 := by
  set S := ({j : Fin (2 * A + 1) | (β : ℤ) ∣ (j : ℤ) - j₀} : Finset _)
  have hmaps : ∀ j ∈ S, (j : ℕ) / β ∈ range (2 * A / β + 1) := fun j _ => by
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (by omega)
  have hinj : Set.InjOn (fun j : Fin (2 * A + 1) => (j : ℕ) / β) S := by
    intro j hj j' hj' h
    simp only [S, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hj hj'
    have hd : (β : ℤ) ∣ (j : ℤ) - j' := by
      have := dvd_sub hj hj'; simpa using this
    have h1 := Nat.div_add_mod (j : ℕ) β
    have h2 := Nat.div_add_mod (j' : ℕ) β
    have hm : (j : ℕ) % β = (j' : ℕ) % β := by
      have h3 : ((j : ℕ) : ℤ) % β = ((j' : ℕ) : ℤ) % β :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd hd)
      exact Int.ofNat_inj.1 (by push_cast; exact h3)
    apply Fin.ext
    simp only at h
    rw [← h1, ← h2, h, hm]
  calc #S ≤ #(range (2 * A / β + 1)) := card_le_card_of_injOn _ hmaps hinj
    _ = 2 * A / β + 1 := card_range _
    _ ≤ A + 1 := by
        have : 2 * A / β ≤ 2 * A / 2 := Nat.div_le_div_left hβ (by norm_num)
        omega

section Hash
variable [Fintype Y] [DecidableEq Y]

/-- **Definition** (`h_G(b) = G·b`, [CLT13, App. B.4]): keys `g ∈ Y^t`, inputs `b ∈ [−A, A]^t`. -/
def linHash (A : ℕ) (g : Fin t → Y) (b : Fin t → Fin (2 * A + 1)) : Y := ∑ i, cen A (b i) • g i

lemma card_filter_linMap (a : Fin t → ℤ) :
    #{g : Fin t → Y | linMap Y a g = 0} = Nat.card (linMap Y a).ker := by
  have : Nat.card (linMap Y a).ker = Nat.card {g // linMap Y a g = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun g => AddMonoidHom.mem_ker)
  rw [this, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma collProb_linHash (A : ℕ) (b b' : Fin t → Fin (2 * A + 1)) :
    collProb (linHash (Y := Y) A) b b' =
      (Nat.card (linMap Y fun i => cen A (b i) - cen A (b' i)).ker : ℝ) / Fintype.card Y ^ t := by
  have hf : (univ.filter fun g : Fin t → Y => linHash A g b = linHash A g b') =
      univ.filter fun g => linMap Y (fun i => cen A (b i) - cen A (b' i)) g = 0 :=
    Finset.filter_congr fun g _ => by
      simp only [linHash, linMap_apply, sub_smul, sum_sub_distrib, sub_eq_zero]
  rw [collProb, hf, card_filter_linMap, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- A nonzero `a` with `gcd(a)` coprime to `exp(K)` but not to `exp(Y)` has all coordinates
divisible by a prime factor of `|Y/K|`. -/
theorem exists_prime_dvd_of_not_coprime [Finite Y] (K : AddSubgroup Y) (a : Fin t → ℤ)
    (hK : IsCoprime (gcdFam a) (AddMonoid.exponent K : ℤ))
    (hY : ¬ IsCoprime (gcdFam a) (AddMonoid.exponent Y : ℤ)) :
    ∃ β ∈ (Nat.card (Y ⧸ K)).primeFactors, ∀ i, (β : ℤ) ∣ a i := by
  rw [Int.isCoprime_iff_gcd_eq_one] at hK hY
  set p := (Int.gcd (gcdFam a) (AddMonoid.exponent Y)).minFac
  have hp : p.Prime := Nat.minFac_prime hY
  have hpg : p ∣ Int.gcd (gcdFam a) (AddMonoid.exponent Y) := Nat.minFac_dvd _
  have hpa : (p : ℤ) ∣ gcdFam a := (Int.natCast_dvd_natCast.2 hpg).trans (Int.gcd_dvd_left _ _)
  have hpY : p ∣ AddMonoid.exponent Y :=
    Int.natCast_dvd_natCast.1 ((Int.natCast_dvd_natCast.2 hpg).trans (Int.gcd_dvd_right _ _))
  have hpm := hpY.trans (exponent_dvd_mul_card_quotient K)
  rcases (Nat.Prime.dvd_mul hp).1 hpm with h | h
  · exfalso
    have : p ∣ Int.gcd (gcdFam a) (AddMonoid.exponent K) :=
      Int.dvd_gcd hpa (Int.natCast_dvd_natCast.2 h)
    rw [hK] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  · refine ⟨p, Nat.mem_primeFactors.2 ⟨hp, h, Nat.card_pos.ne'⟩, fun i => hpa.trans ?_⟩
    exact gcdFam_dvd a i

/-- The inputs congruent to `x` modulo `β` in every coordinate. -/
def dvdSet (A β : ℕ) (x : Fin t → Fin (2 * A + 1)) : Finset (Fin t → Fin (2 * A + 1)) :=
  {x' | ∀ i, (β : ℤ) ∣ (x' i : ℤ) - (x i : ℤ)}

lemma card_filter_pi_dvd_le (A : ℕ) {β : ℕ} (hβ : 2 ≤ β) (x : Fin t → Fin (2 * A + 1)) :
    #(dvdSet A β x) ≤ (A + 1) ^ t := by
  have : dvdSet A β x =
      Fintype.piFinset fun i => ({j : Fin (2 * A + 1) | (β : ℤ) ∣ (j : ℤ) - (x i : ℤ)} : Finset _) := by
    ext x'; simp [dvdSet, Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset]
  calc ∏ i, #({j : Fin (2 * A + 1) | (β : ℤ) ∣ (j : ℤ) - (x i : ℤ)} : Finset _)
      ≤ ∏ _i : Fin t, (A + 1) := prod_le_prod fun i _ => card_filter_dvd_sub_le A hβ _
    _ = (A + 1) ^ t := by simp

/-- **Pairwise independence of `h_G`** ([CLT13, App. B.6]). -/
theorem linHash_pairwiseIndep (K : AddSubgroup Y) (A : ℕ) (ht : 1 ≤ t)
    (hK : ∀ a : Fin t → ℤ, a ≠ 0 → (∀ i, |a i| ≤ 2 * A) →
      IsCoprime (gcdFam a) (AddMonoid.exponent K : ℤ)) :
    PairwiseIndep (linHash (Y := Y) (t := t) A)
      (Fintype.card Y * (Nat.card (Y ⧸ K)).primeFactors.card * (A + 1) ^ t /
        (Nat.card K * (2 * A + 1) ^ t)) := by
  set m := (Nat.card (Y ⧸ K)).primeFactors.card
  have hYpos : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hKpos : (0 : ℝ) < Nat.card K := by exact_mod_cast Nat.card_pos
  have hcardY : (Fintype.card Y : ℝ) = Nat.card K * Nat.card (Y ⧸ K) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K).trans (mul_comm _ _)
  -- the difference vector
  set a : (Fin t → Fin (2 * A + 1)) → (Fin t → Fin (2 * A + 1)) → Fin t → ℤ :=
    fun x x' i => cen A (x i) - cen A (x' i)
  have ha0 : ∀ x x', x' ≠ x → a x x' ≠ 0 := fun x x' hne h0 => hne (funext fun i => by
    have := congrFun h0 i
    simp only [a, cen, Pi.zero_apply] at this
    exact Fin.ext (by omega))
  have haA : ∀ x x' i, |a x x' i| ≤ 2 * A := fun x x' i => by
    have h1 := (x i).isLt; have h2 := (x' i).isLt
    simp only [a, cen]; rw [abs_le]; constructor <;> omega
  -- per-pair excess
  let bad : (Fin t → Fin (2 * A + 1)) → (Fin t → Fin (2 * A + 1)) → Prop :=
    fun x x' => ∃ β ∈ (Nat.card (Y ⧸ K)).primeFactors, x' ∈ dvdSet A β x
  have hterm : ∀ x, ∀ x' ∈ univ.erase x, collProb (linHash (Y := Y) A) x x' - 1 / Fintype.card Y ≤
      if bad x x' then 1 / (Nat.card K : ℝ) else 0 := by
    intro x x' hx'
    have hne := ne_of_mem_erase hx'
    have hcK := hK _ (ha0 x x' hne) (haA x x')
    rw [collProb_linHash]
    by_cases hc : IsCoprime (gcdFam (a x x')) (AddMonoid.exponent Y : ℤ)
    · have := card_ker_of_coprime_exponent (G := Y) ht (a x x') hc
      rw [this]
      have : ((Nat.card Y ^ (t - 1) : ℕ) : ℝ) / Fintype.card Y ^ t = 1 / Fintype.card Y := by
        rw [Nat.card_eq_fintype_card, Nat.cast_pow,
          show t = (t - 1) + 1 by omega, pow_succ, Nat.add_sub_cancel]
        field_simp
      rw [this, sub_self]; split_ifs <;> positivity
    · have hb : bad x x' := by
        obtain ⟨β, hβ, hd⟩ := exists_prime_dvd_of_not_coprime K _ hcK hc
        refine ⟨β, hβ, ?_⟩
        simp only [dvdSet, mem_filter, mem_univ, true_and]
        intro i
        have := hd i
        simp only [a, cen] at this
        have : (β : ℤ) ∣ -((x i : ℤ) - (x' i : ℤ)) := (dvd_neg).2 (by simpa using this)
        simpa using this
      rw [if_pos hb]
      have hk := card_ker_le K (a x x')
      rw [card_ker_of_coprime_exponent (G := K) ht _ hcK] at hk
      have hk' : (Nat.card (linMap Y (a x x')).ker : ℝ) ≤
          (Nat.card K : ℝ) ^ (t - 1) * (Nat.card (Y ⧸ K) : ℝ) ^ t := by exact_mod_cast hk
      have hQpos : (0 : ℝ) < Nat.card (Y ⧸ K) := by exact_mod_cast Nat.card_pos
      have : (Nat.card (linMap Y (a x x')).ker : ℝ) / Fintype.card Y ^ t ≤ 1 / Nat.card K := by
        rw [div_le_div_iff₀ (by positivity) hKpos, hcardY, mul_pow, one_mul]
        calc (Nat.card (linMap Y (a x x')).ker : ℝ) * Nat.card K
            ≤ (Nat.card K : ℝ) ^ (t - 1) * (Nat.card (Y ⧸ K) : ℝ) ^ t * Nat.card K := by gcongr
          _ = (Nat.card K : ℝ) ^ t * (Nat.card (Y ⧸ K) : ℝ) ^ t := by
              rw [mul_comm _ (Nat.card K : ℝ), ← mul_assoc, ← pow_succ',
                show t - 1 + 1 = t by omega]
      have : (0 : ℝ) ≤ 1 / Fintype.card Y := by positivity
      simp only [a] at *
      linarith
  -- count the bad `x'`
  have hcount : ∀ x, ((univ.erase x).filter (bad x)).card ≤ m * (A + 1) ^ t := by
    intro x
    calc ((univ.erase x).filter (bad x)).card
        ≤ ((Nat.card (Y ⧸ K)).primeFactors.biUnion fun β => dvdSet A β x).card := by
          refine card_le_card fun x' hx' => ?_
          obtain ⟨β, hβ, hd⟩ := (mem_filter.1 hx').2
          exact mem_biUnion.2 ⟨β, hβ, hd⟩
      _ ≤ ∑ β ∈ (Nat.card (Y ⧸ K)).primeFactors, (dvdSet A β x).card := card_biUnion_le
      _ ≤ ∑ _β ∈ (Nat.card (Y ⧸ K)).primeFactors, (A + 1) ^ t := sum_le_sum fun β hβ =>
            card_filter_pi_dvd_le A (Nat.prime_of_mem_primeFactors hβ).two_le x
      _ = m * (A + 1) ^ t := by rw [sum_const, smul_eq_mul]
  unfold PairwiseIndep
  have hX : (Fintype.card (Fin t → Fin (2 * A + 1)) : ℝ) = (2 * A + 1) ^ t := by
    simp [Fintype.card_fun]
  calc ∑ x, ∑ x' ∈ univ.erase x, (collProb (linHash (Y := Y) A) x x' - 1 / Fintype.card Y)
      ≤ ∑ x : Fin t → Fin (2 * A + 1), ∑ x' ∈ univ.erase x,
          (if bad x x' then 1 / (Nat.card K : ℝ) else 0) :=
        sum_le_sum fun x _ => sum_le_sum fun x' hx' => hterm x x' hx'
    _ = ∑ x : Fin t → Fin (2 * A + 1), ((univ.erase x).filter (bad x)).card / (Nat.card K : ℝ) := by
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ ∑ _x : Fin t → Fin (2 * A + 1), (m * (A + 1) ^ t : ℕ) / (Nat.card K : ℝ) :=
        sum_le_sum fun x _ => by gcongr; exact_mod_cast hcount x
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, hX]
        have : (0 : ℝ) < 2 * A + 1 := by positivity
        field_simp
        push_cast; ring

end Hash

end FheSchemes
