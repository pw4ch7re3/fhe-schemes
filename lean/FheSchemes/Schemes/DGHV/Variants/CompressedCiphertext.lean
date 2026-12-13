/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.DGHV.Algorithms
import FheSchemes.Common.DiscreteLogBSGS
import FheSchemes.Common.Crypto.PKE
import FheSchemes.Common.Probability.Trials

/-!
# Compressed ciphertexts `c* = g^c` ([DGHV10, App. D])

[DGHV10, App. D]: "We supplement the public key with the description of a cyclic group
`G = ⟨g⟩` whose order is a multiple of `p`. The compressed ciphertext is simply `c* ← g^c`.
[…] `DecryptComp_{E*}(sk*, c*)`: For each prime divisor `p_i` of `p`, set
`x_i ← DL_{g^{n_g/p_i}}(c*^{n_g/p_i}) mod p_i`. Use CRT to compute `x = DL_g(c*) mod p` from the
`x_i`'s. Output `x mod 2`."

**Correctness** (`decComp_correct`): for `p = ∏ q_i` (pairwise coprime) dividing `n_g =
orderOf g`, `DecryptComp(g^c) = Decrypt(p, c)`. The final step must reduce `x` *centered*
mod `p` (as `Decrypt` does): the paper's "`x mod 2`" for `x ∈ [0, p)` is wrong whenever
`r_p(c) < 0` (`paper_decComp_wrong`: `p = 3`, `c = −1`).

**Security** (Theorem D.5): "Suppose that there is an algorithm `A` that breaks the semantic
security `E*` with advantage `ε`. […] there are algorithms `B_0` and `B_1`, each running in about
the same time as `A`, such that either `B_0` has advantage `ε/3` in solving the decision subgroup
problem or `B_1` has advantage `ε/3` against the semantic security of `E`."

We follow the paper's proof over an abstract PKE `E` whose secret key determines `p`
(`pOf`), an abstract `GroupGen : ℕ → PMF (Gd × ℕ)` (group description and order) and
`compress : Gd → C → Cs`; `P1` is the distribution of the random `η`-bit odd `p^{(1)}`.
Advantages are in the paper's form `|Pr[guess = b] − 1/2|`, i.e. `cpaAdv/2`.

* `dsGame b`: `B_0` against the decision subgroup instance for `π_b` (`π_0 = p`, `π_1 = p^{(1)}`,
  both sampled by `B_0` as in the proof); `dsAdv` its advantage (Def. D.3).
* `dsAdv_le_of_hard`: if every distinguisher has advantage `≤ δ` against every fixed pair
  `(π_0, π_1)` (Def. D.4), then `dsAdv ≤ δ`.
* `theorem_D_5`: `ε/3 ≤ dsAdv ∨ ε/3 ≤ ε'` with `ε' = cpaAdv E B₁ / 2`; the proof gives
  `dsAdv ≥ (ε − ε')/2` (`dsAdv_ge`) and `B₁`'s advantage is exactly Game 1's (`cpaExp_B1`).

The challenge is produced by `Encrypt`; the paper uses circuit privacy to cover `Evaluate`
outputs, which is not modelled here.
-/

namespace FheSchemes.DGHV.CompressedCt

open PMF

/-! ### Correctness -/

section Correctness

variable {G : Type*} [CommGroup G] [DecidableEq G] {ι : Type*}

/-- **Algorithm** (`Compress_{E*}`): `c* ← g^c`. -/
def compress (g : G) (c : ℤ) : G := g ^ c

/-- **Algorithm** (`DecryptComp_{E*}`, corrected): BSGS per prime factor, CRT, then the
centered reduction mod `p` and parity (`dec`). -/
def decComp (g cs : G) (n : ℕ) (t : Finset ι) (q : ι → ℕ) (hq : ∀ i ∈ t, q i ≠ 0)
    (pp : Set.Pairwise t (Function.onFun Nat.Coprime q)) : ZMod 2 :=
  dec (∏ i ∈ t, q i) (DLog.dlogCRT g cs n t q hq pp)

/-- `DecryptComp(Compress(c)) = Decrypt(p, c)` for `p = ∏ q_i ∣ orderOf g`. -/
theorem decComp_correct {g : G} {n : ℕ} (hn : orderOf g = n) (hn0 : 0 < n) (t : Finset ι)
    (q : ι → ℕ) (hq : ∀ i ∈ t, q i ≠ 0) (pp : Set.Pairwise t (Function.onFun Nat.Coprime q))
    (hdvd : ∀ i ∈ t, q i ∣ n) (c : ℤ) :
    decComp g (compress g c) n t q hq pp = dec (∏ i ∈ t, q i) c := by
  have h := DLog.dlogCRT_modEq hn hn0 t q hq pp hdvd c
  rw [decComp, compress, dec, dec, rp, rp]
  congr 2
  exact (ZMod.intCast_eq_intCast_iff _ _ _).2 h

/-- The paper's last step "`x mod 2`" with `x ∈ [0, p)` is not `Decrypt`: for `p = 3`,
`c = −1` (so `x = 2`), `Decrypt(3, −1) = 1` but `2 mod 2 = 0`. -/
theorem paper_decComp_wrong : dec 3 (-1) ≠ (((-1 : ℤ) % 3 : ℤ) : ZMod 2) := by
  decide

end Correctness

/-! ### Theorem D.5 -/

section Security

variable {PK SK M C Gd Cs σ : Type*}

/-- **Definition** (`E*`, [DGHV10, App. D]): `KeyGen` runs `GroupGen(p, ℓ)` on the secret `p`;
`pk* = (pk, G)`, `sk* = (sk, n_g)`; `Encrypt*` compresses. -/
noncomputable def Estar (E : PKE PK SK M C) (pOf : SK → ℕ) (GG : ℕ → PMF (Gd × ℕ))
    (comp : Gd → C → Cs) : PKE (PK × Gd) (SK × ℕ) M Cs where
  keyGen := E.keyGen.bind fun k => (GG (pOf k.2)).map fun gn => ((k.1, gn.1), (k.2, gn.2))
  enc pk m := (E.enc pk.1 m).map (comp pk.2)

/-- **Definition** (`B_1`, proof of Theorem D.5): generates `p^{(1)}`, `(G, g, n_g) ←
GroupGen(p^{(1)})`, gives `(pk, G)` to `A` and compresses the challenge. -/
noncomputable def B1 (A : CPAAdversary (PK × Gd) M Cs σ) (P1 : PMF ℕ) (GG : ℕ → PMF (Gd × ℕ))
    (comp : Gd → C → Cs) : CPAAdversary PK M C (σ × Gd) where
  choose pk := P1.bind fun p1 => (GG p1).bind fun gn =>
    (A.choose (pk, gn.1)).map fun ch => (ch.1, ch.2.1, (ch.2.2, gn.1))
  guess st c := A.guess st.1 (comp st.2 c)

variable (E : PKE PK SK M C) (pOf : SK → ℕ) (GG : ℕ → PMF (Gd × ℕ)) (comp : Gd → C → Cs)
  (P1 : PMF ℕ) (A : CPAAdversary (PK × Gd) M Cs σ)

/-- `GroupGen†`: `GroupGen` without the order. -/
noncomputable def GGdag (π : ℕ) : PMF Gd := (GG π).map Prod.fst

/-- The decision subgroup instance seen by `B_0` with challenge bit `b`, together with
`B_0`'s own key pair: `π_0 = p`, `π_1 = p^{(1)}`. -/
noncomputable def inst (b : Bool) : PMF ((PK × SK) × Gd) :=
  E.keyGen.bind fun k => P1.bind fun p1 =>
    (GGdag GG (if b then p1 else pOf k.2)).map fun G => (k, G)

/-- `A`'s run on `(pk, G)` with challenge bit `β` (compressed `Encrypt(pk, m_β)`). -/
noncomputable def runA (a : (PK × SK) × Gd) (β : Bool) : PMF Bool :=
  (A.choose (a.1.1, a.2)).bind fun ch =>
    (E.enc a.1.1 (if β then ch.2.1 else ch.1)).bind fun c => A.guess ch.2.2 (comp a.2 c)

/-- **Definition** (`B_0`, proof of Theorem D.5): on the instance `G`, pick `β`, run `A`, output
`β ⊕ β'`. -/
noncomputable def dsGame (b : Bool) : PMF Bool :=
  (inst E pOf GG P1 b).bind fun a =>
    (uniform Bool).bind fun β => (runA E comp A a β).map (xor β)

/-- **Definition** (Def. D.3): `|Pr[b' = b] − 1/2|` for a uniform challenge bit `b`. -/
noncomputable def dsAdv : ℝ :=
  |(probTrue (dsGame E pOf GG comp P1 A true) + (1 - probTrue (dsGame E pOf GG comp P1 A false))) / 2
    - 1 / 2|

/-- Game `b` with challenge bit `β`. -/
noncomputable def game (b β : Bool) : PMF Bool :=
  (inst E pOf GG P1 b).bind fun a => runA E comp A a β

lemma probTrue_map_not (p : PMF Bool) : probTrue (p.map not) = 1 - probTrue p := by
  have h : p true + p false = 1 := by
    rw [add_comm, ← tsum_bool, PMF.tsum_coe]
  have h' : (p.map not) true = p false := by
    rw [PMF.map_apply, tsum_bool]; simp
  unfold probTrue
  rw [h', ← ENNReal.toReal_one, ← h, ENNReal.toReal_add (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)]
  ring

lemma probTrue_dsGame (b : Bool) :
    probTrue (dsGame E pOf GG comp P1 A b) =
      (probTrue (game E pOf GG comp P1 A b false) +
        (1 - probTrue (game E pOf GG comp P1 A b true))) / 2 := by
  rw [dsGame, PMF.bind_comm, probTrue_bind_uniform]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, Fintype.card_bool, Nat.cast_ofNat]
  have hx : Bool.xor false = id := funext fun x => by cases x <;> rfl
  have ht : Bool.xor true = not := funext fun x => by cases x <;> rfl
  rw [hx, ht]
  simp only [PMF.map_id]
  rw [← PMF.map_bind, probTrue_map_not, game, game]
  ring

/-- Game 0 is the real IND-CPA experiment against `E*`. -/
lemma game_false (β : Bool) :
    game E pOf GG comp P1 A false β = cpaExp (Estar E pOf GG comp) A β := by
  simp only [game, inst, runA, cpaExp, Estar, GGdag, Bool.false_eq_true, ↓reduceIte,
    PMF.bind_const, PMF.bind_map, PMF.bind_bind]
  rfl

/-- Game 1 is exactly `B_1`'s IND-CPA experiment against `E`. -/
lemma game_true (β : Bool) :
    game E pOf GG comp P1 A true β = cpaExp E (B1 A P1 GG comp) β := by
  simp only [game, inst, runA, cpaExp, B1, GGdag, ↓reduceIte, PMF.bind_map,
    PMF.bind_bind]
  rfl

/-- `B_0`'s advantage is at least `(ε − ε')/2` ([DGHV10, proof of Thm D.5]). -/
theorem dsAdv_ge :
    (cpaAdv (Estar E pOf GG comp) A / 2 - cpaAdv E (B1 A P1 GG comp) / 2) / 2 ≤
      dsAdv E pOf GG comp P1 A := by
  rw [dsAdv, probTrue_dsGame, probTrue_dsGame, cpaAdv, cpaAdv, ← game_false, ← game_false,
    ← game_true, ← game_true]
  set a := probTrue (game E pOf GG comp P1 A false false)
  set b := probTrue (game E pOf GG comp P1 A false true)
  set c := probTrue (game E pOf GG comp P1 A true false)
  set d := probTrue (game E pOf GG comp P1 A true true)
  rw [show (c + (1 - d)) / 2 + (1 - (a + (1 - b)) / 2) = 1 + ((c - d) - (a - b)) / 2 by ring]
  rw [show (1 + ((c - d) - (a - b)) / 2) / 2 - 1 / 2 = ((c - d) - (a - b)) / 4 by ring]
  have := abs_sub_abs_le_abs_sub (a - b) (c - d)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_sub_comm (c - d)]
  linarith

/-- **Theorem D.5** ([DGHV10, App. D]): with `ε = cpaAdv(E*, A)/2` and `ε' = cpaAdv(E, B_1)/2`,
either `B_0` has advantage `≥ ε/3` against the decision subgroup problem or `B_1` has
advantage `≥ ε/3` against `E`. -/
theorem theorem_D_5 :
    cpaAdv (Estar E pOf GG comp) A / 2 / 3 ≤ dsAdv E pOf GG comp P1 A ∨
      cpaAdv (Estar E pOf GG comp) A / 2 / 3 ≤ cpaAdv E (B1 A P1 GG comp) / 2 := by
  by_contra h
  push Not at h
  have := dsAdv_ge E pOf GG comp P1 A
  linarith [h.1, h.2]

/-- **Definition D.4**, fixed pair: every distinguisher `D` has
`|Pr[D(G) = 1 : G ← GroupGen†(π_1)] − Pr[D(G) = 1 : G ← GroupGen†(π_0)]| ≤ 2δ`
(`= |Pr[b' = b] − 1/2| ≤ δ`). -/
def DecisionSubgroupHard (δ : ℝ) : Prop :=
  ∀ (π₀ π₁ : ℕ) (D : Gd → PMF Bool),
    |probTrue ((GGdag GG π₁).bind D) - probTrue ((GGdag GG π₀).bind D)| ≤ 2 * δ

/-- Under Definition D.4 (for all pairs `π_0, π_1`), `B_0`'s advantage, averaged over its own
choice of `π_0 = p` and `π_1 = p^{(1)}`, is at most `δ`. -/
theorem dsAdv_le_of_hard {δ : ℝ} (hδ : DecisionSubgroupHard GG δ) :
    dsAdv E pOf GG comp P1 A ≤ δ := by
  -- B₀'s instance-independent coins `(k, p₁)` and its distinguisher for them
  set Y : PMF ((PK × SK) × ℕ) := E.keyGen.bind fun k => P1.map fun p1 => (k, p1)
  set D : (PK × SK) → Gd → PMF Bool := fun k G =>
    (uniform Bool).bind fun β => (runA E comp A (k, G) β).map (xor β)
  set π : Bool → (PK × SK) × ℕ → ℕ := fun b y => if b then y.2 else pOf y.1.2
  have hds : ∀ b, dsGame E pOf GG comp P1 A b = Y.bind fun y => (GGdag GG (π b y)).bind (D y.1) := by
    intro b
    simp only [dsGame, inst, Y, D, π, PMF.bind_map, PMF.bind_bind]
    rfl
  have hY : Summable fun y => (Y y).toReal := ENNReal.summable_toReal (PMF.tsum_coe_ne_top Y)
  have hb : ∀ (b : Bool) y, |probTrue ((GGdag GG (π b y)).bind (D y.1))| ≤ 1 := fun b y => by
    rw [abs_of_nonneg (probTrue_nonneg _)]; exact probTrue_le_one _
  have hsum : ∀ b, Summable fun y => (Y y).toReal * probTrue ((GGdag GG (π b y)).bind (D y.1)) :=
    fun b => hY.of_norm_bounded (fun y => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hb b y))
  have hdiff : |probTrue (dsGame E pOf GG comp P1 A true) - probTrue (dsGame E pOf GG comp P1 A false)|
      ≤ 2 * δ := by
    rw [hds, hds, probTrue_bind, probTrue_bind, ← (hsum true).tsum_sub (hsum false)]
    have hterm : ∀ y, |(Y y).toReal * probTrue ((GGdag GG (π true y)).bind (D y.1)) -
        (Y y).toReal * probTrue ((GGdag GG (π false y)).bind (D y.1))| ≤ (Y y).toReal * (2 * δ) :=
      fun y => by
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hδ _ _ _) ENNReal.toReal_nonneg
    have hs2 : Summable fun y => (Y y).toReal * (2 * δ) := hY.mul_right _
    calc _ ≤ ∑' y, |(Y y).toReal * probTrue ((GGdag GG (π true y)).bind (D y.1)) -
          (Y y).toReal * probTrue ((GGdag GG (π false y)).bind (D y.1))| := by
          have := norm_tsum_le_tsum_norm (((hsum true).sub (hsum false)).norm)
          simpa only [Real.norm_eq_abs] using this
      _ ≤ ∑' y, (Y y).toReal * (2 * δ) :=
          Summable.tsum_le_tsum hterm ((hsum true).sub (hsum false)).abs hs2
      _ = 2 * δ := by
          rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq (fun y => PMF.apply_ne_top Y y),
            PMF.tsum_coe, ENNReal.toReal_one, one_mul]
  rw [dsAdv, show ∀ x y : ℝ, (x + (1 - y)) / 2 - 1 / 2 = (x - y) / 2 from fun x y => by ring,
    abs_div, abs_two]
  linarith

end Security

end FheSchemes.DGHV.CompressedCt
