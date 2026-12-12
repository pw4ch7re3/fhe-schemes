/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Crypto.GentryBootstrap
import FheSchemes.Common.Crypto.PKE

/-!
# Security of Gentry's `E^(d)`  ([DGHV10, Theorem 2.7], "Moreover" part)

[DGHV10, Theorem 2.7]: "`E^(d)` is semantically secure if `E` is: Any attack with advantage `ε`
against `E^(d)` can be converted into an attack with similar complexity against `E` with
advantage at least `ε/ℓd`, where `ℓ` is the length of the secret key in `E`."

`BitHE` (`Common/Crypto/Bootstrappable`) has no key or coin distributions, so the security
statement takes them as parameters: `kg : PMF (PK × SK)` (KeyGen) and `co : PMF Coins` (the
coins of Encrypt). `E.toPKE kg co` is `E` as a public-key scheme on bits.

The public key of `E^(d)` (`GentryBootstrap.Keys`) is `pk_0` together with, for every level
`i < d`, the encryptions `s̄k_i` of the `ℓ` bits of `sk_i` under `pk_{i+1}` (`Keys.hint`) and
`pk_{i+1}`. It is sampled by `chain false d` (independent key pairs per level, fresh coins for
every hint bit); messages are encrypted under `pk_0`.

Proof (hybrid argument, top level first): replace the hints by encryptions of `0`, level by
level from the top, so that when the hints under `pk_{i+1}` are switched, `sk_{i+1}` is no longer
used; each switch of a level is `ℓ` single-bit IND-CPA games (`encVec_hybrid`). Then the
challenge under `pk_0` is one IND-CPA game. Going back to the real hints for the other challenge
bit costs `ℓd` again:

* `gentry_cpaAdv_le` : if every single-bit IND-CPA adversary against `E` has advantage `≤ ε`, every
  IND-CPA adversary against `E^(d)` has advantage `≤ (2ℓd + 1)·ε`.

So an attack with advantage `ε'` against `E^(d)` gives one with advantage at least
`ε'/(2ℓd + 1)` against `E`. *Deviation.* [DGHV10] states `ε/ℓd`; the plain hybrid through
the all-zero hints gives the constant `2ℓd + 1`.
-/

namespace FheSchemes.Bootstrap

open PMF

/-- **Definition.** `E` as a public-key scheme on bits, with KeyGen `kg` and coins `co`. -/
noncomputable def BitHE.toPKE (E : BitHE) (kg : PMF (E.PK × E.SK)) (co : PMF E.Coins) :
    PKE E.PK E.SK (ZMod 2) E.Ct where
  keyGen := kg
  enc pk m := co.map (E.enc pk m)

/-- **Definition.** Encryption of a bit vector, with independent coins per bit. -/
noncomputable def encVec (E : BitHE) (co : PMF E.Coins) (pk : E.PK) :
    (n : ℕ) → (Fin n → ZMod 2) → PMF (Fin n → E.Ct)
  | 0, _ => PMF.pure Fin.elim0
  | n + 1, v => (co.map (E.enc pk (v 0))).bind fun c =>
      (encVec E co pk n (Fin.tail v)).bind fun cs => PMF.pure (Fin.cons c cs)

/-- The single-bit IND-CPA advantage of `E` is at most `ε` against every adversary. -/
def CPABound (E : BitHE) (kg : PMF (E.PK × E.SK)) (co : PMF E.Coins) (ε : ℝ) : Prop :=
  ∀ (σ : Type) (A : CPAAdversary E.PK (ZMod 2) E.Ct σ), cpaAdv (E.toPKE kg co) A ≤ ε

/-- **Lemma** (left-or-right encryption of a bit vector). Encrypting `v` or `0⃗` (`n` bits under a
fresh key, inside any experiment `G`, `Dst`) changes the output probability by at most `n·ε`. -/
theorem encVec_hybrid (E : BitHE) (kg : PMF (E.PK × E.SK)) (co : PMF E.Coins) {ε : ℝ}
    (hε : CPABound E kg co ε) : ∀ (n : ℕ) {α : Type} (G : E.PK → PMF α)
      (v : α → Fin n → ZMod 2) (Dst : E.PK → α → (Fin n → E.Ct) → PMF Bool),
      |probTrue (kg.bind fun k => (G k.1).bind fun a => (encVec E co k.1 n (v a)).bind (Dst k.1 a))
        - probTrue (kg.bind fun k => (G k.1).bind fun a =>
            (encVec E co k.1 n 0).bind (Dst k.1 a))| ≤ n * ε
  | 0, α, G, v, Dst => by simp [encVec]
  | n + 1, α, G, v, Dst => by
    -- middle hybrid: first bit is `0`, the rest is `v`
    set Hb := kg.bind fun k => (G k.1).bind fun a => (co.map (E.enc k.1 0)).bind fun c =>
      (encVec E co k.1 n (Fin.tail (v a))).bind fun cs => Dst k.1 a (Fin.cons c cs) with hHb
    -- first step: one IND-CPA game
    let B : CPAAdversary E.PK (ZMod 2) E.Ct (E.PK × α) :=
      { choose := fun pk => (G pk).map fun a => (v a 0, 0, (pk, a))
        guess := fun s c => (encVec E co s.1 n (Fin.tail (v s.2))).bind fun cs =>
          Dst s.1 s.2 (Fin.cons c cs) }
    have h1 : cpaExp (E.toPKE kg co) B false = kg.bind fun k => (G k.1).bind fun a =>
        (encVec E co k.1 (n + 1) (v a)).bind (Dst k.1 a) := by
      simp only [cpaExp, BitHE.toPKE, B, encVec, PMF.map, PMF.bind_bind, Function.comp_def,
        PMF.pure_bind]
      rfl
    have h2 : cpaExp (E.toPKE kg co) B true = Hb := by
      simp only [cpaExp, BitHE.toPKE, B, hHb, PMF.map, PMF.bind_bind, Function.comp_def,
        PMF.pure_bind]
      rfl
    have hB := hε _ B
    simp only [cpaAdv, h1, h2] at hB
    -- second step: induction on the remaining `n` bits
    have hI := encVec_hybrid E kg co hε n
      (fun pk => (G pk).bind fun a => (co.map (E.enc pk 0)).bind fun c => PMF.pure (a, c))
      (fun ac => Fin.tail (v ac.1)) (fun pk ac cs => Dst pk ac.1 (Fin.cons ac.2 cs))
    have h3 : (kg.bind fun k => ((G k.1).bind fun a => (co.map (E.enc k.1 0)).bind fun c =>
        PMF.pure (a, c)).bind fun ac => (encVec E co k.1 n (Fin.tail (v ac.1))).bind
          fun cs => Dst k.1 ac.1 (Fin.cons ac.2 cs)) = Hb := by
      simp only [hHb, PMF.bind_bind, PMF.pure_bind]
    have h4 : (kg.bind fun k => ((G k.1).bind fun a => (co.map (E.enc k.1 0)).bind fun c =>
        PMF.pure (a, c)).bind fun ac => (encVec E co k.1 n 0).bind
          fun cs => Dst k.1 ac.1 (Fin.cons ac.2 cs)) = kg.bind fun k => (G k.1).bind fun a =>
            (encVec E co k.1 (n + 1) 0).bind (Dst k.1 a) := by
      simp only [encVec, PMF.bind_bind, PMF.pure_bind]
      rfl
    rw [h3, h4] at hI
    calc _ ≤ |probTrue (kg.bind fun k => (G k.1).bind fun a =>
            (encVec E co k.1 (n + 1) (v a)).bind (Dst k.1 a)) - probTrue Hb|
          + |probTrue Hb - probTrue (kg.bind fun k => (G k.1).bind fun a =>
            (encVec E co k.1 (n + 1) 0).bind (Dst k.1 a))| := abs_sub_le _ _ _
      _ ≤ ε + n * ε := add_le_add hB hI
      _ = ((n + 1 : ℕ) : ℝ) * ε := by push_cast; ring

variable (E : BitHE) (D : DecCircuit E) (kg : PMF (E.PK × E.SK)) (co : PMF E.Coins)

/-- The public key of `E^(d)` from some level on: `pk_j` and the pairs `(s̄k_i, pk_{i+1})`. -/
abbrev Pub := E.PK × List ((Fin D.ℓ → E.Ct) × E.PK)

/-- **Definition** (key generation of `E^(d)` from level `j` with `n` levels above it). Returns
the public part and `sk_j`. With `z = false` the hints are `s̄k_i = Enc_{pk_{i+1}}(bits(sk_i))`
(`Keys.hint`); with `z = true` they encrypt `0⃗` (hybrid). -/
noncomputable def chain (z : Bool) : ℕ → PMF (Pub E D × E.SK)
  | 0 => kg.bind fun k => PMF.pure ((k.1, []), k.2)
  | n + 1 => kg.bind fun k => (chain z n).bind fun u =>
      (encVec E co u.1.1 D.ℓ (if z then 0 else D.skBits k.2)).bind fun h =>
        PMF.pure ((k.1, (h, u.1.1) :: u.1.2), k.2)

/-- The part of the all-zero chain above a given bottom key `pk` (it does not use `sk`). -/
noncomputable def chainTop : ℕ → E.PK → PMF (List ((Fin D.ℓ → E.Ct) × E.PK))
  | 0, _ => PMF.pure []
  | n + 1, _ => (chain E D kg co true n).bind fun u =>
      (encVec E co u.1.1 D.ℓ 0).bind fun h => PMF.pure ((h, u.1.1) :: u.1.2)

/-- In the all-zero chain the public key is `pk_0` followed by data independent of `sk_0`. -/
theorem chain_true_bind (n : ℕ) {β : Type} (F : Pub E D → PMF β) :
    (chain E D kg co true n).bind (fun u => F u.1)
      = kg.bind fun k => (chainTop E D kg co n k.1).bind fun L => F (k.1, L) := by
  cases n <;> simp [chain, chainTop, PMF.bind_bind, PMF.pure_bind]

/-- **Lemma** (switching all hints to `0⃗`): `n` levels cost `n·ℓ·ε`. -/
theorem chain_hybrid {ε : ℝ} (hε : CPABound E kg co ε) :
    ∀ (n : ℕ) (F : Pub E D → PMF Bool),
      |probTrue ((chain E D kg co false n).bind fun u => F u.1)
        - probTrue ((chain E D kg co true n).bind fun u => F u.1)| ≤ n * D.ℓ * ε
  | 0, F => by simp [chain]
  | n + 1, F => by
    -- `M`: hints of the lower levels are zero, the hint of the bottom level is real
    set M := kg.bind fun k => (chain E D kg co true n).bind fun u =>
      (encVec E co u.1.1 D.ℓ (D.skBits k.2)).bind fun h => F (k.1, (h, u.1.1) :: u.1.2) with hM
    let F' : Pub E D → PMF Bool := fun p => kg.bind fun k =>
      (encVec E co p.1 D.ℓ (D.skBits k.2)).bind fun h => F (k.1, (h, p.1) :: p.2)
    have hR : ((chain E D kg co false (n + 1)).bind fun u => F u.1)
        = (chain E D kg co false n).bind fun u => F' u.1 := by
      simp only [chain, PMF.bind_bind, PMF.pure_bind, F']
      rw [PMF.bind_comm]; rfl
    have hMe : M = (chain E D kg co true n).bind fun u => F' u.1 := by
      simp only [hM, F']
      rw [PMF.bind_comm]
    have h1 := chain_hybrid hε n F'
    rw [← hR, ← hMe] at h1
    -- `M` vs. all-zero: one level, `ℓ` bits under `pk_1`
    have h2 := encVec_hybrid E kg co hε D.ℓ
      (fun pk => kg.bind fun k => (chainTop E D kg co n pk).bind fun L => PMF.pure (k, L))
      (fun kL => D.skBits kL.1.2) (fun pk kL h => F (kL.1.1, (h, pk) :: kL.2))
    have hM2 : M = kg.bind fun k' => (kg.bind fun k =>
        (chainTop E D kg co n k'.1).bind fun L => PMF.pure (k, L)).bind fun kL =>
          (encVec E co k'.1 D.ℓ (D.skBits kL.1.2)).bind fun h => F (kL.1.1, (h, k'.1) :: kL.2) := by
      calc M = kg.bind fun k => kg.bind fun k' => (chainTop E D kg co n k'.1).bind fun L =>
            (encVec E co k'.1 D.ℓ (D.skBits k.2)).bind fun h => F (k.1, (h, k'.1) :: L) := by
            rw [hM]; congr 1; funext k
            exact chain_true_bind E D kg co n (fun p =>
              (encVec E co p.1 D.ℓ (D.skBits k.2)).bind fun h => F (k.1, (h, p.1) :: p.2))
        _ = _ := by
            simp only [PMF.bind_bind, PMF.pure_bind]
            exact PMF.bind_comm _ _ _
    have hI2 : ((chain E D kg co true (n + 1)).bind fun u => F u.1) = kg.bind fun k' =>
        (kg.bind fun k => (chainTop E D kg co n k'.1).bind fun L => PMF.pure (k, L)).bind
          fun kL => (encVec E co k'.1 D.ℓ 0).bind fun h => F (kL.1.1, (h, k'.1) :: kL.2) := by
      calc ((chain E D kg co true (n + 1)).bind fun u => F u.1)
          = kg.bind fun k => (chain E D kg co true n).bind fun u =>
              (encVec E co u.1.1 D.ℓ 0).bind fun h => F (k.1, (h, u.1.1) :: u.1.2) := by
            simp only [chain, PMF.bind_bind, PMF.pure_bind, ite_true]
        _ = kg.bind fun k => kg.bind fun k' => (chainTop E D kg co n k'.1).bind fun L =>
            (encVec E co k'.1 D.ℓ 0).bind fun h => F (k.1, (h, k'.1) :: L) := by
            congr 1; funext k
            exact chain_true_bind E D kg co n (fun p =>
              (encVec E co p.1 D.ℓ 0).bind fun h => F (k.1, (h, p.1) :: p.2))
        _ = _ := by
            simp only [PMF.bind_bind, PMF.pure_bind]
            exact PMF.bind_comm _ _ _
    rw [← hM2, ← hI2] at h2
    calc _ ≤ |probTrue ((chain E D kg co false (n + 1)).bind fun u => F u.1) - probTrue M|
          + |probTrue M - probTrue ((chain E D kg co true (n + 1)).bind fun u => F u.1)| :=
          abs_sub_le _ _ _
      _ ≤ n * D.ℓ * ε + D.ℓ * ε := add_le_add h1 h2
      _ = ((n + 1 : ℕ) : ℝ) * D.ℓ * ε := by push_cast; ring

/-- **Definition** (`E^(d)` as a public-key scheme): KeyGen samples `d + 1` independent key pairs
and the hints `s̄k_i`; a bit is encrypted under `pk_0`. -/
noncomputable def gentryPKE (d : ℕ) : PKE (Pub E D) E.SK (ZMod 2) E.Ct where
  keyGen := chain E D kg co false d
  enc pub m := co.map (E.enc pub.1 m)

/-- **Theorem** ([DGHV10, Theorem 2.7], security of `E^(d)`). If every single-bit IND-CPA
adversary against `E` has advantage at most `ε`, then every IND-CPA adversary against `E^(d)`
has advantage at most `(2ℓd + 1)·ε`. -/
theorem gentry_cpaAdv_le {ε : ℝ} (hε : CPABound E kg co ε) (d : ℕ) {σ : Type}
    (A : CPAAdversary (Pub E D) (ZMod 2) E.Ct σ) :
    cpaAdv (gentryPKE E D kg co d) A ≤ (2 * (d * D.ℓ) + 1) * ε := by
  let F : Bool → Pub E D → PMF Bool := fun b p => (A.choose p).bind fun ch =>
    (co.map (E.enc p.1 (if b then ch.2.1 else ch.1))).bind fun c => A.guess ch.2.2 c
  have hreal : ∀ b, cpaExp (gentryPKE E D kg co d) A b
      = (chain E D kg co false d).bind fun u => F b u.1 := fun b => rfl
  -- the all-zero chain: one IND-CPA game under `pk_0`
  let B : CPAAdversary E.PK (ZMod 2) E.Ct σ :=
    { choose := fun pk => (chainTop E D kg co d pk).bind fun L => A.choose (pk, L)
      guess := A.guess }
  have hideal : ∀ b, cpaExp (E.toPKE kg co) B b
      = (chain E D kg co true d).bind fun u => F b u.1 := by
    intro b
    rw [chain_true_bind]
    simp only [cpaExp, BitHE.toPKE, B, F, PMF.bind_bind]
  have h0 := chain_hybrid E D kg co hε d (F false)
  have h1 := chain_hybrid E D kg co hε d (F true)
  have hB := hε σ B
  simp only [cpaAdv, hideal] at hB
  simp only [cpaAdv, hreal]
  calc _ ≤ |probTrue ((chain E D kg co false d).bind fun u => F false u.1)
            - probTrue ((chain E D kg co true d).bind fun u => F false u.1)|
          + |probTrue ((chain E D kg co true d).bind fun u => F false u.1)
            - probTrue ((chain E D kg co false d).bind fun u => F true u.1)| := abs_sub_le _ _ _
    _ ≤ |probTrue ((chain E D kg co false d).bind fun u => F false u.1)
            - probTrue ((chain E D kg co true d).bind fun u => F false u.1)|
          + (|probTrue ((chain E D kg co true d).bind fun u => F false u.1)
            - probTrue ((chain E D kg co true d).bind fun u => F true u.1)|
          + |probTrue ((chain E D kg co true d).bind fun u => F true u.1)
            - probTrue ((chain E D kg co false d).bind fun u => F true u.1)|) :=
        add_le_add le_rfl (abs_sub_le _ _ _)
    _ ≤ d * D.ℓ * ε + (ε + d * D.ℓ * ε) := by
        rw [abs_sub_comm (probTrue ((chain E D kg co true d).bind fun u => F true u.1))]
        exact add_le_add h0 (add_le_add hB h1)
    _ = (2 * (d * D.ℓ) + 1) * ε := by ring

end FheSchemes.Bootstrap
