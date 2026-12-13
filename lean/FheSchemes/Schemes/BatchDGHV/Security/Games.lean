/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BatchDGHV.Security.ReduceModPi
import FheSchemes.Common.Crypto.PKE
import FheSchemes.Common.Probability.Amplify

/-!
# The attack game of [CLT13, §3.4] (Game₀)

"Under the attack scenario the attacker first receives the public key, and outputs two `ℓ`-bit
messages `m_0` and `m_1`. The challenger returns an encryption of `m_b` for a random bit `b`.
The attacker finally outputs a guess `b'`."

* `pke`: batch DGHV as a public-key scheme (`Common/Crypto/PKE`);
* `expK D pkOf C`: a game in which a sample `k ← D` gives the public key `pkOf k` and the
  challenge distribution `C k m` for the chosen message `m`; `tv_expK_left` and
  `tv_expK_right` bound the change of the output when `D` or `C` changes;
* `cpaExp_eq`: Game₀ is `expK` over `(p⃗, q_0)` and the coins of KeyGen;
* `realExp_eq`: for coprime moduli, Game₀ given `(p⃗, q_0)` is `expK` over the joint law `realJ`
  of `(pk, c_0)` with `c_0 = Σ b_i·x_i + Σ b'_i·Π_i ∈ ℤ/x_0ℤ`, and the challenge
  `[Σ m_i·x'_i + c_0]_{x_0}`.
-/

namespace FheSchemes.BatchDGHV

open Finset PMF ApproxGCD

variable {ℓ τ : ℕ} {σ κ κ' : Type*}

/-- **Batch DGHV** as a public-key encryption scheme ([CLT13, §3.1]). -/
noncomputable def pke (γ η ρ ρ' lam α α' ℓ τ : ℕ) :
    PKE (PublicKey ℓ τ) (Fin ℓ → ℕ) (Fin ℓ → ZMod 2) ℤ where
  keyGen := keyGen γ η ρ ρ' lam ℓ τ
  enc := encDist α α'

/-- The message chosen for bit `β`. -/
def pick (β : Bool) (ch : (Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2) × σ) : Fin ℓ → ZMod 2 :=
  if β then ch.2.1 else ch.1

/-- A game: `k ← D`, the adversary sees `pkOf k`, picks `(m_0, m_1)`, gets `c ← C k m_β`. -/
noncomputable def expK (D : PMF κ) (pkOf : κ → PublicKey ℓ τ)
    (C : κ → (Fin ℓ → ZMod 2) → PMF ℤ)
    (A : CPAAdversary (PublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ) (β : Bool) : PMF Bool :=
  D.bind fun k => (A.choose (pkOf k)).bind fun ch => (C k (pick β ch)).bind (A.guess ch.2.2)

lemma abs_probTrue_sub_le (P Q : PMF Bool) : |probTrue P - probTrue Q| ≤ (tv P Q).toReal := by
  have h1 := probTrue_bind_le_add_tv P Q PMF.pure
  have h2 := probTrue_bind_le_add_tv Q P PMF.pure
  simp only [PMF.bind_pure] at h1 h2
  rw [tv_comm] at h2
  rw [abs_le]; constructor <;> linarith

theorem tv_expK_left (D D' : PMF κ) (pkOf : κ → PublicKey ℓ τ) (C : κ → (Fin ℓ → ZMod 2) → PMF ℤ)
    (A : CPAAdversary (PublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ) (β : Bool) :
    tv (expK D pkOf C A β) (expK D' pkOf C A β) ≤ tv D D' :=
  tv_bind_left _ _ _

theorem tv_expK_right {ε : ENNReal} (D : PMF κ) (pkOf : κ → PublicKey ℓ τ)
    (C C' : κ → (Fin ℓ → ZMod 2) → PMF ℤ)
    (A : CPAAdversary (PublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ) (β : Bool)
    (h : ∀ k ∈ D.support, ∀ m, tv (C k m) (C' k m) ≤ ε) :
    tv (expK D pkOf C A β) (expK D pkOf C' A β) ≤ ε :=
  tv_bind_right _ _ _ fun k hk => tv_bind_right _ _ _ fun ch _ => (tv_bind_left _ _ _).trans
    (h k hk _)

lemma expK_map (D : PMF κ') (f : κ' → κ) (pkOf : κ → PublicKey ℓ τ)
    (C : κ → (Fin ℓ → ZMod 2) → PMF ℤ) (A : CPAAdversary (PublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ)
    (β : Bool) : expK (D.map f) pkOf C A β = expK D (pkOf ∘ f) (fun k => C (f k)) A β := by
  simp only [expK, PMF.bind_map]; rfl

/-- Sampling the challenge coins before the adversary's choice: `expK` over the joint law. -/
lemma expK_joint {ω : Type*} (D : PMF κ) (pkOf : κ → PublicKey ℓ τ) (E : κ → PMF ω)
    (F : κ → (Fin ℓ → ZMod 2) → ω → ℤ) (A : CPAAdversary (PublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ)
    (β : Bool) :
    expK D pkOf (fun k m => (E k).map (F k m)) A β =
      expK (D.bind fun k => (E k).map (Prod.mk k)) (fun kw => pkOf kw.1)
        (fun kw m => PMF.pure (F kw.1 m kw.2)) A β := by
  simp only [expK, PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.pure_bind]
  congr 1; funext k
  rw [PMF.bind_comm]

/-! ### Game₀ -/

/-- Game₀ for fixed `(p⃗, q_0)`. -/
noncomputable def realExp (ρ ρ' α α' : ℕ) (q0 : ℕ) (p : Fin ℓ → ℕ)
    (A : CPAAdversary (PublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ) (β : Bool) : PMF Bool :=
  expK (keyCoinsDist q0 ρ ρ' ℓ τ) (keyOf ρ' p q0) (fun k => encDist α α' (keyOf ρ' p q0 k)) A β

theorem cpaExp_eq (γ η ρ ρ' lam α α' : ℕ)
    (A : CPAAdversary (PublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ) (β : Bool) :
    cpaExp (pke γ η ρ ρ' lam α α' ℓ τ) A β =
      (unifFinset (primeTuples η ℓ) fun _ => 2).bind fun p =>
        (unifFinset (roughSet γ lam (∏ j, p j)) 1).bind fun q0 => realExp ρ ρ' α α' q0 p A β := by
  simp only [cpaExp, pke, keyGen, realExp, expK, PMF.bind_bind, PMF.bind_map, pick]
  rfl

/-! ### Game₀ in `ℤ/x_0ℤ` -/

section
variable {q0 : ℕ} {p : Fin ℓ → ℕ}

/-- The challenge `[Σ m_i·x'_i + c_0]_{x_0}` for `c_0 ∈ ℤ/x_0ℤ`. -/
noncomputable def chal (q0 : ℕ) (p : Fin ℓ → ℕ) (pk : PublicKey ℓ τ) (m : Fin ℓ → ZMod 2)
    (g : ZMod (x0Nat q0 p)) : ℤ :=
  centered (∑ i, ((m i).val : ℤ) • ((pk.x' i : ℤ) : ZMod (x0Nat q0 p)) + g)

/-- `c_0 = Σ b_i·x_i + Σ b'_i·Π_i ∈ ℤ/x_0ℤ`. -/
noncomputable def encC0 (q0 : ℕ) (p : Fin ℓ → ℕ) (α α' : ℕ) (pk : PublicKey ℓ τ)
    (bb : (Fin τ → Fin (rCount α)) × (Fin ℓ → Fin (rCount α'))) : ZMod (x0Nat q0 p) :=
  ∑ i, noiseOf α (bb.1 i) • ((pk.x i : ℤ) : ZMod (x0Nat q0 p)) +
    ∑ i, noiseOf α' (bb.2 i) • ((pk.Pi i : ℤ) : ZMod (x0Nat q0 p))

lemma enc_eq_chal (α α' : ℕ) (pk : PublicKey ℓ τ) (hx0 : pk.x0 = (x0Nat q0 p : ℤ))
    (m : Fin ℓ → ZMod 2) (bb : (Fin τ → Fin (rCount α)) × (Fin ℓ → Fin (rCount α'))) :
    enc pk m (fun i => noiseOf α (bb.1 i)) (fun i => noiseOf α' (bb.2 i)) =
      chal q0 p pk m (encC0 q0 p α α' pk bb) := by
  obtain ⟨x0, x, x', Pi⟩ := pk
  simp only at hx0
  subst hx0
  simp only [enc, redX0, chal, encC0, Int.toNat_natCast]
  congr 1
  push_cast
  simp only [zsmul_eq_mul, Int.cast_natCast]
  ring

/-- The joint law of `(pk, c_0)` in Game₀ (vector-form key, `keyCoins_map_keyOf`). -/
noncomputable def realJ (q0 : ℕ) (p : Fin ℓ → ℕ) (ρ ρ' α α' : ℕ) :
    PMF (PublicKey ℓ τ × ZMod (x0Nat q0 p)) :=
  (keyCoinsDist q0 ρ ρ' ℓ τ).bind fun k =>
    (uniform ((Fin τ → Fin (rCount α)) × (Fin ℓ → Fin (rCount α')))).map fun bb =>
      (keyV q0 p (colsOf ρ' k).1 (colsOf ρ' k).2.1 (colsOf ρ' k).2.2,
        encC0 q0 p α α' (keyV q0 p (colsOf ρ' k).1 (colsOf ρ' k).2.1 (colsOf ρ' k).2.2) bb)

/-- **Game₀ given coprime `(p⃗, q_0)`** as a game over the joint law of `(pk, c_0)`. -/
theorem realExp_eq (hm : CRTModuli (mods q0 p)) (ρ ρ' α α' : ℕ)
    (A : CPAAdversary (PublicKey ℓ τ) (Fin ℓ → ZMod 2) ℤ σ) (β : Bool) :
    realExp ρ ρ' α α' q0 p A β =
      expK (realJ q0 p ρ ρ' α α') Prod.fst (fun kg m => PMF.pure (chal q0 p kg.1 m kg.2)) A β := by
  have h1 : realExp ρ ρ' α α' q0 p A β =
      expK ((keyCoinsDist q0 ρ ρ' ℓ τ).map (keyOf ρ' p q0)) id (fun pk => encDist α α' pk) A β := by
    rw [expK_map]; rfl
  rw [h1, keyCoins_map_keyOf hm, expK_map]
  have h2 : ∀ k : KeyCoins ℓ τ, ∀ m,
      encDist α α' (keyV q0 p (colsOf ρ' k).1 (colsOf ρ' k).2.1 (colsOf ρ' k).2.2) m =
        (uniform ((Fin τ → Fin (rCount α)) × (Fin ℓ → Fin (rCount α')))).map fun bb =>
          chal q0 p (keyV q0 p (colsOf ρ' k).1 (colsOf ρ' k).2.1 (colsOf ρ' k).2.2) m
            (encC0 q0 p α α' (keyV q0 p (colsOf ρ' k).1 (colsOf ρ' k).2.1 (colsOf ρ' k).2.2) bb) := by
    intro k m
    rw [encDist]
    congr 1; funext bb
    exact enc_eq_chal α α' _ rfl m bb
  rw [show (fun k : KeyCoins ℓ τ =>
      encDist α α' (keyV q0 p (colsOf ρ' k).1 (colsOf ρ' k).2.1 (colsOf ρ' k).2.2)) = _ from
    funext fun k => funext fun m => h2 k m, expK_joint]
  have h3 : realJ q0 p ρ ρ' α α' = ((keyCoinsDist q0 ρ ρ' ℓ τ).bind fun k =>
      (uniform ((Fin τ → Fin (rCount α)) × (Fin ℓ → Fin (rCount α')))).map (Prod.mk k)).map
        fun kb => (keyV q0 p (colsOf ρ' kb.1).1 (colsOf ρ' kb.1).2.1 (colsOf ρ' kb.1).2.2,
          encC0 q0 p α α' (keyV q0 p (colsOf ρ' kb.1).1 (colsOf ρ' kb.1).2.1
            (colsOf ρ' kb.1).2.2) kb.2) := by
    rw [realJ, PMF.map_bind]
    congr 1; funext k
    rw [PMF.map_comp]; rfl
  rw [h3, expK_map]
  rfl

end

end FheSchemes.BatchDGHV
