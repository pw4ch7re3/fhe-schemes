/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Crypto.HE

/-!
# Post-processed decryption and the simulatable game `G₁` ([LMSS22, §3, Algorithms 2, 3])

[LMSS22, Definition 15, Algorithm 2]: the scheme `M[Π̃]` answers decryption with
`M_{ct.t}(Dec_sk(ct.c))`, a randomized mechanism applied to the decryption; the tag `ct.t` (the
static error estimate) is part of the public ciphertext. We model the mechanism as
`mech : C → M → PMF M` (its parameters may depend on the public ciphertext).

* `runOraclesWith`: the oracles of [LM21, Definition 2] with a randomized decryption answer
  `dAns sk (m₀, m₁, c)`;
* `realAns`: the IND-CPA^D game `G₀` for `M[Π̃]`, answer `M_c(Dec_sk(c))` when `m₀ = m₁`;
* `idealAns`: the game `G₁` of [LMSS22, Algorithm 3], answer `M_c(m₀)` when `m₀ = m₁`;
* `runOraclesWith_ideal`: "the decryption oracle of `G₁` is perfectly simulatable"
  ([LMSS22, proof of Theorem 2]): every strategy against `G₁` equals, as a distribution of the
  output bit, the strategy `sim` against the oracles of [LM21] that makes **no** decryption query
  (`NoDec`), sampling `M_c(m₀)` with its own coins from the state it tracks itself.

Hence the advantage in `G₁` is the advantage of an adversary that never queries `D`, i.e. an
adversary in the IND-CPA game with the public evaluation oracle ([LMSS22, Definition 13];
`H` only runs the public `Eval`).
-/

namespace FheSchemes

open PMF

variable {PK SK EK M C G : Type*}

open Classical in
/-- **Definition** (the oracles of [LM21, Definition 2] with a randomized decryption answer). -/
noncomputable def runOraclesWith (E : HEScheme PK SK EK M C G)
    (dAns : SK → M × M × C → PMF (Option M)) (b : Bool) (pk : PK) (sk : SK) (ek : EK) :
    List (M × M × C) → Query M C G → PMF Bool
  | _, .guess p => p
  | S, .enc m₀ m₁ k =>
      (E.enc pk (if b then m₁ else m₀)).bind fun c =>
        runOraclesWith E dAns b pk sk ek (S ++ [(m₀, m₁, c)]) (k c)
  | S, .eval g J k =>
      match J.mapM (fun j => S[j]?) with
      | none => runOraclesWith E dAns b pk sk ek S (k none)
      | some T =>
          (E.eval ek g (T.map fun t => t.2.2)).bind fun c =>
            runOraclesWith E dAns b pk sk ek
              (S ++ [(E.apply g (T.map fun t => t.1), E.apply g (T.map fun t => t.2.1), c)])
              (k (some c))
  | S, .dec j k =>
      match S[j]? with
      | some t => (dAns sk t).bind fun r => runOraclesWith E dAns b pk sk ek S (k r)
      | none => runOraclesWith E dAns b pk sk ek S (k none)
  | S, .sample p k => p.bind fun m => runOraclesWith E dAns b pk sk ek S (k m)

open Classical in
/-- **Definition** (decryption oracle of `M[Π̃]` in IND-CPA^D, [LMSS22, Algorithm 2]). -/
noncomputable def realAns (E : HEScheme PK SK EK M C G) (mech : C → M → PMF M) :
    SK → M × M × C → PMF (Option M) :=
  fun sk t => if t.1 = t.2.1 then (mech t.2.2 (E.dec sk t.2.2)).map some else PMF.pure none

open Classical in
/-- **Definition** (decryption oracle of `G₁`, [LMSS22, Algorithm 3]). -/
noncomputable def idealAns (mech : C → M → PMF M) : SK → M × M × C → PMF (Option M) :=
  fun _ t => if t.1 = t.2.1 then (mech t.2.2 t.1).map some else PMF.pure none

/-- **Definition** (a strategy that never queries the decryption oracle). -/
def NoDec : Query M C G → Prop
  | .guess _ => True
  | .enc _ _ k => ∀ c, NoDec (k c)
  | .eval _ _ k => ∀ c, NoDec (k c)
  | .dec _ _ => False
  | .sample _ k => ∀ m, NoDec (k m)

open Classical in
/-- **Definition** (the simulator of [LMSS22, proof of Theorem 2]): it tracks the state `S` and
answers `D(j)` itself by sampling `M_c(m₀)`. -/
noncomputable def sim (E : HEScheme PK SK EK M C G) (mech : C → M → PMF M) :
    List (M × M × C) → Query M C G → Query M C G
  | _, .guess p => .guess p
  | S, .enc m₀ m₁ k => .enc m₀ m₁ fun c => sim E mech (S ++ [(m₀, m₁, c)]) (k c)
  | S, .eval g J k =>
      match J.mapM (fun j => S[j]?) with
      | none => .eval g J fun _ => sim E mech S (k none)
      | some T => .eval g J fun
          | none => sim E mech S (k none)
          | some c => sim E mech
              (S ++ [(E.apply g (T.map fun t => t.1), E.apply g (T.map fun t => t.2.1), c)])
              (k (some c))
  | S, .dec j k =>
      match S[j]? with
      | some t =>
          if t.1 = t.2.1 then .sample (mech t.2.2 t.1) fun m => sim E mech S (k (some m))
          else sim E mech S (k none)
      | none => sim E mech S (k none)
  | S, .sample p k => .sample p fun m => sim E mech S (k m)

theorem noDec_sim (E : HEScheme PK SK EK M C G) (mech : C → M → PMF M) :
    ∀ (Q : Query M C G) (S : List (M × M × C)), NoDec (sim E mech S Q)
  | .guess _, _ => trivial
  | .enc _ _ k, S => fun c => noDec_sim E mech (k c) _
  | .eval g J k, S => by
      simp only [sim]
      split
      · exact fun _ => noDec_sim E mech (k none) S
      · rintro (_ | c)
        · exact noDec_sim E mech (k none) S
        · exact noDec_sim E mech (k (some c)) _
  | .dec j k, S => by
      simp only [sim]
      split
      · split
        · exact fun m => noDec_sim E mech (k (some m)) S
        · exact noDec_sim E mech (k none) S
      · exact noDec_sim E mech (k none) S
  | .sample _ k, S => fun m => noDec_sim E mech (k m) S

/-- **Theorem** ([LMSS22, proof of Theorem 2]: the decryption oracle of `G₁` is perfectly
simulatable). Running `Q` against `G₁` gives the same output distribution as running the
decryption-free strategy `sim S Q` against the oracles of [LM21, Definition 2]. -/
theorem runOraclesWith_ideal (E : HEScheme PK SK EK M C G) (mech : C → M → PMF M) (b : Bool)
    (pk : PK) (sk : SK) (ek : EK) :
    ∀ (Q : Query M C G) (S : List (M × M × C)),
      runOraclesWith E (idealAns mech) b pk sk ek S Q =
        runOracles E b pk sk ek S (sim E mech S Q)
  | .guess p, S => by simp [runOraclesWith, sim, runOracles]
  | .enc m₀ m₁ k, S => by
      simp only [runOraclesWith, sim, runOracles]
      congr 1; funext c; exact runOraclesWith_ideal E mech b pk sk ek (k c) _
  | .eval g J k, S => by
      simp only [runOraclesWith, sim]
      split <;> rename_i h
      · simp only [runOracles, h]; exact runOraclesWith_ideal E mech b pk sk ek (k none) S
      · simp only [runOracles, h]
        congr 1; funext c
        exact runOraclesWith_ideal E mech b pk sk ek (k (some c)) _
  | .dec j k, S => by
      simp only [runOraclesWith, sim]
      split <;> rename_i t ht
      · simp only [idealAns]
        split
        · simp only [runOracles, PMF.bind_map]
          congr 1; funext m
          exact runOraclesWith_ideal E mech b pk sk ek (k (some m)) S
        · simp only [PMF.pure_bind]; exact runOraclesWith_ideal E mech b pk sk ek (k none) S
      · exact runOraclesWith_ideal E mech b pk sk ek (k none) S
  | .sample p k, S => by
      simp only [runOraclesWith, sim, runOracles]
      congr 1; funext m; exact runOraclesWith_ideal E mech b pk sk ek (k m) S

/-- **Definition** (the experiments of `G₀`/`G₁` with decryption answer `dAns`). -/
noncomputable def expWith (E : HEScheme PK SK EK M C G) (dAns : SK → M × M × C → PMF (Option M))
    (A : CPADAdversary PK EK M C G) (b : Bool) : PMF Bool :=
  E.keyGen.bind fun k => (A k.1 k.2.2).bind fun Q => runOraclesWith E dAns b k.1 k.2.1 k.2.2 [] Q

/-- The simulated adversary. -/
noncomputable def CPADAdversary.sim (E : HEScheme PK SK EK M C G) (mech : C → M → PMF M)
    (A : CPADAdversary PK EK M C G) : CPADAdversary PK EK M C G :=
  fun pk ek => (A pk ek).map (FheSchemes.sim E mech [])

/-- **Theorem** ([LMSS22, proof of Theorem 2], last paragraph): the advantage of `A` in `G₁`
equals the IND-CPA^D advantage of the simulated adversary, which makes no decryption query. -/
theorem adv_ideal_eq (E : HEScheme PK SK EK M C G) (mech : C → M → PMF M)
    (A : CPADAdversary PK EK M C G) :
    |probTrue (expWith E (idealAns mech) A false) - probTrue (expWith E (idealAns mech) A true)| =
      indcpaDAdv E (A.sim E mech) ∧
    ∀ pk ek, ∀ Q ∈ ((A.sim E mech) pk ek).support, NoDec Q := by
  refine ⟨?_, ?_⟩
  · have h : ∀ b, expWith E (idealAns mech) A b = indcpaDExp E (A.sim E mech) b := by
      intro b
      simp only [expWith, indcpaDExp, CPADAdversary.sim, PMF.bind_map]
      congr 1; funext k; congr 1; funext Q
      exact runOraclesWith_ideal E mech b _ _ _ Q []
    simp only [indcpaDAdv, h]
  · intro pk ek Q hQ
    simp only [CPADAdversary.sim, PMF.support_map, Set.mem_image] at hQ
    obtain ⟨Q', _, rfl⟩ := hQ
    exact noDec_sim E mech Q' []

end FheSchemes
