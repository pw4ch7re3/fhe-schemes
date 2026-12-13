import FheSchemes.Lattice.LWE.Assumption

/-!
# Semantic security of TLWE encryption  ([CGGI20, §2, after Definition 2.5]; [CJP21, §3.2])

[CGGI20, §2]: "a message `µ` is encrypted as an approximation of a random preimage `φ_s^{-1}(µ)`.
Concretely, we sum the trivial element `(0, µ)` to a `LWE_{s,ξ}` sample. The semantic security of
the scheme is by definition equivalent to the LWE decisional problem."

Probability over the real torus needs measure theory; as in [CJP21, §3.2] (the torus
discretized to `ℤ/qℤ`, `q = 2^Ω`) we state the game over `ℤ_q`, reusing the LWE samples and the
decision-LWE advantage of `Lattice/LWE`.

* `tlweEnc s μ a e = (a, ⟨a, s⟩ + e + μ)`, the trivial sample `(0, μ)` added to an LWE sample.
* `cpaExp`, `cpaAdv` : multi-message left-or-right CPA for `k` encryptions under one key
  (the adversary picks two message vectors and a state, then guesses from the `k` ciphertexts).
* `cpaAdv_le` : `cpaAdv ≤ Adv_LWE(D₁) + Adv_LWE(D₀)` for two explicit distinguishers
  (`reduction`), making "by definition equivalent" precise.

Bootstrapping and key-switching keys encrypt the secret under itself or under a chain of keys;
[CGGI20, §5–7] assume circular security for this (not modelled here).
-/

namespace FheSchemes

namespace TFHE

open PMF LWE

variable {n q : ℕ} [NeZero q]

/-- **Definition.** Adding a plaintext to the body: `(a, b) + (0, μ)`. -/
def addMsg (μ : ZMod q) (c : Ciphertext n q) : Ciphertext n q := ⟨c.a, c.b + μ⟩

/-- **Algorithm.** [CGGI20, §2] symmetric TLWE encryption on `T_q = (1/q)ℤ/ℤ ≅ ℤ_q`:
`(a, ⟨a, s⟩ + e + μ)`. -/
def tlweEnc (s : Secret n q) (μ : ZMod q) (a : Fin n → ZMod q) (e : ℤ) : Ciphertext n q :=
  addMsg μ (LWE.sample s a e)

@[simp] theorem phase_tlweEnc (s : Secret n q) (μ : ZMod q) (a : Fin n → ZMod q) (e : ℤ) :
    LWE.phase s (tlweEnc s μ a e) = e + μ := by
  simp [tlweEnc, addMsg, LWE.phase, LWE.sample]; ring

/-- **Definition.** The encryption distribution: `a ← U(ℤ_q^n)`, `e ← χ`. -/
noncomputable def encDist (χ : PMF ℤ) (s : Secret n q) (μ : ZMod q) : PMF (Ciphertext n q) :=
  (sampleDist χ s).bind fun c => PMF.pure (addMsg μ c)

/-- **Definition.** A multi-message CPA adversary: it picks a state and two message vectors,
then guesses from `k` ciphertexts. -/
structure CPAAdversary (n q k : ℕ) (σ : Type*) where
  choose : PMF (σ × (Fin k → ZMod q) × (Fin k → ZMod q))
  guess : σ → (Fin k → Ciphertext n q) → PMF Bool

/-- `m_b`. -/
def pick {k : ℕ} (b : Bool) (m₀ m₁ : Fin k → ZMod q) : Fin k → ZMod q := if b then m₁ else m₀

/-- **Definition.** The experiment: `s ← S`, then the encryptions of `m_b`. -/
noncomputable def cpaExp (S : PMF (Secret n q)) (χ : PMF ℤ) {k : ℕ} {σ : Type*}
    (A : CPAAdversary n q k σ) (b : Bool) : PMF Bool :=
  A.choose.bind fun x => S.bind fun s =>
    (iid (sampleDist χ s) k).bind fun cs =>
      A.guess x.1 fun i => addMsg (pick b x.2.1 x.2.2 i) (cs i)

/-- **Definition** (multi-message CPA advantage). -/
noncomputable def cpaAdv (S : PMF (Secret n q)) (χ : PMF ℤ) {k : ℕ} {σ : Type*}
    (A : CPAAdversary n q k σ) : ℝ :=
  |probTrue (cpaExp S χ A true) - probTrue (cpaExp S χ A false)|

/-- **Definition.** The LWE distinguisher built from `A`: add `m_b` to the challenge samples and
run `A`. -/
noncomputable def reduction {k : ℕ} {σ : Type*} (A : CPAAdversary n q k σ) (b : Bool)
    (cs : Fin k → Ciphertext n q) : PMF Bool :=
  A.choose.bind fun x => A.guess x.1 fun i => addMsg (pick b x.2.1 x.2.2 i) (cs i)

theorem uniformSample_bind_addMsg (μ : ZMod q) {β : Type*} (F : Ciphertext n q → PMF β) :
    (uniformSample (n := n) (q := q)).bind (fun c => F (addMsg μ c)) = uniformSample.bind F := by
  simp only [uniformSample, bind_bind, PMF.pure_bind, addMsg]
  congr 1; funext a
  exact bind_uniform_add μ (fun b => F ⟨a, b⟩)

/-- **Theorem.** Uniform samples stay uniform when each is shifted by a plaintext. -/
theorem idealDist_bind_addMsg {k : ℕ} (m : Fin k → ZMod q) {β : Type*}
    (F : (Fin k → Ciphertext n q) → PMF β) :
    (idealDist (n := n) (q := q) k).bind (fun cs => F fun i => addMsg (m i) (cs i)) =
      (idealDist k).bind F := by
  induction k with
  | zero =>
    simp only [idealDist, FheSchemes.iid, PMF.pure_bind]
    congr 1; funext i; exact i.elim0
  | succ k ih =>
    simp only [idealDist] at ih ⊢
    rw [iid_succ_bind, iid_succ_bind]
    have h1 : ∀ c, (iid uniformSample k).bind (fun xs =>
        F fun i => addMsg (m i) ((Fin.cons c xs : Fin (k + 1) → Ciphertext n q) i)) =
        (iid uniformSample k).bind (fun xs =>
          F (Fin.cons (addMsg (m 0) c) xs)) := by
      intro c
      have := ih (fun i => m i.succ) (fun xs => F (Fin.cons (addMsg (m 0) c) xs))
      rw [← this]
      congr 1; funext xs; congr 1; funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    simp_rw [h1]
    exact uniformSample_bind_addMsg (m 0) (fun c => (iid uniformSample k).bind fun xs =>
      F (Fin.cons c xs))

theorem cpaExp_eq (S : PMF (Secret n q)) (χ : PMF ℤ) {k : ℕ} {σ : Type*}
    (A : CPAAdversary n q k σ) (b : Bool) :
    cpaExp S χ A b = (realDist S χ k).bind (reduction A b) := by
  simp only [cpaExp, realDist, bind_bind]
  rw [PMF.bind_comm]
  congr 1; funext s
  rw [PMF.bind_comm]
  rfl

/-- **Theorem.** [CGGI20, §2] "the semantic security of the scheme is by definition equivalent
to the LWE decisional problem" (one direction, concrete): the multi-message CPA advantage is at
most the sum of the decision-LWE advantages of `reduction A true` and `reduction A false`
against `k` samples. -/
theorem cpaAdv_le (S : PMF (Secret n q)) (χ : PMF ℤ) {k : ℕ} {σ : Type*}
    (A : CPAAdversary n q k σ) :
    cpaAdv S χ A ≤ LWE.advantage S χ k (reduction A true) +
      LWE.advantage S χ k (reduction A false) := by
  have hid : (idealDist (n := n) (q := q) k).bind (reduction A true) =
      (idealDist k).bind (reduction A false) := by
    have e : ∀ b, (idealDist (n := n) (q := q) k).bind (reduction A b) =
        A.choose.bind fun x => (idealDist k).bind (A.guess x.1) := by
      intro b
      unfold reduction
      rw [PMF.bind_comm]
      congr 1; funext x
      exact idealDist_bind_addMsg (pick b x.2.1 x.2.2) (A.guess x.1)
    rw [e, e]
  unfold cpaAdv LWE.advantage distAdv
  rw [cpaExp_eq, cpaExp_eq]
  calc |probTrue ((realDist S χ k).bind (reduction A true)) -
        probTrue ((realDist S χ k).bind (reduction A false))|
      = |(probTrue ((realDist S χ k).bind (reduction A true)) -
          probTrue ((idealDist k).bind (reduction A true))) -
        (probTrue ((realDist S χ k).bind (reduction A false)) -
          probTrue ((idealDist k).bind (reduction A false)))| := by
        rw [hid]; ring_nf
    _ ≤ _ := abs_sub _ _

end TFHE

end FheSchemes
