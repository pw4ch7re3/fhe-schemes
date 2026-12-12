import FheSchemes.Lattice.GLWE.Assumption
import FheSchemes.Schemes.TFHE.Security

/-!
# Semantic security of TRLWE and TGSW from decision GLWE  ([CGGI20, §3.1–3.2, Definitions 3.1,
3.6, 3.8]; [CJP21, §3.2])

[CGGI20, Definition 3.1]: a TRLWE sample of `μ` is a GLWE sample under `s ∈ B_N[X]^k` plus the
trivial sample `(0, μ)`; [CGGI20, Definition 3.8]: a TGSW sample of `μ` is `Z + μ · H` where
`Z` has `(k+1)ℓ` rows that are TRLWE samples of `0` and `H` is the gadget matrix. As for TLWE
(`TFHE/Security`), "semantic security is by definition equivalent to the decisional problem";
we prove it for both on the discretized torus `ℤ_q[X]/(X^N+1)` ([CJP21, §3.2]) against the
shared GLWE assumption ([BGV12, Definition 5], `Lattice/GLWE/Assumption`).

Both encryptions add a message-dependent *shift* `δ ∈ (R_q^k × R_q)^m` to `m` fresh GLWE
samples: `δ_i = (0, μ_i)` for TRLWE, `δ_r = μ · H_r` for TGSW. We prove one theorem for all
shift encodings:

* `shiftCt`, `uniformSample_bind_shift`, `idealDist_bind_shift` : uniform GLWE samples are
  invariant under any shift.
* `shiftCpaAdv_le` : the left-or-right CPA advantage for any encoding `enc : M → shifts` is at
  most two GLWE advantages (explicit reductions).
* `trlweEncode`, `tgswEncode` : the two encodings ([CGGI20, Definitions 3.1, 3.8]).
-/

namespace FheSchemes

namespace TFHE

open PMF NegacyclicRing GLWE

variable {k q N : ℕ} [NeZero q] [NeZero N] [Fact (1 < q)]

/-- **Definition.** Adding a shift to a GLWE sample. -/
noncomputable def shiftCt (δ c : Ciphertext k q N) : Ciphertext k q N := ⟨c.a + δ.a, c.b + δ.b⟩

theorem uniformVec_bind_add {β : Type*} : ∀ {k : ℕ} (x : Fin k → Rq q N)
    (F : (Fin k → Rq q N) → PMF β),
    (uniformVec (q := q) (N := N) k).bind (fun a => F (a + x)) = (uniformVec k).bind F
  | 0, x, F => by
    simp only [uniformVec, FheSchemes.iid, PMF.pure_bind]
    congr 1; funext i; exact i.elim0
  | k + 1, x, F => by
    simp only [uniformVec] at *
    rw [iid_succ_bind, iid_succ_bind]
    have h1 : ∀ a0 : Rq q N, (iid RLWE.uniformRq k).bind (fun as =>
        F ((Fin.cons a0 as : Fin (k + 1) → Rq q N) + x)) =
        (iid RLWE.uniformRq k).bind (fun as => F (Fin.cons (a0 + x 0) as)) := by
      intro a0
      have := uniformVec_bind_add (fun i => x i.succ) (fun as => F (Fin.cons (a0 + x 0) as))
      simp only [uniformVec] at this
      rw [← this]
      congr 1; funext as; congr 1; funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    simp_rw [h1]
    exact RLWE.bind_uniformRq_add (x 0) (fun a0 => (iid RLWE.uniformRq k).bind fun as =>
      F (Fin.cons a0 as))

theorem uniformSample_bind_shift (δ : Ciphertext k q N) {β : Type*}
    (F : Ciphertext k q N → PMF β) :
    (uniformSample (k := k) (q := q) (N := N)).bind (fun c => F (shiftCt δ c)) =
      uniformSample.bind F := by
  simp only [uniformSample, bind_bind, PMF.pure_bind, shiftCt]
  have h1 : (uniformVec (q := q) (N := N) k).bind (fun a => RLWE.uniformRq.bind
      (fun b => F ⟨a + δ.a, b + δ.b⟩)) = (uniformVec k).bind (fun a => RLWE.uniformRq.bind
      (fun b => F ⟨a + δ.a, b⟩)) := by
    congr 1; funext a
    exact RLWE.bind_uniformRq_add δ.b (fun b => F ⟨a + δ.a, b⟩)
  rw [h1]
  exact uniformVec_bind_add δ.a (fun a => RLWE.uniformRq.bind fun b => F ⟨a, b⟩)

/-- **Theorem.** Uniform GLWE samples stay uniform when each is shifted. -/
theorem idealDist_bind_shift {m : ℕ} (δ : Fin m → Ciphertext k q N) {β : Type*}
    (F : (Fin m → Ciphertext k q N) → PMF β) :
    (idealDist (k := k) (q := q) (N := N) m).bind (fun cs => F fun i => shiftCt (δ i) (cs i)) =
      (idealDist m).bind F := by
  induction m with
  | zero =>
    simp only [idealDist, FheSchemes.iid, PMF.pure_bind]
    congr 1; funext i; exact i.elim0
  | succ m ih =>
    simp only [idealDist] at ih ⊢
    rw [iid_succ_bind, iid_succ_bind]
    have h1 : ∀ c, (iid uniformSample m).bind (fun xs =>
        F fun i => shiftCt (δ i) ((Fin.cons c xs : Fin (m + 1) → Ciphertext k q N) i)) =
        (iid uniformSample m).bind (fun xs => F (Fin.cons (shiftCt (δ 0) c) xs)) := by
      intro c
      rw [← ih (fun i => δ i.succ) (fun xs => F (Fin.cons (shiftCt (δ 0) c) xs))]
      congr 1; funext xs; congr 1; funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    simp_rw [h1]
    exact uniformSample_bind_shift (δ 0) (fun c => (iid uniformSample m).bind fun xs =>
      F (Fin.cons c xs))

/-- **Definition.** A CPA adversary against a shift encoding `enc : Msg → (R_q^k × R_q)^m`. -/
structure ShiftCPAAdversary (Msg : Type*) (k q N m : ℕ) (σ : Type*) where
  choose : PMF (σ × Msg × Msg)
  guess : σ → (Fin m → Ciphertext k q N) → PMF Bool

/-- **Definition.** The experiment: `s ← S`, `m` GLWE samples shifted by `enc(μ_b)`. -/
noncomputable def shiftCpaExp (S : PMF (Secret k q N)) (χ : PMF (Fin N → ℤ)) {Msg : Type*}
    {m : ℕ} (enc : Msg → Fin m → Ciphertext k q N) {σ : Type*}
    (A : ShiftCPAAdversary Msg k q N m σ) (b : Bool) : PMF Bool :=
  A.choose.bind fun x => S.bind fun s => (iid (sampleDist χ s) m).bind fun cs =>
    A.guess x.1 fun i => shiftCt (enc (if b then x.2.2 else x.2.1) i) (cs i)

/-- **Definition** (left-or-right CPA advantage). -/
noncomputable def shiftCpaAdv (S : PMF (Secret k q N)) (χ : PMF (Fin N → ℤ)) {Msg : Type*}
    {m : ℕ} (enc : Msg → Fin m → Ciphertext k q N) {σ : Type*}
    (A : ShiftCPAAdversary Msg k q N m σ) : ℝ :=
  |probTrue (shiftCpaExp S χ enc A true) - probTrue (shiftCpaExp S χ enc A false)|

/-- **Definition.** The GLWE distinguisher: shift the challenge samples by `enc(μ_b)`. -/
noncomputable def shiftReduction {Msg : Type*} {m : ℕ} (enc : Msg → Fin m → Ciphertext k q N)
    {σ : Type*} (A : ShiftCPAAdversary Msg k q N m σ) (b : Bool)
    (cs : Fin m → Ciphertext k q N) : PMF Bool :=
  A.choose.bind fun x => A.guess x.1 fun i => shiftCt (enc (if b then x.2.2 else x.2.1) i) (cs i)

/-- **Theorem.** For every shift encoding, the CPA advantage is at most two decision-GLWE
advantages with `m` samples. -/
theorem shiftCpaAdv_le (S : PMF (Secret k q N)) (χ : PMF (Fin N → ℤ)) {Msg : Type*} {m : ℕ}
    (enc : Msg → Fin m → Ciphertext k q N) {σ : Type*} (A : ShiftCPAAdversary Msg k q N m σ) :
    shiftCpaAdv S χ enc A ≤ GLWE.advantage S χ m (shiftReduction enc A true) +
      GLWE.advantage S χ m (shiftReduction enc A false) := by
  have hexp : ∀ b, shiftCpaExp S χ enc A b = (realDist S χ m).bind (shiftReduction enc A b) := by
    intro b
    simp only [shiftCpaExp, realDist, bind_bind]
    rw [PMF.bind_comm]
    congr 1; funext s
    rw [PMF.bind_comm]
    rfl
  have hid : (idealDist (k := k) (q := q) (N := N) m).bind (shiftReduction enc A true) =
      (idealDist m).bind (shiftReduction enc A false) := by
    have e : ∀ b, (idealDist (k := k) (q := q) (N := N) m).bind (shiftReduction enc A b) =
        A.choose.bind fun x => (idealDist m).bind (A.guess x.1) := by
      intro b
      unfold shiftReduction
      rw [PMF.bind_comm]
      congr 1; funext x
      exact idealDist_bind_shift _ (A.guess x.1)
    rw [e, e]
  unfold shiftCpaAdv GLWE.advantage distAdv
  rw [hexp, hexp]
  calc |probTrue ((realDist S χ m).bind (shiftReduction enc A true)) -
        probTrue ((realDist S χ m).bind (shiftReduction enc A false))|
      = |(probTrue ((realDist S χ m).bind (shiftReduction enc A true)) -
          probTrue ((idealDist m).bind (shiftReduction enc A true))) -
        (probTrue ((realDist S χ m).bind (shiftReduction enc A false)) -
          probTrue ((idealDist m).bind (shiftReduction enc A false)))| := by
        rw [hid]; ring_nf
    _ ≤ _ := abs_sub _ _

/-- **Definition.** [CGGI20, Definition 3.1] TRLWE encryption of `μ ∈ (R_q)^m`: shifts
`(0, μ_i)`. -/
noncomputable def trlweEncode {m : ℕ} (μ : Fin m → Rq q N) : Fin m → Ciphertext k q N :=
  fun i => ⟨0, μ i⟩

/-- **Definition.** The gadget row `H_{(i,p)}` as a GLWE ciphertext: `g_p` in column `i`
(column `k` is the body). -/
noncomputable def gadgetCt {ℓ : ℕ} (g : Fin ℓ → Rq q N) (r : Fin (k + 1) × Fin ℓ) : Ciphertext k q N :=
  ⟨fun j => if r.1 = j.castSucc then g r.2 else 0, if r.1 = Fin.last k then g r.2 else 0⟩

/-- **Definition.** [CGGI20, Definition 3.8] TGSW encryption of `μ ∈ R_q`: the `(k+1)ℓ` shifts
`μ · H_r`, rows indexed through `Fin ((k+1) ℓ)`. -/
noncomputable def tgswEncode {ℓ : ℕ} (g : Fin ℓ → Rq q N) (μ : Rq q N) : Fin ((k + 1) * ℓ) → Ciphertext k q N :=
  fun r => let H := gadgetCt g (finProdFinEquiv.symm r)
    ⟨fun j => μ * H.a j, μ * H.b⟩

/-- **Theorem.** TRLWE: CPA advantage `≤` two GLWE advantages. -/
theorem trlweCpaAdv_le (S : PMF (Secret k q N)) (χ : PMF (Fin N → ℤ)) {m : ℕ} {σ : Type*}
    (A : ShiftCPAAdversary (Fin m → Rq q N) k q N m σ) :
    shiftCpaAdv S χ trlweEncode A ≤ GLWE.advantage S χ m (shiftReduction trlweEncode A true) +
      GLWE.advantage S χ m (shiftReduction trlweEncode A false) :=
  shiftCpaAdv_le S χ trlweEncode A

/-- **Theorem.** TGSW: CPA advantage `≤` two GLWE advantages with `(k+1)ℓ` samples. -/
theorem tgswCpaAdv_le (S : PMF (Secret k q N)) (χ : PMF (Fin N → ℤ)) {ℓ : ℕ}
    (g : Fin ℓ → Rq q N) {σ : Type*} (A : ShiftCPAAdversary (Rq q N) k q N ((k + 1) * ℓ) σ) :
    shiftCpaAdv S χ (tgswEncode g) A ≤
      GLWE.advantage S χ ((k + 1) * ℓ) (shiftReduction (tgswEncode g) A true) +
        GLWE.advantage S χ ((k + 1) * ℓ) (shiftReduction (tgswEncode g) A false) :=
  shiftCpaAdv_le S χ (tgswEncode g) A

end TFHE

end FheSchemes
