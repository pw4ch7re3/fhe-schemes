/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.BGV.LinearTransform

/-!
# BGV: baby-step/giant-step evaluation of the diagonal method ([GV23, §4.1])

[GV23, §4.1]: "Halevi and Shoup [28] have proposed a baby-step/giant-step algorithm that is
cheaper. Their idea is to write Equation (15) as a double summation" (`sum_diag_bsgs` in
`Common.DiagonalMethod`). In a good hypercube dimension with generator `g`, the rotation `ρ^v`
is the automorphism `τ_{g^v}` ([GV23, §2.4]). With `v = N₁j + i`:

  `Σ_{v<N₁N₂} κ_v·τ_{g^v}(m) = Σ_{j<N₂} τ_{g^{N₁j}}(Σ_{i<N₁} τ_{g^{-N₁j}}(κ_{N₁j+i})·τ_{g^i}(m))`.

* `homBSGS`: the algorithm on ciphertexts; the inner sums are `homDiag` (baby steps `τ_{g^i}`,
  `i = 1, …, N₁−1`), and giant step `j ≥ 1` is one `homAut` by `g^{N₁j}`; so
  `(N₁ − 1) + (N₂ − 1)` key switches.
* `homBSGS_encrypts`: correctness and noise for any baby-step constants `c'_{j,i}`.
* `diagMsg_eq_sum`, `bsgsDiag`, `bsgsMsg_bsgsDiag`: with the pre-rotated constants
  `c'_{j,i} = τ_{g^{N₁j(o−1)}}(κ_{N₁j+i})`, `o` the order of `g` in `(ℤ/2Nℤ)^×`, the BSGS
  message is the diagonal-method message `Σ_{v<N₁N₂} κ_v·τ_{g^v}(m)`.
-/

namespace FheSchemes.BGV

open PubKeyRLWE Rq NegacyclicRing Finset

variable {Q t N : ℕ} [NeZero N] [NeZero Q] [Fact (1 < Q)] [Fact (1 < t)]

/-- Inner (baby-step) sum `Σ_{i<N₁} c'_{j,i}·τ_{g^i}(ct)` as `homDiag` with `N₁ − 1` rotations. -/
noncomputable def bsgsInner (ω ℓ N₁ : ℕ) (c' : ℕ → ℕ → Rq t N) {g : ℕ} (hg : Odd g)
    (kskB : ℕ → Fin ℓ → Ct Q N) (ct : Ct Q N) (j : ℕ) : Ct Q N :=
  homDiag ω ℓ (c' j) (fun i => g ^ i) (fun _ => hg.pow) kskB ct (N₁ - 1)

/-- **Algorithm** (BSGS, [GV23, §4.1] after Halevi–Shoup). Giant step `j = 0` uses no rotation;
`kskG j` is the key `τ_{g^{N₁j}}(s) → s`, `kskB i` the key `τ_{g^i}(s) → s`. -/
noncomputable def homBSGS (ω ℓ N₁ : ℕ) (c' : ℕ → ℕ → Rq t N) {g : ℕ} (hg : Odd g)
    (kskB kskG : ℕ → Fin ℓ → Ct Q N) (ct : Ct Q N) : ℕ → Ct Q N
  | 0 => bsgsInner ω ℓ N₁ c' hg kskB ct 0
  | n + 1 => add (homBSGS ω ℓ N₁ c' hg kskB kskG ct n)
      (homAut ω ℓ (g ^ (N₁ * (n + 1))) hg.pow (kskG (n + 1))
        (bsgsInner ω ℓ N₁ c' hg kskB ct (n + 1)))

/-- **Definition.** The BSGS message with giant steps `0, …, n`. -/
noncomputable def bsgsMsg (N₁ : ℕ) (c' : ℕ → ℕ → Rq t N) {g : ℕ} (hg : Odd g) (m : Rq t N) :
    ℕ → Rq t N
  | 0 => diagMsg (c' 0) (fun i => g ^ i) (fun _ => hg.pow) m (N₁ - 1)
  | n + 1 => bsgsMsg N₁ c' hg m n + autR (g ^ (N₁ * (n + 1))) hg.pow
      (diagMsg (c' (n + 1)) (fun i => g ^ i) (fun _ => hg.pow) m (N₁ - 1))

/-- **Theorem** ([GV23, §4.1] on BGV ciphertexts). With `K = ℓ·δ·(ω−1)·B_err` and the inner
bound `X = N₁·(δ·t·(B + K) + N·t) + 2(N₁ − 1)` of `homDiag_encrypts`, `homBSGS n ct` encrypts
`bsgsMsg n` with noise `B_n`, `2B_n ≤ (n+1)·(X + 2K) + 2n`. -/
theorem homBSGS_encrypts (ht : Odd t) {δ ω ℓ Berr : ℕ} (hδ : ExpansionBound Q N δ)
    (hω : Q ≤ ω ^ ℓ) (hω0 : 0 < ω) {s : Rq Q N} {aB eB aG eG : ℕ → Fin ℓ → Rq Q N}
    (heB : ∀ i j, infNorm (eB i j) ≤ Berr) (heG : ∀ i j, infNorm (eG i j) ≤ Berr)
    {N₁ : ℕ} (hN₁ : 0 < N₁) (c' : ℕ → ℕ → Rq t N) {g : ℕ} (hg : Odd g) (hcop : g.Coprime N)
    {kskB kskG : ℕ → Fin ℓ → Ct Q N}
    (hkskB : ∀ i, kskB i = KeySwitch.keyGen t ω ℓ (autR (g ^ i) hg.pow s) s (aB i) (eB i))
    (hkskG : ∀ j, kskG j =
      KeySwitch.keyGen t ω ℓ (autR (g ^ (N₁ * j)) hg.pow s) s (aG j) (eG j))
    {m : Rq t N} {ct : Ct Q N} {B : ℕ} (h : Encrypts t s m ct B) :
    ∀ n, ∃ Bn, Encrypts t s (bsgsMsg N₁ c' hg m n) (homBSGS ω ℓ N₁ c' hg kskB kskG ct n) Bn ∧
      2 * Bn ≤ (n + 1) * ((N₁ * (δ * t * (B + ℓ * (δ * (ω - 1) * Berr)) + N * t)
        + 2 * (N₁ - 1)) + 2 * (ℓ * (δ * (ω - 1) * Berr))) + 2 * n := by
  set K := ℓ * (δ * (ω - 1) * Berr)
  set X := N₁ * (δ * t * (B + K) + N * t) + 2 * (N₁ - 1)
  have inner : ∀ j, ∃ Bj, Encrypts t s
      (diagMsg (c' j) (fun i => g ^ i) (fun _ => hg.pow) m (N₁ - 1))
      (bsgsInner ω ℓ N₁ c' hg kskB ct j) Bj ∧ 2 * Bj ≤ X := by
    intro j
    obtain ⟨Bj, hBj, hle⟩ := homDiag_encrypts ht hδ hω hω0 heB (c' j) (fun _ => hg.pow)
      (fun i => Nat.Coprime.pow_left i hcop) hkskB h (N₁ - 1)
    refine ⟨Bj, hBj, ?_⟩
    have : N₁ - 1 + 1 = N₁ := Nat.sub_add_cancel hN₁
    rw [this] at hle
    exact hle
  intro n
  induction n with
  | zero =>
      obtain ⟨Bj, hBj, hle⟩ := inner 0
      refine ⟨Bj, hBj, ?_⟩
      simp only [zero_add, one_mul, mul_zero, add_zero]
      omega
  | succ n ih =>
      obtain ⟨Bn, hBn, hBnle⟩ := ih
      obtain ⟨Bj, hBj, hle⟩ := inner (n + 1)
      have ha := homAut_encrypts ht hδ hω hω0 (k := g ^ (N₁ * (n + 1))) hg.pow
        (Nat.Coprime.pow_left _ hcop)
        (a := aG (n + 1)) (heG (n + 1)) hBj
      rw [← hkskG (n + 1)] at ha
      refine ⟨Bn + (Bj + K) + 1, add_encrypts hBn ha, ?_⟩
      have e1 : (n + 1 + 1) * (X + 2 * K) + 2 * (n + 1)
          = ((n + 1) * (X + 2 * K) + 2 * n) + (X + 2 * K) + 2 := by ring
      rw [e1]
      omega

omit [NeZero N] [NeZero Q] [Fact (1 < Q)] [Fact (1 < t)] in
/-- `diagMsg n = Σ_{v≤n} κ_v·τ_{k_v}(m)` when `k_0 ≡ 1 (mod 2N)` (`τ_{k_0} = id`). -/
theorem diagMsg_eq_sum (κ : ℕ → Rq t N) {k : ℕ → ℕ} (hk : ∀ v, Odd (k v))
    (hk0 : k 0 % (2 * N) = 1) (m : Rq t N) :
    ∀ n, diagMsg κ k hk m n = ∑ v ∈ range (n + 1), κ v * autR (k v) (hk v) m
  | 0 => by simp [diagMsg, autR_eq_self_of_mod (hk 0) hk0]
  | n + 1 => by rw [diagMsg, diagMsg_eq_sum κ hk hk0 m n, sum_range_succ _ (n + 1)]

omit [NeZero Q] [Fact (1 < Q)] [Fact (1 < t)] in
/-- `bsgsMsg n = Σ_{j≤n} τ_{g^{N₁j}}(Σ_{i<N₁} c'_{j,i}·τ_{g^i}(m))`. -/
theorem bsgsMsg_eq_sum {N₁ : ℕ} (hN₁ : 0 < N₁) (c' : ℕ → ℕ → Rq t N) {g : ℕ} (hg : Odd g)
    (m : Rq t N) :
    ∀ n, bsgsMsg N₁ c' hg m n = ∑ j ∈ range (n + 1), autR (g ^ (N₁ * j)) hg.pow
      (∑ i ∈ range N₁, c' j i * autR (g ^ i) hg.pow m) := by
  have h2N : 1 % (2 * N) = 1 := Nat.mod_eq_of_lt (by have := NeZero.pos N; omega)
  have hd : ∀ j, diagMsg (c' j) (fun i => g ^ i) (fun _ => hg.pow) m (N₁ - 1)
      = ∑ i ∈ range N₁, c' j i * autR (g ^ i) hg.pow m := by
    intro j
    rw [diagMsg_eq_sum (c' j) (fun _ => hg.pow) (by simpa using h2N) m (N₁ - 1),
      Nat.sub_add_cancel hN₁]
  intro n
  induction n with
  | zero =>
      rw [bsgsMsg, hd, sum_range_one, autR_eq_self_of_mod _ (by simp [h2N])]
  | succ n ih => rw [bsgsMsg, ih, hd, sum_range_succ _ (n + 1)]

omit [NeZero N] [NeZero Q] [Fact (1 < Q)] [Fact (1 < t)] in
/-- `Σ_{v<N₁N₂} f v = Σ_{j<N₂} Σ_{i<N₁} f (N₁j + i)`. -/
lemma sum_range_mul_split {M : Type*} [AddCommMonoid M] (N₁ N₂ : ℕ) (f : ℕ → M) :
    ∑ v ∈ range (N₁ * N₂), f v = ∑ j ∈ range N₂, ∑ i ∈ range N₁, f (N₁ * j + i) := by
  induction N₂ with
  | zero => simp
  | succ N₂ ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- The order `o` of `g` in `(ℤ/2Nℤ)^×`. -/
noncomputable def unitOrder (g : ℕ) (hc : g.Coprime (2 * N)) : ℕ :=
  orderOf (ZMod.unitOfCoprime g hc)

omit [NeZero Q] [Fact (1 < Q)] [Fact (1 < t)] in
lemma pow_unitOrder_mod (g : ℕ) (hc : g.Coprime (2 * N)) (a : ℕ) :
    g ^ (unitOrder (N := N) g hc * a) % (2 * N) = 1 := by
  have h2N : 1 < 2 * N := by have := NeZero.pos N; omega
  have hu := pow_orderOf_eq_one (ZMod.unitOfCoprime g hc)
  have : ((g ^ (unitOrder (N := N) g hc * a) : ℕ) : ZMod (2 * N)) = ((1 : ℕ) : ZMod (2 * N)) := by
    rw [Nat.cast_pow, pow_mul, Nat.cast_one]
    have h1 := congrArg (fun u : (ZMod (2 * N))ˣ => ((u : ZMod (2 * N)))) hu
    simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at h1
    rw [unitOrder, h1, one_pow]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h2N] at this
  exact this

/-- **Definition** (pre-rotated constants `τ_{g^{-N₁j}}(κ_{N₁j+i})`, [GV23, §4.1]):
`τ_{g^{N₁j(o−1)}}(κ_{N₁j+i})`. -/
noncomputable def bsgsDiag (N₁ : ℕ) (κ : ℕ → Rq t N) {g : ℕ} (hg : Odd g)
    (hc : g.Coprime (2 * N)) (j i : ℕ) : Rq t N :=
  autR (g ^ (N₁ * j * (unitOrder (N := N) g hc - 1))) hg.pow (κ (N₁ * j + i))

omit [NeZero Q] [Fact (1 < Q)] [Fact (1 < t)] in
/-- **Theorem** (BSGS computes Eq. (15), [GV23, §4.1]). With the pre-rotated constants,
`bsgsMsg (N₂ − 1) = Σ_{v<N₁N₂} κ_v·τ_{g^v}(m)`. -/
theorem bsgsMsg_bsgsDiag {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (κ : ℕ → Rq t N) {g : ℕ}
    (hg : Odd g) (hc : g.Coprime (2 * N)) (m : Rq t N) :
    bsgsMsg N₁ (bsgsDiag N₁ κ hg hc) hg m (N₂ - 1)
      = ∑ v ∈ range (N₁ * N₂), κ v * autR (g ^ v) hg.pow m := by
  have ho : 0 < unitOrder (N := N) g hc := orderOf_pos _
  rw [bsgsMsg_eq_sum hN₁, Nat.sub_add_cancel hN₂, sum_range_mul_split]
  refine sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  have e : N₁ * j + N₁ * j * (unitOrder (N := N) g hc - 1)
      = unitOrder (N := N) g hc * (N₁ * j) := by
    obtain ⟨d, hd⟩ : ∃ d, unitOrder (N := N) g hc = d + 1 := ⟨_, (Nat.sub_add_cancel ho).symm⟩
    rw [hd, Nat.add_sub_cancel]; ring
  rw [map_mul, bsgsDiag, autR_autR, autR_autR]
  congr 1
  · rw [autR_congr ((pow_add g _ _).symm.trans (congrArg (g ^ ·) e)) _ hg.pow,
      autR_eq_self_of_mod _ (pow_unitOrder_mod g hc _)]
  · rw [autR_congr (pow_add g _ _).symm _ hg.pow]

end FheSchemes.BGV
