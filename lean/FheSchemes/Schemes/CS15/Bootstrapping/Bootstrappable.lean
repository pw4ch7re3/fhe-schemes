/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Schemes.CS15.Bootstrapping.DecApprox
import FheSchemes.Schemes.CS15.Bootstrapping.DecCircuit
import FheSchemes.Schemes.CS15.Bootstrapping.EvalCirc

/-!
# SHE is bootstrappable ([CS15, §4.3])

"By Theorem 4 and [23], SHE is bootstrappable and may be turned into a fully homomorphic
encryption scheme when `η − ρ = Ω(log² γ)`. For bootstrapping we publish encryptions of
`z_i`'s as a bootstrapping key."

Modelling (Gentry's framework, `Common/Crypto/Bootstrappable`).
* The secret key is `p`; its bit encoding is the `γ + 3` bits of `Z = ⌊2^{γ+η+1}/p⌋`, so
  `z = Z/2^{γ+η}` approximates `2/p` within `2^{−(γ+η)}` (`zKey_approx`). (Its top `η − 2`
  fractional bits are zero, as the paper notes; `Z < 2^{γ+2}` for `p ≥ 2^{η−1}`.)
* A ciphertext is encoded by the `γ` bits of `|c|` (ciphertexts are centered mod `x_0`, so
  `|c| ≤ x_0/2 < 2^γ`).
* Decryption is the circuit's function `decZ p c = [⌊|c| z⌉]_2`
  (on the encodings, so Definition 2.5's identities hold for all ciphertexts). It agrees
  with AHE.Dec (`[⌊2c/p⌉]_2`) on every ciphertext of small noise (`decZ_eq`, `decZ_eq_dec`).
* The key pairs are those with the invariants Theorem 4 needs (`ValidKey`; `|y_{i,j}| ≤ x_0`
  and `p ≥ 2^{η−1}`, see `Theorem4.lean`).

Results.
* `bootstrappable`: with `F − 1 ≤ 2^k` (`F = γ + η`), the augmented decryption circuits have
  depth `≤ L_D = 3·lv γ + 2k + 6 = O(log γ)` and SHE is bootstrappable once
  `4 R_{L_D} + 7 ≤ 2^{η−1}` (Theorem 4's recurrence);
* `bootstrappable_of_le`: the closed-form condition
  `2^ρ·32·(2(γ − η + 6))^{L_D}·(2τ + γ²/(γ − η + 6)) ≤ 2^η`, i.e.
  `η − ρ ≥ L_D(1 + log(γ − η + 6)) + 5 + log(2τ + γ²/(γ − η + 6))`; since `L_D = O(log γ)`
  this is `η − ρ = Ω(log² γ)` as in the paper;
* `fhe_correct`: Gentry's `E^(d)` built from SHE evaluates every circuit of depth `≤ d`
  correctly ([CS15, §4.3] "may be turned into a fully homomorphic encryption scheme").
-/

namespace FheSchemes.CS15

open Bootstrap BCirc CarrySave

/-- The bootstrapping key value `Z = ⌊2^{γ+η+1}/p⌋` (`z = Z/2^{γ+η} ≈ 2/p`). -/
def zKey (γ η p : ℕ) : ℕ := 2 ^ (γ + η + 1) / p

lemma zKey_lt {γ η p : ℕ} (hp : 2 ^ (η - 1) ≤ p) (hη : 1 ≤ η) : zKey γ η p < 2 ^ (γ + 3) := by
  have h0 : 0 < 2 ^ (η - 1) := by positivity
  calc zKey γ η p ≤ 2 ^ (γ + η + 1) / 2 ^ (η - 1) := Nat.div_le_div_left hp h0
    _ = 2 ^ (γ + 2) := by
      rw [Nat.pow_div (by omega) (by norm_num)]; congr 1; omega
    _ < 2 ^ (γ + 3) := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- `z = Z/2^{γ+η}` is within `2^{−(γ+η)}` of `2/p`. -/
lemma zKey_approx {γ η p : ℕ} (hp : 0 < p) :
    |((zKey γ η p : ℕ) : ℚ) / 2 ^ (γ + η) - 2 / p| < 1 / 2 ^ (γ + η) := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have hd := Nat.div_add_mod (2 ^ (γ + η + 1)) p
  have hm := Nat.mod_lt (2 ^ (γ + η + 1)) hp
  set Z := zKey γ η p
  set R := 2 ^ (γ + η + 1) % p
  have hdq : (p : ℚ) * Z + R = 2 ^ (γ + η + 1) := by exact_mod_cast hd
  have hmq : (R : ℚ) < p := by exact_mod_cast hm
  have h2 : (2 : ℚ) / p = (Z + R / p) / 2 ^ (γ + η) := by
    field_simp; rw [pow_succ] at hdq; linarith
  rw [h2, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ (γ + η))]
  apply div_lt_div_of_pos_right _ (by positivity)
  rw [show (Z : ℚ) - (Z + R / p) = -(R / p) by ring, abs_neg,
    abs_of_nonneg (by positivity), div_lt_one hpq]
  exact hmq

/-- `⌊N/2^F⌉ = ⌊(N + 2^{F−1})/2^F⌋` for `F ≥ 1`. -/
lemma round_div_two_pow (N F : ℕ) (hF : 1 ≤ F) :
    round ((N : ℚ) / 2 ^ F) = (((N + 2 ^ (F - 1)) / 2 ^ F : ℕ) : ℤ) := by
  have hu : (2 : ℕ) ^ F = 2 * 2 ^ (F - 1) := by rw [← pow_succ']; congr 1; omega
  have hpos : 0 < 2 ^ F := by positivity
  have h1 := Nat.div_mul_le_self (N + 2 ^ (F - 1)) (2 ^ F)
  have h2 := Nat.lt_div_mul_add hpos (a := N + 2 ^ (F - 1))
  have hFq : (2 : ℚ) ^ F = 2 * 2 ^ (F - 1) := by exact_mod_cast hu
  have hFp : (0 : ℚ) < 2 ^ F := by positivity
  set q := (N + 2 ^ (F - 1)) / 2 ^ F
  have h1q : (q : ℚ) * 2 ^ F ≤ N + 2 ^ (F - 1) := by exact_mod_cast h1
  have h2q : (N : ℚ) + 2 ^ (F - 1) < q * 2 ^ F + 2 ^ F := by exact_mod_cast h2
  have e : (N : ℚ) / 2 ^ F + 1 / 2 = (N + 2 ^ (F - 1)) / 2 ^ F := by
    rw [hFq]; field_simp
  rw [round_eq, e, Int.floor_eq_iff]
  push_cast
  constructor
  · rw [le_div_iff₀ hFp]; linarith
  · rw [div_lt_iff₀ hFp]; linarith

/-- **Algorithm** (decryption by the circuit, [CS15, §4.3]): `[⌊|c| z⌉]_2` with
`z = Z/2^{γ+η}`, computed on the `γ`-bit encoding of `|c|` and the `(γ+3)`-bit encoding of
`Z`. -/
def decZ (γ η p : ℕ) (c : ℤ) : ZMod 2 :=
  (((c.natAbs % 2 ^ γ * (zKey γ η p % 2 ^ (γ + 3)) + 2 ^ (γ + η - 1)) / 2 ^ (γ + η) : ℕ) :
    ZMod 2)

/-- **`decZ` decrypts** every ciphertext `c` of an `m` with `|c| < 2^γ` and noise
`(2|r| + 3)/p + 2^{−η} ≤ 1/2`. -/
theorem decZ_eq {γ η p : ℕ} (hη : 1 ≤ η) (hp : 2 ^ (η - 1) ≤ p) {c r : ℤ} {m : ZMod 2}
    (hc : IsEncOf p c r m) (hcγ : |c| < 2 ^ γ)
    (hr : (2 * |(r : ℚ)| + 3) / p + 1 / 2 ^ η ≤ 1 / 2) : decZ γ η p c = m := by
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hN : c.natAbs < 2 ^ γ := by
    have : ((c.natAbs : ℕ) : ℤ) < 2 ^ γ := by rw [Int.natCast_natAbs]; exact hcγ
    exact_mod_cast this
  rw [decZ, Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt (zKey_lt hp hη)]
  have := round_natAbs_mul_approx hp0 (zKey_approx (γ := γ) (η := η) hp0) hc hcγ hr
  rw [Int.cast_natCast, ← mul_div_assoc, ← Nat.cast_mul, round_div_two_pow _ _ (by omega),
    Int.cast_natCast] at this
  exact this

/-- **`decZ` agrees with AHE.Dec** (`[⌊2c/p⌉]_2`) under the same conditions. -/
theorem decZ_eq_dec {γ η p : ℕ} (hη : 1 ≤ η) (hp : 2 ^ (η - 1) ≤ p) {c r : ℤ} {m : ZMod 2}
    (hc : IsEncOf p c r m) (hcγ : |c| < 2 ^ γ)
    (hr : (2 * |(r : ℚ)| + 3) / p + 1 / 2 ^ η ≤ 1 / 2) : decZ γ η p c = dec p c := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast lt_of_lt_of_le (by positivity) hp
  rw [decZ_eq hη hp hc hcγ hr, dec_correct (by exact_mod_cast hp0) hc]
  have h1 : (2 * |(r : ℚ)| + 3) / p ≤ 1 / 2 := by
    have : (0 : ℚ) < 1 / 2 ^ η := by positivity
    linarith
  rw [div_le_iff₀ hp0] at h1
  linarith

/-- **Definition** (key pairs: the invariants of Theorem 4). -/
def ValidKey {τ : ℕ} [NeZero τ] (ρ η γ : ℕ) (pk : PublicKey τ × (Fin γ → Fin γ → ℤ)) (p : ℕ) :
    Prop :=
  KeyInv ρ p pk.1 ∧ 2 ^ (η - 1) ≤ p ∧ (2 * τ + 1) * 2 ^ ρ ≤ p ∧ pk.1.x0 < 2 ^ (γ + 1) ∧
    ∃ qs rs : Fin γ → Fin γ → ℤ, (∀ i j, |rs i j| < 2 ^ ρ) ∧ pk.2 = multKey p qs rs ∧
      ∀ i j, |pk.2 i j| ≤ pk.1.x0

/-- **Definition** (SHE as a homomorphic bit encryption scheme): public key `(pk, y)`, secret
key `p`, ciphertexts `ℤ`, coins the subset `S`, binary circuits, Eval = `evalC`, Dec = `decZ`. -/
noncomputable def she (τ : ℕ) [NeZero τ] (ρ η γ : ℕ) : BitHE where
  PK := PublicKey τ × (Fin γ → Fin γ → ℤ)
  SK := ℕ
  Ct := ℤ
  Coins := Finset (Fin τ)
  Circ := BCirc
  run := fun C m => C.run m
  Valid := ValidKey ρ η γ
  enc := fun pk m S => enc pk.1 m S
  dec := decZ γ η
  eval := fun pk _ C cts => evalC pk.1.x0 pk.2 C cts

/-- Input wiring of the augmented circuits: `Z` bits, then `c₁` bits, then `c₂` bits. -/
def zIn (γ : ℕ) (i : Fin (γ + 3)) : Fin (γ + 3 + γ + γ) := Fin.castAdd γ (Fin.castAdd γ i)
/-- See `zIn`. -/
def c1In (γ : ℕ) (j : Fin γ) : Fin (γ + 3 + γ + γ) := Fin.castAdd γ (Fin.natAdd (γ + 3) j)
/-- See `zIn`. -/
def c2In (γ : ℕ) (j : Fin γ) : Fin (γ + 3 + γ + γ) := Fin.natAdd (γ + 3 + γ) j

lemma run_decC_c1 {γ η : ℕ} (hF : 2 ≤ γ + η) (p : ℕ) (c₁ c₂ : ℤ) :
    (decC (γ + η) (zIn γ) (c1In γ)).run
      (Fin.append (Fin.append (natBits (γ + 3) (zKey γ η p)) (natBits γ c₁.natAbs))
        (natBits γ c₂.natAbs)) = decZ γ η p c₁ := by
  rw [run_decC _ _ _ hF]
  have hz : (Fin.append (Fin.append (natBits (γ + 3) (zKey γ η p)) (natBits γ c₁.natAbs))
      (natBits γ c₂.natAbs)) ∘ zIn γ = natBits (γ + 3) (zKey γ η p) := by
    funext i; simp [zIn, Fin.append_left]
  have hc : (Fin.append (Fin.append (natBits (γ + 3) (zKey γ η p)) (natBits γ c₁.natAbs))
      (natBits γ c₂.natAbs)) ∘ c1In γ = natBits γ c₁.natAbs := by
    funext i; simp [c1In, Fin.append_left, Fin.append_right]
  rw [hz, hc, bitsVal_natBits, bitsVal_natBits]; rfl

lemma run_decC_c2 {γ η : ℕ} (hF : 2 ≤ γ + η) (p : ℕ) (c₁ c₂ : ℤ) :
    (decC (γ + η) (zIn γ) (c2In γ)).run
      (Fin.append (Fin.append (natBits (γ + 3) (zKey γ η p)) (natBits γ c₁.natAbs))
        (natBits γ c₂.natAbs)) = decZ γ η p c₂ := by
  rw [run_decC _ _ _ hF]
  have hz : (Fin.append (Fin.append (natBits (γ + 3) (zKey γ η p)) (natBits γ c₁.natAbs))
      (natBits γ c₂.natAbs)) ∘ zIn γ = natBits (γ + 3) (zKey γ η p) := by
    funext i; simp [zIn, Fin.append_left]
  have hc : (Fin.append (Fin.append (natBits (γ + 3) (zKey γ η p)) (natBits γ c₁.natAbs))
      (natBits γ c₂.natAbs)) ∘ c2In γ = natBits γ c₂.natAbs := by
    funext i; simp [c2In, Fin.append_right]
  rw [hz, hc, bitsVal_natBits, bitsVal_natBits]; rfl

/-- **Definition 2.5 for SHE** ([CS15, §4.3]): the augmented decryption circuits
`D_add = decC(z, c₁) + decC(z, c₂)` and `D_mul = decC(z, c₁) · decC(z, c₂)`. -/
noncomputable def decCircuit (τ : ℕ) [NeZero τ] (ρ η γ : ℕ) (hF : 2 ≤ γ + η) :
    DecCircuit (she τ ρ η γ) where
  ℓ := γ + 3
  n := γ
  skBits := fun p => natBits (γ + 3) (zKey γ η p)
  ctBits := fun c => natBits γ c.natAbs
  Dadd := BCirc.add (decC (γ + η) (zIn γ) (c1In γ)) (decC (γ + η) (zIn γ) (c2In γ))
  Dmul := BCirc.mul (decC (γ + η) (zIn γ) (c1In γ)) (decC (γ + η) (zIn γ) (c2In γ))
  run_Dadd := fun p c₁ c₂ => by
    show (BCirc.add _ _).run _ = _
    rw [run_add, run_decC_c1 hF p c₁ c₂, run_decC_c2 hF p c₁ c₂]; rfl
  run_Dmul := fun p c₁ c₂ => by
    show (BCirc.mul _ _).run _ = _
    rw [run_mul, run_decC_c1 hF p c₁ c₂, run_decC_c2 hF p c₁ c₂]; rfl

/-- **Depth of the augmented decryption circuits**: `≤ 3·lv γ + 2k + 6` when
`γ + η − 1 ≤ 2^k`. -/
theorem depth_decCircuit_le (τ : ℕ) [NeZero τ] (ρ η γ : ℕ) (hF : 2 ≤ γ + η) {k : ℕ}
    (hk : γ + η - 1 ≤ 2 ^ k) :
    (decCircuit τ ρ η γ hF).Dadd.depth ≤ 3 * lv γ + 2 * k + 6 ∧
      (decCircuit τ ρ η γ hF).Dmul.depth ≤ 3 * lv γ + 2 * k + 6 := by
  have h1 := depth_decC_le (zIn γ) (c1In γ) hF hk
  have h2 := depth_decC_le (zIn γ) (c2In γ) hF hk
  constructor
  · show (BCirc.add (decC (γ + η) (zIn γ) (c1In γ)) (decC (γ + η) (zIn γ) (c2In γ))).depth ≤ _
    simp only [depth_add]; omega
  · show (BCirc.mul (decC (γ + η) (zIn γ) (c1In γ)) (decC (γ + η) (zIn γ) (c2In γ))).depth ≤ _
    simp only [depth_mul]; omega

/-- The noise bound `R_L` of Theorem 4 with `K = γ²` (from `|y_{i,j}| ≤ x_0`). -/
def bootNoise (τ ρ η γ : ℕ) (L : ℕ) : ℚ :=
  noiseBound ((2 * τ + 1 / 2) * (2 ^ ρ - 1) + 1 / 2) ((γ : ℚ) - η + 6)
    (γ ^ 2 * (2 ^ ρ - 1 / 2) + ((γ : ℚ) - η + 6) + (γ : ℚ) ^ 2 * (2 ^ ρ - 1)) L

/-- The correctness core: under a valid key, `D` evaluated by SHE on fresh encryptions
decrypts (by `decZ`) to `D(m)`, for every circuit `D` with `4 R_{depth D} + 7 ≤ 2^{η−1}`. -/
theorem evalC_decZ {τ : ℕ} [NeZero τ] {ρ η γ : ℕ} (hη : 2 ≤ η) (hηγ : η ≤ γ + 2) (hγ : 1 ≤ γ)
    {pk : PublicKey τ × (Fin γ → Fin γ → ℤ)} {p : ℕ} (hv : ValidKey ρ η γ pk p) {s : ℕ}
    (D : BCirc s) (hN : 4 * bootNoise τ ρ η γ D.depth + 7 ≤ 2 ^ (η - 1))
    (m : Fin s → ZMod 2) (S : Fin s → Finset (Fin τ)) :
    decZ γ η p (evalC pk.1.x0 pk.2 D fun o => enc pk.1 (m o) (S o)) = D.run m := by
  obtain ⟨hk, hp, hpB, hx0γ, qs, rs, hrs, hy, hY⟩ := hv
  obtain ⟨y1, y2⟩ := pk
  simp only at hk hp hpB hx0γ hy hY ⊢
  subst hy
  have hx0 : (0 : ℚ) < y1.x0 := by
    obtain ⟨q1, r1, h1, ⟨t, ht⟩, hq1, hr1⟩ := hk.odd1
    have := hk.le_x0 0
    have ht0 : 0 ≤ t := by omega
    have hpB' : (2 * τ + 1) * (2 : ℤ) ^ ρ ≤ p := by exact_mod_cast hpB
    rw [h1, ht] at this; rw [abs_lt] at hr1
    have : (0 : ℤ) < y1.x0 := by
      nlinarith [mul_nonneg ht0 (Nat.cast_nonneg (α := ℤ) p), pow_pos (two_pos (α := ℤ)) ρ]
    exact_mod_cast this
  have hpq : (2 : ℚ) ^ (η - 1) ≤ p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < 2 ^ (η - 1) := by positivity
  have hR : bootNoise τ ρ η γ D.depth < p / 4 - 1 / 2 := by linarith
  obtain ⟨r, hr, hrb, h1, h2⟩ := evalC_noise (Y := y1.x0) (K := γ ^ 2) hk hη hηγ hγ hp hpB hx0γ
    hrs (fun i j => by exact_mod_cast hY i j) (by positivity) (fun k hk' => by
      have h1 : 2 * |(k : ℚ)| ≤ 1 + 2 * γ ^ 2 := by
        have : 2 * |(k : ℚ)| * y1.x0 ≤ (1 + 2 * γ ^ 2) * y1.x0 := by linarith
        exact le_of_mul_le_mul_right this hx0
      have : 2 * |k| ≤ 1 + 2 * (γ : ℤ) ^ 2 := by exact_mod_cast h1
      have : |k| ≤ (γ : ℤ) ^ 2 := by omega
      exact_mod_cast this) m S D hR
  refine decZ_eq (by omega) hp hr ?_ ?_
  · rw [abs_lt]; constructor <;> nlinarith [pow_succ (2 : ℤ) γ]
  · have hrb' : 2 * |(r : ℚ)| + 3 ≤ 2 * bootNoise τ ρ η γ D.depth + 3 := by
      have := hrb; unfold bootNoise; linarith
    have hη2 : (2 : ℚ) ^ η = 2 * 2 ^ (η - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hp0 : (0 : ℚ) < p := by linarith
    calc (2 * |(r : ℚ)| + 3) / p + 1 / 2 ^ η
        ≤ (2 * bootNoise τ ρ η γ D.depth + 3) / 2 ^ (η - 1) + 1 / (2 * 2 ^ (η - 1)) := by
          rw [hη2]
          gcongr
          · linarith [abs_nonneg (r : ℚ)]
      _ = (4 * bootNoise τ ρ η γ D.depth + 7) / (2 * 2 ^ (η - 1)) := by field_simp; ring
      _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith

/-- **SHE is bootstrappable** ([CS15, §4.3]): with `γ + η − 1 ≤ 2^k`, if
`4 R_{L_D} + 7 ≤ 2^{η−1}` for `L_D = 3·lv γ + 2k + 6` (the depth of the augmented decryption
circuits, `O(log γ)`), then SHE correctly evaluates `D_add` and `D_mul`. -/
theorem bootstrappable (τ : ℕ) [NeZero τ] {ρ η γ : ℕ} (hη : 2 ≤ η) (hηγ : η ≤ γ + 2)
    (hγ : 1 ≤ γ) {k : ℕ} (hk : γ + η - 1 ≤ 2 ^ k)
    (hN : 4 * bootNoise τ ρ η γ (3 * lv γ + 2 * k + 6) + 7 ≤ 2 ^ (η - 1)) :
    Bootstrappable (she τ ρ η γ) (decCircuit τ ρ η γ (by omega)) := by
  obtain ⟨hda, hdm⟩ := depth_decCircuit_le τ ρ η γ (by omega) hk
  have hmono : ∀ {d : ℕ}, d ≤ 3 * lv γ + 2 * k + 6 →
      bootNoise τ ρ η γ d ≤ bootNoise τ ρ η γ (3 * lv γ + 2 * k + 6) := fun hd => by
    unfold bootNoise
    have hA : (1 : ℚ) ≤ (γ : ℚ) - η + 6 := by
      have : (η : ℚ) ≤ γ + 2 := by exact_mod_cast hηγ
      linarith
    have hB : (1 : ℚ) ≤ 2 ^ ρ := one_le_pow₀ (by norm_num)
    refine noiseBound_le_of_le ?_ hA ?_ hd
    · have : (0 : ℚ) ≤ (2 * τ + 1 / 2) * (2 ^ ρ - 1) := mul_nonneg (by positivity) (by linarith)
      linarith
    · have : (0 : ℚ) ≤ γ ^ 2 * (2 ^ ρ - 1 / 2) := mul_nonneg (by positivity) (by linarith)
      have : (0 : ℚ) ≤ (γ : ℚ) ^ 2 * (2 ^ ρ - 1) := mul_nonneg (by positivity) (by linarith)
      linarith
  constructor
  · intro pk p hv m S
    exact evalC_decZ hη hηγ hγ hv _ (le_trans (by linarith [hmono hda]) hN) m S
  · intro pk p hv m S
    exact evalC_decZ hη hηγ hγ hv _ (le_trans (by linarith [hmono hdm]) hN) m S

/-- The closed form of Theorem 4's recurrence (as in the proof of `theorem_4`):
`R_L + 1/2 ≤ 2·2^ρ·(2A)^L·(2τ + γ²/A)`, `A = γ − η + 6`. -/
lemma bootNoise_le (τ : ℕ) [NeZero τ] {ρ η γ : ℕ} (hηγ : η ≤ γ + 2) (hγ : 3 ≤ γ) (L : ℕ) :
    bootNoise τ ρ η γ L + 1 / 2 ≤
      2 * 2 ^ ρ * (2 * ((γ : ℚ) - η + 6)) ^ L * (2 * τ + γ ^ 2 / ((γ : ℚ) - η + 6)) := by
  set A : ℚ := (γ : ℚ) - η + 6 with hAdef
  set B : ℚ := 2 ^ ρ with hBdef
  have hB : (1 : ℚ) ≤ B := one_le_pow₀ (by norm_num)
  have hτ : (1 : ℚ) ≤ τ := by exact_mod_cast NeZero.one_le
  have hγq : (3 : ℚ) ≤ γ := by exact_mod_cast hγ
  have hA : (4 : ℚ) ≤ A := by
    have : (η : ℚ) ≤ γ + 2 := by exact_mod_cast hηγ
    simp only [hAdef]; have : (0 : ℚ) ≤ η := by positivity
    linarith
  set C : ℚ := γ ^ 2 * (B - 1 / 2) + A + γ ^ 2 * (B - 1) with hCdef
  set R0 : ℚ := (2 * τ + 1 / 2) * (B - 1) + 1 / 2 with hR0def
  show noiseBound R0 A C L + 1 / 2 ≤ 2 * B * (2 * A) ^ L * (2 * τ + γ ^ 2 / A)
  rw [noiseBound_eq (by linarith)]
  have hC0 : 0 < C := by
    simp only [hCdef]
    have : (0 : ℚ) ≤ γ ^ 2 * (B - 1) := mul_nonneg (by positivity) (by linarith)
    have : (0 : ℚ) ≤ γ ^ 2 * (B - 1 / 2) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hAγ : A ≤ 3 / 2 * γ ^ 2 := by
    simp only [hAdef]; have : (0 : ℚ) ≤ η := by positivity
    nlinarith
  have hC : C ≤ 2 * γ ^ 2 * B := by simp only [hCdef]; nlinarith
  have hD : C / (2 * A - 1) ≤ 2 * γ ^ 2 * B / A := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have : 0 ≤ 2 * γ ^ 2 * B := by positivity
    nlinarith
  have hD0 : 0 < C / (2 * A - 1) := div_pos hC0 (by linarith)
  have hR0 : R0 ≤ (2 * τ + 1 / 2) * B := by simp only [hR0def]; nlinarith
  have hpow : (1 : ℚ) ≤ (2 * A) ^ L := one_le_pow₀ (by linarith)
  have hsum : R0 + C / (2 * A - 1) ≤ (2 * τ + 1 / 2) * B + 2 * γ ^ 2 * B / A := by linarith
  have hfin : ((2 * τ + 1 / 2) * B + 2 * γ ^ 2 * B / A) * (2 * A) ^ L + 1 / 2
      ≤ 2 * B * (2 * A) ^ L * (2 * τ + γ ^ 2 / A) := by
    have e : 2 * B * (2 * A) ^ L * (2 * τ + γ ^ 2 / A)
        = ((2 * τ + 1 / 2) * B + 2 * γ ^ 2 * B / A) * (2 * A) ^ L
          + (2 * τ - 1 / 2) * B * (2 * A) ^ L := by ring
    rw [e]
    have : (3 / 2 : ℚ) ≤ (2 * τ - 1 / 2) * B * (2 * A) ^ L := by
      have h1 : (3 / 2 : ℚ) ≤ 2 * τ - 1 / 2 := by linarith
      calc (3 / 2 : ℚ) = 3 / 2 * 1 * 1 := by ring
        _ ≤ (2 * τ - 1 / 2) * B * (2 * A) ^ L := by gcongr
    linarith
  have hmono : (R0 + C / (2 * A - 1)) * (2 * A) ^ L
      ≤ ((2 * τ + 1 / 2) * B + 2 * γ ^ 2 * B / A) * (2 * A) ^ L :=
    mul_le_mul_of_nonneg_right hsum (by positivity)
  linarith

/-- **SHE is bootstrappable when `η − ρ = Ω(log² γ)`** ([CS15, §4.3]): with
`L_D = 3·lv γ + 2k + 6` (`γ + η − 1 ≤ 2^k`; `lv γ ≤ ⌈log_{3/2} γ⌉`, so `L_D = O(log γ)`), the
condition `2^ρ·32·(2(γ − η + 6))^{L_D}·(2τ + γ²/(γ − η + 6)) ≤ 2^η`, i.e.
`η − ρ ≥ L_D(1 + log(γ − η + 6)) + 5 + log(2τ + γ²/(γ − η + 6))`, suffices. -/
theorem bootstrappable_of_le (τ : ℕ) [NeZero τ] {ρ η γ : ℕ} (hη : 2 ≤ η) (hηγ : η ≤ γ + 2)
    (hγ : 3 ≤ γ) {k : ℕ} (hk : γ + η - 1 ≤ 2 ^ k)
    (hcond : (2 : ℚ) ^ ρ * 32 * (2 * ((γ : ℚ) - η + 6)) ^ (3 * lv γ + 2 * k + 6) *
      (2 * τ + γ ^ 2 / ((γ : ℚ) - η + 6)) ≤ 2 ^ η) :
    Bootstrappable (she τ ρ η γ) (decCircuit τ ρ η γ (by omega)) := by
  refine bootstrappable τ hη hηγ (by omega) hk ?_
  have h := bootNoise_le τ (ρ := ρ) hηγ hγ (3 * lv γ + 2 * k + 6)
  set X := (2 : ℚ) ^ ρ * (2 * ((γ : ℚ) - η + 6)) ^ (3 * lv γ + 2 * k + 6) *
    (2 * τ + γ ^ 2 / ((γ : ℚ) - η + 6))
  have hA : (4 : ℚ) ≤ (γ : ℚ) - η + 6 := by
    have : (η : ℚ) ≤ γ + 2 := by exact_mod_cast hηγ
    linarith
  have hX : (2 : ℚ) ≤ X := by
    have hτ : (1 : ℚ) ≤ τ := by exact_mod_cast NeZero.one_le
    have h1 : (1 : ℚ) ≤ 2 ^ ρ := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℚ) ≤ (2 * ((γ : ℚ) - η + 6)) ^ (3 * lv γ + 2 * k + 6) :=
      one_le_pow₀ (by linarith)
    have h3 : (2 : ℚ) ≤ 2 * τ + γ ^ 2 / ((γ : ℚ) - η + 6) := by
      have : (0 : ℚ) ≤ γ ^ 2 / ((γ : ℚ) - η + 6) := div_nonneg (by positivity) (by linarith)
      linarith
    calc (2 : ℚ) = 1 * 1 * 2 := by ring
      _ ≤ 2 ^ ρ * (2 * ((γ : ℚ) - η + 6)) ^ (3 * lv γ + 2 * k + 6) *
          (2 * τ + γ ^ 2 / ((γ : ℚ) - η + 6)) := by gcongr
  have hη2 : (2 : ℚ) ^ η = 2 * 2 ^ (η - 1) := by rw [← pow_succ']; congr 1; omega
  have e1 : 2 * 2 ^ ρ * (2 * ((γ : ℚ) - η + 6)) ^ (3 * lv γ + 2 * k + 6) *
      (2 * τ + γ ^ 2 / ((γ : ℚ) - η + 6)) = 2 * X := by simp only [X]; ring
  have e2 : (2 : ℚ) ^ ρ * 32 * (2 * ((γ : ℚ) - η + 6)) ^ (3 * lv γ + 2 * k + 6) *
      (2 * τ + γ ^ 2 / ((γ : ℚ) - η + 6)) = 32 * X := by simp only [X]; ring
  rw [e1] at h; rw [e2, hη2] at hcond
  linarith

/-- Fresh encryptions decrypt correctly under `decZ`. -/
theorem decZ_enc (τ : ℕ) [NeZero τ] {ρ η γ : ℕ} (hη : 2 ≤ η) (hηγ : η ≤ γ + 2) (hγ : 1 ≤ γ)
    (hN : 4 * bootNoise τ ρ η γ 0 + 7 ≤ 2 ^ (η - 1)) :
    ∀ pk p, (she τ ρ η γ).Valid pk p → ∀ m S,
      (she τ ρ η γ).dec p ((she τ ρ η γ).enc pk m S) = m := by
  intro pk p hv m S
  exact evalC_decZ (s := 1) hη hηγ hγ hv (inp 0) hN (fun _ => m) (fun _ => S)

/-- **SHE is fully homomorphic via Gentry's construction** ([CS15, §4.3], [DGHV10, Theorem
2.7]): under the condition of `bootstrappable`, `E^(d)` built from SHE evaluates every layered
circuit of depth `≤ d` correctly. -/
theorem fhe_correct (τ : ℕ) [NeZero τ] {ρ η γ : ℕ} (hη : 2 ≤ η) (hηγ : η ≤ γ + 2)
    (hγ : 1 ≤ γ) {k : ℕ} (hk : γ + η - 1 ≤ 2 ^ k)
    (hN : 4 * bootNoise τ ρ η γ (3 * lv γ + 2 * k + 6) + 7 ≤ 2 ^ (η - 1))
    {K : Keys (decCircuit τ ρ η γ (by omega))} {d : ℕ} (hK : K.Valid d) {w : ℕ} (L : Layers w)
    (m : Fin w → ZMod 2) (r : Fin w → Finset (Fin τ))
    (ρs : ℕ → Fin w → Fin 2 → Fin γ → Finset (Fin τ)) :
    ∀ j ≤ d, ∀ o, decZ γ η (K.sk j)
      (evalHom K L (fun o => enc (K.pk 0).1 (m o) (r o)) ρs j o) = evalPlain L m j o := by
  have h0 : 4 * bootNoise τ ρ η γ 0 + 7 ≤ 2 ^ (η - 1) := by
    refine le_trans ?_ hN
    have hA : (1 : ℚ) ≤ (γ : ℚ) - η + 6 := by
      have : (η : ℚ) ≤ γ + 2 := by exact_mod_cast hηγ
      linarith
    have hB : (1 : ℚ) ≤ 2 ^ ρ := one_le_pow₀ (by norm_num)
    have := noiseBound_le_of_le (R := (2 * τ + 1 / 2) * (2 ^ ρ - 1) + 1 / 2)
      (C := γ ^ 2 * (2 ^ ρ - 1 / 2) + ((γ : ℚ) - η + 6) + (γ : ℚ) ^ 2 * (2 ^ ρ - 1))
      (by have : (0 : ℚ) ≤ (2 * τ + 1 / 2) * (2 ^ ρ - 1) := mul_nonneg (by positivity)
            (by linarith)
          linarith) hA
      (by have : (0 : ℚ) ≤ γ ^ 2 * (2 ^ ρ - 1 / 2) := mul_nonneg (by positivity) (by linarith)
          have : (0 : ℚ) ≤ (γ : ℚ) ^ 2 * (2 ^ ρ - 1) := mul_nonneg (by positivity) (by linarith)
          linarith) (Nat.zero_le (3 * lv γ + 2 * k + 6))
    unfold bootNoise; linarith
  exact evalHom_correct (bootstrappable τ hη hηγ hγ hk hN) (decZ_enc τ hη hηγ hγ h0) hK L m r ρs

end FheSchemes.CS15
