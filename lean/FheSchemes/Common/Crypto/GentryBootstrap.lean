/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.Crypto.Bootstrappable

/-!
# Gentry's transformation `E ↦ E^(d)` ([DGHV10, Theorem 2.7], citing Gentry)

"There is an (efficient, explicit) transformation that given a description of a bootstrappable
scheme `E` and a parameter `d`, outputs a description of another encryption scheme `E^(d)`
such that: 1. `E^(d)` is compact (in particular the Decrypt circuit in `E^(d)` is identical to
that in `E`), and 2. `E^(d)` is homomorphic for all circuits of depth up to `d`."

DGHV10 cites the construction without restating it. We formalize Gentry's leveled
construction:
* keys `(pk_i, sk_i)` of `E` for levels `i = 0, …, d`, and in the public key the encryptions
  `s̄k_i` of the bits of `sk_i` under `pk_{i+1}` (`Keys`, `Keys.hint`);
* inputs are encrypted under `pk_0`; a circuit is given in layers of add/mul gates
  (`Layers`), every gate of layer `k` is evaluated by *recrypting*: encrypt the bits of its two
  input ciphertexts under `pk_{k+1}` and evaluate the augmented decryption circuit `D_add` or
  `D_mul` on `(s̄k_k, c̄_1, c̄_2)` (`gateHom`, `evalHom`);
* the output, at level `d`, is decrypted by `E`'s Decrypt with `sk_d`.

`evalHom_correct` is item 2 (by induction on the layer: every recryption only feeds *fresh*
ciphertexts to `D_add`/`D_mul`, exactly what Definition 2.6 guarantees); `evalHom_size` is
item 1 (outputs of `E^(d)` are outputs of `E`'s Evaluate). The security statement
("advantage at least `ε/ℓd`", a hybrid over the `ℓd` key-bit encryptions) is in
`Common/Crypto/GentrySecurity` (`gentry_cpaAdv_le`).
-/

namespace FheSchemes.Bootstrap

variable {E : BitHE} (D : DecCircuit E)

/-- An add or multiply gate mod 2 on two of `w` wires. -/
inductive Gate (w : ℕ)
  | add (i j : Fin w)
  | mul (i j : Fin w)

/-- What a gate computes. -/
def Gate.evalPlain {w : ℕ} : Gate w → (Fin w → ZMod 2) → ZMod 2
  | .add i j, x => x i + x j
  | .mul i j, x => x i * x j

/-- A layered circuit of width `w`: layer `k` has one gate per output wire. A circuit of depth
`d` uses layers `0, …, d − 1`. -/
abbrev Layers (w : ℕ) := ℕ → Fin w → Gate w

/-- The circuit's values after `k` layers. -/
def evalPlain {w : ℕ} (L : Layers w) (x : Fin w → ZMod 2) : ℕ → Fin w → ZMod 2
  | 0 => x
  | k + 1 => fun o => (L k o).evalPlain (evalPlain L x k)

/-- **Definition** (keys of `E^(d)`): `E`-keys per level and the coins of the encryptions of
the secret-key bits. -/
structure Keys where
  /-- `pk_i`. -/
  pk : ℕ → E.PK
  /-- `sk_i`. -/
  sk : ℕ → E.SK
  /-- Coins used to encrypt the bits of `sk_i` under `pk_{i+1}`. -/
  hintCoins : ℕ → Fin D.ℓ → E.Coins

variable {D}

/-- `s̄k_i`: the bits of `sk_i` encrypted under `pk_{i+1}` (part of the public key). -/
def Keys.hint (K : Keys D) (i : ℕ) : Fin D.ℓ → E.Ct :=
  fun b => E.enc (K.pk (i + 1)) (D.skBits (K.sk i) b) (K.hintCoins i b)

/-- All levels `0, …, d` carry key pairs output by `E`'s KeyGen. -/
def Keys.Valid (K : Keys D) (d : ℕ) : Prop := ∀ i ≤ d, E.Valid (K.pk i) (K.sk i)

/-- **Algorithm** (Recrypt a gate of layer `i`): encrypt the bits of both input ciphertexts
under `pk_{i+1}` (coins `ρ`) and evaluate `D_add` / `D_mul` on `(s̄k_i, c̄_1, c̄_2)`. -/
def gateHom (K : Keys D) (i : ℕ) {w : ℕ} (g : Gate w) (cts : Fin w → E.Ct)
    (ρ : Fin 2 → Fin D.n → E.Coins) : E.Ct :=
  let encBits : E.Ct → Fin 2 → Fin D.n → E.Ct :=
    fun c s b => E.enc (K.pk (i + 1)) (D.ctBits c b) (ρ s b)
  match g with
  | .add a b => E.eval (K.pk (i + 1)) D.Dadd
      (Fin.append (Fin.append (K.hint i) (encBits (cts a) 0)) (encBits (cts b) 1))
  | .mul a b => E.eval (K.pk (i + 1)) D.Dmul
      (Fin.append (Fin.append (K.hint i) (encBits (cts a) 0)) (encBits (cts b) 1))

/-- **Algorithm** (Evaluate of `E^(d)`): the ciphertexts after `k` layers, under `pk_k`. -/
def evalHom (K : Keys D) {w : ℕ} (L : Layers w) (cts₀ : Fin w → E.Ct)
    (ρ : ℕ → Fin w → Fin 2 → Fin D.n → E.Coins) : ℕ → Fin w → E.Ct
  | 0 => cts₀
  | k + 1 => fun o => gateHom K k (L k o) (evalHom K L cts₀ ρ k) (ρ k o)

/-- Appending two vectors of fresh encryptions gives fresh encryptions of the appended
messages with the appended coins. -/
lemma append_enc {α β γ : Type*} (f : α → β → γ) {m n : ℕ} (a : Fin m → α) (b : Fin n → α)
    (r : Fin m → β) (s : Fin n → β) :
    Fin.append (fun i => f (a i) (r i)) (fun i => f (b i) (s i)) =
      fun i => f (Fin.append a b i) (Fin.append r s i) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [Fin.append_left, Fin.append_right]

/-- **Theorem 2.7, item 2** ([DGHV10, §2.2]): if `E` is bootstrappable and decrypts fresh
ciphertexts correctly, then `E^(d)` evaluates every layered circuit of depth `≤ d` correctly:
after `k ≤ d` layers, every wire decrypts under `sk_k` to the circuit's value. -/
theorem evalHom_correct (hB : Bootstrappable E D)
    (hdec : ∀ pk sk, E.Valid pk sk → ∀ m r, E.dec sk (E.enc pk m r) = m)
    {K : Keys D} {d : ℕ} (hK : K.Valid d) {w : ℕ} (L : Layers w) (m : Fin w → ZMod 2)
    (r : Fin w → E.Coins) (ρ : ℕ → Fin w → Fin 2 → Fin D.n → E.Coins) :
    ∀ k ≤ d, ∀ o, E.dec (K.sk k) (evalHom K L (fun o => E.enc (K.pk 0) (m o) (r o)) ρ k o) =
      evalPlain L m k o := by
  intro k
  induction k with
  | zero => intro _ o; exact hdec _ _ (hK 0 (Nat.zero_le _)) _ _
  | succ k ih =>
    intro hk o
    have hv := hK (k + 1) hk
    have ih' := ih (by omega)
    simp only [evalHom, evalPlain]
    cases h : L k o
    all_goals
      simp only [gateHom]
      rw [show K.hint k = fun b => E.enc (K.pk (k + 1)) (D.skBits (K.sk k) b) (K.hintCoins k b)
        from rfl, append_enc (E.enc (K.pk (k + 1))), append_enc (E.enc (K.pk (k + 1)))]
    · rw [hB.1 _ _ hv, D.run_Dadd, Gate.evalPlain, ih', ih']
    · rw [hB.2 _ _ hv, D.run_Dmul, Gate.evalPlain, ih', ih']

/-- **Theorem 2.7, item 1** ([DGHV10, §2.2], compactness): every ciphertext produced by
`E^(d)`'s Evaluate is an output of `E`'s Evaluate, so if `E`'s Evaluate outputs at most `b`
bits, so does `E^(d)`'s, whatever the circuit; it is decrypted by `E`'s Decrypt. -/
theorem evalHom_size {size : E.Ct → ℕ} {b : ℕ} (hc : E.Compact size b) {K : Keys D} {d : ℕ}
    (hK : K.Valid d) {w : ℕ} (L : Layers w) (cts₀ : Fin w → E.Ct)
    (ρ : ℕ → Fin w → Fin 2 → Fin D.n → E.Coins) :
    ∀ k, 1 ≤ k → k ≤ d → ∀ o, size (evalHom K L cts₀ ρ k o) ≤ b := by
  rintro (_ | k) h1 hk o
  · omega
  · simp only [evalHom, gateHom]
    split <;> exact hc _ _ (hK (k + 1) hk) _ _

end FheSchemes.Bootstrap
