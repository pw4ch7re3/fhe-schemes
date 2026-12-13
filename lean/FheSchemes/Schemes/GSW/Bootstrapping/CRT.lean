/-
Copyright (c) 2026. Released under the MIT license (see LICENSE).
-/
import FheSchemes.Common.CRTMaps
import FheSchemes.Schemes.GSW.Bootstrapping.HAO15

/-!
# AP14 / HAO15 bootstrapping with the CRT maps  ([AP14, §5.2], [HAO15, §4.1])

`GSW.AP.IsAP.bootstrap`, `GSW.AP.dec_bootstrap`, `GSW.HAO.IsMat.bootstrap` and
`GSW.HAO.dec_bootstrap` take abstract additive maps `φ_i : ℤ_q → ℤ_{r_i}` with the joint
injectivity hypothesis `hinj`. Here `φ_i` are the CRT components `x ↦ x mod r_i` of
[AP14, §5.2] ("`q = ∏ r_i` for pairwise coprime `r_i`"), and `hinj` is discharged by the Chinese
Remainder Theorem (`Common/CRTMaps`).
-/

namespace FheSchemes.GSW

open Matrix

variable {Q n B ℓ : ℕ} [NeZero Q] {q d t : ℕ} {r : Fin t → ℕ} [∀ i, NeZero (r i)]

namespace AP

/-- **Theorem** ([AP14, Lemma 5.2], worst-case Lemma 5.3, with CRT). -/
theorem IsAP.bootstrap_crt [NeZero q] (hB : Q ≤ B ^ ℓ) (hB0 : 0 < B) (hBQ : B ≤ Q)
    {s : Fin (n + 1) → ZMod Q} (hdvd : ∀ i, r i ∣ q) (hcop : Pairwise (Function.onFun Nat.Coprime r))
    (hq : q ∣ ∏ i, r i) (f : ZMod q → Bool) (sk : Fin d → ZMod q)
    {bk : (i : Fin t) → Fin d → ZMod (r i) → Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q)}
    {Ebk : ℤ} (hEbk : 0 ≤ Ebk) (hbk : ∀ i j, IsInd B ℓ s (bk i j) (crtMap hdvd i (sk j)) Ebk)
    (c : Fin d → Bool) :
    IsAP B ℓ s (AP.bootstrap B ℓ (crtMap hdvd) f bk c) (bitZ (f (innerZ sk c)))
      (bootErr n ℓ B q d r Ebk) :=
  IsAP.bootstrap hB hB0 hBQ (crtMap hdvd) (crtMap_injective hdvd hcop hq) f sk hEbk hbk c

/-- **Theorem** ([AP14, Lemma 5.3] with [AP14, Claim 3.4], with CRT). -/
theorem dec_bootstrap_crt [NeZero q] (hB : Q ≤ B ^ ℓ) (hB0 : 0 < B) (hBQ : B ≤ Q)
    {s : Fin (n + 1) → ZMod Q} (hs : s (Fin.last n) = 1) (hdvd : ∀ i, r i ∣ q)
    (hcop : Pairwise (Function.onFun Nat.Coprime r)) (hq : q ∣ ∏ i, r i) (f : ZMod q → Bool)
    (sk : Fin d → ZMod q)
    {bk : (i : Fin t) → Fin d → ZMod (r i) → Matrix (Fin (n + 1)) (Col n ℓ) (ZMod Q)}
    {Ebk : ℤ} (hEbk : 0 ≤ Ebk) (hbk : ∀ i j, IsInd B ℓ s (bk i j) (crtMap hdvd i (sk j)) Ebk)
    (c : Fin d → Bool) (j : Fin ℓ) (hv1 : (Q : ℤ) ≤ 4 * (B : ℤ) ^ (j : ℕ))
    (hv2 : 2 * (B : ℤ) ^ (j : ℕ) < Q) (hE : 8 * bootErr n ℓ B q d r Ebk < Q) :
    dec B ℓ s j (AP.bootstrap B ℓ (crtMap hdvd) f bk c) = f (innerZ sk c) :=
  dec_bootstrap hB hB0 hBQ hs (crtMap hdvd) (crtMap_injective hdvd hcop hq) f sk hEbk hbk c j
    hv1 hv2 hE

end AP

namespace HAO

variable {r' : ℕ} {p : Fin t → Fin r' → Prop} [∀ i, DecidablePred (p i)]
  {e : (i : Fin t) → ZMod (r i) ≃ {k : Fin r' // p i k}} {sk : Fin d → ZMod q} {slot0 : Fin r'}
  {bk : BootKey Q r' n ℓ t d q} {b : ℤ}

omit [∀ i, NeZero (r i)] in
/-- **Theorem** ([HAO15, Lemma 7] with [HAO15, Lemma 3], with CRT). -/
theorem dec_bootstrap_crt [NeZero q] (hB : Q ≤ B ^ ℓ) (hB0 : 0 < B) (hBQ : B ≤ Q)
    (Sbar : Matrix (Fin r') (Fin n) (ZMod Q)) (hdvd : ∀ i, r i ∣ q)
    (hcop : Pairwise (Function.onFun Nat.Coprime r)) (hq : q ∣ ∏ i, r i)
    (he0 : ∀ i, ((e i 0 : {k // p i k}) : Fin r') = slot0)
    (hk : IsBootKey B ℓ (key Sbar) e (crtMap hdvd) sk slot0 bk b) (hb : 0 ≤ b)
    (f : ZMod q → Bool) (c : Fin d → Bool) (l : Fin ℓ) (hv1 : (Q : ℤ) ≤ 4 * (B : ℤ) ^ (l : ℕ))
    (hv2 : 2 * (B : ℤ) ^ (l : ℕ) < Q) (hbound : 8 * bootBound r' n ℓ B q d t b < Q) :
    dec B ℓ (key Sbar) l (HAO.bootstrap B bk f c) =
      outMsg slot0 (f (FheSchemes.GSW.AP.innerZ sk c)) :=
  HAO.dec_bootstrap hB hB0 hBQ Sbar he0 (crtMap_eq_zero hdvd hcop hq) hk hb f c l hv1 hv2 hbound

end HAO

end FheSchemes.GSW
