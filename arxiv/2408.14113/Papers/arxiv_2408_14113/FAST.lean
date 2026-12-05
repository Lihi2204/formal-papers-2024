module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debrup Chakraborty, Sebati Ghosh,
   Cuauhtemoc Mancillas-Lopez, Palash Sarkar, "Fast Low Level Disk Encryption Using FPGAs",
   arXiv:2408.14113, https://arxiv.org/abs/2408.14113. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Crypto.Primitives.BlockCipher.Modes
public import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2408_14113.BRW
public import Papers.arxiv_2408_14113.Horner
public import Papers.arxiv_2408_14113.Prelims
import Mathlib.Tactic.Ring

/-!
# The FAST Tweakable Enciphering Scheme (`arXiv:2408.14113`, Sections 2.1 and 3)

Formalizes the FAST counter mode (Equation `eqn-Ctr`, lines 218–224), two-round Feistel network
(Table 2 `tab-feistel`, lines 335–369), hash layers `H_τ` and `G'_τ` together with their derived
decryption inverses `G_τ` and `H'_τ` (Equation `eqn-H-Hprime`, lines 277–286), the full FAST
encryption algorithm (Table 1 `tab-encrypt`, lines 288–333) and its inverse-free decryption
algorithm (requiring only forward evaluations of the PRF `F_K`, lines 161–163 and 271), the two
concrete instantiations `FAST[Fx_m, Horner]` and `FAST[Fx_m, BRW]` (lines 371–384), and a
non-degenerate 256-block (`4096`-byte sector) instantiation over `GF(2¹²⁸)`.

## Main definitions

* `Papers.arxiv_2408_14113.FastMessage`: parsed fixed-length message `(X₁, X₂, X₃‖⋯‖X_m)`.
* `Papers.arxiv_2408_14113.fastCtrBit`, `fastCtr`: FAST counter mode via
  `Cslib.Crypto.ctrEncryptBlocks`.
* `Papers.arxiv_2408_14113.fastFeistel`, `fastFeistelInv`: two-round Feistel network via
  `Cslib.Crypto.LubyRackoff.feistelNetwork`.
* `Papers.arxiv_2408_14113.layerH`, `layerG`, `layerG'`, `layerH'`: invertible hash layers.
* `Papers.arxiv_2408_14113.fastEncrypt`, `fastDecrypt`, `fastEquiv`: FAST encryption,
  inverse-free decryption, and length-preserving tweakable bijection.
* `Papers.arxiv_2408_14113.fastHornerEncrypt`, `fastHornerDecrypt`, `fastBrwEncrypt`,
  `fastBrwDecrypt`: concrete `FAST[Fx_m, Horner]` and `FAST[Fx_m, BRW]` modes.

## Main results

* `Papers.arxiv_2408_14113.fastCtrBit_involutive`, `fastCtr_involutive`: counter mode is an
  involution requiring only forward `F_K`.
* `Papers.arxiv_2408_14113.fastFeistel_apply`, `fastFeistelInv_apply`: exact Table 2 formulas
  and inverse-free invertibility.
* `Papers.arxiv_2408_14113.fastDecrypt_fastEncrypt`, `fastEncrypt_fastDecrypt`,
  `length_fastEncrypt_tail`: FAST encryption is a length-preserving tweakable bijection for every
  arbitrary (not necessarily invertible) block function `F : R → R`.
* `Papers.arxiv_2408_14113.fast_sector_gf128_nonvacuity`: unconditional non-degenerate witness
  for `m = 256` (`4096`-byte sector) over `GF(2¹²⁸)`.
-/

public section

namespace Papers.arxiv_2408_14113

/-! ### Parsed message carrier and FAST counter mode (Equation `eqn-Ctr`, lines 218–224) -/

/-- A parsed multi-block message `(X₁, X₂, X₃‖⋯‖X_m)` after `parse_n` (`main.tex` line 303),
consisting of the first two blocks `first`, `second` and the remaining tail blocks `tail`. -/
@[ext]
structure FastMessage (R : Type*) where
  /-- First block `X₁` (or ciphertext block `C₁`). -/
  first : R
  /-- Second block `X₂` (or ciphertext block `C₂`). -/
  second : R
  /-- Remaining tail blocks `X₃, …, X_m` (or `C₃, …, C_m`). -/
  tail : List R

/-- Total number of blocks in a `FastMessage` (`2 + tail.length`). -/
def FastMessage.numBlocks {R : Type*} (X : FastMessage R) : ℕ :=
  2 + X.tail.length

/-- FAST counter mode on `n`-bit strings (`main.tex` Equation `eqn-Ctr`, lines 220–224),
directly instantiated via `Cslib.Crypto.ctrEncryptBlocks` with the 1-indexed counter schedule
`S ⊕ bin_n(j + 1)` (`j = 0, …, m - 1`). -/
def fastCtrBit {n : ℕ} (F : Cslib.BitString n → Cslib.BitString n) (S : Cslib.BitString n)
    (Y : List (Cslib.BitString n)) : List (Cslib.BitString n) :=
  Cslib.Crypto.ctrEncryptBlocks F (fun s j => s + binN n (j + 1)) S Y

/-- `fastCtrBit` preserves the number of blocks (`Cslib.Crypto.length_ctrEncryptBlocks`). -/
@[simp]
theorem length_fastCtrBit {n : ℕ} (F : Cslib.BitString n → Cslib.BitString n)
    (S : Cslib.BitString n) (Y : List (Cslib.BitString n)) :
    (fastCtrBit F S Y).length = Y.length :=
  Cslib.Crypto.length_ctrEncryptBlocks F (fun s j => s + binN n (j + 1)) S Y

/-- `fastCtrBit` is an involution for every function `F : BitString n → BitString n`
(`Cslib.Crypto.ctrDecryptBlocks_ctrEncryptBlocks`). -/
@[simp]
theorem fastCtrBit_involutive {n : ℕ} (F : Cslib.BitString n → Cslib.BitString n)
    (S : Cslib.BitString n) (Y : List (Cslib.BitString n)) :
    fastCtrBit F S (fastCtrBit F S Y) = Y :=
  Cslib.Crypto.ctrDecryptBlocks_ctrEncryptBlocks F (fun s j => s + binN n (j + 1)) S Y

/-- Coordinate formula for `fastCtrBit` matching Equation `eqn-Ctr` (`main.tex` lines 221–224):
the `j`-th output block (0-based, i.e., `(j+1)`-th 1-based block) is `F(S ⊕ bin_n(j+1)) ⊕ Y_j`. -/
theorem getElem_fastCtrBit {n : ℕ} (F : Cslib.BitString n → Cslib.BitString n)
    (S : Cslib.BitString n) (Y : List (Cslib.BitString n)) (j : ℕ)
    (hj : j < (fastCtrBit F S Y).length) :
    (fastCtrBit F S Y)[j] = F (S + binN n (j + 1)) + Y[j]'(by simpa using hj) := by
  simp [fastCtrBit, Cslib.Crypto.ctrEncryptBlocks, Cslib.Crypto.ctrMaskBlocks]

/-- FAST counter mode over any additive ring `R` equipped with a block-index encoding
`bin : ℕ → R` (`main.tex` Equation `eqn-Ctr`, lines 220–224). -/
def fastCtr {R : Type*} [Add R] (F : R → R) (bin : ℕ → R) (S : R) (Y : List R) : List R :=
  ((List.range Y.length).map fun j => F (S + bin (j + 1))).zipWith (· + ·) Y

/-- `fastCtr` preserves the number of blocks. -/
@[simp]
theorem length_fastCtr {R : Type*} [Add R] (F : R → R) (bin : ℕ → R) (S : R) (Y : List R) :
    (fastCtr F bin S Y).length = Y.length := by
  simp [fastCtr]

/-- Coordinate formula for `fastCtr` matching Equation `eqn-Ctr` (`main.tex` lines 221–224). -/
theorem getElem_fastCtr {R : Type*} [Add R] (F : R → R) (bin : ℕ → R) (S : R) (Y : List R)
    (j : ℕ) (hj : j < (fastCtr F bin S Y).length) :
    (fastCtr F bin S Y)[j] = F (S + bin (j + 1)) + Y[j]'(by simpa using hj) := by
  simp [fastCtr]

/-- `fastCtr` is an involution over any characteristic-2 additive group (`∀ x, x + x = 0`),
without requiring `F` to be invertible. -/
theorem fastCtr_involutive {R : Type*} [AddCommGroup R] (h2 : ∀ x : R, x + x = 0)
    (F : R → R) (bin : ℕ → R) (S : R) (Y : List R) :
    fastCtr F bin S (fastCtr F bin S Y) = Y := by
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
  rw [getElem_fastCtr, getElem_fastCtr, ← add_assoc, h2, zero_add]

/-- Transport of `fastCtrBit` along the additive isomorphism `bitStringEquivAdjoinRoot` into
`AdjoinRoot ψ` agrees identically with `fastCtr`. -/
theorem fastCtr_map_bitStringEquiv {n : ℕ} {ψ : Polynomial (ZMod 2)}
    (hψ : ψ.Monic) (hdeg : ψ.natDegree = n)
    (F : Cslib.BitString n → Cslib.BitString n) (S : Cslib.BitString n)
    (Y : List (Cslib.BitString n)) :
    let e := bitStringEquivAdjoinRoot hψ hdeg
    (fastCtrBit F S Y).map e =
      fastCtr (fun x => e (F (e.symm x))) (fun i => e (binN n i)) (e S) (Y.map e) := by
  intro e
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
  have hjY : j < Y.length := by simpa using hj₁
  rw [List.getElem_map, getElem_fastCtrBit, getElem_fastCtr]
  simp only [List.getElem_map, map_add, AddEquiv.symm_apply_apply]

/-! ### Two-round Feistel construction (Table 2 `tab-feistel`, lines 335–369) -/

/-- Two-round Feistel network `Feistel_K(A₁, F₁)` (`main.tex` Table 2, lines 348–351), directly
instantiated via `Cslib.Crypto.LubyRackoff.feistelNetwork [F, F]`. -/
def fastFeistel {R : Type*} [AddCommGroup R] (F : R → R) : R × R ≃ R × R :=
  Cslib.Crypto.LubyRackoff.feistelNetwork [F, F]

/-- Forward formula for `fastFeistel` matching Table 2 (`main.tex` lines 349–351):
`F₂ = A₁ ⊕ F_K(F₁)` and `B₂ = F₁ ⊕ F_K(F₂)`. -/
theorem fastFeistel_apply {R : Type*} [AddCommGroup R] (F : R → R) (A₁ F₁ : R) :
    fastFeistel F (A₁, F₁) = (A₁ + F F₁, F₁ + F (A₁ + F F₁)) := by
  simp [fastFeistel, Cslib.Crypto.LubyRackoff.feistelNetwork_cons,
    Cslib.Crypto.LubyRackoff.feistelRoundEquiv_apply,
    Cslib.Crypto.LubyRackoff.feistelRound]

/-- Inverse formula for `(fastFeistel F).symm` in characteristic `2` (`main.tex` lines 359–362):
`F₁ = B₂ ⊕ F_K(F₂)` and `A₁ = F₂ ⊕ F_K(F₁)`, using **only** forward evaluations of `F`. -/
theorem fastFeistel_symm_apply {R : Type*} [AddCommGroup R] (h2 : ∀ x : R, x + x = 0)
    (F : R → R) (F₂ B₂ : R) :
    (fastFeistel F).symm (F₂, B₂) = (F₂ + F (B₂ + F F₂), B₂ + F F₂) := by
  have hneg : ∀ x : R, -x = x := fun x => neg_eq_of_add_eq_zero_right (h2 x)
  have hsub : ∀ x y : R, x - y = x + y := fun x y => by rw [sub_eq_add_neg, hneg]
  simp only [fastFeistel, Cslib.Crypto.LubyRackoff.feistelNetwork_cons,
    Cslib.Crypto.LubyRackoff.feistelNetwork_nil, Equiv.symm_trans_apply, Equiv.refl_symm,
    Equiv.refl_apply, Cslib.Crypto.LubyRackoff.feistelRoundEquiv_symm_apply,
    Cslib.Crypto.LubyRackoff.feistelInvRound, hsub]

/-! ### Invertible hash layers `H_τ`, `G_τ`, `G'_τ`, `H'_τ` (Equation `eqn-H-Hprime`) -/

/-- First-layer hash mixing map `H_τ(P₁, P₂, P₃, T)` (`main.tex` Equation `eqn-H-Hprime`,
line 281): `(P₁ ⊕ h_τ(T, P₃), P₂ ⊕ τ (P₁ ⊕ h_τ(T, P₃)))`. -/
def layerH {R : Type*} [Semiring R] (τ : R) (h : R → List R → R)
    (P₁ P₂ : R) (P₃ : List R) (T : R) : R × R :=
  let A₁ := P₁ + h T P₃
  (A₁, P₂ + τ * A₁)

/-- Derived inverse `G_τ(A₁, F₁, P₃, T) = (A₁ ⊕ h_τ(T, P₃), F₁ ⊕ τ A₁)` of `layerH`
(`main.tex` line 282). -/
def layerG {R : Type*} [Semiring R] (τ : R) (h : R → List R → R)
    (A₁ F₁ : R) (P₃ : List R) (T : R) : R × R :=
  (A₁ + h T P₃, F₁ + τ * A₁)

/-- Final-layer hash mixing map `G'_τ(Y₁, Y₂, Y₃, T)` (`main.tex` Equation `eqn-H-Hprime`,
line 284): `(Y₁ ⊕ τ Y₂, Y₂ ⊕ h'_τ(T, Y₃))`. -/
def layerG' {R : Type*} [Semiring R] (τ : R) (h' : R → List R → R)
    (Y₁ Y₂ : R) (Y₃ : List R) (T : R) : R × R :=
  (Y₁ + τ * Y₂, Y₂ + h' T Y₃)

/-- Derived inverse `H'_τ(C₁, C₂, C₃, T) = (C₁ ⊕ τ (C₂ ⊕ h'_τ(T, C₃)), C₂ ⊕ h'_τ(T, C₃))`
of `layerG'` (`main.tex` line 283). -/
def layerH' {R : Type*} [Semiring R] (τ : R) (h' : R → List R → R)
    (C₁ C₂ : R) (C₃ : List R) (T : R) : R × R :=
  let B₂ := C₂ + h' T C₃
  (C₁ + τ * B₂, B₂)

private theorem add_cancel_char2 {R : Type*} [AddCommGroup R] (h2 : ∀ x : R, x + x = 0)
    (a b : R) : a + b + b = a := by
  rw [add_assoc, h2, add_zero]

/-- `layerG` is a left inverse of `layerH` in characteristic `2`. -/
theorem layerG_layerH {R : Type*} [Ring R] (h2 : ∀ x : R, x + x = 0)
    (τ : R) (h : R → List R → R) (P₁ P₂ : R) (P₃ : List R) (T : R) :
    let p := layerH τ h P₁ P₂ P₃ T
    layerG τ h p.1 p.2 P₃ T = (P₁, P₂) := by
  simp only [layerH, layerG, add_cancel_char2 h2]

/-- `layerH` is a left inverse of `layerG` in characteristic `2`. -/
theorem layerH_layerG {R : Type*} [Ring R] (h2 : ∀ x : R, x + x = 0)
    (τ : R) (h : R → List R → R) (A₁ F₁ : R) (P₃ : List R) (T : R) :
    let p := layerG τ h A₁ F₁ P₃ T
    layerH τ h p.1 p.2 P₃ T = (A₁, F₁) := by
  simp only [layerH, layerG, add_cancel_char2 h2]

/-- `layerH'` is a left inverse of `layerG'` in characteristic `2`. -/
theorem layerH'_layerG' {R : Type*} [Ring R] (h2 : ∀ x : R, x + x = 0)
    (τ : R) (h' : R → List R → R) (Y₁ Y₂ : R) (Y₃ : List R) (T : R) :
    let p := layerG' τ h' Y₁ Y₂ Y₃ T
    layerH' τ h' p.1 p.2 Y₃ T = (Y₁, Y₂) := by
  simp only [layerG', layerH', add_cancel_char2 h2]

/-- `layerG'` is a left inverse of `layerH'` in characteristic `2`. -/
theorem layerG'_layerH' {R : Type*} [Ring R] (h2 : ∀ x : R, x + x = 0)
    (τ : R) (h' : R → List R → R) (C₁ C₂ : R) (C₃ : List R) (T : R) :
    let p := layerH' τ h' C₁ C₂ C₃ T
    layerG' τ h' p.1 p.2 C₃ T = (C₁, C₂) := by
  simp only [layerH', layerG', add_cancel_char2 h2]

/-! ### Full FAST encryption, inverse-free decryption, and bijectivity (Table 1) -/

/-- **FAST encryption algorithm** `FAST.Encrypt_K(T, X₁‖X₂‖⋯‖X_m)` (`main.tex` Table 1,
lines 301–309), parameterized by an arbitrary block function `F : R → R`, counter encoding
`bin : ℕ → R`, fixed string `fStr : R`, and keyed hash functions `h, h'`. -/
def fastEncrypt {R : Type*} [Ring R] (F : R → R) (bin : ℕ → R) (fStr : R)
    (h h' : R → R → List R → R) (T : R) (X : FastMessage R) : FastMessage R :=
  let τ := F fStr
  let af := layerH τ (h τ) X.first X.second X.tail T
  let fb := fastFeistel F af
  let Z := af.2 + fb.1
  let cTail := fastCtr F bin Z X.tail
  let c12 := layerG' τ (h' τ) fb.1 fb.2 cTail T
  ⟨c12.1, c12.2, cTail⟩

/-- **Derived FAST decryption algorithm** `FAST.Decrypt_K(T, C₁‖C₂‖⋯‖C_m)` (`main.tex`
lines 161–163, 271, and 316–324), using **only** forward calls to `F` (no inverse `F⁻¹`). -/
def fastDecrypt {R : Type*} [Ring R] (F : R → R) (bin : ℕ → R) (fStr : R)
    (h h' : R → R → List R → R) (T : R) (C : FastMessage R) : FastMessage R :=
  let τ := F fStr
  let fb := layerH' τ (h' τ) C.first C.second C.tail T
  let af := (fastFeistel F).symm fb
  let Z := af.2 + fb.1
  let pTail := fastCtr F bin Z C.tail
  let p12 := layerG τ (h τ) af.1 af.2 pTail T
  ⟨p12.1, p12.2, pTail⟩

/-- FAST encryption preserves message block length (`len(C) = len(X)`). -/
@[simp]
theorem length_fastEncrypt_tail {R : Type*} [Ring R] (F : R → R) (bin : ℕ → R) (fStr : R)
    (h h' : R → R → List R → R) (T : R) (X : FastMessage R) :
    (fastEncrypt F bin fStr h h' T X).tail.length = X.tail.length := by
  simp [fastEncrypt]

/-- FAST decryption preserves message block length (`len(P) = len(C)`). -/
@[simp]
theorem length_fastDecrypt_tail {R : Type*} [Ring R] (F : R → R) (bin : ℕ → R) (fStr : R)
    (h h' : R → R → List R → R) (T : R) (C : FastMessage R) :
    (fastDecrypt F bin fStr h h' T C).tail.length = C.tail.length := by
  simp [fastDecrypt]

/-- **FAST decryption inverts FAST encryption** for every arbitrary (not necessarily invertible)
block function `F : R → R`, every tweak `T`, and every hash pair `(h, h')` over any ring `R` of
characteristic `2`. -/
theorem fastDecrypt_fastEncrypt {R : Type*} [Ring R] (h2 : ∀ x : R, x + x = 0)
    (F : R → R) (bin : ℕ → R) (fStr : R) (h h' : R → R → List R → R)
    (T : R) (X : FastMessage R) :
    fastDecrypt F bin fStr h h' T (fastEncrypt F bin fStr h h' T X) = X := by
  unfold fastDecrypt fastEncrypt
  dsimp only
  set τ := F fStr
  set af := layerH τ (h τ) X.first X.second X.tail T
  set fb := fastFeistel F af
  set Z := af.2 + fb.1
  set cTail := fastCtr F bin Z X.tail
  have h1 : layerH' τ (h' τ) (layerG' τ (h' τ) fb.1 fb.2 cTail T).1
      (layerG' τ (h' τ) fb.1 fb.2 cTail T).2 cTail T = fb := by
    simpa using layerH'_layerG' h2 τ (h' τ) fb.1 fb.2 cTail T
  rw [h1]
  have h2' : (fastFeistel F).symm fb = af := (fastFeistel F).symm_apply_apply af
  rw [h2']
  have h3 : fastCtr F bin Z cTail = X.tail := fastCtr_involutive h2 F bin Z X.tail
  change FastMessage.mk (layerG τ (h τ) af.1 af.2 (fastCtr F bin Z cTail) T).1
    (layerG τ (h τ) af.1 af.2 (fastCtr F bin Z cTail) T).2 (fastCtr F bin Z cTail) = X
  rw [h3]
  have h4 : layerG τ (h τ) af.1 af.2 X.tail T = (X.first, X.second) :=
    layerG_layerH h2 τ (h τ) X.first X.second X.tail T
  rw [h4]

/-- **FAST encryption inverts FAST decryption** for every arbitrary block function `F : R → R`
and every tweak `T` over any ring `R` of characteristic `2`. -/
theorem fastEncrypt_fastDecrypt {R : Type*} [Ring R] (h2 : ∀ x : R, x + x = 0)
    (F : R → R) (bin : ℕ → R) (fStr : R) (h h' : R → R → List R → R)
    (T : R) (C : FastMessage R) :
    fastEncrypt F bin fStr h h' T (fastDecrypt F bin fStr h h' T C) = C := by
  unfold fastEncrypt fastDecrypt
  dsimp only
  set τ := F fStr
  set fb := layerH' τ (h' τ) C.first C.second C.tail T
  set af := (fastFeistel F).symm fb
  set Z := af.2 + fb.1
  set pTail := fastCtr F bin Z C.tail
  have h1 : layerH τ (h τ) (layerG τ (h τ) af.1 af.2 pTail T).1
      (layerG τ (h τ) af.1 af.2 pTail T).2 pTail T = af := by
    simpa using layerH_layerG h2 τ (h τ) af.1 af.2 pTail T
  rw [h1]
  have h2' : fastFeistel F af = fb := (fastFeistel F).apply_symm_apply fb
  rw [h2']
  have h3 : fastCtr F bin Z pTail = C.tail := fastCtr_involutive h2 F bin Z C.tail
  change FastMessage.mk (layerG' τ (h' τ) fb.1 fb.2 (fastCtr F bin Z pTail) T).1
    (layerG' τ (h' τ) fb.1 fb.2 (fastCtr F bin Z pTail) T).2 (fastCtr F bin Z pTail) = C
  rw [h3]
  have h4 : layerG' τ (h' τ) fb.1 fb.2 C.tail T = (C.first, C.second) :=
    layerG'_layerH' h2 τ (h' τ) C.first C.second C.tail T
  rw [h4]

/-- FAST packaged as an explicit length-preserving permutation (`Equiv`) on `FastMessage R` for
every key/PRF `F` and tweak `T`, requiring only forward evaluations of `F`. -/
def fastEquiv {R : Type*} [Ring R] (h2 : ∀ x : R, x + x = 0)
    (F : R → R) (bin : ℕ → R) (fStr : R) (h h' : R → R → List R → R) (T : R) :
    FastMessage R ≃ FastMessage R where
  toFun := fastEncrypt F bin fStr h h' T
  invFun := fastDecrypt F bin fStr h h' T
  left_inv := fastDecrypt_fastEncrypt h2 F bin fStr h h' T
  right_inv := fastEncrypt_fastDecrypt h2 F bin fStr h h' T

/-! ### Concrete instantiations `FAST[Fx_m, Horner]` and `FAST[Fx_m, BRW]` (lines 371–384) -/

/-- `FAST[Fx_m, Horner]` encryption (`main.tex` Equations `eq:flPoly`–`eq:flPoly1`,
lines 375–379). -/
def fastHornerEncrypt {R : Type*} [Ring R] (F : R → R) (bin : ℕ → R) (fStr : R)
    (T : R) (X : FastMessage R) : FastMessage R :=
  fastEncrypt F bin fStr fastHornerHash fastHornerHash' T X

/-- `FAST[Fx_m, Horner]` inverse-free decryption. -/
def fastHornerDecrypt {R : Type*} [Ring R] (F : R → R) (bin : ℕ → R) (fStr : R)
    (T : R) (C : FastMessage R) : FastMessage R :=
  fastDecrypt F bin fStr fastHornerHash fastHornerHash' T C

/-- `FAST[Fx_m, BRW]` encryption (`main.tex` Equations `eqn-Fx-brw`–`eqn-Fx-brw1`,
lines 380–384). -/
def fastBrwEncrypt {R : Type*} [Ring R] (F : R → R) (bin : ℕ → R) (fStr : R)
    (T : R) (X : FastMessage R) : FastMessage R :=
  fastEncrypt F bin fStr fastBrwHash fastBrwHash' T X

/-- `FAST[Fx_m, BRW]` inverse-free decryption. -/
def fastBrwDecrypt {R : Type*} [Ring R] (F : R → R) (bin : ℕ → R) (fStr : R)
    (T : R) (C : FastMessage R) : FastMessage R :=
  fastDecrypt F bin fStr fastBrwHash fastBrwHash' T C

/-- Exact invertibility of `FAST[Fx_m, Horner]` using only forward `F`. -/
theorem fastHornerDecrypt_fastHornerEncrypt {R : Type*} [Ring R] (h2 : ∀ x : R, x + x = 0)
    (F : R → R) (bin : ℕ → R) (fStr : R) (T : R) (X : FastMessage R) :
    fastHornerDecrypt F bin fStr T (fastHornerEncrypt F bin fStr T X) = X :=
  fastDecrypt_fastEncrypt h2 F bin fStr fastHornerHash fastHornerHash' T X

/-- Exact invertibility of `FAST[Fx_m, BRW]` using only forward `F`. -/
theorem fastBrwDecrypt_fastBrwEncrypt {R : Type*} [Ring R] (h2 : ∀ x : R, x + x = 0)
    (F : R → R) (bin : ℕ → R) (fStr : R) (T : R) (X : FastMessage R) :
    fastBrwDecrypt F bin fStr T (fastBrwEncrypt F bin fStr T X) = X :=
  fastDecrypt_fastEncrypt h2 F bin fStr fastBrwHash fastBrwHash' T X

/-- **Unconditional non-degenerate 4096-byte disk-sector witness over `GF(2¹²⁸)`**
(`main.tex` Section 3, lines 460–466): instantiates both `FAST[Fx_256, Horner]` and
`FAST[Fx_256, BRW]` on the concrete field `AdjoinRoot fastFieldPoly128` (`n = 128`, `m = 256`
blocks = `254` tail blocks + `2` head blocks), showing exact decryption recovery and nontrivial
encryption (`C ≠ X`) with a non-constant block function `F` and nonzero tweak `T`. -/
theorem fast_sector_gf128_nonvacuity :
    ∃ (F : AdjoinRoot fastFieldPoly128 → AdjoinRoot fastFieldPoly128)
      (bin : ℕ → AdjoinRoot fastFieldPoly128)
      (fStr T : AdjoinRoot fastFieldPoly128)
      (X : FastMessage (AdjoinRoot fastFieldPoly128)),
      X.numBlocks = 256 ∧
        T ≠ 0 ∧
        fastHornerDecrypt F bin fStr T (fastHornerEncrypt F bin fStr T X) = X ∧
        fastBrwDecrypt F bin fStr T (fastBrwEncrypt F bin fStr T X) = X ∧
        fastBrwEncrypt F bin fStr T X ≠ X := by
  let α : AdjoinRoot fastFieldPoly128 := AdjoinRoot.root fastFieldPoly128
  let e := bitStringEquivAdjoinRoot fastFieldPoly128_monic fastFieldPoly128_natDegree
  let bin : ℕ → AdjoinRoot fastFieldPoly128 := fun i => e (binN 128 i)
  let F : AdjoinRoot fastFieldPoly128 → AdjoinRoot fastFieldPoly128 := fun x => x + 1
  let fStr : AdjoinRoot fastFieldPoly128 := α
  let T : AdjoinRoot fastFieldPoly128 := α
  let X : FastMessage (AdjoinRoot fastFieldPoly128) :=
    ⟨0, 0, List.replicate 254 0⟩
  have hα_ne : α ≠ 0 := by
    intro h0
    have h1 := AdjoinRoot.mk_ne_zero_of_natDegree_lt fastFieldPoly128_monic Polynomial.X_ne_zero
      (by rw [Polynomial.natDegree_X, fastFieldPoly128_natDegree]; omega)
    exact h1 (by simpa [α, AdjoinRoot.mk_X] using h0)
  have h2 := add_self_adjoinRoot_zmod_two fastFieldPoly128
  have hlenX : X.tail.length = 254 := List.length_replicate
  have hnumX : X.numBlocks = 256 := by rw [FastMessage.numBlocks, hlenX]
  refine ⟨F, bin, fStr, T, X, hnumX, hα_ne,
    fastHornerDecrypt_fastHornerEncrypt h2 F bin fStr T X,
    fastBrwDecrypt_fastBrwEncrypt h2 F bin fStr T X, ?_⟩
  intro heq
  have htail := congrArg FastMessage.tail heq
  have hlenC : (fastBrwEncrypt F bin fStr T X).tail.length = 254 := by
    rw [fastBrwEncrypt, length_fastEncrypt_tail, hlenX]
  have h0 : (fastBrwEncrypt F bin fStr T X).tail[0]'(by omega) = 0 := by
    have hget := congrArg (fun l : List _ => l[0]?) htail
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hget
    have hval := Option.some.inj hget
    simpa only [X, List.getElem_replicate] using hval
  have h1 : (fastBrwEncrypt F bin fStr T X).tail[1]'(by omega) = 0 := by
    have hget := congrArg (fun l : List _ => l[1]?) htail
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hget
    have hval := Option.some.inj hget
    simpa only [X, List.getElem_replicate] using hval
  simp only [fastBrwEncrypt, fastEncrypt, getElem_fastCtr, X, List.getElem_replicate,
    add_zero, F] at h0 h1
  set Z := (layerH (fStr + 1) (fastBrwHash (fStr + 1)) 0 0 (List.replicate 254 0) T).2 +
    (fastFeistel (fun x => x + 1)
      (layerH (fStr + 1) (fastBrwHash (fStr + 1)) 0 0 (List.replicate 254 0) T)).1
  have hbin : bin 1 = bin 2 := by
    have hsum : (Z + bin 1 + 1) + (Z + bin 2 + 1) = 0 := by rw [h0, h1, add_zero]
    have hcancel : (Z + bin 1 + 1) + (Z + bin 2 + 1) = bin 1 + bin 2 := by
      have hZ := h2 Z
      have h1' := h2 (1 : AdjoinRoot fastFieldPoly128)
      calc (Z + bin 1 + 1) + (Z + bin 2 + 1)
          = (Z + Z) + (1 + 1) + (bin 1 + bin 2) := by ring
        _ = bin 1 + bin 2 := by rw [hZ, h1', add_zero, zero_add]
    rw [hcancel] at hsum
    calc bin 1 = bin 1 + (bin 2 + bin 2) := by rw [h2, add_zero]
      _ = (bin 1 + bin 2) + bin 2 := by ring
      _ = bin 2 := by rw [hsum, zero_add]
  have h12 : (1 : ℕ) = 2 :=
    binN_injective_on (n := 128) (by norm_num) (by norm_num) (e.injective hbin)
  omega

end Papers.arxiv_2408_14113
