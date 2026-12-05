module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh, Maksym
   Kolisnyk, Svitlana Khalimova, Oleksandr Sievierinov, "SIGNLINE: Digital signature scheme
   based on linear equations cryptosystem", arXiv:2405.16227, https://arxiv.org/abs/2405.16227.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Core Definitions for SIGNLINE (`arXiv:2405.16227`)

This module defines the algebraic and cryptographic carriers for the SIGNLINE digital signature
scheme from Gennady Khalimov, Yevgen Kotukh, Maksym Kolisnyk, Svitlana Khalimova, and
Oleksandr Sievierinov, *"SIGNLINE: Digital signature scheme based on linear equations
cryptosystem"* (`arXiv:2405.16227`).

## Main definitions

* `add_self_zmod2`, `neg_eq_self_zmod2`, `add_eq_iff_eq_add_zmod2`, `add_add_cancel_right_zmod2`,
  `add_add_cancel_left_zmod2`: characteristic-2 bitwise-XOR cancellation identities over
  `ZMod 2`-modules used throughout Steps 1–5.
* `BlockArray`, `BlockArray.eval`, `BlockArray.IsLogSignature`: block arrays of type
  `(r₁, …, rₛ)` over a finite field or `𝔽₂`-vector space and their evaluation map (§3.2 Steps 1–2).
* `mixedRadixEncode`: the mixed-radix decomposition of `m`-bit strings for power-of-two block
  types (§3.2 Step 1, `paper.md:148`).
* `simpleLogSig`, `applyNoise`, `permuteBlocks`, `splitHalfPerm`, `mergePairs`,
  `permuteRecords`, `scaleField`, `applyLinearEquiv`, `shiftBlocks`, `step1Type2`,
  `step1Type4`: the Step 1 logarithmic signature transformations `ρ₁`–`ρ₇` (§3.2 Step 1).
* `LinearSystemSpec`, `linApply`, `SecretKey`, `PublicKey`, `SecretKey.IsValid`: the
  underdetermined binary linear system and key-generation relations with all standing hypotheses
  (§3.2 Steps 2–3).
* `signDet`, `verify`, `signlineScheme`: SIGNLINE signing, verification, and its instantiation as
  a `Cslib.Crypto.Signature.Scheme` (§3.2 Steps 4–5).
-/

public section

namespace Papers.arxiv_2405_16227

open Cslib.Crypto

section CharTwo

variable {F : Type*} [AddCommGroup F] [Module (ZMod 2) F]

/-- Every element of a `ZMod 2`-module has additive order dividing `2` (`x + x = 0`). -/
theorem add_self_zmod2 (x : F) : x + x = 0 := by
  have h : (1 : ZMod 2) • x + (1 : ZMod 2) • x = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
  have h2 : ((1 : ZMod 2) + 1) = 0 := by decide
  simpa [h2] using h

/-- Subtraction equals addition in a `ZMod 2`-module. -/
theorem neg_eq_self_zmod2 (x : F) : -x = x :=
  (eq_neg_of_add_eq_zero_left (add_self_zmod2 x)).symm

/-- In a `ZMod 2`-module, `x + y = z ↔ x = z + y`. -/
theorem add_eq_iff_eq_add_zmod2 (x y z : F) : x + y = z ↔ x = z + y := by
  constructor <;> intro h
  · rw [← h, add_assoc, add_self_zmod2, add_zero]
  · rw [h, add_assoc, add_self_zmod2, add_zero]

/-- In a `ZMod 2`-module, cancelling a repeated summand leaves the remaining term. -/
theorem add_add_cancel_right_zmod2 (x y : F) : x + y + y = x := by
  rw [add_assoc, add_self_zmod2, add_zero]

/-- In a `ZMod 2`-module, cancelling a repeated left summand leaves the remaining term. -/
theorem add_add_cancel_left_zmod2 (x y : F) : x + (x + y) = y := by
  rw [← add_assoc, add_self_zmod2, zero_add]

end CharTwo

/-! ### Logarithmic Signature Block Arrays (§3.2 Steps 1–2) -/

/-- Input tuple `(R₁, …, Rₛ)` selecting one record index `Rⱼ < rⱼ` from each block `j`. -/
abbrev ArrayInput (s : ℕ) (r : Fin s → ℕ) : Type :=
  (j : Fin s) → Fin (r j)

/-- An `s`-block array of type `(r 0, …, r (s - 1))` with entries in `F` (§3.2 Steps 1–2). -/
@[ext]
structure BlockArray (F : Type*) (s : ℕ) (r : Fin s → ℕ) where
  /-- Record `i` in block `j`. -/
  entry : (j : Fin s) → Fin (r j) → F

namespace BlockArray

variable {F : Type*} {s : ℕ} {r : Fin s → ℕ}

instance [Add F] : Add (BlockArray F s r) where
  add a b := ⟨fun j i ↦ a.entry j i + b.entry j i⟩

instance [Zero F] : Zero (BlockArray F s r) where
  zero := ⟨fun _ _ ↦ 0⟩

@[simp]
theorem add_entry [Add F] (a b : BlockArray F s r) (j : Fin s) (i : Fin (r j)) :
    (a + b).entry j i = a.entry j i + b.entry j i := by rfl

@[simp]
theorem zero_entry [Zero F] (j : Fin s) (i : Fin (r j)) :
    (0 : BlockArray F s r).entry j i = 0 := by rfl

/-- Evaluation of a block array at an input tuple `R` by summing one selected entry per block
(§3.2 Step 1, `paper.md:153`, `paper.md:213`). -/
def eval [AddCommMonoid F] (β : BlockArray F s r) (R : ArrayInput s r) : F :=
  ∑ j : Fin s, β.entry j (R j)

/-- Expansion of `BlockArray.eval` as a finite sum over blocks. -/
theorem eval_eq_sum [AddCommMonoid F] (β : BlockArray F s r) (R : ArrayInput s r) :
    β.eval R = ∑ j : Fin s, β.entry j (R j) := by rfl

theorem eval_add [AddCommMonoid F] (a b : BlockArray F s r) (R : ArrayInput s r) :
    (a + b).eval R = a.eval R + b.eval R := by
  simp [eval, Finset.sum_add_distrib]

@[simp]
theorem eval_zero [AddCommMonoid F] (R : ArrayInput s r) :
    (0 : BlockArray F s r).eval R = 0 := by
  simp [eval]

/-- A block array is a (uniquely factorable) logarithmic signature when its evaluation map is a
bijection (§3.2 Step 1, `paper.md:58`, `paper.md:271–273`). -/
def IsLogSignature [AddCommMonoid F] (β : BlockArray F s r) : Prop :=
  Function.Bijective β.eval

/-- Characterization of `IsLogSignature` as bijectivity of evaluation. -/
theorem isLogSignature_iff [AddCommMonoid F] (β : BlockArray F s r) :
    β.IsLogSignature ↔ Function.Bijective β.eval := by rfl

/-- The unique factorization inverse `β⁻¹ : F → ArrayInput s r` of a bijective logarithmic
signature (§3.2 Step 4, `paper.md:273`). -/
noncomputable def factor [AddCommMonoid F] (β : BlockArray F s r) (hβ : β.IsLogSignature) :
    F → ArrayInput s r :=
  (Equiv.ofBijective β.eval hβ).symm

/-- Factorization is a right inverse of evaluation. -/
theorem eval_factor [AddCommMonoid F] (β : BlockArray F s r) (hβ : β.IsLogSignature) (y : F) :
    β.eval (β.factor hβ y) = y :=
  (Equiv.ofBijective β.eval hβ).apply_symm_apply y

/-- Factorization is a left inverse of evaluation. -/
theorem factor_eval [AddCommMonoid F] (β : BlockArray F s r) (hβ : β.IsLogSignature)
    (R : ArrayInput s r) : β.factor hβ (β.eval R) = R :=
  (Equiv.ofBijective β.eval hβ).symm_apply_apply R

end BlockArray

/-! ### Mixed-Radix Bit-String Encoding (§3.2 Step 1, `paper.md:148`) -/

/-- Cumulative bit-width offset `∑ i < j, b i` for block `j`. -/
def bitOffset {s : ℕ} (b : Fin s → ℕ) (j : Fin s) : ℕ :=
  ∑ i ∈ Finset.univ.filter (· < j), b i

/-- Explicit sum formula for `bitOffset`. -/
theorem bitOffset_eq {s : ℕ} (b : Fin s → ℕ) (j : Fin s) :
    bitOffset b j = ∑ i ∈ Finset.univ.filter (· < j), b i := by rfl

/-- Mixed-radix encoding `∑ j, 2 ^ (∑ i < j, b i) * Rⱼ` of a tuple `R` of bit-widths `b`
(`paper.md:148`). -/
def mixedRadixEncode {s : ℕ} (b : Fin s → ℕ) (R : ArrayInput s (fun j ↦ 2 ^ b j)) : ℕ :=
  ∑ j : Fin s, 2 ^ bitOffset b j * (R j).val

/-- Explicit sum formula for `mixedRadixEncode`. -/
theorem mixedRadixEncode_eq {s : ℕ} (b : Fin s → ℕ) (R : ArrayInput s (fun j ↦ 2 ^ b j)) :
    mixedRadixEncode b R = ∑ j : Fin s, 2 ^ bitOffset b j * (R j).val := by rfl

/-! ### Step 1 Logarithmic Signature Transformations `ρ₁`–`ρ₇` (§3.2 Step 1, `paper.md:53–122`) -/

/-- Type of strictly lower-triangular binary noise bits for transformation `ρ₁` (`paper.md:75`). -/
abbrev TriangularNoise (m : ℕ) : Type :=
  (j : Fin m) → (k : Fin m) → k < j → ZMod 2

/-- Simple factorization logarithmic signature `β₁` of type `(2, …, 2)` generated by an
`𝔽₂`-basis `e` of `F`: block `j` has entries `(0, e j)` (`paper.md:58,73`). -/
noncomputable def simpleLogSig {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] {m : ℕ}
    (e : Module.Basis (Fin m) (ZMod 2) F) : BlockArray F m (fun _ ↦ 2) where
  entry j i := if i.val = 0 then 0 else e j

/-- Entry formula for `simpleLogSig`. -/
theorem simpleLogSig_entry {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] {m : ℕ}
    (e : Module.Basis (Fin m) (ZMod 2) F) (j : Fin m) (i : Fin 2) :
    (simpleLogSig e).entry j i = if i.val = 0 then 0 else e j := by rfl

/-- Transformation `ρ₁`: inject strictly lower-triangular noise into the simple logarithmic
signature `β₁` of type `(2, …, 2)` (`paper.md:59,75`). -/
noncomputable def applyNoise {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] {m : ℕ}
    (e : Module.Basis (Fin m) (ZMod 2) F) (noise : TriangularNoise m) :
    BlockArray F m (fun _ ↦ 2) where
  entry j i :=
    if i.val = 0 then 0
    else e j + ∑ k : Fin m, if h : k < j then noise j k h • e k else 0

/-- Entry formula for `applyNoise`. -/
theorem applyNoise_entry {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] {m : ℕ}
    (e : Module.Basis (Fin m) (ZMod 2) F) (noise : TriangularNoise m) (j : Fin m) (i : Fin 2) :
    (applyNoise e noise).entry j i =
      if i.val = 0 then 0
      else e j + ∑ k : Fin m, if h : k < j then noise j k h • e k else 0 := by rfl

/-- Transformation `ρ₂`: permute the blocks of a uniform-type block array (`paper.md:61,78–80`). -/
def permuteBlocks {F : Type*} {s r₀ : ℕ} (π : Equiv.Perm (Fin s))
    (β : BlockArray F s (fun _ ↦ r₀)) : BlockArray F s (fun _ ↦ r₀) where
  entry j i := β.entry (π j) i

/-- Entry formula for `permuteBlocks`. -/
theorem permuteBlocks_entry {F : Type*} {s r₀ : ℕ} (π : Equiv.Perm (Fin s))
    (β : BlockArray F s (fun _ ↦ r₀)) (j : Fin s) (i : Fin r₀) :
    (permuteBlocks π β).entry j i = β.entry (π j) i := by rfl

/-- Split-half block permutation on `2 * h` blocks, permuting the first `h` blocks and second `h`
blocks independently (`paper.md:78–80`). -/
def splitHalfPerm {h : ℕ} (π₁ π₂ : Equiv.Perm (Fin h)) : Equiv.Perm (Fin (2 * h)) where
  toFun j :=
    if hj : j.val < h then ⟨(π₁ ⟨j.val, hj⟩).val, by omega⟩
    else ⟨h + (π₂ ⟨j.val - h, by omega⟩).val, by omega⟩
  invFun j :=
    if hj : j.val < h then ⟨(π₁.symm ⟨j.val, hj⟩).val, by omega⟩
    else ⟨h + (π₂.symm ⟨j.val - h, by omega⟩).val, by omega⟩
  left_inv j := by
    ext
    by_cases hj : j.val < h
    · have h1 : (π₁ ⟨j.val, hj⟩).val < h := (π₁ ⟨j.val, hj⟩).isLt
      simp [hj, h1]
    · have h2 : ¬ (h + (π₂ ⟨j.val - h, by omega⟩).val < h) := by omega
      simp [hj, h2]
      omega
  right_inv j := by
    ext
    by_cases hj : j.val < h
    · have h1 : (π₁.symm ⟨j.val, hj⟩).val < h := (π₁.symm ⟨j.val, hj⟩).isLt
      simp [hj, h1]
    · have h2 : ¬ (h + (π₂.symm ⟨j.val - h, by omega⟩).val < h) := by omega
      simp [hj, h2]
      omega

/-- Action of `splitHalfPerm` on the first half of indices. -/
theorem splitHalfPerm_apply_lt {h : ℕ} (π₁ π₂ : Equiv.Perm (Fin h))
    (j : Fin (2 * h)) (hj : j.val < h) :
    (splitHalfPerm π₁ π₂ j).val = (π₁ ⟨j.val, hj⟩).val := by
  simp [splitHalfPerm, hj]

/-- Action of `splitHalfPerm` on the second half of indices. -/
theorem splitHalfPerm_apply_ge {h : ℕ} (π₁ π₂ : Equiv.Perm (Fin h))
    (j : Fin (2 * h)) (hj : ¬ j.val < h) :
    (splitHalfPerm π₁ π₂ j).val = h + (π₂ ⟨j.val - h, by omega⟩).val := by
  simp [splitHalfPerm, hj]

/-- Standard 2-bit encoding `Fin 4 ≃ Fin 2 × Fin 2` mapping `i ↦ (i % 2, i / 2)`. -/
def fin4EquivPair : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun i := (⟨i.val % 2, by omega⟩, ⟨i.val / 2, by omega⟩)
  invFun p := ⟨p.1.val + 2 * p.2.val, by omega⟩
  left_inv i := by ext; dsimp; omega
  right_inv p := by ext <;> dsimp <;> omega

/-- Forward map of `fin4EquivPair`. -/
theorem fin4EquivPair_apply (i : Fin 4) :
    fin4EquivPair i = (⟨i.val % 2, by omega⟩, ⟨i.val / 2, by omega⟩) := by rfl

/-- Inverse map of `fin4EquivPair`. -/
theorem fin4EquivPair_symm_apply (p : Fin 2 × Fin 2) :
    fin4EquivPair.symm p = ⟨p.1.val + 2 * p.2.val, by omega⟩ := by rfl

/-- Transformation `ρ₃`: merge pairs of size-2 blocks (one from the first half, one from the
second half) into `h` blocks of size `4`, converting type `(2, …, 2)` to `(4, …, 4)`
(`paper.md:82`). -/
def mergePairs {F : Type*} [Add F] {h : ℕ} (β : BlockArray F (2 * h) (fun _ ↦ 2)) :
    BlockArray F h (fun _ ↦ 4) where
  entry j i :=
    let p := fin4EquivPair i
    β.entry ⟨j.val, by omega⟩ p.1 + β.entry ⟨h + j.val, by omega⟩ p.2

/-- Entry formula for `mergePairs`. -/
theorem mergePairs_entry {F : Type*} [Add F] {h : ℕ} (β : BlockArray F (2 * h) (fun _ ↦ 2))
    (j : Fin h) (i : Fin 4) :
    (mergePairs β).entry j i =
      β.entry ⟨j.val, by omega⟩ (fin4EquivPair i).1 +
        β.entry ⟨h + j.val, by omega⟩ (fin4EquivPair i).2 := by rfl

/-- Transformation `ρ₄`: independently permute the records inside each block (`paper.md:63,84`). -/
def permuteRecords {F : Type*} {s : ℕ} {r : Fin s → ℕ}
    (π : (j : Fin s) → Equiv.Perm (Fin (r j))) (β : BlockArray F s r) : BlockArray F s r where
  entry j i := β.entry j (π j i)

/-- Entry formula for `permuteRecords`. -/
theorem permuteRecords_entry {F : Type*} {s : ℕ} {r : Fin s → ℕ}
    (π : (j : Fin s) → Equiv.Perm (Fin (r j))) (β : BlockArray F s r)
    (j : Fin s) (i : Fin (r j)) :
    (permuteRecords π β).entry j i = β.entry j (π j i) := by rfl

/-- Transformation `ρ₅`: multiply every entry by a nonzero field element `γ ∈ Fˣ`
(`paper.md:65,86,121`). -/
def scaleField {F : Type*} [CommRing F] (γ : Fˣ) {s : ℕ} {r : Fin s → ℕ}
    (β : BlockArray F s r) : BlockArray F s r where
  entry j i := (γ : F) * β.entry j i

/-- Entry formula for `scaleField`. -/
theorem scaleField_entry {F : Type*} [CommRing F] (γ : Fˣ) {s : ℕ} {r : Fin s → ℕ}
    (β : BlockArray F s r) (j : Fin s) (i : Fin (r j)) :
    (scaleField γ β).entry j i = (γ : F) * β.entry j i := by rfl

/-- Transformation `ρ₆`: apply an invertible `𝔽₂`-linear transformation `σ` to every entry
(`paper.md:67,88–89,121`). -/
def applyLinearEquiv {F : Type*} [AddCommGroup F] [Module (ZMod 2) F]
    (σ : F ≃ₗ[ZMod 2] F) {s : ℕ} {r : Fin s → ℕ}
    (β : BlockArray F s r) : BlockArray F s r where
  entry j i := σ (β.entry j i)

/-- Entry formula for `applyLinearEquiv`. -/
theorem applyLinearEquiv_entry {F : Type*} [AddCommGroup F] [Module (ZMod 2) F]
    (σ : F ≃ₗ[ZMod 2] F) {s : ℕ} {r : Fin s → ℕ}
    (β : BlockArray F s r) (j : Fin s) (i : Fin (r j)) :
    (applyLinearEquiv σ β).entry j i = σ (β.entry j i) := by rfl

/-- Transformation `ρ₇`: add a constant shift `t j` to every entry in block `j`
(`paper.md:91–92,121`). -/
def shiftBlocks {F : Type*} [Add F] {s : ℕ} {r : Fin s → ℕ}
    (t : Fin s → F) (β : BlockArray F s r) : BlockArray F s r where
  entry j i := β.entry j i + t j

/-- Entry formula for `shiftBlocks`. -/
theorem shiftBlocks_entry {F : Type*} [Add F] {s : ℕ} {r : Fin s → ℕ}
    (t : Fin s → F) (β : BlockArray F s r) (j : Fin s) (i : Fin (r j)) :
    (shiftBlocks t β).entry j i = β.entry j i + t j := by rfl

/-- Full Step-1 pipeline producing a type `(2, …, 2)` logarithmic signature
(`paper.md:55–68,359`). -/
noncomputable def step1Type2 {F : Type*} [Field F] [Module (ZMod 2) F] {m : ℕ}
    (e : Module.Basis (Fin m) (ZMod 2) F)
    (noise : TriangularNoise m) (πB : Equiv.Perm (Fin m))
    (πR : Fin m → Equiv.Perm (Fin 2)) (γ : Fˣ) (σ : F ≃ₗ[ZMod 2] F)
    (t : Fin m → F) : BlockArray F m (fun _ ↦ 2) :=
  shiftBlocks t <| applyLinearEquiv σ <| scaleField γ <|
    permuteRecords πR <| permuteBlocks πB <| applyNoise e noise

/-- Expansion of `step1Type2` into its constituent Step-1 transformations. -/
theorem step1Type2_eq {F : Type*} [Field F] [Module (ZMod 2) F] {m : ℕ}
    (e : Module.Basis (Fin m) (ZMod 2) F)
    (noise : TriangularNoise m) (πB : Equiv.Perm (Fin m))
    (πR : Fin m → Equiv.Perm (Fin 2)) (γ : Fˣ) (σ : F ≃ₗ[ZMod 2] F)
    (t : Fin m → F) :
    step1Type2 e noise πB πR γ σ t =
      shiftBlocks t (applyLinearEquiv σ (scaleField γ
        (permuteRecords πR (permuteBlocks πB (applyNoise e noise))))) := by rfl

/-- Full Step-1 pipeline producing a merged type `(4, …, 4)` logarithmic signature
(`paper.md:73–98,119–122`). -/
noncomputable def step1Type4 {F : Type*} [Field F] [Module (ZMod 2) F] {h : ℕ}
    (e : Module.Basis (Fin (2 * h)) (ZMod 2) F)
    (noise : TriangularNoise (2 * h)) (π₁ π₂ : Equiv.Perm (Fin h))
    (πR : Fin h → Equiv.Perm (Fin 4)) (γ : Fˣ) (σ : F ≃ₗ[ZMod 2] F)
    (t : Fin h → F) : BlockArray F h (fun _ ↦ 4) :=
  shiftBlocks t <| applyLinearEquiv σ <| scaleField γ <|
    permuteRecords πR <| mergePairs <| permuteBlocks (splitHalfPerm π₁ π₂) <| applyNoise e noise

/-- Expansion of `step1Type4` into its constituent Step-1 transformations. -/
theorem step1Type4_eq {F : Type*} [Field F] [Module (ZMod 2) F] {h : ℕ}
    (e : Module.Basis (Fin (2 * h)) (ZMod 2) F)
    (noise : TriangularNoise (2 * h)) (π₁ π₂ : Equiv.Perm (Fin h))
    (πR : Fin h → Equiv.Perm (Fin 4)) (γ : Fˣ) (σ : F ≃ₗ[ZMod 2] F)
    (t : Fin h → F) :
    step1Type4 e noise π₁ π₂ πR γ σ t =
      shiftBlocks t (applyLinearEquiv σ (scaleField γ
        (permuteRecords πR (mergePairs
          (permuteBlocks (splitHalfPerm π₁ π₂) (applyNoise e noise)))))) := by rfl

/-! ### Binary Linear System over `ZMod 2` (§3.2 Step 3, `paper.md:199–258`) -/

/-- Apply a binary matrix `A : Matrix α β (ZMod 2)` to a vector `x : β → F` in any
`ZMod 2`-module `F`. -/
def linApply {α β F : Type*} [Fintype β] [AddCommMonoid F] [Module (ZMod 2) F]
    (A : Matrix α β (ZMod 2)) (x : β → F) : α → F :=
  fun i ↦ ∑ j : β, A i j • x j

section LinApply

variable {α β γ F : Type*} [AddCommGroup F] [Module (ZMod 2) F]

/-- Entrywise expansion of `linApply`. -/
theorem linApply_apply [Fintype β] (A : Matrix α β (ZMod 2)) (x : β → F) (i : α) :
    linApply A x i = ∑ j : β, A i j • x j := by rfl

@[simp]
theorem linApply_zero [Fintype β] (A : Matrix α β (ZMod 2)) :
    linApply A (0 : β → F) = 0 := by
  funext i; simp [linApply]

theorem linApply_add [Fintype β] (A : Matrix α β (ZMod 2)) (x y : β → F) :
    linApply A (x + y) = linApply A x + linApply A y := by
  funext i; simp [linApply, smul_add, Finset.sum_add_distrib]

@[simp]
theorem linApply_one [Fintype α] [DecidableEq α] (x : α → F) :
    linApply (1 : Matrix α α (ZMod 2)) x = x := by
  funext i
  simp [linApply, Matrix.one_apply]

theorem linApply_mul [Fintype β] [Fintype γ] (A : Matrix α β (ZMod 2))
    (B : Matrix β γ (ZMod 2)) (x : γ → F) :
    linApply (A * B) x = linApply A (linApply B x) := by
  funext i
  simp only [linApply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

theorem linApply_inv_cancel_left [Fintype α] [DecidableEq α]
    {A : Matrix α α (ZMod 2)} (hA : IsUnit A.det) (x : α → F) :
    linApply A⁻¹ (linApply A x) = x := by
  rw [← linApply_mul, Matrix.nonsing_inv_mul A hA, linApply_one]

theorem linApply_inv_cancel_right [Fintype α] [DecidableEq α]
    {A : Matrix α α (ZMod 2)} (hA : IsUnit A.det) (x : α → F) :
    linApply A (linApply A⁻¹ x) = x := by
  rw [← linApply_mul, Matrix.mul_nonsing_inv A hA, linApply_one]

end LinApply

/-- Specification of an underdetermined system of `L` binary linear equations on an index set `I`,
with an explicit `L`-element dependent subset `depIdx` on which the `L × L` submatrix is
invertible over `ZMod 2` (§3.2 Step 3, `paper.md:201–258`). -/
@[ext]
structure LinearSystemSpec (I : Type*) [Fintype I] [DecidableEq I] (L : ℕ) where
  /-- Binary incidence matrix of the `L` equations. -/
  eqMatrix : Matrix (Fin L) I (ZMod 2)
  /-- Injection selecting the `L` dependent indices `I_L ⊆ I`. -/
  depIdx : Fin L ↪ I
  /-- Invertibility of the `L × L` dependent block over `ZMod 2`. -/
  depMatrix_isUnit : IsUnit (eqMatrix.submatrix id depIdx).det

namespace LinearSystemSpec

variable {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ}

/-- The `L × L` dependent submatrix `A_L` over `ZMod 2`. -/
def depMatrix (spec : LinearSystemSpec I L) : Matrix (Fin L) (Fin L) (ZMod 2) :=
  spec.eqMatrix.submatrix id spec.depIdx

/-- Entry formula for `depMatrix`. -/
theorem depMatrix_apply (spec : LinearSystemSpec I L) (i j : Fin L) :
    spec.depMatrix i j = spec.eqMatrix i (spec.depIdx j) := by rfl

/-- The dependent submatrix `spec.depMatrix` has unit determinant over `ZMod 2`. -/
theorem isUnit_depMatrix_det (spec : LinearSystemSpec I L) : IsUnit spec.depMatrix.det := by
  simpa [depMatrix] using spec.depMatrix_isUnit

/-- The `Finset` of dependent indices `I_L ⊆ I`. -/
def depFinset (spec : LinearSystemSpec I L) : Finset I :=
  Finset.univ.map spec.depIdx

/-- Membership characterization for `depFinset`. -/
theorem mem_depFinset_iff (spec : LinearSystemSpec I L) (p : I) :
    p ∈ spec.depFinset ↔ ∃ l : Fin L, spec.depIdx l = p := by
  simp [depFinset]

/-- Every dependent index `spec.depIdx l` lies in `spec.depFinset`. -/
theorem depIdx_mem_depFinset (spec : LinearSystemSpec I L) (l : Fin L) :
    spec.depIdx l ∈ spec.depFinset := by
  simp [depFinset]

/-- The subtype of free indices `I_{K-L} = I \ I_L`. -/
abbrev FreeIdx (spec : LinearSystemSpec I L) : Type _ :=
  { p : I // p ∉ spec.depFinset }

/-- The `L × (K - L)` free submatrix `A_{K-L}` over `ZMod 2`. -/
def freeMatrix (spec : LinearSystemSpec I L) : Matrix (Fin L) spec.FreeIdx (ZMod 2) :=
  spec.eqMatrix.submatrix id Subtype.val

/-- Entry formula for `freeMatrix`. -/
theorem freeMatrix_apply (spec : LinearSystemSpec I L) (l : Fin L) (p : spec.FreeIdx) :
    spec.freeMatrix l p = spec.eqMatrix l p.1 := by rfl

/-- Restrict a family indexed by `I` to the dependent indices `I_L`. -/
def depPart (spec : LinearSystemSpec I L) {α : I → Type*} (x : (p : I) → α p) :
    (l : Fin L) → α (spec.depIdx l) :=
  fun l ↦ x (spec.depIdx l)

/-- Evaluation formula for `depPart`. -/
theorem depPart_apply (spec : LinearSystemSpec I L) {α : I → Type*} (x : (p : I) → α p)
    (l : Fin L) : spec.depPart x l = x (spec.depIdx l) := by rfl

/-- Restrict a family indexed by `I` to the free indices `I_{K-L}`. -/
def freePart (spec : LinearSystemSpec I L) {α : I → Type*} (x : (p : I) → α p) :
    (p : spec.FreeIdx) → α p.1 :=
  fun p ↦ x p.1

/-- Evaluation formula for `freePart`. -/
theorem freePart_apply (spec : LinearSystemSpec I L) {α : I → Type*} (x : (p : I) → α p)
    (p : spec.FreeIdx) : spec.freePart x p = x p.1 := by rfl

/-- Recover the unique index `l : Fin L` for a dependent index `p ∈ spec.depFinset`. -/
noncomputable def depIndexOf (spec : LinearSystemSpec I L) (p : I) (hp : p ∈ spec.depFinset) :
    Fin L :=
  ((spec.mem_depFinset_iff p).mp hp).choose

/-- `depIndexOf` is a right inverse of `depIdx` on `depFinset`. -/
theorem depIdx_depIndexOf (spec : LinearSystemSpec I L) {p : I} (hp : p ∈ spec.depFinset) :
    spec.depIdx (spec.depIndexOf p hp) = p :=
  ((spec.mem_depFinset_iff p).mp hp).choose_spec

/-- `depIndexOf` is a left inverse of `depIdx`. -/
theorem depIndexOf_depIdx (spec : LinearSystemSpec I L) (l : Fin L) :
    spec.depIndexOf (spec.depIdx l) (spec.depIdx_mem_depFinset l) = l :=
  spec.depIdx.injective (spec.depIdx_depIndexOf _)

/-- Recombine dependent and free components into a full `I`-indexed family. -/
noncomputable def combine (spec : LinearSystemSpec I L) {α : I → Type*}
    (xL : (l : Fin L) → α (spec.depIdx l)) (xF : (p : spec.FreeIdx) → α p.1) (p : I) : α p :=
  if hp : p ∈ spec.depFinset then
    spec.depIdx_depIndexOf hp ▸ xL (spec.depIndexOf p hp)
  else
    xF ⟨p, hp⟩

@[simp]
theorem combine_depIdx (spec : LinearSystemSpec I L) {α : I → Type*}
    (xL : (l : Fin L) → α (spec.depIdx l)) (xF : (p : spec.FreeIdx) → α p.1) (l : Fin L) :
    spec.combine xL xF (spec.depIdx l) = xL l := by
  have hp : spec.depIdx l ∈ spec.depFinset := spec.depIdx_mem_depFinset l
  simp only [combine, dite_eq_left hp]
  generalize_proofs h
  generalize hidx : spec.depIndexOf (spec.depIdx l) hp = l' at h ⊢
  have hl : l' = l := hidx ▸ spec.depIndexOf_depIdx l
  subst hl
  rfl

@[simp]
theorem combine_free (spec : LinearSystemSpec I L) {α : I → Type*}
    (xL : (l : Fin L) → α (spec.depIdx l)) (xF : (p : spec.FreeIdx) → α p.1)
    (p : spec.FreeIdx) : spec.combine xL xF p.1 = xF p := by
  simp only [combine, dite_eq_right p.2]

@[simp]
theorem depPart_combine (spec : LinearSystemSpec I L) {α : I → Type*}
    (xL : (l : Fin L) → α (spec.depIdx l)) (xF : (p : spec.FreeIdx) → α p.1) :
    spec.depPart (spec.combine xL xF) = xL := by
  funext l; exact spec.combine_depIdx xL xF l

@[simp]
theorem freePart_combine (spec : LinearSystemSpec I L) {α : I → Type*}
    (xL : (l : Fin L) → α (spec.depIdx l)) (xF : (p : spec.FreeIdx) → α p.1) :
    spec.freePart (spec.combine xL xF) = xF := by
  funext p; exact spec.combine_free xL xF p

@[simp]
theorem combine_depPart_freePart (spec : LinearSystemSpec I L) {α : I → Type*}
    (x : (p : I) → α p) : spec.combine (spec.depPart x) (spec.freePart x) = x := by
  funext p
  by_cases hp : p ∈ spec.depFinset
  · simp only [combine, dite_eq_left hp, depPart]
    generalize_proofs h
    generalize spec.depIndexOf p hp = l at h ⊢
    cases h
    rfl
  · simp only [combine, dite_eq_right hp, freePart]

/-- Decomposition of `linApply spec.eqMatrix x` into dependent and free parts. -/
theorem linApply_eq_dep_add_free {F : Type*} [AddCommGroup F] [Module (ZMod 2) F]
    (spec : LinearSystemSpec I L) (x : I → F) :
    linApply spec.eqMatrix x =
      linApply spec.depMatrix (spec.depPart x) + linApply spec.freeMatrix (spec.freePart x) := by
  funext l
  simp only [linApply, Pi.add_apply, depMatrix, freeMatrix, depPart, freePart,
    Matrix.submatrix_apply, id_eq]
  rw [← Finset.sum_add_sum_compl spec.depFinset]
  congr 1
  · simp [depFinset, Finset.sum_map]
  · refine Finset.sum_bij (fun p hp ↦ (⟨p, Finset.mem_compl.mp hp⟩ : spec.FreeIdx))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro a _ b _ h; exact congrArg Subtype.val h
    · intro ⟨p, hp⟩ _; exact ⟨p, Finset.mem_compl.mpr hp, rfl⟩

/-- Exact solution of the linear system `A x = U` for the dependent components `x_L` in terms of
the right-hand side `U` and the free components `x_{K-L}` (§3.2 Step 3). -/
theorem linApply_eq_iff {F : Type*} [AddCommGroup F] [Module (ZMod 2) F]
    (spec : LinearSystemSpec I L) (x : I → F) (U : Fin L → F) :
    linApply spec.eqMatrix x = U ↔
      spec.depPart x =
        linApply spec.depMatrix⁻¹ (U + linApply spec.freeMatrix (spec.freePart x)) := by
  rw [spec.linApply_eq_dep_add_free, add_eq_iff_eq_add_zmod2]
  constructor <;> intro h
  · rw [← h, linApply_inv_cancel_left spec.isUnit_depMatrix_det]
  · rw [h, linApply_inv_cancel_right spec.isUnit_depMatrix_det]

/-- Cardinality of the free index set `I_{K-L}` is `|I| - L`. -/
theorem card_freeIdx (spec : LinearSystemSpec I L) :
    Fintype.card spec.FreeIdx = Fintype.card I - L := by
  have h1 : Fintype.card spec.FreeIdx = spec.depFinsetᶜ.card := by
    rw [Fintype.card_subtype]
    congr 1
    ext p
    simp
  rw [h1, Finset.card_compl, depFinset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

end LinearSystemSpec

/-! ### SIGNLINE Keys, Signing & Verification (§3.2 Steps 2, 4, 5, `paper.md:162–308`) -/

/-- Secret key material `(β_K, α_K, t_K, τ_K)` for SIGNLINE (§3.2 Step 2, `paper.md:164–197`). -/
@[ext]
structure SecretKey (F : Type*) (I : Type*) (s : I → ℕ) (r : (p : I) → Fin (s p) → ℕ) where
  /-- Secret logarithmic signatures `β_{k₁, k₂}`. -/
  beta : (p : I) → BlockArray F (s p) (r p)
  /-- Random masking arrays `α_{k₁, k₂}`. -/
  alpha : (p : I) → BlockArray F (s p) (r p)
  /-- Block shifts `t_{k₁, k₂}` masking `β_{k₁, k₂}`. -/
  tShift : (p : I) → Fin (s p) → F
  /-- Dependent block shifts `τ_{k₁, k₂}` masking `α_{k₁, k₂}`. -/
  tauShift : (p : I) → Fin (s p) → F

/-- Public key material `(γ_K, λ_K)` for SIGNLINE (§3.2 Step 2, `paper.md:183–197`). -/
@[ext]
structure PublicKey (F : Type*) (I : Type*) (s : I → ℕ) (r : (p : I) → Fin (s p) → ℕ) where
  /-- Public masked signature arrays `γ_{k₁, k₂} = β_{k₁, k₂} + t + α_{k₁, k₂}`. -/
  gamma : (p : I) → BlockArray F (s p) (r p)
  /-- Public mask arrays `λ_{k₁, k₂} = α_{k₁, k₂} + τ`. -/
  lambda : (p : I) → BlockArray F (s p) (r p)

/-- Derive the public key `(γ_K, λ_K)` from secret key material `(β_K, α_K, t_K, τ_K)`
(`paper.md:187–188`). -/
def SecretKey.toPublicKey {F I : Type*} [Add F] {s : I → ℕ} {r : (p : I) → Fin (s p) → ℕ}
    (sk : SecretKey F I s r) : PublicKey F I s r where
  gamma p := ⟨fun j i ↦ (sk.beta p).entry j i + sk.tShift p j + (sk.alpha p).entry j i⟩
  lambda p := ⟨fun j i ↦ (sk.alpha p).entry j i + sk.tauShift p j⟩

/-- Entry formula for the `γ` component of `SecretKey.toPublicKey`. -/
theorem SecretKey.toPublicKey_gamma_entry {F I : Type*} [Add F] {s : I → ℕ}
    {r : (p : I) → Fin (s p) → ℕ} (sk : SecretKey F I s r) (p : I)
    (j : Fin (s p)) (i : Fin (r p j)) :
    (sk.toPublicKey.gamma p).entry j i =
      (sk.beta p).entry j i + sk.tShift p j + (sk.alpha p).entry j i := by rfl

/-- Entry formula for the `λ` component of `SecretKey.toPublicKey`. -/
theorem SecretKey.toPublicKey_lambda_entry {F I : Type*} [Add F] {s : I → ℕ}
    {r : (p : I) → Fin (s p) → ℕ} (sk : SecretKey F I s r) (p : I)
    (j : Fin (s p)) (i : Fin (r p j)) :
    (sk.toPublicKey.lambda p).entry j i =
      (sk.alpha p).entry j i + sk.tauShift p j := by rfl

/-- Total block shift `T_p = ∑ j, t_{p, j}` for array `p`. -/
def SecretKey.totalTShift {F I : Type*} [AddCommMonoid F] {s : I → ℕ}
    {r : (p : I) → Fin (s p) → ℕ} (sk : SecretKey F I s r) (p : I) : F :=
  ∑ j : Fin (s p), sk.tShift p j

/-- Sum expansion of `SecretKey.totalTShift`. -/
theorem SecretKey.totalTShift_eq {F I : Type*} [AddCommMonoid F] {s : I → ℕ}
    {r : (p : I) → Fin (s p) → ℕ} (sk : SecretKey F I s r) (p : I) :
    sk.totalTShift p = ∑ j : Fin (s p), sk.tShift p j := by rfl

/-- Total dependent shift `𝒯_p = ∑ j, τ_{p, j}` for array `p`. -/
def SecretKey.totalTauShift {F I : Type*} [AddCommMonoid F] {s : I → ℕ}
    {r : (p : I) → Fin (s p) → ℕ} (sk : SecretKey F I s r) (p : I) : F :=
  ∑ j : Fin (s p), sk.tauShift p j

/-- Sum expansion of `SecretKey.totalTauShift`. -/
theorem SecretKey.totalTauShift_eq {F I : Type*} [AddCommMonoid F] {s : I → ℕ}
    {r : (p : I) → Fin (s p) → ℕ} (sk : SecretKey F I s r) (p : I) :
    sk.totalTauShift p = ∑ j : Fin (s p), sk.tauShift p j := by rfl

/-- Shifted secret evaluation `G_p(R_p) = β_p(R_p) + ∑ j, t_{p, j}` (§3.2 Step 4,
`paper.md:265`). -/
def SecretKey.evalG {F I : Type*} [AddCommMonoid F] {s : I → ℕ}
    {r : (p : I) → Fin (s p) → ℕ} (sk : SecretKey F I s r) (p : I)
    (R : ArrayInput (s p) (r p)) : F :=
  (sk.beta p).eval R + sk.totalTShift p

/-- Formula for `SecretKey.evalG`. -/
theorem SecretKey.evalG_eq {F I : Type*} [AddCommMonoid F] {s : I → ℕ}
    {r : (p : I) → Fin (s p) → ℕ} (sk : SecretKey F I s r) (p : I)
    (R : ArrayInput (s p) (r p)) :
    sk.evalG p R = (sk.beta p).eval R + sk.totalTShift p := by rfl

/-- Complete standing validity predicate for a SIGNLINE secret key relative to `spec`, retaining
every condition from §3.2 Steps 2 and 5 (`paper.md:174–197,301`). -/
structure SecretKey.IsValid {F I : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup F] [Module (ZMod 2) F] {L : ℕ}
    (spec : LinearSystemSpec I L) {s : I → ℕ} {r : (p : I) → Fin (s p) → ℕ}
    (sk : SecretKey F I s r) : Prop where
  /-- Every `β_p` is a bijective logarithmic signature. -/
  beta_isLogSig : ∀ p, (sk.beta p).IsLogSignature
  /-- Every masking entry `α_{p, i, j}` is nonzero (`paper.md:174`). -/
  alpha_ne_zero : ∀ p j i, (sk.alpha p).entry j i ≠ 0
  /-- Every block shift `t_{p, j}` is nonzero (`paper.md:177,181`). -/
  tShift_ne_zero : ∀ p j, sk.tShift p j ≠ 0
  /-- Every block shift `τ_{p, j}` is nonzero (`paper.md:178,181`). -/
  tauShift_ne_zero : ∀ p j, sk.tauShift p j ≠ 0
  /-- The two shifts differ in every block: `t_{p, j} ≠ τ_{p, j}` (`paper.md:181`). -/
  tShift_ne_tauShift : ∀ p j, sk.tShift p j ≠ sk.tauShift p j
  /-- Dependent linear-sum condition `∑_{p ∈ S_l} 𝒯_p = 0` for all `l` (`paper.md:301`). -/
  tau_linear_zero : linApply spec.eqMatrix sk.totalTauShift = 0

/-- Signature tuple `(R_p)_{p ∈ I}` output by SIGNLINE (§3.2 Step 4, `paper.md:276`). -/
abbrev SignatureTuple (I : Type*) (s : I → ℕ) (r : (p : I) → Fin (s p) → ℕ) : Type _ :=
  (p : I) → ArrayInput (s p) (r p)

/-- Type of hash functions `h(x, v)` producing `K - L` input tuples for the free indices
(§3.2 Step 4(1)–(2), `paper.md:263–265`). -/
abbrev HashFn (F M I : Type*) [Fintype I] [DecidableEq I] {L : ℕ}
    (spec : LinearSystemSpec I L) (s : I → ℕ) (r : (p : I) → Fin (s p) → ℕ) : Type _ :=
  M → (Fin L → F) → (p : spec.FreeIdx) → ArrayInput (s p.1) (r p.1)

/-- Deterministic SIGNLINE signing given message `x` and session key `v : Fin L → F`
(§3.2 Step 4, `paper.md:259–276`). -/
noncomputable def signDet {F M I : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup F] [Module (ZMod 2) F] {L : ℕ}
    (spec : LinearSystemSpec I L) {s : I → ℕ} {r : (p : I) → Fin (s p) → ℕ}
    (h : HashFn F M I spec s r)
    (sk : SecretKey F I s r) (hβ : ∀ p, (sk.beta p).IsLogSignature)
    (x : M) (v : Fin L → F) : SignatureTuple I s r :=
  let rFree := h x v
  let gFree : spec.FreeIdx → F := fun p ↦ sk.evalG p.1 (rFree p)
  let gDep : Fin L → F := linApply spec.depMatrix⁻¹ (v + linApply spec.freeMatrix gFree)
  let rDep : (l : Fin L) → ArrayInput (s (spec.depIdx l)) (r (spec.depIdx l)) :=
    fun l ↦ (sk.beta (spec.depIdx l)).factor (hβ (spec.depIdx l))
      (gDep l + sk.totalTShift (spec.depIdx l))
  spec.combine rDep rFree

/-- The free components of `signDet` equal the hash output `h x v`. -/
theorem signDet_freePart {F M I : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup F] [Module (ZMod 2) F] {L : ℕ}
    (spec : LinearSystemSpec I L) {s : I → ℕ} {r : (p : I) → Fin (s p) → ℕ}
    (h : HashFn F M I spec s r)
    (sk : SecretKey F I s r) (hβ : ∀ p, (sk.beta p).IsLogSignature)
    (x : M) (v : Fin L → F) :
    spec.freePart (signDet spec h sk hβ x v) = h x v := by
  simp [signDet]

/-- The dependent components of `signDet` satisfy the solved linear equations in `G`. -/
theorem signDet_evalG_depPart {F M I : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup F] [Module (ZMod 2) F] {L : ℕ}
    (spec : LinearSystemSpec I L) {s : I → ℕ} {r : (p : I) → Fin (s p) → ℕ}
    (h : HashFn F M I spec s r)
    (sk : SecretKey F I s r) (hβ : ∀ p, (sk.beta p).IsLogSignature)
    (x : M) (v : Fin L → F) :
    spec.depPart (fun p ↦ sk.evalG p (signDet spec h sk hβ x v p)) =
      linApply spec.depMatrix⁻¹
        (v + linApply spec.freeMatrix (fun p ↦ sk.evalG p.1 (h x v p))) := by
  funext l
  simp only [LinearSystemSpec.depPart, signDet, LinearSystemSpec.combine_depIdx, SecretKey.evalG,
    BlockArray.eval_factor, add_add_cancel_right_zmod2]

/-- Verification sums `W_l = ∑_{p ∈ S_l} γ_p(R_p)` (§3.2 Step 5(1), `paper.md:283`). -/
def verifyW {F I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup F] [Module (ZMod 2) F] {L : ℕ}
    (spec : LinearSystemSpec I L) {s : I → ℕ} {r : (p : I) → Fin (s p) → ℕ}
    (pk : PublicKey F I s r) (R : SignatureTuple I s r) : Fin L → F :=
  linApply spec.eqMatrix (fun p ↦ (pk.gamma p).eval (R p))

/-- Expansion of `verifyW`. -/
theorem verifyW_eq {F I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup F] [Module (ZMod 2) F]
    {L : ℕ} (spec : LinearSystemSpec I L) {s : I → ℕ} {r : (p : I) → Fin (s p) → ℕ}
    (pk : PublicKey F I s r) (R : SignatureTuple I s r) :
    verifyW spec pk R = linApply spec.eqMatrix (fun p ↦ (pk.gamma p).eval (R p)) := by rfl

/-- Verification sums `V_l = ∑_{p ∈ S_l} λ_p(R_p)` (§3.2 Step 5(1), `paper.md:284`). -/
def verifyV {F I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup F] [Module (ZMod 2) F] {L : ℕ}
    (spec : LinearSystemSpec I L) {s : I → ℕ} {r : (p : I) → Fin (s p) → ℕ}
    (pk : PublicKey F I s r) (R : SignatureTuple I s r) : Fin L → F :=
  linApply spec.eqMatrix (fun p ↦ (pk.lambda p).eval (R p))

/-- Expansion of `verifyV`. -/
theorem verifyV_eq {F I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup F] [Module (ZMod 2) F]
    {L : ℕ} (spec : LinearSystemSpec I L) {s : I → ℕ} {r : (p : I) → Fin (s p) → ℕ}
    (pk : PublicKey F I s r) (R : SignatureTuple I s r) :
    verifyV spec pk R = linApply spec.eqMatrix (fun p ↦ (pk.lambda p).eval (R p)) := by rfl

/-- Recovered session key `D_l = W_l + V_l` during verification (§3.2 Step 5(1),
`paper.md:280–298`). -/
def verifyD {F I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup F] [Module (ZMod 2) F] {L : ℕ}
    (spec : LinearSystemSpec I L) {s : I → ℕ} {r : (p : I) → Fin (s p) → ℕ}
    (pk : PublicKey F I s r) (R : SignatureTuple I s r) : Fin L → F :=
  verifyW spec pk R + verifyV spec pk R

/-- Expansion of `verifyD` as `W + V`. -/
theorem verifyD_eq {F I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup F] [Module (ZMod 2) F]
    {L : ℕ} (spec : LinearSystemSpec I L) {s : I → ℕ} {r : (p : I) → Fin (s p) → ℕ}
    (pk : PublicKey F I s r) (R : SignatureTuple I s r) :
    verifyD spec pk R = verifyW spec pk R + verifyV spec pk R := by rfl

/-- SIGNLINE verification predicate: recompute `v' = D` and check `R_p = h(x, v')_p` on all
free indices `p ∈ I_{K-L}` (§3.2 Step 5(2)–(3), `paper.md:304–307`). -/
def verify {F M I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup F] [Module (ZMod 2) F] {L : ℕ}
    (spec : LinearSystemSpec I L) {s : I → ℕ} {r : (p : I) → Fin (s p) → ℕ}
    (h : HashFn F M I spec s r)
    (pk : PublicKey F I s r) (x : M) (R : SignatureTuple I s r) : Bool :=
  let v' := verifyD spec pk R
  decide (spec.freePart R = h x v')

/-- Characterization of verification acceptance. -/
theorem verify_eq_true_iff {F M I : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup F] [Module (ZMod 2) F] {L : ℕ}
    (spec : LinearSystemSpec I L) {s : I → ℕ} {r : (p : I) → Fin (s p) → ℕ}
    (h : HashFn F M I spec s r)
    (pk : PublicKey F I s r) (x : M) (R : SignatureTuple I s r) :
    verify spec h pk x R = true ↔ spec.freePart R = h x (verifyD spec pk R) := by
  simp [verify]

/-- Instantiation of SIGNLINE as a `Cslib.Crypto.Signature.Scheme`, parameterized by any
probabilistic key-generation algorithm `keyGen` sampling valid keys and uniform session key
selection `v ← (Fin L → F)` (§3.2 Steps 2, 4, 5). -/
noncomputable def signlineScheme {F M I : Type} [Fintype F] [Nonempty F] [Fintype I]
    [DecidableEq I] [AddCommGroup F] [Module (ZMod 2) F] {L : ℕ}
    (spec : LinearSystemSpec I L) {s : I → ℕ} {r : (p : I) → Fin (s p) → ℕ}
    (h : HashFn F M I spec s r)
    (keyGen : Cslib.ProbComp
      (PublicKey F I s r × { sk : SecretKey F I s r // sk.IsValid spec })) :
    Signature.Scheme (PublicKey F I s r) { sk : SecretKey F I s r // sk.IsValid spec }
      M (SignatureTuple I s r) where
  keyGen := keyGen
  sign sk x := do
    let v ← Cslib.ProbComp.uniform (Fin L → F)
    return signDet spec h sk.1 sk.2.beta_isLogSig x v
  verify pk x R := verify spec h pk x R

/-- Projection of `signlineScheme.keyGen`. -/
theorem signlineScheme_keyGen {F M I : Type} [Fintype F] [Nonempty F] [Fintype I]
    [DecidableEq I] [AddCommGroup F] [Module (ZMod 2) F] {L : ℕ}
    (spec : LinearSystemSpec I L) {s : I → ℕ} {r : (p : I) → Fin (s p) → ℕ}
    (h : HashFn F M I spec s r)
    (keyGen : Cslib.ProbComp
      (PublicKey F I s r × { sk : SecretKey F I s r // sk.IsValid spec })) :
    (signlineScheme spec h keyGen).keyGen = keyGen := by rfl

/-- Projection of `signlineScheme.sign`. -/
theorem signlineScheme_sign {F M I : Type} [Fintype F] [Nonempty F] [Fintype I]
    [DecidableEq I] [AddCommGroup F] [Module (ZMod 2) F] {L : ℕ}
    (spec : LinearSystemSpec I L) {s : I → ℕ} {r : (p : I) → Fin (s p) → ℕ}
    (h : HashFn F M I spec s r)
    (keyGen : Cslib.ProbComp
      (PublicKey F I s r × { sk : SecretKey F I s r // sk.IsValid spec }))
    (sk : { sk : SecretKey F I s r // sk.IsValid spec }) (x : M) :
    (signlineScheme spec h keyGen).sign sk x =
      (Cslib.ProbComp.uniform (Fin L → F) >>= fun v ↦
        pure (signDet spec h sk.1 sk.2.beta_isLogSig x v)) := by rfl

/-- Projection of `signlineScheme.verify`. -/
theorem signlineScheme_verify {F M I : Type} [Fintype F] [Nonempty F] [Fintype I]
    [DecidableEq I] [AddCommGroup F] [Module (ZMod 2) F] {L : ℕ}
    (spec : LinearSystemSpec I L) {s : I → ℕ} {r : (p : I) → Fin (s p) → ℕ}
    (h : HashFn F M I spec s r)
    (keyGen : Cslib.ProbComp
      (PublicKey F I s r × { sk : SecretKey F I s r // sk.IsValid spec }))
    (pk : PublicKey F I s r) (x : M) (R : SignatureTuple I s r) :
    (signlineScheme spec h keyGen).verify pk x R = verify spec h pk x R := by rfl

end Papers.arxiv_2405_16227
