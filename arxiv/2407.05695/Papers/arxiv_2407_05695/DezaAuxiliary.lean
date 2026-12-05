module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Keita Ishizuka, Hadi
   Kharaghani, Sho Suda, Andrea Švob, "Constructions of self-orthogonal and LCD subspace codes",
   arXiv:2407.05695v1, https://arxiv.org/abs/2407.05695v1, DOI:
   https://doi.org/10.1016/j.disc.2026.115066. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2407_05695.DezaShift

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Auxiliary Matrices and Lemma 2 for the Finite-Field Deza Graph Construction

This module formalizes the finite-field Kronecker-product auxiliary matrices `C_{a,α}`, `D_{a,α}`,
`P_a`, and `N_α`, all five parts of Lemma 2, and the coordinatewise-multiplication counterexample
from Appendix A of Dean Crnković, Keita Ishizuka, Hadi Kharaghani, Sho Suda, and Andrea Švob,
*Constructions of self-orthogonal and LCD subspace codes* (`arXiv:2407.05695`), under standard Lean
axioms.

## Main Definitions

- `DezaIndex`, `matC`, `matD`: the index type `F ∪ {x, y}` and the auxiliary matrices `C_{a,α}`
  and `D_{a,α}` (using the finite-field product `a * c + α` in `F`).
- `phiShift`, `matP`, `matN`: the circulant shift matrices `P_a = V^{φ(a)} + V^{-φ(a)}` of order
  `2q + 3` and the Deza adjacency matrices `N_α = ∑ a, P_a ⊗ C_{a,α}`.
- `coordwiseC`: the literal coordinatewise-product variant of `C_{a,α}` on `Fin 2 → ZMod 2`.

## Main Results

- `lemma_CD_transpose_C`, `lemma_CD_transpose_D`, `lemma_CD_mul`, `lemma_CD_sum_alpha`,
  `lemma_CD_sum_D`, `lemma_CD_sum_P_mul_P`: all five parts of Lemma 2.
- `coordwise_matC_mul_counterexample`: counterexample showing that coordinatewise multiplication in
  `C_{a,α}` violates Lemma 2(2) for `p = 2, m = 2`.
-/

namespace Papers.arxiv_2407_05695

open scoped Matrix Kronecker

public section

/-! ### Auxiliary Matrices `matC` and `matD` -/

/-- Index type `F ∪ {x, y}` for the auxiliary matrices `C_{a,α}` and `D_{a,α}`. -/
inductive DezaIndex (F : Type*)
  | x
  | y
  | field (a : F)
  deriving DecidableEq

/-- Embeds `Option F` into `DezaIndex F` by mapping `none ↦ y` and `some a ↦ field a`. -/
def DezaIndex.ofOption {F : Type*} : Option F → DezaIndex F
  | none => .y
  | some a => .field a

/-- Definitional unfolding of `DezaIndex.ofOption` at `none`. -/
@[simp]
lemma DezaIndex.ofOption_none {F : Type*} :
    DezaIndex.ofOption (none : Option F) = DezaIndex.y := by
  rfl

/-- Definitional unfolding of `DezaIndex.ofOption` at `some a`. -/
@[simp]
lemma DezaIndex.ofOption_some {F : Type*} (a : F) :
    DezaIndex.ofOption (some a) = DezaIndex.field a := by
  rfl

/-- `DezaIndex.ofOption` is injective. -/
lemma DezaIndex.ofOption_injective {F : Type*} :
    Function.Injective (DezaIndex.ofOption (F := F)) := by
  rintro (_ | a) (_ | b) h
  · rfl
  · cases h
  · cases h
  · cases h; rfl

/-- Auxiliary matrix `C_{a,α}` of order `q^2` built from the finite-field multiplication in `F`. -/
def matC {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (a : DezaIndex F) (α : F) :
    Matrix ((Fin m → ZMod p) × (Fin m → ZMod p)) ((Fin m → ZMod p) × (Fin m → ZMod p)) ℤ :=
  match a with
  | .x => 0
  | .y => (kronShift e α * kronBackId p m) ⊗ₖ allOnes (Fin m → ZMod p)
  | .field a =>
      ∑ c : F, (kronShift e c * kronBackId p m) ⊗ₖ (kronShift e (a * c + α) * kronBackId p m)

/-- Definitional unfolding of `matC` on `.x`. -/
@[simp]
lemma matC_x {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (α : F) :
    matC e .x α = 0 := by
  rfl

/-- Definitional unfolding of `matC` on `.y`. -/
@[simp]
lemma matC_y {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (α : F) :
    matC e .y α = (kronShift e α * kronBackId p m) ⊗ₖ allOnes (Fin m → ZMod p) := by
  rfl

/-- Definitional unfolding of `matC` on `.field a`. -/
@[simp]
lemma matC_field {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (a α : F) :
    matC e (.field a) α =
      ∑ c : F, (kronShift e c * kronBackId p m) ⊗ₖ (kronShift e (a * c + α) * kronBackId p m) := by
  rfl

/-- Auxiliary matrix `D_{a,α}` of order `q^2` built from the finite-field multiplication in `F`. -/
def matD {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (a : DezaIndex F) (α : F) :
    Matrix ((Fin m → ZMod p) × (Fin m → ZMod p)) ((Fin m → ZMod p) × (Fin m → ZMod p)) ℤ :=
  match a with
  | .x => 0
  | .y => kronShift e α ⊗ₖ allOnes (Fin m → ZMod p)
  | .field a => ∑ c : F, kronShift e c ⊗ₖ kronShift e (a * c + α)

/-- Definitional unfolding of `matD` on `.x`. -/
@[simp]
lemma matD_x {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (α : F) :
    matD e .x α = 0 := by
  rfl

/-- Definitional unfolding of `matD` on `.y`. -/
@[simp]
lemma matD_y {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (α : F) :
    matD e .y α = kronShift e α ⊗ₖ allOnes (Fin m → ZMod p) := by
  rfl

/-- Definitional unfolding of `matD` on `.field a`. -/
@[simp]
lemma matD_field {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (a α : F) :
    matD e (.field a) α = ∑ c : F, kronShift e c ⊗ₖ kronShift e (a * c + α) := by
  rfl

/-- Every entry of `matC e a α` is `0` or `1`. -/
lemma matC_isZeroOne {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (a : DezaIndex F) (α : F)
    (u v : (Fin m → ZMod p) × (Fin m → ZMod p)) :
    matC e a α u v = 0 ∨ matC e a α u v = 1 := by
  classical
  cases a with
  | x => simp
  | y =>
    simp only [matC_y, Matrix.kroneckerMap_apply, allOnes_apply, mul_one,
      kronShift_mul_kronBackId_apply_eq_ite]
    split_ifs <;> simp
  | field a =>
    rw [matC_field, Matrix.sum_apply]
    let c₀ : F := e.symm ((fun _ ↦ -1) - u.1 - v.1)
    have hsum :
        ∑ c : F, ((kronShift e c * kronBackId p m) ⊗ₖ
            (kronShift e (a * c + α) * kronBackId p m)) u v =
          ∑ c : F, if c = c₀ then
            (kronShift e (a * c + α) * kronBackId p m) u.2 v.2 else 0 := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Matrix.kroneckerMap_apply, kronShift_mul_kronBackId_apply_eq_ite]
      have hiff : u.1 + e c + v.1 = (fun _ ↦ -1) ↔ c = c₀ := by
        constructor
        · intro h
          apply e.injective
          simp only [c₀, LinearEquiv.apply_symm_apply]
          rw [← h]
          abel
        · intro h
          rw [h]
          simp only [c₀, LinearEquiv.apply_symm_apply]
          abel
      simp only [hiff]
      split_ifs <;> simp
    rw [hsum, Finset.sum_ite_eq' Finset.univ c₀]
    simp only [Finset.mem_univ, ↓reduceIte, kronShift_mul_kronBackId_apply_eq_ite]
    split_ifs <;> simp

/-- Every entry of `matD e a α` is `0` or `1`. -/
lemma matD_isZeroOne {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (a : DezaIndex F) (α : F)
    (u v : (Fin m → ZMod p) × (Fin m → ZMod p)) :
    matD e a α u v = 0 ∨ matD e a α u v = 1 := by
  classical
  cases a with
  | x => simp
  | y =>
    simp only [matD_y, Matrix.kroneckerMap_apply, allOnes_apply, mul_one, kronShift_apply_eq_ite]
    split_ifs <;> simp
  | field a =>
    rw [matD_field, Matrix.sum_apply]
    let c₀ : F := e.symm (v.1 - u.1)
    have hsum :
        ∑ c : F, (kronShift e c ⊗ₖ kronShift e (a * c + α)) u v =
          ∑ c : F, if c = c₀ then kronShift e (a * c + α) u.2 v.2 else 0 := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Matrix.kroneckerMap_apply, kronShift_apply_eq_ite]
      have hiff : v.1 = u.1 + e c ↔ c = c₀ := by
        constructor
        · intro h
          apply e.injective
          simp only [c₀, LinearEquiv.apply_symm_apply, h]
          abel
        · intro h
          rw [h]
          simp only [c₀, LinearEquiv.apply_symm_apply]
          abel
      simp only [hiff]
      split_ifs <;> simp
    rw [hsum, Finset.sum_ite_eq' Finset.univ c₀]
    simp only [Finset.mem_univ, ↓reduceIte, kronShift_apply_eq_ite]
    split_ifs <;> simp

/-! ### Shift Matrices `matP` and Deza Matrices `matN` -/

/-- The shift residue `φ(a) ∈ {1, ..., q + 1}` viewed inside `ZMod (2q + 3)`. -/
def phiShift {F : Type*} [Fintype F] (φ : Option F ≃ Fin (Fintype.card F + 1)) (a : Option F) :
    ZMod (2 * Fintype.card F + 3) :=
  ((φ a).val + 1 : ℕ)

/-- Definitional unfolding of `phiShift`. -/
lemma phiShift_def {F : Type*} [Fintype F] (φ : Option F ≃ Fin (Fintype.card F + 1))
    (a : Option F) :
    phiShift φ a = (((φ a).val + 1 : ℕ) : ZMod (2 * Fintype.card F + 3)) := by
  rfl

/-- The residue `phiShift φ a` is nonzero in `ZMod (2q + 3)`. -/
lemma phiShift_ne_zero {F : Type*} [Fintype F] (φ : Option F ≃ Fin (Fintype.card F + 1))
    (a : Option F) :
    phiShift φ a ≠ 0 := by
  rw [phiShift_def]
  intro h
  have hdvd : 2 * Fintype.card F + 3 ∣ (φ a).val + 1 := (ZMod.natCast_eq_zero_iff _ _).mp h
  have hle : 2 * Fintype.card F + 3 ≤ (φ a).val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
  omega

/-- No two shift residues sum to zero: `phiShift φ a ≠ -(phiShift φ b)` in `ZMod (2q + 3)`. -/
lemma phiShift_ne_neg {F : Type*} [Fintype F] (φ : Option F ≃ Fin (Fintype.card F + 1))
    (a b : Option F) :
    phiShift φ a ≠ -(phiShift φ b) := by
  intro h
  have hsum : phiShift φ a + phiShift φ b = 0 := by rw [h, neg_add_cancel]
  rw [phiShift_def, phiShift_def, ← Nat.cast_add] at hsum
  have hdvd : 2 * Fintype.card F + 3 ∣ ((φ a).val + 1) + ((φ b).val + 1) :=
    (ZMod.natCast_eq_zero_iff _ _).mp hsum
  have hle : 2 * Fintype.card F + 3 ≤ ((φ a).val + 1) + ((φ b).val + 1) :=
    Nat.le_of_dvd (by omega) hdvd
  have ha := (φ a).isLt
  have hb := (φ b).isLt
  omega

/-- `phiShift φ` is injective. -/
lemma phiShift_injective {F : Type*} [Fintype F] (φ : Option F ≃ Fin (Fintype.card F + 1)) :
    Function.Injective (phiShift φ) := by
  intro a b h
  rw [phiShift_def, phiShift_def] at h
  have hval := congrArg ZMod.val h
  have ha : (φ a).val + 1 < 2 * Fintype.card F + 3 := by have := (φ a).isLt; omega
  have hb : (φ b).val + 1 < 2 * Fintype.card F + 3 := by have := (φ b).isLt; omega
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  apply φ.injective
  exact Fin.ext (Nat.succ.inj hval)

/-- Helper: summing `f (phiShift φ a) + f (-phiShift φ a)` over `a : Option F` covers all nonzero
elements of `ZMod (2q + 3)` exactly once. -/
private lemma sum_phiShift_add_neg {F M : Type*} [Fintype F] [AddCommMonoid M]
    (φ : Option F ≃ Fin (Fintype.card F + 1)) (f : ZMod (2 * Fintype.card F + 3) → M) :
    ∑ a : Option F, (f (phiShift φ a) + f (-(phiShift φ a))) =
      ∑ r ∈ Finset.univ.erase (0 : ZMod (2 * Fintype.card F + 3)), f r := by
  let g : Option F ⊕ Option F → ZMod (2 * Fintype.card F + 3) :=
    Sum.elim (phiShift φ) (fun a ↦ -(phiShift φ a))
  have hg_inj : Function.Injective g := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (phiShift_injective φ h)
    · exact False.elim (phiShift_ne_neg φ a b h)
    · exact False.elim (phiShift_ne_neg φ b a h.symm)
    · exact congrArg Sum.inr (phiShift_injective φ (neg_injective h))
  have hg_sub : Finset.image g Finset.univ ⊆ Finset.univ.erase 0 := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨x | x, _, rfl⟩
    · exact Finset.mem_erase.mpr ⟨phiShift_ne_zero φ x, Finset.mem_univ _⟩
    · exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (phiShift_ne_zero φ x), Finset.mem_univ _⟩
  have hg_card :
      (Finset.univ.erase (0 : ZMod (2 * Fintype.card F + 3))).card ≤
        (Finset.image g Finset.univ).card := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_sum,
      Fintype.card_option, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card]
    omega
  have hg_eq : Finset.image g Finset.univ = Finset.univ.erase 0 :=
    Finset.eq_of_subset_of_card_le hg_sub hg_card
  rw [← hg_eq, Finset.sum_image (fun x _ y _ h ↦ hg_inj h), Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  rfl

/-- The symmetric shift matrix `P_a = V^{φ(a)} + V^{-φ(a)}` of order `2q + 3`. -/
def matP {F : Type*} [Fintype F] (φ : Option F ≃ Fin (Fintype.card F + 1)) (a : Option F) :
    Matrix (ZMod (2 * Fintype.card F + 3)) (ZMod (2 * Fintype.card F + 3)) ℤ :=
  shiftMat_zmodPow (2 * Fintype.card F + 3) (phiShift φ a) +
    shiftMat_zmodPow (2 * Fintype.card F + 3) (-(phiShift φ a))

/-- Definitional unfolding of `matP`. -/
lemma matP_def {F : Type*} [Fintype F] (φ : Option F ≃ Fin (Fintype.card F + 1)) (a : Option F) :
    matP φ a =
      shiftMat_zmodPow (2 * Fintype.card F + 3) (phiShift φ a) +
        shiftMat_zmodPow (2 * Fintype.card F + 3) (-(phiShift φ a)) := by
  rfl

/-- Entry formula for `matP`. -/
@[simp]
lemma matP_apply {F : Type*} [Fintype F] (φ : Option F ≃ Fin (Fintype.card F + 1)) (a : Option F)
    (i j : ZMod (2 * Fintype.card F + 3)) :
    matP φ a i j =
      (if j = i + phiShift φ a then 1 else 0) + (if j = i + -(phiShift φ a) then 1 else 0) := by
  rw [matP_def, Matrix.add_apply, shiftMat_zmodPow_apply, shiftMat_zmodPow_apply]

/-- `matP φ a` is symmetric. -/
@[simp]
lemma matP_transpose {F : Type*} [Fintype F] (φ : Option F ≃ Fin (Fintype.card F + 1))
    (a : Option F) :
    (matP φ a)ᵀ = matP φ a := by
  rw [matP_def, Matrix.transpose_add, shiftMat_zmodPow_transpose, shiftMat_zmodPow_transpose,
    neg_neg]
  exact add_comm _ _

/-- Square identity `P_a^2 = 2 I + V^{2φ(a)} + V^{-2φ(a)}`. -/
lemma matP_sq {F : Type*} [Fintype F] (φ : Option F ≃ Fin (Fintype.card F + 1)) (a : Option F) :
    matP φ a * matP φ a =
      (2 : ℤ) • (1 : Matrix (ZMod (2 * Fintype.card F + 3)) (ZMod (2 * Fintype.card F + 3)) ℤ) +
        shiftMat_zmodPow (2 * Fintype.card F + 3) (2 * phiShift φ a) +
        shiftMat_zmodPow (2 * Fintype.card F + 3) (-(2 * phiShift φ a)) := by
  rw [matP_def, add_mul, mul_add, mul_add, shiftMat_zmodPow_mul, shiftMat_zmodPow_mul,
    shiftMat_zmodPow_mul, shiftMat_zmodPow_mul, add_neg_cancel, neg_add_cancel,
    shiftMat_zmodPow_zero]
  have h1 : phiShift φ a + phiShift φ a = 2 * phiShift φ a := (two_mul _).symm
  have h2 : -(phiShift φ a) + -(phiShift φ a) = -(2 * phiShift φ a) := by ring
  rw [h1, h2, two_smul]
  abel

/-- The sum of `matP φ a` over all `a : Option F` is `J_{2q+3} - I_{2q+3}`. -/
lemma sum_matP {F : Type*} [Fintype F] (φ : Option F ≃ Fin (Fintype.card F + 1)) :
    ∑ a : Option F, matP φ a = allOnes (ZMod (2 * Fintype.card F + 3)) - 1 := by
  simp_rw [matP_def]
  rw [sum_phiShift_add_neg φ (shiftMat_zmodPow (2 * Fintype.card F + 3))]
  have hfull := sum_shiftMat_zmodPow (n := 2 * Fintype.card F + 3)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (2 * Fintype.card F + 3))),
    shiftMat_zmodPow_zero] at hfull
  exact eq_sub_of_add_eq' hfull

/-- Doubling the shift exponents still sums to `J_{2q+3} - I_{2q+3}`, since `2q + 3` is odd. -/
lemma sum_matP_double {F : Type*} [Fintype F] (φ : Option F ≃ Fin (Fintype.card F + 1)) :
    ∑ a : Option F,
      (shiftMat_zmodPow (2 * Fintype.card F + 3) (2 * phiShift φ a) +
        shiftMat_zmodPow (2 * Fintype.card F + 3) (-(2 * phiShift φ a))) =
      allOnes (ZMod (2 * Fintype.card F + 3)) - 1 := by
  have hrewrite :
      ∀ a : Option F,
        shiftMat_zmodPow (2 * Fintype.card F + 3) (2 * phiShift φ a) +
          shiftMat_zmodPow (2 * Fintype.card F + 3) (-(2 * phiShift φ a)) =
        shiftMat_zmodPow (2 * Fintype.card F + 3) (2 * phiShift φ a) +
          shiftMat_zmodPow (2 * Fintype.card F + 3) (2 * -(phiShift φ a)) := by
    intro a; rw [mul_neg]
  simp_rw [hrewrite]
  rw [sum_phiShift_add_neg φ (fun r ↦ shiftMat_zmodPow (2 * Fintype.card F + 3) (2 * r))]
  have hcop : Nat.Coprime 2 (2 * Fintype.card F + 3) := by
    rw [Nat.coprime_two_left]
    exact ⟨Fintype.card F + 1, by omega⟩
  have hu : IsUnit (2 : ZMod (2 * Fintype.card F + 3)) :=
    (ZMod.isUnit_iff_coprime 2 (2 * Fintype.card F + 3)).mpr hcop
  rcases hu with ⟨u, hu⟩
  have hbij :
      ∑ r ∈ Finset.univ.erase (0 : ZMod (2 * Fintype.card F + 3)),
        shiftMat_zmodPow (2 * Fintype.card F + 3) (2 * r) =
      ∑ r ∈ Finset.univ.erase (0 : ZMod (2 * Fintype.card F + 3)),
        shiftMat_zmodPow (2 * Fintype.card F + 3) r := by
    refine Finset.sum_bij (fun r _ ↦ 2 * r) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro r hr
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h0
      have hr0 : r = 0 := by
        have := congrArg (fun x ↦ (↑u⁻¹ : ZMod (2 * Fintype.card F + 3)) * x) h0
        simpa [← hu, ← mul_assoc] using this
      exact (Finset.mem_erase.mp hr).1 hr0
    · intro r₁ _ r₂ _ h
      have := congrArg (fun x ↦ (↑u⁻¹ : ZMod (2 * Fintype.card F + 3)) * x) h
      simpa [← hu, ← mul_assoc] using this
    · intro s hs
      refine ⟨(↑u⁻¹ : ZMod (2 * Fintype.card F + 3)) * s, ?_, ?_⟩
      · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h0
        have hs0 : s = 0 := by
          have := congrArg (fun x ↦ (↑u : ZMod (2 * Fintype.card F + 3)) * x) h0
          simpa [← mul_assoc] using this
        exact (Finset.mem_erase.mp hs).1 hs0
      · rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hbij]
  have hfull := sum_shiftMat_zmodPow (n := 2 * Fintype.card F + 3)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (2 * Fintype.card F + 3))),
    shiftMat_zmodPow_zero] at hfull
  exact eq_sub_of_add_eq' hfull

/-- Every entry of `matP φ a` is `0` or `1`. -/
lemma matP_isZeroOne {F : Type*} [Fintype F] (φ : Option F ≃ Fin (Fintype.card F + 1))
    (a : Option F) (i j : ZMod (2 * Fintype.card F + 3)) :
    matP φ a i j = 0 ∨ matP φ a i j = 1 := by
  rw [matP_apply]
  have hne : phiShift φ a ≠ -(phiShift φ a) := phiShift_ne_neg φ a a
  by_cases h₁ : j = i + phiShift φ a
  · simp [h₁, hne]
  · by_cases h₂ : j = i + -(phiShift φ a)
    · simp [h₂, hne.symm]
    · simp [h₁, h₂]

/-- The diagonal entries of `matP φ a` vanish. -/
lemma matP_diag_zero {F : Type*} [Fintype F] (φ : Option F ≃ Fin (Fintype.card F + 1))
    (a : Option F) (i : ZMod (2 * Fintype.card F + 3)) :
    matP φ a i i = 0 := by
  rw [matP_apply]
  have h₁ : i ≠ i + phiShift φ a := by
    intro h
    exact phiShift_ne_zero φ a (by simpa using (eq_sub_of_add_eq' h.symm))
  have h₂ : i ≠ i + -(phiShift φ a) := by
    intro h
    exact neg_ne_zero.mpr (phiShift_ne_zero φ a) (by simpa using (eq_sub_of_add_eq' h.symm))
  simp [h₁, h₂]

/-- Distinct `matP φ a` and `matP φ b` have disjoint supports. -/
lemma matP_disjoint_support {F : Type*} [Fintype F] (φ : Option F ≃ Fin (Fintype.card F + 1))
    {a b : Option F} (hab : a ≠ b) (i j : ZMod (2 * Fintype.card F + 3)) :
    matP φ a i j = 0 ∨ matP φ b i j = 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨ha, hb⟩
  rw [matP_apply] at ha hb
  have ha' : j = i + phiShift φ a ∨ j = i + -(phiShift φ a) := by
    by_contra h'
    push Not at h'
    exact ha (by simp [h'.1, h'.2])
  have hb' : j = i + phiShift φ b ∨ j = i + -(phiShift φ b) := by
    by_contra h'
    push Not at h'
    exact hb (by simp [h'.1, h'.2])
  rcases ha' with ha₁ | ha₂ <;> rcases hb' with hb₁ | hb₂
  · exact hab (phiShift_injective φ (add_left_cancel (ha₁.symm.trans hb₁)))
  · exact phiShift_ne_neg φ a b (add_left_cancel (ha₁.symm.trans hb₂))
  · exact phiShift_ne_neg φ b a (add_left_cancel (hb₁.symm.trans ha₂))
  · exact hab (phiShift_injective φ (neg_injective (add_left_cancel (ha₂.symm.trans hb₂))))

/-- The Deza graph adjacency matrix `N_α = ∑ a, P_a ⊗ C_{a,α}` of order `q^2(2q + 3)`. -/
def matN {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (φ : Option F ≃ Fin (Fintype.card F + 1)) (α : F) :
    Matrix (ZMod (2 * Fintype.card F + 3) × ((Fin m → ZMod p) × (Fin m → ZMod p)))
      (ZMod (2 * Fintype.card F + 3) × ((Fin m → ZMod p) × (Fin m → ZMod p))) ℤ :=
  ∑ a : Option F, matP φ a ⊗ₖ matC e (DezaIndex.ofOption a) α

/-- Definitional unfolding of `matN`. -/
lemma matN_def {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (φ : Option F ≃ Fin (Fintype.card F + 1)) (α : F) :
    matN e φ α = ∑ a : Option F, matP φ a ⊗ₖ matC e (DezaIndex.ofOption a) α := by
  rfl

/-! ### Lemma 2 (`\label{lem:CD}`, All Five Parts) -/

/-- Part 1a of Lemma 2: `C_{a,α}` is symmetric for every `a ∈ F ∪ {y}`. -/
theorem lemma_CD_transpose_C {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F]
    [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (a : Option F) (α : F) :
    (matC e (DezaIndex.ofOption a) α)ᵀ = matC e (DezaIndex.ofOption a) α := by
  cases a with
  | none =>
    simp only [DezaIndex.ofOption_none, matC_y, kronecker_transpose, allOnes_transpose]
    rw [kronShift_mul_kronBackId_symm e α]
  | some a =>
    simp only [DezaIndex.ofOption_some, matC_field, Matrix.transpose_sum, kronecker_transpose]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [kronShift_mul_kronBackId_symm e c, kronShift_mul_kronBackId_symm e (a * c + α)]

/-- Part 1b of Lemma 2: `D_{a,α}ᵀ = D_{a,-α}` for every `a ∈ F ∪ {y}`. -/
theorem lemma_CD_transpose_D {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F]
    [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (a : Option F) (α : F) :
    (matD e (DezaIndex.ofOption a) α)ᵀ = matD e (DezaIndex.ofOption a) (-α) := by
  cases a with
  | none =>
    simp only [DezaIndex.ofOption_none, matD_y, kronecker_transpose, kronShift_transpose,
      allOnes_transpose]
  | some a =>
    simp only [DezaIndex.ofOption_some, matD_field, Matrix.transpose_sum, kronecker_transpose,
      kronShift_transpose]
    refine Fintype.sum_equiv (Equiv.neg F) _ _ fun c ↦ ?_
    simp only [Equiv.neg_apply]
    congr 2
    ring

/-- `matN e φ α` is symmetric. -/
lemma matN_transpose {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (φ : Option F ≃ Fin (Fintype.card F + 1)) (α : F) :
    (matN e φ α)ᵀ = matN e φ α := by
  rw [matN_def, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [kronecker_transpose, matP_transpose, lemma_CD_transpose_C]

/-- Every entry of `matN e φ α` is `0` or `1`. -/
lemma matN_isZeroOne {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (φ : Option F ≃ Fin (Fintype.card F + 1)) (α : F)
    (u v : ZMod (2 * Fintype.card F + 3) × ((Fin m → ZMod p) × (Fin m → ZMod p))) :
    matN e φ α u v = 0 ∨ matN e φ α u v = 1 := by
  classical
  rw [matN_def, Matrix.sum_apply]
  by_cases hex : ∃ a : Option F, matP φ a u.1 v.1 ≠ 0
  · rcases hex with ⟨a₀, ha₀⟩
    have hsum :
        ∑ a : Option F, (matP φ a ⊗ₖ matC e (DezaIndex.ofOption a) α) u v =
          (matP φ a₀ ⊗ₖ matC e (DezaIndex.ofOption a₀) α) u v := by
      refine Finset.sum_eq_single a₀ ?_ (fun h ↦ False.elim (h (Finset.mem_univ a₀)))
      intro b _ hba
      rcases matP_disjoint_support φ hba u.1 v.1 with hb0 | ha0
      · rw [Matrix.kroneckerMap_apply, hb0, zero_mul]
      · exact False.elim (ha₀ ha0)
    rw [hsum, Matrix.kroneckerMap_apply]
    rcases matP_isZeroOne φ a₀ u.1 v.1 with hp | hp
    · exact False.elim (ha₀ hp)
    · rw [hp, one_mul]
      exact matC_isZeroOne e (DezaIndex.ofOption a₀) α u.2 v.2
  · push Not at hex
    left
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Matrix.kroneckerMap_apply, hex a, zero_mul]

/-- The diagonal entries of `matN e φ α` vanish. -/
lemma matN_diag_zero {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F] [NeZero p]
    (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (φ : Option F ≃ Fin (Fintype.card F + 1)) (α : F)
    (u : ZMod (2 * Fintype.card F + 3) × ((Fin m → ZMod p) × (Fin m → ZMod p))) :
    matN e φ α u u = 0 := by
  rw [matN_def, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [Matrix.kroneckerMap_apply, matP_diag_zero, zero_mul]

/-- Part 2 of Lemma 2: product formula for `C_{a,α} C_{b,β}`. -/
theorem lemma_CD_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p m : ℕ}
    [Module (ZMod p) F] [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p))
    (a b : Option F) (α β : F) :
    matC e (DezaIndex.ofOption a) α * matC e (DezaIndex.ofOption b) β =
      if a = b then
        (Fintype.card F : ℤ) • matD e (DezaIndex.ofOption a) (α - β)
      else
        allOnes ((Fin m → ZMod p) × (Fin m → ZMod p)) := by
  cases a with
  | none =>
    cases b with
    | none =>
      simp only [↓reduceIte, DezaIndex.ofOption_none, matC_y, matD_y,
        ← Matrix.mul_kronecker_mul, kronShift_mul_kronBackId_mul, allOnes_mul_allOnes,
        Matrix.kronecker_smul]
      rw [Fintype.card_congr e.toEquiv]
    | some b =>
      simp only [reduceCtorEq, ↓reduceIte, DezaIndex.ofOption_none, DezaIndex.ofOption_some,
        matC_y, matC_field, Finset.mul_sum, ← Matrix.mul_kronecker_mul,
        kronShift_mul_kronBackId_mul]
      have hterm :
          ∀ c : F,
            kronShift e (α - c) ⊗ₖ
              (allOnes (Fin m → ZMod p) * (kronShift e (b * c + β) * kronBackId p m)) =
            kronShift e (α - c) ⊗ₖ allOnes (Fin m → ZMod p) := by
        intro c
        rw [← Matrix.mul_assoc, allOnes_mul_kronShift, allOnes_mul_kronBackId]
      simp_rw [hterm]
      rw [← sum_kronecker]
      have hsum : ∑ c : F, kronShift e (α - c) = allOnes (Fin m → ZMod p) :=
        (Fintype.sum_equiv (Equiv.subLeft α) _ (fun z ↦ kronShift e z) fun _ ↦ rfl).trans
          (sum_kronShift e)
      rw [hsum, allOnes_kronecker_allOnes]
  | some a =>
    cases b with
    | none =>
      simp only [reduceCtorEq, ↓reduceIte, DezaIndex.ofOption_some, DezaIndex.ofOption_none,
        matC_field, matC_y, Finset.sum_mul, ← Matrix.mul_kronecker_mul,
        kronShift_mul_kronBackId_mul]
      have hterm :
          ∀ c : F,
            kronShift e (c - β) ⊗ₖ
              ((kronShift e (a * c + α) * kronBackId p m) * allOnes (Fin m → ZMod p)) =
            kronShift e (c - β) ⊗ₖ allOnes (Fin m → ZMod p) := by
        intro c
        rw [Matrix.mul_assoc, kronBackId_mul_allOnes, kronShift_mul_allOnes]
      simp_rw [hterm]
      rw [← sum_kronecker]
      have hsum : ∑ c : F, kronShift e (c - β) = allOnes (Fin m → ZMod p) :=
        (Fintype.sum_equiv (Equiv.subRight β) _ (fun z ↦ kronShift e z) fun _ ↦ rfl).trans
          (sum_kronShift e)
      rw [hsum, allOnes_kronecker_allOnes]
    | some b =>
      simp only [DezaIndex.ofOption_some, matC_field, matD_field, Option.some.injEq]
      calc
        (∑ c : F, (kronShift e c * kronBackId p m) ⊗ₖ
            (kronShift e (a * c + α) * kronBackId p m)) *
          (∑ d : F, (kronShift e d * kronBackId p m) ⊗ₖ
            (kronShift e (b * d + β) * kronBackId p m))
            = ∑ d : F, ∑ c : F,
                kronShift e (c - d) ⊗ₖ kronShift e ((a * c + α) - (b * d + β)) := by
                rw [Finset.sum_mul]
                simp_rw [Finset.mul_sum, ← Matrix.mul_kronecker_mul, kronShift_mul_kronBackId_mul]
                rw [Finset.sum_comm]
        _ = ∑ d : F, ∑ n : F,
                kronShift e n ⊗ₖ kronShift e (a * n + (a - b) * d + (α - β)) := by
                refine Finset.sum_congr rfl fun d _ ↦ ?_
                refine Fintype.sum_equiv (Equiv.subRight d) _ _ fun c ↦ ?_
                simp only [Equiv.subRight_apply]
                congr 2
                ring
        _ = ∑ n : F, kronShift e n ⊗ₖ
                (∑ d : F, kronShift e (a * n + (a - b) * d + (α - β))) := by
                rw [Finset.sum_comm]
                simp_rw [kronecker_sum]
        _ = if a = b then
              (Fintype.card F : ℤ) •
                ∑ c : F, kronShift e c ⊗ₖ kronShift e (a * c + (α - β))
            else
              allOnes ((Fin m → ZMod p) × (Fin m → ZMod p)) := by
                by_cases hab : a = b
                · subst hab
                  simp only [↓reduceIte, sub_self, zero_mul, add_zero, Finset.sum_const,
                    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℤ, Matrix.kronecker_smul,
                    Finset.smul_sum]
                · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hab]
                  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
                  have hinner :
                      ∀ n : F,
                        ∑ d : F, kronShift e (a * n + (a - b) * d + (α - β)) =
                          allOnes (Fin m → ZMod p) := by
                    intro n
                    let σ : F ≃ F :=
                      (Equiv.mulLeft₀ (a - b) hsub).trans (Equiv.addLeft (a * n + (α - β)))
                    refine (Fintype.sum_equiv σ _ (fun z ↦ kronShift e z) fun d ↦ ?_).trans
                      (sum_kronShift e)
                    change kronShift e (a * n + (a - b) * d + (α - β)) =
                      kronShift e ((a * n + (α - β)) + (a - b) * d)
                    congr 1
                    ring
                  simp_rw [hinner]
                  rw [← sum_kronecker, sum_kronShift, allOnes_kronecker_allOnes]

/-- Part 3 of Lemma 2: summing `C_{a,α}` over `α ∈ F` yields the all-ones matrix `J_{q^2}`. -/
theorem lemma_CD_sum_alpha {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F]
    [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (a : Option F) :
    ∑ α : F, matC e (DezaIndex.ofOption a) α = allOnes ((Fin m → ZMod p) × (Fin m → ZMod p)) := by
  cases a with
  | none =>
    simp only [DezaIndex.ofOption_none, matC_y]
    rw [← sum_kronecker, sum_kronShift_mul_kronBackId, allOnes_kronecker_allOnes]
  | some a =>
    simp only [DezaIndex.ofOption_some, matC_field]
    rw [Finset.sum_comm]
    have hinner :
        ∀ c : F,
          ∑ α : F, (kronShift e c * kronBackId p m) ⊗ₖ
              (kronShift e (a * c + α) * kronBackId p m) =
            (kronShift e c * kronBackId p m) ⊗ₖ allOnes (Fin m → ZMod p) := by
      intro c
      rw [← kronecker_sum]
      congr 1
      exact (Fintype.sum_equiv (Equiv.addLeft (a * c)) _
        (fun z ↦ kronShift e z * kronBackId p m) fun _ ↦ rfl).trans
        (sum_kronShift_mul_kronBackId e)
    simp_rw [hinner]
    rw [← sum_kronecker, sum_kronShift_mul_kronBackId, allOnes_kronecker_allOnes]

/-- Part 4 of Lemma 2: sum of `D_{a,α}` over `a ∈ F ∪ {y}`. -/
theorem lemma_CD_sum_D {F : Type*} [Field F] [Fintype F] {p m : ℕ} [Module (ZMod p) F]
    [NeZero p] (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (α : F) :
    ∑ a : Option F, matD e (DezaIndex.ofOption a) α =
      (Fintype.card F : ℤ) •
        ((1 : Matrix (Fin m → ZMod p) (Fin m → ZMod p) ℤ) ⊗ₖ kronShift e α) +
      (allOnes (Fin m → ZMod p) - 1 + kronShift e α) ⊗ₖ allOnes (Fin m → ZMod p) := by
  classical
  rw [Fintype.sum_option]
  simp only [DezaIndex.ofOption_none, DezaIndex.ofOption_some, matD_y, matD_field]
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  have hzero :
      ∑ a : F, kronShift e 0 ⊗ₖ kronShift e (a * 0 + α) =
        (Fintype.card F : ℤ) •
          ((1 : Matrix (Fin m → ZMod p) (Fin m → ZMod p) ℤ) ⊗ₖ kronShift e α) := by
    simp [kronShift_zero, ← Nat.cast_smul_eq_nsmul ℤ]
  have hnonzero :
      ∑ c ∈ Finset.univ.erase (0 : F),
          ∑ a : F, kronShift e c ⊗ₖ kronShift e (a * c + α) =
        (allOnes (Fin m → ZMod p) - 1) ⊗ₖ allOnes (Fin m → ZMod p) := by
    have hinner :
        ∀ c ∈ Finset.univ.erase (0 : F),
          ∑ a : F, kronShift e c ⊗ₖ kronShift e (a * c + α) =
            kronShift e c ⊗ₖ allOnes (Fin m → ZMod p) := by
      intro c hc
      have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
      rw [← kronecker_sum]
      congr 1
      let σ : F ≃ F := (Equiv.mulRight₀ c hc0).trans (Equiv.addRight α)
      exact (Fintype.sum_equiv σ _ (fun z ↦ kronShift e z) fun _ ↦ rfl).trans
        (sum_kronShift e)
    rw [Finset.sum_congr rfl hinner, ← sum_kronecker]
    congr 1
    have hfull := sum_kronShift e
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), kronShift_zero] at hfull
    exact eq_sub_of_add_eq' hfull
  rw [hzero, hnonzero, Matrix.add_kronecker]
  abel

/-- Part 5 of Lemma 2: off-diagonal sum of products `P_a P_b` equals `2q (J_{2q+3} - I_{2q+3})`. -/
theorem lemma_CD_sum_P_mul_P {F : Type*} [Fintype F] [DecidableEq F]
    (φ : Option F ≃ Fin (Fintype.card F + 1)) :
    ∑ a : Option F, ∑ b ∈ Finset.univ.erase a, matP φ a * matP φ b =
      (2 * (Fintype.card F : ℤ)) • (allOnes (ZMod (2 * Fintype.card F + 3)) - 1) := by
  have hsplit :
      (∑ a : Option F, matP φ a) * (∑ b : Option F, matP φ b) =
        (∑ a : Option F, matP φ a * matP φ a) +
          ∑ a : Option F, ∑ b ∈ Finset.univ.erase a, matP φ a * matP φ b := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hoff :
      ∑ a : Option F, ∑ b ∈ Finset.univ.erase a, matP φ a * matP φ b =
        (∑ a : Option F, matP φ a) * (∑ b : Option F, matP φ b) -
          ∑ a : Option F, matP φ a * matP φ a :=
    eq_sub_of_add_eq' hsplit.symm
  rw [hoff, sum_matP]
  have hdiag :
      ∑ a : Option F, matP φ a * matP φ a =
        (2 * (Fintype.card F + 1 : ℤ)) •
          (1 : Matrix (ZMod (2 * Fintype.card F + 3)) (ZMod (2 * Fintype.card F + 3)) ℤ) +
          (allOnes (ZMod (2 * Fintype.card F + 3)) - 1) := by
    simp_rw [matP_sq, add_assoc]
    rw [Finset.sum_add_distrib, sum_matP_double, Finset.sum_const, Finset.card_univ,
      Fintype.card_option, ← Nat.cast_smul_eq_nsmul ℤ, smul_smul]
    congr 2
    push_cast
    ring
  rw [hdiag]
  have hsq :
      (allOnes (ZMod (2 * Fintype.card F + 3)) - 1) *
          (allOnes (ZMod (2 * Fintype.card F + 3)) - 1) =
        (2 * (Fintype.card F : ℤ) + 1) • allOnes (ZMod (2 * Fintype.card F + 3)) + 1 := by
    rw [sub_mul, mul_sub, mul_sub, allOnes_mul_allOnes, mul_one, one_mul, one_mul, ZMod.card]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, allOnes_apply, smul_eq_mul]
    push_cast
    ring
  rw [hsq]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, allOnes_apply, smul_eq_mul]
  ring

/-! ### Erratum Counterexample for Coordinatewise Multiplication in `C_{a,α}` -/

/-- The literal coordinatewise-product variant of `C_{a,α}` on `Fin 2 → ZMod 2`, where `a_i c_i`
is computed coordinatewise rather than via finite-field multiplication in `GF(4)`. -/
def coordwiseC (a α : Fin 2 → ZMod 2) :
    Matrix ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) ℤ :=
  ∑ c : Fin 2 → ZMod 2,
    (Matrix.of fun x y ↦ ∏ i : Fin 2, ((shiftMat 2) ^ (c i).val * backIdMat 2) (x i) (y i)) ⊗ₖ
    (Matrix.of fun x y ↦
      ∏ i : Fin 2, ((shiftMat 2) ^ (a i * c i + α i).val * backIdMat 2) (x i) (y i))

/-- Definitional unfolding of `coordwiseC`. -/
lemma coordwiseC_def (a α : Fin 2 → ZMod 2) :
    coordwiseC a α =
      ∑ c : Fin 2 → ZMod 2,
        (Matrix.of fun x y ↦
            ∏ i : Fin 2, ((shiftMat 2) ^ (c i).val * backIdMat 2) (x i) (y i)) ⊗ₖ
        (Matrix.of fun x y ↦
          ∏ i : Fin 2, ((shiftMat 2) ^ (a i * c i + α i).val * backIdMat 2) (x i) (y i)) := by
  rfl

/-- Helper entry evaluation for a single factor of `coordwiseC`. -/
private lemma coordwiseFactor_apply (v x y : Fin 2 → ZMod 2) :
    (∏ i : Fin 2, ((shiftMat 2) ^ (v i).val * backIdMat 2) (x i) (y i)) =
      if x + v + y = (fun _ ↦ -1) then 1 else 0 := by
  have hprod :
      ∏ i : Fin 2, ((shiftMat 2) ^ (v i).val * backIdMat 2) (x i) (y i) =
        ∏ i : Fin 2, if x i + v i + y i = -1 then (1 : ℤ) else 0 := by
    refine Finset.prod_congr rfl fun i _ ↦ shiftMat_pow_mul_backIdMat_apply (v i) (x i) (y i)
  rw [hprod]
  exact prod_ite_eq_ite_forall (x + v + y) (fun _ ↦ -1)

/-- Simplified entry formula for `coordwiseC a 0`. -/
private lemma coordwiseC_zero_apply (a : Fin 2 → ZMod 2)
    (u v : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :
    coordwiseC a 0 u v =
      if u.2 + (fun i ↦ a i * (-1 - u.1 i - v.1 i)) + v.2 = (fun _ ↦ -1) then 1 else 0 := by
  rw [coordwiseC_def, Matrix.sum_apply]
  let c₀ : Fin 2 → ZMod 2 := fun i ↦ -1 - u.1 i - v.1 i
  have hsum :
      ∑ c : Fin 2 → ZMod 2,
          ((Matrix.of fun x y ↦
              ∏ i : Fin 2, ((shiftMat 2) ^ (c i).val * backIdMat 2) (x i) (y i)) ⊗ₖ
            (Matrix.of fun x y ↦
              ∏ i : Fin 2, ((shiftMat 2) ^ (a i * c i + (0 : Fin 2 → ZMod 2) i).val * backIdMat 2)
                (x i) (y i))) u v =
        ∑ c : Fin 2 → ZMod 2,
          if c = c₀ then
            (if u.2 + (fun i ↦ a i * c i) + v.2 = (fun _ ↦ -1) then (1 : ℤ) else 0)
          else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.of_apply, coordwiseFactor_apply]
    have hsecond :
        (∏ i : Fin 2,
          ((shiftMat 2) ^ (a i * c i + (0 : Fin 2 → ZMod 2) i).val * backIdMat 2)
            (u.2 i) (v.2 i)) =
        if u.2 + (fun i ↦ a i * c i) + v.2 = (fun _ ↦ -1) then 1 else 0 := by
      simpa using coordwiseFactor_apply (fun i ↦ a i * c i) u.2 v.2
    rw [hsecond]
    have hiff : u.1 + c + v.1 = (fun _ ↦ -1) ↔ c = c₀ := by
      constructor
      · intro h
        funext i
        have hi : u.1 i + c i + v.1 i = -1 := congrFun h i
        simp only [c₀]
        rw [← hi]
        abel
      · intro h
        rw [h]
        funext i
        simp only [c₀, Pi.add_apply]
        abel
    simp only [hiff]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq' Finset.univ c₀]
  simp [c₀]

/-- Counterexample showing that defining `C_{a,α}` via coordinatewise products `a_i c_i` fails
Lemma 2(2) on `Fin 2 → ZMod 2`: for `a = ![1, 0]` and `b = ![0, 0]`, we have `a ≠ b` yet the
`(0, 0)`-entry of `coordwiseC a 0 * coordwiseC b 0` is `2`, so the product is not `J_16`. -/
theorem coordwise_matC_mul_counterexample :
    let a : Fin 2 → ZMod 2 := ![1, 0]
    let b : Fin 2 → ZMod 2 := ![0, 0]
    a ≠ b ∧
      (coordwiseC a 0 * coordwiseC b 0) (0, 0) (0, 0) = 2 ∧
      coordwiseC a 0 * coordwiseC b 0 ≠ allOnes ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) := by
  dsimp only
  have hab : (![1, 0] : Fin 2 → ZMod 2) ≠ ![0, 0] := by
    intro h
    have h0 : (1 : ZMod 2) = 0 := congrFun h 0
    exact one_ne_zero h0
  have hentry :
      (coordwiseC (![1, 0] : Fin 2 → ZMod 2) 0 * coordwiseC (![0, 0] : Fin 2 → ZMod 2) 0)
        (0, 0) (0, 0) = 2 := by
    rw [Matrix.mul_apply]
    simp_rw [coordwiseC_zero_apply]
    have hprod :
        ∑ u : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2),
          (if (0 : Fin 2 → ZMod 2) +
              (fun i ↦ (![1, 0] : Fin 2 → ZMod 2) i * (-1 - (0 : Fin 2 → ZMod 2) i - u.1 i)) +
              u.2 = (fun _ ↦ -1) then (1 : ℤ) else 0) *
          (if u.2 +
              (fun i ↦ (![0, 0] : Fin 2 → ZMod 2) i * (-1 - u.1 i - (0 : Fin 2 → ZMod 2) i)) +
              0 = (fun _ ↦ -1) then (1 : ℤ) else 0) =
        ∑ u₁ : Fin 2 → ZMod 2, ∑ u₂ : Fin 2 → ZMod 2,
          if u₂ = (fun _ ↦ -1) ∧ u₁ 0 = 1 then (1 : ℤ) else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
      have hcond2 :
          (u₂ + (fun i ↦ (![0, 0] : Fin 2 → ZMod 2) i * (-1 - u₁ i - (0 : Fin 2 → ZMod 2) i)) +
            0 = (fun _ ↦ -1)) ↔ u₂ = (fun _ ↦ -1) := by
        have hz :
            (fun i : Fin 2 ↦
              (![0, 0] : Fin 2 → ZMod 2) i * (-1 - u₁ i - (0 : Fin 2 → ZMod 2) i)) = 0 := by
          funext i
          fin_cases i <;> simp
        rw [hz, add_zero, add_zero]
      simp only [hcond2]
      by_cases hu₂ : u₂ = (fun _ ↦ -1)
      · subst hu₂
        have hcond1 :
            ((0 : Fin 2 → ZMod 2) +
              (fun i ↦ (![1, 0] : Fin 2 → ZMod 2) i * (-1 - (0 : Fin 2 → ZMod 2) i - u₁ i)) +
              (fun _ ↦ -1) = (fun _ ↦ -1)) ↔ u₁ 0 = 1 := by
          constructor
          · intro h
            have h0 := congrFun h 0
            simp only [Pi.add_apply, Pi.zero_apply, Matrix.cons_val_zero, one_mul, zero_add,
              sub_zero] at h0
            have hneg : (-1 : ZMod 2) = 1 := rfl
            rw [hneg] at h0
            have : (1 : ZMod 2) - u₁ 0 = 0 := by
              have := congrArg (· - (1 : ZMod 2)) h0
              simpa using this
            exact (sub_eq_zero.mp this).symm
          · intro h
            funext i
            fin_cases i
            · simp [h]
            · simp
        simp only [hcond1, ↓reduceIte, mul_one, true_and]
      · simp only [hu₂, ↓reduceIte, mul_zero, false_and]
    rw [hprod]
    have hinner :
        ∀ u₁ : Fin 2 → ZMod 2,
          (∑ u₂ : Fin 2 → ZMod 2, if u₂ = (fun _ ↦ -1) ∧ u₁ 0 = 1 then (1 : ℤ) else 0) =
            if u₁ 0 = 1 then 1 else 0 := by
      intro u₁
      by_cases h1 : u₁ 0 = 1 <;> simp [h1]
    simp_rw [hinner]
    let e₂ : (Fin 2 → ZMod 2) ≃ ZMod 2 × ZMod 2 :=
      { toFun := fun f ↦ (f 0, f 1)
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun f ↦ by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hsum2 :
        (∑ u₁ : Fin 2 → ZMod 2, if u₁ 0 = 1 then (1 : ℤ) else 0) =
          ∑ p : ZMod 2 × ZMod 2, if p.1 = 1 then (1 : ℤ) else 0 :=
      Fintype.sum_equiv e₂ _ _ fun _ ↦ rfl
    rw [hsum2, Fintype.sum_prod_type]
    decide
  refine ⟨hab, hentry, ?_⟩
  intro heq
  have h00 := congrFun (congrFun heq (0, 0)) (0, 0)
  rw [hentry, allOnes_apply] at h00
  norm_num at h00

end

end Papers.arxiv_2407_05695
