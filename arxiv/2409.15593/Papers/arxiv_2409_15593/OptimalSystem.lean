module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rehana Naz, Willy Hereman, "Lie symmetries,
   closed-form solutions, and conservation laws of a constitutive equation modeling stress in
   elastic materials", arXiv:2409.15593 (v3), https://arxiv.org/abs/2409.15593v3. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.OptimalSubalgebra
public import Papers.arxiv_2409_15593.Basic
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal System of One-Dimensional Subalgebras of the Symmetry Lie Algebra

Formalizes Section 3 of Naz and Hereman (`arXiv:2409.15593v3`):
the 5D point-symmetry Lie algebra, its adjoint representation via `NormedSpace.exp`, the optimal
system `(731)-(739)`, and discrete-symmetry reduction `(755)-(777)`.

## Source correspondence

`Naz-Hereman-paper-honor-mason-Dec14-2024-on-arXiv-v3-wh.tex`,
Section 3 (`\label{optical-system}`, lines 564–780). No source discrepancies for Section 3.
-/

public section

namespace Papers.arxiv_2409_15593

open Set

/-! ### 1. Symmetry Generators on `(y, t, σ, u)` and Table 1 -/

/-- Symmetry generator `X₁ = ∂_y` on `(y, t, σ, u) : Fin 4 → ℝ`. -/
def genX1 (_ : Fin 4 → ℝ) : Fin 4 → ℝ := ![1, 0, 0, 0]
/-- Symmetry generator `X₂ = ∂_t` on `(y, t, σ, u) : Fin 4 → ℝ`. -/
def genX2 (_ : Fin 4 → ℝ) : Fin 4 → ℝ := ![0, 1, 0, 0]
/-- Symmetry generator `X₃ = ∂_u` on `(y, t, σ, u) : Fin 4 → ℝ`. -/
def genX3 (_ : Fin 4 → ℝ) : Fin 4 → ℝ := ![0, 0, 0, 1]
/-- Symmetry generator `X₄ = t ∂_u` on `(y, t, σ, u) : Fin 4 → ℝ`. -/
def genX4 (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![0, 0, 0, x 1]
/-- Symmetry generator `X₅ = y ∂_y + t ∂_t + u ∂_u` on `(y, t, σ, u) : Fin 4 → ℝ`. -/
def genX5 (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![x 0, x 1, 0, x 3]
/-- Indexed family of the five symmetry generators `(X₁, X₂, X₃, X₄, X₅)`. -/
def genX (i : Fin 5) : (Fin 4 → ℝ) → (Fin 4 → ℝ) := ![genX1, genX2, genX3, genX4, genX5] i

/-- Definitional equation for `genX1`. -/
theorem genX1_def : genX1 = fun _ : Fin 4 → ℝ ↦ ![1, 0, 0, 0] := by rfl
/-- Pointwise evaluation of `genX1`. -/
@[simp] theorem genX1_apply (x : Fin 4 → ℝ) : genX1 x = ![1, 0, 0, 0] := by rfl
/-- Definitional equation for `genX2`. -/
theorem genX2_def : genX2 = fun _ : Fin 4 → ℝ ↦ ![0, 1, 0, 0] := by rfl
/-- Pointwise evaluation of `genX2`. -/
@[simp] theorem genX2_apply (x : Fin 4 → ℝ) : genX2 x = ![0, 1, 0, 0] := by rfl
/-- Definitional equation for `genX3`. -/
theorem genX3_def : genX3 = fun _ : Fin 4 → ℝ ↦ ![0, 0, 0, 1] := by rfl
/-- Pointwise evaluation of `genX3`. -/
@[simp] theorem genX3_apply (x : Fin 4 → ℝ) : genX3 x = ![0, 0, 0, 1] := by rfl
/-- Definitional equation for `genX4`. -/
theorem genX4_def : genX4 = fun x : Fin 4 → ℝ ↦ ![0, 0, 0, x 1] := by rfl
/-- Pointwise evaluation of `genX4`. -/
@[simp] theorem genX4_apply (x : Fin 4 → ℝ) : genX4 x = ![0, 0, 0, x 1] := by rfl
/-- Definitional equation for `genX5`. -/
theorem genX5_def : genX5 = fun x : Fin 4 → ℝ ↦ ![x 0, x 1, 0, x 3] := by rfl
/-- Pointwise evaluation of `genX5`. -/
@[simp] theorem genX5_apply (x : Fin 4 → ℝ) : genX5 x = ![x 0, x 1, 0, x 3] := by rfl
/-- Evaluation of `genX` at `0`. -/
@[simp] theorem genX_zero : genX 0 = genX1 := by rfl
/-- Evaluation of `genX` at `1`. -/
@[simp] theorem genX_one : genX 1 = genX2 := by rfl
/-- Evaluation of `genX` at `2`. -/
@[simp] theorem genX_two : genX 2 = genX3 := by rfl
/-- Evaluation of `genX` at `3`. -/
@[simp] theorem genX_three : genX 3 = genX4 := by rfl
/-- Evaluation of `genX` at `4`. -/
@[simp] theorem genX_four : genX 4 = genX5 := by rfl

private def linX4 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := genX4
  map_add' x y := by ext i; fin_cases i <;> simp [genX4_apply]
  map_smul' c x := by ext i; fin_cases i <;> simp [genX4_apply]

private def linX5 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := genX5
  map_add' x y := by ext i; fin_cases i <;> simp [genX5_apply]
  map_smul' c x := by ext i; fin_cases i <;> simp [genX5_apply]

private noncomputable def linGen : Fin 5 → (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ![0, 0, 0, linX4.toContinuousLinearMap, linX5.toContinuousLinearMap]

private lemma linX4_clm_apply (x : Fin 4 → ℝ) : linX4.toContinuousLinearMap x = genX4 x := by rfl
private lemma linX5_clm_apply (x : Fin 4 → ℝ) : linX5.toContinuousLinearMap x = genX5 x := by rfl

private lemma hasFDerivAt_genX (i : Fin 5) (x : Fin 4 → ℝ) :
    HasFDerivAt (genX i) (linGen i) x := by
  fin_cases i
  · change HasFDerivAt genX1 0 x; rw [genX1_def]; exact hasFDerivAt_const _ x
  · change HasFDerivAt genX2 0 x; rw [genX2_def]; exact hasFDerivAt_const _ x
  · change HasFDerivAt genX3 0 x; rw [genX3_def]; exact hasFDerivAt_const _ x
  · change HasFDerivAt genX4 linX4.toContinuousLinearMap x
    rw [show genX4 = fun y ↦ linX4.toContinuousLinearMap y from by ext y k; rfl]
    exact linX4.toContinuousLinearMap.hasFDerivAt
  · change HasFDerivAt genX5 linX5.toContinuousLinearMap x
    rw [show genX5 = fun y ↦ linX5.toContinuousLinearMap y from by ext y k; rfl]
    exact linX5.toContinuousLinearMap.hasFDerivAt

private lemma fderiv_genX (i : Fin 5) (x : Fin 4 → ℝ) : fderiv ℝ (genX i) x = linGen i :=
  (hasFDerivAt_genX i x).fderiv

/-- Each generator `genX i` is everywhere Fréchet differentiable on `Fin 4 → ℝ`. -/
theorem differentiable_genX (i : Fin 5) : Differentiable ℝ (genX i) :=
  fun x ↦ (hasFDerivAt_genX i x).differentiableAt

private lemma lieBracket_genX (i j : Fin 5) :
    VectorField.lieBracket ℝ (genX i) (genX j) =
      fun x ↦ linGen j (genX i x) - linGen i (genX j x) := by
  ext x k; simp only [VectorField.lieBracket, fderiv_genX]

private lemma lieBracket_genX_check (i j : Fin 5) (V : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (h : ∀ x (k : Fin 4), linGen j (genX i x) k - linGen i (genX j x) k = V x k) :
    VectorField.lieBracket ℝ (genX i) (genX j) = V := by
  rw [lieBracket_genX]; ext x k; exact h x k

/-- Commutator relations `[X₁, Xⱼ]` for `j = 1, ..., 5`. -/
theorem commutator_table_row1 :
    VectorField.lieBracket ℝ genX1 genX1 = 0 ∧ VectorField.lieBracket ℝ genX1 genX2 = 0 ∧
    VectorField.lieBracket ℝ genX1 genX3 = 0 ∧ VectorField.lieBracket ℝ genX1 genX4 = 0 ∧
    VectorField.lieBracket ℝ genX1 genX5 = genX1 := by
  simp only [← genX_zero, ← genX_one, ← genX_two, ← genX_three, ← genX_four]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact lieBracket_genX_check _ _ _ fun x k ↦ by
      fin_cases k <;> simp [linGen, linX4_clm_apply, linX5_clm_apply]

/-- Commutator relations `[X₂, Xⱼ]` for `j = 1, ..., 5`. -/
theorem commutator_table_row2 :
    VectorField.lieBracket ℝ genX2 genX1 = 0 ∧ VectorField.lieBracket ℝ genX2 genX2 = 0 ∧
    VectorField.lieBracket ℝ genX2 genX3 = 0 ∧ VectorField.lieBracket ℝ genX2 genX4 = genX3 ∧
    VectorField.lieBracket ℝ genX2 genX5 = genX2 := by
  simp only [← genX_zero, ← genX_one, ← genX_two, ← genX_three, ← genX_four]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact lieBracket_genX_check _ _ _ fun x k ↦ by
      fin_cases k <;> simp [linGen, linX4_clm_apply, linX5_clm_apply]

/-- Commutator relations `[X₃, Xⱼ]` for `j = 1, ..., 5`. -/
theorem commutator_table_row3 :
    VectorField.lieBracket ℝ genX3 genX1 = 0 ∧ VectorField.lieBracket ℝ genX3 genX2 = 0 ∧
    VectorField.lieBracket ℝ genX3 genX3 = 0 ∧ VectorField.lieBracket ℝ genX3 genX4 = 0 ∧
    VectorField.lieBracket ℝ genX3 genX5 = genX3 := by
  simp only [← genX_zero, ← genX_one, ← genX_two, ← genX_three, ← genX_four]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact lieBracket_genX_check _ _ _ fun x k ↦ by
      fin_cases k <;> simp [linGen, linX4_clm_apply, linX5_clm_apply]

/-- Commutator relations `[X₄, Xⱼ]` for `j = 1, ..., 5`. -/
theorem commutator_table_row4 :
    VectorField.lieBracket ℝ genX4 genX1 = 0 ∧ VectorField.lieBracket ℝ genX4 genX2 = -genX3 ∧
    VectorField.lieBracket ℝ genX4 genX3 = 0 ∧ VectorField.lieBracket ℝ genX4 genX4 = 0 ∧
    VectorField.lieBracket ℝ genX4 genX5 = 0 := by
  simp only [← genX_zero, ← genX_one, ← genX_two, ← genX_three, ← genX_four]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact lieBracket_genX_check _ _ _ fun x k ↦ by
      fin_cases k <;> simp [linGen, linX4_clm_apply, linX5_clm_apply]

/-- Commutator relations `[X₅, Xⱼ]` for `j = 1, ..., 5`. -/
theorem commutator_table_row5 :
    VectorField.lieBracket ℝ genX5 genX1 = -genX1 ∧ VectorField.lieBracket ℝ genX5 genX2 = -genX2 ∧
    VectorField.lieBracket ℝ genX5 genX3 = -genX3 ∧ VectorField.lieBracket ℝ genX5 genX4 = 0 ∧
    VectorField.lieBracket ℝ genX5 genX5 = 0 := by
  simp only [← genX_zero, ← genX_one, ← genX_two, ← genX_three, ← genX_four]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact lieBracket_genX_check _ _ _ fun x k ↦ by
      fin_cases k <;> simp [linGen, linX4_clm_apply, linX5_clm_apply]

/-- The five symmetry generators `X₁, ..., X₅` are linearly independent over `ℝ`. -/
theorem linearIndependent_genX : LinearIndependent ℝ genX := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have h0 : (∑ j : Fin 5, c j • genX j) 0 = 0 := by rw [hc]; rfl
  have h1 : (∑ j : Fin 5, c j • genX j) ![1, 1, 0, 0] = 0 := by rw [hc]; rfl
  have hc0 : c 0 = 0 := by simpa [Fin.sum_univ_five] using congr_fun h0 0
  have hc1 : c 1 = 0 := by simpa [Fin.sum_univ_five] using congr_fun h0 1
  have hc2 : c 2 = 0 := by simpa [Fin.sum_univ_five] using congr_fun h0 3
  have hc4 : c 4 = 0 := by simpa [Fin.sum_univ_five, hc0] using congr_fun h1 0
  have hc3 : c 3 = 0 := by simpa [Fin.sum_univ_five, hc2, hc4] using congr_fun h1 3
  fin_cases i <;> assumption

/-! ### 2. The Five-Dimensional Symmetry Lie Algebra `SymmAlgebra` -/

/-- The 5-dimensional symmetry Lie algebra spanned by `X₁, ..., X₅`. -/
@[ext]
structure SymmAlgebra where
  /-- Coordinates `(a₁, a₂, a₃, a₄, a₅)` in the basis `(X₁, X₂, X₃, X₄, X₅)`. -/
  coords : Fin 5 → ℝ

/-- Injectivity of the coordinate projection `SymmAlgebra.coords`. -/
theorem coords_injective : Function.Injective SymmAlgebra.coords := fun _ _ h ↦ SymmAlgebra.ext h

instance : Zero SymmAlgebra := ⟨⟨0⟩⟩
instance : Add SymmAlgebra := ⟨fun X Y ↦ ⟨X.coords + Y.coords⟩⟩
instance : Neg SymmAlgebra := ⟨fun X ↦ ⟨-X.coords⟩⟩
instance : Sub SymmAlgebra := ⟨fun X Y ↦ ⟨X.coords - Y.coords⟩⟩
instance : SMul ℕ SymmAlgebra := ⟨fun n X ↦ ⟨n • X.coords⟩⟩
instance : SMul ℤ SymmAlgebra := ⟨fun z X ↦ ⟨z • X.coords⟩⟩
instance : SMul ℝ SymmAlgebra := ⟨fun c X ↦ ⟨c • X.coords⟩⟩

instance : AddCommGroup SymmAlgebra :=
  Function.Injective.addCommGroup SymmAlgebra.coords coords_injective rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ SymmAlgebra where
  smul := (· • ·)
  one_smul _ := by ext i; exact one_smul ℝ _
  mul_smul a b _ := by ext i; exact mul_smul a b _
  smul_zero a := by ext i; exact smul_zero a
  smul_add a _ _ := by ext i; exact smul_add a _ _
  add_smul a b _ := by ext i; exact add_smul a b _
  zero_smul _ := by ext i; exact zero_smul ℝ _

/-- Coordinate projection `SymmAlgebra ≃ₗ[ℝ] (Fin 5 → ℝ)` as an `ℝ`-linear equivalence. -/
def coordsEquiv : SymmAlgebra ≃ₗ[ℝ] (Fin 5 → ℝ) where
  toFun := SymmAlgebra.coords; invFun v := ⟨v⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

noncomputable instance : NormedAddCommGroup SymmAlgebra :=
  NormedAddCommGroup.induced SymmAlgebra (Fin 5 → ℝ) coordsEquiv coordsEquiv.injective

noncomputable instance : NormedSpace ℝ SymmAlgebra :=
  NormedSpace.induced ℝ SymmAlgebra (Fin 5 → ℝ) coordsEquiv

instance : FiniteDimensional ℝ SymmAlgebra := coordsEquiv.symm.finiteDimensional

instance : Bracket SymmAlgebra SymmAlgebra where
  bracket X Y := ⟨![
    X.coords 0 * Y.coords 4 - X.coords 4 * Y.coords 0,
    X.coords 1 * Y.coords 4 - X.coords 4 * Y.coords 1,
    X.coords 1 * Y.coords 3 - X.coords 3 * Y.coords 1 +
      X.coords 2 * Y.coords 4 - X.coords 4 * Y.coords 2, 0, 0]⟩

/-- Coordinate formula for `0 : SymmAlgebra`. -/
@[simp] theorem coords_zero : (0 : SymmAlgebra).coords = 0 := by rfl
/-- Coordinate formula for `X + Y`. -/
@[simp] theorem coords_add (X Y : SymmAlgebra) : (X + Y).coords = X.coords + Y.coords := by rfl
/-- Coordinate formula for `-X`. -/
@[simp] theorem coords_neg (X : SymmAlgebra) : (-X).coords = -X.coords := by rfl
/-- Coordinate formula for `X - Y`. -/
@[simp] theorem coords_sub (X Y : SymmAlgebra) : (X - Y).coords = X.coords - Y.coords := by rfl
/-- Coordinate formula for `c • X`. -/
@[simp] theorem coords_smul (c : ℝ) (X : SymmAlgebra) : (c • X).coords = c • X.coords := by rfl
/-- Coordinate formula for `⁅X, Y⁆` in `SymmAlgebra`. -/
@[simp] theorem coords_bracket (X Y : SymmAlgebra) :
    ⁅X, Y⁆.coords = ![
      X.coords 0 * Y.coords 4 - X.coords 4 * Y.coords 0,
      X.coords 1 * Y.coords 4 - X.coords 4 * Y.coords 1,
      X.coords 1 * Y.coords 3 - X.coords 3 * Y.coords 1 +
        X.coords 2 * Y.coords 4 - X.coords 4 * Y.coords 2, 0, 0] := by rfl
/-- Evaluation of `coordsEquiv`. -/
@[simp] theorem coordsEquiv_apply (X : SymmAlgebra) : coordsEquiv X = X.coords := by rfl
/-- Evaluation of `coordsEquiv.symm`. -/
@[simp] theorem coordsEquiv_symm_apply (v : Fin 5 → ℝ) : coordsEquiv.symm v = ⟨v⟩ := by rfl

instance : LieRing SymmAlgebra where
  add_lie _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  lie_add _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  lie_self _ := by ext i; fin_cases i <;> simp <;> ring
  leibniz_lie _ _ _ := by ext i; fin_cases i <;> simp <;> ring

instance : LieAlgebra ℝ SymmAlgebra where
  lie_smul _ _ _ := by ext i; fin_cases i <;> simp <;> ring

/-- The `i`-th standard basis vector `X_{i+1}` of `SymmAlgebra` (`i : Fin 5`). -/
def basis (i : Fin 5) : SymmAlgebra := ⟨Pi.single i (1 : ℝ)⟩
/-- Definitional equation for `basis`. -/
theorem basis_def (i : Fin 5) : basis i = ⟨Pi.single i (1 : ℝ)⟩ := by rfl
/-- Coordinate evaluation of `basis i`. -/
@[simp] theorem coords_basis (i : Fin 5) : (basis i).coords = Pi.single i (1 : ℝ) := by rfl

/-- Basis expansion `X = ∑ i, X.coords i • basis i` in `SymmAlgebra`. -/
theorem eq_sum_basis (X : SymmAlgebra) : X = ∑ i : Fin 5, X.coords i • basis i := by
  ext j
  have hsum : (∑ i : Fin 5, X.coords i • basis i).coords j =
      ∑ i : Fin 5, (X.coords i • basis i).coords j := by
    change coordsEquiv (∑ i : Fin 5, X.coords i • basis i) j = _
    rw [map_sum]; simp
  rw [hsum]; fin_cases j <;> simp [Fin.sum_univ_five]

/-- Realization of `SymmAlgebra` as concrete vector fields on `(Fin 4 → ℝ) → (Fin 4 → ℝ)`. -/
def toPointField : SymmAlgebra →ₗ[ℝ] ((Fin 4 → ℝ) → (Fin 4 → ℝ)) where
  toFun X p := ∑ i : Fin 5, X.coords i • genX i p
  map_add' _ _ := by ext p k; simp [Finset.sum_add_distrib, add_smul]
  map_smul' _ _ := by ext p k; simp [Finset.mul_sum, mul_assoc]

/-- Definitional equation for `toPointField`. -/
theorem toPointField_def :
    ⇑toPointField = fun (X : SymmAlgebra) (p : Fin 4 → ℝ) ↦ ∑ i : Fin 5, X.coords i • genX i p :=
  by rfl

/-- Pointwise evaluation of `toPointField`. -/
@[simp] theorem toPointField_apply (X : SymmAlgebra) (p : Fin 4 → ℝ) :
    toPointField X p = ∑ i : Fin 5, X.coords i • genX i p := by rfl

/-- `toPointField` sends `basis i` to `genX i`. -/
@[simp] theorem toPointField_basis (i : Fin 5) : toPointField (basis i) = genX i := by
  ext p k; fin_cases i <;> simp [Fin.sum_univ_five]

/-- `toPointField` is injective. -/
theorem toPointField_injective : Function.Injective toPointField := by
  intro X Y hXY
  have hzero : (∑ i : Fin 5, (X.coords i - Y.coords i) • genX i) = 0 := by
    ext p k; have hp := congr_fun (congr_fun hXY p) k
    simp only [toPointField_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hp
    simp [sub_mul, Finset.sum_sub_distrib, hp]
  have hlin := Fintype.linearIndependent_iff.mp linearIndependent_genX
    (fun i ↦ X.coords i - Y.coords i) hzero
  ext i; exact sub_eq_zero.mp (hlin i)

private lemma fderiv_toPointField (X : SymmAlgebra) (p : Fin 4 → ℝ) :
    fderiv ℝ (toPointField X) p =
      X.coords 3 • linX4.toContinuousLinearMap + X.coords 4 • linX5.toContinuousLinearMap := by
  have hsum := HasFDerivAt.sum (u := Finset.univ)
    fun i (_ : i ∈ Finset.univ) ↦ (hasFDerivAt_genX i p).const_smul (X.coords i)
  have heq : (∑ i : Fin 5, X.coords i • genX i) = toPointField X := by
    ext q k; simp [toPointField_apply]
  rw [heq] at hsum; rw [hsum.fderiv, Fin.sum_univ_five]; simp [linGen]

/-- `toPointField` preserves the Lie bracket. -/
theorem toPointField_lie (X Y : SymmAlgebra) :
    toPointField ⁅X, Y⁆ = VectorField.lieBracket ℝ (toPointField X) (toPointField Y) := by
  ext p k
  simp only [VectorField.lieBracket, fderiv_toPointField, add_apply, smul_apply, linX4_clm_apply,
    linX5_clm_apply, toPointField_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    Fin.sum_univ_five, coords_bracket, genX_zero, genX_one, genX_two, genX_three, genX_four]
  fin_cases k <;> simp <;> ring

/-! ### 3. Adjoint Representation `Ad (exp (ε X)) Y` and Table 2 -/

/-- Continuous linear map on `SymmAlgebra` realizing `LieAlgebra.ad ℝ SymmAlgebra X`. -/
noncomputable def adCLM (X : SymmAlgebra) : SymmAlgebra →L[ℝ] SymmAlgebra :=
  LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ SymmAlgebra X : SymmAlgebra →ₗ[ℝ] SymmAlgebra)

/-- Definitional equation for `adCLM`. -/
theorem adCLM_def (X : SymmAlgebra) :
    adCLM X = LinearMap.toContinuousLinearMap
      (LieAlgebra.ad ℝ SymmAlgebra X : SymmAlgebra →ₗ[ℝ] SymmAlgebra) := by rfl

/-- Evaluation of `adCLM X` at `Y` equals `⁅X, Y⁆`. -/
@[simp] theorem adCLM_apply (X Y : SymmAlgebra) : adCLM X Y = ⁅X, Y⁆ := by rw [adCLM_def]; simp

/-- Iterated power `(adCLM X ^ n) Y` coincides with `(LieAlgebra.ad ℝ SymmAlgebra X ^ n) Y`. -/
theorem adCLM_pow_apply (X Y : SymmAlgebra) (n : ℕ) :
    (adCLM X ^ n) Y = (LieAlgebra.ad ℝ SymmAlgebra X ^ n) Y := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih => simp only [pow_succ', mul_apply_eq_comp, ih, adCLM_apply, LieAlgebra.ad_apply]

/-- Adjoint action `Ad (exp (ε X)) Y = NormedSpace.exp (-ε • adCLM X) Y`. -/
noncomputable def adjointExp (ε : ℝ) (X Y : SymmAlgebra) : SymmAlgebra :=
  NormedSpace.exp (-ε • adCLM X) Y

/-- Definitional equation for `adjointExp`. -/
theorem adjointExp_def (ε : ℝ) (X Y : SymmAlgebra) :
    adjointExp ε X Y = NormedSpace.exp (-ε • adCLM X) Y := by rfl

/-- Lie series expansion: `adjointExp ε X Y` is the unconditional sum of
`((-1)^n * ε^n / n!) • (ad X)^n Y`. -/
theorem hasSum_adjointExp (ε : ℝ) (X Y : SymmAlgebra) :
    HasSum (fun n : ℕ ↦
      ((-1 : ℝ) ^ n * ε ^ n / (Nat.factorial n : ℝ)) •
        ((LieAlgebra.ad ℝ SymmAlgebra X ^ n) Y))
      (adjointExp ε X Y) := by
  have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-ε • adCLM X)).map
    (ContinuousLinearMap.apply ℝ SymmAlgebra Y) (ContinuousLinearMap.continuous _)
  refine hsum.congr_fun fun n ↦ ?_
  simp only [Function.comp_def, ContinuousLinearMap.apply_apply, smul_pow,
    smul_apply, smul_smul, adCLM_pow_apply]
  congr 1; rw [show -ε = (-1 : ℝ) * ε by ring, mul_pow, div_eq_inv_mul]

/-- Lie series identity expressing `adjointExp ε X Y` as a `tsum`. -/
theorem adjointExp_eq_tsum (ε : ℝ) (X Y : SymmAlgebra) :
    adjointExp ε X Y = ∑' n : ℕ,
      ((-1 : ℝ) ^ n * ε ^ n / (Nat.factorial n : ℝ)) •
        ((LieAlgebra.ad ℝ SymmAlgebra X ^ n) Y) :=
  (hasSum_adjointExp ε X Y).tsum_eq.symm

/-- Finite truncation of the Lie series when `(ad X)^N = 0`. -/
theorem adjointExp_eq_sum_of_pow_eq_zero {X : SymmAlgebra} {N : ℕ}
    (hN : ∀ Y : SymmAlgebra, (LieAlgebra.ad ℝ SymmAlgebra X ^ N) Y = 0)
    (ε : ℝ) (Y : SymmAlgebra) :
    adjointExp ε X Y = ∑ n ∈ Finset.range N,
      ((-1 : ℝ) ^ n * ε ^ n / (Nat.factorial n : ℝ)) •
        ((LieAlgebra.ad ℝ SymmAlgebra X ^ n) Y) := by
  have hvanish : ∀ n ∉ Finset.range N,
      ((-1 : ℝ) ^ n * ε ^ n / (Nat.factorial n : ℝ)) •
        ((LieAlgebra.ad ℝ SymmAlgebra X ^ n) Y) = 0 := by
    intro n hn; rw [Finset.mem_range, not_lt] at hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm, pow_add (LieAlgebra.ad ℝ SymmAlgebra X) k N, mul_apply_eq_comp,
      hN, map_zero, smul_zero]
  rw [adjointExp_eq_tsum, tsum_eq_sum hvanish]

/-- `adjointExp 0 X Y = Y`. -/
@[simp] theorem adjointExp_zero (X Y : SymmAlgebra) : adjointExp 0 X Y = Y := by
  rw [adjointExp_def, neg_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]

/-- Group law `adjointExp (ε₁ + ε₂) X Y = adjointExp ε₁ X (adjointExp ε₂ X Y)`. -/
theorem adjointExp_add (ε₁ ε₂ : ℝ) (X Y : SymmAlgebra) :
    adjointExp (ε₁ + ε₂) X Y = adjointExp ε₁ X (adjointExp ε₂ X Y) := by
  rw [adjointExp_def, adjointExp_def, adjointExp_def]
  have hcomm : Commute (-ε₁ • adCLM X) (-ε₂ • adCLM X) :=
    ((Commute.refl (adCLM X)).smul_left (-ε₁)).smul_right (-ε₂)
  have hrad {T : SymmAlgebra →L[ℝ] SymmAlgebra} :
      T ∈ Metric.eball (0 : SymmAlgebra →L[ℝ] SymmAlgebra)
        (NormedSpace.expSeries ℝ (SymmAlgebra →L[ℝ] SymmAlgebra)).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _
  rw [neg_add, add_smul, NormedSpace.exp_add_of_commute_of_mem_ball hcomm hrad hrad,
    mul_apply_eq_comp]

/-- Invertibility: `adjointExp (-ε) X (adjointExp ε X Y) = Y`. -/
@[simp] theorem adjointExp_neg_adjointExp (ε : ℝ) (X Y : SymmAlgebra) :
    adjointExp (-ε) X (adjointExp ε X Y) = Y := by
  rw [← adjointExp_add, neg_add_cancel, adjointExp_zero]

private lemma ad_basis_sq_zero {i : Fin 5} (hi : i ≠ 4) (Z : SymmAlgebra) :
    (LieAlgebra.ad ℝ SymmAlgebra (basis i) ^ 2) Z = 0 := by
  rw [pow_two, mul_apply_eq_comp, LieAlgebra.ad_apply, LieAlgebra.ad_apply]
  fin_cases i
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k <;> simp
  · exact absurd rfl hi

private lemma adjointExp_of_sq_zero {X : SymmAlgebra}
    (h2 : ∀ Z : SymmAlgebra, (LieAlgebra.ad ℝ SymmAlgebra X ^ 2) Z = 0)
    (ε : ℝ) (Y : SymmAlgebra) : adjointExp ε X Y = Y - ε • ⁅X, Y⁆ := by
  rw [adjointExp_eq_sum_of_pow_eq_zero h2, Finset.sum_range_succ, Finset.sum_range_one]
  ext k; simp [sub_eq_add_neg]

/-- General formula for `Ad (exp (ε X₁)) Y`. -/
theorem adjointExp_basis0 (ε : ℝ) (Y : SymmAlgebra) :
    adjointExp ε (basis 0) Y = Y - (ε * Y.coords 4) • basis 0 := by
  rw [adjointExp_of_sq_zero (ad_basis_sq_zero (by decide))]; ext k; fin_cases k <;> simp

/-- General formula for `Ad (exp (ε X₂)) Y`. -/
theorem adjointExp_basis1 (ε : ℝ) (Y : SymmAlgebra) :
    adjointExp ε (basis 1) Y = Y - (ε * Y.coords 3) • basis 2 - (ε * Y.coords 4) • basis 1 := by
  rw [adjointExp_of_sq_zero (ad_basis_sq_zero (by decide))]; ext k; fin_cases k <;> simp

/-- General formula for `Ad (exp (ε X₃)) Y`. -/
theorem adjointExp_basis2 (ε : ℝ) (Y : SymmAlgebra) :
    adjointExp ε (basis 2) Y = Y - (ε * Y.coords 4) • basis 2 := by
  rw [adjointExp_of_sq_zero (ad_basis_sq_zero (by decide))]; ext k; fin_cases k <;> simp

/-- General formula for `Ad (exp (ε X₄)) Y`. -/
theorem adjointExp_basis3 (ε : ℝ) (Y : SymmAlgebra) :
    adjointExp ε (basis 3) Y = Y + (ε * Y.coords 1) • basis 2 := by
  rw [adjointExp_of_sq_zero (ad_basis_sq_zero (by decide))]; ext k; fin_cases k <;> simp

/-- General formula for `Ad (exp (ε X₅)) Y`. -/
theorem adjointExp_basis4 (ε : ℝ) (Y : SymmAlgebra) :
    adjointExp ε (basis 4) Y =
      Real.exp ε • (Y.coords 0 • basis 0 + Y.coords 1 • basis 1 + Y.coords 2 • basis 2) +
        Y.coords 3 • basis 3 + Y.coords 4 • basis 4 := by
  let P012 : SymmAlgebra := Y.coords 0 • basis 0 + Y.coords 1 • basis 1 + Y.coords 2 • basis 2
  let P34 : SymmAlgebra := Y.coords 3 • basis 3 + Y.coords 4 • basis 4
  have hY : Y = P012 + P34 := by ext k; fin_cases k <;> simp [P012, P34]
  have h4 : ⁅basis 4, P012⁆ = -P012 := by ext k; fin_cases k <;> simp [P012]
  have hpow : ∀ m : ℕ,
      (LieAlgebra.ad ℝ SymmAlgebra (basis 4) ^ (m + 1)) Y = (-1 : ℝ) ^ (m + 1) • P012 := by
    intro m; induction m with
    | zero => rw [zero_add, pow_one, LieAlgebra.ad_apply]; ext k; fin_cases k <;> simp [P012]
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LieAlgebra.ad_apply,
        h4, smul_neg, pow_succ (-1 : ℝ) (m + 1), mul_neg_one, neg_smul]
  have hexp_sum :
      HasSum (fun n : ℕ ↦ (ε ^ n / (Nat.factorial n : ℝ)) • P012) (Real.exp ε • P012) := by
    simpa only [← Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp ε).smul_const P012
  have hP34_sum : HasSum (Pi.single (M := fun _ ↦ SymmAlgebra) 0 P34) P34 :=
    hasSum_single 0 (fun n hn ↦ Pi.single_eq_of_ne hn _)
  have htotal : HasSum
      (fun n : ℕ ↦ ((-1 : ℝ) ^ n * ε ^ n / (Nat.factorial n : ℝ)) •
        ((LieAlgebra.ad ℝ SymmAlgebra (basis 4) ^ n) Y))
      (Real.exp ε • P012 + P34) := by
    refine (hexp_sum.add hP34_sum).congr_fun fun n ↦ ?_
    rcases n with _ | m
    · simp [hY]
    · rw [Pi.single_eq_of_ne (Nat.succ_ne_zero m), add_zero, hpow m, smul_smul]; congr 1
      have hsq : ((-1 : ℝ) ^ (m + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      linear_combination (ε ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) * hsq
  simpa [P012, P34, add_assoc] using (hasSum_adjointExp ε (basis 4) Y).unique htotal

/-- Adjoint action `Ad (exp (ε X₁)) Xⱼ` on the basis generators `X₁, ..., X₅`. -/
theorem adjoint_table_row1 (ε : ℝ) :
    adjointExp ε (basis 0) (basis 0) = basis 0 ∧ adjointExp ε (basis 0) (basis 1) = basis 1 ∧
    adjointExp ε (basis 0) (basis 2) = basis 2 ∧ adjointExp ε (basis 0) (basis 3) = basis 3 ∧
    adjointExp ε (basis 0) (basis 4) = basis 4 - ε • basis 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [adjointExp_basis0]

/-- Adjoint action `Ad (exp (ε X₂)) Xⱼ` on the basis generators `X₁, ..., X₅`. -/
theorem adjoint_table_row2 (ε : ℝ) :
    adjointExp ε (basis 1) (basis 0) = basis 0 ∧ adjointExp ε (basis 1) (basis 1) = basis 1 ∧
    adjointExp ε (basis 1) (basis 2) = basis 2 ∧
    adjointExp ε (basis 1) (basis 3) = basis 3 - ε • basis 2 ∧
    adjointExp ε (basis 1) (basis 4) = basis 4 - ε • basis 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [adjointExp_basis1]

/-- Adjoint action `Ad (exp (ε X₃)) Xⱼ` on the basis generators `X₁, ..., X₅`. -/
theorem adjoint_table_row3 (ε : ℝ) :
    adjointExp ε (basis 2) (basis 0) = basis 0 ∧ adjointExp ε (basis 2) (basis 1) = basis 1 ∧
    adjointExp ε (basis 2) (basis 2) = basis 2 ∧ adjointExp ε (basis 2) (basis 3) = basis 3 ∧
    adjointExp ε (basis 2) (basis 4) = basis 4 - ε • basis 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [adjointExp_basis2]

/-- Adjoint action `Ad (exp (ε X₄)) Xⱼ` on the basis generators `X₁, ..., X₅`. -/
theorem adjoint_table_row4 (ε : ℝ) :
    adjointExp ε (basis 3) (basis 0) = basis 0 ∧
    adjointExp ε (basis 3) (basis 1) = basis 1 + ε • basis 2 ∧
    adjointExp ε (basis 3) (basis 2) = basis 2 ∧ adjointExp ε (basis 3) (basis 3) = basis 3 ∧
    adjointExp ε (basis 3) (basis 4) = basis 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [adjointExp_basis3]

/-- Adjoint action `Ad (exp (ε X₅)) Xⱼ` on the basis generators `X₁, ..., X₅`. -/
theorem adjoint_table_row5 (ε : ℝ) :
    adjointExp ε (basis 4) (basis 0) = Real.exp ε • basis 0 ∧
    adjointExp ε (basis 4) (basis 1) = Real.exp ε • basis 1 ∧
    adjointExp ε (basis 4) (basis 2) = Real.exp ε • basis 2 ∧
    adjointExp ε (basis 4) (basis 3) = basis 3 ∧
    adjointExp ε (basis 4) (basis 4) = basis 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [adjointExp_basis4]

/-- `adjointExp ε (basis i)` packaged as a Lie algebra automorphism of `SymmAlgebra`. -/
noncomputable def adjointExpEquiv (ε : ℝ) (i : Fin 5) : SymmAlgebra ≃ₗ⁅ℝ⁆ SymmAlgebra where
  toFun := adjointExp ε (basis i)
  invFun := adjointExp (-ε) (basis i)
  left_inv Y := adjointExp_neg_adjointExp ε (basis i) Y
  right_inv Y := by simpa using adjointExp_neg_adjointExp (-ε) (basis i) Y
  map_add' _ _ := by fin_cases i <;> (ext k; fin_cases k <;> simp [adjointExp_basis0,
    adjointExp_basis1, adjointExp_basis2, adjointExp_basis3, adjointExp_basis4] <;> ring)
  map_smul' _ _ := by fin_cases i <;> (ext k; fin_cases k <;> simp [adjointExp_basis0,
    adjointExp_basis1, adjointExp_basis2, adjointExp_basis3, adjointExp_basis4] <;> ring)
  map_lie' {_ _} := by fin_cases i <;> (ext k; fin_cases k <;> simp [adjointExp_basis0,
    adjointExp_basis1, adjointExp_basis2, adjointExp_basis3, adjointExp_basis4] <;> ring)

/-- Evaluation of `adjointExpEquiv`. -/
@[simp] theorem adjointExpEquiv_apply (ε : ℝ) (i : Fin 5) (Y : SymmAlgebra) :
    adjointExpEquiv ε i Y = adjointExp ε (basis i) Y := by rfl

/-- Zero-parameter identity `adjointExpEquiv 0 i = LieEquiv.refl`. -/
@[simp] theorem adjointExpEquiv_zero (i : Fin 5) :
    adjointExpEquiv 0 i = LieEquiv.refl :=
  LieEquiv.ext fun Y ↦ adjointExp_zero (basis i) Y

/-- Inverse `(adjointExpEquiv ε i).symm = adjointExpEquiv (-ε) i`. -/
@[simp] theorem adjointExpEquiv_symm (ε : ℝ) (i : Fin 5) :
    (adjointExpEquiv ε i).symm = adjointExpEquiv (-ε) i :=
  LieEquiv.ext fun _ ↦ rfl

/-! ### 4. Equivalence under Adjoint Action & Scaling and Optimal System `(731)-(739)` -/

/-- Membership predicate generating the inner automorphism subgroup of `SymmAlgebra` from
`adjointExpEquiv ε i`. -/
inductive InnerAutMem : (SymmAlgebra ≃ₗ⁅ℝ⁆ SymmAlgebra) → Prop
  | refl : InnerAutMem LieEquiv.refl
  | adjoint (ε : ℝ) (i : Fin 5) : InnerAutMem (adjointExpEquiv ε i)
  | trans {φ₁ φ₂ : SymmAlgebra ≃ₗ⁅ℝ⁆ SymmAlgebra} :
      InnerAutMem φ₁ → InnerAutMem φ₂ → InnerAutMem (φ₁.trans φ₂)

/-- Inner automorphism subgroup of `SymmAlgebra` generated by `{adjointExpEquiv ε i}`. -/
def innerAutGroup : Set (SymmAlgebra ≃ₗ⁅ℝ⁆ SymmAlgebra) := {φ | InnerAutMem φ}

/-- Definitional equation for `innerAutGroup`. -/
theorem innerAutGroup_def : innerAutGroup = {φ | InnerAutMem φ} := by rfl

/-- Membership characterization for `innerAutGroup`. -/
@[simp] theorem mem_innerAutGroup_iff (φ : SymmAlgebra ≃ₗ⁅ℝ⁆ SymmAlgebra) :
    φ ∈ innerAutGroup ↔ InnerAutMem φ := Iff.rfl

/-- Every `adjointExpEquiv ε i` belongs to `innerAutGroup`. -/
theorem adjointExpEquiv_mem_innerAutGroup (ε : ℝ) (i : Fin 5) :
    adjointExpEquiv ε i ∈ innerAutGroup := InnerAutMem.adjoint ε i

/-- `innerAutGroup` satisfies `LieSubalgebra.IsAutSubgroup`. -/
theorem isAutSubgroup_innerAutGroup : LieSubalgebra.IsAutSubgroup innerAutGroup := by
  refine ⟨InnerAutMem.refl, fun φ hφ ↦ ?_, fun _ h₁ _ h₂ ↦ InnerAutMem.trans h₁ h₂⟩
  induction hφ with
  | refl => exact InnerAutMem.refl
  | adjoint ε i => rw [adjointExpEquiv_symm]; exact InnerAutMem.adjoint (-ε) i
  | @trans φ₁ φ₂ _ _ ih1 ih2 =>
    have hsymm : (φ₁.trans φ₂).symm = φ₂.symm.trans φ₁.symm := LieEquiv.ext fun _ ↦ rfl
    rw [hsymm]; exact InnerAutMem.trans ih2 ih1

/-- Conjugacy of Lie subalgebras under `innerAutGroup` is an equivalence relation. -/
theorem equivalence_areConjugateUnder_innerAutGroup :
    Equivalence (LieSubalgebra.AreConjugateUnder innerAutGroup) :=
  LieSubalgebra.equivalence_areConjugateUnder isAutSubgroup_innerAutGroup

/-- Equivalence relation generated by nonzero scaling and the adjoint action `adjointExp`. -/
inductive AdjointEquiv : SymmAlgebra → SymmAlgebra → Prop
  | refl (X : SymmAlgebra) : AdjointEquiv X X
  | scale {X : SymmAlgebra} {c : ℝ} (hc : c ≠ 0) : AdjointEquiv X (c • X)
  | adjoint {X : SymmAlgebra} (ε : ℝ) (i : Fin 5) : AdjointEquiv X (adjointExp ε (basis i) X)
  | trans {X Y Z : SymmAlgebra} : AdjointEquiv X Y → AdjointEquiv Y Z → AdjointEquiv X Z

/-- Symmetry of `AdjointEquiv`. -/
theorem AdjointEquiv.symm {X Y : SymmAlgebra} (h : AdjointEquiv X Y) : AdjointEquiv Y X := by
  induction h with
  | refl X => exact AdjointEquiv.refl X
  | @scale X c hc =>
    simpa [smul_smul, inv_mul_cancel₀ hc] using AdjointEquiv.scale (X := c • X) (inv_ne_zero hc)
  | @adjoint X ε i =>
    simpa [adjointExp_neg_adjointExp] using
      AdjointEquiv.adjoint (X := adjointExp ε (basis i) X) (-ε) i
  | trans _ _ hXY hYZ => exact AdjointEquiv.trans hYZ hXY

/-- `AdjointEquiv` is an equivalence relation on `SymmAlgebra`. -/
theorem adjointEquiv_equivalence : Equivalence AdjointEquiv :=
  ⟨AdjointEquiv.refl, AdjointEquiv.symm, AdjointEquiv.trans⟩

/-- Every `AdjointEquiv X Y` induces `innerAutGroup`-conjugacy of the corresponding
one-dimensional Lie subalgebras `LieAlgebra.oneDimSubalgebra ℝ X` and `… Y`. -/
theorem AdjointEquiv.areConjugateUnder {X Y : SymmAlgebra} (h : AdjointEquiv X Y) :
    LieSubalgebra.AreConjugateUnder innerAutGroup
      (LieAlgebra.oneDimSubalgebra ℝ X) (LieAlgebra.oneDimSubalgebra ℝ Y) := by
  induction h with
  | refl Z =>
    exact LieSubalgebra.AreConjugateUnder.refl isAutSubgroup_innerAutGroup.refl_mem _
  | @scale Z c hc =>
    by_cases hZ : Z = 0
    · subst hZ; rw [smul_zero]
      exact LieSubalgebra.AreConjugateUnder.refl isAutSubgroup_innerAutGroup.refl_mem _
    · refine ⟨LieEquiv.refl, isAutSubgroup_innerAutGroup.refl_mem, ?_⟩
      rw [LieAlgebra.map_oneDimSubalgebra]
      simpa using (LieAlgebra.oneDimSubalgebra_eq_iff hZ).mpr ⟨c, hc, rfl⟩
  | @adjoint Z ε i =>
    exact ⟨adjointExpEquiv ε i, adjointExpEquiv_mem_innerAutGroup ε i,
      LieAlgebra.map_oneDimSubalgebra ℝ (adjointExpEquiv ε i : SymmAlgebra →ₗ⁅ℝ⁆ SymmAlgebra) Z⟩
  | trans _ _ ih1 ih2 =>
    exact ih1.trans isAutSubgroup_innerAutGroup.2.2 ih2

private lemma innerAutMem_adjointEquiv {φ : SymmAlgebra ≃ₗ⁅ℝ⁆ SymmAlgebra}
    (hφ : φ ∈ innerAutGroup) (Z : SymmAlgebra) : AdjointEquiv Z (φ Z) := by
  induction hφ generalizing Z with
  | refl => exact AdjointEquiv.refl Z
  | adjoint ε i => exact AdjointEquiv.adjoint ε i
  | @trans φ₁ φ₂ _ _ ih1 ih2 => exact (ih1 Z).trans (ih2 (φ₁ Z))

/-- For nonzero `X : SymmAlgebra`, `AdjointEquiv X Y` is equivalent to `innerAutGroup`-conjugacy
of `LieAlgebra.oneDimSubalgebra ℝ X` and `LieAlgebra.oneDimSubalgebra ℝ Y`. -/
theorem areConjugateUnder_innerAutGroup_iff_adjointEquiv {X Y : SymmAlgebra} (hX : X ≠ 0) :
    LieSubalgebra.AreConjugateUnder innerAutGroup
      (LieAlgebra.oneDimSubalgebra ℝ X) (LieAlgebra.oneDimSubalgebra ℝ Y) ↔
      AdjointEquiv X Y := by
  refine ⟨?_, AdjointEquiv.areConjugateUnder⟩
  rintro ⟨φ, hφ, hmap⟩
  rw [LieAlgebra.map_oneDimSubalgebra] at hmap
  have hφX : φ X ≠ 0 := fun h0 ↦ hX (φ.injective (h0.trans (map_zero φ).symm))
  obtain ⟨c, hc, hY⟩ := (LieAlgebra.oneDimSubalgebra_eq_iff hφX).mp hmap
  rw [hY]
  exact (innerAutMem_adjointEquiv hφ X).trans (AdjointEquiv.scale hc)

/-- Optimal-system family `Y₁(s, λ) = λ X₄ + X₅ + s X₂` from `(731)` (`s = ±1`). -/
def optY1 (s lam : ℝ) : SymmAlgebra := lam • basis 3 + basis 4 + s • basis 1
/-- Optimal-system family `Y₂(λ) = X₅ + λ X₄` from `(731)`. -/
def optY2 (lam : ℝ) : SymmAlgebra := basis 4 + lam • basis 3
/-- Optimal-system family `Y₃(s, μ) = μ X₁ + X₄ + s X₂` from `(733)` (`s = ±1`). -/
def optY3 (s mu : ℝ) : SymmAlgebra := mu • basis 0 + basis 3 + s • basis 1
/-- Optimal-system family `Y₄(s) = X₄ + s X₁` from `(733)` (`s = ±1`). -/
def optY4 (s : ℝ) : SymmAlgebra := basis 3 + s • basis 0
/-- Optimal-system generator `Y₅ = X₄` from `(735)`. -/
def optY5 : SymmAlgebra := basis 3
/-- Optimal-system family `Y₆(s, μ) = μ X₁ + s X₂` from `(736)` (`s = ±1`). -/
def optY6 (s mu : ℝ) : SymmAlgebra := mu • basis 0 + s • basis 1
/-- Optimal-system family `Y₇(s, μ) = μ X₁ + s X₃` from `(737)` (`s = ±1`). -/
def optY7 (s mu : ℝ) : SymmAlgebra := mu • basis 0 + s • basis 2
/-- Optimal-system generator `Y₈ = X₁` from `(738)`. -/
def optY8 : SymmAlgebra := basis 0

/-- Definitional equation for `optY1`. -/
theorem optY1_def (s lam : ℝ) : optY1 s lam = lam • basis 3 + basis 4 + s • basis 1 := by rfl
/-- Definitional equation for `optY2`. -/
theorem optY2_def (lam : ℝ) : optY2 lam = basis 4 + lam • basis 3 := by rfl
/-- Definitional equation for `optY3`. -/
theorem optY3_def (s mu : ℝ) : optY3 s mu = mu • basis 0 + basis 3 + s • basis 1 := by rfl
/-- Definitional equation for `optY4`. -/
theorem optY4_def (s : ℝ) : optY4 s = basis 3 + s • basis 0 := by rfl
/-- Definitional equation for `optY5`. -/
theorem optY5_def : optY5 = basis 3 := by rfl
/-- Definitional equation for `optY6`. -/
theorem optY6_def (s mu : ℝ) : optY6 s mu = mu • basis 0 + s • basis 1 := by rfl
/-- Definitional equation for `optY7`. -/
theorem optY7_def (s mu : ℝ) : optY7 s mu = mu • basis 0 + s • basis 2 := by rfl
/-- Definitional equation for `optY8`. -/
theorem optY8_def : optY8 = basis 0 := by rfl

private lemma sign_div_abs {r : ℝ} (hr : r ≠ 0) :
    (r / |r| = 1 ∨ r / |r| = -1) ∧ Real.exp (-Real.log r) * r = r / |r| := by
  have hexp : Real.exp (-Real.log r) = |r|⁻¹ := by
    rw [← Real.log_abs r, Real.exp_neg, Real.exp_log (abs_pos.mpr hr)]
  refine ⟨?_, by rw [hexp, inv_mul_eq_div]⟩
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · right; rw [abs_of_neg hlt, div_neg, div_self (ne_of_lt hlt)]
  · exact False.elim (hr rfl)
  · left; rw [abs_of_pos hgt, div_self (ne_of_gt hgt)]

/-- Optimal system classification theorem (`(731)-(739)`): every nonzero element of `SymmAlgebra`
is `AdjointEquiv` to one of the 8 families `Y₁(±, λ)`, `Y₂(λ)`, `Y₃(±, μ)`, `Y₄(±)`, `Y₅`,
`Y₆(±, μ)`, `Y₇(±, μ)`, `Y₈`. -/
theorem optimal_system_adjointEquiv {X : SymmAlgebra} (hX : X ≠ 0) :
    (∃ s, (s = 1 ∨ s = -1) ∧ ∃ lam, AdjointEquiv X (optY1 s lam)) ∨
    (∃ lam, AdjointEquiv X (optY2 lam)) ∨
    (∃ s, (s = 1 ∨ s = -1) ∧ ∃ mu, AdjointEquiv X (optY3 s mu)) ∨
    (∃ s, (s = 1 ∨ s = -1) ∧ AdjointEquiv X (optY4 s)) ∨ AdjointEquiv X optY5 ∨
    (∃ s, (s = 1 ∨ s = -1) ∧ ∃ mu, AdjointEquiv X (optY6 s mu)) ∨
    (∃ s, (s = 1 ∨ s = -1) ∧ ∃ mu, AdjointEquiv X (optY7 s mu)) ∨
    AdjointEquiv X optY8 := by
  by_cases ha5 : X.coords 4 ≠ 0
  · let X1 := (X.coords 4)⁻¹ • X; let X2 := adjointExp (X1.coords 0) (basis 0) X1
    have h2 : AdjointEquiv X X2 :=
      (AdjointEquiv.scale (inv_ne_zero ha5)).trans (AdjointEquiv.adjoint _ 0)
    have h4 : X2.coords 4 = 1 := by simp [X2, X1, adjointExp_basis0, inv_mul_cancel₀ ha5]
    have h0 : X2.coords 0 = 0 := by simp [X2, X1, adjointExp_basis0, inv_mul_cancel₀ ha5]
    by_cases ha2 : X2.coords 1 ≠ 0
    · let ε := -Real.log |X2.coords 1|; rcases sign_div_abs ha2 with ⟨hs, hexp⟩
      left; refine ⟨X2.coords 1 / |X2.coords 1|, hs, X2.coords 3, ?_⟩
      convert (h2.trans (AdjointEquiv.adjoint (-X2.coords 2 / X2.coords 1) 3)).trans
        (AdjointEquiv.adjoint ε 4) using 1
      ext k; fin_cases k <;>
        simp [optY1_def, adjointExp_basis4, adjointExp_basis3, h0, h4, ε, hexp]
      field_simp [ha2]; ring
    · have h1 : X2.coords 1 = 0 := by push Not at ha2; exact ha2
      right; left; refine ⟨X2.coords 3, ?_⟩
      convert h2.trans (AdjointEquiv.adjoint (X2.coords 2) 2) using 1
      ext k; fin_cases k <;> simp [optY2_def, adjointExp_basis2, h0, h1, h4]
  · have ha5z : X.coords 4 = 0 := by push Not at ha5; exact ha5
    by_cases ha4 : X.coords 3 ≠ 0
    · let X1 := (X.coords 3)⁻¹ • X; let X2 := adjointExp (X1.coords 2) (basis 1) X1
      have h2 : AdjointEquiv X X2 :=
        (AdjointEquiv.scale (inv_ne_zero ha4)).trans (AdjointEquiv.adjoint _ 1)
      have h4 : X2.coords 4 = 0 := by simp [X2, X1, adjointExp_basis1, ha5z]
      have h3 : X2.coords 3 = 1 := by simp [X2, X1, adjointExp_basis1, inv_mul_cancel₀ ha4]
      have h2c : X2.coords 2 = 0 := by simp [X2, X1, adjointExp_basis1, inv_mul_cancel₀ ha4]
      by_cases ha2 : X2.coords 1 ≠ 0
      · let ε := -Real.log |X2.coords 1|; rcases sign_div_abs ha2 with ⟨hs, hexp⟩
        right; right; left; refine ⟨X2.coords 1 / |X2.coords 1|, hs, Real.exp ε * X2.coords 0, ?_⟩
        convert h2.trans (AdjointEquiv.adjoint ε 4) using 1
        ext k; fin_cases k <;> simp [optY3_def, adjointExp_basis4, h2c, h3, h4, ε, hexp]
      · have h1 : X2.coords 1 = 0 := by push Not at ha2; exact ha2
        by_cases ha1 : X2.coords 0 ≠ 0
        · let ε := -Real.log |X2.coords 0|; rcases sign_div_abs ha1 with ⟨hs, hexp⟩
          right; right; right; left; refine ⟨X2.coords 0 / |X2.coords 0|, hs, ?_⟩
          convert h2.trans (AdjointEquiv.adjoint ε 4) using 1
          ext k; fin_cases k <;> simp [optY4_def, adjointExp_basis4, h1, h2c, h3, h4, ε, hexp]
        · have h0 : X2.coords 0 = 0 := by push Not at ha1; exact ha1
          right; right; right; right; left; convert h2 using 1
          ext k; fin_cases k <;> simp [optY5_def, h0, h1, h2c, h3, h4]
    · have ha4z : X.coords 3 = 0 := by push Not at ha4; exact ha4
      by_cases ha2 : X.coords 1 ≠ 0
      · let X1 := adjointExp (-X.coords 2 / X.coords 1) (basis 3) X
        have h2 : AdjointEquiv X ((|X.coords 1|)⁻¹ • X1) := (AdjointEquiv.adjoint _ 3).trans
          (AdjointEquiv.scale (inv_ne_zero (abs_ne_zero.mpr ha2)))
        rcases sign_div_abs ha2 with ⟨hs, _⟩
        right; right; right; right; right; left
        refine ⟨X.coords 1 / |X.coords 1|, hs, X.coords 0 / |X.coords 1|, ?_⟩
        convert h2 using 1
        ext k; fin_cases k <;> simp [X1, optY6_def, adjointExp_basis3, ha4z, ha5z, div_eq_inv_mul]
        field_simp [ha2]; ring
      · have ha2z : X.coords 1 = 0 := by push Not at ha2; exact ha2
        by_cases ha3 : X.coords 2 ≠ 0
        · rcases sign_div_abs ha3 with ⟨hs, _⟩
          right; right; right; right; right; right; left
          refine ⟨X.coords 2 / |X.coords 2|, hs, X.coords 0 / |X.coords 2|, ?_⟩
          convert AdjointEquiv.scale (X := X) (inv_ne_zero (abs_ne_zero.mpr ha3)) using 1
          ext k; fin_cases k <;> simp [optY7_def, ha2z, ha4z, ha5z, div_eq_inv_mul]
        · have ha3z : X.coords 2 = 0 := by push Not at ha3; exact ha3
          have ha1 : X.coords 0 ≠ 0 := fun ha1z ↦ hX (by ext k; fin_cases k <;> assumption)
          right; right; right; right; right; right; right
          convert AdjointEquiv.scale (X := X) (inv_ne_zero ha1) using 1
          ext k; fin_cases k <;> simp [optY8_def, ha2z, ha3z, ha4z, ha5z, inv_mul_cancel₀ ha1]

/-- One-dimensional subalgebra optimal-system theorem (`(731)-(739)`): every one-dimensional
Lie subalgebra `H ∈ LieAlgebra.oneDimSubalgebras ℝ SymmAlgebra` is `innerAutGroup`-conjugate to
one of the eight families `LieAlgebra.oneDimSubalgebra ℝ (optYᵢ ...)`. -/
theorem optimal_subalgebras_innerAutGroup {H : LieSubalgebra ℝ SymmAlgebra}
    (hH : H ∈ LieAlgebra.oneDimSubalgebras ℝ SymmAlgebra) :
    (∃ s, (s = 1 ∨ s = -1) ∧ ∃ lam, LieSubalgebra.AreConjugateUnder innerAutGroup H
      (LieAlgebra.oneDimSubalgebra ℝ (optY1 s lam))) ∨
    (∃ lam, LieSubalgebra.AreConjugateUnder innerAutGroup H
      (LieAlgebra.oneDimSubalgebra ℝ (optY2 lam))) ∨
    (∃ s, (s = 1 ∨ s = -1) ∧ ∃ mu, LieSubalgebra.AreConjugateUnder innerAutGroup H
      (LieAlgebra.oneDimSubalgebra ℝ (optY3 s mu))) ∨
    (∃ s, (s = 1 ∨ s = -1) ∧ LieSubalgebra.AreConjugateUnder innerAutGroup H
      (LieAlgebra.oneDimSubalgebra ℝ (optY4 s))) ∨
    LieSubalgebra.AreConjugateUnder innerAutGroup H (LieAlgebra.oneDimSubalgebra ℝ optY5) ∨
    (∃ s, (s = 1 ∨ s = -1) ∧ ∃ mu, LieSubalgebra.AreConjugateUnder innerAutGroup H
      (LieAlgebra.oneDimSubalgebra ℝ (optY6 s mu))) ∨
    (∃ s, (s = 1 ∨ s = -1) ∧ ∃ mu, LieSubalgebra.AreConjugateUnder innerAutGroup H
      (LieAlgebra.oneDimSubalgebra ℝ (optY7 s mu))) ∨
    LieSubalgebra.AreConjugateUnder innerAutGroup H (LieAlgebra.oneDimSubalgebra ℝ optY8) := by
  obtain ⟨X, hX, rfl⟩ := (LieAlgebra.mem_oneDimSubalgebras_iff H).mp hH
  rcases optimal_system_adjointEquiv hX with
    ⟨s, hs, lam, h⟩ | ⟨lam, h⟩ | ⟨s, hs, mu, h⟩ | ⟨s, hs, h⟩ |
    h | ⟨s, hs, mu, h⟩ | ⟨s, hs, mu, h⟩ | h
  · exact Or.inl ⟨s, hs, lam, h.areConjugateUnder⟩
  · exact Or.inr (Or.inl ⟨lam, h.areConjugateUnder⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨s, hs, mu, h.areConjugateUnder⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hs, h.areConjugateUnder⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.areConjugateUnder))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hs, mu, h.areConjugateUnder⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨s, hs, mu, h.areConjugateUnder⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.areConjugateUnder))))))

/-! ### 5. Discrete Symmetry Automorphisms (`Basic.lean`) & Canonical Reduction -/

/-- Graph embedding `p = (y, t) ↦ (y, t, σ(y, t), u(y, t))` into `Fin 4 → ℝ`. -/
def graphPoint (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Fin 4 → ℝ := ![p.1, p.2, σ p, u p]
/-- Definitional equation for `graphPoint`. -/
theorem graphPoint_def (σ u : ℝ × ℝ → ℝ) :
    graphPoint σ u = fun p : ℝ × ℝ ↦ ![p.1, p.2, σ p, u p] := by rfl
/-- Pointwise evaluation of `graphPoint`. -/
@[simp] theorem graphPoint_apply (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    graphPoint σ u p = ![p.1, p.2, σ p, u p] := by rfl

/-- Coordinate reflection for the 1st discrete symmetry `(y, t, σ, u) ↦ (y, -t, -σ, -u)`. -/
def discCoordMap1 (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![x 0, -x 1, -x 2, -x 3]
/-- Coordinate reflection for the 2nd discrete symmetry `(y, t, σ, u) ↦ (-y, -t, σ, -u)`. -/
def discCoordMap2 (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![-x 0, -x 1, x 2, -x 3]
/-- Coordinate reflection for the 3rd discrete symmetry `(y, t, σ, u) ↦ (y, -t, σ, u)`. -/
def discCoordMap3 (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![x 0, -x 1, x 2, x 3]
/-- Coordinate reflection for the 4th discrete symmetry `(y, t, σ, u) ↦ (y, t, -σ, -u)`. -/
def discCoordMap4 (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![x 0, x 1, -x 2, -x 3]
/-- Evaluation of `discCoordMap1`. -/
@[simp] theorem discCoordMap1_apply (x : Fin 4 → ℝ) :
    discCoordMap1 x = ![x 0, -x 1, -x 2, -x 3] := by rfl
/-- Evaluation of `discCoordMap2`. -/
@[simp] theorem discCoordMap2_apply (x : Fin 4 → ℝ) :
    discCoordMap2 x = ![-x 0, -x 1, x 2, -x 3] := by rfl
/-- Evaluation of `discCoordMap3`. -/
@[simp] theorem discCoordMap3_apply (x : Fin 4 → ℝ) :
    discCoordMap3 x = ![x 0, -x 1, x 2, x 3] := by rfl
/-- Evaluation of `discCoordMap4`. -/
@[simp] theorem discCoordMap4_apply (x : Fin 4 → ℝ) :
    discCoordMap4 x = ![x 0, x 1, -x 2, -x 3] := by rfl

/-- Correspondence between `discCoordMap1` and `Basic.lean`'s `discSymm1` solution transform. -/
theorem discCoordMap1_graph_and_sol {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ}
    (hsol : IsConstitutiveSolOn δ β n Ω σ u) :
    IsConstitutiveSolOn δ β n (discSymm1Domain Ω) (discSymm1Sigma σ) (discSymm1U u) ∧
      (∀ p : ℝ × ℝ, discCoordMap1 (graphPoint σ u (p.1, -p.2)) =
        graphPoint (discSymm1Sigma σ) (discSymm1U u) p) ∧
      discSymm1Domain Ω = {p : ℝ × ℝ | (p.1, -p.2) ∈ Ω} :=
  ⟨isConstitutiveSolOn_discSymm1 hsol, fun _ ↦ by ext i; fin_cases i <;> simp,
    by ext p; simp [Set.mem_ofPred_eq]⟩

/-- Correspondence between `discCoordMap2` and `Basic.lean`'s `discSymm2` solution transform. -/
theorem discCoordMap2_graph_and_sol {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ}
    (hsol : IsConstitutiveSolOn δ β n Ω σ u) :
    IsConstitutiveSolOn δ β n (discSymm2Domain Ω) (discSymm2Sigma σ) (discSymm2U u) ∧
      (∀ p : ℝ × ℝ, discCoordMap2 (graphPoint σ u (-p.1, -p.2)) =
        graphPoint (discSymm2Sigma σ) (discSymm2U u) p) ∧
      discSymm2Domain Ω = {p : ℝ × ℝ | (-p.1, -p.2) ∈ Ω} :=
  ⟨isConstitutiveSolOn_discSymm2 hsol, fun _ ↦ by ext i; fin_cases i <;> simp,
    by ext p; simp [Set.mem_ofPred_eq]⟩

/-- Correspondence between `discCoordMap3` and `Basic.lean`'s `discSymm3` solution transform. -/
theorem discCoordMap3_graph_and_sol {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ}
    (hsol : IsConstitutiveSolOn δ β n Ω σ u) :
    IsConstitutiveSolOn δ β n (discSymm1Domain Ω) (discSymm3Sigma σ) (discSymm3U u) ∧
      ∀ p : ℝ × ℝ, discCoordMap3 (graphPoint σ u (p.1, -p.2)) =
        graphPoint (discSymm3Sigma σ) (discSymm3U u) p :=
  ⟨isConstitutiveSolOn_discSymm3 hsol, fun _ ↦ by ext i; fin_cases i <;> simp⟩

/-- Correspondence between `discCoordMap4` and `Basic.lean`'s `discSymm4` solution transform. -/
theorem discCoordMap4_graph_and_sol {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ}
    (hsol : IsConstitutiveSolOn δ β n Ω σ u) :
    IsConstitutiveSolOn δ β n Ω (discSymm4Sigma σ) (discSymm4U u) ∧
      ∀ p : ℝ × ℝ, discCoordMap4 (graphPoint σ u p) =
        graphPoint (discSymm4Sigma σ) (discSymm4U u) p :=
  ⟨isConstitutiveSolOn_discSymm4 hsol, fun _ ↦ by ext i; fin_cases i <;> simp⟩

private def mkSignAut (s0 s1 s2 s3 : ℝ)
    (hs0 : s0 ^ 2 = 1) (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) (hs3 : s3 ^ 2 = 1)
    (h13 : s1 * s3 = s2) : SymmAlgebra ≃ₗ⁅ℝ⁆ SymmAlgebra :=
  have hinv : ∀ X : SymmAlgebra,
      (⟨![s0 * (s0 * X.coords 0), s1 * (s1 * X.coords 1), s2 * (s2 * X.coords 2),
        s3 * (s3 * X.coords 3), X.coords 4]⟩ : SymmAlgebra) = X := fun X ↦ by
    ext k; fin_cases k
    · simp; linear_combination X.coords 0 * hs0
    · simp; linear_combination X.coords 1 * hs1
    · simp; linear_combination X.coords 2 * hs2
    · simp; linear_combination X.coords 3 * hs3
    · rfl
  { toFun := fun X ↦
      ⟨![s0 * X.coords 0, s1 * X.coords 1, s2 * X.coords 2, s3 * X.coords 3, X.coords 4]⟩
    invFun := fun X ↦
      ⟨![s0 * X.coords 0, s1 * X.coords 1, s2 * X.coords 2, s3 * X.coords 3, X.coords 4]⟩
    left_inv := hinv
    right_inv := hinv
    map_add' := fun _ _ ↦ by ext k; fin_cases k <;> simp <;> ring
    map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> simp <;> ring
    map_lie' := fun {A B} ↦ by
      ext k; fin_cases k
      · simp; ring
      · simp; ring
      · simp; linear_combination -(A.coords 1 * B.coords 3 - A.coords 3 * B.coords 1) * h13
      · simp
      · simp }

private lemma coords_mkSignAut (s0 s1 s2 s3 : ℝ)
    (hs0 : s0 ^ 2 = 1) (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) (hs3 : s3 ^ 2 = 1)
    (h13 : s1 * s3 = s2) (X : SymmAlgebra) :
    (mkSignAut s0 s1 s2 s3 hs0 hs1 hs2 hs3 h13 X).coords =
      ![s0 * X.coords 0, s1 * X.coords 1, s2 * X.coords 2, s3 * X.coords 3, X.coords 4] := rfl

/-- Lie algebra automorphism induced by `(y, t, σ, u) ↦ (y, -t, -σ, -u)`. -/
def discSymmAut1 : SymmAlgebra ≃ₗ⁅ℝ⁆ SymmAlgebra :=
  mkSignAut 1 (-1) (-1) 1 (by ring) (by ring) (by ring) (by ring) (by ring)
/-- Lie algebra automorphism induced by `(y, t, σ, u) ↦ (-y, -t, σ, -u)`. -/
def discSymmAut2 : SymmAlgebra ≃ₗ⁅ℝ⁆ SymmAlgebra :=
  mkSignAut (-1) (-1) (-1) 1 (by ring) (by ring) (by ring) (by ring) (by ring)
/-- Lie algebra automorphism induced by `(y, t, σ, u) ↦ (y, -t, σ, u)`. -/
def discSymmAut3 : SymmAlgebra ≃ₗ⁅ℝ⁆ SymmAlgebra :=
  mkSignAut 1 (-1) 1 (-1) (by ring) (by ring) (by ring) (by ring) (by ring)
/-- Lie algebra automorphism induced by `(y, t, σ, u) ↦ (y, t, -σ, -u)`. -/
def discSymmAut4 : SymmAlgebra ≃ₗ⁅ℝ⁆ SymmAlgebra :=
  mkSignAut 1 1 (-1) (-1) (by ring) (by ring) (by ring) (by ring) (by ring)

/-- Coordinate evaluation of `discSymmAut1`. -/
@[simp] theorem coords_discSymmAut1 (X : SymmAlgebra) :
    (discSymmAut1 X).coords =
      ![X.coords 0, -X.coords 1, -X.coords 2, X.coords 3, X.coords 4] := by
  rw [discSymmAut1, coords_mkSignAut]; ext k; fin_cases k <;> simp

/-- Coordinate evaluation of `discSymmAut2`. -/
@[simp] theorem coords_discSymmAut2 (X : SymmAlgebra) :
    (discSymmAut2 X).coords =
      ![-X.coords 0, -X.coords 1, -X.coords 2, X.coords 3, X.coords 4] := by
  rw [discSymmAut2, coords_mkSignAut]; ext k; fin_cases k <;> simp

/-- Coordinate evaluation of `discSymmAut3`. -/
@[simp] theorem coords_discSymmAut3 (X : SymmAlgebra) :
    (discSymmAut3 X).coords =
      ![X.coords 0, -X.coords 1, X.coords 2, -X.coords 3, X.coords 4] := by
  rw [discSymmAut3, coords_mkSignAut]; ext k; fin_cases k <;> simp

/-- Coordinate evaluation of `discSymmAut4`. -/
@[simp] theorem coords_discSymmAut4 (X : SymmAlgebra) :
    (discSymmAut4 X).coords =
      ![X.coords 0, X.coords 1, -X.coords 2, -X.coords 3, X.coords 4] := by
  rw [discSymmAut4, coords_mkSignAut]; ext k; fin_cases k <;> simp

/-- Involution identity `discSymmAut1.symm = discSymmAut1`. -/
@[simp] theorem discSymmAut1_symm : discSymmAut1.symm = discSymmAut1 :=
  LieEquiv.ext fun _ ↦ rfl

/-- Involution identity `discSymmAut2.symm = discSymmAut2`. -/
@[simp] theorem discSymmAut2_symm : discSymmAut2.symm = discSymmAut2 :=
  LieEquiv.ext fun _ ↦ rfl

/-- Involution identity `discSymmAut3.symm = discSymmAut3`. -/
@[simp] theorem discSymmAut3_symm : discSymmAut3.symm = discSymmAut3 :=
  LieEquiv.ext fun _ ↦ rfl

/-- Involution identity `discSymmAut4.symm = discSymmAut4`. -/
@[simp] theorem discSymmAut4_symm : discSymmAut4.symm = discSymmAut4 :=
  LieEquiv.ext fun _ ↦ rfl

private lemma pullback_discCLE (f : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (hf_add : ∀ x y, f (x + y) = f x + f y) (hf_smul : ∀ (c : ℝ) x, f (c • x) = c • f x)
    (hf_inv : ∀ x, f (f x) = x) (V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ) :
    VectorField.pullback ℝ f V x = f (V (f x)) := by
  let e : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := f, invFun := f, left_inv := hf_inv, right_inv := hf_inv,
      map_add' := hf_add, map_smul' := hf_smul }
  let E := e.toContinuousLinearEquiv
  have hfderiv : (E : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) = fderiv ℝ f x := by
    rw [show f = fun y ↦ (E : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) y from rfl,
      ContinuousLinearMap.fderiv]
  simpa [E, e] using VectorField.pullback_eq_of_fderiv_eq (𝕜 := ℝ) (M := E) hfderiv V

private lemma pullback_discCoord_check (f : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (hf_add : ∀ x y, f (x + y) = f x + f y) (hf_smul : ∀ (c : ℝ) x, f (c • x) = c • f x)
    (hf_inv : ∀ x, f (f x) = x) (X Y : SymmAlgebra)
    (h : ∀ x (i : Fin 4), toPointField Y x i = f (toPointField X (f x)) i) :
    toPointField Y = VectorField.pullback ℝ f (toPointField X) := by
  ext x i; rw [pullback_discCLE f hf_add hf_smul hf_inv]; exact h x i

/-- Pullback compatibility of `discSymmAut1` with `VectorField.pullback ℝ discCoordMap1`. -/
theorem toPointField_discSymmAut1 (X : SymmAlgebra) :
    toPointField (discSymmAut1 X) = VectorField.pullback ℝ discCoordMap1 (toPointField X) :=
  pullback_discCoord_check _ (fun _ _ ↦ by ext j; fin_cases j <;> simp <;> ring)
    (fun _ _ ↦ by ext j; fin_cases j <;> simp) (fun _ ↦ by ext j; fin_cases j <;> simp) _ _
    fun _ i ↦ by fin_cases i <;> simp [Fin.sum_univ_five] <;> ring

/-- Pullback compatibility of `discSymmAut2` with `VectorField.pullback ℝ discCoordMap2`. -/
theorem toPointField_discSymmAut2 (X : SymmAlgebra) :
    toPointField (discSymmAut2 X) = VectorField.pullback ℝ discCoordMap2 (toPointField X) :=
  pullback_discCoord_check _ (fun _ _ ↦ by ext j; fin_cases j <;> simp <;> ring)
    (fun _ _ ↦ by ext j; fin_cases j <;> simp) (fun _ ↦ by ext j; fin_cases j <;> simp) _ _
    fun _ i ↦ by fin_cases i <;> simp [Fin.sum_univ_five] <;> ring

/-- Pullback compatibility of `discSymmAut3` with `VectorField.pullback ℝ discCoordMap3`. -/
theorem toPointField_discSymmAut3 (X : SymmAlgebra) :
    toPointField (discSymmAut3 X) = VectorField.pullback ℝ discCoordMap3 (toPointField X) :=
  pullback_discCoord_check _ (fun _ _ ↦ by ext j; fin_cases j <;> simp [add_comm])
    (fun _ _ ↦ by ext j; fin_cases j <;> simp) (fun _ ↦ by ext j; fin_cases j <;> simp) _ _
    fun _ i ↦ by fin_cases i <;> simp [Fin.sum_univ_five, add_comm]

/-- Pullback compatibility of `discSymmAut4` with `VectorField.pullback ℝ discCoordMap4`. -/
theorem toPointField_discSymmAut4 (X : SymmAlgebra) :
    toPointField (discSymmAut4 X) = VectorField.pullback ℝ discCoordMap4 (toPointField X) :=
  pullback_discCoord_check _ (fun _ _ ↦ by ext j; fin_cases j <;> simp <;> ring)
    (fun _ _ ↦ by ext j; fin_cases j <;> simp) (fun _ ↦ by ext j; fin_cases j <;> simp) _ _
    fun _ i ↦ by fin_cases i <;> simp [Fin.sum_univ_five, add_comm, add_assoc]

/-- Membership predicate generating the full symmetry automorphism subgroup of `SymmAlgebra`
from `innerAutGroup` and the four discrete automorphisms `discSymmAut1`–`4`. -/
inductive FullAutMem : (SymmAlgebra ≃ₗ⁅ℝ⁆ SymmAlgebra) → Prop
  | of_inner {φ : SymmAlgebra ≃ₗ⁅ℝ⁆ SymmAlgebra} : φ ∈ innerAutGroup → FullAutMem φ
  | disc1 : FullAutMem discSymmAut1
  | disc2 : FullAutMem discSymmAut2
  | disc3 : FullAutMem discSymmAut3
  | disc4 : FullAutMem discSymmAut4
  | trans {φ₁ φ₂ : SymmAlgebra ≃ₗ⁅ℝ⁆ SymmAlgebra} :
      FullAutMem φ₁ → FullAutMem φ₂ → FullAutMem (φ₁.trans φ₂)

/-- Automorphism subgroup of `SymmAlgebra` generated by inner automorphisms `adjointExpEquiv ε i`
together with the discrete reflection automorphisms `discSymmAut1`–`4`. -/
def fullAutGroup : Set (SymmAlgebra ≃ₗ⁅ℝ⁆ SymmAlgebra) := {φ | FullAutMem φ}

/-- Definitional equation for `fullAutGroup`. -/
theorem fullAutGroup_def : fullAutGroup = {φ | FullAutMem φ} := by rfl

/-- Membership characterization for `fullAutGroup`. -/
@[simp] theorem mem_fullAutGroup_iff (φ : SymmAlgebra ≃ₗ⁅ℝ⁆ SymmAlgebra) :
    φ ∈ fullAutGroup ↔ FullAutMem φ := Iff.rfl

/-- `innerAutGroup` is contained in `fullAutGroup`. -/
theorem innerAutGroup_subset_fullAutGroup : innerAutGroup ⊆ fullAutGroup :=
  fun _ h ↦ FullAutMem.of_inner h

/-- `fullAutGroup` satisfies `LieSubalgebra.IsAutSubgroup`. -/
theorem isAutSubgroup_fullAutGroup : LieSubalgebra.IsAutSubgroup fullAutGroup := by
  refine ⟨FullAutMem.of_inner isAutSubgroup_innerAutGroup.refl_mem, fun φ hφ ↦ ?_,
    fun _ h₁ _ h₂ ↦ FullAutMem.trans h₁ h₂⟩
  induction hφ with
  | of_inner h => exact FullAutMem.of_inner (isAutSubgroup_innerAutGroup.symm_mem h)
  | disc1 => rw [discSymmAut1_symm]; exact FullAutMem.disc1
  | disc2 => rw [discSymmAut2_symm]; exact FullAutMem.disc2
  | disc3 => rw [discSymmAut3_symm]; exact FullAutMem.disc3
  | disc4 => rw [discSymmAut4_symm]; exact FullAutMem.disc4
  | @trans φ₁ φ₂ _ _ ih1 ih2 =>
    have hsymm : (φ₁.trans φ₂).symm = φ₂.symm.trans φ₁.symm := LieEquiv.ext fun _ ↦ rfl
    rw [hsymm]; exact FullAutMem.trans ih2 ih1

/-- Conjugacy of Lie subalgebras under `fullAutGroup` is an equivalence relation. -/
theorem equivalence_areConjugateUnder_fullAutGroup :
    Equivalence (LieSubalgebra.AreConjugateUnder fullAutGroup) :=
  LieSubalgebra.equivalence_areConjugateUnder isAutSubgroup_fullAutGroup

/-- Equivalence relation generated by `AdjointEquiv` and `discSymmAut1`–`discSymmAut4`. -/
inductive DiscreteAdjointEquiv : SymmAlgebra → SymmAlgebra → Prop
  | of_adjoint {X Y : SymmAlgebra} : AdjointEquiv X Y → DiscreteAdjointEquiv X Y
  | disc1 (X : SymmAlgebra) : DiscreteAdjointEquiv X (discSymmAut1 X)
  | disc2 (X : SymmAlgebra) : DiscreteAdjointEquiv X (discSymmAut2 X)
  | disc3 (X : SymmAlgebra) : DiscreteAdjointEquiv X (discSymmAut3 X)
  | disc4 (X : SymmAlgebra) : DiscreteAdjointEquiv X (discSymmAut4 X)
  | trans {X Y Z : SymmAlgebra} :
      DiscreteAdjointEquiv X Y → DiscreteAdjointEquiv Y Z → DiscreteAdjointEquiv X Z

/-- Symmetry of `DiscreteAdjointEquiv`. -/
theorem DiscreteAdjointEquiv.symm {X Y : SymmAlgebra} (h : DiscreteAdjointEquiv X Y) :
    DiscreteAdjointEquiv Y X := by
  induction h with
  | of_adjoint hA => exact DiscreteAdjointEquiv.of_adjoint hA.symm
  | disc1 X =>
    simpa [show discSymmAut1 (discSymmAut1 X) = X by ext k; fin_cases k <;> simp] using
      DiscreteAdjointEquiv.disc1 (discSymmAut1 X)
  | disc2 X =>
    simpa [show discSymmAut2 (discSymmAut2 X) = X by ext k; fin_cases k <;> simp] using
      DiscreteAdjointEquiv.disc2 (discSymmAut2 X)
  | disc3 X =>
    simpa [show discSymmAut3 (discSymmAut3 X) = X by ext k; fin_cases k <;> simp] using
      DiscreteAdjointEquiv.disc3 (discSymmAut3 X)
  | disc4 X =>
    simpa [show discSymmAut4 (discSymmAut4 X) = X by ext k; fin_cases k <;> simp] using
      DiscreteAdjointEquiv.disc4 (discSymmAut4 X)
  | trans _ _ hXY hYZ => exact DiscreteAdjointEquiv.trans hYZ hXY

/-- `DiscreteAdjointEquiv` is an equivalence relation on `SymmAlgebra`. -/
theorem discreteAdjointEquiv_equivalence : Equivalence DiscreteAdjointEquiv :=
  ⟨fun X ↦ DiscreteAdjointEquiv.of_adjoint (AdjointEquiv.refl X),
    DiscreteAdjointEquiv.symm, DiscreteAdjointEquiv.trans⟩

/-- Every `DiscreteAdjointEquiv X Y` induces `fullAutGroup`-conjugacy of the corresponding
one-dimensional Lie subalgebras `LieAlgebra.oneDimSubalgebra ℝ X` and `… Y`. -/
theorem DiscreteAdjointEquiv.areConjugateUnder {X Y : SymmAlgebra}
    (h : DiscreteAdjointEquiv X Y) :
    LieSubalgebra.AreConjugateUnder fullAutGroup
      (LieAlgebra.oneDimSubalgebra ℝ X) (LieAlgebra.oneDimSubalgebra ℝ Y) := by
  induction h with
  | of_adjoint hA =>
    exact LieSubalgebra.areConjugateUnder_mono innerAutGroup_subset_fullAutGroup
      hA.areConjugateUnder
  | disc1 Z => exact ⟨discSymmAut1, FullAutMem.disc1, LieAlgebra.map_oneDimSubalgebra ℝ _ Z⟩
  | disc2 Z => exact ⟨discSymmAut2, FullAutMem.disc2, LieAlgebra.map_oneDimSubalgebra ℝ _ Z⟩
  | disc3 Z => exact ⟨discSymmAut3, FullAutMem.disc3, LieAlgebra.map_oneDimSubalgebra ℝ _ Z⟩
  | disc4 Z => exact ⟨discSymmAut4, FullAutMem.disc4, LieAlgebra.map_oneDimSubalgebra ℝ _ Z⟩
  | trans _ _ ih1 ih2 => exact ih1.trans isAutSubgroup_fullAutGroup.2.2 ih2

private lemma fullAutMem_discreteAdjointEquiv {φ : SymmAlgebra ≃ₗ⁅ℝ⁆ SymmAlgebra}
    (hφ : φ ∈ fullAutGroup) (Z : SymmAlgebra) : DiscreteAdjointEquiv Z (φ Z) := by
  induction hφ generalizing Z with
  | of_inner h => exact DiscreteAdjointEquiv.of_adjoint (innerAutMem_adjointEquiv h Z)
  | disc1 => exact DiscreteAdjointEquiv.disc1 Z
  | disc2 => exact DiscreteAdjointEquiv.disc2 Z
  | disc3 => exact DiscreteAdjointEquiv.disc3 Z
  | disc4 => exact DiscreteAdjointEquiv.disc4 Z
  | @trans φ₁ φ₂ _ _ ih1 ih2 => exact (ih1 Z).trans (ih2 (φ₁ Z))

/-- For nonzero `X : SymmAlgebra`, `DiscreteAdjointEquiv X Y` is equivalent to
`fullAutGroup`-conjugacy of `LieAlgebra.oneDimSubalgebra ℝ X` and
`LieAlgebra.oneDimSubalgebra ℝ Y`. -/
theorem areConjugateUnder_fullAutGroup_iff_discreteAdjointEquiv {X Y : SymmAlgebra}
    (hX : X ≠ 0) :
    LieSubalgebra.AreConjugateUnder fullAutGroup
      (LieAlgebra.oneDimSubalgebra ℝ X) (LieAlgebra.oneDimSubalgebra ℝ Y) ↔
      DiscreteAdjointEquiv X Y := by
  refine ⟨?_, DiscreteAdjointEquiv.areConjugateUnder⟩
  rintro ⟨φ, hφ, hmap⟩
  rw [LieAlgebra.map_oneDimSubalgebra] at hmap
  have hφX : φ X ≠ 0 := fun h0 ↦ hX (φ.injective (h0.trans (map_zero φ).symm))
  obtain ⟨c, hc, hY⟩ := (LieAlgebra.oneDimSubalgebra_eq_iff hφX).mp hmap
  rw [hY]
  exact (fullAutMem_discreteAdjointEquiv hφ X).trans
    (DiscreteAdjointEquiv.of_adjoint (AdjointEquiv.scale hc))

/-- Canonical optimal-system generator `Y₁ = ∂_t + λ t ∂_u + y ∂_y + t ∂_t + u ∂_u` in `(755)`. -/
def canonY1 (lam : ℝ) : SymmAlgebra := optY1 1 lam
/-- Canonical optimal-system generator `Y₂ = y ∂_y + t ∂_t + u ∂_u + λ t ∂_u` in `(761)`. -/
def canonY2 (lam : ℝ) : SymmAlgebra := optY2 lam
/-- Canonical optimal-system generator `Y₃ = μ ∂_y + ∂_t + t ∂_u` in `(765)`. -/
def canonY3 (mu : ℝ) : SymmAlgebra := optY3 1 mu
/-- Canonical optimal-system generator `Y₄ = ∂_y + t ∂_u` in `(769)`. -/
def canonY4 : SymmAlgebra := optY4 1
/-- Canonical optimal-system generator `Y₅ = t ∂_u` in `(771)`. -/
def canonY5 : SymmAlgebra := optY5
/-- Canonical optimal-system generator `Y₆ = μ ∂_y + ∂_t` in `(773)`. -/
def canonY6 (mu : ℝ) : SymmAlgebra := optY6 1 mu
/-- Canonical optimal-system generator `Y₇ = μ ∂_y + ∂_u` in `(775)`. -/
def canonY7 (mu : ℝ) : SymmAlgebra := optY7 1 mu
/-- Canonical optimal-system generator `Y₈ = ∂_y` in `(777)`. -/
def canonY8 : SymmAlgebra := optY8
/-- Definitional equation for `canonY1`. -/
theorem canonY1_def (lam : ℝ) : canonY1 lam = optY1 1 lam := by rfl
/-- Definitional equation for `canonY2`. -/
theorem canonY2_def (lam : ℝ) : canonY2 lam = optY2 lam := by rfl
/-- Definitional equation for `canonY3`. -/
theorem canonY3_def (mu : ℝ) : canonY3 mu = optY3 1 mu := by rfl
/-- Definitional equation for `canonY4`. -/
theorem canonY4_def : canonY4 = optY4 1 := by rfl
/-- Definitional equation for `canonY5`. -/
theorem canonY5_def : canonY5 = optY5 := by rfl
/-- Definitional equation for `canonY6`. -/
theorem canonY6_def (mu : ℝ) : canonY6 mu = optY6 1 mu := by rfl
/-- Definitional equation for `canonY7`. -/
theorem canonY7_def (mu : ℝ) : canonY7 mu = optY7 1 mu := by rfl
/-- Definitional equation for `canonY8`. -/
theorem canonY8_def : canonY8 = optY8 := by rfl

/-- Canonical optimal system theorem (`(755)-(777)`): under `AdjointEquiv` together with the
four discrete symmetry automorphisms, every nonzero `X : SymmAlgebra` reduces to one of the eight
canonical generators `Y₁..Y₈`. -/
theorem optimal_system_canonical {X : SymmAlgebra} (hX : X ≠ 0) :
    (∃ lam, DiscreteAdjointEquiv X (canonY1 lam)) ∨
    (∃ lam, DiscreteAdjointEquiv X (canonY2 lam)) ∨
    (∃ mu, DiscreteAdjointEquiv X (canonY3 mu)) ∨
    DiscreteAdjointEquiv X canonY4 ∨ DiscreteAdjointEquiv X canonY5 ∨
    (∃ mu, DiscreteAdjointEquiv X (canonY6 mu)) ∨
    (∃ mu, DiscreteAdjointEquiv X (canonY7 mu)) ∨
    DiscreteAdjointEquiv X canonY8 := by
  have h1 (lam : ℝ) : discSymmAut1 (optY1 (-1) lam) = canonY1 lam := by
    ext k; fin_cases k <;> simp [optY1_def, canonY1_def]
  have h3 (mu : ℝ) : discSymmAut1 (optY3 (-1) mu) = canonY3 mu := by
    ext k; fin_cases k <;> simp [optY3_def, canonY3_def]
  have h4 : discSymmAut2 (optY4 (-1)) = canonY4 := by
    ext k; fin_cases k <;> simp [optY4_def, canonY4_def]
  have h6 (mu : ℝ) : discSymmAut3 (optY6 (-1) mu) = canonY6 mu := by
    ext k; fin_cases k <;> simp [optY6_def, canonY6_def]
  have h7 (mu : ℝ) : discSymmAut4 (optY7 (-1) mu) = canonY7 mu := by
    ext k; fin_cases k <;> simp [optY7_def, canonY7_def]
  rcases optimal_system_adjointEquiv hX with
    ⟨s, rfl | rfl, lam, h⟩ | ⟨lam, h⟩ | ⟨s, rfl | rfl, mu, h⟩ | ⟨s, rfl | rfl, h⟩ |
    h | ⟨s, rfl | rfl, mu, h⟩ | ⟨s, rfl | rfl, mu, h⟩ | h
  · exact Or.inl ⟨lam, DiscreteAdjointEquiv.of_adjoint h⟩
  · exact Or.inl ⟨lam, (DiscreteAdjointEquiv.of_adjoint h).trans
      (by simpa [h1] using DiscreteAdjointEquiv.disc1 (optY1 (-1) lam))⟩
  · exact Or.inr (Or.inl ⟨lam, DiscreteAdjointEquiv.of_adjoint h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨mu, DiscreteAdjointEquiv.of_adjoint h⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨mu, (DiscreteAdjointEquiv.of_adjoint h).trans
      (by simpa [h3] using DiscreteAdjointEquiv.disc1 (optY3 (-1) mu))⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (DiscreteAdjointEquiv.of_adjoint h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ((DiscreteAdjointEquiv.of_adjoint h).trans
      (by simpa [h4] using DiscreteAdjointEquiv.disc2 (optY4 (-1)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (DiscreteAdjointEquiv.of_adjoint h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨mu, DiscreteAdjointEquiv.of_adjoint h⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mu,
      (DiscreteAdjointEquiv.of_adjoint h).trans
        (by simpa [h6] using DiscreteAdjointEquiv.disc3 (optY6 (-1) mu))⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨mu, DiscreteAdjointEquiv.of_adjoint h⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mu,
      (DiscreteAdjointEquiv.of_adjoint h).trans
        (by simpa [h7] using DiscreteAdjointEquiv.disc4 (optY7 (-1) mu))⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (DiscreteAdjointEquiv.of_adjoint h)))))))

/-- Canonical one-dimensional subalgebra optimal-system theorem (`(755)-(777)`): every
one-dimensional Lie subalgebra `H ∈ LieAlgebra.oneDimSubalgebras ℝ SymmAlgebra` is
`fullAutGroup`-conjugate to one of the eight canonical subalgebras
`LieAlgebra.oneDimSubalgebra ℝ (canonYᵢ ...)`. -/
theorem optimal_subalgebras_fullAutGroup {H : LieSubalgebra ℝ SymmAlgebra}
    (hH : H ∈ LieAlgebra.oneDimSubalgebras ℝ SymmAlgebra) :
    (∃ lam, LieSubalgebra.AreConjugateUnder fullAutGroup H
      (LieAlgebra.oneDimSubalgebra ℝ (canonY1 lam))) ∨
    (∃ lam, LieSubalgebra.AreConjugateUnder fullAutGroup H
      (LieAlgebra.oneDimSubalgebra ℝ (canonY2 lam))) ∨
    (∃ mu, LieSubalgebra.AreConjugateUnder fullAutGroup H
      (LieAlgebra.oneDimSubalgebra ℝ (canonY3 mu))) ∨
    LieSubalgebra.AreConjugateUnder fullAutGroup H (LieAlgebra.oneDimSubalgebra ℝ canonY4) ∨
    LieSubalgebra.AreConjugateUnder fullAutGroup H (LieAlgebra.oneDimSubalgebra ℝ canonY5) ∨
    (∃ mu, LieSubalgebra.AreConjugateUnder fullAutGroup H
      (LieAlgebra.oneDimSubalgebra ℝ (canonY6 mu))) ∨
    (∃ mu, LieSubalgebra.AreConjugateUnder fullAutGroup H
      (LieAlgebra.oneDimSubalgebra ℝ (canonY7 mu))) ∨
    LieSubalgebra.AreConjugateUnder fullAutGroup H (LieAlgebra.oneDimSubalgebra ℝ canonY8) := by
  obtain ⟨X, hX, rfl⟩ := (LieAlgebra.mem_oneDimSubalgebras_iff H).mp hH
  rcases optimal_system_canonical hX with
    ⟨lam, h⟩ | ⟨lam, h⟩ | ⟨mu, h⟩ | h | h | ⟨mu, h⟩ | ⟨mu, h⟩ | h
  · exact Or.inl ⟨lam, h.areConjugateUnder⟩
  · exact Or.inr (Or.inl ⟨lam, h.areConjugateUnder⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨mu, h.areConjugateUnder⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h.areConjugateUnder)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.areConjugateUnder))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mu, h.areConjugateUnder⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨mu, h.areConjugateUnder⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.areConjugateUnder))))))

/-- Explicit vector-field evaluation of the canonical generators `(755)-(777)` on
`x = (y, t, σ, u)`. -/
theorem toPointField_canon_eq (lam mu : ℝ) (x : Fin 4 → ℝ) :
    toPointField (canonY1 lam) x = ![x 0, x 1 + 1, 0, lam * x 1 + x 3] ∧
    toPointField (canonY2 lam) x = ![x 0, x 1, 0, x 3 + lam * x 1] ∧
    toPointField (canonY3 mu) x = ![mu, 1, 0, x 1] ∧
    toPointField canonY4 x = ![1, 0, 0, x 1] ∧
    toPointField canonY5 x = ![0, 0, 0, x 1] ∧
    toPointField (canonY6 mu) x = ![mu, 1, 0, 0] ∧
    toPointField (canonY7 mu) x = ![mu, 0, 0, 1] ∧
    toPointField canonY8 x = ![1, 0, 0, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i; simp only [canonY1_def, canonY2_def, canonY3_def, canonY4_def, canonY5_def, canonY6_def,
      canonY7_def, canonY8_def, optY1_def, optY2_def, optY3_def, optY4_def, optY5_def, optY6_def,
      optY7_def, optY8_def, map_add, map_smul, toPointField_basis];
      fin_cases i <;> simp [genX1_apply, genX2_apply, genX3_apply, genX4_apply, genX5_apply])

end Papers.arxiv_2409_15593
