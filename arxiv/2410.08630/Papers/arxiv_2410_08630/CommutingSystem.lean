module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Gadella, Luis Pedro Lara, "A note on
   linear differential equations with variable coefficients", arXiv:2410.08630,
   https://arxiv.org/abs/2410.08630. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_08630/README.md.
-/

public import PaperLib.Analysis.ODE.Wronskian
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import TauCeti.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Commuting Planar Linear Differential Systems and Matrix Primitives

This module formalizes Sections 1 and 2 (`\label{1}` through `\label{11}`) of
M. Gadella and L. P. Lara, *"A note on linear differential equations with variable coefficients"*,
`arXiv:2410.08630v1` (2024; CC0 1.0 Universal public-domain dedication,
`https://arxiv.org/abs/2410.08630`).

We establish the equivalence between variable-coefficient second-order scalar linear differential
equations and their `2 × 2` companion systems, develop the entrywise matrix primitive and its
commuting exponential propagator in complete real Banach algebras and finite-dimensional matrix
algebras (bridging `NormedSpace.exp (matrixPrimitive A t₀ t)` to `TauCeti.linearPropagator` and
`TauCeti.dysonSeriesLeft`, both globally on `ℝ` and on open connected neighborhoods of `t₀`),
construct the two-parameter commuting `2 × 2` matrix family `planarCommMatrix`, and decompose its
exponential into scalar-identity and traceless-generator components. Spectral diagonalization,
closed-form regime formulas, and Section 2 formula counterexamples continue in
`Papers.arxiv_2410_08630.PlanarSpectral`.

## Main declarations

* `Papers.arxiv_2410_08630.scalarSecondOrderCompanion`,
  `Papers.arxiv_2410_08630.scalarSecondOrderCompanion_mulVec_iff`,
  `Papers.arxiv_2410_08630.hasDerivAt_scalarSecondOrderCompanion_iff`,
  `Papers.arxiv_2410_08630.hasDerivAt_scalarSecondOrderCompanion_pair_iff`,
  `Papers.arxiv_2410_08630.forall_hasDerivAt_scalarSecondOrderCompanion_iff`: Section 1 companion
  matrix reduction for `a(t) y''(t) + b(t) y'(t) + c(t) y(t) = 0`.
* `Papers.arxiv_2410_08630.matrixPrimitive`,
  `Papers.arxiv_2410_08630.hasDerivAt_matrixPrimitive`,
  `Papers.arxiv_2410_08630.hasDerivAt_matrixPrimitive_on`,
  `Papers.arxiv_2410_08630.expFDeriv_apply_of_commute`,
  `Papers.arxiv_2410_08630.hasDerivAt_exp_of_commute`,
  `Papers.arxiv_2410_08630.hasDerivAt_exp_matrixPrimitive`,
  `Papers.arxiv_2410_08630.hasDerivAt_exp_matrixPrimitive_on`,
  `Papers.arxiv_2410_08630.exp_matrixPrimitive_eq_linearPropagator`,
  `Papers.arxiv_2410_08630.exp_matrixPrimitive_zero_eq_dysonSeriesLeft`,
  `Papers.arxiv_2410_08630.hasDerivAt_exp_matrixPrimitive_mulVec`,
  `Papers.arxiv_2410_08630.eq_exp_matrixPrimitive_mulVec`,
  `Papers.arxiv_2410_08630.eq_exp_matrixPrimitive_mulVec_on`: entrywise matrix primitive
  `D(t) = ∫_{t₀}^t A(s) ds` and Cauchy-problem solution `x(t) = e^{D(t)} x₀` under
  `Commute (A t) (D t)`.
* `Papers.arxiv_2410_08630.planarCommMatrix`,
  `Papers.arxiv_2410_08630.commute_planarCommMatrix`,
  `Papers.arxiv_2410_08630.matrixPrimitive_planarCommMatrix`,
  `Papers.arxiv_2410_08630.commute_planarCommMatrix_matrixPrimitive`,
  `Papers.arxiv_2410_08630.hasDerivAt_planarCommMatrix`,
  `Papers.arxiv_2410_08630.commute_planarCommMatrix_deriv`,
  `Papers.arxiv_2410_08630.planarFundMatrix`,
  `Papers.arxiv_2410_08630.planarFundMatrixInv`,
  `Papers.arxiv_2410_08630.planarTracelessGen`,
  `Papers.arxiv_2410_08630.planarCommMatrix_eq_smul_one_add`,
  `Papers.arxiv_2410_08630.exp_planarCommMatrix_eq_exp_smul_exp`: the `2 × 2` commuting family
  and its fundamental matrix `Φ(t) = e^{D(t)}`.

## Source correspondence

* `\label{1}`, `\label{2}`: `Papers.arxiv_2410_08630.scalarSecondOrderCompanion`,
  `Papers.arxiv_2410_08630.scalarSecondOrderCompanion_mulVec_iff`,
  `Papers.arxiv_2410_08630.hasDerivAt_scalarSecondOrderCompanion_iff`,
  `Papers.arxiv_2410_08630.hasDerivAt_scalarSecondOrderCompanion_pair_iff`,
  `Papers.arxiv_2410_08630.forall_hasDerivAt_scalarSecondOrderCompanion_iff`.
* `\label{3}`, `\label{9}`:
  `Papers.arxiv_2410_08630.matrixPrimitive`,
  `Papers.arxiv_2410_08630.hasDerivAt_matrixPrimitive`,
  `Papers.arxiv_2410_08630.hasDerivAt_matrixPrimitive_on`,
  `Papers.arxiv_2410_08630.expFDeriv_apply_of_commute`,
  `Papers.arxiv_2410_08630.hasDerivAt_exp_of_commute`,
  `Papers.arxiv_2410_08630.hasDerivAt_exp_matrixPrimitive`,
  `Papers.arxiv_2410_08630.hasDerivAt_exp_matrixPrimitive_on`,
  `Papers.arxiv_2410_08630.exp_matrixPrimitive_eq_linearPropagator`,
  `Papers.arxiv_2410_08630.exp_matrixPrimitive_zero_eq_dysonSeriesLeft`,
  `Papers.arxiv_2410_08630.hasDerivAt_exp_matrixPrimitive_mulVec`,
  `Papers.arxiv_2410_08630.eq_exp_matrixPrimitive_mulVec`,
  `Papers.arxiv_2410_08630.eq_exp_matrixPrimitive_mulVec_on`.
* `\label{5}`, `\label{7}`: `Papers.arxiv_2410_08630.planarCommMatrix`,
  `Papers.arxiv_2410_08630.commute_planarCommMatrix`,
  `Papers.arxiv_2410_08630.matrixPrimitive_planarCommMatrix`,
  `Papers.arxiv_2410_08630.commute_planarCommMatrix_matrixPrimitive`,
  `Papers.arxiv_2410_08630.hasDerivAt_planarCommMatrix`,
  `Papers.arxiv_2410_08630.deriv_planarCommMatrix`,
  `Papers.arxiv_2410_08630.commute_planarCommMatrix_deriv`,
  `Papers.arxiv_2410_08630.planarFundMatrix`,
  `Papers.arxiv_2410_08630.planarFundMatrixInv`,
  `Papers.arxiv_2410_08630.hasDerivAt_planarFundMatrix`,
  `Papers.arxiv_2410_08630.eq_planarFundMatrix_mulVec`.
* `\label{10}`, `\label{11}`: `Papers.arxiv_2410_08630.planarTracelessGen`,
  `Papers.arxiv_2410_08630.planarCommMatrix_eq_smul_one_add`,
  `Papers.arxiv_2410_08630.exp_planarCommMatrix_eq_exp_smul_exp`.

## Formalization Notes

Minor typographical slips in Section 1 and early Section 2 (display `(2)` omits `=` between
`(y', z')ᵀ` and the companion matrix product; line 325 writes `D(t₀) = I` where `D(t₀) = 0` and
`Φ(t₀) = I`) are handled in the exact formal definitions `scalarSecondOrderCompanion`,
`matrixPrimitive_self`, and `planarFundMatrix_self`; Section 2 formula discrepancies in Equations
`(12)`, `(13)`, `(15)`, and `(17)` are documented with counterexamples in
`Papers.arxiv_2410_08630.PlanarSpectral`.
-/

public section

namespace Papers.arxiv_2410_08630

open Set intervalIntegral Polynomial
open scoped Matrix Matrix.Norms.Operator Topology

/-! ### Private Matrix Calculus Helpers -/

section MatrixCalculusHelpers

private lemma hasDerivAt_matrix_iff {m n α : Type*} [Finite m] [Finite n]
    [NormedAddCommGroup α] [NormedSpace ℝ α] {f : ℝ → Matrix m n α} {f' : Matrix m n α} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i j, HasDerivAt (fun s ↦ f s i j) (f' i j) t := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  exact (hasDerivAt_pi (φ := fun s i ↦ f s i) (φ' := fun i ↦ f' i)).trans
    (forall_congr' fun _ ↦ hasDerivAt_pi)

private lemma hasDerivAt_mulVec {m n : Type*} [Finite m] [Fintype n]
    {M : ℝ → Matrix m n ℝ} {M' : Matrix m n ℝ} {v : ℝ → n → ℝ} {v' : n → ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ M s *ᵥ v s) (M' *ᵥ v t + M t *ᵥ v') t := by
  let _ := Fintype.ofFinite m
  rw [hasDerivAt_pi]
  intro i
  have hMi := fun j ↦ hasDerivAt_matrix_iff.1 hM i j
  have hvj := hasDerivAt_pi.1 hv
  have hd := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ (hMi j).mul (hvj j)
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp [Matrix.mulVec, dotProduct]
  · simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

private lemma eq_of_forall_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ t, HasDerivAt f 0 t) (t t₀ : ℝ) :
    f t = f t₀ :=
  is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) t t₀

end MatrixCalculusHelpers

/-! ### Scalar Second-Order Companion Equivalence -/

section ScalarCompanion

/-- The `2 × 2` companion matrix `[[1, 0], [-b(t) / a(t), -c(t) / a(t)]]` associated to the scalar
second-order linear differential equation `a(t) y''(t) + b(t) y'(t) + c(t) y(t) = 0` acting on the
column state `(z(t), y(t))` with `z = y'`. -/
noncomputable def scalarSecondOrderCompanion (a b c : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then -b t / a t else -c t / a t)

/-- Unfolded `Matrix.of` formula for `Papers.arxiv_2410_08630.scalarSecondOrderCompanion`. -/
theorem scalarSecondOrderCompanion_def (a b c : ℝ → ℝ) (t : ℝ) :
    scalarSecondOrderCompanion a b c t = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then -b t / a t else -c t / a t) := by
  rfl

@[simp, grind =]
theorem scalarSecondOrderCompanion_apply (a b c : ℝ → ℝ) (t : ℝ) (i j : Fin 2) :
    scalarSecondOrderCompanion a b c t i j =
      if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then -b t / a t else -c t / a t) := by
  rfl

/-- Algebraic companion-vector equivalence: when `a t ≠ 0`, the column relation
`![y', z'] = scalarSecondOrderCompanion a b c t *ᵥ ![z t, y t]` holds if and only if `y' = z t`
and `a t * z' + b t * y' + c t * y t = 0`. -/
theorem scalarSecondOrderCompanion_mulVec_iff {a b c y z : ℝ → ℝ} {t y' z' : ℝ} (ha : a t ≠ 0) :
    ![y', z'] = scalarSecondOrderCompanion a b c t *ᵥ ![z t, y t] ↔
      y' = z t ∧ a t * z' + b t * y' + c t * y t = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, scalarSecondOrderCompanion_apply, ↓reduceIte, one_mul,
      zero_mul, add_zero, one_ne_zero] at h0 h1
    refine ⟨h0, ?_⟩
    rw [h0, h1]
    field_simp [ha]
    ring
  · rintro ⟨hyz, heq⟩
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, hyz]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, scalarSecondOrderCompanion_apply, one_ne_zero, ↓reduceIte,
        Matrix.cons_val_zero]
      rw [← hyz]
      apply mul_left_cancel₀ ha
      have hlin : a t * (-b t / a t * y' + -c t / a t * y t) = -(b t * y' + c t * y t) := by
        field_simp [ha]
        ring
      linarith

/-- Pointwise differential equivalence between the first-order companion system and the scalar
second-order linear equation at `t` when `a t ≠ 0`, `HasDerivAt y y' t`, and
`HasDerivAt z z' t`. -/
theorem hasDerivAt_scalarSecondOrderCompanion_iff {a b c y z : ℝ → ℝ} {t y' z' : ℝ}
    (ha : a t ≠ 0) (hy : HasDerivAt y y' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ ![y s, z s])
        (scalarSecondOrderCompanion a b c t *ᵥ ![z t, y t]) t ↔
      y' = z t ∧ a t * z' + b t * y' + c t * y t = 0 := by
  rw [← scalarSecondOrderCompanion_mulVec_iff ha, hasDerivAt_pi]
  constructor
  · intro h
    ext i
    fin_cases i
    · simpa using hy.unique (h 0)
    · simpa using hz.unique (h 1)
  · intro h i
    rw [← h]
    fin_cases i
    · simpa using hy
    · simpa using hz

/-- Specialization of `Papers.arxiv_2410_08630.hasDerivAt_scalarSecondOrderCompanion_iff` to `z =
y'`: when `a t ≠ 0`, `HasDerivAt y (y' t) t`, and `HasDerivAt y' y'' t`, `s ↦ ![y s, y' s]`
satisfies the companion system at `t` if and only if `a t * y'' + b t * y' t + c t * y t = 0`. -/
theorem hasDerivAt_scalarSecondOrderCompanion_pair_iff {a b c y y' : ℝ → ℝ} {t y'' : ℝ}
    (ha : a t ≠ 0) (hy : HasDerivAt y (y' t) t) (hy' : HasDerivAt y' y'' t) :
    HasDerivAt (fun s ↦ ![y s, y' s])
        (scalarSecondOrderCompanion a b c t *ᵥ ![y' t, y t]) t ↔
      a t * y'' + b t * y' t + c t * y t = 0 := by
  rw [hasDerivAt_scalarSecondOrderCompanion_iff ha hy hy']
  simp

/-- Global differential equivalence on `ℝ` between the first-order companion system and the scalar
second-order linear equation when `a` vanishes nowhere on `ℝ`. -/
theorem forall_hasDerivAt_scalarSecondOrderCompanion_iff {a b c y z y' z' : ℝ → ℝ}
    (ha : ∀ t, a t ≠ 0) (hy : ∀ t, HasDerivAt y (y' t) t) (hz : ∀ t, HasDerivAt z (z' t) t) :
    (∀ t, HasDerivAt (fun s ↦ ![y s, z s])
        (scalarSecondOrderCompanion a b c t *ᵥ ![z t, y t]) t) ↔
      ∀ t, y' t = z t ∧ a t * z' t + b t * y' t + c t * y t = 0 :=
  forall_congr' fun t ↦ hasDerivAt_scalarSecondOrderCompanion_iff (ha t) (hy t) (hz t)

end ScalarCompanion

/-! ### Entrywise Matrix Primitive & Commuting Exponential Propagator -/

section MatrixPrimitive

/-- The entrywise definite integral `D(t) = ∫_{t₀}^t A(s) ds` of a matrix-valued path
`A : ℝ → Matrix n n ℝ`. -/
noncomputable def matrixPrimitive {n : Type*} (A : ℝ → Matrix n n ℝ) (t₀ t : ℝ) :
    Matrix n n ℝ :=
  Matrix.of fun i j ↦ ∫ s in t₀..t, A s i j

/-- Unfolded `Matrix.of` definition of `Papers.arxiv_2410_08630.matrixPrimitive`. -/
theorem matrixPrimitive_def {n : Type*} (A : ℝ → Matrix n n ℝ) (t₀ t : ℝ) :
    matrixPrimitive A t₀ t = Matrix.of fun i j ↦ ∫ s in t₀..t, A s i j := by rfl

@[simp, grind =]
theorem matrixPrimitive_apply {n : Type*} (A : ℝ → Matrix n n ℝ) (t₀ t : ℝ) (i j : n) :
    matrixPrimitive A t₀ t i j = ∫ s in t₀..t, A s i j := by rfl

@[simp, grind =]
theorem matrixPrimitive_self {n : Type*} (A : ℝ → Matrix n n ℝ) (t₀ : ℝ) :
    matrixPrimitive A t₀ t₀ = 0 := by
  ext i j
  simp

/-- Adjacent-interval additivity of `Papers.arxiv_2410_08630.matrixPrimitive` for entrywise
interval-integrable matrix paths. -/
theorem matrixPrimitive_add_adjacent {n : Type*} {A : ℝ → Matrix n n ℝ} {t₀ t₁ t₂ : ℝ}
    (h₁ : ∀ i j, IntervalIntegrable (fun s ↦ A s i j) MeasureTheory.volume t₀ t₁)
    (h₂ : ∀ i j, IntervalIntegrable (fun s ↦ A s i j) MeasureTheory.volume t₁ t₂) :
    matrixPrimitive A t₀ t₁ + matrixPrimitive A t₁ t₂ = matrixPrimitive A t₀ t₂ := by
  ext i j
  simp only [Matrix.add_apply, matrixPrimitive_apply]
  exact intervalIntegral.integral_add_adjacent_intervals (h₁ i j) (h₂ i j)

/-- Reversing the integration limits negates `Papers.arxiv_2410_08630.matrixPrimitive`. -/
theorem matrixPrimitive_symm {n : Type*} (A : ℝ → Matrix n n ℝ) (t₀ t : ℝ) :
    matrixPrimitive A t t₀ = -matrixPrimitive A t₀ t := by
  ext i j
  rw [matrixPrimitive_apply, Matrix.neg_apply, matrixPrimitive_apply,
    intervalIntegral.integral_symm]

/-- Fundamental theorem of calculus for `Papers.arxiv_2410_08630.matrixPrimitive`: when `A : ℝ →
Matrix n n ℝ` is continuous on a finite index type `n`, `t ↦ matrixPrimitive A t₀ t` has derivative
`A t` at every `t : ℝ`. -/
theorem hasDerivAt_matrixPrimitive {n : Type*} [Finite n] {A : ℝ → Matrix n n ℝ}
    (hA : Continuous A) (t₀ t : ℝ) :
    HasDerivAt (matrixPrimitive A t₀) (A t) t := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  have hcont : Continuous fun s ↦ A s i j :=
    (continuous_apply j).comp ((continuous_apply i).comp hA)
  exact (hcont.integral_hasStrictDerivAt t₀ t).hasDerivAt

/-- In any complete real Banach algebra `B`, if the tangent increment `y` commutes with the base
point `x`, then the Fréchet derivative `TauCeti.expFDeriv ℝ x` evaluated at `y` simplifies from
Duhamel's integral to `y * NormedSpace.exp x`. -/
theorem expFDeriv_apply_of_commute {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {x y : B} (h : Commute y x) :
    TauCeti.expFDeriv ℝ x y = y * NormedSpace.exp x := by
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  rw [TauCeti.expFDeriv_apply_eq_integral]
  have hcongr : ∀ s : ℝ,
      NormedSpace.exp ((1 - s) • x) * y * NormedSpace.exp (s • x) = y * NormedSpace.exp x := by
    intro s
    have hc : NormedSpace.exp ((1 - s) • x) * y = y * NormedSpace.exp ((1 - s) • x) :=
      ((h.smul_right (1 - s)).exp_right).symm
    calc NormedSpace.exp ((1 - s) • x) * y * NormedSpace.exp (s • x)
        = y * (NormedSpace.exp ((1 - s) • x) * NormedSpace.exp (s • x)) := by
            rw [hc, mul_assoc]
      _ = y * NormedSpace.exp (((1 - s) + s) • x) := by rw [← NormedSpace.exp_add_smul]
      _ = y * NormedSpace.exp x := by rw [sub_add_cancel, one_smul]
  simp [hcongr]

/-- Chain rule for `s ↦ NormedSpace.exp (D s)` in a complete real Banach algebra under pointwise
commutativity `Commute (A t) (D t)`. -/
theorem hasDerivAt_exp_of_commute {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {D A : ℝ → B} {t : ℝ} (hD : HasDerivAt D (A t) t)
    (hcomm : Commute (A t) (D t)) :
    HasDerivAt (fun s ↦ NormedSpace.exp (D s)) (A t * NormedSpace.exp (D t)) t := by
  have hd : HasDerivAt (NormedSpace.exp ∘ D) (TauCeti.expFDeriv ℝ (D t) (A t)) t :=
    (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (D t)).comp_hasDerivAt t hD
  simpa only [Function.comp_def, expFDeriv_apply_of_commute hcomm] using hd

/-- Fundamental-matrix theorem for commuting primitives: if `A` is continuous and commutes with
`matrixPrimitive A t₀ t` at every time `t`, then `t ↦ NormedSpace.exp (matrixPrimitive A t₀ t)`
evaluates to `1` at `t₀`, takes invertible matrix values everywhere, and solves `Φ'(t) = A(t) Φ(t)`
on all of `ℝ`. -/
theorem hasDerivAt_exp_matrixPrimitive {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {t₀ : ℝ} (hA : Continuous A)
    (hcomm : ∀ t, Commute (A t) (matrixPrimitive A t₀ t)) :
    NormedSpace.exp (matrixPrimitive A t₀ t₀) = 1 ∧
      (∀ t, IsUnit (NormedSpace.exp (matrixPrimitive A t₀ t))) ∧
      ∀ t, HasDerivAt (fun s ↦ NormedSpace.exp (matrixPrimitive A t₀ s))
        (A t * NormedSpace.exp (matrixPrimitive A t₀ t)) t :=
  ⟨by simp, fun t ↦ Matrix.isUnit_exp _,
    fun t ↦ hasDerivAt_exp_of_commute (hasDerivAt_matrixPrimitive hA t₀ t) (hcomm t)⟩

/-- Under `Continuous A` and `∀ t, Commute (A t) (matrixPrimitive A t₀ t)`, the matrix exponential
`NormedSpace.exp (matrixPrimitive A t₀ t)` coincides with the two-parameter Dyson propagator
`TauCeti.linearPropagator A t t₀`. -/
theorem exp_matrixPrimitive_eq_linearPropagator {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {t₀ : ℝ} (hA : Continuous A)
    (hcomm : ∀ t, Commute (A t) (matrixPrimitive A t₀ t)) (t : ℝ) :
    NormedSpace.exp (matrixPrimitive A t₀ t) = TauCeti.linearPropagator A t t₀ := by
  have hY := (hasDerivAt_exp_matrixPrimitive hA hcomm).2.2
  have heq := TauCeti.eq_linearPropagator_mul hA hY t t₀
  simpa only [matrixPrimitive_self, NormedSpace.exp_zero, mul_one] using heq

/-- Anchored at `t₀ = 0`, `NormedSpace.exp (matrixPrimitive A 0 t)` coincides with the left
time-ordered Dyson series `TauCeti.dysonSeriesLeft A t` whenever `A` is continuous and commutes
with its primitive. -/
theorem exp_matrixPrimitive_zero_eq_dysonSeriesLeft {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    (hcomm : ∀ t, Commute (A t) (matrixPrimitive A 0 t)) (t : ℝ) :
    NormedSpace.exp (matrixPrimitive A 0 t) = TauCeti.dysonSeriesLeft A t := by
  rw [exp_matrixPrimitive_eq_linearPropagator hA hcomm t, TauCeti.linearPropagator_zero_right]

/-- Under `Continuous A` and `∀ t, Commute (A t) (matrixPrimitive A t₀ t)`, the trajectory
`t ↦ NormedSpace.exp (matrixPrimitive A t₀ t) *ᵥ x₀` solves `x'(t) = A(t) *ᵥ x(t)` on `ℝ`. -/
theorem hasDerivAt_exp_matrixPrimitive_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {t₀ : ℝ} (hA : Continuous A)
    (hcomm : ∀ t, Commute (A t) (matrixPrimitive A t₀ t)) (x₀ : n → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ NormedSpace.exp (matrixPrimitive A t₀ s) *ᵥ x₀)
      (A t *ᵥ (NormedSpace.exp (matrixPrimitive A t₀ t) *ᵥ x₀)) t := by
  have hΦ := (hasDerivAt_exp_matrixPrimitive hA hcomm).2.2 t
  simpa only [Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec] using
    hasDerivAt_mulVec hΦ (hasDerivAt_const t x₀)

/-- Global Cauchy-problem uniqueness: under `Continuous A` and
`∀ t, Commute (A t) (matrixPrimitive A t₀ t)`, every global solution `x : ℝ → n → ℝ` of
`x'(t) = A(t) *ᵥ x(t)` with `x t₀ = x₀` satisfies `x t = exp (matrixPrimitive A t₀ t) *ᵥ x₀`. -/
theorem eq_exp_matrixPrimitive_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {t₀ : ℝ} (hA : Continuous A)
    (hcomm : ∀ t, Commute (A t) (matrixPrimitive A t₀ t)) {x : ℝ → n → ℝ} {x₀ : n → ℝ}
    (hx₀ : x t₀ = x₀) (hx : ∀ t, HasDerivAt x (A t *ᵥ x t) t) (t : ℝ) :
    x t = NormedSpace.exp (matrixPrimitive A t₀ t) *ᵥ x₀ := by
  let _ : NormedAlgebra ℚ (Matrix n n ℝ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix n n ℝ)
  let D : ℝ → Matrix n n ℝ := matrixPrimitive A t₀
  let y : ℝ → n → ℝ := fun s ↦ NormedSpace.exp (-D s) *ᵥ x s
  have hy (s : ℝ) : HasDerivAt y 0 s := by
    have hDneg : HasDerivAt (fun τ ↦ -D τ) (-A s) s :=
      (hasDerivAt_matrixPrimitive hA t₀ s).neg
    have hcneg : Commute (-A s) (-D s) := (hcomm s).neg_left.neg_right
    have hexp_comm :
        -A s * NormedSpace.exp (-D s) = -(NormedSpace.exp (-D s) * A s) := by
      have hc := (((hcomm s).neg_right).exp_right).symm
      rw [neg_mul, hc]
    have hexp : HasDerivAt (fun τ ↦ NormedSpace.exp (-D τ))
        (-(NormedSpace.exp (-D s) * A s)) s :=
      (hasDerivAt_exp_of_commute (D := fun τ ↦ -D τ) (A := fun τ ↦ -A τ)
        hDneg hcneg).congr_deriv hexp_comm
    exact (hasDerivAt_mulVec hexp (hx s)).congr_deriv (by
      rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_add_cancel])
  have hconst : y t = x₀ := by
    rw [eq_of_forall_hasDerivAt_zero hy t t₀]
    simp [y, D, hx₀]
  have hmul_inv : NormedSpace.exp (D t) * NormedSpace.exp (-D t) = 1 := by
    have hcommD : Commute (D t) (-D t) := Commute.neg_right (Commute.refl (D t))
    rw [← Matrix.exp_add_of_commute (D t) (-D t) hcommD, add_neg_cancel, NormedSpace.exp_zero]
  calc x t
      = (1 : Matrix n n ℝ) *ᵥ x t := (Matrix.one_mulVec _).symm
    _ = (NormedSpace.exp (D t) * NormedSpace.exp (-D t)) *ᵥ x t := by rw [hmul_inv]
    _ = NormedSpace.exp (D t) *ᵥ y t := by simp only [y, Matrix.mulVec_mulVec]
    _ = NormedSpace.exp (matrixPrimitive A t₀ t) *ᵥ x₀ := by rw [hconst]

/-- Local fundamental theorem of calculus for `matrixPrimitive`: on an open connected neighborhood
`U ⊆ ℝ` containing `t₀`, when `A : ℝ → Matrix n n ℝ` is continuous on `U` and `n` is finite,
`t ↦ matrixPrimitive A t₀ t` has derivative `A t` at every `t ∈ U`. -/
theorem hasDerivAt_matrixPrimitive_on {n : Type*} [Finite n] {A : ℝ → Matrix n n ℝ}
    {U : Set ℝ} (hUo : IsOpen U) (hUc : IsPreconnected U) (hA : ContinuousOn A U)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ U) (ht : t ∈ U) :
    HasDerivAt (matrixPrimitive A t₀) (A t) t := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  have hcont : ContinuousOn (fun s ↦ A s i j) U :=
    (((continuous_apply j).comp (continuous_apply i) :
      Continuous fun M : Matrix n n ℝ ↦ M i j)).comp_continuousOn hA
  have hint : IntervalIntegrable (fun s ↦ A s i j) MeasureTheory.volume t₀ t :=
    (hcont.mono (hUc.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter hUo t ht) (hcont.continuousAt (hUo.mem_nhds ht))

/-- Local neighborhood fundamental-matrix theorem: on an open connected set `U ⊆ ℝ` containing
`t₀` where `A` is continuous and commutes with `matrixPrimitive A t₀ t`,
`t ↦ NormedSpace.exp (matrixPrimitive A t₀ t)` satisfies `Φ t₀ = 1`, invertibility on `ℝ`, and
`Φ'(t) = A(t) Φ(t)` on `U`. -/
theorem hasDerivAt_exp_matrixPrimitive_on {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {U : Set ℝ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hA : ContinuousOn A U) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (hcomm : ∀ t ∈ U, Commute (A t) (matrixPrimitive A t₀ t)) :
    NormedSpace.exp (matrixPrimitive A t₀ t₀) = 1 ∧
      (∀ t, IsUnit (NormedSpace.exp (matrixPrimitive A t₀ t))) ∧
      ∀ t ∈ U, HasDerivAt (fun s ↦ NormedSpace.exp (matrixPrimitive A t₀ s))
        (A t * NormedSpace.exp (matrixPrimitive A t₀ t)) t :=
  ⟨by simp, fun t ↦ Matrix.isUnit_exp _, fun t ht ↦
    hasDerivAt_exp_of_commute (hasDerivAt_matrixPrimitive_on hUo hUc hA ht₀ ht) (hcomm t ht)⟩

/-- Local neighborhood Cauchy-problem uniqueness: on an open connected neighborhood `U ⊆ ℝ` of
`t₀` where `A` is continuous and commutes with `matrixPrimitive A t₀ t`, every solution `x` of
`x'(t) = A(t) *ᵥ x(t)` on `U` with `x t₀ = x₀` satisfies `x t = exp (matrixPrimitive A t₀ t) *ᵥ x₀`
for all `t ∈ U`. -/
theorem eq_exp_matrixPrimitive_mulVec_on {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {U : Set ℝ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hA : ContinuousOn A U) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (hcomm : ∀ t ∈ U, Commute (A t) (matrixPrimitive A t₀ t)) {x : ℝ → n → ℝ} {x₀ : n → ℝ}
    (hx₀ : x t₀ = x₀) (hx : ∀ t ∈ U, HasDerivAt x (A t *ᵥ x t) t) {t : ℝ} (ht : t ∈ U) :
    x t = NormedSpace.exp (matrixPrimitive A t₀ t) *ᵥ x₀ := by
  let _ : NormedAlgebra ℚ (Matrix n n ℝ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix n n ℝ)
  let D : ℝ → Matrix n n ℝ := matrixPrimitive A t₀
  let y : ℝ → n → ℝ := fun s ↦ NormedSpace.exp (-D s) *ᵥ x s
  have hy (s : ℝ) (hs : s ∈ U) : HasDerivAt y 0 s := by
    have hDneg : HasDerivAt (fun τ ↦ -D τ) (-A s) s :=
      (hasDerivAt_matrixPrimitive_on hUo hUc hA ht₀ hs).neg
    have hcneg : Commute (-A s) (-D s) := (hcomm s hs).neg_left.neg_right
    have hexp_comm :
        -A s * NormedSpace.exp (-D s) = -(NormedSpace.exp (-D s) * A s) := by
      have hc := (((hcomm s hs).neg_right).exp_right).symm
      rw [neg_mul, hc]
    have hexp : HasDerivAt (fun τ ↦ NormedSpace.exp (-D τ))
        (-(NormedSpace.exp (-D s) * A s)) s :=
      (hasDerivAt_exp_of_commute (D := fun τ ↦ -D τ) (A := fun τ ↦ -A τ)
        hDneg hcneg).congr_deriv hexp_comm
    exact (hasDerivAt_mulVec hexp (hx s hs)).congr_deriv (by
      rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_add_cancel])
  have hconst : y t = x₀ := by
    have hdiff : DifferentiableOn ℝ y U :=
      fun s hs ↦ (hy s hs).differentiableAt.differentiableWithinAt
    have hfderiv : ∀ s ∈ U, fderivWithin ℝ y U s = 0 := fun s hs ↦ by
      have hfd := (hy s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hUo.uniqueDiffWithinAt hs)
      simp [hfd]
    rw [hUc.ordConnected.convex.is_const_of_fderivWithin_eq_zero hdiff hfderiv ht ht₀]
    simp [y, D, hx₀]
  have hmul_inv : NormedSpace.exp (D t) * NormedSpace.exp (-D t) = 1 := by
    have hcommD : Commute (D t) (-D t) := Commute.neg_right (Commute.refl (D t))
    rw [← Matrix.exp_add_of_commute (D t) (-D t) hcommD, add_neg_cancel, NormedSpace.exp_zero]
  calc x t
      = (1 : Matrix n n ℝ) *ᵥ x t := (Matrix.one_mulVec _).symm
    _ = (NormedSpace.exp (D t) * NormedSpace.exp (-D t)) *ᵥ x t := by rw [hmul_inv]
    _ = NormedSpace.exp (D t) *ᵥ y t := by simp only [y, Matrix.mulVec_mulVec]
    _ = NormedSpace.exp (matrixPrimitive A t₀ t) *ᵥ x₀ := by rw [hconst]

end MatrixPrimitive

/-! ### Parameterized `2 × 2` Commuting Family -/

section PlanarCommFamily

/-- The two-parameter `2 × 2` matrix `[[u, v], [α v, u + β v]]`. For fixed `(α, β)` over any
commutative ring, all matrices of this form commute pairwise. -/
def planarCommMatrix {R : Type*} [Add R] [Mul R] (α β u v : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then u else v) else (if j = 0 then α * v else u + β * v)

/-- Unfolded `Matrix.of` formula for `Papers.arxiv_2410_08630.planarCommMatrix`. -/
theorem planarCommMatrix_def {R : Type*} [Add R] [Mul R] (α β u v : R) :
    planarCommMatrix α β u v = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then u else v) else (if j = 0 then α * v else u + β * v) := by
  rfl

@[simp, grind =]
theorem planarCommMatrix_apply {R : Type*} [Add R] [Mul R] (α β u v : R) (i j : Fin 2) :
    planarCommMatrix α β u v i j =
      if i = 0 then (if j = 0 then u else v) else (if j = 0 then α * v else u + β * v) := by
  rfl

@[simp]
theorem planarCommMatrix_zero_right {R : Type*} [Semiring R] (α β : R) :
    planarCommMatrix α β 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem planarCommMatrix_one_zero_right {R : Type*} [Semiring R] (α β : R) :
    planarCommMatrix α β 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Additivity of `Papers.arxiv_2410_08630.planarCommMatrix` in its `(u, v)` coordinates. -/
theorem planarCommMatrix_add {R : Type*} [Semiring R] (α β u₁ v₁ u₂ v₂ : R) :
    planarCommMatrix α β (u₁ + u₂) (v₁ + v₂) =
      planarCommMatrix α β u₁ v₁ + planarCommMatrix α β u₂ v₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_add, add_assoc, add_left_comm]

/-- Negation of `Papers.arxiv_2410_08630.planarCommMatrix` in its `(u, v)` coordinates. -/
theorem planarCommMatrix_neg {R : Type*} [Ring R] (α β u v : R) :
    planarCommMatrix α β (-u) (-v) = -planarCommMatrix α β u v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_neg]
  abel

/-- Subtraction of `Papers.arxiv_2410_08630.planarCommMatrix` in its `(u, v)` coordinates. -/
theorem planarCommMatrix_sub {R : Type*} [Ring R] (α β u₁ v₁ u₂ v₂ : R) :
    planarCommMatrix α β (u₁ - u₂) (v₁ - v₂) =
      planarCommMatrix α β u₁ v₁ - planarCommMatrix α β u₂ v₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, planarCommMatrix_add, planarCommMatrix_neg, sub_eq_add_neg]

/-- Scalar homogeneity of `Papers.arxiv_2410_08630.planarCommMatrix` in its `(u, v)` coordinates.
-/
theorem planarCommMatrix_smul {R : Type*} [CommSemiring R] (c α β u v : R) :
    c • planarCommMatrix α β u v = planarCommMatrix α β (c * u) (c * v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_add, mul_left_comm]

/-- Compatibility of `Papers.arxiv_2410_08630.planarCommMatrix` with ring homomorphisms. -/
theorem planarCommMatrix_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (α β u v : R) :
    (planarCommMatrix α β u v).map f = planarCommMatrix (f α) (f β) (f u) (f v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem trace_planarCommMatrix {R : Type*} [Semiring R] (α β u v : R) :
    (planarCommMatrix α β u v).trace = 2 * u + β * v := by
  simp [Matrix.trace, Fin.sum_univ_two, two_mul, add_assoc]

@[simp]
theorem det_planarCommMatrix {R : Type*} [CommRing R] (α β u v : R) :
    (planarCommMatrix α β u v).det = u * (u + β * v) - α * v ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [Fin.isValue, planarCommMatrix_apply, ↓reduceIte, one_ne_zero]
  ring

/-- Characteristic polynomial of `planarCommMatrix` over any commutative ring. -/
theorem charpoly_planarCommMatrix {R : Type*} [CommRing R] (α β u v : R) :
    (planarCommMatrix α β u v).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (2 * u + β * v) * Polynomial.X +
        Polynomial.C (u * (u + β * v) - α * v ^ 2) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · rw [Matrix.charpoly_fin_two, trace_planarCommMatrix, det_planarCommMatrix]

/-- Pairwise commutativity of `Papers.arxiv_2410_08630.planarCommMatrix` for fixed structure
constants `(α, β)` over any commutative ring. -/
theorem commute_planarCommMatrix {R : Type*} [CommRing R] (α β u₁ v₁ u₂ v₂ : R) :
    Commute (planarCommMatrix α β u₁ v₁) (planarCommMatrix α β u₂ v₂) := by
  rw [commute_iff_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      planarCommMatrix_apply, ↓reduceIte, one_ne_zero] <;>
    ring

/-- Entrywise integration of `s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)` preserves the
`Papers.arxiv_2410_08630.planarCommMatrix` form with integrated coordinates `∫ s in t₀..t, a₁₁ s`
and `∫ s in t₀..t, a₁₂ s`. -/
theorem matrixPrimitive_planarCommMatrix (α β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ} {t₀ t : ℝ}
    (ha₁₁ : IntervalIntegrable a₁₁ MeasureTheory.volume t₀ t)
    (ha₁₂ : IntervalIntegrable a₁₂ MeasureTheory.volume t₀ t) :
    matrixPrimitive (fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)) t₀ t =
      planarCommMatrix α β (∫ s in t₀..t, a₁₁ s) (∫ s in t₀..t, a₁₂ s) := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp
  · simp [intervalIntegral.integral_const_mul]
  · simp only [Fin.mk_one, matrixPrimitive_apply, Fin.isValue, planarCommMatrix_apply, one_ne_zero,
      ↓reduceIte]
    rw [intervalIntegral.integral_add ha₁₁ (ha₁₂.const_mul β), intervalIntegral.integral_const_mul]

/-- Any path `s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)` with interval-integrable scalar entries
commutes with its entrywise primitive `Papers.arxiv_2410_08630.matrixPrimitive`. -/
theorem commute_planarCommMatrix_matrixPrimitive (α β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ} {t₀ t : ℝ}
    (ha₁₁ : IntervalIntegrable a₁₁ MeasureTheory.volume t₀ t)
    (ha₁₂ : IntervalIntegrable a₁₂ MeasureTheory.volume t₀ t) :
    Commute (planarCommMatrix α β (a₁₁ t) (a₁₂ t))
      (matrixPrimitive (fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)) t₀ t) := by
  rw [matrixPrimitive_planarCommMatrix α β ha₁₁ ha₁₂]
  exact commute_planarCommMatrix α β _ _ _ _

/-- Entrywise differentiation of `s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)` preserves the
`Papers.arxiv_2410_08630.planarCommMatrix` form. -/
theorem hasDerivAt_planarCommMatrix (α β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ} {a₁₁' a₁₂' t : ℝ}
    (ha₁₁ : HasDerivAt a₁₁ a₁₁' t) (ha₁₂ : HasDerivAt a₁₂ a₁₂' t) :
    HasDerivAt (fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s))
      (planarCommMatrix α β a₁₁' a₁₂') t := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, planarCommMatrix_apply, ↓reduceIte,
      one_ne_zero]
  · exact ha₁₁
  · exact ha₁₂
  · exact ha₁₂.const_mul α
  · exact ha₁₁.add (ha₁₂.const_mul β)

/-- Derivative formula for `s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)` at a point of
differentiability. -/
theorem deriv_planarCommMatrix (α β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ} {t : ℝ}
    (ha₁₁ : DifferentiableAt ℝ a₁₁ t) (ha₁₂ : DifferentiableAt ℝ a₁₂ t) :
    deriv (fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)) t =
      planarCommMatrix α β (deriv a₁₁ t) (deriv a₁₂ t) :=
  (hasDerivAt_planarCommMatrix α β ha₁₁.hasDerivAt ha₁₂.hasDerivAt).deriv

/-- Any differentiable path `s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)` commutes with its entrywise
derivative at `t`. -/
theorem commute_planarCommMatrix_deriv (α β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ} {t : ℝ}
    (ha₁₁ : DifferentiableAt ℝ a₁₁ t) (ha₁₂ : DifferentiableAt ℝ a₁₂ t) :
    Commute (planarCommMatrix α β (a₁₁ t) (a₁₂ t))
      (deriv (fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)) t) := by
  rw [deriv_planarCommMatrix α β ha₁₁ ha₁₂]
  exact commute_planarCommMatrix α β _ _ _ _

/-- Continuity of `s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)` for continuous scalar coefficient
functions `a₁₁` and `a₁₂`. -/
theorem continuous_planarCommMatrix (α β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ}
    (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) :
    Continuous fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
    planarCommMatrix_apply, ↓reduceIte, one_ne_zero]
  · exact ha₁₁
  · exact ha₁₂
  · exact continuous_const.mul ha₁₂
  · exact ha₁₁.add (continuous_const.mul ha₁₂)

/-- The fundamental matrix `Φ(t) = exp (∫_{t₀}^t A(s) ds)` of the `2 × 2` commuting linear system
with coefficient path `s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)`. -/
noncomputable def planarFundMatrix (α β : ℝ) (a₁₁ a₁₂ : ℝ → ℝ) (t₀ t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  NormedSpace.exp (matrixPrimitive (fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)) t₀ t)

/-- Unfolded exponential-primitive definition of `Papers.arxiv_2410_08630.planarFundMatrix`. -/
theorem planarFundMatrix_def (α β : ℝ) (a₁₁ a₁₂ : ℝ → ℝ) (t₀ t : ℝ) :
    planarFundMatrix α β a₁₁ a₁₂ t₀ t =
      NormedSpace.exp (matrixPrimitive (fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)) t₀ t) := by
  rfl

@[simp, grind =]
theorem planarFundMatrix_self (α β : ℝ) (a₁₁ a₁₂ : ℝ → ℝ) (t₀ : ℝ) :
    planarFundMatrix α β a₁₁ a₁₂ t₀ t₀ = 1 := by
  simp [planarFundMatrix_def]

/-- Every value of `planarFundMatrix` is an invertible `2 × 2` real matrix. -/
theorem isUnit_planarFundMatrix (α β : ℝ) (a₁₁ a₁₂ : ℝ → ℝ) (t₀ t : ℝ) :
    IsUnit (planarFundMatrix α β a₁₁ a₁₂ t₀ t) :=
  Matrix.isUnit_exp _

/-- The explicit inverse fundamental matrix `Φ(t)⁻¹ = exp (-∫_{t₀}^t A(s) ds)`. -/
noncomputable def planarFundMatrixInv (α β : ℝ) (a₁₁ a₁₂ : ℝ → ℝ) (t₀ t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  NormedSpace.exp (-matrixPrimitive (fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)) t₀ t)

/-- Unfolded exponential definition of `Papers.arxiv_2410_08630.planarFundMatrixInv`. -/
theorem planarFundMatrixInv_def (α β : ℝ) (a₁₁ a₁₂ : ℝ → ℝ) (t₀ t : ℝ) :
    planarFundMatrixInv α β a₁₁ a₁₂ t₀ t =
      NormedSpace.exp (-matrixPrimitive (fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)) t₀ t) := by
  rfl

@[simp, grind =]
theorem planarFundMatrixInv_self (α β : ℝ) (a₁₁ a₁₂ : ℝ → ℝ) (t₀ : ℝ) :
    planarFundMatrixInv α β a₁₁ a₁₂ t₀ t₀ = 1 := by
  simp [planarFundMatrixInv_def]

@[simp]
theorem planarFundMatrix_inv (α β : ℝ) (a₁₁ a₁₂ : ℝ → ℝ) (t₀ t : ℝ) :
    (planarFundMatrix α β a₁₁ a₁₂ t₀ t)⁻¹ = planarFundMatrixInv α β a₁₁ a₁₂ t₀ t := by
  let _ : NormedAlgebra ℚ ℝ := NormedAlgebra.restrictScalars ℚ ℝ ℝ
  rw [planarFundMatrix_def, planarFundMatrixInv_def, Matrix.exp_neg]

@[simp]
theorem planarFundMatrix_mul_planarFundMatrixInv (α β : ℝ) (a₁₁ a₁₂ : ℝ → ℝ) (t₀ t : ℝ) :
    planarFundMatrix α β a₁₁ a₁₂ t₀ t * planarFundMatrixInv α β a₁₁ a₁₂ t₀ t = 1 := by
  let D := matrixPrimitive (fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)) t₀ t
  have hc : Commute D (-D) := Commute.neg_right (Commute.refl D)
  rw [planarFundMatrix_def, planarFundMatrixInv_def, ← Matrix.exp_add_of_commute D (-D) hc,
    add_neg_cancel, NormedSpace.exp_zero]

@[simp]
theorem planarFundMatrixInv_mul_planarFundMatrix (α β : ℝ) (a₁₁ a₁₂ : ℝ → ℝ) (t₀ t : ℝ) :
    planarFundMatrixInv α β a₁₁ a₁₂ t₀ t * planarFundMatrix α β a₁₁ a₁₂ t₀ t = 1 := by
  let D := matrixPrimitive (fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)) t₀ t
  have hc : Commute (-D) D := Commute.neg_left (Commute.refl D)
  rw [planarFundMatrix_def, planarFundMatrixInv_def, ← Matrix.exp_add_of_commute (-D) D hc,
    neg_add_cancel, NormedSpace.exp_zero]

/-- Rewriting `Papers.arxiv_2410_08630.planarFundMatrix` in terms of the integrated scalar entries
under interval integrability. -/
theorem planarFundMatrix_eq_exp_planarCommMatrix (α β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ} {t₀ t : ℝ}
    (ha₁₁ : IntervalIntegrable a₁₁ MeasureTheory.volume t₀ t)
    (ha₁₂ : IntervalIntegrable a₁₂ MeasureTheory.volume t₀ t) :
    planarFundMatrix α β a₁₁ a₁₂ t₀ t =
      NormedSpace.exp (planarCommMatrix α β (∫ s in t₀..t, a₁₁ s) (∫ s in t₀..t, a₁₂ s)) := by
  rw [planarFundMatrix_def, matrixPrimitive_planarCommMatrix α β ha₁₁ ha₁₂]

/-- Rewriting `Papers.arxiv_2410_08630.planarFundMatrix` in terms of `∫ s in t₀..t, a₁₁ s` and `∫
s in t₀..t, a₁₂ s` for continuous coefficients `a₁₁` and `a₁₂`. -/
theorem planarFundMatrix_eq_exp_planarCommMatrix_of_continuous (α β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ}
    (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (t₀ t : ℝ) :
    planarFundMatrix α β a₁₁ a₁₂ t₀ t =
      NormedSpace.exp (planarCommMatrix α β (∫ s in t₀..t, a₁₁ s) (∫ s in t₀..t, a₁₂ s)) :=
  planarFundMatrix_eq_exp_planarCommMatrix α β
    (ha₁₁.intervalIntegrable t₀ t) (ha₁₂.intervalIntegrable t₀ t)

/-- Matrix ODE `Φ'(t) = A(t) Φ(t)` satisfied by `Papers.arxiv_2410_08630.planarFundMatrix` for
continuous `a₁₁, a₁₂`. -/
theorem hasDerivAt_planarFundMatrix (α β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ}
    (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (t₀ t : ℝ) :
    HasDerivAt (planarFundMatrix α β a₁₁ a₁₂ t₀)
      (planarCommMatrix α β (a₁₁ t) (a₁₂ t) * planarFundMatrix α β a₁₁ a₁₂ t₀ t) t :=
  (hasDerivAt_exp_matrixPrimitive (continuous_planarCommMatrix α β ha₁₁ ha₁₂)
    (fun s ↦ commute_planarCommMatrix_matrixPrimitive α β
      (ha₁₁.intervalIntegrable t₀ s) (ha₁₂.intervalIntegrable t₀ s))).2.2 t

/-- Identification of `Papers.arxiv_2410_08630.planarFundMatrix` with `TauCeti.linearPropagator`
for continuous coefficients `a₁₁, a₁₂`. -/
theorem planarFundMatrix_eq_linearPropagator (α β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ}
    (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (t₀ t : ℝ) :
    planarFundMatrix α β a₁₁ a₁₂ t₀ t =
      TauCeti.linearPropagator (fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)) t t₀ :=
  exp_matrixPrimitive_eq_linearPropagator (continuous_planarCommMatrix α β ha₁₁ ha₁₂)
    (fun s ↦ commute_planarCommMatrix_matrixPrimitive α β
      (ha₁₁.intervalIntegrable t₀ s) (ha₁₂.intervalIntegrable t₀ s)) t

/-- Identification of `planarFundMatrix α β a₁₁ a₁₂ 0 t` with `TauCeti.dysonSeriesLeft` for
continuous coefficients `a₁₁, a₁₂`. -/
theorem planarFundMatrix_zero_eq_dysonSeriesLeft (α β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ}
    (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (t : ℝ) :
    planarFundMatrix α β a₁₁ a₁₂ 0 t =
      TauCeti.dysonSeriesLeft (fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)) t :=
  exp_matrixPrimitive_zero_eq_dysonSeriesLeft (continuous_planarCommMatrix α β ha₁₁ ha₁₂)
    (fun s ↦ commute_planarCommMatrix_matrixPrimitive α β
      (ha₁₁.intervalIntegrable 0 s) (ha₁₂.intervalIntegrable 0 s)) t

/-- Forward vector differential equation `x'(t) = A(t) *ᵥ x(t)` satisfied by
`t ↦ planarFundMatrix α β a₁₁ a₁₂ t₀ t *ᵥ x₀` for continuous `a₁₁, a₁₂`. -/
theorem hasDerivAt_planarFundMatrix_mulVec (α β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ}
    (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ planarFundMatrix α β a₁₁ a₁₂ t₀ s *ᵥ x₀)
      (planarCommMatrix α β (a₁₁ t) (a₁₂ t) *ᵥ (planarFundMatrix α β a₁₁ a₁₂ t₀ t *ᵥ x₀)) t :=
  hasDerivAt_exp_matrixPrimitive_mulVec (continuous_planarCommMatrix α β ha₁₁ ha₁₂)
    (fun s ↦ commute_planarCommMatrix_matrixPrimitive α β
      (ha₁₁.intervalIntegrable t₀ s) (ha₁₂.intervalIntegrable t₀ s)) x₀ t

/-- Global uniqueness of `x(t) = planarFundMatrix α β a₁₁ a₁₂ t₀ t *ᵥ x₀` for the planar linear
Cauchy problem `x'(t) = planarCommMatrix α β (a₁₁ t) (a₁₂ t) *ᵥ x(t)` with `x t₀ = x₀`. -/
theorem eq_planarFundMatrix_mulVec (α β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ}
    (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) {t₀ : ℝ} {x : ℝ → Fin 2 → ℝ}
    {x₀ : Fin 2 → ℝ} (hx₀ : x t₀ = x₀)
    (hx : ∀ t, HasDerivAt x (planarCommMatrix α β (a₁₁ t) (a₁₂ t) *ᵥ x t) t) (t : ℝ) :
    x t = planarFundMatrix α β a₁₁ a₁₂ t₀ t *ᵥ x₀ :=
  eq_exp_matrixPrimitive_mulVec (continuous_planarCommMatrix α β ha₁₁ ha₁₂)
    (fun s ↦ commute_planarCommMatrix_matrixPrimitive α β
      (ha₁₁.intervalIntegrable t₀ s) (ha₁₂.intervalIntegrable t₀ s)) hx₀ hx t

/-- The traceless `2 × 2` generator `[[-β / 2, 1], [α, β / 2]]` over a field `R`. -/
def planarTracelessGen {R : Type*} [Field R] (α β : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -β / 2 else 1) else (if j = 0 then α else β / 2)

/-- Unfolded `Matrix.of` definition of `Papers.arxiv_2410_08630.planarTracelessGen`. -/
theorem planarTracelessGen_def {R : Type*} [Field R] (α β : R) :
    planarTracelessGen α β = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -β / 2 else 1) else (if j = 0 then α else β / 2) := by
  rfl

@[simp, grind =]
theorem planarTracelessGen_apply {R : Type*} [Field R] (α β : R) (i j : Fin 2) :
    planarTracelessGen α β i j =
      if i = 0 then (if j = 0 then -β / 2 else 1) else (if j = 0 then α else β / 2) := by
  rfl

@[simp]
theorem trace_planarTracelessGen {R : Type*} [Field R] (α β : R) :
    (planarTracelessGen α β).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Fin.isValue,
    planarTracelessGen_apply, ↓reduceIte, one_ne_zero]
  ring

@[simp]
theorem det_planarTracelessGen {R : Type*} [Field R] [CharZero R] (α β : R) :
    (planarTracelessGen α β).det = -(4 * α + β ^ 2) / 4 := by
  rw [Matrix.det_fin_two]
  simp only [Fin.isValue, planarTracelessGen_apply, ↓reduceIte, one_ne_zero]
  have h2 : (2 : R) ≠ 0 := two_ne_zero
  have h4 : (4 : R) ≠ 0 := by norm_num
  field_simp
  ring

/-- The square of `Papers.arxiv_2410_08630.planarTracelessGen` over any characteristic-zero field
is the scalar matrix `((4 * α + β ^ 2) / 4) • 1`. -/
theorem planarTracelessGen_sq {R : Type*} [Field R] [CharZero R] (α β : R) :
    planarTracelessGen α β ^ 2 = ((4 * α + β ^ 2) / 4) • 1 := by
  have h2 : (2 : R) ≠ 0 := two_ne_zero
  have h4 : (4 : R) ≠ 0 := by norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, sq, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      planarTracelessGen_apply, ↓reduceIte, zero_ne_one, one_ne_zero, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] <;>
    field_simp <;> ring

/-- Embedding `Papers.arxiv_2410_08630.planarTracelessGen` from `ℝ` into `ℂ` via `Complex.ofReal`.
-/
theorem planarTracelessGen_map_ofReal (α β : ℝ) :
    (planarTracelessGen α β).map Complex.ofReal = planarTracelessGen (α : ℂ) (β : ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Decomposition of `Papers.arxiv_2410_08630.planarCommMatrix` into scalar-identity plus
traceless generator parts over any characteristic-zero field. -/
theorem planarCommMatrix_eq_smul_one_add {R : Type*} [Field R] [CharZero R] (α β f g : R) :
    planarCommMatrix α β f g = (f + β / 2 * g) • 1 + g • planarTracelessGen α β := by
  have h2 : (2 : R) ≠ 0 := two_ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, planarCommMatrix_apply, ↓reduceIte,
      zero_ne_one, one_ne_zero, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      planarTracelessGen_apply, smul_eq_mul] <;>
    field_simp <;> ring

/-- Factorization of `NormedSpace.exp (planarCommMatrix α β f g)` into the scalar exponential
prefactor `Real.exp (f + β / 2 * g)` and `NormedSpace.exp (g • planarTracelessGen α β)`. -/
theorem exp_planarCommMatrix_eq_exp_smul_exp (α β f g : ℝ) :
    NormedSpace.exp (planarCommMatrix α β f g) =
      Real.exp (f + β / 2 * g) • NormedSpace.exp (g • planarTracelessGen α β) := by
  have hexp1 : NormedSpace.exp ((f + β / 2 * g) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Real.exp (f + β / 2 * g) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    NormedSpace.exp_real_smul_one (A := Matrix (Fin 2) (Fin 2) ℝ) (f + β / 2 * g)
  rw [planarCommMatrix_eq_smul_one_add,
    Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _), hexp1, smul_mul_assoc,
    one_mul]

end PlanarCommFamily

end Papers.arxiv_2410_08630

end
