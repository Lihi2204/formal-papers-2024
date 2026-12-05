module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tea Martinić Bilać, Stjepan Meljanac,
   Salvatore Mignemi, "Generalized Triply Special Relativity models and their classical limit",
   arXiv:2407.10616 (v1), https://arxiv.org/abs/2407.10616v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Minkowski Metric, Lorentz Generators, and Phase-Space Invariants

This module establishes the 4-dimensional Minkowski spacetime carrier `Fin 4 → ℝ` equipped with
the signature `η = diag(-1, 1, 1, 1)`, the Minkowski bilinear and quadratic forms, the Lorentz
antisymmetric tensor `M_{μν} = x_μ p_ν - x_ν p_μ`, and the three Lorentz-invariant phase-space
coordinates `u = β² p²`, `v = α² x²`, and `z = α β (x · p)` together with their `C^∞` regularity
and exact Fréchet derivatives.

## Main declarations

- `Papers.arxiv_2407_10616.Spacetime`, `Papers.arxiv_2407_10616.PhaseSpace`: 4-dimensional
  Minkowski configuration space and its cotangent phase space `(Fin 4 → ℝ) × (Fin 4 → ℝ)`.
- `Papers.arxiv_2407_10616.minkowskiSign`, `Papers.arxiv_2407_10616.minkowskiMetric`:
  diagonal Minkowski signature `(-1, 1, 1, 1)` and metric tensor `η_{μν}`.
- `Papers.arxiv_2407_10616.minkowskiDot`, `Papers.arxiv_2407_10616.minkowskiNormSq`,
  `Papers.arxiv_2407_10616.minkowskiBilinForm`,
  `Papers.arxiv_2407_10616.minkowskiQuadraticForm`: Minkowski inner product and quadratic form.
- `Papers.arxiv_2407_10616.lorentzTensor`: antisymmetric angular-momentum/boost tensor
  `x_μ p_ν - x_ν p_μ`.
- `Papers.arxiv_2407_10616.phaseU`, `Papers.arxiv_2407_10616.phaseV`,
  `Papers.arxiv_2407_10616.phaseZ`: Lorentz-invariant phase-space coordinates `u`, `v`, `z`,
  with `ContDiff ℝ ⊤` regularity and `HasFDerivAt` formulas.

## Source correspondence

From `main.tex` (`arXiv:2407.10616v1`):
- Section 2: Minkowski metric `η_{μν} = diag(-1, 1, 1, 1)` and `M_{μν}`.
- Section 4: phase-space invariants `u = β² p²`, `v = α² x²`,
  and `z = α β x · p`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_10616

open scoped ContDiff

/-- Four-dimensional Minkowski spacetime coordinate/momentum vector `ℝ⁴`. -/
abbrev Spacetime : Type := Fin 4 → ℝ

/-- Classical relativistic phase space `T*ℝ⁴ ≅ ℝ⁴ × ℝ⁴` with coordinates `(x, p)`. -/
abbrev PhaseSpace : Type := Spacetime × Spacetime

/-- Diagonal entries `(-1, 1, 1, 1)` of the Minkowski metric `η_{μν}`. -/
def minkowskiSign : Fin 4 → ℝ := ![(-1 : ℝ), 1, 1, 1]

/-- Definitional unfolding of `minkowskiSign`. -/
theorem minkowskiSign_def : minkowskiSign = ![(-1 : ℝ), 1, 1, 1] := rfl

@[simp]
theorem minkowskiSign_zero : minkowskiSign 0 = -1 := rfl

@[simp]
theorem minkowskiSign_one : minkowskiSign 1 = 1 := rfl

@[simp]
theorem minkowskiSign_two : minkowskiSign 2 = 1 := rfl

@[simp]
theorem minkowskiSign_three : minkowskiSign 3 = 1 := rfl

/-- Each diagonal entry of `η` squares to `1`. -/
@[simp]
theorem minkowskiSign_mul_self (μ : Fin 4) : minkowskiSign μ * minkowskiSign μ = 1 := by
  fin_cases μ <;> norm_num

/-- Each diagonal entry of `η` has square `1`. -/
@[simp]
theorem minkowskiSign_sq (μ : Fin 4) : minkowskiSign μ ^ 2 = 1 := by
  rw [sq, minkowskiSign_mul_self]

/-- Every diagonal entry of `η` is nonzero. -/
theorem minkowskiSign_ne_zero (μ : Fin 4) : minkowskiSign μ ≠ 0 := by
  fin_cases μ <;> norm_num

/-- Minkowski metric tensor `η_{μν} = diag(-1, 1, 1, 1)`. -/
def minkowskiMetric (μ ν : Fin 4) : ℝ :=
  if μ = ν then minkowskiSign μ else 0

/-- Definitional unfolding of `minkowskiMetric`. -/
theorem minkowskiMetric_def (μ ν : Fin 4) :
    minkowskiMetric μ ν = if μ = ν then minkowskiSign μ else 0 :=
  rfl

@[simp]
theorem minkowskiMetric_self (μ : Fin 4) : minkowskiMetric μ μ = minkowskiSign μ := by
  simp [minkowskiMetric]

@[simp]
theorem minkowskiMetric_of_ne {μ ν : Fin 4} (h : μ ≠ ν) : minkowskiMetric μ ν = 0 := by
  simp [minkowskiMetric, h]

/-- Symmetry `η_{μν} = η_{νμ}` of the Minkowski metric tensor. -/
theorem minkowskiMetric_symm (μ ν : Fin 4) : minkowskiMetric μ ν = minkowskiMetric ν μ := by
  rcases eq_or_ne μ ν with rfl | h
  · rfl
  · rw [minkowskiMetric_of_ne h, minkowskiMetric_of_ne h.symm]

/-- Contraction of `minkowskiMetric μ α` against a vector `v α` on the left. -/
@[simp]
theorem sum_minkowskiMetric_mul_left (μ : Fin 4) (v : Fin 4 → ℝ) :
    (∑ α : Fin 4, minkowskiMetric μ α * v α) = minkowskiSign μ * v μ := by
  simp [minkowskiMetric]

/-- Contraction of `minkowskiMetric α ν` against a vector `v α` on the right. -/
@[simp]
theorem sum_minkowskiMetric_mul_right (ν : Fin 4) (v : Fin 4 → ℝ) :
    (∑ α : Fin 4, v α * minkowskiMetric α ν) = minkowskiSign ν * v ν := by
  simp [minkowskiMetric, mul_comm]

/-- Minkowski inner product `x · y = ∑ μ, η_{μμ} x_μ y_μ`. -/
def minkowskiDot (x y : Spacetime) : ℝ :=
  ∑ μ : Fin 4, minkowskiSign μ * x μ * y μ

/-- Definitional unfolding of `minkowskiDot`. -/
theorem minkowskiDot_def (x y : Spacetime) :
    minkowskiDot x y = ∑ μ : Fin 4, minkowskiSign μ * x μ * y μ :=
  rfl

/-- Symmetry `x · y = y · x` of the Minkowski inner product. -/
theorem minkowskiDot_symm (x y : Spacetime) : minkowskiDot x y = minkowskiDot y x := by
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

@[simp]
theorem minkowskiDot_zero_left (y : Spacetime) : minkowskiDot 0 y = 0 := by
  simp [minkowskiDot]

@[simp]
theorem minkowskiDot_zero_right (x : Spacetime) : minkowskiDot x 0 = 0 := by
  simp [minkowskiDot]

/-- Left additivity of the Minkowski inner product. -/
theorem minkowskiDot_add_left (x₁ x₂ y : Spacetime) :
    minkowskiDot (x₁ + x₂) y = minkowskiDot x₁ y + minkowskiDot x₂ y := by
  simp only [minkowskiDot, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

/-- Right additivity of the Minkowski inner product. -/
theorem minkowskiDot_add_right (x y₁ y₂ : Spacetime) :
    minkowskiDot x (y₁ + y₂) = minkowskiDot x y₁ + minkowskiDot x y₂ := by
  rw [minkowskiDot_symm, minkowskiDot_add_left, minkowskiDot_symm y₁ x, minkowskiDot_symm y₂ x]

/-- Left homogeneity of the Minkowski inner product. -/
theorem minkowskiDot_smul_left (c : ℝ) (x y : Spacetime) :
    minkowskiDot (c • x) y = c * minkowskiDot x y := by
  simp only [minkowskiDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

/-- Right homogeneity of the Minkowski inner product. -/
theorem minkowskiDot_smul_right (c : ℝ) (x y : Spacetime) :
    minkowskiDot x (c • y) = c * minkowskiDot x y := by
  rw [minkowskiDot_symm, minkowskiDot_smul_left, minkowskiDot_symm]

@[simp]
theorem minkowskiDot_neg_left (x y : Spacetime) :
    minkowskiDot (-x) y = -minkowskiDot x y := by
  simpa using minkowskiDot_smul_left (-1) x y

@[simp]
theorem minkowskiDot_neg_right (x y : Spacetime) :
    minkowskiDot x (-y) = -minkowskiDot x y := by
  simpa using minkowskiDot_smul_right (-1) x y

/-- Left subtraction law for the Minkowski inner product. -/
theorem minkowskiDot_sub_left (x₁ x₂ y : Spacetime) :
    minkowskiDot (x₁ - x₂) y = minkowskiDot x₁ y - minkowskiDot x₂ y := by
  rw [sub_eq_add_neg, minkowskiDot_add_left, minkowskiDot_neg_left, sub_eq_add_neg]

/-- Right subtraction law for the Minkowski inner product. -/
theorem minkowskiDot_sub_right (x y₁ y₂ : Spacetime) :
    minkowskiDot x (y₁ - y₂) = minkowskiDot x y₁ - minkowskiDot x y₂ := by
  rw [sub_eq_add_neg, minkowskiDot_add_right, minkowskiDot_neg_right, sub_eq_add_neg]

/-- Minkowski inner product as a bundled `ℝ`-bilinear form on `Spacetime`. -/
def minkowskiBilinForm : LinearMap.BilinForm ℝ Spacetime :=
  LinearMap.mk₂ ℝ minkowskiDot
    minkowskiDot_add_left minkowskiDot_smul_left
    minkowskiDot_add_right minkowskiDot_smul_right

@[simp]
theorem minkowskiBilinForm_apply (x y : Spacetime) :
    minkowskiBilinForm x y = minkowskiDot x y :=
  rfl

/-- Minkowski Lorentzian squared norm `x² = x · x = -x₀² + x₁² + x₂² + x₃²`. -/
def minkowskiNormSq (x : Spacetime) : ℝ :=
  minkowskiDot x x

/-- Definitional unfolding of `minkowskiNormSq`. -/
theorem minkowskiNormSq_def (x : Spacetime) : minkowskiNormSq x = minkowskiDot x x :=
  rfl

@[simp]
theorem minkowskiNormSq_zero : minkowskiNormSq 0 = 0 := by
  simp [minkowskiNormSq]

/-- Quadratic scaling of `minkowskiNormSq`. -/
@[simp]
theorem minkowskiNormSq_smul (c : ℝ) (x : Spacetime) :
    minkowskiNormSq (c • x) = c ^ 2 * minkowskiNormSq x := by
  simp only [minkowskiNormSq, minkowskiDot_smul_left, minkowskiDot_smul_right]
  ring

/-- Polarization identity for `minkowskiNormSq`. -/
theorem minkowskiNormSq_add (x y : Spacetime) :
    minkowskiNormSq (x + y) =
      minkowskiNormSq x + 2 * minkowskiDot x y + minkowskiNormSq y := by
  simp only [minkowskiNormSq, minkowskiDot_add_left, minkowskiDot_add_right,
    minkowskiDot_symm y x]
  ring

/-- Subtraction polarization identity for `minkowskiNormSq`. -/
theorem minkowskiNormSq_sub (x y : Spacetime) :
    minkowskiNormSq (x - y) =
      minkowskiNormSq x - 2 * minkowskiDot x y + minkowskiNormSq y := by
  rw [sub_eq_add_neg, minkowskiNormSq_add, minkowskiDot_neg_right]
  simp only [minkowskiNormSq, minkowskiDot_neg_left, minkowskiDot_neg_right, neg_neg]
  ring

/-- Minkowski squared norm as a bundled `QuadraticForm ℝ Spacetime`. -/
def minkowskiQuadraticForm : QuadraticForm ℝ Spacetime where
  toFun := minkowskiNormSq
  toFun_smul c x := by rw [minkowskiNormSq_smul, smul_eq_mul, sq]
  exists_companion' := ⟨(2 : ℝ) • minkowskiBilinForm, fun x y ↦ by
    simp only [LinearMap.smul_apply, minkowskiBilinForm_apply, smul_eq_mul, minkowskiNormSq_add]
    ring⟩

@[simp]
theorem minkowskiQuadraticForm_apply (x : Spacetime) :
    minkowskiQuadraticForm x = minkowskiNormSq x :=
  rfl

/-- Classical Lorentz generator `M_{μν}(x, p) = x_μ p_ν - x_ν p_μ`. -/
def lorentzTensor (x p : Spacetime) (μ ν : Fin 4) : ℝ :=
  x μ * p ν - x ν * p μ

/-- Definitional unfolding of `lorentzTensor`. -/
theorem lorentzTensor_def (x p : Spacetime) (μ ν : Fin 4) :
    lorentzTensor x p μ ν = x μ * p ν - x ν * p μ :=
  rfl

/-- Antisymmetry `M_{νμ} = -M_{μν}` of the classical Lorentz tensor. -/
theorem lorentzTensor_antisymm (x p : Spacetime) (μ ν : Fin 4) :
    lorentzTensor x p ν μ = -lorentzTensor x p μ ν := by
  simp only [lorentzTensor]
  ring

@[simp]
theorem lorentzTensor_self (x p : Spacetime) (μ : Fin 4) :
    lorentzTensor x p μ μ = 0 := by
  simp [lorentzTensor]

/-- Phase-space invariant `u(x, p) = β² p²`. -/
def phaseU (β : ℝ) (w : PhaseSpace) : ℝ :=
  β ^ 2 * minkowskiNormSq w.2

/-- Phase-space invariant `v(x, p) = α² x²`. -/
def phaseV (α : ℝ) (w : PhaseSpace) : ℝ :=
  α ^ 2 * minkowskiNormSq w.1

/-- Phase-space invariant `z(x, p) = α β (x · p)`. -/
def phaseZ (α β : ℝ) (w : PhaseSpace) : ℝ :=
  α * β * minkowskiDot w.1 w.2

/-- Definitional unfolding of `phaseU`. -/
theorem phaseU_def (β : ℝ) (w : PhaseSpace) :
    phaseU β w = β ^ 2 * minkowskiNormSq w.2 :=
  rfl

/-- Definitional unfolding of `phaseV`. -/
theorem phaseV_def (α : ℝ) (w : PhaseSpace) :
    phaseV α w = α ^ 2 * minkowskiNormSq w.1 :=
  rfl

/-- Definitional unfolding of `phaseZ`. -/
theorem phaseZ_def (α β : ℝ) (w : PhaseSpace) :
    phaseZ α β w = α * β * minkowskiDot w.1 w.2 :=
  rfl

/-- The Minkowski inner product is smooth (`C^∞`) on `Spacetime × Spacetime`. -/
theorem contDiff_minkowskiDot :
    ContDiff ℝ ⊤ (fun q : Spacetime × Spacetime ↦ minkowskiDot q.1 q.2) := by
  unfold minkowskiDot
  refine ContDiff.sum fun μ _ ↦ ?_
  have h1 : ContDiff ℝ ⊤ (fun q : Spacetime × Spacetime ↦ q.1 μ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).contDiff.comp
      contDiff_fst
  have h2 : ContDiff ℝ ⊤ (fun q : Spacetime × Spacetime ↦ q.2 μ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).contDiff.comp
      contDiff_snd
  exact (contDiff_const.mul h1).mul h2

/-- The Minkowski squared norm is smooth (`C^∞`) on `Spacetime`. -/
theorem contDiff_minkowskiNormSq : ContDiff ℝ ⊤ minkowskiNormSq :=
  contDiff_minkowskiDot.comp (contDiff_id.prodMk contDiff_id)

/-- The phase-space invariant `u = β² p²` is smooth (`C^∞`). -/
theorem contDiff_phaseU (β : ℝ) : ContDiff ℝ ⊤ (phaseU β) :=
  contDiff_const.mul (contDiff_minkowskiNormSq.comp contDiff_snd)

/-- The phase-space invariant `v = α² x²` is smooth (`C^∞`). -/
theorem contDiff_phaseV (α : ℝ) : ContDiff ℝ ⊤ (phaseV α) :=
  contDiff_const.mul (contDiff_minkowskiNormSq.comp contDiff_fst)

/-- The phase-space invariant `z = α β (x · p)` is smooth (`C^∞`). -/
theorem contDiff_phaseZ (α β : ℝ) : ContDiff ℝ ⊤ (phaseZ α β) :=
  contDiff_const.mul contDiff_minkowskiDot

/-- Continuous linear functional `(dx, dp) ↦ minkowskiDot a dx + minkowskiDot b dp`. -/
def minkowskiPairCLM (a b : Spacetime) : PhaseSpace →L[ℝ] ℝ :=
  ∑ μ : Fin 4,
    ((minkowskiSign μ * a μ) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).comp
          (ContinuousLinearMap.fst ℝ Spacetime Spacetime)) +
      (minkowskiSign μ * b μ) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).comp
          (ContinuousLinearMap.snd ℝ Spacetime Spacetime)))

@[simp]
theorem minkowskiPairCLM_apply (a b dx dp : Spacetime) :
    minkowskiPairCLM a b (dx, dp) = minkowskiDot a dx + minkowskiDot b dp := by
  simp only [minkowskiPairCLM, FunLike.coe_sum, Finset.sum_apply,
    add_apply, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.proj_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, minkowskiDot]
  rfl

/-- Fréchet derivative of `minkowskiDot` on `Spacetime × Spacetime`. -/
theorem hasFDerivAt_minkowskiDot (x p : Spacetime) :
    HasFDerivAt (fun q : Spacetime × Spacetime ↦ minkowskiDot q.1 q.2)
      (minkowskiPairCLM p x) (x, p) := by
  have hterm : ∀ μ ∈ (Finset.univ : Finset (Fin 4)), HasFDerivAt
      (fun q : Spacetime × Spacetime ↦ minkowskiSign μ * q.1 μ * q.2 μ)
      ((minkowskiSign μ * p μ) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).comp
            (ContinuousLinearMap.fst ℝ Spacetime Spacetime)) +
        (minkowskiSign μ * x μ) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).comp
            (ContinuousLinearMap.snd ℝ Spacetime Spacetime)))
      (x, p) := by
    intro μ _
    have h1 : HasFDerivAt (fun q : Spacetime × Spacetime ↦ q.1 μ)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).comp
          (ContinuousLinearMap.fst ℝ Spacetime Spacetime)) (x, p) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).comp
        (ContinuousLinearMap.fst ℝ Spacetime Spacetime)).hasFDerivAt
    have h2 : HasFDerivAt (fun q : Spacetime × Spacetime ↦ q.2 μ)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).comp
          (ContinuousLinearMap.snd ℝ Spacetime Spacetime)) (x, p) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).comp
        (ContinuousLinearMap.snd ℝ Spacetime Spacetime)).hasFDerivAt
    have hmul := (h1.const_mul (minkowskiSign μ)).mul h2
    have hderiv :
        ((minkowskiSign μ * p μ) •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).comp
              (ContinuousLinearMap.fst ℝ Spacetime Spacetime)) +
          (minkowskiSign μ * x μ) •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).comp
              (ContinuousLinearMap.snd ℝ Spacetime Spacetime))) =
          ((minkowskiSign μ * (x, p).1 μ) •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).comp
                (ContinuousLinearMap.snd ℝ Spacetime Spacetime)) +
            (x, p).2 μ • minkowskiSign μ •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).comp
                (ContinuousLinearMap.fst ℝ Spacetime Spacetime))) := by
      refine DFunLike.ext _ _ fun ⟨dx, dp⟩ ↦ ?_
      simp only [add_apply, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hderiv]
    exact hmul
  have hsum := HasFDerivAt.sum hterm
  have hderiv : minkowskiPairCLM p x =
      ∑ i : Fin 4,
        ((minkowskiSign i * p i) •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp
              (ContinuousLinearMap.fst ℝ Spacetime Spacetime)) +
          (minkowskiSign i * x i) •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp
              (ContinuousLinearMap.snd ℝ Spacetime Spacetime))) :=
    rfl
  rw [hderiv]
  exact hsum

/-- Directional Fréchet derivative of `phaseU` at `(x, p)`. -/
theorem hasFDerivAt_phaseU (β : ℝ) (x p : Spacetime) :
    HasFDerivAt (phaseU β)
      ((2 * β ^ 2) • minkowskiPairCLM 0 p) (x, p) := by
  have h1 : HasFDerivAt (fun q : PhaseSpace ↦ q.2)
      (ContinuousLinearMap.snd ℝ Spacetime Spacetime) (x, p) := hasFDerivAt_snd
  have h2 := ((hasFDerivAt_minkowskiDot p p).comp (x, p) (h1.prodMk h1)).const_mul (β ^ 2)
  have hderiv : ((2 * β ^ 2) • minkowskiPairCLM 0 p) =
      β ^ 2 • (minkowskiPairCLM p p).comp
        ((ContinuousLinearMap.snd ℝ Spacetime Spacetime).prod
          (ContinuousLinearMap.snd ℝ Spacetime Spacetime)) := by
    refine DFunLike.ext _ _ fun ⟨dx, dp⟩ ↦ ?_
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      minkowskiPairCLM_apply, minkowskiDot_zero_left, smul_eq_mul]
    change 2 * β ^ 2 * (0 + minkowskiDot p dp) =
      β ^ 2 * (minkowskiDot p dp + minkowskiDot p dp)
    ring
  rw [hderiv]
  exact h2

/-- Directional Fréchet derivative of `phaseV` at `(x, p)`. -/
theorem hasFDerivAt_phaseV (α : ℝ) (x p : Spacetime) :
    HasFDerivAt (phaseV α)
      ((2 * α ^ 2) • minkowskiPairCLM x 0) (x, p) := by
  have h1 : HasFDerivAt (fun q : PhaseSpace ↦ q.1)
      (ContinuousLinearMap.fst ℝ Spacetime Spacetime) (x, p) := hasFDerivAt_fst
  have h2 := ((hasFDerivAt_minkowskiDot x x).comp (x, p) (h1.prodMk h1)).const_mul (α ^ 2)
  have hderiv : ((2 * α ^ 2) • minkowskiPairCLM x 0) =
      α ^ 2 • (minkowskiPairCLM x x).comp
        ((ContinuousLinearMap.fst ℝ Spacetime Spacetime).prod
          (ContinuousLinearMap.fst ℝ Spacetime Spacetime)) := by
    refine DFunLike.ext _ _ fun ⟨dx, dp⟩ ↦ ?_
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      minkowskiPairCLM_apply, minkowskiDot_zero_left, smul_eq_mul]
    change 2 * α ^ 2 * (minkowskiDot x dx + 0) =
      α ^ 2 * (minkowskiDot x dx + minkowskiDot x dx)
    ring
  rw [hderiv]
  exact h2

/-- Directional Fréchet derivative of `phaseZ` at `(x, p)`. -/
theorem hasFDerivAt_phaseZ (α β : ℝ) (x p : Spacetime) :
    HasFDerivAt (phaseZ α β)
      ((α * β) • minkowskiPairCLM p x) (x, p) :=
  (hasFDerivAt_minkowskiDot x p).const_mul (α * β)

end Papers.arxiv_2407_10616

end
