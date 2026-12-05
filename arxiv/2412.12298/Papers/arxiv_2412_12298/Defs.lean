module

/- Source paper attribution (adapted work):
Adapted from Kateryna Nechyporenko, Peter Ashwin, and Krasimira Tsaneva-Atanasova,
"A Novel Route to Oscillations via non-central SNICeroclinic Bifurcation: Unfolding the
Separatrix Loop Between a Saddle-Node and a Saddle", arXiv:2412.12298
(https://arxiv.org/abs/2412.12298; SIAM J. Appl. Dyn. Syst., DOI: 10.1137/24m1719438).
Copyright © 2024–2026 Kateryna Nechyporenko, Peter Ashwin, and Krasimira Tsaneva-Atanasova.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
This Lean 4 formalization is an AI-generated adapted work, provided without warranties
(see Section 5 of CC BY 4.0), and does not imply endorsement by the original authors. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Dynamics.Flow.Stable

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Normed.Module.Complexification
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Dynamics.Flow.Basic

/-!
# Foundations for Non-Central SNICeroclinic Bifurcations

Core definitions, spectral and planar Jacobian criteria, time-reversal duality, Table 1
classification, and 1D interval contraction/escape lemmas for Nechyporenko, Ashwin, and
Tsaneva-Atanasova, *A Novel Route to Oscillations via non-central SNICeroclinic Bifurcation:
Unfolding the Separatrix Loop Between a Saddle-Node and a Saddle* (arXiv:2412.12298).

## Main declarations

- **Planar Euclidean helpers**: `vec2`, `mat2x2CLM`, `mat2x2CLM_charpoly`,
  `charpoly_eq_of_hasFDerivAt_mat2x2`.
- **General SNICeroclinic loop (Section 3.1 & Section 5.1)**: `IsFlowOf`, `IsFlowOfOn`,
  `IsSimpleZeroEigenvalue`, `IsStableNonCentralSpectrum`, `IsUnstableNonCentralSpectrum`,
  `HasNonzeroQuadraticCenter`, `IsGenericSaddleNode`, `IsHyperbolicSaddle`,
  `exists_dichotomy_dim_split_of_isHyperbolicSaddle`, `heteroclinicGamma1`,
  `heteroclinicGamma2`, `heteroclinicContour`, `IsNonCentralArrival`,
  `IsSniceroclinicLoop`, `IsNonCentralSniceroclinicLoop`.
- **Planar specialization, Table 1, duality, and unfolding (Section 2 & 3.2)**:
  `IsPlanarSaddleNode`, `IsPlanarHyperbolicSaddle`, `isPlanarSaddleNode_of_mat2x2`,
  `isPlanarHyperbolicSaddle_of_mat2x2`, `SniceroclinicType`, `classifyType`,
  `SniceroclinicType.reverse`, `classifyType_neg`, `IsMelnikovAdjoint`,
  `HasMelnikovSplitting`, `IsPlanarSniceroclinicUnfolding`.
- **1D interval contraction & escape**: `existsUnique_fixedPt_of_mapsTo_lipschitzOnWith_Icc`,
  `no_fixedPt_and_escape_left_of_lt_left`, `no_fixedPt_and_escape_right_of_gt_right`.

## Source correspondence

Corresponds to `main-rev.tex`:
- Section 2, Table 1 (`\label{tab:cases}`): `SniceroclinicType`, `classifyType`,
  `SniceroclinicType.reverse`, `classifyType_neg`.
- Section 3.1 (`H1*`–`H5*`): `IsFlowOf`, `IsFlowOfOn`, `IsSimpleZeroEigenvalue`,
  `IsStableNonCentralSpectrum`, `IsUnstableNonCentralSpectrum`, `HasNonzeroQuadraticCenter`,
  `IsGenericSaddleNode`, `IsHyperbolicSaddle`, `heteroclinicGamma1`, `heteroclinicGamma2`,
  `heteroclinicContour`, `IsNonCentralArrival`, `IsSniceroclinicLoop`,
  `IsNonCentralSniceroclinicLoop`.
- Section 3.2 (`H1`–`H6`): `IsPlanarSaddleNode`, `IsPlanarHyperbolicSaddle`,
  `isPlanarSaddleNode_of_mat2x2`, `isPlanarHyperbolicSaddle_of_mat2x2`,
  `IsPlanarSniceroclinicUnfolding`.
- Section 5.1: `exists_dichotomy_dim_split_of_isHyperbolicSaddle`.

-/

@[expose] public section

namespace Papers.arxiv_2412_12298

open Filter Function Metric Set Topology
open scoped Asymptotics InnerProductSpace NNReal Polynomial

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-! ### Planar Euclidean helpers on `EuclideanSpace ℝ (Fin 2)` -/
section PlanarEuclidean
/-- Construct a vector `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def vec2 (x y : ℝ) : E₂ := !₂[x, y]
lemma vec2_def (x y : ℝ) : vec2 x y = !₂[x, y] := rfl
@[simp] theorem vec2_apply_zero (x y : ℝ) : vec2 x y 0 = x := rfl
@[simp] theorem vec2_apply_one (x y : ℝ) : vec2 x y 1 = y := rfl
@[simp] theorem vec2_zero : vec2 0 0 = (0 : E₂) := by ext i; fin_cases i <;> simp
/-- Two `vec2` vectors are equal if their coordinates agree. -/
theorem vec2_ext {x₁ y₁ x₂ y₂ : ℝ} (hx : x₁ = x₂) (hy : y₁ = y₂) :
    vec2 x₁ y₁ = vec2 x₂ y₂ := by rw [hx, hy]
@[simp] theorem vec2_ext_iff {x₁ y₁ x₂ y₂ : ℝ} :
    vec2 x₁ y₁ = vec2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (fun v : E₂ ↦ v 0) h,
      by simpa using congrArg (fun v : E₂ ↦ v 1) h⟩, fun ⟨hx, hy⟩ ↦ vec2_ext hx hy⟩
@[simp] theorem vec2_add (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by ext i; fin_cases i <;> simp
@[simp] theorem vec2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by ext i; fin_cases i <;> simp
@[simp] theorem vec2_smul (c x y : ℝ) :
    c • vec2 x y = vec2 (c * x) (c * y) := by ext i; fin_cases i <;> simp
@[simp] theorem vec2_neg (x y : ℝ) : -vec2 x y = vec2 (-x) (-y) := by ext i; fin_cases i <;> simp
@[simp] theorem vec2_eta (v : E₂) : vec2 (v 0) (v 1) = v := by ext i; fin_cases i <;> simp

/-- Smoothness (`ContDiff`) of `z ↦ vec2 (g₁ z) (g₂ z)` from smooth coordinates. -/
theorem contDiff_vec2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {g₁ g₂ : F → ℝ} (hg₁ : ContDiff ℝ n g₁) (hg₂ : ContDiff ℝ n g₂) :
    ContDiff ℝ n (fun z ↦ vec2 (g₁ z) (g₂ z)) :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv).contDiff.comp
    (contDiff_pi.mpr fun i ↦ by fin_cases i <;> assumption)

/-- Local smoothness (`ContDiffAt`) of `z ↦ vec2 (g₁ z) (g₂ z)` from smooth coordinates. -/
theorem contDiffAt_vec2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {g₁ g₂ : F → ℝ} {z₀ : F}
    (hg₁ : ContDiffAt ℝ n g₁ z₀) (hg₂ : ContDiffAt ℝ n g₂ z₀) :
    ContDiffAt ℝ n (fun z ↦ vec2 (g₁ z) (g₂ z)) z₀ :=
  (((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv).contDiff.contDiffAt
    ).comp z₀ (contDiffAt_pi.mpr fun i ↦ by fin_cases i <;> assumption)

/-- The `2 × 2` continuous linear operator `v ↦ vec2 (a * v 0 + b * v 1) (c * v 0 + d * v 1)`. -/
noncomputable def mat2x2CLM (a b c d : ℝ) : E₂ →L[ℝ] E₂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ vec2 (a * v 0 + b * v 1) (c * v 0 + d * v 1)
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring }
lemma mat2x2CLM_def (a b c d : ℝ) (v : E₂) :
    mat2x2CLM a b c d v = vec2 (a * v 0 + b * v 1) (c * v 0 + d * v 1) := rfl
@[simp] theorem mat2x2CLM_apply (a b c d : ℝ) (v : E₂) :
    mat2x2CLM a b c d v = vec2 (a * v 0 + b * v 1) (c * v 0 + d * v 1) := rfl
@[simp] theorem mat2x2CLM_neg (a b c d : ℝ) :
    -mat2x2CLM a b c d = mat2x2CLM (-a) (-b) (-c) (-d) := by
  ext v i; fin_cases i <;> simp <;> ring

/-- Characteristic polynomial of `mat2x2CLM a b c d`: `X² - (a + d) X + (a d - b c)`. -/
theorem mat2x2CLM_charpoly (a b c d : ℝ) :
    ((mat2x2CLM a b c d : E₂ →L[ℝ] E₂) : E₂ →ₗ[ℝ] E₂).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (a + d) * Polynomial.X + Polynomial.C (a * d - b * c) := by
  let basis₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.charpoly_toMatrix _ basis₂, Matrix.charpoly, Matrix.det_fin_two]
  have hM : ∀ i j : Fin 2, LinearMap.toMatrix basis₂ basis₂
      ((mat2x2CLM a b c d : E₂ →L[ℝ] E₂) : E₂ →ₗ[ℝ] E₂) i j =
      match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [basis₂, LinearMap.toMatrix_apply]
  rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide), Matrix.charmatrix_apply_ne _ _ _ (by decide),
    hM 0 0, hM 0 1, hM 1 0, hM 1 1]
  simp only [map_add, map_sub, map_mul]; ring

/-- Characteristic polynomial of `fderiv ℝ f p` when `HasFDerivAt f (mat2x2CLM a b c d) p`. -/
theorem charpoly_eq_of_hasFDerivAt_mat2x2 {f : E₂ → E₂} {p : E₂} {a b c d : ℝ}
    (hf : HasFDerivAt f (mat2x2CLM a b c d) p) :
    ((fderiv ℝ f p : E₂ →L[ℝ] E₂) : E₂ →ₗ[ℝ] E₂).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (a + d) * Polynomial.X + Polynomial.C (a * d - b * c) := by
  rw [hf.fderiv, mat2x2CLM_charpoly]

end PlanarEuclidean

/-! ### General finite-dimensional predicates (Section 3.1 H1*–H5* and Section 5.1) -/
section FlowCompatibility
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real flow `φ : Flow ℝ E` is generated by `f : E → E`. -/
def IsFlowOf (φ : Flow ℝ E) (f : E → E) : Prop :=
  ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t
lemma isFlowOf_def (φ : Flow ℝ E) (f : E → E) :
    IsFlowOf φ f = ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t := rfl
@[simp] theorem isFlowOf_iff {φ : Flow ℝ E} {f : E → E} :
    IsFlowOf φ f ↔ ∀ x t, HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t := Iff.rfl

/-- Time reversal negates the generating vector field of a flow. -/
theorem IsFlowOf.reverse {φ : Flow ℝ E} {f : E → E} (hφ : IsFlowOf φ f) :
    IsFlowOf φ.reverse (-f) := fun x t ↦ by
  have hcomp : HasDerivAt ((fun s ↦ φ s x) ∘ fun s ↦ -s) ((-1 : ℝ) • f (φ (-t) x)) t :=
    (hφ x (-t)).scomp t (hasDerivAt_neg t)
  simpa only [Function.comp_def, Flow.reverse_apply, neg_one_smul, Pi.neg_apply] using hcomp

theorem isFlowOf_reverse_iff {φ : Flow ℝ E} {f : E → E} :
    IsFlowOf φ.reverse (-f) ↔ IsFlowOf φ f :=
  ⟨fun h ↦ by simpa only [Flow.reverse_reverse, neg_neg] using h.reverse, fun h ↦ h.reverse⟩

/-- Neighborhood-scoped flow compatibility: `U` is open and `φ` has velocity `f` at `t = 0` on `U`
(hence along every orbit segment remaining in `U`, allowing polynomial or rational vector fields
with finite-time blowup or poles outside `U`). -/
def IsFlowOfOn (U : Set E) (φ : Flow ℝ E) (f : E → E) : Prop :=
  IsOpen U ∧ ∀ x ∈ U, HasDerivAt (fun s ↦ φ s x) (f x) 0
lemma isFlowOfOn_def (U : Set E) (φ : Flow ℝ E) (f : E → E) :
    IsFlowOfOn U φ f = (IsOpen U ∧ ∀ x ∈ U, HasDerivAt (fun s ↦ φ s x) (f x) 0) := rfl
@[simp] theorem isFlowOfOn_iff {U : Set E} {φ : Flow ℝ E} {f : E → E} :
    IsFlowOfOn U φ f ↔ IsOpen U ∧ ∀ x ∈ U, HasDerivAt (fun s ↦ φ s x) (f x) 0 := Iff.rfl

/-- Along any time `t` with `φ t x ∈ U`, `IsFlowOfOn U φ f` gives
`HasDerivAt (φ · x) (f (φ t x)) t`. -/
theorem IsFlowOfOn.hasDerivAt {U : Set E} {φ : Flow ℝ E} {f : E → E}
    (hU : IsFlowOfOn U φ f) {x : E} {t : ℝ} (ht : φ t x ∈ U) :
    HasDerivAt (fun s ↦ φ s x) (f (φ t x)) t := by
  let g : ℝ → ℝ := fun s ↦ s - t
  have h0 : HasDerivAt (fun r ↦ φ r (φ t x)) (f (φ t x)) (g t) := by
    simpa only [g, sub_self] using hU.2 (φ t x) ht
  have hsub : HasDerivAt g 1 t := (hasDerivAt_id' t).sub_const t
  have hcomp : HasDerivAt ((fun r ↦ φ r (φ t x)) ∘ g) ((1 : ℝ) • f (φ t x)) t :=
    h0.scomp t hsub
  rw [one_smul] at hcomp
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  simp [g, ← φ.map_add, sub_add_cancel]

/-- Every global flow of `f` satisfies `IsFlowOfOn U φ f` on any open set `U`. -/
theorem IsFlowOf.isFlowOfOn {φ : Flow ℝ E} {f : E → E} (hφ : IsFlowOf φ f) {U : Set E}
    (hopen : IsOpen U) : IsFlowOfOn U φ f :=
  ⟨hopen, fun x _ ↦ by simpa [φ.map_zero_apply] using hφ x 0⟩

/-- Equivalence between `IsFlowOf φ f` and `IsFlowOfOn Set.univ φ f`. -/
theorem isFlowOfOn_univ_iff {φ : Flow ℝ E} {f : E → E} :
    IsFlowOfOn Set.univ φ f ↔ IsFlowOf φ f :=
  ⟨fun h x t ↦ h.hasDerivAt (Set.mem_univ (φ t x)), fun h ↦ h.isFlowOfOn isOpen_univ⟩

/-- Time reversal negates the generating vector field on `U`. -/
theorem IsFlowOfOn.reverse {U : Set E} {φ : Flow ℝ E} {f : E → E} (hU : IsFlowOfOn U φ f) :
    IsFlowOfOn U φ.reverse (-f) :=
  ⟨hU.1, fun x hx ↦ by
    have h0 : HasDerivAt (fun s ↦ φ s x) (f x) (-0) := by
      simpa only [neg_zero] using hU.2 x hx
    have hcomp : HasDerivAt ((fun s ↦ φ s x) ∘ fun s ↦ -s) ((-1 : ℝ) • f x) 0 :=
      h0.scomp 0 (hasDerivAt_neg (0 : ℝ))
    simpa only [Function.comp_def, Flow.reverse_apply, neg_one_smul, Pi.neg_apply] using hcomp⟩

theorem isFlowOfOn_reverse_iff {U : Set E} {φ : Flow ℝ E} {f : E → E} :
    IsFlowOfOn U φ.reverse (-f) ↔ IsFlowOfOn U φ f :=
  ⟨fun h ↦ by simpa only [Flow.reverse_reverse, neg_neg] using h.reverse, fun h ↦ h.reverse⟩
end FlowCompatibility

section SpectralAndGenericPredicates

private lemma charpoly_neg_linearMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] E) :
    (-f).charpoly = (-1 : ℝ) ^ Module.finrank ℝ E • f.charpoly.comp (-Polynomial.X) := by
  let bas := Module.Free.chooseBasis ℝ E
  rw [← LinearMap.charpoly_toMatrix (-f) bas, ← LinearMap.charpoly_toMatrix f bas, map_neg,
    Module.finrank_eq_card_chooseBasisIndex]
  set M := LinearMap.toMatrix bas bas f
  have hmat : (-M).charmatrix = -(M.charmatrix.map (Polynomial.compRingHom (-Polynomial.X))) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix_apply_eq, sub_neg_eq_add, add_comm]
    · simp [Matrix.charmatrix_apply_ne _ _ _ hij]
  rw [Matrix.charpoly, hmat, Matrix.det_neg, ← RingHom.mapMatrix_apply,
    ((Polynomial.compRingHom (-Polynomial.X)).map_det M.charmatrix).symm,
    Polynomial.coe_compRingHom, ← Matrix.charpoly, Polynomial.smul_eq_C_mul]
  simp only [map_pow, map_neg, map_one]

private lemma aeval_charpoly_neg_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →L[ℝ] E) (μ : ℂ) :
    Polynomial.aeval μ ((-A : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 ↔
      Polynomial.aeval (-μ) (A : E →ₗ[ℝ] E).charpoly = 0 := by
  have hneg : ((-A : E →L[ℝ] E) : E →ₗ[ℝ] E) = -(A : E →ₗ[ℝ] E) := rfl
  rw [hneg, charpoly_neg_linearMap, map_smul, smul_eq_zero]
  have hpow : (-1 : ℝ) ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [hpow, false_or, Polynomial.aeval_comp, map_neg, Polynomial.aeval_X]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `0` is a simple eigenvalue of `A` if `rootMultiplicity 0 A.charpoly = 1`. -/
def IsSimpleZeroEigenvalue (A : E →L[ℝ] E) : Prop :=
  Polynomial.rootMultiplicity (0 : ℝ) (A : E →ₗ[ℝ] E).charpoly = 1
lemma isSimpleZeroEigenvalue_def (A : E →L[ℝ] E) :
    IsSimpleZeroEigenvalue A = (Polynomial.rootMultiplicity (0 : ℝ) (A : E →ₗ[ℝ] E).charpoly = 1) :=
  rfl
@[simp] theorem isSimpleZeroEigenvalue_iff {A : E →L[ℝ] E} : IsSimpleZeroEigenvalue A ↔
    Polynomial.rootMultiplicity (0 : ℝ) (A : E →ₗ[ℝ] E).charpoly = 1 := Iff.rfl

/-- Negating an operator preserves having a simple zero eigenvalue. -/
theorem isSimpleZeroEigenvalue_neg_iff {A : E →L[ℝ] E} :
    IsSimpleZeroEigenvalue (-A) ↔ IsSimpleZeroEigenvalue A := by
  have hneg : ((-A : E →L[ℝ] E) : E →ₗ[ℝ] E) = -(A : E →ₗ[ℝ] E) := rfl
  simp only [isSimpleZeroEigenvalue_iff, hneg, charpoly_neg_linearMap, Polynomial.smul_eq_C_mul]
  have hunit : IsUnit ((-1 : ℝ) ^ Module.finrank ℝ E) := IsUnit.pow _ isUnit_one.neg
  have hcomp_ne : (A : E →ₗ[ℝ] E).charpoly.comp (-Polynomial.X) ≠ 0 := fun h ↦ by
    have hcomp2 := congrArg (fun q : ℝ[X] ↦ q.comp (-Polynomial.X)) h
    simp only [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg,
      Polynomial.comp_X, Polynomial.zero_comp] at hcomp2
    exact (A : E →ₗ[ℝ] E).charpoly_monic.ne_zero hcomp2
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hunit.ne_zero)
    hcomp_ne), Polynomial.rootMultiplicity_C, zero_add]
  have hcomp_eq : (A : E →ₗ[ℝ] E).charpoly.comp (-Polynomial.X) =
      (A : E →ₗ[ℝ] E).charpoly.comp (Polynomial.C (-1 : ℝ) * Polynomial.X + Polynomial.C 0) := by
    simp
  rw [hcomp_eq, Polynomial.rootMultiplicity_comp_C_mul_X_add_C _ (-1) 0 0 isUnit_one.neg]; simp

/-- Every nonzero complex root of `A.charpoly` lies in `{μ : μ.re < 0}`. -/
def IsStableNonCentralSpectrum (A : E →L[ℝ] E) : Prop :=
  ∀ μ : ℂ, Polynomial.aeval μ (A : E →ₗ[ℝ] E).charpoly = 0 → μ ≠ 0 → μ.re < 0
lemma isStableNonCentralSpectrum_def (A : E →L[ℝ] E) : IsStableNonCentralSpectrum A =
    ∀ μ : ℂ, Polynomial.aeval μ (A : E →ₗ[ℝ] E).charpoly = 0 → μ ≠ 0 → μ.re < 0 := rfl
@[simp] theorem isStableNonCentralSpectrum_iff {A : E →L[ℝ] E} : IsStableNonCentralSpectrum A ↔
    ∀ μ : ℂ, Polynomial.aeval μ (A : E →ₗ[ℝ] E).charpoly = 0 → μ ≠ 0 → μ.re < 0 := Iff.rfl

/-- Every nonzero complex root of `A.charpoly` lies in `{μ : 0 < μ.re}`. -/
def IsUnstableNonCentralSpectrum (A : E →L[ℝ] E) : Prop :=
  ∀ μ : ℂ, Polynomial.aeval μ (A : E →ₗ[ℝ] E).charpoly = 0 → μ ≠ 0 → 0 < μ.re
lemma isUnstableNonCentralSpectrum_def (A : E →L[ℝ] E) : IsUnstableNonCentralSpectrum A =
    ∀ μ : ℂ, Polynomial.aeval μ (A : E →ₗ[ℝ] E).charpoly = 0 → μ ≠ 0 → 0 < μ.re := rfl
@[simp] theorem isUnstableNonCentralSpectrum_iff {A : E →L[ℝ] E} :
    IsUnstableNonCentralSpectrum A ↔
      ∀ μ : ℂ, Polynomial.aeval μ (A : E →ₗ[ℝ] E).charpoly = 0 → μ ≠ 0 → 0 < μ.re := Iff.rfl

/-- Negating an operator swaps stable and unstable non-central spectra. -/
theorem isStableNonCentralSpectrum_neg_iff {A : E →L[ℝ] E} :
    IsStableNonCentralSpectrum (-A) ↔ IsUnstableNonCentralSpectrum A := by
  simp only [isStableNonCentralSpectrum_iff, isUnstableNonCentralSpectrum_iff,
    aeval_charpoly_neg_iff]
  exact ⟨fun h μ hμ hne ↦ by
      simpa [Complex.neg_re] using h (-μ) (by simpa using hμ) (neg_ne_zero.mpr hne),
    fun h μ hμ hne ↦ by simpa [Complex.neg_re] using h (-μ) hμ (neg_ne_zero.mpr hne)⟩
/-- Negating an operator swaps unstable and stable non-central spectra. -/
theorem isUnstableNonCentralSpectrum_neg_iff {A : E →L[ℝ] E} :
    IsUnstableNonCentralSpectrum (-A) ↔ IsStableNonCentralSpectrum A := by
  simpa using (isStableNonCentralSpectrum_neg_iff (A := -A)).symm
end SpectralAndGenericPredicates

section InnerProductPredicates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Non-degeneracy of the quadratic center term of `f` at `p`. -/
def HasNonzeroQuadraticCenter (f : E → E) (p : E) : Prop :=
  ∃ v₀ w₀ : E, v₀ ≠ 0 ∧ w₀ ≠ 0 ∧ fderiv ℝ f p v₀ = 0 ∧ (fderiv ℝ f p).adjoint w₀ = 0 ∧
    ⟪w₀, fderiv ℝ (fun x ↦ fderiv ℝ f x v₀) p v₀⟫_ℝ ≠ 0
lemma hasNonzeroQuadraticCenter_def (f : E → E) (p : E) : HasNonzeroQuadraticCenter f p =
    ∃ v₀ w₀ : E, v₀ ≠ 0 ∧ w₀ ≠ 0 ∧ fderiv ℝ f p v₀ = 0 ∧ (fderiv ℝ f p).adjoint w₀ = 0 ∧
      ⟪w₀, fderiv ℝ (fun x ↦ fderiv ℝ f x v₀) p v₀⟫_ℝ ≠ 0 := rfl
@[simp] theorem hasNonzeroQuadraticCenter_iff {f : E → E} {p : E} : HasNonzeroQuadraticCenter f p ↔
    ∃ v₀ w₀ : E, v₀ ≠ 0 ∧ w₀ ≠ 0 ∧ fderiv ℝ f p v₀ = 0 ∧ (fderiv ℝ f p).adjoint w₀ = 0 ∧
      ⟪w₀, fderiv ℝ (fun x ↦ fderiv ℝ f x v₀) p v₀⟫_ℝ ≠ 0 := Iff.rfl

/-- Negating a vector field preserves `HasNonzeroQuadraticCenter`. -/
theorem HasNonzeroQuadraticCenter.neg {f : E → E} {p : E} (h : HasNonzeroQuadraticCenter f p) :
    HasNonzeroQuadraticCenter (-f) p := by
  rcases h with ⟨v₀, w₀, hv₀, hw₀, hker, hadj, hquad⟩
  refine ⟨v₀, w₀, hv₀, hw₀, by simp [fderiv_neg, hker], by simp [fderiv_neg, hadj], ?_⟩
  have hfn : (fun x ↦ fderiv ℝ (-f) x v₀) = fun x ↦ -(fderiv ℝ f x v₀) := by
    ext x; simp [fderiv_neg]
  rw [hfn, fderiv_fun_neg]; simpa [inner_neg_right] using hquad
theorem hasNonzeroQuadraticCenter_neg_iff {f : E → E} {p : E} :
    HasNonzeroQuadraticCenter (-f) p ↔ HasNonzeroQuadraticCenter f p :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- Hypothesis **H1***: `pq₁` is a generic saddle-node equilibrium of `f`. -/
def IsGenericSaddleNode (f : E → E) (pq₁ : E) : Prop :=
  f pq₁ = 0 ∧ ContDiffAt ℝ 2 f pq₁ ∧ IsSimpleZeroEigenvalue (fderiv ℝ f pq₁) ∧
    (IsStableNonCentralSpectrum (fderiv ℝ f pq₁) ∨
      IsUnstableNonCentralSpectrum (fderiv ℝ f pq₁)) ∧ HasNonzeroQuadraticCenter f pq₁
lemma isGenericSaddleNode_def (f : E → E) (pq₁ : E) : IsGenericSaddleNode f pq₁ =
    (f pq₁ = 0 ∧ ContDiffAt ℝ 2 f pq₁ ∧ IsSimpleZeroEigenvalue (fderiv ℝ f pq₁) ∧
      (IsStableNonCentralSpectrum (fderiv ℝ f pq₁) ∨
        IsUnstableNonCentralSpectrum (fderiv ℝ f pq₁)) ∧ HasNonzeroQuadraticCenter f pq₁) := rfl
@[simp] theorem isGenericSaddleNode_iff {f : E → E} {pq₁ : E} : IsGenericSaddleNode f pq₁ ↔
    f pq₁ = 0 ∧ ContDiffAt ℝ 2 f pq₁ ∧ IsSimpleZeroEigenvalue (fderiv ℝ f pq₁) ∧
      (IsStableNonCentralSpectrum (fderiv ℝ f pq₁) ∨
        IsUnstableNonCentralSpectrum (fderiv ℝ f pq₁)) ∧ HasNonzeroQuadraticCenter f pq₁ := Iff.rfl

/-- Negating a vector field preserves `IsGenericSaddleNode`. -/
theorem IsGenericSaddleNode.neg {f : E → E} {pq₁ : E} (h : IsGenericSaddleNode f pq₁) :
    IsGenericSaddleNode (-f) pq₁ := by
  rcases h with ⟨h0, hcd, hzero, hspec, hquad⟩
  refine ⟨by simp [h0], hcd.neg, ?_, ?_, hquad.neg⟩
  · rw [fderiv_neg, isSimpleZeroEigenvalue_neg_iff]; exact hzero
  · rw [fderiv_neg, isStableNonCentralSpectrum_neg_iff, isUnstableNonCentralSpectrum_neg_iff]
    exact hspec.symm
theorem isGenericSaddleNode_neg_iff {f : E → E} {pq₁ : E} :
    IsGenericSaddleNode (-f) pq₁ ↔ IsGenericSaddleNode f pq₁ :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- Hypothesis **H2***: `p₂` is a hyperbolic saddle equilibrium of `f`. -/
def IsHyperbolicSaddle (f : E → E) (p₂ : E) : Prop :=
  f p₂ = 0 ∧ ContDiffAt ℝ 1 f p₂ ∧
    (∀ μ : ℂ, Polynomial.aeval μ ((fderiv ℝ f p₂ : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 →
      μ.re ≠ 0) ∧
    (∃ μ : ℂ, Polynomial.aeval μ ((fderiv ℝ f p₂ : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 ∧
      μ.re < 0) ∧
    (∃ μ : ℂ, Polynomial.aeval μ ((fderiv ℝ f p₂ : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 ∧
      0 < μ.re)
lemma isHyperbolicSaddle_def (f : E → E) (p₂ : E) : IsHyperbolicSaddle f p₂ =
    (f p₂ = 0 ∧ ContDiffAt ℝ 1 f p₂ ∧
      (∀ μ : ℂ, Polynomial.aeval μ ((fderiv ℝ f p₂ : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 →
        μ.re ≠ 0) ∧
      (∃ μ : ℂ, Polynomial.aeval μ ((fderiv ℝ f p₂ : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 ∧
        μ.re < 0) ∧
      (∃ μ : ℂ, Polynomial.aeval μ ((fderiv ℝ f p₂ : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 ∧
        0 < μ.re)) := rfl
@[simp] theorem isHyperbolicSaddle_iff {f : E → E} {p₂ : E} : IsHyperbolicSaddle f p₂ ↔
    f p₂ = 0 ∧ ContDiffAt ℝ 1 f p₂ ∧
      (∀ μ : ℂ, Polynomial.aeval μ ((fderiv ℝ f p₂ : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 →
        μ.re ≠ 0) ∧
      (∃ μ : ℂ, Polynomial.aeval μ ((fderiv ℝ f p₂ : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 ∧
        μ.re < 0) ∧
      (∃ μ : ℂ, Polynomial.aeval μ ((fderiv ℝ f p₂ : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 ∧
        0 < μ.re) := Iff.rfl

/-- Negating a vector field preserves `IsHyperbolicSaddle`. -/
theorem IsHyperbolicSaddle.neg {f : E → E} {p₂ : E} (h : IsHyperbolicSaddle f p₂) :
    IsHyperbolicSaddle (-f) p₂ := by
  rcases h with ⟨h0, hcd, hne, ⟨μs, hμs_root, hμs_re⟩, ⟨μu, hμu_root, hμu_re⟩⟩
  refine ⟨by simp [h0], hcd.neg, fun μ hμ ↦ ?_,
    ⟨-μu, by rwa [fderiv_neg, aeval_charpoly_neg_iff, neg_neg],
      by simpa [Complex.neg_re] using hμu_re⟩,
    ⟨-μs, by rwa [fderiv_neg, aeval_charpoly_neg_iff, neg_neg],
      by simpa [Complex.neg_re] using hμs_re⟩⟩
  · rw [fderiv_neg, aeval_charpoly_neg_iff] at hμ; simpa [Complex.neg_re] using hne (-μ) hμ
theorem isHyperbolicSaddle_neg_iff {f : E → E} {p₂ : E} :
    IsHyperbolicSaddle (-f) p₂ ↔ IsHyperbolicSaddle f p₂ :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

private lemma proj_ne_zero_of_bwd_bound_of_root {A P : E →L[ℝ] E} {K α : ℝ≥0} (hα : 0 < α)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {μ : ℂ} (hμ_root : Polynomial.aeval μ (A : E →ₗ[ℝ] E).charpoly = 0)
    (hμ_re : μ.re < 0) : P ≠ 0 := by
  intro hP0; subst hP0
  have hboundA : ∀ t : ℝ, t ≤ 0 → ‖NormedSpace.exp (t • A)‖ ≤ K * Real.exp (α * t) :=
    fun t ht ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      simpa only [zero_apply, sub_zero] using hu t ht v
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : FiniteDimensional ℝ (TauCeti.Complexification E) :=
    (TauCeti.Complexification.equivProd E).symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℂ (TauCeti.Complexification E) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have hboundC : ∀ t : ℝ, t ≤ 0 →
      ‖NormedSpace.exp ((t : ℂ) • A.complexify)‖ ≤ K * Real.exp (α * t) := fun t ht ↦ by
    let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
    let +nondep :
        NormedAlgebra ℚ (TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) :=
      .restrictScalars ℚ ℂ _
    have hexp : (NormedSpace.exp (t • A)).complexify =
        NormedSpace.exp ((t : ℂ) • A.complexify) := by
      rw [← ContinuousLinearMap.complexifyAlgHom_apply,
        NormedSpace.map_exp (ContinuousLinearMap.complexifyAlgHom E)
          ContinuousLinearMap.continuous_complexifyAlgHom,
        ContinuousLinearMap.complexifyAlgHom_apply]
      congr 1; ext z <;> simp
    rw [← hexp, ContinuousLinearMap.norm_complexify]; exact hboundA t ht
  have hchar : (A.complexify : TauCeti.Complexification E →ₗ[ℂ]
      TauCeti.Complexification E).charpoly = (A : E →ₗ[ℝ] E).charpoly.map (algebraMap ℝ ℂ) := by
    let e := TauCeti.tensorEquivComplexification E
    have hconj : (A.complexify : TauCeti.Complexification E →ₗ[ℂ]
        TauCeti.Complexification E) = e.conj ((A : E →ₗ[ℝ] E).baseChange ℂ) := by
      refine LinearMap.ext fun u ↦ ?_; obtain ⟨y, rfl⟩ := e.surjective u
      simp [e, LinearEquiv.conj_apply, TauCeti.tensorEquivComplexification_baseChange]
    rw [hconj, LinearEquiv.charpoly_conj, LinearMap.charpoly_baseChange]
  have hisRoot : (A.complexify : TauCeti.Complexification E →ₗ[ℂ]
      TauCeti.Complexification E).charpoly.IsRoot μ := by
    rw [Polynomial.IsRoot.def, hchar, Polynomial.eval_map, ← Polynomial.aeval_def]; exact hμ_root
  obtain ⟨z, hz_mem, hz_ne⟩ :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr hisRoot).exists_hasEigenvector
  have hAz : A.complexify z = μ • z := Module.End.mem_eigenspace_iff.mp hz_mem
  have hrate : ∀ t : ℝ, t ≤ 0 → Real.exp (t * μ.re) ≤ K * Real.exp (α * t) := fun t ht ↦ by
    have hsmul : ((t : ℂ) • A.complexify) z = ((t : ℂ) * μ) • z := by
      rw [smul_apply, hAz, smul_smul]
    have hexpz : NormedSpace.exp ((t : ℂ) • A.complexify) z = Complex.exp ((t : ℂ) * μ) • z := by
      rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ hsmul, ← Complex.exp_eq_exp_ℂ]
    have hnorm_le : Real.exp (t * μ.re) * ‖z‖ ≤ (K : ℝ) * Real.exp (α * t) * ‖z‖ := by
      rw [show Real.exp (t * μ.re) * ‖z‖ = ‖NormedSpace.exp ((t : ℂ) • A.complexify) z‖ by
        rw [hexpz, norm_smul, Complex.norm_exp]; simp [Complex.mul_re]]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hboundC t ht) (norm_nonneg z))
    exact le_of_mul_le_mul_right hnorm_le (norm_pos_iff.mpr hz_ne)
  have htend : Tendsto (fun n : ℕ ↦ (K : ℝ) * Real.exp ((α : ℝ) * (-(n : ℝ)))) atTop (𝓝 0) :=
    by simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atBot (NNReal.coe_pos.mpr hα)
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))).const_mul (K : ℝ)
  have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ (K : ℝ) * Real.exp ((α : ℝ) * (-(n : ℝ))) := fun n ↦
    (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (Nat.cast_nonneg n)) hμ_re.le)).trans
      (hrate (-(n : ℝ)) (neg_nonpos.mpr (Nat.cast_nonneg n)))
  linarith [ge_of_tendsto htend (Filter.Eventually.of_forall hge1)]

private lemma finrank_pos_of_ne_zero {S : Submodule ℝ E} {w : E} (hw : w ∈ S) (hne : w ≠ 0) :
    1 ≤ Module.finrank ℝ S := by
  have : Nontrivial S := ⟨⟨⟨w, hw⟩, 0, ne_of_apply_ne Subtype.val hne⟩⟩
  exact Module.finrank_pos

/-- **Section 5.1 invariant-dimension split**: at a hyperbolic saddle equilibrium `p₂` of `f`,
`Df(p₂)` admits a continuous exponential dichotomy projection `P` whose stable subspace `range P`
and unstable subspace `ker P` both have dimension at least `1` and sum to `Module.finrank ℝ E`. -/
theorem exists_dichotomy_dim_split_of_isHyperbolicSaddle {f : E → E} {p₂ : E}
    (hf : IsHyperbolicSaddle f p₂) :
    ∃ P : E →L[ℝ] E, IsIdempotentElem P ∧ Commute (fderiv ℝ f p₂) P ∧
      (∃ K α : ℝ≥0, 0 < K ∧ 0 < α ∧
        (∀ t : ℝ, 0 ≤ t → ∀ v : E,
          ‖NormedSpace.exp (t • fderiv ℝ f p₂) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
        (∀ t : ℝ, t ≤ 0 → ∀ v : E,
          ‖NormedSpace.exp (t • fderiv ℝ f p₂) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)) ∧
      1 ≤ Module.finrank ℝ (LinearMap.range (P : E →ₗ[ℝ] E)) ∧
      1 ≤ Module.finrank ℝ (LinearMap.ker (P : E →ₗ[ℝ] E)) ∧
      Module.finrank ℝ (LinearMap.range (P : E →ₗ[ℝ] E)) +
        Module.finrank ℝ (LinearMap.ker (P : E →ₗ[ℝ] E)) = Module.finrank ℝ E := by
  set A : E →L[ℝ] E := fderiv ℝ f p₂
  rcases hf with ⟨_, _, hne, ⟨μs, hμs_root, hμs_re⟩, ⟨μu, hμu_root, hμu_re⟩⟩
  obtain ⟨P, hP, hAP, K, α, hK, hα, hs, hu⟩ :=
    A.exists_projection_exponential_bounds_of_charpoly hne
  have hP_ne : P ≠ 0 := proj_ne_zero_of_bwd_bound_of_root hα hu hμs_root hμs_re
  have h1P_ne : (1 : E →L[ℝ] E) - P ≠ 0 := by
    have hu_neg : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
        ‖NormedSpace.exp (t • (-A)) (v - (1 - P) v)‖ ≤ K * Real.exp (α * t) * ‖v‖ :=
      fun t ht v ↦ by
        rw [show v - (1 - P) v = P v by simp, smul_neg, ← neg_smul]
        simpa [mul_neg, neg_mul] using hs (-t) (neg_nonneg.mpr ht) v
    exact proj_ne_zero_of_bwd_bound_of_root hα hu_neg
      (by rwa [aeval_charpoly_neg_iff, neg_neg]) (neg_lt_zero.mpr hμu_re)
  obtain ⟨v, hv⟩ : ∃ v : E, P v ≠ 0 := by by_contra! h; exact hP_ne (ContinuousLinearMap.ext h)
  obtain ⟨w, hw⟩ : ∃ w : E, ((1 : E →L[ℝ] E) - P) w ≠ 0 := by
    by_contra! h; exact h1P_ne (ContinuousLinearMap.ext h)
  have hw_ker : ((1 : E →L[ℝ] E) - P) w ∈ LinearMap.ker (P : E →ₗ[ℝ] E) := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self, map_sub,
      show P (P w) = P w by simpa [mul_apply_eq_comp] using DFunLike.congr_fun hP.eq w, sub_self]
  exact ⟨P, hP, hAP, ⟨K, α, hK, hα, hs, hu⟩, finrank_pos_of_ne_zero ⟨v, rfl⟩ hv,
    finrank_pos_of_ne_zero hw_ker hw, LinearMap.finrank_range_add_finrank_ker (P : E →ₗ[ℝ] E)⟩
end InnerProductPredicates

section HeteroclinicOrbitsAndLoops
section Topological
variable {E : Type*} [TopologicalSpace E]
/-- Forward heteroclinic connecting set `Γ₁ = W^u(pq₁) ∩ W^s(p₂)`. -/
def heteroclinicGamma1 (φ : Flow ℝ E) (pq₁ p₂ : E) : Set E :=
  Flow.unstableSet φ pq₁ ∩ Flow.stableSet φ p₂
/-- Return heteroclinic connecting set `Γ₂ = W^u(p₂) ∩ W^s(pq₁)`. -/
def heteroclinicGamma2 (φ : Flow ℝ E) (pq₁ p₂ : E) : Set E :=
  Flow.unstableSet φ p₂ ∩ Flow.stableSet φ pq₁
/-- Heteroclinic contour `Γ = closure (Γ₁ ∪ Γ₂)`. -/
def heteroclinicContour (φ : Flow ℝ E) (pq₁ p₂ : E) : Set E :=
  closure (heteroclinicGamma1 φ pq₁ p₂ ∪ heteroclinicGamma2 φ pq₁ p₂)

lemma heteroclinicGamma1_def (φ : Flow ℝ E) (pq₁ p₂ : E) :
    heteroclinicGamma1 φ pq₁ p₂ = Flow.unstableSet φ pq₁ ∩ Flow.stableSet φ p₂ := rfl
lemma heteroclinicGamma2_def (φ : Flow ℝ E) (pq₁ p₂ : E) :
    heteroclinicGamma2 φ pq₁ p₂ = Flow.unstableSet φ p₂ ∩ Flow.stableSet φ pq₁ := rfl
lemma heteroclinicContour_def (φ : Flow ℝ E) (pq₁ p₂ : E) : heteroclinicContour φ pq₁ p₂ =
    closure (heteroclinicGamma1 φ pq₁ p₂ ∪ heteroclinicGamma2 φ pq₁ p₂) := rfl
@[simp] theorem mem_heteroclinicGamma1_iff {φ : Flow ℝ E} {pq₁ p₂ x : E} :
    x ∈ heteroclinicGamma1 φ pq₁ p₂ ↔
      x ∈ Flow.unstableSet φ pq₁ ∧ x ∈ Flow.stableSet φ p₂ := Iff.rfl
@[simp] theorem mem_heteroclinicGamma2_iff {φ : Flow ℝ E} {pq₁ p₂ x : E} :
    x ∈ heteroclinicGamma2 φ pq₁ p₂ ↔
      x ∈ Flow.unstableSet φ p₂ ∧ x ∈ Flow.stableSet φ pq₁ := Iff.rfl
@[simp] theorem heteroclinicGamma1_reverse (φ : Flow ℝ E) (pq₁ p₂ : E) :
    heteroclinicGamma1 φ.reverse pq₁ p₂ = heteroclinicGamma2 φ pq₁ p₂ := by ext x; simp [and_comm]
@[simp] theorem heteroclinicGamma2_reverse (φ : Flow ℝ E) (pq₁ p₂ : E) :
    heteroclinicGamma2 φ.reverse pq₁ p₂ = heteroclinicGamma1 φ pq₁ p₂ := by ext x; simp [and_comm]
@[simp] theorem heteroclinicContour_reverse (φ : Flow ℝ E) (pq₁ p₂ : E) :
    heteroclinicContour φ.reverse pq₁ p₂ = heteroclinicContour φ pq₁ p₂ := by
  simp [heteroclinicContour, Set.union_comm]

/-- `heteroclinicGamma1` is invariant under the flow. -/
theorem isInvariant_heteroclinicGamma1 (φ : Flow ℝ E) (pq₁ p₂ : E) :
    IsInvariant φ (heteroclinicGamma1 φ pq₁ p₂) :=
  Flow.isInvariant_unstableSet_inter_stableSet φ pq₁ p₂
/-- `heteroclinicGamma2` is invariant under the flow. -/
theorem isInvariant_heteroclinicGamma2 (φ : Flow ℝ E) (pq₁ p₂ : E) :
    IsInvariant φ (heteroclinicGamma2 φ pq₁ p₂) :=
  Flow.isInvariant_unstableSet_inter_stableSet φ p₂ pq₁
end Topological

section NonCentral
variable {E : Type*} [NormedAddCommGroup E]

/-- A point `x` arrives at `pq₁` along a non-central (exponentially contracting) direction. -/
def IsNonCentralArrival (φ : Flow ℝ E) (pq₁ x : E) : Prop :=
  x ∈ Flow.stableSet φ pq₁ ∧
    ∃ α > 0, (fun t : ℝ ↦ ‖φ t x - pq₁‖ * Real.exp (α * t)) =O[Filter.atTop] (1 : ℝ → ℝ)
lemma isNonCentralArrival_def (φ : Flow ℝ E) (pq₁ x : E) : IsNonCentralArrival φ pq₁ x =
    (x ∈ Flow.stableSet φ pq₁ ∧
      ∃ α > 0, (fun t : ℝ ↦ ‖φ t x - pq₁‖ * Real.exp (α * t)) =O[Filter.atTop] (1 : ℝ → ℝ)) := rfl
@[simp] theorem isNonCentralArrival_iff {φ : Flow ℝ E} {pq₁ x : E} :
    IsNonCentralArrival φ pq₁ x ↔ x ∈ Flow.stableSet φ pq₁ ∧
      ∃ α > 0, (fun t : ℝ ↦ ‖φ t x - pq₁‖ * Real.exp (α * t)) =O[Filter.atTop] (1 : ℝ → ℝ) :=
  Iff.rfl

private lemma isBigO_shift_flow (φ : Flow ℝ E) (s α : ℝ) (pq₁ x : E)
    (h : (fun t : ℝ ↦ ‖φ t x - pq₁‖ * Real.exp (α * t)) =O[Filter.atTop] (1 : ℝ → ℝ)) :
    (fun t : ℝ ↦ ‖φ t (φ s x) - pq₁‖ * Real.exp (α * t)) =O[Filter.atTop] (1 : ℝ → ℝ) := by
  have hshift : (fun t : ℝ ↦ ‖φ t (φ s x) - pq₁‖ * Real.exp (α * t)) =
      fun t : ℝ ↦ Real.exp (-α * s) * (‖φ (t + s) x - pq₁‖ * Real.exp (α * (t + s))) := by
    ext t; rw [← φ.map_add, show Real.exp (α * t) = Real.exp (-α * s) * Real.exp (α * (t + s)) by
      rw [← Real.exp_add]; congr 1; ring]; ring
  rw [hshift]
  exact (h.comp_tendsto (tendsto_atTop_add_const_right atTop s tendsto_id)).const_mul_left _

/-- Non-central arrival is invariant along orbits of the flow. -/
theorem isNonCentralArrival_flow_apply_iff (φ : Flow ℝ E) (s : ℝ) (pq₁ x : E) :
    IsNonCentralArrival φ pq₁ (φ s x) ↔ IsNonCentralArrival φ pq₁ x := by
  have hO : ∀ α : ℝ,
      ((fun t : ℝ ↦ ‖φ t (φ s x) - pq₁‖ * Real.exp (α * t)) =O[Filter.atTop] (1 : ℝ → ℝ)) ↔
      ((fun t : ℝ ↦ ‖φ t x - pq₁‖ * Real.exp (α * t)) =O[Filter.atTop] (1 : ℝ → ℝ)) := fun α ↦
    ⟨fun h ↦ by simpa [Flow.map_neg_apply_map] using isBigO_shift_flow φ (-s) α pq₁ (φ s x) h,
     isBigO_shift_flow φ s α pq₁ x⟩
  simp only [isNonCentralArrival_iff, Flow.apply_mem_stableSet_iff]
  exact and_congr_right fun _ ↦ exists_congr fun α ↦ and_congr_right fun _ ↦ hO α
end NonCentral

section LoopPredicates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Hypotheses **H1*–H4*** on an open neighborhood `U` of the heteroclinic contour `Γ`:
`(φ, f)` has a **SNICeroclinic loop** between `pq₁` and `p₂` within `U`. -/
def IsSniceroclinicLoop (U : Set E) (φ : Flow ℝ E) (f : E → E) (pq₁ p₂ : E) : Prop :=
  IsFlowOfOn U φ f ∧ heteroclinicContour φ pq₁ p₂ ⊆ U ∧
    IsGenericSaddleNode f pq₁ ∧ IsHyperbolicSaddle f p₂ ∧
    (∃ x : E, heteroclinicGamma1 φ pq₁ p₂ = Flow.orbit φ x) ∧
    (∃ y : E, heteroclinicGamma2 φ pq₁ p₂ = Flow.orbit φ y)
lemma isSniceroclinicLoop_def (U : Set E) (φ : Flow ℝ E) (f : E → E) (pq₁ p₂ : E) :
    IsSniceroclinicLoop U φ f pq₁ p₂ =
      (IsFlowOfOn U φ f ∧ heteroclinicContour φ pq₁ p₂ ⊆ U ∧
        IsGenericSaddleNode f pq₁ ∧ IsHyperbolicSaddle f p₂ ∧
        (∃ x : E, heteroclinicGamma1 φ pq₁ p₂ = Flow.orbit φ x) ∧
        (∃ y : E, heteroclinicGamma2 φ pq₁ p₂ = Flow.orbit φ y)) := rfl
@[simp] theorem isSniceroclinicLoop_iff {U : Set E} {φ : Flow ℝ E} {f : E → E} {pq₁ p₂ : E} :
    IsSniceroclinicLoop U φ f pq₁ p₂ ↔
      IsFlowOfOn U φ f ∧ heteroclinicContour φ pq₁ p₂ ⊆ U ∧
        IsGenericSaddleNode f pq₁ ∧ IsHyperbolicSaddle f p₂ ∧
        (∃ x : E, heteroclinicGamma1 φ pq₁ p₂ = Flow.orbit φ x) ∧
        (∃ y : E, heteroclinicGamma2 φ pq₁ p₂ = Flow.orbit φ y) := Iff.rfl

/-- Under a SNICeroclinic loop, `Γ₁` is nonempty. -/
theorem IsSniceroclinicLoop.gamma1_nonempty {U : Set E} {φ : Flow ℝ E} {f : E → E} {pq₁ p₂ : E}
    (h : IsSniceroclinicLoop U φ f pq₁ p₂) : (heteroclinicGamma1 φ pq₁ p₂).Nonempty := by
  obtain ⟨x, hx⟩ := h.2.2.2.2.1; exact ⟨x, hx ▸ Flow.mem_orbit_self φ x⟩
/-- Under a SNICeroclinic loop, `Γ₂` is nonempty. -/
theorem IsSniceroclinicLoop.gamma2_nonempty {U : Set E} {φ : Flow ℝ E} {f : E → E} {pq₁ p₂ : E}
    (h : IsSniceroclinicLoop U φ f pq₁ p₂) : (heteroclinicGamma2 φ pq₁ p₂).Nonempty := by
  obtain ⟨y, hy⟩ := h.2.2.2.2.2; exact ⟨y, hy ▸ Flow.mem_orbit_self φ y⟩
/-- The saddle-node `pq₁` and hyperbolic saddle `p₂` of a SNICeroclinic loop are distinct. -/
theorem IsSniceroclinicLoop.ne {U : Set E} {φ : Flow ℝ E} {f : E → E} {pq₁ p₂ : E}
    (h : IsSniceroclinicLoop U φ f pq₁ p₂) : pq₁ ≠ p₂ := by
  intro heq; subst heq
  have hmult := h.2.2.1.2.2.1; rw [isSimpleZeroEigenvalue_iff] at hmult
  have hroot : ((fderiv ℝ f pq₁ : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly.eval 0 = 0 :=
    (Polynomial.rootMultiplicity_pos
      ((fderiv ℝ f pq₁ : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly_monic.ne_zero).mp (by omega)
  have haeval : Polynomial.aeval (0 : ℂ)
      ((fderiv ℝ f pq₁ : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 := by
    rw [← map_zero (algebraMap ℝ ℂ), Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
      hroot, map_zero]
  exact h.2.2.2.1.2.2.1 0 haeval Complex.zero_re
/-- Time reversal preserves `IsSniceroclinicLoop` on `U`. -/
theorem IsSniceroclinicLoop.reverse {U : Set E} {φ : Flow ℝ E} {f : E → E} {pq₁ p₂ : E}
    (h : IsSniceroclinicLoop U φ f pq₁ p₂) : IsSniceroclinicLoop U φ.reverse (-f) pq₁ p₂ := by
  rcases h with ⟨hφ, hsub, hsn, hhyp, ⟨x, hx⟩, ⟨y, hy⟩⟩
  exact ⟨hφ.reverse, by simpa only [heteroclinicContour_reverse] using hsub, hsn.neg, hhyp.neg,
    ⟨y, by rw [heteroclinicGamma1_reverse, Flow.orbit_reverse, hy]⟩,
    ⟨x, by rw [heteroclinicGamma2_reverse, Flow.orbit_reverse, hx]⟩⟩
theorem isSniceroclinicLoop_reverse_iff {U : Set E} {φ : Flow ℝ E} {f : E → E} {pq₁ p₂ : E} :
    IsSniceroclinicLoop U φ.reverse (-f) pq₁ p₂ ↔ IsSniceroclinicLoop U φ f pq₁ p₂ :=
  ⟨fun h ↦ by simpa only [Flow.reverse_reverse, neg_neg] using h.reverse, fun h ↦ h.reverse⟩

/-- Hypotheses **H1*–H5*** on an open neighborhood `U` of `Γ`: `(φ, f)` has a **non-central
SNICeroclinic loop** within `U`. -/
def IsNonCentralSniceroclinicLoop (U : Set E) (φ : Flow ℝ E) (f : E → E) (pq₁ p₂ : E) : Prop :=
  IsSniceroclinicLoop U φ f pq₁ p₂ ∧
    ((∃ x ∈ heteroclinicGamma2 φ pq₁ p₂, IsNonCentralArrival φ pq₁ x) ∨
      (∃ x ∈ heteroclinicGamma1 φ pq₁ p₂, IsNonCentralArrival φ.reverse pq₁ x))
lemma isNonCentralSniceroclinicLoop_def (U : Set E) (φ : Flow ℝ E) (f : E → E) (pq₁ p₂ : E) :
    IsNonCentralSniceroclinicLoop U φ f pq₁ p₂ = (IsSniceroclinicLoop U φ f pq₁ p₂ ∧
      ((∃ x ∈ heteroclinicGamma2 φ pq₁ p₂, IsNonCentralArrival φ pq₁ x) ∨
        (∃ x ∈ heteroclinicGamma1 φ pq₁ p₂, IsNonCentralArrival φ.reverse pq₁ x))) := rfl
@[simp] theorem isNonCentralSniceroclinicLoop_iff {U : Set E} {φ : Flow ℝ E} {f : E → E}
    {pq₁ p₂ : E} : IsNonCentralSniceroclinicLoop U φ f pq₁ p₂ ↔ IsSniceroclinicLoop U φ f pq₁ p₂ ∧
      ((∃ x ∈ heteroclinicGamma2 φ pq₁ p₂, IsNonCentralArrival φ pq₁ x) ∨
        (∃ x ∈ heteroclinicGamma1 φ pq₁ p₂, IsNonCentralArrival φ.reverse pq₁ x)) := Iff.rfl
/-- Every non-central SNICeroclinic loop is a SNICeroclinic loop. -/
theorem IsNonCentralSniceroclinicLoop.isSniceroclinicLoop {U : Set E} {φ : Flow ℝ E} {f : E → E}
    {pq₁ p₂ : E} (h : IsNonCentralSniceroclinicLoop U φ f pq₁ p₂) :
    IsSniceroclinicLoop U φ f pq₁ p₂ := h.1
/-- Time reversal preserves `IsNonCentralSniceroclinicLoop` on `U`. -/
theorem IsNonCentralSniceroclinicLoop.reverse {U : Set E} {φ : Flow ℝ E} {f : E → E} {pq₁ p₂ : E}
    (h : IsNonCentralSniceroclinicLoop U φ f pq₁ p₂) :
    IsNonCentralSniceroclinicLoop U φ.reverse (-f) pq₁ p₂ := by
  refine ⟨h.1.reverse, ?_⟩
  rcases h.2 with h2 | h1
  · right; simpa only [heteroclinicGamma1_reverse, Flow.reverse_reverse] using h2
  · left; simpa only [heteroclinicGamma2_reverse] using h1
theorem isNonCentralSniceroclinicLoop_reverse_iff {U : Set E} {φ : Flow ℝ E} {f : E → E}
    {pq₁ p₂ : E} : IsNonCentralSniceroclinicLoop U φ.reverse (-f) pq₁ p₂ ↔
      IsNonCentralSniceroclinicLoop U φ f pq₁ p₂ :=
  ⟨fun h ↦ by simpa only [Flow.reverse_reverse, neg_neg] using h.reverse, fun h ↦ h.reverse⟩
end LoopPredicates
end HeteroclinicOrbitsAndLoops

/-! ### Planar specializations, 2x2 Jacobian criteria, Table 1, and unfolding (Section 3.2) -/
section PlanarSpecializations
/-- Hypothesis **H1** in the plane: `pq₁` is a codimension-1 generic saddle-node of `f` with
non-central eigenvalue `ρ ≠ 0`. -/
def IsPlanarSaddleNode (f : E₂ → E₂) (pq₁ : E₂) (ρ : ℝ) : Prop :=
  f pq₁ = 0 ∧ ContDiffAt ℝ 2 f pq₁ ∧ ρ ≠ 0 ∧
    ((fderiv ℝ f pq₁ : E₂ →L[ℝ] E₂) : E₂ →ₗ[ℝ] E₂).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C ρ) ∧ HasNonzeroQuadraticCenter f pq₁
lemma isPlanarSaddleNode_def (f : E₂ → E₂) (pq₁ : E₂) (ρ : ℝ) : IsPlanarSaddleNode f pq₁ ρ =
    (f pq₁ = 0 ∧ ContDiffAt ℝ 2 f pq₁ ∧ ρ ≠ 0 ∧
      ((fderiv ℝ f pq₁ : E₂ →L[ℝ] E₂) : E₂ →ₗ[ℝ] E₂).charpoly =
        Polynomial.X * (Polynomial.X - Polynomial.C ρ) ∧ HasNonzeroQuadraticCenter f pq₁) := rfl
@[simp] theorem isPlanarSaddleNode_iff {f : E₂ → E₂} {pq₁ : E₂} {ρ : ℝ} :
    IsPlanarSaddleNode f pq₁ ρ ↔ f pq₁ = 0 ∧ ContDiffAt ℝ 2 f pq₁ ∧ ρ ≠ 0 ∧
      ((fderiv ℝ f pq₁ : E₂ →L[ℝ] E₂) : E₂ →ₗ[ℝ] E₂).charpoly =
        Polynomial.X * (Polynomial.X - Polynomial.C ρ) ∧ HasNonzeroQuadraticCenter f pq₁ := Iff.rfl

/-- Bridge from planar **H1** (`IsPlanarSaddleNode`) to general **H1*** (`IsGenericSaddleNode`). -/
theorem IsPlanarSaddleNode.isGenericSaddleNode {f : E₂ → E₂} {pq₁ : E₂} {ρ : ℝ}
    (h : IsPlanarSaddleNode f pq₁ ρ) : IsGenericSaddleNode f pq₁ := by
  rcases h with ⟨h0, hcd, hρ, hcp, hquad⟩
  refine ⟨h0, hcd, ?_, ?_, hquad⟩
  · rw [isSimpleZeroEigenvalue_iff, hcp, Polynomial.rootMultiplicity_mul
      (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero ρ))]
    have hX : Polynomial.rootMultiplicity (0 : ℝ) Polynomial.X = 1 := by
      simpa using Polynomial.rootMultiplicity_X_sub_C_self (x := (0 : ℝ))
    have hXr : Polynomial.rootMultiplicity (0 : ℝ) (Polynomial.X - Polynomial.C ρ) = 0 :=
      Polynomial.rootMultiplicity_eq_zero (by simp [hρ])
    omega
  · rcases lt_or_gt_of_ne hρ with hlt | hgt
    · left; intro μ hμ hne
      rw [hcp, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, mul_eq_zero] at hμ
      exact hμ.elim (fun h ↦ (hne h).elim) fun hs ↦ by simpa [sub_eq_zero.mp hs] using hlt
    · right; intro μ hμ hne
      rw [hcp, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, mul_eq_zero] at hμ
      exact hμ.elim (fun h ↦ (hne h).elim) fun hs ↦ by simpa [sub_eq_zero.mp hs] using hgt

/-- Negating a planar vector field negates the non-central eigenvalue of a planar saddle-node. -/
theorem IsPlanarSaddleNode.neg {f : E₂ → E₂} {pq₁ : E₂} {ρ : ℝ}
    (h : IsPlanarSaddleNode f pq₁ ρ) : IsPlanarSaddleNode (-f) pq₁ (-ρ) := by
  rcases h with ⟨h0, hcd, hρ, hcp, hquad⟩
  refine ⟨by simp [h0], hcd.neg, neg_ne_zero.mpr hρ, ?_, hquad.neg⟩
  have hneg : ((fderiv ℝ (-f) pq₁ : E₂ →L[ℝ] E₂) : E₂ →ₗ[ℝ] E₂) =
      -((fderiv ℝ f pq₁ : E₂ →L[ℝ] E₂) : E₂ →ₗ[ℝ] E₂) := by simp [fderiv_neg]
  rw [hneg, charpoly_neg_linearMap, finrank_euclideanSpace_fin, hcp]
  simp only [neg_one_sq, one_smul, Polynomial.mul_comp, Polynomial.sub_comp,
    Polynomial.X_comp, Polynomial.C_comp, map_neg]; ring
theorem isPlanarSaddleNode_neg_iff {f : E₂ → E₂} {pq₁ : E₂} {ρ : ℝ} :
    IsPlanarSaddleNode (-f) pq₁ (-ρ) ↔ IsPlanarSaddleNode f pq₁ ρ :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- Hypothesis **H2** in the plane: `p₂` is a planar hyperbolic saddle of `f` with eigenvalues
`lamS < 0 < lamU` and `|lamS| ≠ |lamU|`. -/
def IsPlanarHyperbolicSaddle (f : E₂ → E₂) (p₂ : E₂) (lamS lamU : ℝ) : Prop :=
  f p₂ = 0 ∧ ContDiffAt ℝ 1 f p₂ ∧ lamS < 0 ∧ 0 < lamU ∧ |lamS| ≠ |lamU| ∧
    ((fderiv ℝ f p₂ : E₂ →L[ℝ] E₂) : E₂ →ₗ[ℝ] E₂).charpoly =
      (Polynomial.X - Polynomial.C lamS) * (Polynomial.X - Polynomial.C lamU)
lemma isPlanarHyperbolicSaddle_def (f : E₂ → E₂) (p₂ : E₂) (lamS lamU : ℝ) :
    IsPlanarHyperbolicSaddle f p₂ lamS lamU =
      (f p₂ = 0 ∧ ContDiffAt ℝ 1 f p₂ ∧ lamS < 0 ∧ 0 < lamU ∧ |lamS| ≠ |lamU| ∧
        ((fderiv ℝ f p₂ : E₂ →L[ℝ] E₂) : E₂ →ₗ[ℝ] E₂).charpoly =
          (Polynomial.X - Polynomial.C lamS) * (Polynomial.X - Polynomial.C lamU)) := rfl
@[simp] theorem isPlanarHyperbolicSaddle_iff {f : E₂ → E₂} {p₂ : E₂} {lamS lamU : ℝ} :
    IsPlanarHyperbolicSaddle f p₂ lamS lamU ↔
      f p₂ = 0 ∧ ContDiffAt ℝ 1 f p₂ ∧ lamS < 0 ∧ 0 < lamU ∧ |lamS| ≠ |lamU| ∧
        ((fderiv ℝ f p₂ : E₂ →L[ℝ] E₂) : E₂ →ₗ[ℝ] E₂).charpoly =
          (Polynomial.X - Polynomial.C lamS) * (Polynomial.X - Polynomial.C lamU) := Iff.rfl

/-- Bridge from planar **H2** (`IsPlanarHyperbolicSaddle`) to general **H2***
(`IsHyperbolicSaddle`). -/
theorem IsPlanarHyperbolicSaddle.isHyperbolicSaddle {f : E₂ → E₂} {p₂ : E₂} {lamS lamU : ℝ}
    (h : IsPlanarHyperbolicSaddle f p₂ lamS lamU) : IsHyperbolicSaddle f p₂ := by
  rcases h with ⟨h0, hcd, hlamS, hlamU, _, hcp⟩
  refine ⟨h0, hcd, fun μ hμ ↦ ?_, ⟨(lamS : ℂ), ?_, by simpa using hlamS⟩,
    ⟨(lamU : ℂ), ?_, by simpa using hlamU⟩⟩
  · simp only [hcp, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Complex.coe_algebraMap, mul_eq_zero] at hμ
    rcases hμ with hS | hU
    · rw [sub_eq_zero.mp hS, Complex.ofReal_re]; exact hlamS.ne
    · rw [sub_eq_zero.mp hU, Complex.ofReal_re]; exact hlamU.ne'
  all_goals simp only [hcp, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Complex.coe_algebraMap, sub_self, zero_mul, mul_zero]

/-- Negating a planar vector field negates and swaps the eigenvalues of a planar saddle. -/
theorem IsPlanarHyperbolicSaddle.neg {f : E₂ → E₂} {p₂ : E₂} {lamS lamU : ℝ}
    (h : IsPlanarHyperbolicSaddle f p₂ lamS lamU) :
    IsPlanarHyperbolicSaddle (-f) p₂ (-lamU) (-lamS) := by
  rcases h with ⟨h0, hcd, hlamS, hlamU, hne, hcp⟩
  refine ⟨by simp [h0], hcd.neg, neg_lt_zero.mpr hlamU, neg_pos.mpr hlamS,
    by simpa [abs_neg] using hne.symm, ?_⟩
  have hneg : ((fderiv ℝ (-f) p₂ : E₂ →L[ℝ] E₂) : E₂ →ₗ[ℝ] E₂) =
      -((fderiv ℝ f p₂ : E₂ →L[ℝ] E₂) : E₂ →ₗ[ℝ] E₂) := by simp [fderiv_neg]
  rw [hneg, charpoly_neg_linearMap, finrank_euclideanSpace_fin, hcp]
  simp only [neg_one_sq, one_smul, Polynomial.mul_comp, Polynomial.sub_comp,
    Polynomial.X_comp, Polynomial.C_comp, map_neg]; ring
theorem isPlanarHyperbolicSaddle_neg_iff {f : E₂ → E₂} {p₂ : E₂} {lamS lamU : ℝ} :
    IsPlanarHyperbolicSaddle (-f) p₂ (-lamU) (-lamS) ↔ IsPlanarHyperbolicSaddle f p₂ lamS lamU :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- Explicit `2 × 2` Jacobian criterion for a planar saddle-node **H1** with eigenvalue `a + d`. -/
theorem isPlanarSaddleNode_of_mat2x2 {f : E₂ → E₂} {pq₁ : E₂} {a b c d : ℝ}
    (hpq₁ : f pq₁ = 0) (hderiv : HasFDerivAt f (mat2x2CLM a b c d) pq₁)
    (hdet : a * d - b * c = 0) (htr : a + d ≠ 0) (hcd : ContDiffAt ℝ 2 f pq₁)
    (hquad : HasNonzeroQuadraticCenter f pq₁) : IsPlanarSaddleNode f pq₁ (a + d) := by
  refine ⟨hpq₁, hcd, htr, ?_, hquad⟩
  rw [charpoly_eq_of_hasFDerivAt_mat2x2 hderiv, hdet, map_zero, add_zero]; ring

/-- Explicit `2 × 2` Jacobian criterion for a planar hyperbolic saddle **H2**. -/
theorem isPlanarHyperbolicSaddle_of_mat2x2 {f : E₂ → E₂} {p₂ : E₂} {a b c d : ℝ}
    (hp₂ : f p₂ = 0) (hderiv : HasFDerivAt f (mat2x2CLM a b c d) p₂)
    (hdet : a * d - b * c < 0) (htr : a + d ≠ 0) (hcd : ContDiffAt ℝ 1 f p₂) :
    ∃ lamS lamU : ℝ, IsPlanarHyperbolicSaddle f p₂ lamS lamU ∧
      lamS + lamU = a + d ∧ lamS * lamU = a * d - b * c ∧ (|lamS| > |lamU| ↔ a + d < 0) := by
  set Δ : ℝ := (a + d) ^ 2 - 4 * (a * d - b * c)
  have hΔ_gt : (a + d) ^ 2 < Δ := by linarith
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt ((sq_nonneg (a + d)).trans hΔ_gt.le)
  have habs_lt : |a + d| < Real.sqrt Δ := by
    nlinarith [sq_abs (a + d), Real.sqrt_nonneg Δ, abs_nonneg (a + d)]
  set lamS : ℝ := ((a + d) - Real.sqrt Δ) / 2; set lamU : ℝ := ((a + d) + Real.sqrt Δ) / 2
  have hlamS : lamS < 0 := by have := le_abs_self (a + d); dsimp only [lamS]; linarith
  have hlamU : 0 < lamU := by have := neg_le_abs (a + d); dsimp only [lamU]; linarith
  have hsum : lamS + lamU = a + d := by dsimp only [lamS, lamU]; ring
  have hprod : lamS * lamU = a * d - b * c := by dsimp only [lamS, lamU]; nlinarith [hsq]
  have habs_diff : |lamS| - |lamU| = -(a + d) := by
    rw [abs_of_neg hlamS, abs_of_pos hlamU]; dsimp only [lamS, lamU]; ring
  have hcp : ((fderiv ℝ f p₂ : E₂ →L[ℝ] E₂) : E₂ →ₗ[ℝ] E₂).charpoly =
      (Polynomial.X - Polynomial.C lamS) * (Polynomial.X - Polynomial.C lamU) := by
    rw [charpoly_eq_of_hasFDerivAt_mat2x2 hderiv, ← hsum, ← hprod]
    simp only [map_add, map_mul]; ring
  exact ⟨lamS, lamU, ⟨hp₂, hcd, hlamS, hlamU, fun _ ↦ htr (by linarith [habs_diff]), hcp⟩,
    hsum, hprod, ⟨fun _ ↦ by change |lamU| < |lamS| at *; linarith [habs_diff],
     fun _ ↦ by change |lamU| < |lamS|; linarith [habs_diff]⟩⟩

/-- The four qualitative cases of planar non-central SNICeroclinic loops from Table 1. -/
inductive SniceroclinicType : Type | typeI | typeII | typeIII | typeIV
  deriving DecidableEq, Repr

/-- Table 1 classification by the sign of `ρ` and whether `|lamS|` or `|lamU|` dominates. -/
noncomputable def classifyType (ρ lamS lamU : ℝ) : SniceroclinicType :=
  if ρ < 0 then (if |lamU| < |lamS| then .typeI else .typeII)
  else (if |lamU| < |lamS| then .typeIII else .typeIV)
lemma classifyType_def (ρ lamS lamU : ℝ) : classifyType ρ lamS lamU =
    (if ρ < 0 then (if |lamU| < |lamS| then .typeI else .typeII)
     else (if |lamU| < |lamS| then .typeIII else .typeIV)) := rfl

/-- Time reversal on `SniceroclinicType`, swapping Type I with Type IV and Type II with Type III.
-/
def SniceroclinicType.reverse : SniceroclinicType → SniceroclinicType
  | .typeI => .typeIV | .typeII => .typeIII | .typeIII => .typeII | .typeIV => .typeI
@[simp] theorem SniceroclinicType.reverse_typeI :
    SniceroclinicType.typeI.reverse = .typeIV := rfl
@[simp] theorem SniceroclinicType.reverse_typeII :
    SniceroclinicType.typeII.reverse = .typeIII := rfl
@[simp] theorem SniceroclinicType.reverse_typeIII :
    SniceroclinicType.typeIII.reverse = .typeII := rfl
@[simp] theorem SniceroclinicType.reverse_typeIV :
    SniceroclinicType.typeIV.reverse = .typeI := rfl
@[simp] theorem SniceroclinicType.reverse_reverse (t : SniceroclinicType) :
    t.reverse.reverse = t := by cases t <;> rfl

/-- Characterization of Type I (`ρ < 0` and `|lamU| < |lamS|`). -/
theorem classifyType_eq_typeI_iff (ρ lamS lamU : ℝ) :
    classifyType ρ lamS lamU = .typeI ↔ ρ < 0 ∧ |lamU| < |lamS| := by
  rw [classifyType_def]; by_cases h1 : ρ < 0 <;> by_cases h2 : |lamU| < |lamS| <;> simp [h1, h2]
/-- Characterization of Type II (`ρ < 0` and `|lamS| < |lamU|`) for `|lamS| ≠ |lamU|`. -/
theorem classifyType_eq_typeII_iff {ρ lamS lamU : ℝ} (hlam : |lamS| ≠ |lamU|) :
    classifyType ρ lamS lamU = .typeII ↔ ρ < 0 ∧ |lamS| < |lamU| := by
  rw [classifyType_def]; by_cases h1 : ρ < 0 <;> by_cases h2 : |lamU| < |lamS|
  · simp [h1, h2, not_lt_of_gt h2]
  · simp [h1, h2, lt_of_le_of_ne (not_lt.mp h2) hlam]
  all_goals simp [h1, h2]
/-- Characterization of Type III (`0 < ρ` and `|lamU| < |lamS|`) for `ρ ≠ 0`. -/
theorem classifyType_eq_typeIII_iff {ρ lamS lamU : ℝ} (hρ : ρ ≠ 0) :
    classifyType ρ lamS lamU = .typeIII ↔ 0 < ρ ∧ |lamU| < |lamS| := by
  rw [classifyType_def]; by_cases h1 : ρ < 0 <;> by_cases h2 : |lamU| < |lamS|
  · simp [h1, h2, not_lt_of_gt h1]
  · simp [h1, h2, not_lt_of_gt h1]
  · simp [h1, h2, lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hρ)]
  · simp [h1, h2]
/-- Characterization of Type IV (`0 < ρ` and `|lamS| < |lamU|`) for `ρ ≠ 0`, `|lamS| ≠ |lamU|`. -/
theorem classifyType_eq_typeIV_iff {ρ lamS lamU : ℝ} (hρ : ρ ≠ 0) (hlam : |lamS| ≠ |lamU|) :
    classifyType ρ lamS lamU = .typeIV ↔ 0 < ρ ∧ |lamS| < |lamU| := by
  rw [classifyType_def]; by_cases h1 : ρ < 0 <;> by_cases h2 : |lamU| < |lamS|
  · simp [h1, h2, not_lt_of_gt h1]
  · simp [h1, h2, not_lt_of_gt h1]
  · simp [h1, h2, not_lt_of_gt h2]
  · simp [h1, h2, lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hρ), lt_of_le_of_ne (not_lt.mp h2) hlam]
/-- Time reversal negates and swaps eigenvalues and reverses `classifyType`. -/
theorem classifyType_neg {ρ lamS lamU : ℝ} (hρ : ρ ≠ 0) (hlam : |lamS| ≠ |lamU|) :
    classifyType (-ρ) (-lamU) (-lamS) = (classifyType ρ lamS lamU).reverse := by
  rw [classifyType_def, classifyType_def]
  by_cases h1 : ρ < 0 <;> by_cases h2 : |lamU| < |lamS|
  · simp [h1, h2, show ¬(-ρ < 0) by linarith, not_lt_of_gt h2]
  · simp [h1, h2, show ¬(-ρ < 0) by linarith, lt_of_le_of_ne (not_lt.mp h2) hlam]
  · have hρ' := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hρ)
    simp [h1, h2, show -ρ < 0 by linarith, not_lt_of_gt h2]
  · have hρ' := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hρ)
    simp [h1, h2, show -ρ < 0 by linarith, lt_of_le_of_ne (not_lt.mp h2) hlam]

/-- `ψ : ℝ → ℝ²` is a nontrivial solution to the adjoint variational equation along `φ t x`
orthogonal to `f x` at `t = 0`. -/
def IsMelnikovAdjoint (f : E₂ → E₂) (φ : Flow ℝ E₂) (x : E₂) (ψ : ℝ → E₂) : Prop :=
  ψ 0 ≠ 0 ∧ ⟪ψ 0, f x⟫_ℝ = 0 ∧
    ∀ t : ℝ, HasDerivAt ψ (-(fderiv ℝ f (φ t x)).adjoint (ψ t)) t
lemma isMelnikovAdjoint_def (f : E₂ → E₂) (φ : Flow ℝ E₂) (x : E₂) (ψ : ℝ → E₂) :
    IsMelnikovAdjoint f φ x ψ = (ψ 0 ≠ 0 ∧ ⟪ψ 0, f x⟫_ℝ = 0 ∧
      ∀ t : ℝ, HasDerivAt ψ (-(fderiv ℝ f (φ t x)).adjoint (ψ t)) t) := rfl
@[simp] theorem isMelnikovAdjoint_iff {f : E₂ → E₂} {φ : Flow ℝ E₂} {x : E₂} {ψ : ℝ → E₂} :
    IsMelnikovAdjoint f φ x ψ ↔ ψ 0 ≠ 0 ∧ ⟪ψ 0, f x⟫_ℝ = 0 ∧
      ∀ t : ℝ, HasDerivAt ψ (-(fderiv ℝ f (φ t x)).adjoint (ψ t)) t := Iff.rfl

/-- Time reversal reverses a Melnikov adjoint solution via `t ↦ ψ (-t)`. -/
theorem IsMelnikovAdjoint.reverse {f : E₂ → E₂} {φ : Flow ℝ E₂} {x : E₂} {ψ : ℝ → E₂}
    (h : IsMelnikovAdjoint f φ x ψ) : IsMelnikovAdjoint (-f) φ.reverse x (fun t ↦ ψ (-t)) := by
  refine ⟨by simpa using h.1, by simpa [inner_neg_right] using h.2.1, fun t ↦ ?_⟩
  have hcomp : HasDerivAt (ψ ∘ fun s ↦ -s)
      ((-1 : ℝ) • (-(fderiv ℝ f (φ (-t) x)).adjoint (ψ (-t)))) t :=
    (h.2.2 (-t)).scomp t (hasDerivAt_neg t)
  simpa only [Function.comp_def, neg_one_smul, neg_neg, Flow.reverse_apply, fderiv_neg,
    map_neg, neg_apply] using hcomp

/-- General-position parameter and Melnikov splitting condition for **H6**. -/
def HasMelnikovSplitting (F : E₃ → E₂ → E₂) (φ : Flow ℝ E₂) (pq₁ p₂ : E₂) : Prop :=
  ∃ w₀ : E₂, w₀ ≠ 0 ∧ (fderiv ℝ (F 0) pq₁).adjoint w₀ = 0 ∧
    (∃ δμ : E₃, ⟪w₀, fderiv ℝ (fun μ ↦ F μ pq₁) 0 δμ⟫_ℝ ≠ 0) ∧
    ∃ x₁ ∈ heteroclinicGamma1 φ pq₁ p₂, ∃ x₂ ∈ heteroclinicGamma2 φ pq₁ p₂,
    ∃ ψ₁ ψ₂ : ℝ → E₂, IsMelnikovAdjoint (F 0) φ x₁ ψ₁ ∧ IsMelnikovAdjoint (F 0) φ x₂ ψ₂ ∧
      ∀ c₁ c₂ : ℝ, ∃ δμ : E₃,
        ⟪w₀, fderiv ℝ (fun μ ↦ F μ pq₁) 0 δμ⟫_ℝ = 0 ∧
        MeasureTheory.Integrable (fun t : ℝ ↦ ⟪ψ₁ t, fderiv ℝ (fun μ ↦ F μ (φ t x₁)) 0 δμ⟫_ℝ) ∧
        MeasureTheory.Integrable (fun t : ℝ ↦ ⟪ψ₂ t, fderiv ℝ (fun μ ↦ F μ (φ t x₂)) 0 δμ⟫_ℝ) ∧
        (∫ t : ℝ, ⟪ψ₁ t, fderiv ℝ (fun μ ↦ F μ (φ t x₁)) 0 δμ⟫_ℝ) = c₁ ∧
        (∫ t : ℝ, ⟪ψ₂ t, fderiv ℝ (fun μ ↦ F μ (φ t x₂)) 0 δμ⟫_ℝ) = c₂

/-- Hypothesis **H6**: `F : ℝ³ → ℝ² → ℝ²` is a `C²` three-parameter planar unfolding on an open
neighborhood `U` of the non-central SNICeroclinic loop `(φ, F 0)` satisfying
`HasMelnikovSplitting`. -/
def IsPlanarSniceroclinicUnfolding (U : Set E₂) (F : E₃ → E₂ → E₂) (φ : Flow ℝ E₂)
    (pq₁ p₂ : E₂) (ρ lamS lamU : ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry F) (Set.univ ×ˢ U) ∧
    IsNonCentralSniceroclinicLoop U φ (F 0) pq₁ p₂ ∧
    IsPlanarSaddleNode (F 0) pq₁ ρ ∧ IsPlanarHyperbolicSaddle (F 0) p₂ lamS lamU ∧
    HasMelnikovSplitting F φ pq₁ p₂
lemma isPlanarSniceroclinicUnfolding_def (U : Set E₂) (F : E₃ → E₂ → E₂) (φ : Flow ℝ E₂)
    (pq₁ p₂ : E₂) (ρ lamS lamU : ℝ) :
    IsPlanarSniceroclinicUnfolding U F φ pq₁ p₂ ρ lamS lamU =
      (ContDiffOn ℝ 2 (Function.uncurry F) (Set.univ ×ˢ U) ∧
        IsNonCentralSniceroclinicLoop U φ (F 0) pq₁ p₂ ∧
        IsPlanarSaddleNode (F 0) pq₁ ρ ∧ IsPlanarHyperbolicSaddle (F 0) p₂ lamS lamU ∧
        HasMelnikovSplitting F φ pq₁ p₂) := rfl
@[simp] theorem isPlanarSniceroclinicUnfolding_iff {U : Set E₂} {F : E₃ → E₂ → E₂}
    {φ : Flow ℝ E₂} {pq₁ p₂ : E₂} {ρ lamS lamU : ℝ} :
    IsPlanarSniceroclinicUnfolding U F φ pq₁ p₂ ρ lamS lamU ↔
      ContDiffOn ℝ 2 (Function.uncurry F) (Set.univ ×ˢ U) ∧
        IsNonCentralSniceroclinicLoop U φ (F 0) pq₁ p₂ ∧
        IsPlanarSaddleNode (F 0) pq₁ ρ ∧ IsPlanarHyperbolicSaddle (F 0) p₂ lamS lamU ∧
        HasMelnikovSplitting F φ pq₁ p₂ := Iff.rfl

/-- Time reversal preserves `IsPlanarSniceroclinicUnfolding` on `U` with negated parameter data. -/
theorem IsPlanarSniceroclinicUnfolding.neg {U : Set E₂} {F : E₃ → E₂ → E₂} {φ : Flow ℝ E₂}
    {pq₁ p₂ : E₂} {ρ lamS lamU : ℝ} (h : IsPlanarSniceroclinicUnfolding U F φ pq₁ p₂ ρ lamS lamU) :
    IsPlanarSniceroclinicUnfolding U (-F) φ.reverse pq₁ p₂ (-ρ) (-lamU) (-lamS) := by
  rcases h with ⟨hcd, hloop, hsn, hhyp, w₀, hw₀, hadj, ⟨δμ₀, hδμ₀⟩,
    x₁, hx₁, x₂, hx₂, ψ₁, ψ₂, hψ₁, hψ₂, hmel⟩
  have hF0 : (-F) 0 = -(F 0) := rfl
  have hfn_μ : ∀ y, (fun μ ↦ (-F) μ y) = -(fun μ ↦ F μ y) := fun _ ↦ rfl
  have hcd_neg : ContDiffOn ℝ 2 (Function.uncurry (-F)) (Set.univ ×ˢ U) := by
    have huncurry : Function.uncurry (-F) = -Function.uncurry F := by ext ⟨μ, y⟩; rfl
    exact huncurry ▸ hcd.neg
  refine ⟨hcd_neg, hloop.reverse, hsn.neg, hhyp.neg, w₀, hw₀,
    by simp [hF0, fderiv_neg, hadj],
    ⟨δμ₀, by simpa [hfn_μ, fderiv_neg, inner_neg_right] using hδμ₀⟩,
    x₂, by simpa using hx₂, x₁, by simpa using hx₁,
    fun t ↦ ψ₂ (-t), fun t ↦ ψ₁ (-t), hF0 ▸ hψ₂.reverse, hF0 ▸ hψ₁.reverse, fun c₁ c₂ ↦ ?_⟩
  obtain ⟨δμ, hker, hint₁, hint₂, heq₁, heq₂⟩ := hmel (-c₂) (-c₁)
  have heq_int : ∀ (x : E₂) (ψ : ℝ → E₂),
      (fun t : ℝ ↦ ⟪ψ (-t), fderiv ℝ (fun μ ↦ (-F) μ (φ.reverse t x)) 0 δμ⟫_ℝ) =
        fun t : ℝ ↦ -⟪ψ (-t), fderiv ℝ (fun μ ↦ F μ (φ (-t) x)) 0 δμ⟫_ℝ := fun x ψ ↦ by
    ext t; rw [Flow.reverse_apply, hfn_μ, fderiv_neg]; simp [inner_neg_right]
  refine ⟨δμ, by simpa [hfn_μ, fderiv_neg, inner_neg_right] using hker,
    heq_int x₂ ψ₂ ▸ hint₂.comp_neg.neg, heq_int x₁ ψ₁ ▸ hint₁.comp_neg.neg, ?_, ?_⟩
  · rw [heq_int x₂ ψ₂, MeasureTheory.integral_neg, MeasureTheory.integral_neg_eq_self
        (fun t : ℝ ↦ ⟪ψ₂ t, fderiv ℝ (fun μ ↦ F μ (φ t x₂)) 0 δμ⟫_ℝ) MeasureTheory.volume,
      heq₂, neg_neg]
  · rw [heq_int x₁ ψ₁, MeasureTheory.integral_neg, MeasureTheory.integral_neg_eq_self
        (fun t : ℝ ↦ ⟪ψ₁ t, fderiv ℝ (fun μ ↦ F μ (φ t x₁)) 0 δμ⟫_ℝ) MeasureTheory.volume,
      heq₁, neg_neg]
end PlanarSpecializations

/-! ### 1D interval contraction and escape lemmas on `Set.Icc a b` -/
section IntervalContractionAndEscape

/-- Banach contraction on `Icc a b` (`a < b`): unique fixed point `xStar ∈ Icc a b`, global
convergence of iterates `F^[n] x → xStar` for all `x ∈ Icc a b`, and boundary exclusion. -/
theorem existsUnique_fixedPt_of_mapsTo_lipschitzOnWith_Icc {a b : ℝ} {q : ℝ≥0} {F : ℝ → ℝ}
    (hab : a < b) (hmaps : MapsTo F (Icc a b) (Icc a b))
    (hlip : LipschitzOnWith q F (Icc a b)) (hq : q < 1) :
    ∃ xStar ∈ Icc a b, F xStar = xStar ∧ (∀ y ∈ Icc a b, F y = y → y = xStar) ∧
      (∀ x ∈ Icc a b, Tendsto (fun n ↦ F^[n] x) atTop (𝓝 xStar)) ∧
      (a < F a → xStar ∈ Ioc a b) ∧ (F b < b → xStar ∈ Ico a b) := by
  have hcw : ContractingWith q (hmaps.restrict F (Icc a b) (Icc a b)) :=
    ⟨hq, fun x y ↦ hlip x.2 y.2⟩
  obtain ⟨xStar, hxStar_mem, hxStar_fix, _, _⟩ := hcw.exists_fixedPoint'
    isClosed_Icc.isComplete hmaps (left_mem_Icc.mpr hab.le) (edist_ne_top a (F a))
  have huniq : ∀ y ∈ Icc a b, F y = y → y = xStar := fun y hy hFy ↦ by
    have hdist : dist y xStar ≤ (q : ℝ) * dist y xStar := by
      have h1 := hlip.dist_le_mul y hy xStar hxStar_mem; rwa [hFy, hxStar_fix.eq] at h1
    exact dist_le_zero.mp
      (nonpos_of_mul_nonpos_right (by linarith) (sub_pos.mpr (NNReal.coe_lt_one.mpr hq)))
  have htend : ∀ x ∈ Icc a b, Tendsto (fun n ↦ F^[n] x) atTop (𝓝 xStar) := fun x hx ↦ by
    obtain ⟨yStar, hyStar_mem, hyStar_fix, hy_tend, _⟩ :=
      hcw.exists_fixedPoint' isClosed_Icc.isComplete hmaps hx (edist_ne_top x (F x))
    rwa [huniq yStar hyStar_mem hyStar_fix.eq] at hy_tend
  exact ⟨xStar, hxStar_mem, hxStar_fix.eq, huniq, htend,
    fun hFa ↦ ⟨lt_of_le_of_ne hxStar_mem.1 fun h ↦
      lt_irrefl _ (by rwa [h, hxStar_fix.eq] at hFa), hxStar_mem.2⟩,
    fun hFb ↦ ⟨hxStar_mem.1, lt_of_le_of_ne hxStar_mem.2 fun h ↦
      lt_irrefl _ (by rwa [← h, hxStar_fix.eq] at hFb)⟩⟩

/-- Left escape of a contraction on `Icc a b`: if `F a < a`, then `F` has no fixed point in
`Icc a b` and every orbit starting in `Icc a b` escapes strictly to the left of `a`. -/
theorem no_fixedPt_and_escape_left_of_lt_left {a b : ℝ} {q : ℝ≥0} {F : ℝ → ℝ}
    (hab : a ≤ b) (hlip : LipschitzOnWith q F (Icc a b)) (hq : q < 1) (hFa : F a < a) :
    (∀ x ∈ Icc a b, F x ≠ x) ∧ ∀ x ∈ Icc a b, ∃ n : ℕ, F^[n] x < a := by
  have hstep : ∀ x ∈ Icc a b, F x ≤ x - (a - F a) := fun x hx ↦ by
    have hdist := hlip.dist_le_mul x hx a (left_mem_Icc.mpr hab)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hdist
    have hq_le : (q : ℝ) * (x - a) ≤ x - a := mul_le_of_le_one_left (sub_nonneg.mpr hx.1) hq.le
    linarith [le_abs_self (F x - F a)]
  refine ⟨fun x hx _ ↦ by linarith [hstep x hx], fun x hx ↦ ?_⟩
  by_contra! hstay
  have hind : ∀ n : ℕ, F^[n] x ∈ Icc a b ∧ F^[n] x ≤ x - (n : ℝ) * (a - F a) := fun n ↦ by
    induction n with
    | zero => simpa using hx
    | succ k ih =>
      have hk := hstay (k + 1); rw [Function.iterate_succ_apply'] at hk ⊢
      refine ⟨⟨hk, by linarith [hstep _ ih.1, ih.1.2]⟩, ?_⟩
      push_cast; linarith [hstep _ ih.1, ih.2]
  obtain ⟨n, hn⟩ := exists_nat_gt ((x - a) / (a - F a))
  have hmul : x - a < (n : ℝ) * (a - F a) := (div_lt_iff₀ (sub_pos.mpr hFa)).mp hn
  linarith [(hind n).1.1, (hind n).2]

/-- Right escape of a contraction on `Icc a b`: if `b < F b`, then `F` has no fixed point in
`Icc a b` and every orbit starting in `Icc a b` escapes strictly to the right of `b`. -/
theorem no_fixedPt_and_escape_right_of_gt_right {a b : ℝ} {q : ℝ≥0} {F : ℝ → ℝ}
    (hab : a ≤ b) (hlip : LipschitzOnWith q F (Icc a b)) (hq : q < 1) (hFb : b < F b) :
    (∀ x ∈ Icc a b, F x ≠ x) ∧ ∀ x ∈ Icc a b, ∃ n : ℕ, b < F^[n] x := by
  let G : ℝ → ℝ := fun y ↦ -F (-y)
  have hlipG : LipschitzOnWith q G (Icc (-b) (-a)) := fun y₁ hy₁ y₂ hy₂ ↦ by
    simpa [G, edist_neg_neg] using hlip ⟨le_neg.mp hy₁.2, neg_le.mp hy₁.1⟩
      ⟨le_neg.mp hy₂.2, neg_le.mp hy₂.1⟩
  obtain ⟨hnofix, hesc⟩ := no_fixedPt_and_escape_left_of_lt_left (neg_le_neg hab) hlipG hq
    (by simpa [G] using neg_lt_neg hFb)
  have hiter : ∀ (n : ℕ) (y : ℝ), G^[n] y = -(F^[n] (-y)) := fun n y ↦ by
    induction n with | zero => simp | succ k ih => simp [Function.iterate_succ_apply', ih, G]
  refine ⟨fun x hx heq ↦ hnofix (-x) ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩ (by simp [G, heq]),
    fun x hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := hesc (-x) ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
  rw [hiter n (-x), neg_neg] at hn; exact ⟨n, by linarith⟩
end IntervalContractionAndEscape
end Papers.arxiv_2412_12298
