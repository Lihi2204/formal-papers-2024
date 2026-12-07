module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blixt, Alejandro Jiménez Cano, Aneta
   Wojnar, "Foliation-generating observers under Lorentz transformations", arXiv:2408.16513
   (v2), https://arxiv.org/abs/2408.16513, DOI: https://doi.org/10.3390/sym16101384. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2408_16513.LorentzTransform

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Ferraro–Guzmán Local Boost-Rotation in Minkowski Spacetime (Section 4.4.1)

This module formalizes Example 1 (Section 4.4.1) of Blixt, Jiménez Cano, and Wojnar,
*Foliation-generating observers under Lorentz transformations* (`arXiv:2408.16513v2`), covering the
Ferraro–Guzmán local Lorentz transformation `Λ(χ, α)` on an open chart of 4D Minkowski spacetime,
its commuting boost-rotation factorization, independence of the observer and foliation condition
from the local rotation angle `α`, explicit vorticity matrix, and exact foliation criterion
`∂_x χ = ∂_y χ = 0` under standard Lean axioms.

## Main declarations

* `ferraroLorentzMatrix`, `ferraroRotMatrix`, `ferraroBoostMatrix`: the `4 × 4` Lorentz
  boost-rotation matrix `Λ(χ, α)`, spatial `(x, y)`-rotation `R(α)`, and `(t, z)`-boost `B(χ)`.
* `isPureLorentzRotation_ferraroRotMatrix`, `isLorentzMatrix_ferraroBoostMatrix`,
  `ferraroLorentzMatrix_eq_boost_mul_rot`, `ferraroBoostMatrix_commute_rotMatrix`,
  `ferraroLorentzMatrix_eq_rot_mul_boost`, `isLorentzMatrix_ferraroLorentzMatrix`: Lorentz-group
  membership and commuting factorization `Λ(χ, α) = B(χ) R(α) = R(α) B(χ)`.
* `ferraroBaseTetrad`, `ferraroTransformedTetrad`, `ferraroBoostedTetrad`,
  `ferraroBoostedTetrad_lorentzTransform_rot`, `ferraroTransformedObserver_eq_boostedObserver`,
  `ferraroTransformedObserver_coords`: transformed orthonormal tetrads and proof that the
  associated observer depends only on `χ`.
* `ferraroVorticityMatrix`, `ferraroTransformedObserver_vorticity_basis`,
  `ferraroTransformedObserver_vorticity_eq_zero_iff`,
  `ferraroTransformedObserver_isDistFoliation_iff`,
  `ferraroTransformedObserver_isInvolutiveDistribution_iff`, `ferraroSample_isDistFoliation`:
  explicit vorticity matrix, exact foliation characterization `∂_x χ = 0 ∧ ∂_y χ = 0`, and
  non-vacuous foliating and non-foliating examples on `ℝ⁴`.

## Source correspondence

* `mainv2.tex` (`arXiv:2408.16513v2`), Section 4.4.1 (Example 1,
  lines 584–613, Eqs. (588), (598), (604), foliation condition `∂_x χ = 0 = ∂_y χ`):
  `ferraroLorentzMatrix`, `ferraroRotMatrix`, `ferraroBoostMatrix`,
  `ferraroLorentzMatrix_eq_boost_mul_rot`, `ferraroBoostMatrix_commute_rotMatrix`,
  `ferraroTransformedObserver_eq_boostedObserver`, `ferraroTransformedObserver_vorticity_basis`,
  `ferraroTransformedObserver_isDistFoliation_iff`.

-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Module Set TauCeti
  TauCeti.Manifold Topology VectorField
open scoped Bundle ContDiff Manifold Matrix

namespace Papers.arxiv_2408_16513

/-! ### Internal Smoothness and Minkowski Helpers -/

private theorem contDiff_coord {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff

private theorem contMDiff_of_contDiffOn {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ (fun x : U ↦ f x.1) := fun x₀ ↦
  (hf.contDiffAt (U.isOpen.mem_nhds x₀.2)).contMDiffAt.comp x₀
    (contMDiff_subtype_val (U := U)).contMDiffAt

private theorem minkowskiDiag_three (A : Fin 4) :
    minkowskiDiag 3 A = if A = 0 then -1 else 1 := by
  fin_cases A
  · exact minkowskiDiag_zero 3
  · exact minkowskiDiag_succ 3 0
  · exact minkowskiDiag_succ 3 1
  · exact minkowskiDiag_succ 3 2

private theorem minkowskiMatrix4_apply (i j : Fin 4) :
    minkowskiMatrix4 i j = if i = j then if i = 0 then -1 else 1 else 0 := by
  rw [← minkowskiEta_three_eq, minkowskiEta_apply, minkowskiDiag_three]

/-! ### Ferraro–Guzmán Local Boost-Rotation in Minkowski Spacetime -/

section FerraroGuzman

/-- The local Lorentz boost-rotation matrix `Λ(χ, α)` in Minkowski spacetime combining a spatial
`(x, y)`-plane rotation by `α` and a `(t, z)`-boost by `-χ`. -/
def ferraroLorentzMatrix (χ α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![Real.cosh χ, 0, 0, Real.sinh χ], ![0, Real.cos α, -Real.sin α, 0],
      ![0, Real.sin α, Real.cos α, 0], ![Real.sinh χ, 0, 0, Real.cosh χ]]

/-- The pure spatial rotation matrix `R(α)` in the `(x, y)`-plane. -/
def ferraroRotMatrix (α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0], ![0, Real.cos α, -Real.sin α, 0],
    ![0, Real.sin α, Real.cos α, 0], ![0, 0, 0, 1]]

/-- The pure Lorentz boost matrix `B(χ)` along the `z`-direction with rapidity `-χ`. -/
def ferraroBoostMatrix (χ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![Real.cosh χ, 0, 0, Real.sinh χ], ![0, 1, 0, 0],
    ![0, 0, 1, 0], ![Real.sinh χ, 0, 0, Real.cosh χ]]

/-- The `(x, y)`-rotation `ferraroRotMatrix α` is a pure Lorentz rotation. -/
theorem isPureLorentzRotation_ferraroRotMatrix (α : ℝ) :
    IsPureLorentzRotation (ferraroRotMatrix α) := by
  have hsc : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  rw [isPureLorentzRotation_def, isLorentzMatrix_three_iff]
  refine ⟨?_, fun A ↦ by fin_cases A <;> simp [ferraroRotMatrix],
    fun A ↦ by fin_cases A <;> simp [ferraroRotMatrix]⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ferraroRotMatrix, Matrix.mul_apply, Fin.sum_univ_four, minkowskiMatrix4_apply] <;>
    nlinarith [hsc]

/-- The `(t, z)`-boost `ferraroBoostMatrix χ` is a Lorentz matrix. -/
theorem isLorentzMatrix_ferraroBoostMatrix (χ : ℝ) :
    IsLorentzMatrix (ferraroBoostMatrix χ) := by
  have hcs : Real.cosh χ ^ 2 - Real.sinh χ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq χ
  rw [isLorentzMatrix_three_iff]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ferraroBoostMatrix, Matrix.mul_apply, Fin.sum_univ_four, minkowskiMatrix4_apply] <;>
    nlinarith [hcs]

/-- Decomposition `Λ(χ, α) = B(χ) * R(α)` of the Ferraro–Guzmán Lorentz matrix into a boost and a
spatial rotation. -/
theorem ferraroLorentzMatrix_eq_boost_mul_rot (χ α : ℝ) :
    ferraroLorentzMatrix χ α = ferraroBoostMatrix χ * ferraroRotMatrix α := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ferraroLorentzMatrix, ferraroBoostMatrix, ferraroRotMatrix, Matrix.mul_apply,
      Fin.sum_univ_four]

/-- The boost `B(χ)` and the `(x, y)`-rotation `R(α)` commute. -/
theorem ferraroBoostMatrix_commute_rotMatrix (χ α : ℝ) :
    Commute (ferraroBoostMatrix χ) (ferraroRotMatrix α) := by
  rw [Commute, SemiconjBy]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [ferraroBoostMatrix, ferraroRotMatrix, Matrix.mul_apply, Fin.sum_univ_four]

/-- Commuted factorization `Λ(χ, α) = R(α) * B(χ)`. -/
theorem ferraroLorentzMatrix_eq_rot_mul_boost (χ α : ℝ) :
    ferraroLorentzMatrix χ α = ferraroRotMatrix α * ferraroBoostMatrix χ := by
  rw [ferraroLorentzMatrix_eq_boost_mul_rot, (ferraroBoostMatrix_commute_rotMatrix χ α).eq]

/-- The combined boost-rotation matrix `ferraroLorentzMatrix χ α` is a Lorentz matrix. -/
theorem isLorentzMatrix_ferraroLorentzMatrix (χ α : ℝ) :
    IsLorentzMatrix (ferraroLorentzMatrix χ α) := by
  rw [ferraroLorentzMatrix_eq_boost_mul_rot]
  exact (isLorentzMatrix_ferraroBoostMatrix χ).mul
    (isPureLorentzRotation_ferraroRotMatrix α).isLorentzMatrix

/-- The trivial coordinate orthonormal tetrad `e_A = ∂_A` on any open subset
`U : TopologicalSpace.Opens (Fin 4 → ℝ)` of 4D Minkowski spacetime. -/
def ferraroBaseTetrad (U : TopologicalSpace.Opens (Fin 4 → ℝ)) :
    OrthonormalTetrad 3 (minkowskiMetric4 U) where
  vec A := chartCoordSection U A
  ortho x A B := by
    rw [chartCoordSection_apply, chartCoordSection_apply, minkowskiMetric4_apply_basis,
      minkowskiEta_three_eq]

@[simp]
theorem ferraroBaseTetrad_vec_apply (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (A : Fin 4) (x : U) : (ferraroBaseTetrad U).vec A x = chartCoordBasis U x A :=
  chartCoordSection_apply U A x

private theorem contMDiff_ferraroLorentzMatrix (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    {χ α : (Fin 4 → ℝ) → ℝ} (hχ : ContDiffOn ℝ ∞ χ U) (hα : ContDiffOn ℝ ∞ α U) (A B : Fin 4) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) ∞ (fun x : U ↦ ferraroLorentzMatrix (χ x.1) (α x.1) A B) := by
  refine contMDiff_of_contDiffOn (U := U) (f := fun x ↦ ferraroLorentzMatrix (χ x) (α x) A B) ?_
  fin_cases A <;> fin_cases B <;> simp only [ferraroLorentzMatrix, Matrix.of_apply] <;>
    first
    | exact Real.contDiff_cosh.comp_contDiffOn hχ | exact Real.contDiff_sinh.comp_contDiffOn hχ
    | exact Real.contDiff_cos.comp_contDiffOn hα | exact Real.contDiff_sin.comp_contDiffOn hα
    | exact (Real.contDiff_sin.comp_contDiffOn hα).neg | exact contDiffOn_const

private theorem contMDiff_ferraroBoostMatrix (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    {χ : (Fin 4 → ℝ) → ℝ} (hχ : ContDiffOn ℝ ∞ χ U) (A B : Fin 4) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) ∞ (fun x : U ↦ ferraroBoostMatrix (χ x.1) A B) := by
  simpa only [show ∀ x, ferraroBoostMatrix (χ x) = ferraroLorentzMatrix (χ x) 0 from fun x ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ferraroBoostMatrix, ferraroLorentzMatrix]]
    using contMDiff_ferraroLorentzMatrix U hχ contDiffOn_const A B

private theorem contMDiff_ferraroRotMatrix (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    {α : (Fin 4 → ℝ) → ℝ} (hα : ContDiffOn ℝ ∞ α U) (A B : Fin 4) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) ∞ (fun x : U ↦ ferraroRotMatrix (α x.1) A B) := by
  simpa only [show ∀ x, ferraroRotMatrix (α x) = ferraroLorentzMatrix 0 (α x) from fun x ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ferraroRotMatrix, ferraroLorentzMatrix]]
    using contMDiff_ferraroLorentzMatrix U contDiffOn_const hα A B

/-- The Ferraro–Guzmán locally boost-rotated tetrad on `U ⊆ ℝ⁴` obtained by applying
`ferraroLorentzMatrix (χ x) (α x)` to `ferraroBaseTetrad U`. -/
def ferraroTransformedTetrad (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (χ α : (Fin 4 → ℝ) → ℝ) (hχ : ContDiffOn ℝ ∞ χ U) (hα : ContDiffOn ℝ ∞ α U) :
    OrthonormalTetrad 3 (minkowskiMetric4 U) :=
  (ferraroBaseTetrad U).lorentzTransform (fun x ↦ ferraroLorentzMatrix (χ x.1) (α x.1))
    (contMDiff_ferraroLorentzMatrix U hχ hα)
    (fun x ↦ isLorentzMatrix_ferraroLorentzMatrix (χ x.1) (α x.1))

/-- The purely boosted tetrad on `U ⊆ ℝ⁴` obtained by applying `ferraroBoostMatrix (χ x)` to
`ferraroBaseTetrad U` (with zero rotation). -/
def ferraroBoostedTetrad (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (χ : (Fin 4 → ℝ) → ℝ) (hχ : ContDiffOn ℝ ∞ χ U) :
    OrthonormalTetrad 3 (minkowskiMetric4 U) :=
  (ferraroBaseTetrad U).lorentzTransform (fun x ↦ ferraroBoostMatrix (χ x.1))
    (contMDiff_ferraroBoostMatrix U hχ) (fun x ↦ isLorentzMatrix_ferraroBoostMatrix (χ x.1))

/-- Applying the pure rotation `ferraroRotMatrix (α x)` to `ferraroBoostedTetrad` yields
`ferraroTransformedTetrad`. -/
theorem ferraroBoostedTetrad_lorentzTransform_rot (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (χ α : (Fin 4 → ℝ) → ℝ) (hχ : ContDiffOn ℝ ∞ χ U) (hα : ContDiffOn ℝ ∞ α U)
    {hrot : ∀ A B, ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ) ∞ (fun x : U ↦ ferraroRotMatrix (α x.1) A B)} :
    (ferraroBoostedTetrad U χ hχ).lorentzTransform (fun x ↦ ferraroRotMatrix (α x.1)) hrot
        (fun x ↦ (isPureLorentzRotation_ferraroRotMatrix (α x.1)).isLorentzMatrix) =
      ferraroTransformedTetrad U χ α hχ hα := by
  ext A x : 3
  simp only [ferraroBoostedTetrad, ferraroTransformedTetrad,
    OrthonormalTetrad.lorentzTransform_vec_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [← Finset.sum_smul, ferraroLorentzMatrix_eq_boost_mul_rot, Matrix.mul_apply]
  exact congrArg (· • (ferraroBaseTetrad U).vec C x)
    (Finset.sum_congr rfl fun B _ ↦ mul_comm _ _)

/-- The local rotation parameter `α` leaves the Ferraro–Guzmán observer completely unchanged:
`(ferraroTransformedTetrad U χ α hχ hα).observer = (ferraroBoostedTetrad U χ hχ).observer`. -/
theorem ferraroTransformedObserver_eq_boostedObserver (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (χ α : (Fin 4 → ℝ) → ℝ) (hχ : ContDiffOn ℝ ∞ χ U) (hα : ContDiffOn ℝ ∞ α U) :
    (ferraroTransformedTetrad U χ α hχ hα).observer =
      (ferraroBoostedTetrad U χ hχ).observer := by
  rw [← ferraroBoostedTetrad_lorentzTransform_rot U χ α hχ hα
    (hrot := contMDiff_ferraroRotMatrix U hα)]
  exact (ferraroBoostedTetrad U χ hχ).lorentzTransform_observer_eq_of_pureRotation
    (fun x ↦ ferraroRotMatrix (α x.1)) (contMDiff_ferraroRotMatrix U hα)
    (fun x ↦ isPureLorentzRotation_ferraroRotMatrix (α x.1))

/-- Coordinate components `(cosh χ, 0, 0, sinh χ)` of the Ferraro–Guzmán transformed observer. -/
theorem ferraroTransformedObserver_coords (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (χ α : (Fin 4 → ℝ) → ℝ) (hχ : ContDiffOn ℝ ∞ χ U) (hα : ContDiffOn ℝ ∞ α U) (x : U) :
    chartTangentEquiv U x ((ferraroTransformedTetrad U χ α hχ hα).observer x) =
      ![Real.cosh (χ x.1), 0, 0, Real.sinh (χ x.1)] := by
  rw [ferraroTransformedTetrad, OrthonormalTetrad.lorentzTransform_observer_apply, map_sum,
    Fin.sum_univ_four]
  ext μ; fin_cases μ <;> simp [ferraroLorentzMatrix, ferraroBaseTetrad_vec_apply]

/-- Coordinate component matrix of the vorticity `2`-form `ω_{μν}` of the Ferraro–Guzmán observer
in the coordinate basis `(∂_t, ∂_x, ∂_y, ∂_z)`. -/
def ferraroVorticityMatrix (χ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, -(2⁻¹ : ℝ) * Real.sinh (χ x) * partialDeriv χ 1 x,
        -(2⁻¹ : ℝ) * Real.sinh (χ x) * partialDeriv χ 2 x, 0],
      ![(2⁻¹ : ℝ) * Real.sinh (χ x) * partialDeriv χ 1 x, 0, 0,
        -(2⁻¹ : ℝ) * Real.cosh (χ x) * partialDeriv χ 1 x],
      ![(2⁻¹ : ℝ) * Real.sinh (χ x) * partialDeriv χ 2 x, 0, 0,
        -(2⁻¹ : ℝ) * Real.cosh (χ x) * partialDeriv χ 2 x],
      ![0, (2⁻¹ : ℝ) * Real.cosh (χ x) * partialDeriv χ 1 x,
        (2⁻¹ : ℝ) * Real.cosh (χ x) * partialDeriv χ 2 x, 0]]

private def ferraroObsVec (χ : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![Real.cosh (χ y), 0, 0, Real.sinh (χ y)]

private theorem contDiffOn_ferraroObsVec {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {χ : (Fin 4 → ℝ) → ℝ} (hχ : ContDiffOn ℝ ∞ χ U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun y ↦ ferraroObsVec χ y i) U := by
  fin_cases i <;> simp only [ferraroObsVec]
  · exact Real.contDiff_cosh.comp_contDiffOn hχ
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact Real.contDiff_sinh.comp_contDiffOn hχ

/-- Explicit evaluation of the vorticity tensor of the Ferraro–Guzmán observer on the coordinate
basis `(∂_t, ∂_x, ∂_y, ∂_z)`. -/
theorem ferraroTransformedObserver_vorticity_basis (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (χ α : (Fin 4 → ℝ) → ℝ) (hχ : ContDiffOn ℝ ∞ χ U) (hα : ContDiffOn ℝ ∞ α U)
    (x : U) (μ ν : Fin 4) :
    (ferraroTransformedTetrad U χ α hχ hα).observer.vorticity x
        (chartCoordBasis U x μ) (chartCoordBasis U x ν) =
      ferraroVorticityMatrix χ x.1 μ ν := by
  let u := (ferraroTransformedTetrad U χ α hχ hα).observer
  let V := ferraroObsVec χ
  have hV := contDiffOn_ferraroObsVec (U := U) hχ
  have hu_sec : (u : Π y : U, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y) = ⇑(chartVecSection U V hV) :=
    funext fun y ↦ (chartTangentEquiv U y).injective (by
      rw [ferraroTransformedObserver_coords, chartTangentEquiv_chartVecSection]; rfl)
  have hχ_diff : DifferentiableAt ℝ χ x.1 :=
    (hχ.contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have hd0 (ρ : Fin 4) :
      partialDeriv (fun y ↦ Real.cosh (χ y)) ρ x.1 = Real.sinh (χ x.1) * partialDeriv χ ρ x.1 := by
    rw [partialDeriv_comp_scalar (Real.differentiable_cosh _) hχ_diff, Real.deriv_cosh]
  have hd3 (ρ : Fin 4) :
      partialDeriv (fun y ↦ Real.sinh (χ y)) ρ x.1 = Real.cosh (χ x.1) * partialDeriv χ ρ x.1 := by
    rw [partialDeriv_comp_scalar (Real.differentiable_sinh _) hχ_diff, Real.deriv_sinh]
  have hcov (ρ σ : Fin 4) :
      minkowskiMetric4 U x ((minkowskiMetric4 U).leviCivitaConnection u x (chartCoordBasis U x ρ))
          (chartCoordBasis U x σ) =
        minkowskiMatrix4 σ σ * partialDeriv (fun y ↦ V y σ) ρ x.1 := by
    rw [hu_sec]; exact minkowskiMetric4_covDeriv_basis U V hV x ρ σ
  have hu_exp : u x =
      Real.cosh (χ x.1) • chartCoordBasis U x 0 + Real.sinh (χ x.1) • chartCoordBasis U x 3 := by
    conv_lhs => rw [tangent_eq_sum_chartCoordBasis U x (u x)]
    rw [ferraroTransformedObserver_coords, Fin.sum_univ_four]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have haccel (σ : Fin 4) :
      minkowskiMetric4 U x (u.accel x) (chartCoordBasis U x σ) =
        Real.cosh (χ x.1) * (minkowskiMatrix4 σ σ * partialDeriv (fun y ↦ V y σ) 0 x.1) +
          Real.sinh (χ x.1) * (minkowskiMatrix4 σ σ * partialDeriv (fun y ↦ V y σ) 3 x.1) := by
    rw [ObserverField.accel_def, hu_exp, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hcov 0 σ, hcov 3 σ]
  have hdiag (σ : Fin 4) : minkowskiMatrix4 σ σ = if σ = 0 then -1 else 1 := by
    rw [minkowskiMatrix4_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hu_pair (σ : Fin 4) :
      minkowskiMetric4 U x (u x) (chartCoordBasis U x σ) = minkowskiMatrix4 σ σ * V x.1 σ := by
    rw [minkowskiMetric4_apply, ferraroTransformedObserver_coords,
      chartTangentEquiv_chartCoordBasis]
    fin_cases σ <;> simp [hdiag, V, ferraroObsVec]
  have hcs : Real.cosh (χ x.1) ^ 2 - Real.sinh (χ x.1) ^ 2 - 1 = 0 := by
    linarith [Real.cosh_sq_sub_sinh_sq (χ x.1)]
  rw [ObserverField.vorticity_apply, hcov ν μ, hcov μ ν, haccel μ, haccel ν, hu_pair ν, hu_pair μ]
  have hf4 (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hf4 μ with rfl | rfl | rfl | rfl <;> rcases hf4 ν with rfl | rfl | rfl | rfl <;>
    simp only [V, ferraroObsVec, hd0, hd3, partialDeriv_const, hdiag, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, ferraroVorticityMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    first
    | ring1
    | linear_combination (2⁻¹ : ℝ) * (Real.cosh (χ x.1) * partialDeriv χ 0 x.1 +
        Real.sinh (χ x.1) * partialDeriv χ 3 x.1) * hcs
    | linear_combination -(2⁻¹ : ℝ) * (Real.cosh (χ x.1) * partialDeriv χ 0 x.1 +
        Real.sinh (χ x.1) * partialDeriv χ 3 x.1) * hcs

/-- Pointwise vanishing-vorticity criterion for the Ferraro–Guzmán observer:
`ω(x) = 0 ↔ ∂_x χ(x) = 0 ∧ ∂_y χ(x) = 0`, independent of the rotation angle `α`. -/
theorem ferraroTransformedObserver_vorticity_eq_zero_iff (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (χ α : (Fin 4 → ℝ) → ℝ) (hχ : ContDiffOn ℝ ∞ χ U) (hα : ContDiffOn ℝ ∞ α U) (x : U) :
    (ferraroTransformedTetrad U χ α hχ hα).observer.vorticity x = 0 ↔
      partialDeriv χ 1 x.1 = 0 ∧ partialDeriv χ 2 x.1 = 0 := by
  constructor
  · intro h0
    have hc : Real.cosh (χ x.1) ≠ 0 := (Real.cosh_pos (χ x.1)).ne'
    have h31 : (ferraroTransformedTetrad U χ α hχ hα).observer.vorticity x
        (chartCoordBasis U x 3) (chartCoordBasis U x 1) = 0 := by simp [h0]
    have h32 : (ferraroTransformedTetrad U χ α hχ hα).observer.vorticity x
        (chartCoordBasis U x 3) (chartCoordBasis U x 2) = 0 := by simp [h0]
    rw [ferraroTransformedObserver_vorticity_basis] at h31 h32
    simp only [ferraroVorticityMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or, hc] at h31 h32
    exact ⟨h31, h32⟩
  · rintro ⟨hd1, hd2⟩
    refine LinearMap.BilinForm.ext_basis (chartCoordBasis U x) fun μ ν ↦ ?_
    rw [LinearMap.zero_apply, LinearMap.zero_apply, ferraroTransformedObserver_vorticity_basis]
    fin_cases μ <;> fin_cases ν <;> simp [ferraroVorticityMatrix, hd1, hd2]

/-- Exact foliation characterization for the Ferraro–Guzmán transformed observer: it generates an
orthogonal spatial foliation on `U` if and only if `∂_x χ = 0` and `∂_y χ = 0` on `U` (for
arbitrary smooth `α`). -/
theorem ferraroTransformedObserver_isDistFoliation_iff (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (χ α : (Fin 4 → ℝ) → ℝ) (hχ : ContDiffOn ℝ ∞ χ U) (hα : ContDiffOn ℝ ∞ α U) :
    (ferraroTransformedTetrad U χ α hχ hα).observer.almostProduct.IsDistFoliation ↔
      ∀ x ∈ U, partialDeriv χ 1 x = 0 ∧ partialDeriv χ 2 x = 0 := by
  rw [(ferraroTransformedTetrad U χ α hχ hα).observer.spatialDist_isDistFoliation_iff]
  exact ⟨fun h x hx ↦ (ferraroTransformedObserver_vorticity_eq_zero_iff U χ α hχ hα ⟨x, hx⟩).mp
      (h ⟨x, hx⟩),
    fun h x ↦ (ferraroTransformedObserver_vorticity_eq_zero_iff U χ α hχ hα x).mpr (h x.1 x.2)⟩

/-- Frobenius involutivity equivalence for the spatial distribution of the Ferraro–Guzmán
transformed observer on `U`. -/
theorem ferraroTransformedObserver_isInvolutiveDistribution_iff
    (U : TopologicalSpace.Opens (Fin 4 → ℝ))
    (χ α : (Fin 4 → ℝ) → ℝ) (hχ : ContDiffOn ℝ ∞ χ U) (hα : ContDiffOn ℝ ∞ α U) :
    IsInvolutiveDistribution 𝓘(ℝ, Fin 4 → ℝ)
        (ferraroTransformedTetrad U χ α hχ hα).observer.spatialDist ↔
      ∀ x ∈ U, partialDeriv χ 1 x = 0 ∧ partialDeriv χ 2 x = 0 := by
  rw [(ferraroTransformedTetrad U χ α hχ hα).observer.spatialDist_isInvolutiveDistribution_iff,
    ← (ferraroTransformedTetrad U χ α hχ hα).observer.spatialDist_isDistFoliation_iff,
    ferraroTransformedObserver_isDistFoliation_iff]

/-- Non-vacuous witness on `U = ⊤`: `χ(x) = t + z` and `α(x) = x y` satisfy `∂_x χ = 0 = ∂_y χ`
despite inhomogeneous `(x, y)`-dependent rotation `α`, so the transformed observer generates a
global foliation on `ℝ⁴`, whereas `χ(x) = x` violates foliation. -/
theorem ferraroSample_isDistFoliation :
    ∃ (hχ : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 0 + x 3)
        (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ)))
      (hα : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 1 * x 2)
        (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ)))
      (hχ_bad : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 1)
        (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ))),
      (ferraroTransformedTetrad ⊤ (fun x ↦ x 0 + x 3) (fun x ↦ x 1 * x 2)
          hχ hα).observer.almostProduct.IsDistFoliation ∧
        ¬ (ferraroTransformedTetrad ⊤ (fun x ↦ x 1) (fun x ↦ x 1 * x 2)
            hχ_bad hα).observer.almostProduct.IsDistFoliation := by
  refine ⟨((contDiff_coord 0).add (contDiff_coord 3)).contDiffOn,
    ((contDiff_coord 1).mul (contDiff_coord 2)).contDiffOn, (contDiff_coord 1).contDiffOn, ?_, ?_⟩
  · have hd (μ : Fin 4) (x : Fin 4 → ℝ) : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y μ) x :=
      ((contDiff_coord μ).differentiable (by simp)).differentiableAt
    rw [ferraroTransformedObserver_isDistFoliation_iff]
    intro x _; simp only [partialDeriv_add (hd 0 x) (hd 3 x), partialDeriv_proj]; norm_num
  · rw [ferraroTransformedObserver_isDistFoliation_iff]
    intro h; have h0 := (h 0 trivial).1; simp at h0

end FerraroGuzman

end Papers.arxiv_2408_16513
