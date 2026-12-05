module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stjepan Salatovic, Sebastian Krumscheid,
   Florian Wittemann, Luise Kärger, "Reliable Uncertainty Quantification for Fiber Orientation
   in Composite Molding Processes using Multilevel Polynomial Surrogates", arXiv:2412.08459
   (v1), https://arxiv.org/abs/2412.08459. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import PaperLib.Probability.Density.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Quantile

/-!
# Core Definitions for Fiber Orientation Surrogate Uncertainty Quantification

Physical process models, fiber orientation tensors, fourth-order closures, analytical
matrix-exponential operators, forward Euler discretizations, multilevel polynomial surrogates,
statistical risk functionals, geometry-augmented slice statistics, and partial-evaluation
operators formalized from `arXiv:2412.08459v1` under standard Lean axioms.

## Main declarations

* `oddModeIndex`, `channelWaveNumber`, `hagenPoiseuilleTerm`, `hagenPoiseuilleVelocity`,
  `hagenPoiseuilleTrunc`, `channelVelocityGradient`, `zeroShearViscosity`, `crossWlfViscosity`,
  `particleShapeFactor`: rectangular-channel Hagen-Poiseuille flow, Cross-WLF viscosity, and
  Jeffery particle shape factor.
* `IsOrientationTensor`, `isotropicTensor`, `rateOfDeformation`, `vorticityTensor`, `shearRate`,
  `FourthOrderTensor`, `doubleContract`, `kroneckerDelta`, `quadraticClosure`, `linearClosure`,
  `hybridClosure`, `jefferyRHS`, `fteRHS`, `ardRHS`, `iardDiffusionTensor`: orientation tensor
  state space, closures, and Jeffery/FTE/ARD/iARD evolution operators.
* `fin3ProdEquivFin9`, `vecCol`, `matCol`, `kron9`, `traceVec9`, `outer9`, `closureLinearOp9`,
  `traceNormalize`, `mixedFlowTensor`, `ardEffectiveTensor`, `fteGeneratorM`, `ardGeneratorM`,
  `fteAnalyticalSol`, `ardAnalyticalSol`, `fractionalAnisotropy`, `forwardEulerTrajectory`,
  `eulerApproxResponse`: column-major Kronecker/matrix-exponential solutions, fractional
  anisotropy, and forward Euler discretizations.
* `monomialEval`, `polySurrogateEval`, `tensorProductIndexSet`, `weightedDiscreteSeminormSq`,
  `multilevelSurrogate`, `orthoSurrogateEval`, `l2Norm`, `stdDev`, `rvCdf`, `cdfSupDist`,
  `rvQuantile`, `paramMean`, `paramStdDev`, `paramCdf`, `paramQuantile`: polynomial surrogates
  and statistical risk functionals.
* `unitCubeMeasure`, `tensorLegendreBasis`, `ComplCoords`, `complCubeMeasure`, `spliceCoords`,
  `partialEval`, `restrictCompl`, `reducedIndexSet`, `reducedIndexSetInf`, `indexFiber`,
  `indexFiberInf`, `partialEvalC1`, `partialEvalC2Fin`, `partialEvalC2`, `partialEvalRatio`:
  shifted Legendre basis and coordinate-subset partial evaluation on `[0, 1]^d`.

## Source correspondence

* `sec:fluid_dynamics`, `eq:hp`, `eq:visc`, `eq:zero_visc`, `eq:velocity_grad`
  (`arXiv:2412.08459v1` Sec. 2.1-2.2, 4): `oddModeIndex`, `channelWaveNumber`,
  `hagenPoiseuilleTerm`, `hagenPoiseuilleVelocity`, `hagenPoiseuilleTrunc`,
  `channelVelocityGradient`, `zeroShearViscosity`, `crossWlfViscosity`, `particleShapeFactor`.
* `sec:fiber_orientation`, `eq:S_+`, `eq:jeffery`, `eq:fte`, `eq:ard`, `eq:iard_diff_tensor`,
  `apx:analytical_sols`, `eq:fa` (`arXiv:2412.08459v1` Sec. 2.3, 4, App. A):
  `IsOrientationTensor`, `isotropicTensor`, `rateOfDeformation`, `vorticityTensor`, `shearRate`,
  `doubleContract`, `quadraticClosure`, `linearClosure`, `hybridClosure`, `jefferyRHS`, `fteRHS`,
  `ardRHS`, `iardDiffusionTensor`, `fin3ProdEquivFin9`, `vecCol`, `matCol`, `kron9`, `traceVec9`,
  `outer9`, `closureLinearOp9`, `traceNormalize`, `mixedFlowTensor`, `ardEffectiveTensor`,
  `fteGeneratorM`, `ardGeneratorM`, `fteAnalyticalSol`, `ardAnalyticalSol`,
  `fractionalAnisotropy`, `forwardEulerTrajectory`, `eulerApproxResponse`.
* `sec:ml_l2`, `eq:surrogate`, `eq:tensor_product`, `eq:l2_norm`, `eq:semi_norm`, `eq:ml_lsq`,
  `sec:comp_stats`, `sec:ml_l2_error`, `sec:global_surrogates`, `apx:partial_eval`, `eq:ratios`
  (`arXiv:2412.08459v1` Sec. 3, App. B-D): `monomialEval`, `polySurrogateEval`,
  `tensorProductIndexSet`, `l2Norm`, `weightedDiscreteSeminormSq`, `multilevelSurrogate`,
  `orthoSurrogateEval`, `stdDev`, `rvCdf`, `cdfSupDist`, `rvQuantile`, `paramMean`,
  `paramStdDev`, `paramCdf`, `paramQuantile`, `unitCubeMeasure`, `tensorLegendreBasis`,
  `ComplCoords`, `complCubeMeasure`, `spliceCoords`, `partialEval`, `restrictCompl`,
  `reducedIndexSet`, `reducedIndexSetInf`, `indexFiber`, `indexFiberInf`, `partialEvalC1`,
  `partialEvalC2Fin`, `partialEvalC2`, `partialEvalRatio`.
-/

public section

namespace Papers.arxiv_2412_08459

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### Channel Fluid Mechanics and Viscosity Models -/

/-- The `i`-th odd Fourier mode index `2 i + 1` (0-indexed) for rectangular channel flow. -/
def oddModeIndex (i : ℕ) : ℝ := 2 * (i : ℝ) + 1
theorem oddModeIndex_def : oddModeIndex = fun i : ℕ ↦ 2 * (i : ℝ) + 1 := by rfl
@[simp] theorem oddModeIndex_apply (i : ℕ) : oddModeIndex i = 2 * (i : ℝ) + 1 := by rfl

/-- Vertical wave number `(π / h) (2 i + 1)` of the `i`-th odd mode in a channel of height `h`. -/
noncomputable def channelWaveNumber (h : ℝ) (i : ℕ) : ℝ := Real.pi / h * oddModeIndex i
theorem channelWaveNumber_def (h : ℝ) :
    channelWaveNumber h = fun i : ℕ ↦ Real.pi / h * oddModeIndex i := by rfl
@[simp] theorem channelWaveNumber_apply (h : ℝ) (i : ℕ) :
    channelWaveNumber h i = Real.pi / h * oddModeIndex i := by rfl

/-- Single summand of the Hagen-Poiseuille velocity series in a rectangular channel. -/
noncomputable def hagenPoiseuilleTerm (P h w η : ℝ) (i : ℕ) (x y : ℝ) : ℝ :=
  (4 * P * h ^ 2 / (η * Real.pi ^ 3)) * ((1 / oddModeIndex i ^ 3) *
    (1 - Real.cosh (channelWaveNumber h i * (x - w / 2)) /
      Real.cosh (channelWaveNumber h i * (w / 2))) * Real.sin (channelWaveNumber h i * y))
theorem hagenPoiseuilleTerm_def (P h w η : ℝ) (i : ℕ) :
    hagenPoiseuilleTerm P h w η i = fun x y : ℝ ↦ (4 * P * h ^ 2 / (η * Real.pi ^ 3)) *
      ((1 / oddModeIndex i ^ 3) * (1 - Real.cosh (channelWaveNumber h i * (x - w / 2)) /
        Real.cosh (channelWaveNumber h i * (w / 2))) *
        Real.sin (channelWaveNumber h i * y)) := by rfl
@[simp] theorem hagenPoiseuilleTerm_apply (P h w η : ℝ) (i : ℕ) (x y : ℝ) :
    hagenPoiseuilleTerm P h w η i x y = (4 * P * h ^ 2 / (η * Real.pi ^ 3)) *
      ((1 / oddModeIndex i ^ 3) * (1 - Real.cosh (channelWaveNumber h i * (x - w / 2)) /
        Real.cosh (channelWaveNumber h i * (w / 2))) *
        Real.sin (channelWaveNumber h i * y)) := by rfl

/-- Axial Hagen-Poiseuille flow velocity `v(x, y)` in a rectangular channel. -/
noncomputable def hagenPoiseuilleVelocity (P h w η x y : ℝ) : ℝ :=
  ∑' i : ℕ, hagenPoiseuilleTerm P h w η i x y
theorem hagenPoiseuilleVelocity_def (P h w η : ℝ) :
    hagenPoiseuilleVelocity P h w η =
      fun x y : ℝ ↦ ∑' i : ℕ, hagenPoiseuilleTerm P h w η i x y := by rfl
@[simp] theorem hagenPoiseuilleVelocity_apply (P h w η x y : ℝ) :
    hagenPoiseuilleVelocity P h w η x y = ∑' i : ℕ, hagenPoiseuilleTerm P h w η i x y := by rfl

/-- Partial sum of the first `N` odd modes of the Hagen-Poiseuille channel velocity. -/
noncomputable def hagenPoiseuilleTrunc (N : ℕ) (P h w η x y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, hagenPoiseuilleTerm P h w η i x y
theorem hagenPoiseuilleTrunc_def (N : ℕ) (P h w η : ℝ) :
    hagenPoiseuilleTrunc N P h w η =
      fun x y : ℝ ↦ ∑ i ∈ Finset.range N, hagenPoiseuilleTerm P h w η i x y := by rfl
@[simp] theorem hagenPoiseuilleTrunc_apply (N : ℕ) (P h w η x y : ℝ) :
    hagenPoiseuilleTrunc N P h w η x y =
      ∑ i ∈ Finset.range N, hagenPoiseuilleTerm P h w η i x y := by rfl

/-- Spatial velocity gradient matrix `L` for unidirectional axial flow `(0, 0, v(x, y))`. -/
def channelVelocityGradient (vx vy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦ if r = 2 then if c = 0 then vx else if c = 1 then vy else 0 else 0
theorem channelVelocityGradient_def : channelVelocityGradient = fun vx vy : ℝ ↦
    Matrix.of fun r c ↦
      if r = 2 then if c = 0 then vx else if c = 1 then vy else 0 else 0 := by rfl
@[simp] theorem channelVelocityGradient_apply (vx vy : ℝ) (r c : Fin 3) :
    channelVelocityGradient vx vy r c =
      if r = 2 then if c = 0 then vx else if c = 1 then vy else 0 else 0 := by rfl

/-- Zero-shear viscosity `η_0(T)` in the Williams-Landel-Ferry temperature shift relation. -/
noncomputable def zeroShearViscosity (D A₁ A₂ Tstar T : ℝ) : ℝ :=
  D * Real.exp (-(A₁ * (T - Tstar)) / (A₂ + (T - Tstar)))
theorem zeroShearViscosity_def (D A₁ A₂ Tstar : ℝ) : zeroShearViscosity D A₁ A₂ Tstar =
    fun T : ℝ ↦ D * Real.exp (-(A₁ * (T - Tstar)) / (A₂ + (T - Tstar))) := by rfl
@[simp] theorem zeroShearViscosity_apply (D A₁ A₂ Tstar T : ℝ) :
    zeroShearViscosity D A₁ A₂ Tstar T =
      D * Real.exp (-(A₁ * (T - Tstar)) / (A₂ + (T - Tstar))) := by rfl

/-- Shear-rate and temperature-dependent viscosity `η(T)` under the Cross-WLF model. -/
noncomputable def crossWlfViscosity (D A₁ A₂ Tstar tauStar gammaDot n T : ℝ) : ℝ :=
  zeroShearViscosity D A₁ A₂ Tstar T /
    (1 + (zeroShearViscosity D A₁ A₂ Tstar T * gammaDot / tauStar) ^ (1 - n))
theorem crossWlfViscosity_def (D A₁ A₂ Tstar tauStar gammaDot n : ℝ) :
    crossWlfViscosity D A₁ A₂ Tstar tauStar gammaDot n = fun T : ℝ ↦
      zeroShearViscosity D A₁ A₂ Tstar T /
        (1 + (zeroShearViscosity D A₁ A₂ Tstar T * gammaDot / tauStar) ^ (1 - n)) := by rfl
@[simp] theorem crossWlfViscosity_apply (D A₁ A₂ Tstar tauStar gammaDot n T : ℝ) :
    crossWlfViscosity D A₁ A₂ Tstar tauStar gammaDot n T = zeroShearViscosity D A₁ A₂ Tstar T /
      (1 + (zeroShearViscosity D A₁ A₂ Tstar T * gammaDot / tauStar) ^ (1 - n)) := by rfl

/-- Jeffery particle shape factor `(r_f^2 - 1) / (r_f^2 + 1)` for aspect ratio `rf`. -/
noncomputable def particleShapeFactor (rf : ℝ) : ℝ := (rf ^ 2 - 1) / (rf ^ 2 + 1)
theorem particleShapeFactor_def :
    particleShapeFactor = fun rf : ℝ ↦ (rf ^ 2 - 1) / (rf ^ 2 + 1) := by rfl
@[simp] theorem particleShapeFactor_apply (rf : ℝ) :
    particleShapeFactor rf = (rf ^ 2 - 1) / (rf ^ 2 + 1) := by rfl

/-! ### Second-Order and Fourth-Order Orientation Tensors, Closures, and Evolution Laws -/

/-- Admissibility predicate for symmetric positive semidefinite unit-trace `3 × 3` tensors. -/
def IsOrientationTensor (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  A.IsSymm ∧ A.PosSemidef ∧ A.trace = 1
theorem isOrientationTensor_def : IsOrientationTensor =
    fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A.IsSymm ∧ A.PosSemidef ∧ A.trace = 1 := by rfl
@[simp] theorem isOrientationTensor_iff (A : Matrix (Fin 3) (Fin 3) ℝ) :
    IsOrientationTensor A ↔ A.IsSymm ∧ A.PosSemidef ∧ A.trace = 1 := by rfl

/-- Isotropic three-dimensional fiber orientation tensor `(1 / 3) I`. -/
noncomputable def isotropicTensor : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
theorem isotropicTensor_def :
    isotropicTensor = (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
@[simp] theorem isotropicTensor_apply (i j : Fin 3) :
    isotropicTensor i j = (1 / 3 : ℝ) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by rfl

/-- Symmetric rate-of-deformation tensor `D = (1 / 2) (L + Lᵀ)` of a velocity gradient `L`. -/
noncomputable def rateOfDeformation (L : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (L + L.transpose)
theorem rateOfDeformation_def (L : Matrix (Fin 3) (Fin 3) ℝ) :
    rateOfDeformation L = (1 / 2 : ℝ) • (L + L.transpose) := by rfl
@[simp] theorem rateOfDeformation_apply (L : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    rateOfDeformation L i j = (1 / 2 : ℝ) * (L i j + L j i) := by rfl

/-- Skew-symmetric vorticity tensor `W = (1 / 2) (L - Lᵀ)` of a velocity gradient `L`. -/
noncomputable def vorticityTensor (L : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (L - L.transpose)
theorem vorticityTensor_def (L : Matrix (Fin 3) (Fin 3) ℝ) :
    vorticityTensor L = (1 / 2 : ℝ) • (L - L.transpose) := by rfl
@[simp] theorem vorticityTensor_apply (L : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    vorticityTensor L i j = (1 / 2 : ℝ) * (L i j - L j i) := by rfl

/-- Scalar shear rate `γ̇ = √(2 tr(D²))` associated with a rate-of-deformation tensor `D`. -/
noncomputable def shearRate (D : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := Real.sqrt (2 * (D * D).trace)
theorem shearRate_def :
    shearRate = fun D : Matrix (Fin 3) (Fin 3) ℝ ↦ Real.sqrt (2 * (D * D).trace) := by rfl
@[simp] theorem shearRate_apply (D : Matrix (Fin 3) (Fin 3) ℝ) :
    shearRate D = Real.sqrt (2 * (D * D).trace) := by rfl

/-- Carrier of fourth-order spatial tensors in three dimensions. -/
abbrev FourthOrderTensor : Type := Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ

/-- Double contraction `(𝔸 : X)_{ij} = ∑_{k,l} 𝔸_{ijkl} X_{kl}` with a second-order matrix `X`. -/
def doubleContract (𝔸 : FourthOrderTensor) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ∑ k : Fin 3, ∑ l : Fin 3, 𝔸 i j k l * X k l
theorem doubleContract_def (𝔸 : FourthOrderTensor) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    doubleContract 𝔸 X = Matrix.of fun i j ↦ ∑ k : Fin 3, ∑ l : Fin 3, 𝔸 i j k l * X k l := by rfl
@[simp] theorem doubleContract_apply (𝔸 : FourthOrderTensor) (X : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) : doubleContract 𝔸 X i j = ∑ k : Fin 3, ∑ l : Fin 3, 𝔸 i j k l * X k l := by rfl

/-- Real-valued Kronecker delta on `Fin 3`. -/
def kroneckerDelta (i j : Fin 3) : ℝ := if i = j then 1 else 0
theorem kroneckerDelta_def : kroneckerDelta = fun i j : Fin 3 ↦ if i = j then 1 else 0 := by rfl
@[simp] theorem kroneckerDelta_apply (i j : Fin 3) :
    kroneckerDelta i j = if i = j then 1 else 0 := by rfl

/-- Doi quadratic closure approximation `𝔸^Q_{ijkl} = A_{ij} A_{kl}`. -/
def quadraticClosure (A : Matrix (Fin 3) (Fin 3) ℝ) : FourthOrderTensor :=
  fun i j k l ↦ A i j * A k l
theorem quadraticClosure_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    quadraticClosure A = fun i j k l : Fin 3 ↦ A i j * A k l := by rfl
@[simp] theorem quadraticClosure_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i j k l : Fin 3) :
    quadraticClosure A i j k l = A i j * A k l := by rfl

/-- Hand linear closure approximation `𝔸^L` of a second-order orientation tensor `A`. -/
noncomputable def linearClosure (A : Matrix (Fin 3) (Fin 3) ℝ) : FourthOrderTensor :=
  fun i j k l ↦ -(1 / 35 : ℝ) * (kroneckerDelta i j * kroneckerDelta k l +
      kroneckerDelta i k * kroneckerDelta j l + kroneckerDelta i l * kroneckerDelta j k) +
    (1 / 7 : ℝ) * (A i j * kroneckerDelta k l + A i k * kroneckerDelta j l +
      A i l * kroneckerDelta j k + A j l * kroneckerDelta i k +
      A j k * kroneckerDelta i l + A k l * kroneckerDelta i j)
theorem linearClosure_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    linearClosure A = fun i j k l : Fin 3 ↦ -(1 / 35 : ℝ) *
      (kroneckerDelta i j * kroneckerDelta k l + kroneckerDelta i k * kroneckerDelta j l +
        kroneckerDelta i l * kroneckerDelta j k) +
      (1 / 7 : ℝ) * (A i j * kroneckerDelta k l + A i k * kroneckerDelta j l +
        A i l * kroneckerDelta j k + A j l * kroneckerDelta i k +
        A j k * kroneckerDelta i l + A k l * kroneckerDelta i j) := by rfl
@[simp] theorem linearClosure_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i j k l : Fin 3) :
    linearClosure A i j k l = -(1 / 35 : ℝ) *
      (kroneckerDelta i j * kroneckerDelta k l + kroneckerDelta i k * kroneckerDelta j l +
        kroneckerDelta i l * kroneckerDelta j k) +
      (1 / 7 : ℝ) * (A i j * kroneckerDelta k l + A i k * kroneckerDelta j l +
        A i l * kroneckerDelta j k + A j l * kroneckerDelta i k +
        A j k * kroneckerDelta i l + A k l * kroneckerDelta i j) := by rfl

/-- Advani-Tucker hybrid closure `𝔸^H = (1 - f) 𝔸^L + f 𝔸^Q` with mixing parameter `f`. -/
noncomputable def hybridClosure (f : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : FourthOrderTensor :=
  fun i j k l ↦ (1 - f) * linearClosure A i j k l + f * quadraticClosure A i j k l
theorem hybridClosure_def (f : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    hybridClosure f A = fun i j k l : Fin 3 ↦
      (1 - f) * linearClosure A i j k l + f * quadraticClosure A i j k l := by rfl
@[simp] theorem hybridClosure_apply (f : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (i j k l : Fin 3) :
    hybridClosure f A i j k l =
      (1 - f) * linearClosure A i j k l + f * quadraticClosure A i j k l := by rfl

/-- Right-hand side of Jeffery's hydrodynamic orientation tensor evolution equation. -/
noncomputable def jefferyRHS (L : Matrix (Fin 3) (Fin 3) ℝ) (xi : ℝ)
    (𝔸 : FourthOrderTensor) (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  vorticityTensor L * A - A * vorticityTensor L +
    xi • (rateOfDeformation L * A + A * rateOfDeformation L -
      (2 : ℝ) • doubleContract 𝔸 (rateOfDeformation L))
theorem jefferyRHS_def (L : Matrix (Fin 3) (Fin 3) ℝ) (xi : ℝ)
    (𝔸 : FourthOrderTensor) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    jefferyRHS L xi 𝔸 A = vorticityTensor L * A - A * vorticityTensor L +
      xi • (rateOfDeformation L * A + A * rateOfDeformation L -
        (2 : ℝ) • doubleContract 𝔸 (rateOfDeformation L)) := by rfl
@[simp] theorem jefferyRHS_apply (L : Matrix (Fin 3) (Fin 3) ℝ) (xi : ℝ)
    (𝔸 : FourthOrderTensor) (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    jefferyRHS L xi 𝔸 A i j = (vorticityTensor L * A - A * vorticityTensor L +
      xi • (rateOfDeformation L * A + A * rateOfDeformation L -
        (2 : ℝ) • doubleContract 𝔸 (rateOfDeformation L))) i j := by rfl

/-- Right-hand side of the Folgar-Tucker equation with isotropic rotary diffusion `CI`. -/
noncomputable def fteRHS (L : Matrix (Fin 3) (Fin 3) ℝ) (xi CI : ℝ)
    (𝔸 : FourthOrderTensor) (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  jefferyRHS L xi 𝔸 A +
    (2 * CI * shearRate (rateOfDeformation L)) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • A)
theorem fteRHS_def (L : Matrix (Fin 3) (Fin 3) ℝ) (xi CI : ℝ)
    (𝔸 : FourthOrderTensor) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    fteRHS L xi CI 𝔸 A = jefferyRHS L xi 𝔸 A + (2 * CI * shearRate (rateOfDeformation L)) •
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • A) := by rfl
@[simp] theorem fteRHS_apply (L : Matrix (Fin 3) (Fin 3) ℝ) (xi CI : ℝ)
    (𝔸 : FourthOrderTensor) (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    fteRHS L xi CI 𝔸 A i j = (jefferyRHS L xi 𝔸 A + (2 * CI * shearRate (rateOfDeformation L)) •
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • A)) i j := by rfl

/-- Right-hand side of the Phelps-Tucker anisotropic rotary diffusion (ARD) equation. -/
noncomputable def ardRHS (L C : Matrix (Fin 3) (Fin 3) ℝ) (xi : ℝ)
    (𝔸 : FourthOrderTensor) (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  jefferyRHS L xi 𝔸 A + shearRate (rateOfDeformation L) •
    ((2 : ℝ) • C - (2 * C.trace) • A - (5 : ℝ) • (C * A + A * C) + (10 : ℝ) • doubleContract 𝔸 C)
theorem ardRHS_def (L C : Matrix (Fin 3) (Fin 3) ℝ) (xi : ℝ)
    (𝔸 : FourthOrderTensor) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ardRHS L C xi 𝔸 A = jefferyRHS L xi 𝔸 A + shearRate (rateOfDeformation L) •
      ((2 : ℝ) • C - (2 * C.trace) • A - (5 : ℝ) • (C * A + A * C) +
        (10 : ℝ) • doubleContract 𝔸 C) := by rfl
@[simp] theorem ardRHS_apply (L C : Matrix (Fin 3) (Fin 3) ℝ) (xi : ℝ)
    (𝔸 : FourthOrderTensor) (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    ardRHS L C xi 𝔸 A i j = (jefferyRHS L xi 𝔸 A + shearRate (rateOfDeformation L) •
      ((2 : ℝ) • C - (2 * C.trace) • A - (5 : ℝ) • (C * A + A * C) +
        (10 : ℝ) • doubleContract 𝔸 C)) i j := by rfl

/-- Rotary diffusion tensor `C = C_I (I - 4 C_M (D / γ̇)²)` of the improved ARD (iARD) model. -/
noncomputable def iardDiffusionTensor (D : Matrix (Fin 3) (Fin 3) ℝ) (CI CM : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  CI • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (4 * CM) • ((shearRate D)⁻¹ • D) ^ 2)
theorem iardDiffusionTensor_def (D : Matrix (Fin 3) (Fin 3) ℝ) (CI CM : ℝ) :
    iardDiffusionTensor D CI CM =
      CI • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (4 * CM) • ((shearRate D)⁻¹ • D) ^ 2) := by rfl
@[simp] theorem iardDiffusionTensor_apply (D : Matrix (Fin 3) (Fin 3) ℝ) (CI CM : ℝ)
    (i j : Fin 3) : iardDiffusionTensor D CI CM i j =
      (CI • ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (4 * CM) • ((shearRate D)⁻¹ • D) ^ 2)) i j := by rfl

/-! ### Column-Major Vectorization and Analytical Matrix-Exponential Operators -/

/-- Column-major equivalence `Fin 3 × Fin 3 ≃ Fin 9` sending `(i, j)` to `3 * j + i`, mapping
diagonal entries `(0, 0), (1, 1), (2, 2)` to `0, 4, 8`. -/
def fin3ProdEquivFin9 : Fin 3 × Fin 3 ≃ Fin 9 where
  toFun p := ⟨3 * p.2.val + p.1.val, by omega⟩
  invFun idx := (⟨idx.val % 3, by omega⟩, ⟨idx.val / 3, by omega⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv idx := by ext; dsimp; omega
@[simp] theorem fin3ProdEquivFin9_apply_val (i j : Fin 3) :
    (fin3ProdEquivFin9 (i, j)).val = 3 * j.val + i.val := by rfl
@[simp] theorem fin3ProdEquivFin9_symm_fst_val (idx : Fin 9) :
    (fin3ProdEquivFin9.symm idx).1.val = idx.val % 3 := by rfl
@[simp] theorem fin3ProdEquivFin9_symm_snd_val (idx : Fin 9) :
    (fin3ProdEquivFin9.symm idx).2.val = idx.val / 3 := by rfl

/-- Column-major vectorization `vec : ℝ^{3 × 3} → ℝ^9` induced by `fin3ProdEquivFin9`. -/
def vecCol (X : Matrix (Fin 3) (Fin 3) ℝ) : Fin 9 → ℝ :=
  fun idx ↦ X (fin3ProdEquivFin9.symm idx).1 (fin3ProdEquivFin9.symm idx).2
theorem vecCol_def (X : Matrix (Fin 3) (Fin 3) ℝ) : vecCol X =
    fun idx : Fin 9 ↦ X (fin3ProdEquivFin9.symm idx).1 (fin3ProdEquivFin9.symm idx).2 := by rfl
@[simp] theorem vecCol_apply (X : Matrix (Fin 3) (Fin 3) ℝ) (idx : Fin 9) :
    vecCol X idx = X (fin3ProdEquivFin9.symm idx).1 (fin3ProdEquivFin9.symm idx).2 := by rfl
/-- Evaluating `vecCol X` at a column-major pair `(i, j)` recovers `X i j`. -/
theorem vecCol_fin3ProdEquivFin9 (X : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    vecCol X (fin3ProdEquivFin9 (i, j)) = X i j := by simp [vecCol]

/-- Inverse matricization `mat : ℝ^9 → ℝ^{3 × 3}` of a column-major vector in `ℝ^9`. -/
def matCol (v : Fin 9 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ v (fin3ProdEquivFin9 (i, j))
theorem matCol_def (v : Fin 9 → ℝ) :
    matCol v = Matrix.of fun i j ↦ v (fin3ProdEquivFin9 (i, j)) := by rfl
@[simp] theorem matCol_apply (v : Fin 9 → ℝ) (i j : Fin 3) :
    matCol v i j = v (fin3ProdEquivFin9 (i, j)) := by rfl
@[simp] theorem matCol_vecCol (X : Matrix (Fin 3) (Fin 3) ℝ) : matCol (vecCol X) = X := by
  ext i j; simp
@[simp] theorem vecCol_matCol (v : Fin 9 → ℝ) : vecCol (matCol v) = v := by ext idx; simp

/-- Nine-dimensional Kronecker product `A ⊗ B` compatible with column-major `vecCol`, with entry
`A j l * B i k` at `(3 * j + i, 3 * l + k)`. -/
def kron9 (A B : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.reindex (Equiv.prodComm (Fin 3) (Fin 3) |>.trans fin3ProdEquivFin9)
    (Equiv.prodComm (Fin 3) (Fin 3) |>.trans fin3ProdEquivFin9) (Matrix.kroneckerMap (· * ·) A B)
theorem kron9_def (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    kron9 A B = Matrix.reindex (Equiv.prodComm (Fin 3) (Fin 3) |>.trans fin3ProdEquivFin9)
      (Equiv.prodComm (Fin 3) (Fin 3) |>.trans fin3ProdEquivFin9)
      (Matrix.kroneckerMap (· * ·) A B) := by rfl

/-- Entry formula of `kron9 A B` at column-major indices `(i, j)` and `(k, l)`. -/
theorem kron9_apply_equiv (A B : Matrix (Fin 3) (Fin 3) ℝ) (i j k l : Fin 3) :
    kron9 A B (fin3ProdEquivFin9 (i, j)) (fin3ProdEquivFin9 (k, l)) = A j l * B i k := by
  simp [kron9]
@[simp] theorem kron9_apply (A B : Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 9) :
    kron9 A B p q = A (fin3ProdEquivFin9.symm p).2 (fin3ProdEquivFin9.symm q).2 *
      B (fin3ProdEquivFin9.symm p).1 (fin3ProdEquivFin9.symm q).1 := by simp [kron9]

/-- Column-major Kronecker identity `(A ⊗ B) vec(X) = vec(B X Aᵀ)`. -/
theorem kron9_mulVec_vecCol (A B X : Matrix (Fin 3) (Fin 3) ℝ) :
    (kron9 A B).mulVec (vecCol X) = vecCol (B * X * A.transpose) := by
  ext idx; obtain ⟨⟨i, j⟩, rfl⟩ := fin3ProdEquivFin9.surjective idx
  rw [Matrix.mulVec, dotProduct, ← fin3ProdEquivFin9.sum_comp]
  simp only [kron9_apply_equiv, vecCol_fin3ProdEquivFin9, Fintype.sum_prod_type,
    Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
@[simp] theorem kron9_one_left_mulVec_vecCol (B X : Matrix (Fin 3) (Fin 3) ℝ) :
    (kron9 1 B).mulVec (vecCol X) = vecCol (B * X) := by
  rw [kron9_mulVec_vecCol, Matrix.transpose_one, Matrix.mul_one]
@[simp] theorem kron9_one_right_mulVec_vecCol (A X : Matrix (Fin 3) (Fin 3) ℝ) :
    (kron9 A 1).mulVec (vecCol X) = vecCol (X * A.transpose) := by
  rw [kron9_mulVec_vecCol, Matrix.one_mul]

/-- Vectorized `3 × 3` identity matrix `e = e_1 + e_5 + e_9` in `ℝ^9` (supported at `0, 4, 8`). -/
def traceVec9 : Fin 9 → ℝ := vecCol (1 : Matrix (Fin 3) (Fin 3) ℝ)
theorem traceVec9_def : traceVec9 = vecCol (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
@[simp] theorem traceVec9_apply (idx : Fin 9) : traceVec9 idx =
    (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (fin3ProdEquivFin9.symm idx).1 (fin3ProdEquivFin9.symm idx).2 := by rfl

/-- Outer product matrix `u vᵀ` in `ℝ^{9 × 9}` of two vectors `u, v : Fin 9 → ℝ`. -/
def outer9 (u v : Fin 9 → ℝ) : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun p q ↦ u p * v q
theorem outer9_def (u v : Fin 9 → ℝ) : outer9 u v = Matrix.of fun p q ↦ u p * v q := by rfl
@[simp] theorem outer9_apply (u v : Fin 9 → ℝ) (p q : Fin 9) :
    outer9 u v p q = u p * v q := by rfl

/-- Nine-dimensional linear operator `𝓛(X)` representing the linear-closure contribution. -/
noncomputable def closureLinearOp9 (X : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  ((1 / 7 : ℝ) * X.trace) • (1 : Matrix (Fin 9) (Fin 9) ℝ) +
    (2 / 7 : ℝ) • (kron9 1 X + kron9 X 1) + (1 / 7 : ℝ) • outer9 traceVec9 (vecCol X) -
    (2 / 35 : ℝ) • outer9 (vecCol X) traceVec9 -
    ((1 / 35 : ℝ) * X.trace) • outer9 traceVec9 traceVec9
theorem closureLinearOp9_def (X : Matrix (Fin 3) (Fin 3) ℝ) :
    closureLinearOp9 X = ((1 / 7 : ℝ) * X.trace) • (1 : Matrix (Fin 9) (Fin 9) ℝ) +
      (2 / 7 : ℝ) • (kron9 1 X + kron9 X 1) + (1 / 7 : ℝ) • outer9 traceVec9 (vecCol X) -
      (2 / 35 : ℝ) • outer9 (vecCol X) traceVec9 -
      ((1 / 35 : ℝ) * X.trace) • outer9 traceVec9 traceVec9 := by rfl
@[simp] theorem closureLinearOp9_apply (X : Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 9) :
    closureLinearOp9 X p q = (((1 / 7 : ℝ) * X.trace) • (1 : Matrix (Fin 9) (Fin 9) ℝ) +
      (2 / 7 : ℝ) • (kron9 1 X + kron9 X 1) + (1 / 7 : ℝ) • outer9 traceVec9 (vecCol X) -
      (2 / 35 : ℝ) • outer9 (vecCol X) traceVec9 -
      ((1 / 35 : ℝ) * X.trace) • outer9 traceVec9 traceVec9) p q := by rfl

/-- Trace normalization operator `tr*(X) = (tr X)⁻¹ X` on square real matrices. -/
noncomputable def traceNormalize {n : Type*} [Fintype n] (X : Matrix n n ℝ) : Matrix n n ℝ :=
  (X.trace)⁻¹ • X
theorem traceNormalize_def {n : Type*} [Fintype n] (X : Matrix n n ℝ) :
    traceNormalize X = (X.trace)⁻¹ • X := by rfl
@[simp] theorem traceNormalize_apply {n : Type*} [Fintype n] (X : Matrix n n ℝ) (i j : n) :
    traceNormalize X i j = (X.trace)⁻¹ * X i j := by rfl

/-- Effective hydrodynamic velocity-gradient combination `L_ξ = W + ξ D`. -/
noncomputable def mixedFlowTensor (L : Matrix (Fin 3) (Fin 3) ℝ) (xi : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := vorticityTensor L + xi • rateOfDeformation L
theorem mixedFlowTensor_def (L : Matrix (Fin 3) (Fin 3) ℝ) (xi : ℝ) :
    mixedFlowTensor L xi = vorticityTensor L + xi • rateOfDeformation L := by rfl
@[simp] theorem mixedFlowTensor_apply (L : Matrix (Fin 3) (Fin 3) ℝ) (xi : ℝ) (i j : Fin 3) :
    mixedFlowTensor L xi i j = vorticityTensor L i j + xi * rateOfDeformation L i j := by rfl

/-- Effective ARD strain-diffusion combination `E = ξ D - 5 γ̇ C`. -/
noncomputable def ardEffectiveTensor (L C : Matrix (Fin 3) (Fin 3) ℝ) (xi : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  xi • rateOfDeformation L - (5 * shearRate (rateOfDeformation L)) • C
theorem ardEffectiveTensor_def (L C : Matrix (Fin 3) (Fin 3) ℝ) (xi : ℝ) :
    ardEffectiveTensor L C xi =
      xi • rateOfDeformation L - (5 * shearRate (rateOfDeformation L)) • C := by rfl
@[simp] theorem ardEffectiveTensor_apply (L C : Matrix (Fin 3) (Fin 3) ℝ) (xi : ℝ) (i j : Fin 3) :
    ardEffectiveTensor L C xi i j =
      xi * rateOfDeformation L i j - 5 * shearRate (rateOfDeformation L) * C i j := by rfl

/-- Nine-dimensional generator matrix `M` for the analytical Folgar-Tucker solution. -/
noncomputable def fteGeneratorM (L : Matrix (Fin 3) (Fin 3) ℝ) (xi CI f : ℝ) :
    Matrix (Fin 9) (Fin 9) ℝ :=
  kron9 1 (mixedFlowTensor L xi) + kron9 (mixedFlowTensor L xi) 1 +
    (2 * CI * shearRate (rateOfDeformation L)) •
      (outer9 traceVec9 traceVec9 - (3 : ℝ) • (1 : Matrix (Fin 9) (Fin 9) ℝ)) -
    (2 * xi * (1 - f)) • closureLinearOp9 (rateOfDeformation L)
theorem fteGeneratorM_def (L : Matrix (Fin 3) (Fin 3) ℝ) (xi CI f : ℝ) :
    fteGeneratorM L xi CI f = kron9 1 (mixedFlowTensor L xi) + kron9 (mixedFlowTensor L xi) 1 +
      (2 * CI * shearRate (rateOfDeformation L)) •
        (outer9 traceVec9 traceVec9 - (3 : ℝ) • (1 : Matrix (Fin 9) (Fin 9) ℝ)) -
      (2 * xi * (1 - f)) • closureLinearOp9 (rateOfDeformation L) := by rfl
@[simp] theorem fteGeneratorM_apply (L : Matrix (Fin 3) (Fin 3) ℝ) (xi CI f : ℝ) (p q : Fin 9) :
    fteGeneratorM L xi CI f p q =
      (kron9 1 (mixedFlowTensor L xi) + kron9 (mixedFlowTensor L xi) 1 +
        (2 * CI * shearRate (rateOfDeformation L)) •
          (outer9 traceVec9 traceVec9 - (3 : ℝ) • (1 : Matrix (Fin 9) (Fin 9) ℝ)) -
        (2 * xi * (1 - f)) • closureLinearOp9 (rateOfDeformation L)) p q := by rfl

/-- Nine-dimensional generator matrix `M` for the analytical ARD solution. -/
noncomputable def ardGeneratorM (L C : Matrix (Fin 3) (Fin 3) ℝ) (xi f : ℝ) :
    Matrix (Fin 9) (Fin 9) ℝ :=
  kron9 1 (mixedFlowTensor L xi) + kron9 (mixedFlowTensor L xi) 1 +
    (2 * shearRate (rateOfDeformation L)) •
      (outer9 (vecCol C) traceVec9 - C.trace • (1 : Matrix (Fin 9) (Fin 9) ℝ)) -
    (5 * shearRate (rateOfDeformation L)) • (kron9 1 C + kron9 C 1) -
    (2 * (1 - f)) • closureLinearOp9 (ardEffectiveTensor L C xi)
theorem ardGeneratorM_def (L C : Matrix (Fin 3) (Fin 3) ℝ) (xi f : ℝ) :
    ardGeneratorM L C xi f = kron9 1 (mixedFlowTensor L xi) + kron9 (mixedFlowTensor L xi) 1 +
      (2 * shearRate (rateOfDeformation L)) •
        (outer9 (vecCol C) traceVec9 - C.trace • (1 : Matrix (Fin 9) (Fin 9) ℝ)) -
      (5 * shearRate (rateOfDeformation L)) • (kron9 1 C + kron9 C 1) -
      (2 * (1 - f)) • closureLinearOp9 (ardEffectiveTensor L C xi) := by rfl
@[simp] theorem ardGeneratorM_apply (L C : Matrix (Fin 3) (Fin 3) ℝ) (xi f : ℝ) (p q : Fin 9) :
    ardGeneratorM L C xi f p q =
      (kron9 1 (mixedFlowTensor L xi) + kron9 (mixedFlowTensor L xi) 1 +
        (2 * shearRate (rateOfDeformation L)) •
          (outer9 (vecCol C) traceVec9 - C.trace • (1 : Matrix (Fin 9) (Fin 9) ℝ)) -
        (5 * shearRate (rateOfDeformation L)) • (kron9 1 C + kron9 C 1) -
        (2 * (1 - f)) • closureLinearOp9 (ardEffectiveTensor L C xi)) p q := by rfl

/-- Closed-form matrix-exponential trajectory `tr*(mat(exp(t M) vec(A_0)))` for FTE. -/
noncomputable def fteAnalyticalSol (L A₀ : Matrix (Fin 3) (Fin 3) ℝ) (xi CI f t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  traceNormalize (matCol ((NormedSpace.exp (t • fteGeneratorM L xi CI f)).mulVec (vecCol A₀)))
theorem fteAnalyticalSol_def (L A₀ : Matrix (Fin 3) (Fin 3) ℝ) (xi CI f t : ℝ) :
    fteAnalyticalSol L A₀ xi CI f t =
      traceNormalize
        (matCol ((NormedSpace.exp (t • fteGeneratorM L xi CI f)).mulVec (vecCol A₀))) := by rfl
@[simp] theorem fteAnalyticalSol_apply (L A₀ : Matrix (Fin 3) (Fin 3) ℝ) (xi CI f t : ℝ)
    (i j : Fin 3) : fteAnalyticalSol L A₀ xi CI f t i j =
      traceNormalize
        (matCol ((NormedSpace.exp (t • fteGeneratorM L xi CI f)).mulVec (vecCol A₀))) i j := by
  rfl

/-- Closed-form matrix-exponential trajectory `tr*(mat(exp(t M) vec(A_0)))` for ARD. -/
noncomputable def ardAnalyticalSol (L C A₀ : Matrix (Fin 3) (Fin 3) ℝ) (xi f t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  traceNormalize (matCol ((NormedSpace.exp (t • ardGeneratorM L C xi f)).mulVec (vecCol A₀)))
theorem ardAnalyticalSol_def (L C A₀ : Matrix (Fin 3) (Fin 3) ℝ) (xi f t : ℝ) :
    ardAnalyticalSol L C A₀ xi f t =
      traceNormalize
        (matCol ((NormedSpace.exp (t • ardGeneratorM L C xi f)).mulVec (vecCol A₀))) := by rfl
@[simp] theorem ardAnalyticalSol_apply (L C A₀ : Matrix (Fin 3) (Fin 3) ℝ) (xi f t : ℝ)
    (i j : Fin 3) : ardAnalyticalSol L C A₀ xi f t i j =
      traceNormalize
        (matCol ((NormedSpace.exp (t • ardGeneratorM L C xi f)).mulVec (vecCol A₀))) i j := by rfl

/-! ### Fractional Anisotropy and Forward Euler Discretization -/

/-- Spectral fractional anisotropy `√(3 / 2) ‖λ - 1 / 3‖_2 / ‖λ‖_2` of a symmetric `3 × 3`
orientation tensor `A`, via the Euclidean eigenvalue norm (zero off Hermitian matrices). -/
noncomputable def fractionalAnisotropy (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := by
  classical
  exact if hA : A.IsHermitian then Real.sqrt (3 / 2) *
      ‖(WithLp.toLp 2 fun i : Fin 3 ↦ hA.eigenvalues i - 1 / 3 : EuclideanSpace ℝ (Fin 3))‖ /
      ‖(WithLp.toLp 2 hA.eigenvalues : EuclideanSpace ℝ (Fin 3))‖ else 0
theorem fractionalAnisotropy_def (A : Matrix (Fin 3) (Fin 3) ℝ) : fractionalAnisotropy A = by
    classical
    exact if hA : A.IsHermitian then Real.sqrt (3 / 2) *
        ‖(WithLp.toLp 2 fun i : Fin 3 ↦ hA.eigenvalues i - 1 / 3 : EuclideanSpace ℝ (Fin 3))‖ /
        ‖(WithLp.toLp 2 hA.eigenvalues : EuclideanSpace ℝ (Fin 3))‖ else 0 := by rfl
/-- Evaluation of `fractionalAnisotropy` on a Hermitian real `3 × 3` matrix. -/
theorem fractionalAnisotropy_of_isHermitian {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) : fractionalAnisotropy A = Real.sqrt (3 / 2) *
      ‖(WithLp.toLp 2 fun i : Fin 3 ↦ hA.eigenvalues i - 1 / 3 : EuclideanSpace ℝ (Fin 3))‖ /
      ‖(WithLp.toLp 2 hA.eigenvalues : EuclideanSpace ℝ (Fin 3))‖ := by
  rw [fractionalAnisotropy_def]; split_ifs; rfl

@[simp] theorem fractionalAnisotropy_of_isSymm {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    fractionalAnisotropy A = Real.sqrt (3 / 2) *
      ‖(WithLp.toLp 2 fun i : Fin 3 ↦
        (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i - 1 / 3 :
        EuclideanSpace ℝ (Fin 3))‖ /
      ‖(WithLp.toLp 2 (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues :
        EuclideanSpace ℝ (Fin 3))‖ :=
  fractionalAnisotropy_of_isHermitian (Matrix.isHermitian_iff_isSymm.mpr hA)

/-- Off the symmetric locus, `fractionalAnisotropy` evaluates to `0`. -/
theorem fractionalAnisotropy_of_not_isHermitian {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ¬ A.IsHermitian) : fractionalAnisotropy A = 0 := by
  rw [fractionalAnisotropy_def]; split_ifs; rfl

/-- Explicit forward Euler trajectory `A_{k+1} = A_k + dt • M(A_k)` starting from `A₀`. -/
def forwardEulerTrajectory (M : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (A₀ : Matrix (Fin 3) (Fin 3) ℝ) (dt : ℝ) : ℕ → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => A₀
  | k + 1 => forwardEulerTrajectory M A₀ dt k + dt • M (forwardEulerTrajectory M A₀ dt k)
@[simp] theorem forwardEulerTrajectory_zero
    (M : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (A₀ : Matrix (Fin 3) (Fin 3) ℝ) (dt : ℝ) : forwardEulerTrajectory M A₀ dt 0 = A₀ := by rfl
@[simp] theorem forwardEulerTrajectory_succ
    (M : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (A₀ : Matrix (Fin 3) (Fin 3) ℝ) (dt : ℝ) (k : ℕ) :
    forwardEulerTrajectory M A₀ dt (k + 1) =
      forwardEulerTrajectory M A₀ dt k + dt • M (forwardEulerTrajectory M A₀ dt k) := by rfl

/-- Discretized fractional-anisotropy response `Q_n(ω) = F(A_n)` after `n` Euler steps. -/
noncomputable def eulerApproxResponse {ω : Type*}
    (M : ω → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (A₀ : Matrix (Fin 3) (Fin 3) ℝ) (tEnd : ℝ) (n : ℕ) (w : ω) : ℝ :=
  fractionalAnisotropy (forwardEulerTrajectory (M w) A₀ (tEnd / (n : ℝ)) n)
theorem eulerApproxResponse_def {ω : Type*}
    (M : ω → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (A₀ : Matrix (Fin 3) (Fin 3) ℝ) (tEnd : ℝ) (n : ℕ) : eulerApproxResponse M A₀ tEnd n =
      fun w : ω ↦ fractionalAnisotropy
        (forwardEulerTrajectory (M w) A₀ (tEnd / (n : ℝ)) n) := by rfl
@[simp] theorem eulerApproxResponse_apply {ω : Type*}
    (M : ω → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (A₀ : Matrix (Fin 3) (Fin 3) ℝ) (tEnd : ℝ) (n : ℕ) (w : ω) :
    eulerApproxResponse M A₀ tEnd n w =
      fractionalAnisotropy (forwardEulerTrajectory (M w) A₀ (tEnd / (n : ℝ)) n) := by rfl

/-! ### Multivariate Polynomial Surrogates and Multilevel Least Squares -/

/-- Multivariate monomial `ω^λ = ∏_{j=1}^d ω_j^{λ_j}` for multi-index `lam : Fin d → ℕ`. -/
def monomialEval {d : ℕ} (lam : Fin d → ℕ) (w : Fin d → ℝ) : ℝ := ∏ j : Fin d, (w j) ^ (lam j)
theorem monomialEval_def {d : ℕ} (lam : Fin d → ℕ) :
    monomialEval lam = fun w : Fin d → ℝ ↦ ∏ j : Fin d, (w j) ^ (lam j) := by rfl
@[simp] theorem monomialEval_apply {d : ℕ} (lam : Fin d → ℕ) (w : Fin d → ℝ) :
    monomialEval lam w = ∏ j : Fin d, (w j) ^ (lam j) := by rfl

/-- Multivariate polynomial surrogate `∑_{λ ∈ Λ} q_λ ω^λ` in the monomial basis over `Λ`. -/
def polySurrogateEval {d : ℕ} (Λ : Finset (Fin d → ℕ)) (q : (Fin d → ℕ) → ℝ)
    (w : Fin d → ℝ) : ℝ := ∑ lam ∈ Λ, q lam * monomialEval lam w
theorem polySurrogateEval_def {d : ℕ} (Λ : Finset (Fin d → ℕ)) (q : (Fin d → ℕ) → ℝ) :
    polySurrogateEval Λ q = fun w : Fin d → ℝ ↦ ∑ lam ∈ Λ, q lam * monomialEval lam w := by rfl
@[simp] theorem polySurrogateEval_apply {d : ℕ} (Λ : Finset (Fin d → ℕ)) (q : (Fin d → ℕ) → ℝ)
    (w : Fin d → ℝ) : polySurrogateEval Λ q w = ∑ lam ∈ Λ, q lam * monomialEval lam w := by rfl

/-- Tensor-product multi-index set `Λ_{TP}(m) = {λ : ∀ i, λ_i ≤ m}` of degree at most `m`. -/
def tensorProductIndexSet (d m : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.range (m + 1)
theorem tensorProductIndexSet_def (d m : ℕ) :
    tensorProductIndexSet d m = Fintype.piFinset fun _ : Fin d ↦ Finset.range (m + 1) := by rfl
@[simp] theorem mem_tensorProductIndexSet_iff {d m : ℕ} {lam : Fin d → ℕ} :
    lam ∈ tensorProductIndexSet d m ↔ ∀ i : Fin d, lam i ≤ m := by
  simp [tensorProductIndexSet]

/-- Importance-weighted discrete squared seminorm `(1/N) ∑_i (dμ/dν)(ω_i) |f(ω_i)|^2`. -/
noncomputable def weightedDiscreteSeminormSq {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) {N : ℕ} (sample : Fin N → Ω) (f : Ω → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (μ.rnDeriv ν (sample i)).toReal * |f (sample i)| ^ 2
theorem weightedDiscreteSeminormSq_def {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) {N : ℕ} (sample : Fin N → Ω) : weightedDiscreteSeminormSq μ ν sample =
      fun f : Ω → ℝ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, (μ.rnDeriv ν (sample i)).toReal *
        |f (sample i)| ^ 2 := by rfl
@[simp] theorem weightedDiscreteSeminormSq_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) {N : ℕ} (sample : Fin N → Ω) (f : Ω → ℝ) :
    weightedDiscreteSeminormSq μ ν sample f =
      (1 / (N : ℝ)) * ∑ i : Fin N, (μ.rnDeriv ν (sample i)).toReal * |f (sample i)| ^ 2 := by rfl

/-- Multilevel telescoping surrogate `projOp_L(Q_0) + ∑_{l=1}^L projOp_{L-l}(Q_l - Q_{l-1})`. -/
def multilevelSurrogate {α : Type*} [AddCommGroup α] (L : ℕ)
    (projOp : ℕ → α → α) (Q_lvl : ℕ → α) : α :=
  projOp L (Q_lvl 0) + ∑ l ∈ Finset.Icc 1 L, projOp (L - l) (Q_lvl l - Q_lvl (l - 1))
theorem multilevelSurrogate_def {α : Type*} [AddCommGroup α] (L : ℕ)
    (projOp : ℕ → α → α) (Q_lvl : ℕ → α) : multilevelSurrogate L projOp Q_lvl =
      projOp L (Q_lvl 0) +
        ∑ l ∈ Finset.Icc 1 L, projOp (L - l) (Q_lvl l - Q_lvl (l - 1)) := by rfl
@[simp] theorem multilevelSurrogate_zero {α : Type*} [AddCommGroup α]
    (projOp : ℕ → α → α) (Q_lvl : ℕ → α) :
    multilevelSurrogate 0 projOp Q_lvl = projOp 0 (Q_lvl 0) := by simp [multilevelSurrogate]

/-- Surrogate expansion `∑_{λ ∈ Λ} q_λ P_λ(ω)` with respect to basis functions `P` on `Ω`. -/
def orthoSurrogateEval {Ω ι : Type*} (Λ : Finset ι) (P : ι → Ω → ℝ) (q : ι → ℝ) (w : Ω) : ℝ :=
  ∑ lam ∈ Λ, q lam * P lam w
theorem orthoSurrogateEval_def {Ω ι : Type*} (Λ : Finset ι) (P : ι → Ω → ℝ) (q : ι → ℝ) :
    orthoSurrogateEval Λ P q = fun w : Ω ↦ ∑ lam ∈ Λ, q lam * P lam w := by rfl
@[simp] theorem orthoSurrogateEval_apply {Ω ι : Type*} (Λ : Finset ι) (P : ι → Ω → ℝ) (q : ι → ℝ)
    (w : Ω) : orthoSurrogateEval Λ P q w = ∑ lam ∈ Λ, q lam * P lam w := by rfl

/-! ### Statistical Quantities and Parameter-Augmented Slice Functionals -/

/-- Real-valued `L²(μ)` norm `(∫ |f|² dμ)^{1/2}` defined via `MeasureTheory.eLpNorm`. -/
noncomputable def l2Norm {α : Type*} [MeasurableSpace α] (f : α → ℝ) (μ : Measure α) : ℝ :=
  (MeasureTheory.eLpNorm f 2 μ).toReal
theorem l2Norm_def {α : Type*} [MeasurableSpace α] (f : α → ℝ) (μ : Measure α) :
    l2Norm f μ = (MeasureTheory.eLpNorm f 2 μ).toReal := by rfl
@[simp] theorem l2Norm_apply {α : Type*} [MeasurableSpace α] (f : α → ℝ) (μ : Measure α) :
    l2Norm f μ = (MeasureTheory.eLpNorm f 2 μ).toReal := by rfl

/-- Standard deviation `𝕍[X]^{1/2}` of a real-valued random variable `X` under measure `μ`. -/
noncomputable def stdDev {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  Real.sqrt (ProbabilityTheory.variance X μ)
theorem stdDev_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) :
    stdDev X μ = Real.sqrt (ProbabilityTheory.variance X μ) := by rfl
@[simp] theorem stdDev_apply {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) :
    stdDev X μ = Real.sqrt (ProbabilityTheory.variance X μ) := by rfl

/-- Cumulative distribution function `F_X(x) = cdf (μ.map X) x` of `X` under measure `μ`. -/
noncomputable def rvCdf {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (μ.map X) x
theorem rvCdf_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) :
    rvCdf X μ = fun x : ℝ ↦ ProbabilityTheory.cdf (μ.map X) x := by rfl
@[simp] theorem rvCdf_apply {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) (x : ℝ) :
    rvCdf X μ x = ProbabilityTheory.cdf (μ.map X) x := by rfl

/-- Kolmogorov-Smirnov uniform distance `sup_{x ∈ ℝ} |F_X(x) - F_Y(x)|` between two CDFs. -/
noncomputable def cdfSupDist {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  sSup (Set.range fun x : ℝ ↦ |rvCdf X μ x - rvCdf Y μ x|)
theorem cdfSupDist_def {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (μ : Measure Ω) :
    cdfSupDist X Y μ = sSup (Set.range fun x : ℝ ↦ |rvCdf X μ x - rvCdf Y μ x|) := by rfl

/-- Lower `p`-quantile `inf {q ∈ ℝ : F_X(q) ≥ p}` of a random variable `X` under `μ`. -/
noncomputable def rvQuantile {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω)
    (p : ℝ) : ℝ := (μ.map X).quantile p
theorem rvQuantile_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) :
    rvQuantile X μ = fun p : ℝ ↦ (μ.map X).quantile p := by rfl
@[simp] theorem rvQuantile_apply {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω)
    (p : ℝ) : rvQuantile X μ p = (μ.map X).quantile p := by rfl

/-- Pointwise expectation `m(x) = 𝔼[Q(·, x)]` of `Q : Ω × Χ → ℝ` under `μ_ω`. -/
noncomputable def paramMean {Ω Χ : Type*} [MeasurableSpace Ω]
    (Q : Ω × Χ → ℝ) (μ_ω : Measure Ω) (x : Χ) : ℝ := ∫ w, Q (w, x) ∂μ_ω
theorem paramMean_def {Ω Χ : Type*} [MeasurableSpace Ω] (Q : Ω × Χ → ℝ) (μ_ω : Measure Ω) :
    paramMean Q μ_ω = fun x : Χ ↦ ∫ w, Q (w, x) ∂μ_ω := by rfl
@[simp] theorem paramMean_apply {Ω Χ : Type*} [MeasurableSpace Ω]
    (Q : Ω × Χ → ℝ) (μ_ω : Measure Ω) (x : Χ) : paramMean Q μ_ω x = ∫ w, Q (w, x) ∂μ_ω := by rfl

/-- Pointwise standard deviation `s(x) = 𝕍[Q(·, x)]^{1/2}` across the parameter domain `Χ`. -/
noncomputable def paramStdDev {Ω Χ : Type*} [MeasurableSpace Ω]
    (Q : Ω × Χ → ℝ) (μ_ω : Measure Ω) (x : Χ) : ℝ := stdDev (fun w ↦ Q (w, x)) μ_ω
theorem paramStdDev_def {Ω Χ : Type*} [MeasurableSpace Ω] (Q : Ω × Χ → ℝ) (μ_ω : Measure Ω) :
    paramStdDev Q μ_ω = fun x : Χ ↦ stdDev (fun w ↦ Q (w, x)) μ_ω := by rfl
@[simp] theorem paramStdDev_apply {Ω Χ : Type*} [MeasurableSpace Ω]
    (Q : Ω × Χ → ℝ) (μ_ω : Measure Ω) (x : Χ) :
    paramStdDev Q μ_ω x = stdDev (fun w ↦ Q (w, x)) μ_ω := by rfl

/-- Pointwise cumulative distribution function `F_z(x) = ℙ(Q(·, x) ≤ z)` across `Χ`. -/
noncomputable def paramCdf {Ω Χ : Type*} [MeasurableSpace Ω]
    (Q : Ω × Χ → ℝ) (μ_ω : Measure Ω) (z : ℝ) (x : Χ) : ℝ := rvCdf (fun w ↦ Q (w, x)) μ_ω z
theorem paramCdf_def {Ω Χ : Type*} [MeasurableSpace Ω]
    (Q : Ω × Χ → ℝ) (μ_ω : Measure Ω) (z : ℝ) :
    paramCdf Q μ_ω z = fun x : Χ ↦ rvCdf (fun w ↦ Q (w, x)) μ_ω z := by rfl
@[simp] theorem paramCdf_apply {Ω Χ : Type*} [MeasurableSpace Ω]
    (Q : Ω × Χ → ℝ) (μ_ω : Measure Ω) (z : ℝ) (x : Χ) :
    paramCdf Q μ_ω z x = rvCdf (fun w ↦ Q (w, x)) μ_ω z := by rfl

/-- Pointwise `p`-quantile `q(x) = q_{Q(·, x)}(p)` across the parameter domain `Χ`. -/
noncomputable def paramQuantile {Ω Χ : Type*} [MeasurableSpace Ω]
    (Q : Ω × Χ → ℝ) (μ_ω : Measure Ω) (p : ℝ) (x : Χ) : ℝ := rvQuantile (fun w ↦ Q (w, x)) μ_ω p
theorem paramQuantile_def {Ω Χ : Type*} [MeasurableSpace Ω]
    (Q : Ω × Χ → ℝ) (μ_ω : Measure Ω) (p : ℝ) :
    paramQuantile Q μ_ω p = fun x : Χ ↦ rvQuantile (fun w ↦ Q (w, x)) μ_ω p := by rfl
@[simp] theorem paramQuantile_apply {Ω Χ : Type*} [MeasurableSpace Ω]
    (Q : Ω × Χ → ℝ) (μ_ω : Measure Ω) (p : ℝ) (x : Χ) :
    paramQuantile Q μ_ω p x = rvQuantile (fun w ↦ Q (w, x)) μ_ω p := by rfl

/-! ### Tensorized Legendre Basis and Coordinate-Subset Partial Evaluation on `[0, 1]^d` -/

/-- Uniform Lebesgue probability measure on the `d`-dimensional unit hypercube `[0, 1]^d`. -/
noncomputable def unitCubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
theorem unitCubeMeasure_def (d : ℕ) : unitCubeMeasure d =
    Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) := by rfl

/-- Tensorized orthonormal shifted Legendre polynomial `P_λ(w) = ∏_{i=1}^d P_{λ_i}(w_i)`. -/
noncomputable def tensorLegendreBasis {d : ℕ} (lam : Fin d → ℕ) (w : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, Polynomial.shiftedLegendreOrthonormal (lam i) (w i)
theorem tensorLegendreBasis_def {d : ℕ} (lam : Fin d → ℕ) : tensorLegendreBasis lam =
    fun w : Fin d → ℝ ↦ ∏ i : Fin d, Polynomial.shiftedLegendreOrthonormal (lam i) (w i) := by rfl
@[simp] theorem tensorLegendreBasis_apply {d : ℕ} (lam : Fin d → ℕ) (w : Fin d → ℝ) :
    tensorLegendreBasis lam w =
      ∏ i : Fin d, Polynomial.shiftedLegendreOrthonormal (lam i) (w i) := by rfl

/-- Coordinate assignments on `{i : Fin d // i ∉ I}`, representing `ℝ^{d - |I|}`. -/
abbrev ComplCoords (d : ℕ) (I : Finset (Fin d)) : Type := {i : Fin d // i ∉ I} → ℝ

/-- Uniform Lebesgue probability measure on the complementary unit cube `[0, 1]^{d - |I|}`. -/
noncomputable def complCubeMeasure (d : ℕ) (I : Finset (Fin d)) :
    Measure ({i : Fin d // i ∉ I} → ℝ) :=
  Measure.pi fun _ : {i : Fin d // i ∉ I} ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
theorem complCubeMeasure_def (d : ℕ) (I : Finset (Fin d)) : complCubeMeasure d I =
    Measure.pi fun _ : {i : Fin d // i ∉ I} ↦
      (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) := by rfl

/-- Coordinate-splicing map combining fixed values `x` on `I` with coordinates `y` on `Iᶜ`. -/
def spliceCoords {d : ℕ} (I : Finset (Fin d))
    (x : {i : Fin d // i ∈ I} → ℝ) (y : {i : Fin d // i ∉ I} → ℝ) : Fin d → ℝ :=
  fun i ↦ if hi : i ∈ I then x ⟨i, hi⟩ else y ⟨i, hi⟩
theorem spliceCoords_def {d : ℕ} (I : Finset (Fin d))
    (x : {i : Fin d // i ∈ I} → ℝ) (y : {i : Fin d // i ∉ I} → ℝ) :
    spliceCoords I x y = fun i : Fin d ↦ if hi : i ∈ I then x ⟨i, hi⟩ else y ⟨i, hi⟩ := by rfl
@[simp] theorem spliceCoords_apply_of_mem {d : ℕ} (I : Finset (Fin d))
    (x : {i : Fin d // i ∈ I} → ℝ) (y : {i : Fin d // i ∉ I} → ℝ) {i : Fin d} (hi : i ∈ I) :
    spliceCoords I x y i = x ⟨i, hi⟩ := by rw [spliceCoords_def]; dsimp; split_ifs; rfl
@[simp] theorem spliceCoords_apply_of_notMem {d : ℕ} (I : Finset (Fin d))
    (x : {i : Fin d // i ∈ I} → ℝ) (y : {i : Fin d // i ∉ I} → ℝ) {i : Fin d} (hi : i ∉ I) :
    spliceCoords I x y i = y ⟨i, hi⟩ := by rw [spliceCoords_def]; dsimp; split_ifs; rfl

/-- Partial evaluation `f_x : ℝ^{Iᶜ} → ℝ` of `f : ℝ^d → ℝ` fixing coordinates in `I` to `x`. -/
def partialEval {d : ℕ} (I : Finset (Fin d)) (f : (Fin d → ℝ) → ℝ)
    (x : {i : Fin d // i ∈ I} → ℝ) : ({i : Fin d // i ∉ I} → ℝ) → ℝ :=
  fun y ↦ f (spliceCoords I x y)
theorem partialEval_def {d : ℕ} (I : Finset (Fin d)) (f : (Fin d → ℝ) → ℝ)
    (x : {i : Fin d // i ∈ I} → ℝ) :
    partialEval I f x = fun y : {i : Fin d // i ∉ I} → ℝ ↦ f (spliceCoords I x y) := by rfl
@[simp] theorem partialEval_apply {d : ℕ} (I : Finset (Fin d)) (f : (Fin d → ℝ) → ℝ)
    (x : {i : Fin d // i ∈ I} → ℝ) (y : {i : Fin d // i ∉ I} → ℝ) :
    partialEval I f x y = f (spliceCoords I x y) := by rfl

/-- Restriction `(λ_i)_{i ∉ I}` of a multi-index `lam : Fin d → ℕ` to the complement of `I`. -/
def restrictCompl {d : ℕ} (I : Finset (Fin d)) (lam : Fin d → ℕ) : {i : Fin d // i ∉ I} → ℕ :=
  fun i ↦ lam i.1
theorem restrictCompl_def {d : ℕ} (I : Finset (Fin d)) (lam : Fin d → ℕ) :
    restrictCompl I lam = fun i : {i : Fin d // i ∉ I} ↦ lam i.1 := by rfl
@[simp] theorem restrictCompl_apply {d : ℕ} (I : Finset (Fin d)) (lam : Fin d → ℕ)
    (i : {i : Fin d // i ∉ I}) : restrictCompl I lam i = lam i.1 := by rfl

/-- Reduced finite multi-index set `Λ^I = {(λ_i)_{i ∉ I} : λ ∈ Λ}` for finite `Λ`. -/
def reducedIndexSet {d : ℕ} (I : Finset (Fin d)) (Λ : Finset (Fin d → ℕ)) :
    Finset ({i : Fin d // i ∉ I} → ℕ) := Λ.image (restrictCompl I)
theorem reducedIndexSet_def {d : ℕ} (I : Finset (Fin d)) (Λ : Finset (Fin d → ℕ)) :
    reducedIndexSet I Λ = Λ.image (restrictCompl I) := by rfl
@[simp] theorem mem_reducedIndexSet_iff {d : ℕ} {I : Finset (Fin d)} {Λ : Finset (Fin d → ℕ)}
    {mu : {i : Fin d // i ∉ I} → ℕ} :
    mu ∈ reducedIndexSet I Λ ↔ ∃ lam ∈ Λ, restrictCompl I lam = mu := by
  rw [reducedIndexSet_def, Finset.mem_image]

/-- Reduced multi-index set `Λ^I = {(λ_i)_{i ∉ I} : λ ∈ Λ}` for `Λ : Set (Fin d → ℕ)`. -/
def reducedIndexSetInf {d : ℕ} (I : Finset (Fin d)) (Λ : Set (Fin d → ℕ)) :
    Set ({i : Fin d // i ∉ I} → ℕ) := restrictCompl I '' Λ
theorem reducedIndexSetInf_def {d : ℕ} (I : Finset (Fin d)) (Λ : Set (Fin d → ℕ)) :
    reducedIndexSetInf I Λ = restrictCompl I '' Λ := by rfl
@[simp] theorem mem_reducedIndexSetInf_iff {d : ℕ} {I : Finset (Fin d)} {Λ : Set (Fin d → ℕ)}
    {mu : {i : Fin d // i ∉ I} → ℕ} :
    mu ∈ reducedIndexSetInf I Λ ↔ ∃ lam ∈ Λ, restrictCompl I lam = mu := by
  rw [reducedIndexSetInf_def]; exact Set.mem_image _ _ _

/-- Finite fiber `Λ(μ) = {λ ∈ Λ : (λ_i)_{i ∉ I} = μ}` over a reduced multi-index `μ`. -/
def indexFiber {d : ℕ} (I : Finset (Fin d)) (Λ : Finset (Fin d → ℕ))
    (mu : {i : Fin d // i ∉ I} → ℕ) : Finset (Fin d → ℕ) :=
  Λ.filter fun lam ↦ restrictCompl I lam = mu
theorem indexFiber_def {d : ℕ} (I : Finset (Fin d)) (Λ : Finset (Fin d → ℕ))
    (mu : {i : Fin d // i ∉ I} → ℕ) :
    indexFiber I Λ mu = Λ.filter fun lam ↦ restrictCompl I lam = mu := by rfl
@[simp] theorem mem_indexFiber_iff {d : ℕ} {I : Finset (Fin d)} {Λ : Finset (Fin d → ℕ)}
    {mu : {i : Fin d // i ∉ I} → ℕ} {lam : Fin d → ℕ} :
    lam ∈ indexFiber I Λ mu ↔ lam ∈ Λ ∧ restrictCompl I lam = mu := by
  rw [indexFiber_def, Finset.mem_filter]

/-- Fiber `Λ(μ) = {λ ∈ Λ : (λ_i)_{i ∉ I} = μ}` of an arbitrary multi-index set `Λ`. -/
def indexFiberInf {d : ℕ} (I : Finset (Fin d)) (Λ : Set (Fin d → ℕ))
    (mu : {i : Fin d // i ∉ I} → ℕ) : Set (Fin d → ℕ) :=
  {lam ∈ Λ | restrictCompl I lam = mu}
theorem indexFiberInf_def {d : ℕ} (I : Finset (Fin d)) (Λ : Set (Fin d → ℕ))
    (mu : {i : Fin d // i ∉ I} → ℕ) :
    indexFiberInf I Λ mu = {lam ∈ Λ | restrictCompl I lam = mu} := by rfl
@[simp] theorem mem_indexFiberInf_iff {d : ℕ} {I : Finset (Fin d)} {Λ : Set (Fin d → ℕ)}
    {mu : {i : Fin d // i ∉ I} → ℕ} {lam : Fin d → ℕ} :
    lam ∈ indexFiberInf I Λ mu ↔ lam ∈ Λ ∧ restrictCompl I lam = mu := by rfl

/-- Point-dependent Bernstein factor `C_1(x) = (2 / π)^{|I|} ∏_{i ∈ I} 1 / √(x_i (1 - x_i))`. -/
noncomputable def partialEvalC1 {d : ℕ} (I : Finset (Fin d))
    (x : {i : Fin d // i ∈ I} → ℝ) : ℝ :=
  (2 / Real.pi) ^ I.card * ∏ i : {i : Fin d // i ∈ I}, 1 / Real.sqrt (x i * (1 - x i))
theorem partialEvalC1_def {d : ℕ} (I : Finset (Fin d)) (x : {i : Fin d // i ∈ I} → ℝ) :
    partialEvalC1 I x = (2 / Real.pi) ^ I.card *
      ∏ i : {i : Fin d // i ∈ I}, 1 / Real.sqrt (x i * (1 - x i)) := by rfl
@[simp] theorem partialEvalC1_apply {d : ℕ} (I : Finset (Fin d)) (x : {i : Fin d // i ∈ I} → ℝ) :
    partialEvalC1 I x = (2 / Real.pi) ^ I.card *
      ∏ i : {i : Fin d // i ∈ I}, 1 / Real.sqrt (x i * (1 - x i)) := by rfl

/-- Off-diagonal Legendre-coefficient cross-sum `C_2` for a finite index set `Λ`. -/
def partialEvalC2Fin {d : ℕ} (I : Finset (Fin d)) (Λ : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) : ℝ :=
  ∑ mu ∈ reducedIndexSet I Λ, ∑ lam ∈ indexFiber I Λ mu,
    ∑ nu ∈ (indexFiber I Λ mu).erase lam, |c lam| * |c nu|
theorem partialEvalC2Fin_def {d : ℕ} (I : Finset (Fin d)) (Λ : Finset (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) : partialEvalC2Fin I Λ c =
      ∑ mu ∈ reducedIndexSet I Λ, ∑ lam ∈ indexFiber I Λ mu,
        ∑ nu ∈ (indexFiber I Λ mu).erase lam, |c lam| * |c nu| := by rfl

/-- Off-diagonal Legendre-coefficient cross-series `C_2` for arbitrary `Λ : Set (Fin d → ℕ)`. -/
noncomputable def partialEvalC2 {d : ℕ} (I : Finset (Fin d)) (Λ : Set (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) : ℝ :=
  ∑' mu : reducedIndexSetInf I Λ, ∑' lam : indexFiberInf I Λ mu.1,
    ∑' nu : {nu : Fin d → ℕ // nu ∈ indexFiberInf I Λ mu.1 ∧ nu ≠ lam.1}, |c lam.1| * |c nu.1|
theorem partialEvalC2_def {d : ℕ} (I : Finset (Fin d)) (Λ : Set (Fin d → ℕ))
    (c : (Fin d → ℕ) → ℝ) : partialEvalC2 I Λ c =
      ∑' mu : reducedIndexSetInf I Λ, ∑' lam : indexFiberInf I Λ mu.1,
        ∑' nu : {nu : Fin d → ℕ // nu ∈ indexFiberInf I Λ mu.1 ∧ nu ≠ lam.1},
          |c lam.1| * |c nu.1| := by rfl

/-- Slice-to-bound ratio `R(x)` comparing slice `L²` error against `C_1 (C_2 + ‖·‖²)`. -/
noncomputable def partialEvalRatio {Ω Χ : Type*} [MeasurableSpace Ω] [MeasurableSpace Χ]
    (Q Qhat : Ω × Χ → ℝ) (μ_ω : Measure Ω) (μ_x : Measure Χ)
    (C1 : Χ → ℝ) (C2 : ℝ) (x : Χ) : ℝ :=
  Real.sqrt (l2Norm (fun w ↦ Q (w, x) - Qhat (w, x)) μ_ω ^ 2 /
    (C1 x * (C2 + l2Norm (fun p ↦ Q p - Qhat p) (μ_ω.prod μ_x) ^ 2)))
theorem partialEvalRatio_def {Ω Χ : Type*} [MeasurableSpace Ω] [MeasurableSpace Χ]
    (Q Qhat : Ω × Χ → ℝ) (μ_ω : Measure Ω) (μ_x : Measure Χ) (C1 : Χ → ℝ) (C2 : ℝ) :
    partialEvalRatio Q Qhat μ_ω μ_x C1 C2 = fun x : Χ ↦
      Real.sqrt (l2Norm (fun w ↦ Q (w, x) - Qhat (w, x)) μ_ω ^ 2 /
        (C1 x * (C2 + l2Norm (fun p ↦ Q p - Qhat p) (μ_ω.prod μ_x) ^ 2))) := by rfl
@[simp] theorem partialEvalRatio_apply {Ω Χ : Type*} [MeasurableSpace Ω] [MeasurableSpace Χ]
    (Q Qhat : Ω × Χ → ℝ) (μ_ω : Measure Ω) (μ_x : Measure Χ) (C1 : Χ → ℝ) (C2 : ℝ) (x : Χ) :
    partialEvalRatio Q Qhat μ_ω μ_x C1 C2 x =
      Real.sqrt (l2Norm (fun w ↦ Q (w, x) - Qhat (w, x)) μ_ω ^ 2 /
        (C1 x * (C2 + l2Norm (fun p ↦ Q p - Qhat p) (μ_ω.prod μ_x) ^ 2))) := by rfl

end Papers.arxiv_2412_08459
