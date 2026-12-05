module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Philipp, Manuel Schaller, Karl
   Worthmann, Sebastian Peitz, Feliks Nüske, "Invariance of Gaussian RKHSs under Koopman
   operators of stochastic differential equations with constant matrix coefficients",
   arXiv:2405.14429, https://arxiv.org/abs/2405.14429. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Continuity

/-!
# Ornstein–Uhlenbeck Stationary Measure, Transition Kernel, and Koopman Semigroup

This module formalizes the Ornstein–Uhlenbeck stochastic differential equation setting,
controllability Gramians, stationary Gaussian distribution, Markov transition kernel, Koopman
operator contraction semigroup on $L^2(\mu)$, and Lyapunov matrix-inequality remarks in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2405_14429.ouStationaryCov`, `Papers.arxiv_2405_14429.ouFiniteCov`: the
  infinite-horizon controllability Gramian $\Sigma$ and finite-horizon Gramian $\Sigma(t)$, with
  positivity, symmetry, continuous Lyapunov equation, and semigroup addition law.
* `Papers.arxiv_2405_14429.ouStationaryMeasure`: the centered Gaussian measure
  $\mu = \mathcal{N}(0, \Sigma)$ on `EuclideanSpace ℝ d`, its Lebesgue density
  `multivariateGaussianPDF 0 (ouStationaryCov A B)`, full topological support, open-positivity,
  and uniqueness among stationary probability laws of the Ornstein–Uhlenbeck transition semigroup.
* `Papers.arxiv_2405_14429.ouTransitionKernel`: the Markov transition kernel
  $\rho_t(x, \cdot) = \mathcal{N}(e^{At} x, \Sigma(t))$, its `IsMarkovKernel` instance, Lebesgue
  density for $t > 0$, Dirac evaluation at $t = 0$, Chapman–Kolmogorov composition law,
  stationarity $\rho_t \circ \mu = \mu$, and mild-solution one-step Gaussian transition law.
* `Papers.arxiv_2405_14429.ouKoopmanFun`, `Papers.arxiv_2405_14429.ouKoopmanCLM`,
  `Papers.arxiv_2405_14429.ouKoopmanSemigroup`: pointwise conditional-expectation Koopman
  action, bounded linear extension on $L^2(\mu)$, and strongly continuous contraction semigroup
  structure (`TauCeti.Semigroups.ContractionSemigroup`).
* `Papers.arxiv_2405_14429.existsUnique_posDef_lyapunov`,
  `Papers.arxiv_2405_14429.lyapunov_ineq_smul_sqrt_ouStationaryCov`,
  `Papers.arxiv_2405_14429.nonempty_posDef_lyapunov_ineq`,
  `Papers.arxiv_2405_14429.exists_pos_smul_lyapunov_ineq_of_isUnit`: Lyapunov solvability on the
  positive-definite cone, explicit Gramian-square-root solutions $C = \alpha \Sigma^{1/2}$, and
  compact-sphere rescaling when $B \in \mathbb{R}^{d \times d}$ is invertible.

## Source correspondence

* Section 2, Ornstein–Uhlenbeck Gramians, stationary law, and transition kernel
  (`main.tex`, lines 277–302):
  `ouStationaryCov`, `ouFiniteCov`, `ouStationaryMeasure`, `ouTransitionKernel`,
  `ouStationaryMeasure_eq_withDensity`, `ouTransitionKernel_eq_withDensity`,
  `ouTransitionKernel_comp`, `ouTransitionKernel_comp_stationary`,
  `eq_ouStationaryMeasure_of_forall_comp_eq`, `hasLaw_ouMildStep_deterministic`,
  `hasLaw_ouMildStep_gaussian`.
* Section 2, Koopman operator and $C_0$-semigroup of contractions (`\label{e:koopman}`,
  lines 303–308): `ouKoopmanFun`, `ouKoopmanCLM`, `ouKoopmanSemigroup`.
* Section 2, Remark 2.2(a, b) (`\label{e:cond}`, lines 330–336):
  `existsUnique_posDef_lyapunov`, `lyapunov_ineq_smul_sqrt_ouStationaryCov`,
  `nonempty_posDef_lyapunov_ineq`, `exists_pos_smul_lyapunov_ineq_of_isUnit`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped BoundedContinuousFunction ENNReal MatrixOrder NNReal ProbabilityTheory
  RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2405_14429

/-! ### 1. Ornstein–Uhlenbeck Controllability Gramians -/

section Gramians

variable {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m]

/-- The infinite-horizon Ornstein–Uhlenbeck controllability Gramian
$\Sigma = \int_0^\infty e^{s A} B B^\top e^{s A^\top}\,ds$. -/
@[expose] def ouStationaryCov (A : Matrix d d ℝ) (B : Matrix d m ℝ) : Matrix d d ℝ :=
  Matrix.infiniteControllabilityGramian A B

/-- Definitional expansion of `ouStationaryCov`. -/
theorem ouStationaryCov_def (A : Matrix d d ℝ) (B : Matrix d m ℝ) :
    ouStationaryCov A B = Matrix.infiniteControllabilityGramian A B := rfl

/-- Entrywise integral representation of `ouStationaryCov` under Hurwitz stability. -/
theorem ouStationaryCov_apply {A : Matrix d d ℝ} (hA : A.IsHurwitzStable) (B : Matrix d m ℝ)
    (i j : d) :
    ouStationaryCov A B i j =
      ∫ s in Set.Ici (0 : ℝ),
        (NormedSpace.exp (s • A) * (B * Bᵀ) * NormedSpace.exp (s • Aᵀ)) i j :=
  hA.infiniteControllabilityGramian_apply B i j

/-- The finite-horizon Ornstein–Uhlenbeck controllability Gramian
$\Sigma(t) = \int_0^t e^{s A} B B^\top e^{s A^\top}\,ds$ for $t \ge 0$ (clamped to `0` for
negative arguments so that `ouFiniteCov A B t` is globally positive semidefinite). -/
@[expose] def ouFiniteCov (A : Matrix d d ℝ) (B : Matrix d m ℝ) (t : ℝ) : Matrix d d ℝ :=
  Matrix.continuousControllabilityGramian A B (max t 0)

/-- Definitional expansion of `ouFiniteCov`. -/
theorem ouFiniteCov_def (A : Matrix d d ℝ) (B : Matrix d m ℝ) (t : ℝ) :
    ouFiniteCov A B t = Matrix.continuousControllabilityGramian A B (max t 0) := rfl

/-- For $t \ge 0$, `ouFiniteCov A B t` coincides with `Matrix.continuousControllabilityGramian`. -/
theorem ouFiniteCov_of_nonneg (A : Matrix d d ℝ) (B : Matrix d m ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ouFiniteCov A B t = Matrix.continuousControllabilityGramian A B t := by
  rw [ouFiniteCov_def, max_eq_left ht]

/-- Entrywise integral representation of `ouFiniteCov` for $t \ge 0$. -/
theorem ouFiniteCov_apply_of_nonneg (A : Matrix d d ℝ) (B : Matrix d m ℝ) {t : ℝ} (ht : 0 ≤ t)
    (i j : d) :
    ouFiniteCov A B t i j =
      ∫ s in (0 : ℝ)..t,
        (NormedSpace.exp (s • A) * (B * Bᵀ) * NormedSpace.exp (s • Aᵀ)) i j := by
  rw [ouFiniteCov_of_nonneg A B ht, Matrix.continuousControllabilityGramian_apply]

/-- At $t = 0$, the finite-horizon Gramian `ouFiniteCov` vanishes. -/
@[simp, grind =]
theorem ouFiniteCov_zero (A : Matrix d d ℝ) (B : Matrix d m ℝ) :
    ouFiniteCov A B 0 = 0 := by
  simp [ouFiniteCov_def]

/-- For $t \le 0$, `ouFiniteCov A B t` vanishes. -/
theorem ouFiniteCov_of_nonpos (A : Matrix d d ℝ) (B : Matrix d m ℝ) {t : ℝ} (ht : t ≤ 0) :
    ouFiniteCov A B t = 0 := by
  rw [ouFiniteCov_def, max_eq_right ht, Matrix.continuousControllabilityGramian_zero]

/-- Continuity of `t ↦ ouFiniteCov A B t`. -/
@[fun_prop]
theorem continuous_ouFiniteCov (A : Matrix d d ℝ) (B : Matrix d m ℝ) :
    Continuous (ouFiniteCov A B) :=
  (Matrix.continuous_continuousControllabilityGramian A B).comp
    (continuous_id.max continuous_const)

/-- Measurability of `t ↦ ouFiniteCov A B t`. -/
@[fun_prop]
theorem measurable_ouFiniteCov (A : Matrix d d ℝ) (B : Matrix d m ℝ) :
    Measurable (ouFiniteCov A B) :=
  (continuous_ouFiniteCov A B).measurable

/-- Symmetry of `ouStationaryCov`. -/
theorem isSymm_ouStationaryCov (A : Matrix d d ℝ) (B : Matrix d m ℝ) :
    (ouStationaryCov A B).IsSymm :=
  Matrix.isSymm_infiniteControllabilityGramian A B

/-- Positive semidefiniteness of `ouStationaryCov`. -/
theorem posSemidef_ouStationaryCov (A : Matrix d d ℝ) (B : Matrix d m ℝ) :
    (ouStationaryCov A B).PosSemidef :=
  Matrix.posSemidef_infiniteControllabilityGramian A B

/-- Positive definiteness of `ouStationaryCov` when $A$ is Hurwitz and $(A, B)$ is controllable. -/
theorem posDef_ouStationaryCov {A : Matrix d d ℝ} {B : Matrix d m ℝ}
    (hA : A.IsHurwitzStable) (hctrl : A.IsControllable B) :
    (ouStationaryCov A B).PosDef :=
  hA.posDef_infiniteControllabilityGramian hctrl

/-- Algebraic Lyapunov equation $A \Sigma + \Sigma A^\top = - B B^\top$ for `ouStationaryCov`. -/
theorem lyapunov_ouStationaryCov {A : Matrix d d ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix d m ℝ) :
    A * ouStationaryCov A B + ouStationaryCov A B * Aᵀ = -(B * Bᵀ) :=
  hA.mul_infiniteControllabilityGramian_add_mul_transpose B

/-- Symmetry of `ouFiniteCov`. -/
theorem isSymm_ouFiniteCov (A : Matrix d d ℝ) (B : Matrix d m ℝ) (t : ℝ) :
    (ouFiniteCov A B t).IsSymm :=
  Matrix.isSymm_continuousControllabilityGramian A B (max t 0)

/-- Positive semidefiniteness of `ouFiniteCov` for all $t \in \mathbb{R}$. -/
theorem posSemidef_ouFiniteCov (A : Matrix d d ℝ) (B : Matrix d m ℝ) (t : ℝ) :
    (ouFiniteCov A B t).PosSemidef :=
  Matrix.posSemidef_continuousControllabilityGramian A B (le_max_right t 0)

/-- Positive definiteness of `ouFiniteCov A B t` when $(A, B)$ is controllable and $t > 0$. -/
theorem posDef_ouFiniteCov {A : Matrix d d ℝ} {B : Matrix d m ℝ}
    (hctrl : A.IsControllable B) {t : ℝ} (ht : 0 < t) :
    (ouFiniteCov A B t).PosDef := by
  rw [ouFiniteCov_of_nonneg A B ht.le]
  exact hctrl.posDef_continuousControllabilityGramian ht

/-- Semigroup addition identity $\Sigma(s + t) = \Sigma(s) + e^{s A} \Sigma(t) e^{s A^\top}$ for
$s, t \ge 0$. -/
theorem ouFiniteCov_add (A : Matrix d d ℝ) (B : Matrix d m ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) :
    ouFiniteCov A B (s + t) =
      ouFiniteCov A B s +
        NormedSpace.exp (s • A) * ouFiniteCov A B t * NormedSpace.exp (s • Aᵀ) := by
  rw [ouFiniteCov_of_nonneg A B (add_nonneg hs ht), ouFiniteCov_of_nonneg A B hs,
    ouFiniteCov_of_nonneg A B ht]
  exact Matrix.continuousControllabilityGramian_add A B s t

/-- Under Hurwitz stability, `ouFiniteCov A B t` converges to `ouStationaryCov A B` as
$t \to +\infty$. -/
theorem tendsto_ouFiniteCov_atTop {A : Matrix d d ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix d m ℝ) :
    Tendsto (ouFiniteCov A B) atTop (𝓝 (ouStationaryCov A B)) := by
  refine (hA.tendsto_continuousControllabilityGramian B).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (ouFiniteCov_of_nonneg A B ht).symm

/-- Key covariance stationarity identity: for Hurwitz-stable $A$ and $t \ge 0$,
$e^{t A} \Sigma e^{t A^\top} + \Sigma(t) = \Sigma$. -/
theorem exp_mul_ouStationaryCov_add_ouFiniteCov {A : Matrix d d ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix d m ℝ) {t : ℝ} (ht : 0 ≤ t) :
    NormedSpace.exp (t • A) * ouStationaryCov A B * NormedSpace.exp (t • Aᵀ) +
      ouFiniteCov A B t = ouStationaryCov A B := by
  rw [ouFiniteCov_of_nonneg A B ht, ouStationaryCov_def]
  have hlim_rhs := hA.tendsto_continuousControllabilityGramian B
  have hlim_shift :
      Tendsto (fun s : ℝ ↦ Matrix.continuousControllabilityGramian A B (t + s)) atTop
        (𝓝 (Matrix.infiniteControllabilityGramian A B)) :=
    hlim_rhs.comp (tendsto_atTop_add_const_left atTop t tendsto_id)
  have hlim_lhs :
      Tendsto (fun s : ℝ ↦ Matrix.continuousControllabilityGramian A B t +
          NormedSpace.exp (t • A) * Matrix.continuousControllabilityGramian A B s *
            NormedSpace.exp (t • Aᵀ))
        atTop
        (𝓝 (Matrix.continuousControllabilityGramian A B t +
          NormedSpace.exp (t • A) * Matrix.infiniteControllabilityGramian A B *
            NormedSpace.exp (t • Aᵀ))) := by
    have hmul : Continuous fun M : Matrix d d ℝ ↦
        NormedSpace.exp (t • A) * M * NormedSpace.exp (t • Aᵀ) :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact tendsto_const_nhds.add (hmul.continuousAt.tendsto.comp hlim_rhs)
  have heq : (fun s : ℝ ↦ Matrix.continuousControllabilityGramian A B (t + s)) =
      fun s : ℝ ↦ Matrix.continuousControllabilityGramian A B t +
        NormedSpace.exp (t • A) * Matrix.continuousControllabilityGramian A B s *
          NormedSpace.exp (t • Aᵀ) :=
    funext fun s ↦ Matrix.continuousControllabilityGramian_add A B t s
  rw [heq] at hlim_shift
  have hident := tendsto_nhds_unique hlim_lhs hlim_shift
  rwa [add_comm] at hident

end Gramians

/-! ### 2. Stationary Gaussian Distribution and Markov Transition Kernel -/

section StationaryAndTransition

variable {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m]

/-- The Ornstein–Uhlenbeck stationary Gaussian probability measure
$\mu = \mathcal{N}(0, \Sigma)$ on `EuclideanSpace ℝ d`. -/
@[expose] def ouStationaryMeasure (A : Matrix d d ℝ) (B : Matrix d m ℝ) :
    Measure (EuclideanSpace ℝ d) :=
  ProbabilityTheory.multivariateGaussian 0 (ouStationaryCov A B)

/-- Definitional expansion of `ouStationaryMeasure`. -/
theorem ouStationaryMeasure_def (A : Matrix d d ℝ) (B : Matrix d m ℝ) :
    ouStationaryMeasure A B = ProbabilityTheory.multivariateGaussian 0 (ouStationaryCov A B) := rfl

/-- `ouStationaryMeasure A B` is a probability measure. -/
instance instIsProbabilityMeasureOUStationary (A : Matrix d d ℝ) (B : Matrix d m ℝ) :
    IsProbabilityMeasure (ouStationaryMeasure A B) := by
  rw [ouStationaryMeasure_def]
  infer_instance

/-- `ouStationaryMeasure A B` is a Gaussian measure. -/
instance instIsGaussianOUStationary (A : Matrix d d ℝ) (B : Matrix d m ℝ) :
    IsGaussian (ouStationaryMeasure A B) := by
  rw [ouStationaryMeasure_def]
  infer_instance

/-- Characteristic function of `ouStationaryMeasure`:
$\widehat{\mu}(\xi) = \exp(-\frac{1}{2} \xi^\top \Sigma \xi)$. -/
theorem charFun_ouStationaryMeasure (A : Matrix d d ℝ) (B : Matrix d m ℝ)
    (ξ : EuclideanSpace ℝ d) :
    charFun (ouStationaryMeasure A B) ξ =
      Complex.exp (-((ξ.ofLp ⬝ᵥ ouStationaryCov A B *ᵥ ξ.ofLp : ℝ) : ℂ) / 2) := by
  rw [ouStationaryMeasure_def, charFun_multivariateGaussian (posSemidef_ouStationaryCov A B)]
  simp [neg_div]

/-- When $A$ is Hurwitz and $(A, B)$ is controllable, `ouStationaryMeasure A B` is absolutely
continuous with respect to Lebesgue measure with density
`TauCeti.Probability.multivariateGaussianPDF 0 (ouStationaryCov A B)`. -/
theorem ouStationaryMeasure_eq_withDensity {A : Matrix d d ℝ} {B : Matrix d m ℝ}
    (hA : A.IsHurwitzStable) (hctrl : A.IsControllable B) :
    ouStationaryMeasure A B =
      volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 (ouStationaryCov A B)) :=
  TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_ouStationaryCov hA hctrl) 0

/-- When $A$ is Hurwitz and $(A, B)$ is controllable, `ouStationaryMeasure A B` has full
topological support `Set.univ`. -/
theorem support_ouStationaryMeasure {A : Matrix d d ℝ} {B : Matrix d m ℝ}
    (hA : A.IsHurwitzStable) (hctrl : A.IsControllable B) :
    (ouStationaryMeasure A B).support = Set.univ := by
  have hpd := posDef_ouStationaryCov hA hctrl
  rw [ouStationaryMeasure_def, TauCeti.Probability.support_multivariateGaussian hpd.posSemidef]
  ext x
  simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, Set.mem_univ,
    iff_true, LinearMap.mem_range]
  refine ⟨(ouStationaryCov A B)⁻¹.toEuclideanLin x, ?_⟩
  have hmul : (ouStationaryCov A B).toEuclideanLin
      ((ouStationaryCov A B)⁻¹.toEuclideanLin x) =
      (ouStationaryCov A B * (ouStationaryCov A B)⁻¹).toEuclideanLin x := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  rw [hmul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hpd.det_pos.ne'),
    Matrix.toLpLin_one, LinearMap.id_apply]

/-- When $A$ is Hurwitz and $(A, B)$ is controllable, `ouStationaryMeasure A B` charges every
nonempty open set (`Measure.IsOpenPosMeasure`). -/
theorem isOpenPosMeasure_ouStationaryMeasure {A : Matrix d d ℝ} {B : Matrix d m ℝ}
    (hA : A.IsHurwitzStable) (hctrl : A.IsControllable B) :
    (ouStationaryMeasure A B).IsOpenPosMeasure := by
  refine ⟨fun U hU hne ↦ ?_⟩
  obtain ⟨x, hxU⟩ := hne
  have hxsupp : x ∈ (ouStationaryMeasure A B).support := by
    rw [support_ouStationaryMeasure hA hctrl]
    exact Set.mem_univ x
  exact ((Measure.mem_support_iff_forall x).mp hxsupp U (hU.mem_nhds hxU)).ne'

private lemma continuous_exp_smul (A : Matrix d d ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) := by
  let : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private lemma continuous_ouMean_uncurry (A : Matrix d d ℝ) :
    Continuous fun p : ℝ × EuclideanSpace ℝ d ↦
      (NormedSpace.exp (p.1 • A)).toEuclideanLin p.2 := by
  have hmat : Continuous fun p : ℝ × EuclideanSpace ℝ d ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (p.1 • A)) :=
    (Matrix.continuous_toEuclideanCLM (𝕜 := ℝ)).comp
      ((continuous_exp_smul A).comp continuous_fst)
  have hclm := hmat.clm_apply continuous_snd
  exact hclm.congr fun p ↦ Matrix.toEuclideanCLM_apply _ _

/-- The Ornstein–Uhlenbeck Markov transition kernel
$\rho_t(x, \cdot) = \mathcal{N}(e^{t A} x, \Sigma(t))$ on `EuclideanSpace ℝ d` (for $t \ge 0$;
clamped to $\delta_{e^{t A} x}$ for $t \le 0$ via `ouFiniteCov`). -/
@[expose] def ouTransitionKernel (A : Matrix d d ℝ) (B : Matrix d m ℝ) (t : ℝ) :
    Kernel (EuclideanSpace ℝ d) (EuclideanSpace ℝ d) where
  toFun x := ProbabilityTheory.multivariateGaussian
    ((NormedSpace.exp (t • A)).toEuclideanLin x) (ouFiniteCov A B t)
  measurable' := by
    have hm : Measurable fun x : EuclideanSpace ℝ d ↦
        (NormedSpace.exp (t • A)).toEuclideanLin x :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A))).continuous.measurable
    exact ProbabilityTheory.measurable_multivariateGaussian.comp (hm.prodMk measurable_const)

/-- Pointwise evaluation of `ouTransitionKernel` as a multivariate Gaussian measure. -/
@[simp, grind =]
theorem ouTransitionKernel_apply (A : Matrix d d ℝ) (B : Matrix d m ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ d) :
    ouTransitionKernel A B t x =
      ProbabilityTheory.multivariateGaussian
        ((NormedSpace.exp (t • A)).toEuclideanLin x) (ouFiniteCov A B t) := rfl

/-- `ouTransitionKernel A B t` is a Markov kernel for every $t \in \mathbb{R}$. -/
instance instIsMarkovKernelOUTransition (A : Matrix d d ℝ) (B : Matrix d m ℝ) (t : ℝ) :
    IsMarkovKernel (ouTransitionKernel A B t) :=
  ⟨fun x ↦ by rw [ouTransitionKernel_apply]; infer_instance⟩

/-- At time $t = 0$, `ouTransitionKernel A B 0` is the identity (Dirac) kernel. -/
@[simp]
theorem ouTransitionKernel_zero (A : Matrix d d ℝ) (B : Matrix d m ℝ) :
    ouTransitionKernel A B 0 = Kernel.id := by
  ext x : 1
  rw [ouTransitionKernel_apply, Kernel.id_apply]
  simp [TauCeti.Probability.multivariateGaussian_zero_right]

/-- Pointwise Dirac evaluation `ouTransitionKernel A B 0 x = Measure.dirac x` at $t = 0$. -/
theorem ouTransitionKernel_zero_apply (A : Matrix d d ℝ) (B : Matrix d m ℝ)
    (x : EuclideanSpace ℝ d) :
    ouTransitionKernel A B 0 x = Measure.dirac x := by
  rw [ouTransitionKernel_zero, Kernel.id_apply]

/-- Characteristic function of the transition law $\rho_t(x, \cdot)$:
$\widehat{\rho_t(x, \cdot)}(\xi) =
\exp(i \langle \xi, e^{t A} x \rangle - \frac{1}{2} \xi^\top \Sigma(t) \xi)$. -/
theorem charFun_ouTransitionKernel (A : Matrix d d ℝ) (B : Matrix d m ℝ) (t : ℝ)
    (x ξ : EuclideanSpace ℝ d) :
    charFun (ouTransitionKernel A B t x) ξ =
      Complex.exp (((⟪ξ, (NormedSpace.exp (t • A)).toEuclideanLin x⟫ : ℝ) : ℂ) * Complex.I -
        ((ξ.ofLp ⬝ᵥ ouFiniteCov A B t *ᵥ ξ.ofLp : ℝ) : ℂ) / 2) := by
  rw [ouTransitionKernel_apply, charFun_multivariateGaussian (posSemidef_ouFiniteCov A B t)]

/-- When $(A, B)$ is controllable and $t > 0$, the transition measure $\rho_t(x, \cdot)$ has
Lebesgue density
`TauCeti.Probability.multivariateGaussianPDF ((exp (t • A)).toEuclideanLin x) (ouFiniteCov A B t)`.
-/
theorem ouTransitionKernel_eq_withDensity {A : Matrix d d ℝ} {B : Matrix d m ℝ}
    (hctrl : A.IsControllable B) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ d) :
    ouTransitionKernel A B t x =
      volume.withDensity
        (TauCeti.Probability.multivariateGaussianPDF
          ((NormedSpace.exp (t • A)).toEuclideanLin x) (ouFiniteCov A B t)) :=
  TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_ouFiniteCov hctrl ht) _

/-- **One-step mild-solution Gaussian transition law**: if $X_0$ and $Z_t$ are independent random
vectors on $(\Omega, P)$ with $X_0 \sim \mu_0$ (any initial law; in particular $\delta_x$ or
$\mathcal{N}(m_0, S_0)$) and $Z_t \sim \mathcal{N}(0, \Sigma(t))$ representing the stochastic
convolution $\int_0^t e^{(t - s) A} B\,dW_s$, then $X_t = e^{t A} X_0 + Z_t$ has law
$\rho_t \circ \mu_0$; in particular, starting deterministically at $X_0 \equiv x$, $X_t$ has law
`ouTransitionKernel A B t x`. -/
theorem hasLaw_ouMildStep_deterministic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A : Matrix d d ℝ) (B : Matrix d m ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ d) {Z : Ω → EuclideanSpace ℝ d}
    (hZ : HasLaw Z (ProbabilityTheory.multivariateGaussian 0 (ouFiniteCov A B t)) P) :
    HasLaw (fun ω ↦ (NormedSpace.exp (t • A)).toEuclideanLin x + Z ω)
      (ouTransitionKernel A B t x) P := by
  have hshift :
      (ProbabilityTheory.multivariateGaussian 0 (ouFiniteCov A B t)).map
        (fun z ↦ (NormedSpace.exp (t • A)).toEuclideanLin x + z) =
      ouTransitionKernel A B t x := by
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian 0
      (posSemidef_ouFiniteCov A B t) ((NormedSpace.exp (t • A)).toEuclideanLin x) 1
    simpa [ouTransitionKernel_apply] using h
  have hmp : MeasurePreserving
      (fun z : EuclideanSpace ℝ d ↦ (NormedSpace.exp (t • A)).toEuclideanLin x + z)
      (ProbabilityTheory.multivariateGaussian 0 (ouFiniteCov A B t))
      (ouTransitionKernel A B t x) :=
    ⟨measurable_const_add _, hshift⟩
  exact hmp.fun_comp_hasLaw hZ

/-- **Mild-solution Gaussian propagation from a Gaussian initial condition**: if $X_0$ and $Z_t$
are independent with $X_0 \sim \mathcal{N}(m_0, S_0)$ ($S_0 \ge 0$) and
$Z_t \sim \mathcal{N}(0, \Sigma(t))$, then $X_t = e^{t A} X_0 + Z_t$ has Gaussian law
$\mathcal{N}(e^{t A} m_0, e^{t A} S_0 e^{t A^\top} + \Sigma(t))$. -/
theorem hasLaw_ouMildStep_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A : Matrix d d ℝ) (B : Matrix d m ℝ) (t : ℝ)
    (m₀ : EuclideanSpace ℝ d) {S₀ : Matrix d d ℝ} (hS₀ : S₀.PosSemidef)
    {X₀ Z : Ω → EuclideanSpace ℝ d}
    (hX₀ : HasLaw X₀ (ProbabilityTheory.multivariateGaussian m₀ S₀) P)
    (hZ : HasLaw Z (ProbabilityTheory.multivariateGaussian 0 (ouFiniteCov A B t)) P)
    (hindep : X₀ ⟂ᵢ[P] Z) :
    HasLaw (fun ω ↦ (NormedSpace.exp (t • A)).toEuclideanLin (X₀ ω) + Z ω)
      (ProbabilityTheory.multivariateGaussian
        ((NormedSpace.exp (t • A)).toEuclideanLin m₀)
        (NormedSpace.exp (t • A) * S₀ * NormedSpace.exp (t • Aᵀ) + ouFiniteCov A B t)) P := by
  let E := NormedSpace.exp (t • A)
  have hlin_meas : Measurable (fun x : EuclideanSpace ℝ d ↦ E.toEuclideanLin x) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) E).continuous.measurable
  have hEX₀ : HasLaw (fun ω ↦ E.toEuclideanLin (X₀ ω))
      (ProbabilityTheory.multivariateGaussian (E.toEuclideanLin m₀) (E * S₀ * Eᵀ)) P := by
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian m₀ hS₀ E 0
    simp only [add_zero] at hmap
    exact (MeasurePreserving.mk hlin_meas hmap).fun_comp_hasLaw hX₀
  have hindep' : (fun ω ↦ E.toEuclideanLin (X₀ ω)) ⟂ᵢ[P] Z :=
    hindep.comp hlin_meas measurable_id
  have hES₀ : (E * S₀ * Eᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS₀.mul_mul_conjTranspose_same E
  have hconv := hindep'.hasLaw_fun_add hEX₀ hZ
  have hsum :
      ProbabilityTheory.multivariateGaussian (E.toEuclideanLin m₀) (E * S₀ * Eᵀ) ∗
        ProbabilityTheory.multivariateGaussian 0 (ouFiniteCov A B t) =
      ProbabilityTheory.multivariateGaussian (E.toEuclideanLin m₀)
        (E * S₀ * Eᵀ + ouFiniteCov A B t) := by
    apply Measure.ext_of_charFun
    funext ξ
    rw [charFun_conv, charFun_multivariateGaussian hES₀,
      charFun_multivariateGaussian (posSemidef_ouFiniteCov A B t),
      charFun_multivariateGaussian (hES₀.add (posSemidef_ouFiniteCov A B t)),
      ← Complex.exp_add]
    congr 1
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
      Matrix.add_mulVec, dotProduct_add]
    push_cast
    ring
  have hE_tr : Eᵀ = NormedSpace.exp (t • Aᵀ) := by
    dsimp [E]
    rw [← Matrix.exp_transpose, Matrix.transpose_smul]
  rw [hsum, hE_tr] at hconv
  exact hconv

/-- Helper: characteristic function of the composition `ouTransitionKernel A B t ∘ₘ ν` for any
finite measure `ν`. -/
private lemma charFun_ouTransitionKernel_comp_measure (A : Matrix d d ℝ) (B : Matrix d m ℝ)
    (t : ℝ) (ν : Measure (EuclideanSpace ℝ d)) [IsFiniteMeasure ν] (ξ : EuclideanSpace ℝ d) :
    charFun (ouTransitionKernel A B t ∘ₘ ν) ξ =
      charFun ν ((NormedSpace.exp (t • Aᵀ)).toEuclideanLin ξ) *
        Complex.exp (-((ξ.ofLp ⬝ᵥ ouFiniteCov A B t *ᵥ ξ.ofLp : ℝ) : ℂ) / 2) := by
  have hint : Integrable (fun y : EuclideanSpace ℝ d ↦ Complex.exp (⟪y, ξ⟫ * Complex.I))
      (ouTransitionKernel A B t ∘ₘ ν) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · exact (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const))).aestronglyMeasurable
    · simp [Complex.norm_exp_ofReal_mul_I]
  rw [charFun_apply, Measure.comp_eq_comp_const_apply,
    ProbabilityTheory.Kernel.integral_comp (by rwa [← Measure.comp_eq_comp_const_apply]),
    Kernel.const_apply]
  have hsec : ∀ x : EuclideanSpace ℝ d,
      ∫ y, Complex.exp (⟪y, ξ⟫ * Complex.I) ∂(ouTransitionKernel A B t x) =
        Complex.exp (⟪x, (NormedSpace.exp (t • Aᵀ)).toEuclideanLin ξ⟫ * Complex.I) *
          Complex.exp (-((ξ.ofLp ⬝ᵥ ouFiniteCov A B t *ᵥ ξ.ofLp : ℝ) : ℂ) / 2) := fun x ↦ by
    rw [← charFun_apply, charFun_ouTransitionKernel, sub_eq_add_neg, neg_div, Complex.exp_add]
    congr 2
    have hadj : ⟪ξ, (NormedSpace.exp (t • A)).toEuclideanLin x⟫ =
        ⟪x, (NormedSpace.exp (t • Aᵀ)).toEuclideanLin ξ⟫ := by
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.exp_transpose,
        Matrix.transpose_smul, real_inner_comm]
    rw [hadj]
  simp_rw [hsec, integral_mul_const, ← charFun_apply]

private lemma dotProduct_conj_exp_mulVec (t : ℝ) (A M : Matrix d d ℝ) (ξ : d → ℝ) :
    (NormedSpace.exp (t • Aᵀ) *ᵥ ξ) ⬝ᵥ (M *ᵥ (NormedSpace.exp (t • Aᵀ) *ᵥ ξ)) =
      ξ ⬝ᵥ ((NormedSpace.exp (t • A) * M * NormedSpace.exp (t • Aᵀ)) *ᵥ ξ) := by
  have h1 : (NormedSpace.exp (t • Aᵀ) *ᵥ ξ) ⬝ᵥ (M *ᵥ (NormedSpace.exp (t • Aᵀ) *ᵥ ξ)) =
      (ξ ᵥ* (NormedSpace.exp (t • Aᵀ))ᵀ) ⬝ᵥ (M *ᵥ (NormedSpace.exp (t • Aᵀ) *ᵥ ξ)) := by
    rw [← Matrix.vecMul_transpose]
  have h2 : (ξ ᵥ* (NormedSpace.exp (t • Aᵀ))ᵀ) ⬝ᵥ (M *ᵥ (NormedSpace.exp (t • Aᵀ) *ᵥ ξ)) =
      ξ ⬝ᵥ ((NormedSpace.exp (t • Aᵀ))ᵀ *ᵥ (M *ᵥ (NormedSpace.exp (t • Aᵀ) *ᵥ ξ))) :=
    (Matrix.dotProduct_mulVec ξ (NormedSpace.exp (t • Aᵀ))ᵀ
      (M *ᵥ (NormedSpace.exp (t • Aᵀ) *ᵥ ξ))).symm
  have h3 : (NormedSpace.exp (t • Aᵀ))ᵀ = NormedSpace.exp (t • A) := by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_transpose]
  rw [h1, h2, h3, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Chapman–Kolmogorov semigroup identity** for `ouTransitionKernel`:
for $s, t \ge 0$, $\rho_s \circ_k \rho_t = \rho_{s + t}$. -/
theorem ouTransitionKernel_comp (A : Matrix d d ℝ) (B : Matrix d m ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ouTransitionKernel A B s ∘ₖ ouTransitionKernel A B t = ouTransitionKernel A B (s + t) := by
  ext x : 1
  rw [Kernel.comp_apply]
  apply Measure.ext_of_charFun
  funext ξ
  rw [charFun_ouTransitionKernel_comp_measure, charFun_ouTransitionKernel,
    charFun_ouTransitionKernel, ← Complex.exp_add]
  congr 1
  have hexp_mul' : NormedSpace.exp ((s + t) • A) =
      NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
    rw [add_smul]
    exact Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t)
  have hmean : ⟪(NormedSpace.exp (s • Aᵀ)).toEuclideanLin ξ,
      (NormedSpace.exp (t • A)).toEuclideanLin x⟫ =
      ⟪ξ, (NormedSpace.exp ((s + t) • A)).toEuclideanLin x⟫ := by
    rw [← Matrix.transpose_smul, Matrix.exp_transpose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← hexp_mul']
  have hquad : (((NormedSpace.exp (s • Aᵀ)).toEuclideanLin ξ).ofLp ⬝ᵥ
      ouFiniteCov A B t *ᵥ ((NormedSpace.exp (s • Aᵀ)).toEuclideanLin ξ).ofLp) +
      (ξ.ofLp ⬝ᵥ ouFiniteCov A B s *ᵥ ξ.ofLp) =
      ξ.ofLp ⬝ᵥ ouFiniteCov A B (s + t) *ᵥ ξ.ofLp := by
    have hofLp : ((NormedSpace.exp (s • Aᵀ)).toEuclideanLin ξ).ofLp =
        NormedSpace.exp (s • Aᵀ) *ᵥ ξ.ofLp := rfl
    rw [hofLp, dotProduct_conj_exp_mulVec s A (ouFiniteCov A B t) ξ.ofLp, add_comm,
      ouFiniteCov_add A B hs ht, Matrix.add_mulVec, dotProduct_add]
  rw [hmean, ← hquad]
  push_cast
  ring

/-- **Invariance (stationarity) of `ouStationaryMeasure` under `ouTransitionKernel`**:
for Hurwitz-stable $A$ and $t \ge 0$, $\rho_t \circ_m \mu = \mu$. -/
theorem ouTransitionKernel_comp_stationary {A : Matrix d d ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix d m ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ouTransitionKernel A B t ∘ₘ ouStationaryMeasure A B = ouStationaryMeasure A B := by
  apply Measure.ext_of_charFun
  funext ξ
  rw [charFun_ouTransitionKernel_comp_measure, charFun_ouStationaryMeasure,
    charFun_ouStationaryMeasure, ← Complex.exp_add]
  congr 1
  have hquad : (((NormedSpace.exp (t • Aᵀ)).toEuclideanLin ξ).ofLp ⬝ᵥ
      ouStationaryCov A B *ᵥ ((NormedSpace.exp (t • Aᵀ)).toEuclideanLin ξ).ofLp) +
      (ξ.ofLp ⬝ᵥ ouFiniteCov A B t *ᵥ ξ.ofLp) =
      ξ.ofLp ⬝ᵥ ouStationaryCov A B *ᵥ ξ.ofLp := by
    have hofLp : ((NormedSpace.exp (t • Aᵀ)).toEuclideanLin ξ).ofLp =
        NormedSpace.exp (t • Aᵀ) *ᵥ ξ.ofLp := rfl
    rw [hofLp, dotProduct_conj_exp_mulVec t A (ouStationaryCov A B) ξ.ofLp,
      ← dotProduct_add, ← Matrix.add_mulVec,
      exp_mul_ouStationaryCov_add_ouFiniteCov hA B ht]
  rw [← hquad]
  push_cast
  ring

/-- **Uniqueness of the Ornstein–Uhlenbeck stationary probability distribution**: under Hurwitz
stability of $A$, `ouStationaryMeasure A B` is the unique probability measure $\nu$ on
`EuclideanSpace ℝ d` satisfying $\rho_t \circ_m \nu = \nu$ for all $t \ge 0$. -/
theorem eq_ouStationaryMeasure_of_forall_comp_eq {A : Matrix d d ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix d m ℝ) {ν : Measure (EuclideanSpace ℝ d)} [IsProbabilityMeasure ν]
    (hinv : ∀ t : ℝ, 0 ≤ t → ouTransitionKernel A B t ∘ₘ ν = ν) :
    ν = ouStationaryMeasure A B := by
  apply Measure.ext_of_charFun
  funext ξ
  have hmean_zero :
      Tendsto (fun t : ℝ ↦ (NormedSpace.exp (t • Aᵀ)).toEuclideanLin ξ) atTop (𝓝 0) := by
    have hcont : Continuous fun M : Matrix d d ℝ ↦ M.toEuclideanLin ξ := by
      have hclm := (Matrix.continuous_toEuclideanCLM (𝕜 := ℝ) (ι := d)).clm_apply
        (continuous_const : Continuous fun _ : Matrix d d ℝ ↦ ξ)
      exact hclm.congr fun M ↦ Matrix.toEuclideanCLM_apply M ξ
    have h0 := hcont.continuousAt.tendsto.comp hA.transpose.tendsto_exp_smul_atTop_zero
    simpa only [Function.comp_def, map_zero, LinearMap.zero_apply] using h0
  have hchar_lim :
      Tendsto (fun t : ℝ ↦ charFun ν ((NormedSpace.exp (t • Aᵀ)).toEuclideanLin ξ))
        atTop (𝓝 1) := by
    have hc := ((MeasureTheory.continuous_charFun (μ := ν)).continuousAt.tendsto.comp
      hmean_zero)
    simpa [Function.comp_def, charFun_zero] using hc
  have hexp_lim :
      Tendsto (fun t : ℝ ↦
          Complex.exp (-((ξ.ofLp ⬝ᵥ ouFiniteCov A B t *ᵥ ξ.ofLp : ℝ) : ℂ) / 2))
        atTop (𝓝 (charFun (ouStationaryMeasure A B) ξ)) := by
    rw [charFun_ouStationaryMeasure]
    have hq : Continuous fun M : Matrix d d ℝ ↦
        Complex.exp (-((ξ.ofLp ⬝ᵥ M *ᵥ ξ.ofLp : ℝ) : ℂ) / 2) := by
      have hdot : Continuous fun M : Matrix d d ℝ ↦ (ξ.ofLp ⬝ᵥ M *ᵥ ξ.ofLp : ℝ) :=
        continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
      exact Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp hdot).neg).div_const 2)
    exact hq.continuousAt.tendsto.comp (tendsto_ouFiniteCov_atTop hA B)
  have hprod := (hchar_lim.mul hexp_lim)
  rw [one_mul] at hprod
  have hconst : Tendsto (fun _ : ℝ ↦ charFun ν ξ) atTop
      (𝓝 (charFun (ouStationaryMeasure A B) ξ)) := by
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← charFun_ouTransitionKernel_comp_measure, hinv t ht]
  exact tendsto_const_nhds_iff.mp hconst

end StationaryAndTransition

/-! ### 3. Koopman Operator and Strongly Continuous Contraction Semigroup on $L^2(\mu)$ -/

section KoopmanSemigroup

variable {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m]

/-- Pointwise Koopman conditional-expectation action
$(K^t f)(x) = \int_{\mathbb{R}^d} f(y)\,\rho_t(x, dy)$. -/
@[expose] def ouKoopmanFun (A : Matrix d d ℝ) (B : Matrix d m ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ d → ℝ) (x : EuclideanSpace ℝ d) : ℝ :=
  ∫ y, f y ∂(ouTransitionKernel A B t x)

/-- Definitional expansion of `ouKoopmanFun`. -/
theorem ouKoopmanFun_def (A : Matrix d d ℝ) (B : Matrix d m ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ d → ℝ) (x : EuclideanSpace ℝ d) :
    ouKoopmanFun A B t f x = ∫ y, f y ∂(ouTransitionKernel A B t x) := rfl

/-- Pointwise evaluation rule for `ouKoopmanFun`. -/
@[simp, grind =]
theorem ouKoopmanFun_apply (A : Matrix d d ℝ) (B : Matrix d m ℝ) (t : ℝ)
    (f : EuclideanSpace ℝ d → ℝ) (x : EuclideanSpace ℝ d) :
    ouKoopmanFun A B t f x = ∫ y, f y ∂(ouTransitionKernel A B t x) := rfl

/-- At time $t = 0$, `ouKoopmanFun` acts as the identity on all functions. -/
@[simp]
theorem ouKoopmanFun_zero (A : Matrix d d ℝ) (B : Matrix d m ℝ)
    (f : EuclideanSpace ℝ d → ℝ) :
    ouKoopmanFun A B 0 f = f := by
  ext x
  rw [ouKoopmanFun_def, ouTransitionKernel_zero_apply, integral_dirac]

/-- `ouKoopmanFun` preserves constant functions. -/
@[simp]
theorem ouKoopmanFun_const (A : Matrix d d ℝ) (B : Matrix d m ℝ) (t : ℝ) (c : ℝ) :
    ouKoopmanFun A B t (fun _ ↦ c) = fun _ ↦ c := by
  ext x
  rw [ouKoopmanFun_def, integral_const, probReal_univ, one_smul]

/-- For any bounded continuous function
$g : \mathrm{EuclideanSpace}\ \mathbb{R}\ d \to_b \mathbb{R}$,
the joint map $(t, x) \mapsto (K^t g)(x)$ is continuous on $\mathbb{R} \times \mathbb{R}^d$. -/
theorem continuous_ouKoopmanFun_boundedContinuousFunction (A : Matrix d d ℝ)
    (B : Matrix d m ℝ) (g : EuclideanSpace ℝ d →ᵇ ℝ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ d ↦ ouKoopmanFun A B p.1 g p.2) := by
  let Φ : ℝ × EuclideanSpace ℝ d → ProbabilityMeasure (EuclideanSpace ℝ d) :=
    fun p ↦ (ProbabilityTheory.multivariateGaussian
      ((NormedSpace.exp (p.1 • A)).toEuclideanLin p.2) (ouFiniteCov A B p.1)).toProbabilityMeasure
  have hΦ : Continuous Φ :=
    Continuous.multivariateGaussian (continuous_ouMean_uncurry A)
      ((continuous_ouFiniteCov A B).comp continuous_fst)
      (fun p ↦ posSemidef_ouFiniteCov A B p.1)
  have hcomp := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp hΦ
  exact hcomp.congr fun p ↦ by simp [Φ]

/-- Continuity in $x$ of `ouKoopmanFun A B t g` for a bounded continuous function $g$. -/
theorem continuous_ouKoopmanFun_of_bounded (A : Matrix d d ℝ) (B : Matrix d m ℝ) (t : ℝ)
    {f : EuclideanSpace ℝ d → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Continuous (ouKoopmanFun A B t f) := by
  let g : EuclideanSpace ℝ d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f hf C hC
  let F : ℝ × EuclideanSpace ℝ d → ℝ := fun p ↦ ouKoopmanFun A B p.1 g p.2
  have hjoint : Continuous F := continuous_ouKoopmanFun_boundedContinuousFunction A B g
  have hslice : Continuous fun x : EuclideanSpace ℝ d ↦ F (t, x) :=
    hjoint.comp ((continuous_const : Continuous fun _ : EuclideanSpace ℝ d ↦ t).prodMk
      continuous_id)
  exact hslice.congr fun x ↦ rfl

private lemma memLp_two_ouKoopmanFun {A : Matrix d d ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix d m ℝ) {t : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ d → ℝ}
    (hf : MemLp f 2 (ouStationaryMeasure A B)) :
    MemLp (ouKoopmanFun A B t f) 2 (ouStationaryMeasure A B) ∧
      ∫ x, ‖ouKoopmanFun A B t f x‖ ^ 2 ∂(ouStationaryMeasure A B) ≤
        ∫ x, ‖f x‖ ^ 2 ∂(ouStationaryMeasure A B) := by
  let μ := ouStationaryMeasure A B
  let κ := ouTransitionKernel A B t
  have hcomp_eq : κ ∘ₘ μ = μ := ouTransitionKernel_comp_stationary hA B ht
  have hf_int1 : Integrable f (κ ∘ₘ μ) := by
    rw [hcomp_eq]
    exact hf.integrable one_le_two
  have hf_int2 : Integrable (fun y ↦ f y ^ 2) (κ ∘ₘ μ) := by
    rw [hcomp_eq]
    simpa [Real.norm_eq_abs, sq_abs] using hf.integrable_norm_pow two_ne_zero
  have hae1 : ∀ᵐ x ∂μ, Integrable f (κ x) :=
    Measure.ae_integrable_of_integrable_comp hf_int1
  have hae2 : ∀ᵐ x ∂μ, Integrable (fun y ↦ f y ^ 2) (κ x) :=
    Measure.ae_integrable_of_integrable_comp hf_int2
  have haesm : AEStronglyMeasurable (ouKoopmanFun A B t f) μ := by
    have hf_aesm : AEStronglyMeasurable f ((κ ∘ₖ Kernel.const Unit μ) ()) := by
      simpa [Kernel.comp_apply, Kernel.const_apply, hcomp_eq] using hf.aestronglyMeasurable
    have hint_aesm : AEStronglyMeasurable (fun x ↦ ∫ y, f y ∂(κ x)) μ := by
      simpa [Kernel.const_apply] using hf_aesm.integral_kernel_comp
    exact hint_aesm
  have hjensen : ∀ᵐ x ∂μ, ‖ouKoopmanFun A B t f x‖ ^ 2 ≤ ∫ y, f y ^ 2 ∂(κ x) := by
    filter_upwards [hae1, hae2] with x hx1 hx2
    rw [Real.norm_eq_abs, sq_abs, ouKoopmanFun_def]
    exact (Even.convexOn_pow (𝕜 := ℝ) ⟨1, rfl⟩).map_integral_le
      (continuousOn_pow (n := 2)) isClosed_univ (ae_of_all _ fun _ ↦ Set.mem_univ _) hx1 hx2
  have hdom_int : Integrable (fun x ↦ ∫ y, f y ^ 2 ∂(κ x)) μ := by
    have hf2' : Integrable (fun y ↦ f y ^ 2) ((κ ∘ₖ Kernel.const Unit μ) ()) := by
      simpa [Kernel.comp_apply, Kernel.const_apply] using hf_int2
    simpa [Kernel.const_apply] using hf2'.integral_comp
  have hdom_eq : ∫ x, (∫ y, f y ^ 2 ∂(κ x)) ∂μ = ∫ y, ‖f y‖ ^ 2 ∂μ := by
    have hf2' : Integrable (fun y ↦ f y ^ 2) ((κ ∘ₖ Kernel.const Unit μ) ()) := by
      simpa [Kernel.comp_apply, Kernel.const_apply] using hf_int2
    have heq := ProbabilityTheory.Kernel.integral_comp hf2'
    simp only [Kernel.comp_apply, Kernel.const_apply, hcomp_eq] at heq
    rw [← heq]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [Real.norm_eq_abs, sq_abs]
  have hsq_int : Integrable (fun x ↦ ‖ouKoopmanFun A B t f x‖ ^ 2) μ := by
    refine hdom_int.mono' (haesm.norm.pow 2) ?_
    filter_upwards [hjensen] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  have hmem : MemLp (ouKoopmanFun A B t f) 2 μ := by
    have h1 : MemLp (fun x ↦ ‖ouKoopmanFun A B t f x‖ ^ (2 : ℝ≥0∞).toReal) (2 / 2) μ := by
      rw [ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top, memLp_one_iff_integrable]
      simpa using hsq_int
    exact (memLp_norm_rpow_iff haesm two_ne_zero ENNReal.ofNat_ne_top).mp h1
  refine ⟨hmem, ?_⟩
  calc ∫ x, ‖ouKoopmanFun A B t f x‖ ^ 2 ∂μ
      ≤ ∫ x, (∫ y, f y ^ 2 ∂(κ x)) ∂μ := integral_mono_ae hsq_int hdom_int hjensen
    _ = ∫ y, ‖f y‖ ^ 2 ∂μ := hdom_eq

private lemma ouKoopmanFun_congr_ae {A : Matrix d d ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix d m ℝ) {t : ℝ} (ht : 0 ≤ t) {f g : EuclideanSpace ℝ d → ℝ}
    (hfg : f =ᵐ[ouStationaryMeasure A B] g) :
    ouKoopmanFun A B t f =ᵐ[ouStationaryMeasure A B] ouKoopmanFun A B t g := by
  have hcomp : f =ᵐ[ouTransitionKernel A B t ∘ₘ ouStationaryMeasure A B] g := by
    rwa [ouTransitionKernel_comp_stationary hA B ht]
  filter_upwards [Measure.ae_ae_of_ae_comp hcomp] with x hx
  exact integral_congr_ae hx

/-- The **Ornstein–Uhlenbeck Koopman continuous linear operator**
$K^t : L^2(\mu) \to L^2(\mu)$ for Hurwitz-stable $A$ and $t \ge 0$ (acting as the identity for
$t \le 0$). -/
def ouKoopmanCLM {A : Matrix d d ℝ} (hA : A.IsHurwitzStable) (B : Matrix d m ℝ) (t : ℝ) :
    Lp ℝ 2 (ouStationaryMeasure A B) →L[ℝ] Lp ℝ 2 (ouStationaryMeasure A B) :=
  if ht : 0 ≤ t then
    LinearMap.mkContinuous
      { toFun := fun f ↦ (memLp_two_ouKoopmanFun hA B ht (Lp.memLp f)).1.toLp
          (ouKoopmanFun A B t f)
        map_add' := fun f g ↦ by
          apply Lp.ext
          have hf1 : Integrable (f : EuclideanSpace ℝ d → ℝ)
              (ouTransitionKernel A B t ∘ₘ ouStationaryMeasure A B) := by
            rw [ouTransitionKernel_comp_stationary hA B ht]
            exact (Lp.memLp f).integrable one_le_two
          have hg1 : Integrable (g : EuclideanSpace ℝ d → ℝ)
              (ouTransitionKernel A B t ∘ₘ ouStationaryMeasure A B) := by
            rw [ouTransitionKernel_comp_stationary hA B ht]
            exact (Lp.memLp g).integrable one_le_two
          have hadd_ae := ouKoopmanFun_congr_ae hA B ht (Lp.coeFn_add f g)
          filter_upwards [(memLp_two_ouKoopmanFun hA B ht (Lp.memLp (f + g))).1.coeFn_toLp,
            Lp.coeFn_add
              ((memLp_two_ouKoopmanFun hA B ht (Lp.memLp f)).1.toLp (ouKoopmanFun A B t f))
              ((memLp_two_ouKoopmanFun hA B ht (Lp.memLp g)).1.toLp (ouKoopmanFun A B t g)),
            (memLp_two_ouKoopmanFun hA B ht (Lp.memLp f)).1.coeFn_toLp,
            (memLp_two_ouKoopmanFun hA B ht (Lp.memLp g)).1.coeFn_toLp,
            hadd_ae, Measure.ae_integrable_of_integrable_comp hf1,
            Measure.ae_integrable_of_integrable_comp hg1]
            with x hx_fg hx_sum hxf hxg hx_congr hif hig
          rw [hx_fg, hx_congr, hx_sum, Pi.add_apply, hxf, hxg, ouKoopmanFun_def,
            ouKoopmanFun_def, ouKoopmanFun_def]
          exact integral_add hif hig
        map_smul' := fun c f ↦ by
          apply Lp.ext
          have hsmul_ae := ouKoopmanFun_congr_ae hA B ht (Lp.coeFn_smul c f)
          filter_upwards [(memLp_two_ouKoopmanFun hA B ht (Lp.memLp (c • f))).1.coeFn_toLp,
            Lp.coeFn_smul c
              ((memLp_two_ouKoopmanFun hA B ht (Lp.memLp f)).1.toLp (ouKoopmanFun A B t f)),
            (memLp_two_ouKoopmanFun hA B ht (Lp.memLp f)).1.coeFn_toLp,
            hsmul_ae] with x hxcf hx_smul hxf hx_congr
          rw [hxcf, hx_congr, RingHom.id_apply, hx_smul, Pi.smul_apply, hxf,
            ouKoopmanFun_def, ouKoopmanFun_def]
          simp [Pi.smul_apply, smul_eq_mul, integral_const_mul] }
      1
      (fun f ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hsq :
            ‖(memLp_two_ouKoopmanFun hA B ht (Lp.memLp f)).1.toLp (ouKoopmanFun A B t f)‖ ^ 2 ≤
              (1 * ‖f‖) ^ 2 := by
          rw [MemLp.norm_toLp_sq, one_mul, ← Lp.integral_norm_sq_eq_norm_sq]
          exact (memLp_two_ouKoopmanFun hA B ht (Lp.memLp f)).2
        nlinarith [norm_nonneg
          ((memLp_two_ouKoopmanFun hA B ht (Lp.memLp f)).1.toLp (ouKoopmanFun A B t f)),
          norm_nonneg f])
  else
    ContinuousLinearMap.id ℝ _

/-- Almost-everywhere agreement of `ouKoopmanCLM` with `ouKoopmanFun` for $t \ge 0$. -/
theorem ouKoopmanCLM_coeFn_ae {A : Matrix d d ℝ} (hA : A.IsHurwitzStable) (B : Matrix d m ℝ)
    {t : ℝ} (ht : 0 ≤ t) (f : Lp ℝ 2 (ouStationaryMeasure A B)) :
    (ouKoopmanCLM hA B t f : EuclideanSpace ℝ d → ℝ) =ᵐ[ouStationaryMeasure A B]
      ouKoopmanFun A B t f := by
  dsimp only [ouKoopmanCLM]
  rw [dite_eq_left ht]
  exact (memLp_two_ouKoopmanFun hA B ht (Lp.memLp f)).1.coeFn_toLp

/-- Almost-everywhere agreement of `ouKoopmanCLM` on `MemLp.toLp` with `ouKoopmanFun`. -/
theorem ouKoopmanCLM_toLp_ae {A : Matrix d d ℝ} (hA : A.IsHurwitzStable) (B : Matrix d m ℝ)
    {t : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ d → ℝ}
    (hf : MemLp f 2 (ouStationaryMeasure A B)) :
    (ouKoopmanCLM hA B t (hf.toLp f) : EuclideanSpace ℝ d → ℝ) =ᵐ[ouStationaryMeasure A B]
      ouKoopmanFun A B t f :=
  (ouKoopmanCLM_coeFn_ae hA B ht (hf.toLp f)).trans
    (ouKoopmanFun_congr_ae hA B ht hf.coeFn_toLp)

/-- At $t = 0$, `ouKoopmanCLM` is the identity operator on $L^2(\mu)$. -/
@[simp]
theorem ouKoopmanCLM_zero {A : Matrix d d ℝ} (hA : A.IsHurwitzStable) (B : Matrix d m ℝ) :
    ouKoopmanCLM hA B 0 = ContinuousLinearMap.id ℝ _ := by
  ext f
  filter_upwards [ouKoopmanCLM_coeFn_ae hA B le_rfl f] with x hx
  rwa [ouKoopmanFun_zero] at hx

/-- Contraction bound $\|K^t\|_{L^2(\mu) \to L^2(\mu)} \le 1$ for all $t \in \mathbb{R}$. -/
theorem norm_ouKoopmanCLM_le_one {A : Matrix d d ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix d m ℝ) (t : ℝ) :
    ‖ouKoopmanCLM hA B t‖ ≤ 1 := by
  dsimp only [ouKoopmanCLM]
  split_ifs with ht
  · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · exact ContinuousLinearMap.norm_id_le

/-- Pointwise $L^2(\mu)$ contraction inequality $\|K^t f\|_{L^2(\mu)} \le \|f\|_{L^2(\mu)}$. -/
theorem norm_ouKoopmanCLM_apply_le {A : Matrix d d ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix d m ℝ) (t : ℝ) (f : Lp ℝ 2 (ouStationaryMeasure A B)) :
    ‖ouKoopmanCLM hA B t f‖ ≤ ‖f‖ :=
  ((ouKoopmanCLM hA B t).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (norm_ouKoopmanCLM_le_one hA B t))

/-- Semigroup law $K^{s + t} = K^s \circ K^t$ on $L^2(\mu)$ for $s, t \ge 0$. -/
theorem ouKoopmanCLM_add {A : Matrix d d ℝ} (hA : A.IsHurwitzStable) (B : Matrix d m ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ouKoopmanCLM hA B (s + t) = (ouKoopmanCLM hA B s).comp (ouKoopmanCLM hA B t) := by
  ext f
  have hf_int : Integrable (f : EuclideanSpace ℝ d → ℝ)
      ((ouTransitionKernel A B t ∘ₖ ouTransitionKernel A B s) ∘ₘ ouStationaryMeasure A B) := by
    rw [ouTransitionKernel_comp A B ht hs,
      ouTransitionKernel_comp_stationary hA B (add_nonneg ht hs)]
    exact (Lp.memLp f).integrable one_le_two
  have hae_comp : ∀ᵐ x ∂(ouStationaryMeasure A B),
      Integrable (f : EuclideanSpace ℝ d → ℝ)
        ((ouTransitionKernel A B t ∘ₖ ouTransitionKernel A B s) x) :=
    Measure.ae_integrable_of_integrable_comp hf_int
  have hcongr := ouKoopmanFun_congr_ae hA B hs (ouKoopmanCLM_coeFn_ae hA B ht f)
  filter_upwards [ouKoopmanCLM_coeFn_ae hA B (add_nonneg hs ht) f,
    ouKoopmanCLM_coeFn_ae hA B hs (ouKoopmanCLM hA B t f),
    hcongr, hae_comp] with x hx_st hx_comp hx_c hix
  rw [ContinuousLinearMap.comp_apply, hx_st, hx_comp, hx_c,
    ouKoopmanFun_def, ouKoopmanFun_def, add_comm s t, ← ouTransitionKernel_comp A B ht hs,
    ProbabilityTheory.Kernel.integral_comp hix]
  rfl

private lemma tendsto_ouKoopmanCLM_zero {A : Matrix d d ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix d m ℝ) (f : Lp ℝ 2 (ouStationaryMeasure A B)) :
    Tendsto (fun t : ℝ≥0 ↦ ouKoopmanCLM hA B (t : ℝ) f) (𝓝 0) (𝓝 f) := by
  let μ := ouStationaryMeasure A B
  -- Step 1: strong continuity on bounded continuous functions via DCT.
  have h_bcf : ∀ g : EuclideanSpace ℝ d →ᵇ ℝ,
      Tendsto (fun t : ℝ≥0 ↦
        ouKoopmanCLM hA B (t : ℝ) (BoundedContinuousFunction.toLp (E := ℝ) (p := 2) μ ℝ g))
        (𝓝 0) (𝓝 (BoundedContinuousFunction.toLp (E := ℝ) (p := 2) μ ℝ g)) := fun g ↦ by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let F : ℝ × EuclideanSpace ℝ d → ℝ := fun p ↦ ouKoopmanFun A B p.1 g p.2
    have hcont_joint : Continuous F := continuous_ouKoopmanFun_boundedContinuousFunction A B g
    have hcont_slice : ∀ t : ℝ, Continuous fun x : EuclideanSpace ℝ d ↦ F (t, x) := fun t ↦
      hcont_joint.comp ((continuous_const : Continuous fun _ ↦ t).prodMk continuous_id)
    have hcont_time : ∀ x : EuclideanSpace ℝ d, Continuous fun t : ℝ≥0 ↦ F ((t : ℝ), x) :=
      fun x ↦
        hcont_joint.comp (NNReal.continuous_coe.prodMk (continuous_const : Continuous fun _ ↦ x))
    have hsq_tendsto :
        Tendsto (fun t : ℝ≥0 ↦ ∫ x, ‖ouKoopmanFun A B (t : ℝ) g x - g x‖ ^ 2 ∂μ)
          (𝓝 0) (𝓝 0) := by
      have hdom := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝 (0 : ℝ≥0))
        (F := fun (t : ℝ≥0) (x : EuclideanSpace ℝ d) ↦
          ‖ouKoopmanFun A B (t : ℝ) g x - g x‖ ^ 2)
        (f := fun _ : EuclideanSpace ℝ d ↦ (0 : ℝ))
        (fun _ : EuclideanSpace ℝ d ↦ (2 * ‖g‖) ^ 2)
        (Eventually.of_forall fun t ↦
          (((hcont_slice (t : ℝ)).sub g.continuous).norm.pow 2).aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 : ‖ouKoopmanFun A B (t : ℝ) g x‖ ≤ ‖g‖ := by
            rw [ouKoopmanFun_def]
            exact (norm_integral_le_of_norm_le_const
              (ae_of_all _ fun y ↦ g.norm_coe_le_norm y)).trans_eq (by simp)
          have h2 : ‖ouKoopmanFun A B (t : ℝ) g x - g x‖ ≤ 2 * ‖g‖ := by
            calc ‖ouKoopmanFun A B (t : ℝ) g x - g x‖
                ≤ ‖ouKoopmanFun A B (t : ℝ) g x‖ + ‖g x‖ := norm_sub_le _ _
              _ ≤ ‖g‖ + ‖g‖ := add_le_add h1 (g.norm_coe_le_norm x)
              _ = 2 * ‖g‖ := by ring
          exact pow_le_pow_left₀ (norm_nonneg _) h2 2)
        (integrable_const _)
        (ae_of_all _ fun x ↦ by
          have hc : Continuous fun t : ℝ≥0 ↦ ‖F ((t : ℝ), x) - g x‖ ^ 2 :=
            ((hcont_time x).sub continuous_const).norm.pow 2
          have ht0 : Tendsto (fun t : ℝ≥0 ↦ ‖F ((t : ℝ), x) - g x‖ ^ 2)
              (𝓝 0) (𝓝 (‖F (((0 : ℝ≥0) : ℝ), x) - g x‖ ^ 2)) :=
            hc.tendsto 0
          have h0 : ‖F (((0 : ℝ≥0) : ℝ), x) - g x‖ ^ 2 = 0 := by
            simp [F]
          simpa [F, h0] using ht0)
      simpa using hdom
    have hev := hsq_tendsto.eventually (gt_mem_nhds (sq_pos_of_pos hε))
    filter_upwards [hev] with t ht_lt
    rw [dist_eq_norm]
    have hnorm_sq :
        ‖ouKoopmanCLM hA B (t : ℝ) (BoundedContinuousFunction.toLp 2 μ ℝ g) -
            BoundedContinuousFunction.toLp 2 μ ℝ g‖ ^ 2 =
          ∫ x, ‖ouKoopmanFun A B (t : ℝ) g x - g x‖ ^ 2 ∂μ := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      have hg_ae := BoundedContinuousFunction.coeFn_toLp (E := ℝ) (p := 2) μ ℝ g
      have hKg_ae :
          (ouKoopmanCLM hA B (t : ℝ) (BoundedContinuousFunction.toLp 2 μ ℝ g) :
            EuclideanSpace ℝ d → ℝ) =ᵐ[μ] ouKoopmanFun A B (t : ℝ) g :=
        (ouKoopmanCLM_coeFn_ae hA B t.coe_nonneg _).trans
          (ouKoopmanFun_congr_ae hA B t.coe_nonneg hg_ae)
      filter_upwards [Lp.coeFn_sub
        (ouKoopmanCLM hA B (t : ℝ) (BoundedContinuousFunction.toLp 2 μ ℝ g))
        (BoundedContinuousFunction.toLp 2 μ ℝ g), hKg_ae, hg_ae] with x hx_sub hxK hxg
      rw [hx_sub, Pi.sub_apply, hxK, hxg]
    have hlt :
        ‖ouKoopmanCLM hA B (t : ℝ) (BoundedContinuousFunction.toLp 2 μ ℝ g) -
            BoundedContinuousFunction.toLp 2 μ ℝ g‖ ^ 2 < ε ^ 2 := by
      rwa [hnorm_sq]
    nlinarith [norm_nonneg
      (ouKoopmanCLM hA B (t : ℝ) (BoundedContinuousFunction.toLp 2 μ ℝ g) -
        BoundedContinuousFunction.toLp 2 μ ℝ g), hε]
  -- Step 2: 3ε argument using density of BoundedContinuousFunction.toLp and uniform contraction.
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdense := BoundedContinuousFunction.toLp_denseRange (α := EuclideanSpace ℝ d) ℝ μ ℝ
    (p := 2) ENNReal.ofNat_ne_top
  rw [Metric.denseRange_iff] at hdense
  obtain ⟨g, hg_dist⟩ := hdense f (ε / 3) (by positivity)
  rw [dist_comm, dist_eq_norm] at hg_dist
  set gLp := BoundedContinuousFunction.toLp (p := 2) μ ℝ g
  have hg_tendsto := (Metric.tendsto_nhds.mp (h_bcf g)) (ε / 3) (by positivity)
  filter_upwards [hg_tendsto] with t ht_dist
  rw [dist_eq_norm] at ht_dist ⊢
  have hsplit : ouKoopmanCLM hA B (t : ℝ) f - f =
      ouKoopmanCLM hA B (t : ℝ) (f - gLp) + (ouKoopmanCLM hA B (t : ℝ) gLp - gLp) - (f - gLp) := by
    rw [map_sub]
    abel
  have hcontr : ‖ouKoopmanCLM hA B (t : ℝ) (f - gLp)‖ ≤ ‖f - gLp‖ :=
    norm_ouKoopmanCLM_apply_le hA B (t : ℝ) (f - gLp)
  have hnorm_fg : ‖f - gLp‖ < ε / 3 := by simpa [norm_sub_rev] using hg_dist
  calc ‖ouKoopmanCLM hA B (t : ℝ) f - f‖
      = ‖ouKoopmanCLM hA B (t : ℝ) (f - gLp) +
          (ouKoopmanCLM hA B (t : ℝ) gLp - gLp) - (f - gLp)‖ := by rw [hsplit]
    _ ≤ ‖ouKoopmanCLM hA B (t : ℝ) (f - gLp) + (ouKoopmanCLM hA B (t : ℝ) gLp - gLp)‖ +
          ‖f - gLp‖ := norm_sub_le _ _
    _ ≤ ‖ouKoopmanCLM hA B (t : ℝ) (f - gLp)‖ + ‖ouKoopmanCLM hA B (t : ℝ) gLp - gLp‖ +
          ‖f - gLp‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖f - gLp‖ + ‖ouKoopmanCLM hA B (t : ℝ) gLp - gLp‖ + ‖f - gLp‖ := by gcongr
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- **Strongly continuous contraction semigroup structure** (`ContractionSemigroup`) for the
Ornstein–Uhlenbeck Koopman operators $(K^t)_{t \ge 0}$ on $L^2(\mu)$. -/
@[expose] def ouKoopmanSemigroup {A : Matrix d d ℝ} (hA : A.IsHurwitzStable) (B : Matrix d m ℝ) :
    TauCeti.Semigroups.ContractionSemigroup (Lp ℝ 2 (ouStationaryMeasure A B)) where
  toFun t := ouKoopmanCLM hA B (t : ℝ)
  map_zero' := by simp
  map_add' s t := by
    rw [NNReal.coe_add]
    exact ouKoopmanCLM_add hA B s.coe_nonneg t.coe_nonneg
  continuousAt_zero' f := by
    simpa [ContinuousAt] using tendsto_ouKoopmanCLM_zero hA B f
  contracting t := norm_ouKoopmanCLM_le_one hA B (t : ℝ)

/-- Evaluation of `ouKoopmanSemigroup` at $t \in \mathbb{R}_{\ge 0}$. -/
@[simp, grind =]
theorem ouKoopmanSemigroup_apply {A : Matrix d d ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix d m ℝ) (t : ℝ≥0) :
    ouKoopmanSemigroup hA B t = ouKoopmanCLM hA B (t : ℝ) := rfl

/-- Strong continuity of each Koopman orbit $t \mapsto K^t f$ on $[0, \infty)$ in $L^2(\mu)$. -/
theorem continuousOn_ouKoopmanCLM_orbit {A : Matrix d d ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix d m ℝ) (f : Lp ℝ 2 (ouStationaryMeasure A B)) :
    ContinuousOn (fun t : ℝ ↦ ouKoopmanCLM hA B t f) (Set.Ici 0) := by
  refine ((ouKoopmanSemigroup hA B).toStronglyContinuousSemigroup.realOperator_continuousOn_Ici
    f).congr fun t ht ↦ ?_
  have ht0 : 0 ≤ t := ht
  symm
  change (ouKoopmanSemigroup hA B).toStronglyContinuousSemigroup.realOperator t f =
    ouKoopmanCLM hA B t f
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
    TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ouKoopmanSemigroup_apply, Real.coe_toNNReal t ht0]

end KoopmanSemigroup

/-! ### 4. Lyapunov Matrix-Inequality Existence and Scaling (Remark 2.2) -/

section LyapunovRemarks

variable {d m : Type*} [Fintype d] [DecidableEq d]

/-- **Lyapunov solvability on the positive-definite cone**: if $A$ is Hurwitz stable, then for
every symmetric positive-definite matrix $Q \in \mathbb{R}^{d \times d}$ there exists a unique
matrix $P \in \mathbb{R}^{d \times d}$ solving $A P + P A^\top = -Q$, and this solution $P$
is symmetric positive definite. -/
theorem existsUnique_posDef_lyapunov {A : Matrix d d ℝ} (hA : A.IsHurwitzStable)
    {Q : Matrix d d ℝ} (hQ : Q.PosDef) :
    ∃! P : Matrix d d ℝ, P.PosDef ∧ A * P + P * Aᵀ = -Q := by
  obtain ⟨G, hGG⟩ := hQ.exists_generalLinearGroup_mul_transpose_eq
  let P₀ := Matrix.infiniteControllabilityGramian A (G : Matrix d d ℝ)
  have hP₀_eq : A * P₀ + P₀ * Aᵀ = -Q := by
    simpa [P₀, hGG] using hA.mul_infiniteControllabilityGramian_add_mul_transpose (G : Matrix d d ℝ)
  have hctrl : A.IsControllable (G : Matrix d d ℝ) := by
    rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    have h0 := hv 0
    rw [pow_zero, Matrix.mul_one] at h0
    have hG_det : IsUnit (G : Matrix d d ℝ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp G.isUnit
    have hG_tr : IsUnit (G : Matrix d d ℝ)ᵀ.det := Matrix.isUnit_det_transpose _ hG_det
    exact Matrix.eq_zero_of_mulVec_eq_zero hG_tr.ne_zero h0
  have hP₀_pd : P₀.PosDef := hA.posDef_infiniteControllabilityGramian hctrl
  refine ⟨P₀, ⟨hP₀_pd, hP₀_eq⟩, fun P ⟨_, hP_eq⟩ ↦ ?_⟩
  exact hA.eq_of_mul_add_mul_transpose_eq (hP_eq.trans hP₀_eq.symm)

/-- **Explicit Gramian-square-root solutions**: when $A$ is Hurwitz stable and $(A, B)$ is
controllable, for every $\alpha > 0$ the matrix $C = \alpha \Sigma^{1/2}$ is symmetric positive
definite and satisfies $\frac{1}{2}(A C^2 + C^2 A^\top) \le B B^\top$. -/
theorem lyapunov_ineq_smul_sqrt_ouStationaryCov [Fintype m] {A : Matrix d d ℝ}
    {B : Matrix d m ℝ} (hA : A.IsHurwitzStable) (hctrl : A.IsControllable B)
    {α : ℝ} (hα : 0 < α) :
    (α • CFC.sqrt (ouStationaryCov A B)).PosDef ∧
      (1 / 2 : ℝ) •
        (A * (α • CFC.sqrt (ouStationaryCov A B)) ^ 2 +
          (α • CFC.sqrt (ouStationaryCov A B)) ^ 2 * Aᵀ) ≤ B * Bᵀ := by
  have hSig : (ouStationaryCov A B).PosDef := posDef_ouStationaryCov hA hctrl
  let S := CFC.sqrt (ouStationaryCov A B)
  have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (ouStationaryCov A B))
  have hSS : S * S = ouStationaryCov A B := CFC.sqrt_mul_sqrt_self _ hSig.posSemidef.nonneg
  have hS_unit : IsUnit S.det := by
    have hdet2 : S.det * S.det = (ouStationaryCov A B).det := by
      rw [← Matrix.det_mul, hSS]
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ by
      rw [h0, mul_zero] at hdet2
      exact hSig.det_pos.ne' hdet2.symm
  have hS_pd : S.PosDef :=
    hS_psd.posDef_iff_mulVec_injective.mpr fun u v huv ↦ by
      have h0 : S *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
      exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hS_unit.ne_zero h0)
  refine ⟨hS_pd.smul hα, ?_⟩
  have hC2 : (α • S) ^ 2 = (α ^ 2) • ouStationaryCov A B := by
    rw [sq, smul_mul_smul_comm, ← sq, hSS]
  have hgoal : (1 / 2 : ℝ) • (A * (α • S) ^ 2 + (α • S) ^ 2 * Aᵀ) ≤ B * Bᵀ := by
    rw [hC2, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, lyapunov_ouStationaryCov hA B,
      smul_neg, smul_neg, smul_smul, Matrix.le_iff, sub_neg_eq_add]
    have hcomb : B * Bᵀ + (1 / 2 * α ^ 2 : ℝ) • (B * Bᵀ) = (1 + α ^ 2 / 2 : ℝ) • (B * Bᵀ) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hcomb]
    have hBB : (B * Bᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose B
    exact hBB.smul (by positivity)
  exact hgoal

/-- Nonemptiness of the set of symmetric positive-definite matrices $C$ satisfying
$\frac{1}{2}(A C^2 + C^2 A^\top) \le B B^\top$ under Hurwitz stability and controllability. -/
theorem nonempty_posDef_lyapunov_ineq [Fintype m] {A : Matrix d d ℝ} {B : Matrix d m ℝ}
    (hA : A.IsHurwitzStable) (hctrl : A.IsControllable B) :
    ∃ C : Matrix d d ℝ, C.PosDef ∧ (1 / 2 : ℝ) • (A * C ^ 2 + C ^ 2 * Aᵀ) ≤ B * Bᵀ := by
  refine ⟨(1 : ℝ) • CFC.sqrt (ouStationaryCov A B), ?_⟩
  exact lyapunov_ineq_smul_sqrt_ouStationaryCov hA hctrl one_pos

/-- **Invertible-diffusion rescaling**: if $B \in \mathbb{R}^{d \times d}$ is invertible
(`IsUnit B`), then for any symmetric positive-definite matrix $C$ (and any matrix
$A \in \mathbb{R}^{d \times d}$, even without Hurwitz stability), there exists $\tau > 0$ such
that $C' = \tau • C$ satisfies $C'.\mathrm{PosDef}$ and
$\frac{1}{2}(A C'^2 + C'^2 A^\top) \le B B^\top$. -/
theorem exists_pos_smul_lyapunov_ineq_of_isUnit (A : Matrix d d ℝ) {B : Matrix d d ℝ}
    (hB : IsUnit B) {C : Matrix d d ℝ} (hC : C.PosDef) :
    ∃ τ : ℝ, 0 < τ ∧ (τ • C).PosDef ∧
      (1 / 2 : ℝ) • (A * (τ • C) ^ 2 + (τ • C) ^ 2 * Aᵀ) ≤ B * Bᵀ := by
  let M : Matrix d d ℝ := (1 / 2 : ℝ) • (A * C ^ 2 + C ^ 2 * Aᵀ)
  have hM_symm : M.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_pow]
    have hC_tr : Cᵀ = C := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian.eq
    rw [hC_tr, add_comm]
  -- Following the paper's compact-unit-sphere contradiction argument:
  by_contra hnot
  push Not at hnot
  have hseq : ∀ n : ℕ, ∃ x : EuclideanSpace ℝ d, ‖x‖ = 1 ∧
      (Bᵀ *ᵥ x.ofLp) ⬝ᵥ (Bᵀ *ᵥ x.ofLp) <
        ((1 / ((n : ℝ) + 1)) ^ 2) * (x.ofLp ⬝ᵥ M *ᵥ x.ofLp) := fun n ↦ by
    let τ : ℝ := 1 / ((n : ℝ) + 1)
    have hτ : 0 < τ := by positivity
    have hfail := hnot τ hτ (hC.smul hτ)
    have hscale : (1 / 2 : ℝ) • (A * (τ • C) ^ 2 + (τ • C) ^ 2 * Aᵀ) = (τ ^ 2) • M := by
      dsimp [M]
      rw [sq, smul_mul_smul_comm, sq, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
        smul_comm, ← sq C]
    rw [hscale, Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec] at hfail
    have hher : (B * Bᵀ - (τ ^ 2) • M).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul, hM_symm.eq]
    simp only [hher, true_and, not_forall, not_le, star_trivial] at hfail
    obtain ⟨v, hv_neg⟩ := hfail
    have hv_ne : v ≠ 0 := by
      rintro rfl
      simp at hv_neg
    let vE : EuclideanSpace ℝ d := WithLp.toLp 2 v
    have hvE_pos : 0 < ‖vE‖ := norm_pos_iff.mpr (by simpa [vE] using hv_ne)
    let x : EuclideanSpace ℝ d := ‖vE‖⁻¹ • vE
    have hx_norm : ‖x‖ = 1 := by simp [x, norm_smul, hvE_pos.ne']
    refine ⟨x, hx_norm, ?_⟩
    rw [Matrix.sub_mulVec, dotProduct_sub, sub_lt_zero, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul] at hv_neg
    have hx_ofLp : x.ofLp = ‖vE‖⁻¹ • v := rfl
    have hBB_quad : v ⬝ᵥ (B * Bᵀ) *ᵥ v = (Bᵀ *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    rw [hBB_quad] at hv_neg
    rw [hx_ofLp, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    have hpos2 : 0 < ‖vE‖⁻¹ * ‖vE‖⁻¹ := by positivity
    nlinarith
  choose x hx_norm hx_lt using hseq
  obtain ⟨x₀, hx₀_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ d) 1).isSeqCompact
      (fun n ↦ by simpa [Metric.mem_sphere] using hx_norm n)
  have hx₀_norm : ‖x₀‖ = 1 := by simpa [Metric.mem_sphere] using hx₀_mem
  have hofLp_lim : Tendsto (fun k ↦ (x (φ k)).ofLp) atTop (𝓝 x₀.ofLp) :=
    ((PiLp.continuous_ofLp 2 (fun _ : d ↦ ℝ)).tendsto x₀).comp hφ_lim
  have hLHS_lim : Tendsto (fun k ↦ (Bᵀ *ᵥ (x (φ k)).ofLp) ⬝ᵥ (Bᵀ *ᵥ (x (φ k)).ofLp))
      atTop (𝓝 ((Bᵀ *ᵥ x₀.ofLp) ⬝ᵥ (Bᵀ *ᵥ x₀.ofLp))) := by
    have hc : Continuous fun v : d → ℝ ↦ (Bᵀ *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ v) :=
      (continuous_const.matrix_mulVec continuous_id).dotProduct
        (continuous_const.matrix_mulVec continuous_id)
    exact (hc.tendsto x₀.ofLp).comp hofLp_lim
  have hinv_zero : Tendsto (fun k : ℕ ↦ (1 / ((φ k : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
    have hnat : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    have hdiv : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hnat
    simpa using hdiv.pow 2
  have hM_lim : Tendsto (fun k ↦ (x (φ k)).ofLp ⬝ᵥ M *ᵥ (x (φ k)).ofLp)
      atTop (𝓝 (x₀.ofLp ⬝ᵥ M *ᵥ x₀.ofLp)) := by
    have hc : Continuous fun v : d → ℝ ↦ v ⬝ᵥ M *ᵥ v :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    exact (hc.tendsto x₀.ofLp).comp hofLp_lim
  have hRHS_lim : Tendsto
      (fun k ↦ ((1 / ((φ k : ℝ) + 1)) ^ 2) * ((x (φ k)).ofLp ⬝ᵥ M *ᵥ (x (φ k)).ofLp))
      atTop (𝓝 0) := by
    simpa [zero_mul] using hinv_zero.mul hM_lim
  have hle_zero : (Bᵀ *ᵥ x₀.ofLp) ⬝ᵥ (Bᵀ *ᵥ x₀.ofLp) ≤ 0 :=
    le_of_tendsto_of_tendsto hLHS_lim hRHS_lim
      (Eventually.of_forall fun k ↦ (hx_lt (φ k)).le)
  have hnn : 0 ≤ (Bᵀ *ᵥ x₀.ofLp) ⬝ᵥ (Bᵀ *ᵥ x₀.ofLp) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hB_tr_zero : Bᵀ *ᵥ x₀.ofLp = 0 :=
    dotProduct_self_eq_zero.mp (le_antisymm hle_zero hnn)
  have hx₀_ofLp_zero : x₀.ofLp = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero
      (Matrix.isUnit_det_transpose _ ((Matrix.isUnit_iff_isUnit_det B).mp hB)).ne_zero hB_tr_zero
  have hx₀_zero : x₀ = 0 := by
    ext i
    exact congrFun hx₀_ofLp_zero i
  rw [hx₀_zero, norm_zero] at hx₀_norm
  norm_num at hx₀_norm

end LyapunovRemarks

end Papers.arxiv_2405_14429
