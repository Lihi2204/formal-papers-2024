module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bespalov, Dirk Praetorius, Thomas
   Round, Andrey Savinov, "Goal-Oriented Error Estimation and Adaptivity for Stochastic
   Collocation FEM", arXiv:2406.05028, https://arxiv.org/abs/2406.05028. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05028.ErrorEstimation
public import Papers.arxiv_2406_05028.GateauxGoal

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Linear Goal-Oriented Dual Formulations, Error Estimation, and Tensor Evaluation

Formalization of Sections 4.1 (`\label{sec:goascfem}`,
lines 803–942) and 4.3 (`\label{sec:approx:goal}`, lines 1182–1324) of Bespalov, Praetorius,
Round, and Savinov (`arXiv:2406.05028`, `goascfem_revised.tex`) under standard Lean axioms:

* Continuous and discrete samplewise and combined linear dual formulations
  (`\eqref{eq:dual:sampled}`, `\eqref{eq:weak:dual}`, `\eqref{eq:sample:fem:dual}`,
  `\eqref{eq:scfem:sol:dual}`), dual estimates `η_•`, `σ_•` (`\eqref{eq:dual:estimates}`),
  dual indicators `\eqref{eq:2level:local:indicator:dual}`, `\eqref{eq:2level:indicator:dual}`,
  `\eqref{eq:param:indicator:dual}`, dual reliability `\eqref{eq:error:estimate:dual}`, and
  cumulative indicator bounds `\eqref{eq:err:indicators:dual}`.
* Goal-oriented error splitting `\eqref{eq:goal:error:1}`, residual-corrected goal functional
  `\bar Q(u_•^{SC}, z_•^{SC})` (`\eqref{eq:goal:approx}`), and product error estimate
  `\eqref{eq:goal:error:estimate}` (`linearGoalError_le`).
* Exact identity `Q_Γ(u_•^{SC}) = F_Γ(z_•^{SC})` (`\eqref{eq:Q(u^SC)}`),
  `\bar Q(u_•^{SC}, z_•^{SC}) = 2 Q_Γ(u_•^{SC}) - B_Γ(u_•^{SC}, z_•^{SC})`
  (`\eqref{eq:goal:approx:simple}`), non-vanishing correction (`exists_correction_term_ne_zero`),
  expansion `\eqref{eq:goal:B-term}`, affine/quadratic tensor factorizations, same-grid and
  enriched-grid quadrature evaluation, and joint non-vacuity witness on `(0, 1)^2` with `M = 2`
  (`exists_nontrivial_linearGoalError_le`).

## Formalization notes

None for Sections 4.1 and 4.3.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_05028

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

local notation "Euc2" => EuclideanSpace ℝ (Fin 2)
local notation:max "H10(" D ")" => DirichletH10 D
local notation:max "H10Dual(" D ")" => StrongDual ℝ (DirichletH10 D)
local notation:max "CombV(" D ", " P ")" =>
  CombinedSpace D (paramMeasure (ParamEllipticProblem.π_m P))
local notation:max "SGrid(" p ", " hp ", " κ ", " Λ ")" => sparseGridOnCube p hp κ Λ
local notation:max "linGoal(" π ", " Q ")" => linearGoalFunctional π Q

/-! ### 1. Linear Dual Formulations and Discrete SC-FEM Dual Solutions -/

namespace ParamEllipticProblem

section LinearDualSolutions

variable {D : Opens Euc2} [Fact (Bornology.IsBounded (D : Set Euc2))] {M : ℕ}
  (P : ParamEllipticProblem D M)

private abbrev dualProblem (Q : H10Dual(D)) : ParamEllipticProblem D M := { P with F := Q }

section SamplewiseDual

variable (ybar : ParamDomain M) (hybar : P.IsSampleAdmissible ybar) (Q : H10Dual(D))

/-- Samplewise continuous linear dual solution `z_{\bar{y}} \in H^1_0(D)`. -/
def samplewiseLinearDual : H10(D) := P.samplewiseNonlinearDual ybar hybar (fun _ ↦ Q) 0
theorem samplewiseLinearDual_def : P.samplewiseLinearDual ybar hybar Q =
    P.samplewiseNonlinearDual ybar hybar (fun _ ↦ Q) 0 := by rfl
/-- Variational identity `B_{\bar{y}}(v, z_{\bar{y}}) = Q(v)` for `samplewiseLinearDual`. -/
theorem samplewiseBilin_samplewiseLinearDual_eq (v : H10(D)) :
    P.samplewiseBilin ybar hybar v (P.samplewiseLinearDual ybar hybar Q) = Q v :=
  P.samplewiseBilin_samplewiseNonlinearDual_eq ybar hybar (fun _ ↦ Q) 0 v
/-- Uniqueness of the samplewise linear dual solution. -/
theorem eq_samplewiseLinearDual {z : H10(D)}
    (hz : ∀ v : H10(D), P.samplewiseBilin ybar hybar v z = Q v) :
    z = P.samplewiseLinearDual ybar hybar Q :=
  P.eq_samplewiseNonlinearDual ybar hybar (fun _ ↦ Q) 0 hz
/-- Existence and uniqueness of the samplewise linear dual solution. -/
theorem existsUnique_samplewiseLinearDual :
    ∃! z : H10(D), ∀ v : H10(D), P.samplewiseBilin ybar hybar v z = Q v :=
  P.existsUnique_samplewiseNonlinearDual ybar hybar (fun _ ↦ Q) 0
/-- Uniform stability bound `‖z_{\bar{y}}‖ ≤ ‖Q‖ / a_{\min}`. -/
theorem norm_samplewiseLinearDual_le : ‖P.samplewiseLinearDual ybar hybar Q‖ ≤ ‖Q‖ / P.aMin := by
  set z := P.samplewiseLinearDual ybar hybar Q
  rcases eq_or_lt_of_le (norm_nonneg z) with hz | hz
  · rw [← hz]; exact div_nonneg (norm_nonneg Q) P.aMin_pos.le
  · have hq : Q z ≤ ‖Q‖ * ‖z‖ := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ Q.le_opNorm z)
    have hcoer := P.mul_norm_sq_le_samplewiseBilin_self ybar hybar z
    rw [P.samplewiseBilin_samplewiseLinearDual_eq ybar hybar Q z] at hcoer
    rw [le_div_iff₀ P.aMin_pos, mul_comm]; exact le_of_mul_le_mul_right (by nlinarith) hz

end SamplewiseDual

section CombinedDual

variable (Q : H10Dual(D))

/-- Bochner `L^p_\pi(\Gamma; H^1_0(D))` representation of the samplewise linear dual solution. -/
def samplewiseLinearDualLp (p : ℝ≥0∞) : MeasureTheory.Lp H10(D) p (paramMeasure P.π_m) :=
  (P.dualProblem Q).samplewiseSolutionLp p
theorem samplewiseLinearDualLp_def (p : ℝ≥0∞) : P.samplewiseLinearDualLp Q p =
    ({ P with F := Q } : ParamEllipticProblem D M).samplewiseSolutionLp p := by rfl
/-- Almost-everywhere identification of `samplewiseLinearDualLp` with `samplewiseLinearDual`. -/
theorem samplewiseLinearDualLp_ae_eq (p : ℝ≥0∞) :
    ∀ᵐ y ∂paramMeasure P.π_m, ∀ (hy : P.IsSampleAdmissible y),
      P.samplewiseLinearDualLp Q p y = P.samplewiseLinearDual y hy Q := by
  filter_upwards [(P.dualProblem Q).samplewiseSolutionLp_ae_eq p,
    (P.dualProblem Q).ae_isSampleAdmissible] with y hy_lp hy' hy
  rw [samplewiseLinearDualLp_def, hy_lp hy']
  refine P.eq_samplewiseLinearDual y hy Q fun v ↦ ?_
  rw [P.samplewiseBilin_apply, ← (P.dualProblem Q).samplewiseBilin_apply y hy',
    (P.dualProblem Q).samplewiseBilin_symm, (P.dualProblem Q).samplewiseBilin_samplewiseSolution_eq]
/-- Uniform `L^p_\pi` stability bound `‖samplewiseLinearDualLp P Q p‖ ≤ ‖Q‖ / a_{\min}`. -/
theorem norm_samplewiseLinearDualLp_le (p : ℝ≥0∞) : ‖P.samplewiseLinearDualLp Q p‖ ≤ ‖Q‖ / P.aMin :=
  (P.dualProblem Q).norm_samplewiseSolutionLp_le p
/-- Combined spatial-parametric linear dual solution `z \in V` solving `ℬ(v, z) = 𝒬(v)`. -/
def combinedLinearDual : CombV(D, P) :=
  P.combinedNonlinearDual (fun _ ↦ linGoal(paramMeasure P.π_m, Q))
theorem combinedLinearDual_def : P.combinedLinearDual Q =
    P.combinedNonlinearDual (fun _ ↦ linGoal(paramMeasure P.π_m, Q)) := by rfl
/-- Variational identity `ℬ(v, z) = 𝒬(v)` characterizing `combinedLinearDual`. -/
@[simp] theorem combinedBilin_combinedLinearDual_eq (v : CombV(D, P)) :
    P.combinedBilin v (P.combinedLinearDual Q) = linGoal(paramMeasure P.π_m, Q) v :=
  P.combinedBilin_combinedNonlinearDual_eq (fun _ ↦ linGoal(paramMeasure P.π_m, Q)) v
/-- Uniqueness of the combined spatial-parametric linear dual solution. -/
theorem eq_combinedLinearDual {z : CombV(D, P)}
    (hz : ∀ v : CombV(D, P), P.combinedBilin v z = linGoal(paramMeasure P.π_m, Q) v) :
    z = P.combinedLinearDual Q :=
  P.eq_combinedNonlinearDual (fun _ ↦ linGoal(paramMeasure P.π_m, Q)) hz
/-- Existence and uniqueness of the combined spatial-parametric linear dual solution. -/
theorem existsUnique_combinedLinearDual : ∃! z : CombV(D, P),
    ∀ v : CombV(D, P), P.combinedBilin v z = linGoal(paramMeasure P.π_m, Q) v :=
  P.existsUnique_combinedNonlinearDual (fun _ ↦ linGoal(paramMeasure P.π_m, Q))
private lemma combinedLinearDual_eq_combinedSolution_dualProblem :
    P.combinedLinearDual Q = (P.dualProblem Q).combinedSolution := by
  refine (P.eq_combinedLinearDual Q fun v ↦ ?_).symm
  rw [P.combinedBilin_apply_eq_integral, ← (P.dualProblem Q).combinedBilin_apply_eq_integral,
    (P.dualProblem Q).combinedBilin_symm, (P.dualProblem Q).combinedBilin_combinedSolution_eq,
    (P.dualProblem Q).combinedRHS_apply, linearGoalFunctional_apply, goalFunctional_def]
/-- Stability bound `‖combinedLinearDual P Q‖ ≤ ‖Q‖ / a_{\min}`. -/
theorem norm_combinedLinearDual_le : ‖P.combinedLinearDual Q‖ ≤ ‖Q‖ / P.aMin :=
  (P.combinedLinearDual_eq_combinedSolution_dualProblem Q).symm ▸
    (P.dualProblem Q).norm_combinedSolution_le
/-- Identification of `combinedLinearDual P Q` with `samplewiseLinearDualLp P Q 2`. -/
theorem combinedLinearDual_eq_samplewiseLinearDualLp :
    P.combinedLinearDual Q = P.samplewiseLinearDualLp Q 2 :=
  (P.combinedLinearDual_eq_combinedSolution_dualProblem Q).trans
    ((P.dualProblem Q).combinedSolution_eq_samplewiseSolutionLp)

end CombinedDual

section SamplewiseGalerkinDual

variable (T_b : SimplicialMesh2D D) (ybar : ParamDomain M) (hybar : P.IsSampleAdmissible ybar)
  (Q : H10Dual(D))

/-- Samplewise discrete Galerkin dual approximation `z_{\bullet\bar{y}} \in X_\bullet`. -/
def samplewiseLinearGalerkin : feSpace T_b := P.samplewiseGalerkinOf T_b ybar hybar Q
theorem samplewiseLinearGalerkin_def : P.samplewiseLinearGalerkin T_b ybar hybar Q =
    P.samplewiseGalerkinOf T_b ybar hybar Q := by rfl
/-- Discrete variational identity `B_{\bar{y}}(v, z_{\bullet\bar{y}}) = Q(v)` on `X_\bullet`. -/
theorem samplewiseBilin_samplewiseLinearGalerkin_eq {v : H10(D)} (hv : v ∈ feSpace T_b) :
    P.samplewiseBilin ybar hybar v (P.samplewiseLinearGalerkin T_b ybar hybar Q) = Q v :=
  P.samplewiseBilin_eq_samplewiseGalerkinOf_dual T_b ybar hybar Q hv
/-- Uniqueness of the samplewise discrete linear dual Galerkin solution. -/
theorem eq_samplewiseLinearGalerkin {z : feSpace T_b}
    (hz : ∀ v ∈ feSpace T_b, P.samplewiseBilin ybar hybar v z = Q v) :
    z = P.samplewiseLinearGalerkin T_b ybar hybar Q :=
  P.eq_samplewiseGalerkinOf_dual T_b ybar hybar Q hz
/-- Enhanced samplewise discrete Galerkin dual approximation `\widehat{z}_{\bullet\bar{y}}`. -/
def enhancedSamplewiseLinearGalerkin : feSpace (uniformRefine T_b) :=
  P.enhancedSamplewiseGalerkinOf T_b ybar hybar Q
theorem enhancedSamplewiseLinearGalerkin_def : P.enhancedSamplewiseLinearGalerkin T_b ybar hybar Q =
    P.enhancedSamplewiseGalerkinOf T_b ybar hybar Q := by rfl

end SamplewiseGalerkinDual

section DualSCSolutions

variable (T_b : SimplicialMesh2D D) (p : Fin M → ℕ → ℝ)
  (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))

section BaseDualSC

variable (hadm : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ), P.IsSampleAdmissible ybar) (Q : H10Dual(D))

/-- Continuous dual SC-FEM approximation `z_\bullet^{SC} \in C(\Gamma, H^1_0(D))`. -/
def dualSCSolutionCont : C(ParamDomain M, H10(D)) := P.scSolutionContOf T_b p hp_mem κ Λ hadm Q
theorem dualSCSolutionCont_def : P.dualSCSolutionCont T_b p hp_mem κ Λ hadm Q =
    P.scSolutionContOf T_b p hp_mem κ Λ hadm Q := by rfl
/-- Bochner `L^2_\pi(\Gamma; H^1_0(D))` dual SC-FEM approximation `z_\bullet^{SC}`. -/
def dualSCSolution : CombV(D, P) := P.scSolutionOf T_b p hp_mem κ Λ hadm Q
theorem dualSCSolution_def : P.dualSCSolution T_b p hp_mem κ Λ hadm Q =
    P.scSolutionOf T_b p hp_mem κ Λ hadm Q := by rfl
/-- Almost-everywhere agreement of `dualSCSolution` with `dualSCSolutionCont`. -/
theorem dualSCSolution_ae_eq :
    (P.dualSCSolution T_b p hp_mem κ Λ hadm Q : ParamDomain M → H10(D)) =ᵐ[paramMeasure P.π_m]
      P.dualSCSolutionCont T_b p hp_mem κ Λ hadm Q :=
  P.scSolutionOf_ae_eq T_b p hp_mem κ Λ hadm Q

end BaseDualSC

/-- Nodal evaluation `z_\bullet^{SC}(\cdot, \bar{y}) = z_{\bullet\bar{y}}` at collocation points. -/
theorem dualSCSolutionCont_eval_node (hp_inj : ∀ m, Function.Injective (p m))
    (hadm : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ), P.IsSampleAdmissible ybar) (Q : H10Dual(D))
    {ybar : ParamDomain M} (hybar : ybar ∈ SGrid(p, hp_mem, κ, Λ)) :
    P.dualSCSolutionCont T_b p hp_mem κ Λ hadm Q ybar =
      (P.samplewiseLinearGalerkin T_b ybar (hadm ybar hybar) Q : H10(D)) :=
  P.scSolutionContOf_eval_node T_b p hp_mem κ Λ hp_inj hadm Q hybar

section EnhancedDualSC

variable (hadm_hat : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ ∪ reducedMargin Λ), P.IsSampleAdmissible ybar)
  (Q : H10Dual(D))

/-- Continuous enriched dual SC-FEM approximation `\widehat{z}_\bullet^{SC}`. -/
def enhancedDualSCSolutionCont : C(ParamDomain M, H10(D)) :=
  P.enhancedSCSolutionContOf T_b p hp_mem κ Λ hadm_hat Q
theorem enhancedDualSCSolutionCont_def : P.enhancedDualSCSolutionCont T_b p hp_mem κ Λ hadm_hat Q =
    P.enhancedSCSolutionContOf T_b p hp_mem κ Λ hadm_hat Q := by rfl
/-- Bochner `L^2_\pi(\Gamma; H^1_0(D))` enriched dual SC-FEM approximation. -/
def enhancedDualSCSolution : CombV(D, P) := P.enhancedSCSolutionOf T_b p hp_mem κ Λ hadm_hat Q
theorem enhancedDualSCSolution_def : P.enhancedDualSCSolution T_b p hp_mem κ Λ hadm_hat Q =
    P.enhancedSCSolutionOf T_b p hp_mem κ Λ hadm_hat Q := by rfl

end EnhancedDualSC

end DualSCSolutions

end LinearDualSolutions

/-! ### 2. Dual Error Estimates, Local Indicators, and Reliability Bounds -/

section DualEstimatesAndIndicators

variable {D : Opens Euc2} [Fact (Bornology.IsBounded (D : Set Euc2))] {M : ℕ}
  (P : ParamEllipticProblem D M) (T_b : SimplicialMesh2D D)

section SamplewiseDualIndicators

variable (ybar : ParamDomain M) (hybar : P.IsSampleAdmissible ybar) (Q : H10Dual(D))

/-- Local dual two-level spatial error indicator `\eta_{\bullet\bar{y}}(\xi)`. -/
def localDualSpatialIndicator (ξ : newInteriorVertices T_b) : ℝ :=
  P.localSpatialIndicatorOf T_b ybar hybar Q (P.samplewiseLinearGalerkin T_b ybar hybar Q) ξ
theorem localDualSpatialIndicator_def (ξ : newInteriorVertices T_b) :
    P.localDualSpatialIndicator T_b ybar hybar Q ξ = P.localSpatialIndicatorOf T_b ybar hybar Q
      (P.samplewiseLinearGalerkin T_b ybar hybar Q) ξ := by rfl
/-- Dual-residual formula for `localDualSpatialIndicator`. -/
theorem localDualSpatialIndicator_eq (ξ : newInteriorVertices T_b) :
    P.localDualSpatialIndicator T_b ybar hybar Q ξ =
      |Q (fineMidpointHat T_b ξ) - P.samplewiseBilin ybar hybar (fineMidpointHat T_b ξ)
        (P.samplewiseLinearGalerkin T_b ybar hybar Q)| / ‖fineMidpointHat T_b ξ‖ :=
  P.localSpatialIndicatorOf_eq_dual T_b ybar hybar Q _ ξ
/-- Nonnegativity of `localDualSpatialIndicator`. -/
theorem localDualSpatialIndicator_nonneg (ξ : newInteriorVertices T_b) :
    0 ≤ P.localDualSpatialIndicator T_b ybar hybar Q ξ :=
  P.localSpatialIndicatorOf_nonneg T_b ybar hybar Q _ ξ
/-- Samplewise dual two-level spatial error indicator `\eta_{\bullet\bar{y}}`. -/
def samplewiseDualSpatialIndicator : ℝ :=
  P.spatialIndicatorOf T_b ybar hybar Q (P.samplewiseLinearGalerkin T_b ybar hybar Q)
theorem samplewiseDualSpatialIndicator_def : P.samplewiseDualSpatialIndicator T_b ybar hybar Q =
    P.spatialIndicatorOf T_b ybar hybar Q (P.samplewiseLinearGalerkin T_b ybar hybar Q) := by rfl
/-- Nonnegativity of `samplewiseDualSpatialIndicator`. -/
theorem samplewiseDualSpatialIndicator_nonneg :
    0 ≤ P.samplewiseDualSpatialIndicator T_b ybar hybar Q :=
  P.spatialIndicatorOf_nonneg T_b ybar hybar Q _
/-- Squared sum identity `\eta_{\bullet\bar{y}}^2 = \sum_{\xi} \eta_{\bullet\bar{y}}(\xi)^2`. -/
theorem samplewiseDualSpatialIndicator_sq :
    (P.samplewiseDualSpatialIndicator T_b ybar hybar Q) ^ 2 =
      ∑ ξ : newInteriorVertices T_b, (P.localDualSpatialIndicator T_b ybar hybar Q ξ) ^ 2 :=
  P.spatialIndicatorOf_sq T_b ybar hybar Q _

end SamplewiseDualIndicators

variable (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
  (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))

section BaseDualEstimates

variable (hadm : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ), P.IsSampleAdmissible ybar) (Q : H10Dual(D))

/-- Dual spatial error estimate `\eta_\bullet := \mu_\bullet[z]`. -/
def dualSpatialEstimate : ℝ := P.spatialEstimateOf T_b p hp_mem κ Λ hadm Q
theorem dualSpatialEstimate_def : P.dualSpatialEstimate T_b p hp_mem κ Λ hadm Q =
    P.spatialEstimateOf T_b p hp_mem κ Λ hadm Q := by rfl
/-- Nonnegativity of `dualSpatialEstimate`. -/
theorem dualSpatialEstimate_nonneg : 0 ≤ P.dualSpatialEstimate T_b p hp_mem κ Λ hadm Q :=
  P.spatialEstimateOf_nonneg T_b p hp_mem κ Λ hadm Q
/-- Cumulative dual spatial error indicator `\bar{\eta}_\bullet`. -/
def cumulDualSpatialIndicator : ℝ := P.cumulSpatialIndicatorOf T_b p hp_mem κ Λ hadm Q
theorem cumulDualSpatialIndicator_def : P.cumulDualSpatialIndicator T_b p hp_mem κ Λ hadm Q =
    P.cumulSpatialIndicatorOf T_b p hp_mem κ Λ hadm Q := by rfl
/-- Nonnegativity of `cumulDualSpatialIndicator`. -/
theorem cumulDualSpatialIndicator_nonneg :
    0 ≤ P.cumulDualSpatialIndicator T_b p hp_mem κ Λ hadm Q :=
  P.cumulSpatialIndicatorOf_nonneg T_b p hp_mem κ Λ hadm Q
/-- Explicit sum formula for `\bar{\eta}_\bullet`. -/
theorem cumulDualSpatialIndicator_eq_sum :
    P.cumulDualSpatialIndicator T_b p hp_mem κ Λ hadm Q =
      ∑ ybar ∈ SGrid(p, hp_mem, κ, Λ).attach,
        P.samplewiseDualSpatialIndicator T_b ybar.1 (hadm ybar.1 ybar.2) Q *
          ‖lagrangeBasisLp (paramMeasure P.π_m) p κ Λ ybar.1‖ := by
  rw [cumulDualSpatialIndicator_def, cumulSpatialIndicatorOf_def, cumulSpatialIndicatorOfFn_def,
    ← Finset.sum_attach SGrid(p, hp_mem, κ, Λ)]
  exact Finset.sum_congr rfl fun ybar _ ↦ by
    simp only [ybar.2, ↓reduceDIte, samplewiseDualSpatialIndicator_def,
      samplewiseLinearGalerkin_def]
/-- Cumulative dual spatial indicator bound `\eta_\bullet \lesssim \bar{\eta}_\bullet`. -/
theorem dualSpatialEstimate_le_cumulDualSpatialIndicator :
    P.dualSpatialEstimate T_b p hp_mem κ Λ hadm Q ≤
      (twoLevelMeshConst T_b / P.aMin) * P.cumulDualSpatialIndicator T_b p hp_mem κ Λ hadm Q :=
  P.spatialEstimateOf_le_cumulSpatialIndicatorOf T_b p hp_mem κ Λ hadm Q

end BaseDualEstimates

section EnhancedDualEstimates

variable (hadm_hat : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ ∪ reducedMargin Λ), P.IsSampleAdmissible ybar)
  (Q : H10Dual(D))

/-- Dual parametric error estimate `\sigma_\bullet := \tau_\bullet[z]`. -/
def dualParamEstimate : ℝ := P.paramEstimateOf T_b p hp_mem κ Λ hadm_hat Q
theorem dualParamEstimate_def : P.dualParamEstimate T_b p hp_mem κ Λ hadm_hat Q =
    P.paramEstimateOf T_b p hp_mem κ Λ hadm_hat Q := by rfl
/-- Nonnegativity of `dualParamEstimate`. -/
theorem dualParamEstimate_nonneg : 0 ≤ P.dualParamEstimate T_b p hp_mem κ Λ hadm_hat Q :=
  P.paramEstimateOf_nonneg T_b p hp_mem κ Λ hadm_hat Q
/-- Dual parametric error indicator `\widetilde{\sigma}_{\bullet\nu}`. -/
def dualParamIndicator (ν : Fin M → ℕ) : ℝ := P.paramIndicatorOf T_b p hp_mem κ Λ hadm_hat Q ν
theorem dualParamIndicator_def (ν : Fin M → ℕ) :
    P.dualParamIndicator T_b p hp_mem κ Λ hadm_hat Q ν =
      P.paramIndicatorOf T_b p hp_mem κ Λ hadm_hat Q ν := by rfl
/-- Nonnegativity of `dualParamIndicator`. -/
theorem dualParamIndicator_nonneg (ν : Fin M → ℕ) :
    0 ≤ P.dualParamIndicator T_b p hp_mem κ Λ hadm_hat Q ν :=
  P.paramIndicatorOf_nonneg T_b p hp_mem κ Λ hadm_hat Q ν
/-- Cumulative dual parametric error indicator `\bar{\sigma}_\bullet`. -/
def cumulDualParamIndicator : ℝ := P.cumulParamIndicatorOf T_b p hp_mem κ Λ hadm_hat Q
theorem cumulDualParamIndicator_def : P.cumulDualParamIndicator T_b p hp_mem κ Λ hadm_hat Q =
    P.cumulParamIndicatorOf T_b p hp_mem κ Λ hadm_hat Q := by rfl
/-- Nonnegativity of `cumulDualParamIndicator`. -/
theorem cumulDualParamIndicator_nonneg :
    0 ≤ P.cumulDualParamIndicator T_b p hp_mem κ Λ hadm_hat Q :=
  P.cumulParamIndicatorOf_nonneg T_b p hp_mem κ Λ hadm_hat Q
/-- Explicit sum formula `\bar{\sigma}_\bullet = \sum_{\nu} \widetilde{\sigma}_{\bullet\nu}`. -/
theorem cumulDualParamIndicator_eq_sum :
    P.cumulDualParamIndicator T_b p hp_mem κ Λ hadm_hat Q =
      ∑ ν ∈ reducedMargin Λ, P.dualParamIndicator T_b p hp_mem κ Λ hadm_hat Q ν := by
  rw [cumulDualParamIndicator_def, cumulParamIndicatorOf_def, cumulParamIndicatorOfFn_def]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [dualParamIndicator_def, paramIndicatorOf_def]
/-- Cumulative dual parametric indicator bound `\sigma_\bullet \le \bar{\sigma}_\bullet`. -/
theorem dualParamEstimate_le_cumulDualParamIndicator :
    P.dualParamEstimate T_b p hp_mem κ Λ hadm_hat Q ≤
      P.cumulDualParamIndicator T_b p hp_mem κ Λ hadm_hat Q :=
  P.paramEstimateOf_le_cumulParamIndicatorOf T_b p hp_mem κ Λ hadm_hat Q

end EnhancedDualEstimates

/-- Dual reliability bound
`\|z - z_\bullet^{SC}\| \le (1 - q_{\rm sat, z})^{-1} (\eta_\bullet + \sigma_\bullet)`. -/
theorem norm_combinedLinearDual_sub_dualSCSolution_le (hp_inj : ∀ m, Function.Injective (p m))
    (hadm_hat : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ ∪ reducedMargin Λ), P.IsSampleAdmissible ybar)
    (Q : H10Dual(D)) {qSat_z : ℝ}
    (hsat_z : SatisfiesSaturation (P.combinedLinearDual Q)
      (P.dualSCSolution T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) Q)
      (P.enhancedDualSCSolution T_b p hp_mem κ Λ hadm_hat Q) qSat_z) :
    ‖P.combinedLinearDual Q -
        P.dualSCSolution T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) Q‖ ≤
      (1 - qSat_z)⁻¹ *
        (P.dualSpatialEstimate T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) Q +
          P.dualParamEstimate T_b p hp_mem κ Λ hadm_hat Q) :=
  P.norm_sub_scSolutionOf_le T_b p hp_mem κ Λ hp_inj hadm_hat Q hsat_z

end DualEstimatesAndIndicators

end ParamEllipticProblem

/-! ### 3. Error Splitting, Corrected Goal, and Linear Goal Error Estimate -/

/-- Constant `a_{\max} / ((1 - q_{\rm sat, u})(1 - q_{\rm sat, z}))` in the linear error bound. -/
def linearGoalErrorConst (aMax qSat_u qSat_z : ℝ) : ℝ := aMax / ((1 - qSat_u) * (1 - qSat_z))
theorem linearGoalErrorConst_def (aMax qSat_u qSat_z : ℝ) :
    linearGoalErrorConst aMax qSat_u qSat_z = aMax / ((1 - qSat_u) * (1 - qSat_z)) := by rfl
/-- Nonnegativity of `linearGoalErrorConst` when `0 ≤ aMax` and `qSat_u, qSat_z < 1`. -/
theorem linearGoalErrorConst_nonneg {aMax qSat_u qSat_z : ℝ} (ha : 0 ≤ aMax)
    (hu : qSat_u < 1) (hz : qSat_z < 1) : 0 ≤ linearGoalErrorConst aMax qSat_u qSat_z :=
  div_nonneg ha (mul_nonneg (sub_pos.mpr hu).le (sub_pos.mpr hz).le)

namespace ParamEllipticProblem

section LinearGoalErrorEstimate

variable {D : Opens Euc2} [Fact (Bornology.IsBounded (D : Set Euc2))] {M : ℕ}
  (P : ParamEllipticProblem D M)

/-- Computable form `ℬ(u - u_{\rm sc}, z_{\rm sc}) = ℱ(z_{\rm sc}) - ℬ(u_{\rm sc}, z_{\rm sc})`. -/
theorem combinedBilin_combinedSolution_sub_eq (u_sc z_sc : CombV(D, P)) :
    P.combinedBilin (P.combinedSolution - u_sc) z_sc =
      P.combinedRHS z_sc - P.combinedBilin u_sc z_sc := by
  rw [map_sub, sub_apply, P.combinedBilin_combinedSolution_eq]

section PointwiseGoalError

variable (Q : H10Dual(D)) (u_sc z_sc : CombV(D, P))

/-- Exact duality error splitting `𝒬(u) - 𝒬(u_{\rm sc})`. -/
theorem linearGoal_sub_eq :
    linGoal(paramMeasure P.π_m, Q) P.combinedSolution - linGoal(paramMeasure P.π_m, Q) u_sc =
      P.combinedBilin (P.combinedSolution - u_sc) (P.combinedLinearDual Q - z_sc) +
        P.combinedBilin (P.combinedSolution - u_sc) z_sc := by
  rw [← map_sub, ← P.combinedBilin_combinedLinearDual_eq Q (P.combinedSolution - u_sc),
    ← map_add, sub_add_cancel]
/-- Residual-corrected linear goal approximation `\bar{𝒬}(u_{\rm sc}, z_{\rm sc})`. -/
def correctedLinearGoal : ℝ := P.correctedGoal (linGoal(paramMeasure P.π_m, Q)) u_sc z_sc
theorem correctedLinearGoal_def : P.correctedLinearGoal Q u_sc z_sc =
    linGoal(paramMeasure P.π_m, Q) u_sc + P.combinedRHS z_sc - P.combinedBilin u_sc z_sc :=
  P.correctedGoal_def (linGoal(paramMeasure P.π_m, Q)) u_sc z_sc
/-- Primal-residual form of `\bar{𝒬}(u_{\rm sc}, z_{\rm sc})`. -/
theorem correctedLinearGoal_eq_add_combinedBilin_sub : P.correctedLinearGoal Q u_sc z_sc =
    linGoal(paramMeasure P.π_m, Q) u_sc + P.combinedBilin (P.combinedSolution - u_sc) z_sc :=
  P.correctedGoal_eq_add_combinedBilin_sub _ u_sc z_sc
/-- Exact bilinear error identity
`𝒬(u) - \bar{𝒬}(u_{\rm sc}, z_{\rm sc}) = ℬ(u - u_{\rm sc}, z - z_{\rm sc})`. -/
theorem linearGoal_sub_correctedLinearGoal_eq :
    linGoal(paramMeasure P.π_m, Q) P.combinedSolution - P.correctedLinearGoal Q u_sc z_sc =
      P.combinedBilin (P.combinedSolution - u_sc) (P.combinedLinearDual Q - z_sc) := by
  rw [P.correctedLinearGoal_eq_add_combinedBilin_sub Q u_sc z_sc, ← sub_sub,
    P.linearGoal_sub_eq Q u_sc z_sc, add_sub_cancel_right]
/-- Energy-norm product error bound for `\bar{𝒬}(u_{\rm sc}, z_{\rm sc})`. -/
theorem abs_linearGoal_sub_correctedLinearGoal_le :
    |linGoal(paramMeasure P.π_m, Q) P.combinedSolution - P.correctedLinearGoal Q u_sc z_sc| ≤
      P.energyNorm (P.combinedSolution - u_sc) * P.energyNorm (P.combinedLinearDual Q - z_sc) :=
  P.abs_sub_correctedGoal_strongDual_le (linGoal(paramMeasure P.π_m, Q)) u_sc z_sc
/-- Bochner `L^2_\pi` product bound for `\bar{𝒬}(u_{\rm sc}, z_{\rm sc})`. -/
theorem abs_linearGoal_sub_correctedLinearGoal_le_aMax_mul_norm :
    |linGoal(paramMeasure P.π_m, Q) P.combinedSolution - P.correctedLinearGoal Q u_sc z_sc| ≤
      P.aMax * ‖P.combinedSolution - u_sc‖ * ‖P.combinedLinearDual Q - z_sc‖ := by
  refine (P.abs_linearGoal_sub_correctedLinearGoal_le Q u_sc z_sc).trans ?_
  refine (mul_le_mul (P.energyNorm_le_sqrt_aMax_mul_norm _) (P.energyNorm_le_sqrt_aMax_mul_norm _)
    (P.energyNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).trans_eq ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (P.aMin_pos.le.trans P.aMin_le_aMax), mul_assoc]

end PointwiseGoalError

section SaturatedGoalBounds

variable (T_b : SimplicialMesh2D D) (p : Fin M → ℕ → ℝ)
  (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))
  (hadm_hat : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ ∪ reducedMargin Λ), P.IsSampleAdmissible ybar)
  (Q : H10Dual(D))

/-- **Goal-Oriented A Posteriori Error Estimate for Linear Goal Functionals**: under primal and
dual saturation assumptions with constants `qSat_u, qSat_z < 1`, the residual-corrected goal
error is bounded by `linearGoalErrorConst P.aMax qSat_u qSat_z * (\mu_\bullet + \tau_\bullet) *
(\eta_\bullet + \sigma_\bullet)`. -/
theorem linearGoalError_le (hp_inj : ∀ m, Function.Injective (p m)) {qSat_u qSat_z : ℝ}
    (hsat_u : SatisfiesSaturation P.combinedSolution
      (P.scSolution T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat))
      (P.enhancedSCSolution T_b p hp_mem κ Λ hadm_hat) qSat_u)
    (hsat_z : SatisfiesSaturation (P.combinedLinearDual Q)
      (P.dualSCSolution T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) Q)
      (P.enhancedDualSCSolution T_b p hp_mem κ Λ hadm_hat Q) qSat_z) :
    |linGoal(paramMeasure P.π_m, Q) P.combinedSolution - P.correctedLinearGoal Q
        (P.scSolution T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat))
        (P.dualSCSolution T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) Q)| ≤
      linearGoalErrorConst P.aMax qSat_u qSat_z *
        (P.spatialEstimate T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) +
          P.paramEstimate T_b p hp_mem κ Λ hadm_hat) *
        (P.dualSpatialEstimate T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) Q +
          P.dualParamEstimate T_b p hp_mem κ Λ hadm_hat Q) := by
  have hu := P.norm_sub_scSolution_le T_b p hp_mem κ Λ hp_inj hadm_hat hsat_u
  have hz := P.norm_combinedLinearDual_sub_dualSCSolution_le T_b p hp_mem κ Λ hp_inj hadm_hat
    Q hsat_z
  have hq_u : qSat_u < 1 := ((satisfiesSaturation_iff _ _ _ _).mp hsat_u).2.1
  refine (P.abs_linearGoal_sub_correctedLinearGoal_le_aMax_mul_norm Q _ _).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hu hz (norm_nonneg _) (mul_nonneg
    (inv_nonneg.mpr (sub_pos.mpr hq_u).le) (add_nonneg (P.spatialEstimate_nonneg _ _ _ _ _ _)
      (P.paramEstimate_nonneg _ _ _ _ _ _)))) (P.aMin_pos.le.trans P.aMin_le_aMax)).trans_eq ?_
  rw [linearGoalErrorConst_def, div_eq_mul_inv, mul_inv]; ring
/-- Equal-saturation specialization (`qSat_u = qSat_z = qSat`) of `linearGoalError_le`. -/
theorem linearGoalError_le_same_qSat (hp_inj : ∀ m, Function.Injective (p m)) {qSat : ℝ}
    (hsat_u : SatisfiesSaturation P.combinedSolution
      (P.scSolution T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat))
      (P.enhancedSCSolution T_b p hp_mem κ Λ hadm_hat) qSat)
    (hsat_z : SatisfiesSaturation (P.combinedLinearDual Q)
      (P.dualSCSolution T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) Q)
      (P.enhancedDualSCSolution T_b p hp_mem κ Λ hadm_hat Q) qSat) :
    |linGoal(paramMeasure P.π_m, Q) P.combinedSolution - P.correctedLinearGoal Q
        (P.scSolution T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat))
        (P.dualSCSolution T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) Q)| ≤
      (P.aMax / (1 - qSat) ^ 2) *
        (P.spatialEstimate T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) +
          P.paramEstimate T_b p hp_mem κ Λ hadm_hat) *
        (P.dualSpatialEstimate T_b p hp_mem κ Λ (P.restrictAdm p hp_mem κ Λ hadm_hat) Q +
          P.dualParamEstimate T_b p hp_mem κ Λ hadm_hat Q) := by
  simpa only [linearGoalErrorConst_def, sq] using
    P.linearGoalError_le T_b p hp_mem κ Λ hadm_hat Q hp_inj hsat_u hsat_z

end SaturatedGoalBounds

end LinearGoalErrorEstimate

end ParamEllipticProblem

/-! ### 4. Computation of `\bar{𝒬}(u_•^{SC}, z_•^{SC})`, Tensor Factorizations, and Quadrature -/

/-- Augmented spatial coefficient family `(a_0, a_1, \dots, a_M)` indexed by `Fin (M + 1)`. -/
def affineCoeffFamily {M : ℕ} (a₀ : Euc2 → ℝ) (a_m : Fin M → Euc2 → ℝ) (k : Fin (M + 1)) :
    Euc2 → ℝ := @Fin.cons M (fun _ ↦ Euc2 → ℝ) a₀ a_m k
theorem affineCoeffFamily_def {M : ℕ} (a₀ : Euc2 → ℝ) (a_m : Fin M → Euc2 → ℝ) (k : Fin (M + 1)) :
    affineCoeffFamily a₀ a_m k = @Fin.cons M (fun _ ↦ Euc2 → ℝ) a₀ a_m k := by rfl
/-- Evaluation of `affineCoeffFamily` at `0` recovers `a₀`. -/
@[simp] theorem affineCoeffFamily_zero {M : ℕ} (a₀ : Euc2 → ℝ) (a_m : Fin M → Euc2 → ℝ) :
    affineCoeffFamily a₀ a_m 0 = a₀ := by rw [affineCoeffFamily_def]; simp
/-- Evaluation of `affineCoeffFamily` at `m.succ` recovers `a_m m`. -/
@[simp] theorem affineCoeffFamily_succ {M : ℕ} (a₀ : Euc2 → ℝ) (a_m : Fin M → Euc2 → ℝ)
    (m : Fin M) : affineCoeffFamily a₀ a_m m.succ = a_m m := by rw [affineCoeffFamily_def]; simp
/-- Augmented parameter coordinate basis `(1, y_1, \dots, y_M)` indexed by `Fin (M + 1)`. -/
def affineParamBasis {M : ℕ} (k : Fin (M + 1)) (y : ParamDomain M) : ℝ :=
  @Fin.cons M (fun _ ↦ ParamDomain M → ℝ) (fun _ ↦ 1) (fun m z ↦ (z m : ℝ)) k y
theorem affineParamBasis_def {M : ℕ} (k : Fin (M + 1)) (y : ParamDomain M) : affineParamBasis k y =
    @Fin.cons M (fun _ ↦ ParamDomain M → ℝ) (fun _ ↦ 1) (fun m z ↦ (z m : ℝ)) k y := by rfl
/-- Evaluation of `affineParamBasis` at `0` equals `1`. -/
@[simp] theorem affineParamBasis_zero {M : ℕ} (y : ParamDomain M) : affineParamBasis 0 y = 1 := by
  rw [affineParamBasis_def]; simp
/-- Evaluation of `affineParamBasis` at `m.succ` equals `(y m : ℝ)`. -/
@[simp] theorem affineParamBasis_succ {M : ℕ} (m : Fin M) (y : ParamDomain M) :
    affineParamBasis m.succ y = (y m : ℝ) := by rw [affineParamBasis_def]; simp

private lemma aestronglyMeasurable_affineCoeffFamily {D : Opens Euc2} {M : ℕ}
    {a₀ : Euc2 → ℝ} {a_m : Fin M → Euc2 → ℝ}
    (ha₀ : AEStronglyMeasurable a₀ (volume.restrict (D : Set Euc2)))
    (ham : ∀ m, AEStronglyMeasurable (a_m m) (volume.restrict (D : Set Euc2))) (k : Fin (M + 1)) :
    AEStronglyMeasurable (affineCoeffFamily a₀ a_m k) (volume.restrict (D : Set Euc2)) :=
  Fin.cases (motive := fun j ↦ AEStronglyMeasurable (affineCoeffFamily a₀ a_m j) _) ha₀ ham k
private lemma continuous_affineParamBasis {M : ℕ} (k : Fin (M + 1)) :
    Continuous (affineParamBasis (M := M) k) :=
  Fin.cases (motive := fun j ↦ Continuous (affineParamBasis j)) continuous_const
    (fun m ↦ continuous_subtype_val.comp (continuous_apply m)) k

namespace ParamEllipticProblem

section GoalComputationAndQuadrature

variable {D : Opens Euc2} [Fact (Bornology.IsBounded (D : Set Euc2))] {M : ℕ}
  (P : ParamEllipticProblem D M)

private lemma scSolution_ae_eq_cont (T_b : SimplicialMesh2D D) (p : Fin M → ℕ → ℝ)
    (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))
    (hadm : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ), P.IsSampleAdmissible ybar) :
    (P.scSolution T_b p hp_mem κ Λ hadm : ParamDomain M → H10(D)) =ᵐ[paramMeasure P.π_m]
      P.scSolutionCont T_b p hp_mem κ Λ hadm := by
  rw [P.scSolution_eq_scSolutionOf, P.scSolutionCont_eq_scSolutionContOf]
  exact P.scSolutionOf_ae_eq T_b p hp_mem κ Λ hadm P.F
private lemma scSolutionContOf_apply_eq_sum (T_b : SimplicialMesh2D D) (p : Fin M → ℕ → ℝ)
    (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))
    (hadm : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ), P.IsSampleAdmissible ybar)
    (ℓ : H10Dual(D)) (y : ParamDomain M) :
    P.scSolutionContOf T_b p hp_mem κ Λ hadm ℓ y = ∑ ybar ∈ SGrid(p, hp_mem, κ, Λ).attach,
      lagrangeBasisCont p κ Λ ybar.1 y •
        (P.samplewiseGalerkinOf T_b ybar.1 (hadm ybar.1 ybar.2) ℓ : H10(D)) := by
  rw [scSolutionContOf_def, scSolutionContOfFn_def, scInterpCont_apply,
    ← Finset.sum_attach SGrid(p, hp_mem, κ, Λ)]
  exact Finset.sum_congr rfl fun ybar _ ↦ by simp [ybar.2]
private lemma linearGoalFunctional_scInterpLp (ℓ : H10Dual(D)) (p : Fin M → ℕ → ℝ)
    (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))
    (vals : ParamDomain M → H10(D)) :
    linGoal(paramMeasure P.π_m, ℓ) (scInterpLp (paramMeasure P.π_m) 2 p hp_mem κ Λ vals) =
      ∑ ybar ∈ SGrid(p, hp_mem, κ, Λ),
        ℓ (vals ybar) * ∫ y, lagrangeBasisCont p κ Λ ybar y ∂paramMeasure P.π_m := by
  let G := SGrid(p, hp_mem, κ, Λ); let π := paramMeasure P.π_m
  have hint : ∀ ybar, Integrable (fun y ↦ ℓ (vals ybar) * lagrangeBasisCont p κ Λ ybar y) π :=
    fun ybar ↦ ((lagrangeBasisCont_memLp (π := π) p κ Λ ybar 1).integrable le_rfl).const_mul _
  have hae : (fun y ↦ ℓ (scInterpLp π 2 p hp_mem κ Λ vals y)) =ᵐ[π]
      fun y ↦ ∑ ybar ∈ G, ℓ (vals ybar) * lagrangeBasisCont p κ Λ ybar y :=
    (scInterpLp_ae_eq π 2 p hp_mem κ Λ vals).mono fun y hy ↦ by
      dsimp only; rw [hy, scInterpCont_apply, map_sum]
      exact Finset.sum_congr rfl fun ybar _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  rw [linearGoalFunctional_apply, goalFunctional_def, integral_congr_ae hae,
    integral_finsetSum G fun ybar _ ↦ hint ybar]
  exact Finset.sum_congr rfl fun ybar _ ↦ integral_const_mul _ _
private lemma aestronglyMeasurable_spatial_inner (w₁ w₂ : H10(D)) :
    AEStronglyMeasurable (fun y : ParamDomain M ↦
      ∫ x in D, P.a x y * ⟪gradientₗᵢ D w₁ x, gradientₗᵢ D w₂ x⟫_ℝ ∂volume)
      (paramMeasure P.π_m) := by
  let g_ae : AEStronglyMeasurable (fun x ↦ ⟪gradientₗᵢ D w₁ x, gradientₗᵢ D w₂ x⟫_ℝ) _ :=
    (Lp.aestronglyMeasurable _).inner (Lp.aestronglyMeasurable _)
  have hsm : StronglyMeasurable (fun y : ParamDomain M ↦
      ∫ x in D, P.a_measurable.mk (Function.uncurry P.a) (x, y) * g_ae.mk _ x ∂volume) :=
    (P.a_measurable.stronglyMeasurable_mk.mul
      (g_ae.stronglyMeasurable_mk.comp_measurable measurable_fst)).integral_prod_left'
  refine hsm.aestronglyMeasurable.congr ((Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp
      P.a_measurable.ae_eq_mk)).mono fun y hy ↦ integral_congr_ae ?_)
  filter_upwards [hy, g_ae.ae_eq_mk] with x hxa hxg
  exact congrArg₂ (· * ·) hxa.symm hxg.symm
private lemma integrable_spatial_inner_mul_cont (w₁ w₂ : H10(D)) (φ₁ φ₂ : C(ParamDomain M, ℝ)) :
    Integrable (fun y : ParamDomain M ↦
      (∫ x in D, P.a x y * ⟪gradientₗᵢ D w₁ x, gradientₗᵢ D w₂ x⟫_ℝ ∂volume) * (φ₁ y * φ₂ y))
      (paramMeasure P.π_m) := by
  have haMax : 0 ≤ P.aMax := P.aMin_pos.le.trans P.aMin_le_aMax
  refine (integrable_const (P.aMax * ‖w₁‖ * ‖w₂‖ * (‖φ₁‖ * ‖φ₂‖))).mono'
    ((P.aestronglyMeasurable_spatial_inner w₁ w₂).mul
      (φ₁.continuous.mul φ₂.continuous).aestronglyMeasurable) ?_
  filter_upwards [P.ae_isSampleAdmissible] with y hy
  rw [← P.samplewiseBilin_apply y hy w₁ w₂, Real.norm_eq_abs, abs_mul, abs_mul]
  have hop : |P.samplewiseBilin y hy w₁ w₂| ≤ P.aMax * ‖w₁‖ * ‖w₂‖ :=
    (Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm₂ (P.samplewiseBilin y hy) w₁ w₂).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (P.norm_samplewiseBilin_le y hy) (norm_nonneg w₁)) (norm_nonneg w₂))
  exact mul_le_mul hop (mul_le_mul (ContinuousMap.norm_coe_le_norm φ₁ y)
    (ContinuousMap.norm_coe_le_norm φ₂ y) (abs_nonneg _) (norm_nonneg φ₁))
    (by positivity) (by positivity)

variable (T_b : SimplicialMesh2D D) (p : Fin M → ℕ → ℝ)
  (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))

section BaseGridExpansions

variable (hadm : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ), P.IsSampleAdmissible ybar) (Q : H10Dual(D))

/-- Representation of `𝒬(u_\bullet^{SC})` as a weighted sum of samplewise bilinear pairings. -/
theorem linearGoal_scSolution_eq_sum_bilin :
    linGoal(paramMeasure P.π_m, Q) (P.scSolution T_b p hp_mem κ Λ hadm) =
      ∑ ybar ∈ SGrid(p, hp_mem, κ, Λ).attach,
        P.samplewiseBilin ybar.1 (hadm ybar.1 ybar.2)
          (P.samplewiseGalerkin T_b ybar.1 (hadm ybar.1 ybar.2))
          (P.samplewiseLinearGalerkin T_b ybar.1 (hadm ybar.1 ybar.2) Q) *
          ∫ y, lagrangeBasisCont p κ Λ ybar.1 y ∂paramMeasure P.π_m := by
  rw [P.scSolution_eq_scSolutionOf, scSolutionOf_def, scSolutionOfFn_def,
    P.linearGoalFunctional_scInterpLp, ← Finset.sum_attach SGrid(p, hp_mem, κ, Λ)]
  refine Finset.sum_congr rfl fun ybar _ ↦ ?_
  simp only [ybar.2, ↓reduceDIte, ← P.samplewiseGalerkin_eq_samplewiseGalerkinOf]
  rw [P.samplewiseBilin_samplewiseLinearGalerkin_eq T_b ybar.1 (hadm ybar.1 ybar.2) Q
    (P.samplewiseGalerkin T_b ybar.1 (hadm ybar.1 ybar.2)).2]
/-- Equality `ℱ(z_\bullet^{SC}) = 𝒬(u_\bullet^{SC})` on the SC-FEM approximations. -/
theorem combinedRHS_dualSCSolution_eq_linearGoal_scSolution :
    P.combinedRHS (P.dualSCSolution T_b p hp_mem κ Λ hadm Q) =
      linGoal(paramMeasure P.π_m, Q) (P.scSolution T_b p hp_mem κ Λ hadm) := by
  rw [P.combinedRHS_apply, ← goalFunctional_def, ← linearGoalFunctional_apply,
    P.linearGoal_scSolution_eq_sum_bilin T_b p hp_mem κ Λ hadm Q, dualSCSolution_def,
    scSolutionOf_def, scSolutionOfFn_def, P.linearGoalFunctional_scInterpLp,
    ← Finset.sum_attach SGrid(p, hp_mem, κ, Λ)]
  refine Finset.sum_congr rfl fun ybar _ ↦ ?_
  simp only [ybar.2, ↓reduceDIte, samplewiseLinearGalerkin_def]
  rw [P.samplewiseBilin_samplewiseGalerkin_eq T_b ybar.1 (hadm ybar.1 ybar.2)
    (P.samplewiseGalerkinOf T_b ybar.1 (hadm ybar.1 ybar.2) Q).2]
/-- Simplified formula `\bar{𝒬}(u_\bullet^{SC}, z_\bullet^{SC}) =
2 𝒬(u_\bullet^{SC}) - ℬ(u_\bullet^{SC}, z_\bullet^{SC})`. -/
theorem correctedLinearGoal_scSolution_eq_two_mul_sub :
    P.correctedLinearGoal Q
        (P.scSolution T_b p hp_mem κ Λ hadm) (P.dualSCSolution T_b p hp_mem κ Λ hadm Q) =
      2 * linGoal(paramMeasure P.π_m, Q) (P.scSolution T_b p hp_mem κ Λ hadm) -
        P.combinedBilin (P.scSolution T_b p hp_mem κ Λ hadm)
          (P.dualSCSolution T_b p hp_mem κ Λ hadm Q) := by
  rw [P.correctedLinearGoal_def Q, P.combinedRHS_dualSCSolution_eq_linearGoal_scSolution]; ring
/-- Double-sum integral formula for `ℬ(u_\bullet^{SC}, z_\bullet^{SC})`. -/
theorem combinedBilin_scSolution_dualSCSolution_eq :
    P.combinedBilin (P.scSolution T_b p hp_mem κ Λ hadm)
        (P.dualSCSolution T_b p hp_mem κ Λ hadm Q) =
      ∑ ybar ∈ SGrid(p, hp_mem, κ, Λ).attach, ∑ ybar' ∈ SGrid(p, hp_mem, κ, Λ).attach,
        ∫ y, (∫ x in D, P.a x y *
            ⟪gradientₗᵢ D (P.samplewiseGalerkin T_b ybar.1 (hadm ybar.1 ybar.2)) x,
              gradientₗᵢ D (P.samplewiseLinearGalerkin T_b ybar'.1 (hadm ybar'.1 ybar'.2) Q) x⟫_ℝ
            ∂volume) *
          (lagrangeBasisCont p κ Λ ybar.1 y * lagrangeBasisCont p κ Λ ybar'.1 y)
          ∂paramMeasure P.π_m := by
  let G := SGrid(p, hp_mem, κ, Λ).attach
  have hae : (fun y ↦ ∫ x in D, P.a x y *
        ⟪gradientₗᵢ D (P.scSolution T_b p hp_mem κ Λ hadm y) x,
          gradientₗᵢ D (P.dualSCSolution T_b p hp_mem κ Λ hadm Q y) x⟫_ℝ ∂volume) =ᵐ[
        paramMeasure P.π_m]
      fun y ↦ ∑ ybar ∈ G, ∑ ybar' ∈ G,
        (∫ x in D, P.a x y *
          ⟪gradientₗᵢ D (P.samplewiseGalerkin T_b ybar.1 (hadm ybar.1 ybar.2)) x,
            gradientₗᵢ D (P.samplewiseLinearGalerkin T_b ybar'.1 (hadm ybar'.1 ybar'.2) Q) x⟫_ℝ
          ∂volume) *
        (lagrangeBasisCont p κ Λ ybar.1 y * lagrangeBasisCont p κ Λ ybar'.1 y) := by
    filter_upwards [P.ae_isSampleAdmissible, P.scSolution_ae_eq_cont T_b p hp_mem κ Λ hadm,
      P.dualSCSolution_ae_eq T_b p hp_mem κ Λ hadm Q] with y hy huy hzy
    rw [← P.samplewiseBilin_apply y hy, huy, hzy, P.scSolutionCont_eq_scSolutionContOf,
      dualSCSolutionCont_def, P.scSolutionContOf_apply_eq_sum, P.scSolutionContOf_apply_eq_sum]
    simp_rw [← P.samplewiseGalerkin_eq_samplewiseGalerkinOf, ← samplewiseLinearGalerkin_def]
    rw [map_sum]
    simp_rw [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, P.samplewiseBilin_apply y hy]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint (ybar ybar' : SGrid(p, hp_mem, κ, Λ)) := P.integrable_spatial_inner_mul_cont
    (P.samplewiseGalerkin T_b ybar.1 (hadm ybar.1 ybar.2))
    (P.samplewiseLinearGalerkin T_b ybar'.1 (hadm ybar'.1 ybar'.2) Q)
    (lagrangeBasisCont p κ Λ ybar.1) (lagrangeBasisCont p κ Λ ybar'.1)
  rw [P.combinedBilin_apply_eq_integral, integral_congr_ae hae,
    integral_finsetSum G fun ybar _ ↦ integrable_finsetSum G fun ybar' _ ↦ hint ybar ybar']
  exact Finset.sum_congr rfl fun ybar _ ↦ integral_finsetSum G fun ybar' _ ↦ hint ybar ybar'
private lemma combinedBilin_scSolution_dualSCSolution_tensor {ι : Type*} [Fintype ι]
    (c : ι → Euc2 → ℝ) (φ : ι → ParamDomain M → ℝ)
    (hc_meas : ∀ i, AEStronglyMeasurable (c i) (volume.restrict (D : Set Euc2)))
    (hc_bd : ∀ i, ∃ C_i : ℝ, ∀ᵐ x ∂volume.restrict (D : Set Euc2), ‖c i x‖ ≤ C_i)
    (hφ_cont : ∀ i, Continuous (φ i))
    (ha_exp : ∀ᵐ y ∂paramMeasure P.π_m, ∀ᵐ x ∂volume.restrict (D : Set Euc2),
      P.a x y = ∑ i : ι, c i x * φ i y) :
    P.combinedBilin (P.scSolution T_b p hp_mem κ Λ hadm)
        (P.dualSCSolution T_b p hp_mem κ Λ hadm Q) =
      ∑ ybar ∈ SGrid(p, hp_mem, κ, Λ).attach, ∑ ybar' ∈ SGrid(p, hp_mem, κ, Λ).attach,
        ∑ i : ι,
          (∫ x in D, c i x *
            ⟪gradientₗᵢ D (P.samplewiseGalerkin T_b ybar.1 (hadm ybar.1 ybar.2)) x,
              gradientₗᵢ D (P.samplewiseLinearGalerkin T_b ybar'.1 (hadm ybar'.1 ybar'.2) Q) x⟫_ℝ
            ∂volume) *
          (∫ y, φ i y * lagrangeBasisCont p κ Λ ybar.1 y * lagrangeBasisCont p κ Λ ybar'.1 y
            ∂paramMeasure P.π_m) := by
  rw [P.combinedBilin_scSolution_dualSCSolution_eq T_b p hp_mem κ Λ hadm Q]
  refine Finset.sum_congr rfl fun ybar _ ↦ Finset.sum_congr rfl fun ybar' _ ↦ ?_
  let g : Euc2 → ℝ := fun x ↦
    ⟪gradientₗᵢ D (P.samplewiseGalerkin T_b ybar.1 (hadm ybar.1 ybar.2)) x,
      gradientₗᵢ D (P.samplewiseLinearGalerkin T_b ybar'.1 (hadm ybar'.1 ybar'.2) Q) x⟫_ℝ
  let L₁ := lagrangeBasisCont p κ Λ ybar.1; let L₂ := lagrangeBasisCont p κ Λ ybar'.1
  let I_x : ι → ℝ := fun i ↦ ∫ x in D, c i x * g x ∂volume
  have hcg_int : ∀ i, Integrable (fun x ↦ c i x * g x) (volume.restrict (D : Set Euc2)) :=
    fun i ↦ (L2.integrable_inner _ _).bdd_mul (hc_meas i) (hc_bd i).choose_spec
  have hparam_int : ∀ i, Integrable (fun y ↦ I_x i * (φ i y * L₁ y * L₂ y)) (paramMeasure P.π_m) :=
    fun i ↦ ((continuousMap_memLp (π := paramMeasure P.π_m)
      ⟨_, ((hφ_cont i).mul L₁.continuous).mul L₂.continuous⟩ 1).integrable le_rfl).const_mul _
  have hae_y : (fun y ↦ (∫ x in D, P.a x y * g x ∂volume) * (L₁ y * L₂ y)) =ᵐ[
        paramMeasure P.π_m] fun y ↦ ∑ i : ι, I_x i * (φ i y * L₁ y * L₂ y) := by
    filter_upwards [ha_exp] with y hy
    have hinner : ∫ x in D, P.a x y * g x ∂volume = ∑ i : ι, φ i y * I_x i := by
      have hae_x : (fun x ↦ P.a x y * g x) =ᵐ[volume.restrict (D : Set Euc2)]
          fun x ↦ ∑ i : ι, φ i y * (c i x * g x) :=
        hy.mono fun x hx ↦ by
          dsimp only; rw [hx, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [integral_congr_ae hae_x, integral_finsetSum Finset.univ fun i _ ↦ (hcg_int i).const_mul _]
      exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    rw [hinner, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [I_x]; ring
  rw [integral_congr_ae hae_y, integral_finsetSum Finset.univ fun i _ ↦ hparam_int i]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
/-- Exact spatial-parametric tensor factorization for an affine diffusion coefficient. -/
theorem combinedBilin_scSolution_dualSCSolution_affine (a₀ : Euc2 → ℝ) (a_m : Fin M → Euc2 → ℝ)
    {C₀ : ℝ} (ha₀_meas : AEStronglyMeasurable a₀ (volume.restrict (D : Set Euc2)))
    (ha₀_bd : ∀ᵐ x ∂volume.restrict (D : Set Euc2), ‖a₀ x‖ ≤ C₀) {C_m : Fin M → ℝ}
    (ham_meas : ∀ m, AEStronglyMeasurable (a_m m) (volume.restrict (D : Set Euc2)))
    (ham_bd : ∀ m, ∀ᵐ x ∂volume.restrict (D : Set Euc2), ‖a_m m x‖ ≤ C_m m)
    (ha_eq : ∀ᵐ y ∂paramMeasure P.π_m, ∀ᵐ x ∂volume.restrict (D : Set Euc2),
      P.a x y = a₀ x + ∑ m : Fin M, (y m : ℝ) * a_m m x) :
    P.combinedBilin (P.scSolution T_b p hp_mem κ Λ hadm)
        (P.dualSCSolution T_b p hp_mem κ Λ hadm Q) =
      ∑ ybar ∈ SGrid(p, hp_mem, κ, Λ).attach, ∑ ybar' ∈ SGrid(p, hp_mem, κ, Λ).attach,
        ∑ k : Fin (M + 1),
          (∫ x in D, affineCoeffFamily a₀ a_m k x *
            ⟪gradientₗᵢ D (P.samplewiseGalerkin T_b ybar.1 (hadm ybar.1 ybar.2)) x,
              gradientₗᵢ D (P.samplewiseLinearGalerkin T_b ybar'.1 (hadm ybar'.1 ybar'.2) Q) x⟫_ℝ
            ∂volume) *
          (∫ y, affineParamBasis k y *
            lagrangeBasisCont p κ Λ ybar.1 y * lagrangeBasisCont p κ Λ ybar'.1 y
            ∂paramMeasure P.π_m) := by
  refine P.combinedBilin_scSolution_dualSCSolution_tensor T_b p hp_mem κ Λ hadm Q
    (affineCoeffFamily a₀ a_m) affineParamBasis
    (aestronglyMeasurable_affineCoeffFamily ha₀_meas ham_meas)
    (Fin.cases (motive := fun k ↦ ∃ C_k : ℝ, ∀ᵐ x ∂volume.restrict (D : Set Euc2),
      ‖affineCoeffFamily a₀ a_m k x‖ ≤ C_k) ⟨C₀, ha₀_bd⟩ fun m ↦ ⟨C_m m, ham_bd m⟩)
    continuous_affineParamBasis ?_
  exact ha_eq.mono fun y hy ↦ hy.mono fun x hx ↦ by rw [hx, Fin.sum_univ_succ]; simp [mul_comm]
/-- Exact spatial-parametric tensor factorization for a quadratic diffusion coefficient. -/
theorem combinedBilin_scSolution_dualSCSolution_quadratic (a₀ : Euc2 → ℝ) (a_m : Fin M → Euc2 → ℝ)
    {C₀ : ℝ} (ha₀_meas : AEStronglyMeasurable a₀ (volume.restrict (D : Set Euc2)))
    (ha₀_bd : ∀ᵐ x ∂volume.restrict (D : Set Euc2), ‖a₀ x‖ ≤ C₀) {C_m : Fin M → ℝ}
    (ham_meas : ∀ m, AEStronglyMeasurable (a_m m) (volume.restrict (D : Set Euc2)))
    (ham_bd : ∀ m, ∀ᵐ x ∂volume.restrict (D : Set Euc2), ‖a_m m x‖ ≤ C_m m)
    (ha_eq : ∀ᵐ y ∂paramMeasure P.π_m, ∀ᵐ x ∂volume.restrict (D : Set Euc2),
      P.a x y = (a₀ x + ∑ m : Fin M, (y m : ℝ) * a_m m x) ^ 2) :
    P.combinedBilin (P.scSolution T_b p hp_mem κ Λ hadm)
        (P.dualSCSolution T_b p hp_mem κ Λ hadm Q) =
      ∑ ybar ∈ SGrid(p, hp_mem, κ, Λ).attach, ∑ ybar' ∈ SGrid(p, hp_mem, κ, Λ).attach,
        ∑ k₁ : Fin (M + 1), ∑ k₂ : Fin (M + 1),
          (∫ x in D, affineCoeffFamily a₀ a_m k₁ x * affineCoeffFamily a₀ a_m k₂ x *
            ⟪gradientₗᵢ D (P.samplewiseGalerkin T_b ybar.1 (hadm ybar.1 ybar.2)) x,
              gradientₗᵢ D (P.samplewiseLinearGalerkin T_b ybar'.1 (hadm ybar'.1 ybar'.2) Q) x⟫_ℝ
            ∂volume) *
          (∫ y, affineParamBasis k₁ y * affineParamBasis k₂ y *
            lagrangeBasisCont p κ Λ ybar.1 y * lagrangeBasisCont p κ Λ ybar'.1 y
            ∂paramMeasure P.π_m) := by
  let c₁ := affineCoeffFamily a₀ a_m; let φ₁ := affineParamBasis (M := M)
  have hbd : ∀ k, ∃ C_k : ℝ, ∀ᵐ x ∂volume.restrict (D : Set Euc2), ‖c₁ k x‖ ≤ C_k :=
    Fin.cases (motive := fun k ↦ ∃ C_k : ℝ, ∀ᵐ x ∂volume.restrict (D : Set Euc2), ‖c₁ k x‖ ≤ C_k)
      ⟨C₀, ha₀_bd⟩ fun m ↦ ⟨C_m m, ham_bd m⟩
  have htensor := P.combinedBilin_scSolution_dualSCSolution_tensor T_b p hp_mem κ Λ hadm Q
    (fun jk : Fin (M + 1) × Fin (M + 1) ↦ fun x ↦ c₁ jk.1 x * c₁ jk.2 x)
    (fun jk : Fin (M + 1) × Fin (M + 1) ↦ fun y ↦ φ₁ jk.1 y * φ₁ jk.2 y)
    (fun jk ↦ (aestronglyMeasurable_affineCoeffFamily ha₀_meas ham_meas jk.1).mul
      (aestronglyMeasurable_affineCoeffFamily ha₀_meas ham_meas jk.2))
    (fun jk ↦ by
      obtain ⟨C₁, h1⟩ := hbd jk.1; obtain ⟨C₂, h2⟩ := hbd jk.2
      exact ⟨max C₁ 0 * max C₂ 0, h1.mp (h2.mono fun x hx2 hx1 ↦ by
        rw [norm_mul]; exact mul_le_mul (hx1.trans (le_max_left _ _))
          (hx2.trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))⟩)
    (fun jk ↦ (continuous_affineParamBasis jk.1).mul (continuous_affineParamBasis jk.2)) ?_
  · rw [htensor]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
  · filter_upwards [ha_eq] with y hy; filter_upwards [hy] with x hx
    have hlin : a₀ x + ∑ m : Fin M, (y m : ℝ) * a_m m x = ∑ k : Fin (M + 1), c₁ k x * φ₁ k y := by
      rw [Fin.sum_univ_succ]; simp [c₁, φ₁, mul_comm]
    rw [hx, hlin, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end BaseGridExpansions

private lemma sum_attach_lagrange_kronecker (hp_inj : ∀ m, Function.Injective (p m))
    {y₀ : ParamDomain M} (hy₀ : y₀ ∈ SGrid(p, hp_mem, κ, Λ))
    (f : SGrid(p, hp_mem, κ, Λ) → SGrid(p, hp_mem, κ, Λ) → ℝ) :
    (∑ ybar ∈ SGrid(p, hp_mem, κ, Λ).attach, ∑ ybar' ∈ SGrid(p, hp_mem, κ, Λ).attach,
      f ybar ybar' * (lagrangeBasisCont p κ Λ ybar.1 y₀ * lagrangeBasisCont p κ Λ ybar'.1 y₀)) =
      f ⟨y₀, hy₀⟩ ⟨y₀, hy₀⟩ := by
  have h0 (y : SGrid(p, hp_mem, κ, Λ)) (hne : y ≠ ⟨y₀, hy₀⟩) :
      lagrangeBasisCont p κ Λ y.1 y₀ = 0 :=
    lagrangeBasisCont_eval_of_ne hp_mem hp_inj κ Λ hy₀ (fun h ↦ hne (Subtype.ext h.symm))
  rw [Finset.sum_eq_single ⟨y₀, hy₀⟩ (fun y _ hne ↦ Finset.sum_eq_zero fun y' _ ↦ by
      rw [h0 y hne, zero_mul, mul_zero]) (fun h ↦ absurd (Finset.mem_attach _ _) h),
    Finset.sum_eq_single ⟨y₀, hy₀⟩ (fun y' _ hne ↦ by rw [h0 y' hne, mul_zero, mul_zero])
      (fun h ↦ absurd (Finset.mem_attach _ _) h),
    lagrangeBasisCont_eval_self hp_mem hp_inj κ Λ hy₀, mul_one, mul_one]

section QuadratureDefs

variable (Λ_quad : Finset (Fin M → ℕ))
  (hadm : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ), P.IsSampleAdmissible ybar)
  (hadm_quad : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ_quad), P.IsSampleAdmissible ybar)
  (Q : H10Dual(D)) (ω : ParamDomain M → ℝ)

/-- Sparse-grid quadrature approximation of `ℬ(u_\bullet^{SC}, z_\bullet^{SC})`. -/
def quadratureBilin : ℝ :=
  ∑ yhat ∈ SGrid(p, hp_mem, κ, Λ_quad).attach, ω yhat.1 *
    ∑ ybar ∈ SGrid(p, hp_mem, κ, Λ).attach, ∑ ybar' ∈ SGrid(p, hp_mem, κ, Λ).attach,
      P.samplewiseBilin yhat.1 (hadm_quad yhat.1 yhat.2)
        (P.samplewiseGalerkin T_b ybar.1 (hadm ybar.1 ybar.2))
        (P.samplewiseLinearGalerkin T_b ybar'.1 (hadm ybar'.1 ybar'.2) Q) *
      (lagrangeBasisCont p κ Λ ybar.1 yhat.1 * lagrangeBasisCont p κ Λ ybar'.1 yhat.1)
theorem quadratureBilin_def :
    P.quadratureBilin T_b p hp_mem κ Λ Λ_quad hadm hadm_quad Q ω =
      ∑ yhat ∈ SGrid(p, hp_mem, κ, Λ_quad).attach, ω yhat.1 *
        ∑ ybar ∈ SGrid(p, hp_mem, κ, Λ).attach, ∑ ybar' ∈ SGrid(p, hp_mem, κ, Λ).attach,
          P.samplewiseBilin yhat.1 (hadm_quad yhat.1 yhat.2)
            (P.samplewiseGalerkin T_b ybar.1 (hadm ybar.1 ybar.2))
            (P.samplewiseLinearGalerkin T_b ybar'.1 (hadm ybar'.1 ybar'.2) Q) *
          (lagrangeBasisCont p κ Λ ybar.1 yhat.1 *
            lagrangeBasisCont p κ Λ ybar'.1 yhat.1) := by rfl

end QuadratureDefs

/-- Same-grid quadrature collapse: when quadrature on `Y_\bullet` reproduces the integrals of
`L_{\bullet\bar{y}}`, `quadratureBilin` collapses to `ℱ(z_\bullet^{SC})`. -/
theorem quadratureBilin_sameGrid_eq_combinedRHS (hp_inj : ∀ m, Function.Injective (p m))
    (hadm : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ), P.IsSampleAdmissible ybar)
    (Q : H10Dual(D)) (ω : ParamDomain M → ℝ)
    (hω : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ),
      ω ybar = ∫ y, lagrangeBasisCont p κ Λ ybar y ∂paramMeasure P.π_m) :
    P.quadratureBilin T_b p hp_mem κ Λ Λ hadm hadm Q ω =
      P.combinedRHS (P.dualSCSolution T_b p hp_mem κ Λ hadm Q) := by
  rw [quadratureBilin_def, P.combinedRHS_dualSCSolution_eq_linearGoal_scSolution,
    P.linearGoal_scSolution_eq_sum_bilin]
  refine Finset.sum_congr rfl fun yhat _ ↦ ?_
  rw [sum_attach_lagrange_kronecker p hp_mem κ Λ hp_inj yhat.2, hω yhat.1 yhat.2, mul_comm]

section EnrichedTermDefs

variable (Λ_hat : Finset (Fin M → ℕ))
  (hadm : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ), P.IsSampleAdmissible ybar)
  (hadm_hat : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ_hat), P.IsSampleAdmissible ybar)
  (Q : H10Dual(D)) (yhat : ParamDomain M) (hyhat : yhat ∈ SGrid(p, hp_mem, κ, Λ_hat))

/-- Piecewise samplewise bilinear contribution `\widetilde{B}_{\hat{y}}` on an enriched grid. -/
def enrichedBilinTerm : ℝ :=
  if hy : yhat ∈ SGrid(p, hp_mem, κ, Λ) then
    P.samplewiseBilin yhat (hadm yhat hy) (P.samplewiseGalerkin T_b yhat (hadm yhat hy))
      (P.samplewiseLinearGalerkin T_b yhat (hadm yhat hy) Q)
  else
    ∑ ybar ∈ SGrid(p, hp_mem, κ, Λ).attach, ∑ ybar' ∈ SGrid(p, hp_mem, κ, Λ).attach,
      P.samplewiseBilin yhat (hadm_hat yhat hyhat)
        (P.samplewiseGalerkin T_b ybar.1 (hadm ybar.1 ybar.2))
        (P.samplewiseLinearGalerkin T_b ybar'.1 (hadm ybar'.1 ybar'.2) Q) *
      (lagrangeBasisCont p κ Λ ybar.1 yhat * lagrangeBasisCont p κ Λ ybar'.1 yhat)
theorem enrichedBilinTerm_def :
    P.enrichedBilinTerm T_b p hp_mem κ Λ Λ_hat hadm hadm_hat Q yhat hyhat =
      if hy : yhat ∈ SGrid(p, hp_mem, κ, Λ) then
        P.samplewiseBilin yhat (hadm yhat hy) (P.samplewiseGalerkin T_b yhat (hadm yhat hy))
          (P.samplewiseLinearGalerkin T_b yhat (hadm yhat hy) Q)
      else
        ∑ ybar ∈ SGrid(p, hp_mem, κ, Λ).attach, ∑ ybar' ∈ SGrid(p, hp_mem, κ, Λ).attach,
          P.samplewiseBilin yhat (hadm_hat yhat hyhat)
            (P.samplewiseGalerkin T_b ybar.1 (hadm ybar.1 ybar.2))
            (P.samplewiseLinearGalerkin T_b ybar'.1 (hadm ybar'.1 ybar'.2) Q) *
          (lagrangeBasisCont p κ Λ ybar.1 yhat * lagrangeBasisCont p κ Λ ybar'.1 yhat) := by rfl

end EnrichedTermDefs

/-- Enriched-grid quadrature simplification via `\widetilde{B}_{\hat{y}}`. -/
theorem quadratureBilin_enrichedGrid_eq (hp_inj : ∀ m, Function.Injective (p m))
    (Λ_hat : Finset (Fin M → ℕ))
    (hadm : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ), P.IsSampleAdmissible ybar)
    (hadm_hat : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ_hat), P.IsSampleAdmissible ybar)
    (Q : H10Dual(D)) (ω : ParamDomain M → ℝ) :
    P.quadratureBilin T_b p hp_mem κ Λ Λ_hat hadm hadm_hat Q ω =
      ∑ yhat ∈ SGrid(p, hp_mem, κ, Λ_hat).attach,
        ω yhat.1 * P.enrichedBilinTerm T_b p hp_mem κ Λ Λ_hat hadm hadm_hat Q yhat.1 yhat.2 := by
  rw [quadratureBilin_def]; refine Finset.sum_congr rfl fun yhat _ ↦ ?_
  rw [enrichedBilinTerm_def]; split_ifs with hy
  · rw [sum_attach_lagrange_kronecker p hp_mem κ Λ hp_inj hy]
  · rfl
/-- Coarse/new-node decomposition of the enriched-grid quadrature sum for
`\Lambda \subseteq \widehat\Lambda`. -/
theorem sum_enrichedBilinTerm_eq_add {Λ Λ_hat : Finset (Fin M → ℕ)} (hΛ : Λ ⊆ Λ_hat)
    (hadm : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ), P.IsSampleAdmissible ybar)
    (hadm_hat : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ_hat), P.IsSampleAdmissible ybar)
    (Q : H10Dual(D)) (ω : ParamDomain M → ℝ) :
    (∑ yhat ∈ SGrid(p, hp_mem, κ, Λ_hat).attach,
        ω yhat.1 * P.enrichedBilinTerm T_b p hp_mem κ Λ Λ_hat hadm hadm_hat Q yhat.1 yhat.2) =
      (∑ ybar ∈ SGrid(p, hp_mem, κ, Λ).attach,
        ω ybar.1 * P.samplewiseBilin ybar.1 (hadm ybar.1 ybar.2)
          (P.samplewiseGalerkin T_b ybar.1 (hadm ybar.1 ybar.2))
          (P.samplewiseLinearGalerkin T_b ybar.1 (hadm ybar.1 ybar.2) Q)) +
      (∑ yhat ∈ (SGrid(p, hp_mem, κ, Λ_hat) \ SGrid(p, hp_mem, κ, Λ)).attach,
        ω yhat.1 * ∑ ybar ∈ SGrid(p, hp_mem, κ, Λ).attach,
          ∑ ybar' ∈ SGrid(p, hp_mem, κ, Λ).attach,
            P.samplewiseBilin yhat.1 (hadm_hat yhat.1 (Finset.mem_sdiff.mp yhat.2).1)
              (P.samplewiseGalerkin T_b ybar.1 (hadm ybar.1 ybar.2))
              (P.samplewiseLinearGalerkin T_b ybar'.1 (hadm ybar'.1 ybar'.2) Q) *
            (lagrangeBasisCont p κ Λ ybar.1 yhat.1 *
              lagrangeBasisCont p κ Λ ybar'.1 yhat.1)) := by
  classical
  let G := SGrid(p, hp_mem, κ, Λ); let G_hat := SGrid(p, hp_mem, κ, Λ_hat)
  have hsub : G ⊆ G_hat := sparseGridOnCube_mono p hp_mem κ hΛ
  let f : ParamDomain M → ℝ := fun yhat ↦ if hy_hat : yhat ∈ G_hat then
    ω yhat * P.enrichedBilinTerm T_b p hp_mem κ Λ Λ_hat hadm hadm_hat Q yhat hy_hat else 0
  have hsum_all : (∑ yhat ∈ G_hat.attach,
      ω yhat.1 * P.enrichedBilinTerm T_b p hp_mem κ Λ Λ_hat hadm hadm_hat Q yhat.1 yhat.2) =
      ∑ yhat ∈ G_hat, f yhat := by
    rw [← Finset.sum_attach G_hat]
    exact Finset.sum_congr rfl fun yhat _ ↦ by dsimp only [f]; simp [yhat.2]
  rw [hsum_all, ← Finset.union_sdiff_of_subset hsub, Finset.sum_union Finset.disjoint_sdiff,
    ← Finset.sum_attach G, ← Finset.sum_attach (G_hat \ G)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun ybar _ ↦ ?_)
    (Finset.sum_congr rfl fun yhat _ ↦ ?_)
  · dsimp only [f]; split_ifs with h1
    · rw [enrichedBilinTerm_def]; split_ifs with h2
      · rfl
      · exact absurd ybar.2 h2
    · exact absurd (hsub ybar.2) h1
  · obtain ⟨hy_hat, hy_not⟩ := Finset.mem_sdiff.mp yhat.2
    dsimp only [f]; split_ifs; rw [enrichedBilinTerm_def]; split_ifs with h2
    · exact absurd h2 hy_not
    · rfl

end GoalComputationAndQuadrature

end ParamEllipticProblem

/-! ### 5. Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

local instance instFactIsBoundedUnitSquareOpensLinearGoal :
    Fact (Bornology.IsBounded (unitSquareOpens : Set Euc2)) := ⟨by
  refine (isBounded_iff_subset_ball (0 : Euc2)).mpr ⟨2, fun x hx ↦ ?_⟩
  rw [unitSquareOpens_coe, FiniteElement.TaylorHood.mem_unitSquareOpen_iff] at hx
  rw [mem_ball_zero_iff]; refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]⟩
private lemma mem_unitSquareOpens_of_coords {x : Euc2}
    (h0 : x.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1) (h1 : x.ofLp 1 ∈ Set.Ioo (0 : ℝ) 1) :
    x ∈ (unitSquareOpens : Set Euc2) := by
  rw [unitSquareOpens_coe, FiniteElement.TaylorHood.mem_unitSquareOpen_iff]; exact ⟨h0, h1⟩
private lemma notMem_frontier_unitSquareOpens {x : Euc2}
    (hx : x ∈ (unitSquareOpens : Set Euc2)) : x ∉ frontier (unitSquareOpens : Set Euc2) :=
  fun hfr ↦ hfr.2 (unitSquareOpens.isOpen.interior_eq.symm ▸ hx)
private lemma midpoint_ofLp_coord (x y : Euc2) (i : Fin 2) :
    (midpoint ℝ x y).ofLp i = (x.ofLp i + y.ofLp i) / 2 := by
  rw [midpoint_eq_smul_add, invOf_eq_inv]; simp [PiLp.smul_apply, PiLp.add_apply]; ring
private lemma lowerTri_two_coord (r c : Fin 2) (k : Fin 3) :
    (FiniteElement.TaylorHood.lowerTri 2 Nat.zero_lt_two r c).points k 0 =
      ((r : ℝ) + if k = 0 then 0 else 1) / 2 ∧
    (FiniteElement.TaylorHood.lowerTri 2 Nat.zero_lt_two r c).points k 1 =
      ((c : ℝ) + if k = 2 then 1 else 0) / 2 := by
  fin_cases k <;> simp [FiniteElement.TaylorHood.lowerTri_points_zero,
    FiniteElement.TaylorHood.lowerTri_points_one, FiniteElement.TaylorHood.lowerTri_points_two,
    FiniteElement.TaylorHood.gridPoint_zero, FiniteElement.TaylorHood.gridPoint_one]
private lemma mem_newInteriorVertices_of_pair (T : SimplicialMesh2D unitSquareOpens)
    {U : Affine.Triangle ℝ Euc2} (hU : U ∈ T.mesh) {x y : Euc2} (hxy : x ≠ y)
    (hsub : ({x, y} : Finset Euc2) ⊆ triVertices U)
    (hmid : midpoint ℝ x y ∈ (unitSquareOpens : Set Euc2)) :
    midpoint ℝ x y ∈ newInteriorVertices T :=
  (mem_newInteriorVertices_iff_exists_edge T).mpr ⟨{x, y},
    T.mem_edges_iff.mpr ⟨U, hU, hsub, Finset.card_pair hxy⟩,
    (Geometry.SimplicialComplex.edgeMidpoint_pair hxy).symm, notMem_frontier_unitSquareOpens hmid⟩
private lemma exists_detail_orth_unit (T : SimplicialMesh2D unitSquareOpens)
    (ξ : newInteriorVertices T) :
    ∃ u : H10(unitSquareOpens),
      u ∈ feSpace (uniformRefine T) ∧ ‖u‖ = 1 ∧ ∀ v ∈ feSpace T, ⟪u, v⟫_ℝ = 0 := by
  let hinner : IsCoercive (innerSL ℝ (E := H10(unitSquareOpens))) := ⟨1, zero_lt_one, fun u ↦ by
    rw [innerSL_apply_apply ℝ, real_inner_self_eq_norm_sq, one_mul, sq]⟩
  have hc : CompleteSpace (feSpace T) :=
    (Submodule.isComplete_of_finiteDimensional (feSpace T)).completeSpace_coe
  let v₀ := fineMidpointHat T ξ; let d := v₀ - hinner.galerkinProjector (feSpace T) v₀
  have hd_mem : d ∈ feSpace (uniformRefine T) :=
    (feSpace (uniformRefine T)).sub_mem (fineMidpointHat_mem_feSpace_uniformRefine T ξ)
      (feSpace_mono (isNVBRefinement_uniformRefine T) (hinner.galerkinProjector_mem (feSpace T) v₀))
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr fun h0 ↦
    fineMidpointHat_ne_zero T ξ (Submodule.disjoint_def.mp (disjoint_feSpace_detailSpace T) v₀
      ((sub_eq_zero.mp h0) ▸ hinner.galerkinProjector_mem (feSpace T) v₀)
      (fineMidpointHat_mem_detailSpace T ξ))
  refine ⟨‖d‖⁻¹ • d, (feSpace (uniformRefine T)).smul_mem _ hd_mem,
    by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne'],
    fun v hv ↦ ?_⟩
  have h0 : ⟪d, v⟫_ℝ = 0 := hinner.apply_sub_galerkinProjector_eq_zero (feSpace T) v₀ hv
  rw [inner_smul_left, RCLike.conj_to_real, h0, mul_zero]
private lemma exists_twoLevel_orthogonal_unit_vectors :
    let T_b := uniformSquareInitialMesh 2 Nat.zero_lt_two
    ∃ (e₀ u₁ u₂ : H10(unitSquareOpens)),
      e₀ ∈ feSpace T_b ∧ 0 < ‖e₀‖ ∧
      u₁ ∈ feSpace (uniformRefine T_b) ∧ ‖u₁‖ = 1 ∧ (∀ v ∈ feSpace T_b, ⟪u₁, v⟫_ℝ = 0) ∧
      ‖u₂‖ = 1 ∧ (∀ v ∈ feSpace (uniformRefine T_b), ⟪u₂, v⟫_ℝ = 0) := by
  classical
  let T_b := uniformSquareInitialMesh 2 Nat.zero_lt_two
  have hmem : ∀ r c : Fin 2,
      FiniteElement.TaylorHood.lowerTri 2 Nat.zero_lt_two r c ∈ T_b.mesh :=
    fun r c ↦ (uniformSquareInitialMesh_mesh 2 Nat.zero_lt_two).symm ▸
      FiniteElement.TaylorHood.lowerTri_mem_uniformTriMesh (N := 2) Nat.zero_lt_two r c
  have hξ₀ := lowerTri_two_coord 1 1 0
  have hξ₀_int : (FiniteElement.TaylorHood.lowerTri 2 Nat.zero_lt_two 1 1).points 0 ∈
      T_b.interiorVertices :=
    (SimplicialMesh2D.mem_interiorVertices_iff T_b).mpr
      ⟨T_b.mem_vertices_iff.mpr ⟨_, hmem 1 1, mem_triVertices_iff.mpr ⟨0, rfl⟩⟩,
       notMem_frontier_unitSquareOpens (mem_unitSquareOpens_of_coords
        (by rw [hξ₀.1]; norm_num) (by rw [hξ₀.2]; norm_num))⟩
  let U₀ := FiniteElement.TaylorHood.lowerTri 2 Nat.zero_lt_two 0 0
  let a₀ : Euc2 := U₀.points 2; let b₀ : Euc2 := U₀.points 0
  have ha₀ : a₀.ofLp 0 = 1 / 2 ∧ a₀.ofLp 1 = 1 / 2 :=
    ⟨(lowerTri_two_coord 0 0 2).1.trans (by norm_num),
     (lowerTri_two_coord 0 0 2).2.trans (by norm_num)⟩
  have hb₀ : b₀.ofLp 0 = 0 ∧ b₀.ofLp 1 = 0 :=
    ⟨(lowerTri_two_coord 0 0 0).1.trans (by norm_num),
     (lowerTri_two_coord 0 0 0).2.trans (by norm_num)⟩
  have hab₀_ne : a₀ ≠ b₀ := fun h ↦ by linarith [congrArg (fun z : Euc2 ↦ z.ofLp 0) h]
  have hab₀_sub : ({a₀, b₀} : Finset Euc2) ⊆ triVertices U₀ :=
    Finset.insert_subset (mem_triVertices_iff.mpr ⟨2, rfl⟩)
      (Finset.singleton_subset_iff.mpr (mem_triVertices_iff.mpr ⟨0, rfl⟩))
  let ξ₁ : Euc2 := midpoint ℝ a₀ b₀
  have hξ₁ : ξ₁.ofLp 0 = 1 / 4 ∧ ξ₁.ofLp 1 = 1 / 4 := by
    rw [midpoint_ofLp_coord, midpoint_ofLp_coord, ha₀.1, ha₀.2, hb₀.1, hb₀.2]; norm_num
  have hξ₁_mem := mem_newInteriorVertices_of_pair T_b (hmem 0 0) hab₀_ne hab₀_sub
    (mem_unitSquareOpens_of_coords (by rw [hξ₁.1]; norm_num) (by rw [hξ₁.2]; norm_num))
  obtain ⟨U₁, hU₁_leaf, _, _, ha₀_U₁, hξ₁_U₁, _, _⟩ :=
    exists_uniformRefine_edge_children U₀ hab₀_ne hab₀_sub
  have haξ_ne : a₀ ≠ ξ₁ := fun h ↦ by linarith [congrArg (fun z : Euc2 ↦ z.ofLp 0) h]
  have hξ₂_mem := mem_newInteriorVertices_of_pair (uniformRefine T_b)
    ((mem_uniformRefine_mesh_iff T_b).mpr ⟨U₀, hmem 0 0, hU₁_leaf⟩) haξ_ne
    (Finset.insert_subset ha₀_U₁ (Finset.singleton_subset_iff.mpr hξ₁_U₁))
    (mem_unitSquareOpens_of_coords (by rw [midpoint_ofLp_coord, ha₀.1, hξ₁.1]; norm_num)
      (by rw [midpoint_ofLp_coord, ha₀.2, hξ₁.2]; norm_num))
  obtain ⟨u₁, hu₁_mem, hu₁_norm, hu₁_orth⟩ := exists_detail_orth_unit T_b ⟨ξ₁, hξ₁_mem⟩
  obtain ⟨u₂, _, hu₂_norm, hu₂_orth⟩ :=
    exists_detail_orth_unit (uniformRefine T_b) ⟨midpoint ℝ a₀ ξ₁, hξ₂_mem⟩
  exact ⟨hatBasis T_b ⟨_, hξ₀_int⟩, u₁, u₂,
    by rw [feSpace_def]; exact Submodule.subset_span ⟨⟨_, hξ₀_int⟩, rfl⟩,
    norm_hatBasis_pos T_b ⟨_, hξ₀_int⟩, hu₁_mem, hu₁_norm, hu₁_orth, hu₂_norm, hu₂_orth⟩
private abbrev iccPt (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1 := by norm_num) :
    Set.Icc (-1 : ℝ) 1 := ⟨x, hx⟩
private def halfQuarterMeasure (p0 p1 p2 : Set.Icc (-1 : ℝ) 1) : Measure (Set.Icc (-1 : ℝ) 1) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac p0 + (4 : ℝ≥0∞)⁻¹ • Measure.dirac p1 +
    (4 : ℝ≥0∞)⁻¹ • Measure.dirac p2
private lemma isProbabilityMeasure_halfQuarterMeasure (p0 p1 p2 : Set.Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (halfQuarterMeasure p0 p1 p2) := ⟨by
  have hsum : (2 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = 1 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
      add_assoc, ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
      one_mul, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  simp only [halfQuarterMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, hsum]⟩
private lemma halfQuarterMeasure_pos (p0 p1 p2 q : Set.Icc (-1 : ℝ) 1)
    (hq : q = p0 ∨ q = p1 ∨ q = p2) : 0 < halfQuarterMeasure p0 p1 p2 {q} := by
  simp only [halfQuarterMeasure, add_apply, smul_apply, smul_eq_mul]
  have hpos : ∀ {d : ℝ≥0∞}, d ≠ ∞ → 0 < d⁻¹ * Measure.dirac q {q} := fun hd ↦ by
    rw [Measure.dirac_apply' q (MeasurableSet.singleton q), Set.indicator_of_mem rfl,
      Pi.one_apply, mul_one]; exact ENNReal.inv_pos.mpr hd
  rcases hq with rfl | rfl | rfl
  · exact lt_of_lt_of_le (hpos (by norm_num)) (le_self_add.trans le_self_add)
  · exact lt_of_lt_of_le (hpos (by norm_num)) (le_add_self.trans le_self_add)
  · exact lt_of_lt_of_le (hpos (by norm_num)) le_add_self
private lemma integral_halfQuarterMeasure (p0 p1 p2 : Set.Icc (-1 : ℝ) 1)
    (g : Set.Icc (-1 : ℝ) 1 → ℝ) :
    ∫ t, g t ∂halfQuarterMeasure p0 p1 p2 =
      (1 / 2 : ℝ) * g p0 + (1 / 4 : ℝ) * g p1 + (1 / 4 : ℝ) * g p2 := by
  have hd : ∀ (d : ℝ≥0∞) (q : Set.Icc (-1 : ℝ) 1), d ≠ ∞ →
      Integrable g (d • Measure.dirac q) :=
    fun _ _ hd ↦ (integrable_dirac (by simp)).smul_measure hd
  have h2t : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have h4t : (4 : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  dsimp only [halfQuarterMeasure]
  rw [integral_add_measure ((hd _ _ h2t).add_measure (hd _ _ h4t)) (hd _ _ h4t),
    integral_add_measure (hd _ _ h2t) (hd _ _ h4t), integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; norm_num
private def diagAffineProblem (M : ℕ) [NeZero M] (c₁ : ℝ) (hc₁ : |c₁| ≤ 1)
    (p0 p1 p2 : Set.Icc (-1 : ℝ) 1) (w_u : H10(unitSquareOpens)) :
    ParamEllipticProblem unitSquareOpens M :=
  { π_m := fun _ ↦ halfQuarterMeasure p0 p1 p2,
    instProb := fun _ ↦ isProbabilityMeasure_halfQuarterMeasure p0 p1 p2,
    a := fun _ y ↦ 2 + c₁ * (y 0 : ℝ),
    a_measurable := (by fun_prop : Continuous (Function.uncurry
      fun (_ : Euc2) (y : ParamDomain M) ↦ 2 + c₁ * (y 0 : ℝ))).aestronglyMeasurable,
    aMin := 1, aMax := 3, aMin_pos := zero_lt_one, aMin_le_aMax := by norm_num,
    a_bounds_ae := Eventually.of_forall fun y ↦ Eventually.of_forall fun _ ↦ by
      have hy := abs_le.mp ((abs_mul c₁ (y 0 : ℝ)).trans_le
        (mul_le_mul hc₁ (abs_le.mpr (y 0).2) (abs_nonneg _) zero_le_one))
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩,
    F := InnerProductSpace.toDual ℝ H10(unitSquareOpens) w_u }
private lemma diagAffineProblem_isSampleAdmissible {M : ℕ} [NeZero M] {c₁ : ℝ}
    (hc₁ : |c₁| ≤ 1) (p0 p1 p2 : Set.Icc (-1 : ℝ) 1) (w_u : H10(unitSquareOpens))
    (y : ParamDomain M) (hy : ∀ m : Fin M, y m = p0 ∨ y m = p1 ∨ y m = p2) :
    (diagAffineProblem M c₁ hc₁ p0 p1 p2 w_u).IsSampleAdmissible y := by
  by_contra hnot
  have := isProbabilityMeasure_halfQuarterMeasure p0 p1 p2
  have h0 := measure_mono_null (Set.singleton_subset_iff.mpr hnot)
    (ae_iff.mp (diagAffineProblem M c₁ hc₁ p0 p1 p2 w_u).ae_isSampleAdmissible)
  rw [paramMeasure_def] at h0
  change (Measure.pi fun _ : Fin M ↦ halfQuarterMeasure p0 p1 p2) {y} = 0 at h0
  rw [Measure.pi_singleton] at h0
  exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ (halfQuarterMeasure_pos p0 p1 p2 _ (hy m)).ne') h0
private lemma integral_halfQuarter_eval_zero {M : ℕ} [NeZero M] (p0 p1 p2 : Set.Icc (-1 : ℝ) 1)
    (P : ParamEllipticProblem unitSquareOpens M)
    (hπ : P.π_m = fun _ ↦ halfQuarterMeasure p0 p1 p2)
    (g : Set.Icc (-1 : ℝ) 1 → ℝ) (hg : Continuous g) :
    ∫ y : ParamDomain M, g (y 0) ∂paramMeasure P.π_m =
      (1 / 2 : ℝ) * g p0 + (1 / 4 : ℝ) * g p1 + (1 / 4 : ℝ) * g p2 := by
  have := isProbabilityMeasure_halfQuarterMeasure p0 p1 p2
  rw [hπ, paramMeasure_def]
  have hmp := measurePreserving_eval (fun _ : Fin M ↦ halfQuarterMeasure p0 p1 p2) (0 : Fin M)
  rw [← integral_map (measurable_pi_apply (0 : Fin M)).aemeasurable
    (hmp.map_eq ▸ hg.aestronglyMeasurable), hmp.map_eq, integral_halfQuarterMeasure]
private lemma combinedLinearDual_self
    {D : Opens Euc2} [Fact (Bornology.IsBounded (D : Set Euc2))] {M : ℕ}
    (P : ParamEllipticProblem D M) : P.combinedLinearDual P.F = P.combinedSolution :=
  (P.eq_combinedLinearDual P.F fun v ↦ (P.combinedBilin_symm v P.combinedSolution).trans
    ((P.combinedBilin_combinedSolution_eq v).trans
      (by rw [P.combinedRHS_apply, linearGoalFunctional_apply, goalFunctional_def]))).symm
private lemma samplewise_const_coeff_solutions {M : ℕ}
    (P : ParamEllipticProblem unitSquareOpens M) (T_b : SimplicialMesh2D unitSquareOpens)
    (e₀ u₁ u₂ : H10(unitSquareOpens)) (he₀ : e₀ ∈ feSpace T_b)
    (hu₁ : u₁ ∈ feSpace (uniformRefine T_b)) (hu₁_orth : ∀ v ∈ feSpace T_b, ⟪u₁, v⟫_ℝ = 0)
    (hu₂_orth : ∀ v ∈ feSpace (uniformRefine T_b), ⟪u₂, v⟫_ℝ = 0)
    (hF : P.F = InnerProductSpace.toDual ℝ H10(unitSquareOpens) (e₀ + (10 : ℝ) • u₁ + u₂))
    (y : ParamDomain M) (hy : P.IsSampleAdmissible y) {c : ℝ} (hc_pos : 0 < c)
    (ha_y : ∀ x : Euc2, P.a x y = c) :
    P.samplewiseSolution y hy = c⁻¹ • (e₀ + (10 : ℝ) • u₁ + u₂) ∧
    (P.samplewiseGalerkin T_b y hy : H10(unitSquareOpens)) = c⁻¹ • e₀ ∧
    (P.enhancedSamplewiseGalerkin T_b y hy : H10(unitSquareOpens)) =
      c⁻¹ • (e₀ + (10 : ℝ) • u₁) := by
  have hbilin_c : ∀ w v : H10(unitSquareOpens), P.samplewiseBilin y hy w v = c * ⟪w, v⟫_ℝ :=
    fun w v ↦ by
      rw [P.samplewiseBilin_apply, dirichletH10_inner_eq_integral, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [ha_y x])
  have hgal : ∀ (T : SimplicialMesh2D unitSquareOpens) (w : H10(unitSquareOpens)),
      w ∈ feSpace T → (∀ v ∈ feSpace T, ⟪e₀ + (10 : ℝ) • u₁ + u₂, v⟫_ℝ = ⟪w, v⟫_ℝ) →
      (P.samplewiseGalerkin T y hy : H10(unitSquareOpens)) = c⁻¹ • w := fun T w hw horth ↦
    (congrArg Subtype.val (P.eq_samplewiseGalerkin T y hy
      (u := ⟨c⁻¹ • w, (feSpace T).smul_mem _ hw⟩) fun v hv ↦ by
        rw [hbilin_c, inner_smul_left, RCLike.conj_to_real, mul_inv_cancel_left₀ hc_pos.ne', hF,
          InnerProductSpace.toDual_apply_apply, horth v hv])).symm
  refine ⟨(P.eq_samplewiseSolution y hy fun v ↦ by
      rw [hbilin_c, inner_smul_left, RCLike.conj_to_real, mul_inv_cancel_left₀ hc_pos.ne', hF]; rfl
    ).symm,
    hgal T_b e₀ he₀ fun v hv ↦ by
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hu₁_orth v hv,
        hu₂_orth v (feSpace_mono (isNVBRefinement_uniformRefine T_b) hv)]; ring, ?_⟩
  rw [P.enhancedSamplewiseGalerkin_eq_of, P.enhancedSamplewiseGalerkinOf_def,
    ← P.samplewiseGalerkin_eq_samplewiseGalerkinOf]
  exact hgal (uniformRefine T_b) (e₀ + (10 : ℝ) • u₁)
    ((feSpace (uniformRefine T_b)).add_mem (feSpace_mono (isNVBRefinement_uniformRefine T_b) he₀)
      ((feSpace (uniformRefine T_b)).smul_mem _ hu₁))
    fun v hv ↦ by simp only [inner_add_left, hu₂_orth v hv, add_zero]
private lemma sparseGridOnCube_singleton_one_facts {M : ℕ}
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (hp_inj : ∀ m, Function.Injective (p m)) (hp0 : ∀ m, p m 0 = 0)
    (Λ : Finset (Fin M → ℕ)) (hΛ : Λ = {unitMultiIndex M})
    (y₀ : ParamDomain M) (hy₀ : ∀ m, y₀ m = iccPt 0) :
    y₀ ∈ SGrid(p, hp_mem, ccNodeCount, Λ) ∧ SGrid(p, hp_mem, ccNodeCount, Λ) = {y₀} ∧
      lagrangeBasisCont p ccNodeCount Λ y₀ = 1 := by
  classical
  subst hΛ
  have hy₀_mem : y₀ ∈ SGrid(p, hp_mem, ccNodeCount, {unitMultiIndex M}) :=
    mem_sparseGridOnCube_iff.mpr ⟨unitMultiIndex M, Finset.mem_singleton_self _, fun m ↦
      ⟨0, by simp [unitMultiIndex_apply, ccNodeCount_one], by rw [hp0 m, hy₀ m]⟩⟩
  have hy₀_sub : SGrid(p, hp_mem, ccNodeCount, {unitMultiIndex M}) = {y₀} :=
    (Finset.card_eq_one.mp (card_sparseGridOnCube_singleton_one hp_mem hp_inj
      ccNodeCount_one)).elim fun z hz ↦ by
      have hzy₀ := Finset.mem_singleton.mp (hz ▸ hy₀_mem); rwa [← hzy₀] at hz
  have h0box : (0 : Fin M → ℕ) ∈ boxExpansion ccNodeCount {unitMultiIndex M} :=
    (boxExpansion_singleton_one ccNodeCount_one).symm ▸ Finset.mem_singleton_self _
  have hsum := sum_lagrangeBasisCont_eq_one hp_mem hp_inj h0box
  rw [hy₀_sub, Finset.sum_singleton] at hsum
  exact ⟨hy₀_mem, hy₀_sub, hsum⟩
private lemma scSolution_singleton_one_ae_eq {M : ℕ}
    (P : ParamEllipticProblem unitSquareOpens M) (T : SimplicialMesh2D unitSquareOpens)
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (hp_inj : ∀ m, Function.Injective (p m)) (hp0 : ∀ m, p m 0 = 0)
    (hadm : ∀ ybar ∈ SGrid(p, hp_mem, ccNodeCount, {unitMultiIndex M}), P.IsSampleAdmissible ybar)
    (y₀ : ParamDomain M) (hy₀ : ∀ m, y₀ m = iccPt 0) :
    let hy₀_mem := (sparseGridOnCube_singleton_one_facts p hp_mem hp_inj hp0 _ rfl y₀ hy₀).1
    (P.scSolution T p hp_mem ccNodeCount {unitMultiIndex M} hadm :
        ParamDomain M → H10(unitSquareOpens)) =ᵐ[paramMeasure P.π_m]
      fun _ ↦ (P.samplewiseGalerkin T y₀ (hadm y₀ hy₀_mem) : H10(unitSquareOpens)) := by
  obtain ⟨hy₀_mem, hy₀_sub, hL_y₀⟩ :=
    sparseGridOnCube_singleton_one_facts p hp_mem hp_inj hp0 _ rfl y₀ hy₀
  refine (P.scSolution_ae_eq_cont T p hp_mem ccNodeCount _ hadm).mono fun y hy ↦ hy.trans ?_
  rw [P.scSolutionCont_eq_scSolutionContOf, P.scSolutionContOf_apply_eq_sum,
    Finset.sum_eq_single_of_mem ⟨y₀, hy₀_mem⟩ (Finset.mem_attach _ _) fun z _ hne ↦
      absurd (Subtype.ext (Finset.mem_singleton.mp (hy₀_sub ▸ z.2))) hne]
  simp only [hL_y₀, ContinuousMap.one_apply, one_smul,
    ← P.samplewiseGalerkin_eq_samplewiseGalerkinOf]
private lemma scSolution_eq_zero_of_samplewise_zero {M : ℕ}
    (P : ParamEllipticProblem unitSquareOpens M) (T : SimplicialMesh2D unitSquareOpens)
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (κ : ℕ → ℕ)
    (Λ : Finset (Fin M → ℕ))
    (hadm : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ), P.IsSampleAdmissible ybar)
    (h0 : ∀ ybar (hy : ybar ∈ SGrid(p, hp_mem, κ, Λ)),
      (P.samplewiseGalerkin T ybar (hadm ybar hy) : H10(unitSquareOpens)) = 0) :
    P.scSolution T p hp_mem κ Λ hadm = 0 := by
  have hcont : P.scSolutionCont T p hp_mem κ Λ hadm = 0 := ContinuousMap.ext fun y ↦ by
    rw [P.scSolutionCont_eq_scSolutionContOf, P.scSolutionContOf_apply_eq_sum]
    exact Finset.sum_eq_zero fun ybar _ ↦ by
      rw [← P.samplewiseGalerkin_eq_samplewiseGalerkinOf, h0 ybar.1 ybar.2, smul_zero]
  refine Lp.ext ((P.scSolution_ae_eq_cont T p hp_mem κ Λ hadm).trans ?_)
  filter_upwards [Lp.coeFn_zero H10(unitSquareOpens) 2 (paramMeasure P.π_m)] with y hz
  rw [hcont, ContinuousMap.zero_apply, hz, Pi.zero_apply]

/-- Non-vanishing of the SC-FEM correction term: on `unitSquareOpens` with `M = 1` and
`Λ = {unitMultiIndex 1}`, there exist a nonconstant affine `ParamEllipticProblem`, a conforming
mesh `T_b`, and a nonzero linear goal functional `Q` such that
`ℬ(u - u_\bullet^{SC}, z_\bullet^{SC}) \ne 0`. -/
theorem exists_correction_term_ne_zero :
    ∃ (P : ParamEllipticProblem unitSquareOpens 1) (T_b : SimplicialMesh2D unitSquareOpens)
      (hadm : ∀ ybar ∈ SGrid((fun _ ↦ ccDoubleSeq), (fun _ ↦ ccDoubleSeq_mem_Icc),
        ccNodeCount, ({unitMultiIndex 1} : Finset (Fin 1 → ℕ))), P.IsSampleAdmissible ybar)
      (Q : H10Dual(unitSquareOpens)),
      let p1 : Fin 1 → ℕ → ℝ := fun _ ↦ ccDoubleSeq
      let hp1 : ∀ m k, p1 m k ∈ Set.Icc (-1 : ℝ) 1 := fun _ ↦ ccDoubleSeq_mem_Icc
      let Λ := ({unitMultiIndex 1} : Finset (Fin 1 → ℕ))
      P.combinedBilin (P.combinedSolution - P.scSolution T_b p1 hp1 ccNodeCount Λ hadm)
        (P.dualSCSolution T_b p1 hp1 ccNodeCount Λ hadm Q) ≠ 0 := by
  classical
  let T_b := uniformSquareInitialMesh 2 Nat.zero_lt_two
  obtain ⟨e₀, _, _, he₀_mem, he₀_pos, _, _, _, _, _⟩ := exists_twoLevel_orthogonal_unit_vectors
  let P := diagAffineProblem 1 1 (by norm_num) (iccPt 0) (iccPt (-1)) (iccPt (-1)) e₀
  let Λ : Finset (Fin 1 → ℕ) := {unitMultiIndex 1}
  let p1 : Fin 1 → ℕ → ℝ := fun _ ↦ ccDoubleSeq
  let hp1 : ∀ m k, p1 m k ∈ Set.Icc (-1 : ℝ) 1 := fun _ ↦ ccDoubleSeq_mem_Icc
  let y₀ : ParamDomain 1 := fun _ ↦ iccPt 0
  obtain ⟨hy₀_mem, hy₀_sub, _⟩ := sparseGridOnCube_singleton_one_facts p1 hp1
    (fun _ ↦ injective_ccDoubleSeq) (fun _ ↦ ccDoubleSeq_zero) Λ rfl y₀ (fun _ ↦ rfl)
  have hadm : ∀ ybar ∈ SGrid(p1, hp1, ccNodeCount, Λ), P.IsSampleAdmissible ybar :=
    fun y hy ↦ diagAffineProblem_isSampleAdmissible (by norm_num) _ _ _ e₀ y
      fun m ↦ Or.inl (congrFun (Finset.mem_singleton.mp (hy₀_sub ▸ hy)) m)
  have hgal_y₀ : (P.samplewiseGalerkin T_b y₀ (hadm y₀ hy₀_mem) : H10(unitSquareOpens)) =
      (2 : ℝ)⁻¹ • e₀ :=
    (samplewise_const_coeff_solutions P T_b e₀ 0 0 he₀_mem (feSpace _).zero_mem (by simp) (by simp)
      (by simp [P, diagAffineProblem]) y₀ (hadm y₀ hy₀_mem) (by norm_num : (0 : ℝ) < 2)
      (fun _ ↦ by simp [P, diagAffineProblem, y₀, iccPt])).2.1
  let u_sc := P.scSolution T_b p1 hp1 ccNodeCount Λ hadm
  have hu_ae : (u_sc : ParamDomain 1 → H10(unitSquareOpens)) =ᵐ[paramMeasure P.π_m]
      fun _ ↦ (2 : ℝ)⁻¹ • e₀ :=
    (scSolution_singleton_one_ae_eq P T_b p1 hp1 (fun _ ↦ injective_ccDoubleSeq)
      (fun _ ↦ ccDoubleSeq_zero) hadm y₀ (fun _ ↦ rfl)).mono fun _ hy ↦ hy.trans hgal_y₀
  have hRHS : P.combinedRHS u_sc = (1 / 2 : ℝ) * ‖e₀‖ ^ 2 := by
    have hae : (fun y ↦ P.F (u_sc y)) =ᵐ[paramMeasure P.π_m] fun _ ↦ (1 / 2 : ℝ) * ‖e₀‖ ^ 2 :=
      hu_ae.mono fun y hy ↦ by
        dsimp only; rw [hy]; change (InnerProductSpace.toDual ℝ H10(unitSquareOpens) e₀) _ = _
        rw [map_smul, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]; ring
    rw [P.combinedRHS_apply, integral_congr_ae hae, integral_const, smul_eq_mul,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  have hB : P.combinedBilin u_sc u_sc = (3 / 8 : ℝ) * ‖e₀‖ ^ 2 := by
    have hae : (fun y ↦ ∫ x in unitSquareOpens, P.a x y *
          ⟪gradientₗᵢ unitSquareOpens (u_sc y) x,
            gradientₗᵢ unitSquareOpens (u_sc y) x⟫_ℝ ∂volume) =ᵐ[paramMeasure P.π_m]
        fun y ↦ (2 + (y 0 : ℝ)) * ((1 / 4 : ℝ) * ‖e₀‖ ^ 2) := hu_ae.mono fun y hy ↦ by
      dsimp only; rw [hy]
      have ha_eq : ∀ x : Euc2, P.a x y = 2 + (y 0 : ℝ) := fun _ ↦ by simp [P, diagAffineProblem]
      simp_rw [ha_eq]; rw [integral_const_mul, ← dirichletH10_inner_eq_integral,
        real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
    rw [P.combinedBilin_apply_eq_integral u_sc u_sc, integral_congr_ae hae, integral_mul_const,
      integral_halfQuarter_eval_zero (iccPt 0) (iccPt (-1)) (iccPt (-1)) P rfl
        (fun t ↦ 2 + (t : ℝ)) (by fun_prop)]; ring
  refine ⟨P, T_b, hadm, P.F, ?_⟩
  change P.combinedBilin (P.combinedSolution - u_sc)
    (P.dualSCSolution T_b p1 hp1 ccNodeCount Λ hadm P.F) ≠ 0
  rw [P.dualSCSolution_def, ← P.scSolution_eq_scSolutionOf T_b p1 hp1 ccNodeCount Λ hadm,
    P.combinedBilin_combinedSolution_sub_eq u_sc u_sc, hRHS, hB]
  exact (sub_pos.mpr (by nlinarith [sq_pos_of_pos he₀_pos])).ne'

/-- **Joint Non-Vacuity Witness for Linear Goal-Oriented Error Estimation**: on `(0, 1)^2` with
`uniformSquareInitialMesh 2`, `M = 2`, nonconstant affine diffusion coefficient `a`, and
`qSat_u = qSat_z = 1 / 2`, admissibility, 1D node injectivity, primal and dual saturation
assumptions, strict positivity of primal/dual/goal errors and error estimates, and both
`\eqref{eq:goal:error:estimate}` and `\eqref{eq:err:indicators:dual}` hold simultaneously. -/
theorem exists_nontrivial_linearGoalError_le :
    ∃ (P : ParamEllipticProblem unitSquareOpens 2) (T_b : SimplicialMesh2D unitSquareOpens)
      (hadm_hat : ∀ ybar ∈ SGrid((fun _ ↦ ccDoubleSeq), (fun _ ↦ ccDoubleSeq_mem_Icc),
        ccNodeCount, ({unitMultiIndex 2} ∪ reducedMargin {unitMultiIndex 2})),
        P.IsSampleAdmissible ybar)
      (Q : H10Dual(unitSquareOpens)),
      let pCC : Fin 2 → ℕ → ℝ := fun _ ↦ ccDoubleSeq
      let hpCC : ∀ m k, pCC m k ∈ Set.Icc (-1 : ℝ) 1 := fun _ ↦ ccDoubleSeq_mem_Icc
      let Λ := ({unitMultiIndex 2} : Finset (Fin 2 → ℕ))
      let hadm := P.restrictAdm pCC hpCC ccNodeCount Λ hadm_hat
      let u_sc := P.scSolution T_b pCC hpCC ccNodeCount Λ hadm
      let u_hat := P.enhancedSCSolution T_b pCC hpCC ccNodeCount Λ hadm_hat
      let z_sc := P.dualSCSolution T_b pCC hpCC ccNodeCount Λ hadm Q
      let z_hat := P.enhancedDualSCSolution T_b pCC hpCC ccNodeCount Λ hadm_hat Q
      (∀ m : Fin 2, Function.Injective (pCC m)) ∧
      (∃ y₁ y₂ : ParamDomain 2, ∃ x ∈ (unitSquareOpens : Set Euc2), P.a x y₁ ≠ P.a x y₂) ∧
      0 < ‖P.combinedSolution - u_sc‖ ∧
      0 < ‖P.combinedLinearDual Q - z_sc‖ ∧
      0 < |linGoal(paramMeasure P.π_m, Q) P.combinedSolution -
        P.correctedLinearGoal Q u_sc z_sc| ∧
      0 < P.spatialEstimate T_b pCC hpCC ccNodeCount Λ hadm +
        P.paramEstimate T_b pCC hpCC ccNodeCount Λ hadm_hat ∧
      0 < P.dualSpatialEstimate T_b pCC hpCC ccNodeCount Λ hadm Q +
        P.dualParamEstimate T_b pCC hpCC ccNodeCount Λ hadm_hat Q ∧
      SatisfiesSaturation P.combinedSolution u_sc u_hat (1 / 2) ∧
      SatisfiesSaturation (P.combinedLinearDual Q) z_sc z_hat (1 / 2) ∧
      |linGoal(paramMeasure P.π_m, Q) P.combinedSolution -
          P.correctedLinearGoal Q u_sc z_sc| ≤
        linearGoalErrorConst P.aMax (1 / 2) (1 / 2) *
          (P.spatialEstimate T_b pCC hpCC ccNodeCount Λ hadm +
            P.paramEstimate T_b pCC hpCC ccNodeCount Λ hadm_hat) *
          (P.dualSpatialEstimate T_b pCC hpCC ccNodeCount Λ hadm Q +
            P.dualParamEstimate T_b pCC hpCC ccNodeCount Λ hadm_hat Q) ∧
      P.dualSpatialEstimate T_b pCC hpCC ccNodeCount Λ hadm Q ≤
        (twoLevelMeshConst T_b / P.aMin) *
          P.cumulDualSpatialIndicator T_b pCC hpCC ccNodeCount Λ hadm Q ∧
      P.dualParamEstimate T_b pCC hpCC ccNodeCount Λ hadm_hat Q ≤
        P.cumulDualParamIndicator T_b pCC hpCC ccNodeCount Λ hadm_hat Q := by
  classical
  let T_b := uniformSquareInitialMesh 2 Nat.zero_lt_two
  obtain ⟨_, u₁, u₂, _, _, hu₁_mem, hu₁_norm, hu₁_orth, hu₂_norm, hu₂_orth⟩ :=
    exists_twoLevel_orthogonal_unit_vectors
  let w_u : H10(unitSquareOpens) := (0 : H10(unitSquareOpens)) + (10 : ℝ) • u₁ + u₂
  let P := diagAffineProblem 2 (1 / 2) (by norm_num) (iccPt 0) (iccPt (-1)) (iccPt 1) w_u
  let Λ : Finset (Fin 2 → ℕ) := {unitMultiIndex 2}; let y00 : ParamDomain 2 := fun _ ↦ iccPt 0
  let pCC : Fin 2 → ℕ → ℝ := fun _ ↦ ccDoubleSeq
  let hpCC : ∀ m k, pCC m k ∈ Set.Icc (-1 : ℝ) 1 := fun _ ↦ ccDoubleSeq_mem_Icc
  have hadm_hat : ∀ ybar ∈ SGrid(pCC, hpCC, ccNodeCount, Λ ∪ reducedMargin Λ),
      P.IsSampleAdmissible ybar := fun y hy ↦ by
    obtain ⟨ν, hν, hcoord⟩ := mem_sparseGridOnCube_iff.mp hy
    refine diagAffineProblem_isSampleAdmissible (by norm_num) _ _ _ w_u y fun m ↦ ?_
    obtain ⟨j, hj, hjeq⟩ := hcoord m
    have hνm : ν m ≤ 2 := by
      rcases Finset.mem_union.mp hν with h1 | h2
      · rw [Finset.mem_singleton.mp h1, unitMultiIndex_apply]; omega
      · obtain ⟨m₀, _, hm₀⟩ := ((mem_margin_iff fun μ hμ k ↦ by
            rw [Finset.mem_singleton.mp hμ, unitMultiIndex_apply]).mp
          (reducedMargin_subset_margin Λ h2)).2.2
        have heq := congr_fun (Finset.mem_singleton.mp hm₀) m; rw [unitMultiIndex_apply] at heq
        by_cases h : m = m₀ <;> [subst h; skip] <;> simp_all
    have hcc_le : ccNodeCount (ν m) ≤ 3 :=
      (((isNodeCountFun_iff ccNodeCount).mp isNodeCountFun_ccNodeCount).1.monotone hνm).trans
        (ccNodeCount_of_two_le le_rfl).le
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact Or.inl (Subtype.ext (hjeq.symm.trans ccDoubleSeq_zero))
    · exact Or.inr (Or.inl (Subtype.ext (hjeq.symm.trans ccDoubleSeq_one)))
    · exact Or.inr (Or.inr (Subtype.ext (hjeq.symm.trans ccDoubleSeq_two)))
  let hadm := P.restrictAdm pCC hpCC ccNodeCount Λ hadm_hat
  let u_sc := P.scSolution T_b pCC hpCC ccNodeCount Λ hadm
  let u_hat := P.enhancedSCSolution T_b pCC hpCC ccNodeCount Λ hadm_hat
  let z_sc := P.dualSCSolution T_b pCC hpCC ccNodeCount Λ hadm P.F
  let z_hat := P.enhancedDualSCSolution T_b pCC hpCC ccNodeCount Λ hadm_hat P.F
  let c : Set.Icc (-1 : ℝ) 1 → ℝ := fun t ↦ 2 + (1 / 2 : ℝ) * (t : ℝ)
  have hc_pos : ∀ t : Set.Icc (-1 : ℝ) 1, 0 < c t := fun t ↦ by dsimp only [c]; linarith [t.2.1]
  have hsol_all : ∀ (y : ParamDomain 2) (hy : P.IsSampleAdmissible y),
      P.samplewiseSolution y hy = (c (y 0))⁻¹ • w_u ∧
      (P.samplewiseGalerkin T_b y hy : H10(unitSquareOpens)) = 0 ∧
      (P.enhancedSamplewiseGalerkin T_b y hy : H10(unitSquareOpens)) =
        (c (y 0))⁻¹ • ((10 : ℝ) • u₁) := fun y hy ↦ by
    have h := samplewise_const_coeff_solutions P T_b 0 u₁ u₂ (feSpace T_b).zero_mem
      hu₁_mem hu₁_orth hu₂_orth rfl y hy (hc_pos (y 0)) (fun _ ↦ rfl)
    rwa [smul_zero, zero_add, show (10 : ℝ) • u₁ + u₂ = w_u by simp [w_u]] at h
  have hu_sc_zero : u_sc = 0 := scSolution_eq_zero_of_samplewise_zero P T_b pCC hpCC ccNodeCount
    Λ hadm fun ybar hybar ↦ (hsol_all ybar (hadm ybar hybar)).2.1
  have hu_hat_eq : u_hat = P.scSolution (uniformRefine T_b) pCC hpCC ccNodeCount Λ hadm := by
    have h0 := scSolution_eq_zero_of_samplewise_zero P T_b pCC hpCC ccNodeCount
      (Λ ∪ reducedMargin Λ) hadm_hat fun y hy ↦ (hsol_all y (hadm_hat y hy)).2.1
    rw [show u_hat = P.enhancedSCSolution T_b pCC hpCC ccNodeCount Λ hadm_hat from rfl,
      P.enhancedSCSolution_eq, h0]; simp [u_sc, hu_sc_zero]
  have hu_hat_ae : (u_hat : ParamDomain 2 → H10(unitSquareOpens)) =ᵐ[paramMeasure P.π_m]
      (fun _ ↦ (5 : ℝ) • u₁) := by
    have hy00 := (sparseGridOnCube_singleton_one_facts pCC hpCC
      (fun _ ↦ injective_ccDoubleSeq) (fun _ ↦ ccDoubleSeq_zero) Λ rfl y00 (fun _ ↦ rfl)).1
    rw [hu_hat_eq]
    refine (scSolution_singleton_one_ae_eq P (uniformRefine T_b) pCC hpCC
      (fun _ ↦ injective_ccDoubleSeq) (fun _ ↦ ccDoubleSeq_zero) hadm y00
      (fun _ ↦ rfl)).mono fun y hy ↦ hy.trans ?_
    have h00 := (hsol_all y00 (hadm y00 hy00)).2.2
    rw [P.enhancedSamplewiseGalerkin_eq_of, P.enhancedSamplewiseGalerkinOf_def,
      ← P.samplewiseGalerkin_eq_samplewiseGalerkinOf] at h00
    rw [h00, smul_smul]; refine congrArg (· • u₁) ?_; dsimp only [c, y00, iccPt]; norm_num
  have hu_sc_ae : (u_sc : ParamDomain 2 → H10(unitSquareOpens)) =ᵐ[paramMeasure P.π_m]
      (fun _ ↦ (0 : ℝ) • u₁) :=
    (hu_sc_zero ▸ Lp.coeFn_zero H10(unitSquareOpens) 2 (paramMeasure P.π_m)).mono fun _ hy ↦ by
      rw [hy, Pi.zero_apply, zero_smul]
  have horth_norm_sq : ∀ a b : ℝ, ‖a • u₁ + b • u₂‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm u₂ u₁ ▸ hu₂_orth u₁ hu₁_mem,
      hu₂_orth u₁ hu₁_mem, real_inner_self_eq_norm_sq, hu₁_norm, hu₂_norm]; ring
  have hc_cont : Continuous (fun t : Set.Icc (-1 : ℝ) 1 ↦ (c t)⁻¹) :=
    (by fun_prop : Continuous c).inv₀ fun t ↦ (hc_pos t).ne'
  have hnorm_diff : ∀ (w_app : CombinedSpace unitSquareOpens (paramMeasure P.π_m)) (α : ℝ),
      (w_app : ParamDomain 2 → H10(unitSquareOpens)) =ᵐ[paramMeasure P.π_m] (fun _ ↦ α • u₁) →
      ‖P.combinedSolution - w_app‖ ^ 2 =
        (1 / 2 : ℝ) * (((1 / 2 : ℝ) * 10 - α) ^ 2 + (1 / 2 : ℝ) ^ 2) +
        (1 / 4 : ℝ) * (((2 / 3 : ℝ) * 10 - α) ^ 2 + (2 / 3 : ℝ) ^ 2) +
        (1 / 4 : ℝ) * (((2 / 5 : ℝ) * 10 - α) ^ 2 + (2 / 5 : ℝ) ^ 2) := by
    intro w_app α hw_ae
    have hae : (fun y ↦ ⟪(P.combinedSolution - w_app) y, (P.combinedSolution - w_app) y⟫_ℝ) =ᵐ[
          paramMeasure P.π_m] fun y ↦ (((c (y 0))⁻¹ * 10 - α) ^ 2 + ((c (y 0))⁻¹) ^ 2) := by
      filter_upwards [Lp.coeFn_sub P.combinedSolution w_app, P.ae_isSampleAdmissible,
        P.combinedSolution_eq_samplewiseSolutionLp ▸ P.samplewiseSolutionLp_ae_eq 2,
        hw_ae] with y hsub hy hu_y hw_y
      rw [real_inner_self_eq_norm_sq, hsub, Pi.sub_apply, hu_y hy, hw_y, (hsol_all y hy).1,
        show (c (y 0))⁻¹ • w_u - α • u₁ = ((c (y 0))⁻¹ * 10 - α) • u₁ + (c (y 0))⁻¹ • u₂ by
          dsimp only [w_u]; module, horth_norm_sq]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae hae,
      integral_halfQuarter_eval_zero (iccPt 0) (iccPt (-1)) (iccPt 1) P rfl
        (fun t ↦ ((c t)⁻¹ * 10 - α) ^ 2 + ((c t)⁻¹) ^ 2) (by fun_prop)]; norm_num
  have hu_sc_norm_sq : ‖P.combinedSolution - u_sc‖ ^ 2 = 50197 / 1800 := by
    rw [hnorm_diff u_sc 0 hu_sc_ae]; norm_num
  have hu_sc_pos : 0 < ‖P.combinedSolution - u_sc‖ := norm_pos_iff.mpr fun h0 ↦ by
    rw [h0] at hu_sc_norm_sq; norm_num at hu_sc_norm_sq
  have hsat_u : SatisfiesSaturation P.combinedSolution u_sc u_hat (1 / 2) := by
    rw [satisfiesSaturation_iff]
    refine ⟨by norm_num, by norm_num, le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (norm_nonneg _))⟩
    rw [mul_pow, hnorm_diff u_hat 5 hu_hat_ae, hu_sc_norm_sq]; norm_num
  have hz_eq : P.combinedLinearDual P.F = P.combinedSolution ∧ z_sc = u_sc ∧ z_hat = u_hat :=
    ⟨combinedLinearDual_self P,
     by dsimp only [z_sc, u_sc]; rw [P.dualSCSolution_def, P.scSolution_eq_scSolutionOf],
     by dsimp only [z_hat, u_hat]; rw [P.enhancedDualSCSolution_def, P.enhancedSCSolution_def]⟩
  have hsat_z : SatisfiesSaturation (P.combinedLinearDual P.F) z_sc z_hat (1 / 2) := by
    rwa [hz_eq.1, hz_eq.2.1, hz_eq.2.2]
  have hz_sc_pos : 0 < ‖P.combinedLinearDual P.F - z_sc‖ := by rwa [hz_eq.1, hz_eq.2.1]
  have hgoal_pos : 0 < |linGoal(paramMeasure P.π_m, P.F) P.combinedSolution -
      P.correctedLinearGoal P.F u_sc z_sc| := by
    rw [P.linearGoal_sub_correctedLinearGoal_eq P.F u_sc z_sc, hz_eq.1, hz_eq.2.1,
      abs_of_nonneg (P.isCoercive_combinedBilin.apply_self_nonneg _)]
    linarith [P.mul_norm_sq_le_combinedBilin_self (P.combinedSolution - u_sc),
      mul_pos P.aMin_pos (sq_pos_of_pos hu_sc_pos)]
  have hest_u_pos : 0 < P.spatialEstimate T_b pCC hpCC ccNodeCount Λ hadm +
      P.paramEstimate T_b pCC hpCC ccNodeCount Λ hadm_hat := by
    have herr := P.norm_sub_scSolution_le T_b pCC hpCC ccNodeCount Λ
      (fun _ ↦ injective_ccDoubleSeq) hadm_hat hsat_u
    change ‖P.combinedSolution - u_sc‖ ≤ _ at herr; norm_num at herr; linarith
  exact ⟨P, T_b, hadm_hat, P.F, fun _ ↦ injective_ccDoubleSeq,
    ⟨y00, fun m ↦ if m = 0 then iccPt (-1) else iccPt 0, WithLp.toLp 2 ![1 / 2, 1 / 2],
      mem_unitSquareOpens_of_coords (by simp; norm_num) (by simp; norm_num),
      by simp [P, diagAffineProblem, y00, iccPt]⟩,
    hu_sc_pos, hz_sc_pos, hgoal_pos, hest_u_pos,
    by rwa [P.dualSpatialEstimate_def, P.dualParamEstimate_def,
      ← P.spatialEstimate_def, ← P.paramEstimate_def],
    hsat_u, hsat_z, P.linearGoalError_le T_b pCC hpCC ccNodeCount Λ hadm_hat P.F
      (fun _ ↦ injective_ccDoubleSeq) hsat_u hsat_z,
    P.dualSpatialEstimate_le_cumulDualSpatialIndicator T_b pCC hpCC ccNodeCount Λ hadm P.F,
    P.dualParamEstimate_le_cumulDualParamIndicator T_b pCC hpCC ccNodeCount Λ hadm_hat P.F⟩

end NonVacuityWitnesses

end Papers.arxiv_2406_05028

end
