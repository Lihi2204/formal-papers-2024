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

public import Papers.arxiv_2406_05028.BenchmarkProblems
public import Papers.arxiv_2406_05028.ErrorEstimation
public import Papers.arxiv_2406_05028.GateauxGoal
public import Papers.arxiv_2406_05028.LinearGoal

/-!
# Nonlinear Goal-Oriented Error Estimation and Benchmark Setup Applications

Formalizes Section 5 (`\label{sec:goascfem:nl}`, discrete nonlinear dual formulation, a posteriori
dual estimates, Theorem 4 `\label{thm:error:estimate}`, Remark 5, and
`\mathcal{F}(z_\bullet^{SC}) \ne \mathcal{Q}(u_\bullet^{SC})`) and Section 6
(`\label{sec:numerics}`, Setups 1–4) of Bespalov, Praetorius, Round, and Savinov
(`arXiv:2406.05028`, `goascfem_revised.tex`, lines 1376–1562, 1679–1688, and 1692–2064) under
standard Lean axioms.

## Formalization notes

None for Sections 5.1–5.3 and 6 (see `GateauxGoal.lean` for Section 5 Bochner Gâteaux growth).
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
local notation:max "rAdm(" P ", " p ", " hp ", " κ ", " Λ ", " h ")" =>
  ParamEllipticProblem.restrictAdm P p hp κ Λ h
local notation:max "scSol(" P ", " T ", " p ", " hp ", " κ ", " Λ ", " h ")" =>
  ParamEllipticProblem.scSolution P T p hp κ Λ (rAdm(P, p, hp, κ, Λ, h))
local notation:max "enhSol(" P ", " T ", " p ", " hp ", " κ ", " Λ ", " h ")" =>
  ParamEllipticProblem.enhancedSCSolution P T p hp κ Λ h
local notation:max "sEst(" P ", " T ", " p ", " hp ", " κ ", " Λ ", " h ")" =>
  ParamEllipticProblem.spatialEstimate P T p hp κ Λ (rAdm(P, p, hp, κ, Λ, h))
local notation:max "pEst(" P ", " T ", " p ", " hp ", " κ ", " Λ ", " h ")" =>
  ParamEllipticProblem.paramEstimate P T p hp κ Λ h
local notation:max "dlSol(" P ", " T ", " p ", " hp ", " κ ", " Λ ", " h ", " Q ")" =>
  ParamEllipticProblem.dualSCSolution P T p hp κ Λ (rAdm(P, p, hp, κ, Λ, h)) Q
local notation:max "enhDlSol(" P ", " T ", " p ", " hp ", " κ ", " Λ ", " h ", " Q ")" =>
  ParamEllipticProblem.enhancedDualSCSolution P T p hp κ Λ h Q
local notation:max "dlSEst(" P ", " T ", " p ", " hp ", " κ ", " Λ ", " h ", " Q ")" =>
  ParamEllipticProblem.dualSpatialEstimate P T p hp κ Λ (rAdm(P, p, hp, κ, Λ, h)) Q
local notation:max "dlPEst(" P ", " T ", " p ", " hp ", " κ ", " Λ ", " h ", " Q ")" =>
  ParamEllipticProblem.dualParamEstimate P T p hp κ Λ h Q

/-! ### 1. Discrete Nonlinear Dual Formulation and Error Estimates -/

namespace ParamEllipticProblem

section NonlinearDual

variable {D : Opens Euc2} [Fact (Bornology.IsBounded (D : Set Euc2))] {M : ℕ}
  (P : ParamEllipticProblem D M) (T_b : SimplicialMesh2D D)

section SamplewiseDual

variable (Q' : H10(D) → H10Dual(D))

/-- Sample-dependent nonlinear dual RHS `v ↦ ⟨Q'(u_{\bullet\bar{y}}), v⟩_D`
(`\eqref{eq:sample:fem:dual:nl}`). -/
def nlDualRhs (y : ParamDomain M) (hy : P.IsSampleAdmissible y) : H10Dual(D) :=
  Q' (P.samplewiseGalerkin T_b y hy : H10(D))
theorem nlDualRhs_def (y : ParamDomain M) (hy : P.IsSampleAdmissible y) :
    P.nlDualRhs T_b Q' y hy = Q' (P.samplewiseGalerkin T_b y hy : H10(D)) := by rfl
@[simp] theorem nlDualRhs_apply (y : ParamDomain M) (hy : P.IsSampleAdmissible y) (v : H10(D)) :
    P.nlDualRhs T_b Q' y hy v = Q' (P.samplewiseGalerkin T_b y hy : H10(D)) v := by rfl
@[simp] theorem nlDualRhs_const (Q : H10Dual(D)) (y : ParamDomain M) (hy : P.IsSampleAdmissible y) :
    P.nlDualRhs T_b (fun _ ↦ Q) y hy = Q := by rfl

variable (ybar : ParamDomain M) (hybar : P.IsSampleAdmissible ybar)

/-- Samplewise discrete Galerkin dual approximation `z_{\bullet\bar{y}} \in X_\bullet` solving
`\eqref{eq:sample:fem:dual:nl}`. -/
def samplewiseNonlinearGalerkin : feSpace T_b :=
  P.samplewiseGalerkinOf T_b ybar hybar (Q' (P.samplewiseGalerkin T_b ybar hybar : H10(D)))
theorem samplewiseNonlinearGalerkin_def : P.samplewiseNonlinearGalerkin T_b Q' ybar hybar =
    P.samplewiseGalerkinOf T_b ybar hybar (P.nlDualRhs T_b Q' ybar hybar) := by rfl
/-- Variational identity `B_{\bar{y}}(v, z_{\bullet\bar{y}}) = ⟨Q'(u_{\bullet\bar{y}}), v⟩`. -/
theorem samplewiseBilin_samplewiseNonlinearGalerkin_eq {v : H10(D)} (hv : v ∈ feSpace T_b) :
    P.samplewiseBilin ybar hybar v (P.samplewiseNonlinearGalerkin T_b Q' ybar hybar) =
      Q' (P.samplewiseGalerkin T_b ybar hybar : H10(D)) v :=
  P.samplewiseBilin_eq_samplewiseGalerkinOf_dual T_b ybar hybar _ hv
/-- Uniqueness of the samplewise discrete nonlinear dual Galerkin solution. -/
theorem eq_samplewiseNonlinearGalerkin {z : feSpace T_b} (hz : ∀ v ∈ feSpace T_b,
      P.samplewiseBilin ybar hybar v z = Q' (P.samplewiseGalerkin T_b ybar hybar : H10(D)) v) :
    z = P.samplewiseNonlinearGalerkin T_b Q' ybar hybar :=
  P.eq_samplewiseGalerkinOf_dual T_b ybar hybar _ hz
/-- Enhanced samplewise discrete nonlinear dual Galerkin approximation
`\widehat{z}_{\bullet\bar{y}}` on `uniformRefine T_b`. -/
def enhancedSamplewiseNonlinearGalerkin : feSpace (uniformRefine T_b) :=
  P.enhancedSamplewiseGalerkinOf T_b ybar hybar (P.nlDualRhs T_b Q' ybar hybar)
theorem enhancedSamplewiseNonlinearGalerkin_def :
    P.enhancedSamplewiseNonlinearGalerkin T_b Q' ybar hybar =
      P.enhancedSamplewiseGalerkinOf T_b ybar hybar (P.nlDualRhs T_b Q' ybar hybar) := by rfl
/-- Local dual two-level spatial error indicator `\eta_{\bullet\bar{y}}(\xi)`
(`\eqref{eq:2level:local:indicator:dual:nl}`). -/
def localNonlinearDualSpatialIndicator (ξ : newInteriorVertices T_b) : ℝ :=
  P.localSpatialIndicatorOf T_b ybar hybar (P.nlDualRhs T_b Q' ybar hybar)
    (P.samplewiseNonlinearGalerkin T_b Q' ybar hybar) ξ
theorem localNonlinearDualSpatialIndicator_def (ξ : newInteriorVertices T_b) :
    P.localNonlinearDualSpatialIndicator T_b Q' ybar hybar ξ =
      P.localSpatialIndicatorOf T_b ybar hybar (P.nlDualRhs T_b Q' ybar hybar)
        (P.samplewiseNonlinearGalerkin T_b Q' ybar hybar) ξ := by rfl
/-- Exact dual-residual formula `\eqref{eq:2level:local:indicator:dual:nl}`. -/
theorem localNonlinearDualSpatialIndicator_eq (ξ : newInteriorVertices T_b) :
    P.localNonlinearDualSpatialIndicator T_b Q' ybar hybar ξ =
      |Q' (P.samplewiseGalerkin T_b ybar hybar : H10(D)) (fineMidpointHat T_b ξ) -
          P.samplewiseBilin ybar hybar (fineMidpointHat T_b ξ)
            (P.samplewiseNonlinearGalerkin T_b Q' ybar hybar)| / ‖fineMidpointHat T_b ξ‖ :=
  P.localSpatialIndicatorOf_eq_dual T_b ybar hybar _ _ ξ
theorem localNonlinearDualSpatialIndicator_nonneg (ξ : newInteriorVertices T_b) :
    0 ≤ P.localNonlinearDualSpatialIndicator T_b Q' ybar hybar ξ :=
  P.localSpatialIndicatorOf_nonneg T_b ybar hybar _ _ ξ
/-- Samplewise dual two-level spatial error indicator `\eta_{\bullet\bar{y}}`. -/
def samplewiseNonlinearDualSpatialIndicator : ℝ :=
  P.spatialIndicatorOf T_b ybar hybar (P.nlDualRhs T_b Q' ybar hybar)
    (P.samplewiseNonlinearGalerkin T_b Q' ybar hybar)
theorem samplewiseNonlinearDualSpatialIndicator_def :
    P.samplewiseNonlinearDualSpatialIndicator T_b Q' ybar hybar =
      P.spatialIndicatorOf T_b ybar hybar (P.nlDualRhs T_b Q' ybar hybar)
        (P.samplewiseNonlinearGalerkin T_b Q' ybar hybar) := by rfl
theorem samplewiseNonlinearDualSpatialIndicator_nonneg :
    0 ≤ P.samplewiseNonlinearDualSpatialIndicator T_b Q' ybar hybar :=
  P.spatialIndicatorOf_nonneg T_b ybar hybar _ _
/-- Squared sum identity `\eta_{\bullet\bar{y}}^2 = \sum_{\xi} \eta_{\bullet\bar{y}}(\xi)^2`. -/
theorem samplewiseNonlinearDualSpatialIndicator_sq :
    (P.samplewiseNonlinearDualSpatialIndicator T_b Q' ybar hybar) ^ 2 = ∑ ξ :
      newInteriorVertices T_b, (P.localNonlinearDualSpatialIndicator T_b Q' ybar hybar ξ) ^ 2 :=
  P.spatialIndicatorOf_sq T_b ybar hybar _ _
end SamplewiseDual

variable (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
  (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))

section BaseDualSC
variable (hadm : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ), P.IsSampleAdmissible ybar)
  (Q' : H10(D) → H10Dual(D))

/-- Continuous dual SC-FEM approximation `z_\bullet^{SC} \in C(\Gamma, H^1_0(D))`. -/
def dualNonlinearSCSolutionCont : C(ParamDomain M, H10(D)) :=
  P.scSolutionContOfFn T_b p hp_mem κ Λ hadm (P.nlDualRhs T_b Q')
theorem dualNonlinearSCSolutionCont_def : P.dualNonlinearSCSolutionCont T_b p hp_mem κ Λ hadm Q' =
    P.scSolutionContOfFn T_b p hp_mem κ Λ hadm (P.nlDualRhs T_b Q') := by rfl
/-- Bochner `L^2_\pi(\Gamma; H^1_0(D))` dual SC-FEM approximation `z_\bullet^{SC}`. -/
def dualNonlinearSCSolution : CombV(D, P) :=
  P.scSolutionOfFn T_b p hp_mem κ Λ hadm (P.nlDualRhs T_b Q')
theorem dualNonlinearSCSolution_def : P.dualNonlinearSCSolution T_b p hp_mem κ Λ hadm Q' =
    P.scSolutionOfFn T_b p hp_mem κ Λ hadm (P.nlDualRhs T_b Q') := by rfl
theorem dualNonlinearSCSolution_ae_eq :
    (P.dualNonlinearSCSolution T_b p hp_mem κ Λ hadm Q' : ParamDomain M → H10(D)) =ᵐ[
        paramMeasure P.π_m] P.dualNonlinearSCSolutionCont T_b p hp_mem κ Λ hadm Q' :=
  P.scSolutionOfFn_ae_eq T_b p hp_mem κ Λ hadm (P.nlDualRhs T_b Q')
theorem dualNonlinearSCSolution_const (Q : H10Dual(D)) :
    P.dualNonlinearSCSolution T_b p hp_mem κ Λ hadm (fun _ ↦ Q) =
      P.dualSCSolution T_b p hp_mem κ Λ hadm Q := by
  rw [dualNonlinearSCSolution_def, dualSCSolution_def, scSolutionOf_def]; rfl
/-- Dual spatial error estimate `\eta_\bullet` for a nonlinear goal derivative `Q'`. -/
def dualNonlinearSpatialEstimate : ℝ :=
  P.spatialEstimateOfFn T_b p hp_mem κ Λ hadm (P.nlDualRhs T_b Q')
theorem dualNonlinearSpatialEstimate_def :
    P.dualNonlinearSpatialEstimate T_b p hp_mem κ Λ hadm Q' =
      P.spatialEstimateOfFn T_b p hp_mem κ Λ hadm (P.nlDualRhs T_b Q') := by rfl
theorem dualNonlinearSpatialEstimate_nonneg :
    0 ≤ P.dualNonlinearSpatialEstimate T_b p hp_mem κ Λ hadm Q' :=
  P.spatialEstimateOfFn_nonneg T_b p hp_mem κ Λ hadm (P.nlDualRhs T_b Q')
theorem dualNonlinearSpatialEstimate_const (Q : H10Dual(D)) :
    P.dualNonlinearSpatialEstimate T_b p hp_mem κ Λ hadm (fun _ ↦ Q) =
      P.dualSpatialEstimate T_b p hp_mem κ Λ hadm Q := by
  rw [dualNonlinearSpatialEstimate_def, dualSpatialEstimate_def, spatialEstimateOf_def]; rfl
/-- Cumulative dual spatial error indicator `\bar{\eta}_\bullet` for `Q'`. -/
def cumulDualNonlinearSpatialIndicator : ℝ :=
  P.cumulSpatialIndicatorOfFn T_b p hp_mem κ Λ hadm (P.nlDualRhs T_b Q')
theorem cumulDualNonlinearSpatialIndicator_def :
    P.cumulDualNonlinearSpatialIndicator T_b p hp_mem κ Λ hadm Q' =
      P.cumulSpatialIndicatorOfFn T_b p hp_mem κ Λ hadm (P.nlDualRhs T_b Q') := by rfl
theorem cumulDualNonlinearSpatialIndicator_nonneg :
    0 ≤ P.cumulDualNonlinearSpatialIndicator T_b p hp_mem κ Λ hadm Q' :=
  P.cumulSpatialIndicatorOfFn_nonneg T_b p hp_mem κ Λ hadm (P.nlDualRhs T_b Q')
/-- Explicit sum formula for `\bar{\eta}_\bullet` in the nonlinear dual setting. -/
theorem cumulDualNonlinearSpatialIndicator_eq_sum :
    P.cumulDualNonlinearSpatialIndicator T_b p hp_mem κ Λ hadm Q' =
      ∑ ybar ∈ SGrid(p, hp_mem, κ, Λ).attach,
        P.samplewiseNonlinearDualSpatialIndicator T_b Q' ybar.1 (hadm ybar.1 ybar.2) *
          ‖lagrangeBasisLp (paramMeasure P.π_m) p κ Λ ybar.1‖ := by
  rw [cumulDualNonlinearSpatialIndicator_def, cumulSpatialIndicatorOfFn_def,
    ← Finset.sum_attach SGrid(p, hp_mem, κ, Λ)]
  exact Finset.sum_congr rfl fun ybar _ ↦ by simp only [ybar.2, ↓reduceDIte,
    samplewiseNonlinearDualSpatialIndicator_def, samplewiseNonlinearGalerkin_def]
/-- Cumulative dual spatial indicator bound `\eta_\bullet \lesssim \bar{\eta}_\bullet`
(`\eqref{eq:err:indicators:dual}`). -/
theorem dualNonlinearSpatialEstimate_le_cumulDualNonlinearSpatialIndicator :
    P.dualNonlinearSpatialEstimate T_b p hp_mem κ Λ hadm Q' ≤ (twoLevelMeshConst T_b / P.aMin) *
      P.cumulDualNonlinearSpatialIndicator T_b p hp_mem κ Λ hadm Q' :=
  P.spatialEstimateOfFn_le_cumulSpatialIndicatorOfFn T_b p hp_mem κ Λ hadm (P.nlDualRhs T_b Q')
end BaseDualSC

/-- Nodal evaluation `z_\bullet^{SC}(\cdot, \bar{y}) = z_{\bullet\bar{y}}` at collocation points. -/
theorem dualNonlinearSCSolutionCont_eval_node (hp_inj : ∀ m, Function.Injective (p m))
    (hadm : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ), P.IsSampleAdmissible ybar)
    (Q' : H10(D) → H10Dual(D)) {ybar : ParamDomain M} (hybar : ybar ∈ SGrid(p, hp_mem, κ, Λ)) :
    P.dualNonlinearSCSolutionCont T_b p hp_mem κ Λ hadm Q' ybar =
      (P.samplewiseNonlinearGalerkin T_b Q' ybar (hadm ybar hybar) : H10(D)) :=
  P.scSolutionContOfFn_eval_node T_b p hp_mem κ Λ hp_inj hadm (P.nlDualRhs T_b Q') hybar

section EnhancedDualSC
variable (hadm_hat : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ ∪ reducedMargin Λ), P.IsSampleAdmissible ybar)
  (Q' : H10(D) → H10Dual(D))

/-- Continuous enriched dual SC-FEM approximation `\widehat{z}_\bullet^{SC}`. -/
def enhancedDualNonlinearSCSolutionCont : C(ParamDomain M, H10(D)) :=
  P.enhancedSCSolutionContOfFn T_b p hp_mem κ Λ hadm_hat (P.nlDualRhs T_b Q')
theorem enhancedDualNonlinearSCSolutionCont_def :
    P.enhancedDualNonlinearSCSolutionCont T_b p hp_mem κ Λ hadm_hat Q' =
      P.enhancedSCSolutionContOfFn T_b p hp_mem κ Λ hadm_hat (P.nlDualRhs T_b Q') := by rfl
/-- Bochner `L^2_\pi(\Gamma; H^1_0(D))` enriched dual SC-FEM approximation. -/
def enhancedDualNonlinearSCSolution : CombV(D, P) :=
  P.enhancedSCSolutionOfFn T_b p hp_mem κ Λ hadm_hat (P.nlDualRhs T_b Q')
theorem enhancedDualNonlinearSCSolution_def :
    P.enhancedDualNonlinearSCSolution T_b p hp_mem κ Λ hadm_hat Q' =
      P.enhancedSCSolutionOfFn T_b p hp_mem κ Λ hadm_hat (P.nlDualRhs T_b Q') := by rfl
theorem enhancedDualNonlinearSCSolution_const (Q : H10Dual(D)) :
    P.enhancedDualNonlinearSCSolution T_b p hp_mem κ Λ hadm_hat (fun _ ↦ Q) =
      P.enhancedDualSCSolution T_b p hp_mem κ Λ hadm_hat Q := by
  rw [enhancedDualNonlinearSCSolution_def, enhancedDualSCSolution_def,
    enhancedSCSolutionOf_def]; rfl
/-- Dual parametric error estimate `\sigma_\bullet` for a nonlinear goal derivative `Q'`. -/
def dualNonlinearParamEstimate : ℝ :=
  P.paramEstimateOfFn T_b p hp_mem κ Λ hadm_hat (P.nlDualRhs T_b Q')
theorem dualNonlinearParamEstimate_def : P.dualNonlinearParamEstimate T_b p hp_mem κ Λ hadm_hat Q' =
    P.paramEstimateOfFn T_b p hp_mem κ Λ hadm_hat (P.nlDualRhs T_b Q') := by rfl
theorem dualNonlinearParamEstimate_nonneg :
    0 ≤ P.dualNonlinearParamEstimate T_b p hp_mem κ Λ hadm_hat Q' :=
  P.paramEstimateOfFn_nonneg T_b p hp_mem κ Λ hadm_hat (P.nlDualRhs T_b Q')
theorem dualNonlinearParamEstimate_const (Q : H10Dual(D)) :
    P.dualNonlinearParamEstimate T_b p hp_mem κ Λ hadm_hat (fun _ ↦ Q) =
      P.dualParamEstimate T_b p hp_mem κ Λ hadm_hat Q := by
  rw [dualNonlinearParamEstimate_def, dualParamEstimate_def, paramEstimateOf_def]; rfl
/-- Dual parametric error indicator `\widetilde{\sigma}_{\bullet\nu}` for `Q'`. -/
def dualNonlinearParamIndicator (ν : Fin M → ℕ) : ℝ :=
  P.paramIndicatorOfFn T_b p hp_mem κ Λ hadm_hat (P.nlDualRhs T_b Q') ν
theorem dualNonlinearParamIndicator_def (ν : Fin M → ℕ) :
    P.dualNonlinearParamIndicator T_b p hp_mem κ Λ hadm_hat Q' ν =
      P.paramIndicatorOfFn T_b p hp_mem κ Λ hadm_hat (P.nlDualRhs T_b Q') ν := by rfl
theorem dualNonlinearParamIndicator_nonneg (ν : Fin M → ℕ) :
    0 ≤ P.dualNonlinearParamIndicator T_b p hp_mem κ Λ hadm_hat Q' ν :=
  P.paramIndicatorOfFn_nonneg T_b p hp_mem κ Λ hadm_hat (P.nlDualRhs T_b Q') ν
/-- Cumulative dual parametric error indicator `\bar{\sigma}_\bullet` for `Q'`. -/
def cumulDualNonlinearParamIndicator : ℝ :=
  P.cumulParamIndicatorOfFn T_b p hp_mem κ Λ hadm_hat (P.nlDualRhs T_b Q')
theorem cumulDualNonlinearParamIndicator_def :
    P.cumulDualNonlinearParamIndicator T_b p hp_mem κ Λ hadm_hat Q' =
      P.cumulParamIndicatorOfFn T_b p hp_mem κ Λ hadm_hat (P.nlDualRhs T_b Q') := by rfl
theorem cumulDualNonlinearParamIndicator_nonneg :
    0 ≤ P.cumulDualNonlinearParamIndicator T_b p hp_mem κ Λ hadm_hat Q' :=
  P.cumulParamIndicatorOfFn_nonneg T_b p hp_mem κ Λ hadm_hat (P.nlDualRhs T_b Q')
/-- Sum `\bar{\sigma}_\bullet = \sum_{\nu \in R(\Lambda)} \widetilde{\sigma}_{\bullet\nu}`. -/
theorem cumulDualNonlinearParamIndicator_eq_sum :
    P.cumulDualNonlinearParamIndicator T_b p hp_mem κ Λ hadm_hat Q' =
      ∑ ν ∈ reducedMargin Λ, P.dualNonlinearParamIndicator T_b p hp_mem κ Λ hadm_hat Q' ν := by
  rw [cumulDualNonlinearParamIndicator_def, cumulParamIndicatorOfFn_def]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [dualNonlinearParamIndicator_def]
/-- Cumulative dual parametric indicator bound `\sigma_\bullet \le \bar{\sigma}_\bullet`
(`\eqref{eq:err:indicators:dual}`). -/
theorem dualNonlinearParamEstimate_le_cumulDualNonlinearParamIndicator :
    P.dualNonlinearParamEstimate T_b p hp_mem κ Λ hadm_hat Q' ≤
      P.cumulDualNonlinearParamIndicator T_b p hp_mem κ Λ hadm_hat Q' :=
  P.paramEstimateOfFn_le_cumulParamIndicatorOfFn T_b p hp_mem κ Λ hadm_hat (P.nlDualRhs T_b Q')
end EnhancedDualSC

/-- Nonlinear dual reliability bound (`\eqref{eq:error:estimate:dual:nl}`):
`\|z - z_\bullet^{SC}\| \le (1 - q_{\rm sat, z})^{-1} (\eta_\bullet + \sigma_\bullet)`. -/
theorem norm_combinedNonlinearDual_sub_dualNonlinearSCSolution_le
    (hp_inj : ∀ m, Function.Injective (p m))
    (hadm_hat : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ ∪ reducedMargin Λ), P.IsSampleAdmissible ybar)
    (Q'_comb : CombV(D, P) → StrongDual ℝ CombV(D, P)) (Q' : H10(D) → H10Dual(D)) {qSat_z : ℝ}
    (hsat_z : SatisfiesSaturation (P.combinedNonlinearDual Q'_comb)
      (P.dualNonlinearSCSolution T_b p hp_mem κ Λ rAdm(P, p, hp_mem, κ, Λ, hadm_hat) Q')
      (P.enhancedDualNonlinearSCSolution T_b p hp_mem κ Λ hadm_hat Q') qSat_z) :
    ‖P.combinedNonlinearDual Q'_comb - P.dualNonlinearSCSolution T_b p hp_mem κ Λ
        rAdm(P, p, hp_mem, κ, Λ, hadm_hat) Q'‖ ≤ (1 - qSat_z)⁻¹ *
      (P.dualNonlinearSpatialEstimate T_b p hp_mem κ Λ rAdm(P, p, hp_mem, κ, Λ, hadm_hat) Q' +
        P.dualNonlinearParamEstimate T_b p hp_mem κ Λ hadm_hat Q') :=
  P.norm_sub_scSolutionOfFn_le T_b p hp_mem κ Λ hp_inj hadm_hat (P.nlDualRhs T_b Q') hsat_z

end NonlinearDual
end ParamEllipticProblem

local notation:max "dnSol(" P ", " T ", " p ", " hp ", " κ ", " Λ ", " h ", " Q' ")" =>
  ParamEllipticProblem.dualNonlinearSCSolution P T p hp κ Λ (rAdm(P, p, hp, κ, Λ, h)) Q'
local notation:max "enhDnSol(" P ", " T ", " p ", " hp ", " κ ", " Λ ", " h ", " Q' ")" =>
  ParamEllipticProblem.enhancedDualNonlinearSCSolution P T p hp κ Λ h Q'
local notation:max "dnSEst(" P ", " T ", " p ", " hp ", " κ ", " Λ ", " h ", " Q' ")" =>
  ParamEllipticProblem.dualNonlinearSpatialEstimate P T p hp κ Λ (rAdm(P, p, hp, κ, Λ, h)) Q'
local notation:max "dnPEst(" P ", " T ", " p ", " hp ", " κ ", " Λ ", " h ", " Q' ")" =>
  ParamEllipticProblem.dualNonlinearParamEstimate P T p hp κ Λ h Q'

/-! ### 2. Theorem 4 and Remark 5 -/

/-- Multiplicative constant `\max\{\frac{1}{2} c_{\rm goal} a_{\max} / (1 - q_{\rm sat, u})^2,
a_{\max} / ((1 - q_{\rm sat, u})(1 - q_{\rm sat, z}))\}` in Theorem 4. -/
def nonlinearGoalErrorConst (aMax cGoal qSat_u qSat_z : ℝ) : ℝ :=
  max ((1 / 2 : ℝ) * cGoal * aMax / (1 - qSat_u) ^ 2) (aMax / ((1 - qSat_u) * (1 - qSat_z)))
theorem nonlinearGoalErrorConst_def (aMax cGoal qSat_u qSat_z : ℝ) :
    nonlinearGoalErrorConst aMax cGoal qSat_u qSat_z = max ((1 / 2 : ℝ) * cGoal * aMax /
      (1 - qSat_u) ^ 2) (aMax / ((1 - qSat_u) * (1 - qSat_z))) := by rfl
theorem nonlinearGoalErrorConst_nonneg {aMax cGoal qSat_u qSat_z : ℝ} (ha : 0 ≤ aMax)
    (hu : qSat_u < 1) (hz : qSat_z < 1) : 0 ≤ nonlinearGoalErrorConst aMax cGoal qSat_u qSat_z :=
  (nonlinearGoalErrorConst_def ..).symm ▸ le_max_of_le_right
    (linearGoalErrorConst_def aMax qSat_u qSat_z ▸ linearGoalErrorConst_nonneg ha hu hz)
theorem nonlinearGoalErrorConst_zero {aMax qSat_u qSat_z : ℝ} (ha : 0 ≤ aMax) (hu : qSat_u < 1)
    (hz : qSat_z < 1) :
    nonlinearGoalErrorConst aMax 0 qSat_u qSat_z = linearGoalErrorConst aMax qSat_u qSat_z := by
  rw [nonlinearGoalErrorConst_def, linearGoalErrorConst_def]
  simp [max_eq_right (div_nonneg ha (mul_nonneg (sub_pos.mpr hu).le (sub_pos.mpr hz).le))]
theorem nonlinearGoalErrorConst_same_qSat {aMax cGoal qSat : ℝ} (ha : 0 ≤ aMax) :
    nonlinearGoalErrorConst aMax cGoal qSat qSat =
      max ((1 / 2 : ℝ) * cGoal) 1 * (aMax / (1 - qSat) ^ 2) := by
  rw [nonlinearGoalErrorConst_def, ← sq, show (1 / 2 : ℝ) * cGoal * aMax / (1 - qSat) ^ 2 =
    ((1 / 2 : ℝ) * cGoal) * (aMax / (1 - qSat) ^ 2) by ring]
  nth_rw 2 [show aMax / (1 - qSat) ^ 2 = 1 * (aMax / (1 - qSat) ^ 2) by ring]
  exact (max_mul_of_nonneg _ 1 (div_nonneg ha (sq_nonneg _))).symm

namespace ParamEllipticProblem

section Theorem4

variable {D : Opens Euc2} [Fact (Bornology.IsBounded (D : Set Euc2))] {M : ℕ}
  (P : ParamEllipticProblem D M) (T_b : SimplicialMesh2D D) (p : Fin M → ℕ → ℝ)
  (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ))
  (hadm_hat : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ ∪ reducedMargin Λ), P.IsSampleAdmissible ybar)

/-- **Theorem 4 (`\label{thm:error:estimate}`, `\eqref{eq:goal:error:estimate:nl}`)**: under
`IsGateauxC1`, `SatisfiesGateauxLip P Q'_comb cGoal` (`0 ≤ cGoal`), and primal/dual saturations,
`|𝒬(u) - \bar{𝒬}(u_•^{SC}, z_•^{SC})| ≤ C * (μ_• + τ_•) * (μ_• + τ_• + η_• + σ_•)`. -/
theorem thm_error_estimate
    {Q_comb : CombV(D, P) → ℝ} {Q'_comb : CombV(D, P) → StrongDual ℝ CombV(D, P)}
    (Q' : H10(D) → H10Dual(D)) {cGoal : ℝ} (hcGoal : 0 ≤ cGoal) (hQ : IsGateauxC1 Q_comb Q'_comb)
    (hLip : SatisfiesGateauxLip P Q'_comb cGoal) (hp_inj : ∀ m, Function.Injective (p m))
    {qSat_u qSat_z : ℝ} (hsat_u : SatisfiesSaturation P.combinedSolution
      scSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat) enhSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat) qSat_u)
    (hsat_z : SatisfiesSaturation (P.combinedNonlinearDual Q'_comb)
      dnSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q')
      enhDnSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q') qSat_z) :
    |Q_comb P.combinedSolution - P.correctedGoal Q_comb scSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat)
        dnSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q')| ≤
      nonlinearGoalErrorConst P.aMax cGoal qSat_u qSat_z *
        (sEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat) + pEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat)) *
        (sEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat) + pEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat) +
          dnSEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q') +
          dnPEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q')) := by
  let u_sc := scSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat)
  let z_sc := dnSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q')
  let Eu := sEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat) + pEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat)
  let Ez := dnSEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q') +
    dnPEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q')
  let C := nonlinearGoalErrorConst P.aMax cGoal qSat_u qSat_z
  let du := P.combinedSolution - u_sc; let dz := P.combinedNonlinearDual Q'_comb - z_sc
  have haMax : 0 ≤ P.aMax := P.aMin_pos.le.trans P.aMin_le_aMax
  have hEu : 0 ≤ Eu := add_nonneg (P.spatialEstimate_nonneg ..) (P.paramEstimate_nonneg ..)
  have hEz : 0 ≤ Ez := add_nonneg (P.dualNonlinearSpatialEstimate_nonneg _ _ _ _ _ _ _)
    (P.dualNonlinearParamEstimate_nonneg _ _ _ _ _ _ _)
  have hu := P.norm_sub_scSolution_le T_b p hp_mem κ Λ hp_inj hadm_hat hsat_u
  have hz := P.norm_combinedNonlinearDual_sub_dualNonlinearSCSolution_le T_b p hp_mem κ Λ hp_inj
    hadm_hat Q'_comb Q' hsat_z
  have hEn_u_sq : P.energyNorm du ^ 2 ≤ (P.aMax / (1 - qSat_u) ^ 2) * Eu ^ 2 :=
    ((pow_le_pow_left₀ (P.energyNorm_nonneg _) (P.energyNorm_le_sqrt_aMax_mul_norm du) 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt haMax])).trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hu 2) haMax).trans_eq (by rw [mul_pow, inv_pow]; ring))
  have hEn_prod : P.energyNorm du * P.energyNorm dz ≤
      (P.aMax / ((1 - qSat_u) * (1 - qSat_z))) * (Eu * Ez) := by
    have h1 := mul_le_mul (P.energyNorm_le_sqrt_aMax_mul_norm du)
      (P.energyNorm_le_sqrt_aMax_mul_norm dz) (P.energyNorm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_mul_mul_comm, Real.mul_self_sqrt haMax] at h1
    exact (h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul hu hz (norm_nonneg _) (mul_nonneg
      (inv_nonneg.mpr (sub_pos.mpr ((satisfiesSaturation_iff _ _ _ _).mp hsat_u).2.1).le) hEu))
      haMax)).trans_eq (by rw [div_eq_mul_inv, mul_inv]; ring)
  have hT1 : (1 / 2 : ℝ) * cGoal * P.energyNorm du ^ 2 ≤ C * Eu ^ 2 :=
    ((mul_le_mul_of_nonneg_left hEn_u_sq (by positivity)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _ : _ ≤ C) (sq_nonneg Eu))
  have hT2 : P.energyNorm du * P.energyNorm dz ≤ C * (Eu * Ez) := hEn_prod.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _ : _ ≤ C) (mul_nonneg hEu hEz))
  exact ((P.abs_sub_correctedGoal_le hQ hLip u_sc z_sc).trans (add_le_add hT1 hT2)).trans_eq
    (by dsimp only [C, Eu, Ez]; ring)

/-- Equal-saturation specialization (`qSat_u = qSat_z = qSat`) of `thm_error_estimate`. -/
theorem thm_error_estimate_same_qSat
    {Q_comb : CombV(D, P) → ℝ} {Q'_comb : CombV(D, P) → StrongDual ℝ CombV(D, P)}
    (Q' : H10(D) → H10Dual(D)) {cGoal : ℝ} (hcGoal : 0 ≤ cGoal) (hQ : IsGateauxC1 Q_comb Q'_comb)
    (hLip : SatisfiesGateauxLip P Q'_comb cGoal) (hp_inj : ∀ m, Function.Injective (p m))
    {qSat : ℝ} (hsat_u : SatisfiesSaturation P.combinedSolution
      scSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat) enhSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat) qSat)
    (hsat_z : SatisfiesSaturation (P.combinedNonlinearDual Q'_comb)
      dnSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q')
      enhDnSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q') qSat) :
    |Q_comb P.combinedSolution - P.correctedGoal Q_comb scSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat)
        dnSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q')| ≤
      max ((1 / 2 : ℝ) * cGoal) 1 * (P.aMax / (1 - qSat) ^ 2) *
        (sEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat) + pEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat)) *
        (sEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat) + pEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat) +
          dnSEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q') +
          dnPEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q')) := by
  simpa only [nonlinearGoalErrorConst_same_qSat (P.aMin_pos.le.trans P.aMin_le_aMax)] using
    P.thm_error_estimate T_b p hp_mem κ Λ hadm_hat Q' hcGoal hQ hLip hp_inj hsat_u hsat_z

/-- Lifted spatial-functional specialization of `thm_error_estimate`. -/
theorem thm_error_estimate_lifted
    {Q : H10(D) → ℝ} {Q' : H10(D) → H10Dual(D)} {L_Q : ℝ} (hL : 0 ≤ L_Q) (hQ : IsGateauxC1 Q Q')
    (hLip : ∀ w₁ w₂ : H10(D), ‖Q' w₁ - Q' w₂‖ ≤ L_Q * ‖w₁ - w₂‖)
    (hp_inj : ∀ m, Function.Injective (p m)) {qSat_u qSat_z : ℝ}
    (hsat_u : SatisfiesSaturation P.combinedSolution
      scSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat) enhSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat) qSat_u)
    (hsat_z : SatisfiesSaturation (P.combinedNonlinearDual (liftedGateauxDeriv
        (paramMeasure P.π_m) Q' hQ hLip)) dnSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q')
      enhDnSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q') qSat_z) :
    |goalFunctional (paramMeasure P.π_m) Q P.combinedSolution -
        P.correctedGoal (goalFunctional (paramMeasure P.π_m) Q)
          scSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat) dnSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q')| ≤
      nonlinearGoalErrorConst P.aMax (L_Q / P.aMin) qSat_u qSat_z *
        (sEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat) + pEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat)) *
        (sEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat) + pEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat) +
          dnSEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q') +
          dnPEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q')) :=
  P.thm_error_estimate T_b p hp_mem κ Λ hadm_hat Q' (div_nonneg hL P.aMin_pos.le)
    (isGateauxC1_goalFunctional (paramMeasure P.π_m) hQ hLip)
    (satisfiesGateauxLip_liftedGateauxDeriv P Q' hL hQ hLip) hp_inj hsat_u hsat_z

/-- **Remark 5 (Linear Specialization)**: `cGoal = 0` recovers the linear dual formulation,
`linearGoalErrorConst`, and `linearGoalError_le`. -/
theorem thm_error_estimate_linear (Q : H10Dual(D)) (hp_inj : ∀ m, Function.Injective (p m))
    {qSat_u qSat_z : ℝ} (hsat_u : SatisfiesSaturation P.combinedSolution
      scSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat) enhSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat) qSat_u)
    (hsat_z : SatisfiesSaturation (P.combinedLinearDual Q)
      dlSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q)
      enhDlSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q) qSat_z) :
    IsGateauxC1 (linGoal(paramMeasure P.π_m, Q)) (fun _ ↦ linGoal(paramMeasure P.π_m, Q)) ∧
      SatisfiesGateauxLip P (fun _ ↦ linGoal(paramMeasure P.π_m, Q)) 0 ∧
      nonlinearGoalErrorConst P.aMax 0 qSat_u qSat_z = linearGoalErrorConst P.aMax qSat_u qSat_z ∧
      |linGoal(paramMeasure P.π_m, Q) P.combinedSolution - P.correctedLinearGoal Q
          scSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat) dlSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q)| ≤
        linearGoalErrorConst P.aMax qSat_u qSat_z *
          (sEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat) + pEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat)) *
          (dlSEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q) +
            dlPEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q)) ∧
      |linGoal(paramMeasure P.π_m, Q) P.combinedSolution - P.correctedLinearGoal Q
          scSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat) dlSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q)| ≤
        nonlinearGoalErrorConst P.aMax 0 qSat_u qSat_z *
          (sEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat) + pEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat)) *
          (sEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat) + pEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat) +
            dlSEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q) +
            dlPEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q)) := by
  have hsat_z' : SatisfiesSaturation (P.combinedNonlinearDual (fun _ ↦
      linGoal(paramMeasure P.π_m, Q))) dnSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat, fun _ ↦ Q)
      enhDnSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat, fun _ ↦ Q) qSat_z := by
    simpa only [← P.combinedLinearDual_def Q, ← P.dualNonlinearSCSolution_const,
      ← P.enhancedDualNonlinearSCSolution_const] using hsat_z
  have hnl := P.thm_error_estimate T_b p hp_mem κ Λ hadm_hat (fun _ ↦ Q) le_rfl
    (isGateauxC1_strongDual _) (satisfiesGateauxLip_const P _) hp_inj hsat_u hsat_z'
  rw [P.dualNonlinearSCSolution_const, P.dualNonlinearSpatialEstimate_const,
    P.dualNonlinearParamEstimate_const, P.correctedGoal_def, ← P.correctedLinearGoal_def Q] at hnl
  exact ⟨isGateauxC1_strongDual _, satisfiesGateauxLip_const P _,
    nonlinearGoalErrorConst_zero (P.aMin_pos.le.trans P.aMin_le_aMax)
      ((satisfiesSaturation_iff _ _ _ _).mp hsat_u).2.1
      ((satisfiesSaturation_iff _ _ _ _).mp hsat_z).2.1,
    P.linearGoalError_le T_b p hp_mem κ Λ hadm_hat Q hp_inj hsat_u hsat_z, hnl⟩

/-- **Remark 5 (Quadratic Specialization)**: for `b : V × V → ℝ` continuous bilinear, `Q(v) = b v v`
satisfies `IsGateauxC1` and `SatisfiesGateauxLip` with constant `2 * ‖b‖ / P.aMin`. -/
theorem thm_error_estimate_quadratic
    (b : CombV(D, P) →L[ℝ] CombV(D, P) →L[ℝ] ℝ) (Q' : H10(D) → H10Dual(D))
    (hp_inj : ∀ m, Function.Injective (p m)) {qSat_u qSat_z : ℝ}
    (hsat_u : SatisfiesSaturation P.combinedSolution
      scSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat) enhSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat) qSat_u)
    (hsat_z : SatisfiesSaturation (P.combinedNonlinearDual (quadGoalDeriv b))
      dnSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q')
      enhDnSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q') qSat_z) :
    IsGateauxC1 (fun v ↦ b v v) (quadGoalDeriv b) ∧
      SatisfiesGateauxLip P (quadGoalDeriv b) (2 * ‖b‖ / P.aMin) ∧
      |b P.combinedSolution P.combinedSolution - P.correctedGoal (fun v ↦ b v v)
          scSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat) dnSol(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q')| ≤
        nonlinearGoalErrorConst P.aMax (2 * ‖b‖ / P.aMin) qSat_u qSat_z *
          (sEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat) + pEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat)) *
          (sEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat) + pEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat) +
            dnSEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q') +
            dnPEst(P, T_b, p, hp_mem, κ, Λ, hadm_hat, Q')) :=
  ⟨isGateauxC1_quadGoal b, satisfiesGateauxLip_quadGoalDeriv P b, P.thm_error_estimate T_b p
    hp_mem κ Λ hadm_hat Q' (div_nonneg (by positivity) P.aMin_pos.le) (isGateauxC1_quadGoal b)
    (satisfiesGateauxLip_quadGoalDeriv P b) hp_inj hsat_u hsat_z⟩

end Theorem4

end ParamEllipticProblem

/-! ### 3. End-to-End Benchmark Setups 1–4 (§6) -/

section BenchmarkApplications

section Setup1And2
variable (p : Fin 4 → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
  (κ : ℕ → ℕ) (Λ : Finset (Fin 4 → ℕ))

/-- **Setup 1 (L-shaped domain, affine Fourier field, subdomain average)** linear goal-oriented
a posteriori error estimate. -/
theorem setup1_linearGoalError_le (T_b : SimplicialMesh2D lShapedOpens)
    (hadm_hat : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ ∪ reducedMargin Λ),
      setup1Problem.IsSampleAdmissible ybar) (hp_inj : ∀ m, Function.Injective (p m))
    {qSat_u qSat_z : ℝ} (hsat_u : SatisfiesSaturation setup1Problem.combinedSolution
      scSol(setup1Problem, T_b, p, hp_mem, κ, Λ, hadm_hat)
      enhSol(setup1Problem, T_b, p, hp_mem, κ, Λ, hadm_hat) qSat_u)
    (hsat_z : SatisfiesSaturation (setup1Problem.combinedLinearDual setup1Goal)
      dlSol(setup1Problem, T_b, p, hp_mem, κ, Λ, hadm_hat, setup1Goal)
      enhDlSol(setup1Problem, T_b, p, hp_mem, κ, Λ, hadm_hat, setup1Goal) qSat_z) :
    |linGoal(paramMeasure setup1Problem.π_m, setup1Goal) setup1Problem.combinedSolution -
        setup1Problem.correctedLinearGoal setup1Goal scSol(setup1Problem, T_b, p, hp_mem, κ, Λ,
          hadm_hat) dlSol(setup1Problem, T_b, p, hp_mem, κ, Λ, hadm_hat, setup1Goal)| ≤
      linearGoalErrorConst setup1Problem.aMax qSat_u qSat_z *
        (sEst(setup1Problem, T_b, p, hp_mem, κ, Λ, hadm_hat) +
          pEst(setup1Problem, T_b, p, hp_mem, κ, Λ, hadm_hat)) *
        (dlSEst(setup1Problem, T_b, p, hp_mem, κ, Λ, hadm_hat, setup1Goal) +
          dlPEst(setup1Problem, T_b, p, hp_mem, κ, Λ, hadm_hat, setup1Goal)) :=
  setup1Problem.linearGoalError_le T_b p hp_mem κ Λ hadm_hat setup1Goal hp_inj hsat_u hsat_z

/-- Affine Fourier-mode tensor factorization of `\mathcal{B}(u_\bullet^{SC}, z_\bullet^{SC})` for
Setup 1 (`a(x, y) = 1 + ∑_{m=1}^4 h_m(x) y_m`). -/
theorem setup1_combinedBilin_eq_affine (T_b : SimplicialMesh2D lShapedOpens)
    (hadm : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ), setup1Problem.IsSampleAdmissible ybar) :
    setup1Problem.combinedBilin (setup1Problem.scSolution T_b p hp_mem κ Λ hadm)
        (setup1Problem.dualSCSolution T_b p hp_mem κ Λ hadm setup1Goal) =
      ∑ ybar ∈ SGrid(p, hp_mem, κ, Λ).attach, ∑ ybar' ∈ SGrid(p, hp_mem, κ, Λ).attach,
        ∑ k : Fin 5, (∫ x in lShapedOpens, fourierModeCoeff k.1 x *
            ⟪gradientₗᵢ lShapedOpens (setup1Problem.samplewiseGalerkin T_b ybar.1 (hadm ybar.1
                ybar.2)) x, gradientₗᵢ lShapedOpens (setup1Problem.samplewiseLinearGalerkin T_b
                ybar'.1 (hadm ybar'.1 ybar'.2) setup1Goal) x⟫_ℝ ∂volume) *
          (∫ y, affineParamBasis k y * lagrangeBasisCont p κ Λ ybar.1 y *
            lagrangeBasisCont p κ Λ ybar'.1 y ∂uniformParamMeasure 4) := by
  rw [setup1Problem.combinedBilin_scSolution_dualSCSolution_affine T_b p hp_mem κ Λ hadm setup1Goal
    (fun _ ↦ (1 : ℝ)) (fun m : Fin 4 ↦ fourierModeCoeff (m.1 + 1)) (C₀ := 1)
    aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by norm_num)
    (C_m := fun m : Fin 4 ↦ (547 / 1000 : ℝ) * (((m.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹)
    (fun m ↦ (continuous_fourierModeCoeff (m.1 + 1)).aestronglyMeasurable)
    (fun m ↦ Eventually.of_forall fun x ↦
      Real.norm_eq_abs _ ▸ abs_fourierModeCoeff_le (by omega) x)
    (Eventually.of_forall fun y ↦ Eventually.of_forall fun x ↦ by
      rw [setup1Problem_a, fourierAffineField_apply]; congr 1
      exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _)]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show affineCoeffFamily (fun _ ↦ (1 : ℝ)) (fun m : Fin 4 ↦ fourierModeCoeff (m.1 + 1)) k =
    fourierModeCoeff k.1 from Fin.cases (funext fun _ ↦ by simp) (fun _ ↦ by simp) k,
    paramMeasure_setup1Problem]

/-- Exact Section 4.3 identity `\bar{\mathcal{Q}}(u_\bullet^{SC}, z_\bullet^{SC}) =
2\mathcal{Q}(u_\bullet^{SC}) - \mathcal{B}(u_\bullet^{SC}, z_\bullet^{SC})` for Setup 1. -/
theorem setup1_correctedLinearGoal_eq (T_b : SimplicialMesh2D lShapedOpens)
    (hadm : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ), setup1Problem.IsSampleAdmissible ybar) :
    setup1Problem.correctedLinearGoal setup1Goal (setup1Problem.scSolution T_b p hp_mem κ Λ hadm)
        (setup1Problem.dualSCSolution T_b p hp_mem κ Λ hadm setup1Goal) =
      2 * linGoal(paramMeasure setup1Problem.π_m, setup1Goal)
          (setup1Problem.scSolution T_b p hp_mem κ Λ hadm) -
        setup1Problem.combinedBilin (setup1Problem.scSolution T_b p hp_mem κ Λ hadm)
          (setup1Problem.dualSCSolution T_b p hp_mem κ Λ hadm setup1Goal) :=
  setup1Problem.correctedLinearGoal_scSolution_eq_two_mul_sub T_b p hp_mem κ Λ hadm setup1Goal

/-- **Setup 2 (slit-approximation domain `D_{0.005}`, exponential Fourier field, mollifier)**
linear goal-oriented a posteriori error estimate. -/
theorem setup2_linearGoalError_le (T_b : SimplicialMesh2D setup2Opens)
    (hadm_hat : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ ∪ reducedMargin Λ),
      setup2Problem.IsSampleAdmissible ybar) (hp_inj : ∀ m, Function.Injective (p m))
    {qSat_u qSat_z : ℝ} (hsat_u : SatisfiesSaturation setup2Problem.combinedSolution
      scSol(setup2Problem, T_b, p, hp_mem, κ, Λ, hadm_hat)
      enhSol(setup2Problem, T_b, p, hp_mem, κ, Λ, hadm_hat) qSat_u)
    (hsat_z : SatisfiesSaturation (setup2Problem.combinedLinearDual setup2Goal)
      dlSol(setup2Problem, T_b, p, hp_mem, κ, Λ, hadm_hat, setup2Goal)
      enhDlSol(setup2Problem, T_b, p, hp_mem, κ, Λ, hadm_hat, setup2Goal) qSat_z) :
    |linGoal(paramMeasure setup2Problem.π_m, setup2Goal) setup2Problem.combinedSolution -
        setup2Problem.correctedLinearGoal setup2Goal scSol(setup2Problem, T_b, p, hp_mem, κ, Λ,
          hadm_hat) dlSol(setup2Problem, T_b, p, hp_mem, κ, Λ, hadm_hat, setup2Goal)| ≤
      linearGoalErrorConst setup2Problem.aMax qSat_u qSat_z *
        (sEst(setup2Problem, T_b, p, hp_mem, κ, Λ, hadm_hat) +
          pEst(setup2Problem, T_b, p, hp_mem, κ, Λ, hadm_hat)) *
        (dlSEst(setup2Problem, T_b, p, hp_mem, κ, Λ, hadm_hat, setup2Goal) +
          dlPEst(setup2Problem, T_b, p, hp_mem, κ, Λ, hadm_hat, setup2Goal)) :=
  setup2Problem.linearGoalError_le T_b p hp_mem κ Λ hadm_hat setup2Goal hp_inj hsat_u hsat_z

end Setup1And2

section Setup3

/-- Spatial Gâteaux derivative `w ↦ (200 * q(w)) • q` of `setup3SpatialGoal`. -/
def setup3SpatialGoalDeriv (w : H10(unitSquareOpens)) : H10Dual(unitSquareOpens) :=
  (200 * setup3LinearQoI w) • setup3LinearQoI
theorem setup3SpatialGoalDeriv_def (w : H10(unitSquareOpens)) :
    setup3SpatialGoalDeriv w = (200 * setup3LinearQoI w) • setup3LinearQoI := by rfl
@[simp] theorem setup3SpatialGoalDeriv_apply (w v : H10(unitSquareOpens)) :
    setup3SpatialGoalDeriv w v = 200 * setup3LinearQoI w * setup3LinearQoI v := by
  simp [setup3SpatialGoalDeriv_def, mul_assoc]
/-- Continuous Gâteaux differentiability of `setup3SpatialGoal`. -/
theorem isGateauxC1_setup3SpatialGoal : IsGateauxC1 setup3SpatialGoal setup3SpatialGoalDeriv := by
  rw [show setup3SpatialGoal = fun w ↦ ((100 : ℝ) • setup3LinearQoI.smulRight setup3LinearQoI)
      w w from funext setup3SpatialGoal_eq_bilin, show setup3SpatialGoalDeriv = quadGoalDeriv
      ((100 : ℝ) • setup3LinearQoI.smulRight setup3LinearQoI) from by
      ext w v; simp [quadGoalDeriv_apply]; ring]; exact isGateauxC1_quadGoal _
/-- Operator-norm Lipschitz bound for `setup3SpatialGoalDeriv`. -/
theorem norm_setup3SpatialGoalDeriv_sub_le (v w : H10(unitSquareOpens)) :
    ‖setup3SpatialGoalDeriv v - setup3SpatialGoalDeriv w‖ ≤
      200 * ‖setup3LinearQoI‖ ^ 2 * ‖v - w‖ := by
  rw [setup3SpatialGoalDeriv_def, setup3SpatialGoalDeriv_def, ← sub_smul, norm_smul, ← mul_sub,
    ← map_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 200)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸
    setup3LinearQoI.le_opNorm (v - w)) (by norm_num)) (norm_nonneg _)).trans_eq (by ring)
/-- Combined `IsGateauxC1` regularity for the Setup 3 lifted goal functional. -/
theorem isGateauxC1_setup3Goal :
    IsGateauxC1 (goalFunctional (paramMeasure setup3Problem.π_m) setup3SpatialGoal)
      (liftedGateauxDeriv (paramMeasure setup3Problem.π_m) setup3SpatialGoalDeriv
        isGateauxC1_setup3SpatialGoal norm_setup3SpatialGoalDeriv_sub_le) :=
  isGateauxC1_goalFunctional _ isGateauxC1_setup3SpatialGoal norm_setup3SpatialGoalDeriv_sub_le
/-- `SatisfiesGateauxLip` for the Setup 3 lifted goal derivative on `setup3Problem`. -/
theorem satisfiesGateauxLip_setup3Goal : SatisfiesGateauxLip setup3Problem
    (liftedGateauxDeriv (paramMeasure setup3Problem.π_m) setup3SpatialGoalDeriv
      isGateauxC1_setup3SpatialGoal norm_setup3SpatialGoalDeriv_sub_le)
    (200 * ‖setup3LinearQoI‖ ^ 2 / setup3Problem.aMin) :=
  satisfiesGateauxLip_liftedGateauxDeriv setup3Problem setup3SpatialGoalDeriv (by positivity)
    isGateauxC1_setup3SpatialGoal norm_setup3SpatialGoalDeriv_sub_le
/-- **Setup 3 (unit square, `M = 4`, affine Fourier field, second-moment QoI)** Theorem 4
goal-oriented error estimate. -/
theorem setup3_thm_error_estimate (T_b : SimplicialMesh2D unitSquareOpens) (p : Fin 4 → ℕ → ℝ)
    (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (κ : ℕ → ℕ) (Λ : Finset (Fin 4 → ℕ))
    (hadm_hat : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ ∪ reducedMargin Λ),
      setup3Problem.IsSampleAdmissible ybar) (hp_inj : ∀ m, Function.Injective (p m))
    {qSat_u qSat_z : ℝ} (hsat_u : SatisfiesSaturation setup3Problem.combinedSolution
      scSol(setup3Problem, T_b, p, hp_mem, κ, Λ, hadm_hat)
      enhSol(setup3Problem, T_b, p, hp_mem, κ, Λ, hadm_hat) qSat_u)
    (hsat_z : SatisfiesSaturation (setup3Problem.combinedNonlinearDual
        (liftedGateauxDeriv (paramMeasure setup3Problem.π_m) setup3SpatialGoalDeriv
          isGateauxC1_setup3SpatialGoal norm_setup3SpatialGoalDeriv_sub_le))
      dnSol(setup3Problem, T_b, p, hp_mem, κ, Λ, hadm_hat, setup3SpatialGoalDeriv)
      enhDnSol(setup3Problem, T_b, p, hp_mem, κ, Λ, hadm_hat, setup3SpatialGoalDeriv) qSat_z) :
    |goalFunctional (paramMeasure setup3Problem.π_m) setup3SpatialGoal
        setup3Problem.combinedSolution - setup3Problem.correctedGoal
          (goalFunctional (paramMeasure setup3Problem.π_m) setup3SpatialGoal)
          scSol(setup3Problem, T_b, p, hp_mem, κ, Λ, hadm_hat)
          dnSol(setup3Problem, T_b, p, hp_mem, κ, Λ, hadm_hat, setup3SpatialGoalDeriv)| ≤
      nonlinearGoalErrorConst setup3Problem.aMax
          (200 * ‖setup3LinearQoI‖ ^ 2 / setup3Problem.aMin) qSat_u qSat_z *
        (sEst(setup3Problem, T_b, p, hp_mem, κ, Λ, hadm_hat) +
          pEst(setup3Problem, T_b, p, hp_mem, κ, Λ, hadm_hat)) *
        (sEst(setup3Problem, T_b, p, hp_mem, κ, Λ, hadm_hat) +
          pEst(setup3Problem, T_b, p, hp_mem, κ, Λ, hadm_hat) +
          dnSEst(setup3Problem, T_b, p, hp_mem, κ, Λ, hadm_hat, setup3SpatialGoalDeriv) +
          dnPEst(setup3Problem, T_b, p, hp_mem, κ, Λ, hadm_hat, setup3SpatialGoalDeriv)) :=
  setup3Problem.thm_error_estimate_lifted T_b p hp_mem κ Λ hadm_hat (by positivity)
    isGateauxC1_setup3SpatialGoal norm_setup3SpatialGoalDeriv_sub_le hp_inj hsat_u hsat_z
/-- Exact Section 6 SC-FEM evaluation formula for Setup 3 (`goascfem_revised.tex`, lines
1854–1860). -/
theorem setup3_goalFunctional_scSolution_eq (T_b : SimplicialMesh2D unitSquareOpens)
    (p : Fin 4 → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (κ : ℕ → ℕ)
    (Λ : Finset (Fin 4 → ℕ))
    (hadm : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ), setup3Problem.IsSampleAdmissible ybar) :
    goalFunctional (paramMeasure setup3Problem.π_m) setup3SpatialGoal
        (setup3Problem.scSolution T_b p hp_mem κ Λ hadm) =
      100 * ∑ ybar ∈ SGrid(p, hp_mem, κ, Λ).attach, ∑ ybar' ∈ SGrid(p, hp_mem, κ, Λ).attach,
        setup3LinearQoI (setup3Problem.samplewiseGalerkin T_b ybar.1 (hadm ybar.1 ybar.2)) *
          setup3LinearQoI (setup3Problem.samplewiseGalerkin T_b ybar'.1 (hadm ybar'.1 ybar'.2)) *
          ∫ y, lagrangeBasisCont p κ Λ ybar.1 y * lagrangeBasisCont p κ Λ ybar'.1 y
            ∂uniformParamMeasure 4 := by
  let B3 : H10(unitSquareOpens) →L[ℝ] H10(unitSquareOpens) →L[ℝ] ℝ :=
    (100 : ℝ) • setup3LinearQoI.smulRight setup3LinearQoI
  rw [show setup3SpatialGoal = fun w ↦ B3 w w from funext setup3SpatialGoal_eq_bilin,
    setup3Problem.scSolution_eq_scSolutionOf, ParamEllipticProblem.scSolutionOf_def,
    ParamEllipticProblem.scSolutionOfFn_def, goalFunctional_bilinear_scInterpLp unitSquareOpens
      (paramMeasure setup3Problem.π_m) B3 p hp_mem κ Λ]
  simp_rw [Finset.mul_sum, ← Finset.sum_attach SGrid(p, hp_mem, κ, Λ)]
  exact Finset.sum_congr rfl fun ybar _ ↦ Finset.sum_congr rfl fun ybar' _ ↦ by
    simp only [ybar.2, ybar'.2, ↓reduceDIte,
      ← setup3Problem.samplewiseGalerkin_eq_samplewiseGalerkinOf, B3, smul_apply, smul_eq_mul,
      ContinuousLinearMap.smulRight_apply, paramMeasure_setup3Problem]; ring
/-- Nodal finite-element basis expansion of the Setup 3 samplewise spatial integral
(`goascfem_revised.tex`, lines 1863–1865). -/
theorem setup3_linearQoI_samplewiseGalerkin_eq (T_b : SimplicialMesh2D unitSquareOpens)
    (ybar : ParamDomain 4) (hybar : setup3Problem.IsSampleAdmissible ybar) :
    setup3LinearQoI (setup3Problem.samplewiseGalerkin T_b ybar hybar : H10(unitSquareOpens)) =
      ∑ ξ : T_b.interiorVertices, (feEval T_b (setup3Problem.samplewiseGalerkin T_b ybar
        hybar) : Euc2 → ℝ) ξ.1 * setup3LinearQoI (hatBasis T_b ξ) := by
  conv_lhs => rw [eq_sum_feEval_smul_hatBasis T_b (setup3Problem.samplewiseGalerkin T_b ybar hybar)]
  simp only [map_sum, map_smul, smul_eq_mul]

end Setup3

section Setup4

/-- Spatial Gâteaux derivative `w ↦ quadGoalDeriv setup4Bilin w` of `setup4SpatialGoal`. -/
def setup4SpatialGoalDeriv (w : H10(lShapedOpens)) : H10Dual(lShapedOpens) :=
  quadGoalDeriv setup4Bilin w
theorem setup4SpatialGoalDeriv_def (w : H10(lShapedOpens)) :
    setup4SpatialGoalDeriv w = quadGoalDeriv setup4Bilin w := by rfl
theorem setup4SpatialGoalDeriv_apply (w v : H10(lShapedOpens)) :
    setup4SpatialGoalDeriv w v = setup4Bilin w v + setup4Bilin v w := by
  rw [setup4SpatialGoalDeriv_def, quadGoalDeriv_apply]
/-- Continuous Gâteaux differentiability of `setup4SpatialGoal`. -/
theorem isGateauxC1_setup4SpatialGoal : IsGateauxC1 setup4SpatialGoal setup4SpatialGoalDeriv := by
  rw [show setup4SpatialGoal = fun u ↦ setup4Bilin u u from funext setup4SpatialGoal_apply]
  exact isGateauxC1_quadGoal setup4Bilin
/-- Operator-norm Lipschitz bound for `setup4SpatialGoalDeriv`. -/
theorem norm_setup4SpatialGoalDeriv_sub_le (v w : H10(lShapedOpens)) :
    ‖setup4SpatialGoalDeriv v - setup4SpatialGoalDeriv w‖ ≤ 2 * ‖setup4Bilin‖ * ‖v - w‖ :=
  norm_quadGoalDeriv_sub_le setup4Bilin v w
/-- Combined `IsGateauxC1` regularity for the Setup 4 lifted goal functional. -/
theorem isGateauxC1_setup4Goal :
    IsGateauxC1 (goalFunctional (paramMeasure setup4Problem.π_m) setup4SpatialGoal)
      (liftedGateauxDeriv (paramMeasure setup4Problem.π_m) setup4SpatialGoalDeriv
        isGateauxC1_setup4SpatialGoal norm_setup4SpatialGoalDeriv_sub_le) :=
  isGateauxC1_goalFunctional _ isGateauxC1_setup4SpatialGoal norm_setup4SpatialGoalDeriv_sub_le
/-- `SatisfiesGateauxLip` for the Setup 4 lifted goal derivative on `setup4Problem`. -/
theorem satisfiesGateauxLip_setup4Goal :
    SatisfiesGateauxLip setup4Problem
      (liftedGateauxDeriv (paramMeasure setup4Problem.π_m) setup4SpatialGoalDeriv
        isGateauxC1_setup4SpatialGoal norm_setup4SpatialGoalDeriv_sub_le)
      (2 * ‖setup4Bilin‖ / setup4Problem.aMin) :=
  satisfiesGateauxLip_liftedGateauxDeriv setup4Problem setup4SpatialGoalDeriv (by positivity)
    isGateauxC1_setup4SpatialGoal norm_setup4SpatialGoalDeriv_sub_le
/-- **Setup 4 (L-shaped domain, `M = 10`, exponential Fourier field, nonlinear convection QoI)**
Theorem 4 goal-oriented error estimate. -/
theorem setup4_thm_error_estimate (T_b : SimplicialMesh2D lShapedOpens) (p : Fin 10 → ℕ → ℝ)
    (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (κ : ℕ → ℕ) (Λ : Finset (Fin 10 → ℕ))
    (hadm_hat : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ ∪ reducedMargin Λ),
      setup4Problem.IsSampleAdmissible ybar) (hp_inj : ∀ m, Function.Injective (p m))
    {qSat_u qSat_z : ℝ} (hsat_u : SatisfiesSaturation setup4Problem.combinedSolution
      scSol(setup4Problem, T_b, p, hp_mem, κ, Λ, hadm_hat)
      enhSol(setup4Problem, T_b, p, hp_mem, κ, Λ, hadm_hat) qSat_u)
    (hsat_z : SatisfiesSaturation (setup4Problem.combinedNonlinearDual
        (liftedGateauxDeriv (paramMeasure setup4Problem.π_m) setup4SpatialGoalDeriv
          isGateauxC1_setup4SpatialGoal norm_setup4SpatialGoalDeriv_sub_le))
      dnSol(setup4Problem, T_b, p, hp_mem, κ, Λ, hadm_hat, setup4SpatialGoalDeriv)
      enhDnSol(setup4Problem, T_b, p, hp_mem, κ, Λ, hadm_hat, setup4SpatialGoalDeriv) qSat_z) :
    |goalFunctional (paramMeasure setup4Problem.π_m) setup4SpatialGoal
        setup4Problem.combinedSolution - setup4Problem.correctedGoal
          (goalFunctional (paramMeasure setup4Problem.π_m) setup4SpatialGoal)
          scSol(setup4Problem, T_b, p, hp_mem, κ, Λ, hadm_hat)
          dnSol(setup4Problem, T_b, p, hp_mem, κ, Λ, hadm_hat, setup4SpatialGoalDeriv)| ≤
      nonlinearGoalErrorConst setup4Problem.aMax (2 * ‖setup4Bilin‖ / setup4Problem.aMin) qSat_u
          qSat_z *
        (sEst(setup4Problem, T_b, p, hp_mem, κ, Λ, hadm_hat) +
          pEst(setup4Problem, T_b, p, hp_mem, κ, Λ, hadm_hat)) *
        (sEst(setup4Problem, T_b, p, hp_mem, κ, Λ, hadm_hat) +
          pEst(setup4Problem, T_b, p, hp_mem, κ, Λ, hadm_hat) +
          dnSEst(setup4Problem, T_b, p, hp_mem, κ, Λ, hadm_hat, setup4SpatialGoalDeriv) +
          dnPEst(setup4Problem, T_b, p, hp_mem, κ, Λ, hadm_hat, setup4SpatialGoalDeriv)) :=
  setup4Problem.thm_error_estimate_lifted T_b p hp_mem κ Λ hadm_hat (by positivity)
    isGateauxC1_setup4SpatialGoal norm_setup4SpatialGoalDeriv_sub_le hp_inj hsat_u hsat_z
/-- Exact Section 6 SC-FEM evaluation formula for Setup 4 (`goascfem_revised.tex`, lines
2041–2052). -/
theorem setup4_goalFunctional_scSolution_eq (T_b : SimplicialMesh2D lShapedOpens)
    (p : Fin 10 → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (κ : ℕ → ℕ)
    (Λ : Finset (Fin 10 → ℕ))
    (hadm : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ), setup4Problem.IsSampleAdmissible ybar) :
    goalFunctional (paramMeasure setup4Problem.π_m) setup4SpatialGoal
        (setup4Problem.scSolution T_b p hp_mem κ Λ hadm) =
      ∑ ybar ∈ SGrid(p, hp_mem, κ, Λ).attach, ∑ ybar' ∈ SGrid(p, hp_mem, κ, Λ).attach,
        setup4Bilin (setup4Problem.samplewiseGalerkin T_b ybar.1 (hadm ybar.1 ybar.2))
          (setup4Problem.samplewiseGalerkin T_b ybar'.1 (hadm ybar'.1 ybar'.2)) *
          ∫ y, lagrangeBasisCont p κ Λ ybar.1 y * lagrangeBasisCont p κ Λ ybar'.1 y
            ∂uniformParamMeasure 10 := by
  rw [show setup4SpatialGoal = fun u ↦ setup4Bilin u u from funext setup4SpatialGoal_apply,
    setup4Problem.scSolution_eq_scSolutionOf, ParamEllipticProblem.scSolutionOf_def,
    ParamEllipticProblem.scSolutionOfFn_def, goalFunctional_bilinear_scInterpLp lShapedOpens
      (paramMeasure setup4Problem.π_m) setup4Bilin p hp_mem κ Λ]
  simp_rw [← Finset.sum_attach SGrid(p, hp_mem, κ, Λ)]
  exact Finset.sum_congr rfl fun ybar _ ↦ Finset.sum_congr rfl fun ybar' _ ↦ by
    simp only [ybar.2, ybar'.2, ↓reduceDIte,
      ← setup4Problem.samplewiseGalerkin_eq_samplewiseGalerkinOf, paramMeasure_setup4Problem]
/-- Sample-independent spatial convection matrix `\mathbf{B}_\bullet` for Setup 4
(`goascfem_revised.tex`, lines 2059–2063). -/
def setup4ConvectionMatrix (T_b : SimplicialMesh2D lShapedOpens) :
    Matrix T_b.interiorVertices T_b.interiorVertices ℝ :=
  Matrix.of fun ξ η ↦ setup4Bilin (hatBasis T_b ξ) (hatBasis T_b η)
@[simp] theorem setup4ConvectionMatrix_apply (T_b : SimplicialMesh2D lShapedOpens)
    (ξ η : T_b.interiorVertices) : setup4ConvectionMatrix T_b ξ η =
      ∫ x in (lShapedOpens : Set Euc2), setup4Weight x * valueL lShapedOpens (hatBasis T_b ξ) x *
        ((gradientₗᵢ lShapedOpens (hatBasis T_b η) x).ofLp 0 +
          (gradientₗᵢ lShapedOpens (hatBasis T_b η) x).ofLp 1) ∂volume :=
  setup4Bilin_apply (hatBasis T_b ξ) (hatBasis T_b η)
/-- Matrix-vector evaluation `\mathbf{c}_u^{\sf T} \mathbf{B}_\bullet \mathbf{c}_w` of
`setup4Bilin` on `feSpace T_b` (`goascfem_revised.tex`, lines 2055–2058). -/
theorem setup4Bilin_feSpace_eq_matrix (T_b : SimplicialMesh2D lShapedOpens) (u w : feSpace T_b) :
    let c := fun v : feSpace T_b ↦ fun ξ : T_b.interiorVertices ↦ (feEval T_b v : Euc2 → ℝ) ξ.1
    setup4Bilin u w = dotProduct (c u) (Matrix.mulVec (setup4ConvectionMatrix T_b) (c w)) := by
  dsimp only; conv_lhs => rw [eq_sum_feEval_smul_hatBasis T_b u]
  rw [map_sum, sum_apply]; simp only [map_smul, smul_apply, smul_eq_mul]
  simp_rw [eq_sum_feEval_smul_hatBasis T_b w, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun η _ ↦ by
    change _ = _ * (setup4Bilin (hatBasis T_b ξ) (hatBasis T_b η) * _); ring
/-- Full matrix-vector SC-FEM evaluation of `\mathcal{Q}(u_\bullet^{SC})` for Setup 4
(`goascfem_revised.tex`, lines 2049–2063). -/
theorem setup4_goalFunctional_scSolution_eq_matrix (T_b : SimplicialMesh2D lShapedOpens)
    (p : Fin 10 → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1) (κ : ℕ → ℕ)
    (Λ : Finset (Fin 10 → ℕ))
    (hadm : ∀ ybar ∈ SGrid(p, hp_mem, κ, Λ), setup4Problem.IsSampleAdmissible ybar) :
    let c := fun (ybar : SGrid(p, hp_mem, κ, Λ)) (ξ : T_b.interiorVertices) ↦
      (feEval T_b (setup4Problem.samplewiseGalerkin T_b ybar.1 (hadm ybar.1 ybar.2)) :
        Euc2 → ℝ) ξ.1
    goalFunctional (paramMeasure setup4Problem.π_m) setup4SpatialGoal
        (setup4Problem.scSolution T_b p hp_mem κ Λ hadm) =
      ∑ ybar ∈ SGrid(p, hp_mem, κ, Λ).attach, ∑ ybar' ∈ SGrid(p, hp_mem, κ, Λ).attach,
        dotProduct (c ybar) (Matrix.mulVec (setup4ConvectionMatrix T_b) (c ybar')) *
          ∫ y, lagrangeBasisCont p κ Λ ybar.1 y * lagrangeBasisCont p κ Λ ybar'.1 y
            ∂uniformParamMeasure 10 := by
  dsimp only; rw [setup4_goalFunctional_scSolution_eq]; simp_rw [setup4Bilin_feSpace_eq_matrix]

end Setup4

end BenchmarkApplications

/-! ### 4. Nonlinear Non-Equality and Joint Non-Vacuity Witnesses -/

section ConcreteWitnesses
local notation "Icc1" => Set.Icc (-1 : ℝ) 1
local notation "Tb2" => uniformSquareInitialMesh 2 Nat.zero_lt_two
local notation "lt2" => FiniteElement.TaylorHood.lowerTri 2 Nat.zero_lt_two
local notation:max "mu(" P ")" => paramMeasure (ParamEllipticProblem.π_m P)

private abbrev iccPt (x : ℝ) (hx : x ∈ Icc1 := by norm_num) : Icc1 := ⟨x, hx⟩
private lemma mem_unitSquareOpens_of_coords {x : Euc2} (h0 : x.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : x.ofLp 1 ∈ Set.Ioo (0 : ℝ) 1) : x ∈ (unitSquareOpens : Set Euc2) := by
  rw [unitSquareOpens_coe]; exact ⟨h0, h1⟩
private lemma lowerTri_two_coord (r c : Fin 2) (k : Fin 3) :
    (lt2 r c).points k 0 = ((r : ℝ) + if k = 0 then 0 else 1) / 2 ∧
    (lt2 r c).points k 1 = ((c : ℝ) + if k = 2 then 1 else 0) / 2 := by
  fin_cases k <;> simp [FiniteElement.TaylorHood.lowerTri_points_zero,
    FiniteElement.TaylorHood.lowerTri_points_one, FiniteElement.TaylorHood.lowerTri_points_two,
    FiniteElement.TaylorHood.gridPoint_zero, FiniteElement.TaylorHood.gridPoint_one]
private lemma exists_twoLevel_orthogonal_unit_pair :
    ∃ (u₀ u₁ : H10(unitSquareOpens)), u₀ ∈ feSpace Tb2 ∧ ‖u₀‖ = 1 ∧
      u₁ ∈ feSpace (uniformRefine Tb2) ∧ ‖u₁‖ = 1 ∧ (∀ v ∈ feSpace Tb2, ⟪u₁, v⟫_ℝ = 0) := by
  classical
  let T_b := Tb2
  have hmem : ∀ r c : Fin 2, lt2 r c ∈ T_b.mesh := fun r c ↦
    (uniformSquareInitialMesh_mesh 2 Nat.zero_lt_two).symm ▸
      FiniteElement.TaylorHood.lowerTri_mem_uniformTriMesh (N := 2) Nat.zero_lt_two r c
  have hnotfr : ∀ {x : Euc2}, x ∈ (unitSquareOpens : Set Euc2) → x ∉ frontier _ :=
    fun hx hfr ↦ hfr.2 (unitSquareOpens.isOpen.interior_eq.symm ▸ hx)
  have hξ₀_int : (lt2 1 1).points 0 ∈ T_b.interiorVertices :=
    (SimplicialMesh2D.mem_interiorVertices_iff T_b).mpr
      ⟨T_b.mem_vertices_iff.mpr ⟨_, hmem 1 1, mem_triVertices_iff.mpr ⟨0, rfl⟩⟩, hnotfr
        (mem_unitSquareOpens_of_coords (by rw [(lowerTri_two_coord 1 1 0).1]; norm_num)
          (by rw [(lowerTri_two_coord 1 1 0).2]; norm_num))⟩
  let e₀ := hatBasis T_b ⟨_, hξ₀_int⟩; have he₀_pos : 0 < ‖e₀‖ := norm_hatBasis_pos _ _
  let a₀ : Euc2 := (lt2 0 0).points 2; let b₀ : Euc2 := (lt2 0 0).points 0
  have ha₀ := lowerTri_two_coord 0 0 2; have hb₀ := lowerTri_two_coord 0 0 0
  have hab₀_ne : a₀ ≠ b₀ := fun h ↦ by
    have h0 := congrArg (fun z : Euc2 ↦ z.ofLp 0) h; rw [ha₀.1, hb₀.1] at h0; norm_num at h0
  have hmid : ∀ i : Fin 2, (midpoint ℝ a₀ b₀).ofLp i = (a₀.ofLp i + b₀.ofLp i) / 2 := fun i ↦ by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; simp [PiLp.smul_apply, PiLp.add_apply]; ring
  have hξ₁_mem : midpoint ℝ a₀ b₀ ∈ newInteriorVertices T_b :=
    (mem_newInteriorVertices_iff_exists_edge T_b).mpr ⟨{a₀, b₀}, T_b.mem_edges_iff.mpr ⟨lt2 0 0,
      hmem 0 0, Finset.insert_subset (mem_triVertices_iff.mpr ⟨2, rfl⟩)
        (Finset.singleton_subset_iff.mpr (mem_triVertices_iff.mpr ⟨0, rfl⟩)),
      Finset.card_pair hab₀_ne⟩, (Geometry.SimplicialComplex.edgeMidpoint_pair hab₀_ne).symm,
      hnotfr (mem_unitSquareOpens_of_coords (by rw [hmid, ha₀.1, hb₀.1]; norm_num)
        (by rw [hmid, ha₀.2, hb₀.2]; norm_num))⟩
  let hinner : IsCoercive (innerSL ℝ (E := H10(unitSquareOpens))) := ⟨1, zero_lt_one, fun u ↦ by
    rw [innerSL_apply_apply ℝ, real_inner_self_eq_norm_sq, one_mul, sq]⟩
  have hc : CompleteSpace (feSpace T_b) :=
    (Submodule.isComplete_of_finiteDimensional (feSpace T_b)).completeSpace_coe
  let v₀ := fineMidpointHat T_b ⟨midpoint ℝ a₀ b₀, hξ₁_mem⟩
  let d := v₀ - hinner.galerkinProjector (feSpace T_b) v₀
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr fun h0 ↦ fineMidpointHat_ne_zero T_b ⟨_, hξ₁_mem⟩
    (Submodule.disjoint_def.mp (disjoint_feSpace_detailSpace T_b) v₀ ((sub_eq_zero.mp h0) ▸
      hinner.galerkinProjector_mem (feSpace T_b) v₀) (fineMidpointHat_mem_detailSpace T_b _))
  refine ⟨‖e₀‖⁻¹ • e₀, ‖d‖⁻¹ • d,
    (feSpace T_b).smul_mem _ (by rw [feSpace_def]; exact Submodule.subset_span ⟨_, rfl⟩),
    by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ he₀_pos.ne'],
    (feSpace (uniformRefine T_b)).smul_mem _ ((feSpace _).sub_mem
      (fineMidpointHat_mem_feSpace_uniformRefine T_b ⟨_, hξ₁_mem⟩) (feSpace_mono
        (isNVBRefinement_uniformRefine T_b) (hinner.galerkinProjector_mem (feSpace T_b) v₀))),
    by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd_pos.ne'], fun v hv ↦ by
      rw [inner_smul_left, RCLike.conj_to_real, ← innerSL_apply_apply ℝ d v,
        hinner.apply_sub_galerkinProjector_eq_zero _ v₀ hv, mul_zero]⟩
private def triPtMeasure : Measure Icc1 :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (iccPt 0) + (4 : ℝ≥0∞)⁻¹ • Measure.dirac (iccPt (-1)) +
    (4 : ℝ≥0∞)⁻¹ • Measure.dirac (iccPt 1)
private lemma isProbabilityMeasure_triPtMeasure : IsProbabilityMeasure triPtMeasure := ⟨by
  have hsum : (2 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = 1 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by norm_num), ENNReal.toReal_add (by simp)
      (by simp), ENNReal.toReal_add (by simp) (by simp)]; norm_num
  simp only [triPtMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, hsum]⟩
private lemma triPtMeasure_pos (q : Icc1) (hq : q = iccPt 0 ∨ q = iccPt (-1) ∨ q = iccPt 1) :
    0 < triPtMeasure {q} := by
  have hp : ∀ {d : ℝ≥0∞}, d ≠ ∞ → 0 < d⁻¹ * Measure.dirac q {q} :=
    fun hd ↦ by simp [ENNReal.inv_pos.mpr hd]
  simp only [triPtMeasure, add_apply, smul_apply, smul_eq_mul]
  rcases hq with rfl | rfl | rfl
  · exact (hp (by norm_num)).trans_le (le_self_add.trans le_self_add)
  · exact (hp (by norm_num)).trans_le (le_add_self.trans le_self_add)
  · exact (hp (by norm_num)).trans_le le_add_self
private lemma ae_triPtMeasure : ∀ᵐ t ∂triPtMeasure, t = iccPt 0 ∨ t = iccPt (-1) ∨ t = iccPt 1 := by
  let S : Set Icc1 := {iccPt 0, iccPt (-1), iccPt 1}
  have h0 : triPtMeasure Sᶜ = 0 := by
    simp [triPtMeasure, Measure.dirac_apply' _ (Set.toFinite S).measurableSet.compl, S]
  rw [ae_iff]; exact measure_mono_null (fun t ht ↦ by simp_all [S]) h0
private lemma integral_triPtMeasure (g : Icc1 → ℝ) : ∫ t, g t ∂triPtMeasure =
    (1 / 2 : ℝ) * g (iccPt 0) + (1 / 4 : ℝ) * g (iccPt (-1)) + (1 / 4 : ℝ) * g (iccPt 1) := by
  have hd : ∀ (d : ℝ≥0∞) (q : Icc1), d ≠ 0 → Integrable g (d⁻¹ • Measure.dirac q) :=
    fun _ _ h ↦ (integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr h)
  dsimp only [triPtMeasure]
  rw [integral_add_measure ((hd 2 _ (by norm_num)).add_measure (hd 4 _ (by norm_num)))
    (hd 4 _ (by norm_num)), integral_add_measure (hd 2 _ (by norm_num)) (hd 4 _ (by norm_num))]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul]; norm_num
private def diagAffineProblem (M : ℕ) [NeZero M] (c₁ : ℝ) (hc₁ : |c₁| ≤ 1)
    (w_u : H10(unitSquareOpens)) : ParamEllipticProblem unitSquareOpens M :=
  { π_m := fun _ ↦ triPtMeasure, instProb := fun _ ↦ isProbabilityMeasure_triPtMeasure,
    a := fun _ y ↦ 2 + c₁ * (y 0 : ℝ), aMin := 1, aMax := 3, aMin_pos := zero_lt_one,
    aMin_le_aMax := by norm_num,
    a_measurable := (by fun_prop : Continuous (Function.uncurry
      fun (_ : Euc2) (y : ParamDomain M) ↦ 2 + c₁ * (y 0 : ℝ))).aestronglyMeasurable,
    a_bounds_ae := Eventually.of_forall fun y ↦ Eventually.of_forall fun _ ↦ by
      have hy := abs_le.mp ((abs_mul c₁ (y 0 : ℝ)).trans_le
        (mul_le_mul hc₁ (abs_le.mpr (y 0).2) (abs_nonneg _) zero_le_one))
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩,
    F := InnerProductSpace.toDual ℝ H10(unitSquareOpens) w_u }
private lemma diagAffineProblem_isSampleAdmissible {M : ℕ} [NeZero M] {c₁ : ℝ} (hc₁ : |c₁| ≤ 1)
    (w_u : H10(unitSquareOpens)) (y : ParamDomain M)
    (hy : ∀ m : Fin M, y m = iccPt 0 ∨ y m = iccPt (-1) ∨ y m = iccPt 1) :
    (diagAffineProblem M c₁ hc₁ w_u).IsSampleAdmissible y := by
  by_contra hnot; have := isProbabilityMeasure_triPtMeasure
  have h0 : mu(diagAffineProblem M c₁ hc₁ w_u) {y} = 0 := measure_mono_null
    (Set.singleton_subset_iff.mpr hnot)
    (ae_iff.mp (diagAffineProblem M c₁ hc₁ w_u).ae_isSampleAdmissible)
  rw [paramMeasure_def, Measure.pi_singleton] at h0
  exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ (triPtMeasure_pos _ (hy m)).ne') h0
private lemma integral_triPt_eval_zero {M : ℕ} [NeZero M]
    (P : ParamEllipticProblem unitSquareOpens M) (hπ : P.π_m = fun _ ↦ triPtMeasure)
    (g : Icc1 → ℝ) (hg : Continuous g) : ∫ y : ParamDomain M, g (y 0) ∂mu(P) =
      (1 / 2 : ℝ) * g (iccPt 0) + (1 / 4 : ℝ) * g (iccPt (-1)) + (1 / 4 : ℝ) * g (iccPt 1) := by
  have := isProbabilityMeasure_triPtMeasure; rw [hπ, paramMeasure_def]
  have hmp := measurePreserving_eval (fun _ : Fin M ↦ triPtMeasure) (0 : Fin M)
  rw [← integral_map (measurable_pi_apply (0 : Fin M)).aemeasurable
    (hmp.map_eq ▸ hg.aestronglyMeasurable), hmp.map_eq, integral_triPtMeasure]
private lemma isGateauxC1_sq_strongDual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f₀ : StrongDual ℝ E) : IsGateauxC1 (fun w : E ↦ (f₀ w) ^ 2) (fun w : E ↦ (2 * f₀ w) • f₀) := by
  rw [show (fun w : E ↦ (f₀ w) ^ 2) = fun w ↦ (f₀.smulRight f₀) w w from funext fun _ ↦ sq _,
    show (fun w : E ↦ (2 * f₀ w) • f₀) = quadGoalDeriv (f₀.smulRight f₀) from funext fun _ ↦
      ContinuousLinearMap.ext fun _ ↦ by simp [quadGoalDeriv_apply]; ring]
  exact isGateauxC1_quadGoal (f₀.smulRight f₀)
private lemma sparseGridOnCube_singleton_one_facts {M : ℕ} (p : Fin M → ℕ → ℝ)
    (hp_mem : ∀ m k, p m k ∈ Icc1) (hp_inj : ∀ m, Function.Injective (p m))
    (hp0 : ∀ m, p m 0 = 0) (y₀ : ParamDomain M) (hy₀ : ∀ m, y₀ m = iccPt 0) :
    y₀ ∈ SGrid(p, hp_mem, ccNodeCount, {unitMultiIndex M}) ∧
      SGrid(p, hp_mem, ccNodeCount, {unitMultiIndex M}) = {y₀} ∧
      lagrangeBasisCont p ccNodeCount {unitMultiIndex M} y₀ = 1 := by
  classical
  have hy₀_mem : y₀ ∈ SGrid(p, hp_mem, ccNodeCount, {unitMultiIndex M}) :=
    mem_sparseGridOnCube_iff.mpr ⟨unitMultiIndex M, Finset.mem_singleton_self _, fun m ↦
      ⟨0, by simp [unitMultiIndex_apply, ccNodeCount_one], by rw [hp0 m, hy₀ m]⟩⟩
  have hy₀_sub : SGrid(p, hp_mem, ccNodeCount, {unitMultiIndex M}) = {y₀} :=
    (Finset.card_eq_one.mp (card_sparseGridOnCube_singleton_one hp_mem hp_inj ccNodeCount_one)).elim
      fun _ hz ↦ (Finset.mem_singleton.mp (hz ▸ hy₀_mem)) ▸ hz
  have hsum := sum_lagrangeBasisCont_eq_one hp_mem hp_inj
    ((boxExpansion_singleton_one ccNodeCount_one).symm ▸ Finset.mem_singleton_self _)
  rw [hy₀_sub, Finset.sum_singleton] at hsum; exact ⟨hy₀_mem, hy₀_sub, hsum⟩
private lemma scSolutionOfFn_singleton_ae {D : Opens Euc2}
    [Fact (Bornology.IsBounded (D : Set Euc2))] {M : ℕ} (P : ParamEllipticProblem D M)
    (T_b : SimplicialMesh2D D) (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Icc1)
    (hp_inj : ∀ m, Function.Injective (p m)) (hp0 : ∀ m, p m 0 = 0) (y₀ : ParamDomain M)
    (hy₀ : ∀ m, y₀ m = iccPt 0)
    (hadm : ∀ ybar ∈ SGrid(p, hp_mem, ccNodeCount, {unitMultiIndex M}), P.IsSampleAdmissible ybar)
    (rhs : ∀ y, P.IsSampleAdmissible y → H10Dual(D)) {v : H10(D)}
    (hv : ∀ hy, (P.samplewiseGalerkinOf T_b y₀ hy (rhs y₀ hy) : H10(D)) = v) :
    (P.scSolutionOfFn T_b p hp_mem ccNodeCount {unitMultiIndex M} hadm rhs :
      ParamDomain M → H10(D)) =ᵐ[mu(P)] fun _ ↦ v := by
  obtain ⟨hy₀_mem, hy₀_sub, hL⟩ := sparseGridOnCube_singleton_one_facts p hp_mem hp_inj hp0 y₀ hy₀
  rw [ParamEllipticProblem.scSolutionOfFn_def]
  refine (scInterpLp_ae_eq mu(P) 2 p hp_mem ccNodeCount {unitMultiIndex M} _).mono fun _ hy ↦
    hy.trans (by rw [scInterpCont_apply, Finset.sum_eq_single_of_mem y₀ hy₀_mem fun z hz hne ↦
      absurd (Finset.mem_singleton.mp (hy₀_sub ▸ hz)) hne, hL, ContinuousMap.one_apply,
      one_smul, dite_eq_left hy₀_mem, hv])
private lemma diagAffine_galerkin_eq {M : ℕ} [NeZero M] (c₁ : ℝ) (hc₁ : |c₁| ≤ 1)
    (u₀ u₁ : H10(unitSquareOpens)) (β : ℝ) (hu₀_mem : u₀ ∈ feSpace Tb2) (hu₀_norm : ‖u₀‖ = 1)
    (hu₁_mem : u₁ ∈ feSpace (uniformRefine Tb2)) (hu₁_orth : ∀ v ∈ feSpace Tb2, ⟪u₁, v⟫_ℝ = 0)
    (y : ParamDomain M) (hy : (diagAffineProblem M c₁ hc₁ (u₀ + β • u₁)).IsSampleAdmissible y)
    (hc_pos : 0 < 2 + c₁ * (y 0 : ℝ)) :
    let P := diagAffineProblem M c₁ hc₁ (u₀ + β • u₁)
    let f₀ : H10Dual(unitSquareOpens) := InnerProductSpace.toDual ℝ H10(unitSquareOpens) u₀
    let Q' : H10(unitSquareOpens) → H10Dual(unitSquareOpens) := fun w ↦ (2 * f₀ w) • f₀
    P.samplewiseSolution y hy = (2 + c₁ * (y 0 : ℝ))⁻¹ • (u₀ + β • u₁) ∧
    (P.enhancedSamplewiseGalerkin Tb2 y hy : H10(unitSquareOpens)) =
      (2 + c₁ * (y 0 : ℝ))⁻¹ • (u₀ + β • u₁) ∧
    (P.samplewiseGalerkin Tb2 y hy : H10(unitSquareOpens)) = (2 + c₁ * (y 0 : ℝ))⁻¹ • u₀ ∧
    (P.samplewiseNonlinearGalerkin Tb2 Q' y hy : H10(unitSquareOpens)) =
      (2 * (2 + c₁ * (y 0 : ℝ))⁻¹ ^ 2) • u₀ ∧
    (P.enhancedSamplewiseNonlinearGalerkin Tb2 Q' y hy : H10(unitSquareOpens)) =
      (2 * (2 + c₁ * (y 0 : ℝ))⁻¹ ^ 2) • u₀ := by
  let P := diagAffineProblem M c₁ hc₁ (u₀ + β • u₁)
  let f₀ : H10Dual(unitSquareOpens) := InnerProductSpace.toDual ℝ H10(unitSquareOpens) u₀
  let Q' : H10(unitSquareOpens) → H10Dual(unitSquareOpens) := fun w ↦ (2 * f₀ w) • f₀
  have hbil : ∀ w v : H10(unitSquareOpens), P.samplewiseBilin y hy w v =
      (2 + c₁ * (y 0 : ℝ)) * ⟪w, v⟫_ℝ := fun w v ↦ by
    rw [P.samplewiseBilin_apply, dirichletH10_inner_eq_integral, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ rfl)
  have hsol_v : ∀ v : H10(unitSquareOpens),
      P.samplewiseBilin y hy ((2 + c₁ * (y 0 : ℝ))⁻¹ • (u₀ + β • u₁)) v = P.F v := fun v ↦ by
    rw [hbil, inner_smul_left, RCLike.conj_to_real, mul_inv_cancel_left₀ hc_pos.ne']; rfl
  have hu_gal : (P.samplewiseGalerkin Tb2 y hy : H10(unitSquareOpens)) =
      (2 + c₁ * (y 0 : ℝ))⁻¹ • u₀ := (congrArg Subtype.val (P.eq_samplewiseGalerkin Tb2 y hy
    (u := ⟨_, (feSpace Tb2).smul_mem _ hu₀_mem⟩) fun v hv ↦ by
      rw [hbil, inner_smul_left, RCLike.conj_to_real, mul_inv_cancel_left₀ hc_pos.ne']
      change _ = ⟪u₀ + β • u₁, v⟫_ℝ
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hu₁_orth v hv]; ring)).symm
  have hgal : ∀ (T : SimplicialMesh2D unitSquareOpens), u₀ ∈ feSpace T →
      (P.samplewiseGalerkinOf T y hy (P.nlDualRhs Tb2 Q' y hy) : H10(unitSquareOpens)) =
        (2 * (2 + c₁ * (y 0 : ℝ))⁻¹ ^ 2) • u₀ := fun T hu₀T ↦
    (congrArg Subtype.val (P.eq_samplewiseGalerkinOf_dual T y hy (P.nlDualRhs Tb2 Q' y hy)
      (z := ⟨_, (feSpace T).smul_mem _ hu₀T⟩) fun v _ ↦ by
        rw [hbil, inner_smul_right, P.nlDualRhs_apply, hu_gal]
        simp only [Q', smul_apply, smul_eq_mul, f₀, InnerProductSpace.toDual_apply_apply,
          inner_smul_right, real_inner_self_eq_norm_sq, hu₀_norm]
        rw [real_inner_comm u₀ v]; field_simp [hc_pos.ne'])).symm
  have hU := feSpace_mono (isNVBRefinement_uniformRefine Tb2) hu₀_mem
  refine ⟨(P.eq_samplewiseSolution y hy hsol_v).symm, ?_, hu_gal,
    P.samplewiseNonlinearGalerkin_def .. ▸ hgal Tb2 hu₀_mem,
    P.enhancedSamplewiseNonlinearGalerkin_def .. ▸ P.enhancedSamplewiseGalerkinOf_def .. ▸
      hgal (uniformRefine Tb2) hU⟩
  rw [P.enhancedSamplewiseGalerkin_eq_of, P.enhancedSamplewiseGalerkinOf_def,
    ← P.samplewiseGalerkin_eq_samplewiseGalerkinOf]
  exact (congrArg Subtype.val (P.eq_samplewiseGalerkin (uniformRefine Tb2) y hy (u := ⟨_,
    (feSpace _).smul_mem _ ((feSpace _).add_mem hU ((feSpace _).smul_mem _ hu₁_mem))⟩)
    fun v _ ↦ hsol_v v)).symm
private lemma diagAffine_singleton_sc_summary {M : ℕ} [NeZero M] (c₁ : ℝ) (hc₁ : |c₁| ≤ 1)
    (u₀ u₁ : H10(unitSquareOpens)) (β : ℝ) (hu₀_mem : u₀ ∈ feSpace Tb2) (hu₀_norm : ‖u₀‖ = 1)
    (hu₁_mem : u₁ ∈ feSpace (uniformRefine Tb2)) (hu₁_orth : ∀ v ∈ feSpace Tb2, ⟪u₁, v⟫_ℝ = 0)
    (hadm : ∀ ybar ∈ SGrid((fun _ : Fin M ↦ ccDoubleSeq), (fun _ ↦ ccDoubleSeq_mem_Icc),
      ccNodeCount, {unitMultiIndex M}),
      (diagAffineProblem M c₁ hc₁ (u₀ + β • u₁)).IsSampleAdmissible ybar) :
    let P := diagAffineProblem M c₁ hc₁ (u₀ + β • u₁)
    let f₀ : H10Dual(unitSquareOpens) := InnerProductSpace.toDual ℝ H10(unitSquareOpens) u₀
    let Q' : H10(unitSquareOpens) → H10Dual(unitSquareOpens) := fun w ↦ (2 * f₀ w) • f₀
    let u_sc := P.scSolution Tb2 (fun _ ↦ ccDoubleSeq) (fun _ ↦ ccDoubleSeq_mem_Icc)
      ccNodeCount {unitMultiIndex M} hadm
    let z_sc := P.dualNonlinearSCSolution Tb2 (fun _ ↦ ccDoubleSeq)
      (fun _ ↦ ccDoubleSeq_mem_Icc) ccNodeCount {unitMultiIndex M} hadm Q'
    (u_sc : ParamDomain M → H10(unitSquareOpens)) =ᵐ[mu(P)] (fun _ ↦ (1 / 2 : ℝ) • u₀) ∧
    (z_sc : ParamDomain M → H10(unitSquareOpens)) =ᵐ[mu(P)] (fun _ ↦ (1 / 2 : ℝ) • u₀) ∧
    P.combinedRHS z_sc = 1 / 2 ∧ goalFunctional mu(P) (fun w ↦ (f₀ w) ^ 2) u_sc = 1 / 4 := by
  let P := diagAffineProblem M c₁ hc₁ (u₀ + β • u₁)
  let f₀ : H10Dual(unitSquareOpens) := InnerProductSpace.toDual ℝ H10(unitSquareOpens) u₀
  let Q' : H10(unitSquareOpens) → H10Dual(unitSquareOpens) := fun w ↦ (2 * f₀ w) • f₀
  let y₀ : ParamDomain M := fun _ ↦ iccPt 0
  have hgal := fun hy ↦ diagAffine_galerkin_eq c₁ hc₁ u₀ u₁ β hu₀_mem hu₀_norm hu₁_mem hu₁_orth
    y₀ hy (by simp [y₀]); have hc0 : (2 + c₁ * (y₀ 0 : ℝ))⁻¹ = 1 / 2 := by simp [y₀]
  have hu_ae : (P.scSolution Tb2 _ _ ccNodeCount {unitMultiIndex M} hadm :
      ParamDomain M → H10(unitSquareOpens)) =ᵐ[mu(P)] fun _ ↦ (1 / 2 : ℝ) • u₀ := by
    rw [P.scSolution_eq_scSolutionOf, P.scSolutionOf_def]
    exact scSolutionOfFn_singleton_ae P Tb2 _ _ (fun _ ↦ injective_ccDoubleSeq)
      (fun _ ↦ ccDoubleSeq_zero) y₀ (fun _ ↦ rfl) hadm _
      fun hy ↦ by rw [← P.samplewiseGalerkin_eq_samplewiseGalerkinOf, (hgal hy).2.2.1, hc0]
  have hz_ae : (P.dualNonlinearSCSolution Tb2 _ _ ccNodeCount {unitMultiIndex M} hadm Q' :
      ParamDomain M → H10(unitSquareOpens)) =ᵐ[mu(P)] fun _ ↦ (1 / 2 : ℝ) • u₀ :=
    P.dualNonlinearSCSolution_def .. ▸ scSolutionOfFn_singleton_ae P Tb2 _ _
      (fun _ ↦ injective_ccDoubleSeq) (fun _ ↦ ccDoubleSeq_zero) y₀ (fun _ ↦ rfl) hadm _
      fun hy ↦ by rw [← P.samplewiseNonlinearGalerkin_def, (hgal hy).2.2.2.1, hc0]; norm_num
  refine ⟨hu_ae, hz_ae, ?_, ?_⟩
  · rw [P.combinedRHS_apply]; trans ∫ _ : ParamDomain M, (1 / 2 : ℝ) ∂mu(P)
    · refine integral_congr_ae (hz_ae.mono fun _ hy ↦ ?_)
      dsimp only; rw [hy]; change ⟪u₀ + β • u₁, (1 / 2 : ℝ) • u₀⟫_ℝ = 1 / 2
      simp [inner_add_left, inner_smul_left, inner_smul_right, hu₀_norm, hu₁_orth u₀ hu₀_mem]
    · rw [integral_const, probReal_univ, one_smul]
  · rw [goalFunctional_def]; trans ∫ _ : ParamDomain M, (1 / 4 : ℝ) ∂mu(P)
    · refine integral_congr_ae (hu_ae.mono fun _ hy ↦ ?_)
      dsimp only; rw [hy, map_smul, smul_eq_mul]; change ((1 / 2 : ℝ) * ⟪u₀, u₀⟫_ℝ) ^ 2 = 1 / 4
      simp [hu₀_norm]; norm_num
    · rw [integral_const, probReal_univ, one_smul]

/-- **Nonlinear Non-Equality Witness (`goascfem_revised.tex`, line 1686)**:
Unlike for linear goal functionals, `\mathcal{F}(z_\bullet^{SC}) \ne \mathcal{Q}(u_\bullet^{SC})`
for a nonlinear quadratic goal functional `Q(w) = (f₀ w)^2` on `unitSquareOpens` with
`T_b = uniformSquareInitialMesh 2`. -/
theorem exists_combinedRHS_ne_goalFunctional_nonlinear :
    ∃ (P : ParamEllipticProblem unitSquareOpens 1)
      (hadm : ∀ ybar ∈ SGrid((fun _ ↦ ccDoubleSeq), (fun _ ↦ ccDoubleSeq_mem_Icc),
        ccNodeCount, ({unitMultiIndex 1} : Finset (Fin 1 → ℕ))), P.IsSampleAdmissible ybar)
      (f₀ : H10Dual(unitSquareOpens)),
      let T_b := uniformSquareInitialMesh 2 Nat.zero_lt_two
      let p1 : Fin 1 → ℕ → ℝ := fun _ ↦ ccDoubleSeq
      let hp1 : ∀ m k, p1 m k ∈ Set.Icc (-1 : ℝ) 1 := fun _ ↦ ccDoubleSeq_mem_Icc
      let Λ := ({unitMultiIndex 1} : Finset (Fin 1 → ℕ))
      let Q : H10(unitSquareOpens) → ℝ := fun w ↦ (f₀ w) ^ 2
      let Q' : H10(unitSquareOpens) → H10Dual(unitSquareOpens) := fun w ↦ (2 * f₀ w) • f₀
      IsGateauxC1 Q Q' ∧
      P.combinedRHS (P.dualNonlinearSCSolution T_b p1 hp1 ccNodeCount Λ hadm Q') ≠
        goalFunctional (paramMeasure P.π_m) Q (P.scSolution T_b p1 hp1 ccNodeCount Λ hadm) := by
  classical
  obtain ⟨u₀, u₁, hu₀_mem, hu₀_norm, hu₁_mem, _, hu₁_orth⟩ := exists_twoLevel_orthogonal_unit_pair
  let P := diagAffineProblem 1 1 (by norm_num) (u₀ + (0 : ℝ) • u₁)
  let f₀ : H10Dual(unitSquareOpens) := InnerProductSpace.toDual ℝ H10(unitSquareOpens) u₀
  obtain ⟨_, hy₀_sub, _⟩ := sparseGridOnCube_singleton_one_facts (fun _ ↦ ccDoubleSeq)
    (fun _ ↦ ccDoubleSeq_mem_Icc) (fun _ ↦ injective_ccDoubleSeq) (fun _ ↦ ccDoubleSeq_zero)
    (fun _ : Fin 1 ↦ iccPt 0) (fun _ ↦ rfl)
  have hadm : ∀ ybar ∈ SGrid((fun _ : Fin 1 ↦ ccDoubleSeq), (fun _ ↦ ccDoubleSeq_mem_Icc),
      ccNodeCount, {unitMultiIndex 1}), P.IsSampleAdmissible ybar := fun y hy ↦
    diagAffineProblem_isSampleAdmissible (by norm_num) _ y
      fun m ↦ Or.inl (congrFun (Finset.mem_singleton.mp (hy₀_sub ▸ hy)) m)
  obtain ⟨_, _, hF, hQ⟩ := diagAffine_singleton_sc_summary 1 (by norm_num) u₀ u₁ 0 hu₀_mem hu₀_norm
    hu₁_mem hu₁_orth hadm
  exact ⟨P, hadm, f₀, isGateauxC1_sq_strongDual f₀, by rw [hF, hQ]; norm_num⟩

local notation "cc2" => (fun _ : Fin 2 ↦ ccDoubleSeq)
local notation "hcc2" => (fun _ : Fin 2 ↦ ccDoubleSeq_mem_Icc)
local notation "Λ2" => ({unitMultiIndex 2} : Finset (Fin 2 → ℕ))

private lemma smolyakCross2D_coord_vals {ybar : ParamDomain 2}
    (hybar : ybar ∈ SGrid(cc2, hcc2, ccNodeCount, Λ2 ∪ reducedMargin Λ2)) (m : Fin 2) :
    ybar m = iccPt 0 ∨ ybar m = iccPt (-1) ∨ ybar m = iccPt 1 := by
  obtain ⟨ν, hν, hcoord⟩ := mem_sparseGridOnCube_iff.mp hybar; obtain ⟨j, hj, hjeq⟩ := hcoord m
  have hνm : ν m ≤ 2 := by
    rcases Finset.mem_union.mp hν with h1 | hrm
    · rw [Finset.mem_singleton.mp h1, unitMultiIndex_apply]; omega
    · obtain ⟨_, _, ⟨i, _, hupd⟩, _⟩ := (mem_reducedMargin_iff_of_one_le fun _ h _ ↦ by
        rw [Finset.mem_singleton.mp h, unitMultiIndex_apply]).mp hrm
      have hm_eq := congr_fun (Finset.mem_singleton.mp hupd) m
      fin_cases m <;> fin_cases i <;> simp_all [unitMultiIndex_apply]
  have hcc : ccNodeCount (ν m) ≤ 3 := (((isNodeCountFun_iff ccNodeCount).mp
    isNodeCountFun_ccNodeCount).1.monotone hνm).trans (ccNodeCount_of_two_le le_rfl).le
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    simp [Subtype.ext_iff, ← hjeq, ccDoubleSeq_zero, ccDoubleSeq_one, ccDoubleSeq_two, iccPt]

private lemma smolyakCross2D_coord0_vals {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Icc1 → ℝ) (v : E) {y : ParamDomain 2}
    (hy : y 0 = iccPt 0 ∨ y 0 = iccPt (-1) ∨ y 0 = iccPt 1) :
    scInterpCont cc2 hcc2 ccNodeCount (Λ2 ∪ reducedMargin Λ2) (fun ybar ↦ g (ybar 0) • v) y =
      g (y 0) • v := by
  let Λ : Finset (Fin 2 → ℕ) := Λ2 ∪ reducedMargin Λ2
  have hupd : Function.update (![2, 1] : Fin 2 → ℕ) 0 (![2, 1] 0 - 1) = unitMultiIndex 2 :=
    funext fun i ↦ by fin_cases i <;> simp [unitMultiIndex_apply]
  have h21 : ![2, 1] ∈ Λ := Finset.mem_union_right _ <| (mem_reducedMargin_iff_of_one_le
    fun _ h _ ↦ by rw [Finset.mem_singleton.mp h, unitMultiIndex_apply]).mpr ⟨fun i ↦
      by fin_cases i <;> decide, fun h ↦ absurd (congr_fun (Finset.mem_singleton.mp h) 0)
      (by simp), ⟨0, by decide, Finset.mem_singleton.mpr hupd⟩, fun m hm ↦
      by fin_cases m <;> [exact Finset.mem_singleton.mpr hupd; simp at hm]⟩
  classical
  have hbox : ∀ k ≤ 2, (fun i : Fin 2 ↦ (Finsupp.single (0 : Fin 2) k) i) ∈
      boxExpansion ccNodeCount Λ := fun k hk ↦ mem_boxExpansion_iff.mpr ⟨![2, 1], h21,
    fun m ↦ by fin_cases m <;> [simp [ccNodeCount_of_two_le]; simp [ccNodeCount_one]]; omega⟩
  let a0 := g (iccPt 0); let a1 := (g (iccPt 1) - g (iccPt (-1))) / 2
  let a2 := (g (iccPt 1) + g (iccPt (-1)) - 2 * g (iccPt 0)) / 2
  let q : MvPolynomial (Fin 2) ℝ := MvPolynomial.monomial 0 a0 +
    MvPolynomial.monomial (Finsupp.single 0 1) a1 + MvPolynomial.monomial (Finsupp.single 0 2) a2
  have hmono : ∀ k ≤ 2, ∀ c : ℝ, MvPolynomial.monomial (Finsupp.single (0 : Fin 2) k) c ∈
      LowerGrid.polySpace (boxExpansion ccNodeCount Λ) := fun k hk _ ↦ LowerGrid.mem_polySpace.mpr
    fun _ hμ ↦ (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)) ▸ hbox k hk
  have hq_mem : q ∈ LowerGrid.polySpace (boxExpansion ccNodeCount Λ) :=
    (LowerGrid.polySpace _).add_mem ((LowerGrid.polySpace _).add_mem
      (by simpa using hmono 0 (by omega) a0) (hmono 1 (by omega) a1)) (hmono 2 (by omega) a2)
  have hq_eval : ∀ z : ParamDomain 2, (z 0 = iccPt 0 ∨ z 0 = iccPt (-1) ∨ z 0 = iccPt 1) →
      LowerGrid.evalOnCube q z = g (z 0) := fun z hz ↦ by
    rw [LowerGrid.evalOnCube_apply]
    simp only [q, map_add, MvPolynomial.eval_monomial, Finsupp.prod_zero_index,
      Finsupp.prod_single_index (h := fun n e ↦ (z n : ℝ) ^ e) (pow_zero _), mul_one]
    rcases hz with h | h | h <;> rw [h] <;> dsimp only [iccPt, a0, a1, a2] <;> ring
  let q_interp : MvPolynomial (Fin 2) ℝ := ∑ ybar ∈ SGrid(cc2, hcc2, ccNodeCount, Λ),
    (LowerGrid.evalOnCube q ybar) • lagrangeBasisPoly cc2 ccNodeCount Λ ybar
  have hq_poly : q_interp = q := by
    rw [← LowerGrid.lowerInterpPoly_eq_self (fun _ ↦ injective_ccDoubleSeq)
      (isLowerFinset_boxExpansion ccNodeCount Λ) hq_mem]
    refine LowerGrid.lowerInterpPoly_unique (fun _ ↦ injective_ccDoubleSeq)
      (isLowerFinset_boxExpansion ccNodeCount Λ) (Submodule.sum_mem _ fun _ _ ↦
        Submodule.smul_mem _ _ (lagrangeBasisPoly_mem_polySpace _ _ _ _)) fun α hα ↦ ?_
    let yα : ParamDomain 2 := fun m ↦ ⟨cc2 m (α m), hcc2 m (α m)⟩
    have hyα : yα ∈ SGrid(cc2, hcc2, ccNodeCount, Λ) :=
      (sparseGridOnCube_def cc2 hcc2 ccNodeCount Λ).symm ▸ Finset.mem_image_of_mem _ hα
    have ho : MvPolynomial.eval (fun i ↦ cc2 i (α i)) q = LowerGrid.evalOnCube q yα :=
      (LowerGrid.evalOnCube_apply q yα).symm
    have hs : ∀ x : ParamDomain 2, MvPolynomial.eval (fun i ↦ cc2 i (α i))
        (lagrangeBasisPoly cc2 ccNodeCount Λ x) = lagrangeBasisCont cc2 ccNodeCount Λ x yα :=
      fun x ↦ by rw [lagrangeBasisCont_def, LowerGrid.evalOnCube_apply]
    simp only [q_interp, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, hs, ho]
    rw [Finset.sum_eq_single yα (fun _ _ hne ↦ by
      rw [lagrangeBasisCont_eval_of_ne hcc2 (fun _ ↦ injective_ccDoubleSeq) ccNodeCount Λ
        hyα hne.symm, mul_zero]) (fun hnot ↦ absurd hyα hnot),
      lagrangeBasisCont_eval_self hcc2 (fun _ ↦ injective_ccDoubleSeq) ccNodeCount Λ hyα, mul_one]
  have hsum_scalar : ∑ ybar ∈ SGrid(cc2, hcc2, ccNodeCount, Λ),
      lagrangeBasisCont cc2 ccNodeCount Λ ybar y * g (ybar 0) = g (y 0) := by
    have hev := congrArg (MvPolynomial.eval fun m ↦ (y m : ℝ)) hq_poly
    simp only [q_interp, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C] at hev
    rw [← hq_eval y hy, LowerGrid.evalOnCube_apply, ← hev]
    exact Finset.sum_congr rfl fun _ h ↦ by rw [hq_eval _ (smolyakCross2D_coord_vals h 0),
      mul_comm, lagrangeBasisCont_def, LowerGrid.evalOnCube_apply]
  rw [scInterpCont_apply, ← hsum_scalar, Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_smul ..
private lemma diagAffine_enhanced_ofFn_ae (P : ParamEllipticProblem unitSquareOpens 2)
    (T_b : SimplicialMesh2D unitSquareOpens)
    (hadm_hat : ∀ ybar ∈ SGrid(cc2, hcc2, ccNodeCount, Λ2 ∪ reducedMargin Λ2),
      P.IsSampleAdmissible ybar)
    (hpi0 : ∀ᵐ y : ParamDomain 2 ∂mu(P), y 0 = iccPt 0 ∨ y 0 = iccPt (-1) ∨ y 0 = iccPt 1)
    (rhs : ∀ y, P.IsSampleAdmissible y → H10Dual(unitSquareOpens))
    (u₀ fine_v base_v : H10(unitSquareOpens)) (g : Icc1 → ℝ)
    (hfine : ∀ hy, (P.samplewiseGalerkinOf (uniformRefine T_b) (fun _ ↦ iccPt 0) hy
      (rhs _ hy) : H10(unitSquareOpens)) = fine_v)
    (hbase : ∀ hy, (P.samplewiseGalerkinOf T_b (fun _ ↦ iccPt 0) hy
      (rhs _ hy) : H10(unitSquareOpens)) = base_v)
    (hcross : ∀ (ybar : ParamDomain 2) (hy : P.IsSampleAdmissible ybar),
      (P.samplewiseGalerkinOf T_b ybar hy (rhs ybar hy) : H10(unitSquareOpens)) = g (ybar 0) • u₀) :
    (P.enhancedSCSolutionOfFn T_b cc2 hcc2 ccNodeCount Λ2 hadm_hat rhs :
      ParamDomain 2 → H10(unitSquareOpens)) =ᵐ[mu(P)] fun y ↦ fine_v + g (y 0) • u₀ - base_v := by
  let y00 : ParamDomain 2 := fun _ ↦ iccPt 0; let Λ := Λ2 ∪ reducedMargin Λ2
  let hadm := P.restrictAdm cc2 hcc2 ccNodeCount Λ2 hadm_hat
  let S1 := P.scSolutionOfFn (uniformRefine T_b) cc2 hcc2 ccNodeCount Λ2 hadm rhs
  let S2 := P.scSolutionOfFn T_b cc2 hcc2 ccNodeCount Λ hadm_hat rhs
  let S3 := P.scSolutionOfFn T_b cc2 hcc2 ccNodeCount Λ2 hadm rhs
  have hae_fine := scSolutionOfFn_singleton_ae P (uniformRefine T_b) cc2 hcc2
    (fun _ ↦ injective_ccDoubleSeq) (fun _ ↦ ccDoubleSeq_zero) y00 (fun _ ↦ rfl) hadm rhs hfine
  have hae_base := scSolutionOfFn_singleton_ae P T_b cc2 hcc2
    (fun _ ↦ injective_ccDoubleSeq) (fun _ ↦ ccDoubleSeq_zero) y00 (fun _ ↦ rfl) hadm rhs hbase
  let fn : ParamDomain 2 → H10(unitSquareOpens) := fun ybar ↦ if hybar : ybar ∈
    SGrid(cc2, hcc2, ccNodeCount, Λ) then (P.samplewiseGalerkinOf T_b ybar
      (hadm_hat ybar hybar) (rhs ybar (hadm_hat ybar hybar)) : H10(unitSquareOpens)) else 0
  have hae_cross : (S2 : ParamDomain 2 → H10(unitSquareOpens)) =ᵐ[mu(P)] fun y ↦ g (y 0) • u₀ := by
    have hsc : scInterpCont cc2 hcc2 ccNodeCount Λ fn = scInterpCont cc2 hcc2 ccNodeCount Λ
        (fun ybar ↦ g (ybar 0) • u₀) := ContinuousMap.ext fun _ ↦ by
      simp only [scInterpCont_apply]
      exact Finset.sum_congr rfl fun _ hybar ↦ by dsimp only [fn]; rw [dite_eq_left hybar, hcross]
    rw [show S2 = P.scSolutionOfFn T_b cc2 hcc2 ccNodeCount Λ hadm_hat rhs from rfl,
      ParamEllipticProblem.scSolutionOfFn_def]
    filter_upwards [scInterpLp_ae_eq mu(P) 2 cc2 hcc2 ccNodeCount Λ fn, hpi0]
      with y hy hy0; rw [hy, hsc]; exact smolyakCross2D_coord0_vals g u₀ hy0
  rw [P.enhancedSCSolutionOfFn_eq T_b cc2 hcc2 ccNodeCount Λ2 hadm_hat rhs]
  filter_upwards [Lp.coeFn_sub (S1 + S2) S3, Lp.coeFn_add S1 S2, hae_fine, hae_cross, hae_base]
    with y h1 h2 h3 h4 h5
  change (S1 + S2 - S3) y = _; rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, h4, h5]

/-- **Joint Non-Vacuity Witness for Theorem 4**:
on `unitSquareOpens` with `T_b = uniformSquareInitialMesh 2`, `M = 2`, nonconstant affine
diffusion coefficient `a(x, y) = 2 + (1 / 2) y_0`, and lifted quadratic goal `Q(w) = (f₀ w)^2`,
there exist admissible collocation parameters, injective 1D nodes, `qSat_u = qSat_z = 1 / 2`,
strictly positive primal/dual/goal errors and estimates, both saturations, Theorem 4, cumulative
nonlinear dual indicator bounds, and `\mathcal{F}(z_\bullet^{SC}) \ne \mathcal{Q}(u_\bullet^{SC})`
simultaneously. -/
theorem exists_nontrivial_thm_error_estimate :
    ∃ (P : ParamEllipticProblem unitSquareOpens 2)
      (hadm_hat : ∀ ybar ∈ SGrid((fun _ ↦ ccDoubleSeq), (fun _ ↦ ccDoubleSeq_mem_Icc),
        ccNodeCount, ({unitMultiIndex 2} ∪ reducedMargin {unitMultiIndex 2})),
        P.IsSampleAdmissible ybar)
      (f₀ : H10Dual(unitSquareOpens)) (L_Q : ℝ) (_hL : 0 ≤ L_Q)
      (hQ_c1 : IsGateauxC1 (fun w ↦ (f₀ w) ^ 2) (fun w ↦ (2 * f₀ w) • f₀))
      (hQ_lip : ∀ w₁ w₂ : H10(unitSquareOpens),
        ‖((2 * f₀ w₁) • f₀) - ((2 * f₀ w₂) • f₀)‖ ≤ L_Q * ‖w₁ - w₂‖),
      let T_b := uniformSquareInitialMesh 2 Nat.zero_lt_two
      let pCC : Fin 2 → ℕ → ℝ := fun _ ↦ ccDoubleSeq
      let hpCC : ∀ m k, pCC m k ∈ Set.Icc (-1 : ℝ) 1 := fun _ ↦ ccDoubleSeq_mem_Icc
      let Λ := ({unitMultiIndex 2} : Finset (Fin 2 → ℕ))
      let hadm := P.restrictAdm pCC hpCC ccNodeCount Λ hadm_hat
      let Q : H10(unitSquareOpens) → ℝ := fun w ↦ (f₀ w) ^ 2
      let Q' : H10(unitSquareOpens) → H10Dual(unitSquareOpens) := fun w ↦ (2 * f₀ w) • f₀
      let Q_comb := goalFunctional (paramMeasure P.π_m) Q
      let Q'_comb := liftedGateauxDeriv (paramMeasure P.π_m) Q' hQ_c1 hQ_lip
      let u_sc := P.scSolution T_b pCC hpCC ccNodeCount Λ hadm
      let u_hat := P.enhancedSCSolution T_b pCC hpCC ccNodeCount Λ hadm_hat
      let z_sc := P.dualNonlinearSCSolution T_b pCC hpCC ccNodeCount Λ hadm Q'
      let z_hat := P.enhancedDualNonlinearSCSolution T_b pCC hpCC ccNodeCount Λ hadm_hat Q'
      let μ_est := P.spatialEstimate T_b pCC hpCC ccNodeCount Λ hadm
      let τ_est := P.paramEstimate T_b pCC hpCC ccNodeCount Λ hadm_hat
      let η_est := P.dualNonlinearSpatialEstimate T_b pCC hpCC ccNodeCount Λ hadm Q'
      let σ_est := P.dualNonlinearParamEstimate T_b pCC hpCC ccNodeCount Λ hadm_hat Q'
      (∀ m : Fin 2, Function.Injective (pCC m)) ∧
      (∃ y₁ y₂ : ParamDomain 2, ∃ x ∈ (unitSquareOpens : Set Euc2), P.a x y₁ ≠ P.a x y₂) ∧
      IsGateauxC1 Q_comb Q'_comb ∧ SatisfiesGateauxLip P Q'_comb (L_Q / P.aMin) ∧
      0 < ‖P.combinedSolution - u_sc‖ ∧ 0 < ‖P.combinedNonlinearDual Q'_comb - z_sc‖ ∧
      0 < |Q_comb P.combinedSolution - P.correctedGoal Q_comb u_sc z_sc| ∧
      0 < μ_est + τ_est ∧ 0 < η_est + σ_est ∧
      SatisfiesSaturation P.combinedSolution u_sc u_hat (1 / 2) ∧
      SatisfiesSaturation (P.combinedNonlinearDual Q'_comb) z_sc z_hat (1 / 2) ∧
      |Q_comb P.combinedSolution - P.correctedGoal Q_comb u_sc z_sc| ≤
        nonlinearGoalErrorConst P.aMax (L_Q / P.aMin) (1 / 2) (1 / 2) * (μ_est + τ_est) *
          (μ_est + τ_est + η_est + σ_est) ∧
      η_est ≤ (twoLevelMeshConst T_b / P.aMin) * P.cumulDualNonlinearSpatialIndicator T_b pCC
        hpCC ccNodeCount Λ hadm Q' ∧
      σ_est ≤ P.cumulDualNonlinearParamIndicator T_b pCC hpCC ccNodeCount Λ hadm_hat Q' ∧
      P.combinedRHS z_sc ≠ Q_comb u_sc := by
  classical
  obtain ⟨u₀, u₁, hu₀_mem, hu₀_norm, hu₁_mem, hu₁_norm, hu₁_orth⟩ :=
    exists_twoLevel_orthogonal_unit_pair
  let w_u : H10(unitSquareOpens) := u₀ + (10 : ℝ) • u₁
  let f₀ : H10Dual(unitSquareOpens) := InnerProductSpace.toDual ℝ H10(unitSquareOpens) u₀
  let p0 := iccPt 0; let p1 := iccPt (-1); let p2 := iccPt 1; let y00 : ParamDomain 2 := fun _ ↦ p0
  let P := diagAffineProblem 2 (1 / 2) (by norm_num) w_u
  have hp_inj : ∀ m : Fin 2, Function.Injective (cc2 m) := fun _ ↦ injective_ccDoubleSeq
  have hpi0 : ∀ᵐ y : ParamDomain 2 ∂mu(P), y 0 = p0 ∨ y 0 = p1 ∨ y 0 = p2 := by
    have := isProbabilityMeasure_triPtMeasure; rw [paramMeasure_def]
    exact (measurePreserving_eval (fun _ : Fin 2 ↦ triPtMeasure) 0).quasiMeasurePreserving.ae
      ae_triPtMeasure
  have hadm_hat : ∀ ybar ∈ SGrid(cc2, hcc2, ccNodeCount, Λ2 ∪ reducedMargin Λ2),
      P.IsSampleAdmissible ybar := fun _ hy ↦
    diagAffineProblem_isSampleAdmissible (by norm_num) w_u _ (smolyakCross2D_coord_vals hy)
  let hadm := P.restrictAdm cc2 hcc2 ccNodeCount Λ2 hadm_hat
  let c : Icc1 → ℝ := fun t ↦ 2 + (1 / 2 : ℝ) * (t : ℝ)
  have hc_pos : ∀ t : Icc1, 0 < c t := fun t ↦ by dsimp only [c]; linarith [t.2.1]
  have hf₀_norm : ‖f₀‖ = 1 := (InnerProductSpace.toDual ℝ _).norm_map u₀ ▸ hu₀_norm
  have hQ_c1 := isGateauxC1_sq_strongDual f₀
  have hQ_lip : ∀ w₁ w₂ : H10(unitSquareOpens),
      ‖((2 * f₀ w₁) • f₀) - ((2 * f₀ w₂) • f₀)‖ ≤ 2 * ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
    simpa [← sub_smul, norm_smul, ← mul_sub, hf₀_norm] using
      mul_le_mul_of_nonneg_left (f₀.le_opNorm (w₁ - w₂)) (by norm_num : (0 : ℝ) ≤ 2)
  let Q : H10(unitSquareOpens) → ℝ := fun w ↦ (f₀ w) ^ 2
  let Q' : H10(unitSquareOpens) → H10Dual(unitSquareOpens) := fun w ↦ (2 * f₀ w) • f₀
  let Q_comb := goalFunctional mu(P) Q; let Q'_comb := liftedGateauxDeriv mu(P) Q' hQ_c1 hQ_lip
  have horth01 : ⟪u₀, u₁⟫_ℝ = 0 := real_inner_comm u₁ u₀ ▸ hu₁_orth u₀ hu₀_mem
  have horth_sq : ∀ a b : ℝ, ‖a • u₀ + b • u₁‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
    rw [← real_inner_self_eq_norm_sq]; simp only [inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      hu₀_norm, hu₁_norm, horth01, hu₁_orth u₀ hu₀_mem]; ring
  have hsol := fun (y : ParamDomain 2) hy ↦ diagAffine_galerkin_eq (1 / 2) (by norm_num) u₀ u₁ 10
    hu₀_mem hu₀_norm hu₁_mem hu₁_orth y hy (hc_pos _)
  let u_sc := P.scSolution Tb2 cc2 hcc2 ccNodeCount Λ2 hadm
  let u_hat := P.enhancedSCSolution Tb2 cc2 hcc2 ccNodeCount Λ2 hadm_hat
  let z_sc := P.dualNonlinearSCSolution Tb2 cc2 hcc2 ccNodeCount Λ2 hadm Q'
  let z_hat := P.enhancedDualNonlinearSCSolution Tb2 cc2 hcc2 ccNodeCount Λ2 hadm_hat Q'
  obtain ⟨hu_sc_ae, hz_sc_ae, hRHS_z, hQ_usc⟩ := diagAffine_singleton_sc_summary (1 / 2)
    (by norm_num) u₀ u₁ 10 hu₀_mem hu₀_norm hu₁_mem hu₁_orth hadm
  have hc0 : (c (y00 0))⁻¹ = 1 / 2 := by dsimp only [c, y00, p0, iccPt]; norm_num
  have henh := diagAffine_enhanced_ofFn_ae P Tb2 hadm_hat hpi0
  have hu_hat_ae : (u_hat : ParamDomain 2 → H10(unitSquareOpens)) =ᵐ[mu(P)]
      fun y ↦ (c (y 0))⁻¹ • u₀ + (5 : ℝ) • u₁ := (P.enhancedSCSolution_def .. ▸
    P.enhancedSCSolutionOf_def .. ▸ henh (fun _ _ ↦ P.F) u₀ ((1 / 2 : ℝ) • u₀ + (5 : ℝ) • u₁)
      ((1 / 2 : ℝ) • u₀) (fun t ↦ (c t)⁻¹)
      (fun hy ↦ by rw [← P.enhancedSamplewiseGalerkinOf_def, ← P.enhancedSamplewiseGalerkin_eq_of,
        (hsol y00 hy).2.1, hc0, smul_add, smul_smul]; norm_num)
      (fun hy ↦ by rw [← P.samplewiseGalerkin_eq_samplewiseGalerkinOf, (hsol y00 hy).2.2.1, hc0])
      (fun ybar hy ↦ by rw [← P.samplewiseGalerkin_eq_samplewiseGalerkinOf, (hsol ybar hy).2.2.1])
      ).mono fun y hy ↦ by dsimp only at hy; rw [hy]; module
  have hz_hat_ae : (z_hat : ParamDomain 2 → H10(unitSquareOpens)) =ᵐ[mu(P)]
      fun y ↦ (2 * (c (y 0))⁻¹ ^ 2) • u₀ := (P.enhancedDualNonlinearSCSolution_def .. ▸
    henh (P.nlDualRhs Tb2 Q') u₀ ((1 / 2 : ℝ) • u₀) ((1 / 2 : ℝ) • u₀) (fun t ↦ 2 * (c t)⁻¹ ^ 2)
      (fun hy ↦ by rw [← P.enhancedSamplewiseGalerkinOf_def,
        ← P.enhancedSamplewiseNonlinearGalerkin_def, (hsol y00 hy).2.2.2.2, hc0]; norm_num)
      (fun hy ↦ by rw [← P.samplewiseNonlinearGalerkin_def, (hsol y00 hy).2.2.2.1, hc0]; norm_num)
      (fun ybar hy ↦ by rw [← P.samplewiseNonlinearGalerkin_def, (hsol ybar hy).2.2.2.1])
      ).mono fun y hy ↦ by dsimp only at hy; rw [hy]; module
  have hu_sol : (P.combinedSolution : ParamDomain 2 → H10(unitSquareOpens)) =ᵐ[mu(P)]
      fun y ↦ (c (y 0))⁻¹ • (u₀ + (10 : ℝ) • u₁) := by
    filter_upwards [P.ae_isSampleAdmissible,
      P.combinedSolution_eq_samplewiseSolutionLp ▸ P.samplewiseSolutionLp_ae_eq 2] with y hy huy
    rw [huy hy, (hsol y hy).1]
  have hfw : f₀ (u₀ + (10 : ℝ) • u₁) = 1 := by simp [f₀, InnerProductSpace.toDual_apply_apply,
    inner_add_right, inner_smul_right, hu₀_norm, horth01]
  have hz_eq : P.combinedNonlinearDual Q'_comb = z_hat := by
    refine (P.eq_combinedNonlinearDual Q'_comb fun v ↦ ?_).symm
    rw [P.combinedBilin_apply_eq_integral, liftedGateauxDeriv_apply]; refine integral_congr_ae ?_
    filter_upwards [P.ae_isSampleAdmissible, hu_sol, hz_hat_ae] with y hy huy hzy
    have hbil : ∀ w, P.samplewiseBilin y hy (v y) w = c (y 0) * ⟪v y, w⟫_ℝ := fun w ↦ by
      rw [P.samplewiseBilin_apply, dirichletH10_inner_eq_integral, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ rfl)
    rw [← P.samplewiseBilin_apply y hy, huy, hzy, hbil, inner_smul_right]
    simp only [Q', smul_apply, smul_eq_mul, map_smul, hfw, mul_one]; dsimp only [c, f₀]
    rw [real_inner_comm u₀ (v y), InnerProductSpace.toDual_apply_apply]; field_simp [(hc_pos _).ne']
  have hc_inv : Continuous (fun t : Icc1 ↦ (c t)⁻¹) :=
    (by fun_prop : Continuous c).inv₀ fun t ↦ (hc_pos t).ne'
  have hc_vals : c p0 = 2 ∧ c p1 = 3 / 2 ∧ c p2 = 5 / 2 := by simp [c, p0, p1, p2, iccPt]; norm_num
  have hnorm_sq : ∀ (W : CombinedSpace unitSquareOpens mu(P)) (α β : Icc1 → ℝ), Continuous α →
      Continuous β → (W : ParamDomain 2 → H10(unitSquareOpens)) =ᵐ[mu(P)] (fun y ↦ α (y 0) • u₀ +
      β (y 0) • u₁) → ‖W‖ ^ 2 = (1 / 2 : ℝ) * (α p0 ^ 2 + β p0 ^ 2) + (1 / 4 : ℝ) * (α p1 ^ 2 +
      β p1 ^ 2) + (1 / 4 : ℝ) * (α p2 ^ 2 + β p2 ^ 2) := fun W α β hα hβ hW ↦ by
    have hae : (fun y ↦ ⟪W y, W y⟫_ℝ) =ᵐ[mu(P)] fun y ↦ α (y 0) ^ 2 + β (y 0) ^ 2 :=
      hW.mono fun _ hy ↦ by dsimp only; rw [real_inner_self_eq_norm_sq, hy, horth_sq]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae hae,
      integral_triPt_eval_zero P rfl (fun t ↦ α t ^ 2 + β t ^ 2) ((hα.pow 2).add (hβ.pow 2))]
  have hu_sc_sq := hnorm_sq (P.combinedSolution - u_sc) (fun t ↦ (c t)⁻¹ - 1 / 2)
    (fun t ↦ (c t)⁻¹ * 10) (hc_inv.sub continuous_const) (hc_inv.mul continuous_const)
    (by filter_upwards [Lp.coeFn_sub P.combinedSolution u_sc, hu_sol, hu_sc_ae]
        with y hsub huy hwy; rw [hsub, Pi.sub_apply, huy, hwy]; module)
  have hu_hat_sq := hnorm_sq (P.combinedSolution - u_hat) (fun _ ↦ 0) (fun t ↦ (c t)⁻¹ * 10 - 5)
    continuous_const ((hc_inv.mul continuous_const).sub continuous_const)
    (by filter_upwards [Lp.coeFn_sub P.combinedSolution u_hat, hu_sol, hu_hat_ae]
        with y hsub huy hwy; rw [hsub, Pi.sub_apply, huy, hwy]; module)
  have hz_sc_sq := hnorm_sq (P.combinedNonlinearDual Q'_comb - z_sc)
    (fun t ↦ 2 * (c t)⁻¹ ^ 2 - 1 / 2) (fun _ ↦ 0)
    ((continuous_const.mul (hc_inv.pow 2)).sub continuous_const) continuous_const
    (by filter_upwards [Lp.coeFn_sub (P.combinedNonlinearDual Q'_comb) z_sc, hz_hat_ae, hz_sc_ae]
        with y hsub hzc hzsc; rw [hsub, Pi.sub_apply, hz_eq, hzc, hzsc]; module)
  rw [hc_vals.1, hc_vals.2.1, hc_vals.2.2] at hu_sc_sq hu_hat_sq hz_sc_sq
  have ⟨hu_sc_pos, hz_sc_pos⟩ : 0 < ‖P.combinedSolution - u_sc‖ ∧
      0 < ‖P.combinedNonlinearDual Q'_comb - z_sc‖ :=
    ⟨norm_pos_iff.mpr fun h0 ↦ by rw [h0] at hu_sc_sq; norm_num at hu_sc_sq,
     norm_pos_iff.mpr fun h0 ↦ by rw [h0] at hz_sc_sq; norm_num at hz_sc_sq⟩
  have hsat_u : SatisfiesSaturation P.combinedSolution u_sc u_hat (1 / 2) :=
    (satisfiesSaturation_iff ..).mpr ⟨by norm_num, by norm_num, le_of_sq_le_sq
      (by rw [mul_pow, hu_hat_sq, hu_sc_sq]; norm_num) (mul_nonneg (by norm_num) (norm_nonneg _))⟩
  have hsat_z : SatisfiesSaturation (P.combinedNonlinearDual Q'_comb) z_sc z_hat (1 / 2) := by
    rw [satisfiesSaturation_iff, hz_eq, sub_self, norm_zero]; norm_num
  have hB_sc : P.combinedBilin u_sc z_sc = 1 / 2 := by
    have hB : (fun y ↦ ∫ x in unitSquareOpens, P.a x y * ⟪gradientₗᵢ unitSquareOpens
        (u_sc y) x, gradientₗᵢ unitSquareOpens (z_sc y) x⟫_ℝ ∂volume) =ᵐ[mu(P)]
        fun y ↦ c (y 0) * (1 / 4 : ℝ) := by
      filter_upwards [hu_sc_ae, hz_sc_ae] with y hy1 hy2
      rw [hy1, hy2]; simp_rw [show ∀ x : Euc2, P.a x y = c (y 0) from fun _ ↦ rfl]
      rw [integral_const_mul, ← dirichletH10_inner_eq_integral, real_inner_self_eq_norm_sq,
        norm_smul, Real.norm_of_nonneg (by norm_num), hu₀_norm]; norm_num
    rw [P.combinedBilin_apply_eq_integral, integral_congr_ae hB, integral_mul_const,
      integral_triPt_eval_zero P rfl c (by fun_prop), hc_vals.1, hc_vals.2.1, hc_vals.2.2]
    norm_num
  have hQ_u : goalFunctional mu(P) (fun w ↦ (f₀ w) ^ 2) P.combinedSolution =
      (1 / 2 : ℝ) * (c p0)⁻¹ ^ 2 + (1 / 4 : ℝ) * (c p1)⁻¹ ^ 2 + (1 / 4 : ℝ) * (c p2)⁻¹ ^ 2 := by
    have hq : (fun y ↦ (f₀ (P.combinedSolution y)) ^ 2) =ᵐ[mu(P)] fun y ↦ (c (y 0))⁻¹ ^ 2 :=
      hu_sol.mono fun y huy ↦ by dsimp only; rw [huy, map_smul, smul_eq_mul, hfw, mul_one]
    rw [goalFunctional_def, integral_congr_ae hq,
      integral_triPt_eval_zero P rfl (fun t ↦ (c t)⁻¹ ^ 2) (hc_inv.pow 2),
      hc_vals.1, hc_vals.2.1, hc_vals.2.2]
  refine ⟨P, hadm_hat, f₀, 2, by norm_num, hQ_c1, hQ_lip, hp_inj,
    ⟨y00, fun m ↦ if m = 0 then p1 else p0, WithLp.toLp 2 ![1 / 2, 1 / 2],
      mem_unitSquareOpens_of_coords (by simp; norm_num) (by simp; norm_num),
      by simp [P, diagAffineProblem, y00, p0, p1, iccPt]⟩,
    isGateauxC1_goalFunctional mu(P) hQ_c1 hQ_lip,
    satisfiesGateauxLip_liftedGateauxDeriv P Q' (by norm_num) hQ_c1 hQ_lip, hu_sc_pos, hz_sc_pos,
    by rw [P.correctedGoal_def, hQ_u, hRHS_z, hB_sc, hQ_usc]; norm_num,
    by have h := P.norm_sub_scSolution_le Tb2 cc2 hcc2 ccNodeCount Λ2 hp_inj hadm_hat hsat_u
       change ‖P.combinedSolution - u_sc‖ ≤ _ at h; norm_num at h; linarith,
    by have h := P.norm_combinedNonlinearDual_sub_dualNonlinearSCSolution_le Tb2 cc2 hcc2
         ccNodeCount Λ2 hp_inj hadm_hat Q'_comb Q' hsat_z
       change ‖P.combinedNonlinearDual Q'_comb - z_sc‖ ≤ _ at h; norm_num at h; linarith,
    hsat_u, hsat_z,
    P.thm_error_estimate_lifted _ _ _ _ _ _ (by norm_num) hQ_c1 hQ_lip hp_inj hsat_u hsat_z,
    P.dualNonlinearSpatialEstimate_le_cumulDualNonlinearSpatialIndicator ..,
    P.dualNonlinearParamEstimate_le_cumulDualNonlinearParamIndicator ..,
    by rw [hRHS_z, hQ_usc]; norm_num⟩
end ConcreteWitnesses
end Papers.arxiv_2406_05028
end
