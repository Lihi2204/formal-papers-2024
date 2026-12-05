module

/- Source paper attribution (adapted work):
   Adapted from Christian Offen (https://arxiv.org/abs/2407.07642); copyright (c) 2024 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2407_07642/README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, "Machine learning of discrete field theories with guaranteed convergence and
uncertainty quantification", arXiv:2407.07642, https://arxiv.org/abs/2407.07642.
Original paper copyright (c) 2024 Christian Offen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2407_07642/README.md.
-/

public import Papers.arxiv_2407_07642.C1ClosureSpace
public import Papers.arxiv_2407_07642.DiscreteLagrangian
public import Papers.arxiv_2407_07642.GaussianProcessRKHS

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Data-Driven Framework, Posterior Gaussian Process, and Uncertainty Quantification

This module formalizes Section 3 (`\label{sec:MLSetting}`,
Eqs. `eq:PhibM`, `eq:ThetaMatLd`, `eq:LdPosterior`, `eq:CovPosteriorLd`, `eq:ConvexOpt`, and
Remark `Normalisation`) together with the posterior uncertainty quantification formula
Eq. `eq:StndDEL` (`Experiment_DiscreteWave.tex`) and exact training-data zero-uncertainty
property (`Experiment_SE.tex`) of Christian Offen, *Machine learning of discrete field theories
with guaranteed convergence and uncertainty quantification* (`arXiv:2407.07642v1`).

1. **Bounded linear $\mathcal{C}^1(\overline{\Omega})$ operators (`DEL`, `Mm⁻`, `Mm⁺`, `ev`)**:
   four-point dual partial gradient extractors `dualToGrad4Pt1..4` and bounded linear operators
   `c1Del3PtCLM`, `c1MmMinus3PtCLM`, `c1MmPlus3PtCLM`, `c1Ev3PtCLM` on `C1ClosureSpace Ω` and
   `c1Del4PtCLM`, `c1MmMinus4PtCLM`, `c1MmPlus4PtCLM`, `c1Ev4PtCLM` on `C1ClosureSpace Ω₄`,
   together with their exact agreement with `del3Pt`, `mmMinus3Pt`, `mmPlus3Pt`, `del4Pt`,
   `mmMinus4Pt`, `mmPlus4Pt`, and `extendZeroOnClosure` on interior stencils.
2. **Bundled observation operator $\Phi_b^M$ and scalar coordinate flattening**:
   structured index `ObsIndex M d = (Fin M × Fin d) ⊕ Fin d ⊕ Unit`, explicit flattening
   equivalence `obsIndexEquiv M d : ObsIndex M d ≃ Fin ((M + 1) * d + 1)`, target vector
   `targetVec M pb cb`, bundled continuous linear maps `phiBM3Pt` and `phiBM4Pt`, flattened
   scalar functional families `obsFunctionals3Pt` and `obsFunctionals4Pt` (bundled via
   `StencilFamily3Pt` and `StencilFamily4Pt`), and exact constraint equivalences.
3. **9-block Gram matrix $\Theta$, posterior mean $L_d^M$, posterior covariance
   $\mathcal{K}_{\Phi_b^M}$, convex optimal recovery, and uncertainty quantification**:
   `thetaMatrix3Pt`, `thetaMatrix4Pt`, all nine block entry identities of Eq. `eq:ThetaMatLd` and
   their kernel-action formulas `Φ (x ↦ Ψ (RKHS.scalarKer U x))` (`Ψ^1 Φ^2 K`), posterior mean
   Lagrangians `learnedLagrangian3Pt` / `learnedLagrangian4Pt`, posterior covariance operators
   `learnedCovOp3Pt` / `learnedCovOp4Pt`, exact interpolation (`DEL = 0`, `Mm⁻ = p_b`, `ev = c_b`),
   unique minimum-norm characterization Eq. `eq:ConvexOpt`, Gaussian posterior residual properties
   and standard deviation formula Eq. `eq:StndDEL`, and identically zero posterior `DEL`
   uncertainty on all observed training stencils.
4. **Gauge compatibility of normalisation & concrete polynomial RKHS witness**:
   compatibility of `(Mm⁻, ev) = (p_b, c_b)` with gauge equivalence on `C1ClosureSpace Ω` and
   `C1ClosureSpace Ω₄`, dimension/constant-shift counterexamples for `ml_method.tex` line 75, and
   a concrete `d = 1` quadratic RKHS witness over the open ball `Metric.ball 0 2 ⊆ ThreePtDomain 1`
   recovering a nontrivial discrete Lagrangian from stencil data.

## Main declarations

* Four-point dual extractors and $\mathcal{C}^1(\overline{\Omega})$ operators:
  `Papers.arxiv_2407_07642.inj4Pt1`, `Papers.arxiv_2407_07642.inj4Pt2`,
  `Papers.arxiv_2407_07642.inj4Pt3`,
  `Papers.arxiv_2407_07642.inj4Pt4`, `Papers.arxiv_2407_07642.dualToGrad4Pt1`,
  `Papers.arxiv_2407_07642.dualToGrad4Pt2`, `Papers.arxiv_2407_07642.dualToGrad4Pt3`,
  `Papers.arxiv_2407_07642.dualToGrad4Pt4`, `Papers.arxiv_2407_07642.c1Del3PtCLM`,
  `Papers.arxiv_2407_07642.c1MmMinus3PtCLM`, `Papers.arxiv_2407_07642.c1MmPlus3PtCLM`,
  `Papers.arxiv_2407_07642.c1Ev3PtCLM`, `Papers.arxiv_2407_07642.c1Del4PtCLM`,
  `Papers.arxiv_2407_07642.c1MmMinus4PtCLM`, `Papers.arxiv_2407_07642.c1MmPlus4PtCLM`,
  `Papers.arxiv_2407_07642.c1Ev4PtCLM`.
* Bundled stencil data and observation operators: `Papers.arxiv_2407_07642.ObsIndex`,
  `Papers.arxiv_2407_07642.obsIndexEquiv`, `Papers.arxiv_2407_07642.targetVec`,
  `Papers.arxiv_2407_07642.StencilFamily3Pt`, `Papers.arxiv_2407_07642.StencilFamily4Pt`,
  `Papers.arxiv_2407_07642.obsDel3Pt`, `Papers.arxiv_2407_07642.obsMmMinus3Pt`,
  `Papers.arxiv_2407_07642.obsEv3Pt`, `Papers.arxiv_2407_07642.phiBM3Pt`,
  `Papers.arxiv_2407_07642.obsFunctionals3Pt`,
  `Papers.arxiv_2407_07642.forall_obsFunctionals3Pt_eq_iff`,
  `Papers.arxiv_2407_07642.obsDel4Pt`, `Papers.arxiv_2407_07642.obsMmMinus4Pt`,
  `Papers.arxiv_2407_07642.obsEv4Pt`, `Papers.arxiv_2407_07642.phiBM4Pt`,
  `Papers.arxiv_2407_07642.obsFunctionals4Pt`,
  `Papers.arxiv_2407_07642.forall_obsFunctionals4Pt_eq_iff`,
  `Papers.arxiv_2407_07642.theta_dim_ne_without_ev_row`,
  `Papers.arxiv_2407_07642.const_shift_undetected_without_ev`.
* Gram matrix $\Theta$, posterior mean, covariance, optimal recovery & uncertainty:
  `Papers.arxiv_2407_07642.apply_rkhsCovOp_eq_scalarKer_action`,
  `Papers.arxiv_2407_07642.posteriorCovBilin_eq_scalarKer_action`,
  `Papers.arxiv_2407_07642.posterior_observable_uncertainty`,
  `Papers.arxiv_2407_07642.thetaMatrix3Pt`, `Papers.arxiv_2407_07642.thetaMatrix4Pt`,
  `Papers.arxiv_2407_07642.thetaMatrix3Pt_blocks`,
  `Papers.arxiv_2407_07642.thetaMatrix4Pt_blocks`,
  `Papers.arxiv_2407_07642.thetaMatrix3Pt_scalarKer_blocks`,
  `Papers.arxiv_2407_07642.thetaMatrix4Pt_scalarKer_blocks`,
  `Papers.arxiv_2407_07642.learnedLagrangian3Pt`, `Papers.arxiv_2407_07642.learnedCovOp3Pt`,
  `Papers.arxiv_2407_07642.learnedLagrangian3Pt_satisfies_constraints`,
  `Papers.arxiv_2407_07642.learnedLagrangian3Pt_unique_min_norm`,
  `Papers.arxiv_2407_07642.del3Pt_posterior_uncertainty`,
  `Papers.arxiv_2407_07642.del3Pt_posterior_stdDev_training_eq_zero`,
  `Papers.arxiv_2407_07642.learnedLagrangian4Pt`, `Papers.arxiv_2407_07642.learnedCovOp4Pt`,
  `Papers.arxiv_2407_07642.learnedLagrangian4Pt_satisfies_constraints`,
  `Papers.arxiv_2407_07642.learnedLagrangian4Pt_unique_min_norm`,
  `Papers.arxiv_2407_07642.del4Pt_posterior_uncertainty`,
  `Papers.arxiv_2407_07642.del4Pt_posterior_stdDev_training_eq_zero`.
* Normalisation gauge compatibility & concrete 3-point RKHS witness:
  `Papers.arxiv_2407_07642.exists_c1GaugeEquiv_normalise3Pt_mmMinus`,
  `Papers.arxiv_2407_07642.exists_c1GaugeEquiv_normalise4Pt_mmMinus`,
  `Papers.arxiv_2407_07642.QuadFeature3Pt`, `Papers.arxiv_2407_07642.quadFeatureMap`,
  `Papers.arxiv_2407_07642.quadKernel3Pt`, `Papers.arxiv_2407_07642.QuadRKHS3Pt`,
  `Papers.arxiv_2407_07642.kernel_quadRKHS3Pt_eq`, `Papers.arxiv_2407_07642.quadRKHSToC1CLM`,
  `Papers.arxiv_2407_07642.quadRKHS3Pt_joint_witness`.

## Source correspondence

* `\label{sec:MLSetting}` (`ml_method.tex` lines 3–27): `apply_rkhsCovOp_eq_scalarKer_action`,
  `c1Del3PtCLM`, `c1Del4PtCLM`.
* `\label{sec:PosteriorComputation}` and `\label{eq:PhibM}` (`ml_method.tex` lines 28–69):
  `ObsIndex`, `obsIndexEquiv`, `targetVec`, `StencilFamily3Pt`, `StencilFamily4Pt`, `phiBM3Pt`,
  `phiBM4Pt`, `obsFunctionals3Pt`, `obsFunctionals4Pt`, `forall_obsFunctionals3Pt_eq_iff`,
  `forall_obsFunctionals4Pt_eq_iff`.
* `\label{eq:ThetaMatLd}`, `\label{eq:CovPosteriorLd}` (`ml_method.tex`
  lines 72–130): `thetaMatrix3Pt`, `thetaMatrix4Pt`, `thetaMatrix3Pt_blocks`,
  `thetaMatrix4Pt_blocks`, `thetaMatrix3Pt_scalarKer_blocks`, `thetaMatrix4Pt_scalarKer_blocks`,
  `posteriorCovBilin_eq_scalarKer_action`, `learnedLagrangian3Pt`, `learnedLagrangian4Pt`,
  `learnedCovOp3Pt`, `learnedCovOp4Pt`, `learnedLagrangian3Pt_satisfies_constraints`,
  `learnedLagrangian4Pt_satisfies_constraints`.
* Remark `Normalisation` and `\label{eq:ConvexOpt}` (`ml_method.tex` lines 133–143):
  `learnedLagrangian3Pt_unique_min_norm`, `learnedLagrangian4Pt_unique_min_norm`,
  `exists_c1GaugeEquiv_normalise3Pt_mmMinus`, `exists_c1GaugeEquiv_normalise4Pt_mmMinus`.
* `\label{eq:StndDEL}` (`Experiment_DiscreteWave.tex` lines 43–50) and exact training-stencil
  zero uncertainty (`Experiment_SE.tex` lines 85–87): `del3Pt_posterior_uncertainty`,
  `del3Pt_posterior_stdDev_training_eq_zero`, `del4Pt_posterior_uncertainty`,
  `del4Pt_posterior_stdDev_training_eq_zero`.

## Formalization Notes

* **`ml_method.tex` line 75**: Line 75 writes
  $\Theta \in \mathbb{R}^{(M+1)d \times (M+1)d}$, whereas $\Phi_b^M$ in `\eqref{eq:PhibM}` maps
  into $(\mathbb{R}^d)^M \times \mathbb{R}^d \times \mathbb{R} \cong \mathbb{R}^{(M+1)d + 1}$ and
  the block display in `\eqref{eq:ThetaMatLd}` has $M$ blocks of size $d$ ($\mathrm{DEL}$), one
  block of size $d$ ($\mathrm{Mm}^-$), and one scalar row/column ($\mathrm{ev}$), giving dimension
  $((M + 1) d + 1) \times ((M + 1) d + 1)$. We formalize the true dimension `(M + 1) * d + 1` via
  `obsIndexEquiv M d`, prove `(M + 1) * d ≠ (M + 1) * d + 1` (`theta_dim_ne_without_ev_row`), and
  demonstrate that omitting the scalar `ev` row leaves constant shifts $L_d + c$ undetected
  (`const_shift_undetected_without_ev`).
-/

public noncomputable section
open Filter Finset InnerProductSpace Matrix MeasureTheory Metric ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal InnerProductSpace

namespace Papers.arxiv_2407_07642

/-! ### 1. Four-Point Partial Extractors and $\mathcal{C}^1(\overline{\Omega})$ Operators -/

section FourPtDualExtractors
variable {d : ℕ}
/-- First-factor inclusion `v ↦ (v, 0, 0, 0)` into `FourPtDomain d`. -/
def inj4Pt1 (d : ℕ) : FieldVec d →L[ℝ] FourPtDomain d :=
  ContinuousLinearMap.inl ℝ (FieldVec d) (ThreePtDomain d)
/-- Second-factor inclusion `v ↦ (0, v, 0, 0)` into `FourPtDomain d`. -/
def inj4Pt2 (d : ℕ) : FieldVec d →L[ℝ] FourPtDomain d :=
  (ContinuousLinearMap.inr ℝ (FieldVec d) (ThreePtDomain d)).comp
    (ContinuousLinearMap.inl ℝ (FieldVec d) (TwoPtDomain d))
/-- Third-factor inclusion `v ↦ (0, 0, v, 0)` into `FourPtDomain d`. -/
def inj4Pt3 (d : ℕ) : FieldVec d →L[ℝ] FourPtDomain d :=
  (ContinuousLinearMap.inr ℝ (FieldVec d) (ThreePtDomain d)).comp
    ((ContinuousLinearMap.inr ℝ (FieldVec d) (TwoPtDomain d)).comp
      (ContinuousLinearMap.inl ℝ (FieldVec d) (FieldVec d)))
/-- Fourth-factor inclusion `v ↦ (0, 0, 0, v)` into `FourPtDomain d`. -/
def inj4Pt4 (d : ℕ) : FieldVec d →L[ℝ] FourPtDomain d :=
  (ContinuousLinearMap.inr ℝ (FieldVec d) (ThreePtDomain d)).comp
    ((ContinuousLinearMap.inr ℝ (FieldVec d) (TwoPtDomain d)).comp
      (ContinuousLinearMap.inr ℝ (FieldVec d) (FieldVec d)))
theorem inj4Pt1_def (d : ℕ) :
    inj4Pt1 d = ContinuousLinearMap.inl ℝ (FieldVec d) (ThreePtDomain d) := by rfl
theorem inj4Pt2_def (d : ℕ) : inj4Pt2 d =
    (ContinuousLinearMap.inr ℝ (FieldVec d) (ThreePtDomain d)).comp
      (ContinuousLinearMap.inl ℝ (FieldVec d) (TwoPtDomain d)) := by rfl
theorem inj4Pt3_def (d : ℕ) : inj4Pt3 d =
    (ContinuousLinearMap.inr ℝ (FieldVec d) (ThreePtDomain d)).comp
      ((ContinuousLinearMap.inr ℝ (FieldVec d) (TwoPtDomain d)).comp
        (ContinuousLinearMap.inl ℝ (FieldVec d) (FieldVec d))) := by rfl
theorem inj4Pt4_def (d : ℕ) : inj4Pt4 d =
    (ContinuousLinearMap.inr ℝ (FieldVec d) (ThreePtDomain d)).comp
      ((ContinuousLinearMap.inr ℝ (FieldVec d) (TwoPtDomain d)).comp
        (ContinuousLinearMap.inr ℝ (FieldVec d) (FieldVec d))) := by rfl
@[simp, grind =] theorem inj4Pt1_apply (v : FieldVec d) : inj4Pt1 d v = (v, 0, 0, 0) := by rfl
@[simp, grind =] theorem inj4Pt2_apply (v : FieldVec d) : inj4Pt2 d v = (0, v, 0, 0) := by rfl
@[simp, grind =] theorem inj4Pt3_apply (v : FieldVec d) : inj4Pt3 d v = (0, 0, v, 0) := by rfl
@[simp, grind =] theorem inj4Pt4_apply (v : FieldVec d) : inj4Pt4 d v = (0, 0, 0, v) := by rfl
/-- Continuous linear extraction of the first partial gradient on `FourPtDomain d`. -/
def dualToGrad4Pt1 (d : ℕ) : StrongDual ℝ (FourPtDomain d) →L[ℝ] FieldVec d :=
  ((toDual ℝ (FieldVec d)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ (FieldVec d) (FourPtDomain d) ℝ).flip (inj4Pt1 d))
/-- Continuous linear extraction of the second partial gradient on `FourPtDomain d`. -/
def dualToGrad4Pt2 (d : ℕ) : StrongDual ℝ (FourPtDomain d) →L[ℝ] FieldVec d :=
  ((toDual ℝ (FieldVec d)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ (FieldVec d) (FourPtDomain d) ℝ).flip (inj4Pt2 d))
/-- Continuous linear extraction of the third partial gradient on `FourPtDomain d`. -/
def dualToGrad4Pt3 (d : ℕ) : StrongDual ℝ (FourPtDomain d) →L[ℝ] FieldVec d :=
  ((toDual ℝ (FieldVec d)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ (FieldVec d) (FourPtDomain d) ℝ).flip (inj4Pt3 d))
/-- Continuous linear extraction of the fourth partial gradient on `FourPtDomain d`. -/
def dualToGrad4Pt4 (d : ℕ) : StrongDual ℝ (FourPtDomain d) →L[ℝ] FieldVec d :=
  ((toDual ℝ (FieldVec d)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ (FieldVec d) (FourPtDomain d) ℝ).flip (inj4Pt4 d))
theorem dualToGrad4Pt1_def (d : ℕ) : dualToGrad4Pt1 d =
    ((toDual ℝ (FieldVec d)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ (FieldVec d) (FourPtDomain d) ℝ).flip (inj4Pt1 d)) := by rfl
theorem dualToGrad4Pt2_def (d : ℕ) : dualToGrad4Pt2 d =
    ((toDual ℝ (FieldVec d)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ (FieldVec d) (FourPtDomain d) ℝ).flip (inj4Pt2 d)) := by rfl
theorem dualToGrad4Pt3_def (d : ℕ) : dualToGrad4Pt3 d =
    ((toDual ℝ (FieldVec d)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ (FieldVec d) (FourPtDomain d) ℝ).flip (inj4Pt3 d)) := by rfl
theorem dualToGrad4Pt4_def (d : ℕ) : dualToGrad4Pt4 d =
    ((toDual ℝ (FieldVec d)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ (FieldVec d) (FourPtDomain d) ℝ).flip (inj4Pt4 d)) := by rfl
@[simp, grind =] theorem inner_dualToGrad4Pt1 (φ : StrongDual ℝ (FourPtDomain d))
    (v : FieldVec d) : ⟪dualToGrad4Pt1 d φ, v⟫_ℝ = φ (v, 0, 0, 0) := by simp [dualToGrad4Pt1_def]
@[simp, grind =] theorem inner_dualToGrad4Pt2 (φ : StrongDual ℝ (FourPtDomain d))
    (v : FieldVec d) : ⟪dualToGrad4Pt2 d φ, v⟫_ℝ = φ (0, v, 0, 0) := by simp [dualToGrad4Pt2_def]
@[simp, grind =] theorem inner_dualToGrad4Pt3 (φ : StrongDual ℝ (FourPtDomain d))
    (v : FieldVec d) : ⟪dualToGrad4Pt3 d φ, v⟫_ℝ = φ (0, 0, v, 0) := by simp [dualToGrad4Pt3_def]
@[simp, grind =] theorem inner_dualToGrad4Pt4 (φ : StrongDual ℝ (FourPtDomain d))
    (v : FieldVec d) : ⟪dualToGrad4Pt4 d φ, v⟫_ℝ = φ (0, 0, 0, v) := by simp [dualToGrad4Pt4_def]
private lemma opNorm_le_one_of_norm_inj_le (ι : FieldVec d →L[ℝ] FourPtDomain d)
    (hι : ∀ v, ‖ι v‖ ≤ ‖v‖) :
    ‖((toDual ℝ (FieldVec d)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ (FieldVec d) (FourPtDomain d) ℝ).flip ι)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.norm_map, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun v ↦
    (φ.le_opNorm (ι v)).trans (mul_le_mul_of_nonneg_left (hι v) (norm_nonneg φ))
/-- Operator norm bound `‖dualToGrad4Pt1 d‖ ≤ 1`. -/
theorem norm_dualToGrad4Pt1_le : ‖dualToGrad4Pt1 d‖ ≤ 1 :=
  opNorm_le_one_of_norm_inj_le (inj4Pt1 d) fun v ↦ by simp [Prod.norm_def]
/-- Operator norm bound `‖dualToGrad4Pt2 d‖ ≤ 1`. -/
theorem norm_dualToGrad4Pt2_le : ‖dualToGrad4Pt2 d‖ ≤ 1 :=
  opNorm_le_one_of_norm_inj_le (inj4Pt2 d) fun v ↦ by simp [Prod.norm_def]
/-- Operator norm bound `‖dualToGrad4Pt3 d‖ ≤ 1`. -/
theorem norm_dualToGrad4Pt3_le : ‖dualToGrad4Pt3 d‖ ≤ 1 :=
  opNorm_le_one_of_norm_inj_le (inj4Pt3 d) fun v ↦ by simp [Prod.norm_def]
/-- Operator norm bound `‖dualToGrad4Pt4 d‖ ≤ 1`. -/
theorem norm_dualToGrad4Pt4_le : ‖dualToGrad4Pt4 d‖ ≤ 1 :=
  opNorm_le_one_of_norm_inj_le (inj4Pt4 d) fun v ↦ by simp [Prod.norm_def]
/-- `dualToGrad4Pt1` applied to `fderiv ℝ L p` recovers `grad4Pt1 L p`. -/
theorem dualToGrad4Pt1_fderiv {L : FourPtDomain d → ℝ} {p : FourPtDomain d}
    (hL : DifferentiableAt ℝ L p) : dualToGrad4Pt1 d (fderiv ℝ L p) = grad4Pt1 L p :=
  ext_inner_right ℝ fun v ↦ by rw [inner_dualToGrad4Pt1, inner_grad4Pt1 hL]
/-- `dualToGrad4Pt2` applied to `fderiv ℝ L p` recovers `grad4Pt2 L p`. -/
theorem dualToGrad4Pt2_fderiv {L : FourPtDomain d → ℝ} {p : FourPtDomain d}
    (hL : DifferentiableAt ℝ L p) : dualToGrad4Pt2 d (fderiv ℝ L p) = grad4Pt2 L p :=
  ext_inner_right ℝ fun v ↦ by rw [inner_dualToGrad4Pt2, inner_grad4Pt2 hL]
/-- `dualToGrad4Pt3` applied to `fderiv ℝ L p` recovers `grad4Pt3 L p`. -/
theorem dualToGrad4Pt3_fderiv {L : FourPtDomain d → ℝ} {p : FourPtDomain d}
    (hL : DifferentiableAt ℝ L p) : dualToGrad4Pt3 d (fderiv ℝ L p) = grad4Pt3 L p :=
  ext_inner_right ℝ fun v ↦ by rw [inner_dualToGrad4Pt3, inner_grad4Pt3 hL]
/-- `dualToGrad4Pt4` applied to `fderiv ℝ L p` recovers `grad4Pt4 L p`. -/
theorem dualToGrad4Pt4_fderiv {L : FourPtDomain d → ℝ} {p : FourPtDomain d}
    (hL : DifferentiableAt ℝ L p) : dualToGrad4Pt4 d (fderiv ℝ L p) = grad4Pt4 L p :=
  ext_inner_right ℝ fun v ↦ by rw [inner_dualToGrad4Pt4, inner_grad4Pt4 hL]

end FourPtDualExtractors

section C1Operators3Pt
variable {d : ℕ} {Ω : Set (ThreePtDomain d)}
/-- Continuous linear discrete Euler–Lagrange operator `DEL_s` on `C1ClosureSpace Ω`. -/
def c1Del3PtCLM (s : SevenPtStencil d) (hs1 : pr7Pt1 s ∈ closure Ω)
    (hs2 : pr7Pt2 s ∈ closure Ω) (hs3 : pr7Pt3 s ∈ closure Ω) :
    C1ClosureSpace Ω →L[ℝ] FieldVec d :=
  (dualToGrad3Pt1 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr7Pt1 s, hs1⟩) +
    (dualToGrad3Pt2 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr7Pt2 s, hs2⟩) +
    (dualToGrad3Pt3 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr7Pt3 s, hs3⟩)
theorem c1Del3PtCLM_def (s : SevenPtStencil d) (hs1 : pr7Pt1 s ∈ closure Ω)
    (hs2 : pr7Pt2 s ∈ closure Ω) (hs3 : pr7Pt3 s ∈ closure Ω) :
    c1Del3PtCLM s hs1 hs2 hs3 =
      (dualToGrad3Pt1 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr7Pt1 s, hs1⟩) +
        (dualToGrad3Pt2 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr7Pt2 s, hs2⟩) +
        (dualToGrad3Pt3 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr7Pt3 s, hs3⟩) := by rfl
@[simp, grind =] theorem c1Del3PtCLM_apply (s : SevenPtStencil d) (hs1 : pr7Pt1 s ∈ closure Ω)
    (hs2 : pr7Pt2 s ∈ closure Ω) (hs3 : pr7Pt3 s ∈ closure Ω) (L : C1ClosureSpace Ω) :
    c1Del3PtCLM s hs1 hs2 hs3 L = dualToGrad3Pt1 d (L.deriv ⟨pr7Pt1 s, hs1⟩) +
      dualToGrad3Pt2 d (L.deriv ⟨pr7Pt2 s, hs2⟩) + dualToGrad3Pt3 d (L.deriv ⟨pr7Pt3 s, hs3⟩) := by
  simp [c1Del3PtCLM_def]
/-- Continuous linear backward conjugate momentum `Mm⁻_s` on `C1ClosureSpace Ω`. -/
def c1MmMinus3PtCLM (s : SevenPtStencil d) (hs1 : pr7Pt1 s ∈ closure Ω)
    (hs3 : pr7Pt3 s ∈ closure Ω) : C1ClosureSpace Ω →L[ℝ] FieldVec d :=
  -((dualToGrad3Pt1 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr7Pt1 s, hs1⟩)) -
    (dualToGrad3Pt3 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr7Pt3 s, hs3⟩)
theorem c1MmMinus3PtCLM_def (s : SevenPtStencil d) (hs1 : pr7Pt1 s ∈ closure Ω)
    (hs3 : pr7Pt3 s ∈ closure Ω) : c1MmMinus3PtCLM s hs1 hs3 =
      -((dualToGrad3Pt1 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr7Pt1 s, hs1⟩)) -
        (dualToGrad3Pt3 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr7Pt3 s, hs3⟩) := by rfl
@[simp, grind =] theorem c1MmMinus3PtCLM_apply (s : SevenPtStencil d)
    (hs1 : pr7Pt1 s ∈ closure Ω) (hs3 : pr7Pt3 s ∈ closure Ω) (L : C1ClosureSpace Ω) :
    c1MmMinus3PtCLM s hs1 hs3 L =
      -dualToGrad3Pt1 d (L.deriv ⟨pr7Pt1 s, hs1⟩) - dualToGrad3Pt3 d (L.deriv ⟨pr7Pt3 s, hs3⟩) := by
  simp [c1MmMinus3PtCLM_def]
/-- Continuous linear forward conjugate momentum `Mm⁺_s` on `C1ClosureSpace Ω`. -/
def c1MmPlus3PtCLM (s : SevenPtStencil d) (hs2 : pr7Pt2 s ∈ closure Ω) :
    C1ClosureSpace Ω →L[ℝ] FieldVec d :=
  (dualToGrad3Pt2 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr7Pt2 s, hs2⟩)
theorem c1MmPlus3PtCLM_def (s : SevenPtStencil d) (hs2 : pr7Pt2 s ∈ closure Ω) :
    c1MmPlus3PtCLM s hs2 =
      (dualToGrad3Pt2 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr7Pt2 s, hs2⟩) := by rfl
@[simp, grind =] theorem c1MmPlus3PtCLM_apply (s : SevenPtStencil d)
    (hs2 : pr7Pt2 s ∈ closure Ω) (L : C1ClosureSpace Ω) :
    c1MmPlus3PtCLM s hs2 L = dualToGrad3Pt2 d (L.deriv ⟨pr7Pt2 s, hs2⟩) := by
  simp [c1MmPlus3PtCLM_def]
/-- Continuous linear stencil evaluation `ev_s(L) = L(u, u⁺, u₊)` on `C1ClosureSpace Ω`. -/
def c1Ev3PtCLM (s : SevenPtStencil d) (hs1 : pr7Pt1 s ∈ closure Ω) :
    C1ClosureSpace Ω →L[ℝ] ℝ := C1ClosureSpace.evalValCLM ⟨pr7Pt1 s, hs1⟩
theorem c1Ev3PtCLM_def (s : SevenPtStencil d) (hs1 : pr7Pt1 s ∈ closure Ω) :
    c1Ev3PtCLM s hs1 = C1ClosureSpace.evalValCLM ⟨pr7Pt1 s, hs1⟩ := by rfl
@[simp, grind =] theorem c1Ev3PtCLM_apply (s : SevenPtStencil d)
    (hs1 : pr7Pt1 s ∈ closure Ω) (L : C1ClosureSpace Ω) :
    c1Ev3PtCLM s hs1 L = L.val ⟨pr7Pt1 s, hs1⟩ := by simp [c1Ev3PtCLM_def]
/-- Momentum decomposition `DEL_s(L) = Mm⁺_s(L) - Mm⁻_s(L)` on `C1ClosureSpace Ω`. -/
theorem c1Del3PtCLM_eq_mmPlus_sub_mmMinus (s : SevenPtStencil d) (hs1 : pr7Pt1 s ∈ closure Ω)
    (hs2 : pr7Pt2 s ∈ closure Ω) (hs3 : pr7Pt3 s ∈ closure Ω) (L : C1ClosureSpace Ω) :
    c1Del3PtCLM s hs1 hs2 hs3 L = c1MmPlus3PtCLM s hs2 L - c1MmMinus3PtCLM s hs1 hs3 L := by
  simp only [c1Del3PtCLM_apply, c1MmPlus3PtCLM_apply, c1MmMinus3PtCLM_apply]; abel
/-- On interior stencils `pr₁ s, pr₂ s, pr₃ s ∈ Ω`, `c1Del3PtCLM` agrees with `del3Pt`. -/
theorem c1Del3PtCLM_eq_del3Pt (s : SevenPtStencil d) (h1 : pr7Pt1 s ∈ Ω) (h2 : pr7Pt2 s ∈ Ω)
    (h3 : pr7Pt3 s ∈ Ω) (L : C1ClosureSpace Ω) :
    c1Del3PtCLM s (subset_closure h1) (subset_closure h2) (subset_closure h3) L =
      del3Pt (extendZeroOnClosure Ω L.val) s := by
  rw [c1Del3PtCLM_apply, del3Pt_def, ← L.fderiv_extendZeroOnClosure_eq _ h1,
    ← L.fderiv_extendZeroOnClosure_eq _ h2, ← L.fderiv_extendZeroOnClosure_eq _ h3,
    dualToGrad3Pt1_fderiv (L.hasFDerivAt_open _ h1).differentiableAt,
    dualToGrad3Pt2_fderiv (L.hasFDerivAt_open _ h2).differentiableAt,
    dualToGrad3Pt3_fderiv (L.hasFDerivAt_open _ h3).differentiableAt]
/-- On interior stencils `pr₁ s, pr₃ s ∈ Ω`, `c1MmMinus3PtCLM` agrees with `mmMinus3Pt`. -/
theorem c1MmMinus3PtCLM_eq_mmMinus3Pt (s : SevenPtStencil d) (h1 : pr7Pt1 s ∈ Ω)
    (h3 : pr7Pt3 s ∈ Ω) (L : C1ClosureSpace Ω) :
    c1MmMinus3PtCLM s (subset_closure h1) (subset_closure h3) L =
      mmMinus3Pt (extendZeroOnClosure Ω L.val) s := by
  rw [c1MmMinus3PtCLM_apply, mmMinus3Pt_def, ← L.fderiv_extendZeroOnClosure_eq _ h1,
    ← L.fderiv_extendZeroOnClosure_eq _ h3,
    dualToGrad3Pt1_fderiv (L.hasFDerivAt_open _ h1).differentiableAt,
    dualToGrad3Pt3_fderiv (L.hasFDerivAt_open _ h3).differentiableAt]
/-- On interior stencils `pr₂ s ∈ Ω`, `c1MmPlus3PtCLM` agrees with `mmPlus3Pt`. -/
theorem c1MmPlus3PtCLM_eq_mmPlus3Pt (s : SevenPtStencil d) (h2 : pr7Pt2 s ∈ Ω)
    (L : C1ClosureSpace Ω) :
    c1MmPlus3PtCLM s (subset_closure h2) L = mmPlus3Pt (extendZeroOnClosure Ω L.val) s := by
  rw [c1MmPlus3PtCLM_apply, mmPlus3Pt_def, ← L.fderiv_extendZeroOnClosure_eq _ h2,
    dualToGrad3Pt2_fderiv (L.hasFDerivAt_open _ h2).differentiableAt]
/-- On interior stencils `pr₁ s ∈ Ω`, `c1Ev3PtCLM` agrees with `extendZeroOnClosure Ω L.val`. -/
theorem c1Ev3PtCLM_eq_extendZeroOnClosure (s : SevenPtStencil d) (h1 : pr7Pt1 s ∈ Ω)
    (L : C1ClosureSpace Ω) :
    c1Ev3PtCLM s (subset_closure h1) L = extendZeroOnClosure Ω L.val (pr7Pt1 s) := by
  rw [c1Ev3PtCLM_apply, extendZeroOnClosure_of_mem _ (subset_closure h1)]

end C1Operators3Pt

section C1Operators4Pt
variable {d : ℕ} {Ω₄ : Set (FourPtDomain d)}
/-- Continuous linear discrete Euler–Lagrange operator `DEL_s` on `C1ClosureSpace Ω₄`. -/
def c1Del4PtCLM (s : NinePtStencil d) (hs1 : pr9Pt1 s ∈ closure Ω₄)
    (hs2 : pr9Pt2 s ∈ closure Ω₄) (hs3 : pr9Pt3 s ∈ closure Ω₄) (hs4 : pr9Pt4 s ∈ closure Ω₄) :
    C1ClosureSpace Ω₄ →L[ℝ] FieldVec d :=
  (dualToGrad4Pt1 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr9Pt1 s, hs1⟩) +
    (dualToGrad4Pt2 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr9Pt2 s, hs2⟩) +
    (dualToGrad4Pt3 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr9Pt3 s, hs3⟩) +
    (dualToGrad4Pt4 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr9Pt4 s, hs4⟩)
theorem c1Del4PtCLM_def (s : NinePtStencil d) (hs1 : pr9Pt1 s ∈ closure Ω₄)
    (hs2 : pr9Pt2 s ∈ closure Ω₄) (hs3 : pr9Pt3 s ∈ closure Ω₄) (hs4 : pr9Pt4 s ∈ closure Ω₄) :
    c1Del4PtCLM s hs1 hs2 hs3 hs4 =
      (dualToGrad4Pt1 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr9Pt1 s, hs1⟩) +
        (dualToGrad4Pt2 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr9Pt2 s, hs2⟩) +
        (dualToGrad4Pt3 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr9Pt3 s, hs3⟩) +
        (dualToGrad4Pt4 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr9Pt4 s, hs4⟩) := by rfl
@[simp, grind =] theorem c1Del4PtCLM_apply (s : NinePtStencil d) (hs1 : pr9Pt1 s ∈ closure Ω₄)
    (hs2 : pr9Pt2 s ∈ closure Ω₄) (hs3 : pr9Pt3 s ∈ closure Ω₄) (hs4 : pr9Pt4 s ∈ closure Ω₄)
    (L : C1ClosureSpace Ω₄) : c1Del4PtCLM s hs1 hs2 hs3 hs4 L =
      dualToGrad4Pt1 d (L.deriv ⟨pr9Pt1 s, hs1⟩) + dualToGrad4Pt2 d (L.deriv ⟨pr9Pt2 s, hs2⟩) +
        dualToGrad4Pt3 d (L.deriv ⟨pr9Pt3 s, hs3⟩) +
        dualToGrad4Pt4 d (L.deriv ⟨pr9Pt4 s, hs4⟩) := by simp [c1Del4PtCLM_def]
/-- Continuous linear backward conjugate momentum `Mm⁻_s` on `C1ClosureSpace Ω₄`. -/
def c1MmMinus4PtCLM (s : NinePtStencil d) (hs1 : pr9Pt1 s ∈ closure Ω₄)
    (hs3 : pr9Pt3 s ∈ closure Ω₄) : C1ClosureSpace Ω₄ →L[ℝ] FieldVec d :=
  -((dualToGrad4Pt1 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr9Pt1 s, hs1⟩)) -
    (dualToGrad4Pt3 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr9Pt3 s, hs3⟩)
theorem c1MmMinus4PtCLM_def (s : NinePtStencil d) (hs1 : pr9Pt1 s ∈ closure Ω₄)
    (hs3 : pr9Pt3 s ∈ closure Ω₄) : c1MmMinus4PtCLM s hs1 hs3 =
      -((dualToGrad4Pt1 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr9Pt1 s, hs1⟩)) -
        (dualToGrad4Pt3 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr9Pt3 s, hs3⟩) := by rfl
@[simp, grind =] theorem c1MmMinus4PtCLM_apply (s : NinePtStencil d)
    (hs1 : pr9Pt1 s ∈ closure Ω₄) (hs3 : pr9Pt3 s ∈ closure Ω₄) (L : C1ClosureSpace Ω₄) :
    c1MmMinus4PtCLM s hs1 hs3 L =
      -dualToGrad4Pt1 d (L.deriv ⟨pr9Pt1 s, hs1⟩) - dualToGrad4Pt3 d (L.deriv ⟨pr9Pt3 s, hs3⟩) := by
  simp [c1MmMinus4PtCLM_def]
/-- Continuous linear forward conjugate momentum `Mm⁺_s` on `C1ClosureSpace Ω₄`. -/
def c1MmPlus4PtCLM (s : NinePtStencil d) (hs2 : pr9Pt2 s ∈ closure Ω₄)
    (hs4 : pr9Pt4 s ∈ closure Ω₄) : C1ClosureSpace Ω₄ →L[ℝ] FieldVec d :=
  (dualToGrad4Pt2 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr9Pt2 s, hs2⟩) +
    (dualToGrad4Pt4 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr9Pt4 s, hs4⟩)
theorem c1MmPlus4PtCLM_def (s : NinePtStencil d) (hs2 : pr9Pt2 s ∈ closure Ω₄)
    (hs4 : pr9Pt4 s ∈ closure Ω₄) : c1MmPlus4PtCLM s hs2 hs4 =
      (dualToGrad4Pt2 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr9Pt2 s, hs2⟩) +
        (dualToGrad4Pt4 d).comp (C1ClosureSpace.evalDerivCLM ⟨pr9Pt4 s, hs4⟩) := by rfl
@[simp, grind =] theorem c1MmPlus4PtCLM_apply (s : NinePtStencil d)
    (hs2 : pr9Pt2 s ∈ closure Ω₄) (hs4 : pr9Pt4 s ∈ closure Ω₄) (L : C1ClosureSpace Ω₄) :
    c1MmPlus4PtCLM s hs2 hs4 L =
      dualToGrad4Pt2 d (L.deriv ⟨pr9Pt2 s, hs2⟩) + dualToGrad4Pt4 d (L.deriv ⟨pr9Pt4 s, hs4⟩) := by
  simp [c1MmPlus4PtCLM_def]
/-- Continuous linear stencil evaluation `ev_s(L) = L(u, u⁺, u₊, u⁺₊)` on `C1ClosureSpace Ω₄`. -/
def c1Ev4PtCLM (s : NinePtStencil d) (hs1 : pr9Pt1 s ∈ closure Ω₄) :
    C1ClosureSpace Ω₄ →L[ℝ] ℝ := C1ClosureSpace.evalValCLM ⟨pr9Pt1 s, hs1⟩
theorem c1Ev4PtCLM_def (s : NinePtStencil d) (hs1 : pr9Pt1 s ∈ closure Ω₄) :
    c1Ev4PtCLM s hs1 = C1ClosureSpace.evalValCLM ⟨pr9Pt1 s, hs1⟩ := by rfl
@[simp, grind =] theorem c1Ev4PtCLM_apply (s : NinePtStencil d)
    (hs1 : pr9Pt1 s ∈ closure Ω₄) (L : C1ClosureSpace Ω₄) :
    c1Ev4PtCLM s hs1 L = L.val ⟨pr9Pt1 s, hs1⟩ := by simp [c1Ev4PtCLM_def]
/-- Momentum decomposition `DEL_s(L) = Mm⁺_s(L) - Mm⁻_s(L)` on `C1ClosureSpace Ω₄`. -/
theorem c1Del4PtCLM_eq_mmPlus_sub_mmMinus (s : NinePtStencil d) (hs1 : pr9Pt1 s ∈ closure Ω₄)
    (hs2 : pr9Pt2 s ∈ closure Ω₄) (hs3 : pr9Pt3 s ∈ closure Ω₄) (hs4 : pr9Pt4 s ∈ closure Ω₄)
    (L : C1ClosureSpace Ω₄) : c1Del4PtCLM s hs1 hs2 hs3 hs4 L =
      c1MmPlus4PtCLM s hs2 hs4 L - c1MmMinus4PtCLM s hs1 hs3 L := by
  simp only [c1Del4PtCLM_apply, c1MmPlus4PtCLM_apply, c1MmMinus4PtCLM_apply]; abel
/-- On interior stencils `pr₁ s..pr₄ s ∈ Ω₄`, `c1Del4PtCLM` agrees with `del4Pt`. -/
theorem c1Del4PtCLM_eq_del4Pt (s : NinePtStencil d) (h1 : pr9Pt1 s ∈ Ω₄) (h2 : pr9Pt2 s ∈ Ω₄)
    (h3 : pr9Pt3 s ∈ Ω₄) (h4 : pr9Pt4 s ∈ Ω₄) (L : C1ClosureSpace Ω₄) :
    c1Del4PtCLM s (subset_closure h1) (subset_closure h2) (subset_closure h3)
      (subset_closure h4) L = del4Pt (extendZeroOnClosure Ω₄ L.val) s := by
  rw [c1Del4PtCLM_apply, del4Pt_def, ← L.fderiv_extendZeroOnClosure_eq _ h1,
    ← L.fderiv_extendZeroOnClosure_eq _ h2, ← L.fderiv_extendZeroOnClosure_eq _ h3,
    ← L.fderiv_extendZeroOnClosure_eq _ h4,
    dualToGrad4Pt1_fderiv (L.hasFDerivAt_open _ h1).differentiableAt,
    dualToGrad4Pt2_fderiv (L.hasFDerivAt_open _ h2).differentiableAt,
    dualToGrad4Pt3_fderiv (L.hasFDerivAt_open _ h3).differentiableAt,
    dualToGrad4Pt4_fderiv (L.hasFDerivAt_open _ h4).differentiableAt]
/-- On interior stencils `pr₁ s, pr₃ s ∈ Ω₄`, `c1MmMinus4PtCLM` agrees with `mmMinus4Pt`. -/
theorem c1MmMinus4PtCLM_eq_mmMinus4Pt (s : NinePtStencil d) (h1 : pr9Pt1 s ∈ Ω₄)
    (h3 : pr9Pt3 s ∈ Ω₄) (L : C1ClosureSpace Ω₄) :
    c1MmMinus4PtCLM s (subset_closure h1) (subset_closure h3) L =
      mmMinus4Pt (extendZeroOnClosure Ω₄ L.val) s := by
  rw [c1MmMinus4PtCLM_apply, mmMinus4Pt_def, ← L.fderiv_extendZeroOnClosure_eq _ h1,
    ← L.fderiv_extendZeroOnClosure_eq _ h3,
    dualToGrad4Pt1_fderiv (L.hasFDerivAt_open _ h1).differentiableAt,
    dualToGrad4Pt3_fderiv (L.hasFDerivAt_open _ h3).differentiableAt]
/-- On interior stencils `pr₂ s, pr₄ s ∈ Ω₄`, `c1MmPlus4PtCLM` agrees with `mmPlus4Pt`. -/
theorem c1MmPlus4PtCLM_eq_mmPlus4Pt (s : NinePtStencil d) (h2 : pr9Pt2 s ∈ Ω₄)
    (h4 : pr9Pt4 s ∈ Ω₄) (L : C1ClosureSpace Ω₄) :
    c1MmPlus4PtCLM s (subset_closure h2) (subset_closure h4) L =
      mmPlus4Pt (extendZeroOnClosure Ω₄ L.val) s := by
  rw [c1MmPlus4PtCLM_apply, mmPlus4Pt_def, ← L.fderiv_extendZeroOnClosure_eq _ h2,
    ← L.fderiv_extendZeroOnClosure_eq _ h4,
    dualToGrad4Pt2_fderiv (L.hasFDerivAt_open _ h2).differentiableAt,
    dualToGrad4Pt4_fderiv (L.hasFDerivAt_open _ h4).differentiableAt]
/-- On interior stencils `pr₁ s ∈ Ω₄`, `c1Ev4PtCLM` agrees with `extendZeroOnClosure Ω₄ L.val`. -/
theorem c1Ev4PtCLM_eq_extendZeroOnClosure (s : NinePtStencil d) (h1 : pr9Pt1 s ∈ Ω₄)
    (L : C1ClosureSpace Ω₄) :
    c1Ev4PtCLM s (subset_closure h1) L = extendZeroOnClosure Ω₄ L.val (pr9Pt1 s) := by
  rw [c1Ev4PtCLM_apply, extendZeroOnClosure_of_mem _ (subset_closure h1)]

end C1Operators4Pt

/-! ### 2. Bundled Observation Operator $\Phi_b^M$ and Scalar Coordinate Flattening -/

section BundledObservations
/-- Structured index `(Fin M × Fin d) ⊕ Fin d ⊕ Unit` for `M` `DEL` vectors, `Mm⁻`, and `ev`. -/
abbrev ObsIndex (M d : ℕ) : Type := (Fin M × Fin d) ⊕ Fin d ⊕ Unit
/-- Explicit equivalence flattening `ObsIndex M d` onto `Fin ((M + 1) * d + 1)`. -/
def obsIndexEquiv (M d : ℕ) : ObsIndex M d ≃ Fin ((M + 1) * d + 1) :=
  (((finProdFinEquiv.sumCongr (Equiv.refl (Fin d) |>.sumCongr
    (Equiv.equivPUnit (Fin 1)).symm)).trans (Equiv.sumAssoc _ _ _).symm).trans
      ((finSumFinEquiv.sumCongr (Equiv.refl (Fin 1))).trans finSumFinEquiv)).trans
        (finCongr (by ring))
theorem obsIndexEquiv_def (M d : ℕ) : obsIndexEquiv M d =
    (((finProdFinEquiv.sumCongr (Equiv.refl (Fin d) |>.sumCongr
      (Equiv.equivPUnit (Fin 1)).symm)).trans (Equiv.sumAssoc _ _ _).symm).trans
        ((finSumFinEquiv.sumCongr (Equiv.refl (Fin 1))).trans finSumFinEquiv)).trans
          (finCongr (by ring)) := by rfl
/-- Flattened target vector `y_b^M = (0, …, 0, p_b, c_b) : Fin ((M + 1) * d + 1) → ℝ`. -/
def targetVec (M : ℕ) {d : ℕ} (pb : FieldVec d) (cb : ℝ) (idx : Fin ((M + 1) * d + 1)) : ℝ :=
  match (obsIndexEquiv M d).symm idx with
  | Sum.inl _ => 0 | Sum.inr (Sum.inl r) => pb r | Sum.inr (Sum.inr _) => cb
theorem targetVec_def (M : ℕ) {d : ℕ} (pb : FieldVec d) (cb : ℝ) (idx : Fin ((M + 1) * d + 1)) :
    targetVec M pb cb idx = match (obsIndexEquiv M d).symm idx with
      | Sum.inl _ => 0 | Sum.inr (Sum.inl r) => pb r | Sum.inr (Sum.inr _) => cb := by rfl
@[simp, grind =] theorem targetVec_del (M : ℕ) {d : ℕ} (pb : FieldVec d) (cb : ℝ)
    (k : Fin M) (r : Fin d) :
    targetVec M pb cb (obsIndexEquiv M d (Sum.inl (k, r))) = 0 := by simp [targetVec_def]
@[simp, grind =] theorem targetVec_mmMinus (M : ℕ) {d : ℕ} (pb : FieldVec d) (cb : ℝ)
    (r : Fin d) :
    targetVec M pb cb (obsIndexEquiv M d (Sum.inr (Sum.inl r))) = pb r := by simp [targetVec_def]
@[simp, grind =] theorem targetVec_ev (M : ℕ) {d : ℕ} (pb : FieldVec d) (cb : ℝ) :
    targetVec M pb cb (obsIndexEquiv M d (Sum.inr (Sum.inr ()))) = cb := by simp [targetVec_def]
/-- Admissible `M`-stencil training batch and base normalisation stencil `s_b` on `Ω`. -/
@[ext]
structure StencilFamily3Pt {d : ℕ} (Ω : Set (ThreePtDomain d)) (M : ℕ) where
  /-- Observed seven-point training stencils `u^(1), …, u^(M)`. -/
  stencils : Fin M → SevenPtStencil d
  /-- First sub-triple `pr₁(u^(k))` lies in `closure Ω`. -/
  hs1 : ∀ k, pr7Pt1 (stencils k) ∈ closure Ω
  /-- Second sub-triple `pr₂(u^(k))` lies in `closure Ω`. -/
  hs2 : ∀ k, pr7Pt2 (stencils k) ∈ closure Ω
  /-- Third sub-triple `pr₃(u^(k))` lies in `closure Ω`. -/
  hs3 : ∀ k, pr7Pt3 (stencils k) ∈ closure Ω
  /-- Base seven-point stencil `u_b` for `(Mm⁻, ev)` normalisation. -/
  sb : SevenPtStencil d
  /-- First sub-triple `pr₁(u_b)` lies in `closure Ω`. -/
  hb1 : pr7Pt1 sb ∈ closure Ω
  /-- Third sub-triple `pr₃(u_b)` lies in `closure Ω`. -/
  hb3 : pr7Pt3 sb ∈ closure Ω
/-- Admissible `M`-stencil training batch and base normalisation stencil `s_b` on `Ω₄`. -/
@[ext]
structure StencilFamily4Pt {d : ℕ} (Ω₄ : Set (FourPtDomain d)) (M : ℕ) where
  /-- Observed nine-point training stencils `u^(1), …, u^(M)`. -/
  stencils : Fin M → NinePtStencil d
  /-- First sub-quadruple `pr₁(u^(k))` lies in `closure Ω₄`. -/
  hs1 : ∀ k, pr9Pt1 (stencils k) ∈ closure Ω₄
  /-- Second sub-quadruple `pr₂(u^(k))` lies in `closure Ω₄`. -/
  hs2 : ∀ k, pr9Pt2 (stencils k) ∈ closure Ω₄
  /-- Third sub-quadruple `pr₃(u^(k))` lies in `closure Ω₄`. -/
  hs3 : ∀ k, pr9Pt3 (stencils k) ∈ closure Ω₄
  /-- Fourth sub-quadruple `pr₄(u^(k))` lies in `closure Ω₄`. -/
  hs4 : ∀ k, pr9Pt4 (stencils k) ∈ closure Ω₄
  /-- Base nine-point stencil `u_b` for `(Mm⁻, ev)` normalisation. -/
  sb : NinePtStencil d
  /-- First sub-quadruple `pr₁(u_b)` lies in `closure Ω₄`. -/
  hb1 : pr9Pt1 sb ∈ closure Ω₄
  /-- Third sub-quadruple `pr₃(u_b)` lies in `closure Ω₄`. -/
  hb3 : pr9Pt3 sb ∈ closure Ω₄
/-- Dimension discrepancy in `ml_method.tex` line 75: `(M + 1) * d ≠ (M + 1) * d + 1` for all
`M, d : ℕ`, reflecting the additional scalar `ev` row and column in `\eqref{eq:ThetaMatLd}`. -/
theorem theta_dim_ne_without_ev_row (M d : ℕ) : (M + 1) * d ≠ (M + 1) * d + 1 := by omega
/-- Adding a nonzero constant `c ≠ 0` to any `L : C1ClosureSpace Ω` leaves all `DEL` and `Mm⁻`
components unchanged while shifting `ev` by `c`, proving that the `(M + 1) * d` derivative rows
alone cannot identify the constant offset `c_b`. -/
theorem const_shift_undetected_without_ev {d M : ℕ} {Ω : Set (ThreePtDomain d)}
    (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω)) (D : StencilFamily3Pt Ω M) (L : C1ClosureSpace Ω)
    {c : ℝ} (hc : c ≠ 0) :
    let Lc : C1ClosureSpace Ω := L + C1ClosureSpace.ofContDiff hΩ hK (fun _ ↦ c) contDiff_const
    (∀ k, c1Del3PtCLM (D.stencils k) (D.hs1 k) (D.hs2 k) (D.hs3 k) Lc =
      c1Del3PtCLM (D.stencils k) (D.hs1 k) (D.hs2 k) (D.hs3 k) L) ∧
      c1MmMinus3PtCLM D.sb D.hb1 D.hb3 Lc = c1MmMinus3PtCLM D.sb D.hb1 D.hb3 L ∧
      c1Ev3PtCLM D.sb D.hb1 Lc = c1Ev3PtCLM D.sb D.hb1 L + c ∧
      c1Ev3PtCLM D.sb D.hb1 Lc ≠ c1Ev3PtCLM D.sb D.hb1 L := by
  intro Lc
  have hderiv0 (x : closure Ω) :
      (C1ClosureSpace.ofContDiff hΩ hK (fun _ ↦ c) contDiff_const).deriv x = 0 := by
    rw [C1ClosureSpace.ofContDiff_deriv_apply]; exact fderiv_const_apply c
  refine ⟨fun k ↦ by rw [map_add]; simp [c1Del3PtCLM_apply, hderiv0],
    by rw [map_add]; simp [c1MmMinus3PtCLM_apply, hderiv0],
    by rw [map_add, c1Ev3PtCLM_apply, c1Ev3PtCLM_apply, C1ClosureSpace.ofContDiff_val_apply],
    by rw [map_add, c1Ev3PtCLM_apply, c1Ev3PtCLM_apply, C1ClosureSpace.ofContDiff_val_apply]
       simp [hc]⟩

section ThreePtObs
variable {d M : ℕ} {Ω : Set (ThreePtDomain d)} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
/-- Coordinate component `r : Fin d` of `DEL_s ∘ ι` in `StrongDual ℝ U`. -/
def obsDel3Pt (ι : U →L[ℝ] C1ClosureSpace Ω) (s : SevenPtStencil d)
    (hs1 : pr7Pt1 s ∈ closure Ω) (hs2 : pr7Pt2 s ∈ closure Ω) (hs3 : pr7Pt3 s ∈ closure Ω)
    (r : Fin d) : StrongDual ℝ U :=
  (EuclideanSpace.proj r).comp ((c1Del3PtCLM s hs1 hs2 hs3).comp ι)
theorem obsDel3Pt_def (ι : U →L[ℝ] C1ClosureSpace Ω) (s : SevenPtStencil d)
    (hs1 : pr7Pt1 s ∈ closure Ω) (hs2 : pr7Pt2 s ∈ closure Ω) (hs3 : pr7Pt3 s ∈ closure Ω)
    (r : Fin d) : obsDel3Pt ι s hs1 hs2 hs3 r =
      (EuclideanSpace.proj r).comp ((c1Del3PtCLM s hs1 hs2 hs3).comp ι) := by rfl
@[simp, grind =] theorem obsDel3Pt_apply (ι : U →L[ℝ] C1ClosureSpace Ω) (s : SevenPtStencil d)
    (hs1 : pr7Pt1 s ∈ closure Ω) (hs2 : pr7Pt2 s ∈ closure Ω) (hs3 : pr7Pt3 s ∈ closure Ω)
    (r : Fin d) (L : U) : obsDel3Pt ι s hs1 hs2 hs3 r L = c1Del3PtCLM s hs1 hs2 hs3 (ι L) r := by
  rfl
/-- Coordinate component `r : Fin d` of `Mm⁻_{s_b} ∘ ι` in `StrongDual ℝ U`. -/
def obsMmMinus3Pt (ι : U →L[ℝ] C1ClosureSpace Ω) (sb : SevenPtStencil d)
    (hb1 : pr7Pt1 sb ∈ closure Ω) (hb3 : pr7Pt3 sb ∈ closure Ω) (r : Fin d) : StrongDual ℝ U :=
  (EuclideanSpace.proj r).comp ((c1MmMinus3PtCLM sb hb1 hb3).comp ι)
theorem obsMmMinus3Pt_def (ι : U →L[ℝ] C1ClosureSpace Ω) (sb : SevenPtStencil d)
    (hb1 : pr7Pt1 sb ∈ closure Ω) (hb3 : pr7Pt3 sb ∈ closure Ω) (r : Fin d) :
    obsMmMinus3Pt ι sb hb1 hb3 r =
      (EuclideanSpace.proj r).comp ((c1MmMinus3PtCLM sb hb1 hb3).comp ι) := by rfl
@[simp, grind =] theorem obsMmMinus3Pt_apply (ι : U →L[ℝ] C1ClosureSpace Ω)
    (sb : SevenPtStencil d) (hb1 : pr7Pt1 sb ∈ closure Ω) (hb3 : pr7Pt3 sb ∈ closure Ω)
    (r : Fin d) (L : U) : obsMmMinus3Pt ι sb hb1 hb3 r L = c1MmMinus3PtCLM sb hb1 hb3 (ι L) r := by
  rfl
/-- Stencil evaluation functional `ev_{s_b} ∘ ι` in `StrongDual ℝ U`. -/
def obsEv3Pt (ι : U →L[ℝ] C1ClosureSpace Ω) (sb : SevenPtStencil d)
    (hb1 : pr7Pt1 sb ∈ closure Ω) : StrongDual ℝ U := (c1Ev3PtCLM sb hb1).comp ι
theorem obsEv3Pt_def (ι : U →L[ℝ] C1ClosureSpace Ω) (sb : SevenPtStencil d)
    (hb1 : pr7Pt1 sb ∈ closure Ω) : obsEv3Pt ι sb hb1 = (c1Ev3PtCLM sb hb1).comp ι := by rfl
@[simp, grind =] theorem obsEv3Pt_apply (ι : U →L[ℝ] C1ClosureSpace Ω)
    (sb : SevenPtStencil d) (hb1 : pr7Pt1 sb ∈ closure Ω) (L : U) :
    obsEv3Pt ι sb hb1 L = c1Ev3PtCLM sb hb1 (ι L) := by rfl
/-- Bundled continuous linear observation operator `Φ_b^M` for three-point Lagrangians
(Eq. `eq:PhibM`). -/
def phiBM3Pt (ι : U →L[ℝ] C1ClosureSpace Ω) (D : StencilFamily3Pt Ω M) :
    U →L[ℝ] (Fin M → FieldVec d) × FieldVec d × ℝ :=
  (ContinuousLinearMap.pi fun k ↦
    (c1Del3PtCLM (D.stencils k) (D.hs1 k) (D.hs2 k) (D.hs3 k)).comp ι).prod
      (((c1MmMinus3PtCLM D.sb D.hb1 D.hb3).comp ι).prod ((c1Ev3PtCLM D.sb D.hb1).comp ι))
theorem phiBM3Pt_def (ι : U →L[ℝ] C1ClosureSpace Ω) (D : StencilFamily3Pt Ω M) :
    phiBM3Pt ι D = (ContinuousLinearMap.pi fun k ↦
      (c1Del3PtCLM (D.stencils k) (D.hs1 k) (D.hs2 k) (D.hs3 k)).comp ι).prod
        (((c1MmMinus3PtCLM D.sb D.hb1 D.hb3).comp ι).prod ((c1Ev3PtCLM D.sb D.hb1).comp ι)) := by
  rfl
@[simp, grind =] theorem phiBM3Pt_apply (ι : U →L[ℝ] C1ClosureSpace Ω) (D : StencilFamily3Pt Ω M)
    (L : U) : phiBM3Pt ι D L =
      (fun k ↦ c1Del3PtCLM (D.stencils k) (D.hs1 k) (D.hs2 k) (D.hs3 k) (ι L),
        c1MmMinus3PtCLM D.sb D.hb1 D.hb3 (ι L), c1Ev3PtCLM D.sb D.hb1 (ι L)) := by rfl
/-- Flattened scalar observation family `Fin ((M + 1) * d + 1) → StrongDual ℝ U` (3-point). -/
def obsFunctionals3Pt (ι : U →L[ℝ] C1ClosureSpace Ω) (D : StencilFamily3Pt Ω M)
    (idx : Fin ((M + 1) * d + 1)) : StrongDual ℝ U :=
  match (obsIndexEquiv M d).symm idx with
  | Sum.inl (k, r) => obsDel3Pt ι (D.stencils k) (D.hs1 k) (D.hs2 k) (D.hs3 k) r
  | Sum.inr (Sum.inl r) => obsMmMinus3Pt ι D.sb D.hb1 D.hb3 r
  | Sum.inr (Sum.inr _) => obsEv3Pt ι D.sb D.hb1
theorem obsFunctionals3Pt_def (ι : U →L[ℝ] C1ClosureSpace Ω) (D : StencilFamily3Pt Ω M)
    (idx : Fin ((M + 1) * d + 1)) : obsFunctionals3Pt ι D idx =
      match (obsIndexEquiv M d).symm idx with
      | Sum.inl (k, r) => obsDel3Pt ι (D.stencils k) (D.hs1 k) (D.hs2 k) (D.hs3 k) r
      | Sum.inr (Sum.inl r) => obsMmMinus3Pt ι D.sb D.hb1 D.hb3 r
      | Sum.inr (Sum.inr _) => obsEv3Pt ι D.sb D.hb1 := by rfl
@[simp, grind =] theorem obsFunctionals3Pt_del (ι : U →L[ℝ] C1ClosureSpace Ω)
    (D : StencilFamily3Pt Ω M) (k : Fin M) (r : Fin d) :
    obsFunctionals3Pt ι D (obsIndexEquiv M d (Sum.inl (k, r))) =
      obsDel3Pt ι (D.stencils k) (D.hs1 k) (D.hs2 k) (D.hs3 k) r := by simp [obsFunctionals3Pt_def]
@[simp, grind =] theorem obsFunctionals3Pt_mmMinus (ι : U →L[ℝ] C1ClosureSpace Ω)
    (D : StencilFamily3Pt Ω M) (r : Fin d) :
    obsFunctionals3Pt ι D (obsIndexEquiv M d (Sum.inr (Sum.inl r))) =
      obsMmMinus3Pt ι D.sb D.hb1 D.hb3 r := by simp [obsFunctionals3Pt_def]
@[simp, grind =] theorem obsFunctionals3Pt_ev (ι : U →L[ℝ] C1ClosureSpace Ω)
    (D : StencilFamily3Pt Ω M) : obsFunctionals3Pt ι D (obsIndexEquiv M d (Sum.inr (Sum.inr ()))) =
      obsEv3Pt ι D.sb D.hb1 := by simp [obsFunctionals3Pt_def]
/-- Exact equivalence between flattened scalar constraints `obsFunctionals3Pt ι D idx L =
targetVec M pb cb idx` and bundled conditions `DEL = 0`, `Mm⁻ = pb`, `ev = cb`. -/
theorem forall_obsFunctionals3Pt_eq_iff (ι : U →L[ℝ] C1ClosureSpace Ω) (D : StencilFamily3Pt Ω M)
    (pb : FieldVec d) (cb : ℝ) (L : U) :
    (∀ idx, obsFunctionals3Pt ι D idx L = targetVec M pb cb idx) ↔
      (∀ k : Fin M, c1Del3PtCLM (D.stencils k) (D.hs1 k) (D.hs2 k) (D.hs3 k) (ι L) = 0) ∧
        c1MmMinus3PtCLM D.sb D.hb1 D.hb3 (ι L) = pb ∧ c1Ev3PtCLM D.sb D.hb1 (ι L) = cb := by
  refine ⟨fun h ↦ ⟨fun k ↦ ?_, ?_, ?_⟩, fun ⟨hdel, hmm, hev⟩ idx ↦ ?_⟩
  · ext r; simpa using h (obsIndexEquiv M d (Sum.inl (k, r)))
  · ext r; simpa using h (obsIndexEquiv M d (Sum.inr (Sum.inl r)))
  · simpa using h (obsIndexEquiv M d (Sum.inr (Sum.inr ())))
  · obtain ⟨s, rfl⟩ := (obsIndexEquiv M d).surjective idx
    rcases s with ⟨k, r⟩ | (r | ⟨⟩)
    · simp [hdel k]
    · simp [hmm]
    · rw [obsFunctionals3Pt_ev, obsEv3Pt_apply, targetVec_ev, hev]
/-- Bundled reformulation `phiBM3Pt ι D L = (0, pb, cb)` iff all flattened scalar observations
equal `targetVec M pb cb`. -/
theorem phiBM3Pt_eq_iff_forall_obsFunctionals3Pt (ι : U →L[ℝ] C1ClosureSpace Ω)
    (D : StencilFamily3Pt Ω M) (pb : FieldVec d) (cb : ℝ) (L : U) :
    phiBM3Pt ι D L = (0, pb, cb) ↔
      ∀ idx, obsFunctionals3Pt ι D idx L = targetVec M pb cb idx := by
  rw [forall_obsFunctionals3Pt_eq_iff, phiBM3Pt_apply, Prod.mk.injEq, Prod.mk.injEq, funext_iff]
  simp only [Pi.zero_apply]

end ThreePtObs

section FourPtObs
variable {d M : ℕ} {Ω₄ : Set (FourPtDomain d)} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
/-- Coordinate component `r : Fin d` of `DEL_s ∘ ι` for a four-point Lagrangian. -/
def obsDel4Pt (ι : U →L[ℝ] C1ClosureSpace Ω₄) (s : NinePtStencil d)
    (hs1 : pr9Pt1 s ∈ closure Ω₄) (hs2 : pr9Pt2 s ∈ closure Ω₄)
    (hs3 : pr9Pt3 s ∈ closure Ω₄) (hs4 : pr9Pt4 s ∈ closure Ω₄) (r : Fin d) : StrongDual ℝ U :=
  (EuclideanSpace.proj r).comp ((c1Del4PtCLM s hs1 hs2 hs3 hs4).comp ι)
theorem obsDel4Pt_def (ι : U →L[ℝ] C1ClosureSpace Ω₄) (s : NinePtStencil d)
    (hs1 : pr9Pt1 s ∈ closure Ω₄) (hs2 : pr9Pt2 s ∈ closure Ω₄)
    (hs3 : pr9Pt3 s ∈ closure Ω₄) (hs4 : pr9Pt4 s ∈ closure Ω₄) (r : Fin d) :
    obsDel4Pt ι s hs1 hs2 hs3 hs4 r =
      (EuclideanSpace.proj r).comp ((c1Del4PtCLM s hs1 hs2 hs3 hs4).comp ι) := by rfl
@[simp, grind =] theorem obsDel4Pt_apply (ι : U →L[ℝ] C1ClosureSpace Ω₄) (s : NinePtStencil d)
    (hs1 : pr9Pt1 s ∈ closure Ω₄) (hs2 : pr9Pt2 s ∈ closure Ω₄)
    (hs3 : pr9Pt3 s ∈ closure Ω₄) (hs4 : pr9Pt4 s ∈ closure Ω₄) (r : Fin d) (L : U) :
    obsDel4Pt ι s hs1 hs2 hs3 hs4 r L = c1Del4PtCLM s hs1 hs2 hs3 hs4 (ι L) r := by rfl
/-- Coordinate component `r : Fin d` of `Mm⁻_{s_b} ∘ ι` for a four-point Lagrangian. -/
def obsMmMinus4Pt (ι : U →L[ℝ] C1ClosureSpace Ω₄) (sb : NinePtStencil d)
    (hb1 : pr9Pt1 sb ∈ closure Ω₄) (hb3 : pr9Pt3 sb ∈ closure Ω₄) (r : Fin d) : StrongDual ℝ U :=
  (EuclideanSpace.proj r).comp ((c1MmMinus4PtCLM sb hb1 hb3).comp ι)
theorem obsMmMinus4Pt_def (ι : U →L[ℝ] C1ClosureSpace Ω₄) (sb : NinePtStencil d)
    (hb1 : pr9Pt1 sb ∈ closure Ω₄) (hb3 : pr9Pt3 sb ∈ closure Ω₄) (r : Fin d) :
    obsMmMinus4Pt ι sb hb1 hb3 r =
      (EuclideanSpace.proj r).comp ((c1MmMinus4PtCLM sb hb1 hb3).comp ι) := by rfl
@[simp, grind =] theorem obsMmMinus4Pt_apply (ι : U →L[ℝ] C1ClosureSpace Ω₄)
    (sb : NinePtStencil d) (hb1 : pr9Pt1 sb ∈ closure Ω₄) (hb3 : pr9Pt3 sb ∈ closure Ω₄)
    (r : Fin d) (L : U) : obsMmMinus4Pt ι sb hb1 hb3 r L = c1MmMinus4PtCLM sb hb1 hb3 (ι L) r := by
  rfl
/-- Stencil evaluation functional `ev_{s_b} ∘ ι` for a four-point Lagrangian. -/
def obsEv4Pt (ι : U →L[ℝ] C1ClosureSpace Ω₄) (sb : NinePtStencil d)
    (hb1 : pr9Pt1 sb ∈ closure Ω₄) : StrongDual ℝ U := (c1Ev4PtCLM sb hb1).comp ι
theorem obsEv4Pt_def (ι : U →L[ℝ] C1ClosureSpace Ω₄) (sb : NinePtStencil d)
    (hb1 : pr9Pt1 sb ∈ closure Ω₄) : obsEv4Pt ι sb hb1 = (c1Ev4PtCLM sb hb1).comp ι := by rfl
@[simp, grind =] theorem obsEv4Pt_apply (ι : U →L[ℝ] C1ClosureSpace Ω₄)
    (sb : NinePtStencil d) (hb1 : pr9Pt1 sb ∈ closure Ω₄) (L : U) :
    obsEv4Pt ι sb hb1 L = c1Ev4PtCLM sb hb1 (ι L) := by rfl
/-- Bundled continuous linear observation operator `Φ_b^M` for four-point Lagrangians
(Eq. `eq:PhibM`). -/
def phiBM4Pt (ι : U →L[ℝ] C1ClosureSpace Ω₄) (D : StencilFamily4Pt Ω₄ M) :
    U →L[ℝ] (Fin M → FieldVec d) × FieldVec d × ℝ :=
  (ContinuousLinearMap.pi fun k ↦
    (c1Del4PtCLM (D.stencils k) (D.hs1 k) (D.hs2 k) (D.hs3 k) (D.hs4 k)).comp ι).prod
      (((c1MmMinus4PtCLM D.sb D.hb1 D.hb3).comp ι).prod ((c1Ev4PtCLM D.sb D.hb1).comp ι))
theorem phiBM4Pt_def (ι : U →L[ℝ] C1ClosureSpace Ω₄) (D : StencilFamily4Pt Ω₄ M) :
    phiBM4Pt ι D = (ContinuousLinearMap.pi fun k ↦
      (c1Del4PtCLM (D.stencils k) (D.hs1 k) (D.hs2 k) (D.hs3 k) (D.hs4 k)).comp ι).prod
        (((c1MmMinus4PtCLM D.sb D.hb1 D.hb3).comp ι).prod ((c1Ev4PtCLM D.sb D.hb1).comp ι)) := by
  rfl
@[simp, grind =] theorem phiBM4Pt_apply (ι : U →L[ℝ] C1ClosureSpace Ω₄) (D : StencilFamily4Pt Ω₄ M)
    (L : U) : phiBM4Pt ι D L =
      (fun k ↦ c1Del4PtCLM (D.stencils k) (D.hs1 k) (D.hs2 k) (D.hs3 k) (D.hs4 k) (ι L),
        c1MmMinus4PtCLM D.sb D.hb1 D.hb3 (ι L), c1Ev4PtCLM D.sb D.hb1 (ι L)) := by rfl
/-- Flattened scalar observation family `Fin ((M + 1) * d + 1) → StrongDual ℝ U` (4-point). -/
def obsFunctionals4Pt (ι : U →L[ℝ] C1ClosureSpace Ω₄) (D : StencilFamily4Pt Ω₄ M)
    (idx : Fin ((M + 1) * d + 1)) : StrongDual ℝ U :=
  match (obsIndexEquiv M d).symm idx with
  | Sum.inl (k, r) => obsDel4Pt ι (D.stencils k) (D.hs1 k) (D.hs2 k) (D.hs3 k) (D.hs4 k) r
  | Sum.inr (Sum.inl r) => obsMmMinus4Pt ι D.sb D.hb1 D.hb3 r
  | Sum.inr (Sum.inr _) => obsEv4Pt ι D.sb D.hb1
theorem obsFunctionals4Pt_def (ι : U →L[ℝ] C1ClosureSpace Ω₄) (D : StencilFamily4Pt Ω₄ M)
    (idx : Fin ((M + 1) * d + 1)) : obsFunctionals4Pt ι D idx =
      match (obsIndexEquiv M d).symm idx with
      | Sum.inl (k, r) => obsDel4Pt ι (D.stencils k) (D.hs1 k) (D.hs2 k) (D.hs3 k) (D.hs4 k) r
      | Sum.inr (Sum.inl r) => obsMmMinus4Pt ι D.sb D.hb1 D.hb3 r
      | Sum.inr (Sum.inr _) => obsEv4Pt ι D.sb D.hb1 := by rfl
@[simp, grind =] theorem obsFunctionals4Pt_del (ι : U →L[ℝ] C1ClosureSpace Ω₄)
    (D : StencilFamily4Pt Ω₄ M) (k : Fin M) (r : Fin d) :
    obsFunctionals4Pt ι D (obsIndexEquiv M d (Sum.inl (k, r))) =
      obsDel4Pt ι (D.stencils k) (D.hs1 k) (D.hs2 k) (D.hs3 k) (D.hs4 k) r := by
  simp [obsFunctionals4Pt_def]
@[simp, grind =] theorem obsFunctionals4Pt_mmMinus (ι : U →L[ℝ] C1ClosureSpace Ω₄)
    (D : StencilFamily4Pt Ω₄ M) (r : Fin d) :
    obsFunctionals4Pt ι D (obsIndexEquiv M d (Sum.inr (Sum.inl r))) =
      obsMmMinus4Pt ι D.sb D.hb1 D.hb3 r := by simp [obsFunctionals4Pt_def]
@[simp, grind =] theorem obsFunctionals4Pt_ev (ι : U →L[ℝ] C1ClosureSpace Ω₄)
    (D : StencilFamily4Pt Ω₄ M) : obsFunctionals4Pt ι D (obsIndexEquiv M d (Sum.inr (Sum.inr ()))) =
      obsEv4Pt ι D.sb D.hb1 := by simp [obsFunctionals4Pt_def]
/-- Exact equivalence between flattened scalar constraints `obsFunctionals4Pt ι D idx L =
targetVec M pb cb idx` and bundled four-point conditions `DEL = 0`, `Mm⁻ = pb`, `ev = cb`. -/
theorem forall_obsFunctionals4Pt_eq_iff (ι : U →L[ℝ] C1ClosureSpace Ω₄) (D : StencilFamily4Pt Ω₄ M)
    (pb : FieldVec d) (cb : ℝ) (L : U) :
    (∀ idx, obsFunctionals4Pt ι D idx L = targetVec M pb cb idx) ↔
      (∀ k : Fin M, c1Del4PtCLM (D.stencils k) (D.hs1 k) (D.hs2 k) (D.hs3 k) (D.hs4 k) (ι L) = 0) ∧
        c1MmMinus4PtCLM D.sb D.hb1 D.hb3 (ι L) = pb ∧ c1Ev4PtCLM D.sb D.hb1 (ι L) = cb := by
  refine ⟨fun h ↦ ⟨fun k ↦ ?_, ?_, ?_⟩, fun ⟨hdel, hmm, hev⟩ idx ↦ ?_⟩
  · ext r; simpa using h (obsIndexEquiv M d (Sum.inl (k, r)))
  · ext r; simpa using h (obsIndexEquiv M d (Sum.inr (Sum.inl r)))
  · simpa using h (obsIndexEquiv M d (Sum.inr (Sum.inr ())))
  · obtain ⟨s, rfl⟩ := (obsIndexEquiv M d).surjective idx
    rcases s with ⟨k, r⟩ | (r | ⟨⟩)
    · simp [hdel k]
    · simp [hmm]
    · rw [obsFunctionals4Pt_ev, obsEv4Pt_apply, targetVec_ev, hev]
/-- Bundled reformulation `phiBM4Pt ι D L = (0, pb, cb)` iff all flattened scalar observations
equal `targetVec M pb cb`. -/
theorem phiBM4Pt_eq_iff_forall_obsFunctionals4Pt (ι : U →L[ℝ] C1ClosureSpace Ω₄)
    (D : StencilFamily4Pt Ω₄ M) (pb : FieldVec d) (cb : ℝ) (L : U) :
    phiBM4Pt ι D L = (0, pb, cb) ↔
      ∀ idx, obsFunctionals4Pt ι D idx L = targetVec M pb cb idx := by
  rw [forall_obsFunctionals4Pt_eq_iff, phiBM4Pt_apply, Prod.mk.injEq, Prod.mk.injEq, funext_iff]
  simp only [Pi.zero_apply]

end FourPtObs

end BundledObservations

/-! ### 3. Block Structure of $\Theta$, Posterior Mean & Covariance, Optimal Recovery, and UQ -/

section ScalarKernelAction
variable {X U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [RKHS ℝ U X ℝ]
/-- Double kernel-action formula `Φ (rkhsCovOp U Ψ) = Φ uΨ` where `uΨ x = Ψ (K(x, ·))`
(`Ψ^1 Φ^2 K` in `ml_method.tex` lines 90–94 and 111–127). -/
theorem apply_rkhsCovOp_eq_scalarKer_action (Φ Ψ : StrongDual ℝ U) {uΨ : U}
    (hu : ∀ x : X, uΨ x = Ψ (RKHS.scalarKer U x)) : Φ (rkhsCovOp U Ψ) = Φ uΨ := by
  congr 1; ext x; rw [rkhsCovOp_apply, hu x]
/-- When `U` embeds into `C1ClosureSpace Ω` compatibly with scalar RKHS evaluation on `Ω`,
`(ι (rkhsCovOp U Ψ)).val ⟨x.1, subset_closure x.2⟩ = Ψ (RKHS.scalarKer U x)`. -/
theorem c1_val_rkhsCovOp_eq_scalarKer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} [RKHS ℝ U Ω ℝ] (ι : U →L[ℝ] C1ClosureSpace Ω)
    (hι : ∀ (f : U) (x : Ω), f x = (ι f).val ⟨x.1, subset_closure x.2⟩)
    (Ψ : StrongDual ℝ U) (x : Ω) :
    (ι (rkhsCovOp U Ψ)).val ⟨x.1, subset_closure x.2⟩ = Ψ (RKHS.scalarKer U x) := by
  rw [← hι (rkhsCovOp U Ψ) x, rkhsCovOp_apply]
/-- Kernel-action expansion of `posteriorCovBilin Φ ψ φ` (Eq. `eq:CovPosteriorLd`). -/
theorem posteriorCovBilin_eq_scalarKer_action {n : ℕ} (Φ : Fin n → StrongDual ℝ U)
    (ψ φ : StrongDual ℝ U) :
    posteriorCovBilin Φ ψ φ = ψ (rkhsCovOp U φ) -
      dotProduct (fun i ↦ ψ (rkhsCovOp U (Φ i)))
        ((gramMatrix Φ)⁻¹ *ᵥ fun j ↦ Φ j (rkhsCovOp U φ)) ∧
      (∀ x : X, rkhsCovOp U φ x = φ (RKHS.scalarKer U x)) ∧
      (∀ i (x : X), rkhsCovOp U (Φ i) x = Φ i (RKHS.scalarKer U x)) := by
  refine ⟨?_, fun x ↦ rkhsCovOp_apply φ x, fun i x ↦ rkhsCovOp_apply (Φ i) x⟩
  rw [posteriorCovBilin_def]
  have hcomm : (fun i ↦ φ (rkhsCovOp U (Φ i))) = fun j ↦ Φ j (rkhsCovOp U φ) :=
    funext fun j ↦ apply_rkhsCovOp_comm (Φ j) φ
  rw [hcomm]

end ScalarKernelAction

/-- **Probabilistic Gaussian posterior & Uncertainty Quantification for any linear observable
(Owhadi–Scovel Cor. 17.12 & Eq. `eq:StndDEL`)**: for any canonical Gaussian process `ξ` on `U`,
linearly independent observation family `Φ : Fin n → StrongDual ℝ U`, and test observable
`ψ : StrongDual ℝ U`, the posterior residual `R_ψ` is zero-mean Gaussian, independent of `Φ(ξ)`,
with variance `ψ (posteriorCovOp Φ ψ)` and standard deviation `√(ψ (posteriorCovOp Φ ψ))`. -/
theorem posterior_observable_uncertainty {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] {n : ℕ} {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} {ξ : StrongDual ℝ U → Ω_prob → ℝ}
    (hξ : IsCanonicalGaussianProcess U P ξ) {Φ : Fin n → StrongDual ℝ U}
    (hΦ : LinearIndependent ℝ Φ) (ψ : StrongDual ℝ U) :
    let R := posteriorResidual Φ ξ ψ
    HasGaussianLaw R P ∧ (∫ ω, R ω ∂P = 0) ∧ IndepFun R (fun ω i ↦ ξ (Φ i) ω) P ∧
      Var[R; P] = ψ (posteriorCovOp Φ ψ) ∧
      Real.sqrt (Var[R; P]) = Real.sqrt (ψ (posteriorCovOp Φ ψ)) := by
  intro R; rw [apply_posteriorCovOp]
  exact ⟨hasGaussianLaw_posteriorResidual hξ Φ ψ, integral_posteriorResidual_eq_zero hξ Φ ψ,
    indepFun_posteriorResidual_obs hξ hΦ ψ, variance_posteriorResidual hξ hΦ ψ,
    sqrt_variance_posteriorResidual hξ hΦ ψ⟩

section Posterior3Pt
variable {d M : ℕ} {Ω : Set (ThreePtDomain d)}
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
/-- Observation Gram matrix `Θ ∈ ℝ^{((M+1)d+1) × ((M+1)d+1)}` for 3-point Lagrangians
(Eq. `eq:ThetaMatLd`). -/
def thetaMatrix3Pt (ι : U →L[ℝ] C1ClosureSpace Ω) (D : StencilFamily3Pt Ω M) :
    Matrix (Fin ((M + 1) * d + 1)) (Fin ((M + 1) * d + 1)) ℝ :=
  gramMatrix (obsFunctionals3Pt ι D)
theorem thetaMatrix3Pt_def (ι : U →L[ℝ] C1ClosureSpace Ω) (D : StencilFamily3Pt Ω M) :
    thetaMatrix3Pt ι D = gramMatrix (obsFunctionals3Pt ι D) := by rfl
/-- Complete 9-block entry decomposition of `thetaMatrix3Pt` matching Eq. `eq:ThetaMatLd`. -/
theorem thetaMatrix3Pt_blocks (ι : U →L[ℝ] C1ClosureSpace Ω) (D : StencilFamily3Pt Ω M) :
    (∀ (i j : Fin M) (r s : Fin d), thetaMatrix3Pt ι D (obsIndexEquiv M d (Sum.inl (j, r)))
      (obsIndexEquiv M d (Sum.inl (i, s))) = obsDel3Pt ι (D.stencils j) (D.hs1 j) (D.hs2 j)
        (D.hs3 j) r (rkhsCovOp U (obsDel3Pt ι (D.stencils i) (D.hs1 i) (D.hs2 i) (D.hs3 i) s))) ∧
    (∀ (j : Fin M) (r s : Fin d), thetaMatrix3Pt ι D (obsIndexEquiv M d (Sum.inl (j, r)))
      (obsIndexEquiv M d (Sum.inr (Sum.inl s))) = obsDel3Pt ι (D.stencils j) (D.hs1 j) (D.hs2 j)
        (D.hs3 j) r (rkhsCovOp U (obsMmMinus3Pt ι D.sb D.hb1 D.hb3 s))) ∧
    (∀ (j : Fin M) (r : Fin d), thetaMatrix3Pt ι D (obsIndexEquiv M d (Sum.inl (j, r)))
      (obsIndexEquiv M d (Sum.inr (Sum.inr ()))) = obsDel3Pt ι (D.stencils j) (D.hs1 j) (D.hs2 j)
        (D.hs3 j) r (rkhsCovOp U (obsEv3Pt ι D.sb D.hb1))) ∧
    (∀ (i : Fin M) (r s : Fin d), thetaMatrix3Pt ι D (obsIndexEquiv M d (Sum.inr (Sum.inl r)))
      (obsIndexEquiv M d (Sum.inl (i, s))) = obsMmMinus3Pt ι D.sb D.hb1 D.hb3 r
        (rkhsCovOp U (obsDel3Pt ι (D.stencils i) (D.hs1 i) (D.hs2 i) (D.hs3 i) s))) ∧
    (∀ r s : Fin d, thetaMatrix3Pt ι D (obsIndexEquiv M d (Sum.inr (Sum.inl r)))
      (obsIndexEquiv M d (Sum.inr (Sum.inl s))) = obsMmMinus3Pt ι D.sb D.hb1 D.hb3 r
        (rkhsCovOp U (obsMmMinus3Pt ι D.sb D.hb1 D.hb3 s))) ∧
    (∀ r : Fin d, thetaMatrix3Pt ι D (obsIndexEquiv M d (Sum.inr (Sum.inl r)))
      (obsIndexEquiv M d (Sum.inr (Sum.inr ()))) = obsMmMinus3Pt ι D.sb D.hb1 D.hb3 r
        (rkhsCovOp U (obsEv3Pt ι D.sb D.hb1))) ∧
    (∀ (i : Fin M) (s : Fin d), thetaMatrix3Pt ι D (obsIndexEquiv M d (Sum.inr (Sum.inr ())))
      (obsIndexEquiv M d (Sum.inl (i, s))) = obsEv3Pt ι D.sb D.hb1
        (rkhsCovOp U (obsDel3Pt ι (D.stencils i) (D.hs1 i) (D.hs2 i) (D.hs3 i) s))) ∧
    (∀ s : Fin d, thetaMatrix3Pt ι D (obsIndexEquiv M d (Sum.inr (Sum.inr ())))
      (obsIndexEquiv M d (Sum.inr (Sum.inl s))) = obsEv3Pt ι D.sb D.hb1
        (rkhsCovOp U (obsMmMinus3Pt ι D.sb D.hb1 D.hb3 s))) ∧
    thetaMatrix3Pt ι D (obsIndexEquiv M d (Sum.inr (Sum.inr ())))
      (obsIndexEquiv M d (Sum.inr (Sum.inr ()))) =
        obsEv3Pt ι D.sb D.hb1 (rkhsCovOp U (obsEv3Pt ι D.sb D.hb1)) := by
  simp [thetaMatrix3Pt_def]
/-- Kernel-action formulas for `thetaMatrix3Pt` in a compatibly embedded scalar RKHS over `Ω`. -/
theorem thetaMatrix3Pt_scalarKer_blocks [RKHS ℝ U Ω ℝ] (ι : U →L[ℝ] C1ClosureSpace Ω)
    (hι : ∀ (f : U) (x : Ω), f x = (ι f).val ⟨x.1, subset_closure x.2⟩)
    (D : StencilFamily3Pt Ω M) :
    (∀ (idx : Fin ((M + 1) * d + 1)) (x : Ω),
      rkhsCovOp U (obsFunctionals3Pt ι D idx) x =
        obsFunctionals3Pt ι D idx (RKHS.scalarKer U x)) ∧
    (∀ hb1Ω : pr7Pt1 D.sb ∈ Ω,
      thetaMatrix3Pt ι D (obsIndexEquiv M d (Sum.inr (Sum.inr ())))
        (obsIndexEquiv M d (Sum.inr (Sum.inr ()))) =
        RKHS.kernel U ⟨pr7Pt1 D.sb, hb1Ω⟩ ⟨pr7Pt1 D.sb, hb1Ω⟩ 1) := by
  refine ⟨fun idx x ↦ rkhsCovOp_apply _ x, fun hb1Ω ↦ ?_⟩
  have hev : obsEv3Pt ι D.sb D.hb1 = RKHS.eval U ⟨pr7Pt1 D.sb, hb1Ω⟩ := by
    ext f; rw [obsEv3Pt_apply, c1Ev3PtCLM_apply, RKHS.eval_apply, hι f ⟨pr7Pt1 D.sb, hb1Ω⟩]
  rw [thetaMatrix3Pt_def, gramMatrix_apply, obsFunctionals3Pt_ev, hev, rkhsCovOp_eval,
    RKHS.eval_apply, RKHS.scalarKer_apply]
/-- Posterior mean three-point discrete Lagrangian `L_d^M ∈ U` (Eq. `eq:LdPosterior`). -/
def learnedLagrangian3Pt (ι : U →L[ℝ] C1ClosureSpace Ω) (D : StencilFamily3Pt Ω M)
    (pb : FieldVec d) (cb : ℝ) : U :=
  posteriorMean (obsFunctionals3Pt ι D) (targetVec M pb cb)
theorem learnedLagrangian3Pt_def (ι : U →L[ℝ] C1ClosureSpace Ω) (D : StencilFamily3Pt Ω M)
    (pb : FieldVec d) (cb : ℝ) : learnedLagrangian3Pt ι D pb cb =
      posteriorMean (obsFunctionals3Pt ι D) (targetVec M pb cb) := by rfl
/-- Posterior covariance operator `𝒦_{Φ_b^M} : StrongDual ℝ U →L[ℝ] U` (Eq. `eq:CovPosteriorLd`). -/
def learnedCovOp3Pt (ι : U →L[ℝ] C1ClosureSpace Ω) (D : StencilFamily3Pt Ω M) :
    StrongDual ℝ U →L[ℝ] U := posteriorCovOp (obsFunctionals3Pt ι D)
theorem learnedCovOp3Pt_def (ι : U →L[ℝ] C1ClosureSpace Ω) (D : StencilFamily3Pt Ω M) :
    learnedCovOp3Pt ι D = posteriorCovOp (obsFunctionals3Pt ι D) := by rfl
/-- Invertibility of `thetaMatrix3Pt ι D` iff `obsFunctionals3Pt ι D` is linearly independent. -/
theorem isUnit_thetaMatrix3Pt_iff_linearIndependent (ι : U →L[ℝ] C1ClosureSpace Ω)
    (D : StencilFamily3Pt Ω M) :
    IsUnit (thetaMatrix3Pt ι D) ↔ LinearIndependent ℝ (obsFunctionals3Pt ι D) := by
  rw [thetaMatrix3Pt_def, isUnit_gramMatrix_iff_linearIndependent]
/-- **Exact training stencil & normalisation satisfaction (3-point)**: under linear independence of
`obsFunctionals3Pt ι D`, `learnedLagrangian3Pt` satisfies `DEL = 0`, `Mm⁻ = pb`, and `ev = cb`. -/
theorem learnedLagrangian3Pt_satisfies_constraints (ι : U →L[ℝ] C1ClosureSpace Ω)
    (D : StencilFamily3Pt Ω M) (pb : FieldVec d) (cb : ℝ)
    (hLI : LinearIndependent ℝ (obsFunctionals3Pt ι D)) :
    (∀ k : Fin M, c1Del3PtCLM (D.stencils k) (D.hs1 k) (D.hs2 k) (D.hs3 k)
      (ι (learnedLagrangian3Pt ι D pb cb)) = 0) ∧
      c1MmMinus3PtCLM D.sb D.hb1 D.hb3 (ι (learnedLagrangian3Pt ι D pb cb)) = pb ∧
      c1Ev3PtCLM D.sb D.hb1 (ι (learnedLagrangian3Pt ι D pb cb)) = cb := by
  rw [← forall_obsFunctionals3Pt_eq_iff, learnedLagrangian3Pt_def]
  exact apply_posteriorMean_self hLI (targetVec M pb cb)
/-- **Convex optimal recovery characterization (Eq. `eq:ConvexOpt`, 3-point)**:
`learnedLagrangian3Pt` is the unique norm minimizer on `{L : U | phiBM3Pt ι D L = (0, pb, cb)}`. -/
theorem learnedLagrangian3Pt_unique_min_norm (ι : U →L[ℝ] C1ClosureSpace Ω)
    (D : StencilFamily3Pt Ω M) (pb : FieldVec d) (cb : ℝ)
    (hLI : LinearIndependent ℝ (obsFunctionals3Pt ι D)) :
    phiBM3Pt ι D (learnedLagrangian3Pt ι D pb cb) = (0, pb, cb) ∧
      IsMinOn norm {L : U | phiBM3Pt ι D L = (0, pb, cb)} (learnedLagrangian3Pt ι D pb cb) ∧
      ∀ L : U, phiBM3Pt ι D L = (0, pb, cb) →
        (‖L‖ ≤ ‖learnedLagrangian3Pt ι D pb cb‖ ↔ L = learnedLagrangian3Pt ι D pb cb) := by
  have hset : {L : U | phiBM3Pt ι D L = (0, pb, cb)} =
      {L : U | ∀ idx, obsFunctionals3Pt ι D idx L = targetVec M pb cb idx} := by
    ext L; exact phiBM3Pt_eq_iff_forall_obsFunctionals3Pt ι D pb cb L
  obtain ⟨hmem, hmin, huniq⟩ := posteriorMean_unique_min_norm hLI (targetVec M pb cb)
  rw [learnedLagrangian3Pt_def, hset]
  exact ⟨(phiBM3Pt_eq_iff_forall_obsFunctionals3Pt ι D pb cb _).mpr hmem, hmin,
    fun L hL ↦ huniq L ((phiBM3Pt_eq_iff_forall_obsFunctionals3Pt ι D pb cb L).mp hL)⟩
/-- **Probabilistic Gaussian posterior & Uncertainty Quantification (Eq. `eq:StndDEL`, 3-point)**.
-/
theorem del3Pt_posterior_uncertainty {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} {ξ : StrongDual ℝ U → Ω_prob → ℝ}
    (hξ : IsCanonicalGaussianProcess U P ξ) (ι : U →L[ℝ] C1ClosureSpace Ω)
    (D : StencilFamily3Pt Ω M) (hLI : LinearIndependent ℝ (obsFunctionals3Pt ι D))
    (s : SevenPtStencil d) (hs1 : pr7Pt1 s ∈ closure Ω) (hs2 : pr7Pt2 s ∈ closure Ω)
    (hs3 : pr7Pt3 s ∈ closure Ω) (r : Fin d) :
    let ψ := obsDel3Pt ι s hs1 hs2 hs3 r
    let R := posteriorResidual (obsFunctionals3Pt ι D) ξ ψ
    HasGaussianLaw R P ∧ (∫ ω, R ω ∂P = 0) ∧
      IndepFun R (fun ω idx ↦ ξ (obsFunctionals3Pt ι D idx) ω) P ∧
      Var[R; P] = ψ (learnedCovOp3Pt ι D ψ) ∧
      Real.sqrt (Var[R; P]) = Real.sqrt (ψ (learnedCovOp3Pt ι D ψ)) := by
  intro ψ R; rw [learnedCovOp3Pt_def, apply_posteriorCovOp]
  exact ⟨hasGaussianLaw_posteriorResidual hξ _ ψ, integral_posteriorResidual_eq_zero hξ _ ψ,
    indepFun_posteriorResidual_obs hξ hLI ψ, variance_posteriorResidual hξ hLI ψ,
    sqrt_variance_posteriorResidual hξ hLI ψ⟩
/-- **Zero posterior uncertainty on training stencils (3-point, `Experiment_SE.tex` line 86)**. -/
theorem del3Pt_posterior_stdDev_training_eq_zero {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} {ξ : StrongDual ℝ U → Ω_prob → ℝ}
    (hξ : IsCanonicalGaussianProcess U P ξ) (ι : U →L[ℝ] C1ClosureSpace Ω)
    (D : StencilFamily3Pt Ω M) (hLI : LinearIndependent ℝ (obsFunctionals3Pt ι D))
    (k : Fin M) (r : Fin d) :
    let ψ := obsDel3Pt ι (D.stencils k) (D.hs1 k) (D.hs2 k) (D.hs3 k) r
    ψ (learnedCovOp3Pt ι D ψ) = 0 ∧
      Real.sqrt (Var[posteriorResidual (obsFunctionals3Pt ι D) ξ ψ; P]) = 0 := by
  intro ψ
  have hψ : ψ = obsFunctionals3Pt ι D (obsIndexEquiv M d (Sum.inl (k, r))) :=
    (obsFunctionals3Pt_del ι D k r).symm
  rw [learnedCovOp3Pt_def, apply_posteriorCovOp, sqrt_variance_posteriorResidual hξ hLI ψ, hψ,
    posteriorCovBilin_self_apply_eq_zero hLI, Real.sqrt_zero]
  exact ⟨rfl, rfl⟩

end Posterior3Pt

section Posterior4Pt
variable {d M : ℕ} {Ω₄ : Set (FourPtDomain d)}
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
/-- Observation Gram matrix `Θ ∈ ℝ^{((M+1)d+1) × ((M+1)d+1)}` for 4-point Lagrangians
(Eq. `eq:ThetaMatLd`). -/
def thetaMatrix4Pt (ι : U →L[ℝ] C1ClosureSpace Ω₄) (D : StencilFamily4Pt Ω₄ M) :
    Matrix (Fin ((M + 1) * d + 1)) (Fin ((M + 1) * d + 1)) ℝ :=
  gramMatrix (obsFunctionals4Pt ι D)
theorem thetaMatrix4Pt_def (ι : U →L[ℝ] C1ClosureSpace Ω₄) (D : StencilFamily4Pt Ω₄ M) :
    thetaMatrix4Pt ι D = gramMatrix (obsFunctionals4Pt ι D) := by rfl
/-- Complete 9-block entry decomposition of `thetaMatrix4Pt` matching Eq. `eq:ThetaMatLd`. -/
theorem thetaMatrix4Pt_blocks (ι : U →L[ℝ] C1ClosureSpace Ω₄) (D : StencilFamily4Pt Ω₄ M) :
    (∀ (i j : Fin M) (r s : Fin d), thetaMatrix4Pt ι D (obsIndexEquiv M d (Sum.inl (j, r)))
      (obsIndexEquiv M d (Sum.inl (i, s))) = obsDel4Pt ι (D.stencils j) (D.hs1 j) (D.hs2 j)
        (D.hs3 j) (D.hs4 j) r
          (rkhsCovOp U (obsDel4Pt ι (D.stencils i) (D.hs1 i) (D.hs2 i) (D.hs3 i) (D.hs4 i) s))) ∧
    (∀ (j : Fin M) (r s : Fin d), thetaMatrix4Pt ι D (obsIndexEquiv M d (Sum.inl (j, r)))
      (obsIndexEquiv M d (Sum.inr (Sum.inl s))) = obsDel4Pt ι (D.stencils j) (D.hs1 j) (D.hs2 j)
        (D.hs3 j) (D.hs4 j) r (rkhsCovOp U (obsMmMinus4Pt ι D.sb D.hb1 D.hb3 s))) ∧
    (∀ (j : Fin M) (r : Fin d), thetaMatrix4Pt ι D (obsIndexEquiv M d (Sum.inl (j, r)))
      (obsIndexEquiv M d (Sum.inr (Sum.inr ()))) = obsDel4Pt ι (D.stencils j) (D.hs1 j) (D.hs2 j)
        (D.hs3 j) (D.hs4 j) r (rkhsCovOp U (obsEv4Pt ι D.sb D.hb1))) ∧
    (∀ (i : Fin M) (r s : Fin d), thetaMatrix4Pt ι D (obsIndexEquiv M d (Sum.inr (Sum.inl r)))
      (obsIndexEquiv M d (Sum.inl (i, s))) = obsMmMinus4Pt ι D.sb D.hb1 D.hb3 r
        (rkhsCovOp U (obsDel4Pt ι (D.stencils i) (D.hs1 i) (D.hs2 i) (D.hs3 i) (D.hs4 i) s))) ∧
    (∀ r s : Fin d, thetaMatrix4Pt ι D (obsIndexEquiv M d (Sum.inr (Sum.inl r)))
      (obsIndexEquiv M d (Sum.inr (Sum.inl s))) = obsMmMinus4Pt ι D.sb D.hb1 D.hb3 r
        (rkhsCovOp U (obsMmMinus4Pt ι D.sb D.hb1 D.hb3 s))) ∧
    (∀ r : Fin d, thetaMatrix4Pt ι D (obsIndexEquiv M d (Sum.inr (Sum.inl r)))
      (obsIndexEquiv M d (Sum.inr (Sum.inr ()))) = obsMmMinus4Pt ι D.sb D.hb1 D.hb3 r
        (rkhsCovOp U (obsEv4Pt ι D.sb D.hb1))) ∧
    (∀ (i : Fin M) (s : Fin d), thetaMatrix4Pt ι D (obsIndexEquiv M d (Sum.inr (Sum.inr ())))
      (obsIndexEquiv M d (Sum.inl (i, s))) = obsEv4Pt ι D.sb D.hb1
        (rkhsCovOp U (obsDel4Pt ι (D.stencils i) (D.hs1 i) (D.hs2 i) (D.hs3 i) (D.hs4 i) s))) ∧
    (∀ s : Fin d, thetaMatrix4Pt ι D (obsIndexEquiv M d (Sum.inr (Sum.inr ())))
      (obsIndexEquiv M d (Sum.inr (Sum.inl s))) = obsEv4Pt ι D.sb D.hb1
        (rkhsCovOp U (obsMmMinus4Pt ι D.sb D.hb1 D.hb3 s))) ∧
    thetaMatrix4Pt ι D (obsIndexEquiv M d (Sum.inr (Sum.inr ())))
      (obsIndexEquiv M d (Sum.inr (Sum.inr ()))) =
        obsEv4Pt ι D.sb D.hb1 (rkhsCovOp U (obsEv4Pt ι D.sb D.hb1)) := by
  simp [thetaMatrix4Pt_def]
/-- Kernel-action formulas for `thetaMatrix4Pt` in a compatibly embedded scalar RKHS over `Ω₄`. -/
theorem thetaMatrix4Pt_scalarKer_blocks [RKHS ℝ U Ω₄ ℝ] (ι : U →L[ℝ] C1ClosureSpace Ω₄)
    (hι : ∀ (f : U) (x : Ω₄), f x = (ι f).val ⟨x.1, subset_closure x.2⟩)
    (D : StencilFamily4Pt Ω₄ M) :
    (∀ (idx : Fin ((M + 1) * d + 1)) (x : Ω₄),
      rkhsCovOp U (obsFunctionals4Pt ι D idx) x =
        obsFunctionals4Pt ι D idx (RKHS.scalarKer U x)) ∧
    (∀ hb1Ω : pr9Pt1 D.sb ∈ Ω₄,
      thetaMatrix4Pt ι D (obsIndexEquiv M d (Sum.inr (Sum.inr ())))
        (obsIndexEquiv M d (Sum.inr (Sum.inr ()))) =
        RKHS.kernel U ⟨pr9Pt1 D.sb, hb1Ω⟩ ⟨pr9Pt1 D.sb, hb1Ω⟩ 1) := by
  refine ⟨fun idx x ↦ rkhsCovOp_apply _ x, fun hb1Ω ↦ ?_⟩
  have hev : obsEv4Pt ι D.sb D.hb1 = RKHS.eval U ⟨pr9Pt1 D.sb, hb1Ω⟩ := by
    ext f; rw [obsEv4Pt_apply, c1Ev4PtCLM_apply, RKHS.eval_apply, hι f ⟨pr9Pt1 D.sb, hb1Ω⟩]
  rw [thetaMatrix4Pt_def, gramMatrix_apply, obsFunctionals4Pt_ev, hev, rkhsCovOp_eval,
    RKHS.eval_apply, RKHS.scalarKer_apply]
/-- Posterior mean four-point discrete Lagrangian `L_d^M ∈ U` (Eq. `eq:LdPosterior`). -/
def learnedLagrangian4Pt (ι : U →L[ℝ] C1ClosureSpace Ω₄) (D : StencilFamily4Pt Ω₄ M)
    (pb : FieldVec d) (cb : ℝ) : U :=
  posteriorMean (obsFunctionals4Pt ι D) (targetVec M pb cb)
theorem learnedLagrangian4Pt_def (ι : U →L[ℝ] C1ClosureSpace Ω₄) (D : StencilFamily4Pt Ω₄ M)
    (pb : FieldVec d) (cb : ℝ) : learnedLagrangian4Pt ι D pb cb =
      posteriorMean (obsFunctionals4Pt ι D) (targetVec M pb cb) := by rfl
/-- Posterior covariance operator `𝒦_{Φ_b^M} : StrongDual ℝ U →L[ℝ] U` (Eq. `eq:CovPosteriorLd`). -/
def learnedCovOp4Pt (ι : U →L[ℝ] C1ClosureSpace Ω₄) (D : StencilFamily4Pt Ω₄ M) :
    StrongDual ℝ U →L[ℝ] U := posteriorCovOp (obsFunctionals4Pt ι D)
theorem learnedCovOp4Pt_def (ι : U →L[ℝ] C1ClosureSpace Ω₄) (D : StencilFamily4Pt Ω₄ M) :
    learnedCovOp4Pt ι D = posteriorCovOp (obsFunctionals4Pt ι D) := by rfl
/-- Invertibility of `thetaMatrix4Pt ι D` iff `obsFunctionals4Pt ι D` is linearly independent. -/
theorem isUnit_thetaMatrix4Pt_iff_linearIndependent (ι : U →L[ℝ] C1ClosureSpace Ω₄)
    (D : StencilFamily4Pt Ω₄ M) :
    IsUnit (thetaMatrix4Pt ι D) ↔ LinearIndependent ℝ (obsFunctionals4Pt ι D) := by
  rw [thetaMatrix4Pt_def, isUnit_gramMatrix_iff_linearIndependent]
/-- **Exact training stencil & normalisation satisfaction (4-point)**. -/
theorem learnedLagrangian4Pt_satisfies_constraints (ι : U →L[ℝ] C1ClosureSpace Ω₄)
    (D : StencilFamily4Pt Ω₄ M) (pb : FieldVec d) (cb : ℝ)
    (hLI : LinearIndependent ℝ (obsFunctionals4Pt ι D)) :
    (∀ k : Fin M, c1Del4PtCLM (D.stencils k) (D.hs1 k) (D.hs2 k) (D.hs3 k) (D.hs4 k)
      (ι (learnedLagrangian4Pt ι D pb cb)) = 0) ∧
      c1MmMinus4PtCLM D.sb D.hb1 D.hb3 (ι (learnedLagrangian4Pt ι D pb cb)) = pb ∧
      c1Ev4PtCLM D.sb D.hb1 (ι (learnedLagrangian4Pt ι D pb cb)) = cb := by
  rw [← forall_obsFunctionals4Pt_eq_iff, learnedLagrangian4Pt_def]
  exact apply_posteriorMean_self hLI (targetVec M pb cb)
/-- **Convex optimal recovery characterization (Eq. `eq:ConvexOpt`, 4-point)**. -/
theorem learnedLagrangian4Pt_unique_min_norm (ι : U →L[ℝ] C1ClosureSpace Ω₄)
    (D : StencilFamily4Pt Ω₄ M) (pb : FieldVec d) (cb : ℝ)
    (hLI : LinearIndependent ℝ (obsFunctionals4Pt ι D)) :
    phiBM4Pt ι D (learnedLagrangian4Pt ι D pb cb) = (0, pb, cb) ∧
      IsMinOn norm {L : U | phiBM4Pt ι D L = (0, pb, cb)} (learnedLagrangian4Pt ι D pb cb) ∧
      ∀ L : U, phiBM4Pt ι D L = (0, pb, cb) →
        (‖L‖ ≤ ‖learnedLagrangian4Pt ι D pb cb‖ ↔ L = learnedLagrangian4Pt ι D pb cb) := by
  have hset : {L : U | phiBM4Pt ι D L = (0, pb, cb)} =
      {L : U | ∀ idx, obsFunctionals4Pt ι D idx L = targetVec M pb cb idx} := by
    ext L; exact phiBM4Pt_eq_iff_forall_obsFunctionals4Pt ι D pb cb L
  obtain ⟨hmem, hmin, huniq⟩ := posteriorMean_unique_min_norm hLI (targetVec M pb cb)
  rw [learnedLagrangian4Pt_def, hset]
  exact ⟨(phiBM4Pt_eq_iff_forall_obsFunctionals4Pt ι D pb cb _).mpr hmem, hmin,
    fun L hL ↦ huniq L ((phiBM4Pt_eq_iff_forall_obsFunctionals4Pt ι D pb cb L).mp hL)⟩
/-- **Probabilistic Gaussian posterior & Uncertainty Quantification (Eq. `eq:StndDEL`, 4-point)**.
-/
theorem del4Pt_posterior_uncertainty {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} {ξ : StrongDual ℝ U → Ω_prob → ℝ}
    (hξ : IsCanonicalGaussianProcess U P ξ) (ι : U →L[ℝ] C1ClosureSpace Ω₄)
    (D : StencilFamily4Pt Ω₄ M) (hLI : LinearIndependent ℝ (obsFunctionals4Pt ι D))
    (s : NinePtStencil d) (hs1 : pr9Pt1 s ∈ closure Ω₄) (hs2 : pr9Pt2 s ∈ closure Ω₄)
    (hs3 : pr9Pt3 s ∈ closure Ω₄) (hs4 : pr9Pt4 s ∈ closure Ω₄) (r : Fin d) :
    let ψ := obsDel4Pt ι s hs1 hs2 hs3 hs4 r
    let R := posteriorResidual (obsFunctionals4Pt ι D) ξ ψ
    HasGaussianLaw R P ∧ (∫ ω, R ω ∂P = 0) ∧
      IndepFun R (fun ω idx ↦ ξ (obsFunctionals4Pt ι D idx) ω) P ∧
      Var[R; P] = ψ (learnedCovOp4Pt ι D ψ) ∧
      Real.sqrt (Var[R; P]) = Real.sqrt (ψ (learnedCovOp4Pt ι D ψ)) := by
  intro ψ R; rw [learnedCovOp4Pt_def, apply_posteriorCovOp]
  exact ⟨hasGaussianLaw_posteriorResidual hξ _ ψ, integral_posteriorResidual_eq_zero hξ _ ψ,
    indepFun_posteriorResidual_obs hξ hLI ψ, variance_posteriorResidual hξ hLI ψ,
    sqrt_variance_posteriorResidual hξ hLI ψ⟩
/-- **Zero posterior uncertainty on training stencils (4-point, `Experiment_SE.tex` line 86)**. -/
theorem del4Pt_posterior_stdDev_training_eq_zero {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} {ξ : StrongDual ℝ U → Ω_prob → ℝ}
    (hξ : IsCanonicalGaussianProcess U P ξ) (ι : U →L[ℝ] C1ClosureSpace Ω₄)
    (D : StencilFamily4Pt Ω₄ M) (hLI : LinearIndependent ℝ (obsFunctionals4Pt ι D))
    (k : Fin M) (r : Fin d) :
    let ψ := obsDel4Pt ι (D.stencils k) (D.hs1 k) (D.hs2 k) (D.hs3 k) (D.hs4 k) r
    ψ (learnedCovOp4Pt ι D ψ) = 0 ∧
      Real.sqrt (Var[posteriorResidual (obsFunctionals4Pt ι D) ξ ψ; P]) = 0 := by
  intro ψ
  have hψ : ψ = obsFunctionals4Pt ι D (obsIndexEquiv M d (Sum.inl (k, r))) :=
    (obsFunctionals4Pt_del ι D k r).symm
  rw [learnedCovOp4Pt_def, apply_posteriorCovOp, sqrt_variance_posteriorResidual hξ hLI ψ, hψ,
    posteriorCovBilin_self_apply_eq_zero hLI, Real.sqrt_zero]
  exact ⟨rfl, rfl⟩

end Posterior4Pt

/-! ### 4. Gauge Compatibility of Normalisation and Concrete 3-Point RKHS Witness -/

section GaugeNormalisationCompatibility

/-- **Gauge compatibility of three-point `(Mm⁻, ev)` normalisation (`ml_method.tex` Remark
`Normalisation`, lines 133–136)**: for any globally `C^1` reference Lagrangian `Lref` and base
stencil `sb`, there exists a globally `C^1` Lagrangian `L` gauge-equivalent to `Lref`
(`IsGaugeEquiv3Pt L Lref`, matching `exists_gaugeEquiv_normalise3Pt_mmMinus`) whose
`C1ClosureSpace Ω` image has identical `c1Del3PtCLM` on all stencils in `closure Ω` and satisfies
`(c1MmMinus3PtCLM sb hb1 hb3 LC1, c1Ev3PtCLM sb hb1 LC1) = (pb, cb)`. -/
theorem exists_c1GaugeEquiv_normalise3Pt_mmMinus {d : ℕ} {Ω : Set (ThreePtDomain d)}
    (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω)) {Lref : ThreePtDomain d → ℝ}
    (hLref : ContDiff ℝ 1 Lref) (sb : SevenPtStencil d)
    (hb1 : pr7Pt1 sb ∈ closure Ω) (hb3 : pr7Pt3 sb ∈ closure Ω) (pb : FieldVec d) (cb : ℝ) :
    let LrefC1 := C1ClosureSpace.ofContDiff hΩ hK Lref hLref
    ∃ (L : ThreePtDomain d → ℝ) (hL : ContDiff ℝ 1 L),
      let LC1 := C1ClosureSpace.ofContDiff hΩ hK L hL
      IsGaugeEquiv3Pt L Lref ∧
        (∀ (s : SevenPtStencil d) (hs1 : pr7Pt1 s ∈ closure Ω) (hs2 : pr7Pt2 s ∈ closure Ω)
          (hs3 : pr7Pt3 s ∈ closure Ω),
          c1Del3PtCLM s hs1 hs2 hs3 LC1 = c1Del3PtCLM s hs1 hs2 hs3 LrefC1) ∧
        c1MmMinus3PtCLM sb hb1 hb3 LC1 = pb ∧ c1Ev3PtCLM sb hb1 LC1 = cb := by
  intro LrefC1; have hDiffRef : Differentiable ℝ Lref := hLref.differentiable one_ne_zero
  let w : FieldVec d := mmMinus3Pt Lref sb - pb
  let c : ℝ := cb - Lref (pr7Pt1 sb) + ⟪w, sb 1 - sb 0⟫_ℝ
  let φG : StrongDual ℝ (ThreePtDomain d) :=
    (toDual ℝ (FieldVec d) w).comp (ContinuousLinearMap.fst ℝ (FieldVec d) (TwoPtDomain d)) -
      (toDual ℝ (FieldVec d) w).comp ((ContinuousLinearMap.fst ℝ (FieldVec d) (FieldVec d)).comp
        (ContinuousLinearMap.snd ℝ (FieldVec d) (TwoPtDomain d)))
  let L : ThreePtDomain d → ℝ := fun p ↦ Lref p + (φG p + c)
  have hL_cd : ContDiff ℝ 1 L := hLref.add (φG.contDiff.add contDiff_const)
  have hL_eq : L = fun p ↦ 1 * Lref p +
      discreteDiv3Pt (fun x ↦ ⟪w, x⟫_ℝ) (fun _ ↦ 0) (fun _ ↦ 0) p + c := by
    ext p; simp [L, φG, discreteDiv3Pt_def]; ring
  have hGauge : IsGaugeEquiv3Pt L Lref := hL_eq ▸ isGaugeEquiv3Pt_scale_add_div_add_const
    hDiffRef one_ne_zero c (toDual ℝ (FieldVec d) w).differentiable
    (differentiable_const 0) (differentiable_const 0)
  have hg1 : dualToGrad3Pt1 d φG = w := ext_inner_right ℝ fun v ↦ by
    rw [inner_dualToGrad3Pt1]; simp [φG]
  have hg2 : dualToGrad3Pt2 d φG = -w := ext_inner_right ℝ fun v ↦ by
    rw [inner_dualToGrad3Pt2, inner_neg_left]; simp [φG]
  have hg3 : dualToGrad3Pt3 d φG = 0 := ext_inner_right ℝ fun v ↦ by
    rw [inner_dualToGrad3Pt3]; simp [φG]
  have hderiv_add (x : closure Ω) :
      (C1ClosureSpace.ofContDiff hΩ hK L hL_cd).deriv x = LrefC1.deriv x + φG := by
    rw [C1ClosureSpace.ofContDiff_deriv_apply, C1ClosureSpace.ofContDiff_deriv_apply]
    have hdG : HasFDerivAt (fun p ↦ φG p + c) (φG + 0) x.1 :=
      φG.hasFDerivAt.add (hasFDerivAt_const c x.1)
    rw [add_zero] at hdG; exact (((hDiffRef x.1).hasFDerivAt).add hdG).fderiv
  refine ⟨L, hL_cd, hGauge, fun s hs1 hs2 hs3 ↦ ?_, ?_, ?_⟩
  · rw [c1Del3PtCLM_apply, c1Del3PtCLM_apply, hderiv_add, hderiv_add, hderiv_add,
      map_add, map_add, map_add, hg1, hg2, hg3]; abel
  · rw [c1MmMinus3PtCLM_apply, hderiv_add, hderiv_add, map_add, map_add, hg1, hg3,
      C1ClosureSpace.ofContDiff_deriv_apply, C1ClosureSpace.ofContDiff_deriv_apply,
      dualToGrad3Pt1_fderiv (hDiffRef _), dualToGrad3Pt3_fderiv (hDiffRef _)]
    have hw_eq : w = -grad3Pt1 Lref (pr7Pt1 sb) - grad3Pt3 Lref (pr7Pt3 sb) - pb := by
      rw [← mmMinus3Pt_def]
    rw [hw_eq]; abel
  · rw [c1Ev3PtCLM_apply, C1ClosureSpace.ofContDiff_val_apply]
    have hexp : L (pr7Pt1 sb) = Lref (sb 0, sb 1, sb 2) + (⟪w, sb 0⟫_ℝ - ⟪w, sb 1⟫_ℝ +
        (cb - Lref (sb 0, sb 1, sb 2) + (⟪w, sb 1⟫_ℝ - ⟪w, sb 0⟫_ℝ))) := by
      simp [L, φG, c, pr7Pt1_def, inner_sub_right]
    rw [hexp]; ring

/-- **Gauge compatibility of four-point `(Mm⁻, ev)` normalisation (`ml_method.tex` Remark
`Normalisation`, lines 133–136)**. -/
theorem exists_c1GaugeEquiv_normalise4Pt_mmMinus {d : ℕ} {Ω₄ : Set (FourPtDomain d)}
    (hΩ₄ : IsOpen Ω₄) (hK₄ : IsCompact (closure Ω₄)) {Lref : FourPtDomain d → ℝ}
    (hLref : ContDiff ℝ 1 Lref) (sb : NinePtStencil d)
    (hb1 : pr9Pt1 sb ∈ closure Ω₄) (hb3 : pr9Pt3 sb ∈ closure Ω₄) (pb : FieldVec d) (cb : ℝ) :
    let LrefC1 := C1ClosureSpace.ofContDiff hΩ₄ hK₄ Lref hLref
    ∃ (L : FourPtDomain d → ℝ) (hL : ContDiff ℝ 1 L),
      let LC1 := C1ClosureSpace.ofContDiff hΩ₄ hK₄ L hL
      IsGaugeEquiv4Pt L Lref ∧
        (∀ (s : NinePtStencil d) (hs1 : pr9Pt1 s ∈ closure Ω₄) (hs2 : pr9Pt2 s ∈ closure Ω₄)
          (hs3 : pr9Pt3 s ∈ closure Ω₄) (hs4 : pr9Pt4 s ∈ closure Ω₄),
          c1Del4PtCLM s hs1 hs2 hs3 hs4 LC1 = c1Del4PtCLM s hs1 hs2 hs3 hs4 LrefC1) ∧
        c1MmMinus4PtCLM sb hb1 hb3 LC1 = pb ∧ c1Ev4PtCLM sb hb1 LC1 = cb := by
  intro LrefC1; have hDiffRef : Differentiable ℝ Lref := hLref.differentiable one_ne_zero
  let w : FieldVec d := mmMinus4Pt Lref sb - pb
  let c : ℝ := cb - Lref (pr9Pt1 sb) + ⟪w, sb 1 - sb 0⟫_ℝ
  let φG : StrongDual ℝ (FourPtDomain d) :=
    (toDual ℝ (FieldVec d) w).comp (ContinuousLinearMap.fst ℝ (FieldVec d) (ThreePtDomain d)) -
      (toDual ℝ (FieldVec d) w).comp ((ContinuousLinearMap.fst ℝ (FieldVec d) (TwoPtDomain d)).comp
        (ContinuousLinearMap.snd ℝ (FieldVec d) (ThreePtDomain d)))
  let L : FourPtDomain d → ℝ := fun p ↦ Lref p + (φG p + c)
  have hL_cd : ContDiff ℝ 1 L := hLref.add (φG.contDiff.add contDiff_const)
  have hL_eq : L = fun p ↦ 1 * Lref p + discreteDiv4Pt (fun x ↦ ⟪w, x⟫_ℝ)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) p + c := by
    ext p; simp [L, φG, discreteDiv4Pt_def]; ring
  have hGauge : IsGaugeEquiv4Pt L Lref := hL_eq ▸ isGaugeEquiv4Pt_scale_add_div_add_const
    hDiffRef one_ne_zero c (toDual ℝ (FieldVec d) w).differentiable (differentiable_const 0)
    (differentiable_const 0) (differentiable_const 0) (differentiable_const 0)
    (differentiable_const 0)
  have hg1 : dualToGrad4Pt1 d φG = w := ext_inner_right ℝ fun v ↦ by
    rw [inner_dualToGrad4Pt1]; simp [φG]
  have hg2 : dualToGrad4Pt2 d φG = -w := ext_inner_right ℝ fun v ↦ by
    rw [inner_dualToGrad4Pt2, inner_neg_left]; simp [φG]
  have hg3 : dualToGrad4Pt3 d φG = 0 := ext_inner_right ℝ fun v ↦ by
    rw [inner_dualToGrad4Pt3]; simp [φG]
  have hg4 : dualToGrad4Pt4 d φG = 0 := ext_inner_right ℝ fun v ↦ by
    rw [inner_dualToGrad4Pt4]; simp [φG]
  have hderiv_add (x : closure Ω₄) :
      (C1ClosureSpace.ofContDiff hΩ₄ hK₄ L hL_cd).deriv x = LrefC1.deriv x + φG := by
    rw [C1ClosureSpace.ofContDiff_deriv_apply, C1ClosureSpace.ofContDiff_deriv_apply]
    have hdG : HasFDerivAt (fun p ↦ φG p + c) (φG + 0) x.1 :=
      φG.hasFDerivAt.add (hasFDerivAt_const c x.1)
    rw [add_zero] at hdG; exact (((hDiffRef x.1).hasFDerivAt).add hdG).fderiv
  refine ⟨L, hL_cd, hGauge, fun s hs1 hs2 hs3 hs4 ↦ ?_, ?_, ?_⟩
  · rw [c1Del4PtCLM_apply, c1Del4PtCLM_apply, hderiv_add, hderiv_add, hderiv_add, hderiv_add,
      map_add, map_add, map_add, map_add, hg1, hg2, hg3, hg4]; abel
  · rw [c1MmMinus4PtCLM_apply, hderiv_add, hderiv_add, map_add, map_add, hg1, hg3,
      C1ClosureSpace.ofContDiff_deriv_apply, C1ClosureSpace.ofContDiff_deriv_apply,
      dualToGrad4Pt1_fderiv (hDiffRef _), dualToGrad4Pt3_fderiv (hDiffRef _)]
    have hw_eq : w = -grad4Pt1 Lref (pr9Pt1 sb) - grad4Pt3 Lref (pr9Pt3 sb) - pb := by
      rw [← mmMinus4Pt_def]
    rw [hw_eq]; abel
  · rw [c1Ev4PtCLM_apply, C1ClosureSpace.ofContDiff_val_apply]
    have hexp : L (pr9Pt1 sb) = Lref (sb 0, sb 1, sb 2, sb 3) + (⟪w, sb 0⟫_ℝ - ⟪w, sb 1⟫_ℝ +
        (cb - Lref (sb 0, sb 1, sb 2, sb 3) + (⟪w, sb 1⟫_ℝ - ⟪w, sb 0⟫_ℝ))) := by
      simp [L, φG, c, pr9Pt1_def, inner_sub_right]
    rw [hexp]; ring

end GaugeNormalisationCompatibility

section ConcreteQuadraticRKHSWitness
/-- Four-dimensional feature space `ℝ⁴` for the quadratic discrete-wave RKHS on
`Ω = Metric.ball 0 2 ⊆ ThreePtDomain 1`: features `(1, u⁺ - u, ½(u⁺ - u)², ½(u₊ - u)²)`. -/
abbrev QuadFeature3Pt : Type := EuclideanSpace ℝ (Fin 4)
/-- Open bounded domain `Ω = Metric.ball 0 2 ⊆ ThreePtDomain 1` for the `d = 1` witness. -/
abbrev quadBall3Pt : Set (ThreePtDomain 1) := Metric.ball 0 2
/-- Feature map `φ(u, u⁺, u₊) = (1, u⁺ - u, ½(u⁺ - u)², ½(u₊ - u)²) ∈ ℝ⁴` on `ThreePtDomain 1`. -/
def quadFeatureMap (p : ThreePtDomain 1) : QuadFeature3Pt :=
  WithLp.toLp 2 ![1, p.2.1 0 - p.1 0,
    (1 / 2 : ℝ) * (p.2.1 0 - p.1 0) ^ 2, (1 / 2 : ℝ) * (p.2.2 0 - p.1 0) ^ 2]
theorem quadFeatureMap_def (p : ThreePtDomain 1) :
    quadFeatureMap p = WithLp.toLp 2 ![1, p.2.1 0 - p.1 0,
      (1 / 2 : ℝ) * (p.2.1 0 - p.1 0) ^ 2, (1 / 2 : ℝ) * (p.2.2 0 - p.1 0) ^ 2] := by rfl
/-- Positive-semidefinite quadratic kernel `K(x, y) = ⟪quadFeatureMap x, quadFeatureMap y⟫_ℝ`. -/
def quadKernel3Pt (x y : quadBall3Pt) : ℝ := ⟪quadFeatureMap x.1, quadFeatureMap y.1⟫_ℝ
theorem quadKernel3Pt_def (x y : quadBall3Pt) :
    quadKernel3Pt x y = ⟪quadFeatureMap x.1, quadFeatureMap y.1⟫_ℝ := by rfl
/-- `quadKernel3Pt` is positive semidefinite on `quadBall3Pt`. -/
theorem posSemidef_quadKernel3Pt : Matrix.PosSemidef quadKernel3Pt :=
  TauCeti.posSemidef_of_inner_eq fun _ _ ↦ rfl
/-- Concrete real Hilbert space `QuadRKHS3Pt` of quadratic three-point Lagrangians on
`quadBall3Pt`, equipped with its canonical `[RKHS ℝ QuadRKHS3Pt quadBall3Pt ℝ]` structure. -/
abbrev QuadRKHS3Pt : Type := QuadFeature3Pt
/-- Continuous linear function evaluation `QuadRKHS3Pt →L[ℝ] (quadBall3Pt → ℝ)`. -/
def quadRKHSCoeCLM : QuadRKHS3Pt →L[ℝ] quadBall3Pt → ℝ :=
  ContinuousLinearMap.pi fun x : quadBall3Pt ↦ (toDual ℝ QuadFeature3Pt (quadFeatureMap x.1))
private lemma quadFeatureMap_span_top :
    Submodule.span ℝ (Set.range fun x : quadBall3Pt ↦ quadFeatureMap x.1) = ⊤ := by
  rw [eq_top_iff]; intro w _
  let mkPt (a b c : ℝ) : ThreePtDomain 1 :=
    (WithLp.toLp 2 ![a], WithLp.toLp 2 ![b], WithLp.toLp 2 ![c])
  have hmem_ball {a b c : ℝ} (ha : |a| < 2) (hb : |b| < 2) (hc : |c| < 2) :
      mkPt a b c ∈ quadBall3Pt := by
    rw [Metric.mem_ball, dist_zero_right]
    have hn (t : ℝ) : ‖(WithLp.toLp 2 ![t] : FieldVec 1)‖ = |t| := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]; simp [Real.sqrt_sq_eq_abs]
    simp only [mkPt, Prod.norm_def, hn, max_lt_iff]; exact ⟨ha, hb, hc⟩
  let x0 : quadBall3Pt := ⟨mkPt 0 0 0, hmem_ball (by norm_num) (by norm_num) (by norm_num)⟩
  let x1 : quadBall3Pt := ⟨mkPt 0 1 0, hmem_ball (by norm_num) (by norm_num) (by norm_num)⟩
  let x2 : quadBall3Pt := ⟨mkPt 0 (-1) 0, hmem_ball (by norm_num) (by norm_num) (by norm_num)⟩
  let x3 : quadBall3Pt := ⟨mkPt 0 0 1, hmem_ball (by norm_num) (by norm_num) (by norm_num)⟩
  have hmem (x : quadBall3Pt) : quadFeatureMap x.1 ∈
      Submodule.span ℝ (Set.range fun y : quadBall3Pt ↦ quadFeatureMap y.1) :=
    Submodule.subset_span ⟨x, rfl⟩
  have hw_eq : w = w 0 • quadFeatureMap x0.1 +
      ((1 / 2 : ℝ) * w 1 + w 2) • (quadFeatureMap x1.1 - quadFeatureMap x0.1) +
      (-(1 / 2 : ℝ) * w 1 + w 2) • (quadFeatureMap x2.1 - quadFeatureMap x0.1) +
      (2 * w 3) • (quadFeatureMap x3.1 - quadFeatureMap x0.1) := by
    ext i; fin_cases i <;> simp [quadFeatureMap_def, x0, x1, x2, x3, mkPt] <;> ring
  rw [hw_eq]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (hmem x0))
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem x1) (hmem x0))))
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem x2) (hmem x0))))
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem x3) (hmem x0)))
/-- Genuine scalar RKHS instance `[RKHS ℝ QuadRKHS3Pt quadBall3Pt ℝ]` with kernel `quadKernel3Pt`.
-/
instance instRKHSQuadRKHS3Pt : RKHS ℝ QuadRKHS3Pt quadBall3Pt ℝ where
  coeCLM := quadRKHSCoeCLM
  coeCLM_injective := fun w₁ w₂ h ↦ by
    have horth : w₁ - w₂ ∈ (Submodule.span ℝ
        (Set.range fun x : quadBall3Pt ↦ quadFeatureMap x.1))ᗮ := by
      rw [Submodule.mem_orthogonal]
      refine fun v hv ↦ Submodule.span_induction (fun u hu ↦ ?_) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun c _ _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hv
      rcases hu with ⟨x, rfl⟩
      have hx : ⟪quadFeatureMap x.1, w₁⟫_ℝ = ⟪quadFeatureMap x.1, w₂⟫_ℝ := congrFun h x
      rw [inner_sub_right, hx, sub_self]
    rw [quadFeatureMap_span_top, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
    exact sub_eq_zero.mp horth
/-- Reproducing kernel of `QuadRKHS3Pt` equals `quadKernel3Pt`. -/
theorem kernel_quadRKHS3Pt_eq (x y : quadBall3Pt) :
    RKHS.kernel QuadRKHS3Pt x y 1 = quadKernel3Pt x y := by
  have hk (z : quadBall3Pt) : RKHS.scalarKer QuadRKHS3Pt z = quadFeatureMap z.1 :=
    ext_inner_right ℝ fun w ↦ by rw [RKHS.inner_scalarKer_left]; rfl
  rw [← inner_scalarKer_scalarKer, hk x, hk y, quadKernel3Pt_def]

/-- Each basis polynomial `p ↦ quadFeatureMap p i` is globally `C^1`. -/
theorem contDiff_quadBasis (i : Fin 4) :
    ContDiff ℝ 1 (fun p : ThreePtDomain 1 ↦ quadFeatureMap p i) := by
  let pr0 : StrongDual ℝ (FieldVec 1) := EuclideanSpace.proj (0 : Fin 1)
  have hc1 : ContDiff ℝ 1 (fun p : ThreePtDomain 1 ↦ p.1 0) := pr0.contDiff.comp contDiff_fst
  have hc2 : ContDiff ℝ 1 (fun p : ThreePtDomain 1 ↦ p.2.1 0) :=
    pr0.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have hc3 : ContDiff ℝ 1 (fun p : ThreePtDomain 1 ↦ p.2.2 0) :=
    pr0.contDiff.comp (contDiff_snd.comp contDiff_snd)
  fin_cases i
  · exact contDiff_const
  · exact hc2.sub hc1
  · exact contDiff_const.mul ((hc2.sub hc1).pow 2)
  · exact contDiff_const.mul ((hc3.sub hc1).pow 2)
/-- Each basis polynomial `p ↦ quadFeatureMap p i` in `C1ClosureSpace quadBall3Pt`. -/
def quadBasisC1 (i : Fin 4) : C1ClosureSpace quadBall3Pt :=
  C1ClosureSpace.ofContDiff isOpen_ball
    ((isCompact_closedBall (0 : ThreePtDomain 1) 2).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall)
    (fun p ↦ quadFeatureMap p i) (contDiff_quadBasis i)
theorem quadBasisC1_def (i : Fin 4) : quadBasisC1 i =
    C1ClosureSpace.ofContDiff isOpen_ball
      ((isCompact_closedBall (0 : ThreePtDomain 1) 2).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall)
      (fun p ↦ quadFeatureMap p i) (contDiff_quadBasis i) := by rfl
/-- Continuous linear embedding `ι : QuadRKHS3Pt →L[ℝ] C1ClosureSpace quadBall3Pt`. -/
def quadRKHSToC1CLM : QuadRKHS3Pt →L[ℝ] C1ClosureSpace quadBall3Pt :=
  ∑ i : Fin 4, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (quadBasisC1 i)
theorem quadRKHSToC1CLM_def :
    quadRKHSToC1CLM = ∑ i : Fin 4, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (quadBasisC1 i) := by
  rfl
/-- Compatibility between RKHS evaluation on `quadBall3Pt` and `quadRKHSToC1CLM`. -/
theorem quadRKHSToC1CLM_val_eq (w : QuadRKHS3Pt) (x : quadBall3Pt) :
    (w : quadBall3Pt → ℝ) x = (quadRKHSToC1CLM w).val ⟨x.1, subset_closure x.2⟩ := by
  rw [← C1ClosureSpace.evalValCLM_apply, quadRKHSToC1CLM_def, sum_apply, map_sum]
  change ⟪quadFeatureMap x.1, w⟫_ℝ = _
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, map_smul, C1ClosureSpace.evalValCLM_apply,
    quadBasisC1_def, C1ClosureSpace.ofContDiff_val_apply, smul_eq_mul, real_inner_eq_re_inner,
    RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
  simp only [EuclideanSpace.coe_proj]
private lemma quadBasisC1_deriv_eval (i : Fin 4) (a b c : ℝ)
    (hx : (WithLp.toLp 2 ![a], WithLp.toLp 2 ![b], WithLp.toLp 2 ![c]) ∈ closure quadBall3Pt)
    (da db dc : ℝ) :
    (quadBasisC1 i).deriv ⟨(WithLp.toLp 2 ![a], WithLp.toLp 2 ![b], WithLp.toLp 2 ![c]), hx⟩
      (WithLp.toLp 2 ![da], WithLp.toLp 2 ![db], WithLp.toLp 2 ![dc]) =
      ![0, db - da, (b - a) * (db - da), (c - a) * (dc - da)] i := by
  let v1 (t : ℝ) : FieldVec 1 := WithLp.toLp 2 ![t]
  let pr0 : StrongDual ℝ (FieldVec 1) := EuclideanSpace.proj (0 : Fin 1)
  let φ21 : StrongDual ℝ (ThreePtDomain 1) :=
    pr0.comp ((ContinuousLinearMap.fst ℝ (FieldVec 1) (FieldVec 1)).comp
      (ContinuousLinearMap.snd ℝ (FieldVec 1) (TwoPtDomain 1))) -
    pr0.comp (ContinuousLinearMap.fst ℝ (FieldVec 1) (TwoPtDomain 1))
  let φ31 : StrongDual ℝ (ThreePtDomain 1) :=
    pr0.comp ((ContinuousLinearMap.snd ℝ (FieldVec 1) (FieldVec 1)).comp
      (ContinuousLinearMap.snd ℝ (FieldVec 1) (TwoPtDomain 1))) -
    pr0.comp (ContinuousLinearMap.fst ℝ (FieldVec 1) (TwoPtDomain 1))
  rw [quadBasisC1_def, C1ClosureSpace.ofContDiff_deriv_apply]
  dsimp only; fin_cases i
  · have heq : (fun p : ThreePtDomain 1 ↦ quadFeatureMap p ⟨0, by omega⟩) = fun _ ↦ 1 :=
      funext fun p ↦ by simp [quadFeatureMap_def]
    rw [heq, (hasFDerivAt_const (1 : ℝ) (v1 a, v1 b, v1 c)).fderiv]; rfl
  · have heq : (fun p : ThreePtDomain 1 ↦ quadFeatureMap p ⟨1, by omega⟩) = ⇑φ21 :=
      funext fun p ↦ by simp [quadFeatureMap_def, φ21, pr0]
    rw [heq, φ21.hasFDerivAt.fderiv]; simp [φ21, pr0]
  · have heq : (fun p : ThreePtDomain 1 ↦ quadFeatureMap p ⟨2, by omega⟩) =
        fun p ↦ (1 / 2 : ℝ) * (φ21 p * φ21 p) :=
      funext fun p ↦ by simp [quadFeatureMap_def, φ21, pr0, sq]
    rw [heq, ((φ21.hasFDerivAt.fun_mul φ21.hasFDerivAt).const_mul (1 / 2 : ℝ)).fderiv]
    have hv : ((1 / 2 : ℝ) • (φ21 (v1 a, v1 b, v1 c) • φ21 + φ21 (v1 a, v1 b, v1 c) • φ21))
        (v1 da, v1 db, v1 dc) = 2⁻¹ * ((b - a) * (db - da)) + 2⁻¹ * ((b - a) * (db - da)) := by
      simp [φ21, pr0, v1]
    rw [hv]; change _ = (b - a) * (db - da); ring
  · have heq : (fun p : ThreePtDomain 1 ↦ quadFeatureMap p ⟨3, by omega⟩) =
        fun p ↦ (1 / 2 : ℝ) * (φ31 p * φ31 p) :=
      funext fun p ↦ by simp [quadFeatureMap_def, φ31, pr0, sq]
    rw [heq, ((φ31.hasFDerivAt.fun_mul φ31.hasFDerivAt).const_mul (1 / 2 : ℝ)).fderiv]
    have hv : ((1 / 2 : ℝ) • (φ31 (v1 a, v1 b, v1 c) • φ31 + φ31 (v1 a, v1 b, v1 c) • φ31))
        (v1 da, v1 db, v1 dc) = 2⁻¹ * ((c - a) * (dc - da)) + 2⁻¹ * ((c - a) * (dc - da)) := by
      simp [φ31, pr0, v1]
    rw [hv]; change _ = (c - a) * (dc - da); ring

/-- Concrete intended-domain non-vacuity witness on `QuadRKHS3Pt` over `quadBall3Pt ⊆
ThreePtDomain 1`: with observed seven-point wave stencil `s₁ = (0, 1, 1, 0, 0, 0, 0)` (`M = 1`) and
base stencil `s_b = (0, 1, 0, 0, 0, 0, 0)` (`p_b = 1, c_b = 1`), `obsFunctionals3Pt` is linearly
independent, `thetaMatrix3Pt` is positive definite (`det Θ > 0`), and `learnedLagrangian3Pt`
recovers a nontrivial discrete Lagrangian satisfying `DEL = 0`, `Mm⁻ = p_b`, and `ev = c_b`. -/
theorem quadRKHS3Pt_joint_witness :
    ∃ (D : StencilFamily3Pt quadBall3Pt 1),
      let pb : FieldVec 1 := WithLp.toLp 2 ![1]
      let cb : ℝ := 1
      let Φ := obsFunctionals3Pt quadRKHSToC1CLM D
      let Lstar := learnedLagrangian3Pt quadRKHSToC1CLM D pb cb
      LinearIndependent ℝ Φ ∧
        (thetaMatrix3Pt quadRKHSToC1CLM D).PosDef ∧
        0 < (thetaMatrix3Pt quadRKHSToC1CLM D).det ∧
        Lstar ≠ 0 ∧ (Lstar 1 ≠ 0 ∨ Lstar 2 ≠ 0) ∧
        (∀ k : Fin 1, c1Del3PtCLM (D.stencils k) (D.hs1 k) (D.hs2 k) (D.hs3 k)
          (quadRKHSToC1CLM Lstar) = 0) ∧
        c1MmMinus3PtCLM D.sb D.hb1 D.hb3 (quadRKHSToC1CLM Lstar) = pb ∧
        c1Ev3PtCLM D.sb D.hb1 (quadRKHSToC1CLM Lstar) = cb := by
  let v1 (t : ℝ) : FieldVec 1 := WithLp.toLp 2 ![t]
  have hv_norm (t : ℝ) : ‖v1 t‖ = |t| := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]; simp [v1, Real.sqrt_sq_eq_abs]
  have hcl_mem {a b c : ℝ} (ha : |a| < 2) (hb : |b| < 2) (hc : |c| < 2) :
      (v1 a, v1 b, v1 c) ∈ closure quadBall3Pt := subset_closure <| by
    rw [Metric.mem_ball, dist_zero_right]
    simp only [Prod.norm_def, hv_norm, max_lt_iff]; exact ⟨ha, hb, hc⟩
  let s1 : SevenPtStencil 1 := ![v1 0, v1 1, v1 1, v1 0, v1 0, v1 0, v1 0]
  let sb : SevenPtStencil 1 := ![v1 0, v1 1, v1 0, v1 0, v1 0, v1 0, v1 0]
  have h0 : |(0 : ℝ)| < 2 := by norm_num
  have h1 : |(1 : ℝ)| < 2 := by norm_num
  let D : StencilFamily3Pt quadBall3Pt 1 :=
    { stencils := fun _ ↦ s1
      hs1 := fun _ ↦ by simpa [pr7Pt1_def, s1] using hcl_mem h0 h1 h1
      hs2 := fun _ ↦ by simpa [pr7Pt2_def, s1] using hcl_mem h0 h0 h0
      hs3 := fun _ ↦ by simpa [pr7Pt3_def, s1] using hcl_mem h0 h0 h0
      sb := sb
      hb1 := by simpa [pr7Pt1_def, sb] using hcl_mem h0 h1 h0
      hb3 := by simpa [pr7Pt3_def, sb] using hcl_mem h0 h0 h0 }
  refine ⟨D, ?_⟩
  intro pb cb Φ Lstar
  have hdual1 (φ : StrongDual ℝ (ThreePtDomain 1)) : dualToGrad3Pt1 1 φ 0 = φ (v1 1, 0, 0) := by
    simpa [v1, PiLp.inner_apply] using inner_dualToGrad3Pt1 φ (v1 1)
  have hdual2 (φ : StrongDual ℝ (ThreePtDomain 1)) : dualToGrad3Pt2 1 φ 0 = φ (0, v1 1, 0) := by
    simpa [v1, PiLp.inner_apply] using inner_dualToGrad3Pt2 φ (v1 1)
  have hdual3 (φ : StrongDual ℝ (ThreePtDomain 1)) : dualToGrad3Pt3 1 φ 0 = φ (0, 0, v1 1) := by
    simpa [v1, PiLp.inner_apply] using inner_dualToGrad3Pt3 φ (v1 1)
  have hv0 : (0 : FieldVec 1) = v1 0 := by ext j; fin_cases j; simp [v1]
  have h_del_eval (w : QuadRKHS3Pt) :
      obsDel3Pt quadRKHSToC1CLM s1 (D.hs1 0) (D.hs2 0) (D.hs3 0) 0 w = -w 2 - w 3 := by
    rw [obsDel3Pt_apply, quadRKHSToC1CLM_def, sum_apply, map_sum, Fin.sum_univ_four]
    simp only [ContinuousLinearMap.smulRight_apply, map_smul, PiLp.add_apply, PiLp.smul_apply,
      EuclideanSpace.coe_proj, smul_eq_mul, c1Del3PtCLM_apply, hdual1, hdual2, hdual3, pr7Pt1_def,
      pr7Pt2_def, pr7Pt3_def, s1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hv0,
      v1, quadBasisC1_deriv_eval]; ring
  have h_mm_eval (w : QuadRKHS3Pt) :
      obsMmMinus3Pt quadRKHSToC1CLM sb D.hb1 D.hb3 0 w = w 1 + w 2 := by
    rw [obsMmMinus3Pt_apply, quadRKHSToC1CLM_def, sum_apply, map_sum, Fin.sum_univ_four]
    simp only [ContinuousLinearMap.smulRight_apply, map_smul, PiLp.add_apply, PiLp.sub_apply,
      PiLp.neg_apply, PiLp.smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, c1MmMinus3PtCLM_apply,
      hdual1, hdual3, pr7Pt1_def, pr7Pt3_def, sb, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hv0, v1, quadBasisC1_deriv_eval]; ring
  have h_ev_eval (w : QuadRKHS3Pt) :
      obsEv3Pt quadRKHSToC1CLM sb D.hb1 w = w 0 + w 1 + (1 / 2 : ℝ) * w 2 := by
    rw [obsEv3Pt_apply, quadRKHSToC1CLM_def, sum_apply, map_sum, Fin.sum_univ_four]
    simp only [ContinuousLinearMap.smulRight_apply, map_smul, EuclideanSpace.coe_proj, smul_eq_mul,
      c1Ev3PtCLM_apply, quadBasisC1_def, C1ClosureSpace.ofContDiff_val_apply, pr7Pt1_def, sb,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, quadFeatureMap_def, v1]
    simp; ring
  have hLI : LinearIndependent ℝ Φ := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    let idxDel := obsIndexEquiv 1 1 (Sum.inl (0, 0))
    let idxMm := obsIndexEquiv 1 1 (Sum.inr (Sum.inl 0))
    let idxEv := obsIndexEquiv 1 1 (Sum.inr (Sum.inr ()))
    have hsum (w : QuadRKHS3Pt) :
        g idxDel * (-w 2 - w 3) + g idxMm * (w 1 + w 2) +
          g idxEv * (w 0 + w 1 + (1 / 2 : ℝ) * w 2) = 0 := by
      have hw : ∑ idx : Fin 3, g idx * Φ idx w = 0 := by
        simpa [sum_apply, smul_apply, smul_eq_mul] using DFunLike.congr_fun hg w
      rw [← (obsIndexEquiv 1 1).sum_comp] at hw
      have hsum_obs : (∑ s : ObsIndex 1 1, g (obsIndexEquiv 1 1 s) * Φ (obsIndexEquiv 1 1 s) w) =
          g idxDel * Φ idxDel w + g idxMm * Φ idxMm w + g idxEv * Φ idxEv w := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp only [Fintype.sum_unique]
        have hd0 : (default : Fin 1) = 0 := rfl
        have hu0 : (default : Unit) = () := rfl
        rw [hd0, hu0]; ring
      rw [hsum_obs] at hw
      have hd_eq : Φ idxDel w = -w 2 - w 3 := by
        dsimp only [Φ, idxDel]; rw [obsFunctionals3Pt_del]; exact h_del_eval w
      have hm_eq : Φ idxMm w = w 1 + w 2 := by
        dsimp only [Φ, idxMm]; rw [obsFunctionals3Pt_mmMinus]; exact h_mm_eval w
      have he_eq : Φ idxEv w = w 0 + w 1 + (1 / 2 : ℝ) * w 2 := by
        dsimp only [Φ, idxEv]; rw [obsFunctionals3Pt_ev]; exact h_ev_eval w
      rwa [hd_eq, hm_eq, he_eq] at hw
    have h_ev0 : g idxEv = 0 := by simpa using hsum (WithLp.toLp 2 ![1, 0, 0, 0])
    have h_mm0 : g idxMm = 0 := by simpa [h_ev0] using hsum (WithLp.toLp 2 ![0, 1, 0, 0])
    have h_del0 : g idxDel = 0 := by simpa [h_ev0, h_mm0] using hsum (WithLp.toLp 2 ![0, 0, 0, -1])
    intro i; obtain ⟨s, rfl⟩ := (obsIndexEquiv 1 1).surjective i
    rcases s with ⟨k, r⟩ | (r | ⟨⟩)
    · fin_cases k; fin_cases r; exact h_del0
    · fin_cases r; exact h_mm0
    · exact h_ev0
  have hPosDef : (thetaMatrix3Pt quadRKHSToC1CLM D).PosDef := by
    rw [thetaMatrix3Pt_def]; exact posDef_gramMatrix_of_linearIndependent hLI
  obtain ⟨hdel_sat, hmm_sat, hev_sat⟩ :=
    learnedLagrangian3Pt_satisfies_constraints quadRKHSToC1CLM D pb cb hLI
  have h_mm_star : Lstar 1 + Lstar 2 = 1 := by
    have hm := congrArg (fun u : FieldVec 1 ↦ u 0) hmm_sat
    rw [← obsMmMinus3Pt_apply, h_mm_eval] at hm; simpa [pb] using hm
  have h_nontriv : Lstar 1 ≠ 0 ∨ Lstar 2 ≠ 0 := by
    by_contra hboth; push Not at hboth; linarith [hboth.1, hboth.2, h_mm_star]
  have h_ne0 : Lstar ≠ 0 := by intro h0; rw [h0] at h_mm_star; simp at h_mm_star
  exact ⟨hLI, hPosDef, hPosDef.det_pos, h_ne0, h_nontriv, hdel_sat, hmm_sat, hev_sat⟩

end ConcreteQuadraticRKHSWitness

end Papers.arxiv_2407_07642
end
