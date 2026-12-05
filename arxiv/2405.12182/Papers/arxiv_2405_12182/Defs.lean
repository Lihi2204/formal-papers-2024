module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guglielmo Gattiglio, Lyudmila Grigoryeva,
   Massimiliano Tamborrino, "Nearest Neighbors GParareal: Improving Scalability of Gaussian
   Processes for Parallel-in-Time Solvers", arXiv:2405.12182, https://arxiv.org/abs/2405.12182,
   DOI: https://doi.org/10.1137/24m1663648. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.GaussianRBF
public import PaperLib.NumericalAnalysis.TimeIntegration.PararealRecurrence
public import PaperLib.Statistics.Nonparametric.NearestNeighbor
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for Nearest Neighbors GParareal

This module defines the shared mathematical objects, predictors, stopping criteria, Gaussian
process surrogates, nearest-neighbor smoothers, and runtime complexity functionals for
Nearest Neighbors GParareal (`arXiv:2405.12182`).

## Main declarations

* `Papers.arxiv_2405_12182.StateSpace`, `Papers.arxiv_2405_12182.infNorm`,
  `Papers.arxiv_2405_12182.unitHypercube`, `Papers.arxiv_2405_12182.coordRescale`,
  `Papers.arxiv_2405_12182.coordUnscale`: Euclidean state space $\mathbb{R}^d$, $\ell_\infty$
  stopping norm, and $[-1, 1]^d$ coordinate normalization.
* `Papers.arxiv_2405_12182.IsIVPSolutionOn`, `Papers.arxiv_2405_12182.solverDiscrepancy`,
  `Papers.arxiv_2405_12182.exactTraj`, `Papers.arxiv_2405_12182.coarseInitTraj`,
  `Papers.arxiv_2405_12182.pararealTraj`, `Papers.arxiv_2405_12182.predictorCorrectorStep`,
  `Papers.arxiv_2405_12182.predictorCorrectorSweep`,
  `Papers.arxiv_2405_12182.hasConvergedUpTo`,
  `Papers.arxiv_2405_12182.sliceError`: initial value problem trajectories, fine-minus-coarse
  discrepancy, Parareal and generic predictor-corrector sweeps, $\epsilon$-convergence criterion,
  and slicewise error $E_i^k$.
* `Papers.arxiv_2405_12182.GPHyperparams`, `Papers.arxiv_2405_12182.gpKernel`,
  `Papers.arxiv_2405_12182.gpCovMatrix`, `Papers.arxiv_2405_12182.gpCrossCovVec`,
  `Papers.arxiv_2405_12182.gpRegMatrix`, `Papers.arxiv_2405_12182.gpPosteriorMean`,
  `Papers.arxiv_2405_12182.gpPosteriorVar`, `Papers.arxiv_2405_12182.gpLogLikObjective`,
  `Papers.arxiv_2405_12182.gpVecPredict`, `Papers.arxiv_2405_12182.nngpVecPredict`,
  `Papers.arxiv_2405_12182.mnnCorrection`, `Papers.arxiv_2405_12182.uniformMnnCorrection`,
  `Papers.arxiv_2405_12182.DatasetIdx`, `Papers.arxiv_2405_12182.datasetInput`,
  `Papers.arxiv_2405_12182.datasetOutput`, `Papers.arxiv_2405_12182.SpaceTimeHyperparams`,
  `Papers.arxiv_2405_12182.spaceTimeKernel`: squared-exponential GP and $m$-nearest-neighbor GP
  emulators, weighted and uniform $m$-NN smoothers, accumulated trajectory datasets, and space-time
  compositional covariance kernels.
* `Papers.arxiv_2405_12182.serialRuntime`, `Papers.arxiv_2405_12182.cumulativeModelCost`,
  `Papers.arxiv_2405_12182.parallelRuntimeSum`,
  `Papers.arxiv_2405_12182.parallelRuntimeClosed`, `Papers.arxiv_2405_12182.parallelSpeedup`,
  `Papers.arxiv_2405_12182.idealSpeedup`, `Papers.arxiv_2405_12182.nngpSinglePredCost`,
  `Papers.arxiv_2405_12182.nngpIterModelCost`: serial and parallel wallclock runtime functionals,
  parallel speed-up, ideal speed-up bound, and per-iteration nnGParareal model costs.
* `Papers.arxiv_2405_12182.gpararealTraj`, `Papers.arxiv_2405_12182.mnnPararealTraj`,
  `Papers.arxiv_2405_12182.nngpTraj`: full multi-iteration GParareal, $m$-nearest-neighbor
  Parareal, and nnGParareal trajectories driven by accumulated discrepancy datasets.

## Source correspondence

`nngpara.tex` and `8_Appendix.tex`
(`arXiv:2405.12182`):
* `\label{ODE}`, `\label{sec:intro}` (`nngpara.tex:9-37`): `StateSpace`, `infNorm`,
  `IsIVPSolutionOn`.
* `\label{sec:para}`, `\label{eq:stop_crit}` (`nngpara.tex:39-63`):
  `exactTraj`, `coarseInitTraj`, `pararealTraj`, `hasConvergedUpTo`.
* `\label{sec:gpara}`, `\label{tab:fhat}` (`nngpara.tex:74-167`):
  `GPHyperparams`, `gpKernel`, `gpCovMatrix`, `gpCrossCovVec`, `gpRegMatrix`, `gpPosteriorMean`,
  `gpPosteriorVar`, `gpLogLikObjective`, `DatasetIdx`, `datasetInput`, `datasetOutput`,
  `gpVecPredict`, `nngpVecPredict`.
* `\label{Section4.1}`, `\label{sec:nngp_algo}` (`nngpara.tex:173-248`):
  `predictorCorrectorStep`, `predictorCorrectorSweep`, `mnnCorrection`, `uniformMnnCorrection`,
  `unitHypercube`, `coordRescale`, `coordUnscale`.
* `\label{sec:comp_complx}`, `\label{eq:speed}` (`nngpara.tex:272-325`):
  `serialRuntime`, `cumulativeModelCost`, `parallelRuntimeSum`, `parallelRuntimeClosed`,
  `parallelSpeedup`, `idealSpeedup`, `nngpSinglePredCost`, `nngpIterModelCost`.
* `\label{sec:error_analysis}` (`nngpara.tex:338-342`): `solverDiscrepancy`, `sliceError`.
* `\label{app:nngp_time}`, `\label{eq:kernel_time}` (`8_Appendix.tex:278-294`):
  `SpaceTimeHyperparams`, `spaceTimeKernel`.

## Formalization Notes

See `README.md#formalization-notes` for statement discrepancies in the Gaussian process
consistency and error-bound section when $\sigma_{\mathrm{reg}}^2 > 0$.
-/

public section

namespace Papers.arxiv_2405_12182

open Matrix Finset

/-! ### 1. Euclidean State Space, Infinity Norm, and Coordinate Normalization -/

/-- The $d$-dimensional real Euclidean state space $\mathbb{R}^d$ equipped with its standard
$\ell_2$ norm and inner product. -/
abbrev StateSpace (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The $\ell_\infty$ coordinate maximum norm $\|\boldsymbol{v}\|_\infty = \max_s |v_s|$ on
`StateSpace d` (evaluating to $0$ when $d = 0$). -/
def infNorm {d : ℕ} (v : StateSpace d) : ℝ := ‖WithLp.ofLp v‖

theorem infNorm_def {d : ℕ} (v : StateSpace d) : infNorm v = ‖WithLp.ofLp v‖ := by rfl

@[simp, grind =]
theorem infNorm_zero (d : ℕ) : infNorm (0 : StateSpace d) = 0 := by
  simp [infNorm]

@[simp, grind =]
theorem infNorm_neg {d : ℕ} (v : StateSpace d) : infNorm (-v) = infNorm v := by
  simp [infNorm]

theorem infNorm_sub_comm {d : ℕ} (u v : StateSpace d) : infNorm (u - v) = infNorm (v - u) := by
  rw [← infNorm_neg, neg_sub]

theorem infNorm_nonneg {d : ℕ} (v : StateSpace d) : 0 ≤ infNorm v :=
  norm_nonneg (WithLp.ofLp v)

theorem abs_apply_le_infNorm {d : ℕ} (v : StateSpace d) (s : Fin d) :
    |v s| ≤ infNorm v := by
  simpa [infNorm, Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp v) s

theorem infNorm_le_iff {d : ℕ} {v : StateSpace d} {r : ℝ} (hr : 0 ≤ r) :
    infNorm v ≤ r ↔ ∀ s : Fin d, |v s| ≤ r := by
  simpa [infNorm, Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (x := WithLp.ofLp v) hr)

theorem infNorm_lt_iff {d : ℕ} {v : StateSpace d} {ε : ℝ} (hε : 0 < ε) :
    infNorm v < ε ↔ ∀ s : Fin d, |v s| < ε := by
  simpa [infNorm, Real.norm_eq_abs] using (pi_norm_lt_iff (x := WithLp.ofLp v) hε)

/-- The normalized state hypercube $[-1, 1]^d \subseteq \mathbb{R}^d$. -/
def unitHypercube (d : ℕ) : Set (StateSpace d) :=
  {u | ∀ s : Fin d, u s ∈ Set.Icc (-1 : ℝ) 1}

theorem unitHypercube_def (d : ℕ) :
    unitHypercube d = {u | ∀ s : Fin d, u s ∈ Set.Icc (-1 : ℝ) 1} := by rfl

@[simp, grind =]
theorem mem_unitHypercube_iff {d : ℕ} {u : StateSpace d} :
    u ∈ unitHypercube d ↔ ∀ s : Fin d, u s ∈ Set.Icc (-1 : ℝ) 1 := by rfl

/-- Affine coordinatewise rescaling $(u_s - c_s) / r_s$ mapping $[c_s - r_s, c_s + r_s]$ onto
$[-1, 1]$. -/
noncomputable def coordRescale {d : ℕ} (center halfWidth : Fin d → ℝ)
    (u : StateSpace d) : StateSpace d :=
  WithLp.toLp 2 fun s ↦ (u s - center s) / halfWidth s

theorem coordRescale_def {d : ℕ} (center halfWidth : Fin d → ℝ) (u : StateSpace d) :
    coordRescale center halfWidth u =
      WithLp.toLp 2 fun s ↦ (u s - center s) / halfWidth s := by rfl

@[simp, grind =]
theorem coordRescale_apply {d : ℕ} (center halfWidth : Fin d → ℝ) (u : StateSpace d)
    (s : Fin d) :
    coordRescale center halfWidth u s = (u s - center s) / halfWidth s := by rfl

/-- Inverse affine coordinatewise unscaling $c_s + r_s v_s$ from $[-1, 1]^d$ back to physical
coordinates. -/
def coordUnscale {d : ℕ} (center halfWidth : Fin d → ℝ)
    (v : StateSpace d) : StateSpace d :=
  WithLp.toLp 2 fun s ↦ center s + halfWidth s * v s

theorem coordUnscale_def {d : ℕ} (center halfWidth : Fin d → ℝ) (v : StateSpace d) :
    coordUnscale center halfWidth v =
      WithLp.toLp 2 fun s ↦ center s + halfWidth s * v s := by rfl

@[simp, grind =]
theorem coordUnscale_apply {d : ℕ} (center halfWidth : Fin d → ℝ) (v : StateSpace d)
    (s : Fin d) :
    coordUnscale center halfWidth v s = center s + halfWidth s * v s := by rfl

/-! ### 2. IVP Solutions, Propagators, Predictor-Corrector Sweeps, and Stopping Criterion -/

/-- Classical solution predicate for the initial value problem $u'(t) = h(u(t), t)$ on
$[t_0, t_N]$ with initial value $u(t_0) = u_0$. -/
def IsIVPSolutionOn {d : ℕ} (h : StateSpace d → ℝ → StateSpace d) (t₀ tN : ℝ)
    (u₀ : StateSpace d) (u : ℝ → StateSpace d) : Prop :=
  u t₀ = u₀ ∧ ∀ t ∈ Set.Icc t₀ tN, HasDerivAt u (h (u t) t) t

theorem isIVPSolutionOn_def {d : ℕ} (h : StateSpace d → ℝ → StateSpace d) (t₀ tN : ℝ)
    (u₀ : StateSpace d) (u : ℝ → StateSpace d) :
    IsIVPSolutionOn h t₀ tN u₀ u =
      (u t₀ = u₀ ∧ ∀ t ∈ Set.Icc t₀ tN, HasDerivAt u (h (u t) t) t) := by rfl

@[simp, grind =]
theorem isIVPSolutionOn_iff {d : ℕ} {h : StateSpace d → ℝ → StateSpace d} {t₀ tN : ℝ}
    {u₀ : StateSpace d} {u : ℝ → StateSpace d} :
    IsIVPSolutionOn h t₀ tN u₀ u ↔
      u t₀ = u₀ ∧ ∀ t ∈ Set.Icc t₀ tN, HasDerivAt u (h (u t) t) t := by rfl

/-- Pointwise solver discrepancy $(\mathscr{F} - \mathscr{G})(u) = \mathscr{F}(u) - \mathscr{G}(u)$
between a fine propagator $\mathscr{F}$ and a coarse propagator $\mathscr{G}$. -/
def solverDiscrepancy {E : Type*} [Sub E] (F G : E → E) (u : E) : E :=
  F u - G u

theorem solverDiscrepancy_def {E : Type*} [Sub E] (F G : E → E) :
    solverDiscrepancy F G = fun u ↦ F u - G u := by rfl

@[simp, grind =]
theorem solverDiscrepancy_apply {E : Type*} [Sub E] (F G : E → E) (u : E) :
    solverDiscrepancy F G u = F u - G u := by rfl

/-- Exact sequential fine-propagator trajectory $U_i = \mathscr{F}^{\circ i}(u_0)$ starting from
$U_0 = u_0$. -/
def exactTraj {E : Type*} (F : E → E) (u₀ : E) : ℕ → E :=
  seqTraj (fun _ ↦ F) u₀

theorem exactTraj_def {E : Type*} (F : E → E) (u₀ : E) :
    exactTraj F u₀ = seqTraj (fun _ ↦ F) u₀ := by rfl

@[simp, grind =]
theorem exactTraj_zero {E : Type*} (F : E → E) (u₀ : E) :
    exactTraj F u₀ 0 = u₀ := by rfl

@[simp, grind =]
theorem exactTraj_succ {E : Type*} (F : E → E) (u₀ : E) (i : ℕ) :
    exactTraj F u₀ (i + 1) = F (exactTraj F u₀ i) := by rfl

/-- Initial iteration-$0$ sequential coarse-propagator trajectory
$U_i^0 = \mathscr{G}^{\circ i}(u_0)$. -/
def coarseInitTraj {E : Type*} (G : E → E) (u₀ : E) : ℕ → E :=
  seqTraj (fun _ ↦ G) u₀

theorem coarseInitTraj_def {E : Type*} (G : E → E) (u₀ : E) :
    coarseInitTraj G u₀ = seqTraj (fun _ ↦ G) u₀ := by rfl

@[simp, grind =]
theorem coarseInitTraj_zero {E : Type*} (G : E → E) (u₀ : E) :
    coarseInitTraj G u₀ 0 = u₀ := by rfl

@[simp, grind =]
theorem coarseInitTraj_succ {E : Type*} (G : E → E) (u₀ : E) (i : ℕ) :
    coarseInitTraj G u₀ (i + 1) = G (coarseInitTraj G u₀ i) := by rfl

/-- Classical autonomous Parareal trajectory $U_i^k$ initialized by `coarseInitTraj G u₀` and
updated via
$U_{i+1}^{k+1} = \mathscr{G}(U_i^{k+1}) + (\mathscr{F}(U_i^k) - \mathscr{G}(U_i^k))$. -/
def pararealTraj {E : Type*} [AddCommGroup E] (F G : E → E) (u₀ : E) : ℕ → ℕ → E :=
  pararealIter (fun _ ↦ G) (fun _ ↦ F) u₀ (coarseInitTraj G u₀)

theorem pararealTraj_def {E : Type*} [AddCommGroup E] (F G : E → E) (u₀ : E) :
    pararealTraj F G u₀ = pararealIter (fun _ ↦ G) (fun _ ↦ F) u₀ (coarseInitTraj G u₀) := by rfl

@[simp, grind =]
theorem pararealTraj_zero_iter {E : Type*} [AddCommGroup E] (F G : E → E) (u₀ : E) (i : ℕ) :
    pararealTraj F G u₀ 0 i = coarseInitTraj G u₀ i := by rfl

@[simp, grind =]
theorem pararealTraj_zero_slice {E : Type*} [AddCommGroup E] (F G : E → E) (u₀ : E) (k : ℕ) :
    pararealTraj F G u₀ k 0 = u₀ := by
  cases k with
  | zero => rfl
  | succ k => exact pararealIter_succ_zero _ _ _ _ k

@[simp, grind =]
theorem pararealTraj_succ_succ {E : Type*} [AddCommGroup E] (F G : E → E) (u₀ : E) (k i : ℕ) :
    pararealTraj F G u₀ (k + 1) (i + 1) =
      G (pararealTraj F G u₀ (k + 1) i) +
        solverDiscrepancy F G (pararealTraj F G u₀ k i) := by
  simp [pararealTraj, pararealIter_succ, pararealStep_succ]

/-- Generic single-slice predictor-corrector map $\mathscr{G}(u) + \widehat{f}(u)$. -/
def predictorCorrectorStep {E : Type*} [Add E] (G fHat : E → E) (u : E) : E :=
  G u + fHat u

theorem predictorCorrectorStep_def {E : Type*} [Add E] (G fHat : E → E) :
    predictorCorrectorStep G fHat = fun u ↦ G u + fHat u := by rfl

@[simp, grind =]
theorem predictorCorrectorStep_apply {E : Type*} [Add E] (G fHat : E → E) (u : E) :
    predictorCorrectorStep G fHat u = G u + fHat u := by rfl

/-- Sequential predictor-corrector rollout $U_0 = u_0$,
$U_{i+1} = \mathscr{G}(U_i) + \widehat{f}_i(U_i)$ driven by slice-indexed correction maps
$\widehat{f}_i : E \to E$. -/
def predictorCorrectorSweep {E : Type*} [Add E] (G : E → E) (fHat : ℕ → E → E) (u₀ : E) :
    ℕ → E :=
  seqTraj (fun i u ↦ predictorCorrectorStep G (fHat i) u) u₀

theorem predictorCorrectorSweep_def {E : Type*} [Add E] (G : E → E) (fHat : ℕ → E → E)
    (u₀ : E) :
    predictorCorrectorSweep G fHat u₀ =
      seqTraj (fun i u ↦ predictorCorrectorStep G (fHat i) u) u₀ := by rfl

@[simp, grind =]
theorem predictorCorrectorSweep_zero {E : Type*} [Add E] (G : E → E) (fHat : ℕ → E → E)
    (u₀ : E) :
    predictorCorrectorSweep G fHat u₀ 0 = u₀ := by rfl

@[simp, grind =]
theorem predictorCorrectorSweep_succ {E : Type*} [Add E] (G : E → E) (fHat : ℕ → E → E)
    (u₀ : E) (i : ℕ) :
    predictorCorrectorSweep G fHat u₀ (i + 1) =
      G (predictorCorrectorSweep G fHat u₀ i) +
        fHat i (predictorCorrectorSweep G fHat u₀ i) := by rfl

/-- Prefix $\epsilon$-convergence stopping predicate requiring
$\|U_i^k - U_i^{k-1}\|_\infty < \epsilon$ for all $i \le L$. -/
def hasConvergedUpTo {d : ℕ} (ε : ℝ) (L : ℕ) (uCurr uPrev : ℕ → StateSpace d) : Prop :=
  ∀ i ≤ L, infNorm (uCurr i - uPrev i) < ε

theorem hasConvergedUpTo_def {d : ℕ} (ε : ℝ) (L : ℕ) (uCurr uPrev : ℕ → StateSpace d) :
    hasConvergedUpTo ε L uCurr uPrev = (∀ i ≤ L, infNorm (uCurr i - uPrev i) < ε) := by rfl

@[simp, grind =]
theorem hasConvergedUpTo_iff {d : ℕ} {ε : ℝ} {L : ℕ} {uCurr uPrev : ℕ → StateSpace d} :
    hasConvergedUpTo ε L uCurr uPrev ↔ ∀ i ≤ L, infNorm (uCurr i - uPrev i) < ε := by rfl

/-- Slicewise norm error $E_i^k = \|U_i - U_i^k\|$ at outer iteration $k$ and time slice $i$. -/
def sliceError {E : Type*} [SeminormedAddCommGroup E] (uExact : ℕ → E)
    (uIter : ℕ → ℕ → E) (k i : ℕ) : ℝ :=
  ‖uExact i - uIter k i‖

theorem sliceError_def {E : Type*} [SeminormedAddCommGroup E] (uExact : ℕ → E)
    (uIter : ℕ → ℕ → E) (k i : ℕ) :
    sliceError uExact uIter k i = ‖uExact i - uIter k i‖ := by rfl

@[simp, grind =]
theorem sliceError_apply {E : Type*} [SeminormedAddCommGroup E] (uExact : ℕ → E)
    (uIter : ℕ → ℕ → E) (k i : ℕ) :
    sliceError uExact uIter k i = ‖uExact i - uIter k i‖ := by rfl

theorem sliceError_nonneg {E : Type*} [SeminormedAddCommGroup E] (uExact : ℕ → E)
    (uIter : ℕ → ℕ → E) (k i : ℕ) :
    0 ≤ sliceError uExact uIter k i :=
  norm_nonneg _

/-! ### 3. Gaussian Process, Nearest-Neighbor, and Space-Time Surrogate Predictors -/

/-- Scalar Gaussian process hyperparameter triple
$\boldsymbol{\theta} = (\sigma_{\mathrm{i}}^2, \sigma_{\mathrm{o}}^2, \sigma_{\mathrm{reg}}^2)$
comprising squared input length scale, output variance scale, and regularization nugget. -/
@[ext]
structure GPHyperparams where
  /-- Squared input length scale $\sigma_{\mathrm{i}}^2$. -/
  σInSq : ℝ
  /-- Output variance scale $\sigma_{\mathrm{o}}^2$. -/
  σOutSq : ℝ
  /-- Regularization nugget (jitter) $\sigma_{\mathrm{reg}}^2$. -/
  σRegSq : ℝ

/-- Squared-exponential covariance kernel
$\mathcal{K}_{\mathrm{GP}}(u, v) =
\sigma_{\mathrm{o}}^2 \exp(-\|u - v\|^2 / \sigma_{\mathrm{i}}^2)$
associated to hyperparameters $\boldsymbol{\theta}$. -/
noncomputable def gpKernel {E : Type*} [SeminormedAddCommGroup E] (θ : GPHyperparams)
    (u v : E) : ℝ :=
  RadialBasis.sqExpKernel θ.σOutSq θ.σInSq u v

theorem gpKernel_def {E : Type*} [SeminormedAddCommGroup E] (θ : GPHyperparams) (u v : E) :
    gpKernel θ u v = RadialBasis.sqExpKernel θ.σOutSq θ.σInSq u v := by rfl

@[simp, grind =]
theorem gpKernel_self {E : Type*} [SeminormedAddCommGroup E] (θ : GPHyperparams) (u : E) :
    gpKernel θ u u = θ.σOutSq := by
  simp [gpKernel]

theorem gpKernel_symm {E : Type*} [SeminormedAddCommGroup E] (θ : GPHyperparams) (u v : E) :
    gpKernel θ u v = gpKernel θ v u :=
  RadialBasis.sqExpKernel_symm θ.σOutSq θ.σInSq u v

/-- Sample covariance matrix
$\mathcal{K}(U, U) = [\mathcal{K}_{\mathrm{GP}}(x_i, x_j)]_{i, j \in J}$
for an indexed family of inputs $x : J \to E$. -/
noncomputable def gpCovMatrix {E J : Type*} [SeminormedAddCommGroup E] (θ : GPHyperparams)
    (x : J → E) : Matrix J J ℝ :=
  Matrix.of fun i j ↦ gpKernel θ (x i) (x j)

theorem gpCovMatrix_def {E J : Type*} [SeminormedAddCommGroup E] (θ : GPHyperparams)
    (x : J → E) :
    gpCovMatrix θ x = Matrix.of fun i j ↦ gpKernel θ (x i) (x j) := by rfl

@[simp, grind =]
theorem gpCovMatrix_apply {E J : Type*} [SeminormedAddCommGroup E] (θ : GPHyperparams)
    (x : J → E) (i j : J) :
    gpCovMatrix θ x i j = gpKernel θ (x i) (x j) := by rfl

/-- Cross-covariance vector $\mathcal{K}(U, u') = (\mathcal{K}_{\mathrm{GP}}(x_j, u'))_{j \in J}$
between training inputs $x : J \to E$ and test input $u' \in E$. -/
noncomputable def gpCrossCovVec {E J : Type*} [SeminormedAddCommGroup E] (θ : GPHyperparams)
    (x : J → E) (u' : E) : J → ℝ :=
  fun j ↦ gpKernel θ (x j) u'

theorem gpCrossCovVec_def {E J : Type*} [SeminormedAddCommGroup E] (θ : GPHyperparams)
    (x : J → E) (u' : E) :
    gpCrossCovVec θ x u' = fun j ↦ gpKernel θ (x j) u' := by rfl

@[simp, grind =]
theorem gpCrossCovVec_apply {E J : Type*} [SeminormedAddCommGroup E] (θ : GPHyperparams)
    (x : J → E) (u' : E) (j : J) :
    gpCrossCovVec θ x u' j = gpKernel θ (x j) u' := by rfl

/-- Regularized sample covariance matrix
$\mathcal{K}(U, U) + \sigma_{\mathrm{reg}}^2 \mathbb{I}_J$. -/
noncomputable def gpRegMatrix {E J : Type*} [SeminormedAddCommGroup E] [DecidableEq J]
    (θ : GPHyperparams) (x : J → E) : Matrix J J ℝ :=
  gpCovMatrix θ x + θ.σRegSq • (1 : Matrix J J ℝ)

theorem gpRegMatrix_def {E J : Type*} [SeminormedAddCommGroup E] [DecidableEq J]
    (θ : GPHyperparams) (x : J → E) :
    gpRegMatrix θ x = gpCovMatrix θ x + θ.σRegSq • (1 : Matrix J J ℝ) := by rfl

@[simp, grind =]
theorem gpRegMatrix_zero_reg {E J : Type*} [SeminormedAddCommGroup E] [DecidableEq J]
    (σInSq σOutSq : ℝ) (x : J → E) :
    gpRegMatrix ⟨σInSq, σOutSq, 0⟩ x = gpCovMatrix ⟨σInSq, σOutSq, 0⟩ x := by
  simp [gpRegMatrix]

/-- Zero-mean scalar Gaussian process posterior mean
$\mu_{\mathcal{D}}(u') =
\mathcal{K}(U, u')^\top (\mathcal{K}(U, U) + \sigma_{\mathrm{reg}}^2 I)^{-1} y$. -/
noncomputable def gpPosteriorMean {E J : Type*} [SeminormedAddCommGroup E] [Fintype J]
    [DecidableEq J] (θ : GPHyperparams) (x : J → E) (y : J → ℝ) (u' : E) : ℝ :=
  gpCrossCovVec θ x u' ⬝ᵥ ((gpRegMatrix θ x)⁻¹ *ᵥ y)

theorem gpPosteriorMean_def {E J : Type*} [SeminormedAddCommGroup E] [Fintype J]
    [DecidableEq J] (θ : GPHyperparams) (x : J → E) (y : J → ℝ) (u' : E) :
    gpPosteriorMean θ x y u' = gpCrossCovVec θ x u' ⬝ᵥ ((gpRegMatrix θ x)⁻¹ *ᵥ y) := by rfl

/-- Regularized scalar Gaussian process posterior variance
$\mathcal{K}_{\mathcal{D}}(u', u') = \mathcal{K}_{\mathrm{GP}}(u', u') -
\mathcal{K}(U, u')^\top (\mathcal{K}(U, U) + \sigma_{\mathrm{reg}}^2 I)^{-1}
\mathcal{K}(U, u')$. -/
noncomputable def gpPosteriorVar {E J : Type*} [SeminormedAddCommGroup E] [Fintype J]
    [DecidableEq J] (θ : GPHyperparams) (x : J → E) (u' : E) : ℝ :=
  gpKernel θ u' u' - gpCrossCovVec θ x u' ⬝ᵥ ((gpRegMatrix θ x)⁻¹ *ᵥ gpCrossCovVec θ x u')

theorem gpPosteriorVar_def {E J : Type*} [SeminormedAddCommGroup E] [Fintype J]
    [DecidableEq J] (θ : GPHyperparams) (x : J → E) (u' : E) :
    gpPosteriorVar θ x u' =
      gpKernel θ u' u' -
        gpCrossCovVec θ x u' ⬝ᵥ ((gpRegMatrix θ x)⁻¹ *ᵥ gpCrossCovVec θ x u') := by rfl

/-- Regularized Gaussian marginal log-likelihood objective
$-y^\top (\mathcal{K}(U, U) + \sigma_{\mathrm{reg}}^2 I)^{-1} y -
\log \det(\mathcal{K}(U, U) + \sigma_{\mathrm{reg}}^2 I)$ (twice the centered Gaussian log-density
up to an additive dimension constant). -/
noncomputable def gpLogLikObjective {E J : Type*} [SeminormedAddCommGroup E] [Fintype J]
    [DecidableEq J] (θ : GPHyperparams) (x : J → E) (y : J → ℝ) : ℝ :=
  -(y ⬝ᵥ ((gpRegMatrix θ x)⁻¹ *ᵥ y)) - Real.log (gpRegMatrix θ x).det

theorem gpLogLikObjective_def {E J : Type*} [SeminormedAddCommGroup E] [Fintype J]
    [DecidableEq J] (θ : GPHyperparams) (x : J → E) (y : J → ℝ) :
    gpLogLikObjective θ x y =
      -(y ⬝ᵥ ((gpRegMatrix θ x)⁻¹ *ᵥ y)) - Real.log (gpRegMatrix θ x).det := by rfl

/-- Coordinatewise independent $d$-output Gaussian process posterior-mean predictor
$\widehat{f}_{\mathrm{GPara}}(u') =
(\mu_{\mathcal{D}}^{(1)}(u'), \dots, \mu_{\mathcal{D}}^{(d)}(u'))^\top$. -/
noncomputable def gpVecPredict {d : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (θ : Fin d → GPHyperparams) (x : J → StateSpace d) (y : J → StateSpace d)
    (u' : StateSpace d) : StateSpace d :=
  WithLp.toLp 2 fun s ↦ gpPosteriorMean (θ s) x (fun j ↦ y j s) u'

theorem gpVecPredict_def {d : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (θ : Fin d → GPHyperparams) (x : J → StateSpace d) (y : J → StateSpace d)
    (u' : StateSpace d) :
    gpVecPredict θ x y u' =
      WithLp.toLp 2 fun s ↦ gpPosteriorMean (θ s) x (fun j ↦ y j s) u' := by rfl

@[simp, grind =]
theorem gpVecPredict_apply {d : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (θ : Fin d → GPHyperparams) (x : J → StateSpace d) (y : J → StateSpace d)
    (u' : StateSpace d) (s : Fin d) :
    gpVecPredict θ x y u' s = gpPosteriorMean (θ s) x (fun j ↦ y j s) u' := by rfl

/-- Coordinatewise $m$-nearest-neighbor Gaussian process posterior-mean predictor
$\widehat{f}_{\mathrm{nnGPara}}(u')$ trained on the $m$-point subset indexed by
$\sigma : \mathrm{Fin}\,m \hookrightarrow \iota$. -/
noncomputable def nngpVecPredict {d m : ℕ} {ι : Type*} (θ : Fin d → GPHyperparams)
    (x : ι → StateSpace d) (y : ι → StateSpace d) (σ : Fin m ↪ ι)
    (u' : StateSpace d) : StateSpace d :=
  gpVecPredict θ (x ∘ σ) (y ∘ σ) u'

theorem nngpVecPredict_def {d m : ℕ} {ι : Type*} (θ : Fin d → GPHyperparams)
    (x : ι → StateSpace d) (y : ι → StateSpace d) (σ : Fin m ↪ ι)
    (u' : StateSpace d) :
    nngpVecPredict θ x y σ u' = gpVecPredict θ (x ∘ σ) (y ∘ σ) u' := by rfl

@[simp, grind =]
theorem nngpVecPredict_apply {d m : ℕ} {ι : Type*} (θ : Fin d → GPHyperparams)
    (x : ι → StateSpace d) (y : ι → StateSpace d) (σ : Fin m ↪ ι)
    (u' : StateSpace d) (s : Fin d) :
    nngpVecPredict θ x y σ u' s = gpPosteriorMean (θ s) (x ∘ σ) (fun l ↦ y (σ l) s) u' := by rfl

/-- Weighted $m$-nearest-neighbor discrepancy predictor
$\widehat{f}_{m\text{-nn}}(u') = \sum_{l=1}^m w_l y_{\sigma(l)}$. -/
def mnnCorrection {d m : ℕ} {ι : Type*} (w : Fin m → ℝ) (y : ι → StateSpace d)
    (σ : Fin m ↪ ι) : StateSpace d :=
  ProbabilityTheory.knnSmoother w y σ

theorem mnnCorrection_def {d m : ℕ} {ι : Type*} (w : Fin m → ℝ) (y : ι → StateSpace d)
    (σ : Fin m ↪ ι) :
    mnnCorrection w y σ = ProbabilityTheory.knnSmoother w y σ := by rfl

@[simp, grind =]
theorem mnnCorrection_apply_eq {d m : ℕ} {ι : Type*} (w : Fin m → ℝ) (y : ι → StateSpace d)
    (σ : Fin m ↪ ι) :
    mnnCorrection w y σ = ∑ l : Fin m, w l • y (σ l) := by rfl

/-- Uniform-weight $m$-nearest-neighbor discrepancy predictor
$\frac{1}{m} \sum_{l=1}^m y_{\sigma(l)}$. -/
noncomputable def uniformMnnCorrection {d m : ℕ} {ι : Type*} (y : ι → StateSpace d)
    (σ : Fin m ↪ ι) : StateSpace d :=
  ProbabilityTheory.uniformKnnSmoother y σ

theorem uniformMnnCorrection_def {d m : ℕ} {ι : Type*} (y : ι → StateSpace d)
    (σ : Fin m ↪ ι) :
    uniformMnnCorrection y σ = ProbabilityTheory.uniformKnnSmoother y σ := by rfl

/-- Index type $\mathrm{Fin}\,k \times \mathrm{Fin}\,N$ for the $N k$ observations collected in the
dataset $\mathcal{D}_k$ prior to iteration $k$. -/
abbrev DatasetIdx (N k : ℕ) : Type := Fin k × Fin N

/-- Input observation $U_i^j$ at iteration index $j \in \mathrm{Fin}\,k$ and interval index
$i \in \mathrm{Fin}\,N$ in the accumulated dataset $\mathcal{D}_k$. -/
def datasetInput {E : Type*} (uIter : ℕ → ℕ → E) {N k : ℕ} (p : DatasetIdx N k) : E :=
  uIter p.1.1 p.2.1

theorem datasetInput_def {E : Type*} (uIter : ℕ → ℕ → E) {N k : ℕ} (p : DatasetIdx N k) :
    datasetInput uIter p = uIter p.1.1 p.2.1 := by rfl

@[simp, grind =]
theorem datasetInput_mk {E : Type*} (uIter : ℕ → ℕ → E) {N k : ℕ} (j : Fin k) (i : Fin N) :
    datasetInput uIter (j, i) = uIter j.1 i.1 := by rfl

/-- Discrepancy output $(\mathscr{F} - \mathscr{G})(U_i^j)$ paired with `datasetInput uIter p` in
$\mathcal{D}_k$. -/
def datasetOutput {E : Type*} [Sub E] (F G : E → E) (uIter : ℕ → ℕ → E) {N k : ℕ}
    (p : DatasetIdx N k) : E :=
  solverDiscrepancy F G (datasetInput uIter p)

theorem datasetOutput_def {E : Type*} [Sub E] (F G : E → E) (uIter : ℕ → ℕ → E) {N k : ℕ}
    (p : DatasetIdx N k) :
    datasetOutput F G uIter p = solverDiscrepancy F G (datasetInput uIter p) := by rfl

@[simp, grind =]
theorem datasetOutput_mk {E : Type*} [Sub E] (F G : E → E) (uIter : ℕ → ℕ → E) {N k : ℕ}
    (j : Fin k) (i : Fin N) :
    datasetOutput F G uIter (j, i) = F (uIter j.1 i.1) - G (uIter j.1 i.1) := by rfl

/-- Five-parameter hyperparameter tuple
$\boldsymbol{\theta} =
(\sigma_{\mathrm{o}}^2, \sigma_s^2, \sigma_i^2, \sigma_k^2, \sigma_{\mathrm{reg}}^2)$
for the space-time augmented Gaussian process kernel. -/
@[ext]
structure SpaceTimeHyperparams where
  /-- Output variance scale $\sigma_{\mathrm{o}}^2$. -/
  σOutSq : ℝ
  /-- Spatial squared length scale $\sigma_s^2$. -/
  σSpaceSq : ℝ
  /-- Interval-index squared length scale $\sigma_i^2$. -/
  σIntervalSq : ℝ
  /-- Iteration-index squared length scale $\sigma_k^2$. -/
  σIterSq : ℝ
  /-- Regularization nugget $\sigma_{\mathrm{reg}}^2$. -/
  σRegSq : ℝ

/-- Compositional space-time squared-exponential kernel
$\sigma_{\mathrm{o}}^2 \exp(-\|u - u'\|^2/\sigma_s^2) \exp(-(i - i')^2/\sigma_i^2)
\exp(-(k - k')^2/\sigma_k^2)$ on enriched observations
$(u, i, k) \in E \times \mathbb{R} \times \mathbb{R}$. -/
noncomputable def spaceTimeKernel {E : Type*} [SeminormedAddCommGroup E]
    (θ : SpaceTimeHyperparams) (p q : E × ℝ × ℝ) : ℝ :=
  θ.σOutSq * Real.exp (-(‖p.1 - q.1‖ ^ 2 / θ.σSpaceSq)) *
    Real.exp (-((p.2.1 - q.2.1) ^ 2 / θ.σIntervalSq)) *
    Real.exp (-((p.2.2 - q.2.2) ^ 2 / θ.σIterSq))

theorem spaceTimeKernel_def {E : Type*} [SeminormedAddCommGroup E]
    (θ : SpaceTimeHyperparams) (p q : E × ℝ × ℝ) :
    spaceTimeKernel θ p q =
      θ.σOutSq * Real.exp (-(‖p.1 - q.1‖ ^ 2 / θ.σSpaceSq)) *
        Real.exp (-((p.2.1 - q.2.1) ^ 2 / θ.σIntervalSq)) *
        Real.exp (-((p.2.2 - q.2.2) ^ 2 / θ.σIterSq)) := by rfl

@[simp, grind =]
theorem spaceTimeKernel_self {E : Type*} [SeminormedAddCommGroup E]
    (θ : SpaceTimeHyperparams) (p : E × ℝ × ℝ) :
    spaceTimeKernel θ p p = θ.σOutSq := by
  simp [spaceTimeKernel]

/-! ### 4. Computational Complexity and Parallel Speed-Up Functionals -/

/-- Sequential fine-solver runtime $T_{\mathrm{Serial}} = N T_{\mathscr{F}}$ across $N$
intervals. -/
def serialRuntime (N : ℕ) (tFine : ℝ) : ℝ :=
  (N : ℝ) * tFine

theorem serialRuntime_def (N : ℕ) (tFine : ℝ) :
    serialRuntime N tFine = (N : ℝ) * tFine := by rfl

@[simp, grind =]
theorem serialRuntime_apply (N : ℕ) (tFine : ℝ) :
    serialRuntime N tFine = (N : ℝ) * tFine := by rfl

/-- Cumulative surrogate model runtime $T_{\mathrm{model}} = \sum_{k=1}^K T_{\mathrm{model}}(k)$
across $K$ iterations. -/
def cumulativeModelCost (K : ℕ) (tMdl : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, tMdl k

theorem cumulativeModelCost_def (K : ℕ) (tMdl : ℕ → ℝ) :
    cumulativeModelCost K tMdl = ∑ k ∈ Finset.Icc 1 K, tMdl k := by rfl

/-- Worst-case parallel runtime sum
$N T_{\mathscr{G}} +
\sum_{k=1}^K (T_{\mathscr{F}} + (N - k) T_{\mathscr{G}} + T_{\mathrm{model}}(k))$
assuming at least one additional interval converges per iteration. -/
def parallelRuntimeSum (N K : ℕ) (tCoarse tFine : ℝ) (tMdl : ℕ → ℝ) : ℝ :=
  (N : ℝ) * tCoarse +
    ∑ k ∈ Finset.Icc 1 K, (tFine + ((N : ℝ) - (k : ℝ)) * tCoarse + tMdl k)

theorem parallelRuntimeSum_def (N K : ℕ) (tCoarse tFine : ℝ) (tMdl : ℕ → ℝ) :
    parallelRuntimeSum N K tCoarse tFine tMdl =
      (N : ℝ) * tCoarse +
        ∑ k ∈ Finset.Icc 1 K, (tFine + ((N : ℝ) - (k : ℝ)) * tCoarse + tMdl k) := by rfl

/-- Closed-form worst-case parallel runtime
$K T_{\mathscr{F}} + (K + 1)(N - K / 2) T_{\mathscr{G}} + T_{\mathrm{model}}$. -/
noncomputable def parallelRuntimeClosed (N K : ℕ) (tCoarse tFine tMdlTotal : ℝ) : ℝ :=
  (K : ℝ) * tFine + ((K : ℝ) + 1) * ((N : ℝ) - (K : ℝ) / 2) * tCoarse + tMdlTotal

theorem parallelRuntimeClosed_def (N K : ℕ) (tCoarse tFine tMdlTotal : ℝ) :
    parallelRuntimeClosed N K tCoarse tFine tMdlTotal =
      (K : ℝ) * tFine + ((K : ℝ) + 1) * ((N : ℝ) - (K : ℝ) / 2) * tCoarse + tMdlTotal := by rfl

/-- Parallel speed-up $S_{\mathrm{alg}} = T_{\mathrm{Serial}} / T_{\mathrm{alg}}$. -/
noncomputable def parallelSpeedup (N : ℕ) (tFine tAlg : ℝ) : ℝ :=
  serialRuntime N tFine / tAlg

theorem parallelSpeedup_def (N : ℕ) (tFine tAlg : ℝ) :
    parallelSpeedup N tFine tAlg = serialRuntime N tFine / tAlg := by rfl

/-- Ideal zero-overhead parallel speed-up upper bound
$S_{\mathrm{alg}}^* = (K / N)^{-1} = N / K$. -/
noncomputable def idealSpeedup (N K : ℕ) : ℝ :=
  ((K : ℝ) / (N : ℝ))⁻¹

theorem idealSpeedup_def (N K : ℕ) :
    idealSpeedup N K = ((K : ℝ) / (N : ℝ))⁻¹ := by rfl

@[simp, grind =]
theorem idealSpeedup_eq_div (N K : ℕ) :
    idealSpeedup N K = (N : ℝ) / (K : ℝ) :=
  inv_div (K : ℝ) (N : ℝ)

/-- Per-interval $m$-nearest-neighbor GP training and prediction cost
$T_{m\text{-nnGP}} = \max((d n_{\mathrm{reg}} n_{\mathrm{start}}) / N, 1) T_{\mathrm{GP}_m}$
parallelized across $N$ cores. -/
noncomputable def nngpSinglePredCost (d nReg nStart N : ℕ) (tGPm : ℝ) : ℝ :=
  max (((d * nReg * nStart : ℕ) : ℝ) / (N : ℝ)) 1 * tGPm

theorem nngpSinglePredCost_def (d nReg nStart N : ℕ) (tGPm : ℝ) :
    nngpSinglePredCost d nReg nStart N tGPm =
      max (((d * nReg * nStart : ℕ) : ℝ) / (N : ℝ)) 1 * tGPm := by rfl

/-- Iteration-$k$ worst-case nnGParareal model cost
$T_{\mathrm{nnGP}}(k) = (N - k) T_{m\text{-nnGP}}$ across $N - k$ unconverged intervals. -/
noncomputable def nngpIterModelCost (d nReg nStart N k : ℕ) (tGPm : ℝ) : ℝ :=
  ((N : ℝ) - (k : ℝ)) * nngpSinglePredCost d nReg nStart N tGPm

theorem nngpIterModelCost_def (d nReg nStart N k : ℕ) (tGPm : ℝ) :
    nngpIterModelCost d nReg nStart N k tGPm =
      ((N : ℝ) - (k : ℝ)) * nngpSinglePredCost d nReg nStart N tGPm := by rfl

/-! ### 5. Multi-Iteration GParareal, $m$-NN Parareal, and nnGParareal Trajectories -/

private noncomputable def gpararealHistory {d : ℕ} (F G : StateSpace d → StateSpace d) (N : ℕ)
    (θ : ℕ → Fin d → GPHyperparams) (u₀ : StateSpace d) :
    ∀ k : ℕ, Fin (k + 1) → ℕ → StateSpace d
  | 0 => fun _ ↦ coarseInitTraj G u₀
  | k + 1 =>
      let prev := gpararealHistory F G N θ u₀ k
      let x : DatasetIdx N (k + 1) → StateSpace d := fun p ↦ prev p.1 p.2.1
      let y : DatasetIdx N (k + 1) → StateSpace d := fun p ↦ solverDiscrepancy F G (x p)
      let fHat : ℕ → StateSpace d → StateSpace d := fun i u' ↦
        if i < N then gpVecPredict (θ k) x y u' else 0
      Fin.snoc prev (predictorCorrectorSweep G fHat u₀)

private theorem gpararealHistory_castSucc {d : ℕ} (F G : StateSpace d → StateSpace d) (N : ℕ)
    (θ : ℕ → Fin d → GPHyperparams) (u₀ : StateSpace d) (k : ℕ) (j : Fin (k + 1)) :
    gpararealHistory F G N θ u₀ (k + 1) j.castSucc = gpararealHistory F G N θ u₀ k j := by
  simp [gpararealHistory]

private theorem gpararealHistory_eq_last {d : ℕ} (F G : StateSpace d → StateSpace d) (N : ℕ)
    (θ : ℕ → Fin d → GPHyperparams) (u₀ : StateSpace d) :
    ∀ (k : ℕ) (j : Fin (k + 1)),
      gpararealHistory F G N θ u₀ k j = gpararealHistory F G N θ u₀ j.1 (Fin.last j.1) := by
  intro k
  induction k with
  | zero =>
    intro j
    fin_cases j
    rfl
  | succ k ih =>
    intro j
    refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · rfl
    · rw [gpararealHistory_castSucc, ih j₀]
      rfl

/-- Full multi-iteration GParareal trajectory $U_i^k$ on $N$ intervals initialized by
`coarseInitTraj G u₀` and updated at iteration $k + 1$ using `gpVecPredict` trained on the full
accumulated dataset $\mathcal{D}_{k+1}$. -/
noncomputable def gpararealTraj {d : ℕ} (F G : StateSpace d → StateSpace d) (N : ℕ)
    (θ : ℕ → Fin d → GPHyperparams) (u₀ : StateSpace d) (k i : ℕ) : StateSpace d :=
  gpararealHistory F G N θ u₀ k (Fin.last k) i

theorem gpararealTraj_succ_eq_sweep {d : ℕ} (F G : StateSpace d → StateSpace d) (N : ℕ)
    (θ : ℕ → Fin d → GPHyperparams) (u₀ : StateSpace d) (k : ℕ) :
    gpararealTraj F G N θ u₀ (k + 1) =
      predictorCorrectorSweep G
        (fun i u' ↦
          if i < N then
            gpVecPredict (θ k)
              (datasetInput (gpararealTraj F G N θ u₀) (N := N) (k := k + 1))
              (datasetOutput F G (gpararealTraj F G N θ u₀) (N := N) (k := k + 1)) u'
          else 0)
        u₀ := by
  have hx :
      (fun p : DatasetIdx N (k + 1) ↦ gpararealHistory F G N θ u₀ k p.1 p.2.1) =
        datasetInput (gpararealTraj F G N θ u₀) (N := N) (k := k + 1) :=
    funext fun p ↦ congrFun (gpararealHistory_eq_last F G N θ u₀ k p.1) p.2.1
  have hy :
      (fun p : DatasetIdx N (k + 1) ↦
          solverDiscrepancy F G (gpararealHistory F G N θ u₀ k p.1 p.2.1)) =
        datasetOutput F G (gpararealTraj F G N θ u₀) (N := N) (k := k + 1) :=
    funext fun p ↦ congrArg (solverDiscrepancy F G) (congrFun hx p)
  funext i
  dsimp only [gpararealTraj, gpararealHistory]
  rw [Fin.snoc_last, hx, hy]

@[simp, grind =]
theorem gpararealTraj_zero_iter {d : ℕ} (F G : StateSpace d → StateSpace d) (N : ℕ)
    (θ : ℕ → Fin d → GPHyperparams) (u₀ : StateSpace d) (i : ℕ) :
    gpararealTraj F G N θ u₀ 0 i = coarseInitTraj G u₀ i := by rfl

@[simp, grind =]
theorem gpararealTraj_zero_slice {d : ℕ} (F G : StateSpace d → StateSpace d) (N : ℕ)
    (θ : ℕ → Fin d → GPHyperparams) (u₀ : StateSpace d) (k : ℕ) :
    gpararealTraj F G N θ u₀ k 0 = u₀ := by
  cases k with
  | zero => rfl
  | succ k => rw [gpararealTraj_succ_eq_sweep, predictorCorrectorSweep_zero]

@[simp, grind =]
theorem gpararealTraj_succ_succ {d : ℕ} (F G : StateSpace d → StateSpace d) {N : ℕ}
    (θ : ℕ → Fin d → GPHyperparams) (u₀ : StateSpace d) (k : ℕ) {i : ℕ} (hi : i < N) :
    gpararealTraj F G N θ u₀ (k + 1) (i + 1) =
      G (gpararealTraj F G N θ u₀ (k + 1) i) +
        gpVecPredict (θ k)
          (datasetInput (gpararealTraj F G N θ u₀) (N := N) (k := k + 1))
          (datasetOutput F G (gpararealTraj F G N θ u₀) (N := N) (k := k + 1))
          (gpararealTraj F G N θ u₀ (k + 1) i) := by
  conv_lhs => rw [gpararealTraj_succ_eq_sweep, predictorCorrectorSweep_succ]
  rw [← gpararealTraj_succ_eq_sweep]
  simp only [hi, ↓reduceIte]

private noncomputable def mnnPararealHistory {d m : ℕ} (F G : StateSpace d → StateSpace d)
    (N : ℕ) (w : Fin m → ℝ)
    (sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
      StateSpace d → Fin m ↪ DatasetIdx N (k + 1))
    (u₀ : StateSpace d) : ∀ k : ℕ, Fin (k + 1) → ℕ → StateSpace d
  | 0 => fun _ ↦ coarseInitTraj G u₀
  | k + 1 =>
      let prev := mnnPararealHistory F G N w sel u₀ k
      let x : DatasetIdx N (k + 1) → StateSpace d := fun p ↦ prev p.1 p.2.1
      let y : DatasetIdx N (k + 1) → StateSpace d := fun p ↦ solverDiscrepancy F G (x p)
      let fHat : ℕ → StateSpace d → StateSpace d := fun i u' ↦
        if hi : i < N then mnnCorrection w y (sel k ⟨i, hi⟩ x u') else 0
      Fin.snoc prev (predictorCorrectorSweep G fHat u₀)

private theorem mnnPararealHistory_eq_last {d m : ℕ} (F G : StateSpace d → StateSpace d) (N : ℕ)
    (w : Fin m → ℝ)
    (sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
      StateSpace d → Fin m ↪ DatasetIdx N (k + 1))
    (u₀ : StateSpace d) :
    ∀ (k : ℕ) (j : Fin (k + 1)),
      mnnPararealHistory F G N w sel u₀ k j =
        mnnPararealHistory F G N w sel u₀ j.1 (Fin.last j.1) := by
  intro k
  induction k with
  | zero =>
    intro j
    fin_cases j
    rfl
  | succ k ih =>
    intro j
    refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · rfl
    · simpa [mnnPararealHistory] using ih j₀

/-- Full multi-iteration $m$-nearest-neighbor Parareal trajectory $U_i^k$ on $N$ intervals
initialized by `coarseInitTraj G u₀` and updated at iteration $k + 1$ via `mnnCorrection`. -/
noncomputable def mnnPararealTraj {d m : ℕ} (F G : StateSpace d → StateSpace d) (N : ℕ)
    (w : Fin m → ℝ)
    (sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
      StateSpace d → Fin m ↪ DatasetIdx N (k + 1))
    (u₀ : StateSpace d) (k i : ℕ) : StateSpace d :=
  mnnPararealHistory F G N w sel u₀ k (Fin.last k) i

theorem mnnPararealTraj_succ_eq_sweep {d m : ℕ} (F G : StateSpace d → StateSpace d) (N : ℕ)
    (w : Fin m → ℝ)
    (sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
      StateSpace d → Fin m ↪ DatasetIdx N (k + 1))
    (u₀ : StateSpace d) (k : ℕ) :
    mnnPararealTraj F G N w sel u₀ (k + 1) =
      predictorCorrectorSweep G
        (fun i u' ↦
          if hi : i < N then
            mnnCorrection w
              (datasetOutput F G (mnnPararealTraj F G N w sel u₀) (N := N) (k := k + 1))
              (sel k ⟨i, hi⟩
                (datasetInput (mnnPararealTraj F G N w sel u₀) (N := N) (k := k + 1)) u')
          else 0)
        u₀ := by
  have hx :
      (fun p : DatasetIdx N (k + 1) ↦ mnnPararealHistory F G N w sel u₀ k p.1 p.2.1) =
        datasetInput (mnnPararealTraj F G N w sel u₀) (N := N) (k := k + 1) :=
    funext fun p ↦ congrFun (mnnPararealHistory_eq_last F G N w sel u₀ k p.1) p.2.1
  have hy :
      (fun p : DatasetIdx N (k + 1) ↦
          solverDiscrepancy F G (mnnPararealHistory F G N w sel u₀ k p.1 p.2.1)) =
        datasetOutput F G (mnnPararealTraj F G N w sel u₀) (N := N) (k := k + 1) :=
    funext fun p ↦ congrArg (solverDiscrepancy F G) (congrFun hx p)
  funext i
  dsimp only [mnnPararealTraj, mnnPararealHistory]
  rw [Fin.snoc_last, hx, hy]

@[simp, grind =]
theorem mnnPararealTraj_zero_iter {d m : ℕ} (F G : StateSpace d → StateSpace d) (N : ℕ)
    (w : Fin m → ℝ)
    (sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
      StateSpace d → Fin m ↪ DatasetIdx N (k + 1))
    (u₀ : StateSpace d) (i : ℕ) :
    mnnPararealTraj F G N w sel u₀ 0 i = coarseInitTraj G u₀ i := by rfl

@[simp, grind =]
theorem mnnPararealTraj_zero_slice {d m : ℕ} (F G : StateSpace d → StateSpace d) (N : ℕ)
    (w : Fin m → ℝ)
    (sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
      StateSpace d → Fin m ↪ DatasetIdx N (k + 1))
    (u₀ : StateSpace d) (k : ℕ) :
    mnnPararealTraj F G N w sel u₀ k 0 = u₀ := by
  cases k with
  | zero => rfl
  | succ k => rw [mnnPararealTraj_succ_eq_sweep, predictorCorrectorSweep_zero]

@[simp, grind =]
theorem mnnPararealTraj_succ_succ {d m : ℕ} (F G : StateSpace d → StateSpace d) {N : ℕ}
    (w : Fin m → ℝ)
    (sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
      StateSpace d → Fin m ↪ DatasetIdx N (k + 1))
    (u₀ : StateSpace d) (k : ℕ) {i : ℕ} (hi : i < N) :
    mnnPararealTraj F G N w sel u₀ (k + 1) (i + 1) =
      G (mnnPararealTraj F G N w sel u₀ (k + 1) i) +
        mnnCorrection w
          (datasetOutput F G (mnnPararealTraj F G N w sel u₀) (N := N) (k := k + 1))
          (sel k ⟨i, hi⟩
            (datasetInput (mnnPararealTraj F G N w sel u₀) (N := N) (k := k + 1))
            (mnnPararealTraj F G N w sel u₀ (k + 1) i)) := by
  conv_lhs => rw [mnnPararealTraj_succ_eq_sweep, predictorCorrectorSweep_succ]
  rw [← mnnPararealTraj_succ_eq_sweep]
  simp only [hi, ↓reduceDIte]

private noncomputable def nngpHistory {d m : ℕ} (F G : StateSpace d → StateSpace d) (N : ℕ)
    (θ : ℕ → Fin N → Fin d → GPHyperparams)
    (sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
      StateSpace d → Fin m ↪ DatasetIdx N (k + 1))
    (u₀ : StateSpace d) : ∀ k : ℕ, Fin (k + 1) → ℕ → StateSpace d
  | 0 => fun _ ↦ coarseInitTraj G u₀
  | k + 1 =>
      let prev := nngpHistory F G N θ sel u₀ k
      let x : DatasetIdx N (k + 1) → StateSpace d := fun p ↦ prev p.1 p.2.1
      let y : DatasetIdx N (k + 1) → StateSpace d := fun p ↦ solverDiscrepancy F G (x p)
      let fHat : ℕ → StateSpace d → StateSpace d := fun i u' ↦
        if hi : i < N then nngpVecPredict (θ k ⟨i, hi⟩) x y (sel k ⟨i, hi⟩ x u') u' else 0
      Fin.snoc prev (predictorCorrectorSweep G fHat u₀)

private theorem nngpHistory_eq_last {d m : ℕ} (F G : StateSpace d → StateSpace d) (N : ℕ)
    (θ : ℕ → Fin N → Fin d → GPHyperparams)
    (sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
      StateSpace d → Fin m ↪ DatasetIdx N (k + 1))
    (u₀ : StateSpace d) :
    ∀ (k : ℕ) (j : Fin (k + 1)),
      nngpHistory F G N θ sel u₀ k j = nngpHistory F G N θ sel u₀ j.1 (Fin.last j.1) := by
  intro k
  induction k with
  | zero =>
    intro j
    fin_cases j
    rfl
  | succ k ih =>
    intro j
    refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · rfl
    · simpa [nngpHistory] using ih j₀

/-- Full multi-iteration Nearest Neighbors GParareal (`nnGParareal`) trajectory $U_i^k$ on $N$
intervals initialized by `coarseInitTraj G u₀` and updated sequentially at iteration $k + 1$ using
`nngpVecPredict` trained on the $m$-point subset selected by `sel` from $\mathcal{D}_{k+1}$. -/
noncomputable def nngpTraj {d m : ℕ} (F G : StateSpace d → StateSpace d) (N : ℕ)
    (θ : ℕ → Fin N → Fin d → GPHyperparams)
    (sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
      StateSpace d → Fin m ↪ DatasetIdx N (k + 1))
    (u₀ : StateSpace d) (k i : ℕ) : StateSpace d :=
  nngpHistory F G N θ sel u₀ k (Fin.last k) i

theorem nngpTraj_succ_eq_sweep {d m : ℕ} (F G : StateSpace d → StateSpace d) (N : ℕ)
    (θ : ℕ → Fin N → Fin d → GPHyperparams)
    (sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
      StateSpace d → Fin m ↪ DatasetIdx N (k + 1))
    (u₀ : StateSpace d) (k : ℕ) :
    nngpTraj F G N θ sel u₀ (k + 1) =
      predictorCorrectorSweep G
        (fun i u' ↦
          if hi : i < N then
            nngpVecPredict (θ k ⟨i, hi⟩)
              (datasetInput (nngpTraj F G N θ sel u₀) (N := N) (k := k + 1))
              (datasetOutput F G (nngpTraj F G N θ sel u₀) (N := N) (k := k + 1))
              (sel k ⟨i, hi⟩
                (datasetInput (nngpTraj F G N θ sel u₀) (N := N) (k := k + 1)) u')
              u'
          else 0)
        u₀ := by
  have hx :
      (fun p : DatasetIdx N (k + 1) ↦ nngpHistory F G N θ sel u₀ k p.1 p.2.1) =
        datasetInput (nngpTraj F G N θ sel u₀) (N := N) (k := k + 1) :=
    funext fun p ↦ congrFun (nngpHistory_eq_last F G N θ sel u₀ k p.1) p.2.1
  have hy :
      (fun p : DatasetIdx N (k + 1) ↦
          solverDiscrepancy F G (nngpHistory F G N θ sel u₀ k p.1 p.2.1)) =
        datasetOutput F G (nngpTraj F G N θ sel u₀) (N := N) (k := k + 1) :=
    funext fun p ↦ congrArg (solverDiscrepancy F G) (congrFun hx p)
  funext i
  dsimp only [nngpTraj, nngpHistory]
  rw [Fin.snoc_last, hx, hy]

@[simp, grind =]
theorem nngpTraj_zero_iter {d m : ℕ} (F G : StateSpace d → StateSpace d) (N : ℕ)
    (θ : ℕ → Fin N → Fin d → GPHyperparams)
    (sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
      StateSpace d → Fin m ↪ DatasetIdx N (k + 1))
    (u₀ : StateSpace d) (i : ℕ) :
    nngpTraj F G N θ sel u₀ 0 i = coarseInitTraj G u₀ i := by rfl

@[simp, grind =]
theorem nngpTraj_zero_slice {d m : ℕ} (F G : StateSpace d → StateSpace d) (N : ℕ)
    (θ : ℕ → Fin N → Fin d → GPHyperparams)
    (sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
      StateSpace d → Fin m ↪ DatasetIdx N (k + 1))
    (u₀ : StateSpace d) (k : ℕ) :
    nngpTraj F G N θ sel u₀ k 0 = u₀ := by
  cases k with
  | zero => rfl
  | succ k => rw [nngpTraj_succ_eq_sweep, predictorCorrectorSweep_zero]

@[simp, grind =]
theorem nngpTraj_succ_succ {d m : ℕ} (F G : StateSpace d → StateSpace d) {N : ℕ}
    (θ : ℕ → Fin N → Fin d → GPHyperparams)
    (sel : ∀ k : ℕ, Fin N → (DatasetIdx N (k + 1) → StateSpace d) →
      StateSpace d → Fin m ↪ DatasetIdx N (k + 1))
    (u₀ : StateSpace d) (k : ℕ) {i : ℕ} (hi : i < N) :
    nngpTraj F G N θ sel u₀ (k + 1) (i + 1) =
      G (nngpTraj F G N θ sel u₀ (k + 1) i) +
        nngpVecPredict (θ k ⟨i, hi⟩)
          (datasetInput (nngpTraj F G N θ sel u₀) (N := N) (k := k + 1))
          (datasetOutput F G (nngpTraj F G N θ sel u₀) (N := N) (k := k + 1))
          (sel k ⟨i, hi⟩
            (datasetInput (nngpTraj F G N θ sel u₀) (N := N) (k := k + 1))
            (nngpTraj F G N θ sel u₀ (k + 1) i))
          (nngpTraj F G N θ sel u₀ (k + 1) i) := by
  conv_lhs => rw [nngpTraj_succ_eq_sweep, predictorCorrectorSweep_succ]
  rw [← nngpTraj_succ_eq_sweep]
  simp only [hi, ↓reduceDIte]

end Papers.arxiv_2405_12182
