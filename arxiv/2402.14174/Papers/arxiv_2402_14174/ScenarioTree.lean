module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Lidard, Haimin Hu, Asher Hancock,
   Zixu Zhang, Albert Gimó Contreras, Vikash Modi, Jonathan DeCastro, Deepak Gopinath, Guy
   Rosman, Naomi Ehrich Leonard, María Santos, Jaime Fernández Fisac, "Blending Data-Driven
   Priors in Dynamic Games", arXiv:2402.14174 (v3), https://arxiv.org/abs/2402.14174. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14174.LQLApprox

/-!
# Multi-Modal Scenario Tree Optimization, GMM Backward Pass, and Algorithm 1

Formalization of multi-modal Gaussian-mixture (*GMM*) Laplace reference approximations,
depth-indexed finite-horizon scenario trees, modified backward Riccati aggregation, linear-chain
reduction to single-trajectory KL-LQG Riccati recursion, modified tree forward pass with line
search, receding-horizon execution, and iterative multi-modal KLGame optimization for Lidard et
al., *Blending Data-Driven Priors in Dynamic Games* (`arXiv:2402.14174v3`).

## Main declarations

* `Papers.arxiv_2402_14174.gmmLaplaceReference`,
  `Papers.arxiv_2402_14174.isMarkovKernel_gmmLaplaceReference`,
  `Papers.arxiv_2402_14174.gmmLaplaceReference_gaussian_exact`: mode-wise Laplace GMM reference
  policy, Markov-kernel preservation, and exactness on Gaussian mixtures.
* `Papers.arxiv_2402_14174.ScenarioNodeData`, `Papers.arxiv_2402_14174.ScenarioTree`,
  `Papers.arxiv_2402_14174.nodeZ`, `Papers.arxiv_2402_14174.nodez`,
  `Papers.arxiv_2402_14174.branchGaussianPolicy`, `Papers.arxiv_2402_14174.nodeGMMPolicy`,
  `Papers.arxiv_2402_14174.recedingHorizonRootPolicy`,
  `Papers.arxiv_2402_14174.posSemidef_nodeZ`, `Papers.arxiv_2402_14174.posDef_branchCov`,
  `Papers.arxiv_2402_14174.isMarkovKernel_nodeGMMPolicy`: scenario trees, inhomogeneous backward
  Riccati value recursion, node GMM policies, and invariants.
* `Papers.arxiv_2402_14174.ofClosedLoopGame`,
  `Papers.arxiv_2402_14174.nodeZ_ofClosedLoopGame`,
  `Papers.arxiv_2402_14174.nodez_ofClosedLoopGame`,
  `Papers.arxiv_2402_14174.recedingHorizonRootPolicy_ofClosedLoopGame_zero`: exact reduction of
  single-branch linear-chain scenario trees to `riccatiZ`, `riccatiz`, and `riccatiPolicy`.
* `Papers.arxiv_2402_14174.ScenarioTreeModel`, `Papers.arxiv_2402_14174.TreeNominalTrajectory`,
  `Papers.arxiv_2402_14174.relinearizeTree`, `Papers.arxiv_2402_14174.treeForwardPass`,
  `Papers.arxiv_2402_14174.isFeasible_treeForwardPass`,
  `Papers.arxiv_2402_14174.treeForwardPass_zero`,
  `Papers.arxiv_2402_14174.mmKLGameStep`, `Papers.arxiv_2402_14174.mmKLGameLoop`,
  `Papers.arxiv_2402_14174.mmKLGameLoop_invariants`: full Algorithm 1 (`alg:cap`) model
  relinearization, tree forward rollout, feasibility, and Markov-kernel preservation.
* `Papers.arxiv_2402_14174.twoModeWitnessTree`,
  `Papers.arxiv_2402_14174.twoModeWitnessTree_wellPosed`,
  `Papers.arxiv_2402_14174.twoModeWitnessModel_wellPosed`: concrete two-mode witness.

## Source correspondence

* `subtex/formulation.tex`:
  * Lines 704–711 and 728–731:
    `gmmLaplaceReference` and its Gaussian-mixture properties.
  * Lines 712–742 (Scenario Tree & Modified Backward Pass): `ScenarioNodeData`, `ScenarioTree`,
    `nodeZ`, `nodez`, `aggZ`, `aggz`, `branchGaussianPolicy`, `nodeGMMPolicy`, and invariants.
  * Lines 744–788 (Modified Forward Pass, Receding Horizon, and Algorithm 1):
    `ofClosedLoopGame`, `ScenarioTreeModel`, `TreeNominalTrajectory`, `relinearizeTree`,
    `treeForwardPass`, `recedingHorizonRootPolicy`, `mmKLGameStep`, `mmKLGameLoop`, and
    `mmKLGameLoop_invariants`.

## Formalization Notes

* Linear-chain equivalence (`ofClosedLoopGame`) carries
  `ClosedLoopKLLQGGame.HasUniqueRiccatiSolution` from `Papers.arxiv_2402_14174.Riccati`.
* `ScenarioNodeData` carries both second-order cost Hessians `(Q, R)` and first-order cost
  gradients `(q, r)` via `InhomogeneousKLLQGGame`, and `relinearizeNodeData`, `relinearizeTree`,
  and `mmKLGameStep` recompute linearized dynamics `(A, B)`, quadraticized stage costs
  `(Q, R, q, r)`, and closed-loop Laplace reference parameters `(refGain, refOffset, refCov)`
  around the current nominal trajectory at every Algorithm 1 iteration.
-/

public section

open InformationTheory MeasureTheory Matrix ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2402_14174

local postfix:1024 "ᴸ" => Matrix.toEuclideanLin
local prefix:max "𝔼 " => EuclideanSpace ℝ

/-! ### 1. Multi-Modal Reference GMM Laplace Approximation -/

section GMMLaplace

variable {M X mi : Type*} [Fintype M] [MeasurableSpace X] [Fintype mi] [DecidableEq mi]

/-- Multi-modal Gaussian mixture model (*GMM*) Laplace approximation of a finite-mode reference
policy with simplex weights `α : M → ℝ`, component densities `p : M → 𝔼 mi → ℝ`, and mode
locations `μMode : M → 𝔼 mi`. -/
noncomputable def gmmLaplaceReference (α : M → ℝ) (p : M → 𝔼 mi → ℝ) (μMode : M → 𝔼 mi) :
    Kernel X (𝔼 mi) :=
  mixtureKernel α fun mode ↦ constGaussianKernel (μMode mode) (laplaceCov (p mode) (μMode mode))

lemma gmmLaplaceReference_def (α : M → ℝ) (p : M → 𝔼 mi → ℝ) (μMode : M → 𝔼 mi) :
    gmmLaplaceReference (X := X) α p μMode =
      mixtureKernel α fun mode ↦
        constGaussianKernel (μMode mode) (laplaceCov (p mode) (μMode mode)) := by rfl

@[simp]
lemma gmmLaplaceReference_apply (α : M → ℝ) (p : M → 𝔼 mi → ℝ) (μMode : M → 𝔼 mi) (x : X) :
    gmmLaplaceReference α p μMode x =
      ∑ mode, ENNReal.ofReal (α mode) •
        multivariateGaussian (μMode mode) (laplaceCov (p mode) (μMode mode)) := by
  simp [gmmLaplaceReference_def]

/-- Under probability-simplex weights `IsSimplexWeights α`, the GMM Laplace reference kernel
`gmmLaplaceReference α p μMode` is a Markov kernel. -/
theorem isMarkovKernel_gmmLaplaceReference {α : M → ℝ} (hα : IsSimplexWeights α)
    (p : M → 𝔼 mi → ℝ) (μMode : M → 𝔼 mi) :
    IsMarkovKernel (gmmLaplaceReference (X := X) α p μMode) := by
  rw [gmmLaplaceReference_def]; exact isMarkovKernel_mixtureKernel hα _

/-- Exact recovery of `gmmLaplaceReference` on nondegenerate multivariate Gaussian mixtures. -/
theorem gmmLaplaceReference_gaussian_exact (α : M → ℝ) (μMode : M → 𝔼 mi)
    (S : M → Matrix mi mi ℝ) (hS : ∀ mode, (S mode).PosDef) :
    gmmLaplaceReference (X := X) α
        (fun mode ↦ multivariateGaussianPDFReal (μMode mode) (S mode)) μMode =
      mixtureKernel α fun mode ↦ constGaussianKernel (μMode mode) (S mode) := by
  rw [gmmLaplaceReference_def]
  congr 1; funext mode
  rw [laplaceCov_multivariateGaussianPDFReal (μMode mode) (hS mode)]

/-- Under stagewise simplex weights and positive-definite negative log-density Hessians, a
time-varying `gmmLaplaceReference` policy satisfies `IsAdmissibleLQGPolicy`. -/
theorem isAdmissibleLQGPolicy_gmmLaplaceReference {T : ℕ} {nx : Type*} [Fintype nx]
    {α : Fin (T + 1) → M → ℝ} (hα : ∀ t, IsSimplexWeights (α t))
    (p : Fin (T + 1) → M → 𝔼 mi → ℝ) (μMode : Fin (T + 1) → M → 𝔼 mi)
    (hprec : ∀ t mode, (laplacePrecision (p t mode) (μMode t mode)).PosDef) :
    IsAdmissibleLQGPolicy
      (fun t ↦ gmmLaplaceReference (X := 𝔼 nx) (α t) (p t) (μMode t)) := by
  simp_rw [gmmLaplaceReference_def]
  refine isAdmissibleLQGPolicy_mixtureKernel hα fun mode ↦ ?_
  exact isAdmissibleLQGPolicy_constGaussianKernel (fun t ↦ μMode t mode)
    (fun t ↦ laplaceCov (p t mode) (μMode t mode))
    fun t ↦ (posDef_laplaceCov (hprec t mode)).posSemidef

end GMMLaplace

/-! ### 2. Depth-Indexed Finite-Horizon Scenario Tree and Modified Backward Pass -/

/-- Node-stage data for a scenario tree node with `k` outgoing mode branches: linearized stage
dynamics `(A, B)`, quadratic stage costs `(Q, R)`, linear cost gradients `(q, r)`, disturbance
covariance `distCov`, KL weights `regWeight`, per-player simplex branching weights `alpha`, and
per-branch closed-loop Gaussian reference policy parameters `(refGain, refOffset, refCov)`. -/
@[ext]
structure ScenarioNodeData (ι : Type*) (nx : Type*) [Fintype nx] [DecidableEq nx]
    (m : ι → Type*) [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (k : ℕ) where
  /-- Disturbance covariance $\Sigma_d \succeq 0$. -/
  distCov : Matrix nx nx ℝ
  /-- Linearized state transition matrix $A$. -/
  A : Matrix nx nx ℝ
  /-- Linearized player control input matrices $B^i$. -/
  B : ∀ i, Matrix nx (m i) ℝ
  /-- Quadratic state cost matrices $Q^i$. -/
  Q : ι → Matrix nx nx ℝ
  /-- Quadratic control cost matrices $R^{ij}$. -/
  R : ι → ∀ j, Matrix (m j) (m j) ℝ
  /-- Linear state cost gradients $q^i$. -/
  q : ι → 𝔼 nx
  /-- Linear control cost gradients $r^{ij}$. -/
  r : ι → ∀ j, 𝔼 (m j)
  /-- Positive KL regularization weights $\lambda^i > 0$. -/
  regWeight : ι → ℝ
  /-- Branching mixture weights $w^{i,c}$ over child scenarios $c \in \mathrm{Fin}\,k$. -/
  alpha : ι → Fin k → ℝ
  /-- Per-branch closed-loop reference feedback gains $\tilde{K}^{i,c}$. -/
  refGain : ∀ i, Fin k → Matrix (m i) nx ℝ
  /-- Per-branch closed-loop reference affine offsets $\tilde{\kappa}^{i,c}$. -/
  refOffset : ∀ i, Fin k → 𝔼 (m i)
  /-- Per-branch reference covariances $\tilde{\Sigma}^{i,c}$. -/
  refCov : ∀ i, Fin k → Matrix (m i) (m i) ℝ

/-- Well-posedness conditions at a single scenario tree node: PSD disturbance and state costs, PSD
off-diagonal control costs, PD diagonal control costs, positive KL weights, PD per-branch
reference covariances, and simplex branching weights. -/
structure ScenarioNodeData.WellPosed {ι : Type*} [Fintype ι] {nx : Type*} [Fintype nx]
    [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] {k : ℕ}
    (data : ScenarioNodeData ι nx m k) : Prop where
  distCov_psd : data.distCov.PosSemidef
  Q_psd : ∀ i, (data.Q i).PosSemidef
  R_offDiag_psd : ∀ i j, j ≠ i → (data.R i j).PosSemidef
  R_diag_pd : ∀ i, (data.R i i).PosDef
  reg_pos : ∀ i, 0 < data.regWeight i
  refCov_pd : ∀ i c, (data.refCov i c).PosDef
  alpha_simplex : ∀ i, IsSimplexWeights (data.alpha i)

/-- Under `data.WellPosed`, every control cost matrix `data.R i j` is positive semidefinite. -/
theorem ScenarioNodeData.WellPosed.R_psd {ι : Type*} [Fintype ι] {nx : Type*} [Fintype nx]
    [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] {k : ℕ}
    {data : ScenarioNodeData ι nx m k} (hdata : data.WellPosed) (i j : ι) :
    (data.R i j).PosSemidef := by
  classical
  by_cases hij : j = i
  · subst hij; exact (hdata.R_diag_pd j).posSemidef
  · exact hdata.R_offDiag_psd i j hij

section StageGameBridge

variable {ι : Type*} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

/-- Single-stage `ClosedLoopKLLQGGame ι 0 nx m` associated with node parameters `data` and
closed-loop reference `(refG, refOff, refCov)`. -/
def ScenarioNodeData.toStageGame {k : ℕ} (data : ScenarioNodeData ι nx m k)
    (refG : ∀ i, Matrix (m i) nx ℝ) (refOff : ∀ i, 𝔼 (m i))
    (refCov : ∀ i, Matrix (m i) (m i) ℝ) : ClosedLoopKLLQGGame ι 0 nx m where
  initMean := 0
  initCov := 0
  distCov := data.distCov
  A _ := data.A
  B i _ := data.B i
  Q i _ := data.Q i
  R i j _ := data.R i j
  regWeight := data.regWeight
  refGain i _ := refG i
  refOffset i _ := refOff i
  refCov i _ := refCov i

@[simp] lemma ScenarioNodeData.toStageGame_distCov {k : ℕ} (d : ScenarioNodeData ι nx m k)
    (g : ∀ i, Matrix (m i) nx ℝ) (o : ∀ i, 𝔼 (m i)) (c : ∀ i, Matrix (m i) (m i) ℝ) :
    (d.toStageGame g o c).distCov = d.distCov := by rfl
@[simp] lemma ScenarioNodeData.toStageGame_A {k : ℕ} (d : ScenarioNodeData ι nx m k)
    (g : ∀ i, Matrix (m i) nx ℝ) (o : ∀ i, 𝔼 (m i)) (c : ∀ i, Matrix (m i) (m i) ℝ)
    (t : Fin 1) : (d.toStageGame g o c).A t = d.A := by rfl
@[simp] lemma ScenarioNodeData.toStageGame_B {k : ℕ} (d : ScenarioNodeData ι nx m k)
    (g : ∀ i, Matrix (m i) nx ℝ) (o : ∀ i, 𝔼 (m i)) (c : ∀ i, Matrix (m i) (m i) ℝ)
    (i : ι) (t : Fin 1) : (d.toStageGame g o c).B i t = d.B i := by rfl
@[simp] lemma ScenarioNodeData.toStageGame_Q {k : ℕ} (d : ScenarioNodeData ι nx m k)
    (g : ∀ i, Matrix (m i) nx ℝ) (o : ∀ i, 𝔼 (m i)) (c : ∀ i, Matrix (m i) (m i) ℝ)
    (i : ι) (t : Fin 1) : (d.toStageGame g o c).Q i t = d.Q i := by rfl
@[simp] lemma ScenarioNodeData.toStageGame_R {k : ℕ} (d : ScenarioNodeData ι nx m k)
    (g : ∀ i, Matrix (m i) nx ℝ) (o : ∀ i, 𝔼 (m i)) (c : ∀ i, Matrix (m i) (m i) ℝ)
    (i j : ι) (t : Fin 1) : (d.toStageGame g o c).R i j t = d.R i j := by rfl
@[simp] lemma ScenarioNodeData.toStageGame_regWeight {k : ℕ} (d : ScenarioNodeData ι nx m k)
    (g : ∀ i, Matrix (m i) nx ℝ) (o : ∀ i, 𝔼 (m i)) (c : ∀ i, Matrix (m i) (m i) ℝ) :
    (d.toStageGame g o c).regWeight = d.regWeight := by rfl
@[simp] lemma ScenarioNodeData.toStageGame_refGain {k : ℕ} (d : ScenarioNodeData ι nx m k)
    (g : ∀ i, Matrix (m i) nx ℝ) (o : ∀ i, 𝔼 (m i)) (c : ∀ i, Matrix (m i) (m i) ℝ)
    (i : ι) (t : Fin 1) : (d.toStageGame g o c).refGain i t = g i := by rfl
@[simp] lemma ScenarioNodeData.toStageGame_refOffset {k : ℕ} (d : ScenarioNodeData ι nx m k)
    (g : ∀ i, Matrix (m i) nx ℝ) (o : ∀ i, 𝔼 (m i)) (c : ∀ i, Matrix (m i) (m i) ℝ)
    (i : ι) (t : Fin 1) : (d.toStageGame g o c).refOffset i t = o i := by rfl
@[simp] lemma ScenarioNodeData.toStageGame_refCov {k : ℕ} (d : ScenarioNodeData ι nx m k)
    (g : ∀ i, Matrix (m i) nx ℝ) (o : ∀ i, 𝔼 (m i)) (c : ∀ i, Matrix (m i) (m i) ℝ)
    (i : ι) (t : Fin 1) : (d.toStageGame g o c).refCov i t = c i := by rfl

/-- Single-stage `InhomogeneousKLLQGGame ι 0 nx m` associated with node parameters `data`
(including first-order gradients `(q, r)`) and closed-loop reference `(refG, refOff, refCov)`. -/
def ScenarioNodeData.toInhomStageGame {k : ℕ} (data : ScenarioNodeData ι nx m k)
    (refG : ∀ i, Matrix (m i) nx ℝ) (refOff : ∀ i, 𝔼 (m i))
    (refCov : ∀ i, Matrix (m i) (m i) ℝ) : InhomogeneousKLLQGGame ι 0 nx m where
  toClosedLoopKLLQGGame := data.toStageGame refG refOff refCov
  dynDrift := 0
  q i _ := data.q i
  r i j _ := data.r i j
  c0 := 0

@[simp] lemma ScenarioNodeData.toInhomStageGame_toClosedLoop {k : ℕ}
    (d : ScenarioNodeData ι nx m k) (g : ∀ i, Matrix (m i) nx ℝ) (o : ∀ i, 𝔼 (m i))
    (c : ∀ i, Matrix (m i) (m i) ℝ) :
    (d.toInhomStageGame g o c).toClosedLoopKLLQGGame = d.toStageGame g o c := by rfl
@[simp] lemma ScenarioNodeData.toInhomStageGame_dynDrift {k : ℕ}
    (d : ScenarioNodeData ι nx m k) (g : ∀ i, Matrix (m i) nx ℝ) (o : ∀ i, 𝔼 (m i))
    (c : ∀ i, Matrix (m i) (m i) ℝ) : (d.toInhomStageGame g o c).dynDrift = 0 := by rfl
@[simp] lemma ScenarioNodeData.toInhomStageGame_q {k : ℕ} (d : ScenarioNodeData ι nx m k)
    (g : ∀ i, Matrix (m i) nx ℝ) (o : ∀ i, 𝔼 (m i)) (c : ∀ i, Matrix (m i) (m i) ℝ)
    (i : ι) (t : Fin 1) : (d.toInhomStageGame g o c).q i t = d.q i := by rfl
@[simp] lemma ScenarioNodeData.toInhomStageGame_r {k : ℕ} (d : ScenarioNodeData ι nx m k)
    (g : ∀ i, Matrix (m i) nx ℝ) (o : ∀ i, 𝔼 (m i)) (c : ∀ i, Matrix (m i) (m i) ℝ)
    (i j : ι) (t : Fin 1) : (d.toInhomStageGame g o c).r i j t = d.r i j := by rfl
@[simp] lemma ScenarioNodeData.toInhomStageGame_c0 {k : ℕ} (d : ScenarioNodeData ι nx m k)
    (g : ∀ i, Matrix (m i) nx ℝ) (o : ∀ i, 𝔼 (m i)) (c : ∀ i, Matrix (m i) (m i) ℝ) :
    (d.toInhomStageGame g o c).c0 = 0 := by rfl

/-- Well-posedness of the single-stage game `data.toStageGame refG refOff refCov`. -/
theorem ScenarioNodeData.WellPosed.toStageGame [Fintype ι] {k : ℕ}
    {data : ScenarioNodeData ι nx m k} (hdata : data.WellPosed)
    (refG : ∀ i, Matrix (m i) nx ℝ) (refOff : ∀ i, 𝔼 (m i))
    {refCov : ∀ i, Matrix (m i) (m i) ℝ} (href : ∀ i, (refCov i).PosDef) :
    (data.toStageGame refG refOff refCov).WellPosed where
  initCov_psd := Matrix.PosSemidef.zero
  distCov_psd := hdata.distCov_psd
  Q_psd i _ := hdata.Q_psd i
  R_offDiag_psd i j hij _ := hdata.R_offDiag_psd i j hij
  R_diag_pd i _ := hdata.R_diag_pd i
  reg_pos := hdata.reg_pos
  refCov_pd i _ := href i

/-- Simplex-weighted node aggregate reference gain $\sum_c w^{i,c} \tilde{K}^{i,c}$. -/
def aggRefGain {k : ℕ} (data : ScenarioNodeData ι nx m k) (i : ι) : Matrix (m i) nx ℝ :=
  ∑ c, data.alpha i c • data.refGain i c
lemma aggRefGain_def {k : ℕ} (data : ScenarioNodeData ι nx m k) (i : ι) :
    aggRefGain data i = ∑ c, data.alpha i c • data.refGain i c := by rfl

/-- Simplex-weighted node aggregate reference offset $\sum_c w^{i,c} \tilde{\kappa}^{i,c}$. -/
noncomputable def aggRefOffset {k : ℕ} (data : ScenarioNodeData ι nx m k) (i : ι) : 𝔼 (m i) :=
  ∑ c, data.alpha i c • data.refOffset i c
lemma aggRefOffset_def {k : ℕ} (data : ScenarioNodeData ι nx m k) (i : ι) :
    aggRefOffset data i = ∑ c, data.alpha i c • data.refOffset i c := by rfl

/-- Simplex-weighted node aggregate reference covariance $\sum_c w^{i,c} \tilde{\Sigma}^{i,c}$. -/
def aggRefCov {k : ℕ} (data : ScenarioNodeData ι nx m k) (i : ι) : Matrix (m i) (m i) ℝ :=
  ∑ c, data.alpha i c • data.refCov i c
lemma aggRefCov_def {k : ℕ} (data : ScenarioNodeData ι nx m k) (i : ι) :
    aggRefCov data i = ∑ c, data.alpha i c • data.refCov i c := by rfl

/-- Under `0 < k` and `data.WellPosed`, the convex-combination covariance `aggRefCov data i` is
positive definite. -/
theorem posDef_aggRefCov [Fintype ι] {k : ℕ} (hk : 0 < k) {data : ScenarioNodeData ι nx m k}
    (hdata : data.WellPosed) (i : ι) : (aggRefCov data i).PosDef := by
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hα := (isSimplexWeights_iff).mp (hdata.alpha_simplex i)
  have hc0 : ∃ c₀ : Fin k, 0 < data.alpha i c₀ := by
    by_contra hnone; push Not at hnone
    have hsum : ∑ c : Fin k, data.alpha i c ≤ 0 := Finset.sum_nonpos fun c _ ↦ hnone c
    linarith [hα.2]
  obtain ⟨c₀, hc₀⟩ := hc0
  rw [aggRefCov, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀)]
  exact ((hdata.refCov_pd i c₀).smul hc₀).add_posSemidef
    (Matrix.posSemidef_sum (Finset.univ.erase c₀) fun c _ ↦
      (hdata.refCov_pd i c).posSemidef.smul (hα.1 c))

section NodeOperators

variable [Fintype ι] [DecidableEq ι]

/-- Single-stage coupled Riccati linear operator at node `data` for continuation matrices `Znext`
and reference covariances `refCov`. -/
noncomputable def nodeRiccatiLin {k : ℕ} (data : ScenarioNodeData ι nx m k)
    (refCov : ∀ i, Matrix (m i) (m i) ℝ) (Znext : ι → Matrix nx nx ℝ) :
    (∀ j, 𝔼 (m j)) →ₗ[ℝ] (∀ i, 𝔼 (m i)) :=
  coupledRiccatiLin (data.toStageGame 0 0 refCov) 0 Znext
lemma nodeRiccatiLin_def {k : ℕ} (data : ScenarioNodeData ι nx m k)
    (refCov : ∀ i, Matrix (m i) (m i) ℝ) (Znext : ι → Matrix nx nx ℝ) :
    nodeRiccatiLin data refCov Znext =
      coupledRiccatiLin (data.toStageGame 0 0 refCov) 0 Znext := by rfl
@[simp] lemma nodeRiccatiLin_apply {k : ℕ} (data : ScenarioNodeData ι nx m k)
    (refCov : ∀ i, Matrix (m i) (m i) ℝ) (Znext : ι → Matrix nx nx ℝ)
    (v : ∀ j, 𝔼 (m j)) (i : ι) :
    nodeRiccatiLin data refCov Znext v i =
      (data.regWeight i • (refCov i)⁻¹ + data.R i i + (data.B i)ᵀ * Znext i * data.B i)ᴸ (v i) +
        ∑ j ∈ Finset.univ.erase i, ((data.B i)ᵀ * Znext i * data.B j)ᴸ (v j) := by
  simp [nodeRiccatiLin_def, coupledRiccatiLin_apply]

/-- Single-stage Riccati feedback gains at node `data` for continuation `Znext` and reference
`(refG, refCov)`. -/
noncomputable def nodeStageGain {k : ℕ} (data : ScenarioNodeData ι nx m k)
    (refG : ∀ i, Matrix (m i) nx ℝ) (refCov : ∀ i, Matrix (m i) (m i) ℝ)
    (Znext : ι → Matrix nx nx ℝ) : ∀ i, Matrix (m i) nx ℝ :=
  stageGain (data.toStageGame refG 0 refCov) 0 Znext
lemma nodeStageGain_def {k : ℕ} (data : ScenarioNodeData ι nx m k)
    (refG : ∀ i, Matrix (m i) nx ℝ) (refCov : ∀ i, Matrix (m i) (m i) ℝ)
    (Znext : ι → Matrix nx nx ℝ) :
    nodeStageGain data refG refCov Znext =
      stageGain (data.toStageGame refG 0 refCov) 0 Znext := by rfl

/-- Single-stage Riccati affine offsets at node `data` for continuation `(Znext, znext)`,
linear cost gradients `data.r`, and reference `(refOff, refCov)`. -/
noncomputable def nodeStageOffset {k : ℕ} (data : ScenarioNodeData ι nx m k)
    (refOff : ∀ i, 𝔼 (m i)) (refCov : ∀ i, Matrix (m i) (m i) ℝ)
    (Znext : ι → Matrix nx nx ℝ) (znext : ι → 𝔼 nx) : ∀ i, 𝔼 (m i) :=
  inhomStageOffset (data.toInhomStageGame 0 refOff refCov) 0 Znext znext
lemma nodeStageOffset_def {k : ℕ} (data : ScenarioNodeData ι nx m k)
    (refOff : ∀ i, 𝔼 (m i)) (refCov : ∀ i, Matrix (m i) (m i) ℝ)
    (Znext : ι → Matrix nx nx ℝ) (znext : ι → 𝔼 nx) :
    nodeStageOffset data refOff refCov Znext znext =
      inhomStageOffset (data.toInhomStageGame 0 refOff refCov) 0 Znext znext := by rfl

end NodeOperators

/-- Single-stage equilibrium Gaussian control covariance at node `data` for continuation matrix
`Znext` and reference covariance `refCov`. -/
noncomputable def branchGaussianCov {k : ℕ} (data : ScenarioNodeData ι nx m k)
    (refCov : ∀ i, Matrix (m i) (m i) ℝ) (Znext : Matrix nx nx ℝ) (i : ι) :
    Matrix (m i) (m i) ℝ :=
  eqCov (data.toStageGame 0 0 refCov) i 0 Znext
lemma branchGaussianCov_def {k : ℕ} (data : ScenarioNodeData ι nx m k)
    (refCov : ∀ i, Matrix (m i) (m i) ℝ) (Znext : Matrix nx nx ℝ) (i : ι) :
    branchGaussianCov data refCov Znext i =
      eqCov (data.toStageGame 0 0 refCov) i 0 Znext := by rfl

/-- Positive definiteness of `branchGaussianCov` under node well-posedness and
$Z_{\mathrm{next}} \succeq 0$. -/
theorem posDef_branchGaussianCov [Fintype ι] {k : ℕ} {data : ScenarioNodeData ι nx m k}
    (hdata : data.WellPosed) {refCov : ∀ i, Matrix (m i) (m i) ℝ}
    (href : ∀ i, (refCov i).PosDef) {Znext : Matrix nx nx ℝ} (hZ : Znext.PosSemidef) (i : ι) :
    (branchGaussianCov data refCov Znext i).PosDef := by
  rw [branchGaussianCov_def]
  exact posDef_eqCov (hdata.reg_pos i) (hdata.R_diag_pd i) (href i) hZ

end StageGameBridge

/-- Depth-indexed finite-horizon scenario tree: `leaf` represents a terminal node at depth `0`
and `branch hk data child` branches into `k > 0` depth-`d` scenario subtrees. -/
inductive ScenarioTree (ι : Type*) (nx : Type*) [Fintype nx] [DecidableEq nx]
    (m : ι → Type*) [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] : ℕ → Type _ where
  /-- Terminal leaf node at the end of the horizon (`Z = 0, z = 0`). -/
  | leaf : ScenarioTree ι nx m 0
  /-- Branch node at remaining horizon `d + 1` with `0 < k` child scenarios. -/
  | branch {d k : ℕ} (hk : 0 < k) (data : ScenarioNodeData ι nx m k)
      (child : Fin k → ScenarioTree ι nx m d) : ScenarioTree ι nx m (d + 1)

section TreeWellPosed

variable {ι : Type*} [Fintype ι] {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

/-- Recursive well-posedness of a `ScenarioTree`: every branch node in the tree satisfies
`ScenarioNodeData.WellPosed`. -/
def ScenarioTree.WellPosed : ∀ {d : ℕ}, ScenarioTree ι nx m d → Prop
  | 0, .leaf => True
  | _ + 1, .branch _ data child => data.WellPosed ∧ ∀ c, (child c).WellPosed
@[simp] lemma ScenarioTree.wellPosed_leaf :
    (ScenarioTree.leaf : ScenarioTree ι nx m 0).WellPosed ↔ True := by rfl
@[simp] lemma ScenarioTree.wellPosed_branch {d k : ℕ} (hk : 0 < k)
    (data : ScenarioNodeData ι nx m k) (child : Fin k → ScenarioTree ι nx m d) :
    (ScenarioTree.branch hk data child).WellPosed ↔
      data.WellPosed ∧ ∀ c, (child c).WellPosed := by rfl

end TreeWellPosed

section TreeBackwardPass

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

private noncomputable def nodeValueState :
    ∀ {d : ℕ}, ScenarioTree ι nx m d → (ι → Matrix nx nx ℝ) × (ι → 𝔼 nx)
  | 0, .leaf => (0, 0)
  | _ + 1, .branch _ data child =>
      let aggZ : ι → Matrix nx nx ℝ :=
        fun i ↦ ∑ c, data.alpha i c • (nodeValueState (child c)).1 i
      let aggz : ι → 𝔼 nx := fun i ↦ ∑ c, data.alpha i c • (nodeValueState (child c)).2 i
      let refG := aggRefGain data; let refOff := aggRefOffset data; let refC := aggRefCov data
      let Kagg := nodeStageGain data refG refC aggZ
      let κagg := nodeStageOffset data refOff refC aggZ aggz
      let Gagg := data.toInhomStageGame refG refOff refC
      (fun i ↦ stepZ Gagg.toClosedLoopKLLQGGame i 0 (aggZ i) Kagg,
        fun i ↦ inhomStepz Gagg i 0 (aggZ i) (aggz i) Kagg κagg)

/-- Recursive quadratic value matrices $Z^{i,n}$ computed in the scenario-tree backward pass. -/
noncomputable def nodeZ {d : ℕ} (t : ScenarioTree ι nx m d) : ι → Matrix nx nx ℝ :=
  (nodeValueState t).1

/-- Recursive linear value vectors $z^{i,n}$ computed in the scenario-tree backward pass. -/
noncomputable def nodez {d : ℕ} (t : ScenarioTree ι nx m d) : ι → 𝔼 nx :=
  (nodeValueState t).2

/-- Weighted child quadratic value matrix $Z_{t+1}^{i,n} = \sum_c w^{i,c} Z^{i,\mathrm{child}_c}$
at a scenario branch node. -/
noncomputable def aggZ {d k : ℕ} (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) (i : ι) : Matrix nx nx ℝ :=
  ∑ c, data.alpha i c • nodeZ (child c) i
lemma aggZ_def {d k : ℕ} (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) (i : ι) :
    aggZ data child i = ∑ c, data.alpha i c • nodeZ (child c) i := by rfl

/-- Weighted child linear value vector $z_{t+1}^{i,n} = \sum_c w^{i,c} z^{i,\mathrm{child}_c}$
at a scenario branch node. -/
noncomputable def aggz {d k : ℕ} (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) (i : ι) : 𝔼 nx :=
  ∑ c, data.alpha i c • nodez (child c) i
lemma aggz_def {d k : ℕ} (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) (i : ι) :
    aggz data child i = ∑ c, data.alpha i c • nodez (child c) i := by rfl

/-- Aggregate stage Riccati feedback gains $(K_{\mathrm{agg}}, \cdot)$ at a scenario branch node
using aggregated continuation `(aggZ, aggz)` and aggregated reference
`(aggRefGain, aggRefCov)`. -/
noncomputable def nodeAggGain {d k : ℕ} (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) : ∀ i, Matrix (m i) nx ℝ :=
  nodeStageGain data (aggRefGain data) (aggRefCov data) (aggZ data child)
lemma nodeAggGain_def {d k : ℕ} (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) :
    nodeAggGain data child =
      nodeStageGain data (aggRefGain data) (aggRefCov data) (aggZ data child) := by rfl

/-- Aggregate stage Riccati affine offsets $(\cdot, \kappa_{\mathrm{agg}})$ at a scenario branch
node using aggregated continuation `(aggZ, aggz)` and aggregated reference
`(aggRefOffset, aggRefCov)`. -/
noncomputable def nodeAggOffset {d k : ℕ} (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) : ∀ i, 𝔼 (m i) :=
  nodeStageOffset data (aggRefOffset data) (aggRefCov data) (aggZ data child) (aggz data child)
lemma nodeAggOffset_def {d k : ℕ} (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) :
    nodeAggOffset data child = nodeStageOffset data (aggRefOffset data) (aggRefCov data)
      (aggZ data child) (aggz data child) := by rfl

@[simp] lemma nodeZ_leaf (i : ι) :
    nodeZ (ScenarioTree.leaf : ScenarioTree ι nx m 0) i = 0 := by rfl
@[simp] lemma nodez_leaf (i : ι) :
    nodez (ScenarioTree.leaf : ScenarioTree ι nx m 0) i = 0 := by rfl
@[simp] lemma nodeZ_branch {d k : ℕ} (hk : 0 < k) (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) (i : ι) :
    nodeZ (ScenarioTree.branch hk data child) i =
      stepZ (data.toStageGame (aggRefGain data) (aggRefOffset data) (aggRefCov data))
        i 0 (aggZ data child i) (nodeAggGain data child) := by rfl
@[simp] lemma nodez_branch {d k : ℕ} (hk : 0 < k) (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) (i : ι) :
    nodez (ScenarioTree.branch hk data child) i =
      inhomStepz (data.toInhomStageGame (aggRefGain data) (aggRefOffset data) (aggRefCov data))
        i 0 (aggZ data child i) (aggz data child i)
        (nodeAggGain data child) (nodeAggOffset data child) := by rfl

/-- Per-branch feedback gain $K^{i,c}$ computed from child `c`'s continuation `nodeZ (child c)`
and branch `c`'s reference parameters. -/
noncomputable def branchGain {d k : ℕ} (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) (c : Fin k) : ∀ i, Matrix (m i) nx ℝ :=
  nodeStageGain data (fun j ↦ data.refGain j c) (fun j ↦ data.refCov j c) (nodeZ (child c))
lemma branchGain_def {d k : ℕ} (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) (c : Fin k) :
    branchGain data child c = nodeStageGain data (fun j ↦ data.refGain j c)
      (fun j ↦ data.refCov j c) (nodeZ (child c)) := by rfl

/-- Per-branch affine offset $\kappa^{i,c}$ computed from child `c`'s continuation
`(nodeZ (child c), nodez (child c))` and branch `c`'s reference parameters. -/
noncomputable def branchOffset {d k : ℕ} (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) (c : Fin k) : ∀ i, 𝔼 (m i) :=
  nodeStageOffset data (fun j ↦ data.refOffset j c) (fun j ↦ data.refCov j c)
    (nodeZ (child c)) (nodez (child c))
lemma branchOffset_def {d k : ℕ} (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) (c : Fin k) :
    branchOffset data child c = nodeStageOffset data (fun j ↦ data.refOffset j c)
      (fun j ↦ data.refCov j c) (nodeZ (child c)) (nodez (child c)) := by rfl

/-- Per-branch Gaussian policy covariance $\Sigma^{i,c}$ computed from child `c`'s continuation
`nodeZ (child c) i` and branch `c`'s reference covariance `data.refCov i c`. -/
noncomputable def branchCov {d k : ℕ} (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) (c : Fin k) (i : ι) : Matrix (m i) (m i) ℝ :=
  branchGaussianCov data (fun j ↦ data.refCov j c) (nodeZ (child c) i) i
lemma branchCov_def {d k : ℕ} (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) (c : Fin k) (i : ι) :
    branchCov data child c i =
      branchGaussianCov data (fun j ↦ data.refCov j c) (nodeZ (child c) i) i := by rfl

/-- Per-branch Gaussian feedback policy component
$\mathcal{N}(-K^{i,c} x - \kappa^{i,c}, \Sigma^{i,c})$ for child branch `c` at a scenario node. -/
noncomputable def branchGaussianPolicy {d k : ℕ} (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) (c : Fin k) (i : ι) : Kernel (𝔼 nx) (𝔼 (m i)) :=
  affineGaussianKernel (branchGain data child c i) (branchOffset data child c i)
    (branchCov data child c i)
lemma branchGaussianPolicy_def {d k : ℕ} (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) (c : Fin k) (i : ι) :
    branchGaussianPolicy data child c i = affineGaussianKernel (branchGain data child c i)
      (branchOffset data child c i) (branchCov data child c i) := by rfl
@[simp] lemma branchGaussianPolicy_apply {d k : ℕ} (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) (c : Fin k) (i : ι) (x : 𝔼 nx) :
    branchGaussianPolicy data child c i x =
      multivariateGaussian (-(branchGain data child c i)ᴸ x - branchOffset data child c i)
        (branchCov data child c i) := by
  rw [branchGaussianPolicy_def data, affineGaussianKernel_apply]

/-- Multi-modal GMM approximate FBNE feedback policy $\pi^{i,n,*}(\cdot \mid x) =
\sum_{c} w^{i,c} \mathcal{N}(-K^{i,c} x - \kappa^{i,c}, \Sigma^{i,c})$ at a non-leaf node. -/
noncomputable def nodeGMMPolicy {d k : ℕ} (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) (i : ι) : Kernel (𝔼 nx) (𝔼 (m i)) :=
  mixtureKernel (data.alpha i) fun c ↦ branchGaussianPolicy data child c i
lemma nodeGMMPolicy_def {d k : ℕ} (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) (i : ι) :
    nodeGMMPolicy data child i =
      mixtureKernel (data.alpha i) fun c ↦ branchGaussianPolicy data child c i := by rfl
@[simp] lemma nodeGMMPolicy_apply {d k : ℕ} (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) (i : ι) (x : 𝔼 nx) :
    nodeGMMPolicy data child i x =
      ∑ c, ENNReal.ofReal (data.alpha i c) • branchGaussianPolicy data child c i x := by
  rw [nodeGMMPolicy_def data, mixtureKernel_apply]

/-- Receding-horizon root GMM feedback policy $\pi^{i,r,*}(\cdot \mid x)$ extracted from the root
of any non-leaf `ScenarioTree ι nx m (d + 1)`. -/
noncomputable def recedingHorizonRootPolicy :
    ∀ {d : ℕ}, ScenarioTree ι nx m (d + 1) → (i : ι) → Kernel (𝔼 nx) (𝔼 (m i))
  | _, .branch _ data child, i => nodeGMMPolicy data child i
@[simp] lemma recedingHorizonRootPolicy_branch {d k : ℕ} (hk : 0 < k)
    (data : ScenarioNodeData ι nx m k) (child : Fin k → ScenarioTree ι nx m d) (i : ι) :
    recedingHorizonRootPolicy (ScenarioTree.branch hk data child) i =
      nodeGMMPolicy data child i := by rfl

/-- Under `ScenarioTree.WellPosed`, every backward-pass quadratic value matrix `nodeZ t i` is
positive semidefinite. -/
theorem posSemidef_nodeZ : ∀ {d : ℕ} {t : ScenarioTree ι nx m d}, t.WellPosed → ∀ i,
    (nodeZ t i).PosSemidef
  | 0, .leaf, _, i => by simp [Matrix.PosSemidef.zero]
  | _ + 1, .branch hk data child, ht, i => by
      rw [ScenarioTree.wellPosed_branch] at ht
      obtain ⟨hdata, hchild⟩ := ht; rw [nodeZ_branch]
      have hagg : (aggZ data child i).PosSemidef := by
        rw [aggZ]
        exact Matrix.posSemidef_sum Finset.univ fun c _ ↦ (posSemidef_nodeZ (hchild c) i).smul
          (((isSimplexWeights_iff).mp (hdata.alpha_simplex i)).1 c)
      exact posSemidef_stepZ (hdata.toStageGame (aggRefGain data) (aggRefOffset data)
        (fun j ↦ posDef_aggRefCov hk hdata j)) i 0 hagg (nodeAggGain data child)

/-- Under `ScenarioTree.WellPosed`, every per-branch equilibrium control covariance
`branchCov data child c i` is positive definite. -/
theorem posDef_branchCov {d k : ℕ} {data : ScenarioNodeData ι nx m k}
    {child : Fin k → ScenarioTree ι nx m d} (hdata : data.WellPosed)
    (hchild : ∀ c, (child c).WellPosed) (c : Fin k) (i : ι) :
    (branchCov data child c i).PosDef :=
  posDef_branchGaussianCov hdata (fun j ↦ hdata.refCov_pd j c) (posSemidef_nodeZ (hchild c) i) i

/-- Every per-branch Gaussian feedback policy component `branchGaussianPolicy data child c i` is a
Markov kernel. -/
instance instIsMarkovKernelBranchGaussianPolicy {d k : ℕ} (data : ScenarioNodeData ι nx m k)
    (child : Fin k → ScenarioTree ι nx m d) (c : Fin k) (i : ι) :
    IsMarkovKernel (branchGaussianPolicy data child c i) := by
  rw [branchGaussianPolicy_def]; infer_instance

/-- At every well-posed branch node, the GMM feedback policy `nodeGMMPolicy data child i` is a
Markov kernel. -/
theorem isMarkovKernel_nodeGMMPolicy {d k : ℕ} {data : ScenarioNodeData ι nx m k}
    (hdata : data.WellPosed) (child : Fin k → ScenarioTree ι nx m d) (i : ι) :
    IsMarkovKernel (nodeGMMPolicy data child i) := by
  rw [nodeGMMPolicy_def]; exact isMarkovKernel_mixtureKernel (hdata.alpha_simplex i) _

/-- For every well-posed non-leaf scenario tree `t : ScenarioTree ι nx m (d + 1)`, the receding-
horizon root policy `recedingHorizonRootPolicy t i` is a Markov kernel. -/
theorem isMarkovKernel_recedingHorizonRootPolicy {d : ℕ} {t : ScenarioTree ι nx m (d + 1)}
    (ht : t.WellPosed) (i : ι) : IsMarkovKernel (recedingHorizonRootPolicy t i) := by
  cases t with
  | branch _ _ child =>
      rw [ScenarioTree.wellPosed_branch] at ht; rw [recedingHorizonRootPolicy_branch]
      exact isMarkovKernel_nodeGMMPolicy ht.1 child i

end TreeBackwardPass

/-! ### 3. Linear-Chain Equivalence to Single-Trajectory KL-LQG Riccati Recursion -/

section LinearChainDefs

variable {ι : Type*} {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

/-- Stage-`t` single-branch (`k = 1`, weight `1`) `ScenarioNodeData` extracted from a
single-trajectory `ClosedLoopKLLQGGame`. -/
def closedLoopStageNodeData (G : ClosedLoopKLLQGGame ι T nx m) (t : Fin (T + 1)) :
    ScenarioNodeData ι nx m 1 where
  distCov := G.distCov
  A := G.A t
  B i := G.B i t
  Q i := G.Q i t
  R i j := G.R i j t
  q := 0
  r := 0
  regWeight := G.regWeight
  alpha _ _ := 1
  refGain i _ := G.refGain i t
  refOffset i _ := G.refOffset i t
  refCov i _ := G.refCov i t

@[simp] lemma closedLoopStageNodeData_distCov (G : ClosedLoopKLLQGGame ι T nx m)
    (t : Fin (T + 1)) : (closedLoopStageNodeData G t).distCov = G.distCov := by rfl
@[simp] lemma closedLoopStageNodeData_A (G : ClosedLoopKLLQGGame ι T nx m)
    (t : Fin (T + 1)) : (closedLoopStageNodeData G t).A = G.A t := by rfl
@[simp] lemma closedLoopStageNodeData_B (G : ClosedLoopKLLQGGame ι T nx m)
    (t : Fin (T + 1)) (i : ι) : (closedLoopStageNodeData G t).B i = G.B i t := by rfl
@[simp] lemma closedLoopStageNodeData_Q (G : ClosedLoopKLLQGGame ι T nx m)
    (t : Fin (T + 1)) (i : ι) : (closedLoopStageNodeData G t).Q i = G.Q i t := by rfl
@[simp] lemma closedLoopStageNodeData_R (G : ClosedLoopKLLQGGame ι T nx m)
    (t : Fin (T + 1)) (i j : ι) : (closedLoopStageNodeData G t).R i j = G.R i j t := by rfl
@[simp] lemma closedLoopStageNodeData_q (G : ClosedLoopKLLQGGame ι T nx m)
    (t : Fin (T + 1)) : (closedLoopStageNodeData G t).q = 0 := by rfl
@[simp] lemma closedLoopStageNodeData_r (G : ClosedLoopKLLQGGame ι T nx m)
    (t : Fin (T + 1)) : (closedLoopStageNodeData G t).r = 0 := by rfl
@[simp] lemma closedLoopStageNodeData_regWeight (G : ClosedLoopKLLQGGame ι T nx m)
    (t : Fin (T + 1)) : (closedLoopStageNodeData G t).regWeight = G.regWeight := by rfl
@[simp] lemma closedLoopStageNodeData_alpha (G : ClosedLoopKLLQGGame ι T nx m)
    (t : Fin (T + 1)) (i : ι) (c : Fin 1) : (closedLoopStageNodeData G t).alpha i c = 1 := by rfl
@[simp] lemma closedLoopStageNodeData_refGain (G : ClosedLoopKLLQGGame ι T nx m)
    (t : Fin (T + 1)) (i : ι) (c : Fin 1) :
    (closedLoopStageNodeData G t).refGain i c = G.refGain i t := by rfl
@[simp] lemma closedLoopStageNodeData_refOffset (G : ClosedLoopKLLQGGame ι T nx m)
    (t : Fin (T + 1)) (i : ι) (c : Fin 1) :
    (closedLoopStageNodeData G t).refOffset i c = G.refOffset i t := by rfl
@[simp] lemma closedLoopStageNodeData_refCov (G : ClosedLoopKLLQGGame ι T nx m)
    (t : Fin (T + 1)) (i : ι) (c : Fin 1) :
    (closedLoopStageNodeData G t).refCov i c = G.refCov i t := by rfl

/-- Linear-chain scenario tree of depth `d ≤ T + 1` embedding stages `T + 1 - d, …, T` of a
`ClosedLoopKLLQGGame`. -/
def ofClosedLoopGameFrom (G : ClosedLoopKLLQGGame ι T nx m) :
    (d : ℕ) → d ≤ T + 1 → ScenarioTree ι nx m d
  | 0, _ => .leaf
  | d + 1, hd =>
      let t : Fin (T + 1) := ⟨T - d, by omega⟩
      .branch Nat.zero_lt_one (closedLoopStageNodeData G t)
        fun _ ↦ ofClosedLoopGameFrom G d (Nat.le_of_succ_le hd)
@[simp] lemma ofClosedLoopGameFrom_zero (G : ClosedLoopKLLQGGame ι T nx m) (h0 : 0 ≤ T + 1) :
    ofClosedLoopGameFrom G 0 h0 = ScenarioTree.leaf := by rfl
@[simp] lemma ofClosedLoopGameFrom_succ (G : ClosedLoopKLLQGGame ι T nx m) (d : ℕ)
    (hd : d + 1 ≤ T + 1) :
    ofClosedLoopGameFrom G (d + 1) hd =
      ScenarioTree.branch Nat.zero_lt_one (closedLoopStageNodeData G ⟨T - d, by omega⟩)
        fun _ ↦ ofClosedLoopGameFrom G d (Nat.le_of_succ_le hd) := by rfl

/-- Linear-chain scenario tree rooted at stage `s : Fin (T + 2)` of depth `T + 1 - s`. -/
def ofClosedLoopGame (G : ClosedLoopKLLQGGame ι T nx m) (s : Fin (T + 2)) :
    ScenarioTree ι nx m (T + 1 - s) :=
  ofClosedLoopGameFrom G (T + 1 - s) (Nat.sub_le _ _)
lemma ofClosedLoopGame_def (G : ClosedLoopKLLQGGame ι T nx m) (s : Fin (T + 2)) :
    ofClosedLoopGame G s = ofClosedLoopGameFrom G (T + 1 - s) (Nat.sub_le _ _) := by rfl

private lemma aggRefGain_closedLoopStage (G : ClosedLoopKLLQGGame ι T nx m) (t : Fin (T + 1)) :
    aggRefGain (closedLoopStageNodeData G t) = fun i ↦ G.refGain i t := by
  funext i; simp [aggRefGain]
private lemma aggRefOffset_closedLoopStage (G : ClosedLoopKLLQGGame ι T nx m) (t : Fin (T + 1)) :
    aggRefOffset (closedLoopStageNodeData G t) = fun i ↦ G.refOffset i t := by
  funext i; simp [aggRefOffset]
private lemma aggRefCov_closedLoopStage (G : ClosedLoopKLLQGGame ι T nx m) (t : Fin (T + 1)) :
    aggRefCov (closedLoopStageNodeData G t) = fun i ↦ G.refCov i t := by
  funext i; simp [aggRefCov]

end LinearChainDefs

section LinearChainNoDecEq

variable {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

/-- Well-posedness of `closedLoopStageNodeData G t` under `G.WellPosed`. -/
theorem closedLoopStageNodeData_wellPosed {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed)
    (t : Fin (T + 1)) : (closedLoopStageNodeData G t).WellPosed where
  distCov_psd := hG.distCov_psd
  Q_psd i := hG.Q_psd i t
  R_offDiag_psd i j hij := hG.R_offDiag_psd i j hij t
  R_diag_pd i := hG.R_diag_pd i t
  reg_pos := hG.reg_pos
  refCov_pd i _ := hG.refCov_pd i t
  alpha_simplex _ := by rw [isSimplexWeights_iff]; exact ⟨fun _ ↦ zero_le_one, by simp⟩

/-- Well-posedness of `ofClosedLoopGameFrom G d hd` under `G.WellPosed`. -/
theorem wellPosed_ofClosedLoopGameFrom {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed) :
    ∀ (d : ℕ) (hd : d ≤ T + 1), (ofClosedLoopGameFrom G d hd).WellPosed
  | 0, _ => by rw [ofClosedLoopGameFrom]; exact trivial
  | d + 1, hd => by
      rw [ofClosedLoopGameFrom, ScenarioTree.wellPosed_branch]
      exact ⟨closedLoopStageNodeData_wellPosed hG _,
        fun _ ↦ wellPosed_ofClosedLoopGameFrom hG d (Nat.le_of_succ_le hd)⟩

/-- Well-posedness of `ofClosedLoopGame G s` under `G.WellPosed`. -/
theorem wellPosed_ofClosedLoopGame {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed)
    (s : Fin (T + 2)) : (ofClosedLoopGame G s).WellPosed :=
  wellPosed_ofClosedLoopGameFrom hG (T + 1 - s) (Nat.sub_le _ _)

private lemma stepZ_closedLoopStage (G : ClosedLoopKLLQGGame ι T nx m) (i : ι)
    (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ) (K : ∀ j, Matrix (m j) nx ℝ) :
    stepZ ((closedLoopStageNodeData G t).toStageGame
        (fun j ↦ G.refGain j t) (fun j ↦ G.refOffset j t) (fun j ↦ G.refCov j t))
        i 0 Znext K = stepZ G i t Znext K := by
  simp [stepZ_def, closedLoopA_def]

private lemma stepz_closedLoopStage (G : ClosedLoopKLLQGGame ι T nx m) (i : ι)
    (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx)
    (K : ∀ j, Matrix (m j) nx ℝ) (κ : ∀ j, 𝔼 (m j)) :
    inhomStepz ((closedLoopStageNodeData G t).toInhomStageGame
        (fun j ↦ G.refGain j t) (fun j ↦ G.refOffset j t) (fun j ↦ G.refCov j t))
        i 0 Znext znext K κ = stepz G i t Znext znext K κ := by
  rw [inhomStepz_eq_stepz_of_zero i 0 Znext znext K κ rfl rfl (fun _ ↦ rfl)]
  simp [stepz_def, closedLoopA_def, closedLoopDrift_def]

end LinearChainNoDecEq

section LinearChainDecEq

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

private lemma nodeStageGain_closedLoopStage (G : ClosedLoopKLLQGGame ι T nx m)
    (t : Fin (T + 1)) {Znext : ι → Matrix nx nx ℝ}
    (hbij : Function.Bijective (coupledRiccatiLin G t Znext)) :
    nodeStageGain (closedLoopStageNodeData G t) (fun i ↦ G.refGain i t)
      (fun i ↦ G.refCov i t) Znext = stageGain G t Znext := by
  let G0 := (closedLoopStageNodeData G t).toStageGame (fun i ↦ G.refGain i t) 0
    (fun i ↦ G.refCov i t)
  have hLin : coupledRiccatiLin G0 0 Znext = coupledRiccatiLin G t Znext := by
    ext v i; simp [G0, coupledRiccatiLin_apply]
  have hbij0 : Function.Bijective (coupledRiccatiLin G0 0 Znext) := by rwa [hLin]
  have hsol0 := (isStageRiccatiSolution_iff_coupledRiccatiLin G0 0 Znext 0 _ _).mp
    (isStageRiccatiSolution_stageGain_stageOffset 0 hbij0)
  have hsolG := (isStageRiccatiSolution_iff_coupledRiccatiLin G t Znext 0 _ _).mp
    (isStageRiccatiSolution_stageGain_stageOffset 0 hbij)
  funext j
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  have h1 := hsol0.1 x
  have h2 := hsolG.1 x
  simp only [G0, ScenarioNodeData.toStageGame_B, ScenarioNodeData.toStageGame_A,
    ScenarioNodeData.toStageGame_regWeight, ScenarioNodeData.toStageGame_refCov,
    ScenarioNodeData.toStageGame_refGain, closedLoopStageNodeData_B, closedLoopStageNodeData_A,
    closedLoopStageNodeData_regWeight] at h1
  rw [hLin] at h1
  exact congr_fun (hbij.injective (h1.trans h2.symm)) j

private lemma nodeStageOffset_closedLoopStage (G : ClosedLoopKLLQGGame ι T nx m)
    (t : Fin (T + 1)) {Znext : ι → Matrix nx nx ℝ} (znext : ι → 𝔼 nx)
    (hbij : Function.Bijective (coupledRiccatiLin G t Znext)) :
    nodeStageOffset (closedLoopStageNodeData G t) (fun i ↦ G.refOffset i t)
      (fun i ↦ G.refCov i t) Znext znext = stageOffset G t Znext znext := by
  let G0 := (closedLoopStageNodeData G t).toInhomStageGame 0 (fun i ↦ G.refOffset i t)
    (fun i ↦ G.refCov i t)
  have hLin : coupledRiccatiLin G0.toClosedLoopKLLQGGame 0 Znext = coupledRiccatiLin G t Znext := by
    ext v i; simp [G0, coupledRiccatiLin_apply]
  have hbij0 : Function.Bijective (coupledRiccatiLin G0.toClosedLoopKLLQGGame 0 Znext) := by
    rwa [hLin]
  rw [nodeStageOffset, inhomStageOffset_eq_stageOffset_of_zero (G := G0) znext hbij0 rfl
    (fun _ ↦ rfl)]
  have hsol0 := (isStageRiccatiSolution_iff_coupledRiccatiLin G0.toClosedLoopKLLQGGame 0 Znext
    znext _ _).mp (isStageRiccatiSolution_stageGain_stageOffset znext hbij0)
  have hsolG := (isStageRiccatiSolution_iff_coupledRiccatiLin G t Znext znext _ _).mp
    (isStageRiccatiSolution_stageGain_stageOffset znext hbij)
  have h2 : (coupledRiccatiLin G t Znext) (stageOffset G0.toClosedLoopKLLQGGame 0 Znext znext) =
      fun i ↦ (G.B i t)ᵀᴸ (znext i) + G.regWeight i • (G.refCov i t)⁻¹ᴸ (G.refOffset i t) := by
    rw [← hLin, hsol0.2]; funext i; simp [G0]
  exact hbij.injective (h2.trans hsolG.2.symm)

/-- Under `G.HasUniqueRiccatiSolution`, `nodeZ` and `nodez` on `ofClosedLoopGameFrom G d hd`
match `riccatiZ G` and `riccatiz G` at index `T + 1 - d`. -/
theorem nodeZ_nodez_ofClosedLoopGameFrom {G : ClosedLoopKLLQGGame ι T nx m}
    (hsol : G.HasUniqueRiccatiSolution) :
    ∀ (d : ℕ) (hd : d ≤ T + 1),
      nodeZ (ofClosedLoopGameFrom G d hd) = riccatiZ G ⟨T + 1 - d, by omega⟩ ∧
      nodez (ofClosedLoopGameFrom G d hd) = riccatiz G ⟨T + 1 - d, by omega⟩
  | 0, _ => by
      have hs : (⟨T + 1 - 0, by omega⟩ : Fin (T + 2)) = Fin.last (T + 1) := by ext; simp
      exact ⟨funext fun i ↦ by rw [hs, riccatiZ_last]; rfl,
        funext fun i ↦ by rw [hs, riccatiz_last]; rfl⟩
  | d + 1, hd => by
      let t : Fin (T + 1) := ⟨T - d, by omega⟩
      have hsucc : (⟨T + 1 - d, by omega⟩ : Fin (T + 2)) = t.succ := by ext; simp [t]; omega
      have hcast : (⟨T + 1 - (d + 1), by omega⟩ : Fin (T + 2)) = t.castSucc := by ext; simp [t]
      obtain ⟨ihZ, ihz⟩ := nodeZ_nodez_ofClosedLoopGameFrom hsol d (Nat.le_of_succ_le hd)
      rw [hsucc] at ihZ ihz
      have haggZ : aggZ (closedLoopStageNodeData G t)
          (fun _ ↦ ofClosedLoopGameFrom G d (Nat.le_of_succ_le hd)) = riccatiZ G t.succ := by
        funext i; simp [aggZ, ihZ]
      have haggz : aggz (closedLoopStageNodeData G t)
          (fun _ ↦ ofClosedLoopGameFrom G d (Nat.le_of_succ_le hd)) = riccatiz G t.succ := by
        funext i; simp [aggz, ihz]
      have hbij := (ClosedLoopKLLQGGame.hasUniqueRiccatiSolution_iff.mp hsol) t
      have hK : nodeAggGain (closedLoopStageNodeData G t)
          (fun _ ↦ ofClosedLoopGameFrom G d (Nat.le_of_succ_le hd)) = riccatiGain G t := by
        rw [nodeAggGain, aggRefGain_closedLoopStage, aggRefCov_closedLoopStage, haggZ,
          riccatiGain_def]; exact nodeStageGain_closedLoopStage G t hbij
      have hκ : nodeAggOffset (closedLoopStageNodeData G t)
          (fun _ ↦ ofClosedLoopGameFrom G d (Nat.le_of_succ_le hd)) = riccatiOffset G t := by
        rw [nodeAggOffset, aggRefOffset_closedLoopStage, aggRefCov_closedLoopStage, haggZ, haggz,
          riccatiOffset_def]; exact nodeStageOffset_closedLoopStage G t (riccatiz G t.succ) hbij
      refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
      · rw [hcast, riccatiZ_castSucc]
        change nodeZ (ScenarioTree.branch Nat.zero_lt_one (closedLoopStageNodeData G t)
          (fun _ ↦ ofClosedLoopGameFrom G d (Nat.le_of_succ_le hd))) i = _
        rw [nodeZ_branch, aggRefGain_closedLoopStage, aggRefOffset_closedLoopStage,
          aggRefCov_closedLoopStage, haggZ, hK]
        exact stepZ_closedLoopStage G i t (riccatiZ G t.succ i) (riccatiGain G t)
      · rw [hcast, riccatiz_castSucc]
        change nodez (ScenarioTree.branch Nat.zero_lt_one (closedLoopStageNodeData G t)
          (fun _ ↦ ofClosedLoopGameFrom G d (Nat.le_of_succ_le hd))) i = _
        rw [nodez_branch, aggRefGain_closedLoopStage, aggRefOffset_closedLoopStage,
          aggRefCov_closedLoopStage, haggZ, haggz, hK, hκ]
        exact stepz_closedLoopStage G i t (riccatiZ G t.succ i) (riccatiz G t.succ i)
          (riccatiGain G t) (riccatiOffset G t)

private lemma nodeZ_nodez_ofClosedLoopGame {G : ClosedLoopKLLQGGame ι T nx m}
    (hsol : G.HasUniqueRiccatiSolution) (s : Fin (T + 2)) :
    nodeZ (ofClosedLoopGame G s) = riccatiZ G s ∧
      nodez (ofClosedLoopGame G s) = riccatiz G s := by
  have hs_le : (s : ℕ) ≤ T + 1 := Nat.lt_succ_iff.mp s.isLt
  have hs : (⟨T + 1 - (T + 1 - (s : ℕ)), by omega⟩ : Fin (T + 2)) = s := by
    ext; simp only []; omega
  simpa only [ofClosedLoopGame, hs] using
    nodeZ_nodez_ofClosedLoopGameFrom hsol (T + 1 - s) (Nat.sub_le _ _)

/-- **Linear-chain quadratic value equivalence**: under `G.HasUniqueRiccatiSolution`, `nodeZ` of
`ofClosedLoopGame G s` equals `riccatiZ G s` at every stage `s : Fin (T + 2)`. -/
theorem nodeZ_ofClosedLoopGame {G : ClosedLoopKLLQGGame ι T nx m}
    (hsol : G.HasUniqueRiccatiSolution) (s : Fin (T + 2)) :
    nodeZ (ofClosedLoopGame G s) = riccatiZ G s := (nodeZ_nodez_ofClosedLoopGame hsol s).1

/-- **Linear-chain linear value equivalence**: under `G.HasUniqueRiccatiSolution`, `nodez` of
`ofClosedLoopGame G s` equals `riccatiz G s` at every stage `s : Fin (T + 2)`. -/
theorem nodez_ofClosedLoopGame {G : ClosedLoopKLLQGGame ι T nx m}
    (hsol : G.HasUniqueRiccatiSolution) (s : Fin (T + 2)) :
    nodez (ofClosedLoopGame G s) = riccatiz G s := (nodeZ_nodez_ofClosedLoopGame hsol s).2

private lemma nodeGMMPolicy_closedLoop_core {G : ClosedLoopKLLQGGame ι T nx m}
    (hsol : G.HasUniqueRiccatiSolution) (t : Fin (T + 1)) (d : ℕ)
    (child : Fin 1 → ScenarioTree ι nx m d) (hZ : nodeZ (child 0) = riccatiZ G t.succ)
    (hz : nodez (child 0) = riccatiz G t.succ) (i : ι) :
    nodeGMMPolicy (closedLoopStageNodeData G t) child i = riccatiPolicy G i t := by
  have hbij := (ClosedLoopKLLQGGame.hasUniqueRiccatiSolution_iff.mp hsol) t
  have hK : branchGain (closedLoopStageNodeData G t) child 0 = riccatiGain G t := by
    rw [branchGain, hZ, riccatiGain_def]; exact nodeStageGain_closedLoopStage G t hbij
  have hκ : branchOffset (closedLoopStageNodeData G t) child 0 = riccatiOffset G t := by
    rw [branchOffset, hZ, hz, riccatiOffset_def]
    exact nodeStageOffset_closedLoopStage G t (riccatiz G t.succ) hbij
  have hcov : branchCov (closedLoopStageNodeData G t) child 0 i = riccatiCov G t i := by
    simp [branchCov, branchGaussianCov_def, eqCov_def, playerControlHessian_def, hZ, riccatiCov_def]
  ext x s hs
  simp only [nodeGMMPolicy_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    closedLoopStageNodeData_alpha, ENNReal.ofReal_one, one_smul, branchGaussianPolicy_apply, hK,
    hκ, hcov, riccatiPolicy_apply]

/-- **Linear-chain policy equivalence at stage `t`**: for any stage `t : Fin (T + 1)`, the node
GMM policy `nodeGMMPolicy` of the linear-chain branch at stage `t` coincides with `riccatiPolicy G
i t`. -/
theorem nodeGMMPolicy_closedLoopStage {G : ClosedLoopKLLQGGame ι T nx m}
    (hsol : G.HasUniqueRiccatiSolution) (t : Fin (T + 1)) (i : ι) :
    nodeGMMPolicy (closedLoopStageNodeData G t) (fun _ ↦ ofClosedLoopGame G t.succ) i =
      riccatiPolicy G i t :=
  nodeGMMPolicy_closedLoop_core hsol t _ _ (nodeZ_ofClosedLoopGame hsol t.succ)
    (nodez_ofClosedLoopGame hsol t.succ) i

/-- **Linear-chain policy equivalence at any remaining horizon**: for every `t : Fin (T + 1)`,
`recedingHorizonRootPolicy` on the depth-`(T - t + 1)` linear chain equals `riccatiPolicy G i t`.
-/
theorem recedingHorizonRootPolicy_ofClosedLoopGameFrom {G : ClosedLoopKLLQGGame ι T nx m}
    (hsol : G.HasUniqueRiccatiSolution) (t : Fin (T + 1)) (i : ι) :
    recedingHorizonRootPolicy (ofClosedLoopGameFrom G (T - t + 1) (by omega)) i =
      riccatiPolicy G i t := by
  have ht_le : (t : ℕ) ≤ T := Nat.lt_succ_iff.mp t.isLt
  have ht_eq : (⟨T - (T - (t : ℕ)), by omega⟩ : Fin (T + 1)) = t := by ext; simp only []; omega
  have hsucc : (⟨T + 1 - (T - (t : ℕ)), by omega⟩ : Fin (T + 2)) = t.succ := by
    ext; simp only [Fin.val_succ]; omega
  have hsub := nodeZ_nodez_ofClosedLoopGameFrom hsol (T - t) (by omega); rw [hsucc] at hsub
  rw [ofClosedLoopGameFrom, ht_eq, recedingHorizonRootPolicy_branch]
  exact nodeGMMPolicy_closedLoop_core hsol t _ _ hsub.1 hsub.2 i

/-- **Linear-chain root policy equivalence**: at `s = 0` of `ofClosedLoopGame G 0`,
`recedingHorizonRootPolicy (ofClosedLoopGame G 0) i` equals `riccatiPolicy G i 0`. -/
theorem recedingHorizonRootPolicy_ofClosedLoopGame_zero {G : ClosedLoopKLLQGGame ι T nx m}
    (hsol : G.HasUniqueRiccatiSolution) (i : ι) :
    recedingHorizonRootPolicy (ofClosedLoopGame G 0) i = riccatiPolicy G i 0 := by
  simpa [ofClosedLoopGame] using recedingHorizonRootPolicy_ofClosedLoopGameFrom hsol 0 i

end LinearChainDecEq

/-! ### 4. Tree Nominal Trajectory, Modified Forward Pass, and Algorithm 1 (`alg:cap`) -/

/-- Nominal trajectory tree mirroring `ScenarioTree`: terminal states at depth `0` (`leaf xBar`)
and node states `xBar` together with per-branch nominal controls `uBar : Fin k → ∀ i, 𝔼 (m i)`
transitioning to `k` child subtrees at depth `d + 1`. -/
inductive TreeNominalTrajectory (ι : Type*) (nx : Type*) [Fintype nx]
    (m : ι → Type*) [∀ i, Fintype (m i)] : ℕ → Type _ where
  /-- Terminal leaf state $\bar{x}^n$ at depth `0`. -/
  | leaf (xBar : 𝔼 nx) : TreeNominalTrajectory ι nx m 0
  /-- Branch node with nominal state $\bar{x}^n$, per-branch nominal controls
  $\bar{u}^{n,c}$, and child trajectory subtrees. -/
  | branch {d k : ℕ} (xBar : 𝔼 nx) (uBar : Fin k → ∀ i, 𝔼 (m i))
      (child : Fin k → TreeNominalTrajectory ι nx m d) : TreeNominalTrajectory ι nx m (d + 1)

section TreeTrajectory

variable {ι : Type*} {nx : Type*} [Fintype nx] {m : ι → Type*} [∀ i, Fintype (m i)]

/-- Root nominal state $\bar{x}^r$ of a `TreeNominalTrajectory`. -/
def TreeNominalTrajectory.rootState :
    ∀ {d : ℕ}, TreeNominalTrajectory ι nx m d → 𝔼 nx
  | _, .leaf xBar => xBar
  | _, .branch xBar _ _ => xBar
@[simp] lemma TreeNominalTrajectory.rootState_leaf (xBar : 𝔼 nx) :
    (TreeNominalTrajectory.leaf xBar : TreeNominalTrajectory ι nx m 0).rootState = xBar := by rfl
@[simp] lemma TreeNominalTrajectory.rootState_branch {d k : ℕ} (xBar : 𝔼 nx)
    (uBar : Fin k → ∀ i, 𝔼 (m i)) (child : Fin k → TreeNominalTrajectory ι nx m d) :
    (TreeNominalTrajectory.branch xBar uBar child).rootState = xBar := by rfl

/-- Dynamic feasibility of a `TreeNominalTrajectory` along deterministic depth-indexed transition
dynamics `dyn d`. -/
def TreeNominalTrajectory.IsFeasible (dyn : ℕ → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx) :
    ∀ {d : ℕ}, TreeNominalTrajectory ι nx m d → Prop
  | 0, .leaf _ => True
  | d + 1, .branch xBar uBar child =>
      ∀ c, (child c).rootState = dyn d xBar (uBar c) ∧ (child c).IsFeasible dyn
@[simp] lemma TreeNominalTrajectory.isFeasible_leaf
    (dyn : ℕ → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx) (xBar : 𝔼 nx) :
    (TreeNominalTrajectory.leaf xBar : TreeNominalTrajectory ι nx m 0).IsFeasible dyn ↔ True := by
  rfl
@[simp] lemma TreeNominalTrajectory.isFeasible_branch
    (dyn : ℕ → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx) {d k : ℕ} (xBar : 𝔼 nx)
    (uBar : Fin k → ∀ i, 𝔼 (m i)) (child : Fin k → TreeNominalTrajectory ι nx m d) :
    (TreeNominalTrajectory.branch xBar uBar child).IsFeasible dyn ↔
      ∀ c, (child c).rootState = dyn d xBar (uBar c) ∧ (child c).IsFeasible dyn := by rfl

end TreeTrajectory

/-- Full nonlinear multi-modal game model underlying Algorithm 1 (`alg:cap`): depth-indexed
transition dynamics, player stage costs, state- and mode-indexed reference densities, and
closed-loop reference gains and offsets. -/
structure ScenarioTreeModel (ι : Type*) (nx : Type*) [Fintype nx] [DecidableEq nx]
    (m : ι → Type*) [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] where
  /-- Depth-indexed deterministic state transition dynamics $f_d(x, u)$. -/
  dyn : ℕ → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx
  /-- Depth-indexed player stage costs $l^i_d(x, u)$. -/
  stageCost : ι → ℕ → 𝔼 nx → (∀ j, 𝔼 (m j)) → ℝ
  /-- State- and mode-indexed reference action density $p^{i,c}_d(\cdot \mid x)$. -/
  refDensity : ∀ i, ℕ → ℕ → 𝔼 nx → 𝔼 (m i) → ℝ
  /-- Closed-loop reference feedback gain $\tilde{K}^{i,c}_d$ in world coordinates. -/
  refGain : ∀ i, ℕ → ℕ → Matrix (m i) nx ℝ
  /-- Closed-loop reference offset $\tilde{\kappa}^{i,c}_d$ in world coordinates. -/
  refOffset : ∀ i, ℕ → ℕ → 𝔼 (m i)

section TreeForwardPass

variable {ι : Type*} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

/-- Structural branching-factor compatibility between a `ScenarioTree` and a
`TreeNominalTrajectory` of matching depth. -/
def TreeCompatible : ∀ {d : ℕ}, ScenarioTree ι nx m d → TreeNominalTrajectory ι nx m d → Prop
  | 0, .leaf, .leaf _ => True
  | _ + 1, .branch (k := k₁) _ _ tChild, .branch (k := k₂) _ _ nChild =>
      ∃ h : k₁ = k₂, ∀ c : Fin k₁, TreeCompatible (tChild c) (nChild (Fin.cast h c))
@[simp] lemma treeCompatible_leaf (xBar : 𝔼 nx) :
    TreeCompatible (ScenarioTree.leaf : ScenarioTree ι nx m 0)
      (TreeNominalTrajectory.leaf xBar) ↔ True := by rfl
@[simp] lemma treeCompatible_branch {d k₁ k₂ : ℕ} (hk : 0 < k₁) (data : ScenarioNodeData ι nx m k₁)
    (tChild : Fin k₁ → ScenarioTree ι nx m d) (xBar : 𝔼 nx)
    (uBar : Fin k₂ → ∀ i, 𝔼 (m i)) (nChild : Fin k₂ → TreeNominalTrajectory ι nx m d) :
    TreeCompatible (ScenarioTree.branch hk data tChild)
        (TreeNominalTrajectory.branch xBar uBar nChild) ↔
      ∃ h : k₁ = k₂, ∀ c : Fin k₁, TreeCompatible (tChild c) (nChild (Fin.cast h c)) := by rfl

section Relinearize

variable [DecidableEq ι]

/-- Uniform Hessian and Laplace-precision well-posedness of a `ScenarioTreeModel`. -/
structure ScenarioTreeModel.WellPosed [Fintype ι] (model : ScenarioTreeModel ι nx m) : Prop where
  Q_psd : ∀ i d x u, (quadraticizedCostQ (model.stageCost i d) x u).PosSemidef
  R_offDiag_psd : ∀ i j, j ≠ i → ∀ d x u,
    (quadraticizedCostR (model.stageCost i d) j x u).PosSemidef
  R_diag_pd : ∀ i d x u, (quadraticizedCostR (model.stageCost i d) i x u).PosDef
  refPrec_pd : ∀ i d c x, (laplacePrecision (model.refDensity i d c x)
    (-(model.refGain i d c)ᴸ x - model.refOffset i d c)).PosDef

/-- Full node-level Algorithm 1 relinearization at depth `d` around `(xBar, uBar)`: updates
dynamics `(A, B)`, quadraticized stage costs `(Q, R, q, r)` at the `alpha`-averaged control
`uRef`, and per-branch closed-loop Laplace reference parameters `(refGain, refOffset, refCov)`. -/
noncomputable def relinearizeNodeData {k : ℕ} (model : ScenarioTreeModel ι nx m) (d : ℕ)
    (data : ScenarioNodeData ι nx m k) (xBar : 𝔼 nx) (uBar : Fin k → ∀ i, 𝔼 (m i)) :
    ScenarioNodeData ι nx m k :=
  let uRef : ∀ i, 𝔼 (m i) := fun i ↦ ∑ c, data.alpha i c • uBar c i
  { data with
    A := linearizedA (model.dyn d) xBar uRef
    B := fun i ↦ linearizedB (model.dyn d) i xBar uRef
    Q := fun i ↦ quadraticizedCostQ (model.stageCost i d) xBar uRef
    R := fun i j ↦ quadraticizedCostR (model.stageCost i d) j xBar uRef
    q := fun i ↦ quadraticizedCostGradX (model.stageCost i d) xBar uRef
    r := fun i j ↦ quadraticizedCostGradU (model.stageCost i d) j xBar uRef
    refGain := fun i c ↦ model.refGain i d c.1
    refOffset := fun i c ↦ model.refOffset i d c.1 + (model.refGain i d c.1)ᴸ xBar + uBar c i
    refCov := fun i c ↦ laplaceCov (model.refDensity i d c.1 xBar)
      (-(model.refGain i d c.1)ᴸ xBar - model.refOffset i d c.1) }

/-- Full scenario-tree relinearization of dynamics, stage costs (including linear gradients), and
Laplace reference parameters around a compatible `TreeNominalTrajectory`. -/
noncomputable def relinearizeTree (model : ScenarioTreeModel ι nx m) :
    ∀ {d : ℕ}, ScenarioTree ι nx m d → TreeNominalTrajectory ι nx m d → ScenarioTree ι nx m d
  | 0, .leaf, _ => .leaf
  | d + 1, .branch (k := k₁) hk data tChild, .branch (k := k₂) xBar uBar nChild =>
      if h : k₁ = k₂ then
        let uBar' : Fin k₁ → ∀ i, 𝔼 (m i) := fun c ↦ uBar (Fin.cast h c)
        let data' := relinearizeNodeData model d data xBar uBar'
        .branch hk data' fun c ↦ relinearizeTree model (tChild c) (nChild (Fin.cast h c))
      else .branch hk data tChild

@[simp] lemma relinearizeTree_leaf (model : ScenarioTreeModel ι nx m)
    (η : TreeNominalTrajectory ι nx m 0) :
    relinearizeTree model ScenarioTree.leaf η = ScenarioTree.leaf := by rfl

/-- Full Algorithm 1 relinearization `relinearizeTree` preserves `ScenarioTree.WellPosed`. -/
theorem wellPosed_relinearizeTree [Fintype ι] {model : ScenarioTreeModel ι nx m}
    (hmodel : model.WellPosed) :
    ∀ {d : ℕ} {tree : ScenarioTree ι nx m d} (η : TreeNominalTrajectory ι nx m d),
      tree.WellPosed → (relinearizeTree model tree η).WellPosed
  | 0, .leaf, _, h => h
  | d + 1, .branch (k := k₁) hk data tChild, .branch (k := k₂) xBar uBar nChild, h => by
      rw [relinearizeTree]
      split_ifs with heq
      · rw [ScenarioTree.wellPosed_branch] at h ⊢
        refine ⟨⟨h.1.distCov_psd, fun i ↦ hmodel.Q_psd i d _ _,
          fun i j hij ↦ hmodel.R_offDiag_psd i j hij d _ _,
          fun i ↦ hmodel.R_diag_pd i d _ _, h.1.reg_pos,
          fun i c ↦ posDef_laplaceCov (hmodel.refPrec_pd i d c.1 xBar), h.1.alpha_simplex⟩,
          fun c ↦ wellPosed_relinearizeTree hmodel (nChild (Fin.cast heq c)) (h.2 c)⟩
      · exact h

/-- Full relinearization `relinearizeTree` preserves structural `TreeCompatible`. -/
theorem treeCompatible_relinearizeTree (model : ScenarioTreeModel ι nx m) :
    ∀ {d : ℕ} {tree : ScenarioTree ι nx m d} {η : TreeNominalTrajectory ι nx m d},
      TreeCompatible tree η → TreeCompatible (relinearizeTree model tree η) η
  | 0, .leaf, .leaf _, h => h
  | _ + 1, .branch (k := k₁) _ _ _, .branch (k := k₂) _ _ _, hcompat => by
      obtain ⟨h, hchild⟩ := hcompat; subst k₂; rw [relinearizeTree]; simp only [↓reduceDIte]
      exact ⟨rfl, fun c ↦ treeCompatible_relinearizeTree model (hchild c)⟩

end Relinearize

section ForwardRollout

variable [Fintype ι] [DecidableEq ι]

/-- Auxiliary modified tree forward pass starting from an arbitrary current root state `xCur`,
rolling out line-search controls
$u^{+,c}_i = \bar{u}^{n,c}_i - \varepsilon K^{c}_i (x_{\mathrm{cur}} - \bar{x}^n) -
\varepsilon \kappa^c_i$ simultaneously down every child branch `c`. -/
noncomputable def treeForwardPassAux
    (dyn : ℕ → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx) (ε : ℝ) :
    ∀ {d : ℕ}, ScenarioTree ι nx m d → TreeNominalTrajectory ι nx m d → 𝔼 nx →
      TreeNominalTrajectory ι nx m d
  | 0, .leaf, .leaf _, xCur => .leaf xCur
  | d + 1, .branch (k := k₁) _ data tChild, .branch (k := k₂) xBar uBar nChild, xCur =>
      if h : k₁ = k₂ then
        let K := branchGain data tChild
        let κ := branchOffset data tChild
        let uPlus : Fin k₁ → ∀ i, 𝔼 (m i) := fun c i ↦
          uBar (Fin.cast h c) i + (-(ε • K c i)ᴸ (xCur - xBar) - ε • κ c i)
        let xNext : Fin k₁ → 𝔼 nx := fun c ↦ dyn d xCur (uPlus c)
        .branch xCur uPlus fun c ↦
          treeForwardPassAux dyn ε (tChild c) (nChild (Fin.cast h c)) (xNext c)
      else .branch xCur uBar nChild

/-- Modified tree forward pass (`subtex/formulation.tex:746-747`) with line-search step size `ε`,
rolled out from the root nominal state `η.rootState`. -/
noncomputable def treeForwardPass
    (dyn : ℕ → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx) {d : ℕ}
    (tree : ScenarioTree ι nx m d) (η : TreeNominalTrajectory ι nx m d) (ε : ℝ) :
    TreeNominalTrajectory ι nx m d :=
  treeForwardPassAux dyn ε tree η η.rootState
lemma treeForwardPass_def (dyn : ℕ → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx) {d : ℕ}
    (tree : ScenarioTree ι nx m d) (η : TreeNominalTrajectory ι nx m d) (ε : ℝ) :
    treeForwardPass dyn tree η ε = treeForwardPassAux dyn ε tree η η.rootState := by rfl
@[simp] lemma rootState_treeForwardPassAux (dyn : ℕ → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx) (ε : ℝ) :
    ∀ {d : ℕ} (tree : ScenarioTree ι nx m d) (η : TreeNominalTrajectory ι nx m d) (xCur : 𝔼 nx),
      (treeForwardPassAux dyn ε tree η xCur).rootState = xCur
  | 0, .leaf, .leaf _, _ => rfl
  | _ + 1, .branch _ _ _, .branch _ _ _, _ => by rw [treeForwardPassAux]; split_ifs <;> rfl
@[simp] lemma rootState_treeForwardPass (dyn : ℕ → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx) {d : ℕ}
    (tree : ScenarioTree ι nx m d) (η : TreeNominalTrajectory ι nx m d) (ε : ℝ) :
    (treeForwardPass dyn tree η ε).rootState = η.rootState :=
  rootState_treeForwardPassAux dyn ε tree η η.rootState

/-- `treeForwardPassAux` preserves dynamic feasibility and structural tree compatibility. -/
theorem isFeasible_treeForwardPassAux (dyn : ℕ → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx) (ε : ℝ) :
    ∀ {d : ℕ} (tree : ScenarioTree ι nx m d) (η : TreeNominalTrajectory ι nx m d) (xCur : 𝔼 nx),
      TreeCompatible tree η →
      (treeForwardPassAux dyn ε tree η xCur).IsFeasible dyn ∧
        TreeCompatible tree (treeForwardPassAux dyn ε tree η xCur)
  | 0, .leaf, .leaf _, _, _ => ⟨trivial, trivial⟩
  | _ + 1, .branch (k := k₁) _ _ tChild, .branch (k := k₂) _ _ nChild, _, hcompat => by
      obtain ⟨h, hchild⟩ := hcompat; subst k₂; rw [treeForwardPassAux]; simp only [↓reduceDIte]
      refine ⟨fun c ↦ ⟨rootState_treeForwardPassAux _ _ _ _ _, ?_⟩, ⟨rfl, fun c ↦ ?_⟩⟩
      · exact (isFeasible_treeForwardPassAux dyn ε (tChild c) (nChild c) _ (hchild c)).1
      · exact (isFeasible_treeForwardPassAux dyn ε (tChild c) (nChild c) _ (hchild c)).2

/-- Every rollout generated by `treeForwardPass` on a compatible nominal trajectory is dynamically
feasible under `dyn` for all line-search steps `ε : ℝ`. -/
theorem isFeasible_treeForwardPass (dyn : ℕ → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx) {d : ℕ}
    {tree : ScenarioTree ι nx m d} {η : TreeNominalTrajectory ι nx m d} (ε : ℝ)
    (hcompat : TreeCompatible tree η) :
    (treeForwardPass dyn tree η ε).IsFeasible dyn :=
  (isFeasible_treeForwardPassAux dyn ε tree η η.rootState hcompat).1

/-- `treeForwardPass` preserves structural tree compatibility. -/
theorem treeCompatible_treeForwardPass (dyn : ℕ → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx) {d : ℕ}
    {tree : ScenarioTree ι nx m d} {η : TreeNominalTrajectory ι nx m d} (ε : ℝ)
    (hcompat : TreeCompatible tree η) :
    TreeCompatible tree (treeForwardPass dyn tree η ε) :=
  (isFeasible_treeForwardPassAux dyn ε tree η η.rootState hcompat).2

private lemma treeForwardPassAux_zero (dyn : ℕ → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx) :
    ∀ {d : ℕ} (tree : ScenarioTree ι nx m d) (η : TreeNominalTrajectory ι nx m d),
      TreeCompatible tree η → η.IsFeasible dyn →
      treeForwardPassAux dyn 0 tree η η.rootState = η
  | 0, .leaf, .leaf _, _, _ => rfl
  | d + 1, .branch (k := k₁) _ data tChild, .branch (k := k₂) xBar uBar nChild, hcompat, hfeas => by
      obtain ⟨h, hchild⟩ := hcompat; subst k₂
      rw [TreeNominalTrajectory.rootState_branch, treeForwardPassAux]; simp only [↓reduceDIte]
      have hu : ∀ c, (fun i ↦ uBar (Fin.cast rfl c) i +
          (-((0 : ℝ) • branchGain data tChild c i)ᴸ (xBar - xBar) -
            (0 : ℝ) • branchOffset data tChild c i)) = uBar c := fun c ↦ by funext i; simp
      rw [show (fun c i ↦ uBar (Fin.cast rfl c) i +
          (-((0 : ℝ) • branchGain data tChild c i)ᴸ (xBar - xBar) -
            (0 : ℝ) • branchOffset data tChild c i)) = uBar from funext hu]
      congr 1; funext c; rw [hu c, (hfeas c).1.symm]
      exact treeForwardPassAux_zero dyn (tChild c) (nChild c) (hchild c) (hfeas c).2

/-- At line-search step size `ε = 0`, `treeForwardPass` recovers a compatible dynamically feasible
nominal trajectory tree identically. -/
theorem treeForwardPass_zero (dyn : ℕ → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx) {d : ℕ}
    {tree : ScenarioTree ι nx m d} {η : TreeNominalTrajectory ι nx m d}
    (hcompat : TreeCompatible tree η) (hfeas : η.IsFeasible dyn) :
    treeForwardPass dyn tree η 0 = η :=
  treeForwardPassAux_zero dyn tree η hcompat hfeas

/-- Single iteration of Algorithm 1 (`alg:cap`): relinearize dynamics, quadraticize stage costs,
and update closed-loop Laplace reference parameters around the current nominal trajectory
(`BackwardPass`), then roll out the updated nominal trajectory via `treeForwardPass`
(`ForwardPass`). -/
noncomputable def mmKLGameStep {d : ℕ} (model : ScenarioTreeModel ι nx m) (ε : ℝ)
    (state : ScenarioTree ι nx m (d + 1) × TreeNominalTrajectory ι nx m (d + 1)) :
    ScenarioTree ι nx m (d + 1) × TreeNominalTrajectory ι nx m (d + 1) :=
  let treeBwd := relinearizeTree model state.1 state.2
  let ηNext := treeForwardPass model.dyn treeBwd state.2 ε
  (treeBwd, ηNext)
lemma mmKLGameStep_def {d : ℕ} (model : ScenarioTreeModel ι nx m) (ε : ℝ)
    (state : ScenarioTree ι nx m (d + 1) × TreeNominalTrajectory ι nx m (d + 1)) :
    mmKLGameStep model ε state = (relinearizeTree model state.1 state.2,
      treeForwardPass model.dyn (relinearizeTree model state.1 state.2) state.2 ε) := by rfl

/-- `n`-step iteration of Algorithm 1 (`alg:cap`) with step-size schedule `steps : ℕ → ℝ`. -/
noncomputable def mmKLGameLoop {d : ℕ} (model : ScenarioTreeModel ι nx m) (steps : ℕ → ℝ)
    (init : ScenarioTree ι nx m (d + 1) × TreeNominalTrajectory ι nx m (d + 1)) :
    ℕ → ScenarioTree ι nx m (d + 1) × TreeNominalTrajectory ι nx m (d + 1)
  | 0 => init
  | n + 1 => mmKLGameStep model (steps n) (mmKLGameLoop model steps init n)
@[simp] lemma mmKLGameLoop_zero {d : ℕ} (model : ScenarioTreeModel ι nx m) (steps : ℕ → ℝ)
    (init : ScenarioTree ι nx m (d + 1) × TreeNominalTrajectory ι nx m (d + 1)) :
    mmKLGameLoop model steps init 0 = init := by rfl
@[simp] lemma mmKLGameLoop_succ {d : ℕ} (model : ScenarioTreeModel ι nx m) (steps : ℕ → ℝ)
    (init : ScenarioTree ι nx m (d + 1) × TreeNominalTrajectory ι nx m (d + 1)) (n : ℕ) :
    mmKLGameLoop model steps init (n + 1) =
      mmKLGameStep model (steps n) (mmKLGameLoop model steps init n) := by rfl

/-- Receding-horizon executed action kernel $u^i = \bar{u}^{i,r} + \delta u^{i,r}$ obtained by
shifting the root GMM policy mean by the nominal root action `uBarRoot i`. -/
noncomputable def recedingHorizonExecKernel {d : ℕ} (uBarRoot : ∀ i, 𝔼 (m i)) :
    ScenarioTree ι nx m (d + 1) → (i : ι) → Kernel (𝔼 nx) (𝔼 (m i))
  | .branch _ data child, i =>
      mixtureKernel (data.alpha i) fun c ↦
        affineGaussianKernel (branchGain data child c i)
          (branchOffset data child c i - uBarRoot i) (branchCov data child c i)
@[simp] lemma recedingHorizonExecKernel_branch {d k : ℕ} (uBarRoot : ∀ i, 𝔼 (m i)) (hk : 0 < k)
    (data : ScenarioNodeData ι nx m k) (child : Fin k → ScenarioTree ι nx m d) (i : ι) :
    recedingHorizonExecKernel uBarRoot (ScenarioTree.branch hk data child) i =
      mixtureKernel (data.alpha i) fun c ↦
        affineGaussianKernel (branchGain data child c i)
          (branchOffset data child c i - uBarRoot i) (branchCov data child c i) := by rfl

/-- At every well-posed non-leaf scenario tree, `recedingHorizonExecKernel` is a Markov kernel. -/
theorem isMarkovKernel_recedingHorizonExecKernel {d : ℕ} (uBarRoot : ∀ i, 𝔼 (m i))
    {tree : ScenarioTree ι nx m (d + 1)} (ht : tree.WellPosed) (i : ι) :
    IsMarkovKernel (recedingHorizonExecKernel uBarRoot tree i) := by
  cases tree with
  | branch hk data child =>
      rw [ScenarioTree.wellPosed_branch] at ht; rw [recedingHorizonExecKernel]
      exact isMarkovKernel_mixtureKernel (ht.1.alpha_simplex i) _

/-- **Algorithm 1 (`alg:cap`) invariant preservation**: starting from any well-posed
`ScenarioTreeModel` and initial pair `(init.1, init.2)`, every iterate `n : ℕ` of `mmKLGameLoop`
preserves scenario-tree well-posedness, structural compatibility, trajectory feasibility under
`model.dyn`, and the Markov-kernel property of `recedingHorizonRootPolicy`. -/
theorem mmKLGameLoop_invariants {d : ℕ} (model : ScenarioTreeModel ι nx m)
    (hmodel : model.WellPosed) (steps : ℕ → ℝ)
    (init : ScenarioTree ι nx m (d + 1) × TreeNominalTrajectory ι nx m (d + 1))
    (hwp : init.1.WellPosed) (hcompat : TreeCompatible init.1 init.2)
    (hfeas : init.2.IsFeasible model.dyn) :
    ∀ n : ℕ,
      (mmKLGameLoop model steps init n).1.WellPosed ∧
      TreeCompatible (mmKLGameLoop model steps init n).1
        (mmKLGameLoop model steps init n).2 ∧
      (mmKLGameLoop model steps init n).2.IsFeasible model.dyn ∧
      ∀ i, IsMarkovKernel (recedingHorizonRootPolicy (mmKLGameLoop model steps init n).1 i)
  | 0 => ⟨hwp, hcompat, hfeas, fun i ↦ isMarkovKernel_recedingHorizonRootPolicy hwp i⟩
  | n + 1 => by
      obtain ⟨ih_wp, ih_compat, _, _⟩ :=
        mmKLGameLoop_invariants model hmodel steps init hwp hcompat hfeas n
      rw [mmKLGameLoop, mmKLGameStep]
      have hwp' := wellPosed_relinearizeTree hmodel (mmKLGameLoop model steps init n).2 ih_wp
      have hcompat_bwd := treeCompatible_relinearizeTree model ih_compat
      exact ⟨hwp', treeCompatible_treeForwardPass model.dyn (steps n) hcompat_bwd,
        isFeasible_treeForwardPass model.dyn (steps n) hcompat_bwd,
        fun i ↦ isMarkovKernel_recedingHorizonRootPolicy hwp' i⟩

/-- When all step sizes vanish (`∀ k, steps k = 0`), every `mmKLGameLoop` iterate leaves a
compatible feasible nominal trajectory tree invariant. -/
theorem mmKLGameLoop_zero_steps {d : ℕ} (model : ScenarioTreeModel ι nx m) (steps : ℕ → ℝ)
    (hzero : ∀ k, steps k = 0)
    (init : ScenarioTree ι nx m (d + 1) × TreeNominalTrajectory ι nx m (d + 1))
    (hcompat : TreeCompatible init.1 init.2) (hfeas : init.2.IsFeasible model.dyn) :
    ∀ n : ℕ,
      (mmKLGameLoop model steps init n).2 = init.2 ∧
      TreeCompatible (mmKLGameLoop model steps init n).1 init.2
  | 0 => ⟨rfl, hcompat⟩
  | n + 1 => by
      obtain ⟨ih_traj, ih_compat⟩ :=
        mmKLGameLoop_zero_steps model steps hzero init hcompat hfeas n
      rw [mmKLGameLoop, mmKLGameStep, ih_traj, hzero n]
      have hc := treeCompatible_relinearizeTree model ih_compat
      exact ⟨treeForwardPass_zero model.dyn hc hfeas, hc⟩

end ForwardRollout

end TreeForwardPass

/-! ### 5. Non-Vacuity Witness: Two-Mode Two-Player Branching Scenario Tree -/

section Witness

private noncomputable def wE2 (v : Fin 2 → ℝ) : 𝔼 (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm v

private noncomputable def wE1 (x : ℝ) : 𝔼 (Fin 1) := EuclideanSpace.single 0 x

private lemma witnessQ_posDef : (Matrix.of ![![(2 : ℝ), 1], ![1, 2]]).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
  have hEq : Matrix.of ![![(2 : ℝ), 1], ![1, 2]] = (1 : Matrix (Fin 2) (Fin 2) ℝ) + Mᵀ * M := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [hEq]
  have hM : (Mᵀ * M).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)).conjTranspose_mul_mul_same M
  exact Matrix.PosDef.one.add_posSemidef hM

private lemma witnessAlpha_simplex : IsSimplexWeights (![(1 / 2 : ℝ), 1 / 2]) := by
  rw [isSimplexWeights_iff]
  exact ⟨fun c ↦ by fin_cases c <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

/-- Stage-1 node data (mode branch 0) for the non-degenerate 2-player, 2-state, 2-mode witness. -/
noncomputable def twoModeStage1DataA : ScenarioNodeData (Fin 2) (Fin 2) (fun _ ↦ Fin 1) 2 where
  distCov := 1
  A := 1
  B i := if i = 0 then Matrix.of ![![1], ![0]] else Matrix.of ![![0], ![1]]
  Q _ := Matrix.of ![![2, 1], ![1, 2]]
  R _ _ := 1
  q _ := wE2 ![1, 0]
  r _ _ := wE1 1
  regWeight _ := 1
  alpha _ := ![1 / 2, 1 / 2]
  refGain i c := if c = 0 then
      (if i = 0 then Matrix.of ![![1, 0]] else Matrix.of ![![0, 1]])
    else (if i = 0 then Matrix.of ![![-1, 1]] else Matrix.of ![![1, -1]])
  refOffset i c := if c = 0 then (if i = 0 then wE1 1 else wE1 (-1))
    else (if i = 0 then wE1 (-2) else wE1 2)
  refCov _ c := if c = 0 then 1 else (2 : ℝ) • 1

/-- Stage-1 node data (mode branch 1, distinct reference gains) for the 2-mode witness. -/
noncomputable def twoModeStage1DataB : ScenarioNodeData (Fin 2) (Fin 2) (fun _ ↦ Fin 1) 2 where
  distCov := 1
  A := 1
  B i := if i = 0 then Matrix.of ![![1], ![0]] else Matrix.of ![![0], ![1]]
  Q _ := Matrix.of ![![2, 1], ![1, 2]]
  R _ _ := 1
  q _ := wE2 ![1, 0]
  r _ _ := wE1 1
  regWeight _ := 1
  alpha _ := ![1 / 2, 1 / 2]
  refGain i c := if c = 0 then
      (if i = 0 then Matrix.of ![![0, 1]] else Matrix.of ![![1, 0]])
    else (if i = 0 then Matrix.of ![![1, 1]] else Matrix.of ![![-1, -1]])
  refOffset i c := if c = 0 then (if i = 0 then wE1 2 else wE1 (-2))
    else (if i = 0 then wE1 (-1) else wE1 1)
  refCov _ c := if c = 0 then 1 else (3 : ℝ) • 1

/-- Stage-0 root node data for the 2-mode witness tree (`N = 2, n_x = 2, T = 1`,
`α = ![1/2, 1/2]`). -/
noncomputable def twoModeStage0Data : ScenarioNodeData (Fin 2) (Fin 2) (fun _ ↦ Fin 1) 2 :=
  twoModeStage1DataA

/-- Concrete non-degenerate two-mode branching scenario tree (`N = 2, n_x = 2, T = 1`, depth `2`,
`α = ![1/2, 1/2]`) with distinct child mode subtrees. -/
noncomputable def twoModeWitnessTree : ScenarioTree (Fin 2) (Fin 2) (fun _ ↦ Fin 1) 2 :=
  .branch (by decide : 0 < 2) twoModeStage0Data fun c ↦
    if c = 0 then .branch (by decide : 0 < 2) twoModeStage1DataA (fun _ ↦ .leaf)
    else .branch (by decide : 0 < 2) twoModeStage1DataB (fun _ ↦ .leaf)

private lemma witnessData_wellPosed {d : ScenarioNodeData (Fin 2) (Fin 2) (fun _ ↦ Fin 1) 2}
    (hdist : d.distCov = 1) (hQ : ∀ i, d.Q i = Matrix.of ![![2, 1], ![1, 2]])
    (hR : ∀ i j, d.R i j = 1) (hreg : ∀ i, d.regWeight i = 1)
    (hα : ∀ i, d.alpha i = ![1 / 2, 1 / 2]) (href : ∀ i c, (d.refCov i c).PosDef) :
    d.WellPosed where
  distCov_psd := by rw [hdist]; exact Matrix.PosSemidef.one
  Q_psd i := by rw [hQ i]; exact witnessQ_posDef.posSemidef
  R_offDiag_psd i j _ := by rw [hR i j]; exact Matrix.PosSemidef.one
  R_diag_pd i := by rw [hR i i]; exact Matrix.PosDef.one
  reg_pos i := by rw [hreg i]; exact zero_lt_one
  refCov_pd := href
  alpha_simplex i := by rw [hα i]; exact witnessAlpha_simplex

private lemma twoModeStage1DataA_wellPosed : twoModeStage1DataA.WellPosed :=
  witnessData_wellPosed rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    fun _ c ↦ by by_cases hc : c = 0 <;> simp [twoModeStage1DataA, hc, Matrix.PosDef.one,
      Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)]

private lemma twoModeStage1DataB_wellPosed : twoModeStage1DataB.WellPosed :=
  witnessData_wellPosed rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    fun _ c ↦ by by_cases hc : c = 0 <;> simp [twoModeStage1DataB, hc, Matrix.PosDef.one,
      Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 3)]

/-- `twoModeWitnessTree` satisfies `ScenarioTree.WellPosed`. -/
theorem twoModeWitnessTree_wellPosed : twoModeWitnessTree.WellPosed := by
  rw [twoModeWitnessTree, ScenarioTree.wellPosed_branch]
  refine ⟨twoModeStage1DataA_wellPosed, fun c ↦ ?_⟩
  by_cases hc : c = 0 <;> simp [hc, twoModeStage1DataA_wellPosed, twoModeStage1DataB_wellPosed]

/-- Backward value matrices `nodeZ twoModeWitnessTree i` are positive semidefinite, root branch
covariances are positive definite, and `recedingHorizonRootPolicy twoModeWitnessTree i` is a
Markov kernel for every player `i`. -/
theorem twoModeWitnessTree_invariants :
    (∀ i, (nodeZ twoModeWitnessTree i).PosSemidef) ∧
    (∀ c : Fin 2, ∀ i, (branchCov twoModeStage0Data
      (fun c' : Fin 2 ↦ if c' = 0 then
          ScenarioTree.branch (by decide : 0 < 2) twoModeStage1DataA (fun _ ↦ .leaf)
        else ScenarioTree.branch (by decide : 0 < 2) twoModeStage1DataB (fun _ ↦ .leaf))
      c i).PosDef) ∧
    (∀ i, IsMarkovKernel (recedingHorizonRootPolicy twoModeWitnessTree i)) := by
  refine ⟨fun i ↦ posSemidef_nodeZ twoModeWitnessTree_wellPosed i, fun c i ↦ ?_,
    fun i ↦ isMarkovKernel_recedingHorizonRootPolicy twoModeWitnessTree_wellPosed i⟩
  exact posDef_branchCov twoModeStage1DataA_wellPosed (fun c' ↦ by
    by_cases hc : c' = 0 <;> simp [hc, twoModeStage1DataA_wellPosed, twoModeStage1DataB_wellPosed])
    c i

/-- Deterministic linear transition dynamics matching `twoModeWitnessTree`. -/
noncomputable def twoModeWitnessDyn (_ : ℕ) (x : 𝔼 (Fin 2)) (u : ∀ _ : Fin 2, 𝔼 (Fin 1)) :
    𝔼 (Fin 2) :=
  x + (Matrix.of ![![(1 : ℝ)], ![0]])ᴸ (u 0) + (Matrix.of ![![(0 : ℝ)], ![1]])ᴸ (u 1)

/-- Inhomogeneous symmetric quadratic stage cost with nonzero linear state and control terms. -/
noncomputable def twoModeWitnessStageCost (_ : Fin 2) (_ : ℕ) (x : 𝔼 (Fin 2))
    (u : ∀ _ : Fin 2, 𝔼 (Fin 1)) : ℝ :=
  2⁻¹ * (⟪x, (Matrix.of ![![(2 : ℝ), 1], ![1, 2]])ᴸ x⟫ +
      ∑ j : Fin 2, ⟪u j, (1 : Matrix (Fin 1) (Fin 1) ℝ)ᴸ (u j)⟫) +
    ⟪wE2 ![1, 0], x⟫ + ∑ j : Fin 2, ⟪wE1 1, u j⟫ + 0

/-- Full two-mode `ScenarioTreeModel` witnessing Algorithm 1 dynamics, cost, and Laplace
relinearization. -/
noncomputable def twoModeWitnessModel : ScenarioTreeModel (Fin 2) (Fin 2) (fun _ ↦ Fin 1) where
  dyn := twoModeWitnessDyn
  stageCost := twoModeWitnessStageCost
  refGain i _ c := twoModeStage1DataA.refGain i ⟨c % 2, Nat.mod_lt c (by decide)⟩
  refOffset i _ c := twoModeStage1DataA.refOffset i ⟨c % 2, Nat.mod_lt c (by decide)⟩
  refDensity i _ c x := multivariateGaussianPDFReal
    (-(twoModeStage1DataA.refGain i ⟨c % 2, Nat.mod_lt c (by decide)⟩)ᴸ x -
      twoModeStage1DataA.refOffset i ⟨c % 2, Nat.mod_lt c (by decide)⟩)
    (if c = 0 then 1 else (2 : ℝ) • 1)

/-- `twoModeWitnessModel` satisfies `ScenarioTreeModel.WellPosed`. -/
theorem twoModeWitnessModel_wellPosed : twoModeWitnessModel.WellPosed where
  Q_psd i d x u := by
    unfold twoModeWitnessModel twoModeWitnessStageCost; dsimp only
    rw [quadraticizedCostQ_inhomQuadratic witnessQ_posDef.isHermitian]
    exact witnessQ_posDef.posSemidef
  R_offDiag_psd i j _ d x u := by
    unfold twoModeWitnessModel twoModeWitnessStageCost; dsimp only
    rw [quadraticizedCostR_inhomQuadratic _ Matrix.PosDef.one.isHermitian]
    exact Matrix.PosSemidef.one
  R_diag_pd i d x u := by
    unfold twoModeWitnessModel twoModeWitnessStageCost; dsimp only
    rw [quadraticizedCostR_inhomQuadratic _ Matrix.PosDef.one.isHermitian]
    exact Matrix.PosDef.one
  refPrec_pd i d c x := by
    have hc : (if c = 0 then (1 : Matrix (Fin 1) (Fin 1) ℝ) else (2 : ℝ) • 1).PosDef := by
      split_ifs <;> [exact Matrix.PosDef.one; exact Matrix.PosDef.one.smul (by norm_num)]
    rw [twoModeWitnessModel, laplacePrecision_multivariateGaussianPDFReal _ hc]
    exact hc.inv

/-- Concrete compatible dynamically feasible nominal trajectory tree for `twoModeWitnessTree`. -/
noncomputable def twoModeWitnessTrajectory :
    TreeNominalTrajectory (Fin 2) (Fin 2) (fun _ ↦ Fin 1) 2 :=
  let u0 : Fin 2 → ∀ _ : Fin 2, 𝔼 (Fin 1) := fun c i ↦
    if c = 0 then (if i = 0 then wE1 1 else wE1 0) else (if i = 0 then wE1 0 else wE1 1)
  let x1 : Fin 2 → 𝔼 (Fin 2) := fun c ↦ twoModeWitnessDyn 1 (wE2 ![1, -1]) (u0 c)
  let u1 : Fin 2 → Fin 2 → ∀ _ : Fin 2, 𝔼 (Fin 1) := fun _ _ _ ↦ wE1 0
  .branch (wE2 ![1, -1]) u0 fun c ↦
    .branch (x1 c) (u1 c) fun c' ↦ .leaf (twoModeWitnessDyn 0 (x1 c) (u1 c c'))

/-- `twoModeWitnessTrajectory` is compatible with `twoModeWitnessTree`, dynamically feasible
under `twoModeWitnessModel.dyn`, and preserves all Algorithm 1 invariants across every
`mmKLGameLoop` iteration `n : ℕ`. -/
theorem twoModeWitness_mmKLGameLoop_invariants (steps : ℕ → ℝ) (n : ℕ) :
    (mmKLGameLoop twoModeWitnessModel steps (twoModeWitnessTree, twoModeWitnessTrajectory)
      n).1.WellPosed ∧
    (mmKLGameLoop twoModeWitnessModel steps (twoModeWitnessTree, twoModeWitnessTrajectory)
      n).2.IsFeasible twoModeWitnessModel.dyn ∧
    ∀ i, IsMarkovKernel (recedingHorizonRootPolicy
      (mmKLGameLoop twoModeWitnessModel steps (twoModeWitnessTree, twoModeWitnessTrajectory)
        n).1 i) := by
  have hcompat : TreeCompatible twoModeWitnessTree twoModeWitnessTrajectory := by
    rw [twoModeWitnessTree, twoModeWitnessTrajectory]; dsimp only
    refine ⟨rfl, fun c ↦ ?_⟩; by_cases hc : c = 0 <;> simp [hc]
  have hfeas : twoModeWitnessTrajectory.IsFeasible twoModeWitnessModel.dyn := fun _ ↦
    ⟨rfl, fun _ ↦ ⟨rfl, trivial⟩⟩
  have h := mmKLGameLoop_invariants twoModeWitnessModel twoModeWitnessModel_wellPosed steps
    (twoModeWitnessTree, twoModeWitnessTrajectory) twoModeWitnessTree_wellPosed hcompat hfeas n
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

end Witness

end Papers.arxiv_2402_14174
