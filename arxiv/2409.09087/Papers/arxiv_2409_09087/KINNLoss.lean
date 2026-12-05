module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmine Delle Femine, "KKT-Informed Neural
   Network", arXiv:2409.09087, https://arxiv.org/abs/2409.09087v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carmine Delle Femine, "KKT-Informed Neural
Network: A Parallel Solver for Parametric Convex Optimization Problems", arXiv:2409.09087 (v1),
https://arxiv.org/abs/2409.09087v1. Original paper copyright (c) 2024 Carmine Delle Femine, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See Papers/arxiv_2409_09087/README.md.
-/

public import Papers.arxiv_2409_09087.ArchitectureAndTraining
public import Papers.arxiv_2409_09087.GeneratorPolyhedron
public import Papers.arxiv_2409_09087.ParametricKKT

/-!
# Vector-Valued KKT Losses, Batch Optimality, and Generator Instantiation

Formalization of the vector-valued Karush–Kuhn–Tucker (KKT) training loss of Section 3 of
Carmine Delle Femine, *"KKT-Informed Neural Network: A Parallel
Solver for Parametric Convex Optimization Problems"* (`arXiv:2409.09087v1`), together with batch
optimality equivalences for `KINNNetwork` and Section 4's renewable generator instantiation:

1. **Sample-level KKT residuals, $\ell_2$ losses & suboptimality bounds**:
   `stationarityResidualVec`, `stationarityLoss` ($\mathcal{L}_S^{(i)}$), `ineqViolationVec`,
   `ineqLoss` ($\mathcal{L}_I^{(i)}$), `eqResidualVec`, `eqLoss` ($\mathcal{L}_E^{(i)}$),
   `compResidualVec`, `compLoss` ($\mathcal{L}_C^{(i)}$), `sampleLosses_eq_zero_iff_isKKTAt`,
   `abs_sum_mul_ineq_le_sqrt_mul_compLoss`, and `cost_sub_le_of_sampleLosses`.
2. **Batched 4-component vector-valued KKT loss & `KINNNetwork` optimality**: `kinnVectorLoss` and
   `kinnNetworkLoss`, empty-batch guards (`kinnVectorLoss_batch_zero`,
   `kinnNetworkLoss_batch_zero`), batch KKT equivalences
   (`kinnVectorLoss_eq_zero_iff_forall_isKKTAt`, `kinnNetworkLoss_eq_zero_iff_forall_isKKTAt`,
   `kinnNetworkLoss_ofUniv_eq_zero_iff_forall_isKKTAt`), global optimality
   (`forall_isOptimalAt_of_kinnNetworkLoss_eq_zero`), and Slater attainment
   (`exists_dual_batches_kinnVectorLoss_eq_zero`).
3. **Section 4 generator program (`ParametricConvexProgram 2 7 7 0`) & zero-loss witnesses**:
   `generatorProgram`, `feasibleSetAt_generatorProgram`,
   `isOptimalAt_generatorProgram_iff_eq_optimalSetpoint`, `hasSlaterAt_generatorProgram`,
   `stationarityResidualVec_generatorProgram`, `eqLoss_generatorProgram_eq_zero`,
   `kinnVectorLoss_generatorProgram_apply_two`, `exists_kinnNetwork_zero_loss_coupledWitness`, and
   `exists_kinnNetwork_zero_loss_generatorProgram`.

## Main declarations

- `Papers.arxiv_2409_09087.stationarityResidualVec`,
  `Papers.arxiv_2409_09087.stationarityLoss`, `Papers.arxiv_2409_09087.ineqViolationVec`,
  `Papers.arxiv_2409_09087.ineqLoss`, `Papers.arxiv_2409_09087.eqResidualVec`,
  `Papers.arxiv_2409_09087.eqLoss`, `Papers.arxiv_2409_09087.compResidualVec`,
  `Papers.arxiv_2409_09087.compLoss`,
  `Papers.arxiv_2409_09087.sampleLosses_eq_zero_iff_isKKTAt`,
  `Papers.arxiv_2409_09087.cost_sub_le_of_sampleLosses`.
- `Papers.arxiv_2409_09087.kinnVectorLoss`, `Papers.arxiv_2409_09087.kinnNetworkLoss`,
  `Papers.arxiv_2409_09087.kinnVectorLoss_eq_zero_iff_forall_isKKTAt`,
  `Papers.arxiv_2409_09087.kinnNetworkLoss_eq_zero_iff_forall_isKKTAt`,
  `Papers.arxiv_2409_09087.forall_isOptimalAt_of_kinnNetworkLoss_eq_zero`,
  `Papers.arxiv_2409_09087.exists_dual_batches_kinnVectorLoss_eq_zero`.
- `Papers.arxiv_2409_09087.generatorProgram`,
  `Papers.arxiv_2409_09087.feasibleSetAt_generatorProgram`,
  `Papers.arxiv_2409_09087.isOptimalAt_generatorProgram_iff_eq_optimalSetpoint`,
  `Papers.arxiv_2409_09087.hasSlaterAt_generatorProgram`,
  `Papers.arxiv_2409_09087.eqLoss_generatorProgram_eq_zero`,
  `Papers.arxiv_2409_09087.kinnVectorLoss_generatorProgram_apply_two`,
  `Papers.arxiv_2409_09087.exists_kinnNetwork_zero_loss_coupledWitness`,
  `Papers.arxiv_2409_09087.exists_kinnNetwork_zero_loss_generatorProgram`.

## Source correspondence

Anchored to `Preprint.tex` (`arXiv:2409.09087v1`):
- `\label{proposed-method}` (Section 3, lines 282–296): `stationarityResidualVec`,
  `stationarityLoss`, `ineqViolationVec`, `ineqLoss`, `eqResidualVec`, `eqLoss`, `compResidualVec`,
  `compLoss`, `sampleLosses_eq_zero_iff_isKKTAt`, `cost_sub_le_of_sampleLosses`, `kinnVectorLoss`,
  `kinnNetworkLoss`, `kinnVectorLoss_eq_zero_iff_forall_isKKTAt`,
  `kinnNetworkLoss_eq_zero_iff_forall_isKKTAt`, `forall_isOptimalAt_of_kinnNetworkLoss_eq_zero`,
  `exists_dual_batches_kinnVectorLoss_eq_zero`.
- `\label{problem-description}`, `\label{experimental-results}` (Section 4, lines 391–467):
  `generatorProgram`, `feasibleSetAt_generatorProgram`,
  `isOptimalAt_generatorProgram_iff_eq_optimalSetpoint`, `hasSlaterAt_generatorProgram`,
  `stationarityResidualVec_generatorProgram`, `eqLoss_generatorProgram_eq_zero`,
  `kinnVectorLoss_generatorProgram_apply_two`, `exists_kinnNetwork_zero_loss_generatorProgram`.

## Formalization Notes

- **Section 4.1 row-7 sign in $G$ (`\label{problem-description}`, lines 403–406)**:
  `generatorProgram` uses the sign-repaired matrix `generatorG` so that its feasible set coincides
  with `generatorFeasibleSet` on valid generator parameters (`feasibleSetAt_generatorProgram`).
- **Section 3 vs. Section 4.2 stationarity gradient sign (`\label{proposed-method}`, line 292 vs.
  `\label{experimental-results}`, line 464)**: for $f(x, \theta) = \tfrac{1}{2}\|a - x\|_2^2$, the
  primal Riesz gradient is $\nabla_x f(x, \theta) = x - a$, so Section 3's stationarity residual
  specializes to $(x - a) + G^T \lambda$ (`stationarityResidualVec_generatorProgram`).
-/

@[expose] public section

open Matrix Set
open scoped Topology BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2409_09087

/-! ### 1. Sample-Level KKT Residual Vectors, $\ell_2$ Losses, and Suboptimality Certificates -/

section SampleDefs
variable {n k m p : ℕ} (P : ParametricConvexProgram n k m p) (θ : EuclideanSpace ℝ (Fin k))
  (xHat : EuclideanSpace ℝ (Fin n)) (lamHat : EuclideanSpace ℝ (Fin m))
  (νHat : EuclideanSpace ℝ (Fin p))

/-- Sample-level KKT stationarity residual vector $\nabla_x f(\hat{x}, \theta) +
\sum_{j=1}^m \hat{\lambda}_j \nabla_x g_j(\hat{x}, \theta) + A(\theta)^T \hat{\nu} \in \mathbb{R}^n$
(`Preprint.tex`, Section 3, line 292). -/
noncomputable def stationarityResidualVec : EuclideanSpace ℝ (Fin n) :=
  gradient (fun x ↦ P.cost x θ) xHat +
    (∑ j : Fin m, lamHat j • gradient (fun x ↦ P.ineq j x θ) xHat) +
    Matrix.toEuclideanLin (P.eqMat θ)ᵀ νHat
theorem stationarityResidualVec_def :
    stationarityResidualVec P θ xHat lamHat νHat = gradient (fun x ↦ P.cost x θ) xHat +
      (∑ j : Fin m, lamHat j • gradient (fun x ↦ P.ineq j x θ) xHat) +
      Matrix.toEuclideanLin (P.eqMat θ)ᵀ νHat := rfl

/-- Sample-level Euclidean stationarity loss $\mathcal{L}_S^{(i)}$ (`Preprint.tex`, line 292). -/
noncomputable def stationarityLoss : ℝ := ‖stationarityResidualVec P θ xHat lamHat νHat‖
theorem stationarityLoss_def :
    stationarityLoss P θ xHat lamHat νHat = ‖stationarityResidualVec P θ xHat lamHat νHat‖ := rfl

/-- Sample-level inequality violation vector $(\max(0, g_j(\hat{x}, \theta)))_j \in \mathbb{R}^m$
(`Preprint.tex`, Section 3, line 293). -/
noncomputable def ineqViolationVec : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦ max (0 : ℝ) (P.ineq j xHat θ)
theorem ineqViolationVec_def :
    ineqViolationVec P θ xHat = WithLp.toLp 2 fun j : Fin m ↦ max (0 : ℝ) (P.ineq j xHat θ) := rfl
@[simp, grind =] theorem ineqViolationVec_apply (j : Fin m) :
    ineqViolationVec P θ xHat j = max (0 : ℝ) (P.ineq j xHat θ) := rfl

/-- Sample-level Euclidean inequality loss $\mathcal{L}_I^{(i)}$ (`Preprint.tex`, line 293). -/
noncomputable def ineqLoss : ℝ := ‖ineqViolationVec P θ xHat‖
theorem ineqLoss_def : ineqLoss P θ xHat = ‖ineqViolationVec P θ xHat‖ := rfl

/-- Sample-level affine equality residual $A(\theta) \hat{x} - b(\theta) \in \mathbb{R}^p$
(`Preprint.tex`, Section 3, line 294). -/
noncomputable def eqResidualVec : EuclideanSpace ℝ (Fin p) :=
  Matrix.toEuclideanLin (P.eqMat θ) xHat - P.eqVec θ
theorem eqResidualVec_def :
    eqResidualVec P θ xHat = Matrix.toEuclideanLin (P.eqMat θ) xHat - P.eqVec θ := rfl
@[simp, grind =] theorem eqResidualVec_apply (j : Fin p) :
    eqResidualVec P θ xHat j = (Matrix.toEuclideanLin (P.eqMat θ) xHat) j - P.eqVec θ j := rfl

/-- Sample-level Euclidean equality loss $\mathcal{L}_E^{(i)}$ (`Preprint.tex`, line 294). -/
noncomputable def eqLoss : ℝ := ‖eqResidualVec P θ xHat‖
theorem eqLoss_def : eqLoss P θ xHat = ‖eqResidualVec P θ xHat‖ := rfl

/-- Sample-level complementary slackness residual $(\hat{\lambda}_j g_j(\hat{x}, \theta))_j \in
\mathbb{R}^m$ (`Preprint.tex`, Section 3, line 295). -/
def compResidualVec : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦ lamHat j * P.ineq j xHat θ
theorem compResidualVec_def :
    compResidualVec P θ xHat lamHat =
      WithLp.toLp 2 fun j : Fin m ↦ lamHat j * P.ineq j xHat θ := rfl
@[simp, grind =] theorem compResidualVec_apply (j : Fin m) :
    compResidualVec P θ xHat lamHat j = lamHat j * P.ineq j xHat θ := rfl

/-- Sample-level Euclidean complementarity loss $\mathcal{L}_C^{(i)}$ (`Preprint.tex`, line 295). -/
noncomputable def compLoss : ℝ := ‖compResidualVec P θ xHat lamHat‖
theorem compLoss_def : compLoss P θ xHat lamHat = ‖compResidualVec P θ xHat lamHat‖ := rfl

/-- Nonnegativity of `stationarityLoss`. -/
theorem stationarityLoss_nonneg : 0 ≤ stationarityLoss P θ xHat lamHat νHat := norm_nonneg _
/-- Nonnegativity of `ineqLoss`. -/
theorem ineqLoss_nonneg : 0 ≤ ineqLoss P θ xHat := norm_nonneg _
/-- Nonnegativity of `eqLoss`. -/
theorem eqLoss_nonneg : 0 ≤ eqLoss P θ xHat := norm_nonneg _
/-- Nonnegativity of `compLoss`. -/
theorem compLoss_nonneg : 0 ≤ compLoss P θ xHat lamHat := norm_nonneg _

/-- Every scalar inequality constraint value `P.ineq j xHat θ` is bounded above by `ineqLoss`. -/
theorem ineq_le_ineqLoss (j : Fin m) : P.ineq j xHat θ ≤ ineqLoss P θ xHat :=
  (le_max_right 0 _).trans <| by
    rw [← Real.norm_of_nonneg (le_max_left 0 _), ← ineqViolationVec_apply P θ xHat j, ineqLoss_def]
    exact PiLp.norm_apply_le (ineqViolationVec P θ xHat) j

/-- Cauchy–Schwarz bound $\bigl|\sum_{j=1}^m \hat{\lambda}_j g_j(\hat{x}, \theta)\bigr| \le
\sqrt{m}\,\mathcal{L}_C^{(i)}$. -/
theorem abs_sum_mul_ineq_le_sqrt_mul_compLoss :
    |∑ j : Fin m, lamHat j * P.ineq j xHat θ| ≤ Real.sqrt m * compLoss P θ xHat lamHat := by
  let ones : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun _ : Fin m ↦ (1 : ℝ)
  have hinner : ⟪ones, compResidualVec P θ xHat lamHat⟫_ℝ =
      ∑ j : Fin m, lamHat j * P.ineq j xHat θ := by simp [ones, PiLp.inner_apply]
  have hnorm_ones : ‖ones‖ = Real.sqrt m := by rw [EuclideanSpace.norm_eq]; simp [ones]
  rw [← hinner, compLoss_def, ← hnorm_ones]
  exact abs_real_inner_le_norm ones (compResidualVec P θ xHat lamHat)

end SampleDefs

section SampleTheorems
variable {n k m p : ℕ} {P : ParametricConvexProgram n k m p} {θ : EuclideanSpace ℝ (Fin k)}
  {xHat y : EuclideanSpace ℝ (Fin n)} {lamHat : EuclideanSpace ℝ (Fin m)}
  {νHat : EuclideanSpace ℝ (Fin p)}

/-- Exact vanishing characterization of `stationarityLoss` at `(xHat, lamHat, νHat)`. -/
theorem stationarityLoss_eq_zero_iff :
    stationarityLoss P θ xHat lamHat νHat = 0 ↔ gradient (fun x ↦ P.cost x θ) xHat +
      (∑ j : Fin m, lamHat j • gradient (fun x ↦ P.ineq j x θ) xHat) +
      Matrix.toEuclideanLin (P.eqMat θ)ᵀ νHat = 0 := by
  rw [stationarityLoss_def, norm_eq_zero, stationarityResidualVec_def]

/-- Exact vanishing characterization of `ineqLoss`: $g_j(\hat{x}, \theta) \le 0$ for all $j$. -/
theorem ineqLoss_eq_zero_iff : ineqLoss P θ xHat = 0 ↔ ∀ j : Fin m, P.ineq j xHat θ ≤ 0 := by
  rw [ineqLoss_def, norm_eq_zero, PiLp.ext_iff]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ (le_max_right 0 _).trans_eq h, max_eq_left⟩

/-- Exact vanishing characterization of `eqLoss`: $A(\theta) \hat{x} - b(\theta) = 0$. -/
theorem eqLoss_eq_zero_iff :
    eqLoss P θ xHat = 0 ↔ Matrix.toEuclideanLin (P.eqMat θ) xHat - P.eqVec θ = 0 := by
  rw [eqLoss_def, norm_eq_zero, eqResidualVec_def]

/-- Exact vanishing characterization of `compLoss`: $\hat{\lambda}_j g_j(\hat{x}, \theta) = 0$ for
all $j \in \mathrm{Fin}\ m$. -/
theorem compLoss_eq_zero_iff :
    compLoss P θ xHat lamHat = 0 ↔ ∀ j : Fin m, lamHat j * P.ineq j xHat θ = 0 := by
  rw [compLoss_def, norm_eq_zero, PiLp.ext_iff]
  exact forall_congr' fun j ↦ by rw [compResidualVec_apply, PiLp.zero_apply]

/-- **Sample-Level KKT Zero-Loss Equivalence** (`Preprint.tex`, Section 3, lines 291–296): for
$\hat{x} \in \mathcal{D}(\theta)$ and $\hat{\lambda} \ge 0$, all four sample loss terms vanish iff
$(\hat{x}, \hat{\lambda}, \hat{\nu})$ satisfies `P.IsKKTAt θ`. -/
theorem sampleLosses_eq_zero_iff_isKKTAt (hx : xHat ∈ P.domainSlice θ)
    (hlam : ∀ j : Fin m, 0 ≤ lamHat j) :
    (stationarityLoss P θ xHat lamHat νHat = 0 ∧ ineqLoss P θ xHat = 0 ∧
      eqLoss P θ xHat = 0 ∧ compLoss P θ xHat lamHat = 0) ↔ P.IsKKTAt θ xHat lamHat νHat := by
  rw [stationarityLoss_eq_zero_iff, ineqLoss_eq_zero_iff, eqLoss_eq_zero_iff,
    compLoss_eq_zero_iff, P.isKKTAt_iff]
  exact ⟨fun ⟨hS, hI, hE, hC⟩ ↦ ⟨hx, hE, hI, hlam, hC, hS⟩,
    fun ⟨_, hE, hI, _, hC, hS⟩ ↦ ⟨hS, hI, hE, hC⟩⟩

/-- Specialization of `sampleLosses_eq_zero_iff_isKKTAt` to a `KINNNetwork` prediction,
discharging dual nonnegativity automatically via `M.evalLambda_nonneg`. -/
theorem sampleLosses_eval_eq_zero_iff_isKKTAt (M : KINNNetwork k n m p)
    (hx : M.evalPrimal θ ∈ P.domainSlice θ) :
    (stationarityLoss P θ (M.evalPrimal θ) (M.evalLambda θ) (M.evalNu θ) = 0 ∧
      ineqLoss P θ (M.evalPrimal θ) = 0 ∧ eqLoss P θ (M.evalPrimal θ) = 0 ∧
      compLoss P θ (M.evalPrimal θ) (M.evalLambda θ) = 0) ↔
      P.IsKKTAt θ (M.evalPrimal θ) (M.evalLambda θ) (M.evalNu θ) :=
  sampleLosses_eq_zero_iff_isKKTAt hx (M.evalLambda_nonneg θ)

/-- Global primal optimality of `xHat` whenever $\theta \in \mathcal{D}_\theta$,
$\hat{x} \in \mathcal{D}(\theta)$, $\hat{\lambda} \ge 0$, the cost and inequality slices are
differentiable at $\hat{x}$, and all four sample KKT losses vanish. -/
theorem isOptimalAt_of_sampleLosses_eq_zero (hθ : θ ∈ P.paramDom) (hx : xHat ∈ P.domainSlice θ)
    (hlam : ∀ j : Fin m, 0 ≤ lamHat j)
    (hCostDiff : DifferentiableAt ℝ (fun z ↦ P.cost z θ) xHat)
    (hIneqDiff : ∀ j : Fin m, DifferentiableAt ℝ (fun z ↦ P.ineq j z θ) xHat)
    (hZero : stationarityLoss P θ xHat lamHat νHat = 0 ∧ ineqLoss P θ xHat = 0 ∧
      eqLoss P θ xHat = 0 ∧ compLoss P θ xHat lamHat = 0) : P.IsOptimalAt θ xHat :=
  ((sampleLosses_eq_zero_iff_isKKTAt hx hlam).mp hZero).isOptimalAt hθ hCostDiff hIneqDiff

/-- **Quantitative Sample Suboptimality Certificate**: for $\theta \in \mathcal{D}_\theta$,
$\hat{x} \in \mathcal{D}(\theta)$, $y \in \mathrm{feasibleSetAt}\ \theta$, and
$\hat{\lambda} \ge 0$, $f(\hat{x}, \theta) - f(y, \theta) \le
\mathcal{L}_S \|\hat{x} - y\|_2 + \sqrt{m}\,\mathcal{L}_C + \|\hat{\nu}\|_2\,\mathcal{L}_E$. -/
theorem cost_sub_le_of_sampleLosses (νHat : EuclideanSpace ℝ (Fin p))
    (hθ : θ ∈ P.paramDom) (hx : xHat ∈ P.domainSlice θ) (hy : y ∈ P.feasibleSetAt θ)
    (hlam : ∀ j : Fin m, 0 ≤ lamHat j)
    (hCostDiff : DifferentiableAt ℝ (fun z ↦ P.cost z θ) xHat)
    (hIneqDiff : ∀ j : Fin m, DifferentiableAt ℝ (fun z ↦ P.ineq j z θ) xHat) :
    P.cost xHat θ - P.cost y θ ≤ stationarityLoss P θ xHat lamHat νHat * ‖xHat - y‖ +
      Real.sqrt m * compLoss P θ xHat lamHat + ‖νHat‖ * eqLoss P θ xHat := by
  have hbase := P.cost_sub_le_of_dual_nonneg νHat hθ hx hy hlam hCostDiff hIneqDiff
  dsimp only at hbase
  rw [← stationarityResidualVec_def, ← stationarityLoss_def, ← eqResidualVec_def,
    ← eqLoss_def] at hbase
  linarith [(neg_le_abs _).trans (abs_sum_mul_ineq_le_sqrt_mul_compLoss P θ xHat lamHat)]

end SampleTheorems

/-! ### 2. Batched 4-Component Vector-Valued KKT Loss and `KINNNetwork` Optimality -/

section BatchLossDefs
variable {n k m p : ℕ} (P : ParametricConvexProgram n k m p)

/-- Batch 4-component vector-valued KKT loss (`Preprint.tex`, Section 3, Eq. 286):
$\mathcal{L} = \frac{1}{B}[\sum_i \mathcal{L}_S^{(i)}, \sum_i \mathcal{L}_I^{(i)},
\sum_i \mathcal{L}_E^{(i)}, \sum_i \mathcal{L}_C^{(i)}] \in \mathbb{R}^4$. -/
noncomputable def kinnVectorLoss {B : ℕ} (Θ : Fin B → EuclideanSpace ℝ (Fin k))
    (XHat : Fin B → EuclideanSpace ℝ (Fin n)) (LamHat : Fin B → EuclideanSpace ℝ (Fin m))
    (NHat : Fin B → EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    ![(1 / (B : ℝ)) * ∑ i : Fin B, stationarityLoss P (Θ i) (XHat i) (LamHat i) (NHat i),
      (1 / (B : ℝ)) * ∑ i : Fin B, ineqLoss P (Θ i) (XHat i),
      (1 / (B : ℝ)) * ∑ i : Fin B, eqLoss P (Θ i) (XHat i),
      (1 / (B : ℝ)) * ∑ i : Fin B, compLoss P (Θ i) (XHat i) (LamHat i)]
theorem kinnVectorLoss_def {B : ℕ} (Θ : Fin B → EuclideanSpace ℝ (Fin k))
    (XHat : Fin B → EuclideanSpace ℝ (Fin n)) (LamHat : Fin B → EuclideanSpace ℝ (Fin m))
    (NHat : Fin B → EuclideanSpace ℝ (Fin p)) :
    kinnVectorLoss P Θ XHat LamHat NHat = WithLp.toLp 2
      ![(1 / (B : ℝ)) * ∑ i : Fin B, stationarityLoss P (Θ i) (XHat i) (LamHat i) (NHat i),
        (1 / (B : ℝ)) * ∑ i : Fin B, ineqLoss P (Θ i) (XHat i),
        (1 / (B : ℝ)) * ∑ i : Fin B, eqLoss P (Θ i) (XHat i),
        (1 / (B : ℝ)) * ∑ i : Fin B, compLoss P (Θ i) (XHat i) (LamHat i)] := rfl
@[simp, grind =] theorem kinnVectorLoss_apply_zero {B : ℕ} (Θ : Fin B → EuclideanSpace ℝ (Fin k))
    (XHat : Fin B → EuclideanSpace ℝ (Fin n)) (LamHat : Fin B → EuclideanSpace ℝ (Fin m))
    (NHat : Fin B → EuclideanSpace ℝ (Fin p)) : kinnVectorLoss P Θ XHat LamHat NHat 0 =
      (1 / (B : ℝ)) * ∑ i : Fin B, stationarityLoss P (Θ i) (XHat i) (LamHat i) (NHat i) := rfl
@[simp, grind =] theorem kinnVectorLoss_apply_one {B : ℕ} (Θ : Fin B → EuclideanSpace ℝ (Fin k))
    (XHat : Fin B → EuclideanSpace ℝ (Fin n)) (LamHat : Fin B → EuclideanSpace ℝ (Fin m))
    (NHat : Fin B → EuclideanSpace ℝ (Fin p)) : kinnVectorLoss P Θ XHat LamHat NHat 1 =
      (1 / (B : ℝ)) * ∑ i : Fin B, ineqLoss P (Θ i) (XHat i) := rfl
@[simp, grind =] theorem kinnVectorLoss_apply_two {B : ℕ} (Θ : Fin B → EuclideanSpace ℝ (Fin k))
    (XHat : Fin B → EuclideanSpace ℝ (Fin n)) (LamHat : Fin B → EuclideanSpace ℝ (Fin m))
    (NHat : Fin B → EuclideanSpace ℝ (Fin p)) :
    kinnVectorLoss P Θ XHat LamHat NHat 2 = (1 / (B : ℝ)) * ∑ i : Fin B, eqLoss P (Θ i) (XHat i) :=
  rfl
@[simp, grind =] theorem kinnVectorLoss_apply_three {B : ℕ} (Θ : Fin B → EuclideanSpace ℝ (Fin k))
    (XHat : Fin B → EuclideanSpace ℝ (Fin n)) (LamHat : Fin B → EuclideanSpace ℝ (Fin m))
    (NHat : Fin B → EuclideanSpace ℝ (Fin p)) : kinnVectorLoss P Θ XHat LamHat NHat 3 =
      (1 / (B : ℝ)) * ∑ i : Fin B, compLoss P (Θ i) (XHat i) (LamHat i) := rfl

/-- Componentwise nonnegativity of `kinnVectorLoss` for every batch size $B \in \mathbb{N}$. -/
theorem kinnVectorLoss_apply_nonneg {B : ℕ} (Θ : Fin B → EuclideanSpace ℝ (Fin k))
    (XHat : Fin B → EuclideanSpace ℝ (Fin n)) (LamHat : Fin B → EuclideanSpace ℝ (Fin m))
    (NHat : Fin B → EuclideanSpace ℝ (Fin p)) (c : Fin 4) :
    0 ≤ kinnVectorLoss P Θ XHat LamHat NHat c := by
  fin_cases c
  · exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ stationarityLoss_nonneg P (Θ i) (XHat i) (LamHat i) (NHat i))
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ineqLoss_nonneg P (Θ i) (XHat i))
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ eqLoss_nonneg P (Θ i) (XHat i))
  · exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ compLoss_nonneg P (Θ i) (XHat i) (LamHat i))

/-- Empty-batch boundary behavior (`B = 0`): `kinnVectorLoss` evaluates to `0` unconditionally,
highlighting why `[NeZero B]` is required when dividing by `B` to certify non-empty batches. -/
@[simp, grind =] theorem kinnVectorLoss_batch_zero (Θ : Fin 0 → EuclideanSpace ℝ (Fin k))
    (XHat : Fin 0 → EuclideanSpace ℝ (Fin n)) (LamHat : Fin 0 → EuclideanSpace ℝ (Fin m))
    (NHat : Fin 0 → EuclideanSpace ℝ (Fin p)) :
    kinnVectorLoss P Θ XHat LamHat NHat = 0 := by ext c; fin_cases c <;> simp

/-- Batched 4-component KKT training loss evaluated on the primal-dual predictions of `M`
(`Preprint.tex`, Section 3, lines 275–287). -/
noncomputable def kinnNetworkLoss (M : KINNNetwork k n m p) {B : ℕ}
    (Θ : Fin B → EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin 4) :=
  kinnVectorLoss P Θ (M.batchPrimal Θ) (M.batchLambda Θ) (M.batchNu Θ)
theorem kinnNetworkLoss_def (M : KINNNetwork k n m p) {B : ℕ}
    (Θ : Fin B → EuclideanSpace ℝ (Fin k)) : kinnNetworkLoss P M Θ =
      kinnVectorLoss P Θ (M.batchPrimal Θ) (M.batchLambda Θ) (M.batchNu Θ) := rfl
@[simp, grind =] theorem kinnNetworkLoss_apply_zero (M : KINNNetwork k n m p) {B : ℕ}
    (Θ : Fin B → EuclideanSpace ℝ (Fin k)) : kinnNetworkLoss P M Θ 0 = (1 / (B : ℝ)) * ∑ i : Fin B,
      stationarityLoss P (Θ i) (M.evalPrimal (Θ i)) (M.evalLambda (Θ i)) (M.evalNu (Θ i)) := rfl
@[simp, grind =] theorem kinnNetworkLoss_apply_one (M : KINNNetwork k n m p) {B : ℕ}
    (Θ : Fin B → EuclideanSpace ℝ (Fin k)) :
    kinnNetworkLoss P M Θ 1 = (1 / (B : ℝ)) * ∑ i : Fin B, ineqLoss P (Θ i) (M.evalPrimal (Θ i)) :=
  rfl
@[simp, grind =] theorem kinnNetworkLoss_apply_two (M : KINNNetwork k n m p) {B : ℕ}
    (Θ : Fin B → EuclideanSpace ℝ (Fin k)) :
    kinnNetworkLoss P M Θ 2 = (1 / (B : ℝ)) * ∑ i : Fin B, eqLoss P (Θ i) (M.evalPrimal (Θ i)) :=
  rfl
@[simp, grind =] theorem kinnNetworkLoss_apply_three (M : KINNNetwork k n m p) {B : ℕ}
    (Θ : Fin B → EuclideanSpace ℝ (Fin k)) : kinnNetworkLoss P M Θ 3 = (1 / (B : ℝ)) * ∑ i : Fin B,
      compLoss P (Θ i) (M.evalPrimal (Θ i)) (M.evalLambda (Θ i)) := rfl

/-- Componentwise nonnegativity of `kinnNetworkLoss` for every batch size $B \in \mathbb{N}$. -/
theorem kinnNetworkLoss_apply_nonneg (M : KINNNetwork k n m p) {B : ℕ}
    (Θ : Fin B → EuclideanSpace ℝ (Fin k)) (c : Fin 4) : 0 ≤ kinnNetworkLoss P M Θ c :=
  kinnVectorLoss_apply_nonneg P Θ (M.batchPrimal Θ) (M.batchLambda Θ) (M.batchNu Θ) c

/-- Empty-batch boundary behavior (`B = 0`) for `kinnNetworkLoss`. -/
@[simp, grind =] theorem kinnNetworkLoss_batch_zero (M : KINNNetwork k n m p)
    (Θ : Fin 0 → EuclideanSpace ℝ (Fin k)) : kinnNetworkLoss P M Θ = 0 := by
  rw [kinnNetworkLoss_def, kinnVectorLoss_batch_zero]

end BatchLossDefs

section BatchLossTheorems
variable {n k m p : ℕ}

private lemma avg_sum_eq_zero_iff {B : ℕ} [NeZero B] {f : Fin B → ℝ} (hf : ∀ i : Fin B, 0 ≤ f i) :
    (1 / (B : ℝ)) * (∑ i : Fin B, f i) = 0 ↔ ∀ i : Fin B, f i = 0 := by
  have hB : (1 : ℝ) / (B : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne B))
  rw [mul_eq_zero, or_iff_right hB, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hf i]; simp

private lemma fin4_ext_zero_iff {v : EuclideanSpace ℝ (Fin 4)} :
    v = 0 ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by
  rw [PiLp.ext_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ c ↦ by fin_cases c <;> assumption⟩

/-- **Batch Zero-Loss ↔ Batch KKT Compliance** (`Preprint.tex`, Section 3, Eq. 286): for `[NeZero
B]` with `XHat i ∈ P.domainSlice (Θ i)` and `0 ≤ LamHat i j`, `kinnVectorLoss` vanishes iff every
sample satisfies `P.IsKKTAt`. -/
theorem kinnVectorLoss_eq_zero_iff_forall_isKKTAt {P : ParametricConvexProgram n k m p}
    {B : ℕ} [NeZero B] {Θ : Fin B → EuclideanSpace ℝ (Fin k)}
    {XHat : Fin B → EuclideanSpace ℝ (Fin n)} {LamHat : Fin B → EuclideanSpace ℝ (Fin m)}
    {NHat : Fin B → EuclideanSpace ℝ (Fin p)}
    (hDom : ∀ i : Fin B, XHat i ∈ P.domainSlice (Θ i))
    (hLam : ∀ i : Fin B, ∀ j : Fin m, 0 ≤ LamHat i j) :
    kinnVectorLoss P Θ XHat LamHat NHat = 0 ↔
      ∀ i : Fin B, P.IsKKTAt (Θ i) (XHat i) (LamHat i) (NHat i) := by
  rw [fin4_ext_zero_iff, kinnVectorLoss_apply_zero, kinnVectorLoss_apply_one,
    kinnVectorLoss_apply_two, kinnVectorLoss_apply_three,
    avg_sum_eq_zero_iff fun i ↦ stationarityLoss_nonneg P (Θ i) (XHat i) (LamHat i) (NHat i),
    avg_sum_eq_zero_iff fun i ↦ ineqLoss_nonneg P (Θ i) (XHat i),
    avg_sum_eq_zero_iff fun i ↦ eqLoss_nonneg P (Θ i) (XHat i),
    avg_sum_eq_zero_iff fun i ↦ compLoss_nonneg P (Θ i) (XHat i) (LamHat i)]
  refine ⟨fun ⟨hS, hI, hE, hC⟩ i ↦
      (sampleLosses_eq_zero_iff_isKKTAt (hDom i) (hLam i)).mp ⟨hS i, hI i, hE i, hC i⟩,
    fun hkkt ↦ ?_⟩
  have hall := fun i ↦ (sampleLosses_eq_zero_iff_isKKTAt (hDom i) (hLam i)).mpr (hkkt i)
  exact ⟨fun i ↦ (hall i).1, fun i ↦ (hall i).2.1,
    fun i ↦ (hall i).2.2.1, fun i ↦ (hall i).2.2.2⟩

/-- **Batch Zero-Loss ↔ Batch KKT Compliance for `KINNNetwork`** (`Preprint.tex`, Section 3,
lines 275–296): because the ReLU head guarantees `0 ≤ M.batchLambda Θ i j` automatically, for
`[NeZero B]` and `M.batchPrimal Θ i ∈ P.domainSlice (Θ i)`, `kinnNetworkLoss P M Θ = 0` holds iff
`M`'s primal-dual predictions satisfy `P.IsKKTAt` at every sample in the batch. -/
theorem kinnNetworkLoss_eq_zero_iff_forall_isKKTAt {P : ParametricConvexProgram n k m p}
    (M : KINNNetwork k n m p) {B : ℕ} [NeZero B] {Θ : Fin B → EuclideanSpace ℝ (Fin k)}
    (hDom : ∀ i : Fin B, M.batchPrimal Θ i ∈ P.domainSlice (Θ i)) :
    kinnNetworkLoss P M Θ = 0 ↔
      ∀ i : Fin B, P.IsKKTAt (Θ i) (M.batchPrimal Θ i) (M.batchLambda Θ i) (M.batchNu Θ i) := by
  rw [kinnNetworkLoss_def]
  exact kinnVectorLoss_eq_zero_iff_forall_isKKTAt hDom (M.batchLambda_nonneg Θ)

/-- **Batch Zero-Loss Global Optimality for `KINNNetwork`**: if `M` achieves zero KKT loss on a
non-empty batch `Θ` (`[NeZero B]`) in `P.paramDom` with differentiability at `M.batchPrimal Θ i ∈
P.domainSlice (Θ i)`, then every `M.batchPrimal Θ i` is globally optimal for `P` at `Θ i`. -/
theorem forall_isOptimalAt_of_kinnNetworkLoss_eq_zero {P : ParametricConvexProgram n k m p}
    (M : KINNNetwork k n m p) {B : ℕ} [NeZero B] {Θ : Fin B → EuclideanSpace ℝ (Fin k)}
    (hθ : ∀ i : Fin B, Θ i ∈ P.paramDom)
    (hDom : ∀ i : Fin B, M.batchPrimal Θ i ∈ P.domainSlice (Θ i))
    (hCostDiff : ∀ i : Fin B, DifferentiableAt ℝ (fun x ↦ P.cost x (Θ i)) (M.batchPrimal Θ i))
    (hIneqDiff : ∀ i : Fin B, ∀ j : Fin m,
      DifferentiableAt ℝ (fun x ↦ P.ineq j x (Θ i)) (M.batchPrimal Θ i))
    (hZero : kinnNetworkLoss P M Θ = 0) :
    ∀ i : Fin B, P.IsOptimalAt (Θ i) (M.batchPrimal Θ i) := fun i ↦
  (((kinnNetworkLoss_eq_zero_iff_forall_isKKTAt M hDom).mp hZero) i).isOptimalAt
    (hθ i) (hCostDiff i) (hIneqDiff i)

section OfUnivBatch
variable {paramDom : Set (EuclideanSpace ℝ (Fin k))}
  {cost : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
  {ineq : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
  {eqMat : EuclideanSpace ℝ (Fin k) → Matrix (Fin p) (Fin n) ℝ}
  {eqVec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin p)}
  {hCost : ∀ θ ∈ paramDom, ConvexOn ℝ Set.univ (fun x ↦ cost x θ)}
  {hIneq : ∀ θ ∈ paramDom, ∀ j : Fin m, ConvexOn ℝ Set.univ (fun x ↦ ineq j x θ)}

/-- Global-domain (`ofUniv`) specialization of `kinnNetworkLoss_eq_zero_iff_forall_isKKTAt`,
requiring neither dual-nonnegativity nor domain-membership hypotheses on `M`'s outputs. -/
theorem kinnNetworkLoss_ofUniv_eq_zero_iff_forall_isKKTAt
    (M : KINNNetwork k n m p) {B : ℕ} [NeZero B] (Θ : Fin B → EuclideanSpace ℝ (Fin k)) :
    kinnNetworkLoss (ParametricConvexProgram.ofUniv paramDom cost ineq eqMat eqVec hCost hIneq)
      M Θ = 0 ↔ ∀ i : Fin B,
        (ParametricConvexProgram.ofUniv paramDom cost ineq eqMat eqVec hCost hIneq).IsKKTAt
          (Θ i) (M.batchPrimal Θ i) (M.batchLambda Θ i) (M.batchNu Θ i) :=
  kinnNetworkLoss_eq_zero_iff_forall_isKKTAt M fun _ ↦ by simp

/-- Global-domain (`ofUniv`) specialization of `forall_isOptimalAt_of_kinnNetworkLoss_eq_zero`. -/
theorem forall_isOptimalAt_ofUniv_of_kinnNetworkLoss_eq_zero
    (M : KINNNetwork k n m p) {B : ℕ} [NeZero B] {Θ : Fin B → EuclideanSpace ℝ (Fin k)}
    (hθ : ∀ i : Fin B, Θ i ∈ paramDom)
    (hCostDiff : ∀ i : Fin B, DifferentiableAt ℝ (fun x ↦ cost x (Θ i)) (M.batchPrimal Θ i))
    (hIneqDiff : ∀ i : Fin B, ∀ j : Fin m,
      DifferentiableAt ℝ (fun x ↦ ineq j x (Θ i)) (M.batchPrimal Θ i))
    (hZero : kinnNetworkLoss
      (ParametricConvexProgram.ofUniv paramDom cost ineq eqMat eqVec hCost hIneq) M Θ = 0) :
    ∀ i : Fin B,
      (ParametricConvexProgram.ofUniv paramDom cost ineq eqMat eqVec hCost hIneq).IsOptimalAt
        (Θ i) (M.batchPrimal Θ i) :=
  forall_isOptimalAt_of_kinnNetworkLoss_eq_zero M hθ (fun _ ↦ by simp) hCostDiff hIneqDiff hZero

end OfUnivBatch

/-- **Slater Batch Zero-Loss Attainment**: for any parameter batch `Θ : Fin B → ℝ^k` in
`P.paramDom` with open domain slices, Slater's condition at each `Θ i`, and optimal primal points
`XStar i` with differentiable cost and inequality slices, there exist nonnegative multipliers
`LamStar` and equality multipliers `NStar` achieving `kinnVectorLoss P Θ XStar LamStar NStar = 0`.
-/
theorem exists_dual_batches_kinnVectorLoss_eq_zero {P : ParametricConvexProgram n k m p}
    {B : ℕ} {Θ : Fin B → EuclideanSpace ℝ (Fin k)} {XStar : Fin B → EuclideanSpace ℝ (Fin n)}
    (hθ : ∀ i : Fin B, Θ i ∈ P.paramDom) (hOpen : ∀ i : Fin B, IsOpen (P.domainSlice (Θ i)))
    (hCostDiff : ∀ i : Fin B, DifferentiableAt ℝ (fun x ↦ P.cost x (Θ i)) (XStar i))
    (hIneqDiff : ∀ i : Fin B, ∀ j : Fin m,
      DifferentiableAt ℝ (fun x ↦ P.ineq j x (Θ i)) (XStar i))
    (hSlater : ∀ i : Fin B, P.HasSlaterAt (Θ i))
    (hOpt : ∀ i : Fin B, P.IsOptimalAt (Θ i) (XStar i)) :
    ∃ (LamStar : Fin B → EuclideanSpace ℝ (Fin m)) (NStar : Fin B → EuclideanSpace ℝ (Fin p)),
      (∀ i : Fin B, ∀ j : Fin m, 0 ≤ LamStar i j) ∧
        kinnVectorLoss P Θ XStar LamStar NStar = 0 := by
  classical
  have hex : ∀ i : Fin B, ∃ (lam : EuclideanSpace ℝ (Fin m)) (ν : EuclideanSpace ℝ (Fin p)),
      P.IsKKTAt (Θ i) (XStar i) lam ν := fun i ↦
    P.exists_isKKTAt_of_isOpen_of_isOptimalAt (hθ i) (hOpen i) (hCostDiff i) (hIneqDiff i)
      (hSlater i) (hOpt i)
  choose LamStar NStar hkkt using hex
  refine ⟨LamStar, NStar, fun i j ↦ (hkkt i).lam_nonneg j, ?_⟩
  have hzero := fun i ↦
    (sampleLosses_eq_zero_iff_isKKTAt (hOpt i).mem_domainSlice (hkkt i).lam_nonneg).mpr (hkkt i)
  rw [fin4_ext_zero_iff]
  exact ⟨by simp [fun i ↦ (hzero i).1], by simp [fun i ↦ (hzero i).2.1],
    by simp [fun i ↦ (hzero i).2.2.1], by simp [fun i ↦ (hzero i).2.2.2]⟩

end BatchLossTheorems

/-! ### 3. Section 4 Generator Program (`ParametricConvexProgram 2 7 7 0`) and Network Witnesses -/

section GeneratorProgramAndWitnesses

/-- Convexity of every scalar affine residual `x ↦ (A *ᵥ x) j - c` on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_mulVec_sub {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℝ) (c : ℝ) (j : Fin r) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦ (A *ᵥ x.ofLp) j - c) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact le_of_eq (by linear_combination c * hab)

/-- Section 4 renewable generator active-reactive setpoint projection problem instantiated as a
standard-form `ParametricConvexProgram 2 7 7 0` (`n = 2`, `k = 7`, `m = 7`, `p = 0`), with
parameter domain `{θ | (generatorParamsOfTheta θ).IsValid}`, cost `setpointObj (setpointOfTheta θ)`,
and sign-repaired polyhedral constraints `generatorG *ᵥ x - generatorH ≤ 0`. -/
noncomputable def generatorProgram : ParametricConvexProgram 2 7 7 0 :=
  ParametricConvexProgram.ofUniv
    {θ : EuclideanSpace ℝ (Fin 7) | (generatorParamsOfTheta θ).IsValid}
    (fun x θ ↦ setpointObj (setpointOfTheta θ) x)
    (fun j x θ ↦ (generatorG (generatorParamsOfTheta θ) *ᵥ x.ofLp) j -
      (generatorH (generatorParamsOfTheta θ)) j)
    (fun _ ↦ 0) (fun _ ↦ 0) (fun θ _ ↦ convexOn_setpointObj (setpointOfTheta θ))
    (fun θ _ j ↦ convexOn_mulVec_sub (generatorG (generatorParamsOfTheta θ))
      ((generatorH (generatorParamsOfTheta θ)) j) j)
theorem generatorProgram_def :
    generatorProgram = ParametricConvexProgram.ofUniv
      {θ : EuclideanSpace ℝ (Fin 7) | (generatorParamsOfTheta θ).IsValid}
      (fun x θ ↦ setpointObj (setpointOfTheta θ) x)
      (fun j x θ ↦ (generatorG (generatorParamsOfTheta θ) *ᵥ x.ofLp) j -
        (generatorH (generatorParamsOfTheta θ)) j)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun θ _ ↦ convexOn_setpointObj (setpointOfTheta θ))
      (fun θ _ j ↦ convexOn_mulVec_sub (generatorG (generatorParamsOfTheta θ))
        ((generatorH (generatorParamsOfTheta θ)) j) j) := rfl

@[simp, grind =] theorem mem_paramDom_generatorProgram_iff {θ : EuclideanSpace ℝ (Fin 7)} :
    θ ∈ generatorProgram.paramDom ↔ (generatorParamsOfTheta θ).IsValid := by
  rw [generatorProgram_def, ParametricConvexProgram.ofUniv_paramDom, Set.mem_ofPred_eq]
/-- Every `7`-dimensional parameter vector in `InTrainingSupport` belongs to
`generatorProgram.paramDom`. -/
theorem mem_paramDom_generatorProgram_of_inTrainingSupport {θ : EuclideanSpace ℝ (Fin 7)}
    (hθ : InTrainingSupport θ) : θ ∈ generatorProgram.paramDom :=
  mem_paramDom_generatorProgram_iff.mpr (isValid_generatorParamsOfTheta hθ)

@[simp, grind =] theorem domainSlice_generatorProgram (θ : EuclideanSpace ℝ (Fin 7)) :
    generatorProgram.domainSlice θ = Set.univ := by
  rw [generatorProgram_def, ParametricConvexProgram.domainSlice_ofUniv]
/-- Every primal domain slice of `generatorProgram` is open in $\mathbb{R}^2$. -/
theorem isOpen_domainSlice_generatorProgram (θ : EuclideanSpace ℝ (Fin 7)) :
    IsOpen (generatorProgram.domainSlice θ) := by
  rw [domainSlice_generatorProgram]; exact isOpen_univ

@[simp, grind =] theorem cost_generatorProgram (x : EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin 7)) :
    generatorProgram.cost x θ = setpointObj (setpointOfTheta θ) x := rfl
@[simp, grind =] theorem ineq_generatorProgram (j : Fin 7) (x : EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin 7)) :
    generatorProgram.ineq j x θ = (generatorG (generatorParamsOfTheta θ) *ᵥ x.ofLp) j -
      (generatorH (generatorParamsOfTheta θ)) j := rfl
@[simp, grind =] theorem eqMat_generatorProgram (θ : EuclideanSpace ℝ (Fin 7)) :
    generatorProgram.eqMat θ = 0 := rfl
@[simp, grind =] theorem eqVec_generatorProgram (θ : EuclideanSpace ℝ (Fin 7)) :
    generatorProgram.eqVec θ = 0 := rfl

/-- For every $\theta \in \mathbb{R}^7$, `generatorProgram.feasibleSetAt θ` coincides with
`repairedPolyhedron (generatorParamsOfTheta θ)`. -/
theorem feasibleSetAt_generatorProgram_eq_repairedPolyhedron (θ : EuclideanSpace ℝ (Fin 7)) :
    generatorProgram.feasibleSetAt θ = repairedPolyhedron (generatorParamsOfTheta θ) := by
  ext x
  simp only [ParametricConvexProgram.mem_feasibleSetAt_iff,
    ParametricConvexProgram.isFeasibleAt_iff, domainSlice_generatorProgram, mem_univ,
    ineq_generatorProgram, eqMat_generatorProgram, eqVec_generatorProgram, map_zero,
    LinearMap.zero_apply, sub_self, and_true, true_and, mem_repairedPolyhedron_iff]

/-- For valid physical generator parameters `(generatorParamsOfTheta θ).IsValid`,
`generatorProgram.feasibleSetAt θ = generatorFeasibleSet (generatorParamsOfTheta θ)`. -/
theorem feasibleSetAt_generatorProgram {θ : EuclideanSpace ℝ (Fin 7)}
    (hθ : (generatorParamsOfTheta θ).IsValid) :
    generatorProgram.feasibleSetAt θ = generatorFeasibleSet (generatorParamsOfTheta θ) := by
  rw [feasibleSetAt_generatorProgram_eq_repairedPolyhedron,
    repairedPolyhedron_eq_generatorFeasibleSet_of_isValid hθ]

/-- Exact characterization of `generatorProgram.IsOptimalAt` via the Hilbert-space setpoint
projection `optimalSetpoint`: $x$ is globally optimal at $\theta$ iff $x = \Pi_{\mathcal{D}}(a)$. -/
theorem isOptimalAt_generatorProgram_iff_eq_optimalSetpoint {θ : EuclideanSpace ℝ (Fin 7)}
    (hθ : (generatorParamsOfTheta θ).IsValid) (x : EuclideanSpace ℝ (Fin 2)) :
    generatorProgram.IsOptimalAt θ x ↔
      x = optimalSetpoint (generatorParamsOfTheta θ) hθ (setpointOfTheta θ) := by
  rw [ParametricConvexProgram.isOptimalAt_iff, ← ParametricConvexProgram.mem_feasibleSetAt_iff,
    feasibleSetAt_generatorProgram hθ]
  exact (eq_optimalSetpoint_iff_isMinOn (generatorParamsOfTheta θ) hθ (setpointOfTheta θ) x).symm

/-- Slater's strict feasibility condition holds for `generatorProgram` whenever
`(generatorParamsOfTheta θ).HasPosMaxPower`, witnessed by `generatorSlaterPoint`. -/
theorem hasSlaterAt_generatorProgram {θ : EuclideanSpace ℝ (Fin 7)}
    (hgp : (generatorParamsOfTheta θ).HasPosMaxPower) : generatorProgram.HasSlaterAt θ :=
  ⟨generatorSlaterPoint (generatorParamsOfTheta θ), by simp,
    fun j ↦ generatorG_mulVec_generatorSlaterPoint_sub_lt_zero hgp j, by ext i; exact Fin.elim0 i⟩

/-- Differentiability of `x ↦ generatorProgram.cost x θ` at every $x \in \mathbb{R}^2$. -/
theorem differentiableAt_cost_generatorProgram (θ : EuclideanSpace ℝ (Fin 7))
    (x : EuclideanSpace ℝ (Fin 2)) : DifferentiableAt ℝ (fun z ↦ generatorProgram.cost z θ) x :=
  (hasGradientAt_setpointObj (setpointOfTheta θ) x).hasFDerivAt.differentiableAt

/-- Exact primal Riesz gradient of each polyhedral inequality constraint of `generatorProgram`: row
$j$ of `generatorG (generatorParamsOfTheta θ)`. -/
theorem hasGradientAt_ineq_generatorProgram (θ : EuclideanSpace ℝ (Fin 7)) (j : Fin 7)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun z ↦ generatorProgram.ineq j z θ)
      (WithLp.toLp 2 fun l : Fin 2 ↦ generatorG (generatorParamsOfTheta θ) j l) x := by
  let rowVec : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 fun l : Fin 2 ↦ generatorG (generatorParamsOfTheta θ) j l
  have hfeq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ generatorProgram.ineq j z θ) =
      fun z ↦ ⟪rowVec, z⟫_ℝ - (generatorH (generatorParamsOfTheta θ)) j := by
    ext z
    simp only [ineq_generatorProgram, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.mulVec, dotProduct, rowVec, sub_left_inj]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hfeq, hasGradientAt_iff_hasFDerivAt]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) rowVec).hasFDerivAt.sub_const _

/-- Differentiability of `x ↦ generatorProgram.ineq j x θ` at every $x \in \mathbb{R}^2$. -/
theorem differentiableAt_ineq_generatorProgram (θ : EuclideanSpace ℝ (Fin 7)) (j : Fin 7)
    (x : EuclideanSpace ℝ (Fin 2)) : DifferentiableAt ℝ (fun z ↦ generatorProgram.ineq j z θ) x :=
  (hasGradientAt_ineq_generatorProgram θ j x).hasFDerivAt.differentiableAt

/-- Closed-form stationarity residual of `generatorProgram`:
`(xHat - setpointOfTheta θ) + G(θ)^T lamHat`. -/
theorem stationarityResidualVec_generatorProgram (θ : EuclideanSpace ℝ (Fin 7))
    (xHat : EuclideanSpace ℝ (Fin 2)) (lamHat : EuclideanSpace ℝ (Fin 7))
    (νHat : EuclideanSpace ℝ (Fin 0)) :
    stationarityResidualVec generatorProgram θ xHat lamHat νHat =
      (xHat - setpointOfTheta θ) +
        Matrix.toEuclideanLin (generatorG (generatorParamsOfTheta θ))ᵀ lamHat := by
  rw [stationarityResidualVec_def]
  have hcost : gradient (fun x ↦ generatorProgram.cost x θ) xHat = xHat - setpointOfTheta θ :=
    gradient_setpointObj (setpointOfTheta θ) xHat
  have hineq : ∀ j : Fin 7, gradient (fun x ↦ generatorProgram.ineq j x θ) xHat =
      WithLp.toLp 2 fun l : Fin 2 ↦ generatorG (generatorParamsOfTheta θ) j l :=
    fun j ↦ (hasGradientAt_ineq_generatorProgram θ j xHat).gradient
  rw [hcost, eqMat_generatorProgram, Fin.sum_univ_seven]; ext l
  simp only [hineq, transpose_zero, map_zero, LinearMap.zero_apply, add_zero, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, add_right_inj, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_seven, transpose_apply]
  ring

/-- Closed-form Euclidean stationarity loss `‖(xHat - setpointOfTheta θ) + G(θ)^T lamHat‖`. -/
theorem stationarityLoss_generatorProgram (θ : EuclideanSpace ℝ (Fin 7))
    (xHat : EuclideanSpace ℝ (Fin 2)) (lamHat : EuclideanSpace ℝ (Fin 7))
    (νHat : EuclideanSpace ℝ (Fin 0)) :
    stationarityLoss generatorProgram θ xHat lamHat νHat =
      ‖(xHat - setpointOfTheta θ) +
        Matrix.toEuclideanLin (generatorG (generatorParamsOfTheta θ))ᵀ lamHat‖ := by
  rw [stationarityLoss_def, stationarityResidualVec_generatorProgram]

/-- Because `generatorProgram` has `p = 0` equality constraints, `eqResidualVec` vanishes. -/
@[simp, grind =] theorem eqResidualVec_generatorProgram_eq_zero (θ : EuclideanSpace ℝ (Fin 7))
    (xHat : EuclideanSpace ℝ (Fin 2)) :
    eqResidualVec generatorProgram θ xHat = 0 := by ext i; exact Fin.elim0 i

/-- Identical vanishing of the sample equality loss $\mathcal{L}_E^{(i)} = 0$ on
`generatorProgram`, explaining the omission of $\mathcal{L}_E$ in Section 4.2 (Eq. 458). -/
@[simp, grind =] theorem eqLoss_generatorProgram_eq_zero (θ : EuclideanSpace ℝ (Fin 7))
    (xHat : EuclideanSpace ℝ (Fin 2)) : eqLoss generatorProgram θ xHat = 0 := by
  rw [eqLoss_def, eqResidualVec_generatorProgram_eq_zero, norm_zero]

/-- Identical vanishing of the third (`c = 2`, equality) component of `kinnVectorLoss` on
`generatorProgram` for every batch size $B$. -/
theorem kinnVectorLoss_generatorProgram_apply_two {B : ℕ}
    (Θ : Fin B → EuclideanSpace ℝ (Fin 7)) (XHat : Fin B → EuclideanSpace ℝ (Fin 2))
    (LamHat : Fin B → EuclideanSpace ℝ (Fin 7)) (NHat : Fin B → EuclideanSpace ℝ (Fin 0)) :
    kinnVectorLoss generatorProgram Θ XHat LamHat NHat 2 = 0 := by
  simp [eqLoss_generatorProgram_eq_zero]

/-- Identical vanishing of the third (`c = 2`, equality) component of `kinnNetworkLoss` on
`generatorProgram` for every `KINNNetwork 7 2 7 0` and batch `Θ`. -/
theorem kinnNetworkLoss_generatorProgram_apply_two (M : KINNNetwork 7 2 7 0)
    {B : ℕ} (Θ : Fin B → EuclideanSpace ℝ (Fin 7)) :
    kinnNetworkLoss generatorProgram M Θ 2 = 0 := by
  rw [kinnNetworkLoss_def, kinnVectorLoss_generatorProgram_apply_two]

private lemma forall_fin2_iff {Q : Fin 2 → Prop} : (∀ i : Fin 2, Q i) ↔ Q 0 ∧ Q 1 :=
  ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩
private lemma forall_fin7_iff {Q : Fin 7 → Prop} :
    (∀ i : Fin 7, Q i) ↔ Q 0 ∧ Q 1 ∧ Q 2 ∧ Q 3 ∧ Q 4 ∧ Q 5 ∧ Q 6 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩,
   fun ⟨h0, h1, h2, h3, h4, h5, h6⟩ i ↦ by fin_cases i <;> assumption⟩

private def joinKINNHead {n m p : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (ν : EuclideanSpace ℝ (Fin p)) : Fin (n + m + p) → ℝ :=
  Fin.addCases (Fin.addCases x.ofLp lam.ofLp) ν.ofLp
private lemma splitKINNHead_joinKINNHead {n m p : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (ν : EuclideanSpace ℝ (Fin p))
    (hlam : ∀ j : Fin m, 0 ≤ lam j) :
    splitKINNHead (joinKINNHead x lam ν) = (x, lam, ν) :=
  Prod.ext (by ext j; simp [joinKINNHead])
    (Prod.ext (by ext j; simp [joinKINNHead, reluScalar_of_nonneg (hlam j)])
      (by ext j; simp [joinKINNHead]))

private noncomputable def twoSampleKINNNetwork {k' n m p : ℕ}
    (θ₀ θ₁ : EuclideanSpace ℝ (Fin (k' + 1)))
    (y₀ y₁ : Fin (n + m + p) → ℝ) : KINNNetwork (k' + 1) n m p :=
  let δ : ℝ := θ₁ 0 - θ₀ 0
  let L₁ : NeuralNetwork.AffineLayer (k' + 1) 2 :=
    { weight := Matrix.of fun r c ↦ if c = 0 then (if r = 0 then 1 / δ else -1 / δ) else 0
      bias := ![-θ₀ 0 / δ, θ₁ 0 / δ] }
  let L₂ : NeuralNetwork.AffineLayer 2 (n + m + p) :=
    { weight := Matrix.of fun r c ↦ if c = 0 then y₁ r else y₀ r, bias := 0 }
  ⟨⟨k' + 1, n + m + p, NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.single L₂)⟩,
    reluScalar, rfl, rfl⟩

private lemma twoSampleKINNNetwork_props {k' n m p : ℕ}
    {θ₀ θ₁ : EuclideanSpace ℝ (Fin (k' + 1))} (hlt : θ₀ 0 < θ₁ 0) (hout : 0 < n + m + p)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) (lam₀ lam₁ : EuclideanSpace ℝ (Fin m))
    (ν₀ ν₁ : EuclideanSpace ℝ (Fin p))
    (hlam₀ : ∀ j : Fin m, 0 ≤ lam₀ j) (hlam₁ : ∀ j : Fin m, 0 ≤ lam₁ j) :
    let M := twoSampleKINNNetwork θ₀ θ₁ (joinKINNHead x₀ lam₀ ν₀) (joinKINNHead x₁ lam₁ ν₁)
    M.net.length = 2 ∧ M.net.HasPosDims ∧ Continuous M.act ∧
      M.eval θ₀ = (x₀, lam₀, ν₀) ∧ M.eval θ₁ = (x₁, lam₁, ν₁) := by
  intro M
  set δ : ℝ := θ₁ 0 - θ₀ 0
  have hδ_ne : δ ≠ 0 := (sub_pos.mpr hlt).ne'
  let y₀ := joinKINNHead x₀ lam₀ ν₀; let y₁ := joinKINNHead x₁ lam₁ ν₁
  let L₁ : NeuralNetwork.AffineLayer (k' + 1) 2 :=
    { weight := Matrix.of fun r c ↦ if c = 0 then (if r = 0 then 1 / δ else -1 / δ) else 0
      bias := ![-θ₀ 0 / δ, θ₁ 0 / δ] }
  let L₂ : NeuralNetwork.AffineLayer 2 (n + m + p) :=
    { weight := Matrix.of fun r c ↦ if c = 0 then y₁ r else y₀ r, bias := 0 }
  have hpos : M.net.HasPosDims :=
    (NeuralNetwork.ANN.hasPosDims_mk _ _ _).mpr ((NeuralNetwork.ANNChain.hasPosDims_cons _ _).mpr
      ⟨Nat.succ_pos k', (NeuralNetwork.ANNChain.hasPosDims_single _).mpr ⟨by omega, hout⟩⟩)
  have heval₁ : ∀ u : Fin (k' + 1) → ℝ, L₁.eval u = ![(u 0 - θ₀ 0) / δ, (θ₁ 0 - u 0) / δ] := by
    intro u; rw [funext_iff, forall_fin2_iff]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    refine ⟨?_, ?_⟩
    · simp only [NeuralNetwork.AffineLayer.eval_apply, L₁, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Fin.isValue, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, Matrix.cons_val_zero]; ring
    · simp only [NeuralNetwork.AffineLayer.eval_apply, L₁, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Fin.isValue, ite_eq_right_iff.mpr fun h ↦ (h10 h).elim, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.cons_val_one,
        Matrix.cons_val_zero]; ring
  have hact₀ : NeuralNetwork.multidimAct reluScalar (L₁.eval θ₀.ofLp) = ![0, 1] := by
    rw [heval₁, funext_iff, forall_fin2_iff]
    have hdiv₁ : (θ₁ 0 - θ₀.ofLp 0) / δ = 1 := div_self hδ_ne
    exact ⟨by simp, by simp [hdiv₁, reluScalar_of_nonneg zero_le_one]⟩
  have hact₁ : NeuralNetwork.multidimAct reluScalar (L₁.eval θ₁.ofLp) = ![1, 0] := by
    rw [heval₁, funext_iff, forall_fin2_iff]
    have hdiv₀ : (θ₁.ofLp 0 - θ₀ 0) / δ = 1 := div_self hδ_ne
    exact ⟨by simp [hdiv₀, reluScalar_of_nonneg zero_le_one], by simp⟩
  have hreal₀ : M.net.realizeAt M.act M.inDim_eq M.outDim_eq θ₀.ofLp = y₀ := by
    change L₂.eval (NeuralNetwork.multidimAct reluScalar (L₁.eval θ₀.ofLp)) = y₀
    rw [hact₀]; ext r; simp [L₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hreal₁ : M.net.realizeAt M.act M.inDim_eq M.outDim_eq θ₁.ofLp = y₁ := by
    change L₂.eval (NeuralNetwork.multidimAct reluScalar (L₁.eval θ₁.ofLp)) = y₁
    rw [hact₁]; ext r; simp [L₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨rfl, hpos, continuous_reluScalar,
    by rw [KINNNetwork.eval_def, hreal₀, splitKINNHead_joinKINNHead x₀ lam₀ ν₀ hlam₀],
    by rw [KINNNetwork.eval_def, hreal₁, splitKINNHead_joinKINNHead x₁ lam₁ ν₁ hlam₁]⟩

/-- **Concrete Non-Vacuity Witness on `coupledParametricWitness`** (`n = 2, k = 2, m = 1, p = 1`):
an explicit two-layer ReLU `KINNNetwork 2 2 1 1` (`length = 2`, `HasPosDims`, continuous activation)
achieves `kinnNetworkLoss = 0` and global primal optimality across `Θ = ![(1/2, 0), (2, 1)]`,
spanning both strictly inactive ($\hat{\lambda}_0 = 0, \hat{\nu}_0 \ne 0$) and strictly active
($\hat{\lambda}_0 > 0, \hat{\nu}_0 \ne 0$) nonlinear disk regimes. -/
theorem exists_kinnNetwork_zero_loss_coupledWitness :
    ∃ (M : KINNNetwork 2 2 1 1) (Θ : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      M.net.length = 2 ∧ M.net.HasPosDims ∧ Continuous M.act ∧
        kinnNetworkLoss coupledParametricWitness M Θ = 0 ∧
        (∀ i : Fin 2, coupledParametricWitness.IsOptimalAt (Θ i) (M.batchPrimal Θ i)) ∧
        M.batchLambda Θ 0 0 = 0 ∧ 0 < M.batchLambda Θ 1 0 ∧
        M.batchNu Θ 0 0 ≠ 0 ∧ M.batchNu Θ 1 0 ≠ 0 := by
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  let θ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  let Θ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![θ₀, θ₁]
  have hkkt₀ := isKKTAt_coupledParametricWitness θ₀
  have hkkt₁ := isKKTAt_coupledParametricWitness θ₁
  obtain ⟨hAct_lam, hAct_nu, -, hInact_lam, hInact_nu, -⟩ :=
    coupledParametricWitness_active_and_inactive_regimes
  obtain ⟨hlen, hpos, hcont, hev₀, hev₁⟩ :=
    twoSampleKINNNetwork_props (by change (1 / 2 : ℝ) < 2; norm_num : θ₀ 0 < θ₁ 0)
      (by omega : 0 < 2 + 1 + 1) (coupledWitnessPrimal θ₀) (coupledWitnessPrimal θ₁)
      (coupledWitnessDualIneq θ₀) (coupledWitnessDualIneq θ₁)
      (coupledWitnessDualEq θ₀) (coupledWitnessDualEq θ₁) hkkt₀.lam_nonneg hkkt₁.lam_nonneg
  let M : KINNNetwork 2 2 1 1 := twoSampleKINNNetwork θ₀ θ₁
    (joinKINNHead (coupledWitnessPrimal θ₀) (coupledWitnessDualIneq θ₀) (coupledWitnessDualEq θ₀))
    (joinKINNHead (coupledWitnessPrimal θ₁) (coupledWitnessDualIneq θ₁) (coupledWitnessDualEq θ₁))
  have hP₀ : M.evalPrimal θ₀ = coupledWitnessPrimal θ₀ := congrArg Prod.fst hev₀
  have hL₀ : M.evalLambda θ₀ = coupledWitnessDualIneq θ₀ :=
    congrArg Prod.fst (congrArg Prod.snd hev₀)
  have hN₀ : M.evalNu θ₀ = coupledWitnessDualEq θ₀ := congrArg Prod.snd (congrArg Prod.snd hev₀)
  have hP₁ : M.evalPrimal θ₁ = coupledWitnessPrimal θ₁ := congrArg Prod.fst hev₁
  have hL₁ : M.evalLambda θ₁ = coupledWitnessDualIneq θ₁ :=
    congrArg Prod.fst (congrArg Prod.snd hev₁)
  have hN₁ : M.evalNu θ₁ = coupledWitnessDualEq θ₁ := congrArg Prod.snd (congrArg Prod.snd hev₁)
  have hBatchKKT : ∀ i : Fin 2, coupledParametricWitness.IsKKTAt (Θ i) (M.batchPrimal Θ i)
      (M.batchLambda Θ i) (M.batchNu Θ i) := forall_fin2_iff.mpr
    ⟨by change coupledParametricWitness.IsKKTAt θ₀ (M.evalPrimal θ₀) (M.evalLambda θ₀)
          (M.evalNu θ₀); rwa [hP₀, hL₀, hN₀],
     by change coupledParametricWitness.IsKKTAt θ₁ (M.evalPrimal θ₁) (M.evalLambda θ₁)
          (M.evalNu θ₁); rwa [hP₁, hL₁, hN₁]⟩
  have hDom : ∀ i : Fin 2, M.batchPrimal Θ i ∈ coupledParametricWitness.domainSlice (Θ i) :=
    fun i ↦ (hBatchKKT i).mem_domainSlice
  have hZero : kinnNetworkLoss coupledParametricWitness M Θ = 0 :=
    (kinnNetworkLoss_eq_zero_iff_forall_isKKTAt M hDom).mpr hBatchKKT
  refine ⟨M, Θ, hlen, hpos, hcont, hZero, forall_isOptimalAt_of_kinnNetworkLoss_eq_zero M
    (fun i ↦ mem_paramDom_coupledParametricWitness (Θ i)) hDom
    (fun i ↦ differentiableAt_cost_coupledParametricWitness (Θ i) (M.batchPrimal Θ i))
    (fun i j ↦ differentiableAt_ineq_coupledParametricWitness (Θ i) j (M.batchPrimal Θ i)) hZero,
    by change M.evalLambda θ₀ 0 = 0; rwa [hL₀], by change 0 < M.evalLambda θ₁ 0; rwa [hL₁],
    by change M.evalNu θ₀ 0 ≠ 0; rwa [hN₀], by change M.evalNu θ₁ 0 ≠ 0; rwa [hN₁]⟩

private lemma inTrainingSupport_gen1 {aP : ℝ} (ha₀ : 0 ≤ aP) (ha₁ : aP ≤ 1) :
    InTrainingSupport (WithLp.toLp 2 ![aP, 0, 3 / 10, 2 / 10, 3 / 10, 15 / 100, 3 / 10]) := by
  rw [inTrainingSupport_iff]
  change 0 ≤ aP ∧ aP ≤ 1 ∧ -1 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 ∧ 2 / 10 ≤ (3 / 10 : ℝ) ∧
    (3 / 10 : ℝ) ≤ 8 / 10 ∧ 0 < (2 / 10 : ℝ) ∧ (2 / 10 : ℝ) < 3 / 10 ∧ 2 / 10 ≤ (3 / 10 : ℝ) ∧
    (3 / 10 : ℝ) ≤ 8 / 10 ∧ 0 < (15 / 100 : ℝ) ∧ (15 / 100 : ℝ) ≤ 3 / 10 ∧ 0 ≤ (3 / 10 : ℝ) ∧
    (3 / 10 : ℝ) ≤ 3 / 10
  exact ⟨ha₀, ha₁, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma mem_gen1Feasible_of_axis {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 3 / 10) :
    (WithLp.toLp 2 ![p, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      generatorFeasibleSet (generator1Params (3 / 10)) := by
  rw [mem_generatorFeasibleSet_iff, tau1_generator1Params, rho1_generator1Params,
    tau2_generator1Params, rho2_generator1Params, generator1Params_def]
  change 0 ≤ p ∧ p ≤ 3 / 10 ∧ -(3 / 10 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 3 / 10 ∧
    (0 : ℝ) ≤ (-3 / 2) * p + 3 / 5 ∧ (3 / 2 : ℝ) * p + -3 / 5 ≤ 0
  exact ⟨hp₀, hp₁, by norm_num, by norm_num, by linarith, by linarith⟩

/-- **Concrete Non-Vacuity Witness on Section 4's `generatorProgram`** (`n = 2, k = 7, m = 7,
p = 0`): on Gym-ANM Generator 1 (`[0.3, 0.2, 0.3, 0.15]`, $P^{\mathrm{(max)}}_{g,t} = 0.3$), an
explicit two-layer ReLU `KINNNetwork 7 2 7 0` (`length = 2`, `HasPosDims`, continuous activation)
and a `B = 2` batch `Θ` in `InTrainingSupport` spanning interior setpoint $(0.1, 0)$
($\hat{\lambda}^{(0)} = 0$) and boundary-projected setpoint $(0.5, 0) \mapsto (0.3, 0)$
($\hat{\lambda}^{(1)}_2 = 1/5 > 0$) achieve `kinnNetworkLoss generatorProgram M Θ = 0` and global
primal optimality. -/
theorem exists_kinnNetwork_zero_loss_generatorProgram :
    ∃ (M : KINNNetwork 7 2 7 0) (Θ : Fin 2 → EuclideanSpace ℝ (Fin 7)),
      M.net.length = 2 ∧ M.net.HasPosDims ∧ Continuous M.act ∧
        (∀ i : Fin 2, InTrainingSupport (Θ i)) ∧
        (∀ i : Fin 2, (generatorParamsOfTheta (Θ i)).HasPosMaxPower) ∧
        kinnNetworkLoss generatorProgram M Θ = 0 ∧
        (∀ i : Fin 2, generatorProgram.IsOptimalAt (Θ i) (M.batchPrimal Θ i)) ∧
        M.batchLambda Θ 0 = 0 ∧ 0 < M.batchLambda Θ 1 2 := by
  let θ₀ : EuclideanSpace ℝ (Fin 7) :=
    WithLp.toLp 2 ![1 / 10, 0, 3 / 10, 2 / 10, 3 / 10, 15 / 100, 3 / 10]
  let θ₁ : EuclideanSpace ℝ (Fin 7) :=
    WithLp.toLp 2 ![1 / 2, 0, 3 / 10, 2 / 10, 3 / 10, 15 / 100, 3 / 10]
  let Θ : Fin 2 → EuclideanSpace ℝ (Fin 7) := ![θ₀, θ₁]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 10, 0]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 10, 0]
  let lam₀ : EuclideanSpace ℝ (Fin 7) := 0
  let lam₁ : EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2 ![0, 0, 1 / 5, 0, 0, 0, 0]
  let νZero : EuclideanSpace ℝ (Fin 0) := 0
  have hgp₀ : generatorParamsOfTheta θ₀ = generator1Params (3 / 10) := by
    rw [generatorParamsOfTheta_def, generator1Params_def]; rfl
  have hgp₁ : generatorParamsOfTheta θ₁ = generator1Params (3 / 10) := by
    rw [generatorParamsOfTheta_def, generator1Params_def]; rfl
  have hsupp₀ : InTrainingSupport θ₀ := inTrainingSupport_gen1 (by norm_num) (by norm_num)
  have hsupp₁ : InTrainingSupport θ₁ := inTrainingSupport_gen1 (by norm_num) (by norm_num)
  have hSupp : ∀ i : Fin 2, InTrainingSupport (Θ i) := forall_fin2_iff.mpr ⟨hsupp₀, hsupp₁⟩
  have hposMax : ∀ i : Fin 2, (generatorParamsOfTheta (Θ i)).HasPosMaxPower := forall_fin2_iff.mpr
    ⟨hasPosMaxPower_generatorParamsOfTheta hsupp₀ (by change (0 : ℝ) < 3 / 10; norm_num),
     hasPosMaxPower_generatorParamsOfTheta hsupp₁ (by change (0 : ℝ) < 3 / 10; norm_num)⟩
  have hlam₀_nn : ∀ j : Fin 7, 0 ≤ lam₀ j := fun _ ↦ le_rfl
  have hlam₁_nn : ∀ j : Fin 7, 0 ≤ lam₁ j := by
    rw [forall_fin7_iff]; change 0 ≤ (0 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ 0 ≤ (1 / 5 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧
      0 ≤ (0 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ 0 ≤ (0 : ℝ); norm_num
  have hkkt₀ : generatorProgram.IsKKTAt θ₀ x₀ lam₀ νZero := by
    have hfeas : generatorProgram.IsFeasibleAt θ₀ x₀ := by
      rw [← ParametricConvexProgram.mem_feasibleSetAt_iff,
        feasibleSetAt_generatorProgram (isValid_generatorParamsOfTheta hsupp₀), hgp₀]
      exact mem_gen1Feasible_of_axis (by norm_num) (by norm_num)
    have hstat : stationarityResidualVec generatorProgram θ₀ x₀ lam₀ νZero = 0 := by
      rw [stationarityResidualVec_generatorProgram]
      ext l; fin_cases l <;> simp [lam₀, x₀, θ₀, setpointOfTheta_def]
    rw [generatorProgram.isKKTAt_iff, ← stationarityResidualVec_def]
    exact ⟨hfeas.mem_domainSlice, hfeas.eq_con, hfeas.ineq_nonpos, hlam₀_nn,
      fun _ ↦ by simp [lam₀], hstat⟩
  have hkkt₁ : generatorProgram.IsKKTAt θ₁ x₁ lam₁ νZero := by
    have hfeas : generatorProgram.IsFeasibleAt θ₁ x₁ := by
      rw [← ParametricConvexProgram.mem_feasibleSetAt_iff,
        feasibleSetAt_generatorProgram (isValid_generatorParamsOfTheta hsupp₁), hgp₁]
      exact mem_gen1Feasible_of_axis (by norm_num) (by norm_num)
    have hcompl : ∀ j : Fin 7, lam₁ j * generatorProgram.ineq j x₁ θ₁ = 0 := by
      rw [forall_fin7_iff]
      simp only [ineq_generatorProgram, hgp₁, Fin.isValue, generatorG_mulVec_two,
        generatorH_apply_two, generator1Params_def]
      exact ⟨by change (0 : ℝ) * _ = 0; ring, by change (0 : ℝ) * _ = 0; ring,
        by change (1 / 5 : ℝ) * ((3 / 10 : ℝ) - 3 / 10) = 0; norm_num,
        by change (0 : ℝ) * _ = 0; ring, by change (0 : ℝ) * _ = 0; ring,
        by change (0 : ℝ) * _ = 0; ring, by change (0 : ℝ) * _ = 0; ring⟩
    have hstat : stationarityResidualVec generatorProgram θ₁ x₁ lam₁ νZero = 0 := by
      rw [stationarityResidualVec_generatorProgram, hgp₁, PiLp.ext_iff, forall_fin2_iff]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply, setpointOfTheta_apply_zero,
        setpointOfTheta_apply_one, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, transpose_apply, generatorG_def, Matrix.of_apply, Fin.sum_univ_seven,
        Fin.isValue]
      constructor
      · change (3 / 10 : ℝ) - 1 / 2 + ((-1) * 0 + 1 * 0 + 1 * (1 / 5) + 0 * 0 + 0 * 0 +
          (-(generator1Params (3 / 10)).tau1) * 0 + (generator1Params (3 / 10)).tau2 * 0) = 0
        norm_num
      · change (0 : ℝ) - 0 +
          (0 * 0 + 0 * 0 + 0 * (1 / 5) + (-1) * 0 + 1 * 0 + 1 * 0 + (-1) * 0) = 0; norm_num
    rw [generatorProgram.isKKTAt_iff, ← stationarityResidualVec_def]
    exact ⟨hfeas.mem_domainSlice, hfeas.eq_con, hfeas.ineq_nonpos, hlam₁_nn, hcompl, hstat⟩
  obtain ⟨hlen, hpos, hcont, hev₀, hev₁⟩ :=
    twoSampleKINNNetwork_props (by change (1 / 10 : ℝ) < 1 / 2; norm_num : θ₀ 0 < θ₁ 0)
      (by omega : 0 < 2 + 7 + 0) x₀ x₁ lam₀ lam₁ νZero νZero hlam₀_nn hlam₁_nn
  let M : KINNNetwork 7 2 7 0 :=
    twoSampleKINNNetwork θ₀ θ₁ (joinKINNHead x₀ lam₀ νZero) (joinKINNHead x₁ lam₁ νZero)
  have hP₀ : M.evalPrimal θ₀ = x₀ := congrArg Prod.fst hev₀
  have hL₀ : M.evalLambda θ₀ = lam₀ := congrArg Prod.fst (congrArg Prod.snd hev₀)
  have hP₁ : M.evalPrimal θ₁ = x₁ := congrArg Prod.fst hev₁
  have hL₁ : M.evalLambda θ₁ = lam₁ := congrArg Prod.fst (congrArg Prod.snd hev₁)
  have hBatchKKT : ∀ i : Fin 2,
      generatorProgram.IsKKTAt (Θ i) (M.batchPrimal Θ i) (M.batchLambda Θ i) (M.batchNu Θ i) :=
    fun i ↦ by
      rw [Subsingleton.elim (M.batchNu Θ i) νZero]; revert i; rw [forall_fin2_iff]
      exact ⟨by change generatorProgram.IsKKTAt θ₀ (M.evalPrimal θ₀) (M.evalLambda θ₀) νZero;
                rwa [hP₀, hL₀],
        by change generatorProgram.IsKKTAt θ₁ (M.evalPrimal θ₁) (M.evalLambda θ₁) νZero;
           rwa [hP₁, hL₁]⟩
  have hZero : kinnNetworkLoss generatorProgram M Θ = 0 :=
    (kinnNetworkLoss_eq_zero_iff_forall_isKKTAt M fun _ ↦ by simp).mpr hBatchKKT
  refine ⟨M, Θ, hlen, hpos, hcont, hSupp, hposMax, hZero,
    forall_isOptimalAt_of_kinnNetworkLoss_eq_zero M
      (fun i ↦ mem_paramDom_generatorProgram_of_inTrainingSupport (hSupp i)) (fun _ ↦ by simp)
      (fun i ↦ differentiableAt_cost_generatorProgram (Θ i) (M.batchPrimal Θ i))
      (fun i j ↦ differentiableAt_ineq_generatorProgram (Θ i) j (M.batchPrimal Θ i)) hZero,
    by change M.evalLambda θ₀ = 0; exact hL₀,
    by change 0 < M.evalLambda θ₁ 2; rw [hL₁]; change (0 : ℝ) < 1 / 5; norm_num⟩

end GeneratorProgramAndWitnesses

end Papers.arxiv_2409_09087
