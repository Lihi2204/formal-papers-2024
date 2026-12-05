module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Zabegaev, Eirik Keilegavlen, Einar
   Iversen, Inga Berre, "Automated solver selection for simulation of multiphysics processes in
   porous media", arXiv:2401.08352, https://arxiv.org/abs/2401.08352v1, DOI:
   https://doi.org/10.1016/j.cma.2024.117031. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08352.Defs
public import Papers.arxiv_2401_08352.BayesianAndHeuristic
public import Papers.arxiv_2401_08352.BiotPoromechanics
public import Papers.arxiv_2401_08352.ThermalPorousFlow

/-!
# End-to-End Online Solver Selection Synthesis for Multiphysics Porous Media Benchmarks

End-to-end synthesis theorems connecting configuration spaces and stochastic rewards (`Defs`),
Gaussian Process Bayesian optimization and heuristic $\varepsilon$-greedy exploration
(`BayesianAndHeuristic`), linear Biot poromechanics and Fixed-Stress block preconditioning
(`BiotPoromechanics`), and non-isothermal single-phase porous-media flow with CPR and Schur block
preconditioners (`ThermalPorousFlow`) across the numerical experiments and conclusions of
`arXiv:2401.08352` (*Automated solver selection for simulation of multiphysics processes in porous
media* by Yury Zabegaev, Eirik Keilegavlen, Einar Iversen, and Inga Berre):

1. **Mandel poromechanics Fixed-Stress online parameter optimization**:
   `20`-point discretization `SolverSelection.mandelCandidateGrid` of the Storvik interval
   $[L_{\min}, L_{\mathrm{phys}}]$, endpoint identities, strict monotonicity, strict positivity,
   exact normalized `[0, 1]` coordinates `k / 19`, positive definiteness of the Fixed-Stress Schur
   complement and invertibility of the resulting block upper-triangular preconditioner across all
   `20` candidate values, optimal solver existence and void-context invariance on
   `EuclideanSpace ℝ (Fin 0)`, equivalence between `IsOptimalSolver` and minimizing expected
   log-runtime under candidate convergence, well-posedness of GP-UCB on `EuclideanSpace ℝ (Fin 1)`,
   and strict positivity, strict step-to-step decay, and convergence to `0` of the default
   $\varepsilon$-greedy schedule ($\varepsilon_0 = 0.5$, $\gamma = 0.9$).
2. **Non-isothermal flow categorical switching (`CPR` vs `Schur`) and dynamic Péclet regimes**:
   binary categorical block preconditioner `SolverSelection.binaryThermalPreconditioner`, exact
   stage-1 pressure residual elimination for `.cpr` alongside exact two-sided Jacobian inversion for
   `.schur`, a concrete non-degenerate off-diagonal coupled `Fin 1 ⊕ Fin 1` thermal Jacobian
   witness, strict Péclet ordering and 6D context-vector separation for positive SPE10 parameters
   (`SolverSelection.thermalContextVec_ne_of_vel_lt`), impossibility of a universally optimal static
   preconditioner across advective and diffusive regimes, and strict cumulative expected-reward
   superiority of every pointwise optimal context-adaptive policy over every static solver together
   with a concrete probability-space and SPE10-context witness.
3. **Exploration sensitivity ($\varepsilon \in \{0, 0.5, 0.7\}$) and warm-start transfer**:
   strict ordering of the $\varepsilon$-greedy schedules across $\varepsilon_0 \in \{0, 0.5, 0.7\}$
   for any positive decay factor $\gamma > 0$ (and $\gamma = 0.9$), total mandatory cold-start
   random-initialization sample deficit `SolverSelection.totalInitDeficit` with exact `ℤ`-cast
   $\max(0, n_{\mathrm{init}} - |D_{a_{\mathrm{cat}}}|)$ characterization, zero-deficit equivalence
   `SolverSelection.totalInitDeficit_eq_zero_iff`, cold-start step counts (`6` steps for
   `PrecondFamily` and `57` steps for `ExtendedThermalCat` at $n_{\mathrm{init}} = 3$), online
   dataset monotonicity, and warm-start deficit elimination
   `SolverSelection.totalInitDeficit_warmStart`.
4. **Extended `19`-solver space: Schur variants, GP-UCB vs multi-instance exploration**:
   variant-dispatched Schur block preconditioner `SolverSelection.schurPreconditionerByVariant`
   unifying `1`-step exact inversion (`.full`) and `2`-step Krylov nilpotency (`.upper`, `.lower`),
   exact uniform random exploration sampling probabilities on `ExtendedThermalCat` (`15 / 19`,
   `3 / 19`, `15 / 19 = 5 * (3 / 19)`, and `1 / 19`), strict surge of the step-`0` multi-instance
   heuristic exploration probability from `3 / 4` (`PrecondFamily`) to `524287 / 524288`
   (`ExtendedThermalCat`) at $\varepsilon_0 = 0.5$, and existence of a global GP-UCB maximizer
   across `19` independent `rbfKernel` Gaussian Process instances on `EuclideanSpace ℝ (Fin 6)`.

## Main declarations

- **Mandel Fixed-Stress Online Parameter Selection**:
  - `SolverSelection.mandelCandidateGrid`, `SolverSelection.mandelCandidateGrid_zero`,
    `SolverSelection.mandelCandidateGrid_last`, `SolverSelection.strictMono_mandelCandidateGrid`,
    `SolverSelection.mandelCandidateGrid_mem_Icc`, `SolverSelection.mandelCandidateGrid_pos`,
    `SolverSelection.unitScaleParam_mandelCandidateGrid`
  - `SolverSelection.mandelCandidateGrid_posDef_and_isUnit_blockUpperTriInv`
  - `SolverSelection.exists_isOptimalSolver_mandel_voidContext`,
    `SolverSelection.isOptimalSolver_mandel_iff_isMinOn_expected_log_runtime`
  - `SolverSelection.mandelNormalizedPoint`, `SolverSelection.mandel_gpUCB_wellPosed`,
    `SolverSelection.mandel_default_epsSchedule_properties`
- **Binary Non-Isothermal Categorical Switching & Péclet Separation**:
  - `SolverSelection.binaryThermalPreconditioner`,
    `SolverSelection.binaryThermalPreconditioner_cpr_and_schur_exact`,
    `SolverSelection.exists_coupled_binaryThermalPreconditioner_fin_one`
  - `SolverSelection.spe10_thermalPecletNumber_lt_of_vel_lt`,
    `SolverSelection.thermalContextVec_ne_of_vel_lt`
  - `SolverSelection.not_exists_static_optimal_precondFamily`,
    `SolverSelection.strict_cumulative_reward_adaptive_over_static`,
    `SolverSelection.exists_spe10_adaptive_switching_witness`
- **Exploration Sensitivity & Warm-Start Knowledge Transfer**:
  - `SolverSelection.epsSchedule_exploration_sensitivity`,
    `SolverSelection.epsSchedule_exploration_sensitivity_default_gamma`
  - `SolverSelection.totalInitDeficit`,
    `SolverSelection.natCast_totalInitDeficit_eq_sum_max_sub`,
    `SolverSelection.totalInitDeficit_eq_zero_iff`,
    `SolverSelection.totalInitDeficit_nil`,
    `SolverSelection.totalInitDeficit_nil_precondFamily`,
    `SolverSelection.totalInitDeficit_nil_extendedThermalCat`,
    `SolverSelection.totalInitDeficit_append_le`,
    `SolverSelection.totalInitDeficit_warmStart`
- **Extended 19-Solver Configuration Space Synthesis**:
  - `SolverSelection.schurPreconditionerByVariant`,
    `SolverSelection.schurPreconditionerByVariant_exact_and_nilpotent`,
    `SolverSelection.extendedThermalCat_schurVariant_nilpotent`
  - `SolverSelection.extendedThermalCat_uniform_sampling_ratios`
  - `SolverSelection.multiExploreProb_precondFamily_half`,
    `SolverSelection.multiExploreProb_extendedThermalCat_half`,
    `SolverSelection.multiExploreProb_precondFamily_lt_extendedThermalCat_half`,
    `SolverSelection.prob_iUnion_extendedThermalCat_half`
  - `SolverSelection.exists_extendedThermalCat_gpUCB_maximizer`

## Source correspondence

- `2.2_algorithm.tex`:
  - `lines 28–31`: `strict_cumulative_reward_adaptive_over_static`.
  - `line 68`: `mandelCandidateGrid`, `unitScaleParam_mandelCandidateGrid`.
  - `line 75`: `totalInitDeficit`, `totalInitDeficit_eq_zero_iff`, `totalInitDeficit_nil`.
  - `lines 86–125`: `mandel_gpUCB_wellPosed`, `exists_extendedThermalCat_gpUCB_maximizer`.
  - `lines 172–175`: `multiExploreProb_precondFamily_half`,
    `multiExploreProb_extendedThermalCat_half`, `prob_iUnion_extendedThermalCat_half`.
- `4.2_experiments.tex`:
  -  (`lines 41–86`): `mandelCandidateGrid`,
    `mandelCandidateGrid_posDef_and_isUnit_blockUpperTriInv`,
    `exists_isOptimalSolver_mandel_voidContext`,
    `isOptimalSolver_mandel_iff_isMinOn_expected_log_runtime`,
    `mandel_default_epsSchedule_properties`.
  -  (`lines 118–195`), :
    `binaryThermalPreconditioner`, `binaryThermalPreconditioner_cpr_and_schur_exact`,
    `exists_coupled_binaryThermalPreconditioner_fin_one`,
    `spe10_thermalPecletNumber_lt_of_vel_lt`, `thermalContextVec_ne_of_vel_lt`,
    `not_exists_static_optimal_precondFamily`, `strict_cumulative_reward_adaptive_over_static`,
    `exists_spe10_adaptive_switching_witness`.
  - `lines 204–241`, :
    `epsSchedule_exploration_sensitivity`, `epsSchedule_exploration_sensitivity_default_gamma`.
  -  (`lines 243–272`):
    `totalInitDeficit_nil_precondFamily`, `totalInitDeficit_nil_extendedThermalCat`,
    `totalInitDeficit_append_le`, `totalInitDeficit_warmStart`.
  -  (`lines 275–391`),
    : `schurPreconditionerByVariant`,
    `schurPreconditionerByVariant_exact_and_nilpotent`,
    `extendedThermalCat_schurVariant_nilpotent`, `extendedThermalCat_uniform_sampling_ratios`,
    `multiExploreProb_precondFamily_lt_extendedThermalCat_half`,
    `exists_extendedThermalCat_gpUCB_maximizer`.
- `5_results.tex`:
  -  (`lines 3–18`): end-to-end synthesis of adaptive online switching,
    preconditioner well-posedness, warm-start initialization, and GP vs heuristic scaling across
    small and extended solver spaces.

## Formalization Notes

None.
-/

@[expose] public section

namespace SolverSelection

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Matrix Topology

/-! ### 1. Mandel Poromechanics Fixed-Stress Online Parameter Optimization -/

section MandelOnlineOptimization

/-- Evenly spaced `20`-point candidate grid across the Storvik Fixed-Stress stabilization interval
$[L_{\min}, L_{\mathrm{phys}}]$ for the Mandel poromechanics benchmark. -/
noncomputable def mandelCandidateGrid (k : Fin 20) : ℝ :=
  uniformParamGrid
    (fixedStressLMin mandelBiotCoeff mandelMuR mandelLambda)
    (fixedStressLPhys mandelDim mandelBiotCoeff mandelMuR mandelLambda)
    20 k

/-- Definitional expansion of `SolverSelection.mandelCandidateGrid`. -/
theorem mandelCandidateGrid_def (k : Fin 20) :
    mandelCandidateGrid k =
      uniformParamGrid
        (fixedStressLMin mandelBiotCoeff mandelMuR mandelLambda)
        (fixedStressLPhys mandelDim mandelBiotCoeff mandelMuR mandelLambda)
        20 k :=
  rfl

/-- The initial Mandel candidate grid point `k = 0` equals the lower Storvik bound $L_{\min}$. -/
@[simp, grind =]
theorem mandelCandidateGrid_zero :
    mandelCandidateGrid 0 = fixedStressLMin mandelBiotCoeff mandelMuR mandelLambda := by
  rw [mandelCandidateGrid_def]
  exact uniformParamGrid_zero _ _ (by omega)

/-- The final Mandel candidate grid point `k = 19` (`Fin.last 19`) equals the physical bulk-modulus
bound $L_{\mathrm{phys}}$. -/
@[simp, grind =]
theorem mandelCandidateGrid_last :
    mandelCandidateGrid (Fin.last 19) =
      fixedStressLPhys mandelDim mandelBiotCoeff mandelMuR mandelLambda := by
  rw [mandelCandidateGrid_def]
  exact uniformParamGrid_last _ _ (by omega)

/-- The `20`-point Mandel Fixed-Stress candidate grid is strictly increasing in the grid index. -/
theorem strictMono_mandelCandidateGrid : StrictMono mandelCandidateGrid := by
  intro i j hij
  rw [mandelCandidateGrid_def, mandelCandidateGrid_def]
  exact strictMono_uniformParamGrid mandel_fixedStressLMin_lt_fixedStressLPhys (by omega) hij

/-- Every Mandel Fixed-Stress grid candidate lies in the closed Storvik interval
$[L_{\min}, L_{\mathrm{phys}}]$. -/
theorem mandelCandidateGrid_mem_Icc (k : Fin 20) :
    mandelCandidateGrid k ∈ Set.Icc
      (fixedStressLMin mandelBiotCoeff mandelMuR mandelLambda)
      (fixedStressLPhys mandelDim mandelBiotCoeff mandelMuR mandelLambda) := by
  rw [mandelCandidateGrid_def]
  exact uniformParamGrid_mem_Icc mandel_fixedStressLMin_lt_fixedStressLPhys.le (by omega) k

/-- Every Mandel Fixed-Stress grid candidate is strictly positive: $0 < L_k$. -/
theorem mandelCandidateGrid_pos (k : Fin 20) : 0 < mandelCandidateGrid k :=
  lt_of_lt_of_le mandel_fixedStressLMin_pos (mandelCandidateGrid_mem_Icc k).1

/-- Affine `[0, 1]` normalization maps the `k`-th Mandel Fixed-Stress candidate to the exact
evenly spaced coordinate `(k : ℝ) / 19`. -/
@[simp, grind =]
theorem unitScaleParam_mandelCandidateGrid (k : Fin 20) :
    unitScaleParam
      (fixedStressLMin mandelBiotCoeff mandelMuR mandelLambda)
      (fixedStressLPhys mandelDim mandelBiotCoeff mandelMuR mandelLambda)
      (mandelCandidateGrid k) = (k : ℝ) / 19 := by
  rw [mandelCandidateGrid_def, uniformParamGrid_eq_unitUnscaleParam,
    unitScaleParam_unitUnscaleParam mandel_fixedStressLMin_lt_fixedStressLPhys.ne]
  norm_num

/-- End-to-end Mandel Fixed-Stress block preconditioner well-posedness: for every discretized
candidate index `k : Fin 20`, positive-semidefinite pressure/storage block `C`, positive cell
volumes `vol`, and invertible elasticity block `A`, the Fixed-Stress Schur complement is strictly
positive definite and the resulting block upper-triangular preconditioner is invertible and
two-sided exact on the upper-triangular approximation. -/
theorem mandelCandidateGrid_posDef_and_isUnit_blockUpperTriInv
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (k : Fin 20) {A : Matrix m m ℝ} (hA : IsUnit A) (B₁ : Matrix m n ℝ)
    {C : Matrix n n ℝ} (hC : C.PosSemidef) {vol : n → ℝ} (hvol : ∀ i, 0 < vol i) :
    let S := fixedStressSchur C (mandelCandidateGrid k) mandelFluidDensity mandelDt vol
    S.PosDef ∧ IsUnit (blockUpperTriInv A B₁ S) ∧
      Matrix.fromBlocks A B₁ 0 S * blockUpperTriInv A B₁ S = 1 ∧
      blockUpperTriInv A B₁ S * Matrix.fromBlocks A B₁ 0 S = 1 := by
  intro S
  have hρ : 0 < mandelFluidDensity := by
    rw [mandelFluidDensity_def]
    norm_num
  have hdt : 0 < mandelDt := by
    rw [mandelDt_def]
    norm_num
  have hSpd : S.PosDef :=
    posDef_fixedStressSchur hC (mandelCandidateGrid_pos k) hρ hdt hvol
  have hSunit : IsUnit S := hSpd.isUnit
  exact ⟨hSpd, (inv_fromBlocks_zero₂₁_eq_blockUpperTriInv hA hSunit B₁).2,
    fromBlocks_zero₂₁_mul_blockUpperTriInv hA hSunit B₁,
    blockUpperTriInv_mul_fromBlocks_zero₂₁ hA hSunit B₁⟩

/-- Existence and context-invariance of an optimal Mandel Fixed-Stress candidate on the void
`0`-dimensional context space `EuclideanSpace ℝ (Fin 0)`. -/
theorem exists_isOptimalSolver_mandel_voidContext
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (R : Ω → Fin 20 → EuclideanSpace ℝ (Fin 0) → ℝ) (c₀ : EuclideanSpace ℝ (Fin 0)) :
    (∃ kStar : Fin 20, IsOptimalSolver μ R Set.univ c₀ kStar) ∧
      ∀ (c₁ c₂ : EuclideanSpace ℝ (Fin 0)) (k : Fin 20),
        IsOptimalSolver μ R Set.univ c₁ k ↔ IsOptimalSolver μ R Set.univ c₂ k := by
  refine ⟨exists_isOptimalSolver_of_finite μ R Set.finite_univ Set.univ_nonempty c₀, ?_⟩
  intro c₁ c₂ k
  rw [Subsingleton.elim c₁ c₂]

/-- When all `20` Mandel Fixed-Stress candidates converge $\mu$-almost everywhere, maximizing
expected efficiency reward over `Fin 20` on the void context `c₀` is equivalent to minimizing the
expected log-runtime $\int_\Omega \log t_{\mathrm{sol}}(\omega, k)\,\mathrm{d}\mu(\omega)$. -/
theorem isOptimalSolver_mandel_iff_isMinOn_expected_log_runtime
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (solved : Ω → Fin 20 → Bool) (tSol : Ω → Fin 20 → ℝ) (penalty : Ω → ℝ)
    (c₀ : EuclideanSpace ℝ (Fin 0))
    (hConv : ∀ k : Fin 20, ∀ᵐ ω ∂μ, solved ω k = true)
    (kStar : Fin 20) :
    IsOptimalSolver μ
      (fun ω k _ ↦ solverReward (solved ω k) (tSol ω k) (penalty ω))
      Set.univ c₀ kStar ↔
      IsMinOn (fun k : Fin 20 ↦ ∫ ω, Real.log (tSol ω k) ∂μ) Set.univ kStar := by
  have hExp : ∀ k : Fin 20,
      expectedReward μ
        (fun ω j (_ : EuclideanSpace ℝ (Fin 0)) ↦
          solverReward (solved ω j) (tSol ω j) (penalty ω)) k c₀ =
        -∫ ω, Real.log (tSol ω k) ∂μ := by
    intro k
    rw [expectedReward_def]
    have hAe :
        (fun ω ↦ solverReward (solved ω k) (tSol ω k) (penalty ω)) =ᵐ[μ]
          fun ω ↦ -Real.log (tSol ω k) := by
      filter_upwards [hConv k] with ω hω
      rw [hω, solverReward_true]
    rw [MeasureTheory.integral_congr_ae hAe, MeasureTheory.integral_neg]
  rw [isOptimalSolver_iff_forall]
  simp only [Set.mem_univ, true_and, IsMinOn, IsMinFilter, Filter.eventually_principal, hExp,
    neg_le_neg_iff]

/-- Embedding of the `20` normalized Mandel Fixed-Stress grid points `(k : ℝ) / 19 ∈ [0, 1]` into
the 1D Gaussian Process feature space `EuclideanSpace ℝ (Fin 1)` (with void simulation context). -/
noncomputable def mandelNormalizedPoint (k : Fin 20) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![unitScaleParam
    (fixedStressLMin mandelBiotCoeff mandelMuR mandelLambda)
    (fixedStressLPhys mandelDim mandelBiotCoeff mandelMuR mandelLambda)
    (mandelCandidateGrid k)]

/-- Definitional expansion of `SolverSelection.mandelNormalizedPoint`. -/
theorem mandelNormalizedPoint_def (k : Fin 20) :
    mandelNormalizedPoint k =
      WithLp.toLp 2 ![unitScaleParam
        (fixedStressLMin mandelBiotCoeff mandelMuR mandelLambda)
        (fixedStressLPhys mandelDim mandelBiotCoeff mandelMuR mandelLambda)
        (mandelCandidateGrid k)] :=
  rfl

/-- Coordinate evaluation of `mandelNormalizedPoint` yields `(k : ℝ) / 19`. -/
@[simp, grind =]
theorem mandelNormalizedPoint_zero_coord (k : Fin 20) :
    (mandelNormalizedPoint k).ofLp 0 = (k : ℝ) / 19 := by
  rw [mandelNormalizedPoint_def]
  simp only [Matrix.cons_val_zero, unitScaleParam_mandelCandidateGrid]

/-- Well-posedness of Gaussian Process UCB selection on the normalized Mandel candidate space
`EuclideanSpace ℝ (Fin 1)`: for positive length scale $l > 0$ and nugget $\tau > 0$, distinct
grid candidates have strictly sub-unit RBF kernel correlation, the nugget-regularized Gram matrix is
positive definite, predictive variances lie in $[0, 1]$ at every candidate, and a global UCB
maximizer exists over `Fin 20`. -/
theorem mandel_gpUCB_wellPosed {n : Type*} [Fintype n] [DecidableEq n]
    {l τ : ℝ} (hl : 0 < l) (hτ : 0 < τ) (α : ℝ)
    (pts : n → EuclideanSpace ℝ (Fin 1)) (r : n → ℝ) :
    (∀ i j : Fin 20, i ≠ j →
      rbfKernel l (mandelNormalizedPoint i) (mandelNormalizedPoint j) < 1) ∧
    (ProbabilityTheory.nuggetMatrix (rbfGramMatrix l pts) τ).PosDef ∧
    (∀ k : Fin 20,
      0 ≤ gpPosteriorVar l τ pts (mandelNormalizedPoint k) ∧
        gpPosteriorVar l τ pts (mandelNormalizedPoint k) ≤ 1) ∧
    ∃ kUCB : Fin 20, ∀ k : Fin 20,
      gpUCB l τ α pts r (mandelNormalizedPoint k) ≤
        gpUCB l τ α pts r (mandelNormalizedPoint kUCB) := by
  refine ⟨?_, posDef_nugget_rbfGramMatrix l hτ pts, fun k ↦
    ⟨gpPosteriorVar_nonneg l hτ pts _, gpPosteriorVar_le_one l hτ.le pts _⟩, ?_⟩
  · intro i j hij
    refine rbfKernel_lt_one_of_dist_pos hl (dist_pos.mpr fun hEq ↦ hij ?_)
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hEq
    simp only [mandelNormalizedPoint_zero_coord, div_eq_div_iff (by norm_num : (19 : ℝ) ≠ 0)
      (by norm_num : (19 : ℝ) ≠ 0), mul_eq_mul_right_iff, OfNat.ofNat_ne_zero, or_false,
      Nat.cast_inj] at h0
    exact Fin.ext h0
  · obtain ⟨kUCB, _, hkMax⟩ := Finset.univ.exists_max_image
      (fun k : Fin 20 ↦ gpUCB l τ α pts r (mandelNormalizedPoint k)) Finset.univ_nonempty
    exact ⟨kUCB, fun k ↦ hkMax k (Finset.mem_univ k)⟩

/-- Well-posedness, strict step-to-step decay, and convergence to `0` of the heuristic
$\varepsilon$-greedy schedule at the default parameters $\varepsilon_0 = 0.5$ and $\gamma = 0.9$. -/
theorem mandel_default_epsSchedule_properties :
    (∀ n : ℕ, 0 < epsSchedule 0.5 0.9 n ∧ epsSchedule 0.5 0.9 n ≤ 1) ∧
    (∀ n : ℕ, epsSchedule 0.5 0.9 (n + 1) < epsSchedule 0.5 0.9 n) ∧
    Tendsto (epsSchedule 0.5 0.9) atTop (𝓝 0) := by
  refine ⟨fun n ↦ ⟨by rw [epsSchedule_def]; positivity,
      epsSchedule_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) n⟩,
    fun n ↦ epsSchedule_succ_lt (by norm_num) (by norm_num) (by norm_num) n,
    tendsto_epsSchedule_zero 0.5 (by norm_num)⟩

end MandelOnlineOptimization

/-! ### 2. Non-Isothermal Flow Categorical Switching (`CPR` vs `Schur`) & Dynamic Péclet Regimes -/

section ThermalCategoricalSwitching

/-- Two-option categorical block preconditioner map for the coupled pressure-temperature Jacobian
$J = \begin{bmatrix} A_{pp} & A_{pT} \\ A_{Tp} & A_{TT} \end{bmatrix}$, dispatching `.cpr` to the
two-stage CPR matrix with exact pressure stage and second-stage operator `M₂Inv`, and `.schur` to
the full three-factor block Schur inverse. -/
noncomputable def binaryThermalPreconditioner {mp mT : Type*}
    [Fintype mp] [Fintype mT] [DecidableEq mp] [DecidableEq mT]
    (App : Matrix mp mp ℝ) (ApT : Matrix mp mT ℝ)
    (ATp : Matrix mT mp ℝ) (ATT : Matrix mT mT ℝ)
    (M₂Inv : Matrix (mp ⊕ mT) (mp ⊕ mT) ℝ) :
    PrecondFamily → Matrix (mp ⊕ mT) (mp ⊕ mT) ℝ
  | .cpr => cprMatrix (Matrix.fromBlocks App ApT ATp ATT) (cprPressureStage App) M₂Inv
  | .schur => thermalSchurFull App⁻¹ (thermalSchurComplement App ApT ATp ATT)⁻¹ ApT ATp

/-- Definitional expansion of `SolverSelection.binaryThermalPreconditioner`. -/
theorem binaryThermalPreconditioner_def {mp mT : Type*}
    [Fintype mp] [Fintype mT] [DecidableEq mp] [DecidableEq mT]
    (App : Matrix mp mp ℝ) (ApT : Matrix mp mT ℝ)
    (ATp : Matrix mT mp ℝ) (ATT : Matrix mT mT ℝ)
    (M₂Inv : Matrix (mp ⊕ mT) (mp ⊕ mT) ℝ) (a : PrecondFamily) :
    binaryThermalPreconditioner App ApT ATp ATT M₂Inv a =
      match a with
      | .cpr => cprMatrix (Matrix.fromBlocks App ApT ATp ATT) (cprPressureStage App) M₂Inv
      | .schur => thermalSchurFull App⁻¹ (thermalSchurComplement App ApT ATp ATT)⁻¹ ApT ATp := by
  cases a <;> rfl

/-- Evaluation of `binaryThermalPreconditioner` on `.cpr`. -/
@[simp, grind =]
theorem binaryThermalPreconditioner_cpr {mp mT : Type*}
    [Fintype mp] [Fintype mT] [DecidableEq mp] [DecidableEq mT]
    (App : Matrix mp mp ℝ) (ApT : Matrix mp mT ℝ)
    (ATp : Matrix mT mp ℝ) (ATT : Matrix mT mT ℝ)
    (M₂Inv : Matrix (mp ⊕ mT) (mp ⊕ mT) ℝ) :
    binaryThermalPreconditioner App ApT ATp ATT M₂Inv .cpr =
      cprMatrix (Matrix.fromBlocks App ApT ATp ATT) (cprPressureStage App) M₂Inv :=
  rfl

/-- Evaluation of `binaryThermalPreconditioner` on `.schur`. -/
@[simp, grind =]
theorem binaryThermalPreconditioner_schur {mp mT : Type*}
    [Fintype mp] [Fintype mT] [DecidableEq mp] [DecidableEq mT]
    (App : Matrix mp mp ℝ) (ApT : Matrix mp mT ℝ)
    (ATp : Matrix mT mp ℝ) (ATT : Matrix mT mT ℝ)
    (M₂Inv : Matrix (mp ⊕ mT) (mp ⊕ mT) ℝ) :
    binaryThermalPreconditioner App ApT ATp ATT M₂Inv .schur =
      thermalSchurFull App⁻¹ (thermalSchurComplement App ApT ATp ATT)⁻¹ ApT ATp :=
  rfl

/-- Exact algebraic properties of the two categorical branches of `binaryThermalPreconditioner`:
when $A_{pp}$ and $S_T$ are invertible, `.cpr` implements the two-stage CPR action whose first
stage eliminates the pressure residual identically, while `.schur` is an exact two-sided inverse of
the coupled pressure-temperature block Jacobian. -/
theorem binaryThermalPreconditioner_cpr_and_schur_exact {mp mT : Type*}
    [Fintype mp] [Fintype mT] [DecidableEq mp] [DecidableEq mT]
    {App : Matrix mp mp ℝ} {ApT : Matrix mp mT ℝ}
    {ATp : Matrix mT mp ℝ} {ATT : Matrix mT mT ℝ}
    (hApp : IsUnit App) (hST : IsUnit (thermalSchurComplement App ApT ATp ATT))
    (M₂Inv : Matrix (mp ⊕ mT) (mp ⊕ mT) ℝ) (b : mp ⊕ mT → ℝ) :
    binaryThermalPreconditioner App ApT ATp ATT M₂Inv .cpr *ᵥ b =
      cprApply (Matrix.fromBlocks App ApT ATp ATT) (cprPressureStage App) M₂Inv b ∧
    cprResidual (Matrix.fromBlocks App ApT ATp ATT) (cprPressureStage App) b ∘ Sum.inl = 0 ∧
    Matrix.fromBlocks App ApT ATp ATT *
      binaryThermalPreconditioner App ApT ATp ATT M₂Inv .schur = 1 ∧
    binaryThermalPreconditioner App ApT ATp ATT M₂Inv .schur *
      Matrix.fromBlocks App ApT ATp ATT = 1 := by
  rw [binaryThermalPreconditioner_cpr, binaryThermalPreconditioner_schur]
  exact ⟨(cprApply_eq_cprMatrix_mulVec _ _ _ b).symm,
    cprResidual_cprPressureStage_inl hApp ApT ATp ATT b,
    thermalBlockJacobian_mul_thermalSchurFull hApp hST,
    thermalSchurFull_mul_thermalBlockJacobian hApp hST⟩

/-- Concrete non-degenerate `Fin 1 ⊕ Fin 1` coupled thermal Jacobian witness with non-zero
off-diagonal pressure-temperature coupling blocks `ApT ≠ 0` and `ATp ≠ 0`, invertible pressure
block `App`, and invertible Schur complement `S_T`, satisfying both exact stage-1 CPR pressure
residual elimination and exact `.schur` full-Jacobian inversion. -/
theorem exists_coupled_binaryThermalPreconditioner_fin_one :
    ∃ (App ApT ATp ATT : Matrix (Fin 1) (Fin 1) ℝ),
      ApT ≠ 0 ∧ ATp ≠ 0 ∧ IsUnit App ∧ IsUnit (thermalSchurComplement App ApT ATp ATT) ∧
      ∀ (M₂Inv : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (b : Fin 1 ⊕ Fin 1 → ℝ),
        cprResidual (Matrix.fromBlocks App ApT ATp ATT) (cprPressureStage App) b ∘ Sum.inl = 0 ∧
        Matrix.fromBlocks App ApT ATp ATT *
          binaryThermalPreconditioner App ApT ATp ATT M₂Inv .schur = 1 ∧
        binaryThermalPreconditioner App ApT ATp ATT M₂Inv .schur *
          Matrix.fromBlocks App ApT ATp ATT = 1 := by
  let App : Matrix (Fin 1) (Fin 1) ℝ := !![2]
  let ApT : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let ATp : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let ATT : Matrix (Fin 1) (Fin 1) ℝ := !![3]
  have hApT : ApT ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h
    norm_num [ApT] at h00
  have hATp : ATp ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h
    norm_num [ATp] at h00
  have hApp_det : IsUnit App.det := by
    rw [Matrix.det_fin_one]
    exact isUnit_iff_ne_zero.mpr (by norm_num [App])
  have hApp : IsUnit App := (Matrix.isUnit_iff_isUnit_det App).mpr hApp_det
  have hApp_inv : App⁻¹ 0 0 = (1 / 2 : ℝ) := by
    have hmul := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0)
      (Matrix.mul_nonsing_inv App hApp_det)
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq, App,
      Matrix.of_apply, Matrix.cons_val_zero] at hmul
    linarith
  have hST : IsUnit (thermalSchurComplement App ApT ATp ATT) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, thermalSchurComplement_def]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, hApp_inv, ATT, ATp, ApT,
      Matrix.of_apply, Matrix.cons_val_zero]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  refine ⟨App, ApT, ATp, ATT, hApT, hATp, hApp, hST, fun M₂Inv b ↦ ?_⟩
  have hexact := binaryThermalPreconditioner_cpr_and_schur_exact hApp hST M₂Inv b
  exact ⟨hexact.2.1, hexact.2.2⟩

/-- For positive fluid density, characteristic length, porosity $\phi \in [0, 1]$, positive fluid
thermal conductivity, and the SPE10 fluid heat capacity and rock thermal conductivity, increasing
the Darcy velocity scale from `velLow` to `velHigh` strictly increases `thermalPecletNumber`. -/
theorem spe10_thermalPecletNumber_lt_of_vel_lt
    {ρf φ kTf charLen velLow velHigh : ℝ}
    (hρf : 0 < ρf) (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ 1) (hkTf : 0 < kTf) (hL : 0 < charLen)
    (hvel : velLow < velHigh) :
    thermalPecletNumber ρf spe10FluidHeatCap velLow charLen
      (effectiveThermalCond φ kTf spe10RockThermalCond) <
    thermalPecletNumber ρf spe10FluidHeatCap velHigh charLen
      (effectiveThermalCond φ kTf spe10RockThermalCond) := by
  have hkT : 0 < effectiveThermalCond φ kTf spe10RockThermalCond :=
    effectiveThermalCond_pos hφ₀ hφ₁ hkTf spe10_parameters_pos.2.2.1
  exact thermalPecletNumber_strictMono_vel hρf spe10_parameters_pos.2.2.2.1 hL hkT hvel

/-- **Péclet Context Separation**: for positive SPE10 thermal parameters and strictly ordered
positive Darcy velocities `0 < velLow < velHigh`, the corresponding `6`-dimensional log-transformed
context vectors `thermalContextVec` in `EuclideanSpace ℝ (Fin 6)` are strictly distinct regardless
of time-step, mean-Péclet, source-rate, or well-activity variations, enabling context-aware
regression to distinguish diffusion-dominated and advection-dominated regimes. -/
theorem thermalContextVec_ne_of_vel_lt
    {ρf φ kTf charLen velLow velHigh : ℝ}
    (hρf : 0 < ρf) (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ 1) (hkTf : 0 < kTf) (hL : 0 < charLen)
    (hvelLow : 0 < velLow) (hvel : velLow < velHigh)
    (dt₁ pecletMean₁ qInj₁ qProd₁ : ℝ) (wellActive₁ : Bool)
    (dt₂ pecletMean₂ qInj₂ qProd₂ : ℝ) (wellActive₂ : Bool) :
    let kT := effectiveThermalCond φ kTf spe10RockThermalCond
    thermalContextVec dt₁
      (thermalPecletNumber ρf spe10FluidHeatCap velLow charLen kT)
      pecletMean₁ qInj₁ qProd₁ wellActive₁ ≠
    thermalContextVec dt₂
      (thermalPecletNumber ρf spe10FluidHeatCap velHigh charLen kT)
      pecletMean₂ qInj₂ qProd₂ wellActive₂ := by
  intro kT hEq
  have hkT : 0 < kT := effectiveThermalCond_pos hφ₀ hφ₁ hkTf spe10_parameters_pos.2.2.1
  have hPeLowPos : 0 < thermalPecletNumber ρf spe10FluidHeatCap velLow charLen kT :=
    thermalPecletNumber_pos hρf spe10_parameters_pos.2.2.2.1 hvelLow hL hkT
  have hPeLt :
      thermalPecletNumber ρf spe10FluidHeatCap velLow charLen kT <
        thermalPecletNumber ρf spe10FluidHeatCap velHigh charLen kT :=
    spe10_thermalPecletNumber_lt_of_vel_lt hρf hφ₀ hφ₁ hkTf hL hvel
  have hLogLt :
      Real.log (thermalPecletNumber ρf spe10FluidHeatCap velLow charLen kT) <
        Real.log (thermalPecletNumber ρf spe10FluidHeatCap velHigh charLen kT) :=
    Real.log_lt_log hPeLowPos hPeLt
  have hCoord1 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp 1) hEq
  simp only [thermalContextVec_one] at hCoord1
  exact hLogLt.ne hCoord1

/-- Impossibility of a universally optimal static preconditioner: on any simulation horizon
`ctx : Fin T → C` visiting at least one advective step `tAdv` where `.cpr` strictly outperforms
`.schur` and at least one diffusive transition step `tDiff` where `.schur` strictly outperforms
`.cpr`, no fixed preconditioner `aConst : PrecondFamily` is optimal at all time steps. -/
theorem not_exists_static_optimal_precondFamily
    {Ω C : Type*} [MeasurableSpace Ω] {T : ℕ}
    (μ : MeasureTheory.Measure Ω) (R : Ω → PrecondFamily → C → ℝ)
    (ctx : Fin T → C) {tAdv tDiff : Fin T}
    (hAdv : expectedReward μ R .schur (ctx tAdv) < expectedReward μ R .cpr (ctx tAdv))
    (hDiff : expectedReward μ R .cpr (ctx tDiff) < expectedReward μ R .schur (ctx tDiff)) :
    ¬ ∃ aConst : PrecondFamily, ∀ t : Fin T, IsOptimalSolver μ R Set.univ (ctx t) aConst := by
  rintro ⟨aConst, hOpt⟩
  cases aConst with
  | schur =>
    have hLe := ((isOptimalSolver_iff_forall μ R Set.univ (ctx tAdv) .schur).mp (hOpt tAdv)).2
      .cpr (Set.mem_univ _)
    exact not_lt_of_ge hLe hAdv
  | cpr =>
    have hLe := ((isOptimalSolver_iff_forall μ R Set.univ (ctx tDiff) .cpr).mp (hOpt tDiff)).2
      .schur (Set.mem_univ _)
    exact not_lt_of_ge hLe hDiff

/-- **Strict Cumulative Superiority of Context-Adaptive Switching over Static Benchmarks**: across a
finite simulation horizon `ctx : Fin T → C` visiting both an advective step `tAdv` (`.cpr` strictly
better than `.schur`) and a diffusive transition step `tDiff` (`.schur` strictly better than
`.cpr`), every pointwise optimal context-adaptive policy `π : C → PrecondFamily` achieves strictly
greater cumulative expected reward than every fixed benchmark `aConst : PrecondFamily`. -/
theorem strict_cumulative_reward_adaptive_over_static
    {Ω C : Type*} [MeasurableSpace Ω] {T : ℕ}
    (μ : MeasureTheory.Measure Ω) (R : Ω → PrecondFamily → C → ℝ)
    (ctx : Fin T → C) {tAdv tDiff : Fin T}
    (hAdv : expectedReward μ R .schur (ctx tAdv) < expectedReward μ R .cpr (ctx tAdv))
    (hDiff : expectedReward μ R .cpr (ctx tDiff) < expectedReward μ R .schur (ctx tDiff))
    {π : C → PrecondFamily}
    (hπ : ∀ t : Fin T, IsOptimalSolver μ R Set.univ (ctx t) (π (ctx t)))
    (aConst : PrecondFamily) :
    ∑ t : Fin T, expectedReward μ R aConst (ctx t) <
      ∑ t : Fin T, expectedReward μ R (π (ctx t)) (ctx t) := by
  refine Finset.sum_lt_sum (fun t _ ↦ ?_) ?_
  · exact ((isOptimalSolver_iff_forall μ R Set.univ (ctx t) (π (ctx t))).mp (hπ t)).2
      aConst (Set.mem_univ _)
  · cases aConst with
    | schur =>
      refine ⟨tAdv, Finset.mem_univ tAdv, lt_of_lt_of_le hAdv ?_⟩
      exact ((isOptimalSolver_iff_forall μ R Set.univ (ctx tAdv) (π (ctx tAdv))).mp
        (hπ tAdv)).2 .cpr (Set.mem_univ _)
    | cpr =>
      refine ⟨tDiff, Finset.mem_univ tDiff, lt_of_lt_of_le hDiff ?_⟩
      exact ((isOptimalSolver_iff_forall μ R Set.univ (ctx tDiff) (π (ctx tDiff))).mp
        (hπ tDiff)).2 .schur (Set.mem_univ _)

/-- Concrete probability-space and SPE10 `6`-dimensional context witness demonstrating regime
separation (`ctx 0 ≠ ctx 1`), impossibility of a universally optimal static preconditioner, and
strict cumulative expected-reward superiority of an explicit Péclet-thresholded adaptive policy over
both static `.cpr` and static `.schur` benchmarks. -/
theorem exists_spe10_adaptive_switching_witness :
    ∃ (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 6) → ℝ))
      (R : (EuclideanSpace ℝ (Fin 6) → ℝ) → PrecondFamily → EuclideanSpace ℝ (Fin 6) → ℝ)
      (ctx : Fin 2 → EuclideanSpace ℝ (Fin 6))
      (π : EuclideanSpace ℝ (Fin 6) → PrecondFamily),
      IsProbabilityMeasure μ ∧
      ctx 0 ≠ ctx 1 ∧
      (¬ ∃ aConst : PrecondFamily, ∀ t : Fin 2, IsOptimalSolver μ R Set.univ (ctx t) aConst) ∧
      (∀ t : Fin 2, IsOptimalSolver μ R Set.univ (ctx t) (π (ctx t))) ∧
      (∀ aConst : PrecondFamily,
        ∑ t : Fin 2, expectedReward μ R aConst (ctx t) <
          ∑ t : Fin 2, expectedReward μ R (π (ctx t)) (ctx t)) := by
  classical
  let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 6) → ℝ) :=
    rbfGaussianProcessLaw (Fin 6) 1
  let kT : ℝ := effectiveThermalCond 0.2 0.6 spe10RockThermalCond
  let peLow : ℝ := thermalPecletNumber 1000 spe10FluidHeatCap (10 ^ (-6 : ℤ)) 1 kT
  let peHigh : ℝ := thermalPecletNumber 1000 spe10FluidHeatCap (10 ^ (-3 : ℤ)) 1 kT
  let cDiff : EuclideanSpace ℝ (Fin 6) :=
    thermalContextVec 100 peLow peLow (10 ^ (-6 : ℤ)) (10 ^ (-6 : ℤ)) true
  let cAdv : EuclideanSpace ℝ (Fin 6) :=
    thermalContextVec 10 peHigh peHigh (10 ^ (-3 : ℤ)) (10 ^ (-3 : ℤ)) true
  have hcNe : cDiff ≠ cAdv :=
    thermalContextVec_ne_of_vel_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      100 peLow (10 ^ (-6 : ℤ)) (10 ^ (-6 : ℤ)) true
      10 peHigh (10 ^ (-3 : ℤ)) (10 ^ (-3 : ℤ)) true
  let ctx : Fin 2 → EuclideanSpace ℝ (Fin 6) := ![cDiff, cAdv]
  let rDet : PrecondFamily → EuclideanSpace ℝ (Fin 6) → ℝ := fun a c ↦
    if c = cDiff then
      match a with
      | .schur => solverReward true 1 (failedPenalty 10)
      | .cpr => solverReward true (Real.exp 1) (failedPenalty 10)
    else
      match a with
      | .schur => solverReward true (Real.exp 1) (failedPenalty 10)
      | .cpr => solverReward true 1 (failedPenalty 10)
  let R : (EuclideanSpace ℝ (Fin 6) → ℝ) → PrecondFamily → EuclideanSpace ℝ (Fin 6) → ℝ :=
    fun _ ↦ rDet
  let π : EuclideanSpace ℝ (Fin 6) → PrecondFamily := fun c ↦
    if c = cDiff then .schur else .cpr
  have hDiff : expectedReward μ R .cpr (ctx 0) < expectedReward μ R .schur (ctx 0) := by
    simp only [R, ctx, Matrix.cons_val_zero, expectedReward_const, rDet, ↓reduceIte,
      solverReward_true, Real.log_exp, Real.log_one, neg_zero]
    norm_num
  have hAdv : expectedReward μ R .schur (ctx 1) < expectedReward μ R .cpr (ctx 1) := by
    simp only [R, ctx, Matrix.cons_val_one, Matrix.cons_val_zero, expectedReward_const, rDet,
      hcNe.symm, ↓reduceIte, solverReward_true, Real.log_exp, Real.log_one, neg_zero]
    norm_num
  have hπ : ∀ t : Fin 2, IsOptimalSolver μ R Set.univ (ctx t) (π (ctx t)) := by
    intro t
    rw [isOptimalSolver_iff_forall]
    refine ⟨Set.mem_univ _, fun a _ ↦ ?_⟩
    fin_cases t
    · cases a <;>
        simp [R, ctx, π, expectedReward_const, rDet, solverReward_true]
    · cases a <;>
        simp [R, ctx, π, hcNe.symm, expectedReward_const, rDet, solverReward_true]
  refine ⟨μ, R, ctx, π, inferInstance, hcNe,
    not_exists_static_optimal_precondFamily μ R ctx hAdv hDiff, hπ,
    strict_cumulative_reward_adaptive_over_static μ R ctx hAdv hDiff hπ⟩

end ThermalCategoricalSwitching

/-! ### 3. Exploration Sensitivity (`ε = 0, 0.5, 0.7`) & Warm-Start Knowledge Transfer -/

section ExplorationAndWarmStart

/-- Exploration-rate sensitivity ordering across the greedy ($\varepsilon_0 = 0$), standard
($\varepsilon_0 = 0.5$), and amplified ($\varepsilon_0 = 0.7$) heuristic schedules for every step
`n : ℕ` and positive decay factor $\gamma > 0$. -/
theorem epsSchedule_exploration_sensitivity {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    epsSchedule 0 γ n = 0 ∧
      0 < epsSchedule 0.5 γ n ∧
      epsSchedule 0.5 γ n < epsSchedule 0.7 γ n := by
  have hpow : 0 < γ ^ n := pow_pos hγ n
  refine ⟨epsSchedule_zero_init γ n, ?_, ?_⟩
  · rw [epsSchedule_def]
    positivity
  · rw [epsSchedule_def, epsSchedule_def]
    exact mul_lt_mul_of_pos_right (by norm_num) hpow

/-- Specialization of `epsSchedule_exploration_sensitivity` to the benchmark decay factor
$\gamma = 0.9$. -/
theorem epsSchedule_exploration_sensitivity_default_gamma (n : ℕ) :
    epsSchedule 0 0.9 n = 0 ∧
      0 < epsSchedule 0.5 0.9 n ∧
      epsSchedule 0.5 0.9 n < epsSchedule 0.7 0.9 n :=
  epsSchedule_exploration_sensitivity (by norm_num) n

/-- Total mandatory cold-start random-initialization sample deficit
$\sum_{a_{\mathrm{cat}} \in \mathcal{A}_{\mathrm{cat}}} \max(0, n_{\mathrm{init}} -
|D_{a_{\mathrm{cat}}}|)$ remaining across all categorical solver branches before regression-guided
selection is active on every branch. -/
def totalInitDeficit {Acat : Type*} [Fintype Acat] [DecidableEq Acat]
    {Anum : Acat → Type*} {C : Type*}
    (D : List (SolverSpace Acat Anum × C × ℝ)) (nInit : ℕ) : ℕ :=
  ∑ aCat : Acat, (nInit - categorySampleCount D aCat)

/-- Definitional expansion of `SolverSelection.totalInitDeficit`. -/
theorem totalInitDeficit_def {Acat : Type*} [Fintype Acat] [DecidableEq Acat]
    {Anum : Acat → Type*} {C : Type*}
    (D : List (SolverSpace Acat Anum × C × ℝ)) (nInit : ℕ) :
    totalInitDeficit D nInit = ∑ aCat : Acat, (nInit - categorySampleCount D aCat) :=
  rfl

/-- Exact integer-valued guard for `ℕ` subtraction in `totalInitDeficit`: when cast to `ℤ`, each
category's summand is literally $\max(0, n_{\mathrm{init}} - |D_{a_{\mathrm{cat}}}|)$, the exact
remaining number of mandatory random samples required for category `aCat`. -/
theorem natCast_totalInitDeficit_eq_sum_max_sub {Acat : Type*} [Fintype Acat] [DecidableEq Acat]
    {Anum : Acat → Type*} {C : Type*}
    (D : List (SolverSpace Acat Anum × C × ℝ)) (nInit : ℕ) :
    (totalInitDeficit D nInit : ℤ) =
      ∑ aCat : Acat, max (0 : ℤ) ((nInit : ℤ) - (categorySampleCount D aCat : ℤ)) := by
  rw [totalInitDeficit_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun aCat _ ↦ ?_
  omega

/-- The total random-initialization deficit vanishes if and only if no categorical solver branch
requires random cold-start initialization. -/
theorem totalInitDeficit_eq_zero_iff {Acat : Type*} [Fintype Acat] [DecidableEq Acat]
    {Anum : Acat → Type*} {C : Type*}
    (D : List (SolverSpace Acat Anum × C × ℝ)) (nInit : ℕ) :
    totalInitDeficit D nInit = 0 ↔ ∀ aCat : Acat, ¬ needsRandomInit D nInit aCat := by
  rw [totalInitDeficit_def, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, Nat.sub_eq_zero_iff_le, needsRandomInit_iff,
    not_lt]

/-- On an empty cold-start dataset `D = []`, the total mandatory random-initialization deficit
equals $|\mathcal{A}_{\mathrm{cat}}| \cdot n_{\mathrm{init}}$. -/
@[simp, grind =]
theorem totalInitDeficit_nil {Acat : Type*} [Fintype Acat] [DecidableEq Acat]
    {Anum : Acat → Type*} {C : Type*} (nInit : ℕ) :
    totalInitDeficit ([] : List (SolverSpace Acat Anum × C × ℝ)) nInit =
      Fintype.card Acat * nInit := by
  rw [totalInitDeficit_def]
  simp [categorySampleCount_nil]

/-- Cold-start mandatory random-exploration count for the binary non-isothermal solver space
`PrecondFamily` (`2` options) at $n_{\mathrm{init}} = 3$: exactly `6` initial random samples. -/
theorem totalInitDeficit_nil_precondFamily {Anum : PrecondFamily → Type*} {C : Type*} :
    totalInitDeficit ([] : List (SolverSpace PrecondFamily Anum × C × ℝ)) 3 = 6 := by
  rw [totalInitDeficit_nil]
  have hcard : Fintype.card PrecondFamily = 2 := by decide
  rw [hcard]

/-- Cold-start mandatory random-exploration count for the extended non-isothermal solver space
`ExtendedThermalCat` (`19` options) at $n_{\mathrm{init}} = 3$: exactly `57` initial random
samples. -/
theorem totalInitDeficit_nil_extendedThermalCat {Anum : ExtendedThermalCat → Type*} {C : Type*} :
    totalInitDeficit ([] : List (SolverSpace ExtendedThermalCat Anum × C × ℝ)) 3 = 57 := by
  rw [totalInitDeficit_nil, card_extendedThermalCat]

/-- Appending newly collected online performance data `D₂` to an existing dataset `D₁` never
increases `totalInitDeficit`. -/
theorem totalInitDeficit_append_le {Acat : Type*} [Fintype Acat] [DecidableEq Acat]
    {Anum : Acat → Type*} {C : Type*}
    (D₁ D₂ : List (SolverSpace Acat Anum × C × ℝ)) (nInit : ℕ) :
    totalInitDeficit (D₁ ++ D₂) nInit ≤ totalInitDeficit D₁ nInit := by
  rw [totalInitDeficit_def, totalInitDeficit_def]
  refine Finset.sum_le_sum fun aCat _ ↦ ?_
  rw [categorySampleCount_append]
  omega

/-- **Warm-Start Cold-Phase Elimination**: if a transferred prior dataset `D₀` already contains at
least `nInit` samples for every categorical solver branch, then for every online continuation
`D_new` the initialization deficit is identically `0` and no category triggers mandatory random
cold-start initialization. -/
theorem totalInitDeficit_warmStart {Acat : Type*} [Fintype Acat] [DecidableEq Acat]
    {Anum : Acat → Type*} {C : Type*}
    {D₀ : List (SolverSpace Acat Anum × C × ℝ)} {nInit : ℕ}
    (hWarm : ∀ aCat : Acat, nInit ≤ categorySampleCount D₀ aCat)
    (D_new : List (SolverSpace Acat Anum × C × ℝ)) :
    totalInitDeficit (D₀ ++ D_new) nInit = 0 ∧
      ∀ aCat : Acat, ¬ needsRandomInit (D₀ ++ D_new) nInit aCat := by
  have hNoInit : ∀ aCat : Acat, ¬ needsRandomInit (D₀ ++ D_new) nInit aCat := fun aCat ↦
    not_needsRandomInit_append_of_not_needsRandomInit D_new
      (not_needsRandomInit_of_le (hWarm aCat))
  exact ⟨(totalInitDeficit_eq_zero_iff (D₀ ++ D_new) nInit).mpr hNoInit, hNoInit⟩

end ExplorationAndWarmStart

/-! ### 4. Extended 19-Solver Space: Schur Variants, GP-UCB & Multi-Instance Exploration -/

section ExtendedSolverSpaceSynthesis

/-- Block Schur-complement preconditioner dispatched by `SchurVariant` (`lower`, `upper`, or
`full`) for approximate pressure and thermal-Schur block inverses `Ppp` and `PST` and off-diagonal
coupling blocks `ApT` and `ATp`. -/
def schurPreconditionerByVariant {mp mT R : Type*}
    [Fintype mp] [Fintype mT] [DecidableEq mp] [DecidableEq mT] [CommRing R]
    (v : SchurVariant) (Ppp : Matrix mp mp R) (PST : Matrix mT mT R)
    (ApT : Matrix mp mT R) (ATp : Matrix mT mp R) :
    Matrix (mp ⊕ mT) (mp ⊕ mT) R :=
  match v with
  | .lower => thermalSchurLower Ppp PST ATp
  | .upper => thermalSchurUpper Ppp PST ApT
  | .full => thermalSchurFull Ppp PST ApT ATp

/-- Definitional expansion of `SolverSelection.schurPreconditionerByVariant`. -/
theorem schurPreconditionerByVariant_def {mp mT R : Type*}
    [Fintype mp] [Fintype mT] [DecidableEq mp] [DecidableEq mT] [CommRing R]
    (v : SchurVariant) (Ppp : Matrix mp mp R) (PST : Matrix mT mT R)
    (ApT : Matrix mp mT R) (ATp : Matrix mT mp R) :
    schurPreconditionerByVariant v Ppp PST ApT ATp =
      match v with
      | .lower => thermalSchurLower Ppp PST ATp
      | .upper => thermalSchurUpper Ppp PST ApT
      | .full => thermalSchurFull Ppp PST ApT ATp :=
  rfl

/-- Evaluation of `schurPreconditionerByVariant` at `.lower`. -/
@[simp, grind =]
theorem schurPreconditionerByVariant_lower {mp mT R : Type*}
    [Fintype mp] [Fintype mT] [DecidableEq mp] [DecidableEq mT] [CommRing R]
    (Ppp : Matrix mp mp R) (PST : Matrix mT mT R)
    (ApT : Matrix mp mT R) (ATp : Matrix mT mp R) :
    schurPreconditionerByVariant .lower Ppp PST ApT ATp = thermalSchurLower Ppp PST ATp :=
  rfl

/-- Evaluation of `schurPreconditionerByVariant` at `.upper`. -/
@[simp, grind =]
theorem schurPreconditionerByVariant_upper {mp mT R : Type*}
    [Fintype mp] [Fintype mT] [DecidableEq mp] [DecidableEq mT] [CommRing R]
    (Ppp : Matrix mp mp R) (PST : Matrix mT mT R)
    (ApT : Matrix mp mT R) (ATp : Matrix mT mp R) :
    schurPreconditionerByVariant .upper Ppp PST ApT ATp = thermalSchurUpper Ppp PST ApT :=
  rfl

/-- Evaluation of `schurPreconditionerByVariant` at `.full`. -/
@[simp, grind =]
theorem schurPreconditionerByVariant_full {mp mT R : Type*}
    [Fintype mp] [Fintype mT] [DecidableEq mp] [DecidableEq mT] [CommRing R]
    (Ppp : Matrix mp mp R) (PST : Matrix mT mT R)
    (ApT : Matrix mp mT R) (ATp : Matrix mT mp R) :
    schurPreconditionerByVariant .full Ppp PST ApT ATp = thermalSchurFull Ppp PST ApT ATp :=
  rfl

/-- At exact subblock inverses `(App⁻¹, S_T⁻¹)`, `.full` inverts the coupled Jacobian `J` in `1`
step on both sides, `.upper` satisfies `2`-step right-preconditioned Krylov nilpotency
`(J P - 1)^2 = 0`, and `.lower` satisfies `2`-step left-preconditioned Krylov nilpotency
`(P J - 1)^2 = 0`. -/
theorem schurPreconditionerByVariant_exact_and_nilpotent {mp mT R : Type*}
    [Fintype mp] [Fintype mT] [DecidableEq mp] [DecidableEq mT] [CommRing R]
    {App : Matrix mp mp R} {ApT : Matrix mp mT R}
    {ATp : Matrix mT mp R} {ATT : Matrix mT mT R}
    (hApp : IsUnit App) (hST : IsUnit (thermalSchurComplement App ApT ATp ATT)) :
    let J := Matrix.fromBlocks App ApT ATp ATT
    let SInv := (thermalSchurComplement App ApT ATp ATT)⁻¹
    (J * schurPreconditionerByVariant .full App⁻¹ SInv ApT ATp = 1 ∧
      schurPreconditionerByVariant .full App⁻¹ SInv ApT ATp * J = 1) ∧
    (J * schurPreconditionerByVariant .upper App⁻¹ SInv ApT ATp - 1) ^ 2 = 0 ∧
    (schurPreconditionerByVariant .lower App⁻¹ SInv ApT ATp * J - 1) ^ 2 = 0 := by
  intro J SInv
  rw [schurPreconditionerByVariant_full, schurPreconditionerByVariant_upper,
    schurPreconditionerByVariant_lower]
  exact ⟨⟨thermalBlockJacobian_mul_thermalSchurFull hApp hST,
      thermalSchurFull_mul_thermalBlockJacobian hApp hST⟩,
    sq_mul_thermalSchurUpper_sub_one hApp hST,
    sq_thermalSchurLower_mul_sub_one hApp hST⟩

/-- Every extended thermal configuration `c : ExtendedThermalCat` carrying a Schur variant
`schurVariant c = some v` belongs to the Schur preconditioner family, and its associated exact-block
preconditioner `schurPreconditionerByVariant v App⁻¹ S_T⁻¹ ApT ATp` achieves at most `2`-step
Krylov nilpotency (either left- or right-preconditioned). -/
theorem extendedThermalCat_schurVariant_nilpotent {mp mT R : Type*}
    [Fintype mp] [Fintype mT] [DecidableEq mp] [DecidableEq mT] [CommRing R]
    {c : ExtendedThermalCat} {v : SchurVariant} (hc : schurVariant c = some v)
    {App : Matrix mp mp R} {ApT : Matrix mp mT R}
    {ATp : Matrix mT mp R} {ATT : Matrix mT mT R}
    (hApp : IsUnit App) (hST : IsUnit (thermalSchurComplement App ApT ATp ATT)) :
    precondFamily c = some .schur ∧
      ((Matrix.fromBlocks App ApT ATp ATT *
          schurPreconditionerByVariant v App⁻¹
            (thermalSchurComplement App ApT ATp ATT)⁻¹ ApT ATp - 1) ^ 2 = 0 ∨
        (schurPreconditionerByVariant v App⁻¹
          (thermalSchurComplement App ApT ATp ATT)⁻¹ ApT ATp *
            Matrix.fromBlocks App ApT ATp ATT - 1) ^ 2 = 0) := by
  have hFam : ∀ d : ExtendedThermalCat, ∀ w : SchurVariant,
      schurVariant d = some w → precondFamily d = some .schur := by decide
  refine ⟨hFam c v hc, ?_⟩
  have hNilp := schurPreconditionerByVariant_exact_and_nilpotent hApp hST
  cases v with
  | lower => exact Or.inr hNilp.2.2
  | upper => exact Or.inl hNilp.2.1
  | full =>
    refine Or.inl ?_
    rw [hNilp.1.1, sub_self, zero_pow two_ne_zero]

/-- Uniform random exploration sampling ratios on the `19`-option `ExtendedThermalCat` space:
Schur-complement options have probability `15 / 19`, CPR options have probability `3 / 19`
(`15 / 19 = 5 * (3 / 19)`, a `5 : 1` sampling bias toward Schur under uniform exploration), and the
direct solver has probability `1 / 19`. -/
theorem extendedThermalCat_uniform_sampling_ratios :
    ((Finset.univ.filter
        (fun c : ExtendedThermalCat ↦ precondFamily c = some .schur)).card : ℝ) /
      (Fintype.card ExtendedThermalCat : ℝ) = 15 / 19 ∧
    ((Finset.univ.filter
        (fun c : ExtendedThermalCat ↦ precondFamily c = some .cpr)).card : ℝ) /
      (Fintype.card ExtendedThermalCat : ℝ) = 3 / 19 ∧
    ((Finset.univ.filter
        (fun c : ExtendedThermalCat ↦ precondFamily c = some .schur)).card : ℝ) /
      (Fintype.card ExtendedThermalCat : ℝ) =
      5 * (((Finset.univ.filter
          (fun c : ExtendedThermalCat ↦ precondFamily c = some .cpr)).card : ℝ) /
        (Fintype.card ExtendedThermalCat : ℝ)) ∧
    ((Finset.univ.filter
        (fun c : ExtendedThermalCat ↦ outerSolver c = .direct)).card : ℝ) /
      (Fintype.card ExtendedThermalCat : ℝ) = 1 / 19 := by
  rw [card_schur_extendedThermalCat, card_cpr_extendedThermalCat, card_direct_extendedThermalCat,
    card_extendedThermalCat]
  norm_num

/-- At the default initial exploration rate $\varepsilon_0 = 0.5$, the `2`-instance categorical
space `PrecondFamily` (`CPR` vs `Schur`) has overall step-`0` multi-instance exploration
probability `3 / 4`. -/
theorem multiExploreProb_precondFamily_half :
    multiExploreProb (fun _ : PrecondFamily ↦ (0.5 : ℝ)) = 3 / 4 := by
  rw [multiExploreProb_const]
  have hcard : Fintype.card PrecondFamily = 2 := by decide
  rw [hcard]
  norm_num

/-- At the default initial exploration rate $\varepsilon_0 = 0.5$, the `19`-instance extended
categorical space `ExtendedThermalCat` has overall step-`0` multi-instance exploration probability
`524287 / 524288` ($1 - 2^{-19}$). -/
theorem multiExploreProb_extendedThermalCat_half :
    multiExploreProb (fun _ : ExtendedThermalCat ↦ (0.5 : ℝ)) = 524287 / 524288 := by
  rw [multiExploreProb_const, card_extendedThermalCat]
  norm_num

/-- Expanding the non-isothermal categorical solver space from `PrecondFamily` (`2` instances) to
`ExtendedThermalCat` (`19` instances) at $\varepsilon_0 = 0.5$ strictly raises the step-`0`
multi-instance exploration probability from `3 / 4` to `524287 / 524288`. -/
theorem multiExploreProb_precondFamily_lt_extendedThermalCat_half :
    multiExploreProb (fun _ : PrecondFamily ↦ (0.5 : ℝ)) <
      multiExploreProb (fun _ : ExtendedThermalCat ↦ (0.5 : ℝ)) ∧
    (3 / 4 : ℝ) < 524287 / 524288 := by
  rw [multiExploreProb_precondFamily_half, multiExploreProb_extendedThermalCat_half]
  norm_num

/-- Measure-theoretic step-`0` exploration probability on `ExtendedThermalCat`: for any probability
space $(\Omega, P)$ and `19` mutually independent exploration events
`E : ExtendedThermalCat → Set Ω` each of probability $0.5$, the event $\bigcup_c E_c$ that at least
one heuristic instance overrides greedy exploitation has exact probability `524287 / 524288`. -/
theorem prob_iUnion_extendedThermalCat_half {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {E : ExtendedThermalCat → Set Ω}
    (hMeas : ∀ c, MeasurableSet (E c)) (hIndep : ProbabilityTheory.iIndepSet E P)
    (hHalf : ∀ c, P.real (E c) = 0.5) :
    P.real (⋃ c, E c) = 524287 / 524288 := by
  rw [prob_iUnion_eq_multiExploreProb P hMeas hIndep, show (fun c ↦ P.real (E c)) =
    fun _ : ExtendedThermalCat ↦ (0.5 : ℝ) from funext hHalf,
    multiExploreProb_extendedThermalCat_half]

/-- Well-posedness and existence of a global GP-UCB maximizer across `19` independent `rbfKernel`
Gaussian Process instances on the `6`-dimensional thermal context space `EuclideanSpace ℝ (Fin 6)`:
for positive per-category length scales `l c > 0` and nuggets `τ c > 0`, every category's
nugget-regularized Gram matrix is positive definite, its posterior variance lies in `[0, 1]` and
converges to `1` in the far field, and there exists a category `cStar : ExtendedThermalCat`
maximizing `gpUCB` across all `19` instances at any query context `ctx`. -/
theorem exists_extendedThermalCat_gpUCB_maximizer
    {n : ExtendedThermalCat → Type*} [∀ c, Fintype (n c)] [∀ c, DecidableEq (n c)]
    {l τ : ExtendedThermalCat → ℝ} (hl : ∀ c, 0 < l c) (hτ : ∀ c, 0 < τ c) (α : ℝ)
    (pts : ∀ c : ExtendedThermalCat, n c → EuclideanSpace ℝ (Fin 6))
    (r : ∀ c : ExtendedThermalCat, n c → ℝ)
    (ctx : EuclideanSpace ℝ (Fin 6)) :
    (∀ c : ExtendedThermalCat,
      (ProbabilityTheory.nuggetMatrix (rbfGramMatrix (l c) (pts c)) (τ c)).PosDef) ∧
    (∀ c : ExtendedThermalCat,
      0 ≤ gpPosteriorVar (l c) (τ c) (pts c) ctx ∧
        gpPosteriorVar (l c) (τ c) (pts c) ctx ≤ 1) ∧
    (∀ c : ExtendedThermalCat,
      Tendsto (fun x : EuclideanSpace ℝ (Fin 6) ↦ gpPosteriorVar (l c) (τ c) (pts c) x)
        (Filter.comap norm atTop) (𝓝 1)) ∧
    ∃ cStar : ExtendedThermalCat, ∀ c : ExtendedThermalCat,
      gpUCB (l c) (τ c) α (pts c) (r c) ctx ≤
        gpUCB (l cStar) (τ cStar) α (pts cStar) (r cStar) ctx := by
  refine ⟨fun c ↦ posDef_nugget_rbfGramMatrix (l c) (hτ c) (pts c),
    fun c ↦ ⟨gpPosteriorVar_nonneg (l c) (hτ c) (pts c) ctx,
      gpPosteriorVar_le_one (l c) (hτ c).le (pts c) ctx⟩,
    fun c ↦ tendsto_gpPosteriorVar_one (hl c) (τ c) (pts c) Filter.tendsto_comap, ?_⟩
  obtain ⟨cStar, _, hcMax⟩ := Finset.univ.exists_max_image
    (fun c : ExtendedThermalCat ↦ gpUCB (l c) (τ c) α (pts c) (r c) ctx)
    ⟨ExtendedThermalCat.id1, Finset.mem_univ ExtendedThermalCat.id1⟩
  exact ⟨cStar, fun c ↦ hcMax c (Finset.mem_univ c)⟩

end ExtendedSolverSpaceSynthesis

end SolverSelection
