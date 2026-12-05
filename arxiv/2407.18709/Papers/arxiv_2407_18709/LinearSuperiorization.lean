module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Schröder, Yair Censor, Philipp Süss,
   Karl-Heinz Küfer, "Immunity to Increasing Condition Numbers of Linear Superiorization versus
   Linear Programming", arXiv:2407.18709v3, https://arxiv.org/abs/2407.18709v3. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Superiorization
public import Papers.arxiv_2407_18709.ProblemSetup

/-!
# Linear Superiorization Algorithm, State Correspondence, and Convergence

This module formalizes the linear superiorization (LinSup) algorithm with Agmon--Motzkin--Schönberg
(AMS) half-space projections, box clamping, normalized negative-gradient perturbations, and
restarted exponential step sizes from Section 3.2 of Jan Schröder, Yair Censor, Philipp Süss, and
Karl-Heinz Küfer, *"Immunity to Increasing Condition Numbers of Linear Superiorization versus
Linear Programming"* (`arXiv:2407.18709v3`).

## Main declarations

1. **Single AMS half-space step, cyclic sweep, and box clamping**:
   * `amsStep`, `amsStep_def`, `amsStep_of_gt`, `amsStep_of_le`, `amsStep_idem`.
   * `amsSweep`, `amsSweep_def`, `amsSweep_eq_foldl`, `amsSweep_eq_self_of_feasible`.
   * `boxClamp`, `boxClamp_def`, `boxClamp_apply`, `boxClamp_mem`, `boxClamp_apply_eq_min_max`.
2. **Schedule parameters, step sizes, and negative-gradient direction**:
   * `SuperiorizationSchedule`, `paperSchedule`, `paperSchedule_def`, `paperSchedule_params`.
   * `negGradDir`, `negGradDir_def`, `negGradDir_eq_of_ne_zero`, `norm_negGradDir_le_one`,
     `norm_negGradDir_eq_one`.
   * `stepSize`, `stepSize_def`, `stepSize_zero`, `stepSize_nonneg`, `stepSize_pos`,
     `summable_stepSize`, `tsum_stepSize_le`, `tendsto_stepSize_zero`,
     `paperSchedule_tsum_stepSize_le`.
3. **Linear superiorization sequence and imperative algorithm state**:
   * `linearSuperiorizationSeq`, `linearSuperiorizationSeq_def`, `linearSuperiorizationSeq_zero`,
     `linearSuperiorizationSeq_succ`, `linearSuperiorizationSeq_eq_superiorizedBoxSweep`.
   * `AlgorithmState`, `AlgorithmState.init`, `AlgorithmState.init_def`, `AlgorithmState.step`,
     `AlgorithmState.step_def`, `algorithmState_iterate_eq`.
   * `canonicalSuperiorizationSeq`, `canonicalSuperiorizationSeq_def`.
4. **Convergence, finite-time sweep termination, and stopping criteria**:
   * `linearSuperiorizationSeq_mem_boxSet`, `linearSuperiorizationSeq_mem_boxSet_of_mem`,
     `canonicalSuperiorizationSeq_mem_boxSet`.
   * `norm_linearSuperiorizationSeq_sub_le`, `norm_canonicalSuperiorizationSeq_sub_le`.
   * `tendsto_posPart_inner_sub_linearSuperiorizationSeq`,
     `tendsto_norm_sub_linearSuperiorizationSeq`, `eventually_amsSweep_eq_self`,
     `exists_tendsto_linearSuperiorizationSeq`.
   * `eventually_linearSuperiorizationSeq_step_stopping`,
     `eventually_linearSuperiorizationSeq_rel_stopping`,
     `eventually_linearSuperiorizationSeq_rel_stopping_of_zero_notMem`.
5. **Two-dimensional benchmark witness**:
   * `linearSuperiorization_fin_two_witness`.

## Source correspondence

* Section 3.2 (*The superiorization algorithm*):
  * Equation (9): `amsStep`, `amsStep_def`, `amsStep_of_gt`, `amsStep_of_le`, `amsStep_idem`.
  * Equation (10): `amsSweep`, `amsSweep_def`, `amsSweep_eq_foldl`,
    `amsSweep_eq_self_of_feasible`.
  * Box clamping and restarted exponential step-size schedule: `boxClamp`, `boxClamp_def`,
    `boxClamp_apply`, `boxClamp_mem`, `boxClamp_apply_eq_min_max`, `SuperiorizationSchedule`,
    `paperSchedule`, `paperSchedule_params`, `negGradDir`, `stepSize`, `summable_stepSize`,
    `tsum_stepSize_le`, `tendsto_stepSize_zero`, `paperSchedule_tsum_stepSize_le`.
  * Algorithm 1 (imperative loop state, sequence recurrence, and stopping criteria):
    `linearSuperiorizationSeq`, `linearSuperiorizationSeq_eq_superiorizedBoxSweep`,
    `AlgorithmState`, `AlgorithmState.init`, `AlgorithmState.step`, `algorithmState_iterate_eq`,
    `canonicalSuperiorizationSeq`, `linearSuperiorizationSeq_mem_boxSet`,
    `norm_linearSuperiorizationSeq_sub_le`, `tendsto_posPart_inner_sub_linearSuperiorizationSeq`,
    `tendsto_norm_sub_linearSuperiorizationSeq`, `eventually_amsSweep_eq_self`,
    `exists_tendsto_linearSuperiorizationSeq`,
    `eventually_linearSuperiorizationSeq_step_stopping`,
    `eventually_linearSuperiorizationSeq_rel_stopping`,
    `eventually_linearSuperiorizationSeq_rel_stopping_of_zero_notMem`.
-/

@[expose] public section

namespace Papers.arxiv_2407_18709

open Filter
open scoped InnerProductSpace Topology

/-! ### 1. Single AMS Half-Space Step, Cyclic Sweep, and Box Clamping -/

section AMSStepAndSweep

/-- Single Agmon--Motzkin--Schönberg (AMS) half-space projection step with overshoot `r` for the
`i`-th linear inequality constraint `⟪P.row i, x⟫_ℝ ≤ P.b i`. -/
noncomputable def amsStep {m n : ℕ} (P : BoxLinearProgram m n) (r : ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Optimization.amsHalfSpaceStep (P.row i) (P.b i) r x

/-- Definitional expansion of `amsStep`. -/
theorem amsStep_def {m n : ℕ} (P : BoxLinearProgram m n) (r : ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    amsStep P r i x = Optimization.amsHalfSpaceStep (P.row i) (P.b i) r x :=
  rfl

/-- Active-branch evaluation of `amsStep` when `⟪P.row i, x⟫_ℝ > P.b i`. -/
theorem amsStep_of_gt {m n : ℕ} (P : BoxLinearProgram m n) (r : ℝ) (i : Fin m)
    {x : EuclideanSpace ℝ (Fin n)} (h : ⟪P.row i, x⟫_ℝ > P.b i) :
    amsStep P r i x =
      x - ((⟪P.row i, x⟫_ℝ - P.b i + r * ‖P.row i‖) / ‖P.row i‖ ^ 2) • P.row i :=
  Optimization.amsHalfSpaceStep_of_gt h

/-- Inactive-branch evaluation of `amsStep` when `⟪P.row i, x⟫_ℝ ≤ P.b i`. -/
theorem amsStep_of_le {m n : ℕ} (P : BoxLinearProgram m n) (r : ℝ) (i : Fin m)
    {x : EuclideanSpace ℝ (Fin n)} (h : ⟪P.row i, x⟫_ℝ ≤ P.b i) :
    amsStep P r i x = x :=
  Optimization.amsHalfSpaceStep_of_le h

/-- Unconditional idempotence of `amsStep`. -/
theorem amsStep_idem {m n : ℕ} (P : BoxLinearProgram m n) (r : ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    amsStep P r i (amsStep P r i x) = amsStep P r i x :=
  Optimization.amsHalfSpaceStep_idem (P.row i) (P.b i) r x

/-- Full cyclic AMS sweep across all `m` half-space constraints of `P` with overshoot `r`. -/
noncomputable def amsSweep {m n : ℕ} (P : BoxLinearProgram m n) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Optimization.amsCyclicSweep P.row P.b r x

/-- Definitional expansion of `amsSweep`. -/
theorem amsSweep_def {m n : ℕ} (P : BoxLinearProgram m n) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    amsSweep P r x = Optimization.amsCyclicSweep P.row P.b r x :=
  rfl

private lemma amsSweepPrefix_eq_foldl_take {m n : ℕ} (P : BoxLinearProgram m n) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∀ k ≤ m,
      Optimization.amsSweepPrefix P.row P.b r k x =
        ((List.finRange m).take k).foldl (fun z i ↦ amsStep P r i z) x := by
  intro k hk
  induction k with
  | zero =>
    rw [Optimization.amsSweepPrefix_zero, List.take_zero, List.foldl_nil]
  | succ k ih =>
    have hkm : k < m := hk
    have hlen : k < (List.finRange m).length := by
      rw [List.length_finRange]
      exact hkm
    rw [Optimization.amsSweepPrefix_succ_of_lt _ _ _ hkm, ih (Nat.le_of_succ_le hk),
      List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some, List.foldl_concat,
      List.getElem_finRange, amsStep_def]
    rfl

/-- Exact equivalence between `amsSweep P r x` and left-fold sequential composition of `amsStep`
over `0, 1, ..., m - 1`. -/
theorem amsSweep_eq_foldl {m n : ℕ} (P : BoxLinearProgram m n) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    amsSweep P r x = (List.finRange m).foldl (fun z i ↦ amsStep P r i z) x := by
  rw [amsSweep_def, Optimization.amsCyclicSweep_def,
    amsSweepPrefix_eq_foldl_take P r x m le_rfl, List.take_of_length_le (by simp)]

/-- Fixed-point invariance of `amsSweep P r` on every feasible point `x ∈ P.feasibleSet`. -/
theorem amsSweep_eq_self_of_feasible {m n : ℕ} (P : BoxLinearProgram m n) (r : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.feasibleSet) :
    amsSweep P r x = x := by
  rw [amsSweep_def]
  exact (Optimization.amsCyclicSweep_eq_self_of_forall_le r
    (BoxLinearProgram.mem_feasibleSet_iff.mp hx).1).1

/-- Coordinatewise Euclidean projection onto the box `[P.l, P.u]`. -/
def boxClamp {m n : ℕ} (P : BoxLinearProgram m n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  BoxProjection.extendedEuclideanBoxProj
    (fun j ↦ (P.l j : EReal)) (fun j ↦ (P.u j : EReal)) x

/-- Definitional expansion of `boxClamp`. -/
theorem boxClamp_def {m n : ℕ} (P : BoxLinearProgram m n) (x : EuclideanSpace ℝ (Fin n)) :
    boxClamp P x =
      BoxProjection.extendedEuclideanBoxProj
        (fun j ↦ (P.l j : EReal)) (fun j ↦ (P.u j : EReal)) x :=
  rfl

/-- Coordinatewise evaluation of `boxClamp`. -/
@[simp, grind =]
theorem boxClamp_apply {m n : ℕ} (P : BoxLinearProgram m n)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    boxClamp P x j =
      BoxProjection.extendedScalarBoxProj (P.l j : EReal) (P.u j : EReal) (x j) :=
  rfl

private lemma isExtendedBox_of_forall_le {m n : ℕ} (P : BoxLinearProgram m n)
    (h : ∀ j, P.l j ≤ P.u j) :
    BoxProjection.IsExtendedBox (fun j ↦ (P.l j : EReal)) (fun j ↦ (P.u j : EReal)) :=
  fun j ↦ ⟨EReal.coe_le_coe_iff.mpr (h j), EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- Whenever `∀ j, P.l j ≤ P.u j`, `boxClamp P x` belongs to `P.boxSet`. -/
theorem boxClamp_mem {m n : ℕ} (P : BoxLinearProgram m n) (h : ∀ j, P.l j ≤ P.u j)
    (x : EuclideanSpace ℝ (Fin n)) :
    boxClamp P x ∈ P.boxSet := by
  rw [boxClamp_def, BoxLinearProgram.boxSet_def]
  exact BoxProjection.extendedEuclideanBoxProj_mem (isExtendedBox_of_forall_le P h) x

/-- Coordinatewise clamping identity `(boxClamp P x) j = min (max (x j) (P.l j)) (P.u j)`
whenever `∀ j, P.l j ≤ P.u j`. -/
theorem boxClamp_apply_eq_min_max {m n : ℕ} (P : BoxLinearProgram m n)
    (h : ∀ j, P.l j ≤ P.u j) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    boxClamp P x j = min (max (x j) (P.l j)) (P.u j) := by
  rw [boxClamp_apply, BoxProjection.extendedScalarBoxProj_coe_coe_eq_projIcc (h j) (x j),
    Set.coe_projIcc]
  rcases le_total (x j) (P.l j) with hxl | hxl
  · rw [min_eq_right (hxl.trans (h j)), max_eq_left hxl, max_eq_right hxl, min_eq_left (h j)]
  · rcases le_total (x j) (P.u j) with hxu | hxu
    · rw [min_eq_right hxu, max_eq_right hxl, max_eq_left hxl, min_eq_left hxu]
    · rw [min_eq_left hxu, max_eq_right (h j), max_eq_left hxl, min_eq_right hxu]

end AMSStepAndSweep

/-! ### 2. Schedule Parameters, Perturbation Direction, and Restarted Step Sizes -/

section ScheduleAndDirection

/-- Parameter bundle governing the linear superiorization schedule: stopping tolerance `ε`,
exponential decay kernel `α`, initial step size `η₀`, AMS overshoot `r`, and reset period
`τReset`. -/
@[ext]
structure SuperiorizationSchedule where
  /-- Tolerance `ε` for constraint residual and relative step change stopping tests. -/
  ε : ℝ
  /-- Exponential step-size decay factor `α`. -/
  α : ℝ
  /-- Initial step size `η₀`. -/
  η₀ : ℝ
  /-- AMS half-space overshoot parameter `r`. -/
  r : ℝ
  /-- Number of iterations `τReset` between step-size restarts. -/
  τReset : ℕ

/-- Default superiorization schedule parameters `ε = 10⁻⁸`, `α = 0.99`, `η₀ = 10`, `r = 10⁻³`,
and `τReset = 20`. -/
noncomputable def paperSchedule : SuperiorizationSchedule :=
  ⟨1e-8, 0.99, 10, 1e-3, 20⟩

/-- Definitional expansion of `paperSchedule`. -/
theorem paperSchedule_def :
    paperSchedule = ⟨1e-8, 0.99, 10, 1e-3, 20⟩ :=
  rfl

/-- Exact rational values of all fields of `paperSchedule`. -/
theorem paperSchedule_params :
    paperSchedule.ε = 1 / 10 ^ 8 ∧
      paperSchedule.α = 99 / 100 ∧
      paperSchedule.η₀ = 10 ∧
      paperSchedule.r = 1 / 10 ^ 3 ∧
      paperSchedule.τReset = 20 := by
  rw [paperSchedule_def]
  norm_num

/-- Normalized negative gradient perturbation direction `-(‖c‖⁻¹ • c)` for linear cost `c`. -/
noncomputable def negGradDir {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  -(‖c‖⁻¹ • c)

/-- Definitional expansion of `negGradDir`. -/
theorem negGradDir_def {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    negGradDir c = -(‖c‖⁻¹ • c) :=
  rfl

/-- Explicit expression for `negGradDir c` when `c ≠ 0`. -/
theorem negGradDir_eq_of_ne_zero {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0) :
    negGradDir c = -(‖c‖⁻¹ • c) := by
  have hne : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  rfl

/-- Uniform unit-norm bound `‖negGradDir c‖ ≤ 1` for all `c : EuclideanSpace ℝ (Fin n)`. -/
theorem norm_negGradDir_le_one {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    ‖negGradDir c‖ ≤ 1 := by
  rw [negGradDir_def, norm_neg, norm_smul, norm_inv, norm_norm]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]

/-- Exact unit norm `‖negGradDir c‖ = 1` whenever `c ≠ 0`. -/
theorem norm_negGradDir_eq_one {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0) :
    ‖negGradDir c‖ = 1 := by
  rw [negGradDir_def, norm_neg, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]

/-- Restarted exponential step size `stepSize S k = S.η₀ * S.α ^ (k / S.τReset + k % S.τReset)`
at iteration `k`. -/
def stepSize (S : SuperiorizationSchedule) (k : ℕ) : ℝ :=
  Optimization.restartedExpStepSize S.η₀ S.α S.τReset k

/-- Definitional expansion of `stepSize`. -/
theorem stepSize_def (S : SuperiorizationSchedule) (k : ℕ) :
    stepSize S k = Optimization.restartedExpStepSize S.η₀ S.α S.τReset k :=
  rfl

/-- Initial step size `stepSize S 0 = S.η₀`. -/
@[simp, grind =]
theorem stepSize_zero (S : SuperiorizationSchedule) :
    stepSize S 0 = S.η₀ := by
  rw [stepSize_def, Optimization.restartedExpStepSize_zero]

/-- Nonnegativity of `stepSize S k` when `0 ≤ S.η₀` and `0 ≤ S.α`. -/
theorem stepSize_nonneg {S : SuperiorizationSchedule} (hη₀ : 0 ≤ S.η₀) (hα : 0 ≤ S.α) (k : ℕ) :
    0 ≤ stepSize S k :=
  Optimization.restartedExpStepSize_nonneg hη₀ hα S.τReset k

/-- Strict positivity of `stepSize S k` when `0 < S.η₀` and `0 < S.α`. -/
theorem stepSize_pos {S : SuperiorizationSchedule} (hη₀ : 0 < S.η₀) (hα : 0 < S.α) (k : ℕ) :
    0 < stepSize S k :=
  Optimization.restartedExpStepSize_pos hη₀ hα S.τReset k

/-- Summability of `stepSize S` when `0 ≤ S.η₀`, `0 ≤ S.α < 1`, and `0 < S.τReset`. -/
theorem summable_stepSize {S : SuperiorizationSchedule} (hη₀ : 0 ≤ S.η₀) (hα : 0 ≤ S.α)
    (hα1 : S.α < 1) (hτ : 0 < S.τReset) :
    Summable (stepSize S) :=
  Optimization.summable_restartedExpStepSize hη₀ hα hα1 hτ

/-- Geometric upper bound `∑' k, stepSize S k ≤ S.η₀ * S.τReset / (1 - S.α)` when `0 ≤ S.η₀`,
`0 ≤ S.α < 1`, and `0 < S.τReset`. -/
theorem tsum_stepSize_le {S : SuperiorizationSchedule} (hη₀ : 0 ≤ S.η₀) (hα : 0 ≤ S.α)
    (hα1 : S.α < 1) (hτ : 0 < S.τReset) :
    ∑' k, stepSize S k ≤ S.η₀ * S.τReset / (1 - S.α) :=
  Optimization.tsum_restartedExpStepSize_le hη₀ hα hα1 hτ

/-- Vanishing limit `stepSize S k → 0` as `k → ∞` when `0 ≤ S.η₀`, `0 ≤ S.α < 1`, and
`0 < S.τReset`. -/
theorem tendsto_stepSize_zero {S : SuperiorizationSchedule} (hη₀ : 0 ≤ S.η₀) (hα : 0 ≤ S.α)
    (hα1 : S.α < 1) (hτ : 0 < S.τReset) :
    Tendsto (stepSize S) atTop (𝓝 0) :=
  Optimization.tendsto_restartedExpStepSize_zero hη₀ hα hα1 hτ

/-- Total step-size series bound `∑' k, stepSize paperSchedule k ≤ 20000` for `paperSchedule`. -/
theorem paperSchedule_tsum_stepSize_le :
    ∑' k, stepSize paperSchedule k ≤ 20000 := by
  obtain ⟨_, hα, hη₀, _, hτ⟩ := paperSchedule_params
  have hle := tsum_stepSize_le (S := paperSchedule) (by linarith) (by linarith)
    (by linarith) (by omega)
  rw [hη₀, hα, hτ] at hle
  norm_num at hle
  exact hle

end ScheduleAndDirection

/-! ### 3. Linear Superiorization Sequence and Imperative State Correspondence -/

section SequenceAndState

/-- Linear superiorization sequence generated from initial point `x₀` under box linear program `P`
and schedule `S`: each step adds `stepSize S k • negGradDir P.c`, applies `amsSweep P S.r`, and
clamps to `[P.l, P.u]` via `boxClamp P`. -/
noncomputable def linearSuperiorizationSeq {m n : ℕ} (P : BoxLinearProgram m n)
    (S : SuperiorizationSchedule) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 =>
    boxClamp P
      (amsSweep P S.r
        (linearSuperiorizationSeq P S x₀ k + stepSize S k • negGradDir P.c))

/-- Definitional characterization of `linearSuperiorizationSeq`. -/
theorem linearSuperiorizationSeq_def {m n : ℕ} (P : BoxLinearProgram m n)
    (S : SuperiorizationSchedule) (x₀ : EuclideanSpace ℝ (Fin n)) :
    linearSuperiorizationSeq P S x₀ = fun k ↦ match k with
      | 0 => x₀
      | k + 1 =>
        boxClamp P
          (amsSweep P S.r
            (linearSuperiorizationSeq P S x₀ k + stepSize S k • negGradDir P.c)) := by
  funext k; cases k <;> rfl

/-- Initial iterate `linearSuperiorizationSeq P S x₀ 0 = x₀`. -/
@[simp, grind =]
theorem linearSuperiorizationSeq_zero {m n : ℕ} (P : BoxLinearProgram m n)
    (S : SuperiorizationSchedule) (x₀ : EuclideanSpace ℝ (Fin n)) :
    linearSuperiorizationSeq P S x₀ 0 = x₀ :=
  rfl

/-- Successor recurrence `linearSuperiorizationSeq P S x₀ (k + 1)`. -/
@[simp, grind =]
theorem linearSuperiorizationSeq_succ {m n : ℕ} (P : BoxLinearProgram m n)
    (S : SuperiorizationSchedule) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    linearSuperiorizationSeq P S x₀ (k + 1) =
      boxClamp P
        (amsSweep P S.r
          (linearSuperiorizationSeq P S x₀ k + stepSize S k • negGradDir P.c)) :=
  rfl

/-- Exact identification of `linearSuperiorizationSeq P S x₀` with
`Optimization.superiorizedBoxSweep` on `P`'s box bounds, constraint rows, right-hand side,
overshoot, restarted step sizes, and constant negative-gradient direction. -/
theorem linearSuperiorizationSeq_eq_superiorizedBoxSweep {m n : ℕ} (P : BoxLinearProgram m n)
    (S : SuperiorizationSchedule) (x₀ : EuclideanSpace ℝ (Fin n)) :
    linearSuperiorizationSeq P S x₀ =
      Optimization.superiorizedBoxSweep
        (fun j ↦ (P.l j : EReal)) (fun j ↦ (P.u j : EReal))
        P.row P.b S.r (stepSize S) (fun _ ↦ negGradDir P.c) x₀ := by
  funext k
  induction k with
  | zero =>
    rw [linearSuperiorizationSeq_zero, Optimization.superiorizedBoxSweep_zero]
  | succ k ih =>
    rw [linearSuperiorizationSeq_succ, Optimization.superiorizedBoxSweep_succ,
      boxClamp_def, amsSweep_def, ih]

/-- Imperative loop state `(k, τ, ρ, η, x, xPrev)` of the linear superiorization algorithm. -/
@[ext]
structure AlgorithmState (m n : ℕ) where
  /-- Outer iteration counter `k`. -/
  k : ℕ
  /-- Within-cycle step counter `τ`. -/
  τ : ℕ
  /-- Completed restart-cycle counter `ρ`. -/
  ρ : ℕ
  /-- Active perturbation step size `η`. -/
  η : ℝ
  /-- Current iterate `x^k`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Previous iterate `x^{k-1}` (initialized to `x^0 + onesVec n`). -/
  xPrev : EuclideanSpace ℝ (Fin n)

/-- Initial imperative loop state `⟨0, 0, 0, S.η₀, x₀, x₀ + onesVec n⟩`. -/
def AlgorithmState.init {m n : ℕ} (S : SuperiorizationSchedule)
    (x₀ : EuclideanSpace ℝ (Fin n)) : AlgorithmState m n where
  k := 0
  τ := 0
  ρ := 0
  η := S.η₀
  x := x₀
  xPrev := x₀ + onesVec n

/-- Definitional expansion of `AlgorithmState.init`. -/
theorem AlgorithmState.init_def {m n : ℕ} (S : SuperiorizationSchedule)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    AlgorithmState.init (m := m) S x₀ =
      { k := 0
        τ := 0
        ρ := 0
        η := S.η₀
        x := x₀
        xPrev := x₀ + onesVec n } :=
  rfl

/-- Single imperative loop transition of `AlgorithmState`: updates `x` by a negative-gradient
perturbation, cyclic AMS sweep, and box clamp, shifts `xPrev := st.x`, and updates `(τ, ρ, η)`
with resets every `S.τReset` steps. -/
noncomputable def AlgorithmState.step {m n : ℕ} (P : BoxLinearProgram m n)
    (S : SuperiorizationSchedule) (st : AlgorithmState m n) : AlgorithmState m n :=
  let xNext := boxClamp P (amsSweep P S.r (st.x + st.η • negGradDir P.c))
  if st.τ + 1 < S.τReset then
    { k := st.k + 1
      τ := st.τ + 1
      ρ := st.ρ
      η := st.η * S.α
      x := xNext
      xPrev := st.x }
  else
    { k := st.k + 1
      τ := 0
      ρ := st.ρ + 1
      η := S.η₀ * S.α ^ (st.ρ + 1)
      x := xNext
      xPrev := st.x }

/-- Definitional expansion of `AlgorithmState.step`. -/
theorem AlgorithmState.step_def {m n : ℕ} (P : BoxLinearProgram m n)
    (S : SuperiorizationSchedule) (st : AlgorithmState m n) :
    AlgorithmState.step P S st =
      let xNext := boxClamp P (amsSweep P S.r (st.x + st.η • negGradDir P.c))
      if st.τ + 1 < S.τReset then
        { k := st.k + 1
          τ := st.τ + 1
          ρ := st.ρ
          η := st.η * S.α
          x := xNext
          xPrev := st.x }
      else
        { k := st.k + 1
          τ := 0
          ρ := st.ρ + 1
          η := S.η₀ * S.α ^ (st.ρ + 1)
          x := xNext
          xPrev := st.x } :=
  rfl

/-- Exact correspondence between `k` iterations of `AlgorithmState.step P S` from
`AlgorithmState.init S x₀` and `linearSuperiorizationSeq P S x₀` when `0 < S.τReset`. -/
theorem algorithmState_iterate_eq {m n : ℕ} (P : BoxLinearProgram m n)
    (S : SuperiorizationSchedule) (hτ : 0 < S.τReset)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (AlgorithmState.step P S)^[k] (AlgorithmState.init S x₀) =
      { k := k
        τ := k % S.τReset
        ρ := k / S.τReset
        η := stepSize S k
        x := linearSuperiorizationSeq P S x₀ k
        xPrev := if k = 0 then x₀ + onesVec n else linearSuperiorizationSeq P S x₀ (k - 1) } := by
  induction k with
  | zero =>
    simp [AlgorithmState.init_def, Nat.zero_mod, Nat.zero_div]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, AlgorithmState.step_def]
    dsimp only
    have hr0 : (Optimization.RestartedExpState.step S.η₀ S.α S.τReset)^[k] ⟨0, 0, S.η₀⟩ =
        ⟨k % S.τReset, k / S.τReset, Optimization.restartedExpStepSize S.η₀ S.α S.τReset k⟩ :=
      Optimization.restartedExpState_iterate_eq S.η₀ S.α hτ k
    have hr1 : (Optimization.RestartedExpState.step S.η₀ S.α S.τReset)^[k + 1] ⟨0, 0, S.η₀⟩ =
        ⟨(k + 1) % S.τReset, (k + 1) / S.τReset,
          Optimization.restartedExpStepSize S.η₀ S.α S.τReset (k + 1)⟩ :=
      Optimization.restartedExpState_iterate_eq S.η₀ S.α hτ (k + 1)
    rw [Function.iterate_succ_apply', hr0, Optimization.RestartedExpState.step_def] at hr1
    by_cases h : k % S.τReset + 1 < S.τReset
    · simp only [h, ↓reduceIte, Nat.succ_ne_zero, add_tsub_cancel_right] at hr1 ⊢
      have hτ_eq : k % S.τReset + 1 = (k + 1) % S.τReset :=
        congrArg Optimization.RestartedExpState.τ hr1
      have hρ_eq : k / S.τReset = (k + 1) / S.τReset :=
        congrArg Optimization.RestartedExpState.ρ hr1
      have hη_eq : Optimization.restartedExpStepSize S.η₀ S.α S.τReset k * S.α =
          Optimization.restartedExpStepSize S.η₀ S.α S.τReset (k + 1) :=
        congrArg Optimization.RestartedExpState.η hr1
      ext
      · rfl
      · exact hτ_eq
      · exact hρ_eq
      · simpa [stepSize_def] using hη_eq
      · rfl
      · rfl
    · simp only [h, ↓reduceIte, Nat.succ_ne_zero, add_tsub_cancel_right] at hr1 ⊢
      have hτ_eq : (0 : ℕ) = (k + 1) % S.τReset :=
        congrArg Optimization.RestartedExpState.τ hr1
      have hρ_eq : k / S.τReset + 1 = (k + 1) / S.τReset :=
        congrArg Optimization.RestartedExpState.ρ hr1
      have hη_eq : S.η₀ * S.α ^ (k / S.τReset + 1) =
          Optimization.restartedExpStepSize S.η₀ S.α S.τReset (k + 1) :=
        congrArg Optimization.RestartedExpState.η hr1
      ext
      · rfl
      · exact hτ_eq
      · exact hρ_eq
      · simpa [stepSize_def] using hη_eq
      · rfl
      · rfl

/-- Canonical linear superiorization sequence initialized at `onesVec n` on
`canonicalLinearProgram A c`. -/
noncomputable def canonicalSuperiorizationSeq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (S : SuperiorizationSchedule) :
    ℕ → EuclideanSpace ℝ (Fin n) :=
  linearSuperiorizationSeq (canonicalLinearProgram A c) S (onesVec n)

/-- Definitional expansion of `canonicalSuperiorizationSeq`. -/
theorem canonicalSuperiorizationSeq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (S : SuperiorizationSchedule) :
    canonicalSuperiorizationSeq A c S =
      linearSuperiorizationSeq (canonicalLinearProgram A c) S (onesVec n) :=
  rfl

end SequenceAndState

/-! ### 4. Convergence, Finite-Time Sweep Termination, and Stopping Criteria -/

section ConvergenceAndStopping

private lemma mem_extendedBox_iff_boxSet {m n : ℕ} (P : BoxLinearProgram m n)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ BoxProjection.extendedBox (fun j ↦ (P.l j : EReal)) (fun j ↦ (P.u j : EReal)) ↔
      x ∈ P.boxSet := by
  rw [BoxLinearProgram.boxSet_def]

/-- Every iterate `k ≥ 1` of `linearSuperiorizationSeq P S x₀` lies in `P.boxSet` whenever
`∀ j, P.l j ≤ P.u j`. -/
theorem linearSuperiorizationSeq_mem_boxSet {m n : ℕ} (P : BoxLinearProgram m n)
    (S : SuperiorizationSchedule) (x₀ : EuclideanSpace ℝ (Fin n))
    (h : ∀ j, P.l j ≤ P.u j) (k : ℕ) (hk : 1 ≤ k) :
    linearSuperiorizationSeq P S x₀ k ∈ P.boxSet := by
  rw [linearSuperiorizationSeq_eq_superiorizedBoxSweep, ← mem_extendedBox_iff_boxSet]
  exact Optimization.superiorizedBoxSweep_mem (isExtendedBox_of_forall_le P h) k hk

/-- If `x₀ ∈ P.boxSet`, then every iterate `k : ℕ` of `linearSuperiorizationSeq P S x₀` lies in
`P.boxSet`. -/
theorem linearSuperiorizationSeq_mem_boxSet_of_mem {m n : ℕ} (P : BoxLinearProgram m n)
    (S : SuperiorizationSchedule) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ P.boxSet)
    (k : ℕ) :
    linearSuperiorizationSeq P S x₀ k ∈ P.boxSet := by
  have hbox : BoxProjection.IsExtendedBox (fun j ↦ (P.l j : EReal)) (fun j ↦ (P.u j : EReal)) :=
    P.isExtendedBox_of_boxSet_nonempty ⟨x₀, hx₀⟩
  rw [linearSuperiorizationSeq_eq_superiorizedBoxSweep, ← mem_extendedBox_iff_boxSet]
  exact Optimization.superiorizedBoxSweep_mem_of_mem hbox
    ((mem_extendedBox_iff_boxSet P x₀).mpr hx₀) k

/-- Every iterate `k : ℕ` of `canonicalSuperiorizationSeq A c S` lies in
`(canonicalLinearProgram A c).boxSet`. -/
theorem canonicalSuperiorizationSeq_mem_boxSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (S : SuperiorizationSchedule) (k : ℕ) :
    canonicalSuperiorizationSeq A c S k ∈ (canonicalLinearProgram A c).boxSet := by
  rw [canonicalSuperiorizationSeq_def]
  exact linearSuperiorizationSeq_mem_boxSet_of_mem (canonicalLinearProgram A c) S
    (BoxLinearProgram.mem_feasibleSet_iff.mp
      (onesVec_mem_canonicalLinearProgram_feasibleSet A c)).2 k

/-- Uniform distance bound `‖x k - y‖ ≤ ‖x₀ - y‖ + ∑' j, stepSize S j` relative to any
`S.r`-interior box point `y ∈ P.boxSet`. -/
theorem norm_linearSuperiorizationSeq_sub_le {m n : ℕ} (P : BoxLinearProgram m n)
    (S : SuperiorizationSchedule) (x₀ : EuclideanSpace ℝ (Fin n))
    (hr : 0 ≤ S.r) (hη₀ : 0 ≤ S.η₀) (hα : 0 ≤ S.α) (hα1 : S.α < 1) (hτ : 0 < S.τReset)
    {y : EuclideanSpace ℝ (Fin n)} (hy_mem : y ∈ P.boxSet)
    (hy : ∀ i, ⟪P.row i, y⟫_ℝ + S.r * ‖P.row i‖ ≤ P.b i) (k : ℕ) :
    ‖linearSuperiorizationSeq P S x₀ k - y‖ ≤ ‖x₀ - y‖ + ∑' j, stepSize S j := by
  have hbox : BoxProjection.IsExtendedBox (fun j ↦ (P.l j : EReal)) (fun j ↦ (P.u j : EReal)) :=
    P.isExtendedBox_of_boxSet_nonempty ⟨y, hy_mem⟩
  rw [linearSuperiorizationSeq_eq_superiorizedBoxSweep]
  exact Optimization.norm_superiorizedBoxSweep_sub_le hbox hr
    (stepSize_nonneg hη₀ hα) (summable_stepSize hη₀ hα hα1 hτ)
    (fun _ ↦ norm_negGradDir_le_one P.c)
    ((mem_extendedBox_iff_boxSet P y).mpr hy_mem) hy k

/-- Uniform distance bound `‖canonicalSuperiorizationSeq A c S k - onesVec n‖ ≤ ∑' j, stepSize S j`
whenever `onesVec n` is `S.r`-interior (`∀ i, S.r * ‖(canonicalLinearProgram A c).row i‖ ≤ 1`). -/
theorem norm_canonicalSuperiorizationSeq_sub_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (S : SuperiorizationSchedule)
    (hr : 0 ≤ S.r) (hη₀ : 0 ≤ S.η₀) (hα : 0 ≤ S.α) (hα1 : S.α < 1) (hτ : 0 < S.τReset)
    (hrow : ∀ i, S.r * ‖(canonicalLinearProgram A c).row i‖ ≤ 1) (k : ℕ) :
    ‖canonicalSuperiorizationSeq A c S k - onesVec n‖ ≤ ∑' j, stepSize S j := by
  set P := canonicalLinearProgram A c
  have hy_mem : onesVec n ∈ P.boxSet :=
    (BoxLinearProgram.mem_feasibleSet_iff.mp
      (onesVec_mem_canonicalLinearProgram_feasibleSet A c)).2
  have hy : ∀ i, ⟪P.row i, onesVec n⟫_ℝ + S.r * ‖P.row i‖ ≤ P.b i := by
    intro i
    have hrow_i : S.r * ‖P.row i‖ ≤ 1 := hrow i
    dsimp only [P]
    rw [canonicalLinearProgram_def, BoxLinearProgram.inner_row_eq]
    change A.toEuclideanLin (onesVec n) i + S.r * ‖(canonicalLinearProgram A c).row i‖ ≤
      A.toEuclideanLin (onesVec n) i + 1
    linarith
  have hle := norm_linearSuperiorizationSeq_sub_le P S (onesVec n) hr hη₀ hα hα1 hτ
    hy_mem hy k
  simpa [canonicalSuperiorizationSeq_def, P] using hle

/-- Asymptotic constraint feasibility `max (⟪P.row i, x k⟫_ℝ - P.b i) 0 → 0` for all `i : Fin m`
when `0 ≤ S.r` and an `S.r`-interior point exists in `P.boxSet`. -/
theorem tendsto_posPart_inner_sub_linearSuperiorizationSeq {m n : ℕ}
    (P : BoxLinearProgram m n) (S : SuperiorizationSchedule) (x₀ : EuclideanSpace ℝ (Fin n))
    (hr : 0 ≤ S.r) (hη₀ : 0 ≤ S.η₀) (hα : 0 ≤ S.α) (hα1 : S.α < 1) (hτ : 0 < S.τReset)
    (hfeas : ∃ y ∈ P.boxSet, ∀ i, ⟪P.row i, y⟫_ℝ + S.r * ‖P.row i‖ ≤ P.b i) (i : Fin m) :
    Tendsto (fun k ↦
      max (⟪P.row i, linearSuperiorizationSeq P S x₀ k⟫_ℝ - P.b i) 0) atTop (𝓝 0) := by
  obtain ⟨y, hy_mem, hy⟩ := hfeas
  have hbox : BoxProjection.IsExtendedBox (fun j ↦ (P.l j : EReal)) (fun j ↦ (P.u j : EReal)) :=
    P.isExtendedBox_of_boxSet_nonempty ⟨y, hy_mem⟩
  rw [linearSuperiorizationSeq_eq_superiorizedBoxSweep]
  exact Optimization.tendsto_posPart_inner_sub_superiorizedBoxSweep hbox hr
    (stepSize_nonneg hη₀ hα) (summable_stepSize hη₀ hα hα1 hτ)
    (fun _ ↦ norm_negGradDir_le_one P.c)
    ⟨y, (mem_extendedBox_iff_boxSet P y).mpr hy_mem, hy⟩ i

/-- Asymptotic regularity `‖x (k + 1) - x k‖ → 0` when `0 ≤ S.r` and an `S.r`-interior point
exists in `P.boxSet`. -/
theorem tendsto_norm_sub_linearSuperiorizationSeq {m n : ℕ}
    (P : BoxLinearProgram m n) (S : SuperiorizationSchedule) (x₀ : EuclideanSpace ℝ (Fin n))
    (hr : 0 ≤ S.r) (hη₀ : 0 ≤ S.η₀) (hα : 0 ≤ S.α) (hα1 : S.α < 1) (hτ : 0 < S.τReset)
    (hfeas : ∃ y ∈ P.boxSet, ∀ i, ⟪P.row i, y⟫_ℝ + S.r * ‖P.row i‖ ≤ P.b i) :
    Tendsto (fun k ↦
      ‖linearSuperiorizationSeq P S x₀ (k + 1) - linearSuperiorizationSeq P S x₀ k‖)
      atTop (𝓝 0) := by
  obtain ⟨y, hy_mem, hy⟩ := hfeas
  have hbox : BoxProjection.IsExtendedBox (fun j ↦ (P.l j : EReal)) (fun j ↦ (P.u j : EReal)) :=
    P.isExtendedBox_of_boxSet_nonempty ⟨y, hy_mem⟩
  rw [linearSuperiorizationSeq_eq_superiorizedBoxSweep]
  exact Optimization.tendsto_norm_sub_superiorizedBoxSweep hbox hr
    (stepSize_nonneg hη₀ hα) (summable_stepSize hη₀ hα hα1 hτ)
    (fun _ ↦ norm_negGradDir_le_one P.c)
    ⟨y, (mem_extendedBox_iff_boxSet P y).mpr hy_mem, hy⟩

/-- Finite-time termination of half-space corrections when `0 < S.r`: there exists `K₀` such that
for all `k ≥ K₀`, `amsSweep P S.r (x k + stepSize S k • negGradDir P.c) =
x k + stepSize S k • negGradDir P.c`. -/
theorem eventually_amsSweep_eq_self {m n : ℕ}
    (P : BoxLinearProgram m n) (S : SuperiorizationSchedule) (x₀ : EuclideanSpace ℝ (Fin n))
    (hr : 0 < S.r) (hη₀ : 0 ≤ S.η₀) (hα : 0 ≤ S.α) (hα1 : S.α < 1) (hτ : 0 < S.τReset)
    (hfeas : ∃ y ∈ P.boxSet, ∀ i, ⟪P.row i, y⟫_ℝ + S.r * ‖P.row i‖ ≤ P.b i) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀,
      amsSweep P S.r (linearSuperiorizationSeq P S x₀ k + stepSize S k • negGradDir P.c) =
        linearSuperiorizationSeq P S x₀ k + stepSize S k • negGradDir P.c := by
  obtain ⟨y, hy_mem, hy⟩ := hfeas
  have hbox : BoxProjection.IsExtendedBox (fun j ↦ (P.l j : EReal)) (fun j ↦ (P.u j : EReal)) :=
    P.isExtendedBox_of_boxSet_nonempty ⟨y, hy_mem⟩
  simp_rw [amsSweep_def, linearSuperiorizationSeq_eq_superiorizedBoxSweep]
  exact Optimization.eventually_amsCyclicSweep_eq_self_box hbox hr
    (stepSize_nonneg hη₀ hα) (summable_stepSize hη₀ hα hα1 hτ)
    (fun _ ↦ norm_negGradDir_le_one P.c)
    ⟨y, (mem_extendedBox_iff_boxSet P y).mpr hy_mem, hy⟩

/-- Strong convergence of `linearSuperiorizationSeq P S x₀` to a feasible limit
`xStar ∈ P.feasibleSet` whenever `0 < S.r` and an `S.r`-interior point exists in `P.boxSet`. -/
theorem exists_tendsto_linearSuperiorizationSeq {m n : ℕ}
    (P : BoxLinearProgram m n) (S : SuperiorizationSchedule) (x₀ : EuclideanSpace ℝ (Fin n))
    (hr : 0 < S.r) (hη₀ : 0 ≤ S.η₀) (hα : 0 ≤ S.α) (hα1 : S.α < 1) (hτ : 0 < S.τReset)
    (hfeas : ∃ y ∈ P.boxSet, ∀ i, ⟪P.row i, y⟫_ℝ + S.r * ‖P.row i‖ ≤ P.b i) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      xStar ∈ P.feasibleSet ∧
      Tendsto (linearSuperiorizationSeq P S x₀) atTop (𝓝 xStar) := by
  obtain ⟨y, hy_mem, hy⟩ := hfeas
  have hbox : BoxProjection.IsExtendedBox (fun j ↦ (P.l j : EReal)) (fun j ↦ (P.u j : EReal)) :=
    P.isExtendedBox_of_boxSet_nonempty ⟨y, hy_mem⟩
  rw [linearSuperiorizationSeq_eq_superiorizedBoxSweep]
  obtain ⟨xStar, hxStar_box, hxStar_le, hlim⟩ :=
    Optimization.exists_tendsto_superiorizedBoxSweep hbox hr
      (stepSize_nonneg hη₀ hα) (summable_stepSize hη₀ hα hα1 hτ)
      (fun _ ↦ norm_negGradDir_le_one P.c)
      ⟨y, (mem_extendedBox_iff_boxSet P y).mpr hy_mem, hy⟩
  exact ⟨xStar, BoxLinearProgram.mem_feasibleSet_iff.mpr
    ⟨hxStar_le, (mem_extendedBox_iff_boxSet P xStar).mp hxStar_box⟩, hlim⟩

/-- Eventual `ε`-feasibility and absolute `ε`-step termination for all `ε > 0`. -/
theorem eventually_linearSuperiorizationSeq_step_stopping {m n : ℕ}
    (P : BoxLinearProgram m n) (S : SuperiorizationSchedule) (x₀ : EuclideanSpace ℝ (Fin n))
    (hr : 0 ≤ S.r) (hη₀ : 0 ≤ S.η₀) (hα : 0 ≤ S.α) (hα1 : S.α < 1) (hτ : 0 < S.τReset)
    (hfeas : ∃ y ∈ P.boxSet, ∀ i, ⟪P.row i, y⟫_ℝ + S.r * ‖P.row i‖ ≤ P.b i) :
    ∀ ε > 0, ∃ K ≥ 1, ∀ k ≥ K,
      (∀ i, ⟪P.row i, linearSuperiorizationSeq P S x₀ k⟫_ℝ - P.b i < ε) ∧
      ‖linearSuperiorizationSeq P S x₀ k - linearSuperiorizationSeq P S x₀ (k - 1)‖ < ε := by
  intro ε hε
  obtain ⟨y, hy_mem, hy⟩ := hfeas
  have hbox : BoxProjection.IsExtendedBox (fun j ↦ (P.l j : EReal)) (fun j ↦ (P.u j : EReal)) :=
    P.isExtendedBox_of_boxSet_nonempty ⟨y, hy_mem⟩
  rw [linearSuperiorizationSeq_eq_superiorizedBoxSweep,
    Optimization.superiorizedBoxSweep_eq_superiorizedProjectedSweep hbox]
  exact Optimization.eventually_feasible_and_norm_sub_prev_lt
    (BoxProjection.nonempty_extendedBox_iff.mpr hbox)
    (BoxProjection.isComplete_extendedBox _ _)
    (BoxProjection.convex_extendedBox _ _)
    hr (stepSize_nonneg hη₀ hα) (summable_stepSize hη₀ hα hα1 hτ)
    (fun _ ↦ norm_negGradDir_le_one P.c)
    ⟨y, (mem_extendedBox_iff_boxSet P y).mpr hy_mem, hy⟩ hε

/-- Finite-time satisfaction of the relative stopping criterion when `0 < S.ε` and the sequence
converges to a nonzero limit `xStar ≠ 0`. -/
theorem eventually_linearSuperiorizationSeq_rel_stopping {m n : ℕ}
    (P : BoxLinearProgram m n) (S : SuperiorizationSchedule) (x₀ : EuclideanSpace ℝ (Fin n))
    (hε : 0 < S.ε) (hr : 0 ≤ S.r) (hη₀ : 0 ≤ S.η₀) (hα : 0 ≤ S.α) (hα1 : S.α < 1)
    (hτ : 0 < S.τReset)
    (hfeas : ∃ y ∈ P.boxSet, ∀ i, ⟪P.row i, y⟫_ℝ + S.r * ‖P.row i‖ ≤ P.b i)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : Tendsto (linearSuperiorizationSeq P S x₀) atTop (𝓝 xStar))
    (hxStar_ne : xStar ≠ 0) :
    ∃ K ≥ 1, ∀ k ≥ K,
      (∀ i, ⟪P.row i, linearSuperiorizationSeq P S x₀ k⟫_ℝ - P.b i < S.ε) ∧
      ‖linearSuperiorizationSeq P S x₀ k - linearSuperiorizationSeq P S x₀ (k - 1)‖ /
        ‖linearSuperiorizationSeq P S x₀ (k - 1)‖ < S.ε := by
  set x := linearSuperiorizationSeq P S x₀
  have hnorm_pos : 0 < ‖xStar‖ := norm_pos_iff.mpr hxStar_ne
  have hhalf_pos : 0 < ‖xStar‖ / 2 := half_pos hnorm_pos
  have hnorm_lim : Tendsto (fun k ↦ ‖x k‖) atTop (𝓝 ‖xStar‖) := hxStar.norm
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    ((tendsto_order.mp hnorm_lim).1 (‖xStar‖ / 2) (half_lt_self hnorm_pos))
  set δ : ℝ := min S.ε (S.ε * (‖xStar‖ / 2))
  have hδ_pos : 0 < δ := lt_min hε (mul_pos hε hhalf_pos)
  obtain ⟨K₂, hK₂_one, hK₂⟩ :=
    eventually_linearSuperiorizationSeq_step_stopping P S x₀ hr hη₀ hα hα1 hτ hfeas δ hδ_pos
  refine ⟨max (K₁ + 1) K₂, le_trans hK₂_one (le_max_right _ _), fun k hk ↦ ?_⟩
  have hk2 : K₂ ≤ k := (le_max_right _ _).trans hk
  have hk1 : K₁ ≤ k - 1 := by
    have : K₁ + 1 ≤ k := (le_max_left _ _).trans hk
    omega
  obtain ⟨hfeas_k, hstep_k⟩ := hK₂ k hk2
  have hprev_gt : ‖xStar‖ / 2 < ‖x (k - 1)‖ := hK₁ (k - 1) hk1
  have hprev_pos : 0 < ‖x (k - 1)‖ := hhalf_pos.trans hprev_gt
  refine ⟨fun i ↦ (hfeas_k i).trans_le (min_le_left _ _), ?_⟩
  rw [div_lt_iff₀ hprev_pos]
  calc ‖x k - x (k - 1)‖ < δ := hstep_k
    _ ≤ S.ε * (‖xStar‖ / 2) := min_le_right _ _
    _ ≤ S.ε * ‖x (k - 1)‖ := mul_le_mul_of_nonneg_left hprev_gt.le hε.le

/-- Corollary: when `0 ∉ P.feasibleSet` and `0 < S.r`, every `S.r`-interior feasible box program
automatically converges to a nonzero feasible limit and satisfies the relative stopping criterion
in finite time. -/
theorem eventually_linearSuperiorizationSeq_rel_stopping_of_zero_notMem {m n : ℕ}
    (P : BoxLinearProgram m n) (S : SuperiorizationSchedule) (x₀ : EuclideanSpace ℝ (Fin n))
    (hε : 0 < S.ε) (hr : 0 < S.r) (hη₀ : 0 ≤ S.η₀) (hα : 0 ≤ S.α) (hα1 : S.α < 1)
    (hτ : 0 < S.τReset) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ P.feasibleSet)
    (hfeas : ∃ y ∈ P.boxSet, ∀ i, ⟪P.row i, y⟫_ℝ + S.r * ‖P.row i‖ ≤ P.b i) :
    ∃ K ≥ 1, ∀ k ≥ K,
      (∀ i, ⟪P.row i, linearSuperiorizationSeq P S x₀ k⟫_ℝ - P.b i < S.ε) ∧
      ‖linearSuperiorizationSeq P S x₀ k - linearSuperiorizationSeq P S x₀ (k - 1)‖ /
        ‖linearSuperiorizationSeq P S x₀ (k - 1)‖ < S.ε := by
  obtain ⟨xStar, hxStar_feas, hxStar_lim⟩ :=
    exists_tendsto_linearSuperiorizationSeq P S x₀ hr hη₀ hα hα1 hτ hfeas
  have hxStar_ne : xStar ≠ 0 := by
    rintro rfl
    exact hzero hxStar_feas
  exact eventually_linearSuperiorizationSeq_rel_stopping P S x₀ hε hr.le hη₀ hα hα1 hτ hfeas
    hxStar_lim hxStar_ne

end ConvergenceAndStopping

/-! ### 5. Non-Vacuous Two-Dimensional Benchmark Witness -/

section Witnesses

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm_fin2_eq_sqrt (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ = Real.sqrt (u 0 ^ 2 + u 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]

/-- Concrete non-vacuous `2 × 2` witness under `paperSchedule`, verifying box invariance,
convergence to a nonzero feasible limit, finite-time AMS sweep termination, finite-time relative
stopping termination, and `canonicalSuperiorizationSeq` distance bound. -/
theorem linearSuperiorization_fin_two_witness :
    ∃ (P : BoxLinearProgram 2 2) (x₀ : EuclideanSpace ℝ (Fin 2)),
      x₀ ∉ P.feasibleSet ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ P.feasibleSet ∧
      (∀ k ≥ 1, linearSuperiorizationSeq P paperSchedule x₀ k ∈ P.boxSet) ∧
      (∃ xStar ∈ P.feasibleSet, xStar ≠ 0 ∧
        Tendsto (linearSuperiorizationSeq P paperSchedule x₀) atTop (𝓝 xStar)) ∧
      (∃ K₀ : ℕ, ∀ k ≥ K₀,
        amsSweep P paperSchedule.r
          (linearSuperiorizationSeq P paperSchedule x₀ k +
            stepSize paperSchedule k • negGradDir P.c) =
          linearSuperiorizationSeq P paperSchedule x₀ k +
            stepSize paperSchedule k • negGradDir P.c) ∧
      (∃ K ≥ 1, ∀ k ≥ K,
        (∀ i, ⟪P.row i, linearSuperiorizationSeq P paperSchedule x₀ k⟫_ℝ - P.b i <
          paperSchedule.ε) ∧
        ‖linearSuperiorizationSeq P paperSchedule x₀ k -
          linearSuperiorizationSeq P paperSchedule x₀ (k - 1)‖ /
          ‖linearSuperiorizationSeq P paperSchedule x₀ (k - 1)‖ < paperSchedule.ε) ∧
      (∀ k, canonicalSuperiorizationSeq P.A P.c paperSchedule k ∈
          (canonicalLinearProgram P.A P.c).boxSet ∧
        ‖canonicalSuperiorizationSeq P.A P.c paperSchedule k - onesVec 2‖ ≤ 20000) := by
  let P : BoxLinearProgram 2 2 :=
    { A := !![1, 1; -1, 0]
      b := !₂[4, -1]
      c := !₂[1, 1]
      l := !₂[0, 0]
      u := !₂[5, 5] }
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[4, 2]
  obtain ⟨hε, hα, hη₀, hr, hτ⟩ := paperSchedule_params
  have hx₀_notMem : x₀ ∉ P.feasibleSet := by
    intro hx₀
    have h0 := (BoxLinearProgram.mem_feasibleSet_iff.mp hx₀).1 0
    rw [inner_fin2] at h0
    simp [P, x₀] at h0
    norm_num at h0
  have hzero_notMem : (0 : EuclideanSpace ℝ (Fin 2)) ∉ P.feasibleSet := by
    intro hz
    have h1 := (BoxLinearProgram.mem_feasibleSet_iff.mp hz).1 1
    rw [inner_fin2] at h1
    simp [P] at h1
    norm_num at h1
  have hlu : ∀ j, P.l j ≤ P.u j := by
    intro j; fin_cases j <;> simp [P]
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hnorm0 : ‖P.row 0‖ = Real.sqrt 2 := by
    rw [norm_fin2_eq_sqrt]; simp [P]; norm_num
  have hnorm1 : ‖P.row 1‖ = 1 := by
    rw [norm_fin2_eq_sqrt]; simp [P]
  have hfeas : ∃ y ∈ P.boxSet,
      ∀ i, ⟪P.row i, y⟫_ℝ + paperSchedule.r * ‖P.row i‖ ≤ P.b i := by
    refine ⟨!₂[2, 1], ?_, ?_⟩
    · rw [BoxLinearProgram.mem_boxSet_iff]
      intro j; fin_cases j <;> simp [P] ; norm_num
    · intro i; fin_cases i
      · simp only [Fin.zero_eta]
        have hin0 : ⟪P.row 0, (!₂[2, 1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 3 := by
          rw [inner_fin2]; simp [P]; norm_num
        rw [hin0, hnorm0, hr]
        have hb0 : P.b 0 = 4 := rfl
        rw [hb0]
        linarith
      · change ⟪P.row 1, (!₂[2, 1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ +
          paperSchedule.r * ‖P.row 1‖ ≤ P.b 1
        have hin1 : ⟪P.row 1, (!₂[2, 1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ = -2 := by
          rw [inner_fin2]; simp [P]
        rw [hin1, hnorm1, hr]
        have hb1 : P.b 1 = -1 := rfl
        rw [hb1]
        norm_num
  have hcan_row : ∀ i, paperSchedule.r * ‖(canonicalLinearProgram P.A P.c).row i‖ ≤ 1 := by
    intro i
    have hrow_eq : (canonicalLinearProgram P.A P.c).row i = P.row i := rfl
    rw [hrow_eq, hr]
    fin_cases i
    · simp only [Fin.zero_eta]; rw [hnorm0]; linarith
    · change 1 / 10 ^ 3 * ‖P.row 1‖ ≤ 1; rw [hnorm1]; norm_num
  obtain ⟨xStar, hxStar_feas, hxStar_lim⟩ :=
    exists_tendsto_linearSuperiorizationSeq P paperSchedule x₀
      (by linarith) (by linarith) (by linarith) (by linarith) (by omega) hfeas
  have hxStar_ne : xStar ≠ 0 := by
    rintro rfl
    exact hzero_notMem hxStar_feas
  exact ⟨P, x₀, hx₀_notMem, hzero_notMem,
    linearSuperiorizationSeq_mem_boxSet P paperSchedule x₀ hlu,
    ⟨xStar, hxStar_feas, hxStar_ne, hxStar_lim⟩,
    eventually_amsSweep_eq_self P paperSchedule x₀
      (by linarith) (by linarith) (by linarith) (by linarith) (by omega) hfeas,
    eventually_linearSuperiorizationSeq_rel_stopping_of_zero_notMem P paperSchedule x₀
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by omega)
      hzero_notMem hfeas,
    fun k ↦ ⟨canonicalSuperiorizationSeq_mem_boxSet P.A P.c paperSchedule k,
      (norm_canonicalSuperiorizationSeq_sub_le P.A P.c paperSchedule
        (by linarith) (by linarith) (by linarith) (by linarith) (by omega)
        hcan_row k).trans paperSchedule_tsum_stepSize_le⟩⟩

end Witnesses

end Papers.arxiv_2407_18709

end
