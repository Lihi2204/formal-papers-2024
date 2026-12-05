module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrei Beinarovich, Sergey Stepanov, Alexander Zaslavsky, "Optimization of Discrete Parameters
Using the Adaptive Gradient Method and Directed Evolution", arXiv:2401.06834 (v1, 2024-01-12),
https://arxiv.org/abs/2401.06834. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2401_06834.AdaptiveGradient
public import Papers.arxiv_2401_06834.HotStochasticSigmoid
public import Papers.arxiv_2401_06834.PenaltyLoss

/-!
# The 0–1 Knapsack Problem, Benchmark Evaluation Metrics, and CONGA Specialization

Lean 4 formalization (under standard Lean axioms) of the 0–1 Knapsack Problem (`0–1 KP`) on
`EuclideanSpace ℝ ι`, its exact penalized-loss and straight-through gradient specializations,
adaptive constraint contraction under CONGA, the benchmark accuracy and solve-time evaluation
metrics, optimality shortfall analysis, and a concrete four-item capacity-`20` benchmark witness
from Andrei Beinarovich, Sergey Stepanov, and Alexander Zaslavsky, *Optimization of Discrete
Parameters Using the Adaptive Gradient Method and Directed Evolution* (`arXiv:2401.06834v1`).

## Main declarations

- **General 0–1 Knapsack objective, capacity constraint, and Riesz gradients**:
  - `Papers.arxiv_2401_06834.knapsackObj`, `Papers.arxiv_2401_06834.knapsackConstr`,
    `Papers.arxiv_2401_06834.knapsackObj_eq_sum` ,
    `Papers.arxiv_2401_06834.knapsackConstr_eq_sum_sub` .
  - `Papers.arxiv_2401_06834.knapsackObj_zero`, `Papers.arxiv_2401_06834.knapsackConstr_zero`,
    `Papers.arxiv_2401_06834.knapsackObj_boolToEuclidean` ,
    `Papers.arxiv_2401_06834.knapsackConstr_boolToEuclidean` .
  - `Papers.arxiv_2401_06834.mem_allowedRegion_knapsackConstr_iff`,
    `Papers.arxiv_2401_06834.mem_forbiddenRegion_knapsackConstr_iff`,
    `Papers.arxiv_2401_06834.knapsackObj_nonneg_of_mem_binarySet`,
    `Papers.arxiv_2401_06834.knapsackObj_pos_of_mem_binarySet_of_ne_zero`.
  - `Papers.arxiv_2401_06834.hasGradientAt_knapsackObj` ,
    `Papers.arxiv_2401_06834.gradient_knapsackObj` ,
    `Papers.arxiv_2401_06834.hasGradientAt_knapsackConstr` ,
    `Papers.arxiv_2401_06834.gradient_knapsackConstr` .
- **Feasible binary packings, optimal value `knapsackOptVal`, penalty bridge, and CONGA bridge**:
  - `Papers.arxiv_2401_06834.knapsackFeasibleSet` ,
    `Papers.arxiv_2401_06834.finite_knapsackFeasibleSet` ,
    `Papers.arxiv_2401_06834.zero_mem_knapsackFeasibleSet` ,
    `Papers.arxiv_2401_06834.nonempty_knapsackFeasibleSet` ,
    `Papers.arxiv_2401_06834.exists_isMaxOn_knapsack`.
  - `Papers.arxiv_2401_06834.knapsackOptVal` ,
    `Papers.arxiv_2401_06834.knapsackObj_le_knapsackOptVal` ,
    `Papers.arxiv_2401_06834.exists_mem_knapsackFeasibleSet_eq_knapsackOptVal`,
    `Papers.arxiv_2401_06834.isMaxOn_knapsackFeasibleSet_iff_eq_knapsackOptVal`,
    `Papers.arxiv_2401_06834.knapsackOptVal_nonneg` ,
    `Papers.arxiv_2401_06834.knapsackOptVal_mono_capacity` .
  - `Papers.arxiv_2401_06834.exists_threshold_knapsack_penaltyLoss_iff`,
    `Papers.arxiv_2401_06834.hasGradientAt_knapsack_penaltyLoss`,
    `Papers.arxiv_2401_06834.hasGradientAt_knapsack_penaltyLoss_of_pos`,
    `Papers.arxiv_2401_06834.hasGradientAt_knapsack_penaltyLoss_straightThrough`,
    `Papers.arxiv_2401_06834.hasGradientAt_knapsack_penaltyLoss_of_pos_straightThrough`.
  - `Papers.arxiv_2401_06834.emaSeq_knapsackConstr_grad` ,
    `Papers.arxiv_2401_06834.emaSeq_gradient_knapsackConstr` ,
    `Papers.arxiv_2401_06834.knapsackConstr_congaStep_eq_of_nonneg`,
    `Papers.arxiv_2401_06834.knapsackConstr_congaStep_le`,
    `Papers.arxiv_2401_06834.knapsackConstr_congaStep_nonpos_of_one_le`,
    `Papers.arxiv_2401_06834.knapsackConstr_congaStep_iter_le`.
- **Benchmark evaluation metrics (`acc`, `time`) and shortfall analysis**:
  - `Papers.arxiv_2401_06834.benchmarkAccuracy`, `Papers.arxiv_2401_06834.meanSolveTime`,
    `Papers.arxiv_2401_06834.benchmarkAccuracy_nonneg` ,
    `Papers.arxiv_2401_06834.benchmarkAccuracy_le_one` ,
    `Papers.arxiv_2401_06834.benchmarkAccuracy_eq_one_iff` ,
    `Papers.arxiv_2401_06834.benchmarkAccuracy_eq_zero_iff` ,
    `Papers.arxiv_2401_06834.benchmarkAccuracy_mono_of_imp`,
    `Papers.arxiv_2401_06834.benchmarkAccuracy_mono_of_le_of_le_opt`,
    `Papers.arxiv_2401_06834.benchmarkAccuracy_le_sup'_agents`,
    `Papers.arxiv_2401_06834.meanSolveTime_nonneg` ,
    `Papers.arxiv_2401_06834.meanSolveTime_const` .
  - `Papers.arxiv_2401_06834.knapsackShortfall` ,
    `Papers.arxiv_2401_06834.knapsackShortfall_nonneg_of_mem_feasible` ,
    `Papers.arxiv_2401_06834.knapsackShortfall_eq_zero_iff_isMaxOn`,
    `Papers.arxiv_2401_06834.mem_forbiddenRegion_of_knapsackShortfall_neg`.
- **Concrete 4-item capacity-20 knapsack benchmark witness (`EuclideanSpace ℝ (Fin 4)`)**:
  - `Papers.arxiv_2401_06834.knapsackFin4Val`, `Papers.arxiv_2401_06834.knapsackFin4Weight`,
    `Papers.arxiv_2401_06834.knapsackFin4Opt`, `Papers.arxiv_2401_06834.knapsackFin4Over`.
  - `Papers.arxiv_2401_06834.knapsackFin4Val_pos` ,
    `Papers.arxiv_2401_06834.knapsackFin4Weight_pos` ,
    `Papers.arxiv_2401_06834.knapsackFin4Weight_ne_zero` ,
    `Papers.arxiv_2401_06834.knapsackFin4Opt_mem_feasible` ,
    `Papers.arxiv_2401_06834.knapsackOptVal_fin4` ,
    `Papers.arxiv_2401_06834.knapsackShortfall_knapsackFin4Opt` ,
    `Papers.arxiv_2401_06834.knapsackFin4Over_mem_forbiddenRegion`,
    `Papers.arxiv_2401_06834.knapsackFin4Over_congaStep_half_le`,
    `Papers.arxiv_2401_06834.knapsackFin4Over_congaStep_half_eq`,
    `Papers.arxiv_2401_06834.knapsackFin4Over_congaStep_one_nonpos`,
    `Papers.arxiv_2401_06834.knapsackFin4Over_congaStep_one_eq`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2401.06834v1`):
- Section 2 (`\label{relatedwork}`, lines 182–185) & Section 3 (`\label{method}`, Eq. (1)–(2),
  lines 212–223): 0–1 Knapsack objective and capacity residual
  `Papers.arxiv_2401_06834.knapsackObj` , `Papers.arxiv_2401_06834.knapsackConstr` , strict
  positivity on nonempty binary
  packings `Papers.arxiv_2401_06834.knapsackObj_pos_of_mem_binarySet_of_ne_zero`, feasible set
  `Papers.arxiv_2401_06834.knapsackFeasibleSet` , optimal value
  `Papers.arxiv_2401_06834.knapsackOptVal` , and exact penalty
  equivalence `Papers.arxiv_2401_06834.exists_threshold_knapsack_penaltyLoss_iff`.
- Section 3.1 & Appendix A (`\label{AppC}`, lines 254–271, 598–629): composite straight-through
  hot-sigmoid gradient of the knapsack penalized loss
  `Papers.arxiv_2401_06834.hasGradientAt_knapsack_penaltyLoss_straightThrough` and
  `Papers.arxiv_2401_06834.hasGradientAt_knapsack_penaltyLoss_of_pos_straightThrough`.
- Section 3.3, Algorithm 1, Section 4.3, Appendix B, & Table 2: stationary EMA weight-gradient
  smoothing
  `Papers.arxiv_2401_06834.emaSeq_knapsackConstr_grad`, exact one-step affine contraction
  `Papers.arxiv_2401_06834.knapsackConstr_congaStep_le` , single-step feasibility restoration for
  `μ ≥ 1`
  `Papers.arxiv_2401_06834.knapsackConstr_congaStep_nonpos_of_one_le` , and `K` -step geometric
  contraction
  `Papers.arxiv_2401_06834.knapsackConstr_congaStep_iter_le`.
- Section 4 (`\label{experiments}`, Section 4.1 Eq. (7) lines 430–438,
  Section 4.2 `\label{fig:Multi-acc}` and `\label{fig:Multi-time}`): dataset accuracy and mean
  solution time `Papers.arxiv_2401_06834.benchmarkAccuracy` ,
  `Papers.arxiv_2401_06834.meanSolveTime` , and multi-agent
  elitist accuracy dominance `Papers.arxiv_2401_06834.benchmarkAccuracy_le_sup'_agents`.
- Appendix C (`\label{AppResults}`, Tables `\label{table:result-ld-uc}`, lines
  765–981): optimality shortfall `Papers.arxiv_2401_06834.knapsackShortfall` , feasibility
  nonnegativity
  `Papers.arxiv_2401_06834.knapsackShortfall_nonneg_of_mem_feasible` , capacity-violation
  certification for
  negative-shortfall binary packings
  `Papers.arxiv_2401_06834.mem_forbiddenRegion_of_knapsackShortfall_neg` ,
  and the 4-item capacity-`20` optimal-value-`35` witness (`f3_1-d_kp_4_20`, lines 786–790)
  `Papers.arxiv_2401_06834.knapsackOptVal_fin4`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2401_06834

/-! ### 1. General 0–1 Knapsack Objective, Capacity Constraint, and Riesz Gradients -/

section KnapsackObjectiveAndConstraint

variable {ι : Type*} [Fintype ι]

/-- Linear value objective $\langle v, x \rangle_{\mathbb{R}} = \sum_i v_i x_i$ of a knapsack
instance with item value vector `v : EuclideanSpace ℝ ι`. -/
noncomputable def knapsackObj (v x : EuclideanSpace ℝ ι) : ℝ := ⟪v, x⟫_ℝ

theorem knapsackObj_def (v x : EuclideanSpace ℝ ι) : knapsackObj v x = ⟪v, x⟫_ℝ := rfl

/-- Affine capacity residual $\langle w, x \rangle_{\mathbb{R}} - W = \sum_i w_i x_i - W$ of a
knapsack instance with item weight vector `w : EuclideanSpace ℝ ι` and capacity budget `W : ℝ`,
feasible when `knapsackConstr w W x ≤ 0`. -/
noncomputable def knapsackConstr (w : EuclideanSpace ℝ ι) (W : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ⟪w, x⟫_ℝ - W

theorem knapsackConstr_def (w : EuclideanSpace ℝ ι) (W : ℝ) (x : EuclideanSpace ℝ ι) :
    knapsackConstr w W x = ⟪w, x⟫_ℝ - W := rfl

/-- Coordinate sum expansion of `knapsackObj v x`. -/
theorem knapsackObj_eq_sum (v x : EuclideanSpace ℝ ι) :
    knapsackObj v x = ∑ i, v.ofLp i * x.ofLp i := by
  rw [knapsackObj_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Coordinate sum expansion of `knapsackConstr w W x`. -/
theorem knapsackConstr_eq_sum_sub (w : EuclideanSpace ℝ ι) (W : ℝ) (x : EuclideanSpace ℝ ι) :
    knapsackConstr w W x = (∑ i, w.ofLp i * x.ofLp i) - W := by
  rw [knapsackConstr_def, ← knapsackObj_def, knapsackObj_eq_sum]

/-- Relationship `knapsackConstr w W x = knapsackObj w x - W`. -/
theorem knapsackConstr_eq_knapsackObj_sub (w : EuclideanSpace ℝ ι) (W : ℝ)
    (x : EuclideanSpace ℝ ι) :
    knapsackConstr w W x = knapsackObj w x - W :=
  rfl

@[simp, grind =]
theorem knapsackObj_zero (v : EuclideanSpace ℝ ι) :
    knapsackObj v 0 = 0 := by
  rw [knapsackObj_def, inner_zero_right]

@[simp, grind =]
theorem zero_knapsackObj (x : EuclideanSpace ℝ ι) :
    knapsackObj 0 x = 0 := by
  rw [knapsackObj_def, inner_zero_left]

/-- Additivity of `knapsackObj v` in the packing vector `x`. -/
theorem knapsackObj_add (v x y : EuclideanSpace ℝ ι) :
    knapsackObj v (x + y) = knapsackObj v x + knapsackObj v y := by
  rw [knapsackObj_def, knapsackObj_def, knapsackObj_def, inner_add_right]

/-- Compatibility of `knapsackObj v` with scalar multiplication. -/
theorem knapsackObj_smul (v : EuclideanSpace ℝ ι) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    knapsackObj v (c • x) = c * knapsackObj v x := by
  rw [knapsackObj_def, knapsackObj_def, inner_smul_right]

@[simp, grind =]
theorem knapsackConstr_zero (w : EuclideanSpace ℝ ι) (W : ℝ) :
    knapsackConstr w W 0 = -W := by
  rw [knapsackConstr_def, inner_zero_right, zero_sub]

/-- Value of a Boolean item selection `b : ι → Bool` embedded via `boolToEuclidean`. -/
@[simp, grind =]
theorem knapsackObj_boolToEuclidean (v : EuclideanSpace ℝ ι) (b : ι → Bool) :
    knapsackObj v (boolToEuclidean b) = ∑ i, if b i then v.ofLp i else 0 := by
  rw [knapsackObj_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [boolToEuclidean_ofLp]
  cases b i <;> simp

/-- Capacity residual of a Boolean item selection `b : ι → Bool` embedded via `boolToEuclidean`. -/
@[simp, grind =]
theorem knapsackConstr_boolToEuclidean (w : EuclideanSpace ℝ ι) (W : ℝ) (b : ι → Bool) :
    knapsackConstr w W (boolToEuclidean b) = (∑ i, if b i then w.ofLp i else 0) - W := by
  rw [knapsackConstr_eq_knapsackObj_sub, knapsackObj_boolToEuclidean]

/-- A vector `x` belongs to `allowedRegion (knapsackConstr w W)` if and only if its weighted sum
does not exceed the capacity `W`. -/
theorem mem_allowedRegion_knapsackConstr_iff {w : EuclideanSpace ℝ ι} {W : ℝ}
    {x : EuclideanSpace ℝ ι} :
    x ∈ allowedRegion (knapsackConstr w W) ↔ ∑ i, w.ofLp i * x.ofLp i ≤ W := by
  rw [mem_allowedRegion_iff, knapsackConstr_eq_sum_sub, sub_nonpos]

/-- A vector `x` belongs to `forbiddenRegion (knapsackConstr w W)` if and only if its weighted sum
strictly exceeds the capacity `W`. -/
theorem mem_forbiddenRegion_knapsackConstr_iff {w : EuclideanSpace ℝ ι} {W : ℝ}
    {x : EuclideanSpace ℝ ι} :
    x ∈ forbiddenRegion (knapsackConstr w W) ↔ W < ∑ i, w.ofLp i * x.ofLp i := by
  rw [mem_forbiddenRegion_iff, knapsackConstr_eq_sum_sub, sub_pos]

/-- When all item values `v.ofLp i` are nonnegative, `knapsackObj v x` is nonnegative on every
binary vector `x ∈ binarySet ι`. -/
theorem knapsackObj_nonneg_of_mem_binarySet {v x : EuclideanSpace ℝ ι}
    (hv : ∀ i, 0 ≤ v.ofLp i) (hx : x ∈ binarySet ι) :
    0 ≤ knapsackObj v x := by
  rw [knapsackObj_eq_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rcases mem_binarySet_iff_forall.mp hx i with h0 | h1
  · simp [h0]
  · simp [h1, hv i]

/-- When every item value `v.ofLp i` is strictly positive, every nonzero binary packing
`x ∈ binarySet ι` achieves strictly positive total value `0 < knapsackObj v x`. -/
theorem knapsackObj_pos_of_mem_binarySet_of_ne_zero {v x : EuclideanSpace ℝ ι}
    (hv : ∀ i, 0 < v.ofLp i) (hx : x ∈ binarySet ι) (hne : x ≠ 0) :
    0 < knapsackObj v x := by
  have hex : ∃ i₀ : ι, x.ofLp i₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hne
    ext i
    exact hzero i
  obtain ⟨i₀, hi₀⟩ := hex
  have hi₀_one : x.ofLp i₀ = 1 := by
    rcases mem_binarySet_iff_forall.mp hx i₀ with h0 | h1
    · exact False.elim (hi₀ h0)
    · exact h1
  rw [knapsackObj_eq_sum]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · rcases mem_binarySet_iff_forall.mp hx i with h0 | h1
    · simp [h0]
    · simp [h1, (hv i).le]
  · simp [hi₀_one, hv i₀]

/-- Exact Euclidean Riesz gradient of the linear knapsack objective `knapsackObj v` at `x`. -/
theorem hasGradientAt_knapsackObj (v x : EuclideanSpace ℝ ι) :
    HasGradientAt (knapsackObj v) v x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) v).hasFDerivAt

@[simp, grind =]
theorem gradient_knapsackObj (v x : EuclideanSpace ℝ ι) :
    gradient (knapsackObj v) x = v :=
  (hasGradientAt_knapsackObj v x).gradient

/-- Differentiability of `knapsackObj v` on `EuclideanSpace ℝ ι`. -/
theorem differentiable_knapsackObj (v : EuclideanSpace ℝ ι) :
    Differentiable ℝ (knapsackObj v) :=
  fun x ↦ (hasGradientAt_knapsackObj v x).differentiableAt

/-- Exact Euclidean Riesz gradient of the affine capacity residual `knapsackConstr w W` at `x`. -/
theorem hasGradientAt_knapsackConstr (w : EuclideanSpace ℝ ι) (W : ℝ)
    (x : EuclideanSpace ℝ ι) :
    HasGradientAt (knapsackConstr w W) w x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (hasGradientAt_knapsackObj w x).hasFDerivAt.sub_const W

@[simp, grind =]
theorem gradient_knapsackConstr (w : EuclideanSpace ℝ ι) (W : ℝ) (x : EuclideanSpace ℝ ι) :
    gradient (knapsackConstr w W) x = w :=
  (hasGradientAt_knapsackConstr w W x).gradient

/-- Differentiability of `knapsackConstr w W` on `EuclideanSpace ℝ ι`. -/
theorem differentiable_knapsackConstr (w : EuclideanSpace ℝ ι) (W : ℝ) :
    Differentiable ℝ (knapsackConstr w W) :=
  fun x ↦ (hasGradientAt_knapsackConstr w W x).differentiableAt

end KnapsackObjectiveAndConstraint

/-! ### 2. Feasible Packings, Optimal Value, Exact Penalty Bridge, and CONGA Contraction Bridge -/

section KnapsackOptimalityAndBridges

variable {ι : Type*} [Fintype ι]

/-- Feasible binary packing set `binarySet ι ∩ allowedRegion (knapsackConstr w W)` of a 0–1
knapsack instance with weight vector `w` and capacity `W`. -/
noncomputable def knapsackFeasibleSet (w : EuclideanSpace ℝ ι) (W : ℝ) :
    Set (EuclideanSpace ℝ ι) :=
  binarySet ι ∩ allowedRegion (knapsackConstr w W)

theorem knapsackFeasibleSet_def (w : EuclideanSpace ℝ ι) (W : ℝ) :
    knapsackFeasibleSet w W = binarySet ι ∩ allowedRegion (knapsackConstr w W) :=
  rfl

/-- Characterization of membership in `knapsackFeasibleSet w W` by binarity and nonpositive
capacity residual. -/
theorem mem_knapsackFeasibleSet_iff {w : EuclideanSpace ℝ ι} {W : ℝ}
    {x : EuclideanSpace ℝ ι} :
    x ∈ knapsackFeasibleSet w W ↔ x ∈ binarySet ι ∧ knapsackConstr w W x ≤ 0 := by
  rw [knapsackFeasibleSet_def, mem_inter_iff, mem_allowedRegion_iff]

/-- Characterization of membership in `knapsackFeasibleSet w W` via the explicit coordinate weight
sum `∑ i, w.ofLp i * x.ofLp i ≤ W`. -/
theorem mem_knapsackFeasibleSet_iff_sum {w : EuclideanSpace ℝ ι} {W : ℝ}
    {x : EuclideanSpace ℝ ι} :
    x ∈ knapsackFeasibleSet w W ↔ x ∈ binarySet ι ∧ ∑ i, w.ofLp i * x.ofLp i ≤ W := by
  rw [knapsackFeasibleSet_def, mem_inter_iff, mem_allowedRegion_knapsackConstr_iff]

/-- Monotonicity of `knapsackFeasibleSet w W` with respect to capacity `W`. -/
theorem knapsackFeasibleSet_mono_capacity {w : EuclideanSpace ℝ ι} {W₁ W₂ : ℝ} (hW : W₁ ≤ W₂) :
    knapsackFeasibleSet w W₁ ⊆ knapsackFeasibleSet w W₂ := by
  intro x hx
  rw [mem_knapsackFeasibleSet_iff_sum] at hx ⊢
  exact ⟨hx.1, hx.2.trans hW⟩

/-- The feasible binary packing set `knapsackFeasibleSet w W` is finite. -/
theorem finite_knapsackFeasibleSet (w : EuclideanSpace ℝ ι) (W : ℝ) :
    (knapsackFeasibleSet w W).Finite :=
  finite_binarySet.inter_of_left (allowedRegion (knapsackConstr w W))

/-- For any nonnegative capacity `0 ≤ W`, the empty packing `0` belongs to
`knapsackFeasibleSet w W`. -/
theorem zero_mem_knapsackFeasibleSet {w : EuclideanSpace ℝ ι} {W : ℝ} (hW : 0 ≤ W) :
    (0 : EuclideanSpace ℝ ι) ∈ knapsackFeasibleSet w W := by
  rw [mem_knapsackFeasibleSet_iff, knapsackConstr_zero]
  exact ⟨mem_binarySet_iff_forall.mpr fun _ ↦ Or.inl rfl, neg_nonpos.mpr hW⟩

/-- For any nonnegative capacity `0 ≤ W`, `knapsackFeasibleSet w W` is nonempty. -/
theorem nonempty_knapsackFeasibleSet {w : EuclideanSpace ℝ ι} {W : ℝ} (hW : 0 ≤ W) :
    (knapsackFeasibleSet w W).Nonempty :=
  ⟨0, zero_mem_knapsackFeasibleSet hW⟩

/-- Existence of a global optimal binary packing maximizing `knapsackObj v` over
`knapsackFeasibleSet w W` whenever `0 ≤ W`. -/
theorem exists_isMaxOn_knapsack (v : EuclideanSpace ℝ ι) {w : EuclideanSpace ℝ ι} {W : ℝ}
    (hW : 0 ≤ W) :
    ∃ xStar ∈ knapsackFeasibleSet w W,
      IsMaxOn (knapsackObj v) (knapsackFeasibleSet w W) xStar :=
  Set.exists_max_image (knapsackFeasibleSet w W) (knapsackObj v)
    (finite_knapsackFeasibleSet w W) (nonempty_knapsackFeasibleSet hW)

/-- Optimal 0–1 knapsack objective value `sSup (knapsackObj v '' knapsackFeasibleSet w W)`. -/
noncomputable def knapsackOptVal (v w : EuclideanSpace ℝ ι) (W : ℝ) : ℝ :=
  sSup (knapsackObj v '' knapsackFeasibleSet w W)

theorem knapsackOptVal_def (v w : EuclideanSpace ℝ ι) (W : ℝ) :
    knapsackOptVal v w W = sSup (knapsackObj v '' knapsackFeasibleSet w W) :=
  rfl

private lemma bddAbove_image_knapsackFeasibleSet (v w : EuclideanSpace ℝ ι) (W : ℝ) :
    BddAbove (knapsackObj v '' knapsackFeasibleSet w W) :=
  ((finite_knapsackFeasibleSet w W).image (knapsackObj v)).bddAbove

/-- Every feasible binary packing `x ∈ knapsackFeasibleSet w W` has objective value at most
`knapsackOptVal v w W`. -/
theorem knapsackObj_le_knapsackOptVal {v w : EuclideanSpace ℝ ι} {W : ℝ}
    {x : EuclideanSpace ℝ ι} (hx : x ∈ knapsackFeasibleSet w W) :
    knapsackObj v x ≤ knapsackOptVal v w W :=
  le_csSup (bddAbove_image_knapsackFeasibleSet v w W) (mem_image_of_mem (knapsackObj v) hx)

/-- For a feasible binary packing `x ∈ knapsackFeasibleSet w W`, `IsMaxOn` over
`knapsackFeasibleSet w W` is equivalent to attaining `knapsackOptVal v w W`. -/
theorem isMaxOn_knapsackFeasibleSet_iff_eq_knapsackOptVal {v w : EuclideanSpace ℝ ι} {W : ℝ}
    {x : EuclideanSpace ℝ ι} (hx : x ∈ knapsackFeasibleSet w W) :
    IsMaxOn (knapsackObj v) (knapsackFeasibleSet w W) x ↔
      knapsackObj v x = knapsackOptVal v w W := by
  constructor
  · intro hmax
    refine le_antisymm (knapsackObj_le_knapsackOptVal hx) ?_
    rw [knapsackOptVal_def]
    refine csSup_le ⟨knapsackObj v x, mem_image_of_mem (knapsackObj v) hx⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hmax hy
  · intro heq y hy
    rw [heq]
    exact knapsackObj_le_knapsackOptVal hy

/-- For `0 ≤ W`, there exists a feasible binary packing `xStar ∈ knapsackFeasibleSet w W` whose
value equals `knapsackOptVal v w W`. -/
theorem exists_mem_knapsackFeasibleSet_eq_knapsackOptVal (v : EuclideanSpace ℝ ι)
    {w : EuclideanSpace ℝ ι} {W : ℝ} (hW : 0 ≤ W) :
    ∃ xStar ∈ knapsackFeasibleSet w W, knapsackObj v xStar = knapsackOptVal v w W := by
  obtain ⟨xStar, hxStar, hmax⟩ := exists_isMaxOn_knapsack v hW
  exact ⟨xStar, hxStar, (isMaxOn_knapsackFeasibleSet_iff_eq_knapsackOptVal hxStar).mp hmax⟩

/-- For `0 ≤ W`, the optimal 0–1 knapsack value `knapsackOptVal v w W` is nonnegative because the
empty packing `0` is feasible with value `0`. -/
theorem knapsackOptVal_nonneg (v : EuclideanSpace ℝ ι) {w : EuclideanSpace ℝ ι} {W : ℝ}
    (hW : 0 ≤ W) :
    0 ≤ knapsackOptVal v w W := by
  simpa only [knapsackObj_zero] using
    knapsackObj_le_knapsackOptVal (v := v) (zero_mem_knapsackFeasibleSet hW)

/-- Monotonicity of the optimal knapsack value `knapsackOptVal v w W` in the capacity budget when
`0 ≤ W₁ ≤ W₂`. -/
theorem knapsackOptVal_mono_capacity (v w : EuclideanSpace ℝ ι) {W₁ W₂ : ℝ}
    (hW₁ : 0 ≤ W₁) (hW : W₁ ≤ W₂) :
    knapsackOptVal v w W₁ ≤ knapsackOptVal v w W₂ := by
  rw [knapsackOptVal_def, knapsackOptVal_def]
  exact csSup_le_csSup (bddAbove_image_knapsackFeasibleSet v w W₂)
    ((nonempty_knapsackFeasibleSet hW₁).image (knapsackObj v))
    (image_mono (knapsackFeasibleSet_mono_capacity hW))

/-- Exact finite-domain penalty equivalence for the 0–1 Knapsack Problem: for `0 ≤ W` and `0 < ν`,
there exists a threshold `γ₀ ≥ 0` such that for every `γ > γ₀`, global minimizers of
`penaltyLoss (knapsackObj v) (knapsackConstr w W) γ ν` over `binarySet ι` coincide with feasible
binary packings attaining `knapsackOptVal v w W`. -/
theorem exists_threshold_knapsack_penaltyLoss_iff (v : EuclideanSpace ℝ ι)
    {w : EuclideanSpace ℝ ι} {W ν : ℝ} (hW : 0 ≤ W) (hν : 0 < ν) :
    ∃ γ₀ ≥ 0, ∀ γ > γ₀, ∀ x : EuclideanSpace ℝ ι,
      (x ∈ binarySet ι ∧
        IsMinOn (penaltyLoss (knapsackObj v) (knapsackConstr w W) γ ν) (binarySet ι) x) ↔
        (x ∈ knapsackFeasibleSet w W ∧ knapsackObj v x = knapsackOptVal v w W) := by
  obtain ⟨γ₀, hγ₀, hiff⟩ :=
    exists_threshold_binarySet_penaltyLoss_iff (v := knapsackObj v) (w := knapsackConstr w W)
      (nonempty_knapsackFeasibleSet hW) hν
  refine ⟨γ₀, hγ₀, fun γ hγ x ↦ ?_⟩
  rw [hiff γ hγ x, ← knapsackFeasibleSet_def]
  exact and_congr_right fun hx ↦ isMaxOn_knapsackFeasibleSet_iff_eq_knapsackOptVal hx

/-- Everywhere Euclidean gradient of the penalized 0–1 knapsack loss when `1 < ν` (including on
the exact capacity boundary `knapsackConstr w W x = 0`). -/
theorem hasGradientAt_knapsack_penaltyLoss (v w : EuclideanSpace ℝ ι) (W γ : ℝ) {ν : ℝ}
    (x : EuclideanSpace ℝ ι) (hν : 1 < ν) :
    HasGradientAt (penaltyLoss (knapsackObj v) (knapsackConstr w W) γ ν)
      (-v + (γ * (max 0 (knapsackConstr w W x)) ^ (ν - 1)) • w) x :=
  hasGradientAt_penaltyLoss hν (hasGradientAt_knapsackObj v x)
    (hasGradientAt_knapsackConstr w W x)

@[simp, grind =]
theorem gradient_knapsack_penaltyLoss (v w : EuclideanSpace ℝ ι) (W γ : ℝ) {ν : ℝ}
    (x : EuclideanSpace ℝ ι) (hν : 1 < ν) :
    gradient (penaltyLoss (knapsackObj v) (knapsackConstr w W) γ ν) x =
      -v + (γ * (max 0 (knapsackConstr w W x)) ^ (ν - 1)) • w :=
  (hasGradientAt_knapsack_penaltyLoss v w W γ x hν).gradient

/-- Euclidean gradient of the penalized 0–1 knapsack loss on the open over-capacity region
`0 < knapsackConstr w W x` for every positive exponent `0 < ν` (including `ν = 1`). -/
theorem hasGradientAt_knapsack_penaltyLoss_of_pos (v w : EuclideanSpace ℝ ι) (W γ : ℝ)
    {ν : ℝ} {x : EuclideanSpace ℝ ι} (hν : 0 < ν) (hw : 0 < knapsackConstr w W x) :
    HasGradientAt (penaltyLoss (knapsackObj v) (knapsackConstr w W) γ ν)
      (-v + (γ * (knapsackConstr w W x) ^ (ν - 1)) • w) x :=
  hasGradientAt_penaltyLoss_of_pos hν hw (hasGradientAt_knapsackObj v x)
    (hasGradientAt_knapsackConstr w W x)

theorem gradient_knapsack_penaltyLoss_of_pos (v w : EuclideanSpace ℝ ι) (W γ : ℝ)
    {ν : ℝ} {x : EuclideanSpace ℝ ι} (hν : 0 < ν) (hw : 0 < knapsackConstr w W x) :
    gradient (penaltyLoss (knapsackObj v) (knapsackConstr w W) γ ν) x =
      -v + (γ * (knapsackConstr w W x) ^ (ν - 1)) • w :=
  (hasGradientAt_knapsack_penaltyLoss_of_pos v w W γ hν hw).gradient

/-- Straight-through hot-sigmoid composite gradient of the penalized 0–1 knapsack loss at logit
vector `t₀` when `1 < ν`. -/
theorem hasGradientAt_knapsack_penaltyLoss_straightThrough (v w : EuclideanSpace ℝ ι)
    (W γ τ : ℝ) {ν : ℝ} (t₀ : EuclideanSpace ℝ ι) (hν : 1 < ν) :
    HasGradientAt
      (fun t : EuclideanSpace ℝ ι ↦
        penaltyLoss (knapsackObj v) (knapsackConstr w W) γ ν
          (WithLp.toLp 2 (fun i ↦ straightThroughSigmoid τ (t₀.ofLp i) (t.ofLp i))))
      (WithLp.toLp 2 (fun i ↦
        (-v.ofLp i +
          γ * (max 0 (knapsackConstr w W
            (WithLp.toLp 2 (fun j ↦ heaviside (t₀.ofLp j))))) ^ (ν - 1) * w.ofLp i) *
          deriv (hotSigmoid τ) (t₀.ofLp i)))
      t₀ := by
  exact hasGradientAt_comp_straightThroughSigmoid τ
    (hasGradientAt_knapsack_penaltyLoss v w W γ
      (WithLp.toLp 2 (fun j ↦ heaviside (t₀.ofLp j))) hν)

/-- Straight-through hot-sigmoid composite gradient of the penalized 0–1 knapsack loss at logit
vector `t₀` for any `0 < ν` (including `ν = 1`) when the decoded binary packing
`i ↦ heaviside (t₀.ofLp i)` strictly violates the capacity constraint. -/
theorem hasGradientAt_knapsack_penaltyLoss_of_pos_straightThrough (v w : EuclideanSpace ℝ ι)
    (W γ τ : ℝ) {ν : ℝ} {t₀ : EuclideanSpace ℝ ι} (hν : 0 < ν)
    (hw : 0 < knapsackConstr w W (WithLp.toLp 2 (fun j ↦ heaviside (t₀.ofLp j)))) :
    HasGradientAt
      (fun t : EuclideanSpace ℝ ι ↦
        penaltyLoss (knapsackObj v) (knapsackConstr w W) γ ν
          (WithLp.toLp 2 (fun i ↦ straightThroughSigmoid τ (t₀.ofLp i) (t.ofLp i))))
      (WithLp.toLp 2 (fun i ↦
        (-v.ofLp i +
          γ * (knapsackConstr w W
            (WithLp.toLp 2 (fun j ↦ heaviside (t₀.ofLp j)))) ^ (ν - 1) * w.ofLp i) *
          deriv (hotSigmoid τ) (t₀.ofLp i)))
      t₀ := by
  exact hasGradientAt_comp_straightThroughSigmoid τ
    (hasGradientAt_knapsack_penaltyLoss_of_pos v w W γ hν hw)

end KnapsackOptimalityAndBridges

/-- Because `knapsackConstr w W` is affine with constant gradient `w`, EMA smoothing initialized at
`w` leaves the smoothed weight-gradient vector identically equal to `w` at every step `K`. -/
@[simp, grind =]
theorem emaSeq_knapsackConstr_grad {ι : Type*} (βw : ℝ) (w : EuclideanSpace ℝ ι) (K : ℕ) :
    emaSeq βw w (fun _ ↦ w) K = w := by
  have h := emaSeq_const_sub βw w w K
  rw [sub_self, smul_zero] at h
  exact sub_eq_zero.mp h

section KnapsackCongaBridge

variable {ι : Type*} [Fintype ι]

/-- Along any iterate sequence `x : ℕ → EuclideanSpace ℝ ι`, the EMA sequence driven by
`k ↦ gradient (knapsackConstr w W) (x k)` starting from `w` stays identically equal to `w`. -/
theorem emaSeq_gradient_knapsackConstr (βw : ℝ) (w : EuclideanSpace ℝ ι) (W : ℝ)
    (x : ℕ → EuclideanSpace ℝ ι) (K : ℕ) :
    emaSeq βw w (fun k ↦ gradient (knapsackConstr w W) (x k)) K = w := by
  simp only [gradient_knapsackConstr, emaSeq_knapsackConstr_grad]

/-- Exact one-step CONGA contraction identity in the active penalty regime: whenever `w ≠ 0`,
`0 < lr`, `0 < knapsackConstr w W x`, and `0 ≤ ⟪V, w⟫_ℝ + μ * knapsackConstr w W x / lr`, one
`congaStep` reduces the affine knapsack residual to `(1 - μ) * knapsackConstr w W x` with exact
equality. -/
theorem knapsackConstr_congaStep_eq_of_nonneg (V : EuclideanSpace ℝ ι)
    {w : EuclideanSpace ℝ ι} {W : ℝ} {x : EuclideanSpace ℝ ι} (ν μ : ℝ) {lr : ℝ}
    (hw : w ≠ 0) (hlr : 0 < lr) (hpos : 0 < knapsackConstr w W x)
    (hnum : 0 ≤ ⟪V, w⟫_ℝ + μ * knapsackConstr w W x / lr) :
    knapsackConstr w W (congaStep V w x (knapsackConstr w W x) ν μ lr) =
      (1 - μ) * knapsackConstr w W x := by
  have hinner := inner_congaStep_sub_eq (x := x) (ν := ν) hpos hlr hw hnum
  rw [real_inner_comm, inner_sub_right] at hinner
  simp only [knapsackConstr_def] at hinner ⊢
  linarith

/-- Exact one-step CONGA contraction for the affine 0–1 knapsack capacity residual: whenever
`w ≠ 0`, `0 < lr`, and `0 < knapsackConstr w W x`, one `congaStep` with any smoothed objective
gradient `V` reduces the capacity violation to at most `(1 - μ) * knapsackConstr w W x`. -/
theorem knapsackConstr_congaStep_le (V : EuclideanSpace ℝ ι) {w : EuclideanSpace ℝ ι}
    {W : ℝ} {x : EuclideanSpace ℝ ι} (ν μ : ℝ) {lr : ℝ}
    (hw : w ≠ 0) (hlr : 0 < lr) (hpos : 0 < knapsackConstr w W x) :
    knapsackConstr w W (congaStep V w x (knapsackConstr w W x) ν μ lr) ≤
      (1 - μ) * knapsackConstr w W x := by
  rw [knapsackConstr_def] at hpos ⊢
  exact affine_violation_congaStep_le hw hlr hpos

/-- Single-step capacity restoration in the `1 ≤ μ` regime: whenever `w ≠ 0`, `0 < lr`,
`0 < knapsackConstr w W x`, and `1 ≤ μ`, a single `congaStep` returns the iterate to the feasible
half-space `knapsackConstr w W (...) ≤ 0`. -/
theorem knapsackConstr_congaStep_nonpos_of_one_le (V : EuclideanSpace ℝ ι)
    {w : EuclideanSpace ℝ ι} {W : ℝ} {x : EuclideanSpace ℝ ι} (ν : ℝ) {μ lr : ℝ}
    (hw : w ≠ 0) (hlr : 0 < lr) (hpos : 0 < knapsackConstr w W x) (hμ : 1 ≤ μ) :
    knapsackConstr w W (congaStep V w x (knapsackConstr w W x) ν μ lr) ≤ 0 := by
  rw [knapsackConstr_def] at hpos ⊢
  exact affine_violation_congaStep_nonpos_of_one_le hw hlr hpos hμ

/-- Membership form of single-step capacity restoration for `1 ≤ μ`: one `congaStep` lands inside
`allowedRegion (knapsackConstr w W)`. -/
theorem congaStep_mem_allowedRegion_knapsackConstr_of_one_le (V : EuclideanSpace ℝ ι)
    {w : EuclideanSpace ℝ ι} {W : ℝ} {x : EuclideanSpace ℝ ι} (ν : ℝ) {μ lr : ℝ}
    (hw : w ≠ 0) (hlr : 0 < lr) (hpos : 0 < knapsackConstr w W x) (hμ : 1 ≤ μ) :
    congaStep V w x (knapsackConstr w W x) ν μ lr ∈ allowedRegion (knapsackConstr w W) :=
  mem_allowedRegion_iff.mpr (knapsackConstr_congaStep_nonpos_of_one_le V ν hw hlr hpos hμ)

/-- Iterated `K`-step geometric contraction of the knapsack capacity violation along a CONGA
trajectory remaining in the over-capacity half-space for its first `K` steps when `μ ≤ 1`. -/
theorem knapsackConstr_congaStep_iter_le {V x : ℕ → EuclideanSpace ℝ ι}
    {w : EuclideanSpace ℝ ι} {W ν μ lr : ℝ} {K : ℕ}
    (hw : w ≠ 0) (hlr : 0 < lr) (hμ : μ ≤ 1)
    (hstep : ∀ k, x (k + 1) = congaStep (V k) w (x k) (knapsackConstr w W (x k)) ν μ lr)
    (hpos : ∀ j < K, 0 < knapsackConstr w W (x j)) :
    knapsackConstr w W (x K) ≤ (1 - μ) ^ K * knapsackConstr w W (x 0) := by
  simp only [knapsackConstr_def] at hstep hpos ⊢
  exact affine_violation_congaStep_iter_le hw hlr hμ hstep hpos

end KnapsackCongaBridge

/-! ### 3. Benchmark Evaluation Metrics (`acc`, `time`) and Shortfall Analysis -/

section BenchmarkMetrics

variable {τ : Type*} [Fintype τ]

/-- Fraction of benchmark tasks `i : τ` on which the obtained objective value `v i` matches the
optimal value `vOpt i`: `(∑ i, if vOpt i = v i then 1 else 0) / Fintype.card τ`. -/
noncomputable def benchmarkAccuracy (vOpt v : τ → ℝ) : ℝ :=
  (∑ i : τ, @ite ℝ (vOpt i = v i) (Classical.propDecidable _) 1 0) / (Fintype.card τ : ℝ)

theorem benchmarkAccuracy_def (vOpt v : τ → ℝ) :
    benchmarkAccuracy vOpt v =
      (∑ i : τ, @ite ℝ (vOpt i = v i) (Classical.propDecidable _) 1 0) /
        (Fintype.card τ : ℝ) :=
  rfl

/-- Mean per-task solve time `(∑ i, t i) / Fintype.card τ` across a finite benchmark suite `τ`. -/
noncomputable def meanSolveTime (t : τ → ℝ) : ℝ :=
  (∑ i : τ, t i) / (Fintype.card τ : ℝ)

theorem meanSolveTime_def (t : τ → ℝ) :
    meanSolveTime t = (∑ i : τ, t i) / (Fintype.card τ : ℝ) :=
  rfl

/-- Benchmark accuracy is always nonnegative. -/
theorem benchmarkAccuracy_nonneg (vOpt v : τ → ℝ) :
    0 ≤ benchmarkAccuracy vOpt v := by
  rw [benchmarkAccuracy_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Nat.cast_nonneg _)
  split_ifs <;> norm_num

/-- Benchmark accuracy never exceeds `1`. -/
theorem benchmarkAccuracy_le_one (vOpt v : τ → ℝ) :
    benchmarkAccuracy vOpt v ≤ 1 := by
  rw [benchmarkAccuracy_def]
  rcases Nat.eq_zero_or_pos (Fintype.card τ) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    calc
      (∑ i : τ, @ite ℝ (vOpt i = v i) (Classical.propDecidable _) 1 0)
          ≤ ∑ _i : τ, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            split_ifs <;> norm_num
      _ = (Fintype.card τ : ℝ) := by simp

/-- On a nonempty finite benchmark suite, `benchmarkAccuracy vOpt v = 1` holds if and only if
`v i = vOpt i` on every task `i : τ`. -/
theorem benchmarkAccuracy_eq_one_iff [Nonempty τ] {vOpt v : τ → ℝ} :
    benchmarkAccuracy vOpt v = 1 ↔ ∀ i, v i = vOpt i := by
  have hcard : (0 : ℝ) < (Fintype.card τ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [benchmarkAccuracy_def, div_eq_iff hcard.ne', one_mul]
  have hcard_sum : (Fintype.card τ : ℝ) = ∑ _i : τ, (1 : ℝ) := by simp
  rw [hcard_sum]
  constructor
  · intro hsum i
    by_contra hne
    have hlt :
        (∑ j : τ, @ite ℝ (vOpt j = v j) (Classical.propDecidable _) 1 0) <
          ∑ _j : τ, (1 : ℝ) := by
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · split_ifs <;> norm_num
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h.symm)]
        norm_num
    exact hlt.ne hsum
  · intro hall
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hall i).symm)]

@[simp, grind =]
theorem benchmarkAccuracy_self [Nonempty τ] (vOpt : τ → ℝ) :
    benchmarkAccuracy vOpt vOpt = 1 :=
  benchmarkAccuracy_eq_one_iff.mpr fun _ ↦ rfl

/-- On a nonempty finite benchmark suite, `benchmarkAccuracy vOpt v = 0` holds if and only if
`v i ≠ vOpt i` on every task `i : τ`. -/
theorem benchmarkAccuracy_eq_zero_iff [Nonempty τ] {vOpt v : τ → ℝ} :
    benchmarkAccuracy vOpt v = 0 ↔ ∀ i, v i ≠ vOpt i := by
  have hcard : (Fintype.card τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [benchmarkAccuracy_def, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by split_ifs <;> norm_num]
  constructor
  · intro hzero i heq
    have hi := hzero i (Finset.mem_univ i)
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h heq.symm)] at hi
    exact one_ne_zero hi
  · intro hne i _
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne i h.symm)

/-- Monotonicity of `benchmarkAccuracy` under pointwise preservation of exact optimality. -/
theorem benchmarkAccuracy_mono_of_imp {vOpt v₁ v₂ : τ → ℝ}
    (himp : ∀ i, v₁ i = vOpt i → v₂ i = vOpt i) :
    benchmarkAccuracy vOpt v₁ ≤ benchmarkAccuracy vOpt v₂ := by
  rw [benchmarkAccuracy_def, benchmarkAccuracy_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact False.elim (h₂ (himp i h₁.symm).symm)
  · norm_num
  · exact le_rfl

/-- Pointwise improvement among valid packings (`v₁ i ≤ v₂ i ≤ vOpt i`) never decreases
`benchmarkAccuracy`. -/
theorem benchmarkAccuracy_mono_of_le_of_le_opt {vOpt v₁ v₂ : τ → ℝ}
    (h₁₂ : ∀ i, v₁ i ≤ v₂ i) (h₂ : ∀ i, v₂ i ≤ vOpt i) :
    benchmarkAccuracy vOpt v₁ ≤ benchmarkAccuracy vOpt v₂ :=
  benchmarkAccuracy_mono_of_imp fun i h₁ ↦ le_antisymm (h₂ i) (h₁ ▸ h₁₂ i)

/-- Multi-agent elitist accuracy dominance: if every agent `a` in a nonempty finite population `α`
returns a valid objective value `vAgent a i ≤ vOpt i` on every task `i : τ`, then selecting the
maximum objective value across the population achieves benchmark accuracy at least that of any
individual agent `a₀`. -/
theorem benchmarkAccuracy_le_sup'_agents {α : Type*} [Fintype α] [Nonempty α]
    {vOpt : τ → ℝ} {vAgent : α → τ → ℝ} (a₀ : α) (hvalid : ∀ a i, vAgent a i ≤ vOpt i) :
    benchmarkAccuracy vOpt (vAgent a₀) ≤
      benchmarkAccuracy vOpt
        (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun a ↦ vAgent a i)) := by
  refine benchmarkAccuracy_mono_of_le_of_le_opt (fun i ↦ ?_) (fun i ↦ ?_)
  · exact Finset.le_sup' (fun a ↦ vAgent a i) (Finset.mem_univ a₀)
  · exact Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ hvalid a i

/-- If every per-task solve time is nonnegative, `meanSolveTime t` is nonnegative. -/
theorem meanSolveTime_nonneg {t : τ → ℝ} (ht : ∀ i, 0 ≤ t i) :
    0 ≤ meanSolveTime t := by
  rw [meanSolveTime_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ ht i) (Nat.cast_nonneg _)

/-- Pointwise monotonicity of `meanSolveTime`. -/
theorem meanSolveTime_mono {t₁ t₂ : τ → ℝ} (h : ∀ i, t₁ i ≤ t₂ i) :
    meanSolveTime t₁ ≤ meanSolveTime t₂ := by
  rw [meanSolveTime_def, meanSolveTime_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ h i) (Nat.cast_nonneg _)

/-- On a nonempty finite benchmark suite, the mean of a constant solve time `c` equals `c`. -/
@[simp]
theorem meanSolveTime_const [Nonempty τ] (c : ℝ) :
    meanSolveTime (fun _ : τ ↦ c) = c := by
  have hcard : (Fintype.card τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [meanSolveTime_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ c hcard]

end BenchmarkMetrics

section Shortfall

/-- Optimality shortfall `vOpt - v` between an instance's optimal knapsack value `vOpt` and an
algorithm's reported value `v`. -/
def knapsackShortfall (vOpt v : ℝ) : ℝ := vOpt - v

theorem knapsackShortfall_def (vOpt v : ℝ) : knapsackShortfall vOpt v = vOpt - v := rfl

@[simp, grind =]
theorem knapsackShortfall_self (v : ℝ) :
    knapsackShortfall v v = 0 :=
  sub_self v

theorem knapsackShortfall_eq_zero_iff {vOpt v : ℝ} :
    knapsackShortfall vOpt v = 0 ↔ v = vOpt := by
  rw [knapsackShortfall_def, sub_eq_zero, eq_comm]

theorem knapsackShortfall_nonneg_iff {vOpt v : ℝ} :
    0 ≤ knapsackShortfall vOpt v ↔ v ≤ vOpt := by
  rw [knapsackShortfall_def, sub_nonneg]

theorem knapsackShortfall_neg_iff {vOpt v : ℝ} :
    knapsackShortfall vOpt v < 0 ↔ vOpt < v := by
  rw [knapsackShortfall_def, sub_neg]

/-- On a nonempty finite benchmark suite, `benchmarkAccuracy vOpt v = 1` holds if and only if the
shortfall `knapsackShortfall (vOpt i) (v i)` vanishes on every task `i`. -/
theorem benchmarkAccuracy_eq_one_iff_forall_knapsackShortfall_eq_zero
    {τ : Type*} [Fintype τ] [Nonempty τ] {vOpt v : τ → ℝ} :
    benchmarkAccuracy vOpt v = 1 ↔ ∀ i, knapsackShortfall (vOpt i) (v i) = 0 := by
  simp only [benchmarkAccuracy_eq_one_iff, knapsackShortfall_eq_zero_iff]

section KnapsackShortfallFeasibility

variable {ι : Type*} [Fintype ι]

/-- Every feasible binary packing `x ∈ knapsackFeasibleSet w W` has nonnegative shortfall relative
to `knapsackOptVal v w W`. -/
theorem knapsackShortfall_nonneg_of_mem_feasible {v w : EuclideanSpace ℝ ι} {W : ℝ}
    {x : EuclideanSpace ℝ ι} (hx : x ∈ knapsackFeasibleSet w W) :
    0 ≤ knapsackShortfall (knapsackOptVal v w W) (knapsackObj v x) :=
  knapsackShortfall_nonneg_iff.mpr (knapsackObj_le_knapsackOptVal hx)

/-- For a feasible binary packing `x ∈ knapsackFeasibleSet w W`, zero shortfall relative to
`knapsackOptVal v w W` is equivalent to global optimality on `knapsackFeasibleSet w W`. -/
theorem knapsackShortfall_eq_zero_iff_isMaxOn {v w : EuclideanSpace ℝ ι} {W : ℝ}
    {x : EuclideanSpace ℝ ι} (hx : x ∈ knapsackFeasibleSet w W) :
    knapsackShortfall (knapsackOptVal v w W) (knapsackObj v x) = 0 ↔
      IsMaxOn (knapsackObj v) (knapsackFeasibleSet w W) x := by
  rw [knapsackShortfall_eq_zero_iff, isMaxOn_knapsackFeasibleSet_iff_eq_knapsackOptVal hx]

/-- Any binary vector `x ∈ binarySet ι` whose shortfall relative to `knapsackOptVal v w W`
(`0 ≤ W`) is strictly negative must lie in `forbiddenRegion (knapsackConstr w W)`, strictly
violating the knapsack capacity constraint. -/
theorem mem_forbiddenRegion_of_knapsackShortfall_neg {v w : EuclideanSpace ℝ ι} {W : ℝ}
    {x : EuclideanSpace ℝ ι} (hW : 0 ≤ W) (hx : x ∈ binarySet ι)
    (hneg : knapsackShortfall (knapsackOptVal v w W) (knapsackObj v x) < 0) :
    x ∈ forbiddenRegion (knapsackConstr w W) := by
  obtain ⟨xStar, hxStar, hmax⟩ := exists_isMaxOn_knapsack v hW
  have hopt : knapsackObj v xStar = knapsackOptVal v w W :=
    (isMaxOn_knapsackFeasibleSet_iff_eq_knapsackOptVal hxStar).mp hmax
  by_contra hnot
  have hall : x ∈ allowedRegion (knapsackConstr w W) := by
    rwa [← compl_forbiddenRegion_eq_allowedRegion]
  have hle : knapsackObj v x ≤ knapsackOptVal v w W :=
    hopt ▸ hmax ⟨hx, hall⟩
  have hgt : knapsackOptVal v w W < knapsackObj v x :=
    knapsackShortfall_neg_iff.mp hneg
  exact not_lt_of_ge hle hgt

end KnapsackShortfallFeasibility

end Shortfall

/-! ### 4. Concrete 4-Item Capacity-20 0–1 Knapsack Benchmark Witness -/

section Fin4BenchmarkWitness

/-- Item value vector `(9, 11, 16, 19)` in `EuclideanSpace ℝ (Fin 4)` for the 4-item capacity-`20`
knapsack benchmark instance. -/
noncomputable def knapsackFin4Val : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![9, 11, 16, 19]

theorem knapsackFin4Val_def : knapsackFin4Val = WithLp.toLp 2 ![9, 11, 16, 19] := rfl

/-- Item weight vector `(6, 7, 8, 12)` in `EuclideanSpace ℝ (Fin 4)` for the 4-item capacity-`20`
knapsack benchmark instance. -/
noncomputable def knapsackFin4Weight : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![6, 7, 8, 12]

theorem knapsackFin4Weight_def : knapsackFin4Weight = WithLp.toLp 2 ![6, 7, 8, 12] := rfl

/-- Optimal feasible binary packing `(0, 0, 1, 1)` selecting the third and fourth items (total
weight `8 + 12 = 20`, total value `16 + 19 = 35`). -/
def knapsackFin4Opt : EuclideanSpace ℝ (Fin 4) := boolToEuclidean ![false, false, true, true]

theorem knapsackFin4Opt_def :
    knapsackFin4Opt = boolToEuclidean ![false, false, true, true] := rfl

/-- Over-capacity binary packing `(1, 1, 1, 0)` selecting the first three items (total weight
`6 + 7 + 8 = 21 > 20`, total value `9 + 11 + 16 = 36`, shortfall `-1`). -/
def knapsackFin4Over : EuclideanSpace ℝ (Fin 4) := boolToEuclidean ![true, true, true, false]

theorem knapsackFin4Over_def :
    knapsackFin4Over = boolToEuclidean ![true, true, true, false] := rfl

/-- Every item value of `knapsackFin4Val` is strictly positive. -/
theorem knapsackFin4Val_pos (i : Fin 4) : 0 < knapsackFin4Val.ofLp i := by
  fin_cases i <;> simp [knapsackFin4Val_def]

/-- Every item weight of `knapsackFin4Weight` is strictly positive. -/
theorem knapsackFin4Weight_pos (i : Fin 4) : 0 < knapsackFin4Weight.ofLp i := by
  fin_cases i <;> simp [knapsackFin4Weight_def]

/-- The weight vector `knapsackFin4Weight` is nonzero. -/
theorem knapsackFin4Weight_ne_zero : knapsackFin4Weight ≠ 0 := by
  intro h0
  have h := knapsackFin4Weight_pos 0
  rw [h0] at h
  exact lt_irrefl 0 h

/-- Capacity residual of `knapsackFin4Opt` at budget `20` equals `0` (exact capacity saturation). -/
@[simp, grind =]
theorem knapsackConstr_knapsackFin4Opt :
    knapsackConstr knapsackFin4Weight 20 knapsackFin4Opt = 0 := by
  rw [knapsackFin4Opt_def, knapsackConstr_boolToEuclidean, Fin.sum_univ_four,
    knapsackFin4Weight_def]
  norm_num

/-- Objective value of `knapsackFin4Opt` equals `35`. -/
@[simp, grind =]
theorem knapsackObj_knapsackFin4Opt :
    knapsackObj knapsackFin4Val knapsackFin4Opt = 35 := by
  rw [knapsackFin4Opt_def, knapsackObj_boolToEuclidean, Fin.sum_univ_four, knapsackFin4Val_def]
  norm_num

/-- `knapsackFin4Opt` belongs to `knapsackFeasibleSet knapsackFin4Weight 20`. -/
theorem knapsackFin4Opt_mem_feasible :
    knapsackFin4Opt ∈ knapsackFeasibleSet knapsackFin4Weight 20 := by
  rw [mem_knapsackFeasibleSet_iff, knapsackConstr_knapsackFin4Opt]
  exact ⟨knapsackFin4Opt_def ▸ boolToEuclidean_mem_binarySet _, le_rfl⟩

/-- `knapsackFin4Opt` is a global maximizer of `knapsackObj knapsackFin4Val` over
`knapsackFeasibleSet knapsackFin4Weight 20`. -/
theorem isMaxOn_knapsackFin4Opt :
    IsMaxOn (knapsackObj knapsackFin4Val) (knapsackFeasibleSet knapsackFin4Weight 20)
      knapsackFin4Opt := by
  rw [isMaxOn_iff]
  intro y hy
  rw [knapsackObj_knapsackFin4Opt]
  obtain ⟨hy_bin, hy_sum⟩ := mem_knapsackFeasibleSet_iff_sum.mp hy
  have hy_coord := mem_binarySet_iff_forall.mp hy_bin
  rw [Fin.sum_univ_four, knapsackFin4Weight_def] at hy_sum
  rw [knapsackObj_eq_sum, Fin.sum_univ_four, knapsackFin4Val_def]
  dsimp at hy_sum ⊢
  rcases hy_coord 0 with h0 | h0 <;>
    rcases hy_coord 1 with h1 | h1 <;>
    rcases hy_coord 2 with h2 | h2 <;>
    rcases hy_coord 3 with h3 | h3 <;>
    rw [h0, h1, h2, h3] at hy_sum ⊢ <;>
    linarith

/-- The optimal 0–1 knapsack value of `(knapsackFin4Val, knapsackFin4Weight)` at capacity `20`
equals `35`. -/
@[simp, grind =]
theorem knapsackOptVal_fin4 :
    knapsackOptVal knapsackFin4Val knapsackFin4Weight 20 = 35 := by
  rw [← knapsackObj_knapsackFin4Opt]
  exact ((isMaxOn_knapsackFeasibleSet_iff_eq_knapsackOptVal knapsackFin4Opt_mem_feasible).mp
    isMaxOn_knapsackFin4Opt).symm

/-- `knapsackFin4Opt` achieves zero shortfall relative to the optimal value `35`. -/
@[grind =]
theorem knapsackShortfall_knapsackFin4Opt :
    knapsackShortfall (knapsackOptVal knapsackFin4Val knapsackFin4Weight 20)
      (knapsackObj knapsackFin4Val knapsackFin4Opt) = 0 := by
  rw [knapsackOptVal_fin4, knapsackObj_knapsackFin4Opt, knapsackShortfall_self]

/-- `knapsackFin4Over` belongs to the binary hypercube `binarySet (Fin 4)`. -/
theorem knapsackFin4Over_mem_binarySet :
    knapsackFin4Over ∈ binarySet (Fin 4) :=
  knapsackFin4Over_def ▸ boolToEuclidean_mem_binarySet _

/-- Objective value of the overpacked vector `knapsackFin4Over` equals `36`. -/
@[simp, grind =]
theorem knapsackObj_knapsackFin4Over :
    knapsackObj knapsackFin4Val knapsackFin4Over = 36 := by
  rw [knapsackFin4Over_def, knapsackObj_boolToEuclidean, Fin.sum_univ_four, knapsackFin4Val_def]
  norm_num

/-- Capacity residual of `knapsackFin4Over` at budget `20` equals `1 > 0`. -/
@[simp, grind =]
theorem knapsackConstr_knapsackFin4Over :
    knapsackConstr knapsackFin4Weight 20 knapsackFin4Over = 1 := by
  rw [knapsackFin4Over_def, knapsackConstr_boolToEuclidean, Fin.sum_univ_four,
    knapsackFin4Weight_def]
  norm_num

/-- `knapsackFin4Over` has negative shortfall `-1` relative to the optimal value `35`. -/
@[grind =]
theorem knapsackShortfall_knapsackFin4Over :
    knapsackShortfall (knapsackOptVal knapsackFin4Val knapsackFin4Weight 20)
      (knapsackObj knapsackFin4Val knapsackFin4Over) = -1 := by
  rw [knapsackOptVal_fin4, knapsackObj_knapsackFin4Over, knapsackShortfall_def]
  norm_num

/-- Certified capacity violation of `knapsackFin4Over`: because its binary shortfall is `-1 < 0`,
`knapsackFin4Over` lies in `forbiddenRegion (knapsackConstr knapsackFin4Weight 20)`. -/
theorem knapsackFin4Over_mem_forbiddenRegion :
    knapsackFin4Over ∈ forbiddenRegion (knapsackConstr knapsackFin4Weight 20) :=
  mem_forbiddenRegion_of_knapsackShortfall_neg (v := knapsackFin4Val) (by norm_num)
    knapsackFin4Over_mem_binarySet (by rw [knapsackShortfall_knapsackFin4Over]; norm_num)

/-- Starting from the overpacked vector `knapsackFin4Over` (`knapsackConstr = 1 > 0`) with step
size `lr = 1 / 10`, exponent `ν = 1`, and contraction factor `μ = 1 / 2`, a single `congaStep`
reduces `knapsackConstr knapsackFin4Weight 20` to at most `1 / 2` for any smoothed objective
gradient `V`. -/
theorem knapsackFin4Over_congaStep_half_le (V : EuclideanSpace ℝ (Fin 4)) :
    knapsackConstr knapsackFin4Weight 20
      (congaStep V knapsackFin4Weight knapsackFin4Over
        (knapsackConstr knapsackFin4Weight 20 knapsackFin4Over) 1 (1 / 2) (1 / 10)) ≤ 1 / 2 := by
  have hpos : 0 < knapsackConstr knapsackFin4Weight 20 knapsackFin4Over := by
    rw [knapsackConstr_knapsackFin4Over]; norm_num
  have hle := knapsackConstr_congaStep_le V 1 (1 / 2) knapsackFin4Weight_ne_zero
    (by norm_num : (0 : ℝ) < 1 / 10) hpos
  rw [knapsackConstr_knapsackFin4Over] at hle ⊢
  linarith

private lemma inner_knapsackFin4Val_knapsackFin4Weight :
    ⟪knapsackFin4Val, knapsackFin4Weight⟫_ℝ = 487 := by
  rw [← knapsackObj_def, knapsackObj_eq_sum, Fin.sum_univ_four, knapsackFin4Val_def,
    knapsackFin4Weight_def]
  norm_num

/-- With exact objective gradient `V = knapsackFin4Val`, one `congaStep` from `knapsackFin4Over`
at `lr = 1 / 10`, `ν = 1`, and `μ = 1 / 2` lies in the active penalty regime and achieves exact
residual `1 / 2`. -/
theorem knapsackFin4Over_congaStep_half_eq :
    knapsackConstr knapsackFin4Weight 20
      (congaStep knapsackFin4Val knapsackFin4Weight knapsackFin4Over
        (knapsackConstr knapsackFin4Weight 20 knapsackFin4Over) 1 (1 / 2) (1 / 10)) = 1 / 2 := by
  have hpos : 0 < knapsackConstr knapsackFin4Weight 20 knapsackFin4Over := by
    rw [knapsackConstr_knapsackFin4Over]; norm_num
  have hnum : 0 ≤ ⟪knapsackFin4Val, knapsackFin4Weight⟫_ℝ +
      (1 / 2 : ℝ) * knapsackConstr knapsackFin4Weight 20 knapsackFin4Over / (1 / 10 : ℝ) := by
    rw [inner_knapsackFin4Val_knapsackFin4Weight, knapsackConstr_knapsackFin4Over]; norm_num
  rw [knapsackConstr_congaStep_eq_of_nonneg knapsackFin4Val 1 (1 / 2) knapsackFin4Weight_ne_zero
    (by norm_num) hpos hnum, knapsackConstr_knapsackFin4Over]
  norm_num

/-- Starting from `knapsackFin4Over` with `lr = 1 / 10`, `ν = 1`, and `μ = 1`, a single `congaStep`
restores capacity feasibility (`knapsackConstr knapsackFin4Weight 20 (...) ≤ 0`) for any smoothed
objective gradient `V`. -/
theorem knapsackFin4Over_congaStep_one_nonpos (V : EuclideanSpace ℝ (Fin 4)) :
    knapsackConstr knapsackFin4Weight 20
      (congaStep V knapsackFin4Weight knapsackFin4Over
        (knapsackConstr knapsackFin4Weight 20 knapsackFin4Over) 1 1 (1 / 10)) ≤ 0 := by
  have hpos : 0 < knapsackConstr knapsackFin4Weight 20 knapsackFin4Over := by
    rw [knapsackConstr_knapsackFin4Over]; norm_num
  exact knapsackConstr_congaStep_nonpos_of_one_le V 1 knapsackFin4Weight_ne_zero
    (by norm_num : (0 : ℝ) < 1 / 10) hpos le_rfl

/-- With exact objective gradient `V = knapsackFin4Val`, one `congaStep` from `knapsackFin4Over`
at `lr = 1 / 10`, `ν = 1`, and `μ = 1` lands exactly on the capacity hyperplane
`knapsackConstr knapsackFin4Weight 20 (...) = 0`. -/
theorem knapsackFin4Over_congaStep_one_eq :
    knapsackConstr knapsackFin4Weight 20
      (congaStep knapsackFin4Val knapsackFin4Weight knapsackFin4Over
        (knapsackConstr knapsackFin4Weight 20 knapsackFin4Over) 1 1 (1 / 10)) = 0 := by
  have hpos : 0 < knapsackConstr knapsackFin4Weight 20 knapsackFin4Over := by
    rw [knapsackConstr_knapsackFin4Over]; norm_num
  have hnum : 0 ≤ ⟪knapsackFin4Val, knapsackFin4Weight⟫_ℝ +
      (1 : ℝ) * knapsackConstr knapsackFin4Weight 20 knapsackFin4Over / (1 / 10 : ℝ) := by
    rw [inner_knapsackFin4Val_knapsackFin4Weight, knapsackConstr_knapsackFin4Over]; norm_num
  rw [knapsackConstr_congaStep_eq_of_nonneg knapsackFin4Val 1 1 knapsackFin4Weight_ne_zero
    (by norm_num) hpos hnum, knapsackConstr_knapsackFin4Over]
  norm_num

end Fin4BenchmarkWitness

end Papers.arxiv_2401_06834
