module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kerstin Schneider, Helene Krieg,
   Dimitri Nowak, and Karl-Heinz Küfer, "An Adaptive Three-Stage Algorithm For Solving
   Adjustable Min-Max-Regret Problems", arXiv:2411.19174 (v1),
   https://arxiv.org/abs/2411.19174.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19174.Convergence

/-!
# Drinking Water Pump Operation Problem and Concrete Benchmarks

Formalization of the Section 4 drinking water supply pump scheduling problem (equation (74))
with information-basis affine linear decision rules (equation (75))
and the three numerical benchmark parameter configurations from Tables 1, 2, and 4 of Kerstin
Schneider, Helene Krieg, Dimitri Nowak, and Karl-Heinz Küfer, *An Adaptive Three-Stage Algorithm
For Solving Adjustable Min-Max-Regret Problems* (`arXiv:2411.19174v1`), together with end-to-end
instantiations of the Section 2–3 existence, continuity, worst-case trade-off, execution-trace
existence, and adaptive three-stage convergence theorems on the concrete water-pump benchmarks.

## Mathematical content

- **Water supply pump operation model (`WaterPumpInstance`)**:
  - `P` pumps over `T` time periods, tank cross-section `A > 0`, initial water level `h₀`, tank
    bounds `[hMin, hMax]`, terminal lower bound `hMinT`, pump capacities `Q(p)`, electricity
    weights `e(t)`, quadratic pump cost coefficients `(c₂(p), c₁(p), c₀(p))`, demand intervals
    `[uMin(t), uMax(t)]`, information lag `κ`, and decision-rule entry bound `N`.
  - Exact affine tank-level dynamics
    `tankLevel(t) = h₀ + (1 / A) * ∑_{s ≤ t} (∑_p x(p, s) - u(s))`
    and embedding `toProblem` into `AdjustableMinMaxRegretProblem (P * T) T (T + T + 1)` with
    compact convex box domain `X = {x | ∀ p t, 0 ≤ x(p, t) ≤ Q(p)}`, convex quadratic objective
    `f`, linear tank-level constraint matrix `A`, and affine right-hand side `b(u)`.
- **Convexity and compactness of the objective and causal parameter sets**:
  - Proof that `pumpObjective` is continuous and convex on `ℝ^{P * T}` when `e(t) ≥ 0` and
    `c₂(p) ≥ 0` for all `p, t`, and that `flowBox` and `AffineDecisionRule.toVec '' causalXPi` are
    compact and convex (`isCompact_flowBox`, `convex_flowBox`, `isCompact_causalXPi`,
    `convex_toVec_causalXPi`).
  - Verification of the decision-parameter dimension counts (`24` base variables vs `156`
    affine decision rule parameters for `table1Instance` with `P = 2, T = 12, κ = 1`, matching
    equation (75) via `P * T + P * ∑_{t=1}^T (t - κ)_+`).
- **Concrete Section 4 benchmark instances and intended-domain instantiations**:
  - `table1Instance` (`P = 2, T = 12, κ = 1, N = 500, A = 2200`).
  - `table2Instance` (`P = 2, T = 3, κ = 1, N = 10000, A = 1400`, with dimensions
    `n_x = 6, n_u = 3, m = 7`) and nominal scenario `u^{nom} = (900, 1700, 1500)`.
  - `table4Instance` (`P = 1, T = 7, κ = 2, N = 10000, A = 1400`, with dimensions
    `n_x = 7, n_u = 7, m = 15`) and nominal scenario
    `u^{nom} = (900, 1200, 1500, 1200, 850, 1000, 900)`.
  - Concrete non-degenerate causal policy witnesses for `table2Instance` and `table4Instance`,
    existence of both global min-max-regret optimal and adjustable robust optimal policies together
    with their worst-case cost vs max-regret trade-off, unconditional existence of infinite
    finite-discretization three-stage traces starting from the nominal scenarios, global
    cluster-point convergence and finite `ε`-termination with `globalOptimalRegret` approximation,
    and arithmetic verification of the Table 3 and Table 5 relative comparison percentages.

## Main declarations

- `Papers.arxiv_2411_19174.WaterPumpInstance`
- `Papers.arxiv_2411_19174.WaterPumpInstance.toProblem`
- `Papers.arxiv_2411_19174.WaterPumpInstance.convexOn_pumpObjective`
- `Papers.arxiv_2411_19174.WaterPumpInstance.convex_toVec_causalXPi`
- `Papers.arxiv_2411_19174.WaterPumpInstance.infoBasisParamCount`
- `Papers.arxiv_2411_19174.WaterPumpInstance.worstCaseCost_and_maxRegret_comparison`
- `Papers.arxiv_2411_19174.table1Instance`
- `Papers.arxiv_2411_19174.table1_infoBasisParamCount`
- `Papers.arxiv_2411_19174.table2Instance`
- `Papers.arxiv_2411_19174.table2_feasibleSet_nonempty`
- `Papers.arxiv_2411_19174.table2_exists_isGlobalOptimal`
- `Papers.arxiv_2411_19174.table2_exists_isAdjustableRobustOptimal`
- `Papers.arxiv_2411_19174.table2_exists_isThreeStageTrace`
- `Papers.arxiv_2411_19174.table2_threeStage_convergence`
- `Papers.arxiv_2411_19174.table4Instance`
- `Papers.arxiv_2411_19174.table4_feasibleSet_nonempty`
- `Papers.arxiv_2411_19174.table4_exists_isGlobalOptimal`
- `Papers.arxiv_2411_19174.table4_exists_isAdjustableRobustOptimal`
- `Papers.arxiv_2411_19174.table4_exists_isThreeStageTrace`
- `Papers.arxiv_2411_19174.table4_threeStage_convergence`

## Source correspondence

- `main.tex` Section 4:
  - Water pump operation problem (equation (74), line 675) and
    information-basis affine linear decision rule (equation (75), line 688): `WaterPumpInstance`,
    `WaterPumpInstance.toProblem`, `WaterPumpInstance.convexOn_pumpObjective`,
    `WaterPumpInstance.isCompact_causalXPi`, `WaterPumpInstance.convex_toVec_causalXPi`,
    `WaterPumpInstance.lowerLevelFeasible_toProblem_iff`,
    `WaterPumpInstance.continuousOn_optimalValue_toProblem`,
    `WaterPumpInstance.worstCaseCost_and_maxRegret_comparison`.
  - Section 4.1 (`\label{section:performance_algo_depending_on_initial_discretization}`,
    `P = 2, T = 12, κ = 1`, `24` vs `156` parameters, Table 1
    `\label{tab:parameter_settings_example_4_1}`): `table1Instance`,
    `table1_base_param_count`, `table1_infoBasisParamCount`.
  - Section 4.2 Example 1 (`\label{section:comparison_adjustable_minmaxregret}`, Table 2
    `\label{tab:parameter_settings_example_4_2}`, Table 3
    `\label{tab:cost_comparison_adjsutable_minmaxregret}`): `table2Instance`,
    `table2NominalScenario`, `table2WitnessRule`, `table2_feasibleSet_nonempty`,
    `table2_lowerLevelFeasible_nonempty`, `table2_exists_isGlobalOptimal`,
    `table2_exists_isAdjustableRobustOptimal`, `table2_exists_isThreeStageTrace`,
    `table2_threeStage_convergence`, `table3_relative_comparison`,
    `table3_nominal_percentage_discrepancy`.
  - Section 4.2 Example 2 (`\label{section:comparison_adjustable_minmaxregret}`, Table 4
    `\label{tab:parameter_settings_example_4_2_2}`, Table 5
    `\label{tab:cost_comparison_adjustable_minmaxregret_2}`): `table4Instance`,
    `table4NominalScenario`, `table4WitnessRule`, `table4_feasibleSet_nonempty`,
    `table4_lowerLevelFeasible_nonempty`, `table4_exists_isGlobalOptimal`,
    `table4_exists_isAdjustableRobustOptimal`, `table4_exists_isThreeStageTrace`,
    `table4_threeStage_convergence`, `table5_relative_comparison`.

## Formalization Notes

- In Section 4.2 Table 3 (`\label{tab:cost_comparison_adjsutable_minmaxregret}`, line 829 of
  `main.tex`), the nominal-cost excess of adjustable robustness (`433.1376`) over min-max-regret
  robustness (`430.8811`) is printed as `+ 5.2369 %`, whereas
  `(433.1376 - 430.8811) / 430.8811 * 100 ≈ + 0.52369 %` (decimal-place shift by `10×`; see
  `table3_nominal_percentage_discrepancy` and `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2411_19174

open Set Finset
open scoped BigOperators Matrix

/-! ### 1. Drinking Water Pump Scheduling Model -/

/-- Parameter bundle for the multi-period drinking water supply pump scheduling problem under
uncertain demand and causal affine decision rules. -/
@[ext]
structure WaterPumpInstance (P T : ℕ) where
  /-- Time lag `κ` in the causal information basis `I_t = {1, ..., t - κ}`. -/
  kappa : ℕ
  /-- Tank cross-sectional area `A > 0`. -/
  tankArea : ℝ
  /-- Positivity of `tankArea`. -/
  tankArea_pos : 0 < tankArea
  /-- Initial tank level `h(0)`. -/
  hInit : ℝ
  /-- Minimum tank level `h^{min}`. -/
  hMin : ℝ
  /-- Maximum tank level `h^{max}`. -/
  hMax : ℝ
  /-- Terminal minimum tank level `h^{min, T}`. -/
  hMinT : ℝ
  /-- Time-dependent electricity prices `e(t) ≥ 0`. -/
  elecPrice : Fin T → ℝ
  /-- Nonnegativity of `elecPrice`. -/
  elecPrice_nonneg : ∀ t, 0 ≤ elecPrice t
  /-- Quadratic cost coefficients `c_{p,2} ≥ 0`. -/
  c2 : Fin P → ℝ
  /-- Nonnegativity of `c2`. -/
  c2_nonneg : ∀ p, 0 ≤ c2 p
  /-- Linear cost coefficients `c_{p,1}`. -/
  c1 : Fin P → ℝ
  /-- Constant cost offsets `c_{p,0}`. -/
  c0 : Fin P → ℝ
  /-- Pump maximum flow capacities `Q(p) ≥ 0`. -/
  pumpCap : Fin P → ℝ
  /-- Nonnegativity of `pumpCap`. -/
  pumpCap_nonneg : ∀ p, 0 ≤ pumpCap p
  /-- Lower demand bounds `u^{min}(t)`. -/
  uMin : Fin T → ℝ
  /-- Upper demand bounds `u^{max}(t)`. -/
  uMax : Fin T → ℝ
  /-- Interval box validity `u^{min}(t) ≤ u^{max}(t)`. -/
  uMin_le_uMax : ∀ t, uMin t ≤ uMax t
  /-- Entry bound `N ≥ 0` on affine decision rule matrix entries. -/
  ruleBound : ℝ
  /-- Nonnegativity of `ruleBound`. -/
  ruleBound_nonneg : 0 ≤ ruleBound

namespace WaterPumpInstance

variable {P T : ℕ} (inst : WaterPumpInstance P T)

/-- Equivalence between `Fin (P * T)` and `(Fin P × Fin T)` indexing pump-period variables. -/
def varEquiv (P T : ℕ) : Fin (P * T) ≃ Fin P × Fin T :=
  finProdFinEquiv.symm

/-- Number of base decision variables `P * T` (without affine decision rule). -/
def baseParamCount (_inst : WaterPumpInstance P T) : ℕ := P * T

/-- Number of adjustable decision parameters under information basis
`I_t = {r | r + κ ≤ t}` (in 0-based indexing: for period `t : Fin T`, demand indices
`r : Fin T` with `r.1 + inst.kappa ≤ t.1`):
`P * T + P * ∑ t : Fin T, (t.1 + 1 - inst.kappa)`. -/
def infoBasisParamCount : ℕ :=
  P * T + P * ∑ t : Fin T, (t.1 + 1 - inst.kappa)

/-- Quadratic electricity-weighted pump operating cost objective
`∑ t, e(t) * ∑ p, (c₂(p) * x(p, t)² + c₁(p) * x(p, t) + c₀(p))`. -/
def pumpObjective (x : EuclideanSpace ℝ (Fin (P * T))) : ℝ :=
  ∑ t : Fin T, inst.elecPrice t * ∑ p : Fin P,
    (inst.c2 p * x (finProdFinEquiv (p, t)) ^ 2 +
      inst.c1 p * x (finProdFinEquiv (p, t)) + inst.c0 p)

/-- Continuity of `inst.pumpObjective` on all of `EuclideanSpace ℝ (Fin (P * T))`. -/
theorem continuous_pumpObjective : Continuous inst.pumpObjective := by
  unfold pumpObjective
  refine continuous_finsetSum Finset.univ fun t _ ↦ continuous_const.mul ?_
  refine continuous_finsetSum Finset.univ fun p _ ↦ ?_
  have hcoord : Continuous fun x : EuclideanSpace ℝ (Fin (P * T)) ↦
      x (finProdFinEquiv (p, t)) := PiLp.continuous_apply 2 _ _
  exact ((continuous_const.mul (hcoord.pow 2)).add (continuous_const.mul hcoord)).add
    continuous_const

/-- Convexity of `inst.pumpObjective` on `Set.univ` (hence on `X`), since `e(t) ≥ 0` and
`c₂(p) ≥ 0`. -/
theorem convexOn_pumpObjective :
    ConvexOn ℝ Set.univ inst.pumpObjective := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [pumpObjective]
  have hterm : ∀ (t : Fin T) (p : Fin P),
      inst.c2 p * (a • x + b • y) (finProdFinEquiv (p, t)) ^ 2 +
          inst.c1 p * (a • x + b • y) (finProdFinEquiv (p, t)) + inst.c0 p ≤
        a * (inst.c2 p * x (finProdFinEquiv (p, t)) ^ 2 +
          inst.c1 p * x (finProdFinEquiv (p, t)) + inst.c0 p) +
        b * (inst.c2 p * y (finProdFinEquiv (p, t)) ^ 2 +
          inst.c1 p * y (finProdFinEquiv (p, t)) + inst.c0 p) := by
    intro t p
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    set xv := x (finProdFinEquiv (p, t))
    set yv := y (finProdFinEquiv (p, t))
    have hsq : (a * xv + b * yv) ^ 2 ≤ a * xv ^ 2 + b * yv ^ 2 := by
      have hdiff : a * xv ^ 2 + b * yv ^ 2 - (a * xv + b * yv) ^ 2 =
          a * b * (xv - yv) ^ 2 := by
        calc a * xv ^ 2 + b * yv ^ 2 - (a * xv + b * yv) ^ 2
            = (a + b) * (a * xv ^ 2 + b * yv ^ 2) - (a * xv + b * yv) ^ 2 := by
              rw [hab, one_mul]
          _ = a * b * (xv - yv) ^ 2 := by ring
      have hnn : 0 ≤ a * b * (xv - yv) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    have hc2 := mul_le_mul_of_nonneg_left hsq (inst.c2_nonneg p)
    have hlin : inst.c1 p * (a * xv + b * yv) = a * (inst.c1 p * xv) + b * (inst.c1 p * yv) := by
      ring
    have hc0 : inst.c0 p = a * inst.c0 p + b * inst.c0 p := by
      rw [← add_mul, hab, one_mul]
    nlinarith
  have hsum_t : ∀ t : Fin T,
      ∑ p : Fin P, (inst.c2 p * (a • x + b • y) (finProdFinEquiv (p, t)) ^ 2 +
          inst.c1 p * (a • x + b • y) (finProdFinEquiv (p, t)) + inst.c0 p) ≤
        a * (∑ p : Fin P, (inst.c2 p * x (finProdFinEquiv (p, t)) ^ 2 +
          inst.c1 p * x (finProdFinEquiv (p, t)) + inst.c0 p)) +
        b * (∑ p : Fin P, (inst.c2 p * y (finProdFinEquiv (p, t)) ^ 2 +
          inst.c1 p * y (finProdFinEquiv (p, t)) + inst.c0 p)) := by
    intro t
    calc ∑ p : Fin P, _
        ≤ ∑ p : Fin P, (a * (inst.c2 p * x (finProdFinEquiv (p, t)) ^ 2 +
            inst.c1 p * x (finProdFinEquiv (p, t)) + inst.c0 p) +
          b * (inst.c2 p * y (finProdFinEquiv (p, t)) ^ 2 +
            inst.c1 p * y (finProdFinEquiv (p, t)) + inst.c0 p)) :=
          Finset.sum_le_sum fun p _ ↦ hterm t p
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc ∑ t : Fin T, inst.elecPrice t * _
      ≤ ∑ t : Fin T, inst.elecPrice t *
          (a * (∑ p : Fin P, (inst.c2 p * x (finProdFinEquiv (p, t)) ^ 2 +
            inst.c1 p * x (finProdFinEquiv (p, t)) + inst.c0 p)) +
          b * (∑ p : Fin P, (inst.c2 p * y (finProdFinEquiv (p, t)) ^ 2 +
            inst.c1 p * y (finProdFinEquiv (p, t)) + inst.c0 p))) :=
        Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hsum_t t) (inst.elecPrice_nonneg t)
    _ = a • (∑ t : Fin T, inst.elecPrice t * ∑ p : Fin P, _) +
          b • (∑ t : Fin T, inst.elecPrice t * ∑ p : Fin P, _) := by
        simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- Exact tank level `h(t + 1)` (after period `t : Fin T`) as a function of pump flows `x` and
demands `u`:
`h(t) = h₀ + (1 / A) * ∑_{s ≤ t} (∑_p x(p, s) - u(s))`. -/
noncomputable def tankLevel (x : EuclideanSpace ℝ (Fin (P * T))) (u : EuclideanSpace ℝ (Fin T))
    (t : Fin T) : ℝ :=
  inst.hInit + (1 / inst.tankArea) *
    ∑ s ∈ Finset.univ.filter (· ≤ t),
      ((∑ p : Fin P, x (finProdFinEquiv (p, s))) - u s)

/-- Compact box `X = {x | ∀ p t, 0 ≤ x(p, t) ≤ Q(p)}` for pump flows. -/
def flowBox : Set (EuclideanSpace ℝ (Fin (P * T))) :=
  {x | ∀ p : Fin P, ∀ t : Fin T, 0 ≤ x (finProdFinEquiv (p, t)) ∧
    x (finProdFinEquiv (p, t)) ≤ inst.pumpCap p}

/-- `inst.flowBox` is compact. -/
theorem isCompact_flowBox : IsCompact inst.flowBox := by
  let uMin : Fin (P * T) → ℝ := fun _ ↦ 0
  let uMax : Fin (P * T) → ℝ := fun idx ↦ inst.pumpCap (varEquiv P T idx).1
  have heq : inst.flowBox = intervalUncertaintySet uMin uMax := by
    ext x
    simp only [flowBox, mem_intervalUncertaintySet_iff, uMin, uMax, varEquiv]
    constructor
    · intro h idx
      have hidx := h (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      rwa [Prod.mk.eta, finProdFinEquiv.apply_symm_apply] at hidx
    · intro h p t
      simpa using h (finProdFinEquiv (p, t))
  rw [heq]
  exact isCompact_intervalUncertaintySet uMin uMax

/-- Convexity of `inst.flowBox` for any `WaterPumpInstance P T`. -/
theorem convex_flowBox : Convex ℝ inst.flowBox := by
  intro x hx y hy a b ha hb hab p t
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · exact add_nonneg (mul_nonneg ha (hx p t).1) (mul_nonneg hb (hy p t).1)
  · calc a * x (finProdFinEquiv (p, t)) + b * y (finProdFinEquiv (p, t))
        ≤ a * inst.pumpCap p + b * inst.pumpCap p :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p t).2 ha)
            (mul_le_mul_of_nonneg_left (hy p t).2 hb)
      _ = (a + b) * inst.pumpCap p := (add_mul a b _).symm
      _ = inst.pumpCap p := by rw [hab, one_mul]

/-- Explicit polyhedral representation of `inst.flowBox` via `2 * (P * T)` linear inequalities
`x_k ≤ Q_k` and `-x_k ≤ 0`. -/
def flowBoxMatrix (P T : ℕ) : Matrix (Fin (P * T) ⊕ Fin (P * T)) (Fin (P * T)) ℝ :=
  Matrix.of fun idx k ↦ match idx with
    | Sum.inl i => if i = k then 1 else 0
    | Sum.inr i => if i = k then -1 else 0

/-- Polyhedral RHS vector for `inst.flowBox`. -/
def flowBoxRhs : Fin (P * T) ⊕ Fin (P * T) → ℝ := fun idx ↦
  match idx with
  | Sum.inl i => inst.pumpCap (varEquiv P T i).1
  | Sum.inr _ => 0

/-- `inst.flowBox` coincides with the half-space polyhedron
`{x | flowBoxMatrix *ᵥ x ≤ flowBoxRhs}`. -/
theorem flowBox_eq_polyhedron :
    inst.flowBox = {x | ∀ idx : Fin (P * T) ⊕ Fin (P * T),
      (flowBoxMatrix P T *ᵥ x.ofLp) idx ≤ inst.flowBoxRhs idx} := by
  ext x
  simp only [flowBox, Set.mem_ofPred_eq, Matrix.mulVec, dotProduct, flowBoxRhs]
  constructor
  · intro h idx
    cases idx with
    | inl i =>
      have : ∑ k : Fin (P * T), flowBoxMatrix P T (Sum.inl i) k * x k = x i := by
        simp [flowBoxMatrix, Matrix.of_apply, Finset.sum_ite_eq]
      rw [this]
      have hi := (h (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).2
      rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply] at hi
      exact hi
    | inr i =>
      have : ∑ k : Fin (P * T), flowBoxMatrix P T (Sum.inr i) k * x k = -x i := by
        simp [flowBoxMatrix, Matrix.of_apply, Finset.sum_ite_eq]
      rw [this]
      have h0 := (h (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).1
      rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply] at h0
      exact neg_nonpos.mpr h0
  · intro h p t
    have h1 := h (Sum.inl (finProdFinEquiv (p, t)))
    have h2 := h (Sum.inr (finProdFinEquiv (p, t)))
    have hs1 : ∑ k : Fin (P * T), flowBoxMatrix P T (Sum.inl (finProdFinEquiv (p, t))) k * x k =
        x (finProdFinEquiv (p, t)) := by
      simp [flowBoxMatrix, Matrix.of_apply, Finset.sum_ite_eq]
    have hs2 : ∑ k : Fin (P * T), flowBoxMatrix P T (Sum.inr (finProdFinEquiv (p, t))) k * x k =
        -x (finProdFinEquiv (p, t)) := by
      simp [flowBoxMatrix, Matrix.of_apply, Finset.sum_ite_eq]
    rw [hs1] at h1
    rw [hs2] at h2
    simp only [varEquiv, finProdFinEquiv.symm_apply_apply] at h1
    exact ⟨by linarith, h1⟩

/-- Causal information-basis parameter set `X^π`:
entries `π.linearPart (finProdFinEquiv (p, t)) r` have absolute value `≤ N` and vanish whenever
`t.1 < r.1 + inst.kappa` (i.e., `r ∉ I_t = {1, ..., t - κ}`), and `π.eval u ∈ inst.flowBox`
for all `u ∈ U`. -/
def causalXPi : Set (AffineDecisionRule (P * T) T) :=
  {π | (∀ i j, |π.linearPart i j| ≤ inst.ruleBound) ∧
    (∀ p t r, t.1 < r.1 + inst.kappa → π.linearPart (finProdFinEquiv (p, t)) r = 0) ∧
    (∀ u ∈ intervalUncertaintySet inst.uMin inst.uMax, π.eval u ∈ inst.flowBox)}

/-- `inst.causalXPi` is compact. -/
theorem isCompact_causalXPi : IsCompact inst.causalXPi := by
  let P_base : AdjustableMinMaxRegretProblem (P * T) T 0 :=
    { X := inst.flowBox
      f := inst.pumpObjective
      A := 0
      bConst := 0
      bLinear := 0
      uMin := inst.uMin
      uMax := inst.uMax
      XPi := Set.univ }
  have hcan : IsCompact (P_base.canonicalXPi inst.ruleBound) :=
    P_base.isCompact_canonicalXPi inst.isCompact_flowBox inst.uMin_le_uMax
  have hclosed_causal : IsClosed {π : AffineDecisionRule (P * T) T |
      ∀ p t r, t.1 < r.1 + inst.kappa → π.linearPart (finProdFinEquiv (p, t)) r = 0} := by
    rw [show {π : AffineDecisionRule (P * T) T |
        ∀ p t r, t.1 < r.1 + inst.kappa → π.linearPart (finProdFinEquiv (p, t)) r = 0} =
        ⋂ p : Fin P, ⋂ t : Fin T, ⋂ r : Fin T,
          ⋂ (_ : t.1 < r.1 + inst.kappa),
            {π | π.linearPart (finProdFinEquiv (p, t)) r = 0} by ext π; simp]
    exact isClosed_iInter fun p ↦ isClosed_iInter fun t ↦ isClosed_iInter fun r ↦
      isClosed_iInter fun _ ↦
        isClosed_eq (AffineDecisionRule.continuous_linearPart_apply _ _) continuous_const
  have heq : inst.causalXPi = P_base.canonicalXPi inst.ruleBound ∩
      {π : AffineDecisionRule (P * T) T |
        ∀ p t r, t.1 < r.1 + inst.kappa → π.linearPart (finProdFinEquiv (p, t)) r = 0} := by
    ext π
    simp only [causalXPi, Set.mem_inter_iff, AdjustableMinMaxRegretProblem.mem_canonicalXPi_iff,
      AdjustableMinMaxRegretProblem.U_def, Set.mem_ofPred_eq, P_base]
    tauto
  rw [heq]
  exact hcan.inter_right hclosed_causal

/-- Convexity of the flattened vector image `AffineDecisionRule.toVec '' inst.causalXPi` of the
causal bounded-adjustment parameter set. -/
theorem convex_toVec_causalXPi :
    Convex ℝ (AffineDecisionRule.toVec '' inst.causalXPi) := by
  rintro _ ⟨π₁, ⟨hπ₁_bd, hπ₁_caus, hπ₁_box⟩, rfl⟩ _ ⟨π₂, ⟨hπ₂_bd, hπ₂_caus, hπ₂_box⟩, rfl⟩
    a b ha hb hab
  refine ⟨AffineDecisionRule.ofVec (a • π₁.toVec + b • π₂.toVec), ⟨?_, ?_, ?_⟩,
    AffineDecisionRule.toVec_ofVec _⟩
  · intro i j
    simp only [AffineDecisionRule.ofVec_linearPart_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, AffineDecisionRule.toVec_apply_inr]
    calc |a * π₁.linearPart i j + b * π₂.linearPart i j|
        ≤ |a * π₁.linearPart i j| + |b * π₂.linearPart i j| := abs_add_le _ _
      _ = a * |π₁.linearPart i j| + b * |π₂.linearPart i j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * inst.ruleBound + b * inst.ruleBound :=
          add_le_add (mul_le_mul_of_nonneg_left (hπ₁_bd i j) ha)
            (mul_le_mul_of_nonneg_left (hπ₂_bd i j) hb)
      _ = (a + b) * inst.ruleBound := (add_mul a b _).symm
      _ = inst.ruleBound := by rw [hab, one_mul]
  · intro p t r hlt
    simp only [AffineDecisionRule.ofVec_linearPart_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, AffineDecisionRule.toVec_apply_inr, hπ₁_caus p t r hlt, hπ₂_caus p t r hlt,
      mul_zero, add_zero]
  · intro u hu
    have heval : (AffineDecisionRule.ofVec (a • π₁.toVec + b • π₂.toVec)).eval u =
        a • π₁.eval u + b • π₂.eval u := by
      ext i
      simp only [AffineDecisionRule.eval_apply, AffineDecisionRule.ofVec_constPart_apply,
        AffineDecisionRule.ofVec_linearPart_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        AffineDecisionRule.toVec_apply_inl, AffineDecisionRule.toVec_apply_inr]
      have hsum : ∑ j : Fin T, (a * π₁.linearPart i j + b * π₂.linearPart i j) * u j =
          a * (∑ j : Fin T, π₁.linearPart i j * u j) +
            b * (∑ j : Fin T, π₂.linearPart i j * u j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]
      ring
    rw [heval]
    exact inst.convex_flowBox (hπ₁_box u hu) (hπ₂_box u hu) ha hb hab

/-- Tank-level constraint matrix over `Fin (T + T + 1)` encoding `h(t) ≤ h^{max}` and
`-h(t) ≤ -h^{min}` for `t : Fin T`, together with the terminal bound `-h(T) ≤ -h^{min,T}`. -/
noncomputable def constraintMatrix : Matrix (Fin (T + T + 1)) (Fin (P * T)) ℝ :=
  Matrix.of fun j k ↦
    let pt := varEquiv P T k
    if _hj1 : j.1 < T then
      if pt.2.1 ≤ j.1 then 1 / inst.tankArea else 0
    else if _hj2 : j.1 < T + T then
      if pt.2.1 ≤ j.1 - T then -(1 / inst.tankArea) else 0
    else
      -(1 / inst.tankArea)

/-- Constant RHS `b₀` of tank-level constraints. -/
def bConst : Fin (T + T + 1) → ℝ := fun j ↦
  if j.1 < T then inst.hMax - inst.hInit
  else if j.1 < T + T then inst.hInit - inst.hMin
  else inst.hInit - inst.hMinT

/-- Linear RHS dependence matrix `B` of tank-level constraints (`b(u) = b₀ + B u`). -/
noncomputable def bLinear : Matrix (Fin (T + T + 1)) (Fin T) ℝ :=
  Matrix.of fun j s ↦
    if _hj1 : j.1 < T then
      if s.1 ≤ j.1 then 1 / inst.tankArea else 0
    else if _hj2 : j.1 < T + T then
      if s.1 ≤ j.1 - T then -(1 / inst.tankArea) else 0
    else
      -(1 / inst.tankArea)

/-- Embedding of `WaterPumpInstance P T` into
`AdjustableMinMaxRegretProblem (P * T) T (T + T + 1)`. -/
noncomputable def toProblem : AdjustableMinMaxRegretProblem (P * T) T (T + T + 1) where
  X := inst.flowBox
  f := inst.pumpObjective
  A := inst.constraintMatrix
  bConst := inst.bConst
  bLinear := inst.bLinear
  uMin := inst.uMin
  uMax := inst.uMax
  XPi := inst.causalXPi

/-- Exact equivalence between tank-level constraints
`∀ t : Fin T, h^{min} ≤ h(t) ≤ h^{max}` and `h^{min, T} ≤ h(T)` (when `hT : 0 < T`)
and the matrix inequalities `(inst.toProblem.A *ᵥ x) j ≤ inst.toProblem.rhs u j` for all `j`. -/
theorem lowerLevelFeasible_toProblem_iff (hT : 0 < T)
    (x : EuclideanSpace ℝ (Fin (P * T))) (u : EuclideanSpace ℝ (Fin T)) :
    x ∈ inst.toProblem.lowerLevelFeasible u ↔
      x ∈ inst.flowBox ∧
        (∀ t : Fin T, inst.hMin ≤ inst.tankLevel x u t ∧ inst.tankLevel x u t ≤ inst.hMax) ∧
        inst.hMinT ≤ inst.tankLevel x u ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ := by
  have hsum_pos : ∀ k₀ : ℕ, (hk₀ : k₀ < T) →
      (∑ k : Fin (P * T),
        (if (varEquiv P T k).2.1 ≤ k₀ then (1 / inst.tankArea) else 0) * x k) -
      (∑ s : Fin T, (if s.1 ≤ k₀ then (1 / inst.tankArea) else 0) * u s) =
      (1 / inst.tankArea) * ∑ s ∈ Finset.univ.filter (· ≤ (⟨k₀, hk₀⟩ : Fin T)),
        ((∑ p : Fin P, x (finProdFinEquiv (p, s))) - u s) := by
    intro k₀ hk₀
    have h1 : (∑ k : Fin (P * T),
        (if (varEquiv P T k).2.1 ≤ k₀ then (1 / inst.tankArea) else 0) * x k) =
        ∑ s : Fin T, (if s.1 ≤ k₀ then (1 / inst.tankArea) else 0) *
          ∑ p : Fin P, x (finProdFinEquiv (p, s)) := by
      rw [← finProdFinEquiv.sum_comp
        (fun k ↦ (if (varEquiv P T k).2.1 ≤ k₀ then (1 / inst.tankArea) else 0) * x k)]
      simp only [varEquiv, finProdFinEquiv.symm_apply_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ by rw [Finset.mul_sum]
    rw [h1, ← Finset.sum_sub_distrib]
    have h2 : ∑ s : Fin T, ((if s.1 ≤ k₀ then (1 / inst.tankArea) else 0) *
          ∑ p : Fin P, x (finProdFinEquiv (p, s)) -
          (if s.1 ≤ k₀ then (1 / inst.tankArea) else 0) * u s) =
        ∑ s ∈ Finset.univ.filter (· ≤ (⟨k₀, hk₀⟩ : Fin T)),
          (1 / inst.tankArea) * ((∑ p : Fin P, x (finProdFinEquiv (p, s))) - u s) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change _ = if s.1 ≤ k₀ then _ else 0
      split_ifs <;> ring
    rw [h2, Finset.mul_sum]
  have hsum_neg : ∀ k₀ : ℕ, (hk₀ : k₀ < T) →
      (∑ k : Fin (P * T),
        (if (varEquiv P T k).2.1 ≤ k₀ then -(1 / inst.tankArea) else 0) * x k) -
      (∑ s : Fin T, (if s.1 ≤ k₀ then -(1 / inst.tankArea) else 0) * u s) =
      -((1 / inst.tankArea) * ∑ s ∈ Finset.univ.filter (· ≤ (⟨k₀, hk₀⟩ : Fin T)),
        ((∑ p : Fin P, x (finProdFinEquiv (p, s))) - u s)) := by
    intro k₀ hk₀
    have hEq1 : (∑ k : Fin (P * T),
        (if (varEquiv P T k).2.1 ≤ k₀ then -(1 / inst.tankArea) else 0) * x k) =
        -(∑ k : Fin (P * T),
          (if (varEquiv P T k).2.1 ≤ k₀ then (1 / inst.tankArea) else 0) * x k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    have hEq2 : (∑ s : Fin T, (if s.1 ≤ k₀ then -(1 / inst.tankArea) else 0) * u s) =
        -(∑ s : Fin T, (if s.1 ≤ k₀ then (1 / inst.tankArea) else 0) * u s) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> ring
    rw [hEq1, hEq2]
    linarith [hsum_pos k₀ hk₀]
  have hsum_all : (∑ k : Fin (P * T), -(1 / inst.tankArea) * x k) -
      (∑ s : Fin T, -(1 / inst.tankArea) * u s) =
      -((1 / inst.tankArea) * ∑ s ∈ Finset.univ.filter (· ≤ ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩),
        ((∑ p : Fin P, x (finProdFinEquiv (p, s))) - u s)) := by
    have hfilt : Finset.univ.filter (· ≤ (⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ : Fin T)) =
        Finset.univ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, iff_true]
      exact Nat.le_sub_one_of_lt s.isLt
    rw [hfilt]
    have h1 : (∑ k : Fin (P * T), -(1 / inst.tankArea) * x k) =
        -(1 / inst.tankArea) * ∑ s : Fin T, ∑ p : Fin P, x (finProdFinEquiv (p, s)) := by
      rw [← Finset.mul_sum, ← finProdFinEquiv.sum_comp (fun k ↦ x k),
        Fintype.sum_prod_type, Finset.sum_comm]
    have h2 : (∑ s : Fin T, -(1 / inst.tankArea) * u s) = -(1 / inst.tankArea) * ∑ s : Fin T, u s :=
      (Finset.mul_sum Finset.univ u (-(1 / inst.tankArea))).symm
    rw [h1, h2, Finset.sum_sub_distrib]
    ring
  simp only [AdjustableMinMaxRegretProblem.mem_lowerLevelFeasible_iff, toProblem,
    AdjustableMinMaxRegretProblem.rhs_apply, Matrix.mulVec, dotProduct, constraintMatrix,
    bConst, bLinear, Matrix.of_apply, tankLevel]
  constructor
  · rintro ⟨hx, hcon⟩
    refine ⟨hx, fun t ↦ ⟨?_, ?_⟩, ?_⟩
    · have hj := hcon ⟨T + t.1, by omega⟩
      have h1 : ¬ (T + t.1 < T) := by omega
      have h2 : T + t.1 < T + T := by omega
      simp only [h1, ↓reduceDIte, ↓reduceIte, h2, Nat.add_sub_cancel_left] at hj
      have hn := hsum_neg t.1 t.2
      linarith
    · have hj := hcon ⟨t.1, by omega⟩
      simp only [t.2, ↓reduceDIte, ↓reduceIte] at hj
      have hn := hsum_pos t.1 t.2
      linarith
    · have hj := hcon ⟨T + T, by omega⟩
      have h1 : ¬ (T + T < T) := by omega
      have h2 : ¬ (T + T < T + T) := by omega
      simp only [h1, ↓reduceDIte, ↓reduceIte, h2] at hj
      linarith [hsum_all]
  · rintro ⟨hx, ht, hT_end⟩
    refine ⟨hx, fun j ↦ ?_⟩
    by_cases hj1 : j.1 < T
    · simp only [hj1, ↓reduceDIte, ↓reduceIte]
      have h := (ht ⟨j.1, hj1⟩).2
      linarith [hsum_pos j.1 hj1]
    · by_cases hj2 : j.1 < T + T
      · simp only [hj1, ↓reduceDIte, ↓reduceIte, hj2]
        have h := (ht ⟨j.1 - T, by omega⟩).1
        linarith [hsum_neg (j.1 - T) (by omega)]
      · have hj_eq : j.1 = T + T := by omega
        simp only [hj1, ↓reduceDIte, ↓reduceIte, hj2]
        linarith [hsum_all]

end WaterPumpInstance

/-! ### 2. Concrete Water-Pump Benchmark Instances -/

section Benchmarks

/-- Twelve-period two-pump water supply benchmark instance:
`P = 2`, `T = 12`, `κ = 1`, `N = 500`, `A = 2200`, `h^{min} = 4.2`,
`h^{min, T} = 5`, `h(0) = 6`, `h^{max} = 10`. -/
noncomputable def table1Instance : WaterPumpInstance 2 12 where
  kappa := 1
  tankArea := 2200
  tankArea_pos := by norm_num
  hInit := 6
  hMin := 4.2
  hMax := 10
  hMinT := 5
  elecPrice := ![0.5, 0.5, 0.3, 0.6, 1.2, 1.1, 1.0, 0.7, 0.6, 0.9, 1.1, 1.2]
  elecPrice_nonneg t := by fin_cases t <;> norm_num
  c2 := ![0.000404, 0.0003]
  c2_nonneg p := by fin_cases p <;> norm_num
  c1 := ![-0.07334, -0.06]
  c0 := ![27.78, 20]
  pumpCap := ![1800, 1300]
  pumpCap_nonneg p := by fin_cases p <;> norm_num
  uMin := ![429.65, 758.83, 918.26, 1377.55, 1616.99, 1071.87,
            1483.87, 2002.045, 1304.35, 1527.15, 1099.80, 655.59]
  uMax := ![474.87, 855.70, 1099.90, 1683.67, 2057.98, 1392.20,
            1741.94, 2496.93, 1764.71, 1943.65, 1344.20, 754.28]
  uMin_le_uMax t := by fin_cases t <;> norm_num
  ruleBound := 500
  ruleBound_nonneg := by norm_num

/-- The twelve-period two-pump benchmark `table1Instance` has `24` base decision variables
(`2 * 12 = 24`). -/
theorem table1_base_param_count : table1Instance.baseParamCount = 24 := by
  norm_num [WaterPumpInstance.baseParamCount]

/-- Under causal information lag `κ = 1`, `table1Instance` (`P = 2, T = 12`) has `156` adjustable
affine decision rule parameters (`2 * 12 + 2 * (0 + 1 + ... + 11) = 156`). -/
theorem table1_infoBasisParamCount : table1Instance.infoBasisParamCount = 156 := by
  decide

/-- Three-period two-pump water supply benchmark instance:
`P = 2`, `T = 3`, `κ = 1`, `N = 10000`, `A = 1400`, `h^{min} = 4.5`,
`h^{min, T} = 5`, `h(0) = 6.3`, `h^{max} = 6.5`. -/
noncomputable def table2Instance : WaterPumpInstance 2 3 where
  kappa := 1
  tankArea := 1400
  tankArea_pos := by norm_num
  hInit := 6.3
  hMin := 4.5
  hMax := 6.5
  hMinT := 5
  elecPrice := ![1, 1.2, 0.8]
  elecPrice_nonneg t := by fin_cases t <;> norm_num
  c2 := ![0.000404, 0.0003]
  c2_nonneg p := by fin_cases p <;> norm_num
  c1 := ![-0.07334, -0.06]
  c0 := ![27.78, 20]
  pumpCap := ![1800, 1300]
  pumpCap_nonneg p := by fin_cases p <;> norm_num
  uMin := ![750.00, 1226.80, 1168.83]
  uMax := ![1125.00, 2278.35, 1948.05]
  uMin_le_uMax t := by fin_cases t <;> norm_num
  ruleBound := 10000
  ruleBound_nonneg := by norm_num

/-- Nominal demand scenario `u^{nom} = (900, 1700, 1500)` for `table2Instance`. -/
noncomputable def table2NominalScenario : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![900, 1700, 1500]

/-- `table2NominalScenario` lies inside the uncertainty box `table2Instance.toProblem.U`. -/
theorem table2NominalScenario_mem_U : table2NominalScenario ∈ table2Instance.toProblem.U := by
  intro t
  fin_cases t <;>
    simp [table2NominalScenario, table2Instance, WaterPumpInstance.toProblem] <;> norm_num

/-- Explicit causal affine decision rule `(π⁰, Π)` for `table2Instance` with non-zero adjustment
`Π` matching lagged demands `u(0), u(1)` that satisfies every box, information-basis, and
semi-infinite tank-level constraint across `table2Instance.toProblem.U`: in period `0` we pump
`x(0, 0) = 600, x(1, 0) = 0`, in period `1` we pump `x(0, 1) = u(0), x(1, 1) = 400`, and in period
`2` we split `u(1)` across both pumps via `x(0, 2) = 400 + 0.5 * u(1), x(1, 2) = 0.5 * u(1)`,
keeping `0 ≤ x(p, t) ≤ Q(p)`, `4.5 ≤ h(t) ≤ 6.5`, and `5.0 ≤ h(3)` for every `u ∈ U`. -/
noncomputable def table2WitnessRule : AffineDecisionRule (2 * 3) 3 where
  constPart := (WithLp.equiv 2 (Fin (2 * 3) → ℝ)).symm fun idx ↦
    let pt := WaterPumpInstance.varEquiv 2 3 idx
    match pt.1.1, pt.2.1 with
    | 0, 0 => 600
    | 0, 1 => 0
    | 0, 2 => 400
    | 1, 0 => 0
    | 1, 1 => 400
    | 1, 2 => 0
    | _, _ => 0
  linearPart := Matrix.of fun idx r ↦
    let pt := WaterPumpInstance.varEquiv 2 3 idx
    match pt.1.1, pt.2.1, r.1 with
    | 0, 1, 0 => 1
    | 0, 2, 1 => 1 / 2
    | 1, 2, 1 => 1 / 2
    | _, _, _ => 0

private lemma tankLevel_fin3 {P : ℕ} (inst : WaterPumpInstance P 3)
    (x : EuclideanSpace ℝ (Fin (P * 3))) (u : EuclideanSpace ℝ (Fin 3)) :
    (inst.tankLevel x u 0 = inst.hInit + (1 / inst.tankArea) *
      ((∑ p : Fin P, x (finProdFinEquiv (p, 0))) - u 0)) ∧
    (inst.tankLevel x u 1 = inst.hInit + (1 / inst.tankArea) *
      ((∑ p : Fin P, x (finProdFinEquiv (p, 0))) - u 0 +
       ((∑ p : Fin P, x (finProdFinEquiv (p, 1))) - u 1))) ∧
    (inst.tankLevel x u 2 = inst.hInit + (1 / inst.tankArea) *
      ((∑ p : Fin P, x (finProdFinEquiv (p, 0))) - u 0 +
       ((∑ p : Fin P, x (finProdFinEquiv (p, 1))) - u 1) +
       ((∑ p : Fin P, x (finProdFinEquiv (p, 2))) - u 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [WaterPumpInstance.tankLevel]
    have hf : Finset.univ.filter (· ≤ (0 : Fin 3)) = {0} := by decide
    rw [hf, Finset.sum_singleton]
  · simp only [WaterPumpInstance.tankLevel]
    have hf : Finset.univ.filter (· ≤ (1 : Fin 3)) = {0, 1} := by decide
    rw [hf, Finset.sum_pair (by decide)]
  · simp only [WaterPumpInstance.tankLevel]
    have hf : Finset.univ.filter (· ≤ (2 : Fin 3)) = Finset.univ := by decide
    rw [hf, Fin.sum_univ_three]

private lemma table2WitnessRule_eval (u : EuclideanSpace ℝ (Fin 3)) :
    (table2WitnessRule.eval u (finProdFinEquiv (0, 0)) = 600) ∧
    (table2WitnessRule.eval u (finProdFinEquiv (1, 0)) = 0) ∧
    (table2WitnessRule.eval u (finProdFinEquiv (0, 1)) = u 0) ∧
    (table2WitnessRule.eval u (finProdFinEquiv (1, 1)) = 400) ∧
    (table2WitnessRule.eval u (finProdFinEquiv (0, 2)) = 400 + (1 / 2) * u 1) ∧
    (table2WitnessRule.eval u (finProdFinEquiv (1, 2)) = (1 / 2) * u 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [AffineDecisionRule.eval_apply, table2WitnessRule, WaterPumpInstance.varEquiv,
      WithLp.equiv_symm_apply, Matrix.of_apply, finProdFinEquiv.symm_apply_apply,
      Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    ring

private lemma table2WitnessRule_mem_flowBox (u : EuclideanSpace ℝ (Fin 3))
    (hu : u ∈ intervalUncertaintySet table2Instance.uMin table2Instance.uMax) :
    table2WitnessRule.eval u ∈ table2Instance.flowBox := by
  have hu0 := (hu 0).1; have hu0' := (hu 0).2
  have hu1 := (hu 1).1; have hu1' := (hu 1).2
  simp only [table2Instance, Matrix.cons_val_zero, Matrix.cons_val_one] at hu0 hu0' hu1 hu1'
  obtain ⟨h00, h10, h01, h11, h02, h12⟩ := table2WitnessRule_eval u
  intro p t
  rcases p with ⟨p, hp⟩
  rcases t with ⟨t, ht⟩
  interval_cases p <;> interval_cases t <;> dsimp [table2Instance]
  · change 0 ≤ table2WitnessRule.eval u (finProdFinEquiv (0, 0)) ∧
      table2WitnessRule.eval u (finProdFinEquiv (0, 0)) ≤ 1800
    rw [h00]; norm_num
  · change 0 ≤ table2WitnessRule.eval u (finProdFinEquiv (0, 1)) ∧
      table2WitnessRule.eval u (finProdFinEquiv (0, 1)) ≤ 1800
    rw [h01]; constructor <;> linarith
  · change 0 ≤ table2WitnessRule.eval u (finProdFinEquiv (0, 2)) ∧
      table2WitnessRule.eval u (finProdFinEquiv (0, 2)) ≤ 1800
    rw [h02]; constructor <;> linarith
  · change 0 ≤ table2WitnessRule.eval u (finProdFinEquiv (1, 0)) ∧
      table2WitnessRule.eval u (finProdFinEquiv (1, 0)) ≤ 1300
    rw [h10]; norm_num
  · change 0 ≤ table2WitnessRule.eval u (finProdFinEquiv (1, 1)) ∧
      table2WitnessRule.eval u (finProdFinEquiv (1, 1)) ≤ 1300
    rw [h11]; norm_num
  · change 0 ≤ table2WitnessRule.eval u (finProdFinEquiv (1, 2)) ∧
      table2WitnessRule.eval u (finProdFinEquiv (1, 2)) ≤ 1300
    rw [h12]; constructor <;> linarith

/-- Nonemptiness of the semi-infinite feasible set `table2Instance.toProblem.feasibleSet`,
witnessed by `table2WitnessRule` satisfying the causal information basis, adjustment bound
`≤ 10000`, pump capacities `0 ≤ x ≤ Q`, and tank-level constraints for every `u ∈ [uMin, uMax]`. -/
theorem table2_feasibleSet_nonempty : table2Instance.toProblem.feasibleSet.Nonempty := by
  refine ⟨table2WitnessRule, ⟨⟨?_, ?_, fun u hu ↦ table2WitnessRule_mem_flowBox u hu⟩, ?_⟩⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [table2WitnessRule, table2Instance, WaterPumpInstance.varEquiv, finProdFinEquiv] <;>
      norm_num
  · intro p t r hlt
    fin_cases p <;> fin_cases t <;> fin_cases r <;>
      simp_all [table2WitnessRule, table2Instance, WaterPumpInstance.varEquiv, finProdFinEquiv]
  · intro u hu
    rw [AdjustableMinMaxRegretProblem.isFeasibleAt_iff]
    have hlow := (table2Instance.lowerLevelFeasible_toProblem_iff (by norm_num)
      (table2WitnessRule.eval u) u).mpr
    have hu_box : ∀ t : Fin 3, table2Instance.uMin t ≤ u t ∧ u t ≤ table2Instance.uMax t := by
      simpa [WaterPumpInstance.toProblem, AdjustableMinMaxRegretProblem.mem_U_iff] using hu
    have c0 := hu_box 0
    have c1 := hu_box 1
    have c2 := hu_box 2
    simp only [table2Instance, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at c0 c1 c2
    obtain ⟨h00, h10, h01, h11, h02, h12⟩ := table2WitnessRule_eval u
    obtain ⟨ht0, ht1, ht2⟩ := tankLevel_fin3 table2Instance (table2WitnessRule.eval u) u
    simp only [Fin.sum_univ_two, Fin.isValue, h00, h10, h01, h11, h02, h12] at ht0 ht1 ht2
    have hv0 : table2Instance.tankLevel (table2WitnessRule.eval u) u 0 =
        6.3 + (1 / 1400) * (600 - u 0) := by rw [ht0]; dsimp [table2Instance]; ring
    have hv1 : table2Instance.tankLevel (table2WitnessRule.eval u) u 1 =
        6.3 + (1 / 1400) * (1000 - u 1) := by rw [ht1]; dsimp [table2Instance]; ring
    have hv2 : table2Instance.tankLevel (table2WitnessRule.eval u) u 2 =
        6.3 + (1 / 1400) * (1400 - u 2) := by rw [ht2]; dsimp [table2Instance]; ring
    have htank : ∀ t : Fin 3, table2Instance.hMin ≤
        table2Instance.tankLevel (table2WitnessRule.eval u) u t ∧
        table2Instance.tankLevel (table2WitnessRule.eval u) u t ≤ table2Instance.hMax := by
      intro t
      rcases t with ⟨t, ht⟩
      interval_cases t
      · change (4.5 : ℝ) ≤ table2Instance.tankLevel (table2WitnessRule.eval u) u 0 ∧
          table2Instance.tankLevel (table2WitnessRule.eval u) u 0 ≤ 6.5
        rw [hv0]; constructor <;> linarith
      · change (4.5 : ℝ) ≤ table2Instance.tankLevel (table2WitnessRule.eval u) u 1 ∧
          table2Instance.tankLevel (table2WitnessRule.eval u) u 1 ≤ 6.5
        rw [hv1]; constructor <;> linarith
      · change (4.5 : ℝ) ≤ table2Instance.tankLevel (table2WitnessRule.eval u) u 2 ∧
          table2Instance.tankLevel (table2WitnessRule.eval u) u 2 ≤ 6.5
        rw [hv2]; constructor <;> linarith
    have hend : table2Instance.hMinT ≤
        table2Instance.tankLevel (table2WitnessRule.eval u) u ⟨2, by norm_num⟩ := by
      dsimp [table2Instance]
      change (5 : ℝ) ≤ table2Instance.tankLevel (table2WitnessRule.eval u) u 2
      rw [hv2]; linarith
    exact (table2Instance.toProblem.mem_lowerLevelFeasible_iff.mp
      (hlow ⟨table2WitnessRule_mem_flowBox u hu, htank, hend⟩)).2

/-- Every scenario in `table2Instance.toProblem.U` has a nonempty lower-level feasible set. -/
theorem table2_lowerLevelFeasible_nonempty :
    ∀ u ∈ table2Instance.toProblem.U, (table2Instance.toProblem.lowerLevelFeasible u).Nonempty := by
  obtain ⟨π, hπ⟩ := table2_feasibleSet_nonempty
  intro u hu
  exact ⟨π.eval u, table2Instance.toProblem.eval_mem_lowerLevelFeasible (hπ.1.2.2 u hu)
    (hπ.2 u hu)⟩

/-- Seven-period single-pump water supply benchmark instance:
`P = 1`, `T = 7`, `κ = 2`, `N = 10000`, `A = 1400`, `h^{min} = 4.5`,
`h^{min, T} = 5`, `h(0) = 5.5`, `h^{max} = 7`. -/
noncomputable def table4Instance : WaterPumpInstance 1 7 where
  kappa := 2
  tankArea := 1400
  tankArea_pos := by norm_num
  hInit := 5.5
  hMin := 4.5
  hMax := 7
  hMinT := 5
  elecPrice := ![1.0, 1.0, 0.8, 1.0, 1.0, 1.0, 1.0]
  elecPrice_nonneg t := by fin_cases t <;> norm_num
  c2 := ![0.000404]
  c2_nonneg p := by fin_cases p; norm_num
  c1 := ![-0.07334]
  c0 := ![27.78]
  pumpCap := ![1800]
  pumpCap_nonneg p := by fin_cases p; norm_num
  uMin := ![750.00, 865.98, 1168.83, 979.59, 772.73, 909.09, 734.69]
  uMax := ![1125.00, 1608.25, 1948.05, 1469.39, 944.44, 1111.11, 1102.04]
  uMin_le_uMax t := by fin_cases t <;> norm_num
  ruleBound := 10000
  ruleBound_nonneg := by norm_num

/-- Nominal demand scenario `u^{nom} = (900, 1200, 1500, 1200, 850, 1000, 900)` for
`table4Instance`. -/
noncomputable def table4NominalScenario : EuclideanSpace ℝ (Fin 7) :=
  (WithLp.equiv 2 (Fin 7 → ℝ)).symm ![900, 1200, 1500, 1200, 850, 1000, 900]

/-- `table4NominalScenario` lies inside the uncertainty box `table4Instance.toProblem.U`. -/
theorem table4NominalScenario_mem_U : table4NominalScenario ∈ table4Instance.toProblem.U := by
  intro t
  fin_cases t <;>
    simp [table4NominalScenario, table4Instance, WaterPumpInstance.toProblem] <;> norm_num

/-- Explicit causal affine decision rule witness for `table4Instance` (`κ = 2`, `T = 7`),
adjusting pump flow at `t = 2, 3, 4, 5, 6` to lagged demand `u(t - 2)` via
`(900, 1200, 550 + u 0, u 1, u 2 - 150, 150 + u 3, u 4)` so that `0 ≤ x ≤ 1800`,
`4.5 ≤ h(t) ≤ 7`, and `5.0 ≤ h(7)` hold across `table4Instance.toProblem.U`. -/
noncomputable def table4WitnessRule : AffineDecisionRule (1 * 7) 7 where
  constPart := (WithLp.equiv 2 (Fin (1 * 7) → ℝ)).symm ![900, 1200, 550, 0, -150, 150, 0]
  linearPart := Matrix.of fun idx r ↦
    if idx.1 = r.1 + 2 then 1 else 0

private lemma table4WitnessRule_eval (u : EuclideanSpace ℝ (Fin 7)) :
    (table4WitnessRule.eval u (finProdFinEquiv (0, 0)) = 900) ∧
    (table4WitnessRule.eval u (finProdFinEquiv (0, 1)) = 1200) ∧
    (table4WitnessRule.eval u (finProdFinEquiv (0, 2)) = 550 + u 0) ∧
    (table4WitnessRule.eval u (finProdFinEquiv (0, 3)) = u 1) ∧
    (table4WitnessRule.eval u (finProdFinEquiv (0, 4)) = -150 + u 2) ∧
    (table4WitnessRule.eval u (finProdFinEquiv (0, 5)) = 150 + u 3) ∧
    (table4WitnessRule.eval u (finProdFinEquiv (0, 6)) = u 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [AffineDecisionRule.eval_apply, table4WitnessRule, WithLp.equiv_symm_apply,
      Matrix.of_apply, Fin.sum_univ_seven]
    norm_num [finProdFinEquiv]

private lemma tankLevel_fin7_succ (inst : WaterPumpInstance 1 7)
    (x : EuclideanSpace ℝ (Fin (1 * 7))) (u : EuclideanSpace ℝ (Fin 7)) :
    (inst.tankLevel x u 0 = inst.hInit + (1 / inst.tankArea) * (x (finProdFinEquiv (0, 0)) - u 0)) ∧
    (∀ t : Fin 6, inst.tankLevel x u t.succ =
      inst.tankLevel x u t.castSucc +
        (1 / inst.tankArea) * (x (finProdFinEquiv (0, t.succ)) - u t.succ)) := by
  constructor
  · simp only [WaterPumpInstance.tankLevel, Fin.sum_univ_one]
    have hfilt : Finset.univ.filter (· ≤ (0 : Fin 7)) = {0} := by decide
    rw [hfilt, Finset.sum_singleton]
  · intro t
    simp only [WaterPumpInstance.tankLevel, Fin.sum_univ_one]
    have hfilt : Finset.univ.filter (· ≤ t.succ) =
        insert t.succ (Finset.univ.filter (· ≤ t.castSucc)) := by
      revert t
      decide
    have hnot : t.succ ∉ Finset.univ.filter (· ≤ t.castSucc) := by
      simp [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
    rw [hfilt, Finset.sum_insert hnot]
    ring

private lemma table4_mem_U_coords (u : EuclideanSpace ℝ (Fin 7))
    (hu : u ∈ table4Instance.toProblem.U) :
    (750 ≤ u 0 ∧ u 0 ≤ 1125) ∧
    (865.98 ≤ u 1 ∧ u 1 ≤ 1608.25) ∧
    (1168.83 ≤ u 2 ∧ u 2 ≤ 1948.05) ∧
    (979.59 ≤ u 3 ∧ u 3 ≤ 1469.39) ∧
    (772.73 ≤ u 4 ∧ u 4 ≤ 944.44) ∧
    (909.09 ≤ u 5 ∧ u 5 ≤ 1111.11) ∧
    (734.69 ≤ u 6 ∧ u 6 ≤ 1102.04) := by
  have hu_box : ∀ t : Fin 7, table4Instance.uMin t ≤ u t ∧ u t ≤ table4Instance.uMax t := by
    simpa [WaterPumpInstance.toProblem, AdjustableMinMaxRegretProblem.mem_U_iff] using hu
  have c0 := hu_box 0
  have c1 := hu_box 1
  have c2 := hu_box 2
  have c3 := hu_box 3
  have c4 := hu_box 4
  have c5 := hu_box 5
  have c6 := hu_box 6
  simp only [table4Instance, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at c0 c1 c2 c3 c4 c5 c6
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

private lemma table4WitnessRule_mem_flowBox (u : EuclideanSpace ℝ (Fin 7))
    (hu : u ∈ table4Instance.toProblem.U) :
    table4WitnessRule.eval u ∈ table4Instance.flowBox := by
  obtain ⟨h0, h1, h2, h3, h4, _, _⟩ := table4_mem_U_coords u hu
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := table4WitnessRule_eval u
  intro p t
  fin_cases p
  change 0 ≤ table4WitnessRule.eval u (finProdFinEquiv (0, t)) ∧
    table4WitnessRule.eval u (finProdFinEquiv (0, t)) ≤ 1800
  fin_cases t <;> simp only [Fin.reduceFinMk]
  · rw [e0]; norm_num
  · rw [e1]; norm_num
  · rw [e2]; constructor <;> linarith
  · rw [e3]; constructor <;> linarith
  · rw [e4]; constructor <;> linarith
  · rw [e5]; constructor <;> linarith
  · rw [e6]; constructor <;> linarith

private lemma table4WitnessRule_causal :
    ∀ p t r, t.1 < r.1 + table4Instance.kappa →
      table4WitnessRule.linearPart (finProdFinEquiv (p, t)) r = 0 := by
  intro p t r hlt
  fin_cases p
  dsimp [table4WitnessRule, table4Instance, finProdFinEquiv] at hlt ⊢
  exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- Nonemptiness of the semi-infinite feasible set `table4Instance.toProblem.feasibleSet`,
witnessed by `table4WitnessRule` respecting causal lag `κ = 2` on `table4Instance.toProblem.U`. -/
theorem table4_feasibleSet_nonempty : table4Instance.toProblem.feasibleSet.Nonempty := by
  refine ⟨table4WitnessRule, ⟨⟨?_, table4WitnessRule_causal,
    fun u hu ↦ table4WitnessRule_mem_flowBox u hu⟩, ?_⟩⟩
  · intro i j
    dsimp [table4WitnessRule, table4Instance]
    split_ifs <;> norm_num
  · intro u hu
    rw [AdjustableMinMaxRegretProblem.isFeasibleAt_iff]
    have hlow := (table4Instance.lowerLevelFeasible_toProblem_iff (by norm_num)
      (table4WitnessRule.eval u) u).mpr
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := table4_mem_U_coords u hu
    obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := table4WitnessRule_eval u
    obtain ⟨ht0, hsucc⟩ := tankLevel_fin7_succ table4Instance (table4WitnessRule.eval u) u
    have ht1 : table4Instance.tankLevel (table4WitnessRule.eval u) u 1 =
        table4Instance.tankLevel (table4WitnessRule.eval u) u 0 +
          (1 / table4Instance.tankArea) *
            ((table4WitnessRule.eval u) (finProdFinEquiv (0, 1)) - u 1) := hsucc 0
    have ht2 : table4Instance.tankLevel (table4WitnessRule.eval u) u 2 =
        table4Instance.tankLevel (table4WitnessRule.eval u) u 1 +
          (1 / table4Instance.tankArea) *
            ((table4WitnessRule.eval u) (finProdFinEquiv (0, 2)) - u 2) := hsucc 1
    have ht3 : table4Instance.tankLevel (table4WitnessRule.eval u) u 3 =
        table4Instance.tankLevel (table4WitnessRule.eval u) u 2 +
          (1 / table4Instance.tankArea) *
            ((table4WitnessRule.eval u) (finProdFinEquiv (0, 3)) - u 3) := hsucc 2
    have ht4 : table4Instance.tankLevel (table4WitnessRule.eval u) u 4 =
        table4Instance.tankLevel (table4WitnessRule.eval u) u 3 +
          (1 / table4Instance.tankArea) *
            ((table4WitnessRule.eval u) (finProdFinEquiv (0, 4)) - u 4) := hsucc 3
    have ht5 : table4Instance.tankLevel (table4WitnessRule.eval u) u 5 =
        table4Instance.tankLevel (table4WitnessRule.eval u) u 4 +
          (1 / table4Instance.tankArea) *
            ((table4WitnessRule.eval u) (finProdFinEquiv (0, 5)) - u 5) := hsucc 4
    have ht6 : table4Instance.tankLevel (table4WitnessRule.eval u) u 6 =
        table4Instance.tankLevel (table4WitnessRule.eval u) u 5 +
          (1 / table4Instance.tankArea) *
            ((table4WitnessRule.eval u) (finProdFinEquiv (0, 6)) - u 6) := hsucc 5
    have hv0 : table4Instance.tankLevel (table4WitnessRule.eval u) u 0 =
        5.5 + (1 / 1400) * (900 - u 0) := by rw [ht0, e0]; rfl
    have hv1 : table4Instance.tankLevel (table4WitnessRule.eval u) u 1 =
        5.5 + (1 / 1400) * (2100 - u 0 - u 1) := by rw [ht1, hv0, e1]; dsimp [table4Instance]; ring
    have hv2 : table4Instance.tankLevel (table4WitnessRule.eval u) u 2 =
        5.5 + (1 / 1400) * (2650 - u 1 - u 2) := by rw [ht2, hv1, e2]; dsimp [table4Instance]; ring
    have hv3 : table4Instance.tankLevel (table4WitnessRule.eval u) u 3 =
        5.5 + (1 / 1400) * (2650 - u 2 - u 3) := by rw [ht3, hv2, e3]; dsimp [table4Instance]; ring
    have hv4 : table4Instance.tankLevel (table4WitnessRule.eval u) u 4 =
        5.5 + (1 / 1400) * (2500 - u 3 - u 4) := by rw [ht4, hv3, e4]; dsimp [table4Instance]; ring
    have hv5 : table4Instance.tankLevel (table4WitnessRule.eval u) u 5 =
        5.5 + (1 / 1400) * (2650 - u 4 - u 5) := by rw [ht5, hv4, e5]; dsimp [table4Instance]; ring
    have hv6 : table4Instance.tankLevel (table4WitnessRule.eval u) u 6 =
        5.5 + (1 / 1400) * (2650 - u 5 - u 6) := by rw [ht6, hv5, e6]; dsimp [table4Instance]; ring
    have htank : ∀ t : Fin 7, table4Instance.hMin ≤
        table4Instance.tankLevel (table4WitnessRule.eval u) u t ∧
        table4Instance.tankLevel (table4WitnessRule.eval u) u t ≤ table4Instance.hMax := by
      intro t
      change (4.5 : ℝ) ≤ table4Instance.tankLevel (table4WitnessRule.eval u) u t ∧
        table4Instance.tankLevel (table4WitnessRule.eval u) u t ≤ 7
      fin_cases t <;> simp only [Fin.reduceFinMk]
      · rw [hv0]; constructor <;> linarith
      · rw [hv1]; constructor <;> linarith
      · rw [hv2]; constructor <;> linarith
      · rw [hv3]; constructor <;> linarith
      · rw [hv4]; constructor <;> linarith
      · rw [hv5]; constructor <;> linarith
      · rw [hv6]; constructor <;> linarith
    have hend : table4Instance.hMinT ≤
        table4Instance.tankLevel (table4WitnessRule.eval u) u ⟨6, by norm_num⟩ := by
      dsimp [table4Instance]
      change (5 : ℝ) ≤ table4Instance.tankLevel (table4WitnessRule.eval u) u 6
      rw [hv6]; linarith
    exact (table4Instance.toProblem.mem_lowerLevelFeasible_iff.mp
      (hlow ⟨table4WitnessRule_mem_flowBox u hu, htank, hend⟩)).2

/-- Every scenario in `table4Instance.toProblem.U` has a nonempty lower-level feasible set. -/
theorem table4_lowerLevelFeasible_nonempty :
    ∀ u ∈ table4Instance.toProblem.U, (table4Instance.toProblem.lowerLevelFeasible u).Nonempty := by
  obtain ⟨π, hπ⟩ := table4_feasibleSet_nonempty
  intro u hu
  exact ⟨π.eval u, table4Instance.toProblem.eval_mem_lowerLevelFeasible (hπ.1.2.2 u hu)
    (hπ.2 u hu)⟩

/-- Relative percentage differences between the reported adjustable robust and min-max-regret
objective values `(616.962, 616.9629)` for worst-case cost, `(433.1376, 430.8811)` for nominal
cost, and `(249.2559, 227.2854)` for maximal regret on the three-period benchmark. -/
theorem table3_relative_comparison :
    |((616.9629 : ℝ) - 616.962) / 616.962 * 100 - 0.0001| < 0.0001 ∧
      |((433.1376 : ℝ) - 430.8811) / 430.8811 * 100 - 0.52369| < 0.0001 ∧
      |((249.2559 : ℝ) - 227.2854) / 227.2854 * 100 - 9.6665| < 0.0001 := by
  norm_num

/-- For nominal-cost values `adjNom = 433.1376` and `mmrNom = 430.8811`, the relative percentage
excess `(adjNom - mmrNom) / mmrNom * 100` lies strictly between `0.5236` and `0.5238`, and differs
from `5.2369` by more than `4.7`. -/
theorem table3_nominal_percentage_discrepancy :
    let adjNom : ℝ := 433.1376
    let mmrNom : ℝ := 430.8811
    let pct : ℝ := (adjNom - mmrNom) / mmrNom * 100
    0.5236 < pct ∧ pct < 0.5238 ∧ |pct - 5.2369| > 4.7 := by
  norm_num

/-- Relative percentage differences between the reported adjustable robust and min-max-regret
objective values `(3708.5053, 3717.1894)` for worst-case cost, `(2752.0929, 2581.0971)` for nominal
cost, and `(837.8284, 496.0199)` for maximal regret on the seven-period benchmark. -/
theorem table5_relative_comparison :
    |((3717.1894 : ℝ) - 3708.5053) / 3708.5053 * 100 - 0.23| < 0.01 ∧
      |((2752.0929 : ℝ) - 2581.0971) / 2581.0971 * 100 - 6.62| < 0.01 ∧
      |((837.8284 : ℝ) - 496.0199) / 496.0199 * 100 - 68.91| < 0.01 := by
  norm_num

/-! ### 3. End-to-End Instantiations on the Water-Pump Benchmarks -/

/-- Continuity of the lower-level optimal value mapping `inst.toProblem.optimalValue` on
`inst.toProblem.U` for any `WaterPumpInstance` with nonempty lower-level feasible sets. -/
theorem WaterPumpInstance.continuousOn_optimalValue_toProblem {P T : ℕ}
    (inst : WaterPumpInstance P T)
    (hF_ne : ∀ u ∈ inst.toProblem.U, (inst.toProblem.lowerLevelFeasible u).Nonempty) :
    ContinuousOn inst.toProblem.optimalValue inst.toProblem.U :=
  inst.toProblem.continuousOn_optimalValue_of_convex
    inst.isCompact_flowBox inst.convex_flowBox inst.continuous_pumpObjective.continuousOn hF_ne

/-- For any `WaterPumpInstance` with nonempty `inst.toProblem.feasibleSet`, both an adjustable
robust optimal policy and a global min-max-regret optimal policy exist, attain
`adjustableOptimalCost` and `globalOptimalRegret` respectively, and satisfy the ex-post trade-off
`worstCaseCost πAR ≤ worstCaseCost πMMR` and `maxRegret πMMR ≤ maxRegret πAR`. -/
theorem WaterPumpInstance.worstCaseCost_and_maxRegret_comparison {P T : ℕ}
    (inst : WaterPumpInstance P T)
    (hne : inst.toProblem.feasibleSet.Nonempty) :
    (∃ πAR, inst.toProblem.IsAdjustableRobustOptimal πAR) ∧
      (∃ πMMR, inst.toProblem.IsGlobalOptimal πMMR) ∧
      ∀ πAR πMMR,
        inst.toProblem.IsAdjustableRobustOptimal πAR →
        inst.toProblem.IsGlobalOptimal πMMR →
        inst.toProblem.worstCaseCost πAR = inst.toProblem.adjustableOptimalCost ∧
          inst.toProblem.maxRegret πMMR = inst.toProblem.globalOptimalRegret ∧
          inst.toProblem.worstCaseCost πAR ≤ inst.toProblem.worstCaseCost πMMR ∧
          inst.toProblem.maxRegret πMMR ≤ inst.toProblem.maxRegret πAR := by
  have hmap : ∀ π ∈ inst.toProblem.XPi, ∀ u ∈ inst.toProblem.U, π.eval u ∈ inst.toProblem.X :=
    fun _ hπ u hu ↦ hπ.2.2 u hu
  refine ⟨inst.toProblem.exists_isAdjustableRobustOptimal
      inst.uMin_le_uMax inst.isCompact_causalXPi inst.continuous_pumpObjective.continuousOn
      hmap hne,
    inst.toProblem.exists_isGlobalOptimal_of_convex
      inst.uMin_le_uMax inst.isCompact_flowBox inst.convex_flowBox inst.isCompact_causalXPi
      inst.continuous_pumpObjective.continuousOn hmap hne,
    fun πAR πMMR hAR hMMR ↦
      ⟨inst.toProblem.worstCaseCost_eq_adjustableOptimalCost
          inst.uMin_le_uMax inst.isCompact_causalXPi inst.continuous_pumpObjective.continuousOn
          hmap hAR,
        (inst.toProblem.globalOptimalRegret_eq_of_isGlobalOptimal hMMR).symm,
        inst.toProblem.worstCaseCost_le_and_maxRegret_le hAR hMMR⟩⟩

/-- Existence of a global optimal adjustable min-max-regret policy for `table2Instance`. -/
theorem table2_exists_isGlobalOptimal :
    ∃ π, table2Instance.toProblem.IsGlobalOptimal π :=
  (table2Instance.worstCaseCost_and_maxRegret_comparison table2_feasibleSet_nonempty).2.1

/-- Existence of an adjustable robust worst-case cost optimal policy for `table2Instance`. -/
theorem table2_exists_isAdjustableRobustOptimal :
    ∃ π, table2Instance.toProblem.IsAdjustableRobustOptimal π :=
  (table2Instance.worstCaseCost_and_maxRegret_comparison table2_feasibleSet_nonempty).1

/-- Unconditional existence of an infinite adaptive three-stage execution trace with finite
discretizations on `table2Instance` starting from `{table2NominalScenario}`. -/
theorem table2_exists_isThreeStageTrace :
    ∃ Udot πSeq uFeas uSeq,
      Udot 0 = {table2NominalScenario} ∧
        (∀ k, (Udot k).Finite) ∧
        table2Instance.toProblem.IsThreeStageTrace Udot πSeq uFeas uSeq := by
  obtain ⟨Udot, πSeq, uFeas, uSeq, h0, hfin, _, htrace⟩ :=
    table2Instance.toProblem.exists_isThreeStageTrace_of_finite
      table2Instance.uMin_le_uMax table2Instance.isCompact_flowBox
      table2Instance.convex_flowBox table2Instance.isCompact_causalXPi
      table2Instance.continuous_pumpObjective.continuousOn
      (fun _ hπ u hu ↦ hπ.2.2 u hu) table2_feasibleSet_nonempty
      (Set.singleton_nonempty table2NominalScenario)
      (Set.finite_singleton table2NominalScenario)
      (Set.singleton_subset_iff.mpr table2NominalScenario_mem_U)
  exact ⟨Udot, πSeq, uFeas, uSeq, h0, hfin, htrace⟩

/-- Finite `ε`-termination with `|globalOptimalRegret - discretizedOptimalRegret (Udot k)| < ε`,
existence of a topological cluster point in `XPi`, and global optimality of every cluster point for
any three-stage execution trace on `table2Instance`. -/
theorem table2_threeStage_convergence
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin 3))}
    {πSeq : ℕ → AffineDecisionRule (2 * 3) 3}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin 3)}
    (htrace : table2Instance.toProblem.IsThreeStageTrace Udot πSeq uFeas uSeq)
    {ε : ℝ} (hε : 0 < ε) :
    (∃ k : ℕ,
      table2Instance.toProblem.SatisfiesFeasibilityCriterion (πSeq k) (uFeas k) ∧
        table2Instance.toProblem.SatisfiesEpsTerminationCriterion (Udot k) (πSeq k) (uSeq k) ε ∧
        |table2Instance.toProblem.globalOptimalRegret -
          table2Instance.toProblem.discretizedOptimalRegret (Udot k)| < ε) ∧
      (∃ πHat ∈ table2Instance.toProblem.XPi, MapClusterPt πHat Filter.atTop πSeq) ∧
      (∀ πHat, MapClusterPt πHat Filter.atTop πSeq →
        table2Instance.toProblem.IsGlobalOptimal πHat) :=
  ⟨table2Instance.toProblem.finite_termination_of_convex
      table2Instance.uMin_le_uMax table2Instance.isCompact_flowBox
      table2Instance.convex_flowBox table2Instance.isCompact_causalXPi
      table2Instance.continuous_pumpObjective.continuousOn
      (fun _ hπ u hu ↦ hπ.2.2 u hu) table2_lowerLevelFeasible_nonempty htrace hε,
    table2Instance.toProblem.convergence_threeStage_of_convex
      table2Instance.uMin_le_uMax table2Instance.isCompact_flowBox
      table2Instance.convex_flowBox table2Instance.isCompact_causalXPi
      table2Instance.continuous_pumpObjective.continuousOn
      (fun _ hπ u hu ↦ hπ.2.2 u hu) table2_lowerLevelFeasible_nonempty htrace⟩

/-- Existence of a global optimal adjustable min-max-regret policy for `table4Instance`. -/
theorem table4_exists_isGlobalOptimal :
    ∃ π, table4Instance.toProblem.IsGlobalOptimal π :=
  (table4Instance.worstCaseCost_and_maxRegret_comparison table4_feasibleSet_nonempty).2.1

/-- Existence of an adjustable robust worst-case cost optimal policy for `table4Instance`. -/
theorem table4_exists_isAdjustableRobustOptimal :
    ∃ π, table4Instance.toProblem.IsAdjustableRobustOptimal π :=
  (table4Instance.worstCaseCost_and_maxRegret_comparison table4_feasibleSet_nonempty).1

/-- Unconditional existence of an infinite adaptive three-stage execution trace with finite
discretizations on `table4Instance` starting from `{table4NominalScenario}`. -/
theorem table4_exists_isThreeStageTrace :
    ∃ Udot πSeq uFeas uSeq,
      Udot 0 = {table4NominalScenario} ∧
        (∀ k, (Udot k).Finite) ∧
        table4Instance.toProblem.IsThreeStageTrace Udot πSeq uFeas uSeq := by
  obtain ⟨Udot, πSeq, uFeas, uSeq, h0, hfin, _, htrace⟩ :=
    table4Instance.toProblem.exists_isThreeStageTrace_of_finite
      table4Instance.uMin_le_uMax table4Instance.isCompact_flowBox
      table4Instance.convex_flowBox table4Instance.isCompact_causalXPi
      table4Instance.continuous_pumpObjective.continuousOn
      (fun _ hπ u hu ↦ hπ.2.2 u hu) table4_feasibleSet_nonempty
      (Set.singleton_nonempty table4NominalScenario)
      (Set.finite_singleton table4NominalScenario)
      (Set.singleton_subset_iff.mpr table4NominalScenario_mem_U)
  exact ⟨Udot, πSeq, uFeas, uSeq, h0, hfin, htrace⟩

/-- Finite `ε`-termination with `|globalOptimalRegret - discretizedOptimalRegret (Udot k)| < ε`,
existence of a topological cluster point in `XPi`, and global optimality of every cluster point for
any three-stage execution trace on `table4Instance`. -/
theorem table4_threeStage_convergence
    {Udot : ℕ → Set (EuclideanSpace ℝ (Fin 7))}
    {πSeq : ℕ → AffineDecisionRule (1 * 7) 7}
    {uFeas uSeq : ℕ → EuclideanSpace ℝ (Fin 7)}
    (htrace : table4Instance.toProblem.IsThreeStageTrace Udot πSeq uFeas uSeq)
    {ε : ℝ} (hε : 0 < ε) :
    (∃ k : ℕ,
      table4Instance.toProblem.SatisfiesFeasibilityCriterion (πSeq k) (uFeas k) ∧
        table4Instance.toProblem.SatisfiesEpsTerminationCriterion (Udot k) (πSeq k) (uSeq k) ε ∧
        |table4Instance.toProblem.globalOptimalRegret -
          table4Instance.toProblem.discretizedOptimalRegret (Udot k)| < ε) ∧
      (∃ πHat ∈ table4Instance.toProblem.XPi, MapClusterPt πHat Filter.atTop πSeq) ∧
      (∀ πHat, MapClusterPt πHat Filter.atTop πSeq →
        table4Instance.toProblem.IsGlobalOptimal πHat) :=
  ⟨table4Instance.toProblem.finite_termination_of_convex
      table4Instance.uMin_le_uMax table4Instance.isCompact_flowBox
      table4Instance.convex_flowBox table4Instance.isCompact_causalXPi
      table4Instance.continuous_pumpObjective.continuousOn
      (fun _ hπ u hu ↦ hπ.2.2 u hu) table4_lowerLevelFeasible_nonempty htrace hε,
    table4Instance.toProblem.convergence_threeStage_of_convex
      table4Instance.uMin_le_uMax table4Instance.isCompact_flowBox
      table4Instance.convex_flowBox table4Instance.isCompact_causalXPi
      table4Instance.continuous_pumpObjective.continuousOn
      (fun _ hπ u hu ↦ hπ.2.2 u hu) table4_lowerLevelFeasible_nonempty htrace⟩

end Benchmarks

end Papers.arxiv_2411_19174
