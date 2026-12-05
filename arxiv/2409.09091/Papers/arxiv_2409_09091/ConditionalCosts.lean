module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Lindskog, Mario V. Wüthrich, "Claims
   processing and costs under capacity constraints", arXiv:2409.09091 (v1),
   https://arxiv.org/abs/2409.09091. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2409_09091.RunoffExpectationsG
public import Papers.arxiv_2409_09091.StationaryAndCosts

import TauCeti.Probability.Independence.CondExp

/-!
# Unconditional and Conditional Cost Optimization under Capacity Ratios

This module formalizes Section 8 of Lindskog and Wüthrich (`arXiv:2409.09091v1`) under standard
Lean axioms:

- **Section 8.1**: `etaLinearPeriodCost`, `etaInflatedPeriodCost`, convexity in $\eta > 1$
  (`convexOn_etaLinearPeriodCost_dg1`), the `P`-series form (`etaInflatedPeriodCost_eq_tsum_P`),
  and the cell-backlog expansions `integral_B_eq_sum_uncondBacklogFactorExp` and
  `integral_B_eq_sum_condBacklogFactorExp_stationary`.
- **Section 8.2**: `runoffExpectationMatrix` ($M \in \mathbb{R}^{(T+J+1) \times (T+1)}$), its
  column sums (`sum_runoffExpectationMatrix_col_zero`, `sum_runoffExpectationMatrix_col_succ`,
  `sum_runoffExpectationMatrix_future`, `sum_runoffExpectationMatrix_future_condExp`), occurrence
  backlog aggregations (`sum_cond_backlog_term3`, `sum_cond_backlog_term2`,
  `sum_cond_backlog_term1`, `sum_cond_backlog_term1_window`), `condTotalLinearCost`, and the
  zero-initial-backlog simplification `condTotalLinearCost_of_backlog_zero`.

## Source correspondence

- `Backlog_v5.tex:1091-1105` (`\eqref{linear case}`, `\eqref{inflating cost case}`,
  `\eqref{expected backlogs per accident year}`): Section 8.1 declarations.
- `Backlog_v5.tex:1193-1215` (`\eqref{runoff matrix}`): `runoffExpectationMatrix` and column-sum
  theorems.
- `Backlog_v5.tex:1227-1262`: `sum_cond_backlog_term3`, `sum_cond_backlog_term2`,
  `sum_cond_backlog_term1`, `sum_cond_backlog_term1_window`.
- `Backlog_v5.tex:1269-1295` (`\eqref{general linear cost formula}`, `\eqref{the next backlog}`):
  `condTotalLinearCost`, `condTotalLinearCost_eq_agg`, `backlogAgg_add_one_of_backlog_zero`,
  `condTotalLinearCost_of_backlog_zero`.

Note: in `Backlog_v5.tex:1249` and `1277-1278`, the inner lag index `k` in Term 1 runs over
`1, ..., T` (giving `\sum_{m=1}^T \sum_{k=0}^{T-m}`), whereas the Terms 2 and 3 sums at `1228`
and `1239` and reported claims at `1213` use `k = 0, ..., T - 1`. Both `sum_cond_backlog_term1` and
the `range T` window variant `sum_cond_backlog_term1_window` are formalized.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_09091

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

/-! ### Section 8.1: Unconditional Cost Optimization in the Capacity Ratio -/

section UnconditionalCostEta

/-- Linearly delay-adjusted period cost parameterized by the capacity ratio `η`
(`c = η * μ_tot`). -/
def etaLinearPeriodCost (κ_g κ_b κ_c μ_tot E_B η : ℝ) : ℝ :=
  linearPeriodCost κ_g κ_b κ_c μ_tot E_B (η * μ_tot)

/-- Unapplied definitional equation for `etaLinearPeriodCost`. -/
theorem etaLinearPeriodCost_def :
    etaLinearPeriodCost = fun κ_g κ_b κ_c μ_tot E_B η ↦
      linearPeriodCost κ_g κ_b κ_c μ_tot E_B (η * μ_tot) := by rfl

/-- Pointwise evaluation of `etaLinearPeriodCost`. -/
@[simp, grind =]
theorem etaLinearPeriodCost_apply (κ_g κ_b κ_c μ_tot E_B η : ℝ) :
    etaLinearPeriodCost κ_g κ_b κ_c μ_tot E_B η =
      linearPeriodCost κ_g κ_b κ_c μ_tot E_B (η * μ_tot) := by rfl

/-- Expanded excess-capacity expression for `etaLinearPeriodCost`. -/
theorem etaLinearPeriodCost_eq (κ_g κ_b κ_c μ_tot E_B η : ℝ) :
    etaLinearPeriodCost κ_g κ_b κ_c μ_tot E_B η =
      κ_g * μ_tot + κ_b * E_B + κ_c * ((η - 1) * μ_tot) := by
  rw [etaLinearPeriodCost_apply, linearPeriodCost_apply]; ring

/-- Convexity of the stationary `D/G/1` linear period cost in the capacity ratio `η > 1`. -/
theorem convexOn_etaLinearPeriodCost_dg1 {μR : Measure ℝ} [IsProbabilityMeasure μR]
    (hR2 : MemLp id 2 μR) (hpos : 0 < ∫ r, r ∂μR) (κ_g κ_b κ_c : ℝ) (hκb : 0 ≤ κ_b) :
    ConvexOn ℝ (Set.Ioi (1 : ℝ)) fun η : ℝ ↦
      etaLinearPeriodCost κ_g κ_b κ_c (∫ r, r ∂μR)
        (∫ w, w ∂(lindleyStationaryMeasure (μR.map (fun r ↦ r - η * ∫ r, r ∂μR)))) η := by
  have hbase := convexOn_linearPeriodCost_dg1 hR2 κ_g κ_b κ_c hκb
  refine ⟨convex_Ioi (1 : ℝ), fun η₁ hη₁ η₂ hη₂ a b ha hb hab ↦ ?_⟩
  have h1 : ∫ r, r ∂μR < η₁ * ∫ r, r ∂μR := by nlinarith [Set.mem_Ioi.mp hη₁]
  have h2 : ∫ r, r ∂μR < η₂ * ∫ r, r ∂μR := by nlinarith [Set.mem_Ioi.mp hη₂]
  have hconv := hbase.2 h1 h2 ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  rw [show a * (η₁ * ∫ r, r ∂μR) + b * (η₂ * ∫ r, r ∂μR) =
    (a * η₁ + b * η₂) * ∫ r, r ∂μR by ring] at hconv
  simpa only [etaLinearPeriodCost_apply] using hconv

/-- Delay-inflated period cost parameterized by the capacity ratio `η` (`c = η * μ_tot`). -/
def etaInflatedPeriodCost (κ_g lam_b κ_c μ_tot η : ℝ) (B_exp R_exp : ℕ → ℝ) : ℝ :=
  inflatedPeriodCost κ_g lam_b κ_c μ_tot (η * μ_tot) B_exp R_exp

/-- Unapplied definitional equation for `etaInflatedPeriodCost`. -/
theorem etaInflatedPeriodCost_def :
    etaInflatedPeriodCost = fun κ_g lam_b κ_c μ_tot η B_exp R_exp ↦
      inflatedPeriodCost κ_g lam_b κ_c μ_tot (η * μ_tot) B_exp R_exp := by rfl

/-- Pointwise evaluation of `etaInflatedPeriodCost`. -/
@[simp, grind =]
theorem etaInflatedPeriodCost_apply (κ_g lam_b κ_c μ_tot η : ℝ) (B_exp R_exp : ℕ → ℝ) :
    etaInflatedPeriodCost κ_g lam_b κ_c μ_tot η B_exp R_exp =
      inflatedPeriodCost κ_g lam_b κ_c μ_tot (η * μ_tot) B_exp R_exp := by rfl

/-- Under `IsClaimsRunoff` and `IsStationaryClaimsRunoff`, the delay-inflated processed cost with
excess capacity `(η - 1) * μ` equals `etaInflatedPeriodCost`. -/
theorem IsStationaryClaimsRunoff.etaInflatedPeriodCost_eq_tsum_P {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {i₀ : ℤ} {J : ℕ} {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ} {μ_dev : ℕ → ℝ}
    (hAx : IsClaimsRunoff i₀ J B R P C) (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    (κ_g lam_b κ_c η : ℝ) (i : ℤ) :
    κ_g * (∑' j : ℕ, lam_b ^ j * ∫ ω, P i j ω ∂μ) +
        κ_c * ((η - 1) * totalExpectedReported J μ_dev) =
      etaInflatedPeriodCost κ_g lam_b κ_c (totalExpectedReported J μ_dev) η
        (fun j ↦ ∫ ω, B i j ω ∂μ) (fun j ↦ ∫ ω, R i j ω ∂μ) := by
  rw [etaInflatedPeriodCost_apply, show (η - 1) * totalExpectedReported J μ_dev =
    η * totalExpectedReported J μ_dev - totalExpectedReported J μ_dev by ring]
  exact hStat.inflatedPeriodCost_eq_tsum_P hAx κ_g lam_b κ_c (totalExpectedReported J μ_dev)
    (η * totalExpectedReported J μ_dev) i

/-- Unconditional expected cell backlog `E[B_{i,j}]` expressed in terms of
`uncondBacklogFactorExp` ($g_{j-k}$). -/
theorem integral_B_eq_sum_uncondBacklogFactorExp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {i₀ : ℤ} {J : ℕ} {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ}
    {μ_dev : ℕ → ℝ} (hAx : IsClaimsRunoff i₀ J B R P C)
    (hProc : IsBacklogFirstSharing μ i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {i : ℤ} (hi : i₀ + (J : ℤ) ≤ i) (j : ℕ) :
    ∫ ω, B i j ω ∂μ =
      ∑ k ∈ Finset.Icc 1 (min j (J + 1)),
        (μ_dev (k - 1) / totalExpectedReported J μ_dev) *
          uncondBacklogFactorExp μ i₀ J B R C (i + (k : ℤ) - 1) (j - k) := by
  rw [thm_uncond_backlog_exp hAx hProc hStat hi j]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk; rw [uncondBacklogFactorExp_apply]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; congr 1
  refine Finset.prod_nbij' (fun l ↦ l - k + 1) (fun r ↦ k + r - 1)
    (fun l hl ↦ by rw [Finset.mem_Ico] at hl; rw [Finset.mem_Icc]; omega)
    (fun r hr ↦ by rw [Finset.mem_Icc] at hr; rw [Finset.mem_Ico]; omega)
    (fun l hl ↦ by rw [Finset.mem_Ico] at hl; omega)
    (fun r hr ↦ by rw [Finset.mem_Icc] at hr; omega) fun l hl ↦ ?_
  rw [Finset.mem_Ico] at hl
  rw [show i + (l : ℤ) = i + (k : ℤ) - 1 + ((l - k + 1 : ℕ) : ℤ) by omega]

/-- Stationary expected cell backlog `E[B_{i,j}]` expressed via `condBacklogFactorExp`
integrated against the stationary Lindley backlog measure `π` for capacity `c = η * μ`. -/
theorem integral_B_eq_sum_condBacklogFactorExp_stationary {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {i₀ : ℤ} {J : ℕ} {B R P : ℤ → ℕ → Ω → ℝ}
    {C : ℤ → Ω → ℝ} {μ_dev : ℕ → ℝ} (hAx : IsClaimsRunoff i₀ J B R P C)
    (hProc : IsBacklogFirstSharing μ i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    {η : ℝ} (hC : ∀ t ω, C t ω = η * totalExpectedReported J μ_dev)
    {i : ℤ} (hi : i₀ + (J : ℤ) < i) (j : ℕ)
    (hStatB : ∀ t, i ≤ t → HasLaw (backlogAgg i₀ B t)
      (lindleyStationaryMeasure ((μ.map (reportedAgg J R (i₀ + (J : ℤ)))).map
        (fun r ↦ r - η * totalExpectedReported J μ_dev))) μ) :
    let μR := μ.map (reportedAgg J R (i₀ + (J : ℤ)))
    let π := lindleyStationaryMeasure (μR.map (fun r ↦ r - η * totalExpectedReported J μ_dev))
    ∫ ω, B i j ω ∂μ =
      ∑ k ∈ Finset.Icc 1 (min j (J + 1)),
        (μ_dev (k - 1) / totalExpectedReported J μ_dev) *
          ∫ w, condBacklogFactorExp μR w (η * totalExpectedReported J μ_dev) (j - k) ∂π := by
  intro μR π
  rw [integral_B_eq_sum_uncondBacklogFactorExp hAx hProc hStat (by omega) j]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [stationary_uncondBacklogFactorExp_eq_integral hAx hStat hC (by omega) (j - k)
    (hStatB _ (by omega))]

end UnconditionalCostEta

/-! ### Section 8.2: Runoff Expectation Matrix and Conditional Cost Aggregation -/

section ConditionalCostMatrix

/-- Conditional runoff expectation matrix `M ∈ ℝ^{(T+J+1) × (T+1)}` with rows indexed by
occurrence periods `τ - J, ..., τ + T` and columns indexed by calendar periods `τ, ..., τ + T`. -/
def runoffExpectationMatrix {Ω : Type*} (J T : ℕ) (R : ℤ → ℕ → Ω → ℝ) (μ_dev : ℕ → ℝ)
    (τ : ℤ) (ω : Ω) : Matrix (Fin (T + J + 1)) (Fin (T + 1)) ℝ :=
  Matrix.of fun r c ↦
    if c.val = 0 then
      if r.val ≤ J then R (τ - (J : ℤ) + (r.val : ℤ)) (J - r.val) ω else 0
    else
      if c.val ≤ r.val ∧ r.val ≤ c.val + J then μ_dev (c.val + J - r.val) else 0

/-- Unapplied definitional equation for `runoffExpectationMatrix`. -/
theorem runoffExpectationMatrix_def {Ω : Type*} (J T : ℕ) (R : ℤ → ℕ → Ω → ℝ)
    (μ_dev : ℕ → ℝ) (τ : ℤ) (ω : Ω) :
    runoffExpectationMatrix J T R μ_dev τ ω =
      Matrix.of fun r c ↦
        if c.val = 0 then
          if r.val ≤ J then R (τ - (J : ℤ) + (r.val : ℤ)) (J - r.val) ω else 0
        else
          if c.val ≤ r.val ∧ r.val ≤ c.val + J then μ_dev (c.val + J - r.val) else 0 := by rfl

/-- Entrywise evaluation of `runoffExpectationMatrix`. -/
@[simp, grind =]
theorem runoffExpectationMatrix_apply {Ω : Type*} (J T : ℕ) (R : ℤ → ℕ → Ω → ℝ)
    (μ_dev : ℕ → ℝ) (τ : ℤ) (ω : Ω) (r : Fin (T + J + 1)) (c : Fin (T + 1)) :
    runoffExpectationMatrix J T R μ_dev τ ω r c =
      if c.val = 0 then
        if r.val ≤ J then R (τ - (J : ℤ) + (r.val : ℤ)) (J - r.val) ω else 0
      else
        if c.val ≤ r.val ∧ r.val ≤ c.val + J then μ_dev (c.val + J - r.val) else 0 := by rfl

/-- Column `0` of `runoffExpectationMatrix` sums to period-`τ` aggregate reported claims. -/
theorem sum_runoffExpectationMatrix_col_zero {Ω : Type*} (J T : ℕ) (R : ℤ → ℕ → Ω → ℝ)
    (μ_dev : ℕ → ℝ) (τ : ℤ) (ω : Ω) :
    ∑ r : Fin (T + J + 1), runoffExpectationMatrix J T R μ_dev τ ω r 0 =
      reportedAgg J R τ ω := by
  simp only [runoffExpectationMatrix_apply, Fin.val_zero, ↓reduceIte]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun r : Fin (T + J + 1) ↦ r.val ≤ J)]
  have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin (T + J + 1) ↦ ¬ r.val ≤ J),
      (if r.val ≤ J then R (τ - (J : ℤ) + (r.val : ℤ)) (J - r.val) ω else 0) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hr).2
  rw [hzero, add_zero, reportedAgg_apply]
  refine Finset.sum_nbij' (fun r ↦ J - r.val) (fun j ↦ ⟨J - j, by omega⟩)
    (fun r hr ↦ by rw [Finset.mem_filter] at hr; rw [Finset.mem_range]; omega)
    (fun j hj ↦ by
      rw [Finset.mem_range] at hj; rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp only; omega⟩)
    (fun r hr ↦ by rw [Finset.mem_filter] at hr; ext; dsimp only; omega)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; dsimp only; omega)
    fun r hr ↦ by
      rw [Finset.mem_filter] at hr
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hr.2 h,
        show τ - (J : ℤ) + (r.val : ℤ) = τ - ((J - r.val : ℕ) : ℤ) by omega]

/-- Any positive-index column of `runoffExpectationMatrix` sums to
`totalExpectedReported J μ_dev`. -/
theorem sum_runoffExpectationMatrix_col_of_pos {Ω : Type*} (J T : ℕ) (R : ℤ → ℕ → Ω → ℝ)
    (μ_dev : ℕ → ℝ) (τ : ℤ) (ω : Ω) {c : Fin (T + 1)} (hc : 0 < c.val) :
    ∑ r : Fin (T + J + 1), runoffExpectationMatrix J T R μ_dev τ ω r c =
      totalExpectedReported J μ_dev := by
  simp only [runoffExpectationMatrix_apply, hc.ne', ↓reduceIte]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun r : Fin (T + J + 1) ↦ c.val ≤ r.val ∧ r.val ≤ c.val + J)]
  have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin (T + J + 1) ↦
      ¬ (c.val ≤ r.val ∧ r.val ≤ c.val + J)),
      (if c.val ≤ r.val ∧ r.val ≤ c.val + J then μ_dev (c.val + J - r.val) else 0) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hr).2
  rw [hzero, add_zero, totalExpectedReported_apply]
  have hcT : c.val ≤ T := Nat.lt_succ_iff.mp c.isLt
  refine Finset.sum_nbij' (fun r ↦ c.val + J - r.val) (fun j ↦ ⟨c.val + J - j, by omega⟩)
    (fun r hr ↦ by rw [Finset.mem_filter] at hr; rw [Finset.mem_range]; omega)
    (fun j hj ↦ by
      rw [Finset.mem_range] at hj; rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp only; omega⟩)
    (fun r hr ↦ by rw [Finset.mem_filter] at hr; ext; dsimp only; omega)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; dsimp only; omega)
    fun r hr ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hr).2 h

/-- Every successor column `c.succ` (`c : Fin T`) of `runoffExpectationMatrix` sums to
`totalExpectedReported J μ_dev`. -/
theorem sum_runoffExpectationMatrix_col_succ {Ω : Type*} (J T : ℕ) (R : ℤ → ℕ → Ω → ℝ)
    (μ_dev : ℕ → ℝ) (τ : ℤ) (ω : Ω) (c : Fin T) :
    ∑ r : Fin (T + J + 1), runoffExpectationMatrix J T R μ_dev τ ω r c.succ =
      totalExpectedReported J μ_dev :=
  sum_runoffExpectationMatrix_col_of_pos J T R μ_dev τ ω (by simp)

private lemma sum_Icc_sub_toNat {J : ℕ} (a : ℤ) (g : ℤ → ℕ → ℝ) :
    ∑ i ∈ Finset.Icc (a - (J : ℤ)) a, g i (a - i).toNat =
      ∑ j ∈ Finset.range (J + 1), g (a - (j : ℤ)) j :=
  Finset.sum_nbij' (fun i ↦ (a - i).toNat) (fun j ↦ a - (j : ℤ))
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi; omega)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; omega)
    fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [show a - ((a - i).toNat : ℤ) = i by omega]

/-- Sum of future columns `c > 0` in `runoffExpectationMatrix` equals both
`T * totalExpectedReported J μ_dev` and the double sum of expected cell reportings in
`(τ, τ + T]`. -/
theorem sum_runoffExpectationMatrix_future {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {i₀ : ℤ} {J : ℕ} {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ}
    {μ_dev : ℕ → ℝ} (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    (T : ℕ) {τ : ℤ} (hτ : i₀ + (J : ℤ) ≤ τ) (ω : Ω) :
    (∑ c ∈ Finset.univ.filter (fun c : Fin (T + 1) ↦ 0 < c.val),
        ∑ r : Fin (T + J + 1), runoffExpectationMatrix J T R μ_dev τ ω r c =
      (T : ℝ) * totalExpectedReported J μ_dev) ∧
    (∑ k ∈ Finset.range T,
        ∑ i ∈ Finset.Icc (τ + (k : ℤ) + 1 - (J : ℤ)) (τ + (k : ℤ) + 1),
          ∫ ω', R i (τ - i + (k : ℤ) + 1).toNat ω' ∂μ =
      (T : ℝ) * totalExpectedReported J μ_dev) := by
  have hmat : ∑ c ∈ Finset.univ.filter (fun c : Fin (T + 1) ↦ 0 < c.val),
      ∑ r : Fin (T + J + 1), runoffExpectationMatrix J T R μ_dev τ ω r c =
      (T : ℝ) * totalExpectedReported J μ_dev := by
    have hcon : ∀ c ∈ Finset.univ.filter (fun c : Fin (T + 1) ↦ 0 < c.val),
        ∑ r : Fin (T + J + 1), runoffExpectationMatrix J T R μ_dev τ ω r c =
          totalExpectedReported J μ_dev := fun c hc ↦
      sum_runoffExpectationMatrix_col_of_pos J T R μ_dev τ ω (Finset.mem_filter.mp hc).2
    have hbij : Finset.univ.filter (fun c : Fin (T + 1) ↦ 0 < c.val) =
        (Finset.univ : Finset (Fin T)).image Fin.succ := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hc ↦ ⟨⟨c.val - 1, by omega⟩, by ext; simp only [Fin.val_succ]; omega⟩,
        fun ⟨a, ha⟩ ↦ by subst ha; simp⟩
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, hbij,
      Finset.card_image_of_injective _ (Fin.succ_injective T), Finset.card_univ, Fintype.card_fin]
  have hsum_R : ∑ k ∈ Finset.range T,
      ∑ i ∈ Finset.Icc (τ + (k : ℤ) + 1 - (J : ℤ)) (τ + (k : ℤ) + 1),
        ∫ ω', R i (τ - i + (k : ℤ) + 1).toNat ω' ∂μ =
      (T : ℝ) * totalExpectedReported J μ_dev := by
    have hinner : ∀ k ∈ Finset.range T,
        ∑ i ∈ Finset.Icc (τ + (k : ℤ) + 1 - (J : ℤ)) (τ + (k : ℤ) + 1),
          ∫ ω', R i (τ - i + (k : ℤ) + 1).toNat ω' ∂μ = totalExpectedReported J μ_dev := by
      intro k _; rw [totalExpectedReported_apply]
      simp_rw [show ∀ i : ℤ, τ - i + (k : ℤ) + 1 = τ + (k : ℤ) + 1 - i from fun _ ↦ by omega]
      rw [sum_Icc_sub_toNat (τ + (k : ℤ) + 1) (fun i j ↦ ∫ ω', R i j ω' ∂μ)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      exact hStat.integral_R_eq hAx (by omega) (by omega)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact ⟨hmat, hsum_R⟩

/-- Conditional-expectation form of `sum_runoffExpectationMatrix_future` given `calG_τ` under
`hCellPast`. -/
theorem sum_runoffExpectationMatrix_future_condExp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {i₀ : ℤ} {J : ℕ} {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ}
    {μ_dev : ℕ → ℝ} (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    (T : ℕ) {τ : ℤ} (hτ : i₀ + (J : ℤ) ≤ τ)
    (hCellPast : ∀ i' ≥ i₀, ∀ j ≤ J, ∀ t_p, i₀ + (J : ℤ) ≤ t_p → t_p < i' + (j : ℤ) →
      μ[R i' j | calF i₀ J B R P (i' + (j : ℤ)) ⊔ calG B R t_p] =ᵐ[μ] fun ω ↦
        (μ_dev j / totalExpectedReported J μ_dev) * reportedAgg J R (i' + (j : ℤ)) ω) :
    (fun ω ↦ ∑ k ∈ Finset.range T,
      ∑ i ∈ Finset.Icc (τ + (k : ℤ) + 1 - (J : ℤ)) (τ + (k : ℤ) + 1),
        μ[R i (τ - i + (k : ℤ) + 1).toNat | calG B R τ] ω) =ᵐ[μ]
      fun _ ↦ (T : ℝ) * totalExpectedReported J μ_dev := by
  have hmG : calG B R τ ≤ (inferInstance : MeasurableSpace Ω) := calG_le hAx τ
  have hcell : ∀ k ∈ Finset.range T,
      ∀ i ∈ Finset.Icc (τ + (k : ℤ) + 1 - (J : ℤ)) (τ + (k : ℤ) + 1),
        μ[R i (τ - i + (k : ℤ) + 1).toNat | calG B R τ] =ᵐ[μ]
          fun _ ↦ μ_dev (τ - i + (k : ℤ) + 1).toNat := by
    intro k hk i hi; rw [Finset.mem_Icc] at hi
    let j : ℕ := (τ - i + (k : ℤ) + 1).toNat
    have hij : i + (j : ℤ) = τ + (k : ℤ) + 1 := by dsimp only [j]; omega
    have htower : μ[R i j | calG B R τ] =ᵐ[μ]
        μ[μ[R i j | calF i₀ J B R P (i + (j : ℤ)) ⊔ calG B R τ] | calG B R τ] :=
      (condExp_condExp_of_le le_sup_right
        (sup_le (calF_le hAx (i + (j : ℤ))) (calG_le hAx τ))).symm
    have hcp := hCellPast i (by omega) j (by dsimp only [j]; omega) τ hτ (by omega)
    have hind : Indep (calG B R τ)
        (MeasurableSpace.comap (reportedAgg J R (i + (j : ℤ))) inferInstance) μ := by
      have hmR : MeasurableSpace.comap (reportedAgg J R (i + (j : ℤ))) inferInstance ≤
          presentCapFutureAggSigma J R C τ := by
        rw [← measurable_iff_comap_le, presentCapFutureAggSigma_def]
        exact (((futureAggSigma_le_iff J R C τ _).mp le_rfl (i + (j : ℤ)) (by omega)).1).mono
          le_sup_right le_rfl
      exact indep_of_indep_of_le (hStat.indep_calG_presentCapFutureAgg τ hτ) le_rfl hmR
    have hce_R : μ[reportedAgg J R (i + (j : ℤ)) | calG B R τ] =ᵐ[μ]
        fun _ ↦ totalExpectedReported J μ_dev := by
      have hconst := ProbabilityTheory.Indep.condExp_eq_of_le_of_stronglyMeasurable_sup
        hind bot_le hmG
        (measurable_iff_comap_le.mp (measurable_reportedAgg hAx (i + (j : ℤ))))
        ((measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable.mono le_sup_right)
        (hStat.integrable_reported_all (i + (j : ℤ)) (by omega))
      filter_upwards [hconst] with ω hω
      rw [hω, condExp_bot (μ := μ) (reportedAgg J R (i + (j : ℤ))),
        hStat.integral_reportedAgg_eq (by omega)]
    have hsmul := condExp_smul (μ := μ) (μ_dev j / totalExpectedReported J μ_dev)
      (reportedAgg J R (i + (j : ℤ))) (calG B R τ)
    have hmu_ne : totalExpectedReported J μ_dev ≠ 0 := ne_of_gt hStat.totalExpectedReported_pos
    filter_upwards [htower.trans (condExp_congr_ae hcp), hsmul, hce_R] with ω hc hs hr
    change μ[R i j | calG B R τ] ω = μ_dev j; rw [hc]
    simp only [Pi.smul_apply, smul_eq_mul] at hs hr ⊢
    change μ[(μ_dev j / totalExpectedReported J μ_dev) • reportedAgg J R (i + (j : ℤ)) |
      calG B R τ] ω = _ at hs
    have heq_fn : (fun ω' ↦ (μ_dev j / totalExpectedReported J μ_dev) *
        reportedAgg J R (i + (j : ℤ)) ω') =
        (μ_dev j / totalExpectedReported J μ_dev) • reportedAgg J R (i + (j : ℤ)) := rfl
    rw [heq_fn, hs, hr]; field_simp [hmu_ne]
  have hall : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range T,
      ∀ i ∈ Finset.Icc (τ + (k : ℤ) + 1 - (J : ℤ)) (τ + (k : ℤ) + 1),
        μ[R i (τ - i + (k : ℤ) + 1).toNat | calG B R τ] ω =
          μ_dev (τ - i + (k : ℤ) + 1).toNat :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦
      (ae_ball_iff (Finset.countable_toSet _)).mpr (hcell k hk)
  filter_upwards [hall] with ω hω
  rw [Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun i hi ↦ hω k hk i hi]
  have hinner : ∀ k ∈ Finset.range T,
      ∑ i ∈ Finset.Icc (τ + (k : ℤ) + 1 - (J : ℤ)) (τ + (k : ℤ) + 1),
        μ_dev (τ - i + (k : ℤ) + 1).toNat = totalExpectedReported J μ_dev := by
    intro k _; rw [totalExpectedReported_apply]
    simp_rw [show ∀ i : ℤ, τ - i + (k : ℤ) + 1 = τ + (k : ℤ) + 1 - i from fun _ ↦ by omega]
    exact sum_Icc_sub_toNat (τ + (k : ℤ) + 1) (fun _ j ↦ μ_dev j)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Aggregating Term 3 (existing backlog claims at period `τ`) across occurrence periods `i ≤ τ`
gives `backlogAgg i₀ B τ ω * ∑ k ∈ Finset.range T, G_τ * h_k(B_{τ+1}, 0; c)`. -/
theorem sum_cond_backlog_term3 {Ω : Type*} (μR : Measure ℝ) (i₀ : ℤ) (B : ℤ → ℕ → Ω → ℝ)
    (C : ℤ → Ω → ℝ) (T : ℕ) (c : ℝ) (τ : ℤ) (ω : Ω) :
    (∑ i ∈ Finset.Icc i₀ τ,
        ∑ k ∈ Finset.range T,
          B i (τ - i).toNat ω * backlogRetention i₀ B C τ ω *
            delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k =
      backlogAgg i₀ B τ ω * ∑ k ∈ Finset.range T, backlogRetention i₀ B C τ ω *
        delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k) ∧
    (∑ i ∈ Finset.Icc i₀ (τ + (T : ℤ)),
        ∑ k ∈ Finset.range T,
          (if i ≤ τ then
            B i (τ - i).toNat ω * backlogRetention i₀ B C τ ω *
              delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k
          else 0) =
      backlogAgg i₀ B τ ω * ∑ k ∈ Finset.range T, backlogRetention i₀ B C τ ω *
        delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k) := by
  have hmain : ∑ i ∈ Finset.Icc i₀ τ, ∑ k ∈ Finset.range T,
      B i (τ - i).toNat ω * backlogRetention i₀ B C τ ω *
        delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k =
      backlogAgg i₀ B τ ω * ∑ k ∈ Finset.range T, backlogRetention i₀ B C τ ω *
        delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k := by
    have hfac : ∀ i ∈ Finset.Icc i₀ τ, ∑ k ∈ Finset.range T,
        B i (τ - i).toNat ω * backlogRetention i₀ B C τ ω *
          delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k =
        B i (τ - i).toNat ω * ∑ k ∈ Finset.range T, backlogRetention i₀ B C τ ω *
          delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k := fun i _ ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul, ← backlogAgg_apply i₀ B τ ω]
  refine ⟨hmain, ?_⟩
  rw [← hmain]
  have hswap : ∀ i ∈ Finset.Icc i₀ (τ + (T : ℤ)),
      (∑ k ∈ Finset.range T, if i ≤ τ then
          B i (τ - i).toNat ω * backlogRetention i₀ B C τ ω *
            delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k else 0) =
      if i ≤ τ then ∑ k ∈ Finset.range T, B i (τ - i).toNat ω * backlogRetention i₀ B C τ ω *
        delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k else 0 :=
    fun i _ ↦ by split_ifs <;> simp
  rw [Finset.sum_congr rfl hswap]; symm
  refine Finset.sum_subset_zero_on_sdiff
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
    (fun i hi ↦ by
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hi
      exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨hi.1.1, h⟩ hi.2)
    fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hi.2 h).symm

/-- Aggregating Term 2 (newly reported claims at period `τ`) across occurrence periods
`τ - J ≤ i ≤ τ` gives `∑ k ∈ Finset.range T, F_τ * h_k(B_{τ+1}, 0; c)`, holding even when
`R_τ = 0`. -/
theorem sum_cond_backlog_term2 {Ω : Type*} (μR : Measure ℝ) {i₀ : ℤ} (J : ℕ)
    (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (T : ℕ) (c : ℝ) (τ : ℤ) (ω : Ω) :
    (∑ i ∈ Finset.Icc (τ - (J : ℤ)) τ,
        ∑ k ∈ Finset.range T,
          (R i (τ - i).toNat ω / reportedAgg J R τ ω) * unprocessedReported i₀ J B R C τ ω *
            delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k =
      ∑ k ∈ Finset.range T, unprocessedReported i₀ J B R C τ ω *
        delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k) ∧
    (i₀ + (J : ℤ) ≤ τ →
      ∑ i ∈ Finset.Icc i₀ (τ + (T : ℤ)),
          ∑ k ∈ Finset.range T,
            (if i ≤ τ ∧ τ ≤ i + (J : ℤ) then
              (R i (τ - i).toNat ω / reportedAgg J R τ ω) * unprocessedReported i₀ J B R C τ ω *
                delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k
            else 0) =
        ∑ k ∈ Finset.range T, unprocessedReported i₀ J B R C τ ω *
          delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k) := by
  have hmain : ∑ i ∈ Finset.Icc (τ - (J : ℤ)) τ, ∑ k ∈ Finset.range T,
      (R i (τ - i).toNat ω / reportedAgg J R τ ω) * unprocessedReported i₀ J B R C τ ω *
        delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k =
      ∑ k ∈ Finset.range T, unprocessedReported i₀ J B R C τ ω *
        delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfac : ∀ i ∈ Finset.Icc (τ - (J : ℤ)) τ,
        (R i (τ - i).toNat ω / reportedAgg J R τ ω) * unprocessedReported i₀ J B R C τ ω *
          delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k =
        (R i (τ - i).toNat ω / reportedAgg J R τ ω) * (unprocessedReported i₀ J B R C τ ω *
          delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k) := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul, ← Finset.sum_div,
      ← reportedAgg_eq_sum_Icc J R τ ω]
    by_cases hR0 : reportedAgg J R τ ω = 0
    · rw [hR0, zero_div, zero_mul, unprocessedReported_apply, hR0, zero_mul, zero_mul]
    · rw [div_self hR0, one_mul]
  refine ⟨hmain, fun hτ ↦ ?_⟩
  rw [← hmain]
  have hswap : ∀ i ∈ Finset.Icc i₀ (τ + (T : ℤ)),
      (∑ k ∈ Finset.range T, if i ≤ τ ∧ τ ≤ i + (J : ℤ) then
          (R i (τ - i).toNat ω / reportedAgg J R τ ω) * unprocessedReported i₀ J B R C τ ω *
            delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k else 0) =
      if i ≤ τ ∧ τ ≤ i + (J : ℤ) then ∑ k ∈ Finset.range T,
        (R i (τ - i).toNat ω / reportedAgg J R τ ω) * unprocessedReported i₀ J B R C τ ω *
          delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k else 0 :=
    fun i _ ↦ by split_ifs <;> simp
  rw [Finset.sum_congr rfl hswap]; symm
  refine Finset.sum_subset_zero_on_sdiff
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
    (fun i hi ↦ by
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hi
      exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨by omega, h.1⟩ hi.2)
    fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      exact (ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi.2, by omega⟩ h).symm

private lemma sum_Icc_mu_dev_div {J : ℕ} (μ_dev : ℕ → ℝ)
    (hμ : totalExpectedReported J μ_dev ≠ 0) (τ : ℤ) (m : ℕ) :
    (∑ i ∈ Finset.Icc (τ + (m : ℤ) - (J : ℤ)) (τ + (m : ℤ)),
        μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) = 1 := by
  rw [← Finset.sum_div]
  have hsum : ∑ i ∈ Finset.Icc (τ + (m : ℤ) - (J : ℤ)) (τ + (m : ℤ)),
      μ_dev (τ - i + (m : ℤ)).toNat = totalExpectedReported J μ_dev := by
    rw [totalExpectedReported_apply]
    simp_rw [show ∀ i : ℤ, τ - i + (m : ℤ) = τ + (m : ℤ) - i from fun _ ↦ by omega]
    exact sum_Icc_sub_toNat (τ + (m : ℤ)) (fun _ j ↦ μ_dev j)
  rw [hsum, div_self hμ]

private lemma triple_sum_term1_generic {J : ℕ} (μ_dev : ℕ → ℝ)
    (hμ : totalExpectedReported J μ_dev ≠ 0) (τ : ℤ) (T : ℕ) (S_k : Finset ℕ)
    (hSk : ∀ k ∈ S_k, 1 ≤ k ∧ k ≤ T) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.Icc (τ - (J : ℤ) + 1) (τ + (T : ℤ)),
      ∑ k ∈ S_k, ∑ m ∈ Finset.Icc 1 k,
        (if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
          (μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) * f m (k - m)
        else 0) =
      ∑ k ∈ S_k, ∑ m ∈ Finset.Icc 1 k, f m (k - m) := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_bounds := hSk k hk; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hsplit : ∑ i ∈ Finset.Icc (τ - (J : ℤ) + 1) (τ + (T : ℤ)),
      (if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
        (μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) * f m (k - m)
      else 0) =
      (∑ i ∈ Finset.Icc (τ + (m : ℤ) - (J : ℤ)) (τ + (m : ℤ)),
        μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) * f m (k - m) := by
    rw [Finset.sum_mul]; symm
    refine Finset.sum_subset_zero_on_sdiff
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
      (fun i hi ↦ by
        rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hi
        rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨by omega, h.1⟩ hi.2])
      fun i hi ↦ by
        rw [Finset.mem_Icc] at hi; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi.2, by omega⟩ h]
  rw [hsplit, sum_Icc_mu_dev_div μ_dev hμ τ m, one_mul]

/-- Exact triple-sum reindexing for Term 1 over `k ∈ Finset.Icc 1 T`. -/
theorem sum_cond_backlog_term1 {Ω : Type*} (μR : Measure ℝ) {J : ℕ} (μ_dev : ℕ → ℝ)
    (hμ : totalExpectedReported J μ_dev ≠ 0) (i₀ : ℤ) (B : ℤ → ℕ → Ω → ℝ) (T : ℕ)
    (c : ℝ) (τ : ℤ) (ω : Ω) :
    ∑ i ∈ Finset.Icc (τ - (J : ℤ) + 1) (τ + (T : ℤ)),
      ∑ k ∈ Finset.Icc 1 T, ∑ m ∈ Finset.Icc 1 k,
        (if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
          (μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) *
            delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) m c (k - m)
        else 0) =
      ∑ m ∈ Finset.Icc 1 T, ∑ k ∈ Finset.Icc 0 (T - m),
        delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) m c k := by
  let f : ℕ → ℕ → ℝ := fun m r ↦
    delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) m c r
  change ∑ i ∈ Finset.Icc (τ - (J : ℤ) + 1) (τ + (T : ℤ)),
      ∑ k ∈ Finset.Icc 1 T, ∑ m ∈ Finset.Icc 1 k,
        (if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
          (μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) * f m (k - m)
        else 0) =
    ∑ m ∈ Finset.Icc 1 T, ∑ r ∈ Finset.Icc 0 (T - m), f m r
  rw [triple_sum_term1_generic μ_dev hμ τ T (Finset.Icc 1 T) (fun _ hk ↦ Finset.mem_Icc.mp hk) f,
    Finset.sum_sigma', Finset.sum_sigma']
  exact Finset.sum_nbij' (fun p : (k : ℕ) × ℕ ↦ (⟨p.2, p.1 - p.2⟩ : (m : ℕ) × ℕ))
    (fun q : (m : ℕ) × ℕ ↦ (⟨q.1 + q.2, q.1⟩ : (k : ℕ) × ℕ))
    (fun ⟨k, m⟩ hp ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega)
    (fun ⟨m, r⟩ hq ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at hq ⊢; omega)
    (fun ⟨k, m⟩ hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      exact Sigma.ext (by dsimp only; omega) HEq.rfl)
    (fun ⟨m, r⟩ hq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      exact Sigma.ext rfl (heq_of_eq (Nat.add_sub_cancel_left m r)))
    fun _ _ ↦ rfl

/-- Window variant of Term 1 reindexing over `k ∈ Finset.range T`, giving
`∑ m ∈ Finset.Icc 1 (T - 1), ∑ k ∈ Finset.Icc 0 (T - 1 - m), h_k(B_{τ+1}, m; c)`. -/
theorem sum_cond_backlog_term1_window {Ω : Type*} (μR : Measure ℝ) {J : ℕ} (μ_dev : ℕ → ℝ)
    (hμ : totalExpectedReported J μ_dev ≠ 0) (i₀ : ℤ) (B : ℤ → ℕ → Ω → ℝ) (T : ℕ)
    (c : ℝ) (τ : ℤ) (ω : Ω) :
    ∑ i ∈ Finset.Icc (τ - (J : ℤ) + 1) (τ + (T : ℤ)),
      ∑ k ∈ Finset.range T, ∑ m ∈ Finset.Icc 1 k,
        (if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
          (μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) *
            delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) m c (k - m)
        else 0) =
      ∑ m ∈ Finset.Icc 1 (T - 1), ∑ k ∈ Finset.Icc 0 (T - 1 - m),
        delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) m c k := by
  let f : ℕ → ℕ → ℝ := fun m r ↦
    delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) m c r
  change ∑ i ∈ Finset.Icc (τ - (J : ℤ) + 1) (τ + (T : ℤ)),
      ∑ k ∈ Finset.range T, ∑ m ∈ Finset.Icc 1 k,
        (if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
          (μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) * f m (k - m)
        else 0) =
    ∑ m ∈ Finset.Icc 1 (T - 1), ∑ r ∈ Finset.Icc 0 (T - 1 - m), f m r
  have hrange : ∀ i, ∑ k ∈ Finset.range T, ∑ m ∈ Finset.Icc 1 k,
        (if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
          (μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) * f m (k - m) else 0) =
      ∑ k ∈ Finset.Icc 1 (T - 1), ∑ m ∈ Finset.Icc 1 k,
        (if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
          (μ_dev (τ - i + (m : ℤ)).toNat / totalExpectedReported J μ_dev) *
            f m (k - m) else 0) := by
    intro i; cases T with
    | zero => simp
    | succ T' =>
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos T')]
      simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, zero_add,
        Nat.add_sub_cancel]; rfl
  simp_rw [hrange]
  rw [triple_sum_term1_generic μ_dev hμ τ T (Finset.Icc 1 (T - 1))
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega) f, Finset.sum_sigma', Finset.sum_sigma']
  exact Finset.sum_nbij' (fun p : (k : ℕ) × ℕ ↦ (⟨p.2, p.1 - p.2⟩ : (m : ℕ) × ℕ))
    (fun q : (m : ℕ) × ℕ ↦ (⟨q.1 + q.2, q.1⟩ : (k : ℕ) × ℕ))
    (fun ⟨k, m⟩ hp ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega)
    (fun ⟨m, r⟩ hq ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at hq ⊢; omega)
    (fun ⟨k, m⟩ hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      exact Sigma.ext (by dsimp only; omega) HEq.rfl)
    (fun ⟨m, r⟩ hq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      exact Sigma.ext rfl (heq_of_eq (Nat.add_sub_cancel_left m r)))
    fun _ _ ↦ rfl

/-- Conditional finite-horizon total linear cost `T μ^(ℓ)(η, T, calG_τ)` over the planning
window `(τ, τ + T]` at capacity `c = η * μ_tot`. -/
def condTotalLinearCost {Ω : Type*} (μR : Measure ℝ) (i₀ : ℤ) (J T : ℕ)
    (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (κ_g κ_b κ_c μ_tot η : ℝ) (τ : ℤ) (ω : Ω) : ℝ :=
  let c := η * μ_tot
  κ_g * (T : ℝ) * μ_tot +
    κ_b * (backlogAgg i₀ B τ ω * ∑ k ∈ Finset.range T, backlogRetention i₀ B C τ ω *
      delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k) +
    κ_b * ∑ k ∈ Finset.range T, unprocessedReported i₀ J B R C τ ω *
      delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k +
    κ_b * ∑ m ∈ Finset.Icc 1 T, ∑ k ∈ Finset.Icc 0 (T - m),
      delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) m c k +
    κ_c * (T : ℝ) * (c - μ_tot)

/-- Unapplied definitional equation for `condTotalLinearCost`. -/
theorem condTotalLinearCost_def {Ω : Type*} (μR : Measure ℝ) (i₀ : ℤ) (J T : ℕ)
    (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (κ_g κ_b κ_c μ_tot η : ℝ) (τ : ℤ) (ω : Ω) :
    condTotalLinearCost μR i₀ J T B R C κ_g κ_b κ_c μ_tot η τ ω =
      let c := η * μ_tot
      κ_g * (T : ℝ) * μ_tot +
        κ_b * (backlogAgg i₀ B τ ω * ∑ k ∈ Finset.range T, backlogRetention i₀ B C τ ω *
          delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k) +
        κ_b * ∑ k ∈ Finset.range T, unprocessedReported i₀ J B R C τ ω *
          delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k +
        κ_b * ∑ m ∈ Finset.Icc 1 T, ∑ k ∈ Finset.Icc 0 (T - m),
          delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) m c k +
        κ_c * (T : ℝ) * (c - μ_tot) := by rfl

/-- Pointwise evaluation of `condTotalLinearCost`. -/
@[simp, grind =]
theorem condTotalLinearCost_apply {Ω : Type*} (μR : Measure ℝ) (i₀ : ℤ) (J T : ℕ)
    (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (κ_g κ_b κ_c μ_tot η : ℝ) (τ : ℤ) (ω : Ω) :
    condTotalLinearCost μR i₀ J T B R C κ_g κ_b κ_c μ_tot η τ ω =
      let c := η * μ_tot
      κ_g * (T : ℝ) * μ_tot +
        κ_b * (backlogAgg i₀ B τ ω * ∑ k ∈ Finset.range T, backlogRetention i₀ B C τ ω *
          delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k) +
        κ_b * ∑ k ∈ Finset.range T, unprocessedReported i₀ J B R C τ ω *
          delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k +
        κ_b * ∑ m ∈ Finset.Icc 1 T, ∑ k ∈ Finset.Icc 0 (T - m),
          delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) m c k +
        κ_c * (T : ℝ) * (c - μ_tot) := by rfl

/-- Expressing `condTotalLinearCost` by assembling the future-column matrix sum and the three
occurrence-period backlog sums. -/
theorem condTotalLinearCost_eq_agg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {i₀ : ℤ} {J : ℕ} {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ}
    {μ_dev : ℕ → ℝ} (hAx : IsClaimsRunoff i₀ J B R P C)
    (hStat : IsStationaryClaimsRunoff μ i₀ J B R P C μ_dev)
    (hμ : totalExpectedReported J μ_dev ≠ 0) (T : ℕ) (κ_g κ_b κ_c η : ℝ) {τ : ℤ}
    (hτ : i₀ + (J : ℤ) ≤ τ) (ω : Ω) :
    let μR := μ.map (reportedAgg J R (i₀ + (J : ℤ)))
    let μ_tot := totalExpectedReported J μ_dev
    let c := η * μ_tot
    condTotalLinearCost μR i₀ J T B R C κ_g κ_b κ_c μ_tot η τ ω =
      κ_g * (∑ col ∈ Finset.univ.filter (fun col : Fin (T + 1) ↦ 0 < col.val),
        ∑ r : Fin (T + J + 1), runoffExpectationMatrix J T R μ_dev τ ω r col) +
      κ_b * (∑ i ∈ Finset.Icc i₀ τ, ∑ k ∈ Finset.range T,
        B i (τ - i).toNat ω * backlogRetention i₀ B C τ ω *
          delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k) +
      κ_b * (∑ i ∈ Finset.Icc (τ - (J : ℤ)) τ, ∑ k ∈ Finset.range T,
        (R i (τ - i).toNat ω / reportedAgg J R τ ω) * unprocessedReported i₀ J B R C τ ω *
          delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) 0 c k) +
      κ_b * (∑ i ∈ Finset.Icc (τ - (J : ℤ) + 1) (τ + (T : ℤ)),
        ∑ k ∈ Finset.Icc 1 T, ∑ m ∈ Finset.Icc 1 k,
          (if i ≤ τ + (m : ℤ) ∧ τ + (m : ℤ) ≤ i + (J : ℤ) then
            (μ_dev (τ - i + (m : ℤ)).toNat / μ_tot) *
              delayedCondBacklogFactorExp μR (backlogAgg i₀ B (τ + 1) ω) m c (k - m)
          else 0)) +
      κ_c * (T : ℝ) * (c - μ_tot) := by
  intro μR μ_tot c
  rw [condTotalLinearCost_apply, (sum_runoffExpectationMatrix_future hAx hStat T hτ ω).1,
    (sum_cond_backlog_term3 μR i₀ B C T c τ ω).1,
    (sum_cond_backlog_term2 μR J B R C T c τ ω).1,
    sum_cond_backlog_term1 μR μ_dev hμ i₀ B T c τ ω]
  ring

/-- When period-`τ` backlog vanishes (`backlogAgg i₀ B τ ω = 0`) and `C τ ω = c`, the next-step
backlog equals `max (reportedAgg J R τ ω - c) 0` (expanded as `∑_{i ≤ τ} R_{i, τ - i}`). -/
theorem backlogAgg_add_one_of_backlog_zero {Ω : Type*} [MeasurableSpace Ω] {i₀ : ℤ} {J : ℕ}
    {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ} (hAx : IsClaimsRunoff i₀ J B R P C)
    {τ : ℤ} (hτ : i₀ ≤ τ) {c : ℝ} {ω : Ω} (hB0 : backlogAgg i₀ B τ ω = 0)
    (hCτ : C τ ω = c) :
    backlogAgg i₀ B (τ + 1) ω = max (reportedAgg J R τ ω - c) 0 ∧
      max (reportedAgg J R τ ω - c) 0 =
        max ((∑ i ∈ Finset.Icc i₀ τ, R i (τ - i).toNat ω) - c) 0 := by
  rw [backlogAgg_add_one_eq_max hAx hτ ω, hB0, zero_add, hCτ, reportedAgg_eq_sum_Icc_i₀ hAx τ ω]
  exact ⟨rfl, rfl⟩

/-- Zero-initial-backlog simplification of `condTotalLinearCost` when `B_τ = 0` and
`C_τ = η * μ_tot`. -/
theorem condTotalLinearCost_of_backlog_zero {Ω : Type*} [MeasurableSpace Ω] (μR : Measure ℝ)
    {i₀ : ℤ} {J : ℕ} (T : ℕ) {B R P : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ}
    (hAx : IsClaimsRunoff i₀ J B R P C) (κ_g κ_b κ_c μ_tot η : ℝ) {τ : ℤ} (hτ : i₀ ≤ τ)
    {ω : Ω} (hB0 : backlogAgg i₀ B τ ω = 0) (hCτ : C τ ω = η * μ_tot) :
    let c := η * μ_tot
    let B_next := max (reportedAgg J R τ ω - c) 0
    condTotalLinearCost μR i₀ J T B R C κ_g κ_b κ_c μ_tot η τ ω =
      (T : ℝ) * (κ_c * (c - μ_tot) + κ_g * μ_tot) +
        κ_b * ∑ k ∈ Finset.range T,
          unprocessedReported i₀ J B R C τ ω * delayedCondBacklogFactorExp μR B_next 0 c k +
        κ_b * ∑ m ∈ Finset.Icc 1 T, ∑ k ∈ Finset.Icc 0 (T - m),
          delayedCondBacklogFactorExp μR B_next m c k := by
  intro c B_next
  rw [condTotalLinearCost_apply]
  simp only [hB0, zero_mul, mul_zero, (backlogAgg_add_one_of_backlog_zero hAx hτ hB0 hCτ).1]
  ring

end ConditionalCostMatrix

end Papers.arxiv_2409_09091

end
