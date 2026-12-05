module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nagisa Sugishita, Margarida Carvalho, Ribal
   Atallah, "The Strength of Flow Refueling Location Problem Formulations and an Extension to
   Cyclic Routing", arXiv:2409.04554, https://arxiv.org/abs/2409.04554v2, DOI:
   https://doi.org/10.1007/s10288-026-00617-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2409_04554.Network
public import Papers.arxiv_2409_04554.SetCoveringPolytope
public import TauCeti.Combinatorics.Network.Walk

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Demand Value Functions, MIP Equivalences, and Cyclic Relaxation Monotonicity

Closed-form LP evaluations, attainment, and concavity of disaggregated and aggregated demand
value functions, binary evaluations, MIP reformulation equivalences, minimum-station all-demand
covering, cyclic routing relaxation monotonicities, `KSet` membership, and budget-constrained box
polytopes for `arXiv:2409.04554v2` (*The Strength of Flow Refueling Location Problem Formulations
and an Extension to Cyclic Routing*) under standard Lean axioms. All declarations reside in
`namespace Papers.arxiv_2409_04554`.

## Main declarations

- `aggCap`, `aggCap_of_nonempty`, `aggCap_nonneg`, `aggCap_le_one`, `aggCap_le_sum`,
  `le_aggCap_of_mem_aggLPSet`, `aggVal_eq`, `aggVal_attained`, `aggVal_nonneg`, `aggVal_le_flow`,
  `concaveOn_aggVal`: closed-form evaluation, attainment, bounds, and concavity of `aggVal`.
- `disaggVal_eq`, `disaggVal_attained`, `disaggVal_nonneg`, `disaggVal_le_flow`,
  `concaveOn_disaggVal`: closed-form evaluation, attainment, bounds, and concavity of `disaggVal`,
  together with `FRLPInstance` and `CyclicFRLPInstance` concavity and `KSet` membership lemmas.
- `FRLPInstance.aggV_of_mem_binaryCube`, `FRLPInstance.disaggV_of_mem_binaryCube`,
  `FRLPInstance.disaggIPOptVal_eq_disaggValIPOptVal`, `FRLPInstance.isOptimal_disaggIP_iff`,
  `FRLPInstance.aggIPOptVal_eq_aggValIPOptVal`, `FRLPInstance.isOptimal_aggIP_iff`,
  `FRLPInstance.disaggValIPOptVal_eq_aggValIPOptVal`,
  `FRLPInstance.disaggIPOptVal_eq_aggIPOptVal`, `FRLPInstance.singletonPaths_disagg_agg_equiv`,
  and cyclic counterparts: binary evaluations, MIP equivalences, and singleton-path coincidence.
- `FRLPInstance.isAllCoverFeasible_iff_forall_isServed`,
  `CyclicFRLPInstance.isAllCoverFeasible_iff_forall_isServed`, `sum_aggV_le_of_cyclicRelax`,
  `aggIPOptVal_le_of_cyclicRelax`, `isAllCoverFeasible_of_cyclicRelax`,
  `minCoverOptVal_le_of_cyclicRelax`: all-demand covering characterization and cyclic relaxation
  monotonicities.
- `budgetBox`, `isPolytope_budgetBox`: budget-constrained unit-box polytopes
  `{x ∈ unitBox V | ∑ j, x j ≤ B}`.

## Source correspondence

Formalizes Section 3 and Section 4 value-function,
MIP-reformulation, and all-cover results from `main.tex`
(`arXiv:2409.04554v2`):

- Section 2 (`main.tex:260, 405`): budget-constrained station placement polytopes (`budgetBox`,
  `isPolytope_budgetBox`) and singleton-path coincidence between Formulations (1) and (2)
  (`FRLPInstance.singletonPaths_disagg_agg_equiv`).
- Section 3 (`main.tex:635-691`, Equations (5)–(8) and (10)): LP attainment, concavity, binary
  evaluations, MIP equivalences (1) ↔ (5) and (2) ↔ (7), and `aggV ∈ KSet`.
- Section 4.3 (`main.tex:1338-1339, 1405-1418`, Formulation (14)
  `\label{eq_frlp_all_cover_agg_extended_formulation}`): all-demand covering characterization and
  cyclic relaxation monotonicities.

## Formalization Notes

None for the results formalized in this module; see `README.md#formalization-notes`.
-/

public section

open TauCeti

namespace Papers.arxiv_2409_04554

/-! ### Closed-form LP evaluations, attainment, and concavity (`main.tex:644-662`) -/

section LPEvaluations

/-- Optimal scalar ceiling `min 1 (min_{S ∈ C} ∑_{j ∈ S} x_j)` for a cut family `C`. -/
noncomputable def aggCap {V : Type*} (aggCuts : Finset (Finset V)) (x : V → ℝ) : ℝ :=
  if h : aggCuts.Nonempty then min 1 (aggCuts.inf' h fun S ↦ ∑ j ∈ S, x j) else 1

lemma aggCap_def {V : Type*} (aggCuts : Finset (Finset V)) (x : V → ℝ) :
    aggCap aggCuts x =
      if h : aggCuts.Nonempty then min 1 (aggCuts.inf' h fun S ↦ ∑ j ∈ S, x j) else 1 := by
  rfl

/-- Evaluation of `aggCap` on a nonempty cut family. -/
lemma aggCap_of_nonempty {V : Type*} {aggCuts : Finset (Finset V)}
    (h : aggCuts.Nonempty) (x : V → ℝ) :
    aggCap aggCuts x = min 1 (aggCuts.inf' h fun S ↦ ∑ j ∈ S, x j) := by
  rw [aggCap_def]; split_ifs; rfl

/-- `aggCap` is nonnegative whenever all cut sums are nonnegative. -/
lemma aggCap_nonneg {V : Type*} {aggCuts : Finset (Finset V)} {x : V → ℝ}
    (hx : ∀ S ∈ aggCuts, 0 ≤ ∑ j ∈ S, x j) : 0 ≤ aggCap aggCuts x := by
  rw [aggCap_def]; split_ifs with h
  · exact le_min zero_le_one ((Finset.le_inf'_iff h _).mpr hx)
  · exact zero_le_one

/-- `aggCap` never exceeds `1`. -/
lemma aggCap_le_one {V : Type*} (aggCuts : Finset (Finset V)) (x : V → ℝ) :
    aggCap aggCuts x ≤ 1 := by
  rw [aggCap_def]; split_ifs with h
  · exact min_le_left _ _
  · exact le_rfl

/-- `aggCap aggCuts x` is bounded above by the cut sum on every `S ∈ aggCuts`. -/
lemma aggCap_le_sum {V : Type*} {aggCuts : Finset (Finset V)} {x : V → ℝ}
    {S : Finset V} (hS : S ∈ aggCuts) : aggCap aggCuts x ≤ ∑ j ∈ S, x j := by
  rw [aggCap_of_nonempty ⟨S, hS⟩]
  exact (min_le_right _ _).trans (Finset.inf'_le (fun T ↦ ∑ j ∈ T, x j) hS)

/-- Every feasible scalar in `aggLPSet aggCuts x` is at most `aggCap aggCuts x`. -/
lemma le_aggCap_of_mem_aggLPSet {V : Type*} {aggCuts : Finset (Finset V)} {x : V → ℝ}
    {y : ℝ} (hy : y ∈ aggLPSet aggCuts x) : y ≤ aggCap aggCuts x := by
  rw [mem_aggLPSet_iff] at hy; rw [aggCap_def]; split_ifs with h
  · exact le_min hy.2.1 ((Finset.le_inf'_iff h _).mpr hy.2.2)
  · exact hy.2.1

/-- `aggCap aggCuts x` is feasible for `aggLPSet aggCuts x` whenever all cut sums are nonnegative.
-/
theorem aggCap_mem_aggLPSet {V : Type*} {aggCuts : Finset (Finset V)} {x : V → ℝ}
    (hx : ∀ S ∈ aggCuts, 0 ≤ ∑ j ∈ S, x j) : aggCap aggCuts x ∈ aggLPSet aggCuts x :=
  mem_aggLPSet_iff.mpr ⟨aggCap_nonneg hx, aggCap_le_one aggCuts x, fun _ hS ↦ aggCap_le_sum hS⟩

/-- Whenever all cut sums are nonnegative, `aggLPSet aggCuts x` is nonempty. -/
theorem aggLPSet_nonempty {V : Type*} {aggCuts : Finset (Finset V)} {x : V → ℝ}
    (hx : ∀ S ∈ aggCuts, 0 ≤ ∑ j ∈ S, x j) : (aggLPSet aggCuts x).Nonempty :=
  ⟨aggCap aggCuts x, aggCap_mem_aggLPSet hx⟩

/-- For `0 ≤ flow`, the objective image of `aggLPSet aggCuts x` is bounded above. -/
theorem bddAbove_aggLPSet_image {V : Type*} (aggCuts : Finset (Finset V)) {flow : ℝ}
    (hflow : 0 ≤ flow) (x : V → ℝ) :
    BddAbove ((fun y : ℝ ↦ flow * y) '' aggLPSet aggCuts x) := by
  refine ⟨flow, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (mul_le_mul_of_nonneg_left (mem_aggLPSet_iff.mp hy).2.1 hflow).trans_eq (mul_one flow)

/-- Closed-form evaluation of `aggVal` when `0 ≤ flow` and all cut sums are nonnegative. -/
theorem aggVal_eq {V : Type*} {aggCuts : Finset (Finset V)} {flow : ℝ} {x : V → ℝ}
    (hflow : 0 ≤ flow) (hx : ∀ S ∈ aggCuts, 0 ≤ ∑ j ∈ S, x j) :
    aggVal aggCuts flow x = flow * aggCap aggCuts x := by
  rw [aggVal_def]
  refine le_antisymm (csSup_le ((aggLPSet_nonempty hx).image _) ?_)
    (le_csSup (bddAbove_aggLPSet_image aggCuts hflow x)
      ⟨aggCap aggCuts x, aggCap_mem_aggLPSet hx, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩
  exact mul_le_mul_of_nonneg_left (le_aggCap_of_mem_aggLPSet hy) hflow

/-- The supremum defining `aggVal` is attained by an element of `aggLPSet`. -/
theorem aggVal_attained {V : Type*} {aggCuts : Finset (Finset V)} {flow : ℝ} {x : V → ℝ}
    (hflow : 0 ≤ flow) (hx : ∀ S ∈ aggCuts, 0 ≤ ∑ j ∈ S, x j) :
    ∃ y ∈ aggLPSet aggCuts x, flow * y = aggVal aggCuts flow x :=
  ⟨aggCap aggCuts x, aggCap_mem_aggLPSet hx, (aggVal_eq hflow hx).symm⟩

/-- `aggVal` is nonnegative whenever `0 ≤ flow` and all cut sums are nonnegative. -/
theorem aggVal_nonneg {V : Type*} {aggCuts : Finset (Finset V)} {flow : ℝ} {x : V → ℝ}
    (hflow : 0 ≤ flow) (hx : ∀ S ∈ aggCuts, 0 ≤ ∑ j ∈ S, x j) :
    0 ≤ aggVal aggCuts flow x := by
  rw [aggVal_eq hflow hx]; exact mul_nonneg hflow (aggCap_nonneg hx)

/-- `aggVal` is bounded above by `flow` whenever `0 ≤ flow` and all cut sums are nonnegative. -/
theorem aggVal_le_flow {V : Type*} {aggCuts : Finset (Finset V)} {flow : ℝ} {x : V → ℝ}
    (hflow : 0 ≤ flow) (hx : ∀ S ∈ aggCuts, 0 ≤ ∑ j ∈ S, x j) :
    aggVal aggCuts flow x ≤ flow := by
  rw [aggVal_eq hflow hx]
  exact (mul_le_mul_of_nonneg_left (aggCap_le_one aggCuts x) hflow).trans_eq (mul_one flow)

private lemma sum_nonneg_of_mem_unitBox {V : Type*} {x : V → ℝ} (hx : x ∈ unitBox V)
    (S : Finset V) : 0 ≤ ∑ j ∈ S, x j :=
  Finset.sum_nonneg fun j _ ↦ (mem_unitBox_iff.mp hx j).1

private lemma convex_unitBox (V : Type*) : Convex ℝ (unitBox V) := fun x hx y hy a b ha hb hab ↦
  mem_unitBox_iff.mpr fun j ↦ by
    have hxj := mem_unitBox_iff.mp hx j; have hyj := mem_unitBox_iff.mp hy j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact ⟨by nlinarith, by nlinarith⟩

/-- For `0 ≤ flow`, `aggVal aggCuts flow` is concave on `unitBox V`. -/
theorem concaveOn_aggVal {V : Type*} (aggCuts : Finset (Finset V)) {flow : ℝ}
    (hflow : 0 ≤ flow) : ConcaveOn ℝ (unitBox V) (aggVal aggCuts flow) := by
  refine ⟨convex_unitBox V, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ unitBox V := convex_unitBox V hx hy ha hb hab
  have hx_nn : ∀ S ∈ aggCuts, 0 ≤ ∑ j ∈ S, x j := fun S _ ↦ sum_nonneg_of_mem_unitBox hx S
  have hy_nn : ∀ S ∈ aggCuts, 0 ≤ ∑ j ∈ S, y j := fun S _ ↦ sum_nonneg_of_mem_unitBox hy S
  have hxy_nn : ∀ S ∈ aggCuts, 0 ≤ ∑ j ∈ S, (a • x + b • y) j :=
    fun S _ ↦ sum_nonneg_of_mem_unitBox hxy S
  have hcomb : a * aggCap aggCuts x + b * aggCap aggCuts y ∈
      aggLPSet aggCuts (a • x + b • y) := by
    refine mem_aggLPSet_iff.mpr ⟨by nlinarith [aggCap_nonneg hx_nn, aggCap_nonneg hy_nn],
      by nlinarith [aggCap_le_one aggCuts x, aggCap_le_one aggCuts y], fun S hS ↦ ?_⟩
    have hsum : ∑ j ∈ S, (a • x + b • y) j = a * ∑ j ∈ S, x j + b * ∑ j ∈ S, y j := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]; nlinarith [aggCap_le_sum hS (x := x), aggCap_le_sum hS (x := y)]
  rw [aggVal_eq hflow hx_nn, aggVal_eq hflow hy_nn, aggVal_eq hflow hxy_nn]
  have hle := le_aggCap_of_mem_aggLPSet hcomb
  simp only [smul_eq_mul]; nlinarith

private noncomputable def disaggOptVec {V α : Type*} (walks : Finset α)
    (cuts : α → Finset (Finset V)) (x : V → ℝ) : α → ℝ := by
  classical
  exact fun r ↦
    if r ∈ walks then
      if ∑ r' ∈ walks, aggCap (cuts r') x ≤ 1 then aggCap (cuts r) x
      else aggCap (cuts r) x / ∑ r' ∈ walks, aggCap (cuts r') x
    else 0

private lemma disaggOptVec_mem_disaggLPSet {V α : Type*} {walks : Finset α}
    {cuts : α → Finset (Finset V)} {x : V → ℝ}
    (hx : ∀ r ∈ walks, ∀ S ∈ cuts r, 0 ≤ ∑ j ∈ S, x j) :
    disaggOptVec walks cuts x ∈ disaggLPSet walks cuts x := by
  classical
  let s : ℝ := ∑ r' ∈ walks, aggCap (cuts r') x
  have hcap_nn : ∀ r ∈ walks, 0 ≤ aggCap (cuts r) x := fun r hr ↦ aggCap_nonneg (hx r hr)
  refine mem_disaggLPSet_iff.mpr ⟨?_, ?_, ?_⟩
  · intro r hr; simp only [disaggOptVec, hr, ↓reduceIte]; split_ifs with hs
    · exact ⟨hcap_nn r hr, aggCap_le_one (cuts r) x⟩
    · have hs_gt : 1 < s := lt_of_not_ge hs
      have hs_pos : 0 < s := lt_trans zero_lt_one hs_gt
      exact ⟨div_nonneg (hcap_nn r hr) hs_pos.le,
        (div_le_one hs_pos).mpr ((aggCap_le_one (cuts r) x).trans hs_gt.le)⟩
  · by_cases hs : s ≤ 1
    · exact (Finset.sum_congr rfl fun r hr ↦ by simp [disaggOptVec, hr, hs, s]).le.trans hs
    · have hs_pos : 0 < s := lt_trans zero_lt_one (lt_of_not_ge hs)
      calc ∑ r ∈ walks, disaggOptVec walks cuts x r
          = ∑ r ∈ walks, aggCap (cuts r) x / s :=
            Finset.sum_congr rfl fun r hr ↦ by simp [disaggOptVec, hr, hs, s]
        _ ≤ 1 := by rw [← Finset.sum_div, div_self hs_pos.ne']
  · intro r hr S hS; simp only [disaggOptVec, hr, ↓reduceIte]; split_ifs with hs
    · exact aggCap_le_sum hS
    · exact (div_le_self (hcap_nn r hr) (lt_of_not_ge hs).le).trans (aggCap_le_sum hS)

private lemma sum_disaggOptVec {V α : Type*} {walks : Finset α}
    {cuts : α → Finset (Finset V)} {x : V → ℝ} :
    ∑ r ∈ walks, disaggOptVec walks cuts x r = min 1 (∑ r ∈ walks, aggCap (cuts r) x) := by
  classical
  let s : ℝ := ∑ r' ∈ walks, aggCap (cuts r') x
  by_cases hs : s ≤ 1
  · rw [min_eq_right hs]
    exact Finset.sum_congr rfl fun r hr ↦ by simp [disaggOptVec, hr, hs, s]
  · have hs_gt : 1 < s := lt_of_not_ge hs
    have hs_pos : 0 < s := lt_trans zero_lt_one hs_gt
    rw [min_eq_left hs_gt.le]
    calc ∑ r ∈ walks, disaggOptVec walks cuts x r
        = ∑ r ∈ walks, aggCap (cuts r) x / s :=
          Finset.sum_congr rfl fun r hr ↦ by simp [disaggOptVec, hr, hs, s]
      _ = 1 := by rw [← Finset.sum_div, div_self hs_pos.ne']

private lemma sum_le_min_one_sum_aggCap {V α : Type*} {walks : Finset α}
    {cuts : α → Finset (Finset V)} {x : V → ℝ} {z : α → ℝ}
    (hz : z ∈ disaggLPSet walks cuts x) :
    ∑ r ∈ walks, z r ≤ min 1 (∑ r ∈ walks, aggCap (cuts r) x) := by
  rw [mem_disaggLPSet_iff] at hz
  refine le_min hz.2.1 (Finset.sum_le_sum fun r hr ↦ ?_)
  exact le_aggCap_of_mem_aggLPSet
    (mem_aggLPSet_iff.mpr ⟨(hz.1 r hr).1, (hz.1 r hr).2, hz.2.2 r hr⟩)

/-- Closed-form evaluation of `disaggVal` when `0 ≤ flow` and all disaggregated cut sums are
nonnegative. -/
theorem disaggVal_eq {V α : Type*} {walks : Finset α} {cuts : α → Finset (Finset V)}
    {flow : ℝ} {x : V → ℝ} (hflow : 0 ≤ flow)
    (hx : ∀ r ∈ walks, ∀ S ∈ cuts r, 0 ≤ ∑ j ∈ S, x j) :
    disaggVal walks cuts flow x = flow * min 1 (∑ r ∈ walks, aggCap (cuts r) x) := by
  rw [disaggVal_def]
  have hmem := disaggOptVec_mem_disaggLPSet hx
  have hval : ∑ r ∈ walks, flow * disaggOptVec walks cuts x r =
      flow * min 1 (∑ r ∈ walks, aggCap (cuts r) x) := by
    rw [← Finset.mul_sum, sum_disaggOptVec]
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨disaggOptVec walks cuts x, hmem, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_min_one_sum_aggCap hz) hflow
  · refine le_csSup ⟨flow * min 1 (∑ r ∈ walks, aggCap (cuts r) x), ?_⟩
      ⟨disaggOptVec walks cuts x, hmem, hval⟩
    rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_min_one_sum_aggCap hz) hflow

/-- The supremum defining `disaggVal` is attained by an element of `disaggLPSet`. -/
theorem disaggVal_attained {V α : Type*} {walks : Finset α} {cuts : α → Finset (Finset V)}
    {flow : ℝ} {x : V → ℝ} (hflow : 0 ≤ flow)
    (hx : ∀ r ∈ walks, ∀ S ∈ cuts r, 0 ≤ ∑ j ∈ S, x j) :
    ∃ z ∈ disaggLPSet walks cuts x,
      (∑ r ∈ walks, flow * z r) = disaggVal walks cuts flow x := by
  refine ⟨disaggOptVec walks cuts x, disaggOptVec_mem_disaggLPSet hx, ?_⟩
  rw [← Finset.mul_sum, sum_disaggOptVec, disaggVal_eq hflow hx]

/-- `disaggVal` is nonnegative whenever `0 ≤ flow` and all cut sums are nonnegative. -/
theorem disaggVal_nonneg {V α : Type*} {walks : Finset α} {cuts : α → Finset (Finset V)}
    {flow : ℝ} {x : V → ℝ} (hflow : 0 ≤ flow)
    (hx : ∀ r ∈ walks, ∀ S ∈ cuts r, 0 ≤ ∑ j ∈ S, x j) :
    0 ≤ disaggVal walks cuts flow x := by
  rw [disaggVal_eq hflow hx]
  exact mul_nonneg hflow
    (le_min zero_le_one (Finset.sum_nonneg fun r hr ↦ aggCap_nonneg (hx r hr)))

/-- `disaggVal` is bounded above by `flow` whenever `0 ≤ flow` and all cut sums are nonnegative.
-/
theorem disaggVal_le_flow {V α : Type*} {walks : Finset α} {cuts : α → Finset (Finset V)}
    {flow : ℝ} {x : V → ℝ} (hflow : 0 ≤ flow)
    (hx : ∀ r ∈ walks, ∀ S ∈ cuts r, 0 ≤ ∑ j ∈ S, x j) :
    disaggVal walks cuts flow x ≤ flow := by
  rw [disaggVal_eq hflow hx]
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hflow).trans_eq (mul_one flow)

/-- For `0 ≤ flow`, `disaggVal walks cuts flow` is concave on `unitBox V`. -/
theorem concaveOn_disaggVal {V α : Type*} (walks : Finset α) (cuts : α → Finset (Finset V))
    {flow : ℝ} (hflow : 0 ≤ flow) :
    ConcaveOn ℝ (unitBox V) (disaggVal walks cuts flow) := by
  refine ⟨convex_unitBox V, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ unitBox V := convex_unitBox V hx hy ha hb hab
  have hx_nn : ∀ r ∈ walks, ∀ S ∈ cuts r, 0 ≤ ∑ j ∈ S, x j :=
    fun _ _ S _ ↦ sum_nonneg_of_mem_unitBox hx S
  have hy_nn : ∀ r ∈ walks, ∀ S ∈ cuts r, 0 ≤ ∑ j ∈ S, y j :=
    fun _ _ S _ ↦ sum_nonneg_of_mem_unitBox hy S
  have hxy_nn : ∀ r ∈ walks, ∀ S ∈ cuts r, 0 ≤ ∑ j ∈ S, (a • x + b • y) j :=
    fun _ _ S _ ↦ sum_nonneg_of_mem_unitBox hxy S
  obtain ⟨zx, hzx, hzx_val⟩ := disaggVal_attained hflow hx_nn
  obtain ⟨zy, hzy, hzy_val⟩ := disaggVal_attained hflow hy_nn
  let z : α → ℝ := a • zx + b • zy
  have hz_mem : z ∈ disaggLPSet walks cuts (a • x + b • y) := by
    rw [mem_disaggLPSet_iff] at hzx hzy ⊢
    refine ⟨fun r hr ↦ ?_, ?_, fun r hr S hS ↦ ?_⟩
    · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [(hzx.1 r hr).1, (hzy.1 r hr).1],
        by nlinarith [(hzx.1 r hr).2, (hzy.1 r hr).2]⟩
    · have hsum : ∑ r ∈ walks, z r = a * ∑ r ∈ walks, zx r + b * ∑ r ∈ walks, zy r := by
        simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          Finset.mul_sum]
      rw [hsum]; nlinarith [hzx.2.1, hzy.2.1]
    · have hsum : ∑ j ∈ S, (a • x + b • y) j = a * ∑ j ∈ S, x j + b * ∑ j ∈ S, y j := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          Finset.mul_sum]
      rw [hsum]; simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hzx.2.2 r hr S hS, hzy.2.2 r hr S hS]
  have hz_le : ∑ r ∈ walks, flow * z r ≤ disaggVal walks cuts flow (a • x + b • y) := by
    rw [disaggVal_eq hflow hxy_nn, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_min_one_sum_aggCap hz_mem) hflow
  have hlin : a * disaggVal walks cuts flow x + b * disaggVal walks cuts flow y =
      ∑ r ∈ walks, flow * z r := by
    rw [← hzx_val, ← hzy_val]
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  simpa only [smul_eq_mul, hlin] using hz_le

/-- `inst.aggV q` is concave on `unitBox V`. -/
theorem FRLPInstance.concaveOn_aggV {V Q : Type*} (inst : FRLPInstance V Q) (q : Q) :
    ConcaveOn ℝ (unitBox V) (inst.aggV q) :=
  concaveOn_aggVal _ (inst.demand q).flow_nonneg

/-- `inst.disaggV q` is concave on `unitBox V`. -/
theorem FRLPInstance.concaveOn_disaggV {V Q : Type*} (inst : FRLPInstance V Q) (q : Q) :
    ConcaveOn ℝ (unitBox V) (inst.disaggV q) :=
  concaveOn_disaggVal _ _ (inst.demand q).flow_nonneg

/-- `cinst.aggV q` is concave on `unitBox V`. -/
theorem CyclicFRLPInstance.concaveOn_aggV {V Q : Type*} (cinst : CyclicFRLPInstance V Q) (q : Q) :
    ConcaveOn ℝ (unitBox V) (cinst.aggV q) :=
  concaveOn_aggVal _ (cinst.demand q).flow_nonneg

/-- `cinst.disaggV q` is concave on `unitBox V`. -/
theorem CyclicFRLPInstance.concaveOn_disaggV {V Q : Type*} (cinst : CyclicFRLPInstance V Q)
    (q : Q) : ConcaveOn ℝ (unitBox V) (cinst.disaggV q) :=
  concaveOn_disaggVal _ _ (cinst.demand q).flow_nonneg

end LPEvaluations

/-! ### Binary evaluations, MIP equivalences, and all-demand covering -/

section BinaryAndMIP

private lemma ite_congr_prop {α : Type*} {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) (a b : α) : (if P then a else b) = (if Q then a else b) := by
  by_cases hP : P
  · have hQ : Q := h.mp hP; simp [hP, hQ]
  · have hQ : ¬ Q := mt h.mpr hP; simp [hP, hQ]

private lemma sum_binary_zero_or_ge_one {V : Type*} {x : V → ℝ} (hx : x ∈ binaryCube V)
    (S : Finset V) : (∑ j ∈ S, x j = 0) ∨ (1 ≤ ∑ j ∈ S, x j) := by
  by_cases hex : ∃ j ∈ S, x j = 1
  · obtain ⟨j, hjS, hj1⟩ := hex
    exact Or.inr (hj1.symm.le.trans
      (Finset.single_le_sum (fun k _ ↦ (binaryCube_subset_unitBox V hx k).1) hjS))
  · push Not at hex
    exact Or.inl (Finset.sum_eq_zero fun j hjS ↦
      (mem_binaryCube_iff.mp hx j).elim id fun h1 ↦ False.elim (hex j hjS h1))

private lemma aggCap_binary_eq_ite {V : Type*} (C : Finset (Finset V)) {x : V → ℝ}
    (hx : x ∈ binaryCube V) [Decidable (∀ S ∈ C, 1 ≤ ∑ j ∈ S, x j)] :
    aggCap C x = if ∀ S ∈ C, 1 ≤ ∑ j ∈ S, x j then 1 else 0 := by
  have hx_nn : ∀ S ∈ C, 0 ≤ ∑ j ∈ S, x j :=
    fun S _ ↦ sum_nonneg_of_mem_unitBox (binaryCube_subset_unitBox V hx) S
  split_ifs with hcov
  · exact le_antisymm (aggCap_le_one C x) (le_aggCap_of_mem_aggLPSet
      (mem_aggLPSet_iff.mpr ⟨zero_le_one, le_rfl, hcov⟩))
  · push Not at hcov; obtain ⟨S, hSC, hSlt⟩ := hcov
    have hS0 : ∑ j ∈ S, x j = 0 := (sum_binary_zero_or_ge_one hx S).elim id fun h1 ↦ by linarith
    exact le_antisymm ((aggCap_le_sum hSC).trans_eq hS0) (aggCap_nonneg hx_nn)

private lemma disaggVal_binary_eq_ite {V α : Type*} (walks : Finset α)
    (cuts : α → Finset (Finset V)) {flow : ℝ} (hflow : 0 ≤ flow) {x : V → ℝ}
    (hx : x ∈ binaryCube V) [Decidable (∃ r ∈ walks, ∀ S ∈ cuts r, 1 ≤ ∑ j ∈ S, x j)] :
    disaggVal walks cuts flow x =
      if ∃ r ∈ walks, ∀ S ∈ cuts r, 1 ≤ ∑ j ∈ S, x j then flow else 0 := by
  classical
  have hx_nn : ∀ r ∈ walks, ∀ S ∈ cuts r, 0 ≤ ∑ j ∈ S, x j :=
    fun _ _ S _ ↦ sum_nonneg_of_mem_unitBox (binaryCube_subset_unitBox V hx) S
  rw [disaggVal_eq hflow hx_nn]; split_ifs with hex
  · obtain ⟨r₀, hr₀, hcov⟩ := hex
    have hcap1 : aggCap (cuts r₀) x = 1 := by
      rw [aggCap_binary_eq_ite (cuts r₀) hx]; split_ifs; rfl
    have hsum1 : 1 ≤ ∑ r ∈ walks, aggCap (cuts r) x :=
      hcap1.symm.le.trans
        (Finset.single_le_sum (fun r hr ↦ aggCap_nonneg (hx_nn r hr)) hr₀)
    rw [min_eq_left hsum1, mul_one]
  · have hzero : ∑ r ∈ walks, aggCap (cuts r) x = 0 := Finset.sum_eq_zero fun r hr ↦ by
      have hnot : ¬ ∀ S ∈ cuts r, 1 ≤ ∑ j ∈ S, x j := fun h ↦ hex ⟨r, hr, h⟩
      rw [aggCap_binary_eq_ite (cuts r) hx]; simp [hnot]
    rw [hzero, min_eq_right zero_le_one, mul_zero]

/-- On binary placements `x ∈ binaryCube V`, `cinst.aggV q x` equals the demand flow if `q` is
served and `0` otherwise. -/
theorem CyclicFRLPInstance.aggV_of_mem_binaryCube {V Q : Type*} (cinst : CyclicFRLPInstance V Q)
    (q : Q) {x : V → ℝ} (hx : x ∈ binaryCube V)
    [Decidable ((cinst.demand q).IsServed cinst.travelRange (stationSupport x))] :
    cinst.aggV q x =
      if (cinst.demand q).IsServed cinst.travelRange (stationSupport x) then
        (cinst.demand q).flow
      else 0 := by
  classical
  rw [CyclicFRLPInstance.aggV_def,
    aggVal_eq (cinst.demand q).flow_nonneg
      (fun S _ ↦ sum_nonneg_of_mem_unitBox (binaryCube_subset_unitBox V hx) S),
    aggCap_binary_eq_ite _ hx]
  have hmul : (cinst.demand q).flow *
      (if ∀ S ∈ (cinst.demand q).aggCutFamily cinst.travelRange, 1 ≤ ∑ j ∈ S, x j
        then (1 : ℝ) else 0) =
      if ∀ S ∈ (cinst.demand q).aggCutFamily cinst.travelRange, 1 ≤ ∑ j ∈ S, x j
        then (cinst.demand q).flow else 0 := by
    split_ifs <;> ring
  exact hmul.trans (ite_congr_prop
    ((cinst.demand q).isServed_stationSupport_iff cinst.travelRange_nonneg hx).symm _ _)

/-- On binary placements `x ∈ binaryCube V`, `cinst.disaggV q x` equals the demand flow if `q` is
served and `0` otherwise. -/
theorem CyclicFRLPInstance.disaggV_of_mem_binaryCube {V Q : Type*}
    (cinst : CyclicFRLPInstance V Q) (q : Q) {x : V → ℝ} (hx : x ∈ binaryCube V)
    [Decidable ((cinst.demand q).IsServed cinst.travelRange (stationSupport x))] :
    cinst.disaggV q x =
      if (cinst.demand q).IsServed cinst.travelRange (stationSupport x) then
        (cinst.demand q).flow
      else 0 := by
  classical
  rw [CyclicFRLPInstance.disaggV_def, disaggVal_binary_eq_ite _ _ (cinst.demand q).flow_nonneg hx]
  refine ite_congr_prop ?_ _ _
  rw [CyclicDemand.isServed_iff]
  exact (exists_congr fun c ↦ and_congr_right fun _ ↦
    cinst.dnet.isCycleTraversable_stationSupport_iff cinst.travelRange_nonneg hx c).symm

/-- On binary placements `x ∈ binaryCube V`, `cinst.disaggV q x = cinst.aggV q x`. -/
theorem CyclicFRLPInstance.disaggV_eq_aggV_of_mem_binaryCube {V Q : Type*}
    (cinst : CyclicFRLPInstance V Q) (q : Q) {x : V → ℝ} (hx : x ∈ binaryCube V) :
    cinst.disaggV q x = cinst.aggV q x := by
  classical
  rw [cinst.disaggV_of_mem_binaryCube q hx, cinst.aggV_of_mem_binaryCube q hx]

/-- On binary placements `x ∈ binaryCube V`, `inst.aggV q x` equals the demand flow if `q` is
served and `0` otherwise. -/
theorem FRLPInstance.aggV_of_mem_binaryCube {V Q : Type*} (inst : FRLPInstance V Q) (q : Q)
    {x : V → ℝ} (hx : x ∈ binaryCube V)
    [Decidable ((inst.demand q).IsServed inst.travelRange (stationSupport x))] :
    inst.aggV q x =
      if (inst.demand q).IsServed inst.travelRange (stationSupport x) then
        (inst.demand q).flow
      else 0 := by
  classical
  rw [← inst.toCyclicFRLPInstance_aggV q x,
    inst.toCyclicFRLPInstance.aggV_of_mem_binaryCube q hx]
  simp only [FRLPInstance.toCyclicFRLPInstance_demand,
    FRLPInstance.toCyclicFRLPInstance_travelRange, FRLPDemand.toCyclicDemand_flow]
  exact ite_congr_prop FRLPDemand.toCyclicDemand_isServed_iff _ _

/-- On binary placements `x ∈ binaryCube V`, `inst.disaggV q x` equals the demand flow if `q` is
served and `0` otherwise. -/
theorem FRLPInstance.disaggV_of_mem_binaryCube {V Q : Type*} (inst : FRLPInstance V Q) (q : Q)
    {x : V → ℝ} (hx : x ∈ binaryCube V)
    [Decidable ((inst.demand q).IsServed inst.travelRange (stationSupport x))] :
    inst.disaggV q x =
      if (inst.demand q).IsServed inst.travelRange (stationSupport x) then
        (inst.demand q).flow
      else 0 := by
  classical
  rw [← inst.toCyclicFRLPInstance_disaggV q x,
    inst.toCyclicFRLPInstance.disaggV_of_mem_binaryCube q hx]
  simp only [FRLPInstance.toCyclicFRLPInstance_demand,
    FRLPInstance.toCyclicFRLPInstance_travelRange, FRLPDemand.toCyclicDemand_flow]
  exact ite_congr_prop FRLPDemand.toCyclicDemand_isServed_iff _ _

/-- On binary placements `x ∈ binaryCube V`, `inst.disaggV q x = inst.aggV q x`. -/
theorem FRLPInstance.disaggV_eq_aggV_of_mem_binaryCube {V Q : Type*} (inst : FRLPInstance V Q)
    (q : Q) {x : V → ℝ} (hx : x ∈ binaryCube V) :
    inst.disaggV q x = inst.aggV q x := by
  classical
  rw [inst.disaggV_of_mem_binaryCube q hx, inst.aggV_of_mem_binaryCube q hx]

/-! #### MIP reformulation equivalences -/

private lemma sSup_ip_eq_sSup_val {X Z : Type*} {S : Set X} {Feas : X → Z → Prop}
    {obj : Z → ℝ} {val : X → ℝ} {M : ℝ}
    (hdom : ∀ {x z}, Feas x z → x ∈ S)
    (hatt : ∀ {x}, x ∈ S → ∃ z, Feas x z ∧ obj z = val x)
    (hle : ∀ {x z}, Feas x z → obj z ≤ val x)
    (hbdd : ∀ {x}, x ∈ S → val x ≤ M) :
    sSup {r : ℝ | ∃ x z, Feas x z ∧ obj z = r} = sSup (val '' S) := by
  by_cases hne : S.Nonempty
  · have hbdd_val : BddAbove (val '' S) := ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hbdd hx⟩
    have hbdd_ip : BddAbove {r : ℝ | ∃ x z, Feas x z ∧ obj z = r} :=
      ⟨M, by rintro _ ⟨x, z, hf, rfl⟩; exact (hle hf).trans (hbdd (hdom hf))⟩
    have ⟨x₀, hx₀⟩ := hne
    obtain ⟨z₀, hz₀, _⟩ := hatt hx₀
    refine le_antisymm (csSup_le ⟨_, ⟨x₀, z₀, hz₀, rfl⟩⟩ ?_)
      (csSup_le (Set.Nonempty.image val hne) ?_)
    · rintro _ ⟨x, z, hf, rfl⟩; exact (hle hf).trans (le_csSup hbdd_val ⟨x, hdom hf, rfl⟩)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hf, hobj⟩ := hatt hx; exact le_csSup hbdd_ip ⟨x, z, hf, hobj⟩
  · have hemp : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hset : {r : ℝ | ∃ x z, Feas x z ∧ obj z = r} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, _, hf, _⟩; exact hne ⟨x, hdom hf⟩
    rw [hemp, hset]; simp

private lemma isOptimal_ip_iff_val {X Z : Type*} {S : Set X} {Feas : X → Z → Prop}
    {obj : Z → ℝ} {val : X → ℝ} {M : ℝ}
    (hdom : ∀ {x z}, Feas x z → x ∈ S)
    (hatt : ∀ {x}, x ∈ S → ∃ z, Feas x z ∧ obj z = val x)
    (hle : ∀ {x z}, Feas x z → obj z ≤ val x)
    (hbdd : ∀ {x}, x ∈ S → val x ≤ M) (x : X) :
    (∃ z, Feas x z ∧ obj z = sSup {r : ℝ | ∃ x' z', Feas x' z' ∧ obj z' = r}) ↔
      x ∈ S ∧ val x = sSup (val '' S) := by
  rw [sSup_ip_eq_sSup_val hdom hatt hle hbdd]
  constructor
  · rintro ⟨z, hf, hopt⟩
    have hbdd_val : BddAbove (val '' S) := ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact hbdd hy⟩
    exact ⟨hdom hf, le_antisymm (le_csSup hbdd_val ⟨x, hdom hf, rfl⟩) (hopt ▸ hle hf)⟩
  · rintro ⟨hx, hopt⟩
    obtain ⟨z, hf, hobj⟩ := hatt hx; exact ⟨z, hf, hobj.trans hopt⟩

private lemma disagg_subprob_binary_attained {V α : Type*} (walks : Finset α)
    (cuts : α → Finset (Finset V)) {flow : ℝ} (hflow : 0 ≤ flow) {x : V → ℝ}
    (hx : x ∈ binaryCube V) :
    ∃ zq : walks → ℝ,
      (∀ r, zq r = 0 ∨ zq r = 1) ∧ (∑ r : walks, zq r ≤ 1) ∧
      (∀ r : walks, ∀ S ∈ cuts r.1, zq r ≤ ∑ j ∈ S, x j) ∧
      (∑ r : walks, flow * zq r = disaggVal walks cuts flow x) := by
  classical
  rw [disaggVal_binary_eq_ite walks cuts hflow hx]; split_ifs with hex
  · obtain ⟨r₀, hr₀, hcov⟩ := hex
    let r₀' : walks := ⟨r₀, hr₀⟩
    refine ⟨fun r ↦ if r = r₀' then 1 else 0, fun r ↦ by dsimp only; split_ifs <;> simp,
      by simp, ?_, by simp⟩
    intro r S hS; dsimp only; split_ifs with hr
    · subst hr; exact hcov S hS
    · exact sum_nonneg_of_mem_unitBox (binaryCube_subset_unitBox V hx) S
  · exact ⟨fun _ ↦ 0, fun _ ↦ Or.inl rfl, by simp,
      fun _ S _ ↦ sum_nonneg_of_mem_unitBox (binaryCube_subset_unitBox V hx) S, by simp⟩

private lemma disagg_subprob_binary_le {V α : Type*} (walks : Finset α)
    (cuts : α → Finset (Finset V)) {flow : ℝ} (hflow : 0 ≤ flow) {x : V → ℝ}
    (hx : x ∈ unitBox V) {zq : walks → ℝ}
    (hz01 : ∀ r, zq r = 0 ∨ zq r = 1) (hzsum : ∑ r : walks, zq r ≤ 1)
    (hzcut : ∀ r : walks, ∀ S ∈ cuts r.1, zq r ≤ ∑ j ∈ S, x j) :
    ∑ r : walks, flow * zq r ≤ disaggVal walks cuts flow x := by
  classical
  have hmem : (fun r ↦ if hr : r ∈ walks then zq ⟨r, hr⟩ else 0) ∈ disaggLPSet walks cuts x := by
    refine mem_disaggLPSet_iff.mpr ⟨fun r hr ↦ ?_, ?_, fun r hr S hS ↦ ?_⟩
    · simp only [hr, ↓reduceDIte]; rcases hz01 ⟨r, hr⟩ with h | h <;> simp [h]
    · have heq : ∑ r ∈ walks, (if hr : r ∈ walks then zq ⟨r, hr⟩ else 0) = ∑ r : walks, zq r := by
        rw [← Finset.sum_attach walks]; exact Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
      exact heq.le.trans hzsum
    · simp only [hr, ↓reduceDIte]; exact hzcut ⟨r, hr⟩ S hS
  have hobj : ∑ r : walks, flow * zq r =
      ∑ r ∈ walks, flow * (if hr : r ∈ walks then zq ⟨r, hr⟩ else 0) := by
    rw [← Finset.sum_attach walks]; exact Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
  rw [hobj, disaggVal_eq hflow (fun _ _ S _ ↦ sum_nonneg_of_mem_unitBox hx S), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_min_one_sum_aggCap hmem) hflow

private lemma cyclic_disagg_hatt {V Q : Type*} [Fintype Q] (cinst : CyclicFRLPInstance V Q)
    {x : V → ℝ} (hx : x ∈ cinst.feasiblePlacements) :
    ∃ z, cinst.IsDisaggIPFeasible x z ∧ cinst.disaggObj z = ∑ q : Q, cinst.disaggV q x := by
  have hxbin := (CyclicFRLPInstance.mem_feasiblePlacements_iff.mp hx).2
  have hq := fun q : Q ↦ disagg_subprob_binary_attained (cinst.demand q).cycles
    ((cinst.demand q).disaggCutFamily cinst.travelRange) (cinst.demand q).flow_nonneg hxbin
  choose z hz01 hzsum hzcut hzobj using hq
  exact ⟨z, CyclicFRLPInstance.isDisaggIPFeasible_iff.mpr ⟨hx, hz01, hzsum, hzcut⟩,
    Finset.sum_congr rfl fun q _ ↦ hzobj q⟩

private lemma cyclic_disagg_hle {V Q : Type*} [Fintype Q] (cinst : CyclicFRLPInstance V Q)
    {x : V → ℝ} {z : ∀ q : Q, (cinst.demand q).cycles → ℝ} (hf : cinst.IsDisaggIPFeasible x z) :
    cinst.disaggObj z ≤ ∑ q : Q, cinst.disaggV q x := by
  obtain ⟨hx, hz01, hzsum, hzcut⟩ := CyclicFRLPInstance.isDisaggIPFeasible_iff.mp hf
  have hxbox := binaryCube_subset_unitBox V (CyclicFRLPInstance.mem_feasiblePlacements_iff.mp hx).2
  exact Finset.sum_le_sum fun q _ ↦ disagg_subprob_binary_le _ _ (cinst.demand q).flow_nonneg
    hxbox (hz01 q) (hzsum q) (hzcut q)

private lemma cyclic_agg_hatt {V Q : Type*} [Fintype Q] (cinst : CyclicFRLPInstance V Q)
    {x : V → ℝ} (hx : x ∈ cinst.feasiblePlacements) :
    ∃ y, cinst.IsAggIPFeasible x y ∧ cinst.aggObj y = ∑ q : Q, cinst.aggV q x := by
  classical
  have hxbin := (CyclicFRLPInstance.mem_feasiblePlacements_iff.mp hx).2
  let y : Q → ℝ := fun q ↦
    if (cinst.demand q).IsServed cinst.travelRange (stationSupport x) then 1 else 0
  refine ⟨y, CyclicFRLPInstance.isAggIPFeasible_iff.mpr ⟨hx, fun q ↦ ?_, fun q S hS ↦ ?_⟩, ?_⟩
  · dsimp only [y]; split_ifs <;> simp
  · dsimp only [y]; split_ifs with hs
    · exact ((cinst.demand q).isServed_stationSupport_iff
        cinst.travelRange_nonneg hxbin).mp hs S hS
    · exact sum_nonneg_of_mem_unitBox (binaryCube_subset_unitBox V hxbin) S
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [cinst.aggV_of_mem_binaryCube q hxbin]; dsimp only [y]; split_ifs <;> ring

private lemma cyclic_agg_hle {V Q : Type*} [Fintype Q] (cinst : CyclicFRLPInstance V Q)
    {x : V → ℝ} {y : Q → ℝ} (hf : cinst.IsAggIPFeasible x y) :
    cinst.aggObj y ≤ ∑ q : Q, cinst.aggV q x := by
  obtain ⟨hx, hy01, hycut⟩ := CyclicFRLPInstance.isAggIPFeasible_iff.mp hf
  have hxbox := binaryCube_subset_unitBox V (CyclicFRLPInstance.mem_feasiblePlacements_iff.mp hx).2
  refine Finset.sum_le_sum fun q _ ↦ ?_
  have hmem : y q ∈ aggLPSet ((cinst.demand q).aggCutFamily cinst.travelRange) x := by
    refine mem_aggLPSet_iff.mpr ⟨?_, ?_, hycut q⟩ <;> (rcases hy01 q with h | h <;> simp [h])
  rw [CyclicFRLPInstance.aggV_def, aggVal_eq (cinst.demand q).flow_nonneg
    fun S _ ↦ sum_nonneg_of_mem_unitBox hxbox S]
  exact mul_le_mul_of_nonneg_left (le_aggCap_of_mem_aggLPSet hmem) (cinst.demand q).flow_nonneg

private lemma orig_disagg_hatt {V Q : Type*} [Fintype Q] (inst : FRLPInstance V Q)
    {x : V → ℝ} (hx : x ∈ inst.feasiblePlacements) :
    ∃ z, inst.IsDisaggIPFeasible x z ∧ inst.disaggObj z = ∑ q : Q, inst.disaggV q x := by
  have hxbin := (FRLPInstance.mem_feasiblePlacements_iff.mp hx).2
  have hq := fun q : Q ↦ disagg_subprob_binary_attained (inst.demand q).paths
    ((inst.demand q).disaggCutFamily inst.travelRange) (inst.demand q).flow_nonneg hxbin
  choose z hz01 hzsum hzcut hzobj using hq
  exact ⟨z, FRLPInstance.isDisaggIPFeasible_iff.mpr ⟨hx, hz01, hzsum, hzcut⟩,
    Finset.sum_congr rfl fun q _ ↦ hzobj q⟩

private lemma orig_disagg_hle {V Q : Type*} [Fintype Q] (inst : FRLPInstance V Q)
    {x : V → ℝ} {z : ∀ q : Q, (inst.demand q).paths → ℝ} (hf : inst.IsDisaggIPFeasible x z) :
    inst.disaggObj z ≤ ∑ q : Q, inst.disaggV q x := by
  obtain ⟨hx, hz01, hzsum, hzcut⟩ := FRLPInstance.isDisaggIPFeasible_iff.mp hf
  have hxbox := binaryCube_subset_unitBox V (FRLPInstance.mem_feasiblePlacements_iff.mp hx).2
  exact Finset.sum_le_sum fun q _ ↦ disagg_subprob_binary_le _ _ (inst.demand q).flow_nonneg
    hxbox (hz01 q) (hzsum q) (hzcut q)

/-- The cyclic disaggregated MIP optimal value equals its value-function MIP optimal value. -/
theorem CyclicFRLPInstance.disaggIPOptVal_eq_disaggValIPOptVal {V Q : Type*} [Fintype Q]
    (cinst : CyclicFRLPInstance V Q) : cinst.disaggIPOptVal = cinst.disaggValIPOptVal :=
  sSup_ip_eq_sSup_val (fun hf ↦ (CyclicFRLPInstance.isDisaggIPFeasible_iff.mp hf).1)
    (cyclic_disagg_hatt cinst) (cyclic_disagg_hle cinst) fun hx ↦ Finset.sum_le_sum fun q _ ↦
      disaggVal_le_flow (cinst.demand q).flow_nonneg fun _ _ S _ ↦ sum_nonneg_of_mem_unitBox
        (binaryCube_subset_unitBox V (CyclicFRLPInstance.mem_feasiblePlacements_iff.mp hx).2) S

/-- Optimal placement equivalence for the cyclic disaggregated MIP. -/
theorem CyclicFRLPInstance.isOptimal_disaggIP_iff {V Q : Type*} [Fintype Q]
    (cinst : CyclicFRLPInstance V Q) {x : V → ℝ} :
    (∃ z, cinst.IsDisaggIPFeasible x z ∧ cinst.disaggObj z = cinst.disaggIPOptVal) ↔
      x ∈ cinst.feasiblePlacements ∧ ∑ q : Q, cinst.disaggV q x = cinst.disaggValIPOptVal :=
  isOptimal_ip_iff_val (fun hf ↦ (CyclicFRLPInstance.isDisaggIPFeasible_iff.mp hf).1)
    (cyclic_disagg_hatt cinst) (cyclic_disagg_hle cinst) (fun hx ↦ Finset.sum_le_sum fun q _ ↦
      disaggVal_le_flow (cinst.demand q).flow_nonneg fun _ _ S _ ↦ sum_nonneg_of_mem_unitBox
        (binaryCube_subset_unitBox V (CyclicFRLPInstance.mem_feasiblePlacements_iff.mp hx).2) S) x

/-- The cyclic aggregated MIP optimal value equals its value-function MIP optimal value. -/
theorem CyclicFRLPInstance.aggIPOptVal_eq_aggValIPOptVal {V Q : Type*} [Fintype Q]
    (cinst : CyclicFRLPInstance V Q) : cinst.aggIPOptVal = cinst.aggValIPOptVal :=
  sSup_ip_eq_sSup_val (fun hf ↦ (CyclicFRLPInstance.isAggIPFeasible_iff.mp hf).1)
    (cyclic_agg_hatt cinst) (cyclic_agg_hle cinst) fun hx ↦ Finset.sum_le_sum fun q _ ↦
      aggVal_le_flow (cinst.demand q).flow_nonneg fun S _ ↦ sum_nonneg_of_mem_unitBox
        (binaryCube_subset_unitBox V (CyclicFRLPInstance.mem_feasiblePlacements_iff.mp hx).2) S

/-- Optimal placement equivalence for the cyclic aggregated MIP. -/
theorem CyclicFRLPInstance.isOptimal_aggIP_iff {V Q : Type*} [Fintype Q]
    (cinst : CyclicFRLPInstance V Q) {x : V → ℝ} :
    (∃ y, cinst.IsAggIPFeasible x y ∧ cinst.aggObj y = cinst.aggIPOptVal) ↔
      x ∈ cinst.feasiblePlacements ∧ ∑ q : Q, cinst.aggV q x = cinst.aggValIPOptVal :=
  isOptimal_ip_iff_val (fun hf ↦ (CyclicFRLPInstance.isAggIPFeasible_iff.mp hf).1)
    (cyclic_agg_hatt cinst) (cyclic_agg_hle cinst) (fun hx ↦ Finset.sum_le_sum fun q _ ↦
      aggVal_le_flow (cinst.demand q).flow_nonneg fun S _ ↦ sum_nonneg_of_mem_unitBox
        (binaryCube_subset_unitBox V (CyclicFRLPInstance.mem_feasiblePlacements_iff.mp hx).2) S) x

/-- The cyclic disaggregated and aggregated value-function MIPs have the same optimal value. -/
theorem CyclicFRLPInstance.disaggValIPOptVal_eq_aggValIPOptVal {V Q : Type*} [Fintype Q]
    (cinst : CyclicFRLPInstance V Q) : cinst.disaggValIPOptVal = cinst.aggValIPOptVal := by
  rw [CyclicFRLPInstance.disaggValIPOptVal_def, CyclicFRLPInstance.aggValIPOptVal_def]; congr 1
  exact Set.image_congr fun x hx ↦ Finset.sum_congr rfl fun q _ ↦
    cinst.disaggV_eq_aggV_of_mem_binaryCube q
      (CyclicFRLPInstance.mem_feasiblePlacements_iff.mp hx).2

/-- The cyclic disaggregated and aggregated MIPs have the same optimal value. -/
theorem CyclicFRLPInstance.disaggIPOptVal_eq_aggIPOptVal {V Q : Type*} [Fintype Q]
    (cinst : CyclicFRLPInstance V Q) : cinst.disaggIPOptVal = cinst.aggIPOptVal := by
  rw [cinst.disaggIPOptVal_eq_disaggValIPOptVal, cinst.disaggValIPOptVal_eq_aggValIPOptVal,
    cinst.aggIPOptVal_eq_aggValIPOptVal]

/-- The disaggregated MIP optimal value equals the disaggregated value-function MIP optimal value.
-/
theorem FRLPInstance.disaggIPOptVal_eq_disaggValIPOptVal {V Q : Type*} [Fintype Q]
    (inst : FRLPInstance V Q) : inst.disaggIPOptVal = inst.disaggValIPOptVal :=
  sSup_ip_eq_sSup_val (fun hf ↦ (FRLPInstance.isDisaggIPFeasible_iff.mp hf).1)
    (orig_disagg_hatt inst) (orig_disagg_hle inst) fun hx ↦ Finset.sum_le_sum fun q _ ↦
      disaggVal_le_flow (inst.demand q).flow_nonneg fun _ _ S _ ↦ sum_nonneg_of_mem_unitBox
        (binaryCube_subset_unitBox V (FRLPInstance.mem_feasiblePlacements_iff.mp hx).2) S

/-- A placement `x` is optimal for the disaggregated MIP iff it is feasible and optimal for the
disaggregated value-function MIP. -/
theorem FRLPInstance.isOptimal_disaggIP_iff {V Q : Type*} [Fintype Q] (inst : FRLPInstance V Q)
    {x : V → ℝ} :
    (∃ z, inst.IsDisaggIPFeasible x z ∧ inst.disaggObj z = inst.disaggIPOptVal) ↔
      x ∈ inst.feasiblePlacements ∧ ∑ q : Q, inst.disaggV q x = inst.disaggValIPOptVal :=
  isOptimal_ip_iff_val (fun hf ↦ (FRLPInstance.isDisaggIPFeasible_iff.mp hf).1)
    (orig_disagg_hatt inst) (orig_disagg_hle inst) (fun hx ↦ Finset.sum_le_sum fun q _ ↦
      disaggVal_le_flow (inst.demand q).flow_nonneg fun _ _ S _ ↦ sum_nonneg_of_mem_unitBox
        (binaryCube_subset_unitBox V (FRLPInstance.mem_feasiblePlacements_iff.mp hx).2) S) x

private lemma toCyclic_aggIPOptVal {V Q : Type*} [Fintype Q] (inst : FRLPInstance V Q) :
    inst.toCyclicFRLPInstance.aggIPOptVal = inst.aggIPOptVal := by
  simp [CyclicFRLPInstance.aggIPOptVal_def, FRLPInstance.aggIPOptVal_def,
    CyclicFRLPInstance.aggObj_def, FRLPInstance.aggObj_def]

/-- The aggregated MIP optimal value equals the aggregated value-function MIP optimal value. -/
theorem FRLPInstance.aggIPOptVal_eq_aggValIPOptVal {V Q : Type*} [Fintype Q]
    (inst : FRLPInstance V Q) : inst.aggIPOptVal = inst.aggValIPOptVal := by
  simpa [toCyclic_aggIPOptVal, CyclicFRLPInstance.aggValIPOptVal_def,
    FRLPInstance.aggValIPOptVal_def] using
    inst.toCyclicFRLPInstance.aggIPOptVal_eq_aggValIPOptVal

/-- A placement `x` is optimal for the aggregated MIP iff it is feasible and optimal for the
aggregated value-function MIP. -/
theorem FRLPInstance.isOptimal_aggIP_iff {V Q : Type*} [Fintype Q] (inst : FRLPInstance V Q)
    {x : V → ℝ} :
    (∃ y, inst.IsAggIPFeasible x y ∧ inst.aggObj y = inst.aggIPOptVal) ↔
      x ∈ inst.feasiblePlacements ∧ ∑ q : Q, inst.aggV q x = inst.aggValIPOptVal := by
  simpa [toCyclic_aggIPOptVal, CyclicFRLPInstance.isAggIPFeasible_iff,
    FRLPInstance.isAggIPFeasible_iff, CyclicFRLPInstance.aggObj_def, FRLPInstance.aggObj_def,
    CyclicFRLPInstance.aggValIPOptVal_def, FRLPInstance.aggValIPOptVal_def] using
    inst.toCyclicFRLPInstance.isOptimal_aggIP_iff (x := x)

/-- The disaggregated and aggregated value-function MIPs have the same optimal value. -/
theorem FRLPInstance.disaggValIPOptVal_eq_aggValIPOptVal {V Q : Type*} [Fintype Q]
    (inst : FRLPInstance V Q) : inst.disaggValIPOptVal = inst.aggValIPOptVal := by
  simpa [CyclicFRLPInstance.disaggValIPOptVal_def, FRLPInstance.disaggValIPOptVal_def,
    CyclicFRLPInstance.aggValIPOptVal_def, FRLPInstance.aggValIPOptVal_def] using
    inst.toCyclicFRLPInstance.disaggValIPOptVal_eq_aggValIPOptVal

/-- The disaggregated and aggregated MIPs have the same optimal value. -/
theorem FRLPInstance.disaggIPOptVal_eq_aggIPOptVal {V Q : Type*} [Fintype Q]
    (inst : FRLPInstance V Q) : inst.disaggIPOptVal = inst.aggIPOptVal := by
  rw [inst.disaggIPOptVal_eq_disaggValIPOptVal, inst.disaggValIPOptVal_eq_aggValIPOptVal,
    inst.aggIPOptVal_eq_aggValIPOptVal]

/-- When every demand has a single allowable route, the disaggregated and aggregated MIPs
coincide via an objective-preserving bijection of feasible solutions. -/
theorem FRLPInstance.singletonPaths_disagg_agg_equiv {V Q : Type*} [Fintype Q]
    (inst : FRLPInstance V Q)
    (r : ∀ q : Q, inst.net.graph.Walk (inst.demand q).origin (inst.demand q).dest)
    (hsingle : ∀ q : Q, (inst.demand q).paths = {r q}) :
    ∃ e : {p : (V → ℝ) × (∀ q : Q, (inst.demand q).paths → ℝ) //
            inst.IsDisaggIPFeasible p.1 p.2} ≃
          {p : (V → ℝ) × (Q → ℝ) // inst.IsAggIPFeasible p.1 p.2},
      ∀ p, (e p).1.1 = p.1.1 ∧ inst.aggObj (e p).1.2 = inst.disaggObj p.1.2 := by
  have hr_mem : ∀ q, r q ∈ (inst.demand q).paths := fun q ↦ by
    rw [hsingle q]; exact Finset.mem_singleton_self _
  have hr_eq : ∀ q (s : (inst.demand q).paths), s = ⟨r q, hr_mem q⟩ := fun q s ↦
    Subtype.ext (Finset.mem_singleton.mp (hsingle q ▸ s.2))
  let toFun : {p : (V → ℝ) × (∀ q : Q, (inst.demand q).paths → ℝ) //
      inst.IsDisaggIPFeasible p.1 p.2} →
      {p : (V → ℝ) × (Q → ℝ) // inst.IsAggIPFeasible p.1 p.2} := fun p ↦
    ⟨(p.1.1, fun q ↦ p.1.2 q ⟨r q, hr_mem q⟩), by
      obtain ⟨hx, hz01, _, hzcut⟩ := FRLPInstance.isDisaggIPFeasible_iff.mp p.2
      refine FRLPInstance.isAggIPFeasible_iff.mpr ⟨hx, fun q ↦ hz01 q ⟨r q, hr_mem q⟩,
        fun q S hS ↦ ?_⟩
      rw [(inst.demand q).aggCutFamily_singleton inst.travelRange (hsingle q)] at hS
      exact hzcut q ⟨r q, hr_mem q⟩ S hS⟩
  let invFun : {p : (V → ℝ) × (Q → ℝ) // inst.IsAggIPFeasible p.1 p.2} →
      {p : (V → ℝ) × (∀ q : Q, (inst.demand q).paths → ℝ) //
        inst.IsDisaggIPFeasible p.1 p.2} := fun p ↦
    ⟨(p.1.1, fun q _ ↦ p.1.2 q), by
      obtain ⟨hx, hy01, hycut⟩ := FRLPInstance.isAggIPFeasible_iff.mp p.2
      refine FRLPInstance.isDisaggIPFeasible_iff.mpr ⟨hx, fun q _ ↦ hy01 q, fun q ↦ ?_,
        fun q s S hS ↦ ?_⟩
      · rw [Finset.sum_eq_single ⟨r q, hr_mem q⟩ (fun s _ hs ↦ absurd (hr_eq q s) hs)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        rcases hy01 q with h | h <;> simp [h]
      · rw [hr_eq q s, ← (inst.demand q).aggCutFamily_singleton
          inst.travelRange (hsingle q)] at hS
        exact hycut q S hS⟩
  refine ⟨⟨toFun, invFun, fun p ↦ Subtype.ext (Prod.ext rfl
    (funext fun q ↦ funext fun s ↦ by dsimp only [toFun, invFun]; rw [hr_eq q s])),
    fun _ ↦ Subtype.ext rfl⟩, fun p ↦ ⟨rfl, ?_⟩⟩
  rw [FRLPInstance.aggObj_def, FRLPInstance.disaggObj_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hs := Finset.sum_eq_single (⟨r q, hr_mem q⟩ : (inst.demand q).paths)
    (f := fun s : (inst.demand q).paths ↦ (inst.demand q).flow * p.1.2 q s)
    (fun s _ hs ↦ absurd (hr_eq q s) hs) (fun h ↦ absurd (Finset.mem_univ _) h)
  exact hs.symm

/-! #### All-demand covering and cyclic relaxation monotonicities -/

/-- A binary placement `x` is feasible for the all-demand minimum-station covering formulation iff
every original demand is served by `stationSupport x`. -/
theorem FRLPInstance.isAllCoverFeasible_iff_forall_isServed {V Q : Type*}
    (inst : FRLPInstance V Q) {x : V → ℝ} :
    inst.IsAllCoverFeasible x ↔
      x ∈ binaryCube V ∧
        ∀ q : Q, (inst.demand q).IsServed inst.travelRange (stationSupport x) := by
  rw [FRLPInstance.isAllCoverFeasible_iff]
  exact and_congr_right fun hx ↦ forall_congr' fun q ↦
    ((inst.demand q).isServed_stationSupport_iff inst.travelRange_nonneg hx).symm

/-- A binary placement `x` is feasible for the cyclic all-demand minimum-station covering
formulation iff every cyclic demand is served by `stationSupport x`. -/
theorem CyclicFRLPInstance.isAllCoverFeasible_iff_forall_isServed {V Q : Type*}
    (cinst : CyclicFRLPInstance V Q) {x : V → ℝ} :
    cinst.IsAllCoverFeasible x ↔
      x ∈ binaryCube V ∧
        ∀ q : Q, (cinst.demand q).IsServed cinst.travelRange (stationSupport x) := by
  rw [CyclicFRLPInstance.isAllCoverFeasible_iff]
  exact and_congr_right fun hx ↦ forall_congr' fun q ↦
    ((cinst.demand q).isServed_stationSupport_iff cinst.travelRange_nonneg hx).symm

private lemma arrowWalk_origin_eq_of_length_zero {V : Type*} {R : V → V → Type*} {o t : V}
    (c : ArrowWalk R o t) (h0 : c.length = 0) : c.vertices = [o] := by
  cases c with
  | nil => rfl
  | cons _ _ => cases Nat.succ_ne_zero _ h0

private lemma isCycleTraversable_of_vertices_eq {V : Type*} {dnet₁ dnet₂ : DigraphNetwork V}
    (hdnet : dnet₁ = dnet₂) {d₁ d₂ : ℝ} (hd : d₁ = d₂) {S : Set V} {o₁ o₂ : V}
    {c₁ : ArrowWalk dnet₁.digraph.AdjHom o₁ o₁} {c₂ : ArrowWalk dnet₂.digraph.AdjHom o₂ o₂}
    (hv : c₁.vertices = c₂.vertices) :
    dnet₂.IsCycleTraversable d₂ S c₂ → dnet₁.IsCycleTraversable d₁ S c₁ := by
  have hlen : c₁.length = c₂.length := by
    have h1 : c₁.vertices.length = c₁.length + 1 :=
      @Quiver.Path.vertices_length V ⟨dnet₁.digraph.AdjHom⟩ _ _ c₁
    have h2 : c₂.vertices.length = c₂.length + 1 :=
      @Quiver.Path.vertices_length V ⟨dnet₂.digraph.AdjHom⟩ _ _ c₂
    rw [hv, h2] at h1; exact Nat.succ_inj.mp h1.symm
  have hcvert : ∀ n, cyclicVert c₁ n = cyclicVert c₂ n := fun n ↦ by
    by_cases hpos₂ : 0 < c₂.length
    · simp [cyclicVert_def, hpos₂, hv, hlen]
    · have hpos₁ : ¬ 0 < c₁.length := hlen.symm ▸ hpos₂
      rw [cyclicVert_def, cyclicVert_def]
      split_ifs
      have ho : [o₁] = [o₂] := by
        rw [← arrowWalk_origin_eq_of_length_zero c₁ (Nat.eq_zero_of_not_pos hpos₁),
          ← arrowWalk_origin_eq_of_length_zero c₂ (Nat.eq_zero_of_not_pos hpos₂), hv]
      exact List.singleton_inj.mp ho
  have hstep : ∀ n, cyclicStepLen dnet₁ c₁ n = cyclicStepLen dnet₂ c₂ n := fun n ↦ by
    rw [cyclicStepLen_def, cyclicStepLen_def, hlen]; split_ifs
    · rw [hcvert n, hcvert (n + 1), hdnet]
    · rfl
  subst hdnet; subst hd
  rw [DigraphNetwork.isCycleTraversable_iff, DigraphNetwork.isCycleTraversable_iff, hv]
  simp only [hcvert, hstep]; exact id

private lemma isServed_of_roundTrip_cycles {V Q : Type*} (inst : FRLPInstance V Q)
    (cinst : CyclicFRLPInstance V Q) (hdnet : cinst.dnet = inst.net.toDigraphNetwork)
    (hrange : cinst.travelRange = inst.travelRange)
    (hcycles : ∀ q : Q, ∀ r ∈ (inst.demand q).paths,
      ∃ c ∈ (cinst.demand q).cycles, c.vertices = (inst.net.roundTripArrowWalk r).vertices)
    {q : Q} {S : Set V} (hs : (inst.demand q).IsServed inst.travelRange S) :
    (cinst.demand q).IsServed cinst.travelRange S := by
  obtain ⟨r, hr, htr⟩ := FRLPDemand.isServed_iff.mp hs
  obtain ⟨c, hc, hv⟩ := hcycles q r hr
  exact CyclicDemand.isServed_iff.mpr
    ⟨c, hc, isCycleTraversable_of_vertices_eq hdnet hrange hv htr⟩

/-- Reevaluation monotonicity: if a cyclic instance relaxes an original instance on the same
network and travel range by including every symmetric round-trip route in its allowable cycles,
then at every binary placement `x` the cyclic served demand is at least the original served
demand. -/
theorem sum_aggV_le_of_cyclicRelax {V Q : Type*} [Fintype Q] (inst : FRLPInstance V Q)
    (cinst : CyclicFRLPInstance V Q) (hdnet : cinst.dnet = inst.net.toDigraphNetwork)
    (hrange : cinst.travelRange = inst.travelRange)
    (hflow : ∀ q : Q, (cinst.demand q).flow = (inst.demand q).flow)
    (hcycles : ∀ q : Q, ∀ r ∈ (inst.demand q).paths,
      ∃ c ∈ (cinst.demand q).cycles, c.vertices = (inst.net.roundTripArrowWalk r).vertices)
    {x : V → ℝ} (hx : x ∈ binaryCube V) :
    ∑ q : Q, inst.aggV q x ≤ ∑ q : Q, cinst.aggV q x := by
  classical
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [inst.aggV_of_mem_binaryCube q hx, cinst.aggV_of_mem_binaryCube q hx, hflow q]
  split_ifs with hs hc
  · exact le_rfl
  · exact absurd (isServed_of_roundTrip_cycles inst cinst hdnet hrange hcycles hs) hc
  · exact (inst.demand q).flow_nonneg
  · exact le_rfl

/-- Optimal-value monotonicity for maximizing served demand under cyclic routing relaxation. -/
theorem aggIPOptVal_le_of_cyclicRelax {V Q : Type*} [Fintype Q] (inst : FRLPInstance V Q)
    (cinst : CyclicFRLPInstance V Q) (hdnet : cinst.dnet = inst.net.toDigraphNetwork)
    (hrange : cinst.travelRange = inst.travelRange) (hlp : cinst.lpFeasible = inst.lpFeasible)
    (hflow : ∀ q : Q, (cinst.demand q).flow = (inst.demand q).flow)
    (hcycles : ∀ q : Q, ∀ r ∈ (inst.demand q).paths,
      ∃ c ∈ (cinst.demand q).cycles, c.vertices = (inst.net.roundTripArrowWalk r).vertices)
    (hne : inst.feasiblePlacements.Nonempty) :
    inst.aggIPOptVal ≤ cinst.aggIPOptVal := by
  rw [inst.aggIPOptVal_eq_aggValIPOptVal, cinst.aggIPOptVal_eq_aggValIPOptVal,
    FRLPInstance.aggValIPOptVal_def, CyclicFRLPInstance.aggValIPOptVal_def]
  have hfeas : cinst.feasiblePlacements = inst.feasiblePlacements := by
    rw [CyclicFRLPInstance.feasiblePlacements_def, FRLPInstance.feasiblePlacements_def, hlp]
  have hbdd : BddAbove ((fun x ↦ ∑ q : Q, cinst.aggV q x) '' cinst.feasiblePlacements) :=
    ⟨∑ q : Q, (cinst.demand q).flow, by
      rintro _ ⟨x, hx, rfl⟩
      exact Finset.sum_le_sum fun q _ ↦ aggVal_le_flow (cinst.demand q).flow_nonneg fun S _ ↦
        sum_nonneg_of_mem_unitBox
          (binaryCube_subset_unitBox V (CyclicFRLPInstance.mem_feasiblePlacements_iff.mp hx).2) S⟩
  refine csSup_le (Set.Nonempty.image _ hne) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxbin := (FRLPInstance.mem_feasiblePlacements_iff.mp hx).2
  exact (sum_aggV_le_of_cyclicRelax inst cinst hdnet hrange hflow hcycles hxbin).trans
    (le_csSup hbdd ⟨x, hfeas.symm ▸ hx, rfl⟩)

/-- Every all-demand covering placement for the original FRLP remains all-demand covering under
cyclic routing relaxation. -/
theorem isAllCoverFeasible_of_cyclicRelax {V Q : Type*} (inst : FRLPInstance V Q)
    (cinst : CyclicFRLPInstance V Q) (hdnet : cinst.dnet = inst.net.toDigraphNetwork)
    (hrange : cinst.travelRange = inst.travelRange)
    (hcycles : ∀ q : Q, ∀ r ∈ (inst.demand q).paths,
      ∃ c ∈ (cinst.demand q).cycles, c.vertices = (inst.net.roundTripArrowWalk r).vertices)
    {x : V → ℝ} (hx : inst.IsAllCoverFeasible x) : cinst.IsAllCoverFeasible x := by
  rw [FRLPInstance.isAllCoverFeasible_iff_forall_isServed] at hx
  rw [CyclicFRLPInstance.isAllCoverFeasible_iff_forall_isServed]
  exact ⟨hx.1, fun q ↦ isServed_of_roundTrip_cycles inst cinst hdnet hrange hcycles (hx.2 q)⟩

/-- Minimum-station all-demand covering monotonicity: cyclic routing requires at most as many
charging stations as symmetric routing. -/
theorem minCoverOptVal_le_of_cyclicRelax {V Q : Type*} [Fintype V] (inst : FRLPInstance V Q)
    (cinst : CyclicFRLPInstance V Q) (hdnet : cinst.dnet = inst.net.toDigraphNetwork)
    (hrange : cinst.travelRange = inst.travelRange)
    (hcycles : ∀ q : Q, ∀ r ∈ (inst.demand q).paths,
      ∃ c ∈ (cinst.demand q).cycles, c.vertices = (inst.net.roundTripArrowWalk r).vertices)
    (hne : {x | inst.IsAllCoverFeasible x}.Nonempty) :
    cinst.minCoverOptVal ≤ inst.minCoverOptVal := by
  rw [CyclicFRLPInstance.minCoverOptVal_def, FRLPInstance.minCoverOptVal_def]
  refine csInf_le_csInf ⟨0, ?_⟩ (Set.Nonempty.image _ hne) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact Finset.sum_nonneg fun j _ ↦
      (binaryCube_subset_unitBox V (CyclicFRLPInstance.isAllCoverFeasible_iff.mp hx).1 j).1
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, isAllCoverFeasible_of_cyclicRelax inst cinst hdnet hrange hcycles hx, rfl⟩

end BinaryAndMIP


/-! ### `KSet` membership and budget-constrained box polytopes -/

section KSetAndBudgetBox

/-- `inst.aggV q ∈ KSet (inst.aggV q)`. -/
theorem FRLPInstance.aggV_mem_KSet {V Q : Type*} (inst : FRLPInstance V Q) (q : Q) :
    inst.aggV q ∈ KSet (inst.aggV q) :=
  mem_KSet_iff.mpr ⟨inst.concaveOn_aggV q, fun _ _ ↦ rfl⟩

/-- `(KSet (inst.aggV q)).Nonempty`. -/
theorem FRLPInstance.KSet_nonempty {V Q : Type*} (inst : FRLPInstance V Q) (q : Q) :
    (KSet (inst.aggV q)).Nonempty :=
  ⟨inst.aggV q, inst.aggV_mem_KSet q⟩

/-- `cinst.aggV q ∈ KSet (cinst.aggV q)`. -/
theorem CyclicFRLPInstance.aggV_mem_KSet {V Q : Type*} (cinst : CyclicFRLPInstance V Q) (q : Q) :
    cinst.aggV q ∈ KSet (cinst.aggV q) :=
  mem_KSet_iff.mpr ⟨cinst.concaveOn_aggV q, fun _ _ ↦ rfl⟩

/-- `(KSet (cinst.aggV q)).Nonempty`. -/
theorem CyclicFRLPInstance.KSet_nonempty {V Q : Type*} (cinst : CyclicFRLPInstance V Q) (q : Q) :
    (KSet (cinst.aggV q)).Nonempty :=
  ⟨cinst.aggV q, cinst.aggV_mem_KSet q⟩

/-- Budget-constrained unit box `{x ∈ unitBox V | ∑ j, x j ≤ B}`. -/
@[expose] def budgetBox (V : Type*) [Fintype V] (B : ℝ) : Set (V → ℝ) :=
  {x | x ∈ unitBox V ∧ ∑ j : V, x j ≤ B}

/-- Unfolded definition of `budgetBox`. -/
lemma budgetBox_def (V : Type*) [Fintype V] (B : ℝ) :
    budgetBox V B = {x | x ∈ unitBox V ∧ ∑ j : V, x j ≤ B} :=
  rfl

/-- Membership characterization for `budgetBox V B`. -/
@[simp, grind =]
lemma mem_budgetBox_iff {V : Type*} [Fintype V] {B : ℝ} {x : V → ℝ} :
    x ∈ budgetBox V B ↔ x ∈ unitBox V ∧ ∑ j : V, x j ≤ B :=
  Iff.rfl

/-- `budgetBox V B` is contained in `unitBox V`. -/
lemma budgetBox_subset_unitBox (V : Type*) [Fintype V] (B : ℝ) :
    budgetBox V B ⊆ unitBox V :=
  fun _ hx ↦ hx.1

/-- For finite `V` and any budget `B : ℝ`, `budgetBox V B` is a convex polytope. -/
theorem isPolytope_budgetBox (V : Type*) [Fintype V] (B : ℝ) :
    Convex.IsPolytope (budgetBox V B) := by
  by_cases hne : (budgetBox V B).Nonempty
  · let coord (j : V) : (V → ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj j).toContinuousAffineMap
    let sumMap : (V → ℝ) →ᴬ[ℝ] ℝ :=
      (∑ j : V, ContinuousLinearMap.proj j).toContinuousAffineMap -
        ContinuousAffineMap.const ℝ (V → ℝ) B
    let g : (V ⊕ V) ⊕ Unit → ((V → ℝ) →ᴬ[ℝ] ℝ) :=
      Sum.elim (Sum.elim (fun j ↦ -(coord j))
        (fun j ↦ coord j - ContinuousAffineMap.const ℝ (V → ℝ) 1)) (fun _ ↦ sumMap)
    have hEq : budgetBox V B = {x : V → ℝ | ∀ i, g i x ≤ 0} := by
      ext x
      simp only [mem_budgetBox_iff, mem_unitBox_iff, Set.mem_ofPred_eq, Sum.forall,
        Unique.forall_iff, g, coord, sumMap]
      exact ⟨fun ⟨hbox, hb⟩ ↦ ⟨⟨fun j ↦ neg_nonpos.mpr (hbox j).1,
          fun j ↦ sub_nonpos.mpr (hbox j).2⟩, by simpa [sub_nonpos] using hb⟩,
        fun ⟨⟨h0, h1⟩, hb⟩ ↦ ⟨fun j ↦ ⟨neg_nonpos.mp (h0 j), sub_nonpos.mp (h1 j)⟩,
          by simpa [sub_nonpos] using hb⟩⟩
    have hpoly : TauCeti.IsConvexPolyhedron (budgetBox V B) := by
      rw [hEq]; exact TauCeti.isConvexPolyhedron_setOf_forall g
    have hcomp_box : IsCompact (unitBox V) :=
      (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
        ⟨⟨0, mem_unitBox_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩, isPolytope_unitBox V⟩).isCompact
    have hcomp : IsCompact (budgetBox V B) :=
      hcomp_box.of_isClosed_subset hpoly.isClosed (budgetBox_subset_unitBox V B)
    exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ⟨hne, hcomp, hpoly⟩).2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Convex.isPolytope_empty

end KSetAndBudgetBox

end Papers.arxiv_2409_04554
