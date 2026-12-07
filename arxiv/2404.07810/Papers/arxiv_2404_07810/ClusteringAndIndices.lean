module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingrui Zhuang, Lin Cheng, Ning Qi, Mads R.
   Almassalkhi, Feng Liu, "Problem-Driven Scenario Reduction Framework for Power System
   Stochastic Operation", arXiv:2404.07810 (v3), https://arxiv.org/abs/2404.07810v3, DOI:
   https://doi.org/10.1109/TPWRS.2024.3523220. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Papers.arxiv_2404_07810.ProblemDrivenDistance

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# MILP Clustering Reformulation and Problem-Driven Evaluation Indices

Formalizes Sections 2.5, 2.6, 4.2, and 4.3 of Zhuang, Cheng, Qi, Almassalkhi, and Liu,
*Problem-Driven Scenario Reduction Framework for Power System Stochastic Operation*
(`arXiv:2404.07810v3`):

1. **Ex-ante and ex-post problem-driven evaluation indices**:
   - Sum of problem-driven distance within clusters (`spdd`), nonnegativity, and vanishing on
     singleton clusters;
   - Problem-driven Davies–Bouldin Index (`pddbi`) via within-cluster average PDD
     `clusterDispersion` and worst-case cluster separation ratios `pddbiClusterRatio`;
   - Percentage optimality gap (`pctOptimalityGap`) and its upper bound in terms of `spdd`;
   - Representative scenario effectiveness (`scenarioEffectiveness`), algebraic simplification, and
     lower bound.
2. **MILP reformulation of scenario clustering (`IsMILPClusterFeasible`, `milpClusterObj`)**:
   proves that every MILP-feasible binary assignment `(u, v, l, K)` induces a canonical scenario
   partition `Optimization.IsScenarioPartition` of cardinality `K` with probability-normalized
   cluster weights `milpClusterWeight` and `spdd ≤ ∑ j, l j` (with equality at optimal epigraph
   variables `l`), and conversely every scenario partition with in-cluster representatives embeds
   into a MILP-feasible solution with matching objective.
3. **Worst-case scenario outlier detection and parallel runtime complexity**: second-order
   difference adaptability outlier score (`scenarioAdaptabilitySum`, `secondOrderDiff`) and the
   parallel preprocessing/clustering/optimization runtime formula (`pdsrParallelTime`).

## Main declarations

- `spdd`, `spdd_def`, `spdd_apply`, `spdd_nonneg`, `spdd_singleton_eq_zero`
- `clusterDispersion`, `clusterDispersion_def`, `clusterDispersion_apply`,
  `clusterDispersion_nonneg`
- `pddbiClusterRatio`, `pddbiClusterRatio_def`, `pddbiClusterRatio_apply`,
  `pddbiClusterRatio_nonneg`, `pddbi`, `pddbi_def`, `pddbi_apply`, `pddbi_nonneg`
- `pctOptimalityGap`, `pctOptimalityGap_def`, `pctOptimalityGap_apply`,
  `pctOptimalityGap_nonneg`, `pctOptimalityGap_le_spdd_bound`
- `scenarioEffectiveness`, `scenarioEffectiveness_def`, `scenarioEffectiveness_apply`,
  `scenarioEffectiveness_eq_sub_div`, `scenarioEffectiveness_ge_neg_pctOptimalityGap`
- `IsMILPClusterFeasible`, `isMILPClusterFeasible_def`, `isMILPClusterFeasible_iff`,
  `milpClusterObj`, `milpClusterObj_def`, `milpClusterObj_apply`, `milpClusterWeight`,
  `milpClusterWeight_def`, `milpClusterWeight_apply`, `milpRepSet`, `milpCluster`,
  `card_milpRepSet_eq`, `isScenarioPartition_milpCluster`, `milpClusterWeight_eq_groupWeight`,
  `sum_milpClusterWeight_eq_one`, `spdd_milpCluster_le_sum_epigraph`,
  `spdd_milpCluster_eq_sum_epigraph`, `exists_isMILPClusterFeasible_of_partition`
- `scenarioAdaptabilitySum`, `secondOrderDiff`, `pdsrParallelTime`,
  `pdsrParallelTime_full_parallel`

## Source correspondence

Corresponds to `PDSR.tex` (`arXiv:2404.07810v3`, Sections II-E–F
and IV-B–C):
- Eqs. (12a)–(12f):
  `IsMILPClusterFeasible`, `milpClusterObj`, `milpClusterWeight`,
  `isScenarioPartition_milpCluster`, `spdd_milpCluster_eq_sum_epigraph`,
  `exists_isMILPClusterFeasible_of_partition`.
- Eq. (13): `spdd`, `spdd_nonneg`, `spdd_singleton_eq_zero`.
- Eqs. (14a)–(14b): `clusterDispersion`, `pddbiClusterRatio`, `pddbi`, `pddbi_nonneg`.
- Eq. (15): `pctOptimalityGap`, `pctOptimalityGap_nonneg`,
  `pctOptimalityGap_le_spdd_bound`.
- Eq. (16): `scenarioEffectiveness`, `scenarioEffectiveness_eq_sub_div`.
- Section IV-B (`\varrho`) and Section IV-C (`\tau`): `scenarioAdaptabilitySum`,
  `secondOrderDiff`, `pdsrParallelTime`, `pdsrParallelTime_full_parallel`.

## Formalization Notes

None for the results in this module.
-/

public section

open Optimization

namespace Papers.arxiv_2404_07810

/-! ### 1. Ex-ante and ex-post problem-driven evaluation indices -/

section EvaluationIndices

variable {ι κ E : Type*}

/-- Sum of problem-driven distance within clusters:
`SPDD = ∑ k, ∑ i ∈ C k, γ i * d(ξᵢ, ζₖ)`. -/
@[expose] def spdd [Fintype κ] (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ) (zStar : ι → E)
    (C : κ → Finset ι) (rep : κ → ι) : ℝ :=
  ∑ k : κ, ∑ i ∈ C k, γ i * problemDrivenDist f G zStar i (rep k)

/-- Definitional equation for `spdd`. -/
lemma spdd_def [Fintype κ] (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ) (zStar : ι → E)
    (C : κ → Finset ι) (rep : κ → ι) :
    spdd f G γ zStar C rep =
      ∑ k : κ, ∑ i ∈ C k, γ i * problemDrivenDist f G zStar i (rep k) := rfl

/-- Evaluation equation for `spdd`. -/
@[simp, grind =]
lemma spdd_apply [Fintype κ] (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ) (zStar : ι → E)
    (C : κ → Finset ι) (rep : κ → ι) :
    spdd f G γ zStar C rep =
      ∑ k : κ, ∑ i ∈ C k, γ i * problemDrivenDist f G zStar i (rep k) := rfl

/-- Nonnegativity of `spdd` under nonnegative scenario probabilities and optimal scenario
decisions. -/
theorem spdd_nonneg [Fintype κ] {Z : Set E} {f : E → ℝ} {G : ι → E → ℝ} {γ : ι → ℝ}
    (hγ : ∀ i, 0 ≤ γ i) {zStar : ι → E}
    (hOpt : ∀ m, zStar m ∈ Z ∧ IsMinOn (scenarioObj f G m) Z (zStar m))
    (C : κ → Finset ι) (rep : κ → ι) :
    0 ≤ spdd f G γ zStar C rep :=
  Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hγ i)
      (problemDrivenDist_nonneg (hOpt i).1 (hOpt (rep k)).1 (hOpt i).2 (hOpt (rep k)).2)

/-- Retaining every scenario as its own singleton cluster yields `spdd = 0`. -/
@[grind =]
theorem spdd_singleton_eq_zero [Fintype ι] (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ)
    (zStar : ι → E) :
    spdd f G γ zStar (singletonPartition ι) id = 0 := by
  simp [spdd_apply]

/-- Within-cluster average problem-driven distance
`D_m = ∑ i ∈ C_m, (γ i / ω_m) * d(ζ_m, ξ_i)` for cluster `C_m` with representative `rep_m`. -/
@[expose] noncomputable def clusterDispersion (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ)
    (zStar : ι → E) (C : Finset ι) (rep : ι) : ℝ :=
  ∑ i ∈ C, (γ i / groupWeight γ C) * problemDrivenDist f G zStar rep i

/-- Definitional equation for `clusterDispersion`. -/
lemma clusterDispersion_def (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ) (zStar : ι → E)
    (C : Finset ι) (rep : ι) :
    clusterDispersion f G γ zStar C rep =
      ∑ i ∈ C, (γ i / groupWeight γ C) * problemDrivenDist f G zStar rep i := rfl

/-- Evaluation equation for `clusterDispersion`. -/
@[simp, grind =]
lemma clusterDispersion_apply (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ) (zStar : ι → E)
    (C : Finset ι) (rep : ι) :
    clusterDispersion f G γ zStar C rep =
      ∑ i ∈ C, (γ i / groupWeight γ C) * problemDrivenDist f G zStar rep i := rfl

/-- Nonnegativity of `clusterDispersion`. -/
theorem clusterDispersion_nonneg {Z : Set E} {f : E → ℝ} {G : ι → E → ℝ} {γ : ι → ℝ}
    (hγ : ∀ i, 0 ≤ γ i) {zStar : ι → E}
    (hOpt : ∀ m, zStar m ∈ Z ∧ IsMinOn (scenarioObj f G m) Z (zStar m))
    (C : Finset ι) (rep : ι) :
    0 ≤ clusterDispersion f G γ zStar C rep := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hW : 0 ≤ groupWeight γ C := groupWeight_nonneg fun j _ ↦ hγ j
  exact mul_nonneg (div_nonneg (hγ i) hW)
    (problemDrivenDist_nonneg (hOpt rep).1 (hOpt i).1 (hOpt rep).2 (hOpt i).2)

/-- Worst-case pairwise Davies–Bouldin ratio
`max_{n ≠ m} (D_m + D_n) / d(ζ_m, ζ_n)` for cluster `m`. -/
@[expose] noncomputable def pddbiClusterRatio (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ)
    (zStar : ι → E) (C : κ → Finset ι) (rep : κ → ι) (m : κ) : ℝ :=
  sSup ((fun n ↦ (clusterDispersion f G γ zStar (C m) (rep m) +
    clusterDispersion f G γ zStar (C n) (rep n)) /
      problemDrivenDist f G zStar (rep m) (rep n)) '' {n : κ | n ≠ m})

/-- Definitional equation for `pddbiClusterRatio`. -/
lemma pddbiClusterRatio_def (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ)
    (zStar : ι → E) (C : κ → Finset ι) (rep : κ → ι) (m : κ) :
    pddbiClusterRatio f G γ zStar C rep m =
      sSup ((fun n ↦ (clusterDispersion f G γ zStar (C m) (rep m) +
        clusterDispersion f G γ zStar (C n) (rep n)) /
          problemDrivenDist f G zStar (rep m) (rep n)) '' {n : κ | n ≠ m}) := rfl

/-- Evaluation equation for `pddbiClusterRatio`. -/
@[simp, grind =]
lemma pddbiClusterRatio_apply (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ)
    (zStar : ι → E) (C : κ → Finset ι) (rep : κ → ι) (m : κ) :
    pddbiClusterRatio f G γ zStar C rep m =
      sSup ((fun n ↦ (clusterDispersion f G γ zStar (C m) (rep m) +
        clusterDispersion f G γ zStar (C n) (rep n)) /
          problemDrivenDist f G zStar (rep m) (rep n)) '' {n : κ | n ≠ m}) := rfl

/-- Nonnegativity of `pddbiClusterRatio` when there is at least one other cluster `n ≠ m`
and distinct representatives have positive problem-driven distance. -/
theorem pddbiClusterRatio_nonneg [Finite κ] {Z : Set E} {f : E → ℝ} {G : ι → E → ℝ} {γ : ι → ℝ}
    (hγ : ∀ i, 0 ≤ γ i) {zStar : ι → E}
    (hOpt : ∀ m, zStar m ∈ Z ∧ IsMinOn (scenarioObj f G m) Z (zStar m))
    (C : κ → Finset ι) (rep : κ → ι) {m n : κ} (hmn : n ≠ m)
    (hdPos : 0 < problemDrivenDist f G zStar (rep m) (rep n)) :
    0 ≤ pddbiClusterRatio f G γ zStar C rep m := by
  have hBdd : BddAbove ((fun n' ↦ (clusterDispersion f G γ zStar (C m) (rep m) +
      clusterDispersion f G γ zStar (C n') (rep n')) /
        problemDrivenDist f G zStar (rep m) (rep n')) '' {n' : κ | n' ≠ m}) :=
    (Set.toFinite _).bddAbove
  have hTerm : 0 ≤ (clusterDispersion f G γ zStar (C m) (rep m) +
      clusterDispersion f G γ zStar (C n) (rep n)) /
        problemDrivenDist f G zStar (rep m) (rep n) :=
    div_nonneg
      (add_nonneg (clusterDispersion_nonneg hγ hOpt (C m) (rep m))
        (clusterDispersion_nonneg hγ hOpt (C n) (rep n)))
      hdPos.le
  rw [pddbiClusterRatio_apply]
  exact hTerm.trans (le_csSup hBdd ⟨n, hmn, rfl⟩)

/-- Problem-driven Davies–Bouldin Index (PDDBI):
`PDDBI = (1 / K) * ∑ m, max_{n ≠ m} (D_m + D_n) / d(ζ_m, ζ_n)`. -/
@[expose] noncomputable def pddbi [Fintype κ] (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ)
    (zStar : ι → E) (C : κ → Finset ι) (rep : κ → ι) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ m : κ, pddbiClusterRatio f G γ zStar C rep m

/-- Definitional equation for `pddbi`. -/
lemma pddbi_def [Fintype κ] (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ)
    (zStar : ι → E) (C : κ → Finset ι) (rep : κ → ι) :
    pddbi f G γ zStar C rep =
      (Fintype.card κ : ℝ)⁻¹ * ∑ m : κ, pddbiClusterRatio f G γ zStar C rep m := rfl

/-- Evaluation equation for `pddbi`. -/
@[simp, grind =]
lemma pddbi_apply [Fintype κ] (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ)
    (zStar : ι → E) (C : κ → Finset ι) (rep : κ → ι) :
    pddbi f G γ zStar C rep =
      (Fintype.card κ : ℝ)⁻¹ * ∑ m : κ, pddbiClusterRatio f G γ zStar C rep m := rfl

/-- Nonnegativity of `pddbi` when `2 ≤ Fintype.card κ` and distinct cluster representatives
have positive problem-driven distance. -/
theorem pddbi_nonneg [Fintype κ] {Z : Set E} {f : E → ℝ} {G : ι → E → ℝ} {γ : ι → ℝ}
    (hγ : ∀ i, 0 ≤ γ i) {zStar : ι → E}
    (hOpt : ∀ m, zStar m ∈ Z ∧ IsMinOn (scenarioObj f G m) Z (zStar m))
    (C : κ → Finset ι) (rep : κ → ι) (hCard : 2 ≤ Fintype.card κ)
    (hdPos : ∀ m n : κ, n ≠ m → 0 < problemDrivenDist f G zStar (rep m) (rep n)) :
    0 ≤ pddbi f G γ zStar C rep := by
  rw [pddbi_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun m _ ↦ ?_)
  have hNontriv : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨n, hnm⟩ := exists_ne m
  exact pddbiClusterRatio_nonneg hγ hOpt C rep hnm (hdPos m n hnm)

/-- Relative (percentage) optimality gap
`OG_ζ(%) = (F(z*_ζ, ξ) - F(z*_ξ, ξ)) / F(z*_ξ, ξ)`. -/
@[expose] noncomputable def pctOptimalityGap [Fintype ι] (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ)
    (zStarZeta zStarXi : E) : ℝ :=
  srOptimalityGap f G γ zStarZeta zStarXi / twoStageObjective f γ G zStarXi

/-- Definitional equation for `pctOptimalityGap`. -/
lemma pctOptimalityGap_def [Fintype ι] (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ)
    (zStarZeta zStarXi : E) :
    pctOptimalityGap f G γ zStarZeta zStarXi =
      srOptimalityGap f G γ zStarZeta zStarXi / twoStageObjective f γ G zStarXi := rfl

/-- Evaluation equation for `pctOptimalityGap`. -/
@[simp, grind =]
lemma pctOptimalityGap_apply [Fintype ι] (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ)
    (zStarZeta zStarXi : E) :
    pctOptimalityGap f G γ zStarZeta zStarXi =
      srOptimalityGap f G γ zStarZeta zStarXi / twoStageObjective f γ G zStarXi := rfl

/-- Nonnegativity of `pctOptimalityGap` when `zStarZeta ∈ Z`, `zStarXi` minimizes
`twoStageObjective f γ G` on `Z`, and the optimal objective value is strictly positive. -/
theorem pctOptimalityGap_nonneg [Fintype ι] {Z : Set E} {f : E → ℝ} {G : ι → E → ℝ} {γ : ι → ℝ}
    {zStarZeta zStarXi : E} (hzZeta : zStarZeta ∈ Z)
    (hMinXi : IsMinOn (twoStageObjective f γ G) Z zStarXi)
    (hPos : 0 < twoStageObjective f γ G zStarXi) :
    0 ≤ pctOptimalityGap f G γ zStarZeta zStarXi :=
  div_nonneg (srOptimalityGap_nonneg hzZeta hMinXi) hPos.le

/-- Upper bound on `pctOptimalityGap` in terms of `spdd` when `0 < F(z*_ξ, ξ)`. -/
theorem pctOptimalityGap_le_spdd_bound [Fintype ι] [Fintype κ] [SeminormedAddCommGroup E]
    {Z : Set E} {f : E → ℝ} {G : ι → E → ℝ} {γ : ι → ℝ} (hγ : IsProbWeights γ)
    {C : κ → Finset ι} (hC : IsScenarioPartition C) (rep : κ → ι)
    {zStar : ι → E} (hOpt : ∀ m, zStar m ∈ Z ∧ IsMinOn (scenarioObj f G m) Z (zStar m))
    {h : ℝ → ℝ} {M : ℝ} (hMono : Monotone h) (hBddZ : ∀ z ∈ Z, ‖z‖ ≤ M)
    (hLip : ∀ z ∈ Z, ∀ i j : ι,
      |scenarioObj f G i z - scenarioObj f G j z| ≤
        h ‖z‖ * problemDrivenDist f G zStar i j)
    {zStarZeta zStarXi : E} (hzZeta : zStarZeta ∈ Z) (hzXi : zStarXi ∈ Z)
    (hMinZeta : IsMinOn (reducedTwoStageObj f G γ C rep) Z zStarZeta)
    (hPos : 0 < twoStageObjective f γ G zStarXi) :
    pctOptimalityGap f G γ zStarZeta zStarXi ≤
      (2 * h M * spdd f G γ zStar C rep) / twoStageObjective f γ G zStarXi := by
  rw [pctOptimalityGap_apply]
  refine div_le_div_of_nonneg_right ?_ hPos.le
  exact srOptimalityGap_le_two_mul_bound_pdd hγ hC rep hOpt hMono hBddZ hLip hzZeta hzXi hMinZeta

/-- Representative scenario effectiveness `SE_{ζ_k}(%) = OG_{ζ_{-k}}(%) - OG_ζ(%)` measuring
the change in percentage optimality gap upon removing representative scenario `ζ_k`. -/
@[expose] noncomputable def scenarioEffectiveness [Fintype ι] (f : E → ℝ) (G : ι → E → ℝ)
    (γ : ι → ℝ) (zStarMinusK zStarZeta zStarXi : E) : ℝ :=
  pctOptimalityGap f G γ zStarMinusK zStarXi - pctOptimalityGap f G γ zStarZeta zStarXi

/-- Definitional equation for `scenarioEffectiveness`. -/
lemma scenarioEffectiveness_def [Fintype ι] (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ)
    (zStarMinusK zStarZeta zStarXi : E) :
    scenarioEffectiveness f G γ zStarMinusK zStarZeta zStarXi =
      pctOptimalityGap f G γ zStarMinusK zStarXi - pctOptimalityGap f G γ zStarZeta zStarXi :=
  rfl

/-- Evaluation equation for `scenarioEffectiveness`. -/
@[simp, grind =]
lemma scenarioEffectiveness_apply [Fintype ι] (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ)
    (zStarMinusK zStarZeta zStarXi : E) :
    scenarioEffectiveness f G γ zStarMinusK zStarZeta zStarXi =
      pctOptimalityGap f G γ zStarMinusK zStarXi - pctOptimalityGap f G γ zStarZeta zStarXi :=
  rfl

/-- Algebraic simplification of `scenarioEffectiveness`:
`SE_{ζ_k}(%) = (F(z*_{ζ_{-k}}, ξ) - F(z*_ζ, ξ)) / F(z*_ξ, ξ)`. -/
theorem scenarioEffectiveness_eq_sub_div [Fintype ι] (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ)
    (zStarMinusK zStarZeta zStarXi : E) :
    scenarioEffectiveness f G γ zStarMinusK zStarZeta zStarXi =
      (twoStageObjective f γ G zStarMinusK - twoStageObjective f γ G zStarZeta) /
        twoStageObjective f γ G zStarXi := by
  rw [scenarioEffectiveness_apply, pctOptimalityGap_apply, pctOptimalityGap_apply,
    srOptimalityGap_apply, srOptimalityGap_apply]
  ring

/-- Lower bound `SE_{ζ_k}(%) ≥ - OG_ζ(%)` whenever `zStarMinusK ∈ Z` and
`0 < F(z*_ξ, ξ)`. -/
theorem scenarioEffectiveness_ge_neg_pctOptimalityGap [Fintype ι] {Z : Set E} {f : E → ℝ}
    {G : ι → E → ℝ} {γ : ι → ℝ} {zStarMinusK zStarZeta zStarXi : E} (hzMinusK : zStarMinusK ∈ Z)
    (hMinXi : IsMinOn (twoStageObjective f γ G) Z zStarXi)
    (hPos : 0 < twoStageObjective f γ G zStarXi) :
    -pctOptimalityGap f G γ zStarZeta zStarXi ≤
      scenarioEffectiveness f G γ zStarMinusK zStarZeta zStarXi := by
  have hNonneg := pctOptimalityGap_nonneg hzMinusK hMinXi hPos
  rw [scenarioEffectiveness_apply]
  linarith

end EvaluationIndices

/-! ### 2. MILP reformulation of scenario clustering -/

section MILPClustering

variable {ι E : Type*}

/-- Feasibility predicate for the MILP scenario clustering formulation (Equations 12b–12f):
`u j ∈ {0, 1}` selects representative scenarios, `v i j ∈ {0, 1}` assigns scenario `i` to
representative `j` (`v i j ≤ u j`, `v j j = u j`, `∑ j, v i j = 1`), `∑ j, u j = K`, and
`l j` upper-bounds the cluster-`j` weighted PDD sum. -/
@[expose] def IsMILPClusterFeasible [Fintype ι] (γ : ι → ℝ) (F : ι → ι → ℝ)
    (u : ι → ℝ) (v : ι → ι → ℝ) (l : ι → ℝ) (K : ℕ) : Prop :=
  (∀ j : ι, ∑ i : ι, γ i * v i j * (F j i - F i i + F i j - F j j) ≤ l j) ∧
    (∀ i j : ι, v i j ≤ u j) ∧
    (∀ j : ι, v j j = u j) ∧
    (∀ i : ι, ∑ j : ι, v i j = 1) ∧
    (∑ j : ι, u j = (K : ℝ)) ∧
    (∀ i j : ι, IsBinary (v i j)) ∧
    (∀ j : ι, IsBinary (u j))

/-- Definitional equation for `IsMILPClusterFeasible`. -/
lemma isMILPClusterFeasible_def [Fintype ι] (γ : ι → ℝ) (F : ι → ι → ℝ)
    (u : ι → ℝ) (v : ι → ι → ℝ) (l : ι → ℝ) (K : ℕ) :
    IsMILPClusterFeasible γ F u v l K =
      ((∀ j : ι, ∑ i : ι, γ i * v i j * (F j i - F i i + F i j - F j j) ≤ l j) ∧
        (∀ i j : ι, v i j ≤ u j) ∧
        (∀ j : ι, v j j = u j) ∧
        (∀ i : ι, ∑ j : ι, v i j = 1) ∧
        (∑ j : ι, u j = (K : ℝ)) ∧
        (∀ i j : ι, IsBinary (v i j)) ∧
        (∀ j : ι, IsBinary (u j))) := rfl

/-- Characterization of `IsMILPClusterFeasible`. -/
@[simp, grind =]
lemma isMILPClusterFeasible_iff [Fintype ι] (γ : ι → ℝ) (F : ι → ι → ℝ)
    (u : ι → ℝ) (v : ι → ι → ℝ) (l : ι → ℝ) (K : ℕ) :
    IsMILPClusterFeasible γ F u v l K ↔
      (∀ j : ι, ∑ i : ι, γ i * v i j * (F j i - F i i + F i j - F j j) ≤ l j) ∧
        (∀ i j : ι, v i j ≤ u j) ∧
        (∀ j : ι, v j j = u j) ∧
        (∀ i : ι, ∑ j : ι, v i j = 1) ∧
        (∑ j : ι, u j = (K : ℝ)) ∧
        (∀ i j : ι, IsBinary (v i j)) ∧
        (∀ j : ι, IsBinary (u j)) := Iff.rfl

/-- MILP clustering objective `∑ j, l j + β * K / N` balancing within-cluster PDD dispersion
against the scenario reduction ratio `K / N`. -/
@[expose] noncomputable def milpClusterObj [Fintype ι] (β : ℝ) (l : ι → ℝ) (K : ℕ) : ℝ :=
  ∑ j : ι, l j + β * (K : ℝ) / (Fintype.card ι : ℝ)

/-- Definitional equation for `milpClusterObj`. -/
lemma milpClusterObj_def [Fintype ι] (β : ℝ) (l : ι → ℝ) (K : ℕ) :
    milpClusterObj (ι := ι) β l K = ∑ j : ι, l j + β * (K : ℝ) / (Fintype.card ι : ℝ) := rfl

/-- Evaluation equation for `milpClusterObj`. -/
@[simp, grind =]
lemma milpClusterObj_apply [Fintype ι] (β : ℝ) (l : ι → ℝ) (K : ℕ) :
    milpClusterObj (ι := ι) β l K = ∑ j : ι, l j + β * (K : ℝ) / (Fintype.card ι : ℝ) := rfl

/-- Cluster weight `ω_k = ∑ i, v i k * γ i` associated with MILP assignment variables `v`. -/
@[expose] def milpClusterWeight [Fintype ι] (γ : ι → ℝ) (v : ι → ι → ℝ) (k : ι) : ℝ :=
  ∑ i : ι, v i k * γ i

/-- Definitional equation for `milpClusterWeight`. -/
lemma milpClusterWeight_def [Fintype ι] (γ : ι → ℝ) (v : ι → ι → ℝ) (k : ι) :
    milpClusterWeight γ v k = ∑ i : ι, v i k * γ i := rfl

/-- Evaluation equation for `milpClusterWeight`. -/
@[simp, grind =]
lemma milpClusterWeight_apply [Fintype ι] (γ : ι → ℝ) (v : ι → ι → ℝ) (k : ι) :
    milpClusterWeight γ v k = ∑ i : ι, v i k * γ i := rfl

/-- Finite set of representative scenario indices `{j | u j = 1}` selected by binary vector `u`. -/
noncomputable def milpRepSet [Fintype ι] (u : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun j ↦ u j = 1) (Classical.decPred _) Finset.univ

/-- Cluster `{i | v i j = 1}` assigned to scenario `j` by binary matrix `v`. -/
noncomputable def milpCluster [Fintype ι] (v : ι → ι → ℝ) (j : ι) : Finset ι :=
  @Finset.filter ι (fun i ↦ v i j = 1) (Classical.decPred _) Finset.univ

private lemma mem_milpRepSet_iff [Fintype ι] {u : ι → ℝ} {j : ι} :
    j ∈ milpRepSet u ↔ u j = 1 := by
  classical
  simp [milpRepSet]

private lemma mem_milpCluster_iff [Fintype ι] {v : ι → ι → ℝ} {j i : ι} :
    i ∈ milpCluster v j ↔ v i j = 1 := by
  classical
  simp [milpCluster]

/-- For a binary vector `u` with `∑ j, u j = K`, the selected representative set `milpRepSet u`
has exact cardinality `K`. -/
theorem card_milpRepSet_eq [Fintype ι] {u : ι → ℝ} {K : ℕ}
    (huBin : ∀ j : ι, IsBinary (u j)) (huSum : ∑ j : ι, u j = (K : ℝ)) :
    (milpRepSet u).card = K := by
  classical
  have hSum : ∑ j : ι, u j = ((milpRepSet u).card : ℝ) := by
    rw [milpRepSet, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · simp [hj]
    · have hj0 : u j = 0 := (huBin j).resolve_right hj
      simp [hj0]
  exact Nat.cast_injective (hSum.symm.trans huSum)

/-- Every MILP-feasible clustering solution `(u, v, l, K)` induces a canonical scenario partition
`IsScenarioPartition` indexed by the selected representatives `milpRepSet u`. -/
theorem isScenarioPartition_milpCluster [Fintype ι] {γ : ι → ℝ} {F : ι → ι → ℝ}
    {u : ι → ℝ} {v : ι → ι → ℝ} {l : ι → ℝ} {K : ℕ}
    (hFeas : IsMILPClusterFeasible γ F u v l K) :
    IsScenarioPartition (fun j : milpRepSet u ↦ milpCluster v j.1) := by
  classical
  rcases hFeas with ⟨_, hvLeU, hvDiag, hvRow, _, hvBin, huBin⟩
  refine ⟨fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_, fun i ↦ ?_⟩
  · refine ⟨j.1, mem_milpCluster_iff.mpr ?_⟩
    rw [hvDiag j.1]
    exact mem_milpRepSet_iff.mp j.2
  · dsimp only
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 : v i j₁.1 = 1 := mem_milpCluster_iff.mp hi₁
    have h2 : v i j₂.1 = 1 := mem_milpCluster_iff.mp hi₂
    have hSub : j₁.1 ≠ j₂.1 := Subtype.coe_ne_coe.mpr hne
    have hNonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ v i j := fun j _ ↦ (hvBin i j).nonneg
    have hPairLe : v i j₁.1 + v i j₂.1 ≤ ∑ j : ι, v i j := by
      have hSubSet : ({j₁.1, j₂.1} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      calc
        v i j₁.1 + v i j₂.1
            = ∑ j ∈ ({j₁.1, j₂.1} : Finset ι), v i j := by
              rw [Finset.sum_pair hSub]
        _ ≤ ∑ j : ι, v i j := Finset.sum_le_sum_of_subset_of_nonneg hSubSet
              fun j _ _ ↦ hNonneg j (Finset.mem_univ j)
    linarith [hvRow i]
  · have hExists : ∃ j : ι, v i j = 1 := by
      by_contra hAll
      push Not at hAll
      have hZero : ∀ j : ι, v i j = 0 := fun j ↦
        (hvBin i j).resolve_right (hAll j)
      have hSum0 : ∑ j : ι, v i j = 0 := Finset.sum_eq_zero fun j _ ↦ hZero j
      linarith [hvRow i]
    obtain ⟨j, hvij⟩ := hExists
    have huj : u j = 1 := by
      rcases huBin j with h0 | h1
      · linarith [hvLeU i j]
      · exact h1
    exact ⟨⟨j, mem_milpRepSet_iff.mpr huj⟩, mem_milpCluster_iff.mpr hvij⟩

/-- The MILP cluster weight `milpClusterWeight γ v j` equals `groupWeight γ (milpCluster v j)`
whenever column `j` of `v` is binary. -/
theorem milpClusterWeight_eq_groupWeight [Fintype ι] (γ : ι → ℝ) {v : ι → ι → ℝ} {j : ι}
    (hvBin : ∀ i : ι, IsBinary (v i j)) :
    milpClusterWeight γ v j = groupWeight γ (milpCluster v j) := by
  classical
  rw [milpClusterWeight_apply, groupWeight_apply, milpCluster, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rw [h, one_mul]
  · have h0 : v i j = 0 := (hvBin i).resolve_right h
    rw [h0, zero_mul]

/-- For a MILP-feasible solution and probability weights `IsProbWeights γ`, the induced cluster
weights `milpClusterWeight γ v j` sum to `1`. -/
theorem sum_milpClusterWeight_eq_one [Fintype ι] {γ : ι → ℝ} (hγ : IsProbWeights γ)
    {F : ι → ι → ℝ} {u : ι → ℝ} {v : ι → ι → ℝ} {l : ι → ℝ} {K : ℕ}
    (hFeas : IsMILPClusterFeasible γ F u v l K) :
    ∑ j : milpRepSet u, milpClusterWeight γ v j.1 = 1 := by
  have hPart := isScenarioPartition_milpCluster hFeas
  have hCongr : ∑ j : milpRepSet u, milpClusterWeight γ v j.1 =
      ∑ j : milpRepSet u, groupWeight γ (milpCluster v j.1) :=
    Finset.sum_congr rfl fun j _ ↦
      milpClusterWeight_eq_groupWeight γ (fun i ↦ hFeas.2.2.2.2.2.1 i j.1)
  rw [hCongr]
  exact sum_groupWeight_eq_one hγ hPart

private lemma spdd_milpCluster_eq_sum [Fintype ι] {f : E → ℝ} {G : ι → E → ℝ} {γ : ι → ℝ}
    {zStar : ι → E} {u : ι → ℝ} {v : ι → ι → ℝ} {l : ι → ℝ} {K : ℕ}
    (hFeas : IsMILPClusterFeasible γ (problemSpaceMatrix f G zStar) u v l K) :
    spdd f G γ zStar (fun j : milpRepSet u ↦ milpCluster v j.1)
      (fun j : milpRepSet u ↦ j.1) =
      ∑ j : ι, ∑ i : ι, γ i * v i j *
        (problemSpaceMatrix f G zStar j i - problemSpaceMatrix f G zStar i i +
          problemSpaceMatrix f G zStar i j - problemSpaceMatrix f G zStar j j) := by
  classical
  rcases hFeas with ⟨_, hvLeU, _, _, _, hvBin, huBin⟩
  have hTerm : ∀ j : ι,
      (if u j = 1 then
        ∑ i ∈ milpCluster v j, γ i * problemDrivenDist f G zStar i j else 0) =
      ∑ i : ι, γ i * v i j *
        (problemSpaceMatrix f G zStar j i - problemSpaceMatrix f G zStar i i +
          problemSpaceMatrix f G zStar i j - problemSpaceMatrix f G zStar j j) := by
    intro j
    split_ifs with hj
    · rw [milpCluster, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← problemDrivenDist_eq_problemSpaceMatrix]
      split_ifs with hij
      · rw [hij]; ring
      · have h0 : v i j = 0 := (hvBin i j).resolve_right hij
        rw [h0]; ring
    · have huj0 : u j = 0 := (huBin j).resolve_right hj
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hvij0 : v i j = 0 := by
        rcases hvBin i j with h0 | h1
        · exact h0
        · linarith [hvLeU i j]
      simp [hvij0]
  rw [spdd_apply, Finset.sum_coe_sort (milpRepSet u)
    (fun j ↦ ∑ i ∈ milpCluster v j, γ i * problemDrivenDist f G zStar i j),
    milpRepSet, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ ↦ hTerm j

/-- For `F = problemSpaceMatrix f G zStar`, any MILP-feasible solution `(u, v, l, K)` satisfies
`spdd ≤ ∑ j, l j` on its induced partition and representatives. -/
theorem spdd_milpCluster_le_sum_epigraph [Fintype ι] {f : E → ℝ} {G : ι → E → ℝ} {γ : ι → ℝ}
    {zStar : ι → E} {u : ι → ℝ} {v : ι → ι → ℝ} {l : ι → ℝ} {K : ℕ}
    (hFeas : IsMILPClusterFeasible γ (problemSpaceMatrix f G zStar) u v l K) :
    spdd f G γ zStar (fun j : milpRepSet u ↦ milpCluster v j.1)
      (fun j : milpRepSet u ↦ j.1) ≤ ∑ j : ι, l j :=
  (spdd_milpCluster_eq_sum hFeas).trans_le (Finset.sum_le_sum fun j _ ↦ hFeas.1 j)

/-- When the epigraph constraints (12b) hold with equality, `spdd` equals `∑ j, l j`. -/
theorem spdd_milpCluster_eq_sum_epigraph [Fintype ι] {f : E → ℝ} {G : ι → E → ℝ} {γ : ι → ℝ}
    {zStar : ι → E} {u : ι → ℝ} {v : ι → ι → ℝ} {l : ι → ℝ} {K : ℕ}
    (hFeas : IsMILPClusterFeasible γ (problemSpaceMatrix f G zStar) u v l K)
    (hTight : ∀ j : ι,
      ∑ i : ι, γ i * v i j *
        (problemSpaceMatrix f G zStar j i - problemSpaceMatrix f G zStar i i +
          problemSpaceMatrix f G zStar i j - problemSpaceMatrix f G zStar j j) = l j) :
    spdd f G γ zStar (fun j : milpRepSet u ↦ milpCluster v j.1)
      (fun j : milpRepSet u ↦ j.1) = ∑ j : ι, l j :=
  (spdd_milpCluster_eq_sum hFeas).trans (Finset.sum_congr rfl fun j _ ↦ hTight j)

/-- Reverse embedding: every scenario partition `C : κ → Finset ι` with in-cluster
representatives `rep : κ → ι` (`rep k ∈ C k`) induces a MILP-feasible clustering solution
`(u, v, l, Fintype.card κ)` whose epigraph sum `∑ j, l j` equals `spdd f G γ zStar C rep`. -/
theorem exists_isMILPClusterFeasible_of_partition {κ : Type*} [Fintype ι] [Fintype κ] {f : E → ℝ}
    {G : ι → E → ℝ} {γ : ι → ℝ} {zStar : ι → E} {C : κ → Finset ι}
    (hC : IsScenarioPartition C) {rep : κ → ι} (hRepMem : ∀ k : κ, rep k ∈ C k) :
    ∃ u : ι → ℝ, ∃ v : ι → ι → ℝ, ∃ l : ι → ℝ,
      IsMILPClusterFeasible γ (problemSpaceMatrix f G zStar) u v l (Fintype.card κ) ∧
        ∑ j : ι, l j = spdd f G γ zStar C rep := by
  classical
  have hRepInj : Function.Injective rep := by
    intro k₁ k₂ hEq
    by_contra hNe
    have hMem₂ : rep k₁ ∈ C k₂ := hEq ▸ hRepMem k₂
    exact Finset.disjoint_left.mp (hC.disjoint hNe) (hRepMem k₁) hMem₂
  let u : ι → ℝ := fun j ↦ if ∃ k : κ, rep k = j then 1 else 0
  let v : ι → ι → ℝ := fun i j ↦ if ∃ k : κ, rep k = j ∧ i ∈ C k then 1 else 0
  let l : ι → ℝ := fun j ↦
    ∑ i : ι, γ i * v i j *
      (problemSpaceMatrix f G zStar j i - problemSpaceMatrix f G zStar i i +
        problemSpaceMatrix f G zStar i j - problemSpaceMatrix f G zStar j j)
  refine ⟨u, v, l, ⟨fun _ ↦ le_rfl, fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, ?_, fun i j ↦ ?_,
    fun j ↦ ?_⟩, ?_⟩
  · dsimp only [u, v]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · rcases h1 with ⟨k, hk, _⟩
      exact absurd ⟨k, hk⟩ h2
    · exact zero_le_one
    · exact le_rfl
  · dsimp only [u, v]
    by_cases hj : ∃ k : κ, rep k = j
    · obtain ⟨k, rfl⟩ := hj
      have h1 : ∃ k' : κ, rep k' = rep k ∧ rep k ∈ C k' := ⟨k, rfl, hRepMem k⟩
      have h2 : ∃ k' : κ, rep k' = rep k := ⟨k, rfl⟩
      simp [h1, h2]
    · have h1 : ¬ ∃ k' : κ, rep k' = j ∧ j ∈ C k' := fun ⟨k', hk', _⟩ ↦ hj ⟨k', hk'⟩
      simp [hj, h1]
  · obtain ⟨k₀, hk₀⟩ := hC.exists_mem i
    rw [Finset.sum_eq_single (rep k₀)]
    · dsimp only [v]
      have hEx : ∃ k : κ, rep k = rep k₀ ∧ i ∈ C k := ⟨k₀, rfl, hk₀⟩
      simp [hEx]
    · intro j _ hjNe
      dsimp only [v]
      have hNotEx : ¬ ∃ k : κ, rep k = j ∧ i ∈ C k := by
        rintro ⟨k, rfl, hik⟩
        have hkEq : k = k₀ := by
          by_contra hNe
          exact Finset.disjoint_left.mp (hC.disjoint hNe) hik hk₀
        exact hjNe (congrArg rep hkEq)
      simp [hNotEx]
    · intro hMem
      exact absurd (Finset.mem_univ _) hMem
  · dsimp only [u]
    have hImage : Finset.univ.filter (fun j : ι ↦ ∃ k : κ, rep k = j) =
        Finset.univ.image rep := by
      ext j
      simp [eq_comm]
    rw [← Finset.sum_filter, hImage, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_image_of_injective _ hRepInj, Finset.card_univ]
  · dsimp only [v]
    split_ifs
    · exact isBinary_one
    · exact isBinary_zero
  · dsimp only [u]
    split_ifs
    · exact isBinary_one
    · exact isBinary_zero
  · dsimp only [l]
    have hTerm : ∀ k : κ,
        ∑ i ∈ C k, γ i * problemDrivenDist f G zStar i (rep k) =
          ∑ i : ι, γ i * v i (rep k) *
            (problemSpaceMatrix f G zStar (rep k) i - problemSpaceMatrix f G zStar i i +
              problemSpaceMatrix f G zStar i (rep k) -
              problemSpaceMatrix f G zStar (rep k) (rep k)) := by
      intro k
      rw [← Finset.sum_subset (Finset.subset_univ (C k))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hv1 : v i (rep k) = 1 := by
          dsimp only [v]
          have hEx : ∃ k' : κ, rep k' = rep k ∧ i ∈ C k' := ⟨k, rfl, hi⟩
          simp [hEx]
        rw [hv1, mul_one, ← problemDrivenDist_eq_problemSpaceMatrix]
      · intro i _ hiNot
        have hv0 : v i (rep k) = 0 := by
          dsimp only [v]
          have hNotEx : ¬ ∃ k' : κ, rep k' = rep k ∧ i ∈ C k' := by
            rintro ⟨k', hkEq, hik'⟩
            exact hiNot (hRepInj hkEq ▸ hik')
          simp [hNotEx]
        simp [hv0]
    have hSumRep :
        (∑ k : κ, ∑ i : ι, γ i * v i (rep k) *
          (problemSpaceMatrix f G zStar (rep k) i - problemSpaceMatrix f G zStar i i +
            problemSpaceMatrix f G zStar i (rep k) -
            problemSpaceMatrix f G zStar (rep k) (rep k))) =
        ∑ j : ι, ∑ i : ι, γ i * v i j *
          (problemSpaceMatrix f G zStar j i - problemSpaceMatrix f G zStar i i +
            problemSpaceMatrix f G zStar i j - problemSpaceMatrix f G zStar j j) := by
      rw [← Finset.sum_image (f := fun j ↦ ∑ i : ι, γ i * v i j *
            (problemSpaceMatrix f G zStar j i - problemSpaceMatrix f G zStar i i +
              problemSpaceMatrix f G zStar i j - problemSpaceMatrix f G zStar j j))
          (g := rep) (fun _ _ _ _ h ↦ hRepInj h)]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjNot ↦ ?_
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hv0 : v i j = 0 := by
        dsimp only [v]
        have hNotEx : ¬ ∃ k : κ, rep k = j ∧ i ∈ C k := by
          rintro ⟨k, rfl, _⟩
          exact hjNot (Finset.mem_image_of_mem rep (Finset.mem_univ k))
        simp [hNotEx]
      simp [hv0]
    rw [spdd_apply]
    calc
      (∑ j : ι, ∑ i : ι, γ i * v i j *
        (problemSpaceMatrix f G zStar j i - problemSpaceMatrix f G zStar i i +
          problemSpaceMatrix f G zStar i j - problemSpaceMatrix f G zStar j j))
          = ∑ k : κ, ∑ i : ι, γ i * v i (rep k) *
              (problemSpaceMatrix f G zStar (rep k) i - problemSpaceMatrix f G zStar i i +
                problemSpaceMatrix f G zStar i (rep k) -
                problemSpaceMatrix f G zStar (rep k) (rep k)) := hSumRep.symm
      _ = ∑ k : κ, ∑ i ∈ C k, γ i * problemDrivenDist f G zStar i (rep k) :=
          Finset.sum_congr rfl fun k _ ↦ (hTerm k).symm

end MILPClustering

/-! ### 3. Worst-case scenario outlier indicator and parallel runtime complexity -/

section OutlierAndRuntime

variable {ι : Type*}

/-- Total scenario adaptability cost `∑ j, F_{ji}` evaluating all scenario-optimal decisions
`z*_{ξⱼ}` under scenario `ξᵢ` (Section 4.2). -/
def scenarioAdaptabilitySum [Fintype ι] (F : ι → ι → ℝ) (i : ι) : ℝ :=
  ∑ j : ι, F j i

/-- Second-order forward difference `Δ²(a)_k = a_{k+2} - 2 a_{k+1} + a_k` used to detect
worst-case outlier scenarios in sorted adaptability profiles. -/
def secondOrderDiff (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  a (k + 2) - 2 * a (k + 1) + a k

/-- Theoretical parallel execution time
`τ = (⌈N / W⌉ + ⌈N(N - 1) / W⌉) * τ_s + τ_c + τ_o(K)` of the PDSR framework on `W` parallel
processors (Section 4.3). -/
noncomputable def pdsrParallelTime (N W : ℕ) (tauS tauC tauO : ℝ) : ℝ :=
  ((Nat.ceil ((N : ℝ) / (W : ℝ)) : ℝ) +
    (Nat.ceil (((N * (N - 1) : ℕ) : ℝ) / (W : ℝ)) : ℝ)) * tauS + tauC + tauO

/-- When `2 ≤ N` and at least `N * (N - 1)` parallel processors are available (`N * (N - 1) ≤ W`),
both ceiling batch counts equal `1`, yielding `τ = 2 * τ_s + τ_c + τ_o`. -/
theorem pdsrParallelTime_full_parallel {N W : ℕ} (hN : 2 ≤ N) (hW : N * (N - 1) ≤ W)
    (tauS tauC tauO : ℝ) :
    pdsrParallelTime N W tauS tauC tauO = 2 * tauS + tauC + tauO := by
  have hWPos : 0 < W := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hW
  have hWReal : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hWPos
  have hNLeW : N ≤ W := le_trans (Nat.le_mul_of_pos_right N (by omega)) hW
  have hCeil1 : Nat.ceil ((N : ℝ) / (W : ℝ)) = 1 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    refine ⟨?_, ?_⟩
    · simp only [Nat.sub_self, Nat.cast_zero]
      exact div_pos (Nat.cast_pos.mpr (by omega)) hWReal
    · rw [Nat.cast_one, div_le_one hWReal]
      exact Nat.cast_le.mpr hNLeW
  have hCeil2 : Nat.ceil (((N * (N - 1) : ℕ) : ℝ) / (W : ℝ)) = 1 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    refine ⟨?_, ?_⟩
    · simp only [Nat.sub_self, Nat.cast_zero]
      exact div_pos (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))) hWReal
    · rw [Nat.cast_one, div_le_one hWReal]
      exact Nat.cast_le.mpr hW
  rw [pdsrParallelTime, hCeil1, hCeil2]
  norm_num

end OutlierAndRuntime

end Papers.arxiv_2404_07810
