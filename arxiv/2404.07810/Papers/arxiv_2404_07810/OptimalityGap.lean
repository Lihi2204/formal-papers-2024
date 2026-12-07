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

public import PaperLib.Optimization.StochasticProgramming.ScenarioGrouping

/-!
# Two-Stage Stochastic Optimization and Scenario Reduction Optimality Gap

Formalizes Sections 2.1 and 2.2 of Zhuang, Cheng, Qi, Almassalkhi, and Liu,
*Problem-Driven Scenario Reduction Framework for Power System Stochastic Operation*
(`arXiv:2404.07810v3`), on canonical two-stage stochastic programming and scenario-partition
carriers from `PaperLib.Optimization.StochasticProgramming`:

1. **Original and reduced two-stage stochastic optimization**: scenario-specific objectives
   `scenarioObj`, expected objective decomposition via `Optimization.twoStageObjective`, and
   cluster-weighted reduced objectives `reducedTwoStageObj` built over
   `Optimization.IsScenarioPartition` and `Optimization.groupWeight`.
2. **Scenario reduction optimality gap (`srOptimalityGap`)**: nonnegativity of the optimality
   gap, the two-sided objective-difference bound, exact cluster-wise decomposition of
   `F(z, ξ) - F(z, ζ)`, the absolute-value cluster bound, and the Lipschitz-type and bounded-domain
   upper bounds in terms of the weighted within-cluster distance sum.

## Main declarations

- `scenarioObj`, `scenarioObj_def`, `scenarioObj_apply`, `twoStageObjective_eq_sum_scenarioObj`
- `reducedTwoStageObj`, `reducedTwoStageObj_def`, `reducedTwoStageObj_apply`,
  `reducedTwoStageObj_eq_sum_scenarioObj`
- `srOptimalityGap`, `srOptimalityGap_def`, `srOptimalityGap_apply`, `srOptimalityGap_nonneg`,
  `srOptimalityGap_le_two_sided_diff`, `twoStageObjective_sub_reducedTwoStageObj_eq_sum`,
  `srOptimalityGap_le_sum_abs`, `srOptimalityGap_le_sum_dist`, `srOptimalityGap_le_two_mul_bound`

## Source correspondence

Corresponds to `PDSR.tex` (`arXiv:2404.07810v3`, Section II-A–B):
- Eqs. (1a)–(1b): `scenarioObj`, `twoStageObjective_eq_sum_scenarioObj`.
- Eqs. (2a)–(2b): `reducedTwoStageObj`, `reducedTwoStageObj_eq_sum_scenarioObj`.
- Eq. (3): `srOptimalityGap`, `srOptimalityGap_nonneg`.
- Eq. (4): `srOptimalityGap_le_two_sided_diff`.
- Eq. (5): `twoStageObjective_sub_reducedTwoStageObj_eq_sum`.
- Eq. (6): `srOptimalityGap_le_sum_abs`.
- Eqs. (7)–(8): `srOptimalityGap_le_sum_dist`.
- Eq. (8) and Section II-B (`‖z‖ ≤ M`, abstract `d` form of Eq. (11)):
  `srOptimalityGap_le_two_mul_bound`.

## Formalization Notes

None for the results in this module.
-/

public section

open Optimization

namespace Papers.arxiv_2404_07810

/-! ### 1. Scenario-specific and reduced two-stage stochastic objectives -/

section Objectives

variable {ι κ E : Type*}

/-- Scenario-specific two-stage objective `F(z, ξᵢ) = f(z) + G(ξᵢ | z)` combining the
first-stage objective `f` with the second-stage recourse value `G i`. -/
@[expose] def scenarioObj (f : E → ℝ) (G : ι → E → ℝ) (i : ι) (z : E) : ℝ :=
  f z + G i z

/-- Definitional equation for `scenarioObj`. -/
lemma scenarioObj_def (f : E → ℝ) (G : ι → E → ℝ) (i : ι) (z : E) :
    scenarioObj f G i z = f z + G i z := rfl

/-- Evaluation equation for `scenarioObj`. -/
@[simp, grind =]
lemma scenarioObj_apply (f : E → ℝ) (G : ι → E → ℝ) (i : ι) (z : E) :
    scenarioObj f G i z = f z + G i z := rfl

/-- Under probability weights `IsProbWeights γ`, the two-stage stochastic objective
`twoStageObjective f γ G z` equals the weighted average `∑ i, γ i * scenarioObj f G i z`. -/
theorem twoStageObjective_eq_sum_scenarioObj [Fintype ι] (f : E → ℝ) {γ : ι → ℝ}
    (hγ : IsProbWeights γ) (G : ι → E → ℝ) (z : E) :
    twoStageObjective f γ G z = ∑ i : ι, γ i * scenarioObj f G i z := by
  rw [twoStageObjective_eq_recourseObjective f hγ G z, recourseObjective_apply]
  rfl

/-- Two-stage stochastic objective formulated on a reduced representative scenario set indexed by
`κ`, where cluster `C k` is represented by scenario `rep k` with aggregated weight
`groupWeight γ (C k) = ∑ i ∈ C k, γ i`. -/
@[expose] def reducedTwoStageObj [Fintype κ] (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ)
    (C : κ → Finset ι) (rep : κ → ι) (z : E) : ℝ :=
  twoStageObjective f (fun k ↦ groupWeight γ (C k)) (fun k ↦ G (rep k)) z

/-- Definitional equation for `reducedTwoStageObj`. -/
lemma reducedTwoStageObj_def [Fintype κ] (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ)
    (C : κ → Finset ι) (rep : κ → ι) (z : E) :
    reducedTwoStageObj f G γ C rep z =
      twoStageObjective f (fun k ↦ groupWeight γ (C k)) (fun k ↦ G (rep k)) z := rfl

/-- Evaluation equation for `reducedTwoStageObj`. -/
@[simp, grind =]
lemma reducedTwoStageObj_apply [Fintype κ] (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ)
    (C : κ → Finset ι) (rep : κ → ι) (z : E) :
    reducedTwoStageObj f G γ C rep z =
      f z + ∑ k : κ, groupWeight γ (C k) * G (rep k) z := by
  rw [reducedTwoStageObj_def, twoStageObjective_apply]

/-- For probability weights `IsProbWeights γ` and a scenario partition `IsScenarioPartition C`,
`reducedTwoStageObj` equals `∑ k, groupWeight γ (C k) * scenarioObj f G (rep k) z`. -/
theorem reducedTwoStageObj_eq_sum_scenarioObj [Fintype ι] [Fintype κ] (f : E → ℝ) {γ : ι → ℝ}
    (hγ : IsProbWeights γ) (G : ι → E → ℝ) {C : κ → Finset ι} (hC : IsScenarioPartition C)
    (rep : κ → ι) (z : E) :
    reducedTwoStageObj f G γ C rep z =
      ∑ k : κ, groupWeight γ (C k) * scenarioObj f G (rep k) z := by
  have hω : IsProbWeights (fun k ↦ groupWeight γ (C k)) :=
    ⟨fun k ↦ groupWeight_nonneg fun i _ ↦ hγ.nonneg i, sum_groupWeight_eq_one hγ hC⟩
  rw [reducedTwoStageObj_def, twoStageObjective_eq_recourseObjective f hω, recourseObjective_apply]
  rfl

end Objectives

/-! ### 2. Scenario reduction optimality gap and upper bounds -/

section OptimalityGapBounds

variable {ι κ E : Type*}

/-- Scenario reduction optimality gap `OG = F(z*_ζ, ξ) - F(z*_ξ, ξ)` measuring the suboptimality
of a reduced-problem solution `zStarZeta` evaluated on the original two-stage objective relative
to an original-problem optimal solution `zStarXi`. -/
@[expose] def srOptimalityGap [Fintype ι] (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ)
    (zStarZeta zStarXi : E) : ℝ :=
  twoStageObjective f γ G zStarZeta - twoStageObjective f γ G zStarXi

/-- Definitional equation for `srOptimalityGap`. -/
lemma srOptimalityGap_def [Fintype ι] (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ)
    (zStarZeta zStarXi : E) :
    srOptimalityGap f G γ zStarZeta zStarXi =
      twoStageObjective f γ G zStarZeta - twoStageObjective f γ G zStarXi := rfl

/-- Evaluation equation for `srOptimalityGap`. -/
@[simp, grind =]
lemma srOptimalityGap_apply [Fintype ι] (f : E → ℝ) (G : ι → E → ℝ) (γ : ι → ℝ)
    (zStarZeta zStarXi : E) :
    srOptimalityGap f G γ zStarZeta zStarXi =
      twoStageObjective f γ G zStarZeta - twoStageObjective f γ G zStarXi := rfl

/-- Nonnegativity of `srOptimalityGap` whenever `zStarZeta` is feasible in `Z` and `zStarXi`
minimizes the original two-stage objective on `Z`. -/
theorem srOptimalityGap_nonneg [Fintype ι] {Z : Set E} {f : E → ℝ} {G : ι → E → ℝ} {γ : ι → ℝ}
    {zStarZeta zStarXi : E} (hzZeta : zStarZeta ∈ Z)
    (hMinXi : IsMinOn (twoStageObjective f γ G) Z zStarXi) :
    0 ≤ srOptimalityGap f G γ zStarZeta zStarXi := by
  rw [srOptimalityGap_apply]
  exact sub_nonneg.mpr (hMinXi hzZeta)

/-- Two-sided objective-difference upper bound on `srOptimalityGap`: since `zStarXi ∈ Z` and
`zStarZeta` minimizes `reducedTwoStageObj` on `Z`,
`OG ≤ (F(z*_ζ, ξ) - F(z*_ζ, ζ)) - (F(z*_ξ, ξ) - F(z*_ξ, ζ))`. -/
theorem srOptimalityGap_le_two_sided_diff [Fintype ι] [Fintype κ] {Z : Set E} {f : E → ℝ}
    {G : ι → E → ℝ} {γ : ι → ℝ} {C : κ → Finset ι} {rep : κ → ι} {zStarZeta zStarXi : E}
    (hzXi : zStarXi ∈ Z)
    (hMinZeta : IsMinOn (reducedTwoStageObj f G γ C rep) Z zStarZeta) :
    srOptimalityGap f G γ zStarZeta zStarXi ≤
      (twoStageObjective f γ G zStarZeta - reducedTwoStageObj f G γ C rep zStarZeta) -
        (twoStageObjective f γ G zStarXi - reducedTwoStageObj f G γ C rep zStarXi) := by
  have hDiff : 0 ≤ reducedTwoStageObj f G γ C rep zStarXi -
      reducedTwoStageObj f G γ C rep zStarZeta :=
    sub_nonneg.mpr (hMinZeta hzXi)
  rw [srOptimalityGap_apply]
  linarith

/-- Cluster-wise decomposition of the objective difference `F(z, ξ) - F(z, ζ)` over a scenario
partition `IsScenarioPartition C` under probability weights `IsProbWeights γ`. -/
theorem twoStageObjective_sub_reducedTwoStageObj_eq_sum [Fintype ι] [Fintype κ] (f : E → ℝ)
    {γ : ι → ℝ} (hγ : IsProbWeights γ) (G : ι → E → ℝ) {C : κ → Finset ι}
    (hC : IsScenarioPartition C) (rep : κ → ι) (z : E) :
    twoStageObjective f γ G z - reducedTwoStageObj f G γ C rep z =
      ∑ k : κ, ∑ i ∈ C k, γ i * (scenarioObj f G i z - scenarioObj f G (rep k) z) := by
  rw [twoStageObjective_eq_sum_scenarioObj f hγ G z,
    reducedTwoStageObj_eq_sum_scenarioObj f hγ G hC rep z,
    ← hC.sum_eq_sum (fun i ↦ γ i * scenarioObj f G i z), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [groupWeight_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Upper bound on `srOptimalityGap` in terms of cluster-weighted absolute scenario objective
differences at `zStarZeta` and `zStarXi`. -/
theorem srOptimalityGap_le_sum_abs [Fintype ι] [Fintype κ] {Z : Set E} {f : E → ℝ}
    {G : ι → E → ℝ} {γ : ι → ℝ} (hγ : IsProbWeights γ) {C : κ → Finset ι}
    (hC : IsScenarioPartition C) (rep : κ → ι) {zStarZeta zStarXi : E}
    (hzXi : zStarXi ∈ Z)
    (hMinZeta : IsMinOn (reducedTwoStageObj f G γ C rep) Z zStarZeta) :
    srOptimalityGap f G γ zStarZeta zStarXi ≤
      ∑ k : κ, ∑ i ∈ C k, γ i *
        (|scenarioObj f G i zStarZeta - scenarioObj f G (rep k) zStarZeta| +
          |scenarioObj f G i zStarXi - scenarioObj f G (rep k) zStarXi|) := by
  calc
    srOptimalityGap f G γ zStarZeta zStarXi
        ≤ (twoStageObjective f γ G zStarZeta - reducedTwoStageObj f G γ C rep zStarZeta) -
            (twoStageObjective f γ G zStarXi - reducedTwoStageObj f G γ C rep zStarXi) :=
          srOptimalityGap_le_two_sided_diff hzXi hMinZeta
    _ = ∑ k : κ, ∑ i ∈ C k, γ i *
          ((scenarioObj f G i zStarZeta - scenarioObj f G (rep k) zStarZeta) -
            (scenarioObj f G i zStarXi - scenarioObj f G (rep k) zStarXi)) := by
          rw [twoStageObjective_sub_reducedTwoStageObj_eq_sum f hγ G hC rep zStarZeta,
            twoStageObjective_sub_reducedTwoStageObj_eq_sum f hγ G hC rep zStarXi,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ ≤ ∑ k : κ, ∑ i ∈ C k, γ i *
          (|scenarioObj f G i zStarZeta - scenarioObj f G (rep k) zStarZeta| +
            |scenarioObj f G i zStarXi - scenarioObj f G (rep k) zStarXi|) := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (hγ.nonneg i)
          exact (le_abs_self _).trans (abs_sub _ _)

/-- Lipschitz-type scenario reduction optimality gap bound: if
`|F(z, ξᵢ) - F(z, ξⱼ)| ≤ h ‖z‖ * d i j` for all `z ∈ Z`, then
`OG ≤ (h ‖z*_ξ‖ + h ‖z*_ζ‖) * ∑ k, ∑ i ∈ C k, γ i * d i (rep k)`. -/
theorem srOptimalityGap_le_sum_dist [Fintype ι] [Fintype κ] [SeminormedAddCommGroup E]
    {Z : Set E} {f : E → ℝ} {G : ι → E → ℝ} {γ : ι → ℝ} (hγ : IsProbWeights γ)
    {C : κ → Finset ι} (hC : IsScenarioPartition C) (rep : κ → ι)
    {h : ℝ → ℝ} {d : ι → ι → ℝ}
    (hLip : ∀ z ∈ Z, ∀ i j : ι, |scenarioObj f G i z - scenarioObj f G j z| ≤ h ‖z‖ * d i j)
    {zStarZeta zStarXi : E} (hzZeta : zStarZeta ∈ Z) (hzXi : zStarXi ∈ Z)
    (hMinZeta : IsMinOn (reducedTwoStageObj f G γ C rep) Z zStarZeta) :
    srOptimalityGap f G γ zStarZeta zStarXi ≤
      (h ‖zStarXi‖ + h ‖zStarZeta‖) * ∑ k : κ, ∑ i ∈ C k, γ i * d i (rep k) := by
  calc
    srOptimalityGap f G γ zStarZeta zStarXi
        ≤ ∑ k : κ, ∑ i ∈ C k, γ i *
            (|scenarioObj f G i zStarZeta - scenarioObj f G (rep k) zStarZeta| +
              |scenarioObj f G i zStarXi - scenarioObj f G (rep k) zStarXi|) :=
          srOptimalityGap_le_sum_abs hγ hC rep hzXi hMinZeta
    _ ≤ ∑ k : κ, ∑ i ∈ C k, γ i *
          (h ‖zStarZeta‖ * d i (rep k) + h ‖zStarXi‖ * d i (rep k)) := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (hγ.nonneg i)
          exact add_le_add (hLip zStarZeta hzZeta i (rep k)) (hLip zStarXi hzXi i (rep k))
    _ = (h ‖zStarXi‖ + h ‖zStarZeta‖) * ∑ k : κ, ∑ i ∈ C k, γ i * d i (rep k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring

/-- Uniform bounded-domain optimality gap bound: if `Z` is norm-bounded by `M`, `h` is monotone,
and `d` is nonnegative, then `OG ≤ 2 * h M * ∑ k, ∑ i ∈ C k, γ i * d i (rep k)`. -/
theorem srOptimalityGap_le_two_mul_bound [Fintype ι] [Fintype κ] [SeminormedAddCommGroup E]
    {Z : Set E} {f : E → ℝ} {G : ι → E → ℝ} {γ : ι → ℝ} (hγ : IsProbWeights γ)
    {C : κ → Finset ι} (hC : IsScenarioPartition C) (rep : κ → ι)
    {h : ℝ → ℝ} {d : ι → ι → ℝ} {M : ℝ}
    (hMono : Monotone h) (hBddZ : ∀ z ∈ Z, ‖z‖ ≤ M) (hdNonneg : ∀ i j : ι, 0 ≤ d i j)
    (hLip : ∀ z ∈ Z, ∀ i j : ι, |scenarioObj f G i z - scenarioObj f G j z| ≤ h ‖z‖ * d i j)
    {zStarZeta zStarXi : E} (hzZeta : zStarZeta ∈ Z) (hzXi : zStarXi ∈ Z)
    (hMinZeta : IsMinOn (reducedTwoStageObj f G γ C rep) Z zStarZeta) :
    srOptimalityGap f G γ zStarZeta zStarXi ≤
      2 * h M * ∑ k : κ, ∑ i ∈ C k, γ i * d i (rep k) := by
  have hSumNonneg : 0 ≤ ∑ k : κ, ∑ i ∈ C k, γ i * d i (rep k) :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hγ.nonneg i) (hdNonneg i (rep k))
  have hCoeff : h ‖zStarXi‖ + h ‖zStarZeta‖ ≤ 2 * h M := by
    have h1 := hMono (hBddZ zStarXi hzXi)
    have h2 := hMono (hBddZ zStarZeta hzZeta)
    linarith
  calc
    srOptimalityGap f G γ zStarZeta zStarXi
        ≤ (h ‖zStarXi‖ + h ‖zStarZeta‖) * ∑ k : κ, ∑ i ∈ C k, γ i * d i (rep k) :=
          srOptimalityGap_le_sum_dist hγ hC rep hLip hzZeta hzXi hMinZeta
    _ ≤ 2 * h M * ∑ k : κ, ∑ i ∈ C k, γ i * d i (rep k) :=
          mul_le_mul_of_nonneg_right hCoeff hSumNonneg

end OptimalityGapBounds

end Papers.arxiv_2404_07810
