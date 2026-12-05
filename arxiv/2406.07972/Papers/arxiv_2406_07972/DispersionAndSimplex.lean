module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Q. Erickson, "Expected value and a
   Cayley-Menger type formula for the generalized earth mover's distance", arXiv:2406.07972,
   https://arxiv.org/abs/2406.07972v1, DOI: https://doi.org/10.2140/astat.2025.16.55. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.MongeCoupling.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Standard Simplex, Cumulative Distributions, and $L^1$ Dispersion

Formalization under standard Lean axioms of the preliminary simplex, cumulative-distribution,
order-statistic, Lee-weight, and $L^1$-dispersion foundations from William Q. Erickson,
*Expected value and a Cayley--Menger type formula for the generalized earth mover's distance*,
*Algebraic Statistics* **16** (2025), 55--75 (`main.tex`,
`arXiv:2406.07972v1`).

We represent the standard $n$-simplex directly as a subset `ProbabilityTheory.probSimplex n` of
`EuclideanSpace ℝ (Fin (n + 1))`, matching the carrier of `TauCeti.Probability.dirichletMeasure`,
and provide bridges to both `PMF (Fin (n + 1))` and `Convexity.StdSimplex ℝ (Fin (n + 1))`. We
then develop cumulative distributions, order-statistic differences (`TauCeti.orderStatistic`), the
median sign function $\epsilon$, the Lee weight $\mathrm{wt}_{\mathrm{L}}$, and the paired
order-statistic, median-sign, Lee-weight, discrete exceedance-count, and discrete Monge cost-array
properties of `Real.l1Dispersion`.

## Main declarations

* `ProbabilityTheory.probSimplex`: the standard $n$-simplex in `EuclideanSpace ℝ (Fin (n + 1))`,
  with bridges `ProbabilityTheory.pmfOfProbSimplex`, `ProbabilityTheory.euclideanOfPMF`, and
  `ProbabilityTheory.euclideanOfStdSimplex`.
* `ProbabilityTheory.cumulDist`, `ProbabilityTheory.cumulDistExt`: cumulative distribution vectors
  and their $(n + 2)$-coordinate boundary extensions, plus injectivity
  `ProbabilityTheory.eq_of_mem_probSimplex_of_cumulDist_eq`.
* `ProbabilityTheory.orderStatDiff`, `ProbabilityTheory.orderStatDiffZero`,
  `ProbabilityTheory.cumulSlice`, `ProbabilityTheory.cumulOrderStat`,
  `ProbabilityTheory.cumulOrderStatDiff`: successive order-statistic differences and $d$-tuple
  cumulative slices.
* `ProbabilityTheory.medianSign`, `ProbabilityTheory.leeWeight`: the median sign $\epsilon$ and
  Lee weight $\mathrm{wt}_{\mathrm{L}}$, together with difference and summation identities.
* `ProbabilityTheory.l1Dispersion_eq_sum_orderStatistic_sub`: paired order-statistic formula for
  `Real.l1Dispersion`.
* `ProbabilityTheory.l1Dispersion_eq_sum_medianSign_mul`,
  `ProbabilityTheory.l1Dispersion_eq_sum_leeWeight_mul_orderStatDiff`,
  `ProbabilityTheory.l1Dispersion_fin_eq_sum_leeWeight_card_gt`: equivalent representations of
  `Real.l1Dispersion` via median signs, Lee weights of order-statistic gaps, and exceedance counts.
* `ProbabilityTheory.gridCostArray`, `ProbabilityTheory.isSubmodular_gridCostArray`,
  `ProbabilityTheory.l1Dispersion_int_update_add_one_sub`: discrete $L^1$ cost array on
  `Fin d → Fin (n + 1)`, its Monge (submodularity) property, and the integer unit-increment
  formula.

## Source correspondence

* `\label{X notation}` — `ProbabilityTheory.probSimplex`, `ProbabilityTheory.cumulDist`,
  `ProbabilityTheory.cumulDistExt`, `ProbabilityTheory.orderStatDiff`,
  `ProbabilityTheory.orderStatDiffZero`, `ProbabilityTheory.cumulSlice`,
  `ProbabilityTheory.cumulOrderStat`, `ProbabilityTheory.cumulOrderStatDiff`.
* `\label{C integral}` — `ProbabilityTheory.sum_abs_sub_median_fin_eq_l1Dispersion`,
  `ProbabilityTheory.isLeast_fin_l1Dispersion`, `ProbabilityTheory.l1Dispersion_fin_eq_sInf`,
  `ProbabilityTheory.l1Dispersion_fin_add_one`, `ProbabilityTheory.gridCostArray`.
* `\label{C actual}` — `Real.l1Dispersion`, `Real.isLeast_range_l1Dispersion`,
  `Real.l1Dispersion_eq_sum_orderStatistic`.
* `\label{old C formula}` — `ProbabilityTheory.l1Dispersion_eq_sum_orderStatistic_sub`.
* `\label{epsilon}` — `ProbabilityTheory.medianSign`,
  `ProbabilityTheory.sum_medianSign_eq_zero`.
* `\label{wt}` — `ProbabilityTheory.leeWeight`.
* `\label{wt and epsilon}` — `ProbabilityTheory.medianSign_eq_leeWeight_sub`,
  `ProbabilityTheory.leeWeight_eq_neg_sum_medianSign`.
* `\label{prop:C}`, `\label{C via j}` —
  `ProbabilityTheory.l1Dispersion_eq_sum_medianSign_mul`,
  `ProbabilityTheory.l1Dispersion_eq_sum_leeWeight_mul_orderStatDiff`,
  `ProbabilityTheory.l1Dispersion_fin_eq_sum_leeWeight_card_gt`.
* `\label{Monge}`, `\label{prop:C is Monge}` — `Real.isSubmodular_l1Dispersion`,
  `ProbabilityTheory.isSubmodular_gridCostArray`.
* `\label{LHS RHS}` — `ProbabilityTheory.maxOrderStatEqIndex`,
  `ProbabilityTheory.l1Dispersion_int_update_add_one_sub`,
  `ProbabilityTheory.l1Dispersion_int_update_add_one_sub_of_isGreatest`,
  `ProbabilityTheory.l1Dispersion_int_update_add_one_sub_ge`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Standard $n$-simplex and bridges to `PMF` and `Convexity.StdSimplex` -/

/-- The standard $n$-simplex in `EuclideanSpace ℝ (Fin (n + 1))`, consisting of vectors with
nonnegative coordinates summing to $1$. -/
def probSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1}

/-- Definitional expansion of `probSimplex`. -/
theorem probSimplex_def (n : ℕ) :
    probSimplex n = {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1} := by rfl

@[simp, grind =]
theorem mem_probSimplex_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ probSimplex n ↔ (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1 := by rfl

/-- Every coordinate of a point in `probSimplex n` is nonnegative. -/
theorem nonneg_of_mem_probSimplex {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ probSimplex n) (j : Fin (n + 1)) : 0 ≤ x j :=
  hx.1 j

/-- The coordinates of a point in `probSimplex n` sum to $1$. -/
theorem sum_eq_one_of_mem_probSimplex {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ probSimplex n) : ∑ j, x j = 1 :=
  hx.2

/-- Every coordinate of a point in `probSimplex n` is at most $1$. -/
theorem le_one_of_mem_probSimplex {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ probSimplex n) (j : Fin (n + 1)) : x j ≤ 1 :=
  hx.2 ▸ Finset.single_le_sum (fun k _ ↦ hx.1 k) (Finset.mem_univ j)

/-- Standard basis vectors `EuclideanSpace.single j 1` lie in `probSimplex n`. -/
theorem single_one_mem_probSimplex (n : ℕ) (j : Fin (n + 1)) :
    EuclideanSpace.single j (1 : ℝ) ∈ probSimplex n := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [EuclideanSpace.single, PiLp.single_apply]
    split_ifs <;> norm_num
  · simp [EuclideanSpace.single, PiLp.single_apply]

/-- The standard $n$-simplex `probSimplex n` is nonempty. -/
theorem probSimplex_nonempty (n : ℕ) : (probSimplex n).Nonempty :=
  ⟨EuclideanSpace.single 0 1, single_one_mem_probSimplex n 0⟩

/-- The standard $n$-simplex `probSimplex n` is a closed subset of
`EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem isClosed_probSimplex (n : ℕ) : IsClosed (probSimplex n) := by
  have h_eq : probSimplex n =
      (⋂ j : Fin (n + 1), {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ x j}) ∩
        {x : EuclideanSpace ℝ (Fin (n + 1)) | ∑ j, x j = 1} := by
    ext x
    simp
  rw [h_eq]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun j ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ j)
  · exact isClosed_eq (continuous_finsetSum _ fun j _ ↦ PiLp.continuous_apply 2 _ j)
      continuous_const

/-- The standard $n$-simplex `probSimplex n` is a Borel measurable set. -/
theorem measurableSet_probSimplex (n : ℕ) : MeasurableSet (probSimplex n) :=
  (isClosed_probSimplex n).measurableSet

/-- Probability mass function on `Fin (n + 1)` associated to a point `x ∈ probSimplex n`. -/
def pmfOfProbSimplex {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ probSimplex n) :
    PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (x j)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hx.1 j), hx.2, ENNReal.ofReal_one]

/-- Evaluation of `pmfOfProbSimplex` in `ℝ≥0∞`. -/
theorem pmfOfProbSimplex_apply {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ probSimplex n) (j : Fin (n + 1)) :
    pmfOfProbSimplex hx j = ENNReal.ofReal (x j) := by rfl

@[simp, grind =]
theorem pmfOfProbSimplex_toReal_apply {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ probSimplex n) (j : Fin (n + 1)) :
    (pmfOfProbSimplex hx j).toReal = x j :=
  ENNReal.toReal_ofReal (hx.1 j)

/-- Point of `EuclideanSpace ℝ (Fin (n + 1))` associated to a probability mass function on
`Fin (n + 1)`. -/
def euclideanOfPMF {n : ℕ} (μ : PMF (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm fun j ↦ (μ j).toReal

/-- Definitional expansion of `euclideanOfPMF`. -/
theorem euclideanOfPMF_def {n : ℕ} (μ : PMF (Fin (n + 1))) :
    euclideanOfPMF μ = (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm fun j ↦ (μ j).toReal := by
  rfl

@[simp, grind =]
theorem euclideanOfPMF_apply {n : ℕ} (μ : PMF (Fin (n + 1))) (j : Fin (n + 1)) :
    euclideanOfPMF μ j = (μ j).toReal := by rfl

/-- The Euclidean vector of probabilities of any `PMF (Fin (n + 1))` lies in `probSimplex n`. -/
theorem euclideanOfPMF_mem_probSimplex {n : ℕ} (μ : PMF (Fin (n + 1))) :
    euclideanOfPMF μ ∈ probSimplex n := by
  refine ⟨fun j ↦ ENNReal.toReal_nonneg, ?_⟩
  simp_rw [euclideanOfPMF_apply]
  rw [← ENNReal.toReal_sum (fun j _ ↦ μ.apply_ne_top j),
    (hasSum_fintype μ).unique μ.hasSum_coe_one, ENNReal.toReal_one]

@[simp]
theorem euclideanOfPMF_pmfOfProbSimplex {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ probSimplex n) :
    euclideanOfPMF (pmfOfProbSimplex hx) = x := by
  ext j
  simp

@[simp]
theorem pmfOfProbSimplex_euclideanOfPMF {n : ℕ} (μ : PMF (Fin (n + 1))) :
    pmfOfProbSimplex (euclideanOfPMF_mem_probSimplex μ) = μ := by
  ext j
  rw [pmfOfProbSimplex_apply, euclideanOfPMF_apply, ENNReal.ofReal_toReal (μ.apply_ne_top j)]

/-- Embedding of `Convexity.StdSimplex ℝ (Fin (n + 1))` into `EuclideanSpace ℝ (Fin (n + 1))`
via weight coordinates. -/
def euclideanOfStdSimplex {n : ℕ} (p : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm p.weights

/-- Definitional expansion of `euclideanOfStdSimplex`. -/
theorem euclideanOfStdSimplex_def {n : ℕ} (p : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    euclideanOfStdSimplex p = (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm p.weights := by rfl

@[simp, grind =]
theorem euclideanOfStdSimplex_apply {n : ℕ} (p : Convexity.StdSimplex ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) :
    euclideanOfStdSimplex p j = p.weights j := by rfl

/-- Every point in the image of `euclideanOfStdSimplex` belongs to `probSimplex n`. -/
theorem euclideanOfStdSimplex_mem_probSimplex {n : ℕ}
    (p : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    euclideanOfStdSimplex p ∈ probSimplex n :=
  ⟨fun j ↦ p.weights_nonneg j, by simp⟩

/-- The range of `euclideanOfStdSimplex` is `probSimplex n`. -/
@[simp]
theorem range_euclideanOfStdSimplex {n : ℕ} :
    Set.range (euclideanOfStdSimplex (n := n)) = probSimplex n := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact euclideanOfStdSimplex_mem_probSimplex p
  · intro hx
    have hmem : (EuclideanSpace.equiv (Fin (n + 1)) ℝ) x ∈
        Set.range (fun p : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦
          (p.weights : Fin (n + 1) → ℝ)) := by
      rw [Convexity.StdSimplex.range_toFun_comp_weights]
      refine ⟨?_, hx.2⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact hx.1
    rcases hmem with ⟨p, hp⟩
    refine ⟨p, ?_⟩
    ext j
    exact congrFun hp j

/-- Membership in `probSimplex n` is equivalent to coordinate membership in the weight range of
`Convexity.StdSimplex ℝ (Fin (n + 1))`. -/
theorem mem_probSimplex_iff_mem_range_weights {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ probSimplex n ↔
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ) x ∈
        Set.range (fun p : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦
          (p.weights : Fin (n + 1) → ℝ)) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights, mem_probSimplex_iff]
  simp [Set.mem_iInter]

/-! ### Cumulative distributions and order-statistic slices -/

/-- The cumulative distribution vector `X = (X_1, …, X_n)` of `x : EuclideanSpace ℝ (Fin (n + 1))`,
indexed by `j : Fin n` with `cumulDist x j = ∑ k ≤ j.castSucc, x k` (suppressing the final sum
`X_{n+1}`). -/
def cumulDist {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) : ℝ :=
  ∑ k ∈ Finset.Iic j.castSucc, x k

/-- Definitional expansion of `cumulDist`. -/
theorem cumulDist_def {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) :
    cumulDist x j = ∑ k ∈ Finset.Iic j.castSucc, x k := by rfl

/-- Extended cumulative distribution on `Fin (n + 2)`, satisfying `cumulDistExt x 0 = 0`,
`cumulDistExt x j.castSucc.succ = cumulDist x j`, and
`cumulDistExt x (Fin.last (n + 1)) = ∑ k, x k`. -/
def cumulDistExt {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 2)) : ℝ :=
  ∑ k : Fin (n + 1) with k.1 < j.1, x k

/-- Definitional expansion of `cumulDistExt`. -/
theorem cumulDistExt_def {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin (n + 2)) :
    cumulDistExt x j = ∑ k : Fin (n + 1) with k.1 < j.1, x k := by rfl

@[simp, grind =]
theorem cumulDistExt_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    cumulDistExt x 0 = 0 := by
  simp [cumulDistExt]

/-- At the last index `Fin.last (n + 1)`, `cumulDistExt` equals the total coordinate sum. -/
@[simp]
theorem cumulDistExt_last {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    cumulDistExt x (Fin.last (n + 1)) = ∑ k, x k := by
  rw [cumulDistExt_def]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, iff_true]
  exact k.2

/-- For `x ∈ probSimplex n`, the terminal extended cumulative coordinate equals $1$. -/
theorem cumulDistExt_last_of_mem_probSimplex {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ probSimplex n) :
    cumulDistExt x (Fin.last (n + 1)) = 1 := by
  rw [cumulDistExt_last, hx.2]

/-- Successive differences of `cumulDistExt` recover the coordinates of `x`. -/
@[simp, grind =]
theorem cumulDistExt_succ_sub_castSucc {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) :
    cumulDistExt x j.succ - cumulDistExt x j.castSucc = x j := by
  rw [cumulDistExt_def, cumulDistExt_def]
  have hfilter : ({k : Fin (n + 1) | k.1 < j.succ.1} : Finset (Fin (n + 1))) =
      insert j ({k : Fin (n + 1) | k.1 < j.castSucc.1} : Finset (Fin (n + 1))) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc,
      Finset.mem_insert, Fin.ext_iff]
    omega
  have hj : j ∉ ({k : Fin (n + 1) | k.1 < j.castSucc.1} : Finset (Fin (n + 1))) := by
    simp
  rw [hfilter, Finset.sum_insert hj]
  ring

/-- On interior indices `j : Fin n`, `cumulDistExt x j.castSucc.succ` agrees with
`cumulDist x j`. -/
theorem cumulDistExt_castSucc_succ {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) :
    cumulDistExt x j.castSucc.succ = cumulDist x j := by
  rw [cumulDistExt_def, cumulDist_def]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc,
    Finset.mem_Iic, Fin.le_def]
  omega

/-- For `x ∈ probSimplex n`, `cumulDist x` is monotone on `Fin n`. -/
theorem monotone_cumulDist_of_mem_probSimplex {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ probSimplex n) : Monotone (cumulDist x) := by
  intro i j hij
  rw [cumulDist_def, cumulDist_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ hx.1 k)
  intro k hk
  simp only [Finset.mem_Iic] at hk ⊢
  exact hk.trans (Fin.castSucc_le_castSucc_iff.mpr hij)

/-- For `x ∈ probSimplex n`, `cumulDistExt x` is monotone on `Fin (n + 2)`. -/
theorem monotone_cumulDistExt_of_mem_probSimplex {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ probSimplex n) : Monotone (cumulDistExt x) := by
  intro i j hij
  rw [cumulDistExt_def, cumulDistExt_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ hx.1 k)
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact lt_of_lt_of_le hk hij

/-- For `x ∈ probSimplex n`, every cumulative coordinate `cumulDist x j` lies in `[0, 1]`. -/
theorem cumulDist_mem_Icc_of_mem_probSimplex {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ probSimplex n) (j : Fin n) :
    cumulDist x j ∈ Set.Icc 0 1 := by
  rw [Set.mem_Icc, cumulDist_def]
  exact ⟨Finset.sum_nonneg fun k _ ↦ hx.1 k,
    hx.2 ▸ Finset.sum_le_univ_sum_of_nonneg hx.1⟩

/-- For `x ∈ probSimplex n`, every extended cumulative coordinate `cumulDistExt x j` lies in
`[0, 1]`. -/
theorem cumulDistExt_mem_Icc_of_mem_probSimplex {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ probSimplex n) (j : Fin (n + 2)) :
    cumulDistExt x j ∈ Set.Icc 0 1 := by
  rw [Set.mem_Icc, cumulDistExt_def]
  exact ⟨Finset.sum_nonneg fun k _ ↦ hx.1 k,
    hx.2 ▸ Finset.sum_le_univ_sum_of_nonneg hx.1⟩

/-- Each cumulative coordinate `x ↦ cumulDist x j` is continuous. -/
@[fun_prop]
theorem continuous_cumulDist {n : ℕ} (j : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ cumulDist x j) :=
  continuous_finsetSum _ fun k _ ↦ PiLp.continuous_apply 2 _ k

/-- Each cumulative coordinate `x ↦ cumulDist x j` is measurable. -/
@[fun_prop]
theorem measurable_cumulDist {n : ℕ} (j : Fin n) :
    Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ cumulDist x j) :=
  (continuous_cumulDist j).measurable

/-- Two points in `probSimplex n` with identical cumulative distributions `(X_1, …, X_n)` are
equal. -/
theorem eq_of_mem_probSimplex_of_cumulDist_eq {n : ℕ} {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ probSimplex n) (hy : y ∈ probSimplex n)
    (h : ∀ j : Fin n, cumulDist x j = cumulDist y j) :
    x = y := by
  have hext : ∀ j : Fin (n + 2), cumulDistExt x j = cumulDistExt y j := by
    refine Fin.cases ?_ (fun k ↦ ?_)
    · simp
    · refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · change cumulDistExt x (Fin.last (n + 1)) = cumulDistExt y (Fin.last (n + 1))
        rw [cumulDistExt_last_of_mem_probSimplex hx, cumulDistExt_last_of_mem_probSimplex hy]
      · rw [cumulDistExt_castSucc_succ, cumulDistExt_castSucc_succ, h i]
  ext k
  rw [← cumulDistExt_succ_sub_castSucc x k, ← cumulDistExt_succ_sub_castSucc y k,
    hext k.succ, hext k.castSucc]

private lemma monotone_orderStatistic {α : Type*} [LinearOrder α] {d : ℕ} (y : Fin d → α) :
    Monotone fun k ↦ TauCeti.orderStatistic k y := by
  intro i j hij
  dsimp only
  rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort y hij

/-- Successive difference `Δ y_{(i)} = y_{(i+1)} - y_{(i)}` between adjacent order statistics of
`y : Fin d → ℝ`, indexed by `i : Fin (d - 1)`. -/
def orderStatDiff {d : ℕ} (y : Fin d → ℝ) (i : Fin (d - 1)) : ℝ :=
  TauCeti.orderStatistic ⟨i.1 + 1, by omega⟩ y - TauCeti.orderStatistic ⟨i.1, by omega⟩ y

/-- Definitional expansion of `orderStatDiff`. -/
theorem orderStatDiff_def {d : ℕ} (y : Fin d → ℝ) (i : Fin (d - 1)) :
    orderStatDiff y i =
      TauCeti.orderStatistic ⟨i.1 + 1, by omega⟩ y -
        TauCeti.orderStatistic ⟨i.1, by omega⟩ y := by rfl

/-- Initial order-statistic difference `Δ y_{(0)} = y_{(1)}` (the minimum entry of a nonempty
tuple `y : Fin d → ℝ`). -/
def orderStatDiffZero {d : ℕ} [NeZero d] (y : Fin d → ℝ) : ℝ :=
  TauCeti.orderStatistic 0 y

/-- Definitional expansion of `orderStatDiffZero`. -/
theorem orderStatDiffZero_def {d : ℕ} [NeZero d] (y : Fin d → ℝ) :
    orderStatDiffZero y = TauCeti.orderStatistic 0 y := by rfl

/-- Every successive order-statistic difference `orderStatDiff y i` is nonnegative. -/
theorem orderStatDiff_nonneg {d : ℕ} (y : Fin d → ℝ) (i : Fin (d - 1)) :
    0 ≤ orderStatDiff y i := by
  rw [orderStatDiff_def, sub_nonneg]
  exact monotone_orderStatistic y (Fin.mk_le_mk.mpr (Nat.le_succ i.1))

/-- Telescoping identity expressing `y_{(s)} - y_{(r)}` for `r ≤ s` as the sum of intermediate
successive order-statistic differences. -/
theorem orderStatistic_sub_eq_sum_orderStatDiff {d : ℕ} (y : Fin d → ℝ) {r s : Fin d}
    (hrs : r ≤ s) :
    TauCeti.orderStatistic s y - TauCeti.orderStatistic r y =
      ∑ i : Fin (d - 1) with r.1 ≤ i.1 ∧ i.1 < s.1, orderStatDiff y i := by
  let f : ℕ → ℝ := fun k ↦ if hk : k < d then TauCeti.orderStatistic ⟨k, hk⟩ y else 0
  have htel : ∑ k ∈ Finset.Ico r.1 s.1, (f (k + 1) - f k) = f s.1 - f r.1 :=
    Finset.sum_Ico_sub f hrs
  have hfs : f s.1 = TauCeti.orderStatistic s y := by simp [f, s.2]
  have hfr : f r.1 = TauCeti.orderStatistic r y := by simp [f, r.2]
  rw [← hfs, ← hfr, ← htel]
  refine Finset.sum_bij (fun k hk ↦ ⟨k, by rw [Finset.mem_Ico] at hk; omega⟩) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Ico] at hk
    simp [hk.1, hk.2]
  · intro k₁ _ k₂ _ h
    exact Fin.mk.inj h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨i.1, Finset.mem_Ico.mpr hi, rfl⟩
  · intro k hk
    rw [Finset.mem_Ico] at hk
    have hk1 : k + 1 < d := by omega
    have hk0 : k < d := by omega
    simp only [f, hk1, hk0, ↓reduceDIte, orderStatDiff_def]

/-- The $j$-th cumulative slice `X^•_j = (X^1_j, …, X^d_j)` of a $d$-tuple of vectors in
`EuclideanSpace ℝ (Fin (n + 1))`. -/
def cumulSlice {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) : Fin d → ℝ :=
  fun i ↦ cumulDist (x i) j

/-- Definitional expansion of `cumulSlice`. -/
theorem cumulSlice_def {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) :
    cumulSlice x j = fun i ↦ cumulDist (x i) j := by rfl

@[simp, grind =]
theorem cumulSlice_apply {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin n) (i : Fin d) :
    cumulSlice x j i = cumulDist (x i) j := by rfl

/-- Continuity of the $j$-th cumulative slice map `x ↦ cumulSlice x j`. -/
@[fun_prop]
theorem continuous_cumulSlice {n d : ℕ} (j : Fin n) :
    Continuous (fun x : Fin d → EuclideanSpace ℝ (Fin (n + 1)) ↦ cumulSlice x j) :=
  continuous_pi fun i ↦ (continuous_cumulDist j).comp (continuous_apply i)

/-- Measurability of the $j$-th cumulative slice map `x ↦ cumulSlice x j`. -/
@[fun_prop]
theorem measurable_cumulSlice {n d : ℕ} (j : Fin n) :
    Measurable (fun x : Fin d → EuclideanSpace ℝ (Fin (n + 1)) ↦ cumulSlice x j) :=
  (continuous_cumulSlice j).measurable

/-- The $i$-th order statistic `X^{(i)}_j` of the $j$-th cumulative slice `X^•_j`. -/
def cumulOrderStat {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin n) (i : Fin d) : ℝ :=
  TauCeti.orderStatistic i (cumulSlice x j)

/-- Definitional expansion of `cumulOrderStat`. -/
theorem cumulOrderStat_def {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin n) (i : Fin d) :
    cumulOrderStat x j i = TauCeti.orderStatistic i (cumulSlice x j) := by rfl

/-- The cumulative order statistics `i ↦ cumulOrderStat x j i` are monotone in `i : Fin d`. -/
theorem monotone_cumulOrderStat {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin n) :
    Monotone (cumulOrderStat x j) :=
  monotone_orderStatistic (cumulSlice x j)

/-- When every `x i` lies in `probSimplex n`, each cumulative order statistic `cumulOrderStat x j i`
lies in `[0, 1]`. -/
theorem cumulOrderStat_mem_Icc_of_mem_probSimplex {n d : ℕ}
    {x : Fin d → EuclideanSpace ℝ (Fin (n + 1))} (hx : ∀ i, x i ∈ probSimplex n)
    (j : Fin n) (i : Fin d) :
    cumulOrderStat x j i ∈ Set.Icc 0 1 := by
  rw [cumulOrderStat_def, TauCeti.orderStatistic_def, cumulSlice_apply]
  exact cumulDist_mem_Icc_of_mem_probSimplex (hx _) j

/-- Measurability of the cumulative order statistic `x ↦ cumulOrderStat x j i`. -/
@[fun_prop]
theorem measurable_cumulOrderStat {n d : ℕ} (j : Fin n) (i : Fin d) :
    Measurable (fun x : Fin d → EuclideanSpace ℝ (Fin (n + 1)) ↦ cumulOrderStat x j i) :=
  (TauCeti.measurable_orderStatistic i).comp (measurable_cumulSlice j)

/-- Successive difference `Δ X^{(i)}_j = X^{(i+1)}_j - X^{(i)}_j` of the $j$-th cumulative slice
order statistics. -/
def cumulOrderStatDiff {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin n) (i : Fin (d - 1)) : ℝ :=
  orderStatDiff (cumulSlice x j) i

/-- Definitional expansion of `cumulOrderStatDiff`. -/
theorem cumulOrderStatDiff_def {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin n) (i : Fin (d - 1)) :
    cumulOrderStatDiff x j i = orderStatDiff (cumulSlice x j) i := by rfl

/-- Expression of `cumulOrderStatDiff` as the difference of adjacent `cumulOrderStat` values. -/
theorem cumulOrderStatDiff_eq_sub {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin n) (i : Fin (d - 1)) :
    cumulOrderStatDiff x j i =
      cumulOrderStat x j ⟨i.1 + 1, by omega⟩ - cumulOrderStat x j ⟨i.1, by omega⟩ := by rfl

/-- Every cumulative order-statistic gap `cumulOrderStatDiff x j i` is nonnegative. -/
theorem cumulOrderStatDiff_nonneg {n d : ℕ} (x : Fin d → EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin n) (i : Fin (d - 1)) :
    0 ≤ cumulOrderStatDiff x j i :=
  orderStatDiff_nonneg (cumulSlice x j) i

/-- Telescoping identity expressing `X^{(s)}_j - X^{(r)}_j` for `r ≤ s` as the sum of intermediate
`cumulOrderStatDiff` terms. -/
theorem cumulOrderStat_sub_eq_sum_cumulOrderStatDiff {n d : ℕ}
    (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) {r s : Fin d} (hrs : r ≤ s) :
    cumulOrderStat x j s - cumulOrderStat x j r =
      ∑ i : Fin (d - 1) with r.1 ≤ i.1 ∧ i.1 < s.1, cumulOrderStatDiff x j i :=
  orderStatistic_sub_eq_sum_orderStatDiff (cumulSlice x j) hrs

/-! ### Pairing helper on `Fin d` and median sign / Lee weight -/

private lemma sum_fin_pair_rev {M : Type*} [AddCommMonoid M] {d : ℕ} (f : Fin d → M) :
    ∑ k : Fin d, f k =
      (∑ i : Fin (d / 2), (f ⟨i.1, by omega⟩ + f ⟨d - 1 - i.1, by omega⟩)) +
        if h : d % 2 = 1 then f ⟨d / 2, by omega⟩ else 0 := by
  let s₁ : Finset (Fin d) := Finset.univ.filter fun k : Fin d ↦ k.1 < d / 2
  let s₂ : Finset (Fin d) := Finset.univ.filter fun k : Fin d ↦ d - d / 2 ≤ k.1
  have hdisj : Disjoint s₁ s₂ :=
    Finset.disjoint_filter.mpr fun k _ hk₁ hk₂ ↦ by omega
  have hs₁ : ∑ k ∈ s₁, f k = ∑ i : Fin (d / 2), f ⟨i.1, by omega⟩ := by
    symm
    refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i _
      simp [s₁, i.2]
    · intro i₁ _ i₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro k hk
      simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨⟨k.1, hk⟩, Finset.mem_univ _, rfl⟩
  have hs₂ : ∑ k ∈ s₂, f k = ∑ i : Fin (d / 2), f ⟨d - 1 - i.1, by omega⟩ := by
    symm
    refine Finset.sum_bij (fun i _ ↦ ⟨d - 1 - i.1, by omega⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i _
      simp only [s₂, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro i₁ _ i₂ _ h
      have hval : d - 1 - i₁.1 = d - 1 - i₂.1 := Fin.mk.inj h
      exact Fin.ext (by omega)
    · intro k hk
      simp only [s₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨⟨d - 1 - k.1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp
      omega
  rw [Finset.sum_add_distrib, ← hs₁, ← hs₂, ← Finset.sum_union hdisj]
  split_ifs with hodd
  · let mid : Fin d := ⟨d / 2, by omega⟩
    have hmid_not : mid ∉ s₁ ∪ s₂ := by
      simp only [s₁, s₂, mid, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have huniv : (Finset.univ : Finset (Fin d)) = insert mid (s₁ ∪ s₂) := by
      ext k
      simp only [s₁, s₂, mid, Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
        Finset.mem_filter, true_and, Fin.ext_iff, true_iff]
      omega
    rw [huniv, Finset.sum_insert hmid_not, add_comm]
  · rw [add_zero]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext k
    simp only [s₁, s₂, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega

/-- The median sign function $\epsilon : \mathrm{Fin}\,d \to \mathbb{Z}$, equal to $-1$ below the
median index, $0$ at the exact middle index (when $d$ is odd), and $+1$ above it. -/
def medianSign (d : ℕ) (i : Fin d) : ℤ :=
  if 2 * i.1 + 1 < d then -1 else if 2 * i.1 + 1 = d then 0 else 1

/-- Definitional expansion of `medianSign`. -/
theorem medianSign_def (d : ℕ) (i : Fin d) :
    medianSign d i = if 2 * i.1 + 1 < d then -1 else if 2 * i.1 + 1 = d then 0 else 1 := by rfl

/-- The median sign `medianSign d` is monotone on `Fin d`. -/
theorem monotone_medianSign (d : ℕ) : Monotone (medianSign d) := by
  intro i j hij
  have hij' : i.1 ≤ j.1 := hij
  rw [medianSign_def, medianSign_def]
  split_ifs <;> omega

/-- Reversing the index negates `medianSign`. -/
theorem medianSign_rev {d : ℕ} (i : Fin d) :
    medianSign d (Fin.rev i) = -medianSign d i := by
  rw [medianSign_def, medianSign_def, Fin.val_rev]
  split_ifs <;> omega

/-- The sum of `medianSign d` over `Fin d` vanishes. -/
@[simp]
theorem sum_medianSign_eq_zero (d : ℕ) :
    ∑ i : Fin d, medianSign d i = 0 := by
  rw [sum_fin_pair_rev]
  have hpair : ∑ i : Fin (d / 2),
      (medianSign d ⟨i.1, by omega⟩ + medianSign d ⟨d - 1 - i.1, by omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hrev : (⟨d - 1 - i.1, by omega⟩ : Fin d) = Fin.rev ⟨i.1, by omega⟩ := by
      ext
      simp only [Fin.val_rev]
      omega
    rw [hrev, medianSign_rev, add_neg_cancel]
  rw [hpair, zero_add]
  split_ifs with hodd
  · simp only [medianSign_def]
    split_ifs <;> omega
  · rfl

/-- The Lee weight $\mathrm{wt}_{\mathrm{L}}(k) = \min(k, d - k)$. -/
def leeWeight (d k : ℕ) : ℕ :=
  min k (d - k)

/-- Definitional expansion of `leeWeight`. -/
theorem leeWeight_def (d k : ℕ) : leeWeight d k = min k (d - k) := by rfl

@[simp, grind =]
theorem leeWeight_zero (d : ℕ) : leeWeight d 0 = 0 := by
  simp [leeWeight]

@[simp, grind =]
theorem leeWeight_self (d : ℕ) : leeWeight d d = 0 := by
  simp [leeWeight]

/-- Symmetry of Lee weight under `k ↦ d - k` for `k ≤ d`. -/
theorem leeWeight_sub_self {d k : ℕ} (hk : k ≤ d) :
    leeWeight d (d - k) = leeWeight d k := by
  rw [leeWeight_def, leeWeight_def, Nat.sub_sub_self hk, min_comm]

/-- The Lee weight is bounded above by `d / 2`. -/
theorem leeWeight_le_half (d k : ℕ) : leeWeight d k ≤ d / 2 := by
  rw [leeWeight_def]
  omega

/-- For `k ≤ d`, the Lee weight `leeWeight d k` is positive if and only if `1 ≤ k ≤ d - 1`. -/
theorem leeWeight_pos_iff {d k : ℕ} (hk : k ≤ d) :
    0 < leeWeight d k ↔ 1 ≤ k ∧ k ≤ d - 1 := by
  rw [leeWeight_def, lt_min_iff, Nat.one_le_iff_ne_zero, ← pos_iff_ne_zero, Nat.sub_pos_iff_lt]
  exact and_congr_right fun hk0 ↦ Nat.lt_iff_le_pred (hk0.trans_le hk)

@[simp, grind =]
theorem leeWeight_lt_iff {d k m : ℕ} :
    leeWeight d k < m ↔ k < m ∨ d - k < m := by
  rw [leeWeight_def]
  exact min_lt_iff

@[simp, grind =]
theorem le_leeWeight_iff {d k m : ℕ} :
    m ≤ leeWeight d k ↔ m ≤ k ∧ m ≤ d - k := by
  rw [leeWeight_def]
  exact le_min_iff

/-- Product identity `wt(k) * (d - wt(k)) = k * (d - k)` for `k ≤ d`. -/
theorem leeWeight_mul_sub {d k : ℕ} (hk : k ≤ d) :
    leeWeight d k * (d - leeWeight d k) = k * (d - k) := by
  rw [leeWeight_def]
  rcases le_total k (d - k) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Nat.sub_sub_self hk, mul_comm]

/-- The median sign is the backward difference of the Lee weight:
`medianSign d i = leeWeight d i.1 - leeWeight d (i.1 + 1)`. -/
theorem medianSign_eq_leeWeight_sub {d : ℕ} (i : Fin d) :
    medianSign d i = (leeWeight d i.1 : ℤ) - (leeWeight d (i.1 + 1) : ℤ) := by
  rw [medianSign_def, leeWeight_def, leeWeight_def]
  split_ifs <;> omega

/-- For `k ≤ d`, the Lee weight equals minus the partial sum of `medianSign d` over `i.1 < k`. -/
theorem leeWeight_eq_neg_sum_medianSign {d k : ℕ} (hk : k ≤ d) :
    (leeWeight d k : ℤ) = -∑ i : Fin d with i.1 < k, medianSign d i := by
  have hsum : ∑ i : Fin d with i.1 < k, medianSign d i =
      ∑ j ∈ Finset.range k, ((leeWeight d j : ℤ) - (leeWeight d (j + 1) : ℤ)) := by
    symm
    refine Finset.sum_bij (fun j hj ↦ ⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hk⟩)
      ?_ ?_ ?_ ?_
    · intro j hj
      simp [Finset.mem_range.mp hj]
    · intro j₁ _ j₂ _ h
      exact congrArg Fin.val h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨i.1, Finset.mem_range.mpr hi, rfl⟩
    · intro j hj
      exact (medianSign_eq_leeWeight_sub ⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hk⟩).symm
  rw [hsum, ← Finset.sum_neg_distrib]
  have htel : ∑ j ∈ Finset.range k, (-((leeWeight d j : ℤ) - (leeWeight d (j + 1) : ℤ))) =
      ∑ j ∈ Finset.range k, ((leeWeight d (j + 1) : ℤ) - (leeWeight d j : ℤ)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htel, Finset.sum_range_sub (fun j ↦ (leeWeight d j : ℤ)), leeWeight_zero]
  ring

/-- For `k ≤ d`, the tail sum of `medianSign d` over `k ≤ i.1` equals `leeWeight d k`. -/
theorem sum_medianSign_ge_eq_leeWeight {d k : ℕ} (hk : k ≤ d) :
    ∑ i : Fin d with k ≤ i.1, medianSign d i = (leeWeight d k : ℤ) := by
  have hpart : (∑ i : Fin d with i.1 < k, medianSign d i) +
      (∑ i : Fin d with k ≤ i.1, medianSign d i) = ∑ i : Fin d, medianSign d i := by
    have hnot : ({i : Fin d | k ≤ i.1} : Finset (Fin d)) =
        ({i : Fin d | ¬ i.1 < k} : Finset (Fin d)) := by
      ext i
      simp
    rw [hnot, Finset.sum_filter_add_sum_filter_not]
  rw [sum_medianSign_eq_zero] at hpart
  rw [leeWeight_eq_neg_sum_medianSign hk]
  omega

/-! ### $L^1$ dispersion representations and regularity on `Fin d` -/

private lemma sum_abs_sub_median_eq_sum_orderStatistic_sub {d : ℕ} (hd : 0 < d) (y : Fin d → ℝ) :
    (∑ i : Fin d, |y i - TauCeti.orderStatistic ⟨(d - 1) / 2, by omega⟩ y|) =
      ∑ i : Fin (d / 2),
        (TauCeti.orderStatistic ⟨d - 1 - i.1, by omega⟩ y -
          TauCeti.orderStatistic ⟨i.1, by omega⟩ y) := by
  let a₀ : ℝ := TauCeti.orderStatistic ⟨(d - 1) / 2, by omega⟩ y
  have hsort : ∑ k : Fin d, |y k - a₀| =
      ∑ k : Fin d, |TauCeti.orderStatistic k y - a₀| := by
    symm
    simpa [TauCeti.orderStatistic_def] using
      Equiv.sum_comp (Tuple.sort y) (fun k ↦ |y k - a₀|)
  change (∑ k : Fin d, |y k - a₀|) = _
  rw [hsort, sum_fin_pair_rev]
  have hmid : (if h : d % 2 = 1 then
      |TauCeti.orderStatistic ⟨d / 2, by omega⟩ y - a₀| else 0) = 0 := by
    split_ifs with hodd
    · have hm : (⟨d / 2, by omega⟩ : Fin d) = ⟨(d - 1) / 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simp [hm, a₀]
    · rfl
  rw [hmid, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h₁ : TauCeti.orderStatistic ⟨i.1, by omega⟩ y ≤ a₀ :=
    monotone_orderStatistic y (Fin.mk_le_mk.mpr (by omega))
  have h₂ : a₀ ≤ TauCeti.orderStatistic ⟨d - 1 - i.1, by omega⟩ y :=
    monotone_orderStatistic y (Fin.mk_le_mk.mpr (by omega))
  rw [abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h₂)]
  ring

/-- Paired order-statistic formula for $L^1$ dispersion:
`Real.l1Dispersion y = ∑ i : Fin (d / 2), (y_{(d - 1 - i)} - y_{(i)})`. -/
theorem l1Dispersion_eq_sum_orderStatistic_sub {d : ℕ} (y : Fin d → ℝ) :
    Real.l1Dispersion y =
      ∑ i : Fin (d / 2),
        (TauCeti.orderStatistic ⟨d - 1 - i.1, by omega⟩ y -
          TauCeti.orderStatistic ⟨i.1, by omega⟩ y) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Real.l1Dispersion_empty]
    simp
  · rw [Real.l1Dispersion_eq_sum_orderStatistic hd y]
    exact sum_abs_sub_median_eq_sum_orderStatistic_sub hd y

@[simp]
theorem l1Dispersion_one_dim (y : Fin 1 → ℝ) : Real.l1Dispersion y = 0 := by
  rw [l1Dispersion_eq_sum_orderStatistic_sub]
  simp

private lemma l1Dispersion_sub_le {d : ℕ} (y z : Fin d → ℝ) :
    Real.l1Dispersion y - Real.l1Dispersion z ≤ ∑ i : Fin d, |y i - z i| := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Real.l1Dispersion_empty, Real.l1Dispersion_empty]
    simp
  · let a : ℝ := TauCeti.orderStatistic ⟨(d - 1) / 2, by omega⟩ z
    have ha : (∑ i : Fin d, |z i - a|) = Real.l1Dispersion z :=
      (Real.l1Dispersion_eq_sum_orderStatistic hd z).symm
    have hle : Real.l1Dispersion y ≤ ∑ i : Fin d, (|y i - z i| + |z i - a|) :=
      (Real.l1Dispersion_le_sum_abs_sub y a).trans
        (Finset.sum_le_sum fun i _ ↦ abs_sub_le (y i) (z i) a)
    rw [Finset.sum_add_distrib, ha] at hle
    linarith

/-- `Real.l1Dispersion` is Lipschitz with constant `d` on `Fin d → ℝ` (under the sup metric). -/
theorem lipschitzWith_l1Dispersion {d : ℕ} :
    LipschitzWith (d : ℝ≥0) (Real.l1Dispersion (ι := Fin d)) := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  rw [Real.dist_eq, NNReal.coe_natCast]
  have habs : |Real.l1Dispersion y - Real.l1Dispersion z| ≤ ∑ i : Fin d, |y i - z i| := by
    rw [abs_sub_le_iff]
    refine ⟨l1Dispersion_sub_le y z, ?_⟩
    refine (l1Dispersion_sub_le z y).trans_eq (Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _)
  refine habs.trans ?_
  calc
    ∑ i : Fin d, |y i - z i| = ∑ i : Fin d, dist (y i) (z i) := by
      simp_rw [Real.dist_eq]
    _ ≤ ∑ _i : Fin d, dist y z := Finset.sum_le_sum fun i _ ↦ dist_le_pi_dist y z i
    _ = (d : ℝ) * dist y z := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Continuity of `Real.l1Dispersion` on `Fin d → ℝ`. -/
@[fun_prop]
theorem continuous_l1Dispersion {d : ℕ} : Continuous (Real.l1Dispersion (ι := Fin d)) :=
  lipschitzWith_l1Dispersion.continuous

/-- Measurability of `Real.l1Dispersion` on `Fin d → ℝ`. -/
@[fun_prop]
theorem measurable_l1Dispersion {d : ℕ} : Measurable (Real.l1Dispersion (ι := Fin d)) :=
  continuous_l1Dispersion.measurable

/-- For `0 < d` and `y : Fin d → Fin (n + 1)`, the real $L^1$ dispersion of `y` is attained at the
discrete median `TauCeti.orderStatistic ⟨(d - 1) / 2, _⟩ y : Fin (n + 1)`. -/
theorem sum_abs_sub_median_fin_eq_l1Dispersion {n d : ℕ} (hd : 0 < d)
    (y : Fin d → Fin (n + 1)) :
    (∑ i : Fin d,
        |(y i : ℝ) - ((TauCeti.orderStatistic ⟨(d - 1) / 2, by omega⟩ y : Fin (n + 1)) : ℝ)|) =
      Real.l1Dispersion (fun i ↦ (y i : ℝ)) := by
  have hmono : Monotone (fun k : Fin (n + 1) ↦ (k : ℝ)) :=
    fun _ _ hab ↦ Nat.cast_le.mpr hab
  have hmed := TauCeti.orderStatistic_comp_of_monotone (fun k : Fin (n + 1) ↦ (k : ℝ)) hmono
    ⟨(d - 1) / 2, by omega⟩ y
  rw [← hmed]
  exact (Real.l1Dispersion_eq_sum_orderStatistic hd (fun i ↦ (y i : ℝ))).symm

/-- For `y : Fin d → Fin (n + 1)`, `Real.l1Dispersion (fun i ↦ (y i : ℝ))` is the least value of
`∑ i, |y i - a|` as `a` ranges over `Fin (n + 1)`. -/
theorem isLeast_fin_l1Dispersion {n d : ℕ} (y : Fin d → Fin (n + 1)) :
    IsLeast ((fun a : Fin (n + 1) ↦ ∑ i : Fin d, |(y i : ℝ) - (a : ℝ)|) '' Set.univ)
      (Real.l1Dispersion (fun i ↦ (y i : ℝ))) := by
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨0, Set.mem_univ 0, by rw [Real.l1Dispersion_empty]; simp⟩
    · exact ⟨TauCeti.orderStatistic ⟨(d - 1) / 2, by omega⟩ y, Set.mem_univ _,
        sum_abs_sub_median_fin_eq_l1Dispersion hd y⟩
  · rintro _ ⟨a, -, rfl⟩
    exact Real.l1Dispersion_le_sum_abs_sub (fun i ↦ (y i : ℝ)) (a : ℝ)

/-- Restriction identity: on `Fin d → Fin (n + 1)`, minimizing over `a ∈ ℝ` agrees with
minimizing over `a : Fin (n + 1)`. -/
theorem l1Dispersion_fin_eq_sInf {n d : ℕ} (y : Fin d → Fin (n + 1)) :
    Real.l1Dispersion (fun i ↦ (y i : ℝ)) =
      sInf ((fun a : Fin (n + 1) ↦ ∑ i : Fin d, |(y i : ℝ) - (a : ℝ)|) '' Set.univ) :=
  (isLeast_fin_l1Dispersion y).csInf_eq.symm

/-- Shift-by-one invariance equating $0$-indexed `{0, …, n}` coordinates with $1$-indexed
`{1, …, n + 1}` coordinates under `Real.l1Dispersion`. -/
theorem l1Dispersion_fin_add_one {n d : ℕ} (y : Fin d → Fin (n + 1)) :
    Real.l1Dispersion (fun i ↦ (y i : ℝ) + 1) = Real.l1Dispersion (fun i ↦ (y i : ℝ)) :=
  Real.l1Dispersion_add_const (fun i ↦ (y i : ℝ)) 1

/-- Representation of $L^1$ dispersion as a median-sign weighted sum of order statistics:
`Real.l1Dispersion y = ∑ i : Fin d, medianSign d i * y_{(i)}`. -/
theorem l1Dispersion_eq_sum_medianSign_mul {d : ℕ} (y : Fin d → ℝ) :
    Real.l1Dispersion y = ∑ i : Fin d, (medianSign d i : ℝ) * TauCeti.orderStatistic i y := by
  rw [l1Dispersion_eq_sum_orderStatistic_sub,
    sum_fin_pair_rev (fun i : Fin d ↦ (medianSign d i : ℝ) * TauCeti.orderStatistic i y)]
  have hmid : (if h : d % 2 = 1 then
      (medianSign d ⟨d / 2, by omega⟩ : ℝ) * TauCeti.orderStatistic ⟨d / 2, by omega⟩ y
      else 0) = 0 := by
    split_ifs with hodd
    · have hzero : medianSign d ⟨d / 2, by omega⟩ = 0 := by
        simp only [medianSign_def]
        split_ifs <;> omega
      simp [hzero]
    · rfl
  rw [hmid, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hneg : medianSign d ⟨i.1, by omega⟩ = -1 := by
    simp only [medianSign_def]
    split_ifs <;> omega
  have hpos : medianSign d ⟨d - 1 - i.1, by omega⟩ = 1 := by
    simp only [medianSign_def]
    split_ifs <;> omega
  rw [hneg, hpos]
  ring

/-- Representation of $L^1$ dispersion as a Lee-weight weighted sum of successive order-statistic
differences:
`Real.l1Dispersion y = ∑ i : Fin (d - 1), leeWeight d (i.1 + 1) * orderStatDiff y i`. -/
theorem l1Dispersion_eq_sum_leeWeight_mul_orderStatDiff {d : ℕ} (y : Fin d → ℝ) :
    Real.l1Dispersion y =
      ∑ i : Fin (d - 1), (leeWeight d (i.1 + 1) : ℝ) * orderStatDiff y i := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Real.l1Dispersion_empty]
    simp
  · rw [l1Dispersion_eq_sum_medianSign_mul]
    let z0 : Fin d := ⟨0, hd⟩
    have hexpand : ∀ k : Fin d, TauCeti.orderStatistic k y =
        TauCeti.orderStatistic z0 y +
          ∑ i : Fin (d - 1) with i.1 < k.1, orderStatDiff y i := by
      intro k
      have hk := orderStatistic_sub_eq_sum_orderStatDiff y (r := z0) (s := k)
        (Fin.mk_le_mk.mpr (Nat.zero_le _))
      have hfilt : ({i : Fin (d - 1) | z0.1 ≤ i.1 ∧ i.1 < k.1} : Finset (Fin (d - 1))) =
          ({i : Fin (d - 1) | i.1 < k.1} : Finset (Fin (d - 1))) := by
        ext i
        simp [z0]
      rw [hfilt] at hk
      linarith
    have hsum_eq :
        ∑ i : Fin d, (medianSign d i : ℝ) * TauCeti.orderStatistic i y =
          (∑ i : Fin d, (medianSign d i : ℝ)) * TauCeti.orderStatistic z0 y +
            ∑ k : Fin d, (medianSign d k : ℝ) *
              (∑ i : Fin (d - 1) with i.1 < k.1, orderStatDiff y i) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hexpand k, mul_add]
    rw [hsum_eq]
    have hconst : (∑ i : Fin d, (medianSign d i : ℝ)) * TauCeti.orderStatistic z0 y = 0 := by
      rw [← Int.cast_sum, sum_medianSign_eq_zero, Int.cast_zero, zero_mul]
    rw [hconst, zero_add]
    have hswap :
        ∑ k : Fin d, (medianSign d k : ℝ) *
            (∑ i : Fin (d - 1) with i.1 < k.1, orderStatDiff y i) =
          ∑ i : Fin (d - 1),
            (∑ k : Fin d with i.1 + 1 ≤ k.1, (medianSign d k : ℝ)) * orderStatDiff y i := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hswap]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.1 + 1 ≤ d := by omega
    rw [← Int.cast_sum, sum_medianSign_ge_eq_leeWeight hi, Int.cast_natCast]

/-- Discrete exceedance-count formula for $L^1$ dispersion on `Fin d → Fin (n + 1)`:
`Real.l1Dispersion y = ∑ j : Fin n, leeWeight d #{i | j.castSucc < y i}`. -/
theorem l1Dispersion_fin_eq_sum_leeWeight_card_gt {n d : ℕ} (y : Fin d → Fin (n + 1)) :
    Real.l1Dispersion (fun i ↦ (y i : ℝ)) =
      ∑ j : Fin n, (leeWeight d #{i : Fin d | j.castSucc < y i} : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Real.l1Dispersion_empty]
    simp
  · rw [l1Dispersion_eq_sum_leeWeight_mul_orderStatDiff]
    have hmono : Monotone (fun k : Fin (n + 1) ↦ (k : ℝ)) :=
      fun _ _ hab ↦ Nat.cast_le.mpr hab
    have hdiff : ∀ i : Fin (d - 1),
        orderStatDiff (fun m ↦ (y m : ℝ)) i =
          (#{j : Fin n |
            TauCeti.orderStatistic ⟨i.1, by omega⟩ y ≤ j.castSucc ∧
              j.castSucc < TauCeti.orderStatistic ⟨i.1 + 1, by omega⟩ y} : ℝ) := by
      intro i
      rw [orderStatDiff_def]
      have h₁ := TauCeti.orderStatistic_comp_of_monotone (fun k : Fin (n + 1) ↦ (k : ℝ)) hmono
        ⟨i.1 + 1, by omega⟩ y
      have h₀ := TauCeti.orderStatistic_comp_of_monotone (fun k : Fin (n + 1) ↦ (k : ℝ)) hmono
        ⟨i.1, by omega⟩ y
      change TauCeti.orderStatistic ⟨i.1 + 1, by omega⟩ ((fun k : Fin (n + 1) ↦ (k : ℝ)) ∘ y) -
          TauCeti.orderStatistic ⟨i.1, by omega⟩ ((fun k : Fin (n + 1) ↦ (k : ℝ)) ∘ y) = _
      rw [h₁, h₀]
      let a := TauCeti.orderStatistic ⟨i.1, by omega⟩ y
      let b := TauCeti.orderStatistic ⟨i.1 + 1, by omega⟩ y
      have hab : a ≤ b := monotone_orderStatistic y (Fin.mk_le_mk.mpr (Nat.le_succ _))
      have hcard : #{j : Fin n | a ≤ j.castSucc ∧ j.castSucc < b} = b.1 - a.1 := by
        rw [← Nat.card_Ico a.1 b.1]
        refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def,
            Fin.val_castSucc] at hj
          exact Finset.mem_Ico.mpr hj
        · intro j₁ _ j₂ _ h
          exact Fin.ext h
        · intro m hm
          rw [Finset.mem_Ico] at hm
          have hmn : m < n := by omega
          refine ⟨⟨m, hmn⟩, ?_, rfl⟩
          simp [Fin.le_def, Fin.lt_def, hm.1, hm.2]
      rw [hcard, Nat.cast_sub hab]
    simp_rw [hdiff, ← Finset.sum_boole, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let k := #{m : Fin d | y m ≤ j.castSucc}
    have hkd : k ≤ d := by
      simpa using Finset.card_le_univ ({m : Fin d | y m ≤ j.castSucc} : Finset (Fin d))
    have hgt : #{m : Fin d | j.castSucc < y m} = d - k := by
      have hpart : #{m : Fin d | y m ≤ j.castSucc} + #{m : Fin d | j.castSucc < y m} = d := by
        have hnot : ({m : Fin d | j.castSucc < y m} : Finset (Fin d)) =
            ({m : Fin d | ¬ y m ≤ j.castSucc} : Finset (Fin d)) := by
          ext m
          simp
        rw [hnot, Finset.card_filter_add_card_filter_not, Finset.card_fin]
      omega
    rw [hgt, leeWeight_sub_self hkd]
    have dinner : ∀ i : Fin (d - 1),
        (TauCeti.orderStatistic ⟨i.1, by omega⟩ y ≤ j.castSucc ∧
          j.castSucc < TauCeti.orderStatistic ⟨i.1 + 1, by omega⟩ y) ↔ i.1 + 1 = k := by
      intro i
      have h₁ : TauCeti.orderStatistic ⟨i.1, by omega⟩ y ≤ j.castSucc ↔ i.1 < k :=
        TauCeti.orderStatistic_le_iff ⟨i.1, by omega⟩ y j.castSucc
      have h₂ : j.castSucc < TauCeti.orderStatistic ⟨i.1 + 1, by omega⟩ y ↔ ¬ (i.1 + 1 < k) := by
        rw [← not_le]
        exact not_congr (TauCeti.orderStatistic_le_iff ⟨i.1 + 1, by omega⟩ y j.castSucc)
      rw [h₁, h₂]
      omega
    simp_rw [dinner]
    by_cases hk0 : k = 0
    · simp [hk0]
    · by_cases hkeq : k = d
      · have hnone : ∀ i : Fin (d - 1), i.1 + 1 ≠ d := fun i ↦ by omega
        simp [hkeq, hnone]
      · let i₀ : Fin (d - 1) := ⟨k - 1, by omega⟩
        rw [Finset.sum_eq_single i₀]
        · have hi₀ : i₀.1 + 1 = k := by dsimp [i₀]; omega
          simp [hi₀]
        · intro i _ hne
          have hne' : i.1 + 1 ≠ k := fun h ↦ hne (Fin.ext (by dsimp [i₀]; omega))
          simp [hne']
        · intro habs
          exact absurd (Finset.mem_univ i₀) habs

/-! ### Submodularity (Monge property) and integer unit increments -/

/-- The discrete $L^1$ cost array on `Fin d → Fin (n + 1)`. -/
def gridCostArray (n d : ℕ) (y : Fin d → Fin (n + 1)) : ℝ :=
  Real.l1Dispersion (fun i ↦ (y i : ℝ))

/-- Definitional expansion of `gridCostArray`. -/
theorem gridCostArray_def (n d : ℕ) :
    gridCostArray n d = fun y ↦ Real.l1Dispersion (fun i ↦ (y i : ℝ)) := by rfl

@[simp, grind =]
theorem gridCostArray_apply (n d : ℕ) (y : Fin d → Fin (n + 1)) :
    gridCostArray n d y = Real.l1Dispersion (fun i ↦ (y i : ℝ)) := by rfl

/-- The discrete $L^1$ cost array `gridCostArray n d` satisfies the Monge (submodularity)
property `gridCostArray n d (y ⊔ z) + gridCostArray n d (y ⊓ z) ≤ gridCostArray n d y +
gridCostArray n d z`. -/
theorem isSubmodular_gridCostArray (n d : ℕ) :
    TauCeti.IsSubmodular (gridCostArray n d) := by
  have hmono : Monotone (fun k : Fin (n + 1) ↦ (k : ℝ)) :=
    fun _ _ hab ↦ Nat.cast_le.mpr hab
  let emb : LatticeHom (Fin d → Fin (n + 1)) (Fin d → ℝ) :=
    { toFun := fun y i ↦ (y i : ℝ)
      map_sup' := fun y z ↦ by
        ext i
        exact hmono.map_sup (y i) (z i)
      map_inf' := fun y z ↦ by
        ext i
        exact hmono.map_inf (y i) (z i) }
  exact Real.isSubmodular_l1Dispersion.comp_latticeHom emb

/-- The greatest index `k : Fin d` such that `TauCeti.orderStatistic k y = y i₀`. -/
def maxOrderStatEqIndex {α : Type*} [LinearOrder α] {d : ℕ} (y : Fin d → α) (i₀ : Fin d) :
    Fin d :=
  have hne : (Finset.univ.filter fun k : Fin d ↦ TauCeti.orderStatistic k y = y i₀).Nonempty :=
    ⟨(Tuple.sort y).symm i₀, by simp [TauCeti.orderStatistic_def]⟩
  (Finset.univ.filter fun k : Fin d ↦ TauCeti.orderStatistic k y = y i₀).max' hne

/-- Definitional expansion of `maxOrderStatEqIndex`. -/
theorem maxOrderStatEqIndex_def {α : Type*} [LinearOrder α] {d : ℕ}
    (y : Fin d → α) (i₀ : Fin d) :
    maxOrderStatEqIndex y i₀ =
      (Finset.univ.filter fun k : Fin d ↦ TauCeti.orderStatistic k y = y i₀).max'
        ⟨(Tuple.sort y).symm i₀, by simp [TauCeti.orderStatistic_def]⟩ := by rfl

/-- `maxOrderStatEqIndex y i₀` is the greatest element of
`{k : Fin d | TauCeti.orderStatistic k y = y i₀}`. -/
theorem isGreatest_maxOrderStatEqIndex {α : Type*} [LinearOrder α] {d : ℕ}
    (y : Fin d → α) (i₀ : Fin d) :
    IsGreatest {k : Fin d | TauCeti.orderStatistic k y = y i₀} (maxOrderStatEqIndex y i₀) := by
  classical
  let s := Finset.univ.filter fun k : Fin d ↦ TauCeti.orderStatistic k y = y i₀
  have hne : s.Nonempty := ⟨(Tuple.sort y).symm i₀, by simp [s, TauCeti.orderStatistic_def]⟩
  rw [maxOrderStatEqIndex_def]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · have hm := Finset.max'_mem s hne
    simpa [s] using hm
  · exact Finset.le_max' s k (by simpa [s] using hk)

/-- Counting formula for `maxOrderStatEqIndex y i₀`: its `ℕ`-value is
`#{i : Fin d | y i ≤ y i₀} - 1`. -/
theorem val_maxOrderStatEqIndex {α : Type*} [LinearOrder α] {d : ℕ}
    (y : Fin d → α) (i₀ : Fin d) :
    (maxOrderStatEqIndex y i₀).1 = #{i : Fin d | y i ≤ y i₀} - 1 := by
  classical
  have hd : 0 < d := i₀.pos
  let m := #{i : Fin d | y i ≤ y i₀}
  have hm_pos : 1 ≤ m :=
    Finset.one_le_card.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  have hm_le : m ≤ d := by
    simpa [m] using Finset.card_le_univ ({i : Fin d | y i ≤ y i₀} : Finset (Fin d))
  let k₀ : Fin d := ⟨m - 1, by omega⟩
  suffices hgreatest : IsGreatest {k : Fin d | TauCeti.orderStatistic k y = y i₀} k₀ by
    have huniq := (isGreatest_maxOrderStatEqIndex y i₀).unique hgreatest
    exact congrArg Fin.val huniq
  refine ⟨?_, fun k hk ↦ ?_⟩
  · refine le_antisymm ?_ ?_
    · rw [TauCeti.orderStatistic_le_iff]
      dsimp [k₀]
      omega
    · rw [← not_lt, TauCeti.orderStatistic_lt_iff]
      have hlt_le : #{i : Fin d | y i < y i₀} < m := by
        refine Finset.card_lt_card ⟨fun i hi ↦ ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi.le
        · intro hsub
          have hi₀ : i₀ ∈ ({i : Fin d | y i ≤ y i₀} : Finset (Fin d)) := by simp
          have hlt := hsub hi₀
          simp at hlt
      dsimp [k₀]
      omega
  · simp only [Set.mem_ofPred_eq] at hk
    have hle : TauCeti.orderStatistic k y ≤ y i₀ := hk.le
    rw [TauCeti.orderStatistic_le_iff] at hle
    exact Fin.mk_le_mk.mpr (by omega)

/-- Incrementing a coordinate `j₀ ≠ i₀` of an integer tuple can only decrease or preserve
`maxOrderStatEqIndex y i₀`. -/
theorem maxOrderStatEqIndex_update_add_one_le {d : ℕ} (y : Fin d → ℤ) {i₀ j₀ : Fin d}
    (hij : i₀ ≠ j₀) :
    maxOrderStatEqIndex (Function.update y j₀ (y j₀ + 1)) i₀ ≤ maxOrderStatEqIndex y i₀ := by
  rw [Fin.le_def, val_maxOrderStatEqIndex, val_maxOrderStatEqIndex,
    Function.update_of_ne hij]
  refine Nat.sub_le_sub_right (Finset.card_le_card fun k hk ↦ ?_) 1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  by_cases hkj : k = j₀
  · subst hkj
    simp only [Function.update_self] at hk
    omega
  · simpa [Function.update_of_ne hkj] using hk

private lemma orderStatistic_int_update_add_one {d : ℕ} (y : Fin d → ℤ) (i₀ k : Fin d) :
    TauCeti.orderStatistic k (Function.update y i₀ (y i₀ + 1)) =
      if k = maxOrderStatEqIndex y i₀ then y i₀ + 1 else TauCeti.orderStatistic k y := by
  let y' := Function.update y i₀ (y i₀ + 1)
  let k_max := maxOrderStatEqIndex y i₀
  have hm : #{i : Fin d | y i ≤ y i₀} = k_max.1 + 1 := by
    have hpos : 1 ≤ #{i : Fin d | y i ≤ y i₀} :=
      Finset.one_le_card.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    have hv := val_maxOrderStatEqIndex y i₀
    omega
  have hcard_ne : ∀ t : ℤ, t ≠ y i₀ → #{i : Fin d | y' i ≤ t} = #{i : Fin d | y i ≤ t} := by
    intro t ht
    refine congrArg Finset.card ?_
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, y']
    by_cases hi : i = i₀
    · subst hi
      simp only [Function.update_self]
      omega
    · simp [Function.update_of_ne hi]
  have hcard_eq : #{i : Fin d | y' i ≤ y i₀} = k_max.1 := by
    have hins : ({i : Fin d | y i ≤ y i₀} : Finset (Fin d)) =
        insert i₀ ({i : Fin d | y' i ≤ y i₀} : Finset (Fin d)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, y']
      by_cases hi : i = i₀
      · subst hi
        simp
      · simp [hi]
    have hnot : i₀ ∉ ({i : Fin d | y' i ≤ y i₀} : Finset (Fin d)) := by
      simp [y']
    have hcard := congrArg Finset.card hins
    rw [Finset.card_insert_of_notMem hnot, hm] at hcard
    omega
  change TauCeti.orderStatistic k y' = if k = k_max then y i₀ + 1 else TauCeti.orderStatistic k y
  split_ifs with hk
  · subst hk
    have hle : TauCeti.orderStatistic k_max y' ≤ y i₀ + 1 := by
      rw [TauCeti.orderStatistic_le_iff, hcard_ne (y i₀ + 1) (by omega)]
      have hsub : #{i : Fin d | y i ≤ y i₀} ≤ #{i : Fin d | y i ≤ y i₀ + 1} :=
        Finset.card_le_card fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          omega
      omega
    have hgt : ¬ TauCeti.orderStatistic k_max y' ≤ y i₀ := by
      rw [TauCeti.orderStatistic_le_iff, hcard_eq]
      exact lt_irrefl _
    omega
  · refine eq_of_forall_ge_iff fun t ↦ ?_
    rw [TauCeti.orderStatistic_le_iff, TauCeti.orderStatistic_le_iff]
    by_cases ht : t = y i₀
    · subst ht
      rw [hcard_eq, hm]
      have hne : k.1 ≠ k_max.1 := fun h ↦ hk (Fin.ext h)
      omega
    · rw [hcard_ne t ht]

/-- Integer unit-increment formula for $L^1$ dispersion: incrementing `y i₀` by $1$ changes
`Real.l1Dispersion` by `medianSign d (maxOrderStatEqIndex y i₀)`. -/
theorem l1Dispersion_int_update_add_one_sub {d : ℕ} (y : Fin d → ℤ) (i₀ : Fin d) :
    Real.l1Dispersion (fun i ↦ (Function.update y i₀ (y i₀ + 1) i : ℝ)) -
        Real.l1Dispersion (fun i ↦ (y i : ℝ)) =
      (medianSign d (maxOrderStatEqIndex y i₀) : ℝ) := by
  let k_max := maxOrderStatEqIndex y i₀
  have hmono : Monotone (Int.cast : ℤ → ℝ) := Int.cast_mono
  rw [l1Dispersion_eq_sum_medianSign_mul, l1Dispersion_eq_sum_medianSign_mul,
    ← Finset.sum_sub_distrib]
  have hcast₁ : ∀ k : Fin d,
      TauCeti.orderStatistic k (fun i ↦ (Function.update y i₀ (y i₀ + 1) i : ℝ)) =
        Int.cast (TauCeti.orderStatistic k (Function.update y i₀ (y i₀ + 1))) := fun k ↦
    TauCeti.orderStatistic_comp_of_monotone (Int.cast : ℤ → ℝ) hmono k
      (Function.update y i₀ (y i₀ + 1))
  have hcast₂ : ∀ k : Fin d, TauCeti.orderStatistic k (fun i ↦ (y i : ℝ)) =
      Int.cast (TauCeti.orderStatistic k y) := fun k ↦
    TauCeti.orderStatistic_comp_of_monotone (Int.cast : ℤ → ℝ) hmono k y
  have hterm : ∀ k : Fin d,
      (medianSign d k : ℝ) *
            TauCeti.orderStatistic k (fun i ↦ (Function.update y i₀ (y i₀ + 1) i : ℝ)) -
          (medianSign d k : ℝ) * TauCeti.orderStatistic k (fun i ↦ (y i : ℝ)) =
        (medianSign d k : ℝ) *
          (Int.cast (if k = k_max then y i₀ + 1 else TauCeti.orderStatistic k y) -
            Int.cast (TauCeti.orderStatistic k y)) := by
    intro k
    rw [← mul_sub, hcast₁ k, hcast₂ k, orderStatistic_int_update_add_one]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_eq_single k_max]
  · have heq : TauCeti.orderStatistic k_max y = y i₀ :=
      (isGreatest_maxOrderStatEqIndex y i₀).1
    simp [heq, k_max]
  · intro k _ hne
    simp [hne]
  · intro habs
    exact absurd (Finset.mem_univ k_max) habs

/-- Integer unit-increment formula stated for any `k_max` satisfying
`IsGreatest {k : Fin d | TauCeti.orderStatistic k y = y i₀} k_max`. -/
theorem l1Dispersion_int_update_add_one_sub_of_isGreatest {d : ℕ} (y : Fin d → ℤ)
    (i₀ k_max : Fin d)
    (hk : IsGreatest {k : Fin d | TauCeti.orderStatistic k y = y i₀} k_max) :
    Real.l1Dispersion (fun i ↦ (Function.update y i₀ (y i₀ + 1) i : ℝ)) -
        Real.l1Dispersion (fun i ↦ (y i : ℝ)) =
      (medianSign d k_max : ℝ) := by
  rw [hk.unique (isGreatest_maxOrderStatEqIndex y i₀)]
  exact l1Dispersion_int_update_add_one_sub y i₀

/-- Two-coordinate discrete Monge inequality for integer unit increments: incrementing `j₀ ≠ i₀`
weakly decreases the marginal cost of incrementing `i₀`. -/
theorem l1Dispersion_int_update_add_one_sub_ge {d : ℕ} (y : Fin d → ℤ) {i₀ j₀ : Fin d}
    (hij : i₀ ≠ j₀) :
    Real.l1Dispersion
          (fun k ↦ (Function.update (Function.update y j₀ (y j₀ + 1)) i₀ (y i₀ + 1) k : ℝ)) -
        Real.l1Dispersion (fun k ↦ (Function.update y j₀ (y j₀ + 1) k : ℝ)) ≤
      Real.l1Dispersion (fun k ↦ (Function.update y i₀ (y i₀ + 1) k : ℝ)) -
        Real.l1Dispersion (fun k ↦ (y k : ℝ)) := by
  let y_j := Function.update y j₀ (y j₀ + 1)
  have hy_j_i₀ : y_j i₀ = y i₀ := Function.update_of_ne hij _ _
  rw [show Function.update y_j i₀ (y i₀ + 1) = Function.update y_j i₀ (y_j i₀ + 1) by
      rw [hy_j_i₀],
    l1Dispersion_int_update_add_one_sub y_j i₀, l1Dispersion_int_update_add_one_sub y i₀]
  exact_mod_cast monotone_medianSign d (maxOrderStatEqIndex_update_add_one_le y hij)

end ProbabilityTheory

end
