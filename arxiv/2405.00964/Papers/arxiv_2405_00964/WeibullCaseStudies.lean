module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djemel Ziou, Issam Fakir, "Deriving Lehmer
   and H\"older means as maximum weighted likelihood estimates for the multivariate exponential
   family", arXiv:2405.00964, https://arxiv.org/abs/2405.00964. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.ExponentialFamily.Weibull
public import Papers.arxiv_2405_00964.CentralTendencies

import Mathlib.Tactic.FinCases

/-!
# Multivariate Weibull Case Studies: Lehmer and Hölder MWLEs

This module formalizes Section 4, Section 4.1, Section 4.2, and Section 5 of Djemel Ziou and
Issam Fakir, *"Deriving Lehmer and Hölder means as maximum weighted likelihood estimates for the
multivariate exponential family"* (`arXiv:2405.00964`, `MLE_HL_nd.tex`, lines 214–342).

## Main declarations

* Multivariate independent Weibull exponential family, moments, and minimality (Section 4):
  `weibullProdDensity`, `weibullProdMeasure`, `weibullExpFamily_identification`,
  `weibullLogPartition_naturalParam`, `exp_weibullLogPartition_naturalParam`,
  `weibull_real_moment`, `weibull_nonneg_moment`, `weibull_isMinimal`.
* Section 4.1 Lehmer MWLE (`k = 1`, coordinatewise weights `w i j * x i j ^ (β j - 1)`):
  `weibullCoordLehmerWeightedLogLik`, `weibullLehmerWeightedLogLik`, `weibullLehmerEstimator`,
  `weibull_unitShape_meanParam`, `isMaxOn_weibullCoordLehmerLogLik_iff`,
  `isMaxOn_weibullLehmerLogLik_iff`, `existsUnique_isMaxOn_weibullLehmerLogLik`,
  `weibullLehmerEstimator_mono`, `weibullLehmerEstimator_strictMono`,
  `weibullLehmerEstimator_tendsto_atTop`, `weibullLehmerEstimator_tendsto_atBot`,
  `weibullLehmerEstimator_coord_lt`, and `lehmerCentrality_not_coord_mono`.
* Section 4.2 Hölder MWLE (fixed shape `k`, shared weights `w`):
  `weibullHolderEstimator`, `weibull_shape_meanParam`, `isMaxOn_weibullHolderLogLik_iff`,
  `existsUnique_isMaxOn_weibullHolderLogLik`, `weibullHolderEstimator_mono_shape`,
  `weibullHolderEstimator_strictMono_shape`, `weibullHolderEstimator_tendsto_atTop`,
  `weibullHolderEstimator_tendsto_zero`, `weibullHolderEstimator_coord_lt`, and
  `weibullHolderEstimator_coord_lt_of_le`.
* Section 5 comparisons and `d = 3`, `n = 2` probability-simplex case study witness:
  `weibullHolder_vs_lehmer_range`, `weibullCaseStudy_fin_three_witness`.

## Source correspondence

* Section 4 (lines 214–252), Eq. `(12)`–`(14)`:
  `weibullProdDensity`, `weibullProdMeasure`, `weibullExpFamily_identification`,
  `weibull_real_moment`, `weibull_isMinimal`.
* Section 4.1 (lines 253–294), Eq. `(15)`–`(17)`:
  `weibullCoordLehmerWeightedLogLik`, `weibullLehmerWeightedLogLik`, `weibullLehmerEstimator`,
  `weibull_unitShape_meanParam`, `isMaxOn_weibullLehmerLogLik_iff`,
  `existsUnique_isMaxOn_weibullLehmerLogLik`, `weibullLehmerEstimator_mono`,
  `weibullLehmerEstimator_tendsto_atTop`, `weibullLehmerEstimator_tendsto_atBot`,
  `weibullLehmerEstimator_coord_lt`.
* Section 4.2 (lines 302–338), Eq. `(18)`–`(21)`: `weibullHolderEstimator`,
  `weibull_shape_meanParam`,
  `isMaxOn_weibullHolderLogLik_iff`, `existsUnique_isMaxOn_weibullHolderLogLik`,
  `weibullHolderEstimator_mono_shape`, `weibullHolderEstimator_strictMono_shape`,
  `weibullHolderEstimator_tendsto_atTop`, `weibullHolderEstimator_tendsto_zero`.
* Section 5 (lines 339–342) and election case study (lines 245–252):
  `weibullHolder_vs_lehmer_range`, `weibullCaseStudy_fin_three_witness`.

## Formalization Notes

* Line 220, Eq. `(12)`: prints `exp(-x_{i,j} / λ_j)` without the shape exponent `k_j` on
  `x_{i,j} / λ_j`; repaired in `weibullProdDensity_of_pos`.
* Lines 226 and 233, Eq. `(13)`: print inverted `exp(H(λ)) = ∏ k_j / ∏ λ_j^{k_j}` and
  positive natural parameters `η_j(λ) = λ_j^{-k_j}`; repaired in
  `weibullExpFamily_identification` and `exp_weibullLogPartition_naturalParam`.
* Lines 338 and 341: claim the Hölder estimator equals (and tends to) the harmonic mean at
  `k_i = 0`; the true value and `k_i → 0⁺` limit are the geometric mean `holderCentrality ... 0`
  (`weibullHolderEstimator_tendsto_zero`).
* Line 341: claims the Hölder mean increases at a slower rate than the Lehmer mean on `(0, ∞)`
  (disproved at `α = 6` on `![1, 2]`; the general relation is range/order containment in
  `weibullHolder_vs_lehmer_range`).
-/

public section

namespace Papers.arxiv_2405_00964

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### 1. Section 4: Multivariate Weibull Exponential Family, Moments, and Minimality -/

section WeibullExpFamily

/-- Multivariate independent Weibull density on `Fin d → ℝ` with coordinate shapes `k` and
scales `lam`. -/
noncomputable def weibullProdDensity {d : ℕ} (k lam x : Fin d → ℝ) : ℝ :=
  ProbabilityTheory.multivariateWeibullPDFReal k lam x

/-- Definitional bridge from `weibullProdDensity` to `multivariateWeibullPDFReal`. -/
theorem weibullProdDensity_def {d : ℕ} (k lam : Fin d → ℝ) :
    weibullProdDensity k lam = ProbabilityTheory.multivariateWeibullPDFReal k lam := by rfl

/-- Pointwise evaluation formula for `weibullProdDensity`. -/
@[simp, grind =]
theorem weibullProdDensity_apply {d : ℕ} (k lam x : Fin d → ℝ) :
    weibullProdDensity k lam x =
      ∏ j : Fin d, TauCeti.Probability.weibullPDFReal (k j) (lam j) (x j) := by
  rw [weibullProdDensity_def, ProbabilityTheory.multivariateWeibullPDFReal_apply]

/-- Corrected Eq. `(12)` on `(0, ∞)^d`: product of univariate Weibull densities with exponent
`-(x j / lam j) ^ k j` (repairing line 220's missing `k j` exponent). -/
theorem weibullProdDensity_of_pos {d : ℕ} {k lam x : Fin d → ℝ}
    (hk : ∀ j, 0 < k j) (hlam : ∀ j, 0 < lam j) (hx : ∀ j, 0 < x j) :
    weibullProdDensity k lam x =
      ∏ j : Fin d, (k j / lam j) * (x j / lam j) ^ (k j - 1) *
        Real.exp (-(x j / lam j) ^ k j) := by
  rw [weibullProdDensity_def]
  exact ProbabilityTheory.multivariateWeibullPDFReal_of_pos hk hlam hx

/-- Multivariate independent Weibull product measure on `Fin d → ℝ`. -/
noncomputable def weibullProdMeasure {d : ℕ} (k lam : Fin d → ℝ) : Measure (Fin d → ℝ) :=
  ProbabilityTheory.multivariateWeibullMeasure k lam

/-- Definitional bridge from `weibullProdMeasure` to `multivariateWeibullMeasure`. -/
theorem weibullProdMeasure_def {d : ℕ} (k lam : Fin d → ℝ) :
    weibullProdMeasure k lam = ProbabilityTheory.multivariateWeibullMeasure k lam := by rfl

/-- For strictly positive shapes and scales, `weibullProdMeasure k lam` is a probability
measure. -/
theorem isProbabilityMeasure_weibullProdMeasure {d : ℕ} {k lam : Fin d → ℝ}
    (hk : ∀ j, 0 < k j) (hlam : ∀ j, 0 < lam j) :
    IsProbabilityMeasure (weibullProdMeasure k lam) := by
  rw [weibullProdMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_multivariateWeibullMeasure hk hlam

/-- Corrected Eq. `(12)`–`(13)` exponential-family measure identification (repairing lines
220, 226, and 233): the canonical exponential family with carrier `weibullBaseA k`, sufficient
statistic `weibullSuffStat k`, and natural parameter `weibullNaturalParam k lam` equals
`weibullProdMeasure k lam`. -/
theorem weibullExpFamily_identification {d : ℕ} {k lam : Fin d → ℝ}
    (hk : ∀ j, 0 < k j) (hlam : ∀ j, 0 < lam j) :
    ProbabilityTheory.expFamilyMeasure volume (ProbabilityTheory.weibullBaseA k)
        (ProbabilityTheory.weibullSuffStat k) (ProbabilityTheory.weibullNaturalParam k lam) =
      weibullProdMeasure k lam := by
  rw [weibullProdMeasure_def]
  exact ProbabilityTheory.expFamilyMeasure_weibull_eq hk hlam

/-- Repaired log-partition value `H(η(λ)) = ∑ j, (k j * log (lam j) - log (k j))` at the
canonical natural parameter `weibullNaturalParam k lam`. -/
theorem weibullLogPartition_naturalParam {d : ℕ} (k : Fin d → ℝ) {lam : Fin d → ℝ}
    (hlam : ∀ j, 0 < lam j) :
    ProbabilityTheory.weibullLogPartition k (ProbabilityTheory.weibullNaturalParam k lam) =
      ∑ j : Fin d, (k j * Real.log (lam j) - Real.log (k j)) := by
  rw [ProbabilityTheory.weibullLogPartition_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ProbabilityTheory.weibullNaturalParam_apply, neg_neg, Real.log_rpow (hlam j)]
  ring

/-- Repaired Eq. `(13)` normalizing constant `exp(H(η(λ))) = ∏ j, lam j ^ k j / k j` (repairing
line 226's inverted ratio `∏ k j / ∏ lam j ^ k j`). -/
theorem exp_weibullLogPartition_naturalParam {d : ℕ} {k lam : Fin d → ℝ}
    (hk : ∀ j, 0 < k j) (hlam : ∀ j, 0 < lam j) :
    Real.exp (ProbabilityTheory.weibullLogPartition k
        (ProbabilityTheory.weibullNaturalParam k lam)) =
      ∏ j : Fin d, lam j ^ k j / k j := by
  rw [weibullLogPartition_naturalParam k hlam, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Real.exp_sub, mul_comm (k j), ← Real.rpow_def_of_pos (hlam j), Real.exp_log (hk j)]

/-- Eq. `(14)`: real-power coordinate moment
`∫ x, x j ^ t ∂weibullProdMeasure k lam = lam j ^ t * Real.Gamma (1 + t / k j)` for all
`-k j < t`. -/
theorem weibull_real_moment {d : ℕ} {k lam : Fin d → ℝ}
    (hk : ∀ m, 0 < k m) (hlam : ∀ m, 0 < lam m) {j : Fin d} {t : ℝ} (ht : -k j < t) :
    ∫ x : Fin d → ℝ, x j ^ t ∂weibullProdMeasure k lam =
      lam j ^ t * Real.Gamma (1 + t / k j) := by
  rw [weibullProdMeasure_def]
  exact ProbabilityTheory.integral_coord_rpow_multivariateWeibullMeasure hk hlam ht

/-- Nonnegative-order specialization of Eq. `(14)` for `0 ≤ t`. -/
theorem weibull_nonneg_moment {d : ℕ} {k lam : Fin d → ℝ}
    (hk : ∀ m, 0 < k m) (hlam : ∀ m, 0 < lam m) (j : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : Fin d → ℝ, x j ^ t ∂weibullProdMeasure k lam =
      lam j ^ t * Real.Gamma (1 + t / k j) :=
  weibull_real_moment hk hlam (lt_of_lt_of_le (neg_lt_zero.mpr (hk j)) ht)

/-- Minimality of the fixed-shape multivariate independent Weibull exponential family on the
negative orthant `weibullNegOrthant d` (Section 4, lines 243–244). -/
theorem weibull_isMinimal {d : ℕ} {k : Fin d → ℝ} (hk : ∀ j, 0 < k j) :
    ProbabilityTheory.IsMinimalExpFamily volume (ProbabilityTheory.weibullBaseA k)
      (ProbabilityTheory.weibullSuffStat k) (ProbabilityTheory.weibullNegOrthant d) :=
  ProbabilityTheory.isMinimalExpFamily_weibull hk

end WeibullExpFamily

/-! ### 2. Section 4.1: Lehmer Mean as MWLE for the Unit-Shape Exponential Family -/

section LehmerMWLE

/-- Coordinate `j` weighted exponential (`k = 1`) log-likelihood with Lehmer observation weights
`u i = w i j * x i j ^ (β j - 1)`. -/
noncomputable def weibullCoordLehmerWeightedLogLik {n d : ℕ} (w x : Fin n → Fin d → ℝ)
    (β : Fin d → ℝ) (j : Fin d) (lam_j : ℝ) : ℝ :=
  ProbabilityTheory.weibullWeightedLogLik (fun _ : Fin 1 ↦ 1)
    (fun i ↦ w i j * x i j ^ (β j - 1)) (fun i _ ↦ x i j) Finset.univ (fun _ ↦ lam_j)

/-- Definitional bridge for `weibullCoordLehmerWeightedLogLik` as a function of `lam_j`. -/
theorem weibullCoordLehmerWeightedLogLik_def {n d : ℕ} (w x : Fin n → Fin d → ℝ)
    (β : Fin d → ℝ) (j : Fin d) :
    weibullCoordLehmerWeightedLogLik w x β j = fun lam_j ↦
      ProbabilityTheory.weibullWeightedLogLik (fun _ : Fin 1 ↦ 1)
        (fun i ↦ w i j * x i j ^ (β j - 1)) (fun i _ ↦ x i j) Finset.univ (fun _ ↦ lam_j) := by
  rfl

/-- Pointwise evaluation formula for `weibullCoordLehmerWeightedLogLik`. -/
@[simp, grind =]
theorem weibullCoordLehmerWeightedLogLik_apply {n d : ℕ} (w x : Fin n → Fin d → ℝ)
    (β : Fin d → ℝ) (j : Fin d) (lam_j : ℝ) :
    weibullCoordLehmerWeightedLogLik w x β j lam_j =
      ProbabilityTheory.weibullWeightedLogLik (fun _ : Fin 1 ↦ 1)
        (fun i ↦ w i j * x i j ^ (β j - 1)) (fun i _ ↦ x i j) Finset.univ (fun _ ↦ lam_j) := by
  rfl

/-- Joint `d`-coordinate sum of coordinatewise exponential weighted log-likelihoods with Lehmer
weights `u_{i,j} = w_{i,j} * x_{i,j}^{β_j - 1}`. -/
noncomputable def weibullLehmerWeightedLogLik {n d : ℕ} (w x : Fin n → Fin d → ℝ)
    (β lam : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, weibullCoordLehmerWeightedLogLik w x β j (lam j)

/-- Definitional bridge for `weibullLehmerWeightedLogLik` as a function of `lam`. -/
theorem weibullLehmerWeightedLogLik_def {n d : ℕ} (w x : Fin n → Fin d → ℝ) (β : Fin d → ℝ) :
    weibullLehmerWeightedLogLik w x β =
      fun lam ↦ ∑ j : Fin d, weibullCoordLehmerWeightedLogLik w x β j (lam j) := by rfl

/-- Pointwise evaluation formula for `weibullLehmerWeightedLogLik`. -/
@[simp, grind =]
theorem weibullLehmerWeightedLogLik_apply {n d : ℕ} (w x : Fin n → Fin d → ℝ)
    (β lam : Fin d → ℝ) :
    weibullLehmerWeightedLogLik w x β lam =
      ∑ j : Fin d, weibullCoordLehmerWeightedLogLik w x β j (lam j) := by rfl

/-- Coordinatewise Lehmer weighted maximum likelihood scale estimator in the unit-shape (`k = 1`)
multivariate Weibull family. -/
noncomputable def weibullLehmerEstimator (n : ℕ) {d : ℕ} (w x : Fin n → Fin d → ℝ)
    (β : Fin d → ℝ) (j : Fin d) : ℝ :=
  lehmerCentrality n (fun i ↦ w i j) (fun i ↦ x i j) (β j)

/-- Definitional bridge for `weibullLehmerEstimator` as a vector function of `j`. -/
theorem weibullLehmerEstimator_def (n : ℕ) {d : ℕ} (w x : Fin n → Fin d → ℝ) (β : Fin d → ℝ) :
    weibullLehmerEstimator n w x β =
      fun j ↦ lehmerCentrality n (fun i ↦ w i j) (fun i ↦ x i j) (β j) := by rfl

/-- Pointwise evaluation formula for `weibullLehmerEstimator`. -/
@[simp, grind =]
theorem weibullLehmerEstimator_apply (n : ℕ) {d : ℕ} (w x : Fin n → Fin d → ℝ)
    (β : Fin d → ℝ) (j : Fin d) :
    weibullLehmerEstimator n w x β j =
      lehmerCentrality n (fun i ↦ w i j) (fun i ↦ x i j) (β j) := by rfl

/-- Explicit sum-ratio formula for `weibullLehmerEstimator` under unit weights `w = 1`
(Eq. `(17)` / lines 285–289). -/
theorem weibullLehmerEstimator_unitWeight (n : ℕ) {d : ℕ} (x : Fin n → Fin d → ℝ)
    (β : Fin d → ℝ) (j : Fin d) :
    weibullLehmerEstimator n (fun _ _ ↦ 1) x β j =
      (∑ i : Fin n, x i j ^ β j) / (∑ i : Fin n, x i j ^ (β j - 1)) := by
  simp [weibullLehmerEstimator_apply, lehmerCentrality_apply]

/-- Eq. `(15)`–`(16)`: in the unit-shape (`k = 1`) Weibull exponential family, the `j`-th
mean parameter at `weibullNaturalParam (fun _ ↦ 1) lam` equals `lam j`. -/
theorem weibull_unitShape_meanParam {d : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ j, 0 < lam j) (j : Fin d) :
    ProbabilityTheory.expFamilyMeanParam volume
        (ProbabilityTheory.weibullBaseA (fun _ : Fin d ↦ 1))
        (ProbabilityTheory.weibullSuffStat (fun _ : Fin d ↦ 1))
        (ProbabilityTheory.weibullNaturalParam (fun _ : Fin d ↦ 1) lam) j = lam j := by
  simpa using ProbabilityTheory.expFamilyMeanParam_weibull_naturalParam
    (k := fun _ : Fin d ↦ 1) (fun _ ↦ zero_lt_one) hlam j

private lemma lehmerWeight_nonneg {n d : ℕ} {w x : Fin n → Fin d → ℝ} {β : Fin d → ℝ}
    {j : Fin d} (hw : ∀ i, 0 ≤ w i j) (hx : ∀ i, 0 < x i j) (i : Fin n) :
    0 ≤ w i j * x i j ^ (β j - 1) :=
  mul_nonneg (hw i) (Real.rpow_nonneg (hx i).le _)

private lemma sum_lehmerWeight_pos {n d : ℕ} {w x : Fin n → Fin d → ℝ} {β : Fin d → ℝ}
    {j : Fin d} (hw : ∀ i, 0 ≤ w i j) (hW : 0 < ∑ i : Fin n, w i j) (hx : ∀ i, 0 < x i j) :
    0 < ∑ i : Fin n, w i j * x i j ^ (β j - 1) := by
  have hex : ∃ i₀ : Fin n, 0 < w i₀ j := by
    by_contra! hle
    have hsum : ∑ i : Fin n, w i j ≤ 0 := Finset.sum_nonpos fun i _ ↦ hle i
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have hpos : 0 < w i₀ j * x i₀ j ^ (β j - 1) :=
    mul_pos hi₀ (Real.rpow_pos_of_pos (hx i₀) _)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum
    (fun i _ ↦ lehmerWeight_nonneg hw hx i) (Finset.mem_univ i₀))

private lemma finOne_fun_eq (f : Fin 1 → ℝ) : f = fun _ ↦ f 0 := by
  ext m
  fin_cases m
  rfl

private lemma isMaxOn_sum_iff {d : ℕ} (F : Fin d → ℝ → ℝ) {lam : Fin d → ℝ}
    (hlam : ∀ j, 0 < lam j) :
    IsMaxOn (fun lam' : Fin d → ℝ ↦ ∑ j : Fin d, F j (lam' j)) {lam' | ∀ j, 0 < lam' j} lam ↔
      ∀ j : Fin d, IsMaxOn (F j) (Set.Ioi 0) (lam j) := by
  constructor
  · intro hmax j t ht
    have ht_mem : Function.update lam j t ∈ {lam' : Fin d → ℝ | ∀ m, 0 < lam' m} := by
      intro m
      by_cases hm : m = j
      · subst hm
        simpa using ht
      · simp [hm, hlam m]
    have hle : (∑ m : Fin d, F m (Function.update lam j t m)) ≤ ∑ m : Fin d, F m (lam m) :=
      hmax ht_mem
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ (fun m ↦ F m (lam m)) (Finset.mem_univ j)] at hle
    have hrest :
        ∑ m ∈ Finset.univ.erase j, F m (Function.update lam j t m) =
          ∑ m ∈ Finset.univ.erase j, F m (lam m) :=
      Finset.sum_congr rfl fun m hm ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    rw [Function.update_self, hrest] at hle
    exact le_of_add_le_add_right hle
  · intro hmax lam' hlam'
    exact Finset.sum_le_sum fun j _ ↦ hmax j (hlam' j)

/-- Coordinatewise Sec. 4.1 characterization: for `lam_j > 0`, `lam_j` maximizes the `j`-th
coordinate weighted exponential (`k = 1`) log-likelihood over `Set.Ioi 0` if and only if
`lam_j = weibullLehmerEstimator n w x β j`. -/
theorem isMaxOn_weibullCoordLehmerLogLik_iff {n d : ℕ} (w x : Fin n → Fin d → ℝ)
    (β : Fin d → ℝ) (j : Fin d) (hw : ∀ i, 0 ≤ w i j) (hW : 0 < ∑ i : Fin n, w i j)
    (hx : ∀ i, 0 < x i j) {lam_j : ℝ} (hlam : 0 < lam_j) :
    IsMaxOn (weibullCoordLehmerWeightedLogLik w x β j) (Set.Ioi 0) lam_j ↔
      lam_j = weibullLehmerEstimator n w x β j := by
  let u : Fin n → ℝ := fun i ↦ w i j * x i j ^ (β j - 1)
  have hu : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ u i :=
    fun i _ ↦ lehmerWeight_nonneg hw hx i
  have hU : 0 < ∑ i ∈ (Finset.univ : Finset (Fin n)), u i := sum_lehmerWeight_pos hw hW hx
  have hx1 : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ _ : Fin 1, 0 < x i j :=
    fun i _ _ ↦ hx i
  have hk1 : ∀ _ : Fin 1, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hlam1 : ∀ _ : Fin 1, 0 < lam_j := fun _ ↦ hlam
  have h_equiv :
      IsMaxOn (weibullCoordLehmerWeightedLogLik w x β j) (Set.Ioi 0) lam_j ↔
        IsMaxOn (ProbabilityTheory.weibullWeightedLogLik (fun _ : Fin 1 ↦ 1) u
            (fun i _ ↦ x i j) Finset.univ) {lam' : Fin 1 → ℝ | ∀ m, 0 < lam' m}
          (fun _ ↦ lam_j) := by
    constructor
    · intro h lam' hlam'
      rw [finOne_fun_eq lam']
      exact h (hlam' 0)
    · intro h t ht
      exact h (fun _ ↦ ht)
  rw [h_equiv, ProbabilityTheory.isMaxOn_weibullWeightedLogLik_iff hk1 u (fun i _ ↦ x i j)
    Finset.univ hu hU hx1 hlam1]
  have hpow : ∀ i : Fin n, x i j ^ (β j - 1) * x i j = x i j ^ β j := fun i ↦
    calc x i j ^ (β j - 1) * x i j = x i j ^ (β j - 1) * x i j ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x i j ^ ((β j - 1) + 1) := (Real.rpow_add (hx i) _ _).symm
      _ = x i j ^ β j := by rw [sub_add_cancel]
  have hmean :
      ((∑ i : Fin n, u i * x i j ^ (1 : ℝ)) / ∑ i : Fin n, u i) ^ (1 / (1 : ℝ)) =
        weibullLehmerEstimator n w x β j := by
    simp only [u, weibullLehmerEstimator_apply, lehmerCentrality_apply, div_one, Real.rpow_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, hpow i]
  rw [hmean]
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

/-- Joint `d`-coordinate Sec. 4.1 characterization: `lam : Fin d → ℝ` with `∀ j, 0 < lam j`
maximizes `weibullLehmerWeightedLogLik w x β` over `{lam' | ∀ j, 0 < lam' j}` if and only if
`∀ j, lam j = weibullLehmerEstimator n w x β j`. -/
theorem isMaxOn_weibullLehmerLogLik_iff {n d : ℕ} (w x : Fin n → Fin d → ℝ) (β : Fin d → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hW : ∀ j, 0 < ∑ i : Fin n, w i j) (hx : ∀ i j, 0 < x i j)
    {lam : Fin d → ℝ} (hlam : ∀ j, 0 < lam j) :
    IsMaxOn (weibullLehmerWeightedLogLik w x β) {lam' | ∀ j, 0 < lam' j} lam ↔
      ∀ j, lam j = weibullLehmerEstimator n w x β j := by
  rw [weibullLehmerWeightedLogLik_def, isMaxOn_sum_iff _ hlam]
  refine forall_congr' fun j ↦ ?_
  exact isMaxOn_weibullCoordLehmerLogLik_iff w x β j (fun i ↦ hw i j) (hW j)
    (fun i ↦ hx i j) (hlam j)

/-- Existence and uniqueness of the positive Lehmer MWLE maximizing the joint Section 4.1
log-likelihood objective `weibullLehmerWeightedLogLik w x β` over `{lam' | ∀ j, 0 < lam' j}`. -/
theorem existsUnique_isMaxOn_weibullLehmerLogLik {n d : ℕ} (w x : Fin n → Fin d → ℝ)
    (β : Fin d → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hW : ∀ j, 0 < ∑ i : Fin n, w i j)
    (hx : ∀ i j, 0 < x i j) :
    ∃! lam : Fin d → ℝ, (∀ j, 0 < lam j) ∧
      IsMaxOn (weibullLehmerWeightedLogLik w x β) {lam' | ∀ j, 0 < lam' j} lam := by
  let lam_hat : Fin d → ℝ := weibullLehmerEstimator n w x β
  have hlam_hat : ∀ j, 0 < lam_hat j := by
    intro j
    dsimp only [lam_hat]
    rw [weibullLehmerEstimator_apply, lehmerCentrality_def]
    exact PaperLib.Real.lehmerMean_pos (β j) (fun i _ ↦ hx i j) (fun i _ ↦ hw i j) (hW j)
  refine ⟨lam_hat, ⟨hlam_hat, (isMaxOn_weibullLehmerLogLik_iff w x β hw hW hx hlam_hat).mpr
    (fun _ ↦ rfl)⟩, ?_⟩
  intro lam ⟨hlam, hmax⟩
  ext j
  exact ((isMaxOn_weibullLehmerLogLik_iff w x β hw hW hx hlam).mp hmax) j

/-- Monotonicity of `weibullLehmerEstimator` in the coordinate order parameter `β j`. -/
theorem weibullLehmerEstimator_mono {n d : ℕ} (w x : Fin n → Fin d → ℝ) (j : Fin d)
    (hx : ∀ i, 0 < x i j) (hw : ∀ i, 0 ≤ w i j) {β₁ β₂ : Fin d → ℝ} (hβ : β₁ j ≤ β₂ j) :
    weibullLehmerEstimator n w x β₁ j ≤ weibullLehmerEstimator n w x β₂ j := by
  simp only [weibullLehmerEstimator_apply]
  exact lehmerCentrality_mono hx hw hβ

/-- Strict monotonicity of `weibullLehmerEstimator` in `β j` under sample nondegeneracy in
coordinate `j`. -/
theorem weibullLehmerEstimator_strictMono {n d : ℕ} (w x : Fin n → Fin d → ℝ)
    (β : Fin d → ℝ) (j : Fin d) (hx : ∀ i, 0 < x i j) (hw : ∀ i, 0 ≤ w i j)
    (h_nondeg : ∃ i₁ i₂ : Fin n, 0 < w i₁ j ∧ 0 < w i₂ j ∧ x i₁ j ≠ x i₂ j) :
    StrictMono (fun b : ℝ ↦ weibullLehmerEstimator n w x (Function.update β j b) j) := by
  have hfun : (fun b : ℝ ↦ weibullLehmerEstimator n w x (Function.update β j b) j) =
      fun b : ℝ ↦ lehmerCentrality n (fun i ↦ w i j) (fun i ↦ x i j) b := by
    ext b
    simp [weibullLehmerEstimator_apply]
  rw [hfun]
  exact strictMono_lehmerCentrality hx hw h_nondeg

/-- Sample internality bounds for `weibullLehmerEstimator`. -/
theorem weibullLehmerEstimator_bounds {n d : ℕ} (hn : 0 < n) (w x : Fin n → Fin d → ℝ)
    (β : Fin d → ℝ) (j : Fin d) (hx : ∀ i, 0 < x i j) (hw : ∀ i, 0 ≤ w i j)
    (hW : 0 < ∑ i : Fin n, w i j) :
    (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ x i j) ≤
        weibullLehmerEstimator n w x β j ∧
      weibullLehmerEstimator n w x β j ≤
        (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ x i j) := by
  simp only [weibullLehmerEstimator_apply]
  exact lehmerCentrality_bounds hn (β j) hx hw hW

/-- As `β j → +∞`, `weibullLehmerEstimator` converges to the maximum observation in coordinate
`j` (Section 4.1, line 293). -/
theorem weibullLehmerEstimator_tendsto_atTop {n d : ℕ} (hn : 0 < n)
    (w x : Fin n → Fin d → ℝ) (β : Fin d → ℝ) (j : Fin d)
    (hx : ∀ i, 0 < x i j) (hw : ∀ i, 0 < w i j) :
    Tendsto (fun b : ℝ ↦ weibullLehmerEstimator n w x (Function.update β j b) j) atTop
      (𝓝 ((Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ x i j))) := by
  have hfun : (fun b : ℝ ↦ weibullLehmerEstimator n w x (Function.update β j b) j) =
      fun b : ℝ ↦ lehmerCentrality n (fun i ↦ w i j) (fun i ↦ x i j) b := by
    ext b
    simp [weibullLehmerEstimator_apply]
  rw [hfun]
  exact tendsto_lehmerCentrality_atTop hn hx hw

/-- As `β j → -∞`, `weibullLehmerEstimator` converges to the minimum observation in coordinate
`j` (Section 4.1, line 293). -/
theorem weibullLehmerEstimator_tendsto_atBot {n d : ℕ} (hn : 0 < n)
    (w x : Fin n → Fin d → ℝ) (β : Fin d → ℝ) (j : Fin d)
    (hx : ∀ i, 0 < x i j) (hw : ∀ i, 0 < w i j) :
    Tendsto (fun b : ℝ ↦ weibullLehmerEstimator n w x (Function.update β j b) j) atBot
      (𝓝 ((Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ x i j))) := by
  have hfun : (fun b : ℝ ↦ weibullLehmerEstimator n w x (Function.update β j b) j) =
      fun b : ℝ ↦ lehmerCentrality n (fun i ↦ w i j) (fun i ↦ x i j) b := by
    ext b
    simp [weibullLehmerEstimator_apply]
  rw [hfun]
  exact tendsto_lehmerCentrality_atBot hn hx hw

/-- Global coordinate ordering (lines 291–293, `λ₁ > λ₂ > λ₃` invariant across all `β`):
whenever `sup'_i (x i j₁) < inf'_i (x i j₂)`, the Lehmer MWLE satisfies
`weibullLehmerEstimator n w₁ x β₁ j₁ < weibullLehmerEstimator n w₂ x β₂ j₂` for ALL
`β₁, β₂ : Fin d → ℝ` and all positive-sum weights `w₁, w₂`. -/
theorem weibullLehmerEstimator_coord_lt {n d : ℕ} (hn : 0 < n)
    (w₁ w₂ x : Fin n → Fin d → ℝ) (β₁ β₂ : Fin d → ℝ) (j₁ j₂ : Fin d)
    (hx₁ : ∀ i, 0 < x i j₁) (hx₂ : ∀ i, 0 < x i j₂)
    (hw₁ : ∀ i, 0 ≤ w₁ i j₁) (hw₂ : ∀ i, 0 ≤ w₂ i j₂)
    (hW₁ : 0 < ∑ i : Fin n, w₁ i j₁) (hW₂ : 0 < ∑ i : Fin n, w₂ i j₂)
    (hsep : (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ x i j₁) <
      (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ x i j₂)) :
    weibullLehmerEstimator n w₁ x β₁ j₁ < weibullLehmerEstimator n w₂ x β₂ j₂ := by
  have hb₁ := (weibullLehmerEstimator_bounds hn w₁ x β₁ j₁ hx₁ hw₁ hW₁).2
  have hb₂ := (weibullLehmerEstimator_bounds hn w₂ x β₂ j₂ hx₂ hw₂ hW₂).1
  linarith

/-- Sharpness witness for `weibullLehmerEstimator_coord_lt`: unlike the Hölder mean, the Lehmer
mean is not coordinatewise monotone in the sample vector at fixed `β ≠ 0, 1`; on `n = 2` with
equal weights at `β = 2`, `![2, 100.01]` dominates `![1, 100]` entrywise yet has strictly
smaller Lehmer mean. -/
theorem lehmerCentrality_not_coord_mono :
    let w : Fin 2 → ℝ := ![1, 1]
    let x₁ : Fin 2 → ℝ := ![1, 100]
    let x₂ : Fin 2 → ℝ := ![2, 10001 / 100]
    (∀ i, x₁ i < x₂ i) ∧ lehmerCentrality 2 w x₂ 2 < lehmerCentrality 2 w x₁ 2 := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  simp only [lehmerCentrality_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end LehmerMWLE

/-! ### 3. Section 4.2: Hölder Mean as MWLE for the Fixed-Shape Weibull Family -/

section HolderMWLE

/-- Fixed-shape multivariate Weibull weighted maximum likelihood scale estimator
`holderCentrality n w (fun i ↦ x i j) (k j)` (Section 4.2, Eq. `(21)`). -/
noncomputable def weibullHolderEstimator (n : ℕ) {d : ℕ} (k : Fin d → ℝ) (w : Fin n → ℝ)
    (x : Fin n → Fin d → ℝ) (j : Fin d) : ℝ :=
  holderCentrality n w (fun i ↦ x i j) (k j)

/-- Definitional bridge for `weibullHolderEstimator` as a vector function of `j`. -/
theorem weibullHolderEstimator_def (n : ℕ) {d : ℕ} (k : Fin d → ℝ) (w : Fin n → ℝ)
    (x : Fin n → Fin d → ℝ) :
    weibullHolderEstimator n k w x =
      fun j ↦ holderCentrality n w (fun i ↦ x i j) (k j) := by rfl

/-- Pointwise evaluation formula for `weibullHolderEstimator`. -/
@[simp, grind =]
theorem weibullHolderEstimator_apply (n : ℕ) {d : ℕ} (k : Fin d → ℝ) (w : Fin n → ℝ)
    (x : Fin n → Fin d → ℝ) (j : Fin d) :
    weibullHolderEstimator n k w x j = holderCentrality n w (fun i ↦ x i j) (k j) := by rfl

/-- Explicit power-mean formula for `weibullHolderEstimator` under unit weights `w = 1` and
`k j ≠ 0` (Eq. `(21)` / lines 334–336). -/
theorem weibullHolderEstimator_unitWeight (n : ℕ) {d : ℕ} {k : Fin d → ℝ}
    (x : Fin n → Fin d → ℝ) {j : Fin d} (hkj : k j ≠ 0) :
    weibullHolderEstimator n k (fun _ ↦ 1) x j =
      ((∑ i : Fin n, x i j ^ k j) / (n : ℝ)) ^ (1 / k j) := by
  rw [weibullHolderEstimator_apply, holderCentrality_apply_of_ne_zero _ _ _ hkj]
  simp

/-- Eq. `(18)`–`(20)`: in the fixed-shape multivariate
Weibull exponential family, the `j`-th mean parameter at `weibullNaturalParam k lam` equals
`lam j ^ k j`, matching the shape-power moment `∫ x, x j ^ k j ∂weibullProdMeasure k lam`. -/
theorem weibull_shape_meanParam {d : ℕ} {k lam : Fin d → ℝ}
    (hk : ∀ m, 0 < k m) (hlam : ∀ m, 0 < lam m) (j : Fin d) :
    ProbabilityTheory.expFamilyMeanParam volume (ProbabilityTheory.weibullBaseA k)
        (ProbabilityTheory.weibullSuffStat k) (ProbabilityTheory.weibullNaturalParam k lam) j =
      lam j ^ k j :=
  ProbabilityTheory.expFamilyMeanParam_weibull_naturalParam hk hlam j

/-- Section 4.2 characterization (Eq. `(21)`): for strictly positive shapes `k`, nonnegative
weights `w` with positive total weight, and positive observations `x`, a positive vector `lam`
maximizes `weibullWeightedLogLik k w x Finset.univ` over `{lam' | ∀ j, 0 < lam' j}` if and only
if `∀ j, lam j = weibullHolderEstimator n k w x j`. -/
theorem isMaxOn_weibullHolderLogLik_iff {n d : ℕ} {k : Fin d → ℝ} (hk : ∀ j, 0 < k j)
    (w : Fin n → ℝ) (x : Fin n → Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i : Fin n, w i)
    (hx : ∀ i j, 0 < x i j) {lam : Fin d → ℝ} (hlam : ∀ j, 0 < lam j) :
    IsMaxOn (ProbabilityTheory.weibullWeightedLogLik k w x Finset.univ)
        {lam' | ∀ j, 0 < lam' j} lam ↔
      ∀ j, lam j = weibullHolderEstimator n k w x j := by
  rw [ProbabilityTheory.isMaxOn_weibullWeightedLogLik_iff hk w x Finset.univ
    (fun i _ ↦ hw i) hW (fun i _ j ↦ hx i j) hlam]
  refine forall_congr' fun j ↦ ?_
  rw [weibullHolderEstimator_apply, holderCentrality_apply_of_ne_zero _ _ _ (hk j).ne']

/-- Existence and uniqueness of the positive Hölder MWLE `weibullHolderEstimator n k w x`
maximizing `weibullWeightedLogLik k w x Finset.univ` over `{lam' | ∀ j, 0 < lam' j}`. -/
theorem existsUnique_isMaxOn_weibullHolderLogLik {n d : ℕ} {k : Fin d → ℝ}
    (hk : ∀ j, 0 < k j) (w : Fin n → ℝ) (x : Fin n → Fin d → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ i : Fin n, w i) (hx : ∀ i j, 0 < x i j) :
    ∃! lam : Fin d → ℝ, (∀ j, 0 < lam j) ∧
      IsMaxOn (ProbabilityTheory.weibullWeightedLogLik k w x Finset.univ)
        {lam' | ∀ j, 0 < lam' j} lam :=
  ProbabilityTheory.existsUnique_isMaxOn_weibullWeightedLogLik hk w x Finset.univ
    (fun i _ ↦ hw i) hW (fun i _ j ↦ hx i j)

/-- Monotonicity of `weibullHolderEstimator` with respect to the shape parameter `k j`. -/
theorem weibullHolderEstimator_mono_shape {n d : ℕ} (w : Fin n → ℝ)
    (x : Fin n → Fin d → ℝ) (j : Fin d) (hx : ∀ i, 0 < x i j) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ i : Fin n, w i) {k₁ k₂ : Fin d → ℝ} (hk : k₁ j ≤ k₂ j) :
    weibullHolderEstimator n k₁ w x j ≤ weibullHolderEstimator n k₂ w x j := by
  simp only [weibullHolderEstimator_apply]
  exact holderCentrality_mono hx hw hW hk

/-- Strict monotonicity of `weibullHolderEstimator` in `k j` under sample nondegeneracy in
coordinate `j` (Section 4.2, line 338). -/
theorem weibullHolderEstimator_strictMono_shape {n d : ℕ} (k : Fin d → ℝ) (w : Fin n → ℝ)
    (x : Fin n → Fin d → ℝ) (j : Fin d) (hx : ∀ i, 0 < x i j) (hw : ∀ i, 0 ≤ w i)
    (h_nondeg : ∃ i₁ i₂ : Fin n, 0 < w i₁ ∧ 0 < w i₂ ∧ x i₁ j ≠ x i₂ j) :
    StrictMono (fun a : ℝ ↦ weibullHolderEstimator n (Function.update k j a) w x j) := by
  have hfun : (fun a : ℝ ↦ weibullHolderEstimator n (Function.update k j a) w x j) =
      fun a : ℝ ↦ holderCentrality n w (fun i ↦ x i j) a := by
    ext a
    simp [weibullHolderEstimator_apply]
  rw [hfun]
  exact strictMono_holderCentrality hx hw h_nondeg

/-- As `k j → +∞`, `weibullHolderEstimator` converges to the maximum observation in coordinate
`j` (Section 4.2, line 338). -/
theorem weibullHolderEstimator_tendsto_atTop {n d : ℕ} (hn : 0 < n) (k : Fin d → ℝ)
    (w : Fin n → ℝ) (x : Fin n → Fin d → ℝ) (j : Fin d)
    (hx : ∀ i, 0 < x i j) (hw : ∀ i, 0 < w i) :
    Tendsto (fun a : ℝ ↦ weibullHolderEstimator n (Function.update k j a) w x j) atTop
      (𝓝 ((Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ x i j))) := by
  have hfun : (fun a : ℝ ↦ weibullHolderEstimator n (Function.update k j a) w x j) =
      fun a : ℝ ↦ holderCentrality n w (fun i ↦ x i j) a := by
    ext a
    simp [weibullHolderEstimator_apply]
  rw [hfun]
  exact tendsto_holderCentrality_atTop hn hx hw

/-- As `k j → 0⁺`, `weibullHolderEstimator` converges to the weighted geometric mean
`holderCentrality n w (fun i ↦ x i j) 0` (explicitly repairing lines 338 and 341, which claim
convergence to the harmonic mean). -/
theorem weibullHolderEstimator_tendsto_zero {n d : ℕ} (k : Fin d → ℝ) (w : Fin n → ℝ)
    (x : Fin n → Fin d → ℝ) (j : Fin d) (hx : ∀ i, 0 < x i j) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ i : Fin n, w i) :
    Tendsto (fun a : ℝ ↦ weibullHolderEstimator n (Function.update k j a) w x j) (𝓝[>] 0)
      (𝓝 (holderCentrality n w (fun i ↦ x i j) 0)) := by
  have hfun : (fun a : ℝ ↦ weibullHolderEstimator n (Function.update k j a) w x j) =
      fun a : ℝ ↦ holderCentrality n w (fun i ↦ x i j) a := by
    ext a
    simp [weibullHolderEstimator_apply]
  rw [hfun]
  have hcont : ContinuousAt (fun a : ℝ ↦ holderCentrality n w (fun i ↦ x i j) a) 0 :=
    (continuous_holderCentrality hx hw hW).continuousAt
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Explicit geometric-mean value at `k j = 0` under unit weights `w = 1`. -/
theorem holderCentrality_unitWeight_zero {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, 0 < x i) :
    holderCentrality n (fun _ ↦ 1) x 0 = (∏ i : Fin n, x i) ^ ((n : ℝ)⁻¹) := by
  have hprod_pos : 0 < ∏ i : Fin n, x i := Finset.prod_pos fun i _ ↦ hx i
  rw [holderCentrality_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  simp_rw [one_mul]
  rw [← Real.log_prod (fun i _ ↦ (hx i).ne'), div_eq_mul_inv,
    ← Real.rpow_def_of_pos hprod_pos]

/-- Global coordinate ordering for `weibullHolderEstimator` whenever
`sup'_i (x i j₁) < inf'_i (x i j₂)`. -/
theorem weibullHolderEstimator_coord_lt {n d : ℕ} (hn : 0 < n) (k : Fin d → ℝ)
    (w : Fin n → ℝ) (x : Fin n → Fin d → ℝ) (j₁ j₂ : Fin d)
    (hx₁ : ∀ i, 0 < x i j₁) (hx₂ : ∀ i, 0 < x i j₂) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ i : Fin n, w i)
    (hsep : (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ x i j₁) <
      (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ x i j₂)) :
    weibullHolderEstimator n k w x j₁ < weibullHolderEstimator n k w x j₂ := by
  simp only [weibullHolderEstimator_apply]
  have hb₁ := (holderCentrality_bounds hn (k j₁) hx₁ hw hW).2
  have hb₂ := (holderCentrality_bounds hn (k j₂) hx₂ hw hW).1
  linarith

/-- Coordinatewise sample-dominance comparison for `weibullHolderEstimator` when
`0 < k j₁ ≤ k j₂`: if `∀ i, x i j₁ ≤ x i j₂` and `∃ i₀, 0 < w i₀ ∧ x i₀ j₁ < x i₀ j₂`, then
`weibullHolderEstimator n k w x j₁ < weibullHolderEstimator n k w x j₂`. -/
theorem weibullHolderEstimator_coord_lt_of_le {n d : ℕ} {k : Fin d → ℝ}
    (w : Fin n → ℝ) (x : Fin n → Fin d → ℝ) (j₁ j₂ : Fin d)
    (hk₁ : 0 < k j₁) (hk₁₂ : k j₁ ≤ k j₂) (hx₁ : ∀ i, 0 < x i j₁)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i : Fin n, w i)
    (hle : ∀ i, x i j₁ ≤ x i j₂) (hlt : ∃ i₀ : Fin n, 0 < w i₀ ∧ x i₀ j₁ < x i₀ j₂) :
    weibullHolderEstimator n k w x j₁ < weibullHolderEstimator n k w x j₂ := by
  have hk₂ : 0 < k j₂ := lt_of_lt_of_le hk₁ hk₁₂
  have hx₂ : ∀ i, 0 < x i j₂ := fun i ↦ lt_of_lt_of_le (hx₁ i) (hle i)
  have hmono : holderCentrality n w (fun i ↦ x i j₁) (k j₁) ≤
      holderCentrality n w (fun i ↦ x i j₁) (k j₂) :=
    holderCentrality_mono hx₁ hw hW hk₁₂
  obtain ⟨i₀, hwi₀, hxi₀⟩ := hlt
  have hsum_lt : ∑ i : Fin n, w i * x i j₁ ^ k j₂ < ∑ i : Fin n, w i * x i j₂ ^ k j₂ := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hx₁ i).le (hle i) hk₂.le) (hw i)
    · exact mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow (hx₁ i₀).le hxi₀ hk₂) hwi₀
  have hdiv_lt : (∑ i : Fin n, w i * x i j₁ ^ k j₂) / ∑ i : Fin n, w i <
      (∑ i : Fin n, w i * x i j₂ ^ k j₂) / ∑ i : Fin n, w i :=
    div_lt_div_of_pos_right hsum_lt hW
  have hsum_nn : 0 ≤ (∑ i : Fin n, w i * x i j₁ ^ k j₂) / ∑ i : Fin n, w i := by
    refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) hW.le
    exact mul_nonneg (hw i) (Real.rpow_nonneg (hx₁ i).le _)
  have hpow_lt : holderCentrality n w (fun i ↦ x i j₁) (k j₂) <
      holderCentrality n w (fun i ↦ x i j₂) (k j₂) := by
    rw [holderCentrality_apply_of_ne_zero _ _ _ hk₂.ne',
      holderCentrality_apply_of_ne_zero _ _ _ hk₂.ne']
    exact Real.rpow_lt_rpow hsum_nn hdiv_lt (one_div_pos.mpr hk₂)
  simp only [weibullHolderEstimator_apply]
  exact lt_of_le_of_lt hmono hpow_lt

end HolderMWLE

/-! ### 4. Section 5 Comparisons and `d = 3` Probability-Simplex Case Study Witness -/

section ComparisonAndWitness

/-- Section 5 range containment (lines 339–342, corrected from harmonic to geometric lower
endpoint): under nondegeneracy in coordinate `j`, for `0 < k j` the Hölder MWLE lies strictly
inside `(holderCentrality ... 0, sup')` whereas for any `β j : ℝ` the Lehmer MWLE lies strictly
inside `(inf', sup')`; in general without nondegeneracy, both lie inside their closed
intervals. -/
theorem weibullHolder_vs_lehmer_range {n d : ℕ} (hn : 0 < n) (k β : Fin d → ℝ)
    (w : Fin n → ℝ) (x : Fin n → Fin d → ℝ) (j : Fin d)
    (hkj : 0 < k j) (hx : ∀ i, 0 < x i j) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ i : Fin n, w i) :
    (holderCentrality n w (fun i ↦ x i j) 0 ≤ weibullHolderEstimator n k w x j ∧
      weibullHolderEstimator n k w x j ≤
        (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ x i j)) ∧
    ((Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ x i j) ≤
        weibullLehmerEstimator n (fun i _ ↦ w i) x β j ∧
      weibullLehmerEstimator n (fun i _ ↦ w i) x β j ≤
        (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ x i j)) ∧
    ((∃ i₁ i₂ : Fin n, 0 < w i₁ ∧ 0 < w i₂ ∧ x i₁ j ≠ x i₂ j) →
      (holderCentrality n w (fun i ↦ x i j) 0 < weibullHolderEstimator n k w x j ∧
        weibullHolderEstimator n k w x j <
          (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            (fun i ↦ x i j)) ∧
      ((Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ x i j) <
          weibullLehmerEstimator n (fun i _ ↦ w i) x β j ∧
        weibullLehmerEstimator n (fun i _ ↦ w i) x β j <
          (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            (fun i ↦ x i j))) := by
  refine ⟨⟨?_, ?_⟩, weibullLehmerEstimator_bounds hn (fun i _ ↦ w i) x β j hx hw hW, ?_⟩
  · rw [weibullHolderEstimator_apply]
    exact holderCentrality_mono hx hw hW hkj.le
  · rw [weibullHolderEstimator_apply]
    exact (holderCentrality_bounds hn (k j) hx hw hW).2
  · intro h_nondeg
    have hH_strict := strictMono_holderCentrality hx hw h_nondeg
    have hL_strict := strictMono_lehmerCentrality hx hw h_nondeg
    have hH_ub := (holderCentrality_bounds hn (k j + 1) hx hw hW).2
    have hL_lb := (lehmerCentrality_bounds hn (β j - 1) hx hw hW).1
    have hL_ub := (lehmerCentrality_bounds hn (β j + 1) hx hw hW).2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [weibullHolderEstimator_apply]
      exact hH_strict hkj
    · rw [weibullHolderEstimator_apply]
      exact lt_of_lt_of_le (hH_strict (lt_add_one (k j))) hH_ub
    · rw [weibullLehmerEstimator_apply]
      exact lt_of_le_of_lt hL_lb (hL_strict (sub_one_lt (β j)))
    · rw [weibullLehmerEstimator_apply]
      exact lt_of_lt_of_le (hL_strict (lt_add_one (β j))) hL_ub

/-- Order comparison at common parameter `α = k j = β j > 0` under nondegeneracy: Lehmer is
strictly smaller than Hölder for `0 < α < 1`, equal at `α = 1`, and strictly larger for
`1 < α`. -/
theorem weibullLehmer_vs_holder_at_same_order {n d : ℕ} (k β : Fin d → ℝ)
    (w : Fin n → ℝ) (x : Fin n → Fin d → ℝ) (j : Fin d) (heq : k j = β j)
    (hx : ∀ i, 0 < x i j) (hw : ∀ i, 0 ≤ w i)
    (h_nondeg : ∃ i₁ i₂ : Fin n, 0 < w i₁ ∧ 0 < w i₂ ∧ x i₁ j ≠ x i₂ j) :
    (k j < 1 →
      weibullLehmerEstimator n (fun i _ ↦ w i) x β j < weibullHolderEstimator n k w x j) ∧
    (k j = 1 →
      weibullLehmerEstimator n (fun i _ ↦ w i) x β j = weibullHolderEstimator n k w x j) ∧
    (1 < k j →
      weibullHolderEstimator n k w x j < weibullLehmerEstimator n (fun i _ ↦ w i) x β j) := by
  refine ⟨fun hlt ↦ ?_, fun h1 ↦ ?_, fun hgt ↦ ?_⟩
  · simp only [weibullLehmerEstimator_apply, weibullHolderEstimator_apply, ← heq]
    exact lehmerCentrality_lt_holderCentrality_of_lt_one hx hw h_nondeg hlt
  · simp only [weibullLehmerEstimator_apply, weibullHolderEstimator_apply, ← heq, h1]
    exact lehmerCentrality_eq_holderCentrality_one n w (fun i ↦ x i j)
  · simp only [weibullLehmerEstimator_apply, weibullHolderEstimator_apply, ← heq]
    exact holderCentrality_lt_lehmerCentrality_of_one_lt hx hw h_nondeg hgt

/-- Concrete `d = 3`, `n = 2` probability-simplex case study witness (modeling `DEMOCRATS`,
`REPUBLICANS`, `OTHER` vote-share rows summing to `1` in each election): verifies positivity and
simplex normalization, unique Hölder MWLE `![71 / 100, 13 / 50, (7 / 50000) ^ (1 / 3)]` for
`k = ![1, 2, 3]` with `λ₁ > λ₂ > λ₃` and minimal exponential-family identification, AND unique
Lehmer MWLE for ALL `β : Fin 3 → ℝ` satisfying the invariant `λ₁ > λ₂ > λ₃` (with explicit
evaluation `![248 / 355, 6 / 25, 13 / 250]` at `β = ![0, 1, 2]`). -/
theorem weibullCaseStudy_fin_three_witness :
    let x : Fin 2 → Fin 3 → ℝ := ![![31 / 50, 17 / 50, 2 / 50], ![40 / 50, 7 / 50, 3 / 50]]
    let k : Fin 3 → ℝ := ![1, 2, 3]
    let w : Fin 2 → ℝ := ![1, 1]
    let wMat : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ 1
    let lam_H : Fin 3 → ℝ := ![71 / 100, 13 / 50, (7 / 50000 : ℝ) ^ (1 / 3 : ℝ)]
    (∀ i j, 0 < x i j) ∧
    (∀ i, ∑ j : Fin 3, x i j = 1) ∧
    ProbabilityTheory.IsMinimalExpFamily volume (ProbabilityTheory.weibullBaseA k)
      (ProbabilityTheory.weibullSuffStat k) (ProbabilityTheory.weibullNegOrthant 3) ∧
    ProbabilityTheory.expFamilyMeasure volume (ProbabilityTheory.weibullBaseA k)
        (ProbabilityTheory.weibullSuffStat k) (ProbabilityTheory.weibullNaturalParam k lam_H) =
      weibullProdMeasure k lam_H ∧
    (IsMaxOn (ProbabilityTheory.weibullWeightedLogLik k w x Finset.univ)
        {lam' | ∀ j, 0 < lam' j} lam_H ∧
      lam_H = weibullHolderEstimator 2 k w x ∧
      lam_H 2 < lam_H 1 ∧ lam_H 1 < lam_H 0) ∧
    (∀ β : Fin 3 → ℝ,
      IsMaxOn (weibullLehmerWeightedLogLik wMat x β) {lam' | ∀ j, 0 < lam' j}
          (weibullLehmerEstimator 2 wMat x β) ∧
        weibullLehmerEstimator 2 wMat x β 2 < weibullLehmerEstimator 2 wMat x β 1 ∧
        weibullLehmerEstimator 2 wMat x β 1 < weibullLehmerEstimator 2 wMat x β 0) ∧
    weibullLehmerEstimator 2 wMat x ![0, 1, 2] = ![248 / 355, 6 / 25, 13 / 250] := by
  intro x k w wMat lam_H
  have hx : ∀ i j, 0 < x i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [x]
  have hk : ∀ j, 0 < k j := by
    intro j
    fin_cases j <;> norm_num [k]
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    fin_cases i <;> norm_num [w]
  have hW : 0 < ∑ i : Fin 2, w i := by norm_num [w, Fin.sum_univ_two]
  have hlam_H : ∀ j, 0 < lam_H j := by
    intro j
    fin_cases j
    · norm_num [lam_H]
    · norm_num [lam_H]
    · exact Real.rpow_pos_of_pos (by norm_num) _
  have hlam_H_eq : ∀ j, lam_H j = weibullHolderEstimator 2 k w x j := by
    intro j
    fin_cases j
    · change lam_H 0 = weibullHolderEstimator 2 k w x 0
      rw [weibullHolderEstimator_apply, show k 0 = 1 from rfl, holderCentrality_one]
      norm_num [lam_H, w, x, Fin.sum_univ_two]
    · rw [weibullHolderEstimator_apply, holderCentrality_apply_of_ne_zero _ _ _ (by norm_num [k])]
      simp only [lam_H, k, w, x, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · rw [weibullHolderEstimator_apply, holderCentrality_apply_of_ne_zero _ _ _ (by norm_num [k])]
      simp only [lam_H, k, w, x, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  have h_simplex : ∀ i, ∑ j : Fin 3, x i j = 1 := by
    intro i
    fin_cases i <;> norm_num [x, Fin.sum_univ_three]
  have h_sep21 :
      (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty (fun i ↦ x i 2) <
        (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty (fun i ↦ x i 1) := by
    refine (Finset.sup'_lt_iff _).mpr fun i _ ↦ (Finset.lt_inf'_iff _).mpr fun m _ ↦ ?_
    fin_cases i <;> fin_cases m <;> norm_num [x]
  have h_sep10 :
      (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty (fun i ↦ x i 1) <
        (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty (fun i ↦ x i 0) := by
    refine (Finset.sup'_lt_iff _).mpr fun i _ ↦ (Finset.lt_inf'_iff _).mpr fun m _ ↦ ?_
    fin_cases i <;> fin_cases m <;> norm_num [x]
  have hwMat : ∀ i j, 0 ≤ wMat i j := fun _ _ ↦ zero_le_one
  have hWMat : ∀ j, 0 < ∑ i : Fin 2, wMat i j := fun _ ↦ by norm_num [wMat]
  refine ⟨hx, h_simplex, weibull_isMinimal hk, weibullExpFamily_identification hk hlam_H,
    ⟨?_, funext hlam_H_eq, ?_, ?_⟩, ?_, ?_⟩
  · exact (isMaxOn_weibullHolderLogLik_iff hk w x hw hW hx hlam_H).mpr hlam_H_eq
  · rw [hlam_H_eq 2, hlam_H_eq 1]
    exact weibullHolderEstimator_coord_lt (by norm_num) k w x 2 1
      (fun i ↦ hx i 2) (fun i ↦ hx i 1) hw hW h_sep21
  · rw [hlam_H_eq 1, hlam_H_eq 0]
    exact weibullHolderEstimator_coord_lt (by norm_num) k w x 1 0
      (fun i ↦ hx i 1) (fun i ↦ hx i 0) hw hW h_sep10
  · intro β
    have hlam_L : ∀ j, 0 < weibullLehmerEstimator 2 wMat x β j := by
      intro j
      rw [weibullLehmerEstimator_apply, lehmerCentrality_def]
      exact PaperLib.Real.lehmerMean_pos (β j) (fun i _ ↦ hx i j) (fun i _ ↦ hwMat i j) (hWMat j)
    refine ⟨(isMaxOn_weibullLehmerLogLik_iff wMat x β hwMat hWMat hx hlam_L).mpr
        (fun _ ↦ rfl), ?_, ?_⟩
    · exact weibullLehmerEstimator_coord_lt (by norm_num) wMat wMat x β β 2 1
        (fun i ↦ hx i 2) (fun i ↦ hx i 1) (fun i ↦ hwMat i 2) (fun i ↦ hwMat i 1)
        (hWMat 2) (hWMat 1) h_sep21
    · exact weibullLehmerEstimator_coord_lt (by norm_num) wMat wMat x β β 1 0
        (fun i ↦ hx i 1) (fun i ↦ hx i 0) (fun i ↦ hwMat i 1) (fun i ↦ hwMat i 0)
        (hWMat 1) (hWMat 0) h_sep10
  · ext j
    dsimp only [wMat]
    rw [weibullLehmerEstimator_unitWeight]
    fin_cases j
    · simp only [Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · simp only [Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · simp only [Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num

end ComparisonAndWitness

end Papers.arxiv_2405_00964
