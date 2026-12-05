/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bobbia, Matthias Picard, "Active
   Learning for Regression based on Wasserstein distance and GroupSort Neural Networks",
   arXiv:2403.15108 (v1), https://arxiv.org/abs/2403.15108v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_15108/README.md.
-/

public import Papers.arxiv_2403_15108.Framework
public import PaperLib.Analysis.Approximation.GroupSortNetwork.Defs
public import PaperLib.Analysis.Approximation.GroupSortNetwork.Approximation
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# WAR Algorithm: Kantorovich Discrepancy, Penalized Uncertainty, and K-Means Initialization

Formalization of the Wasserstein Active Regression (WAR) training objective, empirical
Kantorovich--Rubinstein discrepancy, committee uncertainty, outlier-penalized standardized
acquisition score, Algorithm 1 greedy batch selection wired directly to `acquisitionScore` and
`(K ∪ B)`-retrained Kantorovich potentials (with diversity comparison against frozen potentials),
and Algorithm 2 full WAR loop with K-means initialization from
`WAR.tex` (`arXiv:2403.15108v1`, §2.2--§2.4), under standard
Lean axioms.

## Main declarations (`Papers.arxiv_2403_15108`)
* Training & Kantorovich discrepancy (`WAR.tex:171-185`): `empiricalRisk_mono`,
  `empiricalRisk_minimizer_antitone`, `expectedRisk_le_empiricalRisk_add_wasserstein_subset`,
  `empiricalKRDiscrepancy`, `empiricalKRDiscrepancy_eq_abs_avg_sub`,
  `sSup_empiricalKRDiscrepancy_eq_wasserstein`,
  `sSup_empiricalKRDiscrepancy_eq_wasserstein_groupSort2`.
* Committee uncertainty & acquisition score (`WAR.tex:213-237`): `committeeUncertainty`,
  `committeeUncertainty_eq_sqrt_avg_sq`, `committeeUncertainty_eq_zero_iff`, `meanSampleDist`,
  `penalizedUncertainty`, `acquisitionScore`, `penalizedUncertainty_antitone_meanSampleDist`,
  `acquisitionScore_const_mul_hCom`, `acquisitionScore_const_mul_φ`.
* Algorithm 1 (`WAR.tex:241-273`): `gradDescentStep`, `gradAscentStep`, `warArgmax`,
  `warQueryStep`, `warBatchSelect`, `warRoundUpdate`, `warBatchSelect_invariants`,
  `warBatchSelect_partition_univ`, `warBatchSelect_card`, `warBatchSelect_step_argmax`,
  `wassersteinEDist_subsetEmpiricalMeasure_univ`, `war_retrained_diversity_vs_frozen`.
* Algorithm 2 (`WAR.tex:275-289`): `kmeansLloydStep`, `kmeansNearestPool`, `kmeansInit`,
  `warRoundStep`, `fullWAR`, `kmeansLloydStep_wcss_le`, `fullWAR_invariants`,
  `fullWAR_complete_wasserstein_zero`, and `exists_fullWAR_nontrivial_euclidean`.

## Source correspondence (`arXiv:2403.15108v1`, `WAR.tex`)
* §2.2 (`WAR.tex:171-175`, `eq:coro2`) — `empiricalRisk_mono`,
  `empiricalRisk_minimizer_antitone`, `expectedRisk_le_empiricalRisk_add_wasserstein_subset`.
* §2.2 (`WAR.tex:180-199`, `eq:hatW_emp`) — `empiricalKRDiscrepancy`,
  `empiricalKRDiscrepancy_eq_abs_avg_sub`, `sSup_empiricalKRDiscrepancy_eq_wasserstein`,
  `sSup_empiricalKRDiscrepancy_eq_wasserstein_groupSort2`.
* §2.3 (`WAR.tex:213-237`, `eq:finalscore`) — `committeeUncertainty`, `meanSampleDist`,
  `penalizedUncertainty`, `acquisitionScore`, outlier penalization, and scaling invariances.
* §2.3 Algorithm 1 (`WAR.tex:241-273`) — `gradDescentStep`, `gradAscentStep`,
  `warArgmax`, `warQueryStep`, `warBatchSelect`, `warRoundUpdate`, pool invariants, and
  `war_retrained_diversity_vs_frozen`.
* §2.4 Algorithm 2 (`WAR.tex:275-289`) — `kmeansLloydStep`, `kmeansNearestPool`, `kmeansInit`,
  `warRoundStep`, `fullWAR`, and `exists_fullWAR_nontrivial_euclidean`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2403_15108

/-! ### 1. Training Objective and Empirical Kantorovich Discrepancy -/

section KantorovichDiscrepancy

/-- Monotonicity of `empiricalRisk` under pointwise loss improvement on `K`. -/
theorem empiricalRisk_mono {E ι : Type*} (X : ι → E) (K : Finset ι)
    {hHat₁ hHat₂ h : E → ℝ} {l : ℝ → ℝ → ℝ}
    (hle : ∀ i ∈ K, l (hHat₁ (X i)) (h (X i)) ≤ l (hHat₂ (X i)) (h (X i))) :
    empiricalRisk X K hHat₁ h l ≤ empiricalRisk X K hHat₂ h l := by
  rw [empiricalRisk_def, empiricalRisk_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hle) (inv_nonneg.2 (Nat.cast_nonneg _))

/-- Monotonicity of empirical risk minimization across nested hypothesis classes `H₁ ⊆ H₂`:
an empirical risk minimizer over `H₂` achieves risk no greater than one over `H₁`. -/
theorem empiricalRisk_minimizer_antitone {E ι : Type*} (X : ι → E) (K : Finset ι)
    (h : E → ℝ) (l : ℝ → ℝ → ℝ) {H₁ H₂ : Set (E → ℝ)} (hsub : H₁ ⊆ H₂)
    {hHat₁ hHat₂ : E → ℝ} (h₁ : hHat₁ ∈ H₁)
    (hmin₂ : ∀ g ∈ H₂, empiricalRisk X K hHat₂ h l ≤ empiricalRisk X K g h l) :
    empiricalRisk X K hHat₂ h l ≤ empiricalRisk X K hHat₁ h l :=
  hmin₂ hHat₁ (hsub h₁)

/-- Joint decomposition of the expected-risk bound: minimizing empirical risk on `K ∪ B`
together with `W₁(P_X, ℙ_{K ∪ B})` lowers the upper bound on `expectedRisk`. -/
theorem expectedRisk_le_empiricalRisk_add_wasserstein_subset {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {ι : Type*} [DecidableEq ι]
    (P_X : Measure E) [IsProbabilityMeasure P_X] (hP : TauCeti.HasFiniteMoment 1 P_X)
    (X : ι → E) (K B : Finset ι) (hKB : (K ∪ B).Nonempty) (hHat h : E → ℝ) (l : ℝ → ℝ → ℝ)
    (hG : LipschitzWith 1 (fun x ↦ l (hHat x) (h x))) :
    expectedRisk P_X hHat h l ≤
      empiricalRisk X (K ∪ B) hHat h l +
        (TauCeti.wassersteinEDist 1 P_X (subsetEmpiricalMeasure X (K ∪ B))).toReal := by
  have hbd := (empirical_risk_bound_wasserstein P_X hP X K B hKB hHat h l hG).2
  linarith [(abs_le.1 hbd).2]

/-- Empirical Kantorovich--Rubinstein discrepancy
`|∫ φ dℙ_n - ∫ φ dℙ_K|` between the full empirical measure and the subset empirical measure
on `K`. -/
def empiricalKRDiscrepancy {E : Type*} [MeasurableSpace E] {ι : Type*} [Fintype ι]
    (X : ι → E) (K : Finset ι) (φ : E → ℝ) : ℝ :=
  |∫ x, φ x ∂(subsetEmpiricalMeasure X Finset.univ) -
    ∫ x, φ x ∂(subsetEmpiricalMeasure X K)|

/-- Definitional equation for `empiricalKRDiscrepancy`. -/
theorem empiricalKRDiscrepancy_def {E : Type*} [MeasurableSpace E] {ι : Type*} [Fintype ι]
    (X : ι → E) (K : Finset ι) (φ : E → ℝ) :
    empiricalKRDiscrepancy X K φ =
      |∫ x, φ x ∂(subsetEmpiricalMeasure X Finset.univ) -
        ∫ x, φ x ∂(subsetEmpiricalMeasure X K)| := by rfl

/-- `empiricalKRDiscrepancy` is nonnegative. -/
theorem empiricalKRDiscrepancy_nonneg {E : Type*} [MeasurableSpace E] {ι : Type*} [Fintype ι]
    (X : ι → E) (K : Finset ι) (φ : E → ℝ) :
    0 ≤ empiricalKRDiscrepancy X K φ :=
  abs_nonneg _

/-- Negating the potential preserves `empiricalKRDiscrepancy`. -/
@[simp] theorem empiricalKRDiscrepancy_neg {E : Type*} [MeasurableSpace E] {ι : Type*}
    [Fintype ι] (X : ι → E) (K : Finset ι) (φ : E → ℝ) :
    empiricalKRDiscrepancy X K (-φ) = empiricalKRDiscrepancy X K φ := by
  simp only [empiricalKRDiscrepancy_def, Pi.neg_apply, integral_neg]
  rw [show -∫ x, φ x ∂(subsetEmpiricalMeasure X Finset.univ) -
      -∫ x, φ x ∂(subsetEmpiricalMeasure X K) =
    -(∫ x, φ x ∂(subsetEmpiricalMeasure X Finset.univ) -
      ∫ x, φ x ∂(subsetEmpiricalMeasure X K)) by ring, abs_neg]

/-- Evaluating `empiricalKRDiscrepancy` at the full pool `Finset.univ` gives `0`. -/
@[simp] theorem empiricalKRDiscrepancy_univ {E : Type*} [MeasurableSpace E] {ι : Type*}
    [Fintype ι] (X : ι → E) (φ : E → ℝ) :
    empiricalKRDiscrepancy X Finset.univ φ = 0 := by
  simp [empiricalKRDiscrepancy_def]

/-- Finite-sum formula for `empiricalKRDiscrepancy`:
`|(Fintype.card ι : ℝ)⁻¹ * ∑ i, φ (X i) - (K.card : ℝ)⁻¹ * ∑ i ∈ K, φ (X i)|`. -/
theorem empiricalKRDiscrepancy_eq_abs_avg_sub {E : Type*} [MeasurableSpace E] {ι : Type*}
    [Fintype ι] (X : ι → E) (K : Finset ι) {φ : E → ℝ} (hφ : StronglyMeasurable φ) :
    empiricalKRDiscrepancy X K φ =
      |(Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, φ (X i) -
        (K.card : ℝ)⁻¹ * ∑ i ∈ K, φ (X i)| := by
  have h1 : ∫ x, φ x ∂(subsetEmpiricalMeasure X Finset.univ) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, φ (X i) := by
    rw [subsetEmpiricalMeasure_univ_finite,
      TauCeti.Probability.integral_empiricalFiniteMeasure hφ, smul_eq_mul]
  have h2 : ∫ x, φ x ∂(subsetEmpiricalMeasure X K) =
      (K.card : ℝ)⁻¹ * ∑ i ∈ K, φ (X i) := by
    rw [subsetEmpiricalMeasure_def, TauCeti.Probability.integral_empiricalFiniteMeasure hφ,
      Fintype.card_coe, smul_eq_mul, Finset.univ_eq_attach]
    congr 1
    simpa using (Finset.sum_attach K fun i ↦ φ (X i))
  rw [empiricalKRDiscrepancy_def, h1, h2]

/-- Specialization of `empiricalKRDiscrepancy_eq_abs_avg_sub` for `1`-Lipschitz potentials. -/
theorem empiricalKRDiscrepancy_eq_abs_avg_sub_of_lipschitz {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι] (X : ι → E) (K : Finset ι)
    {φ : E → ℝ} (hφ : LipschitzWith 1 φ) :
    empiricalKRDiscrepancy X K φ =
      |(Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, φ (X i) -
        (K.card : ℝ)⁻¹ * ∑ i ∈ K, φ (X i)| :=
  empiricalKRDiscrepancy_eq_abs_avg_sub X K hφ.continuous.stronglyMeasurable

/-- Kantorovich--Rubinstein duality for empirical discrepancy: the supremum of
`empiricalKRDiscrepancy X K φ` over `1`-Lipschitz functions `φ` equals
`(W₁(ℙ_n, ℙ_K)).toReal`. -/
theorem sSup_empiricalKRDiscrepancy_eq_wasserstein {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    {ι : Type*} [Fintype ι] [Nonempty ι] (X : ι → E) {K : Finset ι} (hK : K.Nonempty) :
    sSup (empiricalKRDiscrepancy X K '' {φ : E → ℝ | LipschitzWith 1 φ}) =
      (TauCeti.wassersteinEDist 1 (subsetEmpiricalMeasure X Finset.univ)
        (subsetEmpiricalMeasure X K)).toReal := by
  let P := subsetEmpiricalMeasure X (Finset.univ : Finset ι)
  let Q := subsetEmpiricalMeasure X K
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_subsetEmpiricalMeasure X Finset.univ_nonempty
  have : IsProbabilityMeasure Q := isProbabilityMeasure_subsetEmpiricalMeasure X hK
  have hP : TauCeti.HasFiniteMoment 1 P :=
    hasFiniteMoment_subsetEmpiricalMeasure X Finset.univ_nonempty 1
  have hQ : TauCeti.HasFiniteMoment 1 Q := hasFiniteMoment_subsetEmpiricalMeasure X hK 1
  have hne : TauCeti.wassersteinEDist 1 P Q ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hP).mp hQ
  have hle : ∀ φ : E → ℝ, LipschitzWith 1 φ →
      empiricalKRDiscrepancy X K φ ≤ (TauCeti.wassersteinEDist 1 P Q).toReal := by
    intro φ hφ
    refine (ENNReal.ofReal_le_iff_le_toReal hne).mp ?_
    have hpos := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hφ
      (hP.integrable_of_lipschitzWith hφ) (hQ.integrable_of_lipschitzWith hφ)
    have hneg := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hφ.neg
      (hP.integrable_of_lipschitzWith hφ.neg) (hQ.integrable_of_lipschitzWith hφ.neg)
    simp only [Pi.neg_apply, integral_neg] at hneg
    rw [show -∫ x, φ x ∂P - -∫ x, φ x ∂Q = -(∫ x, φ x ∂P - ∫ x, φ x ∂Q) by ring] at hneg
    dsimp only [P, Q] at hpos hneg
    rw [empiricalKRDiscrepancy_def]
    rcases le_total 0 (∫ x, φ x ∂subsetEmpiricalMeasure X Finset.univ -
        ∫ x, φ x ∂subsetEmpiricalMeasure X K) with h0 | h0
    · simpa only [abs_of_nonneg h0] using hpos
    · simpa only [abs_of_nonpos h0] using hneg
  let S := empiricalKRDiscrepancy X K '' {φ : E → ℝ | LipschitzWith 1 φ}
  have h0_lip : LipschitzWith 1 (0 : E → ℝ) := (LipschitzWith.const 0).weaken zero_le_one
  have hS_ne : S.Nonempty := ⟨empiricalKRDiscrepancy X K 0, 0, h0_lip, rfl⟩
  have hS_bdd : BddAbove S := ⟨(TauCeti.wassersteinEDist 1 P Q).toReal,
    fun _ ⟨φ, hφ, h⟩ ↦ h ▸ hle φ hφ⟩
  refine le_antisymm (csSup_le hS_ne fun _ ⟨φ, hφ, h⟩ ↦ h ▸ hle φ hφ) ?_
  by_contra! hlt
  let r : ℝ := (sSup S + (TauCeti.wassersteinEDist 1 P Q).toReal) / 2
  have hS_nonneg : 0 ≤ sSup S := by
    have h0 : (0 : ℝ) ∈ S := ⟨0, h0_lip, by simp [empiricalKRDiscrepancy_def]⟩
    exact le_csSup hS_bdd h0
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hsr : sSup S < r := by dsimp only [r]; linarith
  have hr_lt : r < (TauCeti.wassersteinEDist 1 P Q).toReal := by dsimp only [r]; linarith
  have hW_lt : ENNReal.ofReal r < TauCeti.wassersteinEDist 1 P Q :=
    (ENNReal.ofReal_lt_iff_lt_toReal hr_pos.le hne).mpr hr_lt
  rw [TauCeti.wassersteinEDist_one_eq_iSup hP hQ, lt_iSup_iff] at hW_lt
  obtain ⟨φ, hφ_lt⟩ := hW_lt
  rw [lt_iSup_iff] at hφ_lt
  obtain ⟨hφ, hlt_real⟩ := hφ_lt
  have hr_lt_diff : r < ∫ x, φ x ∂P - ∫ x, φ x ∂Q :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr_pos.le).mp hlt_real
  have hmem : empiricalKRDiscrepancy X K φ ∈ S := ⟨φ, hφ, rfl⟩
  have hle_disc : r < empiricalKRDiscrepancy X K φ :=
    hr_lt_diff.trans_le (by rw [empiricalKRDiscrepancy_def]; exact le_abs_self _)
  exact (not_le_of_gt (hsr.trans hle_disc)) (le_csSup hS_bdd hmem)

private lemma subsetEmpiricalMeasure_closedBall_compl_eq_zero {d : ℕ} {ι : Type*}
    (X : ι → EuclideanSpace ℝ (Fin d)) (S : Finset ι) {R : ℝ}
    (hR : ∀ i ∈ S, X i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    (subsetEmpiricalMeasure X S) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0 := by
  have hae : ∀ᵐ y ∂(subsetEmpiricalMeasure X S),
      y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    rw [subsetEmpiricalMeasure_def, TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
      ae_finsetSum_measure_iff]
    intro s _
    rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero]
    right
    change (Measure.dirac (X s.1)) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0
    rw [Measure.dirac_apply' _ measurableSet_closedBall.compl, Set.indicator_of_notMem]
    simpa using hR s.1 s.2
  exact ae_iff.mp hae

/-- Exact `GroupSortNetwork.GS 2 d` characterization of empirical Wasserstein distance on
`EuclideanSpace ℝ (Fin d)`: taking the supremum of `empiricalKRDiscrepancy X K φ` over
`GroupSortNetwork.GS 2 d` equals `(W₁(ℙ_n, ℙ_K)).toReal`. -/
theorem sSup_empiricalKRDiscrepancy_eq_wasserstein_groupSort2 {d : ℕ} {ι : Type*} [Fintype ι]
    [Nonempty ι] (X : ι → EuclideanSpace ℝ (Fin d)) {K : Finset ι} (hK : K.Nonempty) :
    sSup (empiricalKRDiscrepancy X K '' GroupSortNetwork.GS 2 d) =
      (TauCeti.wassersteinEDist 1 (subsetEmpiricalMeasure X Finset.univ)
        (subsetEmpiricalMeasure X K)).toReal := by
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ ‖X i‖
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R
  have hB_cpt : IsCompact B := isCompact_closedBall 0 R
  have hmem : ∀ i : ι, X i ∈ B := fun i ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Finset.le_sup' (fun j : ι ↦ ‖X j‖) (Finset.mem_univ i)
  have : IsProbabilityMeasure (subsetEmpiricalMeasure X (Finset.univ : Finset ι)) :=
    isProbabilityMeasure_subsetEmpiricalMeasure X Finset.univ_nonempty
  have : IsProbabilityMeasure (subsetEmpiricalMeasure X K) :=
    isProbabilityMeasure_subsetEmpiricalMeasure X hK
  have hP := subsetEmpiricalMeasure_closedBall_compl_eq_zero X Finset.univ fun i _ ↦ hmem i
  have hQ := subsetEmpiricalMeasure_closedBall_compl_eq_zero X K fun i _ ↦ hmem i
  symm
  simpa [empiricalKRDiscrepancy_def] using
    GroupSortNetwork.wassersteinEDist_one_toReal_eq_sSup_abs_groupSort2 hB_cpt hP hQ

end KantorovichDiscrepancy

/-! ### 2. Committee Uncertainty and Penalized Acquisition Score -/

section AcquisitionScore

/-- Committee prediction uncertainty `s_h(x)`: empirical standard deviation of the committee
predictions `(hCom 0 x, ..., hCom (k - 1) x)`. -/
def committeeUncertainty {E : Type*} {k : ℕ} (hCom : Fin k → E → ℝ) (x : E) : ℝ :=
  ProbabilityTheory.sampleStdDev (fun j : Fin k ↦ hCom j x)

/-- Definitional equation for `committeeUncertainty`. -/
theorem committeeUncertainty_def {E : Type*} {k : ℕ} (hCom : Fin k → E → ℝ) (x : E) :
    committeeUncertainty hCom x = ProbabilityTheory.sampleStdDev (fun j : Fin k ↦ hCom j x) := by
  rfl

/-- `committeeUncertainty` is always nonnegative. -/
theorem committeeUncertainty_nonneg {E : Type*} {k : ℕ} (hCom : Fin k → E → ℝ) (x : E) :
    0 ≤ committeeUncertainty hCom x :=
  ProbabilityTheory.sampleStdDev_nonneg _

/-- Closed-form root-mean-square deviation formula for `committeeUncertainty`:
`√(k⁻¹ * ∑ j, (hCom j x - k⁻¹ * ∑ i, hCom i x) ^ 2)`. -/
theorem committeeUncertainty_eq_sqrt_avg_sq {E : Type*} {k : ℕ} (hCom : Fin k → E → ℝ) (x : E) :
    committeeUncertainty hCom x =
      Real.sqrt ((k : ℝ)⁻¹ *
        ∑ j : Fin k, (hCom j x - (k : ℝ)⁻¹ * ∑ i : Fin k, hCom i x) ^ 2) := by
  rw [committeeUncertainty_def, ProbabilityTheory.sampleStdDev_def,
    ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def,
    ProbabilityTheory.sampleMean_def]
  simp only [Fintype.card_fin, div_eq_inv_mul]

/-- Committee uncertainty vanishes at `x` iff all committee members agree at `x`. -/
theorem committeeUncertainty_eq_zero_iff {E : Type*} {k : ℕ} (hCom : Fin k → E → ℝ) (x : E) :
    committeeUncertainty hCom x = 0 ↔ ∀ i j : Fin k, hCom i x = hCom j x := by
  rw [committeeUncertainty_def, ProbabilityTheory.sampleStdDev_eq_zero_iff]

/-- Scaling the committee predictions by `c` scales `committeeUncertainty` by `|c|`. -/
theorem committeeUncertainty_const_mul {E : Type*} {k : ℕ} (c : ℝ) (hCom : Fin k → E → ℝ)
    (x : E) :
    committeeUncertainty (fun j y ↦ c * hCom j y) x = |c| * committeeUncertainty hCom x := by
  rw [committeeUncertainty_def, ProbabilityTheory.sampleStdDev_const_mul,
    committeeUncertainty_def]

/-- Average distance `(Fintype.card ι : ℝ)⁻¹ * ∑ i, dist (X i) x` from `x` to the sample pool
`X`. -/
def meanSampleDist {E ι : Type*} [PseudoMetricSpace E] [Fintype ι] (X : ι → E) (x : E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, dist (X i) x

/-- Definitional equation for `meanSampleDist`. -/
theorem meanSampleDist_def {E ι : Type*} [PseudoMetricSpace E] [Fintype ι] (X : ι → E) (x : E) :
    meanSampleDist X x = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, dist (X i) x := by rfl

/-- `meanSampleDist` is nonnegative. -/
theorem meanSampleDist_nonneg {E ι : Type*} [PseudoMetricSpace E] [Fintype ι] (X : ι → E)
    (x : E) :
    0 ≤ meanSampleDist X x :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)

/-- On seminormed spaces, `meanSampleDist` equals `n⁻¹ * ∑ i, ‖X i - x‖`. -/
theorem meanSampleDist_eq_avg_norm {E ι : Type*} [SeminormedAddCommGroup E] [Fintype ι]
    (X : ι → E) (x : E) :
    meanSampleDist X x = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖X i - x‖ := by
  simp only [meanSampleDist_def, dist_eq_norm]

/-- Outlier-penalized uncertainty score
`r(x) = committeeUncertainty hCom x / meanSampleDist X x ^ α`. -/
def penalizedUncertainty {E ι : Type*} [PseudoMetricSpace E] [Fintype ι]
    (X : ι → E) (alpha : ℝ) {k : ℕ} (hCom : Fin k → E → ℝ) (x : E) : ℝ :=
  committeeUncertainty hCom x / meanSampleDist X x ^ alpha

/-- Definitional equation for `penalizedUncertainty`. -/
theorem penalizedUncertainty_def {E ι : Type*} [PseudoMetricSpace E] [Fintype ι]
    (X : ι → E) (alpha : ℝ) {k : ℕ} (hCom : Fin k → E → ℝ) (x : E) :
    penalizedUncertainty X alpha hCom x =
      committeeUncertainty hCom x / meanSampleDist X x ^ alpha := by rfl

/-- `penalizedUncertainty` is nonnegative. -/
theorem penalizedUncertainty_nonneg {E ι : Type*} [PseudoMetricSpace E] [Fintype ι]
    (X : ι → E) (alpha : ℝ) {k : ℕ} (hCom : Fin k → E → ℝ) (x : E) :
    0 ≤ penalizedUncertainty X alpha hCom x :=
  div_nonneg (committeeUncertainty_nonneg hCom x)
    (Real.rpow_nonneg (meanSampleDist_nonneg X x) alpha)

/-- Scaling the committee predictions by `c` scales `penalizedUncertainty` by `|c|`. -/
theorem penalizedUncertainty_const_mul {E ι : Type*} [PseudoMetricSpace E] [Fintype ι]
    (X : ι → E) (alpha : ℝ) {k : ℕ} (c : ℝ) (hCom : Fin k → E → ℝ) (x : E) :
    penalizedUncertainty X alpha (fun j y ↦ c * hCom j y) x =
      |c| * penalizedUncertainty X alpha hCom x := by
  rw [penalizedUncertainty_def, committeeUncertainty_const_mul, mul_div_assoc,
    penalizedUncertainty_def]

/-- Outlier suppression: for `0 ≤ alpha`, if `0 < meanSampleDist X x₁ ≤ meanSampleDist X x₂` and
`committeeUncertainty hCom x₂ ≤ committeeUncertainty hCom x₁`, then
`penalizedUncertainty X alpha hCom x₂ ≤ penalizedUncertainty X alpha hCom x₁`. -/
theorem penalizedUncertainty_antitone_meanSampleDist {E ι : Type*} [PseudoMetricSpace E]
    [Fintype ι] (X : ι → E) {alpha : ℝ} (halpha : 0 ≤ alpha) {k : ℕ} (hCom : Fin k → E → ℝ)
    {x₁ x₂ : E} (hd1 : 0 < meanSampleDist X x₁)
    (hd : meanSampleDist X x₁ ≤ meanSampleDist X x₂)
    (hs : committeeUncertainty hCom x₂ ≤ committeeUncertainty hCom x₁) :
    penalizedUncertainty X alpha hCom x₂ ≤ penalizedUncertainty X alpha hCom x₁ := by
  rw [penalizedUncertainty_def, penalizedUncertainty_def]
  have hp1 : 0 < meanSampleDist X x₁ ^ alpha := Real.rpow_pos_of_pos hd1 alpha
  have hpow : meanSampleDist X x₁ ^ alpha ≤ meanSampleDist X x₂ ^ alpha :=
    Real.rpow_le_rpow hd1.le hd halpha
  exact div_le_div₀ (committeeUncertainty_nonneg hCom x₁) hs hp1 hpow

/-- Standardized WAR acquisition score `S(x) = r(x) / s_r + beta * (φ(x) / s_φ)`, where `s_r` and
`s_φ` are empirical standard deviations over the unlabeled pool `U`. -/
def acquisitionScore {E ι : Type*} [PseudoMetricSpace E] [Fintype ι]
    (X : ι → E) (U : Finset ι) (alpha beta : ℝ) {k : ℕ} (hCom : Fin k → E → ℝ)
    (φ : E → ℝ) (x : E) : ℝ :=
  let r := penalizedUncertainty X alpha hCom
  let sr := ProbabilityTheory.sampleStdDev (fun u : U ↦ r (X u.1))
  let sφ := ProbabilityTheory.sampleStdDev (fun u : U ↦ φ (X u.1))
  r x / sr + beta * (φ x / sφ)

/-- Definitional equation for `acquisitionScore`. -/
theorem acquisitionScore_def {E ι : Type*} [PseudoMetricSpace E] [Fintype ι]
    (X : ι → E) (U : Finset ι) (alpha beta : ℝ) {k : ℕ} (hCom : Fin k → E → ℝ)
    (φ : E → ℝ) (x : E) :
    acquisitionScore X U alpha beta hCom φ x =
      penalizedUncertainty X alpha hCom x /
        ProbabilityTheory.sampleStdDev (fun u : U ↦ penalizedUncertainty X alpha hCom (X u.1)) +
      beta * (φ x / ProbabilityTheory.sampleStdDev (fun u : U ↦ φ (X u.1))) := by rfl

/-- Single-fraction expansion of `acquisitionScore`:
`committeeUncertainty hCom x / (s_r * meanSampleDist X x ^ alpha) + beta * (φ x / s_φ)`. -/
theorem acquisitionScore_eq_expanded {E ι : Type*} [PseudoMetricSpace E] [Fintype ι]
    (X : ι → E) (U : Finset ι) (alpha beta : ℝ) {k : ℕ} (hCom : Fin k → E → ℝ)
    (φ : E → ℝ) (x : E) :
    acquisitionScore X U alpha beta hCom φ x =
      committeeUncertainty hCom x /
        (ProbabilityTheory.sampleStdDev
          (fun u : U ↦ penalizedUncertainty X alpha hCom (X u.1)) *
          meanSampleDist X x ^ alpha) +
      beta * (φ x / ProbabilityTheory.sampleStdDev (fun u : U ↦ φ (X u.1))) := by
  rw [acquisitionScore_def, penalizedUncertainty_def, div_div, mul_comm]

/-- Positive-scale invariance of `acquisitionScore` under rescaling the committee predictions by
`c > 0`. -/
theorem acquisitionScore_const_mul_hCom {E ι : Type*} [PseudoMetricSpace E] [Fintype ι]
    (X : ι → E) (U : Finset ι) (alpha beta : ℝ) {k : ℕ} {c : ℝ} (hc : 0 < c)
    (hCom : Fin k → E → ℝ) (φ : E → ℝ) (x : E) :
    acquisitionScore X U alpha beta (fun j y ↦ c * hCom j y) φ x =
      acquisitionScore X U alpha beta hCom φ x := by
  simp only [acquisitionScore_def, penalizedUncertainty_const_mul, abs_of_pos hc]
  rw [ProbabilityTheory.sampleStdDev_const_mul c
    (fun u : U ↦ penalizedUncertainty X alpha hCom (X u.1)), abs_of_pos hc,
    mul_div_mul_left _ _ hc.ne']

/-- Positive-scale invariance of `acquisitionScore` under rescaling the Kantorovich potential `φ`
by `c > 0`. -/
theorem acquisitionScore_const_mul_φ {E ι : Type*} [PseudoMetricSpace E] [Fintype ι]
    (X : ι → E) (U : Finset ι) (alpha beta : ℝ) {k : ℕ} (hCom : Fin k → E → ℝ)
    {c : ℝ} (hc : 0 < c) (φ : E → ℝ) (x : E) :
    acquisitionScore X U alpha beta hCom (fun y ↦ c * φ y) x =
      acquisitionScore X U alpha beta hCom φ x := by
  simp only [acquisitionScore_def]
  rw [ProbabilityTheory.sampleStdDev_const_mul c (fun u : U ↦ φ (X u.1)), abs_of_pos hc,
    mul_div_mul_left _ _ hc.ne']

/-- Outlier penalization monotonicity for `acquisitionScore`: when `0 ≤ alpha`, `0 ≤ beta`,
`0 < meanSampleDist X x₁ ≤ meanSampleDist X x₂`,
`committeeUncertainty hCom x₂ ≤ committeeUncertainty hCom x₁`, and `φ x₂ ≤ φ x₁`, the score
at `x₂` is at most that at `x₁`. -/
theorem acquisitionScore_mono_meanSampleDist {E ι : Type*} [PseudoMetricSpace E] [Fintype ι]
    (X : ι → E) (U : Finset ι) {alpha beta : ℝ} (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    {k : ℕ} (hCom : Fin k → E → ℝ) (φ : E → ℝ) {x₁ x₂ : E}
    (hd1 : 0 < meanSampleDist X x₁) (hd : meanSampleDist X x₁ ≤ meanSampleDist X x₂)
    (hs : committeeUncertainty hCom x₂ ≤ committeeUncertainty hCom x₁)
    (hφ : φ x₂ ≤ φ x₁) :
    acquisitionScore X U alpha beta hCom φ x₂ ≤
      acquisitionScore X U alpha beta hCom φ x₁ := by
  rw [acquisitionScore_def, acquisitionScore_def]
  refine add_le_add ?_ ?_
  · exact div_le_div_of_nonneg_right
      (penalizedUncertainty_antitone_meanSampleDist X halpha hCom hd1 hd hs)
      (ProbabilityTheory.sampleStdDev_nonneg _)
  · exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hφ (ProbabilityTheory.sampleStdDev_nonneg _)) hbeta

end AcquisitionScore

/-! ### 3. Greedy Batch Selection and Retraining Diversity -/

section AlgorithmOne

/-- Gradient-descent parameter update `θ - η • g`. -/
def gradDescentStep {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] (η : ℝ) (θ g : Θ) : Θ :=
  θ - η • g

/-- Definitional equation for `gradDescentStep`. -/
theorem gradDescentStep_def {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] (η : ℝ) (θ g : Θ) :
    gradDescentStep η θ g = θ - η • g := by rfl

/-- Gradient-ascent parameter update `θ + η • g`. -/
def gradAscentStep {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] (η : ℝ) (θ g : Θ) : Θ :=
  θ + η • g

/-- Definitional equation for `gradAscentStep`. -/
theorem gradAscentStep_def {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] (η : ℝ) (θ g : Θ) :
    gradAscentStep η θ g = θ + η • g := by rfl

/-- Deterministic argmax selector over a nonempty finite unlabeled pool `U`. -/
def warArgmax {ι : Type*} (score : ι → ℝ) (U : Finset ι) (hU : U.Nonempty) : ι :=
  (U.exists_max_image score hU).choose

/-- The point returned by `warArgmax` belongs to `U`. -/
theorem warArgmax_mem {ι : Type*} (score : ι → ℝ) (U : Finset ι) (hU : U.Nonempty) :
    warArgmax score U hU ∈ U :=
  (U.exists_max_image score hU).choose_spec.1

/-- The point returned by `warArgmax` maximizes `score` over `U`. -/
theorem warArgmax_spec {ι : Type*} (score : ι → ℝ) (U : Finset ι) (hU : U.Nonempty) :
    ∀ v ∈ U, score v ≤ score (warArgmax score U hU) :=
  (U.exists_max_image score hU).choose_spec.2

/-- One step of the inner greedy batch loop: given labeled pool `K` and current `(B, U)`,
updates the Kantorovich potential `trainPhi (K ∪ B)`, evaluates `acquisitionScore` over `U`,
adds the maximizer `u* ∈ U` to `B`, and removes `u*` from `U`. -/
def warQueryStep {E ι : Type*} [PseudoMetricSpace E] [Fintype ι] [DecidableEq ι]
    (X : ι → E) (alpha beta : ℝ) {k : ℕ} (hCom : Fin k → E → ℝ)
    (trainPhi : Finset ι → E → ℝ) (K : Finset ι) (p : Finset ι × Finset ι) :
    Finset ι × Finset ι :=
  if hU : p.2.Nonempty then
    let u := warArgmax
      (fun i ↦ acquisitionScore X p.2 alpha beta hCom (trainPhi (K ∪ p.1)) (X i)) p.2 hU
    (insert u p.1, p.2.erase u)
  else p

/-- Iterated `n_B`-step greedy batch selection using `acquisitionScore` and `(K ∪ B)`-updated
potentials `trainPhi`, returning the selected batch `B` and remaining unlabeled set `U'`. -/
def warBatchSelect {E ι : Type*} [PseudoMetricSpace E] [Fintype ι] [DecidableEq ι]
    (X : ι → E) (alpha beta : ℝ) {k : ℕ} (hCom : Fin k → E → ℝ)
    (trainPhi : Finset ι → E → ℝ) (K U : Finset ι) (nB : ℕ) : Finset ι × Finset ι :=
  Nat.iterate (warQueryStep X alpha beta hCom trainPhi K) nB (∅, U)

/-- Single-round batch update `(K ∪ B, U')` after training committee `trainH K` and selecting
batch `B` via `warBatchSelect`. -/
def warRoundUpdate {E ι : Type*} [PseudoMetricSpace E] [Fintype ι] [DecidableEq ι]
    (X : ι → E) (alpha beta : ℝ) {k : ℕ} (trainH : Finset ι → Fin k → E → ℝ)
    (trainPhi : Finset ι → E → ℝ) (K U : Finset ι) (nB : ℕ) : Finset ι × Finset ι :=
  let res := warBatchSelect X alpha beta (trainH K) trainPhi K U nB
  (K ∪ res.1, res.2)

/-- Step-zero identity for `warBatchSelect`. -/
@[simp] theorem warBatchSelect_zero {E ι : Type*} [PseudoMetricSpace E] [Fintype ι] [DecidableEq ι]
    (X : ι → E) (alpha beta : ℝ) {k : ℕ} (hCom : Fin k → E → ℝ)
    (trainPhi : Finset ι → E → ℝ) (K U : Finset ι) :
    warBatchSelect X alpha beta hCom trainPhi K U 0 = (∅, U) := by rfl

/-- Recurrence identity for `warBatchSelect`. -/
theorem warBatchSelect_succ {E ι : Type*} [PseudoMetricSpace E] [Fintype ι] [DecidableEq ι]
    (X : ι → E) (alpha beta : ℝ) {k : ℕ} (hCom : Fin k → E → ℝ)
    (trainPhi : Finset ι → E → ℝ) (K U : Finset ι) (nB : ℕ) :
    warBatchSelect X alpha beta hCom trainPhi K U (nB + 1) =
      warQueryStep X alpha beta hCom trainPhi K
        (warBatchSelect X alpha beta hCom trainPhi K U nB) :=
  Function.iterate_succ_apply' (warQueryStep X alpha beta hCom trainPhi K) nB (∅, U)

/-- Structural invariants of `warBatchSelect`: `B` and `U'` are disjoint, partition `U₀`,
remain disjoint from `K`, and satisfy exact cardinalities `|B| = min nB |U₀|` and
`|U'| = |U₀| - nB`. -/
theorem warBatchSelect_invariants {E ι : Type*} [PseudoMetricSpace E] [Fintype ι] [DecidableEq ι]
    (X : ι → E) (alpha beta : ℝ) {k : ℕ} (hCom : Fin k → E → ℝ)
    (trainPhi : Finset ι → E → ℝ) (K U₀ : Finset ι) (hKU : Disjoint K U₀) (nB : ℕ) :
    let res := warBatchSelect X alpha beta hCom trainPhi K U₀ nB
    Disjoint res.1 res.2 ∧ res.1 ∪ res.2 = U₀ ∧ Disjoint K res.1 ∧ Disjoint K res.2 ∧
      res.1.card = min nB U₀.card ∧ res.2.card = U₀.card - nB := by
  induction nB with
  | zero =>
    simp [warBatchSelect_zero, hKU]
  | succ n ih =>
    rcases ih with ⟨hBU, hBUeq, hKB, hKU', hBcard, hUcard⟩
    rw [warBatchSelect_succ, warQueryStep]
    by_cases hU : (warBatchSelect X alpha beta hCom trainPhi K U₀ n).2.Nonempty
    · simp only [dite_eq_left_of_eq_true (eq_true hU)]
      set res := warBatchSelect X alpha beta hCom trainPhi K U₀ n
      set u := warArgmax
        (fun i ↦ acquisitionScore X res.2 alpha beta hCom (trainPhi (K ∪ res.1)) (X i)) res.2 hU
      have huU : u ∈ res.2 := warArgmax_mem _ _ hU
      have huB : u ∉ res.1 := Finset.disjoint_right.1 hBU huU
      have huK : u ∉ K := Finset.disjoint_right.1 hKU' huU
      have hdisj : Disjoint (insert u res.1) (res.2.erase u) := by
        rw [Finset.disjoint_insert_left]
        exact ⟨Finset.notMem_erase u res.2, hBU.mono_right (Finset.erase_subset u res.2)⟩
      have hunion : insert u res.1 ∪ res.2.erase u = U₀ := by
        rw [Finset.insert_union, ← Finset.union_insert, Finset.insert_erase huU, hBUeq]
      have hKB' : Disjoint K (insert u res.1) := Finset.disjoint_insert_right.2 ⟨huK, hKB⟩
      have hKU'' : Disjoint K (res.2.erase u) := hKU'.mono_right (Finset.erase_subset u res.2)
      have hpos : 0 < res.2.card := hU.card_pos
      have hn_lt : n < U₀.card := by omega
      have hBcard' : (insert u res.1).card = min (n + 1) U₀.card := by
        rw [Finset.card_insert_of_notMem huB, hBcard]; omega
      have hUcard' : (res.2.erase u).card = U₀.card - (n + 1) := by
        rw [Finset.card_erase_of_mem huU, hUcard]; omega
      exact ⟨hdisj, hunion, hKB', hKU'', hBcard', hUcard'⟩
    · simp only [dite_eq_right_of_eq_false (eq_false hU)]
      rw [Finset.not_nonempty_iff_eq_empty] at hU
      have hU0 : (warBatchSelect X alpha beta hCom trainPhi K U₀ n).2.card = 0 := by
        rw [hU, Finset.card_empty]
      have hn_ge : U₀.card ≤ n := by omega
      refine ⟨hBU, hBUeq, hKB, hKU', ?_, ?_⟩
      · rw [hBcard]; omega
      · rw [hUcard]; omega

/-- Pool partition invariant (`K ∪ B ∪ U' = Finset.univ`) when `K` and `U₀` partition
`Finset.univ`. -/
theorem warBatchSelect_partition_univ {E ι : Type*} [PseudoMetricSpace E] [Fintype ι]
    [DecidableEq ι] (X : ι → E) (alpha beta : ℝ) {k : ℕ} (hCom : Fin k → E → ℝ)
    (trainPhi : Finset ι → E → ℝ) {K U₀ : Finset ι}
    (hKU : Disjoint K U₀) (hpart : K ∪ U₀ = Finset.univ) (nB : ℕ) :
    let res := warBatchSelect X alpha beta hCom trainPhi K U₀ nB
    K ∪ res.1 ∪ res.2 = Finset.univ := by
  have hinv := warBatchSelect_invariants X alpha beta hCom trainPhi K U₀ hKU nB
  dsimp only at hinv ⊢
  rw [Finset.union_assoc, hinv.2.1, hpart]

/-- Exact cardinality of the selected batch: `|B| = min nB |U₀|`. -/
theorem warBatchSelect_card {E ι : Type*} [PseudoMetricSpace E] [Fintype ι] [DecidableEq ι]
    (X : ι → E) (alpha beta : ℝ) {k : ℕ} (hCom : Fin k → E → ℝ)
    (trainPhi : Finset ι → E → ℝ) (K U₀ : Finset ι) (hKU : Disjoint K U₀) (nB : ℕ) :
    (warBatchSelect X alpha beta hCom trainPhi K U₀ nB).1.card = min nB U₀.card :=
  (warBatchSelect_invariants X alpha beta hCom trainPhi K U₀ hKU nB).2.2.2.2.1

/-- `warBatchSelect` remaining pool satisfies `U' = U₀ \ B`. -/
theorem warBatchSelect_snd_eq_sdiff {E ι : Type*} [PseudoMetricSpace E] [Fintype ι]
    [DecidableEq ι] (X : ι → E) (alpha beta : ℝ) {k : ℕ} (hCom : Fin k → E → ℝ)
    (trainPhi : Finset ι → E → ℝ) (K U₀ : Finset ι) (hKU : Disjoint K U₀) (nB : ℕ) :
    (warBatchSelect X alpha beta hCom trainPhi K U₀ nB).2 =
      U₀ \ (warBatchSelect X alpha beta hCom trainPhi K U₀ nB).1 := by
  have hinv := warBatchSelect_invariants X alpha beta hCom trainPhi K U₀ hKU nB
  have hsub : (warBatchSelect X alpha beta hCom trainPhi K U₀ nB).2 =
      ((warBatchSelect X alpha beta hCom trainPhi K U₀ nB).1 ∪
        (warBatchSelect X alpha beta hCom trainPhi K U₀ nB).2) \
        (warBatchSelect X alpha beta hCom trainPhi K U₀ nB).1 :=
    (Finset.union_sdiff_cancel_left hinv.1).symm
  rwa [hinv.2.1] at hsub

/-- Argmax optimality at every active selection step `m < min nB |U₀|` of `warBatchSelect` with
respect to `acquisitionScore` using the `(K ∪ cur.1)`-retrained potential `trainPhi`. -/
theorem warBatchSelect_step_argmax {E ι : Type*} [PseudoMetricSpace E] [Fintype ι] [DecidableEq ι]
    (X : ι → E) (alpha beta : ℝ) {k : ℕ} (hCom : Fin k → E → ℝ)
    (trainPhi : Finset ι → E → ℝ) (K U₀ : Finset ι) (hKU : Disjoint K U₀)
    {nB m : ℕ} (hm : m < min nB U₀.card) :
    let cur := warBatchSelect X alpha beta hCom trainPhi K U₀ m
    let next := warBatchSelect X alpha beta hCom trainPhi K U₀ (m + 1)
    ∃ u ∈ cur.2,
      next = (insert u cur.1, cur.2.erase u) ∧
      ∀ v ∈ cur.2,
        acquisitionScore X cur.2 alpha beta hCom (trainPhi (K ∪ cur.1)) (X v) ≤
          acquisitionScore X cur.2 alpha beta hCom (trainPhi (K ∪ cur.1)) (X u) := by
  have hinv := warBatchSelect_invariants X alpha beta hCom trainPhi K U₀ hKU m
  have hmU : m < U₀.card := lt_of_lt_of_le hm (min_le_right _ _)
  have hcard : 0 < (warBatchSelect X alpha beta hCom trainPhi K U₀ m).2.card := by
    rw [hinv.2.2.2.2.2]; exact Nat.sub_pos_of_lt hmU
  have hne : (warBatchSelect X alpha beta hCom trainPhi K U₀ m).2.Nonempty :=
    Finset.card_pos.mp hcard
  set cur := warBatchSelect X alpha beta hCom trainPhi K U₀ m
  refine ⟨warArgmax
    (fun i ↦ acquisitionScore X cur.2 alpha beta hCom (trainPhi (K ∪ cur.1)) (X i)) cur.2 hne,
    warArgmax_mem _ _ hne, ?_, warArgmax_spec _ _ hne⟩
  rw [warBatchSelect_succ, warQueryStep, dite_eq_left_of_eq_true (eq_true hne)]

/-- Pool-partition invariants of `warRoundUpdate`. -/
theorem warRoundUpdate_invariants {E ι : Type*} [PseudoMetricSpace E] [Fintype ι] [DecidableEq ι]
    (X : ι → E) (alpha beta : ℝ) {k : ℕ} (trainH : Finset ι → Fin k → E → ℝ)
    (trainPhi : Finset ι → E → ℝ) (K U₀ : Finset ι) (hKU : Disjoint K U₀) (nB : ℕ) :
    let res := warRoundUpdate X alpha beta trainH trainPhi K U₀ nB
    Disjoint res.1 res.2 ∧ res.1 ∪ res.2 = K ∪ U₀ ∧ K ⊆ res.1 ∧
      res.1.card = K.card + min nB U₀.card := by
  have hinv := warBatchSelect_invariants X alpha beta (trainH K) trainPhi K U₀ hKU nB
  dsimp only [warRoundUpdate] at hinv ⊢
  refine ⟨Finset.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_, ?_, Finset.subset_union_left, ?_⟩
  · rcases Finset.mem_union.1 hx₁ with hxK | hxB
    · exact Finset.disjoint_left.1 hinv.2.2.2.1 hxK hx₂
    · exact Finset.disjoint_left.1 hinv.1 hxB hx₂
  · rw [Finset.union_assoc, hinv.2.1]
  · rw [Finset.card_union_of_disjoint hinv.2.2.1, hinv.2.2.2.2.1]

/-- When `K ∪ B = Finset.univ`, the empirical `1`-Wasserstein discrepancy between `ℙ_n` and
`ℙ_{K ∪ B}` vanishes identically. -/
theorem wassersteinEDist_subsetEmpiricalMeasure_univ {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (X : ι → E) {K B : Finset ι} (huniv : K ∪ B = Finset.univ) :
    TauCeti.wassersteinEDist 1 (subsetEmpiricalMeasure X Finset.univ)
        (subsetEmpiricalMeasure X (K ∪ B)) = 0 ∧
      (TauCeti.wassersteinEDist 1 (subsetEmpiricalMeasure X Finset.univ)
        (subsetEmpiricalMeasure X (K ∪ B))).toReal = 0 := by
  rw [huniv, TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist]
  simp

private lemma lipschitzWith_abs_coord0 :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) := by
  refine LipschitzWith.mk_one fun x y ↦ ?_
  rw [Real.dist_eq]
  calc |(|x 0|) - (|y 0|)| ≤ |x 0 - y 0| := abs_abs_sub_abs_le (x 0) (y 0)
    _ = ‖(x - y) 0‖ := by rw [Real.norm_eq_abs, PiLp.sub_apply]
    _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0
    _ = dist x y := (dist_eq_norm x y).symm

private lemma lipschitzWith_neg_coord0 :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x 0) := by
  refine LipschitzWith.mk_one fun x y ↦ ?_
  rw [Real.dist_eq]
  calc |-x 0 - -y 0| = |x 0 - y 0| := by rw [show -x 0 - -y 0 = -(x 0 - y 0) by ring, abs_neg]
    _ = ‖(x - y) 0‖ := by rw [Real.norm_eq_abs, PiLp.sub_apply]
    _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0
    _ = dist x y := (dist_eq_norm x y).symm

private lemma abs_coord0_mem_GS :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) ∈ GroupSortNetwork.GS 2 2 := by
  let W₁ : Matrix (Fin (2 * 1)) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j.1 = 0 then (if i.1 = 0 then 1 else -1) else 0
  let W₂ : Matrix (Fin 1) (Fin (2 * 1)) ℝ := Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 0
  let net : GroupSortNetwork.GroupSortNet 2 2 1 :=
    GroupSortNetwork.GroupSortNet.layer W₁ 0 (GroupSortNetwork.GroupSortNet.affine W₂ 0)
  refine GroupSortNetwork.mem_GS_iff.2 ⟨1, zero_lt_one, net, ?_, funext fun x ↦ ?_⟩
  · rw [GroupSortNetwork.GroupSortNet.isNormBounded_layer,
      GroupSortNetwork.GroupSortNet.isInnerNormBounded_affine,
      Matrix.maxRowEuclideanNorm_le_iff _ zero_le_one, Matrix.maxRowL1Norm_le_iff]
    refine ⟨fun i ↦ ?_, by simp, ⟨zero_le_one, fun i ↦ ?_⟩, by simp⟩
    · fin_cases i <;> simp [W₁]
    · fin_cases i; simp [W₂, Matrix.rowL1Norm_def, Fin.sum_univ_two]
  · have h0 : (Matrix.mulVec W₁ x.ofLp) ⟨0, by decide⟩ = x 0 := by
      simp [W₁, Matrix.mulVec, dotProduct]
    have h1 : (Matrix.mulVec W₁ x.ofLp) ⟨1, by decide⟩ = -x 0 := by
      simp [W₁, Matrix.mulVec, dotProduct]
    have hs : GroupSortNetwork.groupSort 2 (Matrix.mulVec W₁ x.ofLp) 0 = |x 0| := by
      conv_lhs =>
        rw [show (0 : Fin (2 * 1)) = ⟨2 * 0, by decide⟩ from rfl,
          GroupSortNetwork.groupSort_two_even _ 0 Nat.zero_lt_one]
      rw [h0, h1, ← abs_eq_max_neg]
    have hev : net.evalEuclidean x =
        (Matrix.mulVec W₂ (GroupSortNetwork.groupSort 2 (Matrix.mulVec W₁ x.ofLp))) 0 := by
      simp [net]
    rw [hev, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [W₂, hs]

private lemma neg_coord0_mem_GS :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x 0) ∈ GroupSortNetwork.GS 2 2 := by
  let W₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j.1 = 0 then -1 else 0
  let net : GroupSortNetwork.GroupSortNet 2 2 1 := GroupSortNetwork.GroupSortNet.affine W₁ 0
  refine GroupSortNetwork.mem_GS_iff.2 ⟨1, zero_lt_one, net, ?_, funext fun x ↦ ?_⟩
  · rw [GroupSortNetwork.GroupSortNet.isNormBounded_affine,
      Matrix.maxRowEuclideanNorm_le_iff _ zero_le_one]
    refine ⟨fun i ↦ ?_, by simp⟩
    fin_cases i; simp [W₁]
  · rw [GroupSortNetwork.GroupSortNet.evalEuclidean_apply,
      GroupSortNetwork.GroupSortNet.eval_affine]
    simp [W₁, Matrix.mulVec, dotProduct]

private lemma dist_toLp2 (a₁ b₁ a₂ b₂ : ℝ) :
    dist (WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![a₂, b₂]) =
      Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs]

private lemma abs_sub_le_of_lip_toLp2 {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : LipschitzWith 1 φ)
    {x y : EuclideanSpace ℝ (Fin 2)} {a b c : ℝ} (hx : x = WithLp.toLp 2 ![a, 0])
    (hy : y = WithLp.toLp 2 ![b, 0]) (hc : |a - b| ≤ c) :
    |φ x - φ y| ≤ c := by
  have h : |φ x - φ y| ≤ dist x y := by
    simpa [Real.dist_eq] using hφ.dist_le_mul x y
  have hd : dist x y = |a - b| := by
    rw [hx, hy, dist_toLp2]
    simp [Real.sqrt_sq_eq_abs]
  exact h.trans (hd ▸ hc)

private lemma argmax_fin5_eq {score : Fin 5 → ℝ} {U : Finset (Fin 5)} (hU : U.Nonempty)
    {u : Fin 5} (hu : u ∈ U) (hstrict : ∀ v ∈ U, v ≠ u → score v < score u) :
    warArgmax score U hU = u := by
  by_contra hne
  exact (not_le_of_gt (hstrict _ (warArgmax_mem score U hU) hne))
    (warArgmax_spec score U hU u hu)

/-- Retraining diversity witness: on a `5`-point two-cluster dataset in `EuclideanSpace ℝ (Fin 2)`
with labeled origin `K = {0}` and clusters `{1, 2}` (`(10, 0), (9, 0)`) and `{3, 4}`
(`(-8, 0), (-7, 0)`), the `GroupSortNetwork.GS 2 2` potentials `φ₀(x) = |x 0|` and `φ₁(x) = -x 0`
attain the exact empirical `1`-Wasserstein distance on `{0}` and `{0, 1}` respectively. Selecting
a batch of size `2` with `φ₀` frozen collapses to the single cluster `{1, 2}` (`dist = 1`),
whereas retraining `φ` after step `1` selects the diverse batch `{1, 3}` (`dist = 18`) and
achieves strictly smaller empirical Wasserstein error `W₁(ℙ_n, ℙ_{K∪B})`. -/
theorem war_retrained_diversity_vs_frozen :
    let X : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![10, 0], WithLp.toLp 2 ![9, 0],
        WithLp.toLp 2 ![-8, 0], WithLp.toLp 2 ![-7, 0]]
    let K : Finset (Fin 5) := {0}
    let U₀ : Finset (Fin 5) := Finset.univ \ K
    let hCom : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let phi0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x 0|
    let phi1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -x 0
    let trainPhi : Finset (Fin 5) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun S ↦ if (1 : Fin 5) ∈ S then phi1 else phi0
    let Bfrozen := (warBatchSelect X 0 1 hCom (fun _ ↦ phi0) K U₀ 2).1
    let Bretrained := (warBatchSelect X 0 1 hCom trainPhi K U₀ 2).1
    phi0 ∈ GroupSortNetwork.GS 2 2 ∧ phi1 ∈ GroupSortNetwork.GS 2 2 ∧
      empiricalKRDiscrepancy X {0} phi0 =
        (TauCeti.wassersteinEDist 1 (subsetEmpiricalMeasure X Finset.univ)
          (subsetEmpiricalMeasure X ({0} : Finset (Fin 5)))).toReal ∧
      empiricalKRDiscrepancy X {0, 1} phi1 =
        (TauCeti.wassersteinEDist 1 (subsetEmpiricalMeasure X Finset.univ)
          (subsetEmpiricalMeasure X ({0, 1} : Finset (Fin 5)))).toReal ∧
      Bfrozen = {1, 2} ∧ Bretrained = {1, 3} ∧
      dist (X 1) (X 2) = 1 ∧ dist (X 1) (X 3) = 18 ∧
      (TauCeti.wassersteinEDist 1 (subsetEmpiricalMeasure X Finset.univ)
        (subsetEmpiricalMeasure X (K ∪ Bretrained))).toReal <
      (TauCeti.wassersteinEDist 1 (subsetEmpiricalMeasure X Finset.univ)
        (subsetEmpiricalMeasure X (K ∪ Bfrozen))).toReal := by
  intro X K U₀ hCom phi0 phi1 trainPhi Bfrozen Bretrained
  have hX0 : X 0 = WithLp.toLp 2 ![0, 0] := rfl
  have hX1 : X 1 = WithLp.toLp 2 ![10, 0] := rfl
  have hX2 : X 2 = WithLp.toLp 2 ![9, 0] := rfl
  have hX3 : X 3 = WithLp.toLp 2 ![-8, 0] := rfl
  have hX4 : X 4 = WithLp.toLp 2 ![-7, 0] := rfl
  have hbd0 : ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, LipschitzWith 1 φ →
      empiricalKRDiscrepancy X {0} φ ≤ 34 / 5 := by
    intro φ hφ
    rw [empiricalKRDiscrepancy_eq_abs_avg_sub_of_lipschitz X {0} hφ]
    simp only [Fintype.card_fin, Fin.sum_univ_five, Finset.sum_singleton, Finset.card_singleton,
      Nat.cast_ofNat, Nat.cast_one]
    have h01 := abs_sub_le_of_lip_toLp2 hφ hX1 hX0 (c := 10) (by norm_num)
    have h02 := abs_sub_le_of_lip_toLp2 hφ hX2 hX0 (c := 9) (by norm_num)
    have h03 := abs_sub_le_of_lip_toLp2 hφ hX3 hX0 (c := 8) (by norm_num)
    have h04 := abs_sub_le_of_lip_toLp2 hφ hX4 hX0 (c := 7) (by norm_num)
    have heq : (5 : ℝ)⁻¹ * (φ (X 0) + φ (X 1) + φ (X 2) + φ (X 3) + φ (X 4)) -
        (1 : ℝ)⁻¹ * φ (X 0) =
        (5 : ℝ)⁻¹ * ((φ (X 1) - φ (X 0)) + (φ (X 2) - φ (X 0)) + (φ (X 3) - φ (X 0)) +
          (φ (X 4) - φ (X 0))) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num)]
    linarith [abs_add_le ((φ (X 1) - φ (X 0)) + (φ (X 2) - φ (X 0)) + (φ (X 3) - φ (X 0)))
        (φ (X 4) - φ (X 0)),
      abs_add_le ((φ (X 1) - φ (X 0)) + (φ (X 2) - φ (X 0))) (φ (X 3) - φ (X 0)),
      abs_add_le (φ (X 1) - φ (X 0)) (φ (X 2) - φ (X 0))]
  have hW0_eq : empiricalKRDiscrepancy X {0} phi0 = 34 / 5 := by
    rw [empiricalKRDiscrepancy_eq_abs_avg_sub_of_lipschitz X {0} lipschitzWith_abs_coord0]
    simp only [Fintype.card_fin, Fin.sum_univ_five, Finset.sum_singleton, Finset.card_singleton]
    simp [X]; norm_num
  have hW0_KR : empiricalKRDiscrepancy X {0} phi0 =
      (TauCeti.wassersteinEDist 1 (subsetEmpiricalMeasure X Finset.univ)
        (subsetEmpiricalMeasure X ({0} : Finset (Fin 5)))).toReal := by
    rw [← sSup_empiricalKRDiscrepancy_eq_wasserstein X (Finset.singleton_nonempty 0)]
    refine le_antisymm
      (le_csSup ⟨34 / 5, fun _ ⟨φ, hφ, h⟩ ↦ h ▸ hbd0 φ hφ⟩ ⟨phi0, lipschitzWith_abs_coord0, rfl⟩)
      (csSup_le ⟨_, phi0, lipschitzWith_abs_coord0, rfl⟩
        fun _ ⟨φ, hφ, h⟩ ↦ h ▸ hW0_eq ▸ hbd0 φ hφ)
  have hbd01 : ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, LipschitzWith 1 φ →
      empiricalKRDiscrepancy X {0, 1} φ ≤ 21 / 5 := by
    intro φ hφ
    rw [empiricalKRDiscrepancy_eq_abs_avg_sub_of_lipschitz X {0, 1} hφ]
    simp only [Fintype.card_fin, Fin.sum_univ_five]
    rw [Finset.sum_pair (by decide), Finset.card_pair (by decide)]
    have h30 := abs_sub_le_of_lip_toLp2 hφ hX3 hX0 (c := 8) (by norm_num)
    have h40 := abs_sub_le_of_lip_toLp2 hφ hX4 hX0 (c := 7) (by norm_num)
    have h01' := abs_sub_le_of_lip_toLp2 hφ hX0 hX1 (c := 10) (by norm_num)
    have h21 := abs_sub_le_of_lip_toLp2 hφ hX2 hX1 (c := 1) (by norm_num)
    have heq : ((5 : ℕ) : ℝ)⁻¹ * (φ (X 0) + φ (X 1) + φ (X 2) + φ (X 3) + φ (X 4)) -
        ((2 : ℕ) : ℝ)⁻¹ * (φ (X 0) + φ (X 1)) =
        (10 : ℝ)⁻¹ * (2 * (φ (X 3) - φ (X 0)) + 2 * (φ (X 4) - φ (X 0)) +
          (φ (X 0) - φ (X 1)) + 2 * (φ (X 2) - φ (X 1))) := by norm_num; ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num)]
    have ht1 := abs_add_le (2 * (φ (X 3) - φ (X 0)) + 2 * (φ (X 4) - φ (X 0)) +
      (φ (X 0) - φ (X 1))) (2 * (φ (X 2) - φ (X 1)))
    have ht2 := abs_add_le (2 * (φ (X 3) - φ (X 0)) + 2 * (φ (X 4) - φ (X 0)))
      (φ (X 0) - φ (X 1))
    have ht3 := abs_add_le (2 * (φ (X 3) - φ (X 0))) (2 * (φ (X 4) - φ (X 0)))
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht1 ht2 ht3
    linarith
  have hS01_ne : ({0, 1} : Finset (Fin 5)).Nonempty := Finset.insert_nonempty 0 {1}
  have hW1_eq : empiricalKRDiscrepancy X {0, 1} phi1 = 21 / 5 := by
    rw [empiricalKRDiscrepancy_eq_abs_avg_sub_of_lipschitz X {0, 1} lipschitzWith_neg_coord0]
    simp only [Fintype.card_fin, Fin.sum_univ_five]
    rw [Finset.sum_pair (by decide), Finset.card_pair (by decide)]
    simp [X]; norm_num
  have hW1_KR : empiricalKRDiscrepancy X {0, 1} phi1 =
      (TauCeti.wassersteinEDist 1 (subsetEmpiricalMeasure X Finset.univ)
        (subsetEmpiricalMeasure X ({0, 1} : Finset (Fin 5)))).toReal := by
    rw [← sSup_empiricalKRDiscrepancy_eq_wasserstein X hS01_ne]
    refine le_antisymm
      (le_csSup ⟨21 / 5, fun _ ⟨φ, hφ, h⟩ ↦ h ▸ hbd01 φ hφ⟩ ⟨phi1, lipschitzWith_neg_coord0, rfl⟩)
      (csSup_le ⟨_, phi1, lipschitzWith_neg_coord0, rfl⟩
        fun _ ⟨φ, hφ, h⟩ ↦ h ▸ hW1_eq ▸ hbd01 φ hφ)
  have hscore_eq : ∀ U φ i, acquisitionScore X U 0 1 hCom φ (X i) =
      φ (X i) / ProbabilityTheory.sampleStdDev (fun u : U ↦ φ (X u.1)) := by
    intro U φ i
    have hr : ∀ x, penalizedUncertainty X 0 hCom x = 0 := fun x ↦ by
      rw [penalizedUncertainty_def, committeeUncertainty_def,
        (ProbabilityTheory.sampleStdDev_eq_zero_iff _).2 (fun _ _ ↦ rfl), zero_div]
    simp [acquisitionScore_def, hr]
  have hsφ_abs_U0 : 0 < ProbabilityTheory.sampleStdDev (fun u : U₀ ↦ phi0 (X u.1)) := by
    rw [ProbabilityTheory.sampleStdDev_pos_iff]
    refine ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ?_⟩
    simp [X, phi0]
  have hstep1_frozen : warBatchSelect X 0 1 hCom (fun _ ↦ phi0) K U₀ 1 = ({1}, U₀.erase 1) := by
    rw [warBatchSelect_succ, warBatchSelect_zero, warQueryStep,
      dite_eq_left_of_eq_true (eq_true (by decide))]
    have harg : warArgmax
        (fun i ↦ acquisitionScore X U₀ 0 1 hCom phi0 (X i)) U₀ (by decide) = 1 := by
      refine argmax_fin5_eq (by decide) (by decide) fun v hv hne ↦ ?_
      simp only [hscore_eq]
      refine div_lt_div_of_pos_right ?_ hsφ_abs_U0
      fin_cases v <;> simp_all [U₀, K, X, phi0] <;> norm_num
    rw [harg]; rfl
  have hsφ_abs_U1 :
      0 < ProbabilityTheory.sampleStdDev (fun u : (U₀.erase 1) ↦ phi0 (X u.1)) := by
    rw [ProbabilityTheory.sampleStdDev_pos_iff]
    refine ⟨⟨2, by decide⟩, ⟨3, by decide⟩, ?_⟩
    simp [X, phi0]
  have hstep2_frozen : Bfrozen = {1, 2} := by
    change (warBatchSelect X 0 1 hCom (fun _ ↦ phi0) K U₀ 2).1 = {1, 2}
    rw [warBatchSelect_succ, hstep1_frozen, warQueryStep,
      dite_eq_left_of_eq_true (eq_true (by decide))]
    have harg : warArgmax
        (fun i ↦ acquisitionScore X (U₀.erase 1) 0 1 hCom phi0 (X i))
        (U₀.erase 1) (by decide) = 2 := by
      refine argmax_fin5_eq (by decide) (by decide) fun v hv hne ↦ ?_
      simp only [hscore_eq]
      refine div_lt_div_of_pos_right ?_ hsφ_abs_U1
      fin_cases v <;> simp_all [U₀, K, X, phi0] <;> norm_num
    rw [harg]
    ext i; fin_cases i <;> decide
  have hstep1_ret : warBatchSelect X 0 1 hCom trainPhi K U₀ 1 = ({1}, U₀.erase 1) := by
    rw [warBatchSelect_succ, warBatchSelect_zero, warQueryStep,
      dite_eq_left_of_eq_true (eq_true (by decide))]
    have h1not : (1 : Fin 5) ∉ K ∪ ∅ := by decide
    have harg : warArgmax
        (fun i ↦ acquisitionScore X U₀ 0 1 hCom (trainPhi (K ∪ ∅)) (X i)) U₀ (by decide) = 1 := by
      refine argmax_fin5_eq (by decide) (by decide) fun v hv hne ↦ ?_
      dsimp only [trainPhi]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1not), hscore_eq, hscore_eq]
      refine div_lt_div_of_pos_right ?_ hsφ_abs_U0
      fin_cases v <;> simp_all [U₀, K, X, phi0] <;> norm_num
    rw [harg]; rfl
  have hsφ_neg_U1 :
      0 < ProbabilityTheory.sampleStdDev (fun u : (U₀.erase 1) ↦ phi1 (X u.1)) := by
    rw [ProbabilityTheory.sampleStdDev_pos_iff]
    refine ⟨⟨2, by decide⟩, ⟨3, by decide⟩, ?_⟩
    simp [X, phi1]; norm_num
  have hstep2_ret : Bretrained = {1, 3} := by
    change (warBatchSelect X 0 1 hCom trainPhi K U₀ 2).1 = {1, 3}
    rw [warBatchSelect_succ, hstep1_ret, warQueryStep,
      dite_eq_left_of_eq_true (eq_true (by decide))]
    have h1in : (1 : Fin 5) ∈ K ∪ ({1} : Finset (Fin 5)) := by decide
    have harg : warArgmax
        (fun i ↦ acquisitionScore X (U₀.erase 1) 0 1 hCom (trainPhi (K ∪ {1})) (X i))
        (U₀.erase 1) (by decide) = 3 := by
      refine argmax_fin5_eq (by decide) (by decide) fun v hv hne ↦ ?_
      dsimp only [trainPhi]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1in h), hscore_eq, hscore_eq]
      refine div_lt_div_of_pos_right ?_ hsφ_neg_U1
      fin_cases v <;> simp_all [U₀, K, X, phi1] <;> norm_num
    rw [harg]
    ext i; fin_cases i <;> decide
  have hd12 : dist (X 1) (X 2) = 1 := by simp [hX1, hX2, dist_toLp2]; norm_num
  have hd13 : dist (X 1) (X 3) = 18 := by
    rw [hX1, hX3, dist_toLp2]
    norm_num
    rw [show (324 : ℝ) = 18 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hKB_ret : K ∪ Bretrained = {0, 1, 3} := by
    rw [hstep2_ret]; ext i; fin_cases i <;> decide
  have hKB_froz : K ∪ Bfrozen = {0, 1, 2} := by
    rw [hstep2_frozen]; ext i; fin_cases i <;> decide
  have hW_ret_le : (TauCeti.wassersteinEDist 1 (subsetEmpiricalMeasure X Finset.univ)
      (subsetEmpiricalMeasure X (K ∪ Bretrained))).toReal ≤ 4 / 3 := by
    rw [hKB_ret, ← sSup_empiricalKRDiscrepancy_eq_wasserstein X (by decide)]
    refine csSup_le ⟨_, phi0, lipschitzWith_abs_coord0, rfl⟩ ?_
    rintro _ ⟨φ, hφ, rfl⟩
    rw [empiricalKRDiscrepancy_eq_abs_avg_sub_of_lipschitz X {0, 1, 3} hφ]
    have hsum013 : ∑ i ∈ ({0, 1, 3} : Finset (Fin 5)), φ (X i) =
        φ (X 0) + φ (X 1) + φ (X 3) := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        add_assoc]
    have hcard013 : ({0, 1, 3} : Finset (Fin 5)).card = 3 := by decide
    rw [Fintype.card_fin, Fin.sum_univ_five, hsum013, hcard013]
    simp only [Nat.cast_ofNat]
    have h34 := abs_sub_le_of_lip_toLp2 hφ hX4 hX3 (c := 1) (by norm_num)
    have h40 := abs_sub_le_of_lip_toLp2 hφ hX4 hX0 (c := 7) (by norm_num)
    have h20 := abs_sub_le_of_lip_toLp2 hφ hX2 hX0 (c := 9) (by norm_num)
    have h21 := abs_sub_le_of_lip_toLp2 hφ hX2 hX1 (c := 1) (by norm_num)
    have heq : (5 : ℝ)⁻¹ * (φ (X 0) + φ (X 1) + φ (X 2) + φ (X 3) + φ (X 4)) -
        (3 : ℝ)⁻¹ * (φ (X 0) + φ (X 1) + φ (X 3)) =
        (15 : ℝ)⁻¹ * (2 * (φ (X 4) - φ (X 3)) + (φ (X 4) - φ (X 0)) +
          (φ (X 2) - φ (X 0)) + 2 * (φ (X 2) - φ (X 1))) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num)]
    have ht1 := abs_add_le (2 * (φ (X 4) - φ (X 3)) + (φ (X 4) - φ (X 0)) +
      (φ (X 2) - φ (X 0))) (2 * (φ (X 2) - φ (X 1)))
    have ht2 := abs_add_le (2 * (φ (X 4) - φ (X 3)) + (φ (X 4) - φ (X 0)))
      (φ (X 2) - φ (X 0))
    have ht3 := abs_add_le (2 * (φ (X 4) - φ (X 3))) (φ (X 4) - φ (X 0))
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht1 ht3
    linarith
  have hW_froz_ge : 83 / 15 ≤ (TauCeti.wassersteinEDist 1 (subsetEmpiricalMeasure X Finset.univ)
      (subsetEmpiricalMeasure X (K ∪ Bfrozen))).toReal := by
    rw [hKB_froz, ← sSup_empiricalKRDiscrepancy_eq_wasserstein X (by decide)]
    have hbdd : BddAbove (empiricalKRDiscrepancy X {0, 1, 2} ''
        {φ : EuclideanSpace ℝ (Fin 2) → ℝ | LipschitzWith 1 φ}) := by
      refine ⟨83 / 15 + 100, ?_⟩
      rintro _ ⟨φ, hφ, rfl⟩
      rw [empiricalKRDiscrepancy_eq_abs_avg_sub_of_lipschitz X {0, 1, 2} hφ]
      have hsum : ∑ i ∈ ({0, 1, 2} : Finset (Fin 5)), φ (X i) =
          φ (X 0) + φ (X 1) + φ (X 2) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
          add_assoc]
      have hc : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
      rw [Fintype.card_fin, Fin.sum_univ_five, hsum, hc]
      simp only [Nat.cast_ofNat]
      have h10 := abs_sub_le_of_lip_toLp2 hφ hX1 hX0 (c := 10) (by norm_num)
      have h20 := abs_sub_le_of_lip_toLp2 hφ hX2 hX0 (c := 9) (by norm_num)
      have h30 := abs_sub_le_of_lip_toLp2 hφ hX3 hX0 (c := 8) (by norm_num)
      have h40 := abs_sub_le_of_lip_toLp2 hφ hX4 hX0 (c := 7) (by norm_num)
      have heq : (5 : ℝ)⁻¹ * (φ (X 0) + φ (X 1) + φ (X 2) + φ (X 3) + φ (X 4)) -
          (3 : ℝ)⁻¹ * (φ (X 0) + φ (X 1) + φ (X 2)) =
          (15 : ℝ)⁻¹ * (3 * (φ (X 3) - φ (X 0)) + 3 * (φ (X 4) - φ (X 0)) -
            2 * (φ (X 1) - φ (X 0)) - 2 * (φ (X 2) - φ (X 0))) := by ring
      rw [heq, abs_mul, abs_of_nonneg (by norm_num)]
      have ht1 := abs_sub (3 * (φ (X 3) - φ (X 0)) + 3 * (φ (X 4) - φ (X 0)) -
        2 * (φ (X 1) - φ (X 0))) (2 * (φ (X 2) - φ (X 0)))
      have ht2 := abs_sub (3 * (φ (X 3) - φ (X 0)) + 3 * (φ (X 4) - φ (X 0)))
        (2 * (φ (X 1) - φ (X 0)))
      have ht3 := abs_add_le (3 * (φ (X 3) - φ (X 0))) (3 * (φ (X 4) - φ (X 0)))
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht1 ht2 ht3
      linarith
    have hval : empiricalKRDiscrepancy X {0, 1, 2} phi1 = 83 / 15 := by
      rw [empiricalKRDiscrepancy_eq_abs_avg_sub_of_lipschitz X {0, 1, 2} lipschitzWith_neg_coord0]
      have hsum : ∑ i ∈ ({0, 1, 2} : Finset (Fin 5)), phi1 (X i) =
          phi1 (X 0) + phi1 (X 1) + phi1 (X 2) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
          add_assoc]
      have hcard : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
      rw [Fintype.card_fin, Fin.sum_univ_five, hsum, hcard]
      dsimp only [phi1]; simp [X]; norm_num
    rw [← hval]
    exact le_csSup hbdd ⟨phi1, lipschitzWith_neg_coord0, rfl⟩
  exact ⟨abs_coord0_mem_GS, neg_coord0_mem_GS, hW0_KR, hW1_KR, hstep2_frozen, hstep2_ret,
    hd12, hd13, by linarith⟩

end AlgorithmOne

/-! ### 4. K-Means Initialization and Full WAR Loop -/

section AlgorithmTwo

/-- One deterministic Lloyd K-means step on the full sample pool `Finset.univ` over nonempty
cluster labels `C : Finset α`, returning the Voronoi partition `ProbabilityTheory.voronoiCluster`
and its empirical cluster centroids. -/
def kmeansLloydStep {ι E α : Type*} [Fintype ι] [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X : ι → E) (C : Finset α) (hC : C.Nonempty)
    (p : (α → Finset ι) × (α → E)) : (α → Finset ι) × (α → E) :=
  let assign : ι → α := fun i ↦ (C.exists_min_image (fun c ↦ ‖X i - p.2 c‖) hC).choose
  let K' := ProbabilityTheory.voronoiCluster Finset.univ assign
  (K', fun c ↦ (K' c).centroid ℝ X)

/-- Every `kmeansLloydStep` produces a valid `ProbabilityTheory.IsClusterPartition` of
`Finset.univ`. -/
theorem isClusterPartition_kmeansLloydStep {ι E α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X : ι → E) (C : Finset α)
    (hC : C.Nonempty) (p : (α → Finset ι) × (α → E)) :
    ProbabilityTheory.IsClusterPartition Finset.univ C (kmeansLloydStep X C hC p).1 := by
  dsimp only [kmeansLloydStep]
  refine ProbabilityTheory.isClusterPartition_voronoiCluster fun i _ ↦ ?_
  exact (C.exists_min_image (fun c ↦ ‖X i - p.2 c‖) hC).choose_spec.1

/-- Monotone WCSS descent for `kmeansLloydStep` via
`ProbabilityTheory.partitionWCSS_lloydStep_le`. -/
theorem kmeansLloydStep_wcss_le {ι E α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X : ι → E) (C : Finset α) (hC : C.Nonempty)
    (p : (α → Finset ι) × (α → E))
    (hp : ProbabilityTheory.IsClusterPartition Finset.univ C p.1) :
    let q := kmeansLloydStep X C hC p
    ProbabilityTheory.partitionWCSS C q.1 X q.2 ≤
      ProbabilityTheory.partitionWCSS C p.1 X p.2 := by
  dsimp only [kmeansLloydStep]
  refine ProbabilityTheory.partitionWCSS_lloydStep_le hp ?_ X p.2 ?_
  · intro i _
    exact (C.exists_min_image (fun c ↦ ‖X i - p.2 c‖) hC).choose_spec.1
  · intro i _ c hc
    exact (C.exists_min_image (fun c' ↦ ‖X i - p.2 c'‖) hC).choose_spec.2 c hc

/-- Selecting the closest sample point in each nonempty cluster `Kclust c` to its centroid `μ c`. -/
def kmeansNearestPool {ι E α : Type*} [DecidableEq ι] [PseudoMetricSpace E]
    (X : ι → E) (C : Finset α) (Kclust : α → Finset ι) (μ : α → E) : Finset ι :=
  C.biUnion fun c ↦
    if h : (Kclust c).Nonempty then
      {((Kclust c).exists_min_image (fun i ↦ dist (X i) (μ c)) h).choose}
    else ∅

/-- Each representative chosen by `kmeansNearestPool` belongs to its cluster `Kclust c` and
minimizes distance to `μ c` within `Kclust c`. -/
theorem kmeansNearestPool_spec {ι E α : Type*} [DecidableEq ι] [PseudoMetricSpace E]
    (X : ι → E) (C : Finset α) (Kclust : α → Finset ι) (μ : α → E) {c : α} (hc : c ∈ C)
    (hKc : (Kclust c).Nonempty) :
    ∃ i ∈ Kclust c, i ∈ kmeansNearestPool X C Kclust μ ∧
      ∀ j ∈ Kclust c, dist (X i) (μ c) ≤ dist (X j) (μ c) := by
  let i := ((Kclust c).exists_min_image (fun j ↦ dist (X j) (μ c)) hKc).choose
  have hi_spec := ((Kclust c).exists_min_image (fun j ↦ dist (X j) (μ c)) hKc).choose_spec
  refine ⟨i, hi_spec.1, Finset.mem_biUnion.2 ⟨c, hc, ?_⟩, hi_spec.2⟩
  rw [dite_eq_left_of_eq_true (eq_true hKc)]
  exact Finset.mem_singleton_self i

/-- Cardinality of `kmeansNearestPool` is bounded by `C.card`. -/
theorem kmeansNearestPool_card_le {ι E α : Type*} [DecidableEq ι] [PseudoMetricSpace E]
    (X : ι → E) (C : Finset α) (Kclust : α → Finset ι) (μ : α → E) :
    (kmeansNearestPool X C Kclust μ).card ≤ C.card := by
  rw [kmeansNearestPool]
  calc (C.biUnion _).card
      ≤ ∑ c ∈ C, (if h : (Kclust c).Nonempty then
          ({((Kclust c).exists_min_image (fun i ↦ dist (X i) (μ c)) h).choose} : Finset ι)
        else ∅).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ C, 1 := Finset.sum_le_sum fun c _ ↦ by
        split_ifs <;> simp
    _ = C.card := by simp

/-- Exact cardinality `|kmeansNearestPool| = |C|` when `Kclust` is an `IsClusterPartition` whose
clusters are all nonempty. -/
theorem kmeansNearestPool_card_eq {ι E α : Type*} [DecidableEq ι] [PseudoMetricSpace E]
    (X : ι → E) {S : Finset ι} {C : Finset α} {Kclust : α → Finset ι} (μ : α → E)
    (hpart : ProbabilityTheory.IsClusterPartition S C Kclust)
    (hne : ∀ c ∈ C, (Kclust c).Nonempty) :
    (kmeansNearestPool X C Kclust μ).card = C.card := by
  rw [kmeansNearestPool, Finset.card_biUnion]
  · calc ∑ c ∈ C, (if h : (Kclust c).Nonempty then
          ({((Kclust c).exists_min_image (fun i ↦ dist (X i) (μ c)) h).choose} : Finset ι)
        else ∅).card
        = ∑ c ∈ C, 1 := Finset.sum_congr rfl fun c hc ↦ by
          rw [dite_eq_left_of_eq_true (eq_true (hne c hc)), Finset.card_singleton]
      _ = C.card := by simp
  · intro c₁ hc₁ c₂ hc₂ hne_c
    dsimp only [Function.onFun]
    rw [dite_eq_left_of_eq_true (eq_true (hne c₁ hc₁)),
      dite_eq_left_of_eq_true (eq_true (hne c₂ hc₂)), Finset.disjoint_singleton]
    have hdisj := hpart.disjoint hc₁ hc₂ hne_c
    have hmem₁ := ((Kclust c₁).exists_min_image (fun i ↦ dist (X i) (μ c₁))
      (hne c₁ hc₁)).choose_spec.1
    have hmem₂ := ((Kclust c₂).exists_min_image (fun i ↦ dist (X i) (μ c₂))
      (hne c₂ hc₂)).choose_spec.1
    exact fun heq ↦ Finset.disjoint_left.1 hdisj hmem₁ (heq ▸ hmem₂)

/-- K-means initialization: runs `1 + nIter` Lloyd K-means steps from initial centers `μ₀` over `C`
and selects the closest sample point per cluster as `(K₀, U₀)`. -/
def kmeansInit {ι E α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X : ι → E) (C : Finset α) (hC : C.Nonempty)
    (μ₀ : α → E) (nIter : ℕ) : Finset ι × Finset ι :=
  let init0 := kmeansLloydStep X C hC (fun _ ↦ ∅, μ₀)
  let res := Nat.iterate (kmeansLloydStep X C hC) nIter init0
  let K₀ := kmeansNearestPool X C res.1 res.2
  (K₀, Finset.univ \ K₀)

/-- `kmeansInit` yields a disjoint partition of `Finset.univ` with at most `C.card` labeled
samples. -/
theorem kmeansInit_invariants {ι E α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X : ι → E) (C : Finset α) (hC : C.Nonempty)
    (μ₀ : α → E) (nIter : ℕ) :
    let res := kmeansInit X C hC μ₀ nIter
    Disjoint res.1 res.2 ∧ res.1 ∪ res.2 = Finset.univ ∧ res.1.card ≤ C.card := by
  dsimp only [kmeansInit]
  refine ⟨disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ _),
    kmeansNearestPool_card_le X C _ _⟩

/-- One outer active-learning round: trains committee `trainH p.1` and runs `nB` greedy
`acquisitionScore` steps with `(p.1 ∪ B)`-updated potentials `trainPhi`. -/
def warRoundStep {E ι : Type*} [PseudoMetricSpace E] [Fintype ι] [DecidableEq ι]
    (X : ι → E) (alpha beta : ℝ) {k : ℕ} (trainH : Finset ι → Fin k → E → ℝ)
    (trainPhi : Finset ι → E → ℝ) (nB : ℕ) (p : Finset ι × Finset ι) : Finset ι × Finset ι :=
  warRoundUpdate X alpha beta trainH trainPhi p.1 p.2 nB

/-- Full Wasserstein Active Regression (WAR) loop: initializes `(K₀, U₀)` via `kmeansInit` and
iterates `nQuery` rounds of `warRoundStep` using `acquisitionScore`, committee trainer `trainH`,
and `(K ∪ B)`-updated Kantorovich potentials `trainPhi`. -/
def fullWAR {ι E α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X : ι → E) (C : Finset α) (hC : C.Nonempty)
    (μ₀ : α → E) (nIter : ℕ) (alpha beta : ℝ) {k : ℕ}
    (trainH : Finset ι → Fin k → E → ℝ) (trainPhi : Finset ι → E → ℝ)
    (nB nQuery : ℕ) : Finset ι × Finset ι :=
  Nat.iterate (warRoundStep X alpha beta trainH trainPhi nB) nQuery (kmeansInit X C hC μ₀ nIter)

/-- Partition and exact cardinality accounting for `fullWAR`: after `nQuery` rounds of batch
size `nB`, `(K_T, U_T)` partitions `Finset.univ`, extends `K₀`, and satisfies
`|K_T| = min (|K₀| + nQuery * nB) |ι|`. -/
theorem fullWAR_invariants {ι E α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X : ι → E) (C : Finset α) (hC : C.Nonempty)
    (μ₀ : α → E) (nIter : ℕ) (alpha beta : ℝ) {k : ℕ}
    (trainH : Finset ι → Fin k → E → ℝ) (trainPhi : Finset ι → E → ℝ)
    (nB nQuery : ℕ) :
    let K₀ := (kmeansInit X C hC μ₀ nIter).1
    let res := fullWAR X C hC μ₀ nIter alpha beta trainH trainPhi nB nQuery
    Disjoint res.1 res.2 ∧ res.1 ∪ res.2 = Finset.univ ∧ K₀ ⊆ res.1 ∧
      res.1.card = min (K₀.card + nQuery * nB) (Fintype.card ι) := by
  induction nQuery with
  | zero =>
    have hinit := kmeansInit_invariants X C hC μ₀ nIter
    refine ⟨hinit.1, hinit.2.1, Subset.rfl, ?_⟩
    simp [fullWAR, Finset.card_le_univ]
  | succ q ih =>
    rcases ih with ⟨hdisj, huniv, hsub, hcard⟩
    have hstep : fullWAR X C hC μ₀ nIter alpha beta trainH trainPhi nB (q + 1) =
        warRoundStep X alpha beta trainH trainPhi nB
          (fullWAR X C hC μ₀ nIter alpha beta trainH trainPhi nB q) :=
      Function.iterate_succ_apply' (warRoundStep X alpha beta trainH trainPhi nB) q _
    rw [hstep, warRoundStep]
    set prev := fullWAR X C hC μ₀ nIter alpha beta trainH trainPhi nB q
    have hupd := warRoundUpdate_invariants X alpha beta trainH trainPhi prev.1 prev.2 hdisj nB
    refine ⟨hupd.1, hupd.2.1.trans huniv, hsub.trans hupd.2.2.1, ?_⟩
    have htot : prev.1.card + prev.2.card = Fintype.card ι := by
      rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
    rw [hupd.2.2.2, hcard, show (q + 1) * nB = q * nB + nB by ring]
    omega

/-- When `|K₀| + nQuery * nB ≥ |ι|`, `fullWAR` exhausts the unlabeled pool (`U_T = ∅`,
`K_T = Finset.univ`) and drives `W₁(ℙ_n, ℙ_{K_T}) = 0`. -/
theorem fullWAR_complete_wasserstein_zero {ι E α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (X : ι → E) (C : Finset α) (hC : C.Nonempty)
    (μ₀ : α → E) (nIter : ℕ) (alpha beta : ℝ) {k : ℕ}
    (trainH : Finset ι → Fin k → E → ℝ) (trainPhi : Finset ι → E → ℝ)
    (nB nQuery : ℕ)
    (hfull : Fintype.card ι ≤ (kmeansInit X C hC μ₀ nIter).1.card + nQuery * nB) :
    let res := fullWAR X C hC μ₀ nIter alpha beta trainH trainPhi nB nQuery
    res.1 = Finset.univ ∧ res.2 = ∅ ∧
      TauCeti.wassersteinEDist 1 (subsetEmpiricalMeasure X Finset.univ)
        (subsetEmpiricalMeasure X res.1) = 0 := by
  have hinv := fullWAR_invariants X C hC μ₀ nIter alpha beta trainH trainPhi nB nQuery
  have hcard : (fullWAR X C hC μ₀ nIter alpha beta trainH trainPhi nB nQuery).1.card =
      Fintype.card ι := by
    rw [hinv.2.2.2, min_eq_right hfull]
  have huniv : (fullWAR X C hC μ₀ nIter alpha beta trainH trainPhi nB nQuery).1 = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  have hemp : (fullWAR X C hC μ₀ nIter alpha beta trainH trainPhi nB nQuery).2 = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    exact Finset.disjoint_left.1 hinv.1 (huniv ▸ Finset.mem_univ x) hx
  refine ⟨huniv, hemp, ?_⟩
  rw [huniv, TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist]

private lemma kmeans_assign_fin2 (X : Fin 6 → EuclideanSpace ℝ (Fin 2))
    (p : (Fin 2 → Finset (Fin 6)) × (Fin 2 → EuclideanSpace ℝ (Fin 2)))
    (hdist : ∀ i : Fin 6, dist (X i) (p.2 (if i.1 ≤ 2 then 0 else 1)) <
      dist (X i) (p.2 (if i.1 ≤ 2 then 1 else 0))) (i : Fin 6) :
    ((Finset.univ : Finset (Fin 2)).exists_min_image (fun c ↦ ‖X i - p.2 c‖)
      Finset.univ_nonempty).choose = if i.1 ≤ 2 then 0 else 1 := by
  let cStar := ((Finset.univ : Finset (Fin 2)).exists_min_image (fun c ↦ ‖X i - p.2 c‖)
    Finset.univ_nonempty).choose
  have hcStar := ((Finset.univ : Finset (Fin 2)).exists_min_image (fun c ↦ ‖X i - p.2 c‖)
    Finset.univ_nonempty).choose_spec.2
  have hlt := hdist i
  by_contra hne
  change cStar ≠ _ at hne
  have hc0 : cStar = if i.1 ≤ 2 then 1 else 0 := by
    rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) cStar with hc | hc <;>
      · fin_cases i <;> simp_all
  have hle : ‖X i - p.2 cStar‖ ≤ ‖X i - p.2 (if i.1 ≤ 2 then 0 else 1)‖ :=
    hcStar (if i.1 ≤ 2 then 0 else 1) (Finset.mem_univ _)
  rw [hc0, ← dist_eq_norm, ← dist_eq_norm] at hle
  exact (not_le_of_gt hlt) hle

private lemma kmeansLloydStep_cluster6 (X : Fin 6 → EuclideanSpace ℝ (Fin 2))
    (μ : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (hX0 : X 0 = WithLp.toLp 2 ![0, 0]) (hX1 : X 1 = WithLp.toLp 2 ![1, 0])
    (hX2 : X 2 = WithLp.toLp 2 ![5, 0]) (hX3 : X 3 = WithLp.toLp 2 ![20, 0])
    (hX4 : X 4 = WithLp.toLp 2 ![22, 0]) (hX5 : X 5 = WithLp.toLp 2 ![27, 0])
    (hμ : ∀ i : Fin 6, dist (X i) (μ (if i.1 ≤ 2 then 0 else 1)) <
      dist (X i) (μ (if i.1 ≤ 2 then 1 else 0)))
    (p : (Fin 2 → Finset (Fin 6)) × (Fin 2 → EuclideanSpace ℝ (Fin 2)))
    (hp2 : p.2 = μ) :
    kmeansLloydStep X Finset.univ Finset.univ_nonempty p =
      (fun c : Fin 2 ↦ if c = 0 then {0, 1, 2} else {3, 4, 5},
       ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![23, 0]]) := by
  have hK : (kmeansLloydStep X Finset.univ Finset.univ_nonempty p).1 =
      fun c : Fin 2 ↦ if c = 0 then {0, 1, 2} else {3, 4, 5} := by
    ext c i
    dsimp only [kmeansLloydStep]
    rw [ProbabilityTheory.mem_voronoiCluster_iff, and_iff_right (Finset.mem_univ i)]
    erw [kmeans_assign_fin2 X p (fun k ↦ by rw [hp2]; exact hμ k) i]
    fin_cases c <;> fin_cases i <;> decide
  refine Prod.ext hK ?_
  ext c j
  dsimp only [kmeansLloydStep]
  change ((ProbabilityTheory.voronoiCluster Finset.univ _ c).centroid ℝ X) j = _
  have hKc : ProbabilityTheory.voronoiCluster Finset.univ
      (fun i ↦ ((Finset.univ : Finset (Fin 2)).exists_min_image (fun c ↦ ‖X i - p.2 c‖)
        Finset.univ_nonempty).choose) c = if c = 0 then {0, 1, 2} else {3, 4, 5} :=
    congrFun hK c
  rw [hKc]
  rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) c with rfl | rfl
  · have hs : ({0, 1, 2} : Finset (Fin 6)).centroid ℝ X = (3 : ℝ)⁻¹ • (X 0 + X 1 + X 2) := by
      rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
        (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ (by decide))]
      have hcard : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
      simp [Finset.centroidWeights_apply, hcard, Finset.sum_insert, smul_add, add_assoc]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hs]
    fin_cases j <;> simp [hX0, hX1, hX2]; norm_num
  · have hs : ({3, 4, 5} : Finset (Fin 6)).centroid ℝ X = (3 : ℝ)⁻¹ • (X 3 + X 4 + X 5) := by
      rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
        (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ (by decide))]
      have hcard : ({3, 4, 5} : Finset (Fin 6)).card = 3 := by decide
      simp [Finset.centroidWeights_apply, hcard, Finset.sum_insert, smul_add, add_assoc]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), hs]
    fin_cases j <;> simp [hX3, hX4, hX5]; norm_num

/-- Non-vacuity witness for `fullWAR`: on a `6`-point two-cluster dataset in
`EuclideanSpace ℝ (Fin 2)` (`(0, 0), (1, 0), (5, 0)` and `(20, 0), (22, 0), (27, 0)`), K-means
initialization (`b₀ = 2`) yields a nonempty `2`-cluster partition with `K₀ = {1, 4}`, Lloyd
WCSS is nonincreasing, and running `fullWAR` with `nB = 2`, `nQuery = 2`, and a subset-dependent
`GroupSortNetwork.GS 2 2` potential trainer `trainPhi` covers the entire dataset with vanishing
`1`-Wasserstein discrepancy. -/
theorem exists_fullWAR_nontrivial_euclidean :
    ∃ (X : Fin 6 → EuclideanSpace ℝ (Fin 2)) (μ₀ : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (trainH : Finset (Fin 6) → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (trainPhi : Finset (Fin 6) → EuclideanSpace ℝ (Fin 2) → ℝ),
      let init0 := kmeansLloydStep X Finset.univ Finset.univ_nonempty (fun _ ↦ ∅, μ₀)
      let init1 := kmeansLloydStep X Finset.univ Finset.univ_nonempty init0
      let K₀ := (kmeansInit X Finset.univ Finset.univ_nonempty μ₀ 1).1
      let final := fullWAR X Finset.univ Finset.univ_nonempty μ₀ 1 1 1 trainH trainPhi 2 2
      (∀ S, trainPhi S ∈ GroupSortNetwork.GS 2 2) ∧
      trainPhi K₀ ≠ trainPhi Finset.univ ∧
      ProbabilityTheory.partitionWCSS Finset.univ init1.1 X init1.2 ≤
        ProbabilityTheory.partitionWCSS Finset.univ init0.1 X init0.2 ∧
      K₀.card = 2 ∧
      K₀ = {1, 4} ∧
      final.1 = Finset.univ ∧
      TauCeti.wassersteinEDist 1 (subsetEmpiricalMeasure X Finset.univ)
        (subsetEmpiricalMeasure X final.1) = 0 := by
  let X : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![5, 0],
      WithLp.toLp 2 ![20, 0], WithLp.toLp 2 ![22, 0], WithLp.toLp 2 ![27, 0]]
  let μ₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![20, 0]]
  let trainH : Finset (Fin 6) → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun _ j x ↦ if j = 0 then 0 else x 0
  let trainPhi : Finset (Fin 6) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun S x ↦ if (0 : Fin 6) ∈ S then -x 0 else |x 0|
  refine ⟨X, μ₀, trainH, trainPhi, ?_⟩
  have hpart0 : ProbabilityTheory.IsClusterPartition Finset.univ (Finset.univ : Finset (Fin 2))
      (kmeansLloydStep X Finset.univ Finset.univ_nonempty (fun _ ↦ ∅, μ₀)).1 :=
    isClusterPartition_kmeansLloydStep X Finset.univ Finset.univ_nonempty _
  have hwcss := kmeansLloydStep_wcss_le X Finset.univ Finset.univ_nonempty
    (kmeansLloydStep X Finset.univ Finset.univ_nonempty (fun _ ↦ ∅, μ₀)) hpart0
  have hinit0 : kmeansLloydStep X Finset.univ Finset.univ_nonempty (fun _ ↦ ∅, μ₀) =
      (fun c : Fin 2 ↦ if c = 0 then {0, 1, 2} else {3, 4, 5},
       ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![23, 0]]) := by
    refine kmeansLloydStep_cluster6 X μ₀ rfl rfl rfl rfl rfl rfl (fun i ↦ ?_) _ rfl
    fin_cases i <;> simp [X, μ₀, dist_toLp2, Real.sqrt_sq_eq_abs] <;> norm_num
  have hinit1 : kmeansLloydStep X Finset.univ Finset.univ_nonempty
      (kmeansLloydStep X Finset.univ Finset.univ_nonempty (fun _ ↦ ∅, μ₀)) =
      (fun c : Fin 2 ↦ if c = 0 then {0, 1, 2} else {3, 4, 5},
       ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![23, 0]]) := by
    refine kmeansLloydStep_cluster6 X ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![23, 0]]
      rfl rfl rfl rfl rfl rfl (fun i ↦ ?_) _ (congrArg Prod.snd hinit0)
    fin_cases i <;> simp [X, dist_toLp2, Real.sqrt_sq_eq_abs] <;> norm_num
  have hK0_eq : (kmeansInit X Finset.univ Finset.univ_nonempty μ₀ 1).1 = {1, 4} := by
    dsimp only [kmeansInit, Nat.iterate]
    set res := kmeansLloydStep X Finset.univ Finset.univ_nonempty
      (kmeansLloydStep X Finset.univ Finset.univ_nonempty (fun _ ↦ ∅, μ₀))
    have h1_mem : (1 : Fin 6) ∈ kmeansNearestPool X Finset.univ res.1 res.2 := by
      obtain ⟨i, hi_mem, hi_pool, hi_min⟩ := kmeansNearestPool_spec X Finset.univ res.1 res.2
        (Finset.mem_univ 0) (by rw [hinit1]; simp)
      rw [hinit1] at hi_mem hi_min
      have hi_mem' : i ∈ ({0, 1, 2} : Finset (Fin 6)) := by simpa using hi_mem
      have hle : dist (X i) (WithLp.toLp 2 ![2, 0]) ≤
          dist (X 1) (WithLp.toLp 2 ![2, 0]) := by
        simpa using hi_min 1 (by simp)
      clear hi_mem hi_min
      have hi1 : i = 1 := by
        by_contra hne
        fin_cases i <;> simp_all [X, dist_toLp2, Real.sqrt_sq_eq_abs] <;>
          · norm_num at hle
      exact hi1 ▸ hi_pool
    have h4_mem : (4 : Fin 6) ∈ kmeansNearestPool X Finset.univ res.1 res.2 := by
      obtain ⟨i, hi_mem, hi_pool, hi_min⟩ := kmeansNearestPool_spec X Finset.univ res.1 res.2
        (Finset.mem_univ 1) (by rw [hinit1]; simp)
      rw [hinit1] at hi_mem hi_min
      have hi_mem' : i ∈ ({3, 4, 5} : Finset (Fin 6)) := by simpa using hi_mem
      have hle : dist (X i) (WithLp.toLp 2 ![23, 0]) ≤
          dist (X 4) (WithLp.toLp 2 ![23, 0]) := by
        simpa using hi_min 4 (by simp)
      clear hi_mem hi_min
      have hi4 : i = 4 := by
        by_contra hne
        fin_cases i <;> simp_all [X, dist_toLp2, Real.sqrt_sq_eq_abs] <;>
          · norm_num at hle
      exact hi4 ▸ hi_pool
    have hsub : ({1, 4} : Finset (Fin 6)) ⊆ kmeansNearestPool X Finset.univ res.1 res.2 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    have hcard : (kmeansNearestPool X Finset.univ res.1 res.2).card ≤
        ({1, 4} : Finset (Fin 6)).card := by
      simpa [Finset.card_pair (by decide : (1 : Fin 6) ≠ 4)] using
        kmeansNearestPool_card_le X Finset.univ res.1 res.2
    exact (Finset.eq_of_subset_of_card_le hsub hcard).symm
  have hK0_card : (kmeansInit X Finset.univ Finset.univ_nonempty μ₀ 1).1.card = 2 := by
    rw [hK0_eq]; decide
  have hfull : Fintype.card (Fin 6) ≤
      (kmeansInit X Finset.univ Finset.univ_nonempty μ₀ 1).1.card + 2 * 2 := by
    rw [hK0_card, Fintype.card_fin]
  have hcomp := fullWAR_complete_wasserstein_zero X Finset.univ Finset.univ_nonempty μ₀ 1 1 1
    trainH trainPhi 2 2 hfull
  have hGS_all : ∀ S, trainPhi S ∈ GroupSortNetwork.GS 2 2 := fun S ↦ by
    dsimp only [trainPhi]
    split_ifs
    · exact neg_coord0_mem_GS
    · exact abs_coord0_mem_GS
  have hphi_diff : trainPhi (kmeansInit X Finset.univ Finset.univ_nonempty μ₀ 1).1 ≠
      trainPhi Finset.univ := by
    rw [hK0_eq]
    intro heq
    have hval := congrFun heq (WithLp.toLp 2 ![1, 0])
    dsimp only [trainPhi] at hval
    simp at hval
    norm_num at hval
  exact ⟨hGS_all, hphi_diff, hwcss, hK0_card, hK0_eq, hcomp.1, hcomp.2.2⟩

end AlgorithmTwo

end Papers.arxiv_2403_15108

end
