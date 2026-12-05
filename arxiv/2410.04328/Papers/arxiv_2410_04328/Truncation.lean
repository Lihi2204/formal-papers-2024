module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Shin Huang, Peter Just, Hanyun Yin,
   Krishna Narayanan, Ruihong Huang, Chao Tian, "OD-Stega: LLM-Based Relatively Secure
   Steganography via Optimized Distributions", arXiv:2410.04328 (v1),
   https://arxiv.org/abs/2410.04328v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04328.KLOptimization
public import Papers.arxiv_2410_04328.TVOptimization

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Vocabulary Truncation, Two-Stage KL Additivity, and Total-Variation Bounds

Formalization of two-stage vocabulary truncation and distribution optimization for
*OD-Stega: LLM-Based Relatively Secure Steganography via Optimized Distributions*
(`arXiv:2410.04328v1`), covering general subset truncation and renormalization, prefix
vocabulary cutoff at threshold $1 - \epsilon$, exact two-stage Kullback–Leibler additivity,
coupled two-stage optimal KL and TV distributions, two-stage $\ell^1$ total-variation bounds,
strict TV subadditivity, and a finite-vocabulary counterexample documenting the unnormalized
$(1 - \epsilon)^{-1}$ cutoff formula.

## Main declarations

- **Subset truncation and renormalization**: `subsetMass`, `subsetMass_def`,
  `subsetMass_nonneg`, `subsetMass_le_one`, `subsetMass_univ`, `subsetMass_empty`,
  `subsetMass_mono`, `restrictRenormPMF`, `restrictRenormPMF_def`,
  `restrictRenormPMF_apply_mem`, `restrictRenormPMF_apply_notMem`,
  `restrictRenormPMF_apply_toReal_mem`, `restrictRenormPMF_apply_toReal_notMem`,
  `restrictRenormPMF_apply_toReal`, `support_restrictRenormPMF`,
  `support_restrictRenormPMF_subset`, `discreteKLDivPMF_restrictRenormPMF`,
  `tvDistL1_restrictRenormPMF`, `klDiv_additivity_restrictRenormPMF`.
- **Prefix vocabulary truncation on `PMF (Fin N)`**: `prefixMass`, `prefixMass_def`,
  `prefixMass_nonneg`, `prefixMass_le_one`, `prefixMass_zero`, `prefixMass_of_ge_card`,
  `prefixMass_card`, `monotone_prefixMass`, `prefixMass_succ`, `truncCount`, `truncCount_def`,
  `truncCount_of_neg`, `truncCount_le_card`, `one_sub_le_prefixMass_truncCount`,
  `truncCount_minimal`, `truncCount_le_iff`, `one_le_truncCount`,
  `mem_support_of_lt_truncCount_of_sorted`, `truncCount_le_supportCard_of_sorted`, `truncMass`,
  `truncMass_def`, `one_sub_le_truncMass`, `truncMass_pos`, `truncMass_le_one`, `cutoffPMF`,
  `cutoffPMF_def`, `cutoffPMF_apply_of_lt`, `cutoffPMF_apply_of_ge`,
  `cutoffPMF_apply_toReal`, `cutoffPMF_apply_toReal_of_truncMass_eq`, `support_cutoffPMF`,
  `support_cutoffPMF_subset`, `support_cutoffPMF_of_sorted`.
- **Two-stage KL additivity, coupled OD-KL/OD-TV solutions, and TV bounds**:
  `discreteKLDivPMF_cutoffPMF`, `discreteKLDivPMF_cutoffPMF_of_truncMass_eq`,
  `discreteKLDivPMF_cutoffPMF_nonneg`, `discreteKLDivPMF_cutoffPMF_le`,
  `theorem_kl_additive_cutoff`, `theorem_kl_additive_cutoff_of_sorted`,
  `theorem_kl_additive_tempScale_cutoff`, `discreteKLDivPMF_le_of_cutoff_budget`,
  `discreteKLDivPMF_le_of_cutoff_log_budget`, `discreteKLDivBase_cutoff_additivity`,
  `tvDistL1_cutoffPMF`, `tvDistL1_cutoffPMF_of_truncMass_eq`, `tvDistL1_cutoffPMF_le`,
  `tvDistL1_two_stage_le_truncMass`, `tvDistL1_two_stage_le`, `tvDistL1_le_of_cutoff_budget`,
  `twoStageKLOptimalDist`, `twoStageKLOptimalDist_def`, `support_twoStageKLOptimalDist`,
  `theorem_kl_additive_twoStageKLOptimalDist`, `isKLFeasible_twoStageKLOptimalDist`,
  `pmfShannonEntropyReal_le_twoStageKLOptimalDist`,
  `pmfShannonEntropyReal_eq_twoStageKLOptimalDist_iff`,
  `twoStageTVOptimalDist`, `twoStageTVOptimalDist_def`, `support_twoStageTVOptimalDist`,
  `tvDistL1_twoStageTVOptimalDist_le`, `isTVFeasible_twoStageTVOptimalDist`.
- **Erratum witness, renormalized verification, and strict TV non-additivity**:
  `erratum_unnormalized_cutoff_counterexample`, `erratum_renormalized_cutoff_witness`,
  `exists_twoStageTVOptimalDist_strict_subadditive`.

## Source correspondence

In `ARR2025May_July.tex` (`arXiv:2410.04328v1`):
- Section 4.2: prefix truncation index
  $N_\epsilon = \min \{ n \mid \sum_{j=1}^n P_j^i \ge 1 - \epsilon \}$ (`prefixMass`,
  `truncCount`, `truncMass`) and renormalized $\epsilon$-cutoff distribution
  (`restrictRenormPMF`, `cutoffPMF`, `cutoffPMF_apply_toReal_of_truncMass_eq`).
- Theorem 3: additivity of KL divergence across vocabulary
  truncation and second-stage optimization (`theorem_kl_additive_cutoff`,
  `theorem_kl_additive_cutoff_of_sorted`, `theorem_kl_additive_tempScale_cutoff`,
  `twoStageKLOptimalDist`, `theorem_kl_additive_twoStageKLOptimalDist`,
  `pmfShannonEntropyReal_le_twoStageKLOptimalDist`).
- Appendix F (`\label{sec:pf_thm3}`, lines 851–889): KL divergence of the truncation step
  (`discreteKLDivPMF_cutoffPMF`, `discreteKLDivPMF_cutoffPMF_of_truncMass_eq`,
  `discreteKLDivPMF_cutoffPMF_le`) and proof of two-stage KL additivity
  (`klDiv_additivity_restrictRenormPMF`).
- Appendix G (`\label{pf:choice_of_deltahat_TV}`, lines 892–911): TV divergence of the
  truncation step
  (`tvDistL1_cutoffPMF`, `tvDistL1_cutoffPMF_of_truncMass_eq`, `tvDistL1_cutoffPMF_le`), two-stage
  TV optimization and triangle-inequality budget bound (`twoStageTVOptimalDist`,
  `tvDistL1_twoStageTVOptimalDist_le`, `isTVFeasible_twoStageTVOptimalDist`), and strict
  non-additivity of total variation across the two stages
  (`exists_twoStageTVOptimalDist_strict_subadditive`).

## Formalization Notes

- Section 4.2 (`\label{sec:trunc}`, line 286), Appendix F (`\label{eq:cutoff_delta}`, lines
  866–870), and Appendix G (`\label{eq:TV_cutoff_value}`, lines 900–905) write the truncated
  distribution as $\hat{P}_j^i(\epsilon) = \frac{1}{1-\epsilon} P_j^i$ on $j \le N_\epsilon$
  and evaluate $D_{\mathrm{KL}}(\hat{P}^i(\epsilon) \Vert P^i) = -\log(1 - \epsilon)$ and
  $D_{\mathrm{TV}}(\hat{P}^i(\epsilon) \Vert P^i) = 2\epsilon$, implicitly assuming
  $\sum_{j=1}^{N_\epsilon} P_j^i = 1 - \epsilon$. Because $N_\epsilon$ is defined via the weak
  inequality $\sum_{j=1}^{N_\epsilon} P_j^i \ge 1 - \epsilon$, the retained mass
  $M_\epsilon = \sum_{j=1}^{N_\epsilon} P_j^i$ can strictly exceed $1 - \epsilon$ on discrete
  distributions. Dividing by $1 - \epsilon$ instead of $M_\epsilon$ produces a vector whose
  entries sum to $M_\epsilon / (1 - \epsilon) > 1$ rather than $1$, invalidating the
  $-\log(1 - \epsilon)$ identity, KL additivity, and the $2\epsilon$ TV equality
  (`erratum_unnormalized_cutoff_counterexample`). Normalizing by the actual retained mass
  $M_\epsilon = \mathrm{truncMass}(P, \epsilon)$ restores a valid probability distribution and
  yields exact KL additivity with $D_{\mathrm{KL}} = -\log M_\epsilon \le -\log(1 - \epsilon)$
  and $D_{\mathrm{TV}} = 2(1 - M_\epsilon) \le 2\epsilon$
  (`erratum_renormalized_cutoff_witness`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Set

namespace Papers.arxiv_2410_04328

section SubsetTruncation

section

variable {V : Type*}

/-- Total probability mass assigned by `P : PMF V` to a subset `S : Finset V`. -/
def subsetMass (P : PMF V) (S : Finset V) : ℝ := ∑ j ∈ S, (P j).toReal

/-- Definitional unfolding of `subsetMass`. -/
lemma subsetMass_def (P : PMF V) (S : Finset V) :
    subsetMass P S = ∑ j ∈ S, (P j).toReal := by rfl

/-- `subsetMass P S` is always nonnegative. -/
theorem subsetMass_nonneg (P : PMF V) (S : Finset V) : 0 ≤ subsetMass P S :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- `subsetMass P S` is at most `1`. -/
theorem subsetMass_le_one (P : PMF V) (S : Finset V) : subsetMass P S ≤ 1 := by
  rw [subsetMass_def, ← ENNReal.toReal_sum fun j _ ↦ P.apply_ne_top j, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (P.tsum_coe ▸ sum_le_tsum S)

/-- `subsetMass P ∅` vanishes. -/
@[simp, grind =]
lemma subsetMass_empty (P : PMF V) : subsetMass P ∅ = 0 := by
  simp [subsetMass_def]

/-- Monotonicity of `subsetMass P` with respect to subset inclusion. -/
theorem subsetMass_mono {P : PMF V} {S T : Finset V} (hST : S ⊆ T) :
    subsetMass P S ≤ subsetMass P T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun _ _ _ ↦ ENNReal.toReal_nonneg

end

variable {V : Type*} [Fintype V]

/-- `subsetMass P Finset.univ` equals `1`. -/
@[simp, grind =]
lemma subsetMass_univ (P : PMF V) : subsetMass P Finset.univ = 1 :=
  P.sum_toReal_eq_one

/-- Truncation and renormalization of `P : PMF V` onto a subset `S : Finset V` with strictly
positive mass `0 < subsetMass P S`. -/
def restrictRenormPMF (P : PMF V) (S : Finset V) (hS : 0 < subsetMass P S) : PMF V :=
  PMF.ofFintype
    (fun j ↦ @ite ℝ≥0∞ (j ∈ S) (Classical.propDecidable _)
      (ENNReal.ofReal ((P j).toReal / subsetMass P S)) 0)
    (by
      classical
      have hite :
          (∑ j : V, @ite ℝ≥0∞ (j ∈ S) (Classical.propDecidable _)
            (ENNReal.ofReal ((P j).toReal / subsetMass P S)) 0) =
          ∑ j : V, if j ∈ S then ENNReal.ofReal ((P j).toReal / subsetMass P S) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ S <;> simp [hj]
      have hnn : ∀ j ∈ S, 0 ≤ (P j).toReal / subsetMass P S :=
        fun j _ ↦ div_nonneg ENNReal.toReal_nonneg hS.le
      rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_div, ← subsetMass_def,
        div_self hS.ne', ENNReal.ofReal_one])

/-- Definitional unfolding of `restrictRenormPMF`. -/
lemma restrictRenormPMF_def (P : PMF V) (S : Finset V) (hS : 0 < subsetMass P S) :
    restrictRenormPMF P S hS =
      PMF.ofFintype
        (fun j ↦ @ite ℝ≥0∞ (j ∈ S) (Classical.propDecidable _)
          (ENNReal.ofReal ((P j).toReal / subsetMass P S)) 0)
        (by
          classical
          have hite :
              (∑ j : V, @ite ℝ≥0∞ (j ∈ S) (Classical.propDecidable _)
                (ENNReal.ofReal ((P j).toReal / subsetMass P S)) 0) =
              ∑ j : V, if j ∈ S then ENNReal.ofReal ((P j).toReal / subsetMass P S) else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ S <;> simp [hj]
          have hnn : ∀ j ∈ S, 0 ≤ (P j).toReal / subsetMass P S :=
            fun j _ ↦ div_nonneg ENNReal.toReal_nonneg hS.le
          rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            ← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_div, ← subsetMass_def,
            div_self hS.ne', ENNReal.ofReal_one]) := by rfl

/-- Pointwise evaluation of `restrictRenormPMF P S hS` on `j ∈ S`. -/
theorem restrictRenormPMF_apply_mem {P : PMF V} {S : Finset V} (hS : 0 < subsetMass P S)
    {j : V} (hj : j ∈ S) :
    restrictRenormPMF P S hS j = ENNReal.ofReal ((P j).toReal / subsetMass P S) := by
  change @ite ℝ≥0∞ (j ∈ S) (Classical.propDecidable _)
    (ENNReal.ofReal ((P j).toReal / subsetMass P S)) 0 = _
  rw [ite_eq_left hj]

/-- Pointwise evaluation of `restrictRenormPMF P S hS` outside `S`. -/
theorem restrictRenormPMF_apply_notMem {P : PMF V} {S : Finset V} (hS : 0 < subsetMass P S)
    {j : V} (hj : j ∉ S) :
    restrictRenormPMF P S hS j = 0 := by
  change @ite ℝ≥0∞ (j ∈ S) (Classical.propDecidable _)
    (ENNReal.ofReal ((P j).toReal / subsetMass P S)) 0 = 0
  rw [ite_eq_right hj]

/-- Real-valued pointwise evaluation of `restrictRenormPMF P S hS` on `j ∈ S`. -/
theorem restrictRenormPMF_apply_toReal_mem {P : PMF V} {S : Finset V} (hS : 0 < subsetMass P S)
    {j : V} (hj : j ∈ S) :
    (restrictRenormPMF P S hS j).toReal = (P j).toReal / subsetMass P S := by
  rw [restrictRenormPMF_apply_mem hS hj,
    ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hS.le)]

/-- Real-valued pointwise evaluation of `restrictRenormPMF P S hS` outside `S`. -/
theorem restrictRenormPMF_apply_toReal_notMem {P : PMF V} {S : Finset V}
    (hS : 0 < subsetMass P S) {j : V} (hj : j ∉ S) :
    (restrictRenormPMF P S hS j).toReal = 0 := by
  rw [restrictRenormPMF_apply_notMem hS hj, ENNReal.toReal_zero]

/-- Real-valued pointwise evaluation of `restrictRenormPMF P S hS` with decidable membership. -/
theorem restrictRenormPMF_apply_toReal [DecidableEq V] (P : PMF V) (S : Finset V)
    (hS : 0 < subsetMass P S) (j : V) :
    (restrictRenormPMF P S hS j).toReal =
      if j ∈ S then (P j).toReal / subsetMass P S else 0 := by
  by_cases hj : j ∈ S
  · rw [restrictRenormPMF_apply_toReal_mem hS hj, ite_eq_left hj]
  · rw [restrictRenormPMF_apply_toReal_notMem hS hj, ite_eq_right hj]

/-- The support of `restrictRenormPMF P S hS` is `P.support ∩ ↑S`. -/
@[simp]
theorem support_restrictRenormPMF (P : PMF V) (S : Finset V) (hS : 0 < subsetMass P S) :
    (restrictRenormPMF P S hS).support = P.support ∩ ↑S := by
  ext j
  simp only [PMF.mem_support_iff, Set.mem_inter_iff, Finset.mem_coe, ne_eq]
  by_cases hjS : j ∈ S
  · rw [restrictRenormPMF_apply_mem hS hjS, ENNReal.ofReal_eq_zero, not_le,
      div_pos_iff_of_pos_right hS, and_iff_left hjS]
    exact ⟨fun hpos hP0 ↦ by rw [hP0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos,
      fun hPne ↦ ENNReal.toReal_pos hPne (P.apply_ne_top j)⟩
  · rw [restrictRenormPMF_apply_notMem hS hjS]
    simp [hjS]

/-- The support of `restrictRenormPMF P S hS` is contained in `P.support`. -/
theorem support_restrictRenormPMF_subset (P : PMF V) (S : Finset V) (hS : 0 < subsetMass P S) :
    (restrictRenormPMF P S hS).support ⊆ P.support := by
  rw [support_restrictRenormPMF]
  exact Set.inter_subset_left

/-- Any distribution supported in `(restrictRenormPMF P S hS).support` is also supported in
`P.support`. -/
theorem support_subset_of_support_subset_restrictRenormPMF {P Q : PMF V} {S : Finset V}
    {hS : 0 < subsetMass P S} (hQ : Q.support ⊆ (restrictRenormPMF P S hS).support) :
    Q.support ⊆ P.support :=
  hQ.trans (support_restrictRenormPMF_subset P S hS)

/-- Exact discrete KL divergence of `restrictRenormPMF P S hS` relative to `P`:
$D_{\mathrm{KL}}(\hat{P}_S \Vert P) = -\log P(S)$. -/
theorem discreteKLDivPMF_restrictRenormPMF (P : PMF V) (S : Finset V) (hS : 0 < subsetMass P S) :
    discreteKLDivPMF (restrictRenormPMF P S hS) P = -Real.log (subsetMass P S) := by
  set R : PMF V := restrictRenormPMF P S hS
  set M : ℝ := subsetMass P S
  rw [discreteKLDivPMF_eq_sum]
  have hterm : ∀ j : V, (R j).toReal * Real.log ((R j).toReal / (P j).toReal) =
      (R j).toReal * (-Real.log M) := fun j ↦ by
    by_cases hjS : j ∈ S
    · rw [restrictRenormPMF_apply_toReal_mem hS hjS]
      by_cases hPj : P j = 0
      · simp [hPj]
      · have hPpos : 0 < (P j).toReal := ENNReal.toReal_pos hPj (P.apply_ne_top j)
        have hdiv : ((P j).toReal / M) / (P j).toReal = M⁻¹ := by
          field_simp [hPpos.ne', hS.ne']
        rw [hdiv, Real.log_inv]
    · rw [restrictRenormPMF_apply_toReal_notMem hS hjS]
      simp
  simp_rw [hterm, ← Finset.sum_mul, R.sum_toReal_eq_one, one_mul]

/-- Exact $\ell^1$ total-variation distance between `restrictRenormPMF P S hS` and `P`:
$D_{\mathrm{TV}}(\hat{P}_S \Vert P) = 2 (1 - P(S))$. -/
theorem tvDistL1_restrictRenormPMF (P : PMF V) (S : Finset V) (hS : 0 < subsetMass P S) :
    tvDistL1 (restrictRenormPMF P S hS) P = 2 * (1 - subsetMass P S) := by
  classical
  set R : PMF V := restrictRenormPMF P S hS
  set M : ℝ := subsetMass P S
  have hM_le : M ≤ 1 := subsetMass_le_one P S
  rw [tvDistL1_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : V ↦ j ∈ S)]
  have hin : ∑ j ∈ Finset.univ.filter (fun j : V ↦ j ∈ S), |(R j).toReal - (P j).toReal| =
      1 - M := by
    have hcongr : ∑ j ∈ Finset.univ.filter (fun j : V ↦ j ∈ S), |(R j).toReal - (P j).toReal| =
        ∑ j ∈ S, ((P j).toReal / M - (P j).toReal) := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [restrictRenormPMF_apply_toReal_mem hS hj]
      have hle : (P j).toReal ≤ (P j).toReal / M := by
        rw [le_div_iff₀ hS]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg hM_le
      exact abs_of_nonneg (sub_nonneg.mpr hle)
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.sum_div, ← subsetMass_def,
      div_self hS.ne']
  have hout : ∑ j ∈ Finset.univ.filter (fun j : V ↦ ¬ j ∈ S), |(R j).toReal - (P j).toReal| =
      1 - M := by
    have hcongr :
        ∑ j ∈ Finset.univ.filter (fun j : V ↦ ¬ j ∈ S), |(R j).toReal - (P j).toReal| =
          ∑ j ∈ Finset.univ.filter (fun j : V ↦ ¬ j ∈ S), (P j).toReal := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_not : j ∉ S := (Finset.mem_filter.mp hj).2
      rw [restrictRenormPMF_apply_toReal_notMem hS hj_not, zero_sub, abs_neg,
        abs_of_nonneg ENNReal.toReal_nonneg]
    have hcompl : (∑ j ∈ Finset.univ.filter (fun j : V ↦ j ∈ S), (P j).toReal) +
        (∑ j ∈ Finset.univ.filter (fun j : V ↦ ¬ j ∈ S), (P j).toReal) = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, P.sum_toReal_eq_one]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← subsetMass_def] at hcompl
    rw [hcongr]
    linarith
  rw [hin, hout]
  ring

/-- **General two-stage KL divergence additivity**: for any distribution `Q : PMF V` supported in
`(restrictRenormPMF P S hS).support`, the KL divergence from `Q` to `P` decomposes as the sum of
the truncation KL divergence and the second-stage KL divergence relative to `restrictRenormPMF`. -/
theorem klDiv_additivity_restrictRenormPMF {P Q : PMF V} {S : Finset V}
    {hS : 0 < subsetMass P S} (hQ : Q.support ⊆ (restrictRenormPMF P S hS).support) :
    discreteKLDivPMF Q P =
      discreteKLDivPMF (restrictRenormPMF P S hS) P +
        discreteKLDivPMF Q (restrictRenormPMF P S hS) := by
  set R : PMF V := restrictRenormPMF P S hS
  set M : ℝ := subsetMass P S
  rw [discreteKLDivPMF_restrictRenormPMF P S hS, discreteKLDivPMF_eq_sum, discreteKLDivPMF_eq_sum]
  have hlog_sum : -Real.log M = ∑ j : V, (Q j).toReal * (-Real.log M) := by
    rw [← Finset.sum_mul, Q.sum_toReal_eq_one, one_mul]
  rw [hlog_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hQj : Q j = 0
  · simp [hQj]
  · have hjR : j ∈ R.support := hQ ((Q.mem_support_iff j).2 hQj)
    rw [support_restrictRenormPMF] at hjR
    rcases hjR with ⟨hjP, hjS⟩
    have hPj : P j ≠ 0 := (P.mem_support_iff j).1 hjP
    have hQpos : 0 < (Q j).toReal := ENNReal.toReal_pos hQj (Q.apply_ne_top j)
    have hPpos : 0 < (P j).toReal := ENNReal.toReal_pos hPj (P.apply_ne_top j)
    rw [restrictRenormPMF_apply_toReal_mem hS hjS]
    have hdiv : (Q j).toReal / ((P j).toReal / M) = ((Q j).toReal / (P j).toReal) * M := by
      field_simp [hPpos.ne', hS.ne']
    rw [hdiv, Real.log_mul (div_pos hQpos hPpos).ne' hS.ne']
    ring

end SubsetTruncation

section PrefixTruncation

variable {N : ℕ}

/-- Cumulative probability mass of the first `n` indices `{j : Fin N | j.1 < n}` under `P`. -/
def prefixMass (P : PMF (Fin N)) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < n), (P j).toReal

/-- Definitional unfolding of `prefixMass`. -/
lemma prefixMass_def (P : PMF (Fin N)) (n : ℕ) :
    prefixMass P n = ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < n), (P j).toReal := by rfl

private lemma prefixMass_eq_subsetMass (P : PMF (Fin N)) (n : ℕ) :
    prefixMass P n = subsetMass P (Finset.univ.filter (fun j : Fin N ↦ j.1 < n)) := by rfl

/-- `prefixMass P n` is always nonnegative. -/
theorem prefixMass_nonneg (P : PMF (Fin N)) (n : ℕ) : 0 ≤ prefixMass P n :=
  subsetMass_nonneg P _

/-- `prefixMass P n` is at most `1`. -/
theorem prefixMass_le_one (P : PMF (Fin N)) (n : ℕ) : prefixMass P n ≤ 1 :=
  subsetMass_le_one P _

/-- `prefixMass P 0` vanishes. -/
@[simp, grind =]
lemma prefixMass_zero (P : PMF (Fin N)) : prefixMass P 0 = 0 := by
  simp [prefixMass_def]

/-- For `N ≤ n`, `prefixMass P n` equals `1`. -/
theorem prefixMass_of_ge_card (P : PMF (Fin N)) {n : ℕ} (hn : N ≤ n) :
    prefixMass P n = 1 := by
  have huniv : Finset.univ.filter (fun j : Fin N ↦ j.1 < n) = Finset.univ := by
    ext j
    simp [lt_of_lt_of_le j.2 hn]
  rw [prefixMass_eq_subsetMass, huniv, subsetMass_univ]

/-- `prefixMass P N` equals `1`. -/
@[simp, grind =]
lemma prefixMass_card (P : PMF (Fin N)) : prefixMass P N = 1 :=
  prefixMass_of_ge_card P le_rfl

/-- `prefixMass P` is monotone in the prefix length `n`. -/
theorem monotone_prefixMass (P : PMF (Fin N)) : Monotone (prefixMass P) := by
  intro m n hmn
  rw [prefixMass_eq_subsetMass, prefixMass_eq_subsetMass]
  exact subsetMass_mono fun _ hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hmn⟩

/-- One-step recurrence for `prefixMass P (n + 1)`. -/
theorem prefixMass_succ (P : PMF (Fin N)) (n : ℕ) :
    prefixMass P (n + 1) = prefixMass P n + if h : n < N then (P ⟨n, h⟩).toReal else 0 := by
  split_ifs with hn
  · have hfilter : Finset.univ.filter (fun j : Fin N ↦ j.1 < n + 1) =
        insert ⟨n, hn⟩ (Finset.univ.filter (fun j : Fin N ↦ j.1 < n)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨n, hn⟩ : Fin N) ∉ Finset.univ.filter (fun j : Fin N ↦ j.1 < n) := by
      simp
    rw [prefixMass_def, hfilter, Finset.sum_insert hnotmem, ← prefixMass_def, add_comm]
  · have hge : N ≤ n := Nat.le_of_not_lt hn
    rw [prefixMass_of_ge_card P (Nat.le_succ_of_le hge), prefixMass_of_ge_card P hge, add_zero]

/-- Prefix vocabulary truncation index $N_\epsilon = \min \{ n \in \mathbb{N} \mid
\sum_{j < n} P(j) \ge 1 - \epsilon \}$ for `0 ≤ ε`, defaulting to `N` when `ε < 0`. -/
def truncCount (P : PMF (Fin N)) (ε : ℝ) : ℕ :=
  @dite ℕ (0 ≤ ε) (Classical.propDecidable _)
    (fun hε ↦ @Nat.find (fun n ↦ 1 - ε ≤ prefixMass P n)
      (Classical.decPred _) ⟨N, by rw [prefixMass_card]; linarith⟩)
    (fun _ ↦ N)

/-- Definitional unfolding of `truncCount`. -/
lemma truncCount_def (P : PMF (Fin N)) (ε : ℝ) :
    truncCount P ε =
      @dite ℕ (0 ≤ ε) (Classical.propDecidable _)
        (fun hε ↦ @Nat.find (fun n ↦ 1 - ε ≤ prefixMass P n)
          (Classical.decPred _) ⟨N, by rw [prefixMass_card]; linarith⟩)
        (fun _ ↦ N) := by rfl

/-- When `ε < 0`, `truncCount P ε` defaults to `N`. -/
theorem truncCount_of_neg (P : PMF (Fin N)) {ε : ℝ} (hε : ε < 0) :
    truncCount P ε = N := by
  rw [truncCount_def, dite_eq_right (not_le.mpr hε)]

/-- For `0 ≤ ε`, `truncCount P ε` is at most the vocabulary size `N`. -/
theorem truncCount_le_card (P : PMF (Fin N)) {ε : ℝ} (hε : 0 ≤ ε) :
    truncCount P ε ≤ N := by
  rw [truncCount_def, dite_eq_left hε]
  by_contra hnot
  have hmin := @Nat.find_min (fun n ↦ 1 - ε ≤ prefixMass P n) (Classical.decPred _) _ N
    (Nat.lt_of_not_ge hnot)
  rw [prefixMass_card] at hmin
  linarith

/-- For `0 ≤ ε`, the first `truncCount P ε` tokens capture at least `1 - ε` probability mass. -/
theorem one_sub_le_prefixMass_truncCount (P : PMF (Fin N)) {ε : ℝ} (hε : 0 ≤ ε) :
    1 - ε ≤ prefixMass P (truncCount P ε) := by
  rw [truncCount_def, dite_eq_left hε]
  exact @Nat.find_spec (fun n ↦ 1 - ε ≤ prefixMass P n) (Classical.decPred _) _

/-- Minimality of `truncCount P ε`: any strictly smaller prefix `m < truncCount P ε` has mass
strictly below `1 - ε`. -/
theorem truncCount_minimal (P : PMF (Fin N)) {ε : ℝ} (hε : 0 ≤ ε) {m : ℕ}
    (hm : m < truncCount P ε) : prefixMass P m < 1 - ε := by
  rw [truncCount_def, dite_eq_left hε] at hm
  exact not_le.mp (@Nat.find_min (fun n ↦ 1 - ε ≤ prefixMass P n) (Classical.decPred _) _ m hm)

/-- Characterization of `truncCount P ε ≤ n` for `0 ≤ ε`. -/
theorem truncCount_le_iff (P : PMF (Fin N)) {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    truncCount P ε ≤ n ↔ 1 - ε ≤ prefixMass P n := by
  refine ⟨fun hle ↦ (one_sub_le_prefixMass_truncCount P hε).trans (monotone_prefixMass P hle),
    fun hmass ↦ ?_⟩
  by_contra hnot
  exact not_lt_of_ge hmass (truncCount_minimal P hε (lt_of_not_ge hnot))

/-- For `0 ≤ ε < 1`, at least one token is retained (`1 ≤ truncCount P ε`). -/
theorem one_le_truncCount (P : PMF (Fin N)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    1 ≤ truncCount P ε := by
  by_contra hlt
  have h0 : truncCount P ε = 0 := by omega
  have hmass := one_sub_le_prefixMass_truncCount P hε0
  rw [h0, prefixMass_zero] at hmass
  linarith

/-- If `P` is sorted in descending order and `0 ≤ ε`, every index strictly below `truncCount P ε`
belongs to `P.support`. -/
theorem mem_support_of_lt_truncCount_of_sorted {P : PMF (Fin N)} {ε : ℝ} (hε : 0 ≤ ε)
    (hsort : ∀ j k : Fin N, j < k → (P k).toReal ≤ (P j).toReal)
    {j : Fin N} (hj : j.1 < truncCount P ε) : j ∈ P.support := by
  rw [PMF.mem_support_iff]
  intro hPj0
  have htail : ∀ k : Fin N, ¬ k.1 < j.1 → (P k).toReal = 0 := by
    intro k hk
    have hjk : j.1 ≤ k.1 := Nat.le_of_not_lt hk
    rcases eq_or_lt_of_le hjk with heq | hlt
    · have hkj : k = j := Fin.ext heq.symm
      rw [hkj, hPj0, ENNReal.toReal_zero]
    · have hle := hsort j k hlt
      rw [hPj0, ENNReal.toReal_zero] at hle
      exact le_antisymm hle ENNReal.toReal_nonneg
  have hsum : prefixMass P j.1 = 1 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin N ↦ k.1 < j.1) (fun k : Fin N ↦ (P k).toReal)
    rw [P.sum_toReal_eq_one, ← prefixMass_def] at hsplit
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬ k.1 < j.1), (P k).toReal = 0 :=
      Finset.sum_eq_zero fun k hk ↦ htail k (Finset.mem_filter.mp hk).2
    linarith
  have hmin := truncCount_minimal P hε hj
  linarith

/-- When `P` is sorted in descending order and `0 ≤ ε`, the truncation count `truncCount P ε`
does not exceed the support cardinality `supportCard P`. -/
theorem truncCount_le_supportCard_of_sorted {P : PMF (Fin N)} {ε : ℝ} (hε : 0 ≤ ε)
    (hsort : ∀ j k : Fin N, j < k → (P k).toReal ≤ (P j).toReal) :
    truncCount P ε ≤ supportCard P := by
  classical
  have hk_le : truncCount P ε ≤ N := truncCount_le_card P hε
  set S_cut : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ j.1 < truncCount P ε)
  set S_supp : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ P j ≠ 0)
  have hsub : S_cut ⊆ S_supp := by
    intro j hj
    have hjlt : j.1 < truncCount P ε := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      (P.mem_support_iff j).1 (mem_support_of_lt_truncCount_of_sorted hε hsort hjlt)⟩
  have hcard_cut : S_cut.card = truncCount P ε := by
    have himg : S_cut = Finset.univ.image (Fin.castLE hk_le) := by
      ext j
      simp only [S_cut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
    rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hk_le),
      Finset.card_univ, Fintype.card_fin]
  have hcard_supp : S_supp.card = supportCard P := by
    have hcoe : (↑S_supp : Set (Fin N)) = P.support := by
      ext j
      simp [S_supp, PMF.mem_support_iff]
    rw [supportCard_def, ← hcoe, Set.ncard_coe_finset]
  calc truncCount P ε = S_cut.card := hcard_cut.symm
    _ ≤ S_supp.card := Finset.card_le_card hsub
    _ = supportCard P := hcard_supp

/-- Total probability mass retained by the `truncCount P ε` prefix truncation. -/
def truncMass (P : PMF (Fin N)) (ε : ℝ) : ℝ := prefixMass P (truncCount P ε)

/-- Definitional unfolding of `truncMass`. -/
lemma truncMass_def (P : PMF (Fin N)) (ε : ℝ) :
    truncMass P ε = prefixMass P (truncCount P ε) := by rfl

/-- For `0 ≤ ε`, `1 - ε ≤ truncMass P ε`. -/
theorem one_sub_le_truncMass (P : PMF (Fin N)) {ε : ℝ} (hε : 0 ≤ ε) :
    1 - ε ≤ truncMass P ε :=
  one_sub_le_prefixMass_truncCount P hε

/-- For `0 ≤ ε < 1`, the retained prefix mass `truncMass P ε` is strictly positive. -/
theorem truncMass_pos (P : PMF (Fin N)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    0 < truncMass P ε := by
  linarith [one_sub_le_truncMass P hε0]

/-- `truncMass P ε` is at most `1`. -/
theorem truncMass_le_one (P : PMF (Fin N)) (ε : ℝ) : truncMass P ε ≤ 1 :=
  prefixMass_le_one P (truncCount P ε)

/-- Renormalized $\epsilon$-cutoff probability mass function on `Fin N`, restricting `P` to the
first `truncCount P ε` indices and dividing by `truncMass P ε`. -/
def cutoffPMF (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) : PMF (Fin N) :=
  restrictRenormPMF P (Finset.univ.filter (fun j : Fin N ↦ j.1 < truncCount P ε))
    (by
      rw [subsetMass_def, ← prefixMass_def, ← truncMass_def]
      exact truncMass_pos P hε0 hε1)

/-- Definitional unfolding of `cutoffPMF`. -/
lemma cutoffPMF_def (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    cutoffPMF P ε hε0 hε1 =
      restrictRenormPMF P (Finset.univ.filter (fun j : Fin N ↦ j.1 < truncCount P ε))
        (by
          rw [subsetMass_def, ← prefixMass_def, ← truncMass_def]
          exact truncMass_pos P hε0 hε1) := by rfl

/-- Pointwise evaluation of `cutoffPMF P ε hε0 hε1` on retained indices `j.1 < truncCount P ε`. -/
theorem cutoffPMF_apply_of_lt (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {j : Fin N} (hj : j.1 < truncCount P ε) :
    cutoffPMF P ε hε0 hε1 j = ENNReal.ofReal ((P j).toReal / truncMass P ε) := by
  rw [cutoffPMF_def,
    restrictRenormPMF_apply_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩),
    subsetMass_def, ← prefixMass_def, ← truncMass_def]

/-- Pointwise evaluation of `cutoffPMF P ε hε0 hε1` on truncated indices `truncCount P ε ≤ j.1`. -/
theorem cutoffPMF_apply_of_ge (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {j : Fin N} (hj : truncCount P ε ≤ j.1) :
    cutoffPMF P ε hε0 hε1 j = 0 := by
  rw [cutoffPMF_def, restrictRenormPMF_apply_notMem _ (by simp [not_lt.mpr hj])]

/-- Real-valued pointwise evaluation of `cutoffPMF P ε hε0 hε1`. -/
theorem cutoffPMF_apply_toReal (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (j : Fin N) :
    (cutoffPMF P ε hε0 hε1 j).toReal =
      if j.1 < truncCount P ε then (P j).toReal / truncMass P ε else 0 := by
  rw [cutoffPMF_def, restrictRenormPMF_apply_toReal, subsetMass_def, ← prefixMass_def,
    ← truncMass_def]
  by_cases hj : j.1 < truncCount P ε <;> simp [hj]

/-- Support characterization of `cutoffPMF P ε hε0 hε1`. -/
@[simp]
theorem support_cutoffPMF (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (cutoffPMF P ε hε0 hε1).support =
      P.support ∩ {j : Fin N | j.1 < truncCount P ε} := by
  rw [cutoffPMF_def, support_restrictRenormPMF]
  ext j
  simp

/-- The support of `cutoffPMF P ε hε0 hε1` is contained in `P.support`. -/
theorem support_cutoffPMF_subset (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (cutoffPMF P ε hε0 hε1).support ⊆ P.support := by
  rw [support_cutoffPMF]
  exact Set.inter_subset_left

/-- When `P` is sorted in descending order, the support of `cutoffPMF P ε hε0 hε1` is exactly
`{j : Fin N | j.1 < truncCount P ε}`. -/
theorem support_cutoffPMF_of_sorted {P : PMF (Fin N)} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hsort : ∀ j k : Fin N, j < k → (P k).toReal ≤ (P j).toReal) :
    (cutoffPMF P ε hε0 hε1).support = {j : Fin N | j.1 < truncCount P ε} := by
  rw [support_cutoffPMF]
  exact Set.inter_eq_right.mpr fun j hj ↦ mem_support_of_lt_truncCount_of_sorted hε0 hsort hj

end PrefixTruncation

section TwoStageKLAndTV

variable {N : ℕ}

/-- Exact discrete KL divergence of the truncated distribution `cutoffPMF P ε hε0 hε1` relative
to `P`: $D_{\mathrm{KL}}(\hat{P}(\epsilon) \Vert P) = -\log \mathrm{truncMass}(P, \epsilon)$. -/
theorem discreteKLDivPMF_cutoffPMF (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    discreteKLDivPMF (cutoffPMF P ε hε0 hε1) P = -Real.log (truncMass P ε) := by
  rw [cutoffPMF_def, discreteKLDivPMF_restrictRenormPMF, subsetMass_def, ← prefixMass_def,
    ← truncMass_def]

/-- Nonnegativity of `discreteKLDivPMF (cutoffPMF P ε hε0 hε1) P`. -/
theorem discreteKLDivPMF_cutoffPMF_nonneg (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) :
    0 ≤ discreteKLDivPMF (cutoffPMF P ε hε0 hε1) P :=
  discreteKLDivPMF_nonneg (support_cutoffPMF_subset P ε hε0 hε1)

/-- Upper bound $D_{\mathrm{KL}}(\hat{P}(\epsilon) \Vert P) \le -\log(1 - \epsilon)$ on the
truncation KL divergence. -/
theorem discreteKLDivPMF_cutoffPMF_le (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    discreteKLDivPMF (cutoffPMF P ε hε0 hε1) P ≤ -Real.log (1 - ε) := by
  rw [discreteKLDivPMF_cutoffPMF]
  exact neg_le_neg (Real.log_le_log (sub_pos.mpr hε1) (one_sub_le_truncMass P hε0))

/-- **Two-stage KL divergence additivity**: for any `Q : PMF (Fin N)` supported in
`(cutoffPMF P ε hε0 hε1).support`,
$D_{\mathrm{KL}}(Q \Vert P) = D_{\mathrm{KL}}(\hat{P}(\epsilon) \Vert P) +
D_{\mathrm{KL}}(Q \Vert \hat{P}(\epsilon))$. -/
theorem theorem_kl_additive_cutoff {P Q : PMF (Fin N)} {ε : ℝ} {hε0 : 0 ≤ ε} {hε1 : ε < 1}
    (hQ : Q.support ⊆ (cutoffPMF P ε hε0 hε1).support) :
    discreteKLDivPMF Q P =
      discreteKLDivPMF (cutoffPMF P ε hε0 hε1) P +
        discreteKLDivPMF Q (cutoffPMF P ε hε0 hε1) := by
  rw [cutoffPMF_def] at hQ ⊢
  exact klDiv_additivity_restrictRenormPMF hQ

/-- **Two-stage KL divergence additivity for descending-sorted `P`**: if `P` is sorted in
descending order and `Q` vanishes on all truncated indices `truncCount P ε ≤ j.1`, then KL
divergence decomposes additively across the truncation and adjustment stages. -/
theorem theorem_kl_additive_cutoff_of_sorted {P Q : PMF (Fin N)} {ε : ℝ}
    {hε0 : 0 ≤ ε} {hε1 : ε < 1}
    (hsort : ∀ j k : Fin N, j < k → (P k).toReal ≤ (P j).toReal)
    (hQzero : ∀ j : Fin N, truncCount P ε ≤ j.1 → Q j = 0) :
    discreteKLDivPMF Q P =
      discreteKLDivPMF (cutoffPMF P ε hε0 hε1) P +
        discreteKLDivPMF Q (cutoffPMF P ε hε0 hε1) := by
  refine theorem_kl_additive_cutoff fun j hj ↦ ?_
  rw [support_cutoffPMF_of_sorted ε hε0 hε1 hsort, Set.mem_ofPred_eq]
  by_contra hnot
  exact (Q.mem_support_iff j).1 hj (hQzero j (Nat.le_of_not_lt hnot))

/-- **Two-stage KL additivity under temperature scaling**: applying `tempScale` at any
temperature `T : ℝ` to the truncated distribution `cutoffPMF P ε hε0 hε1` satisfies exact KL
additivity relative to `P`. -/
theorem theorem_kl_additive_tempScale_cutoff (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) (T : ℝ) :
    discreteKLDivPMF (tempScale (cutoffPMF P ε hε0 hε1) T) P =
      discreteKLDivPMF (cutoffPMF P ε hε0 hε1) P +
        discreteKLDivPMF (tempScale (cutoffPMF P ε hε0 hε1) T) (cutoffPMF P ε hε0 hε1) :=
  theorem_kl_additive_cutoff (support_tempScale (cutoffPMF P ε hε0 hε1) T).subset

/-- **Total KL budget guarantee from exact residual budget**: if `Q` is supported in
`cutoffPMF P ε hε0 hε1` and its second-stage KL divergence does not exceed
$\delta - D_{\mathrm{KL}}(\hat{P}(\epsilon) \Vert P)$, then $D_{\mathrm{KL}}(Q \Vert P) \le \delta$.
-/
theorem discreteKLDivPMF_le_of_cutoff_budget {P Q : PMF (Fin N)} {ε : ℝ}
    {hε0 : 0 ≤ ε} {hε1 : ε < 1} {δ : ℝ}
    (hQ : Q.support ⊆ (cutoffPMF P ε hε0 hε1).support)
    (hδ : discreteKLDivPMF Q (cutoffPMF P ε hε0 hε1) ≤
      δ - discreteKLDivPMF (cutoffPMF P ε hε0 hε1) P) :
    discreteKLDivPMF Q P ≤ δ := by
  rw [theorem_kl_additive_cutoff hQ]
  linarith

/-- **Total KL budget guarantee from logarithmic residual budget**: if `Q` is supported in
`cutoffPMF P ε hε0 hε1` and its second-stage KL divergence does not exceed
$\delta - (-\log(1 - \epsilon))$, then $D_{\mathrm{KL}}(Q \Vert P) \le \delta$. -/
theorem discreteKLDivPMF_le_of_cutoff_log_budget {P Q : PMF (Fin N)} {ε : ℝ}
    {hε0 : 0 ≤ ε} {hε1 : ε < 1} {δ : ℝ}
    (hQ : Q.support ⊆ (cutoffPMF P ε hε0 hε1).support)
    (hδ : discreteKLDivPMF Q (cutoffPMF P ε hε0 hε1) ≤ δ - (-Real.log (1 - ε))) :
    discreteKLDivPMF Q P ≤ δ := by
  rw [theorem_kl_additive_cutoff hQ]
  linarith [discreteKLDivPMF_cutoffPMF_le P ε hε0 hε1]

/-- **Arbitrary-base two-stage KL divergence additivity**: for any logarithm base `b : ℝ`,
`discreteKLDivBase b` decomposes additively across the truncation and adjustment stages. -/
theorem discreteKLDivBase_cutoff_additivity (b : ℝ) {P Q : PMF (Fin N)} {ε : ℝ}
    {hε0 : 0 ≤ ε} {hε1 : ε < 1}
    (hQ : Q.support ⊆ (cutoffPMF P ε hε0 hε1).support) :
    discreteKLDivBase b Q P =
      discreteKLDivBase b (cutoffPMF P ε hε0 hε1) P +
        discreteKLDivBase b Q (cutoffPMF P ε hε0 hε1) := by
  rw [discreteKLDivBase_def, discreteKLDivBase_def, discreteKLDivBase_def,
    theorem_kl_additive_cutoff hQ, mul_add]

/-- Exact $\ell^1$ total-variation distance between `cutoffPMF P ε hε0 hε1` and `P`:
$D_{\mathrm{TV}}(\hat{P}(\epsilon) \Vert P) = 2 (1 - \mathrm{truncMass}(P, \epsilon))$. -/
theorem tvDistL1_cutoffPMF (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    tvDistL1 (cutoffPMF P ε hε0 hε1) P = 2 * (1 - truncMass P ε) := by
  rw [cutoffPMF_def, tvDistL1_restrictRenormPMF, subsetMass_def, ← prefixMass_def,
    ← truncMass_def]

/-- Upper bound $D_{\mathrm{TV}}(\hat{P}(\epsilon) \Vert P) \le 2 \epsilon$ on the truncation
$\ell^1$ total-variation distance. -/
theorem tvDistL1_cutoffPMF_le (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    tvDistL1 (cutoffPMF P ε hε0 hε1) P ≤ 2 * ε := by
  rw [tvDistL1_cutoffPMF]
  linarith [one_sub_le_truncMass P hε0]

/-- **Two-stage $\ell^1$ total-variation upper bound in terms of retained mass**: for any
`Q : PMF (Fin N)`,
$D_{\mathrm{TV}}(Q \Vert P) \le 2(1 - \mathrm{truncMass}(P, \epsilon)) +
D_{\mathrm{TV}}(Q \Vert \hat{P}(\epsilon))$. -/
theorem tvDistL1_two_stage_le_truncMass (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) (Q : PMF (Fin N)) :
    tvDistL1 Q P ≤
      2 * (1 - truncMass P ε) + tvDistL1 Q (cutoffPMF P ε hε0 hε1) := by
  have htri := tvDistL1_triangle Q (cutoffPMF P ε hε0 hε1) P
  rw [tvDistL1_cutoffPMF] at htri
  linarith

/-- **Two-stage $\ell^1$ total-variation upper bound in terms of $\epsilon$**: for any
`Q : PMF (Fin N)`,
$D_{\mathrm{TV}}(Q \Vert P) \le 2\epsilon + D_{\mathrm{TV}}(Q \Vert \hat{P}(\epsilon))$. -/
theorem tvDistL1_two_stage_le (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (Q : PMF (Fin N)) :
    tvDistL1 Q P ≤ 2 * ε + tvDistL1 Q (cutoffPMF P ε hε0 hε1) := by
  linarith [tvDistL1_two_stage_le_truncMass P ε hε0 hε1 Q, one_sub_le_truncMass P hε0]

/-- **Total TV budget guarantee**: if $D_{\mathrm{TV}}(Q \Vert \hat{P}(\epsilon)) \le
\delta - 2\epsilon$, then $D_{\mathrm{TV}}(Q \Vert P) \le \delta$. -/
theorem tvDistL1_le_of_cutoff_budget {P Q : PMF (Fin N)} {ε : ℝ}
    {hε0 : 0 ≤ ε} {hε1 : ε < 1} {δ : ℝ}
    (hδ : tvDistL1 Q (cutoffPMF P ε hε0 hε1) ≤ δ - 2 * ε) :
    tvDistL1 Q P ≤ δ := by
  linarith [tvDistL1_two_stage_le P ε hε0 hε1 Q]

/-- When the retained mass equals `1 - ε` exactly, `cutoffPMF` scales each retained mass by
`(1 - ε)⁻¹`. -/
theorem cutoffPMF_apply_toReal_of_truncMass_eq {P : PMF (Fin N)} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hmass : truncMass P ε = 1 - ε) (j : Fin N) :
    (cutoffPMF P ε hε0 hε1 j).toReal =
      if j.1 < truncCount P ε then (P j).toReal / (1 - ε) else 0 := by
  rw [cutoffPMF_apply_toReal, hmass]

/-- When `truncMass P ε = 1 - ε`, the truncation KL divergence equals `-Real.log (1 - ε)`. -/
theorem discreteKLDivPMF_cutoffPMF_of_truncMass_eq {P : PMF (Fin N)} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hmass : truncMass P ε = 1 - ε) :
    discreteKLDivPMF (cutoffPMF P ε hε0 hε1) P = -Real.log (1 - ε) := by
  rw [discreteKLDivPMF_cutoffPMF, hmass]

/-- When `truncMass P ε = 1 - ε`, the truncation $\ell^1$ total-variation distance equals
`2 * ε`. -/
theorem tvDistL1_cutoffPMF_of_truncMass_eq {P : PMF (Fin N)} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hmass : truncMass P ε = 1 - ε) :
    tvDistL1 (cutoffPMF P ε hε0 hε1) P = 2 * ε := by
  rw [tvDistL1_cutoffPMF, hmass]; ring

/-- Coupled two-stage KL-optimal distribution `klOptimalDist (cutoffPMF P ε hε0 hε1) δ_hat`
obtained by optimizing the second-stage KL budget `δ_hat` on the truncated distribution. -/
def twoStageKLOptimalDist (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (δ_hat : ℝ) : PMF (Fin N) :=
  klOptimalDist (cutoffPMF P ε hε0 hε1) δ_hat

/-- Definitional unfolding of `twoStageKLOptimalDist`. -/
lemma twoStageKLOptimalDist_def (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (δ_hat : ℝ) :
    twoStageKLOptimalDist P ε hε0 hε1 δ_hat =
      klOptimalDist (cutoffPMF P ε hε0 hε1) δ_hat := by rfl

/-- Support preservation of `twoStageKLOptimalDist` on `(cutoffPMF P ε hε0 hε1).support`. -/
@[simp]
theorem support_twoStageKLOptimalDist (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (δ_hat : ℝ) :
    (twoStageKLOptimalDist P ε hε0 hε1 δ_hat).support =
      (cutoffPMF P ε hε0 hε1).support :=
  support_klOptimalDist (cutoffPMF P ε hε0 hε1) δ_hat

/-- **Two-stage KL additivity for the coupled KL-optimal solution**: for any second-stage budget
`δ_hat : ℝ`, `Q = twoStageKLOptimalDist P ε hε0 hε1 δ_hat` satisfies
$D_{\mathrm{KL}}(Q \Vert P) = D_{\mathrm{KL}}(\hat{P}(\epsilon) \Vert P) +
D_{\mathrm{KL}}(Q \Vert \hat{P}(\epsilon))$. -/
theorem theorem_kl_additive_twoStageKLOptimalDist (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) (δ_hat : ℝ) :
    discreteKLDivPMF (twoStageKLOptimalDist P ε hε0 hε1 δ_hat) P =
      discreteKLDivPMF (cutoffPMF P ε hε0 hε1) P +
        discreteKLDivPMF (twoStageKLOptimalDist P ε hε0 hε1 δ_hat)
          (cutoffPMF P ε hε0 hε1) :=
  theorem_kl_additive_cutoff (support_twoStageKLOptimalDist P ε hε0 hε1 δ_hat).subset

/-- Whenever the total budget `δ` covers the truncation cost
`discreteKLDivPMF (cutoffPMF P ε hε0 hε1) P ≤ δ`, `twoStageKLOptimalDist` with residual budget
`δ - discreteKLDivPMF (cutoffPMF P ε hε0 hε1) P` is KL-feasible relative to `P`. -/
theorem isKLFeasible_twoStageKLOptimalDist {P : PMF (Fin N)} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) {δ : ℝ}
    (hδ : discreteKLDivPMF (cutoffPMF P ε hε0 hε1) P ≤ δ) :
    IsKLFeasible P δ
      (twoStageKLOptimalDist P ε hε0 hε1 (δ - discreteKLDivPMF (cutoffPMF P ε hε0 hε1) P)) := by
  set P_cut := cutoffPMF P ε hε0 hε1
  have hfe := (isKLFeasible_iff P_cut (δ - discreteKLDivPMF P_cut P)
    (twoStageKLOptimalDist P ε hε0 hε1 (δ - discreteKLDivPMF P_cut P))).1
    (by rw [twoStageKLOptimalDist_def]; exact isKLFeasible_klOptimalDist P_cut (sub_nonneg.mpr hδ))
  exact (isKLFeasible_iff P δ _).2 ⟨hfe.1.trans (support_cutoffPMF_subset P ε hε0 hε1),
    discreteKLDivPMF_le_of_cutoff_budget hfe.1 hfe.2⟩

/-- **Global entropy optimality of two-stage OD-KL on the truncated vocabulary**: when
`discreteKLDivPMF (cutoffPMF P ε hε0 hε1) P ≤ δ`, `twoStageKLOptimalDist` with residual budget
`δ - discreteKLDivPMF (cutoffPMF P ε hε0 hε1) P` maximizes Shannon entropy over all `Q` supported
in `(cutoffPMF P ε hε0 hε1).support` satisfying `discreteKLDivPMF Q P ≤ δ`. -/
theorem pmfShannonEntropyReal_le_twoStageKLOptimalDist {P Q : PMF (Fin N)} {ε : ℝ}
    {hε0 : 0 ≤ ε} {hε1 : ε < 1} {δ : ℝ}
    (hδ : discreteKLDivPMF (cutoffPMF P ε hε0 hε1) P ≤ δ)
    (hQsupp : Q.support ⊆ (cutoffPMF P ε hε0 hε1).support)
    (hQkl : discreteKLDivPMF Q P ≤ δ) :
    InformationTheory.pmfShannonEntropyReal Q ≤
      InformationTheory.pmfShannonEntropyReal
        (twoStageKLOptimalDist P ε hε0 hε1 (δ - discreteKLDivPMF (cutoffPMF P ε hε0 hε1) P)) := by
  set P_cut := cutoffPMF P ε hε0 hε1
  have hadd := theorem_kl_additive_cutoff hQsupp
  have hfe : IsKLFeasible P_cut (δ - discreteKLDivPMF P_cut P) Q :=
    (isKLFeasible_iff P_cut _ Q).2 ⟨hQsupp, by linarith⟩
  rw [twoStageKLOptimalDist_def]
  exact pmfShannonEntropyReal_le_klOptimalDist P_cut (sub_nonneg.mpr hδ) hfe

/-- **Uniqueness of the two-stage OD-KL maximizer on the truncated vocabulary**. -/
theorem pmfShannonEntropyReal_eq_twoStageKLOptimalDist_iff {P Q : PMF (Fin N)} {ε : ℝ}
    {hε0 : 0 ≤ ε} {hε1 : ε < 1} {δ : ℝ}
    (hδ : discreteKLDivPMF (cutoffPMF P ε hε0 hε1) P ≤ δ)
    (hQsupp : Q.support ⊆ (cutoffPMF P ε hε0 hε1).support)
    (hQkl : discreteKLDivPMF Q P ≤ δ) :
    InformationTheory.pmfShannonEntropyReal Q =
      InformationTheory.pmfShannonEntropyReal
        (twoStageKLOptimalDist P ε hε0 hε1 (δ - discreteKLDivPMF (cutoffPMF P ε hε0 hε1) P)) ↔
      Q = twoStageKLOptimalDist P ε hε0 hε1 (δ - discreteKLDivPMF (cutoffPMF P ε hε0 hε1) P) := by
  set P_cut := cutoffPMF P ε hε0 hε1
  have hadd := theorem_kl_additive_cutoff hQsupp
  have hfe : IsKLFeasible P_cut (δ - discreteKLDivPMF P_cut P) Q :=
    (isKLFeasible_iff P_cut _ Q).2 ⟨hQsupp, by linarith⟩
  rw [twoStageKLOptimalDist_def]
  exact pmfShannonEntropyReal_eq_klOptimalDist_iff P_cut (sub_nonneg.mpr hδ) hfe

/-- Coupled two-stage TV-optimal distribution `tvOptimalDist (cutoffPMF P ε hε0 hε1) δ_hat`
obtained by optimizing the second-stage $\ell^1$ total-variation budget `δ_hat` on the truncated
distribution. -/
def twoStageTVOptimalDist (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (δ_hat : ℝ) : PMF (Fin N) :=
  tvOptimalDist (cutoffPMF P ε hε0 hε1) δ_hat

/-- Definitional unfolding of `twoStageTVOptimalDist`. -/
lemma twoStageTVOptimalDist_def (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (δ_hat : ℝ) :
    twoStageTVOptimalDist P ε hε0 hε1 δ_hat =
      tvOptimalDist (cutoffPMF P ε hε0 hε1) δ_hat := by rfl

/-- Support preservation of `twoStageTVOptimalDist` on `(cutoffPMF P ε hε0 hε1).support`. -/
@[simp]
theorem support_twoStageTVOptimalDist (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (δ_hat : ℝ) :
    (twoStageTVOptimalDist P ε hε0 hε1 δ_hat).support =
      (cutoffPMF P ε hε0 hε1).support :=
  support_tvOptimalDist (cutoffPMF P ε hε0 hε1) δ_hat

/-- **Two-stage OD-TV upper bound**: for `0 ≤ δ_hat`, the overall $\ell^1$ total-variation
distance of `twoStageTVOptimalDist` from `P` is bounded by
`2 * ε + min δ_hat (tvMaxBudget (cutoffPMF P ε hε0 hε1))`. -/
theorem tvDistL1_twoStageTVOptimalDist_le (P : PMF (Fin N)) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) {δ_hat : ℝ} (hδ : 0 ≤ δ_hat) :
    tvDistL1 (twoStageTVOptimalDist P ε hε0 hε1 δ_hat) P ≤
      2 * ε + min δ_hat (tvMaxBudget (cutoffPMF P ε hε0 hε1)) := by
  have htri := tvDistL1_two_stage_le P ε hε0 hε1 (twoStageTVOptimalDist P ε hε0 hε1 δ_hat)
  rw [twoStageTVOptimalDist_def, tvDistL1_tvOptimalDist _ hδ] at htri
  exact htri

/-- Whenever `2 * ε ≤ δ`, `twoStageTVOptimalDist P ε hε0 hε1 (δ - 2 * ε)` is TV-feasible relative
to `P` under total budget `δ`. -/
theorem isTVFeasible_twoStageTVOptimalDist {P : PMF (Fin N)} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) {δ : ℝ} (hδ : 2 * ε ≤ δ) :
    IsTVFeasible P δ (twoStageTVOptimalDist P ε hε0 hε1 (δ - 2 * ε)) := by
  refine (isTVFeasible_iff P δ _).2 ⟨(support_twoStageTVOptimalDist P ε hε0 hε1 _).subset.trans
    (support_cutoffPMF_subset P ε hε0 hε1), ?_⟩
  have hbound := tvDistL1_twoStageTVOptimalDist_le P ε hε0 hε1 (sub_nonneg.mpr hδ)
  have hmin := min_le_left (δ - 2 * ε) (tvMaxBudget (cutoffPMF P ε hε0 hε1))
  linarith

end TwoStageKLAndTV

section ErratumWitness

private def erratumPWeights : Fin 3 → ℝ := ![3 / 5, 3 / 10, 1 / 10]

private lemma erratumPWeights_nonneg (j : Fin 3) : 0 ≤ erratumPWeights j := by
  fin_cases j <;> norm_num [erratumPWeights]

private def erratumP : PMF (Fin 3) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (erratumPWeights j))
    (by
      rw [Fin.sum_univ_three,
        ← ENNReal.ofReal_add (erratumPWeights_nonneg 0) (erratumPWeights_nonneg 1),
        ← ENNReal.ofReal_add
          (add_nonneg (erratumPWeights_nonneg 0) (erratumPWeights_nonneg 1))
          (erratumPWeights_nonneg 2)]
      norm_num [erratumPWeights])

private lemma erratumP_apply_toReal (j : Fin 3) :
    (erratumP j).toReal = erratumPWeights j := by
  change (ENNReal.ofReal (erratumPWeights j)).toReal = erratumPWeights j
  exact ENNReal.toReal_ofReal (erratumPWeights_nonneg j)

private lemma erratumP_support_univ : erratumP.support = Set.univ := by
  ext j
  simp only [Set.mem_univ, iff_true, PMF.mem_support_iff]
  change ENNReal.ofReal (erratumPWeights j) ≠ 0
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  fin_cases j <;> norm_num [erratumPWeights]

private lemma erratumP_strict_anti :
    ∀ j k : Fin 3, j < k → (erratumP k).toReal < (erratumP j).toReal := by
  intro j k hjk
  rw [erratumP_apply_toReal, erratumP_apply_toReal]
  fin_cases j <;> fin_cases k <;> simp_all [erratumPWeights] <;> norm_num

private lemma erratumP_zero : (erratumP 0).toReal = 3 / 5 := by
  rw [erratumP_apply_toReal]; norm_num [erratumPWeights]

private lemma erratumP_one : (erratumP 1).toReal = 3 / 10 := by
  rw [erratumP_apply_toReal]; norm_num [erratumPWeights]

private lemma erratumP_two : (erratumP 2).toReal = 1 / 10 := by
  rw [erratumP_apply_toReal]; norm_num [erratumPWeights]

private lemma erratumP_prefixMass_one : prefixMass erratumP 1 = 3 / 5 := by
  rw [prefixMass_succ, prefixMass_zero, zero_add, dite_eq_left (by omega : 0 < 3)]
  exact erratumP_zero

private lemma erratumP_prefixMass_two : prefixMass erratumP 2 = 9 / 10 := by
  rw [prefixMass_succ, erratumP_prefixMass_one, dite_eq_left (by omega : 1 < 3)]
  change 3 / 5 + (erratumP 1).toReal = 9 / 10
  rw [erratumP_one]
  norm_num

private lemma erratumP_truncCount : truncCount erratumP (1 / 5) = 2 := by
  have hε0 : (0 : ℝ) ≤ 1 / 5 := by norm_num
  have hle : truncCount erratumP (1 / 5) ≤ 2 := by
    rw [truncCount_le_iff erratumP hε0 2, erratumP_prefixMass_two]
    norm_num
  have hgt : 1 < truncCount erratumP (1 / 5) := by
    by_contra hnot
    have hle1 : truncCount erratumP (1 / 5) ≤ 1 := Nat.le_of_not_lt hnot
    have hm1 := (truncCount_le_iff erratumP hε0 1).1 hle1
    rw [erratumP_prefixMass_one] at hm1
    norm_num at hm1
  omega

private lemma erratumP_truncMass : truncMass erratumP (1 / 5) = 9 / 10 := by
  rw [truncMass_def, erratumP_truncCount, erratumP_prefixMass_two]

private def erratumQWeights : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]

private lemma erratumQWeights_nonneg (j : Fin 3) : 0 ≤ erratumQWeights j := by
  fin_cases j <;> norm_num [erratumQWeights]

private def erratumQ : PMF (Fin 3) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (erratumQWeights j))
    (by
      rw [Fin.sum_univ_three,
        ← ENNReal.ofReal_add (erratumQWeights_nonneg 0) (erratumQWeights_nonneg 1),
        ← ENNReal.ofReal_add
          (add_nonneg (erratumQWeights_nonneg 0) (erratumQWeights_nonneg 1))
          (erratumQWeights_nonneg 2)]
      norm_num [erratumQWeights])

private lemma erratumQ_apply_toReal (j : Fin 3) :
    (erratumQ j).toReal = erratumQWeights j := by
  change (ENNReal.ofReal (erratumQWeights j)).toReal = erratumQWeights j
  exact ENNReal.toReal_ofReal (erratumQWeights_nonneg j)

private lemma erratumQ_zero : (erratumQ 0).toReal = 1 / 2 := by
  rw [erratumQ_apply_toReal]; norm_num [erratumQWeights]

private lemma erratumQ_one : (erratumQ 1).toReal = 1 / 2 := by
  rw [erratumQ_apply_toReal]; norm_num [erratumQWeights]

private lemma erratumQ_two : (erratumQ 2).toReal = 0 := by
  rw [erratumQ_apply_toReal]; norm_num [erratumQWeights]

private lemma erratumQ_support_cutoff :
    erratumQ.support ⊆ (cutoffPMF erratumP (1 / 5) (by norm_num) (by norm_num)).support := by
  intro j hj
  rw [support_cutoffPMF_of_sorted (1 / 5) (by norm_num) (by norm_num)
      (fun a b hab ↦ (erratumP_strict_anti a b hab).le),
    Set.mem_ofPred_eq, erratumP_truncCount]
  fin_cases j
  · decide
  · decide
  · exfalso
    have hne : erratumQ 2 ≠ 0 := (erratumQ.mem_support_iff 2).1 hj
    exact (ENNReal.toReal_pos hne (erratumQ.apply_ne_top 2)).ne' erratumQ_two

/-- **Erratum counterexample for the unnormalized $(1 - \epsilon)^{-1}$ cutoff formula**:
on the strictly-sorted full-support distribution $P = (3/5, 3/10, 1/10)$ on `Fin 3` with
$\epsilon = 1/5$, the cutoff index is $N_\epsilon = 2$ and the retained mass is
$M_\epsilon = 9/10 > 4/5 = 1 - \epsilon$. Defining $\hat{P}_j = (1 - \epsilon)^{-1} P_j$ for
$j < 2$ and $0$ otherwise yields total mass $9/8 \ne 1$, violates the $-\log(1 - \epsilon)$ KL
divergence formula, violates two-stage KL additivity for the uniform distribution
$Q = (1/2, 1/2, 0)$ on `{0, 1}`, and violates the $2\epsilon$ $\ell^1$ total-variation identity. -/
theorem erratum_unnormalized_cutoff_counterexample :
    ∃ (P Q : PMF (Fin 3)),
      P.support = Set.univ ∧
      (∀ j k : Fin 3, j < k → (P k).toReal < (P j).toReal) ∧
      (P 0).toReal = 3 / 5 ∧ (P 1).toReal = 3 / 10 ∧ (P 2).toReal = 1 / 10 ∧
      truncCount P (1 / 5) = 2 ∧
      truncMass P (1 / 5) = 9 / 10 ∧
      1 - (1 / 5 : ℝ) < truncMass P (1 / 5) ∧
      Q.support ⊆ (cutoffPMF P (1 / 5) (by norm_num) (by norm_num)).support ∧
      (Q 0).toReal = 1 / 2 ∧ (Q 1).toReal = 1 / 2 ∧ (Q 2).toReal = 0 ∧
      let pHat : Fin 3 → ℝ := fun j ↦ if j.1 < 2 then (P j).toReal / (1 - 1 / 5) else 0
      (∑ j : Fin 3, pHat j) = 9 / 8 ∧
      (∑ j : Fin 3, pHat j) ≠ 1 ∧
      (∑ j : Fin 3, pHat j * Real.log (pHat j / (P j).toReal)) ≠ -Real.log (1 - 1 / 5) ∧
      (∑ j : Fin 3, pHat j * Real.log (pHat j / (P j).toReal)) +
        (∑ j : Fin 3, (Q j).toReal * Real.log ((Q j).toReal / pHat j)) ≠
        discreteKLDivPMF Q P ∧
      (∑ j : Fin 3, |pHat j - (P j).toReal|) ≠ 2 * (1 / 5) := by
  refine ⟨erratumP, erratumQ, erratumP_support_univ, erratumP_strict_anti, erratumP_zero,
    erratumP_one, erratumP_two, erratumP_truncCount, erratumP_truncMass,
    by rw [erratumP_truncMass]; norm_num, erratumQ_support_cutoff, erratumQ_zero,
    erratumQ_one, erratumQ_two, ?_⟩
  dsimp only
  set pHat : Fin 3 → ℝ := fun j ↦ if j.1 < 2 then (erratumP j).toReal / (1 - 1 / 5) else 0
  have hhat0 : pHat 0 = 3 / 4 := by simp [pHat, erratumP_zero]; norm_num
  have hhat1 : pHat 1 = 3 / 8 := by simp [pHat, erratumP_one]; norm_num
  have hhat2 : pHat 2 = 0 := by simp [pHat]
  have hsum_hat : ∑ j : Fin 3, pHat j = 9 / 8 := by
    rw [Fin.sum_univ_three, hhat0, hhat1, hhat2]
    norm_num
  have hsum_ne : ∑ j : Fin 3, pHat j ≠ 1 := by
    rw [hsum_hat]
    norm_num
  have hkl_hat :
      ∑ j : Fin 3, pHat j * Real.log (pHat j / (erratumP j).toReal) =
        (9 / 8) * Real.log (5 / 4) := by
    rw [Fin.sum_univ_three, hhat0, hhat1, hhat2, erratumP_zero, erratumP_one, erratumP_two]
    have hd0 : ((3 / 4 : ℝ) / (3 / 5)) = 5 / 4 := by norm_num
    have hd1 : ((3 / 8 : ℝ) / (3 / 10)) = 5 / 4 := by norm_num
    rw [hd0, hd1]
    ring
  have hlog_pos : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  have hneg_log : -Real.log (1 - (1 / 5 : ℝ)) = Real.log (5 / 4) := by
    have hinv : (1 - (1 / 5 : ℝ)) = (5 / 4)⁻¹ := by norm_num
    rw [hinv, Real.log_inv, neg_neg]
  have hkl_hat_ne :
      ∑ j : Fin 3, pHat j * Real.log (pHat j / (erratumP j).toReal) ≠
        -Real.log (1 - 1 / 5) := by
    rw [hkl_hat, hneg_log]
    linarith
  have hkl_q_hat :
      ∑ j : Fin 3, (erratumQ j).toReal * Real.log ((erratumQ j).toReal / pHat j) =
        (1 / 2) * Real.log (8 / 9) := by
    rw [Fin.sum_univ_three, erratumQ_zero, erratumQ_one, erratumQ_two, hhat0, hhat1, hhat2]
    have hd0 : ((1 / 2 : ℝ) / (3 / 4)) = 2 / 3 := by norm_num
    have hd1 : ((1 / 2 : ℝ) / (3 / 8)) = 4 / 3 := by norm_num
    rw [hd0, hd1, zero_mul, add_zero, ← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hkl_qp : discreteKLDivPMF erratumQ erratumP =
      Real.log (5 / 4) + (1 / 2) * Real.log (8 / 9) := by
    rw [discreteKLDivPMF_eq_sum, Fin.sum_univ_three, erratumQ_zero, erratumQ_one, erratumQ_two,
      erratumP_zero, erratumP_one, erratumP_two]
    have hd0 : ((1 / 2 : ℝ) / (3 / 5)) = 5 / 6 := by norm_num
    have hd1 : ((1 / 2 : ℝ) / (3 / 10)) = 5 / 3 := by norm_num
    have hprod : ((5 / 6 : ℝ) * (5 / 3)) = (5 / 4) ^ 2 * (8 / 9) := by norm_num
    rw [hd0, hd1, zero_mul, add_zero, ← mul_add, ← Real.log_mul (by norm_num) (by norm_num),
      hprod, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  have hadd_ne :
      (∑ j : Fin 3, pHat j * Real.log (pHat j / (erratumP j).toReal)) +
        (∑ j : Fin 3, (erratumQ j).toReal * Real.log ((erratumQ j).toReal / pHat j)) ≠
        discreteKLDivPMF erratumQ erratumP := by
    rw [hkl_hat, hkl_q_hat, hkl_qp]
    linarith
  have htv_ne : (∑ j : Fin 3, |pHat j - (erratumP j).toReal|) ≠ 2 * (1 / 5) := by
    rw [Fin.sum_univ_three, hhat0, hhat1, hhat2, erratumP_zero, erratumP_one, erratumP_two]
    norm_num
  exact ⟨hsum_hat, hsum_ne, hkl_hat_ne, hadd_ne, htv_ne⟩

/-- **Verification of the properly renormalized cutoff distribution on the witness**:
for the same distribution $P = (3/5, 3/10, 1/10)$ on `Fin 3`, $\epsilon = 1/5$, and
$Q = (1/2, 1/2, 0)$, normalizing by the actual retained mass $M_\epsilon = 9/10$ yields a valid
probability mass function `P_cut` with masses $(2/3, 1/3, 0)$, strict inequality
$D_{\mathrm{KL}}(P_{\mathrm{cut}} \Vert P) = -\log(9/10) < -\log(1 - 1/5)$, exact two-stage KL
additivity, and $D_{\mathrm{TV}}(P_{\mathrm{cut}} \Vert P) = 1/5 < 2(1/5)$. -/
theorem erratum_renormalized_cutoff_witness :
    ∃ (P Q : PMF (Fin 3)),
      let P_cut := cutoffPMF P (1 / 5) (by norm_num) (by norm_num)
      (P_cut 0).toReal = 2 / 3 ∧ (P_cut 1).toReal = 1 / 3 ∧ (P_cut 2).toReal = 0 ∧
      discreteKLDivPMF P_cut P = -Real.log (9 / 10) ∧
      discreteKLDivPMF P_cut P < -Real.log (1 - 1 / 5) ∧
      discreteKLDivPMF Q P = discreteKLDivPMF P_cut P + discreteKLDivPMF Q P_cut ∧
      tvDistL1 P_cut P = 1 / 5 ∧
      tvDistL1 P_cut P < 2 * (1 / 5) := by
  refine ⟨erratumP, erratumQ, ?_⟩
  dsimp only
  set P_cut := cutoffPMF erratumP (1 / 5) (by norm_num) (by norm_num)
  have hc0 : (P_cut 0).toReal = 2 / 3 := by
    rw [cutoffPMF_apply_toReal, erratumP_truncCount, erratumP_truncMass, erratumP_zero]
    norm_num
  have hc1 : (P_cut 1).toReal = 1 / 3 := by
    rw [cutoffPMF_apply_toReal, erratumP_truncCount, erratumP_truncMass, erratumP_one]
    norm_num
  have hc2 : (P_cut 2).toReal = 0 := by
    rw [cutoffPMF_apply_toReal, erratumP_truncCount]
    simp
  have hkl_cut : discreteKLDivPMF P_cut erratumP = -Real.log (9 / 10) := by
    rw [discreteKLDivPMF_cutoffPMF, erratumP_truncMass]
  have hkl_lt : discreteKLDivPMF P_cut erratumP < -Real.log (1 - 1 / 5) := by
    rw [hkl_cut]
    exact neg_lt_neg (Real.log_lt_log (by norm_num) (by norm_num))
  have hadd : discreteKLDivPMF erratumQ erratumP =
      discreteKLDivPMF P_cut erratumP + discreteKLDivPMF erratumQ P_cut :=
    theorem_kl_additive_cutoff erratumQ_support_cutoff
  have htv : tvDistL1 P_cut erratumP = 1 / 5 := by
    rw [tvDistL1_cutoffPMF, erratumP_truncMass]
    norm_num
  have htv_lt : tvDistL1 P_cut erratumP < 2 * (1 / 5) := by
    rw [htv]
    norm_num
  exact ⟨hc0, hc1, hc2, hkl_cut, hkl_lt, hadd, htv, htv_lt⟩

/-- **Strict non-additivity of total variation across vocabulary truncation and TV optimization**:
on sorted full-support `P = (3/5, 3/10, 1/10)` over `Fin 3` with `ε = 1/10` (where the retained
mass equals `1 - ε = 9/10` exactly, so `tvDistL1 P_cut P = 2 * ε = 1/5`) and second-stage budget
`δ_hat = 1/3 ∈ Set.Icc 0 (tvMaxBudget P_cut)`, `Q = twoStageTVOptimalDist P (1/10) ... (1/3)`
satisfies strict triangle inequality `tvDistL1 Q P = 2/5 < 1/5 + 1/3 = tvDistL1 P_cut P +
tvDistL1 Q P_cut`. -/
theorem exists_twoStageTVOptimalDist_strict_subadditive :
    ∃ P : PMF (Fin 3),
      (∀ j k : Fin 3, j < k → (P k).toReal < (P j).toReal) ∧
      truncMass P (1 / 10) = 1 - 1 / 10 ∧
      let P_cut := cutoffPMF P (1 / 10) (by norm_num) (by norm_num)
      let Q := twoStageTVOptimalDist P (1 / 10) (by norm_num) (by norm_num) (1 / 3)
      (1 / 3 : ℝ) ∈ Set.Icc 0 (tvMaxBudget P_cut) ∧
      tvDistL1 P_cut P = 2 * (1 / 10) ∧
      tvDistL1 Q P_cut = 1 / 3 ∧
      tvDistL1 Q P = 2 / 5 ∧
      tvDistL1 Q P < tvDistL1 P_cut P + tvDistL1 Q P_cut := by
  refine ⟨erratumP, erratumP_strict_anti, ?_⟩
  have htc : truncCount erratumP (1 / 10) = 2 := by
    have hε0 : (0 : ℝ) ≤ 1 / 10 := by norm_num
    have hle : truncCount erratumP (1 / 10) ≤ 2 := by
      rw [truncCount_le_iff erratumP hε0 2, erratumP_prefixMass_two]; norm_num
    have hgt : 1 < truncCount erratumP (1 / 10) := by
      by_contra hnot
      have hm1 := (truncCount_le_iff erratumP hε0 1).1 (Nat.le_of_not_lt hnot)
      rw [erratumP_prefixMass_one] at hm1; norm_num at hm1
    omega
  have htm : truncMass erratumP (1 / 10) = 9 / 10 := by
    rw [truncMass_def, htc, erratumP_prefixMass_two]
  refine ⟨by rw [htm]; norm_num, ?_⟩
  dsimp only
  set P_cut := cutoffPMF erratumP (1 / 10) (by norm_num) (by norm_num)
  set Q := twoStageTVOptimalDist erratumP (1 / 10) (by norm_num) (by norm_num) (1 / 3)
  have hc0 : (P_cut 0).toReal = 2 / 3 := by
    rw [cutoffPMF_apply_toReal, htc, htm, erratumP_zero]; norm_num
  have hc1 : (P_cut 1).toReal = 1 / 3 := by
    rw [cutoffPMF_apply_toReal, htc, htm, erratumP_one]; norm_num
  have hc2 : (P_cut 2).toReal = 0 := by
    rw [cutoffPMF_apply_toReal, htc]; simp
  have hsupp_cut : P_cut.support = ({0, 1} : Set (Fin 3)) := by
    rw [support_cutoffPMF_of_sorted (1 / 10) (by norm_num) (by norm_num)
      (fun a b hab ↦ (erratumP_strict_anti a b hab).le), htc]
    ext j; fin_cases j <;> simp
  have hsc_cut : supportCard P_cut = 2 := by
    rw [supportCard_def, hsupp_cut]; simp
  have hunif : ∀ j : Fin 3, (uniformOnSupport P_cut j).toReal = (erratumQ j).toReal := fun j ↦ by
    rw [uniformOnSupport_apply_toReal, hsc_cut]
    fin_cases j
    · change (if P_cut 0 = 0 then 0 else ((2 : ℕ) : ℝ)⁻¹) = (erratumQ 0).toReal
      have hne0 : P_cut 0 ≠ 0 := (P_cut.mem_support_iff 0).1 (by simp [hsupp_cut])
      rw [ite_eq_right hne0, erratumQ_zero]; norm_num
    · change (if P_cut 1 = 0 then 0 else ((2 : ℕ) : ℝ)⁻¹) = (erratumQ 1).toReal
      have hne1 : P_cut 1 ≠ 0 := (P_cut.mem_support_iff 1).1 (by simp [hsupp_cut])
      rw [ite_eq_right hne1, erratumQ_one]; norm_num
    · change (if P_cut 2 = 0 then 0 else ((2 : ℕ) : ℝ)⁻¹) = (erratumQ 2).toReal
      have h0 : P_cut 2 = 0 := (P_cut.apply_eq_zero_iff 2).2 (by simp [hsupp_cut])
      rw [ite_eq_left h0, erratumQ_two]
  have hmax : tvMaxBudget P_cut = 1 / 3 := by
    rw [tvMaxBudget_def, tvDistL1_def, Fin.sum_univ_three, hunif 0, hunif 1, hunif 2,
      erratumQ_zero, erratumQ_one, erratumQ_two, hc0, hc1, hc2]; norm_num
  have hQ_eq : Q = uniformOnSupport P_cut := by
    dsimp only [Q]
    rw [twoStageTVOptimalDist_def]
    exact tvOptimalDist_eq_uniformOnSupport_of_ge P_cut (by linarith)
  have htv_cut : tvDistL1 P_cut erratumP = 2 * (1 / 10) :=
    tvDistL1_cutoffPMF_of_truncMass_eq (by norm_num) (by norm_num) (by rw [htm]; norm_num)
  have htv_q_cut : tvDistL1 Q P_cut = 1 / 3 := by
    rw [hQ_eq, ← tvMaxBudget_def, hmax]
  have htv_qp : tvDistL1 Q erratumP = 2 / 5 := by
    rw [tvDistL1_def, Fin.sum_univ_three, hQ_eq, hunif 0, hunif 1, hunif 2,
      erratumQ_zero, erratumQ_one, erratumQ_two, erratumP_zero, erratumP_one, erratumP_two]
    norm_num
  exact ⟨⟨by norm_num, hmax.symm.le⟩, htv_cut, htv_q_cut, htv_qp, by linarith⟩

end ErratumWitness

end Papers.arxiv_2410_04328

end
