module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shlomi Vituri, Meir Feder, "Universal Batch
   Learning Under The Misspecification Setting", arXiv:2405.07252 (v1),
   https://arxiv.org/abs/2405.07252. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07252.CombinedOnlineBounds

import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# I.i.d. Shell Comparison and Stationary-Prior Equivalence for Combined Learning

Formalization of Section V-A-2 (`main.tex:714,745-764`, eq. 48) of `arXiv:2405.07252v1`:
* Exact comparison between the sequence $\epsilon$-shell `epsShell` and the single-letter i.i.d.
  $\epsilon$-shell `iidEpsShell` under full support (`epsShell_iidModelClass_eq_of_fullSupport`)
  or small $\epsilon$, horizon-1, or trivial-alphabet regimes
  (`epsShell_iidModelClass_eq_of_le_log`);
* Asymptotic equivalence (`thmCombinedSettingBounds_stationary` and
  `thmCombinedSettingBounds_stationary_of_fixed_prior`, eq. 48):
  $R^*_{N,L}(\Theta) \le R^*_{N,L}(\Theta, \Phi) \le R^*_{N,L}(\Theta) + o(1)$ uniformly in
  $L \ge 1$;
* Joint non-vacuity witness (`exists_nondegenerate_combined_bounds_witness`) over a non-degenerate
  binary Bernoulli misspecification family.

## Source correspondence

* Section V-A-2 (`main.tex:714`): `condKLDivModel_iidModel_eq_singleDiv`,
  `condKLDivModel_iidModel_le_singleDiv`, `iidEpsShell_subset_epsShell`,
  `epsShell_iidModelClass_eq_of_fullSupport`, `epsShell_iidModelClass_eq_of_le_log`.
* Section V-A-2 (`\label{combinedMissRegert}`, `main.tex:745-764`, eq. 48):
  `thmCombinedSettingBounds_stationary`, `thmCombinedSettingBounds_stationary_of_fixed_prior`.

## Formalization Notes

None in Section V-A-2.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory InformationTheory Set Filter

namespace Papers.arxiv_2405_07252

section IidShellComparison

variable {Y : Type*}

private lemma singleDiv_eq_ofReal_sum [Fintype Y] {q₁ q₂ : PMF Y}
    (hsub : q₁.support ⊆ q₂.support) :
    singleDiv q₁ q₂ = ENNReal.ofReal
      (∑ z : Y, (q₁ z).toReal * Real.log ((q₁ z).toReal / (q₂ z).toReal)) := by
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have hac : q₁.toMeasure ≪ q₂.toMeasure := Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
    rw [q₁.toMeasure_apply hs, tsum_eq_zero_iff]
    rw [q₂.toMeasure_apply hs, tsum_eq_zero_iff] at h0
    intro z
    by_cases hzs : z ∈ s
    · rw [Set.indicator_of_mem hzs]
      by_contra hq1
      have hq2 : q₂ z ≠ 0 := hsub ((q₁.mem_support_iff z).2 hq1)
      have hz0 := h0 z; rw [Set.indicator_of_mem hzs] at hz0; exact hq2 hz0
    · simp [hzs]
  have hint : Integrable (llr q₁.toMeasure q₂.toMeasure) q₁.toMeasure := Integrable.of_finite
  rw [singleDiv_def, klDiv_of_ac_of_integrable hac hint]
  have huniv : ∀ q : PMF Y, q.toMeasure.real Set.univ = 1 := fun q ↦ by simp
  rw [huniv q₂, huniv q₁, add_sub_cancel_right]
  congr 1
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hqz : q₁ z = 0
  · rw [smul_eq_mul, Measure.real_def, PMF.toMeasure_apply_singleton _ z trivial, hqz,
      ENNReal.toReal_zero, zero_mul, zero_mul]
  · have hq2 : q₂.toMeasure {z} ≠ 0 := by
      rw [PMF.toMeasure_apply_singleton _ z trivial]; exact hsub ((q₁.mem_support_iff z).2 hqz)
    rw [smul_eq_mul, Measure.real_def, PMF.toMeasure_apply_singleton _ z trivial, llr_def]
    dsimp only
    rw [Measure.rnDeriv_eq_measure_singleton_div hq2 (measure_ne_top _ _),
      PMF.toMeasure_apply_singleton _ z trivial, PMF.toMeasure_apply_singleton _ z trivial,
      ENNReal.toReal_div]

private lemma singleDiv_eq_top_of_not_subset {q₁ q₂ : PMF Y}
    (hnot : ¬ (q₁.support ⊆ q₂.support)) : singleDiv q₁ q₂ = ∞ := by
  rw [Set.not_subset] at hnot
  rcases hnot with ⟨z₀, hz1, hz2⟩
  let _ : MeasurableSpace Y := ⊤
  rw [singleDiv_def]
  refine klDiv_of_not_ac fun hac ↦ ?_
  have h0 : q₂.toMeasure {z₀} = 0 := by
    rw [PMF.toMeasure_apply_singleton _ z₀ trivial]
    exact not_not.mp fun h ↦ hz2 ((q₂.mem_support_iff z₀).2 h)
  have h1 := hac h0
  rw [PMF.toMeasure_apply_singleton _ z₀ trivial] at h1
  exact ((q₁.mem_support_iff z₀).1 hz1) h1

private lemma condProb_iidModel_of_ne_zero [Fintype Y] {M : ℕ} (hM : 1 ≤ M) (q : PMF Y)
    {y : Fin M → Y} (hy : iidModel M q y ≠ 0) :
    condProb hM (iidModel M q) y = (q (testOutcome hM y)).toReal := by
  have hpre := prefixPMF_ne_zero_of_ne_zero hM hy
  conv_lhs => rw [← snocSeq_batchPrefix_testOutcome hM y]
  rw [condProb_def, batchPrefix_snocSeq, iidModel_snocSeq, prefixPMF_iidModel, ENNReal.toReal_mul]
  have hpre' : (∏ i : Fin (M - 1), q (batchPrefix hM y i)).toReal ≠ 0 := by
    rw [← prefixPMF_iidModel hM q (batchPrefix hM y)]
    exact (ENNReal.toReal_pos hpre (PMF.apply_ne_top _ _)).ne'
  exact mul_div_cancel_left₀ _ hpre'

/-- Exact equality `condKLDivModel hM (iidModel M q₁) (iidModel M q₂) = singleDiv q₁ q₂` whenever
`q₁.support ⊆ q₂.support`. -/
lemma condKLDivModel_iidModel_eq_singleDiv [Fintype Y] [Nonempty Y] {M : ℕ} (hM : 1 ≤ M)
    {q₁ q₂ : PMF Y} (hsub : q₁.support ⊆ q₂.support) :
    condKLDivModel hM (iidModel M q₁) (iidModel M q₂) = singleDiv q₁ q₂ := by
  have hsupp : ∀ y : Fin M → Y, iidModel M q₁ y ≠ 0 →
      modelCondKernel hM (iidModel M q₂) (batchPrefix hM y) (testOutcome hM y) ≠ 0 := by
    intro y hy
    have hq1_i : ∀ i : Fin M, q₁ (y i) ≠ 0 := fun i hi ↦ hy (by
      rw [iidModel_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have hq2_i : ∀ i : Fin M, q₂ (y i) ≠ 0 := fun i ↦ hsub ((q₁.mem_support_iff _).2 (hq1_i i))
    have hpre2 : prefixPMF hM (iidModel M q₂) (batchPrefix hM y) ≠ 0 := by
      rw [prefixPMF_iidModel]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq2_i _
    rw [modelCondKernel_def, dite_eq_right (fun h ↦ False.elim (hpre2 h)),
      PMF.ofFintype_apply, snocSeq_batchPrefix_testOutcome]
    refine (ENNReal.ofReal_pos.mpr (condProb_pos_of_ne_zero hM ?_)).ne'
    rw [iidModel_apply]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq2_i i
  rw [condKLDivModel_def, condKLDiv_eq_ofReal_sum hM hsupp, singleDiv_eq_ofReal_sum hsub]
  congr 1
  rw [← Equiv.sum_comp (seqSplitEquiv hM).symm, Fintype.sum_prod_type]
  have hterm : ∀ u : Fin (M - 1) → Y,
      (∑ z : Y, (iidModel M q₁ (snocSeq hM u z)).toReal * Real.log
        (condProb hM (iidModel M q₁) (snocSeq hM u z) /
          (modelCondKernel hM (iidModel M q₂) (batchPrefix hM (snocSeq hM u z))
            (testOutcome hM (snocSeq hM u z))).toReal)) =
      (prefixPMF hM (iidModel M q₁) u).toReal *
        ∑ z : Y, (q₁ z).toReal * Real.log ((q₁ z).toReal / (q₂ z).toReal) := fun u ↦ by
    by_cases hu1 : prefixPMF hM (iidModel M q₁) u = 0
    · rw [hu1, ENNReal.toReal_zero, zero_mul]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have h0 : iidModel M q₁ (snocSeq hM u z) = 0 := by
        rw [iidModel_snocSeq, ← prefixPMF_iidModel hM q₁ u, hu1, zero_mul]
      simp [h0]
    · have hu2 : prefixPMF hM (iidModel M q₂) u ≠ 0 := by
        rw [prefixPMF_iidModel] at hu1 ⊢
        refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ hsub ((q₁.mem_support_iff _).2 ?_)
        exact Finset.prod_ne_zero_iff.mp hu1 i hi
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [iidModel_snocSeq, ← prefixPMF_iidModel hM q₁ u, ENNReal.toReal_mul, mul_assoc]
      congr 1
      by_cases hqz : q₁ z = 0
      · simp [hqz]
      · have hy : iidModel M q₁ (snocSeq hM u z) ≠ 0 := by
          rw [iidModel_snocSeq, ← prefixPMF_iidModel hM q₁ u]; exact mul_ne_zero hu1 hqz
        rw [condProb_iidModel_of_ne_zero hM q₁ hy, batchPrefix_snocSeq, testOutcome_snocSeq,
          toReal_modelCondKernel_iidModel_of_prefix_ne_zero hM q₂ hu2 z]
  simp_rw [seqSplitEquiv_symm_apply, hterm, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- The i.i.d. conditional KL divergence is always at most `singleDiv q₁ q₂`. -/
lemma condKLDivModel_iidModel_le_singleDiv [Fintype Y] [Nonempty Y] {M : ℕ} (hM : 1 ≤ M)
    (q₁ q₂ : PMF Y) : condKLDivModel hM (iidModel M q₁) (iidModel M q₂) ≤ singleDiv q₁ q₂ := by
  by_cases hsub : q₁.support ⊆ q₂.support
  · exact (condKLDivModel_iidModel_eq_singleDiv hM hsub).le
  · rw [singleDiv_eq_top_of_not_subset hsub]; exact le_top

/-- The single-letter $\epsilon$-shell embeds into `epsShell` for any $M \ge 1$ and $\epsilon$. -/
lemma iidEpsShell_subset_epsShell [Fintype Y] [Nonempty Y] {M : ℕ} (hM : 1 ≤ M)
    (Θ₁ Φ₁ : Set (PMF Y)) (ε : ℝ) :
    iidEpsShell M Θ₁ Φ₁ ε ⊆ epsShell hM (iidModelClass M Θ₁) (iidModelClass M Φ₁) ε := by
  rintro P ⟨q₁, ⟨hq1, hdiv⟩, rfl⟩
  refine ⟨⟨q₁, hq1, rfl⟩, ?_⟩
  obtain ⟨q₂, hq2, hlt⟩ : ∃ q₂ ∈ Θ₁, singleDiv q₁ q₂ < ENNReal.ofReal ε := by
    by_contra hnone; push Not at hnone
    exact hdiv.not_ge (le_iInf₂ fun q₂ hq2 ↦ hnone q₂ hq2)
  exact lt_of_le_of_lt ((condSetDiv_le_of_mem hM (iidModel M q₁)
    (Θ := iidModelClass M Θ₁) ⟨q₂, hq2, rfl⟩).trans
    (condKLDivModel_iidModel_le_singleDiv hM q₁ q₂)) hlt

private lemma condKLDivModel_iidModel_uniform_lt_check [Fintype Y] [Nonempty Y] {M : ℕ}
    (hM : 2 ≤ M) {q₁ q₂ : PMF Y} (hdisj : Disjoint q₁.support q₂.support) :
    2 ≤ Fintype.card Y ∧
      ENNReal.ofReal (Real.log ((Fintype.card Y : ℝ) / ((Fintype.card Y : ℝ) - 1))) ≤
        condKLDivModel (by omega : 1 ≤ M) (iidModel M q₁) (iidModel M q₂) := by
  classical
  obtain ⟨y₀, hy₀⟩ := q₂.support_nonempty
  obtain ⟨z₁, hz₁⟩ := q₁.support_nonempty
  have hne_yz : z₁ ≠ y₀ := fun h ↦ Set.disjoint_left.mp hdisj hz₁ (h ▸ hy₀)
  have hcard : 2 ≤ Fintype.card Y :=
    Nat.succ_le_of_lt (Fintype.one_lt_card_iff.mpr ⟨z₁, y₀, hne_yz⟩)
  refine ⟨hcard, ?_⟩
  have hq₁_y₀ : q₁ y₀ = 0 := by
    by_contra hne; exact Set.disjoint_left.mp hdisj ((q₁.mem_support_iff y₀).2 hne) hy₀
  have hpre_zero : ∀ y : Fin M → Y, iidModel M q₁ y ≠ 0 →
      prefixPMF (by omega : 1 ≤ M) (iidModel M q₂) (batchPrefix (by omega : 1 ≤ M) y) = 0 := by
    intro y hy; rw [prefixPMF_iidModel]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin (M - 1))) ?_
    have hq1_0 : q₁ (y ⟨0, by omega⟩) ≠ 0 := fun h0 ↦ hy (by
      rw [iidModel_apply]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) h0)
    by_contra hq2_0
    exact Set.disjoint_left.mp hdisj ((q₁.mem_support_iff _).2 hq1_0)
      ((q₂.mem_support_iff _).2 hq2_0)
  have hkl_eq : condKLDivModel (by omega : 1 ≤ M) (iidModel M q₁) (iidModel M q₂) =
      singleDiv q₁ (PMF.uniformFintype Y) := by
    have hsupp1 : ∀ y : Fin M → Y, iidModel M q₁ y ≠ 0 →
        modelCondKernel (by omega : 1 ≤ M) (iidModel M q₂)
          (batchPrefix (by omega : 1 ≤ M) y) (testOutcome (by omega : 1 ≤ M) y) ≠ 0 := by
      intro y hy
      rw [modelCondKernel_def, dite_eq_left (hpre_zero y hy), PMF.uniformFintype_apply]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    have hsupp2 : q₁.support ⊆ (PMF.uniformFintype Y).support := fun z _ ↦ by
      rw [PMF.mem_support_iff, PMF.uniformFintype_apply]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    rw [condKLDivModel_def, condKLDiv_eq_ofReal_sum (by omega : 1 ≤ M) hsupp1,
      singleDiv_eq_ofReal_sum hsupp2]
    congr 1
    rw [← Equiv.sum_comp (seqSplitEquiv (by omega : 1 ≤ M)).symm, Fintype.sum_prod_type]
    have hterm : ∀ u : Fin (M - 1) → Y,
        (∑ z : Y, (iidModel M q₁ (snocSeq (by omega : 1 ≤ M) u z)).toReal * Real.log
          (condProb (by omega : 1 ≤ M) (iidModel M q₁) (snocSeq (by omega : 1 ≤ M) u z) /
            (modelCondKernel (by omega : 1 ≤ M) (iidModel M q₂)
              (batchPrefix (by omega : 1 ≤ M) (snocSeq (by omega : 1 ≤ M) u z))
              (testOutcome (by omega : 1 ≤ M) (snocSeq (by omega : 1 ≤ M) u z))).toReal)) =
        (prefixPMF (by omega : 1 ≤ M) (iidModel M q₁) u).toReal *
          ∑ z : Y, (q₁ z).toReal * Real.log ((q₁ z).toReal / (PMF.uniformFintype Y z).toReal) := by
      intro u
      by_cases hu1 : prefixPMF (by omega : 1 ≤ M) (iidModel M q₁) u = 0
      · rw [hu1, ENNReal.toReal_zero, zero_mul]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        have h0 : iidModel M q₁ (snocSeq (by omega : 1 ≤ M) u z) = 0 := by
          rw [iidModel_snocSeq, ← prefixPMF_iidModel (by omega : 1 ≤ M) q₁ u, hu1, zero_mul]
        simp [h0]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [iidModel_snocSeq, ← prefixPMF_iidModel (by omega : 1 ≤ M) q₁ u, ENNReal.toReal_mul,
          mul_assoc]
        congr 1
        by_cases hqz : q₁ z = 0
        · simp [hqz]
        · have hy : iidModel M q₁ (snocSeq (by omega : 1 ≤ M) u z) ≠ 0 := by
            rw [iidModel_snocSeq, ← prefixPMF_iidModel (by omega : 1 ≤ M) q₁ u]
            exact mul_ne_zero hu1 hqz
          have hpre_u := hpre_zero _ hy
          rw [batchPrefix_snocSeq] at hpre_u
          rw [condProb_iidModel_of_ne_zero (by omega : 1 ≤ M) q₁ hy, batchPrefix_snocSeq,
            testOutcome_snocSeq, modelCondKernel_def, dite_eq_left hpre_u]
    simp_rw [seqSplitEquiv_symm_apply, hterm, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [hkl_eq]
  let S := {y : Y // y ≠ y₀}
  have hS_card : Fintype.card S = Fintype.card Y - 1 := by
    change Fintype.card {y : Y // ¬ y = y₀} = Fintype.card Y - 1
    rw [Fintype.card_subtype_compl]
    let uY₀ : Unique {y : Y // y = y₀} := ⟨⟨⟨y₀, rfl⟩⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
    rw [@Fintype.card_unique {y : Y // y = y₀} uY₀ _]
  have hsum_S : ∑ s : S, q₁ s.1 = 1 := by
    have h1 := (Fintype.sum_subtype_add_sum_subtype (fun y ↦ y ≠ y₀) q₁).symm
    have h2 : (∑ x : {x : Y // ¬ x ≠ y₀}, q₁ x.1) = q₁ y₀ :=
      Finset.sum_eq_single ⟨y₀, not_not.mpr rfl⟩
        (fun x _ hx ↦ False.elim (hx (Subtype.ext (not_not.mp x.2))))
        (fun hm ↦ False.elim (hm (Finset.mem_univ _)))
    have h3 : ∑ y : Y, q₁ y = 1 := (tsum_fintype _).symm.trans q₁.tsum_coe
    rw [h3, h2, hq₁_y₀, add_zero] at h1; exact h1.symm
  let q₁' : PMF S := PMF.ofFintype (fun s : S ↦ q₁ s.1) hsum_S
  have hmap_q : q₁'.map Subtype.val = q₁ := by
    ext y; rw [PMF.map_apply, tsum_fintype]
    by_cases hy : y = y₀
    · subst hy; rw [hq₁_y₀]
      exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun h ↦ False.elim (s.2 h.symm)
    · rw [Finset.sum_eq_single ⟨y, hy⟩ (fun s _ hs ↦ ite_eq_right fun h ↦
        False.elim (hs (Subtype.ext h.symm))) (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
      simp [q₁']
  have hsh_le : pmfShannonEntropyReal q₁ ≤ Real.log ((Fintype.card Y : ℝ) - 1) := by
    rw [← hmap_q, pmfShannonEntropyReal_map_of_injective q₁' Subtype.val_injective]
    refine (pmfShannonEntropyReal_le_log_card q₁').trans_eq ?_
    rw [hS_card, Nat.cast_sub (by omega), Nat.cast_one]
  have hcross := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv_top q₁ (PMF.uniformFintype Y)
  have hcross_val : pmfCrossEntropy q₁ (PMF.uniformFintype Y) =
      ENNReal.ofReal (Real.log (Fintype.card Y)) := by
    rw [pmfCrossEntropy_fintype (fun z _ ↦ by
      rw [PMF.mem_support_iff, PMF.uniformFintype_apply]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))]
    congr 1
    simp only [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Real.log_inv,
      neg_mul_neg, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hkl_ne : singleDiv q₁ (PMF.uniformFintype Y) ≠ ∞ := by
    rw [singleDiv_eq_ofReal_sum (fun z _ ↦ by
      rw [PMF.mem_support_iff, PMF.uniformFintype_apply]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))]
    exact ENNReal.ofReal_ne_top
  have hsh_ne : pmfShannonEntropy q₁ ≠ ∞ := by
    rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]; exact ENNReal.ofReal_ne_top
  change pmfCrossEntropy q₁ (PMF.uniformFintype Y) =
    pmfShannonEntropy q₁ + singleDiv q₁ (PMF.uniformFintype Y) at hcross
  have hreal := congrArg ENNReal.toReal hcross
  rw [hcross_val, ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)),
    ENNReal.toReal_add hsh_ne hkl_ne, toReal_pmfShannonEntropy] at hreal
  have hdiv_ge : Real.log ((Fintype.card Y : ℝ) / ((Fintype.card Y : ℝ) - 1)) ≤
      (singleDiv q₁ (PMF.uniformFintype Y)).toReal := by
    have hcard_r : (2 : ℝ) ≤ Fintype.card Y := by exact_mod_cast hcard
    rw [Real.log_div (by positivity) (by linarith)]
    linarith
  exact (ENNReal.ofReal_le_ofReal hdiv_ge).trans_eq (ENNReal.ofReal_toReal hkl_ne)

/-- Under full support on $\Theta_1$, `epsShell` on `iidModelClass` coincides unconditionally with
`iidEpsShell` for all $M \ge 1$ and $\epsilon$. -/
theorem epsShell_iidModelClass_eq_of_fullSupport [Fintype Y] [Nonempty Y] {M : ℕ} (hM : 1 ≤ M)
    (Θ₁ Φ₁ : Set (PMF Y)) (hfull : ∀ q ∈ Θ₁, ∀ y : Y, q y ≠ 0) (ε : ℝ) :
    epsShell hM (iidModelClass M Θ₁) (iidModelClass M Φ₁) ε = iidEpsShell M Θ₁ Φ₁ ε := by
  refine Set.Subset.antisymm ?_ (iidEpsShell_subset_epsShell hM Θ₁ Φ₁ ε)
  rintro P ⟨⟨q₁, hq1, rfl⟩, hdiv⟩
  obtain ⟨P₂, ⟨q₂, hq2, rfl⟩, hlt⟩ : ∃ P₂ ∈ iidModelClass M Θ₁,
      condKLDivModel hM (iidModel M q₁) P₂ < ENNReal.ofReal ε := by
    by_contra hnone; push Not at hnone
    exact hdiv.not_ge (le_iInf₂ fun P₂ hP2 ↦ hnone P₂ hP2)
  have hsub : q₁.support ⊆ q₂.support := fun y _ ↦ (q₂.mem_support_iff y).2 (hfull q₂ hq2 y)
  rw [condKLDivModel_iidModel_eq_singleDiv hM hsub] at hlt
  exact ⟨q₁, ⟨hq1, (iInf₂_le q₂ hq2).trans_lt hlt⟩, rfl⟩

/-- When $M = 1$, $|Y| = 1$, or $\epsilon \le \log(|Y|/(|Y|-1))$, `epsShell` on `iidModelClass`
coincides with `iidEpsShell` without full-support assumptions (`main.tex:714`). -/
theorem epsShell_iidModelClass_eq_of_le_log [Fintype Y] [Nonempty Y] {M : ℕ} (hM : 1 ≤ M)
    (Θ₁ Φ₁ : Set (PMF Y)) (ε : ℝ)
    (hε : M = 1 ∨ Fintype.card Y = 1 ∨
      (2 ≤ Fintype.card Y ∧ ε ≤ Real.log ((Fintype.card Y : ℝ) / ((Fintype.card Y : ℝ) - 1)))) :
    epsShell hM (iidModelClass M Θ₁) (iidModelClass M Φ₁) ε = iidEpsShell M Θ₁ Φ₁ ε := by
  refine Set.Subset.antisymm ?_ (iidEpsShell_subset_epsShell hM Θ₁ Φ₁ ε)
  rintro P ⟨⟨q₁, hq1, rfl⟩, hdiv⟩
  obtain ⟨P₂, ⟨q₂, hq2, rfl⟩, hlt⟩ : ∃ P₂ ∈ iidModelClass M Θ₁,
      condKLDivModel hM (iidModel M q₁) P₂ < ENNReal.ofReal ε := by
    by_contra hnone; push Not at hnone
    exact hdiv.not_ge (le_iInf₂ fun P₂ hP2 ↦ hnone P₂ hP2)
  have hsub : q₁.support ⊆ q₂.support := by
    by_contra hnot
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨z₀, hz1, hz2⟩
    have hq1z : q₁ z₀ ≠ 0 := (q₁.mem_support_iff z₀).1 hz1
    have hq2z : q₂ z₀ = 0 := not_not.mp fun h ↦ hz2 ((q₂.mem_support_iff z₀).2 h)
    by_cases hM1 : M = 1
    · subst hM1
      have hy : iidModel 1 q₁ (fun _ ↦ z₀) ≠ 0 := by simp [iidModel_apply, hq1z]
      have hpre : prefixPMF (le_refl 1) (iidModel 1 q₂)
          (batchPrefix (le_refl 1) (fun _ ↦ z₀)) ≠ 0 := by
        rw [prefixPMF_iidModel]; simp
      have hK0 : modelCondKernel (le_refl 1) (iidModel 1 q₂)
          (batchPrefix (le_refl 1) (fun _ ↦ z₀)) (testOutcome (le_refl 1) (fun _ ↦ z₀)) = 0 := by
        rw [modelCondKernel_def, dite_eq_right (fun h ↦ False.elim (hpre h)), PMF.ofFintype_apply,
          condProb_def, snocSeq_batchPrefix_testOutcome]
        have h0 : iidModel 1 q₂ (fun _ ↦ z₀) = 0 := by simp [iidModel_apply, hq2z]
        simp [h0]
      have htop := condKLDiv_eq_top_of_not_ac (le_refl 1) hy hK0
      rw [condKLDivModel_def, htop] at hlt; exact hlt.not_ge le_top
    · have hM2 : 2 ≤ M := by omega
      by_cases hinter : (q₁.support ∩ q₂.support).Nonempty
      · rcases hinter with ⟨y₁, hy₁_1, hy₁_2⟩
        have hq1_y1 : q₁ y₁ ≠ 0 := (q₁.mem_support_iff y₁).1 hy₁_1
        have hq2_y1 : q₂ y₁ ≠ 0 := (q₂.mem_support_iff y₁).1 hy₁_2
        let u : Fin (M - 1) → Y := fun _ ↦ y₁
        let y := snocSeq hM u z₀
        have hy : iidModel M q₁ y ≠ 0 := by
          rw [iidModel_snocSeq]
          exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hq1_y1) hq1z
        have hpre : prefixPMF hM (iidModel M q₂) (batchPrefix hM y) ≠ 0 := by
          rw [batchPrefix_snocSeq, prefixPMF_iidModel]
          exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hq2_y1
        have hK0 : modelCondKernel hM (iidModel M q₂) (batchPrefix hM y)
            (testOutcome hM y) = 0 := by
          rw [modelCondKernel_def, dite_eq_right (fun h ↦ False.elim (hpre h)), PMF.ofFintype_apply,
            condProb_def, snocSeq_batchPrefix_testOutcome]
          have h0 : iidModel M q₂ y = 0 := by
            rw [iidModel_snocSeq, hq2z, mul_zero]
          simp [h0]
        have htop := condKLDiv_eq_top_of_not_ac hM hy hK0
        rw [condKLDivModel_def, htop] at hlt; exact hlt.not_ge le_top
      · have hdisj : Disjoint q₁.support q₂.support :=
          Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hinter)
        obtain ⟨_, hge⟩ := condKLDivModel_iidModel_uniform_lt_check hM2 hdisj
        rcases hε with h1 | hcard1 | ⟨_, hle⟩
        · exact hM1 h1
        · omega
        · exact hlt.not_ge ((ENNReal.ofReal_le_ofReal hle).trans hge)
  rw [condKLDivModel_iidModel_eq_singleDiv hM hsub] at hlt
  exact ⟨q₁, ⟨hq1, (iInf₂_le q₂ hq2).trans_lt hlt⟩, rfl⟩

end IidShellComparison

section StationaryPriorEquivalence

variable {Y : Type*}

private lemma inv_natCast_pos' {L : ℕ} (hL : 1 ≤ L) : (0 : ℝ) < (L : ℝ)⁻¹ :=
  inv_pos.mpr (Nat.cast_pos.mpr hL)

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, ih, EReal.coe_add]

private def incrThresh (N_m : ℕ → ℕ) : ℕ → ℕ
  | 0 => N_m 0
  | m + 1 => max (incrThresh N_m m + 1) (N_m (m + 1))

private lemma le_incrThresh (N_m : ℕ → ℕ) (m : ℕ) : m ≤ incrThresh N_m m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih => exact (Nat.succ_le_succ ih).trans (le_max_left _ _)

private lemma mem_le_incrThresh (N_m : ℕ → ℕ) (m : ℕ) : N_m m ≤ incrThresh N_m m := by
  cases m with
  | zero => exact le_rfl
  | succ m => exact le_max_right _ _

private lemma incrThresh_mono (N_m : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    incrThresh N_m a ≤ incrThresh N_m b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans ((Nat.le_succ _).trans (le_max_left _ _))

/-- **Asymptotic Equivalence for Combined Batch and Online Learning** (`\label{combinedMissRegert}`,
`main.tex:745-760`, eq. 48): when the $\epsilon$-shell capacity gap vanishes and a fixed
single-letter prior approximates the batch capacities uniformly up to arbitrarily small error
$\eta > 0$, $R^*_{N,L}(\Theta) \le R^*_{N,L}(\Theta, \Phi) \le R^*_{N,L}(\Theta) + o(1)$ uniformly
in $L \ge 1$. -/
theorem thmCombinedSettingBounds_stationary [Fintype Y] [Nonempty Y] (Θ₁ : Set (PMF Y))
    (Φ : ∀ M : ℕ, Set (PMF (Fin M → Y))) (ε : ℕ → ℝ) (hΘ₁ : Θ₁.Nonempty)
    (hsub : ∀ M, 1 ≤ M → iidModelClass M Θ₁ ⊆ Φ M)
    (hproj : ∀ (N L : ℕ) (k : Fin L) {P}, P ∈ Φ (N + L) → combSlice N L k P ∈ Φ (N + k.1 + 1))
    (hτ : Tendsto (fun M ↦ if hM : 1 ≤ M then (condCapacity hM (Φ M)).toReal else 0)
      atTop (𝓝 0))
    (hε : ∀ᶠ M in atTop, 0 < ε M)
    (hτ_div : Tendsto
      (fun M ↦ (if hM : 1 ≤ M then (condCapacity hM (Φ M)).toReal else 0) / ε M)
      atTop (𝓝 0))
    (hshell : Tendsto (fun M ↦ if hM : 1 ≤ M then
      (condCapacity hM (epsShell hM (iidModelClass M Θ₁) (Φ M) (ε M))).toReal -
        (condCapacity hM (iidModelClass M Θ₁)).toReal else 0) atTop (𝓝 0))
    (hstat : ∀ η > 0, ∃ p₁ : PMF (PMF Y), IsFinPriorOn Θ₁ p₁ ∧
      ∀ᶠ M in atTop, ∀ (hM : 1 ≤ M),
        (condCapacity hM (iidModelClass M Θ₁)).toReal -
          (priorCondMutualInfo hM (p₁.map (iidModel M))).toReal ≤ η) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, ∀ (L : ℕ) (hL : 1 ≤ L),
        minimaxCombRegret N hL (iidModelClass (N + L) Θ₁) (iidModelClass (N + L) Θ₁) ≤
          minimaxCombRegret N hL (iidModelClass (N + L) Θ₁) (Φ (N + L)) ∧
        minimaxCombRegret N hL (iidModelClass (N + L) Θ₁) (Φ (N + L)) ≤
          minimaxCombRegret N hL (iidModelClass (N + L) Θ₁) (iidModelClass (N + L) Θ₁) +
            (r N : EReal) := by
  classical
  obtain ⟨r₁, hr₁_tend, hr₁_ev⟩ := thmCombinedSettingBounds Θ₁ Φ ε hΘ₁ hsub hproj hτ hε hτ_div
  let s₀ : ℕ → ℝ := fun M ↦ max 0 (if hM : 1 ≤ M then
    (condCapacity hM (epsShell hM (iidModelClass M Θ₁) (Φ M) (ε M))).toReal -
      (condCapacity hM (iidModelClass M Θ₁)).toReal else 0)
  have hs₀_le : ∀ M, s₀ M ≤ Real.log (Fintype.card Y) := fun M ↦ by
    refine max_le (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) ?_
    split_ifs with hM
    · have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (condCapacity_le_log_card hM
        (epsShell hM (iidModelClass M Θ₁) (Φ M) (ε M)))
      rw [ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))] at h1
      linarith [ENNReal.toReal_nonneg (a := condCapacity hM (iidModelClass M Θ₁))]
    · exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hs₀_tend : Tendsto s₀ atTop (𝓝 0) := by
    simpa [s₀] using (tendsto_const_nhds (x := (0 : ℝ))).max hshell
  let s : ℕ → ℝ := fun N ↦ ⨆ m : ℕ, s₀ (N + m + 1)
  have hs_bdd : ∀ N, BddAbove (Set.range fun m : ℕ ↦ s₀ (N + m + 1)) := fun N ↦
    ⟨Real.log (Fintype.card Y), by rintro _ ⟨m, rfl⟩; exact hs₀_le _⟩
  have hs_tend : Tendsto s atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hs₀_tend (δ / 2) (half_pos hδ)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hnn : 0 ≤ s N := (le_max_left _ _).trans (le_ciSup (hs_bdd N) 0)
    have hle : s N ≤ δ / 2 := ciSup_le fun m ↦ by
      have hdist := hN₀ (N + m + 1) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _)] at hdist
      exact hdist.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith
  have hchoice : ∀ m : ℕ, ∃ p₁ : PMF (PMF Y), ∃ N_m : ℕ, IsFinPriorOn Θ₁ p₁ ∧
      ∀ M ≥ N_m, ∀ (hM : 1 ≤ M),
        (condCapacity hM (iidModelClass M Θ₁)).toReal -
          (priorCondMutualInfo hM (p₁.map (iidModel M))).toReal ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := by
    intro m
    obtain ⟨p₁, hp₁, hev⟩ := hstat ((m + 1 : ℕ) : ℝ)⁻¹ (by positivity)
    obtain ⟨N_m, hN_m⟩ := eventually_atTop.mp hev
    exact ⟨p₁, N_m, hp₁, hN_m⟩
  choose pm Nm hpm_fin hpm_bound using hchoice
  let K := incrThresh Nm
  let idxFin : ℕ → Finset ℕ := fun N ↦ (Finset.range (N + 1)).filter (fun m ↦ K m ≤ N)
  have hidx_ne : ∀ {N : ℕ}, K 0 ≤ N → (idxFin N).Nonempty := fun hK0 ↦
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), hK0⟩⟩
  let δ : ℕ → ℝ := fun N ↦
    if hN : K 0 ≤ N then (((idxFin N).max' (hidx_ne hN) + 1 : ℕ) : ℝ)⁻¹ else 1
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun ε₀ hε₀ ↦ ?_
    obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hε₀
    refine ⟨K m₀, fun N hN ↦ ?_⟩
    have hK0 : K 0 ≤ N := (incrThresh_mono Nm (Nat.zero_le m₀)).trans hN
    have hm₀_mem : m₀ ∈ idxFin N := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_incrThresh Nm m₀).trans hN)), hN⟩
    have hm₀_le : m₀ ≤ (idxFin N).max' (hidx_ne hK0) := Finset.le_max' _ _ hm₀_mem
    have hδ_eq : δ N = (((idxFin N).max' (hidx_ne hK0) + 1 : ℕ) : ℝ)⁻¹ := by
      dsimp only [δ]; rw [dite_eq_left hK0]
    have hval_le : δ N ≤ (1 : ℝ) / ((m₀ : ℝ) + 1) := by
      rw [hδ_eq, one_div]
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast Nat.succ_le_succ hm₀_le
    have hnn : 0 ≤ δ N := by rw [hδ_eq]; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hval_le.trans_lt hm₀
  refine ⟨fun N ↦ r₁ N + s N + δ N, ?_, ?_⟩
  · simpa using (hr₁_tend.add hs_tend).add hδ_tend
  · filter_upwards [hr₁_ev, eventually_ge_atTop (K 0)] with N hN_r₁ hK0 L hL
    have hfin := hN_r₁ L hL
    refine ⟨hfin.1, hfin.2.trans ?_⟩
    let m : ℕ := (idxFin N).max' (hidx_ne hK0)
    have hm_le : K m ≤ N := (Finset.mem_filter.mp (Finset.max'_mem _ (hidx_ne hK0))).2
    let p₁ : PMF (PMF Y) := pm m
    have hp₁ : IsFinPriorOn Θ₁ p₁ := hpm_fin m
    let p_comb : PMF (PMF (Fin (N + L) → Y)) := p₁.map (iidModel (N + L))
    have hp_comb : IsFinPriorOn (iidModelClass (N + L) Θ₁) p_comb :=
      isFinPriorOn_map_combSlice hp₁
    have hpen0 : priorExpectation p_comb
        (fun P_φ ↦ combCondSetDiv N L P_φ (iidModelClass (N + L) Θ₁)) = 0 := by
      rw [priorExpectation_eq_sum p_comb hp_comb.1]
      exact Finset.sum_eq_zero fun P hP ↦ by
        simp [combCondSetDiv_eq_zero_of_mem N L (hp_comb.2 (hp_comb.1.mem_toFinset.mp hP))]
    have hcomb_eq : combRegretObjective N hL (iidModelClass (N + L) Θ₁) p_comb =
        (((L : ℝ)⁻¹ : ℝ) : EReal) * ∑ k : Fin L,
          (priorCondMutualInfo (by omega : 1 ≤ N + k.1 + 1) (p₁.map (iidModel (N + k.1 + 1))) :
            EReal) := by
      rw [combRegretObjective_def, hpen0, EReal.coe_ennreal_zero, sub_zero,
        combPriorCondMutualInfo_eq_sum_priorCondMutualInfo N hL p_comb hp_comb.1]
      have hslice_eq : ∀ k : Fin L,
          p_comb.map (combSlice N L k) = p₁.map (iidModel (N + k.1 + 1)) := fun k ↦ by
        simp only [p_comb, PMF.map_comp]
        congr 1; funext q; exact combSlice_iidModel N L k q
      simp_rw [hslice_eq]
      have hne_top : ∀ k : Fin L,
          priorCondMutualInfo (by omega : 1 ≤ N + k.1 + 1) (p₁.map (iidModel (N + k.1 + 1))) ≠ ∞ :=
        fun k ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (priorCondMutualInfo_le_log_card
          (by omega : 1 ≤ N + k.1 + 1) _ (isFinPriorOn_map_combSlice hp₁).1)
      rw [← EReal.coe_ennreal_toReal (ENNReal.sum_ne_top.mpr fun k _ ↦ hne_top k),
        ENNReal.toReal_sum (fun k _ ↦ hne_top k), ← ereal_coe_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [EReal.coe_ennreal_toReal (hne_top k)]
    have hlow : (((L : ℝ)⁻¹ : ℝ) : EReal) * ∑ k : Fin L,
        (priorCondMutualInfo (by omega : 1 ≤ N + k.1 + 1) (p₁.map (iidModel (N + k.1 + 1))) :
          EReal) ≤
        minimaxCombRegret N hL (iidModelClass (N + L) Θ₁) (iidModelClass (N + L) Θ₁) := by
      rw [← hcomb_eq]; exact combRegretObjective_le_minimaxCombRegret N hL hp_comb
    have hstep : ∀ k : Fin L,
        (condCapacity (by omega : 1 ≤ N + k.1 + 1)
          (epsShell (by omega : 1 ≤ N + k.1 + 1) (iidModelClass (N + k.1 + 1) Θ₁)
            (Φ (N + k.1 + 1)) (ε (N + k.1 + 1)))).toReal ≤
        (priorCondMutualInfo (by omega : 1 ≤ N + k.1 + 1)
          (p₁.map (iidModel (N + k.1 + 1)))).toReal + (s N + δ N) := fun k ↦ by
      have h1 : (condCapacity (by omega : 1 ≤ N + k.1 + 1)
            (epsShell (by omega : 1 ≤ N + k.1 + 1) (iidModelClass (N + k.1 + 1) Θ₁)
              (Φ (N + k.1 + 1)) (ε (N + k.1 + 1)))).toReal -
          (condCapacity (by omega : 1 ≤ N + k.1 + 1)
            (iidModelClass (N + k.1 + 1) Θ₁)).toReal ≤ s N := by
        refine le_trans (le_max_right 0 _) ?_
        have hs_eq : s₀ (N + k.1 + 1) = max 0
            ((condCapacity (by omega : 1 ≤ N + k.1 + 1)
              (epsShell (by omega : 1 ≤ N + k.1 + 1) (iidModelClass (N + k.1 + 1) Θ₁)
                (Φ (N + k.1 + 1)) (ε (N + k.1 + 1)))).toReal -
              (condCapacity (by omega : 1 ≤ N + k.1 + 1)
                (iidModelClass (N + k.1 + 1) Θ₁)).toReal) := by
          simp [s₀, show 1 ≤ N + k.1 + 1 by omega]
        rw [← hs_eq]; exact le_ciSup (hs_bdd N) k.1
      have h2 : (condCapacity (by omega : 1 ≤ N + k.1 + 1)
            (iidModelClass (N + k.1 + 1) Θ₁)).toReal -
          (priorCondMutualInfo (by omega : 1 ≤ N + k.1 + 1)
            (p₁.map (iidModel (N + k.1 + 1)))).toReal ≤ δ N := by
        have hM_ge : Nm m ≤ N + k.1 + 1 := (mem_le_incrThresh Nm m).trans (hm_le.trans (by omega))
        have hbd := hpm_bound m (N + k.1 + 1) hM_ge (by omega)
        have hδ_eq : δ N = (((m + 1 : ℕ) : ℝ)⁻¹) := by
          dsimp only [δ]; rw [dite_eq_left hK0]
        rw [hδ_eq]; exact hbd
      linarith
    have hC_ne : ∀ k : Fin L,
        condCapacity (by omega : 1 ≤ N + k.1 + 1)
          (epsShell (by omega : 1 ≤ N + k.1 + 1) (iidModelClass (N + k.1 + 1) Θ₁)
            (Φ (N + k.1 + 1)) (ε (N + k.1 + 1))) ≠ ∞ :=
      fun k ↦ condCapacity_ne_top (by omega : 1 ≤ N + k.1 + 1) _
    have hI_ne : ∀ k : Fin L,
        priorCondMutualInfo (by omega : 1 ≤ N + k.1 + 1) (p₁.map (iidModel (N + k.1 + 1))) ≠ ∞ :=
      fun k ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (priorCondMutualInfo_le_log_card
        (by omega : 1 ≤ N + k.1 + 1) _ (isFinPriorOn_map_combSlice hp₁).1)
    have havg : (((L : ℝ)⁻¹ : ℝ) : EReal) * ∑ k : Fin L,
          (condCapacity (by omega : 1 ≤ N + k.1 + 1)
            (epsShell (by omega : 1 ≤ N + k.1 + 1) (iidModelClass (N + k.1 + 1) Θ₁)
              (Φ (N + k.1 + 1)) (ε (N + k.1 + 1))) : EReal) ≤
        (((L : ℝ)⁻¹ : ℝ) : EReal) * ∑ k : Fin L,
          (priorCondMutualInfo (by omega : 1 ≤ N + k.1 + 1) (p₁.map (iidModel (N + k.1 + 1))) :
            EReal) + ((s N + δ N : ℝ) : EReal) := by
      have hL_coe : ∀ g : Fin L → ℝ, (((L : ℝ)⁻¹ : ℝ) : EReal) * ∑ k : Fin L, (g k : EReal) =
          (((L : ℝ)⁻¹ * ∑ k : Fin L, g k : ℝ) : EReal) := fun g ↦ by
        rw [ereal_coe_sum, ← EReal.coe_mul]
      simp_rw [← EReal.coe_ennreal_toReal (hC_ne _), ← EReal.coe_ennreal_toReal (hI_ne _),
        hL_coe, ← EReal.coe_add, EReal.coe_le_coe_iff]
      calc (L : ℝ)⁻¹ * ∑ k : Fin L, (condCapacity (by omega : 1 ≤ N + k.1 + 1)
              (epsShell (by omega : 1 ≤ N + k.1 + 1) (iidModelClass (N + k.1 + 1) Θ₁)
                (Φ (N + k.1 + 1)) (ε (N + k.1 + 1)))).toReal
          ≤ (L : ℝ)⁻¹ * ∑ k : Fin L, ((priorCondMutualInfo (by omega : 1 ≤ N + k.1 + 1)
                (p₁.map (iidModel (N + k.1 + 1)))).toReal + (s N + δ N)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hstep k)
              (inv_natCast_pos' hL).le
        _ = (L : ℝ)⁻¹ * ∑ k : Fin L, (priorCondMutualInfo (by omega : 1 ≤ N + k.1 + 1)
                (p₁.map (iidModel (N + k.1 + 1)))).toReal + (s N + δ N) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_add, ← mul_assoc,
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
    calc (((L : ℝ)⁻¹ : ℝ) : EReal) * ∑ k : Fin L,
            (condCapacity (by omega : 1 ≤ N + k.1 + 1)
              (epsShell (by omega : 1 ≤ N + k.1 + 1) (iidModelClass (N + k.1 + 1) Θ₁)
                (Φ (N + k.1 + 1)) (ε (N + k.1 + 1))) : EReal) + (r₁ N : EReal)
        ≤ (((L : ℝ)⁻¹ : ℝ) : EReal) * ∑ k : Fin L,
            (priorCondMutualInfo (by omega : 1 ≤ N + k.1 + 1) (p₁.map (iidModel (N + k.1 + 1))) :
              EReal) + ((s N + δ N : ℝ) : EReal) + (r₁ N : EReal) := add_le_add havg le_rfl
      _ ≤ minimaxCombRegret N hL (iidModelClass (N + L) Θ₁) (iidModelClass (N + L) Θ₁) +
            ((s N + δ N : ℝ) : EReal) + (r₁ N : EReal) := add_le_add (add_le_add hlow le_rfl) le_rfl
      _ = minimaxCombRegret N hL (iidModelClass (N + L) Θ₁) (iidModelClass (N + L) Θ₁) +
            ((r₁ N + s N + δ N : ℝ) : EReal) := by
          rw [add_assoc, ← EReal.coe_add]
          congr 1; exact EReal.coe_eq_coe_iff.mpr (by ring)

/-- Specialization of `thmCombinedSettingBounds_stationary` to a single fixed capacity-achieving
single-letter prior `p₁` (`main.tex:745-752`). -/
theorem thmCombinedSettingBounds_stationary_of_fixed_prior [Fintype Y] [Nonempty Y]
    (Θ₁ : Set (PMF Y)) (Φ : ∀ M : ℕ, Set (PMF (Fin M → Y))) (ε : ℕ → ℝ) (hΘ₁ : Θ₁.Nonempty)
    (hsub : ∀ M, 1 ≤ M → iidModelClass M Θ₁ ⊆ Φ M)
    (hproj : ∀ (N L : ℕ) (k : Fin L) {P}, P ∈ Φ (N + L) → combSlice N L k P ∈ Φ (N + k.1 + 1))
    (hτ : Tendsto (fun M ↦ if hM : 1 ≤ M then (condCapacity hM (Φ M)).toReal else 0)
      atTop (𝓝 0))
    (hε : ∀ᶠ M in atTop, 0 < ε M)
    (hτ_div : Tendsto
      (fun M ↦ (if hM : 1 ≤ M then (condCapacity hM (Φ M)).toReal else 0) / ε M)
      atTop (𝓝 0))
    (hshell : Tendsto (fun M ↦ if hM : 1 ≤ M then
      (condCapacity hM (epsShell hM (iidModelClass M Θ₁) (Φ M) (ε M))).toReal -
        (condCapacity hM (iidModelClass M Θ₁)).toReal else 0) atTop (𝓝 0))
    (p₁ : PMF (PMF Y)) (hp₁ : IsFinPriorOn Θ₁ p₁)
    (hfixed : Tendsto (fun M ↦ if hM : 1 ≤ M then
      (condCapacity hM (iidModelClass M Θ₁)).toReal -
        (priorCondMutualInfo hM (p₁.map (iidModel M))).toReal else 0) atTop (𝓝 0)) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, ∀ (L : ℕ) (hL : 1 ≤ L),
        minimaxCombRegret N hL (iidModelClass (N + L) Θ₁) (iidModelClass (N + L) Θ₁) ≤
          minimaxCombRegret N hL (iidModelClass (N + L) Θ₁) (Φ (N + L)) ∧
        minimaxCombRegret N hL (iidModelClass (N + L) Θ₁) (Φ (N + L)) ≤
          minimaxCombRegret N hL (iidModelClass (N + L) Θ₁) (iidModelClass (N + L) Θ₁) +
            (r N : EReal) := by
  refine thmCombinedSettingBounds_stationary Θ₁ Φ ε hΘ₁ hsub hproj hτ hε hτ_div hshell
    fun η hη ↦ ⟨p₁, hp₁, ?_⟩
  filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hfixed η hη)] with M hM hM1
  rw [Real.dist_eq, sub_zero, dite_eq_left hM1] at hM
  exact (le_abs_self _).trans hM.le

end StationaryPriorEquivalence

section NonVacuity

private def combBoundBern (q : ℝ≥0) (hq : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then (q : ℝ≥0∞) else ((1 - q : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true, ENNReal.coe_sub]
    exact add_tsub_cancel_of_le (ENNReal.coe_le_coe.mpr hq))

private lemma combBoundBern_toReal {q : ℝ≥0} (hq : q ≤ 1) (b : Bool) :
    (combBoundBern q hq b).toReal = if b then (q : ℝ) else 1 - q := by
  cases b <;> simp only [combBoundBern, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte,
    ENNReal.coe_toReal, NNReal.coe_sub hq, NNReal.coe_one]

private lemma combBoundBern_ne_zero {q : ℝ≥0} (hq0 : 0 < q) (hq1 : q < 1) (b : Bool) :
    combBoundBern q hq1.le b ≠ 0 := by
  cases b <;> simp only [combBoundBern, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
  · exact ENNReal.coe_ne_zero.mpr (tsub_pos_of_lt hq1).ne'
  · exact ENNReal.coe_ne_zero.mpr hq0.ne'

private def bhattacharyya (q₁ q₂ : PMF Bool) : ℝ :=
  ∑ b : Bool, Real.sqrt ((q₁ b).toReal * (q₂ b).toReal)

private lemma bhattacharyya_nonneg (q₁ q₂ : PMF Bool) : 0 ≤ bhattacharyya q₁ q₂ :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

private lemma bhattacharyya_symm (q₁ q₂ : PMF Bool) :
    bhattacharyya q₁ q₂ = bhattacharyya q₂ q₁ :=
  Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]

private lemma bhattacharyya_lt_one_of_ne {q₁ q₂ : PMF Bool} (hne : q₁ ≠ q₂) :
    bhattacharyya q₁ q₂ < 1 := by
  have hdiff : ∃ b₀ : Bool, (q₁ b₀).toReal ≠ (q₂ b₀).toReal := by
    by_contra hall; push Not at hall
    apply hne; ext b
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)).mp (hall b)
  rcases hdiff with ⟨b₀, hb₀⟩
  have hsq_pos : 0 < (Real.sqrt (q₁ b₀).toReal - Real.sqrt (q₂ b₀).toReal) ^ 2 := by
    refine sq_pos_of_ne_zero fun hsub ↦ hb₀ ?_
    have heq := (Real.sqrt_inj ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp (sub_eq_zero.mp hsub)
    exact heq
  have hsum_pos : 0 < ∑ b : Bool, (Real.sqrt (q₁ b).toReal - Real.sqrt (q₂ b).toReal) ^ 2 :=
    lt_of_lt_of_le hsq_pos (Finset.single_le_sum (f := fun b : Bool ↦
      (Real.sqrt (q₁ b).toReal - Real.sqrt (q₂ b).toReal) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ b₀))
  have hsum_eq : ∑ b : Bool, (Real.sqrt (q₁ b).toReal - Real.sqrt (q₂ b).toReal) ^ 2 =
      2 - 2 * bhattacharyya q₁ q₂ := by
    have hterm : ∀ b : Bool, (Real.sqrt (q₁ b).toReal - Real.sqrt (q₂ b).toReal) ^ 2 =
        (q₁ b).toReal + (q₂ b).toReal - 2 * Real.sqrt ((q₁ b).toReal * (q₂ b).toReal) := fun b ↦ by
      rw [sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg,
        Real.sqrt_mul ENNReal.toReal_nonneg]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      PMF.sum_toReal_eq_one, bhattacharyya]
    ring
  linarith

private lemma real_log_one_add_le_two_sqrt {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ 2 * Real.sqrt t := by
  have h1t : 0 < 1 + t := by linarith
  have hlog : Real.log (1 + t) ≤ 2 * (Real.sqrt (1 + t) - 1) := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h1t)
    have hsq : Real.log (1 + t) = 2 * Real.log (Real.sqrt (1 + t)) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt h1t.le]
    linarith
  have hsqrt : Real.sqrt (1 + t) ≤ 1 + Real.sqrt t := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sqrt_nonneg t, Real.sq_sqrt ht]
  linarith

private lemma sqrt_sum_le_sum_sqrt {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩).trans
      (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
    nlinarith [Real.sqrt_nonneg (f a), Real.sqrt_nonneg (∑ i ∈ s, f i),
      Real.sq_sqrt ha0, Real.sq_sqrt hs0]

private lemma condKLDiv_iidModel_eq_zero_imp_bernoulli {M : ℕ} (hM : 1 ≤ M) {q : ℝ≥0}
    (hq0 : 0 < q) (hq1 : q < 1) {Q : (Fin (M - 1) → Bool) → PMF Bool}
    (h0 : condKLDiv hM (iidModel M (combBoundBern q hq1.le)) Q = 0) :
    (Q (fun _ ↦ true) true).toReal = q := by
  let _ : MeasurableSpace (Fin M → Bool) := ⊤
  have _ : MeasurableSingletonClass (Fin M → Bool) := ⟨fun _ ↦ trivial⟩
  let y0 : Fin M → Bool := fun _ ↦ true
  have hy0 : iidModel M (combBoundBern q hq1.le) y0 ≠ 0 := by
    rw [iidModel_apply]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ combBoundBern_ne_zero hq0 hq1 true
  have hs := congrArg (fun μ : Measure (Fin M → Bool) ↦ (μ {y0}).toReal) (klDiv_eq_zero_iff.mp h0)
  rw [PMF.toMeasure_apply_singleton _ y0 trivial, PMF.toMeasure_apply_singleton _ y0 trivial,
    prefixBindKernel_apply, ENNReal.toReal_mul] at hs
  have hpre_ne : prefixPMF hM (iidModel M (combBoundBern q hq1.le)) (batchPrefix hM y0) ≠ 0 :=
    prefixPMF_ne_zero_of_ne_zero hM hy0
  have hcp := (eq_div_iff (ENNReal.toReal_pos hpre_ne (PMF.apply_ne_top _ _)).ne').mpr
    (by simpa [mul_comm] using hs.symm)
  rw [← condProb_def, condProb_iidModel_of_ne_zero hM (combBoundBern q hq1.le) hy0] at hcp
  simpa [y0, testOutcome_def, batchPrefix_def, combBoundBern_toReal hq1.le] using hcp

private lemma iid_three_mix_kl_bound {M : ℕ} (hM : 1 ≤ M) (qs : Fin 3 → PMF Bool)
    (hfull : ∀ i : Fin 3, ∀ b : Bool, qs i b ≠ 0) {ρ : ℝ}
    (hρ : ∀ i j : Fin 3, i ≠ j → bhattacharyya (qs i) (qs j) ≤ ρ) (i₀ : Fin 3) :
    let idxPrior : PMF (Fin 3) := PMF.uniformFintype (Fin 3)
    let p₀ : PMF (PMF (Fin M → Bool)) := idxPrior.map (fun i ↦ iidModel M (qs i))
    condKLDiv hM (iidModel M (qs i₀)) (mixturePredictor hM p₀) ≤
      ENNReal.ofReal (4 * ρ ^ (M - 1)) := by
  intro idxPrior p₀
  have hmix_eq : ∀ y : Fin M → Bool, mixtureJointPMF p₀ y =
      (3 : ℝ≥0∞)⁻¹ * ∑ i : Fin 3, iidModel M (qs i) y := fun y ↦ by
    have hbind : mixtureJointPMF p₀ = idxPrior.bind (fun i ↦ iidModel M (qs i)) := by
      rw [mixtureJointPMF_def, priorJointPMF_def, PMF.map_bind]
      have hid : (fun P : PMF (Fin M → Bool) ↦ (P.map (fun y ↦ (P, y))).map Prod.snd) = id := by
        funext P; rw [PMF.map_comp]; exact PMF.map_id P
      simp_rw [hid]
      change p₀.bind id = _
      dsimp only [p₀]
      rw [PMF.bind_map]; rfl
    rw [hbind, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [idxPrior, PMF.uniformFintype_apply]
  have hpre_eq : ∀ u : Fin (M - 1) → Bool, prefixPMF hM (mixtureJointPMF p₀) u =
      (3 : ℝ≥0∞)⁻¹ * ∑ i : Fin 3, prefixPMF hM (iidModel M (qs i)) u := fun u ↦ by
    rw [prefixPMF_apply_eq_sum]
    simp_rw [hmix_eq]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← prefixPMF_apply_eq_sum]
  let w : (Fin (M - 1) → Bool) → Fin 3 → ℝ :=
    fun u i ↦ (prefixPMF hM (iidModel M (qs i)) u).toReal
  have hw_pos : ∀ u i, 0 < w u i := fun u i ↦ ENNReal.toReal_pos (by
    rw [prefixPMF_iidModel]; exact Finset.prod_ne_zero_iff.mpr fun t _ ↦ hfull i _)
    (PMF.apply_ne_top _ _)
  have hmix_pre_ne : ∀ u, prefixPMF hM (mixtureJointPMF p₀) u ≠ 0 := fun u ↦ by
    rw [hpre_eq]
    refine mul_ne_zero (ENNReal.inv_ne_zero.mpr (by norm_num)) fun h0 ↦ ?_
    have hz := Finset.sum_eq_zero_iff.mp h0 0 (Finset.mem_univ 0)
    exact (hw_pos u 0).ne' (by simp [w, hz])
  have hQ_pos : ∀ u z, 0 < (mixturePredictor hM p₀ u z).toReal := fun u z ↦ by
    rw [mixturePredictor_def, toReal_modelCondKernel_of_prefix_ne_zero hM (hmix_pre_ne u),
      condProb_def, batchPrefix_snocSeq, hmix_eq, hpre_eq, ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hnum : 0 < (∑ i : Fin 3, iidModel M (qs i) (snocSeq hM u z)).toReal :=
      ENNReal.toReal_pos (fun h0 ↦ by
        have hz := Finset.sum_eq_zero_iff.mp h0 0 (Finset.mem_univ 0)
        rw [iidModel_snocSeq] at hz
        exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hfull 0 _) (hfull 0 z) hz)
        (ENNReal.sum_ne_top.mpr fun _ _ ↦ PMF.apply_ne_top _ _)
    have hden : 0 < (∑ i : Fin 3, prefixPMF hM (iidModel M (qs i)) u).toReal :=
      ENNReal.toReal_pos (fun h0 ↦ by
        have hz := Finset.sum_eq_zero_iff.mp h0 0 (Finset.mem_univ 0)
        rw [prefixPMF_iidModel] at hz
        exact Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ hfull 0 _) hz)
        (ENNReal.sum_ne_top.mpr fun _ _ ↦ PMF.apply_ne_top _ _)
    exact div_pos (mul_pos (by norm_num) hnum) (mul_pos (by norm_num) hden)
  have hsupp : ∀ y : Fin M → Bool, iidModel M (qs i₀) y ≠ 0 →
      mixturePredictor hM p₀ (batchPrefix hM y) (testOutcome hM y) ≠ 0 := fun y _ h0 ↦ by
    have hpos := hQ_pos (batchPrefix hM y) (testOutcome hM y)
    rw [h0, ENNReal.toReal_zero] at hpos; exact hpos.ne' rfl
  rw [condKLDiv_eq_ofReal_sum hM hsupp]
  refine ENNReal.ofReal_le_ofReal ?_
  have hQ_formula : ∀ u z, (mixturePredictor hM p₀ u z).toReal =
      (∑ i : Fin 3, w u i * (qs i z).toReal) / (∑ i : Fin 3, w u i) := fun u z ↦ by
    rw [mixturePredictor_def, toReal_modelCondKernel_of_prefix_ne_zero hM (hmix_pre_ne u),
      condProb_def, batchPrefix_snocSeq, hmix_eq, hpre_eq, ENNReal.toReal_mul, ENNReal.toReal_mul,
      mul_div_mul_left _ _ (by norm_num : (3 : ℝ≥0∞)⁻¹.toReal ≠ 0),
      ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _),
      ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _)]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iidModel_snocSeq, ← prefixPMF_iidModel hM (qs i) u, ENNReal.toReal_mul]
  have hterm_u : ∀ u : Fin (M - 1) → Bool,
      ∑ z : Bool, (iidModel M (qs i₀) (snocSeq hM u z)).toReal *
        Real.log (condProb hM (iidModel M (qs i₀)) (snocSeq hM u z) /
          (mixturePredictor hM p₀ (batchPrefix hM (snocSeq hM u z))
            (testOutcome hM (snocSeq hM u z))).toReal) ≤
      2 * ∑ i ∈ Finset.univ.erase i₀, Real.sqrt (w u i₀ * w u i) := fun u ↦ by
    have hsum_w : 0 < ∑ i : Fin 3, w u i :=
      Finset.sum_pos (fun i _ ↦ hw_pos u i) ⟨i₀, Finset.mem_univ i₀⟩
    have hlog_le : ∀ z : Bool, Real.log (condProb hM (iidModel M (qs i₀)) (snocSeq hM u z) /
        (mixturePredictor hM p₀ (batchPrefix hM (snocSeq hM u z))
          (testOutcome hM (snocSeq hM u z))).toReal) ≤
        Real.log ((∑ i : Fin 3, w u i) / w u i₀) := fun z ↦ by
      have hy : iidModel M (qs i₀) (snocSeq hM u z) ≠ 0 := by
        rw [iidModel_snocSeq]
        exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hfull i₀ _) (hfull i₀ z)
      rw [condProb_iidModel_of_ne_zero hM (qs i₀) hy, batchPrefix_snocSeq, testOutcome_snocSeq,
        hQ_formula]
      have hqs_pos : 0 < (qs i₀ z).toReal := ENNReal.toReal_pos (hfull i₀ z) (PMF.apply_ne_top _ _)
      have hQ_ge : w u i₀ * (qs i₀ z).toReal / (∑ i : Fin 3, w u i) ≤
          (∑ i : Fin 3, w u i * (qs i z).toReal) / (∑ i : Fin 3, w u i) :=
        div_le_div_of_nonneg_right (Finset.single_le_sum (f := fun i ↦ w u i * (qs i z).toReal)
          (fun i _ ↦ mul_nonneg (hw_pos u i).le ENNReal.toReal_nonneg) (Finset.mem_univ i₀))
          hsum_w.le
      have hratio_pos : 0 < (qs i₀ z).toReal /
          ((∑ i : Fin 3, w u i * (qs i z).toReal) / (∑ i : Fin 3, w u i)) :=
        div_pos hqs_pos (div_pos (lt_of_lt_of_le (mul_pos (hw_pos u i₀) hqs_pos)
          (Finset.single_le_sum (f := fun i ↦ w u i * (qs i z).toReal)
            (fun i _ ↦ mul_nonneg (hw_pos u i).le ENNReal.toReal_nonneg) (Finset.mem_univ i₀)))
          hsum_w)
      refine Real.log_le_log hratio_pos ?_
      refine (div_le_div_iff₀ (div_pos (lt_of_lt_of_le (mul_pos (hw_pos u i₀) hqs_pos)
          (Finset.single_le_sum (f := fun i ↦ w u i * (qs i z).toReal)
            (fun i _ ↦ mul_nonneg (hw_pos u i).le ENNReal.toReal_nonneg) (Finset.mem_univ i₀)))
          hsum_w) (hw_pos u i₀)).mpr ?_
      calc (qs i₀ z).toReal * w u i₀ = (w u i₀ * (qs i₀ z).toReal / (∑ i : Fin 3, w u i)) *
            (∑ i : Fin 3, w u i) := by field_simp [hsum_w.ne']
        _ ≤ ((∑ i : Fin 3, w u i * (qs i z).toReal) / (∑ i : Fin 3, w u i)) *
              (∑ i : Fin 3, w u i) := mul_le_mul_of_nonneg_right hQ_ge hsum_w.le
        _ = (∑ i : Fin 3, w u i) *
              ((∑ i : Fin 3, w u i * (qs i z).toReal) / (∑ i : Fin 3, w u i)) := mul_comm _ _
    have hsplit : (∑ i : Fin 3, w u i) / w u i₀ =
        1 + ∑ i ∈ Finset.univ.erase i₀, w u i / w u i₀ := by
      rw [← Finset.add_sum_erase Finset.univ (w u) (Finset.mem_univ i₀), add_div,
        div_self (hw_pos u i₀).ne', Finset.sum_div]
    have hlog_sqrt : Real.log ((∑ i : Fin 3, w u i) / w u i₀) ≤
        2 * ∑ i ∈ Finset.univ.erase i₀, Real.sqrt (w u i / w u i₀) := by
      rw [hsplit]
      refine (real_log_one_add_le_two_sqrt (Finset.sum_nonneg fun i _ ↦
        div_nonneg (hw_pos u i).le (hw_pos u i₀).le)).trans ?_
      refine mul_le_mul_of_nonneg_left (sqrt_sum_le_sum_sqrt _ fun i _ ↦
        div_nonneg (hw_pos u i).le (hw_pos u i₀).le) (by norm_num)
    calc ∑ z : Bool, (iidModel M (qs i₀) (snocSeq hM u z)).toReal *
            Real.log (condProb hM (iidModel M (qs i₀)) (snocSeq hM u z) /
              (mixturePredictor hM p₀ (batchPrefix hM (snocSeq hM u z))
                (testOutcome hM (snocSeq hM u z))).toReal)
        ≤ ∑ z : Bool, (w u i₀ * (qs i₀ z).toReal) *
            Real.log ((∑ i : Fin 3, w u i) / w u i₀) := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          rw [iidModel_snocSeq, ← prefixPMF_iidModel hM (qs i₀) u, ENNReal.toReal_mul]
          exact mul_le_mul_of_nonneg_left (hlog_le z)
            (mul_nonneg (hw_pos u i₀).le ENNReal.toReal_nonneg)
      _ = w u i₀ * Real.log ((∑ i : Fin 3, w u i) / w u i₀) := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
      _ ≤ w u i₀ * (2 * ∑ i ∈ Finset.univ.erase i₀, Real.sqrt (w u i / w u i₀)) :=
          mul_le_mul_of_nonneg_left hlog_sqrt (hw_pos u i₀).le
      _ = 2 * ∑ i ∈ Finset.univ.erase i₀, Real.sqrt (w u i₀ * w u i) := by
          rw [mul_left_comm, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          calc w u i₀ * Real.sqrt (w u i / w u i₀)
              = Real.sqrt (w u i₀ ^ 2) * Real.sqrt (w u i / w u i₀) := by
                  rw [Real.sqrt_sq (hw_pos u i₀).le]
            _ = Real.sqrt (w u i₀ ^ 2 * (w u i / w u i₀)) :=
                  (Real.sqrt_mul (sq_nonneg _) (w u i / w u i₀)).symm
            _ = Real.sqrt (w u i₀ * w u i) := by
                  congr 1; field_simp [(hw_pos u i₀).ne']
  have hbhat_sum : ∀ i : Fin 3, ∑ u : Fin (M - 1) → Bool, Real.sqrt (w u i₀ * w u i) =
      bhattacharyya (qs i₀) (qs i) ^ (M - 1) := fun i ↦ by
    have hprod : ∀ u : Fin (M - 1) → Bool, Real.sqrt (w u i₀ * w u i) =
        ∏ t : Fin (M - 1), Real.sqrt ((qs i₀ (u t)).toReal * (qs i (u t)).toReal) := fun u ↦ by
      simp only [w, prefixPMF_iidModel, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
      exact Real.sqrt_prod Finset.univ fun _ _ ↦
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    simp_rw [hprod, ← Fintype.prod_sum (fun (_ : Fin (M - 1)) (b : Bool) ↦
      Real.sqrt ((qs i₀ b).toReal * (qs i b).toReal))]
    simp [bhattacharyya]
  calc ∑ y : Fin M → Bool, (iidModel M (qs i₀) y).toReal *
          Real.log (condProb hM (iidModel M (qs i₀)) y /
            (mixturePredictor hM p₀ (batchPrefix hM y) (testOutcome hM y)).toReal)
      = ∑ u : Fin (M - 1) → Bool, ∑ z : Bool,
          (iidModel M (qs i₀) (snocSeq hM u z)).toReal *
            Real.log (condProb hM (iidModel M (qs i₀)) (snocSeq hM u z) /
              (mixturePredictor hM p₀ (batchPrefix hM (snocSeq hM u z))
                (testOutcome hM (snocSeq hM u z))).toReal) := by
        rw [← Equiv.sum_comp (seqSplitEquiv hM).symm, Fintype.sum_prod_type]
        simp_rw [seqSplitEquiv_symm_apply]
    _ ≤ ∑ u : Fin (M - 1) → Bool,
          (2 * ∑ i ∈ Finset.univ.erase i₀, Real.sqrt (w u i₀ * w u i)) :=
        Finset.sum_le_sum fun u _ ↦ hterm_u u
    _ = 2 * ∑ i ∈ Finset.univ.erase i₀, bhattacharyya (qs i₀) (qs i) ^ (M - 1) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        exact congrArg (2 * ·) (Finset.sum_congr rfl fun i _ ↦ hbhat_sum i)
    _ ≤ 2 * ∑ _ ∈ Finset.univ.erase i₀, ρ ^ (M - 1) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by norm_num)
        exact pow_le_pow_left₀ (bhattacharyya_nonneg _ _)
          (hρ i₀ i (Finset.ne_of_mem_erase hi).symm) _
    _ = 4 * ρ ^ (M - 1) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num; ring

private lemma tendsto_nat_add_mul_pow {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (fun M : ℕ ↦ ((M + 2 : ℕ) : ℝ) * ρ ^ (M - 1)) atTop (𝓝 0) := by
  let r : ℝ := max (1 / 2) (Real.sqrt ρ)
  have hr0 : 0 < r := lt_max_of_lt_left (by norm_num)
  have hr1 : r < 1 := max_lt (by norm_num) (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1) |>.mpr
    (by simpa using hρ1))
  have hρ_le : ρ ≤ r ^ 2 :=
    (Real.sq_sqrt hρ0).ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)
  let b : ℝ := r⁻¹ - 1
  have hb : 0 < b := sub_pos.mpr (one_lt_inv₀ hr0 |>.mpr hr1)
  have h1b : 1 + b = r⁻¹ := by dsimp only [b]; ring
  have hlin : ∀ k : ℕ, (k : ℝ) * r ^ k ≤ b⁻¹ := fun k ↦ by
    have hpow : 1 + (k : ℝ) * b ≤ r⁻¹ ^ k := by
      simpa [h1b] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ b) k
    have hrk : 0 < r ^ k := pow_pos hr0 k
    have hk_le : (k : ℝ) * b ≤ (r ^ k)⁻¹ := by
      rw [← inv_pow]; linarith
    calc (k : ℝ) * r ^ k ≤ ((r ^ k)⁻¹ / b) * r ^ k := by
          refine mul_le_mul_of_nonneg_right ?_ hrk.le
          exact (le_div_iff₀ hb).mpr hk_le
      _ = b⁻¹ := by field_simp [hrk.ne', hb.ne']
  have hpow : Tendsto (fun M : ℕ ↦ r ^ (M - 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp (tendsto_sub_atTop_nat 1)
  have hlim : Tendsto (fun M : ℕ ↦ (b⁻¹ + 3) * r ^ (M - 1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := b⁻¹ + 3)).mul hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun M ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0 _))
    (eventually_ge_atTop 1 |>.mono fun M hM ↦ ?_)
  · have hsub1 : ((M + 2 : ℕ) : ℝ) = ((M - 1 : ℕ) : ℝ) + 3 := by
      rw [Nat.cast_add, Nat.cast_sub hM, Nat.cast_one]; ring
    have hr_le1 : r ^ (M - 1) ≤ 1 := pow_le_one₀ hr0.le hr1.le
    calc ((M + 2 : ℕ) : ℝ) * ρ ^ (M - 1)
        = ((M - 1 : ℕ) : ℝ) * ρ ^ (M - 1) + 3 * ρ ^ (M - 1) := by rw [hsub1, add_mul]
      _ ≤ ((M - 1 : ℕ) : ℝ) * (r ^ 2) ^ (M - 1) + 3 * (r ^ 2) ^ (M - 1) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρ_le _) (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρ_le _) (by norm_num))
      _ = (((M - 1 : ℕ) : ℝ) * r ^ (M - 1)) * r ^ (M - 1) + 3 * r ^ (M - 1) * r ^ (M - 1) := by
          rw [← pow_mul, mul_comm 2 (M - 1), pow_mul, sq, mul_assoc, mul_assoc]
      _ ≤ b⁻¹ * r ^ (M - 1) + 3 * 1 * r ^ (M - 1) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_right (hlin (M - 1)) (pow_nonneg hr0.le _))
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hr_le1 (by norm_num)) (pow_nonneg hr0.le _))
      _ = (b⁻¹ + 3) * r ^ (M - 1) := by ring

/-- **Non-vacuity witness for Theorem 5, i.i.d. shell equality, and stationary-prior equivalence**:
on `Y = Bool`, $\Theta_1 = \{\mathrm{Ber}(1/2), \mathrm{Ber}(1/3)\} \subset \Phi_1 =
\{\mathrm{Ber}(1/2), \mathrm{Ber}(1/3), \mathrm{Ber}(3/4)\}$, $\Phi_M = \mathrm{iidModelClass}(M,
\Phi_1)$, and $\epsilon_M = (M + 2)^{-1}$ satisfy all hypotheses of `thmCombinedSettingBounds`,
`epsShell_iidModelClass_eq_of_fullSupport`, and `thmCombinedSettingBounds_stationary` with strictly
positive batch capacity and strictly positive misspecification divergence. -/
theorem exists_nondegenerate_combined_bounds_witness :
    ∃ (Θ₁ Φ₁ : Set (PMF Bool)) (Φ : ∀ M : ℕ, Set (PMF (Fin M → Bool))) (ε : ℕ → ℝ),
      Θ₁.Nonempty ∧ Θ₁ ⊂ Φ₁ ∧
      (∀ q ∈ Θ₁, ∀ b : Bool, q b ≠ 0) ∧
      (∃ q ∈ Φ₁, 0 < singleSetDiv q Θ₁ ∧ singleSetDiv q Θ₁ ≠ ∞) ∧
      (∀ M (hM : 1 ≤ M), 0 < condCapacity hM (iidModelClass M Θ₁)) ∧
      (∀ M, 1 ≤ M → iidModelClass M Θ₁ ⊆ Φ M) ∧
      (∀ (N L : ℕ) (k : Fin L) {P}, P ∈ Φ (N + L) → combSlice N L k P ∈ Φ (N + k.1 + 1)) ∧
      Tendsto (fun M ↦ if hM : 1 ≤ M then (condCapacity hM (Φ M)).toReal else 0)
        atTop (𝓝 0) ∧
      (∀ᶠ M in atTop, 0 < ε M) ∧
      Tendsto
        (fun M ↦ (if hM : 1 ≤ M then (condCapacity hM (Φ M)).toReal else 0) / ε M)
        atTop (𝓝 0) ∧
      Tendsto (fun M ↦ if hM : 1 ≤ M then
        (condCapacity hM (epsShell hM (iidModelClass M Θ₁) (Φ M) (ε M))).toReal -
          (condCapacity hM (iidModelClass M Θ₁)).toReal else 0) atTop (𝓝 0) ∧
      (∀ η > 0, ∃ p₁ : PMF (PMF Bool), IsFinPriorOn Θ₁ p₁ ∧
        ∀ᶠ M in atTop, ∀ (hM : 1 ≤ M),
          (condCapacity hM (iidModelClass M Θ₁)).toReal -
            (priorCondMutualInfo hM (p₁.map (iidModel M))).toReal ≤ η) ∧
      (∀ M (hM : 1 ≤ M),
        epsShell hM (iidModelClass M Θ₁) (Φ M) (ε M) = iidEpsShell M Θ₁ Φ₁ (ε M)) ∧
      (∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
        ∀ᶠ N in atTop, ∀ (L : ℕ) (hL : 1 ≤ L),
          minimaxCombRegret N hL (iidModelClass (N + L) Θ₁) (iidModelClass (N + L) Θ₁) ≤
            minimaxCombRegret N hL (iidModelClass (N + L) Θ₁) (Φ (N + L)) ∧
          minimaxCombRegret N hL (iidModelClass (N + L) Θ₁) (Φ (N + L)) ≤
            minimaxCombRegret N hL (iidModelClass (N + L) Θ₁) (iidModelClass (N + L) Θ₁) +
              (r N : EReal)) := by
  have h12_1 : (1 / 2 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  have h13_1 : (1 / 3 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  have h34_1 : (3 / 4 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  let q₁ := combBoundBern (1 / 2) h12_1
  let q₂ := combBoundBern (1 / 3) h13_1
  let q₃ := combBoundBern (3 / 4) h34_1
  have hne12 : q₁ ≠ q₂ := fun h ↦ by
    have hv := congrArg (fun q : PMF Bool ↦ (q true).toReal) h
    simp only [q₁, q₂, combBoundBern_toReal, ↓reduceIte] at hv; norm_num at hv
  have hne13 : q₁ ≠ q₃ := fun h ↦ by
    have hv := congrArg (fun q : PMF Bool ↦ (q true).toReal) h
    simp only [q₁, q₃, combBoundBern_toReal, ↓reduceIte] at hv; norm_num at hv
  have hne23 : q₂ ≠ q₃ := fun h ↦ by
    have hv := congrArg (fun q : PMF Bool ↦ (q true).toReal) h
    simp only [q₂, q₃, combBoundBern_toReal, ↓reduceIte] at hv; norm_num at hv
  let Θ₁ : Set (PMF Bool) := {q₁, q₂}
  let Φ₁ : Set (PMF Bool) := {q₁, q₂, q₃}
  let Φ : ∀ M : ℕ, Set (PMF (Fin M → Bool)) := fun M ↦ iidModelClass M Φ₁
  let ε : ℕ → ℝ := fun M ↦ ((M + 2 : ℕ) : ℝ)⁻¹
  have hΘ₁_ne : Θ₁.Nonempty := ⟨q₁, by simp [Θ₁]⟩
  have hΘ₁_sub : Θ₁ ⊆ Φ₁ := by
    rintro q (rfl | rfl) <;> simp [Φ₁]
  have hΘ₁_ssub : Θ₁ ⊂ Φ₁ := ⟨hΘ₁_sub, fun h ↦ by
    have hm : q₃ ∈ Θ₁ := h (by simp [Φ₁])
    rcases hm with h31 | h32
    · exact hne13 h31.symm
    · exact hne23 h32.symm⟩
  have hq₁_ne : ∀ b : Bool, q₁ b ≠ 0 := combBoundBern_ne_zero (by norm_num) (by norm_num)
  have hq₂_ne : ∀ b : Bool, q₂ b ≠ 0 := combBoundBern_ne_zero (by norm_num) (by norm_num)
  have hq₃_ne : ∀ b : Bool, q₃ b ≠ 0 := combBoundBern_ne_zero (by norm_num) (by norm_num)
  have hfull_Θ₁ : ∀ q ∈ Θ₁, ∀ b : Bool, q b ≠ 0 := by
    rintro q (rfl | rfl) <;> [exact hq₁_ne; exact hq₂_ne]
  have hdiv_pos : ∀ {q : PMF Bool}, q₃ ≠ q → (∀ b : Bool, q b ≠ 0) → 0 < singleDiv q₃ q := by
    intro q hne _
    let _ : MeasurableSpace Bool := ⊤
    have _ : MeasurableSingletonClass Bool := ⟨fun _ ↦ trivial⟩
    rw [pos_iff_ne_zero]; intro h0
    have heq := klDiv_eq_zero_iff.mp h0
    apply hne; ext b
    have hs := congrArg (fun μ : Measure Bool ↦ μ {b}) heq
    rwa [PMF.toMeasure_apply_singleton _ b trivial, PMF.toMeasure_apply_singleton _ b trivial] at hs
  have hdiv31_pos : 0 < singleDiv q₃ q₁ := hdiv_pos hne13.symm hq₁_ne
  have hdiv32_pos : 0 < singleDiv q₃ q₂ := hdiv_pos hne23.symm hq₂_ne
  have hdiv31_ne : singleDiv q₃ q₁ ≠ ∞ := by
    rw [singleDiv_eq_ofReal_sum (fun b _ ↦ (q₁.mem_support_iff b).2 (hq₁_ne b))]
    exact ENNReal.ofReal_ne_top
  have hset3_pos : 0 < singleSetDiv q₃ Θ₁ := by
    rw [singleSetDiv_def]
    refine lt_of_lt_of_le (lt_min hdiv31_pos hdiv32_pos) (le_iInf₂ fun q hq ↦ ?_)
    rcases hq with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hset3_ne : singleSetDiv q₃ Θ₁ ≠ ∞ :=
    ne_top_of_le_ne_top hdiv31_ne (iInf₂_le q₁ (by simp [Θ₁]))
  have hcap_Θ_pos : ∀ M (hM : 1 ≤ M), 0 < condCapacity hM (iidModelClass M Θ₁) := fun M hM ↦ by
    have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num
    let p_u := (PMF.pure (iidModel M q₁)).mix hhalf (PMF.pure (iidModel M q₂))
    have hp_u : IsFinPriorOn (iidModelClass M Θ₁) p_u := isFinPriorOn_mix hhalf
      (isFinPriorOn_pure ⟨q₁, by simp [Θ₁], rfl⟩)
      (isFinPriorOn_pure ⟨q₂, by simp [Θ₁], rfl⟩)
    refine lt_of_lt_of_le ?_ (condCapacity_def hM (iidModelClass M Θ₁) ▸ le_iSup₂_of_le p_u hp_u
      le_rfl)
    rw [pos_iff_ne_zero]; intro h0
    rw [priorCondMutualInfo_eq_priorExpectation_condKLDiv hM p_u hp_u.1, priorExpectation_def] at h0
    have hkl0 : ∀ P, p_u P ≠ 0 → condKLDiv hM P (mixturePredictor hM p_u) = 0 := fun P hP ↦
      (mul_eq_zero.mp (le_antisymm ((tsum_eq_zero_iff.mp h0) P).le zero_le)).resolve_left hP
    have h1 := condKLDiv_iidModel_eq_zero_imp_bernoulli hM (by norm_num) (by norm_num)
      (hkl0 (iidModel M q₁) (by simp [p_u, PMF.mix_apply]))
    have h2 := condKLDiv_iidModel_eq_zero_imp_bernoulli hM (by norm_num) (by norm_num)
      (hkl0 (iidModel M q₂) (by simp [p_u, PMF.mix_apply]))
    have heq : ((1 / 2 : ℝ≥0) : ℝ) = ((1 / 3 : ℝ≥0) : ℝ) := h1.symm.trans h2
    norm_num at heq
  let qs : Fin 3 → PMF Bool := fun i ↦ if i = 0 then q₁ else if i = 1 then q₂ else q₃
  have hqs_full : ∀ i : Fin 3, ∀ b : Bool, qs i b ≠ 0 := fun i ↦ by
    fin_cases i <;> [exact hq₁_ne; exact hq₂_ne; exact hq₃_ne]
  let ρMax : ℝ :=
    max (bhattacharyya q₁ q₂) (max (bhattacharyya q₁ q₃) (bhattacharyya q₂ q₃))
  have hρ_nn : 0 ≤ ρMax := (bhattacharyya_nonneg q₁ q₂).trans (le_max_left _ _)
  have hρ_lt : ρMax < 1 := max_lt (bhattacharyya_lt_one_of_ne hne12)
    (max_lt (bhattacharyya_lt_one_of_ne hne13) (bhattacharyya_lt_one_of_ne hne23))
  have hρ_pair : ∀ i j : Fin 3, i ≠ j → bhattacharyya (qs i) (qs j) ≤ ρMax := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [qs] at hij ⊢
    · exact absurd rfl hij
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [bhattacharyya_symm]; exact le_max_left _ _
    · exact absurd rfl hij
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · rw [bhattacharyya_symm]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [bhattacharyya_symm]; exact (le_max_right _ _).trans (le_max_right _ _)
    · exact absurd rfl hij
  have hcap_Φ_le : ∀ M (hM : 1 ≤ M), (condCapacity hM (Φ M)).toReal ≤ 4 * ρMax ^ (M - 1) := by
    intro M hM
    let idxPrior : PMF (Fin 3) := PMF.uniformFintype (Fin 3)
    let p₀ : PMF (PMF (Fin M → Bool)) := idxPrior.map (fun i ↦ iidModel M (qs i))
    have hcap_enn : condCapacity hM (Φ M) ≤ ENNReal.ofReal (4 * ρMax ^ (M - 1)) := by
      rw [condCapacity_def]
      refine iSup₂_le fun p hp ↦ (priorExpectation_condKLDiv_ge hM p hp.1
        (mixturePredictor hM p₀)).trans ?_
      rw [priorExpectation_eq_sum p hp.1]
      refine (Finset.sum_le_sum (g := fun P ↦ p P * ENNReal.ofReal (4 * ρMax ^ (M - 1)))
        fun P hP ↦ ?_).trans_eq ?_
      · obtain ⟨q, hq, rfl⟩ := hp.2 (hp.1.mem_toFinset.mp hP)
        obtain ⟨i₀, rfl⟩ : ∃ i₀ : Fin 3, qs i₀ = q := by
          rcases hq with rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        exact mul_le_mul_of_nonneg_left (iid_three_mix_kl_bound hM qs hqs_full hρ_pair i₀) zero_le
      · rw [← Finset.sum_mul, (tsum_eq_sum (s := hp.1.toFinset) fun P hP ↦
          not_not.mp fun hne ↦ hP (hp.1.mem_toFinset.mpr
            ((PMF.mem_support_iff _ _).mpr hne))).symm.trans p.tsum_coe, one_mul]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcap_enn).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (pow_nonneg hρ_nn _)))
  have hsub : ∀ M, 1 ≤ M → iidModelClass M Θ₁ ⊆ Φ M := fun M _ ↦ iidModelClass_mono M hΘ₁_sub
  have hproj : ∀ (N L : ℕ) (k : Fin L) {P}, P ∈ Φ (N + L) →
      combSlice N L k P ∈ Φ (N + k.1 + 1) := fun N L k P hP ↦ iidModelClass_projective Φ₁ N L k hP
  have hτ : Tendsto (fun M ↦ if hM : 1 ≤ M then (condCapacity hM (Φ M)).toReal else 0)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall fun M ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (eventually_ge_atTop 1 |>.mono fun M hM ↦ by
        rw [dite_eq_left hM]; exact hcap_Φ_le M hM)
    have hpow : Tendsto (fun M : ℕ ↦ ρMax ^ (M - 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).comp (tendsto_sub_atTop_nat 1)
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul hpow
  have hε : ∀ᶠ M in atTop, 0 < ε M := Eventually.of_forall fun M ↦ by dsimp only [ε]; positivity
  have hτ_div : Tendsto
      (fun M ↦ (if hM : 1 ≤ M then (condCapacity hM (Φ M)).toReal else 0) / ε M)
      atTop (𝓝 0) := by
    have hlim4 : Tendsto (fun M : ℕ ↦ (4 : ℝ) * (((M + 2 : ℕ) : ℝ) * ρMax ^ (M - 1)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := (4 : ℝ))).mul (tendsto_nat_add_mul_pow hρ_nn hρ_lt)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim4
      (Eventually.of_forall fun M ↦ div_nonneg (by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) (by dsimp only [ε]; positivity))
      (eventually_ge_atTop 1 |>.mono fun M hM ↦ ?_)
    rw [dite_eq_left hM]; dsimp only [ε]; rw [div_inv_eq_mul]
    calc (condCapacity hM (Φ M)).toReal * ((M + 2 : ℕ) : ℝ)
        ≤ (4 * ρMax ^ (M - 1)) * ((M + 2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (hcap_Φ_le M hM) (Nat.cast_nonneg _)
      _ = 4 * (((M + 2 : ℕ) : ℝ) * ρMax ^ (M - 1)) := by ring
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    change Tendsto (fun M : ℕ ↦ ((M + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0)
    exact (tendsto_add_atTop_iff_nat 2).mpr (by simpa [one_div] using
      (tendsto_one_div_atTop_nhds_zero_nat : Tendsto (fun M : ℕ ↦ (1 : ℝ) / M) atTop (𝓝 0)))
  have hshell_eq : ∀ M (hM : 1 ≤ M),
      epsShell hM (iidModelClass M Θ₁) (Φ M) (ε M) = iidEpsShell M Θ₁ Φ₁ (ε M) := fun M hM ↦
    epsShell_iidModelClass_eq_of_fullSupport hM Θ₁ Φ₁ hfull_Θ₁ (ε M)
  have hshell : Tendsto (fun M ↦ if hM : 1 ≤ M then
      (condCapacity hM (epsShell hM (iidModelClass M Θ₁) (Φ M) (ε M))).toReal -
        (condCapacity hM (iidModelClass M Θ₁)).toReal else 0) atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    have hd_pos : 0 < (singleSetDiv q₃ Θ₁).toReal := ENNReal.toReal_pos hset3_pos.ne' hset3_ne
    filter_upwards [eventually_ge_atTop 1, hε_tend.eventually (gt_mem_nhds hd_pos)] with M hM hlt
    have hset_eq : {q ∈ Φ₁ | singleSetDiv q Θ₁ < ENNReal.ofReal (ε M)} = Θ₁ := by
      ext q; constructor
      · rintro ⟨hqΦ, hqlt⟩
        rcases hqΦ with rfl | rfl | rfl
        · simp [Θ₁]
        · simp [Θ₁]
        · exfalso
          have hle : singleSetDiv q₃ Θ₁ ≤ ENNReal.ofReal (ε M) := hqlt.le
          have hle_real := (ENNReal.toReal_le_toReal hset3_ne ENNReal.ofReal_ne_top).mpr hle
          rw [ENNReal.toReal_ofReal (by dsimp only [ε]; positivity)] at hle_real
          linarith
      · intro hq; refine ⟨hΘ₁_sub hq, ?_⟩
        rw [singleSetDiv_def]
        exact (iInf₂_le q hq).trans_lt (by rw [singleDiv_self]; exact ENNReal.ofReal_pos.mpr (by
          dsimp only [ε]; positivity))
    have hsh : epsShell hM (iidModelClass M Θ₁) (Φ M) (ε M) = iidModelClass M Θ₁ := by
      rw [hshell_eq M hM, iidEpsShell_def, hset_eq]
    rw [dite_eq_left hM, hsh, sub_self]
  have hstat : ∀ η > 0, ∃ p₁ : PMF (PMF Bool), IsFinPriorOn Θ₁ p₁ ∧
      ∀ᶠ M in atTop, ∀ (hM : 1 ≤ M),
        (condCapacity hM (iidModelClass M Θ₁)).toReal -
          (priorCondMutualInfo hM (p₁.map (iidModel M))).toReal ≤ η := fun η hη ↦ by
    refine ⟨PMF.pure q₁, isFinPriorOn_pure (by simp [Θ₁]), ?_⟩
    filter_upwards [eventually_ge_atTop 1, hτ.eventually (gt_mem_nhds hη)] with M hM hτM _
    rw [dite_eq_left hM] at hτM
    have hcap_le : condCapacity hM (iidModelClass M Θ₁) ≤ condCapacity hM (Φ M) := by
      rw [condCapacity_def, condCapacity_def]
      exact iSup₂_le fun p hp ↦ le_iSup₂_of_le p ⟨hp.1, hp.2.trans (hsub M hM)⟩ le_rfl
    have hcap_real := ENNReal.toReal_mono (condCapacity_ne_top hM (Φ M)) hcap_le
    linarith [ENNReal.toReal_nonneg (a := priorCondMutualInfo hM ((PMF.pure q₁).map (iidModel M)))]
  exact ⟨Θ₁, Φ₁, Φ, ε, hΘ₁_ne, hΘ₁_ssub, hfull_Θ₁, ⟨q₃, by simp [Φ₁], hset3_pos, hset3_ne⟩,
    hcap_Θ_pos, hsub, hproj, hτ, hε, hτ_div, hshell, hstat, hshell_eq,
    thmCombinedSettingBounds_stationary Θ₁ Φ ε hΘ₁_ne hsub hproj hτ hε hτ_div hshell hstat⟩

end NonVacuity

end Papers.arxiv_2405_07252
