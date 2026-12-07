module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v2,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15015.ExamplesTV

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Non-Vacuity and Case III Strict Separation Witnesses

Concrete Section VI operating-point witnesses demonstrating strict separation between the
classical rate-distortion function and the total-variation and Jensen–Shannon
rate-distortion-perception functions on `ber15` under Hamming distortion.

## Main declarations
* `exists_ber15_caseIII_strict`: strict Case III separation under `pmfFDiv fTV` across
  `D < 0.15`, `D = 0.15`, and `D > 0.15`.
* `exists_ber15_caseIII_strict_fJS`: strict Case III separation under the smooth Jensen–Shannon
  divergence `pmfFDiv fJS` at `(1 / 10, 1 / 500)` and `(3 / 20, 1 / 20)`.

## Source correspondence (`main.tex`)
* `\label{example: RAM}` (`lines 726–803`), `\label{fig:RAM_TV}`, and Section VI-B/C:
  non-vacuity and strict Case III witnesses `exists_ber15_caseIII_strict` and
  `exists_ber15_caseIII_strict_fJS`.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Non-Vacuity & Case III Strict Witnesses (`Section VI-B/C`) -/

section NonVacuityAndWitnesses

/-- **Non-vacuity & Case III strict separation under `pmfFDiv fTV` on `ber15`**:
exhibits explicit operating points in Case III across all three regimes `D < 0.15`, `D = 0.15`,
and `D > 0.15` (`lines 715–722, 801–806`):
* `(D, P) = (1 / 10, 1 / 20)` (`D < 0.15`):
  `0 < R_RD < R_TV = berTVCaseIIIRate (3 / 20) (1 / 10) (1 / 20)`.
* `(D, P) = (3 / 20, 1 / 20)` (`D = 0.15`):
  `R_RD = 0 < R_TV = berTVCaseIIIRate (3 / 20) (3 / 20) (1 / 20)`.
* `(D, P) = (17 / 100, 1 / 20)` (`D > 0.15`):
  `R_RD = 0 < R_TV = berTVCaseIIIRate (3 / 20) (17 / 100) (1 / 20)`. -/
theorem exists_ber15_caseIII_strict :
    0 < rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fTV) (1 / 10) (1 / 20) ∧
      rateDistortion ber15 (hammingDistortion Bool) (1 / 10) <
        rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fTV) (1 / 10) (1 / 20) ∧
      rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fTV) (1 / 10) (1 / 20) =
        berTVCaseIIIRate (3 / 20) (1 / 10) (1 / 20) ∧
      rateDistortion ber15 (hammingDistortion Bool) (3 / 20) = 0 ∧
      0 < rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fTV) (3 / 20) (1 / 20) ∧
      rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fTV) (3 / 20) (1 / 20) =
        berTVCaseIIIRate (3 / 20) (3 / 20) (1 / 20) ∧
      rateDistortion ber15 (hammingDistortion Bool) (17 / 100) = 0 ∧
      0 < rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fTV) (17 / 100) (1 / 20) ∧
      rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fTV) (17 / 100) (1 / 20) =
        berTVCaseIIIRate (3 / 20) (17 / 100) (1 / 20) := by
  have h10_pos :
      0 < rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fTV) (1 / 10) (1 / 20) := by
    have hnn := rdpfReal_nonneg ber15 (hammingDistortion Bool) (pmfFDiv fTV) (1 / 10) (1 / 20)
    refine lt_of_le_of_ne hnn ?_
    intro h0
    have hle := (ber15_rdpfReal_fTV_eq_zero_iff (by norm_num) (by norm_num)).mp h0.symm
    norm_num at hle
  have h10_eq : rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fTV) (1 / 10) (1 / 20) =
      berTVCaseIIIRate (3 / 20) (1 / 10) (1 / 20) := by
    rw [ber15_rdpfReal_fTV_eq (by norm_num) (by norm_num)]
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  have h10_strict : rateDistortion ber15 (hammingDistortion Bool) (1 / 10) <
      rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fTV) (1 / 10) (1 / 20) := by
    have hfeas :
        (rdpfFeasibleSet ber15 (hammingDistortion Bool) (pmfFDiv fTV) (1 / 10) (1 / 20)).Nonempty :=
      ⟨PMF.pure, pure_mem_rdpfFeasibleSet_of_diag_zero (fun _ ↦ hammingDistortion_self Bool _)
        (pmfFDiv_self fTV_one ber15) (by norm_num) (by norm_num)⟩
    have hle := rateDistortion_le_rdpfReal hfeas
    refine lt_of_le_of_ne hle ?_
    intro heq
    obtain ⟨Qstar, hQstar_feas, _, hQstar_mi⟩ :=
      exists_achiever_rdpf_pmfFDiv convexOn_fTV fTV_one hfeas
    have hrd_val : rateDistortion ber15 (hammingDistortion Bool) (1 / 10) =
        Real.binEntropy (3 / 20) - Real.binEntropy (1 / 10) := by
      rw [ber15_def, rateDistortion_bernoulliPMF_hamming (by norm_num) (by norm_num) (by norm_num),
        ite_eq_left (by norm_num)]
    have hmarg_rd : (channelOutputPMF ber15 Qstar true).toReal = 1 / 16 := by
      have h := bernoulliPMF_rd_marginal_eq_of_le (p := 3 / 20) (D := 1 / 10) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (by rw [← ber15_def]; exact (mem_rdpfFeasibleSet_iff.mp hQstar_feas).1)
        (by rw [← ber15_def, hQstar_mi, ← heq, hrd_val])
      rw [← ber15_def] at h; linarith
    have hdiv := (pmfFDiv_fTV_bernoulliPMF_le_iff (p := 3 / 20) (by norm_num) (by norm_num)
      (channelOutputPMF ber15 Qstar) (P := 1 / 20) (by norm_num)).mp
      (by rw [← ber15_def]; exact (mem_rdpfFeasibleSet_iff.mp hQstar_feas).2.2)
    rw [hmarg_rd] at hdiv
    norm_num at hdiv
  have h15_rd : rateDistortion ber15 (hammingDistortion Bool) (3 / 20) = 0 := by
    rw [ber15_def, rateDistortion_bernoulliPMF_hamming (by norm_num) (by norm_num) (by norm_num),
      ite_eq_left le_rfl, sub_self]
  have h15_pos :
      0 < rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fTV) (3 / 20) (1 / 20) := by
    refine lt_of_le_of_ne (rdpfReal_nonneg ..) ?_
    intro h0
    have hle := (ber15_rdpfReal_fTV_eq_zero_iff (by norm_num) (by norm_num)).mp h0.symm
    norm_num at hle
  have h15_eq : rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fTV) (3 / 20) (1 / 20) =
      berTVCaseIIIRate (3 / 20) (3 / 20) (1 / 20) := by
    rw [ber15_rdpfReal_fTV_eq (by norm_num) (by norm_num)]
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  have h17_rd : rateDistortion ber15 (hammingDistortion Bool) (17 / 100) = 0 := by
    rw [ber15_def, rateDistortion_bernoulliPMF_hamming (by norm_num) (by norm_num) (by norm_num),
      ite_eq_right (by norm_num)]
  have h17_pos :
      0 < rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fTV) (17 / 100) (1 / 20) := by
    refine lt_of_le_of_ne (rdpfReal_nonneg ..) ?_
    intro h0
    have hle := (ber15_rdpfReal_fTV_eq_zero_iff (by norm_num) (by norm_num)).mp h0.symm
    norm_num at hle
  have h17_eq : rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fTV) (17 / 100) (1 / 20) =
      berTVCaseIIIRate (3 / 20) (17 / 100) (1 / 20) := by
    rw [ber15_rdpfReal_fTV_eq (by norm_num) (by norm_num)]
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  exact ⟨h10_pos, h10_strict, h10_eq, h15_rd, h15_pos, h15_eq, h17_rd, h17_pos, h17_eq⟩

private lemma hellinger_le_klFun {t : ℝ} (ht : 0 ≤ t) : (Real.sqrt t - 1) ^ 2 ≤ klFun t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [klFun_zero]
  · have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hsqrt_pos)
    have hlog_sq : Real.log ((Real.sqrt t)⁻¹) = -(1 / 2 : ℝ) * Real.log t := by
      rw [Real.log_inv, Real.log_sqrt ht]
      ring
    rw [hlog_sq] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg two_pos.le ht)
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht
    have hcancel : 2 * t * ((Real.sqrt t)⁻¹ - 1) = 2 * Real.sqrt t - 2 * t := by
      field_simp [hsqrt_pos.ne']
      linarith [hsq]
    rw [hcancel] at hmul
    rw [klFun_apply]
    nlinarith [hsq]

/-- **Case III strict separation under the smooth Jensen–Shannon divergence `pmfFDiv fJS`** on
`ber15`: exhibits both a sub-threshold `(1 / 10, 1 / 500)` witness with
`0 < rateDistortion < rdpfReal` and a boundary `(3 / 20, 1 / 20)` witness with
`rateDistortion = 0 < rdpfReal`. -/
theorem exists_ber15_caseIII_strict_fJS :
    0 < rateDistortion ber15 (hammingDistortion Bool) (1 / 10) ∧
      rateDistortion ber15 (hammingDistortion Bool) (1 / 10) <
        rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fJS) (1 / 10) (1 / 500) ∧
      rateDistortion ber15 (hammingDistortion Bool) (3 / 20) = 0 ∧
      0 < rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fJS) (3 / 20) (1 / 20) := by
  have h10_rd_val : rateDistortion ber15 (hammingDistortion Bool) (1 / 10) =
      Real.binEntropy (3 / 20) - Real.binEntropy (1 / 10) := by
    rw [ber15_def, rateDistortion_bernoulliPMF_hamming (by norm_num) (by norm_num) (by norm_num),
      ite_eq_left (by norm_num)]
  have h10_rd_pos : 0 < rateDistortion ber15 (hammingDistortion Bool) (1 / 10) := by
    rw [h10_rd_val]
    have hlt := Real.binEntropy_strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num : (1 / 10 : ℝ) < 3 / 20)
    linarith
  have h10_strict : rateDistortion ber15 (hammingDistortion Bool) (1 / 10) <
      rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fJS) (1 / 10) (1 / 500) := by
    have hfeas : (rdpfFeasibleSet ber15 (hammingDistortion Bool) (pmfFDiv fJS)
        (1 / 10) (1 / 500)).Nonempty :=
      ⟨PMF.pure, pure_mem_rdpfFeasibleSet_of_diag_zero (fun _ ↦ hammingDistortion_self Bool _)
        (pmfFDiv_self fJS_one ber15) (by norm_num) (by norm_num)⟩
    refine lt_of_le_of_ne (rateDistortion_le_rdpfReal hfeas) ?_
    intro heq
    obtain ⟨Qstar, hQstar_feas, _, hQstar_mi⟩ :=
      exists_achiever_rdpf_pmfFDiv convexOn_fJS fJS_one hfeas
    have hmarg_rd : (channelOutputPMF ber15 Qstar true).toReal = 1 / 16 := by
      have h := bernoulliPMF_rd_marginal_eq_of_le (p := 3 / 20) (D := 1 / 10) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (by rw [← ber15_def]; exact (mem_rdpfFeasibleSet_iff.mp hQstar_feas).1)
        (by rw [← ber15_def, hQstar_mi, ← heq, h10_rd_val])
      rw [← ber15_def] at h; linarith
    have hmarg_eq : channelOutputPMF ber15 Qstar = bernoulliPMF (1 / 16) :=
      (bernoulliPMF_eq_iff _ (by norm_num) (by norm_num)).mpr hmarg_rd
    have hdiv := (mem_rdpfFeasibleSet_iff.mp hQstar_feas).2.2
    rw [hmarg_eq] at hdiv
    have hdiv_real : pmfFDivReal fJS ber15 (bernoulliPMF (1 / 16)) ≤ 1 / 500 := by
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiv
      rwa [ENNReal.toReal_ofReal (by norm_num), ← pmfFDivReal_def] at htr
    have hq_ne : ∀ b : Bool, bernoulliPMF (1 / 16) b ≠ 0 :=
      bernoulliPMF_ne_zero (by norm_num) (by norm_num)
    have hsum := (pmfFDivReal_eq_sum_of_forall_ne_zero convexOn_fJS fJS_one ber15_ne_zero hq_ne).2
    rw [Fintype.sum_bool, ber15_toReal_true, ber15_toReal_false,
      bernoulliPMF_toReal_true (by norm_num) (by norm_num),
      bernoulliPMF_toReal_false (by norm_num) (by norm_num)] at hsum
    have hf_false_nn : 0 ≤ fJS ((17 / 20 : ℝ) / (15 / 16)) := fJS_nonneg (by norm_num)
    have harg_true : (3 / 20 : ℝ) / (1 / 16) = 12 / 5 := by norm_num
    have hf_true_lb : 17 / 250 < fJS (12 / 5) := by
      have hkl1 : 0 ≤ klFun (2 * (12 / 5 : ℝ) / (12 / 5 + 1)) := klFun_nonneg (by norm_num)
      have hkl2 : (1 - Real.sqrt (10 / 17 : ℝ)) ^ 2 ≤ klFun (2 / (12 / 5 + 1 : ℝ)) := by
        have h := hellinger_le_klFun (t := 10 / 17) (by norm_num)
        rw [show (2 : ℝ) / (12 / 5 + 1) = 10 / 17 by norm_num]
        linarith [show (Real.sqrt (10 / 17) - 1) ^ 2 = (1 - Real.sqrt (10 / 17)) ^ 2 by ring]
      have hsqrt_lt : Real.sqrt (10 / 17 : ℝ) < 4 / 5 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hsq_gt : (1 / 25 : ℝ) < (1 - Real.sqrt (10 / 17 : ℝ)) ^ 2 := by nlinarith
      have hjs_eq : fJS (12 / 5) =
          ((12 / 5 + 1 : ℝ) / 2) * klFun (2 * (12 / 5 : ℝ) / (12 / 5 + 1)) +
            ((12 / 5 + 1 : ℝ) / 2) * klFun (2 / (12 / 5 + 1 : ℝ)) := by
        rw [fJS_def, klFun_apply, klFun_apply]; norm_num; ring
      nlinarith
    rw [hsum, harg_true] at hdiv_real
    linarith
  have h15_rd : rateDistortion ber15 (hammingDistortion Bool) (3 / 20) = 0 := by
    rw [ber15_def, rateDistortion_bernoulliPMF_hamming (by norm_num) (by norm_num) (by norm_num),
      ite_eq_left le_rfl, sub_self]
  have h15_pos :
      0 < rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fJS) (3 / 20) (1 / 20) := by
    have hfeas :
        (rdpfFeasibleSet ber15 (hammingDistortion Bool) (pmfFDiv fJS) (3 / 20) (1 / 20)).Nonempty :=
      ⟨PMF.pure, pure_mem_rdpfFeasibleSet_of_diag_zero (fun _ ↦ hammingDistortion_self Bool _)
        (pmfFDiv_self fJS_one ber15) (by norm_num) (by norm_num)⟩
    refine lt_of_le_of_ne (rdpfReal_nonneg ..) ?_
    intro h0
    obtain ⟨q, hdist, _, hdiv⟩ :=
      (rdpfReal_pmfFDiv_eq_zero_iff convexOn_fJS fJS_one hfeas).mp h0.symm
    rw [ber15_def,
      expectedDistortion_bernoulliPMF_const_hamming (by norm_num) (by norm_num)] at hdist
    have hqt0 : (q true).toReal = 0 :=
      le_antisymm (by linarith) ENNReal.toReal_nonneg
    have hq_pure : q = PMF.pure false := by
      ext b
      refine (ENNReal.toReal_eq_toReal_iff' (q.apply_ne_top b)
        ((PMF.pure false).apply_ne_top b)).mp ?_
      have hsum := q.sum_toReal_eq_one
      rw [Fintype.sum_bool] at hsum
      cases b <;> simp [PMF.pure_apply, hqt0]; linarith
    subst hq_pure
    have hdiv_ge : ENNReal.ofReal (3 / 40) ≤ pmfFDiv fJS ber15 (PMF.pure false) := by
      let m := ber15.mix (show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by ext; norm_num) (PMF.pure false)
      have hm_true : m true = ENNReal.ofReal (3 / 40) := by
        rw [PMF.mix_apply, ber15_apply_true]
        simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero]
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      have hm_ne : ∀ b : Bool, m b ≠ 0 := fun b ↦ by
        cases b
        · rw [PMF.mix_apply, ber15_apply_false]; simp [PMF.pure_apply]
        · rw [hm_true]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      have hac : (PMF.pure false).toMeasure ≪ m.toMeasure :=
        TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun b ↦ by
          rw [m.toMeasure_apply_singleton b (measurableSet_singleton b)]; exact hm_ne b
      have hkl_val : m true ≤ klDiv (PMF.pure false).toMeasure m.toMeasure := by
        rw [klDiv_eq_lintegral_klFun_of_ac hac, lintegral_fintype, Fintype.sum_bool]
        refine le_add_of_le_of_nonneg ?_ bot_le
        have hm_sing : m.toMeasure {true} = m true :=
          m.toMeasure_apply_singleton true (measurableSet_singleton true)
        rw [Measure.rnDeriv_eq_measure_singleton_div (hm_sing ▸ hm_ne true) (measure_ne_top _ _),
          (PMF.pure false).toMeasure_apply_singleton true (measurableSet_singleton true),
          PMF.pure_apply]
        simp [klFun_zero, hm_sing]
      rw [pmfFDiv_fJS]
      exact (hm_true.symm.trans_le hkl_val).trans (le_add_self)
    have hlt := hdiv_ge.trans hdiv
    have hlt' : (3 / 40 : ℝ) ≤ 1 / 20 :=
      (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hlt
    norm_num at hlt'
  exact ⟨h10_rd_pos, h10_strict, h15_rd, h15_pos⟩

end NonVacuityAndWitnesses

end Papers.arxiv_2408_15015
end
