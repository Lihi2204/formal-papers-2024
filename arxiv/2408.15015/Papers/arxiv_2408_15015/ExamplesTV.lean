module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v1,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RateDistortion.Duality
public import Papers.arxiv_2408_15015.Examples

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Binary Rate-Distortion Function and Blau–Michaeli Total-Variation Closed Form

Formalization of the binary Hamming rate-distortion function, uniqueness of its optimal output
marginal for `0 ≤ D < p`, and the closed-form Blau–Michaeli total-variation
rate-distortion-perception function (Eq. (6), `\label{fig:RAM_TV}`) across Cases I, II, and III
from Section VI (`\label{example: RAM}`) of `main.tex`.

## Main declarations
* `rateDistortion_bernoulliPMF_hamming`: exact binary Hamming rate-distortion function
  `H(p) - H(D)`.
* `bernoulliPMF_rd_marginal_eq_of_le`: uniqueness of the optimal output marginal for
  `0 ≤ D < p`.
* `berTVCaseIIIRate`: closed-form Case III total-variation rate expression.
* `ber_rdpfReal_fTV_eq`, `ber15_rdpfReal_fTV_eq`: closed-form Blau–Michaeli TV RDPF formulas.

## Source correspondence (`main.tex`)
* `\label{example: RAM}` (`lines 726–803`) and `\label{fig:RAM_TV}`:
  closed-form Blau–Michaeli TV formula `ber_rdpfReal_fTV_eq` for $\mathrm{Ber}(p)$
  (`0 < p ≤ 1 / 2`) and specialization `ber15_rdpfReal_fTV_eq` for `ber15`.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Binary Rate-Distortion Function and Blau–Michaeli TV Closed Form -/

section BlauMichaeliTV

private lemma bool_cond_joint_sub_output_entropy (p : PMF Bool)
    (W : DiscreteChannel Bool Bool) :
    let q := channelOutputPMF p W
    let α : Bool → ℝ := fun y ↦ ((p (!y)).toReal * (W (!y) y).toReal) / (q y).toReal
    pmfShannonEntropyReal (channelJointPMF p W) - pmfShannonEntropyReal q =
      ∑ y : Bool, (q y).toReal * Real.binEntropy (α y) := by
  intro q α
  have hjoint : pmfShannonEntropyReal (channelJointPMF p W) =
      ∑ y : Bool, (Real.negMulLog ((p y).toReal * (W y y).toReal) +
        Real.negMulLog ((p (!y)).toReal * (W (!y) y).toReal)) := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp_rw [channelJointPMF_apply, ENNReal.toReal_mul]; cases y <;> simp [add_comm]
  have hterm (y : Bool) : Real.negMulLog ((p y).toReal * (W y y).toReal) +
      Real.negMulLog ((p (!y)).toReal * (W (!y) y).toReal) =
      Real.negMulLog (q y).toReal + (q y).toReal * Real.binEntropy (α y) := by
    have hqy : (q y).toReal =
        (p y).toReal * (W y y).toReal + (p (!y)).toReal * (W (!y) y).toReal := by
      rw [toReal_channelOutputPMF_apply]; cases y <;> simp [add_comm]
    have h1 : 0 ≤ (p y).toReal * (W y y).toReal := by positivity
    have h2 : 0 ≤ (p (!y)).toReal * (W (!y) y).toReal := by positivity
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := q y)) with hq0 | hq_pos
    · have ha0 : (p y).toReal * (W y y).toReal = 0 := by linarith
      have hb0 : (p (!y)).toReal * (W (!y) y).toReal = 0 := by linarith
      simp [← hq0, ha0, hb0]
    · have ha_eq : (p (!y)).toReal * (W (!y) y).toReal = (q y).toReal * α y :=
        (mul_div_cancel₀ _ hq_pos.ne').symm
      rw [show (p y).toReal * (W y y).toReal = (q y).toReal * (1 - α y) by linarith, ha_eq,
        Real.negMulLog_mul, Real.negMulLog_mul,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      ring
  rw [hjoint, pmfShannonEntropyReal_def]; simp_rw [hterm, Finset.sum_add_distrib]; ring

private lemma bool_channelMutualInfoNat_eq_binEntropy_sub (p : PMF Bool)
    (W : DiscreteChannel Bool Bool) :
    let q := channelOutputPMF p W
    let α : Bool → ℝ := fun y ↦ ((p (!y)).toReal * (W (!y) y).toReal) / (q y).toReal
    channelMutualInfoNat p W =
      pmfShannonEntropyReal p - ∑ y : Bool, (q y).toReal * Real.binEntropy (α y) := by
  intro q α
  have h1 : channelMutualInfoNat p W = pmfShannonEntropyReal p + pmfShannonEntropyReal q -
      pmfShannonEntropyReal (channelJointPMF p W) := by
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, pmfShannonEntropyReal_channelJointPMF]
    change pmfShannonEntropyReal q - _ = _; ring
  rw [h1, ← bool_cond_joint_sub_output_entropy p W]; ring

private lemma bernoulliPMF_channel_alpha_mem_Icc (p : PMF Bool)
    (W : DiscreteChannel Bool Bool) (y : Bool) :
    ((p (!y)).toReal * (W (!y) y).toReal) / (channelOutputPMF p W y).toReal ∈
      Set.Icc (0 : ℝ) 1 := by
  have hqy : (channelOutputPMF p W y).toReal =
      (p y).toReal * (W y y).toReal + (p (!y)).toReal * (W (!y) y).toReal := by
    rw [toReal_channelOutputPMF_apply]; cases y <;> simp [add_comm]
  have h1 : 0 ≤ (p (!y)).toReal * (W (!y) y).toReal := by positivity
  have h2 : 0 ≤ (p y).toReal * (W y y).toReal := by positivity
  exact ⟨div_nonneg h1 ENNReal.toReal_nonneg,
    div_le_one_of_le₀ (by linarith [hqy]) ENNReal.toReal_nonneg⟩

private lemma bernoulliPMF_channel_sum_alpha_eq_dist (p : PMF Bool)
    (W : DiscreteChannel Bool Bool) :
    let q := channelOutputPMF p W
    let α : Bool → ℝ := fun y ↦ ((p (!y)).toReal * (W (!y) y).toReal) / (q y).toReal
    ∑ y : Bool, (q y).toReal * α y = expectedDistortion p W (hammingDistortion Bool) := by
  intro q α
  have hqy (y : Bool) : (q y).toReal =
      (p y).toReal * (W y y).toReal + (p (!y)).toReal * (W (!y) y).toReal := by
    rw [toReal_channelOutputPMF_apply]; cases y <;> simp [add_comm]
  have hmul (y : Bool) : (q y).toReal * α y = (p (!y)).toReal * (W (!y) y).toReal := by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := q y)) with hq0 | hq_pos
    · have h1 : 0 ≤ (p (!y)).toReal * (W (!y) y).toReal := by positivity
      have h2 : 0 ≤ (p y).toReal * (W y y).toReal := by positivity
      simp [← hq0, show (p (!y)).toReal * (W (!y) y).toReal = 0 by linarith [hqy y]]
    · exact mul_div_cancel₀ _ hq_pos.ne'
  simp_rw [hmul, expectedDistortion_def, Fintype.sum_bool]
  simp only [hammingDistortion_def, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
    mul_zero, mul_one, zero_add, add_zero, Bool.not_true, Bool.not_false]
  ring

private lemma pmfShannonEntropyReal_bernoulliPMF {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    pmfShannonEntropyReal (bernoulliPMF p) = Real.binEntropy p := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_bool, bernoulliPMF_toReal_true hp0 hp1,
    bernoulliPMF_toReal_false hp0 hp1, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- Explicit two-row construction of a `DiscreteChannel Bool Bool` from joint mass
`r = P(X=1, Y=1)` and marginal `q = P(Y=1)`. -/
private def berJointChannel {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (q r : ℝ)
    (hr0 : 0 ≤ r) (hrp : r ≤ p) (hqr0 : 0 ≤ q - r) (hqr1 : q - r ≤ 1 - p) :
    DiscreteChannel Bool Bool :=
  fun x ↦ if x then
    PMF.ofFintype (fun y : Bool ↦ ENNReal.ofReal (if y then r / p else (p - r) / p)) (by
      rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (div_nonneg hr0 hp0.le) (div_nonneg (sub_nonneg.mpr hrp) hp0.le),
        ← add_div, add_sub_cancel, div_self hp0.ne', ENNReal.ofReal_one])
  else
    PMF.ofFintype
      (fun y : Bool ↦ ENNReal.ofReal
        (if y then (q - r) / (1 - p) else (1 - p - (q - r)) / (1 - p)))
      (by
        have h1mp : 0 < 1 - p := sub_pos.mpr hp1
        rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add (div_nonneg hqr0 h1mp.le)
            (div_nonneg (sub_nonneg.mpr hqr1) h1mp.le), ← add_div, add_sub_cancel,
          div_self h1mp.ne', ENNReal.ofReal_one])

private lemma berJointChannel_spec {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {q r : ℝ}
    (hr0 : 0 ≤ r) (hrp : r ≤ p) (hqr0 : 0 ≤ q - r) (hqr1 : q - r ≤ 1 - p) :
    let Q := berJointChannel hp0 hp1 q r hr0 hrp hqr0 hqr1
    let p_X := bernoulliPMF p
    (Q true true).toReal = r / p ∧ (Q true false).toReal = (p - r) / p ∧
      (Q false true).toReal = (q - r) / (1 - p) ∧
      (Q false false).toReal = (1 - p - (q - r)) / (1 - p) ∧
      (channelOutputPMF p_X Q true).toReal = q ∧
      expectedDistortion p_X Q (hammingDistortion Bool) = p + q - 2 * r ∧
      channelMutualInfoNat p_X Q = Real.binEntropy p + Real.binEntropy q -
        (Real.negMulLog r + Real.negMulLog (p - r) + Real.negMulLog (q - r) +
          Real.negMulLog (1 - p - q + r)) := by
  intro Q p_X
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have hQtt : (Q true true).toReal = r / p := by
    simp only [Q, berJointChannel, ↓reduceIte, PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal (div_nonneg hr0 hp0.le)
  have hQtf : (Q true false).toReal = (p - r) / p := by
    simp only [Q, berJointChannel, ↓reduceIte, Bool.false_eq_true, PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hrp) hp0.le)
  have hQft : (Q false true).toReal = (q - r) / (1 - p) := by
    simp only [Q, berJointChannel, Bool.false_eq_true, ↓reduceIte, PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal (div_nonneg hqr0 h1mp.le)
  have hQff : (Q false false).toReal = (1 - p - (q - r)) / (1 - p) := by
    simp only [Q, berJointChannel, Bool.false_eq_true, ↓reduceIte, PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hqr1) h1mp.le)
  have hmarg : (channelOutputPMF p_X Q true).toReal = q := by
    rw [toReal_channelOutputPMF_apply, Fintype.sum_bool,
      bernoulliPMF_toReal_true hp0.le hp1.le, bernoulliPMF_toReal_false hp0.le hp1.le,
      hQtt, hQft]
    field_simp [hp0.ne', h1mp.ne']; ring
  have hdist : expectedDistortion p_X Q (hammingDistortion Bool) = p + q - 2 * r := by
    rw [expectedDistortion_bernoulliPMF_hamming hp0.le hp1.le, hmarg, hQtt]
    field_simp [hp0.ne']
  have hmi : channelMutualInfoNat p_X Q = Real.binEntropy p + Real.binEntropy q -
      (Real.negMulLog r + Real.negMulLog (p - r) + Real.negMulLog (q - r) +
        Real.negMulLog (1 - p - q + r)) := by
    have hq_ent : pmfShannonEntropyReal (channelOutputPMF p_X Q) = Real.binEntropy q := by
      have hq_sum := (channelOutputPMF p_X Q).sum_toReal_eq_one
      rw [Fintype.sum_bool, hmarg] at hq_sum
      rw [pmfShannonEntropyReal_def, Fintype.sum_bool, hmarg,
        show (channelOutputPMF p_X Q false).toReal = 1 - q by linarith,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have hjoint_ent : pmfShannonEntropyReal (channelJointPMF p_X Q) =
        Real.negMulLog r + Real.negMulLog (p - r) + Real.negMulLog (q - r) +
          Real.negMulLog (1 - p - q + r) := by
      rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [Fintype.sum_bool, channelJointPMF_apply, ENNReal.toReal_mul, hQtt, hQtf, hQft,
        hQff]
      rw [bernoulliPMF_toReal_true hp0.le hp1.le, bernoulliPMF_toReal_false hp0.le hp1.le,
        mul_div_cancel₀ _ hp0.ne', mul_div_cancel₀ _ hp0.ne',
        mul_div_cancel₀ _ h1mp.ne', mul_div_cancel₀ _ h1mp.ne',
        show 1 - p - (q - r) = 1 - p - q + r by ring]
      ring
    have hjp := pmfShannonEntropyReal_channelJointPMF p_X Q
    have hp_ent := pmfShannonEntropyReal_bernoulliPMF hp0.le hp1.le
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal]
    change pmfShannonEntropyReal (channelOutputPMF p_X Q) -
      ∑ x : Bool, (p_X x).toReal * pmfShannonEntropyReal (Q x) = _
    linarith
  exact ⟨hQtt, hQtf, hQft, hQff, hmarg, hdist, hmi⟩

/-- Backward `BSC(D)` channel achieving
`rateDistortion (bernoulliPMF p) (hammingDistortion Bool) D` for `0 < p ≤ 1 / 2` and
`0 ≤ D < p`. -/
private def berBackwardBSCChannel {p D : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hD0 : 0 ≤ D) (hDp : D < p) : DiscreteChannel Bool Bool :=
  let q := (p - D) / (1 - 2 * D)
  have h1m2D : 0 < 1 - 2 * D := by linarith
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hDp.le) h1m2D.le
  have hqp : q ≤ p := (div_le_iff₀ h1m2D).mpr (by nlinarith)
  berJointChannel hp0 (hp1.trans_lt (by norm_num)) q (q * (1 - D)) (mul_nonneg hq0 (by linarith))
    (by
      rw [← mul_le_mul_iff_left₀ h1m2D]
      have hmul : q * (1 - D) * (1 - 2 * D) = (p - D) * (1 - D) := by
        dsimp [q]; rw [mul_right_comm, div_mul_cancel₀ _ h1m2D.ne']
      nlinarith)
    (by rw [show q - q * (1 - D) = q * D by ring]; exact mul_nonneg hq0 hD0)
    (by rw [show q - q * (1 - D) = q * D by ring]; nlinarith [hqp, hp1, hD0])

private lemma berBackwardBSCChannel_spec {p D : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hD0 : 0 ≤ D) (hDp : D < p) :
    let Q := berBackwardBSCChannel hp0 hp1 hD0 hDp
    let p_X := bernoulliPMF p
    (channelOutputPMF p_X Q true).toReal = (p - D) / (1 - 2 * D) ∧
      expectedDistortion p_X Q (hammingDistortion Bool) = D ∧
      channelMutualInfoNat p_X Q = Real.binEntropy p - Real.binEntropy D := by
  intro Q p_X
  have h1m2D : 0 < 1 - 2 * D := by linarith
  set q := (p - D) / (1 - 2 * D)
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hDp.le) h1m2D.le
  have hqp : q ≤ p := (div_le_iff₀ h1m2D).mpr (by nlinarith)
  have hspec := berJointChannel_spec hp0 (hp1.trans_lt (by norm_num)) (q := q) (r := q * (1 - D))
    (mul_nonneg hq0 (by linarith))
    (by
      rw [← mul_le_mul_iff_left₀ h1m2D]
      have hmul : q * (1 - D) * (1 - 2 * D) = (p - D) * (1 - D) := by
        dsimp [q]; rw [mul_right_comm, div_mul_cancel₀ _ h1m2D.ne']
      nlinarith)
    (by rw [show q - q * (1 - D) = q * D by ring]; exact mul_nonneg hq0 hD0)
    (by rw [show q - q * (1 - D) = q * D by ring]; nlinarith [hqp, hp1, hD0])
  obtain ⟨_, _, _, _, hmarg, hdist, hmi⟩ := hspec
  have hdist' : expectedDistortion p_X Q (hammingDistortion Bool) = p + q - 2 * (q * (1 - D)) :=
    hdist
  have hmi' : channelMutualInfoNat p_X Q = Real.binEntropy p + Real.binEntropy q -
      (Real.negMulLog (q * (1 - D)) + Real.negMulLog (p - q * (1 - D)) +
        Real.negMulLog (q - q * (1 - D)) + Real.negMulLog (1 - p - q + q * (1 - D))) := hmi
  have hq_id : q * (1 - 2 * D) = p - D := div_mul_cancel₀ _ h1m2D.ne'
  have hp_sub : p - q * (1 - D) = (1 - q) * D := by linarith
  have h1mp_sub : 1 - p - q + q * (1 - D) = (1 - q) * (1 - D) := by linarith
  have hq_sub : q - q * (1 - D) = q * D := by ring
  refine ⟨hmarg, ?_, ?_⟩
  · rw [hdist']; linarith
  · rw [hmi', hp_sub, h1mp_sub, hq_sub, Real.negMulLog_mul, Real.negMulLog_mul,
      Real.negMulLog_mul, Real.negMulLog_mul]
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub q,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub D]
    ring

/-- **Exact rate-distortion function for `Ber(p)` (`0 < p ≤ 1 / 2`) under Hamming distortion**
(in nats): `R(D) = H(p) - H(D)` for `0 ≤ D ≤ p`, and `0` for `p ≤ D`. -/
theorem rateDistortion_bernoulliPMF_hamming {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    {D : ℝ} (hD0 : 0 ≤ D) :
    rateDistortion (bernoulliPMF p) (hammingDistortion Bool) D =
      if D ≤ p then Real.binEntropy p - Real.binEntropy D else 0 := by
  let p_X := bernoulliPMF p
  split_ifs with hDp
  · rcases eq_or_lt_of_le hDp with hDp_eq | hD_lt
    · rw [hDp_eq, sub_self]
      let Qconst : DiscreteChannel Bool Bool := fun _ ↦ PMF.pure false
      have hfeas : Qconst ∈ rdFeasibleChannels p_X (hammingDistortion Bool) p := by
        rw [mem_rdFeasibleChannels_iff, expectedDistortion_def, Fintype.sum_bool]
        simp [Qconst, PMF.pure_apply, p_X, hammingDistortion_def,
          bernoulliPMF_toReal_true hp0.le (hp1.trans (by norm_num))]
      have hmi0 : channelMutualInfoNat p_X Qconst = 0 := by
        rw [channelMutualInfoNat_def]
        refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
        rw [show channelOutputPMF p_X Qconst = PMF.pure false by
          rw [channelOutputPMF_def]; exact PMF.bind_const p_X _]
        cases y <;> simp [Qconst, PMF.pure_apply]
      exact le_antisymm ((rateDistortion_le_of_mem_rdFeasibleChannels hfeas).trans_eq hmi0)
        (rateDistortion_nonneg ⟨Qconst, hfeas⟩)
    · have hQ_feas : berBackwardBSCChannel hp0 hp1 hD0 hD_lt ∈
          rdFeasibleChannels p_X (hammingDistortion Bool) D :=
        (mem_rdFeasibleChannels_iff ..).mpr (berBackwardBSCChannel_spec hp0 hp1 hD0 hD_lt).2.1.le
      refine le_antisymm ?_ ?_
      · calc rateDistortion p_X (hammingDistortion Bool) D
            ≤ channelMutualInfoNat p_X (berBackwardBSCChannel hp0 hp1 hD0 hD_lt) :=
              rateDistortion_le_of_mem_rdFeasibleChannels hQ_feas
          _ = Real.binEntropy p - Real.binEntropy D :=
              (berBackwardBSCChannel_spec hp0 hp1 hD0 hD_lt).2.2
      · rw [rateDistortion_def]
        refine le_csInf ⟨_, _, hQ_feas, rfl⟩ ?_
        rintro _ ⟨W, hW, rfl⟩
        let q := channelOutputPMF p_X W
        let α : Bool → ℝ := fun y ↦ ((p_X (!y)).toReal * (W (!y) y).toReal) / (q y).toReal
        have hconc : (∑ y : Bool, (q y).toReal * Real.binEntropy (α y)) ≤
            Real.binEntropy (∑ y : Bool, (q y).toReal * α y) := by
          have hsum_q := q.sum_toReal_eq_one; rw [Fintype.sum_bool] at hsum_q
          have hconc' := Real.strictConcave_binEntropy.concaveOn.2
            (bernoulliPMF_channel_alpha_mem_Icc p_X W true)
            (bernoulliPMF_channel_alpha_mem_Icc p_X W false)
            ENNReal.toReal_nonneg ENNReal.toReal_nonneg hsum_q
          simp_rw [Fintype.sum_bool]; simp only [smul_eq_mul] at hconc'; exact hconc'
        have hdist_le : ∑ y : Bool, (q y).toReal * α y ≤ D :=
          (bernoulliPMF_channel_sum_alpha_eq_dist p_X W).trans_le hW
        have hdist_nn : 0 ≤ ∑ y : Bool, (q y).toReal * α y :=
          Finset.sum_nonneg fun y _ ↦
            mul_nonneg ENNReal.toReal_nonneg (bernoulliPMF_channel_alpha_mem_Icc p_X W y).1
        have hmono : Real.binEntropy (∑ y : Bool, (q y).toReal * α y) ≤ Real.binEntropy D :=
          Real.binEntropy_strictMonoOn.monotoneOn
            ⟨hdist_nn, by linarith⟩ ⟨hD0, by linarith⟩ hdist_le
        have hmi_eq := bool_channelMutualInfoNat_eq_binEntropy_sub p_X W
        have hp_ent := pmfShannonEntropyReal_bernoulliPMF hp0.le (hp1.trans (by norm_num))
        change channelMutualInfoNat p_X W = pmfShannonEntropyReal p_X -
          ∑ y : Bool, (q y).toReal * Real.binEntropy (α y) at hmi_eq
        rw [hmi_eq, hp_ent]; linarith
  · push Not at hDp
    let Qconst : DiscreteChannel Bool Bool := fun _ ↦ PMF.pure false
    have hfeas : Qconst ∈ rdFeasibleChannels p_X (hammingDistortion Bool) D := by
      rw [mem_rdFeasibleChannels_iff, expectedDistortion_def, Fintype.sum_bool]
      simp only [Fintype.sum_bool, Qconst, PMF.pure_apply, Bool.true_eq_false,
        Bool.false_eq_true, ↓reduceIte, hammingDistortion_def, ENNReal.toReal_zero,
        ENNReal.toReal_one, mul_zero, mul_one, zero_add, add_zero, p_X,
        bernoulliPMF_toReal_true hp0.le (hp1.trans (by norm_num))]
      exact hDp.le
    have hmi0 : channelMutualInfoNat p_X Qconst = 0 := by
      rw [channelMutualInfoNat_def]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      rw [show channelOutputPMF p_X Qconst = PMF.pure false by
        rw [channelOutputPMF_def]; exact PMF.bind_const p_X _]
      cases y <;> simp [Qconst, PMF.pure_apply]
    exact le_antisymm ((rateDistortion_le_of_mem_rdFeasibleChannels hfeas).trans_eq hmi0)
      (rateDistortion_nonneg ⟨Qconst, hfeas⟩)

/-- Uniqueness of the rate-distortion optimal output marginal for `Ber(p)` (`0 < p ≤ 1 / 2`)
when `0 ≤ D < p`: any channel `W` achieving `I(p_X, W) ≤ Real.binEntropy p - Real.binEntropy D`
with distortion `≤ D` necessarily induces output marginal `q(true) = (p - D) / (1 - 2 * D)`. -/
theorem bernoulliPMF_rd_marginal_eq_of_le {p D : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hD0 : 0 ≤ D) (hDp : D < p) {W : DiscreteChannel Bool Bool}
    (hdist : expectedDistortion (bernoulliPMF p) W (hammingDistortion Bool) ≤ D)
    (hmi : channelMutualInfoNat (bernoulliPMF p) W ≤ Real.binEntropy p - Real.binEntropy D) :
    (channelOutputPMF (bernoulliPMF p) W true).toReal = (p - D) / (1 - 2 * D) := by
  let p_X := bernoulliPMF p
  let q := channelOutputPMF p_X W
  let α : Bool → ℝ := fun y ↦ ((p_X (!y)).toReal * (W (!y) y).toReal) / (q y).toReal
  have hsum_q := q.sum_toReal_eq_one
  rw [Fintype.sum_bool] at hsum_q
  have hαT := bernoulliPMF_channel_alpha_mem_Icc p_X W true
  have hαF := bernoulliPMF_channel_alpha_mem_Icc p_X W false
  have hconc : (∑ y : Bool, (q y).toReal * Real.binEntropy (α y)) ≤
      Real.binEntropy (∑ y : Bool, (q y).toReal * α y) := by
    have hconc' := Real.strictConcave_binEntropy.concaveOn.2
      hαT hαF ENNReal.toReal_nonneg ENNReal.toReal_nonneg hsum_q
    simp_rw [Fintype.sum_bool]; simp only [smul_eq_mul] at hconc'; exact hconc'
  have hδ_eq : ∑ y : Bool, (q y).toReal * α y =
      expectedDistortion p_X W (hammingDistortion Bool) :=
    bernoulliPMF_channel_sum_alpha_eq_dist p_X W
  have hδ_le : ∑ y : Bool, (q y).toReal * α y ≤ D := hδ_eq ▸ hdist
  have hδ_nn : 0 ≤ ∑ y : Bool, (q y).toReal * α y :=
    hδ_eq ▸ expectedDistortion_nonneg p_X W (hammingDistortion_nonneg Bool)
  have hmono : Real.binEntropy (∑ y : Bool, (q y).toReal * α y) ≤ Real.binEntropy D :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hδ_nn, by linarith⟩ ⟨hD0, by linarith⟩ hδ_le
  have hmi_eq := bool_channelMutualInfoNat_eq_binEntropy_sub p_X W
  have hp_ent := pmfShannonEntropyReal_bernoulliPMF hp0.le (hp1.trans (by norm_num))
  change channelMutualInfoNat p_X W = pmfShannonEntropyReal p_X -
    ∑ y : Bool, (q y).toReal * Real.binEntropy (α y) at hmi_eq
  rw [hmi_eq, hp_ent] at hmi
  have hconc_eq : (∑ y : Bool, (q y).toReal * Real.binEntropy (α y)) =
      Real.binEntropy (∑ y : Bool, (q y).toReal * α y) := by linarith
  have hmono_eq : Real.binEntropy (∑ y : Bool, (q y).toReal * α y) = Real.binEntropy D := by
    linarith
  have hδ_eq_D : ∑ y : Bool, (q y).toReal * α y = D :=
    Real.binEntropy_strictMonoOn.injOn ⟨hδ_nn, by linarith⟩ ⟨hD0, by linarith⟩ hmono_eq
  have hqt_pos : 0 < (q true).toReal := by
    by_contra hle
    have hqt0 : (q true).toReal = 0 := le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
    have hq_dist_ge : p ≤ expectedDistortion p_X W (hammingDistortion Bool) := by
      have hmarg_t : p * (W true true).toReal + (1 - p) * (W false true).toReal = 0 := by
        rw [← hqt0, toReal_channelOutputPMF_apply, Fintype.sum_bool,
          bernoulliPMF_toReal_true hp0.le (hp1.trans (by norm_num)),
          bernoulliPMF_toReal_false hp0.le (hp1.trans (by norm_num))]
      have hWtt0 : (W true true).toReal = 0 := by
        have h1 : 0 ≤ p * (W true true).toReal := mul_nonneg hp0.le ENNReal.toReal_nonneg
        have h2 : 0 ≤ (1 - p) * (W false true).toReal :=
          mul_nonneg (sub_nonneg.mpr (hp1.trans (by norm_num))) ENNReal.toReal_nonneg
        exact (mul_eq_zero.mp (by linarith)).resolve_left hp0.ne'
      rw [expectedDistortion_bernoulliPMF_hamming hp0.le (hp1.trans (by norm_num)), hqt0, hWtt0]
      linarith
    linarith [hδ_eq.symm.trans hδ_eq_D]
  have hqf_pos : 0 < (q false).toReal := by
    by_contra hle
    have hqf0 : (q false).toReal = 0 := le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
    have hqt1 : (q true).toReal = 1 := by linarith
    have hq_dist_ge : 1 - p ≤ expectedDistortion p_X W (hammingDistortion Bool) := by
      have hq_le : p * (W true true).toReal ≤ p := mul_le_of_le_one_right hp0.le
        ((W true).sum_toReal_eq_one ▸ Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_univ true))
      rw [expectedDistortion_bernoulliPMF_hamming hp0.le (hp1.trans (by norm_num)), hqt1]
      linarith
    linarith [hδ_eq.symm.trans hδ_eq_D]
  have hα_eq : α true = α false := by
    by_contra hne
    have hlt := Real.strictConcave_binEntropy.2 hαT hαF hne hqt_pos hqf_pos hsum_q
    simp_rw [Fintype.sum_bool] at hconc_eq; simp only [smul_eq_mul] at hlt
    change (q true).toReal * Real.binEntropy (α true) +
      (q false).toReal * Real.binEntropy (α false) <
      Real.binEntropy ((q true).toReal * α true + (q false).toReal * α false) at hlt
    linarith
  have hα_val : α false = D := by
    rw [Fintype.sum_bool] at hδ_eq_D; nlinarith [hδ_eq_D, hα_eq, hsum_q]
  have hpt1 : (p_X true).toReal * (W true false).toReal = (q false).toReal * D := by
    rw [← hα_val]; dsimp [α]; rw [Bool.not_false, mul_div_cancel₀ _ hqf_pos.ne']
  have hpt2 : (p_X true).toReal * (W true true).toReal = (q true).toReal * (1 - D) := by
    have hq_id : (q true).toReal = (p_X true).toReal * (W true true).toReal +
        (p_X false).toReal * (W false true).toReal := by
      rw [toReal_channelOutputPMF_apply, Fintype.sum_bool]
    have hpft : (p_X false).toReal * (W false true).toReal = (q true).toReal * α true := by
      dsimp [α]; rw [Bool.not_true, mul_div_cancel₀ _ hqt_pos.ne']
    rw [hα_eq, hα_val] at hpft; linarith
  have hsumW := (W true).sum_toReal_eq_one
  rw [Fintype.sum_bool] at hsumW
  have hmul : (p_X true).toReal * (W true true).toReal +
      (p_X true).toReal * (W true false).toReal = p := by
    rw [← mul_add, hsumW, mul_one,
      bernoulliPMF_toReal_true hp0.le (hp1.trans (by norm_num))]
  have hp_eq : p = (q true).toReal * (1 - D) + (1 - (q true).toReal) * D := by
    rw [← (by linarith : (q false).toReal = 1 - (q true).toReal)]; linarith
  have h1m2D : 1 - 2 * D ≠ 0 := by linarith
  change (q true).toReal = (p - D) / (1 - 2 * D)
  exact (eq_div_iff h1m2D).mpr (by nlinarith)

/-- Closed-form Case III rate function for `Ber(p)` under Hamming distortion and total variation:
$H(p) + H(p - P) - H(p - \frac{D+P}{2}, \frac{D+P}{2}, \frac{D-P}{2}, 1 - p - \frac{D-P}{2})$. -/
def berTVCaseIIIRate (p D P : ℝ) : ℝ :=
  Real.binEntropy p + Real.binEntropy (p - P) +
    (p - (D + P) / 2) * Real.log (p - (D + P) / 2) +
    ((D + P) / 2) * Real.log ((D + P) / 2) +
    ((D - P) / 2) * Real.log ((D - P) / 2) +
    (1 - p - (D - P) / 2) * Real.log (1 - p - (D - P) / 2)

/-- Definitional unfolding of `berTVCaseIIIRate`. -/
theorem berTVCaseIIIRate_def (p D P : ℝ) :
    berTVCaseIIIRate p D P = Real.binEntropy p + Real.binEntropy (p - P) +
      (p - (D + P) / 2) * Real.log (p - (D + P) / 2) +
      ((D + P) / 2) * Real.log ((D + P) / 2) +
      ((D - P) / 2) * Real.log ((D - P) / 2) +
      (1 - p - (D - P) / 2) * Real.log (1 - p - (D - P) / 2) := by rfl

private lemma berTVCaseIIIRate_spec {p D P : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hD0 : 0 ≤ D) (hP0 : 0 ≤ P) (hP_lt : P < p)
    (hD_lt : D < 2 * p * (1 - p) - (1 - 2 * p) * P)
    (hcase3 : p ≤ D ∨ P < D * (1 - 2 * p) / (1 - 2 * D)) :
    let p_X := bernoulliPMF p
    (∃ Qstar ∈ rdpfFeasibleSet p_X (hammingDistortion Bool) (pmfFDiv fTV) D P,
        channelMutualInfoNat p_X Qstar = berTVCaseIIIRate p D P) ∧
      ∀ Q ∈ rdpfFeasibleSet p_X (hammingDistortion Bool) (pmfFDiv fTV) D P,
        berTVCaseIIIRate p D P ≤ channelMutualInfoNat p_X Q := by
  intro p_X
  have hp_lt1 : p < 1 := hp1.trans_lt (by norm_num)
  have hp_lt_half : p < 1 / 2 := by
    by_contra hge
    have hp_half : p = 1 / 2 := le_antisymm hp1 (not_lt.mp hge)
    rcases hcase3 with hpD | hP_rat
    · rw [hp_half] at hD_lt hpD; linarith
    · rw [hp_half] at hP_rat
      simp only [show 1 - 2 * (1 / 2 : ℝ) = 0 by norm_num, mul_zero, zero_div] at hP_rat
      linarith
  have h1m2p_pos : 0 < 1 - 2 * p := by linarith
  have hPD_cross : 0 < (1 - 2 * p) * D - (1 - 2 * D) * P := by
    by_cases hDp : D < p
    · have hP_rat : P < D * (1 - 2 * p) / (1 - 2 * D) := hcase3.resolve_left (not_le.mpr hDp)
      have h1m2D : 0 < 1 - 2 * D := by linarith
      have hmul := (lt_div_iff₀ h1m2D).mp hP_rat; linarith
    · have hpD : p ≤ D := not_lt.mp hDp
      rw [show (1 - 2 * p) * D - (1 - 2 * D) * P =
        (1 - 2 * p) * (D - P) + 2 * (D - p) * P by ring]
      exact add_pos_of_pos_of_nonneg (mul_pos h1m2p_pos (by linarith))
        (mul_nonneg (mul_nonneg two_pos.le (by linarith)) hP0)
  have hPD_lt : P < D := by
    by_contra hle; have hDP : D ≤ P := not_lt.mp hle
    by_cases hDp : D < p
    · nlinarith [show (1 - 2 * p) * D - (1 - 2 * D) * P =
        (1 - 2 * p) * (D - P) + 2 * (D - p) * P by ring]
    · linarith
  set qstar : ℝ := p - P
  set rstar : ℝ := p - (D + P) / 2
  have hqstar_pos : 0 < qstar := by dsimp [qstar]; linarith
  have hqstar_lt1 : qstar < 1 := by dsimp [qstar]; linarith
  have hprod_pos : 0 < rstar - p * qstar := by
    have hid : rstar - p * qstar = (2 * p * (1 - p) - (1 - 2 * p) * P - D) / 2 := by
      dsimp [qstar, rstar]; ring
    linarith
  have hrstar_pos : 0 < rstar := by nlinarith
  have hp_sub_r : p - rstar = (D + P) / 2 := by dsimp [rstar]; ring
  have hp_sub_r_pos : 0 < p - rstar := by rw [hp_sub_r]; linarith
  have hq_sub_r : qstar - rstar = (D - P) / 2 := by dsimp [qstar, rstar]; ring
  have hq_sub_r_pos : 0 < qstar - rstar := by rw [hq_sub_r]; linarith
  have hrem_eq : 1 - p - qstar + rstar = 1 - p - (D - P) / 2 := by dsimp [qstar, rstar]; ring
  have hrem_pos : 0 < 1 - p - qstar + rstar := by
    have hid : 1 - p - qstar + rstar - (1 - p) * (1 - qstar) = rstar - p * qstar := by
      dsimp [qstar, rstar]; ring
    nlinarith
  have hqr1 : qstar - rstar ≤ 1 - p := by linarith
  let Qstar : DiscreteChannel Bool Bool := berJointChannel hp0 hp_lt1 qstar rstar
    hrstar_pos.le (by linarith) hq_sub_r_pos.le hqr1
  have hspec := berJointChannel_spec hp0 hp_lt1 hrstar_pos.le (by linarith) hq_sub_r_pos.le hqr1
  obtain ⟨hQtt, hQtf, hQft, hQff, hmarg, hdist, hmi⟩ := hspec
  have hQstar_feas : Qstar ∈ rdpfFeasibleSet p_X (hammingDistortion Bool) (pmfFDiv fTV) D P := by
    refine mem_rdpfFeasibleSet_iff.mpr ⟨by rw [hdist]; linarith, hP0, ?_⟩
    rw [pmfFDiv_fTV_bernoulliPMF_le_iff hp0.le hp_lt1.le _ hP0, hmarg]
    dsimp [qstar]; rw [show p - (p - P) = P by ring, abs_of_nonneg hP0]
  have hQstar_mi : channelMutualInfoNat p_X Qstar = berTVCaseIIIRate p D P := by
    rw [hmi, berTVCaseIIIRate_def, hp_sub_r, hq_sub_r, hrem_eq]
    simp only [Real.negMulLog]; dsimp [qstar, rstar]; ring
  refine ⟨⟨Qstar, hQstar_feas, hQstar_mi⟩, fun Q hQ ↦ ?_⟩
  let qstar_pmf : PMF Bool := channelOutputPMF p_X Qstar
  have hqt_pmf : (qstar_pmf true).toReal = qstar := hmarg
  have hqf_pmf : (qstar_pmf false).toReal = 1 - qstar := by
    have hs := qstar_pmf.sum_toReal_eq_one; rw [Fintype.sum_bool, hqt_pmf] at hs; linarith
  have hqpmf_pos : ∀ y : Bool, 0 < (qstar_pmf y).toReal := by
    rintro (_ | _) <;> [rw [hqf_pmf]; rw [hqt_pmf]] <;> linarith
  let wstar : Bool → Bool → ℝ := fun x y ↦ (Qstar x y).toReal / (qstar_pmf y).toReal
  have hwstar_pos : ∀ x y : Bool, 0 < wstar x y := fun x y ↦ by
    dsimp [wstar]; refine div_pos ?_ (hqpmf_pos y)
    cases x <;> cases y
    · rw [hQff]; exact div_pos (by linarith) (by linarith)
    · rw [hQft]; exact div_pos hq_sub_r_pos (by linarith)
    · rw [hQtf]; exact div_pos hp_sub_r_pos hp0
    · rw [hQtt]; exact div_pos hrstar_pos hp0
  have hwstar_sum (y : Bool) : ∑ x : Bool, (p_X x).toReal * wstar x y = 1 := by
    have hnum : ∑ x : Bool, (p_X x).toReal * (Qstar x y).toReal = (qstar_pmf y).toReal :=
      (toReal_channelOutputPMF_apply p_X Qstar y).symm
    have hdiv : ∑ x : Bool, (p_X x).toReal * wstar x y =
        (∑ x : Bool, (p_X x).toReal * (Qstar x y).toReal) / (qstar_pmf y).toReal := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ ↦ ?_; dsimp [wstar]; ring
    rw [hdiv, hnum, div_self (hqpmf_pos y).ne']
  have hlog_le (Q' : DiscreteChannel Bool Bool) :
      ∑ x : Bool, ∑ y : Bool, (p_X x).toReal * (Q' x y).toReal * Real.log (wstar x y) ≤
        channelMutualInfoNat p_X Q' := by
    let q' := channelOutputPMF p_X Q'
    have hpt (x y : Bool) : (p_X x).toReal * (Q' x y).toReal -
          (p_X x).toReal * (q' y).toReal * wstar x y ≤
          (p_X x).toReal * (Q' x y).toReal * Real.log ((Q' x y).toReal / (q' y).toReal) -
            (p_X x).toReal * (Q' x y).toReal * Real.log (wstar x y) := by
      by_cases hpx : p_X x = 0; · simp [hpx]
      by_cases hQxy : Q' x y = 0
      · simp only [hQxy, ENNReal.toReal_zero, mul_zero, zero_mul, sub_zero, zero_sub]
        linarith [mul_nonneg (mul_nonneg (ENNReal.toReal_nonneg : 0 ≤ (p_X x).toReal)
          (ENNReal.toReal_nonneg : 0 ≤ (q' y).toReal)) (hwstar_pos x y).le]
      · have hpx_pos := ENNReal.toReal_pos hpx (p_X.apply_ne_top x)
        have hQ_pos := ENNReal.toReal_pos hQxy ((Q' x).apply_ne_top y)
        have hq'_ne : q' y ≠ 0 := fun h0 ↦ by
          dsimp [q'] at h0; rw [channelOutputPMF_apply_fintype, Finset.sum_eq_zero_iff] at h0
          exact mul_ne_zero hpx hQxy (h0 x (Finset.mem_univ x))
        have hq'_pos := ENNReal.toReal_pos hq'_ne (q'.apply_ne_top y)
        let ratio : ℝ := (q' y).toReal * wstar x y / (Q' x y).toReal
        have hlog_r : Real.log ratio =
            Real.log (wstar x y) - Real.log ((Q' x y).toReal / (q' y).toReal) := by
          dsimp [ratio]
          rw [Real.log_div (mul_pos hq'_pos (hwstar_pos x y)).ne' hQ_pos.ne',
            Real.log_mul hq'_pos.ne' (hwstar_pos x y).ne', Real.log_div hQ_pos.ne' hq'_pos.ne']
          ring
        have hmul := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (mul_pos hq'_pos (hwstar_pos x y)) hQ_pos))
          (mul_pos hpx_pos hQ_pos).le
        have hr_mul : (p_X x).toReal * (Q' x y).toReal * (ratio - 1) =
            (p_X x).toReal * (q' y).toReal * wstar x y - (p_X x).toReal * (Q' x y).toReal := by
          dsimp [ratio]; field_simp [hQ_pos.ne']
        rw [hlog_r, hr_mul] at hmul; linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ ↦
      Finset.sum_le_sum (s := Finset.univ) fun y _ ↦ hpt x y
    have hlhs : ∑ x : Bool, ∑ y : Bool,
        ((p_X x).toReal * (Q' x y).toReal - (p_X x).toReal * (q' y).toReal * wstar x y) = 0 := by
      simp_rw [Finset.sum_sub_distrib]
      have h1 : ∑ x : Bool, ∑ y : Bool, (p_X x).toReal * (Q' x y).toReal = 1 := by
        simp_rw [← Finset.mul_sum, (Q' _).sum_toReal_eq_one, mul_one]; exact p_X.sum_toReal_eq_one
      have h2 : ∑ x : Bool, ∑ y : Bool, (p_X x).toReal * (q' y).toReal * wstar x y = 1 := by
        rw [Finset.sum_comm]
        calc ∑ y : Bool, ∑ x : Bool, (p_X x).toReal * (q' y).toReal * wstar x y
            = ∑ y : Bool, (q' y).toReal * ∑ x : Bool, (p_X x).toReal * wstar x y :=
              Finset.sum_congr rfl fun y _ ↦ by rw [Finset.mul_sum]; congr 1; ext x; ring
          _ = ∑ y : Bool, (q' y).toReal * 1 := Finset.sum_congr rfl fun y _ ↦ by rw [hwstar_sum y]
          _ = 1 := by simp only [mul_one]; exact q'.sum_toReal_eq_one
      rw [h1, h2, sub_self]
    have hrhs : ∑ x : Bool, ∑ y : Bool,
        ((p_X x).toReal * (Q' x y).toReal * Real.log ((Q' x y).toReal / (q' y).toReal) -
          (p_X x).toReal * (Q' x y).toReal * Real.log (wstar x y)) =
        channelMutualInfoNat p_X Q' -
          ∑ x : Bool, ∑ y : Bool, (p_X x).toReal * (Q' x y).toReal * Real.log (wstar x y) := by
      simp_rw [Finset.sum_sub_distrib]; rw [← channelMutualInfoNat_def]
    rw [hlhs, hrhs] at hsum; linarith
  let L : Bool → Bool → ℝ := fun x y ↦ Real.log (wstar x y)
  let s_D : ℝ := (L true true + L false false - L true false - L false true) / 2
  let s_P : ℝ := (L true true - L true false + L false true - L false false) / 2
  let c : Bool → ℝ := fun x ↦
    if x then (L true true + L true false - L false true + L false false) / 2 else L false false
  have hL_decomp (x y : Bool) :
      L x y = c x - s_D * hammingDistortion Bool x y + s_P * (if y then 1 else 0) := by
    cases x <;> cases y <;> simp [c, s_D, s_P] <;> ring
  have hsD_nonneg : 0 ≤ s_D := by
    have hnum_gt : (p - rstar) * (qstar - rstar) < rstar * (1 - p - qstar + rstar) := by
      linarith [show rstar * (1 - p - qstar + rstar) - (p - rstar) * (qstar - rstar) =
        rstar - p * qstar by ring]
    have hratio_gt : 1 < (wstar true true * wstar false false) /
        (wstar true false * wstar false true) := by
      have heq : (wstar true true * wstar false false) / (wstar true false * wstar false true) =
          (rstar * (1 - p - qstar + rstar)) / ((p - rstar) * (qstar - rstar)) := by
        dsimp [wstar]; rw [hQtt, hQff, hQtf, hQft]
        field_simp [hp0.ne', (sub_pos.mpr hp_lt1).ne', (hqpmf_pos true).ne',
          (hqpmf_pos false).ne']
        ring
      rw [heq, one_lt_div (mul_pos hp_sub_r_pos hq_sub_r_pos)]; exact hnum_gt
    have heq : 2 * s_D = Real.log ((wstar true true * wstar false false) /
        (wstar true false * wstar false true)) := by
      dsimp [s_D, L]
      rw [Real.log_div (mul_pos (hwstar_pos true true) (hwstar_pos false false)).ne'
          (mul_pos (hwstar_pos true false) (hwstar_pos false true)).ne',
        Real.log_mul (hwstar_pos true true).ne' (hwstar_pos false false).ne',
        Real.log_mul (hwstar_pos true false).ne' (hwstar_pos false true).ne']
      ring
    linarith [heq ▸ Real.log_pos hratio_gt]
  have hsP_nonneg : 0 ≤ s_P := by
    have hnum_gt : (p - rstar) * (1 - p - qstar + rstar) * qstar ^ 2 <
        rstar * (qstar - rstar) * (1 - qstar) ^ 2 := by
      have hid : 4 * (rstar * (qstar - rstar) * (1 - qstar) ^ 2 -
            (p - rstar) * (1 - p - qstar + rstar) * qstar ^ 2) =
          ((1 - 2 * p) * D - (1 - 2 * D) * P) * (2 * p * (1 - p) - (1 - 2 * p) * P - D) := by
        dsimp [qstar, rstar]; ring
      nlinarith [mul_pos hPD_cross (show 0 < 2 * p * (1 - p) - (1 - 2 * p) * P - D by linarith)]
    have hratio_gt : 1 < (wstar true true * wstar false true) /
        (wstar true false * wstar false false) := by
      have heq : (wstar true true * wstar false true) / (wstar true false * wstar false false) =
          (rstar * (qstar - rstar) * (1 - qstar) ^ 2) /
            ((p - rstar) * (1 - p - qstar + rstar) * qstar ^ 2) := by
        dsimp [wstar]; rw [hQtt, hQft, hQtf, hQff, hqt_pmf, hqf_pmf]
        have hrem_ne : 1 - p - (qstar - rstar) ≠ 0 := by linarith
        field_simp [hp0.ne', (sub_pos.mpr hp_lt1).ne', hqstar_pos.ne',
          (sub_pos.mpr hqstar_lt1).ne', hrem_ne]
        ring
      rw [heq, one_lt_div (mul_pos (mul_pos hp_sub_r_pos hrem_pos) (sq_pos_of_pos hqstar_pos))]
      exact hnum_gt
    have heq : 2 * s_P = Real.log ((wstar true true * wstar false true) /
        (wstar true false * wstar false false)) := by
      dsimp [s_P, L]
      rw [Real.log_div (mul_pos (hwstar_pos true true) (hwstar_pos false true)).ne'
          (mul_pos (hwstar_pos true false) (hwstar_pos false false)).ne',
        Real.log_mul (hwstar_pos true true).ne' (hwstar_pos false true).ne',
        Real.log_mul (hwstar_pos true false).ne' (hwstar_pos false false).ne']
      ring
    linarith [heq ▸ Real.log_pos hratio_gt]
  have heval (Q' : DiscreteChannel Bool Bool) :
      ∑ x : Bool, ∑ y : Bool, (p_X x).toReal * (Q' x y).toReal * L x y =
        (∑ x : Bool, (p_X x).toReal * c x) -
          s_D * expectedDistortion p_X Q' (hammingDistortion Bool) +
          s_P * (channelOutputPMF p_X Q' true).toReal := by
    have hpt (x y : Bool) : (p_X x).toReal * (Q' x y).toReal * L x y =
        (p_X x).toReal * (Q' x y).toReal * c x -
          s_D * ((p_X x).toReal * (Q' x y).toReal * hammingDistortion Bool x y) +
          s_P * ((p_X x).toReal * (Q' x y).toReal * (if y then 1 else 0)) := by
      rw [hL_decomp x y]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ x : Bool, ∑ y : Bool, (p_X x).toReal * (Q' x y).toReal * c x =
        ∑ x : Bool, (p_X x).toReal * c x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, (Q' x).sum_toReal_eq_one, mul_one]
    have h2 : ∑ x : Bool, ∑ y : Bool,
          s_D * ((p_X x).toReal * (Q' x y).toReal * hammingDistortion Bool x y) =
        s_D * expectedDistortion p_X Q' (hammingDistortion Bool) := by
      rw [expectedDistortion_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
    have h3 : ∑ x : Bool, ∑ y : Bool,
        s_P * ((p_X x).toReal * (Q' x y).toReal * (if y then (1 : ℝ) else 0)) =
        s_P * (channelOutputPMF p_X Q' true).toReal := by
      simp_rw [← Finset.mul_sum, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]
      rw [toReal_channelOutputPMF_apply, Fintype.sum_bool]
    rw [h1, h2, h3]
  have hQ_dist : expectedDistortion p_X Q (hammingDistortion Bool) ≤ D :=
    (mem_rdpfFeasibleSet_iff.mp hQ).1
  have hQ_tv : |p - (channelOutputPMF p_X Q true).toReal| ≤ P :=
    (pmfFDiv_fTV_bernoulliPMF_le_iff hp0.le hp_lt1.le _ hP0).mp
      (mem_rdpfFeasibleSet_iff.mp hQ).2.2
  have hQ_qt : qstar ≤ (channelOutputPMF p_X Q true).toReal := by
    dsimp [qstar]; linarith [(abs_le.mp hQ_tv).2]
  have hQstar_mi_log :
      ∑ x : Bool, ∑ y : Bool, (p_X x).toReal * (Qstar x y).toReal * L x y =
        channelMutualInfoNat p_X Qstar := by rw [channelMutualInfoNat_def]
  have hQstar_dist : expectedDistortion p_X Qstar (hammingDistortion Bool) = D := by
    rw [hdist]; dsimp [qstar, rstar]; ring
  calc berTVCaseIIIRate p D P
      = channelMutualInfoNat p_X Qstar := hQstar_mi.symm
    _ = ∑ x : Bool, ∑ y : Bool, (p_X x).toReal * (Qstar x y).toReal * L x y := hQstar_mi_log.symm
    _ = (∑ x : Bool, (p_X x).toReal * c x) - s_D * D + s_P * qstar := by
        rw [heval Qstar, hQstar_dist, hmarg]
    _ ≤ (∑ x : Bool, (p_X x).toReal * c x) -
          s_D * expectedDistortion p_X Q (hammingDistortion Bool) +
          s_P * (channelOutputPMF p_X Q true).toReal := by
        linarith [mul_le_mul_of_nonneg_left hQ_dist hsD_nonneg,
          mul_le_mul_of_nonneg_left hQ_qt hsP_nonneg]
    _ = ∑ x : Bool, ∑ y : Bool, (p_X x).toReal * (Q x y).toReal * L x y := (heval Q).symm
    _ ≤ channelMutualInfoNat p_X Q := hlog_le Q

/-- **Closed-form Blau–Michaeli total-variation RDPF (`\label{fig:RAM_TV}`, Blau–Michaeli
Eq. (6))**: exact piecewise formula for
`rdpfReal (bernoulliPMF p) (hammingDistortion Bool) (pmfFDiv fTV) D P` across all three operating
regions (`Case I`, `Case II`, `Case III`) for `0 < p ≤ 1 / 2`, `0 ≤ D`, and `0 ≤ P`. -/
theorem ber_rdpfReal_fTV_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) {D P : ℝ} (hD : 0 ≤ D)
    (hP : 0 ≤ P) :
    rdpfReal (bernoulliPMF p) (hammingDistortion Bool) (pmfFDiv fTV) D P =
      if D < p ∧ D * (1 - 2 * p) / (1 - 2 * D) ≤ P then
        Real.binEntropy p - Real.binEntropy D
      else if (p ≤ P ∧ p ≤ D) ∨ (P < p ∧ 2 * p * (1 - p) - (1 - 2 * p) * P ≤ D) then
        0
      else
        berTVCaseIIIRate p D P := by
  let p_X := bernoulliPMF p
  split_ifs with hcase1 hcase2
  · obtain ⟨hDp, hP_ge⟩ := hcase1
    let Q := berBackwardBSCChannel hp0 hp1 hD hDp
    have hspec := berBackwardBSCChannel_spec hp0 hp1 hD hDp
    have hQ_dist : Q ∈ rdFeasibleChannels p_X (hammingDistortion Bool) D := by
      rw [mem_rdFeasibleChannels_iff]; exact hspec.2.1.le
    have hQ_rate : channelMutualInfoNat p_X Q =
        rateDistortion p_X (hammingDistortion Bool) D := by
      rw [hspec.2.2, rateDistortion_bernoulliPMF_hamming hp0 hp1 hD, ite_eq_left hDp.le]
    have hQ_div : pmfFDiv fTV p_X (channelOutputPMF p_X Q) ≤ ENNReal.ofReal P := by
      rw [pmfFDiv_fTV_bernoulliPMF_le_iff hp0.le (hp1.trans (by norm_num)) _ hP, hspec.1]
      have h1m2D : 0 < 1 - 2 * D := by linarith
      have hid : p - (p - D) / (1 - 2 * D) = D * (1 - 2 * p) / (1 - 2 * D) :=
        (eq_div_iff h1m2D.ne').mpr (by rw [sub_mul, div_mul_cancel₀ _ h1m2D.ne']; ring)
      rw [hid, abs_of_nonneg (div_nonneg (mul_nonneg hD (by linarith)) h1m2D.le)]; exact hP_ge
    rw [rdpfReal_eq_rateDistortion_of_caseI hP hQ_dist hQ_rate hQ_div,
      rateDistortion_bernoulliPMF_hamming hp0 hp1 hD, ite_eq_left hDp.le]
  · have hfeas_tv :
        (rdpfFeasibleSet p_X (hammingDistortion Bool) (pmfFDiv fTV) D P).Nonempty :=
      ⟨PMF.pure, pure_mem_rdpfFeasibleSet_of_diag_zero (fun _ ↦ hammingDistortion_self Bool _)
        (pmfFDiv_self fTV_one p_X) hD hP⟩
    rw [rdpfReal_pmfFDiv_eq_zero_iff convexOn_fTV fTV_one hfeas_tv]
    let q0 : ℝ := if p ≤ P then 0 else p - P
    have hq0_nn : 0 ≤ q0 := by dsimp [q0]; split_ifs <;> linarith
    have hq0_le1 : q0 ≤ 1 := by dsimp [q0]; split_ifs <;> linarith
    refine ⟨bernoulliPMF q0, ?_, hP, ?_⟩
    · rw [expectedDistortion_bernoulliPMF_const_hamming hp0.le (hp1.trans (by norm_num)),
        bernoulliPMF_toReal_true hq0_nn hq0_le1]
      rcases hcase2 with ⟨hpP, hpD⟩ | ⟨hPp, hD_ge⟩
      · simp [q0, hpP, hpD]
      · simp [q0, not_le.mpr hPp]; linarith
    · rw [pmfFDiv_fTV_bernoulliPMF_le_iff hp0.le (hp1.trans (by norm_num)) _ hP,
        bernoulliPMF_toReal_true hq0_nn hq0_le1]
      rcases hcase2 with ⟨hpP, _⟩ | ⟨hPp, _⟩
      · simp [q0, hpP, abs_of_nonneg hp0.le]
      · simp only [q0, not_le.mpr hPp, ↓reduceIte]
        rw [show p - (p - P) = P by ring, abs_of_nonneg hP]
  · push Not at hcase1 hcase2
    have hP_lt : P < p := by
      by_contra hge
      have hpP : p ≤ P := not_lt.mp hge
      have hDp : D < p := by by_contra hge'; exact hge' (hcase2.1 hpP)
      have h1m2D : 0 < 1 - 2 * D := by linarith
      have hle_rat : D * (1 - 2 * p) / (1 - 2 * D) ≤ P := by
        rw [div_le_iff₀ h1m2D]; nlinarith [show 0 ≤ 1 - 2 * p by linarith]
      exact (lt_irrefl P) ((hcase1 hDp).trans_le hle_rat)
    have hD_lt : D < 2 * p * (1 - p) - (1 - 2 * p) * P := hcase2.2 hP_lt
    have hcase3 : p ≤ D ∨ P < D * (1 - 2 * p) / (1 - 2 * D) :=
      if hpD : p ≤ D then Or.inl hpD else Or.inr (hcase1 (lt_of_not_ge hpD))
    obtain ⟨⟨Qstar, hQstar_feas, hQstar_mi⟩, hlow⟩ :=
      berTVCaseIIIRate_spec hp0 hp1 hD hP hP_lt hD_lt hcase3
    exact le_antisymm ((rdpfReal_le_of_mem hQstar_feas).trans_eq hQstar_mi)
      ((le_rdpfReal_iff ⟨Qstar, hQstar_feas⟩).mpr hlow)

/-- Closed-form Blau–Michaeli TV formula specialized to `ber15` (`p = 3 / 20`, `51 / 200`,
`7 / 10`). -/
theorem ber15_rdpfReal_fTV_eq {D P : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) :
    rdpfReal ber15 (hammingDistortion Bool) (pmfFDiv fTV) D P =
      if D < 3 / 20 ∧ (7 / 10) * D / (1 - 2 * D) ≤ P then
        Real.binEntropy (3 / 20) - Real.binEntropy D
      else if (3 / 20 ≤ P ∧ 3 / 20 ≤ D) ∨ (P < 3 / 20 ∧ 51 / 200 - (7 / 10) * P ≤ D) then
        0
      else
        berTVCaseIIIRate (3 / 20) D P := by
  have h := ber_rdpfReal_fTV_eq (p := 3 / 20) (by norm_num) (by norm_num) hD hP
  rw [← ber15_def] at h
  rw [h]
  congr 1
  · congr 1; ring_nf
  · congr 1; norm_num

end BlauMichaeliTV

end Papers.arxiv_2408_15015
end
