module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Obermüller, Jannis Clausius, Marvin
   Geiselhart, Stephan ten Brink, "Bounds for Joint Detection and Decoding on the Binary-Input
   AWGN Channel", arXiv:2409.01119 (v2), https://arxiv.org/abs/2409.01119v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Papers.arxiv_2409_01119.HyPED

/-!
# Section IV Benchmark Operating Points and Intended-Domain Non-Vacuity Witnesses

This module formalizes the concrete Section IV code parameters and operating-point instantiations
from Simon Obermüller, Jannis Clausius, Marvin Geiselhart (Rübenacke), and Stephan ten Brink,
*Bounds for Joint Detection and Decoding on the Binary-Input AWGN Channel* (`arXiv:2409.01119v2`):

1. **Concrete Section IV BPSK codebooks**:
   explicit injective BPSK codebooks for the Section IV parameters $(n, k) = (58, 2)$ ($M = 4$),
   $(70, 6)$ ($M = 64$), and $(84, 12)$ ($M = 4096$), plus the preamble-prefixed $(n_{\mathrm{p}} +
   n_{\mathrm{c}}, 12)$ framed codebook.
2. **Operating-point specification**:
   noise variance $\sigma^2 = 1$ ($E_{\mathrm{S}} / N_0 = 1 / 2 \approx -3\,\mathrm{dB}$) and error
   requirements $\epsilon_{\mathrm{FA}} = \epsilon_{\mathrm{MD}} = 10^{-4}$,
   $\epsilon_{\mathrm{IE}} = 10^{-3}$.
3. **Intended-domain non-vacuity witnesses**:
   - `sectionIV_nonvacuity`: jointly instantiates Theorem 2 (`thm_dad_ach_bound_maxCorrDecoder`),
     Theorem 1 (`thm_converse_blocklength`), the SNR converse (`converse_snrLinear`),
     Weinberger–Merhav optimal JDD Lagrangian optimality
     (`optimalJDD_lagrangian_le_maxCorrDecoder`), and the Equation (12) HyPED sandwich bound
     (`inclusiveErrorRate_hypedDecisionRule_sandwich`) on concrete non-degenerate codebooks.
   - `sectionIV_iterative_dad_nonvacuity`: instantiates the calibrated iterative DAD code-size
     achievability bound (`exists_dad_achievable_of_codeSize_le_min`) on a concrete injective
     length-$58$ antipodal BPSK codebook with non-degenerate targets
     $\epsilon_{\mathrm{FA}}, \epsilon_{\mathrm{MD}}, \epsilon_{\mathrm{IE}} \in (0, 1)$.

## Main declarations

- `Papers.arxiv_2409_01119.sectionIVCodebook58_2`,
  `Papers.arxiv_2409_01119.sectionIVCodebook70_6`,
  `Papers.arxiv_2409_01119.sectionIVCodebook84_12`,
  `Papers.arxiv_2409_01119.sectionIVFramedCodebook`
- `Papers.arxiv_2409_01119.sectionIVOperatingPoint_spec`
- `Papers.arxiv_2409_01119.sectionIV_nonvacuity`,
  `Papers.arxiv_2409_01119.sectionIV_iterative_dad_nonvacuity`

## Source correspondence

- Section IV, Numerical Results (`main.tex`, lines 512–574):
  `sectionIVCodebook58_2`, `sectionIVCodebook70_6`, `sectionIVCodebook84_12`,
  `sectionIVFramedCodebook`, `sectionIVVariance`, `sectionIVSigma`, `sectionIVEpsFA`,
  `sectionIVEpsMD`, `sectionIVEpsIE`, `sectionIVOperatingPoint_spec`, `sectionIV_nonvacuity`,
  `sectionIV_iterative_dad_nonvacuity`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2409_01119

/-- Concrete $(n, k) = (58, 2)$ BPSK codebook ($M = 4$ distinct codewords in $\{-1, +1\}^{58}$)
corresponding to the first Section IV DAD operating point (`main.tex`, line 566). -/
def sectionIVCodebook58_2 : BPSKCodebook 58 4 :=
  binaryIndexedCodebook 58 2

/-- `sectionIVCodebook58_2` has $M = 4$ pairwise distinct codewords and information rate
$R = 2 / 58$. -/
theorem sectionIVCodebook58_2_spec :
    Function.Injective sectionIVCodebook58_2.codewords ∧ infoRate 58 4 = 2 / 58 := by
  refine ⟨injective_binaryIndexedCodebook_codewords (by decide), ?_⟩
  simpa using infoRate_two_pow 58 2

/-- Concrete $(n, k) = (70, 6)$ BPSK codebook ($M = 64$ distinct codewords in $\{-1, +1\}^{70}$)
corresponding to the second Section IV DAD operating point (`main.tex`, line 566). -/
def sectionIVCodebook70_6 : BPSKCodebook 70 64 :=
  binaryIndexedCodebook 70 6

/-- `sectionIVCodebook70_6` has $M = 64$ pairwise distinct codewords and information rate
$R = 6 / 70$. -/
theorem sectionIVCodebook70_6_spec :
    Function.Injective sectionIVCodebook70_6.codewords ∧ infoRate 70 64 = 6 / 70 := by
  refine ⟨injective_binaryIndexedCodebook_codewords (by decide), ?_⟩
  simpa using infoRate_two_pow 70 6

/-- Concrete $(n, k) = (84, 12)$ BPSK codebook ($M = 4096$ distinct codewords in
$\{-1, +1\}^{84}$) corresponding to the third Section IV DAD / HyPED operating point
(`main.tex`, lines 525, 550, 566, 570). -/
def sectionIVCodebook84_12 : BPSKCodebook 84 4096 :=
  binaryIndexedCodebook 84 12

/-- `sectionIVCodebook84_12` has $M = 4096$ pairwise distinct codewords and information rate
$R = 12 / 84 = 1 / 7$. -/
theorem sectionIVCodebook84_12_spec :
    Function.Injective sectionIVCodebook84_12.codewords ∧ infoRate 84 4096 = 12 / 84 := by
  refine ⟨injective_binaryIndexedCodebook_codewords (by decide), ?_⟩
  simpa using infoRate_two_pow 84 12

/-- Concrete preamble-prefixed $(n_{\mathrm{p}} + n_{\mathrm{c}}, k = 12)$ BPSK codebook of size
$M = 4096$ used for the HyPED and preamble-based schemes in Section IV.B (`main.tex`, line 571,
where $n_{\mathrm{p}} + n_{\mathrm{c}} = 84$). -/
def sectionIVFramedCodebook (np nc : ℕ) : BPSKCodebook (np + nc) 4096 :=
  prependPreamble (onesPreamble np) (isBPSKVector_onesPreamble np) (binaryIndexedCodebook nc 12)

/-- When $12 \le n_{\mathrm{c}}$, `sectionIVFramedCodebook np nc` has $M = 4096$ pairwise distinct
framed codewords, each beginning with the all-ones preamble `onesPreamble np`. -/
theorem injective_sectionIVFramedCodebook_codewords {np nc : ℕ} (hnc : 12 ≤ nc) :
    Function.Injective (sectionIVFramedCodebook np nc).codewords := by
  intro m₁ m₂ h
  apply injective_binaryIndexedCodebook_codewords hnc
  have hpart := congr_arg codewordPart h
  simpa [sectionIVFramedCodebook] using hpart

/-- The Section IV.A benchmark AWGN noise variance $\sigma^2 = 1$ corresponding to
$E_{\mathrm{S}} / N_0 = 1 / (2\sigma^2) = 1 / 2$ ($\approx -3\,\mathrm{dB}$, `main.tex`,
line 535). -/
def sectionIVVariance : ℝ≥0 := 1

/-- The Section IV.A benchmark noise standard deviation $\sigma = 1$. -/
def sectionIVSigma : ℝ := 1

/-- The Section IV.A target false alarm requirement $\epsilon_{\mathrm{FA}} = 10^{-4}$
(`main.tex`, lines 517, 524, 535, 550). -/
def sectionIVEpsFA : ℝ := 1e-4

/-- The Section IV.A target missed detection requirement $\epsilon_{\mathrm{MD}} = 10^{-4}$
(`main.tex`, lines 517, 524, 535, 550). -/
def sectionIVEpsMD : ℝ := 1e-4

/-- The Section IV.A target inclusive error rate requirement $\epsilon_{\mathrm{IE}} = 10^{-3}$
(`main.tex`, lines 517, 535). -/
def sectionIVEpsIE : ℝ := 1e-3

/-- Verification of the Section IV.A benchmark operating parameters:
$\sigma^2 = 1 \ne 0$, linear SNR $E_{\mathrm{S}} / N_0 = 1 / 2$ ($\approx -3\,\mathrm{dB}$),
$\epsilon_{\mathrm{FA}}, \epsilon_{\mathrm{MD}}, \epsilon_{\mathrm{IE}} \in (0, 1)$, and the
non-trivial detection regime condition $\epsilon_{\mathrm{FA}} + \epsilon_{\mathrm{MD}} \le 1$. -/
theorem sectionIVOperatingPoint_spec :
    sectionIVVariance ≠ 0 ∧
      snrLinear sectionIVSigma = 1 / 2 ∧
      sectionIVEpsFA ∈ Ioo 0 1 ∧
      sectionIVEpsMD ∈ Ioo 0 1 ∧
      sectionIVEpsIE ∈ Ioo 0 1 ∧
      sectionIVEpsFA + sectionIVEpsMD ≤ 1 := by
  refine ⟨one_ne_zero, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [snrLinear_def, sectionIVSigma]
  · constructor <;> norm_num [sectionIVEpsFA]
  · constructor <;> norm_num [sectionIVEpsMD]
  · constructor <;> norm_num [sectionIVEpsIE]
  · norm_num [sectionIVEpsFA, sectionIVEpsMD]

/-- Elementary Gaussian upper-tail bound $Q(x) < 1 / (2x)$ for $x > 0$, used for concrete
Section IV non-vacuity checks. -/
private theorem qFunc_lt_inv_two_mul {x : ℝ} (hx : 0 < x) :
    qFunc x < 1 / (2 * x) := by
  have h1 : qFunc x < gaussianPDFReal 0 1 x / x :=
    PaperLib.InformationTheory.qFunc_lt_gaussianPDFReal_div hx
  have hpi : (4 : ℝ) < 2 * π := by linarith [Real.pi_gt_three]
  have hsqrt4 : (2 : ℝ) = √4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt : (2 : ℝ) < √(2 * π) :=
    calc (2 : ℝ) = √4 := hsqrt4
      _ < √(2 * π) := Real.sqrt_lt_sqrt (by norm_num) hpi
  have hinv : (√(2 * π))⁻¹ < 1 / 2 := by
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) hsqrt
  have hexp_arg : -(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) ≤ 0 := by
    simp only [sub_zero, NNReal.coe_one, mul_one]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num)
  have hexp : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr hexp_arg
  have hpdf : gaussianPDFReal 0 1 x < 1 / 2 := by
    rw [gaussianPDFReal_def]
    have hmul : (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ *
        Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ (√(2 * π))⁻¹ := by
      simpa using mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ (√(2 * π))⁻¹)
    exact hmul.trans_lt hinv
  have hdiv : gaussianPDFReal 0 1 x / x < 1 / (2 * x) := by
    rw [show (1 : ℝ) / (2 * x) = (1 / 2) / x by ring]
    exact div_lt_div_of_pos_right hpdf hx
  exact h1.trans hdiv

/-- **Section IV Intended-Domain Non-Vacuity Witness**: simultaneously instantiates Theorem 2
(`thm_dad_ach_bound_maxCorrDecoder`) on the concrete $(58, 2)$ BPSK codebook at the
$\approx -3\,\mathrm{dB}$ variance `sectionIVVariance = 1`, Theorem 1 (`thm_converse_blocklength`)
and the SNR converse (`converse_snrLinear`) on the same operating point, the Weinberger–Merhav
Lagrangian optimality bound (`optimalJDD_lagrangian_le_maxCorrDecoder`) against DAD, and the
Equation (12) HyPED inclusive error rate sandwich bound
(`inclusiveErrorRate_hypedDecisionRule_sandwich`) on the concrete $(16 + 68, 12)$ framed codebook
`sectionIVFramedCodebook 16 68`. -/
theorem sectionIV_nonvacuity :
    let C := sectionIVCodebook58_2
    let v := sectionIVVariance
    let dec := maxCorrDecoder C (by decide : 0 < 4)
    let ruleDAD := dadDecisionRule C (by decide : 0 < 4) dec 30
    let ruleOpt := optimalJDDDecisionRule C (by decide : 0 < 4) v 1 1 dec
    let εFA := (4 : ℝ) * qFunc (30 / √((58 : ℝ) * (v : ℝ)))
    let εMD := 1 - qFunc ((30 - (58 : ℝ)) / √((58 : ℝ) * (v : ℝ)))
    let CF := sectionIVFramedCodebook 16 68
    let decF := maxCorrDecoder CF (by decide : 0 < 4096)
    let ruleHyPED := hypedDecisionRule v decF 0
    (falseAlarmRate v ruleDAD ≤ εFA ∧
      missedDetectionRate C v ruleDAD ≤ εMD ∧
      inclusiveErrorRate C v ruleDAD ≤
        missedDetectionRate C v ruleDAD + syncCodewordErrorRate C v dec) ∧
    ((v : ℝ) * (qFuncInv εFA - qFuncInv (1 - εMD)) ^ 2 ≤ (58 : ℝ) ∧
      (qFuncInv εFA - qFuncInv (1 - εMD)) ^ 2 / (2 * (58 : ℝ)) ≤ snrLinear sectionIVSigma) ∧
    (1 * falseAlarmRate v ruleOpt +
        (4 : ℝ) * (1 * missedDetectionRate C v ruleOpt + inclusiveErrorRate C v ruleOpt) ≤
      1 * falseAlarmRate v ruleDAD +
        (4 : ℝ) * (1 * missedDetectionRate C v ruleDAD + inclusiveErrorRate C v ruleDAD)) ∧
    (max (missedDetectionRate CF v ruleHyPED) (syncCodewordErrorRate CF v decF) ≤
        inclusiveErrorRate CF v ruleHyPED ∧
      inclusiveErrorRate CF v ruleHyPED ≤
        missedDetectionRate CF v ruleHyPED + syncCodewordErrorRate CF v decF) := by
  intro C v dec ruleDAD ruleOpt εFA εMD CF decF ruleHyPED
  have hM4 : 0 < 4 := by decide
  have hn58 : (58 : ℕ) ≠ 0 := by decide
  have hv : v ≠ 0 := one_ne_zero
  have hmeas_dad : ∀ m : Fin 4, MeasurableSet {y | ruleDAD y = some m} := fun m ↦ by
    simp only [ruleDAD, dadDecisionRule_eq_some_iff]
    exact (measurableSet_le measurable_const (measurable_dadCorrStat C hM4)).inter
      (measurableSet_maxCorrDecoder_eq C hM4 m)
  have hdad := thm_dad_ach_bound_maxCorrDecoder C hM4 hn58 hv 30
  have hsqrt58_pos : 0 < √(58 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h3_lt : (3 : ℝ) < 28 / √(58 : ℝ) := by
    rw [lt_div_iff₀ hsqrt58_pos]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 58)]
  have hq28 : qFunc (28 / √(58 : ℝ)) < 1 / 6 := by
    have hlt := qFunc_lt_inv_two_mul (by positivity : (0 : ℝ) < 28 / √(58 : ℝ))
    have hinv : 1 / (2 * (28 / √(58 : ℝ))) < 1 / 6 := by
      rw [one_div_lt_one_div (by positivity) (by norm_num)]
      linarith
    exact hlt.trans hinv
  have hq30_le : qFunc (30 / √(58 : ℝ)) ≤ qFunc (28 / √(58 : ℝ)) :=
    PaperLib.InformationTheory.antitone_qFunc
      (div_le_div_of_nonneg_right (by norm_num) hsqrt58_pos.le)
  have hεFA_eq : εFA = 4 * qFunc (30 / √(58 : ℝ)) := by simp [εFA, v, sectionIVVariance]
  have hεMD_eq : εMD = qFunc (28 / √(58 : ℝ)) := by
    have harg : (30 - (58 : ℝ)) / √((58 : ℝ) * (v : ℝ)) = -(28 / √(58 : ℝ)) := by
      simp [v, sectionIVVariance]; ring
    rw [show εMD = 1 - qFunc ((30 - (58 : ℝ)) / √((58 : ℝ) * (v : ℝ))) from rfl, harg,
      qFunc, PaperLib.InformationTheory.qFunc_neg]
    ring
  have hFA_Ioo : εFA ∈ Ioo 0 1 := by
    rw [hεFA_eq]
    exact ⟨mul_pos (by norm_num) (PaperLib.InformationTheory.qFunc_pos _), by linarith⟩
  have hMD_Ioo : εMD ∈ Ioo 0 1 := by
    rw [hεMD_eq]
    exact ⟨PaperLib.InformationTheory.qFunc_pos _, by linarith⟩
  have hsum : εFA + εMD ≤ 1 := by
    rw [hεFA_eq, hεMD_eq]
    linarith
  have hconv := thm_converse_blocklength C hM4 hv ruleDAD hmeas_dad hFA_Ioo hMD_Ioo hsum
    hdad.1 hdad.2.1
  have hv_sq : (⟨sectionIVSigma ^ 2, sq_nonneg sectionIVSigma⟩ : ℝ≥0) = v := by
    ext
    norm_num [sectionIVSigma, v, sectionIVVariance]
  have hsnr : (qFuncInv εFA - qFuncInv (1 - εMD)) ^ 2 / (2 * (58 : ℝ)) ≤
      snrLinear sectionIVSigma :=
    converse_snrLinear C hM4 hn58 (by norm_num [sectionIVSigma] : (0 : ℝ) < sectionIVSigma)
      ruleDAD hmeas_dad hFA_Ioo hMD_Ioo hsum (hv_sq.symm ▸ hdad.1) (hv_sq.symm ▸ hdad.2.1)
  exact ⟨hdad, ⟨hconv, hsnr⟩,
    optimalJDD_lagrangian_le_maxCorrDecoder C hM4 hv 1 1 ruleDAD hmeas_dad,
    inclusiveErrorRate_hypedDecisionRule_sandwich CF v decF 0⟩

/-- **Calibrated Iterative DAD Non-Vacuity Witness**: instantiates
`exists_dad_achievable_of_codeSize_le_min` on a concrete injective length-$58$ antipodal BPSK
codebook of size $M = M^* = 2$ at $\sigma^2 = 1$ with non-degenerate targets
$\epsilon_{\mathrm{FA}}, \epsilon_{\mathrm{MD}}, \epsilon_{\mathrm{IE}} \in (0, 1)$. -/
theorem sectionIV_iterative_dad_nonvacuity :
    let v : ℝ≥0 := sectionIVVariance
    let εFA : ℝ := 2 * qFunc (29 / √(58 : ℝ))
    let εMD : ℝ := qFunc (29 / √(58 : ℝ))
    let εIE : ℝ := 1 / 2
    εFA ∈ Ioo 0 1 ∧ εMD ∈ Ioo 0 1 ∧ εIE ∈ Ioo 0 1 ∧
      ∃ (C : BPSKCodebook 58 2) (dec : (Fin 58 → ℝ) → Fin 2),
        (∀ m : Fin 2, MeasurableSet {y | dec y = m}) ∧
        Function.Injective C.codewords ∧
        falseAlarmRate v (dadDecisionRule C (by decide : 0 < 2) dec
            (dadCalibratedThreshold 58 2 v εFA)) ≤ εFA ∧
        missedDetectionRate C v (dadDecisionRule C (by decide : 0 < 2) dec
            (dadCalibratedThreshold 58 2 v εFA)) ≤ εMD ∧
        inclusiveErrorRate C v (dadDecisionRule C (by decide : 0 < 2) dec
            (dadCalibratedThreshold 58 2 v εFA)) ≤ εIE := by
  intro v εFA εMD εIE
  let CStar : BPSKCodebook 58 2 :=
    BPSKCodebook.ofBinary (fun (m : Fin 2) _ ↦ m.val == 0)
  have hM2 : 0 < 2 := by decide
  have hn58 : (58 : ℕ) ≠ 0 := by decide
  have hv : v ≠ 0 := one_ne_zero
  have hsqrt58_pos : 0 < √(58 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h3_lt : (3 : ℝ) < 29 / √(58 : ℝ) := by
    rw [lt_div_iff₀ hsqrt58_pos]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 58)]
  have hq29 : qFunc (29 / √(58 : ℝ)) < 1 / 6 := by
    have hlt := qFunc_lt_inv_two_mul (by positivity : (0 : ℝ) < 29 / √(58 : ℝ))
    have hinv : 1 / (2 * (29 / √(58 : ℝ))) < 1 / 6 := by
      rw [one_div_lt_one_div (by positivity) (by norm_num)]
      linarith
    exact hlt.trans hinv
  have hFA_Ioo : εFA ∈ Ioo 0 1 :=
    ⟨mul_pos (by norm_num) (PaperLib.InformationTheory.qFunc_pos _), by linarith⟩
  have hMD_Ioo : εMD ∈ Ioo 0 1 := ⟨PaperLib.InformationTheory.qFunc_pos _, by linarith⟩
  have hIE_Ioo : εIE ∈ Ioo 0 1 := ⟨by norm_num [εIE], by norm_num [εIE]⟩
  have hFA_div : εFA / ((2 : ℕ) : ℝ) ∈ Ioo 0 1 := by
    have heq : εFA / ((2 : ℕ) : ℝ) = qFunc (29 / √(58 : ℝ)) := by simp [εFA]
    rw [heq]
    exact PaperLib.InformationTheory.qFunc_mem_Ioo _
  have hM_det : 2 ≤ dadMaxDetectableCodeSize 58 v εFA εMD := by
    rw [dadMaxDetectableCodeSize_def]
    have h1 : qFuncInv (1 - εMD) = -(29 / √(58 : ℝ)) := by
      rw [qFuncInv, PaperLib.InformationTheory.qInv_one_sub hMD_Ioo,
        show PaperLib.InformationTheory.qInv εMD = 29 / √(58 : ℝ) from
          PaperLib.InformationTheory.qInv_qFunc _]
    have h2 : qFuncInv (1 - εMD) + √(((58 : ℕ) : ℝ) / (v : ℝ)) = 29 / √(58 : ℝ) := by
      rw [h1]
      simp only [Nat.cast_ofNat, v, sectionIVVariance, NNReal.coe_one, div_one]
      have hsq : √(58 : ℝ) * √(58 : ℝ) = 58 := Real.mul_self_sqrt (by norm_num)
      field_simp [hsqrt58_pos.ne']
      linarith
    rw [h2]
    have hq_ne : qFunc (29 / √(58 : ℝ)) ≠ 0 := PaperLib.InformationTheory.qFunc_ne_zero _
    have hdiv : εFA / qFunc (29 / √(58 : ℝ)) = 2 := by
      simp only [εFA]
      exact mul_div_cancel_right₀ 2 hq_ne
    rw [hdiv]
    exact Nat.le_floor (by norm_num)
  let decStar := maxCorrDecoder CStar hM2
  have hmeasStar : ∀ m : Fin 2, MeasurableSet {y | decStar y = m} :=
    measurableSet_maxCorrDecoder_eq CStar hM2
  have hinjStar : Function.Injective CStar.codewords := by
    intro m₁ m₂ h
    have h0 := congr_fun h ⟨0, by decide⟩
    fin_cases m₁ <;> fin_cases m₂
    · rfl
    · simp [CStar, BPSKCodebook.ofBinary_codewords, bpskModulate_apply] at h0; norm_num at h0
    · simp [CStar, BPSKCodebook.ofBinary_codewords, bpskModulate_apply] at h0; norm_num at h0
    · rfl
  have hcw_le : syncCodewordErrorRate CStar v decStar ≤ dadResidualErrorBudget 58 2 v εFA εIE := by
    have hneg_cw : CStar.codewords 1 = -CStar.codewords 0 := by
      ext i; simp [CStar, BPSKCodebook.ofBinary_codewords, bpskModulate_apply]
    have herr_each : ∀ m : Fin 2,
        (awgnLaw (CStar.codewords m) v).real {y | decStar y ≠ m} ≤ qFunc (√(58 : ℝ)) := fun m ↦ by
      have hsub : {y : Fin 58 → ℝ | decStar y ≠ m} ⊆ {y | CStar.codewords m ⬝ᵥ y ≤ 0} := by
        intro y hy
        have hML : ∀ m' : Fin 2, CStar.codewords m' ⬝ᵥ y ≤ CStar.codewords (decStar y) ⬝ᵥ y :=
          (isMaxCorrDecoder_def CStar decStar).mp (isMaxCorrDecoder_maxCorrDecoder CStar hM2) y
        have hopp : CStar.codewords (decStar y) = -CStar.codewords m := by
          have hne : decStar y ≠ m := hy
          fin_cases m
          · revert hne
            generalize decStar y = d
            fin_cases d
            · intro h; exact (h rfl).elim
            · intro _; exact hneg_cw
          · revert hne
            generalize decStar y = d
            fin_cases d
            · intro _; simp [hneg_cw]
            · intro h; exact (h rfl).elim
        have hle := hML m
        rw [hopp, neg_dotProduct] at hle
        change CStar.codewords m ⬝ᵥ y ≤ 0
        linarith
      refine (measureReal_mono hsub).trans ?_
      rw [measureReal_dotProduct_le_self (CStar.isBPSK m) hn58 hv 0]
      have harg : (0 - ((58 : ℕ) : ℝ)) / √(((58 : ℕ) : ℝ) * (v : ℝ)) = -√(58 : ℝ) := by
        simp only [Nat.cast_ofNat, v, sectionIVVariance, NNReal.coe_one, mul_one, zero_sub]
        rw [neg_div, Real.div_sqrt]
      rw [harg, qFunc, PaperLib.InformationTheory.qFunc_neg]
      linarith
    have hsync : syncCodewordErrorRate CStar v decStar ≤ qFunc (√(58 : ℝ)) := by
      rw [syncCodewordErrorRate_def]
      have hsum_le : ∑ m : Fin 2, (awgnLaw (CStar.codewords m) v).real {y | decStar y ≠ m} ≤
          2 * qFunc (√(58 : ℝ)) := by
        calc ∑ m : Fin 2, (awgnLaw (CStar.codewords m) v).real {y | decStar y ≠ m}
            ≤ ∑ _m : Fin 2, qFunc (√(58 : ℝ)) := Finset.sum_le_sum fun m _ ↦ herr_each m
          _ = 2 * qFunc (√(58 : ℝ)) := by simp
      linarith
    have hq58_le : qFunc (√(58 : ℝ)) ≤ qFunc (29 / √(58 : ℝ)) := by
      refine PaperLib.InformationTheory.antitone_qFunc ?_
      rw [div_le_iff₀ hsqrt58_pos]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 58)]
    have hbudget : dadResidualErrorBudget 58 2 v εFA εIE = 1 / 2 - qFunc (29 / √(58 : ℝ)) := by
      rw [dadResidualErrorBudget_def]
      have h1 : qFuncInv (εFA / ((2 : ℕ) : ℝ)) = 29 / √(58 : ℝ) := by
        have heq : εFA / ((2 : ℕ) : ℝ) = qFunc (29 / √(58 : ℝ)) := by simp [εFA]
        rw [heq]
        exact PaperLib.InformationTheory.qInv_qFunc _
      rw [h1]
      have harg : 29 / √(58 : ℝ) - √(((58 : ℕ) : ℝ) / (v : ℝ)) = -(29 / √(58 : ℝ)) := by
        simp only [Nat.cast_ofNat, v, sectionIVVariance, NNReal.coe_one, div_one]
        have hsq : √(58 : ℝ) * √(58 : ℝ) = 58 := Real.mul_self_sqrt (by norm_num)
        field_simp [hsqrt58_pos.ne']
        linarith
      rw [harg, qFunc, PaperLib.InformationTheory.qFunc_neg]
      simp only [εIE]
      ring
    rw [hbudget]
    linarith
  obtain ⟨C, dec, hmeas, hinj, hPFA, hPMD, hPIE⟩ :=
    exists_dad_achievable_of_codeSize_le_min CStar hM2 hn58 hv decStar hmeasStar hFA_div hMD_Ioo
      (le_min hM_det (le_refl 2)) hcw_le
  exact ⟨hFA_Ioo, hMD_Ioo, hIE_Ioo, C, dec, hmeas, hinj hinjStar, hPFA, hPMD, hPIE⟩

end Papers.arxiv_2409_01119
