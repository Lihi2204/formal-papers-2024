module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Safi, Mohammad Taghi Dabiri, Julian
   Cheng, Iman Tavakkolnia, Harald Haas, "CubeSat-Enabled Free-Space Optics: Joint Data
   Communication and Fine Beam Tracking", arXiv:2406.18598 (v1),
   https://arxiv.org/abs/2406.18598v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18598.ChannelModel

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2406_18598.IdealDetection

/-!
# Blind Sequence ML, Equal Gain Combining, and GLRT Data Detection

Formalizes Sections III.B, III.C, and the generalized likelihood ratio test (GLRT) sequence
detection and channel estimation analysis in Section III.D of Safi, Dabiri, Cheng, Tavakkolnia,
and Haas (`arXiv:2406.18598v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_18598.blindSymbolPdf` & `blindSequenceLikelihood`: three-fold blind
  marginal symbol density (Eq. (35)) and sequence ML metric (Eqs. (33)–(34)).
- `Papers.arxiv_2406_18598.egcTotalPhotocurrent`, `egcTotalGain`, `egcTotalVariance`,
  `egcTotalVariance_eq`, `egcCondBer`, `egcCondBer_eq_avg_error_prob`,
  `egcOptimalThresholdExact`, `egcThresholdPaper`, `hasDerivAt_egcCondBer`,
  `hasDerivAt_egcCondBer_zero_iff`: EGC combined photocurrent (Eq. (36)), variance sum,
  conditional BER (Eq. (39)) derived from the EGC decision rule (Eq. (38)), exact
  derivative with respect to threshold, and unique positive stationary threshold.
- `Papers.arxiv_2406_18598.glrtJointLikelihood`, `glrtOneSlotObj`, `glrtSufficientStatR`,
  `glrtOptimalChannelEst`, `neg_two_mul_log_glrtJointLikelihood`, `glrt_joint_ml_iff_nll`,
  `glrt_channel_ml_iff`, `glrt_radicand_pos`, `glrt_optimal_variance_pos`,
  `hasDerivAt_glrtOneSlotObj`, `glrtOptimalChannelEst_isGlobalMin`,
  `glrt_joint_likelihood_le_optimal`, `glrtConcentratedObj`, `glrtConcentratedObjPaperTypo`,
  `glrt_concentrated_obj_eq`, `glrt_concentrated_ml_iff`, `rankOrderedCandidate`,
  `onesCount_rankOrderedCandidate`: GLRT joint likelihood (Eq. (41)), `-2 log` NLL bridge
  (Eq. (41) ↔ Eq. (42) ↔ Eq. (43)), closed-form channel estimator (Eq. (44)),
  proof of global minimality on the positive-variance domain, concentrated sequence objective
  (Eq. (45)), and rank-ordered `L`-candidate construction.

## Source correspondence

- `CubeSat_data_detection.tex` (`arXiv:2406.18598v1`), Section III.B (Eqs. (33), (34), (35)),
  Section III.C (Eqs. (36), (37), (38), (39), (40)), and Section III.D (Eqs. (41), (42), (43),
  (44), (45), and lines 768–769).

## Formalization Notes

- Eq. (40) (line 667): the inner radical of `h_{th,EGC}` writes `+ 2 σ_s^2 h_t ln(...)`
  instead of `+ σ_s^2 h_t ln(...)` (counterexample `erratum_k7_counterexample` in
  `BeamTracking.lean`).
- Eq. (45) (lines 746 and 758): the second term omits the outer sum over `(i, j)` while
  multiplying by `N_a^2`, and the inner radical in the fourth term writes `μ σ_0^4 / σ_s^4 +
  μ R_{ij}` instead of `μ^2 σ_0^4 / σ_s^4 + μ^2 R_{ij}` (counterexample
  `erratum_d5_counterexample` in `BeamTracking.lean`).
-/

namespace Papers.arxiv_2406_18598

open MeasureTheory ProbabilityTheory Real Finset

public section

/-! ### Blind Sequence ML Detection Without CSI (Section III.B) -/

/-- Marginal symbol likelihood `p(r_{ij}[k] | s[k])` obtained by integrating over `h_1`, `θ_x`,
and `θ_y` on `(0, ∞)` (Eq. (35)). -/
noncomputable def blindSymbolPdf (N_a : ℕ) (w_a w_f σ_I f_c μ σ_s_sq σ_0_sq : ℝ)
    (f_h1 f_θx f_θy : ℝ → ℝ) (i j : ℕ) (s_k r_ijk : ℝ) : ℝ :=
  ∫ θ_y in Set.Ioi (0 : ℝ),
    ∫ θ_x in Set.Ioi (0 : ℝ),
      ∫ h_1 in Set.Ioi (0 : ℝ),
        conditionalSignalPdf μ σ_s_sq σ_0_sq
            (apdGain h_1 (apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y i j)) s_k r_ijk *
          f_h1 h_1 * f_θx θ_x * f_θy θ_y

theorem blindSymbolPdf_def (N_a : ℕ) (w_a w_f σ_I f_c μ σ_s_sq σ_0_sq : ℝ)
    (f_h1 f_θx f_θy : ℝ → ℝ) (i j : ℕ) (s_k r_ijk : ℝ) :
    blindSymbolPdf N_a w_a w_f σ_I f_c μ σ_s_sq σ_0_sq f_h1 f_θx f_θy i j s_k r_ijk =
      ∫ θ_y in Set.Ioi (0 : ℝ),
        ∫ θ_x in Set.Ioi (0 : ℝ),
          ∫ h_1 in Set.Ioi (0 : ℝ),
            conditionalSignalPdf μ σ_s_sq σ_0_sq
                (apdGain h_1 (apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y i j)) s_k r_ijk *
              f_h1 h_1 * f_θx θ_x * f_θy θ_y := by
  unfold blindSymbolPdf; rfl

/-- Joint blind sequence likelihood across all `N_a × N_a` APDs and `L` time slots
(Eqs. (33)–(34)). -/
noncomputable def blindSequenceLikelihood {L : ℕ} (N_a : ℕ) (w_a w_f σ_I f_c μ σ_s_sq σ_0_sq : ℝ)
    (f_h1 f_θx f_θy : ℝ → ℝ) (r : Fin N_a → Fin N_a → Fin L → ℝ) (s : Fin L → ℝ) : ℝ :=
  ∏ i : Fin N_a, ∏ j : Fin N_a, ∏ k : Fin L,
    blindSymbolPdf N_a w_a w_f σ_I f_c μ σ_s_sq σ_0_sq f_h1 f_θx f_θy
      (i.val + 1) (j.val + 1) (s k) (r i j k)

theorem blindSequenceLikelihood_def {L : ℕ} (N_a : ℕ) (w_a w_f σ_I f_c μ σ_s_sq σ_0_sq : ℝ)
    (f_h1 f_θx f_θy : ℝ → ℝ) (r : Fin N_a → Fin N_a → Fin L → ℝ) (s : Fin L → ℝ) :
    blindSequenceLikelihood N_a w_a w_f σ_I f_c μ σ_s_sq σ_0_sq f_h1 f_θx f_θy r s =
      ∏ i : Fin N_a, ∏ j : Fin N_a, ∏ k : Fin L,
        blindSymbolPdf N_a w_a w_f σ_I f_c μ σ_s_sq σ_0_sq f_h1 f_θx f_θy
          (i.val + 1) (j.val + 1) (s k) (r i j k) := by
  unfold blindSequenceLikelihood; rfl

/-! ### Equal Gain Combining and Optimal Threshold (Section III.C) -/

/-- Total EGC photocurrent `r[k] = ∑_{i,j} r_{ij}[k]` across the `N_a × N_a` array
(Eq. (36)). -/
def egcTotalPhotocurrent {N_a : ℕ} (r_k : Fin N_a → Fin N_a → ℝ) : ℝ :=
  ∑ i : Fin N_a, ∑ j : Fin N_a, r_k i j

theorem egcTotalPhotocurrent_def {N_a : ℕ} (r_k : Fin N_a → Fin N_a → ℝ) :
    egcTotalPhotocurrent r_k = ∑ i : Fin N_a, ∑ j : Fin N_a, r_k i j := by
  unfold egcTotalPhotocurrent; rfl

/-- Total EGC channel gain `h_t = ∑_{i,j} h_{ij}` (Eq. (37)). -/
def egcTotalGain {N_a : ℕ} (h : Fin N_a → Fin N_a → ℝ) : ℝ :=
  ∑ i : Fin N_a, ∑ j : Fin N_a, h i j

theorem egcTotalGain_def {N_a : ℕ} (h : Fin N_a → Fin N_a → ℝ) :
    egcTotalGain h = ∑ i : Fin N_a, ∑ j : Fin N_a, h i j := by
  unfold egcTotalGain; rfl

/-- Total EGC noise variance `σ_k^2 = σ_s^2 h_t s[k] + N_a^2 σ_0^2`. -/
def egcTotalVariance (N_a : ℕ) (σ_s_sq σ_0_sq h_t s_k : ℝ) : ℝ :=
  σ_s_sq * h_t * s_k + (N_a : ℝ) ^ 2 * σ_0_sq

theorem egcTotalVariance_def (N_a : ℕ) (σ_s_sq σ_0_sq h_t s_k : ℝ) :
    egcTotalVariance N_a σ_s_sq σ_0_sq h_t s_k = σ_s_sq * h_t * s_k + (N_a : ℝ) ^ 2 * σ_0_sq := by
  unfold egcTotalVariance; rfl

/-- Decomposition `r[k] = μ s[k] h_t + n[k]` of the EGC combined photocurrent (Eq. (36)). -/
theorem egcTotalPhotocurrent_eq {N_a : ℕ} (h n_k : Fin N_a → Fin N_a → ℝ) (μ s_k : ℝ) :
    egcTotalPhotocurrent (fun i j ↦ receivedPhotocurrent (h i j) μ s_k (n_k i j)) =
      μ * s_k * egcTotalGain h + egcTotalPhotocurrent n_k := by
  rw [egcTotalPhotocurrent_def, egcTotalGain_def, egcTotalPhotocurrent_def]
  simp only [receivedPhotocurrent_def, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Sum of per-APD shot and dark noise variances equals `egcTotalVariance` (Eq. (37),
line 646). -/
theorem egcTotalVariance_eq {N_a : ℕ} (σ_s_sq σ_0_sq : ℝ)
    (h : Fin N_a → Fin N_a → ℝ) (s_k : ℝ) :
    ∑ i : Fin N_a, ∑ j : Fin N_a, symbolNoiseVar σ_s_sq σ_0_sq (h i j) s_k =
      egcTotalVariance N_a σ_s_sq σ_0_sq (egcTotalGain h) s_k := by
  simp only [symbolNoiseVar_def, egcTotalVariance_def, egcTotalGain_def,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hsum : (∑ i : Fin N_a, ∑ j : Fin N_a, σ_s_sq * h i j * s_k) =
      σ_s_sq * (∑ i : Fin N_a, ∑ j : Fin N_a, h i j) * s_k := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [hsum]
  ring

/-- Conditional EGC bit-error rate `P_{e|h_t}^{EGC}` as a function of threshold `h_th`
(Eq. (39)). -/
noncomputable def egcCondBer (N_a : ℕ) (μ σ_s_sq σ_0 h_t h_th : ℝ) : ℝ :=
  (1 / 2) * gaussianQ ((μ * h_t - h_th) / Real.sqrt ((N_a : ℝ) ^ 2 * σ_0 ^ 2 + σ_s_sq * h_t)) +
    (1 / 2) * gaussianQ (h_th / ((N_a : ℝ) * σ_0))

theorem egcCondBer_def (N_a : ℕ) (μ σ_s_sq σ_0 h_t h_th : ℝ) :
    egcCondBer N_a μ σ_s_sq σ_0 h_t h_th =
      (1 / 2) * gaussianQ ((μ * h_t - h_th) / Real.sqrt ((N_a : ℝ) ^ 2 * σ_0 ^ 2 + σ_s_sq * h_t)) +
        (1 / 2) * gaussianQ (h_th / ((N_a : ℝ) * σ_0)) := by
  unfold egcCondBer; rfl

/-- Under bit-`1` reception (`s[k] = 1`), the EGC error event `r[k] < h_th` from Eq. (38)
and Eq. (36) is equivalent to `n[k] + (μ h_t - h_th) < 0`. -/
theorem egc_err10_event_iff {N_a : ℕ} (h n_k : Fin N_a → Fin N_a → ℝ) (μ h_th : ℝ) :
    egcTotalPhotocurrent (fun i j ↦ receivedPhotocurrent (h i j) μ 1 (n_k i j)) < h_th ↔
      egcTotalPhotocurrent n_k + (μ * egcTotalGain h - h_th) < 0 := by
  rw [egcTotalPhotocurrent_eq, mul_one]
  constructor <;> intro hlt <;> linarith

/-- Under bit-`0` reception (`s[k] = 0`), the EGC error event `r[k] > h_th` from Eq. (38)
and Eq. (36) is equivalent to `n[k] - h_th > 0`. -/
theorem egc_err01_event_iff {N_a : ℕ} (h n_k : Fin N_a → Fin N_a → ℝ) (μ h_th : ℝ) :
    egcTotalPhotocurrent (fun i j ↦ receivedPhotocurrent (h i j) μ 0 (n_k i j)) > h_th ↔
      egcTotalPhotocurrent n_k - h_th > 0 := by
  rw [egcTotalPhotocurrent_eq, mul_zero, zero_mul, zero_add]
  constructor <;> intro hgt <;> linarith

/-- Conditional bit-`1` EGC error probability derived from Eq. (38) under
`n[k] ~ N(0, N_a^2 σ_0^2 + σ_s^2 h_t)`. -/
theorem egcCondErr10_eq_gaussianQ {N_a : ℕ} {μ σ_s_sq σ_0 h_t : ℝ}
    (hNa : 1 ≤ N_a) (hσ0 : 0 < σ_0) (hσs : 0 ≤ σ_s_sq) (hht : 0 ≤ h_t) (h_th : ℝ) :
    (gaussianReal 0 (Real.toNNReal (egcTotalVariance N_a σ_s_sq (σ_0 ^ 2) h_t 1))).real
        {n | μ * h_t + n < h_th} =
      gaussianQ
        ((μ * h_t - h_th) / Real.sqrt ((N_a : ℝ) ^ 2 * σ_0 ^ 2 + σ_s_sq * h_t)) := by
  have hNa_pos : (0 : ℝ) < N_a := Nat.cast_pos.mpr hNa
  have hvar_eq :
      egcTotalVariance N_a σ_s_sq (σ_0 ^ 2) h_t 1 =
        (N_a : ℝ) ^ 2 * σ_0 ^ 2 + σ_s_sq * h_t := by
    rw [egcTotalVariance_def]; ring
  have hvar_pos : 0 < egcTotalVariance N_a σ_s_sq (σ_0 ^ 2) h_t 1 := by
    rw [hvar_eq]
    have h1 : 0 < (N_a : ℝ) ^ 2 * σ_0 ^ 2 := by positivity
    have h2 : 0 ≤ σ_s_sq * h_t := mul_nonneg hσs hht
    linarith
  have hv_pos : 0 < Real.toNNReal (egcTotalVariance N_a σ_s_sq (σ_0 ^ 2) h_t 1) :=
    Real.toNNReal_pos.mpr hvar_pos
  have hset : {n : ℝ | μ * h_t + n < h_th} = {n : ℝ | n + (μ * h_t - h_th) < 0} := by
    ext n; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset, gaussianReal_add_lt_zero_eq_gaussianQ hv_pos,
    Real.coe_toNNReal _ hvar_pos.le, hvar_eq]

/-- Conditional bit-`0` EGC error probability derived from Eq. (38) under
`n[k] ~ N(0, N_a^2 σ_0^2)`. -/
theorem egcCondErr01_eq_gaussianQ {N_a : ℕ} {σ_s_sq σ_0 h_t : ℝ}
    (hNa : 1 ≤ N_a) (hσ0 : 0 < σ_0) (h_th : ℝ) :
    (gaussianReal 0 (Real.toNNReal (egcTotalVariance N_a σ_s_sq (σ_0 ^ 2) h_t 0))).real
        {n | n > h_th} =
      gaussianQ (h_th / ((N_a : ℝ) * σ_0)) := by
  have hNa_pos : (0 : ℝ) < N_a := Nat.cast_pos.mpr hNa
  have hvar_eq :
      egcTotalVariance N_a σ_s_sq (σ_0 ^ 2) h_t 0 = ((N_a : ℝ) * σ_0) ^ 2 := by
    rw [egcTotalVariance_def]; ring
  have hvar_pos : 0 < egcTotalVariance N_a σ_s_sq (σ_0 ^ 2) h_t 0 := by
    rw [hvar_eq]; positivity
  have hv_pos : 0 < Real.toNNReal (egcTotalVariance N_a σ_s_sq (σ_0 ^ 2) h_t 0) :=
    Real.toNNReal_pos.mpr hvar_pos
  have hset : {n : ℝ | n > h_th} = {n : ℝ | n - h_th > 0} := by
    ext n; simp only [Set.mem_ofPred_eq, gt_iff_lt, sub_pos]
  rw [hset, gaussianReal_sub_gt_zero_eq_gaussianQ hv_pos,
    Real.coe_toNNReal _ hvar_pos.le, hvar_eq, Real.sqrt_sq (mul_pos hNa_pos hσ0).le]

/-- Derivation of the conditional EGC BER formula `egcCondBer` (Eq. (39)) from the EGC
decision rule (Eq. (38)) and equal prior probabilities `p_0 = p_1 = 1/2`. -/
theorem egcCondBer_eq_avg_error_prob {N_a : ℕ} {μ σ_s_sq σ_0 h_t : ℝ}
    (hNa : 1 ≤ N_a) (hσ0 : 0 < σ_0) (hσs : 0 ≤ σ_s_sq) (hht : 0 ≤ h_t) (h_th : ℝ) :
    (1 / 2) *
        (gaussianReal 0 (Real.toNNReal (egcTotalVariance N_a σ_s_sq (σ_0 ^ 2) h_t 1))).real
          {n | μ * h_t + n < h_th} +
      (1 / 2) *
        (gaussianReal 0 (Real.toNNReal (egcTotalVariance N_a σ_s_sq (σ_0 ^ 2) h_t 0))).real
          {n | n > h_th} =
      egcCondBer N_a μ σ_s_sq σ_0 h_t h_th := by
  rw [egcCondErr10_eq_gaussianQ hNa hσ0 hσs hht h_th,
    egcCondErr01_eq_gaussianQ hNa hσ0 h_th, egcCondBer_def]

/-- Exact stationary EGC detection threshold solving `∂P_{e|h_t}^{EGC}/∂h_th = 0` on `h_th ≥ 0`. -/
noncomputable def egcOptimalThresholdExact (N_a : ℕ) (μ σ_s_sq σ_0 h_t : ℝ) : ℝ :=
  (-μ * h_t * (N_a : ℝ) ^ 2 * σ_0 ^ 2 +
    Real.sqrt (((N_a : ℝ) ^ 2 * σ_0 ^ 2 + σ_s_sq * h_t) * ((N_a : ℝ) ^ 2 * σ_0 ^ 2)) *
      Real.sqrt (μ ^ 2 * h_t ^ 2 +
        σ_s_sq * h_t * Real.log (((N_a : ℝ) ^ 2 * σ_0 ^ 2 + σ_s_sq * h_t) /
          ((N_a : ℝ) ^ 2 * σ_0 ^ 2)))) / (σ_s_sq * h_t)

theorem egcOptimalThresholdExact_def (N_a : ℕ) (μ σ_s_sq σ_0 h_t : ℝ) :
    egcOptimalThresholdExact N_a μ σ_s_sq σ_0 h_t =
      (-μ * h_t * (N_a : ℝ) ^ 2 * σ_0 ^ 2 +
        Real.sqrt (((N_a : ℝ) ^ 2 * σ_0 ^ 2 + σ_s_sq * h_t) * ((N_a : ℝ) ^ 2 * σ_0 ^ 2)) *
          Real.sqrt (μ ^ 2 * h_t ^ 2 +
            σ_s_sq * h_t * Real.log (((N_a : ℝ) ^ 2 * σ_0 ^ 2 + σ_s_sq * h_t) /
              ((N_a : ℝ) ^ 2 * σ_0 ^ 2)))) / (σ_s_sq * h_t) := by
  unfold egcOptimalThresholdExact; rfl

/-- Verbatim printed threshold formula `h_{th,EGC}` from Eq. (40) containing an extra factor of
`2` before `σ_s^2 h_t ln(...)`. -/
noncomputable def egcThresholdPaper (N_a : ℕ) (μ σ_s_sq σ_0 h_t : ℝ) : ℝ :=
  (-μ * h_t * (N_a : ℝ) ^ 2 * σ_0 ^ 2 +
    Real.sqrt (((N_a : ℝ) ^ 2 * σ_0 ^ 2 + σ_s_sq * h_t) * ((N_a : ℝ) ^ 2 * σ_0 ^ 2)) *
      Real.sqrt (μ ^ 2 * h_t ^ 2 +
        2 * σ_s_sq * h_t * Real.log (((N_a : ℝ) ^ 2 * σ_0 ^ 2 + σ_s_sq * h_t) /
          ((N_a : ℝ) ^ 2 * σ_0 ^ 2)))) / (σ_s_sq * h_t)

theorem egcThresholdPaper_def (N_a : ℕ) (μ σ_s_sq σ_0 h_t : ℝ) :
    egcThresholdPaper N_a μ σ_s_sq σ_0 h_t =
      (-μ * h_t * (N_a : ℝ) ^ 2 * σ_0 ^ 2 +
        Real.sqrt (((N_a : ℝ) ^ 2 * σ_0 ^ 2 + σ_s_sq * h_t) * ((N_a : ℝ) ^ 2 * σ_0 ^ 2)) *
          Real.sqrt (μ ^ 2 * h_t ^ 2 +
            2 * σ_s_sq * h_t * Real.log (((N_a : ℝ) ^ 2 * σ_0 ^ 2 + σ_s_sq * h_t) /
              ((N_a : ℝ) ^ 2 * σ_0 ^ 2)))) / (σ_s_sq * h_t) := by
  unfold egcThresholdPaper; rfl

/-- Exact derivative of the conditional EGC BER Eq. (39) with respect to `h_th`. -/
theorem hasDerivAt_egcCondBer {N_a : ℕ} {μ σ_s_sq σ_0 h_t : ℝ}
    (hNa : 1 ≤ N_a) (hσ0 : 0 < σ_0) (hσs : 0 < σ_s_sq) (hht : 0 < h_t) (h_th : ℝ) :
    HasDerivAt (egcCondBer N_a μ σ_s_sq σ_0 h_t)
      ((1 / (2 * Real.sqrt ((N_a : ℝ) ^ 2 * σ_0 ^ 2 + σ_s_sq * h_t))) *
          gaussianPDFReal 0 1
            ((μ * h_t - h_th) / Real.sqrt ((N_a : ℝ) ^ 2 * σ_0 ^ 2 + σ_s_sq * h_t)) -
        (1 / (2 * ((N_a : ℝ) * σ_0))) *
          gaussianPDFReal 0 1 (h_th / ((N_a : ℝ) * σ_0))) h_th := by
  have hNa_pos : (0 : ℝ) < (N_a : ℝ) := Nat.cast_pos.mpr (by omega)
  set s0 : ℝ := (N_a : ℝ) * σ_0
  set s1 : ℝ := Real.sqrt ((N_a : ℝ) ^ 2 * σ_0 ^ 2 + σ_s_sq * h_t)
  have hs0_pos : 0 < s0 := mul_pos hNa_pos hσ0
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr (by positivity)
  have hd1_arg : HasDerivAt (fun x : ℝ ↦ (μ * h_t - x) / s1) (-1 / s1) h_th := by
    have hnum : HasDerivAt (fun x : ℝ ↦ μ * h_t - x) (-1) h_th := by
      simpa using (hasDerivAt_id h_th).const_sub (μ * h_t)
    simpa [neg_div] using hnum.div_const s1
  have hd1 : HasDerivAt (fun x : ℝ ↦ (1 / 2) * gaussianQ ((μ * h_t - x) / s1))
      ((1 / (2 * s1)) * gaussianPDFReal 0 1 ((μ * h_t - h_th) / s1)) h_th := by
    refine (((hasDerivAt_gaussianQ ((μ * h_t - h_th) / s1)).comp h_th hd1_arg).const_mul
      (1 / 2)).congr_deriv ?_
    field_simp [hs1_pos.ne']
  have hd2_arg : HasDerivAt (fun x : ℝ ↦ x / s0) (1 / s0) h_th := by
    simpa using (hasDerivAt_id h_th).div_const s0
  have hd2 : HasDerivAt (fun x : ℝ ↦ (1 / 2) * gaussianQ (x / s0))
      (-((1 / (2 * s0)) * gaussianPDFReal 0 1 (h_th / s0))) h_th := by
    refine (((hasDerivAt_gaussianQ (h_th / s0)).comp h_th hd2_arg).const_mul
      (1 / 2)).congr_deriv ?_
    field_simp [hs0_pos.ne']
  rw [funext (egcCondBer_def N_a μ σ_s_sq σ_0 h_t)]
  simpa [sub_eq_add_neg] using hd1.fun_add hd2

/-- On `0 ≤ h_th`, the threshold derivative of `egcCondBer` vanishes if and only if `h_th` equals
`egcOptimalThresholdExact`. -/
theorem hasDerivAt_egcCondBer_zero_iff {N_a : ℕ} {μ σ_s_sq σ_0 h_t h_th : ℝ}
    (hNa : 1 ≤ N_a) (hμ : 0 < μ) (hσ0 : 0 < σ_0) (hσs : 0 < σ_s_sq) (hht : 0 < h_t)
    (hth : 0 ≤ h_th) :
    deriv (egcCondBer N_a μ σ_s_sq σ_0 h_t) h_th = 0 ↔
      h_th = egcOptimalThresholdExact N_a μ σ_s_sq σ_0 h_t := by
  have hNa_pos : (0 : ℝ) < (N_a : ℝ) := Nat.cast_pos.mpr (by omega)
  set A : ℝ := (N_a : ℝ) ^ 2 * σ_0 ^ 2
  set B : ℝ := A + σ_s_sq * h_t
  set s0 : ℝ := (N_a : ℝ) * σ_0
  set s1 : ℝ := Real.sqrt B
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have hs0_pos : 0 < s0 := mul_pos hNa_pos hσ0
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr hB_pos
  have hs0_sq : s0 ^ 2 = A := by dsimp [s0, A]; ring
  have hs1_sq : s1 ^ 2 = B := Real.sq_sqrt hB_pos.le
  rw [(hasDerivAt_egcCondBer hNa hσ0 hσs hht h_th).deriv, egcOptimalThresholdExact_def]
  rw [sub_eq_zero, gaussianPDFReal_def]
  dsimp only
  simp only [sub_zero, NNReal.coe_one, mul_one]
  have hc_pos : (0 : ℝ) < 1 / (2 * Real.sqrt (2 * Real.pi)) := by positivity
  have hstep1 :
      (1 / (2 * s1)) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((μ * h_t - h_th) / s1) ^ 2 / 2)) =
        (1 / (2 * s0)) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(h_th / s0) ^ 2 / 2)) ↔
      s0 * Real.exp (-((μ * h_t - h_th) / s1) ^ 2 / 2) =
        s1 * Real.exp (-(h_th / s0) ^ 2 / 2) := by
    have hrew1 :
        (1 / (2 * s1)) * ((Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-((μ * h_t - h_th) / s1) ^ 2 / 2)) =
        (1 / (2 * Real.sqrt (2 * Real.pi))) *
          (Real.exp (-((μ * h_t - h_th) / s1) ^ 2 / 2) / s1) := by ring
    have hrew2 :
        (1 / (2 * s0)) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(h_th / s0) ^ 2 / 2)) =
        (1 / (2 * Real.sqrt (2 * Real.pi))) * (Real.exp (-(h_th / s0) ^ 2 / 2) / s0) := by ring
    rw [hrew1, hrew2, mul_right_inj' hc_pos.ne', div_eq_div_iff hs1_pos.ne' hs0_pos.ne',
      mul_comm _ s0, mul_comm _ s1]
  rw [hstep1]
  have hstep2 :
      s0 * Real.exp (-((μ * h_t - h_th) / s1) ^ 2 / 2) = s1 * Real.exp (-(h_th / s0) ^ 2 / 2) ↔
      Real.exp (h_th ^ 2 / (2 * A) - (μ * h_t - h_th) ^ 2 / (2 * B)) = s1 / s0 := by
    rw [mul_comm s0, (div_eq_div_iff (Real.exp_pos _).ne' hs0_pos.ne').symm, ← Real.exp_sub,
      ← hs0_sq, ← hs1_sq]
    field_simp [hs0_pos.ne', hs1_pos.ne']
    ring
  rw [hstep2]
  have hlog_eq : Real.log (s1 / s0) = (1 / 2) * Real.log (B / A) := by
    have hdiv_sq : (s1 / s0) ^ 2 = B / A := by rw [div_pow, hs1_sq, hs0_sq]
    have h2log : (2 : ℝ) * Real.log (s1 / s0) = Real.log (B / A) := by
      rw [← Real.log_rpow (div_pos hs1_pos hs0_pos) 2, Real.rpow_two, hdiv_sq]
    linarith
  have hstep3 :
      Real.exp (h_th ^ 2 / (2 * A) - (μ * h_t - h_th) ^ 2 / (2 * B)) = s1 / s0 ↔
      B * h_th ^ 2 - A * (μ * h_t - h_th) ^ 2 = A * B * Real.log (B / A) := by
    constructor
    · intro he
      have hl := congrArg Real.log he
      rw [Real.log_exp, hlog_eq] at hl
      have hmul := congrArg (fun x ↦ 2 * A * B * x) hl
      calc B * h_th ^ 2 - A * (μ * h_t - h_th) ^ 2
          = 2 * A * B * (h_th ^ 2 / (2 * A) - (μ * h_t - h_th) ^ 2 / (2 * B)) := by
              field_simp [hA_pos.ne', hB_pos.ne']
        _ = 2 * A * B * ((1 / 2) * Real.log (B / A)) := hmul
        _ = A * B * Real.log (B / A) := by ring
    · intro hq
      have hl : h_th ^ 2 / (2 * A) - (μ * h_t - h_th) ^ 2 / (2 * B) = Real.log (s1 / s0) := by
        rw [hlog_eq]
        have hdiv := congrArg (fun x ↦ x / (2 * A * B)) hq
        calc h_th ^ 2 / (2 * A) - (μ * h_t - h_th) ^ 2 / (2 * B)
            = (B * h_th ^ 2 - A * (μ * h_t - h_th) ^ 2) / (2 * A * B) := by
                field_simp [hA_pos.ne', hB_pos.ne']
          _ = A * B * Real.log (B / A) / (2 * A * B) := hdiv
          _ = (1 / 2) * Real.log (B / A) := by field_simp [hA_pos.ne', hB_pos.ne']
      rw [hl, Real.exp_log (div_pos hs1_pos hs0_pos)]
  rw [hstep3]
  have hlog_pos : 0 < Real.log (B / A) :=
    Real.log_pos ((one_lt_div hA_pos).mpr (by dsimp [B]; linarith [mul_pos hσs hht]))
  have hrad_nonneg : 0 ≤ μ ^ 2 * h_t ^ 2 + σ_s_sq * h_t * Real.log (B / A) := by positivity
  have hlhs_pos : 0 < σ_s_sq * h_t * h_th + μ * h_t * A := by
    have : 0 ≤ σ_s_sq * h_t * h_th := by positivity
    have : 0 < μ * h_t * A := by positivity
    linarith
  have hrhs_pos : 0 < Real.sqrt (B * A) *
      Real.sqrt (μ ^ 2 * h_t ^ 2 + σ_s_sq * h_t * Real.log (B / A)) := by positivity
  have hsq_lhs : (σ_s_sq * h_t * h_th + μ * h_t * A) ^ 2 -
      (Real.sqrt (B * A) * Real.sqrt (μ ^ 2 * h_t ^ 2 + σ_s_sq * h_t * Real.log (B / A))) ^ 2 =
      (σ_s_sq * h_t) * (B * h_th ^ 2 - A * (μ * h_t - h_th) ^ 2 - A * B * Real.log (B / A)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hrad_nonneg]
    dsimp [B]
    ring
  constructor
  · intro hq
    have hdiff : (σ_s_sq * h_t * h_th + μ * h_t * A) ^ 2 =
        (Real.sqrt (B * A) *
          Real.sqrt (μ ^ 2 * h_t ^ 2 + σ_s_sq * h_t * Real.log (B / A))) ^ 2 := by
      linear_combination hsq_lhs + (σ_s_sq * h_t) * hq
    have heq : σ_s_sq * h_t * h_th + μ * h_t * A =
        Real.sqrt (B * A) * Real.sqrt (μ ^ 2 * h_t ^ 2 + σ_s_sq * h_t * Real.log (B / A)) := by
      nlinarith
    rw [eq_div_iff (mul_ne_zero hσs.ne' hht.ne')]
    linarith
  · intro hth_eq
    rw [eq_div_iff (mul_ne_zero hσs.ne' hht.ne')] at hth_eq
    have heq : σ_s_sq * h_t * h_th + μ * h_t * A =
        Real.sqrt (B * A) * Real.sqrt (μ ^ 2 * h_t ^ 2 + σ_s_sq * h_t * Real.log (B / A)) := by
      linarith
    have hprod : (σ_s_sq * h_t) *
        (B * h_th ^ 2 - A * (μ * h_t - h_th) ^ 2 - A * B * Real.log (B / A)) = 0 := by
      rw [← hsq_lhs, heq, sub_self]
    rcases mul_eq_zero.mp hprod with h0 | h0
    · exact absurd h0 (mul_ne_zero hσs.ne' hht.ne')
    · linarith

/-! ### Joint GLRT Detection and Closed-Form Channel Estimator (Section III.D) -/

/-- Joint GLRT likelihood `∏_{i,j,k} p(r_{ij}[k] | s[k], h_{ij})` (Eq. (41)). -/
noncomputable def glrtJointLikelihood {N_a L : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h : Fin N_a → Fin N_a → ℝ) (r : Fin N_a → Fin N_a → Fin L → ℝ) (s : Fin L → ℝ) : ℝ :=
  ∏ i : Fin N_a, ∏ j : Fin N_a, ∏ k : Fin L,
    conditionalSignalPdf μ σ_s_sq σ_0_sq (h i j) (s k) (r i j k)

theorem glrtJointLikelihood_def {N_a L : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h : Fin N_a → Fin N_a → ℝ) (r : Fin N_a → Fin N_a → Fin L → ℝ) (s : Fin L → ℝ) :
    glrtJointLikelihood μ σ_s_sq σ_0_sq h r s =
      ∏ i : Fin N_a, ∏ j : Fin N_a, ∏ k : Fin L,
        conditionalSignalPdf μ σ_s_sq σ_0_sq (h i j) (s k) (r i j k) := by
  unfold glrtJointLikelihood; rfl

/-- Single-APD negative log-likelihood objective over active (`s[k] = 1`) slots (Eq. (43)). -/
noncomputable def glrtOneSlotObj {L : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (r : Fin L → ℝ) (s : Fin L → ℝ) (h_ij : ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1),
    (Real.log (σ_s_sq * h_ij + σ_0_sq) + (r k - μ * h_ij) ^ 2 / (σ_s_sq * h_ij + σ_0_sq))

theorem glrtOneSlotObj_def {L : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (r : Fin L → ℝ) (s : Fin L → ℝ) (h_ij : ℝ) :
    glrtOneSlotObj μ σ_s_sq σ_0_sq r s h_ij =
      ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1),
        (Real.log (σ_s_sq * h_ij + σ_0_sq) + (r k - μ * h_ij) ^ 2 / (σ_s_sq * h_ij + σ_0_sq)) := by
  unfold glrtOneSlotObj; rfl

/-- Sufficient statistic `R_{ij}` used in the closed-form GLRT channel estimator (line 731). -/
noncomputable def glrtSufficientStatR {L : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (r : Fin L → ℝ) (s : Fin L → ℝ) : ℝ :=
  (∑ k : Fin L, (2 * μ * σ_0_sq * r k * s k + σ_s_sq * r k ^ 2 * s k)) /
    ((∑ k : Fin L, s k) * μ ^ 2 * σ_s_sq)

theorem glrtSufficientStatR_def {L : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (r : Fin L → ℝ) (s : Fin L → ℝ) :
    glrtSufficientStatR μ σ_s_sq σ_0_sq r s =
      (∑ k : Fin L, (2 * μ * σ_0_sq * r k * s k + σ_s_sq * r k ^ 2 * s k)) /
        ((∑ k : Fin L, s k) * μ ^ 2 * σ_s_sq) := by
  unfold glrtSufficientStatR; rfl

/-- Closed-form GLRT channel estimate `h_{ij}^{opt}` (Eq. (44)). -/
noncomputable def glrtOptimalChannelEst {L : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (r : Fin L → ℝ) (s : Fin L → ℝ) : ℝ :=
  -σ_s_sq / (2 * μ ^ 2) - σ_0_sq / σ_s_sq +
    Real.sqrt (σ_s_sq ^ 2 / (4 * μ ^ 4) + σ_0_sq ^ 2 / σ_s_sq ^ 2 +
      glrtSufficientStatR μ σ_s_sq σ_0_sq r s)

theorem glrtOptimalChannelEst_def {L : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (r : Fin L → ℝ) (s : Fin L → ℝ) :
    glrtOptimalChannelEst μ σ_s_sq σ_0_sq r s =
      -σ_s_sq / (2 * μ ^ 2) - σ_0_sq / σ_s_sq +
        Real.sqrt (σ_s_sq ^ 2 / (4 * μ ^ 4) + σ_0_sq ^ 2 / σ_s_sq ^ 2 +
          glrtSufficientStatR μ σ_s_sq σ_0_sq r s) := by
  unfold glrtOptimalChannelEst; rfl

private lemma binary_sum_eq_filter_sum {L : ℕ} {s : Fin L → ℝ} (hs : ∀ k, s k = 0 ∨ s k = 1)
    (f : Fin L → ℝ) :
    ∑ k : Fin L, s k * f k = ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1), f k := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ s k = 1)]
  have h1 : ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1), s k * f k =
      ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1), f k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [(Finset.mem_filter.mp hk).2, one_mul]
  have h0 : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬s k = 1), s k * f k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne : s k ≠ 1 := (Finset.mem_filter.mp hk).2
    rcases hs k with h0 | h1
    · rw [h0, zero_mul]
    · exact absurd h1 hne
  rw [h1, h0, add_zero]

private lemma binary_ones_eq_card {L : ℕ} {s : Fin L → ℝ} (hs : ∀ k, s k = 0 ∨ s k = 1) :
    ∑ k : Fin L, s k = ((Finset.univ.filter (fun k ↦ s k = 1)).card : ℝ) := by
  have h := binary_sum_eq_filter_sum hs (fun _ ↦ (1 : ℝ))
  simpa using h

private lemma glrt_suffStat_shift_eq {L : ℕ} {μ σ_s_sq σ_0_sq : ℝ}
    (hμ : 0 < μ) (hσs : 0 < σ_s_sq) (r : Fin L → ℝ) {s : Fin L → ℝ}
    (hm : 0 < ∑ k : Fin L, s k) :
    σ_0_sq ^ 2 / σ_s_sq ^ 2 + glrtSufficientStatR μ σ_s_sq σ_0_sq r s =
      (∑ k : Fin L, s k * (μ * σ_0_sq + σ_s_sq * r k) ^ 2) /
        ((∑ k : Fin L, s k) * μ ^ 2 * σ_s_sq ^ 2) := by
  rw [glrtSufficientStatR_def]
  have hden1 : (∑ k : Fin L, s k) * μ ^ 2 * σ_s_sq ≠ 0 := by positivity
  have hden2 : (∑ k : Fin L, s k) * μ ^ 2 * σ_s_sq ^ 2 ≠ 0 := by positivity
  rw [div_add_div _ _ (pow_ne_zero 2 hσs.ne') hden1, div_eq_div_iff (by positivity) hden2]
  have hterm1 : σ_0_sq ^ 2 * ((∑ k : Fin L, s k) * μ ^ 2 * σ_s_sq) =
      ∑ k : Fin L, σ_0_sq ^ 2 * (s k * μ ^ 2 * σ_s_sq) := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  have hterm2 : σ_s_sq ^ 2 * ∑ k : Fin L, (2 * μ * σ_0_sq * r k * s k + σ_s_sq * r k ^ 2 * s k) =
      ∑ k : Fin L, σ_s_sq ^ 2 * (2 * μ * σ_0_sq * r k * s k + σ_s_sq * r k ^ 2 * s k) := by
    rw [Finset.mul_sum]
  have hsum :
      σ_0_sq ^ 2 * ((∑ k : Fin L, s k) * μ ^ 2 * σ_s_sq) +
        σ_s_sq ^ 2 * ∑ k : Fin L, (2 * μ * σ_0_sq * r k * s k + σ_s_sq * r k ^ 2 * s k) =
      ∑ k : Fin L, σ_s_sq * (s k * (μ * σ_0_sq + σ_s_sq * r k) ^ 2) := by
    rw [hterm1, hterm2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum, ← Finset.mul_sum]
  ring

/-- The radicand inside the closed-form GLRT channel estimator Eq. (44) is strictly positive
whenever `m > 0`, `μ > 0`, `σ_s^2 > 0`, and `σ_0^2 > 0`. -/
theorem glrt_radicand_pos {L : ℕ} {μ σ_s_sq σ_0_sq : ℝ}
    (hμ : 0 < μ) (hσs : 0 < σ_s_sq) (hσ0 : 0 < σ_0_sq)
    (r : Fin L → ℝ) {s : Fin L → ℝ} (hs : ∀ k, s k = 0 ∨ s k = 1) (hm : 0 < ∑ k : Fin L, s k) :
    0 < σ_s_sq ^ 2 / (4 * μ ^ 4) + σ_0_sq ^ 2 / σ_s_sq ^ 2 +
      glrtSufficientStatR μ σ_s_sq σ_0_sq r s := by
  have _ := hσ0
  rw [add_assoc, glrt_suffStat_shift_eq hμ hσs r hm]
  have h1 : 0 < σ_s_sq ^ 2 / (4 * μ ^ 4) := by positivity
  have hnum : 0 ≤ ∑ k : Fin L, s k * (μ * σ_0_sq + σ_s_sq * r k) ^ 2 := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rcases hs k with h0 | h1k
    · rw [h0, zero_mul]
    · rw [h1k, one_mul]; exact sq_nonneg _
  have h2 : 0 ≤ (∑ k : Fin L, s k * (μ * σ_0_sq + σ_s_sq * r k) ^ 2) /
      ((∑ k : Fin L, s k) * μ ^ 2 * σ_s_sq ^ 2) :=
    div_nonneg hnum (by positivity)
  linarith

/-- The predicted active-slot noise variance `σ_s^2 h_{ij}^{opt} + σ_0^2` at the closed-form GLRT
channel estimate is strictly positive whenever at least one active slot satisfies
`μ σ_0^2 + σ_s^2 r[k] ≠ 0`. -/
theorem glrt_optimal_variance_pos {L : ℕ} {μ σ_s_sq σ_0_sq : ℝ}
    (hμ : 0 < μ) (hσs : 0 < σ_s_sq) (hσ0 : 0 < σ_0_sq)
    (r : Fin L → ℝ) {s : Fin L → ℝ} (hs : ∀ k, s k = 0 ∨ s k = 1) (hm : 0 < ∑ k : Fin L, s k)
    (h_nondeg : ∃ k, s k = 1 ∧ μ * σ_0_sq + σ_s_sq * r k ≠ 0) :
    0 < σ_s_sq * glrtOptimalChannelEst μ σ_s_sq σ_0_sq r s + σ_0_sq := by
  have _ := hσ0
  rw [glrtOptimalChannelEst_def, add_assoc, glrt_suffStat_shift_eq hμ hσs r hm]
  rcases h_nondeg with ⟨k0, hk0_one, hk0_ne⟩
  have hnum_pos : 0 < ∑ k : Fin L, s k * (μ * σ_0_sq + σ_s_sq * r k) ^ 2 := by
    refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k0, Finset.mem_univ k0, ?_⟩
    · rcases hs k with h0 | h1k
      · rw [h0, zero_mul]
      · rw [h1k, one_mul]; exact sq_nonneg _
    · rw [hk0_one, one_mul]; exact sq_pos_of_ne_zero hk0_ne
  have hshift_pos : 0 < (∑ k : Fin L, s k * (μ * σ_0_sq + σ_s_sq * r k) ^ 2) /
      ((∑ k : Fin L, s k) * μ ^ 2 * σ_s_sq ^ 2) := div_pos hnum_pos (by positivity)
  have hsqrt_gt : σ_s_sq / (2 * μ ^ 2) <
      Real.sqrt (σ_s_sq ^ 2 / (4 * μ ^ 4) +
        (∑ k : Fin L, s k * (μ * σ_0_sq + σ_s_sq * r k) ^ 2) /
          ((∑ k : Fin L, s k) * μ ^ 2 * σ_s_sq ^ 2)) := by
    rw [Real.lt_sqrt (by positivity)]
    have hsq : (σ_s_sq / (2 * μ ^ 2)) ^ 2 = σ_s_sq ^ 2 / (4 * μ ^ 4) := by ring
    linarith
  have hval : σ_s_sq * (-σ_s_sq / (2 * μ ^ 2) - σ_0_sq / σ_s_sq +
      Real.sqrt (σ_s_sq ^ 2 / (4 * μ ^ 4) +
        (∑ k : Fin L, s k * (μ * σ_0_sq + σ_s_sq * r k) ^ 2) /
          ((∑ k : Fin L, s k) * μ ^ 2 * σ_s_sq ^ 2))) + σ_0_sq =
      σ_s_sq * (Real.sqrt (σ_s_sq ^ 2 / (4 * μ ^ 4) +
        (∑ k : Fin L, s k * (μ * σ_0_sq + σ_s_sq * r k) ^ 2) /
          ((∑ k : Fin L, s k) * μ ^ 2 * σ_s_sq ^ 2)) - σ_s_sq / (2 * μ ^ 2)) := by
    field_simp [hσs.ne', hμ.ne']
    ring
  rw [hval]
  exact mul_pos hσs (sub_pos.mpr hsqrt_gt)

/-- Factored derivative of the single-APD GLRT objective Eq. (43) with respect to `h_{ij}` on
the positive-variance domain `σ_s^2 h_{ij} + σ_0^2 > 0`. -/
theorem hasDerivAt_glrtOneSlotObj {L : ℕ} {μ σ_s_sq σ_0_sq : ℝ}
    (hμ : 0 < μ) (hσs : 0 < σ_s_sq)
    (r : Fin L → ℝ) {s : Fin L → ℝ} (hs : ∀ k, s k = 0 ∨ s k = 1) (hm : 0 < ∑ k : Fin L, s k)
    {h_ij : ℝ} (hv : 0 < σ_s_sq * h_ij + σ_0_sq) :
    HasDerivAt (glrtOneSlotObj μ σ_s_sq σ_0_sq r s)
      (((∑ k : Fin L, s k) * μ ^ 2 * σ_s_sq / (σ_s_sq * h_ij + σ_0_sq) ^ 2) *
        ((h_ij + σ_s_sq / (2 * μ ^ 2) + σ_0_sq / σ_s_sq) ^ 2 -
          (σ_s_sq ^ 2 / (4 * μ ^ 4) + σ_0_sq ^ 2 / σ_s_sq ^ 2 +
            glrtSufficientStatR μ σ_s_sq σ_0_sq r s))) h_ij := by
  let S := Finset.univ.filter (fun k ↦ s k = 1)
  have hterm : ∀ k ∈ S, HasDerivAt
      (fun x : ℝ ↦ Real.log (σ_s_sq * x + σ_0_sq) + (r k - μ * x) ^ 2 / (σ_s_sq * x + σ_0_sq))
      ((μ ^ 2 * σ_s_sq * h_ij ^ 2 + (σ_s_sq ^ 2 + 2 * μ ^ 2 * σ_0_sq) * h_ij +
          σ_s_sq * σ_0_sq - (2 * μ * σ_0_sq * r k + σ_s_sq * r k ^ 2)) /
        (σ_s_sq * h_ij + σ_0_sq) ^ 2) h_ij := by
    intro k _
    have hlin : HasDerivAt (fun x : ℝ ↦ σ_s_sq * x + σ_0_sq) σ_s_sq h_ij := by
      simpa using ((hasDerivAt_id h_ij).const_mul σ_s_sq).add_const σ_0_sq
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (σ_s_sq * x + σ_0_sq))
        (σ_s_sq / (σ_s_sq * h_ij + σ_0_sq)) h_ij :=
      hlin.log hv.ne'
    have hnum_lin : HasDerivAt (fun x : ℝ ↦ r k - μ * x) (-μ) h_ij := by
      simpa using ((hasDerivAt_id h_ij).const_mul μ).const_sub (r k)
    have hnum : HasDerivAt (fun x : ℝ ↦ (r k - μ * x) ^ 2) (2 * (r k - μ * h_ij) * (-μ)) h_ij := by
      simpa using hnum_lin.fun_pow 2
    have hquot : HasDerivAt (fun x : ℝ ↦ (r k - μ * x) ^ 2 / (σ_s_sq * x + σ_0_sq))
        ((2 * (r k - μ * h_ij) * (-μ) * (σ_s_sq * h_ij + σ_0_sq) -
            (r k - μ * h_ij) ^ 2 * σ_s_sq) / (σ_s_sq * h_ij + σ_0_sq) ^ 2) h_ij :=
      hnum.div hlin hv.ne'
    refine (hlog.add hquot).congr_deriv ?_
    field_simp [hv.ne']
    ring
  have hsum : HasDerivAt (glrtOneSlotObj μ σ_s_sq σ_0_sq r s)
      (∑ k ∈ S,
        ((μ ^ 2 * σ_s_sq * h_ij ^ 2 + (σ_s_sq ^ 2 + 2 * μ ^ 2 * σ_0_sq) * h_ij +
            σ_s_sq * σ_0_sq - (2 * μ * σ_0_sq * r k + σ_s_sq * r k ^ 2)) /
          (σ_s_sq * h_ij + σ_0_sq) ^ 2)) h_ij := by
    rw [funext (glrtOneSlotObj_def μ σ_s_sq σ_0_sq r s)]
    exact HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  have hcard : ((S.card : ℝ)) = ∑ k : Fin L, s k := (binary_ones_eq_card hs).symm
  have hrsum : ∑ k ∈ S, (2 * μ * σ_0_sq * r k + σ_s_sq * r k ^ 2) =
      ∑ k : Fin L, (2 * μ * σ_0_sq * r k * s k + σ_s_sq * r k ^ 2 * s k) := by
    rw [← binary_sum_eq_filter_sum hs (fun k ↦ 2 * μ * σ_0_sq * r k + σ_s_sq * r k ^ 2)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hrsum,
    glrtSufficientStatR_def]
  field_simp [hv.ne', hμ.ne', hσs.ne', hm.ne']
  ring

/-- Global optimality of the closed-form GLRT channel estimator Eq. (44): `h_{ij}^{opt}`
minimizes `glrtOneSlotObj` over all `h` with `σ_s^2 h + σ_0^2 > 0`. -/
theorem glrtOptimalChannelEst_isGlobalMin {L : ℕ} {μ σ_s_sq σ_0_sq : ℝ}
    (hμ : 0 < μ) (hσs : 0 < σ_s_sq) (hσ0 : 0 < σ_0_sq)
    (r : Fin L → ℝ) {s : Fin L → ℝ} (hs : ∀ k, s k = 0 ∨ s k = 1) (hm : 0 < ∑ k : Fin L, s k)
    (h_nondeg : ∃ k, s k = 1 ∧ μ * σ_0_sq + σ_s_sq * r k ≠ 0)
    {h : ℝ} (hv : 0 < σ_s_sq * h + σ_0_sq) :
    glrtOneSlotObj μ σ_s_sq σ_0_sq r s (glrtOptimalChannelEst μ σ_s_sq σ_0_sq r s) ≤
      glrtOneSlotObj μ σ_s_sq σ_0_sq r s h := by
  set h_opt : ℝ := glrtOptimalChannelEst μ σ_s_sq σ_0_sq r s
  set c : ℝ := -σ_s_sq / (2 * μ ^ 2) - σ_0_sq / σ_s_sq
  set rad : ℝ := σ_s_sq ^ 2 / (4 * μ ^ 4) + σ_0_sq ^ 2 / σ_s_sq ^ 2 +
    glrtSufficientStatR μ σ_s_sq σ_0_sq r s
  set R : ℝ := Real.sqrt rad
  have hrad_pos : 0 < rad := glrt_radicand_pos hμ hσs hσ0 r hs hm
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hrad_pos
  have hR_sq : R ^ 2 = rad := Real.sq_sqrt hrad_pos.le
  have hh_opt_eq : h_opt = c + R := glrtOptimalChannelEst_def μ σ_s_sq σ_0_sq r s
  have hv_opt : 0 < σ_s_sq * h_opt + σ_0_sq :=
    glrt_optimal_variance_pos hμ hσs hσ0 r hs hm h_nondeg
  set h_min : ℝ := -σ_0_sq / σ_s_sq
  have hh_min_lt : ∀ x : ℝ, 0 < σ_s_sq * x + σ_0_sq ↔ h_min < x := by
    intro x
    have hmul : 0 < σ_s_sq * x + σ_0_sq ↔ 0 < σ_s_sq * (x - h_min) := by
      have hid : σ_s_sq * (x - h_min) = σ_s_sq * x + σ_0_sq := by
        dsimp [h_min]; field_simp [hσs.ne']; ring
      rw [hid]
    rw [hmul, mul_pos_iff_of_pos_left hσs, sub_pos]
  have hopt_gt : h_min < h_opt := (hh_min_lt h_opt).mp hv_opt
  have hh_gt : h_min < h := (hh_min_lt h).mp hv
  have hcont : ContinuousOn (glrtOneSlotObj μ σ_s_sq σ_0_sq r s) (Set.Ioi h_min) := by
    intro x hx
    exact (hasDerivAt_glrtOneSlotObj hμ hσs r hs hm
      ((hh_min_lt x).mpr hx)).continuousAt.continuousWithinAt
  have hderiv_sign : ∀ x ∈ Set.Ioi h_min,
      HasDerivAt (glrtOneSlotObj μ σ_s_sq σ_0_sq r s)
        (((∑ k : Fin L, s k) * μ ^ 2 * σ_s_sq / (σ_s_sq * x + σ_0_sq) ^ 2) *
          ((x - (c + R)) * (x - (c - R)))) x := by
    intro x hx
    refine (hasDerivAt_glrtOneSlotObj hμ hσs r hs hm ((hh_min_lt x).mpr hx)).congr_deriv ?_
    congr 1
    have hquad : (x + σ_s_sq / (2 * μ ^ 2) + σ_0_sq / σ_s_sq) ^ 2 - rad =
        (x - (c + R)) * (x - (c - R)) := by
      rw [← hR_sq]
      dsimp only [c]
      ring
    exact hquad
  have hlower_lt : c - R < h_min := by
    have hpos : 0 < σ_s_sq / (2 * μ ^ 2) := by positivity
    have hc_eq : c - R = h_min - σ_s_sq / (2 * μ ^ 2) - R := by
      dsimp only [c, h_min]; ring
    linarith
  have hx_sub_lower_pos : ∀ x ∈ Set.Ioi h_min, 0 < x - (c - R) := by
    intro x hx
    have hx' : h_min < x := hx
    linarith
  rcases le_total h h_opt with hh_le | hopt_le
  · have hanti : AntitoneOn (glrtOneSlotObj μ σ_s_sq σ_0_sq r s) (Set.Ioc h_min h_opt) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc h_min h_opt)
        (hcont.mono Set.Ioc_subset_Ioi_self)
        (fun x hx ↦ by
          rw [interior_Ioc, Set.mem_Ioo] at hx
          exact (hderiv_sign x hx.1).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ ?_)
      rw [interior_Ioc, Set.mem_Ioo] at hx
      have hx_mem : x ∈ Set.Ioi h_min := hx.1
      rw [(hderiv_sign x hx_mem).deriv]
      have hvx := (hh_min_lt x).mpr hx_mem
      have hfac1 : 0 ≤ (∑ k : Fin L, s k) * μ ^ 2 * σ_s_sq / (σ_s_sq * x + σ_0_sq) ^ 2 := by
        positivity
      have hfac2 : (x - (c + R)) * (x - (c - R)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2, hh_opt_eq])
          (hx_sub_lower_pos x hx_mem).le
      exact mul_nonpos_of_nonneg_of_nonpos hfac1 hfac2
    exact hanti ⟨hh_gt, hh_le⟩ ⟨hopt_gt, le_rfl⟩ hh_le
  · have hmono : MonotoneOn (glrtOneSlotObj μ σ_s_sq σ_0_sq r s) (Set.Ici h_opt) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici h_opt)
        (hcont.mono (Set.Ici_subset_Ioi.mpr hopt_gt))
        (fun x hx ↦ by
          rw [interior_Ici, Set.mem_Ioi] at hx
          exact (hderiv_sign x (hopt_gt.trans hx)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ ?_)
      rw [interior_Ici, Set.mem_Ioi] at hx
      have hx_mem : x ∈ Set.Ioi h_min := hopt_gt.trans hx
      rw [(hderiv_sign x hx_mem).deriv]
      have hvx := (hh_min_lt x).mpr hx_mem
      have hfac1 : 0 ≤ (∑ k : Fin L, s k) * μ ^ 2 * σ_s_sq / (σ_s_sq * x + σ_0_sq) ^ 2 := by
        positivity
      have hfac2 : 0 ≤ (x - (c + R)) * (x - (c - R)) :=
        mul_nonneg (by linarith [hx, hh_opt_eq]) (hx_sub_lower_pos x hx_mem).le
      exact mul_nonneg hfac1 hfac2
    exact hmono le_rfl hopt_le hopt_le

/-- Concentrated GLRT sequence detection objective obtained by substituting `h_{ij}^{opt}` into
the joint negative log-likelihood (corrected form of Eq. (45)). -/
noncomputable def glrtConcentratedObj {N_a L : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (r : Fin N_a → Fin N_a → Fin L → ℝ) (s : Fin L → ℝ) : ℝ :=
  let m := ∑ k : Fin L, s k
  (N_a : ℝ) ^ 2 * ((L : ℝ) - m) * Real.log σ_0_sq +
    (∑ i : Fin N_a, ∑ j : Fin N_a,
      ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 0), (r i j k) ^ 2 / σ_0_sq) +
    m * (∑ i : Fin N_a, ∑ j : Fin N_a,
      Real.log (Real.sqrt (σ_s_sq ^ 4 / (4 * μ ^ 4) + σ_0_sq ^ 2 +
        σ_s_sq ^ 2 * glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s) -
        σ_s_sq ^ 2 / (2 * μ ^ 2))) +
    ∑ i : Fin N_a, ∑ j : Fin N_a,
      (1 / (Real.sqrt (σ_s_sq ^ 4 / (4 * μ ^ 4) + σ_0_sq ^ 2 +
        σ_s_sq ^ 2 * glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s) -
        σ_s_sq ^ 2 / (2 * μ ^ 2))) *
      ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1),
        (r i j k + σ_s_sq / (2 * μ) + μ * σ_0_sq / σ_s_sq -
          Real.sqrt (σ_s_sq ^ 2 / (4 * μ ^ 2) + μ ^ 2 * σ_0_sq ^ 2 / σ_s_sq ^ 2 +
            μ ^ 2 * glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s)) ^ 2

theorem glrtConcentratedObj_def {N_a L : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (r : Fin N_a → Fin N_a → Fin L → ℝ) (s : Fin L → ℝ) :
    glrtConcentratedObj μ σ_s_sq σ_0_sq r s =
      let m := ∑ k : Fin L, s k
      (N_a : ℝ) ^ 2 * ((L : ℝ) - m) * Real.log σ_0_sq +
        (∑ i : Fin N_a, ∑ j : Fin N_a,
          ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 0), (r i j k) ^ 2 / σ_0_sq) +
        m * (∑ i : Fin N_a, ∑ j : Fin N_a,
          Real.log (Real.sqrt (σ_s_sq ^ 4 / (4 * μ ^ 4) + σ_0_sq ^ 2 +
            σ_s_sq ^ 2 * glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s) -
            σ_s_sq ^ 2 / (2 * μ ^ 2))) +
        ∑ i : Fin N_a, ∑ j : Fin N_a,
          (1 / (Real.sqrt (σ_s_sq ^ 4 / (4 * μ ^ 4) + σ_0_sq ^ 2 +
            σ_s_sq ^ 2 * glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s) -
            σ_s_sq ^ 2 / (2 * μ ^ 2))) *
          ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1),
            (r i j k + σ_s_sq / (2 * μ) + μ * σ_0_sq / σ_s_sq -
              Real.sqrt (σ_s_sq ^ 2 / (4 * μ ^ 2) + μ ^ 2 * σ_0_sq ^ 2 / σ_s_sq ^ 2 +
                μ ^ 2 * glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s)) ^ 2 := by
  unfold glrtConcentratedObj; rfl

/-- Verbatim printed expression from Eq. (45) containing `N_a^2 ∑_{k''} |r_{ij}[k'']|^2 / σ_0^2`
without summing over `(i, j)` and `μ` instead of `μ^2` in the inner radical. -/
noncomputable def glrtConcentratedObjPaperTypo {N_a L : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (i_0 j_0 : Fin N_a) (r : Fin N_a → Fin N_a → Fin L → ℝ) (s : Fin L → ℝ) : ℝ :=
  let m := ∑ k : Fin L, s k
  (N_a : ℝ) ^ 2 * ((L : ℝ) - m) * Real.log σ_0_sq +
    (N_a : ℝ) ^ 2 * (∑ k ∈ Finset.univ.filter (fun k ↦ s k = 0), (r i_0 j_0 k) ^ 2 / σ_0_sq) +
    m * (∑ i : Fin N_a, ∑ j : Fin N_a,
      Real.log (Real.sqrt (σ_s_sq ^ 4 / (4 * μ ^ 4) + σ_0_sq ^ 2 +
        σ_s_sq ^ 2 * glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s) -
        σ_s_sq ^ 2 / (2 * μ ^ 2))) +
    ∑ i : Fin N_a, ∑ j : Fin N_a,
      (1 / (Real.sqrt (σ_s_sq ^ 4 / (4 * μ ^ 4) + σ_0_sq ^ 2 +
        σ_s_sq ^ 2 * glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s) -
        σ_s_sq ^ 2 / (2 * μ ^ 2))) *
      ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1),
        (r i j k + σ_s_sq / (2 * μ) + μ * σ_0_sq / σ_s_sq -
          Real.sqrt (σ_s_sq ^ 2 / (4 * μ ^ 2) + μ * σ_0_sq ^ 2 / σ_s_sq ^ 2 +
            μ * glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s)) ^ 2

theorem glrtConcentratedObjPaperTypo_def {N_a L : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (i_0 j_0 : Fin N_a) (r : Fin N_a → Fin N_a → Fin L → ℝ) (s : Fin L → ℝ) :
    glrtConcentratedObjPaperTypo μ σ_s_sq σ_0_sq i_0 j_0 r s =
      let m := ∑ k : Fin L, s k
      (N_a : ℝ) ^ 2 * ((L : ℝ) - m) * Real.log σ_0_sq +
        (N_a : ℝ) ^ 2 * (∑ k ∈ Finset.univ.filter (fun k ↦ s k = 0), (r i_0 j_0 k) ^ 2 / σ_0_sq) +
        m * (∑ i : Fin N_a, ∑ j : Fin N_a,
          Real.log (Real.sqrt (σ_s_sq ^ 4 / (4 * μ ^ 4) + σ_0_sq ^ 2 +
            σ_s_sq ^ 2 * glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s) -
            σ_s_sq ^ 2 / (2 * μ ^ 2))) +
        ∑ i : Fin N_a, ∑ j : Fin N_a,
          (1 / (Real.sqrt (σ_s_sq ^ 4 / (4 * μ ^ 4) + σ_0_sq ^ 2 +
            σ_s_sq ^ 2 * glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s) -
            σ_s_sq ^ 2 / (2 * μ ^ 2))) *
          ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 1),
            (r i j k + σ_s_sq / (2 * μ) + μ * σ_0_sq / σ_s_sq -
              Real.sqrt (σ_s_sq ^ 2 / (4 * μ ^ 2) + μ * σ_0_sq ^ 2 / σ_s_sq ^ 2 +
                μ * glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s)) ^ 2 := by
  unfold glrtConcentratedObjPaperTypo; rfl

/-- Exact algebraic substitution of `h_{ij}^{opt}` into the joint negative log-likelihood
(Eq. (42) + Eq. (44) = Eq. (45)). -/
theorem glrt_concentrated_obj_eq {N_a L : ℕ} {μ σ_s_sq σ_0_sq : ℝ}
    (hμ : 0 < μ) (hσs : 0 < σ_s_sq)
    (r : Fin N_a → Fin N_a → Fin L → ℝ) {s : Fin L → ℝ} (hs : ∀ k, s k = 0 ∨ s k = 1) :
    (∑ i : Fin N_a, ∑ j : Fin N_a,
      ((∑ k ∈ Finset.univ.filter (fun k ↦ s k = 0),
          (Real.log σ_0_sq + (r i j k) ^ 2 / σ_0_sq)) +
        glrtOneSlotObj μ σ_s_sq σ_0_sq (r i j) s
          (glrtOptimalChannelEst μ σ_s_sq σ_0_sq (r i j) s))) =
      glrtConcentratedObj μ σ_s_sq σ_0_sq r s := by
  let S0 := Finset.univ.filter (fun k : Fin L ↦ s k = 0)
  let S1 := Finset.univ.filter (fun k : Fin L ↦ s k = 1)
  have hcard0 : (S0.card : ℝ) = (L : ℝ) - ∑ k : Fin L, s k := by
    have heq : S0 = Finset.univ.filter (fun k : Fin L ↦ ¬s k = 1) := by
      ext k
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hs k with h0 | h1
      · simp [h0]
      · simp [h1]
    have hsum1 : ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ s k = 1), (1 : ℝ) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ ¬s k = 1), (1 : ℝ) =
        ∑ _k : Fin L, (1 : ℝ) :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin L ↦ s k = 1) (fun _ ↦ (1 : ℝ))
    simp only [← heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hsum1
    have h1 : (S1.card : ℝ) = ∑ k : Fin L, s k := (binary_ones_eq_card hs).symm
    linarith
  have hcard1 : (S1.card : ℝ) = ∑ k : Fin L, s k := (binary_ones_eq_card hs).symm
  have hvar_eq : ∀ i j,
      σ_s_sq * glrtOptimalChannelEst μ σ_s_sq σ_0_sq (r i j) s + σ_0_sq =
        Real.sqrt (σ_s_sq ^ 4 / (4 * μ ^ 4) + σ_0_sq ^ 2 +
          σ_s_sq ^ 2 * glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s) -
          σ_s_sq ^ 2 / (2 * μ ^ 2) := by
    intro i j
    rw [glrtOptimalChannelEst_def]
    set rad := σ_s_sq ^ 2 / (4 * μ ^ 4) + σ_0_sq ^ 2 / σ_s_sq ^ 2 +
      glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s
    have hmul_sqrt : σ_s_sq * Real.sqrt rad = Real.sqrt (σ_s_sq ^ 2 * rad) := by
      rw [Real.sqrt_mul (sq_nonneg σ_s_sq), Real.sqrt_sq hσs.le]
    have hrad_id : σ_s_sq ^ 2 * rad =
        σ_s_sq ^ 4 / (4 * μ ^ 4) + σ_0_sq ^ 2 +
          σ_s_sq ^ 2 * glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s := by
      dsimp [rad]; field_simp [hσs.ne']
    rw [mul_add, hmul_sqrt, hrad_id]
    field_simp [hσs.ne', hμ.ne']
    ring
  have hres_eq : ∀ i j k,
      r i j k - μ * glrtOptimalChannelEst μ σ_s_sq σ_0_sq (r i j) s =
        r i j k + σ_s_sq / (2 * μ) + μ * σ_0_sq / σ_s_sq -
          Real.sqrt (σ_s_sq ^ 2 / (4 * μ ^ 2) + μ ^ 2 * σ_0_sq ^ 2 / σ_s_sq ^ 2 +
            μ ^ 2 * glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s) := by
    intro i j k
    rw [glrtOptimalChannelEst_def]
    set rad := σ_s_sq ^ 2 / (4 * μ ^ 4) + σ_0_sq ^ 2 / σ_s_sq ^ 2 +
      glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s
    have hmul_sqrt : μ * Real.sqrt rad = Real.sqrt (μ ^ 2 * rad) := by
      rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]
    have hrad_id : μ ^ 2 * rad =
        σ_s_sq ^ 2 / (4 * μ ^ 2) + μ ^ 2 * σ_0_sq ^ 2 / σ_s_sq ^ 2 +
          μ ^ 2 * glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s := by
      dsimp [rad]; field_simp [hμ.ne', hσs.ne']
    rw [mul_add, hmul_sqrt, hrad_id]
    field_simp [hμ.ne', hσs.ne']
    ring
  have hcell : ∀ i j,
      (∑ k ∈ S0, (Real.log σ_0_sq + (r i j k) ^ 2 / σ_0_sq)) +
        glrtOneSlotObj μ σ_s_sq σ_0_sq (r i j) s
          (glrtOptimalChannelEst μ σ_s_sq σ_0_sq (r i j) s) =
      ((L : ℝ) - ∑ k : Fin L, s k) * Real.log σ_0_sq +
        (∑ k ∈ S0, (r i j k) ^ 2 / σ_0_sq) +
        (∑ k : Fin L, s k) *
          Real.log (Real.sqrt (σ_s_sq ^ 4 / (4 * μ ^ 4) + σ_0_sq ^ 2 +
            σ_s_sq ^ 2 * glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s) -
            σ_s_sq ^ 2 / (2 * μ ^ 2)) +
        (1 / (Real.sqrt (σ_s_sq ^ 4 / (4 * μ ^ 4) + σ_0_sq ^ 2 +
          σ_s_sq ^ 2 * glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s) -
          σ_s_sq ^ 2 / (2 * μ ^ 2))) *
        ∑ k ∈ S1,
          (r i j k + σ_s_sq / (2 * μ) + μ * σ_0_sq / σ_s_sq -
            Real.sqrt (σ_s_sq ^ 2 / (4 * μ ^ 2) + μ ^ 2 * σ_0_sq ^ 2 / σ_s_sq ^ 2 +
              μ ^ 2 * glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s)) ^ 2 := by
    intro i j
    rw [glrtOneSlotObj_def]
    change (∑ k ∈ S0, (Real.log σ_0_sq + (r i j k) ^ 2 / σ_0_sq)) +
        ∑ k ∈ S1, (Real.log (σ_s_sq * glrtOptimalChannelEst μ σ_s_sq σ_0_sq (r i j) s + σ_0_sq) +
          (r i j k - μ * glrtOptimalChannelEst μ σ_s_sq σ_0_sq (r i j) s) ^ 2 /
            (σ_s_sq * glrtOptimalChannelEst μ σ_s_sq σ_0_sq (r i j) s + σ_0_sq)) = _
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard0, hcard1,
      hvar_eq i j, hres_eq i j, ← Finset.sum_div, one_div_mul_eq_div]
    ring
  rw [glrtConcentratedObj_def]
  dsimp only
  have hsum_cells :
      (∑ i : Fin N_a, ∑ j : Fin N_a,
        ((∑ k ∈ S0, (Real.log σ_0_sq + (r i j k) ^ 2 / σ_0_sq)) +
          glrtOneSlotObj μ σ_s_sq σ_0_sq (r i j) s
            (glrtOptimalChannelEst μ σ_s_sq σ_0_sq (r i j) s))) =
      ∑ i : Fin N_a, ∑ j : Fin N_a,
        (((L : ℝ) - ∑ k : Fin L, s k) * Real.log σ_0_sq +
          (∑ k ∈ S0, (r i j k) ^ 2 / σ_0_sq) +
          (∑ k : Fin L, s k) *
            Real.log (Real.sqrt (σ_s_sq ^ 4 / (4 * μ ^ 4) + σ_0_sq ^ 2 +
              σ_s_sq ^ 2 * glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s) -
              σ_s_sq ^ 2 / (2 * μ ^ 2)) +
          (1 / (Real.sqrt (σ_s_sq ^ 4 / (4 * μ ^ 4) + σ_0_sq ^ 2 +
            σ_s_sq ^ 2 * glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s) -
            σ_s_sq ^ 2 / (2 * μ ^ 2))) *
          ∑ k ∈ S1,
            (r i j k + σ_s_sq / (2 * μ) + μ * σ_0_sq / σ_s_sq -
              Real.sqrt (σ_s_sq ^ 2 / (4 * μ ^ 2) + μ ^ 2 * σ_0_sq ^ 2 / σ_s_sq ^ 2 +
                μ ^ 2 * glrtSufficientStatR μ σ_s_sq σ_0_sq (r i j) s)) ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hcell i j
  change (∑ i : Fin N_a, ∑ j : Fin N_a,
    ((∑ k ∈ S0, (Real.log σ_0_sq + (r i j k) ^ 2 / σ_0_sq)) +
      glrtOneSlotObj μ σ_s_sq σ_0_sq (r i j) s
        (glrtOptimalChannelEst μ σ_s_sq σ_0_sq (r i j) s))) = _
  rw [hsum_cells]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

private lemma glrt_factor_pos {μ σ_s_sq σ_0_sq : ℝ} (hσ0 : 0 < σ_0_sq)
    {h_ij : ℝ} (hv : 0 < σ_s_sq * h_ij + σ_0_sq) {s_k : ℝ} (hs : s_k = 0 ∨ s_k = 1)
    (r_ijk : ℝ) :
    0 < conditionalSignalPdf μ σ_s_sq σ_0_sq h_ij s_k r_ijk := by
  rw [conditionalSignalPdf_def]
  have hvar_pos : 0 < symbolNoiseVar σ_s_sq σ_0_sq h_ij s_k := by
    rcases hs with h0 | h1
    · rw [h0, symbolNoiseVar_zero]; exact hσ0
    · rw [h1, symbolNoiseVar_one]; exact hv
  apply gaussianPDFReal_pos
  intro hzero
  have : (Real.toNNReal (symbolNoiseVar σ_s_sq σ_0_sq h_ij s_k) : ℝ) = 0 :=
    congrArg NNReal.toReal hzero
  rw [Real.coe_toNNReal _ hvar_pos.le] at this
  linarith

private lemma neg_two_mul_log_conditionalSignalPdf {μ σ_s_sq σ_0_sq : ℝ} (hσ0 : 0 < σ_0_sq)
    {h_ij : ℝ} (hv : 0 < σ_s_sq * h_ij + σ_0_sq) {s_k : ℝ} (hs : s_k = 0 ∨ s_k = 1)
    (r_ijk : ℝ) :
    -2 * Real.log (conditionalSignalPdf μ σ_s_sq σ_0_sq h_ij s_k r_ijk) =
      Real.log (2 * Real.pi) +
        if s_k = 1 then
          Real.log (σ_s_sq * h_ij + σ_0_sq) + (r_ijk - μ * h_ij) ^ 2 / (σ_s_sq * h_ij + σ_0_sq)
        else Real.log σ_0_sq + r_ijk ^ 2 / σ_0_sq := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  rw [conditionalSignalPdf_def]
  rcases hs with h0 | h1
  · subst h0
    simp only [zero_ne_one, ↓reduceIte, mul_zero, symbolNoiseVar_zero]
    rw [gaussianPDFReal_def, Real.coe_toNNReal _ hσ0.le]
    have hs_ne : Real.sqrt (2 * Real.pi * σ_0_sq) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [Real.log_mul (inv_ne_zero hs_ne) (Real.exp_ne_zero _), Real.log_inv, Real.log_exp,
      Real.log_sqrt (by positivity), Real.log_mul h2pi_pos.ne' hσ0.ne']
    simp only [sub_zero]
    field_simp [hσ0.ne']
    ring
  · subst h1
    simp only [↓reduceIte, mul_one, symbolNoiseVar_one]
    rw [gaussianPDFReal_def, Real.coe_toNNReal _ hv.le]
    have hs_ne : Real.sqrt (2 * Real.pi * (σ_s_sq * h_ij + σ_0_sq)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [Real.log_mul (inv_ne_zero hs_ne) (Real.exp_ne_zero _), Real.log_inv, Real.log_exp,
      Real.log_sqrt (by positivity), Real.log_mul h2pi_pos.ne' hv.ne']
    have hsq : (r_ijk - μ * h_ij) ^ 2 = (r_ijk - μ * h_ij) ^ 2 := rfl
    field_simp [hv.ne']
    ring

/-- Exact `-2 log` identity linking the joint GLRT likelihood `glrtJointLikelihood` (Eq. (41))
to the joint negative log-likelihood objective (Eq. (42)) on the positive-variance domain. -/
theorem neg_two_mul_log_glrtJointLikelihood {N_a L : ℕ} {μ σ_s_sq σ_0_sq : ℝ}
    (hσ0 : 0 < σ_0_sq) {h : Fin N_a → Fin N_a → ℝ} (hv : ∀ i j, 0 < σ_s_sq * h i j + σ_0_sq)
    (r : Fin N_a → Fin N_a → Fin L → ℝ) {s : Fin L → ℝ} (hs : ∀ k, s k = 0 ∨ s k = 1) :
    -2 * Real.log (glrtJointLikelihood μ σ_s_sq σ_0_sq h r s) =
      (N_a : ℝ) ^ 2 * (L : ℝ) * Real.log (2 * Real.pi) +
        ∑ i : Fin N_a, ∑ j : Fin N_a,
          ((∑ k ∈ Finset.univ.filter (fun k ↦ s k = 0),
              (Real.log σ_0_sq + (r i j k) ^ 2 / σ_0_sq)) +
            glrtOneSlotObj μ σ_s_sq σ_0_sq (r i j) s (h i j)) := by
  have hlog_prod :
      Real.log (glrtJointLikelihood μ σ_s_sq σ_0_sq h r s) =
        ∑ i : Fin N_a, ∑ j : Fin N_a, ∑ k : Fin L,
          Real.log (conditionalSignalPdf μ σ_s_sq σ_0_sq (h i j) (s k) (r i j k)) := by
    rw [glrtJointLikelihood_def, Real.log_prod fun i _ ↦ (Finset.prod_pos fun j _ ↦
      Finset.prod_pos fun k _ ↦ glrt_factor_pos hσ0 (hv i j) (hs k) (r i j k)).ne']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_prod fun j _ ↦ (Finset.prod_pos fun k _ ↦
      glrt_factor_pos hσ0 (hv i j) (hs k) (r i j k)).ne']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Real.log_prod fun k _ ↦ (glrt_factor_pos hσ0 (hv i j) (hs k) (r i j k)).ne'
  rw [hlog_prod, Finset.mul_sum]
  have hS0_eq : Finset.univ.filter (fun k : Fin L ↦ ¬s k = 1) =
      Finset.univ.filter (fun k : Fin L ↦ s k = 0) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hs k with h0 | h1
    · simp [h0]
    · simp [h1]
  have hcell : ∀ i j : Fin N_a,
      (-2 : ℝ) * ∑ k : Fin L,
          Real.log (conditionalSignalPdf μ σ_s_sq σ_0_sq (h i j) (s k) (r i j k)) =
        (L : ℝ) * Real.log (2 * Real.pi) +
          ((∑ k ∈ Finset.univ.filter (fun k ↦ s k = 0),
              (Real.log σ_0_sq + (r i j k) ^ 2 / σ_0_sq)) +
            glrtOneSlotObj μ σ_s_sq σ_0_sq (r i j) s (h i j)) := by
    intro i j
    rw [Finset.mul_sum]
    have hterm : ∑ k : Fin L,
        (-2 : ℝ) * Real.log (conditionalSignalPdf μ σ_s_sq σ_0_sq (h i j) (s k) (r i j k)) =
        ∑ k : Fin L, (Real.log (2 * Real.pi) +
          if s k = 1 then
            Real.log (σ_s_sq * h i j + σ_0_sq) +
              (r i j k - μ * h i j) ^ 2 / (σ_s_sq * h i j + σ_0_sq)
          else Real.log σ_0_sq + (r i j k) ^ 2 / σ_0_sq) := by
      refine Finset.sum_congr rfl fun k _ ↦
        neg_two_mul_log_conditionalSignalPdf hσ0 (hv i j) (hs k) (r i j k)
    rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin L ↦ s k = 1)]
    have hpart1 : ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ s k = 1),
        (if s k = 1 then
          Real.log (σ_s_sq * h i j + σ_0_sq) +
            (r i j k - μ * h i j) ^ 2 / (σ_s_sq * h i j + σ_0_sq)
        else Real.log σ_0_sq + (r i j k) ^ 2 / σ_0_sq) =
        glrtOneSlotObj μ σ_s_sq σ_0_sq (r i j) s (h i j) := by
      rw [glrtOneSlotObj_def]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [(Finset.mem_filter.mp hk).2]
    have hpart0 : ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ ¬s k = 1),
        (if s k = 1 then
          Real.log (σ_s_sq * h i j + σ_0_sq) +
            (r i j k - μ * h i j) ^ 2 / (σ_s_sq * h i j + σ_0_sq)
        else Real.log σ_0_sq + (r i j k) ^ 2 / σ_0_sq) =
        ∑ k ∈ Finset.univ.filter (fun k ↦ s k = 0),
          (Real.log σ_0_sq + (r i j k) ^ 2 / σ_0_sq) := by
      rw [hS0_eq]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : s k = 0 := (Finset.mem_filter.mp hk).2
      simp [hk0]
    rw [hpart1, hpart0]
    ring
  have hsum_cells :
      (∑ i : Fin N_a, (-2 : ℝ) * ∑ j : Fin N_a, ∑ k : Fin L,
          Real.log (conditionalSignalPdf μ σ_s_sq σ_0_sq (h i j) (s k) (r i j k))) =
        ∑ i : Fin N_a, ∑ j : Fin N_a,
          ((L : ℝ) * Real.log (2 * Real.pi) +
            ((∑ k ∈ Finset.univ.filter (fun k ↦ s k = 0),
                (Real.log σ_0_sq + (r i j k) ^ 2 / σ_0_sq)) +
              glrtOneSlotObj μ σ_s_sq σ_0_sq (r i j) s (h i j))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hcell i j
  rw [hsum_cells]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Equivalence between maximizing the joint GLRT likelihood (Eq. (41)) and minimizing the
joint negative log-likelihood objective (Eq. (42)) over `(s, h)`. -/
theorem glrt_joint_ml_iff_nll {N_a L : ℕ} {μ σ_s_sq σ_0_sq : ℝ}
    (hσ0 : 0 < σ_0_sq) {h₁ h₂ : Fin N_a → Fin N_a → ℝ}
    (hv₁ : ∀ i j, 0 < σ_s_sq * h₁ i j + σ_0_sq)
    (hv₂ : ∀ i j, 0 < σ_s_sq * h₂ i j + σ_0_sq)
    (r : Fin N_a → Fin N_a → Fin L → ℝ) {s₁ s₂ : Fin L → ℝ}
    (hs₁ : ∀ k, s₁ k = 0 ∨ s₁ k = 1) (hs₂ : ∀ k, s₂ k = 0 ∨ s₂ k = 1) :
    glrtJointLikelihood μ σ_s_sq σ_0_sq h₁ r s₁ ≤
      glrtJointLikelihood μ σ_s_sq σ_0_sq h₂ r s₂ ↔
    (∑ i : Fin N_a, ∑ j : Fin N_a,
      ((∑ k ∈ Finset.univ.filter (fun k ↦ s₂ k = 0),
          (Real.log σ_0_sq + (r i j k) ^ 2 / σ_0_sq)) +
        glrtOneSlotObj μ σ_s_sq σ_0_sq (r i j) s₂ (h₂ i j))) ≤
    (∑ i : Fin N_a, ∑ j : Fin N_a,
      ((∑ k ∈ Finset.univ.filter (fun k ↦ s₁ k = 0),
          (Real.log σ_0_sq + (r i j k) ^ 2 / σ_0_sq)) +
        glrtOneSlotObj μ σ_s_sq σ_0_sq (r i j) s₁ (h₁ i j))) := by
  have hpos1 : 0 < glrtJointLikelihood μ σ_s_sq σ_0_sq h₁ r s₁ := by
    rw [glrtJointLikelihood_def]
    exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦
      Finset.prod_pos fun k _ ↦ glrt_factor_pos hσ0 (hv₁ i j) (hs₁ k) (r i j k)
  have hpos2 : 0 < glrtJointLikelihood μ σ_s_sq σ_0_sq h₂ r s₂ := by
    rw [glrtJointLikelihood_def]
    exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦
      Finset.prod_pos fun k _ ↦ glrt_factor_pos hσ0 (hv₂ i j) (hs₂ k) (r i j k)
  rw [← Real.log_le_log_iff hpos1 hpos2]
  have hid1 := neg_two_mul_log_glrtJointLikelihood (μ := μ) hσ0 hv₁ r hs₁
  have hid2 := neg_two_mul_log_glrtJointLikelihood (μ := μ) hσ0 hv₂ r hs₂
  constructor <;> intro hle <;> linarith

/-- Equivalence between maximizing `glrtJointLikelihood` (Eq. (41)) with respect to the
channel matrix `h` at fixed sequence `s` and minimizing `∑_{i,j} glrtOneSlotObj` (Eq. (43)). -/
theorem glrt_channel_ml_iff {N_a L : ℕ} {μ σ_s_sq σ_0_sq : ℝ}
    (hσ0 : 0 < σ_0_sq) {h₁ h₂ : Fin N_a → Fin N_a → ℝ}
    (hv₁ : ∀ i j, 0 < σ_s_sq * h₁ i j + σ_0_sq)
    (hv₂ : ∀ i j, 0 < σ_s_sq * h₂ i j + σ_0_sq)
    (r : Fin N_a → Fin N_a → Fin L → ℝ) {s : Fin L → ℝ}
    (hs : ∀ k, s k = 0 ∨ s k = 1) :
    glrtJointLikelihood μ σ_s_sq σ_0_sq h₁ r s ≤
      glrtJointLikelihood μ σ_s_sq σ_0_sq h₂ r s ↔
    (∑ i : Fin N_a, ∑ j : Fin N_a, glrtOneSlotObj μ σ_s_sq σ_0_sq (r i j) s (h₂ i j)) ≤
      (∑ i : Fin N_a, ∑ j : Fin N_a, glrtOneSlotObj μ σ_s_sq σ_0_sq (r i j) s (h₁ i j)) := by
  rw [glrt_joint_ml_iff_nll hσ0 hv₁ hv₂ r hs hs]
  simp only [Finset.sum_add_distrib]
  constructor <;> intro hle <;> linarith

/-- Joint GLRT likelihood optimality of the closed-form estimator `glrtOptimalChannelEst`
(Eq. (41) + Eq. (44)): for fixed binary `s`, `h_{ij}^{opt}` maximizes
`glrtJointLikelihood` over all `h` in the positive-variance domain. -/
theorem glrt_joint_likelihood_le_optimal {N_a L : ℕ} {μ σ_s_sq σ_0_sq : ℝ}
    (hμ : 0 < μ) (hσs : 0 < σ_s_sq) (hσ0 : 0 < σ_0_sq)
    (r : Fin N_a → Fin N_a → Fin L → ℝ) {s : Fin L → ℝ}
    (hs : ∀ k, s k = 0 ∨ s k = 1) (hm : 0 < ∑ k : Fin L, s k)
    (h_nondeg : ∀ i j, ∃ k, s k = 1 ∧ μ * σ_0_sq + σ_s_sq * r i j k ≠ 0)
    {h : Fin N_a → Fin N_a → ℝ} (hv : ∀ i j, 0 < σ_s_sq * h i j + σ_0_sq) :
    glrtJointLikelihood μ σ_s_sq σ_0_sq h r s ≤
      glrtJointLikelihood μ σ_s_sq σ_0_sq
        (fun i j ↦ glrtOptimalChannelEst μ σ_s_sq σ_0_sq (r i j) s) r s := by
  have hv_opt : ∀ i j,
      0 < σ_s_sq * glrtOptimalChannelEst μ σ_s_sq σ_0_sq (r i j) s + σ_0_sq :=
    fun i j ↦ glrt_optimal_variance_pos hμ hσs hσ0 (r i j) hs hm (h_nondeg i j)
  rw [glrt_channel_ml_iff hσ0 hv hv_opt r hs]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  exact glrtOptimalChannelEst_isGlobalMin hμ hσs hσ0 (r i j) hs hm (h_nondeg i j) (hv i j)

/-- Equivalence between comparing two sequences `s₁, s₂` under the profiled GLRT likelihood
(Eq. (41) evaluated at `h_{ij}^{opt}`) and comparing their concentrated objective values
`glrtConcentratedObj` (Eq. (45)). -/
theorem glrt_concentrated_ml_iff {N_a L : ℕ} {μ σ_s_sq σ_0_sq : ℝ}
    (hμ : 0 < μ) (hσs : 0 < σ_s_sq) (hσ0 : 0 < σ_0_sq)
    (r : Fin N_a → Fin N_a → Fin L → ℝ) {s₁ s₂ : Fin L → ℝ}
    (hs₁ : ∀ k, s₁ k = 0 ∨ s₁ k = 1) (hs₂ : ∀ k, s₂ k = 0 ∨ s₂ k = 1)
    (hm₁ : 0 < ∑ k : Fin L, s₁ k) (hm₂ : 0 < ∑ k : Fin L, s₂ k)
    (h_nondeg₁ : ∀ i j, ∃ k, s₁ k = 1 ∧ μ * σ_0_sq + σ_s_sq * r i j k ≠ 0)
    (h_nondeg₂ : ∀ i j, ∃ k, s₂ k = 1 ∧ μ * σ_0_sq + σ_s_sq * r i j k ≠ 0) :
    glrtJointLikelihood μ σ_s_sq σ_0_sq
        (fun i j ↦ glrtOptimalChannelEst μ σ_s_sq σ_0_sq (r i j) s₁) r s₁ ≤
      glrtJointLikelihood μ σ_s_sq σ_0_sq
        (fun i j ↦ glrtOptimalChannelEst μ σ_s_sq σ_0_sq (r i j) s₂) r s₂ ↔
    glrtConcentratedObj μ σ_s_sq σ_0_sq r s₂ ≤ glrtConcentratedObj μ σ_s_sq σ_0_sq r s₁ := by
  have hv₁ : ∀ i j,
      0 < σ_s_sq * glrtOptimalChannelEst μ σ_s_sq σ_0_sq (r i j) s₁ + σ_0_sq :=
    fun i j ↦ glrt_optimal_variance_pos hμ hσs hσ0 (r i j) hs₁ hm₁ (h_nondeg₁ i j)
  have hv₂ : ∀ i j,
      0 < σ_s_sq * glrtOptimalChannelEst μ σ_s_sq σ_0_sq (r i j) s₂ + σ_0_sq :=
    fun i j ↦ glrt_optimal_variance_pos hμ hσs hσ0 (r i j) hs₂ hm₂ (h_nondeg₂ i j)
  rw [glrt_joint_ml_iff_nll hσ0 hv₁ hv₂ r hs₁ hs₂,
    glrt_concentrated_obj_eq hμ hσs r hs₁, glrt_concentrated_obj_eq hμ hσs r hs₂]

/-- Rank-ordered candidate binary sequence assigning `1` to the top `m` slots under permutation
`σ : Fin L ≃ Fin L` and `0` to the remaining `L - m` slots (lines 768–769). -/
def rankOrderedCandidate {L : ℕ} (σ : Fin L ≃ Fin L) (m : ℕ) : Fin L → ℝ :=
  fun k ↦ if (σ.symm k).val < m then 1 else 0

theorem rankOrderedCandidate_def {L : ℕ} (σ : Fin L ≃ Fin L) (m : ℕ) (k : Fin L) :
    rankOrderedCandidate σ m k = if (σ.symm k).val < m then 1 else 0 := by
  unfold rankOrderedCandidate; rfl

/-- A rank-ordered candidate with `m ≤ L` has `m` active slots (`∑ k, s[k] = m`). -/
theorem onesCount_rankOrderedCandidate {L : ℕ} (σ : Fin L ≃ Fin L) {m : ℕ} (hm : m ≤ L) :
    ∑ k : Fin L, rankOrderedCandidate σ m k = (m : ℝ) := by
  simp only [rankOrderedCandidate_def]
  rw [Equiv.sum_comp σ.symm (fun r : Fin L ↦ if r.val < m then (1 : ℝ) else 0),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  calc (Finset.univ.filter (fun r : Fin L ↦ r.val < m)).card
      = (Finset.univ : Finset (Fin m)).card := by
        refine Finset.card_bij
          (fun (r : Fin L) hr ↦ (⟨r.val, (Finset.mem_filter.mp hr).2⟩ : Fin m)) ?_ ?_ ?_
        · intro r _; exact Finset.mem_univ _
        · intro r1 _ r2 _ h; exact Fin.ext (Fin.mk.inj h)
        · intro b _
          refine ⟨⟨b.val, lt_of_lt_of_le b.isLt hm⟩, ?_, Fin.ext rfl⟩
          simp [b.isLt]
    _ = m := Fintype.card_fin m

end

end Papers.arxiv_2406_18598
