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

/-!
# Ideal Symbol-by-Symbol Data Detection and Conditional BER

Formalizes Section III.A.1 of Safi, Dabiri, Cheng, Tavakkolnia, and Haas (`arXiv:2406.18598v1`)
under standard Lean axioms, covering symbol-by-symbol maximum-likelihood (ML) OOK detection with
perfect channel state information (`h_1`, `θ_x`, `θ_y`), average BER integral (`\eqref{e2}`), and
exact, linearized, and Gaussian `Q`-function conditional bit-error probability approximations.

## Main declarations

- `Papers.arxiv_2406_18598.idealLikelihoodProd`, `idealDecisionStat`, `idealDecisionThreshold`,
  `ideal_ml_iff_decision_rule`, and `ideal_ml_one_iff_decision_rule`: joint conditional likelihood
  product and log-likelihood-ratio decision rule (`\eqref{f1}` ↔ `\eqref{f2}`).
- `Papers.arxiv_2406_18598.idealAvgBer` & `idealCondBer`: average and conditional BER
  (`\eqref{e2}`, `\eqref{e3}`).
- `Papers.arxiv_2406_18598.idealCondErr10Exact`, `idealCondErr10Linear`,
  `ideal_ml_err10_iff_uniform`, `ideal_condErr10_linear_iff`, `idealCondErr01Exact`,
  `idealCondErr01Linear`, `ideal_ml_err01_iff`, and `ideal_condErr01_linear_iff`: error events
  derived from `\eqref{f2}` and small-noise linearizations (`\eqref{k1}`, `\eqref{k2}`).
- `Papers.arxiv_2406_18598.gaussianReal_add_lt_zero_eq_gaussianQ`,
  `gaussianReal_sub_gt_zero_eq_gaussianQ`, `idealCondErr10GaussianQ`, `idealCondErr01GaussianQ`,
  `ideal_condErr10_gaussianQ`, `ideal_condErr01_gaussianQ`, `idealCondErr10PaperTypo`, and
  `idealCondErr01PaperTypo`: exact Gaussian tail probabilities and `Q`-function BER formulas
  (`\eqref{k3}`, `\eqref{k4}`).

## Source correspondence

- `CubeSat_data_detection.tex` (`arXiv:2406.18598v1`), Section III.A.1 (`\subsubsection{Ideal Data
  Detection}`), equations `\eqref{f1}`, `\eqref{f2}`, `\eqref{e2}`, `\eqref{e3}`, `\eqref{k1}`,
  `\eqref{k2}`, `\eqref{k3}`, and `\eqref{k4}`.

## Formalization Notes

- In `\eqref{k3}` and `\eqref{k4}` (`CubeSat_data_detection.tex:538, 564`), the denominators of
  the Gaussian `Q`-functions print the noise variances `N_a^2 σ_0^2 + σ_s^2 ∑_{i,j} h_{ij}` and
  `N_a^2 σ_0^2` without the square roots `√(·)` required by the standard Gaussian tail function.
  `idealCondErr10GaussianQ` and `idealCondErr01GaussianQ` use the corrected standard-deviation
  denominators, whereas `idealCondErr10PaperTypo` and `idealCondErr01PaperTypo` record the
  verbatim formulas as printed.
- In `\eqref{k1}` (`CubeSat_data_detection.tex:487–502`) and `\eqref{k2}`
  (`CubeSat_data_detection.tex:516–522`), clearing per-detector positive weights inside the double
  sum converts a positively weighted sum into an unweighted sum;
  `idealDecisionStat_sub_threshold_at_one`, `idealCondErr10NoQuad_eq_neg_weighted_sum`, and
  `idealCondErr01NoQuad_eq_neg_weighted_sum` give the exact weighted identities for arbitrary
  positive gains, while `ideal_ml_err10_iff_uniform`, `ideal_condErr10_linear_iff`, and
  `ideal_condErr01_linear_iff` prove exact equivalence in the uniform-gain (including `N_a = 1`)
  regime (counterexamples in `BeamTracking.lean`).
-/

namespace Papers.arxiv_2406_18598

open MeasureTheory ProbabilityTheory Real

public section

/-! ### Ideal Symbol-by-Symbol ML Data Detection (`\eqref{f1}`–`\eqref{f2}`) -/

/-- Joint conditional likelihood product `∏_{i=1}^{N_a} ∏_{j=1}^{N_a} p(r_{ij}[k] | h_{ij}; s[k])`
across the `N_a × N_a` APD array (`\eqref{f1}`). -/
noncomputable def idealLikelihoodProd {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h : Fin N_a → Fin N_a → ℝ) (s_k : ℝ) (r : Fin N_a → Fin N_a → ℝ) : ℝ :=
  ∏ i : Fin N_a, ∏ j : Fin N_a, conditionalSignalPdf μ σ_s_sq σ_0_sq (h i j) s_k (r i j)

theorem idealLikelihoodProd_def {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h : Fin N_a → Fin N_a → ℝ) (s_k : ℝ) (r : Fin N_a → Fin N_a → ℝ) :
    idealLikelihoodProd μ σ_s_sq σ_0_sq h s_k r =
      ∏ i : Fin N_a, ∏ j : Fin N_a, conditionalSignalPdf μ σ_s_sq σ_0_sq (h i j) s_k (r i j) := by
  unfold idealLikelihoodProd; rfl

/-- Left-hand log-likelihood-ratio test statistic in `\eqref{f2}` for ideal ML OOK detection. -/
noncomputable def idealDecisionStat {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h r : Fin N_a → Fin N_a → ℝ) : ℝ :=
  ∑ i : Fin N_a, ∑ j : Fin N_a,
    (-2 * σ_0_sq * μ * h i j * r i j + σ_0_sq * μ ^ 2 * (h i j) ^ 2 -
        σ_s_sq * h i j * (r i j) ^ 2) /
      (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2)

theorem idealDecisionStat_def {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h r : Fin N_a → Fin N_a → ℝ) :
    idealDecisionStat μ σ_s_sq σ_0_sq h r =
      ∑ i : Fin N_a, ∑ j : Fin N_a,
        (-2 * σ_0_sq * μ * h i j * r i j + σ_0_sq * μ ^ 2 * (h i j) ^ 2 -
            σ_s_sq * h i j * (r i j) ^ 2) /
          (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) := by
  unfold idealDecisionStat; rfl

/-- Right-hand threshold `∑_{i,j} ln(σ_0^2 / (σ_s^2 h_{ij} + σ_0^2))` in `\eqref{f2}` for ideal ML
OOK detection. -/
noncomputable def idealDecisionThreshold {N_a : ℕ} (σ_s_sq σ_0_sq : ℝ)
    (h : Fin N_a → Fin N_a → ℝ) : ℝ :=
  ∑ i : Fin N_a, ∑ j : Fin N_a, Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq))

theorem idealDecisionThreshold_def {N_a : ℕ} (σ_s_sq σ_0_sq : ℝ)
    (h : Fin N_a → Fin N_a → ℝ) :
    idealDecisionThreshold σ_s_sq σ_0_sq h =
      ∑ i : Fin N_a, ∑ j : Fin N_a, Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq)) := by
  unfold idealDecisionThreshold; rfl

private lemma conditionalSignalPdf_zero_pos {μ σ_s_sq σ_0_sq : ℝ} (hσ0 : 0 < σ_0_sq)
    (h_ij r_ij : ℝ) :
    0 < conditionalSignalPdf μ σ_s_sq σ_0_sq h_ij 0 r_ij := by
  rw [conditionalSignalPdf_def, symbolNoiseVar_zero]
  apply gaussianPDFReal_pos
  intro hv
  have : (Real.toNNReal σ_0_sq : ℝ) = 0 := congrArg NNReal.toReal hv
  rw [Real.coe_toNNReal σ_0_sq hσ0.le] at this
  linarith

private lemma conditionalSignalPdf_one_pos {μ σ_s_sq σ_0_sq h_ij : ℝ}
    (hσ0 : 0 < σ_0_sq) (hσs : 0 ≤ σ_s_sq) (hh : 0 ≤ h_ij) (r_ij : ℝ) :
    0 < conditionalSignalPdf μ σ_s_sq σ_0_sq h_ij 1 r_ij := by
  rw [conditionalSignalPdf_def, symbolNoiseVar_one]
  have hv_pos : 0 < σ_s_sq * h_ij + σ_0_sq := by nlinarith
  apply gaussianPDFReal_pos
  intro hv
  have : (Real.toNNReal (σ_s_sq * h_ij + σ_0_sq) : ℝ) = 0 := congrArg NNReal.toReal hv
  rw [Real.coe_toNNReal _ hv_pos.le] at this
  linarith

private lemma two_mul_log_pdf_zero_sub_one {μ σ_s_sq σ_0_sq h_ij : ℝ}
    (hσ0 : 0 < σ_0_sq) (hσs : 0 ≤ σ_s_sq) (hh : 0 ≤ h_ij) (r_ij : ℝ) :
    2 * (Real.log (conditionalSignalPdf μ σ_s_sq σ_0_sq h_ij 0 r_ij) -
        Real.log (conditionalSignalPdf μ σ_s_sq σ_0_sq h_ij 1 r_ij)) =
      (-2 * σ_0_sq * μ * h_ij * r_ij + σ_0_sq * μ ^ 2 * h_ij ^ 2 -
          σ_s_sq * h_ij * r_ij ^ 2) /
        (σ_0_sq * σ_s_sq * h_ij + σ_0_sq ^ 2) -
      Real.log (σ_0_sq / (σ_s_sq * h_ij + σ_0_sq)) := by
  have hv1_pos : 0 < σ_s_sq * h_ij + σ_0_sq := by nlinarith
  have hden_pos : 0 < σ_0_sq * σ_s_sq * h_ij + σ_0_sq ^ 2 := by nlinarith
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hp0 : conditionalSignalPdf μ σ_s_sq σ_0_sq h_ij 0 r_ij =
      (Real.sqrt (2 * Real.pi * σ_0_sq))⁻¹ * Real.exp (-r_ij ^ 2 / (2 * σ_0_sq)) := by
    rw [conditionalSignalPdf_def, symbolNoiseVar_zero, gaussianPDFReal_def]
    simp [Real.coe_toNNReal σ_0_sq hσ0.le]
  have hp1 : conditionalSignalPdf μ σ_s_sq σ_0_sq h_ij 1 r_ij =
      (Real.sqrt (2 * Real.pi * (σ_s_sq * h_ij + σ_0_sq)))⁻¹ *
        Real.exp (-(r_ij - μ * h_ij) ^ 2 / (2 * (σ_s_sq * h_ij + σ_0_sq))) := by
    rw [conditionalSignalPdf_def, symbolNoiseVar_one, gaussianPDFReal_def]
    simp [Real.coe_toNNReal _ hv1_pos.le]
  have hs0_ne : Real.sqrt (2 * Real.pi * σ_0_sq) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs1_ne : Real.sqrt (2 * Real.pi * (σ_s_sq * h_ij + σ_0_sq)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hp0, hp1, Real.log_mul (inv_ne_zero hs0_ne) (Real.exp_ne_zero _),
    Real.log_mul (inv_ne_zero hs1_ne) (Real.exp_ne_zero _),
    Real.log_inv, Real.log_inv, Real.log_exp, Real.log_exp,
    Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
    Real.log_mul h2pi_pos.ne' hσ0.ne', Real.log_mul h2pi_pos.ne' hv1_pos.ne',
    Real.log_div hσ0.ne' hv1_pos.ne']
  have hfrac : 2 * (-r_ij ^ 2 / (2 * σ_0_sq) -
      -(r_ij - μ * h_ij) ^ 2 / (2 * (σ_s_sq * h_ij + σ_0_sq))) =
      (-2 * σ_0_sq * μ * h_ij * r_ij + σ_0_sq * μ ^ 2 * h_ij ^ 2 -
          σ_s_sq * h_ij * r_ij ^ 2) /
        (σ_0_sq * σ_s_sq * h_ij + σ_0_sq ^ 2) := by
    field_simp [hσ0.ne', hv1_pos.ne', hden_pos.ne']
    ring
  linarith

/-- Equivalence between the ideal ML likelihood criterion (`\eqref{f1}`) and the closed-form
log-likelihood-ratio decision rule (`\eqref{f2}`). -/
theorem ideal_ml_iff_decision_rule {N_a : ℕ} {μ σ_s_sq σ_0_sq : ℝ}
    (hσ0 : 0 < σ_0_sq) (hσs : 0 ≤ σ_s_sq)
    {h : Fin N_a → Fin N_a → ℝ} (hh : ∀ i j, 0 ≤ h i j)
    (r : Fin N_a → Fin N_a → ℝ) :
    idealLikelihoodProd μ σ_s_sq σ_0_sq h 0 r >
      idealLikelihoodProd μ σ_s_sq σ_0_sq h 1 r ↔
    idealDecisionStat μ σ_s_sq σ_0_sq h r >
      idealDecisionThreshold σ_s_sq σ_0_sq h := by
  have hp0_pos : 0 < idealLikelihoodProd μ σ_s_sq σ_0_sq h 0 r := by
    rw [idealLikelihoodProd_def]
    exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦
      conditionalSignalPdf_zero_pos hσ0 (h i j) (r i j)
  have hp1_pos : 0 < idealLikelihoodProd μ σ_s_sq σ_0_sq h 1 r := by
    rw [idealLikelihoodProd_def]
    exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦
      conditionalSignalPdf_one_pos hσ0 hσs (hh i j) (r i j)
  have hlog0 : Real.log (idealLikelihoodProd μ σ_s_sq σ_0_sq h 0 r) =
      ∑ i : Fin N_a, ∑ j : Fin N_a,
        Real.log (conditionalSignalPdf μ σ_s_sq σ_0_sq (h i j) 0 (r i j)) := by
    rw [idealLikelihoodProd_def, Real.log_prod fun i _ ↦
      (Finset.prod_pos fun j _ ↦ conditionalSignalPdf_zero_pos hσ0 (h i j) (r i j)).ne']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Real.log_prod fun j _ ↦ (conditionalSignalPdf_zero_pos hσ0 (h i j) (r i j)).ne'
  have hlog1 : Real.log (idealLikelihoodProd μ σ_s_sq σ_0_sq h 1 r) =
      ∑ i : Fin N_a, ∑ j : Fin N_a,
        Real.log (conditionalSignalPdf μ σ_s_sq σ_0_sq (h i j) 1 (r i j)) := by
    rw [idealLikelihoodProd_def, Real.log_prod fun i _ ↦
      (Finset.prod_pos fun j _ ↦
        conditionalSignalPdf_one_pos hσ0 hσs (hh i j) (r i j)).ne']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Real.log_prod fun j _ ↦
      (conditionalSignalPdf_one_pos hσ0 hσs (hh i j) (r i j)).ne'
  have hdiff : 2 * (Real.log (idealLikelihoodProd μ σ_s_sq σ_0_sq h 0 r) -
      Real.log (idealLikelihoodProd μ σ_s_sq σ_0_sq h 1 r)) =
      idealDecisionStat μ σ_s_sq σ_0_sq h r - idealDecisionThreshold σ_s_sq σ_0_sq h := by
    rw [hlog0, hlog1, ← Finset.sum_sub_distrib, Finset.mul_sum,
      idealDecisionStat_def, idealDecisionThreshold_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact two_mul_log_pdf_zero_sub_one hσ0 hσs (hh i j) (r i j)
  change idealLikelihoodProd μ σ_s_sq σ_0_sq h 1 r <
      idealLikelihoodProd μ σ_s_sq σ_0_sq h 0 r ↔
    idealDecisionThreshold σ_s_sq σ_0_sq h <
      idealDecisionStat μ σ_s_sq σ_0_sq h r
  rw [← Real.log_lt_log_iff hp1_pos hp0_pos]
  constructor
  · intro hlt
    linarith
  · intro hlt
    linarith

/-- Symmetric ML decision rule (`\eqref{f2}`): deciding `ŝ[k] = 1` (`p(r | 1) > p(r | 0)`) holds
if and only if `idealDecisionStat < idealDecisionThreshold`. -/
theorem ideal_ml_one_iff_decision_rule {N_a : ℕ} {μ σ_s_sq σ_0_sq : ℝ}
    (hσ0 : 0 < σ_0_sq) (hσs : 0 ≤ σ_s_sq)
    {h : Fin N_a → Fin N_a → ℝ} (hh : ∀ i j, 0 ≤ h i j)
    (r : Fin N_a → Fin N_a → ℝ) :
    idealLikelihoodProd μ σ_s_sq σ_0_sq h 1 r >
      idealLikelihoodProd μ σ_s_sq σ_0_sq h 0 r ↔
    idealDecisionStat μ σ_s_sq σ_0_sq h r <
      idealDecisionThreshold σ_s_sq σ_0_sq h := by
  have hp0_pos : 0 < idealLikelihoodProd μ σ_s_sq σ_0_sq h 0 r := by
    rw [idealLikelihoodProd_def]
    exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦
      conditionalSignalPdf_zero_pos hσ0 (h i j) (r i j)
  have hp1_pos : 0 < idealLikelihoodProd μ σ_s_sq σ_0_sq h 1 r := by
    rw [idealLikelihoodProd_def]
    exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦
      conditionalSignalPdf_one_pos hσ0 hσs (hh i j) (r i j)
  have hlog0 : Real.log (idealLikelihoodProd μ σ_s_sq σ_0_sq h 0 r) =
      ∑ i : Fin N_a, ∑ j : Fin N_a,
        Real.log (conditionalSignalPdf μ σ_s_sq σ_0_sq (h i j) 0 (r i j)) := by
    rw [idealLikelihoodProd_def, Real.log_prod fun i _ ↦
      (Finset.prod_pos fun j _ ↦ conditionalSignalPdf_zero_pos hσ0 (h i j) (r i j)).ne']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Real.log_prod fun j _ ↦ (conditionalSignalPdf_zero_pos hσ0 (h i j) (r i j)).ne'
  have hlog1 : Real.log (idealLikelihoodProd μ σ_s_sq σ_0_sq h 1 r) =
      ∑ i : Fin N_a, ∑ j : Fin N_a,
        Real.log (conditionalSignalPdf μ σ_s_sq σ_0_sq (h i j) 1 (r i j)) := by
    rw [idealLikelihoodProd_def, Real.log_prod fun i _ ↦
      (Finset.prod_pos fun j _ ↦
        conditionalSignalPdf_one_pos hσ0 hσs (hh i j) (r i j)).ne']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Real.log_prod fun j _ ↦
      (conditionalSignalPdf_one_pos hσ0 hσs (hh i j) (r i j)).ne'
  have hdiff : 2 * (Real.log (idealLikelihoodProd μ σ_s_sq σ_0_sq h 0 r) -
      Real.log (idealLikelihoodProd μ σ_s_sq σ_0_sq h 1 r)) =
      idealDecisionStat μ σ_s_sq σ_0_sq h r - idealDecisionThreshold σ_s_sq σ_0_sq h := by
    rw [hlog0, hlog1, ← Finset.sum_sub_distrib, Finset.mul_sum,
      idealDecisionStat_def, idealDecisionThreshold_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact two_mul_log_pdf_zero_sub_one hσ0 hσs (hh i j) (r i j)
  change idealLikelihoodProd μ σ_s_sq σ_0_sq h 0 r <
      idealLikelihoodProd μ σ_s_sq σ_0_sq h 1 r ↔
    idealDecisionStat μ σ_s_sq σ_0_sq h r <
      idealDecisionThreshold σ_s_sq σ_0_sq h
  rw [← Real.log_lt_log_iff hp0_pos hp1_pos]
  constructor
  · intro hlt
    linarith
  · intro hlt
    linarith

/-! ### Average and Conditional BER (`\eqref{e2}`, `\eqref{e3}`, `\eqref{k1}`–`\eqref{k4}`) -/

/-- Average bit-error rate `P_e^{ML}` obtained by integrating `P_{e|h_1,θ_x,θ_y}^{ML}
f_{h_1}(h_1) f_{θ_x}(θ_x) f_{θ_y}(θ_y)` over `(0, ∞)^3` (`\eqref{e2}`). -/
noncomputable def idealAvgBer (peCond : ℝ → ℝ → ℝ → ℝ)
    (f_h1 f_θx f_θy : ℝ → ℝ) : ℝ :=
  ∫ θ_y in Set.Ioi (0 : ℝ),
    ∫ θ_x in Set.Ioi (0 : ℝ),
      ∫ h_1 in Set.Ioi (0 : ℝ),
        peCond h_1 θ_x θ_y * f_h1 h_1 * f_θx θ_x * f_θy θ_y

theorem idealAvgBer_def (peCond : ℝ → ℝ → ℝ → ℝ) (f_h1 f_θx f_θy : ℝ → ℝ) :
    idealAvgBer peCond f_h1 f_θx f_θy =
      ∫ θ_y in Set.Ioi (0 : ℝ),
        ∫ θ_x in Set.Ioi (0 : ℝ),
          ∫ h_1 in Set.Ioi (0 : ℝ),
            peCond h_1 θ_x θ_y * f_h1 h_1 * f_θx θ_x * f_θy θ_y := by
  unfold idealAvgBer; rfl

/-- Conditional bit-error probability
`P_{e|h_1,θ_x,θ_y}^{ML} = p_0 P_{e|01}^{ML} + p_1 P_{e|10}^{ML}` (`\eqref{e3}`). -/
def idealCondBer (p_0 p_1 pe01 pe10 : ℝ) : ℝ :=
  p_0 * pe01 + p_1 * pe10

theorem idealCondBer_def (p_0 p_1 pe01 pe10 : ℝ) :
    idealCondBer p_0 p_1 pe01 pe10 = p_0 * pe01 + p_1 * pe10 := by
  unfold idealCondBer; rfl

theorem idealCondBer_half (pe01 pe10 : ℝ) :
    idealCondBer (1 / 2) (1 / 2) pe01 pe10 = (pe01 + pe10) / 2 := by
  rw [idealCondBer_def]
  ring

/-- Quadratic decision variable in `\eqref{k1}` whose positivity defines the bit-`1` error
event `P_{e|10}^{ML}`. -/
noncomputable def idealCondErr10Exact {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h n : Fin N_a → Fin N_a → ℝ) : ℝ :=
  ∑ i : Fin N_a, ∑ j : Fin N_a,
    (-2 * σ_0_sq * μ * h i j * (μ * h i j + n i j) + σ_0_sq * μ ^ 2 * (h i j) ^ 2 -
      σ_s_sq * h i j * (μ ^ 2 * (h i j) ^ 2 + 2 * μ * h i j * n i j + (n i j) ^ 2) -
      (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) *
        Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq)))

theorem idealCondErr10Exact_def {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h n : Fin N_a → Fin N_a → ℝ) :
    idealCondErr10Exact μ σ_s_sq σ_0_sq h n =
      ∑ i : Fin N_a, ∑ j : Fin N_a,
        (-2 * σ_0_sq * μ * h i j * (μ * h i j + n i j) + σ_0_sq * μ ^ 2 * (h i j) ^ 2 -
          σ_s_sq * h i j * (μ ^ 2 * (h i j) ^ 2 + 2 * μ * h i j * n i j + (n i j) ^ 2) -
          (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) *
            Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq))) := by
  unfold idealCondErr10Exact; rfl

/-- Exact weighted expansion of `idealDecisionStat - idealDecisionThreshold` under bit-`1`
reception `r_{ij} = μ h_{ij} + n_{ij}` (`\eqref{f2}` → `\eqref{k1}`). -/
theorem idealDecisionStat_sub_threshold_at_one {N_a : ℕ} {μ σ_s_sq σ_0_sq : ℝ}
    (hσ0 : 0 < σ_0_sq) (hσs : 0 ≤ σ_s_sq)
    {h : Fin N_a → Fin N_a → ℝ} (hh : ∀ i j, 0 ≤ h i j)
    (n : Fin N_a → Fin N_a → ℝ) :
    idealDecisionStat μ σ_s_sq σ_0_sq h (fun i j ↦ μ * h i j + n i j) -
        idealDecisionThreshold σ_s_sq σ_0_sq h =
      ∑ i : Fin N_a, ∑ j : Fin N_a,
        (-2 * σ_0_sq * μ * h i j * (μ * h i j + n i j) + σ_0_sq * μ ^ 2 * (h i j) ^ 2 -
          σ_s_sq * h i j * (μ ^ 2 * (h i j) ^ 2 + 2 * μ * h i j * n i j + (n i j) ^ 2) -
          (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) *
            Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq))) /
          (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) := by
  rw [idealDecisionStat_def, idealDecisionThreshold_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hh_ij : 0 ≤ h i j := hh i j
  have hden : σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Under uniform channel gain `h_{ij} = h_0 ≥ 0` (in particular for `N_a = 1`), the exact bit-`1`
ML error event `idealDecisionStat > idealDecisionThreshold` in `\eqref{f2}` is equivalent to
`idealCondErr10Exact > 0` in `\eqref{k1}`. -/
theorem ideal_ml_err10_iff_uniform {N_a : ℕ} {μ σ_s_sq σ_0_sq h_0 : ℝ}
    (hσ0 : 0 < σ_0_sq) (hσs : 0 ≤ σ_s_sq) (hh0 : 0 ≤ h_0)
    {h : Fin N_a → Fin N_a → ℝ} (hh : ∀ i j, h i j = h_0)
    (n : Fin N_a → Fin N_a → ℝ) :
    idealDecisionStat μ σ_s_sq σ_0_sq h (fun i j ↦ μ * h i j + n i j) >
        idealDecisionThreshold σ_s_sq σ_0_sq h ↔
      idealCondErr10Exact μ σ_s_sq σ_0_sq h n > 0 := by
  have hh_nonneg : ∀ i j, 0 ≤ h i j := fun i j ↦ hh i j ▸ hh0
  have hden_pos : 0 < σ_0_sq * σ_s_sq * h_0 + σ_0_sq ^ 2 := by positivity
  have hdiff : idealDecisionStat μ σ_s_sq σ_0_sq h (fun i j ↦ μ * h i j + n i j) -
      idealDecisionThreshold σ_s_sq σ_0_sq h =
      idealCondErr10Exact μ σ_s_sq σ_0_sq h n / (σ_0_sq * σ_s_sq * h_0 + σ_0_sq ^ 2) := by
    rw [idealDecisionStat_sub_threshold_at_one hσ0 hσs hh_nonneg n, idealCondErr10Exact_def,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hh i j]
  change idealDecisionThreshold σ_s_sq σ_0_sq h <
      idealDecisionStat μ σ_s_sq σ_0_sq h (fun i j ↦ μ * h i j + n i j) ↔
    0 < idealCondErr10Exact μ σ_s_sq σ_0_sq h n
  rw [← sub_pos, hdiff, div_pos_iff_of_pos_right hden_pos]

/-- Linearized decision variable obtained from `\eqref{k1}` by dropping the `n_{ij}^2[k]`
quadratic noise term. -/
noncomputable def idealCondErr10NoQuad {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h n : Fin N_a → Fin N_a → ℝ) : ℝ :=
  ∑ i : Fin N_a, ∑ j : Fin N_a,
    (-2 * σ_0_sq * μ * h i j * (μ * h i j + n i j) + σ_0_sq * μ ^ 2 * (h i j) ^ 2 -
      σ_s_sq * h i j * (μ ^ 2 * (h i j) ^ 2 + 2 * μ * h i j * n i j) -
      (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) *
        Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq)))

theorem idealCondErr10NoQuad_def {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h n : Fin N_a → Fin N_a → ℝ) :
    idealCondErr10NoQuad μ σ_s_sq σ_0_sq h n =
      ∑ i : Fin N_a, ∑ j : Fin N_a,
        (-2 * σ_0_sq * μ * h i j * (μ * h i j + n i j) + σ_0_sq * μ ^ 2 * (h i j) ^ 2 -
          σ_s_sq * h i j * (μ ^ 2 * (h i j) ^ 2 + 2 * μ * h i j * n i j) -
          (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) *
            Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq))) := by
  unfold idealCondErr10NoQuad; rfl

theorem idealCondErr10Exact_eq_noQuad_sub {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h n : Fin N_a → Fin N_a → ℝ) :
    idealCondErr10Exact μ σ_s_sq σ_0_sq h n =
      idealCondErr10NoQuad μ σ_s_sq σ_0_sq h n -
        ∑ i : Fin N_a, ∑ j : Fin N_a, σ_s_sq * h i j * (n i j) ^ 2 := by
  rw [idealCondErr10Exact_def, idealCondErr10NoQuad_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Unweighted linear decision statistic in `\eqref{k1}` (lines 495–502). -/
noncomputable def idealCondErr10Linear {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h n : Fin N_a → Fin N_a → ℝ) : ℝ :=
  ∑ i : Fin N_a, ∑ j : Fin N_a,
    (n i j + μ * h i j / 2 +
      (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) /
        (2 * μ * h i j * (σ_0_sq + σ_s_sq * h i j)) *
        Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq)))

theorem idealCondErr10Linear_def {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h n : Fin N_a → Fin N_a → ℝ) :
    idealCondErr10Linear μ σ_s_sq σ_0_sq h n =
      ∑ i : Fin N_a, ∑ j : Fin N_a,
        (n i j + μ * h i j / 2 +
          (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) /
            (2 * μ * h i j * (σ_0_sq + σ_s_sq * h i j)) *
            Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq))) := by
  unfold idealCondErr10Linear; rfl

/-- Exact algebraic factorization of `idealCondErr10NoQuad` as a negatively weighted sum of the
linear terms in `\eqref{k1}`. -/
theorem idealCondErr10NoQuad_eq_neg_weighted_sum {N_a : ℕ} {μ σ_s_sq σ_0_sq : ℝ}
    (hμ : 0 < μ) (hσ0 : 0 < σ_0_sq) (hσs : 0 ≤ σ_s_sq)
    {h : Fin N_a → Fin N_a → ℝ} (hh : ∀ i j, 0 < h i j)
    (n : Fin N_a → Fin N_a → ℝ) :
    idealCondErr10NoQuad μ σ_s_sq σ_0_sq h n =
      -∑ i : Fin N_a, ∑ j : Fin N_a,
        2 * μ * h i j * (σ_0_sq + σ_s_sq * h i j) *
          (n i j + μ * h i j / 2 +
            (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) /
              (2 * μ * h i j * (σ_0_sq + σ_s_sq * h i j)) *
              Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq))) := by
  rw [idealCondErr10NoQuad_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hh_ij : 0 < h i j := hh i j
  have hden : 2 * μ * h i j * (σ_0_sq + σ_s_sq * h i j) ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Equivalence between the dropped-`n^2` inequality in `\eqref{k1}` and `idealCondErr10Linear < 0`
under uniform channel gain `h i j = h_0 > 0` (in particular for `N_a = 1`). -/
theorem ideal_condErr10_linear_iff {N_a : ℕ} {μ σ_s_sq σ_0_sq h_0 : ℝ}
    (hμ : 0 < μ) (hσ0 : 0 < σ_0_sq) (hσs : 0 ≤ σ_s_sq) (hh0 : 0 < h_0)
    {h : Fin N_a → Fin N_a → ℝ} (hh : ∀ i j, h i j = h_0)
    (n : Fin N_a → Fin N_a → ℝ) :
    idealCondErr10NoQuad μ σ_s_sq σ_0_sq h n > 0 ↔
      idealCondErr10Linear μ σ_s_sq σ_0_sq h n < 0 := by
  have hh_pos : ∀ i j, 0 < h i j := fun i j ↦ hh i j ▸ hh0
  rw [idealCondErr10NoQuad_eq_neg_weighted_sum hμ hσ0 hσs hh_pos n]
  have hw_pos : 0 < 2 * μ * h_0 * (σ_0_sq + σ_s_sq * h_0) := by positivity
  have hsum :
      (∑ i : Fin N_a, ∑ j : Fin N_a,
        2 * μ * h i j * (σ_0_sq + σ_s_sq * h i j) *
          (n i j + μ * h i j / 2 +
            (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) /
              (2 * μ * h i j * (σ_0_sq + σ_s_sq * h i j)) *
              Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq)))) =
      (2 * μ * h_0 * (σ_0_sq + σ_s_sq * h_0)) *
        idealCondErr10Linear μ σ_s_sq σ_0_sq h n := by
    rw [idealCondErr10Linear_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hh i j]
  rw [hsum]
  change 0 < -((2 * μ * h_0 * (σ_0_sq + σ_s_sq * h_0)) *
      idealCondErr10Linear μ σ_s_sq σ_0_sq h n) ↔
    idealCondErr10Linear μ σ_s_sq σ_0_sq h n < 0
  rw [Left.neg_pos_iff, mul_neg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact h2
    · linarith
  · intro hlt
    exact Or.inl ⟨hw_pos, hlt⟩

/-- Quadratic decision variable in `\eqref{k2}` whose negativity defines the bit-`0` error
event `P_{e|01}^{ML}`. -/
noncomputable def idealCondErr01Exact {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h n : Fin N_a → Fin N_a → ℝ) : ℝ :=
  ∑ i : Fin N_a, ∑ j : Fin N_a,
    ((-2 * σ_0_sq * μ * h i j * n i j + σ_0_sq * μ ^ 2 * (h i j) ^ 2) /
        (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) -
      σ_s_sq * h i j * (n i j) ^ 2 / (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) -
      Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq)))

theorem idealCondErr01Exact_def {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h n : Fin N_a → Fin N_a → ℝ) :
    idealCondErr01Exact μ σ_s_sq σ_0_sq h n =
      ∑ i : Fin N_a, ∑ j : Fin N_a,
        ((-2 * σ_0_sq * μ * h i j * n i j + σ_0_sq * μ ^ 2 * (h i j) ^ 2) /
            (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) -
          σ_s_sq * h i j * (n i j) ^ 2 / (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) -
          Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq))) := by
  unfold idealCondErr01Exact; rfl

/-- Exact identity `idealDecisionStat - idealDecisionThreshold = idealCondErr01Exact` under
bit-`0` reception `r_{ij} = n_{ij}` (`\eqref{f2}` → `\eqref{k2}`). -/
theorem idealDecisionStat_sub_threshold_at_zero {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h n : Fin N_a → Fin N_a → ℝ) :
    idealDecisionStat μ σ_s_sq σ_0_sq h n - idealDecisionThreshold σ_s_sq σ_0_sq h =
      idealCondErr01Exact μ σ_s_sq σ_0_sq h n := by
  rw [idealDecisionStat_def, idealDecisionThreshold_def, idealCondErr01Exact_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Equivalence between the bit-`0` ML error event `idealDecisionStat < idealDecisionThreshold`
in `\eqref{f2}` and `idealCondErr01Exact < 0` in `\eqref{k2}`. -/
theorem ideal_ml_err01_iff {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h n : Fin N_a → Fin N_a → ℝ) :
    idealDecisionStat μ σ_s_sq σ_0_sq h n < idealDecisionThreshold σ_s_sq σ_0_sq h ↔
      idealCondErr01Exact μ σ_s_sq σ_0_sq h n < 0 := by
  rw [← sub_lt_zero, idealDecisionStat_sub_threshold_at_zero]

/-- Linearized decision variable obtained from `\eqref{k2}` by dropping the `n_{ij}^2[k]`
quadratic noise term. -/
noncomputable def idealCondErr01NoQuad {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h n : Fin N_a → Fin N_a → ℝ) : ℝ :=
  ∑ i : Fin N_a, ∑ j : Fin N_a,
    ((-2 * σ_0_sq * μ * h i j * n i j + σ_0_sq * μ ^ 2 * (h i j) ^ 2) /
        (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) -
      Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq)))

theorem idealCondErr01NoQuad_def {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h n : Fin N_a → Fin N_a → ℝ) :
    idealCondErr01NoQuad μ σ_s_sq σ_0_sq h n =
      ∑ i : Fin N_a, ∑ j : Fin N_a,
        ((-2 * σ_0_sq * μ * h i j * n i j + σ_0_sq * μ ^ 2 * (h i j) ^ 2) /
            (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) -
          Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq))) := by
  unfold idealCondErr01NoQuad; rfl

theorem idealCondErr01Exact_eq_noQuad_sub {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h n : Fin N_a → Fin N_a → ℝ) :
    idealCondErr01Exact μ σ_s_sq σ_0_sq h n =
      idealCondErr01NoQuad μ σ_s_sq σ_0_sq h n -
        ∑ i : Fin N_a, ∑ j : Fin N_a,
          σ_s_sq * h i j * (n i j) ^ 2 / (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) := by
  rw [idealCondErr01Exact_def, idealCondErr01NoQuad_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Unweighted linear decision statistic in `\eqref{k2}` (lines 516–522). -/
noncomputable def idealCondErr01Linear {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h n : Fin N_a → Fin N_a → ℝ) : ℝ :=
  ∑ i : Fin N_a, ∑ j : Fin N_a,
    (n i j - μ * h i j / 2 +
      (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) / (2 * σ_0_sq * μ * h i j) *
        Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq)))

theorem idealCondErr01Linear_def {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h n : Fin N_a → Fin N_a → ℝ) :
    idealCondErr01Linear μ σ_s_sq σ_0_sq h n =
      ∑ i : Fin N_a, ∑ j : Fin N_a,
        (n i j - μ * h i j / 2 +
          (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) / (2 * σ_0_sq * μ * h i j) *
            Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq))) := by
  unfold idealCondErr01Linear; rfl

/-- Exact algebraic factorization of `idealCondErr01NoQuad` as a negatively weighted sum of the
linear terms in `\eqref{k2}`. -/
theorem idealCondErr01NoQuad_eq_neg_weighted_sum {N_a : ℕ} {μ σ_s_sq σ_0_sq : ℝ}
    (hμ : 0 < μ) (hσ0 : 0 < σ_0_sq) (hσs : 0 ≤ σ_s_sq)
    {h : Fin N_a → Fin N_a → ℝ} (hh : ∀ i j, 0 < h i j)
    (n : Fin N_a → Fin N_a → ℝ) :
    idealCondErr01NoQuad μ σ_s_sq σ_0_sq h n =
      -∑ i : Fin N_a, ∑ j : Fin N_a,
        (2 * σ_0_sq * μ * h i j / (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2)) *
          (n i j - μ * h i j / 2 +
            (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) / (2 * σ_0_sq * μ * h i j) *
              Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq))) := by
  rw [idealCondErr01NoQuad_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hh_ij : 0 < h i j := hh i j
  have hden1 : σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2 ≠ 0 := by positivity
  have hden2 : 2 * σ_0_sq * μ * h i j ≠ 0 := by positivity
  field_simp [hden1, hden2]
  ring

/-- Equivalence between the dropped-`n^2` inequality in `\eqref{k2}` and `idealCondErr01Linear > 0`
under uniform channel gain `h i j = h_0 > 0` (in particular for `N_a = 1`). -/
theorem ideal_condErr01_linear_iff {N_a : ℕ} {μ σ_s_sq σ_0_sq h_0 : ℝ}
    (hμ : 0 < μ) (hσ0 : 0 < σ_0_sq) (hσs : 0 ≤ σ_s_sq) (hh0 : 0 < h_0)
    {h : Fin N_a → Fin N_a → ℝ} (hh : ∀ i j, h i j = h_0)
    (n : Fin N_a → Fin N_a → ℝ) :
    idealCondErr01NoQuad μ σ_s_sq σ_0_sq h n < 0 ↔
      idealCondErr01Linear μ σ_s_sq σ_0_sq h n > 0 := by
  have hh_pos : ∀ i j, 0 < h i j := fun i j ↦ hh i j ▸ hh0
  rw [idealCondErr01NoQuad_eq_neg_weighted_sum hμ hσ0 hσs hh_pos n]
  have hw_pos : 0 < 2 * σ_0_sq * μ * h_0 / (σ_0_sq * σ_s_sq * h_0 + σ_0_sq ^ 2) := by positivity
  have hsum :
      (∑ i : Fin N_a, ∑ j : Fin N_a,
        (2 * σ_0_sq * μ * h i j / (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2)) *
          (n i j - μ * h i j / 2 +
            (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) / (2 * σ_0_sq * μ * h i j) *
              Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq)))) =
      (2 * σ_0_sq * μ * h_0 / (σ_0_sq * σ_s_sq * h_0 + σ_0_sq ^ 2)) *
        idealCondErr01Linear μ σ_s_sq σ_0_sq h n := by
    rw [idealCondErr01Linear_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hh i j]
  rw [hsum]
  change -((2 * σ_0_sq * μ * h_0 / (σ_0_sq * σ_s_sq * h_0 + σ_0_sq ^ 2)) *
      idealCondErr01Linear μ σ_s_sq σ_0_sq h n) < 0 ↔
    0 < idealCondErr01Linear μ σ_s_sq σ_0_sq h n
  rw [neg_lt_zero, mul_pos_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact h2
    · linarith
  · intro hgt
    exact Or.inl ⟨hw_pos, hgt⟩

/-- Upper-tail probability `P(X - c > 0) = Q(c / √v)` for a centered Gaussian random variable
`X ~ gaussianReal 0 v` with positive variance `v > 0`. -/
theorem gaussianReal_sub_gt_zero_eq_gaussianQ {v : NNReal} (hv : 0 < v) (c : ℝ) :
    (gaussianReal 0 v).real {x | x - c > 0} = gaussianQ (c / Real.sqrt v) := by
  have hset : {x : ℝ | x - c > 0} = Set.Ioi c := by
    ext x
    simp [sub_pos]
  rw [hset, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv.ne' c,
    gaussianQ_eq_cdf_neg, zero_sub, neg_div]

/-- Lower-tail probability `P(X + c < 0) = Q(c / √v)` for a centered Gaussian random variable
`X ~ gaussianReal 0 v` with positive variance `v > 0`. -/
theorem gaussianReal_add_lt_zero_eq_gaussianQ {v : NNReal} (hv : 0 < v) (c : ℝ) :
    (gaussianReal 0 v).real {x | x + c < 0} = gaussianQ (c / Real.sqrt v) := by
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' {x : ℝ | x + c < 0} = {x : ℝ | x - c > 0} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, gt_iff_lt]
    constructor <;> intro h <;> linarith
  have hmeas : MeasurableSet {x : ℝ | x + c < 0} :=
    measurableSet_lt (measurable_id.add_const c) measurable_const
  have hmap : gaussianReal 0 v {x | x + c < 0} = gaussianReal 0 v {x | x - c > 0} := by
    have hneg : (gaussianReal 0 v).map (fun x : ℝ ↦ -x) = gaussianReal 0 v := by
      simpa using (gaussianReal_map_neg (μ := 0) (v := v))
    calc gaussianReal 0 v {x | x + c < 0}
        = ((gaussianReal 0 v).map (fun x : ℝ ↦ -x)) {x | x + c < 0} := by rw [hneg]
      _ = gaussianReal 0 v ((fun x : ℝ ↦ -x) ⁻¹' {x | x + c < 0}) :=
        Measure.map_apply measurable_neg hmeas
      _ = gaussianReal 0 v {x | x - c > 0} := by rw [hpre]
  simp only [Measure.real, hmap]
  exact gaussianReal_sub_gt_zero_eq_gaussianQ hv c

/-- Deterministic threshold offset in the linearized bit-`1` error probability (`\eqref{k1}`,
`\eqref{k3}`). -/
noncomputable def idealCondErr10Threshold {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h : Fin N_a → Fin N_a → ℝ) : ℝ :=
  ∑ i : Fin N_a, ∑ j : Fin N_a,
    (μ * h i j / 2 +
      (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) /
        (2 * μ * h i j * (σ_0_sq + σ_s_sq * h i j)) *
        Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq)))

theorem idealCondErr10Threshold_def {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h : Fin N_a → Fin N_a → ℝ) :
    idealCondErr10Threshold μ σ_s_sq σ_0_sq h =
      ∑ i : Fin N_a, ∑ j : Fin N_a,
        (μ * h i j / 2 +
          (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) /
            (2 * μ * h i j * (σ_0_sq + σ_s_sq * h i j)) *
            Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq))) := by
  unfold idealCondErr10Threshold; rfl

theorem idealCondErr10Linear_eq_sum_add_threshold {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h n : Fin N_a → Fin N_a → ℝ) :
    idealCondErr10Linear μ σ_s_sq σ_0_sq h n =
      (∑ i : Fin N_a, ∑ j : Fin N_a, n i j) + idealCondErr10Threshold μ σ_s_sq σ_0_sq h := by
  rw [idealCondErr10Linear_def, idealCondErr10Threshold_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Total noise variance `N_a^2 σ_0^2 + σ_s^2 ∑_{i,j} h_{ij}` under bit-`1` transmission. -/
noncomputable def idealCondErr10NoiseVar {N_a : ℕ} (σ_s_sq σ_0_sq : ℝ)
    (h : Fin N_a → Fin N_a → ℝ) : ℝ :=
  (N_a : ℝ) ^ 2 * σ_0_sq + σ_s_sq * ∑ i : Fin N_a, ∑ j : Fin N_a, h i j

theorem idealCondErr10NoiseVar_def {N_a : ℕ} (σ_s_sq σ_0_sq : ℝ)
    (h : Fin N_a → Fin N_a → ℝ) :
    idealCondErr10NoiseVar σ_s_sq σ_0_sq h =
      (N_a : ℝ) ^ 2 * σ_0_sq + σ_s_sq * ∑ i : Fin N_a, ∑ j : Fin N_a, h i j := by
  unfold idealCondErr10NoiseVar; rfl

/-- Corrected Gaussian `Q`-function approximation for `P_{e|10}^{ML}` (`\eqref{k3}`) with the
standard-deviation denominator `√(N_a^2 σ_0^2 + σ_s^2 ∑_{i,j} h_{ij})`. -/
noncomputable def idealCondErr10GaussianQ {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h : Fin N_a → Fin N_a → ℝ) : ℝ :=
  gaussianQ (idealCondErr10Threshold μ σ_s_sq σ_0_sq h /
    Real.sqrt (idealCondErr10NoiseVar σ_s_sq σ_0_sq h))

theorem idealCondErr10GaussianQ_def {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h : Fin N_a → Fin N_a → ℝ) :
    idealCondErr10GaussianQ μ σ_s_sq σ_0_sq h =
      gaussianQ (idealCondErr10Threshold μ σ_s_sq σ_0_sq h /
        Real.sqrt (idealCondErr10NoiseVar σ_s_sq σ_0_sq h)) := by
  unfold idealCondErr10GaussianQ; rfl

/-- Verbatim printed expression for `P_{e|10}^{ML}` in `\eqref{k3}` omitting `Real.sqrt` in the
denominator. -/
noncomputable def idealCondErr10PaperTypo {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h : Fin N_a → Fin N_a → ℝ) : ℝ :=
  gaussianQ (idealCondErr10Threshold μ σ_s_sq σ_0_sq h /
    idealCondErr10NoiseVar σ_s_sq σ_0_sq h)

theorem idealCondErr10PaperTypo_def {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h : Fin N_a → Fin N_a → ℝ) :
    idealCondErr10PaperTypo μ σ_s_sq σ_0_sq h =
      gaussianQ (idealCondErr10Threshold μ σ_s_sq σ_0_sq h /
        idealCondErr10NoiseVar σ_s_sq σ_0_sq h) := by
  unfold idealCondErr10PaperTypo; rfl

/-- Evaluation of the linearized bit-`1` Gaussian tail probability in terms of
`idealCondErr10GaussianQ` (`\eqref{k3}`). -/
theorem ideal_condErr10_gaussianQ {N_a : ℕ} {μ σ_s_sq σ_0_sq : ℝ}
    (hNa : 0 < N_a) (hσ0 : 0 < σ_0_sq) (hσs : 0 ≤ σ_s_sq)
    {h : Fin N_a → Fin N_a → ℝ} (hh : ∀ i j, 0 ≤ h i j) :
    (gaussianReal 0 (Real.toNNReal (idealCondErr10NoiseVar σ_s_sq σ_0_sq h))).real
        {x | x + idealCondErr10Threshold μ σ_s_sq σ_0_sq h < 0} =
      idealCondErr10GaussianQ μ σ_s_sq σ_0_sq h := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin N_a, ∑ j : Fin N_a, h i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hh i j
  have hNa_pos : (0 : ℝ) < N_a := Nat.cast_pos.mpr hNa
  have hvar_pos : 0 < idealCondErr10NoiseVar σ_s_sq σ_0_sq h := by
    rw [idealCondErr10NoiseVar_def]
    nlinarith [sq_pos_of_pos hNa_pos]
  have hv_pos : 0 < Real.toNNReal (idealCondErr10NoiseVar σ_s_sq σ_0_sq h) :=
    Real.toNNReal_pos.mpr hvar_pos
  rw [gaussianReal_add_lt_zero_eq_gaussianQ hv_pos,
    Real.coe_toNNReal _ hvar_pos.le, idealCondErr10GaussianQ_def]

/-- Deterministic threshold offset in the linearized bit-`0` error probability (`\eqref{k2}`,
`\eqref{k4}`). -/
noncomputable def idealCondErr01Threshold {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h : Fin N_a → Fin N_a → ℝ) : ℝ :=
  ∑ i : Fin N_a, ∑ j : Fin N_a,
    (μ * h i j / 2 -
      (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) / (2 * σ_0_sq * μ * h i j) *
        Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq)))

theorem idealCondErr01Threshold_def {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h : Fin N_a → Fin N_a → ℝ) :
    idealCondErr01Threshold μ σ_s_sq σ_0_sq h =
      ∑ i : Fin N_a, ∑ j : Fin N_a,
        (μ * h i j / 2 -
          (σ_0_sq * σ_s_sq * h i j + σ_0_sq ^ 2) / (2 * σ_0_sq * μ * h i j) *
            Real.log (σ_0_sq / (σ_s_sq * h i j + σ_0_sq))) := by
  unfold idealCondErr01Threshold; rfl

theorem idealCondErr01Linear_eq_sum_sub_threshold {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h n : Fin N_a → Fin N_a → ℝ) :
    idealCondErr01Linear μ σ_s_sq σ_0_sq h n =
      (∑ i : Fin N_a, ∑ j : Fin N_a, n i j) - idealCondErr01Threshold μ σ_s_sq σ_0_sq h := by
  rw [idealCondErr01Linear_def, idealCondErr01Threshold_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Total noise variance `N_a^2 σ_0^2` under bit-`0` transmission. -/
def idealCondErr01NoiseVar (N_a : ℕ) (σ_0_sq : ℝ) : ℝ :=
  (N_a : ℝ) ^ 2 * σ_0_sq

theorem idealCondErr01NoiseVar_def (N_a : ℕ) (σ_0_sq : ℝ) :
    idealCondErr01NoiseVar N_a σ_0_sq = (N_a : ℝ) ^ 2 * σ_0_sq := by
  unfold idealCondErr01NoiseVar; rfl

/-- Corrected Gaussian `Q`-function approximation for `P_{e|01}^{ML}` (`\eqref{k4}`) with the
standard-deviation denominator `√(N_a^2 σ_0^2)`. -/
noncomputable def idealCondErr01GaussianQ {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h : Fin N_a → Fin N_a → ℝ) : ℝ :=
  gaussianQ (idealCondErr01Threshold μ σ_s_sq σ_0_sq h /
    Real.sqrt (idealCondErr01NoiseVar N_a σ_0_sq))

theorem idealCondErr01GaussianQ_def {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h : Fin N_a → Fin N_a → ℝ) :
    idealCondErr01GaussianQ μ σ_s_sq σ_0_sq h =
      gaussianQ (idealCondErr01Threshold μ σ_s_sq σ_0_sq h /
        Real.sqrt (idealCondErr01NoiseVar N_a σ_0_sq)) := by
  unfold idealCondErr01GaussianQ; rfl

/-- Verbatim printed expression for `P_{e|01}^{ML}` in `\eqref{k4}` omitting `Real.sqrt` in the
denominator. -/
noncomputable def idealCondErr01PaperTypo {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h : Fin N_a → Fin N_a → ℝ) : ℝ :=
  gaussianQ (idealCondErr01Threshold μ σ_s_sq σ_0_sq h /
    idealCondErr01NoiseVar N_a σ_0_sq)

theorem idealCondErr01PaperTypo_def {N_a : ℕ} (μ σ_s_sq σ_0_sq : ℝ)
    (h : Fin N_a → Fin N_a → ℝ) :
    idealCondErr01PaperTypo μ σ_s_sq σ_0_sq h =
      gaussianQ (idealCondErr01Threshold μ σ_s_sq σ_0_sq h /
        idealCondErr01NoiseVar N_a σ_0_sq) := by
  unfold idealCondErr01PaperTypo; rfl

/-- Evaluation of the linearized bit-`0` Gaussian tail probability in terms of
`idealCondErr01GaussianQ` (`\eqref{k4}`). -/
theorem ideal_condErr01_gaussianQ {N_a : ℕ} {μ σ_s_sq σ_0_sq : ℝ}
    (hNa : 0 < N_a) (hσ0 : 0 < σ_0_sq) (h : Fin N_a → Fin N_a → ℝ) :
    (gaussianReal 0 (Real.toNNReal (idealCondErr01NoiseVar N_a σ_0_sq))).real
        {x | x - idealCondErr01Threshold μ σ_s_sq σ_0_sq h > 0} =
      idealCondErr01GaussianQ μ σ_s_sq σ_0_sq h := by
  have hNa_pos : (0 : ℝ) < N_a := Nat.cast_pos.mpr hNa
  have hvar_pos : 0 < idealCondErr01NoiseVar N_a σ_0_sq := by
    rw [idealCondErr01NoiseVar_def]
    positivity
  have hv_pos : 0 < Real.toNNReal (idealCondErr01NoiseVar N_a σ_0_sq) :=
    Real.toNNReal_pos.mpr hvar_pos
  rw [gaussianReal_sub_gt_zero_eq_gaussianQ hv_pos,
    Real.coe_toNNReal _ hvar_pos.le, idealCondErr01GaussianQ_def]

end

end Papers.arxiv_2406_18598
