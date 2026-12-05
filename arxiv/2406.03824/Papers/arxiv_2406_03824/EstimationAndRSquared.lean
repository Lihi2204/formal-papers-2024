module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hsueh Fang, Chia-Yen Lee,
   "Predictability Analysis of Regression Problems via Conditional Entropy Estimations",
   arXiv:2406.03824 (v1), https://arxiv.org/abs/2406.03824v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03824.Defs
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Z-Score Normalization, Perturbation Moments, Algorithm 1, and $R^2$ Bounds

Formalizes Section 4.1 (z-score normalization, perturbation bandwidth asymptotics, additive
independent noise moments, and Algorithm 1 algebraic identities) and Section 5.1 (coefficient
of determination $R^2$ bounds and indicator monotonicity) of Fang and Lee (2024), built directly
on `ProbabilityTheory.sampleMean`, `ProbabilityTheory.sampleVariance`,
`ProbabilityTheory.sampleStdDev`, and `Statistics.varianceAccountedFor`.

## Main results

- `Papers.arxiv_2406_03824.sampleMean_zScoreNormalize`,
  `Papers.arxiv_2406_03824.sampleVariance_zScoreNormalize`:
  zero-mean, unit-variance standardization under z-score normalization (Section 4.1).
- `Papers.arxiv_2406_03824.perturbationBandwidth`,
  `Papers.arxiv_2406_03824.perturbationBandwidth_pos`,
  `Papers.arxiv_2406_03824.tendsto_perturbationBandwidth_zero`:
  positivity and vanishing asymptotics of the bandwidth $h = \sigma N^{-1/5}$ (Section 4.1).
- `Papers.arxiv_2406_03824.integral_add_mul_indep_noise`,
  `Papers.arxiv_2406_03824.variance_add_mul_indep_noise`:
  mean preservation and additive variance decomposition under independent zero-mean perturbation
  $Y + h\xi$ (Section 4.1).
- `Papers.arxiv_2406_03824.lmcP_eq_empiricalLMC`,
  `Papers.arxiv_2406_03824.knifeCP_sub_lmcP_nonneg`:
  equivalence of the Algorithm 1 estimator $\hat{H}^{lmcp}$ with the empirical LMC estimator on
  permuted validation features and dominance of $\hat{H}^{knifecp}$ over $\hat{H}^{lmcp}$
  (Algorithm 1).
- `Papers.arxiv_2406_03824.rSquared_eq_one_sub_mse_div_var`,
  `Papers.arxiv_2406_03824.rSquared_le_of_mse_ge`,
  `Papers.arxiv_2406_03824.rSquared_le_gaussian_bound`,
  `Papers.arxiv_2406_03824.rSquared_le_uniform_bound`,
  `Papers.arxiv_2406_03824.rSquaredIndicator_mono`,
  `Papers.arxiv_2406_03824.rSquaredIndicator_eq_of_eq`:
  coefficient of determination bounds for `Statistics.varianceAccountedFor` from
  conditional-entropy MSE lower bounds and ordering of the empirical indicators
  $R^2_{\mathrm{knifedp}} \le R^2_{\mathrm{knifecp}} \le R^2_{\mathrm{lmcp}}$ (Section 5.1).

## Source correspondence

- `CondEntropy.tex:328-333` (Section 4.1): `sampleMean_zScoreNormalize`,
  `sampleVariance_zScoreNormalize`.
- `CondEntropy.tex:340,347-354` (Section 4.1): `perturbationBandwidth`,
  `perturbationBandwidth_pos`, `tendsto_perturbationBandwidth_zero`,
  `integral_add_mul_indep_noise`, `variance_add_mul_indep_noise`.
- `CondEntropy.tex:386-390` (Algorithm 1): `lmcP_eq_empiricalLMC`,
  `knifeCP_sub_lmcP_nonneg`.
- `CondEntropy.tex:589-620` (Section 5.1): `rSquared_eq_one_sub_mse_div_var`,
  `rSquared_le_of_mse_ge`, `rSquared_le_gaussian_bound`, `rSquared_le_uniform_bound`,
  `rSquaredIndicator_mono`, `rSquaredIndicator_eq_of_eq`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace Papers.arxiv_2406_03824

/-! ### Section 4.1: Z-Score Normalization -/

private lemma nat_pos_of_sampleVariance_pos {N : ℕ} {x : Fin N → ℝ}
    (hx : 0 < ProbabilityTheory.sampleVariance x) : 0 < N := by
  have := ProbabilityTheory.nonempty_of_sampleVariance_pos hx
  exact Fin.pos_iff_nonempty.mpr this

/-- Z-score normalized features $z_i^x = (x_i - \mu_x)/\sigma_x$ have sample mean zero whenever
$\sigma_x^2 > 0$ (`CondEntropy.tex:328-333`). -/
theorem sampleMean_zScoreNormalize {N : ℕ} {x : Fin N → ℝ}
    (hx : 0 < ProbabilityTheory.sampleVariance x) :
    ProbabilityTheory.sampleMean (zScoreNormalize x) = 0 := by
  have hN : 0 < N := nat_pos_of_sampleVariance_pos hx
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
  simp_rw [zScoreNormalize_def, div_eq_mul_inv, ← Finset.sum_mul,
    ← ProbabilityTheory.centerVec_apply]
  rw [ProbabilityTheory.sum_centerVec, zero_mul, zero_mul]

/-- Z-score normalized features $z_i^x = (x_i - \mu_x)/\sigma_x$ have sample variance one
whenever $\sigma_x^2 > 0$ (`CondEntropy.tex:328-333`). -/
theorem sampleVariance_zScoreNormalize {N : ℕ} {x : Fin N → ℝ}
    (hx : 0 < ProbabilityTheory.sampleVariance x) :
    ProbabilityTheory.sampleVariance (zScoreNormalize x) = 1 := by
  have hsqrt_sq : (ProbabilityTheory.sampleStdDev x) ^ 2 = ProbabilityTheory.sampleVariance x :=
    ProbabilityTheory.sampleStdDev_sq x
  rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def,
    sampleMean_zScoreNormalize hx, Fintype.card_fin]
  simp_rw [sub_zero, zScoreNormalize_def, div_pow, hsqrt_sq, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  calc
    (∑ i, (x i - ProbabilityTheory.sampleMean x) ^ 2) *
          (ProbabilityTheory.sampleVariance x)⁻¹ * (N : ℝ)⁻¹ =
        ((∑ i, (x i - ProbabilityTheory.sampleMean x) ^ 2) / N) /
          ProbabilityTheory.sampleVariance x := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    _ = ProbabilityTheory.sampleVariance x / ProbabilityTheory.sampleVariance x := by
      rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def,
        Fintype.card_fin]
    _ = 1 := div_self hx.ne'

/-! ### Section 4.1: Perturbation Bandwidth and Additive Noise Moments -/

/-- Perturbation bandwidth $h = \sigma N^{-1/5}$ (`CondEntropy.tex:349`). -/
noncomputable def perturbationBandwidth (σ : ℝ) (N : ℕ) : ℝ :=
  σ * (N : ℝ) ^ (-(1 : ℝ) / 5)

/-- Definitional unfolding of `perturbationBandwidth`. -/
@[simp] theorem perturbationBandwidth_def (σ : ℝ) (N : ℕ) :
    perturbationBandwidth σ N = σ * (N : ℝ) ^ (-(1 : ℝ) / 5) := rfl

/-- The perturbation bandwidth $h = \sigma N^{-1/5}$ is strictly positive for $\sigma > 0$ and
$N \ge 1$ (`CondEntropy.tex:349`). -/
theorem perturbationBandwidth_pos {σ : ℝ} {N : ℕ} (hσ : 0 < σ) (hN : 0 < N) :
    0 < perturbationBandwidth σ N := by
  rw [perturbationBandwidth_def]
  exact mul_pos hσ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)

/-- The perturbation bandwidth $h = \sigma N^{-1/5}$ converges to $0$ as $N \to \infty$
(`CondEntropy.tex:348-349`). -/
theorem tendsto_perturbationBandwidth_zero (σ : ℝ) :
    Tendsto (perturbationBandwidth σ) atTop (nhds 0) := by
  have h_rpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 : ℝ) / 5)) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (-((1 : ℝ) / 5))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)
    have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-((1 : ℝ) / 5))) atTop (nhds 0) :=
      h1.comp tendsto_natCast_atTop_atTop
    simpa [neg_div] using h2
  have h_mul := h_rpow.const_mul σ
  change Tendsto (fun N : ℕ ↦ σ * (N : ℝ) ^ (-(1 : ℝ) / 5)) atTop (nhds 0)
  simpa using h_mul

/-- Adding a scaled zero-mean square-integrable perturbation $h\xi$ preserves the expectation
$\mathbb{E}[Y + h\xi] = \mathbb{E}[Y]$ (`CondEntropy.tex:340,352`). -/
theorem integral_add_mul_indep_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y ξ : Ω → ℝ} (hY : MemLp Y 2 P) (hξ : MemLp ξ 2 P)
    (hξ_mean : ∫ ω, ξ ω ∂P = 0) (h : ℝ) :
    ∫ ω, (Y ω + h * ξ ω) ∂P = ∫ ω, Y ω ∂P := by
  have hY_int : Integrable Y P := hY.integrable one_le_two
  have hξ_int : Integrable (fun ω ↦ h * ξ ω) P := (hξ.integrable one_le_two).const_mul h
  rw [integral_add hY_int hξ_int, integral_const_mul, hξ_mean, mul_zero, add_zero]

/-- For independent square-integrable random variables $Y$ and $\xi$, the variance of the
perturbed variable $Y + h\xi$ decomposes as $\mathrm{Var}(Y + h\xi) = \mathrm{Var}(Y) +
h^2 \mathrm{Var}(\xi)$ (`CondEntropy.tex:340,352`). -/
theorem variance_add_mul_indep_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y ξ : Ω → ℝ} (hIndep : IndepFun Y ξ P) (hY : MemLp Y 2 P) (hξ : MemLp ξ 2 P)
    (h : ℝ) :
    variance (fun ω ↦ Y ω + h * ξ ω) P = variance Y P + h ^ 2 * variance ξ P := by
  have hIndep' : IndepFun Y (fun ω ↦ h * ξ ω) P :=
    hIndep.comp measurable_id (measurable_const_mul h)
  have hξ' : MemLp (fun ω ↦ h * ξ ω) 2 P := hξ.const_mul h
  rw [hIndep'.variance_fun_add hY hξ', variance_const_mul]

/-! ### Section 4.1: Algorithm 1 Validation Estimators -/

/-- The validation LMC estimator $\hat{H}^{lmcp}$ computed in Algorithm 1 coincides with the
empirical LMC estimator $\hat{H}_{\mathrm{LMC}}$ evaluated on $(z^x_{\mathrm{val}},
z^x_{\mathrm{shuffle}}, y_{\mathrm{val}})$ (`CondEntropy.tex:250,389`). -/
theorem lmcP_eq_empiricalLMC {α : Type*} {N : ℕ} (qCond : α → ℝ → ℝ) (qMarg : ℝ → ℝ)
    (zVal : Fin N → α) (yVal : Fin N → ℝ) (perm : Equiv.Perm (Fin N)) :
    lmcP qCond qMarg zVal yVal perm =
      empiricalLMC qMarg qCond zVal (fun i ↦ zVal (perm i)) yVal := by
  rw [lmcP_def, knifeDP_def, knifeCP_def, empiricalLMC_def]
  simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, add_div]

/-- Whenever the cross-shuffled conditional negative log-likelihood is at least the validation
marginal differential entropy estimate $\hat{H}^{knifedp}$, Algorithm 1's underestimator
satisfies $\hat{H}^{lmcp} \le \hat{H}^{knifecp}$ (`CondEntropy.tex:386-390`). -/
theorem knifeCP_sub_lmcP_nonneg {α : Type*} {N : ℕ} (qCond : α → ℝ → ℝ) (qMarg : ℝ → ℝ)
    (zVal : Fin N → α) (yVal : Fin N → ℝ) (perm : Equiv.Perm (Fin N))
    (h_nonneg : knifeDP qMarg yVal ≤ -(∑ i, Real.log (qCond (zVal (perm i)) (yVal i))) / N) :
    lmcP qCond qMarg zVal yVal perm ≤ knifeCP qCond zVal yVal := by
  rw [lmcP_def]
  have h_sum :
      knifeDP qMarg yVal + (∑ i, Real.log (qCond (zVal (perm i)) (yVal i))) / N ≤ 0 := by
    have : (∑ i, Real.log (qCond (zVal (perm i)) (yVal i))) / N =
        -(-(∑ i, Real.log (qCond (zVal (perm i)) (yVal i))) / N) := by ring
    linarith
  linarith

/-! ### Section 5.1: Coefficient of Determination $R^2$ Bounds and Indicators -/

/-- For $N > 0$, `Statistics.varianceAccountedFor yHat y` expresses as $R^2(y, \hat{y}) =
1 - \varepsilon_{\mathrm{MSE}} / \sigma_y^2$ (`CondEntropy.tex:589,600`). -/
theorem rSquared_eq_one_sub_mse_div_var {N : ℕ} (hN : 0 < N) (y yHat : Fin N → ℝ) :
    Statistics.varianceAccountedFor yHat y =
      1 - empiricalMSE yHat (fun i ↦ i) y / ProbabilityTheory.sampleVariance y := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Statistics.varianceAccountedFor_def, Statistics.residualSumSquares_def,
    Statistics.totalSumSquares_def, empiricalMSE_def, ProbabilityTheory.sampleVariance_def,
    ProbabilityTheory.sampleCentralMoment_def, Fintype.card_fin,
    div_div_div_cancel_right₀ hN_ne]
  simp_rw [ProbabilityTheory.sampleMean_apply, Statistics.sampleMean_def]

/-- Any conditional-entropy MSE lower bound $\varepsilon_{\mathrm{MSE}} \ge \frac{1}{c} e^{2h}$
with $\sigma_y^2 > 0$ yields the upper bound $R^2(y, \hat{y}) \le
1 - \frac{e^{2h}}{c\,\sigma_y^2}$ (`CondEntropy.tex:600`). -/
theorem rSquared_le_of_mse_ge {N : ℕ} {y yHat : Fin N → ℝ} {c h : ℝ}
    (hy : 0 < ProbabilityTheory.sampleVariance y) (hc : 0 < c)
    (hmse : (1 / c) * Real.exp (2 * h) ≤ empiricalMSE yHat (fun i ↦ i) y) :
    Statistics.varianceAccountedFor yHat y ≤
      rSquaredEntropyBound c (ProbabilityTheory.sampleVariance y) h := by
  have _ := hc
  have hN : 0 < N := nat_pos_of_sampleVariance_pos hy
  rw [rSquared_eq_one_sub_mse_div_var hN, rSquaredEntropyBound_def]
  have h_div : Real.exp (2 * h) / (c * ProbabilityTheory.sampleVariance y) ≤
      empiricalMSE yHat (fun i ↦ i) y / ProbabilityTheory.sampleVariance y := by
    have h_eq : Real.exp (2 * h) / (c * ProbabilityTheory.sampleVariance y) =
        ((1 / c) * Real.exp (2 * h)) / ProbabilityTheory.sampleVariance y := by ring
    rw [h_eq]
    exact div_le_div_of_nonneg_right hmse hy.le
  linarith

/-- Gaussian conditional-entropy upper bound $R^2(y, \hat{y}) \le
1 - \frac{e^{2h}}{2\pi e\,\sigma_y^2}$ (`CondEntropy.tex:123,591-600`). -/
theorem rSquared_le_gaussian_bound {N : ℕ} {y yHat : Fin N → ℝ} {h : ℝ}
    (hy : 0 < ProbabilityTheory.sampleVariance y)
    (hmse : (1 / (2 * Real.pi * Real.exp 1)) * Real.exp (2 * h) ≤
      empiricalMSE yHat (fun i ↦ i) y) :
    Statistics.varianceAccountedFor yHat y ≤
      rSquaredEntropyBound (2 * Real.pi * Real.exp 1) (ProbabilityTheory.sampleVariance y) h :=
  rSquared_le_of_mse_ge hy (by positivity) hmse

/-- Uniform-noise conditional-entropy upper bound $R^2(y, \hat{y}) \le
1 - \frac{e^{2h}}{12\,\sigma_y^2}$ (`CondEntropy.tex:595,600`). -/
theorem rSquared_le_uniform_bound {N : ℕ} {y yHat : Fin N → ℝ} {h : ℝ}
    (hy : 0 < ProbabilityTheory.sampleVariance y)
    (hmse : (1 / 12) * Real.exp (2 * h) ≤ empiricalMSE yHat (fun i ↦ i) y) :
    Statistics.varianceAccountedFor yHat y ≤
      rSquaredIndicator (ProbabilityTheory.sampleVariance y) h := by
  rw [rSquaredIndicator_def]
  exact rSquared_le_of_mse_ge hy (by norm_num) hmse

/-- Monotonicity of the empirical predictability indicators: when $\sigma_y^2 > 0$ and
$\hat{H}^{lmcp} \le \hat{H}^{knifecp} \le \hat{H}^{knifedp}$, we have
$R^2_{knifedp} \le R^2_{knifecp} \le R^2_{lmcp}$ (`CondEntropy.tex:618`). -/
theorem rSquaredIndicator_mono {sigmaYSq hLmc hKnifeCP hKnifeDP : ℝ}
    (hσ : 0 < sigmaYSq) (h1 : hLmc ≤ hKnifeCP) (h2 : hKnifeCP ≤ hKnifeDP) :
    rSquaredIndicator sigmaYSq hKnifeDP ≤ rSquaredIndicator sigmaYSq hKnifeCP ∧
      rSquaredIndicator sigmaYSq hKnifeCP ≤ rSquaredIndicator sigmaYSq hLmc := by
  simp only [rSquaredIndicator_def, rSquaredEntropyBound_def]
  have hden : 0 < 12 * sigmaYSq := by positivity
  have hexp1 : Real.exp (2 * hLmc) ≤ Real.exp (2 * hKnifeCP) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp2 : Real.exp (2 * hKnifeCP) ≤ Real.exp (2 * hKnifeDP) :=
    Real.exp_le_exp.mpr (by linarith)
  refine ⟨?_, ?_⟩
  · have hdiv : Real.exp (2 * hKnifeCP) / (12 * sigmaYSq) ≤
        Real.exp (2 * hKnifeDP) / (12 * sigmaYSq) :=
      div_le_div_of_nonneg_right hexp2 hden.le
    linarith
  · have hdiv : Real.exp (2 * hLmc) / (12 * sigmaYSq) ≤
        Real.exp (2 * hKnifeCP) / (12 * sigmaYSq) :=
      div_le_div_of_nonneg_right hexp1 hden.le
    linarith

/-- Coincidence of the three $R^2$ indicators when $\hat{H}^{knifedp} = \hat{H}^{knifecp} =
\hat{H}^{lmcp}$ (`CondEntropy.tex:620`). -/
theorem rSquaredIndicator_eq_of_eq {sigmaYSq hLmc hKnifeCP hKnifeDP : ℝ}
    (h1 : hKnifeDP = hKnifeCP) (h2 : hKnifeCP = hLmc) :
    rSquaredIndicator sigmaYSq hKnifeDP = rSquaredIndicator sigmaYSq hKnifeCP ∧
      rSquaredIndicator sigmaYSq hKnifeCP = rSquaredIndicator sigmaYSq hLmc := by
  simp [h1, h2]

end Papers.arxiv_2406_03824
