module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kirch, Alexander Meier, Renate
   Meyer, Yifu Tang, "Asymptotic considerations in a Bayesian linear model with
   nonparametrically modelled time series innovations", arXiv:2409.16207 (v1),
   https://arxiv.org/abs/2409.16207. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2409_16207.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2409_16207.DesignSpectral
import Papers.arxiv_2409_16207.GhosalNonIID
import Papers.arxiv_2409_16207.PriorKLNeighborhood
import Papers.arxiv_2409_16207.ToeplitzWhittle
import Papers.arxiv_2409_16207.WhittleHellinger
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Joint Hellinger Posterior Contraction and Nuisance Spectral Concentration

This module proves Theorem 6 (`\label{lemma:jointHellinger}`) and the nuisance-factor
concentration corollary (`BvM.tex` L1171–1174) of Claudia Kirch, Alexander Meier, Renate Meyer,
and Yifu Tang, *"Asymptotic considerations in a Bayesian linear model with nonparametrically
modelled time series innovations"* (`arXiv:2409.16207v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2409.16207».whittleSemiHellingerSq_le_norm_add`: Lipschitz upper bound on
  `whittleSemiHellingerSq` in terms of `‖f₁ - f₂‖` and `n^{-1/2} ‖X_n‖ ‖θ₁ - θ₂‖`.
- `Papers.«arxiv-2409.16207».tendsto_whittleJointPosterior_hellinger_whittleLaw`,
  `Papers.«arxiv-2409.16207».tendsto_whittleJointPosterior_hellinger_trueObsLaw`: Theorem 6,
  polynomial Hellinger contraction at rate `n^{-s}` for `0 < s < (a - 1) / (2a)` in
  `P_{W;0}^n`- and `P₀^n`-probability.
- `Papers.«arxiv-2409.16207».isProbabilityMeasure_whittleJointPosterior`,
  `Papers.«arxiv-2409.16207».whittleJointPosterior_real_univ_prod_specTruncSet`: probability and
  truncation-support properties of `whittleJointPosterior`.
- `Papers.«arxiv-2409.16207».tendsto_whittleJointPosterior_nuisanceConcSet_whittleLaw`,
  `Papers.«arxiv-2409.16207».tendsto_whittleJointPosterior_nuisanceConcSet_trueObsLaw`: posterior
  concentration on `ℝ^r × ℋ_n` (`nuisanceConcSet`) in `P_{W;0}^n`- and `P₀^n`-probability.

## Source correspondence

- `BvM.tex` (`arXiv:2409.16207v1`):
  `\label{lemma:jointHellinger}` (L874–962) and L1166–1174.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16207

open Asymptotics Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace Topology

/-! ### 1. Semiparametric Whittle Hellinger Upper Bound -/

section HellingerUpperBound

private lemma norm_freqDesign_mul_sub_le {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin r)) : ‖(freqDesign X).toEuclideanLin v‖ ≤ ‖X‖ * ‖v‖ := by
  rw [show (freqDesign X).toEuclideanLin v = freqObs (X.toEuclideanLin v) by
      rw [freqObs_apply, freqDesign_def, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
        LinearMap.comp_apply], norm_freqObs]
  simpa only [Matrix.l2_opNorm_def] using
    ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) X).le_opNorm v

/-- Upper bound on the average squared Whittle Hellinger distance: whenever `0 < τ₀` and
`τ₀ ≤ f₁, f₂` on `whittleFreq n`,
`d_{n,H}^2((θ₁, f₁), (θ₂, f₂)) ≤ C_H * (‖f₁ - f₂‖_∞ + n^{-1/2} ‖X_n‖ ‖θ₁ - θ₂‖)`. -/
theorem whittleSemiHellingerSq_le_norm_add {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin r)) {f₁ f₂ : SpecFun} {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hf₁ : ∀ j : Fin n, τ₀ ≤ f₁ (whittleFreq n j))
    (hf₂ : ∀ j : Fin n, τ₀ ≤ f₂ (whittleFreq n j)) :
    whittleSemiHellingerSq X (θ₁, f₁) (θ₂, f₂) ≤
      max (1 / (2 * Real.sqrt 2 * (2 * Real.pi * τ₀)))
          (1 / (2 * Real.sqrt (2 * (2 * Real.pi * τ₀)))) * max (2 * Real.pi) 1 *
        (‖f₁ - f₂‖ + (1 / Real.sqrt (n : ℝ)) * ‖X‖ * ‖θ₁ - θ₂‖) := by
  set K : ℝ := max (1 / (2 * Real.sqrt 2 * (2 * Real.pi * τ₀)))
    (1 / (2 * Real.sqrt (2 * (2 * Real.pi * τ₀))))
  have hK_nn : 0 ≤ K := le_max_of_le_left (by positivity)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [whittleSemiHellingerSq_def, Nat.cast_zero, inv_zero, zero_mul]; positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set u : EuclideanSpace ℝ (Fin n) := (freqDesign X).toEuclideanLin (θ₁ - θ₂)
  have hcoord : ∀ j : Fin n, densityHellingerSq volume (whittleCoordPDFReal X θ₁ f₁ j)
      (whittleCoordPDFReal X θ₂ f₂ j) ≤ K * (2 * Real.pi * ‖f₁ - f₂‖ + |u j|) := fun j ↦ by
    rw [whittleCoordPDFReal_def, whittleCoordPDFReal_def]
    have h1 := densityHellingerSq_gaussianPDFReal_le (((freqDesign X).toEuclideanLin θ₁) j)
      (((freqDesign X).toEuclideanLin θ₂) j) (mul_pos Real.two_pi_pos hτ₀)
      (mul_le_mul_of_nonneg_left (hf₁ j) Real.two_pi_pos.le)
      (mul_le_mul_of_nonneg_left (hf₂ j) Real.two_pi_pos.le)
    have hdv : |2 * Real.pi * f₁ (whittleFreq n j) - 2 * Real.pi * f₂ (whittleFreq n j)| ≤
        2 * Real.pi * ‖f₁ - f₂‖ := by
      rw [← mul_sub, ← ContinuousMap.sub_apply, abs_mul, abs_of_pos Real.two_pi_pos]
      exact mul_le_mul_of_nonneg_left
        (Real.norm_eq_abs _ ▸ (f₁ - f₂).norm_coe_le_norm _) Real.two_pi_pos.le
    rw [show |((freqDesign X).toEuclideanLin θ₁) j - ((freqDesign X).toEuclideanLin θ₂) j| =
        |u j| by dsimp only [u]; rw [map_sub, PiLp.sub_apply]] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hdv le_rfl) hK_nn)
  have hcs : ∑ j : Fin n, |u j| ≤ Real.sqrt (n : ℝ) * ‖u‖ := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) (|u ·|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h1
    have hsq : ∑ j : Fin n, |u j| ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rwa [hsq, Real.sqrt_sq (norm_nonneg u)] at h1
  calc whittleSemiHellingerSq X (θ₁, f₁) (θ₂, f₂)
      ≤ (n : ℝ)⁻¹ * (K * ((n : ℝ) * (2 * Real.pi * ‖f₁ - f₂‖) +
          Real.sqrt (n : ℝ) * (‖X‖ * ‖θ₁ - θ₂‖))) := by
        rw [whittleSemiHellingerSq_def]; refine mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum fun j _ ↦ hcoord j).trans ?_) (by positivity)
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hcs.trans (mul_le_mul_of_nonneg_left
          (norm_freqDesign_mul_sub_le X (θ₁ - θ₂)) (Real.sqrt_nonneg _)))) hK_nn
    _ = K * (2 * Real.pi * ‖f₁ - f₂‖ + (1 / Real.sqrt (n : ℝ)) * ‖X‖ * ‖θ₁ - θ₂‖) := by
        have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        field_simp; ring_nf; rw [Real.sq_sqrt hn_pos.le]
    _ ≤ K * max (2 * Real.pi) 1 *
          (‖f₁ - f₂‖ + (1 / Real.sqrt (n : ℝ)) * ‖X‖ * ‖θ₁ - θ₂‖) := by
        rw [mul_assoc K]; refine mul_le_mul_of_nonneg_left ?_ hK_nn; rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (le_mul_of_one_le_left (by positivity) (le_max_right _ _))

end HellingerUpperBound

/-! ### 2. Measurability, Sieve Covering, Tails, and Theorem 6 (`lemma:jointHellinger`) -/

section JointHellingerContraction

private lemma measurable_freqObs (n : ℕ) : Measurable (freqObs (n := n)) := by
  rw [show (freqObs (n := n)) = Matrix.toEuclideanCLM (𝕜 := ℝ) (realDFTMatrix n) by
    ext z i; rw [freqObs_apply, Matrix.toEuclideanCLM_apply]]
  fun_prop

private lemma measurableSet_whittleKLBall_gridLower {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    {q₀ : EuclideanSpace ℝ (Fin r) × SpecFun} (hq₀ : ∀ ω : SpecDom, 0 < q₀.2 ω)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (barε : ℝ) :
    MeasurableSet (whittleKLBall X (Set.univ ×ˢ specGridLowerSet n τ₀) q₀ barε) := by
  let Ω := (EuclideanSpace ℝ (Fin r) × SpecFun) × EuclideanSpace ℝ (Fin n)
  let g₀ : Ω → ℝ := fun p ↦
    (1 / 2 : ℝ) * (∑ j : Fin n, Real.log (2 * Real.pi * p.1.2 (whittleFreq n j))) -
      (1 / 2 : ℝ) * Real.log (whittleDiag n q₀.2).det -
      (1 / 2 : ℝ) * ⟪p.2 - (freqDesign X).toEuclideanLin q₀.1,
        (whittleDiag n q₀.2)⁻¹.toEuclideanLin (p.2 - (freqDesign X).toEuclideanLin q₀.1)⟫ +
      (1 / 2 : ℝ) * ∑ j : Fin n, (p.2 j - ((freqDesign X).toEuclideanLin p.1.1) j) ^ 2 /
        (2 * Real.pi * p.1.2 (whittleFreq n j))
  have hm_ev (j : Fin n) : Measurable (fun p : Ω ↦ 2 * Real.pi * p.1.2 (whittleFreq n j)) :=
    (by fun_prop : Continuous fun p : Ω ↦ 2 * Real.pi * p.1.2 (whittleFreq n j)).measurable
  have hg₀ : Measurable g₀ := by
    have hm_m (j : Fin n) :
        Measurable (fun p : Ω ↦ (p.2 j - ((freqDesign X).toEuclideanLin p.1.1) j) ^ 2) :=
      (((PiLp.continuous_apply 2 _ j).comp continuous_snd).sub
        ((PiLp.continuous_apply 2 _ j).comp ((LinearMap.continuous_of_finiteDimensional _).comp
          (continuous_fst.comp continuous_fst)))).pow 2 |>.measurable
    have hm_q : Measurable (fun p : Ω ↦ ⟪p.2 - (freqDesign X).toEuclideanLin q₀.1,
        (whittleDiag n q₀.2)⁻¹.toEuclideanLin (p.2 - (freqDesign X).toEuclideanLin q₀.1)⟫) :=
      ((continuous_snd.sub continuous_const).inner
        ((LinearMap.continuous_of_finiteDimensional _).comp
          (continuous_snd.sub continuous_const))).measurable
    exact (((measurable_const.mul (Finset.measurable_sum Finset.univ
      fun j _ ↦ Real.measurable_log.comp (hm_ev j))).sub measurable_const).sub
      (measurable_const.mul hm_q)).add (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun j _ ↦ (hm_m j).div (hm_ev j)))
  let P₀ := whittleFreqLaw X q₀.1 q₀.2
  have : IsProbabilityMeasure P₀ := by dsimp only [P₀]; rw [whittleFreqLaw_def]; infer_instance
  let mRaw : EuclideanSpace ℝ (Fin r) × SpecFun → ℝ := fun q ↦ ∫ z, g₀ (q, z) ∂P₀
  have hmRaw : Measurable mRaw := (hg₀.stronglyMeasurable.integral_prod_right').measurable
  let vRaw : EuclideanSpace ℝ (Fin r) × SpecFun → ℝ := fun q ↦ ∫ z, (g₀ (q, z) - mRaw q) ^ 2 ∂P₀
  have hvRaw : Measurable vRaw := (((hg₀.sub (hmRaw.comp measurable_fst)).pow_const
    2).stronglyMeasurable.integral_prod_right').measurable
  have hS₀_pd : (whittleDiag n q₀.2).PosDef := whittleDiag_posDef n hq₀
  have heq_g₀ : ∀ q ∈ Set.univ ×ˢ specGridLowerSet n τ₀, ∀ z : EuclideanSpace ℝ (Fin n),
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal
          ((freqDesign X).toEuclideanLin q₀.1) (whittleDiag n q₀.2) z /
        TauCeti.Probability.multivariateGaussianPDFReal
          ((freqDesign X).toEuclideanLin q.1) (whittleDiag n q.2) z) = g₀ (q, z) := by
    intro q hq z; let v : Fin n → ℝ := fun j ↦ 2 * Real.pi * q.2 (whittleFreq n j)
    have hv_pos : ∀ j : Fin n, 0 < v j := fun j ↦
      mul_pos Real.two_pi_pos (lt_of_lt_of_le hτ₀ (mem_specGridLowerSet_iff.mp hq.2 j))
    have hS_pd : (whittleDiag n q.2).PosDef := whittleDiag_def n q.2 ▸
      Matrix.posDef_diagonal_iff.mpr hv_pos
    have hinvS : (whittleDiag n q.2)⁻¹ = Matrix.diagonal (fun j ↦ (v j)⁻¹) :=
      Matrix.inv_eq_left_inv <| by
        rw [whittleDiag_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        exact congrArg Matrix.diagonal (funext fun j ↦ inv_mul_cancel₀ (hv_pos j).ne')
    have hquadS : ⟪z - (freqDesign X).toEuclideanLin q.1,
        (whittleDiag n q.2)⁻¹.toEuclideanLin (z - (freqDesign X).toEuclideanLin q.1)⟫ =
        ∑ j : Fin n, (z j - ((freqDesign X).toEuclideanLin q.1) j) ^ 2 / v j := by
      rw [hinvS, PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlin : ((Matrix.diagonal fun k ↦ (v k)⁻¹).toEuclideanLin
          (z - (freqDesign X).toEuclideanLin q.1)) j =
          (v j)⁻¹ * (z j - ((freqDesign X).toEuclideanLin q.1) j) := by
        change (Matrix.diagonal (fun k ↦ (v k)⁻¹) *ᵥ _) j = _; simp [Matrix.mulVec_diagonal]
      rw [hlin, PiLp.sub_apply]; simp only [RCLike.inner_apply, conj_trivial]
      field_simp [(hv_pos j).ne']
    have hdet₀ := hS₀_pd.det_pos; have hdet := hS_pd.det_pos
    have hlog_det : Real.log ((whittleDiag n q₀.2).det ^ (-(1 : ℝ) / 2) /
          (whittleDiag n q.2).det ^ (-(1 : ℝ) / 2)) = (1 / 2 : ℝ) * (∑ j : Fin n, Real.log (v j)) -
          (1 / 2 : ℝ) * Real.log (whittleDiag n q₀.2).det := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hdet₀, Real.log_rpow hdet,
        show (whittleDiag n q.2).det = ∏ j : Fin n, v j by
          rw [whittleDiag_def, Matrix.det_diagonal],
        Real.log_prod fun j _ ↦ (hv_pos j).ne']; ring
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only; rw [mul_div_mul_comm, mul_div_mul_left _ _ (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp, hlog_det, hquadS]; dsimp only [g₀, v]; ring
  rw [show whittleKLBall X (Set.univ ×ˢ specGridLowerSet n τ₀) q₀ barε =
      (Set.univ ×ˢ specGridLowerSet n τ₀) ∩
        ({q | (n : ℝ)⁻¹ * mRaw q < barε ^ 2} ∩ {q | (n : ℝ)⁻¹ * vRaw q < barε ^ 2}) by
    ext q; simp only [mem_whittleKLBall_iff, mem_inter_iff]; refine and_congr_right fun hq ↦ ?_
    have hzq : AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) ↦ g₀ (q, z)) P₀ :=
      (hg₀.comp (measurable_const.prodMk measurable_id)).aemeasurable
    rw [whittleKLDensity_def, whittleKLVar_def]; simp_rw [heq_g₀ q hq]
    rw [ProbabilityTheory.variance_eq_integral hzq]; rfl]
  exact (MeasurableSet.univ.prod (measurableSet_specGridLowerSet n τ₀)).inter
    ((measurableSet_lt (measurable_const.mul hmRaw) measurable_const).inter
      (measurableSet_lt (measurable_const.mul hvRaw) measurable_const))

private lemma eventually_rpow_div_log_ge {α : ℝ} (hα : 0 < α) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M ≤ (n : ℝ) ^ α / Real.log (n : ℝ) := by
  have hm_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  filter_upwards [((isLittleO_log_rpow_atTop hα).comp_tendsto tendsto_natCast_atTop_atTop).bound
    (inv_pos.mpr hm_pos), eventually_ge_atTop 2] with n hn _
  dsimp only [Function.comp_def] at hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (by positivity)] at hn
  have hle : Real.log (n : ℝ) * max M 1 ≤ (n : ℝ) ^ α :=
    (mul_le_mul_of_nonneg_right hn hm_pos.le).trans_eq (by field_simp [hm_pos.ne'])
  exact (le_max_left M 1).trans ((le_div_iff₀ hlog_pos).mpr (by linarith))

private lemma tendsto_exp_neg_mul_rpow_div_log {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ α / Real.log (n : ℝ))) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun M ↦ ?_)
  filter_upwards [eventually_rpow_div_log_ge hα (-M / c), eventually_ge_atTop 2] with n hn _
  have h1 := (mul_le_mul_of_nonneg_left hn hc.le).trans_eq (mul_div_assoc' _ _ _)
  rw [mul_div_cancel₀ (-M) hc.ne'] at h1; linarith [show -c * (n : ℝ) ^ α / Real.log (n : ℝ) =
    -(c * (n : ℝ) ^ α / Real.log (n : ℝ)) by ring]

private lemma tendsto_exp_neg_mul_rpow {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ α)) atTop (𝓝 0) := by
  simp_rw [neg_mul]; exact Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp
    (Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop))

private lemma mul_rpow_neg_sq {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    (n : ℝ) * ((n : ℝ) ^ (-s)) ^ 2 = (n : ℝ) ^ (1 - 2 * s) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.rpow_natCast ((n : ℝ) ^ (-s)), ← Real.rpow_mul hn_pos.le]
  conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
  rw [← Real.rpow_add hn_pos]; congr 1; ring

private def bvmHellingerConst (τ₀ : ℝ) : ℝ :=
  max (1 / (2 * Real.sqrt 2 * (2 * Real.pi * τ₀)))
      (1 / (2 * Real.sqrt (2 * (2 * Real.pi * τ₀)))) * max (2 * Real.pi) 1

private lemma bvmHellingerConst_pos {τ₀ : ℝ} (hτ₀ : 0 < τ₀) : 0 < bvmHellingerConst τ₀ := by
  dsimp only [bvmHellingerConst]; positivity

private lemma exists_bvmJointSieve_cover {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    {τ₀ τ₁ ε R : ℝ} {K : ℕ} (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ ≤ τ₁) (hε : 0 < ε) (hR : 0 < R)
    (hK : 1 ≤ K) (hn : 1 ≤ n) :
    let C_H := bvmHellingerConst τ₀; let δ_f := ε ^ 2 / (1250 * C_H)
    let δ_θ := Real.sqrt (n : ℝ) * ε ^ 2 / (1250 * C_H * max 1 ‖X‖)
    ∃ S : Finset (EuclideanSpace ℝ (Fin r) × SpecFun),
      (↑S : Set (EuclideanSpace ℝ (Fin r) × SpecFun)) ⊆ bvmJointSieve r τ₀ τ₁ R K ∧
      (S.card : ℝ) ≤ (1 + 2 * R / δ_θ) ^ r *
        ((K : ℝ) * ((⌈2 * (K : ℝ) * τ₁ / δ_f⌉₊ : ℝ) + 1) ^ K) ∧
      ∀ q ∈ bvmJointSieve r τ₀ τ₁ R K, ∃ q₁ ∈ S, whittleSemiHellingerDist X q q₁ ≤ ε / 25 := by
  intro C_H δ_f δ_θ
  have hCH_pos : 0 < C_H := bvmHellingerConst_pos hτ₀
  have hδf_pos : 0 < δ_f := by positivity
  have hδθ_pos : 0 < δ_θ := by have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
  let R_nn : ℝ≥0 := ⟨R, hR.le⟩; let δθ_nn : ℝ≥0 := ⟨δ_θ, hδθ_pos.le⟩
  have hsub_ball : bvmParamSieve r R ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) (R_nn : ℝ) := fun θ hθ ↦ by
    rw [mem_bvmParamSieve_iff] at hθ; rw [Metric.mem_closedBall, dist_zero_right]; exact hθ.le
  obtain ⟨S_θ, hSθ_sub, hSθ_cov, hSθ_card⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
    (NNReal.coe_ne_zero.mp hδθ_pos.ne' : δθ_nn ≠ 0) hsub_ball
  obtain ⟨S_f, hSf_sub, hSf_card, hSf_cov⟩ := exists_finset_cover_bvmSpecSieve hτ₀ hτ₀₁ hK hδf_pos
  refine ⟨S_θ ×ˢ S_f, ?_, ?_, ?_⟩
  · intro q hq; rw [Finset.mem_coe, Finset.mem_product] at hq
    exact mem_bvmJointSieve_iff.mpr ⟨hSθ_sub hq.1, hSf_sub hq.2⟩
  · rw [finrank_euclideanSpace_fin] at hSθ_card; rw [Finset.card_product, Nat.cast_mul]
    exact mul_le_mul hSθ_card (by exact_mod_cast hSf_card) (Nat.cast_nonneg _) (by positivity)
  · intro q hq; rw [mem_bvmJointSieve_iff] at hq
    obtain ⟨θ₁, hθ₁_mem, hθ₁_ed⟩ := hSθ_cov hq.1; obtain ⟨f₁, hf₁_mem, hf₁_n⟩ := hSf_cov q.2 hq.2
    have hθ₁_dist : ‖q.1 - θ₁‖ ≤ δ_θ := by
      rw [← dist_eq_norm, ← ENNReal.ofReal_le_ofReal_iff hδθ_pos.le, ← edist_dist]
      rwa [ENNReal.coe_nnreal_eq] at hθ₁_ed
    have h1 := whittleSemiHellingerSq_le_norm_add X q.1 θ₁ hτ₀
      (fun j ↦ (mem_specTruncSet_iff.mp (mem_bvmSpecSieve_iff.mp hq.2).2).2.1 _)
      (fun j ↦ (mem_specTruncSet_iff.mp (mem_bvmSpecSieve_iff.mp (hSf_sub hf₁_mem)).2).2.1 _)
    have hterm2 : (1 / Real.sqrt (n : ℝ)) * ‖X‖ * ‖q.1 - θ₁‖ ≤ δ_f := by
      have hm_pos : 0 < max 1 ‖X‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      calc (1 / Real.sqrt (n : ℝ)) * ‖X‖ * ‖q.1 - θ₁‖
          ≤ (1 / Real.sqrt (n : ℝ)) * max 1 ‖X‖ * δ_θ := mul_le_mul (mul_le_mul_of_nonneg_left
            (le_max_right 1 ‖X‖) (by positivity)) hθ₁_dist (norm_nonneg _) (by positivity)
        _ = δ_f := by dsimp only [δ_θ, δ_f]; field_simp [hs_pos.ne', hm_pos.ne', hCH_pos.ne']
    refine ⟨(θ₁, f₁), Finset.mem_product.mpr ⟨hθ₁_mem, hf₁_mem⟩, ?_⟩
    rw [whittleSemiHellingerDist_def]
    exact (Real.sqrt_le_sqrt (h1.trans ((mul_le_mul_of_nonneg_left (add_le_add hf₁_n hterm2)
      hCH_pos.le).trans_eq (by dsimp only [δ_f]; field_simp [hCH_pos.ne']; ring)))).trans_eq
      (Real.sqrt_sq (by positivity))

private lemma tendsto_bvmJointSieve_typeI {r : ℕ} [NeZero r]
    {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ} (hX : IsDesignMatrixAssump X)
    {τ₀ τ₁ s : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁) (hs₀ : 0 < s) (hs_half : s < 1 / 2)
    (S : ℕ → Finset (EuclideanSpace ℝ (Fin r) × SpecFun))
    (hcard : ∀ᶠ n : ℕ in atTop,
      let C_H := bvmHellingerConst τ₀; let ε := (n : ℝ) ^ (-s)
      let R := Real.exp ((1 / (100 * (r : ℝ))) * (n : ℝ) * ε ^ 2)
      let K := ⌊(1 / 400 : ℝ) * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)⌋₊
      let δ_f := ε ^ 2 / (1250 * C_H)
      let δ_θ := Real.sqrt (n : ℝ) * ε ^ 2 / (1250 * C_H * max 1 ‖X n‖)
      ((S n).card : ℝ) ≤ (1 + 2 * R / δ_θ) ^ r *
        ((K : ℝ) * ((⌈2 * (K : ℝ) * τ₁ / δ_f⌉₊ : ℝ) + 1) ^ K)) :
    Tendsto (fun n : ℕ ↦
      ((S n).card : ℝ) * Real.exp (-(36 / 625) * (n : ℝ) * ((n : ℝ) ^ (-s)) ^ 2)) atTop (𝓝 0) := by
  have hs_pow : 0 < 1 - 2 * s := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  set C_H : ℝ := bvmHellingerConst τ₀; have hCH_pos : 0 < C_H := bvmHellingerConst_pos hτ₀
  obtain ⟨B, _, hB_ev⟩ := exists_opNorm_design_le_sqrt hX
  let C_θ : ℝ := 1 + 2500 * C_H * max 1 B; let C_f : ℝ := 2500 * τ₁ * C_H + 2
  have hθ_pref_ev : ∀ᶠ n : ℕ in atTop,
      (C_θ * (n : ℝ)) ^ r ≤ Real.exp ((1 / 100 : ℝ) * (n : ℝ) ^ (1 - 2 * s)) := by
    have hlo := ((isLittleO_rpow_exp_atTop ((r : ℝ) / (1 - 2 * s))).comp_tendsto
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 100)
        ((tendsto_rpow_atTop hs_pow).comp tendsto_natCast_atTop_atTop))).const_mul_left
      (C_θ ^ r * (100 : ℝ) ^ ((r : ℝ) / (1 - 2 * s)))
    filter_upwards [hlo.bound zero_lt_one, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    dsimp only [Function.comp_def] at hn
    rwa [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
      mul_div_cancel₀ _ hs_pow.ne', Real.rpow_natCast, mul_assoc,
      ← mul_assoc ((100 : ℝ) ^ _), ← Real.mul_rpow (by positivity) (by positivity),
      show (100 : ℝ) * (1 / 100) = 1 by norm_num, Real.one_rpow, one_mul, ← mul_pow] at hn
  have hlog_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  have hbd_ev : ∀ᶠ n : ℕ in atTop,
      ((S n).card : ℝ) * Real.exp (-(36 / 625) * (n : ℝ) * ((n : ℝ) ^ (-s)) ^ 2) ≤
        Real.exp (-(69 / 2500 : ℝ) * (n : ℝ) ^ (1 - 2 * s)) := by
    filter_upwards [hcard, hB_ev, hθ_pref_ev, hlog_ev, eventually_ge_atTop 1,
      eventually_ge_atTop (Nat.ceil C_f)] with n hcard_le hXn hpref hlog_ge1 hn1 hnCf
    dsimp only at hcard_le
    set ε : ℝ := (n : ℝ) ^ (-s); set ρ₁ : ℝ := 1 / (100 * (r : ℝ)); set ρ₂ : ℝ := 1 / 400
    set R : ℝ := Real.exp (ρ₁ * (n : ℝ) * ε ^ 2)
    set K : ℕ := ⌊ρ₂ * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)⌋₊
    set δ_f : ℝ := ε ^ 2 / (1250 * C_H)
    set δ_θ : ℝ := Real.sqrt (n : ℝ) * ε ^ 2 / (1250 * C_H * max 1 ‖X n‖)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
    have h2s_le : (n : ℝ) ^ (2 * s) ≤ (n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith : 2 * s ≤ 1)
    have hinv_rpow : (ε ^ 2)⁻¹ = (n : ℝ) ^ (2 * s) := by
      dsimp only [ε]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_neg hn_pos.le]; congr 1; ring
    have hθ_inv_le : δ_θ⁻¹ ≤ 1250 * C_H * max 1 B * (n : ℝ) := by
      have h1_sqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by simpa using Real.sqrt_le_sqrt hn_ge1
      have hm_le : max 1 ‖X n‖ / Real.sqrt (n : ℝ) ≤ max 1 B := (div_le_iff₀
        (Real.sqrt_pos.mpr hn_pos)).mpr (max_le (by nlinarith [le_max_left (1 : ℝ) B])
        (hXn.trans (mul_le_mul_of_nonneg_right (le_max_right 1 B) (Real.sqrt_nonneg _))))
      rw [show δ_θ⁻¹ = 1250 * C_H * (max 1 ‖X n‖ / Real.sqrt (n : ℝ)) * (ε ^ 2)⁻¹ by
        dsimp only [δ_θ]; field_simp, hinv_rpow]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hm_le (by positivity)) h2s_le (by positivity)
        (by positivity)
    have hθ_card : (1 + 2 * R / δ_θ) ^ r ≤ Real.exp ((1 / 50 : ℝ) * (n : ℝ) ^ (1 - 2 * s)) := by
      have h2 := mul_le_mul_of_nonneg_left hθ_inv_le (by positivity : 0 ≤ 2 * R)
      rw [← div_eq_mul_inv] at h2
      have hR_ge1 : 1 ≤ R := Real.one_le_exp (by positivity)
      have hθ_base : 1 + 2 * R / δ_θ ≤ C_θ * (n : ℝ) * R := (add_le_add
        (one_le_mul_of_one_le_of_one_le hn_ge1 hR_ge1) h2).trans_eq (by dsimp only [C_θ]; ring)
      calc (1 + 2 * R / δ_θ) ^ r ≤ (C_θ * (n : ℝ) * R) ^ r :=
            pow_le_pow_left₀ (by positivity) hθ_base r
        _ = (C_θ * (n : ℝ)) ^ r * Real.exp ((1 / 100 : ℝ) * (n : ℝ) ^ (1 - 2 * s)) := by
            rw [mul_pow]; congr 1; dsimp only [R]; rw [← Real.exp_nat_mul,
              show (r : ℝ) * (ρ₁ * (n : ℝ) * ε ^ 2) = (r : ℝ) * ρ₁ * ((n : ℝ) * ε ^ 2) by ring,
              mul_rpow_neg_sq hn1 s]; congr 1; dsimp only [ρ₁]; field_simp [hr_pos.ne']
        _ ≤ Real.exp ((1 / 50 : ℝ) * (n : ℝ) ^ (1 - 2 * s)) := by
            rw [show (1 / 50 : ℝ) * (n : ℝ) ^ (1 - 2 * s) = (1 / 100 : ℝ) * (n : ℝ) ^ (1 - 2 * s) +
              (1 / 100 : ℝ) * (n : ℝ) ^ (1 - 2 * s) by ring, Real.exp_add]
            exact mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
    have hK_le_n : (K : ℝ) ≤ (n : ℝ) := by
      have h12s_le : (n : ℝ) ^ (1 - 2 * s) ≤ (n : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith : 1 - 2 * s ≤ 1)
      exact (Nat.floor_le (by positivity)).trans ((div_le_iff₀ hlog_pos).mpr
        (by dsimp only [ρ₂]; linarith [mul_le_mul_of_nonneg_left hlog_ge1 hn_pos.le]))
    have hceil_le : (⌈2 * (K : ℝ) * τ₁ / δ_f⌉₊ : ℝ) + 1 ≤ (n : ℝ) ^ 3 := by
      have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (K : ℝ) * τ₁ / δ_f)
      have h2 : 2 * (K : ℝ) * τ₁ / δ_f ≤ 2500 * τ₁ * C_H * (n : ℝ) ^ 2 := by
        dsimp only [δ_f]; rw [div_div_eq_mul_div, div_eq_mul_inv _ (ε ^ 2), hinv_rpow]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hK_le_n zero_le_two) hτ₁.le) (by positivity)) h2s_le
          (by positivity) (by positivity)).trans_eq (by ring)
      have hCf_n : C_f ≤ (n : ℝ) := (Nat.le_ceil C_f).trans (by exact_mod_cast hnCf)
      dsimp only [C_f] at hCf_n; nlinarith [show (1 : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith]
    have hf_card : (K : ℝ) * ((⌈2 * (K : ℝ) * τ₁ / δ_f⌉₊ : ℝ) + 1) ^ K ≤
        Real.exp ((1 / 100 : ℝ) * (n : ℝ) ^ (1 - 2 * s)) := by
      rcases Nat.eq_zero_or_pos K with hK0 | hK_pos
      · simp [hK0, (Real.exp_pos _).le]
      · calc (K : ℝ) * ((⌈2 * (K : ℝ) * τ₁ / δ_f⌉₊ : ℝ) + 1) ^ K
            ≤ (n : ℝ) ^ K * ((n : ℝ) ^ 3) ^ K := mul_le_mul
              (hK_le_n.trans (le_self_pow₀ hn_ge1 hK_pos.ne'))
              (pow_le_pow_left₀ (by positivity) hceil_le _) (by positivity) (by positivity)
          _ = Real.exp ((K : ℝ) * (4 * Real.log (n : ℝ))) := by
              rw [← mul_pow, show (n : ℝ) * (n : ℝ) ^ 3 = (n : ℝ) ^ 4 by ring, ← pow_mul,
                ← Real.rpow_natCast (n : ℝ), Real.rpow_def_of_pos hn_pos]; congr 1; push_cast; ring
          _ ≤ Real.exp ((1 / 100 : ℝ) * (n : ℝ) ^ (1 - 2 * s)) := Real.exp_le_exp.mpr
              ((mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans_eq
                (by dsimp only [ρ₂]; field_simp [hlog_pos.ne']; ring))
    exact (mul_le_mul (hcard_le.trans (mul_le_mul hθ_card hf_card (by positivity)
      (Real.exp_pos _).le)) (le_of_eq <| by rw [mul_assoc, mul_rpow_neg_sq hn1 s])
      (Real.exp_pos _).le (by positivity)).trans_eq <| by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 69 / 2500) hs_pow)
    (Eventually.of_forall fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hbd_ev

private lemma eventually_jointTruncPrior_sieve_compl_le {r : ℕ} [NeZero r]
    (πθ : Measure (EuclideanSpace ℝ (Fin r))) {θ₀ : EuclideanSpace ℝ (Fin r)}
    {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ s : ℝ}
    (hθ : IsThetaPriorAssump πθ θ₀) (hGP : IsGammaProcessAssump α β)
    (hp : IsDegreePriorAssump p) (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ < τ₁) :
    ∃ C_tail c_tail : ℝ, 0 ≤ C_tail ∧ 0 < c_tail ∧ ∀ᶠ n : ℕ in atTop,
      (jointTruncPrior πθ α β p τ₀ τ₁).real
        (bvmJointSieve r τ₀ τ₁
          (Real.exp ((1 / (100 * (r : ℝ))) * (n : ℝ) * ((n : ℝ) ^ (-s)) ^ 2))
          ⌊(1 / 400 : ℝ) * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)⌋₊)ᶜ ≤
        C_tail * Real.exp (-c_tail * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  obtain ⟨_, ⟨ν, hν_pos, hν_int⟩, _⟩ := isThetaPriorAssump_def πθ θ₀ ▸ hθ
  let M_ν : ℝ := ∫ θ, ‖θ‖ ^ ν ∂πθ
  have hMν_nn : 0 ≤ M_ν := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) ν
  obtain ⟨C₁, c₁, hC₁, hc₁, hspec_tail⟩ :=
    truncBernsteinGammaPrior_compl_bvmSpecSieve_le hGP hp hτ₀ hτ₀₁
  let π_f := truncBernsteinGammaPrior α β p τ₀ τ₁; let π := jointTruncPrior πθ α β p τ₀ τ₁
  have : IsProbabilityMeasure π_f := isProbabilityMeasure_truncBernsteinGammaPrior hGP hp hτ₀ hτ₀₁
  have : IsProbabilityMeasure π := isProbabilityMeasure_jointTruncPrior πθ hGP hp hτ₀ hτ₀₁
  set ρ₁ : ℝ := 1 / (100 * (r : ℝ)); set ρ₂ : ℝ := 1 / 400
  set c_tail : ℝ := min (ν * ρ₁) (c₁ * ρ₂); set C_tail : ℝ := M_ν + C₁ * Real.exp c₁
  refine ⟨C_tail, c_tail, by positivity, lt_min (by positivity) (by positivity), ?_⟩
  have hlog_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [hlog_ev, eventually_ge_atTop 1] with n hlog_ge1 hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
  set R_n : ℝ := Real.exp (ρ₁ * (n : ℝ) * ((n : ℝ) ^ (-s)) ^ 2)
  set K_n : ℕ := ⌊ρ₂ * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)⌋₊
  have hR_pos : 0 < R_n := Real.exp_pos _
  have hsplit : π.real (bvmJointSieve r τ₀ τ₁ R_n K_n)ᶜ ≤
      πθ.real (bvmParamSieve r R_n)ᶜ + π_f.real (bvmSpecSieve τ₀ τ₁ K_n)ᶜ := by
    have hsub : (bvmJointSieve r τ₀ τ₁ R_n K_n)ᶜ ⊆
        ((bvmParamSieve r R_n)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (bvmSpecSieve τ₀ τ₁ K_n)ᶜ) := by
      rintro ⟨θ, f⟩ hq; simp only [mem_compl_iff, mem_bvmJointSieve_iff, not_and] at hq
      exact by_cases (fun h1 ↦ Or.inr ⟨trivial, hq h1⟩) (fun h1 ↦ Or.inl ⟨h1, trivial⟩)
    simpa only [π, π_f, jointTruncPrior_def, measureReal_def, Measure.prod_prod, measure_univ,
      mul_one, one_mul] using (measureReal_mono (μ := π) hsub).trans (measureReal_union_le _ _)
  have hθ_tail : πθ.real (bvmParamSieve r R_n)ᶜ ≤
      M_ν * Real.exp (-c_tail * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)) := by
    have h1 := (measureReal_mono (μ := πθ) (fun θ (hθ : θ ∈ (bvmParamSieve r R_n)ᶜ) ↦ by
      simp only [mem_compl_iff, mem_bvmParamSieve_iff, not_lt] at hθ
      exact Real.rpow_le_rpow hR_pos.le hθ hν_pos.le)).trans
      ((le_div_iff₀' (Real.rpow_pos_of_pos hR_pos ν)).mpr <|
        MeasureTheory.mul_meas_ge_le_integral_of_nonneg
          (ae_of_all πθ fun θ ↦ Real.rpow_nonneg (norm_nonneg θ) ν) hν_int (R_n ^ ν))
    rw [div_eq_mul_inv, show R_n ^ ν = Real.exp (ν * ρ₁ * (n : ℝ) ^ (1 - 2 * s)) by
      dsimp only [R_n]; rw [Real.rpow_def_of_pos hR_pos, Real.log_exp,
        show ρ₁ * (n : ℝ) * ((n : ℝ) ^ (-s)) ^ 2 * ν =
          ν * ρ₁ * ((n : ℝ) * ((n : ℝ) ^ (-s)) ^ 2) by ring, mul_rpow_neg_sq hn1 s],
      ← Real.exp_neg] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hMν_nn)
    have hdiv : c_tail * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ) ≤
        ν * ρ₁ * (n : ℝ) ^ (1 - 2 * s) := (div_le_iff₀ hlog_pos).mpr <|
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans <|
        (le_mul_of_one_le_right (by positivity) hlog_ge1).trans_eq (by ring)
    linarith [show -c_tail * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ) =
      -(c_tail * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)) by ring]
  have hf_tail : π_f.real (bvmSpecSieve τ₀ τ₁ K_n)ᶜ ≤
      (C₁ * Real.exp c₁) * Real.exp (-c_tail * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)) := by
    have hk_gt : ρ₂ * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ) - 1 < (K_n : ℝ) := by
      linarith [Nat.lt_floor_add_one (ρ₂ * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ))]
    refine (hspec_tail K_n).trans ?_; rw [mul_assoc C₁ (Real.exp c₁), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁.le
    have hmin : c_tail * ((n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)) ≤
        c₁ * (ρ₂ * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)) := by
      rw [mul_div_assoc ρ₂, ← mul_assoc c₁]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    linarith [mul_le_mul_of_nonneg_left hk_gt.le hc₁.le,
      show -c_tail * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ) =
        -(c_tail * ((n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ))) by ring]
  exact (hsplit.trans (add_le_add hθ_tail hf_tail)).trans_eq (by dsimp only [C_tail]; ring)

private lemma tendsto_kl_typeII_and_tail {B_mass compl_mass : ℕ → ℝ}
    {s bar_s c_kl c_tail C_tail : ℝ} (hs_bar : s < bar_s) (hbars_half : bar_s < 1 / 2)
    (hc_kl : 0 < c_kl) (hc_tail : 0 < c_tail) (hC_tail : 0 ≤ C_tail)
    (hB_lower : ∀ᶠ n : ℕ in atTop, Real.exp (-c_kl * (n : ℝ) ^ (1 - 2 * bar_s)) ≤ B_mass n)
    (hcompl_le : ∀ᶠ n : ℕ in atTop,
      compl_mass n ≤ C_tail * Real.exp (-c_tail * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)))
    (hcompl_nn : ∀ n : ℕ, 0 ≤ compl_mass n) :
    Tendsto (fun n : ℕ ↦
      (B_mass n)⁻¹ * Real.exp (2 * (n : ℝ) * ((n : ℝ) ^ (-bar_s)) ^ 2) *
        (1 * Real.exp (-(36 / 625) * (n : ℝ) * ((n : ℝ) ^ (-s)) ^ 2))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦
      (B_mass n)⁻¹ * Real.exp (2 * (n : ℝ) * ((n : ℝ) ^ (-bar_s)) ^ 2) * compl_mass n)
      atTop (𝓝 0) := by
  have hs_pow : 0 < 1 - 2 * s := by linarith
  have hpref_le : ∀ᶠ n : ℕ in atTop,
      (B_mass n)⁻¹ * Real.exp (2 * (n : ℝ) * ((n : ℝ) ^ (-bar_s)) ^ 2) ≤
        Real.exp ((c_kl + 2) * (n : ℝ) ^ (1 - 2 * bar_s)) := by
    filter_upwards [hB_lower, eventually_ge_atTop 1] with n hB hn1
    have h1 := inv_anti₀ (Real.exp_pos _) hB; rw [← Real.exp_neg, neg_mul, neg_neg] at h1
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq <| by
      rw [mul_assoc 2 (n : ℝ), mul_rpow_neg_sq hn1 bar_s, ← Real.exp_add]; congr 1; ring
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (c_kl + 2) * (n : ℝ) ^ (1 - 2 * bar_s) ≤ (18 / 625 : ℝ) * (n : ℝ) ^ (1 - 2 * s) := by
    have ht : Tendsto (fun n : ℕ ↦ (c_kl + 2) * (n : ℝ) ^ (2 * (s - bar_s))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * (bar_s - s))).comp
          tendsto_natCast_atTop_atTop).congr fun n ↦ by dsimp; congr 1; ring).const_mul (c_kl + 2)
    filter_upwards [ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 18 / 625)),
      eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [show (n : ℝ) ^ (1 - 2 * bar_s) = (n : ℝ) ^ (1 - 2 * s) * (n : ℝ) ^ (2 * (s - bar_s)) by
      rw [← Real.rpow_add hn_pos]; congr 1; ring, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (mul_comm _ _)
  have hTypeII : Tendsto (fun n : ℕ ↦
      (B_mass n)⁻¹ * Real.exp (2 * (n : ℝ) * ((n : ℝ) ^ (-bar_s)) ^ 2) *
        (1 * Real.exp (-(36 / 625) * (n : ℝ) * ((n : ℝ) ^ (-s)) ^ 2))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 18 / 625) hs_pow)
      (hB_lower.mono fun n hB ↦ by have := (Real.exp_pos _).trans_le hB; positivity) ?_
    filter_upwards [hpref_le, hsmall, eventually_ge_atTop 1] with n hpr hsm hn1
    refine (mul_le_mul_of_nonneg_right hpr (by positivity)).trans ?_
    rw [one_mul, mul_assoc (-(36 / 625 : ℝ)), mul_rpow_neg_sq hn1 s, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hlog_small : ∀ᶠ n : ℕ in atTop,
      (c_kl + 2) * (n : ℝ) ^ (1 - 2 * bar_s) ≤
        (c_tail / 2) * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ) := by
    have hlo := (isLittleO_log_rpow_atTop (by linarith : 0 < 2 * (bar_s - s))).comp_tendsto
      tendsto_natCast_atTop_atTop
    filter_upwards [hlo.bound (by positivity : 0 < (c_tail / 2) / (c_kl + 2)),
      eventually_ge_atTop 2] with n hn hn2
    dsimp only [Function.comp_def] at hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (by positivity)] at hn
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ c_kl + 2))
      (Real.rpow_pos_of_pos hn_pos (1 - 2 * bar_s)).le
    rw [← mul_assoc (c_kl + 2), mul_div_cancel₀ _ (by positivity : c_kl + 2 ≠ 0),
      mul_assoc (c_tail / 2), ← Real.rpow_add hn_pos, show 2 * (bar_s - s) + (1 - 2 * bar_s) =
        1 - 2 * s by ring] at h2
    rw [le_div_iff₀ hlog_pos]; linarith
  refine ⟨hTypeII, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using
      (tendsto_exp_neg_mul_rpow_div_log (half_pos hc_tail) hs_pow).const_mul C_tail)
    (hB_lower.mono fun n hB ↦ by
      have := (Real.exp_pos _).trans_le hB; exact mul_nonneg (by positivity) (hcompl_nn n)) ?_⟩
  filter_upwards [hpref_le, hcompl_le, hlog_small, eventually_ge_atTop 2] with n hpr hAc hls hn2
  refine (mul_le_mul hpr hAc (hcompl_nn n) (by positivity)).trans ?_
  rw [mul_left_comm _ C_tail, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_tail
  rw [show -(c_tail / 2) * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ) =
    (c_tail / 2) * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ) +
      -c_tail * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ) by ring]; linarith

private lemma setup_specFun_bounds {r : ℕ} [NeZero r] {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin r)} {f₀ : SpecFun} {a : ℝ}
    {πθ : Measure (EuclideanSpace ℝ (Fin r))} {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hSetup : HasBvMLinearModelSetup X θ₀ f₀ a πθ α β p τ₀ τ₁) :
    τ₀ < τ₁ ∧ ∀ ω : SpecDom, τ₀ ≤ f₀ ω ∧ f₀ ω ≤ τ₁ := by
  have hbd : ∀ ω : SpecDom, τ₀ ≤ f₀ ω ∧ f₀ ω ≤ τ₁ := fun ω ↦
    ⟨(hSetup.tau_zero_lt_f ω).le,
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ f₀.norm_coe_le_norm ω).trans
        ((norm_le_specLipNorm f₀).trans hSetup.lipNorm_lt_tau_one.le))⟩
  exact ⟨(hSetup.tau_zero_lt_f zeroSpecDom).trans_le (hbd zeroSpecDom).2, hbd⟩

/-- **Theorem 6 (`\label{lemma:jointHellinger}`)**: under `HasBvMLinearModelSetup`, the joint
Whittle pseudo-posterior contracts in `P_{W;0}^n`-probability at rate `n^{-s}` with respect to
`whittleSemiHellingerDist` for every `0 < s < (a - 1) / (2a)`. -/
theorem tendsto_whittleJointPosterior_hellinger_whittleLaw {r : ℕ} [NeZero r]
    {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ} {θ₀ : EuclideanSpace ℝ (Fin r)}
    {f₀ : SpecFun} {a : ℝ} {πθ : Measure (EuclideanSpace ℝ (Fin r))}
    {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hSetup : HasBvMLinearModelSetup X θ₀ f₀ a πθ α β p τ₀ τ₁)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < (a - 1) / (2 * a))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (whittleLinearLaw (X n) θ₀ f₀).real
      {z : EuclideanSpace ℝ (Fin n) | δ ≤
        (whittleJointPosterior (X n) πθ α β p τ₀ τ₁ z).real
          {q : EuclideanSpace ℝ (Fin r) × SpecFun |
            (n : ℝ) ^ (-s) ≤ whittleSemiHellingerDist (X n) (θ₀, f₀) q}})
      atTop (𝓝 0) := by
  classical
  have hτ₀ : 0 < τ₀ := hSetup.tau_zero_pos
  obtain ⟨hτ₀₁, _⟩ := setup_specFun_bounds hSetup
  have hq₀ : ∀ ω : SpecDom, 0 < f₀ ω := fun ω ↦ hτ₀.trans (hSetup.tau_zero_lt_f ω)
  obtain ⟨_, ha1, _, _⟩ := isSpectralModelAssump_iff.mp hSetup.spectral
  have ha_lt_half : (a - 1) / (2 * a) < 1 / 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hs_half : s < 1 / 2 := hs₁.trans ha_lt_half; have hs_pow : 0 < 1 - 2 * s := by linarith
  set ε : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-s)
  set R : ℕ → ℝ := fun n ↦ Real.exp ((1 / (100 * (r : ℝ))) * (n : ℝ) * (ε n) ^ 2)
  set K : ℕ → ℕ := fun n ↦ ⌊(1 / 400 : ℝ) * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)⌋₊
  set A : ℕ → Set (EuclideanSpace ℝ (Fin r) × SpecFun) :=
    fun n ↦ bvmJointSieve r τ₀ τ₁ (R n) (K n)
  set bar_s : ℝ := (s + (a - 1) / (2 * a)) / 2
  have hbars₀ : 0 < bar_s := by dsimp only [bar_s]; positivity
  have hbars₁ : bar_s < (a - 1) / (2 * a) := by dsimp only [bar_s]; linarith
  have hbars_gt : s < bar_s := by dsimp only [bar_s]; linarith
  have hbars_pow : 0 < 1 - 2 * bar_s := by linarith [hbars₁.trans ha_lt_half]
  set barε : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-bar_s)
  have hcover_ex : ∀ n : ℕ, ∃ S : Finset (EuclideanSpace ℝ (Fin r) × SpecFun),
      (↑S : Set (EuclideanSpace ℝ (Fin r) × SpecFun)) ⊆ A n ∧ (1 ≤ K n → 1 ≤ n →
        ((S.card : ℝ) ≤ (1 + 2 * R n / (Real.sqrt (n : ℝ) * ε n ^ 2 /
            (1250 * bvmHellingerConst τ₀ * max 1 ‖X n‖))) ^ r *
          ((K n : ℝ) * ((⌈2 * (K n : ℝ) * τ₁ /
            (ε n ^ 2 / (1250 * bvmHellingerConst τ₀))⌉₊ : ℝ) + 1) ^ K n) ∧
        ∀ q ∈ A n, ∃ q₁ ∈ S, whittleSemiHellingerDist (X n) q q₁ ≤ ε n / 25)) := fun n ↦ by
    by_cases hc : 1 ≤ K n ∧ 1 ≤ n
    · obtain ⟨S, hsub, hcard, hcov⟩ := exists_bvmJointSieve_cover (X n) hτ₀ hτ₀₁.le
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hc.2) (-s)) (Real.exp_pos _) hc.1 hc.2
      exact ⟨S, hsub, fun _ _ ↦ ⟨hcard, hcov⟩⟩
    · exact ⟨∅, by simp, fun hK hn1 ↦ False.elim (hc ⟨hK, hn1⟩)⟩
  choose S hS_sub hS_spec using hcover_ex
  have hK_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ K n := by
    filter_upwards [eventually_rpow_div_log_ge hs_pow 400, eventually_ge_atTop 2] with n hn _
    refine (Nat.le_floor_iff (by positivity)).mpr ?_
    simpa only [Nat.cast_one, mul_div_assoc] using
      (by linarith : (1 : ℝ) ≤ (1 / 400 : ℝ) * ((n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)))
  have hTypeI := tendsto_bvmJointSieve_typeI hSetup.design hτ₀ (hτ₀.trans hτ₀₁) hs₀ hs_half S
    (by filter_upwards [hK_ge1, eventually_ge_atTop 1] with n hK hn1; exact (hS_spec n hK hn1).1)
  obtain ⟨c_kl, hc_kl, hev_kl⟩ :=
    eventually_prior_whittleKLBall_ge hSetup (s := bar_s) (ρ := 1) hbars₀ hbars₁ one_pos
  let π := jointTruncPrior πθ α β p τ₀ τ₁
  have hθ_prob : IsProbabilityMeasure πθ := (isThetaPriorAssump_def πθ θ₀ ▸ hSetup.thetaPrior).1
  have : IsProbabilityMeasure π :=
    isProbabilityMeasure_jointTruncPrior πθ hSetup.gammaPrior hSetup.degreePrior hτ₀ hτ₀₁
  have hB_lower : ∀ᶠ n : ℕ in atTop,
      Real.exp (-c_kl * (n : ℝ) ^ (1 - 2 * bar_s)) ≤
        π.real (whittleKLBall (X n) (Set.univ ×ˢ specGridLowerSet n τ₀) (θ₀, f₀) (barε n)) := by
    filter_upwards [hev_kl, eventually_ge_atTop 1] with n hn hn1
    rw [one_mul] at hn; rw [show -c_kl * (n : ℝ) ^ (1 - 2 * bar_s) = -c_kl * (n : ℝ) * (barε n) ^ 2
      by dsimp only [barε]; rw [mul_assoc, mul_rpow_neg_sq hn1 bar_s]]
    exact hn.trans (measureReal_mono fun q hq ↦ mem_whittleKLBall_iff.mpr
      ⟨⟨trivial, specTruncSet_subset_specGridLowerSet n τ₀ τ₁
        (mem_whittleKLBall_iff.mp hq).1.2⟩, (mem_whittleKLBall_iff.mp hq).2⟩)
  obtain ⟨C_tail, c_tail, hC_tail, hc_tail, hcompl_le⟩ :=
    eventually_jointTruncPrior_sieve_compl_le πθ hSetup.thetaPrior hSetup.gammaPrior
      hSetup.degreePrior hτ₀ hτ₀₁
  obtain ⟨hTypeII, hTail⟩ := tendsto_kl_typeII_and_tail hbars_gt (hbars₁.trans ha_lt_half) hc_kl
    hc_tail hC_tail hB_lower hcompl_le (fun _ ↦ measureReal_nonneg)
  have hfreq := (tendsto_whittleJointPosterior_of_sieve_covers X πθ α β p hτ₀ τ₁ (θ₀, f₀) hq₀
    A ε barε S
    (Eventually.of_forall fun n ↦ by
      rw [show A n = bvmParamSieve r (R n) ×ˢ bvmSpecSieve τ₀ τ₁ (K n) from
          Set.ext fun _ ↦ mem_bvmJointSieve_iff,
        show bvmParamSieve r (R n) = {θ | ‖θ‖ < R n} from Set.ext fun _ ↦ mem_bvmParamSieve_iff]
      exact (isOpen_lt continuous_norm continuous_const).measurableSet.prod
        (measurableSet_bvmSpecSieve hτ₀.le (K n)))
    (Eventually.of_forall fun n q hq j ↦ hτ₀.trans_le ((mem_specTruncSet_iff.mp
      (mem_bvmSpecSieve_iff.mp (mem_bvmJointSieve_iff.mp hq).2).2).2.1 (whittleFreq n j)))
    (Eventually.of_forall fun n ↦ measurableSet_whittleKLBall_gridLower (X n) hq₀ hτ₀ (barε n))
    (Eventually.of_forall fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) (-s))
    (by filter_upwards [eventually_ge_atTop 1] with n hn; rw [mul_rpow_neg_sq hn bar_s]
        exact Real.rpow_pos_of_pos (by exact_mod_cast hn) (1 - 2 * bar_s))
    (hB_lower.mono fun _ hn ↦ lt_of_lt_of_le (Real.exp_pos _) hn)
    (Eventually.of_forall fun n q₁ hq₁ j ↦ hτ₀.trans_le ((mem_specTruncSet_iff.mp
      (mem_bvmSpecSieve_iff.mp (mem_bvmJointSieve_iff.mp
        (hS_sub n (Finset.mem_coe.mpr hq₁))).2).2).2.1 (whittleFreq n j)))
    (by filter_upwards [hK_ge1, eventually_ge_atTop 1] with n hK hn q hq _
        exact (hS_spec n hK hn).2 q hq)
    (((tendsto_rpow_neg_atTop hbars_pow).comp tendsto_natCast_atTop_atTop).congr' <| by
      filter_upwards [eventually_ge_atTop 1] with n hn; dsimp only [Function.comp_def]
      rw [mul_rpow_neg_sq hn bar_s, ← Real.rpow_neg (Nat.cast_nonneg n)])
    hTypeI (by simpa only [probReal_univ] using hTypeII) hTail).2 δ hδ
  refine hfreq.congr fun n ↦ ?_
  let Q_n : Set (EuclideanSpace ℝ (Fin r) × SpecFun) :=
    {q | (n : ℝ) ^ (-s) ≤ whittleSemiHellingerDist (X n) (θ₀, f₀) q}
  let E_n : Set (EuclideanSpace ℝ (Fin n)) := {w | δ ≤
    (densityPosterior π (fun q ↦ prodDensity n (whittleCoordModel (X n)) q w)).real Q_n}
  have hE_m : MeasurableSet E_n := measurableSet_le measurable_const
    (measurable_densityPosterior_real π
      (measurable_prodDensity_uncurry (measurable_whittleCoordModel_uncurry (X n)))
      (measurableSet_le measurable_const
        (measurable_whittleSemiHellingerDist_right (X n) (θ₀, f₀))))
  rw [show {z : EuclideanSpace ℝ (Fin n) | δ ≤
      (whittleJointPosterior (X n) πθ α β p τ₀ τ₁ z).real Q_n} = freqObs ⁻¹' E_n by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [whittleJointPosterior_eq_densityPosterior_prodDensity (X n) πθ α β p hτ₀.le τ₁ z]; rfl,
    measureReal_def, measureReal_def, ← map_freqObs_whittleLinearLaw (X n) θ₀ f₀,
    Measure.map_apply (measurable_freqObs n) hE_m]

/-- **Theorem 6 in exact observation law `P₀^n`**: transfer of polynomial Hellinger posterior
contraction from `whittleLinearLaw` to `trueObsLaw` via mutual contiguity. -/
theorem tendsto_whittleJointPosterior_hellinger_trueObsLaw {r : ℕ} [NeZero r]
    {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ} {θ₀ : EuclideanSpace ℝ (Fin r)}
    {f₀ : SpecFun} {a : ℝ} {πθ : Measure (EuclideanSpace ℝ (Fin r))}
    {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hSetup : HasBvMLinearModelSetup X θ₀ f₀ a πθ α β p τ₀ τ₁)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < (a - 1) / (2 * a))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (trueObsLaw (X n) θ₀ f₀).real
      {z : EuclideanSpace ℝ (Fin n) | δ ≤
        (whittleJointPosterior (X n) πθ α β p τ₀ τ₁ z).real
          {q : EuclideanSpace ℝ (Fin r) × SpecFun |
            (n : ℝ) ^ (-s) ≤ whittleSemiHellingerDist (X n) (θ₀, f₀) q}})
      atTop (𝓝 0) :=
  tendsto_trueObsLaw_of_tendsto_whittleLinearLaw hSetup.spectral X θ₀ _
    (tendsto_whittleJointPosterior_hellinger_whittleLaw hSetup hs₀ hs₁ hδ)

end JointHellingerContraction

/-! ### 3. Joint Posterior Probability Normalization and Nuisance Spectral Concentration -/

section NuisanceConcentration

private lemma whittleJointPosterior_support_props {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (πθ : Measure (EuclideanSpace ℝ (Fin r))) [IsProbabilityMeasure πθ]
    {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hGP : IsGammaProcessAssump α β) (hp : IsDegreePriorAssump p)
    (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ < τ₁) (z : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (whittleJointPosterior X πθ α β p τ₀ τ₁ z) ∧
      whittleJointPosterior X πθ α β p τ₀ τ₁ z (Set.univ ×ˢ specTruncSet τ₀ τ₁)ᶜ = 0 := by
  let π := jointTruncPrior πθ α β p τ₀ τ₁
  have : IsProbabilityMeasure π := isProbabilityMeasure_jointTruncPrior πθ hGP hp hτ₀ hτ₀₁
  let S : Set (EuclideanSpace ℝ (Fin r) × SpecFun) := Set.univ ×ˢ specTruncSet τ₀ τ₁
  let L : EuclideanSpace ℝ (Fin r) × SpecFun → ℝ :=
    fun q ↦ prodDensity n (whittleCoordModel X) q (freqObs z)
  have hL_m : Measurable L := (measurable_prodDensity_uncurry
    (measurable_whittleCoordModel_uncurry X)).comp (measurable_id.prodMk measurable_const)
  have hcompl_null : π Sᶜ = 0 := by
    have : IsFiniteMeasure (truncBernsteinGammaPrior α β p τ₀ τ₁) := by
      rw [truncBernsteinGammaPrior_def]; infer_instance
    rw [show Sᶜ = Set.univ ×ˢ (specTruncSet τ₀ τ₁)ᶜ by ext ⟨_, _⟩; simp [S]]; dsimp only [π]
    rw [jointTruncPrior_def, Measure.prod_prod, truncBernsteinGammaPrior_compl_specTruncSet,
      mul_zero]
  have hL_pos : ∀ q ∈ S, 0 < L q := fun q hq ↦ by
    dsimp only [L]; rw [prodDensity_apply]; refine Finset.prod_pos fun j _ ↦ ?_
    have hv_pos : 0 < 2 * Real.pi * q.2 (whittleFreq n j) :=
      mul_pos Real.two_pi_pos (hτ₀.trans_le ((mem_specTruncSet_iff.mp hq.2).2.1 _))
    rw [whittleCoordModel_apply, whittleCoordPDFReal_apply, gaussianPDFReal_def,
      Real.coe_toNNReal _ hv_pos.le]; positivity
  let B : ℝ := (Real.sqrt (2 * Real.pi * (2 * Real.pi * τ₀)))⁻¹ ^ n
  have hL_le : ∀ q ∈ S, L q ≤ B := fun q hq ↦ by
    dsimp only [L, B]; rw [prodDensity_apply]
    refine (Finset.prod_le_prod₀ (fun j _ ↦ by
      rw [whittleCoordModel_apply, whittleCoordPDFReal_apply]
      exact gaussianPDFReal_nonneg _ _ _) fun j _ ↦ ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    have hq_τ₀ : τ₀ ≤ q.2 (whittleFreq n j) := (mem_specTruncSet_iff.mp hq.2).2.1 _
    have hv_pos : 0 < 2 * Real.pi * q.2 (whittleFreq n j) :=
      mul_pos Real.two_pi_pos (hτ₀.trans_le hq_τ₀)
    rw [whittleCoordModel_apply, whittleCoordPDFReal_apply, gaussianPDFReal_def,
      Real.coe_toNNReal _ hv_pos.le]
    refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans
      (inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_τ₀ Real.two_pi_pos.le)
          Real.two_pi_pos.le)))
  let D : ℝ≥0∞ := ∫⁻ q, ENNReal.ofReal (L q) ∂π
  have hmem : ∀ᵐ q ∂π, q ∈ S := by rw [ae_iff]; exact hcompl_null
  have hD0 : D ≠ 0 := fun h0 ↦ one_ne_zero <| (measure_univ (μ := π)).symm.trans <| by
    simpa using ae_iff.mp <| ((lintegral_eq_zero_iff hL_m.ennreal_ofReal).mp h0).mp <|
      hmem.mono fun q hqS hq0 ↦ (ENNReal.ofReal_pos.mpr (hL_pos q hqS)).ne' hq0
  have hDtop : D ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((lintegral_mono_ae (hmem.mono fun q hqS ↦ ENNReal.ofReal_le_ofReal (hL_le q hqS))).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one]))
  rw [whittleJointPosterior_eq_densityPosterior_prodDensity X πθ α β p hτ₀.le τ₁ z]
  refine ⟨⟨?_⟩, ?_⟩
  · rw [densityPosterior_def, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]; exact ENNReal.inv_mul_cancel hD0 hDtop
  · rw [densityPosterior_def, smul_apply, smul_eq_mul,
      withDensity_apply _ (MeasurableSet.univ.prod (measurableSet_specTruncSet τ₀ τ₁)).compl,
      Measure.restrict_eq_zero.mpr hcompl_null, lintegral_zero_measure, mul_zero]

/-- Under `IsProbabilityMeasure πθ`, `IsGammaProcessAssump α β`, `IsDegreePriorAssump p`, and
`0 < τ₀ < τ₁`, `whittleJointPosterior X πθ α β p τ₀ τ₁ z` is a probability measure for every
observation `z`. -/
theorem isProbabilityMeasure_whittleJointPosterior {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (πθ : Measure (EuclideanSpace ℝ (Fin r))) [IsProbabilityMeasure πθ]
    {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hGP : IsGammaProcessAssump α β) (hp : IsDegreePriorAssump p)
    (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ < τ₁) (z : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (whittleJointPosterior X πθ α β p τ₀ τ₁ z) :=
  (whittleJointPosterior_support_props X πθ hGP hp hτ₀ hτ₀₁ z).1

/-- For every `z`, `whittleJointPosterior X πθ α β p τ₀ τ₁ z` assigns probability `1` to
`Set.univ ×ˢ specTruncSet τ₀ τ₁`. -/
theorem whittleJointPosterior_real_univ_prod_specTruncSet {n r : ℕ}
    (X : Matrix (Fin n) (Fin r) ℝ) (πθ : Measure (EuclideanSpace ℝ (Fin r)))
    [IsProbabilityMeasure πθ] {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hGP : IsGammaProcessAssump α β) (hp : IsDegreePriorAssump p)
    (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ < τ₁) (z : EuclideanSpace ℝ (Fin n)) :
    (whittleJointPosterior X πθ α β p τ₀ τ₁ z).real (Set.univ ×ˢ specTruncSet τ₀ τ₁) = 1 := by
  have := isProbabilityMeasure_whittleJointPosterior X πθ hGP hp hτ₀ hτ₀₁ z
  have hcompl := measureReal_compl (μ := whittleJointPosterior X πθ α β p τ₀ τ₁ z)
    (MeasurableSet.univ.prod (measurableSet_specTruncSet τ₀ τ₁))
  rw [probReal_univ, measureReal_def, (whittleJointPosterior_support_props X πθ hGP hp hτ₀
    hτ₀₁ z).2, ENNReal.toReal_zero] at hcompl; linarith

/-- **Joint nuisance spectral concentration in `P_{W;0}^n`-probability**: under
`HasBvMLinearModelSetup`, `P_{W;τ₀,τ₁}^n(ℝ^r × ℋ_n | Z_n) → 1` in `P_{W;0}^n`-probability. -/
theorem tendsto_whittleJointPosterior_nuisanceConcSet_whittleLaw {r : ℕ} [NeZero r]
    {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ} {θ₀ : EuclideanSpace ℝ (Fin r)}
    {f₀ : SpecFun} {a : ℝ} {πθ : Measure (EuclideanSpace ℝ (Fin r))}
    {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hSetup : HasBvMLinearModelSetup X θ₀ f₀ a πθ α β p τ₀ τ₁)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (whittleLinearLaw (X n) θ₀ f₀).real
      {z : EuclideanSpace ℝ (Fin n) | δ ≤
        |(whittleJointPosterior (X n) πθ α β p τ₀ τ₁ z).real
          (Set.univ ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n) - 1|})
      atTop (𝓝 0) := by
  obtain ⟨_, ha1, _, _⟩ := isSpectralModelAssump_iff.mp hSetup.spectral
  have hτ₀ : 0 < τ₀ := hSetup.tau_zero_pos
  obtain ⟨hτ₀₁, hf₀_bd⟩ := setup_specFun_bounds hSetup
  have hθ_prob : IsProbabilityMeasure πθ := (isThetaPriorAssump_def πθ θ₀ ▸ hSetup.thetaPrior).1
  set s : ℝ := (a - 1) / (4 * a); have hs₀ : 0 < s := by dsimp only [s]; positivity
  have hs₁ : s < (a - 1) / (2 * a) := by
    dsimp only [s]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hev_nuis := eventually_mem_nuisanceConcSet_of_whittleSemiHellingerDist_le X θ₀ hτ₀ hτ₀₁.le
    (specLipSlope_nonneg f₀) hs₀ hf₀_bd
    (abs_sub_le_specLipSlope_mul hSetup.spectral.hasBoundedSpecSlope)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_whittleJointPosterior_hellinger_whittleLaw hSetup hs₀ hs₁ hδ)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hev_nuis] with n hn
  have : IsProbabilityMeasure (whittleLinearLaw (X n) θ₀ f₀) :=
    whittleLinearLaw_def (X n) θ₀ f₀ ▸ inferInstance
  refine measureReal_mono fun z hz ↦ ?_; change δ ≤ _ at hz ⊢
  let μ := whittleJointPosterior (X n) πθ α β p τ₀ τ₁ z
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_whittleJointPosterior (X n) πθ hSetup.gammaPrior hSetup.degreePrior
      hτ₀ hτ₀₁ z
  have hnuis_m : MeasurableSet
      ((Set.univ : Set (EuclideanSpace ℝ (Fin r))) ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n) :=
    MeasurableSet.univ.prod <| by
      rw [show nuisanceConcSet τ₀ τ₁ f₀ n =
          specTruncSet τ₀ τ₁ ∩ {f : SpecFun | ‖f - f₀‖ ≤ 1 / Real.log (n : ℝ)} from
        Set.ext fun _ ↦ mem_nuisanceConcSet_iff]
      exact (measurableSet_specTruncSet τ₀ τ₁).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  have hdiff_eq : |μ.real (Set.univ ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n) - 1| =
      μ.real (Set.univ ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n)ᶜ := by
    rw [abs_of_nonpos (sub_nonpos.mpr ((measureReal_mono (Set.subset_univ _)).trans_eq
      probReal_univ)), neg_sub, ← probReal_univ (μ := μ), ← measureReal_compl hnuis_m]
  have hsub_compl : (Set.univ ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n)ᶜ ⊆
      (Set.univ ×ˢ specTruncSet τ₀ τ₁)ᶜ ∪
        {q : EuclideanSpace ℝ (Fin r) × SpecFun |
          (n : ℝ) ^ (-s) ≤ whittleSemiHellingerDist (X n) (θ₀, f₀) q} := by
    rintro ⟨θ, f⟩ hq; by_cases hf_tr : f ∈ specTruncSet τ₀ τ₁
    · exact by_cases (fun hlt : whittleSemiHellingerDist (X n) (θ₀, f₀) (θ, f) ≤ (n : ℝ) ^ (-s) ↦
        False.elim (hq ⟨trivial, hn θ f hf_tr hlt⟩)) (fun hlt ↦ Or.inr (le_of_not_ge hlt))
    · exact Or.inl fun h ↦ hf_tr h.2
  have h0 : μ.real (Set.univ ×ˢ specTruncSet τ₀ τ₁)ᶜ = 0 := by
    rw [measureReal_def, (whittleJointPosterior_support_props (X n) πθ hSetup.gammaPrior
      hSetup.degreePrior hτ₀ hτ₀₁ z).2, ENNReal.toReal_zero]
  have h1 := (measureReal_mono (μ := μ) hsub_compl).trans (measureReal_union_le _ _)
  linarith [hz, hdiff_eq]

/-- **Joint nuisance spectral concentration in `P₀^n`-probability**: transfer of convergence on
`ℝ^r × ℋ_n` from `whittleLinearLaw` to `trueObsLaw` via mutual contiguity. -/
theorem tendsto_whittleJointPosterior_nuisanceConcSet_trueObsLaw {r : ℕ} [NeZero r]
    {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ} {θ₀ : EuclideanSpace ℝ (Fin r)}
    {f₀ : SpecFun} {a : ℝ} {πθ : Measure (EuclideanSpace ℝ (Fin r))}
    {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hSetup : HasBvMLinearModelSetup X θ₀ f₀ a πθ α β p τ₀ τ₁)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (trueObsLaw (X n) θ₀ f₀).real
      {z : EuclideanSpace ℝ (Fin n) | δ ≤
        |(whittleJointPosterior (X n) πθ α β p τ₀ τ₁ z).real
          (Set.univ ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n) - 1|})
      atTop (𝓝 0) :=
  tendsto_trueObsLaw_of_tendsto_whittleLinearLaw hSetup.spectral X θ₀ _
    (tendsto_whittleJointPosterior_nuisanceConcSet_whittleLaw hSetup hδ)

end NuisanceConcentration

end Papers.arxiv_2409_16207
