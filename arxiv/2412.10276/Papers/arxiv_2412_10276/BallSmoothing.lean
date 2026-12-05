module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze,
   "Quantified Cramér-Wold Continuity Theorem for the Kantorovich Transport Distance",
   arXiv:2412.10276, https://arxiv.org/abs/2412.10276. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10276.Truncation
public import Papers.arxiv_2412_10276.FourierBounds

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Ball Smoothing, Perturbation Bounds, and Moment Stability (Section 5)

Formalization of the first part of Section 5 of Bobkov and Götze, *Quantified Cramér–Wold
Continuity Theorem for the Kantorovich Transport Distance* (`arXiv:2412.10276`):

- Uniform measure `uniformBallMeasure d` on the closed unit ball $B_1 \subset \mathbb{R}^d$ and
  convolved probability measure `ballSmoothedMeasure ε μ` representing the law of
  $X + \varepsilon \eta$ with $\eta \sim \mathrm{Unif}(B_1)$ independent of $X$.
- Wasserstein perturbation bound $W_1(\mu, \nu) \le W_1(\mu_\varepsilon, \nu_\varepsilon) +
  2\varepsilon$ (Equation (5.1)), $L^p$ moment stability
  $(\int \|x\|^p \, d\mu_\varepsilon)^{1/p} \le b + \varepsilon$, and Equation (5.2).
- Characteristic function factorization $\widehat{\mu_\varepsilon}(t) = \widehat{\mu}(t)
  \widehat{w}(\varepsilon t)$.

## Main declarations

- `Papers.arxiv_2412_10276.uniformBallMeasure`
- `Papers.arxiv_2412_10276.ballSmoothedMeasure`
- `Papers.arxiv_2412_10276.wassersteinEDist_toReal_le_ballSmoothedMeasure_add`
- `Papers.arxiv_2412_10276.integrable_norm_rpow_ballSmoothedMeasure`
- `Papers.arxiv_2412_10276.integral_norm_rpow_ballSmoothedMeasure_le`
- `Papers.arxiv_2412_10276.wassersteinEDist_toReal_le_truncatedWassersteinW1_ballSmoothedMeasure`
- `Papers.arxiv_2412_10276.charFun_ballSmoothedMeasure`

## Source correspondence

- `Cramer-Wold9-update.tex`:
  - Section 5, Equations (5.1)–(5.2) and characteristic function factorization.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2412_10276

/-! ### 1. Uniform Measure on the Unit Ball and Ball-Smoothed Measures -/

section BallSmoothing

/-- Uniform probability density $w(x) = \omega_d^{-1} \mathbf{1}_{B_1}(x)$ on the closed unit
ball $B_1 \subset \mathbb{R}^d$ (Section 5). -/
def unitBallDensity (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (unitBallVolume d)⁻¹ *
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℝ)) x

/-- Definitional expansion of `unitBallDensity`. -/
theorem unitBallDensity_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    unitBallDensity d x =
      (unitBallVolume d)⁻¹ *
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℝ)) x := by
  rw [unitBallDensity]

theorem unitBallDensity_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ unitBallDensity d x := by
  rw [unitBallDensity_def]
  exact mul_nonneg (inv_nonneg.2 (unitBallVolume_pos d).le)
    (Set.indicator_nonneg (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
      (fun _ _ ↦ zero_le_one) x)

theorem measurable_unitBallDensity (d : ℕ) : Measurable (unitBallDensity d) :=
  measurable_const.mul (measurable_const.indicator measurableSet_closedBall)

/-- Uniform probability measure on the closed unit ball $B_1 = \{x \in \mathbb{R}^d : \|x\| \le 1\}$
with Lebesgue density $w(x) = \omega_d^{-1} \mathbf{1}_{B_1}(x)$ (Section 5). -/
def uniformBallMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (unitBallDensity d x)

/-- Definitional expansion of `uniformBallMeasure`. -/
theorem uniformBallMeasure_def (d : ℕ) :
    uniformBallMeasure d =
      volume.withDensity fun x ↦ ENNReal.ofReal (unitBallDensity d x) := by
  rw [uniformBallMeasure]

/-- `uniformBallMeasure d` is a probability measure in every dimension $d$. -/
instance isProbabilityMeasure_uniformBallMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformBallMeasure d) := by
  refine ⟨?_⟩
  rw [uniformBallMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    show (fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (unitBallDensity d x)) =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
        (fun _ ↦ ENNReal.ofReal (unitBallVolume d)⁻¹) from
      funext fun x ↦ by
        by_cases hx : x ∈ Metric.closedBall (0 : _) 1 <;> simp [unitBallDensity_def, hx],
    lintegral_indicator measurableSet_closedBall,
    setLIntegral_const (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
      (ENNReal.ofReal (unitBallVolume d)⁻¹),
    ← ofReal_measureReal (measure_closedBall_lt_top (μ := volume)).ne, ← unitBallVolume_def,
    ← ENNReal.ofReal_mul (inv_nonneg.2 (unitBallVolume_pos d).le),
    inv_mul_cancel₀ (unitBallVolume_pos d).ne', ENNReal.ofReal_one]

theorem ae_norm_le_one_uniformBallMeasure (d : ℕ) :
    ∀ᵐ y ∂(uniformBallMeasure d), ‖y‖ ≤ 1 := by
  rw [ae_iff,
    show {y : EuclideanSpace ℝ (Fin d) | ¬ ‖y‖ ≤ 1} =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ by
      ext y; simp [Metric.mem_closedBall, dist_zero_right],
    uniformBallMeasure_def,
    withDensity_apply _ (measurableSet_closedBall (x := (0 : _)) (ε := 1)).compl]
  refine setLIntegral_eq_zero (measurableSet_closedBall (x := (0 : _)) (ε := 1)).compl fun y hy ↦ ?_
  simp only [mem_compl_iff] at hy; simp [unitBallDensity_def, hy]

/-- Convolution of a measure $\mu$ on $\mathbb{R}^d$ with the uniform distribution on
$B_\varepsilon$, representing the law of $X + \varepsilon \eta$ with
$\eta \sim \mathrm{Unif}(B_1)$ independent of $X \sim \mu$ (Section 5). -/
def ballSmoothedMeasure {d : ℕ} (ε : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (μ.prod (uniformBallMeasure d)).map fun p ↦ p.1 + ε • p.2

/-- Definitional expansion of `ballSmoothedMeasure`. -/
theorem ballSmoothedMeasure_def {d : ℕ} (ε : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    ballSmoothedMeasure ε μ =
      (μ.prod (uniformBallMeasure d)).map fun p ↦ p.1 + ε • p.2 := by
  rw [ballSmoothedMeasure]

/-- If $\mu$ is a probability measure, then `ballSmoothedMeasure ε μ` is a probability measure. -/
instance isProbabilityMeasure_ballSmoothedMeasure {d : ℕ} (ε : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (ballSmoothedMeasure ε μ) :=
  ⟨by rw [ballSmoothedMeasure_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

theorem ballSmoothedMeasure_eq_map_add_smul {d : ℕ} (ε : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ballSmoothedMeasure ε μ =
      (μ.prod ((uniformBallMeasure d).map (ε • ·))).map (fun p ↦ p.1 + p.2) := by
  have hprod : μ.prod ((uniformBallMeasure d).map (ε • ·)) =
      (μ.prod (uniformBallMeasure d)).map (fun p ↦ (p.1, ε • p.2)) := by
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.map_apply (by fun_prop) (hs.prod ht), Measure.map_apply (by fun_prop) ht,
      show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (p.1, ε • p.2)) ⁻¹'
        (s ×ˢ t) = s ×ˢ ((ε • ·) ⁻¹' t) by ext; simp, Measure.prod_prod]
  rw [ballSmoothedMeasure_def, hprod, Measure.map_map (by fun_prop) (by fun_prop)]; rfl

/-- Characteristic function factorization for ball smoothing (Section 5):
$\widehat{\mu_\varepsilon}(t) = \widehat{\mu}(t) \, \widehat{w}(\varepsilon t)$, where
$w(x) = \omega_d^{-1} \mathbf{1}_{B_1}(x)$ is the uniform density on $B_1$. -/
theorem charFun_ballSmoothedMeasure {d : ℕ} (ε : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (t : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.charFun (ballSmoothedMeasure ε μ) t =
      MeasureTheory.charFun μ t * unnormFourier (unitBallDensity d) (ε • t) := by
  rw [ballSmoothedMeasure_eq_map_add_smul,
    congrFun ProbabilityTheory.charFun_map_add_prod_eq_mul t, Pi.mul_apply,
    MeasureTheory.charFun_map_smul,
    unnormFourier_eq_charFun_withDensity (unitBallDensity_nonneg d)
      (measurable_unitBallDensity d) (ε • t), uniformBallMeasure_def]

end BallSmoothing

/-! ### 2. Wasserstein Perturbation Bound and $L^p$ Moment Stability (Equations (5.1)–(5.2)) -/

section PerturbationAndMoments

private lemma hasFiniteMoment_one_ballSmoothedMeasure {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) :
    TauCeti.HasFiniteMoment 1 (ballSmoothedMeasure ε μ) := by
  have hnormμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) μ :=
    hμ.integrable_of_lipschitzWith (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]; exact abs_norm_sub_norm_le x y)
  refine TauCeti.hasFiniteMoment_def.2 ⟨0, ?_⟩
  dsimp only [MemLp]
  rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist_right.aestronglyMeasurable,
    show (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖edist (0 : EuclideanSpace ℝ (Fin d)) z‖ₑ) =
      fun z ↦ ‖‖z‖‖ₑ from funext fun z ↦ by simp [edist_dist]]
  have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1 + ε • p.2‖) (μ.prod (uniformBallMeasure d)) := by
    refine Integrable.mono'
      ((hnormμ.comp_fst (ν := uniformBallMeasure d)).add (integrable_const ε)) (by fun_prop) ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ)
      (ν := uniformBallMeasure d)).ae (ae_norm_le_one_uniformBallMeasure d)] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]; dsimp only [Pi.add_apply]; nlinarith)
  rw [ballSmoothedMeasure_def]
  exact ((integrable_map_measure continuous_norm.aestronglyMeasurable
    (by fun_prop)).2 hint_prod).hasFiniteIntegral

/-- **Equation (5.1)** (Bobkov–Götze, `arXiv:2412.10276`, Section 5):
For probability measures $\mu, \nu$ on $\mathbb{R}^d$ with finite first moments and
$\varepsilon \ge 0$,
$$W_1(\mu, \nu) \le W_1(\mu_\varepsilon, \nu_\varepsilon) + 2\varepsilon.$$ -/
theorem wassersteinEDist_toReal_le_ballSmoothedMeasure_add {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
      (TauCeti.wassersteinEDist 1 (ballSmoothedMeasure ε μ)
        (ballSmoothedMeasure ε ν)).toReal + 2 * ε := by
  have hμε := hasFiniteMoment_one_ballSmoothedMeasure hε hμ
  have hνε := hasFiniteMoment_one_ballSmoothedMeasure hε hν
  have hfin_sm : TauCeti.wassersteinEDist 1
      (ballSmoothedMeasure ε μ) (ballSmoothedMeasure ε ν) ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hμε).mp hνε
  have hrhs_nn : 0 ≤ (TauCeti.wassersteinEDist 1
      (ballSmoothedMeasure ε μ) (ballSmoothedMeasure ε ν)).toReal + 2 * ε := by
    linarith [ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 1
      (ballSmoothedMeasure ε μ) (ballSmoothedMeasure ε ν))]
  rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero hμ hν 0]
  refine ENNReal.toReal_le_of_le_ofReal hrhs_nn
    (iSup₂_le fun u huLip ↦ iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal ?_)
  have hshift_bound : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
      TauCeti.HasFiniteMoment 1 ρ →
      |∫ z, u z ∂(ballSmoothedMeasure ε ρ) - ∫ x, u x ∂ρ| ≤ ε := by
    intro ρ _ hρ
    have huint_fst : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u p.1) (ρ.prod (uniformBallMeasure d)) :=
      (hρ.integrable_of_lipschitzWith huLip).comp_fst (ν := uniformBallMeasure d)
    have huint_sm : Integrable u (ballSmoothedMeasure ε ρ) :=
      (hasFiniteMoment_one_ballSmoothedMeasure hε hρ).integrable_of_lipschitzWith huLip
    rw [ballSmoothedMeasure_def] at huint_sm
    have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u (p.1 + ε • p.2)) (ρ.prod (uniformBallMeasure d)) :=
      (integrable_map_measure huLip.continuous.aestronglyMeasurable (by fun_prop)).1 huint_sm
    rw [ballSmoothedMeasure_def, integral_map (by fun_prop) huLip.continuous.aestronglyMeasurable,
      show ∫ x, u x ∂ρ = ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        u p.1 ∂(ρ.prod (uniformBallMeasure d)) by rw [integral_prod _ huint_fst]; simp,
      ← integral_sub hprod_int huint_fst]
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae (hprod_int.sub huint_fst).abs
      (integrable_const ε) ?_).trans_eq (by simp))
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := ρ)
      (ν := uniformBallMeasure d)).ae (ae_norm_le_one_uniformBallMeasure d)] with p hp
    have hlip := huLip.dist_le_mul (p.1 + ε • p.2) p.1
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hε] at hlip
    exact hlip.trans (mul_le_of_le_one_right hε hp)
  have hw_sm : ∫ z, u z ∂(ballSmoothedMeasure ε μ) - ∫ z, u z ∂(ballSmoothedMeasure ε ν) ≤
      (TauCeti.wassersteinEDist 1
        (ballSmoothedMeasure ε μ) (ballSmoothedMeasure ε ν)).toReal := by
    have h3 := ENNReal.toReal_mono hfin_sm
      (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
        (μ := ballSmoothedMeasure ε μ) (ν := ballSmoothedMeasure ε ν) huLip
        (hμε.integrable_of_lipschitzWith huLip) (hνε.integrable_of_lipschitzWith huLip))
    by_cases hnonneg : 0 ≤ ∫ z, u z ∂(ballSmoothedMeasure ε μ) -
        ∫ z, u z ∂(ballSmoothedMeasure ε ν)
    · rwa [ENNReal.toReal_ofReal hnonneg] at h3
    · push Not at hnonneg
      linarith [ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 1
        (ballSmoothedMeasure ε μ) (ballSmoothedMeasure ε ν))]
  have hbμ := abs_le.1 (hshift_bound μ hμ)
  have hbν := abs_le.1 (hshift_bound ν hν)
  linarith

private lemma rpow_add_le_linear_of_pos {p b ε t : ℝ} (hp : 1 < p) (hb : 0 < b) (hε : 0 ≤ ε)
    (ht : 0 ≤ t) :
    (t + ε) ^ p ≤
      (b + ε) ^ (p - 1) * b ^ (1 - p) * t ^ p + (b + ε) ^ (p - 1) * ε := by
  have hbe : 0 < b + ε := by linarith
  let w₁ : ℝ := b / (b + ε)
  let w₂ : ℝ := ε / (b + ε)
  have hwsum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; rw [← add_div, div_self hbe.ne']
  have hconv := (convexOn_rpow hp.le).2 (mem_Ici.2 (div_nonneg ht hb.le))
    (mem_Ici.2 zero_le_one) (by positivity : 0 ≤ w₁) (by positivity : 0 ≤ w₂) hwsum
  simp only [smul_eq_mul, Real.one_rpow, mul_one] at hconv
  have hlin : w₁ * (t / b) + w₂ = (t + ε) / (b + ε) := by
    dsimp only [w₁, w₂]; field_simp [hb.ne', hbe.ne']
  rw [hlin, Real.div_rpow (by linarith) hbe.le, div_le_iff₀ (Real.rpow_pos_of_pos hbe _)] at hconv
  have hbe_pow : (b + ε) ^ p = (b + ε) ^ (p - 1) * (b + ε) := by
    rw [← Real.rpow_add_one hbe.ne', sub_add_cancel]
  have hb_pow : b ^ (1 - p) = b * (b ^ p)⁻¹ := by
    rw [Real.rpow_sub hb, Real.rpow_one, div_eq_mul_inv]
  refine hconv.trans_eq ?_
  rw [add_mul]; congr 1
  · dsimp only [w₁]; rw [Real.div_rpow ht hb.le, hbe_pow, hb_pow]
    field_simp [hb.ne', hbe.ne', (Real.rpow_pos_of_pos hb p).ne']
  · dsimp only [w₂]; rw [hbe_pow]; field_simp [hbe.ne']

private lemma integrable_and_integral_norm_rpow_ballSmoothedMeasure_le {d : ℕ} {p b ε : ℝ}
    (hp : 1 < p) (hb : 0 ≤ b) (hε : 0 ≤ ε)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hintp : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) μ)
    (hmom : ∫ x, ‖x‖ ^ p ∂μ ≤ b ^ p) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) (ballSmoothedMeasure ε μ) ∧
      ∫ x, ‖x‖ ^ p ∂(ballSmoothedMeasure ε μ) ≤ (b + ε) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hmeas_rpow : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p)
      ((μ.prod (uniformBallMeasure d)).map fun p ↦ p.1 + ε • p.2) :=
    (continuous_norm.rpow_const (fun _ ↦ Or.inr hp0.le)).aestronglyMeasurable.aemeasurable
  rw [ballSmoothedMeasure_def]
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · rw [Real.zero_rpow hp0.ne'] at hmom
    have hae_zero : ∀ᵐ x ∂μ, ‖x‖ = 0 := by
      have h0 := (integral_eq_zero_iff_of_nonneg
        (fun x ↦ Real.rpow_nonneg (norm_nonneg x) p) hintp).1
        (le_antisymm hmom (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg x) p))
      filter_upwards [h0] with x hx; exact (Real.rpow_eq_zero (norm_nonneg x) hp0.ne').1 hx
    have hae_bound : ∀ᵐ q ∂(μ.prod (uniformBallMeasure d)), ‖q.1 + ε • q.2‖ ^ p ≤ ε ^ p := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ)
        (ν := uniformBallMeasure d)).ae hae_zero,
        (Measure.quasiMeasurePreserving_snd (μ := μ)
        (ν := uniformBallMeasure d)).ae (ae_norm_le_one_uniformBallMeasure d)] with q hq1 hq2
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
      calc ‖q.1 + ε • q.2‖ ≤ ‖q.1‖ + ‖ε • q.2‖ := norm_add_le _ _
        _ = 0 + ε * ‖q.2‖ := by rw [hq1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
        _ ≤ ε := by nlinarith
    have hint_prod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖q.1 + ε • q.2‖ ^ p) (μ.prod (uniformBallMeasure d)) :=
      Integrable.mono' (integrable_const (ε ^ p)) (by fun_prop) (hae_bound.mono fun q hq ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]; exact hq)
    refine ⟨(integrable_map_measure hmeas_rpow.aestronglyMeasurable (by fun_prop)).2 hint_prod, ?_⟩
    rw [integral_map (by fun_prop) hmeas_rpow.aestronglyMeasurable]
    exact (integral_mono_ae hint_prod (integrable_const (ε ^ p)) hae_bound).trans_eq (by simp)
  · set C₁ : ℝ := (b + ε) ^ (p - 1) * b ^ (1 - p)
    set C₂ : ℝ := (b + ε) ^ (p - 1) * ε
    have hfst_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖q.1‖ ^ p) (μ.prod (uniformBallMeasure d)) := hintp.comp_fst (ν := uniformBallMeasure d)
    have hdom : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        C₁ * ‖q.1‖ ^ p + C₂) (μ.prod (uniformBallMeasure d)) :=
      (hfst_int.const_mul C₁).add (integrable_const C₂)
    have hae_bound : ∀ᵐ q ∂(μ.prod (uniformBallMeasure d)),
        ‖q.1 + ε • q.2‖ ^ p ≤ C₁ * ‖q.1‖ ^ p + C₂ := by
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ)
        (ν := uniformBallMeasure d)).ae (ae_norm_le_one_uniformBallMeasure d)] with q hq
      have hnorm : ‖q.1 + ε • q.2‖ ≤ ‖q.1‖ + ε := by
        calc ‖q.1 + ε • q.2‖ ≤ ‖q.1‖ + ‖ε • q.2‖ := norm_add_le _ _
          _ = ‖q.1‖ + ε * ‖q.2‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
          _ ≤ ‖q.1‖ + ε := by nlinarith
      exact (Real.rpow_le_rpow (norm_nonneg _) hnorm hp0.le).trans
        (rpow_add_le_linear_of_pos hp hbpos hε (norm_nonneg q.1))
    have hint_prod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖q.1 + ε • q.2‖ ^ p) (μ.prod (uniformBallMeasure d)) :=
      Integrable.mono' hdom (by fun_prop) (hae_bound.mono fun q hq ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]; exact hq)
    have hbe : 0 < b + ε := by linarith
    have hC₁_nn : 0 ≤ C₁ := by positivity
    refine ⟨(integrable_map_measure hmeas_rpow.aestronglyMeasurable (by fun_prop)).2 hint_prod, ?_⟩
    rw [integral_map (by fun_prop) hmeas_rpow.aestronglyMeasurable]
    calc ∫ q, ‖q.1 + ε • q.2‖ ^ p ∂(μ.prod (uniformBallMeasure d))
        ≤ ∫ q, (C₁ * ‖q.1‖ ^ p + C₂) ∂(μ.prod (uniformBallMeasure d)) :=
          integral_mono_ae hint_prod hdom hae_bound
      _ = C₁ * (∫ x, ‖x‖ ^ p ∂μ) + C₂ := by
          rw [integral_add (hfst_int.const_mul C₁) (integrable_const C₂),
            integral_const_mul, integral_prod _ hfst_int]; simp
      _ ≤ C₁ * b ^ p + C₂ := by gcongr
      _ = (b + ε) ^ p := by
          dsimp only [C₁, C₂]
          have h1 : b ^ (1 - p) * b ^ p = b := by
            rw [← Real.rpow_add hbpos, sub_add_cancel, Real.rpow_one]
          have h2 : (b + ε) ^ (p - 1) * (b + ε) = (b + ε) ^ p := by
            rw [← Real.rpow_add_one hbe.ne', sub_add_cancel]
          calc (b + ε) ^ (p - 1) * b ^ (1 - p) * b ^ p + (b + ε) ^ (p - 1) * ε
              = (b + ε) ^ (p - 1) * (b ^ (1 - p) * b ^ p) + (b + ε) ^ (p - 1) * ε := by ring
            _ = (b + ε) ^ (p - 1) * (b + ε) := by rw [h1]; ring
            _ = (b + ε) ^ p := h2

/-- Integrability of $\|x\|^p$ under the ball-smoothed measure `ballSmoothedMeasure ε μ`
(Section 5). -/
theorem integrable_norm_rpow_ballSmoothedMeasure {d : ℕ} {p b ε : ℝ} (hp : 1 < p) (hb : 0 ≤ b)
    (hε : 0 ≤ ε) {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hintp : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) μ)
    (hmom : ∫ x, ‖x‖ ^ p ∂μ ≤ b ^ p) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) (ballSmoothedMeasure ε μ) :=
  (integrable_and_integral_norm_rpow_ballSmoothedMeasure_le hp hb hε hintp hmom).1

/-- $L^p$ moment bound for the ball-smoothed measure (Section 5):
if $\int \|x\|^p \, d\mu \le b^p$ ($p > 1, b \ge 0$) and $\varepsilon \ge 0$, then
$\int \|x\|^p \, d\mu_\varepsilon \le (b + \varepsilon)^p$. -/
theorem integral_norm_rpow_ballSmoothedMeasure_le {d : ℕ} {p b ε : ℝ} (hp : 1 < p) (hb : 0 ≤ b)
    (hε : 0 ≤ ε) {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hintp : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) μ)
    (hmom : ∫ x, ‖x‖ ^ p ∂μ ≤ b ^ p) :
    ∫ x, ‖x‖ ^ p ∂(ballSmoothedMeasure ε μ) ≤ (b + ε) ^ p :=
  (integrable_and_integral_norm_rpow_ballSmoothedMeasure_le hp hb hε hintp hmom).2

/-- **Equation (5.2)** (Bobkov–Götze, `arXiv:2412.10276`, Section 5):
For probability measures $\mu, \nu$ on $\mathbb{R}^d$ with $\int \|x\|^p \, d\mu \le b^p$ and
$\int \|y\|^p \, d\nu \le b^p$ ($p > 1, b \ge 0$), and for $\varepsilon \ge 0, r > 0$,
$$W_1(\mu, \nu) \le 3 \, W^{(r)}(\mu_\varepsilon, \nu_\varepsilon) +
  4(b + \varepsilon) \left(\frac{2(b + \varepsilon)}{r}\right)^{p - 1} + 2\varepsilon.$$ -/
theorem wassersteinEDist_toReal_le_truncatedWassersteinW1_ballSmoothedMeasure {d : ℕ}
    {p b ε r : ℝ} (hp : 1 < p) (hb : 0 ≤ b) (hε : 0 ≤ ε) (hr : 0 < r)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hintμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) μ)
    (hintν : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) ν)
    (hmomμ : ∫ x, ‖x‖ ^ p ∂μ ≤ b ^ p)
    (hmomν : ∫ x, ‖x‖ ^ p ∂ν ≤ b ^ p) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
      3 * truncatedWassersteinW1 r (ballSmoothedMeasure ε μ) (ballSmoothedMeasure ε ν) +
        4 * (b + ε) * (2 * (b + ε) / r) ^ (p - 1) + 2 * ε := by
  have h1 := wassersteinEDist_toReal_le_ballSmoothedMeasure_add hε
    (hasFiniteMoment_one_of_rpow_le hp hintμ) (hasFiniteMoment_one_of_rpow_le hp hintν)
  have h2 := wassersteinEDist_toReal_le_truncatedWassersteinW1 hp (by linarith) hr
    (integrable_norm_rpow_ballSmoothedMeasure hp hb hε hintμ hmomμ)
    (integrable_norm_rpow_ballSmoothedMeasure hp hb hε hintν hmomν)
    (integral_norm_rpow_ballSmoothedMeasure_le hp hb hε hintμ hmomμ)
    (integral_norm_rpow_ballSmoothedMeasure_le hp hb hε hintν hmomν)
  linarith

end PerturbationAndMoments

end Papers.arxiv_2412_10276
