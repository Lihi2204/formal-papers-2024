module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Molinaro, Samuel Lanthaler, Bogdan
   Raonić, Tobias Rohner, Victor Armegioiu, Stephan Simonis, Dana Grund, Yannick Ramic, Zhong Yi
   Wan, Fei Sha, Siddhartha Mishra, Leonardo Zepeda-Núñez, "Generative AI for fast and accurate
   statistical computation of fluids", arXiv:2409.18359 (v1), https://arxiv.org/abs/2409.18359.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18359.BayesOptimalDenoiser
public import Papers.arxiv_2409_18359.ToyModel1
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Toy Model 1: Optimal Denoiser Regularity and Wasserstein Statistical Limit

Uniform-in-$\sigma$ spatial derivative and Lipschitz bounds and zero-noise clamping limit for
$D_{\mathrm{opt}}$, and $1$-Wasserstein convergence of $\mu^{(1/N)}$ to $\mu$, from
`Arxiv2/06SL.tex` (SI §2.2 &
§2.4.4, `arXiv:2409.18359v1`; continued in `Papers/arxiv_2409_18359/ToyModel1Convergence.lean`).

## Main declarations

* `Papers.arxiv_2409_18359.toy1ClampG`, `Papers.arxiv_2409_18359.toy1BaseOptDenoiserDeriv`,
  `Papers.arxiv_2409_18359.toy1LimitOptDenoiserDeriv`,
  `Papers.arxiv_2409_18359.hasDerivAt_toy1BaseOptDenoiser`,
  `Papers.arxiv_2409_18359.lem_tm1_deriv_le`, `Papers.arxiv_2409_18359.lem_tm1_deriv_mem_Icc`,
  `Papers.arxiv_2409_18359.lem_tm1_deriv_uniform`, `Papers.arxiv_2409_18359.lem_tm1_lipschitz`,
  `Papers.arxiv_2409_18359.lem_tm1_lipschitz_uniform`,
  `Papers.arxiv_2409_18359.lem_tm1_tendsto_zero_noise`,
  `Papers.arxiv_2409_18359.lem_tm1_tendsto_zero_noise_zero_mean`,
  `Papers.arxiv_2409_18359.lem_tm1_unshifted_counterexample`: uniform derivative/Lipschitz
  bounds and zero-noise clamping limit.
* `Papers.arxiv_2409_18359.lem_1d_statlim_le`, `Papers.arxiv_2409_18359.lem_1d_statlim`,
  `Papers.arxiv_2409_18359.toy1_wassersteinEDist_empirical_limit_le`,
  `Papers.arxiv_2409_18359.lem_1d_statlim_wasserstein`: Kantorovich–Rubinstein and
  $1$-Wasserstein convergence $W_1(\mu^{(1/N)}, \mu) \le 2(K_m + 1)/N \to 0$.

## Formalization Notes

* In `arXiv:2409.18359v1`, the display equation in `\label{lem:tm1}` (`06SL.tex` line 2063)
  writes $\lim_{\sigma \to 0} D_{\mathrm{opt}}(u; \bar{u}, \sigma) = g(u - m(\bar{u}))$,
  omitting the outer $m(\bar{u}) + \dots$ shift noted in the proof (`06SL.tex` line 2284). We prove
  the shifted limit (`lem_tm1_tendsto_zero_noise`) and an explicit counterexample
  (`lem_tm1_unshifted_counterexample`) whenever $m(\bar{u}) \ne 0$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_18359

/-! ### 1. Regularity and Zero-Noise Limit of the Limiting Optimal Denoiser (`lem:tm1`) -/

/-- Clamping projection $g : \mathbb{R} \to [-1, 1]$ given by $g(u) = \max(-1, \min(1, u))$. -/
def toy1ClampG (u : ℝ) : ℝ := max (-1) (min 1 u)

/-- Definitional unfolding of `toy1ClampG`. -/
theorem toy1ClampG_def (u : ℝ) : toy1ClampG u = max (-1) (min 1 u) := rfl

/-- For $u \le -1$, $g(u) = -1$. -/
@[simp, grind =]
theorem toy1ClampG_of_le_neg_one {u : ℝ} (hu : u ≤ -1) : toy1ClampG u = -1 := by
  rw [toy1ClampG, min_eq_right (by linarith), max_eq_left hu]

/-- On $[-1, 1]$, $g(u) = u$. -/
@[simp, grind =]
theorem toy1ClampG_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) : toy1ClampG u = u := by
  rw [toy1ClampG, min_eq_right hu.2, max_eq_right hu.1]

/-- For $1 \le u$, $g(u) = 1$. -/
@[simp, grind =]
theorem toy1ClampG_of_one_le {u : ℝ} (hu : 1 ≤ u) : toy1ClampG u = 1 := by
  rw [toy1ClampG, min_eq_left hu, max_eq_right (by norm_num)]

/-- The clamping projection $g$ takes values in $[-1, 1]$. -/
theorem toy1ClampG_mem_Icc (u : ℝ) : toy1ClampG u ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The clamping projection $g$ is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_toy1ClampG : LipschitzWith 1 toy1ClampG := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have h1 := (LipschitzWith.id.const_max (-1)).dist_le_mul (min 1 x) (min 1 y)
  have h2 := (LipschitzWith.id.const_min 1).dist_le_mul x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq] at h1 h2; exact h1.trans h2

/-- For any probability measure $\rho$ supported a.e. on $[-1, 1]$,
`toy1MeasureDenoiser rho z sigma` lies in $[-1, 1]$. -/
theorem toy1MeasureDenoiser_mem_Icc {rho : Measure ℝ} [IsProbabilityMeasure rho]
    (hae : ∀ᵐ y ∂rho, y ∈ Set.Icc (-1 : ℝ) 1) (z sigma : ℝ) :
    toy1MeasureDenoiser rho z sigma ∈ Set.Icc (-1 : ℝ) 1 := by
  have hden := integral_toy1GaussianWeight_pos_of_ae_mem_Icc z sigma hae
  have hw := integrable_toy1GaussianWeight z sigma rho
  have hyw := integrable_mul_toy1GaussianWeight_of_ae_mem_Icc z sigma hae
  have hlow : -(∫ y, toy1GaussianWeight z sigma y ∂rho) ≤
      ∫ y, y * toy1GaussianWeight z sigma y ∂rho := by
    rw [← integral_neg]; exact integral_mono_ae hw.neg hyw
      (hae.mono fun y hy => by nlinarith [hy.1, (toy1GaussianWeight_pos z sigma y).le])
  have hhigh : ∫ y, y * toy1GaussianWeight z sigma y ∂rho ≤
      ∫ y, toy1GaussianWeight z sigma y ∂rho := integral_mono_ae hyw hw
    (hae.mono fun y hy => by nlinarith [hy.2, (toy1GaussianWeight_pos z sigma y).le])
  rw [toy1MeasureDenoiser_def, Set.mem_Icc, le_div_iff₀ hden, div_le_iff₀ hden]
  exact ⟨by linarith, by linarith⟩

/-- The base optimal denoiser $D_{\mathrm{opt}}^0(z; \sigma)$ takes values in $[-1, 1]$. -/
theorem toy1BaseOptDenoiser_mem_Icc (z sigma : ℝ) :
    toy1BaseOptDenoiser z sigma ∈ Set.Icc (-1 : ℝ) 1 := by
  have := isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  rw [toy1BaseOptDenoiser_def]; exact toy1MeasureDenoiser_mem_Icc
    (ae_mem_Ioc_uniformMeasure.mono fun _ hy => Set.Ioc_subset_Icc_self hy) z sigma

/-- The limiting conditional optimal denoiser $D_{\mathrm{opt}}(w; \bar{u}, \sigma)$ takes values
in $[m(\bar{u}) - 1, m(\bar{u}) + 1]$. -/
theorem toy1LimitOptDenoiser_mem_Icc (m : ℝ → ℝ) (w uBar sigma : ℝ) :
    toy1LimitOptDenoiser m w uBar sigma ∈ Set.Icc (m uBar - 1) (m uBar + 1) := by
  rw [toy1LimitOptDenoiser_eq_add_base]
  have h := toy1BaseOptDenoiser_mem_Icc (w - m uBar) sigma
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Spatial derivative $\partial_z D_{\mathrm{opt}}^0(z; \sigma)$ for $\mathcal{U}([-1, 1])$. -/
def toy1BaseOptDenoiserDeriv (z sigma : ℝ) : ℝ :=
  (∫ y, (y - toy1BaseOptDenoiser z sigma) ^ 2 *
      toy1GaussianWeight z sigma y ∂uniformMeasure (-1) 1) /
    (sigma ^ 2 * ∫ y, toy1GaussianWeight z sigma y ∂uniformMeasure (-1) 1)

/-- Definitional unfolding of `toy1BaseOptDenoiserDeriv`. -/
theorem toy1BaseOptDenoiserDeriv_def (z sigma : ℝ) :
    toy1BaseOptDenoiserDeriv z sigma =
      (∫ y, (y - toy1BaseOptDenoiser z sigma) ^ 2 *
          toy1GaussianWeight z sigma y ∂uniformMeasure (-1) 1) /
        (sigma ^ 2 * ∫ y, toy1GaussianWeight z sigma y ∂uniformMeasure (-1) 1) := rfl

/-- Spatial derivative $\partial_w D_{\mathrm{opt}}(w; \bar{u}, \sigma)$ (`eq:dl`, Lemma 2.18). -/
def toy1LimitOptDenoiserDeriv (m : ℝ → ℝ) (w uBar sigma : ℝ) : ℝ :=
  (∫ y, (y - toy1BaseOptDenoiser (w - m uBar) sigma) ^ 2 *
      toy1GaussianWeight (w - m uBar) sigma y ∂uniformMeasure (-1) 1) /
    (sigma ^ 2 * ∫ y, toy1GaussianWeight (w - m uBar) sigma y ∂uniformMeasure (-1) 1)

/-- Reduction of `toy1LimitOptDenoiserDeriv` to `toy1BaseOptDenoiserDeriv`. -/
theorem toy1LimitOptDenoiserDeriv_eq_base (m : ℝ → ℝ) (w uBar sigma : ℝ) :
    toy1LimitOptDenoiserDeriv m w uBar sigma = toy1BaseOptDenoiserDeriv (w - m uBar) sigma := rfl

/-- For every $\sigma \ne 0$, $0 \le \partial_w D_{\mathrm{opt}}(w; \bar{u}, \sigma) \le
4 / \sigma^2$. -/
theorem lem_tm1_deriv_le (m : ℝ → ℝ) (w uBar : ℝ) {sigma : ℝ} (hsig : sigma ≠ 0) :
    toy1LimitOptDenoiserDeriv m w uBar sigma ∈ Set.Icc (0 : ℝ) (4 / sigma ^ 2) := by
  have := isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  set z := w - m uBar; set d := toy1BaseOptDenoiser z sigma
  have hd := toy1BaseOptDenoiser_mem_Icc z sigma
  have hden := integral_toy1GaussianWeight_uniformMeasure_pos z sigma
  have hsig_pos : 0 < sigma ^ 2 := sq_pos_of_ne_zero hsig
  have hae : ∀ᵐ y ∂uniformMeasure (-1) 1, y ∈ Set.Icc (-1 : ℝ) 1 :=
    ae_mem_Ioc_uniformMeasure.mono fun _ hy => Set.Ioc_subset_Icc_self hy
  have hint_num : Integrable (fun y => (y - d) ^ 2 * toy1GaussianWeight z sigma y)
      (uniformMeasure (-1) 1) := integrable_uniformMeasure
    ((((continuous_id.sub continuous_const).pow 2).mul
      (continuous_toy1GaussianWeight z sigma)).integrableOn_Ioc)
  have hnum_le : ∫ y, (y - d) ^ 2 * toy1GaussianWeight z sigma y ∂uniformMeasure (-1) 1 ≤
      4 * ∫ y, toy1GaussianWeight z sigma y ∂uniformMeasure (-1) 1 := by
    rw [← integral_const_mul]; refine integral_mono_ae hint_num
      ((integrable_toy1GaussianWeight z sigma _).const_mul 4) (hae.mono fun y hy => ?_)
    have habs : |y - d| ≤ 2 := abs_le.mpr ⟨by linarith [hy.1, hd.2], by linarith [hy.2, hd.1]⟩
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs (y - d), abs_nonneg (y - d)])
      (toy1GaussianWeight_pos z sigma y).le
  rw [toy1LimitOptDenoiserDeriv, Set.mem_Icc]
  exact ⟨div_nonneg (integral_nonneg fun y => mul_nonneg (sq_nonneg _)
      (toy1GaussianWeight_pos z sigma y).le) (mul_nonneg hsig_pos.le hden.le),
    (div_le_iff₀ (mul_pos hsig_pos hden)).mpr (hnum_le.trans_eq (by field_simp))⟩

/-- In the large-noise regime $|\sigma| \ge 2$,
$0 \le \partial_w D_{\mathrm{opt}}(w; \bar{u}, \sigma) \le 1$. -/
theorem lem_tm1_deriv_mem_Icc (m : ℝ → ℝ) (w uBar : ℝ) {sigma : ℝ} (hsig : 2 ≤ |sigma|) :
    toy1LimitOptDenoiserDeriv m w uBar sigma ∈ Set.Icc (0 : ℝ) 1 := by
  have hsig0 : sigma ≠ 0 := fun h => by rw [h, abs_zero] at hsig; linarith
  exact ⟨(lem_tm1_deriv_le m w uBar hsig0).1, (lem_tm1_deriv_le m w uBar hsig0).2.trans
    ((div_le_one (by positivity)).mpr (by nlinarith [sq_abs sigma]))⟩

private theorem hasDerivAt_toy1GaussianWeight_left (x sigma y : ℝ) :
    HasDerivAt (fun t => toy1GaussianWeight t sigma y)
      (((y - x) / sigma ^ 2) * toy1GaussianWeight x sigma y) x := by
  have h1 : HasDerivAt (fun t => y - t) (-1) x := by
    simpa using (hasDerivAt_const x y).fun_sub (hasDerivAt_id x)
  have h3 : HasDerivAt (fun t => -((y - t) ^ 2) / (2 * sigma ^ 2)) ((y - x) / sigma ^ 2) x :=
    ((h1.pow 2).neg.div_const (2 * sigma ^ 2)).congr_deriv (by ring)
  simp_rw [toy1GaussianWeight_def]; refine ((Real.hasDerivAt_exp _).comp x h3).congr_deriv ?_; ring

private theorem hasDerivAt_toy1GaussianWeight_right (z sigma y : ℝ) :
    HasDerivAt (fun t => toy1GaussianWeight z sigma t)
      (-((y - z) / sigma ^ 2) * toy1GaussianWeight z sigma y) y := by
  have h1 : HasDerivAt (fun t => t - z) 1 y := by simpa using (hasDerivAt_id y).sub_const z
  have h2 : HasDerivAt (fun t => -((t - z) ^ 2) / (2 * sigma ^ 2)) (-((y - z) / sigma ^ 2)) y :=
    ((h1.pow 2).neg.div_const (2 * sigma ^ 2)).congr_deriv (by ring)
  simp_rw [toy1GaussianWeight_def]; refine ((Real.hasDerivAt_exp _).comp y h2).congr_deriv ?_; ring

/-- Differentiability of $z \mapsto D_{\mathrm{opt}}^0(z; \sigma)$ for all $\sigma \ne 0$. -/
theorem hasDerivAt_toy1BaseOptDenoiser (z : ℝ) {sigma : ℝ} (hsig : sigma ≠ 0) :
    HasDerivAt (fun x => toy1BaseOptDenoiser x sigma) (toy1BaseOptDenoiserDeriv z sigma) z := by
  set μ₀ := uniformMeasure (-1) 1; have hsig_pos : 0 < sigma ^ 2 := sq_pos_of_ne_zero hsig
  have hae : ∀ᵐ y ∂μ₀, y ∈ Set.Icc (-1 : ℝ) 1 :=
    ae_mem_Ioc_uniformMeasure.mono fun _ hy => Set.Ioc_subset_Icc_self hy
  let F1 : ℝ → ℝ → ℝ := fun x y => toy1GaussianWeight x sigma y
  let F1' : ℝ → ℝ → ℝ := fun x y => ((y - x) / sigma ^ 2) * toy1GaussianWeight x sigma y
  let F2 : ℝ → ℝ → ℝ := fun x y => y * toy1GaussianWeight x sigma y
  let F2' : ℝ → ℝ → ℝ := fun x y => y * (((y - x) / sigma ^ 2) * toy1GaussianWeight x sigma y)
  have hs : Set.Ioo (z - 1) (z + 1) ∈ 𝓝 z := Ioo_mem_nhds (by linarith) (by linarith)
  have hF1'_b : ∀ᵐ y ∂μ₀, ∀ x ∈ Set.Ioo (z - 1) (z + 1), ‖F1' x y‖ ≤ (|z| + 2) / sigma ^ 2 :=
    hae.mono fun y hy x hx => by
      have hxz : |x - z| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hx1 : |x| ≤ |z| + 1 := by
        have h := abs_add_le (x - z) z; rw [sub_add_cancel] at h; linarith
      have hw := toy1GaussianWeight_mem_Icc x sigma y
      rw [Real.norm_eq_abs]; dsimp [F1']
      rw [abs_mul, abs_div, abs_of_pos hsig_pos, abs_of_nonneg hw.1]
      exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hsig_pos.le) hw.2).trans
        (div_le_div_of_nonneg_right ((abs_sub y x).trans (by linarith [abs_le.mpr hy]))
          hsig_pos.le)
  have hF2'_b : ∀ᵐ y ∂μ₀, ∀ x ∈ Set.Ioo (z - 1) (z + 1), ‖F2' x y‖ ≤ (|z| + 2) / sigma ^ 2 :=
    (hae.and hF1'_b).mono fun y ⟨hy, hb⟩ x hx => by
      have hbx := hb x hx; rw [Real.norm_eq_abs] at hbx ⊢; dsimp [F2']; rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hy)).trans hbx
  have hD1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F1) (F' := F1') hs
    (Eventually.of_forall fun x => (continuous_toy1GaussianWeight x sigma).aestronglyMeasurable)
    (integrable_toy1GaussianWeight z sigma μ₀) (((continuous_id.sub continuous_const).div_const _
      |>.mul (continuous_toy1GaussianWeight z sigma)).aestronglyMeasurable)
    hF1'_b (integrable_const _) (Eventually.of_forall fun y x _ =>
      hasDerivAt_toy1GaussianWeight_left x sigma y)).2
  have hD2 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F2) (F' := F2') hs
    (Eventually.of_forall fun x => (continuous_mul_toy1GaussianWeight x sigma).aestronglyMeasurable)
    (integrable_mul_toy1GaussianWeight_of_ae_mem_Icc z sigma hae)
    ((continuous_id.mul (((continuous_id.sub continuous_const).div_const _).mul
      (continuous_toy1GaussianWeight z sigma))).aestronglyMeasurable)
    hF2'_b (integrable_const _) (Eventually.of_forall fun y x _ =>
      (hasDerivAt_toy1GaussianWeight_left x sigma y).const_mul y)).2
  have hB_pos := integral_toy1GaussianWeight_uniformMeasure_pos z sigma
  have hdiv := hD2.div hD1 hB_pos.ne'
  rw [show ((fun x => ∫ y, F2 x y ∂μ₀) / fun x => ∫ y, F1 x y ∂μ₀) =
      fun x => toy1BaseOptDenoiser x sigma from funext fun x => by
    rw [Pi.div_apply, toy1BaseOptDenoiser_def, toy1MeasureDenoiser_def]] at hdiv
  refine hdiv.congr_deriv ?_
  set A := ∫ y, y * toy1GaussianWeight z sigma y ∂μ₀
  set B := ∫ y, toy1GaussianWeight z sigma y ∂μ₀
  set I2 := ∫ y, y ^ 2 * toy1GaussianWeight z sigma y ∂μ₀; set d := toy1BaseOptDenoiser z sigma
  have hw_int := integrable_toy1GaussianWeight z sigma μ₀
  have hyw_int := integrable_mul_toy1GaussianWeight_of_ae_mem_Icc z sigma hae
  have hy2w_int : Integrable (fun y => y ^ 2 * toy1GaussianWeight z sigma y) μ₀ :=
    integrable_uniformMeasure (((continuous_pow 2).mul
      (continuous_toy1GaussianWeight z sigma)).integrableOn_Ioc)
  have hB'_eq : (∫ y, F1' z y ∂μ₀) = (A - z * B) / sigma ^ 2 := by
    rw [show (fun y => F1' z y) = fun y => (sigma ^ 2)⁻¹ * (y * toy1GaussianWeight z sigma y) -
        (z / sigma ^ 2) * toy1GaussianWeight z sigma y from funext fun _ => by dsimp [F1']; ring,
      integral_sub (hyw_int.const_mul _) (hw_int.const_mul _),
      integral_const_mul, integral_const_mul]
    change (sigma ^ 2)⁻¹ * A - (z / sigma ^ 2) * B = (A - z * B) / sigma ^ 2; ring
  have hA'_eq : (∫ y, F2' z y ∂μ₀) = (I2 - z * A) / sigma ^ 2 := by
    rw [show (fun y => F2' z y) = fun y => (sigma ^ 2)⁻¹ * (y ^ 2 * toy1GaussianWeight z sigma y) -
        (z / sigma ^ 2) * (y * toy1GaussianWeight z sigma y) from
      funext fun _ => by dsimp [F2']; ring,
      integral_sub (hy2w_int.const_mul _) (hyw_int.const_mul _),
      integral_const_mul, integral_const_mul]
    change (sigma ^ 2)⁻¹ * I2 - (z / sigma ^ 2) * A = (I2 - z * A) / sigma ^ 2; ring
  have hdA : A = d * B := by
    dsimp [d]; rw [toy1BaseOptDenoiser_def, toy1MeasureDenoiser_def, div_mul_cancel₀ _ hB_pos.ne']
  have hvar_eq : (∫ y, (y - d) ^ 2 * toy1GaussianWeight z sigma y ∂μ₀) = I2 - d ^ 2 * B := by
    have hint12 : Integrable (fun y => y ^ 2 * toy1GaussianWeight z sigma y -
        2 * d * (y * toy1GaussianWeight z sigma y)) μ₀ := hy2w_int.sub (hyw_int.const_mul _)
    rw [show (fun y => (y - d) ^ 2 * toy1GaussianWeight z sigma y) = fun y =>
        (y ^ 2 * toy1GaussianWeight z sigma y - 2 * d * (y * toy1GaussianWeight z sigma y)) +
          d ^ 2 * toy1GaussianWeight z sigma y from funext fun _ => by ring,
      integral_add hint12 (hw_int.const_mul _), integral_sub hy2w_int (hyw_int.const_mul _),
      integral_const_mul, integral_const_mul]
    change I2 - 2 * d * A + d ^ 2 * B = I2 - d ^ 2 * B; rw [hdA]; ring
  rw [toy1BaseOptDenoiserDeriv_def]
  change ((∫ y, F2' z y ∂μ₀) * B - A * ∫ y, F1' z y ∂μ₀) / B ^ 2 =
    (∫ y, (y - d) ^ 2 * toy1GaussianWeight z sigma y ∂μ₀) / (sigma ^ 2 * B)
  rw [hA'_eq, hB'_eq, hvar_eq, hdA]; have hBne := hB_pos.ne'; field_simp; ring

private theorem toy1GaussianWeight_neg (z sigma y : ℝ) :
    toy1GaussianWeight (-z) sigma (-y) = toy1GaussianWeight z sigma y := by
  rw [toy1GaussianWeight_def, toy1GaussianWeight_def]; congr 2; ring

private theorem integral_Icc_neg_one_one_comp_neg (f : ℝ → ℝ) :
    ∫ y in (-1 : ℝ)..1, f (-y) = ∫ y in (-1 : ℝ)..1, f y := by
  simp [intervalIntegral.integral_comp_neg]

/-- Odd symmetry: $D_{\mathrm{opt}}^0(-z; \sigma) = -D_{\mathrm{opt}}^0(z; \sigma)$. -/
theorem toy1BaseOptDenoiser_neg (z sigma : ℝ) :
    toy1BaseOptDenoiser (-z) sigma = -toy1BaseOptDenoiser z sigma := by
  simp only [toy1BaseOptDenoiser_def, toy1MeasureDenoiser_def,
    integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul]
  rw [← integral_Icc_neg_one_one_comp_neg (fun y => y * toy1GaussianWeight (-z) sigma y),
    ← integral_Icc_neg_one_one_comp_neg (fun y => toy1GaussianWeight (-z) sigma y)]
  simp_rw [toy1GaussianWeight_neg, neg_mul, intervalIntegral.integral_neg]; ring

/-- Even symmetry: $\partial_z D_{\mathrm{opt}}^0(-z; \sigma) =
\partial_z D_{\mathrm{opt}}^0(z; \sigma)$. -/
theorem toy1BaseOptDenoiserDeriv_neg (z sigma : ℝ) :
    toy1BaseOptDenoiserDeriv (-z) sigma = toy1BaseOptDenoiserDeriv z sigma := by
  simp only [toy1BaseOptDenoiserDeriv_def,
    integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul]
  rw [← integral_Icc_neg_one_one_comp_neg
      (fun y => (y - toy1BaseOptDenoiser (-z) sigma) ^ 2 * toy1GaussianWeight (-z) sigma y),
    ← integral_Icc_neg_one_one_comp_neg (fun y => toy1GaussianWeight (-z) sigma y)]
  simp_rw [toy1BaseOptDenoiser_neg, toy1GaussianWeight_neg, show ∀ y : ℝ,
    (-y - -toy1BaseOptDenoiser z sigma) ^ 2 = (y - toy1BaseOptDenoiser z sigma) ^ 2 from
    fun _ => by ring]

private theorem integral_sq_sub_toy1BaseOptDenoiser_le (z sigma c : ℝ) :
    ∫ y, (y - toy1BaseOptDenoiser z sigma) ^ 2 * toy1GaussianWeight z sigma y
        ∂uniformMeasure (-1) 1 ≤
      ∫ y, (y - c) ^ 2 * toy1GaussianWeight z sigma y ∂uniformMeasure (-1) 1 := by
  set μ₀ := uniformMeasure (-1) 1; set d := toy1BaseOptDenoiser z sigma
  have hden := integral_toy1GaussianWeight_uniformMeasure_pos z sigma
  have hw := integrable_toy1GaussianWeight z sigma μ₀
  have hae : ∀ᵐ y ∂μ₀, y ∈ Set.Icc (-1 : ℝ) 1 :=
    ae_mem_Ioc_uniformMeasure.mono fun _ hy => Set.Ioc_subset_Icc_self hy
  have hyd : Integrable (fun y => (y - d) * toy1GaussianWeight z sigma y) μ₀ :=
    integrable_uniformMeasure (((continuous_id.sub continuous_const).mul
      (continuous_toy1GaussianWeight z sigma)).integrableOn_Ioc)
  have hsqd : Integrable (fun y => (y - d) ^ 2 * toy1GaussianWeight z sigma y) μ₀ :=
    integrable_uniformMeasure ((((continuous_id.sub continuous_const).pow 2).mul
      (continuous_toy1GaussianWeight z sigma)).integrableOn_Ioc)
  have hzero : ∫ y, (y - d) * toy1GaussianWeight z sigma y ∂μ₀ = 0 := by
    rw [show (fun y => (y - d) * toy1GaussianWeight z sigma y) = fun y =>
        y * toy1GaussianWeight z sigma y - d * toy1GaussianWeight z sigma y from
      funext fun _ => by ring,
      integral_sub (integrable_mul_toy1GaussianWeight_of_ae_mem_Icc z sigma hae) (hw.const_mul d),
      integral_const_mul]
    dsimp [d]; rw [toy1BaseOptDenoiser_def, toy1MeasureDenoiser_def,
      div_mul_cancel₀ _ hden.ne', sub_self]
  have hint12 : Integrable (fun y => (y - d) ^ 2 * toy1GaussianWeight z sigma y +
      2 * (d - c) * ((y - d) * toy1GaussianWeight z sigma y)) μ₀ := hsqd.add (hyd.const_mul _)
  rw [show (fun y => (y - c) ^ 2 * toy1GaussianWeight z sigma y) = fun y =>
      ((y - d) ^ 2 * toy1GaussianWeight z sigma y + 2 * (d - c) * ((y - d) *
        toy1GaussianWeight z sigma y)) + (d - c) ^ 2 * toy1GaussianWeight z sigma y from
    funext fun _ => by ring, integral_add hint12 (hw.const_mul _),
    integral_add hsqd (hyd.const_mul _), integral_const_mul, integral_const_mul,
    hzero, mul_zero, add_zero]
  linarith [mul_nonneg (sq_nonneg (d - c)) hden.le]

private theorem intervalIntegral_sq_div_sub_one_mul_gaussianWeight (z sigma a b : ℝ) :
    ∫ y in a..b, ((y - z) ^ 2 / sigma ^ 2 - 1) * toy1GaussianWeight z sigma y =
      -(b - z) * toy1GaussianWeight z sigma b - (-(a - z) * toy1GaussianWeight z sigma a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => -(t - z) * toy1GaussianWeight z sigma t) (fun y _ => ?_)
    ((((((continuous_id.sub continuous_const).pow 2).div_const _).sub continuous_const).mul
      (continuous_toy1GaussianWeight z sigma)).intervalIntegrable a b)
  have h1 : HasDerivAt (fun t => -(t - z)) (-1) y := ((hasDerivAt_id y).sub_const z).neg
  exact (h1.mul (hasDerivAt_toy1GaussianWeight_right z sigma y)).congr_deriv (by ring)

private theorem mul_le_integral_of_nonneg_of_Icc {v : ℝ → ℝ} (hv_cont : Continuous v)
    (hv_nn : ∀ s, 0 ≤ v s) {c L : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2)
    (hL : ∀ s ∈ Set.Icc 0 c, L ≤ v s) : c * L ≤ ∫ s in (0 : ℝ)..2, v s := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hv_cont.intervalIntegrable 0 c) (hv_cont.intervalIntegrable c 2)]
  have hhead : c * L ≤ ∫ s in (0 : ℝ)..c, v s := by
    rw [show c * L = ∫ _s in (0 : ℝ)..c, L by simp]
    exact intervalIntegral.integral_mono_on hc0 intervalIntegrable_const
      (hv_cont.intervalIntegrable 0 c) hL
  linarith [intervalIntegral.integral_nonneg (μ := volume) hc2 fun s _ => hv_nn s]

private theorem exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 2)).le
  rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at h2; linarith

private theorem exp_neg_three_halves_ge : (1 / 5 : ℝ) ≤ Real.exp (-3 / 2) := by
  have h1 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
  rw [Real.exp_neg] at h1; have hpos := Real.exp_pos (1 / 8 : ℝ)
  have h2 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
    have := mul_le_mul_of_nonneg_left h1 hpos.le; rw [mul_inv_cancel₀ hpos.ne'] at this; linarith
  have h32 : Real.exp (3 / 2 : ℝ) ≤ 5 := by
    rw [show Real.exp (3 / 2 : ℝ) = Real.exp (1 / 8 : ℝ) ^ 12 by
      rw [← Real.exp_nat_mul]; congr 1; norm_num]
    exact (pow_le_pow_left₀ hpos.le h2 12).trans (by norm_num)
  rw [show (-3 : ℝ) / 2 = -(3 / 2) by ring, Real.exp_neg]
  exact (inv_anti₀ (Real.exp_pos _) h32).trans_eq' (by norm_num)

private theorem integral_uniform_neg_one_one_shift (f : ℝ → ℝ) :
    ∫ y, f (y + 1) ∂uniformMeasure (-1) 1 = (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..2, f s := by
  rw [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1),
    show (1 : ℝ) - (-1) = 2 by ring, one_div, smul_eq_mul]
  congr 1; have h := intervalIntegral.integral_comp_add_right (a := (-1 : ℝ)) (b := 1) f 1
  rwa [show (-1 : ℝ) + 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] at h

private theorem intervalIntegral_sq_mul_exp_neg_le {k : ℝ} (hk : 0 < k) :
    ∫ s in (0 : ℝ)..2, s ^ 2 * Real.exp (-k * s) ≤ 2 / k ^ 3 := by
  have hde : ∀ s ∈ Set.uIcc (0 : ℝ) 2,
      HasDerivAt (fun t => -(t ^ 2 / k + 2 * t / k ^ 2 + 2 / k ^ 3) * Real.exp (-k * t))
        (s ^ 2 * Real.exp (-k * s)) s := fun s _ => by
    have hp : HasDerivAt (fun t => -(t ^ 2 / k + 2 * t / k ^ 2 + 2 / k ^ 3))
        (-(2 * s / k + 2 / k ^ 2)) s :=
      ((((hasDerivAt_id s).pow 2 |>.div_const k).add
        (((hasDerivAt_id s).const_mul 2).div_const (k ^ 2))).add_const
          (2 / k ^ 3)).neg.congr_deriv (by simp)
    have he : HasDerivAt (fun t => Real.exp (-k * t)) (-k * Real.exp (-k * s)) s :=
      ((Real.hasDerivAt_exp (-k * s)).comp s
        ((hasDerivAt_id s).const_mul (-k))).congr_deriv (by simp; ring)
    exact (hp.mul he).congr_deriv (by have hk0 := hk.ne'; field_simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hde (((continuous_pow 2).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 2)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero,
    add_zero, zero_add, Real.exp_zero, mul_one, sub_neg_eq_add]
  linarith [show 0 ≤ (2 ^ 2 / k + 2 * 2 / k ^ 2 + 2 / k ^ 3) * Real.exp (-k * 2) by positivity]

private theorem toy1BaseOptDenoiserDeriv_le_twelve_of_neg_one
    {z sigma : ℝ} (hz : z < -1) (hsig : sigma ≠ 0) (hsig2 : |sigma| < 2) :
    toy1BaseOptDenoiserDeriv z sigma ≤ 12 := by
  set a := -1 - z; have ha_pos : 0 < a := by linarith
  have hsig_pos : 0 < sigma ^ 2 := sq_pos_of_ne_zero hsig
  have hden_pos_μ := integral_toy1GaussianWeight_uniformMeasure_pos z sigma
  have hderiv_le : toy1BaseOptDenoiserDeriv z sigma ≤
      (∫ y, (y + 1) ^ 2 * toy1GaussianWeight z sigma y ∂uniformMeasure (-1) 1) /
        (sigma ^ 2 * ∫ y, toy1GaussianWeight z sigma y ∂uniformMeasure (-1) 1) := by
    rw [toy1BaseOptDenoiserDeriv_def]
    exact div_le_div_of_nonneg_right (by simpa [sub_neg_eq_add] using
      integral_sq_sub_toy1BaseOptDenoiser_le z sigma (-1)) (mul_nonneg hsig_pos.le hden_pos_μ.le)
  set v : ℝ → ℝ := fun s => Real.exp (-(2 * a * s + s ^ 2) / (2 * sigma ^ 2))
  set cExp := Real.exp (-(a ^ 2) / (2 * sigma ^ 2)); have hcExp_pos : 0 < cExp := Real.exp_pos _
  have hv_cont : Continuous v := by dsimp [v]; fun_prop
  have hw_eq : ∀ s : ℝ, toy1GaussianWeight z sigma (s - 1) = cExp * v s := fun s => by
    dsimp [cExp, v]; rw [toy1GaussianWeight_def, ← Real.exp_add]; congr 1
    rw [show z = -1 - a by linarith]; field_simp; ring
  have hshift_num : (∫ y, (y + 1) ^ 2 * toy1GaussianWeight z sigma y ∂uniformMeasure (-1) 1) =
      (1 / 2 : ℝ) * (cExp * ∫ s in (0 : ℝ)..2, s ^ 2 * v s) := by
    have h := integral_uniform_neg_one_one_shift
      (fun s => s ^ 2 * toy1GaussianWeight z sigma (s - 1))
    simp only [add_sub_cancel_right] at h; rw [h]; congr 1
    simp_rw [hw_eq, show ∀ s : ℝ, s ^ 2 * (cExp * v s) = cExp * (s ^ 2 * v s) from
      fun _ => by ring, intervalIntegral.integral_const_mul]
  have hshift_den : (∫ y, toy1GaussianWeight z sigma y ∂uniformMeasure (-1) 1) =
      (1 / 2 : ℝ) * (cExp * ∫ s in (0 : ℝ)..2, v s) := by
    have h := integral_uniform_neg_one_one_shift (fun s => toy1GaussianWeight z sigma (s - 1))
    simp only [add_sub_cancel_right] at h; rw [h]; congr 1
    simp_rw [hw_eq, intervalIntegral.integral_const_mul]
  have hden_v_pos : 0 < ∫ s in (0 : ℝ)..2, v s := by
    by_contra hle; push Not at hle
    have := mul_nonpos_of_nonneg_of_nonpos hcExp_pos.le hle; linarith [hshift_den, hden_pos_μ]
  have hratio_le : toy1BaseOptDenoiserDeriv z sigma ≤
      (∫ s in (0 : ℝ)..2, (s ^ 2 / sigma ^ 2) * v s) / (∫ s in (0 : ℝ)..2, v s) := by
    refine hderiv_le.trans_eq ?_
    rw [hshift_num, hshift_den, show (1 / 2 : ℝ) * (cExp * ∫ s in (0 : ℝ)..2, s ^ 2 * v s) /
        (sigma ^ 2 * ((1 / 2 : ℝ) * (cExp * ∫ s in (0 : ℝ)..2, v s))) =
        ((∫ s in (0 : ℝ)..2, s ^ 2 * v s) / sigma ^ 2) / (∫ s in (0 : ℝ)..2, v s) by
      have hc := hcExp_pos.ne'; field_simp]
    congr 1; rw [← intervalIntegral.integral_div]; congr 1; funext s; ring
  refine hratio_le.trans ((div_le_iff₀ hden_v_pos).mpr ?_)
  have hi_sv : IntervalIntegrable (fun s => (s ^ 2 / sigma ^ 2) * v s) volume 0 2 :=
    (((continuous_pow 2).div_const _).mul hv_cont).intervalIntegrable 0 2
  rcases le_or_gt a |sigma| with ha_le | ha_gt
  · have hi_sw0 : IntervalIntegrable
        (fun s => (s ^ 2 / sigma ^ 2) * toy1GaussianWeight 0 sigma s) volume 0 2 :=
      (((continuous_pow 2).div_const _).mul
        (continuous_toy1GaussianWeight 0 sigma)).intervalIntegrable 0 2
    have hi_w0 : IntervalIntegrable (fun s => toy1GaussianWeight 0 sigma s) volume 0 2 :=
      (continuous_toy1GaussianWeight 0 sigma).intervalIntegrable 0 2
    have h1_le := intervalIntegral.integral_mono_on (by norm_num) hi_sv hi_sw0 fun s hs =>
      mul_le_mul_of_nonneg_left (by
        dsimp [v]; rw [toy1GaussianWeight_def, sub_zero]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (by nlinarith [hs.1, ha_pos]) (by positivity))) (by positivity)
    have h2_le : ∫ s in (0 : ℝ)..2, (s ^ 2 / sigma ^ 2) * toy1GaussianWeight 0 sigma s ≤
        ∫ s in (0 : ℝ)..2, toy1GaussianWeight 0 sigma s := by
      have hftc := intervalIntegral_sq_div_sub_one_mul_gaussianWeight 0 sigma 0 2
      simp only [sub_zero, neg_zero, zero_mul, sub_self, neg_mul] at hftc
      rw [show (fun s => (s ^ 2 / sigma ^ 2 - 1) * toy1GaussianWeight 0 sigma s) = fun s =>
          (s ^ 2 / sigma ^ 2) * toy1GaussianWeight 0 sigma s - toy1GaussianWeight 0 sigma s from
        funext fun _ => by ring, intervalIntegral.integral_sub hi_sw0 hi_w0] at hftc
      linarith [(toy1GaussianWeight_pos 0 sigma 2).le]
    have h3_le : ∫ s in (0 : ℝ)..2, toy1GaussianWeight 0 sigma s ≤
        Real.exp (1 / 2) * ∫ s in (0 : ℝ)..2, Real.exp (-s / |sigma|) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num) hi_w0
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_id.neg.div_const _))).intervalIntegrable 0 2) fun s _ => ?_
      rw [toy1GaussianWeight_def, sub_zero, ← Real.exp_add, Real.exp_le_exp, ← sq_abs sigma,
        div_le_iff₀ (by positivity)]
      have heq : (1 / 2 + -s / |sigma|) * (2 * |sigma| ^ 2) = |sigma| ^ 2 - 2 * |sigma| * s := by
        field_simp; ring
      nlinarith [sq_nonneg (s - |sigma|)]
    have h4_le : ∫ s in (0 : ℝ)..2, Real.exp (-s / |sigma|) ≤ |sigma| := by
      have hde : ∀ s ∈ Set.uIcc (0 : ℝ) 2,
          HasDerivAt (fun t => -|sigma| * Real.exp (-t / |sigma|)) (Real.exp (-s / |sigma|)) s :=
        fun s _ => (((Real.hasDerivAt_exp (-s / |sigma|)).comp s
          ((hasDerivAt_id s).neg.div_const |sigma|)).const_mul (-|sigma|)).congr_deriv
            (by field_simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hde
        ((Real.continuous_exp.comp (continuous_id.neg.div_const _)).intervalIntegrable 0 2)]
      simp only [neg_zero, zero_div, Real.exp_zero, mul_one, sub_neg_eq_add]
      nlinarith [Real.exp_pos (-2 / |sigma|)]
    have hnum_le := (h1_le.trans (h2_le.trans h3_le)).trans (mul_le_mul exp_half_le_two h4_le
      (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => (Real.exp_pos _).le) zero_le_two)
    have hden_ge : |sigma| / 6 ≤ ∫ s in (0 : ℝ)..2, v s := by
      have hm := mul_le_integral_of_nonneg_of_Icc hv_cont (fun _ => (Real.exp_pos _).le)
        (c := |sigma| / 2) (L := Real.exp (-5 / 8)) (by positivity) (by linarith)
        fun s ⟨hs0, hsc⟩ => Real.exp_le_exp.mpr (by
          have h1 : 2 * a * s ≤ 2 * |sigma| * (|sigma| / 2) := by nlinarith
          have h2 : s ^ 2 ≤ (|sigma| / 2) ^ 2 := by nlinarith
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_abs sigma])
      have hexp : (1 / 3 : ℝ) ≤ Real.exp (-5 / 8) := by
        have h := Real.add_one_le_exp (-5 / 8 : ℝ)
        rw [show (-5 : ℝ) / 8 = -(5 / 8) by ring, Real.exp_neg] at *; linarith
      nlinarith
    nlinarith
  · set k := a / sigma ^ 2; have hk_pos : 0 < k := div_pos ha_pos hsig_pos
    have h1_le : ∫ s in (0 : ℝ)..2, (s ^ 2 / sigma ^ 2) * v s ≤
        (sigma ^ 2)⁻¹ * ∫ s in (0 : ℝ)..2, s ^ 2 * Real.exp (-k * s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num) hi_sv
        ((continuous_const.mul ((continuous_pow 2).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 2)
        fun s _ => ?_
      have hle : v s ≤ Real.exp (-k * s) := Real.exp_le_exp.mpr (by
        dsimp [v, k]; rw [show -(2 * a * s + s ^ 2) / (2 * sigma ^ 2) =
          -(a / sigma ^ 2) * s - s ^ 2 / (2 * sigma ^ 2) by field_simp; ring]
        linarith [div_nonneg (sq_nonneg s) (by positivity : 0 ≤ 2 * sigma ^ 2)])
      rw [show (sigma ^ 2)⁻¹ * (s ^ 2 * Real.exp (-k * s)) =
          (s ^ 2 / sigma ^ 2) * Real.exp (-k * s) by field_simp]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    have hnum_le : ∫ s in (0 : ℝ)..2, (s ^ 2 / sigma ^ 2) * v s ≤ 2 * sigma ^ 4 / a ^ 3 :=
      (h1_le.trans (mul_le_mul_of_nonneg_left (intervalIntegral_sq_mul_exp_neg_le hk_pos)
        (by positivity))).trans_eq (by dsimp [k]; field_simp)
    have ha2 : sigma ^ 2 ≤ a ^ 2 := by nlinarith [sq_abs sigma, abs_nonneg sigma]
    have hden_ge : (sigma ^ 2 / a) / 5 ≤ ∫ s in (0 : ℝ)..2, v s := by
      have h2 : sigma ^ 2 / a ≤ |sigma| :=
        (div_le_iff₀ ha_pos).mpr (by nlinarith [sq_abs sigma, abs_nonneg sigma])
      have hm := mul_le_integral_of_nonneg_of_Icc hv_cont (fun _ => (Real.exp_pos _).le)
        (c := sigma ^ 2 / a) (L := Real.exp (-3 / 2)) (by positivity) (by linarith)
        fun s ⟨hs0, hsc⟩ => Real.exp_le_exp.mpr (by
          have h1 : 2 * a * s ≤ 2 * sigma ^ 2 :=
            (mul_le_mul_of_nonneg_left hsc (by positivity : 0 ≤ 2 * a)).trans_eq (by field_simp)
          have h2' : s ^ 2 ≤ (sigma ^ 2 / a) ^ 2 := by nlinarith
          have h3 : (sigma ^ 2 / a) ^ 2 ≤ sigma ^ 2 := by
            nlinarith [sq_abs sigma, show 0 ≤ sigma ^ 2 / a by positivity]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
      have hexp := exp_neg_three_halves_ge; have hcs : 0 ≤ sigma ^ 2 / a := by positivity
      nlinarith [hm, hexp, hcs]
    have hratio10 : 2 * sigma ^ 4 / a ^ 3 ≤ 12 * ((sigma ^ 2 / a) / 5) := by
      have hpow : sigma ^ 4 ≤ sigma ^ 2 * a ^ 2 :=
        (show sigma ^ 4 = sigma ^ 2 * sigma ^ 2 by ring) ▸ mul_le_mul_of_nonneg_left ha2 hsig_pos.le
      rw [div_le_iff₀ (pow_pos ha_pos 3),
        show 12 * ((sigma ^ 2 / a) / 5) * a ^ 3 = (12 / 5) * (sigma ^ 2 * a ^ 2) by field_simp]
      linarith [show 0 ≤ sigma ^ 2 * a ^ 2 by positivity]
    nlinarith

/-- Uniform derivative bound across all $z \in \mathbb{R}$ and $\sigma \ne 0$:
$0 \le \partial_z D_{\mathrm{opt}}^0(z; \sigma) \le 125$. -/
theorem toy1BaseOptDenoiserDeriv_mem_Icc (z : ℝ) {sigma : ℝ} (hsig : sigma ≠ 0) :
    0 ≤ toy1BaseOptDenoiserDeriv z sigma ∧ toy1BaseOptDenoiserDeriv z sigma ≤ 125 := by
  have hnn : 0 ≤ toy1BaseOptDenoiserDeriv z sigma := by
    have := (lem_tm1_deriv_le (fun _ => 0) z 0 hsig).1
    rwa [toy1LimitOptDenoiserDeriv_eq_base, sub_zero] at this
  refine ⟨hnn, le_trans ?_ (by norm_num : (12 : ℝ) ≤ 125)⟩
  rcases le_or_gt |z| 1 with hz1 | hz1
  · have hden_pos := integral_toy1GaussianWeight_uniformMeasure_pos z sigma
    have hsig_pos : 0 < sigma ^ 2 := sq_pos_of_ne_zero hsig; have hzb := abs_le.mp hz1
    have hftc_le : ∫ y in (-1 : ℝ)..1,
        ((y - z) ^ 2 / sigma ^ 2 - 1) * toy1GaussianWeight z sigma y ≤ 0 := by
      rw [intervalIntegral_sq_div_sub_one_mul_gaussianWeight z sigma (-1) 1]
      linarith [mul_nonneg (by linarith [hzb.2] : 0 ≤ 1 - z) (toy1GaussianWeight_pos z sigma 1).le,
        mul_nonneg (by linarith [hzb.1] : 0 ≤ 1 + z) (toy1GaussianWeight_pos z sigma (-1)).le]
    have hi1 : IntervalIntegrable
        (fun y => (y - z) ^ 2 / sigma ^ 2 * toy1GaussianWeight z sigma y) volume (-1) 1 :=
      ((((continuous_id.sub continuous_const).pow 2).div_const _).mul
        (continuous_toy1GaussianWeight z sigma)).intervalIntegrable (-1) 1
    have hi2 : IntervalIntegrable (fun y => toy1GaussianWeight z sigma y) volume (-1) 1 :=
      (continuous_toy1GaussianWeight z sigma).intervalIntegrable (-1) 1
    rw [show (fun y => ((y - z) ^ 2 / sigma ^ 2 - 1) * toy1GaussianWeight z sigma y) = fun y =>
        (y - z) ^ 2 / sigma ^ 2 * toy1GaussianWeight z sigma y - toy1GaussianWeight z sigma y
      from funext fun _ => by ring, intervalIntegral.integral_sub hi1 hi2] at hftc_le
    have h_int : ∫ y, (y - z) ^ 2 * toy1GaussianWeight z sigma y ∂uniformMeasure (-1) 1 ≤
        sigma ^ 2 * ∫ y, toy1GaussianWeight z sigma y ∂uniformMeasure (-1) 1 := by
      simp only [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1),
        show (1 : ℝ) - (-1) = 2 by ring, smul_eq_mul]
      have hle_mul : ∫ y in (-1 : ℝ)..1, (y - z) ^ 2 * toy1GaussianWeight z sigma y ≤
          sigma ^ 2 * ∫ y in (-1 : ℝ)..1, toy1GaussianWeight z sigma y := by
        rw [← div_le_iff₀' hsig_pos, ← intervalIntegral.integral_div,
          show (fun y => (y - z) ^ 2 * toy1GaussianWeight z sigma y / sigma ^ 2) = fun y =>
            (y - z) ^ 2 / sigma ^ 2 * toy1GaussianWeight z sigma y from funext fun _ => by ring]
        linarith
      nlinarith
    have h1 : toy1BaseOptDenoiserDeriv z sigma ≤ 1 := by
      rw [toy1BaseOptDenoiserDeriv_def, div_le_one (mul_pos hsig_pos hden_pos)]
      exact (integral_sq_sub_toy1BaseOptDenoiser_le z sigma z).trans h_int
    linarith
  · rcases le_or_gt 2 |sigma| with hsig2 | hsig2
    · have h1 := (lem_tm1_deriv_mem_Icc (fun _ => 0) z 0 hsig2).2
      rw [toy1LimitOptDenoiserDeriv_eq_base, sub_zero] at h1; linarith
    · have hz0 : z ≠ 0 := fun h => by rw [h, abs_zero] at hz1; linarith
      rcases lt_or_gt_of_ne hz0 with hzlt | hzgt
      · exact toy1BaseOptDenoiserDeriv_le_twelve_of_neg_one
          (by rw [abs_of_neg hzlt] at hz1; linarith) hsig hsig2
      · rw [← toy1BaseOptDenoiserDeriv_neg]
        exact toy1BaseOptDenoiserDeriv_le_twelve_of_neg_one
          (by rw [abs_of_pos hzgt] at hz1; linarith) hsig hsig2

/-- Uniform spatial derivative bound (`lem:tm1`):
$0 \le \partial_w D_{\mathrm{opt}}(w; \bar{u}, \sigma) \le 125$ for every $\sigma \ne 0$. -/
theorem lem_tm1_deriv_uniform (m : ℝ → ℝ) (w uBar : ℝ) {sigma : ℝ} (hsig : sigma ≠ 0) :
    toy1LimitOptDenoiserDeriv m w uBar sigma ∈ Set.Icc (0 : ℝ) 125 := by
  rw [toy1LimitOptDenoiserDeriv_eq_base]; exact toy1BaseOptDenoiserDeriv_mem_Icc (w - m uBar) hsig

private theorem abs_toy1BaseOptDenoiser_sub_le_of_deriv {sigma C : ℝ} (hsig : sigma ≠ 0)
    (hC : ∀ z, 0 ≤ toy1BaseOptDenoiserDeriv z sigma ∧ toy1BaseOptDenoiserDeriv z sigma ≤ C)
    (z₁ z₂ : ℝ) :
    |toy1BaseOptDenoiser z₁ sigma - toy1BaseOptDenoiser z₂ sigma| ≤ C * |z₁ - z₂| := by
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => toy1BaseOptDenoiser z sigma) (f' := fun z => toy1BaseOptDenoiserDeriv z sigma)
    (C := C) (fun z _ => (hasDerivAt_toy1BaseOptDenoiser z hsig).hasDerivWithinAt)
    (fun z _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hC z).1]; exact (hC z).2)
    (Set.mem_univ z₂) (Set.mem_univ z₁)

/-- Global Lipschitz bound for $D_{\mathrm{opt}}^0(\cdot; \sigma)$:
$|D_{\mathrm{opt}}^0(z_1; \sigma) - D_{\mathrm{opt}}^0(z_2; \sigma)| \le
(12 / \sigma^2) |z_1 - z_2|$. -/
theorem abs_toy1BaseOptDenoiser_sub_le {sigma : ℝ} (hsig : sigma ≠ 0) (z₁ z₂ : ℝ) :
    |toy1BaseOptDenoiser z₁ sigma - toy1BaseOptDenoiser z₂ sigma| ≤
      (12 / sigma ^ 2) * |z₁ - z₂| := by
  have hsig_pos : 0 < sigma ^ 2 := sq_pos_of_ne_zero hsig
  refine (abs_toy1BaseOptDenoiser_sub_le_of_deriv hsig (fun z => by
    have hb := lem_tm1_deriv_le (fun _ => 0) z 0 hsig
    rw [toy1LimitOptDenoiserDeriv_eq_base, sub_zero, Set.mem_Icc] at hb; exact hb) z₁ z₂).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hsig_pos.le)
      (abs_nonneg _))

/-- Uniform Lipschitz bound for $D_{\mathrm{opt}}^0(\cdot; \sigma)$ across all $\sigma \ne 0$:
$|D_{\mathrm{opt}}^0(z_1; \sigma) - D_{\mathrm{opt}}^0(z_2; \sigma)| \le 125 |z_1 - z_2|$. -/
theorem abs_toy1BaseOptDenoiser_sub_le_uniform {sigma : ℝ} (hsig : sigma ≠ 0) (z₁ z₂ : ℝ) :
    |toy1BaseOptDenoiser z₁ sigma - toy1BaseOptDenoiser z₂ sigma| ≤ 125 * |z₁ - z₂| :=
  abs_toy1BaseOptDenoiser_sub_le_of_deriv hsig
    (fun z => toy1BaseOptDenoiserDeriv_mem_Icc z hsig) z₁ z₂

private theorem lem_tm1_lipschitz_of_base {m : ℝ → ℝ} {Km : ℝ≥0} (hm : LipschitzWith Km m)
    {sigma A : ℝ} (hA : 0 ≤ A)
    (hbase : ∀ z₁ z₂, |toy1BaseOptDenoiser z₁ sigma - toy1BaseOptDenoiser z₂ sigma| ≤
      A * |z₁ - z₂|) (w₁ w₂ uBar₁ uBar₂ : ℝ) :
    |toy1LimitOptDenoiser m w₁ uBar₁ sigma - toy1LimitOptDenoiser m w₂ uBar₂ sigma| ≤
      A * |w₁ - w₂| + (1 + A) * (Km : ℝ) * |uBar₁ - uBar₂| := by
  rw [toy1LimitOptDenoiser_eq_add_base, toy1LimitOptDenoiser_eq_add_base,
    show (m uBar₁ + toy1BaseOptDenoiser (w₁ - m uBar₁) sigma) -
        (m uBar₂ + toy1BaseOptDenoiser (w₂ - m uBar₂) sigma) = (m uBar₁ - m uBar₂) +
          (toy1BaseOptDenoiser (w₁ - m uBar₁) sigma - toy1BaseOptDenoiser (w₂ - m uBar₂) sigma)
      by ring]
  have h1 : |m uBar₁ - m uBar₂| ≤ (Km : ℝ) * |uBar₁ - uBar₂| := by
    simpa [Real.dist_eq] using hm.dist_le_mul uBar₁ uBar₂
  have h2 := hbase (w₁ - m uBar₁) (w₂ - m uBar₂)
  have h3 : |(w₁ - m uBar₁) - (w₂ - m uBar₂)| ≤ |w₁ - w₂| + |m uBar₁ - m uBar₂| := by
    simpa [sub_sub_sub_comm] using abs_sub (w₁ - w₂) (m uBar₁ - m uBar₂)
  have h4 := abs_add_le (m uBar₁ - m uBar₂)
    (toy1BaseOptDenoiser (w₁ - m uBar₁) sigma - toy1BaseOptDenoiser (w₂ - m uBar₂) sigma)
  nlinarith

/-- Joint Lipschitz estimate for $D_{\mathrm{opt}}(w; \bar{u}, \sigma)$ when $m$ is
$K_m$-Lipschitz and $\sigma \ne 0$. -/
theorem lem_tm1_lipschitz {m : ℝ → ℝ} {Km : ℝ≥0} (hm : LipschitzWith Km m)
    {sigma : ℝ} (hsig : sigma ≠ 0) (w₁ w₂ uBar₁ uBar₂ : ℝ) :
    |toy1LimitOptDenoiser m w₁ uBar₁ sigma - toy1LimitOptDenoiser m w₂ uBar₂ sigma| ≤
      (12 / sigma ^ 2) * |w₁ - w₂| + (1 + 12 / sigma ^ 2) * (Km : ℝ) * |uBar₁ - uBar₂| :=
  lem_tm1_lipschitz_of_base hm (by positivity)
    (abs_toy1BaseOptDenoiser_sub_le hsig) w₁ w₂ uBar₁ uBar₂

/-- Uniform joint Lipschitz bound for $D_{\mathrm{opt}}(w; \bar{u}, \sigma)$ across all
$\sigma \ne 0$ (`lem:tm1`):
$|D_{\mathrm{opt}}(w_1; \bar{u}_1, \sigma) - D_{\mathrm{opt}}(w_2; \bar{u}_2, \sigma)| \le
125 |w_1 - w_2| + 126 K_m |\bar{u}_1 - \bar{u}_2|$. -/
theorem lem_tm1_lipschitz_uniform {m : ℝ → ℝ} {Km : ℝ≥0} (hm : LipschitzWith Km m)
    {sigma : ℝ} (hsig : sigma ≠ 0) (w₁ w₂ uBar₁ uBar₂ : ℝ) :
    |toy1LimitOptDenoiser m w₁ uBar₁ sigma - toy1LimitOptDenoiser m w₂ uBar₂ sigma| ≤
      125 * |w₁ - w₂| + 126 * (Km : ℝ) * |uBar₁ - uBar₂| := by
  simpa only [show (1 : ℝ) + 125 = 126 by norm_num] using
    lem_tm1_lipschitz_of_base hm (by norm_num)
      (abs_toy1BaseOptDenoiser_sub_le_uniform hsig) w₁ w₂ uBar₁ uBar₂

private theorem sq_sub_sq_toy1ClampG_ge (z : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    (y - toy1ClampG z) ^ 2 ≤ (y - z) ^ 2 - (toy1ClampG z - z) ^ 2 := by
  have hid : (y - z) ^ 2 - (toy1ClampG z - z) ^ 2 - (y - toy1ClampG z) ^ 2 =
      2 * (y - toy1ClampG z) * (toy1ClampG z - z) := by ring
  rcases le_or_gt z (-1) with hz1 | hz1
  · rw [toy1ClampG_of_le_neg_one hz1] at hid ⊢; nlinarith [hy.1]
  · rcases le_or_gt z 1 with hz2 | hz2
    · rw [toy1ClampG_of_mem_Icc ⟨hz1.le, hz2⟩] at hid ⊢; nlinarith
    · rw [toy1ClampG_of_one_le hz2.le] at hid ⊢; nlinarith [hy.2]

private theorem sq_sub_sq_toy1ClampG_le (z y : ℝ) :
    (y - z) ^ 2 - (toy1ClampG z - z) ^ 2 ≤
      (y - toy1ClampG z) ^ 2 + 2 * |y - toy1ClampG z| * |toy1ClampG z - z| := by
  have hid : (y - z) ^ 2 - (toy1ClampG z - z) ^ 2 =
      (y - toy1ClampG z) ^ 2 + 2 * ((y - toy1ClampG z) * (toy1ClampG z - z)) := by ring
  have hle : (y - toy1ClampG z) * (toy1ClampG z - z) ≤
      |y - toy1ClampG z| * |toy1ClampG z - z| := by rw [← abs_mul]; exact le_abs_self _
  linarith

/-- As $\sigma \to 0$ ($\sigma \ne 0$), $D_{\mathrm{opt}}^0(z; \sigma) \to g(z)$ for every
$z \in \mathbb{R}$. -/
theorem tendsto_toy1BaseOptDenoiser_zero_noise (z : ℝ) :
    Tendsto (fun sigma : ℝ => toy1BaseOptDenoiser z sigma) (𝓝[≠] 0) (𝓝 (toy1ClampG z)) := by
  have := isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  set μ₀ := uniformMeasure (-1) 1; set zStar := toy1ClampG z
  have hzStar := toy1ClampG_mem_Icc z
  have hae : ∀ᵐ y ∂μ₀, y ∈ Set.Icc (-1 : ℝ) 1 :=
    ae_mem_Ioc_uniformMeasure.mono fun _ hy => Set.Ioc_subset_Icc_self hy
  rw [Metric.tendsto_nhds]; intro eps heps
  set r := min 1 (eps / 2); have hr_pos : 0 < r := lt_min zero_lt_one (half_pos heps)
  set δ := min 1 (r ^ 2 / (2 * (1 + 2 * |zStar - z|)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_quad : δ ^ 2 + 2 * δ * |zStar - z| ≤ r ^ 2 / 2 := by
    have h1 : δ * (1 + 2 * |zStar - z|) ≤ r ^ 2 / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
    nlinarith [hδ_le_one]
  set a := if zStar ≤ 0 then zStar else zStar - δ; set b := if zStar ≤ 0 then zStar + δ else zStar
  have hab_len : b - a = δ := by dsimp [a, b]; split_ifs <;> ring
  have ha_ge : -1 ≤ a := by dsimp [a]; split_ifs <;> linarith [hzStar.1, hzStar.2, hδ_le_one]
  have hb_le : b ≤ 1 := by dsimp [b]; split_ifs <;> linarith [hzStar.1, hzStar.2, hδ_le_one]
  have hab_dist : ∀ y ∈ Set.Icc a b, |y - zStar| ≤ δ := fun y ⟨h1, h2⟩ => by
    dsimp [a, b] at h1 h2; split_ifs at h1 h2 <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hμ_Icc : δ / 2 ≤ μ₀.real (Set.Icc a b) := by
    rw [Measure.real_def]
    have hsub : Set.Ioc a b ⊆ Set.Icc a b ∩ Set.Ioc (-1 : ℝ) 1 := fun _ hy =>
      ⟨Set.Ioc_subset_Icc_self hy, ⟨lt_of_le_of_lt ha_ge hy.1, hy.2.trans hb_le⟩⟩
    have hmeas : μ₀ (Set.Icc a b) = ENNReal.ofReal (1 / 2) *
        volume (Set.Icc a b ∩ Set.Ioc (-1 : ℝ) 1) := by
      dsimp [μ₀]; rw [uniformMeasure_eq_smul, show (1 : ℝ) - (-1) = 2 by ring,
        ← ENNReal.ofReal_inv_of_pos zero_lt_two, smul_apply,
        Measure.restrict_apply measurableSet_Icc, smul_eq_mul, one_div]
    rw [hmeas, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hfin : volume (Set.Icc a b ∩ Set.Ioc (-1 : ℝ) 1) ≠ ⊤ := ne_top_of_le_ne_top
      (by simp : volume (Set.Ioc (-1 : ℝ) 1) ≠ ⊤) (measure_mono Set.inter_subset_right)
    have hvol : ENNReal.ofReal δ ≤ volume (Set.Icc a b ∩ Set.Ioc (-1 : ℝ) 1) := by
      rw [← hab_len, ← Real.volume_Ioc]; exact measure_mono hsub
    linarith [(ENNReal.ofReal_le_iff_le_toReal hfin).mp hvol]
  have hbound_sigma : ∀ {sigma : ℝ}, sigma ≠ 0 →
      |toy1BaseOptDenoiser z sigma - zStar| ≤ r + (4 / δ) * Real.exp (-(r ^ 2) / (4 * sigma ^ 2)) :=
    fun {sigma} hsig => by
      have hsig_pos : 0 < sigma ^ 2 := sq_pos_of_ne_zero hsig
      have hB_pos := integral_toy1GaussianWeight_uniformMeasure_pos z sigma
      have hint_w := integrable_toy1GaussianWeight z sigma μ₀
      have hint_yw := integrable_mul_toy1GaussianWeight_of_ae_mem_Icc z sigma hae
      have hdiff_eq : toy1BaseOptDenoiser z sigma - zStar =
          (∫ y, (y - zStar) * toy1GaussianWeight z sigma y ∂μ₀) /
            (∫ y, toy1GaussianWeight z sigma y ∂μ₀) := by
        rw [show (fun y => (y - zStar) * toy1GaussianWeight z sigma y) = fun y =>
            y * toy1GaussianWeight z sigma y - zStar * toy1GaussianWeight z sigma y from
          funext fun _ => by ring, integral_sub hint_yw (hint_w.const_mul zStar),
          integral_const_mul, sub_div, mul_div_cancel_right₀ zStar hB_pos.ne',
          toy1BaseOptDenoiser_def, toy1MeasureDenoiser_def]
      set E_high := Real.exp (-((zStar - z) ^ 2 + r ^ 2) / (2 * sigma ^ 2))
      have hpt_num : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
          |(y - zStar) * toy1GaussianWeight z sigma y| ≤
            r * toy1GaussianWeight z sigma y + 2 * E_high := fun y hy => by
        rw [abs_mul, abs_of_pos (toy1GaussianWeight_pos z sigma y)]
        rcases le_or_gt |y - zStar| r with hle | hgt
        · linarith [mul_le_mul_of_nonneg_right hle (toy1GaussianWeight_pos z sigma y).le,
            Real.exp_pos (-((zStar - z) ^ 2 + r ^ 2) / (2 * sigma ^ 2))]
        · have hyd : |y - zStar| ≤ 2 :=
            abs_le.mpr ⟨by linarith [hy.1, hzStar.2], by linarith [hy.2, hzStar.1]⟩
          have hsq_ge : (zStar - z) ^ 2 + r ^ 2 ≤ (y - z) ^ 2 := by
            have := sq_sub_sq_toy1ClampG_ge z hy
            nlinarith [sq_abs (y - zStar), abs_nonneg (y - zStar)]
          have hw_le : toy1GaussianWeight z sigma y ≤ E_high := by
            dsimp [E_high]; rw [toy1GaussianWeight_def]
            exact Real.exp_le_exp.mpr
              (div_le_div_of_nonneg_right (neg_le_neg hsq_ge) (by positivity))
          linarith [mul_le_mul hyd hw_le (toy1GaussianWeight_pos z sigma y).le zero_le_two,
            mul_nonneg hr_pos.le (toy1GaussianWeight_pos z sigma y).le]
      have hnum_le : |∫ y, (y - zStar) * toy1GaussianWeight z sigma y ∂μ₀| ≤
          r * (∫ y, toy1GaussianWeight z sigma y ∂μ₀) + 2 * E_high := by
        have hint_abs : Integrable (fun y => |(y - zStar) * toy1GaussianWeight z sigma y|) μ₀ :=
          (integrable_uniformMeasure (((continuous_id.sub continuous_const).mul
            (continuous_toy1GaussianWeight z sigma)).integrableOn_Ioc)).norm
        have hint_rhs : Integrable (fun y => r * toy1GaussianWeight z sigma y + 2 * E_high) μ₀ :=
          (hint_w.const_mul r).add (integrable_const _)
        refine abs_integral_le_integral_abs.trans
          ((integral_mono_ae hint_abs hint_rhs (hae.mono hpt_num)).trans_eq ?_)
        rw [integral_add (hint_w.const_mul r) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
      set E_low := Real.exp (-((zStar - z) ^ 2 + r ^ 2 / 2) / (2 * sigma ^ 2))
      have hden_ge : (δ / 2) * E_low ≤ ∫ y, toy1GaussianWeight z sigma y ∂μ₀ := by
        have hmono := integral_mono ((integrable_const E_low).indicator measurableSet_Icc) hint_w
          fun y => by
            by_cases hy : y ∈ Set.Icc a b
            · rw [Set.indicator_of_mem hy]; dsimp [E_low]; rw [toy1GaussianWeight_def]
              refine Real.exp_le_exp.mpr
                (div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity))
              have h1 : (y - zStar) ^ 2 ≤ δ ^ 2 := by
                have := hab_dist y hy; nlinarith [sq_abs (y - zStar), abs_nonneg (y - zStar)]
              have h2 : 2 * |y - zStar| * |zStar - z| ≤ 2 * δ * |zStar - z| :=
                mul_le_mul_of_nonneg_right (by linarith [hab_dist y hy]) (abs_nonneg _)
              linarith [sq_sub_sq_toy1ClampG_le z y]
            · rw [Set.indicator_of_notMem hy]; exact (toy1GaussianWeight_pos z sigma y).le
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul] at hmono
        exact (mul_le_mul_of_nonneg_right hμ_Icc (Real.exp_pos _).le).trans hmono
      have hratio : E_high / E_low = Real.exp (-(r ^ 2) / (4 * sigma ^ 2)) := by
        dsimp [E_high, E_low]; rw [← Real.exp_sub]; congr 1; field_simp; ring
      rw [hdiff_eq, abs_div, abs_of_pos hB_pos]
      calc |∫ y, (y - zStar) * toy1GaussianWeight z sigma y ∂μ₀| /
            (∫ y, toy1GaussianWeight z sigma y ∂μ₀)
          ≤ (r * (∫ y, toy1GaussianWeight z sigma y ∂μ₀) + 2 * E_high) /
              (∫ y, toy1GaussianWeight z sigma y ∂μ₀) :=
            div_le_div_of_nonneg_right hnum_le hB_pos.le
        _ = r + (2 * E_high) / (∫ y, toy1GaussianWeight z sigma y ∂μ₀) := by
            rw [add_div, mul_div_cancel_right₀ r hB_pos.ne']
        _ ≤ r + (2 * E_high) / ((δ / 2) * E_low) := by gcongr
        _ = r + (4 / δ) * Real.exp (-(r ^ 2) / (4 * sigma ^ 2)) := by
            rw [← hratio]; field_simp; ring
  have hlim_exp : Tendsto (fun sigma : ℝ => (4 / δ) * Real.exp (-(r ^ 2) / (4 * sigma ^ 2)))
      (𝓝[≠] 0) (𝓝 0) := by
    have hsq : Tendsto (fun sigma : ℝ => 4 * sigma ^ 2) (𝓝[≠] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨(((continuous_pow 2).tendsto (0 : ℝ)).const_mul 4).mono_left
        nhdsWithin_le_nhds |>.trans_eq (by simp),
        eventually_nhdsWithin_of_forall fun _ h => mul_pos (by norm_num) (sq_pos_of_ne_zero h)⟩
    have hneg : Tendsto (fun sigma : ℝ => -(r ^ 2) / (4 * sigma ^ 2)) (𝓝[≠] 0) atBot := by
      rw [show (fun sigma : ℝ => -(r ^ 2) / (4 * sigma ^ 2)) =
          fun sigma => -(r ^ 2) * (4 * sigma ^ 2)⁻¹ from funext fun _ => by ring]
      exact Tendsto.const_mul_atTop_of_neg (by nlinarith) (tendsto_inv_nhdsGT_zero.comp hsq)
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul (4 / δ)
  filter_upwards [self_mem_nhdsWithin,
    Metric.tendsto_nhds.mp hlim_exp (eps / 2) (half_pos heps)] with sigma hsig hexp
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hexp
  rw [Real.dist_eq]; linarith [hbound_sigma hsig, min_le_right (1 : ℝ) (eps / 2)]

/-- Repaired zero-noise limit: as $\sigma \to 0$ ($\sigma \ne 0$),
$D_{\mathrm{opt}}(u; \bar{u}, \sigma) \to m(\bar{u}) + g(u - m(\bar{u}))$. -/
theorem lem_tm1_tendsto_zero_noise (m : ℝ → ℝ) (u uBar : ℝ) :
    Tendsto (fun sigma : ℝ => toy1LimitOptDenoiser m u uBar sigma)
      (𝓝[≠] 0) (𝓝 (m uBar + toy1ClampG (u - m uBar))) := by
  simp_rw [toy1LimitOptDenoiser_eq_add_base]
  exact (tendsto_toy1BaseOptDenoiser_zero_noise (u - m uBar)).const_add (m uBar)

/-- When $m(\bar{u}) = 0$, $\lim_{\sigma \to 0} D_{\mathrm{opt}}(u; \bar{u}, \sigma) = g(u)$. -/
theorem lem_tm1_tendsto_zero_noise_zero_mean {m : ℝ → ℝ} {uBar : ℝ} (hm : m uBar = 0) (u : ℝ) :
    Tendsto (fun sigma : ℝ => toy1LimitOptDenoiser m u uBar sigma)
      (𝓝[≠] 0) (𝓝 (toy1ClampG u)) := by simpa [hm] using lem_tm1_tendsto_zero_noise m u uBar

/-- Counterexample to the literal unshifted display formula (`\label{lem:tm1}`, `06SL.tex`
line 2063): whenever $m(\bar{u}) \ne 0$, $D_{\mathrm{opt}}(u; \bar{u}, \sigma) \not\to
g(u - m(\bar{u}))$ as $\sigma \to 0$. -/
theorem lem_tm1_unshifted_counterexample (m : ℝ → ℝ) (u uBar : ℝ) (hm : m uBar ≠ 0) :
    m uBar + toy1ClampG (u - m uBar) ≠ toy1ClampG (u - m uBar) ∧
      ¬ Tendsto (fun sigma : ℝ => toy1LimitOptDenoiser m u uBar sigma)
        (𝓝[≠] 0) (𝓝 (toy1ClampG (u - m uBar))) := by
  have hne : m uBar + toy1ClampG (u - m uBar) ≠ toy1ClampG (u - m uBar) := fun h => hm (by linarith)
  exact ⟨hne, fun h => hne (tendsto_nhds_unique (lem_tm1_tendsto_zero_noise m u uBar) h)⟩

/-! ### 2. 1-Wasserstein Convergence of Empirical and Limiting Joint Measures (`lem:1d-statlim`) -/

/-- Pointwise bound on `[0, 1]` for a $K_m$-Lipschitz mean profile: $|m(u)| \le |m(0)| + K_m$. -/
theorem abs_m_le_of_mem_Icc {m : ℝ → ℝ} {Km : ℝ≥0} (hm : LipschitzWith Km m)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : |m u| ≤ |m 0| + (Km : ℝ) := by
  have hm0 : |m u - m 0| ≤ (Km : ℝ) :=
    (by simpa [Real.dist_eq] using hm.dist_le_mul u 0 : |m u - m 0| ≤ (Km : ℝ) * |u - 0|).trans
      ((mul_le_mul_of_nonneg_left (by rw [sub_zero, abs_of_nonneg hu.1]; exact hu.2)
        (NNReal.coe_nonneg Km)).trans_eq (mul_one _))
  have htri := abs_add_le (m u - m 0) (m 0); rw [sub_add_cancel] at htri; linarith

/-- Non-asymptotic Kantorovich–Rubinstein $W_1$ bound:
$\left|\int \phi\, d\mu^{(1/N)} - \int \phi\, d\mu\right| \le \frac{2 K_\phi (K_m + 1)}{N}$. -/
theorem lem_1d_statlim_le {m : ℝ → ℝ} {Km Kphi : ℝ≥0}
    (hm : LipschitzWith Km m) {phi : ℝ × ℝ → ℝ} (hphi : LipschitzWith Kphi phi)
    (N : ℕ) (hN : 0 < N) :
    |∫ z, phi z ∂toy1EmpiricalMeasure m N - ∫ z, phi z ∂toy1LimitMeasure m| ≤
      2 * (Kphi : ℝ) * ((Km : ℝ) + 1) / (N : ℝ) := by
  have := isProbabilityMeasure_uniformMeasure (by norm_num : (0 : ℝ) < 1)
  have := isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcont_m := hm.continuous; have hcont_phi := hphi.continuous
  have hcont_emp : Continuous (fun uBar : ℝ => phi (toy1Map m N uBar, uBar)) := by fun_prop
  have hemp : ∫ z, phi z ∂toy1EmpiricalMeasure m N =
      ∫ uBar in (0 : ℝ)..1, phi (toy1Map m N uBar, uBar) := by
    rw [toy1EmpiricalMeasure_def, integral_map (by fun_prop) hcont_phi.aestronglyMeasurable,
      integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul]
  set F : ℝ → ℝ := fun uBar => ∫ y, phi (m uBar + y, uBar) ∂uniformMeasure (-1) 1
  have hF_lip : LipschitzWith (Kphi * (Km + 1)) F := by
    refine LipschitzWith.of_dist_le_mul fun u₁ u₂ => ?_; rw [Real.dist_eq]
    have hi : ∀ u, Integrable (fun y => phi (m u + y, u)) (uniformMeasure (-1) 1) := fun u =>
      integrable_uniformMeasure ((hcont_phi.comp (by fun_prop)).integrableOn_Ioc)
    have hpt : ∀ y : ℝ, |phi (m u₁ + y, u₁) - phi (m u₂ + y, u₂)| ≤
        (Kphi : ℝ) * ((Km : ℝ) + 1) * |u₁ - u₂| := fun y => by
      have h1 : |phi (m u₁ + y, u₁) - phi (m u₂ + y, u₂)| ≤
          (Kphi : ℝ) * dist (m u₁ + y, u₁) (m u₂ + y, u₂) := by
        simpa [Real.dist_eq] using hphi.dist_le_mul (m u₁ + y, u₁) (m u₂ + y, u₂)
      have hm_lip : |m u₁ - m u₂| ≤ (Km : ℝ) * |u₁ - u₂| := by
        simpa [Real.dist_eq] using hm.dist_le_mul u₁ u₂
      have h2 : dist (m u₁ + y, u₁) (m u₂ + y, u₂) ≤ ((Km : ℝ) + 1) * |u₁ - u₂| := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub]
        exact max_le (by nlinarith [abs_nonneg (u₁ - u₂), NNReal.coe_nonneg Km])
          (by nlinarith [abs_nonneg (u₁ - u₂), NNReal.coe_nonneg Km])
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg Kphi)).trans_eq (by ring))
    dsimp [F]; rw [← integral_sub (hi u₁) (hi u₂)]
    refine abs_integral_le_integral_abs.trans ((integral_mono ((hi u₁).sub (hi u₂)).norm
      (integrable_const _) hpt).trans_eq ?_)
    rw [integral_const, probReal_univ, one_smul, Real.dist_eq]
  have hlim : ∫ z, phi z ∂toy1LimitMeasure m = ∫ uBar in (0 : ℝ)..1, F uBar := by
    rw [toy1LimitMeasure_def, integral_map (by fun_prop) hcont_phi.aestronglyMeasurable]
    have hint_prod : Integrable (fun p : ℝ × ℝ => phi (m p.1 + p.2, p.1))
        ((uniformMeasure 0 1).prod (uniformMeasure (-1) 1)) := by
      have hc : Continuous (fun p : ℝ × ℝ => phi (m p.1 + p.2, p.1)) := by fun_prop
      refine Integrable.of_mem_Icc (-(|phi (m 0, 0)| + (Kphi : ℝ) * ((Km : ℝ) + 1)))
        (|phi (m 0, 0)| + (Kphi : ℝ) * ((Km : ℝ) + 1)) hc.aemeasurable ?_
      have hae1 : ∀ᵐ u ∂uniformMeasure 0 1, u ∈ Set.Icc (0 : ℝ) 1 :=
        ae_mem_Ioc_uniformMeasure.mono fun _ h => Set.Ioc_subset_Icc_self h
      have hae2 : ∀ᵐ y ∂uniformMeasure (-1) 1, y ∈ Set.Icc (-1 : ℝ) 1 :=
        ae_mem_Ioc_uniformMeasure.mono fun _ h => Set.Ioc_subset_Icc_self h
      refine ((Measure.quasiMeasurePreserving_fst.ae hae1).and
        (Measure.quasiMeasurePreserving_snd.ae hae2)).mono fun p ⟨hp1, hp2⟩ => abs_le.mp ?_
      have h1 : |phi (m p.1 + p.2, p.1) - phi (m 0, 0)| ≤
          (Kphi : ℝ) * dist (m p.1 + p.2, p.1) (m 0, 0) := by
        simpa [Real.dist_eq] using hphi.dist_le_mul (m p.1 + p.2, p.1) (m 0, 0)
      have hm0 : |m p.1 - m 0| ≤ (Km : ℝ) * |p.1| := by
        simpa [Real.dist_eq, sub_zero] using hm.dist_le_mul p.1 0
      have hdist : dist (m p.1 + p.2, p.1) (m 0, 0) ≤ (Km : ℝ) + 1 := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
        have htri := abs_add_le (m p.1 - m 0) p.2
        rw [show m p.1 - m 0 + p.2 = m p.1 + p.2 - m 0 by ring] at htri
        have hp1a : |p.1| ≤ 1 := abs_le.mpr ⟨by linarith [hp1.1], hp1.2⟩
        have hp2a : |p.2| ≤ 1 := abs_le.mpr hp2
        exact max_le (by nlinarith [NNReal.coe_nonneg Km]) (by nlinarith [NNReal.coe_nonneg Km])
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hdist (NNReal.coe_nonneg Kphi))
      have htri := abs_add_le (phi (m p.1 + p.2, p.1) - phi (m 0, 0)) (phi (m 0, 0))
      rw [sub_add_cancel] at htri; linarith
    rw [MeasureTheory.integral_prod _ hint_prod, integral_uniformMeasure zero_le_one,
      sub_zero, inv_one, one_smul]
  rw [hemp, hlim, ← intervalIntegral.integral_sub
    (hcont_emp.intervalIntegrable 0 1) (hF_lip.continuous.intervalIntegrable 0 1)]
  have hsum := (intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k : ℝ) / (N : ℝ)) (n := N) (μ := volume)
    (fun k _ => (hcont_emp.sub hF_lip.continuous).intervalIntegrable _ _)).symm
  simp only [Nat.cast_zero, zero_div, div_self hNpos.ne', Pi.sub_apply] at hsum; rw [hsum]
  calc |∑ k ∈ Finset.range N, ∫ x in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)),
        (phi (toy1Map m N x, x) - F x)|
      ≤ ∑ k ∈ Finset.range N, |∫ x in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)),
          (phi (toy1Map m N x, x) - F x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N, (2 * (Kphi : ℝ) * ((Km : ℝ) + 1) / (N : ℝ)) * (1 / (N : ℝ)) := by
        refine Finset.sum_le_sum fun k _ => ?_; set a := (k : ℝ) / (N : ℝ)
        rw [show ((k + 1 : ℕ) : ℝ) / (N : ℝ) = a + 1 / (N : ℝ) by simp [a, add_div]]
        have hle : a ≤ a + 1 / (N : ℝ) := by linarith [one_div_pos.mpr hNpos]
        have hperiod : (∫ x in a..(a + 1 / (N : ℝ)), phi (m a + toy1OscillatoryS N x, a)) =
            ∫ _x in a..(a + 1 / (N : ℝ)), F a := by
          simp_rw [toy1OscillatoryS_apply]
          rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_const,
            show a + 1 / (N : ℝ) - a = 1 / (N : ℝ) by ring, smul_eq_mul]
          have hg : Continuous (fun y : ℝ => phi (m a + y, a)) := by fun_prop
          have hcomp := (integral_map (by fun_prop : AEMeasurable
            (fun x : ℝ => hatLambda ((N : ℝ) * x)) (volume.restrict (Set.Ioc a (a + 1 / (N : ℝ)))))
            hg.aestronglyMeasurable).symm
          rw [hcomp, map_restrict_Ioc_period_hatLambda_mul N hN a, integral_smul_measure,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
        have hi_emp := hcont_emp.intervalIntegrable (μ := volume) a (a + 1 / (N : ℝ))
        have hi_F := hF_lip.continuous.intervalIntegrable (μ := volume) a (a + 1 / (N : ℝ))
        have hi_f1 : IntervalIntegrable (fun x => phi (m a + toy1OscillatoryS N x, a)) volume
            a (a + 1 / (N : ℝ)) := (hcont_phi.comp (by fun_prop)).intervalIntegrable _ _
        have hi_f2 : IntervalIntegrable (fun _ => F a) volume a (a + 1 / (N : ℝ)) :=
          continuous_const.intervalIntegrable _ _
        rw [show (∫ x in a..(a + 1 / (N : ℝ)), (phi (toy1Map m N x, x) - F x)) =
            ∫ x in a..(a + 1 / (N : ℝ)),
              ((phi (toy1Map m N x, x) - phi (m a + toy1OscillatoryS N x, a)) + (F a - F x)) by
          rw [intervalIntegral.integral_sub hi_emp hi_F,
            intervalIntegral.integral_add (hi_emp.sub hi_f1) (hi_f2.sub hi_F),
            intervalIntegral.integral_sub hi_emp hi_f1,
            intervalIntegral.integral_sub hi_f2 hi_F, hperiod]; ring]
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun x =>
            (phi (toy1Map m N x, x) - phi (m a + toy1OscillatoryS N x, a)) + (F a - F x))
          (C := 2 * (Kphi : ℝ) * ((Km : ℝ) + 1) / (N : ℝ)) fun x hx => by
          have hx' := Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hle] at hx)
          have hxlen : |x - a| ≤ 1 / (N : ℝ) := by
            rw [abs_of_nonneg (by linarith [hx'.1])]; linarith [hx'.2]
          have hm_xa : |m x - m a| ≤ (Km : ℝ) * (1 / (N : ℝ)) := by
            have hmx : |m x - m a| ≤ (Km : ℝ) * |x - a| := by
              simpa [Real.dist_eq] using hm.dist_le_mul x a
            exact hmx.trans (mul_le_mul_of_nonneg_left hxlen (NNReal.coe_nonneg Km))
          have hterm1 : |phi (toy1Map m N x, x) - phi (m a + toy1OscillatoryS N x, a)| ≤
              (Kphi : ℝ) * ((Km : ℝ) + 1) / (N : ℝ) := by
            have h1 : |phi (toy1Map m N x, x) - phi (m a + toy1OscillatoryS N x, a)| ≤
                (Kphi : ℝ) * dist (toy1Map m N x, x) (m a + toy1OscillatoryS N x, a) := by
              simpa [Real.dist_eq] using
                hphi.dist_le_mul (toy1Map m N x, x) (m a + toy1OscillatoryS N x, a)
            have h2 : dist (toy1Map m N x, x) (m a + toy1OscillatoryS N x, a) ≤
                ((Km : ℝ) + 1) / (N : ℝ) := by
              rw [toy1Map_apply, toy1OscillatoryS_apply, Prod.dist_eq]; dsimp only
              rw [Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub]
              have hkm_le : (Km : ℝ) * (1 / (N : ℝ)) ≤ ((Km : ℝ) + 1) / (N : ℝ) := by
                rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hNpos.le
              exact max_le (hm_xa.trans hkm_le)
                (hxlen.trans (div_le_div_of_nonneg_right (by linarith [NNReal.coe_nonneg Km])
                  hNpos.le))
            exact h1.trans ((mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg Kphi)).trans_eq
              (by ring))
          have hterm2 : |F a - F x| ≤ (Kphi : ℝ) * ((Km : ℝ) + 1) / (N : ℝ) := by
            have h1 : |F a - F x| ≤ ((Kphi * (Km + 1) : ℝ≥0) : ℝ) * |x - a| := by
              rw [abs_sub_comm (F a)]; simpa [Real.dist_eq] using hF_lip.dist_le_mul x a
            exact (h1.trans (mul_le_mul_of_nonneg_left hxlen (by positivity))).trans_eq
              (by push_cast; ring)
          rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq
            (by ring))
        simpa [Real.norm_eq_abs, add_sub_cancel_left,
          abs_of_pos (one_div_pos.mpr hNpos)] using hnorm
    _ = 2 * (Kphi : ℝ) * ((Km : ℝ) + 1) / (N : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

/-- Kantorovich–Rubinstein $1$-Wasserstein convergence $\mu^{(1/N)} \to \mu$ as $N \to \infty$. -/
theorem lem_1d_statlim {m : ℝ → ℝ} {Km Kphi : ℝ≥0}
    (hm : LipschitzWith Km m) {phi : ℝ × ℝ → ℝ} (hphi : LipschitzWith Kphi phi) :
    Tendsto (fun N : ℕ =>
        |∫ z, phi z ∂toy1EmpiricalMeasure m N - ∫ z, phi z ∂toy1LimitMeasure m|)
      atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    ((eventually_gt_atTop 0).mono fun N hN => lem_1d_statlim_le hm hphi N hN)
    (by simpa using tendsto_const_div_atTop_nhds_zero_nat (2 * (Kphi : ℝ) * ((Km : ℝ) + 1)))

/-- The empirical joint distribution `toy1EmpiricalMeasure m N` is a probability measure for any
continuous mean profile `m`. -/
theorem isProbabilityMeasure_toy1EmpiricalMeasure {m : ℝ → ℝ} (hm : Continuous m)
    (N : ℕ) : IsProbabilityMeasure (toy1EmpiricalMeasure m N) := by
  have := isProbabilityMeasure_uniformMeasure (by norm_num : (0 : ℝ) < 1)
  rw [toy1EmpiricalMeasure_def]
  have : AEMeasurable (fun uBar => (toy1Map m N uBar, uBar)) (uniformMeasure 0 1) := by fun_prop
  infer_instance

/-- The limiting joint distribution `toy1LimitMeasure m` is a probability measure for any
continuous mean profile `m`. -/
theorem isProbabilityMeasure_toy1LimitMeasure {m : ℝ → ℝ} (hm : Continuous m) :
    IsProbabilityMeasure (toy1LimitMeasure m) := by
  have := isProbabilityMeasure_uniformMeasure (by norm_num : (0 : ℝ) < 1)
  have := isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  rw [toy1LimitMeasure_def]
  have : AEMeasurable (fun p : ℝ × ℝ => (m p.1 + p.2, p.1))
      ((uniformMeasure 0 1).prod (uniformMeasure (-1) 1)) := by fun_prop
  infer_instance

/-- Almost-everywhere boundedness of `toy1EmpiricalMeasure m N` on `[-M, M] × [0, 1]` whenever
$|m(0)| + K_m + 1 \le M$. -/
theorem ae_mem_toy1EmpiricalMeasure {m : ℝ → ℝ} {Km : ℝ≥0}
    (hm : LipschitzWith Km m) (N : ℕ) {M : ℝ} (hM : |m 0| + (Km : ℝ) + 1 ≤ M) :
    ∀ᵐ z ∂toy1EmpiricalMeasure m N, |z.1| ≤ M ∧ z.2 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [toy1EmpiricalMeasure_def]
  have hmeas : MeasurableSet {z : ℝ × ℝ | |z.1| ≤ M ∧ z.2 ∈ Set.Icc (0 : ℝ) 1} :=
    (isClosed_le (continuous_abs.comp continuous_fst) continuous_const).measurableSet.inter
      (measurableSet_Icc.preimage measurable_snd)
  have := hm.continuous; rw [ae_map_iff (by fun_prop) hmeas]
  filter_upwards [ae_mem_Ioc_uniformMeasure] with uBar huBar
  simp only [toy1Map_apply, ← toy1OscillatoryS_apply]
  have hm_b := abs_m_le_of_mem_Icc hm (Set.Ioc_subset_Icc_self huBar)
  have hs := abs_toy1OscillatoryS_le_one N uBar
  exact ⟨by linarith [abs_add_le (m uBar) (toy1OscillatoryS N uBar)], Set.Ioc_subset_Icc_self huBar⟩

/-- Almost-everywhere boundedness of `toy1LimitMeasure m` on `[-M, M] × [0, 1]` whenever
$|m(0)| + K_m + 1 \le M$. -/
theorem ae_mem_toy1LimitMeasure {m : ℝ → ℝ} {Km : ℝ≥0}
    (hm : LipschitzWith Km m) {M : ℝ} (hM : |m 0| + (Km : ℝ) + 1 ≤ M) :
    ∀ᵐ z ∂toy1LimitMeasure m, |z.1| ≤ M ∧ z.2 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [toy1LimitMeasure_def]
  have hmeas : MeasurableSet {z : ℝ × ℝ | |z.1| ≤ M ∧ z.2 ∈ Set.Icc (0 : ℝ) 1} :=
    (isClosed_le (continuous_abs.comp continuous_fst) continuous_const).measurableSet.inter
      (measurableSet_Icc.preimage measurable_snd)
  have := hm.continuous; rw [ae_map_iff (by fun_prop) hmeas]
  have hae1 : ∀ᵐ uBar ∂uniformMeasure 0 1, uBar ∈ Set.Ioc (0 : ℝ) 1 := ae_mem_Ioc_uniformMeasure
  have hae2 : ∀ᵐ y ∂uniformMeasure (-1) 1, y ∈ Set.Ioc (-1 : ℝ) 1 := ae_mem_Ioc_uniformMeasure
  filter_upwards [(Measure.quasiMeasurePreserving_fst.ae hae1).and
    (Measure.quasiMeasurePreserving_snd.ae hae2)] with p ⟨huBar, hy⟩
  have hm_b := abs_m_le_of_mem_Icc hm (Set.Ioc_subset_Icc_self huBar)
  have hy_abs : |p.2| ≤ 1 := abs_le.mpr (Set.Ioc_subset_Icc_self hy)
  exact ⟨by linarith [abs_add_le (m p.1) p.2], Set.Ioc_subset_Icc_self huBar⟩

/-- Non-asymptotic $1$-Wasserstein convergence rate:
$W_1(\mu^{(1/N)}, \mu) \le \frac{2(K_m + 1)}{N}$ in `TauCeti.wassersteinEDist`. -/
theorem toy1_wassersteinEDist_empirical_limit_le {m : ℝ → ℝ} {Km : ℝ≥0}
    (hm : LipschitzWith Km m) (N : ℕ) (hN : 0 < N) :
    TauCeti.wassersteinEDist 1 (toy1EmpiricalMeasure m N) (toy1LimitMeasure m) ≤
      ENNReal.ofReal (2 * ((Km : ℝ) + 1) / (N : ℝ)) := by
  have := isProbabilityMeasure_toy1EmpiricalMeasure hm.continuous N
  have := isProbabilityMeasure_toy1LimitMeasure hm.continuous
  set M : ℝ := |m 0| + (Km : ℝ) + 1
  have hM : |m 0| + (Km : ℝ) + 1 ≤ M := le_rfl
  have hM_ge_one : 1 ≤ M := by
    dsimp [M]; linarith [abs_nonneg (m 0), NNReal.coe_nonneg Km]
  have hmom_emp : TauCeti.HasFiniteMoment 1 (toy1EmpiricalMeasure m N) := by
    refine TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded
      (0 : ℝ × ℝ) (s := Metric.closedBall 0 M) Metric.isBounded_closedBall ?_
    exact (ae_mem_toy1EmpiricalMeasure hm N hM).mono fun z hz => by
      rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq,
        Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg hz.2.1]
      exact max_le hz.1 (hz.2.2.trans hM_ge_one)
  have hmom_lim : TauCeti.HasFiniteMoment 1 (toy1LimitMeasure m) := by
    refine TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded
      (0 : ℝ × ℝ) (s := Metric.closedBall 0 M) Metric.isBounded_closedBall ?_
    exact (ae_mem_toy1LimitMeasure hm hM).mono fun z hz => by
      rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq,
        Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg hz.2.1]
      exact max_le hz.1 (hz.2.2.trans hM_ge_one)
  rw [TauCeti.wassersteinEDist_one_eq_iSup hmom_emp hmom_lim]
  refine iSup₂_le fun phi hphi => ENNReal.ofReal_le_ofReal ?_
  simpa using (le_abs_self _).trans (lem_1d_statlim_le hm hphi N hN)

/-- Asymptotic $1$-Wasserstein convergence $\lim_{N \to \infty} W_1(\mu^{(1/N)}, \mu) = 0$. -/
theorem lem_1d_statlim_wasserstein {m : ℝ → ℝ} {Km : ℝ≥0} (hm : LipschitzWith Km m) :
    Tendsto (fun N : ℕ =>
        (TauCeti.wassersteinEDist 1 (toy1EmpiricalMeasure m N) (toy1LimitMeasure m)).toReal)
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    ((eventually_gt_atTop 0).mono fun N hN => ?_)
    (by simpa using tendsto_const_div_atTop_nhds_zero_nat (2 * ((Km : ℝ) + 1)))
  have hW := toy1_wassersteinEDist_empirical_limit_le hm N hN
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hW).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end Papers.arxiv_2409_18359
