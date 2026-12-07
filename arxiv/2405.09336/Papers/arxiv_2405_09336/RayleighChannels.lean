module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Fernández,
   J. Alfonso Bailón-Martínez, Juan E. Galeote-Cazorla, and F. Javier López-Martínez,
   "Analytical Characterization of the Operational Diversity Order in Fading Channels",
   arXiv:2405.09336 (v3), https://arxiv.org/abs/2405.09336. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_09336.OperationalDiversityOrder
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Operational Diversity Order for Single and Cascaded Rayleigh Fading Channels

Formalization of Section IV-D ("When conventional DO is not applicable") and Abstract (iii) of
Fernández et al., *Analytical Characterization of the Operational Diversity Order in Fading
Channels*
(`arXiv:2405.09336v3`). Covers single Rayleigh fading (`rayleighPDF`, `rayleighCDF`,
`rayleighODO`, Eq. (16), `ProbabilityTheory.exponentialPDFReal 1` / `expMeasure 1`) and cascaded
Rayleigh fading (`cascadedRayleighPDF`, `cascadedRayleighCDF`, `cascadedRayleighODO`, Eq. (15)
`\label{ODO_cas}`, via canonical `Real.besselK`), including $0 < \delta_{\mathrm{cas}} < 1$,
`StrictMonoOn` (Fig. 5), $\delta_{\mathrm{cas}} \to 1$, $(1-\delta_{\mathrm{cas}})\ln(\Omega_0 /
W_{\mathrm{th}}) \to 1$, $\delta_{\mathrm{cas}} < \delta_{\mathrm{Ray}}$ for large $\Omega_0$,
and Lemma 1 outage approximations (Fig. 6).

## Formalization notes: None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_09336

open MeasureTheory Filter Topology PaperLib

/-! ### Section IV-D, Eq. (16): Single Rayleigh Fading Channel -/

/-- The PDF $f_g(y) = e^{-y}$ of normalized fading power $g$ in a single Rayleigh link. -/
def rayleighPDF (y : ℝ) : ℝ := Real.exp (-y)

theorem rayleighPDF_def (y : ℝ) : rayleighPDF y = Real.exp (-y) := rfl

@[simp] theorem rayleighPDF_zero : rayleighPDF 0 = 1 := by simp [rayleighPDF_def]

/-- The single Rayleigh PDF $f_g(y) = e^{-y}$ is strictly positive on $\mathbb{R}$. -/
theorem rayleighPDF_pos (y : ℝ) : 0 < rayleighPDF y := Real.exp_pos (-y)

/-- The single Rayleigh PDF $f_g(y) = e^{-y}$ is continuous on $\mathbb{R}$. -/
theorem continuous_rayleighPDF : Continuous rayleighPDF := Real.continuous_exp.comp continuous_neg

/-- The single Rayleigh PDF $f_g(y) = e^{-y}$ is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_rayleighPDF : StrictAnti rayleighPDF :=
  fun _ _ hxy ↦ Real.exp_lt_exp.mpr (neg_lt_neg hxy)

/-- The CDF $F_g(y) = 1 - e^{-y}$ of normalized fading power $g$ in a single Rayleigh link. -/
def rayleighCDF (y : ℝ) : ℝ := 1 - Real.exp (-y)

theorem rayleighCDF_def (y : ℝ) : rayleighCDF y = 1 - Real.exp (-y) := rfl

@[simp] theorem rayleighCDF_zero : rayleighCDF 0 = 0 := by simp [rayleighCDF_def]

/-- For $y > 0$, the single Rayleigh CDF $F_g(y) = 1 - e^{-y}$ is strictly positive. -/
theorem rayleighCDF_pos {y : ℝ} (hy : 0 < y) : 0 < rayleighCDF y := by
  rw [rayleighCDF_def, sub_pos, Real.exp_lt_one_iff]; linarith

/-- The single Rayleigh CDF $F_g(y) = 1 - e^{-y}$ is strictly less than $1$. -/
theorem rayleighCDF_lt_one (y : ℝ) : rayleighCDF y < 1 := by
  rw [rayleighCDF_def, sub_lt_self_iff]; exact Real.exp_pos (-y)

/-- The single Rayleigh CDF $F_g(y) = 1 - e^{-y}$ has derivative $f_g(y) = e^{-y}$. -/
theorem hasDerivAt_rayleighCDF (y : ℝ) : HasDerivAt rayleighCDF (rayleighPDF y) y := by
  unfold rayleighCDF rayleighPDF
  exact ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_neg y).exp).congr_deriv (by ring)

/-- The single Rayleigh CDF equals `fadingCDF rayleighPDF 0 y` $= \int_0^y e^{-u}\,du$. -/
theorem rayleighCDF_eq_fadingCDF (y : ℝ) : rayleighCDF y = fadingCDF rayleighPDF 0 y := by
  rw [fadingCDF_def, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_rayleighCDF u) (continuous_rayleighPDF.intervalIntegrable 0 y),
    rayleighCDF_zero, sub_zero]

/-- For $y \ge 0$, `rayleighPDF y` coincides with `ProbabilityTheory.exponentialPDFReal 1 y`. -/
theorem rayleighPDF_eq_exponentialPDFReal {y : ℝ} (hy : 0 ≤ y) :
    rayleighPDF y = ProbabilityTheory.exponentialPDFReal 1 y := by
  rw [rayleighPDF_def, ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal,
    ite_eq_left hy]
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, one_mul]

/-- For $y \ge 0$, `rayleighCDF y` coincides with
`ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) y`. -/
theorem rayleighCDF_eq_cdf_expMeasure {y : ℝ} (hy : 0 ≤ y) :
    rayleighCDF y = ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) y := by
  rw [rayleighCDF_def, ProbabilityTheory.cdf_expMeasure_eq one_pos, ite_eq_left hy, one_mul]

/-- Closed-form operational diversity order for a single Rayleigh link (Eq. (16)). -/
def rayleighODO (WTh Ω₀ : ℝ) : ℝ :=
  (WTh / Ω₀) * (Real.exp (-(WTh / Ω₀)) / (1 - Real.exp (-(WTh / Ω₀))))

theorem rayleighODO_def (WTh Ω₀ : ℝ) : rayleighODO WTh Ω₀ =
    (WTh / Ω₀) * (Real.exp (-(WTh / Ω₀)) / (1 - Real.exp (-(WTh / Ω₀)))) := rfl

/-- Specialization of `operationalDiversityOrder` to single Rayleigh fading (Eq. (16)). -/
theorem operationalDiversityOrder_rayleigh_eq (WTh Ω₀ : ℝ) :
    operationalDiversityOrder rayleighPDF rayleighCDF WTh Ω₀ = rayleighODO WTh Ω₀ := rfl

/-- For $W_{\mathrm{th}} > 0$ and $\Omega_0 > 0$, $\delta_{\mathrm{Ray}} > 0$. -/
theorem rayleighODO_pos {WTh Ω₀ : ℝ} (hW : 0 < WTh) (hΩ₀ : 0 < Ω₀) : 0 < rayleighODO WTh Ω₀ :=
  operationalDiversityOrder_pos hW hΩ₀ (rayleighPDF_pos _) (rayleighCDF_pos (div_pos hW hΩ₀))

/-- For $W_{\mathrm{th}} > 0$ and $\Omega_0 > 0$, $\delta_{\mathrm{Ray}} < 1$. -/
theorem rayleighODO_lt_one {WTh Ω₀ : ℝ} (hW : 0 < WTh) (hΩ₀ : 0 < Ω₀) : rayleighODO WTh Ω₀ < 1 :=
  operationalDiversityOrder_lt_one_of_strictAntiOn hW hΩ₀ continuous_rayleighPDF.continuousOn
    (strictAnti_rayleighPDF.strictAntiOn _) (rayleighPDF_pos _) (rayleighCDF_eq_fadingCDF _)

private theorem strictMonoOn_exp_sub_one_div :
    StrictMonoOn (fun x : ℝ ↦ (Real.exp x - 1) / x) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ((Real.continuous_exp.sub
    continuous_const).continuousOn.div continuousOn_id fun _ h ↦ (Set.mem_Ioi.mp h).ne')
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx; have hx' : 0 < x := Set.mem_Ioi.mp hx
  have hd : HasDerivAt (fun u : ℝ ↦ (Real.exp u - 1) / u)
      ((Real.exp x * x - (Real.exp x - 1) * 1) / x ^ 2) x :=
    (by simpa using (Real.hasDerivAt_exp x).sub_const (1 : ℝ) : HasDerivAt (fun u ↦
      Real.exp u - 1) (Real.exp x) x).div (hasDerivAt_id' x) hx'.ne'
  have hm := mul_lt_mul_of_pos_right
    (Real.add_one_lt_exp (neg_ne_zero.mpr hx'.ne')) (Real.exp_pos x)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
  rw [hd.deriv]; exact div_pos (by linarith) (sq_pos_of_pos hx')

/-- For $W_{\mathrm{th}} > 0$, $\delta_{\mathrm{Ray}}(W_{\mathrm{th}}, \Omega_0)$ is strictly
increasing on $(0, \infty)$ (Section IV-A Remark (iii) at $K = 0$; Section IV-D). -/
theorem strictMonoOn_rayleighODO {WTh : ℝ} (hW : 0 < WTh) :
    StrictMonoOn (rayleighODO WTh) (Set.Ioi 0) := by
  intro Ω₁ hΩ₁ Ω₂ hΩ₂ hlt
  have hx₁ : 0 < WTh / Ω₁ := div_pos hW (Set.mem_Ioi.mp hΩ₁)
  have hx₂ : 0 < WTh / Ω₂ := div_pos hW (Set.mem_Ioi.mp hΩ₂)
  have hrw : ∀ x : ℝ, 0 < x →
      x * (Real.exp (-x) / (1 - Real.exp (-x))) = ((Real.exp x - 1) / x)⁻¹ := fun x hx ↦ by
    have h1 : 1 - (Real.exp x)⁻¹ ≠ 0 :=
      sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr hx)).ne'
    rw [Real.exp_neg]
    field_simp [hx.ne', (Real.exp_pos x).ne', (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne', h1]
  rw [rayleighODO_def, rayleighODO_def, hrw _ hx₁, hrw _ hx₂]
  exact inv_strictAnti₀ (div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx₂)) hx₂)
    (strictMonoOn_exp_sub_one_div hx₂ hx₁ (div_lt_div_of_pos_left hW (Set.mem_Ioi.mp hΩ₁) hlt))

/-- For $W_{\mathrm{th}} > 0$, $\delta_{\mathrm{Ray}}(W_{\mathrm{th}}, \Omega_0) \to 1$ as
$\Omega_0 \to \infty$. -/
theorem tendsto_rayleighODO_atTop {WTh : ℝ} (hW : 0 < WTh) :
    Tendsto (rayleighODO WTh) atTop (nhds 1) := by
  rw [show rayleighODO WTh = operationalDiversityOrder rayleighPDF rayleighCDF WTh from
    funext fun Ω₀ ↦ (operationalDiversityOrder_rayleigh_eq WTh Ω₀).symm]
  exact tendsto_operationalDiversityOrder_atTop_of_hasDerivAt_zero hW rayleighCDF_zero
    (hasDerivAt_rayleighCDF 0) continuous_rayleighPDF.continuousAt (rayleighPDF_pos 0).ne'

/-- By Lemma 1, $10^{T(\Omega^{\mathrm{dB}}, \Omega_0^{\mathrm{dB}})} =
F_g(W_{\mathrm{th}} / \Omega_0)(\Omega_0 / \Omega)^{\delta_{\mathrm{Ray}}}$ (Fig. 6). -/
theorem rpow_ten_linearApprox_rayleigh_eq {WTh Ω₀ Ω : ℝ}
    (hW : 0 < WTh) (hΩ₀ : 0 < Ω₀) (hΩ : 0 < Ω) :
    (10 : ℝ) ^ linearApprox (logOutageProbDB rayleighCDF WTh)
        (RadioPropagation.toDecibel Ω) (RadioPropagation.toDecibel Ω₀) =
      rayleighCDF (WTh / Ω₀) * (Ω₀ / Ω) ^ rayleighODO WTh Ω₀ := by
  rw [rpow_ten_linearApprox_logOutageProbDB_eq_odoOutageApprox
    (hasDerivAt_rayleighCDF (WTh / Ω₀)) hΩ₀ hΩ (rayleighCDF_pos (div_pos hW hΩ₀)),
    odoOutageApprox_def, operationalPowerOffset_def, operationalDiversityOrder_rayleigh_eq]

/-! ### Section IV-D, Eq. (15): Cascaded (Product) Rayleigh Fading Channel -/

private theorem setIntegral_Ioi_pos_of_pos {f : ℝ → ℝ}
    (hfi : IntegrableOn f (Set.Ioi (0 : ℝ)) volume) (hf : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < f u) :
    0 < ∫ u in Set.Ioi (0 : ℝ), f u := by
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ (hf u hu).le) hfi,
    Set.inter_eq_self_of_subset_right fun u hu ↦ (hf u hu).ne', Real.volume_Ioi]
  exact ENNReal.zero_lt_top

private theorem setIntegral_Ioi_lt_of_lt {f g : ℝ → ℝ}
    (hfi : IntegrableOn f (Set.Ioi (0 : ℝ)) volume)
    (hgi : IntegrableOn g (Set.Ioi (0 : ℝ)) volume)
    (hfg : ∀ u ∈ Set.Ioi (0 : ℝ), f u < g u) : (∫ u in Set.Ioi 0, f u) < ∫ u in Set.Ioi 0, g u := by
  have h := setIntegral_Ioi_pos_of_pos (hgi.sub hfi) fun u hu ↦ sub_pos.mpr (hfg u hu)
  change 0 < ∫ u in Set.Ioi (0 : ℝ), (g u - f u) at h; rwa [integral_sub hgi hfi, sub_pos] at h

private theorem integrableOn_exp_neg_sub_div {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u - y / u)) (Set.Ioi (0 : ℝ)) volume := by
  refine (integrableOn_exp_neg_Ioi 0).mono' ((Real.continuous_exp.comp_continuousOn
    (continuousOn_id.neg.sub (continuousOn_const.div continuousOn_id fun _ h ↦
      (Set.mem_Ioi.mp h).ne'))).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, sub_eq_add_neg]
  exact add_le_of_nonpos_right (neg_nonpos.mpr (div_nonneg hy (Set.mem_Ioi.mp hu).le))

private theorem integrableOn_cascadedCDF_integrand {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * (1 - Real.exp (-y / u)))
      (Set.Ioi (0 : ℝ)) volume := by
  rw [show (fun u : ℝ ↦ Real.exp (-u) * (1 - Real.exp (-y / u))) =
      (fun u : ℝ ↦ Real.exp (-u) - Real.exp (-u - y / u)) from by
    ext u; rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf]
  exact (integrableOn_exp_neg_Ioi 0).sub (integrableOn_exp_neg_sub_div hy)

private theorem integrableOn_inv_mul_exp_neg_sub_div {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun u : ℝ ↦ (1 / u) * Real.exp (-u - y / u)) (Set.Ioi (0 : ℝ)) volume := by
  have hne : ∀ u ∈ Set.Ioi (0 : ℝ), u ≠ 0 := fun _ hu ↦ (Set.mem_Ioi.mp hu).ne'
  refine ((integrableOn_exp_neg_Ioi 0).const_mul (1 / y)).mono'
    (((continuousOn_const.div continuousOn_id hne).mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_id.neg.sub (continuousOn_const.div continuousOn_id
        hne)))).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := Set.mem_Ioi.mp hu
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (one_div_pos.mpr hu') (Real.exp_pos _)),
    show (1 / u) * Real.exp (-u - y / u) = (1 / y) * ((y / u) * Real.exp (-u - y / u)) by
      field_simp [hy.ne', hu'.ne']]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hy.le)
  have hle := mul_le_mul_of_nonneg_right
    (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp (y / u)))
    (Real.exp_pos (-u - y / u)).le
  rwa [← Real.exp_add, show y / u + (-u - y / u) = -u by ring] at hle

/-- PDF $f_g(y) = 2 K_0(2\sqrt{y})$ of the cascaded (product) Rayleigh channel. -/
def cascadedRayleighPDF (y : ℝ) : ℝ := 2 * Real.besselK 0 (2 * Real.sqrt y)

theorem cascadedRayleighPDF_def (y : ℝ) :
    cascadedRayleighPDF y = 2 * Real.besselK 0 (2 * Real.sqrt y) := rfl

/-- CDF $F_g(y) = 1 - 2\sqrt{y}\, K_1(2\sqrt{y})$ of the cascaded (product) Rayleigh channel. -/
def cascadedRayleighCDF (y : ℝ) : ℝ := 1 - 2 * Real.sqrt y * Real.besselK 1 (2 * Real.sqrt y)

theorem cascadedRayleighCDF_def (y : ℝ) :
    cascadedRayleighCDF y = 1 - 2 * Real.sqrt y * Real.besselK 1 (2 * Real.sqrt y) := rfl

/-- For $y > 0$, $f_g(y) = \int_0^\infty \frac{1}{u} e^{-u - y / u}\,du$. -/
theorem cascadedRayleighPDF_eq_integral {y : ℝ} (hy : 0 < y) :
    cascadedRayleighPDF y = ∫ u in Set.Ioi (0 : ℝ), (1 / u) * Real.exp (-u - y / u) := by
  have hr : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hc := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun u : ℝ ↦ (1 / u) * Real.exp (-u - y / u)) 0 hr
  rw [mul_zero, smul_eq_mul] at hc
  rw [cascadedRayleighPDF_def, Real.besselK_eq_basset_integral 0 (by positivity), ← mul_assoc,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, ← hc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs' : 0 < s := Set.mem_Ioi.mp hs
  rw [zero_sub, Real.rpow_neg_one, ← mul_assoc,
    show Real.sqrt y * (1 / (Real.sqrt y * s)) = s⁻¹ by field_simp [hr.ne', hs'.ne'],
    show -((2 * Real.sqrt y) / 2) * (s + s⁻¹) = -(Real.sqrt y * s) - y / (Real.sqrt y * s) by
      field_simp [hr.ne', hs'.ne']; simp only [Real.sq_sqrt hy.le]; ring]

/-- For $y > 0$, $F_g(y) = 1 - \int_0^\infty e^{-u - y / u}\,du$. -/
theorem cascadedRayleighCDF_eq_one_sub_integral {y : ℝ} (hy : 0 < y) :
    cascadedRayleighCDF y = 1 - ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u - y / u) := by
  have hr : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hc := MeasureTheory.integral_comp_mul_left_Ioi' (fun u : ℝ ↦ Real.exp (-u - y / u)) 0 hr
  rw [mul_zero, smul_eq_mul] at hc
  rw [cascadedRayleighCDF_def, Real.besselK_eq_basset_integral 1 (by positivity), ← mul_assoc,
    show 2 * Real.sqrt y * (1 / 2) = Real.sqrt y by ring, ← hc]
  congr 2; refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs' : 0 < s := Set.mem_Ioi.mp hs
  rw [sub_self, Real.rpow_zero, one_mul]
  congr 1; field_simp [hr.ne', hs'.ne']; simp only [Real.sq_sqrt hy.le]; ring

/-- For $y > 0$, $F_g(y) = \int_0^\infty e^{-u} (1 - e^{-y / u})\,du$. -/
theorem cascadedRayleighCDF_eq_integral {y : ℝ} (hy : 0 < y) :
    cascadedRayleighCDF y = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (1 - Real.exp (-y / u)) := by
  have hexp1 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) = 1 := by simpa using integral_exp_neg_Ioi 0
  rw [cascadedRayleighCDF_eq_one_sub_integral hy]
  conv_lhs => rw [← hexp1]
  rw [← integral_sub (integrableOn_exp_neg_Ioi 0) (integrableOn_exp_neg_sub_div hy.le)]
  congr 1; ext u; rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf

/-- For $y > 0$, $f_g(y) = 2 K_0(2\sqrt{y})$ is strictly positive. -/
theorem cascadedRayleighPDF_pos {y : ℝ} (hy : 0 < y) : 0 < cascadedRayleighPDF y :=
  mul_pos (by norm_num) (Real.besselK_pos 0 (by positivity))

/-- The cascaded Rayleigh PDF $f_g(y) = 2 K_0(2\sqrt{y})$ is strictly decreasing on $(0, \infty)$.
-/
theorem strictAntiOn_cascadedRayleighPDF : StrictAntiOn cascadedRayleighPDF (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  rw [cascadedRayleighPDF_eq_integral hy₂, cascadedRayleighPDF_eq_integral hy₁]
  exact setIntegral_Ioi_lt_of_lt (integrableOn_inv_mul_exp_neg_sub_div hy₂)
    (integrableOn_inv_mul_exp_neg_sub_div hy₁) fun u hu ↦ mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (by have := div_lt_div_of_pos_right hlt (Set.mem_Ioi.mp hu); linarith))
      (one_div_pos.mpr (Set.mem_Ioi.mp hu))

/-- For $y > 0$, $F_g(y) = 1 - 2\sqrt{y}\, K_1(2\sqrt{y})$ is strictly positive. -/
theorem cascadedRayleighCDF_pos {y : ℝ} (hy : 0 < y) : 0 < cascadedRayleighCDF y := by
  rw [cascadedRayleighCDF_eq_integral hy]
  exact setIntegral_Ioi_pos_of_pos (integrableOn_cascadedCDF_integrand hy.le) fun u hu ↦
    mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr hy) (Set.mem_Ioi.mp hu))))

/-- For $y > 0$, $F_g(y) = 1 - 2\sqrt{y}\, K_1(2\sqrt{y})$ is strictly less than $1$. -/
theorem cascadedRayleighCDF_lt_one {y : ℝ} (hy : 0 < y) : cascadedRayleighCDF y < 1 := by
  rw [cascadedRayleighCDF_def, sub_lt_self_iff]
  exact mul_pos (by positivity) (Real.besselK_pos 1 (by positivity))

/-- The cascaded Rayleigh CDF $F_g(y) = 1 - 2\sqrt{y}\, K_1(2\sqrt{y})$ is strictly increasing on
$(0, \infty)$. -/
theorem strictMonoOn_cascadedRayleighCDF : StrictMonoOn cascadedRayleighCDF (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hy₁' : 0 < y₁ := Set.mem_Ioi.mp hy₁; have hy₂' : 0 < y₂ := Set.mem_Ioi.mp hy₂
  rw [cascadedRayleighCDF_eq_one_sub_integral hy₁',
    cascadedRayleighCDF_eq_one_sub_integral hy₂', sub_lt_sub_iff_left]
  exact setIntegral_Ioi_lt_of_lt (integrableOn_exp_neg_sub_div hy₂'.le)
    (integrableOn_exp_neg_sub_div hy₁'.le) fun u hu ↦ Real.exp_lt_exp.mpr
      (by have := div_lt_div_of_pos_right hlt (Set.mem_Ioi.mp hu); linarith)

private theorem hasDerivAt_neg_mul_besselK_one {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t : ℝ ↦ -(t * Real.besselK 1 t)) (z * Real.besselK 0 z) z := by
  have hrec := Real.besselK_add_one_sub_besselK_sub_one 1 hz; rw [sub_self] at hrec
  have hK2 : Real.besselK (1 + 1) z = Real.besselK 0 z + 2 / z * Real.besselK 1 z := by linarith
  refine ((hasDerivAt_id' z).mul (Real.hasDerivAt_besselK 1 hz)).neg.congr_deriv ?_
  rw [sub_self, hK2]; field_simp [hz.ne']; ring

/-- For $y > 0$, $F_g(y)$ has derivative $f_g(y) = 2 K_0(2\sqrt{y})$. -/
theorem hasDerivAt_cascadedRayleighCDF {y : ℝ} (hy : 0 < y) :
    HasDerivAt cascadedRayleighCDF (cascadedRayleighPDF y) y := by
  have hc := ((hasDerivAt_neg_mul_besselK_one (by positivity : 0 < 2 * Real.sqrt y)).comp y
    ((Real.hasDerivAt_sqrt hy.ne').const_mul 2)).const_add 1
  refine (hc.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  · rw [cascadedRayleighPDF_def]; field_simp [(Real.sqrt_pos.mpr hy).ne']
  · dsimp [Function.comp]; rw [cascadedRayleighCDF_def]; ring

/-- Closed-form operational diversity order for the cascaded Rayleigh channel (Eq. (15)). -/
def cascadedRayleighODO (WTh Ω₀ : ℝ) : ℝ :=
  (WTh / Ω₀) * (2 * Real.besselK 0 (2 * Real.sqrt (WTh / Ω₀)) /
    (1 - 2 * Real.sqrt (WTh / Ω₀) * Real.besselK 1 (2 * Real.sqrt (WTh / Ω₀))))

theorem cascadedRayleighODO_def (WTh Ω₀ : ℝ) :
    cascadedRayleighODO WTh Ω₀ = (WTh / Ω₀) * (2 * Real.besselK 0 (2 * Real.sqrt (WTh / Ω₀)) /
      (1 - 2 * Real.sqrt (WTh / Ω₀) * Real.besselK 1 (2 * Real.sqrt (WTh / Ω₀)))) := rfl

/-- Specialization of `operationalDiversityOrder` to cascaded Rayleigh fading (Eq. (15)). -/
theorem operationalDiversityOrder_cascadedRayleigh_eq (WTh Ω₀ : ℝ) :
    operationalDiversityOrder cascadedRayleighPDF cascadedRayleighCDF WTh Ω₀ =
      cascadedRayleighODO WTh Ω₀ := rfl

/-- For $W_{\mathrm{th}} > 0$ and $\Omega_0 > 0$, $\delta_{\mathrm{cas}} > 0$. -/
theorem cascadedRayleighODO_pos {WTh Ω₀ : ℝ} (hW : 0 < WTh) (hΩ₀ : 0 < Ω₀) :
    0 < cascadedRayleighODO WTh Ω₀ :=
  operationalDiversityOrder_pos hW hΩ₀
    (cascadedRayleighPDF_pos (div_pos hW hΩ₀)) (cascadedRayleighCDF_pos (div_pos hW hΩ₀))

/-- For $W_{\mathrm{th}} > 0$ and $\Omega_0 > 0$,
$\delta_{\mathrm{cas}}(W_{\mathrm{th}}, \Omega_0) < 1$ (Abstract claim (iii) and Section IV-D). -/
theorem cascadedRayleighODO_lt_one {WTh Ω₀ : ℝ} (hW : 0 < WTh) (hΩ₀ : 0 < Ω₀) :
    cascadedRayleighODO WTh Ω₀ < 1 := by
  rw [← operationalDiversityOrder_cascadedRayleigh_eq, operationalDiversityOrder_def]
  set y := WTh / Ω₀; have hy : 0 < y := div_pos hW hΩ₀
  rw [← mul_div_assoc, div_lt_iff₀ (cascadedRayleighCDF_pos hy), one_mul,
    cascadedRayleighPDF_eq_integral hy, cascadedRayleighCDF_eq_integral hy, ← integral_const_mul]
  refine setIntegral_Ioi_lt_of_lt ((integrableOn_inv_mul_exp_neg_sub_div hy).const_mul y)
    (integrableOn_cascadedCDF_integrand hy.le) fun u hu ↦ ?_
  set x := y / u; have hx : 0 < x := div_pos hy (Set.mem_Ioi.mp hu)
  have hm := mul_lt_mul_of_pos_right (Real.add_one_lt_exp hx.ne') (Real.exp_pos (-x))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
  rw [show y * ((1 / u) * Real.exp (-u - y / u)) = Real.exp (-u) * (x * Real.exp (-x)) by
      rw [sub_eq_add_neg, Real.exp_add]; dsimp [x]; ring,
    show Real.exp (-u) * (1 - Real.exp (-y / u)) = Real.exp (-u) * (1 - Real.exp (-x)) by
      dsimp [x]; rw [neg_div]]
  exact mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos (-u))

private theorem mul_exp_neg_le_one (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h; nlinarith [Real.exp_pos (-x)]

private def cascadedRayleighNum (y : ℝ) : ℝ := if y ≤ 0 then 0 else y * cascadedRayleighPDF y
private def cascadedRayleighDen (y : ℝ) : ℝ := if y ≤ 0 then 0 else cascadedRayleighCDF y

private theorem tendsto_setIntegral_exp_neg_mul_zero {g : ℝ → ℝ → ℝ}
    (hg_c : ∀ y, ContinuousOn (g y) (Set.Ioi 0))
    (hg_b : ∀ y ∈ Set.Ioi (0 : ℝ), ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ g y u ∧ g y u ≤ 1)
    (hg_l : ∀ u ∈ Set.Ioi (0 : ℝ), Tendsto (fun y ↦ g y u) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun y ↦ ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * g y u) (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_integral_filter_of_dominated_convergence (F := fun y u ↦ Real.exp (-u) * g y u)
    (fun u ↦ Real.exp (-u))
    (Eventually.of_forall fun y ↦ ((Real.continuous_exp.comp
      continuous_neg).continuousOn.mul (hg_c y)).aestronglyMeasurable measurableSet_Ioi)
    (by filter_upwards [self_mem_nhdsWithin] with y hy
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        obtain ⟨h0, h1⟩ := hg_b y hy u hu
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h0)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le h1)
    (integrableOn_exp_neg_Ioi 0)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        simpa using (tendsto_const_nhds (x := Real.exp (-u))).mul (hg_l u hu))
  rwa [integral_zero] at ht

private theorem continuousWithinAt_cascadedRayleighNum_zero :
    ContinuousWithinAt cascadedRayleighNum (Set.Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici]; change Tendsto _ (𝓝[>] 0) (𝓝 (cascadedRayleighNum 0))
  rw [cascadedRayleighNum, ite_eq_left le_rfl]
  refine (tendsto_setIntegral_exp_neg_mul_zero (g := fun y u ↦ (y / u) * Real.exp (-y / u))
    (fun _ ↦ (continuousOn_const.div continuousOn_id fun _ h ↦ (Set.mem_Ioi.mp h).ne').mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div continuousOn_id fun _ h ↦ (Set.mem_Ioi.mp h).ne')))
    (fun y hy u hu ↦ ⟨mul_nonneg (div_pos (Set.mem_Ioi.mp hy) (Set.mem_Ioi.mp hu)).le
      (Real.exp_pos _).le, by simpa [neg_div] using mul_exp_neg_le_one (y / u)⟩)
    (fun u _ ↦ by
      have hc : Continuous fun y : ℝ ↦ y / u * Real.exp (-y / u) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : 0 < y := Set.mem_Ioi.mp hy
  rw [cascadedRayleighNum, ite_eq_right (not_le.mpr hy'), cascadedRayleighPDF_eq_integral hy',
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
    rw [sub_eq_add_neg, Real.exp_add, neg_div]; ring

private theorem continuousWithinAt_cascadedRayleighDen_zero :
    ContinuousWithinAt cascadedRayleighDen (Set.Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici]; change Tendsto _ (𝓝[>] 0) (𝓝 (cascadedRayleighDen 0))
  rw [cascadedRayleighDen, ite_eq_left le_rfl]
  refine (tendsto_setIntegral_exp_neg_mul_zero (g := fun y u ↦ 1 - Real.exp (-y / u))
    (fun _ ↦ continuousOn_const.sub (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun _ h ↦ (Set.mem_Ioi.mp h).ne')))
    (fun y hy u hu ↦ ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Set.mem_Ioi.mp hy).le)
        (Set.mem_Ioi.mp hu).le)), by linarith [Real.exp_pos (-y / u)]⟩)
    (fun u _ ↦ by
      have hc : Continuous fun y : ℝ ↦ 1 - Real.exp (-y / u) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [cascadedRayleighDen, ite_eq_right (not_le.mpr (Set.mem_Ioi.mp hy)),
    cascadedRayleighCDF_eq_integral (Set.mem_Ioi.mp hy)]

private theorem hasDerivAt_cascadedRayleighNum {y : ℝ} (hy : 0 < y) :
    HasDerivAt cascadedRayleighNum (2 * Real.besselK 0 (2 * Real.sqrt y) -
      2 * Real.sqrt y * Real.besselK 1 (2 * Real.sqrt y)) y := by
  have h0 := Real.hasDerivAt_besselK 0 (by positivity : 0 < 2 * Real.sqrt y)
  rw [zero_sub, zero_add, Real.besselK_neg_left] at h0
  have h0' : HasDerivAt (Real.besselK 0) (-Real.besselK 1 (2 * Real.sqrt y)) (2 * Real.sqrt y) :=
    h0.congr_deriv (by ring)
  have hm := (hasDerivAt_id' y).mul
    ((h0'.comp y ((Real.hasDerivAt_sqrt hy.ne').const_mul 2)).const_mul 2)
  have hdiv : y / Real.sqrt y = Real.sqrt y :=
    (div_eq_iff (Real.sqrt_pos.mpr hy).ne').mpr (Real.mul_self_sqrt hy.le).symm
  refine (hm.congr_deriv ?_).congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    rw [cascadedRayleighNum, ite_eq_right (not_le.mpr (Set.mem_Ioi.mp ht)),
      cascadedRayleighPDF_def]; rfl)
  dsimp [Function.comp]
  rw [show 1 * (2 * Real.besselK 0 (2 * Real.sqrt y)) + y * (2 * (-Real.besselK 1
      (2 * Real.sqrt y) * (2 * (1 / (2 * Real.sqrt y))))) = 2 * Real.besselK 0 (2 * Real.sqrt y) -
    2 * (y / Real.sqrt y) * Real.besselK 1 (2 * Real.sqrt y) by ring, hdiv]

private theorem hasDerivAt_cascadedRayleighDen {y : ℝ} (hy : 0 < y) :
    HasDerivAt cascadedRayleighDen (cascadedRayleighPDF y) y :=
  (hasDerivAt_cascadedRayleighCDF hy).congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact ite_eq_right (not_le.mpr (Set.mem_Ioi.mp ht)))

private def besselKLogDeriv0 (x : ℝ) : ℝ := x * Real.besselK 1 x / Real.besselK 0 x

private theorem hasDerivAt_besselKLogDeriv0 {x : ℝ} (hx : 0 < x) :
    HasDerivAt besselKLogDeriv0 ((besselKLogDeriv0 x ^ 2 - x ^ 2) / x) x := by
  have h0 := Real.hasDerivAt_besselK 0 hx; rw [zero_sub, zero_add, Real.besselK_neg_left] at h0
  have h1 : HasDerivAt (Real.besselK 1) (-Real.besselK 0 x - Real.besselK 1 x / x) x := by
    have hrec := Real.besselK_add_one_sub_besselK_sub_one 1 hx; rw [sub_self] at hrec
    have hK2 : Real.besselK (1 + 1) x = Real.besselK 0 x + 2 / x * Real.besselK 1 x := by linarith
    refine (Real.hasDerivAt_besselK 1 hx).congr_deriv ?_; rw [sub_self,
      hK2]; field_simp [hx.ne']; ring
  refine (((hasDerivAt_id' x).mul h1).div
    (h0.congr_deriv (show -(Real.besselK 1 x + Real.besselK 1 x) / 2 = -Real.besselK 1 x by ring))
    (Real.besselK_pos 0 hx).ne').congr_deriv ?_
  dsimp [besselKLogDeriv0]; field_simp [hx.ne', (Real.besselK_pos 0 hx).ne']; ring

private theorem besselK_zero_lt_besselK_one {x : ℝ} (hx : 0 < x) :
    Real.besselK 0 x < Real.besselK 1 x := by
  rw [Real.besselK_def, Real.besselK_def]
  refine setIntegral_Ioi_lt_of_lt (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hx)
    (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 1 hx) fun t ht ↦ ?_
  have ht' : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
  rw [zero_mul, Real.cosh_zero, mul_one, one_mul, Real.cosh_eq]
  exact lt_mul_of_one_lt_right (Real.exp_pos _)
    (by linarith [Real.add_one_lt_exp ht', Real.add_one_lt_exp (neg_ne_zero.mpr ht')])

private theorem strictMonoOn_besselKLogDeriv0 : StrictMonoOn besselKLogDeriv0 (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_besselKLogDeriv0 (Set.mem_Ioi.mp hx)).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx; have hx' : 0 < x := Set.mem_Ioi.mp hx
  rw [(hasDerivAt_besselKLogDeriv0 hx').deriv]
  have hlt : x < besselKLogDeriv0 x := by
    rw [besselKLogDeriv0, lt_div_iff₀ (Real.besselK_pos 0 hx')]
    exact mul_lt_mul_of_pos_left (besselK_zero_lt_besselK_one hx') hx'
  exact div_pos (by nlinarith) hx'

/-- For $W_{\mathrm{th}} > 0$, $\delta_{\mathrm{cas}}(W_{\mathrm{th}}, \Omega_0)$ is strictly
increasing in $\Omega_0 \in (0, \infty)$ (Section IV-D, Fig. 5). -/
theorem strictMonoOn_cascadedRayleighODO {WTh : ℝ} (hW : 0 < WTh) :
    StrictMonoOn (cascadedRayleighODO WTh) (Set.Ioi 0) := by
  let nd : ℝ → ℝ := fun y ↦
    2 * Real.besselK 0 (2 * Real.sqrt y) - 2 * Real.sqrt y * Real.besselK 1 (2 * Real.sqrt y)
  let ratio : ℝ → ℝ := fun y ↦ 1 - (1 / 2) * besselKLogDeriv0 (2 * Real.sqrt y)
  have hreq : ∀ y : ℝ, 0 < y → nd y / cascadedRayleighPDF y = ratio y := fun y hy ↦ by
    dsimp [nd, ratio, besselKLogDeriv0]; rw [cascadedRayleighPDF_def]
    field_simp [(Real.besselK_pos 0 (by positivity : 0 < 2 * Real.sqrt y)).ne']
  have hanti_r : StrictAntiOn ratio (Set.Ioi 0) := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
    have hy₁' : 0 < y₁ := Set.mem_Ioi.mp hy₁; have hy₂' : 0 < y₂ := Set.mem_Ioi.mp hy₂
    have hk := strictMonoOn_besselKLogDeriv0
      (Set.mem_Ioi.mpr (by positivity : 0 < 2 * Real.sqrt y₁))
      (Set.mem_Ioi.mpr (by positivity : 0 < 2 * Real.sqrt y₂))
      (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hy₁'.le hlt) (by norm_num))
    dsimp [ratio]; linarith
  have hcnd : ∀ b : ℝ, 0 < b → ContinuousOn cascadedRayleighNum (Set.Icc 0 b) ∧
      ContinuousOn cascadedRayleighDen (Set.Icc 0 b) := fun _ _ ↦
    ⟨fun _ ht ↦ (eq_or_lt_of_le ht.1).elim
      (fun h0 ↦ h0 ▸ continuousWithinAt_cascadedRayleighNum_zero.mono fun _ h ↦ h.1)
      fun hp ↦ (hasDerivAt_cascadedRayleighNum hp).continuousAt.continuousWithinAt,
     fun _ ht ↦ (eq_or_lt_of_le ht.1).elim
      (fun h0 ↦ h0 ▸ continuousWithinAt_cascadedRayleighDen_zero.mono fun _ h ↦ h.1)
      fun hp ↦ (hasDerivAt_cascadedRayleighDen hp).continuousAt.continuousWithinAt⟩
  have hanti_y : StrictAntiOn
      (fun y : ℝ ↦ cascadedRayleighNum y / cascadedRayleighDen y) (Set.Ioi 0) := by
    intro y₁ hy₁ y₂ hy₂ hy_lt
    have hy₁' : 0 < y₁ := Set.mem_Ioi.mp hy₁; have hy₂' : 0 < y₂ := Set.mem_Ioi.mp hy₂
    obtain ⟨c₁, hc₁, hcmv₁⟩ := exists_ratio_hasDerivAt_eq_ratio_slope cascadedRayleighNum nd hy₁'
      (hcnd y₁ hy₁').1 (fun _ ht ↦ hasDerivAt_cascadedRayleighNum ht.1) cascadedRayleighDen
      cascadedRayleighPDF (hcnd y₁ hy₁').2 (fun _ ht ↦ hasDerivAt_cascadedRayleighDen ht.1)
    obtain ⟨c₂, hc₂, hcmv₂⟩ := exists_ratio_hasDerivAt_eq_ratio_slope cascadedRayleighNum nd hy_lt
      ((hcnd y₂ hy₂').1.mono (Set.Icc_subset_Icc_left hy₁'.le))
      (fun _ ht ↦ hasDerivAt_cascadedRayleighNum (lt_trans hy₁' ht.1)) cascadedRayleighDen
      cascadedRayleighPDF ((hcnd y₂ hy₂').2.mono (Set.Icc_subset_Icc_left hy₁'.le))
      (fun _ ht ↦ hasDerivAt_cascadedRayleighDen (lt_trans hy₁' ht.1))
    have hd : ∀ {z : ℝ}, 0 < z → 0 < cascadedRayleighDen z := fun {z} hz ↦ by
      rw [cascadedRayleighDen, ite_eq_right (not_le.mpr hz)]; exact cascadedRayleighCDF_pos hz
    have hdd : 0 < cascadedRayleighDen y₂ - cascadedRayleighDen y₁ := by
      rw [cascadedRayleighDen, cascadedRayleighDen, ite_eq_right (not_le.mpr hy₂'),
        ite_eq_right (not_le.mpr hy₁'),
          sub_pos]; exact strictMonoOn_cascadedRayleighCDF hy₁' hy₂' hy_lt
    have hs₁ : cascadedRayleighNum y₁ / cascadedRayleighDen y₁ = ratio c₁ := by
      rw [show cascadedRayleighNum 0 = 0 from ite_eq_left le_rfl,
        show cascadedRayleighDen 0 = 0 from ite_eq_left le_rfl, sub_zero, sub_zero] at hcmv₁
      rw [← hreq c₁ hc₁.1, div_eq_div_iff (hd hy₁').ne' (cascadedRayleighPDF_pos hc₁.1).ne',
        mul_comm (nd c₁)]; exact hcmv₁.symm
    have hs₂ : (cascadedRayleighNum y₂ - cascadedRayleighNum y₁) /
        (cascadedRayleighDen y₂ - cascadedRayleighDen y₁) = ratio c₂ := by
      rw [← hreq c₂ (lt_trans hy₁' hc₂.1), div_eq_div_iff hdd.ne'
        (cascadedRayleighPDF_pos (lt_trans hy₁' hc₂.1)).ne', mul_comm (nd c₂)]; exact hcmv₂.symm
    have hlt := hanti_r hc₁.1 (lt_trans hy₁' hc₂.1) (lt_trans hc₁.2 hc₂.1)
    rw [← hs₁, ← hs₂, div_lt_div_iff₀ hdd (hd hy₁')] at hlt
    exact (div_lt_div_iff₀ (hd hy₂') (hd hy₁')).mpr (by linarith)
  intro Ω₁ hΩ₁ Ω₂ hΩ₂ hΩ_lt
  have hΩ₁' : 0 < Ω₁ := Set.mem_Ioi.mp hΩ₁; have hΩ₂' : 0 < Ω₂ := Set.mem_Ioi.mp hΩ₂
  have hmain := hanti_y (div_pos hW hΩ₂') (div_pos hW hΩ₁') (div_lt_div_of_pos_left hW hΩ₁' hΩ_lt)
  have heq : ∀ Ω : ℝ, 0 < Ω → cascadedRayleighODO WTh Ω =
      cascadedRayleighNum (WTh / Ω) / cascadedRayleighDen (WTh / Ω) := fun Ω hΩ ↦ by
    have hy : 0 < WTh / Ω := div_pos hW hΩ
    rw [cascadedRayleighNum, ite_eq_right (not_le.mpr hy), cascadedRayleighDen,
      ite_eq_right (not_le.mpr hy), cascadedRayleighODO_def, cascadedRayleighPDF_def,
      cascadedRayleighCDF_def]; ring
  rwa [heq Ω₁ hΩ₁', heq Ω₂ hΩ₂']

private theorem tendsto_div_atTop_nhdsGT_zero {WTh : ℝ} (hW : 0 < WTh) :
    Tendsto (fun Ω₀ : ℝ ↦ WTh / Ω₀) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨(tendsto_const_nhds (x := WTh)).div_atTop tendsto_id,
    by filter_upwards [eventually_gt_atTop (0 : ℝ)] with _ hΩ₀; exact div_pos hW hΩ₀⟩

private theorem tendsto_neg_log_nhdsGT_zero : Tendsto (fun y : ℝ ↦ -Real.log y) (𝓝[>] 0) atTop :=
  Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

private theorem abs_cascadedRayleighPDF_sub_neg_log_le {y : ℝ} (hy : 0 < y) (hy1 : y < 1) :
    |cascadedRayleighPDF y - (-Real.log y)| ≤ 4 := by
  rw [cascadedRayleighPDF_eq_integral hy]
  let f : ℝ → ℝ := fun u ↦ (1 / u) * Real.exp (-u - y / u)
  have hf := integrableOn_inv_mul_exp_neg_sub_div hy
  have hf_iy := hf.mono_set (Set.Ioi_subset_Ioi hy.le)
  have hf_y1 := hf_iy.mono_set (fun _ h ↦ h.1 : Set.Ioc y 1 ⊆ Set.Ioi y)
  have hexp : ∀ u, Real.exp (-u - y / u) = Real.exp (-u) * Real.exp (-y / u) := fun u ↦ by
    rw [← Real.exp_add]; congr 1; ring
  have hsplit : ∫ u in Set.Ioi (0 : ℝ), f u =
      (∫ u in Set.Ioc 0 y, f u) + ((∫ u in Set.Ioc y 1, f u) + ∫ u in Set.Ioi 1, f u) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hy.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hf.mono_set fun _ h ↦ h.1) hf_iy, ← Set.Ioc_union_Ioi_eq_Ioi hy1.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hf_y1
        (hf_iy.mono_set (Set.Ioi_subset_Ioi hy1.le))]
  have hI1_0 : 0 ≤ ∫ u in Set.Ioc 0 y, f u := setIntegral_nonneg measurableSet_Ioc fun u hu ↦
    mul_nonneg (one_div_nonneg.mpr hu.1.le) (Real.exp_pos _).le
  have hI1_1 : ∫ u in Set.Ioc 0 y, f u ≤ 1 := by
    rw [show (1 : ℝ) = ∫ _ in Set.Ioc 0 y, (1 / y : ℝ) by rw [← intervalIntegral.integral_of_le
      hy.le, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one_div_cancel hy.ne']]
    refine setIntegral_mono_on (hf.mono_set fun _ h ↦ h.1)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu ↦ ?_
    rw [show f u = (1 / y) * (Real.exp (-u) * ((y / u) * Real.exp (-y / u))) by
      dsimp [f]; rw [hexp]; field_simp [hy.ne', hu.1.ne']]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith [hu.1]))
      (by simpa [neg_div] using mul_exp_neg_le_one (y / u))
      (mul_nonneg (div_pos hy hu.1).le (Real.exp_pos _).le) zero_le_one)
      (one_div_nonneg.mpr hy.le)).trans_eq (by ring)
  have hI3_0 : 0 ≤ ∫ u in Set.Ioi 1, f u := setIntegral_nonneg measurableSet_Ioi fun u hu ↦
    mul_nonneg (one_div_nonneg.mpr (by linarith [Set.mem_Ioi.mp hu])) (Real.exp_pos _).le
  have hI3_1 : ∫ u in Set.Ioi 1, f u ≤ 1 := by
    have hle1 : ∫ u in Set.Ioi (1 : ℝ), f u ≤ ∫ u in Set.Ioi (1 : ℝ), Real.exp (-u) := by
      refine setIntegral_mono_on (hf_iy.mono_set (Set.Ioi_subset_Ioi hy1.le))
        (integrableOn_exp_neg_Ioi 1) measurableSet_Ioi fun u hu ↦ ?_
      have hu' : 1 < u := Set.mem_Ioi.mp hu
      have he : Real.exp (-y / u) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy.le) (by linarith))
      rw [show f u = (1 / u * Real.exp (-y / u)) * Real.exp (-u) by dsimp [f]; rw [hexp]; ring]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul ((div_le_one (by linarith)).mpr hu'.le) he
        (Real.exp_pos _).le zero_le_one) (Real.exp_pos _).le).trans_eq (by ring)
    rw [integral_exp_neg_Ioi 1] at hle1; exact hle1.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hpos : ∀ u ∈ Set.uIcc y 1, 0 < u := fun u hu ↦
    lt_of_lt_of_le hy ((Set.mem_uIcc.mp hu).elim (fun h ↦ h.1) (fun h ↦ le_trans hy1.le h.1))
  have hI2 : |(∫ u in Set.Ioc y 1, f u) - (-Real.log y)| ≤ 2 := by
    have hii : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume y 1 :=
      (continuousOn_id.inv₀ fun u hu ↦ (hpos u hu).ne').intervalIntegrable
    have hfii : IntervalIntegrable f volume y 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hy1.le).mpr hf_y1
    have hrii : IntervalIntegrable (fun u : ℝ ↦ 1 + y / u ^ 2) volume y 1 :=
      (continuousOn_const.add (continuousOn_const.div (continuousOn_id.pow 2)
        fun u hu ↦ pow_ne_zero 2 (hpos u hu).ne')).intervalIntegrable
    rw [← intervalIntegral.integral_of_le hy1.le, show -Real.log y = ∫ u in y..1, u⁻¹ by
      rw [integral_inv_of_pos hy zero_lt_one, one_div, Real.log_inv],
        ← intervalIntegral.integral_sub
      hfii hii]
    have hnorm : |∫ u in y..1, (f u - u⁻¹)| ≤ ∫ u in y..1, (1 + y / u ^ 2) := by
      refine (intervalIntegral.norm_integral_le_integral_norm hy1.le).trans
        (intervalIntegral.integral_mono_on hy1.le (hfii.sub hii).norm hrii fun u hu ↦ ?_)
      have hu' : 0 < u := lt_of_lt_of_le hy hu.1
      have hge := Real.add_one_le_exp (-u - y / u)
      have hle : Real.exp (-u - y / u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [div_nonneg hy.le hu'.le])
      rw [Real.norm_eq_abs, show f u - u⁻¹ = u⁻¹ * (Real.exp (-u - y / u) - 1) by dsimp [f]; ring,
        abs_mul, abs_of_pos (inv_pos.mpr hu'), abs_of_nonpos (by linarith)]
      exact (mul_le_mul_of_nonneg_left (show -(Real.exp (-u - y / u) - 1) ≤ u + y / u by linarith)
        (inv_pos.mpr hu').le).trans_eq (by field_simp [hu'.ne'])
    have hd : ∀ u ∈ Set.uIcc y 1, HasDerivAt (fun t : ℝ ↦ t - y / t) (1 + y / u ^ 2) u :=
      fun u hu ↦ ((hasDerivAt_id' u).sub (((hasDerivAt_id' u).inv
        (hpos u hu).ne').const_mul y)).congr_deriv (by field_simp [(hpos u hu).ne']; ring)
    have hanti : ∫ u in y..1, (1 + y / u ^ 2) = 2 * (1 - y) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hrii]; field_simp [hy.ne']; ring
    linarith
  rw [show (∫ u in Set.Ioi (0 : ℝ), f u) - (-Real.log y) = (∫ u in Set.Ioc 0 y, f u) +
    (((∫ u in Set.Ioc y 1, f u) - (-Real.log y)) + ∫ u in Set.Ioi 1, f u) by rw [hsplit]; ring]
  exact abs_le.mpr ⟨by linarith [abs_le.mp hI2], by linarith [abs_le.mp hI2]⟩

private theorem tendsto_cascadedRayleighPDF_div_neg_log_nhdsGT_zero :
    Tendsto (fun y : ℝ ↦ cascadedRayleighPDF y / (-Real.log y)) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop tendsto_neg_log_nhdsGT_zero)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with
    y hy hy1
  have hy' : 0 < y := Set.mem_Ioi.mp hy; have hy1' : y < 1 := Set.mem_Iio.mp hy1
  have hl' : 0 < -Real.log y := neg_pos.mpr (Real.log_neg hy' hy1')
  rw [Real.norm_eq_abs, show cascadedRayleighPDF y / (-Real.log y) - 1 =
      (cascadedRayleighPDF y - (-Real.log y)) / (-Real.log y) by
    field_simp [(Real.log_neg hy' hy1').ne]; ring, abs_div, abs_of_pos hl']
  exact div_le_div_of_nonneg_right (abs_cascadedRayleighPDF_sub_neg_log_le hy' hy1') hl'.le

private def scaledTailKernel (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else 1 - Real.exp (-1 / s) - (1 / s) * Real.exp (-1 / s)

private theorem scaledTailKernel_bounds {s : ℝ} (hs : 0 < s) :
    0 ≤ scaledTailKernel s ∧ scaledTailKernel s ≤ 1 ∧ scaledTailKernel s ≤ s ^ (-2 : ℝ) := by
  rw [scaledTailKernel, ite_eq_right (not_le.mpr hs)]
  have h1 := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 / s)] :
    1 + 1 / s ≤ Real.exp (1 / s)) (Real.exp_pos (-1 / s)).le
  rw [← Real.exp_add, show 1 / s + -1 / s = 0 by ring, Real.exp_zero] at h1
  have h2 : 1 - 1 / s ≤ Real.exp (-1 / s) := by
    rw [neg_div]; linarith [Real.add_one_le_exp (-(1 / s))]
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 + 1 / s)
  have he : 0 ≤ (1 / s) * Real.exp (-1 / s) := by positivity
  rw [show s ^ (-2 : ℝ) = (1 / s) ^ 2 by rw [Real.rpow_neg hs.le, Real.rpow_two]; ring]
  exact ⟨by nlinarith, by linarith [Real.exp_pos (-1 / s)], by nlinarith⟩

private theorem continuousOn_scaledTailKernel :
    ContinuousOn scaledTailKernel (Set.Ioi (0 : ℝ)) := by
  have hne : ∀ s ∈ Set.Ioi (0 : ℝ), s ≠ 0 := fun _ hs ↦ (Set.mem_Ioi.mp hs).ne'
  have hexp : ContinuousOn (fun s : ℝ ↦ Real.exp (-1 / s)) (Set.Ioi (0 : ℝ)) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.div continuousOn_id hne)
  exact (((continuousOn_const (c := (1 : ℝ))).sub hexp).sub
    (((continuousOn_const (c := (1 : ℝ))).div continuousOn_id hne).mul hexp)).congr
    fun s hs ↦ by rw [scaledTailKernel, ite_eq_right (not_le.mpr (Set.mem_Ioi.mp hs))]; rfl

private theorem integrableOn_scaledTailKernel :
    IntegrableOn scaledTailKernel (Set.Ioi (0 : ℝ)) volume := by
  have h1 : IntegrableOn scaledTailKernel (Set.Ioc 0 1) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      ((continuousOn_scaledTailKernel.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hb := scaledTailKernel_bounds hs.1; rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2.1
  have h2 : IntegrableOn scaledTailKernel (Set.Ioi 1) volume := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).mono'
      ((continuousOn_scaledTailKernel.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hb := scaledTailKernel_bounds (lt_trans zero_lt_one (Set.mem_Ioi.mp hs))
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2.2
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; exact h1.union h2

private theorem integral_scaledTailKernel : ∫ s in Set.Ioi (0 : ℝ), scaledTailKernel s = 1 := by
  let G : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else s * (1 - Real.exp (-1 / s))
  have hG0 : ContinuousWithinAt G (Set.Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]; change Tendsto G (𝓝[>] 0) (𝓝 (G 0))
    rw [show G 0 = 0 from ite_eq_left le_rfl]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds) ?_ ?_ <;>
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : 0 < s := Set.mem_Ioi.mp hs
      rw [show G s = s * (1 - Real.exp (-1 / s)) from ite_eq_right (not_le.mpr hs')]
      first
      | exact mul_nonneg hs'.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hs'.le)))
      | exact mul_le_of_le_one_right hs'.le (by linarith [Real.exp_pos (-1 / s)])
  have hGd : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt G (scaledTailKernel s) s := fun s hs ↦ by
    have hs' : 0 < s := Set.mem_Ioi.mp hs
    have hinv : HasDerivAt (fun t : ℝ ↦ -1 / t) (1 / s ^ 2) s :=
      ((hasDerivAt_const s (-1 : ℝ)).div (hasDerivAt_id' s) hs'.ne').congr_deriv (by ring)
    refine (((hasDerivAt_id' s).mul (hinv.exp.const_sub 1)).congr_deriv ?_).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hs'] with t ht
          exact ite_eq_right (not_le.mpr (Set.mem_Ioi.mp ht)))
    rw [scaledTailKernel, ite_eq_right (not_le.mpr hs')]; field_simp [hs'.ne']; ring
  have hGtop : Tendsto G atTop (𝓝 1) := by
    have hlow : Tendsto (fun s : ℝ ↦ (1 + 1 / s)⁻¹) atTop (𝓝 1) := by
      simpa [one_div] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero).inv₀ (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_ <;>
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      rw [show G s = s * (1 - Real.exp (-1 / s)) from ite_eq_right (not_le.mpr hs)]
      first
      | have h1 : Real.exp (-1 / s) ≤ (1 + 1 / s)⁻¹ := by
          rw [show -1 / s = -(1 / s) by ring, Real.exp_neg]
          exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
            (by linarith [Real.add_one_le_exp (1 / s)])
        rw [show (1 + 1 / s)⁻¹ = s * (1 - (1 + 1 / s)⁻¹) by
          field_simp [hs.ne', (by positivity : 1 + 1 / s ≠ 0)]; ring]
        exact mul_le_mul_of_nonneg_left (by linarith) hs.le
      | have h1 : 1 - 1 / s ≤ Real.exp (-1 / s) := by
          rw [neg_div]; linarith [Real.add_one_le_exp (-(1 / s))]
        exact (mul_le_mul_of_nonneg_left (by linarith) hs.le).trans_eq (mul_one_div_cancel hs.ne')
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hG0 hGd integrableOn_scaledTailKernel hGtop,
    show G 0 = 0 from ite_eq_left le_rfl, sub_zero]

private theorem tendsto_cascadedRayleighCDF_div_sub_PDF_nhdsGT_zero :
    Tendsto (fun y : ℝ ↦ cascadedRayleighCDF y / y - cascadedRayleighPDF y) (𝓝[>] 0) (𝓝 1) := by
  have hlim : Tendsto (fun y : ℝ ↦ ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(y * s)) * scaledTailKernel s)
      (𝓝[>] 0) (𝓝 (∫ s in Set.Ioi (0 : ℝ), scaledTailKernel s)) := by
    refine tendsto_integral_filter_of_dominated_convergence scaledTailKernel
      (Eventually.of_forall fun y ↦ ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg).continuousOn.mul
        continuousOn_scaledTailKernel).aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [self_mem_nhdsWithin] with y hy
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          have hk0 : 0 ≤ scaledTailKernel s := (scaledTailKernel_bounds (Set.mem_Ioi.mp hs)).1
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hk0)]
          exact mul_le_of_le_one_left hk0 (Real.exp_le_one_iff.mpr
            (by nlinarith [Set.mem_Ioi.mp hy, Set.mem_Ioi.mp hs])))
      integrableOn_scaledTailKernel
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
          have hc : Continuous fun y : ℝ ↦ Real.exp (-(y * s)) * scaledTailKernel s := by
            fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  rw [integral_scaledTailKernel] at hlim; refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : 0 < y := Set.mem_Ioi.mp hy
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun u : ℝ ↦ Real.exp (-u) * scaledTailKernel (u / y)) 0 hy'
  rw [mul_zero, smul_eq_mul] at hcomp
  have hsub : cascadedRayleighCDF y / y - cascadedRayleighPDF y =
      (1 / y) * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * scaledTailKernel (u / y) := by
    rw [cascadedRayleighCDF_eq_integral hy', cascadedRayleighPDF_eq_integral hy', div_eq_mul_inv,
      mul_comm _ y⁻¹, ← one_div, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((integrableOn_cascadedCDF_integrand hy'.le).const_mul (1 / y))
        (integrableOn_inv_mul_exp_neg_sub_div hy')]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu' : 0 < u := Set.mem_Ioi.mp hu
    rw [scaledTailKernel, ite_eq_right (not_le.mpr (div_pos hu' hy')),
      show Real.exp (-u - y / u) = Real.exp (-u) * Real.exp (-y / u) by
        rw [← Real.exp_add]; congr 1; ring]
    field_simp [hy'.ne', hu'.ne']
  rw [hsub, ← hcomp, show (fun s : ℝ ↦ Real.exp (-(y * s)) * scaledTailKernel s) =
      (fun s : ℝ ↦ Real.exp (-(y * s)) * scaledTailKernel (y * s / y)) from by
    ext s; rw [mul_div_cancel_left₀ _ hy'.ne']]
  field_simp [hy'.ne']

private theorem tendsto_cascadedRayleighCDF_div_mul_neg_log :
    Tendsto (fun y : ℝ ↦ (cascadedRayleighCDF y / y) / (-Real.log y)) (𝓝[>] 0) (𝓝 1) := by
  have h := (tendsto_cascadedRayleighCDF_div_sub_PDF_nhdsGT_zero.div_atTop
    tendsto_neg_log_nhdsGT_zero).add tendsto_cascadedRayleighPDF_div_neg_log_nhdsGT_zero
  rw [zero_add] at h; refine h.congr' ?_
  filter_upwards [tendsto_neg_log_nhdsGT_zero.eventually_gt_atTop 0] with y hy
  field_simp [hy.ne']; ring

/-- For $W_{\mathrm{th}} > 0$, $\delta_{\mathrm{cas}}(W_{\mathrm{th}}, \Omega_0) \to 1$ as
$\Omega_0 \to \infty$ (Section IV-D). -/
theorem tendsto_cascadedRayleighODO_atTop {WTh : ℝ} (hW : 0 < WTh) :
    Tendsto (cascadedRayleighODO WTh) atTop (nhds 1) := by
  have hq := (tendsto_cascadedRayleighPDF_div_neg_log_nhdsGT_zero.div
    tendsto_cascadedRayleighCDF_div_mul_neg_log one_ne_zero).comp (tendsto_div_atTop_nhdsGT_zero hW)
  rw [div_one] at hq; refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop WTh] with Ω₀ hΩ₀
  have hΩ₀' : 0 < Ω₀ := lt_trans hW hΩ₀; have hy : 0 < WTh / Ω₀ := div_pos hW hΩ₀'
  have hl : Real.log (WTh / Ω₀) ≠ 0 := (Real.log_neg hy ((div_lt_one hΩ₀').mpr hΩ₀)).ne
  dsimp only [Function.comp_apply, Pi.div_apply]
  rw [cascadedRayleighODO_def, ← cascadedRayleighPDF_def, ← cascadedRayleighCDF_def]
  field_simp [hy.ne', (cascadedRayleighCDF_pos hy).ne', hl]

/-- For $W_{\mathrm{th}} > 0$,
$(1 - \delta_{\mathrm{cas}}(W_{\mathrm{th}}, \Omega_0)) \ln(\Omega_0 / W_{\mathrm{th}}) \to 1$
as $\Omega_0 \to \infty$ (Section IV-D). -/
theorem tendsto_one_sub_cascadedRayleighODO_mul_log_atTop {WTh : ℝ} (hW : 0 < WTh) :
    Tendsto (fun Ω₀ ↦ (1 - cascadedRayleighODO WTh Ω₀) * Real.log (Ω₀ / WTh))
      atTop (nhds 1) := by
  have hq := (tendsto_cascadedRayleighCDF_div_sub_PDF_nhdsGT_zero.div
    tendsto_cascadedRayleighCDF_div_mul_neg_log one_ne_zero).comp (tendsto_div_atTop_nhdsGT_zero hW)
  rw [div_one] at hq; refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop WTh] with Ω₀ hΩ₀
  have hΩ₀' : 0 < Ω₀ := lt_trans hW hΩ₀; have hy : 0 < WTh / Ω₀ := div_pos hW hΩ₀'
  have hl : Real.log (WTh / Ω₀) ≠ 0 := (Real.log_neg hy ((div_lt_one hΩ₀').mpr hΩ₀)).ne
  have hinv : Real.log (Ω₀ / WTh) = -Real.log (WTh / Ω₀) := by
    rw [show Ω₀ / WTh = (WTh / Ω₀)⁻¹ by field_simp [hW.ne', hΩ₀'.ne'], Real.log_inv]
  dsimp only [Function.comp_apply, Pi.div_apply]
  rw [cascadedRayleighODO_def, ← cascadedRayleighPDF_def, ← cascadedRayleighCDF_def, hinv]
  field_simp [hy.ne', hW.ne', hΩ₀'.ne', (cascadedRayleighCDF_pos hy).ne', hl]

/-- For $W_{\mathrm{th}} > 0$, $\delta_{\mathrm{cas}}(W_{\mathrm{th}}, \Omega_0) <
\delta_{\mathrm{Ray}}(W_{\mathrm{th}}, \Omega_0)$ for large $\Omega_0$
(Section IV-D, Abstract item (iii), Fig. 5). -/
theorem eventually_cascadedRayleighODO_lt_rayleighODO_atTop {WTh : ℝ} (hW : 0 < WTh) :
    ∀ᶠ Ω₀ in atTop, cascadedRayleighODO WTh Ω₀ < rayleighODO WTh Ω₀ := by
  have hlog : Tendsto (fun Ω₀ : ℝ ↦ (WTh / Ω₀) * Real.log (Ω₀ / WTh)) atTop (𝓝 0) :=
    ((by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
      Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0)).comp
      (tendsto_id.atTop_div_const hW)).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω₀ hΩ₀
      dsimp [Function.comp]; field_simp [hW.ne', hΩ₀.ne'])
  have hup : Tendsto (fun Ω₀ : ℝ ↦ (WTh / Ω₀) * (1 + WTh / Ω₀) * Real.log (Ω₀ / WTh))
      atTop (𝓝 0) := by
    have h1w : Tendsto (fun Ω₀ : ℝ ↦ 1 + WTh / Ω₀) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := WTh)).div_atTop tendsto_id)
    simpa using (hlog.mul h1w).congr (fun _ ↦ by ring)
  have hray_lim : Tendsto (fun Ω₀ ↦ (1 - rayleighODO WTh Ω₀) * Real.log (Ω₀ / WTh))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (by filter_upwards [eventually_ge_atTop WTh] with Ω₀ hΩ₀
          exact mul_nonneg (sub_pos.mpr (rayleighODO_lt_one hW (lt_of_lt_of_le hW hΩ₀))).le
            (Real.log_nonneg ((one_le_div hW).mpr hΩ₀))) ?_
    filter_upwards [eventually_ge_atTop WTh] with Ω₀ hΩ₀
    set y := WTh / Ω₀; have hy : 0 < y := div_pos hW (lt_of_lt_of_le hW hΩ₀)
    have h1s : 0 < 1 - Real.exp (-y) := by rw [sub_pos, Real.exp_lt_one_iff]; linarith
    have hnum : 1 - (1 + y) * Real.exp (-y) < y ^ 2 := by
      linarith [mul_lt_mul_of_pos_left
        (by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hy.ne')] : 1 - y < Real.exp (-y))
        (by linarith : 0 < 1 + y)]
    have hden : y / (1 + y) < 1 - Real.exp (-y) := by
      have hinv : Real.exp (-y) < (1 + y)⁻¹ := by
        rw [Real.exp_neg]; exact (inv_lt_inv₀ (Real.exp_pos y) (by linarith)).mpr
          (by simpa [add_comm] using Real.add_one_lt_exp hy.ne')
      have h1y : 1 - (1 + y)⁻¹ = y / (1 + y) := by field_simp [(by linarith : 1 + y ≠ 0)]; ring
      linarith
    have hsub : 1 - rayleighODO WTh Ω₀ < y * (1 + y) := by
      rw [show 1 - rayleighODO WTh Ω₀ = (1 - (1 + y) * Real.exp (-y)) / (1 - Real.exp (-y)) by
        rw [rayleighODO_def, show WTh / Ω₀ = y from rfl]; field_simp [h1s.ne']; ring]
      exact (div_lt_div₀ hnum hden.le (by positivity) (by positivity)).trans_eq
        (by field_simp [hy.ne', (by linarith : 1 + y ≠ 0)])
    exact mul_le_mul_of_nonneg_right hsub.le (Real.log_nonneg ((one_le_div hW).mpr hΩ₀))
  have hcas_gt := (tendsto_one_sub_cascadedRayleighODO_mul_log_atTop hW).eventually
    (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hray_lt := hray_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [eventually_gt_atTop WTh, hcas_gt, hray_lt] with Ω₀ hΩ₀ hcas hray
  linarith [lt_of_mul_lt_mul_right (lt_trans hray hcas) (Real.log_pos ((one_lt_div hW).mpr hΩ₀)).le]

/-- By Lemma 1, $10^{T(\Omega^{\mathrm{dB}}, \Omega_0^{\mathrm{dB}})} =
F_g(W_{\mathrm{th}} / \Omega_0)(\Omega_0 / \Omega)^{\delta_{\mathrm{cas}}}$ (Fig. 6). -/
theorem rpow_ten_linearApprox_cascadedRayleigh_eq {WTh Ω₀ Ω : ℝ}
    (hW : 0 < WTh) (hΩ₀ : 0 < Ω₀) (hΩ : 0 < Ω) :
    (10 : ℝ) ^ linearApprox (logOutageProbDB cascadedRayleighCDF WTh)
        (RadioPropagation.toDecibel Ω) (RadioPropagation.toDecibel Ω₀) =
      cascadedRayleighCDF (WTh / Ω₀) * (Ω₀ / Ω) ^ cascadedRayleighODO WTh Ω₀ := by
  have hy : 0 < WTh / Ω₀ := div_pos hW hΩ₀
  rw [rpow_ten_linearApprox_logOutageProbDB_eq_odoOutageApprox
    (hasDerivAt_cascadedRayleighCDF hy) hΩ₀ hΩ (cascadedRayleighCDF_pos hy),
    odoOutageApprox_def, operationalPowerOffset_def, operationalDiversityOrder_cascadedRayleigh_eq]

end Papers.arxiv_2405_09336

end
