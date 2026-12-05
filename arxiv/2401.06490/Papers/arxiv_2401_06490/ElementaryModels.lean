module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anis Allagui, Ahmed Elwakil, "Generalized
   Distribution Function of Relaxation Times with the Davidson-Cole Model as a Kernel",
   arXiv:2401.06490 (v1), https://arxiv.org/abs/2401.06490v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06490.IteratedLaplace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Beta

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Concentration

/-!
# Elementary DFRT Models: Constant Phase Element & Davidson–Cole

Formalizes Sections 3.1–3.2 (Eqs. (26)–(34)) of Allagui and Elwakil (`arXiv:2401.06490v1`):
1. **Constant phase element (Section 3.1, Eqs. (26)–(30))**: normalized CPE impedance
   $Q_c(s) = (s\tau_c)^{-\alpha}$, generalized DFRT
   $g_c(\tau) = \frac{\Gamma(p)}{\Gamma(\alpha)\Gamma(p-\alpha)} \tau_c^{-\alpha} \tau^{\alpha-1}$,
   positivity for $0 < \alpha < p$, Debye specialization $p = 1$ via Euler's reflection formula,
   generalized and Debye DFRT integral evaluations, dual distribution Laplace and iterated Laplace
   transforms, and two-stage Lerch uniqueness on $(0, \infty)$.
2. **Davidson–Cole model (Section 3.2, Eqs. (31)–(34))**: cutoff DFRT
   $g_\beta(\tau) = \frac{\Gamma(p)\tau_\beta^{-\beta}}{\Gamma(\beta)\Gamma(p-\beta)}
   \tau^{p-2} (\tau^{-1} - \tau_\beta^{-1})^{p-\beta-1}$ on $(0, \tau_\beta)$, nonnegativity,
   Debye specialization $p = 1$, generalized DFRT reconstruction of
   $Q_\beta(s) = (1 + s\tau_\beta)^{-\beta}$, dual distribution Laplace and iterated Laplace
   transforms via the Davidson–Cole time-domain response, and weak convergence to the Dirac mass
   $\delta(\tau - \tau_\beta)$ as $p \to \beta^+$.

## Main declarations

- `Papers.arxiv_2401_06490.cpeNormalized`, `tendsto_coleColeNormalized_div_cpeNormalized`,
  `cpeDfrt`, `cpeDfrt_pos`, `cpeDfrt_one`, `genDfrtTransform_cpeDfrt`, `debyeDfrtNormalized_cpeDfrt`
- `Papers.arxiv_2401_06490.realLaplaceTransform_dualDistribution_cpeDfrt`,
  `iteratedLaplace_cpeDfrt_eq`, `dualDistribution_cpeDfrt_eq_of_laplace_eq`,
  `cpeDfrt_eq_of_iteratedLaplace_eq`
- `Papers.arxiv_2401_06490.dcDfrt`, `dcDfrt_pos`, `dcDfrt_nonneg`, `dcDfrt_one`,
  `genDfrtTransform_dcDfrt`, `debyeDfrtNormalized_dcDfrt`,
  `realLaplaceTransform_dualDistribution_dcDfrt`, `iteratedLaplace_dcDfrt_eq`
- `Papers.arxiv_2401_06490.dcDfrtMeasure`, `isProbabilityMeasure_dcDfrtMeasure`,
  `dcDfrtProbMeasure`, `tendsto_dcDfrtProbMeasure_dirac`, `tendsto_integral_dcDfrt_mul`

## Source correspondence

- `man-v0.tex`: Section 3.1, Eqs. (26)–(30) (`eq:CPE`,
  `eq:gctau`); Section 3.2, Eqs. (31)–(34) (`eq:31`, `eq:gbeta`).

## Formalization Notes

- None for Sections 3.1–3.2 (Eq. (32) implicitly assumes $\tau > 0$ on the DFRT domain and
  $\beta < p$ for an integrable density prior to the $p \to \beta^+$ Dirac limit in Eq. (34)).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology ENNReal

namespace Papers.arxiv_2401_06490

/-! ### 1. Constant Phase Element (Section 3.1, Eqs. (26)–(30)) -/

/-- Normalized constant phase element (CPE) impedance $Q_c(s) = (s\tau_c)^{-\alpha}$, Eq. (26). -/
def cpeNormalized (τc α s : ℝ) : ℝ :=
  (s * τc) ^ (-α)

lemma cpeNormalized_def (τc α : ℝ) :
    cpeNormalized τc α = fun s ↦ (s * τc) ^ (-α) := by rfl

@[simp]
lemma cpeNormalized_apply (τc α s : ℝ) :
    cpeNormalized τc α s = (s * τc) ^ (-α) := by rfl

/-- High-frequency asymptotics connecting the Cole–Cole model (`coleColeNormalized`) to the CPE
model (`cpeNormalized`) when $s\tau_c \gg 1$, Section 3.1. -/
theorem tendsto_coleColeNormalized_div_cpeNormalized {τc α : ℝ} (hα : 0 < α) (hτc : 0 < τc) :
    Tendsto (fun s : ℝ ↦ coleColeNormalized τc α s / cpeNormalized τc α s) atTop (𝓝 1) := by
  have hmul : Tendsto (fun s : ℝ ↦ s * τc) atTop atTop :=
    Filter.Tendsto.atTop_mul_const hτc tendsto_id
  have hrpow : Tendsto (fun s : ℝ ↦ (s * τc) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp hmul
  have hinv : Tendsto (fun s : ℝ ↦ ((s * τc) ^ α)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hrpow
  have hlim : Tendsto (fun s : ℝ ↦ (1 + ((s * τc) ^ α)⁻¹)⁻¹) atTop (𝓝 (1 + 0)⁻¹) :=
    (tendsto_const_nhds.add hinv).inv₀ (by norm_num)
  rw [add_zero, inv_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hsτ : 0 < s * τc := mul_pos hs hτc
  have hpow : 0 < (s * τc) ^ α := Real.rpow_pos_of_pos hsτ α
  rw [coleColeNormalized_apply, cpeNormalized_apply, Real.rpow_neg hsτ.le]
  field_simp [hpow.ne']; ring

/-- Generalized DFRT of the constant phase element, Eq. (27):
$g_c(\tau) = \frac{\Gamma(p)}{\Gamma(\alpha)\Gamma(p-\alpha)} \tau_c^{-\alpha} \tau^{\alpha-1}$.
-/
def cpeDfrt (τc α p τ : ℝ) : ℝ :=
  (Real.Gamma p / (Real.Gamma α * Real.Gamma (p - α))) * τc ^ (-α) * τ ^ (α - 1)

lemma cpeDfrt_def (τc α p : ℝ) :
    cpeDfrt τc α p =
      fun τ ↦ (Real.Gamma p / (Real.Gamma α * Real.Gamma (p - α))) * τc ^ (-α) * τ ^ (α - 1) := by
  rfl

@[simp]
lemma cpeDfrt_apply (τc α p τ : ℝ) :
    cpeDfrt τc α p τ =
      (Real.Gamma p / (Real.Gamma α * Real.Gamma (p - α))) * τc ^ (-α) * τ ^ (α - 1) := by rfl

/-- Strict positivity of `cpeDfrt` on $(0, \infty)$ whenever $0 < \alpha < p$ and $\tau_c > 0$. -/
theorem cpeDfrt_pos {τc α p τ : ℝ} (hα : 0 < α) (hαp : α < p) (hτc : 0 < τc) (hτ : 0 < τ) :
    0 < cpeDfrt τc α p τ := by
  rw [cpeDfrt_apply]
  have hp : 0 < p := lt_trans hα hαp
  have hpa : 0 < p - α := sub_pos.mpr hαp
  exact mul_pos (mul_pos (div_pos (Real.Gamma_pos_of_pos hp)
    (mul_pos (Real.Gamma_pos_of_pos hα) (Real.Gamma_pos_of_pos hpa)))
    (Real.rpow_pos_of_pos hτc _)) (Real.rpow_pos_of_pos hτ _)

/-- Debye-kernel specialization $p = 1$ of `cpeDfrt` via Euler's reflection formula, Eq. (28):
$g_c(\tau) = \pi^{-1} \sin(\alpha\pi) \tau_c^{-\alpha} \tau^{\alpha-1}$. -/
theorem cpeDfrt_one {τc α τ : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    cpeDfrt τc α 1 τ = Real.pi⁻¹ * Real.sin (α * Real.pi) * τc ^ (-α) * τ ^ (α - 1) := by
  rw [cpeDfrt_apply, Real.Gamma_one]
  have hrefl : Real.Gamma α * Real.Gamma (1 - α) = Real.pi / Real.sin (Real.pi * α) :=
    Real.Gamma_mul_Gamma_one_sub α
  have hsin : Real.sin (Real.pi * α) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα)
      (mul_lt_of_lt_one_right Real.pi_pos hα1)).ne'
  rw [hrefl, mul_comm Real.pi α]
  field_simp [hsin, Real.pi_pos.ne']

/-- Integrability of the generalized DFRT integrand for the CPE model on $(0, \infty)$. -/
theorem integrableOn_cpeDfrt_div {τc α p s : ℝ} (hα : 0 < α) (hαp : α < p) (hs : 0 < s) :
    IntegrableOn (fun τ : ℝ ↦ cpeDfrt τc α p τ / (1 + s * τ) ^ p) (Ioi 0) := by
  have hpa : 0 < p - α := sub_pos.mpr hαp
  have hbeta := TauCeti.integrableOn_rpow_mul_one_add_rpow hα hpa
  have hcomp : IntegrableOn (fun τ : ℝ ↦ (s * τ) ^ (α - 1) * (1 + s * τ) ^ (-(α + (p - α))))
      (Ioi 0) :=
    (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ u ^ (α - 1) * (1 + u) ^ (-(α + (p - α)))) 0 hs).mpr
      (by simpa only [mul_zero] using hbeta)
  let C : ℝ := (Real.Gamma p / (Real.Gamma α * Real.Gamma (p - α))) * τc ^ (-α) * s ^ (-(α - 1))
  have hbase : IntegrableOn
      (fun τ : ℝ ↦ C * ((s * τ) ^ (α - 1) * (1 + s * τ) ^ (-(α + (p - α))))) (Ioi 0) :=
    hcomp.const_mul C
  refine hbase.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioi
  have hτ0 : 0 < τ := hτ
  have h1sτ : 0 < 1 + s * τ := by positivity
  dsimp only [C]
  rw [cpeDfrt_apply, Real.mul_rpow hs.le hτ0.le, Real.rpow_neg h1sτ.le, add_sub_cancel,
    div_eq_mul_inv]
  have hs_cancel : s ^ (-(α - 1)) * s ^ (α - 1) = 1 := by
    rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]
  calc
    (Real.Gamma p / (Real.Gamma α * Real.Gamma (p - α))) * τc ^ (-α) * s ^ (-(α - 1)) *
        (s ^ (α - 1) * τ ^ (α - 1) * ((1 + s * τ) ^ p)⁻¹)
        = (Real.Gamma p / (Real.Gamma α * Real.Gamma (p - α))) * τc ^ (-α) *
            (s ^ (-(α - 1)) * s ^ (α - 1)) * τ ^ (α - 1) * ((1 + s * τ) ^ p)⁻¹ := by ring
    _ = (Real.Gamma p / (Real.Gamma α * Real.Gamma (p - α))) * τc ^ (-α) * τ ^ (α - 1) *
            ((1 + s * τ) ^ p)⁻¹ := by rw [hs_cancel, mul_one]

/-- Generalized DFRT reconstruction of the CPE impedance, Eq. (30):
$\int_0^\infty g_c(\tau) (1 + s\tau)^{-p}\,\mathrm{d}\tau = (s\tau_c)^{-\alpha}$. -/
theorem genDfrtTransform_cpeDfrt {τc α p s : ℝ} (hα : 0 < α) (hαp : α < p) (hτc : 0 < τc)
    (hs : 0 < s) :
    genDfrtTransform p (cpeDfrt τc α p) s = cpeNormalized τc α s := by
  have hpa : 0 < p - α := sub_pos.mpr hαp
  have hp : 0 < p := lt_trans hα hαp
  have hbeta := TauCeti.integral_rpow_mul_one_add_rpow hα hpa
  have hscale := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun u : ℝ ↦ u ^ (α - 1) * (1 + u) ^ (-(α + (p - α)))) 0 hs
  rw [mul_zero, smul_eq_mul] at hscale
  have hcore : (∫ τ in Ioi (0 : ℝ), τ ^ (α - 1) / (1 + s * τ) ^ p) =
      s ^ (-α) * ProbabilityTheory.beta α (p - α) := by
    have hcongr : (∫ τ in Ioi (0 : ℝ), τ ^ (α - 1) / (1 + s * τ) ^ p) =
        s ^ (-α) * (s * ∫ τ in Ioi (0 : ℝ),
          (s * τ) ^ (α - 1) * (1 + s * τ) ^ (-(α + (p - α)))) := by
      rw [← mul_assoc, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
      have hτ0 : 0 < τ := hτ
      have h1sτ : 0 < 1 + s * τ := by positivity
      rw [Real.mul_rpow hs.le hτ0.le, Real.rpow_neg h1sτ.le, add_sub_cancel, div_eq_mul_inv]
      have hs_pow : s ^ (-α) * s * s ^ (α - 1) = 1 := by
        calc
          s ^ (-α) * s * s ^ (α - 1) = s ^ (-α) * (s ^ (1 : ℝ) * s ^ (α - 1)) := by
            rw [Real.rpow_one]; ring
          _ = s ^ (-α) * s ^ (1 + (α - 1)) := by rw [← Real.rpow_add hs]
          _ = s ^ (-α) * s ^ α := by ring_nf
          _ = s ^ (-α + α) := by rw [← Real.rpow_add hs]
          _ = 1 := by rw [neg_add_cancel, Real.rpow_zero]
      calc
        τ ^ (α - 1) * ((1 + s * τ) ^ p)⁻¹
            = (s ^ (-α) * s * s ^ (α - 1)) * (τ ^ (α - 1) * ((1 + s * τ) ^ p)⁻¹) := by
              rw [hs_pow, one_mul]
        _ = s ^ (-α) * s * (s ^ (α - 1) * τ ^ (α - 1) * ((1 + s * τ) ^ p)⁻¹) := by ring
    rw [hcongr, hscale, hbeta]
  rw [genDfrtTransform_apply, cpeNormalized_apply]
  have hpull : (∫ τ in Ioi (0 : ℝ), cpeDfrt τc α p τ / (1 + s * τ) ^ p) =
      (Real.Gamma p / (Real.Gamma α * Real.Gamma (p - α)) * τc ^ (-α)) *
        ∫ τ in Ioi (0 : ℝ), τ ^ (α - 1) / (1 + s * τ) ^ p := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    rw [cpeDfrt_apply]; ring
  rw [hpull, hcore, ProbabilityTheory.beta, add_sub_cancel]
  have hGne : Real.Gamma α * Real.Gamma (p - α) ≠ 0 :=
    mul_ne_zero (Real.Gamma_pos_of_pos hα).ne' (Real.Gamma_pos_of_pos hpa).ne'
  have hpne : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  rw [Real.mul_rpow hs.le hτc.le, Real.rpow_neg hs.le, Real.rpow_neg hτc.le,
    ← Real.rpow_neg hs.le, ← Real.rpow_neg hτc.le]
  field_simp [hGne, hpne]

/-- Standard Debye DFRT reconstruction of the CPE impedance ($p = 1$), Eq. (29). -/
theorem debyeDfrtNormalized_cpeDfrt {τc α s : ℝ} (hα : 0 < α) (hα1 : α < 1) (hτc : 0 < τc)
    (hs : 0 < s) :
    debyeDfrtNormalized (cpeDfrt τc α 1) s = cpeNormalized τc α s := by
  rw [← genDfrtTransform_one]
  exact genDfrtTransform_cpeDfrt hα hα1 hτc hs

/-- Closed form of `dualDistribution p (cpeDfrt τc α p)` on $(0, \infty)$:
$D_c(\lambda) = \frac{\Gamma(p)}{\Gamma(\alpha)\Gamma(p-\alpha)} \tau_c^{-\alpha}
\lambda^{p - \alpha - 1}$. -/
theorem dualDistribution_cpeDfrt {τc α p lam : ℝ} (hlam : 0 < lam) :
    dualDistribution p (cpeDfrt τc α p) lam =
      (Real.Gamma p / (Real.Gamma α * Real.Gamma (p - α))) * τc ^ (-α) * lam ^ (p - α - 1) := by
  rw [dualDistribution_apply, cpeDfrt_apply, Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le]
  have hpow : lam ^ (p - 2) * lam ^ (-(α - 1)) = lam ^ (p - α - 1) := by
    rw [← Real.rpow_add hlam]
    congr 1; ring
  calc
    lam ^ (p - 2) *
        ((Real.Gamma p / (Real.Gamma α * Real.Gamma (p - α))) * τc ^ (-α) * lam ^ (-(α - 1)))
        = (Real.Gamma p / (Real.Gamma α * Real.Gamma (p - α))) * τc ^ (-α) *
            (lam ^ (p - 2) * lam ^ (-(α - 1))) := by ring
    _ = (Real.Gamma p / (Real.Gamma α * Real.Gamma (p - α))) * τc ^ (-α) * lam ^ (p - α - 1) := by
        rw [hpow]

private lemma integrableOn_rpow_mul_exp_neg_mul {q a : ℝ} (hq : 0 < q) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x) * x ^ (q - 1)) (Ioi 0) := by
  have hGamma : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (q - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hq
  have hcomp : IntegrableOn (fun x : ℝ ↦ Real.exp (-(a * x)) * (a * x) ^ (q - 1)) (Ioi 0) :=
    (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (q - 1)) 0 ha).mpr
      (by simpa only [mul_zero] using hGamma)
  have hbase : IntegrableOn
      (fun x : ℝ ↦ a ^ (-(q - 1)) * (Real.exp (-(a * x)) * (a * x) ^ (q - 1))) (Ioi 0) :=
    hcomp.const_mul (a ^ (-(q - 1)))
  refine hbase.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : 0 < x := hx
  dsimp only
  rw [Real.mul_rpow ha.le hx0.le]
  have ha_cancel : a ^ (-(q - 1)) * a ^ (q - 1) = 1 := by
    rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
  calc
    a ^ (-(q - 1)) * (Real.exp (-(a * x)) * (a ^ (q - 1) * x ^ (q - 1)))
        = (a ^ (-(q - 1)) * a ^ (q - 1)) * (Real.exp (-(a * x)) * x ^ (q - 1)) := by ring
    _ = Real.exp (-a * x) * x ^ (q - 1) := by rw [ha_cancel, one_mul]; ring_nf

/-- Integrability of `exp (-x * lam) * dualDistribution p (cpeDfrt τc α p) lam` on $(0, \infty)$
for $x > 0$ and $\alpha < p$. -/
theorem integrableOn_exp_neg_mul_dualDistribution_cpeDfrt {τc α p x : ℝ} (hαp : α < p)
    (hx : 0 < x) :
    IntegrableOn (fun lam : ℝ ↦ Real.exp (-x * lam) * dualDistribution p (cpeDfrt τc α p) lam)
      (Ioi 0) := by
  let C : ℝ := (Real.Gamma p / (Real.Gamma α * Real.Gamma (p - α))) * τc ^ (-α)
  have hbase : IntegrableOn (fun lam : ℝ ↦ C * (Real.exp (-x * lam) * lam ^ (p - α - 1)))
      (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul (sub_pos.mpr hαp) hx).const_mul C
  refine hbase.congr_fun (fun lam hlam ↦ ?_) measurableSet_Ioi
  rw [dualDistribution_cpeDfrt hlam]
  dsimp only [C]; ring

/-- Laplace transform of the CPE dual distribution on $(0, \infty)$:
$\mathcal{L}[D_c](x) = \frac{\Gamma(p)}{\Gamma(\alpha)} \tau_c^{-\alpha} x^{\alpha - p}$. -/
theorem realLaplaceTransform_dualDistribution_cpeDfrt {τc α p x : ℝ} (hα : 0 < α) (hαp : α < p)
    (hx : 0 < x) :
    LaplaceTransform.realLaplaceTransform (dualDistribution p (cpeDfrt τc α p)) x =
      (Real.Gamma p / Real.Gamma α) * τc ^ (-α) * x ^ (α - p) := by
  have hpa : 0 < p - α := sub_pos.mpr hαp
  have hGα_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hGpa_ne : Real.Gamma (p - α) ≠ 0 := (Real.Gamma_pos_of_pos hpa).ne'
  have hlap := rpow_neg_eq_gamma_inv_laplace hpa hx
  have hint : (∫ lam in Ioi (0 : ℝ), Real.exp (-x * lam) * lam ^ (p - α - 1)) =
      Real.Gamma (p - α) * x ^ (α - p) := by
    have hcongr : (∫ lam in Ioi (0 : ℝ), Real.exp (-x * lam) * lam ^ (p - α - 1)) =
        ∫ lam in Ioi (0 : ℝ), lam ^ (p - α - 1) * Real.exp (-lam * x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_
      rw [mul_comm]; congr 2; ring
    rw [hcongr]
    have hmul := congrArg (fun z ↦ Real.Gamma (p - α) * z) hlap.symm
    rw [← mul_assoc, mul_inv_cancel₀ hGpa_ne, one_mul] at hmul
    rw [hmul, neg_sub]
  rw [LaplaceTransform.realLaplaceTransform_def]
  have hpull : (∫ lam in Ioi (0 : ℝ), Real.exp (-x * lam) *
      dualDistribution p (cpeDfrt τc α p) lam) =
      ((Real.Gamma p / (Real.Gamma α * Real.Gamma (p - α))) * τc ^ (-α)) *
        ∫ lam in Ioi (0 : ℝ), Real.exp (-x * lam) * lam ^ (p - α - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
    rw [dualDistribution_cpeDfrt hlam]; ring
  rw [hpull, hint]
  field_simp [hGα_ne, hGpa_ne]

/-- Iterated Laplace transform verification for the CPE model, Eqs. (23) and (30):
$\Gamma(p)^{-1} \mathcal{L}[x^{p-1} \mathcal{L}[D_c](x)](s) = Q_c(s)$. -/
theorem iteratedLaplace_cpeDfrt_eq {τc α p s : ℝ} (hα : 0 < α) (hαp : α < p) (hτc : 0 < τc)
    (hs : 0 < s) :
    (Real.Gamma p)⁻¹ * LaplaceTransform.realLaplaceTransform
      (fun x : ℝ ↦ x ^ (p - 1) *
        LaplaceTransform.realLaplaceTransform (dualDistribution p (cpeDfrt τc α p)) x) s =
      cpeNormalized τc α s := by
  have hp : 0 < p := lt_trans hα hαp
  have hp_ne : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  have hα_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hlap := rpow_neg_eq_gamma_inv_laplace hα hs
  have hint : (∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * x ^ (α - 1)) =
      Real.Gamma α * s ^ (-α) := by
    have hcongr : (∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * x ^ (α - 1)) =
        ∫ x in Ioi (0 : ℝ), x ^ (α - 1) * Real.exp (-x * s) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [mul_comm]; congr 2; ring
    rw [hcongr]
    have hmul := congrArg (fun z ↦ Real.Gamma α * z) hlap.symm
    rw [← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul] at hmul
    rw [hmul]
  rw [LaplaceTransform.realLaplaceTransform_def]
  have hpull : (∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * (x ^ (p - 1) *
      LaplaceTransform.realLaplaceTransform (dualDistribution p (cpeDfrt τc α p)) x)) =
      ((Real.Gamma p / Real.Gamma α) * τc ^ (-α)) *
        ∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * x ^ (α - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := hx
    rw [realLaplaceTransform_dualDistribution_cpeDfrt hα hαp hx0]
    have hpow : x ^ (p - 1) * x ^ (α - p) = x ^ (α - 1) := by
      rw [← Real.rpow_add hx0]
      congr 1; ring
    calc
      Real.exp (-s * x) * (x ^ (p - 1) * ((Real.Gamma p / Real.Gamma α) * τc ^ (-α) * x ^ (α - p)))
          = (Real.Gamma p / Real.Gamma α) * τc ^ (-α) *
              (Real.exp (-s * x) * (x ^ (p - 1) * x ^ (α - p))) := by ring
      _ = (Real.Gamma p / Real.Gamma α) * τc ^ (-α) * (Real.exp (-s * x) * x ^ (α - 1)) := by
          rw [hpow]
  rw [hpull, hint, cpeNormalized_apply, Real.mul_rpow hs.le hτc.le,
    Real.rpow_neg hs.le, Real.rpow_neg hτc.le, ← Real.rpow_neg hs.le, ← Real.rpow_neg hτc.le]
  field_simp [hp_ne, hα_ne]

/-- Lerch uniqueness for the CPE dual distribution and recovered DFRT from equality of Laplace
transforms on $[s_0, \infty)$. -/
theorem dualDistribution_cpeDfrt_eq_of_laplace_eq {τc α p s₀ : ℝ} (hαp : α < p)
    (hs₀ : 0 < s₀) {D : ℝ → ℝ} (hD_cont : ContinuousOn D (Ioi 0))
    (hD_int : IntegrableOn (fun lam : ℝ ↦ Real.exp (-(s₀ * lam)) * D lam) (Ioi 0))
    (hlap : ∀ x ≥ s₀, LaplaceTransform.realLaplaceTransform D x =
      LaplaceTransform.realLaplaceTransform (dualDistribution p (cpeDfrt τc α p)) x) :
    EqOn D (dualDistribution p (cpeDfrt τc α p)) (Ioi 0) ∧
      EqOn (recoverDfrt p D) (cpeDfrt τc α p) (Ioi 0) := by
  have hDc_cont : ContinuousOn (dualDistribution p (cpeDfrt τc α p)) (Ioi 0) := by
    have hcont : ContinuousOn
        (fun lam : ℝ ↦ (Real.Gamma p / (Real.Gamma α * Real.Gamma (p - α))) * τc ^ (-α) *
          lam ^ (p - α - 1)) (Ioi 0) :=
      continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id fun lam hlam ↦ Or.inl (ne_of_gt hlam))
    exact hcont.congr fun lam hlam ↦ dualDistribution_cpeDfrt hlam
  have hDc_int : IntegrableOn
      (fun lam : ℝ ↦ Real.exp (-(s₀ * lam)) * dualDistribution p (cpeDfrt τc α p) lam) (Ioi 0) := by
    refine (integrableOn_exp_neg_mul_dualDistribution_cpeDfrt (τc := τc) hαp hs₀).congr_fun
      (fun lam _ ↦ ?_) measurableSet_Ioi
    ring_nf
  have hDeq : EqOn D (dualDistribution p (cpeDfrt τc α p)) (Ioi 0) := by
    refine eq_of_laplace_eq_of_continuousOn hD_cont hDc_cont hD_int hDc_int fun x hx ↦ ?_
    have h := hlap x hx
    simp only [LaplaceTransform.realLaplaceTransform_def] at h
    refine (setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_).trans
      (h.trans (setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_)) <;> ring_nf
  refine ⟨hDeq, fun τ hτ ↦ ?_⟩
  have hτinv : 0 < τ⁻¹ := inv_pos.mpr hτ
  rw [recoverDfrt_apply, hDeq hτinv, ← recoverDfrt_apply,
    recoverDfrt_dualDistribution p (cpeDfrt τc α p) hτ]

private lemma continuousOn_realLaplaceTransform_of_continuousOn {D : ℝ → ℝ}
    (hD_cont : ContinuousOn D (Ioi 0))
    (hD_int : ∀ r > 0, IntegrableOn (fun lam : ℝ ↦ Real.exp (-(r * lam)) * D lam) (Ioi 0)) :
    ContinuousOn (LaplaceTransform.realLaplaceTransform D) (Ioi 0) := by
  intro x₀ hx₀
  have hx₀_pos : 0 < x₀ := hx₀
  have hr : 0 < x₀ / 2 := half_pos hx₀_pos
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let bound : ℝ → ℝ := fun lam ↦ ‖Real.exp (-((x₀ / 2) * lam)) * D lam‖
  have hbound : Integrable bound μ := (hD_int (x₀ / 2) hr).norm
  have hmeas_D : AEStronglyMeasurable D μ := hD_cont.aestronglyMeasurable measurableSet_Ioi
  have hcontAt : ContinuousAt (LaplaceTransform.realLaplaceTransform D) x₀ := by
    refine MeasureTheory.continuousAt_of_dominated (bound := bound) ?_ ?_ hbound ?_
    · refine Eventually.of_forall fun x ↦ ?_
      have hexp : Continuous fun lam : ℝ ↦ Real.exp (-x * lam) := by fun_prop
      exact (hexp.continuousOn.aestronglyMeasurable measurableSet_Ioi).mul hmeas_D
    · filter_upwards [eventually_gt_nhds (half_lt_self hx₀_pos)] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
      have hlam_nn : 0 ≤ lam := le_of_lt hlam
      have hle : Real.exp (-x * lam) ≤ Real.exp (-((x₀ / 2) * lam)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      dsimp only [bound]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam _
      exact (Continuous.continuousAt (by fun_prop : Continuous fun x : ℝ ↦
        Real.exp (-x * lam) * D lam))
  exact hcontAt.continuousWithinAt

/-- Two-stage Lerch uniqueness for the CPE DFRT from the iterated Laplace equation (Eqs. (23),
(24), (25), and (27)): any continuous $D$ on $(0, \infty)$ solving
$\Gamma(p)^{-1} \mathcal{L}[x^{p-1}\mathcal{L}[D](x)](s) = (s\tau_c)^{-\alpha}$ agrees with
`dualDistribution p (cpeDfrt τc α p)` on $(0, \infty)$, and $g(\tau) = \tau^{p-2}D(\tau^{-1})$
agrees with `cpeDfrt τc α p`. -/
theorem cpeDfrt_eq_of_iteratedLaplace_eq {τc α p s₁ : ℝ} (hα : 0 < α) (hαp : α < p)
    (hτc : 0 < τc) (hs₁ : 0 < s₁) {D : ℝ → ℝ} (hD_cont : ContinuousOn D (Ioi 0))
    (hD_int : ∀ r > 0, IntegrableOn (fun lam : ℝ ↦ Real.exp (-(r * lam)) * D lam) (Ioi 0))
    (hLD_int : IntegrableOn (fun x : ℝ ↦
      Real.exp (-(s₁ * x)) * (x ^ (p - 1) * LaplaceTransform.realLaplaceTransform D x)) (Ioi 0))
    (hiter : ∀ s ≥ s₁, (Real.Gamma p)⁻¹ * LaplaceTransform.realLaplaceTransform
      (fun x : ℝ ↦ x ^ (p - 1) * LaplaceTransform.realLaplaceTransform D x) s =
      cpeNormalized τc α s) :
    EqOn D (dualDistribution p (cpeDfrt τc α p)) (Ioi 0) ∧
      EqOn (recoverDfrt p D) (cpeDfrt τc α p) (Ioi 0) := by
  have hp : 0 < p := lt_trans hα hαp
  have hp_ne : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  let Dc := dualDistribution p (cpeDfrt τc α p)
  let f : ℝ → ℝ := fun x ↦ x ^ (p - 1) * LaplaceTransform.realLaplaceTransform D x
  let g : ℝ → ℝ := fun x ↦ x ^ (p - 1) * LaplaceTransform.realLaplaceTransform Dc x
  have hLD_cont : ContinuousOn (LaplaceTransform.realLaplaceTransform D) (Ioi 0) :=
    continuousOn_realLaplaceTransform_of_continuousOn hD_cont hD_int
  have hf_cont : ContinuousOn f (Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ne_of_gt hx)).mul hLD_cont
  have hg_cont : ContinuousOn g (Ioi 0) := by
    have h := (continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ne_of_gt hx)) :
      ContinuousOn (fun x : ℝ ↦ ((Real.Gamma p / Real.Gamma α) * τc ^ (-α)) * x ^ (α - 1))
        (Ioi 0))
    refine h.congr fun x hx ↦ ?_
    have hx0 : 0 < x := hx
    dsimp only [g, Dc]
    rw [realLaplaceTransform_dualDistribution_cpeDfrt hα hαp hx0]
    have hpow : x ^ (p - 1) * x ^ (α - p) = x ^ (α - 1) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    calc
      x ^ (p - 1) * ((Real.Gamma p / Real.Gamma α) * τc ^ (-α) * x ^ (α - p))
          = (Real.Gamma p / Real.Gamma α) * τc ^ (-α) * (x ^ (p - 1) * x ^ (α - p)) := by ring
      _ = (Real.Gamma p / Real.Gamma α) * τc ^ (-α) * x ^ (α - 1) := by rw [hpow]
  have hg_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-(s₁ * x)) * g x) (Ioi 0) := by
    have hbase : IntegrableOn
        (fun x : ℝ ↦ ((Real.Gamma p / Real.Gamma α) * τc ^ (-α)) *
          (Real.exp (-s₁ * x) * x ^ (α - 1))) (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul hα hs₁).const_mul _
    refine hbase.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hx0 : 0 < x := hx
    dsimp only [g, Dc]
    rw [realLaplaceTransform_dualDistribution_cpeDfrt hα hαp hx0]
    have hpow : x ^ (p - 1) * x ^ (α - p) = x ^ (α - 1) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    calc
      (Real.Gamma p / Real.Gamma α) * τc ^ (-α) * (Real.exp (-s₁ * x) * x ^ (α - 1))
          = Real.exp (-(s₁ * x)) *
              ((Real.Gamma p / Real.Gamma α) * τc ^ (-α) * (x ^ (p - 1) * x ^ (α - p))) := by
            rw [hpow, neg_mul]; ring
      _ = Real.exp (-(s₁ * x)) *
            (x ^ (p - 1) * ((Real.Gamma p / Real.Gamma α) * τc ^ (-α) * x ^ (α - p))) := by ring
  have hfg_eq : EqOn f g (Ioi 0) := by
    refine eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hLD_int hg_int fun s hs ↦ ?_
    have hs_pos : 0 < s := lt_of_lt_of_le hs₁ hs
    have hL := hiter s hs
    have hR := iteratedLaplace_cpeDfrt_eq hα hαp hτc hs_pos
    have heq : (Real.Gamma p)⁻¹ * LaplaceTransform.realLaplaceTransform f s =
        (Real.Gamma p)⁻¹ * LaplaceTransform.realLaplaceTransform g s := hL.trans hR.symm
    have hcancel := mul_left_cancel₀ (inv_ne_zero hp_ne) heq
    simp only [LaplaceTransform.realLaplaceTransform_def] at hcancel
    refine (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_).trans
      (hcancel.trans (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_)) <;> ring_nf
  refine dualDistribution_cpeDfrt_eq_of_laplace_eq hαp one_pos hD_cont (hD_int 1 one_pos)
    fun x hx ↦ ?_
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hfgx := hfg_eq hx0
  dsimp only [f, g, Dc] at hfgx
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos hx0 _).ne' hfgx

/-! ### 2. Davidson–Cole Model (Section 3.2, Eqs. (31)–(34)) -/

/-- Generalized DFRT of the Davidson–Cole model, Eq. (32):
$g_\beta(\tau) = \frac{\Gamma(p)\tau_\beta^{-\beta}}{\Gamma(\beta)\Gamma(p-\beta)}
\tau^{p-2} (\tau^{-1} - \tau_\beta^{-1})^{p-\beta-1}$ for $0 < \tau < \tau_\beta$, and $0$
otherwise. -/
def dcDfrt (τβ β p τ : ℝ) : ℝ :=
  if 0 < τ ∧ τ < τβ then
    (Real.Gamma p * τβ ^ (-β) / (Real.Gamma β * Real.Gamma (p - β))) *
      τ ^ (p - 2) * (τ⁻¹ - τβ⁻¹) ^ (p - β - 1)
  else 0

lemma dcDfrt_def (τβ β p : ℝ) :
    dcDfrt τβ β p = fun τ ↦
      if 0 < τ ∧ τ < τβ then
        (Real.Gamma p * τβ ^ (-β) / (Real.Gamma β * Real.Gamma (p - β))) *
          τ ^ (p - 2) * (τ⁻¹ - τβ⁻¹) ^ (p - β - 1)
      else 0 := by rfl

@[simp]
lemma dcDfrt_apply (τβ β p τ : ℝ) :
    dcDfrt τβ β p τ =
      if 0 < τ ∧ τ < τβ then
        (Real.Gamma p * τβ ^ (-β) / (Real.Gamma β * Real.Gamma (p - β))) *
          τ ^ (p - 2) * (τ⁻¹ - τβ⁻¹) ^ (p - β - 1)
      else 0 := by rfl

lemma dcDfrt_of_pos_lt {τβ β p τ : ℝ} (hτ : 0 < τ) (hτβ : τ < τβ) :
    dcDfrt τβ β p τ =
      (Real.Gamma p * τβ ^ (-β) / (Real.Gamma β * Real.Gamma (p - β))) *
        τ ^ (p - 2) * (τ⁻¹ - τβ⁻¹) ^ (p - β - 1) := by
  rw [dcDfrt_apply, ite_eq_left_iff.mpr fun h ↦ (h ⟨hτ, hτβ⟩).elim]

lemma dcDfrt_of_ge {τβ β p τ : ℝ} (hτ : τβ ≤ τ) :
    dcDfrt τβ β p τ = 0 := by
  rw [dcDfrt_apply, ite_eq_right_iff.mpr fun h ↦ (hτ.not_gt h.2).elim]

lemma dcDfrt_of_nonpos {τβ β p τ : ℝ} (hτ : τ ≤ 0) :
    dcDfrt τβ β p τ = 0 := by
  rw [dcDfrt_apply, ite_eq_right_iff.mpr fun h ↦ (hτ.not_gt h.1).elim]

/-- Strict positivity of `dcDfrt` on $(0, \tau_\beta)$ for $0 < \beta < p$. -/
theorem dcDfrt_pos {τβ β p τ : ℝ} (hβ : 0 < β) (hβp : β < p) (hτβ : 0 < τβ) (hτ : 0 < τ)
    (hτ_lt : τ < τβ) :
    0 < dcDfrt τβ β p τ := by
  rw [dcDfrt_of_pos_lt hτ hτ_lt]
  have hp : 0 < p := lt_trans hβ hβp
  have hpb : 0 < p - β := sub_pos.mpr hβp
  have hdiff : 0 < τ⁻¹ - τβ⁻¹ := sub_pos.mpr (inv_strictAnti₀ hτ hτ_lt)
  exact mul_pos (mul_pos (div_pos (mul_pos (Real.Gamma_pos_of_pos hp)
    (Real.rpow_pos_of_pos hτβ _))
    (mul_pos (Real.Gamma_pos_of_pos hβ) (Real.Gamma_pos_of_pos hpb)))
    (Real.rpow_pos_of_pos hτ _)) (Real.rpow_pos_of_pos hdiff _)

/-- Nonnegativity of `dcDfrt` on $\mathbb{R}$ for $0 < \beta < p$ and $\tau_\beta > 0$. -/
theorem dcDfrt_nonneg {τβ β p : ℝ} (hβ : 0 < β) (hβp : β < p) (hτβ : 0 < τβ) (τ : ℝ) :
    0 ≤ dcDfrt τβ β p τ := by
  by_cases hτ : 0 < τ ∧ τ < τβ
  · exact (dcDfrt_pos hβ hβp hτβ hτ.1 hτ.2).le
  · rw [dcDfrt_apply, ite_eq_right_iff.mpr fun h ↦ (hτ h).elim]

/-- Debye-kernel specialization $p = 1$ of `dcDfrt` via Euler's reflection formula, Eq. (33). -/
theorem dcDfrt_one {τβ β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (τ : ℝ) :
    dcDfrt τβ β 1 τ =
      if 0 < τ ∧ τ < τβ then
        (Real.sin (β * Real.pi) / Real.pi) * τβ ^ (-β) * τ⁻¹ * (τ⁻¹ - τβ⁻¹) ^ (-β)
      else 0 := by
  rw [dcDfrt_apply]
  split_ifs with hτ
  · have hrefl : Real.Gamma β * Real.Gamma (1 - β) = Real.pi / Real.sin (Real.pi * β) :=
      Real.Gamma_mul_Gamma_one_sub β
    have hsin : Real.sin (Real.pi * β) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hβ)
        (mul_lt_of_lt_one_right Real.pi_pos hβ1)).ne'
    rw [Real.Gamma_one, one_mul, hrefl, show (1 : ℝ) - 2 = -1 by norm_num,
      Real.rpow_neg_one, show (1 : ℝ) - β - 1 = -β by ring, mul_comm Real.pi β]
    field_simp [hsin, Real.pi_pos.ne']
  · rfl

/-- Closed form of `dualDistribution p (dcDfrt τβ β p)` on $(0, \infty)$ for $\tau_\beta > 0$:
supported on $(\tau_\beta^{-1}, \infty)$ with
$D_\beta(\lambda) = \frac{\Gamma(p)\tau_\beta^{-\beta}}{\Gamma(\beta)\Gamma(p-\beta)}
(\lambda - \tau_\beta^{-1})^{p - \beta - 1}$. -/
theorem dualDistribution_dcDfrt {τβ β p lam : ℝ} (hτβ : 0 < τβ) (hlam : 0 < lam) :
    dualDistribution p (dcDfrt τβ β p) lam =
      if τβ⁻¹ < lam then
        (Real.Gamma p * τβ ^ (-β) / (Real.Gamma β * Real.Gamma (p - β))) *
          (lam - τβ⁻¹) ^ (p - β - 1)
      else 0 := by
  rw [dualDistribution_apply, dcDfrt_apply]
  have hiff : (0 < lam⁻¹ ∧ lam⁻¹ < τβ) ↔ τβ⁻¹ < lam := by
    constructor
    · intro h
      simpa only [inv_inv] using inv_strictAnti₀ h.1 h.2
    · intro h
      refine ⟨inv_pos.mpr hlam, ?_⟩
      simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hτβ) h
  simp only [hiff]
  split_ifs with h
  · rw [Real.inv_rpow hlam.le, inv_inv]
    field_simp [(Real.rpow_pos_of_pos hlam _).ne']
  · simp

/-- Rescaling identity relating `dcDfrt` to Mathlib's Beta density `ProbabilityTheory.betaPDFReal`:
$\tau_\beta g_\beta(\tau_\beta u) = \mathrm{betaPDFReal}(\beta, p - \beta; u)$ for $\tau_\beta > 0$.
-/
theorem mul_dcDfrt_mul_eq_betaPDFReal {τβ β p : ℝ} (hτβ : 0 < τβ) (u : ℝ) :
    τβ * dcDfrt τβ β p (τβ * u) = ProbabilityTheory.betaPDFReal β (p - β) u := by
  rw [dcDfrt_apply, ProbabilityTheory.betaPDFReal]
  have hiff : (0 < τβ * u ∧ τβ * u < τβ) ↔ (0 < u ∧ u < 1) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨pos_of_mul_pos_right h1 hτβ.le, (mul_lt_iff_lt_one_right hτβ).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨mul_pos hτβ h1, (mul_lt_iff_lt_one_right hτβ).mpr h2⟩
  simp only [hiff]
  split_ifs with h
  · have hu : 0 < u := h.1
    have h1u : 0 < 1 - u := sub_pos.mpr h.2
    have hdiff : (τβ * u)⁻¹ - τβ⁻¹ = τβ⁻¹ * u⁻¹ * (1 - u) := by
      field_simp [hτβ.ne', hu.ne']
    have hpow1 : (τβ * u) ^ (p - 2) = τβ ^ (p - 2) * u ^ (p - 2) :=
      Real.mul_rpow hτβ.le hu.le
    have hpow2 : (τβ⁻¹ * u⁻¹ * (1 - u)) ^ (p - β - 1) =
        τβ ^ (-(p - β - 1)) * u ^ (-(p - β - 1)) * (1 - u) ^ (p - β - 1) := by
      rw [Real.mul_rpow (mul_nonneg (inv_nonneg.mpr hτβ.le) (inv_nonneg.mpr hu.le)) h1u.le,
        Real.mul_rpow (inv_nonneg.mpr hτβ.le) (inv_nonneg.mpr hu.le),
        Real.inv_rpow hτβ.le, ← Real.rpow_neg hτβ.le,
        Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]
    have hτpow : τβ * τβ ^ (-β) * τβ ^ (p - 2) * τβ ^ (-(p - β - 1)) = 1 := by
      calc
        τβ * τβ ^ (-β) * τβ ^ (p - 2) * τβ ^ (-(p - β - 1))
            = τβ ^ (1 : ℝ) * τβ ^ (-β) * τβ ^ (p - 2) * τβ ^ (-(p - β - 1)) := by
              rw [Real.rpow_one]
        _ = τβ ^ (1 + -β + (p - 2) + -(p - β - 1)) := by
              rw [Real.rpow_add hτβ, Real.rpow_add hτβ, Real.rpow_add hτβ]
        _ = 1 := by ring_nf; exact Real.rpow_zero τβ
    have hupow : u ^ (p - 2) * u ^ (-(p - β - 1)) = u ^ (β - 1) := by
      rw [← Real.rpow_add hu]
      congr 1; ring
    have hbeta : 1 / ProbabilityTheory.beta β (p - β) =
        Real.Gamma p / (Real.Gamma β * Real.Gamma (p - β)) := by
      rw [ProbabilityTheory.beta, add_sub_cancel, one_div_div]
    rw [hdiff, hpow1, hpow2, hbeta]
    calc
      τβ * ((Real.Gamma p * τβ ^ (-β) / (Real.Gamma β * Real.Gamma (p - β))) *
          (τβ ^ (p - 2) * u ^ (p - 2)) *
          (τβ ^ (-(p - β - 1)) * u ^ (-(p - β - 1)) * (1 - u) ^ (p - β - 1)))
          = (Real.Gamma p / (Real.Gamma β * Real.Gamma (p - β))) *
              (τβ * τβ ^ (-β) * τβ ^ (p - 2) * τβ ^ (-(p - β - 1))) *
              (u ^ (p - 2) * u ^ (-(p - β - 1))) * (1 - u) ^ (p - β - 1) := by ring
      _ = (Real.Gamma p / (Real.Gamma β * Real.Gamma (p - β))) * u ^ (β - 1) *
            (1 - u) ^ (p - β - 1) := by rw [hτpow, mul_one, hupow]
  · simp

/-- Substitution $\tau = \tau_\beta u$ reducing integration against `dcDfrt` to the unit-interval
Beta kernel on $(0, 1)$. -/
theorem integral_dcDfrt_mul_eq_beta {τβ β p : ℝ} (hτβ : 0 < τβ) (f : ℝ → ℝ) :
    (∫ τ in Ioi (0 : ℝ), dcDfrt τβ β p τ * f τ) =
      (ProbabilityTheory.beta β (p - β))⁻¹ *
        ∫ u in Ioo (0 : ℝ) 1, u ^ (β - 1) * (1 - u) ^ (p - β - 1) * f (τβ * u) := by
  have hscale := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun u : ℝ ↦ dcDfrt τβ β p u * f u) 0 hτβ
  rw [mul_zero, smul_eq_mul] at hscale
  rw [← hscale, ← integral_const_mul]
  have h1 : (∫ u in Ioi (0 : ℝ), τβ * (dcDfrt τβ β p (τβ * u) * f (τβ * u))) =
      ∫ u in Ioi (0 : ℝ), ProbabilityTheory.betaPDFReal β (p - β) u * f (τβ * u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [← mul_assoc, mul_dcDfrt_mul_eq_betaPDFReal hτβ u]
  have h2 : (∫ u in Ioi (0 : ℝ), ProbabilityTheory.betaPDFReal β (p - β) u * f (τβ * u)) =
      ∫ u in Ioo (0 : ℝ) 1,
        (ProbabilityTheory.beta β (p - β))⁻¹ *
          (u ^ (β - 1) * (1 - u) ^ (p - β - 1) * f (τβ * u)) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    congr 1
    ext u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hu, indicator_of_mem hu.1, ProbabilityTheory.betaPDFReal,
        ite_eq_left_iff.mpr (fun h ↦ (h ⟨hu.1, hu.2⟩).elim), one_div]
      ring
    · rw [indicator_of_notMem hu]
      by_cases hu0 : u ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hu0, ProbabilityTheory.betaPDFReal]
        split_ifs with h
        · exact (hu h).elim
        · rw [zero_mul]
      · rw [indicator_of_notMem hu0]
  rw [h1, h2, integral_const_mul]

/-- Total integral normalization $\int_0^\infty g_\beta(\tau)\,\mathrm{d}\tau = 1$. -/
theorem integral_dcDfrt_eq_one {τβ β p : ℝ} (hβ : 0 < β) (hβp : β < p) (hτβ : 0 < τβ) :
    (∫ τ in Ioi (0 : ℝ), dcDfrt τβ β p τ) = 1 := by
  have hpb : 0 < p - β := sub_pos.mpr hβp
  have hbne : ProbabilityTheory.beta β (p - β) ≠ 0 := (ProbabilityTheory.beta_pos hβ hpb).ne'
  have h := integral_dcDfrt_mul_eq_beta (p := p) (β := β) hτβ (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow hβ hpb, inv_mul_cancel₀ hbne] at h
  exact h

/-- Generalized DFRT reconstruction of the Davidson–Cole impedance, Eq. (31):
$\int_0^\infty g_\beta(\tau) (1 + s\tau)^{-p}\,\mathrm{d}\tau = (1 + s\tau_\beta)^{-\beta}$
for $0 < \beta < p$, $\tau_\beta > 0$, and $s \ge 0$. -/
theorem genDfrtTransform_dcDfrt {τβ β p s : ℝ} (hβ : 0 < β) (hβp : β < p) (hτβ : 0 < τβ)
    (hs : 0 ≤ s) :
    genDfrtTransform p (dcDfrt τβ β p) s = davidsonColeNormalized τβ β s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [genDfrtTransform_apply, davidsonColeNormalized_apply]
    simp only [zero_mul, add_zero, Real.one_rpow, div_one]
    exact integral_dcDfrt_eq_one hβ hβp hτβ
  · have hpb : 0 < p - β := sub_pos.mpr hβp
    have hp : 0 < p := lt_trans hβ hβp
    have hGne : Real.Gamma β * Real.Gamma (p - β) ≠ 0 :=
      mul_ne_zero (Real.Gamma_pos_of_pos hβ).ne' (Real.Gamma_pos_of_pos hpb).ne'
    have hpne : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
    let a : ℝ := s + τβ⁻¹
    have ha : 0 < a := add_pos hs_pos (inv_pos.mpr hτβ)
    rw [genDfrtTransform_eq_stieltjesTransformPos hs_pos (dcDfrt τβ β p),
      stieltjesTransformPos_apply, davidsonColeNormalized_apply]
    have hsupport : (∫ lam in Ioi (0 : ℝ), dualDistribution p (dcDfrt τβ β p) lam / (s + lam) ^ p) =
        (Real.Gamma p * τβ ^ (-β) / (Real.Gamma β * Real.Gamma (p - β))) *
          ∫ lam in Ioi τβ⁻¹, (lam - τβ⁻¹) ^ (p - β - 1) / (s + lam) ^ p := by
      rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi,
        ← integral_indicator measurableSet_Ioi]
      congr 1
      ext lam
      by_cases hlam : lam ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hlam, dualDistribution_dcDfrt hτβ hlam]
        by_cases hlam2 : τβ⁻¹ < lam
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hlam2).elim), indicator_of_mem hlam2]; ring
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hlam2 h).elim), indicator_of_notMem hlam2,
            zero_div]
      · rw [indicator_of_notMem hlam]
        have hnot : lam ∉ Ioi τβ⁻¹ := fun h ↦ hlam (lt_trans (inv_pos.mpr hτβ) h)
        rw [indicator_of_notMem hnot]
    have hshift : (∫ lam in Ioi τβ⁻¹, (lam - τβ⁻¹) ^ (p - β - 1) / (s + lam) ^ p) =
        ∫ mu in Ioi (0 : ℝ), mu ^ (p - β - 1) / (a + mu) ^ p := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_add_right_eq_self _ τβ⁻¹]
      congr 1
      ext mu
      by_cases hmu : 0 < mu
      · have hmem : mu + τβ⁻¹ ∈ Ioi τβ⁻¹ := lt_add_of_pos_left τβ⁻¹ hmu
        rw [indicator_of_mem hmem, indicator_of_mem hmu, add_sub_cancel_right]
        congr 2; dsimp only [a]; ring
      · have hnot : mu + τβ⁻¹ ∉ Ioi τβ⁻¹ := by simpa [mem_Ioi] using hmu
        rw [indicator_of_notMem hnot, indicator_of_notMem hmu]
    have hscale := MeasureTheory.integral_comp_mul_left_Ioi'
      (fun u : ℝ ↦ u ^ (p - β - 1) * (1 + u) ^ (-((p - β) + β))) 0 (inv_pos.mpr ha)
    rw [mul_zero, smul_eq_mul] at hscale
    have hbeta := TauCeti.integral_rpow_mul_one_add_rpow hpb hβ
    have hcore : (∫ mu in Ioi (0 : ℝ), mu ^ (p - β - 1) / (a + mu) ^ p) =
        a ^ (-β) * ProbabilityTheory.beta (p - β) β := by
      have hcongr : (∫ mu in Ioi (0 : ℝ), mu ^ (p - β - 1) / (a + mu) ^ p) =
          a ^ (-β) * (a⁻¹ * ∫ mu in Ioi (0 : ℝ),
            (a⁻¹ * mu) ^ (p - β - 1) * (1 + a⁻¹ * mu) ^ (-((p - β) + β))) := by
        rw [← mul_assoc, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun mu hmu ↦ ?_
        have hmu0 : 0 < mu := hmu
        have hamu : 0 < a + mu := add_pos ha hmu0
        have h1eq : 1 + a⁻¹ * mu = a⁻¹ * (a + mu) := by field_simp [ha.ne']
        have hainv_pow : a⁻¹ ^ (-p) = a ^ p := by
          rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, neg_neg]
        rw [Real.mul_rpow (inv_nonneg.mpr ha.le) hmu0.le, h1eq,
          Real.mul_rpow (inv_nonneg.mpr ha.le) hamu.le, sub_add_cancel,
          Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, hainv_pow,
          Real.rpow_neg hamu.le, div_eq_mul_inv]
        have hapow : a ^ (-β) * a ^ (-1 : ℝ) * a ^ (-(p - β - 1)) * a ^ p = 1 := by
          rw [← Real.rpow_add ha, ← Real.rpow_add ha, ← Real.rpow_add ha]
          ring_nf; exact Real.rpow_zero a
        calc
          mu ^ (p - β - 1) * ((a + mu) ^ p)⁻¹
              = (a ^ (-β) * a ^ (-1 : ℝ) * a ^ (-(p - β - 1)) * a ^ p) *
                  (mu ^ (p - β - 1) * ((a + mu) ^ p)⁻¹) := by rw [hapow, one_mul]
          _ = a ^ (-β) * a⁻¹ *
                ((a ^ (-(p - β - 1)) * mu ^ (p - β - 1)) * (a ^ p * ((a + mu) ^ p)⁻¹)) := by
                rw [Real.rpow_neg_one]; ring
      rw [hcongr, hscale, hbeta]
    rw [hsupport, hshift, hcore, ProbabilityTheory.beta, sub_add_cancel]
    have haτ : τβ ^ (-β) * a ^ (-β) = (1 + s * τβ) ^ (-β) := by
      rw [← Real.mul_rpow hτβ.le ha.le]
      congr 1; dsimp only [a]; field_simp [hτβ.ne']; ring
    calc
      Real.Gamma p * τβ ^ (-β) / (Real.Gamma β * Real.Gamma (p - β)) *
          (a ^ (-β) * (Real.Gamma (p - β) * Real.Gamma β / Real.Gamma p))
          = (Real.Gamma p / Real.Gamma p) *
              ((Real.Gamma β * Real.Gamma (p - β)) / (Real.Gamma β * Real.Gamma (p - β))) *
              (τβ ^ (-β) * a ^ (-β)) := by ring
      _ = (1 + s * τβ) ^ (-β) := by rw [div_self hpne, div_self hGne, mul_one, one_mul, haτ]

/-- Standard Debye DFRT reconstruction of the Davidson–Cole impedance ($p = 1$), Section 3.2. -/
theorem debyeDfrtNormalized_dcDfrt {τβ β s : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hτβ : 0 < τβ)
    (hs : 0 ≤ s) :
    debyeDfrtNormalized (dcDfrt τβ β 1) s = davidsonColeNormalized τβ β s := by
  rw [← genDfrtTransform_one]
  exact genDfrtTransform_dcDfrt hβ hβ1 hτβ hs

/-- Laplace transform of the Davidson–Cole dual distribution on $(0, \infty)$:
$\mathcal{L}[D_\beta](x) = \Gamma(p) x^{1 - p} z_{\mathrm{DC}}(x)$ for $x > 0$. -/
theorem realLaplaceTransform_dualDistribution_dcDfrt {τβ β p x : ℝ} (hβ : 0 < β) (hβp : β < p)
    (hτβ : 0 < τβ) (hx : 0 < x) :
    LaplaceTransform.realLaplaceTransform (dualDistribution p (dcDfrt τβ β p)) x =
      Real.Gamma p * x ^ (1 - p) * davidsonColeResponse τβ β x := by
  have hpb : 0 < p - β := sub_pos.mpr hβp
  have hGpb_ne : Real.Gamma (p - β) ≠ 0 := (Real.Gamma_pos_of_pos hpb).ne'
  have hlap := rpow_neg_eq_gamma_inv_laplace hpb hx
  have hgamma : (∫ mu in Ioi (0 : ℝ), Real.exp (-x * mu) * mu ^ (p - β - 1)) =
      Real.Gamma (p - β) * x ^ (β - p) := by
    have hcongr : (∫ mu in Ioi (0 : ℝ), Real.exp (-x * mu) * mu ^ (p - β - 1)) =
        ∫ mu in Ioi (0 : ℝ), mu ^ (p - β - 1) * Real.exp (-mu * x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun mu _ ↦ ?_
      rw [mul_comm]; congr 2; ring
    rw [hcongr]
    have hmul := congrArg (fun z ↦ Real.Gamma (p - β) * z) hlap.symm
    rw [← mul_assoc, mul_inv_cancel₀ hGpb_ne, one_mul] at hmul
    rw [hmul, neg_sub]
  rw [LaplaceTransform.realLaplaceTransform_def]
  have hsupport : (∫ lam in Ioi (0 : ℝ),
      Real.exp (-x * lam) * dualDistribution p (dcDfrt τβ β p) lam) =
      (Real.Gamma p * τβ ^ (-β) / (Real.Gamma β * Real.Gamma (p - β))) *
        ∫ lam in Ioi τβ⁻¹, Real.exp (-x * lam) * (lam - τβ⁻¹) ^ (p - β - 1) := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioi]
    congr 1
    ext lam
    by_cases hlam : lam ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hlam, dualDistribution_dcDfrt hτβ hlam]
      by_cases hlam2 : τβ⁻¹ < lam
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hlam2).elim), indicator_of_mem hlam2]; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hlam2 h).elim), indicator_of_notMem hlam2,
          mul_zero]
    · rw [indicator_of_notMem hlam]
      have hnot : lam ∉ Ioi τβ⁻¹ := fun h ↦ hlam (lt_trans (inv_pos.mpr hτβ) h)
      rw [indicator_of_notMem hnot]
  have hshift : (∫ lam in Ioi τβ⁻¹, Real.exp (-x * lam) * (lam - τβ⁻¹) ^ (p - β - 1)) =
      Real.exp (-x / τβ) * ∫ mu in Ioi (0 : ℝ), Real.exp (-x * mu) * mu ^ (p - β - 1) := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_add_right_eq_self _ τβ⁻¹]
    congr 1
    ext mu
    by_cases hmu : 0 < mu
    · have hmem : mu + τβ⁻¹ ∈ Ioi τβ⁻¹ := lt_add_of_pos_left τβ⁻¹ hmu
      rw [indicator_of_mem hmem, indicator_of_mem hmu, add_sub_cancel_right]
      have hexp : Real.exp (-x * (mu + τβ⁻¹)) = Real.exp (-x / τβ) * Real.exp (-x * mu) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp, mul_assoc]
    · have hnot : mu + τβ⁻¹ ∉ Ioi τβ⁻¹ := by simpa [mem_Ioi] using hmu
      rw [indicator_of_notMem hnot, indicator_of_notMem hmu]
  rw [hsupport, hshift, hgamma, davidsonColeResponse_eq_gamma_exp hβ]
  rw [show x / τβ = x * τβ⁻¹ from div_eq_mul_inv x τβ,
    Real.mul_rpow hx.le (inv_nonneg.mpr hτβ.le),
    Real.inv_rpow hτβ.le, ← Real.rpow_neg hτβ.le]
  have hxpow : x ^ (1 - p) * x ^ (β - 1) = x ^ (β - p) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have hτpow : τβ⁻¹ * τβ ^ (-(β - 1)) = τβ ^ (-β) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hτβ]; congr 1; ring
  calc
    Real.Gamma p * τβ ^ (-β) / (Real.Gamma β * Real.Gamma (p - β)) *
        (Real.exp (-x / τβ) * (Real.Gamma (p - β) * x ^ (β - p)))
        = Real.Gamma p * (Real.Gamma β)⁻¹ * (Real.Gamma (p - β) / Real.Gamma (p - β)) *
            τβ ^ (-β) * x ^ (β - p) * Real.exp (-x / τβ) := by ring
    _ = Real.Gamma p * (Real.Gamma β)⁻¹ * τβ ^ (-β) * x ^ (β - p) * Real.exp (-x / τβ) := by
        rw [div_self hGpb_ne, mul_one]
    _ = Real.Gamma p * x ^ (1 - p) *
          ((Real.Gamma β)⁻¹ * (τβ⁻¹ * τβ ^ (-(β - 1))) * x ^ (β - 1) * Real.exp (-x / τβ)) := by
        rw [← hxpow, ← hτpow]; ring
    _ = Real.Gamma p * x ^ (1 - p) *
          ((Real.Gamma β)⁻¹ * τβ⁻¹ * (x ^ (β - 1) * τβ ^ (-(β - 1))) *
            Real.exp (-x / τβ)) := by ring

/-- Iterated Laplace transform verification for the Davidson–Cole model, Eqs. (23) and (31):
$\Gamma(p)^{-1} \mathcal{L}[x^{p-1} \mathcal{L}[D_\beta](x)](s) = Q_\beta(s)$. -/
theorem iteratedLaplace_dcDfrt_eq {τβ β p s : ℝ} (hβ : 0 < β) (hβp : β < p) (hτβ : 0 < τβ)
    (hs : 0 < s) :
    (Real.Gamma p)⁻¹ * LaplaceTransform.realLaplaceTransform
      (fun x : ℝ ↦ x ^ (p - 1) *
        LaplaceTransform.realLaplaceTransform (dualDistribution p (dcDfrt τβ β p)) x) s =
      davidsonColeNormalized τβ β s := by
  have hp : 0 < p := lt_trans hβ hβp
  have hp_ne : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  have hcongr : LaplaceTransform.realLaplaceTransform
      (fun x : ℝ ↦ x ^ (p - 1) *
        LaplaceTransform.realLaplaceTransform (dualDistribution p (dcDfrt τβ β p)) x) s =
      Real.Gamma p * LaplaceTransform.realLaplaceTransform (davidsonColeResponse τβ β) s := by
    rw [LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := hx
    rw [realLaplaceTransform_dualDistribution_dcDfrt hβ hβp hτβ hx0]
    have hxpow : x ^ (p - 1) * x ^ (1 - p) = 1 := by
      rw [← Real.rpow_add hx0]; ring_nf; exact Real.rpow_zero x
    calc
      Real.exp (-s * x) * (x ^ (p - 1) * (Real.Gamma p * x ^ (1 - p) * davidsonColeResponse τβ β x))
          = Real.Gamma p * (Real.exp (-s * x) * ((x ^ (p - 1) * x ^ (1 - p)) *
              davidsonColeResponse τβ β x)) := by ring
      _ = Real.Gamma p * (Real.exp (-s * x) * davidsonColeResponse τβ β x) := by
          rw [hxpow, one_mul]
  rw [hcongr, ← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul]
  exact realLaplaceTransform_davidsonColeResponse hτβ hβ hs

/-- Probability-measure realization of the Davidson–Cole DFRT `dcDfrt τβ β p` on $\mathbb{R}$,
supported on $(0, \tau_\beta)$. -/
def dcDfrtMeasure (τβ β p : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun τ ↦ ENNReal.ofReal (dcDfrt τβ β p τ))

lemma dcDfrtMeasure_def (τβ β p : ℝ) :
    dcDfrtMeasure τβ β p =
      (volume.restrict (Ioi (0 : ℝ))).withDensity (fun τ ↦ ENNReal.ofReal (dcDfrt τβ β p τ)) := by
  rfl

@[simp]
lemma dcDfrtMeasure_apply (τβ β p : ℝ) (s : Set ℝ) :
    dcDfrtMeasure τβ β p s =
      ∫⁻ τ in s, ENNReal.ofReal (dcDfrt τβ β p τ) ∂(volume.restrict (Ioi (0 : ℝ))) := by
  rw [dcDfrtMeasure_def, withDensity_apply']

private lemma measurable_dcDfrt (τβ β p : ℝ) : Measurable (dcDfrt τβ β p) := by
  rw [funext (dcDfrt_apply τβ β p)]
  refine Measurable.ite (measurableSet_Ioo (a := (0 : ℝ)) (b := τβ)) ?_ measurable_const
  fun_prop

/-- Integrability of `dcDfrt τβ β p` on $(0, \infty)$ for $0 < \beta < p$ and $\tau_\beta > 0$. -/
theorem integrableOn_dcDfrt {τβ β p : ℝ} (hβ : 0 < β) (hβp : β < p) (hτβ : 0 < τβ) :
    IntegrableOn (dcDfrt τβ β p) (Ioi 0) :=
  Integrable.of_integral_ne_zero (by rw [integral_dcDfrt_eq_one hβ hβp hτβ]; exact one_ne_zero)

/-- `dcDfrtMeasure τβ β p` is a probability measure whenever $0 < \beta < p$ and
$\tau_\beta > 0$. -/
theorem isProbabilityMeasure_dcDfrtMeasure {τβ β p : ℝ} (hβ : 0 < β) (hβp : β < p)
    (hτβ : 0 < τβ) :
    IsProbabilityMeasure (dcDfrtMeasure τβ β p) := by
  rw [isProbabilityMeasure_iff, dcDfrtMeasure_apply, Measure.restrict_univ]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (integrableOn_dcDfrt hβ hβp hτβ)
    (ae_of_all _ (dcDfrt_nonneg hβ hβp hτβ))]
  rw [integral_dcDfrt_eq_one hβ hβp hτβ, ENNReal.ofReal_one]

/-- `ProbabilityMeasure ℝ` family associated to `dcDfrtMeasure τβ β p` for $p \in (\beta, \infty)$.
-/
def dcDfrtProbMeasure (τβ β : ℝ) (hβ : 0 < β) (hτβ : 0 < τβ) (p : Ioi β) :
    ProbabilityMeasure ℝ :=
  ⟨dcDfrtMeasure τβ β p.1, isProbabilityMeasure_dcDfrtMeasure hβ p.2 hτβ⟩

lemma dcDfrtProbMeasure_def (τβ β : ℝ) (hβ : 0 < β) (hτβ : 0 < τβ) :
    dcDfrtProbMeasure τβ β hβ hτβ = fun p : Ioi β ↦
      ⟨dcDfrtMeasure τβ β p.1, isProbabilityMeasure_dcDfrtMeasure hβ p.2 hτβ⟩ := by rfl

@[simp]
lemma dcDfrtProbMeasure_apply (τβ β : ℝ) (hβ : 0 < β) (hτβ : 0 < τβ) (p : Ioi β) (s : Set ℝ) :
    dcDfrtProbMeasure τβ β hβ hτβ p s = (dcDfrtMeasure τβ β p.1 s).toNNReal := by rfl

@[simp]
lemma coe_dcDfrtProbMeasure (τβ β : ℝ) (hβ : 0 < β) (hτβ : 0 < τβ) (p : Ioi β) :
    (dcDfrtProbMeasure τβ β hβ hτβ p : Measure ℝ) = dcDfrtMeasure τβ β p.1 := by rfl

/-- Integration against `dcDfrtMeasure τβ β p` reduces to Lebesgue integration against
`dcDfrt τβ β p` on $(0, \infty)$. -/
theorem integral_dcDfrtMeasure_eq {τβ β p : ℝ} (hβ : 0 < β) (hβp : β < p) (hτβ : 0 < τβ)
    (f : ℝ → ℝ) :
    (∫ τ, f τ ∂(dcDfrtMeasure τβ β p)) = ∫ τ in Ioi (0 : ℝ), dcDfrt τβ β p τ * f τ := by
  rw [dcDfrtMeasure_def, integral_withDensity_eq_integral_toReal_smul
    ((measurable_dcDfrt τβ β p).ennreal_ofReal) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal (dcDfrt_nonneg hβ hβp hτβ τ)]

private lemma memLp_dist_dcDfrtMeasure {τβ β p : ℝ} (hβ : 0 < β) (hβp : β < p)
    (hτβ : 0 < τβ) :
    MemLp (fun τ : ℝ ↦ dist τ τβ) 2 (dcDfrtMeasure τβ β p) := by
  let _ : IsProbabilityMeasure (dcDfrtMeasure τβ β p) :=
    isProbabilityMeasure_dcDfrtMeasure hβ hβp hτβ
  refine MemLp.of_bound (by fun_prop) τβ ?_
  rw [dcDfrtMeasure_def, ae_withDensity_iff (measurable_dcDfrt τβ β p).ennreal_ofReal]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ hpos
  have hτ_pos : 0 < dcDfrt τβ β p τ := by
    by_contra hle
    exact hpos (ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle))
  have hτ_lt : τ < τβ := by
    by_contra hge
    rw [dcDfrt_of_ge (not_lt.mp hge)] at hτ_pos
    exact lt_irrefl 0 hτ_pos
  have hτ0 : 0 < τ := hτ
  rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, Real.dist_eq, abs_of_neg (sub_neg.mpr hτ_lt)]
  linarith

/-- Second-moment formula around $\tau_\beta$ for the Davidson–Cole DFRT:
$\int_0^\infty (\tau - \tau_\beta)^2 g_\beta(\tau)\,\mathrm{d}\tau =
\tau_\beta^2 \frac{(p - \beta)(p - \beta + 1)}{p(p + 1)}$. -/
theorem integral_sub_sq_dcDfrt {τβ β p : ℝ} (hβ : 0 < β) (hβp : β < p) (hτβ : 0 < τβ) :
    (∫ τ in Ioi (0 : ℝ), dcDfrt τβ β p τ * (τ - τβ) ^ 2) =
      τβ ^ 2 * ((p - β) * (p - β + 1) / (p * (p + 1))) := by
  have hp : 0 < p := lt_trans hβ hβp
  have hpb : 0 < p - β := sub_pos.mpr hβp
  have hbne : ProbabilityTheory.beta β (p - β) ≠ 0 := (ProbabilityTheory.beta_pos hβ hpb).ne'
  have h := integral_dcDfrt_mul_eq_beta (p := p) (β := β) hτβ (fun τ ↦ (τ - τβ) ^ 2)
  have hinner : (∫ u in Ioo (0 : ℝ) 1,
      u ^ (β - 1) * (1 - u) ^ (p - β - 1) * (τβ * u - τβ) ^ 2) =
      τβ ^ 2 * ProbabilityTheory.beta β (p - β + 2) := by
    have hcongr : (∫ u in Ioo (0 : ℝ) 1,
        u ^ (β - 1) * (1 - u) ^ (p - β - 1) * (τβ * u - τβ) ^ 2) =
        τβ ^ 2 * ∫ u in Ioo (0 : ℝ) 1, u ^ (β - 1) * (1 - u) ^ ((p - β + 2) - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have h1u : 0 < 1 - u := sub_pos.mpr hu.2
      have hsq : (τβ * u - τβ) ^ 2 = τβ ^ 2 * (1 - u) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; ring
      have hpow : (1 - u) ^ (p - β - 1) * (1 - u) ^ (2 : ℝ) =
          (1 - u) ^ ((p - β + 2) - 1) := by
        rw [← Real.rpow_add h1u]; congr 1; ring
      rw [hsq]
      calc
        u ^ (β - 1) * (1 - u) ^ (p - β - 1) * (τβ ^ 2 * (1 - u) ^ (2 : ℝ))
            = τβ ^ 2 * (u ^ (β - 1) * ((1 - u) ^ (p - β - 1) * (1 - u) ^ (2 : ℝ))) := by ring
        _ = τβ ^ 2 * (u ^ (β - 1) * (1 - u) ^ ((p - β + 2) - 1)) := by rw [hpow]
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow hβ (by linarith)]
  rw [h, hinner, ProbabilityTheory.beta, ProbabilityTheory.beta, add_sub_cancel]
  have hsum : β + (p - β + 2) = p + 2 := by ring
  rw [hsum]
  have hGpb1 : Real.Gamma (p - β + 1) = (p - β) * Real.Gamma (p - β) :=
    Real.Gamma_add_one hpb.ne'
  have hGpb2 : Real.Gamma (p - β + 2) = (p - β + 1) * (p - β) * Real.Gamma (p - β) := by
    rw [show p - β + 2 = (p - β + 1) + 1 by ring, Real.Gamma_add_one (by linarith), hGpb1]; ring
  have hGp1 : Real.Gamma (p + 1) = p * Real.Gamma p := Real.Gamma_add_one hp.ne'
  have hGp2 : Real.Gamma (p + 2) = (p + 1) * p * Real.Gamma p := by
    rw [show p + 2 = (p + 1) + 1 by ring, Real.Gamma_add_one (by linarith), hGp1]; ring
  have hGβ_ne : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hGpb_ne : Real.Gamma (p - β) ≠ 0 := (Real.Gamma_pos_of_pos hpb).ne'
  have hGp_ne : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  rw [hGpb2, hGp2]
  field_simp [hGβ_ne, hGpb_ne, hGp_ne, hp.ne', show p + 1 ≠ 0 by linarith]

/-- Weak convergence of the Davidson–Cole DFRT probability measures to the Dirac mass
$\delta(\tau - \tau_\beta)$ as $p \to \beta^+$, Eq. (34). -/
theorem tendsto_dcDfrtProbMeasure_dirac {τβ β : ℝ} (hβ : 0 < β) (hτβ : 0 < τβ) :
    Tendsto (dcDfrtProbMeasure τβ β hβ hτβ)
      (Filter.comap (Subtype.val : Ioi β → ℝ) (𝓝[>] β))
      (𝓝 ⟨Measure.dirac τβ, Measure.dirac.isProbabilityMeasure⟩) := by
  refine MeasureTheory.ProbabilityMeasure.tendsto_dirac_of_integral_dist_sq_tendsto_zero
    (fun p ↦ memLp_dist_dcDfrtMeasure hβ p.2 hτβ) ?_
  have hlim_real : Tendsto
      (fun p : ℝ ↦ τβ ^ 2 * ((p - β) * (p - β + 1) / (p * (p + 1))))
      (𝓝[>] β) (𝓝 0) := by
    have hcont : ContinuousAt
        (fun p : ℝ ↦ τβ ^ 2 * ((p - β) * (p - β + 1) / (p * (p + 1)))) β := by
      refine ContinuousAt.mul continuousAt_const (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
      exact mul_ne_zero hβ.ne' (by linarith)
    have hval : τβ ^ 2 * ((β - β) * (β - β + 1) / (β * (β + 1))) = 0 := by simp
    rw [← hval]
    exact hcont.continuousWithinAt.tendsto
  have hlim_sub := hlim_real.comp (Filter.tendsto_comap (f := (Subtype.val : Ioi β → ℝ))
    (x := 𝓝[>] β))
  refine hlim_sub.congr fun p ↦ ?_
  dsimp only [Function.comp_def]
  rw [coe_dcDfrtProbMeasure, integral_dcDfrtMeasure_eq hβ p.2 hτβ]
  have hcongr : (∫ τ in Ioi (0 : ℝ), dcDfrt τβ β p.1 τ * dist τ τβ ^ 2) =
      ∫ τ in Ioi (0 : ℝ), dcDfrt τβ β p.1 τ * (τ - τβ) ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    rw [Real.dist_eq, sq_abs]
  rw [hcongr, integral_sub_sq_dcDfrt hβ p.2 hτβ]

/-- Convergence of expectations of bounded continuous test functions against the Davidson–Cole
DFRT to evaluation at $\tau_\beta$ as $p \to \beta^+$, Eq. (34). -/
theorem tendsto_integral_dcDfrt_mul {τβ β : ℝ} (hβ : 0 < β) (hτβ : 0 < τβ)
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun p : ℝ ↦ ∫ τ in Ioi (0 : ℝ), dcDfrt τβ β p τ * f τ) (𝓝[>] β) (𝓝 (f τβ)) := by
  have hweak :=
    (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_dcDfrtProbMeasure_dirac hβ hτβ)) f
  have hdirac : (∫ τ : ℝ, f τ ∂Measure.dirac τβ) = f τβ :=
    integral_dirac' f τβ f.continuous.stronglyMeasurable
  rw [MeasureTheory.ProbabilityMeasure.coe_mk, hdirac] at hweak
  have hsub : Tendsto (fun p : Ioi β ↦ ∫ τ in Ioi (0 : ℝ), dcDfrt τβ β p.1 τ * f τ)
      (Filter.comap (Subtype.val : Ioi β → ℝ) (𝓝[>] β)) (𝓝 (f τβ)) := by
    refine hweak.congr fun p ↦ ?_
    rw [coe_dcDfrtProbMeasure, integral_dcDfrtMeasure_eq hβ p.2 hτβ]
  rw [tendsto_iff_forall_eventually_mem] at hsub ⊢
  intro s hs
  obtain ⟨t, ht, hsub_t⟩ := mem_comap.mp (hsub s hs)
  filter_upwards [inter_mem ht self_mem_nhdsWithin] with p ⟨hp_t, hp_Ioi⟩
  exact @hsub_t ⟨p, hp_Ioi⟩ hp_t

end Papers.arxiv_2401_06490

end
