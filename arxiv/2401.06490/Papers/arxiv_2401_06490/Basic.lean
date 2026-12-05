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

public import PaperLib.Analysis.MellinTransform.Convolution
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Impedance Relaxation Models & Time-Domain Prabhakar Responses

Formalizes Section 1 (Eqs. (1)–(17)) of Allagui and Elwakil (`arXiv:2401.06490v1`):
1. **Linear transfer function and Debye impedance (Eqs. (1)–(5))**: transfer function
   $Z(s) = Y(s)/X(s)$, single-time-constant Debye impedance $Z_D(s) = R_s + R_p/(1 + s\tau)$,
   complex Nyquist semicircle identity, causal time-domain impulse measure
   $z_D(t) = R_s \delta(t) + R_p \tau^{-1} e^{-t/\tau}$, voltage convolution
   $(z_D \circledast i)(t)$, and Laplace transform verification.
2. **DFRT integral formulations (Eqs. (6)–(8))**: continuous DFRT impedance $Z_D^*(s)$,
   normalized Debye DFRT $Q_D^*(s) = (Z_D^*(s) - R_s)/R_p$, and general-kernel DFRT
   $Q_D^*(s) = \int_0^\infty g(\tau) k(s, \tau)\,\mathrm{d}\tau$.
3. **Generalized relaxation models & Prabhakar responses (Eqs. (9)–(17))**: normalized
   Cole–Cole, Davidson–Cole, and Havriliak–Negami models, three-parameter Mittag–Leffler
   (Prabhakar) step-current responses `Real.prabhakar`, Gamma-exponential reduction of the
   Davidson–Cole response, Laplace transform verifications, and the HN-kernel DFRT integral.

## Main declarations

- `Papers.arxiv_2401_06490.transferFunction`, `debyeImpedance`, `debyeImpedanceComplex`,
  `debyeNormalized`, `debyeResponse`, `debyeCausalResponse`, `debyeImpulseMeasure`,
  `debyeVoltageConv`, `debyeVoltageConvWithImpulse`
- `Papers.arxiv_2401_06490.debyeDfrtImpedance`, `debyeDfrtNormalized`, `kernelDfrtNormalized`,
  `hnKernelDfrtNormalized`
- `Papers.arxiv_2401_06490.coleColeNormalized`, `coleColeResponse`,
  `davidsonColeNormalized`, `davidsonColeResponse`,
  `havriliakNegamiNormalized`, `havriliakNegamiResponse`
- `Papers.arxiv_2401_06490.debyeImpedanceComplex_nyquist_circle`,
  `lintegral_debyeImpulseMeasure_eq`, `ofReal_debyeVoltageConvWithImpulse_eq_lintegral`,
  `realLaplaceTransform_debyeResponse`, `lintegral_debyeImpulseMeasure_exp_neg`,
  `hnKernelDfrtNormalized_eq_kernelDfrtNormalized`, `hnKernelDfrtNormalized_one_one`,
  `eq17_literal_degenerates`, `eq17_constant_tau_nu_counterexample`,
  `davidsonColeResponse_eq_gamma_exp`, `realLaplaceTransform_davidsonColeResponse`,
  `realLaplaceTransform_havriliakNegamiResponse`, `realLaplaceTransform_coleColeResponse`

## Source correspondence

- `man-v0.tex`: Section 1, Eqs. (1)–(17) (`eq:Z`, `eqZs`, `eqZns`,
  `eqZnsGen`, `eq:Qsalpha0`, `eq:QsalphaCD`, `eq:QsalphaHN`, `eq41`, `eqML`, `eq:Agammat0`,
  `eqHH`, `eq:ZfHN`). In Eq. (17) (`eq:ZfHN`, `man-v0.tex:201`), the integrand denominator prints
  constant $\tau_\nu$ in place of the integration variable $\tau$ (and $\gamma$ for $\beta$ in
  the side condition); `hnKernelDfrtNormalized` formalizes the intended kernel with $\tau$,
  while `eq17_literal_degenerates` and `eq17_constant_tau_nu_counterexample` record the
  degeneracy of the literal printed integral.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology ENNReal

namespace Papers.arxiv_2401_06490

/-! ### 1. Transfer Function, Debye Model & Dirac Convolution (Eqs. (1)–(7)) -/

/-- Frequency-domain linear system transfer function $Z(s) = Y(s) / X(s)$, Eq. (1). -/
def transferFunction {𝕜 : Type*} [Div 𝕜] (Y X : ℂ → 𝕜) (s : ℂ) : 𝕜 :=
  Y s / X s

lemma transferFunction_def {𝕜 : Type*} [Div 𝕜] (Y X : ℂ → 𝕜) :
    transferFunction Y X = fun s ↦ Y s / X s := by rfl

lemma transferFunction_apply {𝕜 : Type*} [Div 𝕜] (Y X : ℂ → 𝕜) (s : ℂ) :
    transferFunction Y X s = Y s / X s := by rfl

/-- Single-time-constant Debye impedance $Z_D(s) = R_s + R_p / (1 + s \tau)$, Eq. (2). -/
def debyeImpedance (Rs Rp τ s : ℝ) : ℝ :=
  Rs + Rp / (1 + s * τ)

lemma debyeImpedance_def (Rs Rp τ : ℝ) :
    debyeImpedance Rs Rp τ = fun s ↦ Rs + Rp / (1 + s * τ) := by rfl

lemma debyeImpedance_apply (Rs Rp τ s : ℝ) :
    debyeImpedance Rs Rp τ s = Rs + Rp / (1 + s * τ) := by rfl

/-- Complex single-time-constant Debye impedance $Z_D(s) = R_s + R_p / (1 + s \tau)$, Eq. (2). -/
def debyeImpedanceComplex (Rs Rp τ : ℝ) (s : ℂ) : ℂ :=
  (Rs : ℂ) + (Rp : ℂ) / (1 + s * (τ : ℂ))

lemma debyeImpedanceComplex_def (Rs Rp τ : ℝ) :
    debyeImpedanceComplex Rs Rp τ = fun s ↦ (Rs : ℂ) + (Rp : ℂ) / (1 + s * (τ : ℂ)) := by rfl

lemma debyeImpedanceComplex_apply (Rs Rp τ : ℝ) (s : ℂ) :
    debyeImpedanceComplex Rs Rp τ s = (Rs : ℂ) + (Rp : ℂ) / (1 + s * (τ : ℂ)) := by rfl

/-- Nyquist semicircle identity for $Z_D(i\omega)$ (Eq. (2)):
$(\mathrm{Re}\,Z_D(i\omega) - (R_s + R_p/2))^2 + (\mathrm{Im}\,Z_D(i\omega))^2 = (R_p/2)^2$. -/
theorem debyeImpedanceComplex_nyquist_circle (Rs Rp τ ω : ℝ) :
    let Z := debyeImpedanceComplex Rs Rp τ ((ω : ℂ) * Complex.I)
    (Z.re - (Rs + Rp / 2)) ^ 2 + Z.im ^ 2 = (Rp / 2) ^ 2 := by
  dsimp only
  rw [debyeImpedanceComplex_apply]
  have hden : (1 : ℂ) + ((ω : ℂ) * Complex.I) * (τ : ℂ) =
      ((1 : ℝ) : ℂ) + ((ω * τ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hnorm : Complex.normSq (((1 : ℝ) : ℂ) + ((ω * τ : ℝ) : ℂ) * Complex.I) =
      1 + (ω * τ) ^ 2 := by
    rw [Complex.normSq_add_mul_I]; ring
  have hne : (1 : ℝ) + (ω * τ) ^ 2 ≠ 0 := by positivity
  rw [hden, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.div_re, Complex.div_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_self, add_zero, zero_add, hnorm]
  field_simp [hne]
  ring

/-- Normalized Debye relaxation function $Q_D(s) = (1 + s \tau)^{-1}$, Eq. (3). -/
def debyeNormalized (τ s : ℝ) : ℝ :=
  (1 + s * τ)⁻¹

lemma debyeNormalized_def (τ : ℝ) :
    debyeNormalized τ = fun s ↦ (1 + s * τ)⁻¹ := by rfl

lemma debyeNormalized_apply (τ s : ℝ) :
    debyeNormalized τ s = (1 + s * τ)⁻¹ := by rfl

/-- Regular time-domain Debye step-current response
$z_D^{\mathrm{reg}}(t) = R_p \tau^{-1} \exp(-t / \tau)$ for $t > 0$, Eq. (4). -/
def debyeResponse (Rp τ t : ℝ) : ℝ :=
  Rp * τ⁻¹ * Real.exp (-t / τ)

lemma debyeResponse_def (Rp τ : ℝ) :
    debyeResponse Rp τ = fun t ↦ Rp * τ⁻¹ * Real.exp (-t / τ) := by rfl

lemma debyeResponse_apply (Rp τ t : ℝ) :
    debyeResponse Rp τ t = Rp * τ⁻¹ * Real.exp (-t / τ) := by rfl

/-- Causal indicator extension of the regular Debye response to $\mathbb{R}$, vanishing for
$t \le 0$. -/
def debyeCausalResponse (Rp τ t : ℝ) : ℝ :=
  if 0 < t then debyeResponse Rp τ t else 0

lemma debyeCausalResponse_def (Rp τ : ℝ) :
    debyeCausalResponse Rp τ = fun t ↦ if 0 < t then debyeResponse Rp τ t else 0 := by rfl

lemma debyeCausalResponse_apply (Rp τ t : ℝ) :
    debyeCausalResponse Rp τ t = if 0 < t then debyeResponse Rp τ t else 0 := by rfl

/-- Distributional Debye step-current impulse measure
$\mu_D = R_s \delta_0 + z_D^{\mathrm{reg}}(t) \mathbf{1}_{(0, \infty)}(t)\,\mathrm{d}t$,
modeling $z_D(t) = R_s \delta(t) + R_p \tau^{-1} e^{-t/\tau}$ in Eq. (4) for $R_s, R_p \ge 0$. -/
def debyeImpulseMeasure (Rs Rp τ : ℝ) : Measure ℝ :=
  ENNReal.ofReal Rs • Measure.dirac 0 +
    (volume.restrict (Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (debyeResponse Rp τ t))

lemma debyeImpulseMeasure_def (Rs Rp τ : ℝ) :
    debyeImpulseMeasure Rs Rp τ =
      ENNReal.ofReal Rs • Measure.dirac 0 +
        (volume.restrict (Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (debyeResponse Rp τ t)) := by
  rfl

/-- Time-domain voltage convolution $(z \circledast i)(t) = \int_{-\infty}^\infty
z(t - \xi) i(\xi)\,\mathrm{d}\xi$, Eq. (5). -/
def debyeVoltageConv (z i : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ ξ : ℝ, z (t - ξ) * i ξ

lemma debyeVoltageConv_def (z i : ℝ → ℝ) :
    debyeVoltageConv z i = fun t ↦ ∫ ξ : ℝ, z (t - ξ) * i ξ := by rfl

lemma debyeVoltageConv_apply (z i : ℝ → ℝ) (t : ℝ) :
    debyeVoltageConv z i t = ∫ ξ : ℝ, z (t - ξ) * i ξ := by rfl

/-- Debye voltage convolution including the singular $R_s \delta(t)$ impulse term of Eq. (4):
$(z_D \circledast i)(t) = R_s i(t) + \int_{-\infty}^\infty z_D^{\mathrm{causal}}(t - \xi)
i(\xi)\,\mathrm{d}\xi$, Eq. (5). -/
def debyeVoltageConvWithImpulse (Rs Rp τ : ℝ) (i : ℝ → ℝ) (t : ℝ) : ℝ :=
  Rs * i t + debyeVoltageConv (debyeCausalResponse Rp τ) i t

lemma debyeVoltageConvWithImpulse_def (Rs Rp τ : ℝ) (i : ℝ → ℝ) :
    debyeVoltageConvWithImpulse Rs Rp τ i =
      fun t ↦ Rs * i t + debyeVoltageConv (debyeCausalResponse Rp τ) i t := by rfl

lemma debyeVoltageConvWithImpulse_apply (Rs Rp τ : ℝ) (i : ℝ → ℝ) (t : ℝ) :
    debyeVoltageConvWithImpulse Rs Rp τ i t =
      Rs * i t + debyeVoltageConv (debyeCausalResponse Rp τ) i t := by rfl

/-- Integrating a test input $i(t - u)$ against `debyeImpulseMeasure Rs Rp τ`
recovers the Dirac term plus the causal convolution integral in Eq. (5). -/
theorem lintegral_debyeImpulseMeasure_eq {Rs Rp τ : ℝ} (hRs : 0 ≤ Rs) (hRp : 0 ≤ Rp)
    (hτ : 0 ≤ τ) {i : ℝ → ℝ} (hi_meas : Measurable i) (t : ℝ) :
    (∫⁻ u : ℝ, ENNReal.ofReal (i (t - u)) ∂(debyeImpulseMeasure Rs Rp τ)) =
      ENNReal.ofReal (Rs * i t) +
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (debyeResponse Rp τ u * i (t - u)) := by
  have hmeas_f : Measurable (fun u : ℝ ↦ ENNReal.ofReal (i (t - u))) :=
    ENNReal.measurable_ofReal.comp (hi_meas.comp (measurable_const.sub measurable_id))
  have hmeas_dens : Measurable (fun u : ℝ ↦ ENNReal.ofReal (debyeResponse Rp τ u)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (measurable_id.neg.div_const τ).exp))
  rw [debyeImpulseMeasure_def, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _
    hmeas_f, sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul hRs,
    lintegral_withDensity_eq_lintegral_mul _ hmeas_dens hmeas_f]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  have hresp_nn : 0 ≤ debyeResponse Rp τ u := by
    rw [debyeResponse_apply]
    exact mul_nonneg (mul_nonneg hRp (inv_nonneg.mpr hτ)) (Real.exp_nonneg _)
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul hresp_nn]

/-- For nonnegative causal convolution integrands, `debyeVoltageConvWithImpulse` agrees with
the `ENNReal.toReal` of integrating `i (t - u)` against `debyeImpulseMeasure Rs Rp τ`. -/
theorem ofReal_debyeVoltageConvWithImpulse_eq_lintegral {Rs Rp τ : ℝ} (hRs : 0 ≤ Rs)
    (hRp : 0 ≤ Rp) (hτ : 0 ≤ τ) {i : ℝ → ℝ} (hi_nn : ∀ x : ℝ, 0 ≤ i x) (hi_meas : Measurable i)
    {t : ℝ} (hi_int : Integrable (fun ξ : ℝ ↦ debyeCausalResponse Rp τ (t - ξ) * i ξ)) :
    ENNReal.ofReal (debyeVoltageConvWithImpulse Rs Rp τ i t) =
      ∫⁻ u : ℝ, ENNReal.ofReal (i (t - u)) ∂(debyeImpulseMeasure Rs Rp τ) := by
  rw [lintegral_debyeImpulseMeasure_eq hRs hRp hτ hi_meas t,
    debyeVoltageConvWithImpulse_apply, debyeVoltageConv_apply]
  have hconv_nn : 0 ≤ ∫ ξ : ℝ, debyeCausalResponse Rp τ (t - ξ) * i ξ := by
    refine integral_nonneg fun ξ ↦ ?_
    rw [debyeCausalResponse_apply]
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg hRp (inv_nonneg.mpr hτ)) (Real.exp_nonneg _))
        (hi_nn ξ)
    · simp
  rw [ENNReal.ofReal_add (mul_nonneg hRs (hi_nn t)) hconv_nn]
  congr 1
  have hsub : (∫ ξ : ℝ, debyeCausalResponse Rp τ (t - ξ) * i ξ) =
      ∫ u : ℝ, debyeCausalResponse Rp τ u * i (t - u) := by
    simpa only [sub_sub_cancel] using
      (MeasureTheory.integral_sub_left_eq_self
        (fun ξ : ℝ ↦ debyeCausalResponse Rp τ (t - ξ) * i ξ) volume t).symm
  have hIoi : (∫ u : ℝ, debyeCausalResponse Rp τ u * i (t - u)) =
      ∫ u in Ioi (0 : ℝ), debyeResponse Rp τ u * i (t - u) := by
    have hcomp : ∀ u ∈ (Ioi (0 : ℝ))ᶜ, debyeCausalResponse Rp τ u * i (t - u) = 0 := by
      intro u hu
      simp only [mem_compl_iff, mem_Ioi, not_lt] at hu
      simp [debyeCausalResponse_apply, not_lt.mpr hu]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    simp [debyeCausalResponse_apply, mem_Ioi.mp hu]
  have hint_Ioi : IntegrableOn (fun u : ℝ ↦ debyeResponse Rp τ u * i (t - u)) (Ioi 0) := by
    have hmp := Measure.measurePreserving_sub_left volume t
    have hsub_int : Integrable (fun u : ℝ ↦ debyeCausalResponse Rp τ u * i (t - u)) := by
      have h1 := (hmp.integrable_comp_emb (Homeomorph.subLeft t).measurableEmbedding).mpr hi_int
      simpa only [Function.comp_def, Homeomorph.coe_subLeft, sub_sub_cancel] using h1
    exact (hsub_int.integrableOn (s := Ioi 0)).congr_fun
      (fun u hu ↦ by simp [debyeCausalResponse_apply, mem_Ioi.mp hu]) measurableSet_Ioi
  rw [hsub, hIoi, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_Ioi]
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg hRp (inv_nonneg.mpr hτ)) (Real.exp_nonneg _))
    (hi_nn _)

/-- Debye DFRT impedance
$Z_D^*(s) = R_s + R_p \int_0^\infty \frac{g(\tau)}{1 + s\tau}\,\mathrm{d}\tau$, Eq. (6). -/
def debyeDfrtImpedance (Rs Rp : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  Rs + Rp * ∫ τ in Ioi (0 : ℝ), g τ / (1 + s * τ)

lemma debyeDfrtImpedance_def (Rs Rp : ℝ) (g : ℝ → ℝ) :
    debyeDfrtImpedance Rs Rp g = fun s ↦ Rs + Rp * ∫ τ in Ioi (0 : ℝ), g τ / (1 + s * τ) := by
  rfl

lemma debyeDfrtImpedance_apply (Rs Rp : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    debyeDfrtImpedance Rs Rp g s = Rs + Rp * ∫ τ in Ioi (0 : ℝ), g τ / (1 + s * τ) := by rfl

/-- Normalized Debye DFRT function
$Q_D^*(s) = \int_0^\infty \frac{g(\tau)}{1 + s\tau}\,\mathrm{d}\tau$, Eq. (7). -/
def debyeDfrtNormalized (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ τ in Ioi (0 : ℝ), g τ / (1 + s * τ)

lemma debyeDfrtNormalized_def (g : ℝ → ℝ) :
    debyeDfrtNormalized g = fun s ↦ ∫ τ in Ioi (0 : ℝ), g τ / (1 + s * τ) := by rfl

lemma debyeDfrtNormalized_apply (g : ℝ → ℝ) (s : ℝ) :
    debyeDfrtNormalized g s = ∫ τ in Ioi (0 : ℝ), g τ / (1 + s * τ) := by rfl

/-- Normalization identity Eq. (7): $(Z_D^*(s) - R_s) / R_p = Q_D^*(s)$ for $R_p \neq 0$. -/
theorem debyeDfrtImpedance_sub_div_eq (Rs : ℝ) {Rp : ℝ} (hRp : Rp ≠ 0) (g : ℝ → ℝ) (s : ℝ) :
    (debyeDfrtImpedance Rs Rp g s - Rs) / Rp = debyeDfrtNormalized g s := by
  simp only [debyeDfrtImpedance_apply, debyeDfrtNormalized_apply, add_sub_cancel_left]
  rw [mul_div_cancel_left₀ _ hRp]

/-- General-kernel DFRT integral $Q_D^*(s) = \int_0^\infty g(\tau) k(s, \tau)\,\mathrm{d}\tau$,
Eq. (8). -/
def kernelDfrtNormalized (k : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ τ in Ioi (0 : ℝ), g τ * k s τ

lemma kernelDfrtNormalized_def (k : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    kernelDfrtNormalized k g = fun s ↦ ∫ τ in Ioi (0 : ℝ), g τ * k s τ := by rfl

lemma kernelDfrtNormalized_apply (k : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (s : ℝ) :
    kernelDfrtNormalized k g s = ∫ τ in Ioi (0 : ℝ), g τ * k s τ := by rfl

/-- Specialization of `kernelDfrtNormalized` to the elementary Debye kernel `(1 + s * τ)⁻¹`. -/
theorem debyeDfrtNormalized_eq_kernelDfrtNormalized (g : ℝ → ℝ) (s : ℝ) :
    debyeDfrtNormalized g s = kernelDfrtNormalized (fun u τ ↦ debyeNormalized τ u) g s := by
  simp only [debyeDfrtNormalized_apply, kernelDfrtNormalized_apply, debyeNormalized_apply,
    div_eq_mul_inv]

/-! ### 2. Cole–Cole, Davidson–Cole, Havriliak–Negami & Prabhakar Responses (Eqs. (9)–(17)) -/

/-- Normalized Cole–Cole relaxation function
$Q_{\mathrm{CC}}(s) = (1 + (s \tau_\alpha)^\alpha)^{-1}$, Eq. (9). -/
def coleColeNormalized (τα α s : ℝ) : ℝ :=
  (1 + (s * τα) ^ α)⁻¹

lemma coleColeNormalized_def (τα α : ℝ) :
    coleColeNormalized τα α = fun s ↦ (1 + (s * τα) ^ α)⁻¹ := by rfl

lemma coleColeNormalized_apply (τα α s : ℝ) :
    coleColeNormalized τα α s = (1 + (s * τα) ^ α)⁻¹ := by rfl

/-- Time-domain Cole–Cole step-current response
$z_{\mathrm{CC}}(t) = \tau_\alpha^{-1} (t / \tau_\alpha)^{\alpha-1}
E^1_{\alpha,\alpha}[-(t / \tau_\alpha)^\alpha]$, Eq. (12). -/
def coleColeResponse (τα α t : ℝ) : ℝ :=
  τα⁻¹ * (t / τα) ^ (α - 1) * Real.prabhakar α α 1 (-((t / τα) ^ α))

lemma coleColeResponse_def (τα α : ℝ) :
    coleColeResponse τα α =
      fun t ↦ τα⁻¹ * (t / τα) ^ (α - 1) * Real.prabhakar α α 1 (-((t / τα) ^ α)) := by rfl

lemma coleColeResponse_apply (τα α t : ℝ) :
    coleColeResponse τα α t =
      τα⁻¹ * (t / τα) ^ (α - 1) * Real.prabhakar α α 1 (-((t / τα) ^ α)) := by rfl

/-- Normalized Davidson–Cole relaxation function
$Q_{\mathrm{DC}}(s) = (1 + s \tau_\beta)^{-\beta}$, Eq. (10). -/
def davidsonColeNormalized (τβ β s : ℝ) : ℝ :=
  (1 + s * τβ) ^ (-β)

lemma davidsonColeNormalized_def (τβ β : ℝ) :
    davidsonColeNormalized τβ β = fun s ↦ (1 + s * τβ) ^ (-β) := by rfl

lemma davidsonColeNormalized_apply (τβ β s : ℝ) :
    davidsonColeNormalized τβ β s = (1 + s * τβ) ^ (-β) := by rfl

/-- Time-domain Davidson–Cole step-current response
$z_{\mathrm{DC}}(t) = \tau_\beta^{-1} (t / \tau_\beta)^{\beta - 1}
E^\beta_{1,\beta}[-t / \tau_\beta]$, Eq. (14). -/
def davidsonColeResponse (τβ β t : ℝ) : ℝ :=
  τβ⁻¹ * (t / τβ) ^ (β - 1) * Real.prabhakar 1 β β (-t / τβ)

lemma davidsonColeResponse_def (τβ β : ℝ) :
    davidsonColeResponse τβ β =
      fun t ↦ τβ⁻¹ * (t / τβ) ^ (β - 1) * Real.prabhakar 1 β β (-t / τβ) := by rfl

lemma davidsonColeResponse_apply (τβ β t : ℝ) :
    davidsonColeResponse τβ β t =
      τβ⁻¹ * (t / τβ) ^ (β - 1) * Real.prabhakar 1 β β (-t / τβ) := by rfl

/-- Normalized Havriliak–Negami relaxation function
$Q_{\mathrm{HN}}(s) = (1 + (s \tau_\nu)^\alpha)^{-\beta}$, Eq. (11). -/
def havriliakNegamiNormalized (τν α β s : ℝ) : ℝ :=
  (1 + (s * τν) ^ α) ^ (-β)

lemma havriliakNegamiNormalized_def (τν α β : ℝ) :
    havriliakNegamiNormalized τν α β = fun s ↦ (1 + (s * τν) ^ α) ^ (-β) := by rfl

lemma havriliakNegamiNormalized_apply (τν α β s : ℝ) :
    havriliakNegamiNormalized τν α β s = (1 + (s * τν) ^ α) ^ (-β) := by rfl

/-- Time-domain Havriliak–Negami step-current response
$z_{\mathrm{HN}}(t) = \tau_\nu^{-1} (t / \tau_\nu)^{\alpha\beta - 1}
E^\beta_{\alpha,\alpha\beta}[-(t / \tau_\nu)^\alpha]$, Eq. (16). -/
def havriliakNegamiResponse (τν α β t : ℝ) : ℝ :=
  τν⁻¹ * (t / τν) ^ (α * β - 1) * Real.prabhakar α (α * β) β (-((t / τν) ^ α))

lemma havriliakNegamiResponse_def (τν α β : ℝ) :
    havriliakNegamiResponse τν α β =
      fun t ↦ τν⁻¹ * (t / τν) ^ (α * β - 1) * Real.prabhakar α (α * β) β (-((t / τν) ^ α)) := by
  rfl

lemma havriliakNegamiResponse_apply (τν α β t : ℝ) :
    havriliakNegamiResponse τν α β t =
      τν⁻¹ * (t / τν) ^ (α * β - 1) * Real.prabhakar α (α * β) β (-((t / τν) ^ α)) := by rfl

/-- Havriliak–Negami kernel DFRT integral
$Q^*_{\mathrm{HN}}(s) = \int_0^\infty \frac{g(\tau)}{(1 + (s\tau)^\alpha)^\beta}
\,\mathrm{d}\tau$, Eq. (17) (`eq:ZfHN`, `man-v0.tex:201`, replacing the misprinted constant
$\tau_\nu$ with the integration variable $\tau$). -/
def hnKernelDfrtNormalized (α β : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ τ in Ioi (0 : ℝ), g τ / (1 + (s * τ) ^ α) ^ β

lemma hnKernelDfrtNormalized_def (α β : ℝ) (g : ℝ → ℝ) :
    hnKernelDfrtNormalized α β g =
      fun s ↦ ∫ τ in Ioi (0 : ℝ), g τ / (1 + (s * τ) ^ α) ^ β := by rfl

lemma hnKernelDfrtNormalized_apply (α β : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    hnKernelDfrtNormalized α β g s =
      ∫ τ in Ioi (0 : ℝ), g τ / (1 + (s * τ) ^ α) ^ β := by rfl

/-- Specialization of `kernelDfrtNormalized` to the Havriliak–Negami kernel
`fun u τ ↦ havriliakNegamiNormalized τ α β u` for `0 ≤ s`. -/
theorem hnKernelDfrtNormalized_eq_kernelDfrtNormalized (α β : ℝ) (g : ℝ → ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    hnKernelDfrtNormalized α β g s =
      kernelDfrtNormalized (fun u τ ↦ havriliakNegamiNormalized τ α β u) g s := by
  rw [hnKernelDfrtNormalized_apply, kernelDfrtNormalized_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
  rw [havriliakNegamiNormalized_apply,
    Real.rpow_neg (add_nonneg zero_le_one (Real.rpow_nonneg (mul_nonneg hs hτ.le) _)),
    div_eq_mul_inv]

/-- Specialization of `hnKernelDfrtNormalized` at $(\alpha, \beta) = (1, 1)$ recovers the
Debye DFRT integral `debyeDfrtNormalized`. -/
theorem hnKernelDfrtNormalized_one_one (g : ℝ → ℝ) (s : ℝ) :
    hnKernelDfrtNormalized 1 1 g s = debyeDfrtNormalized g s := by
  simp only [hnKernelDfrtNormalized_apply, debyeDfrtNormalized_apply, Real.rpow_one]

/-- Literal Eq. (17) (`eq:ZfHN`, `man-v0.tex:201`) uses the fixed constant $\tau_\nu$ instead of
the integration variable $\tau$, causing the kernel to factor completely out of the integral. -/
theorem eq17_literal_degenerates (τν α β : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    (∫ τ in Ioi (0 : ℝ), g τ / (1 + (s * τν) ^ α) ^ β) =
      (∫ τ in Ioi (0 : ℝ), g τ) / (1 + (s * τν) ^ α) ^ β :=
  integral_div _ _

/-- Counterexample showing that the literal Eq. (17) integral with constant $\tau_\nu$ gives
identical values on two distinct normalized positive distributions `g₁` and `g₂` for all
`0 < u`, whereas `hnKernelDfrtNormalized` strictly separates them. -/
theorem eq17_constant_tau_nu_counterexample :
    ∃ (τν α β s : ℝ) (g₁ g₂ : ℝ → ℝ),
      0 < τν ∧ 0 < α ∧ α ≤ 1 ∧ 0 < β ∧ β ≤ 1 ∧ 0 < s ∧
      IntegrableOn g₁ (Ioi 0) ∧ IntegrableOn g₂ (Ioi 0) ∧
      (∀ τ ∈ Ioi (0 : ℝ), 0 < g₁ τ) ∧ (∀ τ ∈ Ioi (0 : ℝ), 0 < g₂ τ) ∧
      (∫ τ in Ioi (0 : ℝ), g₁ τ) = 1 ∧ (∫ τ in Ioi (0 : ℝ), g₂ τ) = 1 ∧
      (∃ τ ∈ Ioi (0 : ℝ), g₁ τ ≠ g₂ τ) ∧
      (∀ u : ℝ, 0 < u →
        (∫ τ in Ioi (0 : ℝ), g₁ τ / (1 + (u * τν) ^ α) ^ β) =
          (∫ τ in Ioi (0 : ℝ), g₂ τ / (1 + (u * τν) ^ α) ^ β)) ∧
      hnKernelDfrtNormalized α β g₁ s ≠ hnKernelDfrtNormalized α β g₂ s := by
  let g₁ : ℝ → ℝ := fun τ ↦ Real.exp (-τ)
  let g₂ : ℝ → ℝ := fun τ ↦ 100 * Real.exp (-100 * τ)
  have hg₁_int : IntegrableOn g₁ (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
      (fun τ _ ↦ by simp [g₁]) measurableSet_Ioi
  have hg₂_int : IntegrableOn g₂ (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-100 : ℝ) < 0) 0).const_mul 100
  have hg₁_val : ∫ τ in Ioi (0 : ℝ), g₁ τ = 1 := integral_exp_neg_Ioi_zero
  have hg₂_val : ∫ τ in Ioi (0 : ℝ), g₂ τ = 1 := by
    have h := integral_exp_mul_Ioi (by norm_num : (-100 : ℝ) < 0) 0
    rw [integral_const_mul, h]
    norm_num
  have hexp_gt : (1 / 4 : ℝ) < Real.exp (-1) := by
    have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
      have h := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
      linarith
    have hsq : Real.exp (-1) = Real.exp (-1 / 2) * Real.exp (-1 / 2) := by
      rw [← Real.exp_add]
      norm_num
    rw [hsq]
    nlinarith
  have hexp_lt : Real.exp (-1) < 1 / 2 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).mpr h1
  have hexp10_lt : Real.exp (-10) < 1 / 100 := by
    have hpow : Real.exp (-10) = (Real.exp (-1)) ^ 10 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    have hlt : (Real.exp (-1)) ^ 10 < (1 / 2 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ hexp_lt (Real.exp_pos (-1)).le (by norm_num)
    linarith [show (1 / 2 : ℝ) ^ 10 < 1 / 100 by norm_num]
  have hexp100_lt : Real.exp (-100) < 1 / 1000 := by
    have hpow : Real.exp (-100) = (Real.exp (-10)) ^ 10 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    have hlt : (Real.exp (-10)) ^ 10 < (1 / 100 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ hexp10_lt (Real.exp_pos (-10)).le (by norm_num)
    linarith [show (1 / 100 : ℝ) ^ 10 < 1 / 1000 by norm_num]
  let f₁ : ℝ → ℝ := fun τ ↦ g₁ τ / (1 + τ)
  let f₂ : ℝ → ℝ := fun τ ↦ g₂ τ / (1 + τ)
  have hf₁_meas : Measurable f₁ :=
    (Real.continuous_exp.comp continuous_neg).measurable.div (measurable_const.add measurable_id)
  have hf₂_meas : Measurable f₂ :=
    (measurable_const.mul (measurable_id.const_mul (-100)).exp).div
      (measurable_const.add measurable_id)
  have hf₁_int : IntegrableOn f₁ (Ioi 0) := by
    refine hg₁_int.mono' hf₁_meas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ ?_
    have hτ0 : (0 : ℝ) < τ := hτ
    have hden : (1 : ℝ) ≤ 1 + τ := by linarith
    dsimp only [f₁, g₁]
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (by positivity))]
    exact div_le_self (Real.exp_pos _).le hden
  have hf₂_int : IntegrableOn f₂ (Ioi 0) := by
    refine hg₂_int.mono' hf₂_meas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ ?_
    have hτ0 : (0 : ℝ) < τ := hτ
    have hden : (1 : ℝ) ≤ 1 + τ := by linarith
    have hg2_nn : 0 ≤ g₂ τ := mul_nonneg (by norm_num) (Real.exp_pos _).le
    dsimp only [f₂]
    rw [Real.norm_of_nonneg (div_nonneg hg2_nn (by positivity))]
    exact div_le_self hg2_nn hden
  have hf₁_lt : ∫ τ in Ioi (0 : ℝ), f₁ τ < 7 / 8 := by
    have hsplit : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi zero_le_one
    have hf₁_Ioc : IntegrableOn f₁ (Ioc 0 1) := hf₁_int.mono_set Set.Ioc_subset_Ioi_self
    have hf₁_Ioi1 : IntegrableOn f₁ (Ioi 1) :=
      hf₁_int.mono_set (Set.Ioi_subset_Ioi zero_le_one)
    have hg₁_Ioc : IntegrableOn g₁ (Ioc 0 1) := hg₁_int.mono_set Set.Ioc_subset_Ioi_self
    have hg₁_Ioi1 : IntegrableOn g₁ (Ioi 1) :=
      hg₁_int.mono_set (Set.Ioi_subset_Ioi zero_le_one)
    have hsum_f : (∫ τ in Ioi (0 : ℝ), f₁ τ) =
        (∫ τ in Ioc (0 : ℝ) 1, f₁ τ) + ∫ τ in Ioi (1 : ℝ), f₁ τ := by
      rw [← hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hf₁_Ioc hf₁_Ioi1]
    have hsum_g : (∫ τ in Ioi (0 : ℝ), g₁ τ) =
        (∫ τ in Ioc (0 : ℝ) 1, g₁ τ) + ∫ τ in Ioi (1 : ℝ), g₁ τ := by
      rw [← hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hg₁_Ioc hg₁_Ioi1]
    have hle₁ : (∫ τ in Ioc (0 : ℝ) 1, f₁ τ) ≤ ∫ τ in Ioc (0 : ℝ) 1, g₁ τ := by
      refine setIntegral_mono_on hf₁_Ioc hg₁_Ioc measurableSet_Ioc fun τ hτ ↦ ?_
      have hden : (1 : ℝ) ≤ 1 + τ := by linarith [hτ.1]
      exact div_le_self (Real.exp_pos _).le hden
    have hle₂ : (∫ τ in Ioi (1 : ℝ), f₁ τ) ≤ (1 / 2 : ℝ) * ∫ τ in Ioi (1 : ℝ), g₁ τ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hf₁_Ioi1 (hg₁_Ioi1.const_mul _) measurableSet_Ioi fun τ hτ ↦ ?_
      have hden : (2 : ℝ) ≤ 1 + τ := by linarith [mem_Ioi.mp hτ]
      dsimp only [f₁]
      rw [div_eq_mul_inv, mul_comm (1 / 2 : ℝ) (g₁ τ)]
      exact mul_le_mul_of_nonneg_left
        (by rw [one_div]; exact inv_anti₀ (by norm_num) hden) (Real.exp_pos _).le
    have hg₁_Ioi1_val : ∫ τ in Ioi (1 : ℝ), g₁ τ = Real.exp (-1) := by
      have h := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1
      have hcongr : (∫ τ in Ioi (1 : ℝ), g₁ τ) = ∫ τ in Ioi (1 : ℝ), Real.exp ((-1 : ℝ) * τ) :=
        setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by simp [g₁]
      rw [hcongr, h]
      norm_num
    linarith
  have hf₂_gt : (9 / 10 : ℝ) < ∫ τ in Ioi (0 : ℝ), f₂ τ := by
    have hsplit : Ioc (0 : ℝ) (1 / 10) ∪ Ioi (1 / 10) = Ioi 0 :=
      Set.Ioc_union_Ioi_eq_Ioi (by norm_num)
    have hf₂_Ioc : IntegrableOn f₂ (Ioc 0 (1 / 10)) :=
      hf₂_int.mono_set Set.Ioc_subset_Ioi_self
    have hg₂_Ioc : IntegrableOn g₂ (Ioc 0 (1 / 10)) :=
      hg₂_int.mono_set Set.Ioc_subset_Ioi_self
    have hg₂_Ioi10 : IntegrableOn g₂ (Ioi (1 / 10)) :=
      hg₂_int.mono_set (Set.Ioi_subset_Ioi (by norm_num))
    have hmono_set : (∫ τ in Ioc (0 : ℝ) (1 / 10), f₂ τ) ≤ ∫ τ in Ioi (0 : ℝ), f₂ τ := by
      refine setIntegral_mono_set hf₂_int ?_ (Eventually.of_forall Set.Ioc_subset_Ioi_self)
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ ?_
      exact div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (by linarith [mem_Ioi.mp hτ])
    have hle_Ioc : (10 / 11 : ℝ) * ∫ τ in Ioc (0 : ℝ) (1 / 10), g₂ τ ≤
        ∫ τ in Ioc (0 : ℝ) (1 / 10), f₂ τ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hg₂_Ioc.const_mul _) hf₂_Ioc measurableSet_Ioc fun τ hτ ↦ ?_
      have hpos : (0 : ℝ) < 1 + τ := by linarith [hτ.1]
      have hden : 1 + τ ≤ 11 / 10 := by linarith [hτ.2]
      have hinv : (10 / 11 : ℝ) ≤ (1 + τ)⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hpos]
        linarith
      have hg2_nn : 0 ≤ g₂ τ := mul_nonneg (by norm_num) (Real.exp_pos _).le
      calc (10 / 11 : ℝ) * g₂ τ = g₂ τ * (10 / 11) := mul_comm _ _
        _ ≤ g₂ τ * (1 + τ)⁻¹ := mul_le_mul_of_nonneg_left hinv hg2_nn
        _ = f₂ τ := (div_eq_mul_inv _ _).symm
    have hsum_g : (∫ τ in Ioi (0 : ℝ), g₂ τ) =
        (∫ τ in Ioc (0 : ℝ) (1 / 10), g₂ τ) + ∫ τ in Ioi (1 / 10 : ℝ), g₂ τ := by
      rw [← hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hg₂_Ioc hg₂_Ioi10]
    have hg₂_Ioi10_val : ∫ τ in Ioi (1 / 10 : ℝ), g₂ τ = Real.exp (-10) := by
      have h := integral_exp_mul_Ioi (by norm_num : (-100 : ℝ) < 0) (1 / 10)
      dsimp only [g₂]
      rw [integral_const_mul, h]
      norm_num
      ring
    linarith
  refine ⟨1, 1, 1, 1, g₁, g₂, one_pos, one_pos, le_rfl, one_pos, le_rfl, one_pos,
    hg₁_int, hg₂_int, fun τ _ ↦ Real.exp_pos _, fun τ _ ↦ mul_pos (by norm_num) (Real.exp_pos _),
    hg₁_val, hg₂_val, ⟨1, one_pos, ?_⟩, fun u _ ↦ ?_, ?_⟩
  · dsimp only [g₁, g₂]
    rw [mul_one]
    linarith
  · simp only [eq17_literal_degenerates, hg₁_val, hg₂_val]
  · simp only [hnKernelDfrtNormalized_apply, one_mul, Real.rpow_one]
    exact ne_of_lt (lt_trans hf₁_lt (lt_trans (by norm_num) hf₂_gt))

/-- Reduction of the Havriliak–Negami normalized function to Cole–Cole ($\beta = 1$) and
Davidson–Cole ($\alpha = 1$), and of Davidson–Cole to Debye ($\beta = 1$). -/
theorem havriliakNegamiNormalized_specializations (τ s : ℝ) :
    (∀ α : ℝ, havriliakNegamiNormalized τ α 1 s = coleColeNormalized τ α s) ∧
    (∀ β : ℝ, 0 ≤ s * τ → havriliakNegamiNormalized τ 1 β s = davidsonColeNormalized τ β s) ∧
    (davidsonColeNormalized τ 1 s = debyeNormalized τ s) := by
  refine ⟨fun α ↦ ?_, fun β _ ↦ ?_, ?_⟩
  · simp [havriliakNegamiNormalized_apply, coleColeNormalized_apply, Real.rpow_neg_one]
  · simp [havriliakNegamiNormalized_apply, davidsonColeNormalized_apply]
  · simp [davidsonColeNormalized_apply, debyeNormalized_apply, Real.rpow_neg_one]

/-- Series expansion Eq. (13) for the three-parameter Mittag–Leffler (Prabhakar) function
$E^\gamma_{\alpha,\beta}(z) = \sum_{k=0}^\infty \frac{(\gamma)_k}{\Gamma(\alpha k + \beta)}
\frac{z^k}{k!}$ on $\mathrm{Re}(\alpha) > 0$. -/
theorem prabhakar_hasSum {α : ℂ} (hα : 0 < α.re) (β γ z : ℂ) :
    HasSum (fun k : ℕ ↦
      (ascPochhammer ℂ k).eval γ / ((k.factorial : ℂ) * Complex.Gamma (α * k + β)) * z ^ k)
      (Complex.prabhakar α β γ z) :=
  Complex.hasSum_prabhakar hα β γ z

/-- Laplace transform of the Havriliak–Negami time-domain response $z_{\mathrm{HN}}(t)$ equals
$Q_{\mathrm{HN}}(s) = (1 + (s \tau_\nu)^\alpha)^{-\beta}$ for $\tau_\nu > 0$, $\alpha, \beta > 0$,
and $s > \tau_\nu^{-1}$. -/
theorem realLaplaceTransform_havriliakNegamiResponse {τν α β s : ℝ}
    (hτ : 0 < τν) (hα : 0 < α) (hβ : 0 < β) (hs : τν⁻¹ < s) :
    LaplaceTransform.realLaplaceTransform (havriliakNegamiResponse τν α β) s =
      havriliakNegamiNormalized τν α β s := by
  have hs0 : 0 < s := lt_trans (inv_pos.mpr hτ) hs
  have hw : |-(τν ^ (-α))| < s ^ α := by
    rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hτ _), Real.rpow_neg hτ.le]
    have hlt := Real.rpow_lt_rpow (inv_nonneg.mpr hτ.le) hs hα
    rwa [Real.inv_rpow hτ.le] at hlt
  have hL := LaplaceTransform.realLaplaceTransform_rpow_mul_prabhakar
    hα (mul_pos hα hβ) hβ hs0 hw
  have hcongr : LaplaceTransform.realLaplaceTransform (havriliakNegamiResponse τν α β) s =
      τν ^ (-(α * β)) * LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦ t ^ (α * β - 1) * Real.prabhakar α (α * β) β (-(τν ^ (-α)) * t ^ α)) s := by
    simp only [LaplaceTransform.realLaplaceTransform_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    simp only [havriliakNegamiResponse_apply]
    have hpow1 : τν⁻¹ * (t / τν) ^ (α * β - 1) = τν ^ (-(α * β)) * t ^ (α * β - 1) := by
      rw [div_eq_mul_inv, Real.mul_rpow ht0.le (inv_nonneg.mpr hτ.le),
        Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le, ← Real.rpow_neg_one]
      calc τν ^ (-1 : ℝ) * (t ^ (α * β - 1) * τν ^ (-(α * β - 1)))
          = (τν ^ (-1 : ℝ) * τν ^ (-(α * β - 1))) * t ^ (α * β - 1) := by ring
        _ = τν ^ (-1 + -(α * β - 1)) * t ^ (α * β - 1) := by rw [← Real.rpow_add hτ]
        _ = τν ^ (-(α * β)) * t ^ (α * β - 1) := by ring_nf
    have hpow2 : -((t / τν) ^ α) = -(τν ^ (-α)) * t ^ α := by
      rw [div_eq_mul_inv, Real.mul_rpow ht0.le (inv_nonneg.mpr hτ.le),
        Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le]
      ring
    rw [hpow1, hpow2]
    ring
  rw [hcongr, hL, havriliakNegamiNormalized_apply]
  have hnum : s ^ (α * β - α * β) = 1 := by simp
  rw [hnum, one_div, sub_neg_eq_add]
  have hbase : (s ^ α + τν ^ (-α)) ^ (-β) = τν ^ (α * β) * (1 + (s * τν) ^ α) ^ (-β) := by
    have h1 : s ^ α + τν ^ (-α) = τν ^ (-α) * (1 + (s * τν) ^ α) := by
      rw [Real.mul_rpow hs0.le hτ.le, mul_add, mul_one, mul_comm (s ^ α) (τν ^ α),
        ← mul_assoc, ← Real.rpow_add hτ, neg_add_cancel, Real.rpow_zero, one_mul, add_comm]
    rw [h1, Real.mul_rpow (Real.rpow_pos_of_pos hτ _).le (by positivity),
      ← Real.rpow_mul hτ.le, neg_mul_neg]
  rw [← Real.rpow_neg (by positivity), hbase, ← mul_assoc, ← Real.rpow_add hτ,
    neg_add_cancel, Real.rpow_zero, one_mul]

/-- Laplace transform of the Cole–Cole time-domain response $z_{\mathrm{CC}}(t)$ equals
$Q_{\mathrm{CC}}(s) = (1 + (s \tau_\alpha)^\alpha)^{-1}$ for $\tau_\alpha > 0$, $\alpha > 0$,
and $s > \tau_\alpha^{-1}$, Eq. (12). -/
theorem realLaplaceTransform_coleColeResponse {τα α s : ℝ}
    (hτ : 0 < τα) (hα : 0 < α) (hs : τα⁻¹ < s) :
    LaplaceTransform.realLaplaceTransform (coleColeResponse τα α) s =
      coleColeNormalized τα α s := by
  have h := realLaplaceTransform_havriliakNegamiResponse hτ hα zero_lt_one hs
  have hcongr : LaplaceTransform.realLaplaceTransform (coleColeResponse τα α) s =
      LaplaceTransform.realLaplaceTransform (havriliakNegamiResponse τα α 1) s := by
    simp only [LaplaceTransform.realLaplaceTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [coleColeResponse_apply, havriliakNegamiResponse_apply]
  rw [hcongr, h, havriliakNegamiNormalized_apply, coleColeNormalized_apply, Real.rpow_neg_one]

/-- Identity Eqs. (14)–(15): $z_{\mathrm{DC}}(t) = \frac{1}{\Gamma(\beta)} \tau_\beta^{-1}
(t / \tau_\beta)^{\beta - 1} e^{-t / \tau_\beta}$ for $\beta > 0$. -/
theorem davidsonColeResponse_eq_gamma_exp {τβ β t : ℝ} (hβ : 0 < β) :
    davidsonColeResponse τβ β t =
      (Real.Gamma β)⁻¹ * τβ⁻¹ * (t / τβ) ^ (β - 1) * Real.exp (-t / τβ) := by
  rw [davidsonColeResponse_apply, Real.prabhakar_def]
  have hsum : Complex.prabhakar (1 : ℂ) (β : ℂ) (β : ℂ) ((-t / τβ : ℝ) : ℂ) =
      ((Real.Gamma β)⁻¹ * Real.exp (-t / τβ) : ℝ) := by
    rw [Complex.prabhakar_def]
    have hterm : (fun n : ℕ ↦
        (ascPochhammer ℂ n).eval (β : ℂ) /
          ((n.factorial : ℂ) * Complex.Gamma (1 * (n : ℂ) + (β : ℂ))) *
          ((-t / τβ : ℝ) : ℂ) ^ n) =
        fun n : ℕ ↦ ((Real.Gamma β)⁻¹ : ℂ) *
          ((((-t / τβ : ℝ) : ℂ) ^ n) / (n.factorial : ℂ)) := by
      ext n
      have hpoch : (ascPochhammer ℂ n).eval (β : ℂ) * Complex.Gamma (β : ℂ) =
          Complex.Gamma ((β : ℂ) + (n : ℂ)) := by
        induction n with
        | zero => simp
        | succ k ih =>
          rw [ascPochhammer_succ_eval, mul_comm ((ascPochhammer ℂ k).eval _),
            mul_assoc, ih, Nat.cast_succ, ← add_assoc, add_comm (β : ℂ) (k : ℂ),
            Complex.Gamma_add_one]
          intro h0
          have hre := congrArg Complex.re h0
          simp only [Complex.add_re, Complex.natCast_re, Complex.ofReal_re, Complex.zero_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) k]
      have hGne : Complex.Gamma (β : ℂ) ≠ 0 := by
        rw [Complex.Gamma_ofReal, Complex.ofReal_ne_zero]
        exact (Real.Gamma_pos_of_pos hβ).ne'
      have hGnne : Complex.Gamma (1 * (n : ℂ) + (β : ℂ)) ≠ 0 := by
        have hre : 1 * (n : ℂ) + (β : ℂ) = (((n : ℝ) + β : ℝ) : ℂ) := by push_cast; ring
        rw [hre, Complex.Gamma_ofReal, Complex.ofReal_ne_zero]
        exact (Real.Gamma_pos_of_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) hβ)).ne'
      have hratio : (ascPochhammer ℂ n).eval (β : ℂ) /
          Complex.Gamma (1 * (n : ℂ) + (β : ℂ)) = (Complex.Gamma (β : ℂ))⁻¹ := by
        rw [div_eq_iff hGnne, inv_mul_eq_div, eq_div_iff hGne, one_mul, add_comm]
        exact hpoch
      calc (ascPochhammer ℂ n).eval (β : ℂ) /
              ((n.factorial : ℂ) * Complex.Gamma (1 * (n : ℂ) + (β : ℂ))) *
              ((-t / τβ : ℝ) : ℂ) ^ n
          = ((ascPochhammer ℂ n).eval (β : ℂ) /
              Complex.Gamma (1 * (n : ℂ) + (β : ℂ))) *
              ((((-t / τβ : ℝ) : ℂ) ^ n) / (n.factorial : ℂ)) := by
            field_simp [hGnne, (Nat.cast_ne_zero (R := ℂ)).mpr (Nat.factorial_ne_zero n)]
        _ = (Complex.Gamma (β : ℂ))⁻¹ *
              ((((-t / τβ : ℝ) : ℂ) ^ n) / (n.factorial : ℂ)) := by rw [hratio]
        _ = ((Real.Gamma β)⁻¹ : ℂ) *
              ((((-t / τβ : ℝ) : ℂ) ^ n) / (n.factorial : ℂ)) := by
            rw [Complex.Gamma_ofReal]
    rw [hterm, tsum_mul_left, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_inv]
    congr 1
    rw [Complex.exp_eq_exp_ℂ]
    exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℂ)) ((-t / τβ : ℝ) : ℂ)).symm
  rw [Complex.ofReal_one, hsum, Complex.ofReal_re]
  ring

/-- Laplace transform of the Davidson–Cole time-domain response $z_{\mathrm{DC}}(t)$ equals
$Q_{\mathrm{DC}}(s) = (1 + s \tau_\beta)^{-\beta}$ for all $\tau_\beta > 0$, $\beta > 0$,
and $s > 0$, Eqs. (14)–(15). -/
theorem realLaplaceTransform_davidsonColeResponse {τβ β s : ℝ}
    (hτ : 0 < τβ) (hβ : 0 < β) (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (davidsonColeResponse τβ β) s =
      davidsonColeNormalized τβ β s := by
  let a : ℝ := s + τβ⁻¹
  have ha : 0 < a := add_pos hs (inv_pos.mpr hτ)
  have hscale := MeasureTheory.integral_Ioi_inv_smul_comp_mul_left ha
    (fun u : ℝ ↦ u ^ β * Real.exp (-u))
  have hmain : ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * Real.exp (-a * t) =
      a ^ (-β) * Real.Gamma β := by
    have h1 : (∫ t in Ioi (0 : ℝ), t ^ (β - 1) * Real.exp (-a * t)) =
        a ^ (-β) * ∫ t in Ioi (0 : ℝ), t⁻¹ • ((a * t) ^ β * Real.exp (-(a * t))) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := ht
      rw [smul_eq_mul, Real.mul_rpow ha.le ht0.le]
      have ha_c : a ^ (-β) * a ^ β = 1 := by
        rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
      have ht_c : t⁻¹ * t ^ β = t ^ (β - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ht0, add_comm, sub_eq_add_neg]
      calc t ^ (β - 1) * Real.exp (-a * t)
          = (a ^ (-β) * a ^ β) * (t⁻¹ * t ^ β) * Real.exp (-(a * t)) := by
            rw [ha_c, ht_c, one_mul]; ring_nf
        _ = a ^ (-β) * (t⁻¹ * (a ^ β * t ^ β * Real.exp (-(a * t)))) := by ring
    have h2 : (∫ u in Ioi (0 : ℝ), u⁻¹ • (u ^ β * Real.exp (-u))) =
        ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (β - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      rw [smul_eq_mul, mul_comm (u ^ β), ← mul_assoc, mul_comm u⁻¹ (Real.exp (-u)),
        mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hu, add_comm, ← sub_eq_add_neg]
    rw [h1, hscale, h2, ← Real.Gamma_eq_integral hβ]
  rw [LaplaceTransform.realLaplaceTransform_def, davidsonColeNormalized_apply]
  have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * davidsonColeResponse τβ β t) =
      ((Real.Gamma β)⁻¹ * τβ ^ (-β)) *
        ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * Real.exp (-a * t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    rw [davidsonColeResponse_eq_gamma_exp hβ, div_eq_mul_inv,
      Real.mul_rpow ht0.le (inv_nonneg.mpr hτ.le), Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le]
    have hτpow : τβ⁻¹ * τβ ^ (-(β - 1)) = τβ ^ (-β) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hτ]; ring_nf
    have hexp : Real.exp (-s * t) * Real.exp (-t * τβ⁻¹) = Real.exp (-a * t) := by
      rw [← Real.exp_add]; dsimp only [a]; ring_nf
    calc Real.exp (-s * t) *
            ((Real.Gamma β)⁻¹ * τβ⁻¹ * (t ^ (β - 1) * τβ ^ (-(β - 1))) *
              Real.exp (-t * τβ⁻¹))
        = (Real.Gamma β)⁻¹ * (τβ⁻¹ * τβ ^ (-(β - 1))) *
            (t ^ (β - 1) * (Real.exp (-s * t) * Real.exp (-t * τβ⁻¹))) := by ring
      _ = (Real.Gamma β)⁻¹ * τβ ^ (-β) * (t ^ (β - 1) * Real.exp (-a * t)) := by
          rw [hτpow, hexp]
  rw [hcongr, hmain]
  have hGne : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hab : τβ ^ (-β) * a ^ (-β) = (1 + s * τβ) ^ (-β) := by
    rw [← Real.mul_rpow hτ.le ha.le]
    congr 1
    dsimp only [a]
    field_simp [hτ.ne']
    ring
  calc (Real.Gamma β)⁻¹ * τβ ^ (-β) * (a ^ (-β) * Real.Gamma β)
      = ((Real.Gamma β)⁻¹ * Real.Gamma β) * (τβ ^ (-β) * a ^ (-β)) := by ring
    _ = (1 + s * τβ) ^ (-β) := by rw [inv_mul_cancel₀ hGne, one_mul, hab]

/-- Laplace transform of the regular Debye response $z_D^{\mathrm{reg}}(t)$ equals
$R_p / (1 + s\tau)$ for $\tau > 0$ and $s > 0$, Eq. (4). -/
theorem realLaplaceTransform_debyeResponse {Rp τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (debyeResponse Rp τ) s = Rp / (1 + s * τ) := by
  have hdc := realLaplaceTransform_davidsonColeResponse hτ zero_lt_one hs
  rw [LaplaceTransform.realLaplaceTransform_def] at hdc ⊢
  have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * debyeResponse Rp τ t) =
      Rp * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * davidsonColeResponse τ 1 t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [debyeResponse_apply, davidsonColeResponse_eq_gamma_exp zero_lt_one]
    simp; ring
  rw [hcongr, hdc, davidsonColeNormalized_apply, Real.rpow_neg_one, div_eq_mul_inv]

/-- Laplace transform of the full Debye impulse measure `debyeImpulseMeasure Rs Rp τ` recovers
$Z_D(s) = R_s + R_p / (1 + s\tau)$ for $R_s, R_p \ge 0$, $\tau > 0$, and $s > 0$ (Eqs. (2), (4)). -/
theorem lintegral_debyeImpulseMeasure_exp_neg {Rs Rp τ s : ℝ} (hRs : 0 ≤ Rs) (hRp : 0 ≤ Rp)
    (hτ : 0 < τ) (hs : 0 < s) :
    (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-s * t)) ∂(debyeImpulseMeasure Rs Rp τ)) =
      ENNReal.ofReal (debyeImpedance Rs Rp τ s) := by
  have hmeas_e : Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-s * t))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id).exp
  have hmeas_d : Measurable (fun t : ℝ ↦ ENNReal.ofReal (debyeResponse Rp τ t)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.neg.div_const τ).exp)
  rw [debyeImpulseMeasure_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac' _ hmeas_e, mul_zero, Real.exp_zero, ENNReal.ofReal_one, smul_eq_mul,
    mul_one, lintegral_withDensity_eq_lintegral_mul _ hmeas_d hmeas_e]
  have hprod : (∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (debyeResponse Rp τ t) * ENNReal.ofReal (Real.exp (-s * t))) =
      ENNReal.ofReal (Rp / (1 + s * τ)) := by
    have hcongr : (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (debyeResponse Rp τ t) * ENNReal.ofReal (Real.exp (-s * t))) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * t) * debyeResponse Rp τ t) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * debyeResponse Rp τ t) (Ioi 0) := by
      have ha : 0 < s + τ⁻¹ := add_pos hs (inv_pos.mpr hτ)
      have heq : EqOn (fun t : ℝ ↦ Real.exp (-s * t) * debyeResponse Rp τ t)
          (fun t : ℝ ↦ (Rp * τ⁻¹) * Real.exp (-(s + τ⁻¹) * t)) (Ioi 0) := by
        intro t _
        dsimp only
        rw [debyeResponse_apply, ← mul_assoc, mul_comm (Real.exp (-s * t)) (Rp * τ⁻¹),
          mul_assoc, ← Real.exp_add]
        congr 2; ring
      have hbase : IntegrableOn (fun t : ℝ ↦ (Rp * τ⁻¹) * Real.exp (-(s + τ⁻¹) * t)) (Ioi 0) :=
        (exp_neg_integrableOn_Ioi 0 ha).const_mul (Rp * τ⁻¹)
      exact hbase.congr_fun (fun t ht ↦ (heq ht).symm) measurableSet_Ioi
    rw [hcongr, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint]
    · rw [← LaplaceTransform.realLaplaceTransform_def, realLaplaceTransform_debyeResponse hτ hs]
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg hRp (inv_nonneg.mpr hτ.le)) (Real.exp_nonneg _))
  simp only [Pi.mul_apply]
  rw [hprod, ← ENNReal.ofReal_add hRs (div_nonneg hRp (by positivity)), debyeImpedance_apply]

end Papers.arxiv_2401_06490

end

