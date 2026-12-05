module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex V. Plyukhin, "Brownian oscillator with
   time-dependent strength: a delta function protocol", arXiv:2402.12124 (v1),
   https://arxiv.org/abs/2402.12124v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12124.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Equilibrium Work Statistics, MGF, Moments, and Jarzynski Equality (`arXiv:2402.12124v1`)

Formalization of Sections 1–2 (Eqs. 4–19) and Section 5 (Eq. 53) of Alex V. Plyukhin,
*Brownian oscillator with time-dependent strength: A delta function protocol*
(`arXiv:2402.12124v1`):

## Main declarations

- `eqPhaseMeasure_eq_prod_gaussianReal`: factorization of the canonical Boltzmann–Gibbs phase-space
  measure into independent centered real Gaussians of variances $T / k_0$ and $T / m$.
- `instIsProbabilityMeasureEqPhaseMeasure` and `integral_eqPhaseDensity_eq_one`: normalization of
  the phase-space equilibrium measure and density (Eq. 6).
- `integral_pos_mul_eqPhaseDensity`, `integral_vel_mul_eqPhaseDensity`,
  `integral_pos_mul_vel_mul_eqPhaseDensity`, `integral_pos_sq_mul_eqPhaseDensity`, and
  `integral_vel_sq_mul_eqPhaseDensity`: equilibrium first and second phase-space moments.
- `quenchStiffness_of_nonpos`, `quenchStiffness_of_pos`, `quenchMicroWork_eq_half_jump`,
  `quench_meanWork_eq`, `quenchMicroWork_map_eq_withDensity`, `integral_quenchWorkPDF_eq`,
  `quench_jarzynski_phase`, `quench_jarzynski_pdf`, `exp_neg_deltaFreeEnergy_div_T`,
  `quench_jarzynski`, and `quench_energy_jump`: instantaneous quench stiffness jump, average work,
  $\chi^2_1$ pushforward work distribution, Jarzynski equality, and kinetic/potential energy
  partition (Eqs. 4–5, 7–11, 53).
- `delta_meanWork_eq`, `deltaMeanWork_eq_alpha`, `exists_deltaMicroWork_pos`, and
  `exists_deltaMicroWork_neg`: delta-protocol average work and sign indefiniteness (Eqs. 13–14).
- `integral_exp_deltaMicroWork_eq_workMGF`: exact moment-generating function $M_w(t)$ of the
  dimensionless work $w = W / T$ on the convergence strip $1 - \alpha^2(t + t^2) > 0$ (Eq. 15).
- `iteratedDeriv_one_workMGF` through `iteratedDeriv_four_workMGF`, `delta_moment_one_eq` through
  `delta_moment_four_eq`, `delta_variance_eq`, `integral_deltaMicroWork_pow_eq`,
  `integral_deltaMicroWork_pow_one_eq` through `integral_deltaMicroWork_pow_four_eq`: exact
  general-$n$ and higher moments $\mu_1, \dots, \mu_4$ and variance $\sigma^2$ (Eqs. 16–18).
- `workMGF_neg_one` and `delta_jarzynski`: Jarzynski equality
  $\langle e^{-W/T}\rangle = M_w(-1) = 1$ for the cyclic delta protocol (Eq. 19).

## Source correspondence

- Section 1 (`main.tex` lines 91–156): Eqs. (`k_quench`) [Eq. 4], (`W_aux`) [Eq. 5],
  (`dist`) [Eq. 6], (`W_sudden`) [Eq. 7], (`w_dist_quench`) [Eq. 9], and (`JE0`) [Eq. 10].
- Section 2 (`main.tex` lines 178–248): Eqs. (`W_micro`) [Eq. 13], (`work_delta`) [Eq. 14],
  (`mgf`) [Eq. 15], (`moments`) [Eq. 17], variance formula [Eq. 18], and Jarzynski evaluation
  $M_w(-1) = 1$ [Eq. 19].
- Section 5 (`main.tex` lines 550–556): instantaneous quench energy jump [Eq. 53].

## Formalization Notes

None.
-/

namespace Papers.arxiv_2402_12124

open scoped NNReal
open MeasureTheory Set ProbabilityTheory Filter Topology

public section

/-! ### Canonical Phase-Space Equilibrium Measure and Moments -/

private noncomputable def posVar (p : OscillatorParams) : ℝ≥0 :=
  ⟨p.T / p.k₀, div_nonneg p.hT.le p.hk₀.le⟩

private noncomputable def velVar (p : OscillatorParams) : ℝ≥0 :=
  ⟨p.T / p.m, div_nonneg p.hT.le p.hm.le⟩

private lemma coe_posVar (p : OscillatorParams) : (posVar p : ℝ) = p.T / p.k₀ := rfl

private lemma coe_velVar (p : OscillatorParams) : (velVar p : ℝ) = p.T / p.m := rfl

private lemma posVar_ne_zero (p : OscillatorParams) : posVar p ≠ 0 := by
  intro h
  have h1 : (posVar p : ℝ) = 0 := congrArg Subtype.val h
  exact (div_pos p.hT p.hk₀).ne' h1

private lemma velVar_ne_zero (p : OscillatorParams) : velVar p ≠ 0 := by
  intro h
  have h1 : (velVar p : ℝ) = 0 := congrArg Subtype.val h
  exact (div_pos p.hT p.hm).ne' h1

private lemma partitionFunction_pos (p : OscillatorParams) : 0 < partitionFunction p := by
  rw [partitionFunction_def]
  have hm := p.hm
  have hk₀ := p.hk₀
  have hT := p.hT
  positivity

/-- Nonnegativity of the canonical phase-space Boltzmann–Gibbs density $\rho_0(q, v)$. -/
theorem eqPhaseDensity_nonneg (p : OscillatorParams) (qv : ℝ × ℝ) :
    0 ≤ eqPhaseDensity p qv := by
  rw [eqPhaseDensity_def]
  have hZ := partitionFunction_pos p
  positivity

/-- Strict positivity of the canonical phase-space Boltzmann–Gibbs density $\rho_0(q, v)$. -/
theorem eqPhaseDensity_pos (p : OscillatorParams) (qv : ℝ × ℝ) :
    0 < eqPhaseDensity p qv := by
  rw [eqPhaseDensity_def]
  have hZ := partitionFunction_pos p
  positivity

/-- Borel measurability of the canonical phase-space equilibrium density $\rho_0(q, v)$. -/
theorem measurable_eqPhaseDensity (p : OscillatorParams) : Measurable (eqPhaseDensity p) := by
  have h : eqPhaseDensity p = fun qv : ℝ × ℝ ↦
      (partitionFunction p)⁻¹ *
        Real.exp (-p.m * qv.2 ^ 2 / (2 * p.T) - p.k₀ * qv.1 ^ 2 / (2 * p.T)) :=
    funext (eqPhaseDensity_def p)
  rw [h]
  fun_prop

/-- Factorization of the canonical phase-space equilibrium density $\rho_0(q, v)$ into the product
of centered Gaussian densities with variances $T / k_0$ and $T / m$. -/
theorem eqPhaseDensity_eq_mul_gaussianPDFReal (p : OscillatorParams) (qv : ℝ × ℝ) :
    eqPhaseDensity p qv =
      gaussianPDFReal 0 ⟨p.T / p.k₀, div_nonneg p.hT.le p.hk₀.le⟩ qv.1 *
        gaussianPDFReal 0 ⟨p.T / p.m, div_nonneg p.hT.le p.hm.le⟩ qv.2 := by
  change eqPhaseDensity p qv = gaussianPDFReal 0 (posVar p) qv.1 * gaussianPDFReal 0 (velVar p) qv.2
  rw [eqPhaseDensity_def, partitionFunction_def, gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [coe_posVar, coe_velVar, sub_zero]
  have hm := p.hm
  have hk₀ := p.hk₀
  have hT := p.hT
  have h_pref : (2 * Real.pi * p.T / Real.sqrt (p.m * p.k₀))⁻¹ =
      (Real.sqrt (2 * Real.pi * (p.T / p.k₀)))⁻¹ *
        (Real.sqrt (2 * Real.pi * (p.T / p.m)))⁻¹ := by
    rw [← mul_inv, ← Real.sqrt_mul (by positivity)]
    have h1 : (2 * Real.pi * (p.T / p.k₀)) * (2 * Real.pi * (p.T / p.m)) =
        (2 * Real.pi * p.T) ^ 2 / (p.m * p.k₀) := by
      field_simp
    rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity), inv_div]
  have h_exp : Real.exp (-p.m * qv.2 ^ 2 / (2 * p.T) - p.k₀ * qv.1 ^ 2 / (2 * p.T)) =
      Real.exp (-qv.1 ^ 2 / (2 * (p.T / p.k₀))) *
        Real.exp (-qv.2 ^ 2 / (2 * (p.T / p.m))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [h_pref, h_exp]
  ring

private lemma eqPhaseMeasure_eq_prod_var (p : OscillatorParams) :
    eqPhaseMeasure p = (gaussianReal 0 (posVar p)).prod (gaussianReal 0 (velVar p)) := by
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [eqPhaseMeasure_def, gaussianReal_of_var_ne_zero 0 (posVar_ne_zero p),
    gaussianReal_of_var_ne_zero 0 (velVar_ne_zero p),
    withDensity_apply _ (hs.prod ht), withDensity_apply _ hs, withDensity_apply _ ht]
  have h_eq : (fun qv : ℝ × ℝ ↦ ENNReal.ofReal (eqPhaseDensity p qv)) =
      fun qv ↦ gaussianPDF 0 (posVar p) qv.1 * gaussianPDF 0 (velVar p) qv.2 := by
    ext qv
    rw [eqPhaseDensity_eq_mul_gaussianPDFReal]
    change ENNReal.ofReal (gaussianPDFReal 0 (posVar p) qv.1 * gaussianPDFReal 0 (velVar p) qv.2) =
      gaussianPDF 0 (posVar p) qv.1 * gaussianPDF 0 (velVar p) qv.2
    rw [gaussianPDF_def, gaussianPDF_def,
      ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  rw [h_eq, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (μ := volume.restrict s) (ν := volume.restrict t)
      (measurable_gaussianPDF _ _).aemeasurable
      (measurable_gaussianPDF _ _).aemeasurable]

/-- Equivalence of the canonical Boltzmann–Gibbs equilibrium measure `eqPhaseMeasure p` with the
product of centered real Gaussian measures of variances $T / k_0$ and $T / m$. -/
theorem eqPhaseMeasure_eq_prod_gaussianReal (p : OscillatorParams) :
    eqPhaseMeasure p =
      (gaussianReal 0 ⟨p.T / p.k₀, div_nonneg p.hT.le p.hk₀.le⟩).prod
        (gaussianReal 0 ⟨p.T / p.m, div_nonneg p.hT.le p.hm.le⟩) :=
  eqPhaseMeasure_eq_prod_var p

/-- The canonical Boltzmann–Gibbs equilibrium phase-space measure is a probability measure. -/
instance instIsProbabilityMeasureEqPhaseMeasure (p : OscillatorParams) :
    IsProbabilityMeasure (eqPhaseMeasure p) := by
  rw [eqPhaseMeasure_eq_prod_var]
  infer_instance

/-- Normalization $\iint \rho_0(q, v)\,dq\,dv = 1$ of the canonical equilibrium density
(Eq. 6 of `arXiv:2402.12124v1`). -/
theorem integral_eqPhaseDensity_eq_one (p : OscillatorParams) :
    ∫ qv : ℝ × ℝ, eqPhaseDensity p qv = 1 := by
  have h1 : ENNReal.ofReal (∫ qv : ℝ × ℝ, eqPhaseDensity p qv) =
      ∫⁻ qv : ℝ × ℝ, ENNReal.ofReal (eqPhaseDensity p qv) := by
    refine ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ (eqPhaseDensity_nonneg p))
    have h_eq : eqPhaseDensity p =
        fun qv ↦ gaussianPDFReal 0 (posVar p) qv.1 * gaussianPDFReal 0 (velVar p) qv.2 :=
      funext (eqPhaseDensity_eq_mul_gaussianPDFReal p)
    rw [h_eq]
    exact (integrable_gaussianPDFReal 0 (posVar p)).op_fst_snd continuous_mul
      ⟨1, fun x y ↦ by simp [norm_mul]⟩ (integrable_gaussianPDFReal 0 (velVar p))
  have h2 : ∫⁻ qv : ℝ × ℝ, ENNReal.ofReal (eqPhaseDensity p qv) = 1 := by
    have := measure_univ (μ := eqPhaseMeasure p)
    rwa [eqPhaseMeasure_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at this
  rw [h2, ← ENNReal.ofReal_one] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (eqPhaseDensity_nonneg p)) zero_le_one).mp h1

/-- Phase-space integration weighted by $\rho_0(q, v)$ equals integration against
`eqPhaseMeasure p`. -/
theorem integral_mul_eqPhaseDensity_eq_integral (p : OscillatorParams) (g : ℝ × ℝ → ℝ) :
    ∫ qv, g qv * eqPhaseDensity p qv = ∫ qv, g qv ∂(eqPhaseMeasure p) := by
  rw [eqPhaseMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_eqPhaseDensity p).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun qv ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (eqPhaseDensity_nonneg p qv), smul_eq_mul, mul_comm]

private lemma integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) = v := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa [integral_id_gaussianReal] using h

private lemma integrable_pow_gaussianReal_zero (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (gaussianReal 0 v) := by
  simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (μ := gaussianReal 0 v) (X := id) (v := 0) (by simp) n

/-- Equilibrium mean position $\langle q \rangle = 0$. -/
theorem integral_pos_mul_eqPhaseDensity (p : OscillatorParams) :
    ∫ qv, qv.1 * eqPhaseDensity p qv = 0 := by
  rw [integral_mul_eqPhaseDensity_eq_integral, eqPhaseMeasure_eq_prod_var]
  have h1 : (fun qv : ℝ × ℝ ↦ qv.1) = fun qv ↦ qv.1 * (1 : ℝ) := funext fun qv ↦ (mul_one _).symm
  rw [h1, integral_prod_mul (L := ℝ) (fun q : ℝ ↦ q) (fun _ : ℝ ↦ (1 : ℝ))]
  simp [integral_id_gaussianReal]

/-- Equilibrium mean velocity $\langle v \rangle = 0$. -/
theorem integral_vel_mul_eqPhaseDensity (p : OscillatorParams) :
    ∫ qv, qv.2 * eqPhaseDensity p qv = 0 := by
  rw [integral_mul_eqPhaseDensity_eq_integral, eqPhaseMeasure_eq_prod_var]
  have h1 : (fun qv : ℝ × ℝ ↦ qv.2) = fun qv ↦ (1 : ℝ) * qv.2 := funext fun qv ↦ (one_mul _).symm
  rw [h1, integral_prod_mul (L := ℝ) (fun _ : ℝ ↦ (1 : ℝ)) (fun v : ℝ ↦ v)]
  simp [integral_id_gaussianReal]

/-- Vanishing equilibrium position–velocity correlation $\langle q v \rangle = 0$. -/
theorem integral_pos_mul_vel_mul_eqPhaseDensity (p : OscillatorParams) :
    ∫ qv, qv.1 * qv.2 * eqPhaseDensity p qv = 0 := by
  rw [integral_mul_eqPhaseDensity_eq_integral, eqPhaseMeasure_eq_prod_var,
    integral_prod_mul (L := ℝ) (fun q : ℝ ↦ q) (fun v : ℝ ↦ v)]
  simp [integral_id_gaussianReal]

/-- Equilibrium mean-square displacement $\langle q^2 \rangle = T / k_0$. -/
theorem integral_pos_sq_mul_eqPhaseDensity (p : OscillatorParams) :
    ∫ qv, qv.1 ^ 2 * eqPhaseDensity p qv = p.T / p.k₀ := by
  rw [integral_mul_eqPhaseDensity_eq_integral, eqPhaseMeasure_eq_prod_var]
  have h1 : (fun qv : ℝ × ℝ ↦ qv.1 ^ 2) = fun qv ↦ qv.1 ^ 2 * (1 : ℝ) :=
    funext fun qv ↦ (mul_one _).symm
  rw [h1, integral_prod_mul (L := ℝ) (fun q : ℝ ↦ q ^ 2) (fun _ : ℝ ↦ (1 : ℝ))]
  simp [integral_sq_gaussianReal_zero, coe_posVar]

/-- Equilibrium mean-square velocity $\langle v^2 \rangle = T / m$. -/
theorem integral_vel_sq_mul_eqPhaseDensity (p : OscillatorParams) :
    ∫ qv, qv.2 ^ 2 * eqPhaseDensity p qv = p.T / p.m := by
  rw [integral_mul_eqPhaseDensity_eq_integral, eqPhaseMeasure_eq_prod_var]
  have h1 : (fun qv : ℝ × ℝ ↦ qv.2 ^ 2) = fun qv ↦ (1 : ℝ) * qv.2 ^ 2 :=
    funext fun qv ↦ (one_mul _).symm
  rw [h1, integral_prod_mul (L := ℝ) (fun _ : ℝ ↦ (1 : ℝ)) (fun v : ℝ ↦ v ^ 2)]
  simp [integral_sq_gaussianReal_zero, coe_velVar]

/-! ### Section 1: Instantaneous Quench Work Statistics and Jarzynski Equality -/

/-- Equilibrium average work $\langle W \rangle = \frac{k_1 - k_0}{k_0}\frac{T}{2}$ for the
instantaneous quench protocol (Eq. 7 of `arXiv:2402.12124v1`). -/
theorem quench_meanWork_eq (p : QuenchProtocolParams) :
    ∫ qv, quenchMicroWork p qv.1 * eqPhaseDensity p.toOscillatorParams qv = quenchMeanWork p := by
  have h_eq : (fun qv : ℝ × ℝ ↦ quenchMicroWork p qv.1 * eqPhaseDensity p.toOscillatorParams qv) =
      fun qv ↦ ((p.k₁ - p.k₀) / 2) * (qv.1 ^ 2 * eqPhaseDensity p.toOscillatorParams qv) := by
    ext qv
    rw [quenchMicroWork_def]
    ring
  rw [h_eq, integral_const_mul, integral_pos_sq_mul_eqPhaseDensity, quenchMeanWork_def]
  ring

/-- Pre-quench stiffness $k(t) = k_0$ for $t \le 0$ (Eq. 4 of `arXiv:2402.12124v1`). -/
theorem quenchStiffness_of_nonpos (p : QuenchProtocolParams) {t : ℝ} (ht : t ≤ 0) :
    quenchStiffness p t = p.k₀ := by
  rw [quenchStiffness_def, heavisideStep_def, ite_eq_right (not_lt.mpr ht)]
  ring

/-- Post-quench stiffness $k(t) = k_1$ for $t > 0$ (Eq. 4 of `arXiv:2402.12124v1`). -/
theorem quenchStiffness_of_pos (p : QuenchProtocolParams) {t : ℝ} (ht : 0 < t) :
    quenchStiffness p t = p.k₁ := by
  rw [quenchStiffness_def, heavisideStep_def, ite_eq_left ht]
  ring

/-- Instantaneous quench work expressed directly via the stiffness jump
$k(t_+) - k(t_-)$ for $t_- \le 0 < t_+$ (Eqs. 4–5a of `arXiv:2402.12124v1`). -/
theorem quenchMicroWork_eq_half_jump (p : QuenchProtocolParams) {t₀ t₁ : ℝ}
    (ht₀ : t₀ ≤ 0) (ht₁ : 0 < t₁) (q : ℝ) :
    (quenchStiffness p t₁ - quenchStiffness p t₀) / 2 * q ^ 2 = quenchMicroWork p q := by
  rw [quenchStiffness_of_pos p ht₁, quenchStiffness_of_nonpos p ht₀, quenchMicroWork_def]

private lemma measurable_quenchMicroWork (p : QuenchProtocolParams) :
    Measurable (quenchMicroWork p) := by
  have h : quenchMicroWork p = fun q : ℝ ↦ (p.k₁ - p.k₀) / 2 * q ^ 2 :=
    funext (quenchMicroWork_def p)
  rw [h]
  fun_prop

private lemma quenchWorkPDF_nonneg (p : QuenchProtocolParams) (W : ℝ) :
    0 ≤ quenchWorkPDF p W := by
  rw [quenchWorkPDF_def]
  dsimp only
  split_ifs <;> positivity

private lemma measurable_quenchWorkPDF (p : QuenchProtocolParams) :
    Measurable (quenchWorkPDF p) := by
  have h : quenchWorkPDF p = fun W : ℝ ↦
      if 0 < W / quenchMeanWork p then
        (1 / Real.sqrt (2 * Real.pi * quenchMeanWork p * W)) *
          Real.exp (-W / (2 * quenchMeanWork p))
      else 0 :=
    funext (quenchWorkPDF_def p)
  rw [h]
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    (by fun_prop) measurable_const

private lemma quenchWorkPDF_of_pos_ratio (p : QuenchProtocolParams) {W : ℝ}
    (hW : 0 < W / quenchMeanWork p) :
    quenchWorkPDF p W =
      (1 / Real.sqrt (2 * Real.pi * quenchMeanWork p * W)) *
        Real.exp (-W / (2 * quenchMeanWork p)) := by
  rw [quenchWorkPDF_def]
  dsimp only
  exact ite_eq_left hW

private lemma quenchWorkPDF_of_nonpos_ratio (p : QuenchProtocolParams) {W : ℝ}
    (hW : ¬ 0 < W / quenchMeanWork p) :
    quenchWorkPDF p W = 0 := by
  rw [quenchWorkPDF_def]
  dsimp only
  exact ite_eq_right hW

private lemma quenchWorkPDF_eq_scaled_gaussian (p : QuenchProtocolParams) {c W : ℝ}
    (hc : c = (p.k₁ - p.k₀) / 2) (hW : 0 < W / c) :
    quenchWorkPDF p W =
      |c|⁻¹ * (gaussianPDFReal 0 (posVar p.toOscillatorParams) (Real.sqrt (W / c)) /
        Real.sqrt (W / c)) := by
  have hk₀ := p.hk₀
  have hT := p.hT
  have hwBar : quenchMeanWork p = c * (p.T / p.k₀) := by
    rw [quenchMeanWork_def, hc]
    ring
  have hW_ratio : 0 < W / quenchMeanWork p := by
    rw [hwBar, ← div_div]
    exact div_pos hW (div_pos hT hk₀)
  rw [quenchWorkPDF_of_pos_ratio p hW_ratio, gaussianPDFReal_def, coe_posVar]
  simp only [sub_zero]
  have hWc_pos : 0 < W / c := hW
  have hsqrt_pos : 0 < Real.sqrt (W / c) := Real.sqrt_pos.mpr hWc_pos
  rw [Real.sq_sqrt hWc_pos.le]
  have hexp : -W / (2 * quenchMeanWork p) = -(W / c) / (2 * (p.T / p.k₀)) := by
    rw [hwBar]
    field_simp
  rw [hexp]
  have hpref : 1 / Real.sqrt (2 * Real.pi * quenchMeanWork p * W) =
      |c|⁻¹ * ((Real.sqrt (2 * Real.pi * (p.T / p.k₀)))⁻¹ / Real.sqrt (W / c)) := by
    have hprod : 2 * Real.pi * quenchMeanWork p * W =
        c ^ 2 * ((2 * Real.pi * (p.T / p.k₀)) * (W / c)) := by
      rw [hwBar]
      field_simp
    rw [hprod, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
      Real.sqrt_mul (by positivity)]
    field_simp
  rw [hpref]
  ring

private lemma integrable_quenchWorkPDF (p : QuenchProtocolParams) (hk : p.k₁ ≠ p.k₀) :
    Integrable (quenchWorkPDF p) := by
  have hwBar_ne : quenchMeanWork p ≠ 0 := by
    rw [quenchMeanWork_def]
    exact mul_ne_zero (div_ne_zero (sub_ne_zero.mpr hk) p.hk₀.ne') (half_pos p.hT).ne'
  have h_gamma : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ ((1 / 2 : ℝ) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)
  rcases lt_or_gt_of_ne hwBar_ne with hw_neg | hw_pos
  · set b : ℝ := -quenchMeanWork p
    have hb : 0 < b := neg_pos.mpr hw_neg
    set r : ℝ := (2 * b)⁻¹
    have hr : 0 < r := inv_pos.mpr (by positivity)
    have h_ioi :
        IntegrableOn (fun x : ℝ ↦ Real.exp (-(r * x)) * (r * x) ^ ((1 / 2 : ℝ) - 1)) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff
        (fun x : ℝ ↦ Real.exp (-x) * x ^ ((1 / 2 : ℝ) - 1)) 0 hr).mpr (by simpa using h_gamma)
    have h_iio : IntegrableOn (quenchWorkPDF p) (Iio 0) := by
      rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding]
      simp only [Function.comp_def, neg_preimage, neg_Iio, neg_zero]
      refine IntegrableOn.congr_fun
        (h_ioi.const_mul (r ^ (1 / 2 : ℝ) / Real.sqrt (2 * Real.pi * b)))
        (fun x hx ↦ ?_) measurableSet_Ioi
      have hx_pos : 0 < x := hx
      have hratio : 0 < (-x) / quenchMeanWork p :=
        div_pos_of_neg_of_neg (neg_lt_zero.mpr hx_pos) hw_neg
      rw [quenchWorkPDF_of_pos_ratio p hratio]
      have h1 : 2 * Real.pi * quenchMeanWork p * (-x) = (2 * Real.pi * b) * x := by
        dsimp only [b]; ring
      have h2 : -(-x) / (2 * quenchMeanWork p) = -(r * x) := by
        dsimp only [r, b]; field_simp
      have hexp_eq : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      rw [h1, h2, hexp_eq, Real.mul_rpow hr.le hx_pos.le,
        Real.rpow_neg hr.le (1 / 2 : ℝ), Real.rpow_neg hx_pos.le (1 / 2 : ℝ),
        ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two]
      field_simp
    rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
    refine ⟨h_iio, (integrableOn_zero (μ := volume) (s := Ici 0)).congr_fun (fun W hW ↦ ?_)
      measurableSet_Ici⟩
    exact (quenchWorkPDF_of_nonpos_ratio p
      (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hW hw_neg.le))).symm
  · set b : ℝ := quenchMeanWork p
    have hb : 0 < b := hw_pos
    set r : ℝ := (2 * b)⁻¹
    have hr : 0 < r := inv_pos.mpr (by positivity)
    have h_ioi :
        IntegrableOn (fun x : ℝ ↦ Real.exp (-(r * x)) * (r * x) ^ ((1 / 2 : ℝ) - 1)) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff
        (fun x : ℝ ↦ Real.exp (-x) * x ^ ((1 / 2 : ℝ) - 1)) 0 hr).mpr (by simpa using h_gamma)
    have h_pos_int : IntegrableOn (quenchWorkPDF p) (Ioi 0) := by
      refine IntegrableOn.congr_fun
        (h_ioi.const_mul (r ^ (1 / 2 : ℝ) / Real.sqrt (2 * Real.pi * b)))
        (fun x hx ↦ ?_) measurableSet_Ioi
      have hx_pos : 0 < x := hx
      have hratio : 0 < x / quenchMeanWork p := div_pos hx_pos hb
      rw [quenchWorkPDF_of_pos_ratio p hratio]
      have h2 : -x / (2 * quenchMeanWork p) = -(r * x) := by
        dsimp only [r, b]; field_simp
      have hexp_eq : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      rw [h2, hexp_eq, Real.mul_rpow hr.le hx_pos.le,
        Real.rpow_neg hr.le (1 / 2 : ℝ), Real.rpow_neg hx_pos.le (1 / 2 : ℝ),
        ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), ← Real.sqrt_eq_rpow]
      dsimp only [b]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two]
      field_simp
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    refine ⟨(integrableOn_zero (μ := volume) (s := Iic 0)).congr_fun (fun W hW ↦ ?_)
      measurableSet_Iic, h_pos_int⟩
    exact (quenchWorkPDF_of_nonpos_ratio p
      (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg hW hb.le))).symm

private lemma integral_Ioi_scale_mul {d : ℝ} (hd : 0 < d) (H : ℝ → ℝ) :
    ∫ W in Ioi (0 : ℝ), H W = d * ∫ u in Ioi (0 : ℝ), H (d * u) := by
  have himg : (d * ·) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext W
    simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨u, hu, hW⟩ ↦ hW ▸ mul_pos hd hu, fun hW ↦ ⟨W / d, div_pos hW hd, ?_⟩⟩
    exact mul_div_cancel₀ W hd.ne'
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (d * ·) d (Ioi (0 : ℝ)) u := fun u _ ↦
    ((hasDerivAt_id u).const_mul d |>.congr_deriv (mul_one d)).hasDerivWithinAt
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv
    ((mul_right_injective₀ hd.ne').injOn) H
  rw [himg] at h
  rw [h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [abs_of_pos hd, smul_eq_mul]

private lemma setIntegral_gaussianPDFReal_quench_pos (p : QuenchProtocolParams) (hk : p.k₁ ≠ p.k₀)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ q in quenchMicroWork p ⁻¹' s,
      gaussianPDFReal 0 (posVar p.toOscillatorParams) q =
      ∫ W in s, quenchWorkPDF p W := by
  set g : ℝ → ℝ := gaussianPDFReal 0 (posVar p.toOscillatorParams)
  set c : ℝ := (p.k₁ - p.k₀) / 2
  have hc_ne : c ≠ 0 := div_ne_zero (sub_ne_zero.mpr hk) two_ne_zero
  have h_even : ∀ q, g (-q) = g q := by
    intro q
    simp [g, gaussianPDFReal_def]
  have h_pre_even : ∀ q, (-q ∈ quenchMicroWork p ⁻¹' s) ↔ (q ∈ quenchMicroWork p ⁻¹' s) := by
    intro q
    simp [quenchMicroWork_def]
  have h_meas_pre : MeasurableSet (quenchMicroWork p ⁻¹' s) :=
    hs.preimage (measurable_quenchMicroWork p)
  have h_split : ∫ q in quenchMicroWork p ⁻¹' s, g q =
      2 * ∫ q in (quenchMicroWork p ⁻¹' s) ∩ Ioi 0, g q := by
    have h1 : ∫ q in quenchMicroWork p ⁻¹' s, g q =
        ∫ q, (quenchMicroWork p ⁻¹' s).indicator g q :=
      (integral_indicator h_meas_pre).symm
    rw [h1, ← integral_add_compl measurableSet_Ioi
      ((integrable_gaussianPDFReal 0 (posVar p.toOscillatorParams)).indicator h_meas_pre)]
    · have h_compl : ∫ q in (Ioi (0 : ℝ))ᶜ, (quenchMicroWork p ⁻¹' s).indicator g q =
          ∫ q in Iio (0 : ℝ), (quenchMicroWork p ⁻¹' s).indicator g q := by
        rw [compl_Ioi, integral_Iic_eq_integral_Iio]
      have h_neg : ∫ q in Iio (0 : ℝ), (quenchMicroWork p ⁻¹' s).indicator g q =
          ∫ q in Ioi (0 : ℝ), (quenchMicroWork p ⁻¹' s).indicator g q := by
        have h0 := integral_comp_neg_Ioi (0 : ℝ) ((quenchMicroWork p ⁻¹' s).indicator g)
        rw [neg_zero, integral_Iic_eq_integral_Iio] at h0
        rw [← h0]
        refine setIntegral_congr_fun measurableSet_Ioi fun q _ ↦ ?_
        by_cases hq : q ∈ quenchMicroWork p ⁻¹' s
        · have hnq : -q ∈ quenchMicroWork p ⁻¹' s := (h_pre_even q).mpr hq
          rw [Set.indicator_of_mem hnq, Set.indicator_of_mem hq, h_even q]
        · have hnq : -q ∉ quenchMicroWork p ⁻¹' s := fun h ↦ hq ((h_pre_even q).mp h)
          rw [Set.indicator_of_notMem hnq, Set.indicator_of_notMem hq]
      rw [h_compl, h_neg, two_mul, integral_indicator h_meas_pre,
        Measure.restrict_restrict h_meas_pre]
  have h_sq : 2 * ∫ q in (quenchMicroWork p ⁻¹' s) ∩ Ioi 0, g q =
      ∫ u in Ioi (0 : ℝ),
        ((fun u ↦ c * u) ⁻¹' s).indicator (fun u ↦ g (Real.sqrt u) / Real.sqrt u) u := by
    have h_rpow := integral_comp_rpow_Ioi_of_pos
      (g := ((fun u ↦ c * u) ⁻¹' s).indicator (fun u ↦ g (Real.sqrt u) / Real.sqrt u)) zero_lt_two
    rw [← Measure.restrict_restrict h_meas_pre, ← integral_indicator h_meas_pre,
      ← integral_const_mul]
    symm
    rw [← h_rpow]
    refine setIntegral_congr_fun measurableSet_Ioi fun q hq ↦ ?_
    have hq_pos : 0 < q := hq
    have hq2 : q ^ (2 : ℝ) = q ^ 2 := Real.rpow_two q
    have hderiv : (2 : ℝ) * q ^ ((2 : ℝ) - 1) = 2 * q := by norm_num
    rw [smul_eq_mul, hderiv, hq2]
    have hmem : (c * q ^ 2 ∈ s) ↔ (q ∈ quenchMicroWork p ⁻¹' s) := by
      simp [c, quenchMicroWork_def]
    by_cases hqs : q ∈ quenchMicroWork p ⁻¹' s
    · have hcs : q ^ 2 ∈ (fun u ↦ c * u) ⁻¹' s := hmem.mpr hqs
      rw [Set.indicator_of_mem hqs, Set.indicator_of_mem hcs, Real.sqrt_sq hq_pos.le]
      field_simp
    · have hcs : q ^ 2 ∉ (fun u ↦ c * u) ⁻¹' s := fun h ↦ hqs (hmem.mp h)
      rw [Set.indicator_of_notMem hqs, Set.indicator_of_notMem hcs]
      simp only [mul_zero]
  rw [h_split, h_sq]
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · set d : ℝ := -c
    have hd_pos : 0 < d := neg_pos.mpr hc_neg
    let H : ℝ → ℝ := ((- ·) ⁻¹' s).indicator
      (fun W ↦ d⁻¹ * (g (Real.sqrt (W / d)) / Real.sqrt (W / d)))
    have h_rewrite_u :
        ∫ u in Ioi (0 : ℝ),
          ((fun u ↦ c * u) ⁻¹' s).indicator (fun u ↦ g (Real.sqrt u) / Real.sqrt u) u =
        d * ∫ u in Ioi (0 : ℝ), H (d * u) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      have hu_eq : d * u / d = u := mul_div_cancel_left₀ u hd_pos.ne'
      have hmem : (-(d * u) ∈ s) ↔ (c * u ∈ s) := by
        have : -(d * u) = c * u := by dsimp only [d]; ring
        rw [this]
      by_cases hcu : c * u ∈ s
      · have hdu : d * u ∈ (- ·) ⁻¹' s := hmem.mpr hcu
        have hcu' : u ∈ (fun u ↦ c * u) ⁻¹' s := hcu
        dsimp only [H]
        rw [Set.indicator_of_mem hcu', Set.indicator_of_mem hdu, hu_eq, ← mul_assoc,
          mul_inv_cancel₀ hd_pos.ne', one_mul]
      · have hdu : d * u ∉ (- ·) ⁻¹' s := fun h ↦ hcu (hmem.mp h)
        have hcu' : u ∉ (fun u ↦ c * u) ⁻¹' s := hcu
        dsimp only [H]
        rw [Set.indicator_of_notMem hcu', Set.indicator_of_notMem hdu, mul_zero]
    have h_scale : d * ∫ u in Ioi (0 : ℝ), H (d * u) = ∫ W in Ioi (0 : ℝ), H W :=
      (integral_Ioi_scale_mul hd_pos H).symm
    have h_neg_ioi :
        ∫ W in Ioi (0 : ℝ), H W = ∫ W in Iio (0 : ℝ), s.indicator (quenchWorkPDF p) W := by
      have himg : (fun x : ℝ ↦ -x) '' Iio (0 : ℝ) = Ioi (0 : ℝ) := by
        simp
      have h := integral_image_eq_integral_abs_deriv_smul (measurableSet_Iio (a := (0 : ℝ)))
        (fun W _ ↦ (hasDerivAt_neg W).hasDerivWithinAt) (neg_injective.injOn) H
      rw [himg] at h
      rw [h]
      refine setIntegral_congr_fun measurableSet_Iio fun W hW ↦ ?_
      have hW_neg : W < 0 := hW
      have hW_div : 0 < W / c := div_pos_of_neg_of_neg hW_neg hc_neg
      have h_pdf := quenchWorkPDF_eq_scaled_gaussian p rfl hW_div
      have habs : |c| = d := abs_of_neg hc_neg
      have hWd : (-W) / d = W / c := by
        dsimp only [d]
        field_simp
      simp only [abs_neg, abs_one, one_smul]
      by_cases hWs : W ∈ s
      · have hnegW : -W ∈ (- ·) ⁻¹' s := by simp [hWs]
        dsimp only [H]
        rw [Set.indicator_of_mem hnegW, Set.indicator_of_mem hWs, h_pdf, habs, hWd]
      · have hnegW : -W ∉ (- ·) ⁻¹' s := by simp [hWs]
        dsimp only [H]
        rw [Set.indicator_of_notMem hnegW, Set.indicator_of_notMem hWs]
    rw [h_rewrite_u, h_scale, h_neg_ioi, ← integral_indicator hs]
    symm
    rw [← integral_add_compl measurableSet_Iio ((integrable_quenchWorkPDF p hk).indicator hs)]
    · have h_zero : ∫ W in (Iio (0 : ℝ))ᶜ, s.indicator (quenchWorkPDF p) W = 0 := by
        rw [setIntegral_congr_fun measurableSet_Iio.compl (fun W hW ↦ ?_), integral_zero]
        simp only [mem_compl_iff, mem_Iio, not_lt] at hW
        by_cases hWs : W ∈ s
        · rw [Set.indicator_of_mem hWs]
          refine quenchWorkPDF_of_nonpos_ratio p ?_
          have hwBar_neg : quenchMeanWork p < 0 := by
            rw [quenchMeanWork_def]
            have : p.k₁ - p.k₀ < 0 := by linarith [show (p.k₁ - p.k₀) / 2 < 0 from hc_neg]
            exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos this p.hk₀) (half_pos p.hT)
          exact not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hW hwBar_neg.le)
        · rw [Set.indicator_of_notMem hWs]
      rw [h_zero, add_zero]
  · let H : ℝ → ℝ := s.indicator
      (fun W ↦ c⁻¹ * (g (Real.sqrt (W / c)) / Real.sqrt (W / c)))
    have h_rewrite_u :
        ∫ u in Ioi (0 : ℝ),
          ((fun u ↦ c * u) ⁻¹' s).indicator (fun u ↦ g (Real.sqrt u) / Real.sqrt u) u =
        c * ∫ u in Ioi (0 : ℝ), H (c * u) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      have hu_eq : c * u / c = u := mul_div_cancel_left₀ u hc_pos.ne'
      by_cases hcu : c * u ∈ s
      · have hcu' : u ∈ (fun u ↦ c * u) ⁻¹' s := hcu
        dsimp only [H]
        rw [Set.indicator_of_mem hcu', Set.indicator_of_mem hcu, hu_eq, ← mul_assoc,
          mul_inv_cancel₀ hc_pos.ne', one_mul]
      · have hcu' : u ∉ (fun u ↦ c * u) ⁻¹' s := hcu
        dsimp only [H]
        rw [Set.indicator_of_notMem hcu', Set.indicator_of_notMem hcu, mul_zero]
    have h_scale : c * ∫ u in Ioi (0 : ℝ), H (c * u) = ∫ W in Ioi (0 : ℝ), H W :=
      (integral_Ioi_scale_mul hc_pos H).symm
    have h_match :
        ∫ W in Ioi (0 : ℝ), H W = ∫ W in Ioi (0 : ℝ), s.indicator (quenchWorkPDF p) W := by
      refine setIntegral_congr_fun measurableSet_Ioi fun W hW ↦ ?_
      have hW_pos : 0 < W := hW
      have hW_div : 0 < W / c := div_pos hW_pos hc_pos
      have h_pdf := quenchWorkPDF_eq_scaled_gaussian p rfl hW_div
      have habs : |c| = c := abs_of_pos hc_pos
      by_cases hWs : W ∈ s
      · dsimp only [H]
        rw [Set.indicator_of_mem hWs, Set.indicator_of_mem hWs, h_pdf, habs]
      · dsimp only [H]
        rw [Set.indicator_of_notMem hWs, Set.indicator_of_notMem hWs]
    rw [h_rewrite_u, h_scale, h_match, ← integral_indicator hs]
    symm
    rw [← integral_add_compl measurableSet_Ioi ((integrable_quenchWorkPDF p hk).indicator hs)]
    · have h_zero : ∫ W in (Ioi (0 : ℝ))ᶜ, s.indicator (quenchWorkPDF p) W = 0 := by
        rw [setIntegral_congr_fun measurableSet_Ioi.compl (fun W hW ↦ ?_), integral_zero]
        simp only [mem_compl_iff, mem_Ioi, not_lt] at hW
        by_cases hWs : W ∈ s
        · rw [Set.indicator_of_mem hWs]
          refine quenchWorkPDF_of_nonpos_ratio p ?_
          have hwBar_pos : 0 < quenchMeanWork p := by
            rw [quenchMeanWork_def]
            have : 0 < p.k₁ - p.k₀ := by linarith [show 0 < (p.k₁ - p.k₀) / 2 from hc_pos]
            exact mul_pos (div_pos this p.hk₀) (half_pos p.hT)
          exact not_lt.mpr (div_nonpos_of_nonpos_of_nonneg hW hwBar_pos.le)
        · rw [Set.indicator_of_notMem hWs]
      rw [h_zero, add_zero]

/-- Pushforward distribution of the instantaneous quench work $W = \frac{1}{2}(k_1 - k_0)q^2$
under the canonical equilibrium phase-space measure equals the scaled $\chi^2_1$ density
`quenchWorkPDF p` when $k_1 \neq k_0$ (Eq. 9 of `arXiv:2402.12124v1`). -/
theorem quenchMicroWork_map_eq_withDensity (p : QuenchProtocolParams) (hk : p.k₁ ≠ p.k₀) :
    (eqPhaseMeasure p.toOscillatorParams).map (fun qv ↦ quenchMicroWork p qv.1) =
      volume.withDensity fun W ↦ ENNReal.ofReal (quenchWorkPDF p W) := by
  have h_comp : (fun qv : ℝ × ℝ ↦ quenchMicroWork p qv.1) =
      (quenchMicroWork p) ∘ Prod.fst := rfl
  have h_meas_W : Measurable (quenchMicroWork p) := measurable_quenchMicroWork p
  rw [h_comp, ← Measure.map_map h_meas_W measurable_fst,
    eqPhaseMeasure_eq_prod_var, Measure.map_fst_prod, measure_univ, one_smul]
  ext s hs
  rw [Measure.map_apply h_meas_W hs,
    gaussianReal_apply 0 (posVar_ne_zero p.toOscillatorParams) (quenchMicroWork p ⁻¹' s),
    withDensity_apply _ hs]
  have h1 : ENNReal.ofReal (∫ q in quenchMicroWork p ⁻¹' s,
      gaussianPDFReal 0 (posVar p.toOscillatorParams) q) =
      ∫⁻ q in quenchMicroWork p ⁻¹' s,
        gaussianPDF 0 (posVar p.toOscillatorParams) q := by
    simp only [gaussianPDF_def]
    exact ofReal_integral_eq_lintegral_ofReal
      (integrable_gaussianPDFReal 0 (posVar p.toOscillatorParams)).restrict
      (ae_of_all _ (gaussianPDFReal_nonneg _ _))
  have h2 : ENNReal.ofReal (∫ W in s, quenchWorkPDF p W) =
      ∫⁻ W in s, ENNReal.ofReal (quenchWorkPDF p W) :=
    ofReal_integral_eq_lintegral_ofReal (integrable_quenchWorkPDF p hk).restrict
      (ae_of_all _ (quenchWorkPDF_nonneg p))
  rw [← h1, ← h2, setIntegral_gaussianPDFReal_quench_pos p hk hs]

/-- Equivalence between expectation against `quenchWorkPDF p` and phase-space equilibrium
expectation for any measurable observable $g : \mathbb{R} \to \mathbb{R}$ when $k_1 \neq k_0$. -/
theorem integral_quenchWorkPDF_eq (p : QuenchProtocolParams) (hk : p.k₁ ≠ p.k₀) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g volume) :
    ∫ W, g W * quenchWorkPDF p W =
      ∫ qv, g (quenchMicroWork p qv.1) * eqPhaseDensity p.toOscillatorParams qv := by
  have h_lhs : ∫ W, g W * quenchWorkPDF p W =
      ∫ W, g W ∂(volume.withDensity fun W ↦ ENNReal.ofReal (quenchWorkPDF p W)) := by
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_quenchWorkPDF p).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun W ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (quenchWorkPDF_nonneg p W), smul_eq_mul, mul_comm]
  have h_meas_f : Measurable (fun qv : ℝ × ℝ ↦ quenchMicroWork p qv.1) :=
    (measurable_quenchMicroWork p).comp measurable_fst
  rw [h_lhs, ← quenchMicroWork_map_eq_withDensity p hk,
    integral_map h_meas_f.aemeasurable
      (hg.mono_ac (withDensity_absolutelyContinuous _ _ |> fun h ↦ by
        rwa [quenchMicroWork_map_eq_withDensity p hk])),
    ← integral_mul_eqPhaseDensity_eq_integral]

/-- Normalization $\int_{-\infty}^\infty f(W)\,dW = 1$ of the quench work density when
$k_1 \neq k_0$. -/
theorem integral_quenchWorkPDF_eq_one (p : QuenchProtocolParams) (hk : p.k₁ ≠ p.k₀) :
    ∫ W, quenchWorkPDF p W = 1 := by
  have h := integral_quenchWorkPDF_eq p hk (g := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
  simpa [integral_eqPhaseDensity_eq_one] using h

/-- Phase-space Jarzynski expectation $\langle e^{-W/T}\rangle = \sqrt{k_0 / k_1}$ for the
instantaneous quench (Eq. 11 of `arXiv:2402.12124v1`). -/
theorem quench_jarzynski_phase (p : QuenchProtocolParams) :
    ∫ qv, Real.exp (-quenchMicroWork p qv.1 / p.T) * eqPhaseDensity p.toOscillatorParams qv =
      Real.sqrt (p.k₀ / p.k₁) := by
  have hm := p.hm
  have hk₀ := p.hk₀
  have hk₁ := p.hk₁
  have hT := p.hT
  have h_eq : (fun qv : ℝ × ℝ ↦
      Real.exp (-quenchMicroWork p qv.1 / p.T) * eqPhaseDensity p.toOscillatorParams qv) =
      fun qv ↦ ((partitionFunction p.toOscillatorParams)⁻¹ *
        Real.exp (-(p.k₁ / (2 * p.T)) * qv.1 ^ 2)) *
        Real.exp (-(p.m / (2 * p.T)) * qv.2 ^ 2) := by
    ext qv
    rw [quenchMicroWork_def, eqPhaseDensity_def]
    have h_exp : Real.exp (-((p.k₁ - p.k₀) / 2 * qv.1 ^ 2) / p.T) *
        Real.exp (-p.m * qv.2 ^ 2 / (2 * p.T) - p.k₀ * qv.1 ^ 2 / (2 * p.T)) =
        Real.exp (-(p.k₁ / (2 * p.T)) * qv.1 ^ 2) *
          Real.exp (-(p.m / (2 * p.T)) * qv.2 ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    calc Real.exp (-((p.k₁ - p.k₀) / 2 * qv.1 ^ 2) / p.T) *
          ((partitionFunction p.toOscillatorParams)⁻¹ *
            Real.exp (-p.m * qv.2 ^ 2 / (2 * p.T) - p.k₀ * qv.1 ^ 2 / (2 * p.T)))
        = (partitionFunction p.toOscillatorParams)⁻¹ *
            (Real.exp (-((p.k₁ - p.k₀) / 2 * qv.1 ^ 2) / p.T) *
              Real.exp (-p.m * qv.2 ^ 2 / (2 * p.T) - p.k₀ * qv.1 ^ 2 / (2 * p.T))) := by ring
      _ = (partitionFunction p.toOscillatorParams)⁻¹ *
            (Real.exp (-(p.k₁ / (2 * p.T)) * qv.1 ^ 2) *
              Real.exp (-(p.m / (2 * p.T)) * qv.2 ^ 2)) := by rw [h_exp]
      _ = ((partitionFunction p.toOscillatorParams)⁻¹ *
            Real.exp (-(p.k₁ / (2 * p.T)) * qv.1 ^ 2)) *
            Real.exp (-(p.m / (2 * p.T)) * qv.2 ^ 2) := by ring
  rw [h_eq, Measure.volume_eq_prod,
    integral_prod_mul (L := ℝ)
      (fun q : ℝ ↦ (partitionFunction p.toOscillatorParams)⁻¹ *
        Real.exp (-(p.k₁ / (2 * p.T)) * q ^ 2))
      (fun v : ℝ ↦ Real.exp (-(p.m / (2 * p.T)) * v ^ 2)),
    integral_const_mul, integral_gaussian (p.k₁ / (2 * p.T)),
    integral_gaussian (p.m / (2 * p.T)), partitionFunction_def]
  have h1 : Real.pi / (p.k₁ / (2 * p.T)) = 2 * Real.pi * p.T / p.k₁ := by field_simp
  have h2 : Real.pi / (p.m / (2 * p.T)) = 2 * Real.pi * p.T / p.m := by field_simp
  rw [h1, h2, mul_assoc, ← Real.sqrt_mul (by positivity)]
  have h3 : (2 * Real.pi * p.T / p.k₁) * (2 * Real.pi * p.T / p.m) =
      (2 * Real.pi * p.T) ^ 2 / (p.m * p.k₁) := by field_simp
  rw [h3, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have h4 : (2 * Real.pi * p.T / Real.sqrt (p.m * p.k₀))⁻¹ *
      (2 * Real.pi * p.T / Real.sqrt (p.m * p.k₁)) =
      Real.sqrt (p.m * p.k₀) / Real.sqrt (p.m * p.k₁) := by field_simp
  rw [h4, ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp

/-- Work-PDF Jarzynski expectation $\int e^{-W/T} f(W)\,dW = \sqrt{k_0 / k_1}$ for the
instantaneous quench when $k_1 \neq k_0$ (Eq. 11 of `arXiv:2402.12124v1`). -/
theorem quench_jarzynski_pdf (p : QuenchProtocolParams) (hk : p.k₁ ≠ p.k₀) :
    ∫ W, Real.exp (-W / p.T) * quenchWorkPDF p W = Real.sqrt (p.k₀ / p.k₁) := by
  rw [integral_quenchWorkPDF_eq p hk (by fun_prop), quench_jarzynski_phase]

/-- Thermodynamic free-energy factor $e^{-\Delta F / T} = \sqrt{k_0 / k_1}$ for the harmonic
oscillator quench (Eq. 10 of `arXiv:2402.12124v1`). -/
theorem exp_neg_deltaFreeEnergy_div_T (p : QuenchProtocolParams) :
    Real.exp (-deltaFreeEnergy p / p.T) = Real.sqrt (p.k₀ / p.k₁) := by
  have hm := p.hm
  have hk₀ := p.hk₀
  have hk₁ := p.hk₁
  have hT := p.hT
  rw [deltaFreeEnergy_def, freeEnergy_def, freeEnergy_def]
  have h_arg : -(-p.T * Real.log (2 * Real.pi * p.T * Real.sqrt (p.m / p.k₁)) -
      -p.T * Real.log (2 * Real.pi * p.T * Real.sqrt (p.m / p.k₀))) / p.T =
      Real.log (2 * Real.pi * p.T * Real.sqrt (p.m / p.k₁)) -
        Real.log (2 * Real.pi * p.T * Real.sqrt (p.m / p.k₀)) := by
    field_simp
    ring
  rw [h_arg, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  have h_cancel : (2 * Real.pi * p.T * Real.sqrt (p.m / p.k₁)) /
      (2 * Real.pi * p.T * Real.sqrt (p.m / p.k₀)) =
      Real.sqrt (p.m / p.k₁) / Real.sqrt (p.m / p.k₀) := by
    field_simp
  rw [h_cancel, ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp

/-- Jarzynski equality $\langle e^{-W/T}\rangle = e^{-\Delta F / T}$ for the instantaneous
quench protocol (Eqs. 10–11 of `arXiv:2402.12124v1`). -/
theorem quench_jarzynski (p : QuenchProtocolParams) :
    ∫ qv, Real.exp (-quenchMicroWork p qv.1 / p.T) * eqPhaseDensity p.toOscillatorParams qv =
      Real.exp (-deltaFreeEnergy p / p.T) := by
  rw [quench_jarzynski_phase, exp_neg_deltaFreeEnergy_div_T]

/-- Instantaneous quench energy partitioning immediately before and after $t = 0$: kinetic energy is
continuous, $E_k(0^+) = E_k(0^-) = T / 2$, while potential energy receives the entire mean work,
$E_p(0^+) = E_p(0^-) + \langle W\rangle$ with $E_p(0^-) = T / 2$
(Eq. 53 of `arXiv:2402.12124v1`). -/
theorem quench_energy_jump (p : QuenchProtocolParams) {t₀ t₁ : ℝ} (ht₀ : t₀ ≤ 0) (ht₁ : 0 < t₁) :
    let Ek : ℝ := ∫ qv, (p.m * qv.2 ^ 2 / 2) * eqPhaseDensity p.toOscillatorParams qv
    let Ep : ℝ → ℝ := fun t ↦
      ∫ qv, (quenchStiffness p t * qv.1 ^ 2 / 2) * eqPhaseDensity p.toOscillatorParams qv
    Ek = p.T / 2 ∧ Ep t₁ = Ep t₀ + quenchMeanWork p ∧ Ep t₀ = p.T / 2 := by
  intro Ek Ep
  have hk0 : quenchStiffness p t₀ = p.k₀ := quenchStiffness_of_nonpos p ht₀
  have hk1 : quenchStiffness p t₁ = p.k₁ := quenchStiffness_of_pos p ht₁
  have hq2 : ∫ qv, qv.1 ^ 2 * eqPhaseDensity p.toOscillatorParams qv = p.T / p.k₀ :=
    integral_pos_sq_mul_eqPhaseDensity p.toOscillatorParams
  have hv2 : ∫ qv, qv.2 ^ 2 * eqPhaseDensity p.toOscillatorParams qv = p.T / p.m :=
    integral_vel_sq_mul_eqPhaseDensity p.toOscillatorParams
  have hEk_val : Ek = p.T / 2 := by
    dsimp [Ek]
    rw [show (fun qv : ℝ × ℝ ↦ (p.m * qv.2 ^ 2 / 2) *
        eqPhaseDensity p.toOscillatorParams qv) = fun qv ↦
        (p.m / 2) * (qv.2 ^ 2 * eqPhaseDensity p.toOscillatorParams qv) from
        funext fun qv ↦ by ring, integral_const_mul, hv2]
    have hm := p.hm.ne'; field_simp
  have hEp0 : Ep t₀ = p.T / 2 := by
    dsimp [Ep]; rw [hk0, show (fun qv : ℝ × ℝ ↦ (p.k₀ * qv.1 ^ 2 / 2) *
        eqPhaseDensity p.toOscillatorParams qv) = fun qv ↦
        (p.k₀ / 2) * (qv.1 ^ 2 * eqPhaseDensity p.toOscillatorParams qv) from
        funext fun qv ↦ by ring, integral_const_mul, hq2]
    have hk := p.hk₀.ne'; field_simp
  have hEp1 : Ep t₁ = p.k₁ / p.k₀ * (p.T / 2) := by
    dsimp [Ep]; rw [hk1, show (fun qv : ℝ × ℝ ↦ (p.k₁ * qv.1 ^ 2 / 2) *
        eqPhaseDensity p.toOscillatorParams qv) = fun qv ↦
        (p.k₁ / 2) * (qv.1 ^ 2 * eqPhaseDensity p.toOscillatorParams qv) from
        funext fun qv ↦ by ring, integral_const_mul, hq2]
    ring
  refine ⟨hEk_val, ?_, hEp0⟩
  have hk := p.hk₀.ne'
  rw [hEp1, hEp0, quenchMeanWork_def]; field_simp; ring

/-! ### Section 2: Delta Protocol Work Statistics, MGF, Moments, and Jarzynski Equality -/

/-- Dimensionless form $\langle W \rangle = \frac{1}{2}\alpha^2 T$ of the delta-protocol average
work (Eq. 14 of `arXiv:2402.12124v1`). -/
theorem deltaMeanWork_eq_alpha (p : DeltaProtocolParams) :
    deltaMeanWork p = p.α ^ 2 / 2 * p.T := by
  rw [deltaMeanWork_def, DeltaProtocolParams.α_def, OscillatorParams.ω₀_def]
  have hm := p.hm
  have hk₀ := p.hk₀
  have hω : Real.sqrt (p.k₀ / p.m) ^ 2 = p.k₀ / p.m := Real.sq_sqrt (by positivity)
  calc p.a ^ 2 * p.T / (2 * p.m * p.k₀)
      = (p.a ^ 2 / (p.m ^ 2 * (p.k₀ / p.m))) / 2 * p.T := by field_simp
    _ = (p.a / (p.m * Real.sqrt (p.k₀ / p.m))) ^ 2 / 2 * p.T := by
        rw [div_pow, mul_pow, hω]

/-- Equilibrium average work $\langle W \rangle = \frac{a^2 T}{2 m k_0}$ for the delta protocol
$k(t) = k_0 + a\,\delta(t)$ (Eq. 14 of `arXiv:2402.12124v1`). -/
theorem delta_meanWork_eq (p : DeltaProtocolParams) :
    ∫ qv, deltaMicroWork p qv.1 qv.2 * eqPhaseDensity p.toOscillatorParams qv =
      deltaMeanWork p := by
  have hm := p.hm
  have hk₀ := p.hk₀
  have h_eq : (fun qv : ℝ × ℝ ↦
      deltaMicroWork p qv.1 qv.2 * eqPhaseDensity p.toOscillatorParams qv) =
      fun qv ↦ (p.a ^ 2 / (2 * p.m)) * (qv.1 ^ 2 * eqPhaseDensity p.toOscillatorParams qv) -
        p.a * (qv.1 * qv.2 * eqPhaseDensity p.toOscillatorParams qv) := by
    ext qv
    rw [deltaMicroWork_def]
    ring
  have h_int1 : Integrable
      (fun qv : ℝ × ℝ ↦ qv.1 ^ 2 * eqPhaseDensity p.toOscillatorParams qv) := by
    have h_prod : (fun qv : ℝ × ℝ ↦ qv.1 ^ 2 * eqPhaseDensity p.toOscillatorParams qv) =
        fun qv ↦ (qv.1 ^ 2 * gaussianPDFReal 0 (posVar p.toOscillatorParams) qv.1) *
          gaussianPDFReal 0 (velVar p.toOscillatorParams) qv.2 := by
      ext qv
      rw [eqPhaseDensity_eq_mul_gaussianPDFReal]
      change qv.1 ^ 2 * (gaussianPDFReal 0 (posVar p.toOscillatorParams) qv.1 *
        gaussianPDFReal 0 (velVar p.toOscillatorParams) qv.2) = _
      ring
    rw [h_prod]
    have h1 :
        Integrable (fun q : ℝ ↦ q ^ 2 * gaussianPDFReal 0 (posVar p.toOscillatorParams) q) := by
      have h := integrable_pow_gaussianReal_zero (posVar p.toOscillatorParams) 2
      rw [gaussianReal_of_var_ne_zero 0 (posVar_ne_zero p.toOscillatorParams),
        integrable_withDensity_iff (measurable_gaussianPDF _ _)
          (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h
      refine h.congr (ae_of_all _ fun q ↦ ?_)
      simp [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
    exact h1.op_fst_snd continuous_mul ⟨1, fun x y ↦ by simp [norm_mul]⟩
      (integrable_gaussianPDFReal 0 (velVar p.toOscillatorParams))
  have h_int2 : Integrable
      (fun qv : ℝ × ℝ ↦ qv.1 * qv.2 * eqPhaseDensity p.toOscillatorParams qv) := by
    have h_prod : (fun qv : ℝ × ℝ ↦ qv.1 * qv.2 * eqPhaseDensity p.toOscillatorParams qv) =
        fun qv ↦ (qv.1 * gaussianPDFReal 0 (posVar p.toOscillatorParams) qv.1) *
          (qv.2 * gaussianPDFReal 0 (velVar p.toOscillatorParams) qv.2) := by
      ext qv
      rw [eqPhaseDensity_eq_mul_gaussianPDFReal]
      change qv.1 * qv.2 * (gaussianPDFReal 0 (posVar p.toOscillatorParams) qv.1 *
        gaussianPDFReal 0 (velVar p.toOscillatorParams) qv.2) = _
      ring
    rw [h_prod]
    have h1 :
        Integrable (fun q : ℝ ↦ q * gaussianPDFReal 0 (posVar p.toOscillatorParams) q) := by
      have h := integrable_pow_gaussianReal_zero (posVar p.toOscillatorParams) 1
      rw [gaussianReal_of_var_ne_zero 0 (posVar_ne_zero p.toOscillatorParams),
        integrable_withDensity_iff (measurable_gaussianPDF _ _)
          (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h
      refine h.congr (ae_of_all _ fun q ↦ ?_)
      simp [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
    have h2 :
        Integrable (fun v : ℝ ↦ v * gaussianPDFReal 0 (velVar p.toOscillatorParams) v) := by
      have h := integrable_pow_gaussianReal_zero (velVar p.toOscillatorParams) 1
      rw [gaussianReal_of_var_ne_zero 0 (velVar_ne_zero p.toOscillatorParams),
        integrable_withDensity_iff (measurable_gaussianPDF _ _)
          (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h
      refine h.congr (ae_of_all _ fun v ↦ ?_)
      simp [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
    exact h1.op_fst_snd continuous_mul ⟨1, fun x y ↦ by simp [norm_mul]⟩ h2
  rw [h_eq, integral_sub (h_int1.const_mul _) (h_int2.const_mul _), integral_const_mul,
    integral_const_mul, integral_pos_sq_mul_eqPhaseDensity,
    integral_pos_mul_vel_mul_eqPhaseDensity, deltaMeanWork_def]
  field_simp
  ring

/-- Sign indefiniteness (positive realization): for any $a \neq 0$ there exist initial phase-space
states $(q, v)$ with strictly positive microscopic work $W(q, v) > 0$. -/
theorem exists_deltaMicroWork_pos (p : DeltaProtocolParams) (ha : p.a ≠ 0) :
    ∃ q v, 0 < deltaMicroWork p q v := by
  refine ⟨1, 0, ?_⟩
  rw [deltaMicroWork_def]
  have hm := p.hm
  have ha2 : 0 < p.a ^ 2 := sq_pos_of_ne_zero ha
  have : p.a ^ 2 / (2 * p.m) * 1 ^ 2 - p.a * 1 * 0 = p.a ^ 2 / (2 * p.m) := by ring
  rw [this]
  positivity

/-- Sign indefiniteness (negative realization): for any $a \neq 0$ there exist initial phase-space
states $(q, v)$ with strictly negative microscopic work $W(q, v) < 0$, opposite in sign to
$\langle W \rangle > 0$. -/
theorem exists_deltaMicroWork_neg (p : DeltaProtocolParams) (ha : p.a ≠ 0) :
    ∃ q v, deltaMicroWork p q v < 0 := by
  refine ⟨1, p.a / p.m, ?_⟩
  rw [deltaMicroWork_def]
  have hm := p.hm
  have ha2 : 0 < p.a ^ 2 := sq_pos_of_ne_zero ha
  have h_eq : p.a ^ 2 / (2 * p.m) * 1 ^ 2 - p.a * 1 * (p.a / p.m) = -(p.a ^ 2 / (2 * p.m)) := by
    field_simp
    ring
  rw [h_eq]
  exact neg_lt_zero.mpr (by positivity)

private lemma integrable_and_integral_exp_deltaMicroWork (p : DeltaProtocolParams) {t : ℝ}
    (ht : 0 < 1 - p.α ^ 2 * (t + t ^ 2)) :
    Integrable (fun qv : ℝ × ℝ ↦ Real.exp (t * (deltaMicroWork p qv.1 qv.2 / p.T)) *
        eqPhaseDensity p.toOscillatorParams qv) ∧
      ∫ qv, Real.exp (t * (deltaMicroWork p qv.1 qv.2 / p.T)) *
        eqPhaseDensity p.toOscillatorParams qv = workMGF p.α t := by
  have hm := p.hm
  have hk₀ := p.hk₀
  have hT := p.hT
  have hα2 : p.α ^ 2 = p.a ^ 2 / (p.m * p.k₀) := by
    rw [DeltaProtocolParams.α_def, OscillatorParams.ω₀_def, div_pow, mul_pow,
      Real.sq_sqrt (by positivity)]
    field_simp
  set C : ℝ := p.m / (2 * p.T)
  set B : ℝ := (p.k₀ / (2 * p.T)) * (1 - p.α ^ 2 * (t + t ^ 2))
  have hC : 0 < C := by dsimp only [C]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  let F : ℝ × ℝ → ℝ := fun qv ↦
    Real.exp (-B * qv.1 ^ 2) * Real.exp (-C * (qv.2 + t * p.a * qv.1 / p.m) ^ 2)
  have h_eq : (fun qv : ℝ × ℝ ↦ Real.exp (t * (deltaMicroWork p qv.1 qv.2 / p.T)) *
      eqPhaseDensity p.toOscillatorParams qv) =
      fun qv ↦ (partitionFunction p.toOscillatorParams)⁻¹ * F qv := by
    ext qv
    rw [deltaMicroWork_def, eqPhaseDensity_def]
    dsimp only [F, B, C]
    rw [mul_left_comm _ (_⁻¹) _, ← Real.exp_add, ← Real.exp_add]
    congr 2
    rw [hα2]
    field_simp
    ring
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    dsimp only [F]
    fun_prop
  have hF_fiber : ∀ q : ℝ, Integrable (fun v : ℝ ↦ F (q, v)) volume := by
    intro q
    dsimp only [F]
    exact ((integrable_exp_neg_mul_sq hC).comp_add_right (t * p.a * q / p.m)).const_mul _
  have hF_fiber_int : ∀ q : ℝ, ∫ v : ℝ, F (q, v) =
      Real.exp (-B * q ^ 2) * Real.sqrt (Real.pi / C) := by
    intro q
    dsimp only [F]
    rw [integral_const_mul,
      integral_add_right_eq_self (fun v : ℝ ↦ Real.exp (-C * v ^ 2)) (t * p.a * q / p.m),
      integral_gaussian C]
  have hF_int : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨ae_of_all _ hF_fiber, ?_⟩
    have h_norm : (fun q : ℝ ↦ ∫ v : ℝ, ‖F (q, v)‖) =
        fun q : ℝ ↦ Real.exp (-B * q ^ 2) * Real.sqrt (Real.pi / C) := by
      ext q
      have h_nonneg : (fun v : ℝ ↦ ‖F (q, v)‖) = fun v : ℝ ↦ F (q, v) := by
        ext v
        rw [Real.norm_of_nonneg]
        dsimp only [F]
        positivity
      rw [h_nonneg, hF_fiber_int q]
    rw [h_norm]
    exact (integrable_exp_neg_mul_sq hB).mul_const _
  refine ⟨?_, ?_⟩
  · rw [h_eq, Measure.volume_eq_prod]
    exact hF_int.const_mul _
  rw [h_eq, integral_const_mul, Measure.volume_eq_prod, integral_prod F hF_int]
  simp_rw [hF_fiber_int]
  rw [integral_mul_const, integral_gaussian B, partitionFunction_def, workMGF_def]
  have h1 : Real.pi / B =
      (2 * Real.pi * p.T / p.k₀) / (1 - p.α ^ 2 * (t + t ^ 2)) := by
    dsimp only [B]
    field_simp
  have h2 : Real.pi / C = 2 * Real.pi * p.T / p.m := by
    dsimp only [C]
    field_simp
  rw [h1, h2, ← Real.sqrt_mul (by positivity)]
  have h3 : ((2 * Real.pi * p.T / p.k₀) / (1 - p.α ^ 2 * (t + t ^ 2))) *
      (2 * Real.pi * p.T / p.m) =
      (2 * Real.pi * p.T) ^ 2 / ((p.m * p.k₀) * (1 - p.α ^ 2 * (t + t ^ 2))) := by
    field_simp
  rw [h3, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity),
    Real.sqrt_mul (mul_nonneg hm.le hk₀.le)]
  have h_num : Real.sqrt (p.m * p.k₀) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hm hk₀)).ne'
  have h_den : Real.sqrt (1 - p.α ^ 2 * (t + t ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h_piT : 2 * Real.pi * p.T ≠ 0 := by positivity
  calc (2 * Real.pi * p.T / Real.sqrt (p.m * p.k₀))⁻¹ *
        (2 * Real.pi * p.T / (Real.sqrt (p.m * p.k₀) * Real.sqrt (1 - p.α ^ 2 * (t + t ^ 2))))
      = (Real.sqrt (p.m * p.k₀) / (2 * Real.pi * p.T)) *
          ((2 * Real.pi * p.T) /
            (Real.sqrt (p.m * p.k₀) * Real.sqrt (1 - p.α ^ 2 * (t + t ^ 2)))) := by
        rw [inv_div]
    _ = 1 / Real.sqrt (1 - p.α ^ 2 * (t + t ^ 2)) := by
        field_simp [h_num, h_den, h_piT]

/-- Moment-generating function $M_w(t) = \langle e^{t W / T} \rangle =
(1 - \alpha^2(t + t^2))^{-1/2}$ of the dimensionless work $w = W / T$ on the convergence strip
$1 - \alpha^2(t + t^2) > 0$ (Eq. 15 of `arXiv:2402.12124v1`). -/
theorem integral_exp_deltaMicroWork_eq_workMGF (p : DeltaProtocolParams) {t : ℝ}
    (ht : 0 < 1 - p.α ^ 2 * (t + t ^ 2)) :
    ∫ qv, Real.exp (t * (deltaMicroWork p qv.1 qv.2 / p.T)) *
      eqPhaseDensity p.toOscillatorParams qv = workMGF p.α t :=
  (integrable_and_integral_exp_deltaMicroWork p ht).2

private noncomputable def mgfDenom (α t : ℝ) : ℝ :=
  1 - α ^ 2 * (t + t ^ 2)

private lemma hasDerivAt_mgfDenom (α t : ℝ) :
    HasDerivAt (mgfDenom α) (-α ^ 2 * (1 + 2 * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s + s ^ 2) (1 + 2 * t) t :=
    ((hasDerivAt_id t).add (hasDerivAt_pow 2 t)).congr_deriv (by simp)
  exact ((h1.const_mul (α ^ 2)).const_sub (1 : ℝ)).congr_deriv (by simp)

private lemma hasDerivAt_mgfInvPow (α : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < mgfDenom α t) :
    HasDerivAt (fun s : ℝ ↦ (mgfDenom α s ^ k * Real.sqrt (mgfDenom α s))⁻¹)
      (((2 * (k : ℝ) + 1) / 2) * α ^ 2 * (1 + 2 * t) *
        (mgfDenom α t ^ (k + 1) * Real.sqrt (mgfDenom α t))⁻¹) t := by
  have hu := hasDerivAt_mgfDenom α t
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (mgfDenom α s))
      ((1 / (2 * Real.sqrt (mgfDenom α t))) * (-α ^ 2 * (1 + 2 * t))) t :=
    (Real.hasDerivAt_sqrt ht.ne').comp t hu
  have hpow : HasDerivAt (fun s : ℝ ↦ mgfDenom α s ^ k)
      ((k : ℝ) * mgfDenom α t ^ (k - 1) * (-α ^ 2 * (1 + 2 * t))) t :=
    hu.pow k
  have hprod := hpow.mul hsqrt
  have hsqrt_pos : 0 < Real.sqrt (mgfDenom α t) := Real.sqrt_pos.mpr ht
  have h_ne : mgfDenom α t ^ k * Real.sqrt (mgfDenom α t) ≠ 0 := by positivity
  refine (hprod.inv h_ne).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  have hsqrt_sq : Real.sqrt (mgfDenom α t) ^ 2 = mgfDenom α t := Real.sq_sqrt ht.le
  cases k with
  | zero =>
    simp only [Nat.cast_zero, pow_zero, zero_mul, one_mul, zero_add, pow_one]
    field_simp [ht.ne', hsqrt_pos.ne']
    rw [hsqrt_sq]
    ring
  | succ m =>
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp [ht.ne', hsqrt_pos.ne']
    rw [hsqrt_sq]
    ring

private noncomputable def workMGFD1 (α t : ℝ) : ℝ :=
  (1 / 2) * α ^ 2 * (1 + 2 * t) * (mgfDenom α t ^ 1 * Real.sqrt (mgfDenom α t))⁻¹

private noncomputable def workMGFD2 (α t : ℝ) : ℝ :=
  α ^ 2 * (mgfDenom α t ^ 1 * Real.sqrt (mgfDenom α t))⁻¹ +
    (3 / 4) * α ^ 4 * (1 + 2 * t) ^ 2 * (mgfDenom α t ^ 2 * Real.sqrt (mgfDenom α t))⁻¹

private noncomputable def workMGFD3 (α t : ℝ) : ℝ :=
  (9 / 2) * α ^ 4 * (1 + 2 * t) * (mgfDenom α t ^ 2 * Real.sqrt (mgfDenom α t))⁻¹ +
    (15 / 8) * α ^ 6 * (1 + 2 * t) ^ 3 * (mgfDenom α t ^ 3 * Real.sqrt (mgfDenom α t))⁻¹

private noncomputable def workMGFD4 (α t : ℝ) : ℝ :=
  9 * α ^ 4 * (mgfDenom α t ^ 2 * Real.sqrt (mgfDenom α t))⁻¹ +
    (45 / 2) * α ^ 6 * (1 + 2 * t) ^ 2 * (mgfDenom α t ^ 3 * Real.sqrt (mgfDenom α t))⁻¹ +
    (105 / 16) * α ^ 8 * (1 + 2 * t) ^ 4 * (mgfDenom α t ^ 4 * Real.sqrt (mgfDenom α t))⁻¹

private lemma hasDerivAt_workMGF (α : ℝ) {t : ℝ} (ht : 0 < mgfDenom α t) :
    HasDerivAt (workMGF α) (workMGFD1 α t) t := by
  have hu := hasDerivAt_mgfDenom α t
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (mgfDenom α s))
      ((1 / (2 * Real.sqrt (mgfDenom α t))) * (-α ^ 2 * (1 + 2 * t))) t :=
    (Real.hasDerivAt_sqrt ht.ne').comp t hu
  have h_eq : workMGF α = fun s : ℝ ↦ (Real.sqrt (mgfDenom α s))⁻¹ := by
    ext s
    rw [workMGF_def, one_div]
    rfl
  rw [h_eq]
  have hsqrt_pos : 0 < Real.sqrt (mgfDenom α t) := Real.sqrt_pos.mpr ht
  refine (hsqrt.inv hsqrt_pos.ne').congr_deriv ?_
  unfold workMGFD1
  have hsqrt_sq : Real.sqrt (mgfDenom α t) ^ 2 = mgfDenom α t := Real.sq_sqrt ht.le
  simp only [pow_one]
  field_simp [ht.ne', hsqrt_pos.ne']
  rw [hsqrt_sq]
  ring

private lemma hasDerivAt_workMGFD1 (α : ℝ) {t : ℝ} (ht : 0 < mgfDenom α t) :
    HasDerivAt (workMGFD1 α) (workMGFD2 α t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (1 / 2) * α ^ 2 * (1 + 2 * s)) (α ^ 2) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) 2 t :=
      (((hasDerivAt_id t).const_mul (2 : ℝ)).const_add (1 : ℝ)).congr_deriv (by simp)
    exact (h1.const_mul ((1 / 2) * α ^ 2)).congr_deriv (by simp; ring)
  exact (hlin.mul (hasDerivAt_mgfInvPow α 1 ht)).congr_deriv
    (by unfold workMGFD2; norm_num; ring)

private lemma hasDerivAt_workMGFD2 (α : ℝ) {t : ℝ} (ht : 0 < mgfDenom α t) :
    HasDerivAt (workMGFD2 α) (workMGFD3 α t) t := by
  have h1 := (hasDerivAt_mgfInvPow α 1 ht).const_mul (α ^ 2)
  have hlin2 : HasDerivAt (fun s : ℝ ↦ (3 / 4) * α ^ 4 * (1 + 2 * s) ^ 2)
      (3 * α ^ 4 * (1 + 2 * t)) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) 2 t :=
      (((hasDerivAt_id t).const_mul (2 : ℝ)).const_add (1 : ℝ)).congr_deriv (by simp)
    exact ((ha.pow 2).const_mul ((3 / 4) * α ^ 4)).congr_deriv (by norm_num; ring)
  have h2 := hlin2.mul (hasDerivAt_mgfInvPow α 2 ht)
  exact (h1.add h2).congr_deriv (by unfold workMGFD3; norm_num; ring)

private lemma hasDerivAt_workMGFD3 (α : ℝ) {t : ℝ} (ht : 0 < mgfDenom α t) :
    HasDerivAt (workMGFD3 α) (workMGFD4 α t) t := by
  have hlin1 : HasDerivAt (fun s : ℝ ↦ (9 / 2) * α ^ 4 * (1 + 2 * s)) (9 * α ^ 4) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) 2 t :=
      (((hasDerivAt_id t).const_mul (2 : ℝ)).const_add (1 : ℝ)).congr_deriv (by simp)
    exact (ha.const_mul ((9 / 2) * α ^ 4)).congr_deriv (by ring)
  have h1 := hlin1.mul (hasDerivAt_mgfInvPow α 2 ht)
  have hlin2 : HasDerivAt (fun s : ℝ ↦ (15 / 8) * α ^ 6 * (1 + 2 * s) ^ 3)
      ((45 / 4) * α ^ 6 * (1 + 2 * t) ^ 2) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) 2 t :=
      (((hasDerivAt_id t).const_mul (2 : ℝ)).const_add (1 : ℝ)).congr_deriv (by simp)
    exact ((ha.pow 3).const_mul ((15 / 8) * α ^ 6)).congr_deriv (by norm_num; ring)
  have h2 := hlin2.mul (hasDerivAt_mgfInvPow α 3 ht)
  exact (h1.add h2).congr_deriv (by unfold workMGFD4; norm_num; ring)

private lemma eventually_mgfDenom_pos (α : ℝ) : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < mgfDenom α t := by
  have hcont : Continuous (mgfDenom α) := by
    unfold mgfDenom
    fun_prop
  exact (isOpen_lt continuous_const hcont).mem_nhds (by norm_num [mgfDenom])

/-- First derivative $M_w'(0) = \frac{1}{2}\alpha^2$ of the dimensionless work MGF. -/
theorem iteratedDeriv_one_workMGF (α : ℝ) :
    iteratedDeriv 1 (workMGF α) 0 = 1 / 2 * α ^ 2 := by
  rw [iteratedDeriv_one, (hasDerivAt_workMGF α (by norm_num [mgfDenom])).deriv]
  simp [workMGFD1, mgfDenom]

/-- Second derivative $M_w''(0) = \alpha^2 + \frac{3}{4}\alpha^4$ of the dimensionless work MGF. -/
theorem iteratedDeriv_two_workMGF (α : ℝ) :
    iteratedDeriv 2 (workMGF α) 0 = α ^ 2 + 3 / 4 * α ^ 4 := by
  have hev : deriv (workMGF α) =ᶠ[𝓝 0] workMGFD1 α := by
    filter_upwards [eventually_mgfDenom_pos α] with t ht using (hasDerivAt_workMGF α ht).deriv
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq 1, iteratedDeriv_one,
    (hasDerivAt_workMGFD1 α (by norm_num [mgfDenom])).deriv]
  simp [workMGFD2, mgfDenom]

/-- Third derivative $M_w'''(0) = \frac{9}{2}\alpha^4 + \frac{15}{8}\alpha^6$ of the
dimensionless work MGF. -/
theorem iteratedDeriv_three_workMGF (α : ℝ) :
    iteratedDeriv 3 (workMGF α) 0 = 9 / 2 * α ^ 4 + 15 / 8 * α ^ 6 := by
  have hev0 : deriv (workMGF α) =ᶠ[𝓝 0] workMGFD1 α := by
    filter_upwards [eventually_mgfDenom_pos α] with t ht using (hasDerivAt_workMGF α ht).deriv
  have hev1 : deriv (workMGFD1 α) =ᶠ[𝓝 0] workMGFD2 α := by
    filter_upwards [eventually_mgfDenom_pos α] with t ht using (hasDerivAt_workMGFD1 α ht).deriv
  rw [iteratedDeriv_succ', hev0.iteratedDeriv_eq 2, iteratedDeriv_succ', hev1.iteratedDeriv_eq 1,
    iteratedDeriv_one, (hasDerivAt_workMGFD2 α (by norm_num [mgfDenom])).deriv]
  simp [workMGFD3, mgfDenom]

/-- Fourth derivative $M_w^{(4)}(0) = 9\alpha^4 + \frac{45}{2}\alpha^6 + \frac{105}{16}\alpha^8$
of the dimensionless work MGF. -/
theorem iteratedDeriv_four_workMGF (α : ℝ) :
    iteratedDeriv 4 (workMGF α) 0 = 9 * α ^ 4 + 45 / 2 * α ^ 6 + 105 / 16 * α ^ 8 := by
  have hev0 : deriv (workMGF α) =ᶠ[𝓝 0] workMGFD1 α := by
    filter_upwards [eventually_mgfDenom_pos α] with t ht using (hasDerivAt_workMGF α ht).deriv
  have hev1 : deriv (workMGFD1 α) =ᶠ[𝓝 0] workMGFD2 α := by
    filter_upwards [eventually_mgfDenom_pos α] with t ht using (hasDerivAt_workMGFD1 α ht).deriv
  have hev2 : deriv (workMGFD2 α) =ᶠ[𝓝 0] workMGFD3 α := by
    filter_upwards [eventually_mgfDenom_pos α] with t ht using (hasDerivAt_workMGFD2 α ht).deriv
  rw [iteratedDeriv_succ', hev0.iteratedDeriv_eq 3, iteratedDeriv_succ', hev1.iteratedDeriv_eq 2,
    iteratedDeriv_succ', hev2.iteratedDeriv_eq 1, iteratedDeriv_one,
    (hasDerivAt_workMGFD3 α (by norm_num [mgfDenom])).deriv]
  simp [workMGFD4, mgfDenom]

/-- First work moment $\mu_1 = T M_w'(0) = \frac{1}{2}\alpha^2 T = \mu$
(Eq. 17a of `arXiv:2402.12124v1`). -/
theorem delta_moment_one_eq (p : DeltaProtocolParams) :
    p.T ^ 1 * iteratedDeriv 1 (workMGF p.α) 0 = deltaMeanWork p := by
  rw [pow_one, iteratedDeriv_one_workMGF, deltaMeanWork_eq_alpha]
  ring

/-- Second work moment $\mu_2 = T^2 M_w''(0) = (\alpha^2 + \frac{3}{4}\alpha^4)T^2 =
2 T \mu + 3\mu^2$ (Eq. 17b of `arXiv:2402.12124v1`). -/
theorem delta_moment_two_eq (p : DeltaProtocolParams) :
    p.T ^ 2 * iteratedDeriv 2 (workMGF p.α) 0 = (p.α ^ 2 + 3 / 4 * p.α ^ 4) * p.T ^ 2 ∧
      (p.α ^ 2 + 3 / 4 * p.α ^ 4) * p.T ^ 2 =
        2 * p.T * deltaMeanWork p + 3 * deltaMeanWork p ^ 2 := by
  rw [iteratedDeriv_two_workMGF, deltaMeanWork_eq_alpha]
  constructor <;> ring

/-- Third work moment $\mu_3 = T^3 M_w'''(0) = (\frac{9}{2}\alpha^4 + \frac{15}{8}\alpha^6)T^3 =
18 T \mu^2 + 15\mu^3$ (Eq. 17c of `arXiv:2402.12124v1`). -/
theorem delta_moment_three_eq (p : DeltaProtocolParams) :
    p.T ^ 3 * iteratedDeriv 3 (workMGF p.α) 0 =
        (9 / 2 * p.α ^ 4 + 15 / 8 * p.α ^ 6) * p.T ^ 3 ∧
      (9 / 2 * p.α ^ 4 + 15 / 8 * p.α ^ 6) * p.T ^ 3 =
        18 * p.T * deltaMeanWork p ^ 2 + 15 * deltaMeanWork p ^ 3 := by
  rw [iteratedDeriv_three_workMGF, deltaMeanWork_eq_alpha]
  constructor <;> ring

/-- Fourth work moment $\mu_4 = T^4 M_w^{(4)}(0) =
(9\alpha^4 + \frac{45}{2}\alpha^6 + \frac{105}{16}\alpha^8)T^4 =
36 T^2\mu^2 + 180 T\mu^3 + 105\mu^4$ (Eq. 17d of `arXiv:2402.12124v1`). -/
theorem delta_moment_four_eq (p : DeltaProtocolParams) :
    p.T ^ 4 * iteratedDeriv 4 (workMGF p.α) 0 =
        (9 * p.α ^ 4 + 45 / 2 * p.α ^ 6 + 105 / 16 * p.α ^ 8) * p.T ^ 4 ∧
      (9 * p.α ^ 4 + 45 / 2 * p.α ^ 6 + 105 / 16 * p.α ^ 8) * p.T ^ 4 =
        36 * p.T ^ 2 * deltaMeanWork p ^ 2 + 180 * p.T * deltaMeanWork p ^ 3 +
          105 * deltaMeanWork p ^ 4 := by
  rw [iteratedDeriv_four_workMGF, deltaMeanWork_eq_alpha]
  constructor <;> ring

/-- Work variance $\sigma^2 = \mu_2 - \mu^2 = (\alpha^2 + \frac{1}{2}\alpha^4)T^2 =
2 T \mu + 2\mu^2$ (Eq. 18 of `arXiv:2402.12124v1`). -/
theorem delta_variance_eq (p : DeltaProtocolParams) :
    p.T ^ 2 * iteratedDeriv 2 (workMGF p.α) 0 - deltaMeanWork p ^ 2 =
        (p.α ^ 2 + p.α ^ 4 / 2) * p.T ^ 2 ∧
      (p.α ^ 2 + p.α ^ 4 / 2) * p.T ^ 2 =
        2 * p.T * deltaMeanWork p + 2 * deltaMeanWork p ^ 2 := by
  rw [iteratedDeriv_two_workMGF, deltaMeanWork_eq_alpha]
  constructor <;> ring

/-- General $n$-th work moment identity $\mu_n = \langle W^n\rangle =
T^n \frac{d^n}{dt^n} M_w(t)\big|_{t=0}$ for all $n \in \mathbb{N}$, together with phase-space
integrability (Eq. 16 of `arXiv:2402.12124v1`). -/
theorem integral_deltaMicroWork_pow_eq (p : DeltaProtocolParams) (n : ℕ) :
    Integrable (fun qv : ℝ × ℝ ↦
        (deltaMicroWork p qv.1 qv.2) ^ n * eqPhaseDensity p.toOscillatorParams qv) ∧
      ∫ qv : ℝ × ℝ, (deltaMicroWork p qv.1 qv.2) ^ n *
        eqPhaseDensity p.toOscillatorParams qv = p.T ^ n * iteratedDeriv n (workMGF p.α) 0 := by
  let X : ℝ × ℝ → ℝ := fun qv ↦ deltaMicroWork p qv.1 qv.2 / p.T
  let μ : Measure (ℝ × ℝ) := eqPhaseMeasure p.toOscillatorParams
  let U : Set ℝ := {t : ℝ | 0 < mgfDenom p.α t}
  have hU_open : IsOpen U := isOpen_lt continuous_const (by unfold mgfDenom; fun_prop)
  have h0_U : (0 : ℝ) ∈ U := by norm_num [U, mgfDenom]
  have hρ_meas : Measurable (fun qv : ℝ × ℝ ↦
      ENNReal.ofReal (eqPhaseDensity p.toOscillatorParams qv)) :=
    (measurable_eqPhaseDensity p.toOscillatorParams).ennreal_ofReal
  have hU_mgf : ∀ t ∈ U, t ∈ integrableExpSet X μ ∧ mgf X μ t = workMGF p.α t := by
    intro t ht
    obtain ⟨hint, hval⟩ := integrable_and_integral_exp_deltaMicroWork p ht
    have hcongr : (fun qv : ℝ × ℝ ↦
        (ENNReal.ofReal (eqPhaseDensity p.toOscillatorParams qv)).toReal •
          Real.exp (t * X qv)) =
        fun qv ↦ Real.exp (t * (deltaMicroWork p qv.1 qv.2 / p.T)) *
          eqPhaseDensity p.toOscillatorParams qv := by
      ext qv
      rw [smul_eq_mul, ENNReal.toReal_ofReal (eqPhaseDensity_nonneg p.toOscillatorParams qv),
        mul_comm]
    refine ⟨?_, ?_⟩
    · dsimp [integrableExpSet, μ]
      rw [eqPhaseMeasure_def, integrable_withDensity_iff_integrable_smul' hρ_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hcongr]
      exact hint
    · dsimp [mgf, μ]
      rw [eqPhaseMeasure_def, integral_withDensity_eq_integral_toReal_smul hρ_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hcongr, hval]
  have h0_int : (0 : ℝ) ∈ interior (integrableExpSet X μ) :=
    interior_maximal (fun t ht ↦ (hU_mgf t ht).1) hU_open h0_U
  have hmgf_eq : mgf X μ =ᶠ[𝓝 0] workMGF p.α := by
    filter_upwards [hU_open.mem_nhds h0_U] with t ht using (hU_mgf t ht).2
  have hXn_int : Integrable (fun qv : ℝ × ℝ ↦ X qv ^ n) μ :=
    integrable_pow_of_mem_interior_integrableExpSet h0_int n
  have hcongr_pow : (fun qv : ℝ × ℝ ↦
      (ENNReal.ofReal (eqPhaseDensity p.toOscillatorParams qv)).toReal • (X qv ^ n)) =
      fun qv ↦ X qv ^ n * eqPhaseDensity p.toOscillatorParams qv := by
    ext qv
    rw [smul_eq_mul, ENNReal.toReal_ofReal (eqPhaseDensity_nonneg p.toOscillatorParams qv),
      mul_comm]
  have hXρ_int :
      Integrable (fun qv : ℝ × ℝ ↦ X qv ^ n * eqPhaseDensity p.toOscillatorParams qv) := by
    dsimp [μ] at hXn_int
    rw [eqPhaseMeasure_def, integrable_withDensity_iff_integrable_smul' hρ_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hcongr_pow] at hXn_int
    exact hXn_int
  have h_scale : (fun qv : ℝ × ℝ ↦ (deltaMicroWork p qv.1 qv.2) ^ n *
      eqPhaseDensity p.toOscillatorParams qv) =
      fun qv ↦ p.T ^ n * (X qv ^ n * eqPhaseDensity p.toOscillatorParams qv) := by
    ext qv
    dsimp [X]
    rw [div_pow]
    have hTne : p.T ^ n ≠ 0 := pow_ne_zero n p.hT.ne'
    field_simp [hTne]
  refine ⟨by rw [h_scale]; exact hXρ_int.const_mul _, ?_⟩
  rw [h_scale, integral_const_mul, integral_mul_eqPhaseDensity_eq_integral,
    show (∫ qv : ℝ × ℝ, X qv ^ n ∂μ) = iteratedDeriv n (mgf X μ) 0 from
      (iteratedDeriv_mgf_zero h0_int n).symm, hmgf_eq.iteratedDeriv_eq n]

/-- Agreement of the first moment $T M_w'(0)$ with the direct phase-space expectation
$\langle W^1 \rangle$. -/
theorem integral_deltaMicroWork_pow_one_eq (p : DeltaProtocolParams) :
    ∫ qv, (deltaMicroWork p qv.1 qv.2) ^ 1 * eqPhaseDensity p.toOscillatorParams qv =
      p.T ^ 1 * iteratedDeriv 1 (workMGF p.α) 0 :=
  (integral_deltaMicroWork_pow_eq p 1).2

/-- Agreement of the second moment $T^2 M_w''(0)$ with the direct phase-space expectation
$\langle W^2 \rangle$. -/
theorem integral_deltaMicroWork_pow_two_eq (p : DeltaProtocolParams) :
    ∫ qv, (deltaMicroWork p qv.1 qv.2) ^ 2 * eqPhaseDensity p.toOscillatorParams qv =
      p.T ^ 2 * iteratedDeriv 2 (workMGF p.α) 0 :=
  (integral_deltaMicroWork_pow_eq p 2).2

/-- Agreement of the third moment $T^3 M_w'''(0)$ with the direct phase-space expectation
$\langle W^3 \rangle$ and Eq. (17c). -/
theorem integral_deltaMicroWork_pow_three_eq (p : DeltaProtocolParams) :
    ∫ qv, (deltaMicroWork p qv.1 qv.2) ^ 3 * eqPhaseDensity p.toOscillatorParams qv =
        p.T ^ 3 * iteratedDeriv 3 (workMGF p.α) 0 ∧
      ∫ qv, (deltaMicroWork p qv.1 qv.2) ^ 3 * eqPhaseDensity p.toOscillatorParams qv =
        (9 / 2 * p.α ^ 4 + 15 / 8 * p.α ^ 6) * p.T ^ 3 := by
  have h := (integral_deltaMicroWork_pow_eq p 3).2
  exact ⟨h, h.trans (delta_moment_three_eq p).1⟩

/-- Agreement of the fourth moment $T^4 M_w^{(4)}(0)$ with the direct phase-space expectation
$\langle W^4 \rangle$ and Eq. (17d). -/
theorem integral_deltaMicroWork_pow_four_eq (p : DeltaProtocolParams) :
    ∫ qv, (deltaMicroWork p qv.1 qv.2) ^ 4 * eqPhaseDensity p.toOscillatorParams qv =
        p.T ^ 4 * iteratedDeriv 4 (workMGF p.α) 0 ∧
      ∫ qv, (deltaMicroWork p qv.1 qv.2) ^ 4 * eqPhaseDensity p.toOscillatorParams qv =
        (9 * p.α ^ 4 + 45 / 2 * p.α ^ 6 + 105 / 16 * p.α ^ 8) * p.T ^ 4 := by
  have h := (integral_deltaMicroWork_pow_eq p 4).2
  exact ⟨h, h.trans (delta_moment_four_eq p).1⟩

/-- Evaluation $M_w(-1) = 1$ of the dimensionless work MGF at $t = -1$
(Eq. 19 of `arXiv:2402.12124v1`). -/
theorem workMGF_neg_one (p : DeltaProtocolParams) :
    workMGF p.α (-1) = 1 := by
  rw [workMGF_def]
  norm_num

/-- Jarzynski equality $\langle e^{-W/T} \rangle = M_w(-1) = 1$ for the cyclic delta protocol
($\Delta F = 0$, Eq. 19 of `arXiv:2402.12124v1`). -/
theorem delta_jarzynski (p : DeltaProtocolParams) :
    ∫ qv, Real.exp (-deltaMicroWork p qv.1 qv.2 / p.T) *
      eqPhaseDensity p.toOscillatorParams qv = 1 := by
  have ht : 0 < 1 - p.α ^ 2 * ((-1 : ℝ) + (-1 : ℝ) ^ 2) := by norm_num
  have h := integral_exp_deltaMicroWork_eq_workMGF p ht
  have h_exp : (fun qv : ℝ × ℝ ↦ Real.exp (-deltaMicroWork p qv.1 qv.2 / p.T) *
      eqPhaseDensity p.toOscillatorParams qv) =
      fun qv ↦ Real.exp ((-1 : ℝ) * (deltaMicroWork p qv.1 qv.2 / p.T)) *
        eqPhaseDensity p.toOscillatorParams qv := by
    ext qv
    congr 2
    ring
  rw [h_exp, h, workMGF_neg_one]

end

end Papers.arxiv_2402_12124
