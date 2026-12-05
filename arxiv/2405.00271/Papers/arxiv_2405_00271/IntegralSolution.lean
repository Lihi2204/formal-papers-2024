module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Yamamoto, "Exact solution of the
   propagation of ON-OFF signals by dispersive waves", arXiv:2405.00271,
   https://arxiv.org/abs/2405.00271v1, DOI: https://doi.org/10.1088/1402-4896/ad478b. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.TrigPrincipalValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integral-Form Solution and Nondispersive Wave Propagation

Formalization under standard Lean axioms of Sections 1–3 and Appendix A of Ken Yamamoto,
*Exact solution of the propagation of ON--OFF signals by dispersive waves*, Physica Scripta 99,
065234 (2024), `arXiv:2405.00271v1` (`manuscript.tex`).

## Main declarations

* `phaseVelocity`, `groupVelocity`: phase velocity `ω(k) / k` and
  group velocity `dω(k) / dk` of a dispersion relation `ω : ℝ → ℝ`.
* `superpositionAnsatz`, `superpositionAnsatz_zero_right`,
  `superpositionAnsatz_zero_left`,
  `hasDerivAt_superpositionAnsatz_time_zero`,
  `deriv_superpositionAnsatz_time_zero_eq_zero_iff`: general superposition ansatz,
  initial/boundary identities, and Leibniz time-derivative reduction at `t = 0`.
* `sign_eq_dirichlet_integral`,
  `cos_mul_sign_eq_two_div_pi_mul_improperCauchyPV`,
  `improperCauchyPV_one_div_sq_sub_sq_mul_cos`: signed Dirichlet integral and
  shifted sine and cosine Cauchy principal-value identities.
* `dispersionWeight`, `generalWave`,
  `generalWave_zero_right`, `generalWave_zero_left`: dispersion
  weight `φ(k) = (2 / π) (k / (k^2 - K^2)) (1 / ω(k))` and causal Cauchy principal-value solution.
* `wave_eq_of_contDiff_sub`, `wave_eq_sin_mode`,
  `wave_eq_cos_mode`: classical 1D wave equation `∂_t^2 u = c^2 ∂_x^2 u` for `C^2`
  traveling profiles `f(x - c t)` and harmonic modes `sin(c k t - k x)`, `cos(c k t - k x)`.
* `nondispersiveWave`, `generalWave_linear`,
  `nondispersiveWave_eq_ite`, `nondispersiveWave_eq_dalembert`,
  `continuousOn_nondispersiveWave`, `nondispersiveWave_wave_eq_of_ne`,
  `not_differentiableAt_nondispersiveWave_wavefront`,
  `not_differentiableAt_nondispersiveWave_time_wavefront`,
  `nondispersiveWave_weak_wave_eq`: closed-form nondispersive solution for
  `ω(k) = c k`, exact derivation from `generalWave`, sharp-wavefront and d'Alembert forms,
  continuity on `[0, ∞) × ℝ`, classical wave equation off `x = c t`, wavefront non-smoothness, and
  weak wave equation on `(0, ∞) × (0, ∞)`.

## Source correspondence

* Section 1 (`manuscript.tex`, line 33): `phaseVelocity`,
  `phaseVelocity_def`, `groupVelocity`,
  `groupVelocity_def`.
* Section 2 & Appendix A.1:
  `\label{eq:initial1}` (`superpositionAnsatz_zero_right`,
  `generalWave_zero_right`, `nondispersiveWave_zero_right`);
  `\label{eq:initial2}` & `\label{eq:cos_sgn}`
  (`hasDerivAt_superpositionAnsatz_time_zero`,
  `deriv_superpositionAnsatz_time_zero`,
  `deriv_superpositionAnsatz_time_zero_eq_zero_iff`,
  `hasDerivAt_superpositionAnsatz_exp_linear`,
  `hasDerivAt_nondispersiveWave_time_zero`,
  `deriv_nondispersiveWave_time_zero`);
  `\label{eq:boundary}` (`superpositionAnsatz_zero_left`,
  `generalWave_zero_left`, `nondispersiveWave_zero_left`);
  `\label{eq:solution_int}` (`superpositionAnsatz`,
  `superpositionAnsatz_def`);
  `\label{eq:sgn}` (`hasImproperTailIntegral_one_div_mul_sin`,
  `sign_eq_dirichlet_integral`);
  `\label{eq:cos_sgn2}` & `\label{apdx:a2}`
  (`cos_mul_sign_eq_two_div_pi_mul_improperCauchyPV`);
  line 129 & `\label{eq:general_solution}` (`dispersionWeight`,
  `dispersionWeight_def`, `dispersionWeight_mul_omega`,
  `generalWave`, `generalWave_def`,
  `generalWave_of_neg`, `generalWave_of_nonneg`).
* Section 3 & Appendix A.2:
  line 155 (`phaseVelocity_linear`, `groupVelocity_linear`,
  `phaseVelocity_eq_groupVelocity_linear`);
  `\label{eq:waveeq}` (`wave_eq_of_contDiff_sub`, `wave_eq_sin_mode`,
  `wave_eq_cos_mode`, `nondispersiveWave_wave_eq_of_ne`);
  `\label{apdx:a3}` (`hasImproperCauchyPV_one_div_sq_sub_sq_mul_cos`,
  `improperCauchyPV_one_div_sq_sub_sq_mul_cos`);
  `\label{eq:solution_ck}` & lines 166–175 (`nondispersiveWave`,
  `nondispersiveWave_def`, `nondispersiveWave_of_neg`,
  `nondispersiveWave_of_nonneg`,
  `hasImproperCauchyPV_generalWave_linear_integrand`,
  `generalWave_linear`, `nondispersiveWave_eq_ite`,
  `nondispersiveWave_eq_dalembert`, `continuousOn_nondispersiveWave`,
  `not_differentiableAt_nondispersiveWave_wavefront`,
  `not_differentiableAt_nondispersiveWave_time_wavefront`,
  `nondispersiveWave_weak_wave_eq`, `exists_weak_wave_test_function`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2405_00271

/-! ### Section 1 & Section 2: Velocities, Superposition Ansatz, and Integral-Form Solution -/

/-- The phase velocity `v_p(k) = ω(k) / k` associated with a dispersion relation `ω : ℝ → ℝ`. -/
def phaseVelocity (ω : ℝ → ℝ) (k : ℝ) : ℝ := ω k / k

/-- Defining formula for `phaseVelocity`. -/
theorem phaseVelocity_def (ω : ℝ → ℝ) (k : ℝ) : phaseVelocity ω k = ω k / k := by rfl

/-- The group velocity `v_g(k) = dω(k) / dk` associated with a dispersion relation `ω : ℝ → ℝ`. -/
def groupVelocity (ω : ℝ → ℝ) (k : ℝ) : ℝ := deriv ω k

/-- Defining formula for `groupVelocity`. -/
theorem groupVelocity_def (ω : ℝ → ℝ) (k : ℝ) : groupVelocity ω k = deriv ω k := by rfl

/-- General mode-superposition ansatz on `[0, ∞)` with dispersion relation `ω` and weight `φ`. -/
def superpositionAnsatz (ω φ : ℝ → ℝ) (A Ω K x t : ℝ) : ℝ :=
  A / 2 * Real.sin (Ω * t - K * x) + A / 2 * Real.sin (Ω * t + K * x) - A / 2 * Ω *
    MeasureTheory.improperTailIntegral
      (fun k : ℝ ↦ φ k * (Real.cos (ω k * t - k * x) - Real.cos (ω k * t + k * x))) 0

/-- Defining formula for `superpositionAnsatz`. -/
theorem superpositionAnsatz_def (ω φ : ℝ → ℝ) (A Ω K x t : ℝ) :
    superpositionAnsatz ω φ A Ω K x t =
      A / 2 * Real.sin (Ω * t - K * x) + A / 2 * Real.sin (Ω * t + K * x) - A / 2 * Ω *
        MeasureTheory.improperTailIntegral
          (fun k : ℝ ↦ φ k * (Real.cos (ω k * t - k * x) - Real.cos (ω k * t + k * x))) 0 := by rfl

/-- Initial displacement identity `u(x, 0) = 0` for `superpositionAnsatz`, valid for all `ω`, `φ`.
-/
@[simp, grind =]
theorem superpositionAnsatz_zero_right (ω φ : ℝ → ℝ) (A Ω K x : ℝ) :
    superpositionAnsatz ω φ A Ω K x 0 = 0 := by
  rw [superpositionAnsatz_def]
  have hint : (fun k : ℝ ↦ φ k * (Real.cos (ω k * 0 - k * x) - Real.cos (ω k * 0 + k * x))) =
      fun _ : ℝ ↦ (0 : ℝ) := by funext k; simp [Real.cos_neg]
  rw [hint, MeasureTheory.improperTailIntegral_zero]; simp [Real.sin_neg]

/-- Source boundary identity `u(0, t) = A sin(Ω t)` for `superpositionAnsatz`, valid for all `ω`,
`φ`. -/
@[simp, grind =]
theorem superpositionAnsatz_zero_left (ω φ : ℝ → ℝ) (A Ω K t : ℝ) :
    superpositionAnsatz ω φ A Ω K 0 t = A * Real.sin (Ω * t) := by
  rw [superpositionAnsatz_def]
  have hint : (fun k : ℝ ↦ φ k * (Real.cos (ω k * t - k * 0) - Real.cos (ω k * t + k * 0))) =
      fun _ : ℝ ↦ (0 : ℝ) := by funext k; simp
  rw [hint, MeasureTheory.improperTailIntegral_zero]; simp only [mul_zero, sub_zero, add_zero]; ring

private lemma aestronglyMeasurable_superposition_integrand {ω φ : ℝ → ℝ}
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ici 0)))
    (hω : AEStronglyMeasurable ω (volume.restrict (Ici 0))) (x t : ℝ) :
    AEStronglyMeasurable
      (fun k : ℝ ↦ φ k * (Real.cos (ω k * t - k * x) - Real.cos (ω k * t + k * x)))
      (volume.restrict (Ici 0)) := by
  have hkx : AEStronglyMeasurable (fun k : ℝ ↦ k * x) (volume.restrict (Ici 0)) :=
    (measurable_id.mul_const x).aestronglyMeasurable
  exact hφ.mul ((Real.continuous_cos.comp_aestronglyMeasurable ((hω.mul_const t).sub hkx)).sub
    (Real.continuous_cos.comp_aestronglyMeasurable ((hω.mul_const t).add hkx)))

private lemma integrableOn_superposition_integrand {ω φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ici 0) volume)
    (hω : AEStronglyMeasurable ω (volume.restrict (Ici 0))) (x t : ℝ) :
    IntegrableOn (fun k : ℝ ↦ φ k * (Real.cos (ω k * t - k * x) - Real.cos (ω k * t + k * x)))
      (Ici 0) volume := by
  refine (hφ.norm.const_mul 2).mono'
    (aestronglyMeasurable_superposition_integrand hφ.aestronglyMeasurable hω x t)
    (Eventually.of_forall fun k ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hc1 := Real.abs_cos_le_one (ω k * t - k * x)
  have hc2 := Real.abs_cos_le_one (ω k * t + k * x)
  have hcos : |Real.cos (ω k * t - k * x) - Real.cos (ω k * t + k * x)| ≤ 2 :=
    (abs_sub _ _).trans (by linarith)
  linarith [mul_le_mul_of_nonneg_left hcos (abs_nonneg (φ k))]

/-- Leibniz differentiation of `superpositionAnsatz` at `t = 0` when `φ` and `φ * ω` are Lebesgue
integrable on `[0, ∞)` and `ω` is a.e. strongly measurable on `[0, ∞)`. -/
theorem hasDerivAt_superpositionAnsatz_time_zero {ω φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ici 0) volume) (hφω : IntegrableOn (fun k : ℝ ↦ φ k * ω k) (Ici 0) volume)
    (hω : AEStronglyMeasurable ω (volume.restrict (Ici 0))) (A Ω K x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ superpositionAnsatz ω φ A Ω K x t)
      (A * Ω * (Real.cos (K * x) - MeasureTheory.improperTailIntegral
        (fun k : ℝ ↦ φ k * ω k * Real.sin (k * x)) 0)) 0 := by
  set μ : Measure ℝ := volume.restrict (Ici 0)
  set F : ℝ → ℝ → ℝ := fun t k ↦ φ k * (Real.cos (ω k * t - k * x) - Real.cos (ω k * t + k * x))
  set F' : ℝ → ℝ → ℝ :=
    fun t k ↦ φ k * ω k * (Real.sin (ω k * t + k * x) - Real.sin (ω k * t - k * x))
  have htail_eq : ∀ t : ℝ, MeasureTheory.improperTailIntegral (F t) 0 = ∫ k, F t k ∂μ := fun t ↦
    (integrableOn_superposition_integrand hφ hω x t).hasImproperTailIntegral.improperTailIntegral_eq
  have hsin_meas : AEStronglyMeasurable (fun k : ℝ ↦ Real.sin (k * x)) μ :=
    (Real.continuous_sin.comp (continuous_id.mul continuous_const)).measurable.aestronglyMeasurable
  have hφω_sin_int : IntegrableOn (fun k : ℝ ↦ φ k * ω k * Real.sin (k * x)) (Ici 0) volume := by
    refine hφω.norm.mono' (hφω.aestronglyMeasurable.mul hsin_meas) (Eventually.of_forall fun k ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hF'0_eq : F' 0 = fun k : ℝ ↦ 2 * (φ k * ω k * Real.sin (k * x)) := by
    funext k; dsimp only [F']; rw [mul_zero, zero_add, zero_sub, Real.sin_neg]; ring
  have hF'0_meas : AEStronglyMeasurable (F' 0) μ :=
    hF'0_eq ▸ hφω_sin_int.aestronglyMeasurable.const_mul 2
  have hF_diff : ∀ᵐ k ∂μ, ∀ t ∈ (univ : Set ℝ), HasDerivAt (F · k) (F' t k) t :=
    Eventually.of_forall fun k t _ ↦
      ((((((hasDerivAt_id' t).const_mul (ω k)).sub_const (k * x)).cos).sub
        ((((hasDerivAt_id' t).const_mul (ω k)).add_const (k * x)).cos)).const_mul
        (φ k)).congr_deriv (by dsimp only [F']; ring)
  have hF'_bound : ∀ᵐ k ∂μ, ∀ t ∈ (univ : Set ℝ), ‖F' t k‖ ≤ 2 * ‖φ k * ω k‖ := by
    refine Eventually.of_forall fun k t _ ↦ ?_
    dsimp only [F']; rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := Real.abs_sin_le_one (ω k * t + k * x)
    have h2 := Real.abs_sin_le_one (ω k * t - k * x)
    have hsin : |Real.sin (ω k * t + k * x) - Real.sin (ω k * t - k * x)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith)
    linarith [mul_le_mul_of_nonneg_left hsin (abs_nonneg (φ k * ω k))]
  have hd_int : HasDerivAt (fun t : ℝ ↦ ∫ k, F t k ∂μ) (∫ k, F' 0 k ∂μ) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
      (Eventually.of_forall fun t ↦
        aestronglyMeasurable_superposition_integrand hφ.aestronglyMeasurable hω x t)
      (integrableOn_superposition_integrand hφ hω x 0) hF'0_meas hF'_bound
      (hφω.norm.const_mul 2) hF_diff).2
  have hd_tail : HasDerivAt (fun t : ℝ ↦ MeasureTheory.improperTailIntegral (F t) 0)
      (2 * MeasureTheory.improperTailIntegral (fun k : ℝ ↦ φ k * ω k * Real.sin (k * x)) 0) 0 := by
    have hval : ∫ k, F' 0 k ∂μ =
        2 * MeasureTheory.improperTailIntegral (fun k : ℝ ↦ φ k * ω k * Real.sin (k * x)) 0 := by
      rw [hF'0_eq, integral_const_mul, hφω_sin_int.hasImproperTailIntegral.improperTailIntegral_eq]
    simpa only [htail_eq, hval] using hd_int
  have hd_sin1 := (((hasDerivAt_id' (0 : ℝ)).const_mul Ω).sub_const (K * x)).sin.const_mul (A / 2)
  have hd_sin2 := (((hasDerivAt_id' (0 : ℝ)).const_mul Ω).add_const (K * x)).sin.const_mul (A / 2)
  refine ((hd_sin1.add hd_sin2).sub (hd_tail.const_mul (A / 2 * Ω))).congr_deriv ?_
  rw [mul_zero, zero_sub, zero_add, Real.cos_neg]; ring

/-- Value of `deriv (fun t ↦ superpositionAnsatz ω φ A Ω K x t) 0`. -/
theorem deriv_superpositionAnsatz_time_zero {ω φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ici 0) volume)
    (hφω : IntegrableOn (fun k : ℝ ↦ φ k * ω k) (Ici 0) volume)
    (hω : AEStronglyMeasurable ω (volume.restrict (Ici 0))) (A Ω K x : ℝ) :
    deriv (fun t : ℝ ↦ superpositionAnsatz ω φ A Ω K x t) 0 =
      A * Ω * (Real.cos (K * x) - MeasureTheory.improperTailIntegral
        (fun k : ℝ ↦ φ k * ω k * Real.sin (k * x)) 0) :=
  (hasDerivAt_superpositionAnsatz_time_zero hφ hφω hω A Ω K x).deriv

/-- Equivalence between `∂_t u(x, 0) = 0` for `superpositionAnsatz` (`A, Ω ≠ 0`, `x > 0`) and
`∫_0^∞ φ(k) ω(k) sin(k x) dk = cos(K x) sgn(x)`. -/
theorem deriv_superpositionAnsatz_time_zero_eq_zero_iff {ω φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ici 0) volume) (hφω : IntegrableOn (fun k : ℝ ↦ φ k * ω k) (Ici 0) volume)
    (hω : AEStronglyMeasurable ω (volume.restrict (Ici 0)))
    {A Ω : ℝ} (hA : A ≠ 0) (hΩ : Ω ≠ 0) (K : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun t : ℝ ↦ superpositionAnsatz ω φ A Ω K x t) 0 = 0 ↔
      MeasureTheory.improperTailIntegral (fun k : ℝ ↦ φ k * ω k * Real.sin (k * x)) 0 =
        Real.cos (K * x) * Real.sign x := by
  rw [deriv_superpositionAnsatz_time_zero hφ hφω hω A Ω K x, Real.sign_of_pos hx, mul_one,
    mul_eq_zero, or_iff_right (mul_ne_zero hA hΩ), sub_eq_zero, eq_comm]

/-- Concrete intended-domain instantiation of `hasDerivAt_superpositionAnsatz_time_zero` for
`φ(k) = exp(-2 k)` and `ω(k) = c k`. -/
theorem hasDerivAt_superpositionAnsatz_exp_linear (c A Ω K x : ℝ) :
    HasDerivAt (fun t : ℝ ↦
        superpositionAnsatz (fun k : ℝ ↦ c * k) (fun k : ℝ ↦ Real.exp (-2 * k)) A Ω K x t)
      (A * Ω * (Real.cos (K * x) - MeasureTheory.improperTailIntegral
        (fun k : ℝ ↦ Real.exp (-2 * k) * (c * k) * Real.sin (k * x)) 0)) 0 := by
  have hφ : IntegrableOn (fun k : ℝ ↦ Real.exp (-2 * k)) (Ici 0) volume :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).congr_set_ae Ioi_ae_eq_Ici.symm
  have hexp1 : IntegrableOn (fun k : ℝ ↦ Real.exp (-1 * k)) (Ici 0) volume :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_set_ae Ioi_ae_eq_Ici.symm
  have hω : AEStronglyMeasurable (fun k : ℝ ↦ c * k) (volume.restrict (Ici 0)) :=
    (measurable_const.mul measurable_id).aestronglyMeasurable
  have hφω : IntegrableOn (fun k : ℝ ↦ Real.exp (-2 * k) * (c * k)) (Ici 0) volume := by
    refine (hexp1.norm.const_mul |c|).mono' (hφ.aestronglyMeasurable.mul hω) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with k (hk : 0 ≤ k)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg hk]
    have hke : k ≤ Real.exp k := (by linarith : k ≤ k + 1).trans (Real.add_one_le_exp k)
    have hmul : Real.exp (-2 * k) * k ≤ Real.exp (-1 * k) :=
      (mul_le_mul_of_nonneg_left hke (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; ring_nf)
    linarith [mul_le_mul_of_nonneg_left hmul (abs_nonneg c)]
  exact hasDerivAt_superpositionAnsatz_time_zero hφ hφω hω A Ω K x

/-- Convergence of the signed Dirichlet improper tail integral `k ↦ (1 / k) * sin(k x)`. -/
theorem hasImproperTailIntegral_one_div_mul_sin (x : ℝ) :
    MeasureTheory.HasImproperTailIntegral (fun k : ℝ ↦ 1 / k * Real.sin (k * x)) 0
      (π / 2 * Real.sign x) :=
  (Real.hasImproperTailIntegral_sin_mul_div x).congr fun k _ ↦ (one_div_mul_eq_div k _).symm

/-- Signed Dirichlet integral identity `sgn(x) = (2 / π) ∫_0^∞ (1 / k) sin(k x) dk`. -/
theorem sign_eq_dirichlet_integral (x : ℝ) :
    Real.sign x =
      2 / π * MeasureTheory.improperTailIntegral (fun k : ℝ ↦ 1 / k * Real.sin (k * x)) 0 := by
  rw [(hasImproperTailIntegral_one_div_mul_sin x).improperTailIntegral_eq]
  field_simp [Real.pi_ne_zero]

/-- Shifted sine Cauchy PV `cos(K x) sgn(x) = (2 / π) PV ∫_0^∞ (k / (k^2 - K^2)) sin(k x) dk`. -/
theorem cos_mul_sign_eq_two_div_pi_mul_improperCauchyPV {K : ℝ} (hK : 0 < K) (x : ℝ) :
    Real.cos (K * x) * Real.sign x =
      2 / π * MeasureTheory.improperCauchyPV
        (fun k : ℝ ↦ k / (k ^ 2 - K ^ 2) * Real.sin (k * x)) K :=
  (Real.two_div_pi_mul_improperCauchyPV_sin hK x).symm

/-- Spectral dispersion weight `φ(k) = (2 / π) (k / (k^2 - K^2)) (1 / ω(k))`. -/
def dispersionWeight (ω : ℝ → ℝ) (K k : ℝ) : ℝ := 2 / π * (k / (k ^ 2 - K ^ 2)) * (1 / ω k)

/-- Defining formula for `dispersionWeight`. -/
theorem dispersionWeight_def (ω : ℝ → ℝ) (K k : ℝ) :
    dispersionWeight ω K k = 2 / π * (k / (k ^ 2 - K ^ 2)) * (1 / ω k) := by rfl

/-- Cancellation `φ(k) * ω(k) = (2 / π) (k / (k^2 - K^2))` whenever `ω(k) ≠ 0`. -/
@[simp, grind =]
theorem dispersionWeight_mul_omega (ω : ℝ → ℝ) (K : ℝ) {k : ℝ} (hω : ω k ≠ 0) :
    dispersionWeight ω K k * ω k = 2 / π * (k / (k ^ 2 - K ^ 2)) := by
  rw [dispersionWeight_def, mul_assoc, one_div_mul_cancel hω, mul_one]

/-- General causal integral-form wave solution for an arbitrary dispersion relation `ω`. -/
def generalWave (ω : ℝ → ℝ) (A Ω K x t : ℝ) : ℝ :=
  if t < 0 then 0
  else A / 2 * Real.sin (Ω * t - K * x) + A / 2 * Real.sin (Ω * t + K * x) - A / π * Ω *
    MeasureTheory.improperCauchyPV (fun k : ℝ ↦ k / (k ^ 2 - K ^ 2) * (1 / ω k) *
      (Real.cos (ω k * t - k * x) - Real.cos (ω k * t + k * x))) K

/-- Defining formula for `generalWave`. -/
theorem generalWave_def (ω : ℝ → ℝ) (A Ω K x t : ℝ) :
    generalWave ω A Ω K x t = if t < 0 then 0
      else A / 2 * Real.sin (Ω * t - K * x) + A / 2 * Real.sin (Ω * t + K * x) - A / π * Ω *
        MeasureTheory.improperCauchyPV (fun k : ℝ ↦ k / (k ^ 2 - K ^ 2) * (1 / ω k) *
          (Real.cos (ω k * t - k * x) - Real.cos (ω k * t + k * x))) K := by rfl

/-- Before source activation (`t < 0`), `generalWave` vanishes identically. -/
theorem generalWave_of_neg (ω : ℝ → ℝ) (A Ω K x : ℝ) {t : ℝ} (ht : t < 0) :
    generalWave ω A Ω K x t = 0 := by rw [generalWave_def, ite_eq_left ht]

/-- Formula for `generalWave` in the active regime `t ≥ 0`. -/
theorem generalWave_of_nonneg (ω : ℝ → ℝ) (A Ω K x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    generalWave ω A Ω K x t =
      A / 2 * Real.sin (Ω * t - K * x) + A / 2 * Real.sin (Ω * t + K * x) - A / π * Ω *
        MeasureTheory.improperCauchyPV (fun k : ℝ ↦ k / (k ^ 2 - K ^ 2) * (1 / ω k) *
          (Real.cos (ω k * t - k * x) - Real.cos (ω k * t + k * x))) K := by
  rw [generalWave_def, ite_eq_right (not_lt.mpr ht)]

/-- Initial displacement identity `generalWave ω A Ω K x 0 = 0` for all `ω`, `A`, `Ω`, `K`, `x`. -/
@[simp, grind =]
theorem generalWave_zero_right (ω : ℝ → ℝ) (A Ω K x : ℝ) : generalWave ω A Ω K x 0 = 0 := by
  rw [generalWave_of_nonneg ω A Ω K x le_rfl]
  have hint : (fun k : ℝ ↦ k / (k ^ 2 - K ^ 2) * (1 / ω k) *
      (Real.cos (ω k * 0 - k * x) - Real.cos (ω k * 0 + k * x))) = fun _ : ℝ ↦ (0 : ℝ) := by
    funext k; simp [Real.cos_neg]
  rw [hint, MeasureTheory.improperCauchyPV_zero]; simp [Real.sin_neg]

/-- Source boundary identity `generalWave ω A Ω K 0 t = A * sin(Ω t)` for all `t ≥ 0`. -/
theorem generalWave_zero_left (ω : ℝ → ℝ) (A Ω K : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    generalWave ω A Ω K 0 t = A * Real.sin (Ω * t) := by
  rw [generalWave_of_nonneg ω A Ω K 0 ht]
  have hint : (fun k : ℝ ↦ k / (k ^ 2 - K ^ 2) * (1 / ω k) *
      (Real.cos (ω k * t - k * 0) - Real.cos (ω k * t + k * 0))) = fun _ : ℝ ↦ (0 : ℝ) := by
    funext k; simp
  rw [hint, MeasureTheory.improperCauchyPV_zero]; simp only [mul_zero, sub_zero, add_zero]; ring

/-! ### Section 3 & Appendix A.2: Nondispersive Linear Dispersion `ω(k) = c k` -/

/-- For the linear dispersion relation `ω(k) = c k` and any `k ≠ 0`, `phaseVelocity` equals `c`. -/
theorem phaseVelocity_linear (c : ℝ) {k : ℝ} (hk : k ≠ 0) :
    phaseVelocity (fun k : ℝ ↦ c * k) k = c := by rw [phaseVelocity_def, mul_div_cancel_right₀ c hk]

/-- For the linear dispersion relation `ω(k) = c k`, `groupVelocity` equals `c` at every `k`. -/
@[simp, grind =]
theorem groupVelocity_linear (c k : ℝ) : groupVelocity (fun k : ℝ ↦ c * k) k = c := by
  rw [groupVelocity_def]; exact (((hasDerivAt_id k).const_mul c).congr_deriv (mul_one c)).deriv

/-- Nondispersive equality `v_p = v_g = c` for `ω(k) = c k` at every nonzero wavenumber `k ≠ 0`. -/
theorem phaseVelocity_eq_groupVelocity_linear (c : ℝ) {k : ℝ} (hk : k ≠ 0) :
    phaseVelocity (fun k : ℝ ↦ c * k) k = groupVelocity (fun k : ℝ ↦ c * k) k := by
  rw [phaseVelocity_linear c hk, groupVelocity_linear]

private lemma iteratedDeriv_two_eq_deriv_deriv (g : ℝ → ℝ) :
    iteratedDeriv 2 g = deriv (deriv g) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- Every `C^2` right-traveling d'Alembert profile `u(x, t) = f(x - c t)` satisfies
`∂_t^2 u = c^2 ∂_x^2 u`. -/
theorem wave_eq_of_contDiff_sub {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (c x t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ f (x - c * s)) t =
      c ^ 2 * iteratedDeriv 2 (fun y : ℝ ↦ f (y - c * t)) x := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.differentiable_iteratedDeriv' 1
  have hdt1 : deriv (fun s : ℝ ↦ f (x - c * s)) = fun s : ℝ ↦ -c * deriv f (x - c * s) := funext
    fun s ↦ (((hf1 (x - c * s)).hasDerivAt.comp s
      (((hasDerivAt_id' s).const_mul c).const_sub x)).congr_deriv (by ring)).deriv
  have hdt2 : HasDerivAt (fun s : ℝ ↦ -c * deriv f (x - c * s))
      (c ^ 2 * deriv (deriv f) (x - c * t)) t :=
    (((hf2 (x - c * t)).hasDerivAt.comp t
      (((hasDerivAt_id' t).const_mul c).const_sub x)).const_mul (-c)).congr_deriv (by ring)
  have hdx1 : deriv (fun y : ℝ ↦ f (y - c * t)) = fun y : ℝ ↦ deriv f (y - c * t) := funext
    fun y ↦ (((hf1 (y - c * t)).hasDerivAt.comp y
      ((hasDerivAt_id' y).sub_const (c * t))).congr_deriv (mul_one _)).deriv
  have hdx2 : HasDerivAt (fun y : ℝ ↦ deriv f (y - c * t)) (deriv (deriv f) (x - c * t)) x := by
    simpa only [Function.comp_def, mul_one] using
      (hf2 (x - c * t)).hasDerivAt.comp x ((hasDerivAt_id' x).sub_const (c * t))
  rw [iteratedDeriv_two_eq_deriv_deriv, iteratedDeriv_two_eq_deriv_deriv, hdt1, hdt2.deriv,
    hdx1, hdx2.deriv]

/-- Harmonic sine modes `u(x, t) = sin(c k t - k x)` satisfy `∂_t^2 u = c^2 ∂_x^2 u`. -/
theorem wave_eq_sin_mode (c k x t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ Real.sin (c * k * s - k * x)) t =
      c ^ 2 * iteratedDeriv 2 (fun y : ℝ ↦ Real.sin (c * k * t - k * y)) x := by
  have h := wave_eq_of_contDiff_sub (f := fun ξ : ℝ ↦ -Real.sin (k * ξ)) (by fun_prop) c x t
  have h1 : (fun s : ℝ ↦ -Real.sin (k * (x - c * s))) = fun s ↦ Real.sin (c * k * s - k * x) := by
    funext s; rw [← Real.sin_neg, show -(k * (x - c * s)) = c * k * s - k * x by ring]
  have h2 : (fun y : ℝ ↦ -Real.sin (k * (y - c * t))) = fun y ↦ Real.sin (c * k * t - k * y) := by
    funext y; rw [← Real.sin_neg, show -(k * (y - c * t)) = c * k * t - k * y by ring]
  rwa [h1, h2] at h

/-- Harmonic cosine modes `u(x, t) = cos(c k t - k x)` satisfy `∂_t^2 u = c^2 ∂_x^2 u`. -/
theorem wave_eq_cos_mode (c k x t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ Real.cos (c * k * s - k * x)) t =
      c ^ 2 * iteratedDeriv 2 (fun y : ℝ ↦ Real.cos (c * k * t - k * y)) x := by
  have h := wave_eq_of_contDiff_sub (f := fun ξ : ℝ ↦ Real.cos (k * ξ)) (by fun_prop) c x t
  have h1 : (fun s : ℝ ↦ Real.cos (k * (x - c * s))) = fun s ↦ Real.cos (c * k * s - k * x) := by
    funext s; rw [← Real.cos_neg (k * _), show -(k * (x - c * s)) = c * k * s - k * x by ring]
  have h2 : (fun y : ℝ ↦ Real.cos (k * (y - c * t))) = fun y ↦ Real.cos (c * k * t - k * y) := by
    funext y; rw [← Real.cos_neg (k * _), show -(k * (y - c * t)) = c * k * t - k * y by ring]
  rwa [h1, h2] at h

/-- Convergence of the cosine Cauchy PV `k ↦ (1 / (k^2 - K^2)) * cos(α k)` around `K > 0`. -/
theorem hasImproperCauchyPV_one_div_sq_sub_sq_mul_cos {K : ℝ} (hK : 0 < K) (α : ℝ) :
    MeasureTheory.HasImproperCauchyPV (fun k : ℝ ↦ 1 / (k ^ 2 - K ^ 2) * Real.cos (α * k)) K
      (-(π * Real.sin (α * K)) / (2 * K) * Real.sign α) :=
  (Real.hasImproperCauchyPV_cos_div_sq_sub_sq hK α).congr fun _ _ ↦ (one_div_mul_eq_div _ _).symm

/-- Cosine Cauchy PV `PV ∫_0^∞ (1 / (k^2 - K^2)) cos(α k) dk = -(π sin(α K)) / (2 K) * sgn(α)`. -/
theorem improperCauchyPV_one_div_sq_sub_sq_mul_cos {K : ℝ} (hK : 0 < K) (α : ℝ) :
    MeasureTheory.improperCauchyPV (fun k : ℝ ↦ 1 / (k ^ 2 - K ^ 2) * Real.cos (α * k)) K =
      -(π * Real.sin (α * K)) / (2 * K) * Real.sign α :=
  (hasImproperCauchyPV_one_div_sq_sub_sq_mul_cos hK α).improperCauchyPV_eq

/-- Closed-form nondispersive ON--OFF wave solution for `ω(k) = c k`. -/
def nondispersiveWave (A c Ω K x t : ℝ) : ℝ :=
  if t < 0 then 0 else A / 2 * (1 + Real.sign (c * t - x)) * Real.sin (Ω * t - K * x)

/-- Defining formula for `nondispersiveWave`. -/
theorem nondispersiveWave_def (A c Ω K x t : ℝ) :
    nondispersiveWave A c Ω K x t =
      if t < 0 then 0 else A / 2 * (1 + Real.sign (c * t - x)) * Real.sin (Ω * t - K * x) := by rfl

/-- Before source activation (`t < 0`), `nondispersiveWave` vanishes identically. -/
theorem nondispersiveWave_of_neg (A c Ω K x : ℝ) {t : ℝ} (ht : t < 0) :
    nondispersiveWave A c Ω K x t = 0 := by rw [nondispersiveWave_def, ite_eq_left ht]

/-- Formula for `nondispersiveWave` in the active regime `t ≥ 0`. -/
theorem nondispersiveWave_of_nonneg (A c Ω K x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    nondispersiveWave A c Ω K x t =
      A / 2 * (1 + Real.sign (c * t - x)) * Real.sin (Ω * t - K * x) := by
  rw [nondispersiveWave_def, ite_eq_right (not_lt.mpr ht)]

/-- Convergence and closed-form value of the `generalWave` integrand for `ω(k) = c k`. -/
theorem hasImproperCauchyPV_generalWave_linear_integrand {c K : ℝ} (hc : c ≠ 0) (hK : 0 < K)
    (x t : ℝ) : MeasureTheory.HasImproperCauchyPV
      (fun k : ℝ ↦ k / (k ^ 2 - K ^ 2) * (1 / (c * k)) *
        (Real.cos (c * k * t - k * x) - Real.cos (c * k * t + k * x))) K
      ((1 / c) * (-(π * Real.sin ((c * t - x) * K)) / (2 * K) * Real.sign (c * t - x) -
        -(π * Real.sin ((c * t + x) * K)) / (2 * K) * Real.sign (c * t + x))) := by
  have hpv1 := Real.hasImproperCauchyPV_cos_div_sq_sub_sq hK (c * t - x)
  have hpv2 := Real.hasImproperCauchyPV_cos_div_sq_sub_sq hK (c * t + x)
  refine ((hpv1.sub hpv2).const_mul (1 / c)).congr fun k hk_mem ↦ ?_
  dsimp only; rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk_ne_K : k - K ≠ 0 := sub_ne_zero.mpr hk_mem.2
    have hk_ne_negK : k + K ≠ 0 := by have hk0 : 0 ≤ k := hk_mem.1; linarith
    have hsq_ne : k ^ 2 - K ^ 2 ≠ 0 := sq_sub_sq k K ▸ mul_ne_zero hk_ne_negK hk_ne_K
    rw [show c * k * t - k * x = (c * t - x) * k by ring,
      show c * k * t + k * x = (c * t + x) * k by ring]
    field_simp [hc, hk, hsq_ne]

/-- Exact reduction of `generalWave` for the linear dispersion relation `ω(k) = c k` (`0 < c`,
`0 < K`, `Ω = c * K`) to `nondispersiveWave` on `x ≥ 0` and all `t : ℝ`. -/
theorem generalWave_linear {c K : ℝ} (hc : 0 < c) (hK : 0 < K) (A : ℝ) {Ω : ℝ}
    (hΩ : Ω = c * K) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    generalWave (fun k : ℝ ↦ c * k) A Ω K x t = nondispersiveWave A c Ω K x t := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [generalWave_of_neg _ _ _ _ _ ht, nondispersiveWave_of_neg _ _ _ _ _ ht]
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [generalWave_zero_right, nondispersiveWave_of_nonneg _ _ _ _ _ le_rfl]
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simp
      · rw [mul_zero, zero_sub, Real.sign_of_neg (neg_lt_zero.mpr hx_pos)]; ring
    · rw [generalWave_of_nonneg _ _ _ _ _ ht, nondispersiveWave_of_nonneg _ _ _ _ _ ht,
        (hasImproperCauchyPV_generalWave_linear_integrand hc.ne' hK x t).improperCauchyPV_eq,
        Real.sign_of_pos (by positivity : 0 < c * t + x), mul_one, hΩ,
        show (c * t - x) * K = c * K * t - K * x by ring,
        show (c * t + x) * K = c * K * t + K * x by ring]
      field_simp [hc.ne', hK.ne', Real.pi_ne_zero]; ring

/-- Piecewise sharp-wavefront characterization of `nondispersiveWave` for `Ω = c * K` and `t ≥ 0`:
`nondispersiveWave A c Ω K x t = if x ≤ c * t then A * sin(Ω t - K x) else 0` for every `x : ℝ`. -/
theorem nondispersiveWave_eq_ite (A c : ℝ) {Ω K : ℝ} (hΩ : Ω = c * K) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    nondispersiveWave A c Ω K x t = if x ≤ c * t then A * Real.sin (Ω * t - K * x) else 0 := by
  rw [nondispersiveWave_of_nonneg _ _ _ _ _ ht]
  rcases lt_trichotomy x (c * t) with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le, Real.sign_of_pos (sub_pos.mpr hlt)]; ring
  · rw [ite_eq_left le_rfl, hΩ, show c * K * t - K * (c * t) = 0 by ring, Real.sin_zero, mul_zero,
      mul_zero]
  · rw [ite_eq_right (not_le.mpr hgt), Real.sign_of_neg (sub_neg.mpr hgt)]; ring

/-- Single-variable d'Alembert traveling-wave representation of `nondispersiveWave` as a function
of `x - c * t` for `Ω = c * K` and `t ≥ 0`. -/
theorem nondispersiveWave_eq_dalembert (A c : ℝ) {Ω K : ℝ} (hΩ : Ω = c * K) (x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    nondispersiveWave A c Ω K x t =
      if x - c * t ≤ 0 then -A * Real.sin (K * (x - c * t)) else 0 := by
  rw [nondispersiveWave_eq_ite A c hΩ x ht]; simp only [sub_nonpos]; split_ifs with hle
  · rw [hΩ, show c * K * t - K * x = -(K * (x - c * t)) by ring, Real.sin_neg]; ring
  · rfl

/-- Initial displacement identity `nondispersiveWave A c Ω K x 0 = 0` on `x ≥ 0`. -/
theorem nondispersiveWave_zero_right (A c Ω K : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    nondispersiveWave A c Ω K x 0 = 0 := by
  rw [nondispersiveWave_of_nonneg _ _ _ _ _ le_rfl]; rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rw [mul_zero, zero_sub, Real.sign_of_neg (neg_lt_zero.mpr hx_pos)]; ring

/-- Initial velocity identity `∂_t u(x, 0) = 0` for `nondispersiveWave` at every `x > 0`. -/
theorem hasDerivAt_nondispersiveWave_time_zero (A c Ω K : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ nondispersiveWave A c Ω K x t) 0 0 := by
  have hcont : ContinuousAt (fun t : ℝ ↦ c * t - x) 0 := by fun_prop
  have hneg : ∀ᶠ t : ℝ in 𝓝 0, c * t - x < 0 := hcont.eventually_lt continuousAt_const (by linarith)
  refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [hneg] with t ht
  rw [nondispersiveWave_def]; split_ifs
  · rfl
  · rw [Real.sign_of_neg ht]; ring

/-- Value form `deriv (fun t ↦ nondispersiveWave A c Ω K x t) 0 = 0` for `x > 0`. -/
@[simp, grind =]
theorem deriv_nondispersiveWave_time_zero (A c Ω K : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun t : ℝ ↦ nondispersiveWave A c Ω K x t) 0 = 0 :=
  (hasDerivAt_nondispersiveWave_time_zero A c Ω K hx).deriv

/-- Source boundary identity `nondispersiveWave A c Ω K 0 t = A * sin(Ω t)` for `c > 0`, `t ≥ 0`. -/
theorem nondispersiveWave_zero_left (A : ℝ) {c : ℝ} (hc : 0 < c) (Ω K : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    nondispersiveWave A c Ω K 0 t = A * Real.sin (Ω * t) := by
  rw [nondispersiveWave_of_nonneg _ _ _ _ _ ht]; rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · rw [sub_zero, Real.sign_of_pos (mul_pos hc ht_pos), mul_zero, sub_zero]; ring

/-- Global continuity of `nondispersiveWave` on the half-plane `[0, ∞) × ℝ` when `Ω = c * K`. -/
theorem continuousOn_nondispersiveWave (A c : ℝ) {Ω K : ℝ} (hΩ : Ω = c * K) :
    ContinuousOn (fun p : ℝ × ℝ ↦ nondispersiveWave A c Ω K p.1 p.2) (Ici 0 ×ˢ univ) := by
  set F : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ c * p.2 then A * Real.sin (Ω * p.2 - K * p.1) else 0
  have hF_cont : Continuous F := Continuous.if_le (by fun_prop) continuous_const continuous_fst
    (continuous_const.mul continuous_snd) fun p hp ↦ by
      rw [hp, hΩ, show c * K * p.2 - K * (c * p.2) = 0 by ring, Real.sin_zero, mul_zero]
  rw [continuousOn_iff_continuous_domRestrict]
  have h_restr : (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)).domRestrict
      (fun p : ℝ × ℝ ↦ nondispersiveWave A c Ω K p.1 p.2) =
      fun q : ↥(Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) ↦ if q.1.2 ≤ 0 then (0 : ℝ) else F q.1 := by
    funext q; change nondispersiveWave A c Ω K q.1.1 q.1.2 = _
    rcases lt_trichotomy q.1.2 0 with ht | ht | ht
    · rw [nondispersiveWave_of_neg _ _ _ _ _ ht, ite_eq_left ht.le]
    · rw [ht, nondispersiveWave_zero_right A c Ω K q.2.1, ite_eq_left le_rfl]
    · rw [nondispersiveWave_eq_ite A c hΩ q.1.1 ht.le, ite_eq_right (not_le.mpr ht)]
  rw [h_restr]
  refine Continuous.if_le continuous_const (hF_cont.comp continuous_subtype_val)
    (continuous_snd.comp continuous_subtype_val) continuous_const fun q hq ↦ ?_
  dsimp only [F]; rw [hq, mul_zero]; split_ifs with hle
  · rw [le_antisymm hle q.2.1, mul_zero, mul_zero, sub_zero, Real.sin_zero, mul_zero]
  · rfl

/-- Away from `x = c * t` in `t > 0`, `nondispersiveWave` satisfies `∂_t^2 u = c^2 ∂_x^2 u`. -/
theorem nondispersiveWave_wave_eq_of_ne (A c : ℝ) {Ω K : ℝ} (hΩ : Ω = c * K) {x t : ℝ}
    (ht : 0 < t) (hne : x ≠ c * t) :
    iteratedDeriv 2 (fun s : ℝ ↦ nondispersiveWave A c Ω K x s) t =
      c ^ 2 * iteratedDeriv 2 (fun y : ℝ ↦ nondispersiveWave A c Ω K y t) x := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev_s : (fun s : ℝ ↦ nondispersiveWave A c Ω K x s) =ᶠ[𝓝 t]
        fun s : ℝ ↦ A * Real.sin (c * K * s - K * x) := by
      have hopen : IsOpen (Ioi (0 : ℝ) ∩ {s : ℝ | x < c * s}) :=
        isOpen_Ioi.inter (isOpen_lt continuous_const (continuous_const.mul continuous_id'))
      filter_upwards [hopen.mem_nhds ⟨ht, hlt⟩] with s ⟨hs_pos, hs_lt⟩
      rw [nondispersiveWave_eq_ite A c hΩ x hs_pos.le, ite_eq_left hs_lt.le, hΩ]
    have hev_y : (fun y : ℝ ↦ nondispersiveWave A c Ω K y t) =ᶠ[𝓝 x]
        fun y : ℝ ↦ A * Real.sin (c * K * t - K * y) := by
      have hopen : IsOpen {y : ℝ | y < c * t} := isOpen_lt continuous_id' continuous_const
      filter_upwards [hopen.mem_nhds hlt] with y hy_lt
      rw [nondispersiveWave_eq_ite A c hΩ y ht.le, ite_eq_left hy_lt.le, hΩ]
    have hwave := wave_eq_of_contDiff_sub (f := fun ξ : ℝ ↦ -A * Real.sin (K * ξ)) (by fun_prop)
      c x t
    have h1 : (fun s : ℝ ↦ -A * Real.sin (K * (x - c * s))) =
        fun s ↦ A * Real.sin (c * K * s - K * x) := by
      funext s; rw [show c * K * s - K * x = -(K * (x - c * s)) by ring, Real.sin_neg]; ring
    have h2 : (fun y : ℝ ↦ -A * Real.sin (K * (y - c * t))) =
        fun y ↦ A * Real.sin (c * K * t - K * y) := by
      funext y; rw [show c * K * t - K * y = -(K * (y - c * t)) by ring, Real.sin_neg]; ring
    rw [h1, h2] at hwave
    rw [iteratedDeriv_two_eq_deriv_deriv, iteratedDeriv_two_eq_deriv_deriv, hev_s.deriv.deriv_eq,
      hev_y.deriv.deriv_eq, ← iteratedDeriv_two_eq_deriv_deriv, ← iteratedDeriv_two_eq_deriv_deriv,
      hwave]
  · have hev_s : (fun s : ℝ ↦ nondispersiveWave A c Ω K x s) =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
      have hopen : IsOpen (Ioi (0 : ℝ) ∩ {s : ℝ | c * s < x}) :=
        isOpen_Ioi.inter (isOpen_lt (continuous_const.mul continuous_id') continuous_const)
      filter_upwards [hopen.mem_nhds ⟨ht, hgt⟩] with s ⟨hs_pos, hs_gt⟩
      rw [nondispersiveWave_eq_ite A c hΩ x hs_pos.le, ite_eq_right (not_le.mpr hs_gt)]
    have hev_y : (fun y : ℝ ↦ nondispersiveWave A c Ω K y t) =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
      have hopen : IsOpen {y : ℝ | c * t < y} := isOpen_lt continuous_const continuous_id'
      filter_upwards [hopen.mem_nhds hgt] with y hy_gt
      rw [nondispersiveWave_eq_ite A c hΩ y ht.le, ite_eq_right (not_le.mpr hy_gt)]
    rw [iteratedDeriv_two_eq_deriv_deriv, iteratedDeriv_two_eq_deriv_deriv,
      hev_s.deriv.deriv_eq, hev_y.deriv.deriv_eq]; simp

/-- Spatial non-differentiability of `nondispersiveWave` at `x = c * t` (`K > 0`, `A ≠ 0`). -/
theorem not_differentiableAt_nondispersiveWave_wavefront (c : ℝ) {A K t : ℝ}
    (hK : 0 < K) (hA : A ≠ 0) (ht : 0 ≤ t) :
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ nondispersiveWave A c (c * K) K x t) (c * t) := by
  intro hd
  set g : ℝ → ℝ := fun x ↦ nondispersiveWave A c (c * K) K x t
  have h0 : g (c * t) = 0 := by
    dsimp only [g]; rw [nondispersiveWave_eq_ite A c rfl (c * t) ht, ite_eq_left le_rfl,
      show c * K * t - K * (c * t) = 0 by ring, Real.sin_zero, mul_zero]
  have hright : HasDerivWithinAt g 0 (Ici (c * t)) (c * t) := by
    refine (hasDerivWithinAt_const (c * t) (Ici (c * t)) (0 : ℝ)).congr (fun x hx ↦ ?_) h0
    dsimp only [g]; rw [nondispersiveWave_eq_ite A c rfl x ht]
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with hxeq | hxgt
    · rw [← hxeq, ite_eq_left le_rfl, show c * K * t - K * (c * t) = 0 by ring,
        Real.sin_zero, mul_zero]
    · rw [ite_eq_right (not_le.mpr hxgt)]
  have hleft : HasDerivWithinAt g (-A * K) (Iic (c * t)) (c * t) := by
    have hd_sin : HasDerivAt (fun x : ℝ ↦ A * Real.sin (c * K * t - K * x)) (-A * K) (c * t) :=
      (((((hasDerivAt_id' (c * t)).const_mul K).const_sub (c * K * t)).sin).const_mul
        A).congr_deriv (by rw [show c * K * t - K * (c * t) = 0 by ring, Real.cos_zero]; ring)
    refine hd_sin.hasDerivWithinAt.congr (fun x hx ↦ ?_)
      (by rw [h0, show c * K * t - K * (c * t) = 0 by ring, Real.sin_zero, mul_zero])
    dsimp only [g]; rw [nondispersiveWave_eq_ite A c rfl x ht, ite_eq_left (mem_Iic.mp hx)]
  have hD0 := (uniqueDiffWithinAt_Ici (c * t)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hright
  have hDs := (uniqueDiffWithinAt_Iic (c * t)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hleft
  exact mul_ne_zero hA hK.ne' (by linarith)

/-- Temporal non-differentiability of `nondispersiveWave` at `x = c * t` (`c, K > 0`, `A ≠ 0`). -/
theorem not_differentiableAt_nondispersiveWave_time_wavefront {c A K t : ℝ}
    (hc : 0 < c) (hK : 0 < K) (hA : A ≠ 0) (ht : 0 ≤ t) :
    ¬ DifferentiableAt ℝ (fun s : ℝ ↦ nondispersiveWave A c (c * K) K (c * t) s) t := by
  intro hd
  set g : ℝ → ℝ := fun s ↦ nondispersiveWave A c (c * K) K (c * t) s
  have h0 : g t = 0 := by
    dsimp only [g]; rw [nondispersiveWave_eq_ite A c rfl (c * t) ht, ite_eq_left le_rfl,
      show c * K * t - K * (c * t) = 0 by ring, Real.sin_zero, mul_zero]
  have hleft : HasDerivWithinAt g 0 (Iic t) t := by
    refine (hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr (fun s hs ↦ ?_) h0
    dsimp only [g]; rcases lt_or_ge s 0 with hs_neg | hs_nonneg
    · exact nondispersiveWave_of_neg _ _ _ _ _ hs_neg
    · rw [nondispersiveWave_eq_ite A c rfl (c * t) hs_nonneg]
      rcases eq_or_lt_of_le (mem_Iic.mp hs) with rfl | hslt
      · rw [ite_eq_left le_rfl, show c * K * s - K * (c * s) = 0 by ring, Real.sin_zero, mul_zero]
      · rw [ite_eq_right (not_le.mpr (mul_lt_mul_of_pos_left hslt hc))]
  have hright : HasDerivWithinAt g (A * c * K) (Ici t) t := by
    have hd_sin : HasDerivAt (fun s : ℝ ↦ A * Real.sin (c * K * s - K * (c * t)))
        (A * c * K) t :=
      (((((hasDerivAt_id' t).const_mul (c * K)).sub_const (K * (c * t))).sin).const_mul
        A).congr_deriv (by rw [show c * K * t - K * (c * t) = 0 by ring, Real.cos_zero]; ring)
    refine hd_sin.hasDerivWithinAt.congr (fun s hs ↦ ?_)
      (by rw [h0, show c * K * t - K * (c * t) = 0 by ring, Real.sin_zero, mul_zero])
    dsimp only [g]; rw [nondispersiveWave_eq_ite A c rfl (c * t) (ht.trans (mem_Ici.mp hs)),
      ite_eq_left (mul_le_mul_of_nonneg_left (mem_Ici.mp hs) hc.le)]
  have hD0 := (uniqueDiffWithinAt_Iic t).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hleft
  have hDs := (uniqueDiffWithinAt_Ici t).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hright
  exact mul_ne_zero (mul_ne_zero hA hc.ne') hK.ne' (by linarith)

private lemma contDiff_two_snd_partials {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s : ℝ ↦ ψ (p.1, s)) p.2) ∧
      Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun s : ℝ ↦ ψ (p.1, s)) p.2) ∧
      (∀ x s : ℝ, HasDerivAt (fun τ : ℝ ↦ ψ (x, τ)) (deriv (fun r : ℝ ↦ ψ (x, r)) s) s) ∧
      (∀ x s : ℝ, HasDerivAt (fun τ : ℝ ↦ deriv (fun r : ℝ ↦ ψ (x, r)) τ)
        (iteratedDeriv 2 (fun r : ℝ ↦ ψ (x, r)) s) s) := by
  obtain ⟨f', hf'1, hf'_deriv⟩ := contDiff_succ_iff_hasFDerivAt.mp (hψ : ContDiff ℝ ((1 : ℕ) + 1) ψ)
  set g : ℝ × ℝ → ℝ := fun p ↦ f' p (0, 1)
  have hg1 : ContDiff ℝ 1 g := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hf'1
  obtain ⟨g', hg'_cont, hg'_deriv⟩ := contDiff_one_iff_hasFDerivAt.mp hg1
  have hd1 : ∀ x s : ℝ, HasDerivAt (fun τ : ℝ ↦ ψ (x, τ)) (g (x, s)) s := fun x s ↦
    (hf'_deriv (x, s)).comp_hasDerivAt s ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))
  have hg_eq : ∀ x s : ℝ, deriv (fun r : ℝ ↦ ψ (x, r)) s = g (x, s) := fun x s ↦ (hd1 x s).deriv
  have hd2 : ∀ x s : ℝ,
      HasDerivAt (fun τ : ℝ ↦ deriv (fun r : ℝ ↦ ψ (x, r)) τ) (g' (x, s) (0, 1)) s := fun x s ↦ by
    rw [funext (hg_eq x)]
    exact (hg'_deriv (x, s)).comp_hasDerivAt s ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))
  have hg'_eq : ∀ x s : ℝ, iteratedDeriv 2 (fun r : ℝ ↦ ψ (x, r)) s = g' (x, s) (0, 1) :=
    fun x s ↦ by rw [iteratedDeriv_two_eq_deriv_deriv]; exact (hd2 x s).deriv
  refine ⟨?_, ?_, fun x s ↦ hg_eq x s ▸ hd1 x s, fun x s ↦ hg'_eq x s ▸ hd2 x s⟩
  · simpa only [funext fun p : ℝ × ℝ ↦ hg_eq p.1 p.2] using hg1.continuous
  · have hc : Continuous (fun p : ℝ × ℝ ↦ g' p (0, 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp hg'_cont
    simpa only [funext fun p : ℝ × ℝ ↦ hg'_eq p.1 p.2] using hc

private lemma vanishing_of_notMem_tsupport {ψ : ℝ × ℝ → ℝ} {x t : ℝ} (h : (x, t) ∉ tsupport ψ) :
    ψ (x, t) = 0 ∧ deriv (fun s : ℝ ↦ ψ (x, s)) t = 0 ∧
      iteratedDeriv 2 (fun s : ℝ ↦ ψ (x, s)) t = 0 ∧
      deriv (fun y : ℝ ↦ ψ (y, t)) x = 0 ∧ iteratedDeriv 2 (fun y : ℝ ↦ ψ (y, t)) x = 0 := by
  have hev : ψ =ᶠ[𝓝 (x, t)] 0 := notMem_tsupport_iff_eventuallyEq.mp h
  have hev_s : (fun s : ℝ ↦ ψ (x, s)) =ᶠ[𝓝 t] 0 :=
    hev.comp_tendsto (continuousAt_const.prodMk continuousAt_id)
  have hev_y : (fun y : ℝ ↦ ψ (y, t)) =ᶠ[𝓝 x] 0 :=
    hev.comp_tendsto (continuousAt_id.prodMk continuousAt_const)
  refine ⟨hev.eq_of_nhds, by simpa using hev_s.deriv_eq, ?_, by simpa using hev_y.deriv_eq, ?_⟩
  · rw [iteratedDeriv_two_eq_deriv_deriv]; simpa using hev_s.deriv.deriv_eq
  · rw [iteratedDeriv_two_eq_deriv_deriv]; simpa using hev_y.deriv.deriv_eq

private lemma intervalIntegral_nondispersiveWave_dt2 (A : ℝ) {c Ω K x T : ℝ} (hc : 0 < c)
    (hΩ : Ω = c * K) (hx : 0 ≤ x) (hT : 0 < T) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hT_out : (x, T) ∉ tsupport ψ) (hxc_out : T ≤ x / c → (x, x / c) ∉ tsupport ψ) :
    ∫ t in (0 : ℝ)..T, nondispersiveWave A c Ω K x t *
      (iteratedDeriv 2 (fun s : ℝ ↦ ψ (x, s)) t + c ^ 2 * K ^ 2 * ψ (x, t)) =
      A * c * K * ψ (x, x / c) := by
  obtain ⟨_, hcont_dt2, hderiv_t1, hderiv_t2⟩ := contDiff_two_snd_partials hψ
  have hc_dt2 : Continuous (fun t : ℝ ↦ iteratedDeriv 2 (fun s : ℝ ↦ ψ (x, s)) t) := by
    simpa only [Function.comp_def] using hcont_dt2.comp (continuous_const.prodMk continuous_id')
  have hc_ψ : Continuous (fun t : ℝ ↦ ψ (x, t)) := by
    simpa only [Function.comp_def] using hψ.continuous.comp (continuous_const.prodMk continuous_id')
  have hf_cont : ContinuousOn (fun t : ℝ ↦ nondispersiveWave A c Ω K x t *
      (iteratedDeriv 2 (fun s : ℝ ↦ ψ (x, s)) t + c ^ 2 * K ^ 2 * ψ (x, t))) (Icc 0 T) := by
    have hu : ContinuousOn (fun t : ℝ ↦ nondispersiveWave A c Ω K x t) (Icc 0 T) := by
      simpa only [Function.comp_def] using (continuousOn_nondispersiveWave A c hΩ).comp
        (continuous_const.prodMk continuous_id').continuousOn fun _ _ ↦ ⟨hx, mem_univ _⟩
    exact hu.mul (hc_dt2.add (continuous_const.mul hc_ψ)).continuousOn
  rcases le_or_gt x (c * T) with hxcT | hxcT
  · have hxc_nonneg : 0 ≤ x / c := div_nonneg hx hc.le
    have hxc_le_T : x / c ≤ T := (div_le_iff₀ hc).mpr (mul_comm c T ▸ hxcT)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.mono (uIcc_of_le hxc_nonneg ▸ Icc_subset_Icc_right hxc_le_T)).intervalIntegrable
      (hf_cont.mono (uIcc_of_le hxc_le_T ▸ Icc_subset_Icc_left hxc_nonneg)).intervalIntegrable]
    have hzero : ∫ t in (0 : ℝ)..(x / c), nondispersiveWave A c Ω K x t *
        (iteratedDeriv 2 (fun s : ℝ ↦ ψ (x, s)) t + c ^ 2 * K ^ 2 * ψ (x, t)) = 0 := by
      refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le hxc_nonneg] at ht
      have hct_le : c * t ≤ x := by
        simpa only [mul_div_cancel₀ x hc.ne'] using mul_le_mul_of_nonneg_left ht.2 hc.le
      rw [nondispersiveWave_eq_ite A c hΩ x ht.1]; rcases lt_or_eq_of_le hct_le with hlt | heq
      · rw [ite_eq_right (not_le.mpr hlt), zero_mul]
      · rw [← heq, ite_eq_left le_rfl, hΩ, show c * K * t - K * (c * t) = 0 by ring,
          Real.sin_zero, mul_zero, zero_mul]
    let Ft : ℝ → ℝ := fun t ↦ A * Real.sin (c * K * t - K * x) * deriv (fun r : ℝ ↦ ψ (x, r)) t -
      A * c * K * Real.cos (c * K * t - K * x) * ψ (x, t)
    let gt : ℝ → ℝ := fun t ↦ A * Real.sin (c * K * t - K * x) *
      (iteratedDeriv 2 (fun r : ℝ ↦ ψ (x, r)) t + c ^ 2 * K ^ 2 * ψ (x, t))
    have hgt_cont : Continuous gt := by dsimp only [gt]; fun_prop
    have hd_Ft : ∀ t ∈ uIcc (x / c) T, HasDerivAt Ft (gt t) t := fun t _ ↦
      ((((((hasDerivAt_id' t).const_mul (c * K)).sub_const (K * x)).sin.const_mul A).mul
        (hderiv_t2 x t)).sub
        (((((hasDerivAt_id' t).const_mul (c * K)).sub_const (K * x)).cos.const_mul (A * c * K)).mul
          (hderiv_t1 x t))).congr_deriv (by dsimp only [gt]; ring)
    have hcongr : (∫ t in (x / c)..T, nondispersiveWave A c Ω K x t *
        (iteratedDeriv 2 (fun s : ℝ ↦ ψ (x, s)) t + c ^ 2 * K ^ 2 * ψ (x, t))) =
        ∫ t in (x / c)..T, gt t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hxc_le_T] at ht; dsimp only [gt]
      have hx_le : x ≤ c * t := by
        simpa only [mul_div_cancel₀ x hc.ne'] using mul_le_mul_of_nonneg_left ht.1 hc.le
      rw [nondispersiveWave_eq_ite A c hΩ x (hxc_nonneg.trans ht.1), ite_eq_left hx_le, hΩ]
    obtain ⟨hψ_T, hdt_T, _, _, _⟩ := vanishing_of_notMem_tsupport hT_out
    rw [hzero, zero_add, hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd_Ft (hgt_cont.intervalIntegrable _ _),
      (by dsimp only [Ft]; rw [hψ_T, hdt_T]; ring : Ft T = 0),
      (by dsimp only [Ft]; rw [show c * K * (x / c) - K * x = 0 by field_simp [hc.ne']; ring,
        Real.sin_zero, Real.cos_zero]; ring : Ft (x / c) = -(A * c * K * ψ (x, x / c))),
      zero_sub, neg_neg]
  · have hzero : ∫ t in (0 : ℝ)..T, nondispersiveWave A c Ω K x t *
        (iteratedDeriv 2 (fun s : ℝ ↦ ψ (x, s)) t + c ^ 2 * K ^ 2 * ψ (x, t)) = 0 := by
      refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le hT.le] at ht; rw [nondispersiveWave_eq_ite A c hΩ x ht.1,
        ite_eq_right (not_le.mpr ((mul_le_mul_of_nonneg_left ht.2 hc.le).trans_lt hxcT)), zero_mul]
    rw [hzero, (vanishing_of_notMem_tsupport
      (hxc_out ((lt_div_iff₀ hc).mpr (mul_comm c T ▸ hxcT)).le)).1, mul_zero]

private lemma intervalIntegral_nondispersiveWave_dx2 (A : ℝ) {c Ω K t M : ℝ} (hc : 0 < c)
    (hΩ : Ω = c * K) (ht : 0 ≤ t) (hctM : c * t ≤ M) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (h0_out : (0, t) ∉ tsupport ψ) :
    ∫ x in (0 : ℝ)..M, nondispersiveWave A c Ω K x t *
      (iteratedDeriv 2 (fun y : ℝ ↦ ψ (y, t)) x + K ^ 2 * ψ (x, t)) = A * K * ψ (c * t, t) := by
  have hψ_swap : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ψ (p.2, p.1)) :=
    hψ.comp (contDiff_snd.prodMk contDiff_fst)
  obtain ⟨_, hcont_dx2_sw, hderiv_x1, hderiv_x2⟩ := contDiff_two_snd_partials hψ_swap
  have hc_dx2 : Continuous (fun x : ℝ ↦ iteratedDeriv 2 (fun y : ℝ ↦ ψ (y, t)) x) := by
    simpa only [Function.comp_def] using hcont_dx2_sw.comp (continuous_const.prodMk continuous_id')
  have hc_ψ : Continuous (fun x : ℝ ↦ ψ (x, t)) := by
    simpa only [Function.comp_def] using hψ.continuous.comp (continuous_id'.prodMk continuous_const)
  have hct_nonneg : 0 ≤ c * t := mul_nonneg hc.le ht
  have hf_cont : ContinuousOn (fun x : ℝ ↦ nondispersiveWave A c Ω K x t *
      (iteratedDeriv 2 (fun y : ℝ ↦ ψ (y, t)) x + K ^ 2 * ψ (x, t))) (Icc 0 M) := by
    have hu : ContinuousOn (fun x : ℝ ↦ nondispersiveWave A c Ω K x t) (Icc 0 M) := by
      simpa only [Function.comp_def] using (continuousOn_nondispersiveWave A c hΩ).comp
        (continuous_id'.prodMk continuous_const).continuousOn
        (fun (_ : ℝ) (hx : _ ∈ Icc 0 M) ↦ ⟨hx.1, mem_univ _⟩)
    exact hu.mul (hc_dx2.add (continuous_const.mul hc_ψ)).continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.mono (uIcc_of_le hct_nonneg ▸ Icc_subset_Icc_right hctM)).intervalIntegrable
    (hf_cont.mono (uIcc_of_le hctM ▸ Icc_subset_Icc_left hct_nonneg)).intervalIntegrable]
  have hzero : ∫ x in (c * t)..M, nondispersiveWave A c Ω K x t *
      (iteratedDeriv 2 (fun y : ℝ ↦ ψ (y, t)) x + K ^ 2 * ψ (x, t)) = 0 := by
    refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hctM] at hx; rw [nondispersiveWave_eq_ite A c hΩ x ht]
    rcases eq_or_lt_of_le hx.1 with heq | hlt
    · rw [← heq, ite_eq_left le_rfl, hΩ, show c * K * t - K * (c * t) = 0 by ring,
        Real.sin_zero, mul_zero, zero_mul]
    · rw [ite_eq_right (not_le.mpr hlt), zero_mul]
  let Fx : ℝ → ℝ := fun x ↦ A * Real.sin (c * K * t - K * x) * deriv (fun y : ℝ ↦ ψ (y, t)) x +
    A * K * Real.cos (c * K * t - K * x) * ψ (x, t)
  let gx : ℝ → ℝ := fun x ↦ A * Real.sin (c * K * t - K * x) *
    (iteratedDeriv 2 (fun y : ℝ ↦ ψ (y, t)) x + K ^ 2 * ψ (x, t))
  have hgx_cont : Continuous gx := by dsimp only [gx]; fun_prop
  have hd_Fx : ∀ x ∈ uIcc (0 : ℝ) (c * t), HasDerivAt Fx (gx x) x := fun x _ ↦
    ((((((hasDerivAt_id' x).const_mul K).const_sub (c * K * t)).sin.const_mul A).mul
      (hderiv_x2 t x)).add
      (((((hasDerivAt_id' x).const_mul K).const_sub (c * K * t)).cos.const_mul (A * K)).mul
        (hderiv_x1 t x))).congr_deriv (by dsimp only [gx]; ring)
  have hcongr : (∫ x in (0 : ℝ)..(c * t), nondispersiveWave A c Ω K x t *
      (iteratedDeriv 2 (fun y : ℝ ↦ ψ (y, t)) x + K ^ 2 * ψ (x, t))) =
      ∫ x in (0 : ℝ)..(c * t), gx x := intervalIntegral.integral_congr fun x hx ↦ by
    rw [uIcc_of_le hct_nonneg] at hx; dsimp only [gx]
    rw [nondispersiveWave_eq_ite A c hΩ x ht, ite_eq_left hx.2, hΩ]
  obtain ⟨hψ_0, _, _, hdx_0, _⟩ := vanishing_of_notMem_tsupport h0_out
  rw [hzero, add_zero, hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd_Fx (hgx_cont.intervalIntegrable _ _),
    (by dsimp only [Fx]; rw [show c * K * t - K * (c * t) = 0 by ring,
      Real.sin_zero, Real.cos_zero]; ring : Fx (c * t) = A * K * ψ (c * t, t)),
    (by dsimp only [Fx]; rw [hψ_0, hdx_0]; ring : Fx 0 = 0), sub_zero]

/-- Weak (distributional) wave equation on `(0, ∞) × (0, ∞)` for `nondispersiveWave`. -/
theorem nondispersiveWave_weak_wave_eq (A : ℝ) {c Ω K : ℝ} (hc : 0 < c) (hΩ : Ω = c * K)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ)
    (htsupp : tsupport ψ ⊆ Ioi 0 ×ˢ Ioi 0) :
    ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), nondispersiveWave A c Ω K p.1 p.2 *
      (iteratedDeriv 2 (fun s : ℝ ↦ ψ (p.1, s)) p.2 -
        c ^ 2 * iteratedDeriv 2 (fun y : ℝ ↦ ψ (y, p.2)) p.1) = 0 := by
  obtain ⟨R₀, hR₀_sub⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R : ℝ := max R₀ 0; have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  let T : ℝ := R + 1; have hT_pos : 0 < T := by linarith
  let M : ℝ := c * T + R + 1; have hM_gt_cT : c * T < M := by linarith
  have hM_pos : 0 < M := by positivity
  have hout_box : ∀ x t : ℝ, (x ≤ 0 ∨ M ≤ x ∨ t ≤ 0 ∨ T ≤ t) → (x, t) ∉ tsupport ψ := by
    intro x t hcond hmem
    have hpos := htsupp hmem; have hball := hR₀_sub hmem
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hball
    have hx_le : x ≤ R :=
      (le_abs_self x).trans ((le_max_left _ _).trans (hball.trans (le_max_left R₀ 0)))
    have ht_le : t ≤ R :=
      (le_abs_self t).trans ((le_max_right _ _).trans (hball.trans (le_max_left R₀ 0)))
    rcases hcond with hx0 | hxM | ht0 | htT
    · exact not_lt_of_ge hx0 hpos.1
    · linarith [mul_pos hc hT_pos]
    · exact not_lt_of_ge ht0 hpos.2
    · linarith
  have hcont_dt2 := (contDiff_two_snd_partials hψ).2.1
  have hcont_dx2 : Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun y : ℝ ↦ ψ (y, p.2)) p.1) := by
    simpa only [Function.comp_def] using
      (contDiff_two_snd_partials (hψ.comp (contDiff_snd.prodMk contDiff_fst))).2.1.comp
        (continuous_snd.prodMk continuous_fst)
  let V₁ : ℝ × ℝ → ℝ := fun p ↦ nondispersiveWave A c Ω K p.1 p.2 *
    (iteratedDeriv 2 (fun s : ℝ ↦ ψ (p.1, s)) p.2 + c ^ 2 * K ^ 2 * ψ p)
  let V₂ : ℝ × ℝ → ℝ := fun p ↦ nondispersiveWave A c Ω K p.1 p.2 *
    (iteratedDeriv 2 (fun y : ℝ ↦ ψ (y, p.2)) p.1 + K ^ 2 * ψ p)
  let W : ℝ × ℝ → ℝ := fun p ↦ V₁ p - c ^ 2 * V₂ p
  have hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ nondispersiveWave A c Ω K p.1 p.2)
      (Icc 0 M ×ˢ Icc 0 T) :=
    (continuousOn_nondispersiveWave A c hΩ).mono (prod_mono Icc_subset_Ici_self (subset_univ _))
  have hK_rect : IsCompact (Icc (0 : ℝ) M ×ˢ Icc (0 : ℝ) T) := isCompact_Icc.prod isCompact_Icc
  have hsub_ioc : Ioc (0 : ℝ) M ×ˢ Ioc (0 : ℝ) T ⊆ Icc 0 M ×ˢ Icc 0 T :=
    prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hV₁_int : IntegrableOn V₁ (Ioc 0 M ×ˢ Ioc 0 T) volume :=
    ((hu_cont.mul (hcont_dt2.continuousOn.add
      (continuousOn_const.mul hψ.continuous.continuousOn))).integrableOn_compact hK_rect).mono_set
      hsub_ioc
  have hV₂_int : IntegrableOn V₂ (Ioc 0 M ×ˢ Ioc 0 T) volume :=
    ((hu_cont.mul (hcont_dx2.continuousOn.add
      (continuousOn_const.mul hψ.continuous.continuousOn))).integrableOn_compact hK_rect).mono_set
      hsub_ioc
  rw [show (fun p : ℝ × ℝ ↦ nondispersiveWave A c Ω K p.1 p.2 *
      (iteratedDeriv 2 (fun s : ℝ ↦ ψ (p.1, s)) p.2 -
        c ^ 2 * iteratedDeriv 2 (fun y : ℝ ↦ ψ (y, p.2)) p.1)) = W by
    funext p; dsimp only [W, V₁, V₂]; ring]
  have htrunc : ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), W p =
      ∫ p in Ioc (0 : ℝ) M ×ˢ Ioc (0 : ℝ) T, W p := by
    rw [← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioi),
      ← integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ Ioc (0 : ℝ) M ×ˢ Ioc (0 : ℝ) T
    · have hp_pos : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := ⟨hp.1.1, hp.2.1⟩
      rw [indicator_of_mem hp_pos, indicator_of_mem hp]
    · rw [indicator_of_notMem hp]; by_cases hp_pos : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
      · rw [indicator_of_mem hp_pos]
        have hout : p.1 ≤ 0 ∨ M ≤ p.1 ∨ p.2 ≤ 0 ∨ T ≤ p.2 := by
          by_contra hnot; push Not at hnot
          exact hp ⟨⟨hp_pos.1, hnot.2.1.le⟩, ⟨hp_pos.2, hnot.2.2.2.le⟩⟩
        obtain ⟨hψ_0, _, hdt2_0, _, hdx2_0⟩ :=
          vanishing_of_notMem_tsupport (hout_box p.1 p.2 hout)
        have hψ_p : ψ p = 0 := by rw [← Prod.mk.eta (p := p), hψ_0]
        dsimp only [W, V₁, V₂]; rw [hψ_p, hdt2_0, hdx2_0]; ring
      · rw [indicator_of_notMem hp_pos]
  rw [htrunc, show (∫ p in Ioc (0 : ℝ) M ×ˢ Ioc (0 : ℝ) T, W p) =
    (∫ p in Ioc (0 : ℝ) M ×ˢ Ioc (0 : ℝ) T, V₁ p) -
      c ^ 2 * ∫ p in Ioc (0 : ℝ) M ×ˢ Ioc (0 : ℝ) T, V₂ p by
    dsimp only [W]; rw [integral_sub hV₁_int (hV₂_int.const_mul (c ^ 2)), integral_const_mul]]
  have hfub₁ : ∫ p in Ioc (0 : ℝ) M ×ˢ Ioc (0 : ℝ) T, V₁ p =
      ∫ x in (0 : ℝ)..M, ∫ t in (0 : ℝ)..T, V₁ (x, t) := by
    have hp := setIntegral_prod V₁ (Measure.volume_eq_prod ℝ ℝ ▸ hV₁_int)
    rw [← Measure.volume_eq_prod ℝ ℝ] at hp; rw [hp, ← intervalIntegral.integral_of_le hM_pos.le]
    exact intervalIntegral.integral_congr fun x _ ↦ (intervalIntegral.integral_of_le hT_pos.le).symm
  have hfub₂ : ∫ p in Ioc (0 : ℝ) M ×ˢ Ioc (0 : ℝ) T, V₂ p =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..M, V₂ (x, t) := by
    have hp' := setIntegral_prod V₂ (Measure.volume_eq_prod ℝ ℝ ▸ hV₂_int)
    rw [← Measure.volume_eq_prod ℝ ℝ] at hp'
    rw [hp', ← intervalIntegral.integral_of_le hM_pos.le,
      intervalIntegral.integral_congr fun x _ ↦ (intervalIntegral.integral_of_le hT_pos.le).symm]
    refine intervalIntegral_intervalIntegral_swap (F := fun x t ↦ V₂ (x, t)) ?_
    rwa [uIoc_of_le hM_pos.le, uIoc_of_le hT_pos.le]
  have h1D_t : ∀ x ∈ uIcc (0 : ℝ) M,
      ∫ t in (0 : ℝ)..T, V₁ (x, t) = A * c * K * ψ (x, x / c) := fun x hx ↦
    intervalIntegral_nondispersiveWave_dt2 A hc hΩ ((uIcc_of_le hM_pos.le ▸ hx).1) hT_pos hψ
      (hout_box x T (Or.inr (Or.inr (Or.inr le_rfl))))
      (fun hT_le ↦ hout_box x (x / c) (Or.inr (Or.inr (Or.inr hT_le))))
  have h1D_x : ∀ t ∈ uIcc (0 : ℝ) T,
      ∫ x in (0 : ℝ)..M, V₂ (x, t) = A * K * ψ (c * t, t) := fun t ht ↦ by
    have ht' := uIcc_of_le hT_pos.le ▸ ht
    exact intervalIntegral_nondispersiveWave_dx2 A hc hΩ ht'.1
      ((mul_le_mul_of_nonneg_left ht'.2 hc.le).trans hM_gt_cT.le) hψ (hout_box 0 t (Or.inl le_rfl))
  have hdiag_eq : ∫ x in (0 : ℝ)..M, ψ (x, x / c) = c * ∫ t in (0 : ℝ)..T, ψ (c * t, t) := by
    have hψ_diag_cont : Continuous (fun x : ℝ ↦ ψ (x, x / c)) :=
      hψ.continuous.comp (continuous_id'.prodMk (continuous_id'.div_const c))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hψ_diag_cont.intervalIntegrable 0 (c * T)) (hψ_diag_cont.intervalIntegrable (c * T) M)]
    have htail_zero : ∫ x in (c * T)..M, ψ (x, x / c) = 0 := by
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le hM_gt_cT.le] at hx
      exact (vanishing_of_notMem_tsupport (hout_box x (x / c)
        (Or.inr (Or.inr (Or.inr ((le_div_iff₀ hc).mpr (mul_comm c T ▸ hx.1))))))).1
    have hsub := intervalIntegral.integral_comp_mul_left (fun x : ℝ ↦ ψ (x, x / c)) hc.ne'
      (a := 0) (b := T)
    rw [mul_zero, (intervalIntegral.integral_congr fun t _ ↦ by
      rw [mul_div_cancel_left₀ t hc.ne'] :
      (∫ t in (0 : ℝ)..T, ψ (c * t, c * t / c)) = ∫ t in (0 : ℝ)..T, ψ (c * t, t)),
      smul_eq_mul] at hsub
    rw [htail_zero, add_zero,
      ← mul_inv_cancel_left₀ hc.ne' (∫ x in (0 : ℝ)..(c * T), ψ (x, x / c)), ← hsub]
  rw [hfub₁, hfub₂, intervalIntegral.integral_congr h1D_t, intervalIntegral.integral_congr h1D_x,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hdiag_eq]; ring

/-- Non-vacuity witness for `nondispersiveWave_weak_wave_eq`: there exists a nontrivial `C^2`
compactly supported test function `ψ : ℝ × ℝ → ℝ` supported inside `(0, ∞) × (0, ∞)` with
`ψ (1, 1) = 1`. -/
theorem exists_weak_wave_test_function :
    ∃ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ioi 0 ×ˢ Ioi 0 ∧ ψ (1, 1) = 1 := by
  have hmem : ((1 : ℝ), (1 : ℝ)) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := ⟨zero_lt_one, zero_lt_one⟩
  obtain ⟨ψ, htsupp, hsupp, hsmooth, -, hval⟩ :=
    exists_contDiff_tsupport_subset (n := (2 : ℕ)) ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hmem)
  exact ⟨ψ, hsmooth, hsupp, htsupp, hval⟩

end Papers.arxiv_2405_00271
end
end
