module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Yu. Osipenko, "Recovery of
   differential operators from a noisy Fourier transform", arXiv:2404.03917,
   https://arxiv.org/abs/2404.03917. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03917.GeneralHomogeneous

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Upper Error Bound for Optimal Recovery with Homogeneous Weights ($2 < p \le \infty$)

Spherical radial-angular integral evaluations, pointwise and Hölder-weighted $L^p$ estimates,
$L^2$ admissibility of the truncated multiplier product, and the worst-case error upper bound
`methodError_optimalMethodHomog_le` for $\widehat{m}$ from Section 3 of
K. Yu. Osipenko, *Recovery of differential operators from a noisy Fourier transform*
(`arXiv:2404.03917`, Theorem 1, lines 146–185), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2404_03917.methodError_optimalMethodHomog_le`.

## Source correspondence

- `main.tex` (`arXiv:2404.03917`, Section 3, Theorem 1, lines 146–185):
  `methodError_optimalMethodHomog_le`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology SchwartzMap

namespace Papers.arxiv_2404_03917

/-! ### Spherical Integrals, Weighted $L^p$ Bounds, and Upper Error Estimate -/

section UpperBound

private lemma integral_rpow_mul_posPart_rpow_eq {d : ℕ} {p : ℝ≥0∞} {ν η β r s : ℝ}
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hd : 2 ≤ d) (hp : 2 < p)
    (hψ_hom : IsHomogeneousDeg ψ η) (hφ_hom : IsHomogeneousDeg φ ν)
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hψ_ne : ∀ᵐ t, ψ t ≠ 0) (hφ_ne : ∀ᵐ t, φ t ≠ 0)
    (hγ_pos : 0 < gammaHomog d p ν η) (hγ_lt_one : gammaHomog d p ν η < 1)
    (hI_int : IntegrableOn (sphericalWeightIntegrand d p ν η φ ψ)
      (MeasureTheory.sphericalBox d))
    (hβ : 0 < β) (hr : 0 ≤ r) (hs : 0 < s) :
    Integrable (fun t ↦ ‖ψ t‖ ^ (qStarHomog d p ν η * gammaHomog d p ν η) *
      (β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) ^ r *
      (max 0 (1 - β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2)) ^ s) volume ∧
    ∫ t, ‖ψ t‖ ^ (qStarHomog d p ν η * gammaHomog d p ν η) *
      (β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) ^ r *
      (max 0 (1 - β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2)) ^ s ∂volume =
      β ^ (-(qStarHomog d p ν η * (1 - gammaHomog d p ν η) / 2)) *
        (ProbabilityTheory.beta (qStarHomog d p ν η * (1 - gammaHomog d p ν η) / 2 + r) (s + 1) /
          (2 * |ν - η|)) *
        sphericalWeightIntegral d p ν η φ ψ := by
  set γ := gammaHomog d p ν η
  set qs := qStarHomog d p ν η
  set v := qs * (1 - γ) / 2
  set C := β ^ (-v) * (ProbabilityTheory.beta (v + r) (s + 1) / (2 * |ν - η|))
  have hqs : 0 < qs := qStarHomog_pos hp hγ_pos
  have hv : 0 < v := div_pos (mul_pos hqs (sub_pos.mpr hγ_lt_one)) two_pos
  have hνε_ne : ν - η ≠ 0 := nu_sub_eta_ne_zero hγ_pos
  have h2νε_ne : 2 * (ν - η) ≠ 0 := mul_ne_zero two_ne_zero hνε_ne
  have h2νε_abs : |2 * (ν - η)| = 2 * |ν - η| := by
    rw [abs_mul, abs_of_pos two_pos]
  have hC_nn : 0 ≤ C := by
    have hb := ProbabilityTheory.beta_pos (add_pos_of_pos_of_nonneg hv hr) (add_pos hs zero_lt_one)
    positivity
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦
    ‖ψ t‖ ^ (qs * γ) * (β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) ^ r *
      (max 0 (1 - β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2)) ^ s
  have hf_meas : Measurable f := by
    have h1 : Measurable (fun t ↦ ‖ψ t‖) := continuous_norm.measurable.comp hψ_meas
    have h2 : Measurable (fun t ↦ ‖φ t‖) := continuous_norm.measurable.comp hφ_meas
    have hratio : Measurable (fun t ↦ β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) :=
      (measurable_const.mul (h2.pow_const 2)).div (h1.pow_const 2)
    exact ((h1.pow_const _).mul (hratio.pow_const _)).mul
      ((measurable_const.max (measurable_const.sub hratio)).pow_const _)
  have hf_nn : ∀ t, 0 ≤ f t := fun t ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg (le_max_left _ _) _)
  have hI_nn := ae_sphericalWeightIntegrand_nonneg (p := p) (ν := ν) (η := η) (φ := φ) (ψ := ψ) hd
  have hlint_eq : ∫⁻ t : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (f t) =
      ENNReal.ofReal (C * sphericalWeightIntegral d p ν η φ ψ) := by
    rw [MeasureTheory.lintegral_eq_spherical hd (fun t ↦ ENNReal.ofReal (f t))
      (ENNReal.measurable_ofReal.comp hf_meas)]
    have hae_ω : ∀ᵐ ω ∂volume.restrict (MeasureTheory.sphericalBox d),
        ENNReal.ofReal (MeasureTheory.sphericalJacobian d ω) *
          (∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
            ENNReal.ofReal (f (MeasureTheory.sphericalCoord d ρ ω))) =
          ENNReal.ofReal (C * sphericalWeightIntegrand d p ν η φ ψ ω) := by
      filter_upwards [ae_sphericalDir_ne_zero hd hψ_hom hψ_meas hψ_ne,
        ae_sphericalDir_ne_zero hd hφ_hom hφ_meas hφ_ne,
        ae_sphericalJacobian_pos hd] with ω hψω hφω hjac
      set wψ : ℝ := ‖ψ (MeasureTheory.sphericalDir d ω)‖
      set wφ : ℝ := ‖φ (MeasureTheory.sphericalDir d ω)‖
      have hwψ : 0 < wψ := norm_pos_iff.mpr hψω
      have hwφ : 0 < wφ := norm_pos_iff.mpr hφω
      set c : ℝ := β * wφ ^ 2 / wψ ^ 2
      have hc : 0 < c := by positivity
      set αrad : ℝ := (d : ℝ) + qs * γ * η + 2 * (ν - η) * r
      have hαrad_div : αrad / (2 * (ν - η)) = v + r := by
        have hdim := dim_add_qStar_gamma_eta (d := d) (p := p) (ν := ν) (η := η) hp hγ_pos
        dsimp only [αrad, v, γ, qs]
        rw [hdim]
        field_simp [hνε_ne]
      have hneg_αrad : -αrad / (2 * (ν - η)) = -(v + r) := by
        rw [neg_div, hαrad_div]
      have hrad_congr :
          (∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
            ENNReal.ofReal (f (MeasureTheory.sphericalCoord d ρ ω))) =
          ENNReal.ofReal (wψ ^ (qs * γ) * c ^ r) *
            ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal
              (ρ ^ (αrad - 1) * (max 0 (1 - c * ρ ^ (2 * (ν - η)))) ^ ((s + 1) - 1)) := by
        have hmeas_rad : Measurable (fun ρ : ℝ ↦ ENNReal.ofReal
            (ρ ^ (αrad - 1) * (max 0 (1 - c * ρ ^ (2 * (ν - η)))) ^ ((s + 1) - 1))) := by
          refine ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).mul ?_)
          exact (measurable_const.max (measurable_const.sub
            (measurable_const.mul (measurable_id.pow_const _)))).pow_const _
        rw [← lintegral_const_mul _ hmeas_rad]
        refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
        have hρ0 : 0 < ρ := hρ
        have hψ_sc : ‖ψ (MeasureTheory.sphericalCoord d ρ ω)‖ = ρ ^ η * wψ := by
          rw [MeasureTheory.sphericalCoord_def, hψ_hom ρ hρ0]
        have hφ_sc : ‖φ (MeasureTheory.sphericalCoord d ρ ω)‖ = ρ ^ ν * wφ := by
          rw [MeasureTheory.sphericalCoord_def, hφ_hom ρ hρ0]
        have hratio_sc : β * ‖φ (MeasureTheory.sphericalCoord d ρ ω)‖ ^ 2 /
            ‖ψ (MeasureTheory.sphericalCoord d ρ ω)‖ ^ 2 = c * ρ ^ (2 * (ν - η)) := by
          rw [hφ_sc, hψ_sc, mul_pow, mul_pow]
          have hρ_div : (ρ ^ ν) ^ 2 / (ρ ^ η) ^ 2 = ρ ^ (2 * (ν - η)) := by
            rw [← Real.rpow_natCast (ρ ^ ν) 2, ← Real.rpow_natCast (ρ ^ η) 2,
              ← Real.rpow_mul hρ0.le, ← Real.rpow_mul hρ0.le, ← Real.rpow_sub hρ0]
            congr 1; norm_cast; ring
          calc
            β * ((ρ ^ ν) ^ 2 * wφ ^ 2) / ((ρ ^ η) ^ 2 * wψ ^ 2)
                = (β * wφ ^ 2 / wψ ^ 2) * ((ρ ^ ν) ^ 2 / (ρ ^ η) ^ 2) := by ring
            _ = c * ρ ^ (2 * (ν - η)) := by rw [hρ_div]
        have hterm1 : ‖ψ (MeasureTheory.sphericalCoord d ρ ω)‖ ^ (qs * γ) =
            wψ ^ (qs * γ) * ρ ^ (qs * γ * η) := by
          rw [hψ_sc, Real.mul_rpow (Real.rpow_nonneg hρ0.le _) hwψ.le, ← Real.rpow_mul hρ0.le,
            mul_comm (ρ ^ _), mul_comm η]
        have hterm2 : (c * ρ ^ (2 * (ν - η))) ^ r = c ^ r * ρ ^ (2 * (ν - η) * r) := by
          rw [Real.mul_rpow hc.le (Real.rpow_nonneg hρ0.le _), ← Real.rpow_mul hρ0.le]
        have hρ_d1 : ρ ^ (d - 1) = ρ ^ ((d : ℝ) - 1) := by
          rw [← Real.rpow_natCast ρ (d - 1), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        have hρ_comb : ρ ^ ((d : ℝ) - 1) * (ρ ^ (qs * γ * η) * ρ ^ (2 * (ν - η) * r)) =
            ρ ^ (αrad - 1) := by
          rw [← Real.rpow_add hρ0, ← Real.rpow_add hρ0]
          congr 1; dsimp [αrad]; ring
        rw [← ENNReal.ofReal_mul (pow_nonneg hρ0.le _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hwψ.le _) (Real.rpow_nonneg hc.le _))]
        congr 1
        dsimp only [f]
        rw [hratio_sc, hterm1, hterm2, hρ_d1, add_sub_cancel_right]
        calc
          ρ ^ ((d : ℝ) - 1) *
              ((wψ ^ (qs * γ) * ρ ^ (qs * γ * η)) * (c ^ r * ρ ^ (2 * (ν - η) * r)) *
                (max 0 (1 - c * ρ ^ (2 * (ν - η)))) ^ s)
              = (wψ ^ (qs * γ) * c ^ r) *
                  ((ρ ^ ((d : ℝ) - 1) * (ρ ^ (qs * γ * η) * ρ ^ (2 * (ν - η) * r))) *
                    (max 0 (1 - c * ρ ^ (2 * (ν - η)))) ^ s) := by ring
          _ = (wψ ^ (qs * γ) * c ^ r) *
                (ρ ^ (αrad - 1) * (max 0 (1 - c * ρ ^ (2 * (ν - η)))) ^ s) := by rw [hρ_comb]
      rw [hrad_congr, lintegral_rpow_mul_one_sub_rpow_posPart_ne_zero
        (hαrad_div ▸ add_pos_of_pos_of_nonneg hv hr) (add_pos hs zero_lt_one)
        (by linarith) h2νε_ne hc, hαrad_div, hneg_αrad, h2νε_abs]
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hwψ.le _) (Real.rpow_nonneg hc.le _)),
        ← ENNReal.ofReal_mul hjac.le]
      congr 1
      have hc_pow : c ^ r * c ^ (-(v + r)) = β ^ (-v) * wψ ^ (2 * v) / wφ ^ (2 * v) := by
        rw [← Real.rpow_add hc, show r + -(v + r) = -v by ring]
        dsimp only [c]
        rw [Real.div_rpow (mul_nonneg hβ.le (sq_nonneg _)) (sq_nonneg _),
          Real.mul_rpow hβ.le (sq_nonneg _), ← Real.rpow_natCast wφ 2, ← Real.rpow_natCast wψ 2,
          ← Real.rpow_mul hwφ.le, ← Real.rpow_mul hwψ.le, Nat.cast_ofNat,
          show 2 * -v = -(2 * v) by ring, Real.rpow_neg hwφ.le, Real.rpow_neg hwψ.le,
          div_inv_eq_mul]
        ring
      have hwψ_comb : wψ ^ (qs * γ) * wψ ^ (2 * v) = wψ ^ qs := by
        rw [← Real.rpow_add hwψ]
        congr 1; dsimp [v]; ring
      have h2v : 2 * v = qs * (1 - γ) := by dsimp [v]; ring
      rw [sphericalWeightIntegrand_def]
      dsimp only [C, wψ, wφ, γ, qs]
      calc
        MeasureTheory.sphericalJacobian d ω *
            ((wψ ^ (qs * γ) * c ^ r) *
              (c ^ (-(v + r)) / (2 * |ν - η|) * ProbabilityTheory.beta (v + r) (s + 1)))
            = MeasureTheory.sphericalJacobian d ω * wψ ^ (qs * γ) * (c ^ r * c ^ (-(v + r))) *
                (ProbabilityTheory.beta (v + r) (s + 1) / (2 * |ν - η|)) := by ring
        _ = MeasureTheory.sphericalJacobian d ω * wψ ^ (qs * γ) *
              (β ^ (-v) * wψ ^ (2 * v) / wφ ^ (2 * v)) *
              (ProbabilityTheory.beta (v + r) (s + 1) / (2 * |ν - η|)) := by rw [hc_pow]
        _ = β ^ (-v) * (ProbabilityTheory.beta (v + r) (s + 1) / (2 * |ν - η|)) *
              ((wψ ^ (qs * γ) * wψ ^ (2 * v)) / wφ ^ (2 * v) *
                MeasureTheory.sphericalJacobian d ω) := by ring
        _ = β ^ (-v) * (ProbabilityTheory.beta (v + r) (s + 1) / (2 * |ν - η|)) *
              (wψ ^ qs / wφ ^ (qs * (1 - γ)) * MeasureTheory.sphericalJacobian d ω) := by
              rw [hwψ_comb, h2v]
    rw [lintegral_congr_ae hae_ω,
      ← ofReal_integral_eq_lintegral_ofReal (hI_int.const_mul C)
        (hI_nn.mono fun ω hω ↦ mul_nonneg hC_nn hω),
      integral_const_mul, ← sphericalWeightIntegral_def]
  have hint_f : Integrable f volume := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nn), hlint_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_f, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nn)
    hf_meas.aestronglyMeasurable, hlint_eq]
  exact ENNReal.toReal_ofReal (mul_nonneg hC_nn (integral_nonneg_of_ae hI_nn))

private lemma integral_indicator_lt_one_eq {d : ℕ} {p : ℝ≥0∞} {ν η β r : ℝ}
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hd : 2 ≤ d) (hp : 2 < p)
    (hψ_hom : IsHomogeneousDeg ψ η) (hφ_hom : IsHomogeneousDeg φ ν)
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hψ_ne : ∀ᵐ t, ψ t ≠ 0) (hφ_ne : ∀ᵐ t, φ t ≠ 0)
    (hγ_pos : 0 < gammaHomog d p ν η) (hγ_lt_one : gammaHomog d p ν η < 1)
    (hI_int : IntegrableOn (sphericalWeightIntegrand d p ν η φ ψ)
      (MeasureTheory.sphericalBox d))
    (hβ : 0 < β) (hr : 0 ≤ r) :
    let S : Set (EuclideanSpace ℝ (Fin d)) :=
      {t | ψ t ≠ 0 ∧ φ t ≠ 0 ∧ β * ‖φ t‖ ^ 2 < ‖ψ t‖ ^ 2}
    Integrable (S.indicator fun t ↦ ‖ψ t‖ ^ (qStarHomog d p ν η * gammaHomog d p ν η) *
      (β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) ^ r) volume ∧
    ∫ t, S.indicator (fun t ↦ ‖ψ t‖ ^ (qStarHomog d p ν η * gammaHomog d p ν η) *
      (β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) ^ r) t ∂volume =
      β ^ (-(qStarHomog d p ν η * (1 - gammaHomog d p ν η) / 2)) *
        (ProbabilityTheory.beta (qStarHomog d p ν η * (1 - gammaHomog d p ν η) / 2 + r) 1 /
          (2 * |ν - η|)) *
        sphericalWeightIntegral d p ν η φ ψ := by
  set γ := gammaHomog d p ν η
  set qs := qStarHomog d p ν η
  set v := qs * (1 - γ) / 2
  set C := β ^ (-v) * (ProbabilityTheory.beta (v + r) 1 / (2 * |ν - η|))
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {t | ψ t ≠ 0 ∧ φ t ≠ 0 ∧ β * ‖φ t‖ ^ 2 < ‖ψ t‖ ^ 2}
  have hqs : 0 < qs := qStarHomog_pos hp hγ_pos
  have hv : 0 < v := div_pos (mul_pos hqs (sub_pos.mpr hγ_lt_one)) two_pos
  have hνε_ne : ν - η ≠ 0 := nu_sub_eta_ne_zero hγ_pos
  have h2νε_ne : 2 * (ν - η) ≠ 0 := mul_ne_zero two_ne_zero hνε_ne
  have h2νε_abs : |2 * (ν - η)| = 2 * |ν - η| := by
    rw [abs_mul, abs_of_pos two_pos]
  have hC_nn : 0 ≤ C := by
    have hb := ProbabilityTheory.beta_pos (add_pos_of_pos_of_nonneg hv hr) zero_lt_one
    positivity
  have hS_meas : MeasurableSet S :=
    ((hψ_meas (measurableSet_singleton 0)).compl).inter
      (((hφ_meas (measurableSet_singleton 0)).compl).inter
        (measurableSet_lt
          (measurable_const.mul ((continuous_norm.measurable.comp hφ_meas).pow_const 2))
          ((continuous_norm.measurable.comp hψ_meas).pow_const 2)))
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    S.indicator fun t ↦ ‖ψ t‖ ^ (qs * γ) * (β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) ^ r
  have hf_meas : Measurable f := by
    have h1 : Measurable (fun t ↦ ‖ψ t‖) := continuous_norm.measurable.comp hψ_meas
    have h2 : Measurable (fun t ↦ ‖φ t‖) := continuous_norm.measurable.comp hφ_meas
    exact ((h1.pow_const _).mul (((measurable_const.mul (h2.pow_const 2)).div
      (h1.pow_const 2)).pow_const _)).indicator hS_meas
  have hf_nn : ∀ t, 0 ≤ f t := fun t ↦
    Set.indicator_nonneg (fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (by positivity) _)) t
  have hI_nn := ae_sphericalWeightIntegrand_nonneg (p := p) (ν := ν) (η := η) (φ := φ) (ψ := ψ) hd
  have hlint_eq : ∫⁻ t : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (f t) =
      ENNReal.ofReal (C * sphericalWeightIntegral d p ν η φ ψ) := by
    rw [MeasureTheory.lintegral_eq_spherical hd (fun t ↦ ENNReal.ofReal (f t))
      (ENNReal.measurable_ofReal.comp hf_meas)]
    have hae_ω : ∀ᵐ ω ∂volume.restrict (MeasureTheory.sphericalBox d),
        ENNReal.ofReal (MeasureTheory.sphericalJacobian d ω) *
          (∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
            ENNReal.ofReal (f (MeasureTheory.sphericalCoord d ρ ω))) =
          ENNReal.ofReal (C * sphericalWeightIntegrand d p ν η φ ψ ω) := by
      filter_upwards [ae_sphericalDir_ne_zero hd hψ_hom hψ_meas hψ_ne,
        ae_sphericalDir_ne_zero hd hφ_hom hφ_meas hφ_ne,
        ae_sphericalJacobian_pos hd] with ω hψω hφω hjac
      set wψ : ℝ := ‖ψ (MeasureTheory.sphericalDir d ω)‖
      set wφ : ℝ := ‖φ (MeasureTheory.sphericalDir d ω)‖
      have hwψ : 0 < wψ := norm_pos_iff.mpr hψω
      have hwφ : 0 < wφ := norm_pos_iff.mpr hφω
      set c : ℝ := β * wφ ^ 2 / wψ ^ 2
      have hc : 0 < c := by positivity
      set αrad : ℝ := (d : ℝ) + qs * γ * η + 2 * (ν - η) * r
      have hαrad_div : αrad / (2 * (ν - η)) = v + r := by
        have hdim := dim_add_qStar_gamma_eta (d := d) (p := p) (ν := ν) (η := η) hp hγ_pos
        dsimp only [αrad, v, γ, qs]
        rw [hdim]
        field_simp [hνε_ne]
      have hneg_αrad : -αrad / (2 * (ν - η)) = -(v + r) := by
        rw [neg_div, hαrad_div]
      have hrad_congr :
          (∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
            ENNReal.ofReal (f (MeasureTheory.sphericalCoord d ρ ω))) =
          ENNReal.ofReal (wψ ^ (qs * γ) * c ^ r) *
            ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal
              ({ρ : ℝ | c * ρ ^ (2 * (ν - η)) < 1}.indicator (fun ρ ↦ ρ ^ (αrad - 1)) ρ) := by
        have hmeas_rad : Measurable (fun ρ : ℝ ↦ ENNReal.ofReal
            ({ρ : ℝ | c * ρ ^ (2 * (ν - η)) < 1}.indicator (fun ρ ↦ ρ ^ (αrad - 1)) ρ)) :=
          ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).indicator
            (measurableSet_lt (measurable_const.mul (measurable_id.pow_const _)) measurable_const))
        rw [← lintegral_const_mul _ hmeas_rad]
        refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
        have hρ0 : 0 < ρ := hρ
        have hψ_sc : ‖ψ (MeasureTheory.sphericalCoord d ρ ω)‖ = ρ ^ η * wψ := by
          rw [MeasureTheory.sphericalCoord_def, hψ_hom ρ hρ0]
        have hφ_sc : ‖φ (MeasureTheory.sphericalCoord d ρ ω)‖ = ρ ^ ν * wφ := by
          rw [MeasureTheory.sphericalCoord_def, hφ_hom ρ hρ0]
        have hψ_sc_ne : ψ (MeasureTheory.sphericalCoord d ρ ω) ≠ 0 :=
          norm_pos_iff.mp (by rw [hψ_sc]; positivity)
        have hφ_sc_ne : φ (MeasureTheory.sphericalCoord d ρ ω) ≠ 0 :=
          norm_pos_iff.mp (by rw [hφ_sc]; positivity)
        have hratio_sc : β * ‖φ (MeasureTheory.sphericalCoord d ρ ω)‖ ^ 2 /
            ‖ψ (MeasureTheory.sphericalCoord d ρ ω)‖ ^ 2 = c * ρ ^ (2 * (ν - η)) := by
          rw [hφ_sc, hψ_sc, mul_pow, mul_pow]
          have hρ_div : (ρ ^ ν) ^ 2 / (ρ ^ η) ^ 2 = ρ ^ (2 * (ν - η)) := by
            rw [← Real.rpow_natCast (ρ ^ ν) 2, ← Real.rpow_natCast (ρ ^ η) 2,
              ← Real.rpow_mul hρ0.le, ← Real.rpow_mul hρ0.le, ← Real.rpow_sub hρ0]
            congr 1; norm_cast; ring
          calc
            β * ((ρ ^ ν) ^ 2 * wφ ^ 2) / ((ρ ^ η) ^ 2 * wψ ^ 2)
                = (β * wφ ^ 2 / wψ ^ 2) * ((ρ ^ ν) ^ 2 / (ρ ^ η) ^ 2) := by ring
            _ = c * ρ ^ (2 * (ν - η)) := by rw [hρ_div]
        have hmem_iff : MeasureTheory.sphericalCoord d ρ ω ∈ S ↔ c * ρ ^ (2 * (ν - η)) < 1 := by
          simp only [S, Set.mem_ofPred_eq]
          rw [← div_lt_one (sq_pos_of_pos (norm_pos_iff.mpr hψ_sc_ne)), hratio_sc]
          exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hψ_sc_ne, hφ_sc_ne, h⟩⟩
        rw [← ENNReal.ofReal_mul (pow_nonneg hρ0.le _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hwψ.le _) (Real.rpow_nonneg hc.le _))]
        congr 1
        by_cases hcond : c * ρ ^ (2 * (ν - η)) < 1
        · have hmemS : MeasureTheory.sphericalCoord d ρ ω ∈ S := hmem_iff.mpr hcond
          dsimp only [f]
          rw [Set.indicator_of_mem hmemS, Set.indicator_of_mem hcond, hratio_sc]
          have hterm1 : ‖ψ (MeasureTheory.sphericalCoord d ρ ω)‖ ^ (qs * γ) =
              wψ ^ (qs * γ) * ρ ^ (qs * γ * η) := by
            rw [hψ_sc, Real.mul_rpow (Real.rpow_nonneg hρ0.le _) hwψ.le, ← Real.rpow_mul hρ0.le,
              mul_comm (ρ ^ _), mul_comm η]
          have hterm2 : (c * ρ ^ (2 * (ν - η))) ^ r = c ^ r * ρ ^ (2 * (ν - η) * r) := by
            rw [Real.mul_rpow hc.le (Real.rpow_nonneg hρ0.le _), ← Real.rpow_mul hρ0.le]
          have hρ_d1 : ρ ^ (d - 1) = ρ ^ ((d : ℝ) - 1) := by
            rw [← Real.rpow_natCast ρ (d - 1), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          have hρ_comb : ρ ^ ((d : ℝ) - 1) * (ρ ^ (qs * γ * η) * ρ ^ (2 * (ν - η) * r)) =
              ρ ^ (αrad - 1) := by
            rw [← Real.rpow_add hρ0, ← Real.rpow_add hρ0]
            congr 1; dsimp [αrad]; ring
          rw [hterm1, hterm2, hρ_d1]
          calc
            ρ ^ ((d : ℝ) - 1) *
                ((wψ ^ (qs * γ) * ρ ^ (qs * γ * η)) * (c ^ r * ρ ^ (2 * (ν - η) * r)))
                = (wψ ^ (qs * γ) * c ^ r) *
                    (ρ ^ ((d : ℝ) - 1) * (ρ ^ (qs * γ * η) * ρ ^ (2 * (ν - η) * r))) := by ring
            _ = (wψ ^ (qs * γ) * c ^ r) * ρ ^ (αrad - 1) := by rw [hρ_comb]
        · have hnotS : MeasureTheory.sphericalCoord d ρ ω ∉ S := fun h ↦ hcond (hmem_iff.mp h)
          dsimp only [f]
          rw [Set.indicator_of_notMem hnotS, Set.indicator_of_notMem hcond, mul_zero, mul_zero]
      rw [hrad_congr, lintegral_rpow_mul_indicator_lt_one_ne_zero
        (hαrad_div ▸ add_pos_of_pos_of_nonneg hv hr) h2νε_ne hc, hαrad_div, hneg_αrad, h2νε_abs]
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hwψ.le _) (Real.rpow_nonneg hc.le _)),
        ← ENNReal.ofReal_mul hjac.le]
      congr 1
      have hc_pow : c ^ r * c ^ (-(v + r)) = β ^ (-v) * wψ ^ (2 * v) / wφ ^ (2 * v) := by
        rw [← Real.rpow_add hc, show r + -(v + r) = -v by ring]
        dsimp only [c]
        rw [Real.div_rpow (mul_nonneg hβ.le (sq_nonneg _)) (sq_nonneg _),
          Real.mul_rpow hβ.le (sq_nonneg _), ← Real.rpow_natCast wφ 2, ← Real.rpow_natCast wψ 2,
          ← Real.rpow_mul hwφ.le, ← Real.rpow_mul hwψ.le, Nat.cast_ofNat,
          show 2 * -v = -(2 * v) by ring, Real.rpow_neg hwφ.le, Real.rpow_neg hwψ.le,
          div_inv_eq_mul]
        ring
      have hwψ_comb : wψ ^ (qs * γ) * wψ ^ (2 * v) = wψ ^ qs := by
        rw [← Real.rpow_add hwψ]
        congr 1; dsimp [v]; ring
      have h2v : 2 * v = qs * (1 - γ) := by dsimp [v]; ring
      rw [sphericalWeightIntegrand_def]
      dsimp only [C, wψ, wφ, γ, qs]
      calc
        MeasureTheory.sphericalJacobian d ω *
            ((wψ ^ (qs * γ) * c ^ r) *
              (c ^ (-(v + r)) / (2 * |ν - η|) * ProbabilityTheory.beta (v + r) 1))
            = MeasureTheory.sphericalJacobian d ω * wψ ^ (qs * γ) * (c ^ r * c ^ (-(v + r))) *
                (ProbabilityTheory.beta (v + r) 1 / (2 * |ν - η|)) := by ring
        _ = MeasureTheory.sphericalJacobian d ω * wψ ^ (qs * γ) *
              (β ^ (-v) * wψ ^ (2 * v) / wφ ^ (2 * v)) *
              (ProbabilityTheory.beta (v + r) 1 / (2 * |ν - η|)) := by rw [hc_pow]
        _ = β ^ (-v) * (ProbabilityTheory.beta (v + r) 1 / (2 * |ν - η|)) *
              ((wψ ^ (qs * γ) * wψ ^ (2 * v)) / wφ ^ (2 * v) *
                MeasureTheory.sphericalJacobian d ω) := by ring
        _ = β ^ (-v) * (ProbabilityTheory.beta (v + r) 1 / (2 * |ν - η|)) *
              (wψ ^ qs / wφ ^ (qs * (1 - γ)) * MeasureTheory.sphericalJacobian d ω) := by
              rw [hwψ_comb, h2v]
    rw [lintegral_congr_ae hae_ω,
      ← ofReal_integral_eq_lintegral_ofReal (hI_int.const_mul C)
        (hI_nn.mono fun ω hω ↦ mul_nonneg hC_nn hω),
      integral_const_mul, ← sphericalWeightIntegral_def]
  have hint_f : Integrable f volume := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nn), hlint_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_f, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nn)
    hf_meas.aestronglyMeasurable, hlint_eq]
  exact ENNReal.toReal_ofReal (mul_nonneg hC_nn (integral_nonneg_of_ae hI_nn))

private lemma pointwise_error_bound {β : ℝ} (hβ : 0 < β) (φt ψt u v : ℂ) :
    let a := max 0 (1 - β * ‖φt‖ ^ 2 / ‖ψt‖ ^ 2)
    ‖ψt * u - ((a : ℝ) : ℂ) * ψt * v‖ ^ 2 ≤
      β * (‖φt‖ ^ 2 * ‖u‖ ^ 2) + ‖ψt‖ ^ 2 * a * ‖u - v‖ ^ 2 := by
  dsimp only
  set a : ℝ := max 0 (1 - β * ‖φt‖ ^ 2 / ‖ψt‖ ^ 2)
  have ha_nn : 0 ≤ a := le_max_left _ _
  have hdecomp : ψt * u - ((a : ℝ) : ℂ) * ψt * v =
      ((1 - a : ℝ) : ℂ) * (ψt * u) + ((a : ℝ) : ℂ) * (ψt * (u - v)) := by
    push_cast; ring
  have hnorm_le : ‖ψt * u - ((a : ℝ) : ℂ) * ψt * v‖ ≤
      |1 - a| * ‖ψt‖ * ‖u‖ + a * ‖ψt‖ * ‖u - v‖ := by
    rw [hdecomp]
    calc
      ‖((1 - a : ℝ) : ℂ) * (ψt * u) + ((a : ℝ) : ℂ) * (ψt * (u - v))‖
          ≤ ‖((1 - a : ℝ) : ℂ) * (ψt * u)‖ + ‖((a : ℝ) : ℂ) * (ψt * (u - v))‖ :=
            norm_add_le _ _
      _ = |1 - a| * ‖ψt‖ * ‖u‖ + a * ‖ψt‖ * ‖u - v‖ := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha_nn]
            ring
  by_cases hψ : ψt = 0
  · subst hψ
    simp only [zero_mul, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero]
    positivity
  · by_cases ha0 : 1 - β * ‖φt‖ ^ 2 / ‖ψt‖ ^ 2 ≤ 0
    · have ha_eq : a = 0 := max_eq_left ha0
      have h1_le : ‖ψt‖ ^ 2 ≤ β * ‖φt‖ ^ 2 := by
        have hdiv : 1 ≤ β * ‖φt‖ ^ 2 / ‖ψt‖ ^ 2 := by linarith
        simpa using (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hψ))).mp hdiv
      have hsq : ‖ψt * u - ((a : ℝ) : ℂ) * ψt * v‖ ^ 2 ≤ (‖ψt‖ * ‖u‖) ^ 2 := by
        nlinarith [norm_nonneg (ψt * u - ((a : ℝ) : ℂ) * ψt * v),
          show |1 - a| * ‖ψt‖ * ‖u‖ + a * ‖ψt‖ * ‖u - v‖ = ‖ψt‖ * ‖u‖ by
            rw [ha_eq]; simp]
      calc
        ‖ψt * u - ((a : ℝ) : ℂ) * ψt * v‖ ^ 2
            ≤ (‖ψt‖ * ‖u‖) ^ 2 := hsq
        _ = ‖ψt‖ ^ 2 * ‖u‖ ^ 2 := by ring
        _ ≤ β * ‖φt‖ ^ 2 * ‖u‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h1_le (sq_nonneg _)
        _ ≤ β * (‖φt‖ ^ 2 * ‖u‖ ^ 2) + ‖ψt‖ ^ 2 * a * ‖u - v‖ ^ 2 := by
              rw [ha_eq]; ring_nf; exact le_rfl
    · push Not at ha0
      have ha_eq : a = 1 - β * ‖φt‖ ^ 2 / ‖ψt‖ ^ 2 := max_eq_right ha0.le
      have h1a : 1 - a = β * ‖φt‖ ^ 2 / ‖ψt‖ ^ 2 := by linarith
      have h1a_nn : 0 ≤ 1 - a := by rw [h1a]; positivity
      have hβφ : β * ‖φt‖ ^ 2 = (1 - a) * ‖ψt‖ ^ 2 := by
        rw [h1a, div_mul_cancel₀ _ (sq_pos_of_pos (norm_pos_iff.mpr hψ)).ne']
      have habs : |1 - a| = 1 - a := abs_of_nonneg h1a_nn
      have hsq : ‖ψt * u - ((a : ℝ) : ℂ) * ψt * v‖ ^ 2 ≤
          ((1 - a) * ‖ψt‖ * ‖u‖ + a * ‖ψt‖ * ‖u - v‖) ^ 2 := by
        nlinarith [norm_nonneg (ψt * u - ((a : ℝ) : ℂ) * ψt * v),
          show 0 ≤ (1 - a) * ‖ψt‖ * ‖u‖ + a * ‖ψt‖ * ‖u - v‖ by positivity,
          show ‖ψt * u - ((a : ℝ) : ℂ) * ψt * v‖ ≤
            (1 - a) * ‖ψt‖ * ‖u‖ + a * ‖ψt‖ * ‖u - v‖ by rwa [← habs]]
      calc
        ‖ψt * u - ((a : ℝ) : ℂ) * ψt * v‖ ^ 2
            ≤ ((1 - a) * ‖ψt‖ * ‖u‖ + a * ‖ψt‖ * ‖u - v‖) ^ 2 := hsq
        _ ≤ (1 - a) * ‖ψt‖ ^ 2 * ‖u‖ ^ 2 + ‖ψt‖ ^ 2 * a * ‖u - v‖ ^ 2 := by
              have hdiff_sq :
                  0 ≤ a * (1 - a) * (‖ψt‖ * ‖u‖ - ‖ψt‖ * ‖u - v‖) ^ 2 := by positivity
              linarith [show ((1 - a) * ‖ψt‖ * ‖u‖ + a * ‖ψt‖ * ‖u - v‖) ^ 2 +
                a * (1 - a) * (‖ψt‖ * ‖u‖ - ‖ψt‖ * ‖u - v‖) ^ 2 =
                (1 - a) * ‖ψt‖ ^ 2 * ‖u‖ ^ 2 + ‖ψt‖ ^ 2 * a * ‖u - v‖ ^ 2 by ring]
        _ = β * (‖φt‖ ^ 2 * ‖u‖ ^ 2) + ‖ψt‖ ^ 2 * a * ‖u - v‖ ^ 2 := by
              rw [← hβφ]; ring

private lemma norm_rpow_eq_integral_of_pos {d : ℕ} {r : ℝ} (hr : 0 < r)
    (f : Lp ℂ (ENNReal.ofReal r) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖f‖ ^ r = ∫ t, ‖f t‖ ^ r ∂volume := by
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hptop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmem := Lp.memLp f
  have hint : Integrable (fun t ↦ ‖f t‖ ^ r) volume := by
    simpa [ENNReal.toReal_ofReal hr.le] using hmem.integrable_norm_rpow hp0 hptop
  have he : eLpNorm (fun t ↦ ‖f t‖ ^ r) 1 volume =
      eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal r) volume ^ r := by
    simpa using
      eLpNorm_norm_rpow (p := 1) (f : EuclideanSpace ℝ (Fin d) → ℂ) (Lp.aestronglyMeasurable f) hr
  have h1 : (eLpNorm (fun t ↦ ‖f t‖ ^ r) 1 volume).toReal = ∫ t, ‖f t‖ ^ r ∂volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun t ↦ Real.rpow_nonneg (norm_nonneg _) r)
        hint.aestronglyMeasurable]
    refine congrArg ENNReal.toReal (lintegral_congr fun t ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)]
  rw [Lp.norm_def, ENNReal.toReal_rpow, ← he, h1]

private lemma ae_norm_le_norm_top {d : ℕ}
    (f : Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ t ∂volume, ‖f t‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  have hne_top : eLpNormEssSup (f : EuclideanSpace ℝ (Fin d) → ℂ) volume ≠ ⊤ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
    exact (Lp.memLp f).eLpNorm_ne_top
  filter_upwards [ae_le_eLpNormEssSup (f := (f : EuclideanSpace ℝ (Fin d) → ℂ))
    (μ := volume)] with t ht
  rw [← ofReal_norm] at ht
  exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp ht

private lemma integral_weighted_norm_sq_le {d : ℕ} {p : ℝ≥0∞} {ν η β : ℝ}
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hd : 2 ≤ d) (hp : 2 < p)
    (hψ_hom : IsHomogeneousDeg ψ η) (hφ_hom : IsHomogeneousDeg φ ν)
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hψ_ne : ∀ᵐ t, ψ t ≠ 0) (hφ_ne : ∀ᵐ t, φ t ≠ 0)
    (hγ_pos : 0 < gammaHomog d p ν η) (hγ_lt_one : gammaHomog d p ν η < 1)
    (hI_int : IntegrableOn (sphericalWeightIntegrand d p ν η φ ψ)
      (MeasureTheory.sphericalBox d))
    (hβ : 0 < β)
    (z : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let a := fun t ↦ max 0 (1 - β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2)
    let K := β ^ (-(qStarHomog d p ν η * (1 - gammaHomog d p ν η) / 2)) *
      (ProbabilityTheory.beta (qStarHomog d p ν η * (1 - gammaHomog d p ν η) / 2)
        (qStarHomog d p ν η * gammaHomog d p ν η / 2 + 1) / (2 * |ν - η|)) *
      sphericalWeightIntegral d p ν η φ ψ
    Integrable (fun t ↦ ‖ψ t‖ ^ 2 * a t * ‖z t‖ ^ 2) volume ∧
      ∫ t, ‖ψ t‖ ^ 2 * a t * ‖z t‖ ^ 2 ∂volume ≤ K ^ (1 - 2 * invP p) * ‖z‖ ^ 2 := by
  dsimp only
  set γ := gammaHomog d p ν η
  set qs := qStarHomog d p ν η
  set a : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ max 0 (1 - β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2)
  set K : ℝ := β ^ (-(qs * (1 - γ) / 2)) *
    (ProbabilityTheory.beta (qs * (1 - γ) / 2) (qs * γ / 2 + 1) / (2 * |ν - η|)) *
    sphericalWeightIntegral d p ν η φ ψ
  have hqs : 0 < qs := qStarHomog_pos hp hγ_pos
  have ha_nn : ∀ t, 0 ≤ a t := fun t ↦ le_max_left _ _
  have hw_meas : Measurable (fun t ↦ ‖ψ t‖ ^ 2 * a t) := by
    have h1 : Measurable (fun t ↦ ‖ψ t‖) := continuous_norm.measurable.comp hψ_meas
    have h2 : Measurable (fun t ↦ ‖φ t‖) := continuous_norm.measurable.comp hφ_meas
    exact (h1.pow_const 2).mul (measurable_const.max (measurable_const.sub
      ((measurable_const.mul (h2.pow_const 2)).div (h1.pow_const 2))))
  have hprod_meas : AEStronglyMeasurable (fun t ↦ ‖ψ t‖ ^ 2 * a t * ‖z t‖ ^ 2) volume :=
    (hw_meas.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable z).norm.pow 2))
  by_cases hptop : p = ⊤
  · subst hptop
    have hqsg2 : qs * γ = 2 := by
      have h1 := qStar_mul_gamma_mul_half_sub_invP (d := d) (p := ⊤) (ν := ν) (η := η) hp hγ_pos
      simp only [invP_top, sub_zero] at h1
      linarith
    have hbase := integral_rpow_mul_posPart_rpow_eq hd hp hψ_hom hφ_hom hφ_meas hψ_meas
      hψ_ne hφ_ne hγ_pos hγ_lt_one hI_int hβ le_rfl zero_lt_one
    have hw_eq : (fun t ↦ ‖ψ t‖ ^ 2 * a t) =
        fun t ↦ ‖ψ t‖ ^ (qs * γ) * (β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) ^ (0 : ℝ) * a t ^ (1 : ℝ) := by
      ext t
      rw [hqsg2, Real.rpow_zero, Real.rpow_one, Real.rpow_ofNat, mul_one]
    have hw_int : Integrable (fun t ↦ ‖ψ t‖ ^ 2 * a t) volume := hw_eq ▸ hbase.1
    have hw_val : ∫ t, ‖ψ t‖ ^ 2 * a t ∂volume = K := by
      rw [hw_eq, hbase.2]
      dsimp only [K, qs, γ]
      rw [add_zero, show qStarHomog d ⊤ ν η * gammaHomog d ⊤ ν η / 2 + 1 = 1 + 1 by
        have : qStarHomog d ⊤ ν η * gammaHomog d ⊤ ν η = 2 := hqsg2
        linarith]
    have hdom : ∀ᵐ t ∂volume, ‖‖ψ t‖ ^ 2 * a t * ‖z t‖ ^ 2‖ ≤
        (‖ψ t‖ ^ 2 * a t) * ‖z‖ ^ 2 := by
      filter_upwards [ae_norm_le_norm_top z] with t ht
      have hnn : 0 ≤ ‖ψ t‖ ^ 2 * a t * ‖z t‖ ^ 2 := by positivity
      rw [Real.norm_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]))
        (mul_nonneg (sq_nonneg _) (ha_nn t))
    have hint : Integrable (fun t ↦ ‖ψ t‖ ^ 2 * a t * ‖z t‖ ^ 2) volume :=
      (hw_int.mul_const (‖z‖ ^ 2)).mono' hprod_meas hdom
    refine ⟨hint, ?_⟩
    calc
      ∫ t, ‖ψ t‖ ^ 2 * a t * ‖z t‖ ^ 2 ∂volume
          ≤ ∫ t, (‖ψ t‖ ^ 2 * a t) * ‖z‖ ^ 2 ∂volume :=
            integral_mono_ae hint (hw_int.mul_const _) (by
              filter_upwards [hdom] with t ht
              rwa [Real.norm_of_nonneg (by positivity)] at ht)
      _ = K * ‖z‖ ^ 2 := by rw [integral_mul_const, hw_val]
      _ = K ^ (1 - 2 * invP ⊤) * ‖z‖ ^ 2 := by simp
  · set r : ℝ := p.toReal
    have hr2 : 2 < r := by
      have h := ENNReal.toReal_strict_mono hptop hp
      simpa [r] using h
    have hr0 : 0 < r := by linarith
    have hp_ofReal : ENNReal.ofReal r = p := ENNReal.ofReal_toReal hptop
    set p' : ℝ := r / 2
    set q' : ℝ := r / (r - 2)
    have hp'_gt : 1 < p' := by dsimp [p']; linarith
    have hq'_gt : 1 < q' := by
      dsimp [q']
      rw [one_lt_div (by linarith)]
      linarith
    have hconj : p'.HolderConjugate q' := by
      rw [Real.HolderConjugate, Real.holderTriple_iff]
      refine ⟨?_, div_pos hr0 two_pos, div_pos hr0 (by linarith)⟩
      dsimp [p', q']
      field_simp [hr0.ne', show r - 2 ≠ 0 by linarith]
      ring
    have h1_2inv : 1 - 2 * invP p = 1 / q' := by
      simp only [invP_def, hptop, ↓reduceIte]
      change 1 - 2 * (1 / r) = 1 / (r / (r - 2))
      field_simp [hr0.ne', show r - 2 ≠ 0 by linarith]
    have hqsg_eq : qs * γ = 2 * q' := by
      have h1 := qStar_mul_gamma_mul_half_sub_invP (d := d) (p := p) (ν := ν) (η := η) hp hγ_pos
      simp only [invP_def, hptop, ↓reduceIte] at h1
      change qs * γ * (1 / 2 - 1 / r) = 1 at h1
      have hne : 1 / 2 - 1 / r ≠ 0 := by
        have := half_sub_invP_pos hp
        simpa [invP_def, hptop, r] using this.ne'
      dsimp only [q']
      calc
        qs * γ = (qs * γ * (1 / 2 - 1 / r)) / (1 / 2 - 1 / r) := by
          rw [mul_div_cancel_right₀ _ hne]
        _ = 1 / (1 / 2 - 1 / r) := by rw [h1]
        _ = 2 * (r / (r - 2)) := by
          field_simp [hr0.ne', show r - 2 ≠ 0 by linarith]
    have hbase := integral_rpow_mul_posPart_rpow_eq hd hp hψ_hom hφ_hom hφ_meas hψ_meas
      hψ_ne hφ_ne hγ_pos hγ_lt_one hI_int hβ le_rfl (div_pos (mul_pos hqs hγ_pos) two_pos)
    have hw_pow_eq : (fun t ↦ (‖ψ t‖ ^ 2 * a t) ^ q') =
        fun t ↦ ‖ψ t‖ ^ (qs * γ) * (β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) ^ (0 : ℝ) * a t ^ (qs * γ / 2) := by
      ext t
      rw [Real.mul_rpow (sq_nonneg _) (ha_nn t), ← Real.rpow_natCast ‖ψ t‖ 2,
        ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, Real.rpow_zero, mul_one, hqsg_eq,
        show 2 * q' / 2 = q' by ring]
    have hw_q'_int : Integrable (fun t ↦ (‖ψ t‖ ^ 2 * a t) ^ q') volume := hw_pow_eq ▸ hbase.1
    have hw_q'_val : ∫ t, (‖ψ t‖ ^ 2 * a t) ^ q' ∂volume = K := by
      rw [hw_pow_eq, hbase.2, add_zero]
    have hw_memLp : MemLp (fun t ↦ ‖ψ t‖ ^ 2 * a t) (ENNReal.ofReal q') volume := by
      have hiff := memLp_norm_rpow_iff (p := ENNReal.ofReal q') (q := ENNReal.ofReal q')
        (μ := volume) (hw_meas.aestronglyMeasurable (μ := volume))
        (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hq'_gt)).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal (by positivity),
        ENNReal.div_self (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hq'_gt)).ne'
          ENNReal.ofReal_ne_top, memLp_one_iff_integrable] at hiff
      refine hiff.mp ?_
      simpa only [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (ha_nn _))] using hw_q'_int
    have hz_memLp_p : MemLp (z : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal r) volume := by
      rw [hp_ofReal]; exact Lp.memLp z
    have hz_r_int : Integrable (fun t ↦ ‖z t‖ ^ r) volume := by
      simpa [ENNReal.toReal_ofReal hr0.le] using hz_memLp_p.integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
    have hz2_pow_eq : (fun t ↦ (‖z t‖ ^ 2) ^ p') = fun t ↦ ‖z t‖ ^ r := by
      ext t
      rw [← Real.rpow_natCast ‖z t‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
      congr 1; dsimp [p']; ring
    have hz2_memLp : MemLp (fun t ↦ ‖z t‖ ^ 2) (ENNReal.ofReal p') volume := by
      have hiff := memLp_norm_rpow_iff (p := ENNReal.ofReal p') (q := ENNReal.ofReal p')
        (μ := volume) ((Lp.aestronglyMeasurable z).norm.pow 2)
        (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp'_gt)).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal (by positivity),
        ENNReal.div_self (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp'_gt)).ne'
          ENNReal.ofReal_ne_top, memLp_one_iff_integrable] at hiff
      refine hiff.mp ?_
      simpa only [Real.norm_of_nonneg (sq_nonneg _), Pi.pow_apply, hz2_pow_eq] using hz_r_int
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj.symm
      (Filter.Eventually.of_forall fun t ↦ mul_nonneg (sq_nonneg _) (ha_nn t))
      (Filter.Eventually.of_forall fun t ↦ sq_nonneg ‖z t‖)
      hw_memLp hz2_memLp
    have hint_prod : Integrable (fun t ↦ ‖ψ t‖ ^ 2 * a t * ‖z t‖ ^ 2) volume := by
      have htriple : ENNReal.HolderTriple (ENNReal.ofReal q') (ENNReal.ofReal p') 1 := ⟨by
        rw [← ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hq'_gt),
          ← ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hp'_gt),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          hconj.symm.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]⟩
      exact hw_memLp.integrable_mul hz2_memLp
    refine ⟨hint_prod, ?_⟩
    have hz_Lp_eval : (∫ t, (‖z t‖ ^ 2) ^ p' ∂volume) ^ (1 / p') = ‖z‖ ^ 2 := by
      set hz_cast : Lp ℂ (ENNReal.ofReal r) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
        hz_memLp_p.toLp (z : EuclideanSpace ℝ (Fin d) → ℂ)
      have hnorm_eq : ‖hz_cast‖ = ‖z‖ := by
        rw [Lp.norm_toLp, Lp.norm_def, hp_ofReal]
      have hz_int_eq : ∫ t, ‖z t‖ ^ r ∂volume = ∫ t, ‖hz_cast t‖ ^ r ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [hz_memLp_p.coeFn_toLp] with t ht
        rw [ht]
      have hznn : 0 ≤ ‖z‖ := by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
      rw [hz2_pow_eq, hz_int_eq, ← norm_rpow_eq_integral_of_pos hr0 hz_cast, hnorm_eq,
        ← Real.rpow_mul hznn, ← Real.rpow_ofNat ‖z‖ 2]
      congr 1; dsimp [p']; field_simp [hr0.ne']
    calc
      ∫ t, ‖ψ t‖ ^ 2 * a t * ‖z t‖ ^ 2 ∂volume
          ≤ (∫ t, (‖ψ t‖ ^ 2 * a t) ^ q' ∂volume) ^ (1 / q') *
              (∫ t, (‖z t‖ ^ 2) ^ p' ∂volume) ^ (1 / p') := hholder
      _ = K ^ (1 - 2 * invP p) * ‖z‖ ^ 2 := by rw [hw_q'_val, h1_2inv, hz_Lp_eval]

private lemma memLp_optimalMethodHomog {d : ℕ} {p : ℝ≥0∞} {ν η β : ℝ}
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hd : 2 ≤ d) (hp : 2 < p)
    (hψ_hom : IsHomogeneousDeg ψ η) (hφ_hom : IsHomogeneousDeg φ ν)
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hψ_ne : ∀ᵐ t, ψ t ≠ 0) (hφ_ne : ∀ᵐ t, φ t ≠ 0)
    (hγ_pos : 0 < gammaHomog d p ν η) (hγ_lt_one : gammaHomog d p ν η < 1)
    (hI_int : IntegrableOn (sphericalWeightIntegrand d p ν η φ ψ)
      (MeasureTheory.sphericalBox d))
    (hβ : 0 < β)
    (y : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemLp (fun t ↦
      ((max 0 (1 - β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2) : ℝ) : ℂ) * ψ t * y t) 2 volume := by
  set a : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ max 0 (1 - β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2)
  have ha_meas : Measurable a := by
    have h1 : Measurable (fun t ↦ ‖ψ t‖) := continuous_norm.measurable.comp hψ_meas
    have h2 : Measurable (fun t ↦ ‖φ t‖) := continuous_norm.measurable.comp hφ_meas
    exact measurable_const.max (measurable_const.sub
      ((measurable_const.mul (h2.pow_const 2)).div (h1.pow_const 2)))
  have hg_meas : AEStronglyMeasurable
      (fun t ↦ ((a t : ℝ) : ℂ) * ψ t * y t) volume :=
    (((Complex.measurable_ofReal.comp ha_meas).mul hψ_meas).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable y)
  rw [memLp_two_iff_integrable_sq_norm hg_meas]
  have hint_dom := (integral_weighted_norm_sq_le hd hp hψ_hom hφ_hom hφ_meas hψ_meas
    hψ_ne hφ_ne hγ_pos hγ_lt_one hI_int hβ y).1
  refine hint_dom.mono' (hg_meas.norm.pow 2) (Filter.Eventually.of_forall fun t ↦ ?_)
  have ha_nn : 0 ≤ a t := le_max_left _ _
  have ha_le1 : a t ≤ 1 := by
    refine max_le zero_le_one ?_
    have : 0 ≤ β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2 := by positivity
    linarith
  have hsq_nn : 0 ≤ ‖((a t : ℝ) : ℂ) * ψ t * y t‖ ^ 2 := sq_nonneg _
  rw [Real.norm_of_nonneg hsq_nn]
  calc
    ‖((a t : ℝ) : ℂ) * ψ t * y t‖ ^ 2
        = a t * (a t * ‖ψ t‖ ^ 2 * ‖y t‖ ^ 2) := by
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_nn]
          ring
    _ ≤ 1 * (a t * ‖ψ t‖ ^ 2 * ‖y t‖ ^ 2) :=
          mul_le_mul_of_nonneg_right ha_le1 (by positivity)
    _ = ‖ψ t‖ ^ 2 * a t * ‖y t‖ ^ 2 := by ring

private lemma beta_add_second_term_eq_error_sq {d : ℕ} {p : ℝ≥0∞} {ν η δ Ival : ℝ}
    (hp : 2 < p) (hγ_pos : 0 < gammaHomog d p ν η) (hγ_lt_one : gammaHomog d p ν η < 1)
    (hδ : 0 < δ) (hI : 0 < Ival) :
    let γ := gammaHomog d p ν η
    let qs := qStarHomog d p ν η
    let β := betaHomog d p ν η δ Ival
    let K := β ^ (-(qs * (1 - γ) / 2)) *
      (ProbabilityTheory.beta (qs * (1 - γ) / 2) (qs * γ / 2 + 1) / (2 * |ν - η|)) * Ival
    let E := 1 / (2 * Real.pi) ^ ((d : ℝ) * γ / 2) * cpConst d p ν η *
      Ival ^ (1 / qs) * δ ^ γ
    β + ((2 * Real.pi) ^ d)⁻¹ * δ ^ 2 * K ^ (1 - 2 * invP p) = E ^ 2 := by
  dsimp only
  set γ := gammaHomog d p ν η
  set qs := qStarHomog d p ν η
  set u := qs * γ * invP p + 1
  set v := qs * (1 - γ) / 2
  set B := ProbabilityTheory.beta u v / (2 * |ν - η|)
  set β := betaHomog d p ν η δ Ival
  set E := 1 / (2 * Real.pi) ^ ((d : ℝ) * γ / 2) * cpConst d p ν η *
    Ival ^ (1 / qs) * δ ^ γ
  have hqs : 0 < qs := qStarHomog_pos hp hγ_pos
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_lt_one
  have hshift := beta_shift_identity (d := d) (p := p) (ν := ν) (η := η) hp hγ_pos hγ_lt_one
  obtain ⟨hu, hv, _, hβ_shift1, _, _⟩ := hshift
  have hB_pos : 0 < B := by
    have hb := ProbabilityTheory.beta_pos hu hv
    have hνε : 0 < |ν - η| := abs_pos.mpr (nu_sub_eta_ne_zero hγ_pos)
    positivity
  have hcp_pos : 0 < cpConst d p ν η := cpConst_pos hp hγ_pos hγ_lt_one
  have hE_pos : 0 < E := by
    have := Real.rpow_pos_of_pos Real.two_pi_pos ((d : ℝ) * γ / 2)
    have := Real.rpow_pos_of_pos hI (1 / qs)
    have := Real.rpow_pos_of_pos hδ γ
    positivity
  have hβ_eq : β = (1 - γ) * E ^ 2 := by
    dsimp only [β, E]
    rw [betaHomog_def]
    have hpi : ((2 * Real.pi) ^ ((d : ℝ) * γ / 2)) ^ 2 = (2 * Real.pi) ^ ((d : ℝ) * γ) := by
      rw [← Real.rpow_natCast ((2 * Real.pi) ^ ((d : ℝ) * γ / 2)) 2,
        ← Real.rpow_mul Real.two_pi_pos.le, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]
    have hI2 : (Ival ^ (1 / qs)) ^ 2 = (Ival ^ (1 / 2 - invP p)) ^ (2 * γ) := by
      rw [← Real.rpow_natCast (Ival ^ (1 / qs)) 2, ← Real.rpow_mul hI.le,
        ← Real.rpow_mul hI.le, Nat.cast_ofNat]
      congr 1
      have h1 := qStar_mul_gamma_mul_half_sub_invP hp hγ_pos
      calc
        1 / qs * 2 = (qs * γ * (1 / 2 - invP p)) * (1 / qs * 2) := by rw [h1, one_mul]
        _ = (1 / 2 - invP p) * (2 * γ) * (qs * (1 / qs)) := by ring
        _ = (1 / 2 - invP p) * (2 * γ) := by rw [mul_one_div_cancel hqs.ne', mul_one]
    have hδ2 : (δ ^ γ) ^ 2 = δ ^ (2 * γ) := by
      rw [← Real.rpow_natCast (δ ^ γ) 2, ← Real.rpow_mul hδ.le, Nat.cast_ofNat, mul_comm]
    calc
      (1 - γ) / (2 * Real.pi) ^ ((d : ℝ) * γ) * (cpConst d p ν η) ^ 2 *
          (δ * Ival ^ (1 / 2 - invP p)) ^ (2 * γ)
          = (1 - γ) * ((2 * Real.pi) ^ ((d : ℝ) * γ))⁻¹ * (cpConst d p ν η) ^ 2 *
              (δ ^ (2 * γ) * (Ival ^ (1 / 2 - invP p)) ^ (2 * γ)) := by
            rw [Real.mul_rpow hδ.le (Real.rpow_nonneg hI.le _), div_eq_mul_inv]
      _ = (1 - γ) * (((2 * Real.pi) ^ ((d : ℝ) * γ / 2)) ^ 2)⁻¹ * (cpConst d p ν η) ^ 2 *
            ((δ ^ γ) ^ 2 * (Ival ^ (1 / qs)) ^ 2) := by rw [hpi, hI2, hδ2]
      _ = (1 - γ) * (1 / (2 * Real.pi) ^ ((d : ℝ) * γ / 2) * cpConst d p ν η *
            Ival ^ (1 / qs) * δ ^ γ) ^ 2 := by ring
  have hβ_pos : 0 < β := by rw [hβ_eq]; positivity
  have h1_2inv : 1 - 2 * invP p = 2 / (qs * γ) := by
    have h1 := qStar_mul_gamma_mul_half_sub_invP hp hγ_pos
    have hne : qs * γ ≠ 0 := mul_ne_zero hqs.ne' hγ_pos.ne'
    calc
      1 - 2 * invP p = 2 * (1 / 2 - invP p) := by ring
      _ = 2 * ((qs * γ * (1 / 2 - invP p)) / (qs * γ)) := by
            rw [mul_div_cancel_left₀ _ hne]
      _ = 2 / (qs * γ) := by rw [h1]; ring
  have hv_exp : -v * (1 - 2 * invP p) = -(1 - γ) / γ := by
    rw [h1_2inv]
    dsimp [v]
    field_simp [hqs.ne', hγ_pos.ne']
  have hsec : ((2 * Real.pi) ^ d)⁻¹ * δ ^ 2 *
      (β ^ (-v) * (ProbabilityTheory.beta v (qs * γ / 2 + 1) / (2 * |ν - η|)) * Ival) ^
        (1 - 2 * invP p) = γ * E ^ 2 := by
    have hK_rew : β ^ (-v) * (ProbabilityTheory.beta v (qs * γ / 2 + 1) / (2 * |ν - η|)) * Ival =
        β ^ (-v) * γ * B * Ival := by
      dsimp only [B, u, v, qs, γ] at hβ_shift1 ⊢
      rw [hβ_shift1]
      ring
    rw [hK_rew,
      Real.mul_rpow (mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ_pos.le _) hγ_pos.le) hB_pos.le)
        hI.le,
      Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hβ_pos.le _) hγ_pos.le) hB_pos.le,
      Real.mul_rpow (Real.rpow_nonneg hβ_pos.le _) hγ_pos.le,
      ← Real.rpow_mul hβ_pos.le, hv_exp, hβ_eq,
      Real.mul_rpow h1γ.le (sq_nonneg E),
      ← Real.rpow_natCast E 2, ← Real.rpow_mul hE_pos.le, Nat.cast_ofNat]
    have hE_pow : E ^ (2 * (-(1 - γ) / γ)) = E ^ 2 * (E ^ (2 / γ))⁻¹ := by
      rw [← Real.rpow_natCast E 2, Nat.cast_ofNat, ← Real.rpow_neg hE_pos.le,
        ← Real.rpow_add hE_pos]
      congr 1; field_simp [hγ_pos.ne']; ring
    have hE_2γ : E ^ (2 / γ) =
        ((2 * Real.pi) ^ d)⁻¹ *
          (γ ^ (-2 * invP p) * (1 - γ) ^ (-(1 - γ) / γ) * B ^ (2 / (qs * γ))) *
          Ival ^ (2 / (qs * γ)) * δ ^ 2 := by
      dsimp only [E, B, u, v, qs, γ]
      rw [Real.mul_rpow (mul_nonneg (mul_nonneg (one_div_nonneg.mpr
            (Real.rpow_nonneg Real.two_pi_pos.le _)) hcp_pos.le)
            (Real.rpow_nonneg hI.le _)) (Real.rpow_nonneg hδ.le _),
        Real.mul_rpow (mul_nonneg (one_div_nonneg.mpr
            (Real.rpow_nonneg Real.two_pi_pos.le _)) hcp_pos.le)
            (Real.rpow_nonneg hI.le _),
        Real.mul_rpow (one_div_nonneg.mpr
            (Real.rpow_nonneg Real.two_pi_pos.le _)) hcp_pos.le,
        one_div, Real.inv_rpow (Real.rpow_nonneg Real.two_pi_pos.le _),
        ← Real.rpow_mul Real.two_pi_pos.le,
        show (d : ℝ) * gammaHomog d p ν η / 2 * (2 / gammaHomog d p ν η) = (d : ℝ) by
          field_simp [hγ_pos.ne']; exact mul_div_cancel_right₀ _ hγ_pos.ne',
        Real.rpow_natCast,
        ← Real.rpow_mul hI.le,
        show 1 / qStarHomog d p ν η * (2 / gammaHomog d p ν η) =
          2 / (qStarHomog d p ν η * gammaHomog d p ν η) by ring,
        ← Real.rpow_mul hδ.le,
        show gammaHomog d p ν η * (2 / gammaHomog d p ν η) = 2 by
          field_simp [hγ_pos.ne']; exact div_self hγ_pos.ne',
        Real.rpow_ofNat, cpConst_def]
      dsimp only
      have hcp_2γ :
          (gammaHomog d p ν η ^ (-gammaHomog d p ν η * invP p) *
            (1 - gammaHomog d p ν η) ^ (-(1 - gammaHomog d p ν η) / 2) *
            (ProbabilityTheory.beta
              (qStarHomog d p ν η * gammaHomog d p ν η * invP p + 1)
              (qStarHomog d p ν η * (1 - gammaHomog d p ν η) / 2) /
              (2 * |ν - η|)) ^ (1 / qStarHomog d p ν η)) ^
              (2 / gammaHomog d p ν η) =
          gammaHomog d p ν η ^ (-2 * invP p) *
            (1 - gammaHomog d p ν η) ^ (-(1 - gammaHomog d p ν η) / gammaHomog d p ν η) *
            (ProbabilityTheory.beta
              (qStarHomog d p ν η * gammaHomog d p ν η * invP p + 1)
              (qStarHomog d p ν η * (1 - gammaHomog d p ν η) / 2) /
              (2 * |ν - η|)) ^ (2 / (qStarHomog d p ν η * gammaHomog d p ν η)) := by
        rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hγ_pos.le _)
              (Real.rpow_nonneg h1γ.le _)) (Real.rpow_nonneg hB_pos.le _),
          Real.mul_rpow (Real.rpow_nonneg hγ_pos.le _) (Real.rpow_nonneg h1γ.le _),
          ← Real.rpow_mul hγ_pos.le, ← Real.rpow_mul h1γ.le, ← Real.rpow_mul hB_pos.le]
        congr 1
        · congr 1
          · congr 1
            field_simp [hγ_pos.ne']
            rw [mul_div_cancel_left₀ _ hγ_pos.ne']
          · congr 1; field_simp [hγ_pos.ne']
        · congr 1; ring
      rw [hcp_2γ]
    have hγ_pow : γ ^ (1 - 2 * invP p) * (γ ^ (-2 * invP p))⁻¹ = γ := by
      rw [← Real.rpow_neg hγ_pos.le, ← Real.rpow_add hγ_pos]
      have : 1 - 2 * invP p + -(-2 * invP p) = 1 := by ring
      rw [this, Real.rpow_one]
    have h1γ_ne : (1 - γ) ^ (-(1 - γ) / γ) ≠ 0 :=
      (Real.rpow_pos_of_pos h1γ _).ne'
    have hB_ne : B ^ (2 / (qs * γ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hB_pos _).ne'
    have hI_ne : Ival ^ (2 / (qs * γ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hI _).ne'
    have hpi_ne : ((2 * Real.pi) ^ d)⁻¹ ≠ 0 :=
      inv_ne_zero (pow_pos Real.two_pi_pos d).ne'
    have hδ_ne : δ ^ 2 ≠ 0 := (sq_pos_of_pos hδ).ne'
    have hγm2_ne : γ ^ (-2 * invP p) ≠ 0 := (Real.rpow_pos_of_pos hγ_pos _).ne'
    rw [hE_pow, hE_2γ, h1_2inv]
    calc
      ((2 * Real.pi) ^ d)⁻¹ * δ ^ 2 *
          ((1 - γ) ^ (-(1 - γ) / γ) *
            (E ^ 2 * (((2 * Real.pi) ^ d)⁻¹ *
              (γ ^ (-2 * invP p) * (1 - γ) ^ (-(1 - γ) / γ) * B ^ (2 / (qs * γ))) *
              Ival ^ (2 / (qs * γ)) * δ ^ 2)⁻¹) *
            γ ^ (2 / (qs * γ)) * B ^ (2 / (qs * γ)) * Ival ^ (2 / (qs * γ)))
          = (γ ^ (2 / (qs * γ)) * (γ ^ (-2 * invP p))⁻¹) * E ^ 2 *
              (((2 * Real.pi) ^ d)⁻¹ * (((2 * Real.pi) ^ d)⁻¹)⁻¹) *
              (δ ^ 2 * (δ ^ 2)⁻¹) *
              ((1 - γ) ^ (-(1 - γ) / γ) * ((1 - γ) ^ (-(1 - γ) / γ))⁻¹) *
              (B ^ (2 / (qs * γ)) * (B ^ (2 / (qs * γ)))⁻¹) *
              (Ival ^ (2 / (qs * γ)) * (Ival ^ (2 / (qs * γ)))⁻¹) := by
            simp only [mul_inv]
            ring
      _ = γ * E ^ 2 := by
            rw [← h1_2inv, hγ_pow, mul_inv_cancel₀ hpi_ne, mul_inv_cancel₀ hδ_ne,
              mul_inv_cancel₀ h1γ_ne]
            rw [h1_2inv, mul_inv_cancel₀ hB_ne, mul_inv_cancel₀ hI_ne]
            ring
      _ = γ * E ^ (2 : ℝ) := by norm_cast
  rw [hsec, hβ_eq]
  ring

/-- Worst-case recovery error upper bound for the optimal method `optimalMethodHomog` under the
hypotheses of Theorem 1. -/
theorem methodError_optimalMethodHomog_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ν η δ : ℝ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hd : 2 ≤ d) (hp : 2 < p)
    (hψ_hom : IsHomogeneousDeg ψ η) (hφ_hom : IsHomogeneousDeg φ ν)
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hψ_ne : ∀ᵐ t, ψ t ≠ 0) (hφ_ne : ∀ᵐ t, φ t ≠ 0)
    (hγ_pos : 0 < gammaHomog d p ν η) (hγ_lt_one : gammaHomog d p ν η < 1)
    (hδ : 0 < δ)
    (hI_int : IntegrableOn (sphericalWeightIntegrand d p ν η φ ψ)
      (MeasureTheory.sphericalBox d)) :
    let I := sphericalWeightIntegral d p ν η φ ψ
    methodError φ ψ p δ (optimalMethodHomog d p φ ψ (betaHomog d p ν η δ I)) ≤
      ENNReal.ofReal (1 / (2 * Real.pi) ^ ((d : ℝ) * gammaHomog d p ν η / 2) *
        cpConst d p ν η * I ^ (1 / qStarHomog d p ν η) * δ ^ gammaHomog d p ν η) := by
  dsimp only
  set γ := gammaHomog d p ν η
  set qs := qStarHomog d p ν η
  set I := sphericalWeightIntegral d p ν η φ ψ
  set β := betaHomog d p ν η δ I
  set E := 1 / (2 * Real.pi) ^ ((d : ℝ) * γ / 2) * cpConst d p ν η * I ^ (1 / qs) * δ ^ γ
  have hI_pos : 0 < I :=
    sphericalWeightIntegral_pos hd hψ_hom hφ_hom hφ_meas hψ_meas hψ_ne hφ_ne hI_int
  have hqs : 0 < qs := qStarHomog_pos hp hγ_pos
  have hcp_pos : 0 < cpConst d p ν η := cpConst_pos hp hγ_pos hγ_lt_one
  have hE_pos : 0 < E := by
    have := Real.rpow_pos_of_pos Real.two_pi_pos ((d : ℝ) * γ / 2)
    have := Real.rpow_pos_of_pos hI_pos (1 / qs)
    have := Real.rpow_pos_of_pos hδ γ
    positivity
  have hβ_pos : 0 < β := by
    dsimp only [β]
    rw [betaHomog_def]
    have := sub_pos.mpr hγ_lt_one
    have := Real.rpow_pos_of_pos Real.two_pi_pos ((d : ℝ) * γ)
    have := Real.rpow_pos_of_pos (mul_pos hδ (Real.rpow_pos_of_pos hI_pos (1 / 2 - invP p)))
      (2 * γ)
    positivity
  refine methodError_le fun x hx fx hfx y hy ↦ ?_
  rw [edist_dist, dist_eq_norm, ENNReal.ofReal_le_ofReal_iff hE_pos.le]
  obtain ⟨fx', φfx, ψfx, hfx', hφfx, hψfx⟩ := hx.1
  rcases (HasFourierRepLp.unique hfx' hfx).symm with rfl
  have hmem_m := memLp_optimalMethodHomog hd hp hψ_hom hφ_hom hφ_meas hψ_meas
    hψ_ne hφ_ne hγ_pos hγ_lt_one hI_int hβ_pos y
  rw [opLambda_eq_of_hasFourierRepLp hfx hφfx hψfx, optimalMethodHomog_eq_of_memLp hmem_m,
    ← map_sub]
  have hnorm_sq : ‖nonUnitaryFourierInvL2 d (ψfx - hmem_m.toLp _)‖ ^ 2 ≤ E ^ 2 := by
    rw [norm_nonUnitaryFourierInvL2_sq]
    set a : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ max 0 (1 - β * ‖φ t‖ ^ 2 / ‖ψ t‖ ^ 2)
    have hdiff_int : Integrable (fun t ↦ ‖(ψfx - hmem_m.toLp _) t‖ ^ 2) volume := by
      simpa using (Lp.memLp (ψfx - hmem_m.toLp _)).integrable_norm_rpow
        (by norm_num) (by norm_num)
    have hφ_int : Integrable (fun t ↦ ‖φfx t‖ ^ 2) volume := by
      simpa using (Lp.memLp φfx).integrable_norm_rpow (by norm_num) (by norm_num)
    have hw_res := integral_weighted_norm_sq_le hd hp hψ_hom hφ_hom hφ_meas hψ_meas
      hψ_ne hφ_ne hγ_pos hγ_lt_one hI_int hβ_pos (fx - y)
    have hae_le : ∀ᵐ t ∂volume, ‖(ψfx - hmem_m.toLp _) t‖ ^ 2 ≤
        β * ‖φfx t‖ ^ 2 + ‖ψ t‖ ^ 2 * a t * ‖(fx - y) t‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub ψfx (hmem_m.toLp _), hφfx, hψfx,
        hmem_m.coeFn_toLp, Lp.coeFn_sub fx y] with t hsub hφt hψt hmt hfxy
      rw [hsub, Pi.sub_apply, hmt, hψt, hφt, hfxy, Pi.sub_apply, norm_mul, mul_pow]
      simpa only [a, mul_assoc] using pointwise_error_bound hβ_pos (φ t) (ψ t) (fx t) (y t)
    have hnorm2_eq : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        ‖f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂volume := by
      intro f
      have hf2 : Integrable (fun t ↦ ‖f t‖ ^ 2) volume := by
        simpa using (Lp.memLp f).integrable_norm_rpow (by norm_num) (by norm_num)
      have he : eLpNorm (fun t ↦ ‖f t‖ ^ 2) 1 volume =
          eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) 2 volume ^ (2 : ℝ) := by
        simpa using
          eLpNorm_norm_rpow (p := 1) (f : EuclideanSpace ℝ (Fin d) → ℂ)
            (Lp.aestronglyMeasurable f) zero_lt_two
      have h1 : (eLpNorm (fun t ↦ ‖f t‖ ^ 2) 1 volume).toReal = ∫ t, ‖f t‖ ^ 2 ∂volume := by
        rw [eLpNorm_one_eq_lintegral_eNorm hf2.aestronglyMeasurable,
          integral_eq_lintegral_of_nonneg_ae
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hf2.aestronglyMeasurable]
        refine congrArg ENNReal.toReal (lintegral_congr fun t ↦ ?_)
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
      rw [Lp.norm_def, ← Real.rpow_ofNat, ENNReal.toReal_rpow, ← he, h1]
    have h1 : ‖ψfx - hmem_m.toLp _‖ ^ 2 = ∫ t, ‖(ψfx - hmem_m.toLp _) t‖ ^ 2 ∂volume :=
      hnorm2_eq _
    have h2 : ‖φfx‖ ^ 2 = ∫ t, ‖φfx t‖ ^ 2 ∂volume :=
      hnorm2_eq _
    have hD_le : ((2 * Real.pi) ^ d)⁻¹ * ‖φfx‖ ^ 2 ≤ 1 := by
      rw [← norm_opD_sq_eq hfx hφfx hψfx]
      exact pow_le_one₀ (norm_nonneg _) hx.2
    have h_int_bound : ‖ψfx - hmem_m.toLp _‖ ^ 2 ≤
        β * ‖φfx‖ ^ 2 + (β ^ (-(qs * (1 - γ) / 2)) *
          (ProbabilityTheory.beta (qs * (1 - γ) / 2) (qs * γ / 2 + 1) / (2 * |ν - η|)) * I) ^
            (1 - 2 * invP p) * δ ^ 2 := by
      rw [h1, h2]
      calc
        ∫ t, ‖(ψfx - hmem_m.toLp _) t‖ ^ 2 ∂volume
            ≤ ∫ t, (β * ‖φfx t‖ ^ 2 + ‖ψ t‖ ^ 2 * a t * ‖(fx - y) t‖ ^ 2) ∂volume :=
              integral_mono_ae hdiff_int ((hφ_int.const_mul β).add hw_res.1) hae_le
        _ = β * ∫ t, ‖φfx t‖ ^ 2 ∂volume +
              ∫ t, ‖ψ t‖ ^ 2 * a t * ‖(fx - y) t‖ ^ 2 ∂volume := by
              rw [integral_add (hφ_int.const_mul β) hw_res.1, integral_const_mul]
        _ ≤ β * ∫ t, ‖φfx t‖ ^ 2 ∂volume +
              (β ^ (-(qs * (1 - γ) / 2)) *
                (ProbabilityTheory.beta (qs * (1 - γ) / 2) (qs * γ / 2 + 1) / (2 * |ν - η|)) * I) ^
                  (1 - 2 * invP p) * δ ^ 2 := by
              gcongr
              exact hw_res.2.trans (mul_le_mul_of_nonneg_left
                (sq_le_sq.mpr (by
                  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hδ.le]))
                (Real.rpow_nonneg (by
                  have hb := ProbabilityTheory.beta_pos
                    (div_pos (mul_pos hqs (sub_pos.mpr hγ_lt_one)) two_pos)
                    (add_pos (div_pos (mul_pos hqs hγ_pos) two_pos) zero_lt_one)
                  positivity) _))
    calc
      ((2 * Real.pi) ^ d)⁻¹ * ‖ψfx - hmem_m.toLp _‖ ^ 2
          ≤ ((2 * Real.pi) ^ d)⁻¹ *
              (β * ‖φfx‖ ^ 2 + (β ^ (-(qs * (1 - γ) / 2)) *
                (ProbabilityTheory.beta (qs * (1 - γ) / 2) (qs * γ / 2 + 1) / (2 * |ν - η|)) * I) ^
                  (1 - 2 * invP p) * δ ^ 2) :=
            mul_le_mul_of_nonneg_left h_int_bound (by positivity)
      _ = β * (((2 * Real.pi) ^ d)⁻¹ * ‖φfx‖ ^ 2) +
            ((2 * Real.pi) ^ d)⁻¹ * δ ^ 2 *
              (β ^ (-(qs * (1 - γ) / 2)) *
                (ProbabilityTheory.beta (qs * (1 - γ) / 2) (qs * γ / 2 + 1) / (2 * |ν - η|)) * I) ^
                  (1 - 2 * invP p) := by ring
      _ ≤ β * 1 + ((2 * Real.pi) ^ d)⁻¹ * δ ^ 2 *
            (β ^ (-(qs * (1 - γ) / 2)) *
              (ProbabilityTheory.beta (qs * (1 - γ) / 2) (qs * γ / 2 + 1) / (2 * |ν - η|)) * I) ^
                (1 - 2 * invP p) := by gcongr
      _ = E ^ 2 := by
            rw [mul_one]
            exact beta_add_second_term_eq_error_sq hp hγ_pos hγ_lt_one hδ hI_pos
  nlinarith [norm_nonneg (nonUnitaryFourierInvL2 d (ψfx - hmem_m.toLp _)), hE_pos]

end UpperBound

end Papers.arxiv_2404_03917
