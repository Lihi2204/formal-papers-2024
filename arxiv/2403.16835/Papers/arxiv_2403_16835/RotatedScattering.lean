module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Clemens Kirisits, Noemi Naujoks, and Otmar
Scherzer, "Diffraction Tomography for a Generalized Incident Field", arXiv:2403.16835 (v1),
https://arxiv.org/abs/2403.16835. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2403_16835/README.md.
-/

public import Papers.arxiv_2403_16835.BeamConvolution
public import Papers.arxiv_2403_16835.Defs

import PaperLib.Analysis.Fourier.HankelTransform
import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.FundSol
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Superposition, Distributional Born PDE, and Rotated Incident Fields

Formalizes the superposition principle, classical/distributional Born PDE verification, and
rotated-illumination geometry from Sections 2.3, 2.5, and 2.6 of Kirisits, Naujoks, and Scherzer,
*Diffraction Tomography for a Generalized Incident Field* (`arXiv:2403.16835v1`):

1. **Local $L^2$-integrability of the 2D outgoing Green kernel & superposition
   (`\eqref{eq:superposition}`)**: proves that $r' \mapsto G(r - r')$ lies in $L^2(B_R(0))$ for
   every $R \in \mathbb{R}$ and $k_0 > 0$, derives joint $L^1(\mathbb{S}^1 \times \mathbb{R}^2)$
   integrability of the superposition integrand, and establishes Fubini superposition
   $\int_{\mathbb{S}^1} a(s)\,u_s(r)\,ds = u(r)$ for every $r \in \mathbb{R}^2$ (together with its
   measurement-line trace corollary).
2. **Born PDE for Schwartz sources (`\eqref{eqn: Born}`)**: proves that for any Schwartz source
   $q \in \mathcal{S}(\mathbb{R}^2, \mathbb{C})$ and $k_0 > 0$, the Born convolution
   $u(r) = \int_{\mathbb{R}^2} G(r - r')\,q(r')\,dr'$ is smooth ($C^\infty$) and solves the
   classical Helmholtz PDE $(\Delta + k_0^2)\,u(r) = -q(r)$ everywhere on $\mathbb{R}^2$.
3. **Rotating the incident field (§2.6)**: defines the planar rotation
   isometry $R_\theta \in O(2)$ (`rotation2D`), the shifted beam profile
   $s \mapsto a(R_\theta^\top s)$ (`rotatedBeamProfile`), the rotated incident field
   $u^{\mathrm{inc}}_\theta(r) = u^{\mathrm{inc}}(R_\theta r)$ (`rotatedIncident`), and the
   corresponding Born scattered field $u_\theta$ (`rotatedBornScattered`), proves the exact
   change-of-variables identity $u^{\mathrm{inc}}_\theta(r) =
   \int_{\mathbb{S}^1} a(R_\theta s) e^{i k_0 \langle r, s\rangle}\,ds$ together with the
   sign-corrected angular relation (`Source discrepancies`), and establishes the
   $L^2(\mathbb{S}^1) \to L^2([-\pi, \pi])$ angular-parametrization bridge.

## Main declarations

* `Papers.arxiv_2403_16835.memLp_two_outgoingGreen_sub_ball`,
  `Papers.arxiv_2403_16835.integrable_superposition_integrand`,
  `Papers.arxiv_2403_16835.integral_planeWaveBornScattered_eq_bornScatteredWave`,
  `Papers.arxiv_2403_16835.integral_measurementTrace_planeWaveBornScattered_eq`.
* `Papers.arxiv_2403_16835.contDiff_convolution_outgoingGreen_schwartz`,
  `Papers.arxiv_2403_16835.born_pde_convolution_outgoingGreen_schwartz`.
* `Papers.arxiv_2403_16835.rotation2D`, `Papers.arxiv_2403_16835.rotatedBeamProfile`,
  `Papers.arxiv_2403_16835.rotatedIncident`,
  `Papers.arxiv_2403_16835.rotatedIncident_eq_generalizedIncident_comp_rotation`,
  `Papers.arxiv_2403_16835.rotatedIncident_neg_eq_generalizedIncident_rotatedBeamProfile`,
  `Papers.arxiv_2403_16835.rotatedBornScattered`,
  `Papers.arxiv_2403_16835.memLp_comp_unitCircleParam`,
  `Papers.arxiv_2403_16835.periodic_comp_unitCircleParam`.

## Source correspondence

* `arXiv:2403.16835v1`, Section 2:
  * `\eqref{eqn: Born}`, `\eqref{eqn: u}` (`forward_model.tex:80-91`):
    `contDiff_convolution_outgoingGreen_schwartz`,
    `born_pde_convolution_outgoingGreen_schwartz`.
  * `\eqref{eq:superposition}` (`forward_model.tex:152-155`):
    `memLp_two_outgoingGreen_sub_ball`, `integrable_superposition_integrand`,
    `integral_planeWaveBornScattered_eq_bornScatteredWave`,
    `integral_measurementTrace_planeWaveBornScattered_eq`.
  * `\label{subsec:data_ac}`, `\eqref{eq:param}` (`forward_model.tex:184-214`):
    `rotation2D`, `rotatedBeamProfile`, `rotatedIncident`,
    `rotatedIncident_eq_generalizedIncident_comp_rotation`,
    `rotatedIncident_neg_eq_generalizedIncident_rotatedBeamProfile`, `rotatedBornScattered`,
    `memLp_comp_unitCircleParam`, `periodic_comp_unitCircleParam`.

## Formalization Notes

* In `arXiv:2403.16835v1`, Section 2.6 (`forward_model.tex:187`), the paper writes
  $u^{\mathrm{inc}}(R_\theta r) = \int_{\mathbb{S}^1} a(R_\theta^\top s) e^{i k_0 r \cdot s}\,ds$.
  Since $\langle R_\theta r, s\rangle = \langle r, R_\theta^\top s\rangle$, the substitution
  $s' = R_\theta^\top s$ ($s = R_\theta s'$) yields $a(R_\theta s')$ rather than
  $a(R_\theta^\top s')$, while $u^{\mathrm{inc}}(R_\theta^\top r) =
  \int_{\mathbb{S}^1} a(R_\theta^\top s) e^{i k_0 r \cdot s}\,ds$ matches
  `rotatedBeamProfile θ a` ($s \mapsto a(R_\theta^\top s)$) and `\eqref{eq:setup}` /
  `\eqref{eq:setup1}` in the paper. Both exact identities are formalized here:
  `rotatedIncident_eq_generalizedIncident_comp_rotation` and
  `rotatedIncident_neg_eq_generalizedIncident_rotatedBeamProfile`, with `rotatedBornScattered`
  defined via `generalizedIncident k₀ (rotatedBeamProfile θ a)`
  (`r ↦ u^{\mathrm{inc}}(R_\theta^\top r)`) so that it matches `\eqref{eq:setup}` and
  `\eqref{eq:setup1}` downstream.
-/

public section
noncomputable section

namespace Papers.arxiv_2403_16835

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Real RealInnerProductSpace SchwartzMap

/-! ### 1. Local $L^2$-Integrability of the 2D Green Kernel and Superposition -/

section Superposition

private lemma measurable_outgoingGreen (k₀ : ℝ) (hk₀ : 0 < k₀) :
    Measurable (outgoingGreen k₀) :=
  measurable_of_continuousOn_compl_singleton (0 : EuclideanSpace ℝ (Fin 2)) fun _ hx ↦
    (contDiffAt_outgoingGreen hk₀ hx).continuousAt.continuousWithinAt

private lemma exists_norm_hankelH1Int_zero_sq_le :
    ∃ C > 0, ∀ t : ℝ, 0 < t →
      ‖Complex.hankelH1Int 0 t‖ ^ 2 ≤ C * (1 + t ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨C_Y, hC_Y, hY⟩ := Real.exists_abs_besselYInt_zero_le_log
  obtain ⟨C_H, hC_H, hH⟩ := Complex.exists_norm_hankelH1Int_le_rpow_neg_half 0
  obtain ⟨M_J, hM_J⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Real.continuous_besselJ_int 0).continuousOn (s := Set.Icc (0 : ℝ) 1))
  let M_J0 : ℝ := max M_J 0
  have hM_J0 : 0 ≤ M_J0 := le_max_right _ _
  have hJ_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, |Real.besselJ 0 t| ≤ M_J0 := fun t ht ↦ by
    have := hM_J t ht
    rw [Real.norm_eq_abs] at this
    exact (by simpa using this : |Real.besselJ 0 t| ≤ M_J).trans (le_max_left _ _)
  let C : ℝ := max (2 * M_J0 ^ 2 + 2 * C_Y ^ 2 * 32) (C_H ^ 2) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max (2 * M_J0 ^ 2 + 2 * C_Y ^ 2 * 32) (C_H ^ 2) :=
      le_max_of_le_right (sq_nonneg _)
    linarith
  refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
  by_cases ht1 : t ≤ 1
  · have h_log_le : |Real.log t| ≤ 4 * t ^ (-(1 / 4 : ℝ)) := by
      have hinv : 0 < t⁻¹ := inv_pos.mpr ht
      have hlog_neg : Real.log t ≤ 0 := Real.log_nonpos ht.le ht1
      rw [abs_of_nonpos hlog_neg, ← Real.log_inv]
      have h1 := Real.log_le_rpow_div (x := t⁻¹) (ε := (1 / 4 : ℝ)) hinv.le (by norm_num)
      rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at h1
      linarith
    have h_one_add_sq : (1 + |Real.log t|) ^ 2 ≤ 32 * (1 + t ^ (-(1 / 2 : ℝ))) := by
      have hstep : (1 + |Real.log t|) ^ 2 ≤ 2 * (1 + |Real.log t| ^ 2) := by
        nlinarith [sq_nonneg (1 - |Real.log t|)]
      have hsq : |Real.log t| ^ 2 ≤ 16 * t ^ (-(1 / 2 : ℝ)) := by
        have h1 : |Real.log t| ^ 2 ≤ (4 * t ^ (-(1 / 4 : ℝ))) ^ 2 := by
          nlinarith [abs_nonneg (Real.log t)]
        have h2 : (t ^ (-(1 / 4 : ℝ))) ^ 2 = t ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
        nlinarith [h1, h2]
      have hrp : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
      linarith
    have hnorm_sq : ‖Complex.hankelH1Int 0 t‖ ^ 2 ≤
        2 * |Real.besselJ 0 t| ^ 2 + 2 * |Real.besselYInt 0 t| ^ 2 := by
      have htri : ‖Complex.hankelH1Int 0 t‖ ≤ |Real.besselJ 0 t| + |Real.besselYInt 0 t| := by
        rw [Complex.hankelH1Int_def]
        have h0 : ((0 : ℤ) : ℝ) = (0 : ℝ) := by norm_num
        rw [h0]
        calc ‖(Real.besselJ 0 t : ℂ) + Complex.I * (Real.besselYInt 0 t : ℂ)‖
            ≤ ‖(Real.besselJ 0 t : ℂ)‖ + ‖Complex.I * (Real.besselYInt 0 t : ℂ)‖ :=
              norm_add_le _ _
          _ = |Real.besselJ 0 t| + |Real.besselYInt 0 t| := by
              simp [Complex.norm_real, Real.norm_eq_abs]
      nlinarith [norm_nonneg (Complex.hankelH1Int 0 t), abs_nonneg (Real.besselJ 0 t),
        abs_nonneg (Real.besselYInt 0 t),
        sq_nonneg (|Real.besselJ 0 t| - |Real.besselYInt 0 t|)]
    have hJ2 : |Real.besselJ 0 t| ^ 2 ≤ M_J0 ^ 2 := by
      have := hJ_le t ⟨ht.le, ht1⟩
      nlinarith [abs_nonneg (Real.besselJ 0 t)]
    have hY2 : |Real.besselYInt 0 t| ^ 2 ≤ C_Y ^ 2 * (1 + |Real.log t|) ^ 2 := by
      have := hY t ht ht1
      nlinarith [abs_nonneg (Real.besselYInt 0 t), abs_nonneg (Real.log t)]
    have hrp : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
    have hC1 : 2 * M_J0 ^ 2 + 2 * C_Y ^ 2 * 32 ≤ C :=
      (le_max_left _ _).trans (by linarith)
    calc ‖Complex.hankelH1Int 0 t‖ ^ 2
        ≤ 2 * M_J0 ^ 2 + 2 * C_Y ^ 2 * (32 * (1 + t ^ (-(1 / 2 : ℝ)))) := by
          nlinarith [hnorm_sq, hJ2, hY2, h_one_add_sq]
      _ ≤ (2 * M_J0 ^ 2 + 2 * C_Y ^ 2 * 32) * (1 + t ^ (-(1 / 2 : ℝ))) := by
          nlinarith [sq_nonneg M_J0, hrp]
      _ ≤ C * (1 + t ^ (-(1 / 2 : ℝ))) := by
          nlinarith [hC1, hrp]
  · push Not at ht1
    have h1 := hH t ht1.le
    have hrp_le : t ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by norm_num)
    have hnorm_le : ‖Complex.hankelH1Int 0 t‖ ≤ C_H :=
      h1.trans (mul_le_of_le_one_right hC_H.le hrp_le)
    have hsq : ‖Complex.hankelH1Int 0 t‖ ^ 2 ≤ C_H ^ 2 := by
      nlinarith [norm_nonneg (Complex.hankelH1Int 0 t)]
    have hC2 : C_H ^ 2 ≤ C := (le_max_right _ _).trans (by linarith)
    have hrp : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
    nlinarith [hsq, hC2, hrp]

private lemma integrableOn_norm_sq_outgoingGreen_ball {k₀ : ℝ} (hk₀ : 0 < k₀) (R : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖outgoingGreen k₀ x‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) volume := by
  by_cases hR : R ≤ 0
  · rw [Metric.ball_eq_empty.mpr hR]; exact integrableOn_empty
  push Not at hR
  rw [← integrable_indicator_iff measurableSet_ball,
    MeasureTheory.integrable_polar_euclideanFinTwo_iff
      (f := (Metric.ball 0 R).indicator fun x ↦ ‖outgoingGreen k₀ x‖ ^ 2)]
  obtain ⟨C, hC_pos, hbd⟩ := exists_norm_hankelH1Int_zero_sq_le
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ p.1 • (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
        (fun x ↦ ‖outgoingGreen k₀ x‖ ^ 2) (MeasureTheory.polarVec2D p.1 p.2))
      (volume.restrict (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi)) :=
    (continuous_fst.measurable.smul
      ((((measurable_outgoingGreen k₀ hk₀).norm.pow_const 2).indicator
        measurableSet_ball).comp MeasureTheory.measurable_polarVec2D)).aestronglyMeasurable
  let g_rad : ℝ → ℝ :=
    (Set.Ioo (0 : ℝ) R).indicator fun r ↦ C * (r + k₀ ^ (-(1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ))
  have hg_int : IntegrableOn g_rad (Set.Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun r : ℝ ↦ r) (Set.Ioo (0 : ℝ) R) volume :=
      (continuousOn_id.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have h2 : IntegrableOn (fun r : ℝ ↦ r ^ (1 / 2 : ℝ)) (Set.Ioo (0 : ℝ) R) volume := by
      have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := R)
        (r := (1 / 2 : ℝ)) (by norm_num)
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mp hi
    have h3 : IntegrableOn (fun r : ℝ ↦ C * (r + k₀ ^ (-(1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ)))
        (Set.Ioo (0 : ℝ) R) volume :=
      (h1.add (h2.const_mul _)).const_mul C
    exact ((integrable_indicator_iff measurableSet_Ioo).mpr h3).integrableOn
  have hdom : IntegrableOn (fun p : ℝ × ℝ ↦ g_rad p.1)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have h1_int : Integrable (fun _ : ℝ ↦ (1 : ℝ))
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    simpa only [mul_one] using hg_int.mul_prod h1_int
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p ⟨hp1, _⟩
  rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hp1]
  by_cases hpR : p.1 < R
  · have hmem : MeasureTheory.polarVec2D p.1 p.2 ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
      simpa [Metric.mem_ball, dist_zero_right,
        MeasureTheory.norm_polarVec2D_of_nonneg hp1.le] using hpR
    rw [Set.indicator_of_mem hmem, abs_of_nonneg (sq_nonneg _)]
    dsimp only [g_rad]
    rw [Set.indicator_of_mem (s := Set.Ioo 0 R) ⟨hp1, hpR⟩]
    have hnorm_G : ‖outgoingGreen k₀ (MeasureTheory.polarVec2D p.1 p.2)‖ ^ 2 ≤
        ‖Complex.hankelH1Int 0 (k₀ * p.1)‖ ^ 2 := by
      rw [outgoingGreen_def, MeasureTheory.norm_polarVec2D_of_nonneg hp1.le, norm_mul,
        norm_div, Complex.norm_I, Complex.norm_ofNat]
      nlinarith [norm_nonneg (Complex.hankelH1Int 0 (k₀ * p.1))]
    have hbdp := hbd (k₀ * p.1) (mul_pos hk₀ hp1)
    rw [Real.mul_rpow hk₀.le hp1.le] at hbdp
    have hmul : p.1 * (1 + k₀ ^ (-(1 / 2 : ℝ)) * p.1 ^ (-(1 / 2 : ℝ))) =
        p.1 + k₀ ^ (-(1 / 2 : ℝ)) * p.1 ^ (1 / 2 : ℝ) := by
      have hpow : p.1 * p.1 ^ (-(1 / 2 : ℝ)) = p.1 ^ (1 / 2 : ℝ) := by
        calc p.1 * p.1 ^ (-(1 / 2 : ℝ))
            = p.1 ^ (1 : ℝ) * p.1 ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = p.1 ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hp1 _ _).symm
          _ = p.1 ^ (1 / 2 : ℝ) := by norm_num
      calc p.1 * (1 + k₀ ^ (-(1 / 2 : ℝ)) * p.1 ^ (-(1 / 2 : ℝ)))
          = p.1 + k₀ ^ (-(1 / 2 : ℝ)) * (p.1 * p.1 ^ (-(1 / 2 : ℝ))) := by ring
        _ = p.1 + k₀ ^ (-(1 / 2 : ℝ)) * p.1 ^ (1 / 2 : ℝ) := by rw [hpow]
    calc p.1 * ‖outgoingGreen k₀ (MeasureTheory.polarVec2D p.1 p.2)‖ ^ 2
        ≤ p.1 * (C * (1 + k₀ ^ (-(1 / 2 : ℝ)) * p.1 ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hnorm_G.trans hbdp) hp1.le
      _ = C * (p.1 + k₀ ^ (-(1 / 2 : ℝ)) * p.1 ^ (1 / 2 : ℝ)) := by rw [← hmul]; ring
  · have hnot : MeasureTheory.polarVec2D p.1 p.2 ∉
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
      simpa [Metric.mem_ball, dist_zero_right,
        MeasureTheory.norm_polarVec2D_of_nonneg hp1.le] using hpR
    rw [Set.indicator_of_notMem hnot, abs_zero, mul_zero]
    exact Set.indicator_nonneg (fun r hr ↦ by
      have hr0 : 0 ≤ r := hr.1.le
      exact mul_nonneg hC_pos.le (add_nonneg hr0
        (mul_nonneg (Real.rpow_nonneg hk₀.le _) (Real.rpow_nonneg hr0 _)))) p.1

/-- For `0 < k₀`, any center `r ∈ ℝ²`, and any radius `R : ℝ`, the shifted outgoing Green kernel
`r' ↦ outgoingGreen k₀ (r - r')` belongs to `L²(B_R(0))`. -/
theorem memLp_two_outgoingGreen_sub_ball {k₀ : ℝ} (hk₀ : 0 < k₀)
    (r : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    MemLp (fun r' : EuclideanSpace ℝ (Fin 2) ↦ outgoingGreen k₀ (r - r')) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) := by
  have hmeas : AEStronglyMeasurable
      (fun r' : EuclideanSpace ℝ (Fin 2) ↦ outgoingGreen k₀ (r - r'))
      (volume.restrict (Metric.ball 0 R)) :=
    ((measurable_outgoingGreen k₀ hk₀).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hint_big : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖outgoingGreen k₀ y‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (‖r‖ + max R 0)) volume :=
    integrableOn_norm_sq_outgoingGreen_ball hk₀ (‖r‖ + max R 0)
  have hmp : MeasurePreserving (fun r' : EuclideanSpace ℝ (Fin 2) ↦ r - r') volume volume :=
    Measure.measurePreserving_sub_left volume r
  have hcomp := hmp.integrable_comp_emb (Homeomorph.subLeft r).measurableEmbedding
    (g := (Metric.ball 0 (‖r‖ + max R 0)).indicator fun y ↦ ‖outgoingGreen k₀ y‖ ^ 2)
  have hint_sub : Integrable
      (fun r' : EuclideanSpace ℝ (Fin 2) ↦
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (‖r‖ + max R 0)).indicator
          (fun y ↦ ‖outgoingGreen k₀ y‖ ^ 2) (r - r')) volume :=
    hcomp.mpr ((integrable_indicator_iff measurableSet_ball).mpr hint_big)
  refine hint_sub.integrableOn.congr_fun (fun r' hr' ↦ ?_) measurableSet_ball
  have hmem : r - r' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (‖r‖ + max R 0) := by
    rw [Metric.mem_ball, dist_zero_right] at hr' ⊢
    calc ‖r - r'‖ ≤ ‖r‖ + ‖r'‖ := norm_sub_le r r'
      _ < ‖r‖ + R := by linarith
      _ ≤ ‖r‖ + max R 0 := by linarith [le_max_left R 0]
  exact Set.indicator_of_mem hmem _

/-- For `0 < k₀`, any `f ∈ L²(ℝ²)` vanishing a.e. outside `B_{r_s}(0)`, any `a ∈ L²(𝕊¹)`, and any
observation point `r ∈ ℝ²` (including points inside the support ball), the superposition integrand
`(s, r') ↦ a s * (outgoingGreen k₀ (r - r') * f r' * planeWaveIncident k₀ s r')` is jointly
integrable on `𝕊¹ × ℝ²`. -/
theorem integrable_superposition_integrand {k₀ r_s : ℝ} (hk₀ : 0 < k₀)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    {a : UnitCircle2D → ℂ} (ha : MemLp a 2 sphereArcMeasure)
    (r : EuclideanSpace ℝ (Fin 2)) :
    Integrable
      (fun p : UnitCircle2D × EuclideanSpace ℝ (Fin 2) ↦
        a p.1 * (outgoingGreen k₀ (r - p.2) * f p.2 * planeWaveIncident k₀ p.1 p.2))
      (sphereArcMeasure.prod volume) := by
  have ha_int : Integrable a sphereArcMeasure := ha.integrable one_le_two
  have hGf_int : Integrable
      (fun r' : EuclideanSpace ℝ (Fin 2) ↦ outgoingGreen k₀ (r - r') * f r') volume := by
    have hprod_ball : IntegrableOn
        (fun r' : EuclideanSpace ℝ (Fin 2) ↦ outgoingGreen k₀ (r - r') * f r')
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s) volume :=
      (memLp_two_outgoingGreen_sub_ball hk₀ r r_s).integrable_mul
        (hf.restrict (Metric.ball 0 r_s))
    refine ((integrable_indicator_iff measurableSet_ball).mpr hprod_ball).congr
      (hsupp.mono fun r' hr' ↦ ?_)
    by_cases hmem : r' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s
    · exact Set.indicator_of_mem hmem _
    · rw [Set.indicator_of_notMem hmem]
      dsimp only
      rw [hr' hmem, mul_zero]
  have hmeas_pw : Continuous
      (fun p : UnitCircle2D × EuclideanSpace ℝ (Fin 2) ↦ planeWaveIncident k₀ p.1 p.2) := by
    have hinner : Continuous
        (fun p : UnitCircle2D × EuclideanSpace ℝ (Fin 2) ↦ ⟪p.2, p.1.1⟫_ℝ) :=
      continuous_snd.inner (continuous_subtype_val.comp continuous_fst)
    have harg : Continuous (fun p : UnitCircle2D × EuclideanSpace ℝ (Fin 2) ↦
        Complex.I * (k₀ : ℂ) * (⟪p.2, p.1.1⟫_ℝ : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp hinner)
    have hfun : (fun p : UnitCircle2D × EuclideanSpace ℝ (Fin 2) ↦
        planeWaveIncident k₀ p.1 p.2) =
        Complex.exp ∘ fun p ↦ Complex.I * (k₀ : ℂ) * (⟪p.2, p.1.1⟫_ℝ : ℂ) :=
      funext fun p ↦ planeWaveIncident_def k₀ p.1 p.2
    rw [hfun]
    exact Complex.continuous_exp.comp harg
  have hmeas_all : AEStronglyMeasurable
      (fun p : UnitCircle2D × EuclideanSpace ℝ (Fin 2) ↦
        a p.1 * (outgoingGreen k₀ (r - p.2) * f p.2 * planeWaveIncident k₀ p.1 p.2))
      (sphereArcMeasure.prod volume) :=
    (ha_int.aestronglyMeasurable.comp_fst).mul
      ((hGf_int.aestronglyMeasurable.comp_snd).mul hmeas_pw.aestronglyMeasurable)
  have hdom : Integrable
      (fun p : UnitCircle2D × EuclideanSpace ℝ (Fin 2) ↦
        ‖a p.1‖ * ‖outgoingGreen k₀ (r - p.2) * f p.2‖)
      (sphereArcMeasure.prod volume) :=
    ha_int.norm.mul_prod hGf_int.norm
  refine hdom.mono' hmeas_all (.of_forall fun p ↦ ?_)
  simp only [norm_mul, norm_planeWaveIncident, mul_one, le_rfl]

/-- **Superposition principle for Born scattered waves**: for `0 < k₀`, `f ∈ L²(ℝ²)` supported a.e.
inside `B_{r_s}(0)`, `a ∈ L²(𝕊¹)`, and every `r ∈ ℝ²`, integrating the plane-wave Born scattered
fields against `a` reproduces the Born scattered field of the generalized incident wave:
`∫_{𝕊¹} a(s) u_s(r) ds = u(r)`. -/
theorem integral_planeWaveBornScattered_eq_bornScatteredWave {k₀ r_s : ℝ} (hk₀ : 0 < k₀)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    {a : UnitCircle2D → ℂ} (ha : MemLp a 2 sphereArcMeasure)
    (r : EuclideanSpace ℝ (Fin 2)) :
    ∫ s : UnitCircle2D, a s * planeWaveBornScattered k₀ f s r ∂sphereArcMeasure =
      bornScatteredWave k₀ f (generalizedIncident k₀ a) r := by
  have hjoint := integrable_superposition_integrand hk₀ hf hsupp ha r
  have hlhs : ∫ s : UnitCircle2D, a s * planeWaveBornScattered k₀ f s r ∂sphereArcMeasure =
      ∫ s : UnitCircle2D, ∫ r' : EuclideanSpace ℝ (Fin 2),
        a s * (outgoingGreen k₀ (r - r') * f r' * planeWaveIncident k₀ s r')
          ∂volume ∂sphereArcMeasure := by
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only
    rw [planeWaveBornScattered_apply, bornScatteredWave_def, integral_const_mul]
  rw [hlhs, integral_integral_swap hjoint, bornScatteredWave_def]
  refine integral_congr_ae (.of_forall fun r' ↦ ?_)
  dsimp only
  rw [generalizedIncident_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  ring

/-- **Measurement-line superposition corollary**: on any line `{r₂ = r_M}`,
`∫_{𝕊¹} a(s) u_s(x, r_M) ds = u(x, r_M)`. -/
theorem integral_measurementTrace_planeWaveBornScattered_eq {k₀ r_s : ℝ} (hk₀ : 0 < k₀)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    {a : UnitCircle2D → ℂ} (ha : MemLp a 2 sphereArcMeasure) (r_M x : ℝ) :
    ∫ s : UnitCircle2D,
        a s * measurementTrace (planeWaveBornScattered k₀ f s) r_M x ∂sphereArcMeasure =
      measurementTrace (bornScatteredWave k₀ f (generalizedIncident k₀ a)) r_M x := by
  simpa only [measurementTrace_apply] using
    integral_planeWaveBornScattered_eq_bornScatteredWave hk₀ hf hsupp ha (planarPt x r_M)

end Superposition

/-! ### 2. Classical Born PDE for Schwartz Sources -/

section BornPDE

private lemma norm_iteratedFDeriv_schwartz_sub_le (q : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (i : ℕ) {R : ℝ} (hR : 0 ≤ R) {x y : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ R) :
    ‖iteratedFDeriv ℝ i (q : EuclideanSpace ℝ (Fin 2) → ℂ) (x - y)‖ ≤
      ((SchwartzMap.seminorm ℂ 0 i q + SchwartzMap.seminorm ℂ 3 i q) * (1 + R) ^ 3 * 8) *
        ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)) := by
  have hy_le : 1 + ‖y‖ ≤ (1 + R) * (1 + ‖x - y‖) := by
    have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      have := norm_sub_le x (x - y); simpa using this
    nlinarith [norm_nonneg (x - y)]
  have hpow3 : (1 + ‖y‖) ^ 3 ≤ (1 + R) ^ 3 * (1 + ‖x - y‖) ^ 3 := by
    have h1 : 0 ≤ 1 + ‖y‖ := by positivity
    calc (1 + ‖y‖) ^ 3 ≤ ((1 + R) * (1 + ‖x - y‖)) ^ 3 := pow_le_pow_left₀ h1 hy_le 3
      _ = (1 + R) ^ 3 * (1 + ‖x - y‖) ^ 3 := mul_pow _ _ 3
  have h1z3 : (1 + ‖x - y‖) ^ 3 ≤ 4 * (1 + ‖x - y‖ ^ 3) := by
    have hz : 0 ≤ ‖x - y‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖x - y‖ - 1)]
  have h0 := SchwartzMap.norm_iteratedFDeriv_le_seminorm (𝕜 := ℂ) q i (x - y)
  have h3 := SchwartzMap.le_seminorm ℂ 3 i q (x - y)
  have hprod : (1 + ‖y‖) ^ 3 * ‖iteratedFDeriv ℝ i (q : EuclideanSpace ℝ (Fin 2) → ℂ) (x - y)‖ ≤
      4 * (1 + R) ^ 3 * (SchwartzMap.seminorm ℂ 0 i q + SchwartzMap.seminorm ℂ 3 i q) := by
    have hnn : 0 ≤ ‖iteratedFDeriv ℝ i (q : EuclideanSpace ℝ (Fin 2) → ℂ) (x - y)‖ := norm_nonneg _
    calc (1 + ‖y‖) ^ 3 * ‖iteratedFDeriv ℝ i (q : EuclideanSpace ℝ (Fin 2) → ℂ) (x - y)‖
        ≤ (1 + R) ^ 3 * (1 + ‖x - y‖) ^ 3 *
            ‖iteratedFDeriv ℝ i (q : EuclideanSpace ℝ (Fin 2) → ℂ) (x - y)‖ := by gcongr
      _ ≤ (1 + R) ^ 3 * (4 * (1 + ‖x - y‖ ^ 3)) *
            ‖iteratedFDeriv ℝ i (q : EuclideanSpace ℝ (Fin 2) → ℂ) (x - y)‖ := by gcongr
      _ = 4 * (1 + R) ^ 3 *
            (‖iteratedFDeriv ℝ i (q : EuclideanSpace ℝ (Fin 2) → ℂ) (x - y)‖ +
              ‖x - y‖ ^ 3 * ‖iteratedFDeriv ℝ i (q : EuclideanSpace ℝ (Fin 2) → ℂ) (x - y)‖) := by
          ring
      _ ≤ 4 * (1 + R) ^ 3 * (SchwartzMap.seminorm ℂ 0 i q + SchwartzMap.seminorm ℂ 3 i q) := by
          gcongr
  have hsqrt : ((1 : ℝ) + ‖y‖ ^ 2) ^ (3 / 2 : ℝ) ≤ (1 + ‖y‖) ^ 3 := by
    have hsq : 1 + ‖y‖ ^ 2 ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y]
    have h1 := Real.rpow_le_rpow (by positivity) hsq (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    have h2 : ((1 + ‖y‖) ^ 2) ^ (3 / 2 : ℝ) = (1 + ‖y‖) ^ 3 := by
      rw [← Real.rpow_natCast (1 + ‖y‖) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hpos_jb : 0 < ((1 : ℝ) + ‖y‖ ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  rw [Real.rpow_neg (by positivity), le_mul_inv_iff₀ hpos_jb]
  calc ‖iteratedFDeriv ℝ i (q : EuclideanSpace ℝ (Fin 2) → ℂ) (x - y)‖ *
        ((1 : ℝ) + ‖y‖ ^ 2) ^ (3 / 2 : ℝ)
      ≤ ‖iteratedFDeriv ℝ i (q : EuclideanSpace ℝ (Fin 2) → ℂ) (x - y)‖ * (1 + ‖y‖) ^ 3 := by
        gcongr
    _ = (1 + ‖y‖) ^ 3 * ‖iteratedFDeriv ℝ i (q : EuclideanSpace ℝ (Fin 2) → ℂ) (x - y)‖ :=
        mul_comm _ _
    _ ≤ 4 * (1 + R) ^ 3 * (SchwartzMap.seminorm ℂ 0 i q + SchwartzMap.seminorm ℂ 3 i q) := hprod
    _ ≤ (SchwartzMap.seminorm ℂ 0 i q + SchwartzMap.seminorm ℂ 3 i q) * (1 + R) ^ 3 * 8 := by
        have h0' := apply_nonneg (SchwartzMap.seminorm ℂ 0 i) q
        have h3' := apply_nonneg (SchwartzMap.seminorm ℂ 3 i) q
        nlinarith [pow_nonneg (show 0 ≤ 1 + R by linarith) 3]

private lemma integrable_norm_outgoingGreen_mul_jb {k₀ : ℝ} (hk₀ : 0 < k₀) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ‖outgoingGreen k₀ y‖ * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ))) volume := by
  have hjb_ne : ∀ y : EuclideanSpace ℝ (Fin 2), (1 : ℝ) + ‖y‖ ^ 2 ≠ 0 :=
    fun y ↦ ne_of_gt (by positivity)
  have hjb_meas : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ))) :=
    ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      (fun y ↦ Or.inl (hjb_ne y))).measurable
  have hclosed : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ‖outgoingGreen k₀ y‖ * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) k₀⁻¹) volume := by
    have hG_ball : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ outgoingGreen k₀ y)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) k₀⁻¹) volume := by
      have h1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (Complex.I / 4) * Complex.hankelH1Int 0 ‖x‖) (Metric.closedBall 0 1) volume :=
        Integrable.const_mul (Complex.integrableOn_hankelH1Int_zero_closedBall 1) (Complex.I / 4)
      have h2 := (integrable_indicator_iff measurableSet_closedBall).mpr h1
      have h3 := h2.comp_smul (R := k₀) hk₀.ne'
      refine (integrable_indicator_iff measurableSet_closedBall).mp
        (h3.congr (.of_forall fun y ↦ ?_))
      dsimp only
      have hiff : k₀ • y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
          y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) k₀⁻¹ := by
        simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hk₀.le]
        exact ⟨fun h ↦ ((le_inv_mul_iff₀ hk₀).mpr (by simpa using h)).trans_eq (mul_one _),
          fun h ↦ by calc k₀ * ‖y‖ ≤ k₀ * k₀⁻¹ := mul_le_mul_of_nonneg_left h hk₀.le
            _ = 1 := mul_inv_cancel₀ hk₀.ne'⟩
      by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) k₀⁻¹
      · rw [Set.indicator_of_mem (hiff.mpr hy), Set.indicator_of_mem hy, outgoingGreen_def,
          norm_smul, Real.norm_of_nonneg hk₀.le]
      · rw [Set.indicator_of_notMem (mt hiff.mp hy), Set.indicator_of_notMem hy]
    refine hG_ball.norm.mono'
      (((measurable_outgoingGreen k₀ hk₀).norm.mul hjb_meas).aestronglyMeasurable) ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _))]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖y‖]) (by norm_num))
  have hcompl : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ‖outgoingGreen k₀ y‖ * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) k₀⁻¹)ᶜ volume := by
    obtain ⟨C, hC, hbd⟩ := Complex.exists_norm_hankelH1Int_le_rpow_neg_half 0
    have hint_jb : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
        C * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ))) volume := by
      have h := integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin 2))
        (μ := volume) (r := 3) (by simp [finrank_euclideanSpace]; norm_num)
      simpa [show -(3 : ℝ) / 2 = -(3 / 2 : ℝ) by norm_num] using h.const_mul C
    refine hint_jb.integrableOn.mono'
      (((measurable_outgoingGreen k₀ hk₀).norm.mul hjb_meas).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with y hy
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
    have hky : 1 ≤ k₀ * ‖y‖ := by
      have := mul_lt_mul_of_pos_left hy hk₀
      rw [mul_inv_cancel₀ hk₀.ne'] at this; exact this.le
    have hG : ‖outgoingGreen k₀ y‖ ≤ C := by
      rw [outgoingGreen_def, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
      have h1 := (hbd (k₀ * ‖y‖) hky).trans (mul_le_of_le_one_right hC.le
        (Real.rpow_le_one_of_one_le_of_nonpos hky (by norm_num)))
      linarith [norm_nonneg (Complex.hankelH1Int 0 (k₀ * ‖y‖))]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (by positivity) _))]
    exact mul_le_mul_of_nonneg_right hG (Real.rpow_nonneg (by positivity) _)
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.closedBall 0 k₀⁻¹)]
  exact hclosed.union hcompl

private lemma hasFTaylorSeries_convolution_outgoingGreen_schwartz {k₀ : ℝ} (hk₀ : 0 < k₀)
    (q : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (R : ℝ) (hR : 0 < R) :
    HasFTaylorSeriesUpToOn ((⊤ : ℕ∞) : ℕ∞ω)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ∫ y : EuclideanSpace ℝ (Fin 2), outgoingGreen k₀ y * q (x - y))
      (fun x i ↦
        ∫ y : EuclideanSpace ℝ (Fin 2),
          outgoingGreen k₀ y • iteratedFDeriv ℝ i (q : EuclideanSpace ℝ (Fin 2) → ℂ) (x - y))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) := by
  let p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin 2)) ℂ :=
    fun x y i ↦ outgoingGreen k₀ y •
      iteratedFDeriv ℝ i (q : EuclideanSpace ℝ (Fin 2) → ℂ) (x - y)
  let bound : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun i y ↦
    ((SchwartzMap.seminorm ℂ 0 i q + SchwartzMap.seminorm ℂ 3 i q) * (1 + R) ^ 3 * 8) *
      (‖outgoingGreen k₀ y‖ * ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)))
  refine hasFTaylorSeriesUpToOn_integral_of_le_bound (n := ((⊤ : ℕ∞) : ℕ∞ω)) (bound := bound)
    (p := p) Metric.isOpen_ball ?_ ?_ ?_ ?_
  · intro x _ i _
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
        iteratedFDeriv ℝ i (q : EuclideanSpace ℝ (Fin 2) → ℂ) (x - y)) :=
      ((q.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)).comp
        (continuous_const.sub continuous_id)
    exact ((measurable_outgoingGreen k₀ hk₀).aestronglyMeasurable).smul hcont.aestronglyMeasurable
  · refine .of_forall fun y x hx i _ ↦ ?_
    have hx_le : ‖x‖ ≤ R := by
      rw [Metric.mem_ball, dist_zero_right] at hx; exact hx.le
    dsimp only [p, bound]
    rw [norm_smul]
    have h1 := norm_iteratedFDeriv_schwartz_sub_le q i hR.le hx_le (y := y)
    have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (outgoingGreen k₀ y))
    linarith
  · intro i _
    exact (integrable_norm_outgoingGreen_mul_jb hk₀).const_mul _
  · refine .of_forall fun y ↦ ?_
    have hq_ts : HasFTaylorSeriesUpToOn ((⊤ : ℕ∞) : ℕ∞ω) (q : EuclideanSpace ℝ (Fin 2) → ℂ)
        (ftaylorSeriesWithin ℝ (q : EuclideanSpace ℝ (Fin 2) → ℂ) Set.univ) Set.univ :=
      (q.smooth ⊤).contDiffOn.ftaylorSeriesWithin uniqueDiffOn_univ
    let g : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun x ↦ x - y
        linear := LinearMap.id
        map_vadd' := fun x v ↦ by
          change (v +ᵥ x) - y = v +ᵥ (x - y)
          simp only [vadd_eq_add]
          abel
        cont := continuous_id.sub continuous_const }
    have hcomp := (hq_ts.comp_continuousAffineMap g).mono (Set.subset_univ (Metric.ball 0 R))
    let L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ) (outgoingGreen k₀ y)
    have hclm := hcomp.continuousLinearMap_comp L
    refine hclm.congr_series (fun x _ i _ ↦ ?_)
    ext m
    simp [p, g, L, ftaylorSeriesWithin, iteratedFDerivWithin_univ,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]

/-- For `0 < k₀` and any Schwartz source `q : 𝓢(ℝ², ℂ)`, the Born convolution
`r ↦ ∫ r', outgoingGreen k₀ (r - r') * q r'` is `C^∞` on `ℝ²`. -/
theorem contDiff_convolution_outgoingGreen_schwartz {k₀ : ℝ} (hk₀ : 0 < k₀)
    (q : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ContDiff ℝ ∞ (fun r : EuclideanSpace ℝ (Fin 2) ↦
      ∫ r' : EuclideanSpace ℝ (Fin 2), outgoingGreen k₀ (r - r') * q r') := by
  have heq : (fun r : EuclideanSpace ℝ (Fin 2) ↦
      ∫ r' : EuclideanSpace ℝ (Fin 2), outgoingGreen k₀ (r - r') * q r') =
      fun r : EuclideanSpace ℝ (Fin 2) ↦
        ∫ y : EuclideanSpace ℝ (Fin 2), outgoingGreen k₀ y * q (r - y) := by
    funext r
    simpa [sub_sub_cancel] using
      (Measure.measurePreserving_sub_left volume r).integral_comp
        (Homeomorph.subLeft r).measurableEmbedding
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ outgoingGreen k₀ y * q (r - y))
  rw [heq, contDiff_iff_contDiffAt]
  intro r
  have hts := hasFTaylorSeries_convolution_outgoingGreen_schwartz hk₀ q (‖r‖ + 1) (by positivity)
  have hcd : ContDiffOn ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ∫ y : EuclideanSpace ℝ (Fin 2), outgoingGreen k₀ y * q (x - y))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (‖r‖ + 1)) :=
    hts.contDiffOn
  exact hcd.contDiffAt (Metric.isOpen_ball.mem_nhds (by simp))

/-- **Classical Born PDE for Schwartz sources**: for `0 < k₀` and any Schwartz source
`q : 𝓢(ℝ², ℂ)`, the outgoing convolution `u(r) = ∫_{ℝ²} G(r - r') q(r') dr'` solves
`Δ u r + k₀² u r = -q r` everywhere on `ℝ²`. -/
theorem born_pde_convolution_outgoingGreen_schwartz {k₀ : ℝ} (hk₀ : 0 < k₀)
    (q : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (r : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ∫ r' : EuclideanSpace ℝ (Fin 2), outgoingGreen k₀ (x - r') * q r') r +
      (k₀ : ℂ) ^ 2 *
        (∫ r' : EuclideanSpace ℝ (Fin 2), outgoingGreen k₀ (r - r') * q r') = -q r := by
  let u : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
    ∫ y : EuclideanSpace ℝ (Fin 2), outgoingGreen k₀ y * q (x - y)
  have hu_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∫ r' : EuclideanSpace ℝ (Fin 2), outgoingGreen k₀ (x - r') * q r') = u := by
    funext x
    simpa [u, sub_sub_cancel] using
      (Measure.measurePreserving_sub_left volume x).integral_comp
        (Homeomorph.subLeft x).measurableEmbedding
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ outgoingGreen k₀ y * q (x - y))
  have hu_r : (∫ r' : EuclideanSpace ℝ (Fin 2), outgoingGreen k₀ (r - r') * q r') = u r :=
    congrFun hu_eq r
  rw [hu_eq, hu_r]
  have hts := hasFTaylorSeries_convolution_outgoingGreen_schwartz hk₀ q (‖r‖ + 1) (by positivity)
  have hiter : iteratedFDeriv ℝ 2 u r =
      ∫ y : EuclideanSpace ℝ (Fin 2),
        outgoingGreen k₀ y • iteratedFDeriv ℝ 2 (q : EuclideanSpace ℝ (Fin 2) → ℂ) (r - y) := by
    have hmem : r ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (‖r‖ + 1) := by simp
    have h1 := hts.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := 2) (by simp)
      Metric.isOpen_ball.uniqueDiffOn hmem
    rw [iteratedFDerivWithin_of_isOpen 2 Metric.isOpen_ball hmem] at h1
    exact h1.symm
  have hlap_u : Δ u r = ∫ y : EuclideanSpace ℝ (Fin 2),
      outgoingGreen k₀ y * Δ (q : EuclideanSpace ℝ (Fin 2) → ℂ) (r - y) := by
    let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2))
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
    dsimp only
    rw [hiter]
    have h_int_eval : ∀ i, Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
        outgoingGreen k₀ y *
          iteratedFDeriv ℝ 2 (q : EuclideanSpace ℝ (Fin 2) → ℂ) (r - y) ![b i, b i]) volume := by
      intro i
      refine ((integrable_norm_outgoingGreen_mul_jb hk₀).const_mul
        ((SchwartzMap.seminorm ℂ 0 2 q + SchwartzMap.seminorm ℂ 3 2 q) *
          (1 + (‖r‖ + 1)) ^ 3 * 8)).mono' ?_ (.of_forall fun y ↦ ?_)
      · have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
            iteratedFDeriv ℝ 2 (q : EuclideanSpace ℝ (Fin 2) → ℂ) (r - y) ![b i, b i]) :=
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℂ
            ![b i, b i]).continuous.comp
            (((q.smooth ⊤).continuous_iteratedFDeriv (by simp)).comp
              (continuous_const.sub continuous_id)))
        exact (measurable_outgoingGreen k₀ hk₀).aestronglyMeasurable.mul hcont.aestronglyMeasurable
      · rw [norm_mul]
        have hev : ‖iteratedFDeriv ℝ 2 (q : EuclideanSpace ℝ (Fin 2) → ℂ) (r - y) ![b i, b i]‖ ≤
            ‖iteratedFDeriv ℝ 2 (q : EuclideanSpace ℝ (Fin 2) → ℂ) (r - y)‖ := by
          have h := ContinuousMultilinearMap.le_opNorm
            (iteratedFDeriv ℝ 2 (q : EuclideanSpace ℝ (Fin 2) → ℂ) (r - y)) ![b i, b i]
          simpa [Fin.prod_univ_two, b.orthonormal.1 i] using h
        have hbd := norm_iteratedFDeriv_schwartz_sub_le q 2 (by positivity)
          (show ‖r‖ ≤ ‖r‖ + 1 by linarith) (y := y)
        calc ‖outgoingGreen k₀ y‖ *
              ‖iteratedFDeriv ℝ 2 (q : EuclideanSpace ℝ (Fin 2) → ℂ) (r - y) ![b i, b i]‖
            ≤ ‖outgoingGreen k₀ y‖ *
                ‖iteratedFDeriv ℝ 2 (q : EuclideanSpace ℝ (Fin 2) → ℂ) (r - y)‖ :=
              mul_le_mul_of_nonneg_left hev (norm_nonneg _)
          _ ≤ _ := by
              have := mul_le_mul_of_nonneg_left hbd (norm_nonneg (outgoingGreen k₀ y))
              linarith
    have h_int_ml : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
        outgoingGreen k₀ y •
          iteratedFDeriv ℝ 2 (q : EuclideanSpace ℝ (Fin 2) → ℂ) (r - y)) volume := by
      refine ((integrable_norm_outgoingGreen_mul_jb hk₀).const_mul
        ((SchwartzMap.seminorm ℂ 0 2 q + SchwartzMap.seminorm ℂ 3 2 q) *
          (1 + (‖r‖ + 1)) ^ 3 * 8)).mono' ?_ (.of_forall fun y ↦ ?_)
      · have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
            iteratedFDeriv ℝ 2 (q : EuclideanSpace ℝ (Fin 2) → ℂ) (r - y)) :=
          ((q.smooth ⊤).continuous_iteratedFDeriv (by simp)).comp
            (continuous_const.sub continuous_id)
        exact (measurable_outgoingGreen k₀ hk₀).aestronglyMeasurable.smul hcont.aestronglyMeasurable
      · rw [norm_smul]
        have hbd := norm_iteratedFDeriv_schwartz_sub_le q 2 (by positivity)
          (show ‖r‖ ≤ ‖r‖ + 1 by linarith) (y := y)
        have := mul_le_mul_of_nonneg_left hbd (norm_nonneg (outgoingGreen k₀ y))
        linarith
    have hstep : ∀ i,
        (∫ y : EuclideanSpace ℝ (Fin 2),
          outgoingGreen k₀ y • iteratedFDeriv ℝ 2 (q : EuclideanSpace ℝ (Fin 2) → ℂ) (r - y))
            ![b i, b i] =
        ∫ y : EuclideanSpace ℝ (Fin 2),
          outgoingGreen k₀ y *
            iteratedFDeriv ℝ 2 (q : EuclideanSpace ℝ (Fin 2) → ℂ) (r - y) ![b i, b i] := by
      intro i
      rw [ContinuousMultilinearMap.integral_apply h_int_ml]
      rfl
    simp_rw [hstep]
    have hsum_int : ∀ (s : Finset (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))),
        Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ∑ i ∈ s,
            outgoingGreen k₀ y *
              iteratedFDeriv ℝ 2 (q : EuclideanSpace ℝ (Fin 2) → ℂ) (r - y) ![b i, b i]) volume ∧
        ∑ i ∈ s, ∫ y : EuclideanSpace ℝ (Fin 2),
          outgoingGreen k₀ y *
            iteratedFDeriv ℝ 2 (q : EuclideanSpace ℝ (Fin 2) → ℂ) (r - y) ![b i, b i] =
        ∫ y : EuclideanSpace ℝ (Fin 2), ∑ i ∈ s,
          outgoingGreen k₀ y *
            iteratedFDeriv ℝ 2 (q : EuclideanSpace ℝ (Fin 2) → ℂ) (r - y) ![b i, b i] := by
      classical
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        refine ⟨?_, ?_⟩
        · exact ((h_int_eval a).add ih.1).congr (.of_forall fun y ↦ by
            simp only [Pi.add_apply, Finset.sum_insert ha])
        · rw [Finset.sum_insert ha, ih.2, ← integral_add (h_int_eval a) ih.1]
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          dsimp only
          rw [Finset.sum_insert ha]
    rw [(hsum_int Finset.univ).2]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (q : EuclideanSpace ℝ (Fin 2) → ℂ) b]
    dsimp only
    rw [Finset.mul_sum]
  let e_neg : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin 2))
      (Units.mk0 (-k₀⁻¹) (neg_ne_zero.mpr (inv_ne_zero hk₀.ne')))
  let φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e_neg (SchwartzMap.compSubConstCLM ℂ (-r) q)
  have hφ_apply : ∀ z : EuclideanSpace ℝ (Fin 2), φ z = q (r - k₀⁻¹ • z) := fun z ↦ by
    change q ((-k₀⁻¹) • z - (-r)) = q (r - k₀⁻¹ • z)
    congr 1; simp [neg_smul, sub_eq_add_neg, add_comm]
  have hφ_zero : φ 0 = q r := by simpa using hφ_apply 0
  have hlap_φ : ∀ z : EuclideanSpace ℝ (Fin 2),
      Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) z =
        ((k₀ ^ 2 : ℝ)⁻¹ : ℂ) * Δ (q : EuclideanSpace ℝ (Fin 2) → ℂ) (r - k₀⁻¹ • z) := fun z ↦ by
    have hfun : (φ : EuclideanSpace ℝ (Fin 2) → ℂ) =
        fun w : EuclideanSpace ℝ (Fin 2) ↦ (fun t ↦ q (t + r)) ((-k₀⁻¹) • w) := by
      funext w
      rw [hφ_apply w]; congr 1; simp [neg_smul, sub_eq_add_neg, add_comm]
    rw [hfun, TauCeti.laplacian_comp_smul_right (-k₀⁻¹) (fun t ↦ q (t + r)),
      TauCeti.laplacian_comp_add_right (q : EuclideanSpace ℝ (Fin 2) → ℂ) r]
    dsimp only
    rw [show (-k₀⁻¹) ^ 2 = (k₀ ^ 2)⁻¹ by ring, Complex.real_smul, Complex.ofReal_inv]
    congr 2
    rw [neg_smul, add_comm, sub_eq_add_neg]
  have hpde_dist := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ) ↦ T φ)
    TemperedDistribution.neg_laplacian_sub_helmholtzFundSol2DTempered
  simp only [sub_apply, neg_apply, TemperedDistribution.laplacian_apply_apply,
    TemperedDistribution.helmholtzFundSol2DTempered_apply,
    TemperedDistribution.delta_apply, hφ_zero] at hpde_dist
  let Δφ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := Δ φ
  have hchg1 : ∫ z : EuclideanSpace ℝ (Fin 2),
      Δφ z * TemperedDistribution.helmholtzFundSol2D z =
      ∫ y : EuclideanSpace ℝ (Fin 2),
        outgoingGreen k₀ y * Δ (q : EuclideanSpace ℝ (Fin 2) → ℂ) (r - y) := by
    have h1 := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        Δφ z * TemperedDistribution.helmholtzFundSol2D z) k₀
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
      simp [finrank_euclideanSpace]
    rw [hdim, abs_of_pos (inv_pos.mpr (pow_pos hk₀ 2))] at h1
    have h2 : ∫ z : EuclideanSpace ℝ (Fin 2),
        Δφ z * TemperedDistribution.helmholtzFundSol2D z =
        (k₀ ^ 2 : ℝ) • ∫ y : EuclideanSpace ℝ (Fin 2),
          Δφ (k₀ • y) * TemperedDistribution.helmholtzFundSol2D (k₀ • y) := by
      rw [h1, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hk₀.ne'), one_smul]
    rw [h2, ← integral_smul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [Δφ]
    rw [SchwartzMap.laplacian_apply, hlap_φ (k₀ • y), smul_smul, inv_mul_cancel₀ hk₀.ne', one_smul,
      TemperedDistribution.helmholtzFundSol2D_def, norm_smul, Real.norm_of_nonneg hk₀.le,
      ← outgoingGreen_def, Complex.real_smul]
    have hk2 : ((k₀ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hk₀.ne'
    calc ((k₀ ^ 2 : ℝ) : ℂ) *
          (((k₀ ^ 2 : ℝ) : ℂ)⁻¹ * Δ (q : EuclideanSpace ℝ (Fin 2) → ℂ) (r - y) *
            outgoingGreen k₀ y)
        = (((k₀ ^ 2 : ℝ) : ℂ) * ((k₀ ^ 2 : ℝ) : ℂ)⁻¹) *
            (outgoingGreen k₀ y * Δ (q : EuclideanSpace ℝ (Fin 2) → ℂ) (r - y)) := by ring
      _ = outgoingGreen k₀ y * Δ (q : EuclideanSpace ℝ (Fin 2) → ℂ) (r - y) := by
          rw [mul_inv_cancel₀ hk2, one_mul]
  have hchg2 : ∫ z : EuclideanSpace ℝ (Fin 2),
      φ z * TemperedDistribution.helmholtzFundSol2D z =
      (k₀ : ℂ) ^ 2 * ∫ y : EuclideanSpace ℝ (Fin 2), outgoingGreen k₀ y * q (r - y) := by
    have h1 := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        φ z * TemperedDistribution.helmholtzFundSol2D z) k₀
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
      simp [finrank_euclideanSpace]
    rw [hdim, abs_of_pos (inv_pos.mpr (pow_pos hk₀ 2))] at h1
    have h2 : ∫ z : EuclideanSpace ℝ (Fin 2),
        φ z * TemperedDistribution.helmholtzFundSol2D z =
        (k₀ ^ 2 : ℝ) • ∫ y : EuclideanSpace ℝ (Fin 2),
          φ (k₀ • y) * TemperedDistribution.helmholtzFundSol2D (k₀ • y) := by
      rw [h1, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hk₀.ne'), one_smul]
    rw [h2, Complex.real_smul]
    push_cast
    congr 1
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [hφ_apply (k₀ • y), smul_smul, inv_mul_cancel₀ hk₀.ne', one_smul,
      TemperedDistribution.helmholtzFundSol2D_def, norm_smul, Real.norm_of_nonneg hk₀.le,
      ← outgoingGreen_def, mul_comm]
  rw [hlap_u, ← hchg1]
  have hu_val : (k₀ : ℂ) ^ 2 * u r =
      ∫ z : EuclideanSpace ℝ (Fin 2), φ z * TemperedDistribution.helmholtzFundSol2D z :=
    hchg2.symm
  rw [hu_val]
  change (∫ z : EuclideanSpace ℝ (Fin 2), (Δ φ) z * TemperedDistribution.helmholtzFundSol2D z) +
      (∫ z : EuclideanSpace ℝ (Fin 2), φ z * TemperedDistribution.helmholtzFundSol2D z) = -q r
  linear_combination -hpde_dist

end BornPDE

/-! ### 3. Rotating the Incident Field and the $L^2(\mathbb{S}^1) \to L^2([-\pi, \pi])$ Bridge -/

section RotatedIncident

private def rotation2DLinear (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun r := planarPt (Real.cos θ * r 0 - Real.sin θ * r 1)
    (Real.sin θ * r 0 + Real.cos θ * r 1)
  map_add' x y := euclideanFinTwo_ext (by simp; ring) (by simp; ring)
  map_smul' c x := euclideanFinTwo_ext (by simp; ring) (by simp; ring)

private lemma rotation2DLinear_norm (θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    ‖rotation2DLinear θ r‖ = ‖r‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hr : ‖r‖ ^ 2 = r 0 ^ 2 + r 1 ^ 2 := by
    simpa only [eta_planarPt] using norm_sq_planarPt (r 0) (r 1)
  dsimp only [rotation2DLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [norm_sq_planarPt, hr]
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith [sq_nonneg (r 0), sq_nonneg (r 1)]

private lemma rotation2DLinear_comp (θ₁ θ₂ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    rotation2DLinear θ₁ (rotation2DLinear θ₂ r) = rotation2DLinear (θ₁ + θ₂) r := by
  refine euclideanFinTwo_ext ?_ ?_ <;>
    simp [rotation2DLinear, Real.cos_add, Real.sin_add] <;> ring

private lemma rotation2DLinear_zero (r : EuclideanSpace ℝ (Fin 2)) :
    rotation2DLinear 0 r = r := by
  refine euclideanFinTwo_ext ?_ ?_ <;> simp [rotation2DLinear]

/-- Counterclockwise planar rotation $R_\theta$ by angle $\theta \in \mathbb{R}$, as a linear
isometry equivalence of `EuclideanSpace ℝ (Fin 2)`. -/
def rotation2D (θ : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearMap := rotation2DLinear θ
  invFun := rotation2DLinear (-θ)
  left_inv r := by
    change rotation2DLinear (-θ) (rotation2DLinear θ r) = r
    rw [rotation2DLinear_comp, neg_add_cancel, rotation2DLinear_zero]
  right_inv r := by
    change rotation2DLinear θ (rotation2DLinear (-θ) r) = r
    rw [rotation2DLinear_comp, add_neg_cancel, rotation2DLinear_zero]
  norm_map' := rotation2DLinear_norm θ

lemma rotation2D_def (θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    rotation2D θ r =
      planarPt (Real.cos θ * r 0 - Real.sin θ * r 1)
        (Real.sin θ * r 0 + Real.cos θ * r 1) := by rfl

@[simp, grind =] theorem rotation2D_zero_apply (θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    rotation2D θ r 0 = Real.cos θ * r 0 - Real.sin θ * r 1 := by
  rw [rotation2D_def, planarPt_zero_apply]

@[simp, grind =] theorem rotation2D_one_apply (θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    rotation2D θ r 1 = Real.sin θ * r 0 + Real.cos θ * r 1 := by
  rw [rotation2D_def, planarPt_one_apply]

@[simp, grind =] theorem rotation2D_zero :
    rotation2D 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext r i; fin_cases i <;> simp [rotation2D_def]

/-- Group law for planar rotations: $R_{\theta_1}(R_{\theta_2} r) = R_{\theta_1 + \theta_2} r$. -/
theorem rotation2D_add (θ₁ θ₂ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    rotation2D θ₁ (rotation2D θ₂ r) = rotation2D (θ₁ + θ₂) r :=
  rotation2DLinear_comp θ₁ θ₂ r

/-- The inverse of `rotation2D θ` is `rotation2D (-θ)`. -/
theorem rotation2D_symm_eq_neg (θ : ℝ) : (rotation2D θ).symm = rotation2D (-θ) := by
  apply LinearIsometryEquiv.ext
  intro r
  exact (rotation2D θ).injective (by
    rw [(rotation2D θ).apply_symm_apply, rotation2D_add, add_neg_cancel, rotation2D_zero]; rfl)

@[simp, grind =] theorem rotation2D_symm_apply (θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    (rotation2D θ).symm r = rotation2D (-θ) r := by
  rw [rotation2D_symm_eq_neg]

/-- Action of `rotation2D θ` on the unit-circle parametrization:
$R_\theta \mathbf{s}(\varphi) = \mathbf{s}(\varphi + \theta)$. -/
theorem rotation2D_unitCircleParam (θ φ : ℝ) :
    rotation2D θ (unitCircleParam φ).1 = (unitCircleParam (φ + θ)).1 := by
  refine euclideanFinTwo_ext ?_ ?_
  · rw [rotation2D_zero_apply, unitCircleParam_zero_apply, unitCircleParam_one_apply,
      unitCircleParam_zero_apply, Real.cos_add]; ring
  · rw [rotation2D_one_apply, unitCircleParam_zero_apply, unitCircleParam_one_apply,
      unitCircleParam_one_apply, Real.sin_add]; ring

/-- Action of `(rotation2D θ).symm` on the unit-circle parametrization:
$R_\theta^\top \mathbf{s}(\varphi) = \mathbf{s}(\varphi - \theta)$. -/
theorem rotation2D_symm_unitCircleParam (θ φ : ℝ) :
    (rotation2D θ).symm (unitCircleParam φ).1 = (unitCircleParam (φ - θ)).1 := by
  rw [rotation2D_symm_apply, rotation2D_unitCircleParam, sub_eq_add_neg]

/-- Rotated beam profile $s \mapsto a(R_\theta^\top s)$ on $\mathbb{S}^1$. -/
def rotatedBeamProfile (θ : ℝ) (a : UnitCircle2D → ℂ) (s : UnitCircle2D) : ℂ :=
  a ⟨(rotation2D θ).symm s.1, by simp⟩

lemma rotatedBeamProfile_def (θ : ℝ) (a : UnitCircle2D → ℂ) (s : UnitCircle2D) :
    rotatedBeamProfile θ a s = a ⟨(rotation2D θ).symm s.1, by simp⟩ := by rfl

@[simp, grind =] theorem rotatedBeamProfile_zero (a : UnitCircle2D → ℂ) (s : UnitCircle2D) :
    rotatedBeamProfile 0 a s = a s := by
  rw [rotatedBeamProfile_def]
  congr 1
  apply Subtype.ext
  change (rotation2D 0).symm s.1 = s.1
  rw [rotation2D_symm_apply, neg_zero, rotation2D_zero]
  rfl

/-- Evaluation of `rotatedBeamProfile` along `unitCircleParam`:
`a(R_θᵀ s(φ)) = a(s(φ - θ))`. -/
theorem rotatedBeamProfile_unitCircleParam (θ : ℝ) (a : UnitCircle2D → ℂ) (φ : ℝ) :
    rotatedBeamProfile θ a (unitCircleParam φ) = a (unitCircleParam (φ - θ)) := by
  rw [rotatedBeamProfile_def]
  congr 1
  exact Subtype.ext (rotation2D_symm_unitCircleParam θ φ)

/-- Rotation preserves $L^2(\mathbb{S}^1)$ membership of beam profiles. -/
theorem memLp_rotatedBeamProfile (θ : ℝ) {a : UnitCircle2D → ℂ}
    (ha : MemLp a 2 sphereArcMeasure) :
    MemLp (rotatedBeamProfile θ a) 2 sphereArcMeasure := by
  have hmp : MeasurePreserving
      (fun s : UnitCircle2D ↦ (⟨(rotation2D θ).symm s.1, by simp⟩ : UnitCircle2D))
      sphereArcMeasure sphereArcMeasure := by
    rw [sphereArcMeasure_def]
    exact MeasureTheory.measurePreserving_toSphere_linearIsometryEquiv (rotation2D θ).symm
  exact ha.comp_measurePreserving hmp

/-- Rotated incident field $u^{\mathrm{inc}}_\theta(r) := u^{\mathrm{inc}}(R_\theta r)$. -/
def rotatedIncident (k₀ : ℝ) (a : UnitCircle2D → ℂ) (θ : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  generalizedIncident k₀ a (rotation2D θ r)

lemma rotatedIncident_def (k₀ : ℝ) (a : UnitCircle2D → ℂ) (θ : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    rotatedIncident k₀ a θ r = generalizedIncident k₀ a (rotation2D θ r) := by rfl

/-- Exact rotation change-of-variables identity for generalized incident fields:
$u^{\mathrm{inc}}(R_\theta r) =
\int_{\mathbb{S}^1} a(R_\theta s) e^{i k_0 \langle r, s\rangle}\,ds$. -/
theorem rotatedIncident_eq_generalizedIncident_comp_rotation
    (k₀ : ℝ) (a : UnitCircle2D → ℂ) (θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    rotatedIncident k₀ a θ r =
      generalizedIncident k₀ (rotatedBeamProfile (-θ) a) r := by
  let O := rotation2D θ
  let e : UnitCircle2D ≃ᵐ UnitCircle2D :=
    { toFun := fun s ↦ ⟨O s.1, by simp⟩
      invFun := fun s ↦ ⟨O.symm s.1, by simp⟩
      left_inv := fun s ↦ Subtype.ext (O.symm_apply_apply s.1)
      right_inv := fun s ↦ Subtype.ext (O.apply_symm_apply s.1)
      measurable_toFun :=
        ((O.continuous.comp continuous_subtype_val).measurable.subtype_mk
          (h := fun s ↦ by simp))
      measurable_invFun :=
        ((O.symm.continuous.comp continuous_subtype_val).measurable.subtype_mk
          (h := fun s ↦ by simp)) }
  have hmp : MeasurePreserving e sphereArcMeasure sphereArcMeasure := by
    rw [sphereArcMeasure_def]
    exact MeasureTheory.measurePreserving_toSphere_linearIsometryEquiv O
  rw [rotatedIncident_def, generalizedIncident_def, generalizedIncident_def,
    ← hmp.integral_comp e.measurableEmbedding (fun s : UnitCircle2D ↦
      a s * planeWaveIncident k₀ s (rotation2D θ r))]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  have hinner : ⟪rotation2D θ r, O s.1⟫_ℝ = ⟪r, s.1⟫_ℝ := (rotation2D θ).inner_map_map r s.1
  have hrot : (rotation2D (-θ)).symm s.1 = O s.1 := by
    rw [rotation2D_symm_apply, neg_neg]
  simp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, rotatedBeamProfile_def,
    planeWaveIncident_def, hinner, hrot]

/-- Clockwise-rotated incident field identity matching the shifted beam profile
$s \mapsto a(R_\theta^\top s)$:
$u^{\mathrm{inc}}(R_\theta^\top r) =
\int_{\mathbb{S}^1} a(R_\theta^\top s) e^{i k_0 \langle r, s\rangle}\,ds$. -/
theorem rotatedIncident_neg_eq_generalizedIncident_rotatedBeamProfile
    (k₀ : ℝ) (a : UnitCircle2D → ℂ) (θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    rotatedIncident k₀ a (-θ) r = generalizedIncident k₀ (rotatedBeamProfile θ a) r := by
  simpa only [neg_neg] using
    rotatedIncident_eq_generalizedIncident_comp_rotation k₀ a (-θ) r

/-- Born scattered wave $u_\theta$ induced by the rotated beam profile
`rotatedBeamProfile θ a` (equivalently by $r \mapsto u^{\mathrm{inc}}(R_\theta^\top r)$). -/
def rotatedBornScattered (k₀ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (a : UnitCircle2D → ℂ) (θ : ℝ) : EuclideanSpace ℝ (Fin 2) → ℂ :=
  bornScatteredWave k₀ f (rotatedIncident k₀ a (-θ))

lemma rotatedBornScattered_def (k₀ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (a : UnitCircle2D → ℂ) (θ : ℝ) :
    rotatedBornScattered k₀ f a θ = bornScatteredWave k₀ f (rotatedIncident k₀ a (-θ)) := by rfl

/-- Identification of `rotatedBornScattered` with the Born scattered wave of the rotated beam
profile `rotatedBeamProfile θ a`. -/
theorem rotatedBornScattered_eq_bornScatteredWave_rotatedBeamProfile
    (k₀ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (a : UnitCircle2D → ℂ) (θ : ℝ) :
    rotatedBornScattered k₀ f a θ =
      bornScatteredWave k₀ f (generalizedIncident k₀ (rotatedBeamProfile θ a)) := by
  rw [rotatedBornScattered_def]
  congr 1
  exact funext (rotatedIncident_neg_eq_generalizedIncident_rotatedBeamProfile k₀ a θ)

/-- Any profile `a : UnitCircle2D → ℂ` pulls back along `unitCircleParam` to a `2π`-periodic
function on `ℝ`. -/
theorem periodic_comp_unitCircleParam (a : UnitCircle2D → ℂ) :
    Function.Periodic (fun φ : ℝ ↦ a (unitCircleParam φ)) (2 * Real.pi) :=
  fun φ ↦ congrArg a (unitCircleParam_add_two_pi φ)

/-- Pulling back `a ∈ L²(𝕊¹, sphereArcMeasure)` along `unitCircleParam` yields an element of
`L²([-π, π], normalizedAngleMeasure)`. -/
theorem memLp_comp_unitCircleParam {a : UnitCircle2D → ℂ}
    (ha : MemLp a 2 sphereArcMeasure) :
    MemLp (fun φ : ℝ ↦ a (unitCircleParam φ)) 2 normalizedAngleMeasure := by
  have hfun : unitCircleParam = MeasureTheory.unitCircleMap := funext unitCircleParam_def
  have hmap : Measure.map unitCircleParam (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) =
      sphereArcMeasure := by
    rw [sphereArcMeasure_def, hfun]
    exact MeasureTheory.map_unitCircleMap_Ioo_eq_toSphere
  have hmp : MeasurePreserving unitCircleParam
      (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) sphereArcMeasure :=
    ⟨continuous_unitCircleParam.measurable, hmap⟩
  have ha_Ioo : MemLp (fun φ : ℝ ↦ a (unitCircleParam φ)) 2
      (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) :=
    ha.comp_measurePreserving hmp
  have ha_Icc : MemLp (fun φ : ℝ ↦ a (unitCircleParam φ)) 2
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
    rwa [Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc] at ha_Ioo
  rw [normalizedAngleMeasure_def]
  exact ha_Icc.smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne')

end RotatedIncident

end Papers.arxiv_2403_16835
