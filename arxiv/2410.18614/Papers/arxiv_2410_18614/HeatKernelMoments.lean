module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Hou, Xicheng Zhang, "Heat kernel
   estimates for nonlocal kinetic operators", arXiv:2410.18614,
   https://arxiv.org/abs/2410.18614. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_18614/README.md.
-/

public import Papers.arxiv_2410_18614.HeatKernelBasics

import Papers.arxiv_2410_18614.KineticProfileMoments
import Papers.arxiv_2410_18614.MainEstimates
import Papers.arxiv_2410_18614.RadialAxialMoments

/-!
# Weighted Mixed-Derivative $L^1$ Bounds and Conditional Spatial Moment Asymptotics

Consequences of the two-sided kinetic heat kernel and gradient estimates for weighted phase-space
integrals and conditional spatial moments at fixed velocity in Haojie Hou and Xicheng Zhang,
*"Heat kernel estimates for nonlocal kinetic operators"* (`arXiv:2410.18614`), proved in Lean with
standard Lean axioms.

## Main declarations

* **Weighted mixed-derivative $L^1(\mathbb{R}^{2d})$ bound (Remark 1.6, `L399–403`)**:
  `integral_weighted_mixedSpaceVelFDeriv_kineticHeatKernel_le`,
  `integrable_weighted_mixedSpaceVelFDeriv_kineticHeatKernel`
* **Conditional spatial moment divergence & asymptotics (Remark 1.7, `L408–417`)**:
  `not_integrable_norm_rpow_mul_kineticHeatKernel`,
  `conditional_spatial_moment_kineticHeatKernel_bounds`,
  `conditional_spatial_moment_kineticHeatKernel_asymp`

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 1.1: **Remark 1.6** (`L399–403`) and **Remark 1.7** (`L408–417`).
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal FourierTransform Nat NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

section HeatKernelMoments

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-! ### Weighted Mixed-Derivative $L^1(\mathbb{R}^{2d})$ Estimate (Remark 1.6, `L399–403`) -/

/-- Weighted mixed-derivative $L^1(\mathbb{R}^{2d})$ estimate: for $q_x, q_v \in [0, \alpha)$ with
$q_x + q_v < \alpha$ and any $j_x, j_v \in \mathbb{N}$, there exists
$C = C(d, \alpha, q_x, q_v, j_x, j_v) > 0$ such that $z \mapsto \|x\|^{q_x} \|v\|^{q_v}
\|\nabla_x^{j_x} \nabla_v^{j_v} p_t^\nu(z)\|$ is integrable on $\mathbb{R}^{2d}$ and
$$\int_{\mathbb{R}^{2d}} \|x\|^{q_x} \|v\|^{q_v} \|\nabla_x^{j_x} \nabla_v^{j_v} p_t^\nu(z)\|\,
\mathrm{d}z \le C \, \kappa_0^{(q_x + q_v - j_x - j_v)/\alpha} \,
\left(\frac{\kappa_1}{\kappa_0}\right)^{3 + 4d + 3\alpha} \,
t^{\frac{(q_x - j_x)(1 + \alpha) + (q_v - j_v)}{\alpha}}.$$ -/
theorem integral_weighted_mixedSpaceVelFDeriv_kineticHeatKernel_le (hd : 1 ≤ d)
    {α qx qv : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hqx0 : 0 ≤ qx) (hqv0 : 0 ≤ qv)
    (hqx : qx < α) (hqv : qv < α) (hqsum : qx + qv < α) (jx jv : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
      {t : ℝ}, 0 < t →
        Integrable (fun z : PhaseSpace d ↦
          ‖phasePos z‖ ^ qx * ‖phaseVel z‖ ^ qv *
            ‖mixedSpaceVelFDeriv jx jv
              (kineticHeatKernel (stableLikeLevyMeasure α κ) t) z‖) volume ∧
        ∫ z : PhaseSpace d,
          ‖phasePos z‖ ^ qx * ‖phaseVel z‖ ^ qv *
            ‖mixedSpaceVelFDeriv jx jv
              (kineticHeatKernel (stableLikeLevyMeasure α κ) t) z‖ ≤
          C * hκ.κ₀ ^ ((qx + qv - (jx : ℝ) - (jv : ℝ)) / α) *
            (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
            t ^ (((qx - (jx : ℝ)) * (1 + α) + (qv - (jv : ℝ))) / α) := by
  obtain ⟨C_up, hCup_pos, hup⟩ := norm_mixedSpaceVelFDeriv_kineticHeatKernel_le hd hα0 hα2 jx jv
  have hint_N := integrable_weighted_kineticKernelN hd hα0 hα2 hqx0 hqv0 hqx hqv hqsum
  set I_N : ℝ := ∫ z' : PhaseSpace d,
    ‖phasePos z'‖ ^ qx * ‖phaseVel z'‖ ^ qv * kineticKernelN ((d : ℝ) + α) z' with hIN_def
  have hIN_nn : 0 ≤ I_N := by
    rw [hIN_def]
    exact integral_nonneg fun z' ↦ mul_nonneg (by positivity) (kineticKernelN_pos _ z').le
  set C_out : ℝ := C_up * (I_N + 1) with hCout_def
  refine ⟨C_out, mul_pos hCup_pos (by linarith only [hIN_nn]), fun {κ} hκ {t} ht ↦ ?_⟩
  have hk₀_pos : 0 < hκ.κ₀ := hκ.κ₀_pos
  let rx : ℝ := hκ.κ₀ ^ (-(1 / α)) * t ^ (-(1 / α) - 1)
  let rv : ℝ := hκ.κ₀ ^ (-(1 / α)) * t ^ (-(1 / α))
  have hrx_pos : 0 < rx := mul_pos (Real.rpow_pos_of_pos hk₀_pos _) (Real.rpow_pos_of_pos ht _)
  have hrv_pos : 0 < rv := mul_pos (Real.rpow_pos_of_pos hk₀_pos _) (Real.rpow_pos_of_pos ht _)
  let W_base : PhaseSpace d → ℝ := fun z' ↦
    ‖phasePos z'‖ ^ qx * ‖phaseVel z'‖ ^ qv * kineticKernelN ((d : ℝ) + α) z'
  let S_map : PhaseSpace d → PhaseSpace d := fun z ↦ phaseVec (rx • phasePos z) (rv • phaseVel z)
  have hS_eq : ∀ z : PhaseSpace d, S_map z = hκ.κ₀ ^ (-(1 / α)) • kineticScale α t z := fun z ↦ by
    ext i <;> simp [S_map, rx, rv, kineticScale_def, smul_smul]
  have hS_int : Integrable (fun z : PhaseSpace d ↦ W_base (S_map z)) volume ∧
      ∫ z : PhaseSpace d, W_base (S_map z) = (rx ^ d * rv ^ d)⁻¹ * I_N := by
    let β : ℝ := (d : ℝ) + α
    have hβ : (d : ℝ) < β := by dsimp [β]; linarith only [hα0]
    have hqx_lt : qx < 2 * β - d := by
      dsimp [β]; linarith [hα0, hqx, show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
    have hW_nn : ∀ z : PhaseSpace d, 0 ≤ W_base z := fun z ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) (kineticKernelN_pos _ _).le
    have hmeas_W : Measurable W_base :=
      ((continuous_phasePos.norm.rpow_const fun _ ↦ Or.inr hqx0).measurable.mul
        (continuous_phaseVel.norm.rpow_const fun _ ↦ Or.inr hqv0).measurable).mul
        (measurable_kineticKernelN ((d : ℝ) + α))
    have hmeas_comp : Measurable (fun z : PhaseSpace d ↦ W_base (S_map z)) :=
      hmeas_W.comp (Measurable.phaseVec (measurable_phasePos.const_smul rx)
        (measurable_phaseVel.const_smul rv))
    let H : Ed → ℝ := fun v' ↦ ∫ x' : Ed, W_base (phaseVec x' v')
    have hH_nn : ∀ v' : Ed, 0 ≤ H v' := fun v' ↦ integral_nonneg fun x' ↦ hW_nn _
    have hslice_int : ∀ v' : Ed, Integrable (fun x' : Ed ↦ W_base (phaseVec x' v')) volume :=
      fun v' ↦ ((integrable_norm_rpow_mul_kineticKernelN hd hβ hqx0 hqx_lt v').const_mul
        (‖v'‖ ^ qv)).congr (ae_of_all _ fun x' ↦ by dsimp [W_base, β]; ring)
    have hH_meas : Measurable H :=
      StronglyMeasurable.measurable
        (StronglyMeasurable.integral_prod_right'
          (f := Function.uncurry fun (v' x' : Ed) ↦ W_base (phaseVec x' v'))
          (hmeas_W.comp (Measurable.phaseVec measurable_snd measurable_fst)).stronglyMeasurable)
    have hH_lint : ∫⁻ v' : Ed, ENNReal.ofReal (H v') = ENNReal.ofReal I_N := by
      have hprod_m : Measurable (Function.uncurry fun (x' v' : Ed) ↦
          ENNReal.ofReal (W_base (phaseVec x' v'))) :=
        (ENNReal.measurable_ofReal.comp hmeas_W).comp
          (Measurable.phaseVec measurable_fst measurable_snd)
      rw [hIN_def, ofReal_integral_eq_lintegral_ofReal hint_N (ae_of_all _ hW_nn),
        lintegral_phaseSpace_eq (f := fun z' ↦ ENNReal.ofReal (W_base z'))
          (ENNReal.measurable_ofReal.comp hmeas_W),
        lintegral_lintegral_swap hprod_m.aemeasurable]
      refine lintegral_congr fun v' ↦ ?_
      exact ofReal_integral_eq_lintegral_ofReal (hslice_int v') (ae_of_all _ fun _ ↦ hW_nn _)
    have hH_int : Integrable H volume :=
      (integrable_iff_lintegral_ofReal_lt_top hH_meas.aestronglyMeasurable hH_nn).2
        (hH_lint.trans_lt ENNReal.ofReal_lt_top)
    have hH_eq_IN : ∫ v' : Ed, H v' = I_N := by
      have h1 := (ofReal_integral_eq_lintegral_ofReal hH_int (ae_of_all _ hH_nn)).trans hH_lint
      have h2 := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_ofReal (integral_nonneg hH_nn), ENNReal.toReal_ofReal hIN_nn] at h2
    have hslice_sc : ∀ v : Ed,
        (∫⁻ x : Ed, ENNReal.ofReal (W_base (S_map (phaseVec x v)))) =
          ENNReal.ofReal ((rx ^ d)⁻¹ * H (rv • v)) := fun v ↦ by
      have hint_x : Integrable (fun x : Ed ↦ W_base (phaseVec (rx • x) (rv • v))) volume :=
        (hslice_int (rv • v)).comp_smul hrx_pos.ne'
      have hs := Measure.integral_comp_smul_of_nonneg (volume : Measure Ed)
        (fun x' : Ed ↦ W_base (phaseVec x' (rv • v))) rx (hR := hrx_pos.le)
      rw [finrank_euclideanSpace_fin, smul_eq_mul] at hs
      change (∫⁻ x : Ed, ENNReal.ofReal (W_base (phaseVec (rx • x) (rv • v)))) = _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x (ae_of_all _ fun _ ↦ hW_nn _), hs]
    have hH_sc_int : Integrable (fun v : Ed ↦ (rx ^ d)⁻¹ * H (rv • v)) volume :=
      (hH_int.comp_smul hrv_pos.ne').const_mul _
    have hH_sc_val : ∫ v : Ed, (rx ^ d)⁻¹ * H (rv • v) = (rx ^ d * rv ^ d)⁻¹ * I_N := by
      rw [integral_const_mul]
      have hs := Measure.integral_comp_smul_of_nonneg (volume : Measure Ed) H rv (hR := hrv_pos.le)
      rw [finrank_euclideanSpace_fin, smul_eq_mul, hH_eq_IN] at hs
      rw [hs, mul_inv, ← mul_assoc]
    have hlint_eq : ∫⁻ z : PhaseSpace d, ENNReal.ofReal (W_base (S_map z)) =
        ENNReal.ofReal ((rx ^ d * rv ^ d)⁻¹ * I_N) := by
      have hprod_sc : Measurable (Function.uncurry fun (x v : Ed) ↦
          ENNReal.ofReal (W_base (S_map (phaseVec x v)))) :=
        (ENNReal.measurable_ofReal.comp hmeas_comp).comp
          (Measurable.phaseVec measurable_fst measurable_snd)
      rw [lintegral_phaseSpace_eq (f := fun z ↦ ENNReal.ofReal (W_base (S_map z)))
          (ENNReal.measurable_ofReal.comp hmeas_comp),
        lintegral_lintegral_swap hprod_sc.aemeasurable]
      simp_rw [hslice_sc]
      rw [← ofReal_integral_eq_lintegral_ofReal hH_sc_int
        (ae_of_all _ fun v ↦ mul_nonneg (by positivity) (hH_nn _)), hH_sc_val]
    have hint_S : Integrable (fun z : PhaseSpace d ↦ W_base (S_map z)) volume :=
      (integrable_iff_lintegral_ofReal_lt_top hmeas_comp.aestronglyMeasurable
        fun z ↦ hW_nn (S_map z)).2 (hlint_eq.trans_lt ENNReal.ofReal_lt_top)
    refine ⟨hint_S, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z ↦ hW_nn (S_map z))
        hint_S.aestronglyMeasurable,
      hlint_eq, ENNReal.toReal_ofReal (mul_nonneg (by positivity) hIN_nn)]
  have hrat_pos : 0 < hκ.κ₁ / hκ.κ₀ := div_pos (hk₀_pos.trans_le hκ.κ₀_le_κ₁) hk₀_pos
  let K_dom : ℝ := C_up * hκ.κ₀ ^ (-((2 * (d : ℝ) + (jx : ℝ) + (jv : ℝ)) / α)) *
    (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
    t ^ (-((2 * (d : ℝ) + (jx : ℝ) + (jv : ℝ)) / α) - (jx : ℝ) - (d : ℝ)) *
    rx ^ (-qx) * rv ^ (-qv)
  have hK_nn : 0 ≤ K_dom := by dsimp [K_dom]; positivity
  have hpt_dom : ∀ z : PhaseSpace d,
      ‖phasePos z‖ ^ qx * ‖phaseVel z‖ ^ qv *
        ‖mixedSpaceVelFDeriv jx jv (kineticHeatKernel (stableLikeLevyMeasure α κ) t) z‖ ≤
      K_dom * W_base (S_map z) := fun z ↦ by
    have hx_n : ‖phasePos z‖ ^ qx = rx ^ (-qx) * ‖phasePos (S_map z)‖ ^ qx := by
      dsimp [S_map]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrx_pos,
        Real.mul_rpow hrx_pos.le (norm_nonneg _), ← mul_assoc,
        ← Real.rpow_add hrx_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    have hv_n : ‖phaseVel z‖ ^ qv = rv ^ (-qv) * ‖phaseVel (S_map z)‖ ^ qv := by
      dsimp [S_map]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrv_pos,
        Real.mul_rpow hrv_pos.le (norm_nonneg _), ← mul_assoc,
        ← Real.rpow_add hrv_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    have hd_up := hup hκ ht z
    rw [← hS_eq z] at hd_up
    calc ‖phasePos z‖ ^ qx * ‖phaseVel z‖ ^ qv *
            ‖mixedSpaceVelFDeriv jx jv (kineticHeatKernel (stableLikeLevyMeasure α κ) t) z‖
        ≤ (rx ^ (-qx) * ‖phasePos (S_map z)‖ ^ qx) *
            (rv ^ (-qv) * ‖phaseVel (S_map z)‖ ^ qv) *
            (C_up * hκ.κ₀ ^ (-((2 * (d : ℝ) + (jx : ℝ) + (jv : ℝ)) / α)) *
              (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
              t ^ (-((2 * (d : ℝ) + (jx : ℝ) + (jv : ℝ)) / α) - (jx : ℝ) - (d : ℝ)) *
              kineticKernelN ((d : ℝ) + α) (S_map z)) := by
          rw [hx_n, hv_n]
          exact mul_le_mul_of_nonneg_left hd_up (by positivity)
      _ = K_dom * W_base (S_map z) := by dsimp [K_dom, W_base]; ring
  have hmeas_lhs : Measurable (fun z : PhaseSpace d ↦
      ‖phasePos z‖ ^ qx * ‖phaseVel z‖ ^ qv *
        ‖mixedSpaceVelFDeriv jx jv (kineticHeatKernel (stableLikeLevyMeasure α κ) t) z‖) :=
    ((continuous_phasePos.norm.rpow_const fun _ ↦ Or.inr hqx0).measurable.mul
      (continuous_phaseVel.norm.rpow_const fun _ ↦ Or.inr hqv0).measurable).mul
      (measurable_norm_mixedSpaceVelFDeriv (contDiff_kineticHeatKernel hd hα0 hα2 hκ ht) jx jv)
  have hint_lhs : Integrable (fun z : PhaseSpace d ↦
      ‖phasePos z‖ ^ qx * ‖phaseVel z‖ ^ qv *
        ‖mixedSpaceVelFDeriv jx jv (kineticHeatKernel (stableLikeLevyMeasure α κ) t) z‖) volume :=
    (hS_int.1.const_mul K_dom).mono' hmeas_lhs.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hpt_dom z)
  refine ⟨hint_lhs, ?_⟩
  have hexp_all : K_dom * (rx ^ d * rv ^ d)⁻¹ =
      C_up * hκ.κ₀ ^ ((qx + qv - (jx : ℝ) - (jv : ℝ)) / α) *
        (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
        t ^ (((qx - (jx : ℝ)) * (1 + α) + (qv - (jv : ℝ))) / α) := by
    have hrx_inv : rx ^ (-qx) * (rx ^ d)⁻¹ =
        hκ.κ₀ ^ ((qx + (d : ℝ)) / α) * t ^ ((qx + (d : ℝ)) * (1 / α + 1)) := by
      have h1 : rx ^ (-qx) * (rx ^ d)⁻¹ = rx ^ (-(qx + (d : ℝ))) := by
        rw [← Real.rpow_natCast rx d, ← Real.rpow_neg hrx_pos.le,
          ← Real.rpow_add hrx_pos, neg_add]
      rw [h1]
      dsimp [rx]
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hk₀_pos.le, ← Real.rpow_mul ht.le]
      congr 1 <;> [congr 1; congr 1] <;> field_simp [hα0.ne']; ring
    have hrv_inv : rv ^ (-qv) * (rv ^ d)⁻¹ =
        hκ.κ₀ ^ ((qv + (d : ℝ)) / α) * t ^ ((qv + (d : ℝ)) / α) := by
      have h1 : rv ^ (-qv) * (rv ^ d)⁻¹ = rv ^ (-(qv + (d : ℝ))) := by
        rw [← Real.rpow_natCast rv d, ← Real.rpow_neg hrv_pos.le,
          ← Real.rpow_add hrv_pos, neg_add]
      rw [h1]
      dsimp [rv]
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hk₀_pos.le, ← Real.rpow_mul ht.le]
      congr 1 <;> [congr 1; congr 1] <;> field_simp [hα0.ne']
    calc K_dom * (rx ^ d * rv ^ d)⁻¹
        = C_up * (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
            hκ.κ₀ ^ (-((2 * (d : ℝ) + (jx : ℝ) + (jv : ℝ)) / α)) *
            t ^ (-((2 * (d : ℝ) + (jx : ℝ) + (jv : ℝ)) / α) - (jx : ℝ) - (d : ℝ)) *
            (rx ^ (-qx) * (rx ^ d)⁻¹) * (rv ^ (-qv) * (rv ^ d)⁻¹) := by
          dsimp [K_dom]; rw [mul_inv]; ring
      _ = C_up * (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
            (hκ.κ₀ ^ (-((2 * (d : ℝ) + (jx : ℝ) + (jv : ℝ)) / α)) *
              hκ.κ₀ ^ ((qx + (d : ℝ)) / α) * hκ.κ₀ ^ ((qv + (d : ℝ)) / α)) *
            (t ^ (-((2 * (d : ℝ) + (jx : ℝ) + (jv : ℝ)) / α) - (jx : ℝ) - (d : ℝ)) *
              t ^ ((qx + (d : ℝ)) * (1 / α + 1)) * t ^ ((qv + (d : ℝ)) / α)) := by
          rw [hrx_inv, hrv_inv]; ring
      _ = C_up * hκ.κ₀ ^ ((qx + qv - (jx : ℝ) - (jv : ℝ)) / α) *
            (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
            t ^ (((qx - (jx : ℝ)) * (1 + α) + (qv - (jv : ℝ))) / α) := by
          rw [← Real.rpow_add hk₀_pos, ← Real.rpow_add hk₀_pos,
            ← Real.rpow_add ht, ← Real.rpow_add ht]
          have hk_e : -((2 * (d : ℝ) + (jx : ℝ) + (jv : ℝ)) / α) +
              (qx + (d : ℝ)) / α + (qv + (d : ℝ)) / α =
              (qx + qv - (jx : ℝ) - (jv : ℝ)) / α := by field_simp [hα0.ne']; ring
          have ht_e : -((2 * (d : ℝ) + (jx : ℝ) + (jv : ℝ)) / α) - (jx : ℝ) - (d : ℝ) +
              (qx + (d : ℝ)) * (1 / α + 1) + (qv + (d : ℝ)) / α =
              ((qx - (jx : ℝ)) * (1 + α) + (qv - (jv : ℝ))) / α := by field_simp [hα0.ne']; ring
          rw [hk_e, ht_e]; ring
  calc ∫ z : PhaseSpace d,
          ‖phasePos z‖ ^ qx * ‖phaseVel z‖ ^ qv *
            ‖mixedSpaceVelFDeriv jx jv (kineticHeatKernel (stableLikeLevyMeasure α κ) t) z‖
      ≤ ∫ z : PhaseSpace d, K_dom * W_base (S_map z) :=
        integral_mono hint_lhs (hS_int.1.const_mul K_dom) hpt_dom
    _ = K_dom * ((rx ^ d * rv ^ d)⁻¹ * I_N) := by rw [integral_const_mul, hS_int.2]
    _ = (K_dom * (rx ^ d * rv ^ d)⁻¹) * I_N := by ring
    _ ≤ (K_dom * (rx ^ d * rv ^ d)⁻¹) * (I_N + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK_nn (by positivity))
    _ = C_out * hκ.κ₀ ^ ((qx + qv - (jx : ℝ) - (jv : ℝ)) / α) *
          (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
          t ^ (((qx - (jx : ℝ)) * (1 + α) + (qv - (jv : ℝ))) / α) := by
        rw [hexp_all, hCout_def]; ring

/-- Integrability of
$z \mapsto \|x\|^{q_x} \|v\|^{q_v} \|\nabla_x^{j_x} \nabla_v^{j_v} p_t^\nu(z)\|$ on
$\mathbb{R}^{2d}$ for $q_x, q_v \in [0, \alpha)$ with $q_x + q_v < \alpha$. -/
theorem integrable_weighted_mixedSpaceVelFDeriv_kineticHeatKernel (hd : 1 ≤ d)
    {α qx qv : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hqx0 : 0 ≤ qx) (hqv0 : 0 ≤ qv)
    (hqx : qx < α) (hqv : qv < α) (hqsum : qx + qv < α) (jx jv : ℕ)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun z : PhaseSpace d ↦
      ‖phasePos z‖ ^ qx * ‖phaseVel z‖ ^ qv *
        ‖mixedSpaceVelFDeriv jx jv
          (kineticHeatKernel (stableLikeLevyMeasure α κ) t) z‖) volume :=
  ((integral_weighted_mixedSpaceVelFDeriv_kineticHeatKernel_le hd hα0 hα2 hqx0 hqv0
    hqx hqv hqsum jx jv).choose_spec.2 hκ ht).1

/-! ### Conditional Spatial Moment Asymptotics & Divergence (Remark 1.7, `L408–417`) -/

/-- Spatial moment divergence (`\label{AG6}` + `\label{TSE1}`): for $q \ge 2\alpha + d$,
$x \mapsto \|x\|^q p_t^\nu(x, v)$ is not Lebesgue integrable on $\mathbb{R}^d$ for any $t > 0$ and
$v \in \mathbb{R}^d$. -/
theorem not_integrable_norm_rpow_mul_kineticHeatKernel (hd : 1 ≤ d) {α q : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hq : 2 * α + (d : ℝ) ≤ q)
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {t : ℝ} (ht : 0 < t) (v : Ed) :
    ¬ Integrable (fun x : Ed ↦
      ‖x‖ ^ q * kineticHeatKernel (stableLikeLevyMeasure α κ) t (phaseVec x v)) volume := by
  intro hint
  obtain ⟨C₀, hC₀_pos, hlow⟩ := kineticHeatKernel_lowerBound hd hα0 hα2
  have hk₀_pos : 0 < hκ.κ₀ := hκ.κ₀_pos
  let rx : ℝ := hκ.κ₀ ^ (-(1 / α)) * t ^ (-(1 / α) - 1)
  let rv : ℝ := hκ.κ₀ ^ (-(1 / α)) * t ^ (-(1 / α))
  have hrx_pos : 0 < rx := mul_pos (Real.rpow_pos_of_pos hk₀_pos _) (Real.rpow_pos_of_pos ht _)
  let L_c : ℝ := C₀ * hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) *
    Real.exp (-cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) * t ^ (-(2 * (d : ℝ) / α) - (d : ℝ))
  have hLc_pos : 0 < L_c :=
    mul_pos (mul_pos (mul_pos hC₀_pos (Real.rpow_pos_of_pos hk₀_pos _)) (Real.exp_pos _))
      (Real.rpow_pos_of_pos ht _)
  have hq0 : 0 ≤ q := by
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith only [hα0, hd_nn, hq]
  have hint_resc : Integrable (fun x' : Ed ↦
      ‖rx⁻¹ • x'‖ ^ q *
        kineticHeatKernel (stableLikeLevyMeasure α κ) t (phaseVec (rx⁻¹ • x') v)) volume :=
    hint.comp_smul (inv_ne_zero hrx_pos.ne')
  have hmeas_N : Measurable (fun x' : Ed ↦
      ‖x'‖ ^ q * kineticKernelN ((d : ℝ) + α) (phaseVec x' (rv • v))) :=
    measurable_norm_rpow_mul_kineticKernelN ((d : ℝ) + α) q hq0 (rv • v)
  have hint_N : Integrable (fun x' : Ed ↦
      ‖x'‖ ^ q * kineticKernelN ((d : ℝ) + α) (phaseVec x' (rv • v))) volume := by
    refine (hint_resc.const_mul (rx ^ q * L_c⁻¹)).mono' hmeas_N.aestronglyMeasurable
      (ae_of_all _ fun x' ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg x') q)
      (kineticKernelN_pos _ _).le)]
    have h1 := hlow hκ ht (phaseVec (rx⁻¹ • x') v)
    have hsc_arg : hκ.κ₀ ^ (-(1 / α)) • kineticScale α t (phaseVec (rx⁻¹ • x') v) =
        phaseVec x' (rv • v) := by
      ext i
      · have hc' : hκ.κ₀ ^ (-(1 / α)) * (t ^ (-(1 / α) - 1) * rx⁻¹) = 1 := by
          dsimp [rx]; field_simp [hrx_pos.ne']
        simp only [phasePos_smul, phasePos_kineticScale, phasePos_phaseVec, smul_smul, hc',
          one_smul]
      · simp only [rv, kineticScale_def, phaseVel_smul, phaseVel_phaseVec, smul_smul]
    rw [hsc_arg] at h1
    have hnorm_x : ‖x'‖ ^ q = rx ^ q * ‖rx⁻¹ • x'‖ ^ q := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrx_pos,
        Real.mul_rpow (inv_nonneg.2 hrx_pos.le) (norm_nonneg x'),
        Real.inv_rpow hrx_pos.le, ← mul_assoc,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hrx_pos q).ne', one_mul]
    calc ‖x'‖ ^ q * kineticKernelN ((d : ℝ) + α) (phaseVec x' (rv • v))
        = rx ^ q * ‖rx⁻¹ • x'‖ ^ q * (L_c⁻¹ * (L_c *
            kineticKernelN ((d : ℝ) + α) (phaseVec x' (rv • v)))) := by
          rw [hnorm_x, inv_mul_cancel_left₀ hLc_pos.ne']
      _ ≤ rx ^ q * ‖rx⁻¹ • x'‖ ^ q * (L_c⁻¹ *
            kineticHeatKernel (stableLikeLevyMeasure α κ) t (phaseVec (rx⁻¹ • x') v)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hLc_pos.le)) (by positivity)
          simpa only [L_c, mul_assoc] using h1
      _ = rx ^ q * L_c⁻¹ *
            (‖rx⁻¹ • x'‖ ^ q *
              kineticHeatKernel (stableLikeLevyMeasure α κ) t (phaseVec (rx⁻¹ • x') v)) := by ring
  exact not_integrable_norm_rpow_mul_kineticKernelN hd
    (by linarith [hα0]) hq0 (by linarith [hq]) (rv • v) hint_N

/-- Explicit $(\kappa_0, \kappa_1)$ conditional spatial moment bounds: for $q \in [0, 2\alpha + d)$,
there exist $c_0, c_1 > 0$ depending only on $d, \alpha, q$ such that for every
`IsStableLikeKernel κ`, $t > 0$, and $v \in \mathbb{R}^d$, both $x \mapsto p_t^\nu(x, v)$ and
$x \mapsto \|x\|^q p_t^\nu(x, v)$ are integrable with $\int_{\mathbb{R}^d} p_t^\nu(x, v)\,
\mathrm{d}x > 0$, and
$$c_0 e^{-c_0^*(\kappa_1/\kappa_0)} (\kappa_1/\kappa_0)^{-(3+4d+3\alpha)}
t^q \big((\kappa_0 t)^{1/\alpha} + \|v\|\big)^q \le
\frac{\int_{\mathbb{R}^d} \|x\|^q p_t^\nu(x, v)\,\mathrm{d}x}
{\int_{\mathbb{R}^d} p_t^\nu(x, v)\,\mathrm{d}x} \le
c_1 e^{c_0^*(\kappa_1/\kappa_0)} (\kappa_1/\kappa_0)^{3+4d+3\alpha}
t^q \big((\kappa_0 t)^{1/\alpha} + \|v\|\big)^q.$$ -/
theorem conditional_spatial_moment_kineticHeatKernel_bounds (hd : 1 ≤ d) {α q : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hq0 : 0 ≤ q) (hq : q < 2 * α + (d : ℝ)) :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ)
      {t : ℝ}, 0 < t → ∀ v : Ed,
        let p := kineticHeatKernel (stableLikeLevyMeasure α κ) t
        Integrable (fun x : Ed ↦ p (phaseVec x v)) volume ∧
        Integrable (fun x : Ed ↦ ‖x‖ ^ q * p (phaseVec x v)) volume ∧
        0 < ∫ x : Ed, p (phaseVec x v) ∧
        c₀ * Real.exp (-cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
            (hκ.κ₁ / hκ.κ₀) ^ (-(3 + 4 * (d : ℝ) + 3 * α)) *
            t ^ q * ((hκ.κ₀ * t) ^ (1 / α) + ‖v‖) ^ q ≤
          (∫ x : Ed, ‖x‖ ^ q * p (phaseVec x v)) / (∫ x : Ed, p (phaseVec x v)) ∧
        (∫ x : Ed, ‖x‖ ^ q * p (phaseVec x v)) / (∫ x : Ed, p (phaseVec x v)) ≤
          c₁ * Real.exp (cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
            (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
            t ^ q * ((hκ.κ₀ * t) ^ (1 / α) + ‖v‖) ^ q := by
  let β : ℝ := (d : ℝ) + α
  have hβ_gt : (d : ℝ) < β := by dsimp [β]; linarith only [hα0]
  have hq_lt : q < 2 * β - (d : ℝ) := by dsimp [β]; linarith only [hq]
  have h0_lt : (0 : ℝ) < 2 * β - (d : ℝ) := by
    dsimp [β]; linarith [hα0, show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  obtain ⟨C₀, C₁, hC₀_pos, hC₁_pos, hbounds⟩ := kineticHeatKernel_bounds hd hα0 hα2
  obtain ⟨M_q, hMq_ge1, hMq⟩ := integral_norm_rpow_mul_kineticKernelN_asymp hd hβ_gt hq0 hq_lt
  obtain ⟨M_0, hM0_ge1, hM0⟩ :=
    integral_norm_rpow_mul_kineticKernelN_asymp hd hβ_gt le_rfl h0_lt
  have hMq_pos : 0 < M_q := zero_lt_one.trans_le hMq_ge1
  have hM0_pos : 0 < M_0 := zero_lt_one.trans_le hM0_ge1
  set c₀_out : ℝ := C₀ * M_q⁻¹ / (C₁ * M_0) with hc₀_def
  set c₁_out : ℝ := C₁ * M_q / (C₀ * M_0⁻¹) with hc₁_def
  refine ⟨c₀_out, c₁_out, by rw [hc₀_def]; positivity, by rw [hc₁_def]; positivity,
    fun {κ} hκ {t} ht v ↦ ?_⟩
  intro p
  have hk₀_pos : 0 < hκ.κ₀ := hκ.κ₀_pos
  have hkt_pos : 0 < hκ.κ₀ * t := mul_pos hk₀_pos ht
  let rx : ℝ := hκ.κ₀ ^ (-(1 / α)) * t ^ (-(1 / α) - 1)
  let rv : ℝ := (hκ.κ₀ * t) ^ (-(1 / α))
  have hrx_pos : 0 < rx := mul_pos (Real.rpow_pos_of_pos hk₀_pos _) (Real.rpow_pos_of_pos ht _)
  have hrv_pos : 0 < rv := Real.rpow_pos_of_pos hkt_pos _
  have hsc_pv : ∀ x : Ed,
      hκ.κ₀ ^ (-(1 / α)) • kineticScale α t (phaseVec x v) = phaseVec (rx • x) (rv • v) := by
    intro x
    have hv_eq : hκ.κ₀ ^ (-(1 / α)) * t ^ (-(1 / α)) = rv :=
      (Real.mul_rpow hk₀_pos.le ht.le).symm
    ext i <;> simp only [rx, kineticScale_def, phasePos_smul, phaseVel_smul,
      phasePos_phaseVec, phaseVel_phaseVec, smul_smul, hv_eq]
  let A_low : ℝ := C₀ * hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) *
    Real.exp (-cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) * t ^ (-(2 * (d : ℝ) / α) - (d : ℝ))
  let A_up : ℝ := C₁ * hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) *
    (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) * t ^ (-(2 * (d : ℝ) / α) - (d : ℝ))
  have hAlow_pos : 0 < A_low :=
    mul_pos (mul_pos (mul_pos hC₀_pos (Real.rpow_pos_of_pos hk₀_pos _)) (Real.exp_pos _))
      (Real.rpow_pos_of_pos ht _)
  have hAup_pos : 0 < A_up :=
    mul_pos (mul_pos (mul_pos hC₁_pos (Real.rpow_pos_of_pos hk₀_pos _))
      (Real.rpow_pos_of_pos (div_pos (hk₀_pos.trans_le hκ.κ₀_le_κ₁) hk₀_pos) _))
      (Real.rpow_pos_of_pos ht _)
  have hprof_r : ∀ {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 2 * β - (d : ℝ)),
      Integrable (fun x : Ed ↦ ‖x‖ ^ r * kineticKernelN β (phaseVec (rx • x) (rv • v))) volume ∧
      ∫ x : Ed, ‖x‖ ^ r * kineticKernelN β (phaseVec (rx • x) (rv • v)) =
        (rx ^ d)⁻¹ * rx ^ (-r) *
          ∫ x' : Ed, ‖x'‖ ^ r * kineticKernelN β (phaseVec x' (rv • v)) := by
    intro r hr0 hr
    have hint_base := integrable_norm_rpow_mul_kineticKernelN hd hβ_gt hr0 hr (rv • v)
    have hint_smul := hint_base.comp_smul hrx_pos.ne'
    have hint_x : Integrable
        (fun x : Ed ↦ ‖x‖ ^ r * kineticKernelN β (phaseVec (rx • x) (rv • v))) volume := by
      refine (hint_smul.const_mul (rx ^ (-r))).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrx_pos,
        Real.mul_rpow hrx_pos.le (norm_nonneg x), ← mul_assoc, ← mul_assoc,
        ← Real.rpow_add hrx_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    refine ⟨hint_x, ?_⟩
    have hs := Measure.integral_comp_smul_of_nonneg (volume : Measure Ed)
      (fun x' : Ed ↦ ‖x'‖ ^ r * kineticKernelN β (phaseVec x' (rv • v))) rx (hR := hrx_pos.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hs
    have hlhs : ∫ x : Ed, ‖rx • x‖ ^ r * kineticKernelN β (phaseVec (rx • x) (rv • v)) =
        rx ^ r * ∫ x : Ed, ‖x‖ ^ r * kineticKernelN β (phaseVec (rx • x) (rv • v)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrx_pos,
        Real.mul_rpow hrx_pos.le (norm_nonneg x), mul_assoc]
    rw [hlhs] at hs
    have hmul := congrArg (rx ^ (-r) * ·) hs
    rw [← mul_assoc, ← Real.rpow_add hrx_pos, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
    rw [hmul]; ring
  obtain ⟨hint_N0, hval_N0⟩ := hprof_r le_rfl h0_lt
  obtain ⟨hint_Nq, hval_Nq⟩ := hprof_r hq0 hq_lt
  have hp_cont : Continuous (fun x : Ed ↦ p (phaseVec x v)) :=
    (contDiff_kineticHeatKernel hd hα0 hα2 hκ ht).continuous.comp
      (Continuous.phaseVec continuous_id continuous_const)
  have hint_p0 : Integrable (fun x : Ed ↦ p (phaseVec x v)) volume := by
    refine (hint_N0.const_mul A_up).mono' hp_cont.measurable.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (kineticHeatKernel_nonneg hd hα0 hα2 hκ ht _)]
    have hu := (hbounds hκ ht (phaseVec x v)).2
    rw [hsc_pv x] at hu
    simpa only [Real.rpow_zero, one_mul, A_up, β, mul_assoc] using hu
  have hint_pq : Integrable (fun x : Ed ↦ ‖x‖ ^ q * p (phaseVec x v)) volume := by
    refine (hint_Nq.const_mul A_up).mono'
      (((continuous_norm.rpow_const fun _ ↦ Or.inr hq0).mul hp_cont).measurable
        |>.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) q)
      (kineticHeatKernel_nonneg hd hα0 hα2 hκ ht _))]
    have hu := (hbounds hκ ht (phaseVec x v)).2
    rw [hsc_pv x] at hu
    calc ‖x‖ ^ q * p (phaseVec x v)
        ≤ ‖x‖ ^ q * (A_up * kineticKernelN β (phaseVec (rx • x) (rv • v))) :=
          mul_le_mul_of_nonneg_left (by simpa only [A_up, β, mul_assoc] using hu)
            (Real.rpow_nonneg (norm_nonneg x) q)
      _ = A_up * (‖x‖ ^ q * kineticKernelN β (phaseVec (rx • x) (rv • v))) := by ring
  let v' : Ed := rv • v
  have hI0_low : A_low * (rx ^ d)⁻¹ * M_0⁻¹ * (1 + ‖v'‖) ^ (-β) ≤
      ∫ x : Ed, p (phaseVec x v) := by
    have hpt : ∀ x : Ed, A_low * (‖x‖ ^ (0 : ℝ) * kineticKernelN β (phaseVec (rx • x) v')) ≤
        p (phaseVec x v) := fun x ↦ by
      have hl := (hbounds hκ ht (phaseVec x v)).1
      rw [hsc_pv x] at hl
      simpa only [Real.rpow_zero, one_mul, A_low, β, v', mul_assoc] using hl
    calc A_low * (rx ^ d)⁻¹ * M_0⁻¹ * (1 + ‖v'‖) ^ (-β)
        = A_low * (rx ^ d)⁻¹ * (1 : ℝ) * (M_0⁻¹ * (1 + ‖v'‖) ^ ((0 : ℝ) - β)) := by
          rw [zero_sub]; ring
      _ ≤ A_low * ((rx ^ d)⁻¹ * rx ^ (-(0 : ℝ)) *
            ∫ x' : Ed, ‖x'‖ ^ (0 : ℝ) * kineticKernelN β (phaseVec x' v')) := by
          rw [neg_zero, Real.rpow_zero, mul_one, mul_one]
          exact (mul_le_mul_of_nonneg_left (hM0 v').1
            (mul_nonneg hAlow_pos.le (by positivity))).trans_eq (by ring)
      _ = ∫ x : Ed, A_low * (‖x‖ ^ (0 : ℝ) * kineticKernelN β (phaseVec (rx • x) v')) := by
          rw [integral_const_mul]; dsimp only [v']; rw [hval_N0]
      _ ≤ ∫ x : Ed, p (phaseVec x v) := integral_mono (hint_N0.const_mul A_low) hint_p0 hpt
  have hI0_pos : 0 < ∫ x : Ed, p (phaseVec x v) :=
    lt_of_lt_of_le (by positivity) hI0_low
  have hI0_up : ∫ x : Ed, p (phaseVec x v) ≤
      A_up * (rx ^ d)⁻¹ * M_0 * (1 + ‖v'‖) ^ (-β) := by
    have hpt : ∀ x : Ed, p (phaseVec x v) ≤
        A_up * (‖x‖ ^ (0 : ℝ) * kineticKernelN β (phaseVec (rx • x) v')) := fun x ↦ by
      have hu := (hbounds hκ ht (phaseVec x v)).2
      rw [hsc_pv x] at hu
      simpa only [Real.rpow_zero, one_mul, A_up, β, v', mul_assoc] using hu
    calc ∫ x : Ed, p (phaseVec x v)
        ≤ ∫ x : Ed, A_up * (‖x‖ ^ (0 : ℝ) * kineticKernelN β (phaseVec (rx • x) v')) :=
          integral_mono hint_p0 (hint_N0.const_mul A_up) hpt
      _ = A_up * (rx ^ d)⁻¹ *
            ∫ x' : Ed, ‖x'‖ ^ (0 : ℝ) * kineticKernelN β (phaseVec x' v') := by
          rw [integral_const_mul]; dsimp only [v']
          rw [hval_N0, neg_zero, Real.rpow_zero, mul_one, ← mul_assoc]
      _ ≤ A_up * (rx ^ d)⁻¹ * (M_0 * (1 + ‖v'‖) ^ ((0 : ℝ) - β)) :=
          mul_le_mul_of_nonneg_left (hM0 v').2 (by positivity)
      _ = A_up * (rx ^ d)⁻¹ * M_0 * (1 + ‖v'‖) ^ (-β) := by rw [zero_sub]; ring
  have hIq_low : A_low * (rx ^ d)⁻¹ * rx ^ (-q) * M_q⁻¹ * (1 + ‖v'‖) ^ (q - β) ≤
      ∫ x : Ed, ‖x‖ ^ q * p (phaseVec x v) := by
    have hpt : ∀ x : Ed, A_low * (‖x‖ ^ q * kineticKernelN β (phaseVec (rx • x) v')) ≤
        ‖x‖ ^ q * p (phaseVec x v) := fun x ↦ by
      have hl := (hbounds hκ ht (phaseVec x v)).1
      rw [hsc_pv x] at hl
      calc A_low * (‖x‖ ^ q * kineticKernelN β (phaseVec (rx • x) v'))
          = ‖x‖ ^ q * (A_low * kineticKernelN β (phaseVec (rx • x) v')) := by ring
        _ ≤ ‖x‖ ^ q * p (phaseVec x v) :=
            mul_le_mul_of_nonneg_left (by simpa only [A_low, β, v', mul_assoc] using hl)
              (Real.rpow_nonneg (norm_nonneg x) q)
    calc A_low * (rx ^ d)⁻¹ * rx ^ (-q) * M_q⁻¹ * (1 + ‖v'‖) ^ (q - β)
        = A_low * ((rx ^ d)⁻¹ * rx ^ (-q)) * (M_q⁻¹ * (1 + ‖v'‖) ^ (q - β)) := by ring
      _ ≤ A_low * ((rx ^ d)⁻¹ * rx ^ (-q)) *
            ∫ x' : Ed, ‖x'‖ ^ q * kineticKernelN β (phaseVec x' v') :=
          mul_le_mul_of_nonneg_left (hMq v').1 (by positivity)
      _ = ∫ x : Ed, A_low * (‖x‖ ^ q * kineticKernelN β (phaseVec (rx • x) v')) := by
          rw [integral_const_mul]; dsimp only [v']; rw [hval_Nq]; ring
      _ ≤ ∫ x : Ed, ‖x‖ ^ q * p (phaseVec x v) :=
          integral_mono (hint_Nq.const_mul A_low) hint_pq hpt
  have hIq_up : ∫ x : Ed, ‖x‖ ^ q * p (phaseVec x v) ≤
      A_up * (rx ^ d)⁻¹ * rx ^ (-q) * M_q * (1 + ‖v'‖) ^ (q - β) := by
    have hpt : ∀ x : Ed, ‖x‖ ^ q * p (phaseVec x v) ≤
        A_up * (‖x‖ ^ q * kineticKernelN β (phaseVec (rx • x) v')) := fun x ↦ by
      have hu := (hbounds hκ ht (phaseVec x v)).2
      rw [hsc_pv x] at hu
      calc ‖x‖ ^ q * p (phaseVec x v)
          ≤ ‖x‖ ^ q * (A_up * kineticKernelN β (phaseVec (rx • x) v')) :=
            mul_le_mul_of_nonneg_left (by simpa only [A_up, β, v', mul_assoc] using hu)
              (Real.rpow_nonneg (norm_nonneg x) q)
        _ = A_up * (‖x‖ ^ q * kineticKernelN β (phaseVec (rx • x) v')) := by ring
    calc ∫ x : Ed, ‖x‖ ^ q * p (phaseVec x v)
        ≤ ∫ x : Ed, A_up * (‖x‖ ^ q * kineticKernelN β (phaseVec (rx • x) v')) :=
          integral_mono hint_pq (hint_Nq.const_mul A_up) hpt
      _ = A_up * ((rx ^ d)⁻¹ * rx ^ (-q)) *
            ∫ x' : Ed, ‖x'‖ ^ q * kineticKernelN β (phaseVec x' v') := by
          rw [integral_const_mul]; dsimp only [v']; rw [hval_Nq]; ring
      _ ≤ A_up * ((rx ^ d)⁻¹ * rx ^ (-q)) * (M_q * (1 + ‖v'‖) ^ (q - β)) :=
          mul_le_mul_of_nonneg_left (hMq v').2 (by positivity)
      _ = A_up * (rx ^ d)⁻¹ * rx ^ (-q) * M_q * (1 + ‖v'‖) ^ (q - β) := by ring
  have hscale_q : rx ^ (-q) * (1 + ‖v'‖) ^ q =
      t ^ q * ((hκ.κ₀ * t) ^ (1 / α) + ‖v‖) ^ q := by
    have hrx_inv : rx⁻¹ = t * (hκ.κ₀ * t) ^ (1 / α) := by
      dsimp [rx]
      rw [mul_inv, ← Real.rpow_neg hk₀_pos.le, ← Real.rpow_neg ht.le, neg_neg,
        show -(-(1 / α) - 1) = 1 + 1 / α by ring, Real.rpow_add ht, Real.rpow_one,
        Real.mul_rpow hk₀_pos.le ht.le]
      ring
    have hv'_norm : ‖v'‖ = (hκ.κ₀ * t) ^ (-(1 / α)) * ‖v‖ := by
      dsimp [v', rv]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrv_pos]
    have hbase : rx⁻¹ * (1 + ‖v'‖) = t * ((hκ.κ₀ * t) ^ (1 / α) + ‖v‖) := by
      rw [hrx_inv, hv'_norm]
      calc t * (hκ.κ₀ * t) ^ (1 / α) * (1 + (hκ.κ₀ * t) ^ (-(1 / α)) * ‖v‖)
          = t * ((hκ.κ₀ * t) ^ (1 / α) +
              ((hκ.κ₀ * t) ^ (1 / α) * (hκ.κ₀ * t) ^ (-(1 / α))) * ‖v‖) := by ring
        _ = t * ((hκ.κ₀ * t) ^ (1 / α) + ‖v‖) := by
            rw [← Real.rpow_add hkt_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    calc rx ^ (-q) * (1 + ‖v'‖) ^ q
        = (rx⁻¹) ^ q * (1 + ‖v'‖) ^ q := by rw [Real.inv_rpow hrx_pos.le, Real.rpow_neg hrx_pos.le]
      _ = (rx⁻¹ * (1 + ‖v'‖)) ^ q :=
          (Real.mul_rpow (inv_nonneg.2 hrx_pos.le) (by positivity)).symm
      _ = (t * ((hκ.κ₀ * t) ^ (1 / α) + ‖v‖)) ^ q := by rw [hbase]
      _ = t ^ q * ((hκ.κ₀ * t) ^ (1 / α) + ‖v‖) ^ q :=
          Real.mul_rpow ht.le (by positivity)
  have h1v_ratio : (1 + ‖v'‖) ^ (q - β) / (1 + ‖v'‖) ^ (-β) = (1 + ‖v'‖) ^ q := by
    rw [← Real.rpow_sub (by linarith only [norm_nonneg v']), sub_neg_eq_add, sub_add_cancel]
  have hratio_A_low : A_low / A_up =
      (C₀ / C₁) * Real.exp (-cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
        (hκ.κ₁ / hκ.κ₀) ^ (-(3 + 4 * (d : ℝ) + 3 * α)) := by
    dsimp [A_low, A_up]
    have hk_ne : hκ.κ₀ ^ (-(2 * (d : ℝ) / α)) ≠ 0 := (Real.rpow_pos_of_pos hk₀_pos _).ne'
    have ht_ne : t ^ (-(2 * (d : ℝ) / α) - (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    have hrat_pos : 0 < hκ.κ₁ / hκ.κ₀ := div_pos (hk₀_pos.trans_le hκ.κ₀_le_κ₁) hk₀_pos
    rw [Real.rpow_neg hrat_pos.le]
    field_simp [hC₁_pos.ne', hk_ne, ht_ne, (Real.rpow_pos_of_pos hrat_pos _).ne']
  have hratio_A_up : A_up / A_low =
      (C₁ / C₀) * Real.exp (cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
        (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) := by
    have hinv : A_up / A_low = (A_low / A_up)⁻¹ := (inv_div A_low A_up).symm
    have hrat_nn : 0 ≤ hκ.κ₁ / hκ.κ₀ := div_nonneg (hk₀_pos.le.trans hκ.κ₀_le_κ₁) hk₀_pos.le
    rw [hinv, hratio_A_low, mul_inv, mul_inv, inv_div, ← Real.exp_neg, ← Real.rpow_neg hrat_nn]
    congr 2 <;> [congr 2; skip] <;> ring
  refine ⟨hint_p0, hint_pq, hI0_pos, ?_, ?_⟩
  · have hd_pos : 0 < A_up * (rx ^ d)⁻¹ * M_0 * (1 + ‖v'‖) ^ (-β) := by positivity
    calc c₀_out * Real.exp (-cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
            (hκ.κ₁ / hκ.κ₀) ^ (-(3 + 4 * (d : ℝ) + 3 * α)) *
            t ^ q * ((hκ.κ₀ * t) ^ (1 / α) + ‖v‖) ^ q
        = (A_low / A_up) * (M_q⁻¹ / M_0) * (rx ^ (-q) * (1 + ‖v'‖) ^ q) := by
          rw [mul_assoc _ (t ^ q), ← hscale_q, hc₀_def, hratio_A_low]
          field_simp [hC₁_pos.ne', hM0_pos.ne']
      _ = (A_low * (rx ^ d)⁻¹ * rx ^ (-q) * M_q⁻¹ * (1 + ‖v'‖) ^ (q - β)) /
            (A_up * (rx ^ d)⁻¹ * M_0 * (1 + ‖v'‖) ^ (-β)) := by
          rw [← h1v_ratio]
          have hrxd_ne : (rx ^ d)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero d hrx_pos.ne')
          have hv'_ne : (1 + ‖v'‖) ^ (-β) ≠ 0 :=
            (Real.rpow_pos_of_pos (by linarith only [norm_nonneg v']) _).ne'
          field_simp [hAup_pos.ne', hM0_pos.ne', hrxd_ne, hv'_ne]
      _ ≤ (∫ x : Ed, ‖x‖ ^ q * p (phaseVec x v)) /
            (A_up * (rx ^ d)⁻¹ * M_0 * (1 + ‖v'‖) ^ (-β)) :=
          div_le_div_of_nonneg_right hIq_low hd_pos.le
      _ ≤ (∫ x : Ed, ‖x‖ ^ q * p (phaseVec x v)) / (∫ x : Ed, p (phaseVec x v)) :=
          div_le_div_of_nonneg_left
            (integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg x) q)
              (kineticHeatKernel_nonneg hd hα0 hα2 hκ ht _))
            hI0_pos hI0_up
  · have hd_pos : 0 < A_low * (rx ^ d)⁻¹ * M_0⁻¹ * (1 + ‖v'‖) ^ (-β) := by positivity
    calc (∫ x : Ed, ‖x‖ ^ q * p (phaseVec x v)) / (∫ x : Ed, p (phaseVec x v))
        ≤ (∫ x : Ed, ‖x‖ ^ q * p (phaseVec x v)) /
            (A_low * (rx ^ d)⁻¹ * M_0⁻¹ * (1 + ‖v'‖) ^ (-β)) :=
          div_le_div_of_nonneg_left
            (integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg x) q)
              (kineticHeatKernel_nonneg hd hα0 hα2 hκ ht _))
            hd_pos hI0_low
      _ ≤ (A_up * (rx ^ d)⁻¹ * rx ^ (-q) * M_q * (1 + ‖v'‖) ^ (q - β)) /
            (A_low * (rx ^ d)⁻¹ * M_0⁻¹ * (1 + ‖v'‖) ^ (-β)) :=
          div_le_div_of_nonneg_right hIq_up hd_pos.le
      _ = (A_up / A_low) * (M_q / M_0⁻¹) * (rx ^ (-q) * (1 + ‖v'‖) ^ q) := by
          rw [← h1v_ratio]
          have hrxd_ne : (rx ^ d)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero d hrx_pos.ne')
          have hv'_ne : (1 + ‖v'‖) ^ (-β) ≠ 0 :=
            (Real.rpow_pos_of_pos (by linarith only [norm_nonneg v']) _).ne'
          field_simp [hAlow_pos.ne', (inv_pos.2 hM0_pos).ne', hrxd_ne, hv'_ne]
      _ = c₁_out * Real.exp (cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
            (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
            t ^ q * ((hκ.κ₀ * t) ^ (1 / α) + ‖v‖) ^ q := by
          rw [hc₁_def, hratio_A_up, hscale_q]
          field_simp [hC₀_pos.ne', (inv_pos.2 hM0_pos).ne']

/-- Conditional spatial moment asymptotic for any fixed `IsStableLikeKernel κ`: for
$q \in [0, 2\alpha + d)$, there exists $C \ge 1$ such that for all $t > 0$ and $v \in \mathbb{R}^d$,
$$C^{-1} t^q (t^{1/\alpha} + \|v\|)^q \le
\frac{\int_{\mathbb{R}^d} \|x\|^q p_t^\nu(x, v)\,\mathrm{d}x}
{\int_{\mathbb{R}^d} p_t^\nu(x, v)\,\mathrm{d}x} \le C t^q (t^{1/\alpha} + \|v\|)^q.$$ -/
theorem conditional_spatial_moment_kineticHeatKernel_asymp (hd : 1 ≤ d) {α q : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hq0 : 0 ≤ q) (hq : q < 2 * α + (d : ℝ))
    {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t : ℝ}, 0 < t → ∀ v : Ed,
      let p := kineticHeatKernel (stableLikeLevyMeasure α κ) t
      C⁻¹ * (t ^ q * (t ^ (1 / α) + ‖v‖) ^ q) ≤
        (∫ x : Ed, ‖x‖ ^ q * p (phaseVec x v)) / (∫ x : Ed, p (phaseVec x v)) ∧
      (∫ x : Ed, ‖x‖ ^ q * p (phaseVec x v)) / (∫ x : Ed, p (phaseVec x v)) ≤
        C * (t ^ q * (t ^ (1 / α) + ‖v‖) ^ q) := by
  obtain ⟨c₀, c₁, hc₀_pos, hc₁_pos, hb⟩ :=
    conditional_spatial_moment_kineticHeatKernel_bounds hd hα0 hα2 hq0 hq
  have hk₀_pos : 0 < hκ.κ₀ := hκ.κ₀_pos
  have hrat_pos : 0 < hκ.κ₁ / hκ.κ₀ := div_pos (hk₀_pos.trans_le hκ.κ₀_le_κ₁) hk₀_pos
  let m_lo : ℝ := min 1 (hκ.κ₀ ^ (1 / α))
  let m_hi : ℝ := max 1 (hκ.κ₀ ^ (1 / α))
  have hmlo_pos : 0 < m_lo := lt_min zero_lt_one (Real.rpow_pos_of_pos hk₀_pos _)
  have hmhi_pos : 0 < m_hi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K_lo : ℝ := c₀ * Real.exp (-cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
    (hκ.κ₁ / hκ.κ₀) ^ (-(3 + 4 * (d : ℝ) + 3 * α)) * m_lo ^ q
  let K_hi : ℝ := c₁ * Real.exp (cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
    (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) * m_hi ^ q
  have hKlo_pos : 0 < K_lo := by dsimp [K_lo]; positivity
  set C : ℝ := max 1 (max K_lo⁻¹ K_hi) with hC_def
  refine ⟨C, le_max_left _ _, fun {t} ht v ↦ ?_⟩
  obtain ⟨_, _, _, hlo_t, hhi_t⟩ := hb hκ ht v
  have hkt_eq : (hκ.κ₀ * t) ^ (1 / α) = hκ.κ₀ ^ (1 / α) * t ^ (1 / α) :=
    Real.mul_rpow hk₀_pos.le ht.le
  have hbase_lo : m_lo * (t ^ (1 / α) + ‖v‖) ≤ (hκ.κ₀ * t) ^ (1 / α) + ‖v‖ := by
    rw [hkt_eq]
    have h1 : m_lo ≤ hκ.κ₀ ^ (1 / α) := min_le_right _ _
    have h2 : m_lo ≤ 1 := min_le_left _ _
    calc m_lo * (t ^ (1 / α) + ‖v‖)
        = m_lo * t ^ (1 / α) + m_lo * ‖v‖ := mul_add _ _ _
      _ ≤ hκ.κ₀ ^ (1 / α) * t ^ (1 / α) + 1 * ‖v‖ :=
          add_le_add (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht.le _))
            (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
      _ = hκ.κ₀ ^ (1 / α) * t ^ (1 / α) + ‖v‖ := by rw [one_mul]
  have hbase_hi : (hκ.κ₀ * t) ^ (1 / α) + ‖v‖ ≤ m_hi * (t ^ (1 / α) + ‖v‖) := by
    rw [hkt_eq]
    have h1 : hκ.κ₀ ^ (1 / α) ≤ m_hi := le_max_right _ _
    have h2 : 1 ≤ m_hi := le_max_left _ _
    calc hκ.κ₀ ^ (1 / α) * t ^ (1 / α) + ‖v‖
        = hκ.κ₀ ^ (1 / α) * t ^ (1 / α) + 1 * ‖v‖ := by rw [one_mul]
      _ ≤ m_hi * t ^ (1 / α) + m_hi * ‖v‖ :=
          add_le_add (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht.le _))
            (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
      _ = m_hi * (t ^ (1 / α) + ‖v‖) := (mul_add _ _ _).symm
  have hC_inv : C⁻¹ ≤ K_lo := by
    have h1 := inv_anti₀ (inv_pos.2 hKlo_pos)
      ((le_max_left K_lo⁻¹ K_hi).trans (le_max_right 1 (max K_lo⁻¹ K_hi)))
    rwa [inv_inv, ← hC_def] at h1
  have hC_hi : K_hi ≤ C :=
    (le_max_right K_lo⁻¹ K_hi).trans (le_max_right 1 (max K_lo⁻¹ K_hi))
  refine ⟨?_, ?_⟩
  · have hrp := Real.rpow_le_rpow (by positivity) hbase_lo hq0
    rw [Real.mul_rpow hmlo_pos.le (by positivity)] at hrp
    calc C⁻¹ * (t ^ q * (t ^ (1 / α) + ‖v‖) ^ q)
        ≤ K_lo * (t ^ q * (t ^ (1 / α) + ‖v‖) ^ q) :=
          mul_le_mul_of_nonneg_right hC_inv (by positivity)
      _ = c₀ * Real.exp (-cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
            (hκ.κ₁ / hκ.κ₀) ^ (-(3 + 4 * (d : ℝ) + 3 * α)) *
            t ^ q * (m_lo ^ q * (t ^ (1 / α) + ‖v‖) ^ q) := by dsimp [K_lo]; ring
      _ ≤ c₀ * Real.exp (-cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
            (hκ.κ₁ / hκ.κ₀) ^ (-(3 + 4 * (d : ℝ) + 3 * α)) *
            t ^ q * ((hκ.κ₀ * t) ^ (1 / α) + ‖v‖) ^ q :=
          mul_le_mul_of_nonneg_left hrp (by positivity)
      _ ≤ _ := hlo_t
  · have hrp := Real.rpow_le_rpow (by positivity) hbase_hi hq0
    rw [Real.mul_rpow hmhi_pos.le (by positivity)] at hrp
    calc _ ≤ c₁ * Real.exp (cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
            (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
            t ^ q * ((hκ.κ₀ * t) ^ (1 / α) + ‖v‖) ^ q := hhi_t
      _ ≤ c₁ * Real.exp (cZeroStar d α * (hκ.κ₁ / hκ.κ₀)) *
            (hκ.κ₁ / hκ.κ₀) ^ (3 + 4 * (d : ℝ) + 3 * α) *
            t ^ q * (m_hi ^ q * (t ^ (1 / α) + ‖v‖) ^ q) :=
          mul_le_mul_of_nonneg_left hrp (by positivity)
      _ = K_hi * (t ^ q * (t ^ (1 / α) + ‖v‖) ^ q) := by dsimp [K_hi]; ring
      _ ≤ C * (t ^ q * (t ^ (1 / α) + ‖v‖) ^ q) :=
          mul_le_mul_of_nonneg_right hC_hi (by positivity)

end HeatKernelMoments

end Papers.arxiv_2410_18614
