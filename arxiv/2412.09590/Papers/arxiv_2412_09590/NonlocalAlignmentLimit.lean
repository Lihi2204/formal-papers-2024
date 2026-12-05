module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590 (v1), https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import Papers.arxiv_2412_09590.NonlocalMomentumLimit

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Disintegration.Integral

/-!
# Singular Fractional Alignment Passage via Near/Far Diagonal Splitting

This module completes the singular-kernel convergence arguments in Section 3 of
`arXiv:2412.09590 (v1)` (`\eqref{today7}`–`\eqref{today15}`), uniformly across the full range
$\lambda \in (0, 1)$ without requiring a positive lower density bound:
- `tendsto_nonlocal_density_norm_sub_sq`: passes to the limit in
  $\varrho_k(t, x)\varrho_k(t, y)\|\mathbf{U}(t, x) - \mathbf{U}(t, y)\|^2 \kappa_\lambda(x - y)$
  (`\eqref{today10}`–`\eqref{today14}`) by combining $L^2(\mathbb{T}^d)$ density bounds with the
  near-diagonal $L^1(\mathbb{T}^d)$ decay of $\|z_{\mathrm{rep}}\|^2 \kappa_\lambda(z)$ and
  `tendsto_integral_prod_density_density` away from the diagonal;
- `tendsto_nonlocal_momentum_limit`: passes to the limit in the nonlocal alignment force pairing
  $\varrho_k(t, x)\varrho_k(t, y)\langle \mathbf{u}_k(t, x) - \mathbf{u}_k(t, y),
  \varphi(t, x) - \varphi(t, y)\rangle \kappa_\lambda(x - y)$ (`\eqref{today7}`–`\eqref{today15}`)
  by combining weighted Cauchy–Schwarz against the uniform nonlocal dissipation bound with
  `tendsto_integral_prod_density_vel_diff` away from the diagonal, all under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.09590».tendsto_nonlocal_density_norm_sub_sq`: convergence and integrability of
  the quadratic Lipschitz kernel pairing against $\varrho_k(t, x)\varrho_k(t, y)$.
- `Papers.«arxiv-2412.09590».tendsto_nonlocal_momentum_limit`: convergence and integrability of the
  nonlocal alignment momentum pairing in `\eqref{viscous momentum equation}` to `\eqref{dmvB2}`.

## Source correspondence

- `arXiv:2412.09590 (v1)` (`main.tex`), Section 3
  (`\eqref{today7}`–`\eqref{today15}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2412_09590

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Spatial and space-time convolution bounds via $2 s_1 s_2 \le s_1^2 + s_2^2$ -/

private lemma integral_prod_abs_mul_even_kernel_le {d : ℕ} {f H : PeriodicTorus d → ℝ} {Mf : ℝ}
    (hf_m : AEStronglyMeasurable f volume)
    (hf2 : Integrable (fun x ↦ f x ^ 2) volume) (hf2_bd : ∫ x, f x ^ 2 ≤ Mf)
    (hH_m : Measurable H) (hH_nn : ∀ z, 0 ≤ H z) (hH_symm : ∀ z, H (-z) = H z)
    (hH_int : Integrable H volume) :
    Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ |f p.1 * f p.2| * H (p.1 - p.2))
      volume ∧
    ∫ p : PeriodicTorus d × PeriodicTorus d, |f p.1 * f p.2| * H (p.1 - p.2) ≤ Mf * ∫ z, H z := by
  have hHx : ∀ x y : PeriodicTorus d, H (x - y) = H (y - x) := fun x y ↦ by
    rw [← neg_sub y x, hH_symm]
  have hm1 : AEStronglyMeasurable
      (fun p : PeriodicTorus d × PeriodicTorus d ↦ f p.1 ^ 2 * H (p.1 - p.2))
      (volume.prod volume) :=
    continuous_mul.comp_aestronglyMeasurable
      ((hf2.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
        ).prodMk (hH_m.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable)
  have hsq1_int : Integrable
      (fun p : PeriodicTorus d × PeriodicTorus d ↦ f p.1 ^ 2 * H (p.1 - p.2)) volume := by
    rw [Measure.volume_eq_prod, integrable_prod_iff hm1]
    refine ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
    · exact ((hH_int.comp_sub_right x).congr
        (Eventually.of_forall fun y ↦ (hHx x y).symm)).const_mul (f x ^ 2)
    · refine (hf2.mul_const (∫ z, H z)).congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hn : (fun y ↦ ‖f x ^ 2 * H (x - y)‖) = fun y ↦ f x ^ 2 * H (y - x) :=
        funext fun y ↦ by
          rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (hH_nn _), hHx x y]
      rw [integral_congr_ae (Eventually.of_forall (congrFun hn)), integral_const_mul,
        integral_sub_right_eq_self H x]
  have hsq1_eq : ∫ p : PeriodicTorus d × PeriodicTorus d, f p.1 ^ 2 * H (p.1 - p.2) =
      (∫ x, f x ^ 2) * (∫ z, H z) := by
    have hp : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ f p.1 ^ 2 * H (p.1 - p.2))
        (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
    rw [Measure.volume_eq_prod, integral_prod _ hp]
    have hinner : ∀ x : PeriodicTorus d,
        (∫ y, f x ^ 2 * H (x - y)) = f x ^ 2 * ∫ z, H z := fun x ↦ by
      simp_rw [hHx x]
      rw [integral_const_mul, integral_sub_right_eq_self H x]
    simp_rw [hinner]
    exact integral_mul_const _ _
  have hmp_swap := Measure.measurePreserving_swap
    (μ := (volume : Measure (PeriodicTorus d))) (ν := (volume : Measure (PeriodicTorus d)))
  have hsq2_int : Integrable
      (fun p : PeriodicTorus d × PeriodicTorus d ↦ f p.2 ^ 2 * H (p.1 - p.2)) volume := by
    have h1 : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ f p.1 ^ 2 * H (p.1 - p.2))
        (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
    have h2 := hmp_swap.integrable_comp_of_integrable h1
    rw [Measure.volume_eq_prod]
    exact h2.congr (Eventually.of_forall fun p ↦ by
      dsimp only [Function.comp_apply, Prod.swap]; rw [hHx p.2 p.1])
  have hsq2_eq : ∫ p : PeriodicTorus d × PeriodicTorus d, f p.2 ^ 2 * H (p.1 - p.2) =
      (∫ x, f x ^ 2) * (∫ z, H z) := by
    rw [← hsq1_eq, Measure.volume_eq_prod]
    have hsw := hmp_swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
      (fun p : PeriodicTorus d × PeriodicTorus d ↦ f p.1 ^ 2 * H (p.1 - p.2))
    exact (integral_congr_ae (Eventually.of_forall fun p ↦ by
      dsimp only [Prod.swap]; rw [hHx p.2 p.1])).trans hsw
  have hdom : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      (1 / 2 : ℝ) * (f p.1 ^ 2 * H (p.1 - p.2) + f p.2 ^ 2 * H (p.1 - p.2))) volume :=
    (int_add_fn hsq1_int hsq2_int).const_mul (1 / 2 : ℝ)
  have hm_abs : AEStronglyMeasurable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      |f p.1 * f p.2| * H (p.1 - p.2)) volume := by
    rw [Measure.volume_eq_prod]
    exact continuous_mul.comp_aestronglyMeasurable
      (((continuous_abs.comp continuous_mul).comp_aestronglyMeasurable
        ((hf_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
          (hf_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))).prodMk
        (hH_m.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable)
  have hpt : ∀ p : PeriodicTorus d × PeriodicTorus d,
      |f p.1 * f p.2| * H (p.1 - p.2) ≤
        (1 / 2 : ℝ) * (f p.1 ^ 2 * H (p.1 - p.2) + f p.2 ^ 2 * H (p.1 - p.2)) := fun p ↦ by
    have hab : |f p.1 * f p.2| ≤ (1 / 2 : ℝ) * (f p.1 ^ 2 + f p.2 ^ 2) := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|f p.1| - |f p.2|), sq_abs (f p.1), sq_abs (f p.2)]
    exact (mul_le_mul_of_nonneg_right hab (hH_nn _)).trans_eq (by ring)
  have hint := hdom.mono' hm_abs (Eventually.of_forall fun p ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hH_nn _))]; exact hpt p)
  refine ⟨hint, (integral_mono hint hdom hpt).trans ?_⟩
  rw [integral_const_mul, integral_add_fn' hsq1_int hsq2_int, hsq1_eq, hsq2_eq]
  have hH_int_nn : 0 ≤ ∫ z, H z := integral_nonneg_of_ae (Eventually.of_forall hH_nn)
  linarith [mul_le_mul_of_nonneg_right hf2_bd hH_int_nn]

private lemma qmp_spaceTime_fst {d : ℕ} (μ_T : Measure ℝ) :
    QuasiMeasurePreserving
      (Prod.map id (Prod.fst : PeriodicTorus d × PeriodicTorus d → _))
      (μ_T.prod volume) (μ_T.prod volume) :=
  (QuasiMeasurePreserving.id _).prodMap Measure.quasiMeasurePreserving_fst

private lemma qmp_spaceTime_snd {d : ℕ} (μ_T : Measure ℝ) :
    QuasiMeasurePreserving
      (Prod.map id (Prod.snd : PeriodicTorus d × PeriodicTorus d → _))
      (μ_T.prod volume) (μ_T.prod volume) :=
  (QuasiMeasurePreserving.id _).prodMap Measure.quasiMeasurePreserving_snd

private lemma spacetime_prod_density_even_kernel_le {d : ℕ} {T γ E₀ : ℝ}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {G : ℕ → Set ℝ} {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)}
    (hT : 0 < T) (hγ : 2 ≤ γ) (hE₀ : 0 ≤ E₀)
    (hlim : ViscousYoungCWeakLimit T γ E₀ ρ u G ν)
    {H : PeriodicTorus d → ℝ} (hH_m : Measurable H) (hH_nn : ∀ z, 0 ≤ H z)
    (hH_symm : ∀ z, H (-z) = H z) (hH_int : Integrable H volume) :
    let μ_P := (volume.restrict (Ioo 0 T)).prod volume
    let M_ρ := (2 * Real.pi) ^ d + (γ - 1) * E₀
    (∀ k, Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * H (q.2.1 - q.2.2)) μ_P ∧
      ∫ q, ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * H (q.2.1 - q.2.2) ∂μ_P ≤
        T * (M_ρ * ∫ z, H z)) ∧
    Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2) * H (q.2.1 - q.2.2)) μ_P ∧
      ∫ q, youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2) * H (q.2.1 - q.2.2) ∂μ_P ≤
        T * (M_ρ * ∫ z, H z) := by
  intro μ_P M_ρ
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_Q : Measure (ℝ × PeriodicTorus d) := μ_T.prod volume
  have hMρ0 : 0 ≤ M_ρ := add_nonneg (by positivity) (mul_nonneg (by linarith) hE₀)
  have hHI_nn : 0 ≤ ∫ z, H z := integral_nonneg_of_ae (Eventually.of_forall hH_nn)
  have hB_nn : 0 ≤ T * (M_ρ * ∫ z, H z) := by positivity
  let qmp1 := qmp_spaceTime_fst (d := d) μ_T
  let qmp2 := qmp_spaceTime_snd (d := d) μ_T
  have hm_H : Measurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦ H (q.2.1 - q.2.2)) :=
    hH_m.comp ((measurable_fst.sub measurable_snd).comp measurable_snd)
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hm_k : AEStronglyMeasurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * H (q.2.1 - q.2.2)) μ_P :=
      continuous_mul.comp_aestronglyMeasurable
        ((continuous_mul.comp_aestronglyMeasurable
          (((hlim.ρ_meas k).comp_quasiMeasurePreserving qmp1).prodMk
            ((hlim.ρ_meas k).comp_quasiMeasurePreserving qmp2))).prodMk
          hm_H.aestronglyMeasurable)
    have hnn_k : ∀ᵐ q ∂μ_P, 0 ≤ ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * H (q.2.1 - q.2.2) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioo)] with q hqt
      exact mul_nonneg (mul_nonneg (hlim.ρ_nonneg k q.1 (Ioo_subset_Icc_self hqt) q.2.1)
        (hlim.ρ_nonneg k q.1 (Ioo_subset_Icc_self hqt) q.2.2)) (hH_nn _)
    have hlint : ∫⁻ q, ‖ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * H (q.2.1 - q.2.2)‖ₑ ∂μ_P ≤
        ENNReal.ofReal (T * (M_ρ * ∫ z, H z)) := by
      rw [lintegral_prod _ hm_k.eNorm]
      calc ∫⁻ t, (∫⁻ p : PeriodicTorus d × PeriodicTorus d,
              ‖ρ k t p.1 * ρ k t p.2 * H (p.1 - p.2)‖ₑ) ∂μ_T
          ≤ ∫⁻ _t, ENNReal.ofReal (M_ρ * ∫ z, H z) ∂μ_T :=
            lintegral_mono_ae ((ae_mem_of_diff_null (hlim.G_null k)).mono fun t htG ↦ by
              obtain ⟨hρm, _, _, _, _, _, hρ2_i, hρ2_b, _, _, _, _, _, _⟩ :=
                hlim.slice_bounds k t htG
              have hnn_t : ∀ x, 0 ≤ ρ k t x :=
                fun x ↦ hlim.ρ_nonneg k t (Ioo_subset_Icc_self (hlim.G_sub k htG)) x
              obtain ⟨hp_i, hp_b⟩ := integral_prod_abs_mul_even_kernel_le hρm hρ2_i hρ2_b
                hH_m hH_nn hH_symm hH_int
              have heq_p : ∀ p : PeriodicTorus d × PeriodicTorus d,
                  ρ k t p.1 * ρ k t p.2 * H (p.1 - p.2) =
                    |ρ k t p.1 * ρ k t p.2| * H (p.1 - p.2) := fun p ↦ by
                rw [abs_of_nonneg (mul_nonneg (hnn_t p.1) (hnn_t p.2))]
              simp_rw [heq_p]
              have h1 : ∫⁻ p : PeriodicTorus d × PeriodicTorus d,
                  ‖|ρ k t p.1 * ρ k t p.2| * H (p.1 - p.2)‖ₑ =
                  ENNReal.ofReal (∫ p : PeriodicTorus d × PeriodicTorus d,
                    |ρ k t p.1 * ρ k t p.2| * H (p.1 - p.2)) := by
                have hi := (ofReal_integral_eq_lintegral_ofReal hp_i
                  (Eventually.of_forall fun (p : PeriodicTorus d × PeriodicTorus d) ↦
                    mul_nonneg (abs_nonneg _) (hH_nn (p.1 - p.2)))).symm
                exact (lintegral_congr fun (p : PeriodicTorus d × PeriodicTorus d) ↦
                  Real.eNorm_eq_ofReal (mul_nonneg (abs_nonneg _) (hH_nn (p.1 - p.2)))).trans hi
              rw [h1]; exact ENNReal.ofReal_le_ofReal hp_b)
        _ = ENNReal.ofReal (T * (M_ρ * ∫ z, H z)) := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
              ← ENNReal.ofReal_mul (mul_nonneg hMρ0 hHI_nn), mul_comm]
    have hint : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * H (q.2.1 - q.2.2)) μ_P :=
      ⟨hm_k, hlint.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hint, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hB_nn, ofReal_integral_eq_lintegral_ofReal hint hnn_k]
    exact (lintegral_congr_ae (hnn_k.mono fun q hq ↦ (Real.eNorm_eq_ofReal hq).symm)).trans_le hlint
  · have hmom_lim := young_slice_moments_of_energy hγ hE₀ hlim.young_ν hlim.energy_bdd_slice
    have hsm_yp : StronglyMeasurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2)) := by
      rw [binaryTensorYoungMeasure_def]
      exact hlim.young_ν.fiberBinaryTensorMeasure.stronglyMeasurable_youngPairing
        (((continuous_stateDensity d).comp continuous_fst).mul
          ((continuous_stateDensity d).comp continuous_snd)).stronglyMeasurable
    have hm_l : StronglyMeasurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2) * H (q.2.1 - q.2.2)) :=
      continuous_mul.comp_stronglyMeasurable (hsm_yp.prodMk hm_H.stronglyMeasurable)
    have hsm_yd : StronglyMeasurable (fun r : ℝ × PeriodicTorus d ↦ youngDensity (ν r)) := by
      have hp : StronglyMeasurable (fun p : (ℝ × PeriodicTorus d) × StateSpace d ↦
          stateDensity p.2) := ((continuous_stateDensity d).comp continuous_snd).stronglyMeasurable
      have h := hp.integral_kernel_prod_right' (κ := hlim.young_ν.toKernel)
      have heq : (fun r : ℝ × PeriodicTorus d ↦ ∫ y, stateDensity y ∂(hlim.young_ν.toKernel r)) =
          fun r ↦ youngDensity (ν r) :=
        funext fun r ↦ by rw [IsYoungMeasure.toKernel_apply, youngDensity_def, youngPairing_apply]
      rwa [heq] at h
    have hfac : ∀ q : ℝ × PeriodicTorus d × PeriodicTorus d,
        youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2) =
          youngDensity (ν (q.1, q.2.1)) * youngDensity (ν (q.1, q.2.2)) := fun q ↦ by
      rw [binaryTensorYoungMeasure_def,
        youngPairing_fiberBinaryTensorMeasure_mul hlim.young_ν q.1 q.2.1 q.2.2,
        youngDensity_def, youngDensity_def]
    have hnn_yd : ∀ r : ℝ × PeriodicTorus d, 0 ≤ youngDensity (ν r) := fun r ↦ by
      rw [youngDensity_def, youngPairing_apply]
      exact integral_nonneg_of_ae (Eventually.of_forall stateDensity_nonneg)
    have hnn_l : ∀ q : ℝ × PeriodicTorus d × PeriodicTorus d,
        0 ≤ youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2) * H (q.2.1 - q.2.2) := fun q ↦ by
      rw [hfac q]
      exact mul_nonneg (mul_nonneg (hnn_yd _) (hnn_yd _)) (hH_nn _)
    have hlint : ∫⁻ q, ‖youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2) * H (q.2.1 - q.2.2)‖ₑ ∂μ_P ≤
        ENNReal.ofReal (T * (M_ρ * ∫ z, H z)) := by
      rw [lintegral_prod _ hm_l.aestronglyMeasurable.eNorm]
      calc ∫⁻ t, (∫⁻ p : PeriodicTorus d × PeriodicTorus d,
              ‖youngPairing (binaryTensorYoungMeasure ν (t, p))
                (fun w ↦ stateDensity w.1 * stateDensity w.2) * H (p.1 - p.2)‖ₑ) ∂μ_T
          ≤ ∫⁻ _t, ENNReal.ofReal (M_ρ * ∫ z, H z) ∂μ_T :=
            lintegral_mono_ae (hmom_lim.mono fun t ht ↦ by
              have hρ2_i := ht.2.2.1; have hρ2_b := ht.2.2.2.1
              have hρ_m : AEStronglyMeasurable (fun x ↦ youngDensity (ν (t, x))) volume :=
                (hsm_yd.comp_measurable ((measurable_const (a := t)).prodMk
                  measurable_id)).aestronglyMeasurable
              obtain ⟨hp_i, hp_b⟩ := integral_prod_abs_mul_even_kernel_le hρ_m hρ2_i hρ2_b
                hH_m hH_nn hH_symm hH_int
              have heq_p : ∀ p : PeriodicTorus d × PeriodicTorus d,
                  youngPairing (binaryTensorYoungMeasure ν (t, p))
                    (fun w ↦ stateDensity w.1 * stateDensity w.2) * H (p.1 - p.2) =
                  |youngDensity (ν (t, p.1)) * youngDensity (ν (t, p.2))| * H (p.1 - p.2) :=
                fun p ↦ by
                  rw [hfac (t, p), abs_of_nonneg (mul_nonneg (hnn_yd _) (hnn_yd _))]
              simp_rw [heq_p]
              have h1 : ∫⁻ p : PeriodicTorus d × PeriodicTorus d,
                  ‖|youngDensity (ν (t, p.1)) * youngDensity (ν (t, p.2))| * H (p.1 - p.2)‖ₑ =
                  ENNReal.ofReal (∫ p : PeriodicTorus d × PeriodicTorus d,
                    |youngDensity (ν (t, p.1)) * youngDensity (ν (t, p.2))| * H (p.1 - p.2)) := by
                have hi := (ofReal_integral_eq_lintegral_ofReal hp_i
                  (Eventually.of_forall fun (p : PeriodicTorus d × PeriodicTorus d) ↦
                    mul_nonneg (abs_nonneg _) (hH_nn (p.1 - p.2)))).symm
                exact (lintegral_congr fun (p : PeriodicTorus d × PeriodicTorus d) ↦
                  Real.eNorm_eq_ofReal (mul_nonneg (abs_nonneg _) (hH_nn (p.1 - p.2)))).trans hi
              rw [h1]; exact ENNReal.ofReal_le_ofReal hp_b)
        _ = ENNReal.ofReal (T * (M_ρ * ∫ z, H z)) := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
              ← ENNReal.ofReal_mul (mul_nonneg hMρ0 hHI_nn), mul_comm]
    have hint : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2) * H (q.2.1 - q.2.2)) μ_P :=
      ⟨hm_l.aestronglyMeasurable, hlint.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hint, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hB_nn,
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn_l)]
    simpa only [Real.eNorm_eq_ofReal (hnn_l _)] using hlint

/-! ### 2. Quadratic Lipschitz kernel limit (`\eqref{today10}`–`\eqref{today14}`) -/

/-- Convergence and space-time integrability of the quadratic Lipschitz kernel pairing
$\varrho_k(t, x)\varrho_k(t, y)\|\mathbf{U}(t, x) - \mathbf{U}(t, y)\|^2 \kappa_\lambda(x - y)$
for `IsC1SpaceTime` fields $\mathbf{U}$ across all $\lambda \in (0, 1)$. -/
theorem tendsto_nonlocal_density_norm_sub_sq {d : ℕ} [NeZero d] {T lam γ E₀ B : ℝ}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {G : ℕ → Set ℝ} {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)}
    (hT : 0 < T) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hγ : 2 ≤ γ) (hE₀ : 0 ≤ E₀)
    (hlim : ViscousYoungCWeakLimit T γ E₀ ρ u G ν)
    {η : ℝ → ℝ} (hη_m : Measurable η) (hη_bd : ∀ t, |η t| ≤ B)
    {U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hU : IsC1SpaceTime T U) :
    (∀ k, IntegrableOn (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2)) (Ioo 0 T ×ˢ univ) volume) ∧
    IntegrableOn (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2) *
        periodicFracKernel lam (q.2.1 - q.2.2)) (Ioo 0 T ×ˢ univ) volume ∧
    Tendsto (fun k ↦ ∫ t in Ioo 0 T, η t *
      ∫ p : PeriodicTorus d × PeriodicTorus d,
        ρ k t p.1 * ρ k t p.2 * ‖U t p.1 - U t p.2‖ ^ 2 *
          periodicFracKernel lam (p.1 - p.2)) atTop
      (𝓝 (∫ t in Ioo 0 T, η t *
        ∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p))
            (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2))) := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_Q : Measure (ℝ × PeriodicTorus d) := μ_T.prod volume
  let μ_P : Measure (ℝ × PeriodicTorus d × PeriodicTorus d) := μ_T.prod volume
  set M_ρ : ℝ := (2 * Real.pi) ^ d + (γ - 1) * E₀
  have hγ1 : 0 ≤ γ - 1 := by linarith
  have hMρ0 : 0 ≤ M_ρ := by positivity
  let B' : ℝ := max B 0 + 1
  have hB'_pos : 0 < B' := by positivity
  have hη_le : ∀ t, |η t| ≤ B' := fun t ↦ (hη_bd t).trans ((le_max_left _ _).trans (by linarith))
  obtain ⟨L, hL0, hLip⟩ := exists_lipschitz_of_isC1SpaceTime hU hT.le
  let qmp1 := qmp_spaceTime_fst (d := d) μ_T
  let qmp2 := qmp_spaceTime_snd (d := d) μ_T
  have hU_mQ : AEStronglyMeasurable (uncurry U) μ_Q := by
    have hc : ContinuousOn (uncurry U) (Ioo 0 T ×ˢ (univ : Set (PeriodicTorus d))) :=
      hU.continuousOn.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hm := hc.aestronglyMeasurable (μ := volume) (measurableSet_Ioo.prod MeasurableSet.univ)
    rwa [volume_restrict_Ioo_prod_univ] at hm
  have hUdiff_m : AEStronglyMeasurable
      (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦ U q.1 q.2.1 - U q.1 q.2.2) μ_P :=
    (hU_mQ.comp_quasiMeasurePreserving qmp1).sub (hU_mQ.comp_quasiMeasurePreserving qmp2)
  let H₀ : PeriodicTorus d → ℝ := fun z ↦ ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z
  have hH₀_m : Measurable H₀ :=
    (measurable_torusCenteredRep.norm.pow_const 2).mul (measurable_periodicFracKernel lam)
  have hH₀_nn : ∀ z, 0 ≤ H₀ z := fun z ↦ mul_nonneg (sq_nonneg _) (periodicFracKernel_nonneg lam z)
  have hH₀_symm : ∀ z, H₀ (-z) = H₀ z := fun z ↦ by
    dsimp only [H₀]; rw [norm_torusCenteredRep_neg, periodicFracKernel_neg]
  have hH₀_int : Integrable H₀ volume := integrable_norm_sq_mul_periodicFracKernel hlam0 hlam1
  obtain ⟨hdom_k, hdom_l⟩ := spacetime_prod_density_even_kernel_le hT hγ hE₀ hlim
    hH₀_m hH₀_nn hH₀_symm hH₀_int
  have hyp_pull : ∀ q : ℝ × PeriodicTorus d × PeriodicTorus d,
      youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2) =
      youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2) * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 :=
    fun q ↦ by rw [youngPairing_apply, youngPairing_apply, integral_mul_const]
  have hsm_s12 : StronglyMeasurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2)) := by
    rw [binaryTensorYoungMeasure_def]
    exact hlim.young_ν.fiberBinaryTensorMeasure.stronglyMeasurable_youngPairing
      (((continuous_stateDensity d).comp continuous_fst).mul
        ((continuous_stateDensity d).comp continuous_snd)).stronglyMeasurable
  have hm_κ : Measurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      periodicFracKernel lam (q.2.1 - q.2.2)) :=
    (measurable_periodicFracKernel lam).comp
      ((measurable_fst.sub measurable_snd).comp measurable_snd)
  have hnn_s12 : ∀ q : ℝ × PeriodicTorus d × PeriodicTorus d,
      0 ≤ youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2) := fun q ↦ by
    rw [youngPairing_apply]
    exact integral_nonneg_of_ae (Eventually.of_forall fun w ↦
      mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2))
  have hgk_int : ∀ k, Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2)) μ_P := fun k ↦ by
    have hm : AEStronglyMeasurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
          periodicFracKernel lam (q.2.1 - q.2.2)) μ_P :=
      (continuous_mul.comp_aestronglyMeasurable
        ((continuous_mul.comp_aestronglyMeasurable
          ((continuous_mul.comp_aestronglyMeasurable
            (((hlim.ρ_meas k).comp_quasiMeasurePreserving qmp1).prodMk
              ((hlim.ρ_meas k).comp_quasiMeasurePreserving qmp2))).prodMk
            (hUdiff_m.norm.pow 2))).prodMk hm_κ.aestronglyMeasurable)).congr
        (Eventually.of_forall fun _ ↦ rfl)
    refine ((hdom_k k).1.const_mul (L ^ 2)).mono' hm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioo)] with q hqt
    have hnn := mul_nonneg (mul_nonneg (mul_nonneg
      (hlim.ρ_nonneg k q.1 (Ioo_subset_Icc_self hqt) q.2.1)
      (hlim.ρ_nonneg k q.1 (Ioo_subset_Icc_self hqt) q.2.2))
      (sq_nonneg ‖U q.1 q.2.1 - U q.1 q.2.2‖))
      (periodicFracKernel_nonneg lam (q.2.1 - q.2.2))
    rw [Real.norm_of_nonneg hnn]
    have hU_sq : ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 ≤
        L ^ 2 * ‖torusCenteredRep (q.2.1 - q.2.2)‖ ^ 2 := by
      have h1 := hLip q.1 (Ioo_subset_Icc_self hqt) q.2.1 q.2.2
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hU_sq (mul_nonneg
        (hlim.ρ_nonneg k q.1 (Ioo_subset_Icc_self hqt) q.2.1)
        (hlim.ρ_nonneg k q.1 (Ioo_subset_Icc_self hqt) q.2.2)))
      (periodicFracKernel_nonneg lam _)).trans_eq (by dsimp only [H₀]; ring)
  have hgl_int : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2) *
        periodicFracKernel lam (q.2.1 - q.2.2)) μ_P := by
    have hm : AEStronglyMeasurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2) *
          periodicFracKernel lam (q.2.1 - q.2.2)) μ_P :=
      (continuous_mul.comp_aestronglyMeasurable
        ((continuous_mul.comp_aestronglyMeasurable
          (hsm_s12.aestronglyMeasurable.prodMk (hUdiff_m.norm.pow 2))).prodMk
          hm_κ.aestronglyMeasurable)).congr
        (Eventually.of_forall fun q ↦ by dsimp only [Pi.pow_apply]; rw [hyp_pull q])
    refine (hdom_l.1.const_mul (L ^ 2)).mono' hm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioo)] with q hqt
    rw [hyp_pull q, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hnn_s12 q) (sq_nonneg _))
      (periodicFracKernel_nonneg lam _))]
    have hU_sq : ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 ≤ L ^ 2 * ‖torusCenteredRep (q.2.1 - q.2.2)‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hLip q.1 (Ioo_subset_Icc_self hqt) q.2.1 q.2.2) 2
        ).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU_sq (hnn_s12 q))
      (periodicFracKernel_nonneg lam _)).trans_eq (by dsimp only [H₀]; ring)
  refine ⟨fun k ↦ by rw [IntegrableOn, volume_restrict_Ioo_prod_univ]; exact hgk_int k,
    by rw [IntegrableOn, volume_restrict_Ioo_prod_univ]; exact hgl_int, ?_⟩
  have hηgk_int : ∀ k, Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2))) μ_P := fun k ↦
    (hgk_int k).bdd_mul (c := B') (hη_m.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hη_le q.1)
  have hηgl_int : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2) *
        periodicFracKernel lam (q.2.1 - q.2.2))) μ_P :=
    hgl_int.bdd_mul (c := B') (hη_m.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hη_le q.1)
  have hlhs_fub : ∀ k, (∫ t in Ioo 0 T, η t *
      ∫ p : PeriodicTorus d × PeriodicTorus d,
        ρ k t p.1 * ρ k t p.2 * ‖U t p.1 - U t p.2‖ ^ 2 *
          periodicFracKernel lam (p.1 - p.2)) =
      ∫ q, η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2)) ∂μ_P := fun k ↦ by
    rw [integral_prod _ (hηgk_int k)]
    exact (integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only; rw [integral_const_mul])).symm
  have hrhs_fub : (∫ t in Ioo 0 T, η t *
      ∫ p : PeriodicTorus d × PeriodicTorus d,
        youngPairing (binaryTensorYoungMeasure ν (t, p))
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖U t p.1 - U t p.2‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2)) =
      ∫ q, η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2) *
        periodicFracKernel lam (q.2.1 - q.2.2)) ∂μ_P := by
    rw [integral_prod _ hηgl_int]
    exact (integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only; rw [integral_const_mul])).symm
  rw [hrhs_fub]
  refine (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_).congr fun k ↦ (hlhs_fub k).symm
  let C_near : ℝ := B' * L ^ 2 * T * M_ρ + 1
  have hCn_pos : 0 < C_near := by positivity
  have htail0 := tendsto_setIntegral_norm_sq_mul_periodicFracKernel_zero (d := d) hlam0 hlam1
  obtain ⟨δ₀, hδ₀, hδ₀_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp htail0
    ((ε / 3) / C_near) (div_pos (by positivity) hCn_pos)
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀
  have hδ_lt := hδ₀_lt (mem_Ioi.mpr hδ_pos)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact half_lt_self hδ₀)
  let E_near : Set (PeriodicTorus d) := {z | ‖torusCenteredRep z‖ < δ}
  let E_far : Set (PeriodicTorus d) := {z | δ ≤ ‖torusCenteredRep z‖}
  have hEn_m : MeasurableSet E_near :=
    measurableSet_lt measurable_torusCenteredRep.norm measurable_const
  have hEf_m : MeasurableSet E_far :=
    measurableSet_le measurable_const measurable_torusCenteredRep.norm
  let H_δ : PeriodicTorus d → ℝ := E_near.indicator H₀
  have hHδ_m : Measurable H_δ := hH₀_m.indicator hEn_m
  have hHδ_nn : ∀ z, 0 ≤ H_δ z := fun z ↦ indicator_nonneg (fun _ _ ↦ hH₀_nn _) z
  have hHδ_symm : ∀ z, H_δ (-z) = H_δ z := fun z ↦ by
    change (if ‖torusCenteredRep (-z)‖ < δ then H₀ (-z) else 0) =
      if ‖torusCenteredRep z‖ < δ then H₀ z else 0
    rw [norm_torusCenteredRep_neg, hH₀_symm]
  have hHδ_int : Integrable H_δ volume := hH₀_int.indicator hEn_m
  have hHδ_val : ∫ z, H_δ z < (ε / 3) / C_near := by
    dsimp only [H_δ]; rw [integral_indicator hEn_m]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (integral_nonneg_of_ae (Eventually.of_forall fun z ↦ hH₀_nn z))] at hδ_lt
    exact hδ_lt
  obtain ⟨hnear_k, hnear_l⟩ := spacetime_prod_density_even_kernel_le hT hγ hE₀ hlim
    hHδ_m hHδ_nn hHδ_symm hHδ_int
  -- Far-diagonal convergence via `tendsto_integral_prod_density_density`
  obtain ⟨C_δ, hCδ0, hCδ⟩ := exists_periodicFracKernel_le_of_le_norm (d := d) hlam0 hδ_pos
  let W_far : ℝ × PeriodicTorus d × PeriodicTorus d → ℝ := fun q ↦
    η q.1 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
      E_far.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)
  have hW_far_m : AEStronglyMeasurable W_far μ_P :=
    continuous_mul.comp_aestronglyMeasurable
      ((continuous_mul.comp_aestronglyMeasurable
        ((hη_m.comp measurable_fst).aestronglyMeasurable.prodMk (hUdiff_m.norm.pow 2))).prodMk
        (((measurable_periodicFracKernel lam).indicator hEf_m).comp
          ((measurable_fst.sub measurable_snd).comp measurable_snd)).aestronglyMeasurable)
  have hW_far_bd : ∀ᵐ q ∂μ_P, |W_far q| ≤
      B' * (L * (Real.sqrt d * Real.pi)) ^ 2 * C_δ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioo)] with q hqt
    dsimp only [W_far]; rw [abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg ‖U q.1 q.2.1 - U q.1 q.2.2‖),
      abs_of_nonneg (indicator_nonneg (fun _ _ ↦ periodicFracKernel_nonneg lam _) _)]
    have hU_bd : ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 ≤ (L * (Real.sqrt d * Real.pi)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        ((hLip q.1 (Ioo_subset_Icc_self hqt) q.2.1 q.2.2).trans
          (mul_le_mul_of_nonneg_left (norm_torusCenteredRep_le _) hL0)) 2
    have hκ_bd : E_far.indicator (periodicFracKernel lam) (q.2.1 - q.2.2) ≤ C_δ := by
      by_cases hz : q.2.1 - q.2.2 ∈ E_far
      · rw [indicator_of_mem hz]; exact hCδ _ hz
      · rw [indicator_of_notMem hz]; exact hCδ0
    exact mul_le_mul (mul_le_mul (hη_le q.1) hU_bd (sq_nonneg _) hB'_pos.le) hκ_bd
      (indicator_nonneg (fun _ _ ↦ periodicFracKernel_nonneg lam _) _) (by positivity)
  have hfar_tend := tendsto_integral_prod_density_density hT hγ hE₀ hlim hW_far_m
    ⟨B' * (L * (Real.sqrt d * Real.pi)) ^ 2 * C_δ, hW_far_bd⟩
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hfar_tend (ε / 3) (by positivity)
  refine ⟨K₀, fun k hk ↦ ?_⟩
  -- Split both integrals into `E_near` and `E_far`
  have hsplit : ∀ (s12 : ℝ) (q : ℝ × PeriodicTorus d × PeriodicTorus d),
      η q.1 * (s12 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 * periodicFracKernel lam (q.2.1 - q.2.2)) =
      η q.1 * (s12 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
        E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) +
      W_far q * s12 := fun s12 q ↦ by
    dsimp only [W_far, E_near, E_far]
    by_cases hz : δ ≤ ‖torusCenteredRep (q.2.1 - q.2.2)‖
    · rw [indicator_of_notMem (show ¬‖torusCenteredRep (q.2.1 - q.2.2)‖ < δ from not_lt.mpr hz),
        indicator_of_mem hz]; ring
    · rw [indicator_of_mem (show ‖torusCenteredRep (q.2.1 - q.2.2)‖ < δ from lt_of_not_ge hz),
        indicator_of_notMem hz]; ring
  have hfar_k_int : Integrable (fun q ↦ W_far q * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2)) μ_P := by
    have hρ12_int := (spacetime_prod_density_even_kernel_le hT hγ hE₀ hlim
      measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ rfl) (integrable_const (1 : ℝ))).1 k |>.1
    exact (hρ12_int.congr (Eventually.of_forall fun _ ↦ mul_one _)).bdd_mul hW_far_m
      (hW_far_bd.mono fun _ h ↦ by rwa [Real.norm_eq_abs])
  have hfar_l_int : Integrable (fun q ↦ W_far q *
      youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2)) μ_P := by
    have hs12_int := (spacetime_prod_density_even_kernel_le hT hγ hE₀ hlim
      measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ rfl) (integrable_const (1 : ℝ))).2.1
    exact (hs12_int.congr (Eventually.of_forall fun _ ↦ mul_one _)).bdd_mul hW_far_m
      (hW_far_bd.mono fun _ h ↦ by rwa [Real.norm_eq_abs])
  have hnk_int : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
        E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2))) μ_P :=
    (int_sub_fn (hηgk_int k) hfar_k_int).congr (Eventually.of_forall fun q ↦ by
      dsimp only; rw [hsplit (ρ k q.1 q.2.1 * ρ k q.1 q.2.2) q]; ring)
  have hnl_near_int : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2) * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
        E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2))) μ_P :=
    (int_sub_fn hηgl_int hfar_l_int).congr (Eventually.of_forall fun q ↦ by
      dsimp only; rw [hyp_pull q, hsplit _ q]; ring)
  have hnk_bd : |∫ q, η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
      ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
        E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) ∂μ_P| < ε / 3 := by
    have hpt : ∀ᵐ q ∂μ_P, ‖η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
        ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
          E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2))‖ ≤
        (B' * L ^ 2) * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * H_δ (q.2.1 - q.2.2)) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioo)] with q hqt
      rw [Real.norm_eq_abs, abs_mul]
      have hρ_nn := mul_nonneg (hlim.ρ_nonneg k q.1 (Ioo_subset_Icc_self hqt) q.2.1)
        (hlim.ρ_nonneg k q.1 (Ioo_subset_Icc_self hqt) q.2.2)
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hρ_nn (sq_nonneg _))
        (indicator_nonneg (fun _ _ ↦ periodicFracKernel_nonneg lam _) _))]
      have hU_sq : ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
          E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2) ≤
          L ^ 2 * H_δ (q.2.1 - q.2.2) := by
        by_cases hz : q.2.1 - q.2.2 ∈ E_near
        · dsimp only [H_δ, H₀]; rw [indicator_of_mem hz, indicator_of_mem hz]
          have h1 : ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 ≤
              L ^ 2 * ‖torusCenteredRep (q.2.1 - q.2.2)‖ ^ 2 :=
            (pow_le_pow_left₀ (norm_nonneg _)
              (hLip q.1 (Ioo_subset_Icc_self hqt) q.2.1 q.2.2) 2).trans_eq (by ring)
          exact (mul_le_mul_of_nonneg_right h1 (periodicFracKernel_nonneg lam _)).trans_eq (by ring)
        · dsimp only [H_δ]; rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero, mul_zero]
      have hprod_le : ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
          E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2) ≤
          L ^ 2 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * H_δ (q.2.1 - q.2.2)) := by
        rw [mul_assoc (ρ k q.1 q.2.1 * ρ k q.1 q.2.2)]
        exact (mul_le_mul_of_nonneg_left hU_sq hρ_nn).trans_eq (by ring)
      exact (mul_le_mul (hη_le q.1) hprod_le
        (mul_nonneg (mul_nonneg hρ_nn (sq_nonneg _))
          (indicator_nonneg (fun _ _ ↦ periodicFracKernel_nonneg lam _) _))
        hB'_pos.le).trans_eq (by ring)
    calc |∫ q, η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
            E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) ∂μ_P|
        ≤ ∫ q, ‖η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
            E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2))‖ ∂μ_P :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ (B' * L ^ 2) * ∫ q, ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * H_δ (q.2.1 - q.2.2) ∂μ_P := by
          rw [← integral_const_mul]
          exact integral_mono_ae hnk_int.norm ((hnear_k k).1.const_mul _) hpt
      _ ≤ (B' * L ^ 2) * (T * (M_ρ * ∫ z, H_δ z)) :=
          mul_le_mul_of_nonneg_left (hnear_k k).2 (by positivity)
      _ ≤ C_near * ∫ z, H_δ z := by
          have hHI : 0 ≤ ∫ z, H_δ z := integral_nonneg_of_ae (Eventually.of_forall hHδ_nn)
          dsimp only [C_near]; linarith
      _ < ε / 3 := by
          have := mul_lt_mul_of_pos_left hHδ_val hCn_pos
          rwa [mul_div_cancel₀ _ hCn_pos.ne'] at this
  have hnl_bd' : |∫ q, η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
      (fun w ↦ stateDensity w.1 * stateDensity w.2) * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
        E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) ∂μ_P| < ε / 3 := by
    have hpt : ∀ᵐ q ∂μ_P, ‖η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2) * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
          E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2))‖ ≤
        (B' * L ^ 2) * (youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2) * H_δ (q.2.1 - q.2.2)) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioo)] with q hqt
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg
        (mul_nonneg (hnn_s12 q) (sq_nonneg _))
        (indicator_nonneg (fun _ _ ↦ periodicFracKernel_nonneg lam _) _))]
      have hU_sq : ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
          E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2) ≤
          L ^ 2 * H_δ (q.2.1 - q.2.2) := by
        by_cases hz : q.2.1 - q.2.2 ∈ E_near
        · dsimp only [H_δ, H₀]; rw [indicator_of_mem hz, indicator_of_mem hz]
          have h1 : ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 ≤
              L ^ 2 * ‖torusCenteredRep (q.2.1 - q.2.2)‖ ^ 2 :=
            (pow_le_pow_left₀ (norm_nonneg _)
              (hLip q.1 (Ioo_subset_Icc_self hqt) q.2.1 q.2.2) 2).trans_eq (by ring)
          exact (mul_le_mul_of_nonneg_right h1 (periodicFracKernel_nonneg lam _)).trans_eq (by ring)
        · dsimp only [H_δ]; rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero, mul_zero]
      have hprod_le : youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2) * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
          E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2) ≤
          L ^ 2 * (youngPairing (binaryTensorYoungMeasure ν q)
            (fun w ↦ stateDensity w.1 * stateDensity w.2) * H_δ (q.2.1 - q.2.2)) := by
        rw [mul_assoc (youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2))]
        exact (mul_le_mul_of_nonneg_left hU_sq (hnn_s12 q)).trans_eq (by ring)
      exact (mul_le_mul (hη_le q.1) hprod_le
        (mul_nonneg (mul_nonneg (hnn_s12 q) (sq_nonneg _))
          (indicator_nonneg (fun _ _ ↦ periodicFracKernel_nonneg lam _) _))
        hB'_pos.le).trans_eq (by ring)
    calc |∫ q, η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
            (fun w ↦ stateDensity w.1 * stateDensity w.2) * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
            E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) ∂μ_P|
        ≤ ∫ q, ‖η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
            (fun w ↦ stateDensity w.1 * stateDensity w.2) * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
            E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2))‖ ∂μ_P :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ (B' * L ^ 2) * ∫ q, youngPairing (binaryTensorYoungMeasure ν q)
            (fun w ↦ stateDensity w.1 * stateDensity w.2) * H_δ (q.2.1 - q.2.2) ∂μ_P := by
          rw [← integral_const_mul]
          exact integral_mono_ae hnl_near_int.norm (hnear_l.1.const_mul _) hpt
      _ ≤ (B' * L ^ 2) * (T * (M_ρ * ∫ z, H_δ z)) :=
          mul_le_mul_of_nonneg_left hnear_l.2 (by positivity)
      _ ≤ C_near * ∫ z, H_δ z := by
          have hHI : 0 ≤ ∫ z, H_δ z := integral_nonneg_of_ae (Eventually.of_forall hHδ_nn)
          dsimp only [C_near]; linarith
      _ < ε / 3 := by
          have := mul_lt_mul_of_pos_left hHδ_val hCn_pos
          rwa [mul_div_cancel₀ _ hCn_pos.ne'] at this
  have hId_k : ∫ q, η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
      periodicFracKernel lam (q.2.1 - q.2.2)) ∂μ_P =
      (∫ q, η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
        E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) ∂μ_P) +
      ∫ q, W_far q * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2) ∂μ_P := by
    rw [← integral_add_fn' hnk_int hfar_k_int]
    exact integral_congr_ae (Eventually.of_forall fun q ↦ hsplit _ q)
  have hId_l : ∫ q, η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
      (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2) *
      periodicFracKernel lam (q.2.1 - q.2.2)) ∂μ_P =
      (∫ q, η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2) * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
        E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) ∂μ_P) +
      ∫ q, W_far q * youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2) ∂μ_P := by
    rw [← integral_add_fn' hnl_near_int hfar_l_int]
    exact integral_congr_ae (Eventually.of_forall fun q ↦ by
      dsimp only; rw [hyp_pull q, hsplit _ q])
  have hfar_k := hK₀ k hk
  rw [Real.dist_eq] at hfar_k ⊢
  rw [hId_k, hId_l]
  let a₁ := ∫ q, η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
    E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) ∂μ_P
  let a₂ := ∫ q, η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
    (fun w ↦ stateDensity w.1 * stateDensity w.2) * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 *
    E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) ∂μ_P
  let b₁ := ∫ q, W_far q * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2) ∂μ_P
  let b₂ := ∫ q, W_far q * youngPairing (binaryTensorYoungMeasure ν q)
    (fun w ↦ stateDensity w.1 * stateDensity w.2) ∂μ_P
  have htri1 := abs_add_le (a₁ - a₂) (b₁ - b₂)
  have htri2 := abs_sub_le a₁ 0 a₂
  rw [sub_zero, zero_sub, abs_neg] at htri2
  change |(a₁ + b₁) - (a₂ + b₂)| < ε
  rw [show (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) by ring]
  linarith [ (show |a₁| < ε / 3 from hnk_bd), (show |a₂| < ε / 3 from hnl_bd'),
    (show |b₁ - b₂| < ε / 3 from hfar_k) ]

/-! ### 3. Nonlocal alignment momentum limit (`\eqref{today7}`–`\eqref{today15}`) -/

/-- Convergence and space-time integrability of the singular nonlocal alignment momentum pairing
$\varrho_k(t, x)\varrho_k(t, y)\langle \mathbf{u}_k(t, x) - \mathbf{u}_k(t, y),
\varphi(t, x) - \varphi(t, y)\rangle \kappa_\lambda(x - y)$ for `IsC1SpaceTime` test fields
$\varphi$ across all $\lambda \in (0, 1)$. -/
theorem tendsto_nonlocal_momentum_limit {d : ℕ} [NeZero d] {T lam γ E₀ B : ℝ}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {G : ℕ → Set ℝ} {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)}
    (hT : 0 < T) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hγ : 2 ≤ γ) (hE₀ : 0 ≤ E₀)
    (hlim : ViscousYoungCWeakLimit T γ E₀ ρ u G ν)
    (hnl_int : ∀ k, IntegrableOn (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2)) (Ioo 0 T ×ˢ univ) volume)
    (hnl_bd : ∀ k, (1 / 2 : ℝ) * ∫ q : ℝ × PeriodicTorus d × PeriodicTorus d in Ioo 0 T ×ˢ univ,
      ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2) ≤ E₀)
    {η : ℝ → ℝ} (hη_m : Measurable η) (hη_bd : ∀ t, |η t| ≤ B)
    {φ : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hφ : IsC1SpaceTime T φ) :
    (∀ k, IntegrableOn (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ⟪u k q.1 q.2.1 - u k q.1 q.2.2,
        φ q.1 q.2.1 - φ q.1 q.2.2⟫ * periodicFracKernel lam (q.2.1 - q.2.2))
      (Ioo 0 T ×ˢ univ) volume) ∧
    IntegrableOn (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫) *
        periodicFracKernel lam (q.2.1 - q.2.2)) (Ioo 0 T ×ˢ univ) volume ∧
    Tendsto (fun k ↦ ∫ t in Ioo 0 T, η t *
      ∫ p : PeriodicTorus d × PeriodicTorus d,
        ρ k t p.1 * ρ k t p.2 * ⟪u k t p.1 - u k t p.2, φ t p.1 - φ t p.2⟫ *
          periodicFracKernel lam (p.1 - p.2)) atTop
      (𝓝 (∫ t in Ioo 0 T, η t *
        ∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p))
            (fun w ↦ stateDensity w.1 * stateDensity w.2 *
              ⟪stateVel w.1 - stateVel w.2, φ t p.1 - φ t p.2⟫) *
            periodicFracKernel lam (p.1 - p.2))) := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_Q : Measure (ℝ × PeriodicTorus d) := μ_T.prod volume
  let μ_P : Measure (ℝ × PeriodicTorus d × PeriodicTorus d) := μ_T.prod volume
  set M_ρ : ℝ := (2 * Real.pi) ^ d + (γ - 1) * E₀
  have hγ1 : 0 ≤ γ - 1 := by linarith
  have hMρ0 : 0 ≤ M_ρ := by positivity
  let B' : ℝ := max B 0 + 1
  have hB'_pos : 0 < B' := by positivity
  have hη_le : ∀ t, |η t| ≤ B' := fun t ↦ (hη_bd t).trans ((le_max_left _ _).trans (by linarith))
  obtain ⟨L, hL0, hLip⟩ := exists_lipschitz_of_isC1SpaceTime hφ hT.le
  obtain ⟨hnl_lim_on, hnl_lim_bd⟩ := nonlocal_dissipation_limit_integrable hT hlam0 hlam1 hγ hE₀
    hlim hnl_int hnl_bd
  have hnl_k_P : ∀ k, Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2)) μ_P ∧
      ∫ q, ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2) ∂μ_P ≤ 2 * E₀ := fun k ↦ by
    have hi := hnl_int k; rw [IntegrableOn, volume_restrict_Ioo_prod_univ] at hi
    have hb := hnl_bd k; rw [volume_restrict_Ioo_prod_univ] at hb
    exact ⟨hi, by linarith⟩
  have hnl_l_P : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        periodicFracKernel lam (q.2.1 - q.2.2)) μ_P ∧
      ∫ q, youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        periodicFracKernel lam (q.2.1 - q.2.2) ∂μ_P ≤ 2 * E₀ := by
    have hi := hnl_lim_on; rw [IntegrableOn, volume_restrict_Ioo_prod_univ] at hi
    have hb := hnl_lim_bd; rw [volume_restrict_Ioo_prod_univ] at hb
    exact ⟨hi, by linarith⟩
  let qmp1 := qmp_spaceTime_fst (d := d) μ_T
  let qmp2 := qmp_spaceTime_snd (d := d) μ_T
  have hφ_mQ : AEStronglyMeasurable (uncurry φ) μ_Q := by
    have hc : ContinuousOn (uncurry φ) (Ioo 0 T ×ˢ (univ : Set (PeriodicTorus d))) :=
      hφ.continuousOn.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hm := hc.aestronglyMeasurable (μ := volume) (measurableSet_Ioo.prod MeasurableSet.univ)
    rwa [volume_restrict_Ioo_prod_univ] at hm
  have hφdiff_m : AEStronglyMeasurable
      (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦ φ q.1 q.2.1 - φ q.1 q.2.2) μ_P :=
    (hφ_mQ.comp_quasiMeasurePreserving qmp1).sub (hφ_mQ.comp_quasiMeasurePreserving qmp2)
  let H₀ : PeriodicTorus d → ℝ := fun z ↦ ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z
  have hH₀_m : Measurable H₀ :=
    (measurable_torusCenteredRep.norm.pow_const 2).mul (measurable_periodicFracKernel lam)
  have hH₀_nn : ∀ z, 0 ≤ H₀ z := fun z ↦ mul_nonneg (sq_nonneg _) (periodicFracKernel_nonneg lam z)
  have hH₀_symm : ∀ z, H₀ (-z) = H₀ z := fun z ↦ by
    dsimp only [H₀]; rw [norm_torusCenteredRep_neg, periodicFracKernel_neg]
  have hH₀_int : Integrable H₀ volume := integrable_norm_sq_mul_periodicFracKernel hlam0 hlam1
  obtain ⟨hdom_k, hdom_l⟩ := spacetime_prod_density_even_kernel_le hT hγ hE₀ hlim
    hH₀_m hH₀_nn hH₀_symm hH₀_int
  have hm_κ : Measurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      periodicFracKernel lam (q.2.1 - q.2.2)) :=
    (measurable_periodicFracKernel lam).comp
      ((measurable_fst.sub measurable_snd).comp measurable_snd)
  -- Weighted inner-product Cauchy–Schwarz helper: `|⟪a, b⟫| ≤ (α / 2) ‖a‖^2 + (1 / (2 α)) ‖b‖^2`
  have hinner_amgm : ∀ {α : ℝ} (hα : 0 < α) (a b : EuclideanSpace ℝ (Fin d)),
      |⟪a, b⟫| ≤ (α / 2) * ‖a‖ ^ 2 + (1 / (2 * α)) * ‖b‖ ^ 2 := fun {α} hα a b ↦ by
    have hcs := abs_real_inner_le_norm a b
    have hsq : 0 ≤ (α * ‖a‖ - ‖b‖) ^ 2 := sq_nonneg _
    have hexp : ‖a‖ * ‖b‖ = ((α / 2) * ‖a‖ ^ 2 + (1 / (2 * α)) * ‖b‖ ^ 2) -
        (α * ‖a‖ - ‖b‖) ^ 2 / (2 * α) := by field_simp [hα.ne']; ring
    have hdiv_nn : 0 ≤ (α * ‖a‖ - ‖b‖) ^ 2 / (2 * α) := div_nonneg hsq (by positivity)
    linarith
  -- Measurability & fiberwise integrability for the limit pairing
  have hae_Q : ∀ᵐ r ∂μ_Q, Integrable (energyIntegrand γ) (ν r) := by
    have hm_E : Measurable (fun r : ℝ × PeriodicTorus d ↦
        ∫⁻ z, ‖energyIntegrand γ z‖ₑ ∂(ν r)) := by
      have hp : Measurable (fun p : (ℝ × PeriodicTorus d) × StateSpace d ↦
          ‖energyIntegrand γ p.2‖ₑ) :=
        ((continuous_energyIntegrand (by linarith : 0 ≤ γ)).comp continuous_snd).measurable.eNorm
      simpa only [IsYoungMeasure.toKernel_apply] using
        hp.lintegral_kernel_prod_right' (κ := hlim.young_ν.toKernel)
    have hm_set : MeasurableSet {r : ℝ × PeriodicTorus d |
        ∫⁻ z, ‖energyIntegrand γ z‖ₑ ∂(ν r) < ⊤} := measurableSet_lt hm_E measurable_const
    have hae_lt : ∀ᵐ r ∂μ_Q, ∫⁻ z, ‖energyIntegrand γ z‖ₑ ∂(ν r) < ⊤ := by
      rw [ae_iff, show {r : ℝ × PeriodicTorus d | ¬∫⁻ z, ‖energyIntegrand γ z‖ₑ ∂(ν r) < ⊤} =
          {r : ℝ × PeriodicTorus d | ∫⁻ z, ‖energyIntegrand γ z‖ₑ ∂(ν r) < ⊤}ᶜ from rfl,
        Measure.prod_apply hm_set.compl]
      exact (lintegral_congr_ae (hlim.energy_bdd_slice.mono fun t ht ↦
        (ae_iff.mp (ht.1.mono fun _ hx ↦ hx.2) :
          volume {x | ¬∫⁻ z, ‖energyIntegrand γ z‖ₑ ∂(ν (t, x)) < ⊤} = 0))).trans (by simp)
    exact hae_lt.mono fun r hr ↦
      ⟨(continuous_energyIntegrand (by linarith : 0 ≤ γ)).aestronglyMeasurable, hr⟩
  have hmom_e : ∀ {μ : Measure (StateSpace d)} [IsProbabilityMeasure μ],
      Integrable (energyIntegrand γ) μ →
      Integrable (@stateDensity d) μ ∧
      Integrable (fun z : StateSpace d ↦ stateDensity z • stateVel z) μ := by
    intro μ _ hE
    have hE' : Integrable (fun z : StateSpace d ↦
        stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) μ :=
      (hE.const_mul (max (γ - 1) 2)).mono'
        (((continuous_stateDensity d).rpow_const fun _ ↦ Or.inr (by linarith)).add
          ((continuous_stateDensity d).mul
            ((continuous_stateVel d).norm.pow 2))).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (add_nonneg (Real.rpow_nonneg (stateDensity_nonneg z) γ)
            (mul_nonneg (stateDensity_nonneg z) (sq_nonneg _)))]
          exact stateDensity_rpow_add_vel_sq_le_energyIntegrand hγ z)
    obtain ⟨_, hs, hsv, _⟩ := integrable_state_moments_of_energy hγ hE'
    exact ⟨hs, hsv⟩
  have hsm_yp_lim : AEStronglyMeasurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫)) μ_P := by
    let projL : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
    have hcoord_sm : ∀ i : Fin d, StronglyMeasurable
        (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
          youngPairing (binaryTensorYoungMeasure ν q)
            (fun w ↦ stateDensity w.1 * stateDensity w.2 * (stateVel w.1 i - stateVel w.2 i))) :=
      fun i ↦ by
        rw [binaryTensorYoungMeasure_def]
        exact hlim.young_ν.fiberBinaryTensorMeasure.stronglyMeasurable_youngPairing
          ((((continuous_stateDensity d).comp continuous_fst).mul
            ((continuous_stateDensity d).comp continuous_snd)).mul
            (((projL i).continuous.comp ((continuous_stateVel d).comp continuous_fst)).sub
              ((projL i).continuous.comp ((continuous_stateVel d).comp continuous_snd)))
            ).stronglyMeasurable
    have hsum_m : AEStronglyMeasurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        ∑ i : Fin d, (φ q.1 q.2.1 - φ q.1 q.2.2) i *
          youngPairing (binaryTensorYoungMeasure ν q)
            (fun w ↦ stateDensity w.1 * stateDensity w.2 * (stateVel w.1 i - stateVel w.2 i)))
        μ_P := by
      have haux : ∀ s : Finset (Fin d), AEStronglyMeasurable
          (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
            ∑ i ∈ s, (φ q.1 q.2.1 - φ q.1 q.2.2) i *
              youngPairing (binaryTensorYoungMeasure ν q)
                (fun w ↦ stateDensity w.1 * stateDensity w.2 * (stateVel w.1 i - stateVel w.2 i)))
          μ_P := fun s ↦ by
        refine Finset.induction_on s (by simpa using aestronglyMeasurable_const)
          fun i s hi ih ↦ ?_
        simp_rw [Finset.sum_insert hi]
        exact (continuous_mul.comp_aestronglyMeasurable
          (((projL i).continuous.comp_aestronglyMeasurable hφdiff_m).prodMk
            (hcoord_sm i).aestronglyMeasurable)).add ih
      exact haux Finset.univ
    refine hsum_m.congr ?_
    filter_upwards [qmp1.ae hae_Q, qmp2.ae hae_Q] with q hq1 hq2
    dsimp only [Prod.map, id] at hq1 hq2
    have := hlim.young_ν.isProbabilityMeasure (q.1, q.2.1)
    have := hlim.young_ν.isProbabilityMeasure (q.1, q.2.2)
    obtain ⟨hs1, hm1⟩ := hmom_e hq1
    obtain ⟨hs2, hm2⟩ := hmom_e hq2
    have hi_q : ∀ i : Fin d, Integrable (fun w : StateSpace d × StateSpace d ↦
        (φ q.1 q.2.1 - φ q.1 q.2.2) i *
          (stateDensity w.1 * stateDensity w.2 * (stateVel w.1 i - stateVel w.2 i)))
        (binaryTensorYoungMeasure ν q) := fun i ↦ by
      have hmi1 : Integrable (fun z : StateSpace d ↦ stateDensity z * stateVel z i)
          (ν (q.1, q.2.1)) :=
        ((projL i).integrable_comp hm1).congr
          (Eventually.of_forall fun _ ↦ by simp [projL])
      have hmi2 : Integrable (fun z : StateSpace d ↦ stateDensity z * stateVel z i)
          (ν (q.1, q.2.2)) :=
        ((projL i).integrable_comp hm2).congr
          (Eventually.of_forall fun _ ↦ by simp [projL])
      have hsub : Integrable (fun w : StateSpace d × StateSpace d ↦
          (stateDensity w.1 * stateVel w.1 i) * stateDensity w.2 -
          stateDensity w.1 * (stateDensity w.2 * stateVel w.2 i))
          (binaryTensorYoungMeasure ν q) := by
        rw [binaryTensorYoungMeasure_apply]
        exact int_sub_fn (hmi1.mul_prod hs2) (hs1.mul_prod hmi2)
      exact (hsub.const_mul _).congr (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    have hterm_eq : ∀ i : Fin d,
        (φ q.1 q.2.1 - φ q.1 q.2.2) i * youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * (stateVel w.1 i - stateVel w.2 i)) =
        ∫ w, (φ q.1 q.2.1 - φ q.1 q.2.2) i *
          (stateDensity w.1 * stateDensity w.2 * (stateVel w.1 i - stateVel w.2 i))
          ∂(binaryTensorYoungMeasure ν q) := fun i ↦ by
      rw [youngPairing_apply, ← integral_const_mul]
    simp_rw [hterm_eq]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hi_q i, youngPairing_apply]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_); dsimp only
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.sub_apply, PiLp.sub_apply]; ring
  -- Pointwise a.e. bound on `|youngPairing (ν₂ q) (s₁ s₂ ⟪v₁ - v₂, Δφ⟫)|`
  have hae_yp_bound : ∀ {α : ℝ} (hα : 0 < α), ∀ᵐ q ∂μ_P,
      |youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫)| ≤
      (α / 2) * youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) +
      (1 / (2 * α)) * (youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2) * ‖φ q.1 q.2.1 - φ q.1 q.2.2‖ ^ 2) := by
    intro α hα
    filter_upwards [qmp1.ae hae_Q, qmp2.ae hae_Q] with q hq1 hq2
    dsimp only [Prod.map, id] at hq1 hq2
    have := hlim.young_ν.isProbabilityMeasure (q.1, q.2.1)
    have := hlim.young_ν.isProbabilityMeasure (q.1, q.2.2)
    obtain ⟨hs1, _⟩ := hmom_e hq1
    obtain ⟨hs2, _⟩ := hmom_e hq2
    have hs12_i : Integrable (fun w : StateSpace d × StateSpace d ↦
        stateDensity w.1 * stateDensity w.2) (binaryTensorYoungMeasure ν q) := by
      rw [binaryTensorYoungMeasure_apply]; exact hs1.mul_prod hs2
    have hdv_i : Integrable (fun w : StateSpace d × StateSpace d ↦
        stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2)
        (binaryTensorYoungMeasure ν q) :=
      (youngPairing_binaryTensor_vel_diff_sq hγ hlim.young_ν hq1 hq2).1
    have hmaj_i : Integrable (fun w : StateSpace d × StateSpace d ↦
        (α / 2) * (stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) +
        (1 / (2 * α)) * ((stateDensity w.1 * stateDensity w.2) *
          ‖φ q.1 q.2.1 - φ q.1 q.2.2‖ ^ 2)) (binaryTensorYoungMeasure ν q) :=
      int_add_fn (hdv_i.const_mul (α / 2)) ((hs12_i.mul_const _).const_mul (1 / (2 * α)))
    have hpt_w : ∀ w : StateSpace d × StateSpace d,
        |stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫| ≤
        (α / 2) * (stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) +
        (1 / (2 * α)) * ((stateDensity w.1 * stateDensity w.2) *
          ‖φ q.1 q.2.1 - φ q.1 q.2.2‖ ^ 2) := fun w ↦ by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2))]
      exact (mul_le_mul_of_nonneg_left
        (hinner_amgm hα (stateVel w.1 - stateVel w.2) (φ q.1 q.2.1 - φ q.1 q.2.2))
        (mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2))).trans_eq (by ring)
    have hc_in : Continuous (fun w : StateSpace d × StateSpace d ↦
        stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫) :=
      (((continuous_stateDensity d).comp continuous_fst).mul
        ((continuous_stateDensity d).comp continuous_snd)).mul
        ((continuous_inner (𝕜 := ℝ)).comp
          ((((continuous_stateVel d).comp continuous_fst).sub
            ((continuous_stateVel d).comp continuous_snd)).prodMk continuous_const))
    have hin_i := hmaj_i.mono' hc_in.aestronglyMeasurable
      (Eventually.of_forall fun w ↦ by rw [Real.norm_eq_abs]; exact hpt_w w)
    rw [youngPairing_apply]
    calc |∫ w, stateDensity w.1 * stateDensity w.2 *
            ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫
            ∂(binaryTensorYoungMeasure ν q)|
        ≤ ∫ w, ‖stateDensity w.1 * stateDensity w.2 *
            ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫‖
            ∂(binaryTensorYoungMeasure ν q) :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ w, ((α / 2) * (stateDensity w.1 * stateDensity w.2 *
            ‖stateVel w.1 - stateVel w.2‖ ^ 2) +
          (1 / (2 * α)) * ((stateDensity w.1 * stateDensity w.2) *
            ‖φ q.1 q.2.1 - φ q.1 q.2.2‖ ^ 2)) ∂(binaryTensorYoungMeasure ν q) :=
          integral_mono hin_i.norm hmaj_i fun w ↦ by rw [Real.norm_eq_abs]; exact hpt_w w
      _ = (α / 2) * youngPairing (binaryTensorYoungMeasure ν q)
            (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) +
          (1 / (2 * α)) * (youngPairing (binaryTensorYoungMeasure ν q)
            (fun w ↦ stateDensity w.1 * stateDensity w.2) *
              ‖φ q.1 q.2.1 - φ q.1 q.2.2‖ ^ 2) := by
          rw [integral_add_fn' (hdv_i.const_mul _) ((hs12_i.mul_const _).const_mul _),
            integral_const_mul, integral_const_mul, integral_mul_const,
            ← youngPairing_apply, ← youngPairing_apply]
  -- Global space-time integrability on `μ_P` (taking `α = 1`)
  have hgk_int : ∀ k, Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ⟪u k q.1 q.2.1 - u k q.1 q.2.2,
        φ q.1 q.2.1 - φ q.1 q.2.2⟫ * periodicFracKernel lam (q.2.1 - q.2.2)) μ_P := fun k ↦ by
    have hm : AEStronglyMeasurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ⟪u k q.1 q.2.1 - u k q.1 q.2.2,
          φ q.1 q.2.1 - φ q.1 q.2.2⟫ * periodicFracKernel lam (q.2.1 - q.2.2)) μ_P :=
      continuous_mul.comp_aestronglyMeasurable
        ((continuous_mul.comp_aestronglyMeasurable
          ((continuous_mul.comp_aestronglyMeasurable
            (((hlim.ρ_meas k).comp_quasiMeasurePreserving qmp1).prodMk
              ((hlim.ρ_meas k).comp_quasiMeasurePreserving qmp2))).prodMk
            ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
              ((((hlim.u_meas k).comp_quasiMeasurePreserving qmp1).sub
                ((hlim.u_meas k).comp_quasiMeasurePreserving qmp2)).prodMk hφdiff_m)))).prodMk
          hm_κ.aestronglyMeasurable)
    refine (int_add_fn ((hnl_k_P k).1.const_mul (1 / 2 : ℝ))
      ((hdom_k k).1.const_mul (L ^ 2 / 2))).mono' hm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioo)] with q hqt
    have hρ_nn := mul_nonneg (hlim.ρ_nonneg k q.1 (Ioo_subset_Icc_self hqt) q.2.1)
      (hlim.ρ_nonneg k q.1 (Ioo_subset_Icc_self hqt) q.2.2)
    have hκ_nn := periodicFracKernel_nonneg lam (q.2.1 - q.2.2)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hρ_nn, abs_of_nonneg hκ_nn]
    have h1 := hinner_amgm zero_lt_one (u k q.1 q.2.1 - u k q.1 q.2.2) (φ q.1 q.2.1 - φ q.1 q.2.2)
    have hφ_sq : ‖φ q.1 q.2.1 - φ q.1 q.2.2‖ ^ 2 ≤ L ^ 2 * ‖torusCenteredRep (q.2.1 - q.2.2)‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hLip q.1 (Ioo_subset_Icc_self hqt) q.2.1 q.2.2) 2
        ).trans_eq (by ring)
    have h2 : |⟪u k q.1 q.2.1 - u k q.1 q.2.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫| ≤
        (1 / 2 : ℝ) * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 +
          (L ^ 2 / 2) * ‖torusCenteredRep (q.2.1 - q.2.2)‖ ^ 2 := by linarith
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hρ_nn) hκ_nn).trans_eq
      (by dsimp only [H₀, Pi.add_apply]; ring)
  have hgl_int : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫) *
        periodicFracKernel lam (q.2.1 - q.2.2)) μ_P := by
    have hm : AEStronglyMeasurable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
        youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2 *
            ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫) *
          periodicFracKernel lam (q.2.1 - q.2.2)) μ_P :=
      continuous_mul.comp_aestronglyMeasurable (hsm_yp_lim.prodMk hm_κ.aestronglyMeasurable)
    refine (int_add_fn (hnl_l_P.1.const_mul (1 / 2 : ℝ))
      (hdom_l.1.const_mul (L ^ 2 / 2))).mono' hm ?_
    filter_upwards [hae_yp_bound zero_lt_one, Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioo)] with q hyp hqt
    have hκ_nn := periodicFracKernel_nonneg lam (q.2.1 - q.2.2)
    have hs12_nn : 0 ≤ youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2) := by
      rw [youngPairing_apply]
      exact integral_nonneg_of_ae (Eventually.of_forall fun w ↦
        mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hκ_nn]
    have hφ_sq : ‖φ q.1 q.2.1 - φ q.1 q.2.2‖ ^ 2 ≤ L ^ 2 * ‖torusCenteredRep (q.2.1 - q.2.2)‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hLip q.1 (Ioo_subset_Icc_self hqt) q.2.1 q.2.2) 2
        ).trans_eq (by ring)
    have h2 : |youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫)| ≤
        (1 / 2 : ℝ) * youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) +
        (L ^ 2 / 2) * (youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2) *
            ‖torusCenteredRep (q.2.1 - q.2.2)‖ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hφ_sq hs12_nn
      linarith
    exact (mul_le_mul_of_nonneg_right h2 hκ_nn).trans_eq (by dsimp only [H₀, Pi.add_apply]; ring)
  refine ⟨fun k ↦ by rw [IntegrableOn, volume_restrict_Ioo_prod_univ]; exact hgk_int k,
    by rw [IntegrableOn, volume_restrict_Ioo_prod_univ]; exact hgl_int, ?_⟩
  have hηgk_int : ∀ k, Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ⟪u k q.1 q.2.1 - u k q.1 q.2.2,
        φ q.1 q.2.1 - φ q.1 q.2.2⟫ * periodicFracKernel lam (q.2.1 - q.2.2))) μ_P := fun k ↦
    (hgk_int k).bdd_mul (c := B') (hη_m.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hη_le q.1)
  have hηgl_int : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫) *
        periodicFracKernel lam (q.2.1 - q.2.2))) μ_P :=
    hgl_int.bdd_mul (c := B') (hη_m.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hη_le q.1)
  have hlhs_fub : ∀ k, (∫ t in Ioo 0 T, η t *
      ∫ p : PeriodicTorus d × PeriodicTorus d,
        ρ k t p.1 * ρ k t p.2 * ⟪u k t p.1 - u k t p.2, φ t p.1 - φ t p.2⟫ *
          periodicFracKernel lam (p.1 - p.2)) =
      ∫ q, η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ⟪u k q.1 q.2.1 - u k q.1 q.2.2,
        φ q.1 q.2.1 - φ q.1 q.2.2⟫ * periodicFracKernel lam (q.2.1 - q.2.2)) ∂μ_P := fun k ↦ by
    rw [integral_prod _ (hηgk_int k)]
    exact (integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only; rw [integral_const_mul])).symm
  have hrhs_fub : (∫ t in Ioo 0 T, η t *
      ∫ p : PeriodicTorus d × PeriodicTorus d,
        youngPairing (binaryTensorYoungMeasure ν (t, p))
          (fun w ↦ stateDensity w.1 * stateDensity w.2 *
            ⟪stateVel w.1 - stateVel w.2, φ t p.1 - φ t p.2⟫) *
          periodicFracKernel lam (p.1 - p.2)) =
      ∫ q, η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫) *
        periodicFracKernel lam (q.2.1 - q.2.2)) ∂μ_P := by
    rw [integral_prod _ hηgl_int]
    exact (integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only; rw [integral_const_mul])).symm
  rw [hrhs_fub]
  refine (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_).congr fun k ↦ (hlhs_fub k).symm
  -- Step 1: Choose `α > 0` so `B' * (α / 2) * (2 * E₀) < ε / 6`
  let α : ℝ := ε / (12 * B' * (E₀ + 1))
  have hα_pos : 0 < α := by positivity
  have hα_small : B' * (α / 2) * (2 * E₀) < ε / 6 := by
    have h1 : B' * (α / 2) * (2 * E₀) < B' * α * (E₀ + 1) := by nlinarith [hB'_pos, hα_pos]
    have h2 : B' * α * (E₀ + 1) = ε / 12 := by
      dsimp only [α]; field_simp [hB'_pos.ne', (show 0 < E₀ + 1 by positivity).ne']
    linarith
  -- Step 2: Choose `δ > 0` so `B' * (L ^ 2 / (2 * α)) * (T * (M_ρ * ∫_{E_near} H₀)) < ε / 6`
  let C_near : ℝ := B' * (L ^ 2 / (2 * α)) * T * M_ρ + 1
  have hCn_pos : 0 < C_near := by positivity
  have htail0 := tendsto_setIntegral_norm_sq_mul_periodicFracKernel_zero (d := d) hlam0 hlam1
  obtain ⟨δ₀, hδ₀, hδ₀_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp htail0
    ((ε / 6) / C_near) (div_pos (by positivity) hCn_pos)
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀
  have hδ_lt := hδ₀_lt (mem_Ioi.mpr hδ_pos)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact half_lt_self hδ₀)
  let E_near : Set (PeriodicTorus d) := {z | ‖torusCenteredRep z‖ < δ}
  let E_far : Set (PeriodicTorus d) := {z | δ ≤ ‖torusCenteredRep z‖}
  have hEn_m : MeasurableSet E_near :=
    measurableSet_lt measurable_torusCenteredRep.norm measurable_const
  have hEf_m : MeasurableSet E_far :=
    measurableSet_le measurable_const measurable_torusCenteredRep.norm
  let H_δ : PeriodicTorus d → ℝ := E_near.indicator H₀
  have hHδ_m : Measurable H_δ := hH₀_m.indicator hEn_m
  have hHδ_nn : ∀ z, 0 ≤ H_δ z := fun z ↦ indicator_nonneg (fun _ _ ↦ hH₀_nn _) z
  have hHδ_symm : ∀ z, H_δ (-z) = H_δ z := fun z ↦ by
    change (if ‖torusCenteredRep (-z)‖ < δ then H₀ (-z) else 0) =
      if ‖torusCenteredRep z‖ < δ then H₀ z else 0
    rw [norm_torusCenteredRep_neg, hH₀_symm]
  have hHδ_int : Integrable H_δ volume := hH₀_int.indicator hEn_m
  have hHδ_val : ∫ z, H_δ z < (ε / 6) / C_near := by
    dsimp only [H_δ]; rw [integral_indicator hEn_m]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (integral_nonneg_of_ae (Eventually.of_forall fun z ↦ hH₀_nn z))] at hδ_lt
    exact hδ_lt
  obtain ⟨hnear_k, hnear_l⟩ := spacetime_prod_density_even_kernel_le hT hγ hE₀ hlim
    hHδ_m hHδ_nn hHδ_symm hHδ_int
  -- Step 3: Far-diagonal convergence via `tendsto_integral_prod_density_vel_diff`
  obtain ⟨C_δ, hCδ0, hCδ⟩ := exists_periodicFracKernel_le_of_le_norm (d := d) hlam0 hδ_pos
  let W_vec : ℝ × PeriodicTorus d × PeriodicTorus d → EuclideanSpace ℝ (Fin d) := fun q ↦
    (η q.1 * E_far.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) •
      (φ q.1 q.2.1 - φ q.1 q.2.2)
  have hW_vec_m : AEStronglyMeasurable W_vec μ_P :=
    continuous_smul.comp_aestronglyMeasurable
      ((continuous_mul.comp_aestronglyMeasurable
        ((hη_m.comp measurable_fst).aestronglyMeasurable.prodMk
          (((measurable_periodicFracKernel lam).indicator hEf_m).comp
            ((measurable_fst.sub measurable_snd).comp measurable_snd)).aestronglyMeasurable)
        ).prodMk hφdiff_m)
  have hW_vec_bd : ∀ᵐ q ∂μ_P, ‖W_vec q‖ ≤ B' * C_δ * (L * (Real.sqrt d * Real.pi)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioo)] with q hqt
    dsimp only [W_vec]; rw [norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (indicator_nonneg (fun _ _ ↦ periodicFracKernel_nonneg lam _) _)]
    have hκ_bd : E_far.indicator (periodicFracKernel lam) (q.2.1 - q.2.2) ≤ C_δ := by
      by_cases hz : q.2.1 - q.2.2 ∈ E_far
      · rw [indicator_of_mem hz]; exact hCδ _ hz
      · rw [indicator_of_notMem hz]; exact hCδ0
    have hφ_bd : ‖φ q.1 q.2.1 - φ q.1 q.2.2‖ ≤ L * (Real.sqrt d * Real.pi) :=
      (hLip q.1 (Ioo_subset_Icc_self hqt) q.2.1 q.2.2).trans
        (mul_le_mul_of_nonneg_left (norm_torusCenteredRep_le _) hL0)
    exact mul_le_mul (mul_le_mul (hη_le q.1) hκ_bd
      (indicator_nonneg (fun _ _ ↦ periodicFracKernel_nonneg lam _) _) hB'_pos.le)
      hφ_bd (norm_nonneg _) (by positivity)
  have hfar_tend := tendsto_integral_prod_density_vel_diff hT hγ hE₀ hlim hW_vec_m
    ⟨B' * C_δ * (L * (Real.sqrt d * Real.pi)), hW_vec_bd⟩
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hfar_tend (ε / 3) (by positivity)
  refine ⟨K₀, fun k hk ↦ ?_⟩
  -- Pointwise decomposition into near and far diagonal parts
  have hsplit_k : ∀ q : ℝ × PeriodicTorus d × PeriodicTorus d,
      η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ⟪u k q.1 q.2.1 - u k q.1 q.2.2,
        φ q.1 q.2.1 - φ q.1 q.2.2⟫ * periodicFracKernel lam (q.2.1 - q.2.2)) =
      η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ⟪u k q.1 q.2.1 - u k q.1 q.2.2,
        φ q.1 q.2.1 - φ q.1 q.2.2⟫ *
          E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) +
      (ρ k q.1 q.2.1 * ρ k q.1 q.2.2) * ⟪u k q.1 q.2.1 - u k q.1 q.2.2, W_vec q⟫ := fun q ↦ by
    dsimp only [W_vec, E_near, E_far]
    rw [real_inner_smul_right]
    by_cases hz : δ ≤ ‖torusCenteredRep (q.2.1 - q.2.2)‖
    · rw [indicator_of_notMem (show ¬‖torusCenteredRep (q.2.1 - q.2.2)‖ < δ from not_lt.mpr hz),
        indicator_of_mem hz]; ring
    · rw [indicator_of_mem (show ‖torusCenteredRep (q.2.1 - q.2.2)‖ < δ from lt_of_not_ge hz),
        indicator_of_notMem hz]; ring
  have hsplit_l : ∀ q : ℝ × PeriodicTorus d × PeriodicTorus d,
      η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫) *
        periodicFracKernel lam (q.2.1 - q.2.2)) =
      η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫) *
        E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) +
      youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, W_vec q⟫) := fun q ↦ by
    have hpull_w : youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, W_vec q⟫) =
        (η q.1 * E_far.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) *
          youngPairing (binaryTensorYoungMeasure ν q)
            (fun w ↦ stateDensity w.1 * stateDensity w.2 *
              ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫) := by
      dsimp only [W_vec]
      rw [youngPairing_apply, youngPairing_apply, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun w ↦ by
        dsimp only; rw [real_inner_smul_right]; ring)
    rw [hpull_w]; dsimp only [E_near, E_far]
    by_cases hz : δ ≤ ‖torusCenteredRep (q.2.1 - q.2.2)‖
    · rw [indicator_of_notMem (show ¬‖torusCenteredRep (q.2.1 - q.2.2)‖ < δ from not_lt.mpr hz),
        indicator_of_mem hz]; ring
    · rw [indicator_of_mem (show ‖torusCenteredRep (q.2.1 - q.2.2)‖ < δ from lt_of_not_ge hz),
        indicator_of_notMem hz]; ring
  -- Integrability of far-diagonal and near-diagonal parts
  have hfar_k_int : Integrable (fun q ↦ (ρ k q.1 q.2.1 * ρ k q.1 q.2.2) *
      ⟪u k q.1 q.2.1 - u k q.1 q.2.2, W_vec q⟫) μ_P := by
    have hm : AEStronglyMeasurable (fun q ↦ (ρ k q.1 q.2.1 * ρ k q.1 q.2.2) *
        ⟪u k q.1 q.2.1 - u k q.1 q.2.2, W_vec q⟫) μ_P :=
      continuous_mul.comp_aestronglyMeasurable
        ((continuous_mul.comp_aestronglyMeasurable
          (((hlim.ρ_meas k).comp_quasiMeasurePreserving qmp1).prodMk
            ((hlim.ρ_meas k).comp_quasiMeasurePreserving qmp2))).prodMk
          ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
            ((((hlim.u_meas k).comp_quasiMeasurePreserving qmp1).sub
              ((hlim.u_meas k).comp_quasiMeasurePreserving qmp2)).prodMk hW_vec_m)))
    refine (hηgk_int k).mono hm (Eventually.of_forall fun q ↦ ?_)
    dsimp only [W_vec]; rw [real_inner_smul_right]
    by_cases hz : q.2.1 - q.2.2 ∈ E_far
    · rw [indicator_of_mem hz]; simp only [Real.norm_eq_abs]
      exact le_of_eq (congrArg abs (by ring))
    · rw [indicator_of_notMem hz, mul_zero, zero_mul, mul_zero, norm_zero]; exact norm_nonneg _
  have hfar_l_int : Integrable (fun q ↦ youngPairing (binaryTensorYoungMeasure ν q)
      (fun w ↦ stateDensity w.1 * stateDensity w.2 *
        ⟪stateVel w.1 - stateVel w.2, W_vec q⟫)) μ_P := by
    have heq_f : (fun q ↦ youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, W_vec q⟫)) =
        fun q ↦ (η q.1 * E_far.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) *
          youngPairing (binaryTensorYoungMeasure ν q)
            (fun w ↦ stateDensity w.1 * stateDensity w.2 *
              ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫) := funext fun q ↦ by
      dsimp only [W_vec]; rw [youngPairing_apply, youngPairing_apply, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [real_inner_smul_right]; ring)
    rw [heq_f]
    have hm : AEStronglyMeasurable (fun q ↦
        (η q.1 * E_far.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) *
          youngPairing (binaryTensorYoungMeasure ν q)
            (fun w ↦ stateDensity w.1 * stateDensity w.2 *
              ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫)) μ_P :=
      continuous_mul.comp_aestronglyMeasurable
        ((continuous_mul.comp_aestronglyMeasurable
          ((hη_m.comp measurable_fst).aestronglyMeasurable.prodMk
            (((measurable_periodicFracKernel lam).indicator hEf_m).comp
              ((measurable_fst.sub measurable_snd).comp measurable_snd)).aestronglyMeasurable)
          ).prodMk hsm_yp_lim)
    refine hηgl_int.mono hm (Eventually.of_forall fun q ↦ ?_)
    by_cases hz : q.2.1 - q.2.2 ∈ E_far
    · rw [indicator_of_mem hz]; simp only [Real.norm_eq_abs]
      exact le_of_eq (congrArg abs (by ring))
    · rw [indicator_of_notMem hz, mul_zero, zero_mul, norm_zero]; exact norm_nonneg _
  have hnk_int : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ⟪u k q.1 q.2.1 - u k q.1 q.2.2,
        φ q.1 q.2.1 - φ q.1 q.2.2⟫ *
          E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2))) μ_P :=
    (int_sub_fn (hηgk_int k) hfar_k_int).congr (Eventually.of_forall fun q ↦ by
      dsimp only; rw [hsplit_k q]; ring)
  have hnl_near_int : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫) *
        E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2))) μ_P :=
    (int_sub_fn hηgl_int hfar_l_int).congr (Eventually.of_forall fun q ↦ by
      dsimp only; rw [hsplit_l q]; ring)
  -- Near-diagonal smallness for `k`
  have hnk_bd : |∫ q, η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
      ⟪u k q.1 q.2.1 - u k q.1 q.2.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫ *
        E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) ∂μ_P| < ε / 3 := by
    have hpt : ∀ᵐ q ∂μ_P, ‖η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
        ⟪u k q.1 q.2.1 - u k q.1 q.2.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫ *
          E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2))‖ ≤
        (B' * (α / 2)) * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 *
          periodicFracKernel lam (q.2.1 - q.2.2)) +
        (B' * (L ^ 2 / (2 * α))) * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * H_δ (q.2.1 - q.2.2)) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioo)] with q hqt
      have hρ_nn := mul_nonneg (hlim.ρ_nonneg k q.1 (Ioo_subset_Icc_self hqt) q.2.1)
        (hlim.ρ_nonneg k q.1 (Ioo_subset_Icc_self hqt) q.2.2)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hρ_nn,
        abs_of_nonneg (indicator_nonneg (fun _ _ ↦ periodicFracKernel_nonneg lam _) _)]
      by_cases hz : q.2.1 - q.2.2 ∈ E_near
      · dsimp only [H_δ, H₀]; rw [indicator_of_mem hz, indicator_of_mem hz]
        have hκ_nn := periodicFracKernel_nonneg lam (q.2.1 - q.2.2)
        have h1 := hinner_amgm hα_pos (u k q.1 q.2.1 - u k q.1 q.2.2) (φ q.1 q.2.1 - φ q.1 q.2.2)
        have hφ_sq : ‖φ q.1 q.2.1 - φ q.1 q.2.2‖ ^ 2 ≤
            L ^ 2 * ‖torusCenteredRep (q.2.1 - q.2.2)‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) (hLip q.1 (Ioo_subset_Icc_self hqt) q.2.1 q.2.2) 2
            ).trans_eq (by ring)
        have h2 : |⟪u k q.1 q.2.1 - u k q.1 q.2.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫| ≤
            (α / 2) * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 +
            (L ^ 2 / (2 * α)) * ‖torusCenteredRep (q.2.1 - q.2.2)‖ ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hφ_sq (by positivity : 0 ≤ 1 / (2 * α))
          have hrew : (1 / (2 * α)) * (L ^ 2 * ‖torusCenteredRep (q.2.1 - q.2.2)‖ ^ 2) =
              (L ^ 2 / (2 * α)) * ‖torusCenteredRep (q.2.1 - q.2.2)‖ ^ 2 := by ring
          linarith
        exact (mul_le_mul (hη_le q.1)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hρ_nn) hκ_nn)
          (mul_nonneg (mul_nonneg hρ_nn (abs_nonneg _)) hκ_nn) hB'_pos.le).trans_eq (by ring)
      · dsimp only [H_δ]; rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero, mul_zero,
          mul_zero, mul_zero, add_zero]
        exact mul_nonneg (by positivity)
          (mul_nonneg (mul_nonneg hρ_nn (sq_nonneg _)) (periodicFracKernel_nonneg lam _))
    have hmaj_int := int_add_fn ((hnl_k_P k).1.const_mul (B' * (α / 2)))
      ((hnear_k k).1.const_mul (B' * (L ^ 2 / (2 * α))))
    calc |∫ q, η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
            ⟪u k q.1 q.2.1 - u k q.1 q.2.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫ *
            E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) ∂μ_P|
        ≤ ∫ q, ‖η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
            ⟪u k q.1 q.2.1 - u k q.1 q.2.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫ *
            E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2))‖ ∂μ_P :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ (B' * (α / 2)) * (∫ q, ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
            ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 * periodicFracKernel lam (q.2.1 - q.2.2) ∂μ_P) +
          (B' * (L ^ 2 / (2 * α))) *
            (∫ q, ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * H_δ (q.2.1 - q.2.2) ∂μ_P) := by
          have hi := integral_mono_ae hnk_int.norm hmaj_int hpt
          rwa [integral_add_fn' ((hnl_k_P k).1.const_mul _) ((hnear_k k).1.const_mul _),
            integral_const_mul, integral_const_mul] at hi
      _ ≤ B' * (α / 2) * (2 * E₀) +
          (B' * (L ^ 2 / (2 * α))) * (T * (M_ρ * ∫ z, H_δ z)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hnl_k_P k).2 (by positivity))
            (mul_le_mul_of_nonneg_left (hnear_k k).2 (by positivity))
      _ ≤ B' * (α / 2) * (2 * E₀) + C_near * ∫ z, H_δ z := by
          have hHI : 0 ≤ ∫ z, H_δ z := integral_nonneg_of_ae (Eventually.of_forall hHδ_nn)
          dsimp only [C_near]; linarith
      _ < ε / 6 + ε / 6 := by
          have h2 := mul_lt_mul_of_pos_left hHδ_val hCn_pos
          rw [mul_div_cancel₀ _ hCn_pos.ne'] at h2
          exact add_lt_add hα_small h2
      _ = ε / 3 := by ring
  -- Near-diagonal smallness for the limit
  have hnl_bd' : |∫ q, η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
      (fun w ↦ stateDensity w.1 * stateDensity w.2 *
        ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫) *
        E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) ∂μ_P| < ε / 3 := by
    have hpt : ∀ᵐ q ∂μ_P, ‖η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫) *
          E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2))‖ ≤
        (B' * (α / 2)) * (youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
          periodicFracKernel lam (q.2.1 - q.2.2)) +
        (B' * (L ^ 2 / (2 * α))) * (youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2) * H_δ (q.2.1 - q.2.2)) := by
      filter_upwards [hae_yp_bound hα_pos, Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioo)] with q hyp hqt
      have hs12_nn : 0 ≤ youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2) := by
        rw [youngPairing_apply]
        exact integral_nonneg_of_ae (Eventually.of_forall fun w ↦
          mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2))
      have hdv_nn : 0 ≤ youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) := by
        rw [youngPairing_apply]
        exact integral_nonneg_of_ae (Eventually.of_forall fun w ↦
          mul_nonneg (mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2)) (sq_nonneg _))
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (indicator_nonneg (fun _ _ ↦ periodicFracKernel_nonneg lam _) _)]
      by_cases hz : q.2.1 - q.2.2 ∈ E_near
      · dsimp only [H_δ, H₀]; rw [indicator_of_mem hz, indicator_of_mem hz]
        have hκ_nn := periodicFracKernel_nonneg lam (q.2.1 - q.2.2)
        have hφ_sq : ‖φ q.1 q.2.1 - φ q.1 q.2.2‖ ^ 2 ≤
            L ^ 2 * ‖torusCenteredRep (q.2.1 - q.2.2)‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) (hLip q.1 (Ioo_subset_Icc_self hqt) q.2.1 q.2.2) 2
            ).trans_eq (by ring)
        have h2 : |youngPairing (binaryTensorYoungMeasure ν q)
            (fun w ↦ stateDensity w.1 * stateDensity w.2 *
              ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫)| ≤
            (α / 2) * youngPairing (binaryTensorYoungMeasure ν q)
              (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) +
            (L ^ 2 / (2 * α)) * (youngPairing (binaryTensorYoungMeasure ν q)
              (fun w ↦ stateDensity w.1 * stateDensity w.2) *
                ‖torusCenteredRep (q.2.1 - q.2.2)‖ ^ 2) := by
          have hm := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hφ_sq hs12_nn) (by positivity : 0 ≤ 1 / (2 * α))
          have hrew : (1 / (2 * α)) * (youngPairing (binaryTensorYoungMeasure ν q)
              (fun w ↦ stateDensity w.1 * stateDensity w.2) *
                (L ^ 2 * ‖torusCenteredRep (q.2.1 - q.2.2)‖ ^ 2)) =
              (L ^ 2 / (2 * α)) * (youngPairing (binaryTensorYoungMeasure ν q)
                (fun w ↦ stateDensity w.1 * stateDensity w.2) *
                  ‖torusCenteredRep (q.2.1 - q.2.2)‖ ^ 2) := by ring
          linarith
        exact (mul_le_mul (hη_le q.1) (mul_le_mul_of_nonneg_right h2 hκ_nn)
          (mul_nonneg (abs_nonneg _) hκ_nn) hB'_pos.le).trans_eq (by ring)
      · dsimp only [H_δ]; rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero, mul_zero,
          mul_zero, mul_zero, add_zero]
        exact mul_nonneg (by positivity) (mul_nonneg hdv_nn (periodicFracKernel_nonneg lam _))
    have hmaj_int := int_add_fn (hnl_l_P.1.const_mul (B' * (α / 2)))
      (hnear_l.1.const_mul (B' * (L ^ 2 / (2 * α))))
    calc |∫ q, η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
            (fun w ↦ stateDensity w.1 * stateDensity w.2 *
              ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫) *
            E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) ∂μ_P|
        ≤ ∫ q, ‖η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
            (fun w ↦ stateDensity w.1 * stateDensity w.2 *
              ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫) *
            E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2))‖ ∂μ_P :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ (B' * (α / 2)) * (∫ q, youngPairing (binaryTensorYoungMeasure ν q)
            (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
            periodicFracKernel lam (q.2.1 - q.2.2) ∂μ_P) +
          (B' * (L ^ 2 / (2 * α))) * (∫ q, youngPairing (binaryTensorYoungMeasure ν q)
            (fun w ↦ stateDensity w.1 * stateDensity w.2) * H_δ (q.2.1 - q.2.2) ∂μ_P) := by
          have hi := integral_mono_ae hnl_near_int.norm hmaj_int hpt
          rwa [integral_add_fn' (hnl_l_P.1.const_mul _) (hnear_l.1.const_mul _),
            integral_const_mul, integral_const_mul] at hi
      _ ≤ B' * (α / 2) * (2 * E₀) +
          (B' * (L ^ 2 / (2 * α))) * (T * (M_ρ * ∫ z, H_δ z)) :=
          add_le_add (mul_le_mul_of_nonneg_left hnl_l_P.2 (by positivity))
            (mul_le_mul_of_nonneg_left hnear_l.2 (by positivity))
      _ ≤ B' * (α / 2) * (2 * E₀) + C_near * ∫ z, H_δ z := by
          have hHI : 0 ≤ ∫ z, H_δ z := integral_nonneg_of_ae (Eventually.of_forall hHδ_nn)
          dsimp only [C_near]; linarith
      _ < ε / 6 + ε / 6 := by
          have h2 := mul_lt_mul_of_pos_left hHδ_val hCn_pos
          rw [mul_div_cancel₀ _ hCn_pos.ne'] at h2
          exact add_lt_add hα_small h2
      _ = ε / 3 := by ring
  have hId_k : ∫ q, η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
      ⟪u k q.1 q.2.1 - u k q.1 q.2.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫ *
        periodicFracKernel lam (q.2.1 - q.2.2)) ∂μ_P =
      (∫ q, η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
        ⟪u k q.1 q.2.1 - u k q.1 q.2.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫ *
          E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) ∂μ_P) +
      ∫ q, (ρ k q.1 q.2.1 * ρ k q.1 q.2.2) *
        ⟪u k q.1 q.2.1 - u k q.1 q.2.2, W_vec q⟫ ∂μ_P := by
    rw [← integral_add_fn' hnk_int hfar_k_int]
    exact integral_congr_ae (Eventually.of_forall hsplit_k)
  have hId_l : ∫ q, η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
      (fun w ↦ stateDensity w.1 * stateDensity w.2 *
        ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫) *
        periodicFracKernel lam (q.2.1 - q.2.2)) ∂μ_P =
      (∫ q, η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫) *
        E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) ∂μ_P) +
      ∫ q, youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, W_vec q⟫) ∂μ_P := by
    rw [← integral_add_fn' hnl_near_int hfar_l_int]
    exact integral_congr_ae (Eventually.of_forall hsplit_l)
  have hfar_k := hK₀ k hk; rw [Real.dist_eq] at hfar_k ⊢; rw [hId_k, hId_l]
  let a₁ := ∫ q, η q.1 * (ρ k q.1 q.2.1 * ρ k q.1 q.2.2 *
    ⟪u k q.1 q.2.1 - u k q.1 q.2.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫ *
      E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) ∂μ_P
  let a₂ := ∫ q, η q.1 * (youngPairing (binaryTensorYoungMeasure ν q)
    (fun w ↦ stateDensity w.1 * stateDensity w.2 *
      ⟪stateVel w.1 - stateVel w.2, φ q.1 q.2.1 - φ q.1 q.2.2⟫) *
      E_near.indicator (periodicFracKernel lam) (q.2.1 - q.2.2)) ∂μ_P
  let b₁ := ∫ q, (ρ k q.1 q.2.1 * ρ k q.1 q.2.2) * ⟪u k q.1 q.2.1 - u k q.1 q.2.2, W_vec q⟫ ∂μ_P
  let b₂ := ∫ q, youngPairing (binaryTensorYoungMeasure ν q)
    (fun w ↦ stateDensity w.1 * stateDensity w.2 * ⟪stateVel w.1 - stateVel w.2, W_vec q⟫) ∂μ_P
  have htri1 := abs_add_le (a₁ - a₂) (b₁ - b₂); have htri2 := abs_sub_le a₁ 0 a₂
  rw [sub_zero, zero_sub, abs_neg] at htri2; change |(a₁ + b₁) - (a₂ + b₂)| < ε
  rw [show (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) by ring]
  linarith [(show |a₁| < ε / 3 from hnk_bd), (show |a₂| < ε / 3 from hnl_bd'),
    (show |b₁ - b₂| < ε / 3 from hfar_k)]

end Papers.arxiv_2412_09590
