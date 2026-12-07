module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Minimization of Dirichlet
   energy of j−degree mappings between annuli", arXiv:2405.08902,
   https://arxiv.org/abs/2405.08902v2, DOI: https://doi.org/10.1016/j.na.2024.113671. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08902.AnnularBoundaryDecay

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Jacobian Pullback Free Lagrangian for Degree-$j$ Annular Mappings

This module completes the proof of the Jacobian pullback free-Lagrangian integral identity on
$\mathcal{H}_j(\mathbb{A}(r_1, r_2), \mathbb{A}(R_1, R_2))$ from David Kalaj,
*Minimization of Dirichlet energy of $j$-degree mappings between annuli*
(`arXiv:2405.08902v2`, Section 3, Equation `\eqref{easi0}`), combining the radial Piola field
(`Papers.arxiv_2405_08902.RadialPiolaField`), the weak Piola divergence identity on logarithmic
strip subrectangles (`Papers.arxiv_2405_08902.StripPiolaIdentity`), and $W^{1,2}_0$ boundary
annular trace decay estimates (`Papers.arxiv_2405_08902.AnnularBoundaryDecay`).

## Main declarations

* `Papers.arxiv_2405_08902.integral_jacobian_pullback_openAnnulus`:
  for $h \in \mathcal{H}_j(\mathbb{A}(r_1, r_2), \mathbb{A}(R_1, R_2))$ and $N$ continuous on
  $[R_1, R_2]$,
  $\int_{\mathbb{A}(r_1, r_2)} N(|h(z)|)\,\det[Dh(z)]\,dx\,dy =
  2\pi j \int_{R_1}^{R_2} s\,N(s)\,ds$.

## Source correspondence

Corresponds to `arXiv:2405.08902v2` (`DegreeJEnergy.tex`), Section 3:

* Section 3:
  `Papers.arxiv_2405_08902.integral_jacobian_pullback_openAnnulus`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open scoped ComplexConjugate ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2405_08902

open Complex

section MainTheorem

private lemma tendsto_setIntegral_left_strip_zero {a₀ b₀ : ℝ} (ha₀ : a₀ < b₀)
    {η : ℕ → ℝ} (_hη_pos : ∀ n, 0 < η n) (hη_half : ∀ n, η n < (b₀ - a₀) / 2)
    (hη_tend : Tendsto η atTop (𝓝 0)) {f : ℝ × ℝ → ℝ} (hf_nonneg : ∀ p, 0 ≤ f p)
    (hf_int : IntegrableOn f (Ioo a₀ b₀ ×ˢ Ioo 0 (2 * Real.pi)) volume) :
    Tendsto (fun n ↦ ∫ p in Ioo a₀ (a₀ + η n) ×ˢ Ioo 0 (2 * Real.pi), f p) atTop (𝓝 0) := by
  let R₀ : Set (ℝ × ℝ) := Ioo a₀ b₀ ×ˢ Ioo 0 (2 * Real.pi)
  let F : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    (Ioo a₀ (a₀ + η n) ×ˢ Ioo 0 (2 * Real.pi)).indicator f p
  have h_eq : ∀ n, (∫ p in Ioo a₀ (a₀ + η n) ×ˢ Ioo 0 (2 * Real.pi), f p) =
      ∫ p in R₀, F n p := fun n ↦ by
    have hsub : Ioo a₀ (a₀ + η n) ×ˢ Ioo 0 (2 * Real.pi) ⊆ R₀ :=
      prod_mono (Ioo_subset_Ioo le_rfl (by linarith [hη_half n])) Subset.rfl
    symm
    rw [setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), inter_eq_right.mpr hsub]
  simp_rw [h_eq]
  have hlim := tendsto_integral_of_dominated_convergence f
    (fun n ↦ hf_int.aestronglyMeasurable.indicator (measurableSet_Ioo.prod measurableSet_Ioo))
    hf_int
    (fun n ↦ Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]
      by_cases hp : p ∈ Ioo a₀ (a₀ + η n) ×ˢ Ioo 0 (2 * Real.pi)
      · rw [indicator_of_mem hp, abs_of_nonneg (hf_nonneg p)]
      · rw [indicator_of_notMem hp, abs_zero]
        exact hf_nonneg p)
    (by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p ⟨hx, _⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_order.mp (tendsto_const_nhds.add hη_tend)).2 p.1
        (by simpa using hx.1)] with n hn
      rw [indicator_of_notMem]
      simp [not_lt.mpr hn.le])
  simpa using hlim

private lemma tendsto_setIntegral_right_strip_zero {a₀ b₀ : ℝ} (ha₀ : a₀ < b₀)
    {η : ℕ → ℝ} (_hη_pos : ∀ n, 0 < η n) (hη_half : ∀ n, η n < (b₀ - a₀) / 2)
    (hη_tend : Tendsto η atTop (𝓝 0)) {f : ℝ × ℝ → ℝ} (hf_nonneg : ∀ p, 0 ≤ f p)
    (hf_int : IntegrableOn f (Ioo a₀ b₀ ×ˢ Ioo 0 (2 * Real.pi)) volume) :
    Tendsto (fun n ↦ ∫ p in Ioo (b₀ - η n) b₀ ×ˢ Ioo 0 (2 * Real.pi), f p) atTop (𝓝 0) := by
  let R₀ : Set (ℝ × ℝ) := Ioo a₀ b₀ ×ˢ Ioo 0 (2 * Real.pi)
  let F : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    (Ioo (b₀ - η n) b₀ ×ˢ Ioo 0 (2 * Real.pi)).indicator f p
  have h_eq : ∀ n, (∫ p in Ioo (b₀ - η n) b₀ ×ˢ Ioo 0 (2 * Real.pi), f p) =
      ∫ p in R₀, F n p := fun n ↦ by
    have hsub : Ioo (b₀ - η n) b₀ ×ˢ Ioo 0 (2 * Real.pi) ⊆ R₀ :=
      prod_mono (Ioo_subset_Ioo (by linarith [hη_half n]) le_rfl) Subset.rfl
    symm
    rw [setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), inter_eq_right.mpr hsub]
  simp_rw [h_eq]
  have hlim := tendsto_integral_of_dominated_convergence f
    (fun n ↦ hf_int.aestronglyMeasurable.indicator (measurableSet_Ioo.prod measurableSet_Ioo))
    hf_int
    (fun n ↦ Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]
      by_cases hp : p ∈ Ioo (b₀ - η n) b₀ ×ˢ Ioo 0 (2 * Real.pi)
      · rw [indicator_of_mem hp, abs_of_nonneg (hf_nonneg p)]
      · rw [indicator_of_notMem hp, abs_zero]
        exact hf_nonneg p)
    (by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p ⟨hx, _⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_order.mp (tendsto_const_nhds.sub hη_tend)).1 p.1
        (by simpa using hx.2)] with n hn
      rw [indicator_of_notMem]
      simp [not_lt.mpr hn.le])
  simpa using hlim

/-- **Second (Jacobian pullback) free Lagrangian**: for
$h \in \mathcal{H}_j(\mathbb{A}(r_1, r_2), \mathbb{A}(R_1, R_2))$ and $N$ continuous on
$[R_1, R_2]$,
$\int_{\mathbb{A}(r_1, r_2)} N(|h(z)|)\,\det[Dh(z)]\,dx\,dy =
2\pi j \int_{R_1}^{R_2} s\,N(s)\,ds$. -/
theorem integral_jacobian_pullback_openAnnulus {j : ℤ} {r₁ r₂ R₁ R₂ : ℝ} {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass j r₁ r₂ R₁ R₂) {N : ℝ → ℝ}
    (hN : ContinuousOn N (Icc R₁ R₂)) :
    ∫ z in openAnnulus r₁ r₂,
        N ‖h z‖ * (weakFDerivPlanar (annulusOpens r₁ r₂) h z).det =
      2 * Real.pi * (j : ℝ) * ∫ s in R₁..R₂, s * N s := by
  rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh) with
    ⟨⟨hr₁, hr, hR₁, hR⟩, hW12, hmaps, ⟨w, hw0, hw_ae⟩, -⟩
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  have hR₂ : 0 < R₂ := lt_trans hR₁ hR
  obtain ⟨V, hV_cd, hV_div_bnd, ⟨C_V, (hC_V : LipschitzWith C_V V)⟩, hV_zero, hV_R1, hV_R2,
      hV_div⟩ := exists_radial_piola_vectorField hR₁ hR hN
  obtain ⟨M_div, hM_div_nn, hM_div⟩ := hV_div_bnd
  obtain ⟨E, hE_sub, hE_ae, hE_piola⟩ :=
    exists_ae_weak_piola_strip hr₁ hr hW12 hV_cd ⟨M_div, hM_div_nn, hM_div⟩ ⟨C_V, hC_V⟩ hV_zero
  set a₀ := Real.log r₁
  set b₀ := Real.log r₂
  have ha₀ : a₀ < b₀ := Real.log_lt_log hr₁ hr
  let R₀ : Set (ℝ × ℝ) := Ioo a₀ b₀ ×ˢ Ioo 0 (2 * Real.pi)
  let Ψ : ℝ × ℝ → ℂ := fun p ↦ Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)
  let Du : ℂ → ℂ →L[ℝ] ℂ := fun ζ ↦
    (weakFDerivPlanar (annulusOpens r₁ r₂) h (Complex.exp ζ)).comp (fderiv ℝ Complex.exp ζ)
  let divV : ℂ → ℝ := fun ζ ↦ (fderiv ℝ V ζ 1).re + (fderiv ℝ V ζ I).im
  let G : ℝ × ℝ → ℝ := fun p ↦ divV (h (Ψ p)) * (Du ((p.1 : ℂ) + (p.2 : ℂ) * I)).det
  let I_bdry : ℝ → ℝ := fun x ↦
    ∫ τ in Ioo 0 (2 * Real.pi),
      (Du ((x : ℂ) + (τ : ℂ) * I) I * starRingEnd ℂ (V (h (Ψ (x, τ))))).im
  let I_val : ℝ := ∫ s in R₁..R₂, s * N s
  let RHS : ℝ := 2 * Real.pi * (j : ℝ) * I_val
  have hmaps_strip : ∀ᵐ p ∂volume.restrict R₀, h (Ψ p) ∈ closedAnnulus R₁ R₂ := by
    have h1 := ae_strip_of_ae_openAnnulus' hr₁ hr hmaps
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h1
  have hw_strip : ∀ᵐ p ∂volume.restrict R₀,
      TauCeti.W1p.value w (Ψ p) = ‖h (Ψ p)‖ - annularLinearProfile r₁ r₂ R₁ R₂ (Ψ p) := by
    have h1 := ae_strip_of_ae_openAnnulus' hr₁ hr hw_ae
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h1
  have hLHS_eq : (∫ z in openAnnulus r₁ r₂,
      N ‖h z‖ * (weakFDerivPlanar (annulusOpens r₁ r₂) h z).det) = ∫ p in R₀, G p := by
    rw [setIntegral_openAnnulus_strip hr₁ hr]
    refine setIntegral_congr_ae (measurableSet_Ioo.prod measurableSet_Ioo) ?_
    filter_upwards [(ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).mp hmaps_strip]
      with p hp hp_mem
    dsimp only [G, divV, Du, Ψ]
    rw [smul_eq_mul, hV_div (h (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) (hp hp_mem),
      mul_comm (Real.exp (2 * p.1)), mul_assoc]
    congr 1
    exact (mul_comm _ _).trans (clm_det_comp_fderiv_exp _ p.1 p.2).symm
  have hu_R₀ : MemLp (fun p : ℝ × ℝ ↦ h (Ψ p)) 2 (volume.restrict R₀) := by
    have h1 := memLp_comp_exp_strip' hr₁ hr hW12.1
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h1
  have hDu_R₀ : MemLp (fun p : ℝ × ℝ ↦ Du ((p.1 : ℂ) + (p.2 : ℂ) * I)) 2 (volume.restrict R₀) := by
    have h1 := memLp_deriv_comp_exp_strip' hr₁ hr hW12
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h1
  have hDuI_R₀ : MemLp (fun p : ℝ × ℝ ↦ Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I) 2
      (volume.restrict R₀) :=
    (ContinuousLinearMap.apply ℝ ℂ I).comp_memLp' hDu_R₀
  have hDuI_sq_int : IntegrableOn (fun p : ℝ × ℝ ↦
      ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) R₀ volume := by
    rw [IntegrableOn]
    simpa using hDuI_R₀.integrable_norm_rpow (by norm_num) (by norm_num)
  have hdivV_cont : Continuous divV :=
    (continuous_re.comp ((ContinuousLinearMap.apply ℝ ℂ 1).continuous.comp
      (hV_cd.continuous_fderiv one_ne_zero))).add
    (continuous_im.comp ((ContinuousLinearMap.apply ℝ ℂ I).continuous.comp
      (hV_cd.continuous_fderiv one_ne_zero)))
  have hG_int : IntegrableOn G R₀ volume := by
    have hdet_int : IntegrableOn (fun p : ℝ × ℝ ↦
        (Du ((p.1 : ℂ) + (p.2 : ℂ) * I)).det) R₀ volume := by
      have ha := (ContinuousLinearMap.apply ℝ ℂ 1).comp_memLp' hDu_R₀
      have hb := (ContinuousLinearMap.apply ℝ ℂ I).comp_memLp' hDu_R₀
      rw [IntegrableOn]
      convert ((reCLM.comp_memLp' ha).integrable_mul (imCLM.comp_memLp' hb)).sub
        ((reCLM.comp_memLp' hb).integrable_mul (imCLM.comp_memLp' ha)) using 1
      ext p; simp [clm_det_planar]
    exact hdet_int.bdd_mul
      (hdivV_cont.aestronglyMeasurable.comp_aemeasurable hu_R₀.aemeasurable)
      (Eventually.of_forall fun p ↦ hM_div _)
  let μx0 : Measure ℝ := volume.restrict (Ioo a₀ b₀)
  let μτ : Measure ℝ := volume.restrict (Ioo 0 (2 * Real.pi))
  have : IsFiniteMeasure μx0 :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μτ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hR₀_prod : volume.restrict R₀ = μx0.prod μτ := by
    dsimp [R₀, μx0, μτ]; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hmaps_prod : ∀ᵐ p ∂(μx0.prod μτ), h (Ψ p) ∈ closedAnnulus R₁ R₂ := by rwa [← hR₀_prod]
  have hw_prod : ∀ᵐ p ∂(μx0.prod μτ),
      TauCeti.W1p.value w (Ψ p) = ‖h (Ψ p)‖ - annularLinearProfile r₁ r₂ R₁ R₂ (Ψ p) := by
    rwa [← hR₀_prod]
  have hu_prod0 : MemLp (fun p : ℝ × ℝ ↦ h (Ψ p)) 2 (μx0.prod μτ) := hR₀_prod ▸ hu_R₀
  have hDuI_prod0 : MemLp (fun p : ℝ × ℝ ↦ Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I) 2 (μx0.prod μτ) :=
    hR₀_prod ▸ hDuI_R₀
  have hbdry_prod_int : Integrable (fun p : ℝ × ℝ ↦
      (Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I * starRingEnd ℂ (V (h (Ψ p)))).im) (μx0.prod μτ) := by
    rw [← hR₀_prod]
    exact (hDuI_R₀.integrable_mul ((hC_V.comp_memLp hV_zero hu_R₀).star)).im
  have hI_int : IntegrableOn I_bdry (Ioo a₀ b₀) volume := hbdry_prod_int.integral_prod_left
  have hdiv_prod_int : Integrable (fun p : ℝ × ℝ ↦
      I_val * (Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I / h (Ψ p)).im) (μx0.prod μτ) := by
    have haes_div : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ (Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I / h (Ψ p)).im) (μx0.prod μτ) := by
      have heq : (fun p : ℝ × ℝ ↦ (Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I / h (Ψ p)).im) =
          fun p : ℝ × ℝ ↦ (Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I * (h (Ψ p))⁻¹).im := by
        ext p; rw [div_eq_mul_inv]
      rw [heq]
      exact continuous_im.comp_aestronglyMeasurable
        (hDuI_prod0.aestronglyMeasurable.mul
          (measurable_inv.comp_aemeasurable hu_prod0.aemeasurable).aestronglyMeasurable)
    refine Integrable.mono' ((hDuI_prod0.norm.integrable one_le_two).const_mul (|I_val| * R₁⁻¹))
      (haes_div.const_mul I_val) ?_
    filter_upwards [hmaps_prod] with p hp
    have hz_lo : R₁ ≤ ‖h (Ψ p)‖ := (mem_closedAnnulus.mp hp).1
    rw [Real.norm_eq_abs, abs_mul]
    calc |I_val| * |(Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I / h (Ψ p)).im|
        ≤ |I_val| * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I / h (Ψ p)‖ :=
          mul_le_mul_of_nonneg_left (abs_im_le_norm _) (abs_nonneg _)
      _ = |I_val| * (‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ / ‖h (Ψ p)‖) := by rw [norm_div]
      _ ≤ |I_val| * (‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ * R₁⁻¹) := by
          rw [div_eq_mul_inv]; gcongr
      _ = |I_val| * R₁⁻¹ * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ := by ring
  have hw_R₀ : MemLp (fun p : ℝ × ℝ ↦ TauCeti.W1p.value w (Ψ p)) 2 (volume.restrict R₀) := by
    have h1 := memLp_comp_exp_strip' hr₁ hr (Lp.memLp (TauCeti.W1p.value w))
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h1
  let C_lin : ℝ := |R₂ - R₁| / (r₂ - r₁)
  have hC_lin_nn : 0 ≤ C_lin := by dsimp [C_lin]; positivity
  have h_left_avg : ∀ {η : ℝ}, 0 < η → η < (b₀ - a₀) / 2 →
      η⁻¹ * (∫ x in Ioo a₀ (a₀ + η), |I_bdry x|) ≤
        (C_V : ℝ) *
          (Real.sqrt (1 / 2 : ℝ) *
            Real.sqrt (∫ p in Ioo a₀ (a₀ + η) ×ˢ Ioo 0 (2 * Real.pi),
              ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
            ‖TauCeti.W1p.gradient w‖ +
          C_lin * ((Real.exp (a₀ + η) - r₁) / η) * Real.sqrt (2 * Real.pi * η) *
            Real.sqrt (∫ p in Ioo a₀ (a₀ + η) ×ˢ Ioo 0 (2 * Real.pi),
              ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2)) := by
    intro η hη0 hη_half
    have hη_lt : η < b₀ - a₀ := by linarith
    let S_left : Set (ℝ × ℝ) := Ioo a₀ (a₀ + η) ×ˢ Ioo 0 (2 * Real.pi)
    have hS_left_sub : S_left ⊆ R₀ := prod_mono (Ioo_subset_Ioo le_rfl (by linarith)) Subset.rfl
    have hS_left_meas : MeasurableSet S_left := measurableSet_Ioo.prod measurableSet_Ioo
    let μx1 : Measure ℝ := volume.restrict (Ioo a₀ (a₀ + η))
    have : IsFiniteMeasure μx1 :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have hS_left_prod : volume.restrict S_left = μx1.prod μτ := by
      dsimp [S_left, μx1, μτ]; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    let Err_L : ℝ × ℝ → ℝ := fun p ↦
      (C_V : ℝ) *
        (|TauCeti.W1p.value w (Ψ p)| + C_lin * (Real.exp p.1 - r₁)) *
        ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖
    have hw_S_left : MemLp (fun p : ℝ × ℝ ↦ TauCeti.W1p.value w (Ψ p)) 2
        (volume.restrict S_left) :=
      hw_R₀.mono_measure (Measure.restrict_mono hS_left_sub le_rfl)
    have hDuI_S_left : MemLp (fun p : ℝ × ℝ ↦ Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I) 2
        (volume.restrict S_left) :=
      hDuI_R₀.mono_measure (Measure.restrict_mono hS_left_sub le_rfl)
    have hErr_L_int : Integrable Err_L (μx1.prod μτ) := by
      have hw_prod1 : MemLp (fun p : ℝ × ℝ ↦ TauCeti.W1p.value w (Ψ p)) 2 (μx1.prod μτ) :=
        hS_left_prod ▸ hw_S_left
      have hDuI_prod1 : MemLp (fun p : ℝ × ℝ ↦ Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I) 2 (μx1.prod μτ) :=
        hS_left_prod ▸ hDuI_S_left
      have h1 : Integrable (fun p ↦
          |TauCeti.W1p.value w (Ψ p)| * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) (μx1.prod μτ) :=
        hw_prod1.norm.integrable_mul hDuI_prod1.norm
      have h2 : Integrable (fun p ↦
          (Real.exp p.1 - r₁) * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) (μx1.prod μτ) := by
        refine (hDuI_prod1.norm.integrable one_le_two).bdd_mul
          (c := Real.exp (a₀ + η) - r₁)
          ((Real.continuous_exp.comp continuous_fst).sub continuous_const).aestronglyMeasurable ?_
        rw [← hS_left_prod]
        filter_upwards [ae_restrict_mem hS_left_meas] with p ⟨hx, _⟩
        have hexp_ge : r₁ ≤ Real.exp p.1 := ((Real.log_lt_iff_lt_exp hr₁).mp hx.1).le
        have hexp_le : Real.exp p.1 ≤ Real.exp (a₀ + η) := Real.exp_le_exp.mpr hx.2.le
        rw [Real.norm_of_nonneg (sub_nonneg.mpr hexp_ge)]
        linarith
      simpa only [Err_L, Pi.add_apply, mul_add, add_mul, mul_assoc] using
        ((h1.add (h2.const_mul C_lin)).const_mul (C_V : ℝ))
    have h_ae_x : ∀ᵐ x ∂μx1, |I_bdry x| ≤ ∫ τ in Ioo 0 (2 * Real.pi), Err_L (x, τ) := by
      have hsub_x : Ioo a₀ (a₀ + η) ⊆ Ioo a₀ b₀ := Ioo_subset_Ioo le_rfl (by linarith)
      have h_maps_x :=
        ae_restrict_of_ae_restrict_of_subset hsub_x (Measure.ae_ae_of_ae_prod hmaps_prod)
      have h_w_x :=
        ae_restrict_of_ae_restrict_of_subset hsub_x (Measure.ae_ae_of_ae_prod hw_prod)
      have h_err_x := hErr_L_int.prod_right_ae
      have h_bdry_x := ae_restrict_of_ae_restrict_of_subset hsub_x hbdry_prod_int.prod_right_ae
      filter_upwards [h_maps_x, h_w_x, h_err_x, h_bdry_x, ae_restrict_mem measurableSet_Ioo]
        with x hx_maps hx_w hx_err hx_bdry hx_mem
      have h_pt_τ : ∀ᵐ (τ : ℝ) ∂volume.restrict (Ioo 0 (2 * Real.pi)),
          |(Du ((x : ℂ) + (τ : ℂ) * I) I * starRingEnd ℂ (V (h (Ψ (x, τ))))).im| ≤
            Err_L (x, τ) := by
        filter_upwards [hx_maps, hx_w] with τ hzm hzw
        set z := h (Ψ (x, τ))
        have hz_lo : R₁ ≤ ‖z‖ := (mem_closedAnnulus.mp hzm).1
        have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hR₁ hz_lo
        have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
        let z₁ : ℂ := ((R₁ / ‖z‖ : ℝ) : ℂ) * z
        have hz₁_norm : ‖z₁‖ = R₁ := by
          simp [z₁, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₁,
            div_mul_cancel₀ _ hz_pos.ne']
        have hVz₁ : V z₁ = 0 := hV_R1 z₁ hz₁_norm
        have hVz_le : ‖V z‖ ≤ (C_V : ℝ) * |‖z‖ - R₁| := by
          have h_ed := hC_V z z₁
          rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul C_V.coe_nonneg,
            ENNReal.ofReal_le_ofReal_iff (mul_nonneg C_V.coe_nonneg dist_nonneg)] at h_ed
          calc ‖V z‖ = ‖V z - V z₁‖ := by rw [hVz₁, sub_zero]
            _ = dist (V z) (V z₁) := (dist_eq_norm _ _).symm
            _ ≤ (C_V : ℝ) * dist z z₁ := h_ed
            _ = (C_V : ℝ) * ‖z - z₁‖ := by rw [dist_eq_norm]
            _ = (C_V : ℝ) * |‖z‖ - R₁| := by rw [radial_proj_dist_eq hz_ne R₁]
        have hdiff_r1 : |‖z‖ - R₁| ≤
            |TauCeti.W1p.value w (Ψ (x, τ))| + C_lin * (Real.exp x - r₁) := by
          have hid : ‖z‖ - R₁ =
              TauCeti.W1p.value w (Ψ (x, τ)) + ((R₂ - R₁) / (r₂ - r₁)) * (Real.exp x - r₁) := by
            have hnorm_Ψ : ‖Ψ (x, τ)‖ = Real.exp x := norm_exp_strip x τ
            rw [hzw, annularLinearProfile_def, hnorm_Ψ]
            ring
          rw [hid]
          calc |TauCeti.W1p.value w (Ψ (x, τ)) + ((R₂ - R₁) / (r₂ - r₁)) * (Real.exp x - r₁)|
              ≤ |TauCeti.W1p.value w (Ψ (x, τ))| +
                  |((R₂ - R₁) / (r₂ - r₁)) * (Real.exp x - r₁)| := abs_add_le _ _
            _ = |TauCeti.W1p.value w (Ψ (x, τ))| + C_lin * (Real.exp x - r₁) := by
                have hexp_ge : r₁ ≤ Real.exp x := ((Real.log_lt_iff_lt_exp hr₁).mp hx_mem.1).le
                rw [abs_mul, abs_div, abs_of_pos (sub_pos.mpr hr),
                  abs_of_nonneg (sub_nonneg.mpr hexp_ge)]
        have h_im_le : |(Du ((x : ℂ) + (τ : ℂ) * I) I * starRingEnd ℂ (V z)).im| ≤
            ‖Du ((x : ℂ) + (τ : ℂ) * I) I‖ * ‖V z‖ := by
          calc |(Du ((x : ℂ) + (τ : ℂ) * I) I * starRingEnd ℂ (V z)).im|
              ≤ ‖Du ((x : ℂ) + (τ : ℂ) * I) I * starRingEnd ℂ (V z)‖ := abs_im_le_norm _
            _ = ‖Du ((x : ℂ) + (τ : ℂ) * I) I‖ * ‖V z‖ := by rw [norm_mul, norm_conj]
        dsimp only [Err_L]
        calc |(Du ((x : ℂ) + (τ : ℂ) * I) I * starRingEnd ℂ (V z)).im|
            ≤ ‖Du ((x : ℂ) + (τ : ℂ) * I) I‖ * ((C_V : ℝ) * |‖z‖ - R₁|) :=
              h_im_le.trans (mul_le_mul_of_nonneg_left hVz_le (norm_nonneg _))
          _ = (C_V : ℝ) * |‖z‖ - R₁| * ‖Du ((x : ℂ) + (τ : ℂ) * I) I‖ := by ring
          _ ≤ (C_V : ℝ) * (|TauCeti.W1p.value w (Ψ (x, τ))| + C_lin * (Real.exp x - r₁)) *
                ‖Du ((x : ℂ) + (τ : ℂ) * I) I‖ := by gcongr
      calc |I_bdry x|
          ≤ ∫ τ in Ioo 0 (2 * Real.pi),
              |(Du ((x : ℂ) + (τ : ℂ) * I) I * starRingEnd ℂ (V (h (Ψ (x, τ))))).im| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ τ in Ioo 0 (2 * Real.pi), Err_L (x, τ) :=
            integral_mono_ae (hx_bdry.norm) hx_err h_pt_τ
    have hint_S_left : (∫ p in S_left, Err_L p) ≤
        (C_V : ℝ) *
          (η * Real.sqrt (1 / 2 : ℝ) *
            Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
            ‖TauCeti.W1p.gradient w‖ +
          C_lin * (Real.exp (a₀ + η) - r₁) * Real.sqrt (2 * Real.pi * η) *
            Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2)) := by
      have hw_sq_int : IntegrableOn (fun p ↦ (TauCeti.W1p.value w (Ψ p)) ^ 2) S_left volume := by
        rw [IntegrableOn]
        simpa using hw_S_left.integrable_norm_rpow (by norm_num) (by norm_num)
      have hDuI_sq_left : IntegrableOn (fun p ↦
          ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) S_left volume :=
        hDuI_sq_int.mono_set hS_left_sub
      have hcs1 : (∫ p in S_left,
          |TauCeti.W1p.value w (Ψ p)| * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) ≤
          η * Real.sqrt (1 / 2 : ℝ) *
            Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
            ‖TauCeti.W1p.gradient w‖ := by
        have hcs := cauchy_schwarz_setIntegral_mul hw_S_left.aestronglyMeasurable
          hDuI_S_left.aestronglyMeasurable.norm hw_sq_int
          (by simpa using hDuI_sq_left)
        simp_rw [abs_norm] at hcs
        have hw_bnd := (w1p0_annulus_strip_sq_bound hr₁ hr hw0 hη0 hη_lt).1
        have hprod_le : (∫ p in S_left,
            |TauCeti.W1p.value w (Ψ p)| * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) ^ 2 ≤
            (η * Real.sqrt (1 / 2 : ℝ) *
              Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
              ‖TauCeti.W1p.gradient w‖) ^ 2 := by
          have hsq1 : (η * Real.sqrt (1 / 2 : ℝ) *
              Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
              ‖TauCeti.W1p.gradient w‖) ^ 2 =
              ((η ^ 2 / 2) * ‖TauCeti.W1p.gradient w‖ ^ 2) *
                (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) := by
            calc (η * Real.sqrt (1 / 2 : ℝ) *
                  Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
                  ‖TauCeti.W1p.gradient w‖) ^ 2
                = η ^ 2 * (Real.sqrt (1 / 2 : ℝ)) ^ 2 *
                    (Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2)) ^ 2 *
                    ‖TauCeti.W1p.gradient w‖ ^ 2 := by ring
              _ = η ^ 2 * (1 / 2 : ℝ) *
                    (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
                    ‖TauCeti.W1p.gradient w‖ ^ 2 := by
                  rw [Real.sq_sqrt (by positivity),
                    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
              _ = ((η ^ 2 / 2) * ‖TauCeti.W1p.gradient w‖ ^ 2) *
                    (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) := by ring
          rw [hsq1]
          exact hcs.trans (mul_le_mul_of_nonneg_right hw_bnd
            (integral_nonneg fun _ ↦ sq_nonneg _))
        exact le_of_sq_le_sq hprod_le (by positivity)
      have hcs2 : (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) ≤
          Real.sqrt (2 * Real.pi * η) *
            Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) := by
        have hcs := cauchy_schwarz_setIntegral_mul
          (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ × ℝ ↦ (1 : ℝ)) _)
          hDuI_S_left.aestronglyMeasurable.norm
          (integrableOn_const (by
            dsimp [S_left]; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
              Real.volume_Ioo]
            exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne))
          (by simpa using hDuI_sq_left)
        simp only [abs_one, one_mul, one_pow, abs_norm] at hcs
        rw [setIntegral_const, Measure.real] at hcs
        have hvol : (volume S_left).toReal = 2 * Real.pi * η := by
          dsimp [S_left]
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
            ENNReal.toReal_mul, sub_zero, ENNReal.toReal_ofReal (by linarith),
            ENNReal.toReal_ofReal Real.two_pi_pos.le]
          ring
        rw [hvol, smul_eq_mul, mul_one] at hcs
        have hprod_le : (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) ^ 2 ≤
            (Real.sqrt (2 * Real.pi * η) *
              Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
          exact hcs
        exact le_of_sq_le_sq hprod_le (by positivity)
      have hint1 : IntegrableOn (fun p ↦
          |TauCeti.W1p.value w (Ψ p)| * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) S_left volume :=
        hw_S_left.norm.integrable_mul hDuI_S_left.norm
      have hint2 : IntegrableOn (fun p ↦
          C_lin * (Real.exp (a₀ + η) - r₁) * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) S_left volume := by
        rw [IntegrableOn, hS_left_prod]
        exact ((hS_left_prod ▸ hDuI_S_left).norm.integrable one_le_two).const_mul _
      have hpt_split : ∀ᵐ p ∂volume.restrict S_left,
          Err_L p ≤ (C_V : ℝ) *
            (|TauCeti.W1p.value w (Ψ p)| * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ +
              C_lin * (Real.exp (a₀ + η) - r₁) * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) := by
        filter_upwards [ae_restrict_mem hS_left_meas] with p ⟨hx, _⟩
        dsimp only [Err_L]
        have hexp_le : Real.exp p.1 ≤ Real.exp (a₀ + η) := Real.exp_le_exp.mpr hx.2.le
        have hmul_le : C_lin * (Real.exp p.1 - r₁) ≤ C_lin * (Real.exp (a₀ + η) - r₁) :=
          mul_le_mul_of_nonneg_left (by linarith) hC_lin_nn
        have hsum_le : |TauCeti.W1p.value w (Ψ p)| + C_lin * (Real.exp p.1 - r₁) ≤
            |TauCeti.W1p.value w (Ψ p)| + C_lin * (Real.exp (a₀ + η) - r₁) := by linarith
        calc (C_V : ℝ) * (|TauCeti.W1p.value w (Ψ p)| + C_lin * (Real.exp p.1 - r₁)) *
              ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖
            ≤ (C_V : ℝ) * (|TauCeti.W1p.value w (Ψ p)| + C_lin * (Real.exp (a₀ + η) - r₁)) *
                ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ := by gcongr
          _ = (C_V : ℝ) * (|TauCeti.W1p.value w (Ψ p)| * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ +
                C_lin * (Real.exp (a₀ + η) - r₁) * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) := by ring
      calc ∫ p in S_left, Err_L p
          ≤ ∫ p in S_left, (C_V : ℝ) *
              (|TauCeti.W1p.value w (Ψ p)| * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ +
                C_lin * (Real.exp (a₀ + η) - r₁) * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) :=
            integral_mono_ae (hS_left_prod ▸ hErr_L_int) ((hint1.add hint2).const_mul _) hpt_split
        _ = (C_V : ℝ) * ((∫ p in S_left,
              |TauCeti.W1p.value w (Ψ p)| * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) +
              C_lin * (Real.exp (a₀ + η) - r₁) *
                ∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) := by
            rw [integral_const_mul, integral_add hint1 hint2, integral_const_mul]
        _ ≤ (C_V : ℝ) *
              (η * Real.sqrt (1 / 2 : ℝ) *
                Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
                ‖TauCeti.W1p.gradient w‖ +
              C_lin * (Real.exp (a₀ + η) - r₁) * Real.sqrt (2 * Real.pi * η) *
                Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2)) := by
            have hexp_ge2 : r₁ ≤ Real.exp (a₀ + η) := by
              rw [← Real.exp_log hr₁]; exact Real.exp_le_exp.mpr (by linarith)
            have hterm2_le : C_lin * (Real.exp (a₀ + η) - r₁) *
                (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) ≤
                C_lin * (Real.exp (a₀ + η) - r₁) * Real.sqrt (2 * Real.pi * η) *
                  Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) := by
              calc C_lin * (Real.exp (a₀ + η) - r₁) *
                    (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖)
                  ≤ C_lin * (Real.exp (a₀ + η) - r₁) *
                      (Real.sqrt (2 * Real.pi * η) *
                        Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2)) :=
                    mul_le_mul_of_nonneg_left hcs2 (mul_nonneg hC_lin_nn (sub_nonneg.mpr hexp_ge2))
                _ = C_lin * (Real.exp (a₀ + η) - r₁) * Real.sqrt (2 * Real.pi * η) *
                      Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) := by ring
            exact mul_le_mul_of_nonneg_left (add_le_add hcs1 hterm2_le) C_V.coe_nonneg
    have h_avg1 : η⁻¹ * (∫ x in Ioo a₀ (a₀ + η), |I_bdry x|) ≤ η⁻¹ * (∫ p in S_left, Err_L p) := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hη0.le)
      calc ∫ x in Ioo a₀ (a₀ + η), |I_bdry x|
          ≤ ∫ x in Ioo a₀ (a₀ + η), ∫ τ in Ioo 0 (2 * Real.pi), Err_L (x, τ) :=
            integral_mono_ae ((hI_int.mono_set (Ioo_subset_Ioo le_rfl (by linarith))).norm)
              hErr_L_int.integral_prod_left h_ae_x
        _ = ∫ p in S_left, Err_L p := by
            rw [hS_left_prod]; exact (MeasureTheory.integral_prod _ hErr_L_int).symm
    refine h_avg1.trans ((mul_le_mul_of_nonneg_left hint_S_left (inv_nonneg.mpr hη0.le)).trans ?_)
    have hcancel : η⁻¹ * η = 1 := inv_mul_cancel₀ hη0.ne'
    have hdiv_eq : η⁻¹ * (Real.exp (a₀ + η) - r₁) = (Real.exp (a₀ + η) - r₁) / η := by
      rw [div_eq_inv_mul]
    have halg : η⁻¹ * ((C_V : ℝ) *
          (η * Real.sqrt (1 / 2 : ℝ) *
            Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
            ‖TauCeti.W1p.gradient w‖ +
          C_lin * (Real.exp (a₀ + η) - r₁) * Real.sqrt (2 * Real.pi * η) *
            Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2))) =
        (C_V : ℝ) *
          (Real.sqrt (1 / 2 : ℝ) *
            Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
            ‖TauCeti.W1p.gradient w‖ +
          C_lin * ((Real.exp (a₀ + η) - r₁) / η) * Real.sqrt (2 * Real.pi * η) *
            Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2)) := by
      calc η⁻¹ * ((C_V : ℝ) *
            (η * Real.sqrt (1 / 2 : ℝ) *
              Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
              ‖TauCeti.W1p.gradient w‖ +
            C_lin * (Real.exp (a₀ + η) - r₁) * Real.sqrt (2 * Real.pi * η) *
              Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2)))
          = (C_V : ℝ) *
              ((η⁻¹ * η) * Real.sqrt (1 / 2 : ℝ) *
                Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
                ‖TauCeti.W1p.gradient w‖ +
              C_lin * (η⁻¹ * (Real.exp (a₀ + η) - r₁)) * Real.sqrt (2 * Real.pi * η) *
                Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2)) := by ring
        _ = (C_V : ℝ) *
              (Real.sqrt (1 / 2 : ℝ) *
                Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
                ‖TauCeti.W1p.gradient w‖ +
              C_lin * ((Real.exp (a₀ + η) - r₁) / η) * Real.sqrt (2 * Real.pi * η) *
                Real.sqrt (∫ p in S_left, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2)) := by
            rw [hcancel, one_mul, hdiv_eq]
    exact halg.le
  let K_R : ℝ := (C_V : ℝ) + |I_val| / (R₁ * R₂)
  have hK_R_nn : 0 ≤ K_R := by dsimp [K_R]; positivity
  have h_right_avg : ∀ {η : ℝ}, 0 < η → η < (b₀ - a₀) / 2 →
      η⁻¹ * (∫ x in Ioo (b₀ - η) b₀, |I_bdry x - RHS|) ≤
        K_R *
          (Real.sqrt (1 / 2 : ℝ) *
            Real.sqrt (∫ p in Ioo (b₀ - η) b₀ ×ˢ Ioo 0 (2 * Real.pi),
              ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
            ‖TauCeti.W1p.gradient w‖ +
          C_lin * ((r₂ - Real.exp (b₀ - η)) / η) * Real.sqrt (2 * Real.pi * η) *
            Real.sqrt (∫ p in Ioo (b₀ - η) b₀ ×ˢ Ioo 0 (2 * Real.pi),
              ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2)) := by
    intro η hη0 hη_half
    have hη_lt : η < b₀ - a₀ := by linarith
    let S_right : Set (ℝ × ℝ) := Ioo (b₀ - η) b₀ ×ˢ Ioo 0 (2 * Real.pi)
    have hS_right_sub : S_right ⊆ R₀ := prod_mono (Ioo_subset_Ioo (by linarith) le_rfl) Subset.rfl
    have hS_right_meas : MeasurableSet S_right := measurableSet_Ioo.prod measurableSet_Ioo
    let μx2 : Measure ℝ := volume.restrict (Ioo (b₀ - η) b₀)
    have : IsFiniteMeasure μx2 :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have hS_right_prod : volume.restrict S_right = μx2.prod μτ := by
      dsimp [S_right, μx2, μτ]; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    let Err_R : ℝ × ℝ → ℝ := fun p ↦
      K_R *
        (|TauCeti.W1p.value w (Ψ p)| + C_lin * (r₂ - Real.exp p.1)) *
        ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖
    have hw_S_right : MemLp (fun p : ℝ × ℝ ↦ TauCeti.W1p.value w (Ψ p)) 2
        (volume.restrict S_right) :=
      hw_R₀.mono_measure (Measure.restrict_mono hS_right_sub le_rfl)
    have hDuI_S_right : MemLp (fun p : ℝ × ℝ ↦ Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I) 2
        (volume.restrict S_right) :=
      hDuI_R₀.mono_measure (Measure.restrict_mono hS_right_sub le_rfl)
    have hErr_R_int : Integrable Err_R (μx2.prod μτ) := by
      have hw_prod : MemLp (fun p : ℝ × ℝ ↦ TauCeti.W1p.value w (Ψ p)) 2 (μx2.prod μτ) :=
        hS_right_prod ▸ hw_S_right
      have hDuI_prod : MemLp (fun p : ℝ × ℝ ↦ Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I) 2 (μx2.prod μτ) :=
        hS_right_prod ▸ hDuI_S_right
      have h1 : Integrable (fun p ↦
          |TauCeti.W1p.value w (Ψ p)| * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) (μx2.prod μτ) :=
        hw_prod.norm.integrable_mul hDuI_prod.norm
      have h2 : Integrable (fun p ↦
          (r₂ - Real.exp p.1) * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) (μx2.prod μτ) := by
        refine (hDuI_prod.norm.integrable one_le_two).bdd_mul
          (c := r₂ - Real.exp (b₀ - η))
          (continuous_const.sub (Real.continuous_exp.comp continuous_fst)).aestronglyMeasurable ?_
        rw [← hS_right_prod]
        filter_upwards [ae_restrict_mem hS_right_meas] with p ⟨hx, _⟩
        have hexp_le : Real.exp p.1 ≤ r₂ := ((Real.lt_log_iff_exp_lt hr₂).mp hx.2).le
        have hexp_ge : Real.exp (b₀ - η) ≤ Real.exp p.1 := Real.exp_le_exp.mpr hx.1.le
        rw [Real.norm_of_nonneg (sub_nonneg.mpr hexp_le)]
        linarith
      simpa only [Err_R, Pi.add_apply, mul_add, add_mul, mul_assoc] using
        ((h1.add (h2.const_mul C_lin)).const_mul K_R)
    have h_ae_x : ∀ᵐ x ∂μx2, |I_bdry x - RHS| ≤ ∫ τ in Ioo 0 (2 * Real.pi), Err_R (x, τ) := by
      have hsub_x : Ioo (b₀ - η) b₀ ⊆ Ioo a₀ b₀ := Ioo_subset_Ioo (by linarith) le_rfl
      have h_ang := ae_restrict_of_ae_restrict_of_subset hsub_x
        (ae_integral_im_deriv_div_strip_eq_two_pi_mul_deg hh)
      have hmaps_prod : ∀ᵐ p ∂(μx0.prod μτ), h (Ψ p) ∈ closedAnnulus R₁ R₂ := by rwa [← hR₀_prod]
      have hw_prod : ∀ᵐ p ∂(μx0.prod μτ),
          TauCeti.W1p.value w (Ψ p) = ‖h (Ψ p)‖ - annularLinearProfile r₁ r₂ R₁ R₂ (Ψ p) := by
        rwa [← hR₀_prod]
      have h_maps_x :=
        ae_restrict_of_ae_restrict_of_subset hsub_x (Measure.ae_ae_of_ae_prod hmaps_prod)
      have h_w_x :=
        ae_restrict_of_ae_restrict_of_subset hsub_x (Measure.ae_ae_of_ae_prod hw_prod)
      have h_err_x := hErr_R_int.prod_right_ae
      have h_bdry_x := ae_restrict_of_ae_restrict_of_subset hsub_x hbdry_prod_int.prod_right_ae
      have h_div_x := ae_restrict_of_ae_restrict_of_subset hsub_x hdiv_prod_int.prod_right_ae
      filter_upwards [h_ang, h_maps_x, h_w_x, h_err_x, h_bdry_x, h_div_x,
        ae_restrict_mem measurableSet_Ioo]
        with x hx_ang hx_maps hx_w hx_err hx_bdry hx_div hx_mem
      have hRHS_eq : RHS = ∫ τ in Ioo 0 (2 * Real.pi),
          I_val * (Du ((x : ℂ) + (τ : ℂ) * I) I / h (Ψ (x, τ))).im := by
        dsimp only [RHS, Du, Ψ]
        rw [integral_const_mul, hx_ang]
        ring
      have h_pt_τ : ∀ᵐ (τ : ℝ) ∂volume.restrict (Ioo 0 (2 * Real.pi)),
          |(Du ((x : ℂ) + (τ : ℂ) * I) I * starRingEnd ℂ (V (h (Ψ (x, τ))))).im -
            I_val * (Du ((x : ℂ) + (τ : ℂ) * I) I / h (Ψ (x, τ))).im| ≤ Err_R (x, τ) := by
        filter_upwards [hx_maps, hx_w] with τ hzm hzw
        set z := h (Ψ (x, τ))
        have hz_lo : R₁ ≤ ‖z‖ := (mem_closedAnnulus.mp hzm).1
        have hz_hi : ‖z‖ ≤ R₂ := (mem_closedAnnulus.mp hzm).2
        have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hR₁ hz_lo
        have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
        let z₂ : ℂ := ((R₂ / ‖z‖ : ℝ) : ℂ) * z
        have hz₂_norm : ‖z₂‖ = R₂ := by
          simp [z₂, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₂,
            div_mul_cancel₀ _ hz_pos.ne']
        have hVz₂ : V z₂ = (((R₂ ^ 2)⁻¹ * I_val : ℝ) : ℂ) * z₂ := hV_R2 z₂ hz₂_norm
        have hVz₂_im : (Du ((x : ℂ) + (τ : ℂ) * I) I * starRingEnd ℂ (V z₂)).im =
            I_val * (‖z‖ / R₂) * (Du ((x : ℂ) + (τ : ℂ) * I) I / z).im := by
          have hVz₂_eq : V z₂ = (((R₂ ^ 2)⁻¹ * I_val * (R₂ / ‖z‖) : ℝ) : ℂ) * z := by
            rw [hVz₂]; dsimp only [z₂]; push_cast; ring
          rw [hVz₂_eq, map_mul, Complex.conj_ofReal, ← mul_assoc, mul_comm _ (ofReal _),
            mul_assoc, Complex.real_smul.symm, smul_im, smul_eq_mul,
            im_mul_conj_eq_norm_sq_mul_im_div _ hz_ne]
          field_simp [hR₂.ne', hz_pos.ne']
        have hVz_lip : ‖V z - V z₂‖ ≤ (C_V : ℝ) * |‖z‖ - R₂| := by
          have h_ed := hC_V z z₂
          rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul C_V.coe_nonneg,
            ENNReal.ofReal_le_ofReal_iff (mul_nonneg C_V.coe_nonneg dist_nonneg)] at h_ed
          calc ‖V z - V z₂‖ = dist (V z) (V z₂) := (dist_eq_norm _ _).symm
            _ ≤ (C_V : ℝ) * dist z z₂ := h_ed
            _ = (C_V : ℝ) * ‖z - z₂‖ := by rw [dist_eq_norm]
            _ = (C_V : ℝ) * |‖z‖ - R₂| := by rw [radial_proj_dist_eq hz_ne R₂]
        have hdiff_r2 : |‖z‖ - R₂| ≤
            |TauCeti.W1p.value w (Ψ (x, τ))| + C_lin * (r₂ - Real.exp x) := by
          have hid : ‖z‖ - R₂ =
              TauCeti.W1p.value w (Ψ (x, τ)) - ((R₂ - R₁) / (r₂ - r₁)) * (r₂ - Real.exp x) := by
            have hnorm_Ψ : ‖Ψ (x, τ)‖ = Real.exp x := norm_exp_strip x τ
            rw [hzw, annularLinearProfile_def, hnorm_Ψ]
            field_simp [(sub_ne_zero.mpr hr.ne')]
            ring
          rw [hid]
          calc |TauCeti.W1p.value w (Ψ (x, τ)) - ((R₂ - R₁) / (r₂ - r₁)) * (r₂ - Real.exp x)|
              ≤ |TauCeti.W1p.value w (Ψ (x, τ))| +
                  |((R₂ - R₁) / (r₂ - r₁)) * (r₂ - Real.exp x)| := abs_sub _ _
            _ = |TauCeti.W1p.value w (Ψ (x, τ))| + C_lin * (r₂ - Real.exp x) := by
                have hexp_le : Real.exp x ≤ r₂ := ((Real.lt_log_iff_exp_lt hr₂).mp hx_mem.2).le
                rw [abs_mul, abs_div, abs_of_pos (sub_pos.mpr hr),
                  abs_of_nonneg (sub_nonneg.mpr hexp_le)]
        have hterm1 : |(Du ((x : ℂ) + (τ : ℂ) * I) I * starRingEnd ℂ (V z - V z₂)).im| ≤
            (C_V : ℝ) * |‖z‖ - R₂| * ‖Du ((x : ℂ) + (τ : ℂ) * I) I‖ := by
          calc |(Du ((x : ℂ) + (τ : ℂ) * I) I * starRingEnd ℂ (V z - V z₂)).im|
              ≤ ‖Du ((x : ℂ) + (τ : ℂ) * I) I * starRingEnd ℂ (V z - V z₂)‖ := abs_im_le_norm _
            _ = ‖Du ((x : ℂ) + (τ : ℂ) * I) I‖ * ‖V z - V z₂‖ := by rw [norm_mul, norm_conj]
            _ ≤ ‖Du ((x : ℂ) + (τ : ℂ) * I) I‖ * ((C_V : ℝ) * |‖z‖ - R₂|) :=
                mul_le_mul_of_nonneg_left hVz_lip (norm_nonneg _)
            _ = (C_V : ℝ) * |‖z‖ - R₂| * ‖Du ((x : ℂ) + (τ : ℂ) * I) I‖ := by ring
        have hterm2 : |I_val * (‖z‖ / R₂ - 1) * (Du ((x : ℂ) + (τ : ℂ) * I) I / z).im| ≤
            (|I_val| / (R₁ * R₂)) * |‖z‖ - R₂| * ‖Du ((x : ℂ) + (τ : ℂ) * I) I‖ := by
          have hnorm_sub : |‖z‖ / R₂ - 1| = |‖z‖ - R₂| / R₂ := by
            have h1 : ‖z‖ / R₂ - 1 = (‖z‖ - R₂) / R₂ := by field_simp [hR₂.ne']
            rw [h1, abs_div, abs_of_pos hR₂]
          have him_div : |(Du ((x : ℂ) + (τ : ℂ) * I) I / z).im| ≤
              ‖Du ((x : ℂ) + (τ : ℂ) * I) I‖ / R₁ := by
            calc |(Du ((x : ℂ) + (τ : ℂ) * I) I / z).im|
                ≤ ‖Du ((x : ℂ) + (τ : ℂ) * I) I / z‖ := abs_im_le_norm _
              _ = ‖Du ((x : ℂ) + (τ : ℂ) * I) I‖ / ‖z‖ := norm_div _ _
              _ ≤ ‖Du ((x : ℂ) + (τ : ℂ) * I) I‖ / R₁ :=
                  div_le_div_of_nonneg_left (norm_nonneg _) hR₁ hz_lo
          calc |I_val * (‖z‖ / R₂ - 1) * (Du ((x : ℂ) + (τ : ℂ) * I) I / z).im|
              = |I_val| * |‖z‖ / R₂ - 1| * |(Du ((x : ℂ) + (τ : ℂ) * I) I / z).im| := by
                simp only [abs_mul]
            _ ≤ |I_val| * (|‖z‖ - R₂| / R₂) * (‖Du ((x : ℂ) + (τ : ℂ) * I) I‖ / R₁) := by
                rw [hnorm_sub]; gcongr
            _ = (|I_val| / (R₁ * R₂)) * |‖z‖ - R₂| * ‖Du ((x : ℂ) + (τ : ℂ) * I) I‖ := by
                field_simp [hR₁.ne', hR₂.ne']
        have hsplit_im : (Du ((x : ℂ) + (τ : ℂ) * I) I * starRingEnd ℂ (V z)).im -
            I_val * (Du ((x : ℂ) + (τ : ℂ) * I) I / z).im =
            (Du ((x : ℂ) + (τ : ℂ) * I) I * starRingEnd ℂ (V z - V z₂)).im +
              I_val * (‖z‖ / R₂ - 1) * (Du ((x : ℂ) + (τ : ℂ) * I) I / z).im := by
          have h1 : V z = (V z - V z₂) + V z₂ := by ring
          conv_lhs => rw [h1, map_add, mul_add, add_im, hVz₂_im]
          ring
        dsimp only [Err_R, K_R]
        calc |(Du ((x : ℂ) + (τ : ℂ) * I) I * starRingEnd ℂ (V z)).im -
                I_val * (Du ((x : ℂ) + (τ : ℂ) * I) I / z).im|
            ≤ |(Du ((x : ℂ) + (τ : ℂ) * I) I * starRingEnd ℂ (V z - V z₂)).im| +
                |I_val * (‖z‖ / R₂ - 1) * (Du ((x : ℂ) + (τ : ℂ) * I) I / z).im| := by
              rw [hsplit_im]; exact abs_add_le _ _
          _ ≤ (C_V : ℝ) * |‖z‖ - R₂| * ‖Du ((x : ℂ) + (τ : ℂ) * I) I‖ +
                (|I_val| / (R₁ * R₂)) * |‖z‖ - R₂| * ‖Du ((x : ℂ) + (τ : ℂ) * I) I‖ :=
              add_le_add hterm1 hterm2
          _ = ((C_V : ℝ) + |I_val| / (R₁ * R₂)) * |‖z‖ - R₂| *
                ‖Du ((x : ℂ) + (τ : ℂ) * I) I‖ := by ring
          _ ≤ ((C_V : ℝ) + |I_val| / (R₁ * R₂)) *
                (|TauCeti.W1p.value w (Ψ (x, τ))| + C_lin * (r₂ - Real.exp x)) *
                ‖Du ((x : ℂ) + (τ : ℂ) * I) I‖ := by gcongr
      dsimp only [I_bdry]
      rw [hRHS_eq, ← integral_sub hx_bdry hx_div]
      calc |∫ τ in Ioo 0 (2 * Real.pi),
              ((Du ((x : ℂ) + (τ : ℂ) * I) I * starRingEnd ℂ (V (h (Ψ (x, τ))))).im -
                I_val * (Du ((x : ℂ) + (τ : ℂ) * I) I / h (Ψ (x, τ))).im)|
          ≤ ∫ τ in Ioo 0 (2 * Real.pi),
              |(Du ((x : ℂ) + (τ : ℂ) * I) I * starRingEnd ℂ (V (h (Ψ (x, τ))))).im -
                I_val * (Du ((x : ℂ) + (τ : ℂ) * I) I / h (Ψ (x, τ))).im| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ τ in Ioo 0 (2 * Real.pi), Err_R (x, τ) :=
            integral_mono_ae (hx_bdry.sub hx_div).norm hx_err h_pt_τ
    have hint_S_right : (∫ p in S_right, Err_R p) ≤
        K_R *
          (η * Real.sqrt (1 / 2 : ℝ) *
            Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
            ‖TauCeti.W1p.gradient w‖ +
          C_lin * (r₂ - Real.exp (b₀ - η)) * Real.sqrt (2 * Real.pi * η) *
            Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2)) := by
      have hw_sq_int : IntegrableOn (fun p ↦ (TauCeti.W1p.value w (Ψ p)) ^ 2) S_right volume := by
        simpa only [IntegrableOn, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
          using hw_S_right.integrable_norm_rpow (by norm_num) (by norm_num)
      have hDuI_sq_right : IntegrableOn (fun p ↦
          ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) S_right volume :=
        hDuI_sq_int.mono_set hS_right_sub
      have hcs1 : (∫ p in S_right,
          |TauCeti.W1p.value w (Ψ p)| * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) ≤
          η * Real.sqrt (1 / 2 : ℝ) *
            Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
            ‖TauCeti.W1p.gradient w‖ := by
        have hcs := cauchy_schwarz_setIntegral_mul hw_S_right.aestronglyMeasurable
          hDuI_S_right.aestronglyMeasurable.norm hw_sq_int
          (by simpa using hDuI_sq_right)
        simp_rw [abs_norm] at hcs
        have hw_bnd := (w1p0_annulus_strip_sq_bound hr₁ hr hw0 hη0 hη_lt).2
        have hprod_le : (∫ p in S_right,
            |TauCeti.W1p.value w (Ψ p)| * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) ^ 2 ≤
            (η * Real.sqrt (1 / 2 : ℝ) *
              Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
              ‖TauCeti.W1p.gradient w‖) ^ 2 := by
          have hsq1 : (η * Real.sqrt (1 / 2 : ℝ) *
              Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
              ‖TauCeti.W1p.gradient w‖) ^ 2 =
              ((η ^ 2 / 2) * ‖TauCeti.W1p.gradient w‖ ^ 2) *
                (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) := by
            calc (η * Real.sqrt (1 / 2 : ℝ) *
                  Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
                  ‖TauCeti.W1p.gradient w‖) ^ 2
                = η ^ 2 * (Real.sqrt (1 / 2 : ℝ)) ^ 2 *
                    (Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2)) ^ 2 *
                    ‖TauCeti.W1p.gradient w‖ ^ 2 := by ring
              _ = η ^ 2 * (1 / 2 : ℝ) *
                    (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
                    ‖TauCeti.W1p.gradient w‖ ^ 2 := by
                  rw [Real.sq_sqrt (by positivity),
                    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
              _ = ((η ^ 2 / 2) * ‖TauCeti.W1p.gradient w‖ ^ 2) *
                    (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) := by ring
          rw [hsq1]
          exact hcs.trans (mul_le_mul_of_nonneg_right hw_bnd
            (integral_nonneg fun _ ↦ sq_nonneg _))
        exact le_of_sq_le_sq hprod_le (by positivity)
      have hcs2 : (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) ≤
          Real.sqrt (2 * Real.pi * η) *
            Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) := by
        have hcs := cauchy_schwarz_setIntegral_mul
          (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ × ℝ ↦ (1 : ℝ)) _)
          hDuI_S_right.aestronglyMeasurable.norm
          (integrableOn_const (by
            dsimp [S_right]; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
              Real.volume_Ioo]
            exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne))
          (by simpa using hDuI_sq_right)
        simp only [abs_one, one_mul, one_pow, abs_norm] at hcs
        rw [setIntegral_const, Measure.real] at hcs
        have hvol : (volume S_right).toReal = 2 * Real.pi * η := by
          dsimp [S_right]
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
            ENNReal.toReal_mul, sub_zero, ENNReal.toReal_ofReal (by linarith),
            ENNReal.toReal_ofReal Real.two_pi_pos.le]
          ring
        rw [hvol, smul_eq_mul, mul_one] at hcs
        have hprod_le : (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) ^ 2 ≤
            (Real.sqrt (2 * Real.pi * η) *
              Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
          exact hcs
        exact le_of_sq_le_sq hprod_le (by positivity)
      have hint1 : IntegrableOn (fun p ↦
          |TauCeti.W1p.value w (Ψ p)| * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) S_right volume :=
        hw_S_right.norm.integrable_mul hDuI_S_right.norm
      have hint2 : IntegrableOn (fun p ↦
          C_lin * (r₂ - Real.exp (b₀ - η)) *
            ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) S_right volume := by
        rw [IntegrableOn, hS_right_prod]
        exact ((hS_right_prod ▸ hDuI_S_right).norm.integrable one_le_two).const_mul _
      have hpt_split : ∀ᵐ p ∂volume.restrict S_right,
          Err_R p ≤ K_R *
            (|TauCeti.W1p.value w (Ψ p)| * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ +
              C_lin * (r₂ - Real.exp (b₀ - η)) * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) := by
        filter_upwards [ae_restrict_mem hS_right_meas] with p ⟨hx, _⟩
        dsimp only [Err_R]
        have hexp_ge : Real.exp (b₀ - η) ≤ Real.exp p.1 := Real.exp_le_exp.mpr hx.1.le
        have hmul_le : C_lin * (r₂ - Real.exp p.1) ≤ C_lin * (r₂ - Real.exp (b₀ - η)) :=
          mul_le_mul_of_nonneg_left (by linarith) hC_lin_nn
        have hsum_le : |TauCeti.W1p.value w (Ψ p)| + C_lin * (r₂ - Real.exp p.1) ≤
            |TauCeti.W1p.value w (Ψ p)| + C_lin * (r₂ - Real.exp (b₀ - η)) := by linarith
        calc K_R * (|TauCeti.W1p.value w (Ψ p)| + C_lin * (r₂ - Real.exp p.1)) *
              ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖
            ≤ K_R * (|TauCeti.W1p.value w (Ψ p)| + C_lin * (r₂ - Real.exp (b₀ - η))) *
                ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ := by gcongr
          _ = K_R * (|TauCeti.W1p.value w (Ψ p)| * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ +
                C_lin * (r₂ - Real.exp (b₀ - η)) * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) := by ring
      calc ∫ p in S_right, Err_R p
          ≤ ∫ p in S_right, K_R *
              (|TauCeti.W1p.value w (Ψ p)| * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ +
                C_lin * (r₂ - Real.exp (b₀ - η)) * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) :=
            integral_mono_ae (hS_right_prod ▸ hErr_R_int) ((hint1.add hint2).const_mul _) hpt_split
        _ = K_R * ((∫ p in S_right,
              |TauCeti.W1p.value w (Ψ p)| * ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) +
              C_lin * (r₂ - Real.exp (b₀ - η)) *
                ∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) := by
            rw [integral_const_mul, integral_add hint1 hint2, integral_const_mul]
        _ ≤ K_R *
              (η * Real.sqrt (1 / 2 : ℝ) *
                Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
                ‖TauCeti.W1p.gradient w‖ +
              C_lin * (r₂ - Real.exp (b₀ - η)) * Real.sqrt (2 * Real.pi * η) *
                Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2)) := by
            have hexp_le2 : Real.exp (b₀ - η) ≤ r₂ := by
              rw [← Real.exp_log hr₂]; exact Real.exp_le_exp.mpr (by linarith)
            have hterm2_le : C_lin * (r₂ - Real.exp (b₀ - η)) *
                (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖) ≤
                C_lin * (r₂ - Real.exp (b₀ - η)) * Real.sqrt (2 * Real.pi * η) *
                  Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) := by
              calc C_lin * (r₂ - Real.exp (b₀ - η)) *
                    (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖)
                  ≤ C_lin * (r₂ - Real.exp (b₀ - η)) *
                      (Real.sqrt (2 * Real.pi * η) *
                        Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2)) :=
                    mul_le_mul_of_nonneg_left hcs2 (mul_nonneg hC_lin_nn (sub_nonneg.mpr hexp_le2))
                _ = C_lin * (r₂ - Real.exp (b₀ - η)) * Real.sqrt (2 * Real.pi * η) *
                      Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) := by ring
            exact mul_le_mul_of_nonneg_left (add_le_add hcs1 hterm2_le) hK_R_nn
    have h_avg2 : η⁻¹ * (∫ x in Ioo (b₀ - η) b₀, |I_bdry x - RHS|) ≤
        η⁻¹ * (∫ p in S_right, Err_R p) := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hη0.le)
      have hsub_x : Ioo (b₀ - η) b₀ ⊆ Ioo a₀ b₀ := Ioo_subset_Ioo (by linarith) le_rfl
      calc ∫ x in Ioo (b₀ - η) b₀, |I_bdry x - RHS|
          ≤ ∫ x in Ioo (b₀ - η) b₀, ∫ τ in Ioo 0 (2 * Real.pi), Err_R (x, τ) :=
            integral_mono_ae
              (((hI_int.mono_set hsub_x).sub (integrableOn_const (by simp [Real.volume_Ioo]))).norm)
              hErr_R_int.integral_prod_left h_ae_x
        _ = ∫ p in S_right, Err_R p := by
            rw [hS_right_prod]; exact (MeasureTheory.integral_prod _ hErr_R_int).symm
    refine h_avg2.trans ((mul_le_mul_of_nonneg_left hint_S_right (inv_nonneg.mpr hη0.le)).trans ?_)
    have hcancel : η⁻¹ * η = 1 := inv_mul_cancel₀ hη0.ne'
    have hdiv_eq : η⁻¹ * (r₂ - Real.exp (b₀ - η)) = (r₂ - Real.exp (b₀ - η)) / η := by
      rw [div_eq_inv_mul]
    have halg : η⁻¹ * (K_R *
          (η * Real.sqrt (1 / 2 : ℝ) *
            Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
            ‖TauCeti.W1p.gradient w‖ +
          C_lin * (r₂ - Real.exp (b₀ - η)) * Real.sqrt (2 * Real.pi * η) *
            Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2))) =
        K_R *
          (Real.sqrt (1 / 2 : ℝ) *
            Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
            ‖TauCeti.W1p.gradient w‖ +
          C_lin * ((r₂ - Real.exp (b₀ - η)) / η) * Real.sqrt (2 * Real.pi * η) *
            Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2)) := by
      calc η⁻¹ * (K_R *
            (η * Real.sqrt (1 / 2 : ℝ) *
              Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
              ‖TauCeti.W1p.gradient w‖ +
            C_lin * (r₂ - Real.exp (b₀ - η)) * Real.sqrt (2 * Real.pi * η) *
              Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2)))
          = K_R *
              ((η⁻¹ * η) * Real.sqrt (1 / 2 : ℝ) *
                Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
                ‖TauCeti.W1p.gradient w‖ +
              C_lin * (η⁻¹ * (r₂ - Real.exp (b₀ - η))) * Real.sqrt (2 * Real.pi * η) *
                Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2)) := by ring
        _ = K_R *
              (Real.sqrt (1 / 2 : ℝ) *
                Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
                ‖TauCeti.W1p.gradient w‖ +
              C_lin * ((r₂ - Real.exp (b₀ - η)) / η) * Real.sqrt (2 * Real.pi * η) *
                Real.sqrt (∫ p in S_right, ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2)) := by
            rw [hcancel, one_mul, hdiv_eq]
    exact halg.le
  let η : ℕ → ℝ := fun n ↦ (b₀ - a₀) / (4 * ((n : ℝ) + 2))
  have hη_pos : ∀ n : ℕ, 0 < η n := fun n ↦ div_pos (sub_pos.mpr ha₀) (by positivity)
  have hη_half : ∀ n : ℕ, η n < (b₀ - a₀) / 2 := fun n ↦ by
    dsimp [η]
    have hm_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sub_pos.mpr ha₀, n.cast_nonneg' (α := ℝ)]
  have hη_tend : Tendsto η atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (4 : ℝ) * ((n : ℝ) + 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity)
    simpa [η] using tendsto_const_nhds.div_atTop h1
  have ha_spec : ∀ n : ℕ, ∃ a₁ ∈ E ∩ Ioo a₀ (a₀ + η n),
      |I_bdry a₁| ≤ (η n)⁻¹ * ∫ x in Ioo a₀ (a₀ + η n), |I_bdry x| := fun n ↦ by
    have hsub : Ioo a₀ (a₀ + η n) ⊆ Ioo a₀ b₀ := Ioo_subset_Ioo le_rfl (by linarith [hη_half n])
    simpa [add_sub_cancel_left] using exists_mem_inter_Ioo_abs_le_avg
      (lt_add_of_pos_right a₀ (hη_pos n))
      (ae_restrict_of_ae_restrict_of_subset hsub hE_ae) (hI_int.mono_set hsub)
  choose a ha_mem ha_le using ha_spec
  have hb_spec : ∀ n : ℕ, ∃ b₁ ∈ E ∩ Ioo (b₀ - η n) b₀,
      |I_bdry b₁ - RHS| ≤ (η n)⁻¹ * ∫ x in Ioo (b₀ - η n) b₀, |I_bdry x - RHS| := fun n ↦ by
    have hsub : Ioo (b₀ - η n) b₀ ⊆ Ioo a₀ b₀ := Ioo_subset_Ioo (by linarith [hη_half n]) le_rfl
    have hsub_eq : b₀ - (b₀ - η n) = η n := by ring
    simpa [hsub_eq] using exists_mem_inter_Ioo_abs_le_avg
      (sub_lt_self b₀ (hη_pos n))
      (ae_restrict_of_ae_restrict_of_subset hsub hE_ae)
      ((hI_int.mono_set hsub).sub (integrableOn_const (by simp [Real.volume_Ioo])))
  choose b hb_mem hb_le using hb_spec
  have hab : ∀ n : ℕ, a n < b n := fun n ↦ by
    linarith [(ha_mem n).2.2, (hb_mem n).2.1, hη_half n]
  have ha_tend : Tendsto a atTop (𝓝 a₀) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hη_tend)
      (fun n ↦ (ha_mem n).2.1.le) (fun n ↦ (ha_mem n).2.2.le)
  have hb_tend : Tendsto b atTop (𝓝 b₀) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hη_tend) tendsto_const_nhds
      (fun n ↦ (hb_mem n).2.1.le) (fun n ↦ (hb_mem n).2.2.le)
  have hDuI_left_tend : Tendsto (fun n ↦
      ∫ p in Ioo a₀ (a₀ + η n) ×ˢ Ioo 0 (2 * Real.pi),
        ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) atTop (𝓝 0) :=
    tendsto_setIntegral_left_strip_zero ha₀ hη_pos hη_half hη_tend (fun _ ↦ sq_nonneg _) hDuI_sq_int
  have hDuI_right_tend : Tendsto (fun n ↦
      ∫ p in Ioo (b₀ - η n) b₀ ×ˢ Ioo 0 (2 * Real.pi),
        ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) atTop (𝓝 0) :=
    tendsto_setIntegral_right_strip_zero ha₀ hη_pos hη_half hη_tend (fun _ ↦ sq_nonneg _)
      hDuI_sq_int
  have hslope_L : Tendsto (fun n ↦ (Real.exp (a₀ + η n) - r₁) / η n) atTop (𝓝 r₁) := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (a₀ + t)) r₁ 0 := by
      have h1 := (Real.hasDerivAt_exp (a₀ + 0)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_add a₀)
      simpa [Function.comp_def, a₀, Real.exp_log hr₁] using h1
    have hlim := hd.tendsto_slope_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hη_tend
        (Eventually.of_forall fun n ↦ (hη_pos n).ne'))
    refine hlim.congr fun n ↦ ?_
    simp [a₀, Real.exp_log hr₁, div_eq_inv_mul]
  have hslope_R : Tendsto (fun n ↦ (r₂ - Real.exp (b₀ - η n)) / η n) atTop (𝓝 r₂) := by
    have hd : HasDerivAt (fun t : ℝ ↦ -Real.exp (b₀ - t)) r₂ 0 := by
      convert ((Real.hasDerivAt_exp (b₀ - 0)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_sub b₀)).neg using 1
      · rfl
      · simp [b₀, Real.exp_log hr₂]
    have hlim := hd.tendsto_slope_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hη_tend
        (Eventually.of_forall fun n ↦ (hη_pos n).ne'))
    refine hlim.congr fun n ↦ ?_
    change (η n)⁻¹ * (-Real.exp (b₀ - (0 + η n)) - -Real.exp (b₀ - 0)) =
      (r₂ - Real.exp (b₀ - η n)) / η n
    rw [zero_add, sub_zero]
    simp only [b₀, Real.exp_log hr₂]
    ring
  have ha_bdry_lim : Tendsto (fun n ↦ I_bdry (a n)) atTop (𝓝 0) := by
    let U_L : ℕ → ℝ := fun n ↦ (C_V : ℝ) *
      (Real.sqrt (1 / 2 : ℝ) *
        Real.sqrt (∫ p in Ioo a₀ (a₀ + η n) ×ˢ Ioo 0 (2 * Real.pi),
          ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
        ‖TauCeti.W1p.gradient w‖ +
      C_lin * ((Real.exp (a₀ + η n) - r₁) / η n) * Real.sqrt (2 * Real.pi * η n) *
        Real.sqrt (∫ p in Ioo a₀ (a₀ + η n) ×ˢ Ioo 0 (2 * Real.pi),
          ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2))
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (g := U_L) (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) ?_)
    · rw [sub_zero, Real.norm_eq_abs]
      exact (ha_le n).trans (h_left_avg (hη_pos n) (hη_half n))
    · have hrt1 : Tendsto (fun n ↦ Real.sqrt (∫ p in Ioo a₀ (a₀ + η n) ×ˢ Ioo 0 (2 * Real.pi),
          ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2)) atTop (𝓝 0) := by
        have h := Real.continuous_sqrt.continuousAt.tendsto.comp hDuI_left_tend
        rw [Real.sqrt_zero] at h
        exact h
      have hrt2 : Tendsto (fun n ↦ Real.sqrt (2 * Real.pi * η n)) atTop (𝓝 0) := by
        have h := Real.continuous_sqrt.continuousAt.tendsto.comp (hη_tend.const_mul (2 * Real.pi))
        rw [mul_zero, Real.sqrt_zero] at h
        exact h
      have h0 : Tendsto U_L atTop (𝓝 ((C_V : ℝ) *
            (Real.sqrt (1 / 2 : ℝ) * 0 * ‖TauCeti.W1p.gradient w‖ +
              C_lin * r₁ * 0 * 0))) :=
        (((hrt1.const_mul _).mul_const _).add
          (((hslope_L.const_mul C_lin).mul hrt2).mul hrt1)).const_mul _
      simpa using h0
  have hb_bdry_lim : Tendsto (fun n ↦ I_bdry (b n)) atTop (𝓝 RHS) := by
    let U_R : ℕ → ℝ := fun n ↦ K_R *
      (Real.sqrt (1 / 2 : ℝ) *
        Real.sqrt (∫ p in Ioo (b₀ - η n) b₀ ×ˢ Ioo 0 (2 * Real.pi),
          ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2) *
        ‖TauCeti.W1p.gradient w‖ +
      C_lin * ((r₂ - Real.exp (b₀ - η n)) / η n) * Real.sqrt (2 * Real.pi * η n) *
        Real.sqrt (∫ p in Ioo (b₀ - η n) b₀ ×ˢ Ioo 0 (2 * Real.pi),
          ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2))
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (g := U_R) (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) ?_)
    · rw [Real.norm_eq_abs]
      exact (hb_le n).trans (h_right_avg (hη_pos n) (hη_half n))
    · have hrt1 : Tendsto (fun n ↦ Real.sqrt (∫ p in Ioo (b₀ - η n) b₀ ×ˢ Ioo 0 (2 * Real.pi),
          ‖Du ((p.1 : ℂ) + (p.2 : ℂ) * I) I‖ ^ 2)) atTop (𝓝 0) := by
        have h := Real.continuous_sqrt.continuousAt.tendsto.comp hDuI_right_tend
        rw [Real.sqrt_zero] at h
        exact h
      have hrt2 : Tendsto (fun n ↦ Real.sqrt (2 * Real.pi * η n)) atTop (𝓝 0) := by
        have h := Real.continuous_sqrt.continuousAt.tendsto.comp (hη_tend.const_mul (2 * Real.pi))
        rw [mul_zero, Real.sqrt_zero] at h
        exact h
      have h0 : Tendsto U_R atTop (𝓝 (K_R *
            (Real.sqrt (1 / 2 : ℝ) * 0 * ‖TauCeti.W1p.gradient w‖ +
              C_lin * r₂ * 0 * 0))) :=
        (((hrt1.const_mul _).mul_const _).add
          (((hslope_R.const_mul C_lin).mul hrt2).mul hrt1)).const_mul _
      simpa using h0
  have hlhs_tend : Tendsto (fun n ↦ ∫ p in Ioo (a n) (b n) ×ˢ Ioo 0 (2 * Real.pi), G p)
      atTop (𝓝 (∫ p in R₀, G p)) := by
    let G_n : ℕ → ℝ × ℝ → ℝ := fun n p ↦ (Ioo (a n) (b n) ×ˢ Ioo 0 (2 * Real.pi)).indicator G p
    have h_eq : ∀ n, (∫ p in Ioo (a n) (b n) ×ˢ Ioo 0 (2 * Real.pi), G p) =
        ∫ p in R₀, G_n n p := fun n ↦ by
      have hsub : Ioo (a n) (b n) ×ˢ Ioo 0 (2 * Real.pi) ⊆ R₀ :=
        prod_mono (Ioo_subset_Ioo (ha_mem n).2.1.le (hb_mem n).2.2.le) Subset.rfl
      symm
      rw [setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), inter_eq_right.mpr hsub]
    simp_rw [h_eq]
    refine tendsto_integral_of_dominated_convergence (fun p ↦ |G p|)
      (fun n ↦ hG_int.aestronglyMeasurable.indicator (measurableSet_Ioo.prod measurableSet_Ioo))
      hG_int.norm
      (fun n ↦ Eventually.of_forall fun p ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      by_cases hp : p ∈ Ioo (a n) (b n) ×ˢ Ioo 0 (2 * Real.pi) <;> simp [G_n, hp]
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p ⟨hx, hτ⟩
      refine tendsto_const_nhds.congr' ?_
      have h1 := (tendsto_order.mp ha_tend).2 p.1 hx.1
      have h2 := (tendsto_order.mp hb_tend).1 p.1 hx.2
      filter_upwards [h1, h2] with n hna hnb
      simp [G_n, indicator_of_mem, mem_prod, mem_Ioo, hna, hnb, hτ]
  have hstep : ∀ n : ℕ, (∫ p in Ioo (a n) (b n) ×ˢ Ioo 0 (2 * Real.pi), G p) =
      I_bdry (b n) - I_bdry (a n) := fun n ↦
    hE_piola (a n) (ha_mem n).1 (b n) (hb_mem n).1 (hab n)
  have hrhs_tend : Tendsto (fun n ↦ I_bdry (b n) - I_bdry (a n)) atTop (𝓝 RHS) := by
    simpa using hb_bdry_lim.sub ha_bdry_lim
  rw [hLHS_eq]
  exact tendsto_nhds_unique (hlhs_tend.congr fun n ↦ hstep n) hrhs_tend

end MainTheorem

end Papers.arxiv_2405_08902

end
