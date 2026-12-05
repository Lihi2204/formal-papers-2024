module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Normed.Operator.Mul
public import Papers.arxiv_2405_01441.GaussianKornCompact

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian Measure Comparison and Convolution Approximation of Symmetrized Gradients

Comparison bounds between the standard Gaussian measure and Lebesgue volume, commutation of smooth
bump-function convolution with the symmetrized gradient `symGrad`, and $L^2(\gamma)$ convergence
of Hilbert--Schmidt norms under symmetrized-gradient convergence, supporting Thomas A. Courtade and
Max Fathi, *Stability of the Poincaré--Korn inequality* (`arXiv:2405.01441v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01441.stdGaussian_le_volume`,
  `Papers.arxiv_2405_01441.volume_absolutelyContinuous_stdGaussian`: measure domination and
  mutual absolute continuity between `stdGaussian E` and Lebesgue measure `volume`.
- `Papers.arxiv_2405_01441.memLp_volume_of_memLp_stdGaussian_of_supported`: compactly supported
  $L^2(\gamma)$ fields belong to $L^2(\mathrm{volume})$.
- `Papers.arxiv_2405_01441.symGrad_convolution_eq`: commutation of `symGrad` with smooth
  bump-function convolution.
- `Papers.arxiv_2405_01441.tendsto_integral_eucHsSq_of_tendsto_eLpNorm_sub`: continuity of
  $\int \|\nabla_s f\|_{\mathrm{HS}}^2\,d\gamma$ in $L^2(\gamma)$.

## Source correspondence

- Section 1 (`main.tex` lines 105--110, Proposition 1 Part A): smooth approximation of $H^1(\gamma)$
  fields by $C^3_c$ fields.

## Formalization Notes

See `Papers/arxiv_2405_01441/PoincareKorn.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff Convolution ENNReal InnerProductSpace NNReal RealInnerProductSpace

section ConvolutionApprox

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pointwise domination of `stdGaussian E` by Lebesgue measure `volume`. -/
theorem stdGaussian_le_volume : stdGaussian E ≤ (volume : Measure E) := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm]
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [withDensity_apply _ hs]
  calc ∫⁻ x in s,
        ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖x‖ ^ 2 / 2)) ∂volume
      ≤ ∫⁻ _ in s, (1 : ℝ≥0∞) ∂volume := by
        refine setLIntegral_mono' hs fun x _ ↦ ?_
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpi : (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi])
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
        have hexp : Real.exp (-‖x‖ ^ 2 / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
            (by norm_num))
        exact (mul_le_mul_of_nonneg_right hpi (Real.exp_nonneg _)).trans (by simpa using hexp)
    _ = volume s := setLIntegral_one s

/-- Lebesgue measure `volume` is absolutely continuous with respect to `stdGaussian E`. -/
theorem volume_absolutelyContinuous_stdGaussian :
    (volume : Measure E) ≪ stdGaussian E := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm]
  intro s hs0
  obtain ⟨t, hst, ht_meas, ht0⟩ := exists_measurable_superset_of_null hs0
  rw [withDensity_apply _ ht_meas, lintegral_eq_zero_iff' (by fun_prop)] at ht0
  change ∀ᵐ x ∂volume.restrict t,
    ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-‖x‖ ^ 2 / 2)) = 0 at ht0
  rw [ae_restrict_iff' ht_meas] at ht0
  have hae : ∀ᵐ x ∂volume, x ∉ t := by
    filter_upwards [ht0] with x hx hxt
    have hval := hx hxt
    rw [ENNReal.ofReal_eq_zero] at hval
    have hpos : 0 < (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / 2) := by positivity
    linarith
  exact measure_mono_null hst (by simpa using ae_iff.mp hae)

/-- Any function in $L^2(\mathrm{stdGaussian}\ E)$ supported in a closed ball belongs to
$L^2(\mathrm{volume})$. -/
theorem memLp_volume_of_memLp_stdGaussian_of_supported {F : Type*}
    [NormedAddCommGroup F] {g : E → F} {R : ℝ}
    (hg_lp : MemLp g 2 (stdGaussian E))
    (hg_supp : ∀ x : E, x ∉ Metric.closedBall (0 : E) R → g x = 0) :
    MemLp g 2 volume := by
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    (hg_lp.aestronglyMeasurable.mono_ac volume_absolutelyContinuous_stdGaussian),
    ENNReal.toReal_ofNat]
  have hγ_fin : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂stdGaussian E < ⊤ := by
    simpa using (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hg_lp.aestronglyMeasurable).mp hg_lp.eLpNorm_lt_top
  have hdens_meas : AEMeasurable
      (fun x : E ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / 2))) volume := by fun_prop
  have hg_aem : AEMeasurable (fun x ↦ ‖g x‖ₑ ^ (2 : ℝ))
      (volume.withDensity fun x ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / 2))) := by
    rw [← TauCeti.Probability.stdGaussian_eq_withDensity_norm]
    exact hg_lp.aestronglyMeasurable.eNorm.pow_const _
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm,
    lintegral_withDensity_eq_lintegral_mul₀' hdens_meas hg_aem] at hγ_fin
  let R₀ : ℝ := max R 0
  let c₀ : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-R₀ ^ 2 / 2)
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_ne : ENNReal.ofReal c₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hc₀_pos).ne'
  have hc₀_top : ENNReal.ofReal c₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdom : ENNReal.ofReal c₀ * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume ≤
      ∫⁻ x, ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / 2)) * ‖g x‖ₑ ^ (2 : ℝ) ∂volume := by
    rw [← lintegral_const_mul' _ _ hc₀_top]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ Metric.closedBall (0 : E) R
    · rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hxR₀ : ‖x‖ ≤ R₀ := hx.trans (le_max_left R 0)
      have hsq : ‖x‖ ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxR₀ 2
      have hle : c₀ ≤ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖x‖ ^ 2 / 2) := by
        dsimp only [c₀]
        gcongr
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) (by positivity)
    · simp [hg_supp x hx]
  have hmul_lt : ENNReal.ofReal c₀ * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume < ⊤ :=
    hdom.trans_lt hγ_fin
  rcases ENNReal.mul_lt_top_iff.mp hmul_lt with ⟨_, hfin⟩ | h0 | h0
  · exact hfin
  · exact absurd h0 hc₀_ne
  · rw [h0]; simp

/-- Smooth bump convolution commutes with the symmetrized gradient `symGrad`. -/
theorem symGrad_convolution_eq (φ : ContDiffBump (0 : E)) {g : E → E}
    (hg_diff : Differentiable ℝ g) (hg_supp : HasCompactSupport g)
    (hg_sym : MemLp (symGrad g) 2 volume) (x₀ : E) :
    symGrad ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x₀ =
      ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] symGrad g) x₀ := by
  let ρ : E → ℝ := φ.normed volume
  have hρ_cs : HasCompactSupport ρ := φ.hasCompactSupport_normed
  have hρ_cd : ContDiff ℝ ∞ ρ := φ.contDiff_normed
  have hg_loc : LocallyIntegrable g volume := hg_diff.continuous.locallyIntegrable
  have hsym_loc : LocallyIntegrable (symGrad g) volume := hg_sym.locallyIntegrable one_le_two
  have hfderiv : fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x₀ =
      ((fderiv ℝ ρ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL E, volume] g) x₀) :=
    (hρ_cs.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (hρ_cd.of_le (by simp)) hg_loc x₀).fderiv
  let S : E →L[ℝ] E := (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] symGrad g) x₀
  have hsym_supp : HasCompactSupport (symGrad g) := by
    refine hg_supp.mono' fun x hx ↦ ?_
    by_contra hx'
    have hf0 : fderiv ℝ g x = 0 := by
      refine (hasFDerivAt_zero_of_eventually_const (0 : E) ?_).fderiv
      filter_upwards [hg_supp.isClosed.isOpen_compl.mem_nhds hx'] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact hx (by simp [symGrad_def, hf0])
  have hsym_int : Integrable (symGrad g) volume := by
    have hK : IsCompact (tsupport (symGrad g)) := hsym_supp.isCompact
    have hsym_res : MemLp (symGrad g) 2 ((volume : Measure E).restrict Set.univ) := by
      rwa [Measure.restrict_univ]
    have hon : IntegrableOn (symGrad g) (tsupport (symGrad g)) volume :=
      hsym_res.integrableOn_of_subset one_le_two (Set.subset_univ _) hK.measure_lt_top.ne
    exact (integrableOn_iff_integrable_of_support_subset (μ := volume)
      (subset_tsupport (symGrad g))).mp hon
  have hS_conv_at :
      ConvolutionExistsAt ρ (symGrad g) x₀ (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    hρ_cs.convolutionExists_left (L := ContinuousLinearMap.lsmul ℝ ℝ) hρ_cd.continuous
      hsym_loc x₀
  have hS_int_conv : Integrable (fun t ↦ ρ t • symGrad g (x₀ - t)) volume := by
    simpa [ContinuousLinearMap.lsmul_apply] using hS_conv_at.integrable
  have hS_int : Integrable (fun y ↦ ρ (x₀ - y) • symGrad g y) volume := by
    simpa [ContinuousLinearMap.lsmul_apply] using hS_conv_at.integrable_swap
  have hS_sa : ContinuousLinearMap.adjoint S = S := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have h1 : S u = ∫ y, ρ (x₀ - y) • symGrad g y u ∂volume := by
      simp only [S, convolution_def, ContinuousLinearMap.lsmul_apply]
      rw [ContinuousLinearMap.integral_apply hS_int_conv u]
      simpa [sub_sub_cancel] using
        (integral_sub_left_eq_self (fun t ↦ ρ t • symGrad g (x₀ - t) u) volume x₀).symm
    have h2 : S v = ∫ y, ρ (x₀ - y) • symGrad g y v ∂volume := by
      simp only [S, convolution_def, ContinuousLinearMap.lsmul_apply]
      rw [ContinuousLinearMap.integral_apply hS_int_conv v]
      simpa [sub_sub_cancel] using
        (integral_sub_left_eq_self (fun t ↦ ρ t • symGrad g (x₀ - t) v) volume x₀).symm
    have hS_u_int : Integrable (fun y ↦ ρ (x₀ - y) • symGrad g y u) volume :=
      hS_int.apply_continuousLinearMap u
    have hS_v_int : Integrable (fun y ↦ ρ (x₀ - y) • symGrad g y v) volume :=
      hS_int.apply_continuousLinearMap v
    have hu_comm :
        ∫ y, ⟪u, ρ (x₀ - y) • symGrad g y v⟫_ℝ ∂volume =
          ⟪u, ∫ y, ρ (x₀ - y) • symGrad g y v ∂volume⟫_ℝ := by
      simpa only [innerSL_apply_apply] using (innerSL ℝ u).integral_comp_comm hS_v_int
    have hv_comm :
        ∫ y, ⟪v, ρ (x₀ - y) • symGrad g y u⟫_ℝ ∂volume =
          ⟪v, ∫ y, ρ (x₀ - y) • symGrad g y u ∂volume⟫_ℝ := by
      simpa only [innerSL_apply_apply] using (innerSL ℝ v).integral_comp_comm hS_u_int
    rw [h1, h2, real_inner_comm v, ← hu_comm, ← hv_comm]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [inner_smul_right]
    rw [real_inner_comm (symGrad g y u) v, ← ContinuousLinearMap.adjoint_inner_left,
      symGrad_selfAdjoint]
  have hquad (ξ : E) :
      ⟪symGrad (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x₀ ξ, ξ⟫_ℝ = ⟪S ξ, ξ⟫_ℝ := by
    rw [inner_symGrad_self, hfderiv]
    let θ : E → ℝ := fun y ↦ ρ (x₀ - y)
    have hθ_cd : ContDiff ℝ 1 θ := (hρ_cd.of_le (by simp)).comp (contDiff_const.sub contDiff_id)
    have hθ_cs : HasCompactSupport θ := hρ_cs.comp_homeomorph (Homeomorph.subLeft x₀)
    have hθ_fd (y : E) : fderiv ℝ θ y ξ = -fderiv ℝ ρ (x₀ - y) ξ := by
      have hsub : HasFDerivAt (fun t ↦ x₀ - t) (-ContinuousLinearMap.id ℝ E) y :=
        ((hasFDerivAt_const x₀ y).sub (hasFDerivAt_id (𝕜 := ℝ) y)).congr_fderiv (zero_sub _)
      have hρ_at : HasFDerivAt ρ (fderiv ℝ ρ (x₀ - y)) (x₀ - y) :=
        (hρ_cd.differentiable (by simp) (x₀ - y)).hasFDerivAt
      change fderiv ℝ (ρ ∘ fun t ↦ x₀ - t) y ξ = -fderiv ℝ ρ (x₀ - y) ξ
      rw [(hρ_at.comp y hsub).fderiv]; simp
    have hfd_int : Integrable (fun y ↦ (fderiv ℝ ρ (x₀ - y)).smulRight (g y)) volume := by
      have h1 : Continuous (fun y ↦ fderiv ℝ ρ (x₀ - y)) :=
        (hρ_cd.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)
      have hcont : Continuous (fun y ↦ (fderiv ℝ ρ (x₀ - y)).smulRight (g y)) :=
        isBoundedBilinearMap_smulRight.continuous.comp (h1.prodMk hg_diff.continuous)
      have hcs : HasCompactSupport (fun y ↦ (fderiv ℝ ρ (x₀ - y)).smulRight (g y)) :=
        ((hρ_cs.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft x₀)).mono' fun y hy ↦ by
          by_contra h0
          apply hy
          have hfd0 : (fderiv ℝ ρ ∘ ⇑(Homeomorph.subLeft x₀)) y = 0 :=
            image_eq_zero_of_notMem_tsupport h0
          dsimp at hfd0
          simp [hfd0]
      exact hcont.integrable_of_hasCompactSupport hcs
    have hleft :
        ⟪((fderiv ℝ ρ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL E, volume] g) x₀) ξ, ξ⟫_ℝ =
          -∫ y, ⟪g y, ξ⟫_ℝ * fderiv ℝ θ y ξ ∂volume := by
      have happ : ((fderiv ℝ ρ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL E, volume] g) x₀) ξ =
          ∫ y, (fderiv ℝ ρ (x₀ - y) ξ) • g y ∂volume := by
        have hflip_eq : (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)).precompL E).flip =
            (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip.precompR E := by
          ext; rfl
        rw [← convolution_flip, hflip_eq,
          convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip
            hg_loc (hρ_cs.fderiv ℝ) (hρ_cd.continuous_fderiv (by simp)) x₀ ξ,
          convolution_def]
        simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]
      have hfd_ξ_int : Integrable (fun y ↦ (fderiv ℝ ρ (x₀ - y) ξ) • g y) volume := by
        simpa using hfd_int.apply_continuousLinearMap ξ
      have hcomm :
          ∫ y, ⟪ξ, (fderiv ℝ ρ (x₀ - y) ξ) • g y⟫_ℝ ∂volume =
            ⟪ξ, ∫ y, (fderiv ℝ ρ (x₀ - y) ξ) • g y ∂volume⟫_ℝ := by
        simpa only [innerSL_apply_apply] using (innerSL ℝ ξ).integral_comp_comm hfd_ξ_int
      rw [happ, real_inner_comm ξ, ← hcomm, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [inner_smul_right, hθ_fd y, real_inner_comm ξ (g y)]; ring
    have hright : ⟪S ξ, ξ⟫_ℝ = ∫ y, ⟪symGrad g y ξ, ξ⟫_ℝ * θ y ∂volume := by
      have happ : S ξ = ∫ y, ρ (x₀ - y) • symGrad g y ξ ∂volume := by
        simp only [S, convolution_def, ContinuousLinearMap.lsmul_apply]
        rw [ContinuousLinearMap.integral_apply hS_int_conv ξ]
        simpa [sub_sub_cancel] using
          (integral_sub_left_eq_self (fun t ↦ ρ t • symGrad g (x₀ - t) ξ) volume x₀).symm
      have hS_ξ_int : Integrable (fun y ↦ ρ (x₀ - y) • symGrad g y ξ) volume :=
        hS_int.apply_continuousLinearMap ξ
      have hcomm :
          ∫ y, ⟪ξ, ρ (x₀ - y) • symGrad g y ξ⟫_ℝ ∂volume =
            ⟪ξ, ∫ y, ρ (x₀ - y) • symGrad g y ξ ∂volume⟫_ℝ := by
        simpa only [innerSL_apply_apply] using (innerSL ℝ ξ).integral_comp_comm hS_ξ_int
      rw [happ, real_inner_comm ξ, ← hcomm]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [inner_smul_right, real_inner_comm ξ]; dsimp only [θ]; ring
    rw [hleft, hright, integral_inner_fderiv_eq_neg_integral_symGrad hg_diff hsym_loc hθ_cd hθ_cs ξ,
      neg_neg]
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  have h1 := hquad (u + v)
  have h2 := hquad (u - v)
  have hpol (T : E →L[ℝ] E) (hT : ContinuousLinearMap.adjoint T = T) :
      ⟪T (u + v), u + v⟫_ℝ - ⟪T (u - v), u - v⟫_ℝ = 4 * ⟪T u, v⟫_ℝ := by
    have hsym : ⟪T v, u⟫_ℝ = ⟪T u, v⟫_ℝ := by
      rw [real_inner_comm u (T v), ← ContinuousLinearMap.adjoint_inner_left, hT]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    linarith
  have hp1 := hpol (symGrad (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x₀)
    (symGrad_selfAdjoint _ x₀)
  have hp2 := hpol S hS_sa
  linarith

/-- Continuity of the squared Hilbert--Schmidt integral of `symGrad` with respect to $L^2(\gamma)$
convergence. -/
theorem tendsto_integral_eucHsSq_of_tendsto_eLpNorm_sub {g : E → E} {f : ℕ → E → E}
    (hg : MemLp (symGrad g) 2 (stdGaussian E))
    (hf : ∀ k, MemLp (symGrad (f k)) 2 (stdGaussian E))
    (htend : Tendsto (fun k ↦ eLpNorm (symGrad (f k) - symGrad g) 2 (stdGaussian E))
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, TauCeti.PDE.eucHsSq (symGrad (f k) x) ∂stdGaussian E) atTop
      (𝓝 (∫ x, TauCeti.PDE.eucHsSq (symGrad g x) ∂stdGaussian E)) := by
  let γ := stdGaussian E
  have hsq : Tendsto (fun k ↦ ∫ x, ‖symGrad (f k) x - symGrad g x‖ ^ 2 ∂γ) atTop (𝓝 0) := by
    have heq (k : ℕ) :
        ∫ x, ‖symGrad (f k) x - symGrad g x‖ ^ 2 ∂γ =
          (eLpNorm (symGrad (f k) - symGrad g) 2 γ).toReal ^ 2 := by
      have hlp : MemLp (symGrad (f k) - symGrad g) 2 γ := (hf k).sub hg
      rw [hlp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat]
      have hnn : 0 ≤ ∫ x, ‖(symGrad (f k) - symGrad g) x‖ ^ (2 : ℝ) ∂γ :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
      simp
    simp_rw [heq]
    have htoReal : Tendsto (fun k ↦ (eLpNorm (symGrad (f k) - symGrad g) 2 γ).toReal)
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
    simpa using htoReal.pow 2
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ∫ x, ‖symGrad (f k) x‖ ^ 2 ∂γ ≤ M := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsq 1 zero_lt_one
    have hg_sq : Integrable (fun x ↦ ‖symGrad g x‖ ^ 2) γ :=
      (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
    let M₀ := max (2 * (1 + ∫ x, ‖symGrad g x‖ ^ 2 ∂γ))
      (Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
        fun k ↦ ∫ x, ‖symGrad (f k) x‖ ^ 2 ∂γ)
    refine ⟨max M₀ 0, le_max_right _ _, fun k ↦ ?_⟩
    by_cases hk : N ≤ k
    · have hk1 : ∫ x, ‖symGrad (f k) x - symGrad g x‖ ^ 2 ∂γ ≤ 1 := by
        have hdist := hN k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hdist
        exact hdist.le
      have hdiff_sq : Integrable (fun x ↦ ‖symGrad (f k) x - symGrad g x‖ ^ 2) γ :=
        (memLp_two_iff_integrable_sq_norm (hf k |>.sub hg).aestronglyMeasurable).mp
          ((hf k).sub hg)
      have hfk_sq : Integrable (fun x ↦ ‖symGrad (f k) x‖ ^ 2) γ :=
        (memLp_two_iff_integrable_sq_norm (hf k).aestronglyMeasurable).mp (hf k)
      have hle : ∫ x, ‖symGrad (f k) x‖ ^ 2 ∂γ ≤
          2 * (∫ x, ‖symGrad (f k) x - symGrad g x‖ ^ 2 ∂γ + ∫ x, ‖symGrad g x‖ ^ 2 ∂γ) := by
        rw [← integral_add hdiff_sq hg_sq, ← integral_const_mul]
        refine integral_mono hfk_sq ((hdiff_sq.add hg_sq).const_mul 2) fun x ↦ ?_
        have htri : ‖symGrad (f k) x‖ ≤ ‖symGrad (f k) x - symGrad g x‖ + ‖symGrad g x‖ := by
          simpa using norm_add_le (symGrad (f k) x - symGrad g x) (symGrad g x)
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖symGrad (f k) x - symGrad g x‖ - ‖symGrad g x‖)]
      calc ∫ x, ‖symGrad (f k) x‖ ^ 2 ∂γ
          ≤ 2 * (1 + ∫ x, ‖symGrad g x‖ ^ 2 ∂γ) := by linarith
        _ ≤ M₀ := le_max_left _ _
        _ ≤ max M₀ 0 := le_max_left _ _
    · push Not at hk
      calc ∫ x, ‖symGrad (f k) x‖ ^ 2 ∂γ
          ≤ Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
              (fun j ↦ ∫ x, ‖symGrad (f j) x‖ ^ 2 ∂γ) :=
            Finset.le_sup' (fun j ↦ ∫ x, ‖symGrad (f j) x‖ ^ 2 ∂γ)
              (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk))
        _ ≤ M₀ := le_max_right _ _
        _ ≤ max M₀ 0 := le_max_left _ _
  obtain ⟨M, hM_nn, hM⟩ := hbdd
  have hg_hs : Integrable (fun x ↦ TauCeti.PDE.eucHsSq (symGrad g x)) γ :=
    (memLp_symGrad_two_iff_integrable_eucHsSq g).mp hg
  have hf_hs (k : ℕ) : Integrable (fun x ↦ TauCeti.PDE.eucHsSq (symGrad (f k) x)) γ :=
    (memLp_symGrad_two_iff_integrable_eucHsSq (f k)).mp (hf k)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_nn : 0 ≤ d := Nat.cast_nonneg _
  let K : ℝ := (d + 1) * (2 * M + 2 * ∫ x, ‖symGrad g x‖ ^ 2 ∂γ + 1)
  have hK_pos : 0 < K := by
    have hg_nn : 0 ≤ ∫ x, ‖symGrad g x‖ ^ 2 ∂γ := integral_nonneg fun _ ↦ sq_nonneg _
    dsimp only [K]; positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsq ((ε / (2 * K)) ^ 2) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hdk : ∫ x, ‖symGrad (f k) x - symGrad g x‖ ^ 2 ∂γ ≤ (ε / (2 * K)) ^ 2 := by
    have hdist := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hdist
    exact hdist.le
  have hdiff_sq : Integrable (fun x ↦ ‖symGrad (f k) x - symGrad g x‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm (hf k |>.sub hg).aestronglyMeasurable).mp ((hf k).sub hg)
  have hfk_sq : Integrable (fun x ↦ ‖symGrad (f k) x‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm (hf k).aestronglyMeasurable).mp (hf k)
  have hg_sq : Integrable (fun x ↦ ‖symGrad g x‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hLHS_int :
      Integrable (fun x ↦ d * ‖symGrad (f k) x - symGrad g x‖ *
        (‖symGrad (f k) x‖ + ‖symGrad g x‖)) γ :=
    (((hdiff_sq.add hfk_sq).add hg_sq).const_mul (d + 1) |>.mono'
      (by
        have hm1 : AEStronglyMeasurable (fun x ↦ ‖symGrad (f k) x - symGrad g x‖) γ :=
          (hf k |>.sub hg).aestronglyMeasurable.norm
        have hm2 : AEStronglyMeasurable (fun x ↦ ‖symGrad (f k) x‖ + ‖symGrad g x‖) γ :=
          (hf k).aestronglyMeasurable.norm.add hg.aestronglyMeasurable.norm
        exact (aestronglyMeasurable_const.mul hm1).mul hm2)
      (ae_of_all _ fun x ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (by positivity)]
        have ha := norm_nonneg (symGrad (f k) x - symGrad g x)
        have hb := norm_nonneg (symGrad (f k) x)
        have hc := norm_nonneg (symGrad g x)
        nlinarith [sq_nonneg (‖symGrad (f k) x - symGrad g x‖ - ‖symGrad (f k) x‖),
          sq_nonneg (‖symGrad (f k) x - symGrad g x‖ - ‖symGrad g x‖)]))
  have hdiff_int :
      |(∫ x, TauCeti.PDE.eucHsSq (symGrad (f k) x) ∂γ) -
        (∫ x, TauCeti.PDE.eucHsSq (symGrad g x) ∂γ)| ≤
        ∫ x, d * ‖symGrad (f k) x - symGrad g x‖ *
          (‖symGrad (f k) x‖ + ‖symGrad g x‖) ∂γ := by
    rw [← integral_sub (hf_hs k) hg_hs]
    have hnorm_le :
        |∫ x, (TauCeti.PDE.eucHsSq (symGrad (f k) x) - TauCeti.PDE.eucHsSq (symGrad g x)) ∂γ| ≤
          ∫ x, ‖TauCeti.PDE.eucHsSq (symGrad (f k) x) -
            TauCeti.PDE.eucHsSq (symGrad g x)‖ ∂γ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm
          (fun x ↦ TauCeti.PDE.eucHsSq (symGrad (f k) x) - TauCeti.PDE.eucHsSq (symGrad g x))
    refine hnorm_le.trans (integral_mono ((hf_hs k).sub hg_hs).norm hLHS_int fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    have hpol :
        TauCeti.PDE.eucHsSq (symGrad (f k) x) - TauCeti.PDE.eucHsSq (symGrad g x) =
          eucHsInner (symGrad (f k) x - symGrad g x) (symGrad (f k) x + symGrad g x) := by
      simp only [← eucHsInner_self_eq_eucHsSq, eucHsInner_def, sub_apply, add_apply,
        inner_sub_left, inner_add_right, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hcomm : ∑ j : Fin (Module.finrank ℝ E),
          ⟪symGrad (f k) x (stdOrthonormalBasis ℝ E j),
            symGrad g x (stdOrthonormalBasis ℝ E j)⟫_ℝ =
        ∑ j : Fin (Module.finrank ℝ E),
          ⟪symGrad g x (stdOrthonormalBasis ℝ E j),
            symGrad (f k) x (stdOrthonormalBasis ℝ E j)⟫_ℝ :=
        Finset.sum_congr rfl fun j _ ↦ real_inner_comm _ _
      linarith
    rw [hpol]
    calc |eucHsInner (symGrad (f k) x - symGrad g x) (symGrad (f k) x + symGrad g x)|
        ≤ Real.sqrt (TauCeti.PDE.eucHsSq (symGrad (f k) x - symGrad g x)) *
            Real.sqrt (TauCeti.PDE.eucHsSq (symGrad (f k) x + symGrad g x)) :=
          abs_eucHsInner_le _ _
      _ ≤ Real.sqrt (d * ‖symGrad (f k) x - symGrad g x‖ ^ 2) *
            Real.sqrt (d * ‖symGrad (f k) x + symGrad g x‖ ^ 2) := by
          gcongr
          · exact TauCeti.PDE.hsNormSq_le_finrank_mul_opNorm_sq _
          · exact TauCeti.PDE.hsNormSq_le_finrank_mul_opNorm_sq _
      _ = (Real.sqrt d * ‖symGrad (f k) x - symGrad g x‖) *
            (Real.sqrt d * ‖symGrad (f k) x + symGrad g x‖) := by
          rw [Real.sqrt_mul hd_nn, Real.sqrt_mul hd_nn,
            Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      _ = (Real.sqrt d * Real.sqrt d) * ‖symGrad (f k) x - symGrad g x‖ *
            ‖symGrad (f k) x + symGrad g x‖ := by ring
      _ ≤ d * ‖symGrad (f k) x - symGrad g x‖ * (‖symGrad (f k) x‖ + ‖symGrad g x‖) := by
          rw [Real.mul_self_sqrt hd_nn]; gcongr; exact norm_add_le _ _
  let t : ℝ := ε / (2 * K)
  have ht_pos : 0 < t := by positivity
  have hpoint (x : E) :
      d * ‖symGrad (f k) x - symGrad g x‖ * (‖symGrad (f k) x‖ + ‖symGrad g x‖) ≤
        d * ((1 / (2 * t)) * ‖symGrad (f k) x - symGrad g x‖ ^ 2 +
          t * (‖symGrad (f k) x‖ ^ 2 + ‖symGrad g x‖ ^ 2)) := by
    have h1 : ‖symGrad (f k) x - symGrad g x‖ * ‖symGrad (f k) x‖ ≤
        (1 / (4 * t)) * ‖symGrad (f k) x - symGrad g x‖ ^ 2 + t * ‖symGrad (f k) x‖ ^ 2 := by
      have hsq0 : 0 ≤ (‖symGrad (f k) x - symGrad g x‖ - 2 * t * ‖symGrad (f k) x‖) ^ 2 :=
        sq_nonneg _
      have h4t : 0 < 4 * t := by positivity
      refine sub_nonneg.mp ?_
      have hid : (1 / (4 * t)) * ‖symGrad (f k) x - symGrad g x‖ ^ 2 +
          t * ‖symGrad (f k) x‖ ^ 2 -
          ‖symGrad (f k) x - symGrad g x‖ * ‖symGrad (f k) x‖ =
          (‖symGrad (f k) x - symGrad g x‖ - 2 * t * ‖symGrad (f k) x‖) ^ 2 / (4 * t) := by
        field_simp; ring
      rw [hid]; exact div_nonneg hsq0 h4t.le
    have h2 : ‖symGrad (f k) x - symGrad g x‖ * ‖symGrad g x‖ ≤
        (1 / (4 * t)) * ‖symGrad (f k) x - symGrad g x‖ ^ 2 + t * ‖symGrad g x‖ ^ 2 := by
      have hsq0 : 0 ≤ (‖symGrad (f k) x - symGrad g x‖ - 2 * t * ‖symGrad g x‖) ^ 2 :=
        sq_nonneg _
      have h4t : 0 < 4 * t := by positivity
      refine sub_nonneg.mp ?_
      have hid : (1 / (4 * t)) * ‖symGrad (f k) x - symGrad g x‖ ^ 2 +
          t * ‖symGrad g x‖ ^ 2 -
          ‖symGrad (f k) x - symGrad g x‖ * ‖symGrad g x‖ =
          (‖symGrad (f k) x - symGrad g x‖ - 2 * t * ‖symGrad g x‖) ^ 2 / (4 * t) := by
        field_simp; ring
      rw [hid]; exact div_nonneg hsq0 h4t.le
    have hsum : ‖symGrad (f k) x - symGrad g x‖ * (‖symGrad (f k) x‖ + ‖symGrad g x‖) ≤
        (1 / (2 * t)) * ‖symGrad (f k) x - symGrad g x‖ ^ 2 +
          t * (‖symGrad (f k) x‖ ^ 2 + ‖symGrad g x‖ ^ 2) := by
      have h12 : 1 / (4 * t) + 1 / (4 * t) = 1 / (2 * t) := by field_simp; ring
      nlinarith
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum hd_nn
  have hRHS_int :
      Integrable (fun x ↦ d * ((1 / (2 * t)) * ‖symGrad (f k) x - symGrad g x‖ ^ 2 +
        t * (‖symGrad (f k) x‖ ^ 2 + ‖symGrad g x‖ ^ 2))) γ :=
    ((hdiff_sq.const_mul (1 / (2 * t))).add ((hfk_sq.add hg_sq).const_mul t)).const_mul d
  have hbound :
      |(∫ x, TauCeti.PDE.eucHsSq (symGrad (f k) x) ∂γ) -
        (∫ x, TauCeti.PDE.eucHsSq (symGrad g x) ∂γ)| ≤
        d * ((1 / (2 * t)) * t ^ 2 + t * (M + ∫ x, ‖symGrad g x‖ ^ 2 ∂γ)) := by
    calc |(∫ x, TauCeti.PDE.eucHsSq (symGrad (f k) x) ∂γ) -
          (∫ x, TauCeti.PDE.eucHsSq (symGrad g x) ∂γ)|
        ≤ ∫ x, d * ‖symGrad (f k) x - symGrad g x‖ *
            (‖symGrad (f k) x‖ + ‖symGrad g x‖) ∂γ := hdiff_int
      _ ≤ ∫ x, d * ((1 / (2 * t)) * ‖symGrad (f k) x - symGrad g x‖ ^ 2 +
            t * (‖symGrad (f k) x‖ ^ 2 + ‖symGrad g x‖ ^ 2)) ∂γ :=
          integral_mono hLHS_int hRHS_int hpoint
      _ = d * ((1 / (2 * t)) * ∫ x, ‖symGrad (f k) x - symGrad g x‖ ^ 2 ∂γ +
            t * ((∫ x, ‖symGrad (f k) x‖ ^ 2 ∂γ) + ∫ x, ‖symGrad g x‖ ^ 2 ∂γ)) := by
          have hlin :
              ∫ x, ((1 / (2 * t)) * ‖symGrad (f k) x - symGrad g x‖ ^ 2 +
                t * (‖symGrad (f k) x‖ ^ 2 + ‖symGrad g x‖ ^ 2)) ∂γ =
                (1 / (2 * t)) * ∫ x, ‖symGrad (f k) x - symGrad g x‖ ^ 2 ∂γ +
                  t * ((∫ x, ‖symGrad (f k) x‖ ^ 2 ∂γ) + ∫ x, ‖symGrad g x‖ ^ 2 ∂γ) := by
            simp_rw [mul_add]
            have h12 : Integrable
                (fun x ↦ t * ‖symGrad (f k) x‖ ^ 2 + t * ‖symGrad g x‖ ^ 2) γ :=
              (hfk_sq.const_mul t).add (hg_sq.const_mul t)
            rw [integral_add (hdiff_sq.const_mul (1 / (2 * t))) h12,
              integral_add (hfk_sq.const_mul t) (hg_sq.const_mul t),
              integral_const_mul, integral_const_mul, integral_const_mul]
          rw [integral_const_mul, hlin]
      _ ≤ d * ((1 / (2 * t)) * t ^ 2 + t * (M + ∫ x, ‖symGrad g x‖ ^ 2 ∂γ)) := by
          have hk_bd := hM k; gcongr
  have hsimpl :
      d * ((1 / (2 * t)) * t ^ 2 + t * (M + ∫ x, ‖symGrad g x‖ ^ 2 ∂γ)) < ε := by
    have h1 : (1 / (2 * t)) * t ^ 2 = t / 2 := by field_simp
    rw [h1]
    have h2 : d * (t / 2 + t * (M + ∫ x, ‖symGrad g x‖ ^ 2 ∂γ)) ≤ t * K := by
      dsimp only [K]
      have hg_nn : 0 ≤ ∫ x, ‖symGrad g x‖ ^ 2 ∂γ := integral_nonneg fun _ ↦ sq_nonneg _
      nlinarith
    have h3 : t * K = ε / 2 := by dsimp only [t]; field_simp
    linarith
  rw [Real.dist_eq]
  exact hbound.trans_lt hsimpl

end ConvolutionApprox

end Papers.arxiv_2405_01441
