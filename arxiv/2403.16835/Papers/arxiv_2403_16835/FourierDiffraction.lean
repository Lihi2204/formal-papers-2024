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

public import Papers.arxiv_2403_16835.Backpropagation
public import Papers.arxiv_2403_16835.RotatedScattering

import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.WeylSlice
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Generalized Fourier Diffraction Theorem and Forward-to-Inversion Bridge

Formalizes Sections 2.5–2.6 and the operator
equation (`\eqref{eq:sysop}`) of Kirisits, Naujoks, and Scherzer, *Diffraction Tomography for a
Generalized Incident Field* (`arXiv:2403.16835v1`):

* **Classical 2D Fourier diffraction theorem**: from Weyl's 1D Fourier-slice formula for the 2D
  outgoing Helmholtz fundamental solution
  (`TemperedDistribution.integral_helmholtzFundSol2D_angular_eq`), proves that for every
  monochromatic plane-wave Born scattered field $u_{\mathbf{s}}$ on the measurement line
  $\{r_2 = r_M\}$ ($r_M > r_s$), the distributional angular Fourier transform
  $\mathcal{F}(u_{\mathbf{s}}|_{r_2 = r_M})$ agrees on $(-k_0, k_0)$ with
  `fdtPlaneWaveFreq k₀ r_M f s k = √(π/2) · (i e^{i κ(k) r_M} / κ(k)) · ℱf(h(k) - k₀ s)`.
* **Generalized Fourier diffraction theorem (Theorem 2.3, `\eqref{eqn: FDT2}`)**:
  via the averaged plane-wave relation (`\eqref{eq:fdt-avg}`), Fubini's theorem on tempered
  distributions, and the Born superposition principle (`\eqref{eq:superposition}`), proves that for
  every generalized incident field with $a \in L^2(\mathbb{S}^1)$, $\mathcal{F}(u|_{r_2 = r_M})$
  agrees on $(-k_0, k_0)$ with
  `fdtGeneralizedFreq k₀ r_M f a k`, together with pointwise uniqueness on $(-k_0, k_0)$.
* **Rotated $k$-space data and operator equation (`\eqref{eq:m}`, `\eqref{eq:setup}`,
  `\eqref{eq:setup1}`, `\eqref{eq:sysop}`)**: defines the rescaled $k$-space measurements
  `kSpaceMeasFromFourier` and `kSpaceMeas`, proves their agreement on $(-k_0, k_0)$ and their
  angular convolution representation `beamConvOp aLp (gLp k) = mLp k`, and wires the forward
  Born measurements end-to-end into uniform TSVD backpropagation convergence
  (`end_to_end_backpropagatedSolution_tendstoUniformly`).

## Main declarations

* `Papers.arxiv_2403_16835.fdtPrefactor`, `Papers.arxiv_2403_16835.fdtPlaneWaveFreq`,
  `Papers.arxiv_2403_16835.classical_fourier_diffraction_tempered`,
  `Papers.arxiv_2403_16835.classical_fourier_diffraction_eqOn_Ioo`.
* `Papers.arxiv_2403_16835.fdtGeneralizedFreq`,
  `Papers.arxiv_2403_16835.integral_fdtPlaneWaveFreq_eq_fdtGeneralizedFreq`,
  `Papers.arxiv_2403_16835.continuousOn_fdtGeneralizedFreq`,
  `Papers.arxiv_2403_16835.fourier_diffraction_tempered`,
  `Papers.arxiv_2403_16835.fourier_diffraction_eqOn_Ioo`.
* `Papers.arxiv_2403_16835.hasTemperateGrowth_measurementTrace_rotatedBornScattered`,
  `Papers.arxiv_2403_16835.rotated_fourier_diffraction_tempered`,
  `Papers.arxiv_2403_16835.kSpaceInvPrefactor`,
  `Papers.arxiv_2403_16835.kSpaceMeasFromFourier`,
  `Papers.arxiv_2403_16835.kSpaceMeas`,
  `Papers.arxiv_2403_16835.kSpaceMeasFromFourier_eq_kSpaceMeas`,
  `Papers.arxiv_2403_16835.kSpaceMeas_eq_intervalIntegral`,
  `Papers.arxiv_2403_16835.memLp_kSpaceMeas`,
  `Papers.arxiv_2403_16835.beamConvOp_kSpaceTargetSlice_eq_kSpaceMeas`,
  `Papers.arxiv_2403_16835.end_to_end_backpropagatedSolution_tendstoUniformly`.

## Source correspondence

* `arXiv:2403.16835v1`, Section 2.5–2.6 (`forward_model.tex:134-219`) and Section 3.1
  (`inversion.tex:12-28`):
  * Classical Fourier diffraction theorem (`forward_model.tex:144-147`): `fdtPrefactor`,
    `fdtPlaneWaveFreq`, `classical_fourier_diffraction_tempered`,
    `classical_fourier_diffraction_eqOn_Ioo`.
  * `\label{thm:FDT}`, `\eqref{eqn: FDT2}`, `\eqref{eq:fdt-avg}` (`forward_model.tex:134-181`):
    `fdtGeneralizedFreq`, `integral_fdtPlaneWaveFreq_eq_fdtGeneralizedFreq`,
    `fourier_diffraction_tempered`, `fourier_diffraction_eqOn_Ioo`.
  * `\eqref{eq:m}`, `\eqref{eq:setup}`, `\eqref{eq:setup1}`, `\eqref{eq:sysop}`
    (`forward_model.tex:197-219`, `inversion.tex:14-28`): `kSpaceInvPrefactor`,
    `kSpaceMeasFromFourier`, `kSpaceMeas`, `kSpaceMeasFromFourier_eq_kSpaceMeas`,
    `kSpaceMeas_eq_intervalIntegral`, `memLp_kSpaceMeas`,
    `beamConvOp_kSpaceTargetSlice_eq_kSpaceMeas`,
    `end_to_end_backpropagatedSolution_tendstoUniformly`.

## Formalization Notes

* Uses the rotated beam convention `rotatedBeamProfile θ a` ($s \mapsto a(R_\theta^\top s)$)
  matching `\eqref{eq:setup}` and `\eqref{eq:setup1}`; see `README.md#formalization-notes` §1 and
  `Papers/arxiv_2403_16835/RotatedScattering.lean`.
-/

public section
noncomputable section

namespace Papers.arxiv_2403_16835

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal FourierTransform Real RealInnerProductSpace SchwartzMap

/-! ### 1. Private Analytic, Tempered-Growth, and Bump-Support Helpers -/

section Helpers

private lemma norm_exp_I_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_I_ofReal (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma abs_coord_le_norm_local (r : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |r i| ≤ ‖r‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le r i

private lemma schwartz_eq_zero_of_notMem_Ioo {f : ℝ → ℂ} {a b : ℝ}
    (hf : tsupport f ⊆ Ioo a b) {t : ℝ} (ht : t ∉ Ioo a b) : f t = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hf hm)

private lemma exists_bound_outgoingGreen_planarPt_sub {k₀ r_s r_M : ℝ}
    (hk₀ : 0 < k₀) (hrsM : r_s < r_M) :
    ∃ C ≥ 0, ∀ (x : ℝ), ∀ r' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s,
      ‖outgoingGreen k₀ (planarPt x r_M - r')‖ ≤ C := by
  let δ : ℝ := k₀ * (r_M - r_s)
  have hδ : 0 < δ := mul_pos hk₀ (sub_pos.mpr hrsM)
  obtain ⟨C₁, hC₁, hH⟩ := Complex.exists_norm_hankelH1Int_le_rpow_neg_half 0
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖Complex.hankelH1Int 0 t‖) (Icc δ (max δ 1)) :=
    fun t ht ↦ (Complex.contDiffAt_hankelH1Int 0
      (lt_of_lt_of_le hδ ht.1)).continuousAt.norm.continuousWithinAt
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let M_H : ℝ := max C₁ (max C₂ 0)
  have hM_H : 0 ≤ M_H := by positivity
  refine ⟨(1 / 4 : ℝ) * M_H, by positivity, fun x r' hr' ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hr'
  have hr'1 : r' 1 < r_s := (le_abs_self (r' 1)).trans_lt
    ((abs_coord_le_norm_local r' 1).trans_lt hr')
  have hdist_y : r_M - r_s ≤ ‖planarPt x r_M - r'‖ := by
    have hcoord := abs_coord_le_norm_local (planarPt x r_M - r') 1
    simp only [PiLp.sub_apply, planarPt_one_apply] at hcoord
    exact (le_trans (by linarith) (le_abs_self (r_M - r' 1))).trans hcoord
  have ht_ge : δ ≤ k₀ * ‖planarPt x r_M - r'‖ := mul_le_mul_of_nonneg_left hdist_y hk₀.le
  have hhank : ‖Complex.hankelH1Int 0 (k₀ * ‖planarPt x r_M - r'‖)‖ ≤ M_H := by
    by_cases ht1 : k₀ * ‖planarPt x r_M - r'‖ ≤ max δ 1
    · have hb := hC₂ _ ⟨ht_ge, ht1⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
      exact hb.trans ((le_max_left C₂ 0).trans (le_max_right C₁ _))
    · have hge1 : 1 ≤ k₀ * ‖planarPt x r_M - r'‖ := (le_max_right δ 1).trans (not_le.mp ht1).le
      exact (hH _ hge1).trans ((mul_le_of_le_one_right hC₁.le
        (Real.rpow_le_one_of_one_le_of_nonpos hge1 (by norm_num))).trans (le_max_left C₁ _))
  rw [outgoingGreen_def, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left hhank (by norm_num)).trans_eq (by ring)

private lemma exists_bound_measurementTrace_planeWaveBornScattered_uniform {k₀ r_s r_M : ℝ}
    (hk₀ : 0 < k₀) (hrsM : r_s < r_M) {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0) :
    ∃ B ≥ 0, ∀ (s : UnitCircle2D) (x : ℝ),
      ‖measurementTrace (planeWaveBornScattered k₀ f s) r_M x‖ ≤ B := by
  obtain ⟨C_G, hC_G, hG_bd⟩ := exists_bound_outgoingGreen_planarPt_sub hk₀ hrsM
  have hf_int := integrable_of_memLp_two_of_ae_ball hf hsupp
  refine ⟨C_G * ∫ r', ‖f r'‖, mul_nonneg hC_G (integral_nonneg fun _ ↦ norm_nonneg _),
    fun s x ↦ ?_⟩
  rw [measurementTrace_apply, planeWaveBornScattered_apply, bornScatteredWave_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hae : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      ‖outgoingGreen k₀ (planarPt x r_M - r') * f r' * planeWaveIncident k₀ s r'‖ ≤
        C_G * ‖f r'‖ := hsupp.mono fun r' hr' ↦ by
    by_cases hmem : r' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s
    · rw [norm_mul, norm_mul, norm_planeWaveIncident, mul_one]
      exact mul_le_mul_of_nonneg_right (hG_bd x r' hmem) (norm_nonneg _)
    · simp [hr' hmem]
  exact (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
    (hf_int.norm.const_mul C_G) hae).trans_eq (integral_const_mul C_G _)

private lemma continuous_measurementTrace_planeWaveBornScattered_prod {k₀ r_s r_M : ℝ}
    (hk₀ : 0 < k₀) (hrsM : r_s < r_M) {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0) :
    Continuous (fun p : UnitCircle2D × ℝ ↦
      measurementTrace (planeWaveBornScattered k₀ f p.1) r_M p.2) := by
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℂ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s).indicator f
  have hf_int := integrable_of_memLp_two_of_ae_ball hf hsupp
  have hae_f : f =ᵐ[volume] f₀ := hsupp.mono fun r' hr' ↦ by
    by_cases hmem : r' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s
    · exact (Set.indicator_of_mem hmem f).symm
    · dsimp only [f₀]
      rw [Set.indicator_of_notMem hmem, hr' hmem]
  have heq : (fun p : UnitCircle2D × ℝ ↦
        measurementTrace (planeWaveBornScattered k₀ f p.1) r_M p.2) =
      fun p : UnitCircle2D × ℝ ↦ ∫ r' : EuclideanSpace ℝ (Fin 2),
        outgoingGreen k₀ (planarPt p.2 r_M - r') * f₀ r' * planeWaveIncident k₀ p.1 r' := by
    ext p
    rw [measurementTrace_apply, planeWaveBornScattered_apply, bornScatteredWave_def]
    exact integral_congr_ae (hae_f.mono fun r' hr' ↦ by dsimp only; rw [hr'])
  rw [heq]
  obtain ⟨C_G, hC_G, hG_bd⟩ := exists_bound_outgoingGreen_planarPt_sub hk₀ hrsM
  have hm_G : Measurable (outgoingGreen k₀) :=
    measurable_of_continuousOn_compl_singleton (0 : EuclideanSpace ℝ (Fin 2)) fun _ hx ↦
      (contDiffAt_outgoingGreen hk₀ hx).continuousAt.continuousWithinAt
  refine continuous_of_dominated (bound := fun r' ↦ C_G * ‖f r'‖) (fun p ↦ ?_) (fun p ↦ ?_)
    (hf_int.norm.const_mul C_G) (.of_forall fun r' ↦ ?_)
  · have hm_sub : Measurable (fun r' ↦ outgoingGreen k₀ (planarPt p.2 r_M - r')) :=
      hm_G.comp (measurable_const.sub measurable_id)
    have hf₀_meas : AEStronglyMeasurable f₀ volume :=
      hf_int.1.indicator measurableSet_ball
    have hpw_cont : Continuous (fun r' ↦ planeWaveIncident k₀ p.1 r') :=
      (contDiff_planeWaveIncident (n := 0) k₀ p.1).continuous
    exact ((hm_sub.aestronglyMeasurable.mul hf₀_meas).mul hpw_cont.aestronglyMeasurable)
  · refine .of_forall fun r' ↦ ?_
    by_cases hmem : r' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s
    · dsimp only [f₀]
      rw [Set.indicator_of_mem hmem, norm_mul, norm_mul, norm_planeWaveIncident, mul_one]
      exact mul_le_mul_of_nonneg_right (hG_bd p.2 r' hmem) (norm_nonneg _)
    · simp only [f₀, Set.indicator_of_notMem hmem, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg hC_G (norm_nonneg _)
  · by_cases hmem : r' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s
    · have hpt_ne : ∀ x : ℝ, planarPt x r_M - r' ≠ 0 := fun x heq0 ↦ by
        have hr'1 : r' 1 < r_s := by
          rw [Metric.mem_ball, dist_zero_right] at hmem
          exact (le_abs_self (r' 1)).trans_lt ((abs_coord_le_norm_local r' 1).trans_lt hmem)
        have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq0
        simp only [PiLp.sub_apply, planarPt_one_apply, PiLp.zero_apply] at h1
        linarith
      have hsub_cont : Continuous (fun p : UnitCircle2D × ℝ ↦ planarPt p.2 r_M - r') :=
        ((contDiff_planarPt_left (n := 1) r_M).continuous.comp continuous_snd).sub continuous_const
      have hc_G : Continuous (fun p : UnitCircle2D × ℝ ↦
          outgoingGreen k₀ (planarPt p.2 r_M - r')) :=
        continuous_iff_continuousAt.mpr fun p ↦ ContinuousAt.comp
          (contDiffAt_outgoingGreen hk₀ (hpt_ne p.2)).continuousAt (hsub_cont.continuousAt (x := p))
      have hc_pw : Continuous (fun p : UnitCircle2D × ℝ ↦ planeWaveIncident k₀ p.1 r') := by
        have hfun : (fun p : UnitCircle2D × ℝ ↦ planeWaveIncident k₀ p.1 r') =
            Complex.exp ∘ fun p ↦
              Complex.I * (k₀ : ℂ) * (⟪r', p.1.1⟫_ℝ : ℂ) :=
          funext fun p ↦ planeWaveIncident_def k₀ p.1 r'
        rw [hfun]
        exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner (continuous_subtype_val.comp continuous_fst))))
      exact (hc_G.mul continuous_const).mul hc_pw
    · simp only [f₀, Set.indicator_of_notMem hmem, mul_zero, zero_mul]
      exact continuous_const

private lemma hasTemperateGrowth_exp_neg_I_mul (a : ℝ) :
    Function.HasTemperateGrowth (fun k : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ))) := by
  have heq : (fun k : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ))) =
      (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) ∘
        (((-a) • ContinuousLinearMap.id ℝ ℝ) : ℝ →L[ℝ] ℝ) := by
    ext k
    simp only [Function.comp_apply, FunLike.coe_smul, ContinuousLinearMap.coe_id',
      Pi.smul_apply, id_eq, smul_eq_mul]
    congr 1
    push_cast
    ring
  rw [heq]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp
    (((-a) • ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth)

private lemma integrable_schwartz_mul_continuousOn {χ : 𝓢(ℝ, ℂ)} {a b : ℝ} {f : ℝ → ℂ}
    (hχ : tsupport (χ : ℝ → ℂ) ⊆ ball a b) (hf : ContinuousOn f (ball a b)) :
    Integrable (fun t : ℝ ↦ χ t * f t) volume := by
  classical
  refine (continuous_iff_continuousAt.mpr fun t ↦ if ht : t ∈ ball a b then
      χ.continuous.continuousAt.mul (hf.continuousAt (isOpen_ball.mem_nhds ht))
    else (continuousAt_const (y := (0 : ℂ))).congr
      (Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds fun hm ↦ ht (hχ hm))
        fun u hu ↦ by simp [image_eq_zero_of_notMem_tsupport hu])).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a b) fun t ht ↦
      ball_subset_closedBall (hχ (subset_tsupport _ (left_ne_zero_of_mul ht))))

private lemma exists_schwartz_ball_integral_mul_ne_zero {f : ℝ → ℂ} {t₀ r : ℝ} (hr : 0 < r)
    (hf_cont : ContinuousOn f (ball t₀ r)) (hf_ne : f t₀ ≠ 0) :
    ∃ χ : 𝓢(ℝ, ℂ), tsupport (χ : ℝ → ℂ) ⊆ ball t₀ r ∧ ∫ t : ℝ, χ t * f t ≠ 0 := by
  let z₀ : ℂ := star (f t₀)
  have hz0 : 0 < (z₀ * f t₀).re := by
    change 0 < (starRingEnd ℂ (f t₀) * f t₀).re
    rw [Complex.conj_mul']
    norm_cast
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf_ne)
  obtain ⟨δ₁, hδ₁, hδ₁_pos⟩ := Metric.mem_nhds_iff.mp
    ((Complex.continuous_re.continuousAt.comp (continuousAt_const.mul
      (hf_cont.continuousAt (ball_mem_nhds t₀ hr)))).preimage_mem_nhds (Ioi_mem_nhds hz0))
  let δ : ℝ := min (δ₁ / 2) (r / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos hr)
  let B : ContDiffBump t₀ := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hB0 : ∀ t ∉ closedBall t₀ δ, B t = 0 := fun t ht ↦
    by_contra fun h ↦ ht (ball_subset_closedBall (B.support_eq ▸ h))
  have hgχ_supp : HasCompactSupport (fun t ↦ (B t : ℂ) * z₀) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall t₀ δ) fun t ht ↦
      by_contra fun hm ↦ ht (by simp [hB0 t hm])
  let χ : 𝓢(ℝ, ℂ) := hgχ_supp.toSchwartzMap
    ((Complex.ofRealCLM.contDiff.comp B.contDiff).mul contDiff_const)
  have hχ_tsupp : tsupport (χ : ℝ → ℂ) ⊆ ball t₀ r :=
    (closure_minimal (fun t ht ↦ by_contra fun hm ↦
      Function.mem_support.mp ht (by change (B t : ℂ) * z₀ = 0; simp [hB0 t hm]))
      isClosed_closedBall).trans
      (closedBall_subset_ball (by have hδr : δ ≤ r / 2 := min_le_right _ _; linarith))
  refine ⟨χ, hχ_tsupp, fun h0 ↦ ?_⟩
  have hre_fun : (fun t ↦ Complex.reCLM (χ t * f t)) = fun t ↦ B t * (z₀ * f t).re :=
    funext fun t ↦ by change ((B t : ℂ) * z₀ * f t).re = _; rw [mul_assoc, Complex.re_ofReal_mul]
  have hnn : ∀ t : ℝ, 0 ≤ B t * (z₀ * f t).re := fun t ↦ by
    by_cases ht : t ∈ ball t₀ δ
    · exact mul_nonneg B.nonneg ((mem_Ioi.mp (hδ₁_pos (ball_subset_ball
        (by have hδ1 : δ ≤ δ₁ / 2 := min_le_left _ _; linarith) ht))).le)
    · have hBt : B t = 0 := by_contra fun h ↦ ht (B.support_eq ▸ h)
      simp [hBt]
  have hre_pos : 0 < (∫ t : ℝ, χ t * f t).re := by
    change 0 < Complex.reCLM (∫ t : ℝ, χ t * f t)
    rw [← Complex.reCLM.integral_comp_comm (integrable_schwartz_mul_continuousOn hχ_tsupp hf_cont),
      hre_fun, integral_pos_iff_support_of_nonneg hnn
        (hre_fun ▸ Complex.reCLM.integrable_comp
          (integrable_schwartz_mul_continuousOn hχ_tsupp hf_cont))]
    refine (Metric.measure_ball_pos volume t₀ (half_pos hδ)).trans_le (measure_mono fun t ht ↦ ?_)
    have hB1 : B t = 1 := B.one_of_mem_closedBall (ball_subset_closedBall ht)
    have hδ1 : δ ≤ δ₁ / 2 := min_le_left _ _
    have hp : 0 < (z₀ * f t).re := hδ₁_pos (ball_subset_ball (by linarith [half_lt_self hδ]) ht)
    simpa [Function.mem_support, hB1] using hp.ne'
  rw [h0, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

private lemma eqOn_Ioo_of_forall_schwartz_integral_eq {k₀ : ℝ} {F G : ℝ → ℂ}
    (hF : ContinuousOn F (Set.Ioo (-k₀) k₀)) (hG : ContinuousOn G (Set.Ioo (-k₀) k₀))
    (heq : ∀ φ : 𝓢(ℝ, ℂ), tsupport (φ : ℝ → ℂ) ⊆ Set.Ioo (-k₀) k₀ →
      ∫ k : ℝ, φ k * F k = ∫ k : ℝ, φ k * G k) :
    ∀ k ∈ Set.Ioo (-k₀) k₀, F k = G k := by
  intro k hk
  by_contra hne
  let r : ℝ := min (k - (-k₀)) (k₀ - k)
  have hr : 0 < r := lt_min (sub_pos.mpr hk.1) (sub_pos.mpr hk.2)
  have hball_sub : ball k r ⊆ Set.Ioo (-k₀) k₀ := fun t ht ↦ by
    rw [Real.ball_eq_Ioo] at ht
    have h1 : r ≤ k + k₀ := by dsimp [r]; linarith [min_le_left (k - (-k₀)) (k₀ - k)]
    have h2 : r ≤ k₀ - k := min_le_right _ _
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨χ, hχ_ball, hχ_ne⟩ := exists_schwartz_ball_integral_mul_ne_zero hr
    ((hF.sub hG).mono hball_sub) (sub_ne_zero.mpr hne)
  have hχ_Ioo : tsupport (χ : ℝ → ℂ) ⊆ Set.Ioo (-k₀) k₀ := hχ_ball.trans hball_sub
  have hintF := integrable_schwartz_mul_continuousOn hχ_ball (hF.mono hball_sub)
  have hintG := integrable_schwartz_mul_continuousOn hχ_ball (hG.mono hball_sub)
  have hzero : ∫ t : ℝ, χ t * (F - G) t = 0 := by
    have heq_sub : (fun t : ℝ ↦ χ t * (F - G) t) = fun t : ℝ ↦ χ t * F t - χ t * G t :=
      funext fun t ↦ by simp only [Pi.sub_apply]; ring
    rw [heq_sub, integral_sub hintF hintG, heq χ hχ_Ioo, sub_self]
  exact hχ_ne hzero

end Helpers

/-! ### 2. Classical and Generalized Fourier Diffraction Theorems -/

section FourierDiffractionTheorem

/-- Frequency-space prefactor
`√(π / 2) * (i * exp(i * κ(k) * r_M) / κ(k))` in the two-dimensional Fourier diffraction
relation. -/
def fdtPrefactor (k₀ r_M k : ℝ) : ℂ :=
  ((Real.sqrt (Real.pi / 2) : ℝ) : ℂ) *
    (Complex.I * Complex.exp (Complex.I * ((kappa k₀ k * r_M : ℝ) : ℂ)) / (kappa k₀ k : ℂ))

lemma fdtPrefactor_def (k₀ r_M k : ℝ) :
    fdtPrefactor k₀ r_M k = ((Real.sqrt (Real.pi / 2) : ℝ) : ℂ) *
      (Complex.I * Complex.exp (Complex.I * ((kappa k₀ k * r_M : ℝ) : ℂ)) /
        (kappa k₀ k : ℂ)) := by rfl

private lemma continuousOn_fdtPrefactor (k₀ r_M : ℝ) :
    ContinuousOn (fdtPrefactor k₀ r_M) (Set.Ioo (-k₀) k₀) := by
  have heq : fdtPrefactor k₀ r_M = fun k : ℝ ↦ ((Real.sqrt (Real.pi / 2) : ℝ) : ℂ) *
      (Complex.I * Complex.exp (Complex.I * ((kappa k₀ k * r_M : ℝ) : ℂ)) /
        (kappa k₀ k : ℂ)) := funext (fdtPrefactor_def k₀ r_M)
  rw [heq]
  have hkap := continuous_kappa k₀
  refine continuousOn_const.mul (ContinuousOn.div (by fun_prop)
    (Complex.continuous_ofReal.comp hkap).continuousOn
    fun k hk ↦ Complex.ofReal_ne_zero.mpr (kappa_pos hk).ne')

/-- Classical plane-wave Fourier diffraction right-hand side
`√(π / 2) * (i * exp(i * κ(k) * r_M) / κ(k)) * ℱf(h(k) - k₀ s)`. -/
def fdtPlaneWaveFreq (k₀ r_M : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (s : UnitCircle2D)
    (k : ℝ) : ℂ :=
  fdtPrefactor k₀ r_M k * angularFourier2D f (waveVec k₀ k - k₀ • s.1)

lemma fdtPlaneWaveFreq_def (k₀ r_M : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (s : UnitCircle2D)
    (k : ℝ) :
    fdtPlaneWaveFreq k₀ r_M f s k =
      fdtPrefactor k₀ r_M k * angularFourier2D f (waveVec k₀ k - k₀ • s.1) := by rfl

/-- Evaluation of `fdtPlaneWaveFreq` along `unitCircleParam φ` in terms of `kSpaceTargetSlice`. -/
theorem fdtPlaneWaveFreq_unitCircleParam (k₀ r_M : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (k φ : ℝ) :
    fdtPlaneWaveFreq k₀ r_M f (unitCircleParam φ) k =
      fdtPrefactor k₀ r_M k * kSpaceTargetSlice k₀ f k φ := by
  rw [fdtPlaneWaveFreq_def, kSpaceTargetSlice_def, freqCoverageMap_def]

/-- Continuity of `fdtPlaneWaveFreq k₀ r_M f s` on `(-k₀, k₀)` for compactly supported
`f ∈ L²(ℝ²)`. -/
theorem continuousOn_fdtPlaneWaveFreq {r_s : ℝ} (k₀ r_M : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    (s : UnitCircle2D) :
    ContinuousOn (fdtPlaneWaveFreq k₀ r_M f s) (Set.Ioo (-k₀) k₀) := by
  have heq : fdtPlaneWaveFreq k₀ r_M f s = fun k : ℝ ↦
      fdtPrefactor k₀ r_M k * angularFourier2D f (waveVec k₀ k - k₀ • s.1) :=
    funext (fdtPlaneWaveFreq_def k₀ r_M f s)
  rw [heq]
  exact (continuousOn_fdtPrefactor k₀ r_M).mul
    (((contDiff_angularFourier2D hf hsupp).continuous.comp
      ((continuous_waveVec k₀).sub continuous_const)).continuousOn)

private lemma fdtPrefactor_eq_scaled_sqrt_two_pi {k₀ r_M k : ℝ} (hk : k ∈ Set.Ioo (-k₀) k₀) :
    ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        (Complex.I * Complex.exp (Complex.I * ((kappa k₀ k * r_M : ℝ) : ℂ)) /
          (2 * (kappa k₀ k : ℂ))) * (2 * Real.pi : ℂ) =
      fdtPrefactor k₀ r_M k := by
  have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt Real.two_pi_pos.le
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
  have hconst : (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi) / 2 = Real.sqrt (Real.pi / 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.pi) / 2)]
    congr 1
    field_simp [hpos.ne']
    rw [hsq]
  have hkapc : (kappa k₀ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (kappa_pos hk).ne'
  rw [fdtPrefactor_def, ← hconst]
  push_cast
  field_simp [hkapc]

/-- **Classical 2D Fourier diffraction theorem**: for `0 < k₀`, `r_s < r_M`, `f ∈ L²(ℝ²)`
supported a.e. inside `B_{r_s}(0)`, and any propagation direction `s ∈ 𝕊¹`, the distributional
angular Fourier transform of the plane-wave measurement trace `v_s(r₁) = u_s(r₁, r_M)` acts on
every Schwartz test function `φ` supported in `(-k₀, k₀)` by integration against
`fdtPlaneWaveFreq k₀ r_M f s`. -/
theorem classical_fourier_diffraction_tempered {k₀ r_s r_M : ℝ} (hk₀ : 0 < k₀) (hrsM : r_s < r_M)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    (s : UnitCircle2D) (φ : 𝓢(ℝ, ℂ)) (hφ : tsupport (φ : ℝ → ℂ) ⊆ Set.Ioo (-k₀) k₀) :
    angularFourierTempered1D
        ((hasTemperateGrowth_measurementTrace_bornScatteredWave hk₀ hrsM hf hsupp
          (contDiff_planeWaveIncident (n := 0) k₀ s).continuous.aestronglyMeasurable
          ⟨1, fun r' ↦ (norm_planeWaveIncident k₀ s r').le⟩).toTemperedDistribution : 𝓢'(ℝ, ℂ))
        φ =
      ∫ k : ℝ, φ k * fdtPlaneWaveFreq k₀ r_M f s k := by
  have hf_int := integrable_of_memLp_two_of_ae_ball hf hsupp
  rw [angularFourierTempered1D_toTemperedDistribution_apply]
  obtain ⟨C_G, _, hG_bd⟩ := exists_bound_outgoingGreen_planarPt_sub hk₀ hrsM
  let F₁ : ℝ × EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦
    angularFourier1D φ p.1 *
      (outgoingGreen k₀ (planarPt p.1 r_M - p.2) * f p.2 * planeWaveIncident k₀ s p.2)
  have hF₁_int : Integrable F₁ (volume.prod volume) := by
    have hm_G : Measurable (outgoingGreen k₀) :=
      measurable_of_continuousOn_compl_singleton (0 : EuclideanSpace ℝ (Fin 2)) fun _ hx ↦
        (contDiffAt_outgoingGreen hk₀ hx).continuousAt.continuousWithinAt
    have hm_F₁ : AEStronglyMeasurable F₁ (volume.prod volume) := by
      have hm_1 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ angularFourier1D φ p.1) := by
        rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ angularFourier1D φ p.1) =
            fun p ↦ angularFourierSchwartz1D φ p.1 from
          funext fun p ↦ (angularFourierSchwartz1D_apply φ p.1).symm]
        exact ((angularFourierSchwartz1D φ).continuous.comp continuous_fst).measurable
      have hm_sub : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          outgoingGreen k₀ (planarPt p.1 r_M - p.2)) :=
        hm_G.comp ((continuous_planarPt.comp (continuous_fst.prodMk continuous_const)).sub
          continuous_snd).measurable
      have hm_pw : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          planeWaveIncident k₀ s p.2) :=
        ((contDiff_planeWaveIncident (n := 0) k₀ s).continuous.comp continuous_snd).measurable
      exact (hm_1.aestronglyMeasurable).mul
        (((hm_sub.aestronglyMeasurable).mul hf_int.1.comp_snd).mul hm_pw.aestronglyMeasurable)
    have hdom : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        ‖angularFourierSchwartz1D φ p.1‖ * (C_G * ‖f p.2‖)) (volume.prod volume) :=
      (angularFourierSchwartz1D φ).integrable.norm.mul_prod (hf_int.norm.const_mul C_G)
    refine hdom.mono' hm_F₁ ((Measure.quasiMeasurePreserving_snd.ae hsupp).mono fun p hr' ↦ ?_)
    dsimp only [F₁]
    rw [angularFourierSchwartz1D_apply]
    by_cases hmem : p.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s
    · rw [norm_mul, norm_mul, norm_mul, norm_planeWaveIncident, mul_one]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hG_bd p.1 p.2 hmem) (norm_nonneg _)) (norm_nonneg _)
    · simp [hr' hmem]
  have hLHS_swap : (∫ x : ℝ, angularFourier1D φ x *
        measurementTrace (planeWaveBornScattered k₀ f s) r_M x) =
      ∫ r' : EuclideanSpace ℝ (Fin 2), ∫ x : ℝ, F₁ (x, r') := by
    rw [show (∫ x : ℝ, angularFourier1D φ x *
          measurementTrace (planeWaveBornScattered k₀ f s) r_M x) =
        ∫ x : ℝ, ∫ r' : EuclideanSpace ℝ (Fin 2), F₁ (x, r') from
      integral_congr_ae (.of_forall fun x ↦ by
        dsimp only [F₁]
        rw [measurementTrace_apply, planeWaveBornScattered_apply, bornScatteredWave_def,
          ← integral_const_mul])]
    exact integral_integral_swap hF₁_int
  rw [← planeWaveBornScattered_def, hLHS_swap]
  let F₂ : EuclideanSpace ℝ (Fin 2) × ℝ → ℂ := fun p ↦
    f p.1 * (φ p.2 * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
      (Complex.I * Complex.exp (Complex.I * ((kappa k₀ p.2 * r_M : ℝ) : ℂ)) /
        (2 * (kappa k₀ p.2 : ℂ))) *
      Complex.exp (-Complex.I * (⟪waveVec k₀ p.2 - k₀ • s.1, p.1⟫_ℝ : ℂ))))
  have houter_eq : (∫ r' : EuclideanSpace ℝ (Fin 2), ∫ x : ℝ, F₁ (x, r')) =
      ∫ r' : EuclideanSpace ℝ (Fin 2), ∫ k : ℝ, F₂ (r', k) := by
    refine integral_congr_ae (hsupp.mono fun r' hr' ↦ ?_)
    by_cases hmem : r' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s
    · have hr'_ball : ‖r'‖ < r_s := by simpa [Metric.mem_ball, dist_zero_right] using hmem
      have hy : 0 < r_M - r' 1 := by
        have h1 : r' 1 ≤ ‖r'‖ := (le_abs_self _).trans (abs_coord_le_norm_local r' 1)
        linarith
      have hinner_eq : (∫ x : ℝ, F₁ (x, r')) =
          (f r' * planeWaveIncident k₀ s r') * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
            ∫ u : ℝ, (Complex.I / 4) *
                Complex.hankelH1Int 0 (k₀ * Real.sqrt (u ^ 2 + (r_M - r' 1) ^ 2)) *
              (∫ k : ℝ, Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) *
                (Complex.exp (-Complex.I * (k : ℂ) * (r' 0 : ℂ)) * φ k)) := by
        have hshift := (MeasureTheory.measurePreserving_add_right volume (r' 0)).integral_comp
          (Homeomorph.addRight (r' 0)).measurableEmbedding
          (fun x : ℝ ↦ angularFourier1D φ x * outgoingGreen k₀ (planarPt x r_M - r'))
        have hstep : (∫ u : ℝ, angularFourier1D φ (u + r' 0) *
              outgoingGreen k₀ (planarPt (u + r' 0) r_M - r')) *
              (f r' * planeWaveIncident k₀ s r') =
            ((f r' * planeWaveIncident k₀ s r') * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹) *
              ∫ u : ℝ, (Complex.I / 4) *
                  Complex.hankelH1Int 0 (k₀ * Real.sqrt (u ^ 2 + (r_M - r' 1) ^ 2)) *
                (∫ k : ℝ, Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) *
                  (Complex.exp (-Complex.I * (k : ℂ) * (r' 0 : ℂ)) * φ k)) := by
          rw [← integral_mul_const, ← integral_const_mul]
          refine integral_congr_ae (.of_forall fun u ↦ ?_)
          dsimp only
          have hnorm_eq :
              ‖planarPt (u + r' 0) r_M - r'‖ = Real.sqrt (u ^ 2 + (r_M - r' 1) ^ 2) := by
            rw [show planarPt (u + r' 0) r_M - r' = planarPt u (r_M - r' 1) from
              euclideanFinTwo_ext (by simp) (by simp), norm_planarPt]
          have hf1d : angularFourier1D φ (u + r' 0) =
              ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
                ∫ k : ℝ, Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) *
                  (Complex.exp (-Complex.I * (k : ℂ) * (r' 0 : ℂ)) * φ k) := by
            rw [angularFourier1D_def]
            congr 1
            refine integral_congr_ae (.of_forall fun k ↦ ?_)
            dsimp only
            rw [Complex.ofReal_add,
              show -Complex.I * ((u : ℂ) + (r' 0 : ℂ)) * (k : ℂ) =
                -Complex.I * (k : ℂ) * (u : ℂ) + -Complex.I * (k : ℂ) * (r' 0 : ℂ) by ring,
              Complex.exp_add]
            ring
          rw [hf1d, outgoingGreen_def, hnorm_eq]
          ring
        calc (∫ x : ℝ, F₁ (x, r'))
            = (∫ x : ℝ, angularFourier1D φ x * outgoingGreen k₀ (planarPt x r_M - r')) *
                (f r' * planeWaveIncident k₀ s r') := by
              rw [← integral_mul_const]
              exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [F₁]; ring)
          _ = (∫ u : ℝ, angularFourier1D φ (u + r' 0) *
                outgoingGreen k₀ (planarPt (u + r' 0) r_M - r')) *
                (f r' * planeWaveIncident k₀ s r') :=
              congrArg (· * (f r' * planeWaveIncident k₀ s r')) hshift.symm
          _ = (f r' * planeWaveIncident k₀ s r') * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
                ∫ u : ℝ, (Complex.I / 4) *
                    Complex.hankelH1Int 0 (k₀ * Real.sqrt (u ^ 2 + (r_M - r' 1) ^ 2)) *
                  (∫ k : ℝ, Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) *
                    (Complex.exp (-Complex.I * (k : ℂ) * (r' 0 : ℂ)) * φ k)) := hstep
      let φ_shift : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ
        (fun k : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (r' 0 : ℂ))) φ
      have hshift_apply : ∀ k : ℝ,
          φ_shift k = Complex.exp (-Complex.I * (k : ℂ) * (r' 0 : ℂ)) * φ k := fun k ↦
        (SchwartzMap.smulLeftCLM_apply_apply
          (hasTemperateGrowth_exp_neg_I_mul (r' 0)) φ k).trans (smul_eq_mul _ _)
      have hshift_supp : tsupport (φ_shift : ℝ → ℂ) ⊆ Set.Ioo (-k₀) k₀ :=
        (closure_mono fun k hk ↦ by
          rw [Function.mem_support, hshift_apply] at hk
          exact right_ne_zero_of_mul hk).trans hφ
      have hweyl := TemperedDistribution.integral_helmholtzFundSol2D_angular_eq hk₀ hy.ne'
        φ_shift hshift_supp
      simp_rw [← hshift_apply] at hinner_eq
      dsimp only
      rw [hinner_eq, hweyl, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun k ↦ ?_)
      dsimp only [F₂]
      rw [hshift_apply, abs_of_pos hy, ← kappa_def]
      have hexp_comb :
          Complex.exp (-Complex.I * (k : ℂ) * (r' 0 : ℂ)) *
              Complex.exp (Complex.I * ((kappa k₀ k * (r_M - r' 1) : ℝ) : ℂ)) *
              planeWaveIncident k₀ s r' =
            Complex.exp (Complex.I * ((kappa k₀ k * r_M : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (⟪waveVec k₀ k - k₀ • s.1, r'⟫_ℝ : ℂ)) := by
        rw [planeWaveIncident_def]
        simp_rw [← Complex.exp_add]
        congr 1
        have hinner_diff : ⟪waveVec k₀ k - k₀ • s.1, r'⟫_ℝ =
            k * r' 0 + kappa k₀ k * r' 1 - k₀ * ⟪r', s.1⟫_ℝ := by
          rw [inner_sub_left, inner_smul_left, real_inner_comm s.1 r', starRingEnd_apply,
            star_trivial, PiLp.inner_apply, Fin.sum_univ_two]
          simp [waveVec_def]
          ring
        rw [hinner_diff]
        push_cast
        ring
      calc (f r' * planeWaveIncident k₀ s r') * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
            (Complex.exp (-Complex.I * (k : ℂ) * (r' 0 : ℂ)) * φ k *
              (Complex.I * Complex.exp (Complex.I * ((kappa k₀ k * (r_M - r' 1) : ℝ) : ℂ)) /
                (2 * (kappa k₀ k : ℂ))))
          = f r' * (φ k * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
              (Complex.I * (Complex.exp (-Complex.I * (k : ℂ) * (r' 0 : ℂ)) *
                Complex.exp (Complex.I * ((kappa k₀ k * (r_M - r' 1) : ℝ) : ℂ)) *
                planeWaveIncident k₀ s r') / (2 * (kappa k₀ k : ℂ))))) := by ring
        _ = _ := by rw [hexp_comb]; ring
    · have hf0 : f r' = 0 := hr' hmem
      simp only [F₁, F₂, hf0, mul_zero, zero_mul, integral_zero]
  have hF₂_int : Integrable F₂ (volume.prod volume) := by
    have hm_F₂ : AEStronglyMeasurable F₂ (volume.prod volume) := by
      have hm_r : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          Complex.exp (-Complex.I * (⟪waveVec k₀ p.2 - k₀ • s.1, p.1⟫_ℝ : ℂ))) :=
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (Continuous.inner ((continuous_waveVec k₀).comp continuous_snd |>.sub continuous_const)
            continuous_fst)))).measurable
      have hm_pref : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
            (Complex.I * Complex.exp (Complex.I * ((kappa k₀ p.2 * r_M : ℝ) : ℂ)) /
              (2 * (kappa k₀ p.2 : ℂ)))) := by
        have hkap : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ kappa k₀ p.2) :=
          (continuous_kappa k₀).comp continuous_snd
        exact measurable_const.mul
          (((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp
              (hkap.mul continuous_const))))).measurable).div
            (continuous_const.mul (Complex.continuous_ofReal.comp hkap)).measurable)
      exact (hf_int.1.comp_fst).mul
        (((φ.continuous.comp continuous_snd).measurable.mul
          (hm_pref.mul hm_r)).aestronglyMeasurable)
    let g_k : ℝ → ℝ := fun k ↦ (SchwartzMap.seminorm ℂ 0 0 φ * (2 * Real.sqrt (2 * Real.pi))⁻¹) *
      (Set.Ioo (-k₀) k₀).indicator (fun t ↦ (kappa k₀ t)⁻¹) k
    have hg_k_int : Integrable g_k volume :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr
        (integrableOn_inv_kappa_Ioo hk₀)).const_mul _
    refine (hf_int.norm.mul_prod hg_k_int).mono' hm_F₂ (.of_forall fun p ↦ ?_)
    dsimp only [F₂, g_k]
    by_cases hk : p.2 ∈ Set.Ioo (-k₀) k₀
    · rw [Set.indicator_of_mem hk, norm_mul, norm_mul, norm_mul, norm_exp_neg_I_ofReal, mul_one,
        norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_div,
        norm_mul, Complex.norm_I, norm_exp_I_ofReal, mul_one, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (kappa_nonneg k₀ p.2), one_div]
      have hφ_bd : ‖φ p.2‖ ≤ SchwartzMap.seminorm ℂ 0 0 φ := SchwartzMap.norm_le_seminorm ℂ φ p.2
      have hcoeff : ‖φ p.2‖ * ((Real.sqrt (2 * Real.pi))⁻¹ * (2 * kappa k₀ p.2)⁻¹) ≤
          SchwartzMap.seminorm ℂ 0 0 φ * (2 * Real.sqrt (2 * Real.pi))⁻¹ * (kappa k₀ p.2)⁻¹ := by
        have h1 : (Real.sqrt (2 * Real.pi))⁻¹ * (2 * kappa k₀ p.2)⁻¹ =
            (2 * Real.sqrt (2 * Real.pi))⁻¹ * (kappa k₀ p.2)⁻¹ := by ring
        rw [h1, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hφ_bd (by positivity)) (inv_nonneg.mpr (kappa_nonneg _ _))
      exact mul_le_mul_of_nonneg_left hcoeff (norm_nonneg _)
    · have hφ0 : φ p.2 = 0 := schwartz_eq_zero_of_notMem_Ioo hφ hk
      rw [hφ0, zero_mul, mul_zero, norm_zero]
      exact mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity)
        (Set.indicator_nonneg (fun t _ ↦ inv_nonneg.mpr (kappa_nonneg _ _)) _))
  rw [houter_eq, integral_integral_swap hF₂_int]
  refine integral_congr_ae (.of_forall fun k ↦ ?_)
  dsimp only [F₂]
  by_cases hk : k ∈ Set.Ioo (-k₀) k₀
  · rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦
        f x * (φ k * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
          (Complex.I * Complex.exp (Complex.I * ((kappa k₀ k * r_M : ℝ) : ℂ)) /
            (2 * (kappa k₀ k : ℂ))) *
          Complex.exp (-Complex.I * (⟪waveVec k₀ k - k₀ • s.1, x⟫_ℝ : ℂ))))) =
        fun x ↦ (f x * Complex.exp (-Complex.I * (⟪waveVec k₀ k - k₀ • s.1, x⟫_ℝ : ℂ))) *
          (φ k * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
            (Complex.I * Complex.exp (Complex.I * ((kappa k₀ k * r_M : ℝ) : ℂ)) /
              (2 * (kappa k₀ k : ℂ))))) from funext fun x ↦ by ring,
      integral_mul_const]
    have heq_f : (∫ r' : EuclideanSpace ℝ (Fin 2), f r' *
          Complex.exp (-Complex.I * (⟪waveVec k₀ k - k₀ • s.1, r'⟫_ℝ : ℂ))) =
        (2 * Real.pi : ℂ) * angularFourier2D f (waveVec k₀ k - k₀ • s.1) := by
      rw [angularFourier2D_def]
      field_simp [show (2 * Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.two_pi_pos.ne']
    rw [heq_f, fdtPlaneWaveFreq_def, ← fdtPrefactor_eq_scaled_sqrt_two_pi hk]
    ring
  · have hφ0 : φ k = 0 := schwartz_eq_zero_of_notMem_Ioo hφ hk
    simp [hφ0]

/-- Uniqueness of the classical Fourier diffraction representation on `(-k₀, k₀)`: any continuous
function on `(-k₀, k₀)` representing `ℱ(u_s|_{r₂ = r_M})` against compactly supported Schwartz test
functions in `(-k₀, k₀)` agrees with `fdtPlaneWaveFreq k₀ r_M f s` everywhere on `(-k₀, k₀)`. -/
theorem classical_fourier_diffraction_eqOn_Ioo {k₀ r_s r_M : ℝ} (hk₀ : 0 < k₀) (hrsM : r_s < r_M)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    (s : UnitCircle2D) {F : ℝ → ℂ} (hF_cont : ContinuousOn F (Set.Ioo (-k₀) k₀))
    (hF_rep : ∀ φ : 𝓢(ℝ, ℂ), tsupport (φ : ℝ → ℂ) ⊆ Set.Ioo (-k₀) k₀ →
      angularFourierTempered1D
        ((hasTemperateGrowth_measurementTrace_bornScatteredWave hk₀ hrsM hf hsupp
          (contDiff_planeWaveIncident (n := 0) k₀ s).continuous.aestronglyMeasurable
          ⟨1, fun r' ↦ (norm_planeWaveIncident k₀ s r').le⟩).toTemperedDistribution : 𝓢'(ℝ, ℂ))
        φ = ∫ k : ℝ, φ k * F k) :
    ∀ k ∈ Set.Ioo (-k₀) k₀, F k = fdtPlaneWaveFreq k₀ r_M f s k :=
  eqOn_Ioo_of_forall_schwartz_integral_eq hF_cont
    (continuousOn_fdtPlaneWaveFreq k₀ r_M hf hsupp s) fun φ hφ ↦
    (hF_rep φ hφ).symm.trans (classical_fourier_diffraction_tempered hk₀ hrsM hf hsupp s φ hφ)

/-- Generalized Fourier diffraction right-hand side:
`√(π / 2) * (i * exp(i * κ(k) * r_M) / κ(k)) * ∫_{𝕊¹} a(s) ℱf(h(k) - k₀ s) ds`. -/
def fdtGeneralizedFreq (k₀ r_M : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (a : UnitCircle2D → ℂ)
    (k : ℝ) : ℂ :=
  fdtPrefactor k₀ r_M k *
    ∫ s : UnitCircle2D, a s * angularFourier2D f (waveVec k₀ k - k₀ • s.1) ∂sphereArcMeasure

lemma fdtGeneralizedFreq_def (k₀ r_M : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (a : UnitCircle2D → ℂ) (k : ℝ) :
    fdtGeneralizedFreq k₀ r_M f a k =
      fdtPrefactor k₀ r_M k *
        ∫ s : UnitCircle2D,
          a s * angularFourier2D f (waveVec k₀ k - k₀ • s.1) ∂sphereArcMeasure := by rfl

/-- Averaged classical Fourier diffraction relation:
`∫_{𝕊¹} a(s) * fdtPlaneWaveFreq k₀ r_M f s k ds = fdtGeneralizedFreq k₀ r_M f a k`. -/
theorem integral_fdtPlaneWaveFreq_eq_fdtGeneralizedFreq (k₀ r_M : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (a : UnitCircle2D → ℂ) (k : ℝ) :
    ∫ s : UnitCircle2D, a s * fdtPlaneWaveFreq k₀ r_M f s k ∂sphereArcMeasure =
      fdtGeneralizedFreq k₀ r_M f a k := by
  rw [fdtGeneralizedFreq_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only
  rw [fdtPlaneWaveFreq_def]
  ring

/-- Continuity of `fdtGeneralizedFreq k₀ r_M f a` on `(-k₀, k₀)` for compactly supported
`f ∈ L²(ℝ²)` and `a ∈ L²(𝕊¹)`. -/
theorem continuousOn_fdtGeneralizedFreq {r_s : ℝ} (k₀ r_M : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    {a : UnitCircle2D → ℂ} (ha : MemLp a 2 sphereArcMeasure) :
    ContinuousOn (fdtGeneralizedFreq k₀ r_M f a) (Set.Ioo (-k₀) k₀) := by
  have heq : fdtGeneralizedFreq k₀ r_M f a = fun k : ℝ ↦
      fdtPrefactor k₀ r_M k *
        ∫ s : UnitCircle2D,
          a s * angularFourier2D f (waveVec k₀ k - k₀ • s.1) ∂sphereArcMeasure :=
    funext (fdtGeneralizedFreq_def k₀ r_M f a)
  rw [heq]
  obtain ⟨_, B, _, hB⟩ := exists_norm_angularFourier2D_le hf hsupp
  have ha_int : Integrable a sphereArcMeasure := ha.integrable one_le_two
  have hcont_F := (contDiff_angularFourier2D hf hsupp).continuous
  have hmeas_int : ∀ k : ℝ, AEStronglyMeasurable (fun s : UnitCircle2D ↦
      a s * angularFourier2D f (waveVec k₀ k - k₀ • s.1)) sphereArcMeasure := fun k ↦ by
    have hs_cont : Continuous (fun s : UnitCircle2D ↦ waveVec k₀ k - k₀ • s.1) :=
      continuous_const.sub (continuous_subtype_val.const_smul k₀)
    exact ha_int.aestronglyMeasurable.mul (hcont_F.comp hs_cont).aestronglyMeasurable
  have hcont_s : ∀ s : UnitCircle2D, Continuous (fun k : ℝ ↦
      a s * angularFourier2D f (waveVec k₀ k - k₀ • s.1)) := fun s ↦ by
    have hk_cont : Continuous (fun k : ℝ ↦ waveVec k₀ k - k₀ • s.1) :=
      (continuous_waveVec k₀).sub continuous_const
    exact continuous_const.mul (hcont_F.comp hk_cont)
  have hint_cont : Continuous (fun k : ℝ ↦
      ∫ s : UnitCircle2D, a s * angularFourier2D f (waveVec k₀ k - k₀ • s.1) ∂sphereArcMeasure) :=
    continuous_of_dominated (bound := fun s ↦ ‖a s‖ * B) hmeas_int
      (fun k ↦ .of_forall fun s ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
      (ha_int.norm.mul_const B) (.of_forall hcont_s)
  exact (continuousOn_fdtPrefactor k₀ r_M).mul hint_cont.continuousOn

/-- **Generalized Fourier diffraction theorem**: for `0 < k₀`, `r_s < r_M`, `f ∈ L²(ℝ²)`
supported a.e. inside `B_{r_s}(0)`, and any beam profile `a ∈ L²(𝕊¹)`, the distributional angular
Fourier transform of the Born measurement trace `v(r₁) = u(r₁, r_M)` acts on every Schwartz test
function `φ` supported in `(-k₀, k₀)` by integration against `fdtGeneralizedFreq k₀ r_M f a`. -/
theorem fourier_diffraction_tempered {k₀ r_s r_M : ℝ} (hk₀ : 0 < k₀) (hrsM : r_s < r_M)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    {a : UnitCircle2D → ℂ} (ha : MemLp a 2 sphereArcMeasure)
    (φ : 𝓢(ℝ, ℂ)) (hφ : tsupport (φ : ℝ → ℂ) ⊆ Set.Ioo (-k₀) k₀) :
    angularFourierTempered1D
        ((hasTemperateGrowth_measurementTrace_bornScatteredWave hk₀ hrsM hf hsupp
          (contDiff_generalizedIncident ha).continuous.aestronglyMeasurable
          ⟨∫ s : UnitCircle2D, ‖a s‖ ∂sphereArcMeasure,
            norm_generalizedIncident_le k₀ a⟩).toTemperedDistribution : 𝓢'(ℝ, ℂ))
        φ =
      ∫ k : ℝ, φ k * fdtGeneralizedFreq k₀ r_M f a k := by
  have ha_int : Integrable a sphereArcMeasure := ha.integrable one_le_two
  obtain ⟨_, B_f, _, hB_f⟩ := exists_norm_angularFourier2D_le hf hsupp
  obtain ⟨B_v, hB_v, hB_v_bd⟩ :=
    exists_bound_measurementTrace_planeWaveBornScattered_uniform hk₀ hrsM hf hsupp
  let G₁ : UnitCircle2D × ℝ → ℂ := fun p ↦ a p.1 * (φ p.2 * fdtPlaneWaveFreq k₀ r_M f p.1 p.2)
  have hG₁_int : Integrable G₁ (sphereArcMeasure.prod volume) := by
    have hm_G₁ : AEStronglyMeasurable G₁ (sphereArcMeasure.prod volume) := by
      have hcont_ang : Continuous (fun p : UnitCircle2D × ℝ ↦
          angularFourier2D f (waveVec k₀ p.2 - k₀ • p.1.1)) :=
        (contDiff_angularFourier2D hf hsupp).continuous.comp
          (((continuous_waveVec k₀).comp continuous_snd).sub
            ((continuous_subtype_val.comp continuous_fst).const_smul k₀))
      have hm_pref : Measurable (fun p : UnitCircle2D × ℝ ↦ fdtPrefactor k₀ r_M p.2) := by
        have heq : (fun p : UnitCircle2D × ℝ ↦ fdtPrefactor k₀ r_M p.2) = fun p ↦
            ((Real.sqrt (Real.pi / 2) : ℝ) : ℂ) *
              (Complex.I * Complex.exp (Complex.I * ((kappa k₀ p.2 * r_M : ℝ) : ℂ)) /
                (kappa k₀ p.2 : ℂ)) := funext fun p ↦ fdtPrefactor_def k₀ r_M p.2
        rw [heq]
        have hkap : Continuous (fun p : UnitCircle2D × ℝ ↦ kappa k₀ p.2) :=
          (continuous_kappa k₀).comp continuous_snd
        exact measurable_const.mul ((measurable_const.mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (hkap.mul continuous_const)))).measurable).div
          (Complex.continuous_ofReal.comp hkap).measurable)
      have hm_rhs : Measurable (fun p : UnitCircle2D × ℝ ↦
          φ p.2 * fdtPlaneWaveFreq k₀ r_M f p.1 p.2) :=
        ((φ.continuous.comp continuous_snd).measurable).mul
          (hm_pref.mul hcont_ang.measurable)
      exact ha_int.aestronglyMeasurable.comp_fst.mul hm_rhs.aestronglyMeasurable
    let b_k : ℝ → ℝ := fun k ↦ (SchwartzMap.seminorm ℂ 0 0 φ * Real.sqrt (Real.pi / 2) * B_f) *
      (Set.Ioo (-k₀) k₀).indicator (fun t ↦ (kappa k₀ t)⁻¹) k
    have hb_k_int : Integrable b_k volume :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr
        (integrableOn_inv_kappa_Ioo hk₀)).const_mul _
    refine (ha_int.norm.mul_prod hb_k_int).mono' hm_G₁ (.of_forall fun p ↦ ?_)
    dsimp only [G₁, b_k]
    by_cases hk : p.2 ∈ Set.Ioo (-k₀) k₀
    · rw [Set.indicator_of_mem hk, norm_mul, norm_mul]
      have hpref : ‖fdtPrefactor k₀ r_M p.2‖ =
          Real.sqrt (Real.pi / 2) * (kappa k₀ p.2)⁻¹ := by
        rw [fdtPrefactor_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          norm_div, norm_mul, Complex.norm_I, norm_exp_I_ofReal, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (kappa_nonneg k₀ p.2), one_div]
      have hfdt_bd : ‖fdtPlaneWaveFreq k₀ r_M f p.1 p.2‖ ≤
          Real.sqrt (Real.pi / 2) * B_f * (kappa k₀ p.2)⁻¹ := by
        rw [fdtPlaneWaveFreq_def, norm_mul, hpref]
        have h1 : Real.sqrt (Real.pi / 2) * (kappa k₀ p.2)⁻¹ *
              ‖angularFourier2D f (waveVec k₀ p.2 - k₀ • p.1.1)‖ ≤
            Real.sqrt (Real.pi / 2) * (kappa k₀ p.2)⁻¹ * B_f :=
          mul_le_mul_of_nonneg_left (hB_f _)
            (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (kappa_nonneg _ _)))
        linarith
      have hφ_bd : ‖φ p.2‖ ≤ SchwartzMap.seminorm ℂ 0 0 φ := SchwartzMap.norm_le_seminorm ℂ φ p.2
      have hinner_bd : ‖φ p.2‖ * ‖fdtPlaneWaveFreq k₀ r_M f p.1 p.2‖ ≤
          SchwartzMap.seminorm ℂ 0 0 φ * Real.sqrt (Real.pi / 2) * B_f * (kappa k₀ p.2)⁻¹ := by
        calc ‖φ p.2‖ * ‖fdtPlaneWaveFreq k₀ r_M f p.1 p.2‖
            ≤ SchwartzMap.seminorm ℂ 0 0 φ * (Real.sqrt (Real.pi / 2) * B_f * (kappa k₀ p.2)⁻¹) :=
              mul_le_mul hφ_bd hfdt_bd (norm_nonneg _)
                ((norm_nonneg _).trans hφ_bd)
          _ = _ := by ring
      exact mul_le_mul_of_nonneg_left hinner_bd (norm_nonneg _)
    · have hφ0 : φ p.2 = 0 := schwartz_eq_zero_of_notMem_Ioo hφ hk
      rw [hφ0, zero_mul, mul_zero, norm_zero]
      exact mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity)
        (Set.indicator_nonneg (fun t _ ↦ inv_nonneg.mpr (kappa_nonneg _ _)) _))
  let G₂ : UnitCircle2D × ℝ → ℂ := fun p ↦
    a p.1 * (angularFourier1D φ p.2 * measurementTrace (planeWaveBornScattered k₀ f p.1) r_M p.2)
  have hG₂_int : Integrable G₂ (sphereArcMeasure.prod volume) := by
    have hm_1 : Continuous (fun p : UnitCircle2D × ℝ ↦ angularFourier1D φ p.2) := by
      rw [show (fun p : UnitCircle2D × ℝ ↦ angularFourier1D φ p.2) =
          fun p ↦ angularFourierSchwartz1D φ p.2 from
        funext fun p ↦ (angularFourierSchwartz1D_apply φ p.2).symm]
      exact (angularFourierSchwartz1D φ).continuous.comp continuous_snd
    have hm_v := continuous_measurementTrace_planeWaveBornScattered_prod hk₀ hrsM hf hsupp
    have hm_G₂ : AEStronglyMeasurable G₂ (sphereArcMeasure.prod volume) :=
      ha_int.aestronglyMeasurable.comp_fst.mul (hm_1.mul hm_v).aestronglyMeasurable
    have hdom : Integrable (fun p : UnitCircle2D × ℝ ↦
        ‖a p.1‖ * (B_v * ‖angularFourierSchwartz1D φ p.2‖)) (sphereArcMeasure.prod volume) :=
      ha_int.norm.mul_prod ((angularFourierSchwartz1D φ).integrable.norm.const_mul B_v)
    refine hdom.mono' hm_G₂ (.of_forall fun p ↦ ?_)
    dsimp only [G₂]
    rw [angularFourierSchwartz1D_apply, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (hB_v_bd p.1 p.2) (norm_nonneg _)).trans_eq (mul_comm _ _))
      (norm_nonneg _)
  have hRHS_swap : (∫ k : ℝ, φ k * fdtGeneralizedFreq k₀ r_M f a k) =
      ∫ s : UnitCircle2D, (∫ k : ℝ, G₁ (s, k)) ∂sphereArcMeasure := by
    rw [show (∫ k : ℝ, φ k * fdtGeneralizedFreq k₀ r_M f a k) =
        ∫ k : ℝ, ∫ s : UnitCircle2D, G₁ (s, k) ∂sphereArcMeasure from
      integral_congr_ae (.of_forall fun k ↦ by
        dsimp only [G₁]
        rw [← integral_fdtPlaneWaveFreq_eq_fdtGeneralizedFreq, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun s ↦ by dsimp only; ring))]
    exact (integral_integral_swap hG₁_int).symm
  have hmid : (∫ s : UnitCircle2D, (∫ k : ℝ, G₁ (s, k)) ∂sphereArcMeasure) =
      ∫ s : UnitCircle2D, (∫ x : ℝ, G₂ (s, x)) ∂sphereArcMeasure := by
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    have hclass := classical_fourier_diffraction_tempered hk₀ hrsM hf hsupp s φ hφ
    rw [angularFourierTempered1D_toTemperedDistribution_apply] at hclass
    dsimp only [G₁, G₂]
    rw [integral_const_mul, ← hclass, integral_const_mul, ← planeWaveBornScattered_def]
  rw [angularFourierTempered1D_toTemperedDistribution_apply, hRHS_swap, hmid,
    integral_integral_swap hG₂_int]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only [G₂]
  rw [← integral_measurementTrace_planeWaveBornScattered_eq hk₀ hf hsupp ha r_M x,
    ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun s ↦ by dsimp only; ring)

/-- Uniqueness of the generalized Fourier diffraction representation on `(-k₀, k₀)`: any
continuous function on `(-k₀, k₀)` representing `ℱ(u|_{r₂ = r_M})` against compactly supported
Schwartz test functions in `(-k₀, k₀)` agrees with `fdtGeneralizedFreq k₀ r_M f a` everywhere on
`(-k₀, k₀)`. -/
theorem fourier_diffraction_eqOn_Ioo {k₀ r_s r_M : ℝ} (hk₀ : 0 < k₀) (hrsM : r_s < r_M)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    {a : UnitCircle2D → ℂ} (ha : MemLp a 2 sphereArcMeasure)
    {F : ℝ → ℂ} (hF_cont : ContinuousOn F (Set.Ioo (-k₀) k₀))
    (hF_rep : ∀ φ : 𝓢(ℝ, ℂ), tsupport (φ : ℝ → ℂ) ⊆ Set.Ioo (-k₀) k₀ →
      angularFourierTempered1D
        ((hasTemperateGrowth_measurementTrace_bornScatteredWave hk₀ hrsM hf hsupp
          (contDiff_generalizedIncident ha).continuous.aestronglyMeasurable
          ⟨∫ s : UnitCircle2D, ‖a s‖ ∂sphereArcMeasure,
            norm_generalizedIncident_le k₀ a⟩).toTemperedDistribution : 𝓢'(ℝ, ℂ))
        φ = ∫ k : ℝ, φ k * F k) :
    ∀ k ∈ Set.Ioo (-k₀) k₀, F k = fdtGeneralizedFreq k₀ r_M f a k :=
  eqOn_Ioo_of_forall_schwartz_integral_eq hF_cont
    (continuousOn_fdtGeneralizedFreq k₀ r_M hf hsupp ha) fun φ hφ ↦
    (hF_rep φ hφ).symm.trans (fourier_diffraction_tempered hk₀ hrsM hf hsupp ha φ hφ)

end FourierDiffractionTheorem

/-! ### 3. Rotated Measurements, Operator Equation $\mathcal{A}(g_k) = m_k$, and End-to-End TSVD -/

section RotatedMeasurementsAndBridge

/-- Temperate growth of the measurement-line trace of the rotated Born scattered wave
`rotatedBornScattered k₀ f a θ`. -/
theorem hasTemperateGrowth_measurementTrace_rotatedBornScattered {k₀ r_s r_M : ℝ}
    (hk₀ : 0 < k₀) (hrsM : r_s < r_M) {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    {a : UnitCircle2D → ℂ} (ha : MemLp a 2 sphereArcMeasure) (θ : ℝ) :
    Function.HasTemperateGrowth
      (measurementTrace (rotatedBornScattered k₀ f a θ) r_M) := by
  rw [rotatedBornScattered_eq_bornScatteredWave_rotatedBeamProfile]
  exact hasTemperateGrowth_measurementTrace_bornScatteredWave hk₀ hrsM hf hsupp
    (contDiff_generalizedIncident (memLp_rotatedBeamProfile θ ha)).continuous.aestronglyMeasurable
    ⟨∫ s : UnitCircle2D, ‖rotatedBeamProfile θ a s‖ ∂sphereArcMeasure,
      norm_generalizedIncident_le k₀ (rotatedBeamProfile θ a)⟩

/-- Generalized Fourier diffraction theorem applied to the rotated Born scattered field
`rotatedBornScattered k₀ f a θ`. -/
theorem rotated_fourier_diffraction_tempered {k₀ r_s r_M : ℝ} (hk₀ : 0 < k₀) (hrsM : r_s < r_M)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    {a : UnitCircle2D → ℂ} (ha : MemLp a 2 sphereArcMeasure) (θ : ℝ)
    (φ : 𝓢(ℝ, ℂ)) (hφ : tsupport (φ : ℝ → ℂ) ⊆ Set.Ioo (-k₀) k₀) :
    angularFourierTempered1D
        ((hasTemperateGrowth_measurementTrace_rotatedBornScattered hk₀ hrsM hf hsupp ha
          θ).toTemperedDistribution : 𝓢'(ℝ, ℂ))
        φ =
      ∫ k : ℝ, φ k * fdtGeneralizedFreq k₀ r_M f (rotatedBeamProfile θ a) k := by
  have heq :
      (hasTemperateGrowth_measurementTrace_rotatedBornScattered hk₀ hrsM hf hsupp ha
          θ).toTemperedDistribution =
        (hasTemperateGrowth_measurementTrace_bornScatteredWave hk₀ hrsM hf hsupp
          (contDiff_generalizedIncident
            (memLp_rotatedBeamProfile θ ha)).continuous.aestronglyMeasurable
          ⟨∫ s : UnitCircle2D, ‖rotatedBeamProfile θ a s‖ ∂sphereArcMeasure,
            norm_generalizedIncident_le k₀ (rotatedBeamProfile θ a)⟩).toTemperedDistribution := by
    ext ψ
    simp [rotatedBornScattered_eq_bornScatteredWave_rotatedBeamProfile]
  rw [heq]
  exact fourier_diffraction_tempered hk₀ hrsM hf hsupp (memLp_rotatedBeamProfile θ ha) φ hφ

/-- Rescaling factor `-√(2 / π) * i * κ(k) * exp(-i * κ(k) * r_M)` relating the measurement
line Fourier slice to the rescaled $k$-space data. -/
def kSpaceInvPrefactor (k₀ r_M k : ℝ) : ℂ :=
  -((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) * Complex.I * (kappa k₀ k : ℂ) *
    Complex.exp (-Complex.I * ((kappa k₀ k * r_M : ℝ) : ℂ))

lemma kSpaceInvPrefactor_def (k₀ r_M k : ℝ) :
    kSpaceInvPrefactor k₀ r_M k =
      -((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) * Complex.I * (kappa k₀ k : ℂ) *
        Complex.exp (-Complex.I * ((kappa k₀ k * r_M : ℝ) : ℂ)) := by rfl

/-- Exact reciprocal identity `kSpaceInvPrefactor k₀ r_M k * fdtPrefactor k₀ r_M k = 1` on the
propagating frequency interval `(-k₀, k₀)`. -/
theorem kSpaceInvPrefactor_mul_fdtPrefactor {k₀ r_M k : ℝ} (hk : k ∈ Set.Ioo (-k₀) k₀) :
    kSpaceInvPrefactor k₀ r_M k * fdtPrefactor k₀ r_M k = 1 := by
  have hkap : (kappa k₀ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (kappa_pos hk).ne'
  have hsqrt : Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero], Real.sqrt_one]
  have hexp : Complex.exp (-Complex.I * ((kappa k₀ k * r_M : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((kappa k₀ k * r_M : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  rw [kSpaceInvPrefactor_def, fdtPrefactor_def]
  calc -((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) * Complex.I * (kappa k₀ k : ℂ) *
          Complex.exp (-Complex.I * ((kappa k₀ k * r_M : ℝ) : ℂ)) *
        (((Real.sqrt (Real.pi / 2) : ℝ) : ℂ) *
          (Complex.I * Complex.exp (Complex.I * ((kappa k₀ k * r_M : ℝ) : ℂ)) /
            (kappa k₀ k : ℂ)))
      = (-(Complex.I * Complex.I)) *
          ((Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2) : ℝ) : ℂ) *
          ((kappa k₀ k : ℂ) / (kappa k₀ k : ℂ)) *
          (Complex.exp (-Complex.I * ((kappa k₀ k * r_M : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((kappa k₀ k * r_M : ℝ) : ℂ))) := by
        push_cast; ring
    _ = 1 := by
        rw [Complex.I_mul_I, neg_neg, hsqrt, Complex.ofReal_one, div_self hkap, hexp]
        ring

/-- Rescaled $k$-space measurement defined directly from a Fourier-slice representative `F_u θ k`
of `ℱ(u_θ|_{r₂ = r_M})`:
`m(k, θ) := -√(2 / π) * i * κ(k) * exp(-i * κ(k) * r_M) * F_u θ k`. -/
def kSpaceMeasFromFourier (k₀ r_M : ℝ) (F_u : ℝ → ℝ → ℂ) (k θ : ℝ) : ℂ :=
  kSpaceInvPrefactor k₀ r_M k * F_u θ k

lemma kSpaceMeasFromFourier_def (k₀ r_M : ℝ) (F_u : ℝ → ℝ → ℂ) (k θ : ℝ) :
    kSpaceMeasFromFourier k₀ r_M F_u k θ = kSpaceInvPrefactor k₀ r_M k * F_u θ k := by rfl

/-- Canonical $k$-space measurement function:
`m(k, θ) = ∫_{𝕊¹} a(R_θ^⊤ s) ℱf(h(k) - k₀ s) ds`. -/
def kSpaceMeas (k₀ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (a : UnitCircle2D → ℂ)
    (k θ : ℝ) : ℂ :=
  ∫ s : UnitCircle2D,
    rotatedBeamProfile θ a s * angularFourier2D f (waveVec k₀ k - k₀ • s.1) ∂sphereArcMeasure

lemma kSpaceMeas_def (k₀ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (a : UnitCircle2D → ℂ)
    (k θ : ℝ) :
    kSpaceMeas k₀ f a k θ = ∫ s : UnitCircle2D,
      rotatedBeamProfile θ a s *
        angularFourier2D f (waveVec k₀ k - k₀ • s.1) ∂sphereArcMeasure := by rfl

/-- Exact relation `m(k, θ) = kSpaceInvPrefactor k₀ r_M k * fdtGeneralizedFreq ...` on
`(-k₀, k₀)`. -/
theorem kSpaceMeas_eq_fdtGeneralizedFreq {k₀ r_M k : ℝ} (hk : k ∈ Set.Ioo (-k₀) k₀)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (a : UnitCircle2D → ℂ) (θ : ℝ) :
    kSpaceMeas k₀ f a k θ =
      kSpaceInvPrefactor k₀ r_M k * fdtGeneralizedFreq k₀ r_M f (rotatedBeamProfile θ a) k := by
  rw [kSpaceMeas_def, fdtGeneralizedFreq_def, ← mul_assoc,
    kSpaceInvPrefactor_mul_fdtPrefactor hk, one_mul]

/-- Agreement between `kSpaceMeasFromFourier` and `kSpaceMeas` for any continuous representative
`F_u` of the distributional angular Fourier transform of
`measurementTrace (rotatedBornScattered k₀ f a θ) r_M` on `(-k₀, k₀)`. -/
theorem kSpaceMeasFromFourier_eq_kSpaceMeas {k₀ r_s r_M : ℝ} (hk₀ : 0 < k₀) (hrsM : r_s < r_M)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    {a : UnitCircle2D → ℂ} (ha : MemLp a 2 sphereArcMeasure)
    {F_u : ℝ → ℝ → ℂ} (θ : ℝ) (hF_cont : ContinuousOn (F_u θ) (Set.Ioo (-k₀) k₀))
    (hF_rep : ∀ φ : 𝓢(ℝ, ℂ), tsupport (φ : ℝ → ℂ) ⊆ Set.Ioo (-k₀) k₀ →
      angularFourierTempered1D
        ((hasTemperateGrowth_measurementTrace_rotatedBornScattered hk₀ hrsM hf hsupp ha
          θ).toTemperedDistribution : 𝓢'(ℝ, ℂ))
        φ = ∫ k : ℝ, φ k * F_u θ k)
    {k : ℝ} (hk : k ∈ Set.Ioo (-k₀) k₀) :
    kSpaceMeasFromFourier k₀ r_M F_u k θ = kSpaceMeas k₀ f a k θ := by
  have heq : F_u θ k = fdtGeneralizedFreq k₀ r_M f (rotatedBeamProfile θ a) k := by
    refine eqOn_Ioo_of_forall_schwartz_integral_eq hF_cont
      (continuousOn_fdtGeneralizedFreq k₀ r_M hf hsupp (memLp_rotatedBeamProfile θ ha))
      (fun φ hφ ↦ (hF_rep φ hφ).symm.trans
        (rotated_fourier_diffraction_tempered hk₀ hrsM hf hsupp ha θ φ hφ)) k hk
  rw [kSpaceMeasFromFourier_def, heq, kSpaceMeas_eq_fdtGeneralizedFreq hk]

/-- Polar-coordinate representation:
`m(k, θ) = ∫_{-π}^{π} a(s(φ - θ)) ℱf(h(k) - k₀ s(φ)) dφ`. -/
theorem kSpaceMeas_eq_intervalIntegral (k₀ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (a : UnitCircle2D → ℂ) (k θ : ℝ) :
    kSpaceMeas k₀ f a k θ = ∫ φ in (-Real.pi)..Real.pi,
      a (unitCircleParam (φ - θ)) * kSpaceTargetSlice k₀ f k φ := by
  rw [kSpaceMeas_def, integral_sphereArcMeasure_eq_intervalIntegral]
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [rotatedBeamProfile_unitCircleParam, kSpaceTargetSlice_def, freqCoverageMap_def]

/-- Periodicity `Function.Periodic (kSpaceMeas k₀ f a k) (2 * π)` of each fixed-`k` measurement
slice. -/
theorem periodic_kSpaceMeas (k₀ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (a : UnitCircle2D → ℂ)
    (k : ℝ) :
    Function.Periodic (kSpaceMeas k₀ f a k) (2 * Real.pi) := fun θ ↦ by
  rw [kSpaceMeas_eq_intervalIntegral, kSpaceMeas_eq_intervalIntegral]
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [show φ - (θ + 2 * Real.pi) = φ - θ - 2 * Real.pi by ring]
  have hsub : unitCircleParam (φ - θ - 2 * Real.pi) = unitCircleParam (φ - θ) := by
    simpa [sub_add_cancel] using (unitCircleParam_add_two_pi (φ - θ - 2 * Real.pi)).symm
  rw [hsub]

/-- Square-integrability of `kSpaceMeas k₀ f a k` on `[-π, π]`: `m(k, ·) ∈ L²([-π, π])`. -/
theorem memLp_kSpaceMeas (k₀ k : ℝ) {r_s : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    {a : UnitCircle2D → ℂ} (ha : MemLp a 2 sphereArcMeasure) :
    MemLp (kSpaceMeas k₀ f a k) 2 normalizedAngleMeasure := by
  let a_fn : ℝ → ℂ := fun φ ↦ a (unitCircleParam φ)
  let aLp : Lp ℂ 2 normalizedAngleMeasure := (memLp_comp_unitCircleParam ha).toLp a_fn
  let gLp : Lp ℂ 2 normalizedAngleMeasure :=
    (memLp_kSpaceTargetSlice k₀ k hf hsupp).toLp (kSpaceTargetSlice k₀ f k)
  have hae : (beamConvOp aLp gLp : ℝ → ℂ) =ᵐ[normalizedAngleMeasure] kSpaceMeas k₀ f a k := by
    filter_upwards [beamConvOp_ae_eq_intervalIntegral (periodic_comp_unitCircleParam a)
      (memLp_comp_unitCircleParam ha) gLp] with θ hθ
    rw [hθ, kSpaceMeas_eq_intervalIntegral]
    have hae_g : ∀ᵐ φ ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        gLp φ = kSpaceTargetSlice k₀ f k φ := by
      have hle : volume.restrict (Set.Ioc (-Real.pi) Real.pi) =
          ENNReal.ofReal (2 * Real.pi) • normalizedAngleMeasure := by
        rw [normalizedAngleMeasure_def, Measure.restrict_congr_set Ioc_ae_eq_Icc, smul_smul,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
          one_smul]
      rw [hle]
      exact (memLp_kSpaceTargetSlice k₀ k hf hsupp).coeFn_toLp.filter_mono
        (Measure.ae_smul_measure_le _)
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    exact integral_congr_ae (hae_g.mono fun φ hφ ↦ by dsimp only [a_fn]; rw [hφ])
  exact (Lp.memLp (beamConvOp aLp gLp)).ae_eq hae

/-- **Operator-equation bridge**: for every `k ∈ ℝ`,
`beamConvOp aLp (gLp k) = mLp k` in `Lp ℂ 2 normalizedAngleMeasure`. -/
theorem beamConvOp_kSpaceTargetSlice_eq_kSpaceMeas (k₀ k : ℝ) {r_s : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    {a : UnitCircle2D → ℂ} (ha : MemLp a 2 sphereArcMeasure) :
    beamConvOp ((memLp_comp_unitCircleParam ha).toLp (fun φ : ℝ ↦ a (unitCircleParam φ)))
        ((memLp_kSpaceTargetSlice k₀ k hf hsupp).toLp (kSpaceTargetSlice k₀ f k)) =
      (memLp_kSpaceMeas k₀ k hf hsupp ha).toLp (kSpaceMeas k₀ f a k) := by
  let a_fn : ℝ → ℂ := fun φ ↦ a (unitCircleParam φ)
  let aLp : Lp ℂ 2 normalizedAngleMeasure := (memLp_comp_unitCircleParam ha).toLp a_fn
  let gLp : Lp ℂ 2 normalizedAngleMeasure :=
    (memLp_kSpaceTargetSlice k₀ k hf hsupp).toLp (kSpaceTargetSlice k₀ f k)
  refine Lp.ext ?_
  filter_upwards [beamConvOp_ae_eq_intervalIntegral (periodic_comp_unitCircleParam a)
      (memLp_comp_unitCircleParam ha) gLp,
    (memLp_kSpaceMeas k₀ k hf hsupp ha).coeFn_toLp] with θ hθ hm
  rw [hm, hθ, kSpaceMeas_eq_intervalIntegral]
  have hae_g : ∀ᵐ φ ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      gLp φ = kSpaceTargetSlice k₀ f k φ := by
    have hle : volume.restrict (Set.Ioc (-Real.pi) Real.pi) =
        ENNReal.ofReal (2 * Real.pi) • normalizedAngleMeasure := by
      rw [normalizedAngleMeasure_def, Measure.restrict_congr_set Ioc_ae_eq_Icc, smul_smul,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
        one_smul]
    rw [hle]
    exact (memLp_kSpaceTargetSlice k₀ k hf hsupp).coeFn_toLp.filter_mono
      (Measure.ae_smul_measure_le _)
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  exact integral_congr_ae (hae_g.mono fun φ hφ ↦ by dsimp only [a_fn]; rw [hφ])

/-- Square-integrability of the Fourier-derived $k$-space slice `kSpaceMeasFromFourier k₀ r_M F_u k`
on `[-π, π]` whenever `F_u` represents the distributional angular Fourier transform of the rotated
Born measurement traces on `(-k₀, k₀)`. -/
theorem memLp_kSpaceMeasFromFourier {k₀ r_s r_M : ℝ} (hk₀ : 0 < k₀) (hrsM : r_s < r_M)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    {a : UnitCircle2D → ℂ} (ha : MemLp a 2 sphereArcMeasure)
    {F_u : ℝ → ℝ → ℂ} (hF_cont : ∀ θ : ℝ, ContinuousOn (F_u θ) (Set.Ioo (-k₀) k₀))
    (hF_rep : ∀ (θ : ℝ) (φ : 𝓢(ℝ, ℂ)), tsupport (φ : ℝ → ℂ) ⊆ Set.Ioo (-k₀) k₀ →
      angularFourierTempered1D
        ((hasTemperateGrowth_measurementTrace_rotatedBornScattered hk₀ hrsM hf hsupp ha
          θ).toTemperedDistribution : 𝓢'(ℝ, ℂ))
        φ = ∫ k : ℝ, φ k * F_u θ k)
    {k : ℝ} (hk : k ∈ Set.Ioo (-k₀) k₀) :
    MemLp (kSpaceMeasFromFourier k₀ r_M F_u k) 2 normalizedAngleMeasure := by
  have heq : kSpaceMeasFromFourier k₀ r_M F_u k = kSpaceMeas k₀ f a k :=
    funext fun θ ↦ kSpaceMeasFromFourier_eq_kSpaceMeas hk₀ hrsM hf hsupp ha θ
      (hF_cont θ) (hF_rep θ) hk
  rw [heq]
  exact memLp_kSpaceMeas k₀ k hf hsupp ha

/-- **End-to-end forward-to-inversion convergence theorem**: starting from rotated Born
measurement traces `measurementTrace (rotatedBornScattered k₀ f a θ) r_M` (`r_M > r_s`), any
continuous family `F_u θ` representing `ℱ(u_θ|_{r₂ = r_M})` on `(-k₀, k₀)` yields rescaled
$k$-space data `m(k, θ) = kSpaceMeasFromFourier k₀ r_M F_u k θ` whose two-step TSVD
backpropagated reconstructions `backpropagatedSolution k₀ aLp m_slice N` converge uniformly on
$\mathbb{R}^2$ to the low-pass Fourier approximation `lowPassApprox k₀ f` as `N → ∞`, provided all
beam Fourier coefficients $a_n$ are nonzero. -/
theorem end_to_end_backpropagatedSolution_tendstoUniformly {k₀ r_s r_M : ℝ} (hk₀ : 0 < k₀)
    (hrsM : r_s < r_M) {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    {a : UnitCircle2D → ℂ} (ha : MemLp a 2 sphereArcMeasure)
    (ha_nz : ∀ n : ℤ, beamFourierCoeff
      ((memLp_comp_unitCircleParam ha).toLp (fun φ : ℝ ↦ a (unitCircleParam φ))) n ≠ 0)
    {F_u : ℝ → ℝ → ℂ} (hF_cont : ∀ θ : ℝ, ContinuousOn (F_u θ) (Set.Ioo (-k₀) k₀))
    (hF_rep : ∀ (θ : ℝ) (φ : 𝓢(ℝ, ℂ)), tsupport (φ : ℝ → ℂ) ⊆ Set.Ioo (-k₀) k₀ →
      angularFourierTempered1D
        ((hasTemperateGrowth_measurementTrace_rotatedBornScattered hk₀ hrsM hf hsupp ha
          θ).toTemperedDistribution : 𝓢'(ℝ, ℂ))
        φ = ∫ k : ℝ, φ k * F_u θ k) :
    let aLp : Lp ℂ 2 normalizedAngleMeasure :=
      (memLp_comp_unitCircleParam ha).toLp (fun φ : ℝ ↦ a (unitCircleParam φ))
    let m_slice : ℝ → Lp ℂ 2 normalizedAngleMeasure := fun k ↦
      if hk : k ∈ Set.Ioo (-k₀) k₀ then
        (memLp_kSpaceMeasFromFourier hk₀ hrsM hf hsupp ha hF_cont hF_rep hk).toLp
          (kSpaceMeasFromFourier k₀ r_M F_u k)
      else 0
    TendstoUniformly (fun N r ↦ backpropagatedSolution k₀ aLp m_slice N r)
      (lowPassApprox k₀ f) atTop := by
  intro aLp m_slice
  refine tendstoUniformly_backpropagatedSolution_lowPassApprox hk₀ ha_nz hf hsupp fun k hk ↦ ?_
  dsimp only [m_slice]
  simp only [hk, ↓reduceDIte]
  rw [beamConvOp_kSpaceTargetSlice_eq_kSpaceMeas k₀ k hf hsupp ha]
  refine Lp.ext ?_
  filter_upwards [(memLp_kSpaceMeasFromFourier hk₀ hrsM hf hsupp ha hF_cont hF_rep hk).coeFn_toLp,
    (memLp_kSpaceMeas k₀ k hf hsupp ha).coeFn_toLp] with θ h1 h2
  rw [h1, h2, kSpaceMeasFromFourier_eq_kSpaceMeas hk₀ hrsM hf hsupp ha θ (hF_cont θ) (hF_rep θ) hk]

/-- Existence witness verifying non-vacuity of the Fourier representative hypothesis `F_u` in
`end_to_end_backpropagatedSolution_tendstoUniformly` for every `0 < k₀`, `r_s < r_M`, `f`, and
`a ∈ L²(𝕊¹)`. -/
theorem exists_fourier_rep_rotatedBornScattered {k₀ r_s r_M : ℝ} (hk₀ : 0 < k₀)
    (hrsM : r_s < r_M) {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 volume)
    (hsupp : ∀ᵐ r' ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      r' ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r_s → f r' = 0)
    {a : UnitCircle2D → ℂ} (ha : MemLp a 2 sphereArcMeasure) :
    ∃ F_u : ℝ → ℝ → ℂ,
      (∀ θ : ℝ, ContinuousOn (F_u θ) (Set.Ioo (-k₀) k₀)) ∧
      (∀ (θ : ℝ) (φ : 𝓢(ℝ, ℂ)), tsupport (φ : ℝ → ℂ) ⊆ Set.Ioo (-k₀) k₀ →
        angularFourierTempered1D
          ((hasTemperateGrowth_measurementTrace_rotatedBornScattered hk₀ hrsM hf hsupp ha
            θ).toTemperedDistribution : 𝓢'(ℝ, ℂ))
          φ = ∫ k : ℝ, φ k * F_u θ k) :=
  ⟨fun θ k ↦ fdtGeneralizedFreq k₀ r_M f (rotatedBeamProfile θ a) k,
    fun θ ↦ continuousOn_fdtGeneralizedFreq k₀ r_M hf hsupp (memLp_rotatedBeamProfile θ ha),
    fun θ φ hφ ↦ rotated_fourier_diffraction_tempered hk₀ hrsM hf hsupp ha θ φ hφ⟩

end RotatedMeasurementsAndBridge

end Papers.arxiv_2403_16835
