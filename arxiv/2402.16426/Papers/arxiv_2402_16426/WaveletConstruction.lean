module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nenad Teofanov, Filip Tomić, Stefan Tutić,
   "Band-limited wavelets beyond Gevrey regularity", arXiv:2402.16426,
   https://arxiv.org/abs/2402.16426. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.WaveletMRA.GeneralizedMeyer
public import Papers.arxiv_2402_16426.CutoffConstruction
public import Papers.arxiv_2402_16426.ExtendedGevreySuperposition

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Extended-Gevrey Generalized Meyer Wavelet Construction

This module constructs an orthonormal mother wavelet $\psi \in C^\infty(\mathbb{R}) \cap
L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ whose Fourier transform $\widehat{\psi}$ belongs to the
compactly supported extended Gevrey intersection classes $\mathcal{D}_{(\sigma)}(\mathbb{R})$ and
$\mathcal{D}_{\{\sigma\}}(\mathbb{R})$ for any $\sigma > 1$, following Teofanov, Tomić, and
Tutić (*Band-limited wavelets beyond Gevrey regularity*, `arXiv:2402.16426`):

1. **Extended-Gevrey generalized Meyer cutoff**: Integrating a rescaled extended-Gevrey cutoff
   function from `CutoffConstruction` yields a cutoff
   $\theta_a \in \mathcal{E}_{(\sigma)}(\mathbb{R})$ satisfying
   `MeasureTheory.IsGeneralizedMeyerCutoff a θ_a`.
2. **Spectral bell window and mother profile**: Expressing the generalized Meyer wavelet profile
   $b_a(\xi) = b_{\mathrm{pos}}(\xi) + b_{\mathrm{pos}}(-\xi)$ without piecewise gluing across $0$
   shows $b_a \in \mathcal{D}_{(\sigma)}(\mathbb{R})$ and
   $\xi \mapsto e^{i\xi/2} b_a(\xi) \in \mathcal{D}_{(\sigma)}(\mathbb{R})$.
3. **Smoothness and $L^1$ integrability of normalized Fourier transforms**: For any
   $h \in C_c^\infty(\mathbb{R}, \mathbb{C})$, `angularFourierScaled_contDiff` and
   `angularFourierScaled_integrable` establish $C^\infty$ regularity (with explicit iterated
   derivatives) and Lebesgue integrability via two integrations by parts.
4. **Extended-Gevrey orthonormal mother wavelet**: Specializing to the generalized Meyer mother
   wavelet gives `ExtendedGevreyMeyerWaveletData` and `exists_extendedGevrey_orthonormal_wavelet`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_16426

open Real MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace

/-! ### 1. Extended-Gevrey Generalized Meyer Cutoff $\theta_a$ -/

section GeneralizedMeyerCutoff

/-- Generalized Meyer cutoff property for the cumulative integral of a scaled symmetric
compactly supported bump function `φ` with `∫ φ = 1` and `support φ ⊆ [-a, a]`. -/
theorem isGeneralizedMeyerCutoff_integral_Iic {a : ℝ} (ha0 : 0 < a) (ha1 : a < Real.pi / 3)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_even : ∀ x : ℝ, φ (-x) = φ x)
    (hφ_supp : Function.support φ ⊆ Set.Icc (-a) a) (hφ_int : ∫ x : ℝ, φ x = 1) :
    MeasureTheory.IsGeneralizedMeyerCutoff a
      (fun x ↦ ∫ t in Set.Iic x, (Real.pi / 2) * φ t) := by
  have hcs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hφ_supp
  have hint : Integrable (fun t : ℝ ↦ (Real.pi / 2) * φ t) volume :=
    (hφ_cont.integrable_of_hasCompactSupport hcs).const_mul (Real.pi / 2)
  have htot : ∫ t : ℝ, (Real.pi / 2) * φ t = Real.pi / 2 := by
    rw [integral_const_mul, hφ_int, mul_one]
  have hzero_outside : ∀ t : ℝ, t ∉ Set.Icc (-a) a → (Real.pi / 2) * φ t = 0 := fun t ht ↦ by
    have hφ0 : φ t = 0 := by_contra fun hne ↦ ht (hφ_supp (Function.mem_support.mpr hne))
    rw [hφ0, mul_zero]
  rw [MeasureTheory.isGeneralizedMeyerCutoff_iff]
  refine ⟨ha0, ha1, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · have hcont : Continuous ((Real.pi / 2) • φ) := hφ_cont.const_smul (Real.pi / 2)
    have hcs' : HasCompactSupport ((Real.pi / 2) • φ) := hcs.smul_left
    obtain ⟨R, hR⟩ := hcs'.isBounded.subset_closedBall (0 : ℝ)
    let a₀ : ℝ := -(max R 1) - 1
    have hzero_le : ∀ t ≤ a₀, (Real.pi / 2) * φ t = 0 := fun t ht ↦ by_contra fun hne ↦ by
      have hm := Metric.mem_closedBall.mp (hR (subset_tsupport _ hne))
      rw [Real.dist_eq] at hm
      linarith [neg_le_of_abs_le hm, le_max_left R 1]
    have hEq : (fun x : ℝ ↦ ∫ t in Set.Iic x, (Real.pi / 2) * φ t) =
        fun x ↦ ∫ t in a₀..x, (Real.pi / 2) * φ t := funext fun y ↦ by
      by_cases hay : a₀ ≤ y
      · rw [intervalIntegral.integral_of_le hay, ← Set.Iic_union_Ioc_eq_Iic hay,
          setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            hint.integrableOn hint.integrableOn,
          setIntegral_eq_zero_of_forall_eq_zero (t := Set.Iic a₀) hzero_le, zero_add]
      · push Not at hay
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hay.le,
          setIntegral_eq_zero_of_forall_eq_zero (t := Set.Iic y)
            (fun t ht ↦ hzero_le t (ht.trans hay.le)),
          setIntegral_eq_zero_of_forall_eq_zero (t := Set.Ioc y a₀)
            (fun t ht ↦ hzero_le t ht.2), neg_zero]
    rw [hEq]
    exact continuous_iff_continuousAt.mpr fun y ↦
      (intervalIntegral.integral_hasDerivAt_right
        ((continuous_const.mul hφ_cont).intervalIntegrable a₀ y)
        ((continuous_const.mul hφ_cont).stronglyMeasurableAtFilter volume (𝓝 y))
        (continuous_const.mul hφ_cont).continuousAt).continuousAt
  · rw [integral_Iic_eq_integral_Iio]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
      hzero_outside t fun hmem ↦ by linarith [hmem.1, show t < x from ht]
  · have hsum :=
      intervalIntegral.integral_Iic_add_Ioi (b := x) hint.integrableOn hint.integrableOn
    have hzero_right : ∫ t in Set.Ioi x, (Real.pi / 2) * φ t = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        hzero_outside t fun hmem ↦ by linarith [hmem.2, show x < t from ht]
    rw [hzero_right, add_zero, htot] at hsum
    exact hsum
  · have hleft : ∫ t in Set.Iic (-x), (Real.pi / 2) * φ t =
        ∫ t in Set.Ioi x, (Real.pi / 2) * φ t := by
      have hev : (fun t : ℝ ↦ (Real.pi / 2) * φ (-t)) = fun t ↦ (Real.pi / 2) * φ t :=
        funext fun t ↦ congrArg (Real.pi / 2 * ·) (hφ_even t)
      calc ∫ t in Set.Iic (-x), (Real.pi / 2) * φ t
          = ∫ t in Set.Iic (-x), (Real.pi / 2) * φ (-t) := by rw [hev]
        _ = ∫ t in Set.Ioi (-(-x)), (Real.pi / 2) * φ t :=
          integral_comp_neg_Iic (-x) (fun t : ℝ ↦ (Real.pi / 2) * φ t)
        _ = ∫ t in Set.Ioi x, (Real.pi / 2) * φ t := by rw [neg_neg]
    rw [hleft, add_comm,
      intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn, htot]

/-- Extended-Gevrey cumulative cutoff
$\theta_a(x) = \frac{\pi}{2} \int_{-\infty}^x \varphi_a(t)\,dt$ built from
`exists_compactExtendedGevreyInter_cutoff`. -/
@[expose] def thetaCutoff {σ a : ℝ} (hσ : 1 < σ) (ha0 : 0 < a) (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, (Real.pi / 2) * (exists_compactExtendedGevreyInter_cutoff hσ ha0).choose t

/-- Definitional unfolding of `thetaCutoff`. -/
theorem thetaCutoff_def {σ a : ℝ} (hσ : 1 < σ) (ha0 : 0 < a) :
    thetaCutoff hσ ha0 = fun x : ℝ ↦
      ∫ t in Set.Iic x,
        (Real.pi / 2) * (exists_compactExtendedGevreyInter_cutoff hσ ha0).choose t := rfl

/-- Evaluation formula for `thetaCutoff`. -/
@[simp]
theorem thetaCutoff_apply {σ a : ℝ} (hσ : 1 < σ) (ha0 : 0 < a) (x : ℝ) :
    thetaCutoff hσ ha0 x =
      ∫ t in Set.Iic x,
        (Real.pi / 2) * (exists_compactExtendedGevreyInter_cutoff hσ ha0).choose t := rfl

/-- The cumulative cutoff `thetaCutoff hσ ha0` belongs to $\mathcal{E}_{(\sigma)}(\mathbb{R})$. -/
theorem thetaCutoff_extendedGevrey {σ a : ℝ} (hσ : 1 < σ) (ha0 : 0 < a) :
    ExtendedGevreyBeurlingInter σ (fun1D (thetaCutoff hσ ha0)) := by
  have hφ_eg : CompactExtendedGevreyBeurlingInter σ
      (fun1D ((Real.pi / 2) • (exists_compactExtendedGevreyInter_cutoff hσ ha0).choose)) :=
    ((exists_compactExtendedGevreyInter_cutoff hσ ha0).choose_spec.2.2.2.2).smul (Real.pi / 2)
  simpa only [thetaCutoff_def, Pi.smul_apply, smul_eq_mul] using
    integral_Iic_extendedGevreyBeurlingInter hσ.le hφ_eg

/-- The cumulative cutoff `thetaCutoff hσ ha0` also belongs to
$\mathcal{E}_{\{\sigma\}}(\mathbb{R})$. -/
theorem thetaCutoff_extendedGevreyRoumieu {σ a : ℝ} (hσ : 1 < σ) (ha0 : 0 < a) :
    ExtendedGevreyRoumieuInter σ (fun1D (thetaCutoff hσ ha0)) :=
  (thetaCutoff_extendedGevrey hσ ha0).toRoumieuInter

/-- For $0 < a < \pi / 3$ and $\sigma > 1$, `thetaCutoff hσ ha0` is a generalized Meyer cutoff. -/
theorem isGeneralizedMeyerCutoff_thetaCutoff {σ a : ℝ} (hσ : 1 < σ) (ha0 : 0 < a)
    (ha1 : a < Real.pi / 3) :
    MeasureTheory.IsGeneralizedMeyerCutoff a (thetaCutoff hσ ha0) := by
  have hspec := (exists_compactExtendedGevreyInter_cutoff hσ ha0).choose_spec
  have hcont : Continuous (exists_compactExtendedGevreyInter_cutoff hσ ha0).choose :=
    ((contDiff_fun1D_iff _).mp hspec.2.2.2.2.contDiff).continuous
  simpa only [thetaCutoff_def] using
    isGeneralizedMeyerCutoff_integral_Iic ha0 ha1 hcont hspec.2.1 hspec.2.2.1 hspec.2.2.2.1

/-- Existence of a generalized Meyer cutoff $\theta_a \in \mathcal{E}_{(\sigma)}(\mathbb{R})$ for
every $\sigma > 1$ and $a \in (0, \pi / 3)$. -/
theorem exists_generalizedMeyerCutoff_extendedGevrey {σ a : ℝ} (hσ : 1 < σ) (ha0 : 0 < a)
    (ha1 : a < Real.pi / 3) :
    ∃ θ : ℝ → ℝ, MeasureTheory.IsGeneralizedMeyerCutoff a θ ∧
      ExtendedGevreyBeurlingInter σ (fun1D θ) :=
  ⟨thetaCutoff hσ ha0, isGeneralizedMeyerCutoff_thetaCutoff hσ ha0 ha1,
    thetaCutoff_extendedGevrey hσ ha0⟩

end GeneralizedMeyerCutoff

/-! ### 2. Bell Window $b_a$ and Frequency Mother Profile $\widehat{\psi}$ -/

section SpectralProfiles

/-- Smooth decomposition $b_a(\xi) = b_{\mathrm{pos}}(\xi) + b_{\mathrm{pos}}(-\xi)$ of the
generalized Meyer wavelet profile, avoiding piecewise gluing across $\xi = 0$. -/
theorem generalizedMeyerWaveletProfile_eq_add_neg {a : ℝ} {θ : ℝ → ℝ}
    (hθ : MeasureTheory.IsGeneralizedMeyerCutoff a θ) (ξ : ℝ) :
    generalizedMeyerWaveletProfile a θ ξ =
      Real.sin (θ (ξ - Real.pi)) * Real.cos (θ (ξ / 2 - Real.pi)) +
        Real.sin (θ (-ξ - Real.pi)) * Real.cos (θ (-ξ / 2 - Real.pi)) := by
  let b_pos : ℝ → ℝ := fun t ↦ Real.sin (θ (t - Real.pi)) * Real.cos (θ (t / 2 - Real.pi))
  have hnonneg : ∀ t : ℝ, 0 ≤ t → generalizedMeyerWaveletProfile a θ t = b_pos t + b_pos (-t) := by
    intro t ht
    have ha3 := hθ.three_mul_lt_pi
    have hzero : θ (-t - Real.pi) = 0 := hθ.eq_zero_of_le (by linarith [hθ.pos])
    have hbneg : b_pos (-t) = 0 := by simp [b_pos, hzero]
    rw [hbneg, add_zero, generalizedMeyerWaveletProfile_apply, abs_of_nonneg ht,
      generalizedMeyerScalingProfile_eq_cos hθ, abs_of_nonneg (div_nonneg ht zero_le_two)]
  rcases le_total 0 ξ with hξ | hξ
  · exact hnonneg ξ hξ
  · rw [← generalizedMeyerWaveletProfile_even,
      hnonneg (-ξ) (neg_nonneg.mpr hξ), neg_neg, add_comm]

/-- For any smooth generalized Meyer cutoff $\theta$, the wavelet bell profile
`generalizedMeyerWaveletProfile a θ` is smooth ($C^\infty$) and compactly supported. -/
theorem contDiff_generalizedMeyerWaveletProfile {a : ℝ} {θ : ℝ → ℝ}
    (hθ : MeasureTheory.IsGeneralizedMeyerCutoff a θ) (hθ_cd : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (generalizedMeyerWaveletProfile a θ) := by
  have hEq : generalizedMeyerWaveletProfile a θ = fun ξ : ℝ ↦
      Real.sin (θ (ξ - Real.pi)) * Real.cos (θ (ξ / 2 - Real.pi)) +
        Real.sin (θ (-ξ - Real.pi)) * Real.cos (θ (-ξ / 2 - Real.pi)) :=
    funext (generalizedMeyerWaveletProfile_eq_add_neg hθ)
  rw [hEq]
  have hsin : ContDiff ℝ ∞ (fun ξ : ℝ ↦ Real.sin (θ (ξ - Real.pi))) :=
    Real.contDiff_sin.comp (hθ_cd.comp (contDiff_id.sub contDiff_const))
  have hcos : ContDiff ℝ ∞ (fun ξ : ℝ ↦ Real.cos (θ (ξ / 2 - Real.pi))) :=
    Real.contDiff_cos.comp (hθ_cd.comp ((contDiff_id.div_const 2).sub contDiff_const))
  have hpos : ContDiff ℝ ∞ (fun ξ : ℝ ↦
      Real.sin (θ (ξ - Real.pi)) * Real.cos (θ (ξ / 2 - Real.pi))) := hsin.mul hcos
  exact hpos.add (hpos.comp contDiff_neg)

/-- Compact support of `generalizedMeyerWaveletProfile a θ`. -/
theorem hasCompactSupport_generalizedMeyerWaveletProfile {a : ℝ} {θ : ℝ → ℝ}
    (hθ : MeasureTheory.IsGeneralizedMeyerCutoff a θ) :
    HasCompactSupport (generalizedMeyerWaveletProfile a θ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(2 * (Real.pi + a))) (b := 2 * (Real.pi + a))) fun ξ hξ ↦ ?_
  by_contra hmem
  have hge : 2 * (Real.pi + a) ≤ |ξ| := by
    rcases not_and_or.mp hmem with hlt | hlt
    · exact (by linarith : 2 * (Real.pi + a) ≤ -ξ).trans (neg_le_abs ξ)
    · exact (by linarith : 2 * (Real.pi + a) ≤ ξ).trans (le_abs_self ξ)
  exact hξ (generalizedMeyerWaveletProfile_eq_zero_of_abs_ge hθ hge)

/-- The generalized Meyer wavelet profile belongs to $\mathcal{D}_{(\sigma)}(\mathbb{R})$ whenever
$\theta \in \mathcal{E}_{(\sigma)}(\mathbb{R})$ is a generalized Meyer cutoff ($\sigma > 1$). -/
theorem waveletProfile_mem_compactExtendedGevreyBeurlingInter {σ a : ℝ} (hσ : 1 < σ)
    {θ : ℝ → ℝ} (hθ : MeasureTheory.IsGeneralizedMeyerCutoff a θ)
    (hθ_eg : ExtendedGevreyBeurlingInter σ (fun1D θ)) :
    CompactExtendedGevreyBeurlingInter σ (fun1D (generalizedMeyerWaveletProfile a θ)) := by
  have hshift : ExtendedGevreyBeurlingInter σ (fun1D (fun ξ : ℝ ↦ θ (ξ - Real.pi))) := by
    simpa only [fun1D_def, Pi.sub_apply] using hθ_eg.comp_sub_right (fun _ : Fin 1 ↦ Real.pi)
  have hhalf : ExtendedGevreyBeurlingInter σ (fun1D (fun ξ : ℝ ↦ θ (ξ / 2 - Real.pi))) := by
    have hsm := hshift.comp_smul hσ.le (2⁻¹ : ℝ)
    simpa only [fun1D_def, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using hsm
  have hpos : ExtendedGevreyBeurlingInter σ
      (fun1D (fun ξ : ℝ ↦ Real.sin (θ (ξ - Real.pi)) * Real.cos (θ (ξ / 2 - Real.pi)))) := by
    have hmul := (hshift.sin_comp hσ).mul hσ.le (hhalf.cos_comp hσ)
    rwa [← fun1D_mul] at hmul
  have hneg : ExtendedGevreyBeurlingInter σ
      (fun1D (fun ξ : ℝ ↦ Real.sin (θ (-ξ - Real.pi)) * Real.cos (θ (-ξ / 2 - Real.pi)))) := by
    have hsm := hpos.comp_smul hσ.le (-1 : ℝ)
    simpa only [fun1D_def, Pi.smul_apply, smul_eq_mul, neg_one_mul] using hsm
  have hsum : ExtendedGevreyBeurlingInter σ (fun1D (generalizedMeyerWaveletProfile a θ)) := by
    have hEq : fun1D (generalizedMeyerWaveletProfile a θ) =
        fun1D (fun ξ : ℝ ↦ Real.sin (θ (ξ - Real.pi)) * Real.cos (θ (ξ / 2 - Real.pi))) +
          fun1D (fun ξ : ℝ ↦
            Real.sin (θ (-ξ - Real.pi)) * Real.cos (θ (-ξ / 2 - Real.pi))) := by
      ext x
      exact generalizedMeyerWaveletProfile_eq_add_neg hθ (x 0)
    rw [hEq]
    exact hpos.add hneg
  exact ⟨(hasCompactSupport_fun1D_iff _).mpr (hasCompactSupport_generalizedMeyerWaveletProfile hθ),
    hsum⟩

/-- Roumieu-intersection counterpart of `waveletProfile_mem_compactExtendedGevreyBeurlingInter`. -/
theorem waveletProfile_mem_compactExtendedGevreyRoumieuInter {σ a : ℝ} (hσ : 1 < σ)
    {θ : ℝ → ℝ} (hθ : MeasureTheory.IsGeneralizedMeyerCutoff a θ)
    (hθ_eg : ExtendedGevreyBeurlingInter σ (fun1D θ)) :
    CompactExtendedGevreyRoumieuInter σ (fun1D (generalizedMeyerWaveletProfile a θ)) :=
  (waveletProfile_mem_compactExtendedGevreyBeurlingInter hσ hθ hθ_eg).toRoumieuInter

private lemma freqLinear_mem_extendedGevreyBeurlingInter {σ : ℝ} (hσ : 1 < σ) :
    ExtendedGevreyBeurlingInter σ (fun1D (fun ξ : ℝ ↦ (ξ : ℂ) * Complex.I / 2)) := by
  let u : ℝ → ℂ := fun ξ ↦ (ξ : ℂ) * Complex.I / 2
  have hcd : ContDiff ℝ ∞ u := (Complex.ofRealCLM.contDiff.mul contDiff_const).div_const 2
  have hderiv : deriv u = fun _ : ℝ ↦ Complex.I / 2 := funext fun x ↦ by
    have hd : HasDerivAt u (Complex.I / 2) x := by
      simpa [u] using ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I).div_const 2
    exact hd.deriv
  refine extendedGevreyBeurlingInter_fun1D_iff.mpr ⟨hcd, fun τ hτ K hK h hh ↦ ?_⟩
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let M₀ : ℝ := max M 0
  let C : ℝ := max (M₀ / 2) (max (1 / (2 * h)) 1)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC, fun p x hx ↦ ?_⟩
  have hxM : |x| ≤ M₀ := by
    have hm := Metric.mem_closedBall.mp (hM hx)
    rw [Real.dist_eq, sub_zero] at hm
    exact hm.trans (le_max_left M 0)
  have hM_ge : 1 ≤ extendedGevreyM τ σ p := one_le_extendedGevreyM hτ.le p
  rcases p with _ | _ | k
  · simp only [iteratedDeriv_zero, CharP.cast_eq_zero,
      Real.zero_rpow (zero_lt_one.trans hσ).ne', Real.rpow_zero, mul_one]
    have hnorm : ‖u x‖ = |x| / 2 := by
      simp only [u, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one, Complex.norm_ofNat]
    have hC1 : |x| / 2 ≤ C := (div_le_div_of_nonneg_right hxM zero_le_two).trans
      (le_max_left (M₀ / 2) _)
    exact hnorm.trans_le (hC1.trans (le_mul_of_one_le_right hC.le hM_ge))
  · rw [iteratedDeriv_one, hderiv]
    simp only [Nat.zero_add, Nat.cast_one, Real.one_rpow, Real.rpow_one]
    have hnorm : ‖Complex.I / 2‖ = 1 / 2 := by
      rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
    have hC2 : 1 / 2 ≤ C * h := by
      have hle : 1 / (2 * h) ≤ C := (le_max_left _ 1).trans (le_max_right _ _)
      calc 1 / 2 = (1 / (2 * h)) * h := by field_simp [hh.ne']
        _ ≤ C * h := mul_le_mul_of_nonneg_right hle hh.le
    exact hnorm.trans_le (hC2.trans (le_mul_of_one_le_right (mul_nonneg hC.le hh.le) hM_ge))
  · rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const,
      ite_eq_right_iff.mpr fun hne ↦ absurd hne k.succ_ne_zero, norm_zero]
    exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hh.le _))
      (extendedGevreyM_pos τ σ (k + 2)).le

/-- The modulated frequency profile $\xi \mapsto e^{i\xi/2} b_a(\xi)$ belongs to
$\mathcal{D}_{(\sigma)}(\mathbb{R})$ whenever $\theta \in \mathcal{E}_{(\sigma)}(\mathbb{R})$
is a generalized Meyer cutoff ($\sigma > 1$). -/
theorem freqMotherProfile_mem_compactExtendedGevreyBeurlingInter {σ a : ℝ} (hσ : 1 < σ)
    {θ : ℝ → ℝ} (hθ : MeasureTheory.IsGeneralizedMeyerCutoff a θ)
    (hθ_eg : ExtendedGevreyBeurlingInter σ (fun1D θ)) :
    CompactExtendedGevreyBeurlingInter σ
      (fun1D (fun ξ : ℝ ↦ Complex.exp ((ξ : ℂ) * Complex.I / 2) *
        (generalizedMeyerWaveletProfile a θ ξ : ℂ))) := by
  have hb := waveletProfile_mem_compactExtendedGevreyBeurlingInter hσ hθ hθ_eg
  have hexp : ExtendedGevreyBeurlingInter σ
      (fun1D (fun ξ : ℝ ↦ Complex.exp ((ξ : ℂ) * Complex.I / 2))) :=
    (freqLinear_mem_extendedGevreyBeurlingInter hσ).complex_exp_comp hσ
  have hb_c : ExtendedGevreyBeurlingInter σ
      (fun1D (fun ξ : ℝ ↦ (generalizedMeyerWaveletProfile a θ ξ : ℂ))) :=
    hb.2.comp_continuousLinearMap Complex.ofRealCLM
  have hprod_eg : ExtendedGevreyBeurlingInter σ
      (fun1D (fun ξ : ℝ ↦ Complex.exp ((ξ : ℂ) * Complex.I / 2) *
        (generalizedMeyerWaveletProfile a θ ξ : ℂ))) := by
    have hmul := hexp.mul hσ.le hb_c
    rwa [← fun1D_mul] at hmul
  have hsupp : HasCompactSupport (fun ξ : ℝ ↦ Complex.exp ((ξ : ℂ) * Complex.I / 2) *
      (generalizedMeyerWaveletProfile a θ ξ : ℂ)) :=
    ((hasCompactSupport_generalizedMeyerWaveletProfile hθ).comp_left Complex.ofReal_zero).mul_left
  exact ⟨(hasCompactSupport_fun1D_iff _).mpr hsupp, hprod_eg⟩

/-- Roumieu-intersection counterpart of
`freqMotherProfile_mem_compactExtendedGevreyBeurlingInter`. -/
theorem freqMotherProfile_mem_compactExtendedGevreyRoumieuInter {σ a : ℝ} (hσ : 1 < σ)
    {θ : ℝ → ℝ} (hθ : MeasureTheory.IsGeneralizedMeyerCutoff a θ)
    (hθ_eg : ExtendedGevreyBeurlingInter σ (fun1D θ)) :
    CompactExtendedGevreyRoumieuInter σ
      (fun1D (fun ξ : ℝ ↦ Complex.exp ((ξ : ℂ) * Complex.I / 2) *
        (generalizedMeyerWaveletProfile a θ ξ : ℂ))) :=
  (freqMotherProfile_mem_compactExtendedGevreyBeurlingInter hσ hθ hθ_eg).toRoumieuInter

end SpectralProfiles

/-! ### 3. Smoothness and Integrability of `angularFourierScaled` on $C_c^\infty(\mathbb{R})$ -/

section AngularFourierSmoothIntegrable

/-- Differentiation under the integral sign for `angularFourierScaled h` when $h \in
C_c^\infty(\mathbb{R}, \mathbb{C})$. -/
theorem hasDerivAt_angularFourierScaled {h : ℝ → ℂ} (hcs : HasCompactSupport h)
    (hcd : ContDiff ℝ ∞ h) (x : ℝ) :
    HasDerivAt (angularFourierScaled h)
      (angularFourierScaled (fun ξ : ℝ ↦ (-Complex.I * (ξ : ℂ)) * h ξ) x) x := by
  let F : ℝ → ℝ → ℂ := fun y ξ ↦ h ξ * Complex.exp (-Complex.I * (y : ℂ) * (ξ : ℂ))
  let F' : ℝ → ℝ → ℂ :=
    fun y ξ ↦ ((-Complex.I * (ξ : ℂ)) * h ξ) * Complex.exp (-Complex.I * (y : ℂ) * (ξ : ℂ))
  have hnorm_exp : ∀ y ξ : ℝ, ‖Complex.exp (-Complex.I * (y : ℂ) * (ξ : ℂ))‖ = 1 := fun y ξ ↦ by
    rw [show -Complex.I * (y : ℂ) * (ξ : ℂ) = ((-(y * ξ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) volume :=
    Eventually.of_forall fun y ↦
      (hcd.continuous.mul (by fun_prop : Continuous _)).aestronglyMeasurable
  have hF_int : Integrable (F x) volume := by
    refine (hcd.continuous.integrable_of_hasCompactSupport hcs).norm.mono'
      (hcd.continuous.mul (by fun_prop : Continuous _)).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, hnorm_exp, mul_one]
  have hF'_cont : Continuous (F' x) :=
    ((continuous_const.mul Complex.continuous_ofReal).mul hcd.continuous).mul
      (Complex.continuous_exp.comp (by fun_prop))
  have hbound_int : Integrable (fun ξ : ℝ ↦ |ξ| * ‖h ξ‖) volume :=
    (continuous_abs.mul hcd.continuous.norm).integrable_of_hasCompactSupport hcs.norm.mul_left
  have h_bound : ∀ᵐ ξ ∂volume, ∀ y ∈ Set.univ, ‖F' y ξ‖ ≤ |ξ| * ‖h ξ‖ :=
    Eventually.of_forall fun ξ y _ ↦ by
      dsimp only [F']
      simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, hnorm_exp, mul_one, le_refl]
  have h_diff : ∀ᵐ ξ ∂volume, ∀ y ∈ Set.univ, HasDerivAt (F · ξ) (F' y ξ) y :=
    Eventually.of_forall fun ξ y _ ↦ by
      have hlin : HasDerivAt (fun z : ℝ ↦ -Complex.I * (z : ℂ) * (ξ : ℂ))
          (-Complex.I * (ξ : ℂ)) y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (-Complex.I)).mul_const
          (ξ : ℂ)
      have hmul := (hlin.cexp.const_mul (h ξ)).congr_deriv (show
          h ξ * (Complex.exp (-Complex.I * (y : ℂ) * (ξ : ℂ)) * (-Complex.I * (ξ : ℂ))) =
            F' y ξ by
        dsimp only [F']; ring)
      simpa only [F, mul_comm (h ξ) _] using hmul
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem hF_meas hF_int
    hF'_cont.aestronglyMeasurable h_bound hbound_int h_diff).2
  rw [show angularFourierScaled h = fun y ↦ (2 * (Real.pi : ℂ))⁻¹ * ∫ ξ : ℝ, F y ξ from
    funext fun y ↦ angularFourierScaled_apply h y]
  rw [show angularFourierScaled (fun ξ : ℝ ↦ (-Complex.I * (ξ : ℂ)) * h ξ) x =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ ξ : ℝ, F' x ξ from
    angularFourierScaled_apply _ x]
  exact hderiv.const_mul (2 * (Real.pi : ℂ))⁻¹

/-- Derivative identity for `angularFourierScaled h` when
$h \in C_c^\infty(\mathbb{R}, \mathbb{C})$. -/
theorem deriv_angularFourierScaled {h : ℝ → ℂ} (hcs : HasCompactSupport h)
    (hcd : ContDiff ℝ ∞ h) :
    deriv (angularFourierScaled h) =
      angularFourierScaled (fun ξ : ℝ ↦ (-Complex.I * (ξ : ℂ)) * h ξ) :=
  funext fun x ↦ (hasDerivAt_angularFourierScaled hcs hcd x).deriv

/-- Iterated derivative identity
`iteratedDeriv n (angularFourierScaled h) x = angularFourierScaled (ξ ↦ (-I * ξ)^n * h ξ) x`
for $h \in C_c^\infty(\mathbb{R}, \mathbb{C})$. -/
theorem iteratedDeriv_angularFourierScaled {h : ℝ → ℂ} (hcs : HasCompactSupport h)
    (hcd : ContDiff ℝ ∞ h) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (angularFourierScaled h) x =
      angularFourierScaled (fun ξ : ℝ ↦ (-Complex.I * (ξ : ℂ)) ^ n * h ξ) x := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', deriv_angularFourierScaled hcs hcd]
    have hcs' : HasCompactSupport (fun ξ : ℝ ↦ (-Complex.I * (ξ : ℂ)) * h ξ) := hcs.mul_left
    have hcd' : ContDiff ℝ ∞ (fun ξ : ℝ ↦ (-Complex.I * (ξ : ℂ)) * h ξ) :=
      (contDiff_const.mul Complex.ofRealCLM.contDiff).mul hcd
    rw [ih hcs' hcd']
    congr 1
    ext ξ
    ring

/-- Smoothness $C^\infty(\mathbb{R})$ of `angularFourierScaled h` for any
$h \in C_c^\infty(\mathbb{R}, \mathbb{C})$. -/
theorem angularFourierScaled_contDiff {h : ℝ → ℂ} (hcs : HasCompactSupport h)
    (hcd : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (angularFourierScaled h) := by
  refine contDiff_of_differentiable_iteratedDeriv fun m _ ↦ ?_
  have h_eq : iteratedDeriv m (angularFourierScaled h) =
      angularFourierScaled (fun ξ : ℝ ↦ (-Complex.I * (ξ : ℂ)) ^ m * h ξ) :=
    funext (iteratedDeriv_angularFourierScaled hcs hcd m)
  rw [h_eq]
  have hcs' : HasCompactSupport (fun ξ : ℝ ↦ (-Complex.I * (ξ : ℂ)) ^ m * h ξ) := hcs.mul_left
  have hcd' : ContDiff ℝ ∞ (fun ξ : ℝ ↦ (-Complex.I * (ξ : ℂ)) ^ m * h ξ) :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).pow m).mul hcd
  exact fun x ↦ (hasDerivAt_angularFourierScaled hcs' hcd' x).differentiableAt

private lemma ibp_fourier_step {g : ℝ → ℂ} (hg : Differentiable ℝ g)
    (hg' : Continuous (deriv g)) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ ξ : ℝ, R < |ξ| → g ξ = 0) {x : ℝ} (hx : x ≠ 0) :
    (∫ ξ : ℝ, g ξ * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) =
      (Complex.I * (x : ℂ))⁻¹ *
        ∫ ξ : ℝ, deriv g ξ * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) := by
  have hderiv_supp : ∀ ξ : ℝ, R < |ξ| → deriv g ξ = 0 := fun ξ hξ ↦ by
    have hev : g =ᶠ[𝓝 ξ] 0 := Filter.eventually_of_mem
      ((isOpen_lt continuous_const continuous_abs).mem_nhds hξ) fun y hy ↦ hsupp y hy
    simpa only [Pi.zero_def, deriv_const'] using hev.deriv_eq
  have hcompl_g : ∀ ξ : ℝ, ξ ∉ Set.Ioc (-(R + 1)) (R + 1) →
      g ξ * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) = 0 := fun ξ hξ ↦ by
    have hlt : R < |ξ| := by
      rcases not_and_or.mp hξ with hlo | hhi
      · exact (by linarith : R < -ξ).trans_le (neg_le_abs ξ)
      · exact (by linarith : R < ξ).trans_le (le_abs_self ξ)
    rw [hsupp ξ hlt, zero_mul]
  have hcompl_dg : ∀ ξ : ℝ, ξ ∉ Set.Ioc (-(R + 1)) (R + 1) →
      deriv g ξ * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) = 0 := fun ξ hξ ↦ by
    have hlt : R < |ξ| := by
      rcases not_and_or.mp hξ with hlo | hhi
      · exact (by linarith : R < -ξ).trans_le (neg_le_abs ξ)
      · exact (by linarith : R < ξ).trans_le (le_abs_self ξ)
    rw [hderiv_supp ξ hlt, zero_mul]
  have hle : -(R + 1) ≤ R + 1 := by linarith
  have hInt_g : (∫ ξ : ℝ, g ξ * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) =
      ∫ ξ in (-(R + 1))..(R + 1), g ξ * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) := by
    rw [intervalIntegral.integral_of_le hle,
      setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_g]
  have hInt_dg : (∫ ξ : ℝ, deriv g ξ * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))) =
      ∫ ξ in (-(R + 1))..(R + 1), deriv g ξ * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) := by
    rw [intervalIntegral.integral_of_le hle,
      setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_dg]
  have hix : -Complex.I * (x : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hx)
  let c : ℂ := (-Complex.I * (x : ℂ))⁻¹
  let v : ℝ → ℂ := fun ξ ↦ c * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))
  let v' : ℝ → ℂ := fun ξ ↦ Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))
  have hv : ∀ ξ ∈ Set.uIcc (-(R + 1)) (R + 1), HasDerivAt v (v' ξ) ξ := fun ξ _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -Complex.I * (x : ℂ) * (t : ℂ))
        (-Complex.I * (x : ℂ)) ξ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul (-Complex.I * (x : ℂ))
    exact (hlin.cexp.const_mul c).congr_deriv (show _ = v' ξ by
      dsimp only [c, v']
      rw [mul_left_comm, inv_mul_cancel₀ hix, mul_one])
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun ξ _ ↦ (hg ξ).hasDerivAt) hv (hg'.intervalIntegrable _ _)
    ((by fun_prop : Continuous v').intervalIntegrable _ _)
  have hgR : g (R + 1) = 0 := hsupp (R + 1) (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hgL : g (-(R + 1)) = 0 := hsupp (-(R + 1)) (by
    rw [abs_neg, abs_of_nonneg (by linarith)]; linarith)
  rw [hInt_g, hInt_dg]
  change (∫ ξ in (-(R + 1))..(R + 1), g ξ * v' ξ) = _
  rw [hibp, hgR, hgL, zero_mul, zero_mul, sub_zero, zero_sub]
  have hpull : (∫ ξ in (-(R + 1))..(R + 1), deriv g ξ * v ξ) =
      c * ∫ ξ in (-(R + 1))..(R + 1), deriv g ξ * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) := by
    simp_rw [v, mul_left_comm (deriv g _) c, intervalIntegral.integral_const_mul]
  rw [hpull, ← neg_mul]
  congr 1
  simp only [c, neg_mul, inv_neg, neg_neg]

/-- Lebesgue integrability $L^1(\mathbb{R})$ of `angularFourierScaled h` for any
$h \in C_c^\infty(\mathbb{R}, \mathbb{C})$, via two integrations by parts and domination by
$(1 + x^2)^{-1}$. -/
theorem angularFourierScaled_integrable {h : ℝ → ℂ} (hcs : HasCompactSupport h)
    (hcd : ContDiff ℝ ∞ h) : Integrable (angularFourierScaled h) volume := by
  obtain ⟨R₀, hR₀⟩ := hcs.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right R₀ 0
  have hsupp_h : ∀ ξ : ℝ, R < |ξ| → h ξ = 0 := fun ξ hξ ↦ by_contra fun hne ↦ by
    have hm := Metric.mem_closedBall.mp (hR₀ (subset_tsupport h hne))
    rw [Real.dist_eq, sub_zero] at hm
    exact absurd (hm.trans (le_max_left R₀ 0)) (not_le_of_gt hξ)
  have hsupp_dh : ∀ ξ : ℝ, R < |ξ| → deriv h ξ = 0 := fun ξ hξ ↦ by
    have hev : h =ᶠ[𝓝 ξ] 0 := Filter.eventually_of_mem
      ((isOpen_lt continuous_const continuous_abs).mem_nhds hξ) fun y hy ↦ hsupp_h y hy
    simpa only [Pi.zero_def, deriv_const'] using hev.deriv_eq
  have hsupp_ddh : ∀ ξ : ℝ, R < |ξ| → deriv (deriv h) ξ = 0 := fun ξ hξ ↦ by
    have hev : deriv h =ᶠ[𝓝 ξ] 0 := Filter.eventually_of_mem
      ((isOpen_lt continuous_const continuous_abs).mem_nhds hξ) fun y hy ↦ hsupp_dh y hy
    simpa only [Pi.zero_def, deriv_const'] using hev.deriv_eq
  have hdh_cs : HasCompactSupport (deriv h) := hcs.deriv
  have hddh_cs : HasCompactSupport (deriv (deriv h)) := hdh_cs.deriv
  have hdh_cd : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.mp hcd).2
  have hddh_cd : ContDiff ℝ ∞ (deriv (deriv h)) := (contDiff_infty_iff_deriv.mp hdh_cd).2
  let C₀ : ℝ := (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, ‖h ξ‖
  let C₂ : ℝ := (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, ‖deriv (deriv h) ξ‖
  have hC₀ : 0 ≤ C₀ := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hC₂ : 0 ≤ C₂ := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hnorm_exp : ∀ x ξ : ℝ, ‖Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))‖ = 1 := fun x ξ ↦ by
    rw [show -Complex.I * (x : ℂ) * (ξ : ℂ) = ((-(x * ξ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hbd₀ : ∀ x : ℝ, ‖angularFourierScaled h x‖ ≤ C₀ := fun x ↦ by
    rw [angularFourierScaled_apply, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        (hcd.continuous.integrable_of_hasCompactSupport hcs).norm (.of_forall fun ξ ↦ ?_)))
      (by positivity)
    dsimp only
    rw [norm_mul, hnorm_exp, mul_one]
  have hbd₂ : ∀ x : ℝ, x ^ 2 * ‖angularFourierScaled h x‖ ≤ C₂ := fun x ↦ by
    by_cases hx : x = 0
    · simpa [hx] using hC₂
    · have hibp1 := ibp_fourier_step (hcd.differentiable (by simp)) hdh_cd.continuous hR hsupp_h hx
      have hibp2 := ibp_fourier_step (hdh_cd.differentiable (by simp)) hddh_cd.continuous
        hR hsupp_dh hx
      have hInt_bd : ‖∫ ξ : ℝ, deriv (deriv h) ξ *
          Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))‖ ≤ ∫ ξ : ℝ, ‖deriv (deriv h) ξ‖ :=
        (norm_integral_le_integral_norm _).trans
          (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            (hddh_cd.continuous.integrable_of_hasCompactSupport hddh_cs).norm
            (.of_forall fun ξ ↦ by dsimp only; rw [norm_mul, hnorm_exp, mul_one]))
      have hix_norm : ‖(Complex.I * (x : ℂ))⁻¹‖ = |x|⁻¹ := by
        rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hscaled : ‖angularFourierScaled h x‖ ≤ (x ^ 2)⁻¹ * C₂ := by
        rw [angularFourierScaled_apply, hibp1, hibp2, norm_mul, norm_inv, Complex.norm_mul,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          norm_mul, norm_mul, hix_norm]
        have hstep : |x|⁻¹ * (|x|⁻¹ * ‖∫ ξ : ℝ, deriv (deriv h) ξ *
            Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))‖) ≤
            (x ^ 2)⁻¹ * ∫ ξ : ℝ, ‖deriv (deriv h) ξ‖ := by
          rw [← mul_assoc, ← mul_inv, ← sq, sq_abs]
          exact mul_le_mul_of_nonneg_left hInt_bd (by positivity)
        calc (2 * Real.pi)⁻¹ * (|x|⁻¹ * (|x|⁻¹ * ‖∫ ξ : ℝ, deriv (deriv h) ξ *
              Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))‖))
            ≤ (2 * Real.pi)⁻¹ * ((x ^ 2)⁻¹ * ∫ ξ : ℝ, ‖deriv (deriv h) ξ‖) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (x ^ 2)⁻¹ * C₂ := by dsimp only [C₂]; ring
      have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      calc x ^ 2 * ‖angularFourierScaled h x‖
          ≤ x ^ 2 * ((x ^ 2)⁻¹ * C₂) := mul_le_mul_of_nonneg_left hscaled hx2.le
        _ = C₂ := by rw [← mul_assoc, mul_inv_cancel₀ hx2.ne', one_mul]
  refine (integrable_inv_one_add_sq.const_mul (C₀ + C₂)).mono'
    (angularFourierScaled_contDiff hcs hcd).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [← mul_le_mul_iff_right₀ hpos, mul_left_comm, mul_inv_cancel₀ hpos.ne', mul_one]
  linarith [hbd₀ x, hbd₂ x]

end AngularFourierSmoothIntegrable

/-! ### 4. Extended-Gevrey Mother Wavelet and Main Theorem -/

section ExtendedGevreyWavelet

/-- Smoothness $C^\infty(\mathbb{R})$ of `generalizedMeyerMotherFun a θ` for any smooth
generalized Meyer cutoff $\theta \in C^\infty(\mathbb{R})$. -/
theorem contDiff_generalizedMeyerMotherFun {a : ℝ} {θ : ℝ → ℝ}
    (hθ : MeasureTheory.IsGeneralizedMeyerCutoff a θ) (hθ_cd : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (generalizedMeyerMotherFun a θ) := by
  have hEq : generalizedMeyerMotherFun a θ = angularFourierScaled (fun ξ : ℝ ↦
      Complex.exp ((ξ : ℂ) * Complex.I / 2) * (generalizedMeyerWaveletProfile a θ ξ : ℂ)) :=
    funext (generalizedMeyerMotherFun_eq_angularFourierScaled a θ)
  rw [hEq]
  have hcs : HasCompactSupport (fun ξ : ℝ ↦ Complex.exp ((ξ : ℂ) * Complex.I / 2) *
      (generalizedMeyerWaveletProfile a θ ξ : ℂ)) :=
    ((hasCompactSupport_generalizedMeyerWaveletProfile hθ).comp_left Complex.ofReal_zero).mul_left
  have hcd : ContDiff ℝ ∞ (fun ξ : ℝ ↦ Complex.exp ((ξ : ℂ) * Complex.I / 2) *
      (generalizedMeyerWaveletProfile a θ ξ : ℂ)) :=
    ((Complex.ofRealCLM.contDiff.mul contDiff_const).div_const 2).cexp.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_generalizedMeyerWaveletProfile hθ hθ_cd))
  exact angularFourierScaled_contDiff hcs hcd

/-- Lebesgue integrability $L^1(\mathbb{R})$ of `generalizedMeyerMotherFun a θ` for any smooth
generalized Meyer cutoff $\theta \in C^\infty(\mathbb{R})$. -/
theorem integrable_generalizedMeyerMotherFun {a : ℝ} {θ : ℝ → ℝ}
    (hθ : MeasureTheory.IsGeneralizedMeyerCutoff a θ) (hθ_cd : ContDiff ℝ ∞ θ) :
    Integrable (generalizedMeyerMotherFun a θ) volume := by
  have hEq : generalizedMeyerMotherFun a θ = angularFourierScaled (fun ξ : ℝ ↦
      Complex.exp ((ξ : ℂ) * Complex.I / 2) * (generalizedMeyerWaveletProfile a θ ξ : ℂ)) :=
    funext (generalizedMeyerMotherFun_eq_angularFourierScaled a θ)
  rw [hEq]
  have hcs : HasCompactSupport (fun ξ : ℝ ↦ Complex.exp ((ξ : ℂ) * Complex.I / 2) *
      (generalizedMeyerWaveletProfile a θ ξ : ℂ)) :=
    ((hasCompactSupport_generalizedMeyerWaveletProfile hθ).comp_left Complex.ofReal_zero).mul_left
  have hcd : ContDiff ℝ ∞ (fun ξ : ℝ ↦ Complex.exp ((ξ : ℂ) * Complex.I / 2) *
      (generalizedMeyerWaveletProfile a θ ξ : ℂ)) :=
    ((Complex.ofRealCLM.contDiff.mul contDiff_const).div_const 2).cexp.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_generalizedMeyerWaveletProfile hθ hθ_cd))
  exact angularFourierScaled_integrable hcs hcd

/-- Bundled data for an extended-Gevrey generalized Meyer orthonormal mother wavelet of
regularity order $\sigma$. -/
structure ExtendedGevreyMeyerWaveletData (σ : ℝ) where
  /-- Bandwidth overlap parameter $a \in (0, \pi / 3)$. -/
  a : ℝ
  /-- Strict positivity of `a`. -/
  ha0 : 0 < a
  /-- Strict upper bound `a < π / 3`. -/
  ha1 : a < Real.pi / 3
  /-- Generalized Meyer cutoff function $\theta_a : \mathbb{R} \to \mathbb{R}$. -/
  theta : ℝ → ℝ
  /-- Cutoff axioms `MeasureTheory.IsGeneralizedMeyerCutoff a theta`. -/
  isCutoff : MeasureTheory.IsGeneralizedMeyerCutoff a theta
  /-- Extended-Gevrey regularity $\theta_a \in \mathcal{E}_{(\sigma)}(\mathbb{R})$. -/
  theta_eg : ExtendedGevreyBeurlingInter σ (fun1D theta)
  /-- Real-valued orthonormal mother wavelet $\psi : \mathbb{R} \to \mathbb{R}$. -/
  psi : ℝ → ℝ
  /-- Smoothness $\psi \in C^\infty(\mathbb{R})$. -/
  psi_contDiff : ContDiff ℝ ∞ psi
  /-- Integrability $\psi \in L^1(\mathbb{R})$. -/
  psi_integrable : Integrable psi volume
  /-- Complex coercion equals `generalizedMeyerMotherFun a theta` everywhere on $\mathbb{R}$. -/
  psi_coe_eq : ∀ x : ℝ, (psi x : ℂ) = generalizedMeyerMotherFun a theta x
  /-- Bell window regularity $b_a \in \mathcal{D}_{(\sigma)}(\mathbb{R})$. -/
  profile_mem_beurling :
    CompactExtendedGevreyBeurlingInter σ (fun1D (generalizedMeyerWaveletProfile a theta))
  /-- Pointwise Fourier transform identity $\widehat{\psi}(\xi) = e^{i\xi/2} b_a(\xi)$. -/
  angularInvFourier_psi : ∀ ξ : ℝ,
    angularInvFourier (fun x : ℝ ↦ (psi x : ℂ)) (ξ : ℂ) =
      Complex.exp ((ξ : ℂ) * Complex.I / 2) *
        (generalizedMeyerWaveletProfile a theta ξ : ℂ)
  /-- Frequency regularity $\widehat{\psi} \in \mathcal{D}_{(\sigma)}(\mathbb{R})$. -/
  fourier_mem_beurling :
    CompactExtendedGevreyBeurlingInter σ
      (fun1D (fun ξ : ℝ ↦ angularInvFourier (fun x : ℝ ↦ (psi x : ℂ)) (ξ : ℂ)))

namespace ExtendedGevreyMeyerWaveletData

variable {σ : ℝ}

/-- Roumieu-intersection regularity $\theta_a \in \mathcal{E}_{\{\sigma\}}(\mathbb{R})$. -/
theorem theta_eg_roumieu (d : ExtendedGevreyMeyerWaveletData σ) :
    ExtendedGevreyRoumieuInter σ (fun1D d.theta) :=
  d.theta_eg.toRoumieuInter

/-- Complexified mother wavelet integrability $\psi \in L^1(\mathbb{R}, \mathbb{C})$. -/
theorem psi_coe_integrable (d : ExtendedGevreyMeyerWaveletData σ) :
    Integrable (fun x : ℝ ↦ (d.psi x : ℂ)) volume :=
  d.psi_integrable.ofReal

/-- Square-integrability $\psi \in L^2(\mathbb{R}, \mathbb{C})$. -/
theorem psi_coe_memLp_two (d : ExtendedGevreyMeyerWaveletData σ) :
    MemLp (fun x : ℝ ↦ (d.psi x : ℂ)) 2 volume := by
  have hfun : (fun x : ℝ ↦ (d.psi x : ℂ)) = generalizedMeyerMotherFun d.a d.theta :=
    funext d.psi_coe_eq
  rw [hfun]
  exact memLp_two_generalizedMeyerMotherFun d.isCutoff

/-- Almost-everywhere identification of the $L^2$ mother wavelet `generalizedMeyerMotherWavelet`
with `fun x ↦ (d.psi x : ℂ)`. -/
theorem coeFn_motherWavelet (d : ExtendedGevreyMeyerWaveletData σ) :
    (generalizedMeyerMotherWavelet d.isCutoff : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ (d.psi x : ℂ) := by
  filter_upwards [coeFn_generalizedMeyerMotherWavelet d.isCutoff] with x hx
  exact hx.trans (d.psi_coe_eq x).symm

/-- Orthonormality of the dyadic wavelet system $\{\psi_{k, n}\}_{(k, n) \in \mathbb{Z}^2}$ in
$L^2(\mathbb{R}, \mathbb{C})$. -/
theorem orthonormal_dyadicAtomLp (d : ExtendedGevreyMeyerWaveletData σ) :
    Orthonormal ℂ (fun kn : ℤ × ℤ ↦
      dyadicAtomLp (generalizedMeyerMotherWavelet d.isCutoff) kn.1 kn.2) :=
  orthonormal_dyadicAtomLp_generalizedMeyerMotherWavelet d.isCutoff

/-- Completeness of the dyadic wavelet system in $L^2(\mathbb{R}, \mathbb{C})$. -/
theorem hasSum_hilbertBasis (d : ExtendedGevreyMeyerWaveletData σ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun kn : ℤ × ℤ ↦
      ⟪dyadicAtomLp (generalizedMeyerMotherWavelet d.isCutoff) kn.1 kn.2, f⟫_ℂ •
        dyadicAtomLp (generalizedMeyerMotherWavelet d.isCutoff) kn.1 kn.2) f :=
  hasSum_generalizedMeyerWaveletHilbertBasis d.isCutoff f

/-- Roumieu-intersection regularity $b_a \in \mathcal{D}_{\{\sigma\}}(\mathbb{R})$. -/
theorem profile_mem_roumieu (d : ExtendedGevreyMeyerWaveletData σ) :
    CompactExtendedGevreyRoumieuInter σ (fun1D (generalizedMeyerWaveletProfile d.a d.theta)) :=
  d.profile_mem_beurling.toRoumieuInter

/-- Roumieu-intersection regularity $\widehat{\psi} \in \mathcal{D}_{\{\sigma\}}(\mathbb{R})$. -/
theorem fourier_mem_roumieu (d : ExtendedGevreyMeyerWaveletData σ) :
    CompactExtendedGevreyRoumieuInter σ
      (fun1D (fun ξ : ℝ ↦ angularInvFourier (fun x : ℝ ↦ (d.psi x : ℂ)) (ξ : ℂ))) :=
  d.fourier_mem_beurling.toRoumieuInter

end ExtendedGevreyMeyerWaveletData

/-- Constructor building an `ExtendedGevreyMeyerWaveletData σ` from any $\sigma > 1$ and
bandwidth overlap parameter $a \in (0, \pi / 3)$. -/
def extendedGevreyMeyerWaveletData {σ a : ℝ} (hσ : 1 < σ) (ha0 : 0 < a) (ha1 : a < Real.pi / 3) :
    ExtendedGevreyMeyerWaveletData σ :=
  let θ := thetaCutoff hσ ha0
  let hθ : MeasureTheory.IsGeneralizedMeyerCutoff a θ :=
    isGeneralizedMeyerCutoff_thetaCutoff hσ ha0 ha1
  let hθ_eg : ExtendedGevreyBeurlingInter σ (fun1D θ) := thetaCutoff_extendedGevrey hσ ha0
  let hθ_cd : ContDiff ℝ ∞ θ := (contDiff_fun1D_iff θ).mp hθ_eg.contDiff
  let ψ : ℝ → ℝ := fun x ↦ (generalizedMeyerMotherFun a θ x).re
  have hψ_coe : ∀ x : ℝ, (ψ x : ℂ) = generalizedMeyerMotherFun a θ x := fun x ↦
    Complex.ext rfl (generalizedMeyerMotherFun_im_eq_zero a θ x).symm
  have hψ_c_cd : ContDiff ℝ ∞ (generalizedMeyerMotherFun a θ) :=
    contDiff_generalizedMeyerMotherFun hθ hθ_cd
  have hψ_c_int : Integrable (generalizedMeyerMotherFun a θ) volume :=
    integrable_generalizedMeyerMotherFun hθ hθ_cd
  have hψ_cd : ContDiff ℝ ∞ ψ := Complex.reCLM.contDiff.comp hψ_c_cd
  have hψ_int : Integrable ψ volume := hψ_c_int.re
  have hb_eg := waveletProfile_mem_compactExtendedGevreyBeurlingInter hσ hθ hθ_eg
  have hg_eg := freqMotherProfile_mem_compactExtendedGevreyBeurlingInter hσ hθ hθ_eg
  have hF_eq : ∀ ξ : ℝ, angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ) =
      Complex.exp ((ξ : ℂ) * Complex.I / 2) * (generalizedMeyerWaveletProfile a θ ξ : ℂ) :=
    fun ξ ↦ by
      rw [show (fun x : ℝ ↦ (ψ x : ℂ)) = generalizedMeyerMotherFun a θ from funext hψ_coe]
      exact angularInvFourier_generalizedMeyerMotherFun hθ hψ_c_int ξ
  have hF_eg : CompactExtendedGevreyBeurlingInter σ
      (fun1D (fun ξ : ℝ ↦ angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ))) := by
    rwa [show (fun ξ : ℝ ↦ angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ)) =
        fun ξ : ℝ ↦ Complex.exp ((ξ : ℂ) * Complex.I / 2) *
          (generalizedMeyerWaveletProfile a θ ξ : ℂ) from funext hF_eq]
  { a := a
    ha0 := ha0
    ha1 := ha1
    theta := θ
    isCutoff := hθ
    theta_eg := hθ_eg
    psi := ψ
    psi_contDiff := hψ_cd
    psi_integrable := hψ_int
    psi_coe_eq := hψ_coe
    profile_mem_beurling := hb_eg
    angularInvFourier_psi := hF_eq
    fourier_mem_beurling := hF_eg }

/-- Parametric existence of an extended-Gevrey orthonormal mother wavelet for any $\sigma > 1$
and bandwidth overlap parameter $a \in (0, \pi / 3)$. -/
theorem exists_extendedGevrey_orthonormal_wavelet_of_mem {σ a : ℝ} (hσ : 1 < σ) (ha0 : 0 < a)
    (ha1 : a < Real.pi / 3) :
    ∃ (θ : ℝ → ℝ) (hθ : MeasureTheory.IsGeneralizedMeyerCutoff a θ), ∃ ψ : ℝ → ℝ,
      ContDiff ℝ ∞ ψ ∧ Integrable ψ volume ∧
      (∀ x : ℝ, (ψ x : ℂ) = generalizedMeyerMotherFun a θ x) ∧
      Orthonormal ℂ (fun kn : ℤ × ℤ ↦
        dyadicAtomLp (generalizedMeyerMotherWavelet hθ) kn.1 kn.2) ∧
      (∀ f : Lp ℂ 2 (volume : Measure ℝ), HasSum (fun kn : ℤ × ℤ ↦
        ⟪dyadicAtomLp (generalizedMeyerMotherWavelet hθ) kn.1 kn.2, f⟫_ℂ •
          dyadicAtomLp (generalizedMeyerMotherWavelet hθ) kn.1 kn.2) f) ∧
      CompactExtendedGevreyBeurlingInter σ (fun1D (generalizedMeyerWaveletProfile a θ)) ∧
      CompactExtendedGevreyRoumieuInter σ (fun1D (generalizedMeyerWaveletProfile a θ)) ∧
      (∀ ξ : ℝ, angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ) =
        Complex.exp ((ξ : ℂ) * Complex.I / 2) *
          (generalizedMeyerWaveletProfile a θ ξ : ℂ)) ∧
      CompactExtendedGevreyBeurlingInter σ
        (fun1D (fun ξ : ℝ ↦ angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ))) ∧
      CompactExtendedGevreyRoumieuInter σ
        (fun1D (fun ξ : ℝ ↦ angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ))) :=
  let d := extendedGevreyMeyerWaveletData hσ ha0 ha1
  ⟨d.theta, d.isCutoff, d.psi, d.psi_contDiff, d.psi_integrable, d.psi_coe_eq,
    d.orthonormal_dyadicAtomLp, d.hasSum_hilbertBasis, d.profile_mem_beurling,
    d.profile_mem_roumieu, d.angularInvFourier_psi, d.fourier_mem_beurling, d.fourier_mem_roumieu⟩

/-- Existence of a smooth, integrable orthonormal mother wavelet $\psi \in C^\infty(\mathbb{R})$
whose Fourier transform $\widehat{\psi}$ belongs to both $\mathcal{D}_{(\sigma)}(\mathbb{R})$ and
$\mathcal{D}_{\{\sigma\}}(\mathbb{R})$, for every $\sigma > 1$. -/
theorem exists_extendedGevrey_orthonormal_wavelet {σ : ℝ} (hσ : 1 < σ) :
    ∃ a : ℝ, 0 < a ∧ a < Real.pi / 3 ∧
      ∃ (θ : ℝ → ℝ) (hθ : MeasureTheory.IsGeneralizedMeyerCutoff a θ), ∃ ψ : ℝ → ℝ,
        ContDiff ℝ ∞ ψ ∧ Integrable ψ volume ∧
        (∀ x : ℝ, (ψ x : ℂ) = generalizedMeyerMotherFun a θ x) ∧
        Orthonormal ℂ (fun kn : ℤ × ℤ ↦
          dyadicAtomLp (generalizedMeyerMotherWavelet hθ) kn.1 kn.2) ∧
        (∀ f : Lp ℂ 2 (volume : Measure ℝ), HasSum (fun kn : ℤ × ℤ ↦
          ⟪dyadicAtomLp (generalizedMeyerMotherWavelet hθ) kn.1 kn.2, f⟫_ℂ •
            dyadicAtomLp (generalizedMeyerMotherWavelet hθ) kn.1 kn.2) f) ∧
        CompactExtendedGevreyBeurlingInter σ (fun1D (generalizedMeyerWaveletProfile a θ)) ∧
        CompactExtendedGevreyRoumieuInter σ (fun1D (generalizedMeyerWaveletProfile a θ)) ∧
        (∀ ξ : ℝ, angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ) =
          Complex.exp ((ξ : ℂ) * Complex.I / 2) *
            (generalizedMeyerWaveletProfile a θ ξ : ℂ)) ∧
        CompactExtendedGevreyBeurlingInter σ
          (fun1D (fun ξ : ℝ ↦ angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ))) ∧
        CompactExtendedGevreyRoumieuInter σ
          (fun1D (fun ξ : ℝ ↦ angularInvFourier (fun x : ℝ ↦ (ψ x : ℂ)) (ξ : ℂ))) :=
  ⟨Real.pi / 6, by positivity, by linarith [Real.pi_pos],
    exists_extendedGevrey_orthonormal_wavelet_of_mem hσ (by positivity) (by linarith [Real.pi_pos])⟩

end ExtendedGevreyWavelet

end Papers.arxiv_2402_16426
