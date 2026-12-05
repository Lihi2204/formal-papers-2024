module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Locke, Dmitry E. Pelinovsky, "On
   smooth and peaked traveling waves in a local model for shallow water waves",
   arXiv:2406.06722, https://arxiv.org/abs/2406.06722. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06722.PeriodFunction
public import Papers.arxiv_2406_06722.OrbitQuadrature
public import Papers.arxiv_2406_06722.PhasePortrait

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Critical Peaked Traveling Wave Uniqueness and Derivative Jump (`quadratic`, Remark 3)

Formalizes the one-sided derivative jump $\mp \pi / 4$ at $u = 0$ (Remark 3) and the
uniqueness of the explicit quadratic peaked single-lobe wave `peakedProfile` at $c = c_*$ among all
weak $2\pi$-periodic single-lobe solutions in $C^0_{\mathrm{per}} \cap W^{1,\infty}$
(`quadratic`, `theorem-1`) of Spencer Locke and Dmitry E. Pelinovsky, *On smooth and peaked
traveling waves in a local model for shallow water waves* (`arXiv:2406.06722`).

## Main declarations
- `peakedProfile_deriv_jump`: $\lim_{u \to 0^+} \eta'(u) = -\pi / 4$ and
  $\lim_{u \to 0^-} \eta'(u) = \pi / 4$ (Remark 3).
- `peakedProfile_unique`: uniqueness of `peakedProfile` among all `IsPeakedSingleLobeWave cStar`
  solutions (`quadratic`).

## Source correspondence
- `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`):
  - `theorem-1` (`quadratic`, eq. 286): `peakedProfile_unique`.
  - Remark 3 (lines 316–319): `peakedProfile_deriv_jump`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2406_06722

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

/-! ### Critical peaked wave at $c = c_*$ (`quadratic`, Remark 3) -/

/-- Derivative jump of `peakedProfile` at $u = 0$ (Remark 3):
$\lim_{u \to 0^+} \eta'(u) = -\frac{\pi}{4}$ and $\lim_{u \to 0^-} \eta'(u) = \frac{\pi}{4}$. -/
theorem peakedProfile_deriv_jump :
    Tendsto (deriv peakedProfile) (nhdsWithin 0 (Ioi 0)) (nhds (-Real.pi / 4)) ∧
      Tendsto (deriv peakedProfile) (nhdsWithin 0 (Iio 0)) (nhds (Real.pi / 4)) := by
  have heq_pos : EqOn peakedProfile
      (fun u ↦ Real.pi ^ 2 / 16 + (-Real.pi / 4) * u + (1 / 8 : ℝ) * u ^ 2) (Ioo 0 Real.pi) :=
    fun u hu ↦ by rw [peakedProfile_eq_of_mem_Icc (Ioo_subset_Icc_self hu)]; ring
  have hd_pos : ∀ u ∈ Ioo 0 Real.pi, deriv peakedProfile u = -Real.pi / 4 + u / 4 := fun u hu ↦ by
    rw [heq_pos.deriv isOpen_Ioo hu, (hasDerivAt_quad _ _ _ u).deriv]; ring
  have heven_p := (isSingleLobeProfile_iff.mp
    (isPeakedSingleLobeWave_iff.mp isPeakedSingleLobeWave_peakedProfile).1).2.1
  have heq_neg : EqOn peakedProfile
      (fun u ↦ Real.pi ^ 2 / 16 + (Real.pi / 4) * u + (1 / 8 : ℝ) * u ^ 2) (Ioo (-Real.pi) 0) :=
    fun u hu ↦ by
      rw [← heven_p u, peakedProfile_eq_of_mem_Icc ⟨by linarith [hu.2], by linarith [hu.1]⟩]; ring
  have hd_neg : ∀ u ∈ Ioo (-Real.pi) 0, deriv peakedProfile u = Real.pi / 4 + u / 4 := fun u hu ↦ by
    rw [heq_neg.deriv isOpen_Ioo hu, (hasDerivAt_quad _ _ _ u).deriv]; ring
  refine ⟨?_, ?_⟩
  · have hlim1 : Tendsto (fun u : ℝ ↦ -Real.pi / 4 + u / 4) (nhdsWithin 0 (Ioi 0))
        (nhds (-Real.pi / 4)) := by
      simpa using ((by fun_prop : Continuous fun u : ℝ ↦ -Real.pi / 4 + u / 4).tendsto 0
        |>.mono_left nhdsWithin_le_nhds)
    exact hlim1.congr'
      (by filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with u hu; exact (hd_pos u hu).symm)
  · have hlim2 : Tendsto (fun u : ℝ ↦ Real.pi / 4 + u / 4) (nhdsWithin 0 (Iio 0))
        (nhds (Real.pi / 4)) := by
      simpa using ((by fun_prop : Continuous fun u : ℝ ↦ Real.pi / 4 + u / 4).tendsto 0
        |>.mono_left nhdsWithin_le_nhds)
    exact hlim2.congr'
      (by filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr Real.pi_pos)] with u hu
          exact (hd_neg u hu).symm)

/-- Uniqueness of `peakedProfile` among all peaked $2\pi$-periodic single-lobe waves in
$C^0_{\rm per} \cap W^{1,\infty}$ at $c = c_*$ (`quadratic`). -/
theorem peakedProfile_unique {η : ℝ → ℝ} (hwave : IsPeakedSingleLobeWave cStar η) :
    η = peakedProfile := by
  obtain ⟨hprof, _, hode, ⟨K, hlip⟩, hweak⟩ := isPeakedSingleLobeWave_iff.mp hwave
  obtain ⟨hper, heven, hcont, hanti⟩ := isSingleLobeProfile_iff.mp hprof
  obtain ⟨hode_c2, _⟩ := isTravelingWaveODEOn_iff.mp hode
  have hdiff : DifferentiableOn ℝ η (Ioo 0 Real.pi) := hode_c2.differentiableOn (by decide)
  have hd1_on : ContDiffOn ℝ 1 (deriv η) (Ioo 0 Real.pi) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hode_c2).2.2
  have hd_lip : ∀ u ∈ Ioo 0 Real.pi, |deriv η u| ≤ (K : ℝ) := fun u hu ↦ by
    have hnorm := (hasDerivAt_iff_tendsto_slope.mp
      ((hdiff.differentiableAt (isOpen_Ioo.mem_nhds hu)).hasDerivAt)).norm
    refine le_of_tendsto hnorm (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
    rw [Real.norm_eq_abs, slope_def_field, abs_div]
    have hdist := hlip.dist_le_mul y u; rw [Real.dist_eq, Real.dist_eq] at hdist
    exact (div_le_div_of_nonneg_right hdist (abs_nonneg _)).trans_eq
      (mul_div_cancel_right₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hy)))
  have hconst_en := lemma_1_first_integral_const Real.pi_pos hode
  set ℰ := firstIntegral cStar (η (Real.pi / 2)) (deriv η (Real.pi / 2))
  have hen_ioo : ∀ u ∈ Ioo 0 Real.pi, firstIntegral cStar (η u) (deriv η u) = ℰ := fun u hu ↦
    hconst_en u hu (Real.pi / 2) ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have hη0 : η 0 = cStar ^ 2 / 2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hfn_even : η ∘ Neg.neg = η := funext heven
    have heven_d : ∀ u ∈ Ioo (-Real.pi) 0, deriv η u = -deriv η (-u) := fun u hu ↦ by
      have hu' : -u ∈ Ioo 0 Real.pi := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hd := (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hu')).hasDerivAt.comp u
        (hasDerivAt_neg u)
      rw [hfn_even] at hd
      simpa [mul_neg_one] using hd.deriv
    have heven_test : ∀ (φ : ℝ → ℝ), Function.Periodic φ (2 * Real.pi) → ContDiff ℝ 1 φ →
        (∀ u, φ (-u) = φ u) →
        ∃ C_F : ℝ, 0 ≤ C_F ∧
          (∀ u ∈ Ioo 0 Real.pi,
            |-(cStar ^ 2 - 2 * η u) * deriv η u * deriv φ u +
              ((deriv η u) ^ 2 + η u) * φ u| ≤ C_F) ∧
          IntervalIntegrable (fun u ↦ -(cStar ^ 2 - 2 * η u) * deriv η u * deriv φ u +
            ((deriv η u) ^ 2 + η u) * φ u) volume 0 Real.pi ∧
          ∫ u in (0 : ℝ)..Real.pi, (-(cStar ^ 2 - 2 * η u) * deriv η u * deriv φ u +
            ((deriv η u) ^ 2 + η u) * φ u) = 0 := fun φ hφ_per hφ_c1 hφ_even ↦ by
      let F : ℝ → ℝ := fun u ↦
        -(cStar ^ 2 - 2 * η u) * deriv η u * deriv φ u + ((deriv η u) ^ 2 + η u) * φ u
      have hφ_diff : Differentiable ℝ φ := hφ_c1.differentiable (by decide)
      have hφ'_cont : Continuous (deriv φ) :=
        ((contDiff_succ_iff_deriv (n := 0)).mp hφ_c1).2.2.continuous
      obtain ⟨uη, _, huη⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hpi.le)
        (continuous_abs.comp hcont).continuousOn
      obtain ⟨uφ, _, huφ⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hpi.le)
        (continuous_abs.comp hφ_c1.continuous).continuousOn
      obtain ⟨uφ', _, huφ'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hpi.le)
        (continuous_abs.comp hφ'_cont).continuousOn
      set Mη := |η uη|; set Mφ := |φ uφ|; set Mφ' := |deriv φ uφ'|
      set C_F : ℝ := (cStar ^ 2 + 2 * Mη) * (K : ℝ) * Mφ' + ((K : ℝ) ^ 2 + Mη) * Mφ
      have hC_F_nn : 0 ≤ C_F := by dsimp [C_F, Mη, Mφ, Mφ']; positivity
      have hCF : ∀ u ∈ Ioo 0 Real.pi, |F u| ≤ C_F := fun u hu ↦ by
        have h1 : |η u| ≤ Mη := huη (Ioo_subset_Icc_self hu)
        have h2 : |φ u| ≤ Mφ := huφ (Ioo_subset_Icc_self hu)
        have h3 : |deriv φ u| ≤ Mφ' := huφ' (Ioo_subset_Icc_self hu)
        have h4 : |deriv η u| ≤ (K : ℝ) := hd_lip u hu
        have h5 : |-(cStar ^ 2 - 2 * η u)| ≤ cStar ^ 2 + 2 * Mη := by
          rw [abs_neg]; calc |cStar ^ 2 - 2 * η u| ≤ |cStar ^ 2| + |2 * η u| := abs_sub _ _
            _ = cStar ^ 2 + 2 * |η u| := by rw [abs_of_nonneg (sq_nonneg _), abs_mul]; norm_num
            _ ≤ cStar ^ 2 + 2 * Mη := by linarith
        calc |F u| ≤ |-(cStar ^ 2 - 2 * η u) * deriv η u * deriv φ u| +
              |((deriv η u) ^ 2 + η u) * φ u| := abs_add_le _ _
          _ = |-(cStar ^ 2 - 2 * η u)| * |deriv η u| * |deriv φ u| +
              |(deriv η u) ^ 2 + η u| * |φ u| := by rw [abs_mul, abs_mul, abs_mul]
          _ ≤ (cStar ^ 2 + 2 * Mη) * (K : ℝ) * Mφ' + ((K : ℝ) ^ 2 + Mη) * Mφ := by
              have hsq : |(deriv η u) ^ 2 + η u| ≤ (K : ℝ) ^ 2 + Mη :=
                (abs_add_le _ _).trans (by
                  rw [abs_pow]; exact add_le_add
                    (pow_le_pow_left₀ (abs_nonneg _) h4 2) h1)
              have ht1 : |-(cStar ^ 2 - 2 * η u)| * |deriv η u| * |deriv φ u| ≤
                  (cStar ^ 2 + 2 * Mη) * (K : ℝ) * Mφ' := by gcongr
              have ht2 : |(deriv η u) ^ 2 + η u| * |φ u| ≤ ((K : ℝ) ^ 2 + Mη) * Mφ := by gcongr
              exact add_le_add ht1 ht2
      have hF_cont : ContinuousOn F (Ioo 0 Real.pi) := by
        have := hd1_on.continuousOn; have := hφ_c1.continuous
        exact (((continuous_const.sub (continuous_const.mul hcont)).neg.continuousOn.mul
          hd1_on.continuousOn).mul hφ'_cont.continuousOn).add
          (((hd1_on.continuousOn.pow 2).add hcont.continuousOn).mul hφ_c1.continuous.continuousOn)
      have hF_meas : AEStronglyMeasurable F (volume.restrict (Ioc 0 Real.pi)) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact hF_cont.aestronglyMeasurable isOpen_Ioo.measurableSet
      have hae_ioo : ∀ᵐ u ∂(volume.restrict (Ioc 0 Real.pi)), u ∈ Ioo 0 Real.pi := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact ae_restrict_mem isOpen_Ioo.measurableSet
      have hint_pos : IntervalIntegrable F volume 0 Real.pi :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mpr
          ((integrableOn_const (C := C_F) (hs := measure_Ioc_lt_top.ne)).mono' hF_meas
            (hae_ioo.mono fun u hu ↦ by simpa [Real.norm_eq_abs] using hCF u hu))
      have hφ_d_even : ∀ u, deriv φ u = -deriv φ (-u) := fun u ↦ by
        have hd := (hφ_diff (-u)).hasDerivAt.comp u (hasDerivAt_neg u)
        rw [show φ ∘ Neg.neg = φ from funext hφ_even] at hd
        simpa [mul_neg_one] using hd.deriv
      have hF_even : ∀ u ∈ Ioo (-Real.pi) 0, F u = F (-u) := fun u hu ↦ by
        have h1 : deriv φ u = -deriv φ (-u) := hφ_d_even u
        dsimp only [F]; rw [heven u, heven_d u hu, hφ_even u, h1]; ring
      have hae_ne : ∀ a : ℝ, ∀ᵐ u ∂volume, u ≠ a := fun a ↦ by
        rw [ae_iff]; simp
      have hae_neg : ∀ᵐ u ∂volume, u ∈ Set.uIoc (-Real.pi) 0 → F u = F (-u) := by
        filter_upwards [hae_ne 0] with u hu0 hu
        rw [Set.uIoc_of_le (neg_nonpos.mpr hpi.le)] at hu
        exact hF_even u ⟨hu.1, lt_of_le_of_ne hu.2 hu0⟩
      have hF_neg_cont : ContinuousOn F (Ioo (-Real.pi) 0) := by
        have hF_neg_eq : EqOn F (fun u ↦ F (-u)) (Ioo (-Real.pi) 0) := fun u hu ↦ hF_even u hu
        exact (hF_cont.comp continuousOn_neg fun u hu ↦
          ⟨by linarith [hu.2], by linarith [hu.1]⟩).congr hF_neg_eq
      have hF_neg_meas : AEStronglyMeasurable F (volume.restrict (Ioc (-Real.pi) 0)) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact hF_neg_cont.aestronglyMeasurable isOpen_Ioo.measurableSet
      have hae_neg_ioo : ∀ᵐ u ∂(volume.restrict (Ioc (-Real.pi) 0)), u ∈ Ioo (-Real.pi) 0 := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact ae_restrict_mem isOpen_Ioo.measurableSet
      have hint_neg : IntervalIntegrable F volume (-Real.pi) 0 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_nonpos.mpr hpi.le)).mpr
          ((integrableOn_const (C := C_F) (hs := measure_Ioc_lt_top.ne)).mono' hF_neg_meas
            (hae_neg_ioo.mono fun u hu ↦ by
              have h1 := hCF (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
              simpa [Real.norm_eq_abs, hF_even u hu] using h1))
      have hi_neg : ∫ u in (-Real.pi)..0, F u = ∫ u in (0 : ℝ)..Real.pi, F u := by
        rw [intervalIntegral.integral_congr_ae hae_neg]
        have hc := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := 0) F
        simp only [neg_zero, neg_neg] at hc
        exact hc
      have hfull := hweak φ hφ_per hφ_c1
      change ∫ u in (-Real.pi)..Real.pi, F u = 0 at hfull
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos, hi_neg] at hfull
      exact ⟨C_F, hC_F_nn, hCF, hint_pos, by linarith⟩
    have hηpi_neg : η Real.pi < 0 := by
      obtain ⟨_, _, _, hg_ii0, hint_one⟩ :=
        heven_test (fun _ ↦ (1 : ℝ)) (fun _ ↦ rfl) contDiff_const (fun _ ↦ rfl)
      have h_eq : (fun u ↦ -(cStar ^ 2 - 2 * η u) * deriv η u * deriv (fun _ : ℝ ↦ (1 : ℝ)) u +
          ((deriv η u) ^ 2 + η u) * 1) = fun u ↦ (deriv η u) ^ 2 + η u := by
        ext u; simp
      rw [h_eq] at hint_one hg_ii0
      by_contra hpi_nn; push Not at hpi_nn
      set g : ℝ → ℝ := fun u ↦ (deriv η u) ^ 2 + η u
      have hg_pos : ∀ u ∈ Ioo 0 Real.pi, 0 < g u := fun u hu ↦ by
        have hlt : η Real.pi < η u := hanti (Ioo_subset_Icc_self hu) ⟨hpi.le, le_rfl⟩ hu.2
        dsimp only [g]; nlinarith [sq_nonneg (deriv η u)]
      have hg_cont : ContinuousOn g (Icc (Real.pi / 4) (3 * Real.pi / 4)) := by
        have hsub : Icc (Real.pi / 4) (3 * Real.pi / 4) ⊆ Ioo 0 Real.pi :=
          fun u hu ↦ ⟨by linarith [hu.1, hpi], by linarith [hu.2, hpi]⟩
        exact ((hd1_on.continuousOn.mono hsub).pow 2).add hcont.continuousOn
      have h_m1 : Real.pi / 4 ∈ Set.uIcc 0 Real.pi :=
        Set.mem_uIcc.mpr (Or.inl ⟨by positivity, by linarith⟩)
      have h_m3 : 3 * Real.pi / 4 ∈ Set.uIcc 0 Real.pi :=
        Set.mem_uIcc.mpr (Or.inl ⟨by positivity, by linarith⟩)
      have hg_ii1 : IntervalIntegrable g volume 0 (Real.pi / 4) :=
        hg_ii0.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc h_m1)
      have hg_ii2 : IntervalIntegrable g volume (Real.pi / 4) (3 * Real.pi / 4) :=
        hg_cont.intervalIntegrable_of_Icc (by linarith)
      have hg_ii3 : IntervalIntegrable g volume (3 * Real.pi / 4) Real.pi :=
        hg_ii0.mono_set (Set.uIcc_subset_uIcc h_m3 Set.right_mem_uIcc)
      have hae_nonneg : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ Real.pi →
          ∀ᵐ u ∂(volume.restrict (Set.Icc a b)), 0 ≤ g u := fun a b ha _ hb ↦ by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' isOpen_Ioo.measurableSet]
        exact Eventually.of_forall fun u hu ↦
          (hg_pos u ⟨lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hb⟩).le
      have hpos1 : 0 ≤ ∫ u in (0 : ℝ)..(Real.pi / 4), g u :=
        intervalIntegral.integral_nonneg_of_ae_restrict (by positivity)
          (hae_nonneg 0 (Real.pi / 4) le_rfl (by positivity) (by linarith))
      have hpos3 : 0 ≤ ∫ u in (3 * Real.pi / 4)..Real.pi, g u :=
        intervalIntegral.integral_nonneg_of_ae_restrict (by linarith)
          (hae_nonneg (3 * Real.pi / 4) Real.pi (by positivity) (by linarith) le_rfl)
      have hpos2 : 0 < ∫ u in (Real.pi / 4)..(3 * Real.pi / 4), g u :=
        intervalIntegral.integral_pos (by linarith) hg_cont
          (fun u hu ↦ (hg_pos u ⟨by linarith [hu.1, hpi], by linarith [hu.2, hpi]⟩).le)
          ⟨Real.pi / 2, ⟨by linarith, by linarith⟩,
            hg_pos (Real.pi / 2) ⟨half_pos hpi, half_lt_self hpi⟩⟩
      have hsum : (∫ u in (0 : ℝ)..(Real.pi / 4), g u) +
          (∫ u in (Real.pi / 4)..(3 * Real.pi / 4), g u) +
          (∫ u in (3 * Real.pi / 4)..Real.pi, g u) = ∫ u in (0 : ℝ)..Real.pi, g u := by
        rw [intervalIntegral.integral_add_adjacent_intervals hg_ii1 hg_ii2,
          intervalIntegral.integral_add_adjacent_intervals (hg_ii1.trans hg_ii2) hg_ii3]
      linarith
    have hbd_rel : ∀ (φ : ℝ → ℝ), Function.Periodic φ (2 * Real.pi) → ContDiff ℝ 1 φ →
        (∀ u, φ (-u) = φ u) →
        Tendsto (fun ε : ℝ ↦ -(cStar ^ 2 - 2 * η (Real.pi - ε)) * deriv η (Real.pi - ε) *
            φ (Real.pi - ε) -
            (-(cStar ^ 2 - 2 * η ε) * deriv η ε * φ ε))
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := fun φ hφ_per hφ_c1 hφ_even ↦ by
      obtain ⟨C_F, hCF_nn, hCF, hint_F, hi_F⟩ := heven_test φ hφ_per hφ_c1 hφ_even
      let F : ℝ → ℝ := fun u ↦
        -(cStar ^ 2 - 2 * η u) * deriv η u * deriv φ u + ((deriv η u) ^ 2 + η u) * φ u
      let P : ℝ → ℝ := fun u ↦ -(cStar ^ 2 - 2 * η u) * deriv η u * φ u
      have hφ_diff : ∀ u, HasDerivAt φ (deriv φ u) u := fun u ↦
        ((hφ_c1.differentiable (by decide)) u).hasDerivAt
      have hP_d : ∀ u ∈ Ioo 0 Real.pi, HasDerivAt P (F u) u := fun u hu ↦ by
        have h1 := (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hu)).hasDerivAt
        have h2 := ((hd1_on.differentiableOn (by decide)).differentiableAt
          (isOpen_Ioo.mem_nhds hu)).hasDerivAt
        have h3 : HasDerivAt P
            ((2 * deriv η u * deriv η u - (cStar ^ 2 - 2 * η u) * deriv (deriv η) u) * φ u -
              (cStar ^ 2 - 2 * η u) * deriv η u * deriv φ u) u := by
          have h := (((h1.const_mul 2).const_sub (cStar ^ 2)).fun_neg.fun_mul h2).fun_mul
            (hφ_diff u)
          refine h.congr_deriv ?_
          ring
        have hode_u := (isTravelingWaveODEOn_iff.mp hode).2 u hu
        refine h3.congr_deriv ?_
        dsimp only [F]
        linear_combination -φ u * hode_u
      have hle_eps : ∀ ε ∈ Ioo 0 (Real.pi / 2), |P (Real.pi - ε) - P ε| ≤ 2 * C_F * ε :=
        fun ε hε ↦ by
          have hsub : Icc ε (Real.pi - ε) ⊆ Ioo 0 Real.pi :=
            fun x hx ↦ ⟨by linarith [hx.1, hε.1], by linarith [hx.2, hε.1]⟩
          have hm1 : ε ∈ Set.uIcc 0 Real.pi :=
            Set.mem_uIcc.mpr (Or.inl ⟨hε.1.le, by linarith [hε.2]⟩)
          have hm2 : Real.pi - ε ∈ Set.uIcc 0 Real.pi :=
            Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hε.2], by linarith [hε.1]⟩)
          have hFTC : P (Real.pi - ε) - P ε = ∫ u in ε..(Real.pi - ε), F u :=
            (intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun u hu ↦ hP_d u (hsub (by rwa [Set.uIcc_of_le (by linarith [hε.2])] at hu)))
              (hint_F.mono_set (Set.uIcc_subset_uIcc hm1 hm2))).symm
          have hsp1 := intervalIntegral.integral_add_adjacent_intervals
            (hint_F.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hm1))
            (hint_F.mono_set (Set.uIcc_subset_uIcc hm1 hm2))
          have hsp2 := intervalIntegral.integral_add_adjacent_intervals
            (hint_F.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hm1))
            (hint_F.mono_set (Set.uIcc_subset_uIcc hm1 hm2))
          have hsp3 := intervalIntegral.integral_add_adjacent_intervals
            (hint_F.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hm2))
            (hint_F.mono_set (Set.uIcc_subset_uIcc hm2 Set.right_mem_uIcc))
          have heq_0 : ∫ u in ε..(Real.pi - ε), F u =
              -(∫ u in (0 : ℝ)..ε, F u) - ∫ u in (Real.pi - ε)..Real.pi, F u := by linarith
          have hae_b : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ Real.pi →
              ‖∫ u in a..b, F u‖ ≤ C_F * (b - a) := fun a b ha hab hb ↦ by
            have hae_ne : ∀ r : ℝ, ∀ᵐ x ∂volume, x ≠ r := fun r ↦ by rw [ae_iff]; simp
            have hb_ae : ∀ᵐ u ∂volume, u ∈ Set.uIoc a b → ‖F u‖ ≤ C_F := by
              filter_upwards [hae_ne 0, hae_ne Real.pi] with u hu0 hupi hu
              rw [Set.uIoc_of_le hab] at hu
              have hu_ioo : u ∈ Ioo 0 Real.pi :=
                ⟨lt_of_le_of_ne (ha.trans hu.1.le) hu0.symm, lt_of_le_of_ne (hu.2.trans hb) hupi⟩
              rw [Real.norm_eq_abs]; exact hCF u hu_ioo
            simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using
              intervalIntegral.norm_integral_le_of_norm_le_const_ae hb_ae
          have h1 := hae_b 0 ε le_rfl hε.1.le (by linarith [hε.2])
          have h2 := hae_b (Real.pi - ε) Real.pi (by linarith [hε.2]) (by linarith [hε.1]) le_rfl
          rw [hFTC, heq_0]
          calc |-(∫ u in (0 : ℝ)..ε, F u) - ∫ u in (Real.pi - ε)..Real.pi, F u|
              = |-(∫ u in (0 : ℝ)..ε, F u) + -(∫ u in (Real.pi - ε)..Real.pi, F u)| := by
                ring_nf
            _ ≤ |-(∫ u in (0 : ℝ)..ε, F u)| + |-(∫ u in (Real.pi - ε)..Real.pi, F u)| :=
                abs_add_le _ _
            _ = ‖∫ u in (0 : ℝ)..ε, F u‖ + ‖∫ u in (Real.pi - ε)..Real.pi, F u‖ := by
                rw [abs_neg, abs_neg, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
            _ ≤ C_F * (ε - 0) + C_F * (Real.pi - (Real.pi - ε)) := add_le_add h1 h2
            _ = 2 * C_F * ε := by ring
      have hlin : Tendsto (fun ε : ℝ ↦ 2 * C_F * ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        simpa using ((continuous_const_mul (2 * C_F)).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro δ hδ
      obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlin δ hδ
      refine ⟨min r (Real.pi / 2), lt_min hr_pos (half_pos hpi), fun ε hε_mem hε_dist ↦ ?_⟩
      have hε_ioo : ε ∈ Ioo 0 (Real.pi / 2) :=
        ⟨hε_mem, lt_of_lt_of_le (by simpa [Real.dist_eq, abs_of_pos hε_mem] using hε_dist)
          (min_le_right _ _)⟩
      have h_b := hle_eps ε hε_ioo
      have h_r : 2 * C_F * ε < δ := by
        have := hr hε_mem (lt_of_lt_of_le hε_dist (min_le_left _ _))
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) hε_ioo.1.le)] at this
      rw [Real.dist_eq, sub_zero]
      exact h_b.trans_lt h_r
    obtain ⟨uη, _, huη⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hpi.le)
      (continuous_abs.comp hcont).continuousOn
    set M_G := (cStar ^ 2 + 2 * |η uη|) * (K : ℝ)
    have hG_bd : ∀ u ∈ Ioo 0 Real.pi, |-(cStar ^ 2 - 2 * η u) * deriv η u| ≤ M_G := fun u hu ↦ by
      have h1 : |η u| ≤ |η uη| := huη (Ioo_subset_Icc_self hu)
      have h2 : |deriv η u| ≤ (K : ℝ) := hd_lip u hu
      have h5 : |-(cStar ^ 2 - 2 * η u)| ≤ cStar ^ 2 + 2 * |η uη| := by
        rw [abs_neg]; calc |cStar ^ 2 - 2 * η u| ≤ |cStar ^ 2| + |2 * η u| := abs_sub _ _
          _ = cStar ^ 2 + 2 * |η u| := by rw [abs_of_nonneg (sq_nonneg _), abs_mul]; norm_num
          _ ≤ cStar ^ 2 + 2 * |η uη| := by linarith
      rw [abs_mul]; exact mul_le_mul h5 h2 (abs_nonneg _) (by positivity)
    let φ_plus : ℝ → ℝ := fun u ↦ 1 + Real.cos u
    let φ_minus : ℝ → ℝ := fun u ↦ 1 - Real.cos u
    have hφp_per : Function.Periodic φ_plus (2 * Real.pi) := fun u ↦ by
      dsimp [φ_plus]; rw [Real.cos_add_two_pi]
    have hφm_per : Function.Periodic φ_minus (2 * Real.pi) := fun u ↦ by
      dsimp [φ_minus]; rw [Real.cos_add_two_pi]
    have hφp_c1 : ContDiff ℝ 1 φ_plus := by unfold φ_plus; fun_prop
    have hφm_c1 : ContDiff ℝ 1 φ_minus := by unfold φ_minus; fun_prop
    have hφp_ev : ∀ u, φ_plus (-u) = φ_plus u := fun u ↦ by simp [φ_plus]
    have hφm_ev : ∀ u, φ_minus (-u) = φ_minus u := fun u ↦ by simp [φ_minus]
    have hlim_zero_mul : ∀ (f : ℝ → ℝ), (∀ᶠ ε in nhdsWithin 0 (Ioi 0),
        |-(cStar ^ 2 - 2 * η (Real.pi - ε)) * deriv η (Real.pi - ε)| ≤ M_G) →
        Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0) →
        Tendsto (fun ε ↦ -(cStar ^ 2 - 2 * η (Real.pi - ε)) * deriv η (Real.pi - ε) * f ε)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := fun f hbd hf0 ↦ by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds (by simpa using hf0.norm.const_mul M_G)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
      filter_upwards [hbd] with ε hε
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hε (abs_nonneg _)
    have hpi_minus_bd : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
        |-(cStar ^ 2 - 2 * η (Real.pi - ε)) * deriv η (Real.pi - ε)| ≤ M_G := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hpi)] with ε hε
      exact hG_bd (Real.pi - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have heps_bd : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
        |-(cStar ^ 2 - 2 * η ε) * deriv η ε| ≤ M_G := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hpi)] with ε hε
      exact hG_bd ε ⟨hε.1, by linarith [hε.2]⟩
    have h_p0 : (cStar ^ 2 - 2 * η 0) * (2 * ℰ - η 0 ^ 2) = 0 := by
      have hrel := hbd_rel φ_plus hφp_per hφp_c1 hφp_ev
      have hpi0 : Tendsto (fun ε : ℝ ↦ φ_plus (Real.pi - ε)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have h : ContinuousAt (fun ε : ℝ ↦ 1 + Real.cos (Real.pi - ε)) 0 := by fun_prop
        rw [show (nhds (0 : ℝ)) = nhds (1 + Real.cos (Real.pi - 0)) by simp]
        exact h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have hR := hlim_zero_mul (fun ε ↦ φ_plus (Real.pi - ε)) hpi_minus_bd hpi0
      have hL : Tendsto (fun ε : ℝ ↦ -(cStar ^ 2 - 2 * η ε) * deriv η ε * φ_plus ε)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        simpa using (hR.sub hrel)
      have hφ0 : Tendsto (fun ε : ℝ ↦ φ_plus ε) (nhdsWithin 0 (Ioi 0)) (nhds 2) := by
        have h : ContinuousAt (fun ε : ℝ ↦ 1 + Real.cos ε) 0 := by fun_prop
        have h2 : (1 + Real.cos 0 : ℝ) = 2 := by norm_num
        rw [← h2]
        exact h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have hG0 : Tendsto (fun ε : ℝ ↦ -(cStar ^ 2 - 2 * η ε) * deriv η ε)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have hd := hL.div hφ0 (by norm_num)
        simpa using hd.congr' (by
          filter_upwards [Ioo_mem_nhdsGT (half_pos hpi)] with ε hε
          have hcos_pos : 0 < Real.cos ε :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [hε.1, Real.pi_pos], hε.2⟩
          have hpos_cos : 0 < 1 + Real.cos ε := by linarith
          dsimp [φ_plus]; field_simp [hpos_cos.ne']; ring)
      have hsq0 : Tendsto (fun ε : ℝ ↦ (-(cStar ^ 2 - 2 * η ε) * deriv η ε) ^ 2)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by simpa using hG0.pow 2
      have hsq_rhs : Tendsto (fun ε : ℝ ↦ (cStar ^ 2 - 2 * η ε) * (2 * ℰ - η ε ^ 2))
          (nhdsWithin 0 (Ioi 0)) (nhds ((cStar ^ 2 - 2 * η 0) * (2 * ℰ - η 0 ^ 2))) := by
        have h : Continuous (fun ε : ℝ ↦ (cStar ^ 2 - 2 * η ε) * (2 * ℰ - η ε ^ 2)) := by fun_prop
        exact (h.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      refine (tendsto_nhds_unique (hsq0.congr' ?_) hsq_rhs).symm
      filter_upwards [Ioo_mem_nhdsGT (half_pos hpi)] with ε hε
      have hen := hen_ioo ε ⟨hε.1, by linarith [hε.2]⟩
      rw [firstIntegral_def] at hen
      linear_combination 2 * (cStar ^ 2 - 2 * η ε) * hen
    have h_ppi : (cStar ^ 2 - 2 * η Real.pi) * (2 * ℰ - η Real.pi ^ 2) = 0 := by
      have hrel := hbd_rel φ_minus hφm_per hφm_c1 hφm_ev
      have h00 : Tendsto (fun ε : ℝ ↦ φ_minus ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have h : ContinuousAt (fun ε : ℝ ↦ 1 - Real.cos ε) 0 := by fun_prop
        rw [show (nhds (0 : ℝ)) = nhds (1 - Real.cos 0) by simp]
        exact h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have hL : Tendsto (fun ε : ℝ ↦ -(cStar ^ 2 - 2 * η ε) * deriv η ε * φ_minus ε)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
          tendsto_const_nhds (by simpa using h00.norm.const_mul M_G)
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
        filter_upwards [heps_bd] with ε hε
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right hε (abs_nonneg _)
      have hR : Tendsto (fun ε : ℝ ↦
            -(cStar ^ 2 - 2 * η (Real.pi - ε)) * deriv η (Real.pi - ε) * φ_minus (Real.pi - ε))
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by simpa using hrel.add hL
      have hφpi : Tendsto (fun ε : ℝ ↦ φ_minus (Real.pi - ε))
          (nhdsWithin 0 (Ioi 0)) (nhds 2) := by
        have h : ContinuousAt (fun ε : ℝ ↦ 1 - Real.cos (Real.pi - ε)) 0 := by fun_prop
        have h2 : (1 - Real.cos (Real.pi - 0) : ℝ) = 2 := by simp; norm_num
        rw [← h2]
        exact h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have hGpi : Tendsto (fun ε : ℝ ↦
            -(cStar ^ 2 - 2 * η (Real.pi - ε)) * deriv η (Real.pi - ε))
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have hd := hR.div hφpi (by norm_num)
        simpa using hd.congr' (by
          filter_upwards [Ioo_mem_nhdsGT (half_pos hpi)] with ε hε
          have h1 : Real.cos (Real.pi - ε) = -Real.cos ε := Real.cos_pi_sub ε
          have hcos_pos : 0 < Real.cos ε :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [hε.1, Real.pi_pos], hε.2⟩
          have hpos_cos : 0 < 1 - Real.cos (Real.pi - ε) := by rw [h1]; linarith
          dsimp [φ_minus]; field_simp [hpos_cos.ne']; ring)
      have hsq0 : Tendsto (fun ε : ℝ ↦
            (-(cStar ^ 2 - 2 * η (Real.pi - ε)) * deriv η (Real.pi - ε)) ^ 2)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by simpa using hGpi.pow 2
      have hsq_rhs : Tendsto (fun ε : ℝ ↦
            (cStar ^ 2 - 2 * η (Real.pi - ε)) * (2 * ℰ - η (Real.pi - ε) ^ 2))
          (nhdsWithin 0 (Ioi 0))
          (nhds ((cStar ^ 2 - 2 * η Real.pi) * (2 * ℰ - η Real.pi ^ 2))) := by
        have h : Continuous (fun ε : ℝ ↦
            (cStar ^ 2 - 2 * η (Real.pi - ε)) * (2 * ℰ - η (Real.pi - ε) ^ 2)) := by fun_prop
        simpa only [sub_zero] using
          (h.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      refine (tendsto_nhds_unique (hsq0.congr' ?_) hsq_rhs).symm
      filter_upwards [Ioo_mem_nhdsGT (half_pos hpi)] with ε hε
      have hen := hen_ioo (Real.pi - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩
      rw [firstIntegral_def] at hen
      linear_combination 2 * (cStar ^ 2 - 2 * η (Real.pi - ε)) * hen
    have hpi_sq : 2 * ℰ = η Real.pi ^ 2 := by
      have hden_pos : 0 < cStar ^ 2 - 2 * η Real.pi := by linarith [sq_pos_of_pos cStar_pos]
      linarith [(mul_eq_zero.mp h_ppi).resolve_left hden_pos.ne']
    by_contra hη0_ne
    have h0_sq : η 0 ^ 2 = 2 * ℰ := by
      have hne : cStar ^ 2 - 2 * η 0 ≠ 0 := fun h ↦ hη0_ne (by linarith)
      linarith [(mul_eq_zero.mp h_p0).resolve_left hne]
    have hlt_0pi : η Real.pi < η 0 := hanti ⟨le_rfl, hpi.le⟩ ⟨hpi.le, le_rfl⟩ hpi
    have hℰ_pos : 0 < ℰ := by
      have hsq : η 0 ^ 2 = η Real.pi ^ 2 := by linarith
      have hneg : η Real.pi = -η 0 := by nlinarith
      nlinarith
    have hη0_eq : η 0 = Real.sqrt (2 * ℰ) := by rw [← h0_sq, Real.sqrt_sq (by nlinarith)]
    have hηpi_eq : η Real.pi = -Real.sqrt (2 * ℰ) := by
      rw [hη0_eq] at hlt_0pi; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * ℰ)]
    rcases lt_or_gt_of_ne hη0_ne with hlt_crest | hgt_crest
    · have hℰ_lt : ℰ < energyCrit cStar := by
        have h2 : η 0 ^ 2 < (cStar ^ 2 / 2) ^ 2 := by nlinarith
        rw [h0_sq] at h2; rw [energyCrit_def]; linarith
      set a := Real.sqrt (2 * ℰ)
      have ha_lt : a < cStar ^ 2 / 2 := sqrt_two_mul_lt_half_sq cStar_pos hℰ_lt
      have hmin_eq : min a (cStar ^ 2 / 2) = a := min_eq_left ha_lt.le
      obtain ⟨hF_cont, hF_deriv, _⟩ := halfPeriodAntideriv_props cStar_pos hℰ_pos
      rw [hmin_eq] at hF_cont hF_deriv
      set F : ℝ → ℝ := fun s ↦ ∫ t in (-a)..s, halfPeriodIntegrand ℰ cStar t
      have hmem_Icc : ∀ x ∈ Icc 0 Real.pi, η x ∈ Icc (-a) a := fun x hx ↦
        ⟨hηpi_eq ▸ hanti.antitoneOn hx ⟨hpi.le, le_rfl⟩ hx.2,
         hη0_eq ▸ hanti.antitoneOn ⟨le_rfl, hpi.le⟩ hx hx.1⟩
      have hmem_Ioo : ∀ u ∈ Ioo 0 Real.pi, η u ∈ Ioo (-a) a := fun u hu ↦
        ⟨hηpi_eq ▸ hanti (Ioo_subset_Icc_self hu) ⟨hpi.le, le_rfl⟩ hu.2,
         hη0_eq ▸ hanti ⟨le_rfl, hpi.le⟩ (Ioo_subset_Icc_self hu) hu.1⟩
      have hF_pi : F (η Real.pi) + Real.pi = F (η 0) := by
        have heq := eq_of_hasDerivAt_zero_Icc hpi.le
          ((hF_cont.comp hcont.continuousOn fun t ht ↦ hmem_Icc t ht).add continuousOn_id)
          fun t ht ↦ by
            have hden_pos : 0 < cStar ^ 2 - 2 * η t := by
              linarith [(hmem_Ioo t ht).2, ha_lt]
            have hnum_pos : 0 < 2 * ℰ - η t ^ 2 := by
              linarith [sq_lt_of_abs_lt_sqrt hℰ_pos.le (abs_lt.mpr (hmem_Ioo t ht))]
            have hd_eq := neg_deriv_of_energy_and_nonpos hden_pos (hen_ioo t ht)
              (antitoneOn_deriv_nonpos hanti.antitoneOn ht
                (hdiff.differentiableAt (isOpen_Ioo.mem_nhds ht)))
            convert ((hF_deriv (η t) (hmem_Ioo t ht)).comp t
              ((hdiff.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt)).add
              (hasDerivAt_id t) using 1
            rw [hd_eq, halfPeriodIntegrand_def]
            field_simp [(Real.sqrt_pos.mpr hnum_pos).ne', (Real.sqrt_pos.mpr hden_pos).ne']; ring
        simpa using heq
      have hFa : F (η 0) = halfPeriodIntegral ℰ cStar := by
        simp only [F, hη0_eq, halfPeriodIntegral_def, a, hmin_eq]
      have hFneg : F (η Real.pi) = 0 := by simp [F, hηpi_eq, a]
      have hhalf_pi : halfPeriodIntegral ℰ cStar = Real.pi := by linarith
      have hT_eq : periodFunction ℰ cStar = 2 * Real.pi := by
        rw [periodFunction_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hℰ_pos.ne'), hhalf_pi]
      obtain ⟨ℰ_star, hℰ_star_gt, hstrict_anti, _⟩ := (lemma_4_period_properties cStar_pos).1
      have hT_lt := hstrict_anti ⟨hℰ_pos, hℰ_lt.trans hℰ_star_gt⟩
        ⟨energyCrit_pos cStar_pos, hℰ_star_gt⟩ hℰ_lt
      dsimp only at hT_lt
      have h4_eq : 4 * Real.sqrt 2 * cStar = 2 * Real.pi := by
        rw [cStar_def]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; ring
      rw [hT_eq, periodFunction_energyCrit cStar_pos, h4_eq] at hT_lt
      linarith
    · have hℰ_gt : energyCrit cStar < ℰ := by
        have h2 : (cStar ^ 2 / 2) ^ 2 < η 0 ^ 2 := by nlinarith
        rw [h0_sq] at h2; rw [energyCrit_def]; linarith
      have hmem_half : cStar ^ 2 / 2 ∈ Icc (η Real.pi) (η 0) :=
        ⟨by linarith [sq_pos_of_pos cStar_pos, hηpi_neg], hgt_crest.le⟩
      obtain ⟨u_hit, hu_hit_icc, hu_hit_eq⟩ := intermediate_value_Icc' hpi.le hcont.continuousOn
        hmem_half
      have hu_hit_ioo : u_hit ∈ Ioo 0 Real.pi :=
        ⟨lt_of_le_of_ne hu_hit_icc.1 fun h0 ↦ by rw [← h0] at hu_hit_eq; linarith,
         lt_of_le_of_ne hu_hit_icc.2 fun hpi' ↦ by
           rw [hpi'] at hu_hit_eq; linarith [sq_pos_of_pos cStar_pos]⟩
      have hen_hit := hen_ioo u_hit hu_hit_ioo
      rw [hu_hit_eq, firstIntegral_def] at hen_hit
      have h_crit_eq : ℰ = energyCrit cStar := by
        rw [energyCrit_def]; linarith
      linarith
  have hℰ_eq : ℰ = energyCrit cStar := by
    have hlim_η : Tendsto η (nhdsWithin 0 (Ioi 0)) (nhds (cStar ^ 2 / 2)) :=
      hη0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_quad : Tendsto (fun u ↦ (1 / 2 : ℝ) * η u ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds (energyCrit cStar)) := by
      have h1 := (hlim_η.pow 2).const_mul (1 / 2 : ℝ)
      rwa [show (1 / 2 : ℝ) * (cStar ^ 2 / 2) ^ 2 = energyCrit cStar by
        rw [energyCrit_def]; ring] at h1
    have h0_bound : Tendsto (fun u ↦ (1 / 2 : ℝ) * |cStar ^ 2 - 2 * η u| * (K : ℝ) ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have h := (((tendsto_const_nhds (x := cStar ^ 2)).sub (hlim_η.const_mul 2)).norm.const_mul
        (1 / 2 : ℝ)).mul_const ((K : ℝ) ^ 2)
      rw [show (1 / 2 : ℝ) * ‖cStar ^ 2 - 2 * (cStar ^ 2 / 2)‖ * (K : ℝ) ^ 2 = 0 by
        ring_nf; norm_num] at h; simpa only [Real.norm_eq_abs] using h
    have hlim_kin : Tendsto (fun u ↦ (1 / 2 : ℝ) * (cStar ^ 2 - 2 * η u) * (deriv η u) ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := 0)) h0_bound ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with u hu
        have hden_nn : 0 ≤ cStar ^ 2 - 2 * η u := by
          linarith [hη0 ▸ hanti ⟨le_rfl, Real.pi_pos.le⟩ (Ioo_subset_Icc_self hu) hu.1]
        positivity
      · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with u hu
        have hden_nn : 0 ≤ cStar ^ 2 - 2 * η u := by
          linarith [hη0 ▸ hanti ⟨le_rfl, Real.pi_pos.le⟩ (Ioo_subset_Icc_self hu) hu.1]
        have hsq_le : (deriv η u) ^ 2 ≤ (K : ℝ) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd_lip u hu) 2
        calc (1 / 2 : ℝ) * (cStar ^ 2 - 2 * η u) * (deriv η u) ^ 2
              ≤ (1 / 2 : ℝ) * (cStar ^ 2 - 2 * η u) * (K : ℝ) ^ 2 := by nlinarith
          _ = (1 / 2 : ℝ) * |cStar ^ 2 - 2 * η u| * (K : ℝ) ^ 2 := by rw [abs_of_nonneg hden_nn]
    have hlim_fi := hlim_kin.add hlim_quad; rw [zero_add] at hlim_fi
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with u hu; exact (hen_ioo u hu).symm)) hlim_fi
  rw [hℰ_eq] at hen_ioo
  have hquad_ioo : ∀ u ∈ Ioo 0 Real.pi,
      (deriv η u) ^ 2 = (1 / 4 : ℝ) * (cStar ^ 2 + 2 * η u) := fun u hu ↦ by
    have hden_pos : 0 < cStar ^ 2 - 2 * η u := by
      linarith [hη0 ▸ hanti ⟨le_rfl, Real.pi_pos.le⟩ (Ioo_subset_Icc_self hu) hu.1]
    have he := hen_ioo u hu; rw [firstIntegral_def, energyCrit_def] at he
    have hfac :
        (cStar ^ 2 - 2 * η u) * ((deriv η u) ^ 2 - (1 / 4 : ℝ) * (cStar ^ 2 + 2 * η u)) = 0 := by
      linarith
    linarith [(mul_eq_zero.mp hfac).resolve_left hden_pos.ne']
  have hd_neg : ∀ u ∈ Ioo 0 Real.pi, deriv η u < 0 := fun u hu ↦ by
    refine lt_of_le_of_ne (antitoneOn_deriv_nonpos hanti.antitoneOn hu
      (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hu))) fun hd0 ↦ ?_
    have hval : η u = -cStar ^ 2 / 2 := by
      have hq := hquad_ioo u hu; rw [hd0] at hq; linarith
    have hv : (u + Real.pi) / 2 ∈ Ioo 0 Real.pi :=
      ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2]⟩
    have hv_lt : η ((u + Real.pi) / 2) < η u := hanti (Ioo_subset_Icc_self hu)
      (Ioo_subset_Icc_self hv) (by linarith [hu.2])
    have hqv := hquad_ioo ((u + Real.pi) / 2) hv
    nlinarith [sq_nonneg (deriv η ((u + Real.pi) / 2))]
  have hd2_ioo : ∀ u ∈ Ioo 0 Real.pi, deriv (deriv η) u = 1 / 4 := fun u hu ↦ by
    have hd_lhs : HasDerivAt (fun x ↦ (deriv η x) ^ 2) (2 * deriv η u * deriv (deriv η) u) u := by
      have hd := ((hd1_on.differentiableOn (by decide)).differentiableAt
        (isOpen_Ioo.mem_nhds hu)).hasDerivAt
      convert hd.mul hd using 1
      · ext x; simp [sq]
      · ring
    have hd_rhs : HasDerivAt (fun x ↦ (1 / 4 : ℝ) * (cStar ^ 2 + 2 * η x))
        ((1 / 2 : ℝ) * deriv η u) u := by
      convert ((hasDerivAt_const u (cStar ^ 2)).add
        ((hdiff.differentiableAt (isOpen_Ioo.mem_nhds hu)).hasDerivAt.const_mul 2)).const_mul
        (1 / 4 : ℝ) using 1; ring
    have heq_d := (hd_lhs.congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
          exact (hquad_ioo x hx).symm)).unique hd_rhs
    have hfac : deriv η u * (2 * deriv (deriv η) u - 1 / 2) = 0 := by linarith
    linarith [(mul_eq_zero.mp hfac).resolve_left (hd_neg u hu).ne]
  set v₀ := deriv η (Real.pi / 2) - Real.pi / 8
  have hd1_ioo : ∀ u ∈ Ioo 0 Real.pi, deriv η u = v₀ + u / 4 := fun u hu ↦ by
    set m := Real.pi / 2
    have hm : m ∈ Ioo 0 Real.pi := ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
    have hconst_seg : ∀ a b : ℝ, a ≤ b → a ∈ Ioo 0 Real.pi → b ∈ Ioo 0 Real.pi →
        deriv η b - b / 4 = deriv η a - a / 4 := fun a b hab ha hb ↦
      eq_of_hasDerivAt_zero_Icc hab
        ((hd1_on.continuousOn.sub (by fun_prop : Continuous fun t : ℝ ↦ t / 4).continuousOn).mono
          (Icc_subset_Ioo ha.1 hb.2)) fun x hx ↦ by
        have h1 := ((hd1_on.differentiableOn (by decide)).differentiableAt
          (isOpen_Ioo.mem_nhds (Icc_subset_Ioo ha.1 hb.2 (Ioo_subset_Icc_self hx)))).hasDerivAt
        convert h1.sub (by simpa using (hasDerivAt_id x).div_const 4) using 1
        rw [hd2_ioo x (Icc_subset_Ioo ha.1 hb.2 (Ioo_subset_Icc_self hx))]; ring
    rcases le_total u m with hum | hmu
    · have heq := hconst_seg u m hum hu hm; dsimp only [v₀, m] at heq ⊢; linarith
    · have heq := hconst_seg m u hmu hm hu; dsimp only [v₀, m] at heq ⊢; linarith
  set q : ℝ → ℝ := fun t ↦ cStar ^ 2 / 2 + v₀ * t + (1 / 8 : ℝ) * t ^ 2
  have hq_cont : Continuous q := by unfold q; fun_prop
  have hη_ioo : ∀ u ∈ Ioo 0 Real.pi, η u = q u := fun u hu ↦ by
    have hd_sub : ∀ x ∈ Ioo 0 Real.pi, HasDerivAt (fun t ↦ η t - q t) 0 x := fun x hx ↦ by
      have h1 := (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
      convert h1.sub (hasDerivAt_quad (cStar ^ 2 / 2) v₀ (1 / 8) x) using 1; rw [hd1_ioo x hx]; ring
    have hlim0 : Tendsto (fun a ↦ η a - q a) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have h1 : Tendsto (fun a ↦ η a - q a) (nhdsWithin 0 (Ioi 0)) (nhds (η 0 - q 0)) :=
        ((hcont.sub hq_cont).continuousAt.tendsto (x := 0)).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
      have hq0 : η 0 - q 0 = 0 := by rw [hη0]; dsimp only [q]; ring
      rwa [hq0] at h1
    have hev : (fun a ↦ η a - q a) =ᶠ[nhdsWithin 0 (Ioi 0)] (fun _ ↦ η u - q u) := by
      filter_upwards [Ioo_mem_nhdsGT hu.1] with a ha
      have hsub : Icc a u ⊆ Ioo 0 Real.pi := Icc_subset_Ioo ha.1 hu.2
      exact (eq_of_hasDerivAt_zero_Icc ha.2.le ((hcont.sub hq_cont).continuousOn.mono hsub)
        fun x hx ↦ hd_sub x (hsub (Ioo_subset_Icc_self hx))).symm
    have h0 := tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hlim0; linarith
  have hv₀_val : v₀ = -Real.pi / 4 := by
    have hm : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
    have hq := hquad_ioo (Real.pi / 2) hm
    rw [hd1_ioo (Real.pi / 2) hm, hη_ioo (Real.pi / 2) hm] at hq
    dsimp only [q] at hq; rw [cStar_sq] at hq
    have hsq : (v₀ + Real.pi / 4) * (v₀ - Real.pi / 4) = 0 := by linarith
    have hd_m := hd_neg (Real.pi / 2) hm; rw [hd1_ioo (Real.pi / 2) hm] at hd_m
    rcases mul_eq_zero.mp hsq with h1 | h2 <;> linarith [Real.pi_pos]
  have hagree_icc : ∀ u ∈ Icc 0 Real.pi, η u = peakedProfile u := fun u hu ↦ by
    rw [peakedProfile_eq_of_mem_Icc hu]
    rcases eq_or_lt_of_le hu.1 with rfl | hgt
    · rw [hη0, cStar_sq]; ring
    · rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · have heq_pi : η Real.pi = q Real.pi := tendsto_nhds_unique
          (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio Real.pi)))
          ((hq_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio Real.pi))).congr'
            (by filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with t ht; exact (hη_ioo t ht).symm))
        rw [heq_pi]; dsimp only [q]; rw [hv₀_val, cStar_sq]; ring
      · rw [hη_ioo u ⟨hgt, hlt⟩]; dsimp only [q]; rw [hv₀_val, cStar_sq]; ring
  ext u; obtain ⟨hmem, z, hz⟩ := toIocMod_symm_Ioc Real.pi_pos u
  set y := toIocMod (by positivity : 0 < 2 * Real.pi) (-Real.pi) u
  have hprof_p := (isPeakedSingleLobeWave_iff.mp isPeakedSingleLobeWave_peakedProfile).1
  rw [hz, hper.zsmul z y, (isSingleLobeProfile_iff.mp hprof_p).1.zsmul z y]
  rcases le_total 0 y with hy0 | hy0
  · exact hagree_icc y ⟨hy0, hmem.2⟩
  · rw [← heven y, ← (isSingleLobeProfile_iff.mp hprof_p).2.1 y]
    exact hagree_icc (-y) ⟨by linarith, by linarith [hmem.1]⟩

end Papers.arxiv_2406_06722
