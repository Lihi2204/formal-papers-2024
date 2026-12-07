module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parsa Moradi, Behrooz Tahmasebi, Mohammad
   Ali Maddah-Ali, "Coded Computing for Resilient Distributed Computing: A Learning-Theoretic
   Framework", arXiv:2406.00300 (v3), https://arxiv.org/abs/2406.00300. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00300.SobolevPrelim

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Composition Bounds, Poincaré Zero-Crossing, and Decoder Generalization Bounds

Formalizes the intermediate analytical bounds in Appendix B and
Appendix B.3: `W^{2, 2}` composition closure and seminorm bounds
(Lemma 3, Eq. 71), symmetric zero-crossing Poincaré inequalities and noiseless residual root
existence (Lemma 4), `L^∞`--`L^2` Sobolev bounds (Lemma 5), and decoder loss bounds (Eq. 44).

## Source correspondence
`neurips_2024.tex` (`arXiv:2406.00300v3`):
* `\label{lem:fou}`, `\label{eq:fou_1}`--`\label{eq:fou_4}`, `\label{eq:optimal_encoder_1}`:
  `compIntervalH2`, `compIntervalH2_deriv2_ae`, `compIntervalH2_deriv1`, `compIntervalH2_eval`,
  `lem2_comp_sobolev`, `encoderPsi`, `encoderPsi_def`, `encoderPsi_nonneg`,
  `strictMonoOn_encoderPsi`, `encoderPsi_mono`, `eq71_comp_deriv2_sq_le`.
* `\label{lem:norm_infty_bound_1}`: `lem4_poincare_zero_crossing_sq`,
  `lem4_poincare_zero_crossing`, `exists_zero_crossing_noiseless_decoder`.
* `\label{lem:norm_infty_bound_2}`, `\label{eq:ldec_step3}`: `lem5_noiseless_decoder_infty`,
  `avg_eval_sq_le_eight_sqrt_of_zero_crossing`, `avg_eval_sq_le_l2_add_four_sqrt`,
  `integral_sqrt_mul_sqrt_le`.
-/

public section
noncomputable section
namespace Papers.arxiv_2406_00300

open MeasureTheory Set SmoothingSpline intervalIntegral
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Composition Closure in `W^{2, 2}` (Lemma 3) and Encoder Penalty Bound (Eq. 71) -/

private lemma vecLpNorm_two_sq_scalar {a b : ℝ} {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo a b))) :
    MeasureTheory.vecLpNorm 2 a b (fun t (_ : Unit) ↦ g t) ^ 2 = ∫ t in Ioo a b, (g t) ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, sq_abs, Finset.univ_unique, Finset.sum_singleton]
    using MeasureTheory.vecLpNorm_rpow_eq_sum_integral (ι := Unit) (p := 2) two_ne_zero
      ENNReal.ofNat_ne_top (g := fun t _ ↦ g t) (fun _ ↦ hg)
private lemma vecLpNorm_two_eq_sqrt_scalar {a b : ℝ} {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo a b))) :
    MeasureTheory.vecLpNorm 2 a b (fun t (_ : Unit) ↦ g t) =
      Real.sqrt (∫ t in Ioo a b, (g t) ^ 2) := by
  rw [← Real.sqrt_sq (MeasureTheory.vecLpNorm_nonneg 2 a b _), vecLpNorm_two_sq_scalar hg]
private lemma vecLpNorm_four_pow_scalar {a b : ℝ} {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo a b))) :
    MeasureTheory.vecLpNorm 4 a b (fun t (_ : Unit) ↦ g t) ^ 4 = ∫ t in Ioo a b, (g t) ^ 4 := by
  have h := MeasureTheory.vecLpNorm_rpow_eq_sum_integral (ι := Unit) (p := 4) (by norm_num)
    ENNReal.ofNat_ne_top (g := fun t _ ↦ g t) (fun _ ↦ hg)
  simp only [ENNReal.toReal_ofNat, Finset.univ_unique, Finset.sum_singleton] at h
  rw [← Real.rpow_natCast _ 4, Nat.cast_ofNat, h]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show |g t| ^ 4 = (|g t| ^ 2) ^ 2 by ring, sq_abs]; ring
private lemma vecLpNorm_two_deriv2_eq {a b : ℝ} (u : IntervalH2 a b ℝ) :
    MeasureTheory.vecLpNorm 2 a b (fun t (_ : Unit) ↦ u.deriv2 t) = ‖u.deriv2‖ := by
  rw [← sq_eq_sq₀ (MeasureTheory.vecLpNorm_nonneg 2 a b _) (norm_nonneg _),
    vecLpNorm_two_sq_scalar ((Lp.aestronglyMeasurable u.deriv2).mono_set Ioo_subset_Ioc_self),
    u.norm_deriv2_sq_eq_integral, integral_Ioc_eq_integral_Ioo]; simp_rw [Real.norm_eq_abs, sq_abs]
private lemma c2_props {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ Continuous (deriv (deriv f)) := by
  obtain ⟨hf_d, _, hdf_c1⟩ := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)
  obtain ⟨hdf_d, _, hddf_c0⟩ := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0 + 1) _ from hdf_c1)
  exact ⟨hf_d, hdf_d, contDiff_zero.mp hddf_c0⟩
private lemma abs_deriv_le_of_lipschitz {f : ℝ → ℝ} {q : ℝ} (hf : Differentiable ℝ f)
    (hlip : ∀ s t : ℝ, |f s - f t| ≤ q * |s - t|) (s : ℝ) : |deriv f s| ≤ q := by
  have hlim := ((hf s).hasDerivAt.tendsto_slope_zero_right).norm; rw [Real.norm_eq_abs] at hlim
  refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos ht]
  exact (mul_le_mul_of_nonneg_left (hlip (s + t) s) (inv_nonneg.mpr ht.le)).trans_eq
    (by rw [add_sub_cancel_left, abs_of_pos ht]; field_simp [ht.ne'])
private lemma comp_deriv2_raw_memLp {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (hf_c2 : ContDiff ℝ 2 f) (u : IntervalH2 a b ℝ) :
    MemLp (fun t ↦ deriv (deriv f) (u.eval t) * (u.deriv1 t) ^ 2 +
      deriv f (u.eval t) * u.deriv2 t) 2 (volume.restrict (Ioc a b)) := by
  obtain ⟨_, hdf_d, hddf_c⟩ := c2_props hf_c2
  have hc1 : ContinuousOn (fun t ↦ deriv (deriv f) (u.eval t) * (u.deriv1 t) ^ 2) (Icc a b) :=
    (hddf_c.comp_continuousOn (u.continuousOn_eval hab)).mul ((u.continuousOn_deriv1 hab).pow 2)
  have hc2 : ContinuousOn (fun t ↦ deriv f (u.eval t)) (Icc a b) :=
    hdf_d.continuous.comp_continuousOn (u.continuousOn_eval hab)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  refine (SmoothingSpline.memLp_of_continuousOn_Icc hc1).add ((Lp.memLp u.deriv2).of_le_mul (c := C)
    (((hc2.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self).mul
      (Lp.aestronglyMeasurable u.deriv2)) ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_))
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC t (Ioc_subset_Icc_self ht)) (norm_nonneg _)

/-- Composition `f ∘ u` in `IntervalH2 a b ℝ` for a `C^2` scalar function `f : ℝ → ℝ`. -/
def compIntervalH2 {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (hf_c2 : ContDiff ℝ 2 f)
    (u : IntervalH2 a b ℝ) : IntervalH2 a b ℝ :=
  ⟨f (u.eval a), deriv f (u.eval a) * u.deriv1 a, (comp_deriv2_raw_memLp hab f hf_c2 u).toLp _⟩
/-- Almost-everywhere chain-rule formula for `(compIntervalH2 hab f hf_c2 u).deriv2` on `(a, b]`. -/
theorem compIntervalH2_deriv2_ae {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (hf_c2 : ContDiff ℝ 2 f)
    (u : IntervalH2 a b ℝ) :
    ((compIntervalH2 hab f hf_c2 u).deriv2 : ℝ → ℝ) =ᵐ[volume.restrict (Ioc a b)]
      fun t ↦ deriv (deriv f) (u.eval t) * (u.deriv1 t) ^ 2 + deriv f (u.eval t) * u.deriv2 t :=
  (comp_deriv2_raw_memLp hab f hf_c2 u).coeFn_toLp
private lemma integral_add_mul_primitive_eq {a x : ℝ} {φ ψ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioc a x) volume) (hψ : IntegrableOn ψ (Ioc a x) volume) :
    (∫ t in Ioc a x, (φ t * (∫ s in Ioc a t, ψ s) + (∫ s in Ioc a t, φ s) * ψ t)) =
      (∫ t in Ioc a x, φ t) * (∫ s in Ioc a x, ψ s) := by
  let μ : Measure ℝ := volume.restrict (Ioc a x)
  have _ : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let F : ℝ × ℝ → ℝ := fun p ↦ φ p.1 * ψ p.2
  have hF : Integrable F (μ.prod μ) := Integrable.mul_prod hφ hψ
  let T₁ : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}; let T₂ : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hT₁ : MeasurableSet T₁ := measurableSet_le measurable_snd measurable_fst
  have hT₂ : MeasurableSet T₂ := measurableSet_lt measurable_fst measurable_snd
  have hpart : ∀ p, T₁.indicator F p + T₂.indicator F p = F p := fun p ↦ by
    by_cases hp : p.2 ≤ p.1 <;> simp [T₁, T₂, hp, not_lt.mpr, lt_of_not_ge]
  have hI1_ae : (fun t ↦ ∫ s, T₁.indicator F (t, s) ∂μ) =ᵐ[μ]
      fun t ↦ φ t * ∫ s in Ioc a t, ψ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hind : (fun s ↦ T₁.indicator F (t, s)) = (Iic t).indicator (fun s ↦ φ t * ψ s) := by
      ext s; simp [T₁, F, Set.indicator_apply]
    rw [hind, MeasureTheory.integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, show Iic t ∩ Ioc a x = Ioc a t from Set.ext
        fun s ↦ ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ht.2⟩⟩,
      MeasureTheory.integral_const_mul]
  have hI2_ae : (fun t ↦ ∫ s, T₂.indicator F (s, t) ∂μ) =ᵐ[μ]
      fun t ↦ (∫ s in Ioc a t, φ s) * ψ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hind : (fun s ↦ T₂.indicator F (s, t)) = (Iio t).indicator (fun s ↦ φ s * ψ t) := by
      ext s; simp [T₂, F, Set.indicator_apply]
    rw [hind, MeasureTheory.integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, show Iio t ∩ Ioc a x = Ioo a t from Set.ext
        fun s ↦ ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, (h2.trans_le ht.2).le⟩⟩,
      MeasureTheory.integral_mul_const, ← integral_Ioc_eq_integral_Ioo]
  rw [show ∫ t, (φ t * (∫ s in Ioc a t, ψ s) + (∫ s in Ioc a t, φ s) * ψ t) ∂μ =
      (∫ p, T₁.indicator F p ∂(μ.prod μ)) + (∫ p, T₂.indicator F p ∂(μ.prod μ)) by
    rw [integral_prod _ (hF.indicator hT₁), integral_prod_symm _ (hF.indicator hT₂),
      ← integral_add (hF.indicator hT₁).integral_prod_left (hF.indicator hT₂).integral_prod_right]
    exact MeasureTheory.integral_congr_ae (hI1_ae.add hI2_ae).symm,
    ← integral_add (hF.indicator hT₁) (hF.indicator hT₂)]
  simp_rw [hpart]; exact integral_prod_mul φ ψ
/-- First-derivative chain rule on `[a, b]` for `compIntervalH2`. -/
theorem compIntervalH2_deriv1 {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (hf_c2 : ContDiff ℝ 2 f)
    (u : IntervalH2 a b ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    (compIntervalH2 hab f hf_c2 u).deriv1 t = deriv f (u.eval t) * u.deriv1 t := by
  obtain ⟨_, hdf_d, hddf_c⟩ := c2_props hf_c2
  let g1 : ℝ → ℝ := fun s ↦ deriv f (u.eval s)
  let g1' : ℝ → ℝ := fun s ↦ deriv (deriv f) (u.eval s) * u.deriv1 s
  have hg1_c : ContinuousOn g1 (Icc a b) :=
    hdf_d.continuous.comp_continuousOn (u.continuousOn_eval hab)
  have hg1'_c : ContinuousOn g1' (Icc a b) :=
    (hddf_c.comp_continuousOn (u.continuousOn_eval hab)).mul (u.continuousOn_deriv1 hab)
  have hg1_ftc : ∀ s ∈ Icc a b, ∫ r in Ioc a s, g1' r = g1 s - g1 a := fun s hs ↦ by
    rw [← intervalIntegral.integral_of_le hs.1]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hg1_c.mono (Icc_subset_Icc_right hs.2))
      (fun r hr ↦ (hdf_d (u.eval r)).hasDerivAt.comp r
        (u.hasDerivAt_eval hab ⟨hr.1, hr.2.trans_le hs.2⟩))
      ((hg1'_c.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
  have hg2_ftc : ∀ s ∈ Icc a b, ∫ r in Ioc a s, u.deriv2 r = u.deriv1 s - u.deriv1 a := fun s hs ↦
    by rw [← intervalIntegral.integral_of_le hs.1, u.deriv1_def s, u.deriv1_left,
         add_sub_cancel_left]
  rw [IntervalH2.deriv1_def, intervalIntegral.integral_of_le ht.1]
  have hae : ((compIntervalH2 hab f hf_c2 u).deriv2 : ℝ → ℝ) =ᵐ[volume.restrict (Ioc a t)]
      fun s ↦ (g1' s * u.deriv1 a + g1 a * u.deriv2 s) +
        (g1' s * (∫ r in Ioc a s, u.deriv2 r) + (∫ r in Ioc a s, g1' r) * u.deriv2 s) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2)
      (compIntervalH2_deriv2_ae hab f hf_c2 u), ae_restrict_mem measurableSet_Ioc] with s hs hmem
    rw [hs, hg1_ftc s ⟨hmem.1.le, hmem.2.trans ht.2⟩, hg2_ftc s ⟨hmem.1.le, hmem.2.trans ht.2⟩]
    dsimp only [g1, g1']; ring
  have hint_g1' : IntegrableOn g1' (Ioc a t) volume :=
    ((hg1'_c.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hint_g2' : IntegrableOn u.deriv2 (Ioc a t) volume :=
    u.integrableOn_deriv2.mono_set (Ioc_subset_Ioc_right ht.2)
  have hint_lin : IntegrableOn (fun s ↦ g1' s * u.deriv1 a + g1 a * u.deriv2 s) (Ioc a t) volume :=
    (hint_g1'.mul_const _).add (hint_g2'.const_mul _)
  have hcomp_int := (compIntervalH2 hab f hf_c2 u).integrableOn_deriv2.mono_set
    (Ioc_subset_Ioc_right ht.2)
  have hint_quad : IntegrableOn
      (fun s ↦ g1' s * (∫ r in Ioc a s, u.deriv2 r) + (∫ r in Ioc a s, g1' r) * u.deriv2 s)
      (Ioc a t) volume := IntegrableOn.congr_fun ((hcomp_int.congr hae).sub hint_lin)
    (fun s _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioc
  rw [MeasureTheory.integral_congr_ae hae, integral_add hint_lin hint_quad,
    integral_add (hint_g1'.mul_const _) (hint_g2'.const_mul _), MeasureTheory.integral_mul_const,
    MeasureTheory.integral_const_mul, integral_add_mul_primitive_eq hint_g1' hint_g2',
    hg1_ftc t ht, hg2_ftc t ht]
  change deriv f (u.eval a) * u.deriv1 a + _ = deriv f (u.eval t) * u.deriv1 t
  dsimp only [g1]; ring

/-- Pointwise evaluation formula on `[a, b]` for `compIntervalH2`. -/
theorem compIntervalH2_eval {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (hf_c2 : ContDiff ℝ 2 f)
    (u : IntervalH2 a b ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    (compIntervalH2 hab f hf_c2 u).eval t = f (u.eval t) := by
  obtain ⟨hf_d, hdf_d, _⟩ := c2_props hf_c2; rw [IntervalH2.eval_def]
  have hcongr : ∫ r in a..t, (compIntervalH2 hab f hf_c2 u).deriv1 r =
      ∫ r in a..t, deriv f (u.eval r) * u.deriv1 r :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le ht.1] at hr; exact compIntervalH2_deriv1 hab f hf_c2 u ⟨hr.1, hr.2.trans ht.2⟩
  have hftc : ∫ r in a..t, deriv f (u.eval r) * u.deriv1 r = f (u.eval t) - f (u.eval a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((hf_d.continuous.comp_continuousOn (u.continuousOn_eval hab)).mono
        (Icc_subset_Icc_right ht.2))
      (fun r hr ↦ (hf_d (u.eval r)).hasDerivAt.comp r
        (u.hasDerivAt_eval hab ⟨hr.1, hr.2.trans_le ht.2⟩))
      ((((hdf_d.continuous.comp_continuousOn (u.continuousOn_eval hab)).mul
        (u.continuousOn_deriv1 hab)).mono
          (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
  change f (u.eval a) + _ = f (u.eval t); rw [hcongr, hftc, add_sub_cancel]

/-- **Lemma 3: `W^{2, 2}` composition closure and seminorm bounds.** -/
theorem lem2_comp_sobolev {a b q ν : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf_c2 : ContDiff ℝ 2 f)
    (hlip : ∀ s t : ℝ, |f s - f t| ≤ q * |s - t|) (hν : ∀ s : ℝ, |deriv (deriv f) s| ≤ ν)
    (u : IntervalH2 a b ℝ) :
    let fu := compIntervalH2 hab.le f hf_c2 u
    let ℓ := min 1 (b - a)
    (∀ t ∈ Icc a b, fu.eval t = f (u.eval t)) ∧
      (∫ t in Ioo a b, (fu.eval t - f 0) ^ 2) ≤ q ^ 2 * (∫ t in Ioo a b, (u.eval t) ^ 2) ∧
      (∫ t in Ioo a b, (fu.deriv1 t) ^ 2) ≤ q ^ 2 * (∫ t in Ioo a b, (u.deriv1 t) ^ 2) ∧
      ‖fu.deriv2‖ ^ 2 ≤ (q ^ 2 + ν ^ 2) * (‖u.deriv2‖ ^ 2 + ∫ t in Ioo a b, (u.deriv1 t) ^ 4) ∧
      ‖fu.deriv2‖ ^ 2 ≤ (q ^ 2 + ν ^ 2) * (‖u.deriv2‖ ^ 2 +
        (ℓ ^ (-(1 / 4 : ℝ)) * MeasureTheory.vecLpNorm 2 a b (fun t (_ : Unit) ↦ u.deriv1 t) +
          ℓ ^ (3 / 4 : ℝ) * ‖u.deriv2‖) ^ 4) := by
  dsimp only; set fu := compIntervalH2 hab.le f hf_c2 u; set ℓ := min 1 (b - a)
  obtain ⟨hf_d, _, _⟩ := c2_props hf_c2
  have hdf_le : ∀ s, |deriv f s| ≤ q := abs_deriv_le_of_lipschitz hf_d hlip
  have hsq_le : ∀ {x y : ℝ}, |x| ≤ y → x ^ 2 ≤ y ^ 2 := fun h ↦ by
    rw [← sq_abs _]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hb0 : (∫ t in Ioo a b, (fu.eval t - f 0) ^ 2) ≤ q ^ 2 * ∫ t in Ioo a b, (u.eval t) ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on ((((fu.continuousOn_eval hab.le).sub continuousOn_const).pow
        2).integrableOn_Icc (μ := volume) |>.mono_set Ioo_subset_Icc_self)
      ((((u.continuousOn_eval hab.le).pow 2).integrableOn_Icc (μ := volume) |>.mono_set
        Ioo_subset_Icc_self).const_mul _) measurableSet_Ioo fun t ht ↦ ?_
    rw [compIntervalH2_eval hab.le f hf_c2 u (Ioo_subset_Icc_self ht)]
    exact (hsq_le (by simpa using hlip (u.eval t) 0)).trans_eq (by rw [mul_pow, sq_abs])
  have hb1 : (∫ t in Ioo a b, (fu.deriv1 t) ^ 2) ≤ q ^ 2 * ∫ t in Ioo a b, (u.deriv1 t) ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on (((fu.continuousOn_deriv1 hab.le).pow 2).integrableOn_Icc
        (μ := volume) |>.mono_set Ioo_subset_Icc_self)
      ((((u.continuousOn_deriv1 hab.le).pow 2).integrableOn_Icc (μ := volume) |>.mono_set
        Ioo_subset_Icc_self).const_mul _) measurableSet_Ioo fun t ht ↦ ?_
    rw [compIntervalH2_deriv1 hab.le f hf_c2 u (Ioo_subset_Icc_self ht), mul_pow]
    exact mul_le_mul_of_nonneg_right (hsq_le (hdf_le (u.eval t))) (sq_nonneg _)
  have hb2 : ‖fu.deriv2‖ ^ 2 ≤
      (q ^ 2 + ν ^ 2) * (‖u.deriv2‖ ^ 2 + ∫ t in Ioo a b, (u.deriv1 t) ^ 4) := by
    rw [fu.norm_deriv2_sq_eq_integral]
    have hae_le : (fun t ↦ ‖fu.deriv2 t‖ ^ 2) ≤ᵐ[volume.restrict (Ioc a b)]
        fun t ↦ (q ^ 2 + ν ^ 2) * (‖u.deriv2 t‖ ^ 2 + (u.deriv1 t) ^ 4) := by
      filter_upwards [compIntervalH2_deriv2_ae hab.le f hf_c2 u] with t ht
      rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, ht]
      set d1 := deriv f (u.eval t); set d2 := deriv (deriv f) (u.eval t)
      have hcs : (d2 * (u.deriv1 t) ^ 2 + d1 * u.deriv2 t) ^ 2 ≤
          (d1 ^ 2 + d2 ^ 2) * ((u.deriv2 t) ^ 2 + (u.deriv1 t) ^ 4) := by
        nlinarith [sq_nonneg (d1 * (u.deriv1 t) ^ 2 - d2 * u.deriv2 t)]
      exact hcs.trans (mul_le_mul_of_nonneg_right
        (add_le_add (hsq_le (hdf_le _)) (hsq_le (hν _))) (by positivity))
    have hu2_int : IntegrableOn (fun t ↦ ‖u.deriv2 t‖ ^ 2) (Ioc a b) volume :=
      (Lp.memLp u.deriv2).integrable_norm_pow two_ne_zero
    have hu1_4_ioc : IntegrableOn (fun t ↦ (u.deriv1 t) ^ 4) (Ioc a b) volume :=
      ((u.continuousOn_deriv1 hab.le).pow 4).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine (integral_mono_ae ((Lp.memLp fu.deriv2).integrable_norm_pow two_ne_zero)
      ((hu2_int.add hu1_4_ioc).const_mul _) hae_le).trans_eq ?_
    dsimp only [Pi.add_apply]; rw [MeasureTheory.integral_const_mul, integral_add hu2_int hu1_4_ioc,
      ← u.norm_deriv2_sq_eq_integral, integral_Ioc_eq_integral_Ioo]
  have hb3 : ∫ t in Ioo a b, (u.deriv1 t) ^ 4 ≤
      (ℓ ^ (-(1 / 4 : ℝ)) * MeasureTheory.vecLpNorm 2 a b (fun t (_ : Unit) ↦ u.deriv1 t) +
        ℓ ^ (3 / 4 : ℝ) * ‖u.deriv2‖) ^ 4 := by
    have hac1 := (isIntervalACOn_scalar_intervalH2 hab.le u).2
    have hinterp := thm5_leoni_interp (p := 2) (q := 2) (r := 4) one_le_two one_le_two (by norm_num)
      (lt_min zero_lt_one (sub_pos.mpr hab)) (min_le_right 1 (b - a)) hac1 fun _ ↦
        ne_top_of_le_ne_top (Lp.memLp u.deriv2).eLpNorm_ne_top
          (eLpNorm_mono_measure _ (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl))
    rw [show (1 / (4 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = -(1 / 4 : ℝ) by norm_num,
      show (1 - 1 / (2 : ℝ≥0∞).toReal + 1 / (4 : ℝ≥0∞).toReal) = (3 / 4 : ℝ) by norm_num,
      vecLpNorm_two_deriv2_eq u] at hinterp
    rw [← vecLpNorm_four_pow_scalar (hac1.memLp 2 ()).aestronglyMeasurable]
    exact pow_le_pow_left₀ (MeasureTheory.vecLpNorm_nonneg 4 a b _) hinterp 4
  exact ⟨fun t ht ↦ compIntervalH2_eval hab.le f hf_c2 u ht, hb0, hb1, hb2,
    hb2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))⟩

/-- Convex quadratic encoder penalty function `ψ(t) = 73 t + 4 · 73^2 t^2`. -/
def encoderPsi (t : ℝ) : ℝ := 73 * t + 4 * 73 ^ 2 * t ^ 2
/-- Definitional unfolding of `encoderPsi`. -/
theorem encoderPsi_def (t : ℝ) : encoderPsi t = 73 * t + 4 * 73 ^ 2 * t ^ 2 := by rfl
/-- Nonnegativity of `encoderPsi t` for `0 ≤ t`. -/
theorem encoderPsi_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ encoderPsi t := by
  rw [encoderPsi_def]; positivity
/-- Strict monotonicity of `encoderPsi` on `[0, ∞)`. -/
theorem strictMonoOn_encoderPsi : StrictMonoOn encoderPsi (Ici 0) := fun s (hs : 0 ≤ s) t _ hst ↦ by
  rw [encoderPsi_def, encoderPsi_def]; nlinarith [show s ^ 2 < t ^ 2 by nlinarith]
/-- Monotonicity of `encoderPsi` on `[0, ∞)`. -/
theorem encoderPsi_mono : MonotoneOn encoderPsi (Ici 0) := strictMonoOn_encoderPsi.monotoneOn

/-- **Eq. (71):
`‖(f ∘ u)''‖_{L^2(-1, 1)}^2 ≤ (q^2 + ν^2) ψ(‖u‖^2)`.** -/
theorem eq71_comp_deriv2_sq_le {f : ℝ → ℝ} {q ν : ℝ} (hf_c2 : ContDiff ℝ 2 f)
    (hlip : ∀ s t : ℝ, |f s - f t| ≤ q * |s - t|) (hν : ∀ s : ℝ, |deriv (deriv f) s| ≤ ν)
    (u : IntervalH2 (-1) 1 ℝ) :
    ‖(compIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1) f hf_c2 u).deriv2‖ ^ 2 ≤
      (q ^ 2 + ν ^ 2) * encoderPsi (‖u‖ ^ 2) := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have h2 := (lem2_comp_sobolev hab hf_c2 hlip hν u).2.2.2.2
  rw [show min (1 : ℝ) (1 - (-1)) = 1 by norm_num, Real.one_rpow, Real.one_rpow, one_mul,
    one_mul] at h2
  set D1 := MeasureTheory.vecLpNorm 2 (-1) 1 (fun t (_ : Unit) ↦ u.deriv1 t)
  have hD1_sq : D1 ^ 2 = ∫ t in Ioc (-1 : ℝ) 1, ‖u.deriv1 t‖ ^ 2 := by
    rw [vecLpNorm_two_sq_scalar
      (((isIntervalACOn_scalar_intervalH2 hab.le u).2.memLp 2 ()).aestronglyMeasurable),
      integral_Ioc_eq_integral_Ioo]; simp_rw [Real.norm_eq_abs, sq_abs]
  have hpow4 : (D1 + ‖u.deriv2‖) ^ 4 ≤ 4 * (D1 ^ 2 + ‖u.deriv2‖ ^ 2) ^ 2 := by
    have hsq2 : (D1 + ‖u.deriv2‖) ^ 2 ≤ 2 * (D1 ^ 2 + ‖u.deriv2‖ ^ 2) := by
      nlinarith [sq_nonneg (D1 - ‖u.deriv2‖)]
    exact ((by ring : (D1 + ‖u.deriv2‖) ^ 4 = ((D1 + ‖u.deriv2‖) ^ 2) ^ 2) ▸
      pow_le_pow_left₀ (sq_nonneg _) hsq2 2).trans_eq (by ring)
  have hI0_nn : 0 ≤ ∫ t in Ioc (-1 : ℝ) 1, ‖u.eval t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  have hle_sob2 : D1 ^ 2 + ‖u.deriv2‖ ^ 2 ≤ u.sobolevH2Norm ^ 2 := by linarith [u.sobolevH2Norm_sq]
  have h73 : u.sobolevH2Norm ^ 2 ≤ 73 * ‖u‖ ^ 2 := (cor4_norm_equiv_unit u).2
  have hpsi : ‖u.deriv2‖ ^ 2 + (D1 + ‖u.deriv2‖) ^ 4 ≤ encoderPsi (‖u‖ ^ 2) := by
    rw [encoderPsi_def]; linarith [sq_nonneg D1, pow_le_pow_left₀ (by positivity) hle_sob2 2,
      pow_le_pow_left₀ (sq_nonneg u.sobolevH2Norm) h73 2]
  exact h2.trans (mul_le_mul_of_nonneg_left hpsi (by positivity))
/-! ### 2. Zero-Crossing Poincaré Inequality and Noiseless Residual Root (Lemma 4) -/
private lemma intervalIntegral_sq_le_mul_setIntegral {a b u v : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    (∫ s in u..v, g s) ^ 2 ≤ |v - u| * ∫ s in Ioo a b, (g s) ^ 2 := by
  wlog huv : u ≤ v generalizing u v
  · rw [intervalIntegral.integral_symm, neg_sq, abs_sub_comm]; exact this hv hu (le_of_not_ge huv)
  rw [abs_of_nonneg (sub_nonneg.mpr huv)]
  have hg_uv : ContinuousOn g (Icc u v) := hg.mono (Icc_subset_Icc hu.1 hv.2)
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · set L : ℝ := v - u; have hL : 0 < L := sub_pos.mpr hlt; set A : ℝ := ∫ s in u..v, g s
    have hdisc : 0 ≤ ∫ s in u..v, (g s - A / L) ^ 2 :=
      intervalIntegral.integral_nonneg huv fun _ _ ↦ sq_nonneg _
    have hi_sq : IntervalIntegrable (fun s ↦ (g s) ^ 2) volume u v :=
      (hg_uv.pow 2).intervalIntegrable_of_Icc huv
    have hi_lin : IntervalIntegrable (fun s ↦ (2 * A / L) * g s) volume u v :=
      (hg_uv.intervalIntegrable_of_Icc huv).const_mul (2 * A / L)
    rw [show (fun s ↦ (g s - A / L) ^ 2) = fun s ↦ ((g s) ^ 2 - (2 * A / L) * g s) + (A / L) ^ 2
        by ext s; ring,
      intervalIntegral.integral_add (hi_sq.sub hi_lin) intervalIntegrable_const,
      intervalIntegral.integral_sub hi_sq hi_lin, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hdisc
    have hA_le : A ^ 2 ≤ L * ∫ s in u..v, (g s) ^ 2 := by
      linarith [mul_nonneg hL.le hdisc,
        (by change L * ((∫ s in u..v, (g s) ^ 2) - 2 * A / L * A + L * (A / L) ^ 2) = _
            field_simp [hL.ne']; ring :
          L * ((∫ s in u..v, (g s) ^ 2) - 2 * A / L * A + (v - u) * (A / L) ^ 2) =
            L * (∫ s in u..v, (g s) ^ 2) - A ^ 2)]
    have hmono : ∫ s in u..v, (g s) ^ 2 ≤ ∫ s in Ioo a b, (g s) ^ 2 := by
      rw [intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_set
        (((hg.pow 2).integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self)
        (ae_of_all _ fun _ ↦ sq_nonneg _) (Filter.Eventually.of_forall (Ioo_subset_Ioo hu.1 hv.2))
    exact hA_le.trans (mul_le_mul_of_nonneg_left hmono hL.le)

/-- **Lemma 4, squared-integral form: symmetric zero-crossing
Poincaré inequality on `(-a, a)`.** -/
theorem lem4_poincare_zero_crossing_sq {a : ℝ} (ha : 0 < a) (h : IntervalH2 (-a) a ℝ)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-a) a) (hzero : h.eval x₀ = 0) :
    (∫ t in Ioo (-a) a, (h.eval t) ^ 2) ≤
        (x₀ ^ 2 + a ^ 2) * (∫ t in Ioo (-a) a, (h.deriv1 t) ^ 2) ∧
      (x₀ ^ 2 + a ^ 2) * (∫ t in Ioo (-a) a, (h.deriv1 t) ^ 2) ≤
        2 * a ^ 2 * (∫ t in Ioo (-a) a, (h.deriv1 t) ^ 2) := by
  have hab : -a ≤ a := by linarith
  have hac := MeasureTheory.isIntervalACOn_iff.mp (isIntervalACOn_scalar_intervalH2 hab h).1 ()
  set I1 : ℝ := ∫ t in Ioo (-a) a, (h.deriv1 t) ^ 2
  have hI1_nn : 0 ≤ I1 := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hpt : ∀ x ∈ Icc (-a) a, (h.eval x) ^ 2 ≤ |x - x₀| * I1 := fun x hx ↦ by
    have hftc := hac.2.2 x₀ hx₀ x hx; rw [hzero, sub_zero] at hftc; rw [hftc]
    exact intervalIntegral_sq_le_mul_setIntegral (h.continuousOn_deriv1 hab) hx₀ hx
  have hcont_abs : ContinuousOn (fun x ↦ |x - x₀|) (Icc (-a) a) :=
    (continuous_id.sub continuous_const).abs.continuousOn
  have hle_int : (∫ x in Ioo (-a) a, (h.eval x) ^ 2) ≤ (∫ x in (-a)..a, |x - x₀|) * I1 :=
    (setIntegral_mono_on ((((h.continuousOn_eval hab).pow 2).integrableOn_Icc
        (μ := volume)).mono_set Ioo_subset_Icc_self)
      (((hcont_abs.mul continuousOn_const).integrableOn_Icc (μ := volume)).mono_set
        Ioo_subset_Icc_self) measurableSet_Ioo fun x hx ↦ hpt x (Ioo_subset_Icc_self hx)).trans_eq
      (by dsimp only [Pi.mul_apply]; rw [← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_mul_const])
  have hlin : ∀ {u v : ℝ} (huv : u ≤ v) (s : ℝ),
      ∫ x in u..v, s * (x - x₀) = s * ((v - x₀) * (v - x₀)) / 2 - s * ((u - x₀) * (u - x₀)) / 2 :=
    fun huv s ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
      (f := fun x ↦ s * ((x - x₀) * (x - x₀)) / 2) (f' := fun x ↦ s * (x - x₀))
      ((continuous_const.mul ((continuous_id'.sub continuous_const).mul
        (continuous_id'.sub continuous_const))).div_const 2).continuousOn
      (fun x _ ↦ ((((hasDerivAt_id' x).sub (hasDerivAt_const x x₀)).mul
        ((hasDerivAt_id' x).sub (hasDerivAt_const x x₀))).const_mul s |>.div_const 2).congr_deriv
          (by dsimp; ring))
      ((continuous_const.mul (continuous_id'.sub
        continuous_const)).continuousOn.intervalIntegrable_of_Icc huv)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hcont_abs.mono (Icc_subset_Icc_right hx₀.2)).intervalIntegrable_of_Icc hx₀.1)
      ((hcont_abs.mono (Icc_subset_Icc_left hx₀.1)).intervalIntegrable_of_Icc hx₀.2),
    intervalIntegral.integral_congr (a := -a) (b := x₀) (g := fun x ↦ (-1 : ℝ) * (x - x₀))
      (fun x hx ↦ by rw [uIcc_of_le hx₀.1] at hx; rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]; ring),
    intervalIntegral.integral_congr (a := x₀) (b := a) (g := fun x ↦ (1 : ℝ) * (x - x₀))
      (fun x hx ↦ by rw [uIcc_of_le hx₀.2] at hx; rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; ring),
    hlin hx₀.1 (-1), hlin hx₀.2 1,
    show (-1 : ℝ) * ((x₀ - x₀) * (x₀ - x₀)) / 2 - (-1) * ((-a - x₀) * (-a - x₀)) / 2 +
      (1 * ((a - x₀) * (a - x₀)) / 2 - 1 * ((x₀ - x₀) * (x₀ - x₀)) / 2) = x₀ ^ 2 + a ^ 2 by ring]
    at hle_int
  exact ⟨hle_int, mul_le_mul_of_nonneg_right (by nlinarith [hx₀.1, hx₀.2]) hI1_nn⟩
/-- **Lemma 4: `L^2` Poincaré inequality on `(-a, a)` at a zero
crossing `x₀ ∈ [-a, a]`.** -/
theorem lem4_poincare_zero_crossing {a : ℝ} (ha : 0 < a) (h : IntervalH2 (-a) a ℝ)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-a) a) (hzero : h.eval x₀ = 0) :
    MeasureTheory.vecLpNorm 2 (-a) a (fun t (_ : Unit) ↦ h.eval t) ≤
        Real.sqrt (x₀ ^ 2 + a ^ 2) *
          MeasureTheory.vecLpNorm 2 (-a) a (fun t (_ : Unit) ↦ h.deriv1 t) ∧
      Real.sqrt (x₀ ^ 2 + a ^ 2) *
          MeasureTheory.vecLpNorm 2 (-a) a (fun t (_ : Unit) ↦ h.deriv1 t) ≤
        Real.sqrt 2 * a * MeasureTheory.vecLpNorm 2 (-a) a (fun t (_ : Unit) ↦ h.deriv1 t) := by
  obtain ⟨h1, _⟩ := lem4_poincare_zero_crossing_sq ha h hx₀ hzero
  obtain ⟨hac0, hac1⟩ := isIntervalACOn_scalar_intervalH2 (by linarith : -a ≤ a) h
  rw [vecLpNorm_two_eq_sqrt_scalar (hac0.memLp 2 ()).aestronglyMeasurable,
    vecLpNorm_two_eq_sqrt_scalar (hac1.memLp 2 ()).aestronglyMeasurable]
  refine ⟨(Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_mul (by positivity) _),
    mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)⟩
  exact (Real.sqrt_le_sqrt (by nlinarith [hx₀.1, hx₀.2] : x₀ ^ 2 + a ^ 2 ≤ 2 * a ^ 2)).trans_eq
    (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq ha.le])
/-- **Existence of an interior zero-crossing for the noiseless smoothing-spline residual**
(`\label{lem:norm_infty_bound_1}`, second part of proof). -/
theorem exists_zero_crossing_noiseless_decoder {N : ℕ} (β : Fin N → ℝ) (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) (A : Finset (Fin N)) (hA : 2 ≤ A.card)
    {lam_d : ℝ} (hlam : 0 < lam_d) (g : IntervalH2 (-1) 1 ℝ) :
    let u_dec := optimalDecoder β hβ hβ_mem A hA hlam (fun r ↦ g.eval (subKnots β A r))
    ∃ x₀ ∈ Ioo (-1 : ℝ) 1, (u_dec - g).eval x₀ = 0 := by
  dsimp only; set u_dec := optimalDecoder β hβ hβ_mem A hA hlam (fun r ↦ g.eval (subKnots β A r))
  set h := u_dec - g; by_contra hno; push Not at hno
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have hA_pos : 0 < A.card := by omega
  obtain ⟨v₀, _, hv₀_min⟩ := A.exists_min_image (fun v ↦ |h.eval (β v)|) (Finset.card_pos.mp hA_pos)
  set c : ℝ := h.eval (β v₀); have hc_sq : 0 < c ^ 2 := sq_pos_of_ne_zero (hno (β v₀) (hβ_mem v₀))
  have hsame_sign : ∀ v ∈ A, 0 ≤ c * h.eval (β v) := fun v _ ↦ by
    by_contra hneg; push Not at hneg
    have hu_sub : uIcc (β v₀) (β v) ⊆ Ioo (-1 : ℝ) 1 := fun x hx ↦
      ⟨lt_of_lt_of_le (lt_min (hβ_mem v₀).1 (hβ_mem v).1) hx.1,
       lt_of_le_of_lt hx.2 (max_lt (hβ_mem v₀).2 (hβ_mem v).2)⟩
    have h0_mem : (0 : ℝ) ∈ uIcc (h.eval (β v₀)) (h.eval (β v)) :=
      (mul_neg_iff.mp hneg).elim (fun ⟨h1, h2⟩ ↦ mem_uIcc.mpr (Or.inr ⟨h2.le, h1.le⟩))
        (fun ⟨h1, h2⟩ ↦ mem_uIcc.mpr (Or.inl ⟨h1.le, h2.le⟩))
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_uIcc
      ((h.continuousOn_eval hab).mono (hu_sub.trans Ioo_subset_Icc_self)) h0_mem
    exact hno x₀ (hu_sub hx₀_mem) hx₀_eq
  set u_bar : IntervalH2 (-1) 1 ℝ := u_dec - IntervalH2.affine (-1) 1 c 0
  have hpt_sq : ∀ v ∈ A, (u_bar.eval (β v) - g.eval (β v)) ^ 2 ≤ (h.eval (β v)) ^ 2 - c ^ 2 :=
    fun v hvA ↦ by
      have hm : β v ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self (hβ_mem v)
      have hev_b : u_bar.eval (β v) = u_dec.eval (β v) - c := by
        rw [IntervalH2.eval_sub hab _ _ hm, IntervalH2.affine_eval _ _ hm, smul_zero, add_zero]
      rw [hev_b, show u_dec.eval (β v) - c - g.eval (β v) = h.eval (β v) - c by
        linarith [IntervalH2.eval_sub hab u_dec g hm]]
      have hcy : c ^ 2 ≤ c * h.eval (β v) := by
        rw [← sq_abs c, sq, ← abs_of_nonneg (hsame_sign v hvA), abs_mul]
        exact mul_le_mul_of_nonneg_left (hv₀_min v hvA) (abs_nonneg c)
      nlinarith
  have hsum_lt : (∑ v ∈ A, (u_bar.eval (β v) - g.eval (β v)) ^ 2) <
      ∑ v ∈ A, (u_dec.eval (β v) - g.eval (β v)) ^ 2 := by
    have hle := (Finset.sum_le_sum hpt_sq).trans_eq (Finset.sum_sub_distrib _ _)
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hsum_eq : (∑ v ∈ A, (h.eval (β v)) ^ 2) = ∑ v ∈ A, (u_dec.eval (β v) - g.eval (β v)) ^ 2 :=
      Finset.sum_congr rfl fun v _ ↦ by
        rw [IntervalH2.eval_sub hab u_dec g (Ioo_subset_Icc_self (hβ_mem v))]
    nlinarith [(Nat.cast_pos.mpr hA_pos : (0 : ℝ) < (A.card : ℝ))]
  have hd2_eq : u_bar.deriv2 = u_dec.deriv2 := by
    rw [IntervalH2.sub_deriv2, IntervalH2.affine_deriv2, sub_zero]
  have hmin := isMinOn_iff.mp
    (isMinOn_optimalDecoder β hβ hβ_mem A hA hlam (fun v ↦ g.eval (β v))) u_bar (Set.mem_univ _)
  rw [(by ext r; simp : (fun r ↦ g.eval (β (A.orderEmbOfFin rfl r))) =
      fun r ↦ g.eval (subKnots β A r)),
    show optimalDecoder β hβ hβ_mem A hA hlam (fun r ↦ g.eval (subKnots β A r)) = u_dec from rfl,
    decoderObjective_def, decoderObjective_def, hd2_eq] at hmin
  linarith [mul_lt_mul_of_pos_left hsum_lt (div_pos zero_lt_one (Nat.cast_pos.mpr hA_pos))]
/-! ### 3. `L^∞` Residual Bounds (Lemma 5) and Decoder Generalization Loss Bounds (Eq. 44) -/
private lemma abs_le_vecLpNorm_top_of_continuousOn {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hm : AEStronglyMeasurable g (volume.restrict (Ioo a b)))
    (hfin : eLpNorm g ⊤ (volume.restrict (Ioo a b)) ≠ ⊤) {t : ℝ} (ht : t ∈ Icc a b) :
    |g t| ≤ MeasureTheory.vecLpNorm ⊤ a b (fun s (_ : Unit) ↦ g s) := by
  rw [MeasureTheory.vecLpNorm_unique ⊤ a b g]; by_contra hgt; push Not at hgt
  have hε : 0 < (|g t| - (eLpNorm g ⊤ (volume.restrict (Ioo a b))).toReal) / 2 := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hg t ht).norm _ hε
  have huv : max a (t - δ / 2) < min b (t + δ / 2) :=
    lt_min (max_lt hab (by linarith [ht.2])) (max_lt (by linarith [ht.1]) (by linarith))
  have hae : ∀ᵐ s ∂volume.restrict (Ioo a b),
      |g s| ≤ (eLpNorm g ⊤ (volume.restrict (Ioo a b))).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume.restrict (Ioo a b))] with s hs
    rw [← eLpNorm_exponent_top hm] at hs
    simpa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono hfin hs
  have hsub_null : Ioo (max a (t - δ / 2)) (min b (t + δ / 2)) ⊆
      {s | ¬ |g s| ≤ (eLpNorm g ⊤ (volume.restrict (Ioo a b))).toReal} := fun s hs _ ↦ by
    have hs_ab : s ∈ Ioo a b := ⟨(le_max_left a _).trans_lt hs.1, hs.2.trans_le (min_le_left b _)⟩
    have hdist_g := hδ (Ioo_subset_Icc_self hs_ab) (by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(le_max_right a (t - δ / 2)).trans_lt hs.1],
        by linarith [hs.2.trans_le (min_le_right b (t + δ / 2))]⟩)
    rw [Real.dist_eq, Real.norm_eq_abs, Real.norm_eq_abs] at hdist_g
    linarith [(abs_lt.mp hdist_g).1]
  have hmeas_zero := measure_mono_null hsub_null (ae_iff.mp hae)
  rw [Measure.restrict_apply measurableSet_Ioo,
    inter_eq_self_of_subset_left (Ioo_subset_Ioo (le_max_left a _) (min_le_left b _)),
    Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hmeas_zero; linarith

/-- **Lemma 5: `L^∞`--`L^2` Sobolev bounds on `(-1, 1)`.** -/
theorem lem5_noiseless_decoder_infty (h : IntervalH2 (-1) 1 ℝ)
    (hsmall : MeasureTheory.vecLpNorm 2 (-1) 1 (fun t (_ : Unit) ↦ h.eval t) ≤
      Real.sqrt 2 * MeasureTheory.vecLpNorm 2 (-1) 1 (fun t (_ : Unit) ↦ h.deriv1 t)) :
    MeasureTheory.vecLpNorm ⊤ (-1) 1 (fun t (_ : Unit) ↦ h.eval t) ≤
        2 * Real.sqrt (MeasureTheory.vecLpNorm 2 (-1) 1 (fun t (_ : Unit) ↦ h.eval t) *
          MeasureTheory.vecLpNorm 2 (-1) 1 (fun t (_ : Unit) ↦ h.deriv1 t)) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, (h.eval t) ^ 2 ≤
        4 * Real.sqrt (∫ s in Ioo (-1 : ℝ) 1, (h.eval s) ^ 2) *
          Real.sqrt (∫ s in Ioo (-1 : ℝ) 1, (h.deriv1 s) ^ 2)) ∧
      MeasureTheory.vecLpNorm ⊤ (-1) 1 (fun t (_ : Unit) ↦ h.deriv1 t) ≤
        MeasureTheory.vecLpNorm 2 (-1) 1 (fun t (_ : Unit) ↦ h.deriv1 t) + ‖h.deriv2‖ := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  obtain ⟨hac0, hac1⟩ := isIntervalACOn_scalar_intervalH2 hab.le h
  have hsqrt2_le : Real.sqrt 2 ≤ 1 - (-1 : ℝ) := by
    rw [show (1 : ℝ) - (-1) = 2 by norm_num]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h1_nn := MeasureTheory.vecLpNorm_nonneg 2 (-1) 1 (fun s (_ : Unit) ↦ h.deriv1 s)
  have hb0 := cor1_leoni_l2_infty hab hac0 (hac1.eLpNorm_ne_top 2)
    (hsmall.trans (mul_le_mul_of_nonneg_right hsqrt2_le h1_nn))
  have hb_pt : ∀ t ∈ Icc (-1 : ℝ) 1, (h.eval t) ^ 2 ≤
      4 * Real.sqrt (∫ s in Ioo (-1 : ℝ) 1, (h.eval s) ^ 2) *
        Real.sqrt (∫ s in Ioo (-1 : ℝ) 1, (h.deriv1 s) ^ 2) := fun t ht ↦ by
    have habs := (abs_le_vecLpNorm_top_of_continuousOn hab (h.continuousOn_eval hab.le)
      (hac0.memLp 2 ()).aestronglyMeasurable (hac0.eLpNorm_ne_top ⊤ ()) ht).trans hb0
    have hprod_nn :=
      mul_nonneg (MeasureTheory.vecLpNorm_nonneg 2 (-1) 1 fun s (_ : Unit) ↦ h.eval s) h1_nn
    rw [← sq_abs (h.eval t)]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by
      rw [mul_pow, Real.sq_sqrt hprod_nn,
        vecLpNorm_two_eq_sqrt_scalar (hac0.memLp 2 ()).aestronglyMeasurable,
        vecLpNorm_two_eq_sqrt_scalar (hac1.memLp 2 ()).aestronglyMeasurable]; ring)
  have hb1 := thm5_leoni_interp (p := 2) (q := 2) (r := ⊤) (ℓ := 1) one_le_two one_le_two le_top
    zero_lt_one (by norm_num) hac1 fun _ ↦ ne_top_of_le_ne_top (Lp.memLp h.deriv2).eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl))
  rw [Real.one_rpow, Real.one_rpow, one_mul, one_mul, vecLpNorm_two_deriv2_eq h] at hb1
  exact ⟨hb0, hb_pt, hb1⟩

/-- Pointwise sample-average bound on `[-1, 1]` under a zero-crossing hypothesis
(`\label{eq:ldec_step3}`, noiseless case). -/
theorem avg_eval_sq_le_eight_sqrt_of_zero_crossing {K : ℕ} (h : IntervalH2 (-1) 1 ℝ)
    (hzero : ∃ x₀ ∈ Icc (-1 : ℝ) 1, h.eval x₀ = 0) {α : Fin K → ℝ}
    (hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1) :
    (2 / (K : ℝ)) * (∑ k : Fin K, (h.eval (α k)) ^ 2) ≤
      8 * Real.sqrt (∫ s in Ioo (-1 : ℝ) 1, (h.eval s) ^ 2) *
        Real.sqrt (∫ s in Ioo (-1 : ℝ) 1, (h.deriv1 s) ^ 2) := by
  obtain ⟨x₀, hx₀, hz⟩ := hzero
  have hp := lem4_poincare_zero_crossing zero_lt_one h hx₀ hz
  have hsmall := hp.1.trans hp.2; rw [mul_one] at hsmall
  have hpt := (lem5_noiseless_decoder_infty h hsmall).2.1
  set M : ℝ := 4 * Real.sqrt (∫ s in Ioo (-1 : ℝ) 1, (h.eval s) ^ 2) *
    Real.sqrt (∫ s in Ioo (-1 : ℝ) 1, (h.deriv1 s) ^ 2)
  by_cases hK : K = 0
  · subst hK; simp only [CharP.cast_eq_zero, div_zero, zero_mul]; positivity
  · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    have hsum : (∑ k : Fin K, (h.eval (α k)) ^ 2) ≤ (K : ℝ) * M :=
      (Finset.sum_le_sum fun k _ ↦ hpt (α k) (hα k)).trans_eq (by simp [nsmul_eq_mul])
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
      (by field_simp [hK_pos.ne']; dsimp only [M]; ring)
/-- Unconditional sample-average bound on `[-1, 1]` without any zero-crossing hypothesis
(for noisy smoothing-spline decoding in Theorem 2). -/
theorem avg_eval_sq_le_l2_add_four_sqrt {K : ℕ} (h : IntervalH2 (-1) 1 ℝ) {α : Fin K → ℝ}
    (hα : ∀ k, α k ∈ Icc (-1 : ℝ) 1) :
    (2 / (K : ℝ)) * (∑ k : Fin K, (h.eval (α k)) ^ 2) ≤
      (∫ s in Ioo (-1 : ℝ) 1, (h.eval s) ^ 2) +
        4 * Real.sqrt (∫ s in Ioo (-1 : ℝ) 1, (h.eval s) ^ 2) *
          Real.sqrt (∫ s in Ioo (-1 : ℝ) 1, (h.deriv1 s) ^ 2) := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  obtain ⟨hac0, hac1⟩ := isIntervalACOn_scalar_intervalH2 hab.le h
  have hac := MeasureTheory.isIntervalACOn_iff.mp hac0 ()
  set I0 : ℝ := ∫ s in Ioo (-1 : ℝ) 1, (h.eval s) ^ 2
  set S : ℝ := Real.sqrt I0 * Real.sqrt (∫ s in Ioo (-1 : ℝ) 1, (h.deriv1 s) ^ 2)
  have hI0_nn : 0 ≤ I0 := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  by_cases hK : K = 0
  · subst hK; simp only [CharP.cast_eq_zero, div_zero, zero_mul]; positivity
  · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    have hpt : ∀ k : Fin K, (h.eval (α k)) ^ 2 ≤ (1 / 2 : ℝ) * I0 + 2 * S := fun k ↦ by
      linarith [MeasureTheory.leoni_scalar_sq_le_avg_add_two_sqrt hab hac.1 (hac1.memLp 2 ())
          hac.2.2 (hα k), show (1 - (-1 : ℝ))⁻¹ = (1 / 2 : ℝ) by norm_num,
        show 2 * Real.sqrt I0 * Real.sqrt (∫ s in Ioo (-1 : ℝ) 1, (h.deriv1 s) ^ 2) = 2 * S by
          dsimp only [S]; ring]
    have hsum : (∑ k : Fin K, (h.eval (α k)) ^ 2) ≤ (K : ℝ) * ((1 / 2 : ℝ) * I0 + 2 * S) :=
      (Finset.sum_le_sum fun k _ ↦ hpt k).trans_eq (by simp [nsmul_eq_mul]; ring)
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
      (by field_simp [hK_pos.ne']; dsimp only [S]; ring)
/-- Cauchy--Schwarz expectation inequality `∫ √X √Y ∂ℙ ≤ √(∫ X ∂ℙ) √(∫ Y ∂ℙ)` for nonnegative
integrable random variables. -/
theorem integral_sqrt_mul_sqrt_le {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {X Y : Ω → ℝ} (hX_nn : ∀ ω, 0 ≤ X ω) (hY_nn : ∀ ω, 0 ≤ Y ω)
    (hX_int : Integrable X ℙ) (hY_int : Integrable Y ℙ) :
    Integrable (fun ω ↦ Real.sqrt (X ω) * Real.sqrt (Y ω)) ℙ ∧
      ∫ ω, Real.sqrt (X ω) * Real.sqrt (Y ω) ∂ℙ ≤
        Real.sqrt (∫ ω, X ω ∂ℙ) * Real.sqrt (∫ ω, Y ω ∂ℙ) := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.sqrt (X ω) * Real.sqrt (Y ω)) ℙ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hX_int.aestronglyMeasurable).mul
      (Real.continuous_sqrt.comp_aestronglyMeasurable hY_int.aestronglyMeasurable)
  have hint : Integrable (fun ω ↦ Real.sqrt (X ω) * Real.sqrt (Y ω)) ℙ :=
    (hX_int.add hY_int).mono' hmeas (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (Real.sqrt (X ω) - Real.sqrt (Y ω)),
        Real.sq_sqrt (hX_nn ω), Real.sq_sqrt (hY_nn ω)])
  refine ⟨hint, ?_⟩; have hX_le : 0 ≤ X := Pi.le_def.mpr hX_nn
  have hY_le : 0 ≤ Y := Pi.le_def.mpr hY_nn; set IX := ∫ ω, X ω ∂ℙ; set IY := ∫ ω, Y ω ∂ℙ
  rcases eq_or_lt_of_le (integral_nonneg hX_le) with hIX0 | hIX_pos
  · have hae : (fun ω ↦ Real.sqrt (X ω) * Real.sqrt (Y ω)) =ᵐ[ℙ] fun _ ↦ (0 : ℝ) :=
      ((integral_eq_zero_iff_of_nonneg hX_le hX_int).mp hIX0.symm).mono fun ω hω ↦ by simp [hω]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_zero Ω ℝ]; positivity
  rcases eq_or_lt_of_le (integral_nonneg hY_le) with hIY0 | hIY_pos
  · have hae : (fun ω ↦ Real.sqrt (X ω) * Real.sqrt (Y ω)) =ᵐ[ℙ] fun _ ↦ (0 : ℝ) :=
      ((integral_eq_zero_iff_of_nonneg hY_le hY_int).mp hIY0.symm).mono fun ω hω ↦ by simp [hω]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_zero Ω ℝ]; positivity
  set sX : ℝ := Real.sqrt IX; set sY : ℝ := Real.sqrt IY
  have hsX : 0 < sX := Real.sqrt_pos.mpr hIX_pos; have hsY : 0 < sY := Real.sqrt_pos.mpr hIY_pos
  have hpt : ∀ ω, (2 / (sX * sY)) * (Real.sqrt (X ω) * Real.sqrt (Y ω)) ≤
      (1 / IX) * X ω + (1 / IY) * Y ω := fun ω ↦ by
    linarith [sq_nonneg (Real.sqrt (X ω) / sX - Real.sqrt (Y ω) / sY),
      (by rw [div_pow, Real.sq_sqrt (hX_nn ω), Real.sq_sqrt hIX_pos.le]; ring :
        (Real.sqrt (X ω) / sX) ^ 2 = (1 / IX) * X ω),
      (by rw [div_pow, Real.sq_sqrt (hY_nn ω), Real.sq_sqrt hIY_pos.le]; ring :
        (Real.sqrt (Y ω) / sY) ^ 2 = (1 / IY) * Y ω),
      (by field_simp [hsX.ne', hsY.ne']; ring : (Real.sqrt (X ω) / sX - Real.sqrt (Y ω) / sY) ^ 2 =
        (Real.sqrt (X ω) / sX) ^ 2 + (Real.sqrt (Y ω) / sY) ^ 2 -
          (2 / (sX * sY)) * (Real.sqrt (X ω) * Real.sqrt (Y ω)))]
  have hint_le := integral_mono (hint.const_mul (2 / (sX * sY)))
    ((hX_int.const_mul (1 / IX)).add (hY_int.const_mul (1 / IY))) hpt
  dsimp only [Pi.add_apply] at hint_le
  rw [MeasureTheory.integral_const_mul, integral_add (hX_int.const_mul _) (hY_int.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    one_div_mul_cancel hIX_pos.ne', one_div_mul_cancel hIY_pos.ne'] at hint_le
  linarith [mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ sX * sY / 2),
    (by field_simp [hsX.ne', hsY.ne'] :
      (sX * sY / 2) * ((2 / (sX * sY)) * ∫ ω, Real.sqrt (X ω) * Real.sqrt (Y ω) ∂ℙ) =
        ∫ ω, Real.sqrt (X ω) * Real.sqrt (Y ω) ∂ℙ)]
end Papers.arxiv_2406_00300
