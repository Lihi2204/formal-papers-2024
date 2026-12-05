module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Minimization of Dirichlet
   energy of j−degree mappings between annuli", arXiv:2405.08902,
   https://arxiv.org/abs/2405.08902v1, DOI: https://doi.org/10.1016/j.na.2024.113671. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08902.StripPiolaIdentity

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Annular $W^{1,2}_0$ Boundary Decay and Strip Integral Helpers

This helper module establishes quantitative $L^2$ decay estimates near the inner and outer
boundaries of the logarithmic strip $(\log r_1, \log r_2) \times (0, 2\pi)$ for functions in
$W^{1,2}_0(\mathbb{A}(r_1, r_2))$, together with radial projection distance, Cauchy–Schwarz,
and exponential Jacobian determinant identities used in the boundary limit of the Piola identity
for David Kalaj, *Minimization of Dirichlet energy of $j$-degree mappings between annuli*
(`arXiv:2405.08902v1`, Section 3).

## Main declarations

* `Papers.arxiv_2405_08902.w1p0_annulus_strip_sq_bound`: quadratic boundary-layer decay
  $\int_{\log r_1}^{\log r_1 + \eta} \int_0^{2\pi} |w(e^{x + i\tau})|^2 \, d\tau \, dx \le
  \frac{\eta^2}{2} \|\nabla w\|_{L^2}^2$ (and symmetrically near $\log r_2$) for
  $w \in W^{1,2}_0(\mathbb{A}(r_1, r_2))$.
* `Papers.arxiv_2405_08902.radial_proj_dist_eq`: distance to radial projection onto
  $|w| = R$.
* `Papers.arxiv_2405_08902.im_mul_conj_eq_norm_sq_mul_im_div`: relation between
  $\mathrm{Im}(z \overline{w})$ and $|w|^2 \mathrm{Im}(z / w)$.
* `Papers.arxiv_2405_08902.clm_det_comp_fderiv_exp`: Jacobian determinant of
  $A \circ D\exp(x + i\tau)$ equals $e^{2x} \det A$.
* `Papers.arxiv_2405_08902.cauchy_schwarz_setIntegral_mul`: Cauchy–Schwarz inequality on
  finite-measure planar strip rectangles.
* `Papers.arxiv_2405_08902.exists_mem_inter_Ioo_abs_le_avg`: Chebyshev / mean-value selection
  of a slice point in a full-measure set whose value is bounded by the interval average.

## Source correspondence

Corresponds to `arXiv:2405.08902v1` (`DegreeJEnergy.tex`), Section 3 (boundary slice limits
leading to `\eqref{easi0}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open scoped ComplexConjugate ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2405_08902

open Complex

section BoundaryStripDecay

private lemma sq_integral_le_sub_mul_integral_sq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, (f t) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hlen : 0 < b - a := sub_pos.mpr hlt
    let I0 : ℝ := ∫ t in a..b, f t
    have hi1 : IntervalIntegrable f volume a b := by
      rw [← uIcc_of_le hab] at hf; exact hf.intervalIntegrable
    have hi2 : IntervalIntegrable (fun t ↦ (f t) ^ 2) volume a b := by
      rw [← uIcc_of_le hab] at hf; exact (hf.pow 2).intervalIntegrable
    have hnonneg : 0 ≤ ∫ t in a..b, ((b - a) * f t - I0) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexp : (∫ t in a..b, ((b - a) * f t - I0) ^ 2) =
        (b - a) ^ 2 * (∫ t in a..b, (f t) ^ 2) - 2 * (b - a) * I0 ^ 2 + (b - a) * I0 ^ 2 := by
      have hcongr : ∀ t ∈ uIcc a b, ((b - a) * f t - I0) ^ 2 =
          (b - a) ^ 2 * (f t) ^ 2 - 2 * (b - a) * I0 * f t + I0 ^ 2 := fun _ _ ↦ by ring
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_add ((hi2.const_mul _).sub (hi1.const_mul _))
          intervalIntegrable_const,
        intervalIntegral.integral_sub (hi2.const_mul _) (hi1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      change (b - a) ^ 2 * (∫ t in a..b, (f t) ^ 2) - 2 * (b - a) * I0 * I0 + (b - a) * I0 ^ 2 = _
      ring
    rw [hexp] at hnonneg
    have hfactor : 0 ≤ (b - a) * ((b - a) * (∫ t in a..b, (f t) ^ 2) - I0 ^ 2) := by
      linarith
    have hpos_div : 0 ≤ (b - a) * (∫ t in a..b, (f t) ^ 2) - I0 ^ 2 :=
      nonneg_of_mul_nonneg_right hfactor hlen
    dsimp [I0] at hpos_div
    linarith

private lemma integral_sub_const_eq_sq_div_two (a η : ℝ) :
    (∫ x in a..(a + η), (x - a)) = η ^ 2 / 2 := by
  have hd : ∀ x ∈ uIcc a (a + η),
      HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2 / 2) (x - a) x := fun x _ ↦ by
    convert (((hasDerivAt_id x).sub_const a).pow 2).div_const 2 using 1
    · ext t; simp
    · simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.sub continuous_const).intervalIntegrable a (a + η))]
  ring

private lemma integral_const_sub_eq_sq_div_two (b η : ℝ) :
    (∫ x in (b - η)..b, (b - x)) = η ^ 2 / 2 := by
  have hd : ∀ x ∈ uIcc (b - η) b,
      HasDerivAt (fun t : ℝ ↦ -(b - t) ^ 2 / 2) (b - x) x := fun x _ ↦ by
    convert ((((hasDerivAt_const x b).sub (hasDerivAt_id x)).pow 2).div_const 2).neg using 1
    · ext t; simp; ring
    · simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.sub continuous_id).intervalIntegrable (b - η) b)]
  ring

/-- Quadratic boundary-layer $L^2$ decay near $\log r_1$ and $\log r_2$ for any
$w \in W^{1,2}_0(\mathbb{A}(r_1, r_2))$. -/
theorem w1p0_annulus_strip_sq_bound {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {w : TauCeti.W1p volume (annulusOpens r₁ r₂) 2}
    (hw0 : w ∈ TauCeti.w1p0Submodule volume (annulusOpens r₁ r₂) 2)
    {η : ℝ} (hη0 : 0 < η) (hη : η < Real.log r₂ - Real.log r₁) :
    (∫ p in Ioo (Real.log r₁) (Real.log r₁ + η) ×ˢ Ioo 0 (2 * Real.pi),
        (TauCeti.W1p.value w (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 ≤
      (η ^ 2 / 2) * ‖TauCeti.W1p.gradient w‖ ^ 2) ∧
    (∫ p in Ioo (Real.log r₂ - η) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi),
        (TauCeti.W1p.value w (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 ≤
      (η ^ 2 / 2) * ‖TauCeti.W1p.gradient w‖ ^ 2) := by
  set a₀ := Real.log r₁
  set b₀ := Real.log r₂
  let Ω := annulusOpens r₁ r₂
  let R₀ := Ioo a₀ b₀ ×ˢ Ioo 0 (2 * Real.pi)
  have hval_strip_sq : ∀ v : TauCeti.W1p volume Ω 2,
      (∫ p in R₀, Real.exp (2 * p.1) *
        (TauCeti.W1p.value v (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2) =
      ‖TauCeti.W1p.value v‖ ^ 2 := fun v ↦ by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
    dsimp only [Ω, coe_annulusOpens, R₀, a₀, b₀]
    rw [setIntegral_openAnnulus_strip hr₁ hr]
    simp only [smul_eq_mul]
  have hcont_subrect : ∀ (S : Set (ℝ × ℝ)), MeasurableSet S → S ⊆ R₀ →
      Continuous fun v : TauCeti.W1p volume Ω 2 ↦
        ∫ p in S, (TauCeti.W1p.value v (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 := by
    intro S _ hS_sub
    let Φ : TauCeti.W1p volume Ω 2 → ℝ := fun v ↦
      ∫ p in S, (TauCeti.W1p.value v (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2
    have hmem_R₀ : ∀ v : TauCeti.W1p volume Ω 2,
        MemLp (fun p : ℝ × ℝ ↦ TauCeti.W1p.value v (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) 2
          (volume.restrict R₀) := fun v ↦ by
      have h1 := memLp_comp_exp_strip' hr₁ hr (Lp.memLp (TauCeti.W1p.value v))
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h1
    let C_val : ℝ := (r₁ ^ 2)⁻¹ * ‖TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)‖ ^ 2
    have hbound_S : ∀ v : TauCeti.W1p volume Ω 2,
        (∫ p in S, (TauCeti.W1p.value v (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2) ≤
          C_val * ‖v‖ ^ 2 := fun v ↦ by
      have hint_R₀ : IntegrableOn (fun p : ℝ × ℝ ↦ Real.exp (2 * p.1) *
          (TauCeti.W1p.value v (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2) R₀ volume := by
        have h1' : IntegrableOn (fun p : ℝ × ℝ ↦
            (TauCeti.W1p.value v (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2) R₀ volume := by
          simpa only [IntegrableOn, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
            using (hmem_R₀ v).integrable_norm_rpow (by norm_num) (by norm_num)
        refine h1'.bdd_mul (c := r₂ ^ 2)
          (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p ⟨hx, _⟩
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        have h1 : Real.exp p.1 ≤ r₂ := ((Real.lt_log_iff_exp_lt (lt_trans hr₁ hr)).mp hx.2).le
        calc Real.exp (2 * p.1) = (Real.exp p.1) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ r₂ ^ 2 := sq_le_sq' (by linarith [Real.exp_pos p.1]) h1
      calc ∫ p in S, (TauCeti.W1p.value v (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2
          ≤ ∫ p in R₀, (TauCeti.W1p.value v (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 := by
            refine setIntegral_mono_set ?_ (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Eventually.of_forall fun _ hp ↦ hS_sub hp)
            simpa only [IntegrableOn, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
              using (hmem_R₀ v).integrable_norm_rpow (by norm_num) (by norm_num)
        _ ≤ ∫ p in R₀, (r₁ ^ 2)⁻¹ * (Real.exp (2 * p.1) *
              (TauCeti.W1p.value v (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (hint_R₀.const_mul _) ?_
            filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with
              p ⟨hx, _⟩
            have hexp_ge : r₁ ^ 2 ≤ Real.exp (2 * p.1) := by
              have h1 : r₁ ≤ Real.exp p.1 := ((Real.log_lt_iff_lt_exp hr₁).mp hx.1).le
              calc r₁ ^ 2 ≤ (Real.exp p.1) ^ 2 := sq_le_sq' (by linarith) h1
                _ = Real.exp (2 * p.1) := by rw [← Real.exp_nat_mul]; ring_nf
            conv_lhs => rw [← one_mul ((TauCeti.W1p.value v _) ^ 2)]
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [le_inv_mul_iff₀ (sq_pos_of_pos hr₁), mul_one]
            exact hexp_ge
        _ = (r₁ ^ 2)⁻¹ * ‖TauCeti.W1p.value v‖ ^ 2 := by
            rw [integral_const_mul, hval_strip_sq v]
        _ ≤ C_val * ‖v‖ ^ 2 := by
            have hle : ‖TauCeti.W1p.value v‖ ≤
                ‖TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)‖ * ‖v‖ := by
              simpa only [TauCeti.W1p.valueL_apply] using
                ContinuousLinearMap.le_opNorm
                  (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) v
            calc (r₁ ^ 2)⁻¹ * ‖TauCeti.W1p.value v‖ ^ 2
                ≤ (r₁ ^ 2)⁻¹ *
                    (‖TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)‖ * ‖v‖) ^ 2 :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (norm_nonneg _) hle 2) (by positivity)
              _ = C_val * ‖v‖ ^ 2 := by dsimp [C_val]; ring
    rw [continuous_iff_continuousAt]
    intro v₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let C₀ : ℝ := C_val * ((2 * ‖v₀‖ + 1) ^ 2 / 2 + 2) + 1
    have hC₀_pos : 0 < C₀ := by dsimp [C₀, C_val]; positivity
    refine ⟨min 1 (ε / C₀), lt_min zero_lt_one (div_pos hε hC₀_pos), fun {v} hv ↦ ?_⟩
    rw [dist_eq_norm] at hv
    have hv1 : ‖v - v₀‖ < 1 := lt_of_lt_of_le hv (min_le_left _ _)
    have hv2 : ‖v - v₀‖ < ε / C₀ := lt_of_lt_of_le hv (min_le_right _ _)
    have hdiff_ae : ∀ᵐ p ∂volume.restrict S,
        TauCeti.W1p.value v (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) -
          TauCeti.W1p.value v₀ (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
        TauCeti.W1p.value (v - v₀) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
      have hae1 : TauCeti.W1p.value (v - v₀) =ᵐ[volume.restrict (openAnnulus r₁ r₂)]
          fun z ↦ TauCeti.W1p.value v z - TauCeti.W1p.value v₀ z := by
        rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
        exact Lp.coeFn_sub _ _
      have hae2 := ae_strip_of_ae_openAnnulus' hr₁ hr hae1
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hae2
      exact ae_restrict_of_ae_restrict_of_subset hS_sub (hae2.mono fun _ h ↦ h.symm)
    have hsum_ae : ∀ᵐ p ∂volume.restrict S,
        TauCeti.W1p.value v (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) +
          TauCeti.W1p.value v₀ (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
        TauCeti.W1p.value (v + v₀) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
      have hae1 : TauCeti.W1p.value (v + v₀) =ᵐ[volume.restrict (openAnnulus r₁ r₂)]
          fun z ↦ TauCeti.W1p.value v z + TauCeti.W1p.value v₀ z := by
        rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
        exact Lp.coeFn_add _ _
      have hae2 := ae_strip_of_ae_openAnnulus' hr₁ hr hae1
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hae2
      exact ae_restrict_of_ae_restrict_of_subset hS_sub (hae2.mono fun _ h ↦ h.symm)
    have hint_v : IntegrableOn (fun p : ℝ × ℝ ↦
        (TauCeti.W1p.value v (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2) S volume := by
      simpa only [IntegrableOn, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
        using ((hmem_R₀ v).mono_measure (Measure.restrict_mono hS_sub le_rfl)).integrable_norm_rpow
          (by norm_num) (by norm_num)
    have hint_v0 : IntegrableOn (fun p : ℝ × ℝ ↦
        (TauCeti.W1p.value v₀ (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2) S volume := by
      simpa only [IntegrableOn, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
        using ((hmem_R₀ v₀).mono_measure (Measure.restrict_mono hS_sub le_rfl)).integrable_norm_rpow
          (by norm_num) (by norm_num)
    have hint_diff : IntegrableOn (fun p : ℝ × ℝ ↦
        (TauCeti.W1p.value (v - v₀) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2) S volume := by
      simpa only [IntegrableOn, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
        using ((hmem_R₀ (v - v₀)).mono_measure
          (Measure.restrict_mono hS_sub le_rfl)).integrable_norm_rpow (by norm_num) (by norm_num)
    have hint_sum : IntegrableOn (fun p : ℝ × ℝ ↦
        (TauCeti.W1p.value (v + v₀) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2) S volume := by
      simpa only [IntegrableOn, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
        using ((hmem_R₀ (v + v₀)).mono_measure
          (Measure.restrict_mono hS_sub le_rfl)).integrable_norm_rpow (by norm_num) (by norm_num)
    rcases eq_or_ne v v₀ with rfl | hne
    · simpa [Φ] using hε
    · have hd_pos : 0 < ‖v - v₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      rw [Real.dist_eq]
      rw [← integral_sub hint_v hint_v0]
      calc |∫ p in S, ((TauCeti.W1p.value v (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 -
              (TauCeti.W1p.value v₀ (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2)|
          ≤ ∫ p in S, |(TauCeti.W1p.value v (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 -
              (TauCeti.W1p.value v₀ (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ p in S, ((1 / (2 * ‖v - v₀‖)) *
              (TauCeti.W1p.value (v - v₀) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 +
              (‖v - v₀‖ / 2) *
              (TauCeti.W1p.value (v + v₀) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              ((hint_diff.const_mul _).add (hint_sum.const_mul _)) ?_
            filter_upwards [hdiff_ae, hsum_ae] with p h1 h2
            have hid : (TauCeti.W1p.value v (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 -
                (TauCeti.W1p.value v₀ (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 =
                TauCeti.W1p.value (v - v₀) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
                  TauCeti.W1p.value (v + v₀) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
              rw [← h1, ← h2]; ring
            rw [hid, abs_mul]
            let A_t : ℝ :=
              |TauCeti.W1p.value (v - v₀) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))|
            let B_t : ℝ :=
              |TauCeti.W1p.value (v + v₀) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))|
            have hsq0 : 0 ≤ (1 / Real.sqrt ‖v - v₀‖ * A_t - Real.sqrt ‖v - v₀‖ * B_t) ^ 2 :=
              sq_nonneg _
            have hsq_rt : (Real.sqrt ‖v - v₀‖) ^ 2 = ‖v - v₀‖ := Real.sq_sqrt hd_pos.le
            have hcancel : (1 / Real.sqrt ‖v - v₀‖) * Real.sqrt ‖v - v₀‖ = 1 :=
              one_div_mul_cancel (Real.sqrt_pos.mpr hd_pos).ne'
            have hinv_sq : (1 / Real.sqrt ‖v - v₀‖) ^ 2 = 1 / ‖v - v₀‖ := by
              rw [one_div, inv_pow, hsq_rt, one_div]
            have hexp0 : (1 / Real.sqrt ‖v - v₀‖ * A_t - Real.sqrt ‖v - v₀‖ * B_t) ^ 2 =
                (1 / ‖v - v₀‖) * A_t ^ 2 - 2 * (A_t * B_t) + ‖v - v₀‖ * B_t ^ 2 := by
              calc (1 / Real.sqrt ‖v - v₀‖ * A_t - Real.sqrt ‖v - v₀‖ * B_t) ^ 2
                  = (1 / Real.sqrt ‖v - v₀‖) ^ 2 * A_t ^ 2 -
                      2 * ((1 / Real.sqrt ‖v - v₀‖) * Real.sqrt ‖v - v₀‖) * (A_t * B_t) +
                      (Real.sqrt ‖v - v₀‖) ^ 2 * B_t ^ 2 := by ring
                _ = (1 / ‖v - v₀‖) * A_t ^ 2 - 2 * (A_t * B_t) + ‖v - v₀‖ * B_t ^ 2 := by
                    rw [hinv_sq, hcancel, hsq_rt]; ring
            have hA_sq : A_t ^ 2 =
                (TauCeti.W1p.value (v - v₀) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 :=
              sq_abs _
            have hB_sq : B_t ^ 2 =
                (TauCeti.W1p.value (v + v₀) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 :=
              sq_abs _
            rw [← hA_sq, ← hB_sq]
            dsimp only [A_t, B_t] at hsq0 hexp0 ⊢
            have hhalf : (1 / ‖v - v₀‖) *
                |TauCeti.W1p.value (v - v₀) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))| ^ 2 =
                2 * ((1 / (2 * ‖v - v₀‖)) *
                  |TauCeti.W1p.value (v - v₀) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))| ^ 2) := by
              ring
            rw [hhalf] at hexp0
            linarith
        _ = (1 / (2 * ‖v - v₀‖)) * (∫ p in S,
              (TauCeti.W1p.value (v - v₀) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2) +
              (‖v - v₀‖ / 2) * (∫ p in S,
              (TauCeti.W1p.value (v + v₀) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2) := by
            rw [integral_add (hint_diff.const_mul _) (hint_sum.const_mul _),
              integral_const_mul, integral_const_mul]
        _ ≤ (1 / (2 * ‖v - v₀‖)) * (C_val * ‖v - v₀‖ ^ 2) +
              (‖v - v₀‖ / 2) * (C_val * ‖v + v₀‖ ^ 2) := by
            gcongr
            · exact hbound_S (v - v₀)
            · exact hbound_S (v + v₀)
        _ ≤ C₀ * ‖v - v₀‖ := by
            have hsum_norm : ‖v + v₀‖ ≤ 2 * ‖v₀‖ + 1 := by
              have h1 : v + v₀ = (v - v₀) + (v₀ + v₀) := by module
              rw [h1]
              calc ‖(v - v₀) + (v₀ + v₀)‖ ≤ ‖v - v₀‖ + ‖v₀ + v₀‖ := norm_add_le _ _
                _ ≤ ‖v - v₀‖ + (‖v₀‖ + ‖v₀‖) := by gcongr; exact norm_add_le _ _
                _ ≤ 1 + 2 * ‖v₀‖ := by linarith
                _ = 2 * ‖v₀‖ + 1 := by ring
            have hsum_sq : ‖v + v₀‖ ^ 2 ≤ (2 * ‖v₀‖ + 1) ^ 2 :=
              sq_le_sq' (by linarith [norm_nonneg (v + v₀), norm_nonneg v₀]) hsum_norm
            have hC_val_nn : 0 ≤ C_val := by dsimp [C_val]; positivity
            have hquad : (1 / 2 : ℝ) + ‖v + v₀‖ ^ 2 / 2 ≤ (2 * ‖v₀‖ + 1) ^ 2 / 2 + 2 := by
              linarith [hsum_sq]
            calc (1 / (2 * ‖v - v₀‖)) * (C_val * ‖v - v₀‖ ^ 2) +
                  (‖v - v₀‖ / 2) * (C_val * ‖v + v₀‖ ^ 2)
                = C_val * ((1 / 2 : ℝ) + ‖v + v₀‖ ^ 2 / 2) * ‖v - v₀‖ := by
                  field_simp [hd_pos.ne']
              _ ≤ C_val * ((2 * ‖v₀‖ + 1) ^ 2 / 2 + 2) * ‖v - v₀‖ := by gcongr
              _ ≤ C_val * ((2 * ‖v₀‖ + 1) ^ 2 / 2 + 2) * ‖v - v₀‖ + ‖v - v₀‖ :=
                  le_add_of_nonneg_right (norm_nonneg _)
              _ = C₀ * ‖v - v₀‖ := by dsimp [C₀]; ring
        _ < ε := by
            rwa [mul_comm, ← lt_div_iff₀ hC₀_pos]
  let S_left := Ioo a₀ (a₀ + η) ×ˢ Ioo 0 (2 * Real.pi)
  let S_right := Ioo (b₀ - η) b₀ ×ˢ Ioo 0 (2 * Real.pi)
  have hS_left_sub : S_left ⊆ R₀ := prod_mono (Ioo_subset_Ioo le_rfl (by linarith)) Subset.rfl
  have hS_right_sub : S_right ⊆ R₀ := prod_mono (Ioo_subset_Ioo (by linarith) le_rfl) Subset.rfl
  let SetBoth : Set (TauCeti.W1p volume Ω 2) :=
    {v | (∫ p in S_left, (TauCeti.W1p.value v (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 ≤
            (η ^ 2 / 2) * ‖TauCeti.W1p.gradient v‖ ^ 2) ∧
          (∫ p in S_right, (TauCeti.W1p.value v (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 ≤
            (η ^ 2 / 2) * ‖TauCeti.W1p.gradient v‖ ^ 2)}
  have hGrad_cont : Continuous fun v : TauCeti.W1p volume Ω 2 ↦
      (η ^ 2 / 2) * ‖TauCeti.W1p.gradient v‖ ^ 2 := by
    simpa only [TauCeti.W1p.gradientL_apply] using
      (by fun_prop : Continuous fun v : TauCeti.W1p volume Ω 2 ↦
        (η ^ 2 / 2) * ‖TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2) v‖ ^ 2)
  have hClosed : IsClosed SetBoth :=
    (isClosed_le (hcont_subrect S_left (measurableSet_Ioo.prod measurableSet_Ioo) hS_left_sub)
      hGrad_cont).inter
    (isClosed_le (hcont_subrect S_right (measurableSet_Ioo.prod measurableSet_Ioo) hS_right_sub)
      hGrad_cont)
  refine TauCeti.w1p0Submodule_subset_of_isClosed hClosed (fun φ ↦ ?_) hw0
  have hval_ae := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ
  have hval_strip : ∀ᵐ p ∂volume.restrict R₀,
      TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)
        (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
      (φ : ℂ → ℝ) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
    have h1 := ae_strip_of_ae_openAnnulus' hr₁ hr hval_ae
    dsimp only [R₀, a₀, b₀]
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h1
  have hgrad_norm : ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 =
      ∫ p in R₀, Real.exp (2 * p.1) *
        ‖fderiv ℝ (φ : ℂ → ℝ) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      TauCeti.W1p.gradient_ofTestFunctionₗ]
    have hg_ae : ∀ᵐ p ∂volume.restrict R₀,
        TauCeti.gradientTestFunctionLp (mu := volume) (Omega := Ω) 2 φ
          (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
        gradient (φ : ℂ → ℝ) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
      have h1 := ae_strip_of_ae_openAnnulus' hr₁ hr
        (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ)
      dsimp only [R₀, a₀, b₀]
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h1
    change ∫ x in openAnnulus r₁ r₂,
        ‖(TauCeti.gradientTestFunctionLp (mu := volume) (Omega := Ω) 2 φ : ℂ → ℂ) x‖ ^ 2 = _
    rw [setIntegral_openAnnulus_strip hr₁ hr]
    refine setIntegral_congr_ae (measurableSet_Ioo.prod measurableSet_Ioo : MeasurableSet R₀) ?_
    exact (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo : MeasurableSet R₀)).mp
      (hg_ae.mono fun p hp ↦ by
        rw [smul_eq_mul, hp, gradient, LinearIsometryEquiv.norm_map])
  have hφ_cd : ContDiff ℝ ∞ (φ : ℂ → ℝ) := φ.contDiff
  have hφ_boundary : ∀ (x τ : ℝ), x = a₀ ∨ x = b₀ →
      (φ : ℂ → ℝ) (Complex.exp ((x : ℂ) + (τ : ℂ) * I)) = 0 := by
    intro x τ hx
    refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
    have hmemΩ := φ.tsupport_subset hm
    rw [coe_annulusOpens, mem_openAnnulus, norm_exp_strip] at hmemΩ
    rcases hx with rfl | rfl
    · rw [Real.exp_log hr₁] at hmemΩ; exact lt_irrefl r₁ hmemΩ.1
    · rw [Real.exp_log (lt_trans hr₁ hr)] at hmemΩ; exact lt_irrefl r₂ hmemΩ.2
  have hslice_deriv : ∀ τ s : ℝ,
      HasDerivAt (fun t : ℝ ↦ (φ : ℂ → ℝ) (Complex.exp ((t : ℂ) + (τ : ℂ) * I)))
        (fderiv ℝ (φ : ℂ → ℝ) (Complex.exp ((s : ℂ) + (τ : ℂ) * I))
          (Complex.exp ((s : ℂ) + (τ : ℂ) * I))) s := by
    intro τ s
    have hray : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) + (τ : ℂ) * I))
        (Complex.exp ((s : ℂ) + (τ : ℂ) * I)) s := by
      have hexp0 : HasDerivAt Complex.exp (Complex.exp ((s : ℂ) + (τ : ℂ) * I))
          ((s : ℂ) + (τ : ℂ) * I) := Complex.hasDerivAt_exp _
      convert hexp0.comp s ((hasDerivAt_id s).ofReal_comp.add_const ((τ : ℂ) * I)) using 1
      · ext t; simp
      · simp
    exact ((hφ_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hray)
  let G_d : ℝ × ℝ → ℝ := fun q ↦
    Real.exp (2 * q.1) * ‖fderiv ℝ (φ : ℂ → ℝ) (Complex.exp ((q.1 : ℂ) + (q.2 : ℂ) * I))‖ ^ 2
  have hGd_cont : Continuous G_d :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      (((hφ_cd.continuous_fderiv (by simp)).comp (by fun_prop)).norm.pow 2)
  have hslice_deriv_sq : ∀ x τ : ℝ,
      (fderiv ℝ (φ : ℂ → ℝ) (Complex.exp ((x : ℂ) + (τ : ℂ) * I))
        (Complex.exp ((x : ℂ) + (τ : ℂ) * I))) ^ 2 ≤ G_d (x, τ) := by
    intro x τ
    have hle : |fderiv ℝ (φ : ℂ → ℝ) (Complex.exp ((x : ℂ) + (τ : ℂ) * I))
          (Complex.exp ((x : ℂ) + (τ : ℂ) * I))| ≤
        ‖fderiv ℝ (φ : ℂ → ℝ) (Complex.exp ((x : ℂ) + (τ : ℂ) * I))‖ * Real.exp x := by
      rw [← Real.norm_eq_abs, ← norm_exp_strip x τ]
      exact ContinuousLinearMap.le_opNorm _ _
    dsimp only [G_d]
    calc (fderiv ℝ (φ : ℂ → ℝ) (Complex.exp ((x : ℂ) + (τ : ℂ) * I))
            (Complex.exp ((x : ℂ) + (τ : ℂ) * I))) ^ 2
        ≤ (‖fderiv ℝ (φ : ℂ → ℝ) (Complex.exp ((x : ℂ) + (τ : ℂ) * I))‖ * Real.exp x) ^ 2 :=
          sq_le_sq.mpr (hle.trans_eq
            (abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)).symm)
      _ = Real.exp (2 * x) * ‖fderiv ℝ (φ : ℂ → ℝ) (Complex.exp ((x : ℂ) + (τ : ℂ) * I))‖ ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hGd_int_R₀ : IntegrableOn G_d R₀ volume :=
    (hGd_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  let μx0 : Measure ℝ := volume.restrict (Ioo a₀ b₀)
  let μx1 : Measure ℝ := volume.restrict (Ioo a₀ (a₀ + η))
  let μx2 : Measure ℝ := volume.restrict (Ioo (b₀ - η) b₀)
  let μτ : Measure ℝ := volume.restrict (Ioo 0 (2 * Real.pi))
  have : IsFiniteMeasure μx0 :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μx1 :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μx2 :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μτ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hGd_fubini : (∫ τ in Ioo 0 (2 * Real.pi), ∫ t in Ioo a₀ b₀, G_d (t, τ)) =
      ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by
    rw [hgrad_norm]
    have hi : Integrable G_d (μx0.prod μτ) := by
      dsimp [μx0, μτ]; rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [← MeasureTheory.integral_prod_symm _ hi]
    dsimp [μx0, μτ, R₀]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hφ_sq_cont : Continuous fun p : ℝ × ℝ ↦
      ((φ : ℂ → ℝ) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 :=
    (hφ_cd.continuous.comp (by fun_prop)).pow 2
  constructor
  · have hcongr_L : (∫ p in S_left,
        (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)
          (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2) =
        ∫ p in S_left, ((φ : ℂ → ℝ) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 := by
      refine setIntegral_congr_ae
        (measurableSet_Ioo.prod measurableSet_Ioo : MeasurableSet S_left) ?_
      exact (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo : MeasurableSet S_left)).mp
        ((ae_restrict_of_ae_restrict_of_subset hS_left_sub hval_strip).mono fun p hp ↦ by rw [hp])
    rw [hcongr_L]
    have hint : Integrable (fun p : ℝ × ℝ ↦
        ((φ : ℂ → ℝ) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2) (μx1.prod μτ) := by
      rw [Measure.prod_restrict]
      exact (hφ_sq_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self
        Ioo_subset_Icc_self)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    change ∫ p, ((φ : ℂ → ℝ) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 ∂(μx1.prod μτ) ≤ _
    rw [MeasureTheory.integral_prod _ hint]
    have hpt : ∀ x ∈ Ioo a₀ (a₀ + η),
        (∫ τ in Ioo 0 (2 * Real.pi),
          ((φ : ℂ → ℝ) (Complex.exp ((x : ℂ) + (τ : ℂ) * I))) ^ 2) ≤
          (x - a₀) * ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by
      intro x hx
      have hinner : ∀ τ ∈ Ioo 0 (2 * Real.pi),
          ((φ : ℂ → ℝ) (Complex.exp ((x : ℂ) + (τ : ℂ) * I))) ^ 2 ≤
            (x - a₀) * ∫ t in Ioo a₀ b₀, G_d (t, τ) := fun τ _ ↦ by
        let df : ℝ → ℝ := fun t ↦
          fderiv ℝ (φ : ℂ → ℝ) (Complex.exp ((t : ℂ) + (τ : ℂ) * I))
            (Complex.exp ((t : ℂ) + (τ : ℂ) * I))
        have hdf_cont : Continuous df :=
          isBoundedBilinearMap_apply.continuous.comp
            (((hφ_cd.continuous_fderiv (by simp)).comp (by fun_prop)).prodMk (by fun_prop))
        have hftc : (∫ t in a₀..x, df t) =
            (φ : ℂ → ℝ) (Complex.exp ((x : ℂ) + (τ : ℂ) * I)) := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hslice_deriv τ t)
            (hdf_cont.intervalIntegrable a₀ x), hφ_boundary a₀ τ (Or.inl rfl), sub_zero]
        calc ((φ : ℂ → ℝ) (Complex.exp ((x : ℂ) + (τ : ℂ) * I))) ^ 2
            = (∫ t in a₀..x, df t) ^ 2 := by rw [hftc]
          _ ≤ (x - a₀) * ∫ t in a₀..x, (df t) ^ 2 :=
              sq_integral_le_sub_mul_integral_sq hx.1.le hdf_cont.continuousOn
          _ ≤ (x - a₀) * ∫ t in Ioo a₀ b₀, G_d (t, τ) := by
              refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hx.1.le)
              rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
              calc ∫ t in Ioo a₀ x, (df t) ^ 2
                  ≤ ∫ t in Ioo a₀ x, G_d (t, τ) :=
                    integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
                      ((hGd_cont.comp (continuous_id.prodMk
                        continuous_const)).continuousOn
                        |>.integrableOn_Icc.mono_set
                        Ioo_subset_Icc_self)
                      (Eventually.of_forall fun t ↦ hslice_deriv_sq t τ)
                _ ≤ ∫ t in Ioo a₀ b₀, G_d (t, τ) :=
                    setIntegral_mono_set
                      ((hGd_cont.comp (continuous_id.prodMk
                        continuous_const)).continuousOn
                        |>.integrableOn_Icc.mono_set
                        Ioo_subset_Icc_self)
                      (Eventually.of_forall fun _ ↦ by dsimp [G_d]; positivity)
                      (Eventually.of_forall fun _ ht ↦ ⟨ht.1, lt_trans ht.2 (by linarith [hx.2])⟩)
      have hint_rhs : IntegrableOn (fun τ ↦ (x - a₀) * ∫ t in Ioo a₀ b₀, G_d (t, τ))
          (Ioo 0 (2 * Real.pi)) volume := by
        have hi : Integrable G_d (μx0.prod μτ) := by
          dsimp [μx0, μτ]; rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
        simpa only [IntegrableOn, μx0, μτ] using hi.integral_prod_right.const_mul (x - a₀)
      calc ∫ τ in Ioo 0 (2 * Real.pi),
            ((φ : ℂ → ℝ) (Complex.exp ((x : ℂ) + (τ : ℂ) * I))) ^ 2
          ≤ ∫ τ in Ioo 0 (2 * Real.pi), (x - a₀) * ∫ t in Ioo a₀ b₀, G_d (t, τ) :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_rhs
              ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hinner))
        _ = (x - a₀) * ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by
            rw [integral_const_mul, hGd_fubini]
    calc ∫ x in Ioo a₀ (a₀ + η),
          ∫ τ in Ioo 0 (2 * Real.pi),
            ((φ : ℂ → ℝ) (Complex.exp ((x : ℂ) + (τ : ℂ) * I))) ^ 2
        ≤ ∫ x in Ioo a₀ (a₀ + η),
            (x - a₀) * ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            ((by fun_prop : Continuous fun x : ℝ ↦
              (x - a₀) * ‖TauCeti.W1p.gradient
                (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2).continuousOn
                        |>.integrableOn_Icc.mono_set
              Ioo_subset_Icc_self)
            ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hpt))
      _ = (∫ x in a₀..(a₀ + η), (x - a₀)) *
            ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by
          rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by linarith)]
      _ = (η ^ 2 / 2) * ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by
          rw [integral_sub_const_eq_sq_div_two]
  · have hcongr_R : (∫ p in S_right,
        (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)
          (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2) =
        ∫ p in S_right, ((φ : ℂ → ℝ) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 := by
      refine setIntegral_congr_ae
        (measurableSet_Ioo.prod measurableSet_Ioo : MeasurableSet S_right) ?_
      exact (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo : MeasurableSet S_right)).mp
        ((ae_restrict_of_ae_restrict_of_subset hS_right_sub hval_strip).mono fun p hp ↦ by rw [hp])
    rw [hcongr_R]
    have hint : Integrable (fun p : ℝ × ℝ ↦
        ((φ : ℂ → ℝ) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2) (μx2.prod μτ) := by
      rw [Measure.prod_restrict]
      exact (hφ_sq_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self
        Ioo_subset_Icc_self)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    change ∫ p, ((φ : ℂ → ℝ) (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 ∂(μx2.prod μτ) ≤ _
    rw [MeasureTheory.integral_prod _ hint]
    have hpt : ∀ x ∈ Ioo (b₀ - η) b₀,
        (∫ τ in Ioo 0 (2 * Real.pi),
          ((φ : ℂ → ℝ) (Complex.exp ((x : ℂ) + (τ : ℂ) * I))) ^ 2) ≤
          (b₀ - x) * ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by
      intro x hx
      have hinner : ∀ τ ∈ Ioo 0 (2 * Real.pi),
          ((φ : ℂ → ℝ) (Complex.exp ((x : ℂ) + (τ : ℂ) * I))) ^ 2 ≤
            (b₀ - x) * ∫ t in Ioo a₀ b₀, G_d (t, τ) := fun τ _ ↦ by
        let df : ℝ → ℝ := fun t ↦
          fderiv ℝ (φ : ℂ → ℝ) (Complex.exp ((t : ℂ) + (τ : ℂ) * I))
            (Complex.exp ((t : ℂ) + (τ : ℂ) * I))
        have hdf_cont : Continuous df :=
          isBoundedBilinearMap_apply.continuous.comp
            (((hφ_cd.continuous_fderiv (by simp)).comp (by fun_prop)).prodMk (by fun_prop))
        have hftc : (∫ t in x..b₀, (-df t)) =
            (φ : ℂ → ℝ) (Complex.exp ((x : ℂ) + (τ : ℂ) * I)) := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun t : ℝ ↦ -(φ : ℂ → ℝ) (Complex.exp ((t : ℂ) + (τ : ℂ) * I)))
            (fun t _ ↦ (hslice_deriv τ t).neg) (hdf_cont.neg.intervalIntegrable x b₀),
            hφ_boundary b₀ τ (Or.inr rfl)]
          ring
        calc ((φ : ℂ → ℝ) (Complex.exp ((x : ℂ) + (τ : ℂ) * I))) ^ 2
            = (∫ t in x..b₀, (-df t)) ^ 2 := by rw [hftc]
          _ ≤ (b₀ - x) * ∫ t in x..b₀, (-df t) ^ 2 :=
              sq_integral_le_sub_mul_integral_sq hx.2.le hdf_cont.neg.continuousOn
          _ ≤ (b₀ - x) * ∫ t in Ioo a₀ b₀, G_d (t, τ) := by
              refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hx.2.le)
              rw [intervalIntegral.integral_of_le hx.2.le, integral_Ioc_eq_integral_Ioo]
              calc ∫ t in Ioo x b₀, (-df t) ^ 2
                  ≤ ∫ t in Ioo x b₀, G_d (t, τ) :=
                    integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
                      ((hGd_cont.comp (continuous_id.prodMk
                        continuous_const)).continuousOn
                        |>.integrableOn_Icc.mono_set
                        Ioo_subset_Icc_self)
                      (Eventually.of_forall fun t ↦ by
                        dsimp only; rw [neg_sq]; exact hslice_deriv_sq t τ)
                _ ≤ ∫ t in Ioo a₀ b₀, G_d (t, τ) :=
                    setIntegral_mono_set
                      ((hGd_cont.comp (continuous_id.prodMk
                        continuous_const)).continuousOn
                        |>.integrableOn_Icc.mono_set
                        Ioo_subset_Icc_self)
                      (Eventually.of_forall fun _ ↦ by dsimp [G_d]; positivity)
                      (Eventually.of_forall fun _ ht ↦ ⟨lt_trans (by linarith [hx.1]) ht.1, ht.2⟩)
      have hint_rhs : IntegrableOn (fun τ ↦ (b₀ - x) * ∫ t in Ioo a₀ b₀, G_d (t, τ))
          (Ioo 0 (2 * Real.pi)) volume := by
        have hi : Integrable G_d (μx0.prod μτ) := by
          dsimp [μx0, μτ]; rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
        simpa only [IntegrableOn, μx0, μτ] using hi.integral_prod_right.const_mul (b₀ - x)
      calc ∫ τ in Ioo 0 (2 * Real.pi),
            ((φ : ℂ → ℝ) (Complex.exp ((x : ℂ) + (τ : ℂ) * I))) ^ 2
          ≤ ∫ τ in Ioo 0 (2 * Real.pi), (b₀ - x) * ∫ t in Ioo a₀ b₀, G_d (t, τ) :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_rhs
              ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hinner))
        _ = (b₀ - x) * ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by
            rw [integral_const_mul, hGd_fubini]
    calc ∫ x in Ioo (b₀ - η) b₀,
          ∫ τ in Ioo 0 (2 * Real.pi),
            ((φ : ℂ → ℝ) (Complex.exp ((x : ℂ) + (τ : ℂ) * I))) ^ 2
        ≤ ∫ x in Ioo (b₀ - η) b₀,
            (b₀ - x) * ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            ((by fun_prop : Continuous fun x : ℝ ↦
              (b₀ - x) * ‖TauCeti.W1p.gradient
                (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2).continuousOn
                        |>.integrableOn_Icc.mono_set
              Ioo_subset_Icc_self)
            ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hpt))
      _ = (∫ x in (b₀ - η)..b₀, (b₀ - x)) *
            ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by
          rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by linarith)]
      _ = (η ^ 2 / 2) * ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 := by
          rw [integral_const_sub_eq_sq_div_two]

/-- Distance from a nonzero complex number $w$ to its radial projection $(R / |w|) w$. -/
theorem radial_proj_dist_eq {w : ℂ} (hw : w ≠ 0) (R : ℝ) :
    ‖w - ((R / ‖w‖ : ℝ) : ℂ) * w‖ = |‖w‖ - R| := by
  have h1 : w - ((R / ‖w‖ : ℝ) : ℂ) * w = ((1 - R / ‖w‖ : ℝ) : ℂ) * w := by
    push_cast; ring
  calc ‖w - ((R / ‖w‖ : ℝ) : ℂ) * w‖
      = |1 - R / ‖w‖| * ‖w‖ := by rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ = |1 - R / ‖w‖| * |‖w‖| := by rw [abs_of_pos (norm_pos_iff.mpr hw)]
    _ = |(1 - R / ‖w‖) * ‖w‖| := (abs_mul _ _).symm
    _ = |‖w‖ - R| := by rw [sub_mul, one_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw)]

/-- Identity $\mathrm{Im}(z \overline{w}) = |w|^2 \mathrm{Im}(z / w)$ for $w \neq 0$. -/
theorem im_mul_conj_eq_norm_sq_mul_im_div (z : ℂ) {w : ℂ} (hw : w ≠ 0) :
    (z * starRingEnd ℂ w).im = ‖w‖ ^ 2 * (z / w).im := by
  have hdiv : z / w = ((‖w‖ ^ 2)⁻¹ : ℝ) • (z * starRingEnd ℂ w) := by
    rw [div_eq_mul_inv, Complex.inv_def, normSq_eq_norm_sq, real_smul, Complex.ofReal_inv,
      Complex.ofReal_pow]
    ring
  rw [hdiv, smul_im, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw))]

/-- Determinant of $A \circ D\exp(x + i\tau)$ equals $e^{2x} \det A$. -/
theorem clm_det_comp_fderiv_exp (A : ℂ →L[ℝ] ℂ) (x τ : ℝ) :
    (A.comp (fderiv ℝ Complex.exp ((x : ℂ) + (τ : ℂ) * I))).det =
      Real.exp (2 * x) * A.det := by
  let w : ℂ := (x : ℂ) + (τ : ℂ) * I
  have hexp0 : HasDerivAt Complex.exp (Complex.exp w) w := Complex.hasDerivAt_exp w
  have hexp : fderiv ℝ Complex.exp w =
      ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp w)) :=
    (hexp0.hasFDerivAt.restrictScalars ℝ).fderiv
  have h1 : (A.comp (fderiv ℝ Complex.exp w)) 1 =
      (Complex.exp w).re • A 1 + (Complex.exp w).im • A I := by
    rw [hexp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
    have hsplit : Complex.exp w =
        ((Complex.exp w).re : ℝ) • (1 : ℂ) + ((Complex.exp w).im : ℝ) • I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    conv_lhs => rw [hsplit]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hI : (A.comp (fderiv ℝ Complex.exp w)) I =
      (-(Complex.exp w).im) • A 1 + (Complex.exp w).re • A I := by
    rw [hexp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    have hmul : I * Complex.exp w =
        (-(Complex.exp w).im : ℝ) • (1 : ℂ) + ((Complex.exp w).re : ℝ) • I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    rw [hmul, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hnorm : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = Real.exp (2 * x) := by
    have hsq : ‖Complex.exp w‖ ^ 2 = (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [← hsq, norm_exp_strip x τ, ← Real.exp_nat_mul]
    ring_nf
  rw [clm_det_planar, clm_det_planar, h1, hI]
  simp only [add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  rw [← hnorm]
  ring

/-- Cauchy–Schwarz inequality $(\int_S |f||g|)^2 \le (\int_S f^2)(\int_S g^2)$ on planar sets. -/
theorem cauchy_schwarz_setIntegral_mul {S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict S))
    (hg_meas : AEStronglyMeasurable g (volume.restrict S))
    (hf_sq : IntegrableOn (fun p ↦ (f p) ^ 2) S volume)
    (hg_sq : IntegrableOn (fun p ↦ (g p) ^ 2) S volume) :
    (∫ p in S, |f p| * |g p|) ^ 2 ≤ (∫ p in S, (f p) ^ 2) * (∫ p in S, (g p) ^ 2) := by
  set A := ∫ p in S, (f p) ^ 2
  set B := ∫ p in S, (g p) ^ 2
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hf0 : ∀ᵐ p ∂volume.restrict S, f p = 0 := by
      have hsq0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hf_sq).mp hA0.symm
      filter_upwards [hsq0] with p hp
      exact sq_eq_zero_iff.mp hp
    have hfg0 : (∫ p in S, |f p| * |g p|) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hf0] with p hp
      simp [hp]
    rw [hfg0, ← hA0]
    simp
  · rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
    · have hg0 : ∀ᵐ p ∂volume.restrict S, g p = 0 := by
        have hsq0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
          hg_sq).mp hB0.symm
        filter_upwards [hsq0] with p hp
        exact sq_eq_zero_iff.mp hp
      have hfg0 : (∫ p in S, |f p| * |g p|) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hg0] with p hp
        simp [hp]
      rw [hfg0, ← hB0]
      simp
    · let t : ℝ := Real.sqrt (Real.sqrt B / Real.sqrt A)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos (Real.sqrt_pos.mpr hB_pos)
        (Real.sqrt_pos.mpr hA_pos))
      have ht_sq : t ^ 2 = Real.sqrt B / Real.sqrt A :=
        Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hint_fg : IntegrableOn (fun p ↦ |f p| * |g p|) S volume := by
        refine Integrable.mono' ((hf_sq.const_mul ((1 / 2 : ℝ) * t ^ 2)).add
          (hg_sq.const_mul ((1 / 2 : ℝ) * t⁻¹ ^ 2)))
          (hf_meas.norm.mul hg_meas.norm) (Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        have hsq0 : 0 ≤ (t * |f p| - t⁻¹ * |g p|) ^ 2 := sq_nonneg _
        have hmul1 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht_pos.ne'
        calc |f p| * |g p| = (t * t⁻¹) * (|f p| * |g p|) := by rw [hmul1, one_mul]
          _ = (t * |f p|) * (t⁻¹ * |g p|) := by ring
          _ ≤ (1 / 2 : ℝ) * t ^ 2 * (f p) ^ 2 + (1 / 2 : ℝ) * t⁻¹ ^ 2 * (g p) ^ 2 := by
              nlinarith [sq_abs (f p), sq_abs (g p)]
      have hle : ∫ p in S, |f p| * |g p| ≤ Real.sqrt (A * B) := by
        calc ∫ p in S, |f p| * |g p|
            ≤ ∫ p in S, ((1 / 2 : ℝ) * t ^ 2 * (f p) ^ 2 +
                (1 / 2 : ℝ) * t⁻¹ ^ 2 * (g p) ^ 2) := by
              refine integral_mono hint_fg
                ((hf_sq.const_mul _).add (hg_sq.const_mul _)) fun p ↦ ?_
              have hsq0 : 0 ≤ (t * |f p| - t⁻¹ * |g p|) ^ 2 := sq_nonneg _
              have hmul1 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht_pos.ne'
              calc |f p| * |g p| = (t * t⁻¹) * (|f p| * |g p|) := by rw [hmul1, one_mul]
                _ = (t * |f p|) * (t⁻¹ * |g p|) := by ring
                _ ≤ (1 / 2 : ℝ) * t ^ 2 * (f p) ^ 2 + (1 / 2 : ℝ) * t⁻¹ ^ 2 * (g p) ^ 2 := by
                    nlinarith [sq_abs (f p), sq_abs (g p)]
          _ = (1 / 2 : ℝ) * t ^ 2 * A + (1 / 2 : ℝ) * t⁻¹ ^ 2 * B := by
              rw [integral_add (hf_sq.const_mul _) (hg_sq.const_mul _),
                integral_const_mul, integral_const_mul]
          _ = (1 / 2 : ℝ) * (Real.sqrt B / Real.sqrt A) * (Real.sqrt A) ^ 2 +
                (1 / 2 : ℝ) * (Real.sqrt B / Real.sqrt A)⁻¹ * (Real.sqrt B) ^ 2 := by
              rw [inv_pow, ht_sq, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
          _ = Real.sqrt A * Real.sqrt B := by
              field_simp [(Real.sqrt_pos.mpr hA_pos).ne', (Real.sqrt_pos.mpr hB_pos).ne']
              ring
          _ = Real.sqrt (A * B) := (Real.sqrt_mul hA_nn B).symm
      calc (∫ p in S, |f p| * |g p|) ^ 2 ≤ (Real.sqrt (A * B)) ^ 2 :=
            pow_le_pow_left₀ (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
              hle 2
        _ = A * B := Real.sq_sqrt (mul_nonneg hA_nn hB_nn)

/-- Selection of a point $x \in E \cap (a, b)$ whose value $|g(x)|$ is at most the interval
average $(b - a)^{-1} \int_a^b |g(t)| \, dt$. -/
theorem exists_mem_inter_Ioo_abs_le_avg {E : Set ℝ} {a b : ℝ} (hab : a < b)
    (hE : ∀ᵐ x ∂volume.restrict (Ioo a b), x ∈ E) {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Ioo a b) volume) :
    ∃ x ∈ E ∩ Ioo a b, |g x| ≤ (b - a)⁻¹ * ∫ t in Ioo a b, |g t| := by
  let C : ℝ := (b - a)⁻¹ * ∫ t in Ioo a b, |g t|
  by_contra hnot
  push Not at hnot
  have hae_gt : ∀ᵐ x ∂volume.restrict (Ioo a b), C < |g x| := by
    filter_upwards [hE, ae_restrict_mem measurableSet_Ioo] with x hxE hxI
    exact hnot x ⟨hxE, hxI⟩
  have hpos_meas : volume.restrict (Ioo a b) ≠ 0 := by
    simp only [ne_eq, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero,
      tsub_le_iff_right, zero_add, not_le]
    exact hab
  have : NeBot (ae (volume.restrict (Ioo a b))) := ae_neBot.mpr hpos_meas
  have hnorm_int : IntegrableOn (fun x ↦ |g x|) (Ioo a b) volume := by
    simpa only [IntegrableOn, Real.norm_eq_abs] using hg_int.norm
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ C) (Ioo a b) volume :=
    integrableOn_const (hs := by simp [Real.volume_Ioo])
  have hdiff_int : IntegrableOn (fun x ↦ |g x| - C) (Ioo a b) volume :=
    hnorm_int.sub hconst_int
  have hpos_int : 0 < ∫ x in Ioo a b, (|g x| - C) := by
    rw [integral_pos_iff_support_of_nonneg_ae (hae_gt.mono fun _ h ↦ sub_nonneg.mpr h.le) hdiff_int]
    have hsupp : Function.support (fun x ↦ |g x| - C) =ᵐ[volume.restrict (Ioo a b)] univ := by
      filter_upwards [hae_gt] with x hx
      simp [(sub_pos.mpr hx).ne']
    rw [measure_congr hsupp, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  rw [integral_sub hnorm_int hconst_int,
    setIntegral_const, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul] at hpos_int
  have hC_eq : (b - a) * C = ∫ t in Ioo a b, |g t| := by
    dsimp [C]; rw [mul_inv_cancel_left₀ (sub_ne_zero.mpr hab.ne')]
  linarith

end BoundaryStripDecay

end Papers.arxiv_2405_08902

end
