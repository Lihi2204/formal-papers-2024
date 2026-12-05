module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Li, "Analysis of The Limiting
   Spectral Distribution of Large Random Matrices of The Marčenko-Pastur Type",
   arXiv:2408.10068, https://arxiv.org/abs/2408.10068, DOI:
   https://doi.org/10.1142/S2010326325500078. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10068.Defs
public import TauCeti.Probability.Distributions.Semicircle.LocationScale
public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur
import Papers.arxiv_2408_10068.TechnicalLemmas
import TauCeti.Probability.Distributions.Semicircle.ResolventTransform
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import PaperLib.Probability.SpikedSampleCovariance.CompanionStieltjes
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Preliminary Results on the Non-Singular Set of the Baseline Spectral Law

Sufficient and necessary criteria for membership in the open non-singular set `nonsigSet B` of the
baseline distribution `B`, together with complete characterizations of `nonsigSet B` for finite
discrete measures, semicircular distributions, and Marčenko–Pastur laws with aspect parameter
exceeding `1`, proved under standard Lean axioms.

## Main declarations

* `mem_nonsigSet_of_restrict_eq_withDensity_contDiffOn`: local smooth (`C¹`) density criterion
  ensuring `x ∈ nonsigSet B`.
* `mem_nonsigSet_of_analyticAt_cdf`: analyticity of `ProbabilityTheory.cdf B` at `x` implies
  `x ∈ nonsigSet B`.
* `mem_nonsigSet_of_notMem_support`, `notMem_nonsigSet_of_singleton_pos`,
  `notMem_nonsigSet_of_not_continuousAt_cdf`, `notMem_nonsigSet_of_tendsto_density_atTop`:
  complement-of-support inclusion, exclusion of atoms and discontinuity points of the cumulative
  distribution function, and exclusion of density poles.
* `nonsigSet_finset_sum_dirac`, `isProbabilityMeasure_finset_sum_dirac`: exact characterization
  `nonsigSet B = (τ '' s)ᶜ` for finite discrete measures with positive weights.
* `nonsigSet_semicircleReal`, `not_analyticAt_cdf_semicircleReal_add`,
  `not_analyticAt_cdf_semicircleReal_sub`, `not_analyticAt_cdf_semicircleReal_zero_one_two`,
  `not_analyticAt_semicircleDensity_edges`: `nonsigSet (semicircleReal a v) = Set.univ` for `0 < v`
  and non-analyticity at the spectral edges, showing analyticity of the cumulative distribution
  function is not necessary for membership in `nonsigSet`.
* `nonsigSet_marchenkoPasturMeasure_of_one_lt`, `analyticAt_marchenkoPasturDensity_of_pos`:
  `nonsigSet (marchenkoPasturMeasure lam) = ({0} : Set ℝ)ᶜ` for `1 < lam` and analyticity of the
  Marčenko–Pastur density wherever it is positive.

## Source correspondence

* `\label{lemma:element_of_D}` (`draft.tex:311-314`): `mem_nonsigSet_of_analyticAt_cdf`.
* Support, smooth-density, pole, and discontinuity criteria (`draft.tex:316-317`):
  `mem_nonsigSet_of_notMem_support`, `mem_nonsigSet_of_restrict_eq_withDensity_contDiffOn`,
  `notMem_nonsigSet_of_tendsto_density_atTop`, `notMem_nonsigSet_of_singleton_pos`,
  `notMem_nonsigSet_of_not_continuousAt_cdf`.
* Representative examples (i), (ii), (iii) (`draft.tex:318-323`):
  `nonsigSet_finset_sum_dirac`, `isProbabilityMeasure_finset_sum_dirac`,
  `nonsigSet_semicircleReal`, `not_analyticAt_cdf_semicircleReal_add`,
  `not_analyticAt_cdf_semicircleReal_sub`, `not_analyticAt_cdf_semicircleReal_zero_one_two`,
  `not_analyticAt_semicircleDensity_edges`, `nonsigSet_marchenkoPasturMeasure_of_one_lt`,
  `analyticAt_marchenkoPasturDensity_of_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_10068

open Filter MeasureTheory ProbabilityTheory Complex Set
open scoped Topology NNReal ENNReal BigOperators

/-! ### Principal-value kernel bounds and smooth local density criterion -/

private theorem resolvent_real_eq (z : ℂ) (τ : ℝ) :
    resolvent (R := ℝ) z τ = ((τ : ℂ) - z)⁻¹ := by
  rw [resolvent, Ring.inverse_eq_inv', Algebra.algebraMap_eq_smul_one, real_smul, mul_one]

private theorem inv_ofReal_sub_mul_I_eq {η : ℝ} (hη : 0 < η) (t : ℝ) :
    ((t : ℂ) - (η : ℂ) * I)⁻¹ =
      ((t / (t ^ 2 + η ^ 2) : ℝ) : ℂ) + I * ((η / (t ^ 2 + η ^ 2) : ℝ) : ℂ) := by
  have hden_ne : (t ^ 2 + η ^ 2 : ℝ) ≠ 0 := (by positivity : 0 < t ^ 2 + η ^ 2).ne'
  set u := t / (t ^ 2 + η ^ 2); set v := η / (t ^ 2 + η ^ 2)
  apply inv_eq_of_mul_eq_one_right
  apply Complex.ext
  · simp; dsimp [u, v]; field_simp [hden_ne]
  · simp; dsimp [u, v]; field_simp [hden_ne]; ring

private theorem norm_pv_integral_le_pi {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    ‖∫ t in (-a)..a, (((t : ℂ) - (η : ℂ) * I)⁻¹)‖ ≤ Real.pi := by
  simp_rw [inv_ofReal_sub_mul_I_eq hη]
  have hcont₁ : Continuous (fun t : ℝ ↦ ((t / (t ^ 2 + η ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_id.div (continuous_id.pow 2 |>.add continuous_const) fun t ↦ by positivity)
  have hcont₂ : Continuous (fun t : ℝ ↦ I * ((η / (t ^ 2 + η ^ 2) : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.div (continuous_id.pow 2 |>.add continuous_const) fun t ↦ by positivity))
  rw [intervalIntegral.integral_add (hcont₁.intervalIntegrable _ _)
    (hcont₂.intervalIntegrable _ _)]
  have hodd_real : (∫ t in (-a)..a, t / (t ^ 2 + η ^ 2)) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -a) (b := a)
      (f := fun t : ℝ ↦ t / (t ^ 2 + η ^ 2))
    simp only [neg_neg, neg_sq] at hcomp
    have hneg : (∫ t in (-a)..a, -t / (t ^ 2 + η ^ 2)) =
        -(∫ t in (-a)..a, t / (t ^ 2 + η ^ 2)) := by
      simp_rw [neg_div]; exact intervalIntegral.integral_neg
    rw [hneg] at hcomp; linarith
  have hodd : (∫ t in (-a)..a, ((t / (t ^ 2 + η ^ 2) : ℝ) : ℂ)) = 0 := by
    rw [intervalIntegral.integral_ofReal, hodd_real, Complex.ofReal_zero]
  have heven_real : (∫ t in (-a)..a, η / (t ^ 2 + η ^ 2)) =
      Real.arctan (a / η) - Real.arctan ((-a) / η) := by
    simpa [sub_eq_neg_add] using Real.integral_div_sub_sq_add_sq (-a) a 0 η
  have heven_nonneg : 0 ≤ ∫ t in (-a)..a, η / (t ^ 2 + η ^ 2) :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ by positivity
  have heven_le : (∫ t in (-a)..a, η / (t ^ 2 + η ^ 2)) ≤ Real.pi := by
    rw [heven_real, neg_div, Real.arctan_neg, sub_neg_eq_add]
    linarith [Real.arctan_lt_pi_div_two (a / η)]
  rw [hodd, zero_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg heven_nonneg]
  exact heven_le

/-- If `B` agrees on `(x - 2r, x + 2r)` (`r > 0`) with a nonnegative `C¹` Lebesgue density `g`,
then `x ∈ nonsigSet B`. -/
theorem mem_nonsigSet_of_restrict_eq_withDensity_contDiffOn {B : Measure ℝ} [IsFiniteMeasure B]
    {x r : ℝ} {g : ℝ → ℝ} (hr : 0 < r)
    (hB : B.restrict (Ioo (x - 2 * r) (x + 2 * r)) =
      (volume.restrict (Ioo (x - 2 * r) (x + 2 * r))).withDensity (fun t ↦ ENNReal.ofReal (g t)))
    (hg_nn : ∀ t ∈ Ioo (x - 2 * r) (x + 2 * r), 0 ≤ g t)
    (hg : ContDiffOn ℝ 1 g (Ioo (x - 2 * r) (x + 2 * r))) :
    x ∈ nonsigSet B := by
  set U := Ioo (x - 2 * r) (x + 2 * r)
  set K := Icc (x - 3 * r / 2) (x + 3 * r / 2)
  have hKU : K ⊆ U := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hg_cont : ContinuousOn g K := hg.continuousOn.mono hKU
  have hd_cont : ContinuousOn (deriv g) K :=
    (hg.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hKU
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
  set M₀ := max M 0
  set L : ℝ≥0 := Real.toNNReal L₀
  have hLip : LipschitzOnWith L g K := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      (convex_Icc _ _)
    · exact (hg.contDiffAt (Ioo_mem_nhds (hKU ht).1 (hKU ht).2)).differentiableAt one_ne_zero
    · rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hL₀ t ht).trans (Real.le_coe_toNNReal L₀)
  rw [mem_nonsigSet_iff]
  refine ⟨r / 2, half_pos hr, (2 / r) * B.real Set.univ + (L : ℝ) * r + M₀ * Real.pi,
    fun z hz ↦ ?_⟩
  rw [mem_upperHalfNhd_iff] at hz
  rcases hz with ⟨hz_norm, hz_im⟩
  set ξ := z.re
  set η := z.im
  have hξx : |ξ - x| ≤ r / 2 := by
    have hre : (z - (x : ℂ)).re = ξ - x := by simp [ξ]
    exact (hre ▸ Complex.abs_re_le_norm (z - (x : ℂ))).trans hz_norm
  set J := Ioo (ξ - r / 2) (ξ + r / 2)
  have hIccK : Icc (ξ - r / 2) (ξ + r / 2) ⊆ K := fun t ht ↦
    ⟨by linarith [ht.1, (abs_le.mp hξx).1], by linarith [ht.2, (abs_le.mp hξx).2]⟩
  have hJK : J ⊆ K := Ioo_subset_Icc_self.trans hIccK
  have hJU : J ⊆ U := hJK.trans hKU
  have hξK : ξ ∈ K := ⟨by linarith [(abs_le.mp hξx).1], by linarith [(abs_le.mp hξx).2]⟩
  rw [resolventTransform_apply,
    ← MeasureTheory.integral_add_compl (s := J) measurableSet_Ioo
      (MeasureTheory.integrable_resolvent_of_im_ne_zero hz_im.ne')]
  have hout : ‖∫ τ in Jᶜ, resolvent (R := ℝ) z τ ∂B‖ ≤ (2 / r) * B.real Set.univ := by
    have hbound : ∀ᵐ τ ∂B.restrict Jᶜ, ‖resolvent (R := ℝ) z τ‖ ≤ 2 / r := by
      rw [ae_restrict_iff' measurableSet_Ioo.compl]
      refine ae_of_all _ fun τ hτ ↦ ?_
      have hdist : r / 2 ≤ |τ - ξ| := by
        by_contra hlt
        push Not at hlt
        exact hτ ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
      have hre_le : |τ - ξ| ≤ ‖(τ : ℂ) - z‖ := by
        have hre : ((τ : ℂ) - z).re = τ - ξ := by simp [ξ]
        exact hre ▸ Complex.abs_re_le_norm ((τ : ℂ) - z)
      rw [resolvent_real_eq, norm_inv]
      have hpos : 0 < r / 2 := half_pos hr
      exact (inv_anti₀ hpos (hdist.trans hre_le)).trans_eq (by ring)
    exact (MeasureTheory.norm_integral_le_of_norm_le_const hbound).trans
      (mul_le_mul_of_nonneg_left
        (by rw [Measure.real_def, Measure.restrict_apply_univ]
            exact measureReal_mono (subset_univ _))
        (by positivity))
  have hin_eq : (∫ τ in J, resolvent (R := ℝ) z τ ∂B) =
      ∫ τ in (ξ - r / 2)..(ξ + r / 2), (g τ : ℂ) * (((τ : ℂ) - z)⁻¹) := by
    have hrest : B.restrict J =
        (volume.restrict J).withDensity (fun t ↦ ENNReal.ofReal (g t)) := by
      calc B.restrict J = (B.restrict U).restrict J :=
            (Measure.restrict_restrict_of_subset hJU).symm
        _ = ((volume.restrict U).withDensity (fun t ↦ ENNReal.ofReal (g t))).restrict J := by
            rw [hB]
        _ = ((volume.restrict U).restrict J).withDensity (fun t ↦ ENNReal.ofReal (g t)) :=
            MeasureTheory.restrict_withDensity measurableSet_Ioo _
        _ = (volume.restrict J).withDensity (fun t ↦ ENNReal.ofReal (g t)) := by
            rw [Measure.restrict_restrict_of_subset hJU]
    have hg_meas : AEMeasurable (fun t ↦ ENNReal.ofReal (g t)) (volume.restrict J) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((hg_cont.mono hJK).aestronglyMeasurable measurableSet_Ioo).aemeasurable
    rw [hrest, integral_withDensity_eq_integral_toReal_smul₀ hg_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : ∫ τ in J, (ENNReal.ofReal (g τ)).toReal • resolvent (R := ℝ) z τ =
        ∫ τ in J, (g τ : ℂ) * (((τ : ℂ) - z)⁻¹) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      rw [ENNReal.toReal_ofReal (hg_nn τ (hJU hτ)), resolvent_real_eq, real_smul]
    rw [hcongr, intervalIntegral.integral_of_le (by linarith),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hin : ‖∫ τ in J, resolvent (R := ℝ) z τ ∂B‖ ≤ (L : ℝ) * r + M₀ * Real.pi := by
    rw [hin_eq]
    have huIcc : uIcc (ξ - r / 2) (ξ + r / 2) = Icc (ξ - r / 2) (ξ + r / 2) :=
      uIcc_of_le (by linarith)
    have hne : ∀ τ : ℝ, (τ : ℂ) - z ≠ 0 := fun τ h0 ↦ by
      have him := congrArg Complex.im h0; simp at him; linarith
    have hcont_inv : Continuous (fun τ : ℝ ↦ (((τ : ℂ) - z)⁻¹)) :=
      (Complex.continuous_ofReal.sub continuous_const).inv₀ hne
    have hcont_diff : ContinuousOn
        (fun τ : ℝ ↦ ((g τ - g ξ : ℝ) : ℂ) * (((τ : ℂ) - z)⁻¹))
        (uIcc (ξ - r / 2) (ξ + r / 2)) := by
      rw [huIcc]
      exact (Complex.continuous_ofReal.comp_continuousOn
        ((hg_cont.mono hIccK).sub continuousOn_const)).mul hcont_inv.continuousOn
    have hcont_pv : Continuous (fun τ : ℝ ↦ (g ξ : ℂ) * (((τ : ℂ) - z)⁻¹)) :=
      continuous_const.mul hcont_inv
    have hsplit : (∫ τ in (ξ - r / 2)..(ξ + r / 2), (g τ : ℂ) * (((τ : ℂ) - z)⁻¹)) =
        (∫ τ in (ξ - r / 2)..(ξ + r / 2), ((g τ - g ξ : ℝ) : ℂ) * (((τ : ℂ) - z)⁻¹)) +
        (∫ τ in (ξ - r / 2)..(ξ + r / 2), (g ξ : ℂ) * (((τ : ℂ) - z)⁻¹)) := by
      rw [← intervalIntegral.integral_add hcont_diff.intervalIntegrable
        (hcont_pv.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      push_cast; ring
    rw [hsplit]
    have hdiff_le :
        ‖∫ τ in (ξ - r / 2)..(ξ + r / 2), ((g τ - g ξ : ℝ) : ℂ) * (((τ : ℂ) - z)⁻¹)‖ ≤
          (L : ℝ) * r := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (L : ℝ)) fun τ hτ ↦
        ?_).trans_eq ?_
      · have hτK : τ ∈ K := hIccK (Ioc_subset_Icc_self (by rwa [uIoc_of_le (by linarith)] at hτ))
        have hlip_τ : |g τ - g ξ| ≤ (L : ℝ) * |τ - ξ| := by
          simpa [Real.dist_eq] using lipschitzOnWith_iff_dist_le_mul.mp hLip τ hτK ξ hξK
        have hre_le : |τ - ξ| ≤ ‖(τ : ℂ) - z‖ := by
          have hre : ((τ : ℂ) - z).re = τ - ξ := by simp [ξ]
          exact hre ▸ Complex.abs_re_le_norm ((τ : ℂ) - z)
        have hnorm_pos : 0 < ‖(τ : ℂ) - z‖ := norm_pos_iff.mpr (hne τ)
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, ← div_eq_mul_inv,
          div_le_iff₀ hnorm_pos]
        exact hlip_τ.trans (mul_le_mul_of_nonneg_left hre_le L.coe_nonneg)
      · rw [show ξ + r / 2 - (ξ - r / 2) = r by ring, abs_of_pos hr]
    have hpv_le :
        ‖∫ τ in (ξ - r / 2)..(ξ + r / 2), (g ξ : ℂ) * (((τ : ℂ) - z)⁻¹)‖ ≤ M₀ * Real.pi := by
      rw [intervalIntegral.integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hz_eq : ∀ τ : ℝ, (τ : ℂ) - z = ((τ - ξ : ℝ) : ℂ) - (η : ℂ) * I := fun τ ↦ by
        rw [Complex.ofReal_sub]
        conv_lhs => rw [← Complex.re_add_im z]
        dsimp [ξ, η]
        ring
      simp_rw [hz_eq]
      have hshift := intervalIntegral.integral_comp_sub_right
        (a := ξ - r / 2) (b := ξ + r / 2) (f := fun t : ℝ ↦ (((t : ℂ) - (η : ℂ) * I)⁻¹)) ξ
      have ha_sub : ξ - r / 2 - ξ = -(r / 2) := by ring
      have hb_sub : ξ + r / 2 - ξ = r / 2 := by ring
      rw [hshift, ha_sub, hb_sub]
      have hgξ : |g ξ| ≤ M₀ := (hM ξ hξK).trans (le_max_left M 0)
      exact mul_le_mul hgξ (norm_pv_integral_le_pi (half_pos hr) hz_im) (norm_nonneg _)
        (le_max_right M 0)
    exact (norm_add_le _ _).trans (add_le_add hdiff_le hpv_le)
  calc ‖(∫ τ in J, resolvent (R := ℝ) z τ ∂B) + (∫ τ in Jᶜ, resolvent (R := ℝ) z τ ∂B)‖
      ≤ ‖∫ τ in J, resolvent (R := ℝ) z τ ∂B‖ + ‖∫ τ in Jᶜ, resolvent (R := ℝ) z τ ∂B‖ :=
        norm_add_le _ _
    _ ≤ ((L : ℝ) * r + M₀ * Real.pi) + (2 / r) * B.real Set.univ := add_le_add hin hout
    _ = (2 / r) * B.real Set.univ + (L : ℝ) * r + M₀ * Real.pi := by ring

/-- If the cumulative distribution function `ProbabilityTheory.cdf B` of a probability measure `B`
is real-analytic at `x`, then `x ∈ nonsigSet B`. -/
theorem mem_nonsigSet_of_analyticAt_cdf {B : Measure ℝ} [IsProbabilityMeasure B] {x : ℝ}
    (h : AnalyticAt ℝ (ProbabilityTheory.cdf B) x) :
    x ∈ nonsigSet B := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp h.eventually_analyticAt
  set r := R / 4
  have hr : 0 < r := by positivity
  set W := Ioo (x - 3 * r) (x + 3 * r)
  have hW_sub : W ⊆ Metric.ball x R := by
    intro t ht
    dsimp [W, r] at ht
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hana : AnalyticOnNhd ℝ (ProbabilityTheory.cdf B) W := fun t ht ↦ hball (hW_sub ht)
  have hcd2 : ContDiffOn ℝ 2 (ProbabilityTheory.cdf B) W := hana.contDiffOn_of_completeSpace
  set g := deriv (ProbabilityTheory.cdf B)
  have hg_cd1 : ContDiffOn ℝ 1 g W :=
    hcd2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t ↦ (ProbabilityTheory.monotone_cdf B).deriv_nonneg
  set c := x - 2 * r
  set d := x + 2 * r
  have hcdW : Icc c d ⊆ W := by
    intro t ht
    dsimp [c, d] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hrest_Ioc : B.restrict (Ioc c d) =
      (volume.restrict (Ioc c d)).withDensity (fun t ↦ ENNReal.ofReal (g t)) := by
    refine MeasureTheory.Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
    have hinter : Ioc a b ∩ Ioc c d = Ioc (max a c) (min b d) := by
      ext t; simp [max_lt_iff, le_min_iff]; tauto
    rw [Measure.restrict_apply measurableSet_Ioc,
      withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, hinter]
    set u := max a c
    set v := min b d
    by_cases huv : u < v
    · have huv_W : Icc u v ⊆ W := fun t ht ↦
        hcdW ⟨(le_max_right a c).trans ht.1, ht.2.trans (min_le_right b d)⟩
      have hB_uv : B (Ioc u v) = ENNReal.ofReal (cdf B v - cdf B u) := by
        conv_lhs => rw [← ProbabilityTheory.measure_cdf (μ := B)]
        rw [StieltjesFunction.measure_Ioc]
      have hftc : ∫ t in u..v, g t = cdf B v - cdf B u := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) ?_
        · rw [uIcc_of_le huv.le] at ht
          exact ((hcd2.contDiffAt (Ioo_mem_nhds (huv_W ht).1 (huv_W ht).2)).differentiableAt
            (by norm_num)).hasDerivAt
        · refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le huv.le]
          exact hg_cd1.continuousOn.mono huv_W
      have hint_uv : IntegrableOn g (Ioc u v) volume :=
        (hg_cd1.continuousOn.mono huv_W).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [hB_uv, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_uv
        (ae_of_all _ fun t ↦ hg_nn t), ← intervalIntegral.integral_of_le huv.le, hftc]
    · rw [Ioc_eq_empty huv, measure_empty, setLIntegral_empty]
  have hsub : Ioo c d ⊆ Ioc c d := Ioo_subset_Ioc_self
  have hrest_Ioo : B.restrict (Ioo c d) =
      (volume.restrict (Ioo c d)).withDensity (fun t ↦ ENNReal.ofReal (g t)) := by
    calc B.restrict (Ioo c d) = (B.restrict (Ioc c d)).restrict (Ioo c d) :=
          (Measure.restrict_restrict_of_subset hsub).symm
      _ = ((volume.restrict (Ioc c d)).withDensity (fun t ↦ ENNReal.ofReal (g t))).restrict
            (Ioo c d) := by rw [hrest_Ioc]
      _ = ((volume.restrict (Ioc c d)).restrict (Ioo c d)).withDensity
            (fun t ↦ ENNReal.ofReal (g t)) :=
          MeasureTheory.restrict_withDensity measurableSet_Ioo _
      _ = (volume.restrict (Ioo c d)).withDensity (fun t ↦ ENNReal.ofReal (g t)) := by
          rw [Measure.restrict_restrict_of_subset hsub]
  exact mem_nonsigSet_of_restrict_eq_withDensity_contDiffOn hr hrest_Ioo (fun t _ ↦ hg_nn t)
    (hg_cd1.mono (Ioo_subset_Icc_self.trans hcdW))

/-! ### Support, singleton-mass, discontinuity, and density-pole criteria -/

/-- Any real point outside the support of a finite measure `B` belongs to `nonsigSet B`. -/
theorem mem_nonsigSet_of_notMem_support {B : Measure ℝ} [IsFiniteMeasure B] {x : ℝ}
    (hx : x ∉ B.support) :
    x ∈ nonsigSet B := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp Measure.isOpen_compl_support x hx
  rw [mem_nonsigSet_iff]
  refine ⟨R / 2, half_pos hR, (2 / R) * B.real Set.univ, fun z hz ↦ ?_⟩
  rw [mem_upperHalfNhd_iff] at hz
  rw [resolventTransform_apply]
  refine MeasureTheory.norm_integral_le_of_norm_le_const ?_
  have hae : ∀ᵐ τ ∂B, τ ∈ B.support := by
    rw [ae_iff]
    exact Measure.measure_compl_support
  filter_upwards [hae] with τ hτ
  have hdist : R ≤ |τ - x| := by
    by_contra hlt
    push Not at hlt
    exact hball (by rwa [Metric.mem_ball, Real.dist_eq]) hτ
  have htri : |τ - x| ≤ ‖(τ : ℂ) - z‖ + ‖z - (x : ℂ)‖ := by
    have hn := norm_add_le ((τ : ℂ) - z) (z - (x : ℂ))
    rw [sub_add_sub_cancel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hn
    exact hn
  have hlow : R / 2 ≤ ‖(τ : ℂ) - z‖ := by linarith [hz.1]
  rw [resolvent_real_eq, norm_inv]
  exact (inv_anti₀ (half_pos hR) hlow).trans_eq (by ring)

/-- Any atom `x` with `0 < B.real {x}` of a probability measure `B` lies outside `nonsigSet B`. -/
theorem notMem_nonsigSet_of_singleton_pos {B : Measure ℝ} [IsProbabilityMeasure B] {x : ℝ}
    (hx : 0 < B.real {x}) :
    x ∉ nonsigSet B := by
  intro hmem
  obtain ⟨ε, hε, C, hC⟩ := mem_nonsigSet_iff.mp hmem
  set C₀ := max C 0
  have hlim_norm : Tendsto
      (fun y : ℝ ↦ ‖-I * (y : ℂ) * resolventTransform B ((x : ℂ) + (y : ℂ) * I)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 (B.real {x})) := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using
      (tendsto_neg_I_mul_stieltjes_singleton_mass (μ := B) x).norm
  have hzero : Tendsto (fun y : ℝ ↦ y * C₀) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hid : Tendsto (fun y : ℝ ↦ y) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi (0 : ℝ)))
    simpa using hid.mul_const C₀
  have hle_ev : ∀ᶠ (y : ℝ) in 𝓝[>] 0,
      ‖-I * (y : ℂ) * resolventTransform B ((x : ℂ) + (y : ℂ) * I)‖ ≤ y * C₀ := by
    filter_upwards [Ioo_mem_nhdsGT hε] with y hy
    have hz_mem : (x : ℂ) + (y : ℂ) * I ∈ upperHalfNhd x ε := by
      rw [mem_upperHalfNhd_iff]
      refine ⟨?_, by simp [hy.1]⟩
      rw [add_sub_cancel_left, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hy.1]
      exact hy.2.le
    rw [norm_mul, norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hy.1]
    exact mul_le_mul_of_nonneg_left ((hC _ hz_mem).trans (le_max_left C 0)) hy.1.le
  have hle : B.real {x} ≤ 0 := le_of_tendsto_of_tendsto hlim_norm hzero hle_ev
  linarith

/-- Any discontinuity point of `ProbabilityTheory.cdf B` lies outside `nonsigSet B`. -/
theorem notMem_nonsigSet_of_not_continuousAt_cdf {B : Measure ℝ} [IsProbabilityMeasure B]
    {x : ℝ} (hx : ¬ ContinuousAt (ProbabilityTheory.cdf B) x) :
    x ∉ nonsigSet B := by
  apply notMem_nonsigSet_of_singleton_pos
  have hmono : Monotone (ProbabilityTheory.cdf B) := ProbabilityTheory.monotone_cdf B
  have hne : Function.leftLim (ProbabilityTheory.cdf B) x ≠ ProbabilityTheory.cdf B x := by
    intro heq
    apply hx
    rw [hmono.continuousAt_iff_leftLim_eq_rightLim, (ProbabilityTheory.cdf B).rightLim_eq]
    exact heq
  have hle : Function.leftLim (ProbabilityTheory.cdf B) x ≤ ProbabilityTheory.cdf B x :=
    hmono.leftLim_le le_rfl
  have hpos : 0 < ProbabilityTheory.cdf B x - Function.leftLim (ProbabilityTheory.cdf B) x :=
    sub_pos.mpr (lt_of_le_of_ne hle hne)
  rw [Measure.real_def, ← ProbabilityTheory.measure_cdf (μ := B),
    StieltjesFunction.measure_singleton, ENNReal.toReal_ofReal hpos.le]
  exact hpos

/-- If a finite measure `B` has a Lebesgue density `f` with a pole `f(t) → +∞` as `t → x`
(`t ≠ x`), then `x ∉ nonsigSet B`. -/
theorem notMem_nonsigSet_of_tendsto_density_atTop {B : Measure ℝ} [IsFiniteMeasure B]
    {f : ℝ → ℝ} {x : ℝ}
    (hB : B = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)))
    (hf_meas : Measurable f)
    (hf_top : Tendsto f (𝓝[≠] x) atTop) :
    x ∉ nonsigSet B := by
  intro hmem
  obtain ⟨ε, hε, C, hC⟩ := mem_nonsigSet_iff.mp hmem
  set M := max C 0 + 1
  have hM_pos : 0 < M := by positivity
  have hev : {t : ℝ | M ≤ f t} ∈ 𝓝[≠] x := hf_top.eventually (eventually_ge_atTop M)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set η := min ε (δ / 2)
  have hη : 0 < η := lt_min hε (half_pos hδ)
  set z : ℂ := (x : ℂ) + (η : ℂ) * I
  have hz_mem : z ∈ upperHalfNhd x ε := by
    rw [mem_upperHalfNhd_iff]
    refine ⟨?_, by simp [z, hη]⟩
    rw [show z - (x : ℂ) = (η : ℂ) * I by simp [z], norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hη]
    exact min_le_left _ _
  have him_upper : (resolventTransform B z).im ≤ max C 0 :=
    (Complex.im_le_norm _).trans ((hC z hz_mem).trans (le_max_left C 0))
  have him_eq : (resolventTransform B z).im = ∫ τ : ℝ, η / ((τ - x) ^ 2 + η ^ 2) ∂B := by
    simpa [z] using MeasureTheory.im_resolventTransform (μ := B) (z := z)
  set K := fun τ : ℝ ↦ η / ((τ - x) ^ 2 + η ^ 2)
  have hK_cont : Continuous K :=
    continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      fun τ ↦ by positivity
  have hK_int : Integrable K B :=
    Integrable.of_bound hK_cont.aestronglyMeasurable η⁻¹ (ae_of_all _ fun τ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ K τ)]
      dsimp [K]
      rw [div_le_iff₀ (by positivity), le_inv_mul_iff₀ hη]
      nlinarith [sq_nonneg (τ - x)])
  have hset_le : ∫ τ in Ioo (x - η) (x + η), K τ ∂B ≤ ∫ τ, K τ ∂B :=
    setIntegral_le_integral hK_int (ae_of_all _ fun τ ↦ by dsimp [K]; positivity)
  have hw_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (f t)) := hf_meas.ennreal_ofReal
  have hwd_eq : ∫ τ in Ioo (x - η) (x + η), K τ ∂B =
      ∫ τ in Ioo (x - η) (x + η), (ENNReal.ofReal (f τ)).toReal * K τ := by
    rw [hB, setIntegral_withDensity_eq_setIntegral_toReal_smul hw_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) K measurableSet_Ioo]
    rfl
  have hae_ne : ∀ᵐ τ ∂volume.restrict (Ioo (x - η) (x + η)), τ ≠ x :=
    ae_restrict_of_ae (by rw [ae_iff]; convert Real.volume_singleton (a := x); simp)
  have hlow_int : M ≤ ∫ τ in Ioo (x - η) (x + η), (ENNReal.ofReal (f τ)).toReal * K τ := by
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ M * (2 * η)⁻¹) (Ioo (x - η) (x + η)) volume :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hfn_int : IntegrableOn (fun τ : ℝ ↦ (ENNReal.ofReal (f τ)).toReal * K τ)
        (Ioo (x - η) (x + η)) volume := by
      have hi := hK_int.integrableOn (s := Ioo (x - η) (x + η))
      rw [hB, IntegrableOn, MeasureTheory.restrict_withDensity measurableSet_Ioo] at hi
      exact (integrable_withDensity_iff_integrable_smul₀' hw_meas.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hi
    have hmono := setIntegral_mono_ae_restrict hconst_int hfn_int (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne] with τ hτ hne
      have hdist : τ ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hηδ : η < δ := (min_le_right ε (δ / 2)).trans_lt (half_lt_self hδ)
        exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hfτ : M ≤ f τ := hball ⟨hdist, hne⟩
      have hf_tr : M ≤ (ENNReal.ofReal (f τ)).toReal := by
        rwa [ENNReal.toReal_ofReal (hM_pos.le.trans hfτ)]
      have hK_low : (2 * η)⁻¹ ≤ K τ := by
        dsimp [K]
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : (τ - x) ^ 2 ≤ η ^ 2 := by nlinarith [hτ.1, hτ.2]
        nlinarith
      exact mul_le_mul hf_tr hK_low (by positivity) (hM_pos.le.trans hf_tr))
    have heval : ∫ _ in Ioo (x - η) (x + η), M * (2 * η)⁻¹ = M := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
        show x + η - (x - η) = 2 * η by ring, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      field_simp [hη.ne']
    exact heval ▸ hmono
  dsimp [M] at hlow_int
  linarith [him_upper, him_eq, hset_le, hwd_eq, hlow_int]

/-! ### Representative examples: discrete, semicircular, and Marčenko–Pastur laws -/

private theorem finset_sum_dirac_univ {ι : Type*} (s : Finset ι) (τ : ι → ℝ) (w : ι → ℝ≥0) :
    (∑ i ∈ s, (w i : ℝ≥0∞) • Measure.dirac (τ i)) Set.univ = ∑ i ∈ s, (w i : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, smul_apply,
      ih, measure_univ, smul_eq_mul, mul_one]

private theorem resolventTransform_finset_sum_dirac {ι : Type*} (s : Finset ι) (τ : ι → ℝ)
    (w : ι → ℝ≥0) {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform (∑ i ∈ s, (w i : ℝ≥0∞) • Measure.dirac (τ i)) z =
      ∑ i ∈ s, ((w i : ℝ) : ℂ) * (((τ i : ℂ) - z)⁻¹) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [resolventTransform_zero_measure]
  | @insert a s ha ih =>
    let _ : IsFiniteMeasure ((w a : ℝ≥0∞) • Measure.dirac (τ a)) := ⟨by simp⟩
    let _ : IsFiniteMeasure (∑ i ∈ s, (w i : ℝ≥0∞) • Measure.dirac (τ i)) :=
      ⟨by rw [finset_sum_dirac_univ]; exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.coe_lt_top⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha, resolventTransform_apply,
      integral_add_measure (MeasureTheory.integrable_resolvent_of_im_ne_zero hz)
        (MeasureTheory.integrable_resolvent_of_im_ne_zero hz),
      MeasureTheory.integral_smul_measure, ← resolventTransform_apply, resolventTransform_dirac,
      resolvent_real_eq, ← resolventTransform_apply, ih, ENNReal.coe_toReal, real_smul]

/-- When weights `w` on `s` sum to `1`, `∑ i ∈ s, (w i : ℝ≥0∞) • Measure.dirac (τ i)` is a
probability measure. -/
theorem isProbabilityMeasure_finset_sum_dirac {ι : Type*} (s : Finset ι) (τ : ι → ℝ)
    (w : ι → ℝ≥0) (hsum : ∑ i ∈ s, (w i : ℝ) = 1) :
    IsProbabilityMeasure (∑ i ∈ s, (w i : ℝ≥0∞) • Measure.dirac (τ i)) := by
  refine ⟨?_⟩; rw [finset_sum_dirac_univ]
  have hcoe : (∑ i ∈ s, (w i : ℝ≥0)) = 1 := by exact_mod_cast hsum
  exact_mod_cast hcoe

/-- For a finite discrete measure `B = ∑ i ∈ s, w_i δ_{τ_i}` with positive weights `w_i > 0`, the
non-singular set is `nonsigSet B = (τ '' s)ᶜ`. -/
theorem nonsigSet_finset_sum_dirac {ι : Type*} (s : Finset ι) (τ : ι → ℝ) (w : ι → ℝ≥0)
    (hw : ∀ i ∈ s, 0 < w i) :
    nonsigSet (∑ i ∈ s, (w i : ℝ≥0∞) • Measure.dirac (τ i)) = (τ '' (s : Set ι))ᶜ := by
  classical
  set B := ∑ i ∈ s, (w i : ℝ≥0∞) • Measure.dirac (τ i)
  ext x; simp only [mem_compl_iff, mem_image, Finset.mem_coe]
  constructor
  · rintro hx ⟨i₀, hi₀, rfl⟩
    obtain ⟨ε, hε, C, hC⟩ := mem_nonsigSet_iff.mp hx
    have hw₀ : 0 < (w i₀ : ℝ) := NNReal.coe_pos.mpr (hw i₀ hi₀)
    set M := max C 0 + 1; have hM : 0 < M := by positivity
    set y := min (ε / 2) ((w i₀ : ℝ) / (2 * M))
    have hy : 0 < y := lt_min (half_pos hε) (by positivity)
    set z : ℂ := (τ i₀ : ℂ) + (y : ℂ) * I
    have hz_mem : z ∈ upperHalfNhd (τ i₀) ε := by
      rw [mem_upperHalfNhd_iff]; refine ⟨?_, by simp [z, hy]⟩
      rw [show z - (τ i₀ : ℂ) = (y : ℂ) * I by simp [z], norm_mul, norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
      exact (min_le_left _ _).trans (half_le_self hε.le)
    have hupper : (resolventTransform B z).im ≤ max C 0 :=
      (Complex.im_le_norm _).trans ((hC z hz_mem).trans (le_max_left C 0))
    have him_sum : (resolventTransform B z).im =
        ∑ i ∈ s, (w i : ℝ) * (y / ((τ i - τ i₀) ^ 2 + y ^ 2)) := by
      rw [resolventTransform_finset_sum_dirac s τ w (by simp [z, hy.ne']), Complex.im_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : (τ i : ℂ) - z = ((τ i - τ i₀ : ℝ) : ℂ) - (y : ℂ) * I := by
        rw [Complex.ofReal_sub]; dsimp [z]; ring
      rw [hsub, inv_ofReal_sub_mul_I_eq hy]
      simp only [mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, one_mul, zero_mul,
        add_zero, zero_add]
    have hlow : (w i₀ : ℝ) / y ≤ (resolventTransform B z).im := by
      rw [him_sum]
      have hsingle := Finset.single_le_sum
        (f := fun i ↦ (w i : ℝ) * (y / ((τ i - τ i₀) ^ 2 + y ^ 2)))
        (fun i _ ↦ by positivity) hi₀
      have hterm : (w i₀ : ℝ) * (y / ((τ i₀ - τ i₀) ^ 2 + y ^ 2)) = (w i₀ : ℝ) / y := by
        rw [sub_self]; field_simp [hy.ne']; ring
      exact hterm ▸ hsingle
    have hy_le : y ≤ (w i₀ : ℝ) / (2 * M) := min_le_right _ _
    have hdiv : 2 * M ≤ (w i₀ : ℝ) / y := by
      rw [le_div_iff₀ hy]
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp hy_le]
    dsimp [M] at hdiv; linarith [hupper, hlow, hdiv]
  · intro hnot; rw [mem_nonsigSet_iff]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, zero_lt_one, 0, fun z _ ↦ by simp [B, resolventTransform_zero_measure]⟩
    · set d := (s.image fun i ↦ |τ i - x|).min' (hne.image _)
      obtain ⟨j, hj, hdj⟩ := Finset.mem_image.mp (Finset.min'_mem (s.image fun i ↦ |τ i - x|)
        (hne.image _))
      have hd_pos : 0 < d := by
        have hdj_pos : 0 < |τ j - x| :=
          abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hnot ⟨j, hj, heq⟩)
        dsimp only [d]; rwa [← hdj]
      refine ⟨d / 2, half_pos hd_pos, ∑ i ∈ s, (w i : ℝ) * (2 / d), fun z hz ↦ ?_⟩
      rw [mem_upperHalfNhd_iff] at hz
      rw [resolventTransform_finset_sum_dirac s τ w hz.2.ne']
      refine (norm_sum_le s _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      have hdi : d ≤ |τ i - x| := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)
      have htri : |τ i - x| ≤ ‖(τ i : ℂ) - z‖ + ‖z - (x : ℂ)‖ := by
        have hn := norm_add_le ((τ i : ℂ) - z) (z - (x : ℂ))
        rw [sub_add_sub_cancel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hn
        exact hn
      have hlow : d / 2 ≤ ‖(τ i : ℂ) - z‖ := by linarith [hz.1]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w i).coe_nonneg]
      exact mul_le_mul_of_nonneg_left
        ((inv_anti₀ (half_pos hd_pos) hlow).trans_eq (by ring)) (w i).coe_nonneg

private theorem norm_le_of_mul_norm_sq_le {v M : ℝ} {w : ℂ} (hv : 0 < v)
    (h : v * ‖w‖ ^ 2 ≤ M * ‖w‖ + 1) :
    ‖w‖ ≤ max 1 ((max M 0 + 1) / v) := by
  by_cases hw1 : ‖w‖ ≤ 1
  · exact hw1.trans (le_max_left _ _)
  · push Not at hw1
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ hv]
    have hM : M * ‖w‖ ≤ max M 0 * ‖w‖ :=
      mul_le_mul_of_nonneg_right (le_max_left M 0) (by positivity)
    by_contra hgt
    push Not at hgt
    have hmul : (max M 0 + 1) * ‖w‖ < (‖w‖ * v) * ‖w‖ :=
      mul_lt_mul_of_pos_right hgt (by positivity)
    nlinarith

/-- For any semicircular distribution `semicircleReal a v` with positive variance `0 < v`
(corresponding to radius `R = 2 √v`), the non-singular set is the entire real line `Set.univ`. -/
theorem nonsigSet_semicircleReal (a : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    nonsigSet (TauCeti.Probability.semicircleReal a v) = Set.univ := by
  ext x
  simp only [mem_univ, iff_true, mem_nonsigSet_iff]
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr hv
  set M := 1 + |x - a|
  refine ⟨1, zero_lt_one, max 1 ((max M 0 + 1) / (v : ℝ)), fun z hz ↦ ?_⟩
  rw [mem_upperHalfNhd_iff] at hz
  set w := resolventTransform (TauCeti.Probability.semicircleReal a v) z
  have hquad : (v : ℂ) * (w * w) + (z - (a : ℂ)) * w + 1 = 0 :=
    ((TauCeti.Probability.eq_resolventTransform_semicircleReal_iff hz.2).mp rfl).2
  have heq : (v : ℂ) * (w * w) = -((z - (a : ℂ)) * w + 1) := by linear_combination hquad
  have hza : ‖z - (a : ℂ)‖ ≤ M := by
    have hsub : z - (a : ℂ) = (z - (x : ℂ)) + ((x - a : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub]; ring
    refine (hsub ▸ norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    dsimp [M]
    linarith [hz.1]
  have hnorm_sq : (v : ℝ) * ‖w‖ ^ 2 ≤ M * ‖w‖ + 1 := by
    have lhs_eq : ‖(v : ℂ) * (w * w)‖ = (v : ℝ) * ‖w‖ ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv_pos, sq]
    have h1 : ‖w‖ * ‖z - (a : ℂ)‖ ≤ ‖w‖ * M := mul_le_mul_of_nonneg_left hza (norm_nonneg w)
    calc (v : ℝ) * ‖w‖ ^ 2 = ‖-((z - (a : ℂ)) * w + 1)‖ := lhs_eq ▸ congrArg norm heq
      _ = ‖(z - (a : ℂ)) * w + 1‖ := norm_neg _
      _ ≤ ‖(z - (a : ℂ)) * w‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = ‖z - (a : ℂ)‖ * ‖w‖ + 1 := by rw [norm_mul, norm_one]
      _ ≤ M * ‖w‖ + 1 := by linarith
  exact norm_le_of_mul_norm_sq_le hv_pos hnorm_sq

private theorem frequently_gt_nhdsNE (x₀ : ℝ) : ∃ᶠ y in 𝓝[≠] x₀, x₀ < y := by
  rw [Filter.frequently_iff]
  intro U hU
  have hsub : Ioi x₀ ⊆ ({x₀} : Set ℝ)ᶜ := fun t ht ↦ ne_of_gt ht
  obtain ⟨t, htU, htgt⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (nhdsWithin_mono x₀ hsub hU) self_mem_nhdsWithin)
  exact ⟨t, htU, htgt⟩

private theorem frequently_lt_nhdsNE (x₀ : ℝ) : ∃ᶠ y in 𝓝[≠] x₀, y < x₀ := by
  rw [Filter.frequently_iff]
  intro U hU
  have hsub : Iio x₀ ⊆ ({x₀} : Set ℝ)ᶜ := fun t ht ↦ ne_of_lt ht
  obtain ⟨t, htU, htlt⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (nhdsWithin_mono x₀ hsub hU) self_mem_nhdsWithin)
  exact ⟨t, htU, htlt⟩

/-- At the upper spectral edge `a + 2 √v` (`0 < v`), the cumulative distribution function of
`semicircleReal a v` is not real-analytic, even though `a + 2 √v ∈ nonsigSet`. -/
theorem not_analyticAt_cdf_semicircleReal_add (a : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    ¬ AnalyticAt ℝ (ProbabilityTheory.cdf (TauCeti.Probability.semicircleReal a v))
        (a + 2 * Real.sqrt v) := by
  intro hana
  set μ := TauCeti.Probability.semicircleReal a v
  set r₀ := a + 2 * Real.sqrt v
  have hfreq : ∃ᶠ y in 𝓝[≠] r₀, ProbabilityTheory.cdf μ y = 1 := by
    refine (frequently_gt_nhdsNE r₀).mono fun y hy ↦ ?_
    have hsupp : μ.support ⊆ Iic y := by
      rw [TauCeti.Probability.support_semicircleReal]
      exact fun t ht ↦ ht.2.trans (le_of_lt hy)
    have hcompl : μ (Iic y)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hsupp) Measure.measure_compl_support
    rw [ProbabilityTheory.cdf_eq_real, Measure.real_def,
      (prob_compl_eq_zero_iff measurableSet_Iic).mp hcompl, ENNReal.toReal_one]
  have hev : ∀ᶠ y in 𝓝 r₀, ProbabilityTheory.cdf μ y = 1 :=
    (hana.frequently_eq_iff_eventually_eq analyticAt_const).mp hfreq
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  set t := r₀ - δ / 2
  have ht_eq : ProbabilityTheory.cdf μ t = 1 := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show t - r₀ = -(δ / 2) by simp [t], abs_neg,
      abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  have hIoi_zero : μ (Ioi t) = 0 := by
    have hprob : μ (Iic t) = 1 := by
      rw [← ProbabilityTheory.ofReal_cdf, ht_eq, ENNReal.ofReal_one]
    have hcompl := (prob_compl_eq_zero_iff measurableSet_Iic (μ := μ)).mpr hprob
    rwa [compl_Iic] at hcompl
  have hr₀_not : r₀ ∉ μ.support :=
    Measure.subset_compl_support_of_isOpen isOpen_Ioi hIoi_zero
      (by rw [mem_Ioi]; dsimp [t]; linarith)
  apply hr₀_not
  rw [TauCeti.Probability.support_semicircleReal]
  have hpos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)
  dsimp [r₀]
  exact ⟨by linarith, le_rfl⟩

/-- At the lower spectral edge `a - 2 √v` (`0 < v`), the cumulative distribution function of
`semicircleReal a v` is not real-analytic. -/
theorem not_analyticAt_cdf_semicircleReal_sub (a : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    ¬ AnalyticAt ℝ (ProbabilityTheory.cdf (TauCeti.Probability.semicircleReal a v))
        (a - 2 * Real.sqrt v) := by
  intro hana
  set μ := TauCeti.Probability.semicircleReal a v
  set l₀ := a - 2 * Real.sqrt v
  have hfreq : ∃ᶠ y in 𝓝[≠] l₀, ProbabilityTheory.cdf μ y = 0 := by
    refine (frequently_lt_nhdsNE l₀).mono fun y hy ↦ ?_
    have hdisj : Iic y ⊆ μ.supportᶜ := by
      rw [TauCeti.Probability.support_semicircleReal]
      exact fun t ht hmem ↦ (lt_of_le_of_lt ht hy).not_ge hmem.1
    rw [ProbabilityTheory.cdf_eq_real, Measure.real_def,
      measure_mono_null hdisj Measure.measure_compl_support, ENNReal.toReal_zero]
  have hev : ∀ᶠ y in 𝓝 l₀, ProbabilityTheory.cdf μ y = 0 :=
    (hana.frequently_eq_iff_eventually_eq analyticAt_const).mp hfreq
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  set t := l₀ + δ / 2
  have ht_eq : ProbabilityTheory.cdf μ t = 0 := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show t - l₀ = δ / 2 by simp [t],
      abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  have hIio_zero : μ (Iio t) = 0 := by
    refine measure_mono_null Iio_subset_Iic_self ?_
    rw [← ProbabilityTheory.ofReal_cdf, ht_eq, ENNReal.ofReal_zero]
  have hl₀_not : l₀ ∉ μ.support :=
    Measure.subset_compl_support_of_isOpen isOpen_Iio hIio_zero
      (by rw [mem_Iio]; dsimp [t]; linarith)
  apply hl₀_not
  rw [TauCeti.Probability.support_semicircleReal]
  have hpos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)
  dsimp [l₀]
  exact ⟨le_rfl, by linarith⟩

/-- Specialization to the standard semicircular law `semicircleReal 0 1` at `x = 2`: `2` belongs
to `nonsigSet (semicircleReal 0 1)`, whereas `ProbabilityTheory.cdf (semicircleReal 0 1)` is not
analytic at `2`. -/
theorem not_analyticAt_cdf_semicircleReal_zero_one_two :
    2 ∈ nonsigSet (TauCeti.Probability.semicircleReal 0 1) ∧
      ¬ AnalyticAt ℝ (ProbabilityTheory.cdf (TauCeti.Probability.semicircleReal 0 1)) 2 := by
  refine ⟨?_, ?_⟩
  · rw [nonsigSet_semicircleReal 0 zero_lt_one]
    exact mem_univ 2
  · have h := not_analyticAt_cdf_semicircleReal_add 0 (v := 1) zero_lt_one
    simpa using h

/-- For radius parameter `R > 0`, the semicircular probability density
`x ↦ (2 / (π R²)) √(R² - x²)` is not real-analytic at either edge `R` or `-R`. -/
theorem not_analyticAt_semicircleDensity_edges {R : ℝ} (hR : 0 < R) :
    ¬ AnalyticAt ℝ (fun x : ℝ ↦ (2 / (Real.pi * R ^ 2)) * Real.sqrt (R ^ 2 - x ^ 2)) R ∧
      ¬ AnalyticAt ℝ (fun x : ℝ ↦ (2 / (Real.pi * R ^ 2)) * Real.sqrt (R ^ 2 - x ^ 2)) (-R) := by
  set f := fun x : ℝ ↦ (2 / (Real.pi * R ^ 2)) * Real.sqrt (R ^ 2 - x ^ 2)
  have hnotR : ¬ AnalyticAt ℝ f R := by
    intro hana
    have hfreq : ∃ᶠ y in 𝓝[≠] R, f y = 0 := by
      refine (frequently_gt_nhdsNE R).mono fun y hy ↦ ?_
      dsimp [f]
      rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith), mul_zero]
    have hev := (hana.frequently_eq_iff_eventually_eq analyticAt_const).mp hfreq
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
    set t := R - min (δ / 2) (R / 2)
    have ht_zero : f t = 0 := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show t - R = -min (δ / 2) (R / 2) by simp [t],
        abs_neg, abs_of_pos (lt_min (half_pos hδ) (half_pos hR))]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ))
    have ht_pos : 0 < f t := by
      dsimp [f]
      have hd : 0 < min (δ / 2) (R / 2) := lt_min (half_pos hδ) (half_pos hR)
      have hdR : min (δ / 2) (R / 2) ≤ R / 2 := min_le_right _ _
      have hsq : 0 < R ^ 2 - t ^ 2 := by dsimp [t]; nlinarith
      exact mul_pos (by positivity) (Real.sqrt_pos.mpr hsq)
    linarith
  refine ⟨hnotR, fun hana_neg ↦ hnotR ?_⟩
  have hcomp : AnalyticAt ℝ (fun x : ℝ ↦ f (-x)) R :=
    hana_neg.comp analyticAt_id.neg
  have heq : (fun x : ℝ ↦ f (-x)) = f := by ext x; simp [f]
  rwa [heq] at hcomp

/-- For the Marčenko–Pastur distribution `marchenkoPasturMeasure lam` with parameter `1 < lam`,
the non-singular set is `({0} : Set ℝ)ᶜ`. -/
theorem nonsigSet_marchenkoPasturMeasure_of_one_lt {lam : ℝ} (hlam : 1 < lam) :
    nonsigSet (ProbabilityTheory.marchenkoPasturMeasure lam) = ({0} : Set ℝ)ᶜ := by
  have hlam_pos : 0 < lam := by linarith
  let _ : IsProbabilityMeasure (ProbabilityTheory.marchenkoPasturMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_marchenkoPasturMeasure hlam_pos.le
  ext x
  simp only [mem_compl_iff, mem_singleton_iff]
  constructor
  · rintro hx rfl
    exact notMem_nonsigSet_of_singleton_pos
      (ProbabilityTheory.marchenkoPasturMeasure_real_singleton_zero_pos hlam) hx
  · intro hx
    rw [mem_nonsigSet_iff]
    have hx_abs : 0 < |x| := abs_pos.mpr hx
    set M := |1 - lam| + 3 * |x| / 2
    set C₁ := max 1 ((max M 0 + 1) / (|x| / 2))
    refine ⟨|x| / 2, half_pos hx_abs, (C₁ + 2 * (lam - 1) / |x|) / lam, fun z hz ↦ ?_⟩
    rw [mem_upperHalfNhd_iff] at hz
    have hz_slit : z ∈ ProbabilityTheory.slitRight :=
      ProbabilityTheory.mem_slitRight_of_im_ne_zero hz.2.ne'
    have hz_low : |x| / 2 ≤ ‖z‖ := by
      have htri := norm_sub_le z (z - (x : ℂ))
      rw [sub_sub_cancel, Complex.norm_real, Real.norm_eq_abs] at htri
      linarith [hz.1]
    have hz_high : ‖z‖ ≤ 3 * |x| / 2 := by
      have htri := norm_add_le (x : ℂ) (z - (x : ℂ))
      rw [add_sub_cancel, Complex.norm_real, Real.norm_eq_abs] at htri
      linarith [hz.1]
    set mc := ProbabilityTheory.companionMPStieltjes lam z
    have hquad := ProbabilityTheory.companionMPStieltjes_quad_eq hlam_pos hz_slit
    have heq_mc : z * mc ^ 2 = -((1 - (lam : ℂ) + z) * mc + 1) := by
      linear_combination hquad
    have hmc_sq : (|x| / 2) * ‖mc‖ ^ 2 ≤ M * ‖mc‖ + 1 := by
      have hcoef : ‖1 - (lam : ℂ) + z‖ ≤ M := by
        have h1 : 1 - (lam : ℂ) = ((1 - lam : ℝ) : ℂ) := by push_cast; ring
        refine (norm_add_le _ _).trans ?_
        rw [h1, Complex.norm_real, Real.norm_eq_abs]
        dsimp [M]
        linarith [hz_high]
      have hmul : ‖1 - (lam : ℂ) + z‖ * ‖mc‖ ≤ M * ‖mc‖ :=
        mul_le_mul_of_nonneg_right hcoef (norm_nonneg mc)
      calc (|x| / 2) * ‖mc‖ ^ 2
          ≤ ‖z‖ * ‖mc‖ ^ 2 := mul_le_mul_of_nonneg_right hz_low (sq_nonneg _)
        _ = ‖z * mc ^ 2‖ := by rw [norm_mul, norm_pow]
        _ = ‖-((1 - (lam : ℂ) + z) * mc + 1)‖ := congrArg norm heq_mc
        _ = ‖(1 - (lam : ℂ) + z) * mc + 1‖ := norm_neg _
        _ ≤ ‖(1 - (lam : ℂ) + z) * mc‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = ‖1 - (lam : ℂ) + z‖ * ‖mc‖ + 1 := by rw [norm_mul, norm_one]
        _ ≤ M * ‖mc‖ + 1 := by linarith
    have hmc_le : ‖mc‖ ≤ C₁ := norm_le_of_mul_norm_sq_le (half_pos hx_abs) hmc_sq
    have hrel := ProbabilityTheory.companionMPStieltjes_eq_mul_marchenkoPastur_add hlam_pos hz_slit
    rw [← ProbabilityTheory.marchenkoPasturMeasure_eq_marchenkoPastur hlam_pos.le] at hrel
    set mMP := resolventTransform (ProbabilityTheory.marchenkoPasturMeasure lam) z
    have hmMP_eq : (lam : ℂ) * mMP = mc - ((lam : ℂ) - 1) / z := by linear_combination -hrel
    rw [le_div_iff₀ hlam_pos, mul_comm]
    have lhs_eq : ‖(lam : ℂ) * mMP‖ = lam * ‖mMP‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
    calc lam * ‖mMP‖ = ‖mc - ((lam : ℂ) - 1) / z‖ := lhs_eq ▸ congrArg norm hmMP_eq
      _ ≤ ‖mc‖ + ‖((lam : ℂ) - 1) / z‖ := norm_sub_le _ _
      _ = ‖mc‖ + (lam - 1) / ‖z‖ := by
          have hl1 : (lam : ℂ) - 1 = ((lam - 1 : ℝ) : ℂ) := by push_cast; ring
          rw [norm_div, hl1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      _ ≤ C₁ + 2 * (lam - 1) / |x| := by
          refine add_le_add hmc_le ?_
          have hdiv : (lam - 1) / ‖z‖ ≤ (lam - 1) / (|x| / 2) :=
            div_le_div_of_nonneg_left (by linarith) (half_pos hx_abs) hz_low
          exact hdiv.trans_eq (by ring)

/-- Wherever the Marčenko–Pastur density `marchenkoPasturDensity lam` is strictly positive, it is
real-analytic. -/
theorem analyticAt_marchenkoPasturDensity_of_pos {lam x : ℝ}
    (hx : 0 < ProbabilityTheory.marchenkoPasturDensity lam x) :
    AnalyticAt ℝ (ProbabilityTheory.marchenkoPasturDensity lam) x := by
  have hlam : 0 < lam := by
    by_contra hle; push Not at hle
    exact lt_irrefl 0 (ProbabilityTheory.marchenkoPasturDensity_of_nonpos hle x ▸ hx)
  have hx_mem : x ∈ Ioo (ProbabilityTheory.marchenkoPasturLowerEdge lam)
      (ProbabilityTheory.marchenkoPasturUpperEdge lam) := by
    by_contra hnot
    exact lt_irrefl 0 (ProbabilityTheory.marchenkoPasturDensity_of_notMem_Ioo hnot ▸ hx)
  have hx_pos : 0 < x := lt_of_le_of_lt (ProbabilityTheory.marchenkoPasturLowerEdge_nonneg lam)
    hx_mem.1
  set q := fun t : ℝ ↦
    (t - ProbabilityTheory.marchenkoPasturLowerEdge lam) *
      (ProbabilityTheory.marchenkoPasturUpperEdge lam - t)
  have hqx_pos : 0 < q x := mul_pos (sub_pos.mpr hx_mem.1) (sub_pos.mpr hx_mem.2)
  have hq_ana : AnalyticAt ℝ q x :=
    (analyticAt_id.sub analyticAt_const).mul (analyticAt_const.sub analyticAt_id)
  have hsqrt_ana : AnalyticAt ℝ (fun t : ℝ ↦ Real.sqrt (q t)) x := by
    have hexp_ana : AnalyticAt ℝ (fun t : ℝ ↦ Real.exp (Real.log (q t) / 2)) x :=
      analyticAt_rexp.comp (((analyticAt_log hqx_pos).comp hq_ana).div_const (c := 2))
    refine hexp_ana.congr ?_
    filter_upwards [hq_ana.continuousAt.eventually (lt_mem_nhds hqx_pos)] with t ht
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, mul_one_div]
  have hden_ne : 2 * Real.pi * lam * x ≠ 0 := by positivity
  have hform_ana : AnalyticAt ℝ
      (fun t : ℝ ↦ Real.sqrt (q t) / (2 * Real.pi * lam * t)) x :=
    hsqrt_ana.div (analyticAt_const.mul analyticAt_id) hden_ne
  refine hform_ana.congr ?_
  filter_upwards [Ioo_mem_nhds hx_mem.1 hx_mem.2] with t ht
  exact (ProbabilityTheory.marchenkoPasturDensity_of_mem_Ioo hlam ht).symm

end Papers.arxiv_2408_10068
