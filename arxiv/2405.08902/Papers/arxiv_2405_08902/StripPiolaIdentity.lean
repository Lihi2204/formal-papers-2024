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

public import Papers.arxiv_2405_08902.RadialPiolaField

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Weak Piola Divergence Identity on Annular Logarithmic Strips

This helper module establishes the weak Piola divergence identity on almost every sub-rectangle
$(a_1, b_1) \times (0, 2\pi) \subset (\log r_1, \log r_2) \times (0, 2\pi)$ for $W^{1,2}$
annular mappings $h \in W^{1,2}(\mathbb{A}(r_1, r_2), \mathbb{C})$ via interior convolution
mollification on the $2\pi i$-periodic logarithmic strip in David Kalaj,
*Minimization of Dirichlet energy of $j$-degree mappings between annuli* (`arXiv:2405.08902v2`,
Section 3).

## Main declarations

* `Papers.arxiv_2405_08902.norm_exp_strip`: modulus identity $\|\exp(x + i\tau)\| = e^x$ for
  strip coordinates.
* `Papers.arxiv_2405_08902.exists_ae_weak_piola_strip`:
  for $h \in W^{1,2}(\mathbb{A}(r_1, r_2), \mathbb{C})$ and any globally Lipschitz $C^1$ vector
  field $V : \mathbb{C} \to \mathbb{C}$ with bounded divergence and $V(0) = 0$, produces a
  full-measure subset $E \subseteq (\log r_1, \log r_2)$ on which the weak Piola identity holds
  for all $a_1 < b_1$ in $E$.

## Source correspondence

Corresponds to `arXiv:2405.08902v2` (`DegreeJEnergy.tex`), Section 3.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open scoped ComplexConjugate ContDiff Convolution Distributions ENNReal Gradient NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2405_08902

open Complex

/-! ### 1. Strip Coordinate Transport and Periodicity Helpers -/

section StripTransportHelpers

lemma norm_exp_strip (x τ : ℝ) :
    ‖Complex.exp ((x : ℂ) + (τ : ℂ) * I)‖ = Real.exp x := by
  simp [norm_exp]

lemma fderiv_cexp_eq' (w : ℂ) :
    fderiv ℝ Complex.exp w =
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (Complex.exp w)).restrictScalars ℝ :=
  ((hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ).fderiv

lemma fderiv_cexp_norm_le' (w : ℂ) : ‖fderiv ℝ Complex.exp w‖ ≤ Real.exp w.re := by
  rw [fderiv_cexp_eq']
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun v ↦ ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, norm_mul, norm_exp]
  exact (mul_comm _ _).le

private lemma setLIntegral_openAnnulus_strip_meas {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in openAnnulus r₁ r₂, f z =
      ∫⁻ p in Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi),
        ENNReal.ofReal (Real.exp (2 * p.1)) * f (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  rw [setLIntegral_openAnnulus_polar hr₁.le f]
  have himg : Real.exp '' Ioo (Real.log r₁) (Real.log r₂) = Ioo r₁ r₂ := by
    ext ρ
    simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨x, ⟨hx1, hx2⟩, h1⟩ ↦
        h1 ▸ ⟨(Real.log_lt_iff_lt_exp hr₁).mp hx1, (Real.lt_log_iff_exp_lt hr₂).mp hx2⟩,
      fun ⟨hρ1, hρ2⟩ ↦ ⟨Real.log ρ,
        ⟨Real.log_lt_log hr₁ hρ1, Real.log_lt_log (lt_trans hr₁ hρ1) hρ2⟩,
        Real.exp_log (lt_trans hr₁ hρ1)⟩⟩
  have hm1 : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hf.comp ((Complex.measurable_ofReal.comp measurable_fst).mul
        ((Complex.measurable_ofReal.comp measurable_snd).mul measurable_const).cexp))
  have hm2 : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (2 * p.1)) * f (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) :=
    ((measurable_const.mul measurable_fst).exp.ennreal_ofReal).mul
      (hf.comp ((Complex.measurable_ofReal.comp measurable_fst).add
        ((Complex.measurable_ofReal.comp measurable_snd).mul measurable_const)).cexp)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.lintegral_prod _ hm1.aemeasurable, ← Measure.prod_restrict,
    MeasureTheory.lintegral_prod _ hm2.aemeasurable, ← himg]
  refine (lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn _).trans ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  rw [abs_of_pos (Real.exp_pos x), ← lintegral_const_mul']
  · refine setLIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    dsimp only
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos x).le, ← Real.exp_add, ← two_mul,
      ofReal_exp, ← Complex.exp_add]
  · exact ENNReal.coe_ne_top

lemma ae_strip_of_ae_openAnnulus' {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {P : ℂ → Prop} (hP : ∀ᵐ z ∂(volume : Measure ℂ).restrict (openAnnulus r₁ r₂), P z) :
    ∀ᵐ p ∂((volume : Measure ℝ).restrict (Ioo (Real.log r₁) (Real.log r₂))).prod
      ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))),
      P (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  let S : Set ℂ := {z : ℂ | ¬ P z} ∩ openAnnulus r₁ r₂
  have hS0 : (volume : Measure ℂ) S = 0 := by
    rw [← Measure.restrict_apply' (isOpen_openAnnulus r₁ r₂).measurableSet]; exact ae_iff.mp hP
  let M : Set ℂ := toMeasurable (volume : Measure ℂ) S
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable (volume : Measure ℂ) S
  let Ψ : ℝ × ℝ → ℂ := fun p ↦ Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)
  have hΨ_meas : Measurable Ψ := by fun_prop
  have hlint : ∫⁻ p in Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi),
      ENNReal.ofReal (Real.exp (2 * p.1)) * M.indicator 1 (Ψ p) = 0 := by
    rw [← setLIntegral_openAnnulus_strip_meas hr₁ hr (measurable_one.indicator hM_meas)]
    exact le_antisymm ((setLIntegral_le_lintegral _ _).trans_eq
      ((lintegral_indicator_one hM_meas).trans (by rw [measure_toMeasurable, hS0]))) bot_le
  have hae_prod := (lintegral_eq_zero_iff
    ((measurable_const.mul measurable_fst).exp.ennreal_ofReal.mul
      ((measurable_one.indicator hM_meas).comp hΨ_meas))).mp hlint
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  filter_upwards [hae_prod, ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)]
    with ⟨x, τ⟩ h0 ⟨hx, _⟩
  have hind0 : M.indicator (1 : ℂ → ℝ≥0∞) (Ψ (x, τ)) = 0 :=
    (mul_eq_zero.mp h0).resolve_left (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hnotM : Ψ (x, τ) ∉ M := fun hm ↦ by simp [indicator_of_mem hm] at hind0
  have hmemA : Ψ (x, τ) ∈ openAnnulus r₁ r₂ := by
    rw [mem_openAnnulus, norm_exp_strip]
    exact ⟨(Real.log_lt_iff_lt_exp hr₁).mp hx.1, (Real.lt_log_iff_exp_lt hr₂).mp hx.2⟩
  by_contra hnP
  exact hnotM (subset_toMeasurable (volume : Measure ℂ) S ⟨hnP, hmemA⟩)

lemma setLIntegral_openAnnulus_strip' {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {f : ℂ → ℝ≥0∞} (hf : AEMeasurable f ((volume : Measure ℂ).restrict (openAnnulus r₁ r₂))) :
    ∫⁻ z in openAnnulus r₁ r₂, f z =
      ∫⁻ p in Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi),
        ENNReal.ofReal (Real.exp (2 * p.1)) * f (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
  have h1 : ∫⁻ z in openAnnulus r₁ r₂, f z = ∫⁻ z in openAnnulus r₁ r₂, hf.mk f z :=
    lintegral_congr_ae hf.ae_eq_mk
  rw [h1, setLIntegral_openAnnulus_strip_meas hr₁ hr hf.measurable_mk]
  have hae := ae_strip_of_ae_openAnnulus' hr₁ hr hf.ae_eq_mk
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hae
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with p hp
  rw [hp]

lemma memLp_comp_exp_strip' {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {E : Type*} [NormedAddCommGroup E]
    {g : ℂ → E} (hg : MemLp g 2 ((volume : Measure ℂ).restrict (openAnnulus r₁ r₂))) :
    MemLp (fun p : ℝ × ℝ ↦ g (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) 2
      (((volume : Measure ℝ).restrict (Ioo (Real.log r₁) (Real.log r₂))).prod
        ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi)))) := by
  let Ψ : ℝ × ℝ → ℂ := fun p ↦ Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)
  have hΨ_cont : Continuous Ψ := by fun_prop
  have hae_meas : AEStronglyMeasurable (g ∘ Ψ)
      (((volume : Measure ℝ).restrict (Ioo (Real.log r₁) (Real.log r₂))).prod
        ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi)))) := by
    obtain ⟨g', hg'_meas, hg'_ae⟩ := hg.aestronglyMeasurable
    exact ⟨g' ∘ Ψ, hg'_meas.comp_measurable hΨ_cont.measurable,
      ae_strip_of_ae_openAnnulus' hr₁ hr hg'_ae⟩
  change eLpNorm (g ∘ Ψ) 2 _ < (∞ : ℝ≥0∞)
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hae_meas,
    Measure.prod_restrict, ← Measure.volume_eq_prod]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have hle : ∫⁻ p in Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi),
      ‖g (Ψ p)‖ₑ ^ 2 ≤
      ENNReal.ofReal (r₁ ^ 2)⁻¹ *
        ∫⁻ p in Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi),
          ENNReal.ofReal (Real.exp (2 * p.1)) * ‖g (Ψ p)‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) fun ⟨x, τ⟩ ⟨hx, _⟩ ↦ ?_
    have hexp_ge : r₁ ^ 2 ≤ Real.exp (2 * x) := by
      have h1 : r₁ ≤ Real.exp x := ((Real.log_lt_iff_lt_exp hr₁).mp hx.1).le
      calc r₁ ^ 2 ≤ (Real.exp x) ^ 2 := sq_le_sq' (by linarith) h1
        _ = Real.exp (2 * x) := by rw [← Real.exp_nat_mul]; ring_nf
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    nth_rw 1 [← one_mul (‖g (Ψ (x, τ))‖ₑ ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ (zero_le : (0 : ℝ≥0∞) ≤ _)
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    rw [le_inv_mul_iff₀ (pow_pos hr₁ 2), mul_one]
    exact hexp_ge
  refine hle.trans_lt ?_
  rw [← setLIntegral_openAnnulus_strip' hr₁ hr (hg.aestronglyMeasurable.eNorm.pow_const 2)]
  have hg_lt := hg.eLpNorm_lt_top
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hg.aestronglyMeasurable] at hg_lt
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hg_lt
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_lt

lemma memLp_deriv_comp_exp_strip' {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {h : ℂ → ℂ} (hh : MemW12Planar (annulusOpens r₁ r₂) h) :
    MemLp (fun p : ℝ × ℝ ↦
        (weakFDerivPlanar (annulusOpens r₁ r₂) h
          (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))).comp
          (fderiv ℝ Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) 2
      (((volume : Measure ℝ).restrict (Ioo (Real.log r₁) (Real.log r₂))).prod
        ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi)))) := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  have hDh_Lp : MemLp (weakFDerivPlanar (annulusOpens r₁ r₂) h) 2
      ((volume : Measure ℂ).restrict (openAnnulus r₁ r₂)) :=
    hh.2.choose_spec.2.ae_eq (weakFDerivPlanar_ae_eq hh.2.choose_spec.1).symm
  have hcomp_Lp := memLp_comp_exp_strip' hr₁ hr hDh_Lp
  let Ψ : ℝ × ℝ → ℂ := fun p ↦ Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)
  have hae_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      (weakFDerivPlanar (annulusOpens r₁ r₂) h (Ψ p)).comp
        (fderiv ℝ Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)))
      (((volume : Measure ℝ).restrict (Ioo (Real.log r₁) (Real.log r₂))).prod
        ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi)))) := by
    have hfd_cont : Continuous fun p : ℝ × ℝ ↦
        fderiv ℝ Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I) :=
      ((Complex.contDiff_exp (n := 1)).continuous_fderiv one_ne_zero).comp (by fun_prop)
    exact (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).continuous₂.aestronglyMeasurable.comp_aemeasurable
      (hcomp_Lp.aestronglyMeasurable.aemeasurable.prodMk hfd_cont.aemeasurable)
  refine MemLp.of_le (hcomp_Lp.const_smul r₂) hae_meas ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ⟨x, τ⟩ ⟨hx, _⟩
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr₂.le]
  calc ‖(weakFDerivPlanar (annulusOpens r₁ r₂) h (Ψ (x, τ))).comp
          (fderiv ℝ Complex.exp ((x : ℂ) + (τ : ℂ) * I))‖
      ≤ ‖weakFDerivPlanar (annulusOpens r₁ r₂) h (Ψ (x, τ))‖ *
          ‖fderiv ℝ Complex.exp ((x : ℂ) + (τ : ℂ) * I)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖weakFDerivPlanar (annulusOpens r₁ r₂) h (Ψ (x, τ))‖ * Real.exp x := by
        gcongr
        simpa using fderiv_cexp_norm_le' ((x : ℂ) + (τ : ℂ) * I)
    _ ≤ ‖weakFDerivPlanar (annulusOpens r₁ r₂) h (Ψ (x, τ))‖ * r₂ := by
        gcongr
        exact ((Real.lt_log_iff_exp_lt hr₂).mp hx.2).le
    _ = r₂ * ‖weakFDerivPlanar (annulusOpens r₁ r₂) h (Ψ (x, τ))‖ := mul_comm _ _

private lemma memLp_stripWide_of_periodic {a₀ b₀ : ℝ} {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    (hper : ∀ w : ℂ, f (w + (2 * Real.pi : ℂ) * I) = f w)
    (hf : MemLp (fun p : ℝ × ℝ ↦ f ((p.1 : ℂ) + (p.2 : ℂ) * I)) 2
      (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod
        ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))))) :
    MemLp f 2 (volume.restrict
      (stripSet a₀ b₀ ∩ {w : ℂ | -2 < w.im ∧ w.im < 2 * Real.pi + 2})) := by
  let S₀ : Set ℂ := stripSet a₀ b₀ ∩ {w : ℂ | 0 < w.im ∧ w.im < 2 * Real.pi}
  have hf_S₀ : MemLp f 2 (volume.restrict S₀) := by
    have hpre : Complex.measurableEquivRealProd ⁻¹' (Ioo a₀ b₀ ×ˢ Ioo 0 (2 * Real.pi)) = S₀ := by
      ext w; simp [S₀, mem_prod, mem_Ioo]
    have hmp : MeasurePreserving Complex.measurableEquivRealProd
        (volume.restrict S₀)
        (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod
          ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi)))) := by
      rw [← hpre, Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact Complex.volume_preserving_equiv_real_prod.restrict_preimage_emb
        Complex.measurableEquivRealProd.measurableEmbedding (Ioo a₀ b₀ ×ˢ Ioo 0 (2 * Real.pi))
    refine (hf.comp_measurePreserving hmp).ae_eq (Eventually.of_forall fun w ↦ ?_)
    simp [Complex.measurableEquivRealProd, re_add_im]
  let c : ℂ := ((2 * Real.pi : ℝ) : ℂ) * I
  have hc_eq : c = (2 * Real.pi : ℂ) * I := by simp [c]
  have hf_shift_pos : MemLp f 2 (volume.restrict ((fun w ↦ w + c) ⁻¹' S₀)) := by
    have hmp : MeasurePreserving (fun w ↦ w + c)
        (volume.restrict ((fun w ↦ w + c) ⁻¹' S₀)) (volume.restrict S₀) :=
      (measurePreserving_add_right (volume : Measure ℂ) c).restrict_preimage_emb
        (Homeomorph.addRight c).measurableEmbedding S₀
    exact (hf_S₀.comp_measurePreserving hmp).ae_eq
      (Eventually.of_forall fun w ↦ by dsimp only [Function.comp_apply]; rw [hc_eq]; exact hper w)
  have hf_shift_neg : MemLp f 2 (volume.restrict ((fun w ↦ w - c) ⁻¹' S₀)) := by
    have hmp : MeasurePreserving (fun w ↦ w - c)
        (volume.restrict ((fun w ↦ w - c) ⁻¹' S₀)) (volume.restrict S₀) :=
      (measurePreserving_sub_right (volume : Measure ℂ) c).restrict_preimage_emb
        (Homeomorph.subRight c).measurableEmbedding S₀
    refine (hf_S₀.comp_measurePreserving hmp).ae_eq (Eventually.of_forall fun w ↦ ?_)
    dsimp only [Function.comp_apply]
    have h1 := hper (w - c)
    rw [← hc_eq, sub_add_cancel] at h1
    exact h1.symm
  have hline0 : volume {w : ℂ | w.im = 0} = 0 := by
    have hpre : Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ ({0} : Set ℝ)) =
        {w : ℂ | w.im = 0} := by ext w; simp
    rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hline2π : volume {w : ℂ | w.im = 2 * Real.pi} = 0 := by
    have hpre : Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ ({2 * Real.pi} : Set ℝ)) =
        {w : ℂ | w.im = 2 * Real.pi} := by ext w; simp
    rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.univ.prod (measurableSet_singleton (2 * Real.pi))).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hsub : stripSet a₀ b₀ ∩ {w : ℂ | -2 < w.im ∧ w.im < 2 * Real.pi + 2} ⊆
      ((fun w ↦ w + c) ⁻¹' S₀) ∪ S₀ ∪ ((fun w ↦ w - c) ⁻¹' S₀) ∪
        {w : ℂ | w.im = 0} ∪ {w : ℂ | w.im = 2 * Real.pi} := by
    intro w ⟨hwx, hw1, hw2⟩
    have h2π : 2 < 2 * Real.pi := by linarith [Real.two_le_pi]
    rcases lt_trichotomy w.im 0 with hneg | h0 | hpos
    · left; left; left; left
      rw [mem_stripSet] at hwx
      simp only [S₀, c, mem_preimage, mem_inter_iff, mem_stripSet, add_re, mul_re, ofReal_re,
        I_re, mul_zero, ofReal_im, I_im, mul_one, add_zero, Set.mem_ofPred_eq, add_im, mul_im]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · left; right; exact h0
    · rcases lt_trichotomy w.im (2 * Real.pi) with hmid | h2 | hhi
      · left; left; left; right
        exact ⟨hwx, hpos, hmid⟩
      · right; exact h2
      · left; left; right
        rw [mem_stripSet] at hwx
        simp only [S₀, c, mem_preimage, mem_inter_iff, mem_stripSet, sub_re, mul_re, ofReal_re,
          I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, Set.mem_ofPred_eq, sub_im, mul_im]
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hmem_union_pair : ∀ {A B : Set ℂ}, MeasurableSet A → MeasurableSet B →
      MemLp f 2 (volume.restrict A) → MemLp f 2 (volume.restrict B) →
      MemLp f 2 (volume.restrict (A ∪ B)) := fun {A B} hA_m hB_m hA hB ↦ by
    obtain ⟨gA, hgA_m, hgA_ae⟩ := hA.aestronglyMeasurable
    obtain ⟨gB, hgB_m, hgB_ae⟩ := hB.aestronglyMeasurable
    have hae_union : AEStronglyMeasurable f (volume.restrict (A ∪ B)) := by
      refine ⟨A.indicator gA + Aᶜ.indicator gB,
        (hgA_m.indicator hA_m).add (hgB_m.indicator hA_m.compl), ?_⟩
      filter_upwards [ae_restrict_of_ae (ae_imp_of_ae_restrict hgA_ae),
        ae_restrict_of_ae (ae_imp_of_ae_restrict hgB_ae),
        ae_restrict_mem (hA_m.union hB_m)] with w hwA hwB hwAB
      by_cases hw : w ∈ A
      · simp [indicator_of_mem hw, indicator_of_notMem (notMem_compl_iff.mpr hw), hwA hw]
      · simp [indicator_of_notMem hw, indicator_of_mem (mem_compl hw), hwB (hwAB.resolve_left hw)]
    have hA' : ∫⁻ x in A, ‖f x‖ₑ ^ (2 : ℝ) < ⊤ := by
      simpa [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hA.aestronglyMeasurable] using hA
    have hB' : ∫⁻ x in B, ‖f x‖ₑ ^ (2 : ℝ) < ⊤ := by
      simpa [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hB.aestronglyMeasurable] using hB
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hae_union]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    simp only [ENNReal.rpow_two] at hA' hB'
    exact (lintegral_mono' (Measure.restrict_union_le A B) le_rfl).trans_lt
      (by rw [lintegral_add_measure]; exact ENNReal.add_lt_top.mpr ⟨hA', hB'⟩)
  have hS₀_m : MeasurableSet S₀ :=
    ((isOpen_stripSet a₀ b₀).inter
      ((isOpen_lt continuous_const continuous_im).inter
        (isOpen_lt continuous_im continuous_const))).measurableSet
  have hline0_m : MeasurableSet {w : ℂ | w.im = 0} :=
    isClosed_eq continuous_im continuous_const |>.measurableSet
  have hline2π_m : MeasurableSet {w : ℂ | w.im = 2 * Real.pi} :=
    isClosed_eq continuous_im continuous_const |>.measurableSet
  have hmem_union : MemLp f 2 (volume.restrict
      (((fun w ↦ w + c) ⁻¹' S₀) ∪ S₀ ∪ ((fun w ↦ w - c) ⁻¹' S₀) ∪
        {w : ℂ | w.im = 0} ∪ {w : ℂ | w.im = 2 * Real.pi})) := by
    refine hmem_union_pair ((((measurable_add_const c hS₀_m).union hS₀_m).union
        (measurable_sub_const c hS₀_m)).union hline0_m) hline2π_m
      (hmem_union_pair (((measurable_add_const c hS₀_m).union hS₀_m).union
          (measurable_sub_const c hS₀_m)) hline0_m
        (hmem_union_pair ((measurable_add_const c hS₀_m).union hS₀_m) (measurable_sub_const c hS₀_m)
          (hmem_union_pair (measurable_add_const c hS₀_m) hS₀_m hf_shift_pos hf_S₀)
          hf_shift_neg) ?_) ?_
    · rw [Measure.restrict_eq_zero.mpr hline0]; simp [MemLp]
    · rw [Measure.restrict_eq_zero.mpr hline2π]; simp [MemLp]
  exact hmem_union.mono_measure (Measure.restrict_mono hsub le_rfl)

private lemma exists_sq_bound_of_tendsto_sub_sq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : Type*} [NormedAddCommGroup E]
    {fn : ℕ → α → E} {f : α → E}
    (hfn : ∀ n, MemLp (fn n) 2 μ) (hf : MemLp f 2 μ)
    (hlim : Tendsto (fun n ↦ ∫ x, ‖fn n x - f x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, ∫ x, ‖fn n x‖ ^ 2 ∂μ ≤ M := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let M_tail : ℝ := 2 + 2 * ∫ x, ‖f x‖ ^ 2 ∂μ
  let s_init : Finset ℝ := (Finset.range (N₀ + 1)).image (fun n ↦ ∫ x, ‖fn n x‖ ^ 2 ∂μ)
  let M_init : ℝ := s_init.sup' (by simp [s_init]) id
  refine ⟨max M_tail (max M_init 1),
    lt_max_of_lt_right (lt_max_of_lt_right zero_lt_one), fun n ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · have h1 : ∫ x, ‖fn n x - f x‖ ^ 2 ∂μ ≤ 1 := by
      have hd := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hd
      exact hd.le
    have hint1 : Integrable (fun x ↦ ‖fn n x - f x‖ ^ 2) μ := by
      simpa using ((hfn n).sub hf).integrable_norm_rpow (by norm_num) (by norm_num)
    have hint2 : Integrable (fun x ↦ ‖f x‖ ^ 2) μ := by
      simpa using hf.integrable_norm_rpow (by norm_num) (by norm_num)
    calc ∫ x, ‖fn n x‖ ^ 2 ∂μ
        ≤ ∫ x, (2 * ‖fn n x - f x‖ ^ 2 + 2 * ‖f x‖ ^ 2) ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
            ((hint1.const_mul 2).add (hint2.const_mul 2)) (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          have htri : ‖fn n x‖ ≤ ‖fn n x - f x‖ + ‖f x‖ := by
            simpa using norm_add_le (fn n x - f x) (f x)
          have hsq_tri : ‖fn n x‖ ^ 2 ≤ (‖fn n x - f x‖ + ‖f x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          linarith [sq_nonneg (‖fn n x - f x‖ - ‖f x‖)]
      _ = 2 * (∫ x, ‖fn n x - f x‖ ^ 2 ∂μ) + 2 * (∫ x, ‖f x‖ ^ 2 ∂μ) := by
          rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ M_tail := by dsimp [M_tail]; linarith
      _ ≤ max M_tail (max M_init 1) := le_max_left _ _
  · push Not at hn
    have hmem : (∫ x, ‖fn n x‖ ^ 2 ∂μ) ∈ s_init :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    exact (Finset.le_sup' id hmem).trans ((le_max_left M_init 1).trans (le_max_right M_tail _))

private lemma tendsto_integral_mul_zero_of_tendsto_sq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : ℕ → α → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) μ)
    (hg_meas : ∀ n, AEStronglyMeasurable (g n) μ)
    (hf_sq : ∀ n, Integrable (fun x ↦ (f n x) ^ 2) μ)
    (hg_sq : ∀ n, Integrable (fun x ↦ (g n x) ^ 2) μ)
    (hf_lim : Tendsto (fun n ↦ ∫ x, (f n x) ^ 2 ∂μ) atTop (𝓝 0))
    (hg_bnd : ∃ M : ℝ, 0 < M ∧ ∀ n, ∫ x, (g n x) ^ 2 ∂μ ≤ M) :
    Tendsto (fun n ↦ ∫ x, |f n x| * |g n x| ∂μ) atTop (𝓝 0) := by
  obtain ⟨M, hM_pos, hM⟩ := hg_bnd
  rw [Metric.tendsto_atTop]
  intro ε hε
  let t : ℝ := Real.sqrt (M / ε)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hM_pos hε)
  have ht_sq : t ^ 2 = M / ε := Real.sq_sqrt (div_pos hM_pos hε).le
  have hsecond : (1 / 2 : ℝ) * t⁻¹ ^ 2 * M = ε / 2 := by
    rw [inv_pow, ht_sq]
    field_simp [hM_pos.ne', hε.ne']
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf_lim (ε / t ^ 2) (div_pos hε (sq_pos_of_pos ht_pos))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hfn_nn : 0 ≤ ∫ x, (f n x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hfn_lt : ∫ x, (f n x) ^ 2 ∂μ < ε / t ^ 2 := by
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hfn_nn] at hd
    exact hd
  have hint_fg : Integrable (fun x ↦ |f n x| * |g n x|) μ := by
    refine Integrable.mono' (((hf_sq n).const_mul ((1 / 2 : ℝ) * t ^ 2)).add
      ((hg_sq n).const_mul ((1 / 2 : ℝ) * t⁻¹ ^ 2)))
      ((hf_meas n).norm.mul (hg_meas n).norm) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    have hsq0 : 0 ≤ (t * |f n x| - t⁻¹ * |g n x|) ^ 2 := sq_nonneg _
    have hmul1 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht_pos.ne'
    calc |f n x| * |g n x|
        = (t * |f n x|) * (t⁻¹ * |g n x|) := by
            calc |f n x| * |g n x| = (t * t⁻¹) * (|f n x| * |g n x|) := by rw [hmul1, one_mul]
              _ = (t * |f n x|) * (t⁻¹ * |g n x|) := by ring
      _ ≤ (1 / 2 : ℝ) * t ^ 2 * (f n x) ^ 2 + (1 / 2 : ℝ) * t⁻¹ ^ 2 * (g n x) ^ 2 := by
            nlinarith [sq_abs (f n x), sq_abs (g n x)]
  have hle : ∫ x, |f n x| * |g n x| ∂μ ≤
      (1 / 2 : ℝ) * t ^ 2 * (∫ x, (f n x) ^ 2 ∂μ) +
        (1 / 2 : ℝ) * t⁻¹ ^ 2 * (∫ x, (g n x) ^ 2 ∂μ) := by
    calc ∫ x, |f n x| * |g n x| ∂μ
        ≤ ∫ x, ((1 / 2 : ℝ) * t ^ 2 * (f n x) ^ 2 + (1 / 2 : ℝ) * t⁻¹ ^ 2 * (g n x) ^ 2) ∂μ := by
          refine integral_mono hint_fg
            (((hf_sq n).const_mul _).add ((hg_sq n).const_mul _)) fun x ↦ ?_
          have hsq0 : 0 ≤ (t * |f n x| - t⁻¹ * |g n x|) ^ 2 := sq_nonneg _
          have hmul1 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht_pos.ne'
          calc |f n x| * |g n x|
              = (t * |f n x|) * (t⁻¹ * |g n x|) := by
                  calc |f n x| * |g n x| = (t * t⁻¹) * (|f n x| * |g n x|) := by rw [hmul1, one_mul]
                    _ = (t * |f n x|) * (t⁻¹ * |g n x|) := by ring
            _ ≤ (1 / 2 : ℝ) * t ^ 2 * (f n x) ^ 2 + (1 / 2 : ℝ) * t⁻¹ ^ 2 * (g n x) ^ 2 := by
                  nlinarith [sq_abs (f n x), sq_abs (g n x)]
      _ = (1 / 2 : ℝ) * t ^ 2 * (∫ x, (f n x) ^ 2 ∂μ) +
            (1 / 2 : ℝ) * t⁻¹ ^ 2 * (∫ x, (g n x) ^ 2 ∂μ) := by
          rw [integral_add ((hf_sq n).const_mul _) ((hg_sq n).const_mul _),
            integral_const_mul, integral_const_mul]
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))]
  have h1 : (1 / 2 : ℝ) * t ^ 2 * (∫ x, (f n x) ^ 2 ∂μ) < ε / 2 := by
    calc (1 / 2 : ℝ) * t ^ 2 * (∫ x, (f n x) ^ 2 ∂μ)
        < (1 / 2 : ℝ) * t ^ 2 * (ε / t ^ 2) :=
          mul_lt_mul_of_pos_left hfn_lt (by positivity)
      _ = ε / 2 := by field_simp [(sq_pos_of_pos ht_pos).ne']
  have h2 : (1 / 2 : ℝ) * t⁻¹ ^ 2 * (∫ x, (g n x) ^ 2 ∂μ) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left (hM n) (by positivity)).trans_eq hsecond
  linarith

end StripTransportHelpers

/-! ### 2. Weak Piola Identity on Sub-Strips via Interior Mollification -/

section StripWeakPiola

private lemma weak_piola_substrip {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {h : ℂ → ℂ} (hW12 : MemW12Planar (annulusOpens r₁ r₂) h)
    {V : ℂ → ℂ} (hV_cd : ContDiff ℝ 1 V)
    (hV_div_bnd : ∃ M_div, 0 ≤ M_div ∧ ∀ w : ℂ,
      |(fderiv ℝ V w 1).re + (fderiv ℝ V w I).im| ≤ M_div)
    (hV_lip : ∃ C_V : ℝ≥0, LipschitzWith C_V V) (hV_zero : V 0 = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ (a₁ : ℝ) ∂(volume : Measure ℝ).restrict (Ioo (Real.log r₁ + 2 * δ) (Real.log r₂ - 2 * δ)),
      ∀ᵐ (b₁ : ℝ) ∂(volume : Measure ℝ).restrict (Ioo (Real.log r₁ + 2 * δ) (Real.log r₂ - 2 * δ)),
        a₁ < b₁ →
          ∫ p in Ioo a₁ b₁ ×ˢ Ioo 0 (2 * Real.pi),
              ((fderiv ℝ V (h (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) 1).re +
                (fderiv ℝ V (h (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) I).im) *
                (((weakFDerivPlanar (annulusOpens r₁ r₂) h
                    (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))).comp
                    (fderiv ℝ Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)))).det =
            (∫ τ in Ioo 0 (2 * Real.pi),
              (((weakFDerivPlanar (annulusOpens r₁ r₂) h
                  (Complex.exp ((b₁ : ℂ) + (τ : ℂ) * I))).comp
                  (fderiv ℝ Complex.exp ((b₁ : ℂ) + (τ : ℂ) * I))) I *
                starRingEnd ℂ (V (h (Complex.exp ((b₁ : ℂ) + (τ : ℂ) * I))))).im) -
            (∫ τ in Ioo 0 (2 * Real.pi),
              (((weakFDerivPlanar (annulusOpens r₁ r₂) h
                  (Complex.exp ((a₁ : ℂ) + (τ : ℂ) * I))).comp
                  (fderiv ℝ Complex.exp ((a₁ : ℂ) + (τ : ℂ) * I))) I *
                starRingEnd ℂ (V (h (Complex.exp ((a₁ : ℂ) + (τ : ℂ) * I))))).im) := by
  set a₀ := Real.log r₁
  set b₀ := Real.log r₂
  let u : ℂ → ℂ := h ∘ Complex.exp
  let Du : ℂ → (ℂ →L[ℝ] ℂ) := fun w ↦
    (weakFDerivPlanar (annulusOpens r₁ r₂) h (Complex.exp w)).comp (fderiv ℝ Complex.exp w)
  have hu_per : ∀ w : ℂ, u (w + (2 * Real.pi : ℂ) * I) = u w := fun w ↦ by
    simp [u, Complex.exp_add, Complex.exp_two_pi_mul_I]
  have hDu_per : ∀ w : ℂ, Du (w + (2 * Real.pi : ℂ) * I) = Du w := fun w ↦ by
    dsimp only [Du]
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, fderiv_cexp_eq', fderiv_cexp_eq',
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hDu_weak := hasWeakFDerivOn_comp_exp hr₁ hr hW12
  have hu_wide := memLp_stripWide_of_periodic hu_per (memLp_comp_exp_strip' hr₁ hr hW12.1)
  have hDu_wide := memLp_stripWide_of_periodic hDu_per (memLp_deriv_comp_exp_strip' hr₁ hr hW12)
  let S_wide : Set ℂ := stripSet a₀ b₀ ∩ {w : ℂ | -2 < w.im ∧ w.im < 2 * Real.pi + 2}
  let Ωδ : Opens ℂ := ⟨stripSet (a₀ + δ) (b₀ - δ) ∩ {w : ℂ | -2 < w.im ∧ w.im < 2 * Real.pi + 2},
    (isOpen_stripSet _ _).inter
      ((isOpen_lt continuous_const continuous_im).inter
        (isOpen_lt continuous_im continuous_const))⟩
  have hΩδ_sub_wide : (Ωδ : Set ℂ) ⊆ S_wide := fun w ⟨⟨h1, h2⟩, h3⟩ ↦
    ⟨⟨by linarith, by linarith⟩, h3⟩
  have hΩδ_sub_strip : (Ωδ : Set ℂ) ⊆ (stripOpens a₀ b₀ : Set ℂ) := fun w ⟨⟨h1, h2⟩, _⟩ ↦
    ⟨by linarith, by linarith⟩
  have hu_Ωδ : MemLp u 2 (volume.restrict (Ωδ : Set ℂ)) :=
    hu_wide.mono_measure (Measure.restrict_mono hΩδ_sub_wide le_rfl)
  have hDu_Ωδ : MemLp Du 2 (volume.restrict (Ωδ : Set ℂ)) :=
    hDu_wide.mono_measure (Measure.restrict_mono hΩδ_sub_wide le_rfl)
  let u_ext : ℂ → ℂ := (Ωδ : Set ℂ).indicator u
  let Du_ext : ℂ → (ℂ →L[ℝ] ℂ) := (Ωδ : Set ℂ).indicator Du
  have hu_ext_mem : MemLp u_ext 2 volume :=
    (memLp_indicator_iff_restrict Ωδ.isOpen.measurableSet.nullMeasurableSet).mpr hu_Ωδ
  have hDu_ext_mem : MemLp Du_ext 2 volume :=
    (memLp_indicator_iff_restrict Ωδ.isOpen.measurableSet.nullMeasurableSet).mpr hDu_Ωδ
  have hδ1 : 0 < min δ 1 := lt_min hδ zero_lt_one
  let φ : ℕ → ContDiffBump (0 : ℂ) := ContDiffBump.shrinking (half_pos hδ1)
  have hφ_tend : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking (half_pos hδ1)
  have hrOut_lt : ∀ n : ℕ, (φ n).rOut < min δ 1 := fun n ↦ by
    simp only [φ, ContDiffBump.rOut_shrinking]
    exact (div_le_self (half_pos hδ1).le (by linarith [n.cast_nonneg' (α := ℝ)])).trans_lt
      (half_lt_self hδ1)
  let u_n : ℕ → ℂ → ℂ := fun n ↦
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u_ext
  let Du_n : ℕ → ℂ → (ℂ →L[ℝ] ℂ) := fun n ↦
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Du_ext
  have hu_n_cd : ∀ n : ℕ, ContDiff ℝ ∞ (u_n n) := fun n ↦
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed
      (hu_ext_mem.locallyIntegrable one_le_two)
  have hball_Ωδ : ∀ (n : ℕ) (w : ℂ),
      a₀ + 2 * δ ≤ w.re ∧ w.re ≤ b₀ - 2 * δ → -1 ≤ w.im ∧ w.im ≤ 2 * Real.pi + 1 →
      Metric.closedBall w (φ n).rOut ⊆ (Ωδ : Set ℂ) := by
    intro n w ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ z hz
    have hdist : ‖z - w‖ < min δ 1 := by
      rw [← dist_eq_norm]; exact (mem_closedBall.mp hz).trans_lt (hrOut_lt n)
    have hdist_δ : ‖z - w‖ < δ := lt_of_lt_of_le hdist (min_le_left _ _)
    have hdist_1 : ‖z - w‖ < 1 := lt_of_lt_of_le hdist (min_le_right _ _)
    have hre : -δ < z.re - w.re ∧ z.re - w.re < δ :=
      abs_lt.mp ((Complex.abs_re_le_norm (z - w)).trans_lt hdist_δ)
    have him : -1 < z.im - w.im ∧ z.im - w.im < 1 :=
      abs_lt.mp ((Complex.abs_im_le_norm (z - w)).trans_lt hdist_1)
    exact ⟨⟨by linarith [hre.1], by linarith [hre.2]⟩,
      by linarith [him.1], by linarith [him.2]⟩
  have hfd_u_n : ∀ (n : ℕ) (w : ℂ),
      a₀ + 2 * δ ≤ w.re ∧ w.re ≤ b₀ - 2 * δ → -1 ≤ w.im ∧ w.im ≤ 2 * Real.pi + 1 →
      fderiv ℝ (u_n n) w = Du_n n w := by
    intro n w hxw hyw
    have hconv := (hDu_weak.mono hΩδ_sub_strip).fderiv_indicator_convolution_normed
      hu_Ωδ hDu_Ωδ one_le_two one_le_two (φ n) w (hball_Ωδ n w hxw hyw)
    simpa only [u_n, Du_n, u_ext, Du_ext, convolution_flip] using hconv
  have hu_n_per : ∀ (n : ℕ) (x : ℝ), x ∈ Icc (a₀ + 2 * δ) (b₀ - 2 * δ) →
      u_n n ((x : ℂ) + (2 * Real.pi : ℂ) * I) = u_n n (x : ℂ) ∧
        (fderiv ℝ (u_n n) ((x : ℂ) + (2 * Real.pi : ℂ) * I)) 1 =
          (fderiv ℝ (u_n n) (x : ℂ)) 1 := by
    intro n x hx
    let c : ℂ := ((2 * Real.pi : ℝ) : ℂ) * I
    have hc_eq : c = (2 * Real.pi : ℂ) * I := by simp [c]
    have hball1 : Metric.closedBall (x : ℂ) (φ n).rOut ⊆ (Ωδ : Set ℂ) :=
      hball_Ωδ n (x : ℂ) (by simpa using hx)
        (by simp only [ofReal_im]; constructor <;> linarith [Real.pi_pos])
    have hball2 : Metric.closedBall ((x : ℂ) + c) (φ n).rOut ⊆ (Ωδ : Set ℂ) :=
      hball_Ωδ n ((x : ℂ) + c) (by simpa [c] using hx)
        (by simp only [c, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]; constructor <;> linarith [Real.pi_pos])
    have hu_eq : u_n n ((x : ℂ) + c) = u_n n (x : ℂ) := by
      simp only [u_n, convolution_def, ContinuousLinearMap.lsmul_apply]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Metric.closedBall (0 : ℂ) (φ n).rOut
      · have hz1 : (x : ℂ) - t ∈ (Ωδ : Set ℂ) := hball1 (by
          simpa [Metric.mem_closedBall, dist_eq_norm] using ht)
        have hz2 : (x : ℂ) + c - t ∈ (Ωδ : Set ℂ) := hball2 (by
          have hdist : dist ((x : ℂ) + c - t) ((x : ℂ) + c) ≤ (φ n).rOut := by
            simpa [dist_eq_norm] using ht
          exact hdist)
        have hper_t : u ((x : ℂ) + c - t) = u ((x : ℂ) - t) := by
          have heq : (x : ℂ) + c - t = ((x : ℂ) - t) + (2 * Real.pi : ℂ) * I := by
            rw [hc_eq]; ring
          rw [heq]; exact hu_per _
        simp only [u_ext, indicator_of_mem hz1, indicator_of_mem hz2, hper_t]
      · have hnot_supp : t ∉ tsupport ((φ n).normed volume) := by
          rwa [ContDiffBump.tsupport_normed_eq]
        dsimp only
        rw [image_eq_zero_of_notMem_tsupport hnot_supp, zero_smul, zero_smul]
    have hDu_eq : Du_n n ((x : ℂ) + c) = Du_n n (x : ℂ) := by
      simp only [Du_n, convolution_def, ContinuousLinearMap.lsmul_apply]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Metric.closedBall (0 : ℂ) (φ n).rOut
      · have hz1 : (x : ℂ) - t ∈ (Ωδ : Set ℂ) := hball1 (by
          simpa [Metric.mem_closedBall, dist_eq_norm] using ht)
        have hz2 : (x : ℂ) + c - t ∈ (Ωδ : Set ℂ) := hball2 (by
          have hdist : dist ((x : ℂ) + c - t) ((x : ℂ) + c) ≤ (φ n).rOut := by
            simpa [dist_eq_norm] using ht
          exact hdist)
        have hper_t : Du ((x : ℂ) + c - t) = Du ((x : ℂ) - t) := by
          have heq : (x : ℂ) + c - t = ((x : ℂ) - t) + (2 * Real.pi : ℂ) * I := by
            rw [hc_eq]; ring
          rw [heq]; exact hDu_per _
        simp only [Du_ext, indicator_of_mem hz1, indicator_of_mem hz2, hper_t]
      · have hnot_supp : t ∉ tsupport ((φ n).normed volume) := by
          rwa [ContDiffBump.tsupport_normed_eq]
        dsimp only
        rw [image_eq_zero_of_notMem_tsupport hnot_supp, zero_smul, zero_smul]
    rw [← hc_eq]
    refine ⟨hu_eq, ?_⟩
    rw [hfd_u_n n ((x : ℂ) + c) (by simpa [c] using hx)
        (by simp only [c, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]; constructor <;> linarith [Real.pi_pos]),
      hfd_u_n n (x : ℂ) (by simpa using hx)
        (by simp only [ofReal_im]; constructor <;> linarith [Real.pi_pos]), hDu_eq]
  let Rδ : Set (ℝ × ℝ) := Ioo (a₀ + 2 * δ) (b₀ - 2 * δ) ×ˢ Ioo 0 (2 * Real.pi)
  let Sδ : Set ℂ := Complex.measurableEquivRealProd ⁻¹' Rδ
  have hSδ_Ωδ : Sδ ⊆ (Ωδ : Set ℂ) := by
    intro w hw
    simp only [Sδ, Rδ, mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod, mem_Ioo] at hw
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hconv_u_Sδ : Tendsto (fun n ↦ eLpNorm (u_n n - u) 2 (volume.restrict Sδ)) atTop (𝓝 0) := by
    have h0 := TauCeti.tendsto_eLpNorm_normed_convolution_sub (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      hφ_tend hu_ext_mem
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ ↦ zero_le) fun n ↦ ?_
    refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem (Complex.measurableEquivRealProd.measurable
      (measurableSet_Ioo.prod measurableSet_Ioo))] with w hw
    have hwΩ : w ∈ (Ωδ : Set ℂ) := hSδ_Ωδ hw
    change u_n n w - u w =
      ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u_ext) w - u_ext w
    simp only [u_n, u_ext, indicator_of_mem hwΩ]
  have hconv_Du_Sδ : Tendsto (fun n ↦ eLpNorm (Du_n n - Du) 2 (volume.restrict Sδ))
      atTop (𝓝 0) := by
    have h0 := TauCeti.tendsto_eLpNorm_normed_convolution_sub (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      hφ_tend hDu_ext_mem
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ ↦ zero_le) fun n ↦ ?_
    refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem (Complex.measurableEquivRealProd.measurable
      (measurableSet_Ioo.prod measurableSet_Ioo))] with w hw
    have hwΩ : w ∈ (Ωδ : Set ℂ) := hSδ_Ωδ hw
    change Du_n n w - Du w =
      ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Du_ext) w - Du_ext w
    simp only [Du_n, Du_ext, indicator_of_mem hwΩ]
  let Ψ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * I
  have hRδ_meas : MeasurableSet Rδ := measurableSet_Ioo.prod measurableSet_Ioo
  have hmp_Sδ_Rδ : MeasurePreserving Complex.measurableEquivRealProd
      (volume.restrict Sδ) (volume.restrict Rδ) :=
    Complex.volume_preserving_equiv_real_prod.restrict_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding Rδ
  have hmp_Rδ : Measure.map Complex.measurableEquivRealProd (volume.restrict Sδ) =
      volume.restrict Rδ := hmp_Sδ_Rδ.map_eq
  have hpre_symm : Complex.measurableEquivRealProd.symm ⁻¹' Sδ = Rδ := by
    ext p; simp [Sδ]
  have hmp_Rδ_Sδ : MeasurePreserving Complex.measurableEquivRealProd.symm
      (volume.restrict Rδ) (volume.restrict Sδ) := by
    rw [← hpre_symm]
    exact Complex.volume_preserving_equiv_real_prod.symm.restrict_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding Sδ
  have hu_Rδ : MemLp (fun p : ℝ × ℝ ↦ u (Ψ p)) 2 (volume.restrict Rδ) := by
    have hu_Sδ : MemLp u 2 (volume.restrict Sδ) :=
      hu_Ωδ.mono_measure (Measure.restrict_mono hSδ_Ωδ le_rfl)
    refine (hu_Sδ.comp_measurePreserving hmp_Rδ_Sδ).ae_eq (Eventually.of_forall fun p ↦ ?_)
    simp [Ψ, Complex.measurableEquivRealProd, Complex.equivRealProdCLM_symm_apply]
  have hDu_Rδ : MemLp (fun p : ℝ × ℝ ↦ Du (Ψ p)) 2 (volume.restrict Rδ) := by
    have hDu_Sδ : MemLp Du 2 (volume.restrict Sδ) :=
      hDu_Ωδ.mono_measure (Measure.restrict_mono hSδ_Ωδ le_rfl)
    refine (hDu_Sδ.comp_measurePreserving hmp_Rδ_Sδ).ae_eq (Eventually.of_forall fun p ↦ ?_)
    simp [Ψ, Complex.measurableEquivRealProd, Complex.equivRealProdCLM_symm_apply]
  have hRδ_fin : IsFiniteMeasure (volume.restrict Rδ) := by
    refine ⟨?_⟩
    dsimp only [Rδ]
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hu_n_Rδ : ∀ n : ℕ, MemLp (fun p : ℝ × ℝ ↦ u_n n (Ψ p)) 2 (volume.restrict Rδ) := by
    intro n
    have hcont : Continuous (fun p : ℝ × ℝ ↦ u_n n (Ψ p)) :=
      (hu_n_cd n).continuous.comp (by fun_prop : Continuous Ψ)
    obtain ⟨C, hC⟩ :=
      (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont.continuousOn
    exact MemLp.of_bound hcont.aestronglyMeasurable C
      (ae_restrict_of_forall_mem hRδ_meas fun p hp ↦ hC p ⟨Ioo_subset_Icc_self hp.1,
        Ioo_subset_Icc_self hp.2⟩)
  have hDu_n_Rδ : ∀ n : ℕ, MemLp (fun p : ℝ × ℝ ↦ Du_n n (Ψ p)) 2 (volume.restrict Rδ) := by
    intro n
    have hDu_n_cont : Continuous (Du_n n) :=
      ((φ n).hasCompactSupport_normed.contDiff_convolution_left _
        ((φ n).contDiff_normed (n := ⊤))
        (hDu_ext_mem.locallyIntegrable one_le_two)).continuous
    have hcont : Continuous (fun p : ℝ × ℝ ↦ Du_n n (Ψ p)) :=
      hDu_n_cont.comp (by fun_prop : Continuous Ψ)
    obtain ⟨C, hC⟩ :=
      (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont.continuousOn
    exact MemLp.of_bound hcont.aestronglyMeasurable C
      (ae_restrict_of_forall_mem hRδ_meas fun p hp ↦ hC p ⟨Ioo_subset_Icc_self hp.1,
        Ioo_subset_Icc_self hp.2⟩)
  have hconv_u_Rδ : Tendsto (fun n ↦
      eLpNorm (fun p : ℝ × ℝ ↦ u_n n (Ψ p) - u (Ψ p)) 2 (volume.restrict Rδ)) atTop (𝓝 0) := by
    refine hconv_u_Sδ.congr fun n ↦ ?_
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u_n n (Ψ p) - u (Ψ p))
        (Measure.map Complex.measurableEquivRealProd (volume.restrict Sδ)) := by
      rw [hmp_Rδ]; exact (hu_n_Rδ n).aestronglyMeasurable.sub hu_Rδ.aestronglyMeasurable
    rw [← hmp_Rδ, eLpNorm_map_measure hmeas Complex.measurableEquivRealProd.measurable.aemeasurable]
    exact eLpNorm_congr_ae (Eventually.of_forall fun w ↦ by
      simp [Ψ, Complex.measurableEquivRealProd, re_add_im])
  have hconv_Du_Rδ : Tendsto (fun n ↦
      eLpNorm (fun p : ℝ × ℝ ↦ Du_n n (Ψ p) - Du (Ψ p)) 2 (volume.restrict Rδ)) atTop (𝓝 0) := by
    refine hconv_Du_Sδ.congr fun n ↦ ?_
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Du_n n (Ψ p) - Du (Ψ p))
        (Measure.map Complex.measurableEquivRealProd (volume.restrict Sδ)) := by
      rw [hmp_Rδ]; exact (hDu_n_Rδ n).aestronglyMeasurable.sub hDu_Rδ.aestronglyMeasurable
    rw [← hmp_Rδ, eLpNorm_map_measure hmeas Complex.measurableEquivRealProd.measurable.aemeasurable]
    exact eLpNorm_congr_ae (Eventually.of_forall fun w ↦ by
      simp [Ψ, Complex.measurableEquivRealProd, re_add_im])
  let μx : Measure ℝ := volume.restrict (Ioo (a₀ + 2 * δ) (b₀ - 2 * δ))
  let μτ : Measure ℝ := volume.restrict (Ioo 0 (2 * Real.pi))
  have : IsFiniteMeasure μx :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μτ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hRδ_prod : volume.restrict Rδ = μx.prod μτ := by
    dsimp [Rδ, μx, μτ]; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hsq_of_eLpNorm : ∀ {E : Type} [NormedAddCommGroup E] {fn : ℕ → ℝ × ℝ → E},
      (∀ n, MemLp (fn n) 2 (volume.restrict Rδ)) →
      Tendsto (fun n ↦ eLpNorm (fn n) 2 (volume.restrict Rδ)) atTop (𝓝 0) →
      Tendsto (fun n ↦ ∫ p in Rδ, ‖fn n p‖ ^ 2) atTop (𝓝 0) := by
    intro E _ fn hfn hlim
    have h0 : Tendsto (fun n ↦ (eLpNorm (fn n) 2 (volume.restrict Rδ)).toReal ^ 2) atTop (𝓝 0) := by
      simpa using ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim).pow 2
    refine h0.congr fun n ↦ ?_
    rw [(hfn n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) _)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← one_div, ← Real.sqrt_eq_rpow]
    exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsq_u_lim : Tendsto (fun n ↦ ∫ p in Rδ, ‖u_n n (Ψ p) - u (Ψ p)‖ ^ 2) atTop (𝓝 0) :=
    hsq_of_eLpNorm (fun n ↦ (hu_n_Rδ n).sub hu_Rδ) hconv_u_Rδ
  have hsq_Du_lim : Tendsto (fun n ↦ ∫ p in Rδ, ‖Du_n n (Ψ p) - Du (Ψ p)‖ ^ 2) atTop (𝓝 0) :=
    hsq_of_eLpNorm (fun n ↦ (hDu_n_Rδ n).sub hDu_Rδ) hconv_Du_Rδ
  obtain ⟨C_V, hC_V⟩ := hV_lip
  have hV_norm_le : ∀ w : ℂ, ‖V w‖ ≤ (C_V : ℝ) * ‖w‖ := fun w ↦ by
    simpa [hV_zero, dist_zero_right] using hC_V.norm_sub_le w 0
  obtain ⟨M_u, hM_u_pos, hM_u⟩ :=
    exists_sq_bound_of_tendsto_sub_sq_zero hu_n_Rδ hu_Rδ hsq_u_lim
  obtain ⟨M_D, hM_D_pos, hM_D⟩ :=
    exists_sq_bound_of_tendsto_sub_sq_zero hDu_n_Rδ hDu_Rδ hsq_Du_lim
  have hbdry_prod_lim : Tendsto (fun n ↦ ∫ p in Rδ,
      |(Du_n n (Ψ p) I * starRingEnd ℂ (V (u_n n (Ψ p)))).im -
        (Du (Ψ p) I * starRingEnd ℂ (V (u (Ψ p)))).im|) atTop (𝓝 0) := by
    have hterm1 : Tendsto (fun n ↦ ∫ p in Rδ,
        ‖Du_n n (Ψ p) - Du (Ψ p)‖ * ((C_V : ℝ) * ‖u_n n (Ψ p)‖)) atTop (𝓝 0) := by
      have h := tendsto_integral_mul_zero_of_tendsto_sq_zero (μ := volume.restrict Rδ)
        (f := fun n p ↦ ‖Du_n n (Ψ p) - Du (Ψ p)‖)
        (g := fun n p ↦ (C_V : ℝ) * ‖u_n n (Ψ p)‖)
        (fun n ↦ ((hDu_n_Rδ n).sub hDu_Rδ).aestronglyMeasurable.norm)
        (fun n ↦ (hu_n_Rδ n).aestronglyMeasurable.norm.const_mul _)
        (fun n ↦ by
          simpa using ((hDu_n_Rδ n).sub hDu_Rδ).integrable_norm_rpow (by norm_num) (by norm_num))
        (fun n ↦ by
          simpa [mul_pow] using
            ((hu_n_Rδ n).integrable_norm_rpow (by norm_num) (by norm_num)).const_mul
              ((C_V : ℝ) ^ 2))
        (by simpa using hsq_Du_lim)
        ⟨(C_V : ℝ) ^ 2 * M_u + 1, by positivity, fun n ↦ by
          calc ∫ p in Rδ, ((C_V : ℝ) * ‖u_n n (Ψ p)‖) ^ 2
              = (C_V : ℝ) ^ 2 * ∫ p in Rδ, ‖u_n n (Ψ p)‖ ^ 2 := by
                  simp_rw [mul_pow]; exact integral_const_mul _ _
            _ ≤ (C_V : ℝ) ^ 2 * M_u := mul_le_mul_of_nonneg_left (hM_u n) (sq_nonneg _)
            _ ≤ (C_V : ℝ) ^ 2 * M_u + 1 := le_add_of_nonneg_right zero_le_one⟩
      refine h.congr fun n ↦ integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      rw [abs_norm, abs_of_nonneg (mul_nonneg C_V.coe_nonneg (norm_nonneg _))]
    have hterm2 : Tendsto (fun n ↦ ∫ p in Rδ,
        ((C_V : ℝ) * ‖u_n n (Ψ p) - u (Ψ p)‖) * ‖Du (Ψ p)‖) atTop (𝓝 0) := by
      have h := tendsto_integral_mul_zero_of_tendsto_sq_zero (μ := volume.restrict Rδ)
        (f := fun n p ↦ (C_V : ℝ) * ‖u_n n (Ψ p) - u (Ψ p)‖)
        (g := fun _ p ↦ ‖Du (Ψ p)‖)
        (fun n ↦ ((hu_n_Rδ n).sub hu_Rδ).aestronglyMeasurable.norm.const_mul _)
        (fun _ ↦ hDu_Rδ.aestronglyMeasurable.norm)
        (fun n ↦ by
          simpa [mul_pow] using
            (((hu_n_Rδ n).sub hu_Rδ).integrable_norm_rpow (by norm_num) (by norm_num)).const_mul
              ((C_V : ℝ) ^ 2))
        (fun _ ↦ by simpa using hDu_Rδ.integrable_norm_rpow (by norm_num) (by norm_num))
        (by
          have h0 : Tendsto (fun n ↦ (C_V : ℝ) ^ 2 * ∫ p in Rδ, ‖u_n n (Ψ p) - u (Ψ p)‖ ^ 2)
              atTop (𝓝 0) := by simpa using hsq_u_lim.const_mul ((C_V : ℝ) ^ 2)
          refine h0.congr fun n ↦ ?_
          simp_rw [mul_pow]; exact (integral_const_mul _ _).symm)
        ⟨(∫ p in Rδ, ‖Du (Ψ p)‖ ^ 2) + 1,
          add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ sq_nonneg _) zero_lt_one,
          fun _ ↦ by simp⟩
      refine h.congr fun n ↦ integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      rw [abs_of_nonneg (mul_nonneg C_V.coe_nonneg (norm_nonneg _)), abs_norm]
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (by simpa using hterm1.add hterm2)
    have hint_b1 : IntegrableOn (fun p ↦ ‖Du_n n (Ψ p) - Du (Ψ p)‖ * ((C_V : ℝ) * ‖u_n n (Ψ p)‖))
        Rδ volume :=
      ((hDu_n_Rδ n).sub hDu_Rδ).norm.integrable_mul ((hu_n_Rδ n).norm.const_smul (C_V : ℝ))
    have hint_b2 : IntegrableOn (fun p ↦ ((C_V : ℝ) * ‖u_n n (Ψ p) - u (Ψ p)‖) * ‖Du (Ψ p)‖)
        Rδ volume :=
      (((hu_n_Rδ n).sub hu_Rδ).norm.const_smul (C_V : ℝ)).integrable_mul hDu_Rδ.norm
    calc ∫ p in Rδ, |(Du_n n (Ψ p) I * starRingEnd ℂ (V (u_n n (Ψ p)))).im -
            (Du (Ψ p) I * starRingEnd ℂ (V (u (Ψ p)))).im|
        ≤ ∫ p in Rδ, (‖Du_n n (Ψ p) - Du (Ψ p)‖ * ((C_V : ℝ) * ‖u_n n (Ψ p)‖) +
            ((C_V : ℝ) * ‖u_n n (Ψ p) - u (Ψ p)‖) * ‖Du (Ψ p)‖) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (hint_b1.add hint_b2) (Eventually.of_forall fun p ↦ ?_)
          have hdiff : Du_n n (Ψ p) I * starRingEnd ℂ (V (u_n n (Ψ p))) -
              Du (Ψ p) I * starRingEnd ℂ (V (u (Ψ p))) =
              (Du_n n (Ψ p) I - Du (Ψ p) I) * starRingEnd ℂ (V (u_n n (Ψ p))) +
                Du (Ψ p) I * starRingEnd ℂ (V (u_n n (Ψ p)) - V (u (Ψ p))) := by
            simp only [map_sub]; ring
          calc |(Du_n n (Ψ p) I * starRingEnd ℂ (V (u_n n (Ψ p)))).im -
                  (Du (Ψ p) I * starRingEnd ℂ (V (u (Ψ p)))).im|
              = |(Du_n n (Ψ p) I * starRingEnd ℂ (V (u_n n (Ψ p))) -
                  Du (Ψ p) I * starRingEnd ℂ (V (u (Ψ p)))).im| := by simp
            _ ≤ ‖Du_n n (Ψ p) I * starRingEnd ℂ (V (u_n n (Ψ p))) -
                  Du (Ψ p) I * starRingEnd ℂ (V (u (Ψ p)))‖ := abs_im_le_norm _
            _ ≤ ‖(Du_n n (Ψ p) I - Du (Ψ p) I) * starRingEnd ℂ (V (u_n n (Ψ p)))‖ +
                  ‖Du (Ψ p) I * starRingEnd ℂ (V (u_n n (Ψ p)) - V (u (Ψ p)))‖ := by
                rw [hdiff]; exact norm_add_le _ _
            _ ≤ ‖Du_n n (Ψ p) - Du (Ψ p)‖ * ((C_V : ℝ) * ‖u_n n (Ψ p)‖) +
                  ((C_V : ℝ) * ‖u_n n (Ψ p) - u (Ψ p)‖) * ‖Du (Ψ p)‖ := by
                rw [norm_mul, norm_mul, norm_conj, norm_conj]
                refine add_le_add ?_ ?_
                · refine mul_le_mul ?_ (hV_norm_le _) (norm_nonneg _) (norm_nonneg _)
                  simpa using ContinuousLinearMap.le_opNorm (Du_n n (Ψ p) - Du (Ψ p)) I
                · rw [mul_comm]
                  refine mul_le_mul
                    (by simpa [dist_eq_norm] using hC_V.norm_sub_le (u_n n (Ψ p)) (u (Ψ p)))
                    (by simpa using ContinuousLinearMap.le_opNorm (Du (Ψ p)) I)
                    (norm_nonneg _) (mul_nonneg C_V.coe_nonneg (norm_nonneg _))
      _ = (∫ p in Rδ, ‖Du_n n (Ψ p) - Du (Ψ p)‖ * ((C_V : ℝ) * ‖u_n n (Ψ p)‖)) +
            ∫ p in Rδ, ((C_V : ℝ) * ‖u_n n (Ψ p) - u (Ψ p)‖) * ‖Du (Ψ p)‖ :=
          integral_add hint_b1 hint_b2
  have hdet_prod_lim : Tendsto (fun n ↦ ∫ p in Rδ,
      |(Du_n n (Ψ p)).det - (Du (Ψ p)).det|) atTop (𝓝 0) := by
    have h1 := tendsto_integral_mul_zero_of_tendsto_sq_zero (μ := volume.restrict Rδ)
      (f := fun n p ↦ ‖Du_n n (Ψ p) - Du (Ψ p)‖) (g := fun n p ↦ ‖Du_n n (Ψ p)‖)
      (fun n ↦ ((hDu_n_Rδ n).sub hDu_Rδ).aestronglyMeasurable.norm)
      (fun n ↦ (hDu_n_Rδ n).aestronglyMeasurable.norm)
      (fun n ↦ by
        simpa using ((hDu_n_Rδ n).sub hDu_Rδ).integrable_norm_rpow (by norm_num) (by norm_num))
      (fun n ↦ by simpa using (hDu_n_Rδ n).integrable_norm_rpow (by norm_num) (by norm_num))
      (by simpa using hsq_Du_lim) ⟨M_D, hM_D_pos, hM_D⟩
    have h2 := tendsto_integral_mul_zero_of_tendsto_sq_zero (μ := volume.restrict Rδ)
      (f := fun n p ↦ ‖Du_n n (Ψ p) - Du (Ψ p)‖) (g := fun _ p ↦ ‖Du (Ψ p)‖)
      (fun n ↦ ((hDu_n_Rδ n).sub hDu_Rδ).aestronglyMeasurable.norm)
      (fun _ ↦ hDu_Rδ.aestronglyMeasurable.norm)
      (fun n ↦ by
        simpa using ((hDu_n_Rδ n).sub hDu_Rδ).integrable_norm_rpow (by norm_num) (by norm_num))
      (fun _ ↦ by simpa using hDu_Rδ.integrable_norm_rpow (by norm_num) (by norm_num))
      (by simpa using hsq_Du_lim)
      ⟨(∫ p in Rδ, ‖Du (Ψ p)‖ ^ 2) + 1,
        add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ sq_nonneg _) zero_lt_one,
        fun _ ↦ by simp⟩
    have hsum : Tendsto (fun n ↦ 2 * ∫ p in Rδ,
        (‖Du_n n (Ψ p) - Du (Ψ p)‖ * ‖Du_n n (Ψ p)‖ +
          ‖Du_n n (Ψ p) - Du (Ψ p)‖ * ‖Du (Ψ p)‖)) atTop (𝓝 0) := by
      have h1' : Tendsto (fun n ↦ ∫ p in Rδ, ‖Du_n n (Ψ p) - Du (Ψ p)‖ * ‖Du_n n (Ψ p)‖)
          atTop (𝓝 0) :=
        h1.congr fun n ↦ integral_congr_ae (Eventually.of_forall fun p ↦ by simp only [abs_norm])
      have h2' : Tendsto (fun n ↦ ∫ p in Rδ, ‖Du_n n (Ψ p) - Du (Ψ p)‖ * ‖Du (Ψ p)‖)
          atTop (𝓝 0) :=
        h2.congr fun n ↦ integral_congr_ae (Eventually.of_forall fun p ↦ by simp only [abs_norm])
      have h0 : Tendsto (fun n ↦ 2 * ((∫ p in Rδ, ‖Du_n n (Ψ p) - Du (Ψ p)‖ * ‖Du_n n (Ψ p)‖) +
          ∫ p in Rδ, ‖Du_n n (Ψ p) - Du (Ψ p)‖ * ‖Du (Ψ p)‖)) atTop (𝓝 0) := by
        simpa using (h1'.add h2').const_mul 2
      refine h0.congr fun n ↦ ?_
      congr 1
      exact (integral_add (((hDu_n_Rδ n).sub hDu_Rδ).norm.integrable_mul (hDu_n_Rδ n).norm)
        (((hDu_n_Rδ n).sub hDu_Rδ).norm.integrable_mul hDu_Rδ.norm)).symm
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hsum
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (((((hDu_n_Rδ n).sub hDu_Rδ).norm.integrable_mul (hDu_n_Rδ n).norm).add
        (((hDu_n_Rδ n).sub hDu_Rδ).norm.integrable_mul hDu_Rδ.norm)).const_mul 2)
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [clm_det_planar, clm_det_planar]
    set A := Du_n n (Ψ p)
    set B := Du (Ψ p)
    have hdiff_id : ((A 1).re * (A I).im - (A I).re * (A 1).im) -
        ((B 1).re * (B I).im - (B I).re * (B 1).im) =
        (((A - B) 1).re * (A I).im + (B 1).re * ((A - B) I).im) -
          (((A - B) I).re * (A 1).im + (B I).re * ((A - B) 1).im) := by
      simp only [sub_apply, sub_re, sub_im]; ring
    have h1_le : |((A - B) 1).re| ≤ ‖A - B‖ :=
      (Complex.abs_re_le_norm _).trans (by simpa using ContinuousLinearMap.le_opNorm (A - B) 1)
    have hI_le : |((A - B) I).re| ≤ ‖A - B‖ :=
      (Complex.abs_re_le_norm _).trans (by simpa using ContinuousLinearMap.le_opNorm (A - B) I)
    have h1im_le : |((A - B) 1).im| ≤ ‖A - B‖ :=
      (Complex.abs_im_le_norm _).trans (by simpa using ContinuousLinearMap.le_opNorm (A - B) 1)
    have hIim_le : |((A - B) I).im| ≤ ‖A - B‖ :=
      (Complex.abs_im_le_norm _).trans (by simpa using ContinuousLinearMap.le_opNorm (A - B) I)
    have hA1 : |(A 1).im| ≤ ‖A‖ :=
      (Complex.abs_im_le_norm _).trans (by simpa using ContinuousLinearMap.le_opNorm A 1)
    have hAI : |(A I).im| ≤ ‖A‖ :=
      (Complex.abs_im_le_norm _).trans (by simpa using ContinuousLinearMap.le_opNorm A I)
    have hB1 : |(B 1).re| ≤ ‖B‖ :=
      (Complex.abs_re_le_norm _).trans (by simpa using ContinuousLinearMap.le_opNorm B 1)
    have hBI : |(B I).re| ≤ ‖B‖ :=
      (Complex.abs_re_le_norm _).trans (by simpa using ContinuousLinearMap.le_opNorm B I)
    rw [hdiff_id]
    calc |(((A - B) 1).re * (A I).im + (B 1).re * ((A - B) I).im) -
            (((A - B) I).re * (A 1).im + (B I).re * ((A - B) 1).im)|
        ≤ |((A - B) 1).re * (A I).im| + |(B 1).re * ((A - B) I).im| +
            (|((A - B) I).re * (A 1).im| + |(B I).re * ((A - B) 1).im|) :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      _ = |((A - B) 1).re| * |(A I).im| + |(B 1).re| * |((A - B) I).im| +
            (|((A - B) I).re| * |(A 1).im| + |(B I).re| * |((A - B) 1).im|) := by
          simp only [abs_mul]
      _ ≤ ‖A - B‖ * ‖A‖ + ‖B‖ * ‖A - B‖ + (‖A - B‖ * ‖A‖ + ‖B‖ * ‖A - B‖) := by
          gcongr
      _ = 2 * (‖A - B‖ * ‖A‖ + ‖A - B‖ * ‖B‖) := by ring
  obtain ⟨ns, hns, hns_u_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      hconv_u_Rδ).exists_seq_tendsto_ae
  let sliceErr : ℕ → ℝ → ℝ := fun k x ↦
    ∫ τ in Ioo 0 (2 * Real.pi),
      |(Du_n (ns k) (Ψ (x, τ)) I * starRingEnd ℂ (V (u_n (ns k) (Ψ (x, τ))))).im -
        (Du (Ψ (x, τ)) I * starRingEnd ℂ (V (u (Ψ (x, τ))))).im|
  have hint_k : ∀ k : ℕ, Integrable (fun p : ℝ × ℝ ↦
      |(Du_n (ns k) (Ψ p) I * starRingEnd ℂ (V (u_n (ns k) (Ψ p)))).im -
        (Du (Ψ p) I * starRingEnd ℂ (V (u (Ψ p)))).im|) (μx.prod μτ) := by
    intro k
    rw [← hRδ_prod]
    have h1 : IntegrableOn (fun p ↦ (Du_n (ns k) (Ψ p) I *
        starRingEnd ℂ (V (u_n (ns k) (Ψ p)))).im) Rδ volume :=
      (((ContinuousLinearMap.apply ℝ ℂ I).comp_memLp' (hDu_n_Rδ (ns k))).integrable_mul
        ((hC_V.comp_memLp hV_zero (hu_n_Rδ (ns k))).star)).im
    have h2 : IntegrableOn (fun p ↦ (Du (Ψ p) I *
        starRingEnd ℂ (V (u (Ψ p)))).im) Rδ volume :=
      (((ContinuousLinearMap.apply ℝ ℂ I).comp_memLp' hDu_Rδ).integrable_mul
        ((hC_V.comp_memLp hV_zero hu_Rδ).star)).im
    exact (h1.sub h2).norm
  have hsliceErr_L1 : Tendsto (fun k ↦ eLpNorm (sliceErr k - 0) 1 μx) atTop (𝓝 0) := by
    have h0 := hbdry_prod_lim.comp hns.tendsto_atTop
    have h0' : Tendsto (fun k ↦ ENNReal.ofReal (∫ p in Rδ,
        |(Du_n (ns k) (Ψ p) I * starRingEnd ℂ (V (u_n (ns k) (Ψ p)))).im -
          (Du (Ψ p) I * starRingEnd ℂ (V (u (Ψ p)))).im|)) atTop (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    rw [ENNReal.ofReal_zero] at h0'
    refine h0'.congr fun k ↦ ?_
    have hae_slice : AEStronglyMeasurable (sliceErr k) μx :=
      (hint_k k).aestronglyMeasurable.integral_prod_right'
    rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm hae_slice]
    have hint_slice : Integrable (sliceErr k) μx := (hint_k k).integral_prod_left
    have hnn : ∀ x, 0 ≤ sliceErr k x := fun x ↦ integral_nonneg fun _ ↦ abs_nonneg _
    have hfin : ∫⁻ x, ENNReal.ofReal (sliceErr k x) ∂μx ≠ ⊤ := by
      have h2 := hint_slice.2
      dsimp only [HasFiniteIntegral] at h2
      simp_rw [Real.eNorm_eq_ofReal (hnn _)] at h2
      exact h2.ne
    have h_int_eq : (∫ p in Rδ,
        |((Du_n (ns k) (Ψ p)) I * starRingEnd ℂ (V (u_n (ns k) (Ψ p)))).im -
          (Du (Ψ p) I * starRingEnd ℂ (V (u (Ψ p)))).im|) = ∫ x, sliceErr k x ∂μx := by
      rw [show (volume : Measure (ℝ × ℝ)).restrict Rδ = μx.prod μτ from hRδ_prod]
      exact MeasureTheory.integral_prod _ (hint_k k)
    rw [h_int_eq, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hae_slice,
      ENNReal.ofReal_toReal hfin]
    simp_rw [Real.eNorm_eq_ofReal (hnn _)]
  obtain ⟨ms, hms, hms_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hsliceErr_L1).exists_seq_tendsto_ae
  have hDu_n_cont : ∀ n : ℕ, Continuous (Du_n n) := fun n ↦
    ((φ n).hasCompactSupport_normed.contDiff_convolution_left _
      ((φ n).contDiff_normed (n := ⊤))
      (hDu_ext_mem.locallyIntegrable one_le_two)).continuous
  let I_bdry : ℝ → ℝ := fun x ↦
    ∫ τ in Ioo 0 (2 * Real.pi), (Du (Ψ (x, τ)) I * starRingEnd ℂ (V (u (Ψ (x, τ))))).im
  have hI_int_ae : ∀ᵐ x ∂μx, IntegrableOn (fun τ ↦
      (Du (Ψ (x, τ)) I * starRingEnd ℂ (V (u (Ψ (x, τ))))).im) (Ioo 0 (2 * Real.pi)) volume := by
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦
        (Du (Ψ p) I * starRingEnd ℂ (V (u (Ψ p)))).im) (μx.prod μτ) := by
      rw [← hRδ_prod]
      exact (((ContinuousLinearMap.apply ℝ ℂ I).comp_memLp' hDu_Rδ).integrable_mul
        ((hC_V.comp_memLp hV_zero hu_Rδ).star)).im
    exact hprod_int.prod_right_ae
  have hI_lim : ∀ᵐ x ∂μx, Tendsto (fun m ↦
      ∫ τ in Ioo 0 (2 * Real.pi),
        (Du_n (ns (ms m)) (Ψ (x, τ)) I * starRingEnd ℂ (V (u_n (ns (ms m)) (Ψ (x, τ))))).im)
      atTop (𝓝 (I_bdry x)) := by
    filter_upwards [hms_ae, hI_int_ae] with x hx_err hx_int
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) hx_err)
    have hΨ_x : Continuous fun τ : ℝ ↦ Ψ (x, τ) := by
      dsimp only [Ψ]
      exact Continuous.add continuous_const (Complex.continuous_ofReal.mul continuous_const)
    have h1 : IntegrableOn (fun τ ↦
        (Du_n (ns (ms m)) (Ψ (x, τ)) I * starRingEnd ℂ (V (u_n (ns (ms m)) (Ψ (x, τ))))).im)
        (Ioo 0 (2 * Real.pi)) volume :=
      (continuous_im.comp (((ContinuousLinearMap.apply ℝ ℂ I).continuous.comp
        ((hDu_n_cont (ns (ms m))).comp hΨ_x)).mul
        (continuous_star.comp (hV_cd.continuous.comp
          ((hu_n_cd (ns (ms m))).continuous.comp hΨ_x))))).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    dsimp only [I_bdry, sliceErr]
    rw [← integral_sub h1 hx_int, Real.norm_eq_abs]
    exact abs_integral_le_integral_abs
  clear_value u_n Du_n
  obtain ⟨M_div, hM_div_nn, hM_div⟩ := hV_div_bnd
  filter_upwards [hI_lim, ae_restrict_mem measurableSet_Ioo] with a₁ ha₁_lim ha₁_mem
  filter_upwards [hI_lim, ae_restrict_mem measurableSet_Ioo] with b₁ hb₁_lim hb₁_mem hab
  let R₁₂ : Set (ℝ × ℝ) := Ioo a₁ b₁ ×ˢ Ioo 0 (2 * Real.pi)
  have hR₁₂_sub : R₁₂ ⊆ Rδ :=
    prod_mono (Ioo_subset_Ioo ha₁_mem.1.le hb₁_mem.2.le) Subset.rfl
  have hR₁₂_meas : MeasurableSet R₁₂ := measurableSet_Ioo.prod measurableSet_Ioo
  have hstep : ∀ m : ℕ,
      (∫ p in R₁₂,
        ((fderiv ℝ V (u_n (ns (ms m)) (Ψ p)) 1).re +
          (fderiv ℝ V (u_n (ns (ms m)) (Ψ p)) I).im) *
          (Du_n (ns (ms m)) (Ψ p)).det) =
      (∫ τ in Ioo 0 (2 * Real.pi),
        (Du_n (ns (ms m)) (Ψ (b₁, τ)) I * starRingEnd ℂ (V (u_n (ns (ms m)) (Ψ (b₁, τ))))).im) -
      (∫ τ in Ioo 0 (2 * Real.pi),
        (Du_n (ns (ms m)) (Ψ (a₁, τ)) I * starRingEnd ℂ (V (u_n (ns (ms m)) (Ψ (a₁, τ))))).im) := by
    intro m
    have h_eq_lhs : (∫ p in R₁₂,
        ((fderiv ℝ V (u_n (ns (ms m)) (Ψ p)) 1).re +
          (fderiv ℝ V (u_n (ns (ms m)) (Ψ p)) I).im) *
          (Du_n (ns (ms m)) (Ψ p)).det) =
        ∫ p in R₁₂,
          ((fderiv ℝ V (u_n (ns (ms m)) (Ψ p)) 1).re +
            (fderiv ℝ V (u_n (ns (ms m)) (Ψ p)) I).im) *
            (fderiv ℝ (u_n (ns (ms m))) (Ψ p)).det := by
      refine setIntegral_congr_fun hR₁₂_meas fun p hp ↦ ?_
      have hp_Rδ := hR₁₂_sub hp
      rw [hfd_u_n (ns (ms m)) (Ψ p)
        ⟨by simpa [Ψ] using (mem_prod.mp hp_Rδ).1.1.le,
         by simpa [Ψ] using (mem_prod.mp hp_Rδ).1.2.le⟩
        ⟨by dsimp only [Ψ]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one,
              I_re, mul_zero, add_zero, zero_add]; linarith [(mem_prod.mp hp_Rδ).2.1],
         by dsimp only [Ψ]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one,
              I_re, mul_zero, add_zero, zero_add]; linarith [(mem_prod.mp hp_Rδ).2.2]⟩]
    have h_eq_b : (∫ τ in Ioo 0 (2 * Real.pi),
        (Du_n (ns (ms m)) (Ψ (b₁, τ)) I * starRingEnd ℂ (V (u_n (ns (ms m)) (Ψ (b₁, τ))))).im) =
        ∫ τ in Ioo 0 (2 * Real.pi),
          (fderiv ℝ (u_n (ns (ms m))) (Ψ (b₁, τ)) I *
            starRingEnd ℂ (V (u_n (ns (ms m)) (Ψ (b₁, τ))))).im := by
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      rw [hfd_u_n (ns (ms m)) (Ψ (b₁, τ))
        ⟨by simpa [Ψ] using hb₁_mem.1.le, by simpa [Ψ] using hb₁_mem.2.le⟩
        ⟨by dsimp only [Ψ]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one,
              I_re, mul_zero, add_zero, zero_add]; linarith [hτ.1],
         by dsimp only [Ψ]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one,
              I_re, mul_zero, add_zero, zero_add]; linarith [hτ.2]⟩]
    have h_eq_a : (∫ τ in Ioo 0 (2 * Real.pi),
        (Du_n (ns (ms m)) (Ψ (a₁, τ)) I * starRingEnd ℂ (V (u_n (ns (ms m)) (Ψ (a₁, τ))))).im) =
        ∫ τ in Ioo 0 (2 * Real.pi),
          (fderiv ℝ (u_n (ns (ms m))) (Ψ (a₁, τ)) I *
            starRingEnd ℂ (V (u_n (ns (ms m)) (Ψ (a₁, τ))))).im := by
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      rw [hfd_u_n (ns (ms m)) (Ψ (a₁, τ))
        ⟨by simpa [Ψ] using ha₁_mem.1.le, by simpa [Ψ] using ha₁_mem.2.le⟩
        ⟨by dsimp only [Ψ]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one,
              I_re, mul_zero, add_zero, zero_add]; linarith [hτ.1],
         by dsimp only [Ψ]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one,
              I_re, mul_zero, add_zero, zero_add]; linarith [hτ.2]⟩]
    rw [h_eq_lhs, h_eq_b, h_eq_a]
    exact smooth_piola_rectangle_integral ((hu_n_cd (ns (ms m))).of_le (by simp)) hV_cd hab.le
      fun x hx ↦ hu_n_per (ns (ms m)) x ⟨le_trans ha₁_mem.1.le hx.1, le_trans hx.2 hb₁_mem.2.le⟩
  have hlhs_lim : Tendsto (fun m ↦ ∫ p in R₁₂,
      ((fderiv ℝ V (u_n (ns (ms m)) (Ψ p)) 1).re +
        (fderiv ℝ V (u_n (ns (ms m)) (Ψ p)) I).im) *
        (Du_n (ns (ms m)) (Ψ p)).det)
      atTop (𝓝 (∫ p in R₁₂,
        ((fderiv ℝ V (u (Ψ p)) 1).re + (fderiv ℝ V (u (Ψ p)) I).im) * (Du (Ψ p)).det)) := by
    let divV : ℂ → ℝ := fun w ↦ (fderiv ℝ V w 1).re + (fderiv ℝ V w I).im
    have hdivV_cont : Continuous divV :=
      (continuous_re.comp ((ContinuousLinearMap.apply ℝ ℂ 1).continuous.comp
        (hV_cd.continuous_fderiv one_ne_zero))).add
      (continuous_im.comp ((ContinuousLinearMap.apply ℝ ℂ I).continuous.comp
        (hV_cd.continuous_fderiv one_ne_zero)))
    have hdet_Du_Rδ : IntegrableOn (fun p ↦ (Du (Ψ p)).det) Rδ volume := by
      have ha : MemLp (fun p ↦ Du (Ψ p) (1 : ℂ)) 2 (volume.restrict Rδ) :=
        (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).comp_memLp' hDu_Rδ
      have hb : MemLp (fun p ↦ Du (Ψ p) I) 2 (volume.restrict Rδ) :=
        (ContinuousLinearMap.apply ℝ ℂ I).comp_memLp' hDu_Rδ
      have hsub_int : IntegrableOn
          (fun p ↦ (Du (Ψ p) (1 : ℂ)).re * (Du (Ψ p) I).im -
            (Du (Ψ p) I).re * (Du (Ψ p) (1 : ℂ)).im)
          Rδ volume :=
        ((reCLM.comp_memLp' ha).integrable_mul (imCLM.comp_memLp' hb)).sub
          ((reCLM.comp_memLp' hb).integrable_mul (imCLM.comp_memLp' ha))
      exact hsub_int.congr_fun (fun p _ ↦ (clm_det_planar (Du (Ψ p))).symm) hRδ_meas
    have hdet_Du_int : IntegrableOn (fun p ↦ (Du (Ψ p)).det) R₁₂ volume :=
      hdet_Du_Rδ.mono_set hR₁₂_sub
    have hlim1 : Tendsto (fun m ↦ ∫ p in R₁₂,
        divV (u_n (ns (ms m)) (Ψ p)) * (Du (Ψ p)).det)
        atTop (𝓝 (∫ p in R₁₂, divV (u (Ψ p)) * (Du (Ψ p)).det)) := by
      refine tendsto_integral_of_dominated_convergence (fun p ↦ M_div * |(Du (Ψ p)).det|)
        (fun m ↦ (hdivV_cont.comp ((hu_n_cd (ns (ms m))).continuous.comp
          (by fun_prop : Continuous Ψ))).aestronglyMeasurable.mul hdet_Du_int.aestronglyMeasurable)
        (hdet_Du_int.norm.const_mul M_div)
        (fun m ↦ Eventually.of_forall fun p ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hM_div _) (abs_nonneg _)
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset hR₁₂_sub hns_u_ae] with p hp
        exact ((hdivV_cont.continuousAt.tendsto.comp hp).comp hms.tendsto_atTop).mul_const _
    have hdet_n_Rδ : ∀ m : ℕ, IntegrableOn (fun p ↦ (Du_n (ns (ms m)) (Ψ p)).det) Rδ volume := by
      intro m
      have hcont_det : Continuous (fun p : ℝ × ℝ ↦ (Du_n (ns (ms m)) (Ψ p)).det) := by
        simp_rw [clm_det_planar]
        have h1 : Continuous (fun p : ℝ × ℝ ↦ Du_n (ns (ms m)) (Ψ p) (1 : ℂ)) :=
          (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp
            ((hDu_n_cont (ns (ms m))).comp (by fun_prop : Continuous Ψ))
        have hI : Continuous (fun p : ℝ × ℝ ↦ Du_n (ns (ms m)) (Ψ p) I) :=
          (ContinuousLinearMap.apply ℝ ℂ I).continuous.comp
            ((hDu_n_cont (ns (ms m))).comp (by fun_prop : Continuous Ψ))
        exact ((continuous_re.comp h1).mul (continuous_im.comp hI)).sub
          ((continuous_re.comp hI).mul (continuous_im.comp h1))
      exact (hcont_det.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hlim2 : Tendsto (fun m ↦ ∫ p in R₁₂,
        divV (u_n (ns (ms m)) (Ψ p)) * ((Du_n (ns (ms m)) (Ψ p)).det - (Du (Ψ p)).det))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun m ↦ M_div * ∫ p in Rδ, |(Du_n (ns (ms m)) (Ψ p)).det - (Du (Ψ p)).det|)
          atTop (𝓝 0) := by
        simpa using (hdet_prod_lim.comp (hns.comp hms).tendsto_atTop).const_mul M_div
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun m ↦ ?_) h0)
      rw [sub_zero, Real.norm_eq_abs]
      calc |∫ p in R₁₂, divV (u_n (ns (ms m)) (Ψ p)) *
              ((Du_n (ns (ms m)) (Ψ p)).det - (Du (Ψ p)).det)|
          ≤ ∫ p in R₁₂, |divV (u_n (ns (ms m)) (Ψ p)) *
              ((Du_n (ns (ms m)) (Ψ p)).det - (Du (Ψ p)).det)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ p in R₁₂, M_div * |(Du_n (ns (ms m)) (Ψ p)).det - (Du (Ψ p)).det| := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              ((IntegrableOn.mono_set ((hdet_n_Rδ m).sub hdet_Du_Rδ).norm hR₁₂_sub).const_mul M_div)
              (Eventually.of_forall fun p ↦ ?_)
            dsimp only
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hM_div _) (abs_nonneg _)
        _ = M_div * ∫ p in R₁₂, |(Du_n (ns (ms m)) (Ψ p)).det - (Du (Ψ p)).det| :=
            integral_const_mul _ _
        _ ≤ M_div * ∫ p in Rδ, |(Du_n (ns (ms m)) (Ψ p)).det - (Du (Ψ p)).det| :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_set
              ((hdet_n_Rδ m).sub hdet_Du_Rδ).norm (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Eventually.of_forall fun _ hp ↦ hR₁₂_sub hp)) hM_div_nn
    have hsplit_lim : Tendsto (fun m ↦
        (∫ p in R₁₂, divV (u_n (ns (ms m)) (Ψ p)) * (Du (Ψ p)).det) +
          ∫ p in R₁₂, divV (u_n (ns (ms m)) (Ψ p)) *
            ((Du_n (ns (ms m)) (Ψ p)).det - (Du (Ψ p)).det))
        atTop (𝓝 (∫ p in R₁₂, divV (u (Ψ p)) * (Du (Ψ p)).det)) := by
      simpa using hlim1.add hlim2
    refine hsplit_lim.congr fun m ↦ ?_
    have hi1 : IntegrableOn (fun p ↦ divV (u_n (ns (ms m)) (Ψ p)) * (Du (Ψ p)).det) R₁₂ volume :=
      hdet_Du_int.bdd_mul (hdivV_cont.comp ((hu_n_cd (ns (ms m))).continuous.comp
        (by fun_prop : Continuous Ψ))).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ hM_div _)
    have hi2 : IntegrableOn (fun p ↦
        divV (u_n (ns (ms m)) (Ψ p)) * ((Du_n (ns (ms m)) (Ψ p)).det - (Du (Ψ p)).det))
        R₁₂ volume :=
      (((hdet_n_Rδ m).sub hdet_Du_Rδ).mono_set hR₁₂_sub).bdd_mul
        (hdivV_cont.comp ((hu_n_cd (ns (ms m))).continuous.comp
          (by fun_prop : Continuous Ψ))).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ hM_div _)
    rw [← integral_add hi1 hi2]
    refine setIntegral_congr_fun hR₁₂_meas fun p _ ↦ ?_
    dsimp only [divV]; ring
  exact tendsto_nhds_unique (hlhs_lim.congr fun m ↦ hstep m) (hb₁_lim.sub ha₁_lim)

/-- For $h \in W^{1,2}(\mathbb{A}(r_1, r_2), \mathbb{C})$ and any globally Lipschitz $C^1$
vector field $V : \mathbb{C} \to \mathbb{C}$ with bounded divergence and $V(0) = 0$, there
exists a full-measure subset $E \subseteq (\log r_1, \log r_2)$ such that the weak Piola
divergence identity holds on $(a_1, b_1) \times (0, 2\pi)$ for every $a_1 < b_1$ in $E$. -/
theorem exists_ae_weak_piola_strip {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {h : ℂ → ℂ} (hW12 : MemW12Planar (annulusOpens r₁ r₂) h)
    {V : ℂ → ℂ} (hV_cd : ContDiff ℝ 1 V)
    (hV_div_bnd : ∃ M_div, 0 ≤ M_div ∧ ∀ w : ℂ,
      |(fderiv ℝ V w 1).re + (fderiv ℝ V w I).im| ≤ M_div)
    (hV_lip : ∃ C_V : ℝ≥0, LipschitzWith C_V V) (hV_zero : V 0 = 0) :
    ∃ E : Set ℝ, E ⊆ Ioo (Real.log r₁) (Real.log r₂) ∧
      (∀ᵐ x ∂volume.restrict (Ioo (Real.log r₁) (Real.log r₂)), x ∈ E) ∧
      ∀ a₁ ∈ E, ∀ b₁ ∈ E, a₁ < b₁ →
        ∫ p in Ioo a₁ b₁ ×ˢ Ioo 0 (2 * Real.pi),
            ((fderiv ℝ V (h (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) 1).re +
              (fderiv ℝ V (h (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) I).im) *
              (((weakFDerivPlanar (annulusOpens r₁ r₂) h
                  (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))).comp
                  (fderiv ℝ Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)))).det =
          (∫ τ in Ioo 0 (2 * Real.pi),
            (((weakFDerivPlanar (annulusOpens r₁ r₂) h
                (Complex.exp ((b₁ : ℂ) + (τ : ℂ) * I))).comp
                (fderiv ℝ Complex.exp ((b₁ : ℂ) + (τ : ℂ) * I))) I *
              starRingEnd ℂ (V (h (Complex.exp ((b₁ : ℂ) + (τ : ℂ) * I))))).im) -
          (∫ τ in Ioo 0 (2 * Real.pi),
            (((weakFDerivPlanar (annulusOpens r₁ r₂) h
                (Complex.exp ((a₁ : ℂ) + (τ : ℂ) * I))).comp
                (fderiv ℝ Complex.exp ((a₁ : ℂ) + (τ : ℂ) * I))) I *
              starRingEnd ℂ (V (h (Complex.exp ((a₁ : ℂ) + (τ : ℂ) * I))))).im) := by
  set a₀ := Real.log r₁
  set b₀ := Real.log r₂
  let δ : ℕ → ℝ := fun m ↦ (b₀ - a₀) / (4 * ((m : ℝ) + 2))
  have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m ↦
    div_pos (sub_pos.mpr (Real.log_lt_log hr₁ hr)) (by positivity)
  let goodPair : ℕ → ℝ → ℝ → Prop := fun m a₁ b₁ ↦
    a₁ < b₁ →
      ∫ p in Ioo a₁ b₁ ×ˢ Ioo 0 (2 * Real.pi),
          ((fderiv ℝ V (h (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) 1).re +
            (fderiv ℝ V (h (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) I).im) *
            (((weakFDerivPlanar (annulusOpens r₁ r₂) h
                (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))).comp
                (fderiv ℝ Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)))).det =
        (∫ τ in Ioo 0 (2 * Real.pi),
          (((weakFDerivPlanar (annulusOpens r₁ r₂) h
              (Complex.exp ((b₁ : ℂ) + (τ : ℂ) * I))).comp
              (fderiv ℝ Complex.exp ((b₁ : ℂ) + (τ : ℂ) * I))) I *
            starRingEnd ℂ (V (h (Complex.exp ((b₁ : ℂ) + (τ : ℂ) * I))))).im) -
        (∫ τ in Ioo 0 (2 * Real.pi),
          (((weakFDerivPlanar (annulusOpens r₁ r₂) h
              (Complex.exp ((a₁ : ℂ) + (τ : ℂ) * I))).comp
              (fderiv ℝ Complex.exp ((a₁ : ℂ) + (τ : ℂ) * I))) I *
            starRingEnd ℂ (V (h (Complex.exp ((a₁ : ℂ) + (τ : ℂ) * I))))).im)
  let E_m : ℕ → Set ℝ := fun m ↦
    {a₁ ∈ Ioo (a₀ + 2 * δ m) (b₀ - 2 * δ m) |
      ∀ᵐ b₁ ∂volume.restrict (Ioo (a₀ + 2 * δ m) (b₀ - 2 * δ m)), goodPair m a₁ b₁}
  have hE_m_ae : ∀ m : ℕ,
      ∀ᵐ x ∂volume.restrict (Ioo (a₀ + 2 * δ m) (b₀ - 2 * δ m)), x ∈ E_m m := fun m ↦ by
    filter_upwards [weak_piola_substrip hr₁ hr hW12 hV_cd hV_div_bnd hV_lip hV_zero
      (hδ_pos m), ae_restrict_mem measurableSet_Ioo] with x hx1 hx2
    exact ⟨hx2, hx1⟩
  let E : Set ℝ :=
    {x ∈ Ioo a₀ b₀ | ∀ m : ℕ, x ∈ Ioo (a₀ + 2 * δ m) (b₀ - 2 * δ m) → x ∈ E_m m}
  refine ⟨E, fun _ hx ↦ hx.1, ?_, ?_⟩
  · have hall : ∀ᵐ x ∂volume.restrict (Ioo a₀ b₀),
        ∀ m : ℕ, x ∈ Ioo (a₀ + 2 * δ m) (b₀ - 2 * δ m) → x ∈ E_m m := by
      refine ae_all_iff.mpr fun m ↦ ?_
      have h1 := (ae_restrict_iff' measurableSet_Ioo).mp (hE_m_ae m)
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [h1] with x hx _ hxm
      exact hx hxm
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hall] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  · intro a₁ ha₁ b₁ hb₁ hab
    let gap : ℝ := min (min (a₁ - a₀) (b₀ - a₁)) (min (b₁ - a₀) (b₀ - b₁))
    have hgap_pos : 0 < gap :=
      lt_min (lt_min (sub_pos.mpr ha₁.1.1) (sub_pos.mpr ha₁.1.2))
        (lt_min (sub_pos.mpr hb₁.1.1) (sub_pos.mpr hb₁.1.2))
    obtain ⟨m, hm⟩ := exists_nat_gt ((b₀ - a₀) / (2 * gap))
    have h2δ_lt : 2 * δ m < gap := by
      dsimp [δ]
      have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have h1 : 2 * ((b₀ - a₀) / (4 * ((m : ℝ) + 2))) = (b₀ - a₀) / (2 * ((m : ℝ) + 2)) := by
        field_simp [hm_pos.ne']
        ring
      rw [h1, div_lt_iff₀ (by positivity)]
      have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * gap)).mp hm
      nlinarith
    have ha₁_m : a₁ ∈ Ioo (a₀ + 2 * δ m) (b₀ - 2 * δ m) :=
      ⟨by linarith [lt_of_lt_of_le h2δ_lt ((min_le_left _ _).trans (min_le_left _ _))],
       by linarith [lt_of_lt_of_le h2δ_lt ((min_le_left _ _).trans (min_le_right _ _))]⟩
    have hb₁_m : b₁ ∈ Ioo (a₀ + 2 * δ m) (b₀ - 2 * δ m) :=
      ⟨by linarith [lt_of_lt_of_le h2δ_lt ((min_le_right _ _).trans (min_le_left _ _))],
       by linarith [lt_of_lt_of_le h2δ_lt ((min_le_right _ _).trans (min_le_right _ _))]⟩
    have ha₁_Em : a₁ ∈ E_m m := ha₁.2 m ha₁_m
    have hb₁_Em : b₁ ∈ E_m m := hb₁.2 m hb₁_m
    have hsub_right : Ioo b₁ (b₀ - 2 * δ m) ⊆ Ioo (a₀ + 2 * δ m) (b₀ - 2 * δ m) :=
      Ioo_subset_Ioo hb₁_m.1.le le_rfl
    have hae_c : ∀ᵐ c ∂volume.restrict (Ioo b₁ (b₀ - 2 * δ m)),
        goodPair m a₁ c ∧ goodPair m b₁ c := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_right ha₁_Em.2,
        ae_restrict_of_ae_restrict_of_subset hsub_right hb₁_Em.2] with c hc1 hc2
      exact ⟨hc1, hc2⟩
    have hne_c : ∃ c ∈ Ioo b₁ (b₀ - 2 * δ m), goodPair m a₁ c ∧ goodPair m b₁ c := by
      have hpos : volume.restrict (Ioo b₁ (b₀ - 2 * δ m)) ≠ 0 := by
        simp only [ne_eq, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero,
          not_le]
        linarith [hb₁_m.2]
      have : NeBot (ae (volume.restrict (Ioo b₁ (b₀ - 2 * δ m)))) := ae_neBot.mpr hpos
      obtain ⟨c, hc⟩ := (hae_c.and (ae_restrict_mem measurableSet_Ioo)).exists
      exact ⟨c, hc.2, hc.1⟩
    obtain ⟨c, hc_mem, hgp_ac, hgp_bc⟩ := hne_c
    have hgp1 := hgp_ac (lt_trans hab hc_mem.1)
    have hgp2 := hgp_bc hc_mem.1
    let G : ℝ × ℝ → ℝ := fun p ↦
      ((fderiv ℝ V (h (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) 1).re +
        (fderiv ℝ V (h (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) I).im) *
        (((weakFDerivPlanar (annulusOpens r₁ r₂) h
            (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))).comp
            (fderiv ℝ Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)))).det
    obtain ⟨M_div, _, hM_div⟩ := hV_div_bnd
    have hG_int_ac : IntegrableOn G (Ioo a₁ c ×ˢ Ioo 0 (2 * Real.pi)) volume := by
      have hsub : Ioo a₁ c ×ˢ Ioo 0 (2 * Real.pi) ⊆ Ioo a₀ b₀ ×ˢ Ioo 0 (2 * Real.pi) :=
        prod_mono (Ioo_subset_Ioo (le_trans (by linarith [hδ_pos m]) ha₁_m.1.le)
          (le_trans hc_mem.2.le (by linarith [hδ_pos m]))) Subset.rfl
      have hDu_all : MemLp (fun p : ℝ × ℝ ↦
          (weakFDerivPlanar (annulusOpens r₁ r₂) h
            (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))).comp
            (fderiv ℝ Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) 2
          (volume.restrict (Ioo a₀ b₀ ×ˢ Ioo 0 (2 * Real.pi))) := by
        have h1 := memLp_deriv_comp_exp_strip' hr₁ hr hW12
        rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h1
      have hu_all : MemLp (fun p : ℝ × ℝ ↦ h (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) 2
          (volume.restrict (Ioo a₀ b₀ ×ˢ Ioo 0 (2 * Real.pi))) := by
        have h1 := memLp_comp_exp_strip' hr₁ hr hW12.1
        rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h1
      have hDu_sub := hDu_all.mono_measure (Measure.restrict_mono hsub le_rfl)
      have hu_sub := hu_all.mono_measure (Measure.restrict_mono hsub le_rfl)
      let fDu : ℝ × ℝ → ℂ →L[ℝ] ℂ := fun p ↦
        (weakFDerivPlanar (annulusOpens r₁ r₂) h
          (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))).comp
          (fderiv ℝ Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))
      have hdet_int : IntegrableOn (fun p : ℝ × ℝ ↦ (fDu p).det)
          (Ioo a₁ c ×ˢ Ioo 0 (2 * Real.pi)) volume := by
        have h1 : MemLp (fun p ↦ fDu p (1 : ℂ)) 2
            (volume.restrict (Ioo a₁ c ×ˢ Ioo 0 (2 * Real.pi))) :=
          (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).comp_memLp' hDu_sub
        have hI : MemLp (fun p ↦ fDu p I) 2
            (volume.restrict (Ioo a₁ c ×ˢ Ioo 0 (2 * Real.pi))) :=
          (ContinuousLinearMap.apply ℝ ℂ I).comp_memLp' hDu_sub
        have hsub_int : IntegrableOn
            (fun p ↦ (fDu p (1 : ℂ)).re * (fDu p I).im - (fDu p I).re * (fDu p (1 : ℂ)).im)
            (Ioo a₁ c ×ˢ Ioo 0 (2 * Real.pi)) volume :=
          ((reCLM.comp_memLp' h1).integrable_mul (imCLM.comp_memLp' hI)).sub
            ((reCLM.comp_memLp' hI).integrable_mul (imCLM.comp_memLp' h1))
        exact hsub_int.congr_fun (fun p _ ↦ (clm_det_planar (fDu p)).symm)
          (measurableSet_Ioo.prod measurableSet_Ioo)
      have hdiv_cont : Continuous fun w : ℂ ↦ (fderiv ℝ V w 1).re + (fderiv ℝ V w I).im :=
        (continuous_re.comp ((ContinuousLinearMap.apply ℝ ℂ 1).continuous.comp
          (hV_cd.continuous_fderiv one_ne_zero))).add
        (continuous_im.comp ((ContinuousLinearMap.apply ℝ ℂ I).continuous.comp
          (hV_cd.continuous_fderiv one_ne_zero)))
      exact hdet_int.bdd_mul (hdiv_cont.aestronglyMeasurable.comp_aemeasurable hu_sub.aemeasurable)
        (Eventually.of_forall fun p ↦ hM_div _)
    have hsplit : (∫ p in Ioo a₁ c ×ˢ Ioo 0 (2 * Real.pi), G p) =
        (∫ p in Ioo a₁ b₁ ×ˢ Ioo 0 (2 * Real.pi), G p) +
          ∫ p in Ioo b₁ c ×ˢ Ioo 0 (2 * Real.pi), G p := by
      have hdisj : Disjoint (Ioo a₁ b₁ ×ˢ Ioo 0 (2 * Real.pi)) (Ioo b₁ c ×ˢ Ioo 0 (2 * Real.pi)) :=
        Set.disjoint_left.mpr fun _ hp1 hp2 ↦
          lt_irrefl _ ((mem_prod.mp hp1).1.2.trans (mem_prod.mp hp2).1.1)
      let S_ac : Set (ℝ × ℝ) := Ioo a₁ c ×ˢ Ioo 0 (2 * Real.pi)
      let L_b₁ : Set (ℝ × ℝ) := ({b₁} : Set ℝ) ×ˢ Ioo 0 (2 * Real.pi)
      have hL0 : volume L_b₁ = 0 := by
        dsimp [L_b₁]; rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
      have hL_sub : L_b₁ ⊆ S_ac :=
        prod_mono (singleton_subset_iff.mpr ⟨hab, hc_mem.1⟩) Subset.rfl
      have hdiff_eq : S_ac \ L_b₁ =
          (Ioo a₁ b₁ ×ˢ Ioo 0 (2 * Real.pi)) ∪ (Ioo b₁ c ×ˢ Ioo 0 (2 * Real.pi)) := by
        ext ⟨x, τ⟩
        simp only [S_ac, L_b₁, Set.mem_sdiff, mem_prod, mem_Ioo, mem_singleton_iff, mem_union]
        constructor
        · rintro ⟨⟨⟨hx1, hx2⟩, hτ⟩, hnot⟩
          have hne : x ≠ b₁ := fun heq ↦ hnot ⟨heq, hτ⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨⟨hx1, hlt⟩, hτ⟩
          · exact Or.inr ⟨⟨hgt, hx2⟩, hτ⟩
        · rintro (⟨⟨hx1, hx2⟩, hτ⟩ | ⟨⟨hx1, hx2⟩, hτ⟩)
          · exact ⟨⟨⟨hx1, lt_trans hx2 hc_mem.1⟩, hτ⟩, fun h ↦ hx2.ne h.1⟩
          · exact ⟨⟨⟨lt_trans hab hx1, hx2⟩, hτ⟩, fun h ↦ hx1.ne' h.1⟩
      have h1 := setIntegral_sdiff ((measurableSet_singleton b₁).prod measurableSet_Ioo)
        hG_int_ac hL_sub
      rw [Measure.restrict_eq_zero.mpr hL0, integral_zero_measure, sub_zero, hdiff_eq,
        setIntegral_union hdisj (measurableSet_Ioo.prod measurableSet_Ioo)
          (hG_int_ac.mono_set (prod_mono (Ioo_subset_Ioo le_rfl hc_mem.1.le) Subset.rfl))
          (hG_int_ac.mono_set (prod_mono (Ioo_subset_Ioo hab.le le_rfl) Subset.rfl))] at h1
      exact h1.symm
    change ∫ p in Ioo a₁ b₁ ×ˢ Ioo 0 (2 * Real.pi), G p = _
    change ∫ p in Ioo a₁ c ×ˢ Ioo 0 (2 * Real.pi), G p = _ at hgp1
    change ∫ p in Ioo b₁ c ×ˢ Ioo 0 (2 * Real.pi), G p = _ at hgp2
    linarith

end StripWeakPiola

end Papers.arxiv_2405_08902

end
