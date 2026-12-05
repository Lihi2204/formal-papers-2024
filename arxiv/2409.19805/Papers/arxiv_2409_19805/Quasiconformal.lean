module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
José Afonso Barrionuevo, Felipe Gonçalves, José Victor Medeiros, Lucas Oliveira, "On the Uniqueness
of the Norton-Sullivan Quasiconformal extension", arXiv:2409.19805v2 (2026-01-30),
https://arxiv.org/abs/2409.19805v2. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2409.19805/README.md. -/

public import Papers.arxiv_2409_19805.Defs

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Function.MetricDerivative.Reparameterization

/-!
# Quasiconformality Analysis of the Norton–Sullivan Family (`arxiv-2409.19805`)

Analytic quasiconformality, Beltrami quotient formulas, and Section 1.1–1.2 converse and
counterexample results for the Norton–Sullivan extensions `ℰ_{NS}` and `ℰ_{a, α}`
(`FinalBGOM.tex`), in `namespace Papers.«arxiv-2409.19805»`.

## Main declarations

- `isQuasiconformalUHP_refl`: `id ∈ QC(ℍ)`.
- `isQuasiconformalUHP_nortonSullivanExt`: `ℰ_{NS}(f) ∈ QC(ℍ)` for `f ∈ BLip(ℝ)`.
- `norm_beltramiCoeff_nortonSullivanMap_eq`: Beltrami quotient modulus formula
  `\label{eq:Fquasiconf-est-alt}` for `ℰ_{a, α}` (`α > 0`).
- `isQuasiconformalUHP_nortonSullivanMap`: `ℰ_{a, α}(f) ∈ QC(ℍ)` for `α > 0`.
- `nortonSullivanQCHomeo`: `BL₊(ℝ) → QC(ℍ)` realization of `ℰ_{a, α}` (`α > 0`).
- `not_isQuasiconformalUHP_nortonSullivan_zero`: `ℰ_{0, 0}(f) ∉ QC(ℍ)` for
  non-affine `C²` maps `f ∈ BL₊(ℝ)`, with concrete witness `2 * x + Real.sin x`.
- `isBiLipschitzHomeo_of_nortonSullivan_isQuasiconformal`: Section 1.1 converse
  showing `ℰ_{NS}(f) ∈ QC(ℍ) → f ∈ BLip(ℝ)`.

## Source correspondence

- `FinalBGOM.tex`: Section 1.1 (lines 408–422) and Section 1.2
  (lines 517–529, Eq. `\label{eq:Fquasiconf-est-alt}`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology UpperHalfPlane
open scoped UpperHalfPlane

namespace Papers.arxiv_2409_19805

section WirtingerHelpers

private lemma hasFDerivAt_ofReal_re_add_mul_im {f : ℝ → ℝ} {p m : ℝ} {z : ℂ}
    (hf : HasDerivAt f p (z.re + m * z.im)) :
    HasFDerivAt (fun w : ℂ ↦ (f (w.re + m * w.im) : ℂ))
      (Complex.ofRealCLM.comp
        ((ContinuousLinearMap.toSpanSingleton ℝ p).comp (Complex.reCLM + m • Complex.imCLM))) z :=
  Complex.ofRealCLM.hasFDerivAt.comp z
    (hf.hasFDerivAt.comp z (Complex.reCLM + m • Complex.imCLM).hasFDerivAt)

private lemma planarWirtinger_ofReal_re_add_mul_im {f : ℝ → ℝ} {p m : ℝ} {z : ℂ}
    (hf : HasDerivAt f p (z.re + m * z.im)) :
    Complex.planarWirtingerDeriv (fun w : ℂ ↦ (f (w.re + m * w.im) : ℂ)) z =
        (p : ℂ) * (1 - (m : ℂ) * Complex.I) / 2 ∧
      Complex.planarWirtingerDerivBar (fun w : ℂ ↦ (f (w.re + m * w.im) : ℂ)) z =
        (p : ℂ) * (1 + (m : ℂ) * Complex.I) / 2 := by
  have hfd := (hasFDerivAt_ofReal_re_add_mul_im hf).fderiv
  constructor <;>
  · first | rw [Complex.planarWirtingerDeriv_eq_fderiv, hfd]
          | rw [Complex.planarWirtingerDerivBar_eq_fderiv, hfd]
    simp only [ContinuousLinearMap.comp_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re,
      Complex.I_im, smul_eq_mul, mul_zero, add_zero, zero_add, mul_one,
      ContinuousLinearMap.toSpanSingleton_apply, Complex.ofRealCLM_apply, Complex.ofReal_mul,
      Complex.ofReal_one]
    ring

private lemma const_mul_planarWirtinger (c : ℂ) {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    Complex.planarWirtingerDeriv (fun w ↦ c * g w) z = c * Complex.planarWirtingerDeriv g z ∧
      Complex.planarWirtingerDerivBar (fun w ↦ c * g w) z =
        c * Complex.planarWirtingerDerivBar g z := by
  have hfd : fderiv ℝ (fun w ↦ c * g w) z = c • fderiv ℝ g z := by
    have hsm : (fun w ↦ c * g w) = c • g := funext fun w ↦ (smul_eq_mul c (g w)).symm
    rw [hsm]; exact fderiv_const_smul hg c
  constructor <;>
  · first | rw [Complex.planarWirtingerDeriv_eq_fderiv, Complex.planarWirtingerDeriv_eq_fderiv, hfd]
          | rw [Complex.planarWirtingerDerivBar_eq_fderiv,
              Complex.planarWirtingerDerivBar_eq_fderiv, hfd]
    simp only [smul_apply, smul_eq_mul]; ring

private lemma isQuasiconformalHomeomorphOn_congr_of_isOpen {K : ℝ} {f g : ℂ → ℂ} {Ω Ω' : Set ℂ}
    (hΩ : IsOpen Ω) (hfg : Set.EqOn f g Ω)
    (hf : Complex.IsQuasiconformalHomeomorphOn K f Ω Ω') :
    Complex.IsQuasiconformalHomeomorphOn K g Ω Ω' := by
  rw [Complex.isQuasiconformalHomeomorphOn_iff] at hf ⊢
  obtain ⟨hK, ⟨e, he⟩, hacl, hloc, hdiff, hJ, hdil⟩ := hf
  have hev : ∀ z ∈ Ω, f =ᶠ[𝓝 z] g := fun z hz ↦
    Filter.eventually_of_mem (hΩ.mem_nhds hz) fun w hw ↦ hfg hw
  have hloc_g : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ g z‖ ^ 2) Ω volume := fun z hz ↦ by
    obtain ⟨s, hs, hint⟩ := hloc z hz
    obtain ⟨u, hu_o, hu_z, hu_sub⟩ := mem_nhdsWithin.mp hs
    refine ⟨u ∩ Ω, inter_mem (nhdsWithin_le_nhds (hu_o.mem_nhds hu_z)) self_mem_nhdsWithin, ?_⟩
    exact (hint.mono_set hu_sub).congr_fun
      (fun w hw ↦ by dsimp only; rw [(hev w hw.2).fderiv_eq]) (hu_o.inter hΩ).measurableSet
  refine ⟨hK, ⟨e, fun z ↦ (he z).trans (hfg z.2)⟩, hacl.congr hfg, hloc_g, ?_, ?_, ?_⟩
  · rw [ae_restrict_iff' hΩ.measurableSet] at hdiff ⊢
    filter_upwards [hdiff] with z hz hzΩ
    exact (hz hzΩ).congr_of_eventuallyEq (hev z hzΩ).symm
  · rw [ae_restrict_iff' hΩ.measurableSet] at hJ ⊢
    filter_upwards [hJ] with z hz hzΩ
    have h1 := (hev z hzΩ).symm.planarWirtingerDeriv
    have h2 := (hev z hzΩ).symm.planarWirtingerDerivBar
    simpa [Complex.complexJacobian_apply, h1, h2] using hz hzΩ
  · rw [ae_restrict_iff' hΩ.measurableSet] at hdil ⊢
    filter_upwards [hdil] with z hz hzΩ
    have h1 := (hev z hzΩ).symm.planarWirtingerDeriv
    have h2 := (hev z hzΩ).symm.planarWirtingerDerivBar
    simpa [h1, h2] using hz hzΩ

private lemma uhp_ae_differentiableAt_linear {f : ℝ → ℝ}
    (hf : ∀ᵐ t : ℝ ∂volume, DifferentiableAt ℝ f t) (a α : ℝ) (hα : 0 < α) :
    ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ f (z.re + a * z.im) ∧
      DifferentiableAt ℝ f (z.re - (α - a) * z.im) := by
  let L : ℂ ≃L[ℝ] ℂ :=
    { toFun := fun z ↦ ((z.re + a * z.im : ℝ) : ℂ) +
        Complex.I * ((z.re - (α - a) * z.im : ℝ) : ℂ)
      invFun := fun w ↦ (((((α - a) * w.re + a * w.im) / α : ℝ) : ℂ) +
        Complex.I * (((w.re - w.im) / α : ℝ) : ℂ))
      map_add' := fun _ _ ↦ by apply Complex.ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by apply Complex.ext <;> simp <;> ring
      left_inv := fun z ↦ by apply Complex.ext <;> simp <;> field_simp [hα.ne'] <;> ring
      right_inv := fun w ↦ by apply Complex.ext <;> simp <;> field_simp [hα.ne'] <;> ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let N : Set ℝ := {t : ℝ | ¬ DifferentiableAt ℝ f t}
  have hN : volume N = 0 := ae_iff.mp hf
  have hP : (volume : Measure (ℝ × ℝ)) ((N ×ˢ Set.univ) ∪ (Set.univ ×ˢ N)) = 0 := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)) _ = 0
    exact measure_union_null (by rw [Measure.prod_prod, hN, zero_mul])
      (by rw [Measure.prod_prod, hN, mul_zero])
  have hC : volume (Complex.measurableEquivRealProd ⁻¹'
      ((N ×ˢ Set.univ) ∪ (Set.univ ×ˢ N))) = 0 :=
    Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.preimage_null hP
  have hL_null : volume (L.symm '' (Complex.measurableEquivRealProd ⁻¹'
      ((N ×ˢ Set.univ) ∪ (Set.univ ×ˢ N)))) = 0 := by
    rw [Measure.addHaar_image_continuousLinearEquiv, hC, mul_zero]
  have hsub : {z : ℂ | ¬ (DifferentiableAt ℝ f (z.re + a * z.im) ∧
      DifferentiableAt ℝ f (z.re - (α - a) * z.im))} ⊆
      L.symm '' (Complex.measurableEquivRealProd ⁻¹' ((N ×ˢ Set.univ) ∪ (Set.univ ×ˢ N))) := by
    intro z hz
    refine ⟨L z, ?_, L.symm_apply_apply z⟩
    have hLre : (L z).re = z.re + a * z.im := by simp [L]
    have hLim : (L z).im = z.re - (α - a) * z.im := by simp [L]
    simp only [Set.mem_preimage, Complex.measurableEquivRealProd_apply, Set.mem_union, Set.mem_prod,
      Set.mem_univ, and_true, true_and, N, Set.mem_ofPred_eq, hLre, hLim]
    exact not_and_or.mp hz
  rw [ae_iff]; exact measure_mono_null hsub hL_null

end WirtingerHelpers

/-- Positive witness: the identity `Homeomorph.refl ℍ` belongs to `QC(ℍ)`. -/
theorem isQuasiconformalUHP_refl : IsQuasiconformalUHP (Homeomorph.refl ℍ) := by
  refine ⟨1, isQuasiconformalHomeomorphOn_congr_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet
    (fun z hz ↦ ?_) (Complex.isQuasiconformalHomeomorphOn_id le_rfl _)⟩
  simpa using (extendUHP_apply_of_pos (Homeomorph.refl ℍ) hz).symm

private lemma nortonSullivanRaw_wirtinger {f : ℝ → ℝ} {z : ℂ}
    (h1 : DifferentiableAt ℝ f (z.re + z.im)) (h2 : DifferentiableAt ℝ f (z.re - z.im)) :
    DifferentiableAt ℝ (nortonSullivanRaw f) z ∧
      Complex.planarWirtingerDeriv (nortonSullivanRaw f) z =
        (((deriv f (z.re + z.im) + deriv f (z.re - z.im)) / 2 : ℝ) : ℂ) ∧
      Complex.planarWirtingerDerivBar (nortonSullivanRaw f) z =
        Complex.I * (((deriv f (z.re + z.im) - deriv f (z.re - z.im)) / 2 : ℝ) : ℂ) := by
  have hd1 : HasDerivAt f (deriv f (z.re + 1 * z.im)) (z.re + 1 * z.im) := by
    simpa [one_mul] using h1.hasDerivAt
  have hd2 : HasDerivAt f (deriv f (z.re + (-1) * z.im)) (z.re + (-1) * z.im) := by
    simpa [sub_eq_add_neg] using h2.hasDerivAt
  let c₁ : ℂ := (1 + Complex.I) / 2
  let c₂ : ℂ := (1 - Complex.I) / 2
  have heq : nortonSullivanRaw f = fun w ↦
      c₁ * (f (w.re + 1 * w.im) : ℂ) + c₂ * (f (w.re + (-1) * w.im) : ℂ) := by
    ext w; simp only [nortonSullivanRaw_apply, c₁, c₂, one_mul, neg_mul, ← sub_eq_add_neg]; ring
  have hf1_real : DifferentiableAt ℝ (fun w : ℂ ↦ (f (w.re + 1 * w.im) : ℂ)) z :=
    (hasFDerivAt_ofReal_re_add_mul_im hd1).differentiableAt
  have hf2_real : DifferentiableAt ℝ (fun w : ℂ ↦ (f (w.re + (-1) * w.im) : ℂ)) z :=
    (hasFDerivAt_ofReal_re_add_mul_im hd2).differentiableAt
  have hf1 : DifferentiableAt ℝ (fun w : ℂ ↦ c₁ * (f (w.re + 1 * w.im) : ℂ)) z :=
    hf1_real.const_mul c₁
  have hf2 : DifferentiableAt ℝ (fun w : ℂ ↦ c₂ * (f (w.re + (-1) * w.im) : ℂ)) z :=
    hf2_real.const_mul c₂
  have hw1 := planarWirtinger_ofReal_re_add_mul_im hd1
  have hw2 := planarWirtinger_ofReal_re_add_mul_im hd2
  refine ⟨by rw [heq]; exact hf1.add hf2, ?_, ?_⟩
  · rw [heq, Complex.planarWirtingerDeriv_add hf1 hf2,
      (const_mul_planarWirtinger c₁ hf1_real).1, (const_mul_planarWirtinger c₂ hf2_real).1,
      hw1.1, hw2.1]
    simp only [one_mul, neg_mul, ← sub_eq_add_neg, c₁, c₂]
    apply Complex.ext <;> simp <;> ring
  · rw [heq, Complex.planarWirtingerDerivBar_add hf1 hf2,
      (const_mul_planarWirtinger c₁ hf1_real).2, (const_mul_planarWirtinger c₂ hf2_real).2,
      hw1.2, hw2.2]
    simp only [one_mul, neg_mul, ← sub_eq_add_neg, c₁, c₂]
    apply Complex.ext <;> simp <;> ring

private lemma nortonSullivanRaw_jacobian_and_dilatation {f : ℝ → ℝ} {z : ℂ} {c : ℝ} (hc : 1 ≤ c)
    (h1 : DifferentiableAt ℝ f (z.re + z.im)) (h2 : DifferentiableAt ℝ f (z.re - z.im))
    (ha_pos : 0 < deriv f (z.re + z.im)) (hb_pos : 0 < deriv f (z.re - z.im))
    (hca : deriv f (z.re + z.im) ≤ c * deriv f (z.re - z.im))
    (hcb : deriv f (z.re - z.im) ≤ c * deriv f (z.re + z.im)) :
    0 < Complex.complexJacobian (nortonSullivanRaw f) z ∧
      ‖Complex.planarWirtingerDerivBar (nortonSullivanRaw f) z‖ ≤
        Complex.beltramiEccentricity c *
          ‖Complex.planarWirtingerDeriv (nortonSullivanRaw f) z‖ := by
  have hw := nortonSullivanRaw_wirtinger h1 h2
  set a := deriv f (z.re + z.im); set b := deriv f (z.re - z.im)
  constructor
  · rw [Complex.complexJacobian_apply, hw.2.1, hw.2.2, Complex.norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have hprod : 0 < a * b := mul_pos ha_pos hb_pos
    linarith [show ((a + b) / 2) ^ 2 - ((a - b) / 2) ^ 2 = a * b by ring]
  · rw [hw.2.1, hw.2.2, Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_two,
      abs_of_pos (add_pos ha_pos hb_pos), Complex.beltramiEccentricity_def, div_mul_div_comm,
      div_le_iff₀ two_pos]
    have hc1 : 0 < c + 1 := by linarith
    rw [show (c - 1) * (a + b) / ((c + 1) * 2) * 2 = (c - 1) * (a + b) / (c + 1) by
        field_simp [hc1.ne'], le_div_iff₀ hc1]
    rcases abs_cases (a - b) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> rw [habs] <;> nlinarith

/-- Every bi-Lipschitz homeomorphism `f ∈ BLip(ℝ)` extends via `ℰ_{NS}` to a quasiconformal
automorphism of `ℍ` (`ℰ_{NS} : BLip(ℝ) → QC(ℍ)`). -/
theorem isQuasiconformalUHP_nortonSullivanExt (f : BiLipschitzHomeo) :
    IsQuasiconformalUHP (nortonSullivanExt f) := by
  obtain ⟨_, c, hc, hbd⟩ := isBiLipschitzHomeo_iff.mp f.isBiLipschitzHomeo
  have hc_pos : 0 < c := by linarith
  have hlip_f : LipschitzWith ⟨c, hc_pos.le⟩ f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq]; exact (hbd x y).2
  have hlip_raw : LipschitzWith ⟨4 * c, by positivity⟩ (nortonSullivanRaw f) := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [dist_eq_norm]
    have hbd_re_im : ∀ (s : ℝ), s = 1 ∨ s = -1 →
        |f (z₁.re + s * z₁.im) - f (z₂.re + s * z₂.im)| ≤ 2 * c * ‖z₁ - z₂‖ := fun s hs ↦ by
      have hdiff : |(z₁.re + s * z₁.im) - (z₂.re + s * z₂.im)| ≤ 2 * ‖z₁ - z₂‖ := by
        rw [show (z₁.re + s * z₁.im) - (z₂.re + s * z₂.im) =
            (z₁ - z₂).re + s * (z₁ - z₂).im by simp; ring]
        have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
        calc |(z₁ - z₂).re + s * (z₁ - z₂).im|
            ≤ |(z₁ - z₂).re| + |s * (z₁ - z₂).im| := abs_add_le _ _
          _ = |(z₁ - z₂).re| + |(z₁ - z₂).im| := by rw [abs_mul, hs1, one_mul]
          _ ≤ ‖z₁ - z₂‖ + ‖z₁ - z₂‖ :=
              add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
          _ = 2 * ‖z₁ - z₂‖ := by ring
      exact (hbd _ _).2.trans ((mul_le_mul_of_nonneg_left hdiff hc_pos.le).trans_eq (by ring))
    have hd1 : |f (z₁.re + z₁.im) - f (z₂.re + z₂.im)| ≤ 2 * c * ‖z₁ - z₂‖ := by
      simpa only [one_mul] using hbd_re_im 1 (Or.inl rfl)
    have hd2 : |f (z₁.re - z₁.im) - f (z₂.re - z₂.im)| ≤ 2 * c * ‖z₁ - z₂‖ := by
      simpa only [neg_one_mul, ← sub_eq_add_neg] using hbd_re_im (-1) (Or.inr rfl)
    have hre : |(nortonSullivanRaw f z₁ - nortonSullivanRaw f z₂).re| ≤ 2 * c * ‖z₁ - z₂‖ := by
      rw [Complex.sub_re, nortonSullivanRaw_re, nortonSullivanRaw_re,
        show (f (z₁.re + z₁.im) + f (z₁.re - z₁.im)) / 2 -
            (f (z₂.re + z₂.im) + f (z₂.re - z₂.im)) / 2 =
          ((f (z₁.re + z₁.im) - f (z₂.re + z₂.im)) +
            (f (z₁.re - z₁.im) - f (z₂.re - z₂.im))) / 2 by ring, abs_div, abs_two]
      linarith [(abs_add_le _ _).trans (add_le_add hd1 hd2)]
    have him : |(nortonSullivanRaw f z₁ - nortonSullivanRaw f z₂).im| ≤ 2 * c * ‖z₁ - z₂‖ := by
      rw [Complex.sub_im, nortonSullivanRaw_im, nortonSullivanRaw_im,
        show (f (z₁.re + z₁.im) - f (z₁.re - z₁.im)) / 2 -
            (f (z₂.re + z₂.im) - f (z₂.re - z₂.im)) / 2 =
          ((f (z₁.re + z₁.im) - f (z₂.re + z₂.im)) -
            (f (z₁.re - z₁.im) - f (z₂.re - z₂.im))) / 2 by ring, abs_div, abs_two]
      linarith [(abs_sub _ _).trans (add_le_add hd1 hd2)]
    calc ‖nortonSullivanRaw f z₁ - nortonSullivanRaw f z₂‖
        ≤ |(nortonSullivanRaw f z₁ - nortonSullivanRaw f z₂).re| +
            |(nortonSullivanRaw f z₁ - nortonSullivanRaw f z₂).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 4 * c * dist z₁ z₂ := by rw [dist_eq_norm]; linarith
  have he : ∃ e : UpperHalfPlane.upperHalfPlaneSet ≃ₜ UpperHalfPlane.upperHalfPlaneSet,
      ∀ z : UpperHalfPlane.upperHalfPlaneSet, (e z : ℂ) = nortonSullivanRaw f z.1 :=
    ⟨uhpSetEquiv.symm.trans ((nortonSullivanExt f).trans uhpSetEquiv), fun z ↦ by
      simp [coe_nortonSullivanExt]⟩
  have hacl : Complex.IsACLOn UpperHalfPlane.upperHalfPlaneSet (nortonSullivanRaw f) := by
    intro _ _ _ _ _ _ _
    refine ⟨Eventually.of_forall fun y ↦ ?_, Eventually.of_forall fun x ↦ ?_⟩
    · refine (LipschitzWith.of_dist_le_mul (K := (⟨4 * c, by positivity⟩ : NNReal))
          fun x₁ x₂ ↦ ?_).lipschitzOnWith.absolutelyContinuousOnInterval
      have h1 := hlip_raw.dist_le_mul ((x₁ : ℂ) + (y : ℂ) * Complex.I)
        ((x₂ : ℂ) + (y : ℂ) * Complex.I)
      simpa [Complex.dist_eq, Real.dist_eq, ← Complex.ofReal_sub, Complex.norm_real] using h1
    · refine (LipschitzWith.of_dist_le_mul (K := (⟨4 * c, by positivity⟩ : NNReal))
          fun y₁ y₂ ↦ ?_).lipschitzOnWith.absolutelyContinuousOnInterval
      have h1 := hlip_raw.dist_le_mul ((x : ℂ) + (y₁ : ℂ) * Complex.I)
        ((x : ℂ) + (y₂ : ℂ) * Complex.I)
      simpa [Complex.dist_eq, Real.dist_eq, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
        Complex.norm_real, Complex.norm_I] using h1
  have hloc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ (nortonSullivanRaw f) z‖ ^ 2)
      UpperHalfPlane.upperHalfPlaneSet volume := by
    have hm : Measurable (fun z : ℂ ↦ ‖fderiv ℝ (nortonSullivanRaw f) z‖ ^ 2) :=
      ((measurable_fderiv ℝ (nortonSullivanRaw f)).norm.pow_const 2)
    refine (LocallyIntegrable.mono
      (locallyIntegrable_const (μ := (volume : Measure ℂ)) ((4 * c) ^ 2))
      hm.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)).locallyIntegrableOn
      UpperHalfPlane.upperHalfPlaneSet
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hlip_raw) 2
  have hae_f : ∀ᵐ t : ℝ ∂volume, DifferentiableAt ℝ f t := by
    have hall := ae_all_iff.mpr fun n : ℕ ↦ (hlip_f.lipschitzOnWith.absolutelyContinuousOnInterval
      (a := -(n : ℝ)) (b := n)).ae_differentiableAt
    filter_upwards [hall] with t ht
    obtain ⟨n, hn⟩ := exists_nat_gt |t|
    exact ht n (by rw [uIcc_of_le (by linarith : -(n : ℝ) ≤ n)]; exact abs_le.mp hn.le)
  have hae_z := uhp_ae_differentiableAt_linear hae_f 1 2 zero_lt_two
  have hd_bounds : ∀ t : ℝ, DifferentiableAt ℝ f t → c⁻¹ ≤ deriv f t ∧ deriv f t ≤ c := by
    intro t ht
    have hlim : Tendsto (fun h : ℝ ↦ (f (t + h) - f t) / h) (𝓝[>] 0) (𝓝 (deriv f t)) := by
      simpa [div_eq_inv_mul, smul_eq_mul] using ht.hasDerivAt.tendsto_slope_zero.mono_left
        (nhdsWithin_mono 0 fun x (hx : x ∈ Set.Ioi 0) ↦ ne_of_gt (Set.mem_Ioi.mp hx))
    refine ⟨ge_of_tendsto hlim ?_, le_of_tendsto hlim ?_⟩ <;>
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have hbd_h := hbd (t + h) t
      rw [show (t + h) - t = h by ring, abs_of_pos hh,
        abs_of_nonneg (sub_nonneg.mpr (f.strictMono.monotone (by linarith : t ≤ t + h)))] at hbd_h
      first | exact (le_div_iff₀ hh).mpr hbd_h.1 | exact (div_le_iff₀ hh).mpr hbd_h.2
  have hqc_raw : Complex.IsQuasiconformalHomeomorphOn (c ^ 2) (nortonSullivanRaw f)
      UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet := by
    have hjd : ∀ᵐ z : ℂ, z ∈ UpperHalfPlane.upperHalfPlaneSet →
        0 < Complex.complexJacobian (nortonSullivanRaw f) z ∧
        ‖Complex.planarWirtingerDerivBar (nortonSullivanRaw f) z‖ ≤
          Complex.beltramiEccentricity (c ^ 2) *
            ‖Complex.planarWirtingerDeriv (nortonSullivanRaw f) z‖ := by
      filter_upwards [hae_z] with z hz _
      simp only [one_mul, show (2 : ℝ) - 1 = 1 by norm_num] at hz
      have ha := hd_bounds _ hz.1; have hb := hd_bounds _ hz.2
      exact nortonSullivanRaw_jacobian_and_dilatation (one_le_pow₀ hc) hz.1 hz.2
        (lt_of_lt_of_le (inv_pos.mpr hc_pos) ha.1) (lt_of_lt_of_le (inv_pos.mpr hc_pos) hb.1)
        (ha.2.trans (by calc c = c ^ 2 * c⁻¹ := by field_simp [hc_pos.ne']
          _ ≤ c ^ 2 * _ := mul_le_mul_of_nonneg_left hb.1 (sq_nonneg c)))
        (hb.2.trans (by calc c = c ^ 2 * c⁻¹ := by field_simp [hc_pos.ne']
          _ ≤ c ^ 2 * _ := mul_le_mul_of_nonneg_left ha.1 (sq_nonneg c)))
    refine ⟨one_le_pow₀ hc, he, hacl, hloc, ae_restrict_of_ae (by
        filter_upwards [hae_z] with z hz
        simp only [one_mul, show (2 : ℝ) - 1 = 1 by norm_num] at hz
        exact (nortonSullivanRaw_wirtinger hz.1 hz.2).1),
      (ae_restrict_iff' UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet).mpr
        (hjd.mono fun _ h hz ↦ (h hz).1),
      (ae_restrict_iff' UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet).mpr
        (hjd.mono fun _ h hz ↦ (h hz).2)⟩
  refine ⟨c ^ 2, isQuasiconformalHomeomorphOn_congr_of_isOpen
    UpperHalfPlane.isOpen_upperHalfPlaneSet (fun z hz ↦ ?_) hqc_raw⟩
  rw [extendUHP_apply_of_pos _ hz, coe_nortonSullivanExt]

/-! ### Beltrami Quotient and Quasiconformality for `ℰ_{a, α}` (`α > 0`) and `α = 0` Failure -/

private noncomputable def nsMapSmooth (a α : ℝ) (f : BiLipschitzC1) (w : ℂ) : ℂ :=
  (((1 - a / α : ℝ) : ℂ) + Complex.I * (α⁻¹ : ℂ)) * (f (w.re + a * w.im) : ℂ) +
    (((a / α : ℝ) : ℂ) - Complex.I * (α⁻¹ : ℂ)) * (f (w.re + (a - α) * w.im) : ℂ)

private lemma extendUHP_nortonSullivanMap_eqOn (a : ℝ) {α : ℝ} (hα : 0 < α) (f : BiLipschitzC1) :
    Set.EqOn (extendUHP (nortonSullivanMap a α hα.le f)) (nsMapSmooth a α f)
      UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz
  rw [extendUHP_apply_of_pos _ hz, nortonSullivanMap_apply_of_pos a hα f ⟨z, hz⟩]
  simp only [nsMapSmooth, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im,
    show z.re - (α - a) * z.im = z.re + (a - α) * z.im by ring]
  push_cast; ring

private lemma nsMapSmooth_contDiff (a α : ℝ) (f : BiLipschitzC1) :
    ContDiff ℝ 1 (nsMapSmooth a α f) := by
  have h1 : ContDiff ℝ 1 (fun w : ℂ ↦ (f (w.re + a * w.im) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (f.contDiff.comp
      ((Complex.reCLM.contDiff).add (contDiff_const.mul Complex.imCLM.contDiff)))
  have h2 : ContDiff ℝ 1 (fun w : ℂ ↦ (f (w.re + (a - α) * w.im) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (f.contDiff.comp
      ((Complex.reCLM.contDiff).add (contDiff_const.mul Complex.imCLM.contDiff)))
  exact (contDiff_const.mul h1).add (contDiff_const.mul h2)

private lemma nsMapSmooth_wirtinger (a : ℝ) {α : ℝ} (hα : 0 < α) (f : BiLipschitzC1) (z : ℂ) :
    let p₁ : ℝ := deriv f (z.re + a * z.im)
    let p₂ : ℝ := deriv f (z.re - (α - a) * z.im)
    let θ : ℝ := p₂ / p₁
    let eiσ : ℂ := ((-Complex.I + (a : ℂ)) * (Complex.I + (a : ℂ) - (α : ℂ))) /
      ((Complex.I + (a : ℂ)) * (-Complex.I + (a : ℂ) - (α : ℂ)))
    Complex.planarWirtingerDerivBar (nsMapSmooth a α f) z =
        (-Complex.I / (2 * (α : ℂ))) * (-Complex.I + (a : ℂ)) *
          (-Complex.I + (a : ℂ) - (α : ℂ)) * (p₁ : ℂ) * (1 - (θ : ℂ)) ∧
      Complex.planarWirtingerDeriv (nsMapSmooth a α f) z =
        (Complex.I / (2 * (α : ℂ))) * (Complex.I + (a : ℂ)) *
          (-Complex.I + (a : ℂ) - (α : ℂ)) * (p₁ : ℂ) * (1 - eiσ * (θ : ℂ)) := by
  intro p₁ p₂ θ eiσ
  have hd1 : HasDerivAt f p₁ (z.re + a * z.im) := (f.differentiable _).hasDerivAt
  have hd2 : HasDerivAt f p₂ (z.re + (a - α) * z.im) :=
    (show z.re - (α - a) * z.im = z.re + (a - α) * z.im by ring) ▸
      (f.differentiable (z.re - (α - a) * z.im)).hasDerivAt
  let c₁ : ℂ := ((1 - a / α : ℝ) : ℂ) + Complex.I * (α⁻¹ : ℂ)
  let c₂ : ℂ := ((a / α : ℝ) : ℂ) - Complex.I * (α⁻¹ : ℂ)
  have hf1_real : DifferentiableAt ℝ (fun w : ℂ ↦ (f (w.re + a * w.im) : ℂ)) z :=
    (hasFDerivAt_ofReal_re_add_mul_im hd1).differentiableAt
  have hf2_real : DifferentiableAt ℝ (fun w : ℂ ↦ (f (w.re + (a - α) * w.im) : ℂ)) z :=
    (hasFDerivAt_ofReal_re_add_mul_im hd2).differentiableAt
  have hf1 : DifferentiableAt ℝ (fun w : ℂ ↦ c₁ * (f (w.re + a * w.im) : ℂ)) z :=
    hf1_real.const_mul c₁
  have hf2 : DifferentiableAt ℝ (fun w : ℂ ↦ c₂ * (f (w.re + (a - α) * w.im) : ℂ)) z :=
    hf2_real.const_mul c₂
  have hw1 := planarWirtinger_ofReal_re_add_mul_im hd1
  have hw2 := planarWirtinger_ofReal_re_add_mul_im hd2
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hp1c : (p₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (f.deriv_pos _).ne'
  have hia : Complex.I + (a : ℂ) ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this
  have hiam : -Complex.I + (a : ℂ) - (α : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this
  have hns_eq : nsMapSmooth a α f = fun w ↦
      c₁ * (f (w.re + a * w.im) : ℂ) + c₂ * (f (w.re + (a - α) * w.im) : ℂ) := rfl
  rw [hns_eq, Complex.planarWirtingerDerivBar_add hf1 hf2, Complex.planarWirtingerDeriv_add hf1 hf2,
    (const_mul_planarWirtinger c₁ hf1_real).2, (const_mul_planarWirtinger c₂ hf2_real).2,
    (const_mul_planarWirtinger c₁ hf1_real).1, (const_mul_planarWirtinger c₂ hf2_real).1,
    hw1.2, hw2.2, hw1.1, hw2.1]
  constructor
  · simp only [c₁, c₂, θ, ← one_div]; push_cast
    field_simp [hαc, hp1c]
    apply Complex.ext <;> simp <;> ring
  · simp only [c₁, c₂, θ, eiσ, ← one_div]; push_cast
    field_simp [hαc, hp1c, hia, hiam]
    apply Complex.ext <;> simp <;> ring

private lemma beltramiPhase_prop (a : ℝ) {α : ℝ} (hα : 0 < α) :
    let Z : ℂ := (Complex.I + (a : ℂ)) * (-Complex.I + (a : ℂ) - (α : ℂ))
    let eiσ : ℂ := ((-Complex.I + (a : ℂ)) * (Complex.I + (a : ℂ) - (α : ℂ))) / Z
    Z ≠ 0 ∧ ‖eiσ‖ = 1 ∧ 0 < 1 - eiσ.re ∧
      ∀ θ : ℝ, ‖(1 : ℂ) - eiσ * (θ : ℂ)‖ ^ 2 = (1 - θ) ^ 2 + 2 * (1 - eiσ.re) * θ := by
  intro Z eiσ
  have hia : Complex.I + (a : ℂ) ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this
  have hiam : -Complex.I + (a : ℂ) - (α : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this
  have hZ : Z ≠ 0 := mul_ne_zero hia hiam
  have hconj : starRingEnd ℂ Z = (-Complex.I + (a : ℂ)) * (Complex.I + (a : ℂ) - (α : ℂ)) := by
    simp only [Z, map_mul, map_add, map_sub, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
  have heiσ_eq : eiσ = starRingEnd ℂ Z / Z := by simp [eiσ, hconj]
  have hnorm : ‖eiσ‖ = 1 := by
    rw [heiσ_eq, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hZ)]
  have hZ_re : Z.re = 1 + a * (a - α) := by
    simp [Z, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]; ring
  have hZ_im : Z.im = -α := by
    simp [Z, Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]; ring
  have hns : Complex.normSq Z = (1 + a * (a - α)) ^ 2 + α ^ 2 := by
    rw [Complex.normSq_apply, hZ_re, hZ_im]; ring
  have hns_pos : 0 < Complex.normSq Z := Complex.normSq_pos.mpr hZ
  have hre : 1 - eiσ.re = 2 * α ^ 2 / ((1 + a * (a - α)) ^ 2 + α ^ 2) := by
    rw [heiσ_eq, Complex.div_re, Complex.conj_re, Complex.conj_im, ← hns, hZ_re, hZ_im, hns]
    field_simp [hns_pos.ne']; ring
  have hre_pos : 0 < 1 - eiσ.re := by rw [hre]; exact div_pos (by positivity) (by positivity)
  refine ⟨hZ, hnorm, hre_pos, fun θ ↦ ?_⟩
  have hunit : eiσ.re ^ 2 + eiσ.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq eiσ
    rw [Complex.normSq_apply, hnorm, one_pow, ← sq, ← sq] at h
    exact h
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im, zero_sub]
  linear_combination θ ^ 2 * hunit

/-- Equation `\label{eq:Fquasiconf-est-alt}`: exact Beltrami quotient modulus formula for
`ℰ_{a, α}(f)` (`α > 0`) at every point `z ∈ ℍ`. -/
theorem norm_beltramiCoeff_nortonSullivanMap_eq (a : ℝ) {α : ℝ} (hα : 0 < α)
    (f : BiLipschitzC1) (z : ℍ) :
    let θ : ℝ := deriv (⇑f) (z.re - (α - a) * z.im) / deriv (⇑f) (z.re + a * z.im)
    let eiσ : ℂ := ((-Complex.I + (a : ℂ)) * (Complex.I + (a : ℂ) - (α : ℂ))) /
      ((Complex.I + (a : ℂ)) * (-Complex.I + (a : ℂ) - (α : ℂ)))
    ‖Complex.beltramiCoeff (extendUHP (nortonSullivanMap a α hα.le f)) (z : ℂ)‖ =
      ‖(1 - (θ : ℂ)) / (1 - eiσ * (θ : ℂ))‖ := by
  intro θ eiσ
  have hev : extendUHP (nortonSullivanMap a α hα.le f) =ᶠ[𝓝 (z : ℂ)] nsMapSmooth a α f :=
    Filter.eventually_of_mem (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
      (extendUHP_nortonSullivanMap_eqOn a hα f)
  rw [Complex.beltramiCoeff_apply, hev.planarWirtingerDerivBar, hev.planarWirtingerDeriv]
  obtain ⟨hw_bar, hw_dz⟩ := nsMapSmooth_wirtinger a hα f (z : ℂ)
  rw [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hw_bar hw_dz
  rw [hw_bar, hw_dz]
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hp1c : ((deriv (⇑f) (z.re + a * z.im) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (f.deriv_pos (z.re + a * z.im)).ne'
  have hia : Complex.I + (a : ℂ) ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this
  have hiam : -Complex.I + (a : ℂ) - (α : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this
  have hconj : ‖-Complex.I + (a : ℂ)‖ = ‖Complex.I + (a : ℂ)‖ := by
    have h1 : -Complex.I + (a : ℂ) = starRingEnd ℂ (Complex.I + (a : ℂ)) := by simp
    rw [h1, Complex.norm_conj]
  simp only [norm_div, norm_mul, norm_neg, Complex.norm_I]
  rw [hconj]
  have h2c : (2 : ℂ) ≠ 0 := two_ne_zero
  have hpos_fac : 0 < 1 / (‖(2 : ℂ)‖ * ‖(α : ℂ)‖) * ‖Complex.I + (a : ℂ)‖ *
      ‖-Complex.I + (a : ℂ) - (α : ℂ)‖ * ‖((deriv (⇑f) (z.re + a * z.im) : ℝ) : ℂ)‖ := by
    positivity
  rw [mul_div_mul_left _ _ hpos_fac.ne']

/-- Every extension `ℰ_{a, α}(f)` (`a ∈ ℝ`, `α > 0`, `f ∈ BL₊(ℝ)`) is quasiconformal on `ℍ`. -/
theorem isQuasiconformalUHP_nortonSullivanMap (a : ℝ) {α : ℝ} (hα : 0 < α) (f : BiLipschitzC1) :
    IsQuasiconformalUHP (nortonSullivanMap a α hα.le f) := by
  obtain ⟨b, B, hb, hbd⟩ := f.exists_deriv_bounds
  have hbB : b ≤ B := (hbd 0).1.trans (hbd 0).2
  have hB_pos : 0 < B := lt_of_lt_of_le hb hbB
  set c : ℝ := B / b
  have hc_ge : 1 ≤ c := (one_le_div hb).mpr hbB
  obtain ⟨hZ, heiσ_norm, h1r_pos, hnorm_sq⟩ := beltramiPhase_prop a hα
  set m : ℝ := 1 - ((-Complex.I + (a : ℂ)) * (Complex.I + (a : ℂ) - (α : ℂ)) /
    ((Complex.I + (a : ℂ)) * (-Complex.I + (a : ℂ) - (α : ℂ)))).re
  have hm_pos : 0 < m := h1r_pos
  set M : ℝ := (c - 1) ^ 2 / c
  have hM_nn : 0 ≤ M := div_nonneg (sq_nonneg _) (by linarith)
  set k : ℝ := Real.sqrt (M / (M + 2 * m))
  have hk_nn : 0 ≤ k := Real.sqrt_nonneg _
  have hk_lt : k < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by positivity)]; linarith
  have hk_isBel : Complex.IsBeltramiCoeff k := ⟨hk_nn, hk_lt⟩
  set K : ℝ := Complex.maximalDilatation k
  have hK_ge : 1 ≤ K := Complex.one_le_maximalDilatation hk_isBel
  have hk_eq : Complex.beltramiEccentricity K = k :=
    Complex.beltramiEccentricity_maximalDilatation hk_lt
  have he : ∃ e : UpperHalfPlane.upperHalfPlaneSet ≃ₜ UpperHalfPlane.upperHalfPlaneSet,
      ∀ z : UpperHalfPlane.upperHalfPlaneSet, (e z : ℂ) = nsMapSmooth a α f z.1 := by
    refine ⟨uhpSetEquiv.symm.trans ((nortonSullivanMap a α hα.le f).trans uhpSetEquiv), fun z ↦ ?_⟩
    simp only [Homeomorph.trans_apply, uhpSetEquiv_apply_coe, uhpSetEquiv_symm_apply]
    rw [← extendUHP_apply_of_pos _ z.2]
    exact extendUHP_nortonSullivanMap_eqOn a hα f z.2
  have hcd := nsMapSmooth_contDiff a α f
  have hacl : Complex.IsACLOn UpperHalfPlane.upperHalfPlaneSet (nsMapSmooth a α f) :=
    Complex.isACLOn_of_contDiffOn hcd.contDiffOn
  have hloc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ (nsMapSmooth a α f) z‖ ^ 2)
      UpperHalfPlane.upperHalfPlaneSet volume :=
    ((hcd.continuous_fderiv one_ne_zero).norm.pow 2).continuousOn.locallyIntegrableOn
      UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet
  have hpt : ∀ z : ℂ, 0 < Complex.complexJacobian (nsMapSmooth a α f) z ∧
      ‖Complex.planarWirtingerDerivBar (nsMapSmooth a α f) z‖ ≤
        k * ‖Complex.planarWirtingerDeriv (nsMapSmooth a α f) z‖ := by
    intro z
    obtain ⟨hw_bar, hw_dz⟩ := nsMapSmooth_wirtinger a hα f z
    set p₁ := deriv f (z.re + a * z.im)
    set p₂ := deriv f (z.re - (α - a) * z.im)
    set θ := p₂ / p₁
    have hp1_bd := hbd (z.re + a * z.im)
    have hp2_bd := hbd (z.re - (α - a) * z.im)
    have hp1_pos : 0 < p₁ := lt_of_lt_of_le hb hp1_bd.1
    have hp2_pos : 0 < p₂ := lt_of_lt_of_le hb hp2_bd.1
    have hθ_pos : 0 < θ := div_pos hp2_pos hp1_pos
    have hθ_lo : c⁻¹ ≤ θ := by
      rw [show c⁻¹ = b / B by simp [c, inv_div]]
      exact div_le_div₀ hp2_pos.le hp2_bd.1 hp1_pos hp1_bd.2
    have hθ_hi : θ ≤ c := div_le_div₀ hB_pos.le hp2_bd.2 hb hp1_bd.1
    have hθ_quad : (1 - θ) ^ 2 ≤ M * θ := by
      have hc_pos : 0 < c := by linarith
      have hfac : 0 ≤ (c * θ - 1) * (c - θ) :=
        mul_nonneg (by have := (inv_le_iff_one_le_mul₀ hc_pos).mp hθ_lo; linarith) (by linarith)
      have hid : c * (M * θ - (1 - θ) ^ 2) = (c * θ - 1) * (c - θ) := by
        dsimp [M]; field_simp [hc_pos.ne']; ring
      nlinarith
    have hk_sq : k ^ 2 = M / (M + 2 * m) := Real.sq_sqrt (by positivity)
    have hratio_sq : (1 - θ) ^ 2 ≤ k ^ 2 * ((1 - θ) ^ 2 + 2 * m * θ) := by
      rw [hk_sq, mul_comm, mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith
    set eiσ : ℂ := ((-Complex.I + (a : ℂ)) * (Complex.I + (a : ℂ) - (α : ℂ))) /
      ((Complex.I + (a : ℂ)) * (-Complex.I + (a : ℂ) - (α : ℂ)))
    have hsq_eiσ : ‖(1 : ℂ) - eiσ * (θ : ℂ)‖ ^ 2 = (1 - θ) ^ 2 + 2 * m * θ := hnorm_sq θ
    have hbar_le : ‖1 - (θ : ℂ)‖ ≤ k * ‖(1 : ℂ) - eiσ * (θ : ℂ)‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk_nn (norm_nonneg _)), mul_pow, hsq_eiσ,
        show (1 : ℂ) - (θ : ℂ) = ((1 - θ : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact hratio_sq
    have hconj : ‖-Complex.I + (a : ℂ)‖ = ‖Complex.I + (a : ℂ)‖ := by
      have h1 : -Complex.I + (a : ℂ) = starRingEnd ℂ (Complex.I + (a : ℂ)) := by simp
      rw [h1, Complex.norm_conj]
    have hfac_neg : ‖-Complex.I / (2 * (α : ℂ))‖ = ‖Complex.I / (2 * (α : ℂ))‖ := by
      rw [neg_div, norm_neg]
    have hfac_pos : 0 < ‖Complex.I / (2 * (α : ℂ)) * (Complex.I + (a : ℂ)) *
        (-Complex.I + (a : ℂ) - (α : ℂ)) * (p₁ : ℂ)‖ := by
      have hia : Complex.I + (a : ℂ) ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this
      have hiam : -Complex.I + (a : ℂ) - (α : ℂ) ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h; simp at this
      have h1 : Complex.I / (2 * (α : ℂ)) ≠ 0 :=
        div_ne_zero Complex.I_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne'))
      have hp1c : (p₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp1_pos.ne'
      exact norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 hia) hiam) hp1c)
    have hdz_pos : 0 < ‖Complex.planarWirtingerDeriv (nsMapSmooth a α f) z‖ := by
      rw [hw_dz, norm_mul]
      have h1_sq : 0 < ‖(1 : ℂ) - eiσ * (θ : ℂ)‖ ^ 2 := by rw [hsq_eiσ]; positivity
      have h1_pos : 0 < ‖(1 : ℂ) - eiσ * (θ : ℂ)‖ := by
        by_contra hle; push Not at hle
        have h0 : ‖(1 : ℂ) - eiσ * (θ : ℂ)‖ = 0 := le_antisymm hle (norm_nonneg _)
        rw [h0] at h1_sq; norm_num at h1_sq
      exact mul_pos hfac_pos h1_pos
    have hdil : ‖Complex.planarWirtingerDerivBar (nsMapSmooth a α f) z‖ ≤
        k * ‖Complex.planarWirtingerDeriv (nsMapSmooth a α f) z‖ := by
      rw [hw_bar, hw_dz]
      simp only [norm_mul, hfac_neg, hconj]
      rw [← norm_mul, ← norm_mul, ← norm_mul]
      calc _ * ‖1 - (θ : ℂ)‖ ≤ _ * (k * ‖(1 : ℂ) - eiσ * (θ : ℂ)‖) :=
            mul_le_mul_of_nonneg_left hbar_le hfac_pos.le
        _ = k * (_ * ‖(1 : ℂ) - eiσ * (θ : ℂ)‖) := by ring
    refine ⟨?_, hdil⟩
    rw [Complex.complexJacobian_apply]
    have hbar2 : ‖Complex.planarWirtingerDerivBar (nsMapSmooth a α f) z‖ ^ 2 ≤
        k ^ 2 * ‖Complex.planarWirtingerDeriv (nsMapSmooth a α f) z‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hdil 2).trans_eq (mul_pow _ _ _)
    have hk2_lt : k ^ 2 < 1 := by nlinarith
    nlinarith [sq_pos_of_pos hdz_pos]
  have hqc_smooth : Complex.IsQuasiconformalHomeomorphOn K (nsMapSmooth a α f)
      UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet :=
    ⟨hK_ge, he, hacl, hloc, Eventually.of_forall fun z ↦ hcd.differentiable one_ne_zero z,
      Eventually.of_forall fun z ↦ (hpt z).1,
      Eventually.of_forall fun z ↦ hk_eq ▸ (hpt z).2⟩
  exact ⟨K, isQuasiconformalHomeomorphOn_congr_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet
    (extendUHP_nortonSullivanMap_eqOn a hα f).symm hqc_smooth⟩

/-- Bundle `ℰ_{a, α}` (`α > 0`) into `BL₊(ℝ) → QC(ℍ)`. -/
noncomputable def nortonSullivanQCHomeo (a : ℝ) {α : ℝ} (hα : 0 < α) (f : BiLipschitzC1) :
    QCHomeoUHP :=
  ⟨nortonSullivanMap a α hα.le f, isQuasiconformalUHP_nortonSullivanMap a hα f⟩

/-- For every non-affine `C²` map `f ∈ BL₊(ℝ)`, `ℰ_{0, 0}(f)` is not quasiconformal on `ℍ`. -/
theorem not_isQuasiconformalUHP_nortonSullivan_zero {f : BiLipschitzC1}
    (hf2 : ContDiff ℝ 2 f) (hnon : ∃ x₀ : ℝ, deriv (deriv f) x₀ ≠ 0) :
    ¬ IsQuasiconformalUHP (nortonSullivanMap 0 0 le_rfl f) := by
  rintro ⟨K, hqc⟩
  rw [Complex.isQuasiconformalHomeomorphOn_iff] at hqc
  obtain ⟨hK, _, _, _, _, _, hdil⟩ := hqc
  set k : ℝ := Complex.beltramiEccentricity K
  have hk : Complex.IsBeltramiCoeff k := Complex.isBeltramiCoeff_beltramiEccentricity hK
  let G : ℂ → ℂ := fun w ↦ (f w.re : ℂ) + Complex.I * ((w.im * deriv f w.re : ℝ) : ℂ)
  have hG_eq : Set.EqOn (extendUHP (nortonSullivanMap 0 0 le_rfl f)) G
      UpperHalfPlane.upperHalfPlaneSet := fun w hw ↦ by
    rw [extendUHP_apply_of_pos _ hw, nortonSullivanMap_apply_zero]
    simp [G]
  have hcd_df : ContDiff ℝ 1 (deriv f) := (hf2 : ContDiff ℝ (1 + 1 : ℕ) f).deriv'
  have hG_cd : ContDiff ℝ 1 G :=
    (Complex.ofRealCLM.contDiff.comp (f.contDiff.comp Complex.reCLM.contDiff)).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (Complex.imCLM.contDiff.mul (hcd_df.comp Complex.reCLM.contDiff))))
  have hcont_w : Continuous (fun w : ℂ ↦ ‖Complex.planarWirtingerDerivBar G w‖ -
      k * ‖Complex.planarWirtingerDeriv G w‖) := by
    have hfd : Continuous (fderiv ℝ G) := hG_cd.continuous_fderiv one_ne_zero
    have hc1 : Continuous (Complex.planarWirtingerDeriv G) := by
      rw [show Complex.planarWirtingerDeriv G =
          fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ G w 1 - Complex.I * fderiv ℝ G w Complex.I) from
        funext (Complex.planarWirtingerDeriv_eq_fderiv G)]
      exact continuous_const.mul ((hfd.clm_apply continuous_const).sub
        (continuous_const.mul (hfd.clm_apply continuous_const)))
    have hc2 : Continuous (Complex.planarWirtingerDerivBar G) := by
      rw [show Complex.planarWirtingerDerivBar G =
          fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ G w 1 + Complex.I * fderiv ℝ G w Complex.I) from
        funext (Complex.planarWirtingerDerivBar_eq_fderiv G)]
      exact continuous_const.mul ((hfd.clm_apply continuous_const).add
        (continuous_const.mul (hfd.clm_apply continuous_const)))
    exact hc2.norm.sub (continuous_const.mul hc1.norm)
  have hle_all : ∀ w ∈ UpperHalfPlane.upperHalfPlaneSet,
      ‖Complex.planarWirtingerDerivBar G w‖ ≤ k * ‖Complex.planarWirtingerDeriv G w‖ := by
    intro w hw; by_contra hgt; push Not at hgt
    have hopen : IsOpen ({z : ℂ | 0 < ‖Complex.planarWirtingerDerivBar G z‖ -
        k * ‖Complex.planarWirtingerDeriv G z‖} ∩ UpperHalfPlane.upperHalfPlaneSet) :=
      (isOpen_lt continuous_const hcont_w).inter UpperHalfPlane.isOpen_upperHalfPlaneSet
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen w ⟨sub_pos.mpr hgt, hw⟩
    have hbad_ae : ∀ᵐ z : ℂ ∂volume.restrict UpperHalfPlane.upperHalfPlaneSet,
        ‖Complex.planarWirtingerDerivBar G z‖ ≤ k * ‖Complex.planarWirtingerDeriv G z‖ := by
      rw [ae_restrict_iff' UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet] at hdil ⊢
      filter_upwards [hdil] with z hz hzU
      have hev : extendUHP (nortonSullivanMap 0 0 le_rfl f) =ᶠ[𝓝 z] G :=
        Filter.eventually_of_mem (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hzU) hG_eq
      rw [← hev.planarWirtingerDerivBar, ← hev.planarWirtingerDeriv]
      exact hz hzU
    rw [ae_restrict_iff' UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet] at hbad_ae
    have hsub : Metric.ball w r ⊆ {z : ℂ | ¬ (z ∈ UpperHalfPlane.upperHalfPlaneSet →
        ‖Complex.planarWirtingerDerivBar G z‖ ≤ k * ‖Complex.planarWirtingerDeriv G z‖)} :=
      fun z hz h ↦ not_lt.mpr (h (hball hz).2) (sub_pos.mp (hball hz).1)
    exact (Metric.measure_ball_pos volume w hr).ne' (measure_mono_null hsub (ae_iff.mp hbad_ae))
  obtain ⟨x₀, hx₀⟩ := hnon
  set d₁ : ℝ := deriv f x₀; set d₂ : ℝ := deriv (deriv f) x₀
  have hderiv_pt : ∀ (y : ℝ) (hy : 0 < y),
      Complex.planarWirtingerDeriv G (uhpPt x₀ y hy : ℂ) =
        (2 : ℂ)⁻¹ * (((2 * d₁ : ℝ) : ℂ) + Complex.I * ((y * d₂ : ℝ) : ℂ)) ∧
      Complex.planarWirtingerDerivBar G (uhpPt x₀ y hy : ℂ) =
        (2 : ℂ)⁻¹ * (Complex.I * ((y * d₂ : ℝ) : ℂ)) := by
    intro y hy
    let w₀ : ℂ := ((x₀ : ℂ) + (y : ℂ) * Complex.I)
    have hw₀_re : w₀.re = x₀ := by simp [w₀]
    have hw₀_im : w₀.im = y := by simp [w₀]
    have h1 : HasDerivAt f d₁ w₀.re := by
      simpa [d₁, hw₀_re] using (f.differentiable x₀).hasDerivAt
    have h2 : HasDerivAt (deriv f) d₂ w₀.re := by
      simpa [d₂, hw₀_re] using (hcd_df.differentiable one_ne_zero x₀).hasDerivAt
    have hf_d : HasFDerivAt (fun w : ℂ ↦ (f w.re : ℂ)) _ w₀ :=
      Complex.ofRealCLM.hasFDerivAt.comp w₀ (h1.hasFDerivAt.comp w₀ Complex.reCLM.hasFDerivAt)
    have hdf_d : HasFDerivAt (fun w : ℂ ↦ deriv f w.re) _ w₀ :=
      h2.hasFDerivAt.comp w₀ Complex.reCLM.hasFDerivAt
    have hprod_d : HasFDerivAt (fun w : ℂ ↦ w.im * deriv f w.re) _ w₀ :=
      Complex.imCLM.hasFDerivAt.mul hdf_d
    have hG_d : HasFDerivAt G _ w₀ :=
      hf_d.add ((Complex.ofRealCLM.hasFDerivAt.comp w₀ hprod_d).const_smul Complex.I)
    have hfd := hG_d.fderiv
    constructor <;>
    · first | rw [Complex.planarWirtingerDeriv_eq_fderiv]
            | rw [Complex.planarWirtingerDerivBar_eq_fderiv]
      rw [show (uhpPt x₀ y hy : ℂ) = w₀ from rfl, hfd]
      simp only [add_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re,
        Complex.I_im, ContinuousLinearMap.toSpanSingleton_apply, Complex.ofRealCLM_apply,
        hw₀_re, hw₀_im, smul_eq_mul, mul_zero, mul_one, zero_mul, add_zero, zero_add]
      apply Complex.ext <;> simp; ring
  have hk_sq_lt : k ^ 2 < 1 := by nlinarith [hk.nonneg, hk.lt_one]
  have h1k_pos : 0 < 1 - k ^ 2 := sub_pos.mpr hk_sq_lt
  have hd2_pos : 0 < d₂ ^ 2 := sq_pos_of_ne_zero hx₀
  obtain ⟨y, hy⟩ : ∃ y : ℝ, 0 < y ∧ 4 * k ^ 2 * d₁ ^ 2 < (1 - k ^ 2) * d₂ ^ 2 * y ^ 2 := by
    refine ⟨Real.sqrt ((4 * k ^ 2 * d₁ ^ 2 + 1) / ((1 - k ^ 2) * d₂ ^ 2)) + 1, by positivity, ?_⟩
    have hge : (4 * k ^ 2 * d₁ ^ 2 + 1) / ((1 - k ^ 2) * d₂ ^ 2) ≤
        (Real.sqrt ((4 * k ^ 2 * d₁ ^ 2 + 1) / ((1 - k ^ 2) * d₂ ^ 2)) + 1) ^ 2 := by
      have hs := Real.sq_sqrt (show 0 ≤ (4 * k ^ 2 * d₁ ^ 2 + 1) / ((1 - k ^ 2) * d₂ ^ 2) by
        positivity)
      nlinarith [Real.sqrt_nonneg ((4 * k ^ 2 * d₁ ^ 2 + 1) / ((1 - k ^ 2) * d₂ ^ 2))]
    calc 4 * k ^ 2 * d₁ ^ 2 < 4 * k ^ 2 * d₁ ^ 2 + 1 := by linarith
      _ = (1 - k ^ 2) * d₂ ^ 2 * ((4 * k ^ 2 * d₁ ^ 2 + 1) / ((1 - k ^ 2) * d₂ ^ 2)) := by
          field_simp [h1k_pos.ne', hd2_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hge (by positivity)
  have hpt_y := hle_all (uhpPt x₀ y hy.1 : ℂ) (by simp [hy.1])
  obtain ⟨hw1, hw2⟩ := hderiv_pt y hy.1
  have hle_n : ‖Complex.I * ((y * d₂ : ℝ) : ℂ)‖ ≤
      k * ‖((2 * d₁ : ℝ) : ℂ) + Complex.I * ((y * d₂ : ℝ) : ℂ)‖ := by
    rw [hw1, hw2] at hpt_y
    simp only [norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_I, one_mul] at hpt_y ⊢
    rw [mul_left_comm k 2⁻¹] at hpt_y
    exact le_of_mul_le_mul_left hpt_y (by norm_num)
  have hsq_n : ‖Complex.I * ((y * d₂ : ℝ) : ℂ)‖ ^ 2 ≤
      k ^ 2 * ‖((2 * d₁ : ℝ) : ℂ) + Complex.I * ((y * d₂ : ℝ) : ℂ)‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hle_n 2
  have hn1 : ‖Complex.I * ((y * d₂ : ℝ) : ℂ)‖ ^ 2 = y ^ 2 * d₂ ^ 2 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  have hn2 : ‖((2 * d₁ : ℝ) : ℂ) + Complex.I * ((y * d₂ : ℝ) : ℂ)‖ ^ 2 =
      4 * d₁ ^ 2 + y ^ 2 * d₂ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul, Complex.add_im, Complex.mul_im,
      one_mul, zero_add]
    ring
  rw [hn1, hn2] at hsq_n
  linarith [hy.2]

/-- Concrete `C²` non-affine `BL₊(ℝ)` function `x ↦ 2 * x + Real.sin x`. -/
noncomputable def sinPerturbedBiLipschitzC1 : BiLipschitzC1 :=
  ⟨fun x ↦ 2 * x + Real.sin x, by
    refine ⟨(contDiff_const.mul contDiff_id).add Real.contDiff_sin, 1, 3, zero_lt_one, fun x ↦ ?_⟩
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * t + Real.sin t) (2 + Real.cos x) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).fun_add (Real.hasDerivAt_sin x)
    rw [hd.deriv]
    have hcos := Real.neg_one_le_cos x; have hcos' := Real.cos_le_one x
    exact ⟨by linarith, by linarith⟩⟩

/-- Concrete witness for failure of quasiconformality at `α = 0`:
`ℰ_{0, 0}(x ↦ 2x + sin x) ∉ QC(ℍ)`. -/
theorem not_isQuasiconformalUHP_nortonSullivan_zero_sinPerturbed :
    ¬ IsQuasiconformalUHP (nortonSullivanMap 0 0 le_rfl sinPerturbedBiLipschitzC1) := by
  refine not_isQuasiconformalUHP_nortonSullivan_zero ?_ ?_
  · change ContDiff ℝ 2 (fun x : ℝ ↦ 2 * x + Real.sin x)
    exact (contDiff_const.mul contDiff_id).add Real.contDiff_sin
  · refine ⟨Real.pi / 2, ?_⟩
    have hd1 : deriv sinPerturbedBiLipschitzC1 = fun x : ℝ ↦ 2 + Real.cos x := by
      ext x
      have hd : HasDerivAt (fun t : ℝ ↦ 2 * t + Real.sin t) (2 + Real.cos x) x := by
        simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).fun_add (Real.hasDerivAt_sin x)
      exact hd.deriv
    rw [hd1]
    have hd2 : HasDerivAt (fun x : ℝ ↦ 2 + Real.cos x) (-Real.sin (Real.pi / 2)) (Real.pi / 2) := by
      simpa using (hasDerivAt_const (Real.pi / 2) (2 : ℝ)).fun_add
        (Real.hasDerivAt_cos (Real.pi / 2))
    rw [hd2.deriv, Real.sin_pi_div_two]
    norm_num

/-! ### 4. Section 1.1 Converse (`ℰ_{NS}(f) ∈ QC(ℍ) → f ∈ BLip(ℝ)`) -/

/-- Section 1.1 converse: if `f : ℝ ≃ₜ ℝ` has Norton–Sullivan extension `nortonSullivanRaw f`
mapping `ℍ` into `ℍ` and `K`-quasiconformal on `ℍ`, then `f` is bi-Lipschitz (`f ∈ BLip(ℝ)`). -/
theorem isBiLipschitzHomeo_of_nortonSullivan_isQuasiconformal {f : ℝ ≃ₜ ℝ} {K : ℝ}
    (hmaps : Set.MapsTo (nortonSullivanRaw f) UpperHalfPlane.upperHalfPlaneSet
      UpperHalfPlane.upperHalfPlaneSet)
    (hqc : Complex.IsQuasiconformalHomeomorphOn K (nortonSullivanRaw f)
      UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet) :
    IsBiLipschitzHomeo f := by
  have hmono : StrictMono f := by
    rcases f.continuous.strictMono_of_inj f.injective with hm | ha
    · exact hm
    · exfalso
      have him : 0 < (nortonSullivanRaw f Complex.I).im := hmaps (by simp)
      rw [nortonSullivanRaw_im, Complex.I_re, Complex.I_im, zero_add, zero_sub] at him
      linarith [ha (by norm_num : (-1 : ℝ) < 1)]
  have hinc : Real.IsIncreasingHomeo f := ⟨hmono, f.continuous, f.surjective⟩
  rw [Complex.isQuasiconformalHomeomorphOn_iff] at hqc
  obtain ⟨hK, _, hacl, _, hdiff, hJ, hdil⟩ := hqc
  have hac_shift : ∀ a b : ℝ, a ≤ b → ∃ y₀ ∈ Set.Icc (1 : ℝ) 2,
      AbsolutelyContinuousOnInterval (fun t : ℝ ↦ f (t + y₀)) (a - y₀) (b - y₀) := by
    intro a b hab
    have hrect : Complex.closedComplexRect (a - 2) b 1 2 ⊆ UpperHalfPlane.upperHalfPlaneSet := by
      intro z hz
      rw [Complex.mem_closedComplexRect_iff] at hz
      change 0 < z.im; linarith [hz.2.1]
    have hx_ac := (hacl (a - 2) b 1 2 (by linarith) (by norm_num) hrect).1
    rw [ae_restrict_iff' measurableSet_Icc] at hx_ac
    have hex_y : ∃ y ∈ Set.Icc (1 : ℝ) 2, AbsolutelyContinuousOnInterval
        (fun x : ℝ ↦ nortonSullivanRaw f ((x : ℂ) + (y : ℂ) * Complex.I)) (a - 2) b := by
      by_contra hnone; push Not at hnone
      have hsub : Set.Icc (1 : ℝ) 2 ⊆ {y : ℝ | ¬ (y ∈ Set.Icc (1 : ℝ) 2 →
          AbsolutelyContinuousOnInterval
            (fun x : ℝ ↦ nortonSullivanRaw f ((x : ℂ) + (y : ℂ) * Complex.I)) (a - 2) b)} := by
        intro y hy h; exact hnone y hy (h hy)
      have h0 : volume (Set.Icc (1 : ℝ) 2) = 0 := measure_mono_null hsub (ae_iff.mp hx_ac)
      rw [Real.volume_Icc] at h0; norm_num at h0
    obtain ⟨y₀, hy₀_mem, hy₀_ac⟩ := hex_y
    let L : ℂ → ℝ := fun w ↦ w.re + w.im
    have hL : LipschitzWith 2 L := LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_ofNat]
      calc |L u - L v| = |(u - v).re + (u - v).im| := by simp [L]; ring
        _ ≤ |(u - v).re| + |(u - v).im| := abs_add_le _ _
        _ ≤ ‖u - v‖ + ‖u - v‖ := add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
        _ = 2 * ‖u - v‖ := by ring
    have hcomp_ac : AbsolutelyContinuousOnInterval (fun x : ℝ ↦ f (x + y₀)) (a - 2) b :=
      (hL.comp_absolutelyContinuousOnInterval hy₀_ac).congr fun x _ ↦ by simp [L]; ring
    have hsub_int : uIcc (a - y₀) (b - y₀) ⊆ uIcc (a - 2) b := by
      rw [uIcc_of_le (by linarith : a - y₀ ≤ b - y₀), uIcc_of_le (by linarith : a - 2 ≤ b)]
      exact Set.Icc_subset_Icc (by linarith [hy₀_mem.2]) (by linarith [hy₀_mem.1])
    exact ⟨y₀, hy₀_mem, hcomp_ac.mono hsub_int⟩
  let GoodPair (s t : ℝ) : Prop :=
    0 < deriv f s ∧ 0 < deriv f t ∧ deriv f s ≤ K * deriv f t ∧ deriv f t ≤ K * deriv f s
  let BadUHP : Set ℂ := {z ∈ UpperHalfPlane.upperHalfPlaneSet |
    ¬ (DifferentiableAt ℝ (nortonSullivanRaw f) z ∧
        0 < Complex.complexJacobian (nortonSullivanRaw f) z ∧
        ‖Complex.planarWirtingerDerivBar (nortonSullivanRaw f) z‖ ≤
          Complex.beltramiEccentricity K * ‖Complex.planarWirtingerDeriv (nortonSullivanRaw f) z‖)}
  have hBadUHP : volume BadUHP = 0 := by
    have hae := hdiff.and (hJ.and hdil)
    rw [ae_restrict_iff' UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet] at hae
    have hsub : BadUHP ⊆ {z : ℂ | ¬ (z ∈ UpperHalfPlane.upperHalfPlaneSet →
        DifferentiableAt ℝ (nortonSullivanRaw f) z ∧
          0 < Complex.complexJacobian (nortonSullivanRaw f) z ∧
          ‖Complex.planarWirtingerDerivBar (nortonSullivanRaw f) z‖ ≤
            Complex.beltramiEccentricity K *
              ‖Complex.planarWirtingerDeriv (nortonSullivanRaw f) z‖)} := by
      intro z hz h; exact hz.2 (h hz.1)
    exact measure_mono_null hsub (ae_iff.mp hae)
  let Φ : ℂ ≃L[ℝ] ℂ :=
    { toFun := fun w ↦ (((w.re + w.im) / 2 : ℝ) : ℂ) + Complex.I * (((w.re - w.im) / 2 : ℝ) : ℂ)
      invFun := fun z ↦ ((z.re + z.im : ℝ) : ℂ) + Complex.I * ((z.re - z.im : ℝ) : ℂ)
      map_add' := fun _ _ ↦ by apply Complex.ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by apply Complex.ext <;> simp <;> ring
      left_inv := fun w ↦ by apply Complex.ext <;> simp <;> ring
      right_inv := fun z ↦ by apply Complex.ext <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hBadImg : volume (Φ.symm '' BadUHP) = 0 := by
    rw [Measure.addHaar_image_continuousLinearEquiv, hBadUHP, mul_zero]
  have hBadProd : (volume : Measure (ℝ × ℝ))
      (Complex.measurableEquivRealProd '' (Φ.symm '' BadUHP)) = 0 := by
    have hpre : Complex.measurableEquivRealProd '' (Φ.symm '' BadUHP) =
        Complex.measurableEquivRealProd.symm ⁻¹' (Φ.symm '' BadUHP) := by
      ext p; simp [MeasurableEquiv.image_eq_preimage_symm]
    rw [hpre]
    exact Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.preimage_null
      hBadImg
  have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(volume : Measure ℝ).prod (volume : Measure ℝ),
      p.2 < p.1 → GoodPair p.1 p.2 := by
    change ∀ᵐ p : ℝ × ℝ ∂volume, p.2 < p.1 → GoodPair p.1 p.2
    have hsub : {p : ℝ × ℝ | ¬ (p.2 < p.1 → GoodPair p.1 p.2)} ⊆
        Complex.measurableEquivRealProd '' (Φ.symm '' BadUHP) := by
      intro p hp
      push Not at hp
      let z : ℂ := Φ ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))
      have hz_re : z.re = (p.1 + p.2) / 2 := by simp [z, Φ]
      have hz_im : z.im = (p.1 - p.2) / 2 := by simp [z, Φ]
      have hreim : z.re + z.im = p.1 ∧ z.re - z.im = p.2 := ⟨by linarith, by linarith⟩
      have hzU : z ∈ UpperHalfPlane.upperHalfPlaneSet := by
        change 0 < z.im; rw [hz_im]; linarith [hp.1]
      have hz_bad : z ∈ BadUHP := by
        refine ⟨hzU, fun ⟨hz_diff, hz_J, hz_dil⟩ ↦ hp.2 ?_⟩
        let Lp : ℂ →L[ℝ] ℝ := Complex.reCLM + Complex.imCLM
        let Lm : ℂ →L[ℝ] ℝ := Complex.reCLM - Complex.imCLM
        let γp : ℝ → ℂ := fun u ↦ z + ((u - p.1) / 2 : ℝ) • (1 + Complex.I)
        let γm : ℝ → ℂ := fun u ↦ z + ((u - p.2) / 2 : ℝ) • (1 - Complex.I)
        have hf_eq1 : (fun u ↦ Lp (nortonSullivanRaw f (γp u))) = f := by
          ext u
          simp only [Lp, add_apply, Complex.reCLM_apply, Complex.imCLM_apply,
            nortonSullivanRaw_re, nortonSullivanRaw_im]
          simp [γp, Complex.real_smul, hz_re, hz_im]; ring
        have hf_eq2 : (fun u ↦ Lm (nortonSullivanRaw f (γm u))) = f := by
          ext u
          simp only [Lm, sub_apply, Complex.reCLM_apply, Complex.imCLM_apply,
            nortonSullivanRaw_re, nortonSullivanRaw_im]
          simp [γm, Complex.real_smul, hz_re, hz_im]; ring
        have hdz1 : DifferentiableAt ℝ (nortonSullivanRaw f) (γp p.1) := by
          simpa [γp] using hz_diff
        have hdz2 : DifferentiableAt ℝ (nortonSullivanRaw f) (γm p.2) := by
          simpa [γm] using hz_diff
        have hdf1 : DifferentiableAt ℝ f (z.re + z.im) := by
          rw [hreim.1, ← hf_eq1]
          exact Lp.differentiableAt.comp p.1 (hdz1.comp p.1 (by dsimp only [γp]; fun_prop))
        have hdf2 : DifferentiableAt ℝ f (z.re - z.im) := by
          rw [hreim.2, ← hf_eq2]
          exact Lm.differentiableAt.comp p.2 (hdz2.comp p.2 (by dsimp only [γm]; fun_prop))
        have hw := nortonSullivanRaw_wirtinger hdf1 hdf2
        rw [hreim.1, hreim.2] at hw
        have ha_nn : 0 ≤ deriv f p.1 := hmono.monotone.deriv_nonneg
        have hb_nn : 0 ≤ deriv f p.2 := hmono.monotone.deriv_nonneg
        rw [Complex.complexJacobian_apply, hw.2.1, hw.2.2, Complex.norm_mul, Complex.norm_I,
          one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs] at hz_J
        have hJ_pos : 0 < deriv f p.1 * deriv f p.2 := by
          linarith [show ((deriv f p.1 + deriv f p.2) / 2) ^ 2 -
              ((deriv f p.1 - deriv f p.2) / 2) ^ 2 = deriv f p.1 * deriv f p.2 by ring]
        have ha_pos : 0 < deriv f p.1 := lt_of_le_of_ne ha_nn fun h ↦ by simp [← h] at hJ_pos
        have hb_pos : 0 < deriv f p.2 := lt_of_le_of_ne hb_nn fun h ↦ by simp [← h] at hJ_pos
        rw [hw.2.1, hw.2.2, Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_two,
          abs_of_pos (add_pos ha_pos hb_pos), Complex.beltramiEccentricity_def, div_mul_div_comm,
          div_le_iff₀ two_pos] at hz_dil
        have hK1 : 0 < K + 1 := by linarith
        rw [show (K - 1) * (deriv f p.1 + deriv f p.2) / ((K + 1) * 2) * 2 =
            (K - 1) * (deriv f p.1 + deriv f p.2) / (K + 1) by field_simp [hK1.ne'],
          le_div_iff₀ hK1] at hz_dil
        rcases abs_cases (deriv f p.1 - deriv f p.2) with ⟨habs, _⟩ | ⟨habs, _⟩ <;>
          · rw [habs] at hz_dil; exact ⟨ha_pos, hb_pos, by nlinarith, by nlinarith⟩
      refine ⟨Φ.symm z, ⟨z, hz_bad, rfl⟩, ?_⟩
      simp only [Complex.measurableEquivRealProd_apply, z, ContinuousLinearEquiv.symm_apply_apply]
      ext <;> simp
    rw [ae_iff]; exact measure_mono_null hsub hBadProd
  have hae_st := Measure.ae_ae_of_ae_prod hae_prod
  obtain ⟨t₀, ht₀_raw⟩ := (Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae_prod)).exists
  have ht₀ : ∀ᵐ s : ℝ ∂volume, t₀ < s → GoodPair s t₀ := by simpa using ht₀_raw
  have hae_s1 : ∀ᵐ s : ℝ ∂volume, s ∈ Set.Ioi t₀ → GoodPair s t₀ ∧
      (∀ᵐ t : ℝ ∂volume, t < s → GoodPair s t) :=
    (ht₀.and hae_st).mono fun _ ⟨h1, h2⟩ hm ↦ ⟨h1 hm, h2⟩
  have hex_s1 : ∃ s₁ ∈ Set.Ioi t₀, GoodPair s₁ t₀ ∧ ∀ᵐ t : ℝ ∂volume, t < s₁ → GoodPair s₁ t := by
    by_contra hnone
    have hsub : Set.Ioi t₀ ⊆ {s : ℝ | ¬ (s ∈ Set.Ioi t₀ → GoodPair s t₀ ∧
        ∀ᵐ t : ℝ ∂volume, t < s → GoodPair s t)} := fun s hs h ↦ hnone ⟨s, hs, (h hs).1, (h hs).2⟩
    have h0 : volume (Set.Ioi t₀) = 0 := measure_mono_null hsub (ae_iff.mp hae_s1)
    rw [Real.volume_Ioi] at h0; exact ENNReal.top_ne_zero h0
  obtain ⟨s₁, hs₁_gt, hgood1, hs₁_ae⟩ := hex_s1
  set c₀ : ℝ := deriv f t₀
  have hc₀_pos : 0 < c₀ := hgood1.2.1; have hK_pos : 0 < K := by linarith
  have hae_u : ∀ᵐ u : ℝ ∂volume, K⁻¹ ^ 2 * c₀ ≤ deriv f u ∧ deriv f u ≤ K ^ 2 * c₀ := by
    filter_upwards [ht₀, hs₁_ae] with u hu1 hu2
    have hinv1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK
    rcases lt_or_ge t₀ u with htu | htu
    · have hg := hu1 htu
      have hlo : K⁻¹ * c₀ ≤ deriv f u := (inv_mul_le_iff₀ hK_pos).mpr hg.2.2.2
      exact ⟨by nlinarith [mul_nonneg (inv_nonneg.mpr hK_pos.le) hc₀_pos.le],
        by nlinarith [hg.2.2.1, mul_nonneg hK_pos.le hc₀_pos.le]⟩
    · have hg := hu2 (htu.trans_lt hs₁_gt)
      have h1 : K⁻¹ * c₀ ≤ deriv f s₁ := (inv_mul_le_iff₀ hK_pos).mpr hgood1.2.2.2
      have h2 : K⁻¹ * deriv f s₁ ≤ deriv f u := (inv_mul_le_iff₀ hK_pos).mpr hg.2.2.1
      exact ⟨by nlinarith [inv_nonneg.mpr hK_pos.le],
        hg.2.2.2.trans ((mul_le_mul_of_nonneg_left hgood1.2.2.1 hK_pos.le).trans_eq (by ring))⟩
  have hxy_bd : ∀ x y : ℝ, x ≤ y →
      (K⁻¹ ^ 2 * c₀) * (y - x) ≤ f y - f x ∧ f y - f x ≤ (K ^ 2 * c₀) * (y - x) := by
    intro x y hxy
    obtain ⟨y₀, -, hac⟩ := hac_shift x y hxy
    have hint := hac.intervalIntegrable_deriv
    have hftc := hac.integral_deriv_eq_sub
    simp only [sub_add_cancel] at hftc
    have hae_shift : ∀ᵐ t : ℝ ∂volume,
        K⁻¹ ^ 2 * c₀ ≤ deriv (fun s : ℝ ↦ f (s + y₀)) t ∧
          deriv (fun s : ℝ ↦ f (s + y₀)) t ≤ K ^ 2 * c₀ := by
      have hae_t := (measurePreserving_add_right volume y₀).quasiMeasurePreserving.ae hae_u
      filter_upwards [hae_t] with t ht
      have hdiff_t : DifferentiableAt ℝ f (t + y₀) := by
        by_contra hnot
        have h0 : deriv f (t + y₀) = 0 := deriv_zero_of_not_differentiableAt hnot
        have hpos : 0 < K⁻¹ ^ 2 * c₀ := mul_pos (sq_pos_of_pos (inv_pos.mpr hK_pos)) hc₀_pos
        linarith [ht.1]
      have hd_eq : deriv (fun s : ℝ ↦ f (s + y₀)) t = deriv f (t + y₀) :=
        (hdiff_t.hasDerivAt.comp t ((hasDerivAt_id t).add_const y₀)).deriv.trans (mul_one _)
      rwa [hd_eq]
    have hxy_sub : x - y₀ ≤ y - y₀ := by linarith
    have hlo : ∫ _ in (x - y₀)..(y - y₀), (K⁻¹ ^ 2 * c₀) = (K⁻¹ ^ 2 * c₀) * (y - x) := by
      simp; ring
    have hhi : ∫ _ in (x - y₀)..(y - y₀), (K ^ 2 * c₀) = (K ^ 2 * c₀) * (y - x) := by
      simp; ring
    exact ⟨hlo ▸ hftc ▸ intervalIntegral.integral_mono_ae hxy_sub intervalIntegrable_const hint
        (hae_shift.mono fun _ h ↦ h.1),
      hhi ▸ hftc ▸ intervalIntegral.integral_mono_ae hxy_sub hint intervalIntegrable_const
        (hae_shift.mono fun _ h ↦ h.2)⟩
  set C : ℝ := max (K ^ 2 * c₀) (max (K ^ 2 / c₀) 1)
  have hC_ge : 1 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge
  have hC_hi : K ^ 2 * c₀ ≤ C := le_max_left _ _
  have hC_lo : C⁻¹ ≤ K⁻¹ ^ 2 * c₀ := by
    have h1 : K ^ 2 / c₀ ≤ C := (le_max_left _ 1).trans (le_max_right _ _)
    have h2 : 0 < K ^ 2 / c₀ := div_pos (sq_pos_of_pos hK_pos) hc₀_pos
    calc C⁻¹ ≤ (K ^ 2 / c₀)⁻¹ := (inv_le_inv₀ hC_pos h2).mpr h1
      _ = K⁻¹ ^ 2 * c₀ := by rw [inv_div, div_eq_mul_inv, inv_pow, mul_comm]
  refine ⟨hinc, C, hC_ge, fun x y ↦ ?_⟩
  have hord : ∀ u v : ℝ, u ≤ v → C⁻¹ * (v - u) ≤ f v - f u ∧ f v - f u ≤ C * (v - u) :=
    fun u v huv ↦ ⟨(mul_le_mul_of_nonneg_right hC_lo (sub_nonneg.mpr huv)).trans
      (hxy_bd u v huv).1, (hxy_bd u v huv).2.trans (mul_le_mul_of_nonneg_right hC_hi
      (sub_nonneg.mpr huv))⟩
  rcases le_total x y with hxy | hxy
  · simpa [abs_sub_comm x y, abs_sub_comm (f x) (f y), abs_of_nonneg (sub_nonneg.mpr hxy),
      abs_of_nonneg (sub_nonneg.mpr (hmono.monotone hxy))] using hord x y hxy
  · simpa [abs_of_nonneg (sub_nonneg.mpr hxy),
      abs_of_nonneg (sub_nonneg.mpr (hmono.monotone hxy))] using hord y x hxy

end Papers.arxiv_2409_19805
