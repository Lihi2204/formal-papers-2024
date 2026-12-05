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

public import Papers.arxiv_2405_08902.PolarODERigidity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Wirtinger.Weyl

/-!
# Conformal $W^{1,2}$ Rigidity via Weyl's Lemma and Hardy-Slice Convexity

This helper module establishes unconditional $W^{1,2}$ rotational uniqueness in the conformal
regime ($R = r^j$) of David Kalaj, *Minimization of Dirichlet energy of $j$-degree mappings
between annuli* (`arXiv:2405.08902v1`, Theorem 1.1 and Section 4.3), without assuming *a priori*
continuity on $\overline{\mathbb{A}(1, r)}$ or $C^1$ regularity on $\mathbb{A}(1, r)$:

* Any $h \in \mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, r^j))$ satisfying the weak
  Cauchy–Riemann equation $Dh(z)(i) = i\,Dh(z)(1)$ almost everywhere on $\mathbb{A}(1, r)$ solves
  $\bar\partial h = 0$ distributionally and, by Weyl's lemma, agrees almost everywhere with a
  holomorphic representative $h_{\mathrm{hol}}$ mapping $\mathbb{A}(1, r)$ into
  $\overline{\mathbb{A}(1, r^j)}$.
* For both $g(w) = h_{\mathrm{hol}}(e^w) / e^{jw}$ and $g^{-1}(w) = e^{jw} / h_{\mathrm{hol}}(e^w)$
  on the logarithmic strip $(0, \log r) \times \mathbb{R}$, the vertical $L^2$ slice functional
  $x \mapsto \int_0^{2\pi} |f(x + i\tau)|^2\,d\tau$ has nonnegative second derivative and is
  bounded above by $2\pi$ via the $W^{1,2}_0$ boundary-layer decay estimate. Hence
  $|h_{\mathrm{hol}}(z) / z^j| \equiv 1$ on $\mathbb{A}(1, r)$ and $h(z) = e^{i\theta} z^j$ almost
  everywhere.

## Main declarations

* `Papers.arxiv_2405_08902.ae_eq_rotate_pow_of_weak_conformal`: unconditional $W^{1,2}$
  rotational rigidity in the conformal regime $R = r^j$.

## Source correspondence

Corresponds to `arXiv:2405.08902v1` (`DegreeJEnergy.tex`), Section 1.4 (`\label{theoj}`,
Theorem 1.1) and Section 4.3 (lines 455–460).

## Formalization Notes

None.
-/

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open scoped ComplexConjugate ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2405_08902

open Complex

section ConformalSobolevRigidity

public lemma mapsTo_open_of_ae_of_continuousOn {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    [TopologicalSpace Y] {U : Set X} (hU : IsOpen U) {K : Set Y} (hK : IsClosed K)
    {f : X → Y} (hf : ContinuousOn f U) (hmaps : ∀ᵐ x ∂μ.restrict U, f x ∈ K) :
    MapsTo f U K := by
  intro x hx
  by_contra hnot
  have hopen_pre : IsOpen (U ∩ f ⁻¹' Kᶜ) := by
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hyU, hyK⟩
    exact Filter.inter_mem (hU.mem_nhds hyU)
      ((hf.continuousAt (hU.mem_nhds hyU)) (hK.isOpen_compl.mem_nhds hyK))
  have hpos : 0 < μ (U ∩ f ⁻¹' Kᶜ) := hopen_pre.measure_pos μ ⟨x, hx, hnot⟩
  have hzero : μ (U ∩ f ⁻¹' Kᶜ) = 0 := by
    have h1 := ae_iff.mp hmaps
    rwa [Measure.restrict_apply' hU.measurableSet, inter_comm] at h1
  exact hpos.ne' hzero

private lemma slice_norm_sq_convex_slope {b : ℝ} {f : ℂ → ℂ}
    (hf_hol : DifferentiableOn ℂ f (stripSet 0 b))
    (hf_per : ∀ w : ℂ, f (w + (2 * Real.pi : ℂ) * I) = f w) :
    let If : ℝ → ℝ := fun x ↦ ∫ τ in (0 : ℝ)..(2 * Real.pi), ‖f ((x : ℂ) + (τ : ℂ) * I)‖ ^ 2
    ContinuousOn If (Ioo 0 b) ∧
      ∀ {x₁ x x₂ M : ℝ}, x₁ ∈ Ioo 0 b → x ∈ Ioo 0 b → x₂ ∈ Ioo 0 b →
        x₁ < x → x < x₂ → If x₁ ≤ M → If x₂ ≤ M → If x ≤ M := by
  intro If
  let c : ℂ := (2 * Real.pi : ℂ) * I
  have hdf_hol : DifferentiableOn ℂ (deriv f) (stripSet 0 b) :=
    hf_hol.deriv (isOpen_stripSet 0 b)
  have hddf_hol : DifferentiableOn ℂ (deriv (deriv f)) (stripSet 0 b) :=
    hdf_hol.deriv (isOpen_stripSet 0 b)
  have hdf_per : ∀ w : ℂ, deriv f (w + c) = deriv f w := fun w ↦ by
    have hfun : (fun z : ℂ ↦ f (z + c)) = f := funext hf_per
    simpa [deriv_comp_add_const] using congrArg (fun g : ℂ → ℂ ↦ deriv g w) hfun
  have hw_mem : ∀ p ∈ Ioo (0 : ℝ) b ×ˢ (univ : Set ℝ),
      ((p.1 : ℂ) + (p.2 : ℂ) * I) ∈ stripSet 0 b := fun p hp ↦ by
    rw [mem_stripSet]; simpa using hp.1
  have hcoord_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  have hf_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ f ((p.1 : ℂ) + (p.2 : ℂ) * I))
      (Ioo 0 b ×ˢ (univ : Set ℝ)) :=
    ((hf_hol.contDiffOn (isOpen_stripSet 0 b)).restrict_scalars ℝ).comp
      hcoord_cd.contDiffOn hw_mem
  have hdf_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ deriv f ((p.1 : ℂ) + (p.2 : ℂ) * I))
      (Ioo 0 b ×ˢ (univ : Set ℝ)) :=
    ((hdf_hol.contDiffOn (isOpen_stripSet 0 b)).restrict_scalars ℝ).comp
      hcoord_cd.contDiffOn hw_mem
  let Φ : ℝ → ℝ → ℝ := fun x τ ↦
    (f ((x : ℂ) + (τ : ℂ) * I)).re ^ 2 + (f ((x : ℂ) + (τ : ℂ) * I)).im ^ 2
  let Φ₁ : ℝ → ℝ → ℝ := fun x τ ↦
    2 * ((f ((x : ℂ) + (τ : ℂ) * I)).re * (deriv f ((x : ℂ) + (τ : ℂ) * I)).re +
      (f ((x : ℂ) + (τ : ℂ) * I)).im * (deriv f ((x : ℂ) + (τ : ℂ) * I)).im)
  let Φ₂ : ℝ → ℝ → ℝ := fun x τ ↦
    2 * (‖deriv f ((x : ℂ) + (τ : ℂ) * I)‖ ^ 2 +
      (f ((x : ℂ) + (τ : ℂ) * I)).re * (deriv (deriv f) ((x : ℂ) + (τ : ℂ) * I)).re +
      (f ((x : ℂ) + (τ : ℂ) * I)).im * (deriv (deriv f) ((x : ℂ) + (τ : ℂ) * I)).im)
  have hΦ_eq : ∀ x τ : ℝ, ‖f ((x : ℂ) + (τ : ℂ) * I)‖ ^ 2 = Φ x τ := fun x τ ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hΦ_cd : ContDiffOn ℝ ∞ Φ.uncurry (Ioo 0 b ×ˢ [[(0 : ℝ), 2 * Real.pi]]) := by
    refine (((Complex.reCLM.contDiff.comp_contDiffOn hf_cd).pow 2).add
      ((Complex.imCLM.contDiff.comp_contDiffOn hf_cd).pow 2)).mono
      (prod_mono Subset.rfl (subset_univ _))
  have hΦ₁_cd : ContDiffOn ℝ ∞ Φ₁.uncurry (Ioo 0 b ×ˢ [[(0 : ℝ), 2 * Real.pi]]) := by
    refine (contDiffOn_const.mul
      (((Complex.reCLM.contDiff.comp_contDiffOn hf_cd).mul
        (Complex.reCLM.contDiff.comp_contDiffOn hdf_cd)).add
      ((Complex.imCLM.contDiff.comp_contDiffOn hf_cd).mul
        (Complex.imCLM.contDiff.comp_contDiffOn hdf_cd)))).mono
      (prod_mono Subset.rfl (subset_univ _))
  have hΦ_xderiv : ∀ x ∈ Ioo 0 b, ∀ τ : ℝ, HasDerivAt (fun s ↦ Φ s τ) (Φ₁ x τ) x := by
    intro x hx τ
    let w : ℂ := (x : ℂ) + (τ : ℂ) * I
    have hw : w ∈ stripSet 0 b := by rw [mem_stripSet]; simpa [w] using hx
    have hc_x : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (τ : ℂ) * I) 1 x := by
      simpa using Complex.ofRealCLM.hasDerivAt.add_const ((τ : ℂ) * I)
    have hfd : HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) + (τ : ℂ) * I)) (deriv f w) x := by
      simpa [Function.comp_def, mul_one] using
        ((hf_hol.differentiableAt ((isOpen_stripSet 0 b).mem_nhds hw)).hasDerivAt).comp x hc_x
    refine (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hfd).pow 2).add
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hfd).pow 2)).congr_deriv ?_
    dsimp [Φ₁, w]; ring
  have hΦ₁_xderiv : ∀ x ∈ Ioo 0 b, ∀ τ : ℝ, HasDerivAt (fun s ↦ Φ₁ s τ) (Φ₂ x τ) x := by
    intro x hx τ
    let w : ℂ := (x : ℂ) + (τ : ℂ) * I
    have hw : w ∈ stripSet 0 b := by rw [mem_stripSet]; simpa [w] using hx
    have hc_x : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (τ : ℂ) * I) 1 x := by
      simpa using Complex.ofRealCLM.hasDerivAt.add_const ((τ : ℂ) * I)
    have hfd : HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) + (τ : ℂ) * I)) (deriv f w) x := by
      simpa [Function.comp_def, mul_one] using
        ((hf_hol.differentiableAt ((isOpen_stripSet 0 b).mem_nhds hw)).hasDerivAt).comp x hc_x
    have hdfd : HasDerivAt (fun s : ℝ ↦ deriv f ((s : ℂ) + (τ : ℂ) * I))
        (deriv (deriv f) w) x := by
      simpa [Function.comp_def, mul_one] using
        ((hdf_hol.differentiableAt ((isOpen_stripSet 0 b).mem_nhds hw)).hasDerivAt).comp x hc_x
    have hre1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hfd
    have him1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hfd
    have hre2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdfd
    have him2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hdfd
    refine (((hre1.mul hre2).add (him1.mul him2)).const_mul 2).congr_deriv ?_
    have hns : (deriv f w).re ^ 2 + (deriv f w).im ^ 2 = ‖deriv f w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    dsimp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Φ₂, w]
    linear_combination 2 * hns
  let If₁ : ℝ → ℝ := fun x ↦ ∫ τ in (0 : ℝ)..(2 * Real.pi), Φ₁ x τ
  let If₂ : ℝ → ℝ := fun x ↦ ∫ τ in (0 : ℝ)..(2 * Real.pi), Φ₂ x τ
  have hIf_deriv : ∀ x ∈ Ioo 0 b, HasDerivAt If (If₁ x) x := by
    intro x hx
    have h1 := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (Ioo_mem_nhds hx.1 hx.2) (hΦ_cd.of_le (by simp))).hasDerivAt
    have heq_If : If = fun s ↦ ∫ τ in (0 : ℝ)..(2 * Real.pi), Φ s τ := by
      ext s; exact intervalIntegral.integral_congr fun τ _ ↦ hΦ_eq s τ
    rw [heq_If]
    refine h1.congr_deriv ?_
    rw [← ContinuousLinearMap.apply_apply (1 : ℝ) (∫ τ in (0 : ℝ)..(2 * Real.pi), _),
      ← ContinuousLinearMap.intervalIntegral_comp_comm]
    · refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [(hΦ_xderiv x hx τ).hasFDerivAt.fderiv]
      simp
    · have hfd_c : ContinuousOn (fun τ ↦ fderiv ℝ (fun s ↦ Φ s τ) x) [[0, 2 * Real.pi]] := by
        have hcongr : EqOn (fun τ ↦ fderiv ℝ (fun s ↦ Φ s τ) x)
            (fun τ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (Φ₁ x τ)) [[0, 2 * Real.pi]] :=
          fun τ _ ↦ (hΦ_xderiv x hx τ).hasFDerivAt.fderiv
        refine ContinuousOn.congr ?_ hcongr
        exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ))
          |>.continuous.comp_continuousOn
          (hΦ₁_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
            fun τ hτ ↦ ⟨hx, hτ⟩)
      exact hfd_c.intervalIntegrable
  have hIf₁_deriv : ∀ x ∈ Ioo 0 b, HasDerivAt If₁ (If₂ x) x := by
    intro x hx
    have h1 := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (Ioo_mem_nhds hx.1 hx.2) (hΦ₁_cd.of_le (by simp))).hasDerivAt
    refine h1.congr_deriv ?_
    rw [← ContinuousLinearMap.apply_apply (1 : ℝ) (∫ τ in (0 : ℝ)..(2 * Real.pi), _),
      ← ContinuousLinearMap.intervalIntegral_comp_comm]
    · refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [(hΦ₁_xderiv x hx τ).hasFDerivAt.fderiv]
      simp
    · have hΦ₂_cont : Continuous fun τ : ℝ ↦ Φ₂ x τ := by
        have hw_c : Continuous fun τ : ℝ ↦ (x : ℂ) + (τ : ℂ) * I := by fun_prop
        have hw_m : MapsTo (fun τ : ℝ ↦ (x : ℂ) + (τ : ℂ) * I) univ (stripSet 0 b) :=
          fun τ _ ↦ by rw [mem_stripSet]; simpa using hx
        have c0 := hf_hol.continuousOn.comp_continuous hw_c fun τ ↦ hw_m (mem_univ τ)
        have c1 := hdf_hol.continuousOn.comp_continuous hw_c fun τ ↦ hw_m (mem_univ τ)
        have c2 := hddf_hol.continuousOn.comp_continuous hw_c fun τ ↦ hw_m (mem_univ τ)
        exact continuous_const.mul (((c1.norm.pow 2).add
          ((Complex.continuous_re.comp c0).mul (Complex.continuous_re.comp c2))).add
          ((Complex.continuous_im.comp c0).mul (Complex.continuous_im.comp c2)))
      have hcongr : EqOn (fun τ ↦ fderiv ℝ (fun s ↦ Φ₁ s τ) x)
          (fun τ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (Φ₂ x τ)) [[0, 2 * Real.pi]] :=
        fun τ _ ↦ (hΦ₁_xderiv x hx τ).hasFDerivAt.fderiv
      exact (ContinuousOn.congr
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).continuous.comp
          hΦ₂_cont).continuousOn hcongr).intervalIntegrable
  have hIf₂_nonneg : ∀ x ∈ Ioo 0 b, 0 ≤ If₂ x := by
    intro x hx
    let Ψ : ℝ → ℝ := fun τ ↦
      (f ((x : ℂ) + (τ : ℂ) * I)).re * (I * deriv f ((x : ℂ) + (τ : ℂ) * I)).re +
        (f ((x : ℂ) + (τ : ℂ) * I)).im * (I * deriv f ((x : ℂ) + (τ : ℂ) * I)).im
    let Ψ' : ℝ → ℝ := fun τ ↦
      ‖deriv f ((x : ℂ) + (τ : ℂ) * I)‖ ^ 2 -
        ((f ((x : ℂ) + (τ : ℂ) * I)).re * (deriv (deriv f) ((x : ℂ) + (τ : ℂ) * I)).re +
          (f ((x : ℂ) + (τ : ℂ) * I)).im * (deriv (deriv f) ((x : ℂ) + (τ : ℂ) * I)).im)
    have hΨ_deriv : ∀ τ : ℝ, HasDerivAt Ψ (Ψ' τ) τ := by
      intro τ
      let w : ℂ := (x : ℂ) + (τ : ℂ) * I
      have hw : w ∈ stripSet 0 b := by rw [mem_stripSet]; simpa [w] using hx
      have hc_τ : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) I τ := by
        simpa using (Complex.ofRealCLM.hasDerivAt.mul_const I).const_add (x : ℂ)
      have hfd : HasDerivAt (fun t : ℝ ↦ f ((x : ℂ) + (t : ℂ) * I)) (deriv f w * I) τ := by
        simpa [Function.comp_def] using
          ((hf_hol.differentiableAt ((isOpen_stripSet 0 b).mem_nhds hw)).hasDerivAt).comp τ hc_τ
      have hdfd : HasDerivAt (fun t : ℝ ↦ I * deriv f ((x : ℂ) + (t : ℂ) * I))
          (-deriv (deriv f) w) τ := by
        have h1 : HasDerivAt (fun t : ℝ ↦ deriv f ((x : ℂ) + (t : ℂ) * I))
            (deriv (deriv f) w * I) τ := by
          simpa [Function.comp_def] using
            ((hdf_hol.differentiableAt ((isOpen_stripSet 0 b).mem_nhds hw)).hasDerivAt).comp
              τ hc_τ
        refine (h1.const_mul I).congr_deriv ?_
        calc I * (deriv (deriv f) w * I) = (I * I) * deriv (deriv f) w := by ring
          _ = -deriv (deriv f) w := by rw [I_mul_I, neg_one_mul]
      have hre1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hfd
      have him1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hfd
      have hre2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hdfd
      have him2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hdfd
      refine ((hre1.mul hre2).add (him1.mul him2)).congr_deriv ?_
      have hns : (deriv f w).re ^ 2 + (deriv f w).im ^ 2 = ‖deriv f w‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      dsimp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Ψ', w]
      simp only [mul_re, mul_im, I_re, I_im, neg_re, neg_im, mul_zero, mul_one, zero_sub, add_zero]
      linear_combination hns
    have hΨ'_cont : Continuous Ψ' := by
      have hw_c : Continuous fun τ : ℝ ↦ (x : ℂ) + (τ : ℂ) * I := by fun_prop
      have hw_m : MapsTo (fun τ : ℝ ↦ (x : ℂ) + (τ : ℂ) * I) univ (stripSet 0 b) :=
        fun τ _ ↦ by rw [mem_stripSet]; simpa using hx
      have c0 := hf_hol.continuousOn.comp_continuous hw_c fun τ ↦ hw_m (mem_univ τ)
      have c1 := hdf_hol.continuousOn.comp_continuous hw_c fun τ ↦ hw_m (mem_univ τ)
      have c2 := hddf_hol.continuousOn.comp_continuous hw_c fun τ ↦ hw_m (mem_univ τ)
      exact (c1.norm.pow 2).sub
        (((Complex.continuous_re.comp c0).mul (Complex.continuous_re.comp c2)).add
          ((Complex.continuous_im.comp c0).mul (Complex.continuous_im.comp c2)))
    have hΨ_int_zero : ∫ τ in (0 : ℝ)..(2 * Real.pi), Ψ' τ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hΨ_deriv τ)
        (hΨ'_cont.intervalIntegrable _ _)]
      have hper_x : (x : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I = ((x : ℂ) + ((0 : ℝ) : ℂ) * I) + c := by
        simp [c]
      dsimp only [Ψ]
      rw [hper_x, hf_per, hdf_per, sub_self]
    have hΦ₂_cont : Continuous (Φ₂ x) := by
      have hw_c : Continuous fun τ : ℝ ↦ (x : ℂ) + (τ : ℂ) * I := by fun_prop
      have hw_m : MapsTo (fun τ : ℝ ↦ (x : ℂ) + (τ : ℂ) * I) univ (stripSet 0 b) :=
        fun τ _ ↦ by rw [mem_stripSet]; simpa using hx
      have c0 := hf_hol.continuousOn.comp_continuous hw_c fun τ ↦ hw_m (mem_univ τ)
      have c1 := hdf_hol.continuousOn.comp_continuous hw_c fun τ ↦ hw_m (mem_univ τ)
      have c2 := hddf_hol.continuousOn.comp_continuous hw_c fun τ ↦ hw_m (mem_univ τ)
      exact continuous_const.mul (((c1.norm.pow 2).add
        ((Complex.continuous_re.comp c0).mul (Complex.continuous_re.comp c2))).add
        ((Complex.continuous_im.comp c0).mul (Complex.continuous_im.comp c2)))
    have hsum : If₂ x + 2 * (∫ τ in (0 : ℝ)..(2 * Real.pi), Ψ' τ) =
        ∫ τ in (0 : ℝ)..(2 * Real.pi), 4 * ‖deriv f ((x : ℂ) + (τ : ℂ) * I)‖ ^ 2 := by
      dsimp only [If₂]
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hΦ₂_cont.intervalIntegrable _ _)
          ((hΨ'_cont.const_mul 2).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      dsimp only [Φ₂, Ψ']; ring
    rw [hΨ_int_zero, mul_zero, add_zero] at hsum
    rw [hsum]
    exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ by positivity
  have hIf₁_mono : MonotoneOn If₁ (Ioo 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 b)
      (fun x hx ↦ (hIf₁_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_) fun x hx ↦ ?_
    · rw [isOpen_Ioo.interior_eq] at hx
      exact (hIf₁_deriv x hx).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioo.interior_eq] at hx
      rw [(hIf₁_deriv x hx).deriv]
      exact hIf₂_nonneg x hx
  refine ⟨fun x hx ↦ (hIf_deriv x hx).continuousAt.continuousWithinAt, ?_⟩
  intro x₁ x x₂ M hx₁ hx hx₂ hlt₁ hlt₂ hM₁ hM₂
  have hIf_cont_Icc : ∀ {u v : ℝ}, u ∈ Ioo 0 b → v ∈ Ioo 0 b → ContinuousOn If (Icc u v) :=
    fun {u v} hu hv y hy ↦
      (hIf_deriv y ⟨lt_of_lt_of_le hu.1 hy.1, lt_of_le_of_lt hy.2 hv.2⟩)
        |>.continuousAt.continuousWithinAt
  obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope If If₁ hlt₁
    (hIf_cont_Icc hx₁ hx) fun y hy ↦ hIf_deriv y ⟨lt_trans hx₁.1 hy.1, lt_trans hy.2 hx.2⟩
  obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_hasDerivAt_eq_slope If If₁ hlt₂
    (hIf_cont_Icc hx hx₂) fun y hy ↦ hIf_deriv y ⟨lt_trans hx.1 hy.1, lt_trans hy.2 hx₂.2⟩
  have hle_slope : (If x - If x₁) / (x - x₁) ≤ (If x₂ - If x) / (x₂ - x) := by
    rw [← hslope₁, ← hslope₂]
    exact hIf₁_mono ⟨lt_trans hx₁.1 hξ₁.1, lt_trans hξ₁.2 hx.2⟩
      ⟨lt_trans hx.1 hξ₂.1, lt_trans hξ₂.2 hx₂.2⟩ (lt_trans hξ₁.2 hξ₂.1).le
  have h1 : 0 < x - x₁ := sub_pos.mpr hlt₁
  have h2 : 0 < x₂ - x := sub_pos.mpr hlt₂
  have hclear := (div_le_div_iff₀ h1 h2).mp hle_slope
  nlinarith

private lemma exists_slice_lt_two_pi_add_of_layer_bound {j : ℕ} {r R : ℝ}
    (hr : 1 < r) (hR_pos : 0 < R) {h_hol : ℂ → ℂ}
    {w_b : TauCeti.W1p volume (annulusOpens 1 r) 2}
    (hw_ae_hol : TauCeti.W1p.value w_b =ᵐ[volume.restrict (openAnnulus 1 r)]
      fun z ↦ ‖h_hol z‖ - annularLinearProfile 1 r 1 R z)
    {f : ℂ → ℂ} (hf_hol : DifferentiableOn ℂ f (stripSet 0 (Real.log r)))
    (hf_bnd : ∀ x ∈ Ioo (0 : ℝ) (Real.log r), ∀ τ : ℝ,
      ‖f ((x : ℂ) + (τ : ℂ) * I)‖ ^ 2 - 1 ≤
        2 * R * |‖h_hol (Complex.exp ((x : ℂ) + (τ : ℂ) * I))‖ - Real.exp ((j : ℝ) * x)|)
    {c η ε : ℝ} (hη : 0 < η) (hsub : Ioo c (c + η) ⊆ Ioo 0 (Real.log r)) (hε : 0 < ε)
    (hw_sq : ∫ p in Ioo c (c + η) ×ˢ Ioo 0 (2 * Real.pi),
        (TauCeti.W1p.value w_b (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 ≤
      (η ^ 2 / 2) * ‖TauCeti.W1p.gradient w_b‖ ^ 2)
    (hη_grad : Real.pi * η * ‖TauCeti.W1p.gradient w_b‖ ^ 2 < (ε / (4 * R)) ^ 2)
    (hprof_close : ∀ x ∈ Ioo c (c + η),
      |(1 + (R - 1) / (r - 1) * (Real.exp x - 1)) - Real.exp ((j : ℝ) * x)| ≤
        ε / (8 * Real.pi * R)) :
    ∃ x₁ ∈ Ioo c (c + η),
      (∫ τ in (0 : ℝ)..(2 * Real.pi), ‖f ((x₁ : ℂ) + (τ : ℂ) * I)‖ ^ 2) ≤ 2 * Real.pi + ε := by
  let S : Set (ℝ × ℝ) := Ioo c (c + η) ×ˢ Ioo 0 (2 * Real.pi)
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hS_sub : S ⊆ Ioo (Real.log 1) (Real.log r) ×ˢ Ioo 0 (2 * Real.pi) := by
    rw [Real.log_one]; exact prod_mono hsub Subset.rfl
  have hS_vol : volume.real S = η * (2 * Real.pi) := by
    rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
      Real.volume_Ioo, Real.volume_Ioo, add_sub_cancel_left, sub_zero,
      ENNReal.toReal_ofReal hη.le, ENNReal.toReal_ofReal Real.two_pi_pos.le]
  have hS_fin : volume S ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨lt_top_iff_ne_top.mpr (by rw [Measure.restrict_apply_univ]; exact hS_fin)⟩
  let W : ℝ × ℝ → ℝ := fun p ↦ TauCeti.W1p.value w_b (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))
  have hW_memLp : MemLp W 2 (volume.restrict S) := by
    have h1 := memLp_comp_exp_strip' zero_lt_one hr (Lp.memLp (TauCeti.W1p.value w_b))
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h1
    exact h1.mono_measure (Measure.restrict_mono hS_sub le_rfl)
  have hW_sq_int : IntegrableOn (fun p ↦ (W p) ^ 2) S volume := by
    simpa only [IntegrableOn, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      using hW_memLp.integrable_norm_rpow (by norm_num) (by norm_num)
  have hW_abs_int : IntegrableOn (fun p ↦ |W p|) S volume := by
    simpa only [IntegrableOn, Real.norm_eq_abs] using (hW_memLp.integrable one_le_two).norm
  have hcs := cauchy_schwarz_setIntegral_mul (S := S) (f := fun _ ↦ (1 : ℝ)) (g := W)
    aestronglyMeasurable_const hW_memLp.aestronglyMeasurable (integrableOn_const hS_fin) hW_sq_int
  have h1_int_val : (∫ _ in S, (1 : ℝ) ^ 2) = 2 * Real.pi * η := by
    rw [one_pow, setIntegral_const, smul_eq_mul, mul_one, hS_vol]; ring
  have hW_abs_lt : ∫ p in S, |W p| < η * (ε / (4 * R)) := by
    have hsq_lt : (∫ p in S, |W p|) ^ 2 < (η * (ε / (4 * R))) ^ 2 := by
      have hsimp : ∫ p in S, |(1 : ℝ)| * |W p| = ∫ p in S, |W p| := by simp
      rw [hsimp, h1_int_val] at hcs
      calc (∫ p in S, |W p|) ^ 2
          ≤ (2 * Real.pi * η) * (∫ p in S, (W p) ^ 2) := hcs
        _ ≤ (2 * Real.pi * η) * ((η ^ 2 / 2) * ‖TauCeti.W1p.gradient w_b‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hw_sq (by positivity)
        _ = η ^ 2 * (Real.pi * η * ‖TauCeti.W1p.gradient w_b‖ ^ 2) := by ring
        _ < η ^ 2 * (ε / (4 * R)) ^ 2 :=
            mul_lt_mul_of_pos_left hη_grad (sq_pos_of_pos hη)
        _ = (η * (ε / (4 * R))) ^ 2 := by ring
    have hB_pos : 0 < η * (ε / (4 * R)) := mul_pos hη (div_pos hε (by positivity))
    have habs := sq_lt_sq.mp hsq_lt
    rw [abs_of_pos hB_pos] at habs
    exact (le_abs_self _).trans_lt habs
  let F : ℝ × ℝ → ℝ := fun p ↦ ‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 - 1
  have hF_cont : ContinuousOn F S := by
    refine ((hf_hol.continuousOn.comp (by fun_prop) fun p hp ↦ ?_).norm.pow 2).sub
      continuousOn_const
    rw [mem_stripSet]; simpa using hsub hp.1
  have hae_W : ∀ᵐ p ∂volume.restrict S,
      W p = ‖h_hol (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ -
        (1 + (R - 1) / (r - 1) * (Real.exp p.1 - 1)) := by
    have hae1 := ae_strip_of_ae_openAnnulus' zero_lt_one hr hw_ae_hol
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hae1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hS_sub hae1] with p hp
    simpa [W, annularLinearProfile_def, norm_exp_strip] using hp
  let U_dom : ℝ × ℝ → ℝ := fun p ↦ 2 * R * (|W p| + ε / (8 * Real.pi * R))
  have hU_int : IntegrableOn U_dom S volume :=
    (hW_abs_int.add (integrableOn_const hS_fin)).const_mul (2 * R)
  have hF_le_ae : ∀ᵐ p ∂volume.restrict S, F p ≤ U_dom p := by
    filter_upwards [hae_W, ae_restrict_mem hS_meas] with p hp ⟨hx, _⟩
    have h1 := hf_bnd p.1 (hsub hx) p.2
    have htri : |‖h_hol (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ - Real.exp ((j : ℝ) * p.1)| ≤
        |W p| + |(1 + (R - 1) / (r - 1) * (Real.exp p.1 - 1)) - Real.exp ((j : ℝ) * p.1)| := by
      rw [hp]
      exact abs_sub_le _ _ _
    calc F p ≤ 2 * R *
          |‖h_hol (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ - Real.exp ((j : ℝ) * p.1)| := h1
      _ ≤ 2 * R * (|W p| + ε / (8 * Real.pi * R)) :=
          mul_le_mul_of_nonneg_left (by linarith [hprof_close p.1 hx]) (by positivity)
  have hF_int : IntegrableOn F S volume := by
    have h1_int : IntegrableOn (fun _ : ℝ × ℝ ↦ (1 : ℝ)) S volume := integrableOn_const hS_fin
    refine Integrable.mono' (hU_int.add h1_int) (hF_cont.aestronglyMeasurable hS_meas) ?_
    filter_upwards [hF_le_ae] with p hp
    rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
    have hlo : -1 ≤ F p := by dsimp [F]; linarith [sq_nonneg ‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖]
    have hU_nn : 0 ≤ U_dom p := by dsimp [U_dom]; positivity
    exact ⟨by linarith, by linarith⟩
  have hint_S_lt : ∫ p in S, F p < η * ε := by
    calc ∫ p in S, F p ≤ ∫ p in S, U_dom p := integral_mono_ae hF_int hU_int hF_le_ae
      _ = 2 * R * ((∫ p in S, |W p|) + (∫ _ in S, ε / (8 * Real.pi * R))) := by
          dsimp [U_dom]
          rw [integral_const_mul, integral_add hW_abs_int (integrableOn_const hS_fin)]
      _ = 2 * R * (∫ p in S, |W p|) + 2 * R * (η * (2 * Real.pi) * (ε / (8 * Real.pi * R))) := by
          rw [setIntegral_const, smul_eq_mul, hS_vol]; ring
      _ < 2 * R * (η * (ε / (4 * R))) +
            2 * R * (η * (2 * Real.pi) * (ε / (8 * Real.pi * R))) := by
          gcongr
      _ = η * ε := by
          field_simp [hR_pos.ne', Real.pi_pos.ne']; ring
  by_contra hnot
  push Not at hnot
  have hslice_ge : ∀ x ∈ Ioo c (c + η),
      ε ≤ ∫ τ in Ioo 0 (2 * Real.pi), F (x, τ) := by
    intro x hx
    have hgt := hnot x hx
    have hcont_τ : Continuous fun τ : ℝ ↦ ‖f ((x : ℂ) + (τ : ℂ) * I)‖ ^ 2 := by
      have hw_m : MapsTo (fun τ : ℝ ↦ (x : ℂ) + (τ : ℂ) * I) univ (stripSet 0 (Real.log r)) :=
        fun τ _ ↦ by rw [mem_stripSet]; simpa using hsub hx
      exact (hf_hol.continuousOn.comp_continuous (by fun_prop) fun τ ↦ hw_m (mem_univ τ)).norm.pow 2
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    dsimp [F]
    rw [intervalIntegral.integral_sub (hcont_τ.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    linarith
  have hF_prod : Integrable F
      (((volume : Measure ℝ).restrict (Ioo c (c + η))).prod
        ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi)))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hfub : ∫ p in S, F p =
      ∫ x in Ioo c (c + η), ∫ τ in Ioo 0 (2 * Real.pi), F (x, τ) := by
    rw [← MeasureTheory.integral_prod F hF_prod, Measure.prod_restrict,
      ← Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
  have hge_int : η * ε ≤ ∫ p in S, F p := by
    rw [hfub]
    have hconst_c : IntegrableOn (fun _ : ℝ ↦ ε) (Ioo c (c + η)) volume :=
      integrableOn_const (by simp [Real.volume_Ioo])
    calc η * ε = ∫ _ in Ioo c (c + η), ε := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
            add_sub_cancel_left, ENNReal.toReal_ofReal hη.le]
      _ ≤ ∫ x in Ioo c (c + η), ∫ τ in Ioo 0 (2 * Real.pi), F (x, τ) :=
          setIntegral_mono_on hconst_c hF_prod.integral_prod_left measurableSet_Ioo hslice_ge
  linarith

private lemma slice_norm_sq_le_two_pi_of_boundary_decay {j : ℕ} {r R : ℝ}
    (hr : 1 < r) (hR_eq : R = r ^ j) {h_hol : ℂ → ℂ}
    {w_b : TauCeti.W1p volume (annulusOpens 1 r) 2}
    (hw0_b : w_b ∈ TauCeti.w1p0Submodule volume (annulusOpens 1 r) 2)
    (hw_ae_hol : TauCeti.W1p.value w_b =ᵐ[volume.restrict (openAnnulus 1 r)]
      fun z ↦ ‖h_hol z‖ - annularLinearProfile 1 r 1 R z)
    {f : ℂ → ℂ} (hf_hol : DifferentiableOn ℂ f (stripSet 0 (Real.log r)))
    (hf_per : ∀ w : ℂ, f (w + (2 * Real.pi : ℂ) * I) = f w)
    (hf_bnd : ∀ x ∈ Ioo (0 : ℝ) (Real.log r), ∀ τ : ℝ,
      ‖f ((x : ℂ) + (τ : ℂ) * I)‖ ^ 2 - 1 ≤
        2 * R * |‖h_hol (Complex.exp ((x : ℂ) + (τ : ℂ) * I))‖ - Real.exp ((j : ℝ) * x)|) :
    ∀ x ∈ Ioo (0 : ℝ) (Real.log r),
      (∫ τ in (0 : ℝ)..(2 * Real.pi), ‖f ((x : ℂ) + (τ : ℂ) * I)‖ ^ 2) ≤ 2 * Real.pi := by
  set b := Real.log r
  have hR_pos : 0 < R := hR_eq ▸ pow_pos (zero_lt_one.trans hr) j
  obtain ⟨_, hIf_slope⟩ := slice_norm_sq_convex_slope hf_hol hf_per
  let δ_prof : ℝ → ℝ := fun x ↦
    |(1 + (R - 1) / (r - 1) * (Real.exp x - 1)) - Real.exp ((j : ℝ) * x)|
  have hδ_cont : Continuous δ_prof := by dsimp [δ_prof]; fun_prop
  have hδ0 : δ_prof 0 = 0 := by simp [δ_prof]
  have hδb : δ_prof b = 0 := by
    dsimp [δ_prof]
    have hexp_b : Real.exp b = r := Real.exp_log (zero_lt_one.trans hr)
    have hexp_jb : Real.exp ((j : ℝ) * b) = R := by rw [Real.exp_nat_mul, hexp_b, hR_eq]
    rw [hexp_b, hexp_jb, div_mul_cancel₀ _ (sub_ne_zero.mpr hr.ne')]
    norm_num
  intro x₀ hx₀
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε₁ : 0 < ε / (8 * Real.pi * R) := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ :=
    Metric.continuousAt_iff.mp (hδ_cont.continuousAt (x := 0)) _ hε₁
  obtain ⟨δ₂, hδ₂, hδ₂_ball⟩ :=
    Metric.continuousAt_iff.mp (hδ_cont.continuousAt (x := b)) _ hε₁
  let η_g : ℝ := ((ε / (4 * R)) ^ 2 / 2) / (Real.pi * ‖TauCeti.W1p.gradient w_b‖ ^ 2 + 1)
  have hη_g_pos : 0 < η_g := by dsimp [η_g]; positivity
  let η : ℝ := min (min (x₀ / 2) ((b - x₀) / 2)) (min (min (δ₁ / 2) (δ₂ / 2)) η_g)
  have hη_pos : 0 < η :=
    lt_min (lt_min (half_pos hx₀.1) (half_pos (sub_pos.mpr hx₀.2)))
      (lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) hη_g_pos)
  have hη_lt_x₀ : η < x₀ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hx₀.1)
  have hη_lt_bx₀ : η < b - x₀ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self (sub_pos.mpr hx₀.2))
  have hη_lt_b : η < Real.log r - Real.log 1 := by
    rw [Real.log_one, sub_zero]; linarith [hx₀.1]
  have hη_grad : Real.pi * η * ‖TauCeti.W1p.gradient w_b‖ ^ 2 < (ε / (4 * R)) ^ 2 := by
    have hle : η ≤ η_g := (min_le_right _ _).trans (min_le_right _ _)
    have hmul := (le_div_iff₀ (by positivity :
      0 < Real.pi * ‖TauCeti.W1p.gradient w_b‖ ^ 2 + 1)).mp hle
    have hpos_sq : 0 < (ε / (4 * R)) ^ 2 := sq_pos_of_pos (div_pos hε (by positivity))
    nlinarith [hη_pos]
  obtain ⟨hw_lo, hw_hi⟩ := w1p0_annulus_strip_sq_bound zero_lt_one hr hw0_b hη_pos hη_lt_b
  rw [Real.log_one, zero_add] at hw_lo
  obtain ⟨x₁, hx₁_mem, hx₁_le⟩ := exists_slice_lt_two_pi_add_of_layer_bound hr hR_pos hw_ae_hol
    hf_hol hf_bnd (c := 0) hη_pos (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2, hx₀.2]⟩)
    hε (by simpa using hw_lo) hη_grad fun y hy ↦ by
      have hdist : dist y 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [hy.1])]
        have hle1 : η < δ₁ := lt_of_le_of_lt
          ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
          (half_lt_self hδ₁)
        linarith [hy.2]
      have hc := hδ₁_ball hdist
      rw [Real.dist_eq, hδ0, sub_zero, abs_of_nonneg (abs_nonneg _)] at hc
      exact hc.le
  obtain ⟨x₂, hx₂_mem, hx₂_le⟩ := exists_slice_lt_two_pi_add_of_layer_bound hr hR_pos hw_ae_hol
    hf_hol hf_bnd (c := b - η) hη_pos
    (fun y hy ↦ ⟨by linarith [hy.1, hx₀.1], by linarith [hy.2]⟩)
    hε (by simpa [sub_add_cancel] using hw_hi) hη_grad fun y hy ↦ by
      have hdist : dist y b < δ₂ := by
        rw [Real.dist_eq, abs_lt]
        have hle2 : η < δ₂ := lt_of_le_of_lt
          ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
          (half_lt_self hδ₂)
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hc := hδ₂_ball hdist
      rw [Real.dist_eq, hδb, sub_zero, abs_of_nonneg (abs_nonneg _)] at hc
      exact hc.le
  exact hIf_slope ⟨by linarith [hx₁_mem.1], by linarith [hx₁_mem.2, hx₀.2]⟩ hx₀
    ⟨by linarith [hx₂_mem.1, hx₀.1], by linarith [hx₂_mem.2]⟩
    (by linarith [hx₁_mem.2]) (by linarith [hx₂_mem.1]) hx₁_le hx₂_le

/-- **Conformal $W^{1,2}$ rotational rigidity (`\label{theoj}`, $R = r^j$)**: if
$h \in \mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, r^j))$ satisfies the weak Cauchy–Riemann
equation $Dh(z)(i) = i\,Dh(z)(1)$ almost everywhere on `openAnnulus 1 r`, then
$h(z) = e^{i\theta} z^j$ almost everywhere on `openAnnulus 1 r` for some $\theta \in \mathbb{R}$,
with no classical continuity or $C^1$ assumption on $h$. -/
public theorem ae_eq_rotate_pow_of_weak_conformal {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR_eq : R = r ^ j) {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R)
    (hcr : ∀ᵐ z ∂volume.restrict (openAnnulus 1 r),
      weakFDerivPlanar (annulusOpens 1 r) h z I =
        I * weakFDerivPlanar (annulusOpens 1 r) h z 1) :
    ∃ θ : ℝ, h =ᵐ[volume.restrict (openAnnulus 1 r)]
      fun z ↦ Complex.exp ((θ : ℂ) * I) * z ^ j := by
  rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh) with
    ⟨_, hW12, hmaps, ⟨w_b, hw0_b, hw_ae_b⟩, -⟩
  have hDh := hasWeakFDerivOn_weakFDerivPlanar ⟨_, hW12.2.choose_spec.1⟩
  have hbar_zero : TauCeti.HasWeakConjWirtingerDerivOn volume (annulusOpens 1 r) h 0 := by
    refine hDh.hasWeakConjWirtingerDerivOn.congr_ae_deriv ?_
    filter_upwards [hcr] with z hz
    simp only [Pi.zero_apply, smul_eq_mul]
    rw [hz, ← mul_assoc, I_mul_I, neg_one_mul, add_neg_cancel, mul_zero]
  obtain ⟨h_hol, hhol, hae_hol⟩ := hbar_zero.exists_differentiableOn_ae_eq
  change DifferentiableOn ℂ h_hol (openAnnulus 1 r) at hhol
  change h =ᵐ[volume.restrict (openAnnulus 1 r)] h_hol at hae_hol
  have hmaps_hol : MapsTo h_hol (openAnnulus 1 r) (closedAnnulus 1 R) :=
    mapsTo_open_of_ae_of_continuousOn (isOpen_openAnnulus 1 r)
      (isCompact_closedAnnulus 1 R).isClosed hhol.continuousOn
      (by filter_upwards [hmaps, hae_hol] with z hz heq; rwa [← heq])
  have hw_ae_hol : TauCeti.W1p.value w_b =ᵐ[volume.restrict (openAnnulus 1 r)]
      fun z ↦ ‖h_hol z‖ - annularLinearProfile 1 r 1 R z :=
    hw_ae_b.trans (hae_hol.mono fun _ heq ↦ by dsimp only; rw [heq])
  let q : ℂ → ℂ := fun z ↦ h_hol z / z ^ j
  have hq_hol : DifferentiableOn ℂ q (openAnnulus 1 r) :=
    hhol.div (differentiableOn_id.pow j) fun z hz ↦
      pow_ne_zero j (ne_zero_of_mem_openAnnulus zero_le_one hz)
  have hq_ne : ∀ z ∈ openAnnulus 1 r, q z ≠ 0 := fun z hz ↦
    div_ne_zero (norm_ne_zero_iff.mp (by linarith [(mem_closedAnnulus.mp (hmaps_hol hz)).1]))
      (pow_ne_zero j (ne_zero_of_mem_openAnnulus zero_le_one hz))
  set b := Real.log r
  have hexp_maps : MapsTo Complex.exp (stripSet 0 b) (openAnnulus 1 r) := by
    intro w hw
    rw [mem_stripSet] at hw
    rw [mem_openAnnulus, norm_exp]
    exact ⟨by simpa using Real.exp_lt_exp.mpr hw.1,
      (Real.exp_lt_exp.mpr hw.2).trans_eq (Real.exp_log (zero_lt_one.trans hr))⟩
  let g : ℂ → ℂ := fun w ↦ q (Complex.exp w)
  let g_inv : ℂ → ℂ := fun w ↦ (q (Complex.exp w))⁻¹
  have hg_hol : DifferentiableOn ℂ g (stripSet 0 b) :=
    hq_hol.comp differentiable_exp.differentiableOn hexp_maps
  have hg_inv_hol : DifferentiableOn ℂ g_inv (stripSet 0 b) :=
    hg_hol.inv fun w hw ↦ hq_ne _ (hexp_maps hw)
  have hg_per : ∀ w : ℂ, g (w + (2 * Real.pi : ℂ) * I) = g w := fun w ↦ by
    dsimp [g]; rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hg_inv_per : ∀ w : ℂ, g_inv (w + (2 * Real.pi : ℂ) * I) = g_inv w := fun w ↦ by
    dsimp [g_inv]; rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hg_bnd : ∀ x ∈ Ioo (0 : ℝ) b, ∀ τ : ℝ,
      ‖g ((x : ℂ) + (τ : ℂ) * I)‖ ^ 2 - 1 ≤
        2 * R * |‖h_hol (Complex.exp ((x : ℂ) + (τ : ℂ) * I))‖ - Real.exp ((j : ℝ) * x)| := by
    intro x hx τ
    let z : ℂ := Complex.exp ((x : ℂ) + (τ : ℂ) * I)
    have hz : z ∈ openAnnulus 1 r := hexp_maps (by rw [mem_stripSet]; simpa using hx)
    have hzn : ‖z‖ ^ j = Real.exp ((j : ℝ) * x) := by
      rw [norm_exp_strip, Real.exp_nat_mul]
    have hexp_ge1 : 1 ≤ Real.exp ((j : ℝ) * x) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg j) hx.1.le)
    have hexp_leR : Real.exp ((j : ℝ) * x) ≤ R := by
      rw [hR_eq, ← Real.exp_log (zero_lt_one.trans hr), ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2.le (Nat.cast_nonneg j))
    have hh_bnd := mem_closedAnnulus.mp (hmaps_hol hz)
    have hnorm_g : ‖g ((x : ℂ) + (τ : ℂ) * I)‖ = ‖h_hol z‖ / Real.exp ((j : ℝ) * x) := by
      dsimp [g, q, z]; rw [norm_div, norm_pow, hzn]
    rw [hnorm_g, div_pow, div_sub_one (pow_ne_zero 2 (by linarith)),
      div_le_iff₀ (sq_pos_of_pos (by linarith))]
    have hdiff : ‖h_hol z‖ ^ 2 - (Real.exp ((j : ℝ) * x)) ^ 2 ≤
        |‖h_hol z‖ - Real.exp ((j : ℝ) * x)| * (‖h_hol z‖ + Real.exp ((j : ℝ) * x)) := by
      have hid : ‖h_hol z‖ ^ 2 - (Real.exp ((j : ℝ) * x)) ^ 2 =
          (‖h_hol z‖ - Real.exp ((j : ℝ) * x)) * (‖h_hol z‖ + Real.exp ((j : ℝ) * x)) := by ring
      rw [hid]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith [hh_bnd.1])
    calc ‖h_hol z‖ ^ 2 - (Real.exp ((j : ℝ) * x)) ^ 2
        ≤ |‖h_hol z‖ - Real.exp ((j : ℝ) * x)| * (2 * R) :=
          hdiff.trans (mul_le_mul_of_nonneg_left (by linarith [hh_bnd.2]) (abs_nonneg _))
      _ = 2 * R * |‖h_hol z‖ - Real.exp ((j : ℝ) * x)| * 1 := by ring
      _ ≤ 2 * R * |‖h_hol z‖ - Real.exp ((j : ℝ) * x)| * (Real.exp ((j : ℝ) * x)) ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith)
            (mul_nonneg (by linarith [hh_bnd.1, hh_bnd.2]) (abs_nonneg _))
  have hg_inv_bnd : ∀ x ∈ Ioo (0 : ℝ) b, ∀ τ : ℝ,
      ‖g_inv ((x : ℂ) + (τ : ℂ) * I)‖ ^ 2 - 1 ≤
        2 * R * |‖h_hol (Complex.exp ((x : ℂ) + (τ : ℂ) * I))‖ - Real.exp ((j : ℝ) * x)| := by
    intro x hx τ
    let z : ℂ := Complex.exp ((x : ℂ) + (τ : ℂ) * I)
    have hz : z ∈ openAnnulus 1 r := hexp_maps (by rw [mem_stripSet]; simpa using hx)
    have hzn : ‖z‖ ^ j = Real.exp ((j : ℝ) * x) := by
      rw [norm_exp_strip, Real.exp_nat_mul]
    have hexp_ge1 : 1 ≤ Real.exp ((j : ℝ) * x) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg j) hx.1.le)
    have hexp_leR : Real.exp ((j : ℝ) * x) ≤ R := by
      rw [hR_eq, ← Real.exp_log (zero_lt_one.trans hr), ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2.le (Nat.cast_nonneg j))
    have hh_bnd := mem_closedAnnulus.mp (hmaps_hol hz)
    have hnorm_ginv : ‖g_inv ((x : ℂ) + (τ : ℂ) * I)‖ = Real.exp ((j : ℝ) * x) / ‖h_hol z‖ := by
      dsimp [g_inv, q, z]; rw [norm_inv, norm_div, norm_pow, hzn, inv_div]
    rw [hnorm_ginv, div_pow, div_sub_one (pow_ne_zero 2 (by linarith [hh_bnd.1])),
      div_le_iff₀ (sq_pos_of_pos (by linarith [hh_bnd.1]))]
    have hdiff : (Real.exp ((j : ℝ) * x)) ^ 2 - ‖h_hol z‖ ^ 2 ≤
        |‖h_hol z‖ - Real.exp ((j : ℝ) * x)| * (‖h_hol z‖ + Real.exp ((j : ℝ) * x)) := by
      have hid : (Real.exp ((j : ℝ) * x)) ^ 2 - ‖h_hol z‖ ^ 2 =
          (Real.exp ((j : ℝ) * x) - ‖h_hol z‖) * (‖h_hol z‖ + Real.exp ((j : ℝ) * x)) := by ring
      rw [hid, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith [hh_bnd.1])
    calc (Real.exp ((j : ℝ) * x)) ^ 2 - ‖h_hol z‖ ^ 2
        ≤ |‖h_hol z‖ - Real.exp ((j : ℝ) * x)| * (2 * R) :=
          hdiff.trans (mul_le_mul_of_nonneg_left (by linarith [hh_bnd.2]) (abs_nonneg _))
      _ = 2 * R * |‖h_hol z‖ - Real.exp ((j : ℝ) * x)| * 1 := by ring
      _ ≤ 2 * R * |‖h_hol z‖ - Real.exp ((j : ℝ) * x)| * ‖h_hol z‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [hh_bnd.1])
            (mul_nonneg (by linarith [hh_bnd.1, hh_bnd.2]) (abs_nonneg _))
  have hIg_le := slice_norm_sq_le_two_pi_of_boundary_decay hr hR_eq hw0_b hw_ae_hol
    hg_hol hg_per hg_bnd
  have hIginv_le := slice_norm_sq_le_two_pi_of_boundary_decay hr hR_eq hw0_b hw_ae_hol
    hg_inv_hol hg_inv_per hg_inv_bnd
  have hq_norm_one : ∀ z ∈ openAnnulus 1 r, ‖q z‖ = 1 := by
    intro z hz
    have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr (ne_zero_of_mem_openAnnulus zero_le_one hz)
    let x : ℝ := Real.log ‖z‖
    have hx : x ∈ Ioo 0 b :=
      ⟨Real.log_pos (mem_openAnnulus.mp hz).1, Real.log_lt_log hzn_pos (mem_openAnnulus.mp hz).2⟩
    let τ₀ : ℝ := if Complex.arg z < 0 then Complex.arg z + 2 * Real.pi else Complex.arg z
    have hτ₀_mem : τ₀ ∈ Icc 0 (2 * Real.pi) := by
      dsimp [τ₀]; split_ifs with hlt
      · exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩
      · push Not at hlt; exact ⟨hlt, by linarith [Complex.arg_le_pi z]⟩
    have hexp_z : Complex.exp ((x : ℂ) + (τ₀ : ℂ) * I) = z := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hzn_pos]
      have harg_eq : Complex.exp ((τ₀ : ℂ) * I) = Complex.exp ((Complex.arg z : ℂ) * I) := by
        dsimp [τ₀]; split_ifs with hlt
        · rw [ofReal_add, add_mul, Complex.exp_add, ofReal_mul, ofReal_ofNat,
            Complex.exp_two_pi_mul_I, mul_one]
        · rfl
      rw [harg_eq, Complex.norm_mul_exp_arg_mul_I z]
    let D_sq : ℝ → ℝ := fun τ ↦
      (‖g ((x : ℂ) + (τ : ℂ) * I)‖ - (‖g ((x : ℂ) + (τ : ℂ) * I)‖)⁻¹) ^ 2
    have hw_m : MapsTo (fun τ : ℝ ↦ (x : ℂ) + (τ : ℂ) * I) univ (stripSet 0 b) :=
      fun τ _ ↦ by rw [mem_stripSet]; simpa using hx
    have hg_τ_cont : Continuous fun τ : ℝ ↦ ‖g ((x : ℂ) + (τ : ℂ) * I)‖ :=
      (hg_hol.continuousOn.comp_continuous (by fun_prop) fun τ ↦ hw_m (mem_univ τ)).norm
    have hg_τ_ne : ∀ τ : ℝ, ‖g ((x : ℂ) + (τ : ℂ) * I)‖ ≠ 0 := fun τ ↦
      norm_ne_zero_iff.mpr (hq_ne _ (hexp_maps (hw_m (mem_univ τ))))
    have hD_cont : Continuous D_sq := (hg_τ_cont.sub (hg_τ_cont.inv₀ hg_τ_ne)).pow 2
    have hD_id : ∀ τ : ℝ, D_sq τ =
        ‖g ((x : ℂ) + (τ : ℂ) * I)‖ ^ 2 + ‖g_inv ((x : ℂ) + (τ : ℂ) * I)‖ ^ 2 - 2 := fun τ ↦ by
      have hne := hg_τ_ne τ
      have hginv : ‖g_inv ((x : ℂ) + (τ : ℂ) * I)‖ = (‖g ((x : ℂ) + (τ : ℂ) * I)‖)⁻¹ :=
        norm_inv _
      dsimp [D_sq]; rw [hginv]; field_simp [hne]; ring
    have hD_int_le : ∫ τ in (0 : ℝ)..(2 * Real.pi), D_sq τ ≤ 0 := by
      have h1 := hIg_le x hx
      have h2 := hIginv_le x hx
      have hg_sq_i : IntervalIntegrable (fun τ : ℝ ↦ ‖g ((x : ℂ) + (τ : ℂ) * I)‖ ^ 2)
          volume 0 (2 * Real.pi) :=
        ((continuous_pow 2).comp hg_τ_cont).intervalIntegrable _ _
      have hginv_sq_i : IntervalIntegrable (fun τ : ℝ ↦ ‖g_inv ((x : ℂ) + (τ : ℂ) * I)‖ ^ 2)
          volume 0 (2 * Real.pi) :=
        ((continuous_pow 2).comp ((hg_inv_hol.continuousOn.comp_continuous (by fun_prop)
          fun τ ↦ hw_m (mem_univ τ)).norm)).intervalIntegrable _ _
      have heq_int : ∫ τ in (0 : ℝ)..(2 * Real.pi), D_sq τ =
          (∫ τ in (0 : ℝ)..(2 * Real.pi), ‖g ((x : ℂ) + (τ : ℂ) * I)‖ ^ 2) +
            (∫ τ in (0 : ℝ)..(2 * Real.pi), ‖g_inv ((x : ℂ) + (τ : ℂ) * I)‖ ^ 2) -
            4 * Real.pi := by
        simp_rw [hD_id]
        rw [intervalIntegral.integral_sub (hg_sq_i.add hginv_sq_i) intervalIntegrable_const,
          intervalIntegral.integral_add hg_sq_i hginv_sq_i,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        ring
      linarith
    have hD_int_eq : ∫ τ in Icc 0 (2 * Real.pi), D_sq τ = 0 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
      exact le_antisymm hD_int_le
        (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)
    have hD_ae0 := (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hD_cont.integrableOn_Icc).mp hD_int_eq
    rw [← closure_Ioo Real.two_pi_pos.ne] at hτ₀_mem
    have hD_zero_open : EqOn D_sq 0 (Ioo 0 (2 * Real.pi)) :=
      Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hD_ae0)
        isOpen_Ioo hD_cont.continuousOn continuousOn_const
    have hD_zero_cl : EqOn D_sq 0 (closure (Ioo 0 (2 * Real.pi))) :=
      hD_zero_open.of_subset_closure hD_cont.continuousOn continuousOn_const subset_closure
        Subset.rfl
    have h0 := sq_eq_zero_iff.mp (hD_zero_cl hτ₀_mem)
    have hpos : 0 < ‖g ((x : ℂ) + (τ₀ : ℂ) * I)‖ :=
      norm_pos_iff.mpr (hq_ne _ (hexp_maps (hw_m (mem_univ τ₀))))
    have hmul1 : ‖g ((x : ℂ) + (τ₀ : ℂ) * I)‖ * ‖g ((x : ℂ) + (τ₀ : ℂ) * I)‖ = 1 := by
      have hm := congrArg (· * ‖g ((x : ℂ) + (τ₀ : ℂ) * I)‖) (sub_eq_zero.mp h0)
      simpa [inv_mul_cancel₀ hpos.ne'] using hm
    have hg1 : ‖g ((x : ℂ) + (τ₀ : ℂ) * I)‖ = 1 := by nlinarith
    simpa [g, hexp_z] using hg1
  have hq_deriv_zero : ∀ z ∈ openAnnulus 1 r, deriv q z = 0 := by
    intro z hz
    have hqd : HasDerivAt q (deriv q z) z :=
      (hq_hol.differentiableAt ((isOpen_openAnnulus 1 r).mem_nhds hz)).hasDerivAt
    have hline1 : HasDerivAt (fun t : ℝ ↦ ‖q (z + (t : ℂ))‖ ^ 2)
        (2 * ((q z).re * (deriv q z).re + (q z).im * (deriv q z).im)) 0 := by
      have hc : HasDerivAt (fun t : ℝ ↦ q (z + (t : ℂ))) (deriv q z) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ)) 1 0 :=
          Complex.ofRealCLM.hasDerivAt.const_add z
        have h2 : HasDerivAt q (deriv q (z + ((0 : ℝ) : ℂ))) (z + ((0 : ℝ) : ℂ)) := by
          simpa using hqd
        simpa [Function.comp_def] using h2.comp (0 : ℝ) h1
      have heq : (fun t : ℝ ↦ ‖q (z + (t : ℂ))‖ ^ 2) =
          fun t : ℝ ↦ (q (z + (t : ℂ))).re ^ 2 + (q (z + (t : ℂ))).im ^ 2 := by
        ext t; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [heq]
      refine (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hc).pow 2).add
        ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hc).pow 2)).congr_deriv ?_
      simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
        ofReal_zero, add_zero]
      ring
    have hlineI : HasDerivAt (fun t : ℝ ↦ ‖q (z + (t : ℂ) * I)‖ ^ 2)
        (2 * ((q z).re * (deriv q z * I).re + (q z).im * (deriv q z * I).im)) 0 := by
      have hc : HasDerivAt (fun t : ℝ ↦ q (z + (t : ℂ) * I)) (deriv q z * I) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ) * I) (1 * I) 0 :=
          ((Complex.ofRealCLM.hasDerivAt).mul_const I).const_add z
        have h2 : HasDerivAt q (deriv q (z + ((0 : ℝ) : ℂ) * I))
            (z + ((0 : ℝ) : ℂ) * I) := by
          simpa using hqd
        simpa [Function.comp_def] using h2.comp (0 : ℝ) h1
      have heq : (fun t : ℝ ↦ ‖q (z + (t : ℂ) * I)‖ ^ 2) =
          fun t : ℝ ↦ (q (z + (t : ℂ) * I)).re ^ 2 + (q (z + (t : ℂ) * I)).im ^ 2 := by
        ext t; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [heq]
      refine (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hc).pow 2).add
        ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hc).pow 2)).congr_deriv ?_
      simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
        ofReal_zero, zero_mul, add_zero]
      ring
    have hev1 : (fun t : ℝ ↦ ‖q (z + (t : ℂ))‖ ^ 2) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 1 := by
      filter_upwards [((isOpen_openAnnulus 1 r).preimage
        (continuous_const.add Complex.continuous_ofReal)).mem_nhds
        (by simpa using hz)] with t ht
      have ht' : z + (t : ℂ) ∈ openAnnulus 1 r := ht
      rw [hq_norm_one _ ht', one_pow]
    have hevI : (fun t : ℝ ↦ ‖q (z + (t : ℂ) * I)‖ ^ 2) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 1 := by
      filter_upwards [((isOpen_openAnnulus 1 r).preimage
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).mem_nhds
        (by simpa using hz)] with t ht
      have ht' : z + (t : ℂ) * I ∈ openAnnulus 1 r := ht
      rw [hq_norm_one _ ht', one_pow]
    have h0_1 := hline1.unique ((hasDerivAt_const 0 (1 : ℝ)).congr_of_eventuallyEq hev1)
    have h0_I := hlineI.unique ((hasDerivAt_const 0 (1 : ℝ)).congr_of_eventuallyEq hevI)
    simp only [mul_re, mul_im, I_re, I_im, mul_zero] at h0_I
    have hq_sq1 : (q z).re ^ 2 + (q z).im ^ 2 = 1 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hq_norm_one z hz, one_pow]
    apply Complex.ext <;> simp only [zero_re, zero_im]
    · have h1 : (deriv q z).re * ((q z).re ^ 2 + (q z).im ^ 2) = 0 := by
        linear_combination ((q z).re * h0_1 + (q z).im * h0_I) / 2
      rwa [hq_sq1, mul_one] at h1
    · have h2 : (deriv q z).im * ((q z).re ^ 2 + (q z).im ^ 2) = 0 := by
        linear_combination ((q z).im * h0_1 - (q z).re * h0_I) / 2
      rwa [hq_sq1, mul_one] at h2
  let z₀ : ℂ := (((1 + r) / 2 : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ openAnnulus 1 r := by
    rw [mem_openAnnulus, norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨by linarith, by linarith⟩
  have hhol_cd : ContDiffOn ℝ 1 h_hol (openAnnulus 1 r) :=
    (hhol.contDiffOn (isOpen_openAnnulus 1 r) (n := 1)).restrict_scalars ℝ
  have hang_q : ∀ z ∈ openAnnulus 1 r,
      fderiv ℝ h_hol z (I * (z / (‖z‖ : ℂ))) = ((j : ℝ) / ‖z‖ : ℝ) • (I * h_hol z) := by
    intro z hz
    have hz_ne : z ≠ 0 := ne_zero_of_mem_openAnnulus zero_le_one hz
    have hqd_z := hq_deriv_zero z hz
    have hqd : HasDerivAt q (deriv q z) z :=
      (hq_hol.differentiableAt ((isOpen_openAnnulus 1 r).mem_nhds hz)).hasDerivAt
    have hhd : HasDerivAt h_hol (deriv h_hol z) z :=
      (hhol.differentiableAt ((isOpen_openAnnulus 1 r).mem_nhds hz)).hasDerivAt
    have hdiv_d : HasDerivAt q ((deriv h_hol z * z ^ j - h_hol z * ((j : ℂ) * z ^ (j - 1))) /
        (z ^ j) ^ 2) z :=
      hhd.div (hasDerivAt_pow j z) (pow_ne_zero j hz_ne)
    have hnum_zero : deriv h_hol z * z ^ j - h_hol z * ((j : ℂ) * z ^ (j - 1)) = 0 := by
      rw [hqd_z] at hqd
      exact (div_eq_zero_iff.mp (hdiv_d.unique hqd)).resolve_right
        (pow_ne_zero 2 (pow_ne_zero j hz_ne))
    have hpow_split : z ^ j = z ^ (j - 1) * z := by
      cases j with
      | zero => omega
      | succ n => simp [pow_succ]
    have hderiv_h : deriv h_hol z = (j : ℂ) * h_hol z / z := by
      have hzm1 : z ^ (j - 1) ≠ 0 := pow_ne_zero (j - 1) hz_ne
      rw [hpow_split] at hnum_zero
      have h1 : (deriv h_hol z * z - h_hol z * (j : ℂ)) * z ^ (j - 1) = 0 := by
        linear_combination hnum_zero
      have h2 := (mul_eq_zero.mp h1).resolve_right hzm1
      rw [eq_div_iff hz_ne]; linear_combination h2
    rw [(hhd.hasFDerivAt.restrictScalars ℝ).fderiv]
    change (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv h_hol z))
      (I * (z / (‖z‖ : ℂ))) = _
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, hderiv_h,
      Complex.real_smul, ofReal_div, ofReal_natCast]
    have hzn_ne : ((‖z‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne)
    rw [smul_eq_mul]
    field_simp [hz_ne, hzn_ne]
  have heq_rad := eq_div_norm_pow_mul_zpow_of_angular_pde zero_lt_one j hhol_cd hang_q
  have hq_ray : ∀ s ∈ Ioo (1 : ℝ) r, q (s : ℂ) = q z₀ := by
    intro s hs
    have hmid : (1 + r) / 2 ∈ Ioo (1 : ℝ) r := ⟨by linarith, by linarith⟩
    have hray_d : ∀ u ∈ Ioo (1 : ℝ) r, HasDerivAt (fun t : ℝ ↦ q (t : ℂ)) 0 u := by
      intro u hu
      have hu_mem : (u : ℂ) ∈ openAnnulus 1 r := by
        rw [mem_openAnnulus, norm_real, Real.norm_of_nonneg (zero_lt_one.trans hu.1).le]; exact hu
      have hqd := (hq_hol.differentiableAt ((isOpen_openAnnulus 1 r).mem_nhds hu_mem)).hasDerivAt
      rw [hq_deriv_zero (u : ℂ) hu_mem] at hqd
      simpa [Function.comp_def] using hqd.comp u Complex.ofRealCLM.hasDerivAt
    apply Complex.ext
    · obtain ⟨_, _, hξ⟩ := domain_mvt
        (fun u hu ↦ (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
          (hray_d u hu)).hasFDerivAt.hasFDerivWithinAt)
        (convex_Ioo 1 r) hmid hs
      simpa [z₀, sub_eq_zero] using hξ
    · obtain ⟨_, _, hξ⟩ := domain_mvt
        (fun u hu ↦ (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u
          (hray_d u hu)).hasFDerivAt.hasFDerivWithinAt)
        (convex_Ioo 1 r) hmid hs
      simpa [z₀, sub_eq_zero] using hξ
  refine ⟨Complex.arg (q z₀), hae_hol.trans ?_⟩
  refine ae_restrict_of_forall_mem (isOpen_openAnnulus 1 r).measurableSet fun z hz ↦ ?_
  have hz_ne : z ≠ 0 := ne_zero_of_mem_openAnnulus zero_le_one hz
  have hqz : q z = q z₀ := by
    calc q z = (h_hol (‖z‖ : ℂ) / ((‖z‖ : ℂ) ^ j)) * z ^ j / z ^ j := by
            dsimp [q]; rw [heq_rad hz]
      _ = q (‖z‖ : ℂ) := by dsimp [q]; rw [mul_div_cancel_right₀ _ (pow_ne_zero j hz_ne)]
      _ = q z₀ := hq_ray ‖z‖ (mem_openAnnulus.mp hz)
  have hqz0_exp : Complex.exp ((Complex.arg (q z₀) : ℂ) * I) = q z₀ := by
    simpa [hq_norm_one z₀ hz₀_mem] using Complex.norm_mul_exp_arg_mul_I (q z₀)
  dsimp only
  rw [hqz0_exp, ← hqz]
  dsimp [q]
  rw [div_mul_cancel₀ _ (pow_ne_zero j hz_ne)]

end ConformalSobolevRigidity

end Papers.arxiv_2405_08902

end
