module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, Dashdondog Tsedenbayar,
   "On the real and imaginary parts of powers of the Volterra operator", arXiv:2402.09287,
   https://arxiv.org/abs/2402.09287. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09287.VolterraPowers

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Infinite-Spectrum and Extremal-Eigenvalue Theorems for $\mathrm{Re}(V^n)$ and $\mathrm{Im}(V^n)$

This module formalizes the infinite-spectrum characterizations and spectral symmetry / extremal
eigenvalue theorems from Section 2 (`\label{S:eigenvalues}`) of Ransford and Tsedenbayar's paper
on the real and imaginary parts of powers of the Volterra operator (`arXiv:2402.09287v4`).

## Main declarations

- `Papers.«arxiv-2402.09287».hasEigenvalue_imaginaryPart_volterra_iff`,
  `Papers.«arxiv-2402.09287».eigenvalues_imaginaryPart_volterra`:
  complete eigenvalue characterization
  $\sigma_p(\mathrm{Im}(V)) = \{ ((2n + 1)\pi)^{-1} : n \in \mathbb{Z} \}$ (`\ref{T:ev1}`).
- `Papers.«arxiv-2402.09287».hasEigenvalue_realPart_volterraSq_iff`,
  `Papers.«arxiv-2402.09287».eigenvalues_realPart_volterraSq`:
  complete eigenvalue characterization for $\mathrm{Re}(V^2)$ in terms of positive roots of
  $\coth t / t = 1$, positive roots of $\cot t / t = -1$, and $-((2n + 1)\pi)^{-2}$
  (`\ref{T:ev2}`).
- `Papers.«arxiv-2402.09287».hasEigenvalue_imaginaryPart_volterraPow_neg_iff`:
  symmetry of the eigenvalues of $\mathrm{Im}(V^n)$ about $0$ for every $n \ge 1$ (`\ref{T:sym}`).
- `Papers.«arxiv-2402.09287».pos_opNorm_realPart_volterraPow`,
  `Papers.«arxiv-2402.09287».hasEigenvalue_opNorm_realPart_volterraPow`,
  `Papers.«arxiv-2402.09287».eq_opNorm_of_hasEigenvalue_norm_eq_opNorm_realPart_volterraPow`:
  positivity and uniqueness of the largest-modulus eigenvalue $\|\mathrm{Re}(V^n)\|$ of
  $\mathrm{Re}(V^n)$ for every $n \ge 1$ (`\ref{T:Perron}`).

## Source correspondence

- `paper_v4.tex` (`arXiv:2402.09287v4`), Section 2
  (`\label{S:eigenvalues}`):
  - `\ref{T:ev1}` (lines 227–229): `hasEigenvalue_imaginaryPart_volterra_iff`,
    `eigenvalues_imaginaryPart_volterra`
  - `\ref{T:ev2}` (lines 232–308): `hasEigenvalue_realPart_volterraSq_iff`,
    `eigenvalues_realPart_volterraSq`
  - `\ref{T:sym}` (lines 314–323): `hasEigenvalue_imaginaryPart_volterraPow_neg_iff`
  - `\ref{T:Perron}` (lines 328–342): `pos_opNorm_realPart_volterraPow`,
    `hasEigenvalue_opNorm_realPart_volterraPow`,
    `eq_opNorm_of_hasEigenvalue_norm_eq_opNorm_realPart_volterraPow`
-/

public section

noncomputable section

namespace Papers.arxiv_2402_09287

open ComplexStarModule ContinuousLinearMap Filter MeasureTheory Set intervalIntegral
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

section CalculusAndLpHelpers

private lemma unitIccMeasure_eq' : unitIccMeasure = volume.restrict (Icc (0 : ℝ) 1) := rfl

private lemma ae_mem_unitIcc' : ∀ᵐ x ∂unitIccMeasure, x ∈ Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

private lemma integral_unitIcc_real (φ : ℝ → ℝ) :
    ∫ t, φ t ∂unitIccMeasure = ∫ t in (0 : ℝ)..(1 : ℝ), φ t := by
  rw [unitIccMeasure_eq', intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

private lemma integral_unitIcc_complex (φ : ℝ → ℂ) :
    ∫ t, φ t ∂unitIccMeasure = ∫ t in (0 : ℝ)..(1 : ℝ), φ t := by
  rw [unitIccMeasure_eq', intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

private lemma eq_zero_on_Icc_of_continuous_of_ae_eq_zero {g : ℝ → ℂ} (hg : Continuous g)
    (hae : g =ᵐ[unitIccMeasure] 0) : ∀ x ∈ Icc (0 : ℝ) 1, g x = 0 := by
  intro x hx; by_contra hne
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp (hg.continuousAt (x := x)) (‖g x‖) (norm_pos_iff.mpr hne)
  have hsub : Ioo (max 0 (x - δ / 2)) (min 1 (x + δ / 2)) ⊆ {y : ℝ | g y ≠ 0} := by
    intro y hy hgy0
    have hy1 : x - δ / 2 < y := lt_of_le_of_lt (le_max_right _ _) hy.1
    have hy2 : y < x + δ / 2 := lt_of_lt_of_le hy.2 (min_le_right _ _)
    have hlt := hball (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    rw [hgy0, dist_zero_left] at hlt; exact hlt.false
  have hlt : max 0 (x - δ / 2) < min 1 (x + δ / 2) := by
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨zero_lt_one, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have hpos : 0 < unitIccMeasure (Ioo (max 0 (x - δ / 2)) (min 1 (x + δ / 2))) := by
    rw [unitIccMeasure_eq', Measure.restrict_apply measurableSet_Ioo,
      inter_eq_self_of_subset_left
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))),
      Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
  exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hae))

private lemma eqOn_Icc_of_eqOn_Ioo {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, f x = g x) : ∀ x ∈ Icc (0 : ℝ) 1, f x = g x := by
  have hcl := (isClosed_eq hf hg).closure_subset_iff.mpr h; rwa [closure_Ioo zero_ne_one] at hcl

private lemma memLp_of_continuous {g : ℝ → ℂ} (hg : Continuous g) : MemLp g 2 unitIccMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C (ae_mem_unitIcc'.mono fun x hx ↦ hC x hx)

private def toLpCont {g : ℝ → ℂ} (hg : Continuous g) : Lp ℂ 2 unitIccMeasure :=
  (memLp_of_continuous hg).toLp g

private lemma coeFn_toLpCont {g : ℝ → ℂ} (hg : Continuous g) :
    (toLpCont hg : ℝ → ℂ) =ᵐ[unitIccMeasure] g := (memLp_of_continuous hg).coeFn_toLp

private lemma toLpCont_ne_zero {g : ℝ → ℂ} (hg : Continuous g) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hgx₀ : g x₀ ≠ 0) : toLpCont hg ≠ 0 := fun h0 ↦
  hgx₀ (eq_zero_on_Icc_of_continuous_of_ae_eq_zero hg
    ((coeFn_toLpCont hg).symm.trans (h0 ▸ Lp.coeFn_zero ℂ 2 unitIccMeasure)) x₀ hx₀)

private lemma integrable_indicator_Icc_of_lp (f : Lp ℂ 2 unitIccMeasure) :
    Integrable ((Icc (0 : ℝ) 1).indicator (f : ℝ → ℂ)) volume :=
  (integrable_indicator_iff measurableSet_Icc).mpr ((Lp.memLp f).integrable one_le_two)

private lemma intervalIntegral_indicator_Icc_left {g : ℝ → ℂ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..x, (Icc (0 : ℝ) 1).indicator g t = ∫ t in (0 : ℝ)..x, g t :=
  intervalIntegral.integral_congr fun _ ht ↦
    indicator_of_mem (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx ht) g

private lemma intervalIntegral_indicator_Icc_right {g : ℝ → ℂ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t in x..(1 : ℝ), (Icc (0 : ℝ) 1).indicator g t = ∫ t in x..(1 : ℝ), g t :=
  intervalIntegral.integral_congr fun _ ht ↦
    indicator_of_mem (uIcc_subset_Icc hx ⟨zero_le_one, le_rfl⟩ ht) g

private lemma intervalIntegral_congr_ae_unitIcc {g₁ g₂ : ℝ → ℂ}
    (hae : g₁ =ᵐ[unitIccMeasure] g₂) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : ∫ t in a..b, g₁ t = ∫ t in a..b, g₂ t :=
  intervalIntegral.integral_congr_ae (((ae_restrict_iff' measurableSet_Icc).mp hae).mono
    fun _ ht hmem ↦ ht ((uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)) hmem))

private lemma continuous_primitive_left {g : ℝ → ℂ}
    (hg : ∀ a b, IntervalIntegrable g volume a b) :
    Continuous fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, g t := intervalIntegral.continuous_primitive hg 0

private lemma continuous_primitive_right {g : ℝ → ℂ}
    (hg : ∀ a b, IntervalIntegrable g volume a b) :
    Continuous fun x : ℝ ↦ ∫ t in x..(1 : ℝ), g t := by
  have heq : (fun x : ℝ ↦ ∫ t in x..(1 : ℝ), g t) =
      fun x : ℝ ↦ (∫ t in (0 : ℝ)..(1 : ℝ), g t) - (∫ t in (0 : ℝ)..x, g t) := by
    ext x; rw [eq_sub_iff_add_eq, add_comm,
      intervalIntegral.integral_add_adjacent_intervals (hg 0 x) (hg x 1)]
  rw [heq]; exact continuous_const.sub (continuous_primitive_left hg)

private lemma hasDerivAt_primitive_left {g : ℝ → ℂ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, g t) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
    (hg.stronglyMeasurableAtFilter volume (𝓝 x)) hg.continuousAt

private lemma hasDerivAt_primitive_right {g : ℝ → ℂ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ t in u..(1 : ℝ), g t) (-g x) x :=
  intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable x 1)
    (hg.stronglyMeasurableAtFilter volume (𝓝 x)) hg.continuousAt

private lemma hasDerivAt_cexp_ofReal (c : ℂ) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (c * (u : ℂ))) (Complex.exp (c * (x : ℂ)) * c) x := by
  simpa using ((hasDerivAt_id x).ofReal_comp.const_mul c).cexp

private lemma eq_on_convex_of_hasDerivWithinAt_zero {s : Set ℝ} (hs : Convex ℝ s)
    {φ : ℝ → ℂ} (hφ : ∀ x ∈ s, HasDerivWithinAt φ 0 s x) {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) : φ x = φ y := by
  have h0 : ∀ z ∈ s, fderivWithin ℝ φ s z = 0 := fun z hz ↦ by
    by_cases huniq : UniqueDiffWithinAt ℝ s z
    · have hd := hφ z hz; rw [hasDerivWithinAt_iff_hasFDerivWithinAt] at hd
      rw [hd.fderivWithin huniq]; ext; simp
    · exact fderivWithin_zero_of_not_uniqueDiffWithinAt huniq
  exact hs.is_const_of_fderivWithin_eq_zero (fun z hz ↦ (hφ z hz).differentiableWithinAt) h0 hx hy

private lemma eq_mul_exp_on_Icc_of_hasDerivAt {h : ℝ → ℂ} {c : ℂ}
    (hh : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt h (c * h x) x) :
    ∀ x ∈ Icc (0 : ℝ) 1, h x = h 0 * Complex.exp (c * (x : ℂ)) := by
  set φ : ℝ → ℂ := fun x ↦ Complex.exp (-c * (x : ℂ)) * h x
  have hφ_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ 0 (Icc (0 : ℝ) 1) x := fun x hx ↦ by
    have hmul := (hasDerivAt_cexp_ofReal (-c) x).mul (hh x hx)
    have hzero : Complex.exp (-c * (x : ℂ)) * (-c) * h x +
        Complex.exp (-c * (x : ℂ)) * (c * h x) = 0 := by ring
    rw [hzero] at hmul; exact hmul.hasDerivWithinAt
  intro x hx
  have hxeq := eq_on_convex_of_hasDerivWithinAt_zero (convex_Icc (0 : ℝ) 1) hφ_deriv hx
    ⟨le_rfl, zero_le_one⟩
  dsimp only [φ] at hxeq
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hxeq
  calc
    h x = Complex.exp (c * (x : ℂ)) * (Complex.exp (-c * (x : ℂ)) * h x) := by
          rw [← mul_assoc, ← Complex.exp_add, show c * (x : ℂ) + -c * (x : ℂ) = 0 by ring,
            Complex.exp_zero, one_mul]
    _ = h 0 * Complex.exp (c * (x : ℂ)) := by rw [hxeq, mul_comm]

private lemma complex_exp_eq_neg_one_iff (z : ℂ) :
    Complex.exp z = -1 ↔ ∃ n : ℤ, z = (2 * (n : ℂ) + 1) * (Real.pi : ℂ) * Complex.I := by
  rw [← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩⟩ <;> linear_combination hn

end CalculusAndLpHelpers

section TheoremEv1

private def imaginaryPartVolterraCLM : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
  (ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)

private lemma imaginaryPartVolterraCLM_apply_eq_iff (f : Lp ℂ 2 unitIccMeasure) (μ : ℂ) :
    imaginaryPartVolterraCLM f = μ • f ↔
      volterraL2CLM ℂ f - (volterraL2CLM ℂ).adjoint f = (2 * Complex.I * μ) • f := by
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  change (ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f = μ • f ↔ _
  rw [imaginaryPart_coe_eq, smul_apply, sub_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg ((2 * Complex.I : ℂ) • ·) h
    rw [smul_smul, mul_inv_cancel₀ h2I, one_smul, smul_smul] at h'; exact h'
  · rw [h, smul_smul, ← mul_assoc, inv_mul_cancel₀ h2I, one_mul]

private lemma imaginaryPartVolterraCLM_ne_zero_eigenvalue {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (imaginaryPartVolterraCLM :
      Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ) : μ ≠ 0 := by
  intro hμ0; subst hμ0
  obtain ⟨f, hf_mem, hf_ne⟩ := hμ.exists_hasEigenvector
  have hfeq : imaginaryPartVolterraCLM f = (0 : ℂ) • f := Module.End.mem_eigenspace_iff.mp hf_mem
  rw [imaginaryPartVolterraCLM_apply_eq_iff] at hfeq
  set fInd : ℝ → ℂ := (Icc (0 : ℝ) 1).indicator (f : ℝ → ℂ)
  have hfInd_int : Integrable fInd volume := integrable_indicator_Icc_of_lp f
  set g₀ : ℝ → ℂ := fun x ↦ (∫ t in (0 : ℝ)..x, fInd t) - (∫ t in x..(1 : ℝ), fInd t)
  have hg₀_cont : Continuous g₀ :=
    (continuous_primitive_left fun _ _ ↦ hfInd_int.intervalIntegrable).sub
      (continuous_primitive_right fun _ _ ↦ hfInd_int.intervalIntegrable)
  have hg₀_ae : g₀ =ᵐ[unitIccMeasure] 0 := by
    have hsub_ae : ((volterraL2CLM ℂ f - (volterraL2CLM ℂ).adjoint f :
        Lp ℂ 2 unitIccMeasure) : ℝ → ℂ) =ᵐ[unitIccMeasure] 0 := by
      rw [hfeq, mul_zero, zero_smul]; exact Lp.coeFn_zero ℂ 2 unitIccMeasure
    filter_upwards [Lp.coeFn_sub (volterraL2CLM ℂ f) ((volterraL2CLM ℂ).adjoint f),
      coeFn_volterraL2CLM f, coeFn_adjoint_volterraL2CLM f, hsub_ae, ae_mem_unitIcc']
      with x hsub hV hVstar h0 hx
    dsimp only [g₀, fInd]
    rw [intervalIntegral_indicator_Icc_left hx, intervalIntegral_indicator_Icc_right hx,
      ← hV, ← hVstar, ← Pi.sub_apply, ← hsub, h0]
  have hg₀_all := eq_zero_on_Icc_of_continuous_of_ae_eq_zero hg₀_cont hg₀_ae
  have htot : ∫ t in (0 : ℝ)..(1 : ℝ), fInd t = 0 := by
    simpa [g₀, intervalIntegral.integral_same] using hg₀_all 1 ⟨zero_le_one, le_rfl⟩
  have hVf0 : volterraL2CLM ℂ f = 0 := by
    refine Lp.ext ?_
    filter_upwards [coeFn_volterraL2CLM f, Lp.coeFn_zero ℂ 2 unitIccMeasure, ae_mem_unitIcc']
      with x hV h0 hx
    rw [hV, h0, Pi.zero_apply, ← intervalIntegral_indicator_Icc_left hx]
    have hsum : (∫ t in (0 : ℝ)..x, fInd t) + (∫ t in x..(1 : ℝ), fInd t) = 0 := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        hfInd_int.intervalIntegrable hfInd_int.intervalIntegrable, htot]
    have hdiff := hg₀_all x hx; dsimp only [g₀] at hdiff
    linear_combination (hsum + hdiff) / 2
  exact hf_ne (injective_volterraL2CLM ℂ (hVf0.trans (map_zero _).symm))

/-- **Theorem `\ref{T:ev1}`** (`arXiv:2402.09287v4`, Section 2): a complex scalar $\mu$ is an
eigenvalue of $\mathrm{Im}(V)$ on $L^2([0, 1]; \mathbb{C})$ if and only if
$\mu = ((2n + 1)\pi)^{-1}$ for some $n \in \mathbb{Z}$. -/
theorem hasEigenvalue_imaginaryPart_volterra_iff (μ : ℂ) :
    Module.End.HasEigenvalue
      ((ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ ↔
    ∃ n : ℤ, μ = ((1 / ((2 * (n : ℝ) + 1) * Real.pi) : ℝ) : ℂ) := by
  change Module.End.HasEigenvalue (imaginaryPartVolterraCLM :
    Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ ↔ _
  refine ⟨fun hμ ↦ ?_, ?_⟩
  · have hμ0 : μ ≠ 0 := imaginaryPartVolterraCLM_ne_zero_eigenvalue hμ
    obtain ⟨f, hf_mem, hf_ne⟩ := hμ.exists_hasEigenvector
    have hfeq : imaginaryPartVolterraCLM f = μ • f := Module.End.mem_eigenspace_iff.mp hf_mem
    rw [imaginaryPartVolterraCLM_apply_eq_iff] at hfeq
    set c : ℂ := ((2 * Complex.I * μ)⁻¹ : ℂ)
    set fInd : ℝ → ℂ := (Icc (0 : ℝ) 1).indicator (f : ℝ → ℂ)
    have hfInd_int : Integrable fInd volume := integrable_indicator_Icc_of_lp f
    set F : ℝ → ℂ := fun x ↦ c * ((∫ t in (0 : ℝ)..x, fInd t) - (∫ t in x..(1 : ℝ), fInd t))
    have hF_cont : Continuous F :=
      continuous_const.mul ((continuous_primitive_left fun _ _ ↦ hfInd_int.intervalIntegrable).sub
        (continuous_primitive_right fun _ _ ↦ hfInd_int.intervalIntegrable))
    have hF_ae : (f : ℝ → ℂ) =ᵐ[unitIccMeasure] F := by
      have h2Iμ : (2 * Complex.I * μ : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hμ0
      have hsub_ae : ((volterraL2CLM ℂ f - (volterraL2CLM ℂ).adjoint f :
          Lp ℂ 2 unitIccMeasure) : ℝ → ℂ) =ᵐ[unitIccMeasure]
          fun x ↦ (2 * Complex.I * μ) * f x := by
        rw [hfeq]; exact Lp.coeFn_smul (2 * Complex.I * μ) f
      filter_upwards [Lp.coeFn_sub (volterraL2CLM ℂ f) ((volterraL2CLM ℂ).adjoint f),
        coeFn_volterraL2CLM f, coeFn_adjoint_volterraL2CLM f, hsub_ae, ae_mem_unitIcc']
        with x hsub hV hVstar hsmul hx
      have heq1 : (∫ t in (0 : ℝ)..x, f t) - (∫ t in x..(1 : ℝ), f t) =
          (2 * Complex.I * μ) * f x := by rw [← hV, ← hVstar, ← Pi.sub_apply, ← hsub, hsmul]
      dsimp only [F, c, fInd]
      rw [intervalIntegral_indicator_Icc_left hx, intervalIntegral_indicator_Icc_right hx,
        heq1, inv_mul_cancel_left₀ h2Iμ]
    set H : ℝ → ℂ := fun x ↦ c * ((∫ t in (0 : ℝ)..x, F t) - (∫ t in x..(1 : ℝ), F t))
    have hH_eq_F : ∀ x ∈ Icc (0 : ℝ) 1, H x = F x := fun x hx ↦ by
      dsimp only [H, F, fInd]
      rw [intervalIntegral_indicator_Icc_left hx, intervalIntegral_indicator_Icc_right hx,
        intervalIntegral_congr_ae_unitIcc hF_ae ⟨le_rfl, zero_le_one⟩ hx,
        intervalIntegral_congr_ae_unitIcc hF_ae hx ⟨zero_le_one, le_rfl⟩]
    set ω : ℂ := μ⁻¹
    have hH_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt H ((-Complex.I * ω) * H x) x := fun x hx ↦ by
      have hd := ((hasDerivAt_primitive_left hF_cont x).sub
        (hasDerivAt_primitive_right hF_cont x)).const_mul c
      have hsc : c * (F x - -F x) = (-Complex.I * ω) * H x := by
        rw [hH_eq_F x hx]; dsimp only [c, ω]
        field_simp [Complex.I_ne_zero, hμ0]
        rw [Complex.I_sq]; ring
      rwa [hsc] at hd
    have hH_exp := eq_mul_exp_on_Icc_of_hasDerivAt hH_deriv
    have hH0_ne : H 0 ≠ 0 := by
      intro hH0
      apply hf_ne
      refine Lp.ext ((hF_ae.trans ?_).trans (Lp.coeFn_zero ℂ 2 unitIccMeasure).symm)
      filter_upwards [ae_mem_unitIcc'] with x hx
      rw [Pi.zero_apply, ← hH_eq_F x hx, hH_exp x hx, hH0, zero_mul]
    have hbc : H 0 + H 1 = 0 := by dsimp only [H]; simp only [intervalIntegral.integral_same]; ring
    rw [hH_exp 1 ⟨zero_le_one, le_rfl⟩] at hbc
    obtain ⟨n, hn⟩ := (complex_exp_eq_neg_one_iff _).mp (eq_neg_of_add_eq_zero_right
      ((mul_eq_zero.mp (by simpa [mul_add] using hbc)).resolve_left hH0_ne))
    refine ⟨-n - 1, ?_⟩
    have hω_eq : ω = (((2 * ((-n - 1 : ℤ) : ℝ) + 1) * Real.pi : ℝ) : ℂ) := by
      have hmulI := congrArg (Complex.I * ·) hn
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have hsimp : Complex.I * -(Complex.I * ω) = ω := by linear_combination -ω * hI2
      rw [hsimp] at hmulI; push_cast
      linear_combination hmulI + ((2 * (n : ℂ) + 1) * (Real.pi : ℂ)) * hI2
    rw [← inv_inv μ, show μ⁻¹ = ω from rfl, hω_eq]; push_cast; rw [one_div]
  · rintro ⟨n, rfl⟩
    set ω : ℝ := (2 * (n : ℝ) + 1) * Real.pi
    have hω_ne : ω ≠ 0 := mul_ne_zero (by norm_cast; omega) Real.pi_ne_zero
    set c : ℂ := -Complex.I * (ω : ℂ)
    have hc_ne : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hω_ne)
    set g : ℝ → ℂ := fun x ↦ Complex.exp (c * (x : ℂ))
    have hg_cont : Continuous g := by fun_prop
    set f : Lp ℂ 2 unitIccMeasure := toLpCont hg_cont
    have hg_prim : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ c⁻¹ * g u) (g x) x := fun x ↦ by
      convert (hasDerivAt_cexp_ofReal c x).const_mul c⁻¹ using 1
      dsimp only [g, c]; field_simp [Complex.I_ne_zero, hω_ne]
    have hg1 : g 1 = -1 := by
      dsimp only [g, c, ω]; rw [Complex.ofReal_one, mul_one, complex_exp_eq_neg_one_iff]
      exact ⟨-n - 1, by push_cast; ring⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector
      ⟨?_, toLpCont_ne_zero hg_cont ⟨le_rfl, zero_le_one⟩ (by simp [g])⟩
    rw [Module.End.mem_eigenspace_iff]
    change imaginaryPartVolterraCLM f = ((1 / ((2 * (n : ℝ) + 1) * Real.pi) : ℝ) : ℂ) • f
    rw [imaginaryPartVolterraCLM_apply_eq_iff]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (volterraL2CLM ℂ f) ((volterraL2CLM ℂ).adjoint f),
      coeFn_volterraL2CLM f, coeFn_adjoint_volterraL2CLM f,
      Lp.coeFn_smul (2 * Complex.I * ((1 / ((2 * (n : ℝ) + 1) * Real.pi) : ℝ) : ℂ)) f,
      coeFn_toLpCont hg_cont, ae_mem_unitIcc'] with x hsub hV hVstar hsmul hf_ae hx
    rw [hsub, Pi.sub_apply, hV, hVstar, hsmul, Pi.smul_apply, smul_eq_mul,
      intervalIntegral_congr_ae_unitIcc (coeFn_toLpCont hg_cont) ⟨le_rfl, zero_le_one⟩ hx,
      intervalIntegral_congr_ae_unitIcc (coeFn_toLpCont hg_cont) hx ⟨zero_le_one, le_rfl⟩,
      hf_ae, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hg_prim u)
        (hg_cont.intervalIntegrable 0 x),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hg_prim u)
        (hg_cont.intervalIntegrable x 1)]
    rw [show g 0 = 1 by simp [g], hg1]; dsimp only [c, ω]
    push_cast; field_simp [Complex.I_ne_zero, hω_ne]; rw [Complex.I_sq]; ring

/-- **Theorem `\ref{T:ev1}` (set form)** (`arXiv:2402.09287v4`, Section 2): the set of eigenvalues
of $\mathrm{Im}(V)$ on $L^2([0, 1]; \mathbb{C})$ is
$\{ ((2n + 1)\pi)^{-1} : n \in \mathbb{Z} \}$. -/
theorem eigenvalues_imaginaryPart_volterra :
    {μ : ℂ | Module.End.HasEigenvalue
      ((ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ} =
    Set.range fun n : ℤ ↦ ((1 / ((2 * (n : ℝ) + 1) * Real.pi) : ℝ) : ℂ) := by
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_range, hasEigenvalue_imaginaryPart_volterra_iff, eq_comm]

end TheoremEv1

section TheoremEv2

private def realPartVolterraSqCLM : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
  (ℜ (volterraL2CLM ℂ ^ 2) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)

private lemma realPartVolterraSqCLM_apply_eq_iff (f : Lp ℂ 2 unitIccMeasure) (μ : ℂ) :
    realPartVolterraSqCLM f = μ • f ↔
      (volterraL2CLM ℂ ^ 2) f + ((volterraL2CLM ℂ).adjoint ^ 2) f = (2 * μ) • f := by
  change (ℜ (volterraL2CLM ℂ ^ 2) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f =
    μ • f ↔ _
  rw [realPart_coe_eq, smul_apply, add_apply,
    ← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg ((2 : ℂ) • ·) h
    rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, smul_smul] at h'; exact h'
  · rw [h, smul_smul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]

private lemma coeFn_volterraL2CLM_sq_of_primitive {f : Lp ℂ 2 unitIccMeasure}
    {F₁ : ℝ → ℂ} (hF₁ : (volterraL2CLM ℂ f : ℝ → ℂ) =ᵐ[unitIccMeasure] F₁) :
    ((volterraL2CLM ℂ ^ 2) f : ℝ → ℂ) =ᵐ[unitIccMeasure] fun x ↦ ∫ t in (0 : ℝ)..x, F₁ t := by
  rw [pow_two, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  filter_upwards [coeFn_volterraL2CLM (volterraL2CLM ℂ f), ae_mem_unitIcc'] with x hVx hx
  rw [hVx]; exact intervalIntegral_congr_ae_unitIcc hF₁ ⟨le_rfl, zero_le_one⟩ hx

private lemma coeFn_adjoint_volterraL2CLM_sq_of_primitive {f : Lp ℂ 2 unitIccMeasure}
    {G₁ : ℝ → ℂ} (hG₁ : ((volterraL2CLM ℂ).adjoint f : ℝ → ℂ) =ᵐ[unitIccMeasure] G₁) :
    (((volterraL2CLM ℂ).adjoint ^ 2) f : ℝ → ℂ) =ᵐ[unitIccMeasure]
      fun x ↦ ∫ t in x..(1 : ℝ), G₁ t := by
  rw [pow_two, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  filter_upwards [coeFn_adjoint_volterraL2CLM ((volterraL2CLM ℂ).adjoint f),
    ae_mem_unitIcc'] with x hVx hx
  rw [hVx]; exact intervalIntegral_congr_ae_unitIcc hG₁ hx ⟨zero_le_one, le_rfl⟩

private abbrev expBasis (ω A B : ℂ) (x : ℝ) : ℂ :=
  A * (Complex.exp (ω * (x : ℂ)) + Complex.exp (ω * (1 - (x : ℂ)))) +
  B * (Complex.exp (ω * (x : ℂ)) - Complex.exp (ω * (1 - (x : ℂ))))

private abbrev expBasisDeriv (ω A B : ℂ) (x : ℝ) : ℂ :=
  A * ω * (Complex.exp (ω * (x : ℂ)) - Complex.exp (ω * (1 - (x : ℂ)))) +
  B * ω * (Complex.exp (ω * (x : ℂ)) + Complex.exp (ω * (1 - (x : ℂ))))

private lemma hasDerivAt_cexp_one_sub (ω : ℂ) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (ω * (1 - (u : ℂ))))
      (Complex.exp (ω * (1 - (x : ℂ))) * (-ω)) x := by
  simpa using (((hasDerivAt_const x (1 : ℂ)).sub (hasDerivAt_id x).ofReal_comp).const_mul ω).cexp

private lemma secondOrderODE_exp_basis_on_Icc {h h₁ : ℝ → ℂ} {ω : ℂ} (hω : ω ≠ 0)
    (hh_cont : Continuous h) (hh₁_cont : Continuous h₁)
    (hh_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h₁ x) x)
    (hh₁_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt h₁ (ω ^ 2 * h x) x) :
    ∃ A B : ℂ, (∀ x ∈ Icc (0 : ℝ) 1, h x = expBasis ω A B x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, h₁ x = expBasisDeriv ω A B x) := by
  have h1st : ∀ (u : ℝ → ℂ) (c : ℂ), (∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (c * u x) x) →
      ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
        Complex.exp (-c * (x : ℂ)) * u x = Complex.exp (-c * (y : ℂ)) * u y := by
    intro u c hu x hx y hy
    refine eq_on_convex_of_hasDerivWithinAt_zero
      (φ := fun z : ℝ ↦ Complex.exp (-c * (z : ℂ)) * u z)
      (convex_Ioo (0 : ℝ) 1) (fun z hz ↦ ?_) hx hy
    have hm := (hasDerivAt_cexp_ofReal (-c) z).mul (hu z hz)
    have hz0 : Complex.exp (-c * (z : ℂ)) * (-c) * u z +
        Complex.exp (-c * (z : ℂ)) * (c * u z) = 0 := by ring
    rw [hz0] at hm; exact hm.hasDerivWithinAt
  set u : ℝ → ℂ := fun x ↦ h₁ x + ω * h x
  set v : ℝ → ℂ := fun x ↦ h₁ x - ω * h x
  have hu_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (ω * u x) x := fun x hx ↦ by
    convert (hh₁_deriv x hx).add ((hh_deriv x hx).const_mul ω) using 1; dsimp only [u]; ring
  have hv_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt v (-ω * v x) x := fun x hx ↦ by
    convert (hh₁_deriv x hx).sub ((hh_deriv x hx).const_mul ω) using 1; dsimp only [v]; ring
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set C₁ : ℂ := Complex.exp (-ω * ((1 / 2 : ℝ) : ℂ)) * u (1 / 2) / (2 * ω)
  set C₂ : ℂ := -(Complex.exp (ω * ((1 / 2 : ℝ) : ℂ)) * v (1 / 2)) / (2 * ω)
  have h2ω : (2 * ω : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hω
  have hux_eq : ∀ x ∈ Ioo (0 : ℝ) 1, u x =
      Complex.exp (ω * (x : ℂ)) *
        (Complex.exp (-ω * ((1 / 2 : ℝ) : ℂ)) * u (1 / 2)) := fun x hx ↦ by
    rw [← h1st u ω hu_deriv x hx (1 / 2) hhalf, ← mul_assoc, ← Complex.exp_add,
      show ω * (x : ℂ) + -ω * (x : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
  have hvx_eq : ∀ x ∈ Ioo (0 : ℝ) 1, v x =
      Complex.exp (-ω * (x : ℂ)) *
        (Complex.exp (ω * ((1 / 2 : ℝ) : ℂ)) * v (1 / 2)) := fun x hx ↦ by
    have hvx := h1st v (-ω) hv_deriv x hx (1 / 2) hhalf; simp only [neg_neg] at hvx
    rw [← hvx, ← mul_assoc, ← Complex.exp_add,
      show -ω * (x : ℂ) + ω * (x : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
  set A : ℂ := (C₁ + C₂ * Complex.exp (-ω)) / 2
  set B : ℂ := (C₁ - C₂ * Complex.exp (-ω)) / 2
  have hexp_split : ∀ x : ℝ, Complex.exp (ω * (1 - (x : ℂ))) =
      Complex.exp ω * Complex.exp (-ω * (x : ℂ)) := fun x ↦ by rw [← Complex.exp_add]; ring_nf
  have hexp_cancel : Complex.exp ω * Complex.exp (-ω) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  refine ⟨A, B, eqOn_Icc_of_eqOn_Ioo hh_cont (by fun_prop) fun x hx ↦ ?_,
    eqOn_Icc_of_eqOn_Ioo hh₁_cont (by fun_prop) fun x hx ↦ ?_⟩
  · have hh_x : h x = C₁ * Complex.exp (ω * (x : ℂ)) + C₂ * Complex.exp (-ω * (x : ℂ)) := by
      have huv : u x - v x = 2 * ω * h x := by dsimp only [u, v]; ring
      dsimp only [C₁, C₂]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h2ω, mul_comm _ (2 * ω),
        ← huv, hux_eq x hx, hvx_eq x hx]; ring
    dsimp only [A, B, expBasis]; rw [hh_x, hexp_split x]
    calc
      C₁ * Complex.exp (ω * (x : ℂ)) + C₂ * Complex.exp (-ω * (x : ℂ))
          = C₁ * Complex.exp (ω * (x : ℂ)) +
            C₂ * (Complex.exp ω * Complex.exp (-ω)) * Complex.exp (-ω * (x : ℂ)) := by
            rw [hexp_cancel, mul_one]
      _ = _ := by ring
  · have hh₁_x : h₁ x = C₁ * ω * Complex.exp (ω * (x : ℂ)) -
        C₂ * ω * Complex.exp (-ω * (x : ℂ)) := by
      have huv : u x + v x = 2 * h₁ x := by dsimp only [u, v]; ring
      dsimp only [C₁, C₂]; apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
      rw [← huv, hux_eq x hx, hvx_eq x hx]; field_simp [hω]; ring
    dsimp only [A, B, expBasisDeriv]; rw [hh₁_x, hexp_split x]
    calc
      C₁ * ω * Complex.exp (ω * (x : ℂ)) - C₂ * ω * Complex.exp (-ω * (x : ℂ))
          = C₁ * ω * Complex.exp (ω * (x : ℂ)) -
            C₂ * ω * (Complex.exp ω * Complex.exp (-ω)) * Complex.exp (-ω * (x : ℂ)) := by
            rw [hexp_cancel, mul_one]
      _ = _ := by ring

private lemma hasEigenvalue_realPartVolterraSq_of_exp_basis {ω A B : ℂ} (hω : ω ≠ 0)
    (hbc1 : B * (1 + Complex.exp ω) = 0)
    (hbc2 : 2 * A * (1 + Complex.exp ω) = A * ω * (Complex.exp ω - 1))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hgx₀ : expBasis ω A B x₀ ≠ 0) :
    Module.End.HasEigenvalue (realPartVolterraSqCLM :
      Module.End ℂ (Lp ℂ 2 unitIccMeasure)) (ω⁻¹ ^ 2) := by
  set g : ℝ → ℂ := expBasis ω A B
  set g₁ : ℝ → ℂ := expBasisDeriv ω A B
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hg₁_cont : Continuous g₁ := by dsimp only [g₁]; fun_prop
  set f : Lp ℂ 2 unitIccMeasure := toLpCont hg_cont
  have hd_g : ∀ x : ℝ, HasDerivAt g (g₁ x) x := fun x ↦ by
    convert (((hasDerivAt_cexp_ofReal ω x).add (hasDerivAt_cexp_one_sub ω x)).const_mul A).add
      (((hasDerivAt_cexp_ofReal ω x).sub (hasDerivAt_cexp_one_sub ω x)).const_mul B) using 1
    dsimp only [g₁]; ring
  have hd_g₁ : ∀ x : ℝ, HasDerivAt g₁ (ω ^ 2 * g x) x := fun x ↦ by
    convert (((hasDerivAt_cexp_ofReal ω x).sub
        (hasDerivAt_cexp_one_sub ω x)).const_mul (A * ω)).add
      (((hasDerivAt_cexp_ofReal ω x).add
        (hasDerivAt_cexp_one_sub ω x)).const_mul (B * ω)) using 1
    dsimp only [g]; ring
  set c : ℂ := (ω ^ 2)⁻¹
  have hc_eq : c = ω⁻¹ ^ 2 := (inv_pow ω 2).symm
  have hg_prim : ∀ u : ℝ, HasDerivAt (fun w : ℝ ↦ c * g₁ w) (g u) u := fun u ↦ by
    convert (hd_g₁ u).const_mul c using 1; dsimp only [c]; field_simp [hω]
  have hVf : (volterraL2CLM ℂ f : ℝ → ℂ) =ᵐ[unitIccMeasure] fun x ↦ c * g₁ x - c * g₁ 0 := by
    filter_upwards [coeFn_volterraL2CLM f, ae_mem_unitIcc'] with x hV hx
    rw [hV, intervalIntegral_congr_ae_unitIcc (coeFn_toLpCont hg_cont) ⟨le_rfl, zero_le_one⟩ hx,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hg_prim u)
        (hg_cont.intervalIntegrable 0 x)]
  have hVstarf : ((volterraL2CLM ℂ).adjoint f : ℝ → ℂ) =ᵐ[unitIccMeasure]
      fun x ↦ c * g₁ 1 - c * g₁ x := by
    filter_upwards [coeFn_adjoint_volterraL2CLM f, ae_mem_unitIcc'] with x hV hx
    rw [hV, intervalIntegral_congr_ae_unitIcc (coeFn_toLpCont hg_cont) hx ⟨zero_le_one, le_rfl⟩,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hg_prim u)
        (hg_cont.intervalIntegrable x 1)]
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, toLpCont_ne_zero hg_cont hx₀ hgx₀⟩
  rw [Module.End.mem_eigenspace_iff]
  change realPartVolterraSqCLM f = (ω⁻¹ ^ 2) • f
  rw [realPartVolterraSqCLM_apply_eq_iff]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add ((volterraL2CLM ℂ ^ 2) f) (((volterraL2CLM ℂ).adjoint ^ 2) f),
    coeFn_volterraL2CLM_sq_of_primitive hVf, coeFn_adjoint_volterraL2CLM_sq_of_primitive hVstarf,
    Lp.coeFn_smul (2 * ω⁻¹ ^ 2) f, coeFn_toLpCont hg_cont] with x hadd hV2 hVstar2 hsmul hf_ae
  rw [hadd, Pi.add_apply, hV2, hVstar2, hsmul, Pi.smul_apply, smul_eq_mul, hf_ae]
  have hd_left : ∀ u : ℝ,
      HasDerivAt (fun w : ℝ ↦ c * g w - c * g₁ 0 * (w : ℂ)) (c * g₁ u - c * g₁ 0) u := fun u ↦ by
    simpa only [Pi.sub_def, id_eq, Complex.ofReal_one, mul_one] using
      ((hd_g u).const_mul c).sub ((hasDerivAt_id u).ofReal_comp.const_mul (c * g₁ 0))
  have hd_right : ∀ u : ℝ,
      HasDerivAt (fun w : ℝ ↦ c * g₁ 1 * (w : ℂ) - c * g w) (c * g₁ 1 - c * g₁ u) u := fun u ↦ by
    simpa only [Pi.sub_def, id_eq, Complex.ofReal_one, mul_one] using
      ((hasDerivAt_id u).ofReal_comp.const_mul (c * g₁ 1)).sub ((hd_g u).const_mul c)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd_left u)
        ((continuous_const.mul hg₁_cont |>.sub continuous_const).intervalIntegrable 0 x),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd_right u)
        ((continuous_const.sub (continuous_const.mul hg₁_cont)).intervalIntegrable x 1)]
  simp only [Complex.ofReal_zero, mul_zero, sub_zero, Complex.ofReal_one, mul_one]
  have hg01 : g 0 + g 1 = 2 * A * (1 + Complex.exp ω) := by
    dsimp only [g, expBasis]
    simp only [Complex.ofReal_zero, mul_zero, sub_zero, Complex.exp_zero, Complex.ofReal_one,
      mul_one, sub_self]; ring
  have hg₁_sum : g₁ 0 + g₁ 1 = 2 * ω * (B * (1 + Complex.exp ω)) := by
    dsimp only [g₁, expBasisDeriv]
    simp only [Complex.ofReal_zero, mul_zero, sub_zero, Complex.exp_zero, Complex.ofReal_one,
      mul_one, sub_self]; ring
  have hg₁1_eq : g₁ 1 = A * ω * (Complex.exp ω - 1) := by
    have hdiff : g₁ 1 - g₁ 0 = 2 * A * ω * (Complex.exp ω - 1) := by
      dsimp only [g₁, expBasisDeriv]
      simp only [Complex.ofReal_zero, mul_zero, sub_zero, Complex.exp_zero, Complex.ofReal_one,
        mul_one, sub_self]; ring
    have h1 : (g₁ 0 + g₁ 1) + (g₁ 1 - g₁ 0) = 2 * g₁ 1 := by ring
    rw [hg₁_sum, hdiff, hbc1, mul_zero, zero_add] at h1
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0); linear_combination -h1
  rw [← hc_eq]
  calc
    c * g x - c * g₁ 0 * (x : ℂ) - c * g 0 + (c * g₁ 1 - c * g 1 - (c * g₁ 1 * (x : ℂ) - c * g x))
        = 2 * c * g x + c * (g₁ 1 - (g 0 + g 1) - (g₁ 0 + g₁ 1) * (x : ℂ)) := by ring
    _ = 2 * c * g x + c * (A * ω * (Complex.exp ω - 1) - 2 * A * (1 + Complex.exp ω) -
        (2 * ω * (B * (1 + Complex.exp ω))) * (x : ℂ)) := by rw [hg01, hg₁_sum, hg₁1_eq]
    _ = 2 * c * g x := by rw [hbc1, hbc2]; ring

private lemma realPartVolterraSqCLM_eigen_parameters {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (realPartVolterraSqCLM :
      Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ) :
    μ ≠ 0 ∧ ∀ {ω : ℂ}, ω ≠ 0 → ω ^ 2 = μ⁻¹ →
      ∃ A B : ℂ, (A ≠ 0 ∨ B ≠ 0) ∧
        2 * B * ω * (1 + Complex.exp ω) = 0 ∧
        2 * A * (1 + Complex.exp ω) = A * ω * (Complex.exp ω - 1) := by
  obtain ⟨f, hf_mem, hf_ne⟩ := hμ.exists_hasEigenvector
  have hfeq : realPartVolterraSqCLM f = μ • f := Module.End.mem_eigenspace_iff.mp hf_mem
  rw [realPartVolterraSqCLM_apply_eq_iff] at hfeq
  set fInd : ℝ → ℂ := (Icc (0 : ℝ) 1).indicator (f : ℝ → ℂ)
  have hfInd_int : Integrable fInd volume := integrable_indicator_Icc_of_lp f
  set F₁ : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..x, fInd t
  set G₁ : ℝ → ℂ := fun x ↦ ∫ t in x..(1 : ℝ), fInd t
  have hF₁_cont : Continuous F₁ := continuous_primitive_left fun _ _ ↦ hfInd_int.intervalIntegrable
  have hG₁_cont : Continuous G₁ := continuous_primitive_right fun _ _ ↦ hfInd_int.intervalIntegrable
  set F₂ : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..x, F₁ t
  set G₂ : ℝ → ℂ := fun x ↦ ∫ t in x..(1 : ℝ), G₁ t
  have hF₂_cont : Continuous F₂ :=
    continuous_primitive_left fun a b ↦ hF₁_cont.intervalIntegrable a b
  have hG₂_cont : Continuous G₂ :=
    continuous_primitive_right fun a b ↦ hG₁_cont.intervalIntegrable a b
  have hVf_ae : (volterraL2CLM ℂ f : ℝ → ℂ) =ᵐ[unitIccMeasure] F₁ := by
    filter_upwards [coeFn_volterraL2CLM f, ae_mem_unitIcc'] with x hV hx
    rw [hV, ← intervalIntegral_indicator_Icc_left hx]
  have hVstarf_ae : ((volterraL2CLM ℂ).adjoint f : ℝ → ℂ) =ᵐ[unitIccMeasure] G₁ := by
    filter_upwards [coeFn_adjoint_volterraL2CLM f, ae_mem_unitIcc'] with x hV hx
    rw [hV, ← intervalIntegral_indicator_Icc_right hx]
  have hF₂G₂_ae : (fun x ↦ F₂ x + G₂ x) =ᵐ[unitIccMeasure] fun x ↦ (2 * μ) * f x := by
    have hsum_ae : (((volterraL2CLM ℂ ^ 2) f + ((volterraL2CLM ℂ).adjoint ^ 2) f :
        Lp ℂ 2 unitIccMeasure) : ℝ → ℂ) =ᵐ[unitIccMeasure] fun x ↦ (2 * μ) * f x := by
      rw [hfeq]; exact Lp.coeFn_smul (2 * μ) f
    filter_upwards [Lp.coeFn_add ((volterraL2CLM ℂ ^ 2) f) (((volterraL2CLM ℂ).adjoint ^ 2) f),
      coeFn_volterraL2CLM_sq_of_primitive hVf_ae,
      coeFn_adjoint_volterraL2CLM_sq_of_primitive hVstarf_ae, hsum_ae]
      with x hadd hV2 hVstar2 hsmul
    dsimp only [F₂, G₂]
    rw [← hV2, ← hVstar2, ← Pi.add_apply, ← hadd, hsmul]
  have hμ0 : μ ≠ 0 := by
    intro h0; subst h0
    have h0_all := eq_zero_on_Icc_of_continuous_of_ae_eq_zero (hF₂_cont.add hG₂_cont)
      (by filter_upwards [hF₂G₂_ae] with x hx; simpa using hx)
    have hdiff_Icc := eqOn_Icc_of_eqOn_Ioo (hF₁_cont.sub hG₁_cont) continuous_const fun x hx ↦ by
      have hd1 : HasDerivWithinAt (fun u ↦ F₂ u + G₂ u) (F₁ x - G₁ x) (Ioo (0 : ℝ) 1) x := by
        convert ((hasDerivAt_primitive_left hF₁_cont x).add
          (hasDerivAt_primitive_right hG₁_cont x)).hasDerivWithinAt using 1
      have hd2 : HasDerivWithinAt (fun u ↦ F₂ u + G₂ u) 0 (Ioo (0 : ℝ) 1) x :=
        (hasDerivWithinAt_const x _ (0 : ℂ)).congr
          (fun y hy ↦ h0_all y (Ioo_subset_Icc_self hy)) (h0_all x (Ioo_subset_Icc_self hx))
      exact (uniqueDiffOn_Ioo (0 : ℝ) 1 x hx).eq_deriv _ hd1 hd2
    have htot : ∫ t in (0 : ℝ)..(1 : ℝ), fInd t = 0 := by
      simpa [F₁, G₁, intervalIntegral.integral_same] using hdiff_Icc 1 ⟨zero_le_one, le_rfl⟩
    have hVf0 : volterraL2CLM ℂ f = 0 := by
      refine Lp.ext ?_
      filter_upwards [hVf_ae, Lp.coeFn_zero ℂ 2 unitIccMeasure, ae_mem_unitIcc'] with x hV h0 hx
      rw [hV, h0, Pi.zero_apply]
      have hsum : F₁ x + G₁ x = 0 := by
        dsimp only [F₁, G₁]
        rw [intervalIntegral.integral_add_adjacent_intervals
          hfInd_int.intervalIntegrable hfInd_int.intervalIntegrable, htot]
      have hdiff : F₁ x - G₁ x = 0 := hdiff_Icc x hx
      linear_combination (hsum + hdiff) / 2
    exact hf_ne (injective_volterraL2CLM ℂ (hVf0.trans (map_zero _).symm))
  refine ⟨hμ0, fun {ω} hω hω_sq ↦ ?_⟩
  set c : ℂ := ((2 * μ)⁻¹ : ℂ)
  set h : ℝ → ℂ := fun x ↦ c * (F₂ x + G₂ x)
  set h₁ : ℝ → ℂ := fun x ↦ c * (F₁ x - G₁ x)
  have hh_cont : Continuous h := continuous_const.mul (hF₂_cont.add hG₂_cont)
  have hh₁_cont : Continuous h₁ := continuous_const.mul (hF₁_cont.sub hG₁_cont)
  have hh_ae : (f : ℝ → ℂ) =ᵐ[unitIccMeasure] h := by
    have h2μ : (2 * μ : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hμ0
    filter_upwards [hF₂G₂_ae] with x hx; dsimp only [h, c]; rw [hx, inv_mul_cancel_left₀ h2μ]
  have hh_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h₁ x) x := fun x _ ↦ by
    convert ((hasDerivAt_primitive_left hF₁_cont x).add
      (hasDerivAt_primitive_right hG₁_cont x)).const_mul c using 1
  have hh₁_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt h₁ (ω ^ 2 * h x) x := fun x hx ↦ by
    have hd0 := ((hasDerivAt_primitive_left hh_cont x).sub
      (hasDerivAt_primitive_right hh_cont x)).const_mul c
    have hsc : c * (h x - -h x) = ω ^ 2 * h x := by
      rw [hω_sq]; dsimp only [c]; field_simp [hμ0]; ring
    rw [hsc] at hd0
    refine hd0.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    have huIcc : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
    change h₁ u = c * ((∫ t in (0 : ℝ)..u, h t) - ∫ t in u..(1 : ℝ), h t)
    dsimp only [h₁, F₁, G₁, fInd]
    rw [intervalIntegral_indicator_Icc_left huIcc, intervalIntegral_indicator_Icc_right huIcc,
      intervalIntegral_congr_ae_unitIcc hh_ae ⟨le_rfl, zero_le_one⟩ huIcc,
      intervalIntegral_congr_ae_unitIcc hh_ae huIcc ⟨zero_le_one, le_rfl⟩]
  obtain ⟨A, B, hh_form, hh₁_form⟩ :=
    secondOrderODE_exp_basis_on_Icc hω hh_cont hh₁_cont hh_deriv hh₁_deriv
  have hbc_a : 2 * B * ω * (1 + Complex.exp ω) = 0 := by
    have h01 : h₁ 0 + h₁ 1 = 0 := by
      dsimp only [h₁, F₁, G₁]; simp only [intervalIntegral.integral_same]; ring
    rw [hh₁_form 0 ⟨le_rfl, zero_le_one⟩, hh₁_form 1 ⟨zero_le_one, le_rfl⟩] at h01
    dsimp only [expBasisDeriv] at h01
    simp only [Complex.ofReal_zero, mul_zero, sub_zero, Complex.exp_zero, Complex.ofReal_one,
      mul_one, sub_self] at h01
    linear_combination h01
  have hbc_b : 2 * A * (1 + Complex.exp ω) = A * ω * (Complex.exp ω - 1) := by
    have hFG_const : ∀ t : ℝ, F₁ t + G₁ t = ∫ s in (0 : ℝ)..(1 : ℝ), fInd s := fun t ↦ by
      dsimp only [F₁, G₁]
      rw [intervalIntegral.integral_add_adjacent_intervals
        hfInd_int.intervalIntegrable hfInd_int.intervalIntegrable]
    have h01 : h 0 + h 1 = (1 / 2 : ℂ) * (h₁ 1 - h₁ 0) := by
      dsimp only [h, h₁, F₂, G₂, F₁, G₁]; simp only [intervalIntegral.integral_same]
      calc
        c * (0 + ∫ t in (0 : ℝ)..(1 : ℝ), G₁ t) + c * ((∫ t in (0 : ℝ)..(1 : ℝ), F₁ t) + 0)
            = c * ∫ t in (0 : ℝ)..(1 : ℝ), (F₁ t + G₁ t) := by
              rw [zero_add, add_zero, ← mul_add, add_comm,
                ← intervalIntegral.integral_add (hF₁_cont.intervalIntegrable 0 1)
                  (hG₁_cont.intervalIntegrable 0 1)]
        _ = c * ∫ s in (0 : ℝ)..(1 : ℝ), fInd s := by
              simp only [hFG_const, intervalIntegral.integral_const, sub_zero, one_smul]
        _ = (1 / 2 : ℂ) * (c * ((∫ s in (0 : ℝ)..(1 : ℝ), fInd s) - 0) -
              c * (0 - ∫ s in (0 : ℝ)..(1 : ℝ), fInd s)) := by ring
    rw [hh_form 0 ⟨le_rfl, zero_le_one⟩, hh_form 1 ⟨zero_le_one, le_rfl⟩,
      hh₁_form 0 ⟨le_rfl, zero_le_one⟩, hh₁_form 1 ⟨zero_le_one, le_rfl⟩] at h01
    dsimp only [expBasis, expBasisDeriv] at h01
    simp only [Complex.ofReal_zero, mul_zero, sub_zero, Complex.exp_zero, Complex.ofReal_one,
      mul_one, sub_self] at h01
    linear_combination h01
  refine ⟨A, B, ?_, hbc_a, hbc_b⟩
  by_contra! hAB; obtain ⟨rfl, rfl⟩ := hAB
  exact hf_ne (Lp.ext ((hh_ae.trans (by
    filter_upwards [ae_mem_unitIcc'] with x hx; rw [hh_form x hx]; simp [expBasis])).trans
    (Lp.coeFn_zero ℂ 2 unitIccMeasure).symm))

/-- **Theorem `\ref{T:ev2}`** (`arXiv:2402.09287v4`, Section 2): a complex scalar $\mu$ is an
eigenvalue of $\mathrm{Re}(V^2)$ on $L^2([0, 1]; \mathbb{C})$ if and only if
$\mu = 1 / (4 t^2)$ with $t > 0$ and $\coth t / t = 1$,
$\mu = -1 / (4 t^2)$ with $t > 0$ and $\cot t / t = -1$, or
$\mu = -1 / ((2n + 1)^2 \pi^2)$ for some $n \in \mathbb{Z}$. -/
theorem hasEigenvalue_realPart_volterraSq_iff (μ : ℂ) :
    Module.End.HasEigenvalue
      ((ℜ (volterraL2CLM ℂ ^ 2) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ ↔
    (∃ t : ℝ, 0 < t ∧ Real.cosh t / Real.sinh t / t = 1 ∧
      μ = ((1 / (4 * t ^ 2) : ℝ) : ℂ)) ∨
    (∃ t : ℝ, 0 < t ∧ Real.cos t / Real.sin t / t = -1 ∧
      μ = ((-1 / (4 * t ^ 2) : ℝ) : ℂ)) ∨
    (∃ n : ℤ, μ = ((-1 / (((2 * (n : ℝ) + 1) ^ 2) * Real.pi ^ 2) : ℝ) : ℂ)) := by
  change Module.End.HasEigenvalue (realPartVolterraSqCLM :
    Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ ↔ _
  refine ⟨fun hμ ↦ ?_, fun hdisj ↦ ?_⟩
  · have hμ_im : μ.im = 0 :=
      (eigenvalue_real_and_abs_le_opNorm_of_isSelfAdjoint (isSelfAdjoint_realPart_coe _) hμ).1
    obtain ⟨hμ0, hparams⟩ := realPartVolterraSqCLM_eigen_parameters hμ
    rcases lt_or_gt_of_ne (fun hre ↦ hμ0 (Complex.ext hre hμ_im)) with hneg | hpos
    · right
      have hneg' : 0 < -μ.re := neg_pos.mpr hneg
      set t : ℝ := (2 * Real.sqrt (-μ.re))⁻¹
      have ht : 0 < t := inv_pos.mpr (mul_pos two_pos (Real.sqrt_pos.mpr hneg'))
      have hμ_eq : μ = ((-1 / (4 * t ^ 2) : ℝ) : ℂ) := by
        apply Complex.ext _ (by rw [hμ_im, Complex.ofReal_im])
        simp only [Complex.ofReal_re]; dsimp only [t]
        have hsq : Real.sqrt (-μ.re) ^ 2 = -μ.re := Real.sq_sqrt hneg'.le
        field_simp [hneg'.ne']; linear_combination 4 * hsq
      clear_value t
      set ω : ℂ := ((2 * t : ℝ) : ℂ) * Complex.I
      have hω : ω ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
      have hω_sq : ω ^ 2 = μ⁻¹ := by
        rw [hμ_eq]; dsimp only [ω]; push_cast; field_simp [ht.ne']; rw [Complex.I_sq]; ring
      obtain ⟨A, B, hAB, hbc1, hbc2⟩ := hparams hω hω_sq
      by_cases hB : B = 0
      · left
        have hbc2' : 2 * (1 + Complex.exp ω) = ω * (Complex.exp ω - 1) :=
          mul_left_cancel₀ (hAB.resolve_right (not_not.mpr hB)) (by linear_combination hbc2)
        have hexpω : Complex.exp ω =
            ((Real.cos (2 * t) : ℝ) : ℂ) + ((Real.sin (2 * t) : ℝ) : ℂ) * Complex.I := by
          dsimp only [ω]; rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        rw [hexpω] at hbc2'
        have hre := congrArg Complex.re hbc2'; have him := congrArg Complex.im hbc2'
        simp only [ω, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.sub_re, Complex.one_re, Complex.add_im,
          Complex.mul_im, Complex.sub_im, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat,
          Real.cos_two_mul, Real.sin_two_mul] at hre him
        have hprod1 : Real.cos t * (Real.cos t + t * Real.sin t) = 0 := by
          linear_combination hre / 4
        have hprod2 : Real.sin t * (Real.cos t + t * Real.sin t) = 0 := by
          linear_combination him / 4 + t * (Real.sin_sq_add_cos_sq t)
        have hlin : Real.cos t + t * Real.sin t = 0 := by
          by_contra hne
          have h1 := Real.sin_sq_add_cos_sq t
          rw [(mul_eq_zero.mp hprod2).resolve_right hne,
            (mul_eq_zero.mp hprod1).resolve_right hne] at h1; norm_num at h1
        have hsin_ne : Real.sin t ≠ 0 := by
          intro hs0; rw [hs0, mul_zero, add_zero] at hlin
          have h1 := Real.sin_sq_add_cos_sq t; rw [hs0, hlin] at h1; norm_num at h1
        refine ⟨t, ht, ?_, hμ_eq⟩
        rw [div_eq_iff ht.ne', div_eq_iff hsin_ne]; linear_combination hlin
      · right
        obtain ⟨n, hn⟩ := (complex_exp_eq_neg_one_iff _).mp (eq_neg_of_add_eq_zero_right
          ((mul_eq_zero.mp hbc1).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hB) hω)))
        refine ⟨n, ?_⟩
        have hω2 : ω ^ 2 = ((-(((2 * (n : ℝ) + 1) ^ 2) * Real.pi ^ 2) : ℝ) : ℂ) := by
          rw [hn]; push_cast; rw [mul_pow, Complex.I_sq]; ring
        have hden : (((2 * (n : ℝ) + 1) ^ 2) * Real.pi ^ 2) ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 (by norm_cast; omega)) (pow_ne_zero 2 Real.pi_ne_zero)
        rw [← inv_inv μ, show μ⁻¹ = ω ^ 2 from hω_sq.symm, hω2]; push_cast; field_simp [hden]
    · left
      set t : ℝ := (2 * Real.sqrt μ.re)⁻¹
      have ht : 0 < t := inv_pos.mpr (mul_pos two_pos (Real.sqrt_pos.mpr hpos))
      have hμ_eq : μ = ((1 / (4 * t ^ 2) : ℝ) : ℂ) := by
        apply Complex.ext _ (by rw [hμ_im, Complex.ofReal_im])
        simp only [Complex.ofReal_re]; dsimp only [t]
        have hsq : Real.sqrt μ.re ^ 2 = μ.re := Real.sq_sqrt hpos.le
        field_simp [hpos.ne']; linear_combination -4 * hsq
      clear_value t
      set ω : ℂ := ((2 * t : ℝ) : ℂ)
      have hω : ω ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hω_sq : ω ^ 2 = μ⁻¹ := by
        rw [hμ_eq]; dsimp only [ω]; push_cast; field_simp [ht.ne']; norm_num
      obtain ⟨A, B, hAB, hbc1, hbc2⟩ := hparams hω hω_sq
      have h1exp_ne : 1 + Complex.exp ω ≠ 0 := by
        intro h0; have hre := congrArg Complex.re h0
        dsimp only [ω] at hre; rw [← Complex.ofReal_exp] at hre
        simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
        linarith [Real.exp_pos (2 * t)]
      have hB : B = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hbc1).resolve_right
          h1exp_ne)).resolve_right hω)).resolve_left two_ne_zero
      have hbc2' : 2 * (1 + Complex.exp ω) = ω * (Complex.exp ω - 1) :=
        mul_left_cancel₀ (hAB.resolve_right (not_not.mpr hB)) (by linear_combination hbc2)
      have hre := congrArg Complex.re hbc2'
      dsimp only [ω] at hre; rw [← Complex.ofReal_exp] at hre
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.one_re, Complex.sub_re, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, sub_zero] at hre
      refine ⟨t, ht, ?_, hμ_eq⟩
      have hsinh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
      have hexp2 : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [two_mul, Real.exp_add, sq]
      rw [hexp2] at hre
      rw [div_eq_iff ht.ne', div_eq_iff hsinh.ne', one_mul, Real.cosh_eq, Real.sinh_eq,
        Real.exp_neg]
      apply mul_right_cancel₀ (mul_ne_zero two_ne_zero (Real.exp_ne_zero t))
      have h1 : (Real.exp t + (Real.exp t)⁻¹) / 2 * (2 * Real.exp t) = 1 + Real.exp t ^ 2 := by
        ring_nf; rw [mul_inv_cancel₀ (Real.exp_ne_zero t)]
      have h2 : t * ((Real.exp t - (Real.exp t)⁻¹) / 2) * (2 * Real.exp t) =
          t * (Real.exp t ^ 2 - 1) := by
        ring_nf
        rw [mul_assoc t (Real.exp t) (Real.exp t)⁻¹, mul_inv_cancel₀ (Real.exp_ne_zero t)]; ring
      rw [h1, h2]; linarith
  · rcases hdisj with ⟨t, ht, hcoth, rfl⟩ | ⟨t, ht, hcot, rfl⟩ | ⟨n, rfl⟩
    · set ω : ℂ := ((2 * t : ℝ) : ℂ)
      have hω : ω ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hω_inv : ω⁻¹ ^ 2 = ((1 / (4 * t ^ 2) : ℝ) : ℂ) := by
        dsimp only [ω]; push_cast; field_simp [ht.ne']; norm_num
      rw [← hω_inv]
      refine hasEigenvalue_realPartVolterraSq_of_exp_basis (A := 1) (B := 0) hω (by simp)
        ?_ ⟨le_rfl, zero_le_one⟩ ?_
      · simp only [mul_one, one_mul]; dsimp only [ω]; rw [← Complex.ofReal_exp]; norm_cast
        have hsinh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
        rw [div_eq_iff ht.ne', div_eq_iff hsinh.ne', one_mul, Real.cosh_eq, Real.sinh_eq,
          Real.exp_neg] at hcoth
        have hexp2 : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [two_mul, Real.exp_add, sq]
        have hcle := congrArg (· * (2 * Real.exp t)) hcoth
        field_simp [Real.exp_ne_zero t] at hcle
        rw [hexp2]; linear_combination 2 * hcle
      · dsimp only [expBasis, ω]
        simp only [Complex.ofReal_zero, mul_zero, sub_zero, Complex.exp_zero,
          mul_one, zero_mul, add_zero]
        rw [← Complex.ofReal_exp]; norm_cast; linarith [Real.exp_pos (2 * t)]
    · set ω : ℂ := ((2 * t : ℝ) : ℂ) * Complex.I
      have hω : ω ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
      have hω_inv : ω⁻¹ ^ 2 = ((-1 / (4 * t ^ 2) : ℝ) : ℂ) := by
        dsimp only [ω]; push_cast; field_simp [ht.ne', Complex.I_ne_zero]; rw [Complex.I_sq]; ring
      have hsin_ne : Real.sin t ≠ 0 := fun hs0 ↦ by
        rw [hs0, div_zero, zero_div] at hcot; norm_num at hcot
      have hlin : Real.cos t = -t * Real.sin t := by
        rw [div_eq_iff ht.ne', div_eq_iff hsin_ne] at hcot; linarith
      have hexpω : Complex.exp ω =
          ((Real.cos (2 * t) : ℝ) : ℂ) + ((Real.sin (2 * t) : ℝ) : ℂ) * Complex.I := by
        dsimp only [ω]; rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      rw [← hω_inv]
      refine hasEigenvalue_realPartVolterraSq_of_exp_basis (A := 1) (B := 0) hω (by simp)
        ?_ ⟨le_rfl, zero_le_one⟩ ?_
      · simp only [mul_one, one_mul]; rw [hexpω]; apply Complex.ext
        · simp only [ω, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.re_ofNat,
            Complex.im_ofNat, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.sub_im,
            Real.cos_two_mul, Real.sin_two_mul, hlin]; ring
        · simp only [ω, Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.re_ofNat,
            Complex.im_ofNat, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
            Complex.sub_re, Real.cos_two_mul, Real.sin_two_mul]
          simp only [hlin]
          linear_combination
            -4 * t * (Real.sin_sq_add_cos_sq t) + 4 * t * (Real.cos t - t * Real.sin t) * hlin
      · dsimp only [expBasis]
        simp only [Complex.ofReal_zero, mul_zero, sub_zero, Complex.exp_zero,
          mul_one, zero_mul, add_zero]
        intro h0; have hre := congrArg Complex.re h0; rw [hexpω] at hre
        simp only [Complex.add_re, Complex.one_re, Complex.one_im, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
          Real.cos_two_mul, hlin] at hre
        ring_nf at hre
        rcases mul_eq_zero.mp hre with h0' | h2
        · rcases mul_eq_zero.mp h0' with ht2 | hsin0
          · exact ht.ne' (sq_eq_zero_iff.mp ht2)
          · exact hsin_ne (sq_eq_zero_iff.mp hsin0)
        · norm_num at h2
    · set ω : ℂ := (2 * (n : ℂ) + 1) * (Real.pi : ℂ) * Complex.I
      have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_cast; omega)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hexpω : Complex.exp ω = -1 := (complex_exp_eq_neg_one_iff ω).mpr ⟨n, rfl⟩
      have hω_inv : ω⁻¹ ^ 2 = ((-1 / (((2 * (n : ℝ) + 1) ^ 2) * Real.pi ^ 2) : ℝ) : ℂ) := by
        dsimp only [ω]
        have hden : (((2 * (n : ℝ) + 1) ^ 2) * Real.pi ^ 2) ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 (by norm_cast; omega)) (pow_ne_zero 2 Real.pi_ne_zero)
        push_cast; field_simp [hden, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
      rw [← hω_inv]
      refine hasEigenvalue_realPartVolterraSq_of_exp_basis (A := 0) (B := 1) hω
        (by rw [hexpω]; ring) (by simp) ⟨le_rfl, zero_le_one⟩ ?_
      dsimp only [expBasis]; simp [hexpω]

/-- **Theorem `\ref{T:ev2}` (set form)** (`arXiv:2402.09287v4`, Section 2): the set of eigenvalues
of $\mathrm{Re}(V^2)$ on $L^2([0, 1]; \mathbb{C})$ is the union of
$\{ 1 / (4 t^2) : t > 0,\, \coth t / t = 1 \}$,
$\{ -1 / (4 t^2) : t > 0,\, \cot t / t = -1 \}$, and
$\{ -1 / ((2n + 1)^2 \pi^2) : n \in \mathbb{Z} \}$. -/
theorem eigenvalues_realPart_volterraSq :
    {μ : ℂ | Module.End.HasEigenvalue
      ((ℜ (volterraL2CLM ℂ ^ 2) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ} =
    {μ : ℂ | ∃ t : ℝ, 0 < t ∧ Real.cosh t / Real.sinh t / t = 1 ∧
      μ = ((1 / (4 * t ^ 2) : ℝ) : ℂ)} ∪
    {μ : ℂ | ∃ t : ℝ, 0 < t ∧ Real.cos t / Real.sin t / t = -1 ∧
      μ = ((-1 / (4 * t ^ 2) : ℝ) : ℂ)} ∪
    Set.range fun n : ℤ ↦ ((-1 / (((2 * (n : ℝ) + 1) ^ 2) * Real.pi ^ 2) : ℝ) : ℂ) := by
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_range, hasEigenvalue_realPart_volterraSq_iff,
    or_assoc, eq_comm]

end TheoremEv2

section TheoremSym

private def unitIccRevCLM : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
  (unitIccRevLIE ℂ).toContinuousLinearEquiv.toContinuousLinearMap

private lemma unitIccRevCLM_mul_self : unitIccRevCLM * unitIccRevCLM = 1 := by
  ext f; simp [unitIccRevCLM]

private lemma unitIccRevCLM_conj_volterraPow (n : ℕ) :
    unitIccRevCLM * (volterraL2CLM ℂ ^ n) * unitIccRevCLM = (volterraL2CLM ℂ).adjoint ^ n := by
  induction n with
  | zero => simp [unitIccRevCLM_mul_self]
  | succ k ih =>
    have h1 : unitIccRevCLM * volterraL2CLM ℂ * unitIccRevCLM = (volterraL2CLM ℂ).adjoint := by
      have h := unitIccRevLIE_conj_volterraL2CLM ℂ
      rw [unitIccRevLIE_symm] at h
      simpa [unitIccRevCLM, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using h
    calc
      unitIccRevCLM * (volterraL2CLM ℂ ^ (k + 1)) * unitIccRevCLM
          = (unitIccRevCLM * (volterraL2CLM ℂ ^ k) * unitIccRevCLM) *
              (unitIccRevCLM * volterraL2CLM ℂ * unitIccRevCLM) := by
            rw [pow_succ, ← mul_assoc, ← mul_assoc, ← mul_assoc,
              mul_assoc (unitIccRevCLM * (volterraL2CLM ℂ ^ k)) unitIccRevCLM unitIccRevCLM,
              unitIccRevCLM_mul_self, mul_one]
      _ = (volterraL2CLM ℂ).adjoint ^ (k + 1) := by rw [ih, h1, ← pow_succ]

private lemma unitIccRevCLM_conj_adjointVolterraPow (n : ℕ) :
    unitIccRevCLM * ((volterraL2CLM ℂ).adjoint ^ n) * unitIccRevCLM = volterraL2CLM ℂ ^ n := by
  rw [← unitIccRevCLM_conj_volterraPow n, ← mul_assoc, ← mul_assoc, unitIccRevCLM_mul_self,
    one_mul, mul_assoc, unitIccRevCLM_mul_self, mul_one]

private lemma unitIccRevCLM_conj_imaginaryPart_volterraPow (n : ℕ) :
    unitIccRevCLM *
      (ℑ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) *
      unitIccRevCLM =
    -(ℑ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [imaginaryPart_coe_eq, ← ContinuousLinearMap.star_eq_adjoint, star_pow,
    ContinuousLinearMap.star_eq_adjoint]
  have h1 := congrArg (fun T ↦ T v) (unitIccRevCLM_conj_volterraPow n)
  have h2 := congrArg (fun T ↦ T v) (unitIccRevCLM_conj_adjointVolterraPow n)
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
    sub_apply, neg_apply] at h1 h2 ⊢
  rw [map_smul, map_sub, h1, h2, ← neg_sub, smul_neg]

/-- **Theorem `\ref{T:sym}`** (`arXiv:2402.09287v4`, Section 2): for every $n \ge 1$, the
eigenvalues of $\mathrm{Im}(V^n)$ on $L^2([0, 1]; \mathbb{C})$ are symmetric about $0$. -/
theorem hasEigenvalue_imaginaryPart_volterraPow_neg_iff {n : ℕ} (_hn : 1 ≤ n) (μ : ℂ) :
    Module.End.HasEigenvalue
      ((ℑ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) (-μ) ↔
    Module.End.HasEigenvalue
      ((ℑ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ := by
  obtain ⟨U, hU⟩ : ∃ U : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure,
      U = unitIccRevCLM := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure,
      S = (ℑ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :=
    ⟨_, rfl⟩
  have hU2 : ∀ w : Lp ℂ 2 unitIccMeasure, U (U w) = w := fun w ↦ by
    rw [hU]
    have h := congrArg (fun T ↦ T w) unitIccRevCLM_mul_self
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using h
  have hconj_S : ∀ v : Lp ℂ 2 unitIccMeasure, U (S (U v)) = -(S v) := fun v ↦ by
    rw [hU, hS]
    have h := congrArg (fun T ↦ T v) (unitIccRevCLM_conj_imaginaryPart_volterraPow n)
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, neg_apply] using h
  rw [← hS]
  have hstep : ∀ ν : ℂ,
      Module.End.HasEigenvalue (S : Module.End ℂ (Lp ℂ 2 unitIccMeasure)) ν →
      Module.End.HasEigenvalue (S : Module.End ℂ (Lp ℂ 2 unitIccMeasure)) (-ν) := by
    intro ν hν
    obtain ⟨v, hv_mem, hv_ne⟩ := hν.exists_hasEigenvector
    have hSv : S v = ν • v := Module.End.mem_eigenspace_iff.mp hv_mem
    have hUv_ne : U v ≠ 0 := fun h0 ↦ hv_ne (by rw [← hU2 v, h0, map_zero])
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hUv_ne⟩
    rw [Module.End.mem_eigenspace_iff]
    have hconj := hconj_S v
    rw [hSv] at hconj
    have hconj2 : U (U (S (U v))) = U (-(ν • v)) := congrArg U hconj
    rw [hU2 (S (U v)), map_neg, map_smul] at hconj2
    exact hconj2.trans (neg_smul ν (U v)).symm
  exact ⟨fun h ↦ neg_neg μ ▸ hstep (-μ) h, hstep μ⟩

end TheoremSym

section TheoremPerron

private lemma memLp_absLp (f : Lp ℂ 2 unitIccMeasure) :
    MemLp (fun x : ℝ ↦ ((‖f x‖ : ℝ) : ℂ)) 2 unitIccMeasure := by
  have hf := Lp.memLp f
  rw [MemLp] at hf ⊢
  rwa [eLpNorm_congr_norm_ae
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f).norm)
    (Lp.aestronglyMeasurable f)
    (.of_forall fun x ↦ by rw [Complex.norm_real, Real.norm_eq_abs, abs_norm])]

private def absLp (f : Lp ℂ 2 unitIccMeasure) : Lp ℂ 2 unitIccMeasure :=
  MemLp.toLp (fun x : ℝ ↦ ((‖f x‖ : ℝ) : ℂ)) (memLp_absLp f)

private lemma coeFn_absLp (f : Lp ℂ 2 unitIccMeasure) :
    (absLp f : ℝ → ℂ) =ᵐ[unitIccMeasure] fun x : ℝ ↦ ((‖f x‖ : ℝ) : ℂ) :=
  MemLp.coeFn_toLp (memLp_absLp f)

private lemma norm_absLp (f : Lp ℂ 2 unitIccMeasure) : ‖absLp f‖ = ‖f‖ := by
  simp only [Lp.norm_def]; congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (absLp f)) (Lp.aestronglyMeasurable f) ?_
  filter_upwards [coeFn_absLp f] with x hx
  rw [hx, Complex.norm_real, Real.norm_eq_abs, abs_norm]

private abbrev kReal (n : ℕ) (x t : ℝ) : ℝ := |x - t| ^ (n - 1) / ((n - 1).factorial : ℝ)

private lemma kReal_nonneg (n : ℕ) (x t : ℝ) : 0 ≤ kReal n x t := by dsimp only [kReal]; positivity

private lemma kReal_pos {n : ℕ} (x t : ℝ) (hxt : x ≠ t) : 0 < kReal n x t :=
  div_pos (pow_pos (abs_pos.mpr (sub_ne_zero.mpr hxt)) _) (by positivity)

private lemma integrable_kReal_mul_norm (n : ℕ) (f : Lp ℂ 2 unitIccMeasure) (x : ℝ) :
    Integrable (fun t : ℝ ↦ kReal n x t * ‖f t‖) unitIccMeasure := by
  have hcont : Continuous fun t : ℝ ↦ kReal n x t := by dsimp only [kReal]; fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  exact (((Lp.memLp f).norm).integrable one_le_two).bdd_mul (c := C)
    hcont.aestronglyMeasurable (ae_mem_unitIcc'.mono fun t ht ↦ hC t ht)

private lemma coeFn_realPart_volterraPow_absLp {n : ℕ} (hn : 1 ≤ n)
    (f : Lp ℂ 2 unitIccMeasure) :
    ((ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
      (absLp f) : ℝ → ℂ) =ᵐ[unitIccMeasure]
      fun x ↦ (((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(1 : ℝ), kReal n x t * ‖f t‖ : ℝ) : ℂ) := by
  filter_upwards [coeFn_realPart_volterraL2CLM_pow hn (absLp f)] with x hx
  rw [hx]
  have hcongr : ∫ t in (0 : ℝ)..(1 : ℝ), ((kReal n x t : ℝ) : ℂ) * (absLp f t) =
      ∫ t in (0 : ℝ)..(1 : ℝ), ((kReal n x t * ‖f t‖ : ℝ) : ℂ) :=
    intervalIntegral_congr_ae_unitIcc
      ((coeFn_absLp f).mono fun t ht ↦ by rw [ht]; push_cast; rfl)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  rw [hcongr, intervalIntegral.integral_ofReal]; push_cast; ring

private lemma realPart_volterraPow_absLp_eigenvector {n : ℕ} (hn : 1 ≤ n)
    {f : Lp ℂ 2 unitIccMeasure}
    (hf_eig : (ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f =
      ((-‖(ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ :
        ℝ) : ℂ) • f) :
    (ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) (absLp f) =
      (‖(ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ : ℂ) •
        absLp f := by
  set S : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    (ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
  set g : Lp ℂ 2 unitIccMeasure := absLp f
  have hpt : ∀ᵐ x ∂unitIccMeasure, ‖S‖ * ‖f x‖ ≤ ((S g : ℝ → ℂ) x).re := by
    have hSf_ae : (S f : ℝ → ℂ) =ᵐ[unitIccMeasure] fun x ↦ ((-‖S‖ : ℝ) : ℂ) * f x := by
      rw [hf_eig]; exact Lp.coeFn_smul ((-‖S‖ : ℝ) : ℂ) f
    filter_upwards [hSf_ae, coeFn_realPart_volterraL2CLM_pow hn f,
      coeFn_realPart_volterraPow_absLp hn f] with x hSf1 hSf2 hSg
    rw [hSg, Complex.ofReal_re]
    have hnorm_lhs : ‖(S f : ℝ → ℂ) x‖ = ‖S‖ * ‖f x‖ := by
      rw [hSf1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_norm]
    rw [← hnorm_lhs, hSf2, norm_mul, norm_inv, Complex.norm_ofNat,
      intervalIntegral.integral_of_le zero_le_one]
    have hnorm_int := norm_integral_le_integral_norm
      (fun t : ℝ ↦ ((kReal n x t : ℝ) : ℂ) * f t) (μ := volume.restrict (Ioc (0 : ℝ) 1))
    have hnorm_fun : (fun t : ℝ ↦ ‖((kReal n x t : ℝ) : ℂ) * f t‖) =
        fun t : ℝ ↦ kReal n x t * ‖f t‖ := by
      ext t; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kReal_nonneg n x t)]
    rw [hnorm_fun] at hnorm_int
    conv_rhs at hnorm_int => rw [← intervalIntegral.integral_of_le zero_le_one]
    norm_num at hnorm_int ⊢; exact hnorm_int
  have hinner_ge : ‖S‖ * ‖g‖ ^ 2 ≤ (⟪g, S g⟫_ℂ).re := by
    have hg_sq : ‖g‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂unitIccMeasure := by
      have h : ∀ x, ⟪g x, g x⟫_ℂ = Complex.ofRealCLM (‖g x‖ ^ 2) := fun x ↦ by
        simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
          Complex.ofRealCLM_apply, Complex.ofReal_pow]
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, integral_congr_ae (.of_forall h)]
      have hg2_int : Integrable (fun a : ℝ ↦ ‖g a‖ ^ 2) unitIccMeasure := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (Lp.memLp g).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      change Complex.reCLM (∫ a : ℝ, Complex.ofRealCLM (‖g a‖ ^ 2) ∂unitIccMeasure) = _
      rw [← Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hg2_int)]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_absLp f] with x hx
      rw [Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re, hx,
        Complex.norm_real, Real.norm_eq_abs, abs_norm]
    rw [L2.inner_def, hg_sq, ← MeasureTheory.integral_const_mul]
    have hint1 : Integrable (fun x : ℝ ↦ ‖S‖ * ‖f x‖ ^ 2) unitIccMeasure := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        ((Lp.memLp f).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).const_mul ‖S‖
    have hint2 : Integrable (fun x : ℝ ↦ ⟪g x, (S g : ℝ → ℂ) x⟫_ℂ) unitIccMeasure :=
      L2.integrable_inner g (S g)
    change _ ≤ Complex.reCLM (∫ a : ℝ, ⟪g a, (S g : ℝ → ℂ) a⟫_ℂ ∂unitIccMeasure)
    rw [← Complex.reCLM.integral_comp_comm hint2]
    refine integral_mono_ae hint1 (Complex.reCLM.integrable_comp hint2) ?_
    filter_upwards [coeFn_absLp f, hpt] with x hgx hle
    rw [Complex.reCLM_apply, hgx, RCLike.inner_apply, Complex.conj_ofReal,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      sq, ← mul_assoc, mul_comm ‖S‖ ‖f x‖, mul_assoc, mul_comm ‖f x‖ (‖S‖ * ‖f x‖)]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg (f x))
  have hinner_eq : (⟪g, S g⟫_ℂ).re = ‖S‖ * ‖g‖ ^ 2 := by
    refine le_antisymm ?_ hinner_ge
    calc
      (⟪g, S g⟫_ℂ).re ≤ ‖⟪g, S g⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖g‖ * ‖S g‖ := norm_inner_le_norm g (S g)
      _ ≤ ‖g‖ * (‖S‖ * ‖g‖) := mul_le_mul_of_nonneg_left (S.le_opNorm g) (norm_nonneg g)
      _ = ‖S‖ * ‖g‖ ^ 2 := by ring
  have hdiff_sq : ‖S g - (‖S‖ : ℂ) • g‖ ^ 2 ≤ 0 := by
    have hexp : ‖S g - (‖S‖ : ℂ) • g‖ ^ 2 =
        ‖S g‖ ^ 2 - 2 * ‖S‖ * (⟪g, S g⟫_ℂ).re + ‖S‖ ^ 2 * ‖g‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← inner_conj_symm (S g) g]
      simp only [sq, RCLike.re_to_complex, RCLike.ofReal_eq_complex_ofReal,
        Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero]; ring
    rw [hexp, hinner_eq]
    have hSg_le : ‖S g‖ ^ 2 ≤ (‖S‖ * ‖g‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm g) 2
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdiff_sq (sq_nonneg _))))

/-- **Theorem `\ref{T:Perron}` (positivity)** (`arXiv:2402.09287v4`, Section 2): for every
$n \ge 1$, the operator norm $\|\mathrm{Re}(V^n)\|$ is strictly positive. -/
theorem pos_opNorm_realPart_volterraPow {n : ℕ} (hn : 1 ≤ n) :
    0 < ‖(ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ :=
  norm_pos_iff.mpr (realPart_volterraL2CLM_pow_ne_zero hn)

/-- **Theorem `\ref{T:Perron}` (attainment)** (`arXiv:2402.09287v4`, Section 2): for every
$n \ge 1$, the positive real number $\|\mathrm{Re}(V^n)\|$ is an eigenvalue of
$\mathrm{Re}(V^n)$ on $L^2([0, 1]; \mathbb{C})$. -/
theorem hasEigenvalue_opNorm_realPart_volterraPow {n : ℕ} (hn : 1 ≤ n) :
    Module.End.HasEigenvalue
      ((ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure))
      (‖(ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ : ℂ) := by
  set S : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    (ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
  obtain ⟨μ, -, habs, hμ⟩ := exists_hasEigenvalue_norm_eq_opNorm_of_isCompact_of_isSelfAdjoint
    (isCompactOperator_realPart_volterraL2CLM_pow hn) (isSelfAdjoint_realPart_coe _)
    (realPart_volterraL2CLM_pow_ne_zero hn)
  rcases le_or_gt 0 μ with hnonneg | hneg
  · have hμ_eq : μ = ‖S‖ := by rwa [abs_of_nonneg hnonneg] at habs
    rwa [← hμ_eq]
  · have hμ_eq : μ = -‖S‖ := by have h1 := abs_of_neg hneg; linarith
    rw [hμ_eq] at hμ
    obtain ⟨f, hf_mem, hf_ne⟩ := hμ.exists_hasEigenvector
    have hg_ne : absLp f ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_absLp, norm_ne_zero_iff]; exact hf_ne
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hg_ne⟩
    rw [Module.End.mem_eigenspace_iff]
    exact realPart_volterraPow_absLp_eigenvector hn (Module.End.mem_eigenspace_iff.mp hf_mem)

/-- **Theorem `\ref{T:Perron}` (uniqueness of dominant eigenvalue)** (`arXiv:2402.09287v4`,
Section 2): for every $n \ge 1$, any eigenvalue $\mu$ of $\mathrm{Re}(V^n)$ with modulus
$\|\mu\| = \|\mathrm{Re}(V^n)\|$ must equal the positive real number $\|\mathrm{Re}(V^n)\|$. -/
theorem eq_opNorm_of_hasEigenvalue_norm_eq_opNorm_realPart_volterraPow {n : ℕ} (hn : 1 ≤ n)
    {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      ((ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ)
    (hnorm :
      ‖μ‖ = ‖(ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖) :
    μ = (‖(ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ : ℂ) := by
  set S : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    (ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
  have him : μ.im = 0 :=
    (eigenvalue_real_and_abs_le_opNorm_of_isSelfAdjoint (isSelfAdjoint_realPart_coe _) hμ).1
  have hμ_re : μ = (μ.re : ℂ) := Complex.ext rfl (by simp [him])
  have habs : |μ.re| = ‖S‖ := by
    rw [← hnorm, hμ_re, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  rcases le_or_gt 0 μ.re with hnonneg | hneg
  · rw [abs_of_nonneg hnonneg] at habs; rw [hμ_re, habs]
  · exfalso
    have hμ_neg : μ = ((-‖S‖ : ℝ) : ℂ) := by
      have h1 := abs_of_neg hneg; rw [hμ_re]; congr 1; linarith
    rw [hμ_neg] at hμ
    obtain ⟨f, hf_mem, hf_ne⟩ := hμ.exists_hasEigenvector
    have hf_eig : S f = ((-‖S‖ : ℝ) : ℂ) • f := Module.End.mem_eigenspace_iff.mp hf_mem
    set g : Lp ℂ 2 unitIccMeasure := absLp f
    have hg_eig : S g = (‖S‖ : ℂ) • g := realPart_volterraPow_absLp_eigenvector hn hf_eig
    have hne_pt : ∀ x : ℝ, ∀ᵐ t ∂unitIccMeasure, t ≠ x := fun x ↦ by
      rw [eventually_iff, mem_ae_iff, show {t : ℝ | t ≠ x}ᶜ = {x} by ext t; simp]
      exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ {x}).trans_eq Real.volume_singleton)
    have hΦ_pos : ∀ x ∈ Icc (0 : ℝ) 1,
        0 < (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(1 : ℝ), kReal n x t * ‖f t‖ := by
      intro x _; refine mul_pos (by norm_num) ?_
      rw [← integral_unitIcc_real, integral_pos_iff_support_of_nonneg_ae
        (.of_forall fun t ↦ mul_nonneg (kReal_nonneg n x t) (norm_nonneg _))
        (integrable_kReal_mul_norm n f x)]
      by_contra hsupp; rw [not_lt, nonpos_iff_eq_zero] at hsupp
      apply hf_ne; refine Lp.ext ?_
      filter_upwards [ae_iff.mpr hsupp, hne_pt x, Lp.coeFn_zero ℂ 2 unitIccMeasure]
        with t ht htx h0t
      rw [h0t, Pi.zero_apply]
      exact norm_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (kReal_pos x t htx.symm).ne')
    have hex_x₀ : ∃ x₀ ∈ Icc (0 : ℝ) 1,
        ‖∫ t in (0 : ℝ)..(1 : ℝ), ((kReal n x₀ t : ℝ) : ℂ) * f t‖ =
          ∫ t in (0 : ℝ)..(1 : ℝ), kReal n x₀ t * ‖f t‖ := by
      have hSf_ae : (S f : ℝ → ℂ) =ᵐ[unitIccMeasure] fun x ↦ ((-‖S‖ : ℝ) : ℂ) * f x := by
        rw [hf_eig]; exact Lp.coeFn_smul ((-‖S‖ : ℝ) : ℂ) f
      have hSg_ae : (S g : ℝ → ℂ) =ᵐ[unitIccMeasure] fun x ↦ (‖S‖ : ℂ) * g x := by
        rw [hg_eig]; exact Lp.coeFn_smul (‖S‖ : ℂ) g
      have hall : ∀ᵐ x ∂unitIccMeasure, x ∈ Icc (0 : ℝ) 1 ∧
          ‖∫ t in (0 : ℝ)..(1 : ℝ), ((kReal n x t : ℝ) : ℂ) * f t‖ =
            ∫ t in (0 : ℝ)..(1 : ℝ), kReal n x t * ‖f t‖ := by
        filter_upwards [ae_mem_unitIcc', hSf_ae, coeFn_realPart_volterraL2CLM_pow hn f,
          hSg_ae, coeFn_realPart_volterraPow_absLp hn f, coeFn_absLp f]
          with x hxIcc hSf1 hSf2 hSg1 hSg2 hgx
        refine ⟨hxIcc, ?_⟩
        have h1 : ‖(S f : ℝ → ℂ) x‖ = ‖S‖ * ‖f x‖ := by
          rw [hSf1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_norm]
        have h2 : ‖(S f : ℝ → ℂ) x‖ =
            (1 / 2 : ℝ) * ‖∫ t in (0 : ℝ)..(1 : ℝ), ((kReal n x t : ℝ) : ℂ) * f t‖ := by
          rw [hSf2, norm_mul, norm_inv, Complex.norm_ofNat]; norm_num
        have h3 : ‖S‖ * ‖f x‖ = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(1 : ℝ), kReal n x t * ‖f t‖ := by
          have h := congrArg Complex.re (hSg1.symm.trans hSg2)
          rw [hgx] at h; simpa using h
        linarith
      by_contra hno; push Not at hno
      have hsub : (univ : Set ℝ) ⊆ {x : ℝ | ¬ (x ∈ Icc (0 : ℝ) 1 ∧
          ‖∫ t in (0 : ℝ)..(1 : ℝ), ((kReal n x t : ℝ) : ℂ) * f t‖ =
            ∫ t in (0 : ℝ)..(1 : ℝ), kReal n x t * ‖f t‖)} := fun x _ hx ↦ hno x hx.1 hx.2
      have hnull : unitIccMeasure univ = 0 := measure_mono_null hsub (ae_iff.mp hall)
      have hreal0 : unitIccMeasure.real univ = 0 := by
        rw [Measure.real, hnull, ENNReal.toReal_zero]
      have hreal1 : unitIccMeasure.real univ = 1 := by
        rw [unitIccMeasure_eq', Measure.real, Measure.restrict_apply_univ, Real.volume_Icc]
        norm_num
      linarith
    obtain ⟨x₀, hx₀_Icc, heq_int⟩ := hex_x₀
    set I_vec : ℂ := ∫ t in (0 : ℝ)..(1 : ℝ), ((kReal n x₀ t : ℝ) : ℂ) * f t
    have hI_pos : 0 < ‖I_vec‖ := by rw [heq_int]; linarith [hΦ_pos x₀ hx₀_Icc]
    set c : ℂ := I_vec / (‖I_vec‖ : ℂ)
    have hc_norm : ‖c‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hI_pos.ne']
    have hstar_c_I : star c * I_vec = (‖I_vec‖ : ℂ) := by
      dsimp only [c]
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
        mul_comm (starRingEnd ℂ I_vec) I_vec, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hI_pos.ne')]
    have hf_int : Integrable (fun t : ℝ ↦ ((kReal n x₀ t : ℝ) : ℂ) * f t) unitIccMeasure := by
      have hcont : Continuous fun t : ℝ ↦ ((kReal n x₀ t : ℝ) : ℂ) := by
        dsimp only [kReal]; fun_prop
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
      exact ((Lp.memLp f).integrable one_le_two).bdd_mul (c := C)
        hcont.aestronglyMeasurable (ae_mem_unitIcc'.mono fun t ht ↦ hC t ht)
    set ψ : ℝ → ℝ := fun t : ℝ ↦
      kReal n x₀ t * ‖f t‖ - (star c * (((kReal n x₀ t : ℝ) : ℂ) * f t)).re
    have hψ_nonneg : ∀ t : ℝ, 0 ≤ ψ t := fun t ↦ by
      dsimp only [ψ]
      have hre_le := Complex.re_le_norm (star c * (((kReal n x₀ t : ℝ) : ℂ) * f t))
      rw [norm_mul, norm_star, hc_norm, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (kReal_nonneg n x₀ t)] at hre_le
      exact sub_nonneg.mpr hre_le
    have hψ_int : Integrable ψ unitIccMeasure :=
      (integrable_kReal_mul_norm n f x₀).sub
        (Complex.reCLM.integrable_comp (hf_int.const_mul (star c)))
    have hψ_integral0 : ∫ t, ψ t ∂unitIccMeasure = 0 := by
      have h1 : ∫ t, kReal n x₀ t * ‖f t‖ ∂unitIccMeasure = ‖I_vec‖ := by
        rw [integral_unitIcc_real, ← heq_int]
      have h2 : ∫ t, (star c * (((kReal n x₀ t : ℝ) : ℂ) * f t)).re ∂unitIccMeasure = ‖I_vec‖ := by
        change ∫ t, Complex.reCLM (star c * (((kReal n x₀ t : ℝ) : ℂ) * f t)) ∂unitIccMeasure =
          ‖I_vec‖
        rw [Complex.reCLM.integral_comp_comm (hf_int.const_mul (star c)),
          MeasureTheory.integral_const_mul, integral_unitIcc_complex]
        change Complex.reCLM (star c * I_vec) = ‖I_vec‖
        rw [hstar_c_I, Complex.reCLM_apply, Complex.ofReal_re]
      calc
        ∫ t, ψ t ∂unitIccMeasure
            = (∫ t, kReal n x₀ t * ‖f t‖ ∂unitIccMeasure) -
                ∫ t, (star c * (((kReal n x₀ t : ℝ) : ℂ) * f t)).re ∂unitIccMeasure :=
              integral_sub (integrable_kReal_mul_norm n f x₀)
                (Complex.reCLM.integrable_comp (hf_int.const_mul (star c)))
        _ = 0 := by rw [h1, h2, sub_self]
    have hψ_ae0 : ψ =ᵐ[unitIccMeasure] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall hψ_nonneg) hψ_int).mp hψ_integral0
    have hf_eq_cg : f = c • g := by
      refine Lp.ext ?_
      filter_upwards [hψ_ae0, hne_pt x₀, Lp.coeFn_smul c g, coeFn_absLp f]
        with t hψt htx₀ hsmul hgt
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hgt]
      dsimp only [ψ] at hψt; rw [Pi.zero_apply, sub_eq_zero] at hψt
      set z : ℂ := star c * f t
      have hz_norm : ‖z‖ = ‖f t‖ := by rw [norm_mul, norm_star, hc_norm, one_mul]
      have hre_z : z.re = ‖z‖ := by
        have hmul_eq : kReal n x₀ t * ‖f t‖ = kReal n x₀ t * z.re := by
          rw [hψt, show star c * (((kReal n x₀ t : ℝ) : ℂ) * f t) =
            ((kReal n x₀ t : ℝ) : ℂ) * z by dsimp only [z]; ring, Complex.re_ofReal_mul]
        rw [hz_norm]; exact mul_left_cancel₀ (kReal_pos x₀ t htx₀.symm).ne' hmul_eq.symm
      have him_z : z.im = 0 := by
        have hnsq := Complex.normSq_apply z
        rw [Complex.normSq_eq_norm_sq, ← hre_z] at hnsq; nlinarith
      have hz_eq : z = ((‖f t‖ : ℝ) : ℂ) :=
        Complex.ext (hre_z.trans hz_norm) (by simp [him_z])
      have hcc : c * star c = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]; norm_num
      calc
        f t = (c * star c) * f t := by rw [hcc, one_mul]
        _ = c * z := by dsimp only [z]; ring
        _ = c * ((‖f t‖ : ℝ) : ℂ) := by rw [hz_eq]
    have hcontra : ((-‖S‖ : ℝ) : ℂ) • f = (‖S‖ : ℂ) • f := by
      rw [← hf_eig, hf_eq_cg, map_smul, hg_eig, smul_comm]
    have hre_eq := congrArg Complex.re (smul_left_injective ℂ hf_ne hcontra)
    simp only [Complex.ofReal_re] at hre_eq
    linarith [pos_opNorm_realPart_volterraPow hn]

end TheoremPerron

end Papers.arxiv_2402_09287
