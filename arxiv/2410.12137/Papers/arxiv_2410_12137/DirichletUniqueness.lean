module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Yong Long, "Boundary behavior of
   alppha-harmonic functions and their Riesz-Fejer inequalities", arXiv:2410.12137,
   https://arxiv.org/abs/2410.12137. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12137.Defs
public import Papers.arxiv_2410_12137.Preliminaries
public import Papers.arxiv_2410_12137.KernelProperties
public import Papers.arxiv_2410_12137.SeriesModes
public import Papers.arxiv_2410_12137.BoundaryBehavior

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Radial Fourier Mode ODE and Uniqueness for the $\alpha$-Harmonic Dirichlet Problem

This module formalizes the uniqueness part of **Theorem 1.2** and the radial
Fourier mode representation from Section 1.1 and Section 3 of Bo-Yong Long's paper
*Boundary behavior of $\alpha$-harmonic functions and their Riesz-Fejér inequalities*
(`arXiv:2410.12137`):

1. **Radial Fourier mode ODE (`radialFourierCoeff_eq_mul_alphaRadialBasis`)**: for $\alpha > -1$,
   every $k$-th radial Fourier coefficient $w_k(r)$ of an $\alpha$-harmonic function $w$ on
   $\mathbb{D}$ satisfies the radial Bessel-hypergeometric ODE and equals a constant multiple
   $C \, \phi_{\alpha, |k|}(r)$ of the hypergeometric radial basis function on $(0, 1)$.
2. **Boundary vanishing (`radialFourierCoeff_eq_zero_of_tendsto_zero`)**: if $w_k(r) \to 0$ as
   $r \to 1^-$, then $w_k(r) = 0$ on $(0, 1)$ because
   $\lim_{r \to 1^-} \phi_{\alpha, n}(r) > 0$ by Gauss's summation theorem.
3. **Dirichlet uniqueness (`eq_zero_on_unitDisk_of_isAlphaHarmonic_of_eq_zero_on_unitCircle`,
   `eq_alphaPoissonIntegral_of_isAlphaHarmonic_of_continuousOn`, `theorem_1_2`)**: any
   $\alpha$-harmonic function on $\mathbb{D}$ continuous on $\overline{\mathbb{D}}$ with boundary
   values $f$ on $\mathbb{T}$ coincides with $P_\alpha[f]$ on $\mathbb{D}$ and with the
   Dirichlet extension on $\overline{\mathbb{D}}$.

## Main declarations

* `Papers.arxiv_2410_12137.radialFourierCoeff_eq_mul_alphaRadialBasis`: radial Fourier modes of
  an $\alpha$-harmonic function are scalar multiples of `alphaRadialBasis α k.natAbs` on $(0, 1)$.
* `Papers.arxiv_2410_12137.radialFourierCoeff_eq_zero_of_tendsto_zero`: vanishing of radial
  Fourier modes tending to $0$ as $r \to 1^-$.
* `Papers.arxiv_2410_12137.eq_zero_on_unitDisk_of_isAlphaHarmonic_of_eq_zero_on_unitCircle`:
  uniqueness of the zero Dirichlet problem on $\overline{\mathbb{D}}$.
* `Papers.arxiv_2410_12137.eq_alphaPoissonIntegral_of_isAlphaHarmonic_of_continuousOn`:
  Poisson integral representation on $\mathbb{D}$ for continuous boundary data.
* `Papers.arxiv_2410_12137.theorem_1_2`: full Theorem 1.2 (existence, boundary continuity, and
  uniqueness on $\overline{\mathbb{D}}$).

## Source correspondence

Source: `main.tex` (`arXiv:2410.12137`):
* Section 1.1: `theorem_1_2`.
* Section 3 (`Proof of Theorem 1.2`): `radialFourierCoeff_eq_mul_alphaRadialBasis`,
  `radialFourierCoeff_eq_zero_of_tendsto_zero`,
  `eq_zero_on_unitDisk_of_isAlphaHarmonic_of_eq_zero_on_unitCircle`,
  `eq_alphaPoissonIntegral_of_isAlphaHarmonic_of_continuousOn`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_12137

open Complex Filter InnerProductSpace Metric MeasureTheory Real Set
open scoped Gradient Interval Nat Real Topology

/-! ### Helper lemmas for polar coordinates, smoothness, and integration by parts -/

private lemma circleMap_zero_one_eq_exp (θ : ℝ) :
    circleMap 0 1 θ = Complex.exp ((θ : ℂ) * Complex.I) := by
  simp [circleMap]

private lemma circleMap_zero_one_zpow_eq_exp (k : ℤ) (θ : ℝ) :
    (circleMap 0 1 θ) ^ k = Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) := by
  rw [circleMap_zero_one_eq_exp, Complex.exp_int_mul]

private lemma hasDerivAt_circleMap_zero_one (θ : ℝ) :
    HasDerivAt (circleMap 0 1) (Complex.I * circleMap 0 1 θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) (1 * Complex.I) θ :=
    (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
  have h2 := h1.cexp
  have hfn : (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) = circleMap 0 1 := by
    ext t; exact (circleMap_zero_one_eq_exp t).symm
  rw [hfn] at h2
  convert h2 using 1
  rw [circleMap_zero_one_eq_exp]; ring

private lemma hasDerivAt_circleMap_zero_one_zpow (k : ℤ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (circleMap 0 1 t) ^ k)
      ((k : ℂ) * Complex.I * (circleMap 0 1 θ) ^ k) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (k : ℂ) * ((t : ℂ) * Complex.I))
      ((k : ℂ) * (1 * Complex.I)) θ :=
    ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).const_mul (k : ℂ)
  have h2 := h1.cexp
  have hfn : (fun t : ℝ ↦ Complex.exp ((k : ℂ) * ((t : ℂ) * Complex.I))) =
      fun t : ℝ ↦ (circleMap 0 1 t) ^ k := by
    ext t; exact (circleMap_zero_one_zpow_eq_exp k t).symm
  rw [hfn] at h2
  convert h2 using 1
  rw [circleMap_zero_one_zpow_eq_exp]; ring

private lemma circleMap_zero_one_periodic (θ : ℝ) :
    circleMap 0 1 (θ + 2 * π) = circleMap 0 1 θ := by
  rw [circleMap_zero_one_eq_exp, circleMap_zero_one_eq_exp]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma contDiff_circleMap_snd :
    ContDiff ℝ ⊤ (fun x : ℝ × ℝ ↦ circleMap 0 1 x.2) := by
  have heq : (fun x : ℝ × ℝ ↦ circleMap 0 1 x.2) =
      fun x : ℝ × ℝ ↦ Complex.exp ((x.2 : ℂ) * Complex.I) := by
    ext x; exact circleMap_zero_one_eq_exp x.2
  rw [heq]
  exact Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)

private lemma contDiff_polarProd :
    ContDiff ℝ ⊤ (fun x : ℝ × ℝ ↦ (x.1 : ℂ) * circleMap 0 1 x.2) :=
  (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_circleMap_snd

private lemma polarProd_mem_unitDisk {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (θ : ℝ) :
    (r : ℂ) * circleMap 0 1 θ ∈ unitDisk := by
  rw [mem_unitDisk_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_circleMap_zero, abs_one, mul_one]
  exact abs_lt.mpr hr

private lemma mapsTo_polarProd_unitDisk :
    MapsTo (fun x : ℝ × ℝ ↦ (x.1 : ℂ) * circleMap 0 1 x.2)
      (Ioo (-1 : ℝ) 1 ×ˢ [[(0 : ℝ), 2 * π]]) unitDisk :=
  fun x hx ↦ polarProd_mem_unitDisk hx.1 x.2

private lemma contDiff_circleMap_zpow_snd (k : ℤ) :
    ContDiff ℝ ⊤ (fun x : ℝ × ℝ ↦ (circleMap 0 1 x.2) ^ (-k)) := by
  have heq : (fun x : ℝ × ℝ ↦ (circleMap 0 1 x.2) ^ (-k)) =
      fun x : ℝ × ℝ ↦ Complex.exp (((-k : ℤ) : ℂ) * ((x.2 : ℂ) * Complex.I)) := by
    ext x; exact circleMap_zero_one_zpow_eq_exp (-k) x.2
  rw [heq]
  exact Complex.contDiff_exp.comp
    (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))

private lemma laplacian_eq_polar_fderiv {w : ℂ → ℂ} {z : ℂ}
    (hfd : DifferentiableAt ℝ (fderiv ℝ w) z) (θ : ℝ) :
    Laplacian.laplacian w z =
      fderiv ℝ (fderiv ℝ w) z (circleMap 0 1 θ) (circleMap 0 1 θ) +
        fderiv ℝ (fderiv ℝ w) z (Complex.I * circleMap 0 1 θ)
          (Complex.I * circleMap 0 1 θ) := by
  have hdir : ∀ v : ℂ, fderiv ℝ (fun y ↦ fderiv ℝ w y v) z v =
      fderiv ℝ (fderiv ℝ w) z v v := by
    intro v
    have h1 := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
    simp [h1.fderiv]
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hfd,
    hdir 1, hdir Complex.I]
  set H : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := fderiv ℝ (fderiv ℝ w) z
  set c : ℝ := Real.cos θ
  set s : ℝ := Real.sin θ
  have hsmul1 : ∀ (a : ℝ) (u v : ℂ), H ((a : ℂ) * u) v = (a : ℂ) * H u v := by
    intro a u v
    rw [← Complex.real_smul, map_smul, smul_apply, Complex.real_smul]
  have hsmul2 : ∀ (a : ℝ) (u v : ℂ), H u ((a : ℂ) * v) = (a : ℂ) * H u v := by
    intro a u v
    rw [← Complex.real_smul, map_smul, Complex.real_smul]
  have he : circleMap 0 1 θ = (c : ℂ) * 1 + (s : ℂ) * Complex.I := by
    rw [circleMap_zero_one_eq_exp, Complex.exp_mul_I]
    simp [c, s]
  have hIe : Complex.I * circleMap 0 1 θ = ((-s : ℝ) : ℂ) * 1 + (c : ℂ) * Complex.I := by
    rw [he]
    simp only [Complex.ofReal_neg, mul_one]
    calc
      Complex.I * ((c : ℂ) + (s : ℂ) * Complex.I)
        = (s : ℂ) * (Complex.I * Complex.I) + (c : ℂ) * Complex.I := by ring
      _ = -(s : ℂ) + (c : ℂ) * Complex.I := by rw [Complex.I_mul_I]; ring
  rw [hIe, he]
  simp only [map_add, add_apply, hsmul1, hsmul2]
  have hcs : ((c ^ 2 + s ^ 2 : ℝ) : ℂ) = 1 := by
    have h1 : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    rw [h1, Complex.ofReal_one]
  calc
    H 1 1 + H Complex.I Complex.I
      = ((c ^ 2 + s ^ 2 : ℝ) : ℂ) * H 1 1 +
          ((c ^ 2 + s ^ 2 : ℝ) : ℂ) * H Complex.I Complex.I := by
        rw [hcs, one_mul, one_mul]
    _ = (c : ℂ) * ((c : ℂ) * H 1 1) + (s : ℂ) * ((c : ℂ) * H Complex.I 1) +
          ((c : ℂ) * ((s : ℂ) * H 1 Complex.I) + (s : ℂ) * ((s : ℂ) * H Complex.I Complex.I)) +
        (((-s : ℝ) : ℂ) * (((-s : ℝ) : ℂ) * H 1 1) + (c : ℂ) * (((-s : ℝ) : ℂ) * H Complex.I 1) +
          (((-s : ℝ) : ℂ) * ((c : ℂ) * H 1 Complex.I) +
            (c : ℂ) * ((c : ℂ) * H Complex.I Complex.I))) := by
        push_cast; ring

private lemma integral_deriv_mul_eq_neg_mul_deriv_of_periodic {u v u' v' : ℝ → ℂ}
    (hu : ∀ θ : ℝ, HasDerivAt u (u' θ) θ) (hv : ∀ θ : ℝ, HasDerivAt v (v' θ) θ)
    (hu'_cont : Continuous u') (hv'_cont : Continuous v')
    (hu_per : u (2 * π) = u 0) (hv_per : v (2 * π) = v 0) :
    ∫ θ in (0 : ℝ)..(2 * π), u' θ * v θ =
      - ∫ θ in (0 : ℝ)..(2 * π), u θ * v' θ := by
  have h1 := intervalIntegral.integral_deriv_mul_eq_sub
    (fun θ _ ↦ hu θ) (fun θ _ ↦ hv θ)
    (hu'_cont.intervalIntegrable 0 (2 * π)) (hv'_cont.intervalIntegrable 0 (2 * π))
  rw [hu_per, hv_per, sub_self] at h1
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun θ ↦ (hu θ).continuousAt
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun θ ↦ (hv θ).continuousAt
  have hi1 : IntervalIntegrable (fun θ : ℝ ↦ u' θ * v θ) volume 0 (2 * π) :=
    (hu'_cont.mul hv_cont).intervalIntegrable 0 (2 * π)
  have hi2 : IntervalIntegrable (fun θ : ℝ ↦ u θ * v' θ) volume 0 (2 * π) :=
    (hu_cont.mul hv'_cont).intervalIntegrable 0 (2 * π)
  rw [intervalIntegral.integral_add hi1 hi2] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-! ### Smoothness and radial ODE for `radialFourierCoeff` -/

private lemma contDiffOn_radialFourierCoeff {α : ℝ} {w : ℂ → ℂ}
    (hw : IsAlphaHarmonic α w) (k : ℤ) :
    ContDiffOn ℝ 2 (radialFourierCoeff w k) (Ioo (-1 : ℝ) 1) := by
  have hw_comp : ContDiffOn ℝ 2
      (fun x : ℝ × ℝ ↦ w ((x.1 : ℂ) * circleMap 0 1 x.2))
      (Ioo (-1 : ℝ) 1 ×ˢ [[(0 : ℝ), 2 * π]]) :=
    hw.1.comp (contDiff_polarProd.of_le le_top).contDiffOn mapsTo_polarProd_unitDisk
  have hF_cd : ContDiffOn ℝ 2
      (Function.uncurry fun r θ : ℝ ↦
        w ((r : ℂ) * circleMap 0 1 θ) * (circleMap 0 1 θ) ^ (-k))
      (Ioo (-1 : ℝ) 1 ×ˢ [[(0 : ℝ), 2 * π]]) :=
    hw_comp.mul ((contDiff_circleMap_zpow_snd k).of_le le_top).contDiffOn
  have hfn : radialFourierCoeff w k = fun r : ℝ ↦
      (((2 * π)⁻¹ : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * π),
          w ((r : ℂ) * circleMap 0 1 θ) * (circleMap 0 1 θ) ^ (-k) := by
    ext r; rw [radialFourierCoeff_def, circleAverage_def, Complex.real_smul]
  rw [hfn]
  exact contDiffOn_const.mul (hF_cd.parametric_intervalIntegral isOpen_Ioo)

private lemma hasDerivAt_radialFourierCoeff {α : ℝ} {w : ℂ → ℂ}
    (hw : IsAlphaHarmonic α w) (k : ℤ) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (radialFourierCoeff w k)
      ((((2 * π)⁻¹ : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * π),
          fderiv ℝ w ((r : ℂ) * circleMap 0 1 θ) (circleMap 0 1 θ) *
            (circleMap 0 1 θ) ^ (-k)) r := by
  let F : ℝ → ℝ → ℂ := fun s θ ↦
    w ((s : ℂ) * circleMap 0 1 θ) * (circleMap 0 1 θ) ^ (-k)
  have hF_cd : ContDiffOn ℝ 1 F.uncurry (Ioo (-1 : ℝ) 1 ×ˢ [[(0 : ℝ), 2 * π]]) :=
    ((hw.1.comp (contDiff_polarProd.of_le le_top).contDiffOn mapsTo_polarProd_unitDisk).mul
      ((contDiff_circleMap_zpow_snd k).of_le le_top).contDiffOn).of_le one_le_two
  have hint_fd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (Ioo_mem_nhds hr.1 hr.2) hF_cd
  have hF_deriv : ∀ θ : ℝ, HasDerivAt (fun s : ℝ ↦ F s θ)
      (fderiv ℝ w ((r : ℂ) * circleMap 0 1 θ) (circleMap 0 1 θ) *
        (circleMap 0 1 θ) ^ (-k)) r := by
    intro θ
    have hz_mem : (r : ℂ) * circleMap 0 1 θ ∈ unitDisk := polarProd_mem_unitDisk hr θ
    have hw_diff : DifferentiableAt ℝ w ((r : ℂ) * circleMap 0 1 θ) :=
      ((hw.1 _ hz_mem).contDiffAt (Metric.isOpen_ball.mem_nhds hz_mem)).differentiableAt
        two_ne_zero
    have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * circleMap 0 1 θ) (circleMap 0 1 θ) r := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (circleMap 0 1 θ)
    exact (hw_diff.hasFDerivAt.comp_hasDerivAt r hline).mul_const _
  have hfd_cont : Continuous (fun θ : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ F s θ) r) := by
    have hfn_eq : (fun θ : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ F s θ) r) =
        fun θ : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ
          (fderiv ℝ w ((r : ℂ) * circleMap 0 1 θ) (circleMap 0 1 θ) *
            (circleMap 0 1 θ) ^ (-k)) := by
      funext θ; exact (hF_deriv θ).hasFDerivAt.fderiv
    rw [hfn_eq]
    have hpath_cont : Continuous (fun θ : ℝ ↦ (r : ℂ) * circleMap 0 1 θ) :=
      continuous_const.mul (continuous_circleMap 0 1)
    have hfd_w : ContinuousOn (fderiv ℝ w) unitDisk := fun z hz ↦
      (((hw.1 z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt.continuousWithinAt
    have hev_cont : Continuous (fun θ : ℝ ↦ (circleMap 0 1 θ) ^ (-k)) :=
      (continuous_circleMap 0 1).zpow₀ (-k) fun _ ↦ by simp
    have hspan_cont : Continuous (ContinuousLinearMap.toSpanSingleton ℝ : ℂ → ℝ →L[ℝ] ℂ) :=
      ((lipschitzWith_iff_norm_sub_le (C := 1)).mpr fun c₁ c₂ ↦ by
        simp only [NNReal.coe_one, one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
          simp only [sub_apply, ContinuousLinearMap.toSpanSingleton_apply,
            Complex.real_smul]
          rw [mul_comm (x : ℂ) c₁, mul_comm (x : ℂ) c₂, ← sub_mul, norm_mul,
            Complex.norm_real, mul_comm]).continuous
    exact hspan_cont.comp
      (((hfd_w.comp_continuous hpath_cont (polarProd_mem_unitDisk hr)).clm_apply
        (continuous_circleMap 0 1)).mul hev_cont)
  have hint_d : HasDerivAt (fun s : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π), F s θ)
      (∫ θ in (0 : ℝ)..(2 * π),
        fderiv ℝ w ((r : ℂ) * circleMap 0 1 θ) (circleMap 0 1 θ) *
          (circleMap 0 1 θ) ^ (-k)) r := by
    refine hint_fd.hasDerivAt.congr_deriv ?_
    have happ := (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).intervalIntegral_comp_comm
      (hfd_cont.intervalIntegrable (μ := volume) 0 (2 * π))
    simp only [ContinuousLinearMap.apply_apply] at happ
    rw [← happ]
    refine intervalIntegral.integral_congr (μ := volume) fun θ _ ↦ ?_
    rw [(hF_deriv θ).hasFDerivAt.fderiv]; simp
  have hfn : radialFourierCoeff w k = fun s : ℝ ↦
      (((2 * π)⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(2 * π), F s θ := by
    ext s; rw [radialFourierCoeff_def, circleAverage_def, Complex.real_smul]
  rw [hfn]
  exact hint_d.const_mul _

private lemma hasDerivAt_deriv_radialFourierCoeff {α : ℝ} {w : ℂ → ℂ}
    (hw : IsAlphaHarmonic α w) (k : ℤ) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv (radialFourierCoeff w k))
      ((((2 * π)⁻¹ : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * π),
          fderiv ℝ (fderiv ℝ w) ((r : ℂ) * circleMap 0 1 θ)
            (circleMap 0 1 θ) (circleMap 0 1 θ) * (circleMap 0 1 θ) ^ (-k)) r := by
  let F₁ : ℝ → ℝ → ℂ := fun s θ ↦
    fderiv ℝ w ((s : ℂ) * circleMap 0 1 θ) (circleMap 0 1 θ) * (circleMap 0 1 θ) ^ (-k)
  have hfd_cdOn : ContDiffOn ℝ 1 (fderiv ℝ w) unitDisk := fun z hz ↦
    (((hw.1 z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).contDiffWithinAt
  have hdir_cd : ContDiffOn ℝ 1
      (fun x : ℝ × ℝ ↦ fderiv ℝ w ((x.1 : ℂ) * circleMap 0 1 x.2) (circleMap 0 1 x.2))
      (Ioo (-1 : ℝ) 1 ×ˢ [[(0 : ℝ), 2 * π]]) :=
    (hfd_cdOn.comp (contDiff_polarProd.of_le le_top).contDiffOn mapsTo_polarProd_unitDisk).clm_apply
      (contDiff_circleMap_snd.of_le le_top).contDiffOn
  have hF₁_cd : ContDiffOn ℝ 1 F₁.uncurry (Ioo (-1 : ℝ) 1 ×ˢ [[(0 : ℝ), 2 * π]]) :=
    hdir_cd.mul ((contDiff_circleMap_zpow_snd k).of_le le_top).contDiffOn
  have hint_fd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (Ioo_mem_nhds hr.1 hr.2) hF₁_cd
  have hF₁_deriv : ∀ θ : ℝ, HasDerivAt (fun s : ℝ ↦ F₁ s θ)
      (fderiv ℝ (fderiv ℝ w) ((r : ℂ) * circleMap 0 1 θ)
        (circleMap 0 1 θ) (circleMap 0 1 θ) * (circleMap 0 1 θ) ^ (-k)) r := by
    intro θ
    have hz_mem : (r : ℂ) * circleMap 0 1 θ ∈ unitDisk := polarProd_mem_unitDisk hr θ
    have hfd_at : ContDiffAt ℝ 1 (fderiv ℝ w) ((r : ℂ) * circleMap 0 1 θ) :=
      ((hw.1 _ hz_mem).contDiffAt (Metric.isOpen_ball.mem_nhds hz_mem)).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ w) ((r : ℂ) * circleMap 0 1 θ) :=
      hfd_at.differentiableAt one_ne_zero
    have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * circleMap 0 1 θ) (circleMap 0 1 θ) r := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (circleMap 0 1 θ)
    have hcomp : HasDerivAt (fun s : ℝ ↦ fderiv ℝ w ((s : ℂ) * circleMap 0 1 θ))
        (fderiv ℝ (fderiv ℝ w) ((r : ℂ) * circleMap 0 1 θ) (circleMap 0 1 θ)) r :=
      hfd_diff.hasFDerivAt.comp_hasDerivAt r hline
    refine ((hcomp.clm_apply (hasDerivAt_const r (circleMap 0 1 θ))).mul_const _).congr_deriv ?_
    simp
  have hfd_cont : Continuous (fun θ : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ F₁ s θ) r) := by
    have hfn_eq : (fun θ : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ F₁ s θ) r) =
        fun θ : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ
          (fderiv ℝ (fderiv ℝ w) ((r : ℂ) * circleMap 0 1 θ)
            (circleMap 0 1 θ) (circleMap 0 1 θ) * (circleMap 0 1 θ) ^ (-k)) := by
      funext θ; exact (hF₁_deriv θ).hasFDerivAt.fderiv
    rw [hfn_eq]
    have hpath_cont : Continuous (fun θ : ℝ ↦ (r : ℂ) * circleMap 0 1 θ) :=
      continuous_const.mul (continuous_circleMap 0 1)
    have hfd2_w : ContinuousOn (fderiv ℝ (fderiv ℝ w)) unitDisk := fun z hz ↦
      (((hfd_cdOn z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt.continuousWithinAt
    have hev_cont : Continuous (fun θ : ℝ ↦ (circleMap 0 1 θ) ^ (-k)) :=
      (continuous_circleMap 0 1).zpow₀ (-k) fun _ ↦ by simp
    have hspan_cont : Continuous (ContinuousLinearMap.toSpanSingleton ℝ : ℂ → ℝ →L[ℝ] ℂ) :=
      ((lipschitzWith_iff_norm_sub_le (C := 1)).mpr fun c₁ c₂ ↦ by
        simp only [NNReal.coe_one, one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
          simp only [sub_apply, ContinuousLinearMap.toSpanSingleton_apply,
            Complex.real_smul]
          rw [mul_comm (x : ℂ) c₁, mul_comm (x : ℂ) c₂, ← sub_mul, norm_mul,
            Complex.norm_real, mul_comm]).continuous
    exact hspan_cont.comp
      ((((hfd2_w.comp_continuous hpath_cont (polarProd_mem_unitDisk hr)).clm_apply
        (continuous_circleMap 0 1)).clm_apply (continuous_circleMap 0 1)).mul hev_cont)
  have hint_d : HasDerivAt (fun s : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π), F₁ s θ)
      (∫ θ in (0 : ℝ)..(2 * π),
        fderiv ℝ (fderiv ℝ w) ((r : ℂ) * circleMap 0 1 θ)
          (circleMap 0 1 θ) (circleMap 0 1 θ) * (circleMap 0 1 θ) ^ (-k)) r := by
    refine hint_fd.hasDerivAt.congr_deriv ?_
    have happ := (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).intervalIntegral_comp_comm
      (hfd_cont.intervalIntegrable (μ := volume) 0 (2 * π))
    simp only [ContinuousLinearMap.apply_apply] at happ
    rw [← happ]
    refine intervalIntegral.integral_congr (μ := volume) fun θ _ ↦ ?_
    rw [(hF₁_deriv θ).hasFDerivAt.fderiv]; simp
  have hev : deriv (radialFourierCoeff w k) =ᶠ[𝓝 r]
      fun s : ℝ ↦ (((2 * π)⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(2 * π), F₁ s θ := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    exact (hasDerivAt_radialFourierCoeff hw k hs).deriv
  exact (hint_d.const_mul _).congr_of_eventuallyEq hev

private lemma radialFourierCoeff_ode {α : ℝ} {w : ℂ → ℂ}
    (hw : IsAlphaHarmonic α w) (k : ℤ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ((1 - r ^ 2 : ℝ) : ℂ) *
      (deriv (deriv (radialFourierCoeff w k)) r +
        ((r⁻¹ : ℝ) : ℂ) * deriv (radialFourierCoeff w k) r -
        (((k.natAbs : ℝ) ^ 2 / r ^ 2 : ℝ) : ℂ) * radialFourierCoeff w k r) =
      ((α ^ 2 : ℝ) : ℂ) * radialFourierCoeff w k r -
        ((2 * α * r : ℝ) : ℂ) * deriv (radialFourierCoeff w k) r := by
  have hr_mem : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  let g₀ : ℝ → ℂ := fun θ ↦ w ((r : ℂ) * circleMap 0 1 θ)
  let g₁ : ℝ → ℂ := fun θ ↦
    (r : ℂ) * fderiv ℝ w ((r : ℂ) * circleMap 0 1 θ) (Complex.I * circleMap 0 1 θ)
  let g₂ : ℝ → ℂ := fun θ ↦
    ((r ^ 2 : ℝ) : ℂ) *
      fderiv ℝ (fderiv ℝ w) ((r : ℂ) * circleMap 0 1 θ)
        (Complex.I * circleMap 0 1 θ) (Complex.I * circleMap 0 1 θ) -
    (r : ℂ) * fderiv ℝ w ((r : ℂ) * circleMap 0 1 θ) (circleMap 0 1 θ)
  have hz_mem : ∀ θ : ℝ, (r : ℂ) * circleMap 0 1 θ ∈ unitDisk := polarProd_mem_unitDisk hr_mem
  have hg₀_deriv : ∀ θ : ℝ, HasDerivAt g₀ (g₁ θ) θ := by
    intro θ
    have hw_diff : DifferentiableAt ℝ w ((r : ℂ) * circleMap 0 1 θ) :=
      ((hw.1 _ (hz_mem θ)).contDiffAt (Metric.isOpen_ball.mem_nhds (hz_mem θ))).differentiableAt
        two_ne_zero
    have hpath : HasDerivAt (fun t : ℝ ↦ (r : ℂ) * circleMap 0 1 t)
        ((r : ℂ) * (Complex.I * circleMap 0 1 θ)) θ :=
      (hasDerivAt_circleMap_zero_one θ).const_mul (r : ℂ)
    refine (hw_diff.hasFDerivAt.comp_hasDerivAt θ hpath).congr_deriv ?_
    have hsmul : (r : ℂ) * (Complex.I * circleMap 0 1 θ) =
        r • (Complex.I * circleMap 0 1 θ) := Complex.real_smul.symm
    rw [hsmul, map_smul, Complex.real_smul]
  have hg₁_deriv : ∀ θ : ℝ, HasDerivAt g₁ (g₂ θ) θ := by
    intro θ
    have hfd_at : ContDiffAt ℝ 1 (fderiv ℝ w) ((r : ℂ) * circleMap 0 1 θ) :=
      ((hw.1 _ (hz_mem θ)).contDiffAt (Metric.isOpen_ball.mem_nhds (hz_mem θ))).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ w) ((r : ℂ) * circleMap 0 1 θ) :=
      hfd_at.differentiableAt one_ne_zero
    have hpath : HasDerivAt (fun t : ℝ ↦ (r : ℂ) * circleMap 0 1 t)
        ((r : ℂ) * (Complex.I * circleMap 0 1 θ)) θ :=
      (hasDerivAt_circleMap_zero_one θ).const_mul (r : ℂ)
    have hvec : HasDerivAt (fun t : ℝ ↦ Complex.I * circleMap 0 1 t)
        (-(circleMap 0 1 θ)) θ := by
      refine ((hasDerivAt_circleMap_zero_one θ).const_mul Complex.I).congr_deriv ?_
      calc
        Complex.I * (Complex.I * circleMap 0 1 θ)
          = (Complex.I * Complex.I) * circleMap 0 1 θ := by ring
        _ = -(circleMap 0 1 θ) := by rw [Complex.I_mul_I]; ring
    refine (((hfd_diff.hasFDerivAt.comp_hasDerivAt θ hpath).clm_apply hvec).const_mul
      (r : ℂ)).congr_deriv ?_
    have hsmul : (r : ℂ) * (Complex.I * circleMap 0 1 θ) =
        r • (Complex.I * circleMap 0 1 θ) := Complex.real_smul.symm
    rw [hsmul, map_smul, smul_apply, Complex.real_smul, map_neg]
    dsimp only [g₂]
    push_cast
    ring
  have hpath_cont : Continuous (fun θ : ℝ ↦ (r : ℂ) * circleMap 0 1 θ) :=
    continuous_const.mul (continuous_circleMap 0 1)
  have hfd_cont : ContinuousOn (fderiv ℝ w) unitDisk := fun z hz ↦
    (((hw.1 z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt.continuousWithinAt
  have hfd2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ w)) unitDisk := by
    have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ w) unitDisk := fun z hz ↦
      (((hw.1 z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).contDiffWithinAt
    intro z hz
    exact (((hfd_cd z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt.continuousWithinAt
  have hg₂_cont : Continuous g₂ := by
    have ht1 : Continuous (fun θ : ℝ ↦
        fderiv ℝ (fderiv ℝ w) ((r : ℂ) * circleMap 0 1 θ)
          (Complex.I * circleMap 0 1 θ) (Complex.I * circleMap 0 1 θ)) :=
      ((hfd2_cont.comp_continuous hpath_cont hz_mem).clm_apply
        (continuous_const.mul (continuous_circleMap 0 1))).clm_apply
        (continuous_const.mul (continuous_circleMap 0 1))
    have ht2 : Continuous (fun θ : ℝ ↦
        fderiv ℝ w ((r : ℂ) * circleMap 0 1 θ) (circleMap 0 1 θ)) :=
      (hfd_cont.comp_continuous hpath_cont hz_mem).clm_apply (continuous_circleMap 0 1)
    exact (continuous_const.mul ht1).sub (continuous_const.mul ht2)
  have hg₁_cont : Continuous g₁ :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hg₁_deriv θ).continuousAt
  have hv_deriv : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ (circleMap 0 1 t) ^ (-k))
      (((-k : ℤ) : ℂ) * Complex.I * (circleMap 0 1 θ) ^ (-k)) θ :=
    hasDerivAt_circleMap_zero_one_zpow (-k)
  have hv'_cont : Continuous (fun θ : ℝ ↦
      ((-k : ℤ) : ℂ) * Complex.I * (circleMap 0 1 θ) ^ (-k)) :=
    continuous_const.mul ((continuous_circleMap 0 1).zpow₀ (-k) fun _ ↦ by simp)
  have hper0 : circleMap 0 1 (2 * π) = circleMap 0 1 0 := by
    simpa using circleMap_zero_one_periodic 0
  have hibp1 := integral_deriv_mul_eq_neg_mul_deriv_of_periodic
    hg₁_deriv hv_deriv hg₂_cont hv'_cont (by simp [g₁, hper0]) (by simp [hper0])
  have hibp2 := integral_deriv_mul_eq_neg_mul_deriv_of_periodic
    hg₀_deriv hv_deriv hg₁_cont hv'_cont (by simp [g₀, hper0]) (by simp [hper0])
  have hibp_combined :
      ∫ θ in (0 : ℝ)..(2 * π), g₂ θ * (circleMap 0 1 θ) ^ (-k) =
        -(((k.natAbs : ℝ) ^ 2 : ℝ) : ℂ) *
          ∫ θ in (0 : ℝ)..(2 * π), g₀ θ * (circleMap 0 1 θ) ^ (-k) := by
    have hrew1 :
        (fun θ : ℝ ↦ g₁ θ * (((-k : ℤ) : ℂ) * Complex.I * (circleMap 0 1 θ) ^ (-k))) =
        fun θ : ℝ ↦ (((-k : ℤ) : ℂ) * Complex.I) * (g₁ θ * (circleMap 0 1 θ) ^ (-k)) := by
      ext θ; ring
    have hrew2 :
        (fun θ : ℝ ↦ g₀ θ * (((-k : ℤ) : ℂ) * Complex.I * (circleMap 0 1 θ) ^ (-k))) =
        fun θ : ℝ ↦ (((-k : ℤ) : ℂ) * Complex.I) * (g₀ θ * (circleMap 0 1 θ) ^ (-k)) := by
      ext θ; ring
    rw [hibp1, hrew1, intervalIntegral.integral_const_mul, hibp2, hrew2,
      intervalIntegral.integral_const_mul]
    have hk_sq : (((-k : ℤ) : ℂ) * Complex.I) * (((-k : ℤ) : ℂ) * Complex.I) =
        -(((k.natAbs : ℝ) ^ 2 : ℝ) : ℂ) := by
      have h1 : (k : ℤ) ^ 2 = (k.natAbs : ℤ) ^ 2 := (Int.natAbs_sq k).symm
      have h2 : ((k ^ 2 : ℤ) : ℂ) = (((k.natAbs : ℤ) ^ 2 : ℤ) : ℂ) := congrArg Int.cast h1
      simp only [Int.cast_pow, Int.cast_natCast] at h2
      calc
        (((-k : ℤ) : ℂ) * Complex.I) * (((-k : ℤ) : ℂ) * Complex.I)
          = (k : ℂ) ^ 2 * (Complex.I * Complex.I) := by push_cast; ring
        _ = -((k : ℂ) ^ 2) := by rw [Complex.I_mul_I]; ring
        _ = -(((k.natAbs : ℝ) ^ 2 : ℝ) : ℂ) := by rw [h2]; push_cast; ring
    calc
      -(((((-k : ℤ) : ℂ) * Complex.I) *
          -(((((-k : ℤ) : ℂ) * Complex.I) *
            ∫ θ in (0 : ℝ)..(2 * π), g₀ θ * (circleMap 0 1 θ) ^ (-k)))))
        = ((((-k : ℤ) : ℂ) * Complex.I) * (((-k : ℤ) : ℂ) * Complex.I)) *
            ∫ θ in (0 : ℝ)..(2 * π), g₀ θ * (circleMap 0 1 θ) ^ (-k) := by ring
      _ = -(((k.natAbs : ℝ) ^ 2 : ℝ) : ℂ) *
            ∫ θ in (0 : ℝ)..(2 * π), g₀ θ * (circleMap 0 1 θ) ^ (-k) := by rw [hk_sq]
  have hu0 : radialFourierCoeff w k r =
      (((2 * π)⁻¹ : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * π), g₀ θ * (circleMap 0 1 θ) ^ (-k) := by
    rw [radialFourierCoeff_def, circleAverage_def, Complex.real_smul]
  have hu1 : deriv (radialFourierCoeff w k) r =
      (((2 * π)⁻¹ : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * π),
          fderiv ℝ w ((r : ℂ) * circleMap 0 1 θ) (circleMap 0 1 θ) *
            (circleMap 0 1 θ) ^ (-k) :=
    (hasDerivAt_radialFourierCoeff hw k hr_mem).deriv
  have hu2 : deriv (deriv (radialFourierCoeff w k)) r =
      (((2 * π)⁻¹ : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * π),
          fderiv ℝ (fderiv ℝ w) ((r : ℂ) * circleMap 0 1 θ)
            (circleMap 0 1 θ) (circleMap 0 1 θ) * (circleMap 0 1 θ) ^ (-k) :=
    (hasDerivAt_deriv_radialFourierCoeff hw k hr_mem).deriv
  have hpde : ∀ θ : ℝ,
      ((1 - r ^ 2 : ℝ) : ℂ) *
        (((r ^ 2 : ℝ) : ℂ) *
            fderiv ℝ (fderiv ℝ w) ((r : ℂ) * circleMap 0 1 θ)
              (circleMap 0 1 θ) (circleMap 0 1 θ) * (circleMap 0 1 θ) ^ (-k) +
          g₂ θ * (circleMap 0 1 θ) ^ (-k) +
          (r : ℂ) * (fderiv ℝ w ((r : ℂ) * circleMap 0 1 θ) (circleMap 0 1 θ) *
            (circleMap 0 1 θ) ^ (-k))) =
      ((r ^ 2 : ℝ) : ℂ) *
        (((α ^ 2 : ℝ) : ℂ) * (g₀ θ * (circleMap 0 1 θ) ^ (-k)) -
          ((2 * α * r : ℝ) : ℂ) *
            (fderiv ℝ w ((r : ℂ) * circleMap 0 1 θ) (circleMap 0 1 θ) *
              (circleMap 0 1 θ) ^ (-k))) := by
    intro θ
    set z : ℂ := (r : ℂ) * circleMap 0 1 θ
    have hz_norm : ‖z‖ = r := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, norm_circleMap_zero,
        abs_one, mul_one]
    have hop := (alphaOperator_eq_zero_iff α w (hz_mem θ)).mp (hw.2 z (hz_mem θ))
    rw [hz_norm] at hop
    have hfd_at : ContDiffAt ℝ 1 (fderiv ℝ w) z :=
      ((hw.1 _ (hz_mem θ)).contDiffAt (Metric.isOpen_ball.mem_nhds (hz_mem θ))).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hlap := laplacian_eq_polar_fderiv (hfd_at.differentiableAt one_ne_zero) θ
    have hfd_zz : fderiv ℝ w z z = (r : ℂ) * fderiv ℝ w z (circleMap 0 1 θ) := by
      have hz_smul : z = r • circleMap 0 1 θ := Complex.real_smul.symm
      calc
        fderiv ℝ w z z = fderiv ℝ w z (r • circleMap 0 1 θ) := by nth_rw 2 [hz_smul]
        _ = r • fderiv ℝ w z (circleMap 0 1 θ) := map_smul _ _ _
        _ = (r : ℂ) * fderiv ℝ w z (circleMap 0 1 θ) := Complex.real_smul
    rw [hlap, hfd_zz] at hop
    have hop_mul := congrArg (fun c : ℂ ↦ ((r ^ 2 : ℝ) : ℂ) * c * (circleMap 0 1 θ) ^ (-k)) hop
    simp only [Complex.ofReal_mul] at hop_mul ⊢
    linear_combination hop_mul
  have hint_eq :=
    intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := 2 * π) fun θ _ ↦ hpde θ
  have hev_cont : Continuous (fun θ : ℝ ↦ (circleMap 0 1 θ) ^ (-k)) :=
    (continuous_circleMap 0 1).zpow₀ (-k) fun _ ↦ by simp
  have hi0 : IntervalIntegrable (fun θ : ℝ ↦ g₀ θ * (circleMap 0 1 θ) ^ (-k)) volume 0 (2 * π) :=
    ((hw.1.continuousOn.comp_continuous hpath_cont hz_mem).mul hev_cont).intervalIntegrable
      0 (2 * π)
  have hi1 : IntervalIntegrable
      (fun θ : ℝ ↦
        fderiv ℝ w ((r : ℂ) * circleMap 0 1 θ) (circleMap 0 1 θ) * (circleMap 0 1 θ) ^ (-k))
      volume 0 (2 * π) :=
    (((hfd_cont.comp_continuous hpath_cont hz_mem).clm_apply
      (continuous_circleMap 0 1)).mul hev_cont).intervalIntegrable 0 (2 * π)
  have hi2 : IntervalIntegrable
      (fun θ : ℝ ↦
        fderiv ℝ (fderiv ℝ w) ((r : ℂ) * circleMap 0 1 θ)
          (circleMap 0 1 θ) (circleMap 0 1 θ) * (circleMap 0 1 θ) ^ (-k))
      volume 0 (2 * π) :=
    ((((hfd2_cont.comp_continuous hpath_cont hz_mem).clm_apply
      (continuous_circleMap 0 1)).clm_apply
      (continuous_circleMap 0 1)).mul hev_cont).intervalIntegrable 0 (2 * π)
  have hig2 : IntervalIntegrable (fun θ : ℝ ↦ g₂ θ * (circleMap 0 1 θ) ^ (-k)) volume 0 (2 * π) :=
    (hg₂_cont.mul hev_cont).intervalIntegrable 0 (2 * π)
  simp only [mul_assoc] at hint_eq
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hi2.const_mul _).add hig2) (hi1.const_mul _),
    intervalIntegral.integral_add (hi2.const_mul _) hig2,
    intervalIntegral.integral_sub (hi0.const_mul _) (hi1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hibp_combined] at hint_eq
  have hscaled := congrArg (fun c : ℂ ↦ (((2 * π)⁻¹ : ℝ) : ℂ) * c) hint_eq
  have hrel :
      ((1 - r ^ 2 : ℝ) : ℂ) *
        (((r ^ 2 : ℝ) : ℂ) * deriv (deriv (radialFourierCoeff w k)) r -
          (((k.natAbs : ℝ) ^ 2 : ℝ) : ℂ) * radialFourierCoeff w k r +
          (r : ℂ) * deriv (radialFourierCoeff w k) r) =
      ((r ^ 2 : ℝ) : ℂ) *
        (((α ^ 2 : ℝ) : ℂ) * radialFourierCoeff w k r -
          ((2 * α * r : ℝ) : ℂ) * deriv (radialFourierCoeff w k) r) := by
    rw [hu0, hu1, hu2]
    simp only [mul_assoc]
    linear_combination hscaled
  have hr2_ne : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hr.1.ne')
  apply mul_left_cancel₀ hr2_ne
  have hdiv1 : ((r ^ 2 : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_mul, sq, mul_assoc, mul_inv_cancel₀ hr.1.ne', mul_one]
  have hdiv2 : ((r ^ 2 : ℝ) : ℂ) * (((k.natAbs : ℝ) ^ 2 / r ^ 2 : ℝ) : ℂ) =
      (((k.natAbs : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ (pow_ne_zero 2 hr.1.ne')]
  calc
    ((r ^ 2 : ℝ) : ℂ) *
        (((1 - r ^ 2 : ℝ) : ℂ) *
          (deriv (deriv (radialFourierCoeff w k)) r +
            ((r⁻¹ : ℝ) : ℂ) * deriv (radialFourierCoeff w k) r -
            (((k.natAbs : ℝ) ^ 2 / r ^ 2 : ℝ) : ℂ) * radialFourierCoeff w k r))
      = ((1 - r ^ 2 : ℝ) : ℂ) *
          (((r ^ 2 : ℝ) : ℂ) * deriv (deriv (radialFourierCoeff w k)) r +
            (((r ^ 2 : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ)) * deriv (radialFourierCoeff w k) r -
            (((r ^ 2 : ℝ) : ℂ) * (((k.natAbs : ℝ) ^ 2 / r ^ 2 : ℝ) : ℂ)) *
              radialFourierCoeff w k r) := by ring
    _ = ((1 - r ^ 2 : ℝ) : ℂ) *
          (((r ^ 2 : ℝ) : ℂ) * deriv (deriv (radialFourierCoeff w k)) r -
            (((k.natAbs : ℝ) ^ 2 : ℝ) : ℂ) * radialFourierCoeff w k r +
            (r : ℂ) * deriv (radialFourierCoeff w k) r) := by
          rw [hdiv1, hdiv2]; ring
    _ = ((r ^ 2 : ℝ) : ℂ) *
          (((α ^ 2 : ℝ) : ℂ) * radialFourierCoeff w k r -
            ((2 * α * r : ℝ) : ℂ) * deriv (radialFourierCoeff w k) r) := hrel

/-! ### Properties of the radial basis mode `alphaRadialBasis α n` -/

private lemma radialFourierCoeff_alphaModePos (α : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    radialFourierCoeff (alphaModePos α n) (n : ℤ) r = (alphaRadialBasis α n r : ℂ) := by
  rw [radialFourierCoeff_def]
  have hcongr : EqOn
      (fun ζ : ℂ ↦ alphaModePos α n ((r : ℂ) * ζ) * ζ ^ (-(n : ℤ)))
      (fun _ : ℂ ↦ (alphaRadialBasis α n r : ℂ))
      (Metric.sphere (0 : ℂ) |1|) := by
    intro ζ hζ
    rw [abs_one] at hζ
    have hζ1 : ‖ζ‖ = 1 := by simpa using hζ
    have hζ_ne : ζ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hζ1; norm_num at hζ1
    have hnorm_sq : ‖(r : ℂ) * ζ‖ ^ 2 = r ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hζ1, mul_one]
    have hpow : ((r : ℂ) * ζ) ^ n * ζ ^ (-(n : ℤ)) = (r : ℂ) ^ n := by
      rw [mul_pow, mul_assoc, ← zpow_natCast ζ n, ← zpow_add₀ hζ_ne, add_neg_cancel,
        zpow_zero, mul_one]
    simp only [alphaModePos_def, alphaRadialBasis_def, hnorm_sq, Complex.ofReal_mul,
      Complex.ofReal_pow, mul_assoc, hpow]
  rw [circleAverage_congr_sphere hcongr, circleAverage_const]

private lemma alphaRadialBasis_pos {α : ℝ} (hα : -1 < α) (n : ℕ) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < alphaRadialBasis α n r := by
  set a : ℝ := -(α / 2)
  set b : ℝ := (n : ℝ) - α / 2
  set c : ℝ := (n : ℝ) + 1
  set x : ℝ := r ^ 2
  have hx0 : 0 ≤ x := sq_nonneg r
  have hx1 : x < 1 := by dsimp only [x]; nlinarith [hr.1, hr.2]
  have hc : 0 < c := by positivity
  have hac : a ≤ c := by dsimp only [a, c]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbc : b ≤ c := by dsimp only [b, c]; linarith
  have hF_pos : 0 < ordinaryHypergeometric a b c x := by
    by_cases hab : 0 ≤ a * b
    · have hmono := ordinaryHypergeometric_monotoneOn_of_mul_nonneg hc hac hbc hab
      have hle := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hx0, hx1⟩ hx0
      rw [ordinaryHypergeometric_zero] at hle
      linarith
    · have hanti := ordinaryHypergeometric_antitoneOn_of_mul_nonpos hc hac hbc (le_of_not_ge hab)
      let L : ℝ := Real.Gamma ((n : ℝ) + 1) * Real.Gamma (1 + α) /
        (Real.Gamma ((n : ℝ) + 1 + α / 2) * Real.Gamma (1 + α / 2))
      have hL_pos : 0 < L := by
        dsimp only [L]
        exact div_pos
          (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by linarith)))
          (mul_pos (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
            (Real.Gamma_pos_of_pos (by linarith)))
      have htend : Tendsto (ordinaryHypergeometric a b c) (𝓝[<] 1) (𝓝 L) :=
        tendsto_ordinaryHypergeometric_one_of_neg_half hα n
      have hL_le : L ≤ ordinaryHypergeometric a b c x := by
        by_contra hlt
        push Not at hlt
        have hev := htend.eventually (lt_mem_nhds hlt)
        obtain ⟨y, hy_lt, hy_Ioo⟩ := (hev.and (Ioo_mem_nhdsLT hx1)).exists
        have hanti_xy := hanti ⟨hx0, hx1⟩ ⟨by linarith [hy_Ioo.1], hy_Ioo.2⟩ hy_Ioo.1.le
        linarith
      linarith
  rw [alphaRadialBasis_def]
  exact mul_pos hF_pos (pow_pos hr.1 n)

private lemma contDiffOn_alphaRadialBasis (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ 2 (alphaRadialBasis α n) (Ioo (-1 : ℝ) 1) := by
  have hF_an : AnalyticOnNhd ℝ
      (ordinaryHypergeometric (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1))
      (Metric.ball (0 : ℝ) 1) :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric
      ℝ (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1)
  have hsq_maps : MapsTo (fun r : ℝ ↦ r ^ 2) (Ioo (-1 : ℝ) 1) (Metric.ball (0 : ℝ) 1) := by
    intro r hr
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (sq_nonneg r)]
    have habs : |r| < 1 := abs_lt.mpr hr
    have hsq : |r| ^ 2 < 1 ^ 2 := by gcongr
    rwa [sq_abs, one_pow] at hsq
  have hF_cd : ContDiffOn ℝ ⊤
      (ordinaryHypergeometric (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1))
      (Metric.ball (0 : ℝ) 1) := fun x hx ↦ (hF_an x hx).contDiffAt.contDiffWithinAt
  have hrad_cd : ContDiffOn ℝ 2
      (fun r : ℝ ↦ ordinaryHypergeometric (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1) (r ^ 2))
      (Ioo (-1 : ℝ) 1) :=
    (hF_cd.comp (contDiff_id.pow 2).contDiffOn hsq_maps).of_le le_top
  have hfn : alphaRadialBasis α n = fun r : ℝ ↦
      ordinaryHypergeometric (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1) (r ^ 2) * r ^ n := rfl
  rw [hfn]
  exact hrad_cd.mul ((contDiff_id.pow n).contDiffOn.of_le le_top)

/-! ### Theorem 1.2: Radial mode representation and uniqueness -/

/-- **Radial Fourier mode representation**: for $\alpha > -1$, if $w : \mathbb{C} \to \mathbb{C}$
is $\alpha$-harmonic on $\mathbb{D}$ and $k \in \mathbb{Z}$ with $n = |k|$, then there exists a
constant $C \in \mathbb{C}$ such that
$$w_k(r) = C \, \phi_{\alpha, n}(r)$$
for all $r \in (0, 1)$, where $w_k(r)$ is the $k$-th radial Fourier coefficient and
$\phi_{\alpha, n}(r) = {}_2F_1(-\alpha/2, n-\alpha/2; n+1; r^2)\,r^n$. -/
theorem radialFourierCoeff_eq_mul_alphaRadialBasis {α : ℝ} (hα : -1 < α)
    {w : ℂ → ℂ} (hw : IsAlphaHarmonic α w) (k : ℤ) :
    ∃ C : ℂ, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      radialFourierCoeff w k r = C * (alphaRadialBasis α k.natAbs r : ℂ) := by
  set n : ℕ := k.natAbs
  let u : ℝ → ℂ := radialFourierCoeff w k
  let phi : ℝ → ℝ := alphaRadialBasis α n
  let Phi : ℝ → ℂ := fun r ↦ (phi r : ℂ)
  have hu_cd : ContDiffOn ℝ 2 u (Ioo (-1 : ℝ) 1) := contDiffOn_radialFourierCoeff hw k
  have hphi_cd : ContDiffOn ℝ 2 phi (Ioo (-1 : ℝ) 1) := contDiffOn_alphaRadialBasis α n
  have hPhi_cd : ContDiffOn ℝ 2 Phi (Ioo (-1 : ℝ) 1) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hphi_cd
  have hPhi_eq : EqOn (radialFourierCoeff (alphaModePos α n) (n : ℤ)) Phi (Ioo (0 : ℝ) 1) :=
    fun _ hr ↦ radialFourierCoeff_alphaModePos α n hr.1
  have hPhi_ode : ∀ r ∈ Ioo (0 : ℝ) 1,
      ((1 - r ^ 2 : ℝ) : ℂ) *
        (deriv (deriv Phi) r + ((r⁻¹ : ℝ) : ℂ) * deriv Phi r -
          (((n : ℝ) ^ 2 / r ^ 2 : ℝ) : ℂ) * Phi r) =
        ((α ^ 2 : ℝ) : ℂ) * Phi r - ((2 * α * r : ℝ) : ℂ) * deriv Phi r := by
    intro r hr
    have hode_mode := radialFourierCoeff_ode (isAlphaHarmonic_alphaModePos α n) (n : ℤ) hr
    have hev : radialFourierCoeff (alphaModePos α n) (n : ℤ) =ᶠ[𝓝 r] Phi :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hr.1 hr.2) hPhi_eq
    have hd1 : deriv (radialFourierCoeff (alphaModePos α n) (n : ℤ)) =ᶠ[𝓝 r] deriv Phi := hev.deriv
    have hd2 : deriv (deriv (radialFourierCoeff (alphaModePos α n) (n : ℤ))) r =
        deriv (deriv Phi) r := hd1.deriv_eq
    have hnat : ((n : ℤ)).natAbs = n := Int.natAbs_natCast n
    rw [hev.self_of_nhds, hd1.self_of_nhds, hd2, hnat] at hode_mode
    exact hode_mode
  let W : ℝ → ℂ := fun r ↦
    (r : ℂ) * (((1 - r ^ 2) ^ (-α) : ℝ) : ℂ) * (deriv u r * Phi r - u r * deriv Phi r)
  have hW_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt W 0 r := by
    intro r hr
    have hr_mem : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hu_at : ContDiffAt ℝ 2 u r :=
      (hu_cd r hr_mem).contDiffAt (Ioo_mem_nhds hr_mem.1 hr_mem.2)
    have hPhi_at : ContDiffAt ℝ 2 Phi r :=
      (hPhi_cd r hr_mem).contDiffAt (Ioo_mem_nhds hr_mem.1 hr_mem.2)
    have hu_d1 : HasDerivAt u (deriv u r) r :=
      (hu_at.differentiableAt two_ne_zero).hasDerivAt
    have hu_d2 : HasDerivAt (deriv u) (deriv (deriv u) r) r := by
      have hfd1 : DifferentiableAt ℝ (fderiv ℝ u) r :=
        (hu_at.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
      exact (hfd1.clm_apply (differentiableAt_const (1 : ℝ))).hasDerivAt
    have hPhi_d1 : HasDerivAt Phi (deriv Phi r) r :=
      (hPhi_at.differentiableAt two_ne_zero).hasDerivAt
    have hPhi_d2 : HasDerivAt (deriv Phi) (deriv (deriv Phi) r) r := by
      have hfd1 : DifferentiableAt ℝ (fderiv ℝ Phi) r :=
        (hPhi_at.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
          one_ne_zero
      exact (hfd1.clm_apply (differentiableAt_const (1 : ℝ))).hasDerivAt
    have hbase : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * r) r := by
      convert (hasDerivAt_pow 2 r).const_sub (1 : ℝ) using 1; ring
    have hrpow : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) ^ (-α))
        ((-α) * (1 - r ^ 2) ^ (-α - 1) * (-2 * r)) r := by
      convert hbase.rpow_const (Or.inl h1r.ne') using 1; ring
    have hA_real : HasDerivAt (fun s : ℝ ↦ s * (1 - s ^ 2) ^ (-α))
        (1 * (1 - r ^ 2) ^ (-α) + r * ((-α) * (1 - r ^ 2) ^ (-α - 1) * (-2 * r))) r :=
      (hasDerivAt_id r).mul hrpow
    have hA : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (((1 - s ^ 2) ^ (-α) : ℝ) : ℂ))
        (((1 * (1 - r ^ 2) ^ (-α) +
            r * ((-α) * (1 - r ^ 2) ^ (-α - 1) * (-2 * r)) : ℝ) : ℂ)) r := by
      simpa only [Complex.ofReal_mul] using hA_real.ofReal_comp
    have hD : HasDerivAt (fun s : ℝ ↦ deriv u s * Phi s - u s * deriv Phi s)
        (deriv (deriv u) r * Phi r + deriv u r * deriv Phi r -
          (deriv u r * deriv Phi r + u r * deriv (deriv Phi) r)) r :=
      (hu_d2.mul hPhi_d1).sub (hu_d1.mul hPhi_d2)
    convert hA.mul hD using 1
    have hu_ode := radialFourierCoeff_ode hw k hr
    have hPhi_ode_r := hPhi_ode r hr
    have hsub_ode :
        ((1 - r ^ 2 : ℝ) : ℂ) *
          ((deriv (deriv u) r * Phi r - u r * deriv (deriv Phi) r) +
            ((r⁻¹ : ℝ) : ℂ) * (deriv u r * Phi r - u r * deriv Phi r)) =
        -((2 * α * r : ℝ) : ℂ) * (deriv u r * Phi r - u r * deriv Phi r) := by
      have hcomb := congrArg₂ (· - ·)
        (congrArg (· * Phi r) hu_ode) (congrArg (u r * ·) hPhi_ode_r)
      linear_combination hcomb
    have hpow_split : (1 - r ^ 2) ^ (-α) = (1 - r ^ 2) ^ (-α - 1) * (1 - r ^ 2) := by
      conv_lhs => rw [show -α = (-α - 1) + 1 by ring]
      rw [Real.rpow_add h1r, Real.rpow_one]
    have hr_cancel : (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hr.1.ne', Complex.ofReal_one]
    rw [hpow_split]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat] at hsub_ode ⊢
    linear_combination
      -(((1 - r ^ 2) ^ (-α - 1) : ℝ) : ℂ) * (r : ℂ) * hsub_ode +
      (((1 - r ^ 2) ^ (-α - 1) : ℝ) : ℂ) * (1 - (r : ℂ) ^ 2) *
        (deriv u r * Phi r - u r * deriv Phi r) * hr_cancel
  have hW_const : ∀ r ∈ Ioo (0 : ℝ) 1, W r = W (1 / 2) := fun r hr ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0 : ℝ) 1).isPreconnected
      (fun s hs ↦ (hW_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hW_deriv s hs).deriv) hr ⟨by norm_num, by norm_num⟩
  have hW_cont0 : ContinuousAt W 0 := by
    have h0_mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h0_nhds : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    have hu_c0 : ContinuousAt u 0 := hu_cd.continuousOn.continuousAt h0_nhds
    have hdu_c0 : ContinuousAt (deriv u) 0 := by
      have hu0 : ContDiffAt ℝ 2 u 0 := (hu_cd 0 h0_mem).contDiffAt h0_nhds
      have hfd0 : ContinuousAt (fderiv ℝ u) 0 :=
        ((hu0.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
          one_ne_zero).continuousAt
      exact hfd0.clm_apply continuousAt_const
    have hPhi_c0 : ContinuousAt Phi 0 := hPhi_cd.continuousOn.continuousAt h0_nhds
    have hdPhi_c0 : ContinuousAt (deriv Phi) 0 := by
      have hPhi0 : ContDiffAt ℝ 2 Phi 0 := (hPhi_cd 0 h0_mem).contDiffAt h0_nhds
      have hfd0 : ContinuousAt (fderiv ℝ Phi) 0 :=
        ((hPhi0.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
          one_ne_zero).continuousAt
      exact hfd0.clm_apply continuousAt_const
    have hrpow_c0 : ContinuousAt (fun s : ℝ ↦ (((1 - s ^ 2) ^ (-α) : ℝ) : ℂ)) 0 :=
      Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_const.sub (continuous_id.pow 2).continuousAt).rpow_const
          (Or.inl (by norm_num)))
    exact (Complex.continuous_ofReal.continuousAt.mul hrpow_c0).mul
      ((hdu_c0.mul hPhi_c0).sub (hu_c0.mul hdPhi_c0))
  have hW_lim0 : Tendsto W (𝓝[>] 0) (𝓝 0) := by
    have hW0 : W 0 = 0 := by simp [W]
    rw [← hW0]
    exact hW_cont0.tendsto.mono_left nhdsWithin_le_nhds
  have hW_half_zero : W (1 / 2) = 0 := by
    have hlim_const : Tendsto W (𝓝[>] 0) (𝓝 (W (1 / 2))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      exact (hW_const r hr).symm
    exact tendsto_nhds_unique hlim_const hW_lim0
  have hW_zero : ∀ r ∈ Ioo (0 : ℝ) 1, W r = 0 := fun r hr ↦ by
    rw [hW_const r hr, hW_half_zero]
  let q : ℝ → ℂ := fun r ↦ u r / Phi r
  have hq_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt q 0 r := by
    intro r hr
    have hr_mem : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have hu_at : ContDiffAt ℝ 2 u r :=
      (hu_cd r hr_mem).contDiffAt (Ioo_mem_nhds hr_mem.1 hr_mem.2)
    have hPhi_at : ContDiffAt ℝ 2 Phi r :=
      (hPhi_cd r hr_mem).contDiffAt (Ioo_mem_nhds hr_mem.1 hr_mem.2)
    have hPhi_ne : Phi r ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (alphaRadialBasis_pos hα n hr).ne'
    have hdiv := (hu_at.differentiableAt two_ne_zero).hasDerivAt.div
      (hPhi_at.differentiableAt two_ne_zero).hasDerivAt hPhi_ne
    have hWr := hW_zero r hr
    dsimp only [W] at hWr
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hfac_ne : (r : ℂ) * (((1 - r ^ 2) ^ (-α) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.1.ne')
        (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos h1r _).ne')
    have hnum_zero : deriv u r * Phi r - u r * deriv Phi r = 0 :=
      (mul_eq_zero.mp hWr).resolve_left hfac_ne
    convert hdiv using 1
    rw [hnum_zero, zero_div]
  refine ⟨q (1 / 2), fun r hr ↦ ?_⟩
  have hPhi_ne : Phi r ≠ 0 := Complex.ofReal_ne_zero.mpr (alphaRadialBasis_pos hα n hr).ne'
  have hqr : q r = q (1 / 2) :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0 : ℝ) 1).isPreconnected
      (fun s hs ↦ (hq_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hq_deriv s hs).deriv) hr ⟨by norm_num, by norm_num⟩
  exact (div_eq_iff hPhi_ne).mp hqr

/-- **Vanishing of radial Fourier modes with zero boundary limit**: for $\alpha > -1$, if $w$ is
$\alpha$-harmonic on $\mathbb{D}$ and $\lim_{r \to 1^-} w_k(r) = 0$, then $w_k(r) = 0$ for all
$r \in (0, 1)$. -/
theorem radialFourierCoeff_eq_zero_of_tendsto_zero {α : ℝ} (hα : -1 < α)
    {w : ℂ → ℂ} (hw : IsAlphaHarmonic α w) {k : ℤ}
    (htend : Tendsto (radialFourierCoeff w k) (𝓝[<] 1) (𝓝 0)) :
    ∀ r ∈ Set.Ioo (0 : ℝ) 1, radialFourierCoeff w k r = 0 := by
  obtain ⟨C, hC⟩ := radialFourierCoeff_eq_mul_alphaRadialBasis hα hw k
  set n : ℕ := k.natAbs
  let L : ℝ := Real.Gamma ((n : ℝ) + 1) * Real.Gamma (1 + α) /
    (Real.Gamma ((n : ℝ) + 1 + α / 2) * Real.Gamma (1 + α / 2))
  have hL_pos : 0 < L := by
    dsimp only [L]
    exact div_pos
      (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by linarith)))
      (mul_pos (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        (Real.Gamma_pos_of_pos (by linarith)))
  have hsq_tend : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[<] 1) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h1 : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ 2)) :=
        ((continuous_id.pow 2).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      rwa [one_pow] at h1
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      rw [mem_Iio]
      have hpos : 0 < r * (1 - r) := mul_pos hr.1 (sub_pos.mpr hr.2)
      have hr2 := hr.2
      nlinarith
  have hbasis_tend : Tendsto (alphaRadialBasis α n) (𝓝[<] 1) (𝓝 L) := by
    have hF := (tendsto_ordinaryHypergeometric_one_of_neg_half hα n).comp hsq_tend
    have hpow : Tendsto (fun r : ℝ ↦ r ^ n) (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ n)) :=
      ((continuous_id.pow n).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    rw [one_pow] at hpow
    have hmul := hF.mul hpow
    rwa [mul_one] at hmul
  have hC_tend : Tendsto (fun r : ℝ ↦ C * (alphaRadialBasis α n r : ℂ)) (𝓝[<] 1)
      (𝓝 (C * (L : ℂ))) :=
    tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hbasis_tend)
  have hC_tend0 : Tendsto (fun r : ℝ ↦ C * (alphaRadialBasis α n r : ℂ)) (𝓝[<] 1) (𝓝 0) := by
    refine htend.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact hC r hr
  have hCL_zero : C * (L : ℂ) = 0 := tendsto_nhds_unique hC_tend hC_tend0
  have hC_zero : C = 0 :=
    (mul_eq_zero.mp hCL_zero).resolve_right (Complex.ofReal_ne_zero.mpr hL_pos.ne')
  intro r hr
  rw [hC r hr, hC_zero, zero_mul]

/-- **Uniqueness for the homogeneous Dirichlet problem**: if $\alpha > -1$,
$w : \mathbb{C} \to \mathbb{C}$ is $\alpha$-harmonic on $\mathbb{D}$, continuous on
$\overline{\mathbb{D}}$, and vanishes identically on $\mathbb{T}$, then $w(z) = 0$ for all
$z \in \mathbb{D}$. -/
theorem eq_zero_on_unitDisk_of_isAlphaHarmonic_of_eq_zero_on_unitCircle
    {α : ℝ} (hα : -1 < α) {w : ℂ → ℂ} (hw : IsAlphaHarmonic α w)
    (hw_cont : ContinuousOn w (Metric.closedBall (0 : ℂ) 1))
    (hw_zero : ∀ ζ ∈ unitCircle, w ζ = 0) :
    ∀ z ∈ unitDisk, w z = 0 := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hcircle : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ, w ((r : ℂ) * circleMap 0 1 θ) = 0 := by
    intro r hr θ
    have hmaps : ∀ t : AddCircle (2 * π),
        (r : ℂ) * (AddCircle.homeomorphCircle' t : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      intro t
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le, Circle.norm_coe, mul_one]
      exact hr.2.le
    let g : C(AddCircle (2 * π), ℂ) :=
      ⟨fun t ↦ w ((r : ℂ) * (AddCircle.homeomorphCircle' t : ℂ)),
        hw_cont.comp_continuous (continuous_const.mul
          (continuous_subtype_val.comp AddCircle.homeomorphCircle'.continuous)) hmaps⟩
    have hg_apply : ∀ t : ℝ, g (t : AddCircle (2 * π)) = w ((r : ℂ) * circleMap 0 1 t) := by
      intro t
      dsimp only [g, ContinuousMap.coe_mk]
      rw [AddCircle.homeomorphCircle'_apply_mk]
      congr 2
      simp [Circle.coe_exp, circleMap]
    have hcoeff_zero : ∀ k : ℤ, fourierCoeff g k = 0 := by
      intro k
      rw [fourierCoeff_eq_intervalIntegral, zero_add, one_div, Complex.real_smul]
      have hint_eq :
          ∫ t in (0 : ℝ)..(2 * π),
              fourier (-k) (t : AddCircle (2 * π)) • g (t : AddCircle (2 * π)) =
            ∫ t in (0 : ℝ)..(2 * π),
              w ((r : ℂ) * circleMap 0 1 t) * (circleMap 0 1 t) ^ (-k) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [smul_eq_mul, hg_apply t, fourier_coe_apply, circleMap_zero_one_zpow_eq_exp]
        have hexp_eq :
            2 * π * Complex.I * ((-k : ℤ) : ℂ) * (t : ℂ) / (((2 * π : ℝ) : ℂ)) =
              ((-k : ℤ) : ℂ) * ((t : ℂ) * Complex.I) := by
          have hpi : (((2 * π : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
          field_simp [hpi]
          push_cast
          ring
        rw [hexp_eq, mul_comm]
      rw [hint_eq]
      have hrad_eq :
          (((2 * π)⁻¹ : ℝ) : ℂ) *
            ∫ t in (0 : ℝ)..(2 * π),
              w ((r : ℂ) * circleMap 0 1 t) * (circleMap 0 1 t) ^ (-k) =
            radialFourierCoeff w k r := by
        rw [radialFourierCoeff_def, circleAverage_def, Complex.real_smul]
      rw [hrad_eq]
      exact radialFourierCoeff_eq_zero_of_tendsto_zero hα hw
        (tendsto_radialFourierCoeff_one hw_cont hw_zero k) r hr
    have hsum_coeff : Summable (fourierCoeff g) := by
      have hzero : fourierCoeff g = 0 := funext hcoeff_zero
      rw [hzero]
      exact summable_zero
    have hpt := has_pointwise_sum_fourier_series_of_summable hsum_coeff (θ : AddCircle (2 * π))
    have hterms_zero :
        (fun i : ℤ ↦ fourierCoeff g i • fourier i (θ : AddCircle (2 * π))) = fun _ ↦ 0 := by
      ext i; rw [hcoeff_zero i, zero_smul]
    rw [hterms_zero] at hpt
    have hg0 : g (θ : AddCircle (2 * π)) = 0 := (hasSum_zero.unique hpt).symm
    rwa [hg_apply θ] at hg0
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    have hlim_seq : Tendsto (fun r : ℝ ↦ w ((r : ℂ) * circleMap 0 1 0)) (𝓝[>] 0) (𝓝 (w 0)) := by
      have hpath_tend : Tendsto (fun r : ℝ ↦ (r : ℂ) * circleMap 0 1 0)
          (𝓝[>] 0) (𝓝[Metric.closedBall (0 : ℂ) 1] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * circleMap 0 1 0) (𝓝[>] 0)
              (𝓝 (((0 : ℝ) : ℂ) * circleMap 0 1 0)) :=
            ((Complex.continuous_ofReal.continuousAt.tendsto).mul tendsto_const_nhds).mono_left
              nhdsWithin_le_nhds
          simpa using h1
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
          rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr.1.le, norm_circleMap_zero, abs_one, mul_one]
          exact hr.2.le
      exact (hw_cont 0 (Metric.mem_closedBall_self zero_le_one)).tendsto.comp hpath_tend
    have hlim_zero : Tendsto (fun r : ℝ ↦ w ((r : ℂ) * circleMap 0 1 0)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      exact (hcircle r hr 0).symm
    exact tendsto_nhds_unique hlim_seq hlim_zero
  · have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hr_lt : ‖z‖ < 1 := mem_unitDisk_iff.mp hz
    have hpolar : (‖z‖ : ℂ) * circleMap 0 1 (Complex.arg z) = z := by
      rw [circleMap_zero_one_eq_exp]
      exact Complex.norm_mul_exp_arg_mul_I z
    rw [← hpolar]
    exact hcircle ‖z‖ ⟨hr_pos, hr_lt⟩ (Complex.arg z)

/-- **Poisson integral representation for continuous Dirichlet data**: if $\alpha > -1$,
$u : \mathbb{C} \to \mathbb{C}$ is $\alpha$-harmonic on $\mathbb{D}$, continuous on
$\overline{\mathbb{D}}$, and agrees on $\mathbb{T}$ with a continuous function $f$, then
$u(z) = P_\alpha[f](z)$ for all $z \in \mathbb{D}$. -/
theorem eq_alphaPoissonIntegral_of_isAlphaHarmonic_of_continuousOn
    {α : ℝ} (hα : -1 < α) {u f : ℂ → ℂ} (hu : IsAlphaHarmonic α u)
    (hu_cont : ContinuousOn u (Metric.closedBall (0 : ℂ) 1))
    (hf_cont : ContinuousOn f unitCircle)
    (huf : EqOn u f unitCircle) :
    EqOn u (alphaPoissonIntegral α f) unitDisk := by
  have hf_ci : CircleIntegrable f 0 1 :=
    (hf_cont.comp (continuous_circleMap 0 1).continuousOn
      (fun t _ ↦ circleMap_mem_sphere 0 zero_le_one t)).intervalIntegrable
  have hE_harm := isAlphaHarmonic_alphaDirichletExtension α hf_ci
  have hE_cont := continuousOn_alphaDirichletExtension hα hf_cont
  let w : ℂ → ℂ := fun z ↦ u z - alphaDirichletExtension α f z
  have hw_harm : IsAlphaHarmonic α w := by
    refine ⟨hu.1.sub hE_harm.1, fun z hz ↦ ?_⟩
    have hu_at : ContDiffAt ℝ 2 u z := (hu.1 z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz)
    have hE_at : ContDiffAt ℝ 2 (alphaDirichletExtension α f) z :=
      (hE_harm.1 z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz)
    have hfd_sub : fderiv ℝ w z = fderiv ℝ u z - fderiv ℝ (alphaDirichletExtension α f) z :=
      fderiv_sub (hu_at.differentiableAt two_ne_zero) (hE_at.differentiableAt two_ne_zero)
    have hlap_sub : Laplacian.laplacian w z =
        Laplacian.laplacian u z - Laplacian.laplacian (alphaDirichletExtension α f) z :=
      hu_at.laplacian_sub hE_at
    have hop_eq : alphaOperator α w z =
        alphaOperator α u z - alphaOperator α (alphaDirichletExtension α f) z := by
      dsimp only [w]
      rw [alphaOperator_def, alphaOperator_def, alphaOperator_def, hfd_sub, hlap_sub, sub_apply]
      ring
    rw [hop_eq, hu.2 z hz, hE_harm.2 z hz, sub_self]
  have hw_cont : ContinuousOn w (Metric.closedBall (0 : ℂ) 1) := hu_cont.sub hE_cont
  have hw_zero : ∀ ζ ∈ unitCircle, w ζ = 0 := by
    intro ζ hζ
    dsimp only [w]
    rw [huf hζ, alphaDirichletExtension_eqOn_unitCircle α f hζ, sub_self]
  intro z hz
  have hsub0 := eq_zero_on_unitDisk_of_isAlphaHarmonic_of_eq_zero_on_unitCircle
    hα hw_harm hw_cont hw_zero z hz
  dsimp only [w] at hsub0
  rw [sub_eq_zero.mp hsub0, alphaDirichletExtension_eqOn_unitDisk α f hz]

/-- **Theorem 1.2**: let $\alpha > -1$ and let $f : \mathbb{C} \to \mathbb{C}$
be continuous on the unit circle $\mathbb{T}$. Then the Dirichlet extension $u$ equal to
$P_\alpha[f]$ on $\mathbb{D}$ and $f$ on $\mathbb{T}$ (`alphaDirichletExtension α f`) is the
unique function continuous on $\overline{\mathbb{D}}$ that is $\alpha$-harmonic on $\mathbb{D}$
and coincides with $f$ on $\mathbb{T}$. -/
theorem theorem_1_2 {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f unitCircle) :
    IsAlphaHarmonic α (alphaDirichletExtension α f) ∧
      ContinuousOn (alphaDirichletExtension α f) (Metric.closedBall (0 : ℂ) 1) ∧
      EqOn (alphaDirichletExtension α f) f unitCircle ∧
      ∀ u : ℂ → ℂ, IsAlphaHarmonic α u →
        ContinuousOn u (Metric.closedBall (0 : ℂ) 1) →
        EqOn u f unitCircle →
        EqOn u (alphaDirichletExtension α f) (Metric.closedBall (0 : ℂ) 1) := by
  have hf_ci : CircleIntegrable f 0 1 :=
    (hf_cont.comp (continuous_circleMap 0 1).continuousOn
      (fun t _ ↦ circleMap_mem_sphere 0 zero_le_one t)).intervalIntegrable
  refine ⟨isAlphaHarmonic_alphaDirichletExtension α hf_ci,
    continuousOn_alphaDirichletExtension hα hf_cont,
    alphaDirichletExtension_eqOn_unitCircle α f, ?_⟩
  intro u hu hu_cont huf z hz
  rw [← Metric.ball_union_sphere] at hz
  rcases hz with hz_disk | hz_circ
  · have hdisk := eq_alphaPoissonIntegral_of_isAlphaHarmonic_of_continuousOn
      hα hu hu_cont hf_cont huf hz_disk
    rw [hdisk, alphaDirichletExtension_eqOn_unitDisk α f hz_disk]
  · rw [huf hz_circ, alphaDirichletExtension_eqOn_unitCircle α f hz_circ]

end Papers.arxiv_2410_12137
