module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Sharp pointwise estimate of
   $\alpha-$harmonic functions", arXiv:2402.16062, https://arxiv.org/abs/2402.16062. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16062.Basic
public import Papers.arxiv_2402_16062.KernelPDE
public import Papers.arxiv_2402_16062.PoissonModes

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Olofsson's Poisson Representation Theorem for $\alpha$-Harmonic Functions

Self-contained formalization under standard Lean axioms of Olofsson's Poisson representation
theorem (`main.tex`, equation `\label{poisalpa}`) for
David Kalaj, *Sharp pointwise estimate of $\alpha$-harmonic functions* (`arXiv:2402.16062`):

1. Polar coordinate form of the $\alpha$-harmonic PDE $T_\alpha[f] = 0$, the resulting second-order
   radial ODE for every angular Fourier mode $a_n(r)$, and Wronskian uniqueness showing
   $a_n(r) = c_n p_{\alpha, |n|}(r)$ for all $r \in [0, 1)$.
2. Olofsson uniqueness (`eq_alphaPoissonIntegral_of_tendsto_fourierCoeff`) and bounded
   $\alpha$-harmonic Poisson representation (`exists_boundary_alphaPoissonIntegral_of_bounded` and
   its real-valued variant `exists_real_boundary_alphaPoissonIntegral_of_bounded`), proved via
   Parseval's identity and the Fourier basis on `AddCircle (2 * π)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_16062.radialFourierCoeff_eq_const_mul_mode`,
  `Papers.arxiv_2402_16062.tendsto_radialFourierCoeff_alphaPoissonIntegral`,
  `Papers.arxiv_2402_16062.eq_alphaPoissonIntegral_of_tendsto_fourierCoeff`,
  `Papers.arxiv_2402_16062.exists_boundary_alphaPoissonIntegral_of_bounded`,
  `Papers.arxiv_2402_16062.exists_real_boundary_alphaPoissonIntegral_of_bounded`.

## Source correspondence

* `main.tex` (`arXiv:2402.16062`):
  - Section 1:
    `radialFourierCoeff_eq_const_mul_mode`, `tendsto_radialFourierCoeff_alphaPoissonIntegral`,
    `eq_alphaPoissonIntegral_of_tendsto_fourierCoeff`,
    `exists_boundary_alphaPoissonIntegral_of_bounded`,
    `exists_real_boundary_alphaPoissonIntegral_of_bounded`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Papers.arxiv_2402_16062

section Helpers

private lemma unitCircleParam_add (s t : ℝ) :
    unitCircleParam (s + t) = unitCircleParam s * unitCircleParam t := by
  rw [unitCircleParam_def, unitCircleParam_def, unitCircleParam_def, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma unitCircleParam_zpow (t : ℝ) (n : ℤ) :
    unitCircleParam t ^ n = unitCircleParam ((n : ℝ) * t) := by
  rw [unitCircleParam_def, unitCircleParam_def, ← Complex.exp_int_mul]
  congr 1; push_cast; ring

private lemma unitCircleParam_periodic_two_pi : Function.Periodic unitCircleParam (2 * π) := by
  intro t
  have h2pi : unitCircleParam (2 * π) = 1 := by
    rw [unitCircleParam_def, show I * ((2 * π : ℝ) : ℂ) = 2 * π * I by push_cast; ring,
      Complex.exp_two_pi_mul_I]
  rw [unitCircleParam_add, h2pi, mul_one]

private lemma unitCircleParam_neg_int_mul_periodic (n : ℤ) :
    Function.Periodic (fun t : ℝ ↦ unitCircleParam (-((n : ℝ) * t))) (2 * π) := fun t ↦ by
  have h : Function.Periodic (fun x : ℝ ↦ unitCircleParam (((-n : ℤ) : ℝ) * x)) (2 * π) :=
    fun x ↦ by simp_rw [← unitCircleParam_zpow]; rw [unitCircleParam_periodic_two_pi x]
  simpa [Int.cast_neg, neg_mul] using h t

private lemma radial_mem_openUnitDisk {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    (r : ℂ) * unitCircleParam t ∈ openUnitDisk := by
  rw [mem_openUnitDisk_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    norm_unitCircleParam, mul_one]
  exact hr1

private lemma mul_mem_openUnitDisk {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (r : ℂ) * ζ ∈ openUnitDisk := by
  rw [mem_openUnitDisk_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hζ, mul_one]
  exact hr1

private lemma fourier_neg_two_pi_apply (n : ℤ) (t : ℝ) :
    fourier (-n) (t : AddCircle (2 * π)) = unitCircleParam (-((n : ℝ) * t)) := by
  rw [fourier_coe_apply, unitCircleParam_def]
  have h2pi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  congr 1; push_cast; field_simp [h2pi]

private lemma fourier_neg_sub_zero_apply (n : ℤ) (t : ℝ) :
    fourier (-n) ((t : ℝ) : AddCircle (2 * π - 0)) = unitCircleParam (-((n : ℝ) * t)) := by
  rw [fourier_coe_apply, unitCircleParam_def]
  have h2pi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  congr 1; push_cast; field_simp [h2pi]; ring

private lemma continuous_radial_comp {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f openUnitDisk)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun t : ℝ ↦ f ((r : ℂ) * unitCircleParam t)) :=
  continuousOn_univ.mp (hf.continuousOn.comp
    (continuous_const.mul continuous_unitCircleParam).continuousOn
    fun t _ ↦ radial_mem_openUnitDisk hr0 hr1 t)

private lemma continuous_radial_mode_integrand {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f openUnitDisk)
    (n : ℤ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun t : ℝ ↦ f ((r : ℂ) * unitCircleParam t) * unitCircleParam (-((n : ℝ) * t))) :=
  (continuous_radial_comp hf hr0 hr1).mul
    (continuous_unitCircleParam.comp (continuous_const.mul continuous_id).neg)

private lemma fourierCoeffOn_radial_eq {f : ℂ → ℂ} (n : ℤ) (r : ℝ) :
    fourierCoeffOn Real.two_pi_pos (fun t : ℝ ↦ f ((r : ℂ) * unitCircleParam t)) n =
      radialFourierCoeff f n r := by
  rw [fourierCoeffOn_eq_integral, radialFourierCoeff_def]
  simp only [sub_zero, one_div, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 2; ext t
  rw [fourier_neg_sub_zero_apply, mul_comm]

private lemma periodic_reduce_Icc {g : ℝ → ℝ} (hg : Function.Periodic g (2 * π)) (t : ℝ) :
    ∃ t₀ ∈ Icc (0 : ℝ) (2 * π), g t = g t₀ := by
  refine ⟨t - ⌊t / (2 * π)⌋ * (2 * π), ⟨?_, ?_⟩, ?_⟩
  · nlinarith [(le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (t / (2 * π)))]
  · nlinarith [(div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (t / (2 * π)))]
  · have h1 := hg.int_mul ⌊t / (2 * π)⌋ (t - ⌊t / (2 * π)⌋ * (2 * π))
    rwa [sub_add_cancel] at h1

end Helpers

/-! ### 1. Polar Coordinate PDE, Radial ODE, and Wronskian Uniqueness -/

section PolarODE

private lemma hasDerivAt_ofReal_mul (u : ℂ) (r : ℝ) :
    HasDerivAt (fun ρ : ℝ ↦ (ρ : ℂ) * u) u r := by
  simpa using ((hasDerivAt_id r).ofReal_comp).mul_const u

private lemma hasDerivAt_unitCircleParam (t : ℝ) :
    HasDerivAt unitCircleParam (I * unitCircleParam t) t := by
  have h1 : HasDerivAt (fun θ : ℝ ↦ I * (θ : ℂ)) I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).const_mul I
  have hfun : unitCircleParam = fun θ : ℝ ↦ Complex.exp (I * (θ : ℂ)) := funext unitCircleParam_def
  rw [hfun]; simpa only [mul_comm I] using h1.cexp

private lemma bilinear_polar_laplacian (B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (t : ℝ) :
    B (unitCircleParam t) (unitCircleParam t) +
      B (I * unitCircleParam t) (I * unitCircleParam t) = B 1 1 + B I I := by
  set a : ℝ := Real.cos t
  set b : ℝ := Real.sin t
  have hu : unitCircleParam t = a • (1 : ℂ) + b • I := by
    rw [unitCircleParam_def, mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.real_smul, Complex.real_smul, mul_one]
  have hIu : I * unitCircleParam t = (-b) • (1 : ℂ) + a • I := by
    rw [hu, mul_add, Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul]
    push_cast; ring_nf; rw [I_sq]; ring
  have hpyth : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq t
  have hlin : ∀ (x y : ℝ), B (x • (1 : ℂ) + y • I) (x • (1 : ℂ) + y • I) =
      (x : ℂ) * ((x : ℂ) * B 1 1 + (y : ℂ) * B 1 I) +
        (y : ℂ) * ((x : ℂ) * B I 1 + (y : ℂ) * B I I) := fun x y ↦ by
    simp only [map_add, add_apply, map_smul, smul_apply]
    simp only [Complex.real_smul]
    ring
  rw [hIu, hu, hlin a b, hlin (-b) a]
  rw [show (a : ℂ) * ((a : ℂ) * B 1 1 + (b : ℂ) * B 1 I) +
      (b : ℂ) * ((a : ℂ) * B I 1 + (b : ℂ) * B I I) +
      (((-b : ℝ) : ℂ) * (((-b : ℝ) : ℂ) * B 1 1 + (a : ℂ) * B 1 I) +
        (a : ℂ) * (((-b : ℝ) : ℂ) * B I 1 + (a : ℂ) * B I I)) =
      ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) * B 1 1 + ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) * B I I by
    push_cast; ring, hpyth, one_mul, one_mul]

private lemma four_mul_wirtinger_laplacian {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    4 * planarWirtingerDeriv (planarWirtingerDerivBar f) z =
      fderiv ℝ (fderiv ℝ f) z 1 1 + fderiv ℝ (fderiv ℝ f) z I I := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hsymm : fderiv ℝ (fderiv ℝ f) z 1 I = fderiv ℝ (fderiv ℝ f) z I 1 :=
    (hf.isSymmSndFDerivAt (by simp)).eq 1 I
  let W : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
    (2 : ℂ)⁻¹ • (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ) + I • ContinuousLinearMap.apply ℝ ℂ I)
  have hbar : planarWirtingerDerivBar f = fun w ↦ W (fderiv ℝ f w) := by
    ext w; simp [planarWirtingerDerivBar_eq_fderiv, W, smul_eq_mul]; ring
  have hfd : fderiv ℝ (planarWirtingerDerivBar f) z = W.comp (fderiv ℝ (fderiv ℝ f) z) := by
    rw [hbar]; exact (W.hasFDerivAt.comp z hf'.hasFDerivAt).fderiv
  rw [planarWirtingerDeriv_eq_fderiv, hfd]
  simp [ContinuousLinearMap.comp_apply, W, smul_eq_mul, hsymm]; ring_nf; rw [I_sq]; ring

private lemma polar_pde_pointwise {α : ℝ} {f : ℂ → ℂ} (hf : IsAlphaHarmonic α f)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (t : ℝ) :
    let u := unitCircleParam t
    let z := (r : ℂ) * u
    let g_r := fderiv ℝ f z u
    let g_rr := fderiv ℝ (fderiv ℝ f) z u u
    let g_tt := fderiv ℝ (fderiv ℝ f) z ((r : ℂ) * (I * u)) ((r : ℂ) * (I * u)) -
      fderiv ℝ f z ((r : ℂ) * u)
    ((1 - r ^ 2 : ℝ) : ℂ) *
        (g_rr + ((r⁻¹ : ℝ) : ℂ) * g_r + (((r ^ 2)⁻¹ : ℝ) : ℂ) * g_tt) +
      ((2 * α * r : ℝ) : ℂ) * g_r - ((α ^ 2 : ℝ) : ℂ) * f z = 0 := by
  intro u z g_r g_rr g_tt
  have hz : z ∈ openUnitDisk := radial_mem_openUnitDisk hr0.le hr1 t
  have hf2 : ContDiffAt ℝ 2 f z := hf.contDiffOn.contDiffAt (isOpen_openUnitDisk.mem_nhds hz)
  have hnormz : ‖z‖ = r := by
    dsimp only [z, u]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_unitCircleParam, mul_one]
  have hop := hf.op_eq_zero hz
  rw [alphaHarmonicOp_def, hnormz] at hop
  have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hradial : z * planarWirtingerDeriv f z + star z * planarWirtingerDerivBar f z =
      (r : ℂ) * g_r := by
    have h1 := fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f z z
    have h2 : fderiv ℝ f z z = (r : ℂ) * g_r := by
      dsimp only [g_r, z]; rw [← Complex.real_smul, map_smul, Complex.real_smul]
    rw [← h2, h1, RCLike.star_def]; ring
  have hlap : g_rr + ((r⁻¹ : ℝ) : ℂ) * g_r + (((r ^ 2)⁻¹ : ℝ) : ℂ) * g_tt =
      4 * planarWirtingerDeriv (planarWirtingerDerivBar f) z := by
    have hscale1 : fderiv ℝ (fderiv ℝ f) z ((r : ℂ) * (I * u)) ((r : ℂ) * (I * u)) =
        ((r ^ 2 : ℝ) : ℂ) * fderiv ℝ (fderiv ℝ f) z (I * u) (I * u) := by
      rw [show (r : ℂ) * (I * u) = r • (I * u) from Complex.real_smul.symm, map_smul, map_smul]
      change r • (r • fderiv ℝ (fderiv ℝ f) z (I * u) (I * u)) = _
      rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
    have hscale2 : fderiv ℝ f z ((r : ℂ) * u) = (r : ℂ) * g_r := by
      dsimp only [g_r]; rw [← Complex.real_smul, map_smul, Complex.real_smul]
    have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    dsimp only [g_tt]
    rw [hscale1, hscale2, four_mul_wirtinger_laplacian hf2,
      ← bilinear_polar_laplacian (fderiv ℝ (fderiv ℝ f) z) t]
    dsimp only [g_rr, u]; push_cast; field_simp [hrne]; ring
  rw [hlap]
  have hc1 : (((1 - r ^ 2) ^ (α + 1) : ℝ) : ℂ) * (((1 - r ^ 2) ^ (-α - 1) : ℝ) : ℂ) = 1 := by
    exact_mod_cast (by rw [← Real.rpow_add h1r_pos, show α + 1 + (-α - 1) = 0 by ring,
      Real.rpow_zero] : ((1 - r ^ 2) ^ (α + 1) : ℝ) * (1 - r ^ 2) ^ (-α - 1) = 1)
  have hc2 : (((1 - r ^ 2) ^ (α + 1) : ℝ) : ℂ) * (((1 - r ^ 2) ^ (-α) : ℝ) : ℂ) =
      ((1 - r ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast (by rw [← Real.rpow_add h1r_pos, show α + 1 + (-α) = 1 by ring,
      Real.rpow_one] : ((1 - r ^ 2) ^ (α + 1) : ℝ) * (1 - r ^ 2) ^ (-α) = 1 - r ^ 2)
  have hclear : ((1 - r ^ 2 : ℝ) : ℂ) * (4 * planarWirtingerDeriv (planarWirtingerDerivBar f) z) +
      ((2 * α * r : ℝ) : ℂ) * g_r - ((α ^ 2 : ℝ) : ℂ) * f z =
      (4 : ℂ) * (((1 - r ^ 2) ^ (α + 1) : ℝ) : ℂ) *
        (-(((α ^ 2 / 4 : ℝ) * (1 - r ^ 2) ^ (-α - 1) : ℝ) : ℂ) * f z +
          (((α / 2 : ℝ) * (1 - r ^ 2) ^ (-α - 1) : ℝ) : ℂ) *
            (z * planarWirtingerDeriv f z + star z * planarWirtingerDerivBar f z) +
          (((1 - r ^ 2) ^ (-α) : ℝ) : ℂ) *
            planarWirtingerDeriv (planarWirtingerDerivBar f) z) := by
    rw [hradial]; set P := planarWirtingerDeriv (planarWirtingerDerivBar f) z
    rw [show (4 : ℂ) * (((1 - r ^ 2) ^ (α + 1) : ℝ) : ℂ) *
        (-(((α ^ 2 / 4 : ℝ) * (1 - r ^ 2) ^ (-α - 1) : ℝ) : ℂ) * f z +
          (((α / 2 : ℝ) * (1 - r ^ 2) ^ (-α - 1) : ℝ) : ℂ) * ((r : ℂ) * g_r) +
          (((1 - r ^ 2) ^ (-α) : ℝ) : ℂ) * P) =
        (-((α : ℂ) ^ 2 * f z) + 2 * (α : ℂ) * (r : ℂ) * g_r) *
          ((((1 - r ^ 2) ^ (α + 1) : ℝ) : ℂ) * (((1 - r ^ 2) ^ (-α - 1) : ℝ) : ℂ)) +
        4 * P * ((((1 - r ^ 2) ^ (α + 1) : ℝ) : ℂ) * (((1 - r ^ 2) ^ (-α) : ℝ) : ℂ)) by
      push_cast; ring, hc1, hc2, mul_one]
    push_cast; ring
  rw [hclear, hop, mul_zero]

private lemma radial_fourier_ibp {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f openUnitDisk)
    (n : ℤ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ t in (0 : ℝ)..(2 * π),
      (fderiv ℝ (fderiv ℝ f) ((r : ℂ) * unitCircleParam t)
          ((r : ℂ) * (I * unitCircleParam t)) ((r : ℂ) * (I * unitCircleParam t)) -
        fderiv ℝ f ((r : ℂ) * unitCircleParam t) ((r : ℂ) * unitCircleParam t)) *
        unitCircleParam (-((n : ℝ) * t)) =
    -((n : ℂ) ^ 2) * ∫ t in (0 : ℝ)..(2 * π),
      f ((r : ℂ) * unitCircleParam t) * unitCircleParam (-((n : ℝ) * t)) := by
  let G : ℝ → ℂ := fun t ↦ f ((r : ℂ) * unitCircleParam t)
  let G' : ℝ → ℂ := fun t ↦
    fderiv ℝ f ((r : ℂ) * unitCircleParam t) ((r : ℂ) * (I * unitCircleParam t))
  let G'' : ℝ → ℂ := fun t ↦
    fderiv ℝ (fderiv ℝ f) ((r : ℂ) * unitCircleParam t)
      ((r : ℂ) * (I * unitCircleParam t)) ((r : ℂ) * (I * unitCircleParam t)) -
    fderiv ℝ f ((r : ℂ) * unitCircleParam t) ((r : ℂ) * unitCircleParam t)
  let e : ℝ → ℂ := fun t ↦ unitCircleParam (-((n : ℝ) * t))
  let de : ℝ → ℂ := fun t ↦ (-(I * (n : ℂ))) * e t
  have hmem : ∀ t : ℝ, (r : ℂ) * unitCircleParam t ∈ openUnitDisk :=
    radial_mem_openUnitDisk hr0.le hr1
  have he_deriv : ∀ t : ℝ, HasDerivAt e (de t) t := fun t ↦ by
    have hmul : HasDerivAt (fun θ : ℝ ↦ I * (((-(n : ℝ) * θ : ℝ) : ℂ)))
        (-(I * (n : ℂ))) t := by
      have h := (((hasDerivAt_id t).const_mul (-(n : ℝ))).ofReal_comp).const_mul I
      exact h.congr_deriv (by push_cast; ring)
    have hexp : HasDerivAt (fun θ : ℝ ↦ unitCircleParam (-(n : ℝ) * θ))
        (unitCircleParam (-(n : ℝ) * t) * (-(I * (n : ℂ)))) t := by
      simpa only [unitCircleParam_def] using hmul.cexp
    simpa only [e, de, neg_mul, mul_comm (-(I * (n : ℂ)))] using hexp
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (G' t) t := fun t ↦
    ((hf.contDiffAt (isOpen_openUnitDisk.mem_nhds (hmem t))).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_unitCircleParam t).const_mul (r : ℂ))
  have hG'_deriv : ∀ t : ℝ, HasDerivAt G' (G'' t) t := fun t ↦ by
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) ((r : ℂ) * unitCircleParam t) :=
      ((hf.contDiffAt (isOpen_openUnitDisk.mem_nhds (hmem t))).fderiv_right
        (m := 1) le_rfl).differentiableAt one_ne_zero
    have h1 := hfd_diff.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_unitCircleParam t).const_mul (r : ℂ))
    have h2 : HasDerivAt (fun θ : ℝ ↦ (r : ℂ) * (I * unitCircleParam θ))
        (-((r : ℂ) * unitCircleParam t)) t := by
      rw [show -((r : ℂ) * unitCircleParam t) = (r : ℂ) * (I * (I * unitCircleParam t)) by
        rw [← mul_assoc I I, I_mul_I]; ring]
      exact ((hasDerivAt_unitCircleParam t).const_mul I).const_mul (r : ℂ)
    have hd := h1.clm_apply h2
    simp only [Function.comp_def, map_neg, ← sub_eq_add_neg] at hd
    exact hd
  have hcont_fd : Continuous (fun t : ℝ ↦ fderiv ℝ f ((r : ℂ) * unitCircleParam t)) :=
    continuousOn_univ.mp ((hf.continuousOn_fderiv_of_isOpen isOpen_openUnitDisk (by norm_num)).comp
      (continuous_const.mul continuous_unitCircleParam).continuousOn fun t _ ↦ hmem t)
  have hcont_fd2 : Continuous (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ f) ((r : ℂ) * unitCircleParam t)) :=
    continuousOn_univ.mp (((hf.fderiv_of_isOpen isOpen_openUnitDisk (m := 1)
      (by norm_num)).continuousOn_fderiv_of_isOpen isOpen_openUnitDisk le_rfl).comp
      (continuous_const.mul continuous_unitCircleParam).continuousOn fun t _ ↦ hmem t)
  have hcont_G' : Continuous G' :=
    hcont_fd.clm_apply (continuous_const.mul (continuous_const.mul continuous_unitCircleParam))
  have hcont_G'' : Continuous G'' :=
    ((hcont_fd2.clm_apply
        (continuous_const.mul (continuous_const.mul continuous_unitCircleParam))).clm_apply
      (continuous_const.mul (continuous_const.mul continuous_unitCircleParam))).sub
      (hcont_fd.clm_apply (continuous_const.mul continuous_unitCircleParam))
  have hcont_de : Continuous de :=
    continuous_const.mul (continuous_unitCircleParam.comp (continuous_const.mul continuous_id).neg)
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := 2 * π) (u := e) (u' := de) (v := G') (v' := G'')
    (fun t _ ↦ he_deriv t) (fun t _ ↦ hG'_deriv t)
    (hcont_de.intervalIntegrable _ _) (hcont_G''.intervalIntegrable _ _)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := 2 * π) (u := e) (u' := de) (v := G) (v' := G')
    (fun t _ ↦ he_deriv t) (fun t _ ↦ hG_deriv t)
    (hcont_de.intervalIntegrable _ _) (hcont_G'.intervalIntegrable _ _)
  have he_per : e (2 * π) = e 0 := by
    simpa [e, zero_add] using unitCircleParam_neg_int_mul_periodic n 0
  have hG_per : G (2 * π) = G 0 := by
    dsimp only [G]; rw [show (2 * π : ℝ) = 0 + 2 * π by ring, unitCircleParam_periodic_two_pi 0]
  have hG'_per : G' (2 * π) = G' 0 := by
    dsimp only [G']; rw [show (2 * π : ℝ) = 0 + 2 * π by ring, unitCircleParam_periodic_two_pi 0]
  rw [he_per, hG'_per, sub_self, zero_sub] at hibp1
  rw [he_per, hG_per, sub_self, zero_sub] at hibp2
  change (∫ t in (0 : ℝ)..(2 * π), G'' t * e t) =
    -((n : ℂ) ^ 2) * ∫ t in (0 : ℝ)..(2 * π), G t * e t
  rw [show (∫ t in (0 : ℝ)..(2 * π), G'' t * e t) = ∫ t in (0 : ℝ)..(2 * π), e t * G'' t by
      congr 1; ext t; ring, hibp1,
    show (∫ t in (0 : ℝ)..(2 * π), de t * G' t) =
      (-(I * (n : ℂ))) * ∫ t in (0 : ℝ)..(2 * π), e t * G' t by
      dsimp only [de]; simp_rw [mul_assoc]; rw [intervalIntegral.integral_const_mul],
    hibp2,
    show (∫ t in (0 : ℝ)..(2 * π), de t * G t) =
      (-(I * (n : ℂ))) * ∫ t in (0 : ℝ)..(2 * π), G t * e t by
      dsimp only [de]
      rw [show (fun t : ℝ ↦ -(I * (n : ℂ)) * e t * G t) =
        fun t : ℝ ↦ -(I * (n : ℂ)) * (G t * e t) by ext t; ring,
        intervalIntegral.integral_const_mul]]
  ring_nf; rw [I_sq]; ring

private def radialModeDeriv (f : ℂ → ℂ) (n : ℤ) (r : ℝ) : ℂ :=
  (2 * π : ℂ)⁻¹ *
    ∫ t in (0 : ℝ)..(2 * π),
      fderiv ℝ f ((r : ℂ) * unitCircleParam t) (unitCircleParam t) *
        unitCircleParam (-((n : ℝ) * t))

private def radialModeDeriv2 (f : ℂ → ℂ) (n : ℤ) (r : ℝ) : ℂ :=
  (2 * π : ℂ)⁻¹ *
    ∫ t in (0 : ℝ)..(2 * π),
      fderiv ℝ (fderiv ℝ f) ((r : ℂ) * unitCircleParam t)
        (unitCircleParam t) (unitCircleParam t) * unitCircleParam (-((n : ℝ) * t))

private lemma hasDerivAt_radialFourierCoeff {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f openUnitDisk)
    (n : ℤ) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (radialFourierCoeff f n) (radialModeDeriv f n r₀) r₀ := by
  set R : ℝ := (r₀ + 1) / 2
  have hR_lt : R < 1 := by dsimp only [R]; linarith [hr₀.2]
  have hr₀_lt : r₀ < R := by dsimp only [R]; linarith [hr₀.2]
  have hsub : closedBall (0 : ℂ) R ⊆ openUnitDisk := fun z hz ↦
    mem_openUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hR_lt)
  have hfd_cont : ContinuousOn (fderiv ℝ f) openUnitDisk :=
    hf.continuousOn_fderiv_of_isOpen isOpen_openUnitDisk (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hfd_cont.mono hsub)
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  let F : ℝ → ℝ → ℂ := fun r t ↦ f ((r : ℂ) * unitCircleParam t) * unitCircleParam (-((n : ℝ) * t))
  let F' : ℝ → ℝ → ℂ := fun r t ↦
    fderiv ℝ f ((r : ℂ) * unitCircleParam t) (unitCircleParam t) * unitCircleParam (-((n : ℝ) * t))
  have hmem : ∀ r ∈ Ioo (0 : ℝ) R, ∀ t : ℝ, (r : ℂ) * unitCircleParam t ∈ closedBall (0 : ℂ) R :=
    fun r hr t ↦ by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        norm_unitCircleParam, mul_one]
      exact hr.2.le
  have hF_cont : ∀ r ∈ Ioo (0 : ℝ) R, Continuous (F r) := fun r hr ↦
    continuous_radial_mode_integrand hf n hr.1.le (hr.2.trans hR_lt)
  have hF'_cont : Continuous (F' r₀) :=
    ((continuousOn_univ.mp (hfd_cont.comp
      (continuous_const.mul continuous_unitCircleParam).continuousOn
      fun t _ ↦ hsub (hmem r₀ ⟨hr₀.1, hr₀_lt⟩ t))).clm_apply continuous_unitCircleParam).mul
      (continuous_unitCircleParam.comp (continuous_const.mul continuous_id).neg)
  have hderiv_pt : ∀ᵐ t ∂μ, ∀ r ∈ Ioo (0 : ℝ) R, HasDerivAt (fun ρ ↦ F ρ t) (F' r t) r :=
    Eventually.of_forall fun t r hr ↦ by
      have hf2 := hf.contDiffAt (isOpen_openUnitDisk.mem_nhds (hsub (hmem r hr t)))
      exact ((hf2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r
        (hasDerivAt_ofReal_mul (unitCircleParam t) r)).mul_const _
  have hbound_pt : ∀ᵐ t ∂μ, ∀ r ∈ Ioo (0 : ℝ) R, ‖F' r t‖ ≤ M :=
    Eventually.of_forall fun t r hr ↦ by
      dsimp only [F']; rw [norm_mul, norm_unitCircleParam, mul_one]
      calc ‖fderiv ℝ f ((r : ℂ) * unitCircleParam t) (unitCircleParam t)‖
          ≤ ‖fderiv ℝ f ((r : ℂ) * unitCircleParam t)‖ * ‖unitCircleParam t‖ :=
            (fderiv ℝ f _).le_opNorm _
        _ ≤ M * 1 := mul_le_mul (hM _ (hmem r hr t)) (norm_unitCircleParam _).le
            (norm_nonneg _) ((norm_nonneg _).trans (hM _ (hmem r hr t)))
        _ = M := mul_one _
  have hs_nhds : Ioo (0 : ℝ) R ∈ 𝓝 r₀ := Ioo_mem_nhds hr₀.1 hr₀_lt
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (Eventually.mono hs_nhds fun r hr ↦ (hF_cont r hr).aestronglyMeasurable)
    (hF_cont r₀ ⟨hr₀.1, hr₀_lt⟩).integrableOn_Ioc
    hF'_cont.aestronglyMeasurable hbound_pt (integrable_const M) hderiv_pt).2
  convert hdiff.const_mul (2 * π : ℂ)⁻¹ using 1
  · ext r; rw [radialFourierCoeff_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  · rw [radialModeDeriv, intervalIntegral.integral_of_le Real.two_pi_pos.le]

private lemma hasDerivAt_radialModeDeriv {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f openUnitDisk)
    (n : ℤ) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (radialModeDeriv f n) (radialModeDeriv2 f n r₀) r₀ := by
  set R : ℝ := (r₀ + 1) / 2
  have hR_lt : R < 1 := by dsimp only [R]; linarith [hr₀.2]
  have hr₀_lt : r₀ < R := by dsimp only [R]; linarith [hr₀.2]
  have hsub : closedBall (0 : ℂ) R ⊆ openUnitDisk := fun z hz ↦
    mem_openUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hR_lt)
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ f) openUnitDisk :=
    hf.fderiv_of_isOpen isOpen_openUnitDisk (m := 1) (by norm_num)
  have hfd2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ f)) openUnitDisk :=
    hfd_cd.continuousOn_fderiv_of_isOpen isOpen_openUnitDisk le_rfl
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hfd2_cont.mono hsub)
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  let F : ℝ → ℝ → ℂ := fun r t ↦
    fderiv ℝ f ((r : ℂ) * unitCircleParam t) (unitCircleParam t) * unitCircleParam (-((n : ℝ) * t))
  let F' : ℝ → ℝ → ℂ := fun r t ↦
    fderiv ℝ (fderiv ℝ f) ((r : ℂ) * unitCircleParam t)
      (unitCircleParam t) (unitCircleParam t) * unitCircleParam (-((n : ℝ) * t))
  have hmem : ∀ r ∈ Ioo (0 : ℝ) R, ∀ t : ℝ, (r : ℂ) * unitCircleParam t ∈ closedBall (0 : ℂ) R :=
    fun r hr t ↦ by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        norm_unitCircleParam, mul_one]
      exact hr.2.le
  have hF_cont : ∀ r ∈ Ioo (0 : ℝ) R, Continuous (F r) := fun r hr ↦
    ((continuousOn_univ.mp (hfd_cd.continuousOn.comp
      (continuous_const.mul continuous_unitCircleParam).continuousOn
      fun t _ ↦ hsub (hmem r hr t))).clm_apply continuous_unitCircleParam).mul
      (continuous_unitCircleParam.comp (continuous_const.mul continuous_id).neg)
  have hF'_cont : Continuous (F' r₀) :=
    (((continuousOn_univ.mp (hfd2_cont.comp
      (continuous_const.mul continuous_unitCircleParam).continuousOn
      fun t _ ↦ hsub (hmem r₀ ⟨hr₀.1, hr₀_lt⟩ t))).clm_apply continuous_unitCircleParam).clm_apply
      continuous_unitCircleParam).mul
      (continuous_unitCircleParam.comp (continuous_const.mul continuous_id).neg)
  have hderiv_pt : ∀ᵐ t ∂μ, ∀ r ∈ Ioo (0 : ℝ) R, HasDerivAt (fun ρ ↦ F ρ t) (F' r t) r :=
    Eventually.of_forall fun t r hr ↦ by
      have hf2 := hf.contDiffAt (isOpen_openUnitDisk.mem_nhds (hsub (hmem r hr t)))
      have hfd_diff := (hf2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      have h2 := (hfd_diff.hasFDerivAt.comp_hasDerivAt r
        (hasDerivAt_ofReal_mul (unitCircleParam t) r)).clm_apply
        (hasDerivAt_const r (unitCircleParam t))
      simp only [Function.comp_def, map_zero, add_zero] at h2
      exact h2.mul_const _
  have hbound_pt : ∀ᵐ t ∂μ, ∀ r ∈ Ioo (0 : ℝ) R, ‖F' r t‖ ≤ M :=
    Eventually.of_forall fun t r hr ↦ by
      dsimp only [F']; rw [norm_mul, norm_unitCircleParam, mul_one]
      calc ‖fderiv ℝ (fderiv ℝ f) ((r : ℂ) * unitCircleParam t) (unitCircleParam t)
            (unitCircleParam t)‖
          ≤ ‖fderiv ℝ (fderiv ℝ f) ((r : ℂ) * unitCircleParam t) (unitCircleParam t)‖ *
              ‖unitCircleParam t‖ := (fderiv ℝ (fderiv ℝ f) _ _).le_opNorm _
        _ ≤ (‖fderiv ℝ (fderiv ℝ f) ((r : ℂ) * unitCircleParam t)‖ * ‖unitCircleParam t‖) *
              ‖unitCircleParam t‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) _).le_opNorm _) (norm_nonneg _)
        _ ≤ M * 1 * 1 := by
            rw [norm_unitCircleParam]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hM _ (hmem r hr t)) zero_le_one) zero_le_one
        _ = M := by ring
  have hs_nhds : Ioo (0 : ℝ) R ∈ 𝓝 r₀ := Ioo_mem_nhds hr₀.1 hr₀_lt
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (Eventually.mono hs_nhds fun r hr ↦ (hF_cont r hr).aestronglyMeasurable)
    (hF_cont r₀ ⟨hr₀.1, hr₀_lt⟩).integrableOn_Ioc
    hF'_cont.aestronglyMeasurable hbound_pt (integrable_const M) hderiv_pt).2
  convert hdiff.const_mul (2 * π : ℂ)⁻¹ using 1
  · ext r; rw [radialModeDeriv, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  · rw [radialModeDeriv2, intervalIntegral.integral_of_le Real.two_pi_pos.le]

private lemma radialMode_ode {α : ℝ} {f : ℂ → ℂ} (hf : IsAlphaHarmonic α f)
    (n : ℤ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ((1 - r ^ 2 : ℝ) : ℂ) *
        (radialModeDeriv2 f n r + ((r⁻¹ : ℝ) : ℂ) * radialModeDeriv f n r -
          ((n : ℂ) ^ 2) * (((r ^ 2)⁻¹ : ℝ) : ℂ) * radialFourierCoeff f n r) +
      ((2 * α * r : ℝ) : ℂ) * radialModeDeriv f n r -
      ((α ^ 2 : ℝ) : ℂ) * radialFourierCoeff f n r = 0 := by
  have hmem := radial_mem_openUnitDisk hr0.le hr1
  have hcont_fd : Continuous (fun t : ℝ ↦ fderiv ℝ f ((r : ℂ) * unitCircleParam t)) :=
    continuousOn_univ.mp ((hf.contDiffOn.continuousOn_fderiv_of_isOpen isOpen_openUnitDisk
      (by norm_num)).comp (continuous_const.mul continuous_unitCircleParam).continuousOn
      fun t _ ↦ hmem t)
  have hcont_fd2 : Continuous (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ f) ((r : ℂ) * unitCircleParam t)) :=
    continuousOn_univ.mp (((hf.contDiffOn.fderiv_of_isOpen isOpen_openUnitDisk (m := 1)
      (by norm_num)).continuousOn_fderiv_of_isOpen isOpen_openUnitDisk le_rfl).comp
      (continuous_const.mul continuous_unitCircleParam).continuousOn fun t _ ↦ hmem t)
  let e : ℝ → ℂ := fun t ↦ unitCircleParam (-((n : ℝ) * t))
  have hcont_e : Continuous e :=
    continuous_unitCircleParam.comp (continuous_const.mul continuous_id).neg
  let g0 : ℝ → ℂ := fun t ↦ f ((r : ℂ) * unitCircleParam t) * e t
  let g1 : ℝ → ℂ := fun t ↦ fderiv ℝ f ((r : ℂ) * unitCircleParam t) (unitCircleParam t) * e t
  let g2 : ℝ → ℂ := fun t ↦
    fderiv ℝ (fderiv ℝ f) ((r : ℂ) * unitCircleParam t)
      (unitCircleParam t) (unitCircleParam t) * e t
  let gtt : ℝ → ℂ := fun t ↦
    (fderiv ℝ (fderiv ℝ f) ((r : ℂ) * unitCircleParam t)
        ((r : ℂ) * (I * unitCircleParam t)) ((r : ℂ) * (I * unitCircleParam t)) -
      fderiv ℝ f ((r : ℂ) * unitCircleParam t) ((r : ℂ) * unitCircleParam t)) * e t
  have hi0 : IntervalIntegrable g0 volume 0 (2 * π) :=
    ((continuous_radial_comp hf.contDiffOn hr0.le hr1).mul hcont_e).intervalIntegrable _ _
  have hi1 : IntervalIntegrable g1 volume 0 (2 * π) :=
    ((hcont_fd.clm_apply continuous_unitCircleParam).mul hcont_e).intervalIntegrable _ _
  have hi2 : IntervalIntegrable g2 volume 0 (2 * π) :=
    (((hcont_fd2.clm_apply continuous_unitCircleParam).clm_apply
      continuous_unitCircleParam).mul hcont_e).intervalIntegrable _ _
  have hitt : IntervalIntegrable gtt volume 0 (2 * π) :=
    ((((hcont_fd2.clm_apply (continuous_const.mul
        (continuous_const.mul continuous_unitCircleParam))).clm_apply (continuous_const.mul
        (continuous_const.mul continuous_unitCircleParam))).sub
        (hcont_fd.clm_apply (continuous_const.mul continuous_unitCircleParam))).mul
      hcont_e).intervalIntegrable _ _
  have hint_zero : ∫ t in (0 : ℝ)..(2 * π),
      (((1 - r ^ 2 : ℝ) : ℂ) * g2 t +
        (((1 - r ^ 2 : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) + ((2 * α * r : ℝ) : ℂ)) * g1 t +
        (((1 - r ^ 2 : ℝ) : ℂ) * (((r ^ 2)⁻¹ : ℝ) : ℂ)) * gtt t -
        ((α ^ 2 : ℝ) : ℂ) * g0 t) = 0 := by
    have hpt : ∀ t : ℝ, ((1 - r ^ 2 : ℝ) : ℂ) * g2 t +
        (((1 - r ^ 2 : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) + ((2 * α * r : ℝ) : ℂ)) * g1 t +
        (((1 - r ^ 2 : ℝ) : ℂ) * (((r ^ 2)⁻¹ : ℝ) : ℂ)) * gtt t -
        ((α ^ 2 : ℝ) : ℂ) * g0 t = 0 := fun t ↦ by
      have h := polar_pde_pointwise hf hr0 hr1 t
      dsimp only [g0, g1, g2, gtt]; linear_combination congrArg (· * e t) h
    simp_rw [hpt, intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_sub
        (((hi2.const_mul _).add (hi1.const_mul _)).add (hitt.const_mul _)) (hi0.const_mul _),
      intervalIntegral.integral_add ((hi2.const_mul _).add (hi1.const_mul _)) (hitt.const_mul _),
      intervalIntegral.integral_add (hi2.const_mul _) (hi1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      radial_fourier_ibp hf.contDiffOn n hr0 hr1] at hint_zero
  have hscaled := congrArg ((2 * π : ℂ)⁻¹ * ·) hint_zero
  rw [radialFourierCoeff_def, radialModeDeriv, radialModeDeriv2]
  dsimp only [g0, g1, g2, e] at hscaled; linear_combination hscaled

private lemma radialMode_bounded_near_zero {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f openUnitDisk)
    (n : ℤ) :
    ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) (1 / 2),
      ‖radialFourierCoeff f n r‖ ≤ C ∧ ‖radialModeDeriv f n r‖ ≤ C := by
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ openUnitDisk := fun z hz ↦ by
    rw [mem_openUnitDisk_iff]; linarith [mem_closedBall_zero_iff.mp hz]
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (hf.continuousOn.mono hsub)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen isOpen_openUnitDisk (by norm_num)).mono hsub)
  refine ⟨max (max M₀ M₁) 0, fun r hr ↦ ?_⟩
  have hmem : ∀ t : ℝ, (r : ℂ) * unitCircleParam t ∈ closedBall (0 : ℂ) (1 / 2) := fun t ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
      norm_unitCircleParam, mul_one]; exact hr.2.le
  have hC0 : M₀ ≤ max (max M₀ M₁) 0 := (le_max_left _ _).trans (le_max_left _ _)
  have hC1 : M₁ ≤ max (max M₀ M₁) 0 := (le_max_right _ _).trans (le_max_left _ _)
  have hnorm_scale : ∀ g : ℝ → ℂ, (∀ t ∈ Icc (0 : ℝ) (2 * π), ‖g t‖ ≤ max (max M₀ M₁) 0) →
      ‖(2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), g t‖ ≤ max (max M₀ M₁) 0 := fun g hg ↦ by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
      (C := max (max M₀ M₁) 0) fun t ht ↦ by
        rw [uIoc_of_le Real.two_pi_pos.le] at ht
        exact hg t ⟨ht.1.le, ht.2⟩
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at hle
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    calc (2 * π)⁻¹ * ‖∫ t in (0 : ℝ)..(2 * π), g t‖
        ≤ (2 * π)⁻¹ * (max (max M₀ M₁) 0 * (2 * π)) :=
          mul_le_mul_of_nonneg_left hle (inv_pos.mpr Real.two_pi_pos).le
      _ = max (max M₀ M₁) 0 := by field_simp [Real.two_pi_pos.ne']
  rw [radialFourierCoeff_def, radialModeDeriv]
  refine ⟨hnorm_scale _ fun t _ ↦ ?_, hnorm_scale _ fun t _ ↦ ?_⟩
  · rw [norm_mul, norm_unitCircleParam, mul_one]; exact (hM₀ _ (hmem t)).trans hC0
  · rw [norm_mul, norm_unitCircleParam, mul_one]
    calc ‖fderiv ℝ f ((r : ℂ) * unitCircleParam t) (unitCircleParam t)‖
        ≤ ‖fderiv ℝ f ((r : ℂ) * unitCircleParam t)‖ * ‖unitCircleParam t‖ :=
          (fderiv ℝ f _).le_opNorm _
      _ ≤ M₁ * 1 := by
          rw [norm_unitCircleParam]
          exact mul_le_mul_of_nonneg_right (hM₁ _ (hmem t)) zero_le_one
      _ ≤ max (max M₀ M₁) 0 := by linarith

private lemma tendsto_radialFourierCoeff_zero_right {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f openUnitDisk)
    (n : ℤ) :
    Tendsto (radialFourierCoeff f n) (𝓝[>] 0) (𝓝 (radialFourierCoeff f n 0)) := by
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ openUnitDisk := fun z hz ↦ by
    rw [mem_openUnitDisk_iff]; linarith [mem_closedBall_zero_iff.mp hz]
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (hf.continuousOn.mono hsub)
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  let F : ℝ → ℝ → ℂ := fun r t ↦ f ((r : ℂ) * unitCircleParam t) * unitCircleParam (-((n : ℝ) * t))
  have hF_meas : ∀ᶠ r in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F r) μ := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    exact (continuous_radial_mode_integrand hf n hr.1.le (by linarith [hr.2])).aestronglyMeasurable
  have hF_bound : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂μ, ‖F r t‖ ≤ M := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    refine Eventually.of_forall fun t ↦ ?_
    dsimp only [F]; rw [norm_mul, norm_unitCircleParam, mul_one]
    exact hM _ (by rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le, norm_unitCircleParam, mul_one]; exact hr.2.le)
  have hF_lim : ∀ᵐ t ∂μ, Tendsto (fun r : ℝ ↦ F r t) (𝓝[>] 0) (𝓝 (F 0 t)) :=
    Eventually.of_forall fun t ↦ by
      have hf0 : ContinuousAt f 0 :=
        hf.continuousOn.continuousAt (isOpen_openUnitDisk.mem_nhds (by simp))
      have harg : Tendsto (fun r : ℝ ↦ (r : ℂ) * unitCircleParam t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hcont : Continuous (fun r : ℝ ↦ (r : ℂ) * unitCircleParam t) :=
          Complex.continuous_ofReal.mul continuous_const
        simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa [F] using (hf0.tendsto.comp harg).mul_const (unitCircleParam (-((n : ℝ) * t)))
  have hint := (MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
    hF_meas hF_bound (integrable_const M) hF_lim).const_mul (2 * π : ℂ)⁻¹
  convert hint using 1
  · ext r; rw [radialFourierCoeff_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  · rw [radialFourierCoeff_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]

/-- Radial mode proportionality for every $\alpha$-harmonic function: for $\alpha > -1$,
`IsAlphaHarmonic α f`, and $n \in \mathbb{Z}$, there exists $c \in \mathbb{C}$ such that
$a_n(f, r) = c \cdot p_{\alpha, |n|}(r)$ for all $r \in [0, 1)$. -/
theorem radialFourierCoeff_eq_const_mul_mode {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ}
    (hf : IsAlphaHarmonic α f) (n : ℤ) :
    ∃ c : ℂ, ∀ r ∈ Ico (0 : ℝ) 1,
      radialFourierCoeff f n r = c * (alphaKernelFourierMode α n.natAbs r : ℂ) := by
  let g : ℂ → ℂ := alphaPoissonIntegral α (fun ζ : ℂ ↦ ζ ^ n)
  have hg : IsAlphaHarmonic α g :=
    isAlphaHarmonic_alphaPoissonIntegral α (integrable_zpow_unitCircleMeasure n)
  let a : ℝ → ℂ := radialFourierCoeff f n
  let a' : ℝ → ℂ := radialModeDeriv f n
  let p : ℝ → ℂ := radialFourierCoeff g n
  let p' : ℝ → ℂ := radialModeDeriv g n
  have hp_eq : ∀ r ∈ Ico (0 : ℝ) 1, p r = (alphaKernelFourierMode α n.natAbs r : ℂ) :=
    fun r hr ↦ radialFourierCoeff_alphaPoissonIntegral_zpow α n hr.1 hr.2
  let μ : ℝ → ℝ := fun r ↦ r * (1 - r ^ 2) ^ (-α)
  let W : ℝ → ℂ := fun r ↦ (μ r : ℂ) * (a' r * p r - a r * p' r)
  have hW_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt W 0 r := fun r hr ↦ by
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h1 : HasDerivAt (fun ρ : ℝ ↦ 1 - ρ ^ 2) (-2 * r) r :=
      ((hasDerivAt_pow 2 r).const_sub 1).congr_deriv (by ring)
    have hpow : HasDerivAt (fun ρ : ℝ ↦ (1 - ρ ^ 2) ^ (-α))
        (-α * (1 - r ^ 2) ^ (-α - 1) * (-2 * r)) r := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (p := -α) (Or.inl h1r.ne')).comp r h1
    have hμ_deriv : HasDerivAt μ
        ((1 - r ^ 2) ^ (-α) + 2 * α * r ^ 2 * (1 - r ^ 2) ^ (-α - 1)) r := by
      dsimp only [μ]
      exact ((hasDerivAt_id r).mul hpow).congr_deriv (by simp only [id_eq]; ring)
    have hwr_d : HasDerivAt (fun ρ ↦ a' ρ * p ρ - a ρ * p' ρ)
        (radialModeDeriv2 f n r * p r - a r * radialModeDeriv2 g n r) r := by
      have h := ((hasDerivAt_radialModeDeriv hf.contDiffOn n hr).mul
        (hasDerivAt_radialFourierCoeff hg.contDiffOn n hr)).sub
        ((hasDerivAt_radialFourierCoeff hf.contDiffOn n hr).mul
          (hasDerivAt_radialModeDeriv hg.contDiffOn n hr))
      convert h using 1; ring
    convert hμ_deriv.ofReal_comp.mul hwr_d using 1
    have hode_f := radialMode_ode hf n hr.1 hr.2
    have hode_g := radialMode_ode hg n hr.1 hr.2
    have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    have hrpow_id : ((1 - r ^ 2) ^ (-α) : ℝ) = (1 - r ^ 2) * (1 - r ^ 2) ^ (-α - 1) := by
      conv_lhs => rw [show -α = 1 + (-α - 1) by ring, Real.rpow_add h1r, Real.rpow_one]
    have hμ_eq : (μ r : ℂ) = (r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) *
        (((1 - r ^ 2) ^ (-α - 1) : ℝ) : ℂ) := by dsimp only [μ]; rw [hrpow_id]; push_cast; ring
    have hμ'_eq : ((((1 - r ^ 2) ^ (-α) + 2 * α * r ^ 2 * (1 - r ^ 2) ^ (-α - 1) : ℝ) : ℂ)) =
        (((1 - r ^ 2 : ℝ) : ℂ) + ((2 * α : ℝ) : ℂ) * (r : ℂ) ^ 2) *
          (((1 - r ^ 2) ^ (-α - 1) : ℝ) : ℂ) := by rw [hrpow_id]; push_cast; ring
    have hcomb : (((1 - r ^ 2 : ℝ) : ℂ) + ((2 * α : ℝ) : ℂ) * (r : ℂ) ^ 2) *
          (a' r * p r - a r * p' r) +
        (r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) *
          (radialModeDeriv2 f n r * p r - a r * radialModeDeriv2 g n r) =
        (r : ℂ) * (p r * (((1 - r ^ 2 : ℝ) : ℂ) * (radialModeDeriv2 f n r +
            ((r⁻¹ : ℝ) : ℂ) * a' r - ((n : ℂ) ^ 2) * (((r ^ 2)⁻¹ : ℝ) : ℂ) * a r) +
            ((2 * α * r : ℝ) : ℂ) * a' r - ((α ^ 2 : ℝ) : ℂ) * a r) -
          a r * (((1 - r ^ 2 : ℝ) : ℂ) * (radialModeDeriv2 g n r + ((r⁻¹ : ℝ) : ℂ) * p' r -
            ((n : ℂ) ^ 2) * (((r ^ 2)⁻¹ : ℝ) : ℂ) * p r) +
            ((2 * α * r : ℝ) : ℂ) * p' r - ((α ^ 2 : ℝ) : ℂ) * p r)) := by
      push_cast; field_simp [hrne]; ring
    have hzero_rhs :
        (((1 - r ^ 2 : ℝ) : ℂ) + ((2 * α : ℝ) : ℂ) * (r : ℂ) ^ 2) *
            (a' r * p r - a r * p' r) +
          (r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) *
            (radialModeDeriv2 f n r * p r - a r * radialModeDeriv2 g n r) = 0 := by
      dsimp only [a, a', p, p'] at hcomb ⊢
      rw [hcomb, hode_f, hode_g]; ring
    rw [hμ'_eq, hμ_eq]; symm
    linear_combination (((1 - r ^ 2) ^ (-α - 1) : ℝ) : ℂ) * hzero_rhs
  have hW_const : ∀ r₁ ∈ Ioo (0 : ℝ) 1, ∀ r₂ ∈ Ioo (0 : ℝ) 1, W r₁ = W r₂ := fun r₁ hr₁ r₂ hr₂ ↦
    (convex_Ioo (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun r hr ↦ (hW_deriv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [fderivWithin_of_isOpen isOpen_Ioo hr, (hW_deriv r hr).hasFDerivAt.fderiv]; ext; simp)
      hr₁ hr₂
  have hW_zero : ∀ r ∈ Ioo (0 : ℝ) 1, W r = 0 := fun r₀ hr₀ ↦ by
    obtain ⟨Cf, hCf⟩ := radialMode_bounded_near_zero hf.contDiffOn n
    obtain ⟨Cg, hCg⟩ := radialMode_bounded_near_zero hg.contDiffOn n
    have hW_lim : Tendsto W (𝓝[>] 0) (𝓝 0) := by
      have hμ0 : Tendsto μ (𝓝[>] 0) (𝓝 0) := by
        have hrpow_cont : ContinuousAt (fun r : ℝ ↦ (1 - r ^ 2) ^ (-α)) 0 := by
          refine ContinuousAt.comp (g := fun x : ℝ ↦ x ^ (-α)) (f := fun r : ℝ ↦ 1 - r ^ 2) ?_
            (continuous_const.sub (continuous_pow 2)).continuousAt
          rw [sq, mul_zero, sub_zero]
          exact Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero)
        have hc : ContinuousAt μ 0 := continuousAt_id.mul hrpow_cont
        simpa [μ] using (hc.tendsto.mono_left nhdsWithin_le_nhds)
      refine squeeze_zero_norm' ?_ (by simpa using (hμ0.abs).mul_const (2 * (Cf * Cg)))
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
      dsimp only [W]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 := hCf r hr; have h2 := hCg r hr
      calc ‖a' r * p r - a r * p' r‖
          ≤ ‖a' r‖ * ‖p r‖ + ‖a r‖ * ‖p' r‖ := by
            simpa [norm_mul] using norm_sub_le (a' r * p r) (a r * p' r)
        _ ≤ Cf * Cg + Cf * Cg := add_le_add
            (mul_le_mul h1.2 h2.1 (norm_nonneg _) ((norm_nonneg _).trans h1.2))
            (mul_le_mul h1.1 h2.2 (norm_nonneg _) ((norm_nonneg _).trans h1.1))
        _ = 2 * (Cf * Cg) := by ring
    have hW_ev : W =ᶠ[𝓝[>] 0] fun _ ↦ W r₀ := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
      exact hW_const r ⟨hr.1, by linarith [hr.2]⟩ r₀ hr₀
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hW_ev.symm) hW_lim
  have hquot_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun ρ ↦ a ρ / p ρ) 0 r := fun r hr ↦ by
    have hp_ne : p r ≠ 0 := by
      rw [hp_eq r ⟨hr.1.le, hr.2⟩]
      exact Complex.ofReal_ne_zero.mpr (alphaKernelFourierMode_pos hα n.natAbs hr.1 hr.2).ne'
    have hμ_ne : (μ r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (mul_pos hr.1 (Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2]) _)).ne'
    have hnum_zero : a' r * p r - a r * p' r = 0 :=
      (mul_eq_zero.mp (hW_zero r hr)).resolve_left hμ_ne
    have hd := (hasDerivAt_radialFourierCoeff hf.contDiffOn n hr).div
      (hasDerivAt_radialFourierCoeff hg.contDiffOn n hr) hp_ne
    change HasDerivAt (fun ρ ↦ a ρ / p ρ) 0 r; convert hd using 1; rw [hnum_zero, zero_div]
  have hquot_const : ∀ r₁ ∈ Ioo (0 : ℝ) 1, ∀ r₂ ∈ Ioo (0 : ℝ) 1,
      a r₁ / p r₁ = a r₂ / p r₂ := fun r₁ hr₁ r₂ hr₂ ↦
    (convex_Ioo (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun r hr ↦ (hquot_deriv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [fderivWithin_of_isOpen isOpen_Ioo hr, (hquot_deriv r hr).hasFDerivAt.fderiv]; ext; simp)
      hr₁ hr₂
  set c : ℂ := a (1 / 2) / p (1 / 2)
  refine ⟨c, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hrpos
  · have hev : a =ᶠ[𝓝[>] 0] fun ρ ↦ c * p ρ := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
      have hp_ne : p ρ ≠ 0 := by
        rw [hp_eq ρ ⟨hρ.1.le, hρ.2⟩]
        exact Complex.ofReal_ne_zero.mpr (alphaKernelFourierMode_pos hα n.natAbs hρ.1 hρ.2).ne'
      exact (div_eq_iff hp_ne).mp (hquot_const ρ hρ (1 / 2) ⟨by norm_num, by norm_num⟩)
    rw [← hp_eq 0 ⟨le_rfl, zero_lt_one⟩]
    exact tendsto_nhds_unique (tendsto_radialFourierCoeff_zero_right hf.contDiffOn n)
      (((tendsto_radialFourierCoeff_zero_right hg.contDiffOn n).const_mul c).congr' hev.symm)
  · have hp_ne : p r ≠ 0 := by
      rw [hp_eq r hr]
      exact Complex.ofReal_ne_zero.mpr (alphaKernelFourierMode_pos hα n.natAbs hrpos hr.2).ne'
    rw [← hp_eq r hr]
    exact (div_eq_iff hp_ne).mp (hquot_const r ⟨hrpos, hr.2⟩ (1 / 2) ⟨by norm_num, by norm_num⟩)

end PolarODE

/-! ### 2. Olofsson Uniqueness and Bounded Representation Theorem -/

section Representation

private lemma memLp_two_radial_comp {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f openUnitDisk)
    {r M : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hb : ∀ z ∈ openUnitDisk, ‖f z‖ ≤ M) :
    MemLp (fun ζ ↦ f ((r : ℂ) * ζ)) 2 unitCircleMeasure := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  exact (memLp_top_of_bound (aestronglyMeasurable_unitCircleMeasure_iff.mpr
    (continuous_radial_comp hf hr0 hr1).aestronglyMeasurable) M
    (ae_norm_eq_one_unitCircleMeasure.mono fun _ hζ ↦
      hb _ (mul_mem_openUnitDisk hr0 hr1 hζ))).mono_exponent le_top

private lemma memLp_two_radial_interval {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f openUnitDisk)
    {r M : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hb : ∀ z ∈ openUnitDisk, ‖f z‖ ≤ M) :
    MemLp (fun t : ℝ ↦ f ((r : ℂ) * unitCircleParam t)) 2
      (volume.restrict (Ioc (0 : ℝ) (2 * π))) :=
  (memLp_top_of_bound (continuous_radial_comp hf hr0 hr1).aestronglyMeasurable M
    (Eventually.of_forall fun t ↦ hb _ (radial_mem_openUnitDisk hr0 hr1 t))).mono_exponent le_top

/-- Converse boundary-mode convergence: for every $\alpha > -1$, $f^\ast \in L^1(\mathbb{T})$, and
$n \in \mathbb{Z}$, $a_n(P_\alpha[f^\ast], r) \to \hat{f^\ast}(n)$ as $r \to 1^-$. -/
theorem tendsto_radialFourierCoeff_alphaPoissonIntegral {α : ℝ} (hα : -1 < α)
    {fStar : ℂ → ℂ} (hfStar : Integrable fStar unitCircleMeasure) (n : ℤ) :
    Tendsto (radialFourierCoeff (alphaPoissonIntegral α fStar) n) (𝓝[<] 1)
      (𝓝 (circleFourierCoeff fStar n)) := by
  have hlim : Tendsto (fun r : ℝ ↦
      (alphaKernelFourierMode α n.natAbs r : ℂ) * circleFourierCoeff fStar n)
      (𝓝[<] 1) (𝓝 (circleFourierCoeff fStar n)) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).comp
      (tendsto_alphaKernelFourierMode_one hα n.natAbs)).mul_const (circleFourierCoeff fStar n)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (radialFourierCoeff_alphaPoissonIntegral hfStar n hr.1.le hr.2).symm

/-- Olofsson's uniqueness theorem: if $f$ is $\alpha$-harmonic on $\mathbb{D}$ ($\alpha > -1$),
$f^\ast \in L^1(\mathbb{T})$, and $a_n(f, r) \to \hat{f^\ast}(n)$ as $r \to 1^-$ for every
$n \in \mathbb{Z}$, then $f(z) = P_\alpha[f^\ast](z)$ throughout $\mathbb{D}$. -/
theorem eq_alphaPoissonIntegral_of_tendsto_fourierCoeff {α : ℝ} (hα : -1 < α)
    {f fStar : ℂ → ℂ} (hf : IsAlphaHarmonic α f)
    (hfStar : Integrable fStar unitCircleMeasure)
    (hlim : ∀ n : ℤ,
      Tendsto (radialFourierCoeff f n) (𝓝[<] 1) (𝓝 (circleFourierCoeff fStar n)))
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    f z = alphaPoissonIntegral α fStar z := by
  let h : ℂ → ℂ := fun w ↦ f w + (-1 : ℂ) * alphaPoissonIntegral α fStar w
  have hh : IsAlphaHarmonic α h :=
    hf.add ((isAlphaHarmonic_alphaPoissonIntegral α hfStar).smul (-1 : ℂ))
  have hh_mode_zero : ∀ n : ℤ, ∀ r ∈ Ico (0 : ℝ) 1, radialFourierCoeff h n r = 0 := by
    intro n
    obtain ⟨c, hc⟩ := radialFourierCoeff_eq_const_mul_mode hα hh n
    have hlim_h : Tendsto (radialFourierCoeff h n) (𝓝[<] 1) (𝓝 0) := by
      have hsub := (hlim n).sub (tendsto_radialFourierCoeff_alphaPoissonIntegral hα hfStar n)
      rw [sub_self] at hsub
      refine hsub.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hcf := continuous_radial_mode_integrand hf.contDiffOn n hr.1.le hr.2
      have hcp := continuous_radial_mode_integrand
        (isAlphaHarmonic_alphaPoissonIntegral α hfStar).contDiffOn n hr.1.le hr.2
      rw [radialFourierCoeff_def, radialFourierCoeff_def, radialFourierCoeff_def, ← mul_sub,
        ← intervalIntegral.integral_sub (hcf.intervalIntegrable _ _) (hcp.intervalIntegrable _ _)]
      congr 2; ext t; dsimp only [h]; ring
    have hlim_c : Tendsto (radialFourierCoeff h n) (𝓝[<] 1) (𝓝 c) := by
      have hl : Tendsto (fun r : ℝ ↦ c * (alphaKernelFourierMode α n.natAbs r : ℂ))
          (𝓝[<] 1) (𝓝 c) := by
        simpa using ((Complex.continuous_ofReal.tendsto 1).comp
          (tendsto_alphaKernelFourierMode_one hα n.natAbs)).const_mul c
      refine hl.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact (hc r ⟨hr.1.le, hr.2⟩).symm
    have hc0 : c = 0 := tendsto_nhds_unique hlim_c hlim_h
    intro r hr; rw [hc r hr, hc0, zero_mul]
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := mem_openUnitDisk_iff.mp hz
  let φ : ℝ → ℂ := fun t ↦ h ((r : ℂ) * unitCircleParam t)
  have hφ_cont : Continuous φ := continuous_radial_comp hh.contDiffOn hr0 hr1
  have hφ_L2 : MemLp φ 2 (volume.restrict (Ioc (0 : ℝ) (2 * π))) :=
    (memLp_top_of_bound hφ_cont.aestronglyMeasurable _
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦ le_csSup
        ((isCompact_Icc.image hφ_cont.norm).bddAbove) ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩))).mono_exponent
      le_top
  have hparseval := tsum_sq_fourierCoeffOn Real.two_pi_pos hφ_L2
  have hzero_coeff : ∀ n : ℤ, fourierCoeffOn Real.two_pi_pos φ n = 0 := fun n ↦ by
    rw [fourierCoeffOn_radial_eq, hh_mode_zero n r ⟨hr0, hr1⟩]
  simp only [hzero_coeff, norm_zero, zero_pow two_ne_zero, tsum_zero, sub_zero,
    smul_eq_mul] at hparseval
  have hint0 : ∫ t in (0 : ℝ)..(2 * π), ‖φ t‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hparseval.symm).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
  have hφ_zero_Icc : ∀ t ∈ Icc (0 : ℝ) (2 * π), ‖φ t‖ ^ 2 = 0 := by
    have h_ae : (fun x : ℝ ↦ ‖φ x‖ ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) (2 * π))] 0 := by
      have hint0' : ∫ x in Ioo (0 : ℝ) (2 * π), ‖φ x‖ ^ 2 = 0 := by
        rwa [intervalIntegral.integral_of_le Real.two_pi_pos.le,
          integral_Ioc_eq_integral_Ioo] at hint0
      exact (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((hφ_cont.norm.pow 2).integrableOn_Ioc.mono_set Ioo_subset_Ioc_self)).mp hint0'
    have h_ioo : EqOn (fun t : ℝ ↦ ‖φ t‖ ^ 2) (fun _ ↦ 0) (Ioo 0 (2 * π)) := fun x hx ↦ by
      by_contra hne
      have hopen : IsOpen ({y : ℝ | 0 < ‖φ y‖ ^ 2} ∩ Ioo 0 (2 * π)) :=
        (isOpen_lt continuous_const (hφ_cont.norm.pow 2)).inter isOpen_Ioo
      have hvol_pos : 0 < volume ({y : ℝ | 0 < ‖φ y‖ ^ 2} ∩ Ioo 0 (2 * π)) :=
        hopen.measure_pos volume ⟨x, lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne), hx⟩
      have hnull : volume.restrict (Ioo (0 : ℝ) (2 * π))
          ({y : ℝ | 0 < ‖φ y‖ ^ 2} ∩ Ioo 0 (2 * π)) = 0 :=
        measure_mono_null (fun y hy ↦ hy.1.ne') (ae_iff.mp h_ae)
      rw [Measure.restrict_apply hopen.measurableSet, inter_assoc, inter_self] at hnull
      exact hvol_pos.ne' hnull
    exact h_ioo.of_subset_closure (hφ_cont.norm.pow 2).continuousOn continuous_const.continuousOn
      Ioo_subset_Icc_self (by rw [closure_Ioo Real.two_pi_pos.ne])
  have hφ_zero : ∀ t : ℝ, φ t = 0 := fun t ↦ by
    have hφ_sq_per : Function.Periodic (fun x : ℝ ↦ ‖φ x‖ ^ 2) (2 * π) := fun x ↦ by
      dsimp only [φ]; rw [unitCircleParam_periodic_two_pi]
    obtain ⟨t₀, ht0_mem, heq⟩ := periodic_reduce_Icc hφ_sq_per t
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (heq.trans (hφ_zero_Icc t₀ ht0_mem)))
  have hz_polar : z = (r : ℂ) * unitCircleParam z.arg := by
    dsimp only [r]; rw [unitCircleParam_def, mul_comm I]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  have hh0 : h z = 0 := by rw [hz_polar]; exact hφ_zero z.arg
  dsimp only [h] at hh0; linear_combination hh0

private def circleToAddCircle (ζ : ℂ) : AddCircle (2 * π) :=
  (Complex.arg ζ : AddCircle (2 * π))

private lemma measurable_circleToAddCircle : Measurable circleToAddCircle :=
  AddCircle.measurable_mk'.comp Complex.measurable_arg

private lemma circleToAddCircle_unitCircleParam (t : ℝ) :
    circleToAddCircle (unitCircleParam t) = (t : AddCircle (2 * π)) := by
  dsimp only [circleToAddCircle]
  rw [unitCircleParam_def, mul_comm I, Complex.arg_exp_mul_I]
  have h1 : (t : AddCircle (2 * π)) =
      ((toIocMod Real.two_pi_pos (-π) t +
        toIocDiv Real.two_pi_pos (-π) t • (2 * π) : ℝ) : AddCircle (2 * π)) := by
    rw [toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-π) t]
  rw [h1, QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, smul_zero,
    add_zero]

private lemma measurePreserving_circleToAddCircle :
    MeasurePreserving circleToAddCircle unitCircleMeasure
      (@AddCircle.haarAddCircle (2 * π) ⟨Real.two_pi_pos⟩) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  refine ⟨measurable_circleToAddCircle, ?_⟩
  rw [unitCircleMeasure_def, Measure.map_smul,
    Measure.map_map measurable_circleToAddCircle measurable_unitCircleParam]
  · rw [show circleToAddCircle ∘ unitCircleParam = fun t : ℝ ↦ (t : AddCircle (2 * π)) from
        funext circleToAddCircle_unitCircleParam,
      show Measure.map (fun t : ℝ ↦ (t : AddCircle (2 * π)))
        (volume.restrict (Ioc 0 (2 * π))) = (volume : Measure (AddCircle (2 * π))) by
        simpa [zero_add] using (AddCircle.measurePreserving_mk (T := 2 * π) 0).map_eq,
      AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
      ← ENNReal.ofReal_mul (inv_pos.mpr Real.two_pi_pos).le,
      inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one, one_smul]
  · exact measurable_circleToAddCircle.aemeasurable

private lemma exists_boundary_alphaPoissonIntegral_of_bounded_aux {α M : ℝ} (hα : -1 < α)
    {f : ℂ → ℂ} (hf : IsAlphaHarmonic α f)
    (hbound : ∀ z ∈ openUnitDisk, ‖f z‖ ≤ M) :
    ∃ fStar : ℂ → ℂ,
      AEStronglyMeasurable fStar unitCircleMeasure ∧
      (∀ᵐ ζ ∂unitCircleMeasure, ‖fStar ζ‖ ≤ M) ∧
      (∀ z ∈ openUnitDisk, f z = alphaPoissonIntegral α fStar z) ∧
      Tendsto (fun r : ℝ ↦ ∫ ζ, ‖f ((r : ℂ) * ζ) - fStar ζ‖ ^ 2 ∂unitCircleMeasure)
        (𝓝[<] 1) (𝓝 0) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have hprob : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  choose c hc using fun n : ℤ ↦ radialFourierCoeff_eq_const_mul_mode hα hf n
  have hfin_le : ∀ S : Finset ℤ, ∑ n ∈ S, ‖c n‖ ^ 2 ≤ M ^ 2 := by
    intro S
    have hlim_S : Tendsto
        (fun r : ℝ ↦ ∑ n ∈ S, ‖c n‖ ^ 2 * (alphaKernelFourierMode α n.natAbs r) ^ 2)
        (𝓝[<] 1) (𝓝 (∑ n ∈ S, ‖c n‖ ^ 2)) := by
      simpa using tendsto_finsetSum S fun n _ ↦
        ((tendsto_alphaKernelFourierMode_one hα n.natAbs).pow 2).const_mul (‖c n‖ ^ 2)
    refine le_of_tendsto hlim_S ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    let φ : ℝ → ℂ := fun t ↦ f ((r : ℂ) * unitCircleParam t)
    have hφ_cont := continuous_radial_comp hf.contDiffOn hr.1.le hr.2
    have hφ_L2 := memLp_two_radial_interval hf.contDiffOn hr.1.le hr.2 hbound
    have hhs := hasSum_sq_fourierCoeffOn Real.two_pi_pos hφ_L2
    have hterm_eq : ∀ n : ℤ, ‖c n‖ ^ 2 * (alphaKernelFourierMode α n.natAbs r) ^ 2 =
        ‖fourierCoeffOn Real.two_pi_pos φ n‖ ^ 2 := fun n ↦ by
      rw [fourierCoeffOn_radial_eq, hc n r ⟨hr.1.le, hr.2⟩, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hterm_eq]
    calc ∑ n ∈ S, ‖fourierCoeffOn Real.two_pi_pos φ n‖ ^ 2
        ≤ (2 * π - 0)⁻¹ • ∫ t in (0 : ℝ)..(2 * π), ‖φ t‖ ^ 2 :=
          sum_le_hasSum S (fun _ _ ↦ sq_nonneg _) hhs
      _ ≤ (2 * π)⁻¹ * ∫ _ in (0 : ℝ)..(2 * π), M ^ 2 := by
          rw [sub_zero, smul_eq_mul]
          refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on Real.two_pi_pos.le
            ((hφ_cont.norm.pow 2).intervalIntegrable _ _) intervalIntegrable_const fun t _ ↦
              pow_le_pow_left₀ (norm_nonneg _)
                (hbound _ (radial_mem_openUnitDisk hr.1.le hr.2 t)) 2)
            (inv_pos.mpr Real.two_pi_pos).le
      _ = M ^ 2 := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          field_simp [Real.two_pi_pos.ne']
  have hc_sum : Summable fun n : ℤ ↦ ‖c n‖ ^ 2 :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin_le
  let cLp : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨c, memℓp_gen (by simpa [Real.rpow_two] using hc_sum)⟩
  let gLp : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * π) _) :=
    (@fourierBasis (2 * π) _).repr.symm cLp
  let g_meas : AddCircle (2 * π) → ℂ := (Lp.aestronglyMeasurable gLp).mk gLp
  have hg_sm : StronglyMeasurable g_meas := (Lp.aestronglyMeasurable gLp).stronglyMeasurable_mk
  have hg_ae : gLp =ᵐ[@AddCircle.haarAddCircle (2 * π) _] g_meas :=
    (Lp.aestronglyMeasurable gLp).ae_eq_mk
  let fStar : ℂ → ℂ := fun ζ ↦ g_meas (circleToAddCircle ζ)
  have hfStar_sm : StronglyMeasurable fStar := hg_sm.comp_measurable measurable_circleToAddCircle
  have hfStar_L2 : MemLp fStar 2 unitCircleMeasure :=
    ((Lp.memLp gLp).ae_eq hg_ae).comp_measurePreserving measurePreserving_circleToAddCircle
  have hfStar_int : Integrable fStar unitCircleMeasure :=
    memLp_one_iff_integrable.mp (hfStar_L2.mono_exponent one_le_two)
  have hfStar_coeff : ∀ n : ℤ, circleFourierCoeff fStar n = c n := fun n ↦ by
    have h1 : circleFourierCoeff fStar n = fourierCoeff g_meas n := by
      rw [circleFourierCoeff_def, fourierCoeff_eq_intervalIntegral (a := 0)]
      simp only [zero_add, one_div, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      congr 2; ext t; dsimp only [fStar]
      rw [circleToAddCircle_unitCircleParam, fourier_neg_two_pi_apply, mul_comm]
    rw [h1, ← fourierCoeff_congr_ae hg_ae, ← fourierBasis_repr]; simp [gLp, cLp]
  have hrepr : ∀ z ∈ openUnitDisk, f z = alphaPoissonIntegral α fStar z := fun z hz ↦ by
    refine eq_alphaPoissonIntegral_of_tendsto_fourierCoeff hα hf hfStar_int (fun n ↦ ?_) hz
    rw [hfStar_coeff n]
    have hl : Tendsto (fun r : ℝ ↦ c n * (alphaKernelFourierMode α n.natAbs r : ℂ))
        (𝓝[<] 1) (𝓝 (c n)) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).comp
        (tendsto_alphaKernelFourierMode_one hα n.natAbs)).const_mul (c n)
    refine hl.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact (hc n r ⟨hr.1.le, hr.2⟩).symm
  have hL2_eq : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ ζ, ‖f ((r : ℂ) * ζ) - fStar ζ‖ ^ 2 ∂unitCircleMeasure =
        ∑' n : ℤ, ‖c n‖ ^ 2 * (alphaKernelFourierMode α n.natAbs r - 1) ^ 2 := by
    intro r hr
    let φ : ℝ → ℂ := fun t ↦ f ((r : ℂ) * unitCircleParam t) - fStar (unitCircleParam t)
    have hsq_int : Integrable (fun ζ : ℂ ↦ ‖fStar ζ‖ ^ 2) unitCircleMeasure := by
      simpa using hfStar_L2.norm.integrable_sq
    have hφ_L2_2 : MemLp (fun t : ℝ ↦ fStar (unitCircleParam t)) 2
        (volume.restrict (Ioc (0 : ℝ) (2 * π))) :=
      (memLp_two_iff_integrable_sq_norm
        (hfStar_sm.aestronglyMeasurable.comp_measurable measurable_unitCircleParam)).mpr
        (integrable_unitCircleMeasure_iff.mp hsq_int)
    have hφ_L2 : MemLp φ 2 (volume.restrict (Ioc (0 : ℝ) (2 * π))) :=
      (memLp_two_radial_interval hf.contDiffOn hr.1.le hr.2 hbound).sub hφ_L2_2
    have hparseval := tsum_sq_fourierCoeffOn Real.two_pi_pos hφ_L2
    rw [integral_unitCircleMeasure_eq, smul_eq_mul]; rw [sub_zero, smul_eq_mul] at hparseval
    rw [← hparseval]; congr 1; ext n
    have hfc : fourierCoeffOn Real.two_pi_pos φ n =
        radialFourierCoeff f n r - circleFourierCoeff fStar n := by
      rw [fourierCoeffOn_eq_integral, radialFourierCoeff_def, circleFourierCoeff_def]
      simp only [sub_zero, one_div, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      have h1 : IntervalIntegrable
          (fun t : ℝ ↦ f ((r : ℂ) * unitCircleParam t) * unitCircleParam (-((n : ℝ) * t)))
          volume 0 (2 * π) :=
        (continuous_radial_mode_integrand hf.contDiffOn n hr.1.le hr.2).intervalIntegrable _ _
      have h2 : IntervalIntegrable
          (fun t : ℝ ↦ fStar (unitCircleParam t) * unitCircleParam (-((n : ℝ) * t)))
          volume 0 (2 * π) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
        have hf_on := integrable_unitCircleMeasure_iff.mp hfStar_int
        refine hf_on.norm.mono' (hf_on.aestronglyMeasurable.mul
          (continuous_unitCircleParam.comp
            (continuous_const.mul continuous_id).neg).aestronglyMeasurable)
          (Eventually.of_forall fun t ↦ by rw [norm_mul, norm_unitCircleParam, mul_one])
      rw [← mul_sub, ← intervalIntegral.integral_sub h1 h2]
      congr 2; ext t; rw [fourier_neg_sub_zero_apply]; dsimp only [φ]; ring
    rw [hfc, hc n r ⟨hr.1.le, hr.2⟩, hfStar_coeff n,
      show c n * (alphaKernelFourierMode α n.natAbs r : ℂ) - c n =
        c n * ((alphaKernelFourierMode α n.natAbs r - 1 : ℝ) : ℂ) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hL2_lim : Tendsto
      (fun r : ℝ ↦ ∫ ζ, ‖f ((r : ℂ) * ζ) - fStar ζ‖ ^ 2 ∂unitCircleMeasure) (𝓝[<] 1) (𝓝 0) := by
    have htsum_lim : Tendsto
        (fun r : ℝ ↦ ∑' n : ℤ, ‖c n‖ ^ 2 * (alphaKernelFourierMode α n.natAbs r - 1) ^ 2)
        (𝓝[<] 1) (𝓝 (∑' _ : ℤ, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence (hc_sum.mul_left 4)
        (fun n ↦ by simpa using (((tendsto_alphaKernelFourierMode_one hα n.natAbs).sub_const 1).pow
          2).const_mul (‖c n‖ ^ 2)) ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr n
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have habs : |alphaKernelFourierMode α n.natAbs r - 1| ≤ 2 := by
        calc |alphaKernelFourierMode α n.natAbs r - 1|
            ≤ |alphaKernelFourierMode α n.natAbs r| + |1| := abs_sub _ _
          _ ≤ 1 + 1 := by simpa using abs_alphaKernelFourierMode_le_one hα n.natAbs hr.1.le hr.2
          _ = 2 := by norm_num
      have hsq : (alphaKernelFourierMode α n.natAbs r - 1) ^ 2 ≤ 4 := by
        rw [← sq_abs (alphaKernelFourierMode α n.natAbs r - 1)]
        nlinarith [abs_nonneg (alphaKernelFourierMode α n.natAbs r - 1)]
      nlinarith [sq_nonneg ‖c n‖]
    rw [tsum_zero] at htsum_lim
    refine htsum_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact (hL2_eq r hr).symm
  have h_ae_bound : ∀ᵐ ζ ∂unitCircleMeasure, ‖fStar ζ‖ ≤ M := by
    have hnull_eps : ∀ ε : ℝ, 0 < ε → unitCircleMeasure {ζ : ℂ | M + ε ≤ ‖fStar ζ‖} = 0 := by
      intro ε hε
      set E : Set ℂ := {ζ : ℂ | M + ε ≤ ‖fStar ζ‖}
      have hE_meas : MeasurableSet E := measurableSet_le measurable_const hfStar_sm.measurable.norm
      have h_ineq : ∀ r ∈ Ioo (0 : ℝ) 1,
          ε ^ 2 * (unitCircleMeasure E).toReal ≤
            ∫ ζ, ‖f ((r : ℂ) * ζ) - fStar ζ‖ ^ 2 ∂unitCircleMeasure := fun r hr ↦ by
        have hdiff_int :
            Integrable (fun ζ ↦ ‖f ((r : ℂ) * ζ) - fStar ζ‖ ^ 2) unitCircleMeasure := by
          simpa using ((memLp_two_radial_comp hf.contDiffOn hr.1.le hr.2 hbound).sub
            hfStar_L2).norm.integrable_sq
        have hae_E : ∀ᵐ ζ ∂unitCircleMeasure.restrict E,
            ε ^ 2 ≤ ‖f ((r : ℂ) * ζ) - fStar ζ‖ ^ 2 := by
          rw [ae_restrict_iff' hE_meas]
          filter_upwards [ae_norm_eq_one_unitCircleMeasure] with ζ hζ hζE
          have htri : ε ≤ ‖f ((r : ℂ) * ζ) - fStar ζ‖ := by
            have h1 := norm_sub_norm_le (fStar ζ) (f ((r : ℂ) * ζ))
            rw [norm_sub_rev] at h1
            have hfr := hbound _ (mul_mem_openUnitDisk hr.1.le hr.2 hζ)
            linarith [show M + ε ≤ ‖fStar ζ‖ from hζE]
          exact pow_le_pow_left₀ hε.le htri 2
        calc ε ^ 2 * (unitCircleMeasure E).toReal
            = ∫ _ in E, ε ^ 2 ∂unitCircleMeasure := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
          _ ≤ ∫ ζ in E, ‖f ((r : ℂ) * ζ) - fStar ζ‖ ^ 2 ∂unitCircleMeasure :=
              integral_mono_ae (integrable_const _) hdiff_int.integrableOn hae_E
          _ ≤ ∫ ζ, ‖f ((r : ℂ) * ζ) - fStar ζ‖ ^ 2 ∂unitCircleMeasure :=
              setIntegral_le_integral hdiff_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      have htoReal0 : (unitCircleMeasure E).toReal = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right
          (ge_of_tendsto hL2_lim (Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) h_ineq))
          (sq_pos_of_pos hε)) ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp htoReal0 |>.resolve_right (measure_ne_top _ _)
    rw [ae_iff]
    have hsub : {ζ : ℂ | ¬ ‖fStar ζ‖ ≤ M} ⊆
        ⋃ k : ℕ, {ζ : ℂ | M + 1 / ((k : ℝ) + 1) ≤ ‖fStar ζ‖} := fun ζ hζ ↦ by
      simp only [Set.mem_ofPred_eq, not_le] at hζ
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hζ)
      exact mem_iUnion.mpr ⟨k, by simp only [Set.mem_ofPred_eq]; linarith⟩
    exact measure_mono_null hsub (measure_iUnion_null fun k ↦ hnull_eps _ (by positivity))
  exact ⟨fStar, hfStar_sm.aestronglyMeasurable, h_ae_bound, hrepr, hL2_lim⟩

/-- Bounded $\alpha$-harmonic Poisson representation theorem: every bounded $\alpha$-harmonic
function $f$ on $\mathbb{D}$ ($\alpha > -1$, $|f(z)| \le M$) is the $\alpha$-Poisson integral
$P_\alpha[f^\ast]$ of some $f^\ast \in L^\infty(\mathbb{T})$ with $\|f^\ast\|_\infty \le M$. -/
theorem exists_boundary_alphaPoissonIntegral_of_bounded {α M : ℝ} (hα : -1 < α) (hM : 0 ≤ M)
    {f : ℂ → ℂ} (hf : IsAlphaHarmonic α f)
    (hbound : ∀ z ∈ openUnitDisk, ‖f z‖ ≤ M) :
    ∃ fStar : ℂ → ℂ, MemLp fStar ⊤ unitCircleMeasure ∧ circleLpNorm ⊤ fStar ≤ M ∧
      (∀ z ∈ openUnitDisk, f z = alphaPoissonIntegral α fStar z) := by
  obtain ⟨fStar, hsm, hae, hrepr, _⟩ :=
    exists_boundary_alphaPoissonIntegral_of_bounded_aux hα hf hbound
  exact ⟨fStar, memLp_top_of_bound hsm M hae, circleLpNorm_top_le_of_ae hM hsm hae, hrepr⟩

/-- Real-valued bounded $\alpha$-harmonic Poisson representation theorem: every real-valued
$\alpha$-harmonic function $f$ on $\mathbb{D}$ ($\alpha > -1$, $|f(z)| \le M$) is represented by
a real-valued measurable boundary function $u^\ast : \mathbb{C} \to \mathbb{R}$ satisfying
$|u^\ast(\zeta)| \le M$ everywhere. -/
theorem exists_real_boundary_alphaPoissonIntegral_of_bounded {α M : ℝ} (hα : -1 < α) (hM : 0 ≤ M)
    {f : ℂ → ℂ} (hf : IsAlphaHarmonic α f)
    (hreal : ∀ z ∈ openUnitDisk, (f z).im = 0)
    (hbound : ∀ z ∈ openUnitDisk, |(f z).re| ≤ M) :
    ∃ uStar : ℂ → ℝ, AEStronglyMeasurable uStar unitCircleMeasure ∧
      (∀ ζ, |uStar ζ| ≤ M) ∧
      (∀ z ∈ openUnitDisk, f z = alphaPoissonIntegral α (fun ζ ↦ (uStar ζ : ℂ)) z) := by
  have hnorm_bound : ∀ z ∈ openUnitDisk, ‖f z‖ ≤ M := fun z hz ↦ by
    rw [show f z = ((f z).re : ℂ) from Complex.ext rfl (by simpa using hreal z hz),
      Complex.norm_real, Real.norm_eq_abs]
    exact hbound z hz
  obtain ⟨fStar, hsm, hae_norm, hrepr, hL2_lim⟩ :=
    exists_boundary_alphaPoissonIntegral_of_bounded_aux hα hf hnorm_bound
  have hprob : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have him_int : Integrable (fun ζ ↦ (fStar ζ).im ^ 2) unitCircleMeasure := by
    refine (integrable_const (M ^ 2)).mono'
      ((Complex.continuous_im.comp_aestronglyMeasurable hsm).pow 2) ?_
    filter_upwards [hae_norm] with ζ hζ
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (fStar ζ).im]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm (fStar ζ)).trans hζ) 2
  have him_le : ∀ r ∈ Ioo (0 : ℝ) 1, ∫ ζ, (fStar ζ).im ^ 2 ∂unitCircleMeasure ≤
      ∫ ζ, ‖f ((r : ℂ) * ζ) - fStar ζ‖ ^ 2 ∂unitCircleMeasure := fun r hr ↦ by
    have hdiff_int : Integrable (fun ζ ↦ ‖f ((r : ℂ) * ζ) - fStar ζ‖ ^ 2) unitCircleMeasure := by
      simpa using ((memLp_two_radial_comp hf.contDiffOn hr.1.le hr.2 hnorm_bound).sub
        ((memLp_top_of_bound hsm M hae_norm).mono_exponent le_top)).norm.integrable_sq
    refine integral_mono_ae him_int hdiff_int ?_
    filter_upwards [ae_norm_eq_one_unitCircleMeasure] with ζ hζ
    have h1 : |(fStar ζ).im| ≤ ‖f ((r : ℂ) * ζ) - fStar ζ‖ := by
      have hsub : (f ((r : ℂ) * ζ) - fStar ζ).im = -(fStar ζ).im := by
        simp [hreal _ (mul_mem_openUnitDisk hr.1.le hr.2 hζ)]
      calc |(fStar ζ).im| = |-(fStar ζ).im| := (abs_neg _).symm
        _ = |(f ((r : ℂ) * ζ) - fStar ζ).im| := by rw [hsub]
        _ ≤ ‖f ((r : ℂ) * ζ) - fStar ζ‖ := Complex.abs_im_le_norm _
    rw [← sq_abs (fStar ζ).im]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have him_int_zero : ∫ ζ, (fStar ζ).im ^ 2 ∂unitCircleMeasure = 0 :=
    le_antisymm (ge_of_tendsto hL2_lim (Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) him_le))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae_im : ∀ᵐ ζ ∂unitCircleMeasure, (fStar ζ).im = 0 :=
    ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      him_int).mp him_int_zero).mono fun _ hζ ↦ sq_eq_zero_iff.mp hζ
  let uStar : ℂ → ℝ := fun ζ ↦ max (-M) (min M (fStar ζ).re)
  have huStar_sm : AEStronglyMeasurable uStar unitCircleMeasure :=
    (continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
      (Complex.continuous_re.comp_aestronglyMeasurable hsm)
  have huStar_bound : ∀ ζ, |uStar ζ| ≤ M := fun ζ ↦ by
    dsimp only [uStar]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have huStar_ae : (fun ζ ↦ (uStar ζ : ℂ)) =ᵐ[unitCircleMeasure] fStar := by
    filter_upwards [hae_norm, hae_im] with ζ hnorm him
    have hre_bounds := abs_le.mp ((Complex.abs_re_le_norm (fStar ζ)).trans hnorm)
    rw [show uStar ζ = (fStar ζ).re by
      dsimp only [uStar]; rw [min_eq_right hre_bounds.2, max_eq_right hre_bounds.1]]
    exact Complex.ext rfl (by simpa using him.symm)
  exact ⟨uStar, huStar_sm, huStar_bound, fun z hz ↦ by
    rw [hrepr z hz]; exact (alphaPoissonIntegral_congr_ae α huStar_ae z).symm⟩

end Representation

end Papers.arxiv_2402_16062
