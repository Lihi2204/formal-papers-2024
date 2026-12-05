module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagarello, Sergiusz Kuzel, "On
   Positive Vectors in Indefinite Inner Product Spaces", arXiv:2411.04247,
   https://arxiv.org/abs/2411.04247. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_04247/README.md.
-/

public import Papers.arxiv_2411_04247.Defs
public import Papers.arxiv_2411_04247.Decompositions
public import Papers.arxiv_2411_04247.ExamplesSchwartz
public import Papers.arxiv_2411_04247.ExamplesOscillator
public import Papers.arxiv_2411_04247.ShiftedOscillator
public import Papers.arxiv_2411_04247.ShiftedOscillatorGroup
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.Basic

/-!
# Fourier Characterization and Norm Non-Equivalence for the Shifted Oscillator

Formalization of the unitary Fourier-transform representation of $J_{\mathcal{L}}$, the
$\mathcal{L}$-inner product formula $\langle \phi, \psi \rangle_{\mathcal{L}} =
$\langle e^{2a\delta} F\phi, F\psi \rangle_{L^2}$, and the non-equivalence of
$\|\cdot\|_{\mathcal{L}}$ and $\|\cdot\|_{L^2}$ (hence $\mathcal{H}_{ext} \ne L^2(\mathbb{R})$)
in Subsection `\ref{4.3a}` (`main.tex:1133-1150`) of Bagarello--Kużel, *"On Positive Vectors
Spaces"* (`arXiv:2411.04247v1`), under standard Lean axioms.

## Main declarations

- `physFourierCLM`, `physFourierInvCLM`, `physFourier_hermiteSchwartzMapC`: physics-normalized
  Fourier transform $(Ff)(\delta) = (2\pi)^{-1/2} \int_{\mathbb{R}} e^{-i\delta x} f(x)\,dx$ on
  $\mathcal{S}(\mathbb{R}, \mathbb{C})$ and eigenfunctions $F f_n = (-i)^n f_n$.
- `physFourier_shiftedHermite`, `physFourier_parity_toSymm`: contour identity
  $(F\phi_n)(\delta) = e^{-a\delta}(Ff_n)(\delta)$ and
  $(F\mathcal{P} J_{\mathcal{L}} \phi)(\delta) = e^{2a\delta} (F\phi)(\delta)$.
- `shiftedDecomp_toSymm_fourier_factor`, `shiftedDecomp_toSymm_fourier_eq`,
  `shiftedDecomp_decompInner_eq_fourier`: operator factorizations
  $J_{\mathcal{L}} = F^{-1} e^{-a\delta} F \mathcal{P} F^{-1} e^{a\delta} F =
  \mathcal{P} F^{-1} e^{2a\delta} F$ and $\langle \phi, \psi \rangle_{\mathcal{L}} =
  \int e^{2a\delta} \overline{(F\phi)(\delta)} (F\psi)(\delta)\,d\delta$.
- `shifted_norm_ratio_unbounded_above`, `shifted_norm_ratio_unbounded_below`,
  `shifted_norms_not_equivalent`, `no_clm_decompExt_to_L2`, `no_clm_L2_to_decompExt`:
  non-equivalence of $\|\cdot\|_{\mathcal{L}}$ and $\|\cdot\|_{L^2}$ when $a \ne 0$, and
  non-identification of $\mathcal{H}_{ext}$ with $L^2(\mathbb{R})$.
-/

public section

noncomputable section

open Complex InnerProductSpace MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace SchwartzMap Topology FourierTransform Real

namespace Papers.arxiv_2411_04247

section PhysFourierTransform

private lemma sqrt_twoPi_ne_zero_C : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))

/-- Physics-normalized Fourier transform on `𝓢(ℝ, ℂ)`:
`(F f)(δ) = (2 * π)^(-1/2) * ∫ x, exp (-i δ x) * f x` (`main.tex:1133`). -/
def physFourierCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ •
    (scaleSchwartzCLM (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))).comp
      (SchwartzMap.fourierTransformCLM ℂ)

theorem physFourierCLM_def :
    physFourierCLM =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ •
        (scaleSchwartzCLM (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))).comp
          (SchwartzMap.fourierTransformCLM ℂ) := by
  rw [physFourierCLM]

theorem physFourierCLM_apply_integral (f : 𝓢(ℝ, ℂ)) (δ : ℝ) :
    physFourierCLM f δ =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ∫ x : ℝ, Complex.exp (-(Complex.I * (δ : ℂ) * (x : ℂ))) * f x := by
  rw [physFourierCLM_def, smul_apply, ContinuousLinearMap.comp_apply,
    smul_apply, scaleSchwartzCLM_apply, SchwartzMap.fourierTransformCLM_apply,
    SchwartzMap.fourier_coe, Real.fourier_eq', smul_eq_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 1
  have harg : -2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ * δ⟫_ℝ = -(δ * x) := by
    rw [RCLike.inner_apply, conj_trivial]
    field_simp [mul_ne_zero two_ne_zero Real.pi_ne_zero]
  rw [harg]
  push_cast
  congr 1
  ring

/-- Inverse physics-normalized Fourier transform on `𝓢(ℝ, ℂ)`. -/
def physFourierInvCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
    (paritySchwartzCLM.comp (SchwartzMap.fourierTransformCLM ℂ)).comp
      (scaleSchwartzCLM (mul_ne_zero two_ne_zero Real.pi_ne_zero))

theorem physFourierInvCLM_def :
    physFourierInvCLM =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
        (paritySchwartzCLM.comp (SchwartzMap.fourierTransformCLM ℂ)).comp
          (scaleSchwartzCLM (mul_ne_zero two_ne_zero Real.pi_ne_zero)) := by
  rw [physFourierInvCLM]

private lemma parity_fourier_eq_fourierInv (g : 𝓢(ℝ, ℂ)) :
    paritySchwartzCLM (SchwartzMap.fourierTransformCLM ℂ g) = 𝓕⁻ g := by
  ext x
  rw [paritySchwartzCLM_apply, SchwartzMap.fourierTransformCLM_apply,
    SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq_fourier_neg]

private lemma fourier_coe_integrable (g : 𝓢(ℝ, ℂ)) : Integrable (𝓕 (g : ℝ → ℂ)) volume := by
  have hg : Integrable (SchwartzMap.fourierTransformCLM ℂ g : ℝ → ℂ) volume :=
    SchwartzMap.integrable _
  rwa [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe] at hg

@[simp]
theorem physFourierInv_physFourier (f : 𝓢(ℝ, ℂ)) :
    physFourierInvCLM (physFourierCLM f) = f := by
  have hscale :
      scaleSchwartzCLM (mul_ne_zero two_ne_zero Real.pi_ne_zero) (physFourierCLM f) =
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ • SchwartzMap.fourierTransformCLM ℂ f := by
    ext ξ
    rw [scaleSchwartzCLM_apply, physFourierCLM_def, smul_apply,
      ContinuousLinearMap.comp_apply, smul_apply, scaleSchwartzCLM_apply, smul_apply,
      smul_eq_mul, smul_eq_mul,
      show (2 * Real.pi)⁻¹ * (2 * Real.pi * ξ) = ξ by
        field_simp [mul_ne_zero two_ne_zero Real.pi_ne_zero]]
  rw [physFourierInvCLM_def, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hscale, map_smul, map_smul,
    parity_fourier_eq_fourierInv, smul_smul, mul_inv_cancel₀ sqrt_twoPi_ne_zero_C, one_smul]
  ext x
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe]
  exact congrArg (fun u : ℝ → ℂ ↦ u x)
    (Continuous.fourierInv_fourier_eq f.continuous (SchwartzMap.integrable f)
      (fourier_coe_integrable f))

@[simp]
theorem physFourier_physFourierInv (f : 𝓢(ℝ, ℂ)) :
    physFourierCLM (physFourierInvCLM f) = f := by
  let g := scaleSchwartzCLM (mul_ne_zero two_ne_zero Real.pi_ne_zero) f
  have hff : SchwartzMap.fourierTransformCLM ℂ
      (paritySchwartzCLM (SchwartzMap.fourierTransformCLM ℂ g)) = g := by
    ext x
    rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe,
      parity_fourier_eq_fourierInv, SchwartzMap.fourierInv_coe]
    exact congrArg (fun u : ℝ → ℂ ↦ u x)
      (Continuous.fourier_fourierInv_eq g.continuous (SchwartzMap.integrable g)
        (fourier_coe_integrable g))
  rw [physFourierCLM_def, physFourierInvCLM_def, smul_apply,
    ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_smul, hff,
    map_smul, smul_smul, inv_mul_cancel₀ sqrt_twoPi_ne_zero_C, one_smul]
  ext δ
  rw [scaleSchwartzCLM_apply, scaleSchwartzCLM_apply,
    show 2 * Real.pi * ((2 * Real.pi)⁻¹ * δ) = δ by
      field_simp [mul_ne_zero two_ne_zero Real.pi_ne_zero]]

theorem physFourier_parity (f : 𝓢(ℝ, ℂ)) :
    physFourierCLM (paritySchwartz f) = paritySchwartz (physFourierCLM f) := by
  ext δ
  rw [physFourierCLM_apply_integral, paritySchwartz_apply, physFourierCLM_apply_integral]
  congr 1
  have hcov := integral_neg_eq_self
    (fun y : ℝ ↦ Complex.exp (-(Complex.I * ((-δ : ℝ) : ℂ) * (y : ℂ))) * f y) volume
  rw [← hcov]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [paritySchwartz_apply]
  congr 2
  push_cast
  ring

theorem physFourierInv_parity (f : 𝓢(ℝ, ℂ)) :
    physFourierInvCLM (paritySchwartz f) = paritySchwartz (physFourierInvCLM f) := by
  have h := congrArg physFourierInvCLM (physFourier_parity (physFourierInvCLM f))
  rw [physFourier_physFourierInv, physFourierInv_physFourier] at h
  exact h.symm

/-- Plancherel inner-product identity for `physFourierCLM`. -/
theorem physFourier_inner_eq (f g : 𝓢(ℝ, ℂ)) :
    ∫ δ : ℝ, starRingEnd ℂ (physFourierCLM f δ) * physFourierCLM g δ =
      ∫ x : ℝ, starRingEnd ℂ (f x) * g x := by
  have hc : starRingEnd ℂ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity)]
  have hint :
      (∫ δ : ℝ, starRingEnd ℂ (physFourierCLM f δ) * physFourierCLM g δ) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ δ : ℝ, ⟪(𝓕 f) ((2 * Real.pi)⁻¹ * δ), (𝓕 g) ((2 * Real.pi)⁻¹ * δ)⟫_ℂ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun δ ↦ ?_)
    dsimp only
    simp only [physFourierCLM_def, smul_apply, ContinuousLinearMap.comp_apply,
      scaleSchwartzCLM_apply, SchwartzMap.fourierTransformCLM_apply, smul_eq_mul,
      map_mul, RCLike.inner_apply, mul_comm ((𝓕 g) _)]
    calc
      starRingEnd ℂ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
            starRingEnd ℂ (𝓕 f ((2 * Real.pi)⁻¹ * δ)) *
          (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * 𝓕 g ((2 * Real.pi)⁻¹ * δ)) =
          (starRingEnd ℂ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
            ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹) *
            (starRingEnd ℂ (𝓕 f ((2 * Real.pi)⁻¹ * δ)) * 𝓕 g ((2 * Real.pi)⁻¹ * δ)) := by ring
      _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (starRingEnd ℂ (𝓕 f ((2 * Real.pi)⁻¹ * δ)) * 𝓕 g ((2 * Real.pi)⁻¹ * δ)) := by
          rw [hc]
  have hcov := Measure.integral_comp_mul_left
    (fun ξ : ℝ ↦ ⟪(𝓕 f) ξ, (𝓕 g) ξ⟫_ℂ) (2 * Real.pi)⁻¹
  rw [inv_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi), Complex.real_smul] at hcov
  rw [hint, hcov, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)),
    one_mul, SchwartzMap.integral_inner_fourier_fourier f g]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, mul_comm]

theorem physFourier_normSq_eq (f : 𝓢(ℝ, ℂ)) :
    ‖(physFourierCLM f).toLp 2 (volume : Measure ℝ)‖ ^ 2 =
      ‖f.toLp 2 (volume : Measure ℝ)‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    SchwartzMap.inner_toL2_toL2_eq (physFourierCLM f) (physFourierCLM f) (volume : Measure ℝ),
    SchwartzMap.inner_toL2_toL2_eq f f (volume : Measure ℝ)]
  congr 1
  simpa only [RCLike.inner_apply, mul_comm] using physFourier_inner_eq f f

/-- Hermite eigenfunction identity `F f_n = (-i)^n f_n` (`main.tex:1138`). -/
theorem physFourier_hermiteSchwartzMapC (n : ℕ) :
    physFourierCLM (hermiteSchwartzMapC n) = (-Complex.I) ^ n • hermiteSchwartzMapC n := by
  ext δ
  rw [physFourierCLM_apply_integral, smul_apply, smul_eq_mul, hermiteSchwartzMapC_apply]
  set s := Real.sqrt (2 * Real.pi)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hfun :
      (fun x : ℝ ↦ Complex.exp (-(Complex.I * (δ : ℂ) * (x : ℂ))) * hermiteSchwartzMapC n x) =
        fun x : ℝ ↦
          ((Real.sqrt s : ℝ) : ℂ)⁻¹ *
            (Complex.exp ((↑(-2 * Real.pi * ⟪s⁻¹ * x, s⁻¹ * δ⟫_ℝ) * Complex.I)) •
              (TauCeti.twoPiHermiteFunction n (s⁻¹ * x) : ℂ)) := by
    ext x
    rw [hermiteSchwartzMapC_apply, TauCeti.twoPiHermiteFunction_def,
      show Real.sqrt (2 * Real.pi) = s from rfl,
      show s * (s⁻¹ * x) = x by field_simp [hs0.ne'], smul_eq_mul]
    have harg : -2 * Real.pi * ⟪s⁻¹ * x, s⁻¹ * δ⟫_ℝ = -(δ * x) := by
      rw [RCLike.inner_apply, conj_trivial]
      calc
        -2 * Real.pi * (s⁻¹ * δ * (s⁻¹ * x)) = -(2 * Real.pi / s ^ 2) * (δ * x) := by ring
        _ = -(δ * x) := by rw [hs2, div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero)]; ring
    rw [harg]
    have hexp :
        Complex.exp ((↑(-(δ * x)) * Complex.I)) =
          Complex.exp (-(Complex.I * (δ : ℂ) * (x : ℂ))) := by
      congr 1; push_cast; ring
    rw [hexp]
    push_cast
    have hrs : (Real.sqrt s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs0).ne'
    field_simp [hrs]
  have hcov := Measure.integral_comp_mul_left
    (fun y : ℝ ↦
      Complex.exp ((↑(-2 * Real.pi * ⟪y, s⁻¹ * δ⟫_ℝ) * Complex.I)) •
        (TauCeti.twoPiHermiteFunction n y : ℂ)) s⁻¹
  rw [inv_inv, abs_of_pos hs0, Complex.real_smul] at hcov
  rw [hfun, integral_const_mul, hcov,
    ← Real.fourier_eq' (fun y ↦ (TauCeti.twoPiHermiteFunction n y : ℂ)) (s⁻¹ * δ),
    TauCeti.fourier_twoPiHermiteFunction]
  dsimp only
  rw [TauCeti.twoPiHermiteFunction_def, show Real.sqrt (2 * Real.pi) = s from rfl,
    show s * (s⁻¹ * δ) = δ by field_simp [hs0.ne']]
  push_cast
  have hrs : (Real.sqrt s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs0).ne'
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  field_simp [hrs, hsC]

end PhysFourierTransform

section ShiftedFourierCharacterization

/-- Contour-shift Fourier identity `(F \phi_n)(\delta) = e^{-a\delta} (F f_n)(\delta)`
(`main.tex:1134`). -/
theorem physFourier_shiftedHermite (a : ℝ) (n : ℕ) (δ : ℝ) :
    physFourierCLM (shiftedHermiteSchwartz a n) δ =
      ((Real.exp (-a * δ) : ℝ) : ℂ) * physFourierCLM (hermiteSchwartzMapC n) δ := by
  rw [physFourierCLM_apply_integral, physFourierCLM_apply_integral]
  have hint :
      (fun x : ℝ ↦
          Complex.exp (-(Complex.I * (δ : ℂ) * (x : ℂ))) * shiftedHermiteSchwartz a n x) =
        fun x : ℝ ↦
          ((Real.exp (-a * δ) : ℝ) : ℂ) *
            (Complex.exp ((-Complex.I * (δ : ℂ)) * ((x : ℂ) + (a : ℂ) * Complex.I)) *
              shiftedHermiteSchwartz a n x) := by
    ext x
    rw [Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hint, integral_const_mul, integral_shiftedHermite_cexp_mul a n (-Complex.I * (δ : ℂ))]
  have hint2 :
      (fun x : ℝ ↦ Complex.exp ((-Complex.I * (δ : ℂ)) * (x : ℂ)) * hermiteSchwartzMapC n x) =
        fun x : ℝ ↦ Complex.exp (-(Complex.I * (δ : ℂ) * (x : ℂ))) * hermiteSchwartzMapC n x := by
    ext x
    congr 2
    ring
  rw [hint2]
  ring

theorem physFourier_shiftedHermite_hermite (a : ℝ) (n : ℕ) (δ : ℝ) :
    physFourierCLM (shiftedHermiteSchwartz a n) δ =
      ((Real.exp (-a * δ) : ℝ) : ℂ) * (-Complex.I) ^ n * hermiteSchwartzMapC n δ := by
  rw [physFourier_shiftedHermite, physFourier_hermiteSchwartzMapC, smul_apply, smul_eq_mul]
  ring

/-- Fundamental Fourier-parity identity on `shiftedSpace a`:
`F(P J_L \phi)(\delta) = e^{2a\delta} (F \phi)(\delta)` (`main.tex:1143`). -/
theorem physFourier_parity_toSymm (a : ℝ) (φ : shiftedSpace a) (δ : ℝ) :
    physFourierCLM (paritySchwartz ((shiftedDecomp a).toSymm φ).1) δ =
      ((Real.exp (2 * a * δ) : ℝ) : ℂ) * physFourierCLM φ.1 δ := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (span_range_shiftedHermiteVec_eq_top a ▸ Submodule.mem_top :
      φ ∈ Submodule.span ℂ (Set.range (shiftedHermiteVec a)))
  rw [Finsupp.sum]
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.mul_sum,
    sum_apply, smul_apply, smul_eq_mul, shiftedDecomp_toSymm_hermite, shiftedHermiteVec_coe]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [physFourier_parity, paritySchwartz_apply, physFourier_shiftedHermite_hermite,
    physFourier_shiftedHermite_hermite, hermiteSchwartzMapC_neg]
  have hexp :
      ((Real.exp (2 * a * δ) : ℝ) : ℂ) * ((Real.exp (-a * δ) : ℝ) : ℂ) =
        ((Real.exp (-a * (-δ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  calc
    c n * ((-1 : ℂ) ^ n *
          (((Real.exp (-a * -δ) : ℝ) : ℂ) * (-Complex.I) ^ n *
            ((-1 : ℂ) ^ n * hermiteSchwartzMapC n δ))) =
        c n * (((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
          (((Real.exp (-a * -δ) : ℝ) : ℂ) * (-Complex.I) ^ n * hermiteSchwartzMapC n δ)) := by
        ring
    _ = ((Real.exp (2 * a * δ) : ℝ) : ℂ) *
          (c n * (((Real.exp (-a * δ) : ℝ) : ℂ) * (-Complex.I) ^ n * hermiteSchwartzMapC n δ)) := by
        rw [← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_mul, ← hexp]
        ring

/-- Factorized representation `A = F⁻¹ e^{-aδ} F P F⁻¹ e^{aδ} F` on basis vectors `\phi_n`
(`main.tex:1136-1140`). -/
theorem shiftedDecomp_toSymm_fourier_factor (a : ℝ) (n : ℕ) :
    ∃ ψ₁ ψ₂ : 𝓢(ℝ, ℂ),
      (∀ δ : ℝ, ψ₁ δ = ((Real.exp (a * δ) : ℝ) : ℂ) *
          physFourierCLM (shiftedHermiteSchwartz a n) δ) ∧
        (∀ δ : ℝ, ψ₂ δ = ((Real.exp (-a * δ) : ℝ) : ℂ) *
          physFourierCLM (paritySchwartz (physFourierInvCLM ψ₁)) δ) ∧
        physFourierInvCLM ψ₂ = ((shiftedDecomp a).toSymm (shiftedHermiteVec a n)).1 := by
  refine ⟨physFourierCLM (hermiteSchwartzMapC n),
    (-1 : ℂ) ^ n • physFourierCLM (shiftedHermiteSchwartz a n), ?_, ?_, ?_⟩
  · intro δ
    rw [physFourier_shiftedHermite, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show a * δ + -a * δ = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul]
  · intro δ
    rw [physFourierInv_physFourier, paritySchwartz_hermiteSchwartzMapC, map_smul,
      physFourier_hermiteSchwartzMapC, smul_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, physFourier_shiftedHermite, physFourier_hermiteSchwartzMapC, smul_apply,
      smul_eq_mul]
    ring
  · rw [map_smul, physFourierInv_physFourier, shiftedDecomp_toSymm_hermite, Submodule.coe_smul,
      shiftedHermiteVec_coe]

/-- Unitary representation `J_L = P F⁻¹ e^{2aδ} F` on `shiftedSpace a` (`main.tex:1143`). -/
theorem shiftedDecomp_toSymm_fourier_eq (a : ℝ) (φ : shiftedSpace a) :
    ∃ ψ : 𝓢(ℝ, ℂ),
      (∀ δ : ℝ, ψ δ = ((Real.exp (2 * a * δ) : ℝ) : ℂ) * physFourierCLM φ.1 δ) ∧
        ((shiftedDecomp a).toSymm φ).1 = paritySchwartz (physFourierInvCLM ψ) := by
  refine ⟨physFourierCLM (paritySchwartz ((shiftedDecomp a).toSymm φ).1),
    physFourier_parity_toSymm a φ, ?_⟩
  rw [physFourierInv_physFourier, paritySchwartz_involutive]

/-- Fourier-weighted inner product formula on `shiftedSpace a` (`main.tex:1147`):
`\langle \phi, \psi \rangle_{\mathcal{L}} = \int_{\mathbb{R}} e^{2a\delta}
\overline{(F\phi)(\delta)} (F\psi)(\delta)\,d\delta`. -/
theorem shiftedDecomp_decompInner_eq_fourier (a : ℝ) (φ ψ : shiftedSpace a) :
    (shiftedDecomp a).decompInner φ ψ =
      ∫ δ : ℝ, ((Real.exp (2 * a * δ) : ℝ) : ℂ) *
        starRingEnd ℂ (physFourierCLM φ.1 δ) * physFourierCLM ψ.1 δ := by
  rw [(shiftedDecomp a).decompInner_def, ptShiftedForm_apply, ptSchwartzForm_apply]
  have harg :
      (fun x : ℝ ↦ starRingEnd ℂ (((shiftedDecomp a).toSymm φ).1 (-x)) * ψ.1 x) =
        fun x : ℝ ↦ starRingEnd ℂ (paritySchwartz ((shiftedDecomp a).toSymm φ).1 x) * ψ.1 x := by
    ext x
    rw [paritySchwartz_apply]
  rw [harg, ← physFourier_inner_eq (paritySchwartz ((shiftedDecomp a).toSymm φ).1) ψ.1]
  refine integral_congr_ae (Eventually.of_forall fun δ ↦ ?_)
  dsimp only
  rw [physFourier_parity_toSymm a φ δ, map_mul, Complex.conj_ofReal]

theorem shiftedDecomp_decompNorm_sq_eq_fourier (a : ℝ) (φ : shiftedSpace a) :
    (shiftedDecomp a).decompNorm φ ^ 2 =
      ∫ δ : ℝ, Real.exp (2 * a * δ) * ‖physFourierCLM φ.1 δ‖ ^ 2 := by
  rw [(shiftedDecomp a).decompNorm_sq (ptShiftedForm_isSymm a),
    shiftedDecomp_decompInner_eq_fourier]
  have hfun :
      (fun δ : ℝ ↦ ((Real.exp (2 * a * δ) : ℝ) : ℂ) *
          starRingEnd ℂ (physFourierCLM φ.1 δ) * physFourierCLM φ.1 δ) =
        fun δ : ℝ ↦
          RCLike.ofReal (Real.exp (2 * a * δ) * ‖physFourierCLM φ.1 δ‖ ^ 2) := by
    ext δ
    rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rfl
  rw [hfun, integral_ofReal]
  rfl

theorem shifted_normSq_L2_eq_fourier {a : ℝ} (φ : shiftedSpace a) :
    ‖φ.1.toLp 2 (volume : Measure ℝ)‖ ^ 2 =
      ∫ δ : ℝ, ‖physFourierCLM φ.1 δ‖ ^ 2 := by
  rw [← physFourier_normSq_eq φ.1, norm_sq_eq_re_inner (𝕜 := ℂ),
    SchwartzMap.inner_toL2_toL2_eq (physFourierCLM φ.1) (physFourierCLM φ.1)
      (volume : Measure ℝ)]
  have hfun :
      (fun δ : ℝ ↦ ⟪physFourierCLM φ.1 δ, physFourierCLM φ.1 δ⟫_ℂ) =
        fun δ : ℝ ↦ RCLike.ofReal (‖physFourierCLM φ.1 δ‖ ^ 2) := by
    ext δ
    rw [RCLike.inner_apply, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow]
    rfl
  rw [hfun, integral_ofReal]
  rfl

end ShiftedFourierCharacterization

section NonEquivalentNorms

private lemma hasTemperateGrowth_poly_eval_C (P : Polynomial ℂ) :
    Function.HasTemperateGrowth (fun x : ℝ ↦ P.eval (x : ℂ)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    convert hP.add hQ using 1
    ext x
    simp
  | monomial n c =>
    have hm : Function.HasTemperateGrowth
        ((fun _ : ℝ ↦ c) * (fun x : ℝ ↦ (x : ℂ)) ^ n) :=
      (Function.HasTemperateGrowth.const c).mul (Complex.hasTemperateGrowth_ofReal.pow n)
    convert hm using 1
    ext x
    simp

private noncomputable def gaussianSchwartz0 : 𝓢(ℝ, ℂ) :=
  ((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) • hermiteSchwartzMapC 0

private lemma gaussianSchwartz0_apply (x : ℝ) :
    gaussianSchwartz0 x = ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) := by
  rw [gaussianSchwartz0, smul_apply, smul_eq_mul, hermiteSchwartzMapC_apply,
    TauCeti.hermiteFunction_zero, ← Complex.ofReal_mul]
  have hpos : Real.sqrt (Real.sqrt Real.pi) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hpos]

private noncomputable def taylorPolyC (c : ℝ) (k : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (k + 1),
    Polynomial.C ((c ^ j / (j.factorial : ℝ) : ℝ) : ℂ) * Polynomial.X ^ j

private lemma taylorPolyC_eval (c : ℝ) (k : ℕ) (δ : ℝ) :
    (taylorPolyC c k).eval (δ : ℂ) =
      (((∑ j ∈ Finset.range (k + 1), (c * δ) ^ j / (j.factorial : ℝ)) : ℝ) : ℂ) := by
  rw [taylorPolyC, ← Polynomial.coe_evalRingHom, map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, mul_pow]
  push_cast
  ring

private lemma abs_taylorPolyC_eval_le (c : ℝ) (k : ℕ) (δ : ℝ) :
    ‖(taylorPolyC c k).eval (δ : ℂ)‖ ≤ Real.exp (|c| * |δ|) := by
  rw [taylorPolyC_eval, Complex.norm_real, Real.norm_eq_abs]
  calc
    |∑ j ∈ Finset.range (k + 1), (c * δ) ^ j / (j.factorial : ℝ)|
        ≤ ∑ j ∈ Finset.range (k + 1), |(c * δ) ^ j / (j.factorial : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range (k + 1), |c * δ| ^ j / (j.factorial : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_div, abs_pow, Nat.abs_cast]
    _ ≤ Real.exp |c * δ| := Real.sum_le_exp_of_nonneg (abs_nonneg _) _
    _ = Real.exp (|c| * |δ|) := by rw [abs_mul]

private lemma tendsto_taylorPolyC_eval (c δ : ℝ) :
    Tendsto (fun k : ℕ ↦ ‖(taylorPolyC c k).eval (δ : ℂ)‖ ^ 2) atTop
      (𝓝 (Real.exp (2 * c * δ))) := by
  have hsum := (NormedSpace.expSeries_div_hasSum_exp (c * δ)).tendsto_sum_nat
  rw [← Real.exp_eq_exp_ℝ] at hsum
  have hcomp : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
      (c * δ) ^ j / (j.factorial : ℝ)) atTop (𝓝 (Real.exp (c * δ))) :=
    hsum.comp (tendsto_add_atTop_nat 1)
  have hnorm : Tendsto (fun k : ℕ ↦
      ‖(taylorPolyC c k).eval (δ : ℂ)‖ ^ 2) atTop (𝓝 (|Real.exp (c * δ)| ^ 2)) := by
    have hfun : (fun k : ℕ ↦ ‖(taylorPolyC c k).eval (δ : ℂ)‖ ^ 2) =
        fun k : ℕ ↦ |∑ j ∈ Finset.range (k + 1), (c * δ) ^ j / (j.factorial : ℝ)| ^ 2 := by
      ext k
      rw [taylorPolyC_eval, Complex.norm_real, Real.norm_eq_abs]
    rw [hfun]
    exact (hcomp.abs).pow 2
  have hexp : |Real.exp (c * δ)| ^ 2 = Real.exp (2 * c * δ) := by
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rwa [hexp] at hnorm

private lemma integrable_exp_linear_sub_sq (c : ℝ) :
    Integrable (fun δ : ℝ ↦ Real.exp (2 * c * δ - δ ^ 2)) volume := by
  have hfun : (fun δ : ℝ ↦ Real.exp (2 * c * δ - δ ^ 2)) =
      fun δ : ℝ ↦ Real.exp (c ^ 2) * Real.exp (-1 * (δ - c) ^ 2) := by
    ext δ
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfun]
  exact ((integrable_exp_neg_mul_sq one_pos).comp_sub_right c).const_mul _

private lemma integral_exp_linear_sub_sq (c : ℝ) :
    ∫ δ : ℝ, Real.exp (2 * c * δ - δ ^ 2) = Real.exp (c ^ 2) * Real.sqrt Real.pi := by
  have hfun : (fun δ : ℝ ↦ Real.exp (2 * c * δ - δ ^ 2)) =
      fun δ : ℝ ↦ Real.exp (c ^ 2) * Real.exp (-1 * (δ - c) ^ 2) := by
    ext δ
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfun, integral_const_mul, integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-1 * u ^ 2)) c,
    integral_gaussian 1, div_one]

private lemma exists_shifted_taylor_limits (a c : ℝ) :
    ∃ φ : ℕ → shiftedSpace a,
      Tendsto (fun k ↦ (shiftedDecomp a).decompNorm (φ k) ^ 2) atTop
        (𝓝 (Real.exp (c ^ 2) * Real.sqrt Real.pi)) ∧
      Tendsto (fun k ↦ ‖(φ k).1.toLp 2 (volume : Measure ℝ)‖ ^ 2) atTop
        (𝓝 (Real.exp ((c - a) ^ 2) * Real.sqrt Real.pi)) := by
  let p : ℕ → 𝓢(ℝ, ℂ) := fun k ↦
    SchwartzMap.smulLeftCLM ℂ (fun δ : ℝ ↦ (taylorPolyC c k).eval (δ : ℂ)) gaussianSchwartz0
  have hp_mem : ∀ k : ℕ, p k ∈ polyGaussianSpace := fun k ↦ by
    rw [mem_polyGaussianSpace_iff_poly_mul_gaussian]
    refine ⟨taylorPolyC c k, fun δ ↦ ?_⟩
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_poly_eval_C _), smul_eq_mul,
      gaussianSchwartz0_apply, Complex.ofReal_exp]
    push_cast
    rfl
  let coeff : ℕ → (ℕ →₀ ℂ) := fun k ↦
    (Finsupp.mem_span_range_iff_exists_finsupp.mp
      (span_range_hermitePolyVec_eq_top ▸ Submodule.mem_top :
        (⟨p k, hp_mem k⟩ : polyGaussianSpace) ∈
          Submodule.span ℂ (Set.range hermitePolyVec))).choose
  have hcoeff : ∀ k : ℕ, (coeff k).sum (fun n cn ↦ cn • hermitePolyVec n) = ⟨p k, hp_mem k⟩ :=
    fun k ↦
      (Finsupp.mem_span_range_iff_exists_finsupp.mp
        (span_range_hermitePolyVec_eq_top ▸ Submodule.mem_top :
          (⟨p k, hp_mem k⟩ : polyGaussianSpace) ∈
            Submodule.span ℂ (Set.range hermitePolyVec))).choose_spec
  let φ : ℕ → shiftedSpace a := fun k ↦
    ∑ n ∈ (coeff k).support, (coeff k n * (Complex.I : ℂ) ^ n) • shiftedHermiteVec a n
  have hF : ∀ k : ℕ, ∀ δ : ℝ,
      physFourierCLM (φ k).1 δ = ((Real.exp (-a * δ) : ℝ) : ℂ) * p k δ := fun k δ ↦ by
    have hp_sum : p k δ =
        ∑ n ∈ (coeff k).support, coeff k n * hermiteSchwartzMapC n δ := by
      have h := congrArg (fun v : polyGaussianSpace ↦ v.1 δ) (hcoeff k)
      rw [← h, Finsupp.sum]
      simp only [Submodule.coe_sum, Submodule.coe_smul, sum_apply, smul_apply, smul_eq_mul,
        hermitePolyVec_coe]
    simp only [φ, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, sum_apply,
      smul_apply, smul_eq_mul, shiftedHermiteVec_coe, physFourier_shiftedHermite_hermite,
      hp_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hI : (Complex.I : ℂ) ^ n * (-Complex.I) ^ n = 1 := by
      rw [← mul_pow, show (Complex.I : ℂ) * (-Complex.I) = 1 by
        rw [mul_neg, Complex.I_mul_I, neg_neg], one_pow]
    calc
      coeff k n * Complex.I ^ n *
            (((Real.exp (-a * δ) : ℝ) : ℂ) * (-Complex.I) ^ n * hermiteSchwartzMapC n δ) =
          ((Real.exp (-a * δ) : ℝ) : ℂ) *
            (coeff k n * ((Complex.I ^ n * (-Complex.I) ^ n) * hermiteSchwartzMapC n δ)) := by
          ring
      _ = ((Real.exp (-a * δ) : ℝ) : ℂ) * (coeff k n * hermiteSchwartzMapC n δ) := by
          rw [hI, one_mul]
  have hnorm_p : ∀ k : ℕ, ∀ δ : ℝ,
      ‖p k δ‖ ^ 2 = ‖(taylorPolyC c k).eval (δ : ℂ)‖ ^ 2 * Real.exp (-δ ^ 2) := fun k δ ↦ by
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_poly_eval_C _), smul_eq_mul,
      gaussianSchwartz0_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg
        (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hnorm_de : ∀ k : ℕ,
      (shiftedDecomp a).decompNorm (φ k) ^ 2 = ∫ δ : ℝ, ‖p k δ‖ ^ 2 := fun k ↦ by
    rw [shiftedDecomp_decompNorm_sq_eq_fourier]
    refine integral_congr_ae (Eventually.of_forall fun δ ↦ ?_)
    dsimp only
    rw [hF k δ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add,
      show 2 * a * δ + ((2 : ℕ) : ℝ) * (-a * δ) = 0 by push_cast; ring, Real.exp_zero, one_mul]
  have hnorm_l2 : ∀ k : ℕ,
      ‖(φ k).1.toLp 2 (volume : Measure ℝ)‖ ^ 2 =
        ∫ δ : ℝ, Real.exp (-2 * a * δ) * ‖p k δ‖ ^ 2 := fun k ↦ by
    rw [shifted_normSq_L2_eq_fourier]
    refine integral_congr_ae (Eventually.of_forall fun δ ↦ ?_)
    dsimp only
    rw [hF k δ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-a * δ) = -2 * a * δ by push_cast; ring]
  let bnd₁ : ℝ → ℝ := fun δ ↦ Real.exp (2 * |c| * δ - δ ^ 2) + Real.exp (-2 * |c| * δ - δ ^ 2)
  have hbnd₁_int : Integrable bnd₁ volume :=
    (integrable_exp_linear_sub_sq |c|).add
      (by simpa only [show 2 * (-|c|) = -2 * |c| by ring] using
        integrable_exp_linear_sub_sq (-|c|))
  have htend₁ : Tendsto (fun k ↦ (shiftedDecomp a).decompNorm (φ k) ^ 2) atTop
      (𝓝 (Real.exp (c ^ 2) * Real.sqrt Real.pi)) := by
    simp_rw [hnorm_de]
    rw [← integral_exp_linear_sub_sq c]
    refine tendsto_integral_of_dominated_convergence bnd₁
      (fun k ↦ (((p k).continuous.norm.pow 2)).aestronglyMeasurable) hbnd₁_int ?_ ?_
    · intro k
      refine Eventually.of_forall fun δ ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), hnorm_p]
      have h1 : ‖(taylorPolyC c k).eval (δ : ℂ)‖ ^ 2 * Real.exp (-δ ^ 2) ≤
          Real.exp (2 * |c| * |δ| - δ ^ 2) := by
        have hle := pow_le_pow_left₀ (norm_nonneg _) (abs_taylorPolyC_eval_le c k δ) 2
        rw [← Real.exp_nat_mul] at hle
        calc
          ‖(taylorPolyC c k).eval (δ : ℂ)‖ ^ 2 * Real.exp (-δ ^ 2) ≤
              Real.exp (((2 : ℕ) : ℝ) * (|c| * |δ|)) * Real.exp (-δ ^ 2) :=
            mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
          _ = Real.exp (2 * |c| * |δ| - δ ^ 2) := by rw [← Real.exp_add]; congr 1; push_cast; ring
      refine h1.trans ?_
      rcases abs_choice δ with hd | hd
      · rw [hd]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [hd, show 2 * |c| * -δ - δ ^ 2 = -2 * |c| * δ - δ ^ 2 by ring]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    · refine Eventually.of_forall fun δ ↦ ?_
      simp_rw [hnorm_p]
      have hl := (tendsto_taylorPolyC_eval c δ).mul_const (Real.exp (-δ ^ 2))
      rwa [← Real.exp_add, show 2 * c * δ + -δ ^ 2 = 2 * c * δ - δ ^ 2 by ring] at hl
  let bnd₂ : ℝ → ℝ := fun δ ↦
    Real.exp (2 * (|c| - a) * δ - δ ^ 2) + Real.exp (2 * (-|c| - a) * δ - δ ^ 2)
  have hbnd₂_int : Integrable bnd₂ volume :=
    (integrable_exp_linear_sub_sq (|c| - a)).add (integrable_exp_linear_sub_sq (-|c| - a))
  have htend₂ : Tendsto (fun k ↦ ‖(φ k).1.toLp 2 (volume : Measure ℝ)‖ ^ 2) atTop
      (𝓝 (Real.exp ((c - a) ^ 2) * Real.sqrt Real.pi)) := by
    simp_rw [hnorm_l2]
    rw [← integral_exp_linear_sub_sq (c - a)]
    refine tendsto_integral_of_dominated_convergence bnd₂ (fun k ↦ ?_) hbnd₂_int ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((p k).continuous.norm.pow 2)).aestronglyMeasurable
    · intro k
      refine Eventually.of_forall fun δ ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)), hnorm_p]
      have h1 : Real.exp (-2 * a * δ) *
            (‖(taylorPolyC c k).eval (δ : ℂ)‖ ^ 2 * Real.exp (-δ ^ 2)) ≤
          Real.exp (2 * |c| * |δ| - 2 * a * δ - δ ^ 2) := by
        have hle := pow_le_pow_left₀ (norm_nonneg _) (abs_taylorPolyC_eval_le c k δ) 2
        rw [← Real.exp_nat_mul] at hle
        calc
          Real.exp (-2 * a * δ) * (‖(taylorPolyC c k).eval (δ : ℂ)‖ ^ 2 * Real.exp (-δ ^ 2)) ≤
              Real.exp (-2 * a * δ) *
                (Real.exp (((2 : ℕ) : ℝ) * (|c| * |δ|)) * Real.exp (-δ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)
              (Real.exp_pos _).le
          _ = Real.exp (2 * |c| * |δ| - 2 * a * δ - δ ^ 2) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            push_cast
            ring
      refine h1.trans ?_
      rcases abs_choice δ with hd | hd
      · rw [hd, show 2 * |c| * δ - 2 * a * δ - δ ^ 2 = 2 * (|c| - a) * δ - δ ^ 2 by ring]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [hd, show 2 * |c| * -δ - 2 * a * δ - δ ^ 2 = 2 * (-|c| - a) * δ - δ ^ 2 by ring]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    · refine Eventually.of_forall fun δ ↦ ?_
      simp_rw [hnorm_p, show ∀ k : ℕ, Real.exp (-2 * a * δ) *
          (‖(taylorPolyC c k).eval (δ : ℂ)‖ ^ 2 * Real.exp (-δ ^ 2)) =
        (‖(taylorPolyC c k).eval (δ : ℂ)‖ ^ 2) * (Real.exp (-2 * a * δ) * Real.exp (-δ ^ 2)) by
          intro k; ring]
      have hl := (tendsto_taylorPolyC_eval c δ).mul_const
        (Real.exp (-2 * a * δ) * Real.exp (-δ ^ 2))
      have hlim : Real.exp (2 * c * δ) * (Real.exp (-2 * a * δ) * Real.exp (-δ ^ 2)) =
          Real.exp (2 * (c - a) * δ - δ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rwa [hlim] at hl
  exact ⟨φ, htend₁, htend₂⟩

private lemma exists_sq_lt_of_tendsto {f g : ℕ → ℝ} {L₁ L₂ M : ℝ}
    (hf : Tendsto (fun k ↦ f k ^ 2) atTop (𝓝 L₁))
    (hg : Tendsto (fun k ↦ g k ^ 2) atTop (𝓝 L₂))
    (hgt : M ^ 2 * L₁ < L₂) (hg0 : ∀ k, 0 ≤ g k) :
    ∃ k : ℕ, M * f k < g k := by
  have hsub : Tendsto (fun k ↦ g k ^ 2 - M ^ 2 * f k ^ 2) atTop (𝓝 (L₂ - M ^ 2 * L₁)) :=
    hg.sub (hf.const_mul (M ^ 2))
  have hpos : 0 < L₂ - M ^ 2 * L₁ := sub_pos.mpr hgt
  obtain ⟨k, hk⟩ := ((tendsto_order.mp hsub).1 0 hpos).exists
  refine ⟨k, ?_⟩
  have hlt : (M * f k) ^ 2 < g k ^ 2 := by rw [mul_pow]; linarith
  by_contra hle
  push Not at hle
  have hsq : g k ^ 2 ≤ (M * f k) ^ 2 := pow_le_pow_left₀ (hg0 k) hle 2
  linarith

/-- Unboundedness of `‖φ‖_{L²} / ‖φ‖_L` on `shiftedSpace a` when `a ≠ 0`. -/
theorem shifted_norm_ratio_unbounded_above {a : ℝ} (ha : a ≠ 0) (C : ℝ) :
    ∃ φ : shiftedSpace a,
      C * (shiftedDecomp a).decompNorm φ < ‖φ.1.toLp 2 (volume : Measure ℝ)‖ := by
  let M := max C 1
  let c : ℝ := (a ^ 2 - Real.log (M ^ 2 + 1)) / (2 * a)
  obtain ⟨φ, ht1, ht2⟩ := exists_shifted_taylor_limits a c
  have hlog : Real.log (M ^ 2 + 1) = a ^ 2 - 2 * a * c := by
    dsimp only [c]
    field_simp [ha]
    ring
  have hdiff_exp : Real.exp (c ^ 2) * (M ^ 2 + 1) = Real.exp ((c - a) ^ 2) := by
    rw [← Real.exp_log (by positivity : 0 < M ^ 2 + 1), hlog, ← Real.exp_add]
    congr 1
    ring
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlt : M ^ 2 * (Real.exp (c ^ 2) * Real.sqrt Real.pi) <
      Real.exp ((c - a) ^ 2) * Real.sqrt Real.pi := by
    rw [← hdiff_exp]
    nlinarith [Real.exp_pos (c ^ 2)]
  obtain ⟨k, hk⟩ := exists_sq_lt_of_tendsto ht1 ht2 hlt (fun _ ↦ norm_nonneg _)
  refine ⟨φ k, lt_of_le_of_lt ?_ hk⟩
  exact mul_le_mul_of_nonneg_right (le_max_left C 1) ((shiftedDecomp a).decompNorm_nonneg _)

/-- Unboundedness of `‖φ‖_L / ‖φ‖_{L²}` on `shiftedSpace a` when `a ≠ 0`. -/
theorem shifted_norm_ratio_unbounded_below {a : ℝ} (ha : a ≠ 0) (C : ℝ) :
    ∃ φ : shiftedSpace a,
      C * ‖φ.1.toLp 2 (volume : Measure ℝ)‖ < (shiftedDecomp a).decompNorm φ := by
  let M := max C 1
  let c : ℝ := (a ^ 2 + Real.log (M ^ 2 + 1)) / (2 * a)
  obtain ⟨φ, ht1, ht2⟩ := exists_shifted_taylor_limits a c
  have hlog : Real.log (M ^ 2 + 1) = 2 * a * c - a ^ 2 := by
    dsimp only [c]
    field_simp [ha]
    ring
  have hdiff_exp : Real.exp ((c - a) ^ 2) * (M ^ 2 + 1) = Real.exp (c ^ 2) := by
    rw [← Real.exp_log (by positivity : 0 < M ^ 2 + 1), hlog, ← Real.exp_add]
    congr 1
    ring
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlt : M ^ 2 * (Real.exp ((c - a) ^ 2) * Real.sqrt Real.pi) <
      Real.exp (c ^ 2) * Real.sqrt Real.pi := by
    rw [← hdiff_exp]
    nlinarith [Real.exp_pos ((c - a) ^ 2)]
  obtain ⟨k, hk⟩ := exists_sq_lt_of_tendsto ht2 ht1 hlt
    (fun j ↦ (shiftedDecomp a).decompNorm_nonneg _)
  refine ⟨φ k, lt_of_le_of_lt ?_ hk⟩
  exact mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _)

/-- Non-equivalence of `‖·‖_L` and `‖·‖_{L²}` on `shiftedSpace a` when `a ≠ 0`
(`main.tex:1149`). -/
theorem shifted_norms_not_equivalent {a : ℝ} (ha : a ≠ 0) :
    (¬ ∃ C₁ : ℝ, ∀ φ : shiftedSpace a,
        (shiftedDecomp a).decompNorm φ ≤ C₁ * ‖φ.1.toLp 2 (volume : Measure ℝ)‖) ∧
      (¬ ∃ C₂ : ℝ, ∀ φ : shiftedSpace a,
        ‖φ.1.toLp 2 (volume : Measure ℝ)‖ ≤ C₂ * (shiftedDecomp a).decompNorm φ) := by
  constructor
  · rintro ⟨C₁, hC₁⟩
    obtain ⟨φ, hlt⟩ := shifted_norm_ratio_unbounded_below ha C₁
    exact hlt.not_ge (hC₁ φ)
  · rintro ⟨C₂, hC₂⟩
    obtain ⟨φ, hlt⟩ := shifted_norm_ratio_unbounded_above ha C₂
    exact hlt.not_ge (hC₂ φ)

/-- The Hilbert completion `(H_ext, ‖·‖_L)` does not continuously embed into `L²(ℝ; ℂ)` extending
the identity on `shiftedSpace a` when `a ≠ 0` (`main.tex:1149`). -/
theorem no_clm_decompExt_to_L2 {a : ℝ} (ha : a ≠ 0) :
    ¬ ∃ T : DecompExt (ptShiftedForm_isSymm a) (shiftedDecomp a) →L[ℂ]
        Lp ℂ 2 (volume : Measure ℝ),
      ∀ φ : shiftedSpace a,
        T (decompEmbed (ptShiftedForm_isSymm a) (shiftedDecomp a) φ) =
          φ.1.toLp 2 (volume : Measure ℝ) := by
  rintro ⟨T, hT⟩
  obtain ⟨φ, hlt⟩ := shifted_norm_ratio_unbounded_above ha ‖T‖
  have hbd : ‖φ.1.toLp 2 (volume : Measure ℝ)‖ ≤ ‖T‖ * (shiftedDecomp a).decompNorm φ := by
    rw [← hT φ, ← norm_decompEmbed (ptShiftedForm_isSymm a) (shiftedDecomp a) φ]
    exact T.le_opNorm _
  exact hlt.not_ge hbd

/-- `L²(ℝ; ℂ)` does not continuously embed into `(H_ext, ‖·‖_L)` extending the identity on
`shiftedSpace a` when `a ≠ 0` (`main.tex:1149`). -/
theorem no_clm_L2_to_decompExt {a : ℝ} (ha : a ≠ 0) :
    ¬ ∃ S : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ]
        DecompExt (ptShiftedForm_isSymm a) (shiftedDecomp a),
      ∀ φ : shiftedSpace a,
        S (φ.1.toLp 2 (volume : Measure ℝ)) =
          decompEmbed (ptShiftedForm_isSymm a) (shiftedDecomp a) φ := by
  rintro ⟨S, hS⟩
  obtain ⟨φ, hlt⟩ := shifted_norm_ratio_unbounded_below ha ‖S‖
  have hbd : (shiftedDecomp a).decompNorm φ ≤ ‖S‖ * ‖φ.1.toLp 2 (volume : Measure ℝ)‖ := by
    rw [← norm_decompEmbed (ptShiftedForm_isSymm a) (shiftedDecomp a) φ, ← hS φ]
    exact S.le_opNorm _
  exact hlt.not_ge hbd

end NonEquivalentNorms

end Papers.arxiv_2411_04247

end
