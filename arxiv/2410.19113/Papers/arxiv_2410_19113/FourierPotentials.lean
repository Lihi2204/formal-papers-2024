module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared C Bronski, Vera Mikyoung Hur, Sarah E
   Simpson, "Bounds on unstable spectrum for dispersive Hamiltonian PDEs", arXiv:2410.19113 (v1),
   https://arxiv.org/abs/2410.19113. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.WienerAlgebra

import TauCeti.Analysis.Fourier.AddCircle

/-!
# Wiener $\ell^1$ vs. $L^\infty$ Potential Bounds, Cosine Harmonics, and Benjamin–Ono Waves

This module develops the periodic Fourier-potential analysis underlying the spectral localization
and traveling-wave applications of Bronski, Hur, and Simpson (`arXiv:2410.19113v1`) on
`AddCircle T` under standard Lean axioms:

1. **Wiener $\ell^1$ vs. $L^\infty$ norm bounds and exact sign equalities**: for every continuous
   potential `f : C(AddCircle T, ℂ)` with `AddCircle.HasAbsSummableFourier`, Fourier inversion
   recovers `f` uniformly from its Fourier coefficients, yielding `‖f‖ ≤ AddCircle.wienerNorm f`
   and exact equality `‖f‖ = AddCircle.wienerNorm f` whenever the Fourier coefficients have fixed
   nonnegative sign, fixed nonpositive sign, or alternating sign up to a unit-modulus phase.
2. **Cosine harmonic potentials**: explicit zero-mean real potentials
   `cosineHarmonicPotential T m a` representing $x \mapsto 2 a \cos(2 \pi m x / T)$ on
   `AddCircle T`, with closed-form Fourier coefficients, zero Haar mean for `m ≠ 0`, and exact
   equality `‖cosineHarmonicPotential T m a‖ = AddCircle.wienerNorm ... = 2 * |a|`.
3. **Benjamin–Ono periodic traveling waves**: the explicit periodic traveling-wave potential
   $Q(x) = A / (1 - B \cos(2 \pi x / T))$ for $c > 0$, $T > 0$, and $2 \pi < c T$, its exact
   two-sided geometric Fourier coefficients obtained via Poisson kernel synthesis in the Wiener
   algebra, its closed-form Wiener and $L^\infty$ norms, and the strict inequality
   $T \|\widehat{Q}\|_1 / (4 \pi) > 1$ explaining the asymptotic overlap of Benjamin–Ono
   Gershgorin disks.

## Main declarations

* `Papers.«arxiv-2410.19113».fourierCoeffLpOne`,
  `Papers.«arxiv-2410.19113».fourierSynthesis_fourierCoeffLpOne`,
  `Papers.«arxiv-2410.19113».norm_le_wienerNorm`,
  `Papers.«arxiv-2410.19113».norm_eq_wienerNorm_of_fourierCoeff_nonneg`,
  `Papers.«arxiv-2410.19113».norm_eq_wienerNorm_of_fourierCoeff_nonpos`,
  `Papers.«arxiv-2410.19113».norm_eq_wienerNorm_of_fourierCoeff_alternating`:
  Fourier inversion in `C(AddCircle T, ℂ)`, supremum vs. Wiener norm inequality, and fixed-sign
  and alternating-sign norm equalities.
* `Papers.«arxiv-2410.19113».cosineHarmonicPotential`,
  `Papers.«arxiv-2410.19113».fourierCoeff_cosineHarmonicPotential`,
  `Papers.«arxiv-2410.19113».integral_cosineHarmonicPotential_eq_zero`,
  `Papers.«arxiv-2410.19113».wienerNorm_cosineHarmonicPotential`,
  `Papers.«arxiv-2410.19113».norm_cosineHarmonicPotential`:
  explicit cosine harmonic potentials $2 a \cos(2 \pi m x / T)$ on `AddCircle T`.
* `Papers.«arxiv-2410.19113».benjaminOnoA`, `Papers.«arxiv-2410.19113».benjaminOnoB`,
  `Papers.«arxiv-2410.19113».benjaminOnoRatio`,
  `Papers.«arxiv-2410.19113».benjaminOnoPotential`,
  `Papers.«arxiv-2410.19113».fourierCoeff_benjaminOnoPotential`,
  `Papers.«arxiv-2410.19113».wienerNorm_benjaminOnoPotential`,
  `Papers.«arxiv-2410.19113».norm_benjaminOnoPotential`,
  `Papers.«arxiv-2410.19113».one_lt_div_one_sub_sqrt_one_sub_sq`,
  `Papers.«arxiv-2410.19113».one_lt_benjaminOno_wienerNorm_div_four_pi`:
  Benjamin–Ono periodic traveling-wave Fourier series, Wiener norm, and disk-overlap ratio bound.

## Source correspondence

* `main.tex`, Section 3.2 Remark (lines 511–540, equation
  `\label{eqn:Ben-Ono Q Norm}`): `benjaminOnoA`, `benjaminOnoB`, `benjaminOnoRatio`,
  `benjaminOnoPotential`, `fourierCoeff_benjaminOnoPotential`,
  `wienerNorm_benjaminOnoPotential`, `one_lt_div_one_sub_sqrt_one_sub_sq`,
  `one_lt_benjaminOno_wienerNorm_div_four_pi`.
* `main.tex`, Section 4 Concluding remarks (lines 670–671):
  `norm_le_wienerNorm`, `norm_eq_wienerNorm_of_fourierCoeff_nonneg`,
  `norm_eq_wienerNorm_of_fourierCoeff_nonpos`, `norm_eq_wienerNorm_of_fourierCoeff_alternating`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal ComplexConjugate

namespace Papers.arxiv_2410_19113

/-! ### Section 1: Wiener $\ell^1$ Norm vs. $L^\infty$ Norm and Sign-Equality Regimes -/

section WienerVsSupNorm

/-- Embed a real-valued continuous periodic potential `Q : C(AddCircle T, ℝ)` into
`C(AddCircle T, ℂ)`. -/
def complexifyPotential {T : ℝ} (Q : C(AddCircle T, ℝ)) : C(AddCircle T, ℂ) :=
  ⟨fun x ↦ (Q x : ℂ), Complex.continuous_ofReal.comp Q.continuous⟩
/-- Definitional equation for `complexifyPotential Q`. -/
theorem complexifyPotential_def {T : ℝ} (Q : C(AddCircle T, ℝ)) :
    complexifyPotential Q = ⟨fun x ↦ (Q x : ℂ), Complex.continuous_ofReal.comp Q.continuous⟩ :=
  (rfl)
/-- Pointwise evaluation of `complexifyPotential Q` casts `Q x` to `ℂ`. -/
@[simp, grind =] theorem complexifyPotential_apply {T : ℝ} (Q : C(AddCircle T, ℝ))
    (x : AddCircle T) : complexifyPotential Q x = (Q x : ℂ) := (rfl)
/-- Underlying function coercion of `complexifyPotential Q`. -/
@[simp] theorem coe_complexifyPotential {T : ℝ} (Q : C(AddCircle T, ℝ)) :
    (complexifyPotential Q : AddCircle T → ℂ) = fun x ↦ (Q x : ℂ) := (rfl)

section PeriodPos
variable {T : ℝ} [hT : Fact (0 < T)]

/-- Complexifying `Q : C(AddCircle T, ℝ)` preserves the uniform $L^\infty$ norm. -/
@[simp] theorem norm_complexifyPotential (Q : C(AddCircle T, ℝ)) :
    ‖complexifyPotential Q‖ = ‖Q‖ :=
  le_antisymm
    ((ContinuousMap.norm_le (complexifyPotential Q) (norm_nonneg Q)).mpr fun x ↦ by
      simpa only [complexifyPotential_apply, Complex.norm_real] using
        ContinuousMap.norm_coe_le_norm Q x)
    ((ContinuousMap.norm_le Q (norm_nonneg (complexifyPotential Q))).mpr fun x ↦ by
      simpa only [complexifyPotential_apply, Complex.norm_real] using
        ContinuousMap.norm_coe_le_norm (complexifyPotential Q) x)

/-- The Wiener norm of any function on `AddCircle T` is nonnegative. -/
theorem wienerNorm_nonneg (f : AddCircle T → ℂ) : 0 ≤ AddCircle.wienerNorm f := by
  rw [AddCircle.wienerNorm_def]; exact tsum_nonneg fun _ ↦ norm_nonneg _

/-- If `f` has an absolutely summable Fourier series on `AddCircle T`, its Fourier coefficient
sequence belongs to `ℓ¹(ℤ, ℂ)`. -/
theorem memℓp_fourierCoeff {f : AddCircle T → ℂ} (hf : AddCircle.HasAbsSummableFourier f) :
    Memℓp (fourierCoeff f) 1 :=
  memℓp_gen <| by simpa using (AddCircle.hasAbsSummableFourier_iff f).mp hf

/-- Package the Fourier coefficient sequence of `f` (`AddCircle.HasAbsSummableFourier f`) as an
element of `DiscreteConvolution.AddLpOneAlgebra ℤ`. -/
def fourierCoeffLpOne {f : AddCircle T → ℂ} (hf : AddCircle.HasAbsSummableFourier f) :
    DiscreteConvolution.AddLpOneAlgebra ℤ :=
  DiscreteConvolution.AddLpOneAlgebra.toConv ⟨fourierCoeff f, memℓp_fourierCoeff hf⟩
/-- Definitional equation for `fourierCoeffLpOne hf`. -/
theorem fourierCoeffLpOne_def {f : AddCircle T → ℂ} (hf : AddCircle.HasAbsSummableFourier f) :
    fourierCoeffLpOne hf =
      DiscreteConvolution.AddLpOneAlgebra.toConv ⟨fourierCoeff f, memℓp_fourierCoeff hf⟩ := (rfl)
/-- The `k`-th coordinate of `fourierCoeffLpOne hf` is `fourierCoeff f k`. -/
@[simp, grind =] theorem ofConv_fourierCoeffLpOne_apply {f : AddCircle T → ℂ}
    (hf : AddCircle.HasAbsSummableFourier f) (k : ℤ) :
    (fourierCoeffLpOne hf).ofConv k = fourierCoeff f k := (rfl)
/-- The `ℓ¹` norm of `fourierCoeffLpOne hf` equals `AddCircle.wienerNorm f`. -/
@[simp] theorem norm_fourierCoeffLpOne {f : AddCircle T → ℂ}
    (hf : AddCircle.HasAbsSummableFourier f) :
    ‖fourierCoeffLpOne hf‖ = AddCircle.wienerNorm f := by
  rw [← DiscreteConvolution.AddLpOneAlgebra.tsum_norm_ofConv, AddCircle.wienerNorm_def]; simp

/-- **Continuous Fourier inversion in the Wiener algebra.** Every continuous function
`f : C(AddCircle T, ℂ)` with an absolutely summable Fourier series coincides with the Fourier
synthesis of its Fourier coefficient sequence. -/
theorem fourierSynthesis_fourierCoeffLpOne {f : C(AddCircle T, ℂ)}
    (hf : AddCircle.HasAbsSummableFourier (f : AddCircle T → ℂ)) :
    AddCircle.fourierSynthesis T (fourierCoeffLpOne hf) = f := by
  rw [← sub_eq_zero]
  refine ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero _ fun k ↦ ?_
  have h1 : Integrable (AddCircle.fourierSynthesis T (fourierCoeffLpOne hf))
      AddCircle.haarAddCircle :=
    (AddCircle.fourierSynthesis T (fourierCoeffLpOne hf)).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable f AddCircle.haarAddCircle :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : (⇑(AddCircle.fourierSynthesis T (fourierCoeffLpOne hf) - f) : AddCircle T → ℂ) =
      ⇑(AddCircle.fourierSynthesis T (fourierCoeffLpOne hf)) + -⇑f := by
    ext x; exact sub_eq_add_neg _ _
  rw [hsub, congrFun (fourierCoeff.add h1 h2.neg) k, Pi.add_apply,
    AddCircle.fourierCoeff_fourierSynthesis, ofConv_fourierCoeffLpOne_apply]
  have hneg : fourierCoeff (-⇑f) k = -fourierCoeff (⇑f) k := by
    simpa using fourierCoeff.const_smul (⇑f) (-1 : ℂ) k
  rw [hneg, add_neg_cancel]

/-- Unbundled form of continuous Fourier inversion on `C(AddCircle T, ℂ)`. -/
theorem eq_fourierSynthesis_fourierCoeff {f : C(AddCircle T, ℂ)}
    (hf : AddCircle.HasAbsSummableFourier (f : AddCircle T → ℂ)) :
    f = AddCircle.fourierSynthesis T (DiscreteConvolution.AddLpOneAlgebra.toConv
      ⟨fourierCoeff (f : AddCircle T → ℂ), memℓp_fourierCoeff hf⟩) := by
  rw [← fourierCoeffLpOne_def hf, fourierSynthesis_fourierCoeffLpOne hf]

/-- Pointwise unconditional Fourier series representation of `f : C(AddCircle T, ℂ)`. -/
theorem hasSum_fourierCoeff_mul_fourier {f : C(AddCircle T, ℂ)}
    (hf : AddCircle.HasAbsSummableFourier (f : AddCircle T → ℂ)) (x : AddCircle T) :
    HasSum (fun k : ℤ ↦ fourierCoeff (f : AddCircle T → ℂ) k * fourier k x) (f x) := by
  simpa only [ofConv_fourierCoeffLpOne_apply, fourierSynthesis_fourierCoeffLpOne hf] using
    AddCircle.hasSum_fourierSynthesis_apply (T := T) (fourierCoeffLpOne hf) x

/-- Pointwise `tsum` Fourier inversion formula for `f : C(AddCircle T, ℂ)`. -/
theorem tsum_fourierCoeff_mul_fourier {f : C(AddCircle T, ℂ)}
    (hf : AddCircle.HasAbsSummableFourier (f : AddCircle T → ℂ)) (x : AddCircle T) :
    (∑' k : ℤ, fourierCoeff (f : AddCircle T → ℂ) k * fourier k x) = f x :=
  (hasSum_fourierCoeff_mul_fourier hf x).tsum_eq

/-- **Supremum norm vs. Wiener norm bound (`‖f‖ ≤ ‖f̂‖₁`).** -/
theorem norm_le_wienerNorm {f : C(AddCircle T, ℂ)}
    (hf : AddCircle.HasAbsSummableFourier (f : AddCircle T → ℂ)) :
    ‖f‖ ≤ AddCircle.wienerNorm (f : AddCircle T → ℂ) :=
  calc
    ‖f‖ = ‖AddCircle.fourierSynthesis T (fourierCoeffLpOne hf)‖ := by
      rw [fourierSynthesis_fourierCoeffLpOne hf]
    _ ≤ ‖fourierCoeffLpOne hf‖ := AddCircle.norm_fourierSynthesis_le (fourierCoeffLpOne hf)
    _ = AddCircle.wienerNorm (f : AddCircle T → ℂ) := norm_fourierCoeffLpOne hf

/-- Pointwise bound `‖f x‖ ≤ AddCircle.wienerNorm f` under `AddCircle.HasAbsSummableFourier`. -/
theorem norm_apply_le_wienerNorm {f : C(AddCircle T, ℂ)}
    (hf : AddCircle.HasAbsSummableFourier (f : AddCircle T → ℂ)) (x : AddCircle T) :
    ‖f x‖ ≤ AddCircle.wienerNorm (f : AddCircle T → ℂ) :=
  (ContinuousMap.norm_coe_le_norm f x).trans (norm_le_wienerNorm hf)

/-- Real-valued potential version of `norm_le_wienerNorm`: `‖Q‖ ≤ AddCircle.wienerNorm Q`. -/
theorem norm_real_le_wienerNorm {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (fun x : AddCircle T ↦ (Q x : ℂ))) :
    ‖Q‖ ≤ AddCircle.wienerNorm (fun x : AddCircle T ↦ (Q x : ℂ)) := by
  rw [← norm_complexifyPotential Q]; exact norm_le_wienerNorm hQ

/-- Real-valued pointwise bound `|Q x| ≤ AddCircle.wienerNorm Q`. -/
theorem abs_apply_le_wienerNorm {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (fun x : AddCircle T ↦ (Q x : ℂ))) (x : AddCircle T) :
    |Q x| ≤ AddCircle.wienerNorm (fun x : AddCircle T ↦ (Q x : ℂ)) := by
  simpa only [Real.norm_eq_abs] using
    (ContinuousMap.norm_coe_le_norm Q x).trans (norm_real_le_wienerNorm hQ)

private theorem eq_ofReal_norm_of_im_eq_zero_of_re_nonneg {z : ℂ}
    (him : z.im = 0) (hre : 0 ≤ z.re) : z = (‖z‖ : ℂ) := by
  have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  have hnorm : ‖z‖ = z.re := by conv_lhs => rw [hz]; rw [Complex.norm_real, Real.norm_of_nonneg hre]
  rwa [hnorm]

private theorem eq_neg_ofReal_norm_of_im_eq_zero_of_re_nonpos {z : ℂ}
    (him : z.im = 0) (hre : z.re ≤ 0) : z = -(‖z‖ : ℂ) := by
  have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  have hnorm : ‖z‖ = -z.re := by
    conv_lhs => rw [hz]; rw [Complex.norm_real, Real.norm_of_nonpos hre]
  rwa [hnorm, Complex.ofReal_neg, neg_neg]

/-- If every Fourier coefficient of `f : C(AddCircle T, ℂ)` is real and nonnegative, then `f 0`
equals `AddCircle.wienerNorm f`. -/
theorem eval_zero_eq_wienerNorm_of_fourierCoeff_nonneg {f : C(AddCircle T, ℂ)}
    (hf : AddCircle.HasAbsSummableFourier (f : AddCircle T → ℂ))
    (hsign : ∀ k : ℤ, (fourierCoeff (f : AddCircle T → ℂ) k).im = 0 ∧
      0 ≤ (fourierCoeff (f : AddCircle T → ℂ) k).re) :
    f 0 = (AddCircle.wienerNorm (f : AddCircle T → ℂ) : ℂ) := by
  rw [← tsum_fourierCoeff_mul_fourier hf 0, AddCircle.wienerNorm_def, Complex.ofReal_tsum]
  exact tsum_congr fun k ↦ by
    rw [fourier_eval_zero, mul_one]
    exact eq_ofReal_norm_of_im_eq_zero_of_re_nonneg (hsign k).1 (hsign k).2

/-- **Exact $L^\infty = \ell^1$ norm equality for nonnegative Fourier coefficients.** -/
theorem norm_eq_wienerNorm_of_fourierCoeff_nonneg {f : C(AddCircle T, ℂ)}
    (hf : AddCircle.HasAbsSummableFourier (f : AddCircle T → ℂ))
    (hsign : ∀ k : ℤ, (fourierCoeff (f : AddCircle T → ℂ) k).im = 0 ∧
      0 ≤ (fourierCoeff (f : AddCircle T → ℂ) k).re) :
    ‖f‖ = AddCircle.wienerNorm (f : AddCircle T → ℂ) := by
  refine le_antisymm (norm_le_wienerNorm hf) ?_
  have h0 : ‖f 0‖ = AddCircle.wienerNorm (f : AddCircle T → ℂ) := by
    rw [eval_zero_eq_wienerNorm_of_fourierCoeff_nonneg hf hsign, Complex.norm_real,
      Real.norm_of_nonneg (wienerNorm_nonneg _)]
  exact h0 ▸ ContinuousMap.norm_coe_le_norm f 0

/-- If every Fourier coefficient of `f : C(AddCircle T, ℂ)` is real and nonpositive, then `f 0`
equals `-AddCircle.wienerNorm f`. -/
theorem eval_zero_eq_neg_wienerNorm_of_fourierCoeff_nonpos {f : C(AddCircle T, ℂ)}
    (hf : AddCircle.HasAbsSummableFourier (f : AddCircle T → ℂ))
    (hsign : ∀ k : ℤ, (fourierCoeff (f : AddCircle T → ℂ) k).im = 0 ∧
      (fourierCoeff (f : AddCircle T → ℂ) k).re ≤ 0) :
    f 0 = -(AddCircle.wienerNorm (f : AddCircle T → ℂ) : ℂ) := by
  rw [← tsum_fourierCoeff_mul_fourier hf 0, AddCircle.wienerNorm_def, Complex.ofReal_tsum,
    ← tsum_neg]
  exact tsum_congr fun k ↦ by
    rw [fourier_eval_zero, mul_one]
    exact eq_neg_ofReal_norm_of_im_eq_zero_of_re_nonpos (hsign k).1 (hsign k).2

/-- **Exact $L^\infty = \ell^1$ norm equality for nonpositive Fourier coefficients.** -/
theorem norm_eq_wienerNorm_of_fourierCoeff_nonpos {f : C(AddCircle T, ℂ)}
    (hf : AddCircle.HasAbsSummableFourier (f : AddCircle T → ℂ))
    (hsign : ∀ k : ℤ, (fourierCoeff (f : AddCircle T → ℂ) k).im = 0 ∧
      (fourierCoeff (f : AddCircle T → ℂ) k).re ≤ 0) :
    ‖f‖ = AddCircle.wienerNorm (f : AddCircle T → ℂ) := by
  refine le_antisymm (norm_le_wienerNorm hf) ?_
  have h0 : ‖f 0‖ = AddCircle.wienerNorm (f : AddCircle T → ℂ) := by
    rw [eval_zero_eq_neg_wienerNorm_of_fourierCoeff_nonpos hf hsign, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (wienerNorm_nonneg _)]
  exact h0 ▸ ContinuousMap.norm_coe_le_norm f 0

end PeriodPos

/-- At the half-period point `(T / 2 : ℝ)` (`T ≠ 0`), `fourier k (T / 2) = (-1 : ℂ) ^ k`. -/
theorem fourier_half_period {T : ℝ} (hT : T ≠ 0) (k : ℤ) :
    fourier k ((T / 2 : ℝ) : AddCircle T) = (-1 : ℂ) ^ k := by
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  rw [fourier_coe_apply]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((T / 2 : ℝ) : ℂ) / (T : ℂ) =
      (k : ℂ) * (Real.pi * Complex.I) := by push_cast; field_simp
  rw [hexp, Complex.exp_int_mul, Complex.exp_pi_mul_I]

section AlternatingSign
variable {T : ℝ} [hT : Fact (0 < T)]

/-- Evaluating `f : C(AddCircle T, ℂ)` at the half-period `(T / 2 : ℝ)` when
`fourierCoeff f k = s * (-1) ^ k * ‖fourierCoeff f k‖` yields `s * AddCircle.wienerNorm f`. -/
theorem eval_half_period_eq_mul_wienerNorm {f : C(AddCircle T, ℂ)}
    (hf : AddCircle.HasAbsSummableFourier (f : AddCircle T → ℂ)) (s : ℂ)
    (hsign : ∀ k : ℤ, fourierCoeff (f : AddCircle T → ℂ) k =
      s * (-1 : ℂ) ^ k * (‖fourierCoeff (f : AddCircle T → ℂ) k‖ : ℂ)) :
    f ((T / 2 : ℝ) : AddCircle T) = s * (AddCircle.wienerNorm (f : AddCircle T → ℂ) : ℂ) := by
  rw [← tsum_fourierCoeff_mul_fourier hf ((T / 2 : ℝ) : AddCircle T), AddCircle.wienerNorm_def,
    Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  conv_lhs => rw [hsign k]
  rw [fourier_half_period hT.out.ne' k]
  have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_zpow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_zpow]
  calc
    s * (-1 : ℂ) ^ k * (‖fourierCoeff (f : AddCircle T → ℂ) k‖ : ℂ) * (-1 : ℂ) ^ k
        = s * (((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (‖fourierCoeff (f : AddCircle T → ℂ) k‖ : ℂ)) := by
          ring
    _ = s * (‖fourierCoeff (f : AddCircle T → ℂ) k‖ : ℂ) := by rw [hsq, one_mul]

/-- **Exact $L^\infty = \ell^1$ norm equality for alternating-sign Fourier coefficients.** If
there exists a unit-modulus phase `s : ℂ` (`‖s‖ = 1`, e.g. `s = 1` or `s = -1`) such that
`fourierCoeff f k = s * (-1) ^ k * ‖fourierCoeff f k‖` for every `k : ℤ`, then
`‖f‖ = AddCircle.wienerNorm f`, achieved at the half-period `(T / 2 : ℝ)`. -/
theorem norm_eq_wienerNorm_of_fourierCoeff_alternating {f : C(AddCircle T, ℂ)}
    (hf : AddCircle.HasAbsSummableFourier (f : AddCircle T → ℂ))
    (halt : ∃ s : ℂ, ‖s‖ = 1 ∧ ∀ k : ℤ, fourierCoeff (f : AddCircle T → ℂ) k =
      s * (-1 : ℂ) ^ k * (‖fourierCoeff (f : AddCircle T → ℂ) k‖ : ℂ)) :
    ‖f‖ = AddCircle.wienerNorm (f : AddCircle T → ℂ) := by
  obtain ⟨s, hs, hsign⟩ := halt
  refine le_antisymm (norm_le_wienerNorm hf) ?_
  have hhalf : ‖f ((T / 2 : ℝ) : AddCircle T)‖ = AddCircle.wienerNorm (f : AddCircle T → ℂ) := by
    rw [eval_half_period_eq_mul_wienerNorm hf s hsign, norm_mul, hs, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (wienerNorm_nonneg _)]
  exact hhalf ▸ ContinuousMap.norm_coe_le_norm f ((T / 2 : ℝ) : AddCircle T)

/-- Real-potential specialization of `norm_eq_wienerNorm_of_fourierCoeff_nonneg`. -/
theorem norm_real_eq_wienerNorm_of_fourierCoeff_nonneg {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (fun x : AddCircle T ↦ (Q x : ℂ)))
    (hsign : ∀ k : ℤ, (fourierCoeff (fun x : AddCircle T ↦ (Q x : ℂ)) k).im = 0 ∧
      0 ≤ (fourierCoeff (fun x : AddCircle T ↦ (Q x : ℂ)) k).re) :
    ‖Q‖ = AddCircle.wienerNorm (fun x : AddCircle T ↦ (Q x : ℂ)) := by
  rw [← norm_complexifyPotential Q]; exact norm_eq_wienerNorm_of_fourierCoeff_nonneg hQ hsign

/-- Real-potential specialization of `norm_eq_wienerNorm_of_fourierCoeff_nonpos`. -/
theorem norm_real_eq_wienerNorm_of_fourierCoeff_nonpos {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (fun x : AddCircle T ↦ (Q x : ℂ)))
    (hsign : ∀ k : ℤ, (fourierCoeff (fun x : AddCircle T ↦ (Q x : ℂ)) k).im = 0 ∧
      (fourierCoeff (fun x : AddCircle T ↦ (Q x : ℂ)) k).re ≤ 0) :
    ‖Q‖ = AddCircle.wienerNorm (fun x : AddCircle T ↦ (Q x : ℂ)) := by
  rw [← norm_complexifyPotential Q]; exact norm_eq_wienerNorm_of_fourierCoeff_nonpos hQ hsign

/-- Real-potential specialization of `norm_eq_wienerNorm_of_fourierCoeff_alternating`. -/
theorem norm_real_eq_wienerNorm_of_fourierCoeff_alternating {Q : C(AddCircle T, ℝ)}
    (hQ : AddCircle.HasAbsSummableFourier (fun x : AddCircle T ↦ (Q x : ℂ)))
    (halt : ∃ s : ℂ, ‖s‖ = 1 ∧ ∀ k : ℤ, fourierCoeff (fun x : AddCircle T ↦ (Q x : ℂ)) k =
      s * (-1 : ℂ) ^ k * (‖fourierCoeff (fun x : AddCircle T ↦ (Q x : ℂ)) k‖ : ℂ)) :
    ‖Q‖ = AddCircle.wienerNorm (fun x : AddCircle T ↦ (Q x : ℂ)) := by
  rw [← norm_complexifyPotential Q]; exact norm_eq_wienerNorm_of_fourierCoeff_alternating hQ halt

end AlternatingSign
end WienerVsSupNorm

/-! ### Section 2: Explicit Cosine Harmonic Potentials on `AddCircle T` -/

section CosineHarmonicPotential

/-- The real cosine harmonic potential $x \mapsto 2 a \cos(2 \pi m x / T)$ on `AddCircle T`,
defined globally for all `T : ℝ`, `m : ℤ`, and `a : ℝ` via `fourier m + fourier (-m)`. -/
def cosineHarmonicPotential (T : ℝ) (m : ℤ) (a : ℝ) : C(AddCircle T, ℝ) where
  toFun x := a * (fourier (T := T) m x + fourier (T := T) (-m) x).re
  continuous_toFun :=
    continuous_const.mul <| Complex.continuous_re.comp <|
      (fourier (T := T) m).continuous.add (fourier (T := T) (-m)).continuous
/-- Definitional equation for `cosineHarmonicPotential T m a`. -/
theorem cosineHarmonicPotential_def (T : ℝ) (m : ℤ) (a : ℝ) :
    cosineHarmonicPotential T m a =
      ⟨fun x ↦ a * (fourier (T := T) m x + fourier (T := T) (-m) x).re,
        continuous_const.mul <| Complex.continuous_re.comp <|
          (fourier (T := T) m).continuous.add (fourier (T := T) (-m)).continuous⟩ := (rfl)
/-- Evaluation of `cosineHarmonicPotential T m a` at an abstract circle point `x : AddCircle T`. -/
theorem cosineHarmonicPotential_apply (T : ℝ) (m : ℤ) (a : ℝ) (x : AddCircle T) :
    cosineHarmonicPotential T m a x = a * (fourier (T := T) m x + fourier (T := T) (-m) x).re :=
  (rfl)

/-- On real representatives `x : ℝ`, `cosineHarmonicPotential T m a (x : AddCircle T)` evaluates to
`2 * a * Real.cos (2 * Real.pi * m * x / T)`. -/
@[simp, grind =] theorem cosineHarmonicPotential_coe_apply (T : ℝ) (m : ℤ) (a : ℝ) (x : ℝ) :
    cosineHarmonicPotential T m a (x : AddCircle T) =
      2 * a * Real.cos (2 * Real.pi * m * x / T) := by
  rw [cosineHarmonicPotential_apply, fourier_coe_apply, fourier_coe_apply]
  set θ : ℝ := 2 * Real.pi * m * x / T
  have hpos : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ) / (T : ℂ) =
      (θ : ℂ) * Complex.I := by simp only [θ]; push_cast; ring
  have hneg : 2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) / (T : ℂ) =
      ((-θ : ℝ) : ℂ) * Complex.I := by simp only [θ]; push_cast; ring
  rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, Real.cos_neg]
  ring

/-- At `0 : AddCircle T`, `cosineHarmonicPotential T m a 0 = 2 * a`. -/
@[simp] theorem cosineHarmonicPotential_eval_zero (T : ℝ) (m : ℤ) (a : ℝ) :
    cosineHarmonicPotential T m a 0 = 2 * a := by
  rw [cosineHarmonicPotential_apply, fourier_eval_zero, fourier_eval_zero]; norm_num; ring

/-- At the half-period `(T / 2 : ℝ)` (`T ≠ 0`), `cosineHarmonicPotential T m a` evaluates to
`2 * a * (-1) ^ m`. -/
theorem cosineHarmonicPotential_eval_half_period {T : ℝ} (hT : T ≠ 0) (m : ℤ) (a : ℝ) :
    cosineHarmonicPotential T m a ((T / 2 : ℝ) : AddCircle T) = 2 * a * (-1 : ℝ) ^ m := by
  rw [cosineHarmonicPotential_apply, fourier_half_period hT m, fourier_half_period hT (-m)]
  have hinv : (-1 : ℂ) ^ (-m) = (-1 : ℂ) ^ m := by
    rw [zpow_neg]; refine inv_eq_of_mul_eq_one_right ?_
    rw [← mul_zpow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_zpow]
  have hcast : (-1 : ℂ) ^ m = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by simp
  rw [hinv, hcast, ← two_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- Symmetry of `cosineHarmonicPotential` under negating the harmonic index `m`. -/
@[simp] theorem cosineHarmonicPotential_neg_freq (T : ℝ) (m : ℤ) (a : ℝ) :
    cosineHarmonicPotential T (-m) a = cosineHarmonicPotential T m a := by
  ext x; simp only [cosineHarmonicPotential_apply, neg_neg, add_comm]

/-- With zero amplitude `a = 0`, `cosineHarmonicPotential T m 0 = 0`. -/
@[simp] theorem cosineHarmonicPotential_zero_amp (T : ℝ) (m : ℤ) :
    cosineHarmonicPotential T m 0 = 0 := by ext x; simp [cosineHarmonicPotential_apply]

/-- Linearity of `cosineHarmonicPotential` in the amplitude `a` (addition). -/
theorem cosineHarmonicPotential_add_amp (T : ℝ) (m : ℤ) (a b : ℝ) :
    cosineHarmonicPotential T m (a + b) =
      cosineHarmonicPotential T m a + cosineHarmonicPotential T m b := by
  ext x; simp only [ContinuousMap.add_apply, cosineHarmonicPotential_apply, add_mul]

/-- Linearity of `cosineHarmonicPotential` in the amplitude `a` (scalar multiplication). -/
theorem cosineHarmonicPotential_smul_amp (T : ℝ) (m : ℤ) (r a : ℝ) :
    cosineHarmonicPotential T m (r * a) = r • cosineHarmonicPotential T m a := by
  ext x; simp only [ContinuousMap.smul_apply, smul_eq_mul, cosineHarmonicPotential_apply, mul_assoc]

/-- Casting `cosineHarmonicPotential T m a x` to `ℂ` yields
`(a : ℂ) * (fourier m x + fourier (-m) x)`. -/
theorem ofReal_cosineHarmonicPotential_apply (T : ℝ) (m : ℤ) (a : ℝ) (x : AddCircle T) :
    (cosineHarmonicPotential T m a x : ℂ) =
      (a : ℂ) * (fourier (T := T) m x + fourier (T := T) (-m) x) := by
  rw [cosineHarmonicPotential_apply, Complex.ofReal_mul]; congr 1
  rw [@fourier_neg T m x]; exact Complex.ext (by simp) (by simp)

/-- Pointwise bound `|cosineHarmonicPotential T m a x| ≤ 2 * |a|` for every `T : ℝ`. -/
theorem abs_cosineHarmonicPotential_apply_le (T : ℝ) (m : ℤ) (a : ℝ) (x : AddCircle T) :
    |cosineHarmonicPotential T m a x| ≤ 2 * |a| := by
  have h1 : ‖fourier (T := T) m x‖ = 1 := by rw [fourier_apply]; exact Circle.norm_coe _
  have h2 : ‖fourier (T := T) (-m) x‖ = 1 := by rw [fourier_apply]; exact Circle.norm_coe _
  have hre : |(fourier (T := T) m x + fourier (T := T) (-m) x).re| ≤ 2 :=
    (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (by linarith))
  rw [cosineHarmonicPotential_apply, abs_mul, mul_comm 2 |a|]
  exact mul_le_mul_of_nonneg_left hre (abs_nonneg a)

section CosineFourier
variable {T : ℝ} [hT : Fact (0 < T)]

/-- **Exact $L^\infty$ norm of `cosineHarmonicPotential T m a`.** -/
@[simp] theorem norm_cosineHarmonicPotential (m : ℤ) (a : ℝ) :
    ‖cosineHarmonicPotential T m a‖ = 2 * |a| := by
  refine le_antisymm
    ((ContinuousMap.norm_le (cosineHarmonicPotential T m a) (by positivity)).mpr fun x ↦ ?_) ?_
  · simpa only [Real.norm_eq_abs] using abs_cosineHarmonicPotential_apply_le T m a x
  · have h0 : ‖cosineHarmonicPotential T m a 0‖ = 2 * |a| := by
      rw [cosineHarmonicPotential_eval_zero, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact h0 ▸ ContinuousMap.norm_coe_le_norm (cosineHarmonicPotential T m a) 0

/-- Complexification of `cosineHarmonicPotential T m a` as the Fourier synthesis of two symmetric
point masses at `m` and `-m`. -/
theorem complexify_cosineHarmonicPotential_eq_fourierSynthesis (m : ℤ) (a : ℝ) :
    complexifyPotential (cosineHarmonicPotential T m a) =
      AddCircle.fourierSynthesis T (DiscreteConvolution.AddLpOneAlgebra.single m (a : ℂ) +
        DiscreteConvolution.AddLpOneAlgebra.single (-m) (a : ℂ)) := by
  rw [AddCircle.fourierSynthesis_add, AddCircle.fourierSynthesis_single,
    AddCircle.fourierSynthesis_single]
  ext x
  simp only [complexifyPotential_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul, ofReal_cosineHarmonicPotential_apply, mul_add]

/-- Exact Fourier coefficients of `cosineHarmonicPotential T m a` for arbitrary `m : ℤ`. -/
theorem fourierCoeff_cosineHarmonicPotential_general (m : ℤ) (a : ℝ) (k : ℤ) :
    fourierCoeff (fun x : AddCircle T ↦ (cosineHarmonicPotential T m a x : ℂ)) k =
      (if k = m then (a : ℂ) else 0) + (if k = -m then (a : ℂ) else 0) := by
  change fourierCoeff (complexifyPotential (cosineHarmonicPotential T m a) : AddCircle T → ℂ) k = _
  rw [complexify_cosineHarmonicPotential_eq_fourierSynthesis m a,
    AddCircle.fourierCoeff_fourierSynthesis, DiscreteConvolution.AddLpOneAlgebra.ofConv_add_apply]
  congr 1
  · by_cases hkm : k = m
    · subst hkm; simp
    · rw [DiscreteConvolution.AddLpOneAlgebra.ofConv_single_of_ne (a : ℂ) hkm, ite_eq_right hkm]
  · by_cases hkm : k = -m
    · subst hkm; simp
    · rw [DiscreteConvolution.AddLpOneAlgebra.ofConv_single_of_ne (a : ℂ) hkm, ite_eq_right hkm]

/-- **Exact Fourier coefficients of `cosineHarmonicPotential T m a` (`m ≠ 0`).** -/
theorem fourierCoeff_cosineHarmonicPotential {m : ℤ} (hm : m ≠ 0) (a : ℝ) (k : ℤ) :
    fourierCoeff (fun x : AddCircle T ↦ (cosineHarmonicPotential T m a x : ℂ)) k =
      if k = m ∨ k = -m then (a : ℂ) else 0 := by
  rw [fourierCoeff_cosineHarmonicPotential_general]
  by_cases h1 : k = m
  · rw [ite_eq_left h1, ite_eq_right (by omega : k ≠ -m), add_zero, ite_eq_left (Or.inl h1)]
  · by_cases h2 : k = -m
    · rw [ite_eq_right h1, ite_eq_left h2, zero_add, ite_eq_left (Or.inr h2)]
    · rw [ite_eq_right h1, ite_eq_right h2, add_zero, ite_eq_right (not_or.mpr ⟨h1, h2⟩)]

/-- At `k = m` (`m ≠ 0`), the `m`-th Fourier coefficient of `cosineHarmonicPotential T m a` is `a`.
-/
@[simp] theorem fourierCoeff_cosineHarmonicPotential_self {m : ℤ} (hm : m ≠ 0) (a : ℝ) :
    fourierCoeff (fun x : AddCircle T ↦ (cosineHarmonicPotential T m a x : ℂ)) m = (a : ℂ) := by
  rw [fourierCoeff_cosineHarmonicPotential hm, ite_eq_left (Or.inl rfl)]

/-- At `k = -m` (`m ≠ 0`), the `(-m)`-th Fourier coefficient of `cosineHarmonicPotential T m a` is
`a`. -/
@[simp] theorem fourierCoeff_cosineHarmonicPotential_neg {m : ℤ} (hm : m ≠ 0) (a : ℝ) :
    fourierCoeff (fun x : AddCircle T ↦ (cosineHarmonicPotential T m a x : ℂ)) (-m) = (a : ℂ) := by
  rw [fourierCoeff_cosineHarmonicPotential hm, ite_eq_left (Or.inr rfl)]

/-- For `m ≠ 0`, the zero-mode Fourier coefficient of `cosineHarmonicPotential T m a` vanishes. -/
@[simp] theorem fourierCoeff_cosineHarmonicPotential_zero {m : ℤ} (hm : m ≠ 0) (a : ℝ) :
    fourierCoeff (fun x : AddCircle T ↦ (cosineHarmonicPotential T m a x : ℂ)) 0 = 0 := by
  rw [fourierCoeff_cosineHarmonicPotential hm]
  exact ite_eq_right (by omega : ¬ ((0 : ℤ) = m ∨ (0 : ℤ) = -m))

/-- **Zero mean of `cosineHarmonicPotential T m a` (`m ≠ 0`).** -/
@[simp] theorem integral_cosineHarmonicPotential_eq_zero {m : ℤ} (hm : m ≠ 0) (a : ℝ) :
    (∫ x : AddCircle T, cosineHarmonicPotential T m a x ∂AddCircle.haarAddCircle) = 0 := by
  have h0 := fourierCoeff_cosineHarmonicPotential_zero (T := T) hm a
  rw [fourierCoeff] at h0; simp only [neg_zero, fourier_zero, one_smul] at h0
  exact Complex.ofReal_eq_zero.mp (integral_complex_ofReal.symm.trans h0)

/-- `cosineHarmonicPotential T m a` has an absolutely summable Fourier series on `AddCircle T`. -/
theorem hasAbsSummableFourier_cosineHarmonicPotential (m : ℤ) (a : ℝ) :
    AddCircle.HasAbsSummableFourier
      (fun x : AddCircle T ↦ (cosineHarmonicPotential T m a x : ℂ)) := by
  change AddCircle.HasAbsSummableFourier
    (complexifyPotential (cosineHarmonicPotential T m a) : AddCircle T → ℂ)
  rw [complexify_cosineHarmonicPotential_eq_fourierSynthesis m a]
  exact AddCircle.hasAbsSummableFourier_fourierSynthesis _

/-- **Exact Wiener norm of `cosineHarmonicPotential T m a` (`m ≠ 0`).** -/
@[simp] theorem wienerNorm_cosineHarmonicPotential {m : ℤ} (hm : m ≠ 0) (a : ℝ) :
    AddCircle.wienerNorm (fun x : AddCircle T ↦ (cosineHarmonicPotential T m a x : ℂ)) =
      2 * |a| := by
  rw [AddCircle.wienerNorm_def]
  have hs : Summable fun k : ℤ ↦
      ‖fourierCoeff (fun x : AddCircle T ↦ (cosineHarmonicPotential T m a x : ℂ)) k‖ :=
    (AddCircle.hasAbsSummableFourier_iff _).mp (hasAbsSummableFourier_cosineHarmonicPotential m a)
  rw [hs.tsum_eq_add_tsum_ite m, fourierCoeff_cosineHarmonicPotential_self hm, tsum_eq_single (-m)]
  · rw [ite_eq_right (by omega : -m ≠ m), fourierCoeff_cosineHarmonicPotential_neg hm,
      Complex.norm_real, Real.norm_eq_abs, two_mul]
  · intro k hk
    by_cases hkm : k = m
    · rw [ite_eq_left hkm]
    · rw [ite_eq_right hkm, fourierCoeff_cosineHarmonicPotential hm,
        ite_eq_right (not_or.mpr ⟨hkm, hk⟩), norm_zero]

/-- Exact $L^\infty = \ell^1$ equality for `cosineHarmonicPotential T m a` (`m ≠ 0`). -/
theorem norm_eq_wienerNorm_cosineHarmonicPotential {m : ℤ} (hm : m ≠ 0) (a : ℝ) :
    ‖cosineHarmonicPotential T m a‖ =
      AddCircle.wienerNorm (fun x : AddCircle T ↦ (cosineHarmonicPotential T m a x : ℂ)) := by
  rw [norm_cosineHarmonicPotential, wienerNorm_cosineHarmonicPotential hm]

end CosineFourier
end CosineHarmonicPotential

/-! ### Section 3: Benjamin–Ono Periodic Traveling Wave Fourier Series and Ratio Inequality -/

section BenjaminOno

/-- Numerator amplitude $A = \frac{8 \pi^2}{c T^2}$ of the Benjamin–Ono periodic traveling wave. -/
def benjaminOnoA (c T : ℝ) : ℝ := 8 * Real.pi ^ 2 / (c * T ^ 2)
/-- Definitional equation for `benjaminOnoA c T`. -/
theorem benjaminOnoA_def (c T : ℝ) : benjaminOnoA c T = 8 * Real.pi ^ 2 / (c * T ^ 2) := (rfl)

/-- Modulus parameter $B = \sqrt{1 - \frac{4 \pi^2}{T^2 c^2}}$ of the Benjamin–Ono periodic wave. -/
def benjaminOnoB (c T : ℝ) : ℝ := Real.sqrt (1 - 4 * Real.pi ^ 2 / (T ^ 2 * c ^ 2))
/-- Definitional equation for `benjaminOnoB c T`. -/
theorem benjaminOnoB_def (c T : ℝ) :
    benjaminOnoB c T = Real.sqrt (1 - 4 * Real.pi ^ 2 / (T ^ 2 * c ^ 2)) := (rfl)

/-- Geometric decay ratio $r = \frac{1 - \sqrt{1 - B^2}}{B}$ of the Benjamin–Ono Fourier series. -/
def benjaminOnoRatio (c T : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - benjaminOnoB c T ^ 2)) / benjaminOnoB c T
/-- Definitional equation for `benjaminOnoRatio c T`. -/
theorem benjaminOnoRatio_def (c T : ℝ) :
    benjaminOnoRatio c T = (1 - Real.sqrt (1 - benjaminOnoB c T ^ 2)) / benjaminOnoB c T := (rfl)

/-- For `c > 0` and `T > 0`, `benjaminOnoA c T > 0`. -/
theorem benjaminOnoA_pos {c T : ℝ} (hc : 0 < c) (hT : 0 < T) : 0 < benjaminOnoA c T := by
  rw [benjaminOnoA_def]; positivity

private theorem four_pi_sq_div_lt_one {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hcT : 2 * Real.pi < c * T) :
    4 * Real.pi ^ 2 / (T ^ 2 * c ^ 2) < 1 := by
  have hsq := pow_lt_pow_left₀ hcT (by positivity) two_ne_zero
  rw [div_lt_one (by positivity : 0 < T ^ 2 * c ^ 2)]; nlinarith

/-- For `c > 0`, `T > 0`, and `2 * π < c * T`, `0 < benjaminOnoB c T`. -/
theorem benjaminOnoB_pos {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (hcT : 2 * Real.pi < c * T) :
    0 < benjaminOnoB c T := by
  rw [benjaminOnoB_def]
  exact Real.sqrt_pos_of_pos (sub_pos.mpr (four_pi_sq_div_lt_one hc hT hcT))

/-- For `c > 0`, `T > 0`, and `2 * π < c * T`, `B ^ 2 = 1 - 4 * π ^ 2 / (T ^ 2 * c ^ 2)`. -/
theorem benjaminOnoB_sq {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (hcT : 2 * Real.pi < c * T) :
    benjaminOnoB c T ^ 2 = 1 - 4 * Real.pi ^ 2 / (T ^ 2 * c ^ 2) := by
  rw [benjaminOnoB_def]
  exact Real.sq_sqrt (sub_nonneg.mpr (four_pi_sq_div_lt_one hc hT hcT).le)

/-- For `c > 0`, `T > 0`, and `2 * π < c * T`, `benjaminOnoB c T < 1`. -/
theorem benjaminOnoB_lt_one {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (hcT : 2 * Real.pi < c * T) :
    benjaminOnoB c T < 1 := by
  rw [benjaminOnoB_def]
  have hfrac : 0 < 4 * Real.pi ^ 2 / (T ^ 2 * c ^ 2) := by positivity
  exact (Real.sqrt_lt_sqrt (sub_nonneg.mpr (four_pi_sq_div_lt_one hc hT hcT).le)
    (by linarith)).trans_eq Real.sqrt_one

/-- For `c > 0`, `T > 0`, and `2 * π < c * T`, `√(1 - B ^ 2) = 2 * π / (c * T)`. -/
theorem sqrt_one_sub_benjaminOnoB_sq {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hcT : 2 * Real.pi < c * T) :
    Real.sqrt (1 - benjaminOnoB c T ^ 2) = 2 * Real.pi / (c * T) := by
  rw [benjaminOnoB_sq hc hT hcT]
  have hsub : 1 - (1 - 4 * Real.pi ^ 2 / (T ^ 2 * c ^ 2)) = (2 * Real.pi / (c * T)) ^ 2 := by
    field_simp; ring
  rw [hsub, Real.sqrt_sq (by positivity)]

/-- For `c > 0`, `T > 0`, and `2 * π < c * T`, `0 < benjaminOnoRatio c T`. -/
theorem benjaminOnoRatio_pos {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (hcT : 2 * Real.pi < c * T) :
    0 < benjaminOnoRatio c T := by
  rw [benjaminOnoRatio_def, sqrt_one_sub_benjaminOnoB_sq hc hT hcT]
  exact div_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr hcT)) (benjaminOnoB_pos hc hT hcT)

/-- For `c > 0`, `T > 0`, and `2 * π < c * T`, `benjaminOnoRatio c T < 1`. -/
theorem benjaminOnoRatio_lt_one {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (hcT : 2 * Real.pi < c * T) :
    benjaminOnoRatio c T < 1 := by
  have hB_pos := benjaminOnoB_pos hc hT hcT
  have hB_lt := benjaminOnoB_lt_one hc hT hcT
  rw [benjaminOnoRatio_def, div_lt_one hB_pos]
  have h1 : 1 - benjaminOnoB c T < Real.sqrt (1 - benjaminOnoB c T ^ 2) := by
    rw [← Real.sqrt_sq (sub_nonneg.mpr hB_lt.le)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_pos_of_pos hB_pos])
  linarith

/-- Rational identity `2 * r / (1 + r ^ 2) = B` for `benjaminOnoRatio c T`. -/
theorem two_mul_benjaminOnoRatio_div {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hcT : 2 * Real.pi < c * T) :
    2 * benjaminOnoRatio c T / (1 + benjaminOnoRatio c T ^ 2) = benjaminOnoB c T := by
  let B := benjaminOnoB c T; let S := Real.sqrt (1 - B ^ 2)
  have hB_pos : 0 < B := benjaminOnoB_pos hc hT hcT
  have hB_lt : B < 1 := benjaminOnoB_lt_one hc hT hcT
  have hS_sq : S ^ 2 = 1 - B ^ 2 := Real.sq_sqrt (by nlinarith)
  have hS_lt : S < 1 := by
    change Real.sqrt (1 - benjaminOnoB c T ^ 2) < 1
    rw [sqrt_one_sub_benjaminOnoB_sq hc hT hcT, div_lt_one (by positivity)]; exact hcT
  rw [benjaminOnoRatio_def]; change 2 * ((1 - S) / B) / (1 + ((1 - S) / B) ^ 2) = B
  have hden : 1 + ((1 - S) / B) ^ 2 = 2 * (1 - S) / B ^ 2 := by
    field_simp [hB_pos.ne']; nlinarith [hS_sq]
  rw [hden]; field_simp [hB_pos.ne', (sub_ne_zero.mpr hS_lt.ne')]

/-- Rational identity `(1 - r ^ 2) / (1 + r ^ 2) = √(1 - B ^ 2)` for `benjaminOnoRatio c T`. -/
theorem one_sub_sq_benjaminOnoRatio_div {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hcT : 2 * Real.pi < c * T) :
    (1 - benjaminOnoRatio c T ^ 2) / (1 + benjaminOnoRatio c T ^ 2) =
      Real.sqrt (1 - benjaminOnoB c T ^ 2) := by
  let B := benjaminOnoB c T; let S := Real.sqrt (1 - B ^ 2)
  have hB_pos : 0 < B := benjaminOnoB_pos hc hT hcT
  have hB_lt : B < 1 := benjaminOnoB_lt_one hc hT hcT
  have hS_sq : S ^ 2 = 1 - B ^ 2 := Real.sq_sqrt (by nlinarith)
  have hS_lt : S < 1 := by
    change Real.sqrt (1 - benjaminOnoB c T ^ 2) < 1
    rw [sqrt_one_sub_benjaminOnoB_sq hc hT hcT, div_lt_one (by positivity)]; exact hcT
  rw [benjaminOnoRatio_def]; change (1 - ((1 - S) / B) ^ 2) / (1 + ((1 - S) / B) ^ 2) = S
  have hden : 1 + ((1 - S) / B) ^ 2 = 2 * (1 - S) / B ^ 2 := by
    field_simp [hB_pos.ne']; nlinarith [hS_sq]
  have hnum : 1 - ((1 - S) / B) ^ 2 = 2 * S * (1 - S) / B ^ 2 := by
    field_simp [hB_pos.ne']; nlinarith [hS_sq]
  rw [hnum, hden]; field_simp [hB_pos.ne', (sub_ne_zero.mpr hS_lt.ne')]

/-- Positivity of `1 - benjaminOnoB c T * (fourier 1 x).re` in the admissible regime. -/
theorem one_sub_benjaminOnoB_mul_re_pos {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hcT : 2 * Real.pi < c * T) (x : AddCircle T) :
    0 < 1 - benjaminOnoB c T * (fourier (T := T) 1 x).re := by
  have hB_pos := benjaminOnoB_pos hc hT hcT
  have hB_lt := benjaminOnoB_lt_one hc hT hcT
  have hre_le : |(fourier (T := T) 1 x).re| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans_eq ?_; rw [fourier_apply]; exact Circle.norm_coe _
  nlinarith [(le_abs_self _).trans hre_le]

/-- Periodic traveling-wave potential of the Benjamin–Ono equation on `AddCircle T`:
for `c > 0`, `T > 0`, and `2 * π < c * T`,
`Q(x) = benjaminOnoA c T / (1 - benjaminOnoB c T * cos (2 * π * x / T))` (guarded by `0` outside
the admissible parameter region so the definition requires no proof binders). -/
def benjaminOnoPotential (c T : ℝ) : C(AddCircle T, ℝ) :=
  if h : 0 < c ∧ 0 < T ∧ 2 * Real.pi < c * T then
    ⟨fun x ↦ benjaminOnoA c T / (1 - benjaminOnoB c T * (fourier (T := T) 1 x).re),
      continuous_const.div
        (continuous_const.sub <|
          continuous_const.mul (Complex.continuous_re.comp (fourier (T := T) 1).continuous))
        fun x ↦ (one_sub_benjaminOnoB_mul_re_pos h.1 h.2.1 h.2.2 x).ne'⟩
  else 0
/-- Definitional equation for `benjaminOnoPotential c T`. -/
theorem benjaminOnoPotential_def (c T : ℝ) :
    benjaminOnoPotential c T =
      if h : 0 < c ∧ 0 < T ∧ 2 * Real.pi < c * T then
        ⟨fun x ↦ benjaminOnoA c T / (1 - benjaminOnoB c T * (fourier (T := T) 1 x).re),
          continuous_const.div
            (continuous_const.sub <|
              continuous_const.mul (Complex.continuous_re.comp (fourier (T := T) 1).continuous))
            fun x ↦ (one_sub_benjaminOnoB_mul_re_pos h.1 h.2.1 h.2.2 x).ne'⟩
      else 0 := (rfl)

/-- Evaluation of `benjaminOnoPotential c T` at `x : AddCircle T` in the admissible regime. -/
theorem benjaminOnoPotential_apply {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hcT : 2 * Real.pi < c * T) (x : AddCircle T) :
    benjaminOnoPotential c T x =
      benjaminOnoA c T / (1 - benjaminOnoB c T * (fourier (T := T) 1 x).re) := by
  rw [benjaminOnoPotential_def, dite_eq_left ⟨hc, hT, hcT⟩]; rfl

/-- **Real-coordinate evaluation of `benjaminOnoPotential c T`.** -/
@[simp, grind =] theorem benjaminOnoPotential_coe_apply {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hcT : 2 * Real.pi < c * T) (x : ℝ) :
    benjaminOnoPotential c T (x : AddCircle T) =
      benjaminOnoA c T / (1 - benjaminOnoB c T * Real.cos (2 * Real.pi * x / T)) := by
  rw [benjaminOnoPotential_apply hc hT hcT, TauCeti.fourier_one_coe_apply]
  set θ : ℝ := 2 * Real.pi * x / T
  have hre : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I).re = Real.cos θ := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
  rw [hre]

/-- Pointwise positivity of `benjaminOnoPotential c T` in the admissible regime. -/
theorem benjaminOnoPotential_pos {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hcT : 2 * Real.pi < c * T) (x : AddCircle T) :
    0 < benjaminOnoPotential c T x := by
  rw [benjaminOnoPotential_apply hc hT hcT]
  exact div_pos (benjaminOnoA_pos hc hT) (one_sub_benjaminOnoB_mul_re_pos hc hT hcT x)

/-- Evaluation of `benjaminOnoPotential c T` at `0 : AddCircle T`. -/
theorem benjaminOnoPotential_eval_zero {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hcT : 2 * Real.pi < c * T) :
    benjaminOnoPotential c T 0 =
      (8 * Real.pi ^ 2 / (c * T ^ 2)) /
        (1 - Real.sqrt (1 - 4 * Real.pi ^ 2 / (c ^ 2 * T ^ 2))) := by
  rw [benjaminOnoPotential_apply hc hT hcT, fourier_eval_zero, Complex.one_re, mul_one,
    benjaminOnoA_def, benjaminOnoB_def, mul_comm (T ^ 2) (c ^ 2)]

private theorem memℓp_zpow_natAbs {r : ℝ} (hr : |r| < 1) :
    Memℓp (fun k : ℤ ↦ ((r ^ k.natAbs : ℝ) : ℂ)) 1 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one, Complex.norm_real, Real.norm_eq_abs, abs_pow]
  have hgeom := summable_geometric_of_abs_lt_one (by rwa [abs_abs] : |(|r|)| < 1)
  exact Summable.of_nat_of_neg (by simpa only [Int.natAbs_natCast] using hgeom)
    (by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hgeom)

private theorem tsum_poisson_unit {r : ℝ} (hr : |r| < 1) {w : ℂ} (hw : ‖w‖ = 1) :
    (∑' k : ℤ, ((r ^ k.natAbs : ℝ) : ℂ) * w ^ k) =
      (((1 - r ^ 2) / (1 - 2 * r * w.re + r ^ 2) : ℝ) : ℂ) := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have hzr : ‖(r : ℂ) * w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hw, mul_one]; exact hr
  have hzinv : ‖(r : ℂ) * w⁻¹‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv, hw, inv_one, mul_one]; exact hr
  have hpos : HasSum (fun n : ℕ ↦ ((r ^ (n : ℤ).natAbs : ℝ) : ℂ) * w ^ (n : ℤ))
      (1 - (r : ℂ) * w)⁻¹ :=
    (hasSum_geometric_of_norm_lt_one hzr).congr_fun fun n ↦ by
      rw [Int.natAbs_natCast, zpow_natCast, Complex.ofReal_pow, mul_pow]
  have hneg : HasSum (fun n : ℕ ↦ ((r ^ (-(n : ℤ)).natAbs : ℝ) : ℂ) * w ^ (-(n : ℤ)))
      (1 - (r : ℂ) * w⁻¹)⁻¹ :=
    (hasSum_geometric_of_norm_lt_one hzinv).congr_fun fun n ↦ by
      rw [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, ← inv_pow,
        Complex.ofReal_pow, mul_pow]
  rw [(HasSum.of_nat_of_neg hpos hneg).tsum_eq]
  simp only [Int.natAbs_zero, pow_zero, Complex.ofReal_one, zpow_zero, mul_one]
  have hne1 : 1 - (r : ℂ) * w ≠ 0 := fun h0 ↦ by
    have hnorm := congrArg norm (eq_of_sub_eq_zero h0); rw [norm_one] at hnorm; linarith
  have hne2 : 1 - (r : ℂ) * w⁻¹ ≠ 0 := fun h0 ↦ by
    have hnorm := congrArg norm (eq_of_sub_eq_zero h0); rw [norm_one] at hnorm; linarith
  have hww : w * w⁻¹ = 1 := mul_inv_cancel₀ hw_ne
  have hw_inv : w⁻¹ = starRingEnd ℂ w := inv_eq_of_mul_eq_one_right <| by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, one_pow, Complex.ofReal_one]
  have hw_sum : w + w⁻¹ = ((2 * w.re : ℝ) : ℂ) := by
    rw [hw_inv]; exact Complex.ext (by simp [two_mul]) (by simp)
  have hden_eq :
      (1 - (r : ℂ) * w) * (1 - (r : ℂ) * w⁻¹) = ((1 - 2 * r * w.re + r ^ 2 : ℝ) : ℂ) := by
    calc
      (1 - (r : ℂ) * w) * (1 - (r : ℂ) * w⁻¹)
          = 1 - (r : ℂ) * (w + w⁻¹) + (r : ℂ) ^ 2 * (w * w⁻¹) := by ring
      _ = ((1 - 2 * r * w.re + r ^ 2 : ℝ) : ℂ) := by rw [hww, hw_sum]; push_cast; ring
  have hnum_eq :
      (1 - (r : ℂ) * w⁻¹) + (1 - (r : ℂ) * w) -
          (1 - (r : ℂ) * w) * (1 - (r : ℂ) * w⁻¹) = ((1 - r ^ 2 : ℝ) : ℂ) := by
    calc
      (1 - (r : ℂ) * w⁻¹) + (1 - (r : ℂ) * w) - (1 - (r : ℂ) * w) * (1 - (r : ℂ) * w⁻¹)
          = 1 - (r : ℂ) ^ 2 * (w * w⁻¹) := by ring
      _ = ((1 - r ^ 2 : ℝ) : ℂ) := by rw [hww, mul_one]; push_cast; ring
  have hfrac : (1 - (r : ℂ) * w)⁻¹ + (1 - (r : ℂ) * w⁻¹)⁻¹ - 1 =
      ((1 - (r : ℂ) * w⁻¹) + (1 - (r : ℂ) * w) - (1 - (r : ℂ) * w) * (1 - (r : ℂ) * w⁻¹)) /
        ((1 - (r : ℂ) * w) * (1 - (r : ℂ) * w⁻¹)) := by
    rw [eq_div_iff (mul_ne_zero hne1 hne2)]
    calc
      ((1 - (r : ℂ) * w)⁻¹ + (1 - (r : ℂ) * w⁻¹)⁻¹ - 1) *
          ((1 - (r : ℂ) * w) * (1 - (r : ℂ) * w⁻¹))
          = ((1 - (r : ℂ) * w)⁻¹ * (1 - (r : ℂ) * w)) * (1 - (r : ℂ) * w⁻¹) +
            ((1 - (r : ℂ) * w⁻¹)⁻¹ * (1 - (r : ℂ) * w⁻¹)) * (1 - (r : ℂ) * w) -
            (1 - (r : ℂ) * w) * (1 - (r : ℂ) * w⁻¹) := by ring
      _ = (1 - (r : ℂ) * w⁻¹) + (1 - (r : ℂ) * w) - (1 - (r : ℂ) * w) * (1 - (r : ℂ) * w⁻¹) := by
        rw [inv_mul_cancel₀ hne1, inv_mul_cancel₀ hne2, one_mul, one_mul]
  rw [hfrac, hnum_eq, hden_eq, Complex.ofReal_div]

private def benjaminOnoLpOne {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (hcT : 2 * Real.pi < c * T) :
    DiscreteConvolution.AddLpOneAlgebra ℤ :=
  let r := benjaminOnoRatio c T
  let C := benjaminOnoA c T / Real.sqrt (1 - benjaminOnoB c T ^ 2)
  have hr : |r| < 1 := by
    rw [abs_of_pos (benjaminOnoRatio_pos hc hT hcT)]; exact benjaminOnoRatio_lt_one hc hT hcT
  (C : ℂ) • DiscreteConvolution.AddLpOneAlgebra.toConv
    ⟨fun k : ℤ ↦ ((r ^ k.natAbs : ℝ) : ℂ), memℓp_zpow_natAbs hr⟩

section BenjaminOnoFourier
variable {T : ℝ} [hT : Fact (0 < T)]

private theorem fourierSynthesis_benjaminOnoLpOne {c : ℝ} (hc : 0 < c)
    (hcT : 2 * Real.pi < c * T) :
    AddCircle.fourierSynthesis T (benjaminOnoLpOne hc hT.out hcT) =
      complexifyPotential (benjaminOnoPotential c T) := by
  have hT_pos : 0 < T := hT.out
  let B := benjaminOnoB c T; let r := benjaminOnoRatio c T
  let S := Real.sqrt (1 - B ^ 2); let A := benjaminOnoA c T
  have hr_abs : |r| < 1 := by
    rw [abs_of_pos (benjaminOnoRatio_pos hc hT_pos hcT)]
    exact benjaminOnoRatio_lt_one hc hT_pos hcT
  have hB_eq : 2 * r / (1 + r ^ 2) = B := two_mul_benjaminOnoRatio_div hc hT_pos hcT
  have hS_eq : (1 - r ^ 2) / (1 + r ^ 2) = S := one_sub_sq_benjaminOnoRatio_div hc hT_pos hcT
  have hS_pos : 0 < S := by
    change 0 < Real.sqrt (1 - benjaminOnoB c T ^ 2)
    rw [sqrt_one_sub_benjaminOnoB_sq hc hT_pos hcT]; positivity
  ext x
  rw [AddCircle.fourierSynthesis_apply, complexifyPotential_apply,
    benjaminOnoPotential_apply hc hT_pos hcT]
  let w : ℂ := fourier (T := T) 1 x
  have hw_norm : ‖w‖ = 1 := by
    change ‖fourier (T := T) 1 x‖ = 1; rw [fourier_apply]; exact Circle.norm_coe _
  have hw_pow (k : ℤ) : fourier (T := T) k x = w ^ k := by
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_norm
    induction k using Int.induction_on with
    | zero => rw [fourier_zero, zpow_zero]
    | succ n ih => rw [fourier_add, ih, zpow_add_one₀ hw_ne]
    | pred n ih =>
      rw [zpow_sub_one₀ hw_ne, sub_eq_add_neg, fourier_add, ih]; congr 1
      exact eq_inv_of_mul_eq_one_left (TauCeti.fourier_neg_mul_fourier 1 x)
  have hterm (k : ℤ) :
      (benjaminOnoLpOne hc hT_pos hcT).ofConv k * fourier (T := T) k x =
        ((A / S : ℝ) : ℂ) * (((r ^ k.natAbs : ℝ) : ℂ) * w ^ k) := by
    rw [hw_pow k]
    simp only [benjaminOnoLpOne, DiscreteConvolution.AddLpOneAlgebra.ofConv_smul_apply, mul_assoc]
    rfl
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_poisson_unit hr_abs hw_norm, ← Complex.ofReal_mul]
  change (((A / S * ((1 - r ^ 2) / (1 - 2 * r * w.re + r ^ 2)) : ℝ) : ℂ)) =
    ((A / (1 - B * w.re) : ℝ) : ℂ)
  congr 1
  have h1r2_pos : 0 < 1 + r ^ 2 := by positivity
  have hden_pos : 0 < 1 - B * w.re := one_sub_benjaminOnoB_mul_re_pos hc hT_pos hcT x
  have hden_rewrite : 1 - 2 * r * w.re + r ^ 2 = (1 + r ^ 2) * (1 - B * w.re) := by
    rw [← hB_eq]; field_simp [h1r2_pos.ne']; ring
  have hnum_rewrite : 1 - r ^ 2 = (1 + r ^ 2) * S := by rw [← hS_eq]; field_simp [h1r2_pos.ne']
  rw [hden_rewrite, hnum_rewrite]; field_simp [hS_pos.ne', h1r2_pos.ne', hden_pos.ne']

/-- **Exact Fourier coefficients of the Benjamin–Ono periodic traveling wave.** For `0 < c`,
`[Fact (0 < T)]`, `2 * π < c * T`, and every `k : ℤ`, the `k`-th Fourier coefficient of
`benjaminOnoPotential c T` equals `(A / √(1 - B ^ 2)) * ((1 - √(1 - B ^ 2)) / B) ^ |k|`. -/
theorem fourierCoeff_benjaminOnoPotential {c : ℝ} (hc : 0 < c) (hcT : 2 * Real.pi < c * T)
    (k : ℤ) :
    fourierCoeff (fun x : AddCircle T ↦ (benjaminOnoPotential c T x : ℂ)) k =
      ((benjaminOnoA c T / Real.sqrt (1 - benjaminOnoB c T ^ 2) *
        ((1 - Real.sqrt (1 - benjaminOnoB c T ^ 2)) / benjaminOnoB c T) ^ k.natAbs : ℝ) : ℂ) := by
  change fourierCoeff (complexifyPotential (benjaminOnoPotential c T) : AddCircle T → ℂ) k = _
  rw [← fourierSynthesis_benjaminOnoLpOne (T := T) hc hcT, AddCircle.fourierCoeff_fourierSynthesis]
  simp [benjaminOnoLpOne, benjaminOnoRatio_def]

/-- Simplified form `(4 * π / T) * benjaminOnoRatio c T ^ |k|` of the `k`-th Fourier coefficient. -/
theorem fourierCoeff_benjaminOnoPotential_simplified {c : ℝ} (hc : 0 < c)
    (hcT : 2 * Real.pi < c * T) (k : ℤ) :
    fourierCoeff (fun x : AddCircle T ↦ (benjaminOnoPotential c T x : ℂ)) k =
      ((4 * Real.pi / T * benjaminOnoRatio c T ^ k.natAbs : ℝ) : ℂ) := by
  rw [fourierCoeff_benjaminOnoPotential hc hcT, ← benjaminOnoRatio_def,
    sqrt_one_sub_benjaminOnoB_sq hc hT.out hcT, benjaminOnoA_def]
  congr 1
  have hc_ne := hc.ne'; have hT_ne := hT.out.ne'; have hpi_ne := Real.pi_ne_zero
  field_simp; ring

/-- `benjaminOnoPotential c T` has an absolutely summable Fourier series on `AddCircle T`. -/
theorem hasAbsSummableFourier_benjaminOnoPotential {c : ℝ} (hc : 0 < c)
    (hcT : 2 * Real.pi < c * T) :
    AddCircle.HasAbsSummableFourier
      (fun x : AddCircle T ↦ (benjaminOnoPotential c T x : ℂ)) := by
  change AddCircle.HasAbsSummableFourier
    (complexifyPotential (benjaminOnoPotential c T) : AddCircle T → ℂ)
  rw [← fourierSynthesis_benjaminOnoLpOne (T := T) hc hcT]
  exact AddCircle.hasAbsSummableFourier_fourierSynthesis _

/-- Every Fourier coefficient of `benjaminOnoPotential c T` is real and strictly positive. -/
theorem fourierCoeff_benjaminOnoPotential_im_and_re_pos {c : ℝ} (hc : 0 < c)
    (hcT : 2 * Real.pi < c * T) (k : ℤ) :
    (fourierCoeff (fun x : AddCircle T ↦ (benjaminOnoPotential c T x : ℂ)) k).im = 0 ∧
      0 < (fourierCoeff (fun x : AddCircle T ↦ (benjaminOnoPotential c T x : ℂ)) k).re := by
  rw [fourierCoeff_benjaminOnoPotential_simplified hc hcT, Complex.ofReal_im, Complex.ofReal_re]
  have hr := benjaminOnoRatio_pos hc hT.out hcT; have hT_pos := hT.out
  exact ⟨rfl, by positivity⟩

/-- **Exact Wiener norm of the Benjamin–Ono periodic traveling wave.** -/
theorem wienerNorm_benjaminOnoPotential {c : ℝ} (hc : 0 < c) (hcT : 2 * Real.pi < c * T) :
    AddCircle.wienerNorm (fun x : AddCircle T ↦ (benjaminOnoPotential c T x : ℂ)) =
      (8 * Real.pi ^ 2 / (c * T ^ 2)) /
        (1 - Real.sqrt (1 - 4 * Real.pi ^ 2 / (c ^ 2 * T ^ 2))) := by
  have hsign : ∀ k : ℤ,
      (fourierCoeff (complexifyPotential (benjaminOnoPotential c T) : AddCircle T → ℂ) k).im = 0 ∧
      0 ≤ (fourierCoeff
        (complexifyPotential (benjaminOnoPotential c T) : AddCircle T → ℂ) k).re := fun k ↦ by
    obtain ⟨him, hre⟩ := fourierCoeff_benjaminOnoPotential_im_and_re_pos (T := T) hc hcT k
    exact ⟨him, hre.le⟩
  have heval := eval_zero_eq_wienerNorm_of_fourierCoeff_nonneg
    (f := complexifyPotential (benjaminOnoPotential c T))
    (hasAbsSummableFourier_benjaminOnoPotential hc hcT) hsign
  rw [complexifyPotential_apply, benjaminOnoPotential_eval_zero hc hT.out hcT] at heval
  exact (Complex.ofReal_inj.mp heval).symm

/-- Direct `tsum` form of `wienerNorm_benjaminOnoPotential`. -/
theorem tsum_norm_fourierCoeff_benjaminOnoPotential {c : ℝ} (hc : 0 < c)
    (hcT : 2 * Real.pi < c * T) :
    (∑' k : ℤ, ‖fourierCoeff (fun x : AddCircle T ↦ (benjaminOnoPotential c T x : ℂ)) k‖) =
      (8 * Real.pi ^ 2 / (c * T ^ 2)) /
        (1 - Real.sqrt (1 - 4 * Real.pi ^ 2 / (c ^ 2 * T ^ 2))) := by
  rw [← AddCircle.wienerNorm_def]; exact wienerNorm_benjaminOnoPotential hc hcT

/-- **Exact $L^\infty$ norm of the Benjamin–Ono periodic traveling wave.** -/
theorem norm_benjaminOnoPotential {c : ℝ} (hc : 0 < c) (hcT : 2 * Real.pi < c * T) :
    ‖benjaminOnoPotential c T‖ =
      (8 * Real.pi ^ 2 / (c * T ^ 2)) /
        (1 - Real.sqrt (1 - 4 * Real.pi ^ 2 / (c ^ 2 * T ^ 2))) := by
  rw [norm_real_eq_wienerNorm_of_fourierCoeff_nonneg
    (hasAbsSummableFourier_benjaminOnoPotential hc hcT)]
  · exact wienerNorm_benjaminOnoPotential hc hcT
  · intro k
    obtain ⟨him, hre⟩ := fourierCoeff_benjaminOnoPotential_im_and_re_pos (T := T) hc hcT k
    exact ⟨him, hre.le⟩

/-- Exact $L^\infty = \ell^1$ norm equality for `benjaminOnoPotential c T`. -/
theorem norm_eq_wienerNorm_benjaminOnoPotential {c : ℝ} (hc : 0 < c)
    (hcT : 2 * Real.pi < c * T) :
    ‖benjaminOnoPotential c T‖ =
      AddCircle.wienerNorm (fun x : AddCircle T ↦ (benjaminOnoPotential c T x : ℂ)) := by
  rw [norm_benjaminOnoPotential hc hcT, wienerNorm_benjaminOnoPotential hc hcT]

end BenjaminOnoFourier

/-- Rationalization identity `x / (1 - √(1 - x ^ 2)) = (1 + √(1 - x ^ 2)) / x` for `x ∈ (0, 1]`. -/
theorem div_one_sub_sqrt_one_sub_sq_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x / (1 - Real.sqrt (1 - x ^ 2)) = (1 + Real.sqrt (1 - x ^ 2)) / x := by
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  have hlt1 : Real.sqrt (1 - x ^ 2) < 1 :=
    (Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith [sq_pos_of_pos hx0])).trans_eq Real.sqrt_one
  rw [div_eq_div_iff (sub_ne_zero.mpr hlt1.ne') hx0.ne']; nlinarith [hsq]

/-- **Sharp Benjamin–Ono ratio inequality (`1 < x / (1 - √(1 - x ^ 2))` on `(0, 1)`).** -/
theorem one_lt_div_one_sub_sqrt_one_sub_sq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    1 < x / (1 - Real.sqrt (1 - x ^ 2)) := by
  rcases hx with ⟨hx0, hx1⟩
  rw [div_one_sub_sqrt_one_sub_sq_eq hx0 hx1.le, one_lt_div hx0]
  linarith [Real.sqrt_pos_of_pos (by nlinarith : 0 < 1 - x ^ 2)]

section BenjaminOnoOverlapBound
variable {T : ℝ} [hT : Fact (0 < T)]

/-- Expressing `T * AddCircle.wienerNorm (benjaminOnoPotential c T) / (4 * π)` in terms of
`x = 2 * π / (c * T)` yields `x / (1 - √(1 - x ^ 2))`. -/
theorem benjaminOno_wienerNorm_div_four_pi_eq {c : ℝ} (hc : 0 < c)
    (hcT : 2 * Real.pi < c * T) :
    T * AddCircle.wienerNorm (fun x : AddCircle T ↦ (benjaminOnoPotential c T x : ℂ)) /
        (4 * Real.pi) =
      (2 * Real.pi / (c * T)) / (1 - Real.sqrt (1 - (2 * Real.pi / (c * T)) ^ 2)) := by
  rw [wienerNorm_benjaminOnoPotential hc hcT]
  have hc_ne := hc.ne'; have hT_ne := hT.out.ne'; have hpi_ne := Real.pi_ne_zero
  rw [show (2 * Real.pi / (c * T)) ^ 2 = 4 * Real.pi ^ 2 / (c ^ 2 * T ^ 2) by ring]
  have hden_ne : 1 - Real.sqrt (1 - 4 * Real.pi ^ 2 / (c ^ 2 * T ^ 2)) ≠ 0 := by
    rw [mul_comm (c ^ 2) (T ^ 2), ← benjaminOnoB_def]
    exact sub_ne_zero.mpr (benjaminOnoB_lt_one hc hT.out hcT).ne'
  field_simp [hc_ne, hT_ne, hpi_ne, hden_ne]; ring

/-- **Benjamin–Ono normalized Wiener-norm lower bound (`T ‖Q̂‖₁ / (4π) > 1`).** -/
theorem one_lt_benjaminOno_wienerNorm_div_four_pi {c : ℝ} (hc : 0 < c)
    (hcT : 2 * Real.pi < c * T) :
    1 < T * AddCircle.wienerNorm (fun x : AddCircle T ↦ (benjaminOnoPotential c T x : ℂ)) /
      (4 * Real.pi) := by
  rw [benjaminOno_wienerNorm_div_four_pi_eq hc hcT]
  have hT_pos : 0 < T := hT.out
  exact one_lt_div_one_sub_sqrt_one_sub_sq ⟨by positivity, (div_lt_one (by positivity)).mpr hcT⟩

/-- Equivalent normalized bound `2 < T * AddCircle.wienerNorm (benjaminOnoPotential c T) / (2 * π)`.
-/
theorem two_lt_benjaminOno_wienerNorm_div_two_pi {c : ℝ} (hc : 0 < c)
    (hcT : 2 * Real.pi < c * T) :
    2 < T * AddCircle.wienerNorm (fun x : AddCircle T ↦ (benjaminOnoPotential c T x : ℂ)) /
      (2 * Real.pi) := by
  have h := one_lt_benjaminOno_wienerNorm_div_four_pi (T := T) hc hcT
  have heq :
      T * AddCircle.wienerNorm (fun x : AddCircle T ↦ (benjaminOnoPotential c T x : ℂ)) /
          (2 * Real.pi) =
        2 * (T * AddCircle.wienerNorm (fun x : AddCircle T ↦ (benjaminOnoPotential c T x : ℂ)) /
          (4 * Real.pi)) := by field_simp [Real.pi_ne_zero]; ring
  linarith

end BenjaminOnoOverlapBound
end BenjaminOno

end Papers.arxiv_2410_19113
