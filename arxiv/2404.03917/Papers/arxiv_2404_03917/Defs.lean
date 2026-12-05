module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Yu. Osipenko, "Recovery of
   differential operators from a noisy Fourier transform", arXiv:2404.03917,
   https://arxiv.org/abs/2404.03917. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.OptimalRecovery.InformationRadius
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Analysis.Fourier.L2Multiplier

import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Foundations for Optimal Recovery from a Noisy Fourier Transform

Functional-analytic framework and operator symbols for optimal recovery of differential and
generalized-Laplace operators from a noisy Fourier transform on $\mathbb{R}^d$, under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Non-unitary Fourier transform on $L^2(\mathbb{R}^d)$ and $\mathcal{S}'(\mathbb{R}^d)$**:
   `nonUnitaryFourierL2`, `nonUnitaryFourierInvL2`, Plancherel identities
   `norm_nonUnitaryFourierL2_sq`, `norm_nonUnitaryFourierInvL2_sq`, `inner_nonUnitaryFourierL2`,
   `nonUnitaryFourierTD`, and `nonUnitaryFourierTD_toTemperedDistribution_eq`.
2. **Homogeneous weights, admissible domain $X_p$, operators $D, \Lambda$, and class $W_p$**:
   `IsHomogeneousDeg`, `HasFourierRepLp`, `AdmissiblePoint`, `mkOfFourierRep`, `opD`, `opLambda`,
   and `recoveryClass`.
3. **Worst-case error, optimal recovery error, and symmetry lower bound**:
   `methodError` ($e_p(\Lambda, D, m)$), `optimalRecoveryError` ($E_p(\Lambda, D)$), symmetry
   lower bounds `norm_opLambda_le_methodError` / `norm_opLambda_le_optimalRecoveryError`, and
   `methodError_eq_recoveryError_prod`.
4. **Generalized Laplace and multi-index differentiation symbols**:
   `psiTheta`, `genLaplaceSymbol`, `fracDiffSymbol`, `psiTheta_nonneg`, `psiTheta_rpow_homog`,
   `norm_fracDiffSymbol`, `fracDiffSymbol_homog`, `sum_norm_sq_fracDiffSymbol_eq_psiTheta_pow`.

## Main declarations

- `Papers.arxiv_2404_03917.nonUnitaryFourierL2`,
  `Papers.arxiv_2404_03917.nonUnitaryFourierInvL2`,
  `Papers.arxiv_2404_03917.norm_nonUnitaryFourierL2_sq`,
  `Papers.arxiv_2404_03917.norm_nonUnitaryFourierInvL2_sq`,
  `Papers.arxiv_2404_03917.inner_nonUnitaryFourierL2`,
  `Papers.arxiv_2404_03917.nonUnitaryFourierTD`,
  `Papers.arxiv_2404_03917.nonUnitaryFourierTD_toTemperedDistribution_eq`,
  `Papers.arxiv_2404_03917.IsHomogeneousDeg`,
  `Papers.arxiv_2404_03917.HasFourierRepLp`,
  `Papers.arxiv_2404_03917.AdmissiblePoint`,
  `Papers.arxiv_2404_03917.mkOfFourierRep`,
  `Papers.arxiv_2404_03917.opD`,
  `Papers.arxiv_2404_03917.opLambda`,
  `Papers.arxiv_2404_03917.recoveryClass`,
  `Papers.arxiv_2404_03917.methodError`,
  `Papers.arxiv_2404_03917.optimalRecoveryError`,
  `Papers.arxiv_2404_03917.norm_opLambda_le_methodError`,
  `Papers.arxiv_2404_03917.norm_opLambda_le_optimalRecoveryError`,
  `Papers.arxiv_2404_03917.methodError_eq_recoveryError_prod`,
  `Papers.arxiv_2404_03917.psiTheta`,
  `Papers.arxiv_2404_03917.genLaplaceSymbol`,
  `Papers.arxiv_2404_03917.fracDiffSymbol`,
  `Papers.arxiv_2404_03917.psiTheta_nonneg`,
  `Papers.arxiv_2404_03917.psiTheta_rpow_homog`,
  `Papers.arxiv_2404_03917.norm_fracDiffSymbol`,
  `Papers.arxiv_2404_03917.fracDiffSymbol_homog`,
  `Papers.arxiv_2404_03917.sum_norm_sq_fracDiffSymbol_eq_psiTheta_pow`.

## Source correspondence

- `main.tex` (`arXiv:2404.03917`, Section 2, lines 82–145):
  `HasFourierRepLp`, `AdmissiblePoint`, `opD`, `opLambda`, `recoveryClass`, `methodError`,
  `optimalRecoveryError`, `norm_opLambda_le_methodError`, `norm_opLambda_le_optimalRecoveryError`.
- `main.tex` (`arXiv:2404.03917`, Sections 3–4, lines 187–192,
  429–439): `psiTheta`, `genLaplaceSymbol`, `psiTheta_nonneg`, `psiTheta_rpow_homog`,
  `fracDiffSymbol`, `norm_fracDiffSymbol`, `fracDiffSymbol_homog`,
  `sum_norm_sq_fracDiffSymbol_eq_psiTheta_pow`, `norm_opLambda_genLaplace_two_mul_sq_eq_sum`.

## Formalization Notes

None.
-/

public section

open MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal ComplexInnerProductSpace

namespace Papers.arxiv_2404_03917

/-! ### Non-Unitary Fourier Transform on $L^2(\mathbb{R}^d)$ and $\mathcal{S}'(\mathbb{R}^d)$ -/

section NonUnitaryFourier

private noncomputable def dilateLpComplex (d : ℕ) (r : ℝ) (hr : 0 < r) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) where
  toFun := Measure.dilateLp (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 r hr
  invFun := (Measure.dilateLp (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 r hr).symm
  map_add' := (Measure.dilateLp (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 r hr).map_add
  map_smul' z f := by
    apply Lp.ext
    have hqmp := (Measure.quasiMeasurePreserving_smul
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (inv_ne_zero hr.ne')).ae_eq_comp
      (Lp.coeFn_smul z f)
    filter_upwards [Measure.coeFn_dilateLp
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hr (z • f),
      Lp.coeFn_smul z (Measure.dilateLp (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 r hr f),
      Measure.coeFn_dilateLp (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hr f,
      hqmp] with x hx₁ hx₂ hx₃ hx₄
    simp only [Function.comp_apply] at hx₄
    rw [RingHom.id_apply, hx₁, hx₂, Pi.smul_apply, hx₃, hx₄, Pi.smul_apply, smul_comm]
  left_inv :=
    (Measure.dilateLp (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 r hr).symm_apply_apply
  right_inv :=
    (Measure.dilateLp (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 r hr).apply_symm_apply

private lemma coeFn_dilateLpComplex (d : ℕ) (r : ℝ) (hr : 0 < r)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (dilateLpComplex d r hr f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun x ↦ (r ^ (-((d : ℝ) / 2)) : ℝ) • f (r⁻¹ • x) := by
  simpa [dilateLpComplex, finrank_euclideanSpace_fin] using
    Measure.coeFn_dilateLp (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hr f

private lemma norm_dilateLpComplex (d : ℕ) (r : ℝ) (hr : 0 < r)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖dilateLpComplex d r hr f‖ = ‖f‖ :=
  (Measure.dilateLp (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 r hr).norm_map f

private lemma inner_dilateLpComplex (d : ℕ) (r : ℝ) (hr : 0 < r)
    (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    inner ℂ (dilateLpComplex d r hr f) (dilateLpComplex d r hr g) = inner ℂ f g := by
  have hre_eq : ∀ u v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (inner ℂ (dilateLpComplex d r hr u) (dilateLpComplex d r hr v)).re = (inner ℂ u v).re := by
    intro u v
    have h1 := norm_add_sq (𝕜 := ℂ) (dilateLpComplex d r hr u) (dilateLpComplex d r hr v)
    have h2 := norm_add_sq (𝕜 := ℂ) u v
    rw [← map_add, norm_dilateLpComplex, norm_dilateLpComplex, norm_dilateLpComplex,
      RCLike.re_to_complex] at h1
    rw [RCLike.re_to_complex] at h2
    linarith
  have hre := hre_eq f g
  have him := hre_eq f (Complex.I • g)
  rw [(dilateLpComplex d r hr).map_smul Complex.I g, inner_smul_right, inner_smul_right,
    Complex.mul_re, Complex.mul_re] at him
  simp only [Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub, neg_inj] at him
  exact Complex.ext hre him

private noncomputable def nonUnitaryFourierL2Fwd (d : ℕ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  ((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) • dilateLpComplex d (2 * Real.pi) Real.two_pi_pos (𝓕 f)

private noncomputable def nonUnitaryFourierL2Bwd (d : ℕ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  𝓕⁻ (((2 * Real.pi) ^ (-((d : ℝ) / 2)) : ℝ) •
    dilateLpComplex d (2 * Real.pi)⁻¹ (inv_pos.2 Real.two_pi_pos) g)

private lemma dilateLpComplex_inv_self (d : ℕ) (r : ℝ) (hr : 0 < r)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    dilateLpComplex d r⁻¹ (inv_pos.2 hr) (dilateLpComplex d r hr f) = f := by
  apply Lp.ext
  have hqmp := (Measure.quasiMeasurePreserving_smul
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (inv_ne_zero (inv_pos.2 hr).ne')).ae_eq_comp (coeFn_dilateLpComplex d r hr f)
  filter_upwards [coeFn_dilateLpComplex d r⁻¹ (inv_pos.2 hr) (dilateLpComplex d r hr f),
    hqmp] with x hx₁ hx₂
  simp only [Function.comp_apply] at hx₂
  rw [hx₁, hx₂, smul_smul, inv_inv, inv_smul_smul₀ hr.ne',
    Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hr _).ne', one_smul]

private lemma nonUnitaryFourierL2Bwd_fwd (d : ℕ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    nonUnitaryFourierL2Bwd d (nonUnitaryFourierL2Fwd d f) = f := by
  have hsmul : ∀ (r : ℝ) (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      r • u = (r : ℂ) • u := fun r u ↦ (Complex.coe_smul r u).symm
  dsimp only [nonUnitaryFourierL2Bwd, nonUnitaryFourierL2Fwd]
  rw [hsmul ((2 * Real.pi) ^ ((d : ℝ) / 2)), map_smul, ← hsmul, smul_smul,
    ← Real.rpow_add Real.two_pi_pos, neg_add_cancel, Real.rpow_zero, one_smul,
    dilateLpComplex_inv_self, fourierInv_fourier_eq]

private lemma nonUnitaryFourierL2Fwd_bwd (d : ℕ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    nonUnitaryFourierL2Fwd d (nonUnitaryFourierL2Bwd d g) = g := by
  have hsmul : ∀ (r : ℝ) (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      r • u = (r : ℂ) • u := fun r u ↦ (Complex.coe_smul r u).symm
  dsimp only [nonUnitaryFourierL2Fwd, nonUnitaryFourierL2Bwd]
  rw [fourier_fourierInv_eq, hsmul ((2 * Real.pi) ^ (-((d : ℝ) / 2))), map_smul, ← hsmul,
    smul_smul, ← Real.rpow_add Real.two_pi_pos, add_neg_cancel, Real.rpow_zero, one_smul]
  simpa [inv_inv] using dilateLpComplex_inv_self d (2 * Real.pi)⁻¹ (inv_pos.2 Real.two_pi_pos) g

/-- Non-unitary Fourier transform
$(Fx)(\xi) = \int_{\mathbb{R}^d} x(t) e^{-i \langle t, \xi \rangle}\,dt
= (\mathcal{F}x)((2\pi)^{-1} \xi)$ on $L^2(\mathbb{R}^d)$, realized as a $\mathbb{C}$-linear
equivalence. -/
noncomputable def nonUnitaryFourierL2 (d : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) where
  toFun := nonUnitaryFourierL2Fwd d
  invFun := nonUnitaryFourierL2Bwd d
  map_add' f₁ f₂ := by
    change nonUnitaryFourierL2Fwd d (f₁ + f₂) =
      nonUnitaryFourierL2Fwd d f₁ + nonUnitaryFourierL2Fwd d f₂
    rw [nonUnitaryFourierL2Fwd, nonUnitaryFourierL2Fwd, nonUnitaryFourierL2Fwd,
      FourierAdd.fourier_add f₁ f₂, map_add, smul_add]
  map_smul' z f := by
    change nonUnitaryFourierL2Fwd d (z • f) = z • nonUnitaryFourierL2Fwd d f
    rw [nonUnitaryFourierL2Fwd, nonUnitaryFourierL2Fwd, FourierSMul.fourier_smul z f,
      map_smul, smul_comm]
  left_inv := nonUnitaryFourierL2Bwd_fwd d
  right_inv := nonUnitaryFourierL2Fwd_bwd d

/-- Inverse non-unitary Fourier transform $F^{-1}$ on $L^2(\mathbb{R}^d)$, defined as the
two-sided inverse of `nonUnitaryFourierL2`. -/
@[expose] noncomputable def nonUnitaryFourierInvL2 (d : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (nonUnitaryFourierL2 d).symm

@[simp]
theorem nonUnitaryFourierL2_symm (d : ℕ) :
    (nonUnitaryFourierL2 d).symm = nonUnitaryFourierInvL2 d :=
  rfl

@[simp]
theorem nonUnitaryFourierInvL2_symm (d : ℕ) :
    (nonUnitaryFourierInvL2 d).symm = nonUnitaryFourierL2 d :=
  rfl

@[simp]
theorem nonUnitaryFourierInvL2_apply_nonUnitaryFourierL2 (d : ℕ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    nonUnitaryFourierInvL2 d (nonUnitaryFourierL2 d f) = f :=
  (nonUnitaryFourierL2 d).symm_apply_apply f

@[simp]
theorem nonUnitaryFourierL2_apply_nonUnitaryFourierInvL2 (d : ℕ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    nonUnitaryFourierL2 d (nonUnitaryFourierInvL2 d g) = g :=
  (nonUnitaryFourierL2 d).apply_symm_apply g

/-- Pointwise almost-everywhere representation
$(F f)(\xi) = (\mathcal{F} f)((2\pi)^{-1} \xi)$. -/
theorem ae_eq_nonUnitaryFourierL2 (d : ℕ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (nonUnitaryFourierL2 d f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
        EuclideanSpace ℝ (Fin d) → ℂ) ((2 * Real.pi)⁻¹ • ξ) := by
  have h1 := Lp.coeFn_smul ((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ)
    (dilateLpComplex d (2 * Real.pi) Real.two_pi_pos (𝓕 f))
  have h2 := coeFn_dilateLpComplex d (2 * Real.pi) Real.two_pi_pos (𝓕 f)
  filter_upwards [h1, h2] with ξ hx₁ hx₂
  change (nonUnitaryFourierL2Fwd d f : EuclideanSpace ℝ (Fin d) → ℂ) ξ = _
  rw [nonUnitaryFourierL2Fwd, hx₁, Pi.smul_apply, hx₂, smul_smul,
    ← Real.rpow_add Real.two_pi_pos, add_neg_cancel, Real.rpow_zero, one_smul]

/-- Plancherel norm-squared identity
$\|F f\|_{L^2(\mathbb{R}^d)}^2 = (2\pi)^d \|f\|_{L^2(\mathbb{R}^d)}^2$. -/
theorem norm_nonUnitaryFourierL2_sq (d : ℕ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖nonUnitaryFourierL2 d f‖ ^ 2 = (2 * Real.pi) ^ d * ‖f‖ ^ 2 := by
  change ‖nonUnitaryFourierL2Fwd d f‖ ^ 2 = _
  rw [nonUnitaryFourierL2Fwd, norm_smul, Real.norm_of_nonneg (by positivity),
    norm_dilateLpComplex, MeasureTheory.Lp.norm_fourier_eq,
    mul_pow, ← Real.rpow_natCast ((2 * Real.pi) ^ ((d : ℝ) / 2)) 2,
    ← Real.rpow_mul Real.two_pi_pos.le, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
    Real.rpow_natCast]

/-- Plancherel norm-squared identity for the inverse transform
$\|F^{-1} g\|_{L^2(\mathbb{R}^d)}^2 = (2\pi)^{-d} \|g\|_{L^2(\mathbb{R}^d)}^2$. -/
theorem norm_nonUnitaryFourierInvL2_sq (d : ℕ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖nonUnitaryFourierInvL2 d g‖ ^ 2 = ((2 * Real.pi) ^ d)⁻¹ * ‖g‖ ^ 2 := by
  have h := norm_nonUnitaryFourierL2_sq d (nonUnitaryFourierInvL2 d g)
  rw [nonUnitaryFourierL2_apply_nonUnitaryFourierInvL2] at h
  rw [h, inv_mul_cancel_left₀ (pow_pos Real.two_pi_pos d).ne']

/-- Plancherel inner-product identity
$\langle F f, F g \rangle_{L^2(\mathbb{R}^d)}
= (2\pi)^d \langle f, g \rangle_{L^2(\mathbb{R}^d)}$. -/
theorem inner_nonUnitaryFourierL2 (d : ℕ)
    (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    inner ℂ (nonUnitaryFourierL2 d f) (nonUnitaryFourierL2 d g) =
      ((2 * Real.pi) ^ d : ℂ) * inner ℂ f g := by
  have hsmul : ∀ (r : ℝ) (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      r • u = (r : ℂ) • u := fun r u ↦ (Complex.coe_smul r u).symm
  change inner ℂ (nonUnitaryFourierL2Fwd d f) (nonUnitaryFourierL2Fwd d g) = _
  rw [nonUnitaryFourierL2Fwd, nonUnitaryFourierL2Fwd, hsmul, hsmul,
    inner_smul_left, inner_smul_right, inner_dilateLpComplex, MeasureTheory.Lp.inner_fourier_eq,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add Real.two_pi_pos,
    add_halves (d : ℝ), Real.rpow_natCast]
  push_cast
  rfl

private lemma schwartz_scale_fourier_inv_fwd (d : ℕ) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft
          (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')))
        (𝓕 (𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne')) ψ))) =
      ψ := by
  ext x
  simp only [fourier_fourierInv_eq, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def,
    Units.val_mk0, smul_inv_smul₀ Real.two_pi_pos.ne']

private lemma schwartz_scale_fourier_fwd_inv (d : ℕ) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne'))
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.smulLeft
            (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')))
          (𝓕 ψ))) = ψ := by
  have hscale : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne'))
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft
          (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')))
        (𝓕 ψ)) = 𝓕 ψ := by
    ext x
    simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0,
      inv_smul_smul₀ Real.two_pi_pos.ne']
  rw [hscale, fourierInv_fourier_eq]

/-- Non-unitary Fourier transform $F : \mathcal{S}'(\mathbb{R}^d, \mathbb{C}) \simeq_{\mathbb{C}}
\mathcal{S}'(\mathbb{R}^d, \mathbb{C})$ on tempered distributions, extending
$(Fx)(\xi) = (\mathcal{F}x)((2\pi)^{-1}\xi)$ by duality
$\langle Fu, \psi \rangle = \langle u, (\mathcal{F}\psi)((2\pi)^{-1}\cdot) \rangle$. -/
@[expose] noncomputable def nonUnitaryFourierTD (d : ℕ) :
    𝓢'(EuclideanSpace ℝ (Fin d), ℂ) ≃ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) where
  toFun u := u ∘L
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft
          (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne'))) ∘L
      FourierTransform.fourierCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
  invFun v := v ∘L
    (FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ∘L
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne')))
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  left_inv u := by ext ψ; exact congrArg u (schwartz_scale_fourier_inv_fwd d ψ)
  right_inv v := by ext ψ; exact congrArg v (schwartz_scale_fourier_fwd_inv d ψ)

@[simp]
theorem nonUnitaryFourierTD_apply (d : ℕ) (u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    nonUnitaryFourierTD d u ψ =
      u (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft
          (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')))
        (𝓕 ψ)) :=
  rfl

@[simp]
theorem nonUnitaryFourierTD_symm_apply (d : ℕ) (v : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (nonUnitaryFourierTD d).symm v ψ =
      v (𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne')) ψ)) :=
  rfl

/-- Compatibility between `nonUnitaryFourierTD` and `nonUnitaryFourierL2` on $L^2(\mathbb{R}^d)$. -/
theorem nonUnitaryFourierTD_toTemperedDistribution_eq (d : ℕ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    nonUnitaryFourierTD d (Lp.toTemperedDistribution f) =
      Lp.toTemperedDistribution (nonUnitaryFourierL2 d f) := by
  ext ψ
  set φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne')) ψ
  have hfourier_φ : ∀ t : EuclideanSpace ℝ (Fin d),
      (𝓕 φ) t = (((2 * Real.pi) ^ d : ℝ)⁻¹ : ℂ) * (𝓕 ψ) ((2 * Real.pi)⁻¹ • t) := by
    intro t
    have h := TauCeti.fourier_comp_smul (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (2 * Real.pi) t
    rw [finrank_euclideanSpace_fin, abs_of_pos (pow_pos Real.two_pi_pos d)] at h
    have hφ_fn : (φ : EuclideanSpace ℝ (Fin d) → ℂ) = fun x ↦ ψ ((2 * Real.pi) • x) := rfl
    calc
      (𝓕 φ) t = 𝓕 (fun x ↦ ψ ((2 * Real.pi) • x)) t := by rw [SchwartzMap.fourier_coe, hφ_fn]
      _ = ((2 * Real.pi) ^ d)⁻¹ • 𝓕 (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ((2 * Real.pi)⁻¹ • t) := h
      _ = (((2 * Real.pi) ^ d : ℝ)⁻¹ : ℂ) * (𝓕 ψ) ((2 * Real.pi)⁻¹ • t) := by
            simp [Complex.real_smul, SchwartzMap.fourier_coe]
  have hschwartz : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft
        (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')))
      (𝓕 ψ) = (((2 * Real.pi) ^ d : ℝ) : ℂ) • (𝓕 φ) := by
    ext t
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0,
      smul_apply, hfourier_φ t, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (pow_pos Real.two_pi_pos d).ne'), one_mul]
  rw [nonUnitaryFourierTD_apply, hschwartz, map_smul, smul_eq_mul,
    ← TemperedDistribution.fourier_apply, MeasureTheory.Lp.fourier_toTemperedDistribution_eq,
    Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  have hsub : ∫ ζ : EuclideanSpace ℝ (Fin d),
      φ ζ • ((𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
        EuclideanSpace ℝ (Fin d) → ℂ) ζ =
      ∫ ζ : EuclideanSpace ℝ (Fin d),
        ψ ((2 * Real.pi) • ζ) •
          ((𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
            EuclideanSpace ℝ (Fin d) → ℂ) ((2 * Real.pi)⁻¹ • ((2 * Real.pi) • ζ)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
    dsimp only
    change ψ ((2 * Real.pi) • ζ) • _ = _
    rw [inv_smul_smul₀ Real.two_pi_pos.ne']
  rw [hsub, Measure.integral_comp_smul volume
    (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ψ ξ • ((𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
        EuclideanSpace ℝ (Fin d) → ℂ) ((2 * Real.pi)⁻¹ • ξ)) (2 * Real.pi)]
  have hdet' : |((2 * Real.pi) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹| =
      ((2 * Real.pi) ^ d)⁻¹ := by
    rw [finrank_euclideanSpace_fin, abs_inv, abs_of_pos (pow_pos Real.two_pi_pos d)]
  have hcancel : (((2 * Real.pi) ^ d : ℝ) : ℂ) * ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (pow_pos Real.two_pi_pos d).ne', Complex.ofReal_one]
  rw [hdet', Complex.real_smul, ← mul_assoc, hcancel, one_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_eq_nonUnitaryFourierL2 d f] with ξ hξ
  rw [hξ]

/-- Inverse compatibility between `(nonUnitaryFourierTD d).symm` and `nonUnitaryFourierInvL2`. -/
theorem nonUnitaryFourierTD_symm_toTemperedDistribution_eq (d : ℕ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (nonUnitaryFourierTD d).symm (Lp.toTemperedDistribution g) =
      Lp.toTemperedDistribution (nonUnitaryFourierInvL2 d g) := by
  apply (nonUnitaryFourierTD d).injective
  rw [LinearEquiv.apply_symm_apply, nonUnitaryFourierTD_toTemperedDistribution_eq,
    nonUnitaryFourierL2_apply_nonUnitaryFourierInvL2]

end NonUnitaryFourier

/-! ### Homogeneous Weights, Admissible Space $X_p$, Operators $D, \Lambda$, and Class $W_p$ -/

section OperatorsAndClass

/-- A function $f : \mathbb{R}^d \to \mathbb{C}$ is *homogeneous of degree $\kappa$* in modulus if
$\|f(\rho t)\| = \rho^\kappa \|f(t)\|$ for all $\rho > 0$ and $t \in \mathbb{R}^d$. -/
@[expose] def IsHomogeneousDeg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (κ : ℝ) : Prop :=
  ∀ (ρ : ℝ), 0 < ρ → ∀ t, ‖f (ρ • t)‖ = ρ ^ κ * ‖f t‖

/-- `HasFourierRepLp p x fx` holds when the non-unitary Fourier transform $F x$ of a tempered
distribution $x \in \mathcal{S}'(\mathbb{R}^d, \mathbb{C})$ is represented by
$fx \in L^p(\mathbb{R}^d)$. -/
@[expose] def HasFourierRepLp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) : Prop :=
  nonUnitaryFourierTD d x = Lp.toTemperedDistribution fx

/-- Uniqueness of the $L^p$ representative of $F x$. -/
theorem HasFourierRepLp.unique {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    {fx₁ fx₂ : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h₁ : HasFourierRepLp p x fx₁) (h₂ : HasFourierRepLp p x fx₂) :
    fx₁ = fx₂ := by
  have heq : Lp.toTemperedDistribution fx₁ = Lp.toTemperedDistribution fx₂ := h₁.symm.trans h₂
  have hker : fx₁ - fx₂ ∈ (MeasureTheory.Lp.toTemperedDistributionCLM ℂ
      (volume : Measure (EuclideanSpace ℝ (Fin d))) p).ker := by
    rw [LinearMap.mem_ker]
    change Lp.toTemperedDistribution (fx₁ - fx₂) = 0
    ext ψ
    have hint₁ : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ψ ξ • fx₁ ξ) volume :=
      (SchwartzMap.memLp ψ p.conjExponent volume).integrable_mul (Lp.memLp fx₁)
    have hint₂ : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ψ ξ • fx₂ ξ) volume :=
      (SchwartzMap.memLp ψ p.conjExponent volume).integrable_mul (Lp.memLp fx₂)
    rw [Lp.toTemperedDistribution_apply, zero_apply,
      ← sub_eq_zero.mpr (congrArg (fun u ↦ u ψ) heq),
      Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply, ← integral_sub hint₁ hint₂]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub fx₁ fx₂] with ξ hξ
    rw [hξ, Pi.sub_apply, smul_sub]
  rw [MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot, Submodule.mem_bot, sub_eq_zero] at hker
  exact hker

/-- Zero has $L^p$ Fourier representative `0`. -/
theorem HasFourierRepLp.zero {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    HasFourierRepLp p (0 : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
      (0 : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  change nonUnitaryFourierTD d 0 = Lp.toTemperedDistribution (0 : Lp ℂ p volume)
  rw [map_zero]
  ext ψ
  rw [zero_apply, Lp.toTemperedDistribution_apply]
  symm
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))] with ξ hξ
  rw [hξ, Pi.zero_apply, smul_zero]

/-- Negation preserves $L^p$ Fourier representatives. -/
theorem HasFourierRepLp.neg {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    {fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h : HasFourierRepLp p x fx) :
    HasFourierRepLp p (-x) (-fx) := by
  change nonUnitaryFourierTD d (-x) = Lp.toTemperedDistribution (-fx)
  rw [map_neg, h]
  ext ψ
  rw [neg_apply, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg fx] with ξ hξ
  rw [hξ, Pi.neg_apply, smul_neg]

private lemma ae_mul_neg {d : ℕ} {p : ℝ≥0∞}
    {w : EuclideanSpace ℝ (Fin d) → ℂ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h : ∀ᵐ ξ, g ξ = w ξ * fx ξ) :
    ∀ᵐ ξ, (-g) ξ = w ξ * (-fx) ξ := by
  filter_upwards [Lp.coeFn_neg g, Lp.coeFn_neg fx, h] with ξ h1 h2 h3
  rw [h1, h2]
  dsimp only [Pi.neg_apply]
  rw [h3, neg_mul_eq_mul_neg]

/-- Admissible domain $X_p$: tempered distributions $x \in \mathcal{S}'(\mathbb{R}^d, \mathbb{C})$
whose non-unitary Fourier transform $Fx$ belongs to $L^p(\mathbb{R}^d)$ and satisfies
$\varphi \cdot Fx \in L^2(\mathbb{R}^d)$ and $\psi \cdot Fx \in L^2(\mathbb{R}^d)$. -/
@[expose] def AdmissiblePoint {d : ℕ} (φ ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) : Prop :=
  ∃ (fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (φfx ψfx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
    HasFourierRepLp p x fx ∧ (∀ᵐ ξ, φfx ξ = φ ξ * fx ξ) ∧ (∀ᵐ ξ, ψfx ξ = ψ ξ * fx ξ)

/-- Zero belongs to the admissible domain $X_p$. -/
theorem AdmissiblePoint.zero {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    AdmissiblePoint φ ψ p (0 : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := by
  refine ⟨0, 0, 0, HasFourierRepLp.zero, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      Lp.coeFn_zero ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))] with ξ h0 hp
    rw [h0, hp]; simp
  · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      Lp.coeFn_zero ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))] with ξ h0 hp
    rw [h0, hp]; simp

/-- The admissible domain $X_p$ is closed under negation. -/
theorem AdmissiblePoint.neg {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hx : AdmissiblePoint φ ψ p x) :
    AdmissiblePoint φ ψ p (-x) := by
  obtain ⟨fx, φfx, ψfx, hfx, hφ, hψ⟩ := hx
  exact ⟨-fx, -φfx, -ψfx, hfx.neg, ae_mul_neg hφ, ae_mul_neg hψ⟩

/-- Frequency-side constructor sending $fx \in L^p(\mathbb{R}^d)$ to the tempered distribution
$x = F^{-1}(fx) \in \mathcal{S}'(\mathbb{R}^d, \mathbb{C})$. -/
@[expose] noncomputable def mkOfFourierRep {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
  (nonUnitaryFourierTD d).symm (Lp.toTemperedDistribution fx)

@[simp]
theorem hasFourierRepLp_mkOfFourierRep {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    HasFourierRepLp p (mkOfFourierRep fx) fx :=
  (nonUnitaryFourierTD d).apply_symm_apply _

/-- A frequency-side element $fx \in L^p(\mathbb{R}^d)$ with
$\varphi fx, \psi fx \in L^2(\mathbb{R}^d)$ defines an admissible point `mkOfFourierRep fx`. -/
theorem admissiblePoint_mkOfFourierRep {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {φfx ψfx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hφ : ∀ᵐ ξ, φfx ξ = φ ξ * fx ξ) (hψ : ∀ᵐ ξ, ψfx ξ = ψ ξ * fx ξ) :
    AdmissiblePoint φ ψ p (mkOfFourierRep fx) :=
  ⟨fx, φfx, ψfx, hasFourierRepLp_mkOfFourierRep fx, hφ, hψ⟩

/-- Constraint operator $Dx = F^{-1}(\varphi \cdot Fx) \in L^2(\mathbb{R}^d)$ on $X_p$,
extended by `0` outside `AdmissiblePoint φ ψ p`. -/
noncomputable def opD {d : ℕ} (φ ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact if h : AdmissiblePoint φ ψ p x then nonUnitaryFourierInvL2 d h.choose_spec.choose else 0

/-- Target operator $\Lambda x = F^{-1}(\psi \cdot Fx) \in L^2(\mathbb{R}^d)$ on $X_p$,
extended by `0` outside `AdmissiblePoint φ ψ p`. -/
noncomputable def opLambda {d : ℕ} (φ ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact if h : AdmissiblePoint φ ψ p x then
    nonUnitaryFourierInvL2 d h.choose_spec.choose_spec.choose
  else 0

/-- Unfolding `opD` on an admissible point. -/
theorem opD_eq_of_hasFourierRepLp {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    {fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {φfx ψfx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hfx : HasFourierRepLp p x fx) (hφ : ∀ᵐ ξ, φfx ξ = φ ξ * fx ξ)
    (hψ : ∀ᵐ ξ, ψfx ξ = ψ ξ * fx ξ) :
    opD φ ψ p x = nonUnitaryFourierInvL2 d φfx := by
  have hadm : AdmissiblePoint φ ψ p x := ⟨fx, φfx, ψfx, hfx, hφ, hψ⟩
  classical
  have hdef : opD φ ψ p x = nonUnitaryFourierInvL2 d hadm.choose_spec.choose := by simp [opD, hadm]
  rw [hdef]
  congr 1
  obtain ⟨hfx', hφ', _⟩ := hadm.choose_spec.choose_spec.choose_spec
  apply Lp.ext
  filter_upwards [hφ', hφ, Lp.ext_iff.mp (HasFourierRepLp.unique hfx' hfx)] with ξ h1 h2 h3
  rw [h1, h2, h3]

/-- Unfolding `opLambda` on an admissible point. -/
theorem opLambda_eq_of_hasFourierRepLp {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    {fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {φfx ψfx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hfx : HasFourierRepLp p x fx) (hφ : ∀ᵐ ξ, φfx ξ = φ ξ * fx ξ)
    (hψ : ∀ᵐ ξ, ψfx ξ = ψ ξ * fx ξ) :
    opLambda φ ψ p x = nonUnitaryFourierInvL2 d ψfx := by
  have hadm : AdmissiblePoint φ ψ p x := ⟨fx, φfx, ψfx, hfx, hφ, hψ⟩
  classical
  have hdef : opLambda φ ψ p x = nonUnitaryFourierInvL2 d hadm.choose_spec.choose_spec.choose := by
    simp [opLambda, hadm]
  rw [hdef]
  congr 1
  obtain ⟨hfx', _, hψ'⟩ := hadm.choose_spec.choose_spec.choose_spec
  apply Lp.ext
  filter_upwards [hψ', hψ, Lp.ext_iff.mp (HasFourierRepLp.unique hfx' hfx)] with ξ h1 h2 h3
  rw [h1, h2, h3]

/-- Evaluation of `opD` on `mkOfFourierRep fx`. -/
theorem opD_mkOfFourierRep {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {φfx ψfx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hφ : ∀ᵐ ξ, φfx ξ = φ ξ * fx ξ) (hψ : ∀ᵐ ξ, ψfx ξ = ψ ξ * fx ξ) :
    opD φ ψ p (mkOfFourierRep fx) = nonUnitaryFourierInvL2 d φfx :=
  opD_eq_of_hasFourierRepLp (hasFourierRepLp_mkOfFourierRep fx) hφ hψ

/-- Evaluation of `opLambda` on `mkOfFourierRep fx`. -/
theorem opLambda_mkOfFourierRep {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {φfx ψfx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hφ : ∀ᵐ ξ, φfx ξ = φ ξ * fx ξ) (hψ : ∀ᵐ ξ, ψfx ξ = ψ ξ * fx ξ) :
    opLambda φ ψ p (mkOfFourierRep fx) = nonUnitaryFourierInvL2 d ψfx :=
  opLambda_eq_of_hasFourierRepLp (hasFourierRepLp_mkOfFourierRep fx) hφ hψ

/-- Plancherel norm-squared formula $\|Dx\|_{L^2}^2 = (2\pi)^{-d} \|\varphi Fx\|_{L^2}^2$. -/
theorem norm_opD_sq_eq {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    {fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {φfx ψfx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hfx : HasFourierRepLp p x fx) (hφ : ∀ᵐ ξ, φfx ξ = φ ξ * fx ξ)
    (hψ : ∀ᵐ ξ, ψfx ξ = ψ ξ * fx ξ) :
    ‖opD φ ψ p x‖ ^ 2 = ((2 * Real.pi) ^ d)⁻¹ * ‖φfx‖ ^ 2 := by
  rw [opD_eq_of_hasFourierRepLp hfx hφ hψ, norm_nonUnitaryFourierInvL2_sq]

/-- Plancherel norm-squared formula $\|\Lambda x\|_{L^2}^2 = (2\pi)^{-d} \|\psi Fx\|_{L^2}^2$. -/
theorem norm_opLambda_sq_eq {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    {fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {φfx ψfx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hfx : HasFourierRepLp p x fx) (hφ : ∀ᵐ ξ, φfx ξ = φ ξ * fx ξ)
    (hψ : ∀ᵐ ξ, ψfx ξ = ψ ξ * fx ξ) :
    ‖opLambda φ ψ p x‖ ^ 2 = ((2 * Real.pi) ^ d)⁻¹ * ‖ψfx‖ ^ 2 := by
  rw [opLambda_eq_of_hasFourierRepLp hfx hφ hψ, norm_nonUnitaryFourierInvL2_sq]

@[simp]
theorem opD_zero {d : ℕ} (φ ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    opD φ ψ p 0 = 0 := by
  obtain ⟨fx, φfx, ψfx, hfx, hφ, hψ⟩ := AdmissiblePoint.zero (φ := φ) (ψ := ψ) (p := p)
  rw [opD_eq_of_hasFourierRepLp hfx hφ hψ]
  have h0 : φfx = 0 := by
    apply Lp.ext
    filter_upwards [hφ, Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      Lp.coeFn_zero ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))),
      Lp.ext_iff.mp (hfx.unique HasFourierRepLp.zero)] with ξ h1 _ h3 h4
    rw [h1, h4, h3]; simp
  rw [h0, map_zero]

@[simp]
theorem opLambda_zero {d : ℕ} (φ ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    opLambda φ ψ p 0 = 0 := by
  obtain ⟨fx, φfx, ψfx, hfx, hφ, hψ⟩ := AdmissiblePoint.zero (φ := φ) (ψ := ψ) (p := p)
  rw [opLambda_eq_of_hasFourierRepLp hfx hφ hψ]
  have h0 : ψfx = 0 := by
    apply Lp.ext
    filter_upwards [hψ, Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      Lp.coeFn_zero ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))),
      Lp.ext_iff.mp (hfx.unique HasFourierRepLp.zero)] with ξ h1 _ h3 h4
    rw [h1, h4, h3]; simp
  rw [h0, map_zero]

/-- Negation equivariance of `opD` on `AdmissiblePoint`. -/
theorem opD_neg {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hx : AdmissiblePoint φ ψ p x) :
    opD φ ψ p (-x) = -opD φ ψ p x := by
  obtain ⟨fx, φfx, ψfx, hfx, hφ, hψ⟩ := hx
  rw [opD_eq_of_hasFourierRepLp hfx.neg (ae_mul_neg hφ) (ae_mul_neg hψ),
    opD_eq_of_hasFourierRepLp hfx hφ hψ, map_neg]

/-- Negation equivariance of `opLambda` on `AdmissiblePoint`. -/
theorem opLambda_neg {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hx : AdmissiblePoint φ ψ p x) :
    opLambda φ ψ p (-x) = -opLambda φ ψ p x := by
  obtain ⟨fx, φfx, ψfx, hfx, hφ, hψ⟩ := hx
  rw [opLambda_eq_of_hasFourierRepLp hfx.neg (ae_mul_neg hφ) (ae_mul_neg hψ),
    opLambda_eq_of_hasFourierRepLp hfx hφ hψ, map_neg]

/-- Admissible function class $W_p = \{x \in X_p : \|Dx\|_{L^2(\mathbb{R}^d)} \le 1\}$. -/
@[expose] def recoveryClass {d : ℕ} (φ ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : Set (𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :=
  {x | AdmissiblePoint φ ψ p x ∧ ‖opD φ ψ p x‖ ≤ 1}

@[simp]
theorem mem_recoveryClass_iff {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} :
    x ∈ recoveryClass φ ψ p ↔ AdmissiblePoint φ ψ p x ∧ ‖opD φ ψ p x‖ ≤ 1 :=
  Iff.rfl

/-- Zero belongs to $W_p$. -/
theorem zero_mem_recoveryClass {d : ℕ} (φ ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (0 : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) ∈ recoveryClass φ ψ p := by
  refine ⟨AdmissiblePoint.zero, ?_⟩
  rw [opD_zero, norm_zero]
  exact zero_le_one

/-- Symmetry of $W_p$: $x \in W_p \implies -x \in W_p$. -/
theorem neg_mem_recoveryClass {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hx : x ∈ recoveryClass φ ψ p) :
    -x ∈ recoveryClass φ ψ p := by
  refine ⟨hx.1.neg, ?_⟩
  rw [opD_neg hx.1, norm_neg]
  exact hx.2

end OperatorsAndClass

/-! ### Worst-Case Error $e_p(\Lambda, D, m)$, Optimal Error $E_p(\Lambda, D)$, and Eq. `(1.1)` -/

section OptimalRecoveryError

/-- Worst-case recovery error
$e_p(\Lambda, D, m) = \sup_{x \in W_p,\ y \in L^p,\ \|Fx - y\|_{L^p} \le \delta}
\|\Lambda x - m(y)\|_{L^2}$ of a method $m : L^p(\mathbb{R}^d) \to L^2(\mathbb{R}^d)$. -/
@[expose] noncomputable def methodError {d : ℕ} (φ ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℝ)
    (m : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : ℝ≥0∞ :=
  ⨆ (x ∈ recoveryClass φ ψ p)
    (fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (_ : HasFourierRepLp p x fx)
    (y : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (_ : ‖fx - y‖ ≤ δ), edist (opLambda φ ψ p x) (m y)

/-- Unfolding `methodError`. -/
theorem methodError_def {d : ℕ} (φ ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℝ)
    (m : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    methodError φ ψ p δ m =
      ⨆ (x ∈ recoveryClass φ ψ p)
        (fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (_ : HasFourierRepLp p x fx)
        (y : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (_ : ‖fx - y‖ ≤ δ), edist (opLambda φ ψ p x) (m y) :=
  rfl

/-- Every admissible noisy observation pair $(x, y)$ contributes at most `methodError φ ψ p δ m`. -/
theorem edist_le_methodError {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ} {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    {fx y : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hx : x ∈ recoveryClass φ ψ p) (hfx : HasFourierRepLp p x fx) (hy : ‖fx - y‖ ≤ δ)
    (m : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    edist (opLambda φ ψ p x) (m y) ≤ methodError φ ψ p δ m :=
  le_iSup₂_of_le x hx (le_iSup₂_of_le fx hfx (le_iSup₂_of_le y hy le_rfl))

/-- Upper-bound characterization of `methodError`. -/
theorem methodError_le {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ}
    {m : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} {C : ℝ≥0∞}
    (h : ∀ x ∈ recoveryClass φ ψ p,
      ∀ fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))),
        HasFourierRepLp p x fx →
        ∀ y : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))),
          ‖fx - y‖ ≤ δ → edist (opLambda φ ψ p x) (m y) ≤ C) :
    methodError φ ψ p δ m ≤ C :=
  iSup₂_le fun x hx ↦ iSup₂_le fun fx hfx ↦ iSup₂_le fun y hy ↦ h x hx fx hfx y hy

/-- Optimal recovery error $E_p(\Lambda, D) = \inf_{m : L^p \to L^2} e_p(\Lambda, D, m)$. -/
@[expose] noncomputable def optimalRecoveryError {d : ℕ} (φ ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℝ) : ℝ≥0∞ :=
  ⨅ m, methodError φ ψ p δ m

/-- Unfolding `optimalRecoveryError`. -/
theorem optimalRecoveryError_def {d : ℕ} (φ ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℝ) :
    optimalRecoveryError φ ψ p δ = ⨅ m, methodError φ ψ p δ m :=
  rfl

/-- Symmetry lower bound for any recovery method `m`: for every $x \in W_p$ with
$\|Fx\|_{L^p} \le \delta$, $\|\Lambda x\|_{L^2} \le e_p(\Lambda, D, m)$. -/
theorem norm_opLambda_le_methodError {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ} {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    {fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hx : x ∈ recoveryClass φ ψ p) (hfx : HasFourierRepLp p x fx) (hfx_norm : ‖fx‖ ≤ δ)
    (m : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ENNReal.ofReal ‖opLambda φ ψ p x‖ ≤ methodError φ ψ p δ m := by
  have hy₁ : ‖fx - 0‖ ≤ δ := by simpa using hfx_norm
  have hy₂ : ‖(-fx) - 0‖ ≤ δ := by simpa using hfx_norm
  have h1 := edist_le_methodError hx hfx hy₁ m
  have h2 := edist_le_methodError (neg_mem_recoveryClass hx) hfx.neg hy₂ m
  rw [opLambda_neg hx.1] at h2
  have htri : 2 * ‖opLambda φ ψ p x‖ ≤
      ‖opLambda φ ψ p x - m 0‖ + ‖-opLambda φ ψ p x - m 0‖ := by
    calc
      2 * ‖opLambda φ ψ p x‖
          = ‖(opLambda φ ψ p x - m 0) + (m 0 - -opLambda φ ψ p x)‖ := by
            rw [sub_add_sub_cancel, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_ofNat]
      _ ≤ ‖opLambda φ ψ p x - m 0‖ + ‖m 0 - -opLambda φ ψ p x‖ := norm_add_le _ _
      _ = ‖opLambda φ ψ p x - m 0‖ + ‖-opLambda φ ψ p x - m 0‖ := by rw [norm_sub_rev (m 0)]
  have henn : 2 * ENNReal.ofReal ‖opLambda φ ψ p x‖ ≤ 2 * methodError φ ψ p δ m := by
    calc
      2 * ENNReal.ofReal ‖opLambda φ ψ p x‖
          = ENNReal.ofReal (2 * ‖opLambda φ ψ p x‖) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (‖opLambda φ ψ p x - m 0‖ + ‖-opLambda φ ψ p x - m 0‖) :=
            ENNReal.ofReal_le_ofReal htri
      _ = edist (opLambda φ ψ p x) (m 0) + edist (-opLambda φ ψ p x) (m 0) := by
            rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), edist_dist, edist_dist,
              dist_eq_norm, dist_eq_norm]
      _ ≤ methodError φ ψ p δ m + methodError φ ψ p δ m := add_le_add h1 h2
      _ = 2 * methodError φ ψ p δ m := (two_mul _).symm
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp henn

/-- Symmetry lower bound `(1.1)` for optimal recovery:
$E_p(\Lambda, D) \ge \sup_{x \in W_p,\ \|Fx\|_{L^p} \le \delta} \|\Lambda x\|_{L^2}$. -/
theorem norm_opLambda_le_optimalRecoveryError {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ} {x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    {fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hx : x ∈ recoveryClass φ ψ p) (hfx : HasFourierRepLp p x fx) (hfx_norm : ‖fx‖ ≤ δ) :
    ENNReal.ofReal ‖opLambda φ ψ p x‖ ≤ optimalRecoveryError φ ψ p δ :=
  le_iInf fun m ↦ norm_opLambda_le_methodError hx hfx hfx_norm m

/-- Bridge expressing `methodError` as `NumericalAnalysis.OptimalRecovery.recoveryError` on the
noisy product space $\mathcal{S}'(\mathbb{R}^d, \mathbb{C}) \times L^p(\mathbb{R}^d)$. -/
theorem methodError_eq_recoveryError_prod {d : ℕ} (φ ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℝ)
    (m : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    methodError φ ψ p δ m =
      NumericalAnalysis.OptimalRecovery.recoveryError
        (fun u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) ×
            Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) ↦
          opLambda φ ψ p u.1)
        Prod.snd
        {u | u.1 ∈ recoveryClass φ ψ p ∧
          ∃ fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))),
            HasFourierRepLp p u.1 fx ∧ ‖fx - u.2‖ ≤ δ}
        m := by
  refine le_antisymm ?_ ?_
  · refine methodError_le fun x hx fx hfx y hy ↦ ?_
    rw [NumericalAnalysis.OptimalRecovery.recoveryError_def]
    exact le_iSup₂_of_le (x, y) ⟨hx, fx, hfx, hy⟩ le_rfl
  · rw [NumericalAnalysis.OptimalRecovery.recoveryError_def]
    refine iSup₂_le fun ⟨x, y⟩ ⟨hx, fx, hfx, hy⟩ ↦ ?_
    exact edist_le_methodError hx hfx hy m

/-- Bridge expressing `optimalRecoveryError` as
`NumericalAnalysis.OptimalRecovery.intrinsicRecoveryError` on the noisy product space. -/
theorem optimalRecoveryError_eq_intrinsicRecoveryError_prod {d : ℕ}
    (φ ψ : EuclideanSpace ℝ (Fin d) → ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℝ) :
    optimalRecoveryError φ ψ p δ =
      NumericalAnalysis.OptimalRecovery.intrinsicRecoveryError
        (fun u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) ×
            Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) ↦
          opLambda φ ψ p u.1)
        Prod.snd
        {u | u.1 ∈ recoveryClass φ ψ p ∧
          ∃ fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))),
            HasFourierRepLp p u.1 fx ∧ ‖fx - u.2‖ ≤ δ} := by
  rw [optimalRecoveryError_def, NumericalAnalysis.OptimalRecovery.intrinsicRecoveryError_def]
  exact iInf_congr fun m ↦ methodError_eq_recoveryError_prod φ ψ p δ m

end OptimalRecoveryError

/-! ### Generalized Laplace and Multi-Index Differentiation Symbols -/

section OperatorSymbols

/-- Generalized Laplace weight
$\psi_\theta(\xi) = \bigl(\sum_{j=1}^d |\xi_j|^\theta\bigr)^{2/\theta}$. -/
@[expose] noncomputable def psiTheta (d : ℕ) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ j : Fin d, |ξ j| ^ θ) ^ (2 / θ)

/-- Definitional unfolding of `psiTheta`. -/
theorem psiTheta_def (d : ℕ) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    psiTheta d θ ξ = (∑ j : Fin d, |ξ j| ^ θ) ^ (2 / θ) :=
  rfl

/-- Nonnegativity of $\psi_\theta(\xi)$. -/
theorem psiTheta_nonneg (d : ℕ) (θ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ psiTheta d θ ξ :=
  Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (ξ j)) θ) _

/-- Scaling property $\psi_\theta(\rho \xi) = \rho^2 \psi_\theta(\xi)$ for $\theta > 0$ and
$\rho > 0$. -/
theorem psiTheta_smul {d : ℕ} {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    psiTheta d θ (ρ • ξ) = ρ ^ (2 : ℝ) * psiTheta d θ ξ := by
  have hsum : ∑ j : Fin d, |(ρ • ξ) j| ^ θ = ρ ^ θ * ∑ j : Fin d, |ξ j| ^ θ := by
    calc
      ∑ j : Fin d, |(ρ • ξ) j| ^ θ
          = ∑ j : Fin d, (ρ * |ξ j|) ^ θ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hρ]
      _ = ∑ j : Fin d, (ρ ^ θ * |ξ j| ^ θ) :=
            Finset.sum_congr rfl fun j _ ↦ Real.mul_rpow hρ.le (abs_nonneg (ξ j))
      _ = ρ ^ θ * ∑ j : Fin d, |ξ j| ^ θ := (Finset.mul_sum _ _ _).symm
  rw [psiTheta, psiTheta, hsum, Real.mul_rpow (Real.rpow_nonneg hρ.le θ)
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (ξ j)) θ),
    ← Real.rpow_mul hρ.le, mul_div_cancel₀ _ hθ.ne']

/-- Symbol $\psi_\theta^{\eta/2}(\xi)$ of the fractional generalized Laplace operator
$\Lambda_\theta^{\eta/2}$. -/
@[expose] noncomputable def genLaplaceSymbol (d : ℕ) (θ η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((psiTheta d θ ξ) ^ (η / 2) : ℝ)

/-- Definitional unfolding of `genLaplaceSymbol`. -/
theorem genLaplaceSymbol_def (d : ℕ) (θ η : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    genLaplaceSymbol d θ η ξ = ((psiTheta d θ ξ) ^ (η / 2) : ℝ) :=
  rfl

/-- Modulus identity $\|\psi_\theta^{\eta/2}(\xi)\| = \psi_\theta(\xi)^{\eta/2}$. -/
theorem norm_genLaplaceSymbol (d : ℕ) (θ η : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖genLaplaceSymbol d θ η ξ‖ = (psiTheta d θ ξ) ^ (η / 2) := by
  rw [genLaplaceSymbol, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (psiTheta_nonneg d θ ξ) _)]

/-- For $\theta > 0$, `genLaplaceSymbol d θ η` is homogeneous of degree $\eta$. -/
theorem psiTheta_rpow_homog {d : ℕ} {θ : ℝ} (hθ : 0 < θ) (η : ℝ) :
    IsHomogeneousDeg (genLaplaceSymbol d θ η) η := by
  intro ρ hρ t
  rw [norm_genLaplaceSymbol, norm_genLaplaceSymbol, psiTheta_smul hθ hρ,
    Real.mul_rpow (Real.rpow_nonneg hρ.le 2) (psiTheta_nonneg d θ t),
    ← Real.rpow_mul hρ.le, mul_div_cancel₀ _ two_ne_zero]

/-- Symbol $(i\xi)^\alpha = \prod_{j=1}^d (i \xi_j)^{\alpha_j}$ of the fractional derivative
$D^\alpha$ for $\alpha \in \mathbb{R}_+^d$. -/
@[expose] noncomputable def fracDiffSymbol (d : ℕ) (α : Fin d → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∏ j : Fin d, (Complex.I * (ξ j : ℂ)) ^ (α j : ℂ)

/-- Definitional unfolding of `fracDiffSymbol`. -/
theorem fracDiffSymbol_def (d : ℕ) (α : Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    fracDiffSymbol d α ξ = ∏ j : Fin d, (Complex.I * (ξ j : ℂ)) ^ (α j : ℂ) :=
  rfl

/-- Modulus identity $\|(i\xi)^\alpha\| = \prod_{j=1}^d |\xi_j|^{\alpha_j}$. -/
theorem norm_fracDiffSymbol {d : ℕ} (α : Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖fracDiffSymbol d α ξ‖ = ∏ j : Fin d, |ξ j| ^ (α j) := by
  rw [fracDiffSymbol, norm_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Complex.norm_cpow_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]

/-- `fracDiffSymbol d α` is homogeneous of degree $|\alpha| = \sum_{j=1}^d \alpha_j$. -/
theorem fracDiffSymbol_homog {d : ℕ} (α : Fin d → ℝ) :
    IsHomogeneousDeg (fracDiffSymbol d α) (∑ j : Fin d, α j) := by
  intro ρ hρ t
  rw [norm_fracDiffSymbol, norm_fracDiffSymbol, Real.rpow_sum_of_pos hρ]
  calc
    ∏ j : Fin d, |(ρ • t) j| ^ (α j)
        = ∏ j : Fin d, (ρ ^ (α j) * |t j| ^ (α j)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hρ,
            Real.mul_rpow hρ.le (abs_nonneg (t j))]
    _ = (∏ j : Fin d, ρ ^ (α j)) * (∏ j : Fin d, |t j| ^ (α j)) := Finset.prod_mul_distrib

/-- Pointwise symbol identity $\sum_{j=1}^d \|(i\xi)^{\nu e_j}\|^2 = \psi_{2\nu}(\xi)^\nu$
for $\nu > 0$. -/
theorem sum_norm_sq_fracDiffSymbol_eq_psiTheta_pow {d : ℕ} {ν : ℝ} (hν : 0 < ν)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin d, ‖fracDiffSymbol d (fun k ↦ if k = j then ν else 0) ξ‖ ^ 2 =
      (psiTheta d (2 * ν) ξ) ^ ν := by
  have hterm : ∀ j : Fin d,
      ‖fracDiffSymbol d (fun k ↦ if k = j then ν else 0) ξ‖ ^ 2 = |ξ j| ^ (2 * ν) := by
    intro j
    rw [norm_fracDiffSymbol]
    have hprod : (∏ k : Fin d, |ξ k| ^ (if k = j then ν else 0)) = |ξ j| ^ ν := by
      rw [Finset.prod_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hprod, ← Real.rpow_natCast (|ξ j| ^ ν) 2, ← Real.rpow_mul (abs_nonneg (ξ j)),
      Nat.cast_ofNat, mul_comm ν 2]
  simp_rw [hterm]
  rw [psiTheta, ← Real.rpow_mul
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (ξ j)) (2 * ν))]
  have hexp : 2 / (2 * ν) * ν = 1 := by field_simp [hν.ne']
  rw [hexp, Real.rpow_one]

end OperatorSymbols

end Papers.arxiv_2404_03917
