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

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.IntegralEquation.HilbertSchmidtNorm
public import Mathlib.LinearAlgebra.Complex.Module

import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# Operator-Theoretic Definitions and Spectral/Hilbert-Schmidt Helpers

This module provides the general Hilbert-space operator definitions and inequalities used
throughout the formalization of Ransford and Tsedenbayar's paper on the real and imaginary parts
of powers of the Volterra operator (`arXiv:2402.09287v1`).

## Main declarations

- `Papers.«arxiv-2402.09287».isAccretive`, `Papers.«arxiv-2402.09287».isAccretive_def`,
  `Papers.«arxiv-2402.09287».isAccretive_iff`,
  `Papers.«arxiv-2402.09287».isAccretive_iff_forall_re_inner_nonneg`,
  `Papers.«arxiv-2402.09287».isAccretive_iff_isPositive_realPart`: accretive operators and their
  quadratic-form and real-part positivity characterizations.
- `Papers.«arxiv-2402.09287».isDissipative`, `Papers.«arxiv-2402.09287».isDissipative_def`,
  `Papers.«arxiv-2402.09287».isDissipative_iff`,
  `Papers.«arxiv-2402.09287».isDissipative_iff_forall_re_inner_nonpos`,
  `Papers.«arxiv-2402.09287».isDissipative_iff_numericalRange`: dissipative operators.
- `Papers.«arxiv-2402.09287».norm_one_add_inv_le_one_of_isAccretive`: resolvent contraction bound
  $\|(I + T)^{-1}\| \le 1$ for accretive operators $T$.
- `Papers.«arxiv-2402.09287».realPart_coe_eq`, `Papers.«arxiv-2402.09287».imaginaryPart_coe_eq`,
  `Papers.«arxiv-2402.09287».isSelfAdjoint_realPart_coe`,
  `Papers.«arxiv-2402.09287».isSelfAdjoint_imaginaryPart_coe`,
  `Papers.«arxiv-2402.09287».isCompactOperator_realPart_coe`,
  `Papers.«arxiv-2402.09287».isCompactOperator_imaginaryPart_coe`:
  Cartesian decomposition of bounded complex Hilbert-space operators.
- `Papers.«arxiv-2402.09287».norm_le_hilbertSchmidtNorm_of_energy_ne_top`,
  `Papers.«arxiv-2402.09287».hilbertSchmidtNorm_pos_of_ne_zero`,
  `Papers.«arxiv-2402.09287».hilbertSchmidtNorm_sq_le_opNorm_mul_hilbertSchmidtNorm`,
  `Papers.«arxiv-2402.09287».hilbertSchmidtNorm_sq_div_hilbertSchmidtNorm_le_opNorm`:
  general Hilbert-Schmidt and operator-norm inequalities
  $\|S^2\|_{\mathrm{HS}} / \|S\|_{\mathrm{HS}} \le \|S\| \le \|S\|_{\mathrm{HS}}$.
- `Papers.«arxiv-2402.09287».eigenvalue_real_and_abs_le_opNorm_of_isSelfAdjoint`,
  `Papers.«arxiv-2402.09287».exists_hasEigenvalue_norm_eq_opNorm_of_isCompact_of_isSelfAdjoint`,
  `Papers.«arxiv-2402.09287».numericalRange_eq_Icc_of_eigenvalues_bounds`: eigenvalue and numerical
  range characterizations for compact self-adjoint operators.

## Source correspondence

- `paper_v4.tex` (`arXiv:2402.09287v1`):
  - `\label{S:intro}` (Cartesian decomposition $\mathrm{Re}(T) = (T + T^*)/2$,
    $\mathrm{Im}(T) = (T - T^*)/(2i)$)
  - `\label{S:norms}` (`\eqref{E:genineq}` and norm attainment of compact self-adjoint operators)
  - `\label{S:numranges}` (accretivity, dissipativity, numerical range of compact self-adjoint
    operators, and resolvent bound $\|(I + T)^{-1}\| \le 1$)
-/

public section

noncomputable section

namespace Papers.arxiv_2402_09287

open ComplexStarModule ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate

section AccretiveDissipative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A bounded complex Hilbert-space operator `T` is *accretive* if its numerical range lies in the
closed right half-plane `{z : ℂ | 0 ≤ z.re}`. -/
def isAccretive (T : E →L[ℂ] E) : Prop :=
  ∀ z ∈ T.numericalRange, 0 ≤ z.re

/-- Definitional equality unfolding `isAccretive`. -/
theorem isAccretive_def (T : E →L[ℂ] E) :
    isAccretive T = (∀ z ∈ T.numericalRange, 0 ≤ z.re) := by
  rw [isAccretive]

/-- Characterization of `isAccretive` in terms of the numerical range. -/
@[simp, grind =]
theorem isAccretive_iff (T : E →L[ℂ] E) :
    isAccretive T ↔ ∀ z ∈ T.numericalRange, 0 ≤ z.re := by
  rw [isAccretive_def]

/-- An operator `T` is accretive if and only if `0 ≤ (⟪x, T x⟫_ℂ).re` for every vector `x`. -/
theorem isAccretive_iff_forall_re_inner_nonneg (T : E →L[ℂ] E) :
    isAccretive T ↔ ∀ x : E, 0 ≤ (⟪x, T x⟫_ℂ).re := by
  refine ⟨fun h x ↦ ?_, fun h z hz ↦ ?_⟩
  · by_cases hx : x = 0
    · simp [hx]
    · have hu : ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      have hre : 0 ≤ (⟪((‖x‖⁻¹ : ℝ) : ℂ) • x, T (((‖x‖⁻¹ : ℝ) : ℂ) • x)⟫_ℂ).re :=
        h _ (T.inner_apply_self_mem_numericalRange hu)
      have hmul : (‖x‖ ^ 2 : ℝ) * (‖x‖⁻¹ * ‖x‖⁻¹) = 1 := by
        field_simp [norm_ne_zero_iff.mpr hx]
      have hscale : ⟪x, T x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) *
          ⟪((‖x‖⁻¹ : ℝ) : ℂ) • x, T (((‖x‖⁻¹ : ℝ) : ℂ) • x)⟫_ℂ := by
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        calc
          ⟪x, T x⟫_ℂ = ((1 : ℝ) : ℂ) * ⟪x, T x⟫_ℂ := by simp
          _ = (((‖x‖ ^ 2 * (‖x‖⁻¹ * ‖x‖⁻¹) : ℝ) : ℂ)) * ⟪x, T x⟫_ℂ := by rw [hmul]
          _ = ((‖x‖ ^ 2 : ℝ) : ℂ) *
              (((‖x‖⁻¹ : ℝ) : ℂ) * (((‖x‖⁻¹ : ℝ) : ℂ) * ⟪x, T x⟫_ℂ)) := by
              push_cast; ring
      rw [hscale, Complex.re_ofReal_mul]
      exact mul_nonneg (sq_nonneg ‖x‖) hre
  · obtain ⟨x, -, rfl⟩ := mem_numericalRange_iff.mp hz
    exact h x

/-- A bounded complex Hilbert-space operator `T` is *dissipative* if `-T` is accretive. -/
def isDissipative (T : E →L[ℂ] E) : Prop :=
  isAccretive (-T)

/-- Definitional equality unfolding `isDissipative`. -/
theorem isDissipative_def (T : E →L[ℂ] E) :
    isDissipative T = isAccretive (-T) := by
  rw [isDissipative]

/-- Characterization of `isDissipative` as accretivity of `-T`. -/
@[simp, grind =]
theorem isDissipative_iff (T : E →L[ℂ] E) :
    isDissipative T ↔ isAccretive (-T) := by
  rw [isDissipative_def]

/-- An operator `T` is dissipative if and only if `(⟪x, T x⟫_ℂ).re ≤ 0` for every vector `x`. -/
theorem isDissipative_iff_forall_re_inner_nonpos (T : E →L[ℂ] E) :
    isDissipative T ↔ ∀ x : E, (⟪x, T x⟫_ℂ).re ≤ 0 := by
  rw [isDissipative_iff, isAccretive_iff_forall_re_inner_nonneg]
  simp only [neg_apply, inner_neg_right, Complex.neg_re, Left.nonneg_neg_iff]

/-- An operator `T` is dissipative if and only if every `z ∈ T.numericalRange` has `z.re ≤ 0`. -/
theorem isDissipative_iff_numericalRange (T : E →L[ℂ] E) :
    isDissipative T ↔ ∀ z ∈ T.numericalRange, z.re ≤ 0 := by
  rw [isDissipative_iff, isAccretive_iff, numericalRange_neg]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have hneg := h (-z) (Set.neg_mem_neg.mpr hz)
    simpa [Complex.neg_re] using hneg
  · rw [Set.mem_neg] at hz
    have hle := h (-z) hz
    simpa [Complex.neg_re] using hle

end AccretiveDissipative

section RealImaginaryPart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Explicit formula for the real part `(ℜ T : E →L[ℂ] E) = (2⁻¹ : ℂ) • (T + adjoint T)`. -/
theorem realPart_coe_eq (T : E →L[ℂ] E) :
    (ℜ T : E →L[ℂ] E) = (2⁻¹ : ℂ) • (T + adjoint T) := by
  rw [realPart_apply_coe, star_eq_adjoint, ← Complex.coe_smul, Complex.ofReal_inv,
    Complex.ofReal_ofNat]

/-- Explicit formula for the imaginary part
`(ℑ T : E →L[ℂ] E) = ((2 * Complex.I)⁻¹ : ℂ) • (T - adjoint T)`. -/
theorem imaginaryPart_coe_eq (T : E →L[ℂ] E) :
    (ℑ T : E →L[ℂ] E) = ((2 * Complex.I)⁻¹ : ℂ) • (T - adjoint T) := by
  rw [imaginaryPart_apply_coe, star_eq_adjoint, ← Complex.coe_smul, Complex.ofReal_inv,
    Complex.ofReal_ofNat, smul_smul]
  congr 1
  field_simp [Complex.I_ne_zero]
  linear_combination -Complex.I_sq

/-- The real part `(ℜ T : E →L[ℂ] E)` is self-adjoint. -/
theorem isSelfAdjoint_realPart_coe (T : E →L[ℂ] E) :
    IsSelfAdjoint (ℜ T : E →L[ℂ] E) :=
  (ℜ T).property

/-- The imaginary part `(ℑ T : E →L[ℂ] E)` is self-adjoint. -/
theorem isSelfAdjoint_imaginaryPart_coe (T : E →L[ℂ] E) :
    IsSelfAdjoint (ℑ T : E →L[ℂ] E) :=
  (ℑ T).property

/-- If `T` is compact, then its real part `(ℜ T : E →L[ℂ] E)` is compact. -/
theorem isCompactOperator_realPart_coe {T : E →L[ℂ] E} (hT : IsCompactOperator T) :
    IsCompactOperator (ℜ T : E →L[ℂ] E) := by
  rw [realPart_coe_eq]
  exact (hT.add hT.adjoint).smul (2⁻¹ : ℂ)

/-- If `T` is compact, then its imaginary part `(ℑ T : E →L[ℂ] E)` is compact. -/
theorem isCompactOperator_imaginaryPart_coe {T : E →L[ℂ] E} (hT : IsCompactOperator T) :
    IsCompactOperator (ℑ T : E →L[ℂ] E) := by
  rw [imaginaryPart_coe_eq]
  exact (hT.sub hT.adjoint).smul ((2 * Complex.I)⁻¹ : ℂ)

private lemma re_inner_realPart_coe (T : E →L[ℂ] E) (x : E) :
    (⟪x, (ℜ T : E →L[ℂ] E) x⟫_ℂ).re = (⟪x, T x⟫_ℂ).re := by
  rw [realPart_coe_eq, smul_apply, add_apply, inner_smul_right, inner_add_right,
    adjoint_inner_right, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    Complex.add_re, ← inner_conj_symm (T x) x, Complex.conj_re]
  ring

/-- An operator `T` on a complex Hilbert space is accretive if and only if its real part
`(ℜ T : E →L[ℂ] E)` is positive. -/
theorem isAccretive_iff_isPositive_realPart (T : E →L[ℂ] E) :
    isAccretive T ↔ (ℜ T : E →L[ℂ] E).IsPositive := by
  rw [isAccretive_iff_forall_re_inner_nonneg, ContinuousLinearMap.isPositive_def']
  refine ⟨fun h ↦ ⟨isSelfAdjoint_realPart_coe T, fun x ↦ ?_⟩, fun ⟨_, hpos⟩ x ↦ ?_⟩
  · rw [reApplyInnerSelf_apply, inner_re_symm, RCLike.re_to_complex, re_inner_realPart_coe]
    exact h x
  · have hx := hpos x
    rw [reApplyInnerSelf_apply, inner_re_symm, RCLike.re_to_complex, re_inner_realPart_coe] at hx
    exact hx

/-- If `T` is accretive and `1 + T` is invertible with unit `u`, then `‖(u⁻¹ : E →L[ℂ] E)‖ ≤ 1`. -/
theorem norm_one_add_inv_le_one_of_isAccretive {T : E →L[ℂ] E} (hT : isAccretive T)
    {u : (E →L[ℂ] E)ˣ} (hu : (u : E →L[ℂ] E) = 1 + T) :
    ‖((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)‖ ≤ 1 := by
  have hpos : (ℜ T : E →L[ℂ] E).IsPositive :=
    (isAccretive_iff_isPositive_realPart T).mp hT
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  set x : E := ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) y
  have hux : ((u : E →L[ℂ] E)) x = y := by
    change ((u * u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) y = y
    rw [mul_inv_cancel, Units.val_one, one_apply_eq_self]
  have hy_eq : y = x + T x := by
    rw [← hux, hu, add_apply, one_apply_eq_self]
  have hre_T : 0 ≤ (⟪x, T x⟫_ℂ).re := by
    rw [← re_inner_realPart_coe]
    exact hpos.re_inner_nonneg_right x
  have hsq : ‖x‖ ^ 2 ≤ ‖y‖ * ‖x‖ := by
    calc
      ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + (⟪x, T x⟫_ℂ).re := le_add_of_nonneg_right hre_T
      _ = (⟪x, x + T x⟫_ℂ).re := by
          rw [inner_add_right, Complex.add_re,
            show (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) x]
      _ = (⟪x, y⟫_ℂ).re := by rw [hy_eq]
      _ ≤ ‖⟪x, y⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y
      _ = ‖y‖ * ‖x‖ := mul_comm _ _
  rw [one_mul]
  by_cases hx0 : x = 0
  · simp [x, hx0]
  · rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq (norm_pos_iff.mpr hx0)

end RealImaginaryPart

section HilbertSchmidtBounds

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- An operator of finite Hilbert-Schmidt energy satisfies `‖S‖ ≤ S.hilbertSchmidtNorm`. -/
theorem norm_le_hilbertSchmidtNorm_of_energy_ne_top {ι : Type*} {S : E →L[𝕜] E}
    {b : HilbertBasis ι 𝕜 E} (hb : S.hilbertSchmidtEnergy b ≠ ⊤) :
    ‖S‖ ≤ S.hilbertSchmidtNorm :=
  S.norm_le_hilbertSchmidtNorm b hb

/-- A nonzero operator of finite Hilbert-Schmidt energy has strictly positive Hilbert-Schmidt
norm. -/
theorem hilbertSchmidtNorm_pos_of_ne_zero {ι : Type*} {S : E →L[𝕜] E}
    {b : HilbertBasis ι 𝕜 E} (hb : S.hilbertSchmidtEnergy b ≠ ⊤) (hS : S ≠ 0) :
    0 < S.hilbertSchmidtNorm :=
  (norm_pos_iff.mpr hS).trans_le (norm_le_hilbertSchmidtNorm_of_energy_ne_top hb)

/-- For an operator `S` of finite Hilbert-Schmidt energy, `(S ^ 2).hilbertSchmidtNorm ≤ ‖S‖ *
S.hilbertSchmidtNorm`. -/
theorem hilbertSchmidtNorm_sq_le_opNorm_mul_hilbertSchmidtNorm {ι : Type*} {S : E →L[𝕜] E}
    {b : HilbertBasis ι 𝕜 E} (hb : S.hilbertSchmidtEnergy b ≠ ⊤) :
    (S ^ 2).hilbertSchmidtNorm ≤ ‖S‖ * S.hilbertSchmidtNorm := by
  have hcomp : (S ^ 2).hilbertSchmidtEnergy b ≤ ‖S‖ₑ ^ 2 * S.hilbertSchmidtEnergy b := by
    rw [pow_two, ContinuousLinearMap.mul_def]
    exact hilbertSchmidtEnergy_comp_le_left S S b
  have hfin : ‖S‖ₑ ^ 2 * S.hilbertSchmidtEnergy b ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) hb
  have hsq : (S ^ 2).hilbertSchmidtNorm ^ 2 ≤ (‖S‖ * S.hilbertSchmidtNorm) ^ 2 := by
    rw [sq_hilbertSchmidtNorm _ b, mul_pow, sq_hilbertSchmidtNorm S b]
    calc
      ((S ^ 2).hilbertSchmidtEnergy b).toReal
          ≤ (‖S‖ₑ ^ 2 * S.hilbertSchmidtEnergy b).toReal := ENNReal.toReal_mono hfin hcomp
      _ = ‖S‖ ^ 2 * (S.hilbertSchmidtEnergy b).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_eNorm]
  exact (pow_le_pow_iff_left₀ (hilbertSchmidtNorm_nonneg _)
    (mul_nonneg (norm_nonneg _) (hilbertSchmidtNorm_nonneg _)) two_ne_zero).mp hsq

/-- For a nonzero operator `S` of finite Hilbert-Schmidt energy,
`(S ^ 2).hilbertSchmidtNorm / S.hilbertSchmidtNorm ≤ ‖S‖`. -/
theorem hilbertSchmidtNorm_sq_div_hilbertSchmidtNorm_le_opNorm {ι : Type*} {S : E →L[𝕜] E}
    {b : HilbertBasis ι 𝕜 E} (hb : S.hilbertSchmidtEnergy b ≠ ⊤) (hS : S ≠ 0) :
    (S ^ 2).hilbertSchmidtNorm / S.hilbertSchmidtNorm ≤ ‖S‖ := by
  rw [div_le_iff₀ (hilbertSchmidtNorm_pos_of_ne_zero hb hS)]
  exact hilbertSchmidtNorm_sq_le_opNorm_mul_hilbertSchmidtNorm hb

end HilbertSchmidtBounds

section CompactSelfAdjointSpectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Every eigenvalue of a self-adjoint bounded operator on a complex Hilbert space is real and
bounded in modulus by `‖S‖`. -/
theorem eigenvalue_real_and_abs_le_opNorm_of_isSelfAdjoint {S : E →L[ℂ] E}
    (hS : IsSelfAdjoint S) {μ : ℂ} (hμ : Module.End.HasEigenvalue (S : Module.End ℂ E) μ) :
    μ.im = 0 ∧ ‖μ‖ ≤ ‖S‖ := by
  have him : μ.im = 0 :=
    Complex.conj_eq_iff_im.mp (hS.isSymmetric.conj_eigenvalue_eq_self hμ)
  obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
  have hSv : S v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
  have hmul : ‖μ‖ * ‖v‖ ≤ ‖S‖ * ‖v‖ := by
    calc
      ‖μ‖ * ‖v‖ = ‖μ • v‖ := (norm_smul μ v).symm
      _ = ‖S v‖ := by rw [hSv]
      _ ≤ ‖S‖ * ‖v‖ := S.le_opNorm v
  exact ⟨him, le_of_mul_le_mul_right hmul (norm_pos_iff.mpr hv_ne)⟩

/-- A nonzero compact self-adjoint operator `S` on a complex Hilbert space admits a nonzero real
eigenvalue `μ` with `|μ| = ‖S‖`. -/
theorem exists_hasEigenvalue_norm_eq_opNorm_of_isCompact_of_isSelfAdjoint {S : E →L[ℂ] E}
    (hSc : IsCompactOperator S) (hS : IsSelfAdjoint S) (hS0 : S ≠ 0) :
    ∃ μ : ℝ, μ ≠ 0 ∧ |μ| = ‖S‖ ∧ Module.End.HasEigenvalue (S : Module.End ℂ E) (μ : ℂ) := by
  have hnorm_pos : 0 < ‖S‖ := norm_pos_iff.mpr hS0
  have hE : Nontrivial E := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact hS0 (ContinuousLinearMap.ext fun x ↦ by simp [Subsingleton.elim x 0])
  have hspec : (‖S‖ : ℂ) ∈ spectrum ℂ S ∨ ((-‖S‖ : ℝ) : ℂ) ∈ spectrum ℂ S := by
    simp_rw [spectrum, Set.mem_compl_iff]
    by_contra! hnot
    have hnot1 : algebraMap ℝ ℂ ‖S‖ ∈ resolventSet ℂ S := hnot.1
    have hnot2 : -algebraMap ℝ ℂ ‖S‖ ∈ resolventSet ℂ S := by
      simpa using hnot.2
    obtain ⟨ε, hε, hle⟩ := S.abs_rayleighQuotient_le_of_norm_mem_resolventSet hnot1 hnot2
    have hsup : ⨆ x, |S.rayleighQuotient x| ≤ ‖S‖ - ε := ciSup_le hle
    rw [← S.norm_eq_iSup_rayleighQuotient hS.isSymmetric] at hsup
    linarith
  rcases hspec with hpos_spec | hneg_spec
  · refine ⟨‖S‖, hnorm_pos.ne', abs_of_pos hnorm_pos, ?_⟩
    exact (IsCompactOperator.hasEigenvalue_iff_mem_spectrum hSc
      (by exact_mod_cast hnorm_pos.ne')).mpr hpos_spec
  · refine ⟨-‖S‖, neg_ne_zero.mpr hnorm_pos.ne', by simp [abs_of_pos hnorm_pos], ?_⟩
    exact (IsCompactOperator.hasEigenvalue_iff_mem_spectrum hSc
      (by exact_mod_cast neg_ne_zero.mpr hnorm_pos.ne')).mpr hneg_spec

omit [CompleteSpace E] in
private lemma mem_numericalRange_of_hasEigenvalue_real {S : E →L[ℂ] E} {r : ℝ}
    (hr : Module.End.HasEigenvalue (S : Module.End ℂ E) (r : ℂ)) :
    (r : ℂ) ∈ S.numericalRange := by
  obtain ⟨v, hv_mem, hv_ne⟩ := hr.exists_hasEigenvector
  have hSv : S v = (r : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv_mem
  set u : E := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  refine mem_numericalRange_iff.mpr ⟨u, hu, ?_⟩
  rw [map_smul, hSv, smul_comm, inner_smul_right, inner_self_eq_norm_sq_to_K, hu,
    RCLike.ofReal_one, one_pow, mul_one]

/-- If `S` is compact and self-adjoint on a complex Hilbert space, and its eigenvalues lie in
`[a, b]` with both endpoints `a` and `b` attained as eigenvalues, then `S.numericalRange` equals
`Complex.ofReal '' Set.Icc a b`. -/
theorem numericalRange_eq_Icc_of_eigenvalues_bounds {S : E →L[ℂ] E}
    (hSc : IsCompactOperator S) (hS : IsSelfAdjoint S) {a b : ℝ} (hab : a ≤ b)
    (ha : Module.End.HasEigenvalue (S : Module.End ℂ E) (a : ℂ))
    (hb : Module.End.HasEigenvalue (S : Module.End ℂ E) (b : ℂ))
    (hbounds : ∀ μ : ℂ, Module.End.HasEigenvalue (S : Module.End ℂ E) μ →
      a ≤ μ.re ∧ μ.re ≤ b) :
    S.numericalRange = Complex.ofReal '' Set.Icc a b := by
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    have hzim : z.im = 0 := (S.isSelfAdjoint_iff_im_eq_zero_on_numericalRange.mp hS) z hz
    have hz_eq : (z.re : ℂ) = z := Complex.ext rfl hzim.symm
    refine ⟨z.re, ?_, hz_eq⟩
    obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
    obtain ⟨s, b_onb, nu, hb_coe, hev⟩ :=
      exists_hilbertBasis_forall_hasEigenvector hSc hS.isSymmetric
    have hnu_bounds : ∀ i : s, a ≤ (nu i).re ∧ (nu i).re ≤ b := fun i ↦
      hbounds (nu i) (Module.End.hasEigenvalue_of_hasEigenvector (hev i))
    have hSx_sum : HasSum (fun i : s ↦ nu i • b_onb.repr x i • b_onb i) (S x) :=
      hasSum_smul_repr_of_apply_eq_smul S b_onb nu (fun i ↦ by
        rw [hb_coe]; exact (hev i).apply_eq_smul) x
    have hinner_sum :
        HasSum (fun i : s ↦ ⟪x, nu i • b_onb.repr x i • b_onb i⟫_ℂ) ⟪x, S x⟫_ℂ :=
      (innerSL ℂ x).hasSum hSx_sum
    have hre_term : ∀ i : s,
        (⟪x, nu i • b_onb.repr x i • b_onb i⟫_ℂ).re =
          (nu i).re * ‖b_onb.repr x i‖ ^ 2 := fun i ↦ by
      have him_nu : (nu i).im = 0 :=
        (eigenvalue_real_and_abs_le_opNorm_of_isSelfAdjoint hS
          (Module.End.hasEigenvalue_of_hasEigenvector (hev i))).1
      rw [inner_smul_right, inner_smul_right, HilbertBasis.repr_apply_apply,
        ← inner_conj_symm x (b_onb i), Complex.mul_conj, Complex.normSq_eq_norm_sq,
        show nu i = ((nu i).re : ℂ) from Complex.ext rfl him_nu, ← Complex.ofReal_mul,
        Complex.ofReal_re, Complex.ofReal_re]
    have hre_sum : HasSum (fun i : s ↦ (nu i).re * ‖b_onb.repr x i‖ ^ 2) (⟪x, S x⟫_ℂ).re := by
      simpa only [Complex.reCLM_apply, hre_term] using Complex.reCLM.hasSum hinner_sum
    have hparseval : HasSum (fun i : s ↦ ‖b_onb.repr x i‖ ^ 2) 1 := by
      have hp := b_onb.hasSum_norm_sq_inner x
      simpa only [hx, one_pow, HilbertBasis.repr_apply_apply] using hp
    have ha_sum : HasSum (fun i : s ↦ a * ‖b_onb.repr x i‖ ^ 2) a := by
      simpa only [mul_one] using hparseval.mul_left a
    have hb_sum : HasSum (fun i : s ↦ b * ‖b_onb.repr x i‖ ^ 2) b := by
      simpa only [mul_one] using hparseval.mul_left b
    refine ⟨hasSum_le (fun i ↦ ?_) ha_sum hre_sum, hasSum_le (fun i ↦ ?_) hre_sum hb_sum⟩
    · exact mul_le_mul_of_nonneg_right (hnu_bounds i).1 (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right (hnu_bounds i).2 (sq_nonneg _)
  · rintro _ ⟨t, ht, rfl⟩
    have ha_mem : (a : ℂ) ∈ S.numericalRange := mem_numericalRange_of_hasEigenvalue_real ha
    have hb_mem : (b : ℂ) ∈ S.numericalRange := mem_numericalRange_of_hasEigenvalue_real hb
    rcases hab.eq_or_lt with rfl | hlt
    · have hta : t = a := le_antisymm ht.2 ht.1
      rwa [hta]
    · set θ : ℝ := (t - a) / (b - a)
      have hba : 0 < b - a := sub_pos.mpr hlt
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) hba.le
      have hθ1 : 0 ≤ 1 - θ := by
        rw [sub_nonneg]
        exact (div_le_one hba).mpr (sub_le_sub_right ht.2 a)
      have hcomb : (1 - θ) • (a : ℂ) + θ • (b : ℂ) = (t : ℂ) := by
        rw [Complex.real_smul, Complex.real_smul]
        norm_cast
        dsimp only [θ]
        field_simp [hba.ne']
        ring
      rw [← hcomb]
      exact S.convex_numericalRange ha_mem hb_mem hθ1 hθ0 (by ring)

end CompactSelfAdjointSpectral

end Papers.arxiv_2402_09287
