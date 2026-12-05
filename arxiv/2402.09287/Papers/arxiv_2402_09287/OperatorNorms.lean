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

public import Papers.arxiv_2402_09287.HilbertSchmidtNorms
public import Papers.arxiv_2402_09287.SmallPowerEigenvalues
public import Papers.arxiv_2402_09287.SpectralProperties

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Operator Norms of Real and Imaginary Parts of Volterra Powers

This module formalizes the operator norm formulas, upper and lower bounds, and asymptotic decay
results from Section 3 (`\label{S:norms}`) of Ransford and Tsedenbayar (`arXiv:2402.09287v4`):
uniqueness of the positive root $\rho$ of $\coth \rho = \rho$, the exact operator norms of
$\mathrm{Re}(V^n)$ and $\mathrm{Im}(V^n)$ for small $n$ (Table `\ref{Tb:norms}`), the general
two-sided bounds on $\|\mathrm{Re}(V^n)\|$ and $\|\mathrm{Im}(V^n)\|$ (repaired Theorem
`\ref{T:opnorm}`), and the asymptotic remarks (Remarks (i)–(ii)).

## Main declarations

- `Papers.«arxiv-2402.09287».existsUnique_pos_coth_eq_self`: existence and uniqueness of the
  positive real root $\rho$ of $\coth \rho = \rho$ (caption of Table `\ref{Tb:norms}`).
- `Papers.«arxiv-2402.09287».opNorm_realPart_volterra`,
  `Papers.«arxiv-2402.09287».opNorm_imaginaryPart_volterra`,
  `Papers.«arxiv-2402.09287».opNorm_realPart_volterraSq`,
  `Papers.«arxiv-2402.09287».opNorm_imaginaryPart_volterraSq`,
  `Papers.«arxiv-2402.09287».opNorm_realPart_volterraCube`,
  `Papers.«arxiv-2402.09287».opNorm_imaginaryPart_volterraPowFour`: exact operator norms of
  $\mathrm{Re}(V^n)$ and $\mathrm{Im}(V^n)$ for small $n$ (Table `\ref{Tb:norms}`).
- `Papers.«arxiv-2402.09287».opNorm_realPart_volterraPow_bounds`,
  `Papers.«arxiv-2402.09287».opNorm_imaginaryPart_volterraPow_bounds`: two-sided bounds on
  $\|\mathrm{Re}(V^n)\|$ and $\|\mathrm{Im}(V^n)\|$ for all $n \ge 1$ (repaired Theorem
  `\ref{T:opnorm}`).
- `Papers.«arxiv-2402.09287».factorial_mul_opNorm_realPart_volterraPow_asymptotic`,
  `Papers.«arxiv-2402.09287».tendsto_centralBinom_inv_zero`: asymptotic bounds for
  $n! \|\mathrm{Re}(V^n)\|$ and vanishing of $\binom{2n - 2}{n - 1}^{-1}$ (Remarks (i)–(ii)).

## Source correspondence

- `paper_v4.tex` (`arXiv:2402.09287v4`), Section 3
  (`\label{S:norms}`):
  - Table `\ref{Tb:norms}` and caption (lines 373–390):
    `existsUnique_pos_coth_eq_self`, `opNorm_realPart_volterra`,
    `opNorm_imaginaryPart_volterra`, `opNorm_realPart_volterraSq`,
    `opNorm_imaginaryPart_volterraSq`, `opNorm_realPart_volterraCube`,
    `opNorm_imaginaryPart_volterraPowFour`
  - Theorem `\ref{T:opnorm}` (lines 458–471):
    `opNorm_realPart_volterraPow_bounds`, `opNorm_imaginaryPart_volterraPow_bounds`
  - Remarks (i)–(ii) (lines 577–593):
    `factorial_mul_opNorm_realPart_volterraPow_asymptotic`, `tendsto_centralBinom_inv_zero`

## Formalization notes

- In `paper_v4.tex`, Section 3 (Theorem `\ref{T:opnorm}`, lines 461 and 467), the lower bounds for
  $\|\mathrm{Re}(V^n)\|$ and $\|\mathrm{Im}(V^n)\|$ carry the prefactor $1 / (\sqrt{2}(n - 1)!)$
  and factor $(1 - \binom{2n - 2}{n - 1}^{-1})$ inherited from the factor-of-2 error in Lemma
  `\ref{L:sq}` (see `Papers/arxiv-2402.09287/HilbertSchmidtNorms.lean`). Using the repaired
  bounds from `le_hilbertSchmidtNorm_realPart_volterraPow_sq` and
  `le_hilbertSchmidtNorm_imaginaryPart_volterraPow_sq` yields the sharp prefactor
  $1 / (2\sqrt{2}(n - 1)!)$ and factor $(1 - 2\binom{2n - 2}{n - 1}^{-1})$ in
  `opNorm_realPart_volterraPow_bounds` and `opNorm_imaginaryPart_volterraPow_bounds`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_09287

open ComplexStarModule ContinuousLinearMap Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

attribute [local instance] separableSpace_lp_two_unitIcc

section CothFixedPoint

private def cothResidual (t : ℝ) : ℝ :=
  Real.cosh t - t * Real.sinh t

private lemma continuous_cothResidual : Continuous cothResidual := by
  unfold cothResidual
  fun_prop

private lemma hasDerivAt_cothResidual (t : ℝ) :
    HasDerivAt cothResidual (-t * Real.cosh t) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.sinh x)
      (1 * Real.sinh t + t * Real.cosh t) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_sinh t)
  have h2 : HasDerivAt cothResidual (Real.sinh t - (1 * Real.sinh t + t * Real.cosh t)) t :=
    (Real.hasDerivAt_cosh t).sub h1
  have h3 : Real.sinh t - (1 * Real.sinh t + t * Real.cosh t) = -t * Real.cosh t := by ring
  rwa [h3] at h2

private lemma strictAntiOn_cothResidual_Ici : StrictAntiOn cothResidual (Ici (0 : ℝ)) := by
  intro a ha b hb hab
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope cothResidual (fun t ↦ -t * Real.cosh t) hab
    continuous_cothResidual.continuousOn (fun t _ ↦ hasDerivAt_cothResidual t)
  have hc_pos : 0 < c := lt_of_le_of_lt ha hc.1
  have hderiv_neg : -c * Real.cosh c < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc_pos) (Real.cosh_pos c)
  rw [hslope, div_lt_iff₀ (sub_pos.mpr hab), zero_mul, sub_lt_zero] at hderiv_neg
  exact hderiv_neg

private lemma cothResidual_zero : cothResidual 0 = 1 := by
  simp [cothResidual]

private lemma cothResidual_two_neg : cothResidual 2 < 0 := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  have hexp_neg2 : Real.exp (-2) < 1 := by
    rw [Real.exp_neg]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hval : cothResidual 2 = (3 * Real.exp (-2) - Real.exp 2) / 2 := by
    unfold cothResidual
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  linarith

private lemma cothResidual_eq_zero_iff_of_pos {t : ℝ} (ht : 0 < t) :
    cothResidual t = 0 ↔ Real.cosh t / Real.sinh t = t := by
  have hsinh : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.mpr ht).ne'
  unfold cothResidual
  rw [sub_eq_zero, div_eq_iff hsinh]

/-- **Caption of Table `\ref{Tb:norms}`** (`arXiv:2402.09287v4`, Section 3, line 375): there exists
a unique positive real number $\rho$ satisfying $\coth \rho = \rho$. -/
theorem existsUnique_pos_coth_eq_self :
    ∃! ρ : ℝ, 0 < ρ ∧ Real.cosh ρ / Real.sinh ρ = ρ := by
  have hmem : (0 : ℝ) ∈ Icc (cothResidual 2) (cothResidual 0) :=
    ⟨cothResidual_two_neg.le, by rw [cothResidual_zero]; exact zero_le_one⟩
  obtain ⟨ρ, hρ_Icc, hρ_res⟩ :=
    intermediate_value_Icc' zero_le_two continuous_cothResidual.continuousOn hmem
  have hρ_pos : 0 < ρ := by
    refine lt_of_le_of_ne hρ_Icc.1 ?_
    rintro rfl
    rw [cothResidual_zero] at hρ_res
    norm_num at hρ_res
  refine ⟨ρ, ⟨hρ_pos, (cothResidual_eq_zero_iff_of_pos hρ_pos).mp hρ_res⟩, ?_⟩
  rintro ρ' ⟨hρ'_pos, hρ'_eq⟩
  have hρ'_res : cothResidual ρ' = 0 := (cothResidual_eq_zero_iff_of_pos hρ'_pos).mpr hρ'_eq
  exact strictAntiOn_cothResidual_Ici.injOn hρ'_pos.le hρ_pos.le (hρ'_res.trans hρ_res.symm)

end CothFixedPoint

section TableSmallOperatorNorms

/-- **Table `\ref{Tb:norms}` ($n = 1$, real part)**: $\|\mathrm{Re}(V)\| = 1 / 2$. -/
theorem opNorm_realPart_volterra :
    ‖(ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ = 1 / 2 := by
  have hcomp : IsCompactOperator
      (ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) := by
    have h := isCompactOperator_realPart_volterraL2CLM_pow (n := 1) le_rfl
    rwa [pow_one] at h
  have hne :
      (ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) ≠ 0 := by
    have h := realPart_volterraL2CLM_pow_ne_zero (n := 1) le_rfl
    rwa [pow_one] at h
  obtain ⟨μ, hμ0, habs, hμ⟩ := exists_hasEigenvalue_norm_eq_opNorm_of_isCompact_of_isSelfAdjoint
    hcomp (isSelfAdjoint_realPart_coe _) hne
  have hmem : (μ : ℂ) ∈ {z : ℂ | z ≠ 0 ∧ Module.End.HasEigenvalue
      ((ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) z} :=
    ⟨Complex.ofReal_ne_zero.mpr hμ0, hμ⟩
  rw [nonZero_eigenvalues_realPart_volterra, Set.mem_singleton_iff] at hmem
  have hμ_val : μ = 1 / 2 := by
    have hre := congrArg Complex.re hmem
    simpa using hre
  rw [← habs, hμ_val]
  norm_num

/-- **Table `\ref{Tb:norms}` ($n = 1$, imaginary part)**: $\|\mathrm{Im}(V)\| = 1 / \pi$. -/
theorem opNorm_imaginaryPart_volterra :
    ‖(ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ =
      1 / Real.pi := by
  have hlower : 1 / Real.pi ≤
      ‖(ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ := by
    have hev0 : Module.End.HasEigenvalue
        ((ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
          Module.End ℂ (Lp ℂ 2 unitIccMeasure))
        ((1 / Real.pi : ℝ) : ℂ) :=
      (hasEigenvalue_imaginaryPart_volterra_iff _).mpr ⟨0, by push_cast; ring⟩
    have hle := (eigenvalue_real_and_abs_le_opNorm_of_isSelfAdjoint
      (isSelfAdjoint_imaginaryPart_coe _) hev0).2
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
  have hupper :
      ‖(ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ ≤
        1 / Real.pi := by
    have hcomp : IsCompactOperator
        (ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) := by
      have h := isCompactOperator_imaginaryPart_volterraL2CLM_pow (n := 1) le_rfl
      rwa [pow_one] at h
    have hne :
        (ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) ≠ 0 := by
      have h := imaginaryPart_volterraL2CLM_pow_ne_zero (n := 1) le_rfl
      rwa [pow_one] at h
    obtain ⟨μ, -, habs, hμ⟩ := exists_hasEigenvalue_norm_eq_opNorm_of_isCompact_of_isSelfAdjoint
      hcomp (isSelfAdjoint_imaginaryPart_coe _) hne
    obtain ⟨k, hk⟩ := (hasEigenvalue_imaginaryPart_volterra_iff (μ : ℂ)).mp hμ
    have hμ_eq : μ = 1 / ((2 * (k : ℝ) + 1) * Real.pi) := by
      have hre := congrArg Complex.re hk
      simp only [Complex.ofReal_re] at hre
      exact hre
    have hodd : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
      rcases le_or_gt (0 : ℤ) k with hk0 | hk0
      · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk0
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
        rw [abs_of_nonpos (by linarith)]
        linarith
    have hden : Real.pi ≤ |(2 * (k : ℝ) + 1) * Real.pi| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
    rw [← habs, hμ_eq, abs_div, abs_one]
    exact one_div_le_one_div_of_le Real.pi_pos hden
  exact le_antisymm hupper hlower

/-- **Table `\ref{Tb:norms}` ($n = 2$, real part)**: $\|\mathrm{Re}(V^2)\| = 1 / (4\rho^2)$, where
$\rho > 0$ satisfies $\coth \rho = \rho$. -/
theorem opNorm_realPart_volterraSq {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_eq : Real.cosh ρ / Real.sinh ρ = ρ) :
    ‖(ℜ (volterraL2CLM ℂ ^ 2) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ =
      1 / (4 * ρ ^ 2) := by
  have hS_pos : 0 <
      ‖(ℜ (volterraL2CLM ℂ ^ 2) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ :=
    pos_opNorm_realPart_volterraPow (n := 2) (by norm_num)
  have hev_norm : Module.End.HasEigenvalue
      ((ℜ (volterraL2CLM ℂ ^ 2) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure))
      (‖(ℜ (volterraL2CLM ℂ ^ 2) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ : ℂ) :=
    hasEigenvalue_opNorm_realPart_volterraPow (n := 2) (by norm_num)
  rcases (hasEigenvalue_realPart_volterraSq_iff _).mp hev_norm with
    ⟨t, ht_pos, ht_coth, ht_eq⟩ | ⟨t, ht_pos, _, ht_eq⟩ | ⟨k, hk_eq⟩
  · have ht_coth' : Real.cosh t / Real.sinh t = t := by
      rwa [div_eq_one_iff_eq ht_pos.ne'] at ht_coth
    obtain ⟨_, _, huniq⟩ := existsUnique_pos_coth_eq_self
    have ht_eq_ρ : t = ρ :=
      (huniq t ⟨ht_pos, ht_coth'⟩).trans (huniq ρ ⟨hρ_pos, hρ_eq⟩).symm
    have hre := congrArg Complex.re ht_eq
    simp only [Complex.ofReal_re] at hre
    rw [hre, ht_eq_ρ]
  · exfalso
    have hre := congrArg Complex.re ht_eq
    simp only [Complex.ofReal_re] at hre
    have hneg : -1 / (4 * t ^ 2) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    linarith
  · exfalso
    have hre := congrArg Complex.re hk_eq
    simp only [Complex.ofReal_re] at hre
    have hnonpos : -1 / (((2 * (k : ℝ) + 1) ^ 2) * Real.pi ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    linarith

/-- **Table `\ref{Tb:norms}` ($n = 2$, imaginary part)**: $\|\mathrm{Im}(V^2)\| = \sqrt{3} / 12$. -/
theorem opNorm_imaginaryPart_volterraSq :
    ‖(ℑ (volterraL2CLM ℂ ^ 2) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ =
      Real.sqrt 3 / 12 := by
  obtain ⟨μ, hμ0, habs, hμ⟩ := exists_hasEigenvalue_norm_eq_opNorm_of_isCompact_of_isSelfAdjoint
    (isCompactOperator_imaginaryPart_volterraL2CLM_pow (n := 2) (by norm_num))
    (isSelfAdjoint_imaginaryPart_coe _)
    (imaginaryPart_volterraL2CLM_pow_ne_zero (n := 2) (by norm_num))
  have hmem : (μ : ℂ) ∈ {z : ℂ | z ≠ 0 ∧ Module.End.HasEigenvalue
      ((ℑ (volterraL2CLM ℂ ^ 2) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) z} :=
    ⟨Complex.ofReal_ne_zero.mpr hμ0, hμ⟩
  rw [nonZero_eigenvalues_imaginaryPart_volterraSq, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hmem
  rw [← habs]
  rcases hmem with h1 | h2
  · have hre := congrArg Complex.re h1
    simp only [Complex.ofReal_re] at hre
    rw [hre, abs_of_pos (by positivity)]
  · have hre := congrArg Complex.re h2
    simp only [Complex.ofReal_re] at hre
    rw [hre, abs_div, abs_neg, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
      abs_of_pos (by norm_num)]

/-- **Table `\ref{Tb:norms}` ($n = 3$, real part)**:
$\|\mathrm{Re}(V^3)\| = 1 / 48 + \sqrt{5} / 80$. -/
theorem opNorm_realPart_volterraCube :
    ‖(ℜ (volterraL2CLM ℂ ^ 3) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ =
      1 / 48 + Real.sqrt 5 / 80 := by
  have hS_pos : 0 <
      ‖(ℜ (volterraL2CLM ℂ ^ 3) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ :=
    pos_opNorm_realPart_volterraPow (n := 3) (by norm_num)
  have hev_norm : Module.End.HasEigenvalue
      ((ℜ (volterraL2CLM ℂ ^ 3) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure))
      (‖(ℜ (volterraL2CLM ℂ ^ 3) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ : ℂ) :=
    hasEigenvalue_opNorm_realPart_volterraPow (n := 3) (by norm_num)
  have hmem :
      ((‖(ℜ (volterraL2CLM ℂ ^ 3) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ : ℝ) : ℂ) ∈
        {z : ℂ | z ≠ 0 ∧ Module.End.HasEigenvalue
          ((ℜ (volterraL2CLM ℂ ^ 3) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
            Module.End ℂ (Lp ℂ 2 unitIccMeasure)) z} :=
    ⟨Complex.ofReal_ne_zero.mpr hS_pos.ne', hev_norm⟩
  rw [nonZero_eigenvalues_realPart_volterraCube, Set.mem_insert_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hmem
  rcases hmem with h1 | h2 | h3
  · exfalso
    have hre := congrArg Complex.re h1
    norm_num at hre
    linarith
  · have hre := congrArg Complex.re h2
    simpa using hre
  · exfalso
    have hre := congrArg Complex.re h3
    simp only [Complex.ofReal_re] at hre
    have hlt : 1 / 48 - Real.sqrt 5 / 80 < 0 := by
      have h5 : (5 / 3 : ℝ) < Real.sqrt 5 := by
        nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
      linarith
    linarith

/-- **Table `\ref{Tb:norms}` ($n = 4$, imaginary part)**:
$\|\mathrm{Im}(V^4)\| = \sqrt{1575 + 84\sqrt{345}} / 5040$. -/
theorem opNorm_imaginaryPart_volterraPowFour :
    ‖(ℑ (volterraL2CLM ℂ ^ 4) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ =
      Real.sqrt (1575 + 84 * Real.sqrt 345) / 5040 := by
  set r₁ : ℝ := Real.sqrt (1575 + 84 * Real.sqrt 345) / 5040
  set r₂ : ℝ := Real.sqrt (1575 - 84 * Real.sqrt 345) / 5040
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₂_nonneg : 0 ≤ r₂ := by positivity
  have hr₂_le_r₁ : r₂ ≤ r₁ := by
    dsimp only [r₁, r₂]
    refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num)
    linarith [show (0 : ℝ) ≤ 84 * Real.sqrt 345 by positivity]
  have hlower : r₁ ≤
      ‖(ℑ (volterraL2CLM ℂ ^ 4) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ := by
    have hmem : ((r₁ : ℝ) : ℂ) ∈ {z : ℂ | z ≠ 0 ∧ Module.End.HasEigenvalue
        ((ℑ (volterraL2CLM ℂ ^ 4) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
          Module.End ℂ (Lp ℂ 2 unitIccMeasure)) z} := by
      rw [nonZero_eigenvalues_imaginaryPart_volterraPowFour]
      simp [r₁]
    have hle := (eigenvalue_real_and_abs_le_opNorm_of_isSelfAdjoint
      (isSelfAdjoint_imaginaryPart_coe _) hmem.2).2
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₁_pos] at hle
  have hupper :
      ‖(ℑ (volterraL2CLM ℂ ^ 4) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ ≤ r₁ := by
    obtain ⟨μ, hμ0, habs, hμ⟩ := exists_hasEigenvalue_norm_eq_opNorm_of_isCompact_of_isSelfAdjoint
      (isCompactOperator_imaginaryPart_volterraL2CLM_pow (n := 4) (by norm_num))
      (isSelfAdjoint_imaginaryPart_coe _)
      (imaginaryPart_volterraL2CLM_pow_ne_zero (n := 4) (by norm_num))
    have hmem : (μ : ℂ) ∈ {z : ℂ | z ≠ 0 ∧ Module.End.HasEigenvalue
        ((ℑ (volterraL2CLM ℂ ^ 4) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
          Module.End ℂ (Lp ℂ 2 unitIccMeasure)) z} :=
      ⟨Complex.ofReal_ne_zero.mpr hμ0, hμ⟩
    rw [nonZero_eigenvalues_imaginaryPart_volterraPowFour, Set.mem_insert_iff,
      Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rw [← habs]
    rcases hmem with h1 | h2 | h3 | h4
    · have hre := congrArg Complex.re h1
      simp only [Complex.ofReal_re] at hre
      rw [hre, abs_of_pos hr₁_pos]
    · have hre := congrArg Complex.re h2
      simp only [Complex.ofReal_re] at hre
      have hneg : μ = -r₁ := by dsimp only [r₁]; linarith
      rw [hneg, abs_neg, abs_of_pos hr₁_pos]
    · have hre := congrArg Complex.re h3
      simp only [Complex.ofReal_re] at hre
      rw [hre, abs_of_nonneg hr₂_nonneg]
      exact hr₂_le_r₁
    · have hre := congrArg Complex.re h4
      simp only [Complex.ofReal_re] at hre
      have hneg : μ = -r₂ := by dsimp only [r₂]; linarith
      rw [hneg, abs_neg, abs_of_nonneg hr₂_nonneg]
      exact hr₂_le_r₁
  exact le_antisymm hupper hlower

end TableSmallOperatorNorms

section GeneralOperatorNormBounds

private lemma one_le_sqrt_two_mul_div_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ Real.sqrt (2 * (n : ℝ) * (2 * (n : ℝ) - 1)) / (2 * (n : ℝ) - 1) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h2n1 : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  rw [one_le_div h2n1]
  calc
    2 * (n : ℝ) - 1 = Real.sqrt ((2 * (n : ℝ) - 1) ^ 2) := (Real.sqrt_sq h2n1.le).symm
    _ ≤ Real.sqrt (2 * (n : ℝ) * (2 * (n : ℝ) - 1)) := Real.sqrt_le_sqrt (by nlinarith)

private lemma two_le_centralBinom_pred {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ Nat.choose (2 * n - 2) (n - 1) := by
  have hmul : (n - 1) * Nat.choose (2 * n - 2) (n - 1) =
      (2 * n - 2) * Nat.choose (2 * n - 3) (n - 2) := by
    have h := Nat.add_one_mul_choose_eq (2 * n - 3) (n - 2)
    have h1 : 2 * n - 3 + 1 = 2 * n - 2 := by omega
    have h2 : n - 2 + 1 = n - 1 := by omega
    rw [h1, h2] at h
    linarith [h]
  have hpos : 1 ≤ Nat.choose (2 * n - 3) (n - 2) := Nat.choose_pos (by omega)
  have hge : (n - 1) * 2 ≤ (n - 1) * Nat.choose (2 * n - 2) (n - 1) := by
    calc
      (n - 1) * 2 = (2 * n - 2) * 1 := by omega
      _ ≤ (2 * n - 2) * Nat.choose (2 * n - 3) (n - 2) := Nat.mul_le_mul_left _ hpos
      _ = (n - 1) * Nat.choose (2 * n - 2) (n - 1) := hmul.symm
  exact Nat.le_of_mul_le_mul_left hge (by omega)

/-- **Repaired Theorem `\ref{T:opnorm}` (real part)**: for all $n \ge 1$,
$\frac{1}{2\sqrt{2}(n - 1)!}\frac{1}{\sqrt{2n(2n + 1)}} \le \|\mathrm{Re}(V^n)\| \le
\frac{1}{\sqrt{2}(n - 1)!}\frac{1}{\sqrt{2n(2n - 1)}}$. -/
theorem opNorm_realPart_volterraPow_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * Real.sqrt 2 * ((n - 1).factorial : ℝ)) *
        (1 / Real.sqrt (2 * n * (2 * n + 1))) ≤
      ‖(ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ ∧
    ‖(ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ ≤
      1 / (Real.sqrt 2 * ((n - 1).factorial : ℝ)) *
        (1 / Real.sqrt (2 * n * (2 * n - 1))) := by
  set S : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    (ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 unitIccMeasure)
  have hb : S.hilbertSchmidtEnergy b ≠ ⊤ :=
    hilbertSchmidtEnergy_realPart_volterraL2CLM_pow_ne_top hn b
  have hHS_eq := hilbertSchmidtNorm_realPart_volterraPow hn
  have hHS_pos : 0 < S.hilbertSchmidtNorm :=
    hilbertSchmidtNorm_pos_of_ne_zero hb (realPart_volterraL2CLM_pow_ne_zero hn)
  have hupper : ‖S‖ ≤ 1 / (Real.sqrt 2 * ((n - 1).factorial : ℝ)) *
      (1 / Real.sqrt (2 * n * (2 * n - 1))) := by
    rw [← hHS_eq]
    exact norm_le_hilbertSchmidtNorm_of_energy_ne_top hb
  have hdiv_ge : (1 / (4 * (((n - 1).factorial : ℝ) ^ 2)) *
      (1 / ((2 * n - 1) * Real.sqrt (2 * n * (2 * n + 1))))) / S.hilbertSchmidtNorm ≤
      (S ^ 2).hilbertSchmidtNorm / S.hilbertSchmidtNorm :=
    div_le_div_of_nonneg_right (le_hilbertSchmidtNorm_realPart_volterraPow_sq hn) hHS_pos.le
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h2n1 : (2 * (n : ℝ) - 1) ≠ 0 := by linarith
  have hfac_ne : (((n - 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hquot_eq : (1 / (4 * (((n - 1).factorial : ℝ) ^ 2)) *
      (1 / ((2 * n - 1) * Real.sqrt (2 * n * (2 * n + 1))))) / S.hilbertSchmidtNorm =
      (1 / (2 * Real.sqrt 2 * ((n - 1).factorial : ℝ)) *
        (1 / Real.sqrt (2 * n * (2 * n + 1)))) *
        (Real.sqrt (2 * (n : ℝ) * (2 * (n : ℝ) - 1)) / (2 * (n : ℝ) - 1)) := by
    rw [hHS_eq]
    have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
    have hsqrt_pos1 : Real.sqrt (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp
    rw [Real.sq_sqrt zero_le_two]
    ring
  have hlower : 1 / (2 * Real.sqrt 2 * ((n - 1).factorial : ℝ)) *
      (1 / Real.sqrt (2 * n * (2 * n + 1))) ≤ ‖S‖ := by
    calc
      1 / (2 * Real.sqrt 2 * ((n - 1).factorial : ℝ)) *
          (1 / Real.sqrt (2 * n * (2 * n + 1)))
          ≤ (1 / (2 * Real.sqrt 2 * ((n - 1).factorial : ℝ)) *
              (1 / Real.sqrt (2 * n * (2 * n + 1)))) *
              (Real.sqrt (2 * (n : ℝ) * (2 * (n : ℝ) - 1)) / (2 * (n : ℝ) - 1)) :=
            le_mul_of_one_le_right (by positivity) (one_le_sqrt_two_mul_div_two_mul_sub_one hn)
      _ = (1 / (4 * (((n - 1).factorial : ℝ) ^ 2)) *
            (1 / ((2 * n - 1) * Real.sqrt (2 * n * (2 * n + 1))))) / S.hilbertSchmidtNorm :=
          hquot_eq.symm
      _ ≤ (S ^ 2).hilbertSchmidtNorm / S.hilbertSchmidtNorm := hdiv_ge
      _ ≤ ‖S‖ := hilbertSchmidtNorm_sq_div_hilbertSchmidtNorm_le_opNorm hb
          (realPart_volterraL2CLM_pow_ne_zero hn)
  exact ⟨hlower, hupper⟩

/-- **Repaired Theorem `\ref{T:opnorm}` (imaginary part)**: for all $n \ge 1$,
$\frac{1}{2\sqrt{2}(n - 1)!}\frac{1}{\sqrt{2n(2n + 1)}}
\left(1 - 2\binom{2n - 2}{n - 1}^{-1}\right) \le \|\mathrm{Im}(V^n)\| \le
\frac{1}{\sqrt{2}(n - 1)!}\frac{1}{\sqrt{2n(2n - 1)}}$. -/
theorem opNorm_imaginaryPart_volterraPow_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * Real.sqrt 2 * ((n - 1).factorial : ℝ)) *
        (1 / Real.sqrt (2 * n * (2 * n + 1))) *
        (1 - 2 * ((Nat.choose (2 * n - 2) (n - 1) : ℝ))⁻¹) ≤
      ‖(ℑ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ ∧
    ‖(ℑ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ ≤
      1 / (Real.sqrt 2 * ((n - 1).factorial : ℝ)) *
        (1 / Real.sqrt (2 * n * (2 * n - 1))) := by
  set S : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    (ℑ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 unitIccMeasure)
  have hb : S.hilbertSchmidtEnergy b ≠ ⊤ :=
    hilbertSchmidtEnergy_imaginaryPart_volterraL2CLM_pow_ne_top hn b
  have hHS_eq := hilbertSchmidtNorm_imaginaryPart_volterraPow hn
  have hHS_pos : 0 < S.hilbertSchmidtNorm :=
    hilbertSchmidtNorm_pos_of_ne_zero hb (imaginaryPart_volterraL2CLM_pow_ne_zero hn)
  have hupper : ‖S‖ ≤ 1 / (Real.sqrt 2 * ((n - 1).factorial : ℝ)) *
      (1 / Real.sqrt (2 * n * (2 * n - 1))) := by
    rw [← hHS_eq]
    exact norm_le_hilbertSchmidtNorm_of_energy_ne_top hb
  refine ⟨?_, hupper⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hneg : 1 / (2 * Real.sqrt 2 * (((1 - 1).factorial : ℝ))) *
        (1 / Real.sqrt (2 * (1 : ℕ) * (2 * (1 : ℕ) + 1))) *
        (1 - 2 * ((Nat.choose (2 * 1 - 2) (1 - 1) : ℝ))⁻¹) < 0 := by
      simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.choose_self, inv_one]
      have hpos : 0 < 1 / (2 * Real.sqrt 2) * (1 / Real.sqrt (2 * 1 * (2 * 1 + 1))) := by
        positivity
      linarith
    exact hneg.le.trans (norm_nonneg S)
  · have hchoose_ge : (2 : ℝ) ≤ (Nat.choose (2 * n - 2) (n - 1) : ℝ) := by
      exact_mod_cast two_le_centralBinom_pred hn2
    have hfac_nonneg : 0 ≤ 1 - 2 * ((Nat.choose (2 * n - 2) (n - 1) : ℝ))⁻¹ := by
      have hinv : ((Nat.choose (2 * n - 2) (n - 1) : ℝ))⁻¹ ≤ 1 / 2 := by
        rw [one_div]
        exact inv_anti₀ two_pos hchoose_ge
      linarith
    have hdiv_ge : (1 / (4 * (((n - 1).factorial : ℝ) ^ 2)) *
        (1 / ((2 * n - 1) * Real.sqrt (2 * n * (2 * n + 1)))) *
        (1 - 2 * ((Nat.choose (2 * n - 2) (n - 1) : ℝ))⁻¹)) / S.hilbertSchmidtNorm ≤
        (S ^ 2).hilbertSchmidtNorm / S.hilbertSchmidtNorm :=
      div_le_div_of_nonneg_right (le_hilbertSchmidtNorm_imaginaryPart_volterraPow_sq hn) hHS_pos.le
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have h2n1 : (2 * (n : ℝ) - 1) ≠ 0 := by linarith
    have hfac_ne : (((n - 1).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hquot_eq : (1 / (4 * (((n - 1).factorial : ℝ) ^ 2)) *
        (1 / ((2 * n - 1) * Real.sqrt (2 * n * (2 * n + 1)))) *
        (1 - 2 * ((Nat.choose (2 * n - 2) (n - 1) : ℝ))⁻¹)) / S.hilbertSchmidtNorm =
        (1 / (2 * Real.sqrt 2 * ((n - 1).factorial : ℝ)) *
          (1 / Real.sqrt (2 * n * (2 * n + 1))) *
          (1 - 2 * ((Nat.choose (2 * n - 2) (n - 1) : ℝ))⁻¹)) *
          (Real.sqrt (2 * (n : ℝ) * (2 * (n : ℝ) - 1)) / (2 * (n : ℝ) - 1)) := by
      rw [hHS_eq]
      have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
      have hsqrt_pos1 : Real.sqrt (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (by positivity)
      field_simp
      rw [Real.sq_sqrt zero_le_two]
      ring
    calc
      1 / (2 * Real.sqrt 2 * ((n - 1).factorial : ℝ)) *
          (1 / Real.sqrt (2 * n * (2 * n + 1))) *
          (1 - 2 * ((Nat.choose (2 * n - 2) (n - 1) : ℝ))⁻¹)
          ≤ (1 / (2 * Real.sqrt 2 * ((n - 1).factorial : ℝ)) *
              (1 / Real.sqrt (2 * n * (2 * n + 1))) *
              (1 - 2 * ((Nat.choose (2 * n - 2) (n - 1) : ℝ))⁻¹)) *
              (Real.sqrt (2 * (n : ℝ) * (2 * (n : ℝ) - 1)) / (2 * (n : ℝ) - 1)) :=
            le_mul_of_one_le_right (by positivity) (one_le_sqrt_two_mul_div_two_mul_sub_one hn)
      _ = (1 / (4 * (((n - 1).factorial : ℝ) ^ 2)) *
            (1 / ((2 * n - 1) * Real.sqrt (2 * n * (2 * n + 1)))) *
            (1 - 2 * ((Nat.choose (2 * n - 2) (n - 1) : ℝ))⁻¹)) / S.hilbertSchmidtNorm :=
          hquot_eq.symm
      _ ≤ (S ^ 2).hilbertSchmidtNorm / S.hilbertSchmidtNorm := hdiv_ge
      _ ≤ ‖S‖ := hilbertSchmidtNorm_sq_div_hilbertSchmidtNorm_le_opNorm hb
          (imaginaryPart_volterraL2CLM_pow_ne_zero hn)

end GeneralOperatorNormBounds

section AsymptoticRemarks

/-- **Remark (ii) of Section 3** (`arXiv:2402.09287v4`, lines 587–593): two-sided asymptotic bounds
for $n! \|\mathrm{Re}(V^n)\|$ showing $n! \|\mathrm{Re}(V^n)\| = \Theta(1)$ as $n \to \infty$. -/
theorem factorial_mul_opNorm_realPart_volterraPow_asymptotic {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (2 * Real.sqrt 2 * Real.sqrt (2 * n * (2 * n + 1))) ≤
      (n.factorial : ℝ) *
        ‖(ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ ∧
    (n.factorial : ℝ) *
        ‖(ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ ≤
      (n : ℝ) / (Real.sqrt 2 * Real.sqrt (2 * n * (2 * n - 1))) := by
  obtain ⟨hlow, hhigh⟩ := opNorm_realPart_volterraPow_bounds hn
  have hfac_eq : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    have hnat : n.factorial = n * (n - 1).factorial :=
      (Nat.mul_factorial_pred (Nat.pos_iff_ne_zero.mp hn)).symm
    exact_mod_cast hnat
  have hfac_ne : (((n - 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_nonneg : (0 : ℝ) ≤ (n.factorial : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hlow hfac_nonneg
    have hlhs : (n.factorial : ℝ) * (1 / (2 * Real.sqrt 2 * ((n - 1).factorial : ℝ)) *
        (1 / Real.sqrt (2 * n * (2 * n + 1)))) =
        (n : ℝ) / (2 * Real.sqrt 2 * Real.sqrt (2 * n * (2 * n + 1))) := by
      rw [hfac_eq]
      field_simp
    rwa [hlhs] at hmul
  · have hmul := mul_le_mul_of_nonneg_left hhigh hfac_nonneg
    have hrhs : (n.factorial : ℝ) * (1 / (Real.sqrt 2 * ((n - 1).factorial : ℝ)) *
        (1 / Real.sqrt (2 * n * (2 * n - 1)))) =
        (n : ℝ) / (Real.sqrt 2 * Real.sqrt (2 * n * (2 * n - 1))) := by
      rw [hfac_eq]
      field_simp
    rwa [hrhs] at hmul

private lemma self_le_centralBinom : ∀ m : ℕ, m ≤ Nat.choose (2 * m) m
  | 0 => Nat.zero_le _
  | m + 1 => by
    have h1 : 2 * (m + 1) = (2 * m) + 1 + 1 := by omega
    rw [h1, Nat.choose_succ_succ]
    have h2 : Nat.choose (2 * m) m ≤ Nat.choose (2 * m + 1) m :=
      Nat.choose_le_choose m (by omega)
    have h3 : 1 ≤ Nat.choose (2 * m + 1) m.succ := Nat.choose_pos (by omega)
    have ih := self_le_centralBinom m
    omega

/-- **Remark (i) of Section 3** (`arXiv:2402.09287v4`, lines 578–585): the reciprocal central
binomial coefficient $\binom{2n - 2}{n - 1}^{-1}$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_centralBinom_inv_zero :
    Tendsto (fun n : ℕ ↦ ((Nat.choose (2 * n - 2) (n - 1) : ℝ))⁻¹) atTop (nhds 0) := by
  have hshift : Tendsto (fun n : ℕ ↦ ((n : ℝ) + (-1 : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hshift
    (Eventually.of_forall fun n ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hge_nat : n - 1 ≤ Nat.choose (2 * n - 2) (n - 1) := by
    have h2m : 2 * (n - 1) = 2 * n - 2 := by omega
    simpa only [h2m] using self_le_centralBinom (n - 1)
  have hge_real : (n : ℝ) + (-1 : ℝ) ≤ (Nat.choose (2 * n - 2) (n - 1) : ℝ) := by
    have hc : ((n - 1 : ℕ) : ℝ) ≤ (Nat.choose (2 * n - 2) (n - 1) : ℝ) := by
      exact_mod_cast hge_nat
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hc
    linarith
  have hpos_real : (0 : ℝ) < (n : ℝ) + (-1 : ℝ) := by
    have hn' : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2
    linarith
  exact inv_anti₀ hpos_real hge_real

end AsymptoticRemarks

end Papers.arxiv_2402_09287
