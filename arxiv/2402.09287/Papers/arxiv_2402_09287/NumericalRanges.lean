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

public import Papers.arxiv_2402_09287.SmallPowerEigenvalues
public import Papers.arxiv_2402_09287.SpectralProperties

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Numerical Ranges of Real and Imaginary Parts of Volterra Powers and Accretivity

This module formalizes Section 4 (`\label{S:numranges}`) of Ransford and Tsedenbayar
(`arXiv:2402.09287v4`), excluding Theorem `\ref{T:accretive}`:
- Table `\ref{Tb:nr}`: exact numerical ranges of $\mathrm{Re}(V^n)$ and $\mathrm{Im}(V^n)$ for
  small powers ($n = 1, 2, 3, 4$).
- Theorem `\ref{T:nr}`: general inclusions
  $[-(n - 1)/(3(n + 3)(n + 1)!), \|\mathrm{Re}(V^n)\|] \subseteq W(\mathrm{Re}(V^n))
  \subseteq [-\|\mathrm{Re}(V^n)\|, \|\mathrm{Re}(V^n)\|]$ and
  $W(\mathrm{Im}(V^n)) = [-\|\mathrm{Im}(V^n)\|, \|\mathrm{Im}(V^n)\|]$ for all $n \ge 1$.
- Accretivity of $V$ and the corollary that $V^n$ is neither accretive nor dissipative for
  $n \ge 2$.

## Main declarations

- `Papers.«arxiv-2402.09287».numericalRange_realPart_volterra`,
  `Papers.«arxiv-2402.09287».numericalRange_imaginaryPart_volterra`,
  `Papers.«arxiv-2402.09287».numericalRange_realPart_volterraSq`,
  `Papers.«arxiv-2402.09287».numericalRange_imaginaryPart_volterraSq`,
  `Papers.«arxiv-2402.09287».numericalRange_realPart_volterraCube`,
  `Papers.«arxiv-2402.09287».numericalRange_imaginaryPart_volterraPowFour`:
  exact numerical ranges in Table `\ref{Tb:nr}`.
- `Papers.«arxiv-2402.09287».numericalRange_realPart_volterraPow_bounds`,
  `Papers.«arxiv-2402.09287».numericalRange_imaginaryPart_volterraPow`:
  numerical range inclusions and equalities for general $n \ge 1$ (Theorem `\ref{T:nr}`).
- `Papers.«arxiv-2402.09287».isAccretive_volterraL2CLM`,
  `Papers.«arxiv-2402.09287».not_isAccretive_volterraL2CLM_pow`,
  `Papers.«arxiv-2402.09287».not_isDissipative_volterraL2CLM_pow`:
  accretivity of $V$ and failure of accretivity and dissipativity for $V^n$ ($n \ge 2$).

## Source correspondence

- `paper_v4.tex` (`arXiv:2402.09287v4`), Section 4
  (`\label{S:numranges}`):
  - Table `\ref{Tb:nr}` (lines 614–631):
    `numericalRange_realPart_volterra`, `numericalRange_imaginaryPart_volterra`,
    `numericalRange_realPart_volterraSq`, `numericalRange_imaginaryPart_volterraSq`,
    `numericalRange_realPart_volterraCube`, `numericalRange_imaginaryPart_volterraPowFour`
  - Theorem `\ref{T:nr}` (lines 635–668):
    `numericalRange_realPart_volterraPow_bounds`, `numericalRange_imaginaryPart_volterraPow`
  - Accretivity of $V$ and Corollary (lines 674–684):
    `isAccretive_volterraL2CLM`, `not_isAccretive_volterraL2CLM_pow`,
    `not_isDissipative_volterraL2CLM_pow`
-/

public section

noncomputable section

namespace Papers.arxiv_2402_09287

open ComplexStarModule ContinuousLinearMap Filter MeasureTheory Set intervalIntegral
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

section Helpers

private lemma unitIccMeasure_eq_nr : unitIccMeasure = volume.restrict (Icc (0 : ℝ) 1) := rfl

private lemma ae_mem_unitIcc_nr : ∀ᵐ x ∂unitIccMeasure, x ∈ Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

private lemma integral_unitIcc_nr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) : ∫ x, g x ∂unitIccMeasure = ∫ x in (0 : ℝ)..(1 : ℝ), g x := by
  rw [unitIccMeasure_eq_nr, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

private lemma intervalIntegral_congr_ae_unitIcc_nr {g₁ g₂ : ℝ → ℂ}
    (hae : g₁ =ᵐ[unitIccMeasure] g₂) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : ∫ t in a..b, g₁ t = ∫ t in a..b, g₂ t :=
  intervalIntegral.integral_congr_ae (((ae_restrict_iff' measurableSet_Icc).mp hae).mono
    fun _ ht hmem ↦ ht ((uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)) hmem))

private lemma re_inner_realPart_coe_nr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) (x : E) :
    (⟪x, (ℜ T : E →L[ℂ] E) x⟫_ℂ).re = (⟪x, T x⟫_ℂ).re := by
  rw [realPart_coe_eq, smul_apply, add_apply, inner_smul_right, inner_add_right,
    adjoint_inner_right, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    Complex.add_re, ← inner_conj_symm (T x) x, Complex.conj_re]
  ring

private lemma mem_numericalRange_of_hasEigenvalue_real_nr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {S : E →L[ℂ] E} {r : ℝ}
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

private lemma memLp_linearTestPoly :
    MemLp (fun x : ℝ ↦ ((1 - 2 * x : ℝ) : ℂ)) 2 unitIccMeasure := by
  have hcont : Continuous (fun x : ℝ ↦ ((1 - 2 * x : ℝ) : ℂ)) := by fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable C (ae_mem_unitIcc_nr.mono fun x hx ↦ hC x hx)

private def linearTestPolyLp : Lp ℂ 2 unitIccMeasure :=
  memLp_linearTestPoly.toLp (fun x : ℝ ↦ ((1 - 2 * x : ℝ) : ℂ))

private lemma coeFn_linearTestPolyLp :
    (linearTestPolyLp : ℝ → ℂ) =ᵐ[unitIccMeasure] fun x : ℝ ↦ ((1 - 2 * x : ℝ) : ℂ) :=
  memLp_linearTestPoly.coeFn_toLp

private lemma inner_linearTestPolyLp_self :
    ⟪linearTestPolyLp, linearTestPolyLp⟫_ℂ = ((1 / 3 : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have hae : (fun x : ℝ ↦ ⟪linearTestPolyLp x, linearTestPolyLp x⟫_ℂ) =ᵐ[unitIccMeasure]
      fun x : ℝ ↦ (((1 - 2 * x) ^ 2 : ℝ) : ℂ) := by
    filter_upwards [coeFn_linearTestPolyLp] with x hx
    rw [hx, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq]
  rw [integral_congr_ae hae, integral_unitIcc_nr, intervalIntegral.integral_ofReal]
  congr 1
  have hexp : (fun x : ℝ ↦ (1 - 2 * x) ^ 2) =
      fun x : ℝ ↦ (1 : ℝ) + ((-4 : ℝ) * x ^ 1 + (4 : ℝ) * x ^ 2) := by
    ext x; ring
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ (-4 : ℝ) * x ^ 1) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ (-4 : ℝ) * x ^ 1).intervalIntegrable 0 1
  have hint3 : IntervalIntegrable (fun x : ℝ ↦ (4 : ℝ) * x ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ (4 : ℝ) * x ^ 2).intervalIntegrable 0 1
  rw [hexp, intervalIntegral.integral_add hint1 (hint2.add hint3),
    intervalIntegral.integral_add hint2 hint3, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  norm_num

private lemma norm_sq_linearTestPolyLp : ‖linearTestPolyLp‖ ^ 2 = 1 / 3 := by
  have h := inner_linearTestPolyLp_self
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at h
  exact Complex.ofReal_injective h

private lemma linearTestPolyLp_ne_zero : linearTestPolyLp ≠ 0 := by
  intro h0
  have h := norm_sq_linearTestPolyLp
  rw [h0, norm_zero] at h
  norm_num at h

private lemma integral_sub_pow_zero_right (k : ℕ) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, (x - t) ^ k = x ^ (k + 1) / (k + 1 : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ k) x, sub_self, sub_zero,
    integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]

private lemma coeFn_volterraL2CLM_pow_linearTestPolyLp {n : ℕ} (hn : 1 ≤ n) :
    ((volterraL2CLM ℂ ^ n) linearTestPolyLp : ℝ → ℂ) =ᵐ[unitIccMeasure]
      fun x : ℝ ↦ ((x ^ n / (n.factorial : ℝ) -
        2 * x ^ (n + 1) / ((n + 1).factorial : ℝ) : ℝ) : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  filter_upwards [coeFn_volterraL2CLM_pow (𝕜 := ℂ) hn linearTestPolyLp, ae_mem_unitIcc_nr]
    with x hx hxIcc
  rw [hx, Nat.succ_sub_one]
  have hcongr :
      ∫ t in (0 : ℝ)..x, (((x - t) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * linearTestPolyLp t =
      ∫ t in (0 : ℝ)..x,
        (((x - t) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * ((1 - 2 * t : ℝ) : ℂ) :=
    intervalIntegral_congr_ae_unitIcc_nr
      (coeFn_linearTestPolyLp.mono fun t ht ↦ by rw [ht]) ⟨le_rfl, zero_le_one⟩ hxIcc
  refine hcongr.trans ?_
  have hrewrite :
      (fun t : ℝ ↦ (((x - t) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * ((1 - 2 * t : ℝ) : ℂ)) =
        fun t : ℝ ↦ ((((1 - 2 * x) / (m.factorial : ℝ)) * (x - t) ^ m +
          (2 / (m.factorial : ℝ)) * (x - t) ^ (m + 1) : ℝ) : ℂ) := by
    ext t
    rw [← Complex.ofReal_mul]
    congr 1
    rw [pow_succ]
    ring
  rw [hrewrite, intervalIntegral.integral_ofReal]
  congr 1
  have h1 : IntervalIntegrable (fun t : ℝ ↦ ((1 - 2 * x) / (m.factorial : ℝ)) * (x - t) ^ m)
      volume 0 x :=
    (by fun_prop : Continuous fun t : ℝ ↦
      ((1 - 2 * x) / (m.factorial : ℝ)) * (x - t) ^ m).intervalIntegrable 0 x
  have h2 : IntervalIntegrable (fun t : ℝ ↦ (2 / (m.factorial : ℝ)) * (x - t) ^ (m + 1))
      volume 0 x :=
    (by fun_prop : Continuous fun t : ℝ ↦
      (2 / (m.factorial : ℝ)) * (x - t) ^ (m + 1)).intervalIntegrable 0 x
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sub_pow_zero_right m x,
    integral_sub_pow_zero_right (m + 1) x]
  have hfac1 : ((m + 1).factorial : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac2 : ((m + 2).factorial : ℝ) = (m + 2 : ℝ) * ((m + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [hfac2, hfac1]
  field_simp [hm1, hm2, hmf]
  push_cast
  ring

private lemma re_inner_linearTestPolyLp_realPart_volterraPow {n : ℕ} (hn : 1 ≤ n) :
    (⟪linearTestPolyLp,
      (ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
        linearTestPolyLp⟫_ℂ).re =
      -(n - 1 : ℝ) / ((n + 3 : ℝ) * ((n + 1).factorial : ℝ)) := by
  rw [re_inner_realPart_coe_nr, L2.inner_def]
  have hae : (fun x : ℝ ↦ ⟪linearTestPolyLp x,
      ((volterraL2CLM ℂ ^ n) linearTestPolyLp : ℝ → ℂ) x⟫_ℂ) =ᵐ[unitIccMeasure]
      fun x : ℝ ↦
        (((1 / (n.factorial : ℝ)) * x ^ n -
          (2 / (n.factorial : ℝ) + 2 / ((n + 1).factorial : ℝ)) * x ^ (n + 1) +
          (4 / ((n + 1).factorial : ℝ)) * x ^ (n + 2) : ℝ) : ℂ) := by
    filter_upwards [coeFn_linearTestPolyLp, coeFn_volterraL2CLM_pow_linearTestPolyLp hn]
      with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [pow_succ x n, pow_succ x (n + 1)]
    ring
  rw [integral_congr_ae hae, integral_unitIcc_nr, intervalIntegral.integral_ofReal,
    Complex.ofReal_re]
  have h1 : IntervalIntegrable (fun x : ℝ ↦ (1 / (n.factorial : ℝ)) * x ^ n) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ (1 / (n.factorial : ℝ)) * x ^ n).intervalIntegrable 0 1
  have h2 : IntervalIntegrable
      (fun x : ℝ ↦ (2 / (n.factorial : ℝ) + 2 / ((n + 1).factorial : ℝ)) * x ^ (n + 1))
      volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦
      (2 / (n.factorial : ℝ) + 2 / ((n + 1).factorial : ℝ)) * x ^ (n + 1)).intervalIntegrable 0 1
  have h3 : IntervalIntegrable
      (fun x : ℝ ↦ (4 / ((n + 1).factorial : ℝ)) * x ^ (n + 2)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦
      (4 / ((n + 1).factorial : ℝ)) * x ^ (n + 2)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero n), zero_pow (Nat.succ_ne_zero (n + 1)),
    zero_pow (Nat.succ_ne_zero (n + 2)), sub_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hfac : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hfac]
  field_simp [hn1, hn2, hn3, hnf]
  ring

private lemma realPart_volterra_apply_linearTestPolyLp :
    (ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
      linearTestPolyLp = 0 := by
  have hop : (ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) =
      (ℜ (volterraL2CLM ℂ ^ 1) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) := by simp
  rw [hop]
  refine Lp.ext ?_
  filter_upwards [coeFn_realPart_volterraL2CLM_pow le_rfl linearTestPolyLp,
    Lp.coeFn_zero ℂ 2 unitIccMeasure] with x hx h0
  rw [hx, h0, Pi.zero_apply]
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    Complex.ofReal_one, one_mul]
  rw [intervalIntegral_congr_ae_unitIcc_nr coeFn_linearTestPolyLp ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩, intervalIntegral.integral_ofReal]
  have heq : (fun t : ℝ ↦ 1 - 2 * t) = fun t : ℝ ↦ (1 : ℝ) + (-2 : ℝ) * t ^ 1 := by ext t; ring
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (-2 : ℝ) * t ^ 1) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ (-2 : ℝ) * t ^ 1).intervalIntegrable 0 1
  rw [heq, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num

private lemma coth_mul_inv_eq_one_unique {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (h₁ : Real.cosh t₁ / Real.sinh t₁ / t₁ = 1)
    (h₂ : Real.cosh t₂ / Real.sinh t₂ / t₂ = 1) : t₁ = t₂ := by
  set g : ℝ → ℝ := fun x ↦ Real.cosh x - x * Real.sinh x
  have hg_cont : ContinuousOn g (Ici 0) := by dsimp only [g]; fun_prop
  have hg_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (-x * Real.cosh x) x := fun x _ ↦ by
    dsimp only [g]
    convert (Real.hasDerivAt_cosh x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_sinh x)) using 1
    · rfl
    · simp only [id_eq]; ring
  have hg_anti : StrictAntiOn g (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hg_cont fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hg_deriv x hx).deriv]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hx) (Real.cosh_pos x)
  have hg_root : ∀ {t : ℝ}, 0 < t → Real.cosh t / Real.sinh t / t = 1 → g t = 0 := by
    intro t ht hct
    have hsinh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
    rw [div_eq_iff ht.ne', div_eq_iff hsinh.ne', one_mul] at hct
    dsimp only [g]; linarith
  exact hg_anti.injOn ht₁.le ht₂.le ((hg_root ht₁ h₁).trans (hg_root ht₂ h₂).symm)

end Helpers

section TableNr

/-- **Table `\ref{Tb:nr}` ($n = 1$, real part)** (`arXiv:2402.09287v4`, Section 4):
$W(\mathrm{Re}(V)) = [0, 1/2]$. -/
theorem numericalRange_realPart_volterra :
    (ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure).numericalRange =
      Complex.ofReal '' Set.Icc 0 (1 / 2) := by
  set S : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    (ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
  have hop : S = (ℜ (volterraL2CLM ℂ ^ 1) :
      Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) := by simp [S]
  have hSc : IsCompactOperator S := by
    rw [hop]; exact isCompactOperator_realPart_volterraL2CLM_pow le_rfl
  have h0 : Module.End.HasEigenvalue (S : Module.End ℂ (Lp ℂ 2 unitIccMeasure))
      ((0 : ℝ) : ℂ) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector
      ⟨?_, linearTestPolyLp_ne_zero⟩
    rw [Module.End.mem_eigenspace_iff]
    change S linearTestPolyLp = ((0 : ℝ) : ℂ) • linearTestPolyLp
    simp [S, realPart_volterra_apply_linearTestPolyLp]
  have hhalf : Module.End.HasEigenvalue (S : Module.End ℂ (Lp ℂ 2 unitIccMeasure))
      ((1 / 2 : ℝ) : ℂ) := by
    have hmem : (1 / 2 : ℂ) ∈ ({(1 / 2 : ℂ)} : Set ℂ) := Set.mem_singleton _
    rw [← nonZero_eigenvalues_realPart_volterra] at hmem
    simpa [S] using hmem.2
  refine numericalRange_eq_Icc_of_eigenvalues_bounds hSc (isSelfAdjoint_realPart_coe _)
    (by norm_num) h0 hhalf fun μ hμ ↦ ?_
  by_cases hμ0 : μ = 0
  · subst hμ0; norm_num
  · have hmem : μ ∈ {ν : ℂ | ν ≠ 0 ∧ Module.End.HasEigenvalue
        (S : Module.End ℂ (Lp ℂ 2 unitIccMeasure)) ν} := ⟨hμ0, hμ⟩
    change μ ∈ {ν : ℂ | ν ≠ 0 ∧ Module.End.HasEigenvalue
      ((ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) ν} at hmem
    rw [nonZero_eigenvalues_realPart_volterra, Set.mem_singleton_iff] at hmem
    subst hmem; norm_num

/-- **Table `\ref{Tb:nr}` ($n = 1$, imaginary part)** (`arXiv:2402.09287v4`, Section 4):
$W(\mathrm{Im}(V)) = [-1/\pi, 1/\pi]$. -/
theorem numericalRange_imaginaryPart_volterra :
    (ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure).numericalRange =
      Complex.ofReal '' Set.Icc (-1 / Real.pi) (1 / Real.pi) := by
  set S : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    (ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
  have hop : S = (ℑ (volterraL2CLM ℂ ^ 1) :
      Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) := by simp [S]
  have hSc : IsCompactOperator S := by
    rw [hop]; exact isCompactOperator_imaginaryPart_volterraL2CLM_pow le_rfl
  have ha : Module.End.HasEigenvalue (S : Module.End ℂ (Lp ℂ 2 unitIccMeasure))
      ((-1 / Real.pi : ℝ) : ℂ) := by
    change Module.End.HasEigenvalue
      ((ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) _
    rw [hasEigenvalue_imaginaryPart_volterra_iff]
    refine ⟨-1, ?_⟩
    congr 1; push_cast; ring
  have hb : Module.End.HasEigenvalue (S : Module.End ℂ (Lp ℂ 2 unitIccMeasure))
      ((1 / Real.pi : ℝ) : ℂ) := by
    change Module.End.HasEigenvalue
      ((ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) _
    rw [hasEigenvalue_imaginaryPart_volterra_iff]
    refine ⟨0, ?_⟩
    congr 1; push_cast; ring
  have hpi : 0 < Real.pi := Real.pi_pos
  have hab : -1 / Real.pi ≤ 1 / Real.pi := by
    have hpos : 0 < 1 / Real.pi := by positivity
    rw [show -1 / Real.pi = -(1 / Real.pi) by ring]
    linarith
  refine numericalRange_eq_Icc_of_eigenvalues_bounds hSc (isSelfAdjoint_imaginaryPart_coe _)
    hab ha hb fun μ hμ ↦ ?_
  change Module.End.HasEigenvalue
    ((ℑ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
      Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ at hμ
  rw [hasEigenvalue_imaginaryPart_volterra_iff] at hμ
  obtain ⟨k, rfl⟩ := hμ
  simp only [Complex.ofReal_re]
  rcases le_or_gt (0 : ℤ) k with hk | hk
  · have hk1 : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast (show (1 : ℤ) ≤ 2 * k + 1 by omega)
    have hden : Real.pi ≤ (2 * (k : ℝ) + 1) * Real.pi := by nlinarith
    have hle : 1 / ((2 * (k : ℝ) + 1) * Real.pi) ≤ 1 / Real.pi :=
      one_div_le_one_div_of_le hpi hden
    have hpos : 0 ≤ 1 / ((2 * (k : ℝ) + 1) * Real.pi) := by positivity
    have hneg : -1 / Real.pi ≤ 0 := by
      rw [show -1 / Real.pi = -(1 / Real.pi) by ring]
      linarith [show 0 < 1 / Real.pi by positivity]
    exact ⟨hneg.trans hpos, hle⟩
  · have hk1 : 2 * (k : ℝ) + 1 ≤ (-1 : ℝ) := by
      exact_mod_cast (show 2 * k + 1 ≤ (-1 : ℤ) by omega)
    have hden : Real.pi ≤ -(2 * (k : ℝ) + 1) * Real.pi := by nlinarith
    have hge : -1 / Real.pi ≤ 1 / ((2 * (k : ℝ) + 1) * Real.pi) := by
      have heq : 1 / ((2 * (k : ℝ) + 1) * Real.pi) = -(1 / (-(2 * (k : ℝ) + 1) * Real.pi)) := by
        rw [one_div, one_div, neg_inv]
        congr 1; ring
      rw [show -1 / Real.pi = -(1 / Real.pi) by ring, heq]
      exact neg_le_neg (one_div_le_one_div_of_le hpi hden)
    have hneg : 1 / ((2 * (k : ℝ) + 1) * Real.pi) ≤ 0 := by
      have : (2 * (k : ℝ) + 1) * Real.pi ≤ 0 := by nlinarith
      exact div_nonpos_of_nonneg_of_nonpos zero_le_one this
    exact ⟨hge, hneg.trans (by positivity)⟩

/-- **Table `\ref{Tb:nr}` ($n = 2$, real part)** (`arXiv:2402.09287v4`, Section 4):
$W(\mathrm{Re}(V^2)) = [-1/\pi^2, 1/(4\rho^2)]$ where $\rho > 0$ satisfies $\coth \rho = \rho$. -/
theorem numericalRange_realPart_volterraSq {ρ : ℝ} (hρ : 0 < ρ)
    (hcoth : Real.cosh ρ / Real.sinh ρ = ρ) :
    (ℜ (volterraL2CLM ℂ ^ 2) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure).numericalRange =
      Complex.ofReal '' Set.Icc (-1 / Real.pi ^ 2) (1 / (4 * ρ ^ 2)) := by
  set S : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    (ℜ (volterraL2CLM ℂ ^ 2) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
  have hSc : IsCompactOperator S := isCompactOperator_realPart_volterraL2CLM_pow (by norm_num)
  have ha : Module.End.HasEigenvalue (S : Module.End ℂ (Lp ℂ 2 unitIccMeasure))
      ((-1 / Real.pi ^ 2 : ℝ) : ℂ) := by
    change Module.End.HasEigenvalue
      ((ℜ (volterraL2CLM ℂ ^ 2) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) _
    rw [hasEigenvalue_realPart_volterraSq_iff]
    right; right
    refine ⟨0, ?_⟩
    congr 1; push_cast; ring
  have hb : Module.End.HasEigenvalue (S : Module.End ℂ (Lp ℂ 2 unitIccMeasure))
      ((1 / (4 * ρ ^ 2) : ℝ) : ℂ) := by
    change Module.End.HasEigenvalue
      ((ℜ (volterraL2CLM ℂ ^ 2) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) _
    rw [hasEigenvalue_realPart_volterraSq_iff]
    left
    refine ⟨ρ, hρ, ?_, rfl⟩
    rw [hcoth, div_self hρ.ne']
  have hpi : 0 < Real.pi := Real.pi_pos
  have hab : -1 / Real.pi ^ 2 ≤ 1 / (4 * ρ ^ 2) := by
    have h1 : -1 / Real.pi ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    exact h1.trans (by positivity)
  refine numericalRange_eq_Icc_of_eigenvalues_bounds hSc (isSelfAdjoint_realPart_coe _)
    hab ha hb fun μ hμ ↦ ?_
  change Module.End.HasEigenvalue
    ((ℜ (volterraL2CLM ℂ ^ 2) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
      Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ at hμ
  rw [hasEigenvalue_realPart_volterraSq_iff] at hμ
  rcases hμ with ⟨t, ht, hct, rfl⟩ | ⟨t, ht, hcot, rfl⟩ | ⟨k, rfl⟩
  · have htρ : t = ρ :=
      coth_mul_inv_eq_one_unique ht hρ hct (by rw [hcoth, div_self hρ.ne'])
    subst htρ
    simp only [Complex.ofReal_re]
    exact ⟨hab, le_rfl⟩
  · simp only [Complex.ofReal_re]
    have hsin_ne : Real.sin t ≠ 0 := fun hs0 ↦ by
      rw [hs0, div_zero, zero_div] at hcot; norm_num at hcot
    have hlin : Real.cos t = -t * Real.sin t := by
      rw [div_eq_iff ht.ne', div_eq_iff hsin_ne] at hcot; linarith
    have ht_gt : Real.pi / 2 < t := by
      by_contra hle
      push Not at hle
      have hsin_pos : 0 < Real.sin t :=
        Real.sin_pos_of_pos_of_lt_pi ht (by linarith)
      have hcos_nonneg : 0 ≤ Real.cos t :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩
      nlinarith
    have hden : Real.pi ^ 2 ≤ 4 * t ^ 2 := by nlinarith
    have hle : 1 / (4 * t ^ 2) ≤ 1 / Real.pi ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hpi) hden
    have hge : -1 / Real.pi ^ 2 ≤ -1 / (4 * t ^ 2) := by
      rw [show -1 / Real.pi ^ 2 = -(1 / Real.pi ^ 2) by ring,
        show -1 / (4 * t ^ 2) = -(1 / (4 * t ^ 2)) by ring]
      exact neg_le_neg hle
    have hneg : -1 / (4 * t ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    exact ⟨hge, hneg.trans (by positivity)⟩
  · simp only [Complex.ofReal_re]
    have hk_sq : (1 : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by
      have habs : (1 : ℝ) ≤ |(2 * (k : ℝ) + 1)| := by
        exact_mod_cast Int.one_le_abs (show (2 * k + 1 : ℤ) ≠ 0 by omega)
      nlinarith [abs_nonneg (2 * (k : ℝ) + 1), sq_abs (2 * (k : ℝ) + 1)]
    have hden : Real.pi ^ 2 ≤ ((2 * (k : ℝ) + 1) ^ 2) * Real.pi ^ 2 := by
      nlinarith [sq_pos_of_pos hpi]
    have hle : 1 / (((2 * (k : ℝ) + 1) ^ 2) * Real.pi ^ 2) ≤ 1 / Real.pi ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hpi) hden
    have hge : -1 / Real.pi ^ 2 ≤ -1 / (((2 * (k : ℝ) + 1) ^ 2) * Real.pi ^ 2) := by
      rw [show -1 / Real.pi ^ 2 = -(1 / Real.pi ^ 2) by ring,
        show -1 / (((2 * (k : ℝ) + 1) ^ 2) * Real.pi ^ 2) =
          -(1 / (((2 * (k : ℝ) + 1) ^ 2) * Real.pi ^ 2)) by ring]
      exact neg_le_neg hle
    have hneg : -1 / (((2 * (k : ℝ) + 1) ^ 2) * Real.pi ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    exact ⟨hge, hneg.trans (by positivity)⟩

/-- **Table `\ref{Tb:nr}` ($n = 2$, imaginary part)** (`arXiv:2402.09287v4`, Section 4):
$W(\mathrm{Im}(V^2)) = [-\sqrt{3}/12, \sqrt{3}/12]$. -/
theorem numericalRange_imaginaryPart_volterraSq :
    (ℑ (volterraL2CLM ℂ ^ 2) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure).numericalRange =
      Complex.ofReal '' Set.Icc (-Real.sqrt 3 / 12) (Real.sqrt 3 / 12) := by
  set S : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    (ℑ (volterraL2CLM ℂ ^ 2) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
  have hSc : IsCompactOperator S := isCompactOperator_imaginaryPart_volterraL2CLM_pow (by norm_num)
  have ha : Module.End.HasEigenvalue (S : Module.End ℂ (Lp ℂ 2 unitIccMeasure))
      ((-Real.sqrt 3 / 12 : ℝ) : ℂ) := by
    have hmem : ((-Real.sqrt 3 / 12 : ℝ) : ℂ) ∈
        ({((Real.sqrt 3 / 12 : ℝ) : ℂ), ((-Real.sqrt 3 / 12 : ℝ) : ℂ)} : Set ℂ) :=
      Set.mem_insert_of_mem _ (Set.mem_singleton _)
    rw [← nonZero_eigenvalues_imaginaryPart_volterraSq] at hmem
    simpa [S] using hmem.2
  have hb : Module.End.HasEigenvalue (S : Module.End ℂ (Lp ℂ 2 unitIccMeasure))
      ((Real.sqrt 3 / 12 : ℝ) : ℂ) := by
    have hmem : ((Real.sqrt 3 / 12 : ℝ) : ℂ) ∈
        ({((Real.sqrt 3 / 12 : ℝ) : ℂ), ((-Real.sqrt 3 / 12 : ℝ) : ℂ)} : Set ℂ) :=
      Set.mem_insert _ _
    rw [← nonZero_eigenvalues_imaginaryPart_volterraSq] at hmem
    simpa [S] using hmem.2
  have hab : -Real.sqrt 3 / 12 ≤ Real.sqrt 3 / 12 := by linarith [Real.sqrt_nonneg 3]
  refine numericalRange_eq_Icc_of_eigenvalues_bounds hSc (isSelfAdjoint_imaginaryPart_coe _)
    hab ha hb fun μ hμ ↦ ?_
  by_cases hμ0 : μ = 0
  · subst hμ0; simp only [Complex.zero_re]; constructor <;> linarith [Real.sqrt_nonneg 3]
  · have hmem : μ ∈ {ν : ℂ | ν ≠ 0 ∧ Module.End.HasEigenvalue
        ((ℑ (volterraL2CLM ℂ ^ 2) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
          Module.End ℂ (Lp ℂ 2 unitIccMeasure)) ν} := ⟨hμ0, hμ⟩
    rw [nonZero_eigenvalues_imaginaryPart_volterraSq, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl <;> simp only [Complex.ofReal_re]
    · exact ⟨hab, le_rfl⟩
    · exact ⟨le_rfl, hab⟩

/-- **Table `\ref{Tb:nr}` ($n = 3$, real part)** (`arXiv:2402.09287v4`, Section 4):
$W(\mathrm{Re}(V^3)) = [-1/24, 1/48 + \sqrt{5}/80]$. -/
theorem numericalRange_realPart_volterraCube :
    (ℜ (volterraL2CLM ℂ ^ 3) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure).numericalRange =
      Complex.ofReal '' Set.Icc (-1 / 24) (1 / 48 + Real.sqrt 5 / 80) := by
  set S : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    (ℜ (volterraL2CLM ℂ ^ 3) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
  have hSc : IsCompactOperator S := isCompactOperator_realPart_volterraL2CLM_pow (by norm_num)
  have ha : Module.End.HasEigenvalue (S : Module.End ℂ (Lp ℂ 2 unitIccMeasure))
      ((-1 / 24 : ℝ) : ℂ) := by
    have hmem : (-1 / 24 : ℂ) ∈
        ({(-1 / 24 : ℂ), ((1 / 48 + Real.sqrt 5 / 80 : ℝ) : ℂ),
          ((1 / 48 - Real.sqrt 5 / 80 : ℝ) : ℂ)} : Set ℂ) := Set.mem_insert _ _
    rw [← nonZero_eigenvalues_realPart_volterraCube] at hmem
    simpa [S] using hmem.2
  have hb : Module.End.HasEigenvalue (S : Module.End ℂ (Lp ℂ 2 unitIccMeasure))
      ((1 / 48 + Real.sqrt 5 / 80 : ℝ) : ℂ) := by
    have hmem : ((1 / 48 + Real.sqrt 5 / 80 : ℝ) : ℂ) ∈
        ({(-1 / 24 : ℂ), ((1 / 48 + Real.sqrt 5 / 80 : ℝ) : ℂ),
          ((1 / 48 - Real.sqrt 5 / 80 : ℝ) : ℂ)} : Set ℂ) :=
      Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    rw [← nonZero_eigenvalues_realPart_volterraCube] at hmem
    simpa [S] using hmem.2
  have hsqrt5_nonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hsqrt5_le : Real.sqrt 5 ≤ 5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have hab : (-1 / 24 : ℝ) ≤ 1 / 48 + Real.sqrt 5 / 80 := by linarith
  refine numericalRange_eq_Icc_of_eigenvalues_bounds hSc (isSelfAdjoint_realPart_coe _)
    hab ha hb fun μ hμ ↦ ?_
  by_cases hμ0 : μ = 0
  · subst hμ0; simp only [Complex.zero_re]; constructor <;> linarith
  · have hmem : μ ∈ {ν : ℂ | ν ≠ 0 ∧ Module.End.HasEigenvalue
        ((ℜ (volterraL2CLM ℂ ^ 3) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
          Module.End ℂ (Lp ℂ 2 unitIccMeasure)) ν} := ⟨hμ0, hμ⟩
    rw [nonZero_eigenvalues_realPart_volterraCube, Set.mem_insert_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl
    · norm_num; linarith
    · simp only [Complex.ofReal_re]; exact ⟨hab, le_rfl⟩
    · simp only [Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩

/-- **Table `\ref{Tb:nr}` ($n = 4$, imaginary part)** (`arXiv:2402.09287v4`, Section 4):
$W(\mathrm{Im}(V^4)) = [-\sqrt{1575 + 84\sqrt{345}}/5040, \sqrt{1575 + 84\sqrt{345}}/5040]$. -/
theorem numericalRange_imaginaryPart_volterraPowFour :
    (ℑ (volterraL2CLM ℂ ^ 4) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure).numericalRange =
      Complex.ofReal '' Set.Icc
        (-Real.sqrt (1575 + 84 * Real.sqrt 345) / 5040)
        (Real.sqrt (1575 + 84 * Real.sqrt 345) / 5040) := by
  set S : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    (ℑ (volterraL2CLM ℂ ^ 4) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
  have hSc : IsCompactOperator S := isCompactOperator_imaginaryPart_volterraL2CLM_pow (by norm_num)
  have ha : Module.End.HasEigenvalue (S : Module.End ℂ (Lp ℂ 2 unitIccMeasure))
      ((-Real.sqrt (1575 + 84 * Real.sqrt 345) / 5040 : ℝ) : ℂ) := by
    have hmem : ((-Real.sqrt (1575 + 84 * Real.sqrt 345) / 5040 : ℝ) : ℂ) ∈
        ({((Real.sqrt (1575 + 84 * Real.sqrt 345) / 5040 : ℝ) : ℂ),
          ((-Real.sqrt (1575 + 84 * Real.sqrt 345) / 5040 : ℝ) : ℂ),
          ((Real.sqrt (1575 - 84 * Real.sqrt 345) / 5040 : ℝ) : ℂ),
          ((-Real.sqrt (1575 - 84 * Real.sqrt 345) / 5040 : ℝ) : ℂ)} : Set ℂ) :=
      Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    rw [← nonZero_eigenvalues_imaginaryPart_volterraPowFour] at hmem
    simpa [S] using hmem.2
  have hb : Module.End.HasEigenvalue (S : Module.End ℂ (Lp ℂ 2 unitIccMeasure))
      ((Real.sqrt (1575 + 84 * Real.sqrt 345) / 5040 : ℝ) : ℂ) := by
    have hmem : ((Real.sqrt (1575 + 84 * Real.sqrt 345) / 5040 : ℝ) : ℂ) ∈
        ({((Real.sqrt (1575 + 84 * Real.sqrt 345) / 5040 : ℝ) : ℂ),
          ((-Real.sqrt (1575 + 84 * Real.sqrt 345) / 5040 : ℝ) : ℂ),
          ((Real.sqrt (1575 - 84 * Real.sqrt 345) / 5040 : ℝ) : ℂ),
          ((-Real.sqrt (1575 - 84 * Real.sqrt 345) / 5040 : ℝ) : ℂ)} : Set ℂ) :=
      Set.mem_insert _ _
    rw [← nonZero_eigenvalues_imaginaryPart_volterraPowFour] at hmem
    simpa [S] using hmem.2
  have hr₁_nonneg : 0 ≤ Real.sqrt (1575 + 84 * Real.sqrt 345) / 5040 := by positivity
  have hr₂_nonneg : 0 ≤ Real.sqrt (1575 - 84 * Real.sqrt 345) / 5040 := by positivity
  have hr₂_le_r₁ : Real.sqrt (1575 - 84 * Real.sqrt 345) / 5040 ≤
      Real.sqrt (1575 + 84 * Real.sqrt 345) / 5040 := by
    refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num)
    linarith [Real.sqrt_nonneg 345]
  have hab : -Real.sqrt (1575 + 84 * Real.sqrt 345) / 5040 ≤
      Real.sqrt (1575 + 84 * Real.sqrt 345) / 5040 := by linarith
  refine numericalRange_eq_Icc_of_eigenvalues_bounds hSc (isSelfAdjoint_imaginaryPart_coe _)
    hab ha hb fun μ hμ ↦ ?_
  by_cases hμ0 : μ = 0
  · subst hμ0; simp only [Complex.zero_re]; exact ⟨by linarith, hr₁_nonneg⟩
  · have hmem : μ ∈ {ν : ℂ | ν ≠ 0 ∧ Module.End.HasEigenvalue
        ((ℑ (volterraL2CLM ℂ ^ 4) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
          Module.End ℂ (Lp ℂ 2 unitIccMeasure)) ν} := ⟨hμ0, hμ⟩
    rw [nonZero_eigenvalues_imaginaryPart_volterraPowFour, Set.mem_insert_iff,
      Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> simp only [Complex.ofReal_re]
    · exact ⟨hab, le_rfl⟩
    · exact ⟨le_rfl, hab⟩
    · exact ⟨by linarith, hr₂_le_r₁⟩
    · exact ⟨by linarith, by linarith⟩

end TableNr

section TheoremNrAndAccretivity

/-- **Theorem `\ref{T:nr}` (real part)** (`arXiv:2402.09287v4`, Section 4): for every $n \ge 1$,
$[-(n - 1)/(3(n + 3)(n + 1)!), \|\mathrm{Re}(V^n)\|] \subseteq W(\mathrm{Re}(V^n))
\subseteq [-\|\mathrm{Re}(V^n)\|, \|\mathrm{Re}(V^n)\|]$. -/
theorem numericalRange_realPart_volterraPow_bounds {n : ℕ} (hn : 1 ≤ n) :
    Complex.ofReal '' Set.Icc
      (-(n - 1 : ℝ) / (3 * (n + 3)) * (1 / ((n + 1).factorial : ℝ)))
      ‖(ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ ⊆
      (ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure).numericalRange ∧
    (ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure).numericalRange ⊆
      Complex.ofReal '' Set.Icc
        (-‖(ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖)
        ‖(ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ := by
  set S : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    (ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
  set a : ℝ := -(n - 1 : ℝ) / (3 * (n + 3)) * (1 / ((n + 1).factorial : ℝ))
  set a₀ : ℝ := -3 * (n - 1 : ℝ) / ((n + 3 : ℝ) * ((n + 1).factorial : ℝ))
  have hS_sa : IsSelfAdjoint S := isSelfAdjoint_realPart_coe _
  refine ⟨?_, fun z hz ↦ ?_⟩
  · have ha₀_mem : (a₀ : ℂ) ∈ S.numericalRange := by
      set f : Lp ℂ 2 unitIccMeasure := linearTestPolyLp
      have hf_ne : f ≠ 0 := linearTestPolyLp_ne_zero
      set u : Lp ℂ 2 unitIccMeasure := ((‖f‖⁻¹ : ℝ) : ℂ) • f
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf_ne)]
      have hquad : ⟪u, S u⟫_ℂ = (a₀ : ℂ) := by
        have him_u : (⟪u, S u⟫_ℂ).im = 0 :=
          (S.isSelfAdjoint_iff_im_eq_zero_on_numericalRange.mp hS_sa) _
            (S.inner_apply_self_mem_numericalRange hu)
        have hre_u : (⟪u, S u⟫_ℂ).re = a₀ := by
          have hscale : ⟪u, S u⟫_ℂ = (((‖f‖ ^ 2)⁻¹ : ℝ) : ℂ) * ⟪f, S f⟫_ℂ := by
            dsimp only [u]
            rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
            push_cast
            ring
          rw [hscale, Complex.re_ofReal_mul, norm_sq_linearTestPolyLp,
            re_inner_linearTestPolyLp_realPart_volterraPow hn]
          dsimp only [a₀]
          ring
        exact Complex.ext hre_u (by simp [him_u])
      rw [← hquad]
      exact S.inner_apply_self_mem_numericalRange hu
    have hb_mem : (‖S‖ : ℂ) ∈ S.numericalRange :=
      mem_numericalRange_of_hasEigenvalue_real_nr (hasEigenvalue_opNorm_realPart_volterraPow hn)
    have ha₀_le_a : a₀ ≤ a := by
      dsimp only [a₀, a]
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hterm_nonneg :
          0 ≤ ((n : ℝ) - 1) / (((n : ℝ) + 3) * ((n + 1).factorial : ℝ)) := by positivity
      have hdiff : a - a₀ = (8 / 3 : ℝ) *
          (((n : ℝ) - 1) / (((n : ℝ) + 3) * ((n + 1).factorial : ℝ))) := by
        dsimp only [a₀, a]
        have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
        have hfac : ((n + 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
        field_simp [hn3, hfac]
        ring
      linarith
    have ha_le_zero : a ≤ 0 := by
      dsimp only [a]
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn1) (by positivity)) (by positivity)
    have hab : a₀ ≤ ‖S‖ := (ha₀_le_a.trans ha_le_zero).trans (norm_nonneg S)
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ Set.Icc a₀ ‖S‖ := ⟨ha₀_le_a.trans ht.1, ht.2⟩
    rcases hab.eq_or_lt with h_eq | hlt
    · have hta : t = a₀ := le_antisymm (h_eq ▸ ht'.2) ht'.1
      rwa [hta]
    · set θ : ℝ := (t - a₀) / (‖S‖ - a₀)
      have hba : 0 < ‖S‖ - a₀ := sub_pos.mpr hlt
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht'.1) hba.le
      have hθ1 : 0 ≤ 1 - θ := by
        rw [sub_nonneg]
        exact (div_le_one hba).mpr (sub_le_sub_right ht'.2 a₀)
      have hcomb : (1 - θ) • (a₀ : ℂ) + θ • (‖S‖ : ℂ) = (t : ℂ) := by
        rw [Complex.real_smul, Complex.real_smul]
        norm_cast
        dsimp only [θ]
        field_simp [hba.ne']
        ring
      rw [← hcomb]
      exact S.convex_numericalRange ha₀_mem hb_mem hθ1 hθ0 (by ring)
  · have hzim : z.im = 0 := (S.isSelfAdjoint_iff_im_eq_zero_on_numericalRange.mp hS_sa) z hz
    have habs : |z.re| ≤ ‖S‖ :=
      (Complex.abs_re_le_norm z).trans (S.norm_le_opNorm_of_mem_numericalRange hz)
    exact ⟨z.re, abs_le.mp habs, Complex.ext rfl hzim.symm⟩

/-- **Theorem `\ref{T:nr}` (imaginary part)** (`arXiv:2402.09287v4`, Section 4):
for every $n \ge 1$, $W(\mathrm{Im}(V^n)) = [-\|\mathrm{Im}(V^n)\|, \|\mathrm{Im}(V^n)\|]$. -/
theorem numericalRange_imaginaryPart_volterraPow {n : ℕ} (hn : 1 ≤ n) :
    (ℑ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure).numericalRange =
      Complex.ofReal '' Set.Icc
        (-‖(ℑ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖)
        ‖(ℑ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ := by
  set S : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    (ℑ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
  have hSc : IsCompactOperator S := isCompactOperator_imaginaryPart_volterraL2CLM_pow hn
  have hS_sa : IsSelfAdjoint S := isSelfAdjoint_imaginaryPart_coe _
  have hS0 : S ≠ 0 := imaginaryPart_volterraL2CLM_pow_ne_zero hn
  obtain ⟨μ, -, habs, hμ⟩ :=
    exists_hasEigenvalue_norm_eq_opNorm_of_isCompact_of_isSelfAdjoint hSc hS_sa hS0
  have hneg_μ :
      Module.End.HasEigenvalue (S : Module.End ℂ (Lp ℂ 2 unitIccMeasure)) (-(μ : ℂ)) := by
    change Module.End.HasEigenvalue
      ((ℑ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) (-(μ : ℂ))
    rw [hasEigenvalue_imaginaryPart_volterraPow_neg_iff hn (μ : ℂ)]
    exact hμ
  have h_endpoints :
      Module.End.HasEigenvalue (S : Module.End ℂ (Lp ℂ 2 unitIccMeasure)) ((-‖S‖ : ℝ) : ℂ) ∧
      Module.End.HasEigenvalue (S : Module.End ℂ (Lp ℂ 2 unitIccMeasure)) ((‖S‖ : ℝ) : ℂ) := by
    rcases le_or_gt 0 μ with hnonneg | hneg
    · have hμ_eq : μ = ‖S‖ := by rwa [abs_of_nonneg hnonneg] at habs
      subst hμ_eq
      refine ⟨?_, hμ⟩
      simpa only [Complex.ofReal_neg] using hneg_μ
    · have hμ_eq : μ = -‖S‖ := by have h1 := abs_of_neg hneg; linarith
      subst hμ_eq
      refine ⟨hμ, ?_⟩
      simpa only [Complex.ofReal_neg, neg_neg] using hneg_μ
  refine numericalRange_eq_Icc_of_eigenvalues_bounds hSc hS_sa
    (by linarith [norm_nonneg S]) h_endpoints.1 h_endpoints.2 fun ν hν ↦ ?_
  have hle : ‖ν‖ ≤ ‖S‖ := (eigenvalue_real_and_abs_le_opNorm_of_isSelfAdjoint hS_sa hν).2
  exact abs_le.mp ((Complex.abs_re_le_norm ν).trans hle)

/-- **Accretivity of $V$** (`arXiv:2402.09287v4`, Section 4, line 674): the classical Volterra
operator $V$ on $L^2([0, 1]; \mathbb{C})$ is accretive. -/
theorem isAccretive_volterraL2CLM : isAccretive (volterraL2CLM ℂ) := by
  rw [isAccretive_iff_forall_re_inner_nonneg]
  intro f
  rw [← re_inner_realPart_coe_nr]
  by_cases hf : f = 0
  · simp [hf]
  · set S : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
      (ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
    set u : Lp ℂ 2 unitIccMeasure := ((‖f‖⁻¹ : ℝ) : ℂ) • f
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf)]
    have hmem : ⟪u, S u⟫_ℂ ∈ S.numericalRange := S.inner_apply_self_mem_numericalRange hu
    change ⟪u, S u⟫_ℂ ∈
      (ℜ (volterraL2CLM ℂ) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure).numericalRange
      at hmem
    rw [numericalRange_realPart_volterra] at hmem
    obtain ⟨t, ht, hteq⟩ := hmem
    have hre_u : 0 ≤ (⟪u, S u⟫_ℂ).re := by rw [← hteq, Complex.ofReal_re]; exact ht.1
    have hscale : ⟪f, S f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) * ⟪u, S u⟫_ℂ := by
      dsimp only [u]
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hmul : (‖f‖ ^ 2 : ℝ) * (‖f‖⁻¹ * ‖f‖⁻¹) = 1 := by
        field_simp [norm_ne_zero_iff.mpr hf]
      calc
        ⟪f, S f⟫_ℂ = ((1 : ℝ) : ℂ) * ⟪f, S f⟫_ℂ := by simp
        _ = ((‖f‖ ^ 2 * (‖f‖⁻¹ * ‖f‖⁻¹) : ℝ) : ℂ) * ⟪f, S f⟫_ℂ := by rw [hmul]
        _ = ((‖f‖ ^ 2 : ℝ) : ℂ) * (((‖f‖⁻¹ : ℝ) : ℂ) * (((‖f‖⁻¹ : ℝ) : ℂ) * ⟪f, S f⟫_ℂ)) := by
            push_cast; ring
    rw [hscale, Complex.re_ofReal_mul]
    exact mul_nonneg (sq_nonneg ‖f‖) hre_u

/-- **Corollary (failure of accretivity for $V^n$, $n \ge 2$)** (`arXiv:2402.09287v4`, Section 4):
for every $n \ge 2$, the power $V^n$ is not accretive on $L^2([0, 1]; \mathbb{C})$. -/
theorem not_isAccretive_volterraL2CLM_pow {n : ℕ} (hn : 2 ≤ n) :
    ¬ isAccretive (volterraL2CLM ℂ ^ n) := by
  intro hacc
  have hn1 : 1 ≤ n := by omega
  set S : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    (ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
  set a : ℝ := -(n - 1 : ℝ) / (3 * (n + 3)) * (1 / ((n + 1).factorial : ℝ))
  have ha_neg : a < 0 := by
    dsimp only [a]
    have hn_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact mul_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr hn_pos) (by positivity)) (by positivity)
  have ha_mem : (a : ℂ) ∈ S.numericalRange :=
    (numericalRange_realPart_volterraPow_bounds hn1).1
      ⟨a, ⟨le_rfl, ha_neg.le.trans (norm_nonneg S)⟩, rfl⟩
  obtain ⟨u, _, hu_eq⟩ := mem_numericalRange_iff.mp ha_mem
  have hre_neg : (⟪u, (volterraL2CLM ℂ ^ n) u⟫_ℂ).re < 0 := by
    rw [← re_inner_realPart_coe_nr]
    change (⟪u, S u⟫_ℂ).re < 0
    rw [hu_eq, Complex.ofReal_re]
    exact ha_neg
  exact not_le.mpr hre_neg ((isAccretive_iff_forall_re_inner_nonneg _).mp hacc u)

/-- **Corollary (failure of dissipativity for $V^n$, $n \ge 2$)** (`arXiv:2402.09287v4`, Section 4):
for every $n \ge 2$, the power $V^n$ is not dissipative on $L^2([0, 1]; \mathbb{C})$. -/
theorem not_isDissipative_volterraL2CLM_pow {n : ℕ} (hn : 2 ≤ n) :
    ¬ isDissipative (volterraL2CLM ℂ ^ n) := by
  intro hdiss
  have hn1 : 1 ≤ n := by omega
  set S : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    (ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
  set a : ℝ := -(n - 1 : ℝ) / (3 * (n + 3)) * (1 / ((n + 1).factorial : ℝ))
  have ha_le : a ≤ ‖S‖ := by
    dsimp only [a]
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have ha_nonpos : -(n - 1 : ℝ) / (3 * (n + 3)) * (1 / ((n + 1).factorial : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn_nonneg) (by positivity)) (by positivity)
    exact ha_nonpos.trans (norm_nonneg S)
  have hb_mem : (‖S‖ : ℂ) ∈ S.numericalRange :=
    (numericalRange_realPart_volterraPow_bounds hn1).1 ⟨‖S‖, ⟨ha_le, le_rfl⟩, rfl⟩
  obtain ⟨u, _, hu_eq⟩ := mem_numericalRange_iff.mp hb_mem
  have hre_pos : 0 < (⟪u, (volterraL2CLM ℂ ^ n) u⟫_ℂ).re := by
    rw [← re_inner_realPart_coe_nr]
    change 0 < (⟪u, S u⟫_ℂ).re
    rw [hu_eq, Complex.ofReal_re]
    exact pos_opNorm_realPart_volterraPow hn1
  exact not_le.mpr hre_pos ((isDissipative_iff_forall_re_inner_nonpos _).mp hdiss u)

end TheoremNrAndAccretivity

end Papers.arxiv_2402_09287
