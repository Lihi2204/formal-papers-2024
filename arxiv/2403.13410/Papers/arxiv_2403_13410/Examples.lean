module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Trong Dang, Van Ha Hoang, Phuc Hung
   Thai, "Nonparametric density estimation for stationary processes under multiplicative
   measurement errors", arXiv:2403.13410, https://arxiv.org/abs/2403.13410. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Ergodic.WeakDependence
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2403_13410.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import PaperLib.Probability.Ergodic.StationaryProcess
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Section 4 Examples: CIR Gamma, Error Distributions, and 30-Dependent Weibull Processes

This module formalizes the concrete statistical models and examples from Section 4 of
`arXiv:2403.13410`:

1. **Section 4.1 Cox–Ingersoll–Ross invariant density**: `gammaPDFReal 2 1` ($\theta_1 = 1$,
   $\theta_2 = 0.5$, $\theta_3 = 1$, shape $a = 2$, rate $b = 1$) belongs to the local Hölder
   class $\mathcal{F}_{x,r}(2, 2)$ for all $x > 0$ and $r > 1$ and satisfies $y f_X(y) \le 4$.
2. **Section 4.1 error densities**: exact Mellin transforms and `AssumptionB1` verification for
   `U_{(0,1)}` ($\kappa = 1$), `B_{(2,1)}` ($\kappa = 1$), `B_{(1,2)}` ($\kappa = 2$), and
   `B_{(2,2)}` ($\kappa = 2$), together with `AssumptionB1Literal` verification ($\kappa = 1$) and
   `AssumptionB1` refutation for `U_{(0.5, 1.5)}`.
3. **Section 4.2 $30$-dependent Weibull process**: existence of a strictly stationary
   $30$-dependent process (`ProbabilityTheory.IsAlphaMDependent _ _ 30`) whose marginal
   distribution is `weibullMeasure 2 5` (shape $a = 2$, scale $b = 5$).

## Source correspondence

- `main.tex` (`arXiv:2403.13410`): Section 4.1 (lines 325–336) and
  Section 4.2 (lines 365–372).

## Formalization notes

- For $U_{(0.5, 1.5)}$, the Mellin transform satisfies the literal `Assumption B_1` derivative bound
  $|(g^{mt})'(p)| \le D(1 + |p|)^{-1}$, while failing the strengthened $(1 + |p|)^{-\kappa - 1}$
  bound in `AssumptionB1` because its jump discontinuities at $x = 1/2$ and $x = 3/2$ yield
  $|(g^{mt})'(p)| \asymp |p|^{-1}$; see `Papers/arxiv-2403.13410/README.md`.
-/

public section

namespace Papers.arxiv_2403_13410

open MeasureTheory Complex Filter ProbabilityTheory TauCeti.Probability
open scoped Topology ENNReal

/-! ### 1. Section 4.1 Cox–Ingersoll–Ross Invariant Gamma(2, 1) Density -/

section CIRGamma

/-- The invariant density `gammaPDFReal 2 1` of the Cox–Ingersoll–Ross process in Section 4.1
($\theta_1 = 1, \theta_2 = 0.5, \theta_3 = 1$, giving shape $a = 2$ and rate $b = 1$) belongs to
`localHolderDensityClass x r 2 2` for every $x > 0$ and $r > 1$. -/
theorem gamma21_mem_localHolderDensityClass {x r : ℝ} (hx : 0 < x) (hr : 1 < r) :
    gammaPDFReal 2 1 ∈ localHolderDensityClass x r 2 2 := by
  have hceil : strictFloor (2 : ℝ) = 1 := by
    rw [strictFloor_def, show Nat.ceil (2 : ℝ) = 2 by exact_mod_cast Nat.ceil_natCast 2]
  have hrx_pos : 0 < r⁻¹ * x := mul_pos (inv_pos.mpr (by linarith)) hx
  have hsub : Set.Icc (r⁻¹ * x) (r * x) ⊆ Set.Ioi (0 : ℝ) := fun y hy ↦
    lt_of_lt_of_le hrx_pos hy.1
  let f₀ : ℝ → ℝ := fun y ↦ y * Real.exp (-y)
  have hf₀_eq : ∀ y ∈ Set.Ioi (0 : ℝ), gammaPDFReal 2 1 y = f₀ y := fun y hy ↦ by
    rw [gammaPDFReal_of_nonneg (Set.mem_Ioi.mp hy).le]
    norm_num [f₀]
  have hf₀_diff1 : ∀ y : ℝ, HasDerivAt f₀ ((1 - y) * Real.exp (-y)) y := fun y ↦ by
    have h := (hasDerivAt_id y).mul (hasDerivAt_neg y).exp
    refine h.congr_deriv ?_; simp; ring
  have hf₀_diff2 : ∀ y : ℝ, HasDerivAt (fun t ↦ (1 - t) * Real.exp (-t))
      ((y - 2) * Real.exp (-y)) y := fun y ↦ by
    have h := ((hasDerivAt_id y).const_sub 1).mul (hasDerivAt_neg y).exp
    refine h.congr_deriv ?_; simp; ring
  have hcd : ContDiff ℝ 1 f₀ := contDiff_id.mul contDiff_neg.exp
  have hint_one : (∫ y in Set.Ioi (0 : ℝ), gammaPDFReal 2 1 y) = 1 := by
    have hprob := isProbabilityMeasure_gammaMeasure (a := 2) (r := 1) (by norm_num) (by norm_num)
    have h1 := integral_gammaMeasure_eq (a := 2) (r := 1) (by norm_num) (by norm_num)
      (fun _ ↦ (1 : ℝ))
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    have hcompl : ∀ y ∉ Set.Ici (0 : ℝ), gammaPDFReal 2 1 y = 0 := fun y hy ↦ by
      rw [gammaPDFReal, ite_eq_right (by simpa using hy)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      integral_Ici_eq_integral_Ioi] at h1
    exact h1.symm
  have hf_nhds : ∀ y ∈ Set.Icc (r⁻¹ * x) (r * x), gammaPDFReal 2 1 =ᶠ[𝓝 y] f₀ := fun y hy ↦
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (hsub hy)) fun z hz ↦ hf₀_eq z hz
  have hderiv1 : ∀ y ∈ Set.Icc (r⁻¹ * x) (r * x),
      iteratedDeriv 1 (gammaPDFReal 2 1) y = (1 - y) * Real.exp (-y) := fun y hy ↦ by
    rw [iteratedDeriv_one, (hf_nhds y hy).deriv_eq, (hf₀_diff1 y).deriv]
  have hg₀_bound : ∀ y ∈ Set.Ioi (0 : ℝ), |(y - 2) * Real.exp (-y)| ≤ 2 := fun y hy ↦ by
    have hy0 : (0 : ℝ) < y := Set.mem_Ioi.mp hy
    have hexp : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    rw [abs_mul, abs_of_pos (Real.exp_pos (-y)), Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos y)]
    have habs : |y - 2| ≤ 2 * (1 + y) := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  rw [mem_localHolderDensityClass_iff, hceil]
  refine ⟨measurable_gammaPDFReal 2 1,
    gammaPDFReal_nonneg (by norm_num) (by norm_num), hint_one,
    hcd.contDiffOn.congr (fun y hy ↦ hf₀_eq y (hsub hy)), ?_, ?_⟩
  · intro k hk y hy
    have hk1 : k = 1 := by have := Finset.mem_Icc.mp hk; omega
    subst hk1
    rw [hderiv1 y hy]
    have hy0 : 0 < y := hsub hy
    have hexp : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    have habs : |1 - y| ≤ Real.exp y :=
      (abs_le.mpr ⟨by linarith, by linarith⟩).trans hexp
    calc |(1 - y) * Real.exp (-y)|
        = |1 - y| * (Real.exp y)⁻¹ := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg]
      _ ≤ 1 := (mul_inv_le_iff₀ (Real.exp_pos y)).mpr (by linarith)
      _ ≤ 2 := by norm_num
  · intro x₁ hx₁ x₂ hx₂
    rw [hderiv1 x₁ hx₁, hderiv1 x₂ hx₂,
      show (2 : ℝ) - (1 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hmv := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := fun t ↦ (1 - t) * Real.exp (-t))
      (fun t _ ↦ (hf₀_diff2 t).differentiableAt)
      (fun t ht ↦ by rw [(hf₀_diff2 t).deriv, Real.norm_eq_abs]; exact hg₀_bound t ht)
      (hsub hx₂) (hsub hx₁)
    simpa only [Real.norm_eq_abs, abs_sub_comm x₁ x₂] using hmv

/-- Log-density bound $y f_X(y) \le 4$ for the CIR stationary gamma density `gammaPDFReal 2 1`. -/
theorem gamma21_log_bound (y : ℝ) (hy : 0 < y) : y * gammaPDFReal 2 1 y ≤ 4 := by
  rw [gammaPDFReal_of_nonneg hy.le]
  norm_num
  have h1 : y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
  have hsq : (y / 2) ^ 2 ≤ Real.exp (y / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [← Real.exp_nat_mul, show (2 : ℕ) * (y / 2) = y by push_cast; ring] at hsq
  calc y * (y * Real.exp (-y))
      = 4 * (y / 2) ^ 2 * (Real.exp y)⁻¹ := by rw [Real.exp_neg]; ring
    _ ≤ 4 * Real.exp y * (Real.exp y)⁻¹ := by gcongr
    _ = 4 := by rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos y).ne', mul_one]

end CIRGamma

/-! ### 2. Section 4.1 Uniform and Beta Error Distributions (`AssumptionB1`) -/

section ErrorDistributions

/-- Exact equality between `TauCeti.Probability.uniformPDFReal 0 1` and `uniform01Density`. -/
theorem uniformPDFReal_zero_one_eq (x : ℝ) : uniformPDFReal 0 1 x = uniform01Density x := by
  rw [uniform01Density_def]
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
  · simp [hx]
  · simp [hx]

/-- The uniform error density `U_{(0,1)}` (`uniformPDFReal 0 1`) satisfies `AssumptionB1` with
smoothness index $\kappa = 1$. -/
theorem assumptionB1_uniform01 :
    AssumptionB1 (uniformPDFReal 0 1) 1 (1 / Real.sqrt 2) (Real.sqrt 2) 2 := by
  have heq : uniformPDFReal 0 1 = uniform01Density := funext uniformPDFReal_zero_one_eq
  rw [heq]
  exact assumptionB1_uniform01Density

private lemma integral_Ioi_betaPDFReal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (∫ x in Set.Ioi (0 : ℝ), betaPDFReal α β x) = 1 := by
  have hprob := isProbabilityMeasureBeta hα hβ
  have h1 := integral_betaMeasure_eq hα hβ (fun _ ↦ (1 : ℝ))
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
  have hcompl : ∀ x ∉ Set.Ioi (0 : ℝ), betaPDFReal α β x = 0 := fun x hx ↦ by
    rw [betaPDFReal, ite_eq_right (fun h ↦ hx h.1)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl] at h1
  exact h1.symm

private lemma integrableOn_mellin_Ioo_pow (n : ℕ) (p : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ ((p : ℂ) * I) *
        ((if 0 < x ∧ x < 1 then x ^ n else 0 : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) volume := by
  let f : ℝ → ℂ := fun x ↦ (x : ℂ) ^ ((p : ℂ) * I) *
    ((if 0 < x ∧ x < 1 then x ^ n else 0 : ℝ) : ℂ)
  let g₀ : ℝ → ℂ := fun x ↦ (x : ℂ) ^ ((n : ℂ) + (p : ℂ) * I)
  have heq_Ioc : f =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] g₀ := by
    have h1 := (volume.restrict (Set.Ioc (0 : ℝ) 1)).ae_ne 1
    filter_upwards [ae_restrict_mem measurableSet_Ioc, h1] with x hx hne
    have hx0 : 0 < x := hx.1
    dsimp only [f, g₀]
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hx0, lt_of_le_of_ne hx.2 hne⟩ hnot),
      Complex.ofReal_pow, ← Complex.cpow_natCast (x : ℂ) n,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0.ne'),
      add_comm ((p : ℂ) * I) (n : ℂ)]
  have hzero : Set.EqOn f 0 (Set.Ioi (0 : ℝ) \ Set.Ioc (0 : ℝ) 1) := fun x hx ↦ by
    have hnot : ¬ (0 < x ∧ x < 1) := fun h ↦ hx.2 ⟨h.1, h.2.le⟩
    simp [f, hnot]
  have hre : (-1 : ℝ) < ((n : ℂ) + (p : ℂ) * I).re := by
    simp; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hint_g₀ : IntegrableOn g₀ (Set.Ioc (0 : ℝ) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_cpow' hre
  have hleft : IntegrableOn f (Set.Ioc (0 : ℝ) 1) := hint_g₀.congr heq_Ioc.symm
  have hright : IntegrableOn f (Set.Ioi (0 : ℝ) \ Set.Ioc (0 : ℝ) 1) :=
    integrableOn_zero.congr_fun hzero.symm (measurableSet_Ioi.diff measurableSet_Ioc)
  rw [← Set.inter_union_sdiff (Set.Ioi (0 : ℝ)) (Set.Ioc (0 : ℝ) 1),
    Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]
  exact hleft.union hright

private lemma mellinOne_Ioo_pow (n : ℕ) (p : ℝ) :
    mellinOne (fun x : ℝ ↦ if 0 < x ∧ x < 1 then x ^ n else 0) p =
      ((n : ℂ) + 1 + (p : ℂ) * I)⁻¹ := by
  rw [mellinOne_eq_integral]
  let f : ℝ → ℂ := fun x ↦ (x : ℂ) ^ ((p : ℂ) * I) *
    ((if 0 < x ∧ x < 1 then x ^ n else 0 : ℝ) : ℂ)
  let g₀ : ℝ → ℂ := fun x ↦ (x : ℂ) ^ ((n : ℂ) + (p : ℂ) * I)
  have heq_Ioc : f =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] g₀ := by
    have h1 := (volume.restrict (Set.Ioc (0 : ℝ) 1)).ae_ne 1
    filter_upwards [ae_restrict_mem measurableSet_Ioc, h1] with x hx hne
    have hx0 : 0 < x := hx.1
    dsimp only [f, g₀]
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hx0, lt_of_le_of_ne hx.2 hne⟩ hnot),
      Complex.ofReal_pow, ← Complex.cpow_natCast (x : ℂ) n,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0.ne'),
      add_comm ((p : ℂ) * I) (n : ℂ)]
  have hzero : Set.EqOn f 0 (Set.Ioi (0 : ℝ) \ Set.Ioc (0 : ℝ) 1) := fun x hx ↦ by
    have hnot : ¬ (0 < x ∧ x < 1) := fun h ↦ hx.2 ⟨h.1, h.2.le⟩
    simp [f, hnot]
  have hre : (-1 : ℝ) < ((n : ℂ) + (p : ℂ) * I).re := by
    simp; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hint_g₀ : IntegrableOn g₀ (Set.Ioc (0 : ℝ) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_cpow' hre
  have hleft : IntegrableOn f (Set.Ioc (0 : ℝ) 1) := hint_g₀.congr heq_Ioc.symm
  have hright : IntegrableOn f (Set.Ioi (0 : ℝ) \ Set.Ioc (0 : ℝ) 1) :=
    integrableOn_zero.congr_fun hzero.symm (measurableSet_Ioi.diff measurableSet_Ioc)
  rw [← Set.inter_union_sdiff (Set.Ioi (0 : ℝ)) (Set.Ioc (0 : ℝ) 1),
    Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]
  change (∫ x in Set.Ioc 0 1 ∪ (Set.Ioi 0 \ Set.Ioc 0 1), f x) = _
  rw [setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioi.diff measurableSet_Ioc)
      hleft hright,
    setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp heq_Ioc),
    setIntegral_congr_fun (measurableSet_Ioi.diff measurableSet_Ioc) hzero]
  simp only [Pi.zero_apply, integral_zero, add_zero, ← intervalIntegral.integral_of_le zero_le_one]
  dsimp only [g₀]
  rw [integral_cpow (Or.inl hre), Complex.ofReal_one, Complex.ofReal_zero, Complex.one_cpow,
    Complex.zero_cpow (by
      intro h
      have hr := congrArg Complex.re h
      simp at hr
      linarith [Nat.cast_nonneg (α := ℝ) n])]
  rw [sub_zero, one_div]; congr 1; ring

private lemma norm_inv_add_real_mul_I_bounds {a : ℝ} (ha : 0 < a) (p : ℝ) :
    ((max 1 a)⁻¹ * (1 + |p|)⁻¹ ≤ ‖((a : ℂ) + (p : ℂ) * I)⁻¹‖) ∧
    (‖((a : ℂ) + (p : ℂ) * I)⁻¹‖ ≤ (Real.sqrt 2 / min 1 a) * (1 + |p|)⁻¹) ∧
    ‖-(I / ((a : ℂ) + (p : ℂ) * I) ^ 2)‖ ≤ (2 / (min 1 a) ^ 2) * (1 + |p|) ^ (-2 : ℝ) := by
  have hnorm : ‖(a : ℂ) + (p : ℂ) * I‖ = Real.sqrt (a ^ 2 + p ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  have hmin : 0 < min 1 a := lt_min zero_lt_one ha
  have hmax : 0 < max 1 a := lt_max_of_lt_left zero_lt_one
  have h1 : Real.sqrt (a ^ 2 + p ^ 2) ≤ max 1 a * (1 + |p|) := by
    have hsq : a ^ 2 + p ^ 2 ≤ (max 1 a * (1 + |p|)) ^ 2 := by
      have ha_le : a ≤ max 1 a := le_max_right _ _
      have h1_le : 1 ≤ max 1 a := le_max_left _ _
      have hp_eq : p ^ 2 = |p| ^ 2 := (sq_abs p).symm
      rw [hp_eq, mul_pow]
      have hpa : |p| ≤ max 1 a * |p| := le_mul_of_one_le_left (abs_nonneg p) h1_le
      have ha2 : a ^ 2 ≤ max 1 a ^ 2 := pow_le_pow_left₀ ha.le ha_le 2
      nlinarith [sq_nonneg (max 1 a), sq_nonneg |p|,
        mul_nonneg (le_trans ha.le ha_le) (abs_nonneg p)]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have h2 : min 1 a * (1 + |p|) ≤ Real.sqrt 2 * Real.sqrt (a ^ 2 + p ^ 2) := by
    have hsq : (min 1 a * (1 + |p|)) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (a ^ 2 + p ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
      have hmin_a : min 1 a ≤ a := min_le_right _ _
      have hmin_1 : min 1 a ≤ 1 := min_le_left _ _
      have hp_eq : p ^ 2 = |p| ^ 2 := (sq_abs p).symm
      rw [hp_eq]
      nlinarith [sq_nonneg (1 - |p|), pow_le_pow_left₀ hmin.le hmin_a 2,
        pow_le_pow_left₀ hmin.le hmin_1 2]
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_inv, hnorm, ← mul_inv, mul_comm]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (by linarith)
  · rw [norm_inv, hnorm]
    have hinv := inv_anti₀ (by positivity : 0 < min 1 a * (1 + |p|)) h2
    calc (Real.sqrt (a ^ 2 + p ^ 2))⁻¹
        = Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (a ^ 2 + p ^ 2))⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_mul]
      _ ≤ Real.sqrt 2 * (min 1 a * (1 + |p|))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg 2)
      _ = (Real.sqrt 2 / min 1 a) * (1 + |p|)⁻¹ := by rw [mul_inv]; ring
  · rw [norm_neg, norm_div, Complex.norm_I, norm_pow, hnorm, Real.sq_sqrt (by positivity),
      one_div, Real.rpow_neg (by positivity), Real.rpow_two]
    have hsq : (min 1 a * (1 + |p|)) ^ 2 ≤ 2 * (a ^ 2 + p ^ 2) := by
      have h2' := pow_le_pow_left₀ (by positivity) h2 2
      rw [mul_pow (Real.sqrt 2), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)] at h2'
      exact h2'
    rw [mul_pow] at hsq
    calc (a ^ 2 + p ^ 2)⁻¹
        ≤ (2⁻¹ * (min 1 a) ^ 2 * (1 + |p|) ^ 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = (2 / (min 1 a) ^ 2) * ((1 + |p|) ^ 2)⁻¹ := by rw [mul_inv, mul_inv, inv_inv]; ring

private lemma hasDerivAt_inv_add_real_mul_I {a : ℝ} (ha : 0 < a) (p : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((a : ℂ) + (t : ℂ) * I)⁻¹)
      (-(I / ((a : ℂ) + (p : ℂ) * I) ^ 2)) p := by
  have hne : (a : ℂ) + (p : ℂ) * I ≠ 0 := by
    intro h; have hr := congrArg Complex.re h; simp at hr; linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * I) I p := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := p)).mul_const I).const_add (a : ℂ)
  exact (h1.inv hne).congr_deriv (by ring)

private lemma assumptionB1_of_mellinOne_inv_linear {g : ℝ → ℝ} {A a : ℝ}
    (hA : 0 < A) (ha : 0 < a) (hg_meas : Measurable g) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hg_int : (∫ x in Set.Ioi (0 : ℝ), g x) = 1)
    (hm : ∀ p : ℝ, mellinOne g p = (A : ℂ) * ((a : ℂ) + (p : ℂ) * I)⁻¹) :
    AssumptionB1 g 1 (A / max 1 a) (Real.sqrt 2 * A / min 1 a) (2 * A / (min 1 a) ^ 2) := by
  have hmin : 0 < min 1 a := lt_min zero_lt_one ha
  have hmax : 0 < max 1 a := lt_max_of_lt_left zero_lt_one
  have heq : mellinOne g = fun p : ℝ ↦ (A : ℂ) * ((a : ℂ) + (p : ℂ) * I)⁻¹ := funext hm
  have hderiv_at : ∀ p : ℝ, HasDerivAt (mellinOne g)
      ((A : ℂ) * -(I / ((a : ℂ) + (p : ℂ) * I) ^ 2)) p := fun p ↦ by
    rw [heq]; exact (hasDerivAt_inv_add_real_mul_I ha p).const_mul (A : ℂ)
  refine
    { hκ := zero_lt_one
      hc := div_pos hA hmax
      hcC := by
        have hle1 : min 1 a ≤ max 1 a := min_le_max
        have hsqrt : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
        calc A / max 1 a ≤ A / min 1 a := div_le_div_of_nonneg_left hA.le hmin hle1
          _ ≤ (Real.sqrt 2 * A) / min 1 a :=
              div_le_div_of_nonneg_right (le_mul_of_one_le_left hA.le hsqrt) hmin.le
      hD := by positivity
      hg_meas := hg_meas
      hg_nonneg := hg_nn
      hg_int_one := hg_int
      hg_diff := fun p ↦ (hderiv_at p).differentiableAt
      hg_lower := fun p ↦ by
        rw [hm p, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.le, Real.rpow_neg_one]
        calc A / max 1 a * (1 + |p|)⁻¹ = A * ((max 1 a)⁻¹ * (1 + |p|)⁻¹) := by ring
          _ ≤ A * ‖((a : ℂ) + (p : ℂ) * I)⁻¹‖ :=
              mul_le_mul_of_nonneg_left (norm_inv_add_real_mul_I_bounds ha p).1 hA.le
      hg_upper := fun p ↦ by
        rw [hm p, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.le, Real.rpow_neg_one]
        calc A * ‖((a : ℂ) + (p : ℂ) * I)⁻¹‖
            ≤ A * ((Real.sqrt 2 / min 1 a) * (1 + |p|)⁻¹) :=
              mul_le_mul_of_nonneg_left (norm_inv_add_real_mul_I_bounds ha p).2.1 hA.le
          _ = (Real.sqrt 2 * A / min 1 a) * (1 + |p|)⁻¹ := by ring
      hg_deriv := fun p ↦ by
        rw [(hderiv_at p).deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.le,
          show (-1 : ℝ) - 1 = -2 by ring]
        calc A * ‖-(I / ((a : ℂ) + (p : ℂ) * I) ^ 2)‖
            ≤ A * ((2 / (min 1 a) ^ 2) * (1 + |p|) ^ (-2 : ℝ)) :=
              mul_le_mul_of_nonneg_left (norm_inv_add_real_mul_I_bounds ha p).2.2 hA.le
          _ = (2 * A / (min 1 a) ^ 2) * (1 + |p|) ^ (-2 : ℝ) := by ring }

private lemma assumptionB1_of_mellinOne_inv_quad {g : ℝ → ℝ} {A a b : ℝ}
    (hA : 0 < A) (ha : 0 < a) (hb : 0 < b) (hg_meas : Measurable g) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hg_int : (∫ x in Set.Ioi (0 : ℝ), g x) = 1)
    (hm : ∀ p : ℝ, mellinOne g p =
      (A : ℂ) * (((a : ℂ) + (p : ℂ) * I)⁻¹ * ((b : ℂ) + (p : ℂ) * I)⁻¹)) :
    AssumptionB1 g 2 (A / (max 1 a * max 1 b)) (2 * A / (min 1 a * min 1 b))
      (2 * Real.sqrt 2 * A / ((min 1 a) ^ 2 * min 1 b) +
        2 * Real.sqrt 2 * A / (min 1 a * (min 1 b) ^ 2)) := by
  have hmina : 0 < min 1 a := lt_min zero_lt_one ha
  have hminb : 0 < min 1 b := lt_min zero_lt_one hb
  have hmaxa : 0 < max 1 a := lt_max_of_lt_left zero_lt_one
  have hmaxb : 0 < max 1 b := lt_max_of_lt_left zero_lt_one
  have heq : mellinOne g = fun p : ℝ ↦
      (A : ℂ) * (((a : ℂ) + (p : ℂ) * I)⁻¹ * ((b : ℂ) + (p : ℂ) * I)⁻¹) := funext hm
  have hderiv_at : ∀ p : ℝ, HasDerivAt (mellinOne g)
      ((A : ℂ) * (-(I / ((a : ℂ) + (p : ℂ) * I) ^ 2) * ((b : ℂ) + (p : ℂ) * I)⁻¹ +
        ((a : ℂ) + (p : ℂ) * I)⁻¹ * -(I / ((b : ℂ) + (p : ℂ) * I) ^ 2))) p := fun p ↦ by
    rw [heq]
    exact ((hasDerivAt_inv_add_real_mul_I ha p).mul
      (hasDerivAt_inv_add_real_mul_I hb p)).const_mul (A : ℂ)
  refine
    { hκ := by norm_num
      hc := div_pos hA (mul_pos hmaxa hmaxb)
      hcC := by
        calc A / (max 1 a * max 1 b) ≤ A / (min 1 a * min 1 b) :=
              div_le_div_of_nonneg_left hA.le (mul_pos hmina hminb)
                (mul_le_mul min_le_max min_le_max hminb.le hmaxa.le)
          _ ≤ (2 * A) / (min 1 a * min 1 b) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
      hD := by positivity
      hg_meas := hg_meas
      hg_nonneg := hg_nn
      hg_int_one := hg_int
      hg_diff := fun p ↦ (hderiv_at p).differentiableAt
      hg_lower := fun p ↦ by
        rw [hm p, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.le,
          Real.rpow_neg (by positivity), Real.rpow_two, ← inv_pow]
        have hba := (norm_inv_add_real_mul_I_bounds ha p).1
        have hbb := (norm_inv_add_real_mul_I_bounds hb p).1
        calc A / (max 1 a * max 1 b) * ((1 + |p|)⁻¹) ^ 2
            = A * (((max 1 a)⁻¹ * (1 + |p|)⁻¹) * ((max 1 b)⁻¹ * (1 + |p|)⁻¹)) := by ring
          _ ≤ A * (‖((a : ℂ) + (p : ℂ) * I)⁻¹‖ * ‖((b : ℂ) + (p : ℂ) * I)⁻¹‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hba hbb (by positivity) (norm_nonneg _)) hA.le
      hg_upper := fun p ↦ by
        rw [hm p, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.le,
          Real.rpow_neg (by positivity), Real.rpow_two, ← inv_pow]
        have hba := (norm_inv_add_real_mul_I_bounds ha p).2.1
        have hbb := (norm_inv_add_real_mul_I_bounds hb p).2.1
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        calc A * (‖((a : ℂ) + (p : ℂ) * I)⁻¹‖ * ‖((b : ℂ) + (p : ℂ) * I)⁻¹‖)
            ≤ A * (((Real.sqrt 2 / min 1 a) * (1 + |p|)⁻¹) *
                ((Real.sqrt 2 / min 1 b) * (1 + |p|)⁻¹)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hba hbb (norm_nonneg _) (by positivity)) hA.le
          _ = A * (Real.sqrt 2 ^ 2 / (min 1 a * min 1 b)) * ((1 + |p|)⁻¹) ^ 2 := by ring
          _ = (2 * A / (min 1 a * min 1 b)) * ((1 + |p|)⁻¹) ^ 2 := by rw [hsq2]; ring
      hg_deriv := fun p ↦ by
        rw [(hderiv_at p).deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.le,
          show (-2 : ℝ) - 1 = -3 by ring]
        have ha1 := (norm_inv_add_real_mul_I_bounds ha p).2.1
        have ha2 := (norm_inv_add_real_mul_I_bounds ha p).2.2
        have hb1 := (norm_inv_add_real_mul_I_bounds hb p).2.1
        have hb2 := (norm_inv_add_real_mul_I_bounds hb p).2.2
        have hp3 : (1 + |p|) ^ (-2 : ℝ) * (1 + |p|)⁻¹ = (1 + |p|) ^ (-3 : ℝ) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; congr 1; norm_num
        have htri : ‖-(I / ((a : ℂ) + (p : ℂ) * I) ^ 2) * ((b : ℂ) + (p : ℂ) * I)⁻¹ +
              ((a : ℂ) + (p : ℂ) * I)⁻¹ * -(I / ((b : ℂ) + (p : ℂ) * I) ^ 2)‖ ≤
            (2 * Real.sqrt 2 / ((min 1 a) ^ 2 * min 1 b) +
              2 * Real.sqrt 2 / (min 1 a * (min 1 b) ^ 2)) * (1 + |p|) ^ (-3 : ℝ) := by
          calc ‖-(I / ((a : ℂ) + (p : ℂ) * I) ^ 2) * ((b : ℂ) + (p : ℂ) * I)⁻¹ +
                ((a : ℂ) + (p : ℂ) * I)⁻¹ * -(I / ((b : ℂ) + (p : ℂ) * I) ^ 2)‖
              ≤ ‖-(I / ((a : ℂ) + (p : ℂ) * I) ^ 2)‖ * ‖((b : ℂ) + (p : ℂ) * I)⁻¹‖ +
                  ‖((a : ℂ) + (p : ℂ) * I)⁻¹‖ * ‖-(I / ((b : ℂ) + (p : ℂ) * I) ^ 2)‖ := by
                refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
            _ ≤ ((2 / (min 1 a) ^ 2) * (1 + |p|) ^ (-2 : ℝ)) *
                    ((Real.sqrt 2 / min 1 b) * (1 + |p|)⁻¹) +
                  ((Real.sqrt 2 / min 1 a) * (1 + |p|)⁻¹) *
                    ((2 / (min 1 b) ^ 2) * (1 + |p|) ^ (-2 : ℝ)) :=
                add_le_add (mul_le_mul ha2 hb1 (norm_nonneg _) (by positivity))
                  (mul_le_mul ha1 hb2 (norm_nonneg _) (by positivity))
            _ = (2 * Real.sqrt 2 / ((min 1 a) ^ 2 * min 1 b) +
                  2 * Real.sqrt 2 / (min 1 a * (min 1 b) ^ 2)) *
                  ((1 + |p|) ^ (-2 : ℝ) * (1 + |p|)⁻¹) := by ring
            _ = (2 * Real.sqrt 2 / ((min 1 a) ^ 2 * min 1 b) +
                  2 * Real.sqrt 2 / (min 1 a * (min 1 b) ^ 2)) * (1 + |p|) ^ (-3 : ℝ) := by
                rw [hp3]
        calc A * ‖-(I / ((a : ℂ) + (p : ℂ) * I) ^ 2) * ((b : ℂ) + (p : ℂ) * I)⁻¹ +
                ((a : ℂ) + (p : ℂ) * I)⁻¹ * -(I / ((b : ℂ) + (p : ℂ) * I) ^ 2)‖
            ≤ A * ((2 * Real.sqrt 2 / ((min 1 a) ^ 2 * min 1 b) +
                2 * Real.sqrt 2 / (min 1 a * (min 1 b) ^ 2)) * (1 + |p|) ^ (-3 : ℝ)) :=
              mul_le_mul_of_nonneg_left htri hA.le
          _ = (2 * Real.sqrt 2 * A / ((min 1 a) ^ 2 * min 1 b) +
                2 * Real.sqrt 2 * A / (min 1 a * (min 1 b) ^ 2)) * (1 + |p|) ^ (-3 : ℝ) := by
              ring }

/-- Exact Mellin transform and `AssumptionB1` verification ($\kappa = 1$) for the Section 4.1
Beta error distribution `B_{(2, 1)}`. -/
theorem assumptionB1_beta21 :
    (∀ p : ℝ, mellinOne (betaPDFReal 2 1) p = 2 / (2 + (p : ℂ) * I)) ∧
    AssumptionB1 (betaPDFReal 2 1) 1 1 (2 * Real.sqrt 2) 4 := by
  have hbeta : beta 2 1 = 1 / 2 := by
    rw [beta]
    have hg3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [show (2 + 1 : ℝ) = 3 by norm_num, Real.Gamma_two, Real.Gamma_one, hg3]; norm_num
  have hfn : betaPDFReal 2 1 = fun x : ℝ ↦ 2 * (if 0 < x ∧ x < 1 then x ^ 1 else 0) := by
    ext x
    by_cases hx : 0 < x ∧ x < 1
    · simp only [betaPDFReal, hx, hbeta]; norm_num [Real.rpow_one]
    · simp [betaPDFReal, hx]
  have hm : ∀ p : ℝ, mellinOne (betaPDFReal 2 1) p = 2 * (2 + (p : ℂ) * I)⁻¹ := fun p ↦ by
    rw [hfn, mellinOne_eq_integral]
    have heq : (fun x : ℝ ↦ (x : ℂ) ^ ((p : ℂ) * I) *
        ((2 * (if 0 < x ∧ x < 1 then x ^ 1 else 0) : ℝ) : ℂ)) =
        fun x : ℝ ↦ (2 : ℂ) * ((x : ℂ) ^ ((p : ℂ) * I) *
          ((if 0 < x ∧ x < 1 then x ^ 1 else 0 : ℝ) : ℂ)) := by
      ext x; push_cast; ring
    rw [heq, integral_const_mul, ← mellinOne_eq_integral, mellinOne_Ioo_pow 1 p]
    simp; ring
  refine ⟨fun p ↦ by rw [hm p, div_eq_mul_inv], ?_⟩
  have hB := assumptionB1_of_mellinOne_inv_linear (g := betaPDFReal 2 1) (A := 2) (a := 2)
    zero_lt_two zero_lt_two (measurable_betaPDFReal 2 1)
    (betaPDFReal_nonneg zero_lt_two zero_lt_one)
    (integral_Ioi_betaPDFReal zero_lt_two zero_lt_one) hm
  simpa [show max (1 : ℝ) 2 = 2 by norm_num, show min (1 : ℝ) 2 = 1 by norm_num,
    show Real.sqrt 2 * 2 = 2 * Real.sqrt 2 by ring,
    show (2 : ℝ) * 2 = 4 by norm_num] using hB

private lemma mellinOne_beta_diff_aux (n₁ n₂ : ℕ) (A : ℝ) (g : ℝ → ℝ)
    (hg : g = fun x : ℝ ↦ A * (if 0 < x ∧ x < 1 then x ^ n₁ else 0) -
      A * (if 0 < x ∧ x < 1 then x ^ n₂ else 0)) (p : ℝ) :
    mellinOne g p = (A : ℂ) *
      ((((n₁ : ℂ) + 1 + (p : ℂ) * I)⁻¹) - (((n₂ : ℂ) + 1 + (p : ℂ) * I)⁻¹)) := by
  rw [hg, mellinOne_eq_integral]
  have h1 : IntegrableOn (fun x : ℝ ↦ (A : ℂ) * ((x : ℂ) ^ ((p : ℂ) * I) *
      ((if 0 < x ∧ x < 1 then x ^ n₁ else 0 : ℝ) : ℂ))) (Set.Ioi 0) volume :=
    (integrableOn_mellin_Ioo_pow n₁ p).const_mul _
  have h2 : IntegrableOn (fun x : ℝ ↦ (A : ℂ) * ((x : ℂ) ^ ((p : ℂ) * I) *
      ((if 0 < x ∧ x < 1 then x ^ n₂ else 0 : ℝ) : ℂ))) (Set.Ioi 0) volume :=
    (integrableOn_mellin_Ioo_pow n₂ p).const_mul _
  have heq : (fun x : ℝ ↦ (x : ℂ) ^ ((p : ℂ) * I) *
      ((A * (if 0 < x ∧ x < 1 then x ^ n₁ else 0) -
        A * (if 0 < x ∧ x < 1 then x ^ n₂ else 0) : ℝ) : ℂ)) =
      fun x : ℝ ↦
        ((A : ℂ) * ((x : ℂ) ^ ((p : ℂ) * I) * ((if 0 < x ∧ x < 1 then x ^ n₁ else 0 : ℝ) : ℂ))) -
        ((A : ℂ) * ((x : ℂ) ^ ((p : ℂ) * I) *
          ((if 0 < x ∧ x < 1 then x ^ n₂ else 0 : ℝ) : ℂ))) := by
    ext x; push_cast; ring
  rw [heq, integral_sub h1 h2, integral_const_mul, integral_const_mul,
    ← mellinOne_eq_integral, ← mellinOne_eq_integral, mellinOne_Ioo_pow n₁ p,
    mellinOne_Ioo_pow n₂ p, ← mul_sub]

/-- Exact Mellin transform and `AssumptionB1` verification ($\kappa = 2$) for the Section 4.1
Beta error distribution `B_{(1, 2)}`. -/
theorem assumptionB1_beta12 :
    (∀ p : ℝ, mellinOne (betaPDFReal 1 2) p = 2 / ((1 + (p : ℂ) * I) * (2 + (p : ℂ) * I))) ∧
    AssumptionB1 (betaPDFReal 1 2) 2 1 4 (8 * Real.sqrt 2) := by
  have hbeta : beta 1 2 = 1 / 2 := by
    rw [beta]
    have hg3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [show (1 + 2 : ℝ) = 3 by norm_num, Real.Gamma_one, Real.Gamma_two, hg3]; norm_num
  have hfn : betaPDFReal 1 2 = fun x : ℝ ↦
      2 * (if 0 < x ∧ x < 1 then x ^ 0 else 0) - 2 * (if 0 < x ∧ x < 1 then x ^ 1 else 0) := by
    ext x
    by_cases hx : 0 < x ∧ x < 1
    · simp only [betaPDFReal, hx, hbeta]; norm_num [Real.rpow_zero, Real.rpow_one]; ring
    · simp [betaPDFReal, hx]
  have hm : ∀ p : ℝ, mellinOne (betaPDFReal 1 2) p =
      (2 : ℂ) * ((1 + (p : ℂ) * I)⁻¹ * (2 + (p : ℂ) * I)⁻¹) := fun p ↦ by
    have h1 := mellinOne_beta_diff_aux 0 1 2 (betaPDFReal 1 2) hfn p
    have hne1 : (1 : ℂ) + (p : ℂ) * I ≠ 0 := by
      intro h; have hr := congrArg Complex.re h; simp at hr
    have hne2 : (2 : ℂ) + (p : ℂ) * I ≠ 0 := by
      intro h; have hr := congrArg Complex.re h; simp at hr
    rw [h1]
    simp only [Nat.cast_zero, zero_add, Nat.cast_one]
    rw [show (1 : ℂ) + 1 + (p : ℂ) * I = 2 + (p : ℂ) * I by ring]
    field_simp [hne1, hne2]
    push_cast; ring
  refine ⟨fun p ↦ by rw [hm p, div_eq_mul_inv, mul_inv], ?_⟩
  have hB := assumptionB1_of_mellinOne_inv_quad (g := betaPDFReal 1 2) (A := 2) (a := 1) (b := 2)
    zero_lt_two zero_lt_one zero_lt_two (measurable_betaPDFReal 1 2)
    (betaPDFReal_nonneg zero_lt_one zero_lt_two)
    (integral_Ioi_betaPDFReal zero_lt_one zero_lt_two) hm
  simpa [show max (1 : ℝ) 1 = 1 by norm_num, show max (1 : ℝ) 2 = 2 by norm_num,
    show min (1 : ℝ) 1 = 1 by norm_num, show min (1 : ℝ) 2 = 1 by norm_num,
    show (2 : ℝ) * 2 = 4 by norm_num,
    show 2 * Real.sqrt 2 * 2 + 2 * Real.sqrt 2 * 2 = 8 * Real.sqrt 2 by ring] using hB

/-- Exact Mellin transform and `AssumptionB1` verification ($\kappa = 2$) for the Section 4.1
Beta error distribution `B_{(2, 2)}`. -/
theorem assumptionB1_beta22 :
    (∀ p : ℝ, mellinOne (betaPDFReal 2 2) p = 6 / ((2 + (p : ℂ) * I) * (3 + (p : ℂ) * I))) ∧
    AssumptionB1 (betaPDFReal 2 2) 2 1 12 (24 * Real.sqrt 2) := by
  have hbeta : beta 2 2 = 1 / 6 := by
    rw [beta]
    have hg4 : Real.Gamma 4 = 6 := by
      rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [show (2 + 2 : ℝ) = 4 by norm_num, Real.Gamma_two, hg4]; norm_num
  have hfn : betaPDFReal 2 2 = fun x : ℝ ↦
      6 * (if 0 < x ∧ x < 1 then x ^ 1 else 0) - 6 * (if 0 < x ∧ x < 1 then x ^ 2 else 0) := by
    ext x
    by_cases hx : 0 < x ∧ x < 1
    · simp only [betaPDFReal, hx, hbeta]; norm_num [Real.rpow_one]; ring
    · simp [betaPDFReal, hx]
  have hm : ∀ p : ℝ, mellinOne (betaPDFReal 2 2) p =
      (6 : ℂ) * ((2 + (p : ℂ) * I)⁻¹ * (3 + (p : ℂ) * I)⁻¹) := fun p ↦ by
    have h1 := mellinOne_beta_diff_aux 1 2 6 (betaPDFReal 2 2) hfn p
    have hne2 : (2 : ℂ) + (p : ℂ) * I ≠ 0 := by
      intro h; have hr := congrArg Complex.re h; simp at hr
    have hne3 : (3 : ℂ) + (p : ℂ) * I ≠ 0 := by
      intro h; have hr := congrArg Complex.re h; simp at hr
    rw [h1]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    rw [show (1 : ℂ) + 1 + (p : ℂ) * I = 2 + (p : ℂ) * I by ring,
      show (2 : ℂ) + 1 + (p : ℂ) * I = 3 + (p : ℂ) * I by ring]
    field_simp [hne2, hne3]
    push_cast; ring
  refine ⟨fun p ↦ by rw [hm p, div_eq_mul_inv, mul_inv], ?_⟩
  have hB := assumptionB1_of_mellinOne_inv_quad (g := betaPDFReal 2 2) (A := 6) (a := 2) (b := 3)
    (by norm_num) zero_lt_two (by norm_num) (measurable_betaPDFReal 2 2)
    (betaPDFReal_nonneg zero_lt_two zero_lt_two)
    (integral_Ioi_betaPDFReal zero_lt_two zero_lt_two) hm
  simpa [show max (1 : ℝ) 2 = 2 by norm_num, show max (1 : ℝ) 3 = 3 by norm_num,
    show min (1 : ℝ) 2 = 1 by norm_num, show min (1 : ℝ) 3 = 1 by norm_num,
    show (6 : ℝ) / (2 * 3) = 1 by norm_num, show (2 : ℝ) * 6 = 12 by norm_num,
    show 2 * Real.sqrt 2 * 6 + 2 * Real.sqrt 2 * 6 = 24 * Real.sqrt 2 by ring] using hB

/-- Exact Mellin transform of `U_{(0.5, 1.5)}` (`uniformPDFReal (1 / 2) (3 / 2)`):
$g^{mt}(p) = \frac{(3/2)^{1 + ip} - (1/2)^{1 + ip}}{1 + ip}$. -/
theorem mellinOne_uniformHalfThreeHalves (p : ℝ) :
    mellinOne (uniformPDFReal (1 / 2) (3 / 2)) p =
      ((3 / 2 : ℂ) ^ (1 + (p : ℂ) * I) - (1 / 2 : ℂ) ^ (1 + (p : ℂ) * I)) /
        (1 + (p : ℂ) * I) := by
  rw [mellinOne_eq_integral]
  let f : ℝ → ℂ := fun x ↦ (x : ℂ) ^ ((p : ℂ) * I) *
    ((uniformPDFReal (1 / 2) (3 / 2) x : ℝ) : ℂ)
  have heq : Set.EqOn f (fun x : ℝ ↦ (x : ℂ) ^ ((p : ℂ) * I))
      (Set.Ioc (1 / 2 : ℝ) (3 / 2)) := fun x hx ↦ by
    dsimp only [f]
    rw [uniformPDFReal_of_mem hx]
    norm_num
  have hzero : Set.EqOn f 0 (Set.Ioi (0 : ℝ) \ Set.Ioc (1 / 2 : ℝ) (3 / 2)) := fun x hx ↦ by
    dsimp only [f]
    rw [uniformPDFReal_of_notMem hx.2]
    simp
  have hsub : Set.Ioc (1 / 2 : ℝ) (3 / 2) ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦
    lt_of_lt_of_le (by norm_num) hx.1.le
  have hint_cpow : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ ((p : ℂ) * I))
      (Set.Ioc (1 / 2 : ℝ) (3 / 2)) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact intervalIntegral.intervalIntegrable_cpow' (by simp : (-1 : ℝ) < ((p : ℂ) * I).re)
  rw [← Set.inter_union_sdiff (Set.Ioi (0 : ℝ)) (Set.Ioc (1 / 2 : ℝ) (3 / 2)),
    Set.inter_eq_right.mpr hsub,
    setIntegral_union disjoint_sdiff_self_right
      (measurableSet_Ioi.diff measurableSet_Ioc)
      (hint_cpow.congr_fun heq.symm measurableSet_Ioc)
      (integrableOn_zero.congr_fun hzero.symm (measurableSet_Ioi.diff measurableSet_Ioc)),
    setIntegral_congr_fun measurableSet_Ioc heq,
    setIntegral_congr_fun (measurableSet_Ioi.diff measurableSet_Ioc) hzero]
  simp only [Pi.zero_apply, integral_zero, add_zero,
    ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)]
  rw [integral_cpow (Or.inl (by simp : (-1 : ℝ) < ((p : ℂ) * I).re))]
  push_cast
  rw [add_comm ((p : ℂ) * I) 1]

private noncomputable def unifHalfThreeHalvesNum (p : ℝ) : ℂ :=
  (3 / 2 : ℂ) * Complex.exp (((Real.log (3 / 2) : ℂ) * ((p : ℂ) * I))) -
    (1 / 2 : ℂ) * Complex.exp (((Real.log (1 / 2) : ℂ) * ((p : ℂ) * I)))

private lemma mellinOne_uniformHalfThreeHalves_eq (p : ℝ) :
    mellinOne (uniformPDFReal (1 / 2) (3 / 2)) p =
      unifHalfThreeHalvesNum p / (1 + (p : ℂ) * I) := by
  rw [mellinOne_uniformHalfThreeHalves]
  have h32 : (3 / 2 : ℂ) ^ (1 + (p : ℂ) * I) =
      (3 / 2 : ℂ) * Complex.exp ((Real.log (3 / 2) : ℂ) * ((p : ℂ) * I)) := by
    rw [Complex.cpow_add _ _ (by norm_num), Complex.cpow_one,
      Complex.cpow_def_of_ne_zero (by norm_num),
      show Complex.log (3 / 2 : ℂ) = (Real.log (3 / 2) : ℂ) from by
        rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_log (by norm_num)]]
  have h12 : (1 / 2 : ℂ) ^ (1 + (p : ℂ) * I) =
      (1 / 2 : ℂ) * Complex.exp ((Real.log (1 / 2) : ℂ) * ((p : ℂ) * I)) := by
    rw [Complex.cpow_add _ _ (by norm_num), Complex.cpow_one,
      Complex.cpow_def_of_ne_zero (by norm_num),
      show Complex.log (1 / 2 : ℂ) = (Real.log (1 / 2) : ℂ) from by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_log (by norm_num)]]
  rw [h32, h12, unifHalfThreeHalvesNum]

private lemma norm_unifHalfThreeHalvesNum_bounds (p : ℝ) :
    1 ≤ ‖unifHalfThreeHalvesNum p‖ ∧ ‖unifHalfThreeHalvesNum p‖ ≤ 2 := by
  have hnorm1 : ‖(3 / 2 : ℂ) * Complex.exp ((Real.log (3 / 2) : ℂ) * ((p : ℂ) * I))‖ = 3 / 2 := by
    rw [norm_mul, Complex.norm_exp]
    have hre : ((Real.log (3 / 2) : ℂ) * ((p : ℂ) * I)).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one, show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num]
  have hnorm2 : ‖(1 / 2 : ℂ) * Complex.exp ((Real.log (1 / 2) : ℂ) * ((p : ℂ) * I))‖ = 1 / 2 := by
    rw [norm_mul, Complex.norm_exp]
    have hre : ((Real.log (1 / 2) : ℂ) * ((p : ℂ) * I)).re = 0 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre, Real.exp_zero, mul_one, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  dsimp only [unifHalfThreeHalvesNum]
  constructor
  · have hrev := norm_sub_norm_le
      ((3 / 2 : ℂ) * Complex.exp ((Real.log (3 / 2) : ℂ) * ((p : ℂ) * I)))
      ((1 / 2 : ℂ) * Complex.exp ((Real.log (1 / 2) : ℂ) * ((p : ℂ) * I)))
    rw [hnorm1, hnorm2] at hrev
    linarith
  · exact (norm_sub_le _ _).trans (by rw [hnorm1, hnorm2]; norm_num)

private lemma hasDerivAt_unifHalfThreeHalvesNum (p : ℝ) :
    HasDerivAt unifHalfThreeHalvesNum
      ((3 / 2 : ℂ) * ((Real.log (3 / 2) : ℂ) * I *
        Complex.exp ((Real.log (3 / 2) : ℂ) * ((p : ℂ) * I))) -
        (1 / 2 : ℂ) * ((Real.log (1 / 2) : ℂ) * I *
        Complex.exp ((Real.log (1 / 2) : ℂ) * ((p : ℂ) * I)))) p := by
  have hd : ∀ c : ℝ, HasDerivAt
      (fun t : ℝ ↦ Complex.exp ((c : ℂ) * ((t : ℂ) * I)))
      ((c : ℂ) * I * Complex.exp ((c : ℂ) * ((p : ℂ) * I))) p := fun c ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ (c : ℂ) * ((t : ℂ) * I)) ((c : ℂ) * I) p := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := p)).mul_const I).const_mul (c : ℂ)
    exact (hlin.cexp).congr_deriv (by ring)
  exact ((hd (Real.log (3 / 2))).const_mul (3 / 2 : ℂ)).sub
    ((hd (Real.log (1 / 2))).const_mul (1 / 2 : ℂ))

/-- The uniform error density `U_{(0.5, 1.5)}` (`uniformPDFReal (1 / 2) (3 / 2)`) satisfies
literal `AssumptionB1Literal` with smoothness index $\kappa = 1$. -/
theorem assumptionB1Literal_uniformHalfThreeHalves :
    AssumptionB1Literal (uniformPDFReal (1 / 2) (3 / 2)) 1
      (1 / Real.sqrt 2) (2 * Real.sqrt 2)
      (Real.sqrt 2 * ((3 / 2 : ℝ) * |Real.log (3 / 2)| +
        (1 / 2 : ℝ) * |Real.log (1 / 2)|) + 4) := by
  have h1ne : ∀ p : ℝ, (1 : ℂ) + (p : ℂ) * I ≠ 0 := fun p h ↦ by
    have hr := congrArg Complex.re h; simp at hr
  have hg_int : (∫ x in Set.Ioi (0 : ℝ), uniformPDFReal (1 / 2) (3 / 2) x) = 1 := by
    have hprob := isProbabilityMeasure_uniformMeasure (by norm_num : (1 / 2 : ℝ) < 3 / 2)
    have hint := integral_uniformMeasure (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) (fun _ ↦ (1 : ℝ))
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one,
      intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2),
      MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter] at hint
    have heq : Set.EqOn (uniformPDFReal (1 / 2) (3 / 2)) (fun _ ↦ (1 : ℝ))
        (Set.Ioc (1 / 2 : ℝ) (3 / 2)) := fun x hx ↦ by rw [uniformPDFReal_of_mem hx]; norm_num
    have hzero : Set.EqOn (uniformPDFReal (1 / 2) (3 / 2)) 0
        (Set.Ioi (0 : ℝ) \ Set.Ioc (1 / 2 : ℝ) (3 / 2)) := fun x hx ↦
      uniformPDFReal_of_notMem hx.2
    have hsub : Set.Ioc (1 / 2 : ℝ) (3 / 2) ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦
      lt_of_lt_of_le (by norm_num) hx.1.le
    rw [← Set.inter_union_sdiff (Set.Ioi (0 : ℝ)) (Set.Ioc (1 / 2 : ℝ) (3 / 2)),
      Set.inter_eq_right.mpr hsub,
      setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioi.diff measurableSet_Ioc)
        ((integrableOn_const (by simp : volume (Set.Ioc (1 / 2 : ℝ) (3 / 2)) ≠ ⊤)).congr_fun
          heq.symm measurableSet_Ioc)
        (integrableOn_zero.congr_fun hzero.symm (measurableSet_Ioi.diff measurableSet_Ioc)),
      setIntegral_congr_fun measurableSet_Ioc heq,
      setIntegral_congr_fun (measurableSet_Ioi.diff measurableSet_Ioc) hzero]
    simp only [Pi.zero_apply, integral_zero, add_zero, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Ioc]
    norm_num
  have hderiv : ∀ p : ℝ, HasDerivAt (mellinOne (uniformPDFReal (1 / 2) (3 / 2)))
      (((3 / 2 : ℂ) * ((Real.log (3 / 2) : ℂ) * I *
        Complex.exp ((Real.log (3 / 2) : ℂ) * ((p : ℂ) * I))) -
        (1 / 2 : ℂ) * ((Real.log (1 / 2) : ℂ) * I *
        Complex.exp ((Real.log (1 / 2) : ℂ) * ((p : ℂ) * I)))) / (1 + (p : ℂ) * I) -
        unifHalfThreeHalvesNum p * I / (1 + (p : ℂ) * I) ^ 2) p := fun p ↦ by
    rw [funext mellinOne_uniformHalfThreeHalves_eq]
    have hd_den : HasDerivAt (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * I) I p := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := p)).mul_const I).const_add (1 : ℂ)
    exact ((hasDerivAt_unifHalfThreeHalvesNum p).div hd_den (h1ne p)).congr_deriv (by
      field_simp [h1ne p])
  refine
    { hκ := zero_lt_one
      hc := by positivity
      hcC := by
        rw [one_div, inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr (by norm_num))]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      hD := by positivity
      hg_meas := measurable_uniformPDFReal
      hg_nonneg := fun x ↦ by
        by_cases hx : x ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2)
        · rw [uniformPDFReal_of_mem hx]; norm_num
        · rw [uniformPDFReal_of_notMem hx]
      hg_int_one := hg_int
      hg_diff := fun p ↦ (hderiv p).differentiableAt
      hg_lower := fun p ↦ by
        rw [mellinOne_uniformHalfThreeHalves_eq, norm_div, Real.rpow_neg_one,
          div_eq_mul_inv ‖unifHalfThreeHalvesNum p‖, ← norm_inv]
        have hlo := (norm_unifHalfThreeHalvesNum_bounds p).1
        have hinv := (norm_inv_add_real_mul_I_bounds zero_lt_one p).1
        rw [show max (1 : ℝ) 1 = 1 by norm_num, inv_one, one_mul] at hinv
        calc 1 / Real.sqrt 2 * (1 + |p|)⁻¹
            ≤ 1 * (1 + |p|)⁻¹ :=
              mul_le_mul_of_nonneg_right (by
                rw [one_div, inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by norm_num))
                (by positivity)
          _ ≤ 1 * ‖((1 : ℂ) + (p : ℂ) * I)⁻¹‖ := mul_le_mul_of_nonneg_left hinv zero_le_one
          _ ≤ ‖unifHalfThreeHalvesNum p‖ * ‖((1 : ℂ) + (p : ℂ) * I)⁻¹‖ :=
              mul_le_mul_of_nonneg_right hlo (norm_nonneg _)
      hg_upper := fun p ↦ by
        rw [mellinOne_uniformHalfThreeHalves_eq, norm_div, Real.rpow_neg_one, div_eq_mul_inv,
          ← norm_inv]
        have hup := (norm_unifHalfThreeHalvesNum_bounds p).2
        have hinv := (norm_inv_add_real_mul_I_bounds zero_lt_one p).2.1
        rw [show min (1 : ℝ) 1 = 1 by norm_num, div_one] at hinv
        calc ‖unifHalfThreeHalvesNum p‖ * ‖((1 : ℂ) + (p : ℂ) * I)⁻¹‖
            ≤ 2 * (Real.sqrt 2 * (1 + |p|)⁻¹) :=
              mul_le_mul hup hinv (norm_nonneg _) (by positivity)
          _ = 2 * Real.sqrt 2 * (1 + |p|)⁻¹ := by ring
      hg_deriv := fun p ↦ by
        rw [(hderiv p).deriv, Real.rpow_neg_one]
        have hinv1 := (norm_inv_add_real_mul_I_bounds zero_lt_one p).2.1
        have hinv2 := (norm_inv_add_real_mul_I_bounds zero_lt_one p).2.2
        rw [show min (1 : ℝ) 1 = 1 by norm_num, div_one] at hinv1
        rw [show min (1 : ℝ) 1 = 1 by norm_num, one_pow, div_one] at hinv2
        have hnum_d : ‖(3 / 2 : ℂ) * ((Real.log (3 / 2) : ℂ) * I *
              Complex.exp ((Real.log (3 / 2) : ℂ) * ((p : ℂ) * I))) -
              (1 / 2 : ℂ) * ((Real.log (1 / 2) : ℂ) * I *
              Complex.exp ((Real.log (1 / 2) : ℂ) * ((p : ℂ) * I)))‖ ≤
            (3 / 2 : ℝ) * |Real.log (3 / 2)| + (1 / 2 : ℝ) * |Real.log (1 / 2)| := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_exp]
            have hre : ((Real.log (3 / 2) : ℂ) * ((p : ℂ) * I)).re = 0 := by simp
            rw [hre, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
              show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num]
          · rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_exp]
            have hre : ((Real.log (1 / 2) : ℂ) * ((p : ℂ) * I)).re = 0 := by
              simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_re, Complex.I_im]
              ring
            rw [hre, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
              show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        have hp2_le : (1 + |p|) ^ (-2 : ℝ) ≤ (1 + |p|)⁻¹ := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p]) (by norm_num)
        have hsec : ‖unifHalfThreeHalvesNum p * I / (1 + (p : ℂ) * I) ^ 2‖ ≤ 4 * (1 + |p|)⁻¹ := by
          rw [show unifHalfThreeHalvesNum p * I / (1 + (p : ℂ) * I) ^ 2 =
              unifHalfThreeHalvesNum p * (I / (1 + (p : ℂ) * I) ^ 2) by ring,
            norm_mul, ← norm_neg (I / (1 + (p : ℂ) * I) ^ 2)]
          calc ‖unifHalfThreeHalvesNum p‖ * ‖-(I / ((1 : ℂ) + (p : ℂ) * I) ^ 2)‖
              ≤ 2 * (2 * (1 + |p|) ^ (-2 : ℝ)) :=
                mul_le_mul (norm_unifHalfThreeHalvesNum_bounds p).2 hinv2 (norm_nonneg _)
                  (by positivity)
            _ ≤ 2 * (2 * (1 + |p|)⁻¹) := by gcongr
            _ = 4 * (1 + |p|)⁻¹ := by ring
        calc ‖_ - unifHalfThreeHalvesNum p * I / (1 + (p : ℂ) * I) ^ 2‖
            ≤ ‖_ / (1 + (p : ℂ) * I)‖ + ‖unifHalfThreeHalvesNum p * I / (1 + (p : ℂ) * I) ^ 2‖ :=
              norm_sub_le _ _
          _ ≤ ((3 / 2 : ℝ) * |Real.log (3 / 2)| + (1 / 2 : ℝ) * |Real.log (1 / 2)|) *
                (Real.sqrt 2 * (1 + |p|)⁻¹) + 4 * (1 + |p|)⁻¹ := by
              refine add_le_add ?_ hsec
              rw [norm_div, div_eq_mul_inv, ← norm_inv]
              exact mul_le_mul hnum_d hinv1 (norm_nonneg _) (by positivity)
          _ = (Real.sqrt 2 * ((3 / 2 : ℝ) * |Real.log (3 / 2)| +
                (1 / 2 : ℝ) * |Real.log (1 / 2)|) + 4) * (1 + |p|)⁻¹ := by ring }

/-- **Refutation of strengthened `AssumptionB1` for `U_{(0.5, 1.5)}`**: because `U_{(0.5, 1.5)}`
has jump discontinuities at $x = 1/2$ and $x = 3/2$, the derivative $|(g^{mt})'(p)|$ oscillates
with amplitude $\asymp |p|^{-1}$ along $p_k = 2\pi k / \ln 3$ and violates the $(1+|p|)^{-\kappa-1}$
decay required in `AssumptionB1` for every $(\kappa, c, C, D)$. -/
theorem not_assumptionB1_uniformHalfThreeHalves (κ c C D : ℝ) :
    ¬ AssumptionB1 (uniformPDFReal (1 / 2) (3 / 2)) κ c C D := by
  intro hB1
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let p : ℕ → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ) / Real.log 3
  have hp_pos : ∀ k : ℕ, 1 ≤ k → 0 < p k := fun k hk ↦ by
    dsimp only [p]; positivity
  have hexp_eq : ∀ k : ℕ,
      Complex.exp ((Real.log (3 / 2) : ℂ) * ((p k : ℂ) * I)) =
        Complex.exp ((Real.log (1 / 2) : ℂ) * ((p k : ℂ) * I)) := fun k ↦ by
    have hlog_eq : Real.log (3 / 2 : ℝ) = Real.log (1 / 2 : ℝ) + Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hmul : (Real.log (3 / 2) : ℂ) * ((p k : ℂ) * I) =
        (Real.log (1 / 2) : ℂ) * ((p k : ℂ) * I) +
          (k : ℂ) * (2 * Real.pi * I) := by
      dsimp only [p]
      push_cast [hlog_eq]
      have hl : (Real.log 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog3.ne'
      field_simp [hl]
    rw [hmul, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hN_at : ∀ k : ℕ, unifHalfThreeHalvesNum (p k) =
      Complex.exp ((Real.log (1 / 2) : ℂ) * ((p k : ℂ) * I)) := fun k ↦ by
    dsimp only [unifHalfThreeHalvesNum]
    rw [hexp_eq k]; ring
  have hκ_ge1 : 1 ≤ κ := by
    by_contra hlt
    push Not at hlt
    have h1 : ∀ k : ℕ, 1 ≤ k → (1 + p k) ^ (1 - κ) ≤ Real.sqrt 2 / c := fun k hk ↦ by
      have hp_k := hp_pos k hk
      have hlo := hB1.hg_lower (p k)
      rw [mellinOne_uniformHalfThreeHalves_eq, norm_div, hN_at k] at hlo
      have hnormN : ‖Complex.exp ((Real.log (1 / 2) : ℂ) * ((p k : ℂ) * I))‖ = 1 := by
        rw [Complex.norm_exp, show ((Real.log (1 / 2) : ℂ) * ((p k : ℂ) * I)).re = 0 by
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]
          ring, Real.exp_zero]
      have hinv := (norm_inv_add_real_mul_I_bounds zero_lt_one (p k)).2.1
      rw [show min (1 : ℝ) 1 = 1 by norm_num, div_one, norm_inv,
        abs_of_pos hp_k] at hinv
      rw [hnormN, one_div, abs_of_pos hp_k] at hlo
      have hc := hB1.hc
      have hcomb : c * (1 + p k) ^ (-κ) ≤ Real.sqrt 2 * (1 + p k)⁻¹ := hlo.trans hinv
      have hpow_pos : 0 < (1 + p k) ^ (-κ) := by positivity
      calc (1 + p k) ^ (1 - κ) = (1 + p k) ^ (-κ) * (1 + p k) := by
            rw [sub_eq_add_neg, add_comm 1 (-κ), Real.rpow_add (by positivity), Real.rpow_one]
        _ ≤ (Real.sqrt 2 / c * (1 + p k)⁻¹) * (1 + p k) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_mul_eq_mul_div]
            exact (le_div_iff₀' hc).mpr hcomb
        _ = Real.sqrt 2 / c := by
            rw [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    have htend : Tendsto (fun k : ℕ ↦ (1 + p k) ^ (1 - κ)) atTop atTop := by
      have hp_top : Tendsto p atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop
          (by positivity : 0 < 2 * Real.pi)).atTop_div_const hlog3
      exact (tendsto_rpow_atTop (by linarith)).comp
        (tendsto_atTop_mono (fun j ↦ le_add_of_nonneg_left zero_le_one) hp_top)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (htend.eventually_gt_atTop (Real.sqrt 2 / c))
    linarith [hK (max K 1) (le_max_left K 1), h1 (max K 1) (le_max_right K 1)]
  let α₀ : ℝ := (3 / 2 : ℝ) * Real.log (3 / 2) - (1 / 2 : ℝ) * Real.log (1 / 2)
  have hα₀_pos : 0 < α₀ := by
    have hl1 : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hl3 : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
    dsimp only [α₀]; linarith
  have hderiv_at : ∀ k : ℕ, deriv (mellinOne (uniformPDFReal (1 / 2) (3 / 2))) (p k) =
      (((α₀ : ℂ) * I) * Complex.exp ((Real.log (1 / 2) : ℂ) * ((p k : ℂ) * I))) /
        (1 + (p k : ℂ) * I) -
      Complex.exp ((Real.log (1 / 2) : ℂ) * ((p k : ℂ) * I)) * I / (1 + (p k : ℂ) * I) ^ 2 := by
    intro k
    have h1ne : (1 : ℂ) + (p k : ℂ) * I ≠ 0 := by
      intro h; have hr := congrArg Complex.re h; simp at hr
    have hd_den : HasDerivAt (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * I) I (p k) := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := p k)).mul_const I).const_add (1 : ℂ)
    have hd := ((hasDerivAt_unifHalfThreeHalvesNum (p k)).div hd_den h1ne).deriv
    rw [show (unifHalfThreeHalvesNum / fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * I) =
        fun t ↦ unifHalfThreeHalvesNum t / (1 + (t : ℂ) * I) from rfl] at hd
    rw [show mellinOne (uniformPDFReal (1 / 2) (3 / 2)) =
        fun t ↦ unifHalfThreeHalvesNum t / (1 + (t : ℂ) * I) from
      funext mellinOne_uniformHalfThreeHalves_eq]
    rw [hd, hN_at k, hexp_eq k]
    push_cast [α₀]
    field_simp [h1ne]
  have h_lower_lim : ∀ k : ℕ, 1 ≤ k →
      α₀ * ((1 + p k) * ‖(1 : ℂ) + (p k : ℂ) * I‖⁻¹) ≤
        D * (1 + p k)⁻¹ + (1 + p k) * ‖(1 : ℂ) + (p k : ℂ) * I‖⁻¹ ^ 2 := fun k hk ↦ by
    have hp_k := hp_pos k hk
    have hnormE : ‖Complex.exp ((Real.log (1 / 2) : ℂ) * ((p k : ℂ) * I))‖ = 1 := by
      rw [Complex.norm_exp, show ((Real.log (1 / 2) : ℂ) * ((p k : ℂ) * I)).re = 0 by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring, Real.exp_zero]
    have hrev := norm_sub_norm_le
      ((((α₀ : ℂ) * I) * Complex.exp ((Real.log (1 / 2) : ℂ) * ((p k : ℂ) * I))) /
        (1 + (p k : ℂ) * I))
      (Complex.exp ((Real.log (1 / 2) : ℂ) * ((p k : ℂ) * I)) * I / (1 + (p k : ℂ) * I) ^ 2)
    rw [← hderiv_at k] at hrev
    have hn1 : ‖(((α₀ : ℂ) * I) * Complex.exp ((Real.log (1 / 2) : ℂ) * ((p k : ℂ) * I))) /
        (1 + (p k : ℂ) * I)‖ = α₀ * ‖(1 : ℂ) + (p k : ℂ) * I‖⁻¹ := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα₀_pos.le,
        Complex.norm_I, hnormE, mul_one, mul_one, div_eq_mul_inv]
    have hn2 : ‖Complex.exp ((Real.log (1 / 2) : ℂ) * ((p k : ℂ) * I)) * I /
        (1 + (p k : ℂ) * I) ^ 2‖ = ‖(1 : ℂ) + (p k : ℂ) * I‖⁻¹ ^ 2 := by
      rw [norm_div, norm_mul, hnormE, Complex.norm_I, mul_one, norm_pow, one_div, inv_pow]
    rw [hn1, hn2] at hrev
    have hdg := hB1.hg_deriv (p k)
    rw [abs_of_pos hp_k] at hdg
    have hpow_le : (1 + p k) ^ (-κ - 1) ≤ (1 + p k) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hdg2 : ‖deriv (mellinOne (uniformPDFReal (1 / 2) (3 / 2))) (p k)‖ ≤
        D * (1 + p k) ^ (-2 : ℝ) :=
      hdg.trans (mul_le_mul_of_nonneg_left hpow_le hB1.hD.le)
    have hcomb := hrev.trans hdg2
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 1 + p k)
    rw [mul_sub] at hmul
    have hleft : (1 + p k) * (D * (1 + p k) ^ (-2 : ℝ)) = D * (1 + p k)⁻¹ := by
      have hne : 1 + p k ≠ 0 := by positivity
      rw [Real.rpow_neg (by positivity), Real.rpow_two, sq, mul_inv, ← mul_assoc,
        mul_comm (1 + p k) D, mul_assoc D, ← mul_assoc (1 + p k), mul_inv_cancel₀ hne, one_mul]
    linarith
  have h1_ratio : ∀ k : ℕ, 1 ≤ k → 1 ≤ (1 + p k) * ‖(1 : ℂ) + (p k : ℂ) * I‖⁻¹ ∧
      (1 + p k) * ‖(1 : ℂ) + (p k : ℂ) * I‖⁻¹ ≤ Real.sqrt 2 := fun k hk ↦ by
    have hp_k := hp_pos k hk
    have hbounds := norm_inv_add_real_mul_I_bounds zero_lt_one (p k)
    rw [show max (1 : ℝ) 1 = 1 by norm_num, inv_one, one_mul,
      show min (1 : ℝ) 1 = 1 by norm_num, div_one, norm_inv, abs_of_pos hp_k] at hbounds
    constructor
    · calc (1 : ℝ) = (1 + p k) * (1 + p k)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
        _ ≤ (1 + p k) * ‖(1 : ℂ) + (p k : ℂ) * I‖⁻¹ :=
            mul_le_mul_of_nonneg_left hbounds.1 (by positivity)
    · calc (1 + p k) * ‖(1 : ℂ) + (p k : ℂ) * I‖⁻¹
          ≤ (1 + p k) * (Real.sqrt 2 * (1 + p k)⁻¹) :=
            mul_le_mul_of_nonneg_left hbounds.2.1 (by positivity)
        _ = Real.sqrt 2 * ((1 + p k) * (1 + p k)⁻¹) := by ring
        _ = Real.sqrt 2 := by rw [mul_inv_cancel₀ (by positivity), mul_one]
  have hp_top : Tendsto p atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by positivity : 0 < 2 * Real.pi)).atTop_div_const hlog3
  have h_inv_top : Tendsto (fun k : ℕ ↦ (1 + p k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (fun j ↦ le_add_of_nonneg_left zero_le_one) hp_top)
  have h_rhs : Tendsto (fun k : ℕ ↦ D * (1 + p k)⁻¹ + 2 * (1 + p k)⁻¹) atTop (𝓝 0) := by
    simpa using (h_inv_top.const_mul D).add (h_inv_top.const_mul 2)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (h_rhs.eventually (gt_mem_nhds hα₀_pos))
  let k := max K 1
  have hk1 : 1 ≤ k := le_max_right K 1
  have hlo1 := (h1_ratio k hk1).1
  have hup1 := (h1_ratio k hk1).2
  have hpk := hp_pos k hk1
  have hinv_k : ‖(1 : ℂ) + (p k : ℂ) * I‖⁻¹ ≤ Real.sqrt 2 * (1 + p k)⁻¹ := by
    have hbounds := norm_inv_add_real_mul_I_bounds zero_lt_one (p k)
    rw [show min (1 : ℝ) 1 = 1 by norm_num, div_one, norm_inv, abs_of_pos hpk] at hbounds
    exact hbounds.2.1
  have hterm2 : (1 + p k) * ‖(1 : ℂ) + (p k : ℂ) * I‖⁻¹ ^ 2 ≤ 2 * (1 + p k)⁻¹ := by
    have h1 := mul_le_mul hup1 hinv_k (by positivity) (by positivity)
    calc (1 + p k) * ‖(1 : ℂ) + (p k : ℂ) * I‖⁻¹ ^ 2
        = ((1 + p k) * ‖(1 : ℂ) + (p k : ℂ) * I‖⁻¹) * ‖(1 : ℂ) + (p k : ℂ) * I‖⁻¹ := by ring
      _ ≤ Real.sqrt 2 * (Real.sqrt 2 * (1 + p k)⁻¹) := h1
      _ = 2 * (1 + p k)⁻¹ := by rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  have h_contra := h_lower_lim k hk1
  have hlt : D * (1 + p k)⁻¹ + 2 * (1 + p k)⁻¹ < α₀ := hK k (le_max_left K 1)
  have hle_lhs : α₀ ≤ α₀ * ((1 + p k) * ‖(1 : ℂ) + (p k : ℂ) * I‖⁻¹) :=
    le_mul_of_one_le_right hα₀_pos.le hlo1
  linarith

end ErrorDistributions

/-! ### 3. Section 4.2 Stationary 30-Dependent Weibull(2, 5) Witness -/

section Section42Witness

private def minWindow (m : ℕ) (z : ℕ → ℝ) : ℝ :=
  Nat.rec (z 0) (fun k acc ↦ min acc (z (k + 1))) m

private lemma minWindow_zero (z : ℕ → ℝ) : minWindow 0 z = z 0 := rfl

private lemma minWindow_succ (m : ℕ) (z : ℕ → ℝ) :
    minWindow (m + 1) z = min (minWindow m z) (z (m + 1)) := rfl

private lemma measurable_minWindow (m : ℕ) : Measurable (minWindow m) := by
  induction m with
  | zero => exact measurable_pi_apply 0
  | succ m ih => exact ih.min (measurable_pi_apply (m + 1))

private lemma lt_minWindow_iff {m : ℕ} {r : ℝ} {z : ℕ → ℝ} :
    r < minWindow m z ↔ ∀ j ≤ m, r < z j := by
  induction m with
  | zero => simp [minWindow_zero]
  | succ m ih =>
    rw [minWindow_succ, lt_min_iff, ih]
    exact ⟨fun ⟨h1, h2⟩ j hj ↦ by
      rcases eq_or_lt_of_le hj with rfl | hlt; exacts [h2, h1 j (by omega)],
      fun h ↦ ⟨fun j hj ↦ h j (by omega), h (m + 1) le_rfl⟩⟩

private lemma minWindow_eq_of_eqOn {m : ℕ} {z₁ z₂ : ℕ → ℝ} (h : ∀ j ≤ m, z₁ j = z₂ j) :
    minWindow m z₁ = minWindow m z₂ := by
  induction m with
  | zero => exact h 0 le_rfl
  | succ m ih =>
    rw [minWindow_succ, minWindow_succ, ih (fun j hj ↦ h j (by omega)), h (m + 1) le_rfl]

private lemma measurable_minWindow_shift (m i : ℕ) :
    Measurable[MeasurableSpace.comap (fun (ω : ℕ → ℝ) (r : Fin (i + m + 1)) ↦ ω r.1) inferInstance]
      (fun ω : ℕ → ℝ ↦ minWindow m (fun k ↦ ω (i + k))) := by
  let g : (Fin (i + m + 1) → ℝ) → ℝ := fun v ↦
    minWindow m (fun k ↦ if h : i + k < i + m + 1 then v ⟨i + k, h⟩ else 0)
  have hg_meas : Measurable g := by
    have hg' : ∀ n ≤ m, Measurable fun v : Fin (i + m + 1) → ℝ ↦
        minWindow n (fun k ↦ if h : i + k < i + m + 1 then v ⟨i + k, h⟩ else 0) := by
      intro n hn
      induction n with
      | zero =>
        simp only [minWindow_zero, Nat.add_zero, show i < i + m + 1 by omega, ↓reduceDIte]
        exact measurable_pi_apply (⟨i, by omega⟩ : Fin (i + m + 1))
      | succ n ih =>
        simp only [minWindow_succ]
        refine (ih (by omega)).min ?_
        by_cases hlt : i + (n + 1) < i + m + 1
        · simp only [hlt, ↓reduceDIte]
          exact measurable_pi_apply (⟨i + (n + 1), hlt⟩ : Fin (i + m + 1))
        · simp [hlt]
    exact hg' m le_rfl
  have hfn : (fun ω : ℕ → ℝ ↦ minWindow m (fun k ↦ ω (i + k))) =
      g ∘ (fun (ω : ℕ → ℝ) (r : Fin (i + m + 1)) ↦ ω r.1) := by
    ext ω
    dsimp only [Function.comp_apply, g]
    exact minWindow_eq_of_eqOn fun k hk ↦ by
      have hlt : i + k < i + m + 1 := by omega
      simp [hlt]
  rw [hfn]
  exact hg_meas.comp (measurable_iff_comap_le.mpr le_rfl)

/-- **Section 4.2 witness**: there exists a strictly stationary $30$-dependent real process
$(X_j)_{j \in \mathbb{N}}$ whose marginal distribution at every time step $j$ is the Weibull
distribution with shape parameter $a = 2$ and scale parameter $b = 5$. -/
theorem exists_stationary_thirtyDependent_weibull :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      IsStationaryProcess X P ∧
      (∀ j : ℕ, Measurable (X j)) ∧
      IsAlphaMDependent X P 30 ∧
      (∀ j : ℕ, HasLaw (X j) (weibullMeasure 2 5) P) := by
  let μ₀ : Measure ℝ := expMeasure (1 / 775 : ℝ)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_expMeasure (by norm_num)
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let Φ : (ℕ → ℝ) → ℝ := fun z ↦ Real.sqrt (max 0 (minWindow 30 z))
  have hΦ_meas : Measurable Φ := (measurable_const.max (measurable_minWindow 30)).sqrt
  let coord : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have hcoord_indep : iIndepFun coord P :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hcoord_stat : IsStationaryProcess coord P := by
    refine IsErgodicProcess.isStationaryProcess
      (isErgodicProcess_of_iIndepFun_identDistrib hcoord_indep fun n ↦ ?_)
    exact ⟨(measurable_pi_apply n).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      dsimp only [P, coord]
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  let X : ℕ → (ℕ → ℝ) → ℝ := slidingBlockFactor Φ coord
  have hX_meas : ∀ j : ℕ, Measurable (X j) := fun j ↦ by
    have heq : X j = fun ω ↦ Φ (fun k ↦ ω (j + k)) := by
      ext ω
      simp only [X, slidingBlockFactor_apply]
      congr 1; ext k
      exact TauCeti.Probability.processShift_apply coord j k ω
    rw [heq]
    exact (measurable_const.max ((measurable_minWindow 30).comp
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (j + k)))).sqrt
  have hX_stat : IsStationaryProcess X P := hcoord_stat.slidingBlockFactor hΦ_meas
  have hX_dep : IsAlphaMDependent X P 30 := by
    rw [isAlphaMDependent_iff_forall_indep hX_meas]
    intro k
    have hdisj : Disjoint (Set.Iic (k + 30)) (Set.Ici (k + 31)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Set.mem_Iic, Set.mem_Ici] at h1 h2; omega
    have hind := indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le)
      hcoord_indep.iIndep hdisj
    have hpast : pastSigmaAt X k ≤ ⨆ i ∈ Set.Iic (k + 30),
        MeasurableSpace.comap (coord i) inferInstance := by
      rw [pastSigmaAt_def]
      refine iSup₂_le fun j hj ↦ ?_
      refine Measurable.comap_le ?_
      have heq : X j = fun ω ↦ Real.sqrt (max 0 (minWindow 30 (fun r ↦ ω (j + r)))) := by
        ext ω
        simp only [X, slidingBlockFactor_apply, Φ]
        congr 3; ext r
        exact TauCeti.Probability.processShift_apply coord j r ω
      rw [heq]
      have hm1 := measurable_minWindow_shift 30 j
      have hm2 : MeasurableSpace.comap (fun (ω : ℕ → ℝ) (r : Fin (j + 30 + 1)) ↦ ω r.1)
          inferInstance ≤ ⨆ i ∈ Set.Iic (k + 30),
            MeasurableSpace.comap (coord i) inferInstance := by
        refine Measurable.comap_le (@Measurable.of_eval _ _ _
          (⨆ i ∈ Set.Iic (k + 30), MeasurableSpace.comap (coord i) inferInstance)
          _ _ fun r ↦ ?_)
        have hr_le : r.1 ∈ Set.Iic (k + 30) := by
          simp only [Set.mem_Iic]; exact Nat.le_trans (Nat.lt_succ_iff.mp r.2) (by omega)
        exact (le_biSup (fun i ↦ MeasurableSpace.comap (coord i) inferInstance) hr_le) |>
          fun h ↦ Measurable.mono (measurable_iff_comap_le.mpr h) le_rfl le_rfl
      exact (measurable_const.max (hm1.mono hm2 le_rfl)).sqrt
    have hfut : futureSigmaAt X (k + 31) ≤ ⨆ i ∈ Set.Ici (k + 31),
        MeasurableSpace.comap (coord i) inferInstance := by
      rw [futureSigmaAt_def]
      refine iSup₂_le fun j hj ↦ ?_
      refine Measurable.comap_le ?_
      have heq : X j = fun ω ↦ Real.sqrt (max 0 (minWindow 30 (fun r ↦ ω (j + r)))) := by
        ext ω
        simp only [X, slidingBlockFactor_apply, Φ]
        congr 3; ext r
        exact TauCeti.Probability.processShift_apply coord j r ω
      rw [heq]
      have hm1 : Measurable[⨆ i ∈ Set.Ici (k + 31), MeasurableSpace.comap (coord i) inferInstance]
          (fun ω : ℕ → ℝ ↦ minWindow 30 (fun r ↦ ω (j + r))) := by
        have hpi : Measurable[⨆ i ∈ Set.Ici (k + 31), MeasurableSpace.comap (coord i) inferInstance]
            (fun (ω : ℕ → ℝ) (r : ℕ) ↦ ω (j + r)) := by
          refine @Measurable.of_eval _ _ _
            (⨆ i ∈ Set.Ici (k + 31), MeasurableSpace.comap (coord i) inferInstance)
            _ _ fun r ↦ ?_
          have hr_ge : j + r ∈ Set.Ici (k + 31) := by simp only [Set.mem_Ici]; omega
          exact Measurable.mono (measurable_iff_comap_le.mpr
            (le_biSup (fun i ↦ MeasurableSpace.comap (coord i) inferInstance) hr_ge))
            le_rfl le_rfl
        exact (measurable_minWindow 30).comp hpi
      exact (measurable_const.max hm1).sqrt
    exact indep_of_indep_of_le hind hpast hfut
  have hlaw0 : P.map (X 0) = weibullMeasure 2 5 := by
    have hw_prob : IsProbabilityMeasure (weibullMeasure 2 5) :=
      isProbabilityMeasure_weibullMeasure (by norm_num) (by norm_num)
    have hm_prob : IsProbabilityMeasure (P.map (X 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hX_meas 0).aemeasurable).mpr hP_prob
    refine Measure.eq_of_cdf (P.map (X 0)) (weibullMeasure 2 5) ?_
    ext x
    rw [cdf_weibullMeasure_eq (by norm_num) (by norm_num) x, cdf_eq_real,
      map_measureReal_apply (hX_meas 0) measurableSet_Iic]
    have hX0_eq : X 0 = fun ω ↦ Real.sqrt (max 0 (minWindow 30 ω)) := by
      ext ω
      simp only [X, slidingBlockFactor_apply, Φ]
      congr 3; ext r
      rw [TauCeti.Probability.processShift_apply, zero_add]
    by_cases hx : x ≤ 0
    · simp only [hx, ite_true]
      have hsub : X 0 ⁻¹' Set.Iic x ⊆ ⋃ j ∈ Finset.range 31, {ω : ℕ → ℝ | ω j ≤ 0} := by
        intro ω hω
        simp only [Set.mem_preimage, Set.mem_Iic, hX0_eq] at hω
        have hsqrt0 : Real.sqrt (max 0 (minWindow 30 ω)) = 0 :=
          le_antisymm (hω.trans hx) (Real.sqrt_nonneg _)
        rw [Real.sqrt_eq_zero (le_max_left _ _)] at hsqrt0
        have hmin0 : minWindow 30 ω ≤ 0 := max_eq_left_iff.mp hsqrt0
        by_contra hnot
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range, exists_prop, not_exists,
          not_and, not_le] at hnot
        have hpos_mw : 0 < minWindow 30 ω :=
          lt_minWindow_iff.mpr fun j hj ↦ hnot j (Nat.lt_succ_of_le hj)
        linarith
      have hμ₀_le0 : μ₀ (Set.Iic (0 : ℝ)) = 0 := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ₀ (Set.Iic 0)), ← Measure.real_def,
          ← cdf_eq_real, cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 1 / 775) 0]
        simp
      have hP_zero : P (⋃ j ∈ Finset.range 31, {ω : ℕ → ℝ | ω j ≤ 0}) = 0 := by
        refine le_antisymm ((measure_biUnion_finset_le _ _).trans_eq ?_) zero_le
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have heq : {ω : ℕ → ℝ | ω j ≤ 0} = (fun ω ↦ ω j) ⁻¹' Set.Iic 0 := rfl
        rw [heq, ← Measure.map_apply (measurable_pi_apply j) measurableSet_Iic,
          Measure.infinitePi_map_eval, hμ₀_le0]
      have hPX0 : P (X 0 ⁻¹' Set.Iic x) = 0 :=
        le_antisymm ((measure_mono hsub).trans_eq hP_zero) zero_le
      rw [Measure.real, hPX0, ENNReal.toReal_zero]
    · push Not at hx
      simp only [hx.not_ge, ite_false]
      have hcompl : (X 0 ⁻¹' Set.Iic x)ᶜ =
          ((Finset.range 31 : Finset ℕ) : Set ℕ).pi (fun _ ↦ Set.Ioi (x ^ 2)) := by
        ext ω
        simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iic, not_le, hX0_eq,
          Set.mem_pi, Finset.mem_coe, Finset.mem_range, Set.mem_Ioi]
        rw [Real.lt_sqrt hx.le, lt_max_iff]
        have hnot : ¬ x ^ 2 < 0 := not_lt.mpr (sq_nonneg x)
        simp only [hnot, false_or, lt_minWindow_iff]
        exact ⟨fun h j hj ↦ h j (Nat.lt_succ_iff.mp hj),
          fun h j hj ↦ h j (Nat.lt_succ_of_le hj)⟩
      have hpi_meas : P ((X 0 ⁻¹' Set.Iic x)ᶜ) = ∏ _j ∈ Finset.range 31, μ₀ (Set.Ioi (x ^ 2)) := by
        rw [hcompl]
        exact Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_Ioi
      have hμ₀_gt : μ₀ (Set.Ioi (x ^ 2)) =
          ENNReal.ofReal (Real.exp (-(1 / 775 : ℝ) * x ^ 2)) := by
        have hIoi : Set.Ioi (x ^ 2) = (Set.Iic (x ^ 2))ᶜ := by ext y; simp
        have hIic : μ₀.real (Set.Iic (x ^ 2)) = 1 - Real.exp (-(1 / 775 : ℝ) * x ^ 2) := by
          rw [← cdf_eq_real, cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 1 / 775) (x ^ 2)]
          simp only [sq_nonneg x, ite_true, neg_mul]
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ₀ (Set.Ioi (x ^ 2))), ← Measure.real_def,
          hIoi, probReal_compl_eq_one_sub measurableSet_Iic, hIic, sub_sub_cancel]
      have hP_compl : P.real ((X 0 ⁻¹' Set.Iic x)ᶜ) = Real.exp (-((x / 5) ^ 2)) := by
        rw [Measure.real, hpi_meas, hμ₀_gt, Finset.prod_const, Finset.card_range,
          ← ENNReal.ofReal_pow (Real.exp_pos _).le,
          ENNReal.toReal_ofReal (pow_nonneg (Real.exp_pos _).le _), ← Real.exp_nat_mul]
        congr 1; ring
      have hprob_sum := probReal_compl_eq_one_sub (μ := P)
        ((hX_meas 0) (measurableSet_Iic (a := x)))
      rw [hP_compl] at hprob_sum
      rw [Real.rpow_two]
      linarith
  refine ⟨ℕ → ℝ, inferInstance, P, hP_prob, X, hX_stat, hX_meas, hX_dep, fun j ↦ ?_⟩
  exact ⟨(hX_meas j).aemeasurable, by rw [(hX_stat.identDistrib_coord j).map_eq, hlaw0]⟩

end Section42Witness

end Papers.arxiv_2403_13410
