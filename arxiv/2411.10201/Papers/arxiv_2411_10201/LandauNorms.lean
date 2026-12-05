module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Hindov, Shahaf Nitzan, Jan-Fredrik
   Olsen, Eskil Rydhe, "A sharp higher order Sobolev embedding", arXiv:2411.10201v1,
   https://arxiv.org/abs/2411.10201v1, DOI: https://doi.org/10.1112/mtk.70012. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2411_10201.LegendreMinimization
public import Papers.arxiv_2411_10201.SobolevSpace

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Landau Kernel Norms, Boundary-Value Rayleigh Identity, and Order-Zero Counterexample

This module connects the zero-extended Landau kernel `landauKernelExt` and its canonical Sobolev
realization `landauKernelWkp0` to the monic Legendre polynomials `monicLegendre` and sharp constant
`sharpSobolevConst`, proves equality attainment for all scalar multiples of the Landau kernel,
constructs the sign-step counterexample at $k = 0$ showing that non-constant-multiple extremizers
exist when $k = 0$, and formalizes the $k$-fold partial integration and $L^1$ Rayleigh-quotient
identities for the associated $2k$-th order boundary value problem. All declarations are proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_10201.integral_abs_landauKernelExt`,
  `Papers.arxiv_2411_10201.iteratedDeriv_landauKernelExt_ae_eq`,
  `Papers.arxiv_2411_10201.weakDerivFun_landauKernelWkp0_ae_eq_monicLegendre`:
  exact $L^1(-1, 1)$ norm and $k$-th derivative representation of the Landau kernel in terms of
  `monicLegendre k`.
* `Papers.arxiv_2411_10201.integral_iteratedDeriv_landauKernelExt_sq`,
  `Papers.arxiv_2411_10201.integral_weakDerivFun_landauKernelWkp0_sq`,
  `Papers.arxiv_2411_10201.landauKernelExt_norm_ratio`,
  `Papers.arxiv_2411_10201.landauKernelWkp0_succ_norm_ratio`:
  squared $L^2(-1, 1)$ top-derivative norms and sharp norm ratios for `landauKernelExt` and
  `landauKernelWkp0`.
* `Papers.arxiv_2411_10201.integral_abs_smul_landauKernelExt_eq`,
  `Papers.arxiv_2411_10201.integral_abs_smul_landauKernelWkp0_succ_eq`,
  `Papers.arxiv_2411_10201.integral_abs_sobolevRep_smul_landauKernelWkp0_eq`:
  equality attainment in the sharp Sobolev embedding for all scalar multiples of the Landau kernel.
* `Papers.arxiv_2411_10201.sharp_sobolev_ineq_zero`,
  `Papers.arxiv_2411_10201.signStepFun`, `Papers.arxiv_2411_10201.signStepWkp0`,
  `Papers.arxiv_2411_10201.signStepFun_attains_equality_zero`,
  `Papers.arxiv_2411_10201.signStepWkp0_attains_equality_zero`,
  `Papers.arxiv_2411_10201.not_exists_smul_landauKernelWkp0_zero_eq_signStepWkp0`,
  `Papers.arxiv_2411_10201.not_exists_const_mul_landauKernelExt_zero_ae_eq_signStepFun`:
  the order-$0$ Cauchy–Schwarz embedding and the sign-step extremizer not proportional to $L_0$.
* `Papers.arxiv_2411_10201.integral_neg_one_pow_mul_iteratedDeriv_two_mul`,
  `Papers.arxiv_2411_10201.integral_sign_mul_l1_mul_self`:
  numerator and denominator inner-product identities for the Rayleigh quotient of the nonlinear
  $2k$-th order boundary value problem.

## Source correspondence

* Section 1 (`main.tex` lines 110–124): $2k$-th order boundary value problem and $k$-fold
  integration-by-parts Rayleigh quotient identity.
* Section 2.3 (`main.tex` lines 394–421): Landau kernel $L^1(-1, 1)$ and $L^2(-1, 1)$ norm
  calculations, sharp constant attainment, and order-$0$ equality case analysis.

## Formalization notes

* Section 2.3 (`main.tex` lines 397–402, `arXiv:2411.10201v1`): Lemma 2 includes $k = 0$ when
  asserting that equality holds if and only if $f$ is a constant multiple of
  $L_k(x) = (1 - x^2)^k$. At $k = 0$, $L_0 \equiv 1$ on $(-1, 1)$, whereas any function of
  constant nonzero modulus almost everywhere on $(-1, 1)$ with non-constant sign—formalized here
  by `signStepFun` and `signStepWkp0`—also attains equality with constant
  `sharpSobolevConst 0 = √2` without being almost everywhere equal to a constant multiple of
  $L_0$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2411_10201

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology

/-! ### 1. Landau Kernel Norms and Equality Attainment -/

private lemma eventuallyEq_nhds_iteratedDeriv :
    ∀ (k : ℕ) {f g : ℝ → ℝ} {x : ℝ}, f =ᶠ[𝓝 x] g → iteratedDeriv k f x = iteratedDeriv k g x
  | 0, _, _, _, h => by simpa using h.eq_of_nhds
  | k + 1, _, _, _, h => by
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      exact eventuallyEq_nhds_iteratedDeriv k
        (h.eventually_nhds.mono fun _ hy ↦ Filter.EventuallyEq.deriv_eq hy)

private lemma iteratedDeriv_landauKernelExt_eq_on_Ioo (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    iteratedDeriv k (landauKernelExt k) x =
      iteratedDeriv k (fun t ↦ (1 - t ^ 2) ^ k) x := by
  refine eventuallyEq_nhds_iteratedDeriv k
    (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ ?_)
  rw [landauKernelExt_apply, Set.indicator_of_mem (Set.Ioo_subset_Icc_self hy),
    landauKernel_apply]

private lemma iteratedDeriv_const_mul_eq :
    ∀ (k : ℕ) (c : ℝ) (f : ℝ → ℝ),
      iteratedDeriv k (fun t ↦ c * f t) = fun t ↦ c * iteratedDeriv k f t
  | 0, _, _ => by ext; simp
  | k + 1, c, f => by
      rw [iteratedDeriv_succ, iteratedDeriv_const_mul_eq k c f]
      ext t
      rw [deriv_const_mul_field, iteratedDeriv_succ]

private lemma weakDerivFun_smul_ae {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (c : ℝ) (u : Wkp0UnitInterval p k) :
    weakDerivFun k (c • u) =ᵐ[MeasureTheory.volume] c • weakDerivFun k u := by
  rcases k with _ | m
  · have hsmul : TauCeti.Wkp.value 0 ((c • u : Wkp0UnitInterval p 0) :
        TauCeti.Wkp volume unitIntervalIoo p 0) =
      c • TauCeti.Wkp.value 0 (u : TauCeti.Wkp volume unitIntervalIoo p 0) := by
      rw [Submodule.coe_smul_of_tower, TauCeti.Wkp.value_smul]
    have hae := (ae_restrict_iff' unitIntervalIoo.isOpen.measurableSet).mp
      (Lp.coeFn_smul c (TauCeti.Wkp.value 0 (u : TauCeti.Wkp volume unitIntervalIoo p 0)))
    filter_upwards [hae] with x hx
    by_cases h : x ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Pi.smul_apply, weakDerivFun_zero_apply, weakDerivFun_zero_apply,
        Set.indicator_of_mem h, Set.indicator_of_mem h, hsmul]
      exact hx (coe_unitIntervalIoo.symm ▸ h)
    · simp [h]
  · have hsmul : TauCeti.Wkp.iteratedGradient m ((c • u : Wkp0UnitInterval p (m + 1)) :
        TauCeti.Wkp volume unitIntervalIoo p (m + 1)) =
      c • TauCeti.Wkp.iteratedGradient m
        (u : TauCeti.Wkp volume unitIntervalIoo p (m + 1)) := by
      simp [← TauCeti.Wkp.iteratedGradientL_apply]
    have hae := (ae_restrict_iff' unitIntervalIoo.isOpen.measurableSet).mp
      (Lp.coeFn_smul c (TauCeti.Wkp.iteratedGradient m
        (u : TauCeti.Wkp volume unitIntervalIoo p (m + 1))))
    filter_upwards [hae] with x hx
    by_cases h : x ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Pi.smul_apply, weakDerivFun_succ_apply, weakDerivFun_succ_apply,
        Set.indicator_of_mem h, Set.indicator_of_mem h, hsmul,
        hx (coe_unitIntervalIoo.symm ▸ h), Pi.smul_apply, map_smul]
    · simp [h]

/-- Exact $L^1(-1, 1)$ norm of the zero-extended Landau kernel `landauKernelExt k`. -/
theorem integral_abs_landauKernelExt (k : ℕ) :
    (∫ x in (-1 : ℝ)..1, |landauKernelExt k x|) =
      ((k.factorial : ℝ) ^ 2 / ((2 * k).factorial : ℝ)) *
        ((2 : ℝ) ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) := by
  rw [← integral_abs_one_sub_sq_pow k]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
  rw [landauKernelExt_apply, Set.indicator_of_mem hx, landauKernel_apply]

/-- On $(-1, 1)$, the classical $k$-th derivative of `landauKernelExt k` agrees almost everywhere
with $(-1)^k \frac{(2k)!}{k!} P_k(x)$, where $P_k$ is `monicLegendre k`. -/
theorem iteratedDeriv_landauKernelExt_ae_eq (k : ℕ) :
    iteratedDeriv k (landauKernelExt k) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun x ↦ (-1 : ℝ) ^ k * (((2 * k).factorial : ℝ) / (k.factorial : ℝ)) *
        (monicLegendre k).eval x := by
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun x hx ↦ ?_)
  rw [iteratedDeriv_landauKernelExt_eq_on_Ioo k hx, iteratedDeriv_one_sub_sq_pow]

/-- On $(-1, 1)$, the top weak derivative `weakDerivFun k (landauKernelWkp0 k)` agrees almost
everywhere with $(-1)^k \frac{(2k)!}{k!} P_k(x)$, where $P_k$ is `monicLegendre k`. -/
theorem weakDerivFun_landauKernelWkp0_ae_eq_monicLegendre (k : ℕ) :
    weakDerivFun k (landauKernelWkp0 k) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun x ↦ (-1 : ℝ) ^ k * (((2 * k).factorial : ℝ) / (k.factorial : ℝ)) *
        (monicLegendre k).eval x := by
  refine (ae_restrict_iff' measurableSet_Ioo).mpr
    ((weakDerivFun_landauKernelWkp0_ae k).mono fun x hx hx_mem ↦ ?_)
  rw [hx, Set.indicator_of_mem hx_mem, landauKernel_def, iteratedDeriv_one_sub_sq_pow]

/-- Exact squared $L^2(-1, 1)$ norm of the $k$-th derivative of `landauKernelExt k`. -/
theorem integral_iteratedDeriv_landauKernelExt_sq (k : ℕ) :
    (∫ x in (-1 : ℝ)..1, |iteratedDeriv k (landauKernelExt k) x| ^ 2) =
      (k.factorial : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) := by
  rw [← integral_iteratedDeriv_one_sub_sq_pow_sq k,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  rw [sq_abs, iteratedDeriv_landauKernelExt_eq_on_Ioo k hx]

/-- Exact squared $L^2(-1, 1)$ norm of `weakDerivFun k (landauKernelWkp0 k)`. -/
theorem integral_weakDerivFun_landauKernelWkp0_sq (k : ℕ) :
    (∫ x in (-1 : ℝ)..1, (weakDerivFun k (landauKernelWkp0 k) x) ^ 2) =
      (k.factorial : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) := by
  rw [← integral_iteratedDeriv_one_sub_sq_pow_sq k,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioo
    ((weakDerivFun_landauKernelWkp0_ae k).mono fun x hx hx_mem ↦ ?_)
  rw [hx, Set.indicator_of_mem hx_mem, landauKernel_def]

/-- The zero-extended Landau kernel `landauKernelExt k` is nonzero for every $k \in \mathbb{N}$. -/
theorem landauKernelExt_ne_zero (k : ℕ) : landauKernelExt k ≠ 0 := by
  intro h0
  have hval : landauKernelExt k 0 = 0 := congrFun h0 0
  have hmem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  rw [landauKernelExt_apply, Set.indicator_of_mem hmem, landauKernel_apply] at hval
  norm_num at hval

/-- The Sobolev Landau kernel `landauKernelWkp0 k` is nonzero in $W^{k,2}_0(-1, 1)$ for every
$k \in \mathbb{N}$. -/
theorem landauKernelWkp0_ne_zero (k : ℕ) : landauKernelWkp0 k ≠ 0 := by
  intro h0
  have hpos : 0 < (k.factorial : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) := by
    have hfac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    positivity
  rw [← integral_weakDerivFun_landauKernelWkp0_sq k, h0] at hpos
  have hae0 : weakDerivFun k (0 : Wkp0UnitInterval 2 k) =ᵐ[volume] 0 := by
    simpa using weakDerivFun_smul_ae (0 : ℝ) (0 : Wkp0UnitInterval 2 k)
  have hint0 :
      (∫ x in (-1 : ℝ)..1, (weakDerivFun k (0 : Wkp0UnitInterval 2 k) x) ^ 2) = 0 := by
    rw [intervalIntegral.integral_congr_ae (f := fun x ↦ (weakDerivFun k 0 x) ^ 2) (g := fun _ ↦ 0)
      (hae0.mono fun x hx _ ↦ by
        rw [hx, Pi.zero_apply, zero_pow two_ne_zero])]
    exact intervalIntegral.integral_zero
  linarith

/-- Sharp norm ratio for `landauKernelExt k` across all $k \in \mathbb{N}$. -/
theorem landauKernelExt_norm_ratio (k : ℕ) :
    (∫ x in (-1 : ℝ)..1, |landauKernelExt k x|) /
      ((∫ x in (-1 : ℝ)..1, |iteratedDeriv k (landauKernelExt k) x| ^ 2) ^ (1 / 2 : ℝ)) =
      sharpSobolevConst k := by
  rw [← Real.sqrt_eq_rpow, integral_abs_landauKernelExt,
    integral_iteratedDeriv_landauKernelExt_sq, ← integral_abs_one_sub_sq_pow,
    ← integral_iteratedDeriv_one_sub_sq_pow_sq, landau_poly_norm_ratio]

/-- Sharp norm ratio for `landauKernelWkp0 (m + 1)` in $W^{m+1,2}_0(-1, 1)$. -/
theorem landauKernelWkp0_succ_norm_ratio (m : ℕ) :
    (∫ x in Set.Ioo (-1 : ℝ) 1,
        |TauCeti.Wkp.value (m + 1)
          (landauKernelWkp0 (m + 1) :
            TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 (m + 1)) x|) /
      ‖TauCeti.Wkp.iteratedGradient m
        (landauKernelWkp0 (m + 1) :
          TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 (m + 1))‖ =
      sharpSobolevConst (m + 1) := by
  have hl1 : (∫ x in Set.Ioo (-1 : ℝ) 1,
      |TauCeti.Wkp.value (m + 1)
        (landauKernelWkp0 (m + 1) :
          TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 (m + 1)) x|) =
      ∫ x in (-1 : ℝ)..1, |(1 - x ^ 2) ^ (m + 1)| := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ((value_landauKernelWkp0_ae (m + 1)).mono fun x hx ↦ ?_)
    change |TauCeti.Wkp.value (m + 1)
        (landauKernelWkp0 (m + 1) : TauCeti.Wkp volume unitIntervalIoo 2 (m + 1)) x| =
      |(1 - x ^ 2) ^ (m + 1)|
    rw [hx, landauKernel_apply]
  rw [hl1, ← sqrt_integral_weakDerivFun_succ_sq, integral_weakDerivFun_landauKernelWkp0_sq,
    ← integral_iteratedDeriv_one_sub_sq_pow_sq, landau_poly_norm_ratio]

/-- Every scalar multiple $x \mapsto c\, L_k(x)$ of `landauKernelExt k` attains equality in the
sharp Sobolev embedding for all $k \in \mathbb{N}$ and $c \in \mathbb{R}$. -/
theorem integral_abs_smul_landauKernelExt_eq (k : ℕ) (c : ℝ) :
    (∫ x in (-1 : ℝ)..1, |c * landauKernelExt k x|) =
      sharpSobolevConst k *
        ((∫ x in (-1 : ℝ)..1,
          |iteratedDeriv k (fun t ↦ c * landauKernelExt k t) x| ^ 2) ^ (1 / 2 : ℝ)) := by
  have hlhs : (fun x : ℝ ↦ |c * landauKernelExt k x|) =
      fun x ↦ |c| * |landauKernelExt k x| := funext fun _ ↦ abs_mul _ _
  have hrhs : (fun x : ℝ ↦ |iteratedDeriv k (fun t ↦ c * landauKernelExt k t) x| ^ 2) =
      fun x ↦ c ^ 2 * |iteratedDeriv k (landauKernelExt k) x| ^ 2 := by
    ext x
    rw [congrFun (iteratedDeriv_const_mul_eq k c (landauKernelExt k)) x, abs_mul, mul_pow, sq_abs]
  have hden_pos : 0 <
      ((∫ x in (-1 : ℝ)..1, |iteratedDeriv k (landauKernelExt k) x| ^ 2) ^ (1 / 2 : ℝ)) := by
    rw [← Real.sqrt_eq_rpow, integral_iteratedDeriv_landauKernelExt_sq]
    have hfac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    exact Real.sqrt_pos.mpr (by positivity)
  have hbase := (div_eq_iff hden_pos.ne').mp (landauKernelExt_norm_ratio k)
  rw [hlhs, intervalIntegral.integral_const_mul, hrhs, intervalIntegral.integral_const_mul,
    ← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    Real.sqrt_eq_rpow, hbase]
  ring

/-- Every scalar multiple `c • landauKernelWkp0 (m + 1)` in $W^{m+1,2}_0(-1, 1)$ attains equality
in the sharp Sobolev embedding. -/
theorem integral_abs_smul_landauKernelWkp0_succ_eq (m : ℕ) (c : ℝ) :
    (∫ x in Set.Ioo (-1 : ℝ) 1,
        |TauCeti.Wkp.value (m + 1)
          ((c • landauKernelWkp0 (m + 1) : Wkp0UnitInterval 2 (m + 1)) :
            TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 (m + 1)) x|) =
      sharpSobolevConst (m + 1) *
        ‖TauCeti.Wkp.iteratedGradient m
          ((c • landauKernelWkp0 (m + 1) : Wkp0UnitInterval 2 (m + 1)) :
            TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 (m + 1))‖ := by
  let u := landauKernelWkp0 (m + 1)
  have hval_smul : TauCeti.Wkp.value (m + 1)
      ((c • u : Wkp0UnitInterval 2 (m + 1)) :
        TauCeti.Wkp volume unitIntervalIoo 2 (m + 1)) =
      c • TauCeti.Wkp.value (m + 1)
        (u : TauCeti.Wkp volume unitIntervalIoo 2 (m + 1)) := by
    rw [Submodule.coe_smul_of_tower, TauCeti.Wkp.value_smul]
  have hae_val : (fun x : ℝ ↦
      |TauCeti.Wkp.value (m + 1)
        ((c • u : Wkp0UnitInterval 2 (m + 1)) :
          TauCeti.Wkp volume unitIntervalIoo 2 (m + 1)) x|) =ᵐ[
      volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun x ↦ |c| * |TauCeti.Wkp.value (m + 1)
        (u : TauCeti.Wkp volume unitIntervalIoo 2 (m + 1)) x| := by
    have hae := (ae_restrict_iff' unitIntervalIoo.isOpen.measurableSet).mp
      (Lp.coeFn_smul c
        (TauCeti.Wkp.value (m + 1) (u : TauCeti.Wkp volume unitIntervalIoo 2 (m + 1))))
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (hae.mono fun x hx hx_mem ↦ ?_)
    change |TauCeti.Wkp.value (m + 1)
        ((c • u : Wkp0UnitInterval 2 (m + 1)) : TauCeti.Wkp volume unitIntervalIoo 2 (m + 1)) x| =
      |c| * |TauCeti.Wkp.value (m + 1) (u : TauCeti.Wkp volume unitIntervalIoo 2 (m + 1)) x|
    rw [hval_smul, hx (coe_unitIntervalIoo.symm ▸ hx_mem), Pi.smul_apply, smul_eq_mul, abs_mul]
  have hgrad_smul : TauCeti.Wkp.iteratedGradient m
      ((c • u : Wkp0UnitInterval 2 (m + 1)) :
        TauCeti.Wkp volume unitIntervalIoo 2 (m + 1)) =
      c • TauCeti.Wkp.iteratedGradient m
        (u : TauCeti.Wkp volume unitIntervalIoo 2 (m + 1)) := by
    simp [← TauCeti.Wkp.iteratedGradientL_apply]
  have hnorm_pos : 0 < ‖TauCeti.Wkp.iteratedGradient m
      (u : TauCeti.Wkp volume unitIntervalIoo 2 (m + 1))‖ := by
    rw [← sqrt_integral_weakDerivFun_succ_sq, integral_weakDerivFun_landauKernelWkp0_sq]
    have hfac : 0 < ((m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))
    exact Real.sqrt_pos.mpr (by positivity)
  have hbase := (div_eq_iff hnorm_pos.ne').mp (landauKernelWkp0_succ_norm_ratio m)
  rw [integral_congr_ae hae_val, integral_const_mul, hgrad_smul, norm_smul, Real.norm_eq_abs,
    hbase]
  ring

/-- Equality attainment in terms of `sobolevRep k` and `weakDerivFun k` for all scalar multiples
`c • landauKernelWkp0 k` with $k \ge 1$. -/
theorem integral_abs_sobolevRep_smul_landauKernelWkp0_eq {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    (∫ x in (-1 : ℝ)..1, |sobolevRep k (c • landauKernelWkp0 k) x|) =
      sharpSobolevConst k *
        Real.sqrt (∫ y in (-1 : ℝ)..1, (weakDerivFun k (c • landauKernelWkp0 k) y) ^ 2) := by
  have hrep : (fun x : ℝ ↦ |sobolevRep k (c • landauKernelWkp0 k) x|) =
      fun x ↦ |c| * |landauKernelExt k x| := by
    ext x
    rw [sobolevRep_smul hk c (landauKernelWkp0 k), sobolevRep_landauKernelWkp0 hk,
      Pi.smul_apply, smul_eq_mul, abs_mul]
  have hwd : (∫ y in (-1 : ℝ)..1, (weakDerivFun k (c • landauKernelWkp0 k) y) ^ 2) =
      c ^ 2 * ∫ y in (-1 : ℝ)..1, (weakDerivFun k (landauKernelWkp0 k) y) ^ 2 := by
    rw [intervalIntegral.integral_congr_ae
      (f := fun y ↦ (weakDerivFun k (c • landauKernelWkp0 k) y) ^ 2)
      (g := fun y ↦ c ^ 2 * (weakDerivFun k (landauKernelWkp0 k) y) ^ 2)
      ((weakDerivFun_smul_ae c (landauKernelWkp0 k)).mono fun y hy _ ↦ by
        rw [hy, Pi.smul_apply, smul_eq_mul, mul_pow]),
      intervalIntegral.integral_const_mul]
  have hden_pos : 0 <
      ((∫ x in (-1 : ℝ)..1, |iteratedDeriv k (landauKernelExt k) x| ^ 2) ^ (1 / 2 : ℝ)) := by
    rw [← Real.sqrt_eq_rpow, integral_iteratedDeriv_landauKernelExt_sq]
    have hfac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    exact Real.sqrt_pos.mpr (by positivity)
  have hbase := (div_eq_iff hden_pos.ne').mp (landauKernelExt_norm_ratio k)
  rw [hrep, intervalIntegral.integral_const_mul, hwd, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, integral_weakDerivFun_landauKernelWkp0_sq,
    ← integral_iteratedDeriv_landauKernelExt_sq, Real.sqrt_eq_rpow, hbase]
  ring

/-! ### 2. Order-Zero Sharp Inequality and Sign-Step Counterexample -/

/-- At order $k = 0$, Cauchy–Schwarz yields the sharp inequality
$\int_{-1}^1 |f(x)|\,\mathrm{d}x \le c_{0,2,1} (\int_{-1}^1 |f(x)|^2\,\mathrm{d}x)^{1/2}$
for every $f$ satisfying `MemWkp0UnitInterval 0 2 f`. -/
theorem sharp_sobolev_ineq_zero {f : ℝ → ℝ} (hf : MemWkp0UnitInterval 0 2 f) :
    (∫ x in (-1 : ℝ)..1, |f x|) ≤
      sharpSobolevConst 0 * (∫ x in (-1 : ℝ)..1, |iteratedDeriv 0 f x| ^ 2) ^ (1 / 2 : ℝ) := by
  rw [memWkp0UnitInterval_iff, iteratedDeriv_zero] at hf
  have hmem : MemLp f 2 volume := hf.2.2
  rw [iteratedDeriv_zero, sharpSobolevConst_zero, ← Real.sqrt_eq_rpow]
  let A : ℝ := ∫ x in (-1 : ℝ)..1, |f x|
  let B : ℝ := ∫ x in (-1 : ℝ)..1, |f x| ^ 2
  have hint_abs : IntervalIntegrable (fun x : ℝ ↦ |f x|) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact ((hmem.restrict (Set.Ioc (-1 : ℝ) 1)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm
  have hint_sq : IntervalIntegrable (fun x : ℝ ↦ |f x| ^ 2) volume (-1) 1 := by
    simpa [sq_abs] using hmem.integrable_sq.intervalIntegrable
  have hquad_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, (|f x| - A / 2) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun _ _ ↦ sq_nonneg _
  have hquad_eq : (∫ x in (-1 : ℝ)..1, (|f x| - A / 2) ^ 2) = B - A ^ 2 / 2 := by
    have hexp : (fun x : ℝ ↦ (|f x| - A / 2) ^ 2) =
        fun x ↦ (|f x| ^ 2 - A * |f x|) + (A / 2) ^ 2 := by
      ext x; ring
    rw [hexp,
      intervalIntegral.integral_add (hint_sq.sub (hint_abs.const_mul A)) intervalIntegrable_const,
      intervalIntegral.integral_sub hint_sq (hint_abs.const_mul A),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    change (B - A * A) + (1 - (-1)) * (A / 2) ^ 2 = B - A ^ 2 / 2
    ring
  have hsq_le : A ^ 2 ≤ 2 * B := by linarith
  calc A
      ≤ Real.sqrt (A ^ 2) := by rw [Real.sqrt_sq_eq_abs]; exact le_abs_self A
    _ ≤ Real.sqrt (2 * B) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt 2 * Real.sqrt B := Real.sqrt_mul (by positivity) B

/-- Odd sign-step function equal to $1$ on $(0, 1)$, $-1$ on $(-1, 0)$, and $0$ elsewhere. -/
noncomputable def signStepFun (x : ℝ) : ℝ :=
  if x ∈ Set.Ioo (0 : ℝ) 1 then 1 else if x ∈ Set.Ioo (-1 : ℝ) 0 then -1 else 0

theorem signStepFun_def :
    signStepFun = fun x ↦
      if x ∈ Set.Ioo (0 : ℝ) 1 then 1 else if x ∈ Set.Ioo (-1 : ℝ) 0 then -1 else 0 := by rfl

@[simp]
theorem signStepFun_apply (x : ℝ) :
    signStepFun x =
      if x ∈ Set.Ioo (0 : ℝ) 1 then 1 else if x ∈ Set.Ioo (-1 : ℝ) 0 then -1 else 0 := by rfl

private lemma signStepFun_eq_sub_indicator :
    signStepFun =
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) -
        Set.indicator (Set.Ioo (-1 : ℝ) 0) (fun _ ↦ (1 : ℝ)) := by
  ext x
  rw [Pi.sub_apply, signStepFun_apply]
  by_cases hpos : x ∈ Set.Ioo (0 : ℝ) 1
  · have hneg : x ∉ Set.Ioo (-1 : ℝ) 0 := fun hm ↦ by linarith [hpos.1, hm.2]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h, Set.indicator_of_mem hpos,
      Set.indicator_of_notMem hneg, sub_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos, Set.indicator_of_notMem hpos]
    by_cases hneg : x ∈ Set.Ioo (-1 : ℝ) 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hneg h, Set.indicator_of_mem hneg, zero_sub]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg, Set.indicator_of_notMem hneg, sub_zero]

private lemma memLp_signStepFun : MeasureTheory.MemLp signStepFun 2 MeasureTheory.volume := by
  have hm_pos : MeasurableSet (Set.Ioo (0 : ℝ) 1) := measurableSet_Ioo
  have hm_neg : MeasurableSet (Set.Ioo (-1 : ℝ) 0) := measurableSet_Ioo
  rw [signStepFun_eq_sub_indicator]
  exact (memLp_indicator_const 2 hm_pos.nullMeasurableSet (1 : ℝ)
    (Or.inr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))).sub
    (memLp_indicator_const 2 hm_neg.nullMeasurableSet (1 : ℝ)
      (Or.inr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)))

/-- `signStepFun` belongs to the order-$0$ Sobolev function class `MemWkp0UnitInterval 0 2`. -/
theorem memWkp0UnitInterval_signStepFun : MemWkp0UnitInterval 0 2 signStepFun := by
  rw [memWkp0UnitInterval_iff, iteratedDeriv_zero]
  refine ⟨closure_minimal (fun x hx ↦ ?_) isClosed_Icc, fun h ↦ absurd h (by omega),
    memLp_signStepFun⟩
  by_contra hnot
  apply hx
  have h1 : x ∉ Set.Ioo (0 : ℝ) 1 := fun hm ↦ hnot ⟨by linarith [hm.1], hm.2.le⟩
  have h2 : x ∉ Set.Ioo (-1 : ℝ) 0 := fun hm ↦ hnot ⟨hm.1.le, by linarith [hm.2]⟩
  simp [signStepFun_apply, h1, h2]

/-- Canonical realization of `signStepFun` as an element of $W^{0,2}_0(-1, 1)$ via
`wkp0Submodule_zero_eq_top`. -/
noncomputable def signStepWkp0 : Wkp0UnitInterval 2 0 :=
  ⟨(memLp_signStepFun.restrict (unitIntervalIoo : Set ℝ)).toLp signStepFun,
    show _ ∈ TauCeti.wkp0Submodule MeasureTheory.volume unitIntervalIoo 2 0 by
      rw [wkp0Submodule_zero_eq_top]; trivial⟩

private lemma value_signStepWkp0_ae :
    (TauCeti.Wkp.value 0
        (signStepWkp0 : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 0) : ℝ → ℝ) =ᵐ[
      MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)] signStepFun := by
  dsimp [signStepWkp0]
  rw [TauCeti.Wkp.value_zero]
  have hae := (ae_restrict_iff' unitIntervalIoo.isOpen.measurableSet).mp
    (MemLp.coeFn_toLp (memLp_signStepFun.restrict (unitIntervalIoo : Set ℝ)))
  exact (ae_restrict_iff' measurableSet_Ioo).mpr
    (hae.mono fun _ hx hx_mem ↦ hx (coe_unitIntervalIoo.symm ▸ hx_mem))

private lemma abs_signStepFun_ae_Ioo :
    (fun x : ℝ ↦ |signStepFun x|) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun _ ↦ (1 : ℝ) := by
  have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 :=
    compl_mem_ae_iff.mpr (Set.Countable.measure_zero (Set.countable_singleton 0) volume)
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (hne0.mono fun x hx_ne hx_mem ↦ ?_)
  change |signStepFun x| = 1
  rcases lt_or_gt_of_ne hx_ne with hlt | hgt
  · have hm1 : x ∉ Set.Ioo (0 : ℝ) 1 := fun hm ↦ by linarith [hm.1]
    have hm2 : x ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hx_mem.1, hlt⟩
    rw [signStepFun_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hm1,
      ite_eq_left_iff.mpr fun h ↦ absurd hm2 h]
    norm_num
  · have hm1 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hgt, hx_mem.2⟩
    rw [signStepFun_apply, ite_eq_left_iff.mpr fun h ↦ absurd hm1 h]
    norm_num

/-- `signStepFun` attains equality in the sharp Sobolev embedding at $k = 0$. -/
theorem signStepFun_attains_equality_zero :
    (∫ x in (-1 : ℝ)..1, |signStepFun x|) =
      sharpSobolevConst 0 *
        (∫ x in (-1 : ℝ)..1, |iteratedDeriv 0 signStepFun x| ^ 2) ^ (1 / 2 : ℝ) := by
  have hl1 : (∫ x in (-1 : ℝ)..1, |signStepFun x|) = 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      integral_congr_ae abs_signStepFun_ae_Ioo]
    simp
    norm_num
  have hsq_ae :
      (fun x : ℝ ↦ |signStepFun x| ^ 2) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        fun _ ↦ (1 : ℝ) := by
    filter_upwards [abs_signStepFun_ae_Ioo] with x hx
    rw [hx]
    norm_num
  have hl2 : (∫ x in (-1 : ℝ)..1, |iteratedDeriv 0 signStepFun x| ^ 2) = 2 := by
    rw [iteratedDeriv_zero, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, integral_congr_ae hsq_ae]
    simp
    norm_num
  rw [hl1, hl2, sharpSobolevConst_zero, ← Real.sqrt_eq_rpow,
    Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]

/-- `signStepWkp0` attains equality in the sharp Sobolev embedding on $W^{0,2}_0(-1, 1)$. -/
theorem signStepWkp0_attains_equality_zero :
    (∫ x in Set.Ioo (-1 : ℝ) 1,
        |TauCeti.Wkp.value 0
          (signStepWkp0 : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 0) x|) =
      sharpSobolevConst 0 *
        ‖TauCeti.Wkp.value 0
          (signStepWkp0 : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 0)‖ := by
  let v := TauCeti.Wkp.value 0
    (signStepWkp0 : TauCeti.Wkp MeasureTheory.volume unitIntervalIoo 2 0)
  have hae_abs :
      (fun x : ℝ ↦ |v x|) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        fun _ ↦ (1 : ℝ) := by
    filter_upwards [value_signStepWkp0_ae, abs_signStepFun_ae_Ioo] with x hx1 hx2
    rw [hx1]
    exact hx2
  have hl1 : (∫ x in Set.Ioo (-1 : ℝ) 1, |v x|) = 2 := by
    rw [integral_congr_ae hae_abs]
    simp
    norm_num
  have hae_sq :
      (fun x : ℝ ↦ ‖v x‖ ^ 2) =ᵐ[MeasureTheory.volume.restrict (unitIntervalIoo : Set ℝ)]
        fun _ ↦ (1 : ℝ) := by
    refine (ae_restrict_iff' unitIntervalIoo.isOpen.measurableSet).mpr
      (((ae_restrict_iff' measurableSet_Ioo).mp hae_abs).mono fun x hx hx_mem ↦ ?_)
    have hx_ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := coe_unitIntervalIoo ▸ hx_mem
    have habs : |v x| = 1 := hx hx_ioo
    change ‖v x‖ ^ 2 = 1
    rw [Real.norm_eq_abs, habs]
    norm_num
  have hnorm_sq : ‖v‖ ^ 2 = 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq v, integral_congr_ae hae_sq, coe_unitIntervalIoo]
    simp
    norm_num
  have hnorm : ‖v‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg v), hnorm_sq]
  change (∫ x in Set.Ioo (-1 : ℝ) 1, |v x|) = sharpSobolevConst 0 * ‖v‖
  rw [hl1, hnorm, sharpSobolevConst_zero, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2)]

/-- `signStepFun` is not almost everywhere equal on $(-1, 1)$ to any constant multiple of
`landauKernelExt 0`. -/
theorem not_exists_const_mul_landauKernelExt_zero_ae_eq_signStepFun :
    ¬ ∃ c : ℝ, ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (-1 : ℝ) 1),
      signStepFun x = c * landauKernelExt 0 x := by
  rintro ⟨c, hc⟩
  have hc_pos : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      signStepFun x = c * landauKernelExt 0 x :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0)) hc
  have hc_neg : ∀ᵐ x ∂volume.restrict (Set.Ioo (-1 : ℝ) 0),
      signStepFun x = c * landauKernelExt 0 x :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioo_right (by norm_num : (0 : ℝ) ≤ 1)) hc
  have hae_pos :
      (fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ c := by
    filter_upwards [hc_pos, ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    have hm_icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx_mem.1], hx_mem.2.le⟩
    have hs : signStepFun x = 1 := by
      rw [signStepFun_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx_mem h]
    rw [hs, landauKernelExt_apply, Set.indicator_of_mem hm_icc, landauKernel_apply,
      pow_zero, mul_one] at hx
    exact hx
  have hae_neg :
      (fun _ : ℝ ↦ (-1 : ℝ)) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 0)] fun _ ↦ c := by
    filter_upwards [hc_neg, ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    have hm_icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨hx_mem.1.le, by linarith [hx_mem.2]⟩
    have hnot : x ∉ Set.Ioo (0 : ℝ) 1 := fun hm ↦ by linarith [hx_mem.2, hm.1]
    have hs : signStepFun x = -1 := by
      rw [signStepFun_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
        ite_eq_left_iff.mpr fun h ↦ absurd hx_mem h]
    rw [hs, landauKernelExt_apply, Set.indicator_of_mem hm_icc, landauKernel_apply,
      pow_zero, mul_one] at hx
    exact hx
  have h1 : (1 : ℝ) = c := by
    have hi := integral_congr_ae hae_pos
    simpa using hi
  have h2 : (-1 : ℝ) = c := by
    have hi := integral_congr_ae hae_neg
    simpa using hi
  linarith

/-- `signStepWkp0` is not equal in $W^{0,2}_0(-1, 1)$ to any scalar multiple of
`landauKernelWkp0 0`. -/
theorem not_exists_smul_landauKernelWkp0_zero_eq_signStepWkp0 :
    ¬ ∃ c : ℝ, signStepWkp0 = c • landauKernelWkp0 0 := by
  rintro ⟨c, hc⟩
  apply not_exists_const_mul_landauKernelExt_zero_ae_eq_signStepFun
  refine ⟨c, ?_⟩
  have hval : TauCeti.Wkp.value 0
      (signStepWkp0 : TauCeti.Wkp volume unitIntervalIoo 2 0) =
      c • TauCeti.Wkp.value 0
        (landauKernelWkp0 0 : TauCeti.Wkp volume unitIntervalIoo 2 0) := by
    rw [hc, Submodule.coe_smul_of_tower, TauCeti.Wkp.value_smul]
  have hae_smul : (TauCeti.Wkp.value 0
      (signStepWkp0 : TauCeti.Wkp volume unitIntervalIoo 2 0) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun x ↦ c * TauCeti.Wkp.value 0
        (landauKernelWkp0 0 : TauCeti.Wkp volume unitIntervalIoo 2 0) x := by
    have hae := (ae_restrict_iff' unitIntervalIoo.isOpen.measurableSet).mp
      (Lp.coeFn_smul c
        (TauCeti.Wkp.value 0 (landauKernelWkp0 0 : TauCeti.Wkp volume unitIntervalIoo 2 0)))
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (hae.mono fun x hx hx_mem ↦ ?_)
    rw [hval]
    exact hx (coe_unitIntervalIoo.symm ▸ hx_mem)
  filter_upwards [value_signStepWkp0_ae, hae_smul, value_landauKernelWkp0_ae 0,
    ae_restrict_mem measurableSet_Ioo] with x hx_step hx_sm hx_lk hx_mem
  rw [← hx_step, hx_sm, hx_lk, landauKernelExt_apply,
    Set.indicator_of_mem (Set.Ioo_subset_Icc_self hx_mem)]

/-! ### 3. Boundary-Value Problem and Rayleigh Quotient Identities -/

private lemma integral_iteratedDeriv_two_mul_sub_mul {k : ℕ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ (2 * k : ℕ) u)
    (hbc : ∀ j < 2 * k, iteratedDeriv j u (-1) = 0 ∧ iteratedDeriv j u 1 = 0) :
    ∀ m ≤ k,
      (∫ x in (-1 : ℝ)..1, iteratedDeriv (2 * k - m) u x * iteratedDeriv m u x) =
        (-1 : ℝ) ^ m * ∫ x in (-1 : ℝ)..1, iteratedDeriv (2 * k) u x * u x
  | 0, _ => by simp
  | m + 1, hm => by
      let a : ℕ := 2 * k - (m + 1)
      have ha_lt : a < 2 * k := by omega
      have hm_lt : m < 2 * k := by omega
      have ha_succ : a + 1 = 2 * k - m := by omega
      have hderiv_f : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (iteratedDeriv a u) (iteratedDeriv (2 * k - m) u x) x := fun x _ ↦ by
        rw [← ha_succ, iteratedDeriv_succ]
        exact ((hu.differentiable_iteratedDeriv a (by exact_mod_cast ha_lt)) x).hasDerivAt
      have hderiv_g : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (iteratedDeriv m u) (iteratedDeriv (m + 1) u x) x := fun x _ ↦ by
        rw [iteratedDeriv_succ]
        exact ((hu.differentiable_iteratedDeriv m (by exact_mod_cast hm_lt)) x).hasDerivAt
      have hint_f' : IntervalIntegrable (iteratedDeriv (2 * k - m) u) volume (-1) 1 :=
        (hu.continuous_iteratedDeriv (2 * k - m)
          (by exact_mod_cast (show 2 * k - m ≤ 2 * k by omega))).intervalIntegrable _ _
      have hint_g' : IntervalIntegrable (iteratedDeriv (m + 1) u) volume (-1) 1 :=
        (hu.continuous_iteratedDeriv (m + 1)
          (by exact_mod_cast (show m + 1 ≤ 2 * k by omega))).intervalIntegrable _ _
      have hibp :=
        intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv_f hderiv_g hint_f' hint_g'
      obtain ⟨hf_neg, hf_one⟩ := hbc a ha_lt
      change (∫ x in (-1 : ℝ)..1, iteratedDeriv a u x * iteratedDeriv (m + 1) u x) = _
      have hstep : (∫ x in (-1 : ℝ)..1, iteratedDeriv a u x * iteratedDeriv (m + 1) u x) =
          -(∫ x in (-1 : ℝ)..1, iteratedDeriv (2 * k - m) u x * iteratedDeriv m u x) := by
        rw [hibp, hf_one, hf_neg]
        ring
      rw [hstep, integral_iteratedDeriv_two_mul_sub_mul hu hbc m (by omega), pow_succ]
      ring

/-- $k$-fold partial integration identity for the $2k$-th order boundary value problem:
if $u \in C^{2k}(\mathbb{R})$ satisfies $u^{(j)}(\pm 1) = 0$ for all $0 \le j < 2k$, then
$\int_{-1}^1 (-1)^k u^{(2k)}(x) u(x)\,\mathrm{d}x = \int_{-1}^1 (u^{(k)}(x))^2\,\mathrm{d}x$. -/
theorem integral_neg_one_pow_mul_iteratedDeriv_two_mul {k : ℕ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ (2 * k : ℕ) u)
    (hbc : ∀ j < 2 * k, iteratedDeriv j u (-1) = 0 ∧ iteratedDeriv j u 1 = 0) :
    (∫ x in (-1 : ℝ)..1, (-1 : ℝ) ^ k * iteratedDeriv (2 * k) u x * u x) =
      ∫ x in (-1 : ℝ)..1, (iteratedDeriv k u x) ^ 2 := by
  have h := integral_iteratedDeriv_two_mul_sub_mul hu hbc k le_rfl
  have hsub : 2 * k - k = k := by omega
  rw [hsub] at h
  have hlhs : (fun x : ℝ ↦ (-1 : ℝ) ^ k * iteratedDeriv (2 * k) u x * u x) =
      fun x ↦ (-1 : ℝ) ^ k * (iteratedDeriv (2 * k) u x * u x) := funext fun _ ↦ mul_assoc _ _ _
  have hrhs : (fun x : ℝ ↦ (iteratedDeriv k u x) ^ 2) =
      fun x ↦ iteratedDeriv k u x * iteratedDeriv k u x := funext fun _ ↦ sq _
  rw [hlhs, intervalIntegral.integral_const_mul, hrhs, h]

/-- Denominator identity for the Rayleigh quotient of the boundary value problem:
$\int_{-1}^1 \left(\frac{u(x)}{|u(x)|} \int_{-1}^1 |u(t)|\,\mathrm{d}t\right) u(x)\,\mathrm{d}x
= \left(\int_{-1}^1 |u(x)|\,\mathrm{d}x\right)^2$. -/
theorem integral_sign_mul_l1_mul_self {u : ℝ → ℝ}
    (hu : IntervalIntegrable u MeasureTheory.volume (-1) 1) :
    (∫ x in (-1 : ℝ)..1,
        ((if u x = 0 then 0 else u x / |u x|) * (∫ t in (-1 : ℝ)..1, |u t|)) * u x) =
      (∫ x in (-1 : ℝ)..1, |u x|) ^ 2 := by
  let c : ℝ := ∫ t in (-1 : ℝ)..1, |u t|
  let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ c
  have hcongr : (fun x : ℝ ↦ ((if u x = 0 then 0 else u x / |u x|) * c) * u x) =
      fun x ↦ L |u x| := by
    ext x
    by_cases h0 : u x = 0
    · simp [L, h0]
    · have habs : |u x| ≠ 0 := abs_ne_zero.mpr h0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
      change (u x / |u x| * c) * u x = c * |u x|
      have hsq : u x * u x = |u x| * |u x| := by rw [← sq, ← sq_abs, sq]
      calc (u x / |u x| * c) * u x
          = c * ((u x * u x) / |u x|) := by ring
        _ = c * ((|u x| * |u x|) / |u x|) := by rw [hsq]
        _ = c * |u x| := by rw [mul_div_cancel_right₀ |u x| habs]
  have hu_abs : IntervalIntegrable (fun x ↦ |u x|) volume (-1) 1 := by
    simpa only [Real.norm_eq_abs] using hu.norm
  change (∫ x in (-1 : ℝ)..1, ((if u x = 0 then 0 else u x / |u x|) * c) * u x) = c ^ 2
  rw [hcongr, L.intervalIntegral_comp_comm hu_abs]
  exact (sq c).symm

end Papers.arxiv_2411_10201
