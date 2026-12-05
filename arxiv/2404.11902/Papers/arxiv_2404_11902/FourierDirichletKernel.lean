module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian-Jin Li, "On the spectrum of a
   differential operator on a Hilbert-P\'olya space", arXiv:2404.11902,
   https://arxiv.org/abs/2404.11902. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dirichlet Kernel, Smooth Cotangent Remainders, and Repaired Lemma 3.1

This module formalizes the trigonometric Dirichlet kernel identities, Jordan's inequality, smooth
integral representations for the reciprocal normalized sinc function and cotangent-type defect on
`[-1 / 2, 1 / 2]`, the repaired Poisson-type Dirichlet remainder decomposition (`lem3_1` and
`lem3_1_sided`), and a compiling smooth counterexample (`lem3_1_counterexample`) to the unguarded
literal statement of Lemma 3.1 in Xian-Jin Li, *On the spectrum of a differential operator on a
Hilbert-Pólya space* (`arXiv:2404.11902`, Section 3).

## Main declarations

* `dirichletKernelSum`, `dirichletKernel_eq`, `sin_pi_mul_ne_zero_of_not_int`,
  `integral_dirichletKernel_half`: trigonometric sum identity for the Dirichlet kernel and its
  half-period integral on `[0, 1 / 2]`.
* `two_mul_le_sin_pi_mul`, `two_le_abs_sin_pi_div`: Jordan's lower bound `2 * t ≤ sin (π * t)` on
  `[0, 1 / 2]`.
* `sincPi`, `sincPi_eq_div`, `contDiff_sincPi`, `two_le_sincPi`, `sincPiInv`, `sincPiInv_eq_div`,
  `contDiffAt_sincPiInv`, `contDiffOn_sincPiInv`: smooth extension of `sin (π * t) / t` and its
  reciprocal on `[-1 / 2, 1 / 2]`.
* `cotPiDefect`, `cotPiDefect_eq_sub`, `contDiffAt_cotPiDefect`, `cotPiDefect_bounds`: smooth
  integral representation of `(π * t)⁻¹ - (sin (π * t))⁻¹` and uniform `C²` derivative bounds on
  `[0, 1 / 2]`.
* `dirichletRemainder`, `dirichletRemainderSymmetric`, `dirichletRemainderSided`,
  `dirichletRemainder_eq_symmetric`, `dirichletRemainder_eq_symmetric_of_norm_summable`,
  `lem3_1_sided`, `lem3_1`: Dirichlet remainder decompositions for even integrable functions with
  vanishing mean.
* `lem3_1_counterexample`: smooth even `L¹` counterexample with `f 0 = 0` and `∫ f = 0` for which
  `∑ m, f m` diverges and the unguarded identity fails at `x = 1`, `l = 1`.
-/

@[expose] public section

open MeasureTheory
open scoped Topology

namespace Papers.arxiv_2404_11902

/-! ### 1. Dirichlet kernel and half-period integral -/

/-- The trigonometric polynomial form of the Dirichlet kernel of order `l`:
`1 + 2 * ∑ m ∈ Finset.Icc 1 l, Real.cos (2 * Real.pi * m * t)`. -/
noncomputable def dirichletKernelSum (l : ℕ) (t : ℝ) : ℝ :=
  1 + 2 * ∑ m ∈ Finset.Icc 1 l, Real.cos (2 * Real.pi * (m : ℝ) * t)

/-- Definitional unfolding of `dirichletKernelSum`. -/
theorem dirichletKernelSum_def (l : ℕ) (t : ℝ) :
    dirichletKernelSum l t =
      1 + 2 * ∑ m ∈ Finset.Icc 1 l, Real.cos (2 * Real.pi * (m : ℝ) * t) :=
  rfl

/-- At order `0`, `dirichletKernelSum 0` is identically `1`. -/
@[simp, grind =]
theorem dirichletKernelSum_zero (t : ℝ) : dirichletKernelSum 0 t = 1 := by
  simp [dirichletKernelSum]

/-- The Dirichlet kernel trigonometric polynomial is even. -/
@[simp, grind =]
theorem dirichletKernelSum_neg (l : ℕ) (t : ℝ) :
    dirichletKernelSum l (-t) = dirichletKernelSum l t := by
  simp [dirichletKernelSum, Real.cos_neg]

/-- The Dirichlet kernel trigonometric polynomial is `1`-periodic. -/
theorem dirichletKernelSum_add_nat (l k : ℕ) (t : ℝ) :
    dirichletKernelSum l (t + k) = dirichletKernelSum l t := by
  simp only [dirichletKernelSum]
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show 2 * Real.pi * (m : ℝ) * (t + (k : ℝ)) =
    2 * Real.pi * (m : ℝ) * t + ((m * k : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_nat_mul_two_pi]

/-- Subtracting a natural number preserves `dirichletKernelSum`. -/
theorem dirichletKernelSum_sub_nat (l k : ℕ) (t : ℝ) :
    dirichletKernelSum l (t - k) = dirichletKernelSum l t := by
  simpa using (dirichletKernelSum_add_nat l k (t - k)).symm

/-- `dirichletKernelSum l` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_dirichletKernelSum (l : ℕ) : Continuous (dirichletKernelSum l) := by
  rw [show dirichletKernelSum l = _ from funext (dirichletKernelSum_def l)]; fun_prop

/-- Pointwise bound `|dirichletKernelSum l t| ≤ 2 * l + 1`. -/
theorem abs_dirichletKernelSum_le (l : ℕ) (t : ℝ) :
    |dirichletKernelSum l t| ≤ 2 * (l : ℝ) + 1 := by
  rw [dirichletKernelSum_def]
  have hsum : |∑ m ∈ Finset.Icc 1 l, Real.cos (2 * Real.pi * (m : ℝ) * t)| ≤ (l : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun _ _ ↦ Real.abs_cos_le_one _).trans (by simp))
  have htri := abs_add_le (1 : ℝ) (2 * ∑ m ∈ Finset.Icc 1 l, Real.cos (2 * Real.pi * (m : ℝ) * t))
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1), abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
  linarith

/-- Cleared-denominator telescoping identity for the Dirichlet kernel. -/
theorem sin_pi_mul_dirichletKernelSum (l : ℕ) (t : ℝ) :
    Real.sin (Real.pi * t) * dirichletKernelSum l t =
      Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hIcc : Finset.Icc 1 (l + 1) = insert (l + 1) (Finset.Icc 1 l) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hstep : dirichletKernelSum (l + 1) t =
        dirichletKernelSum l t + 2 * Real.cos (2 * Real.pi * ((l + 1 : ℕ) : ℝ) * t) := by
      simp only [dirichletKernelSum_def, hIcc, Finset.sum_insert (by simp : l + 1 ∉ Finset.Icc 1 l)]
      ring
    rw [hstep, mul_add, ih]
    set A : ℝ := Real.pi * t
    set B : ℝ := 2 * Real.pi * ((l + 1 : ℕ) : ℝ) * t
    have hprod : 2 * Real.sin A * Real.cos B = Real.sin (B + A) - Real.sin (B - A) := by
      rw [Real.sin_add, Real.sin_sub]; ring
    rw [show Real.sin (Real.pi * t) * (2 * Real.cos (2 * Real.pi * ((l + 1 : ℕ) : ℝ) * t)) =
        2 * Real.sin A * Real.cos B by ring, hprod,
      show B + A = (2 * ((l + 1 : ℕ) : ℝ) + 1) * Real.pi * t by simp [A, B]; ring,
      show B - A = (2 * (l : ℝ) + 1) * Real.pi * t by simp [A, B]; ring]
    ring

/-- Closed-form ratio representation of the Dirichlet kernel away from integer multiples of `π`. -/
theorem dirichletKernel_eq (l : ℕ) {t : ℝ} (ht : Real.sin (Real.pi * t) ≠ 0) :
    1 + 2 * ∑ m ∈ Finset.Icc 1 l, Real.cos (2 * Real.pi * (m : ℝ) * t) =
      Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) := by
  rw [← dirichletKernelSum_def, eq_div_iff ht, mul_comm, sin_pi_mul_dirichletKernelSum]

/-- `Real.sin (Real.pi * t)` is nonzero whenever `t` is not an integer. -/
theorem sin_pi_mul_ne_zero_of_not_int {t : ℝ} (ht : ∀ m : ℤ, t ≠ m) :
    Real.sin (Real.pi * t) ≠ 0 := by
  intro hsin; rcases Real.sin_eq_zero_iff.mp hsin with ⟨m, hm⟩
  exact ht m (mul_left_cancel₀ Real.pi_ne_zero (hm.symm.trans (mul_comm _ _)))

private lemma dirichletKernel_eq_of_mem_Ioo_int (l : ℕ) (k : ℤ) {t : ℝ}
    (ht1 : (k : ℝ) < t) (ht2 : t < (k : ℝ) + 1) :
    Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) =
      dirichletKernelSum l t := by
  refine (dirichletKernel_eq l (sin_pi_mul_ne_zero_of_not_int fun n hn ↦ ?_)).symm
  rw [hn] at ht1 ht2
  have hk1 : k < n := Int.cast_lt.mp ht1
  have hk2 : n < k + 1 := by exact_mod_cast ht2
  omega

private lemma hasDerivAt_sin_mul_div {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (fun u ↦ Real.sin (c * u) / c) (Real.cos (c * t)) t := by
  have ds : HasDerivAt (fun u : ℝ ↦ Real.sin (c * u)) (Real.cos (c * t) * c) t :=
    (Real.hasDerivAt_sin (c * t)).comp t (by simpa using (hasDerivAt_id t).const_mul c)
  exact (ds.div_const c).congr_deriv (mul_div_cancel_right₀ _ hc)

/-- Half-period integral of `dirichletKernelSum l` over `[0, 1 / 2]`. -/
theorem integral_dirichletKernelSum_half (l : ℕ) :
    ∫ t in (0 : ℝ)..(1 / 2 : ℝ), dirichletKernelSum l t = 1 / 2 := by
  have hcos : ∀ m ∈ Finset.Icc 1 l,
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.cos (2 * Real.pi * (m : ℝ) * t) = 0 := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    set c : ℝ := 2 * Real.pi * (m : ℝ)
    have hc : c ≠ 0 := by positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_sin_mul_div hc t)
      ((by fun_prop : Continuous fun t ↦ Real.cos (c * t)).intervalIntegrable _ _)]
    have hsin : Real.sin (c * (1 / 2 : ℝ)) = 0 := by
      rw [show c * (1 / 2 : ℝ) = (m : ℝ) * Real.pi by simp only [c]; ring]
      exact Real.sin_nat_mul_pi m
    rw [mul_zero, Real.sin_zero, zero_div, sub_zero, hsin, zero_div]
  simp_rw [dirichletKernelSum_def]
  have hsum := intervalIntegral.integral_finsetSum (μ := volume) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    (f := fun m t ↦ Real.cos (2 * Real.pi * (m : ℝ) * t)) (s := Finset.Icc 1 l) fun m _ ↦
      (by fun_prop : Continuous fun t ↦ Real.cos (2 * Real.pi * (m : ℝ) * t)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun t ↦
        2 * ∑ m ∈ Finset.Icc 1 l, Real.cos (2 * Real.pi * (m : ℝ) * t)).intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    intervalIntegral.integral_const_mul, hsum, Finset.sum_eq_zero hcos, mul_zero, add_zero]

/-- Half-period integral of the Dirichlet kernel over `[0, 1 / 2]`. -/
theorem integral_dirichletKernel_half (l : ℕ) :
    ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
      Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) = 1 / 2 := by
  refine (intervalIntegral.integral_congr_ae (ae_of_all volume fun t ht ↦ ?_)).trans
    (integral_dirichletKernelSum_half l)
  rw [Set.uIoc_of_le (by norm_num)] at ht
  exact dirichletKernel_eq_of_mem_Ioo_int l 0 (by simpa using ht.1) (by push_cast; linarith [ht.2])

private lemma integral_dirichletKernelSum_nat_add_half (l m : ℕ) :
    ∫ t in (m : ℝ)..((m : ℝ) + 1 / 2), dirichletKernelSum l t = 1 / 2 := by
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun t ↦ dirichletKernelSum l t) (m : ℝ) (a := 0) (b := 1 / 2)
  simp only [zero_add, add_comm (1 / 2 : ℝ) (m : ℝ)] at hcomp
  rw [← hcomp]; simp_rw [dirichletKernelSum_add_nat]; exact integral_dirichletKernelSum_half l

private lemma integral_dirichletKernelSum_nat_sub_half (l m : ℕ) :
    ∫ t in ((m : ℝ) - 1 / 2)..(m : ℝ), dirichletKernelSum l t = 1 / 2 := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun t ↦ dirichletKernelSum l t) (m : ℝ) (a := (m : ℝ) - 1 / 2) (b := m)
  simp only [sub_self, sub_sub_cancel] at hcomp
  rw [show (fun t ↦ dirichletKernelSum l ((m : ℝ) - t)) = dirichletKernelSum l from
    funext fun t ↦ by
      rw [← dirichletKernelSum_neg, neg_sub]; exact dirichletKernelSum_sub_nat l m t] at hcomp
  exact hcomp.trans (integral_dirichletKernelSum_half l)

/-! ### 2. Jordan's inequality and smooth kernel representations on `[-1 / 2, 1 / 2]` -/

/-- Jordan's inequality on `[0, 1 / 2]`: `2 * t ≤ Real.sin (Real.pi * t)`. -/
theorem two_mul_le_sin_pi_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    2 * t ≤ Real.sin (Real.pi * t) := by
  have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le ht0)
    ((mul_le_mul_of_nonneg_left ht1 Real.pi_pos.le).trans_eq (by ring))
  rwa [show 2 / Real.pi * (Real.pi * t) = 2 * t by field_simp] at h

/-- Lower bound on `|Real.sin (Real.pi * t) / t|` for nonzero `t ∈ [-1 / 2, 1 / 2]`. -/
theorem two_le_abs_sin_pi_div {t : ℝ} (ht0 : t ≠ 0) (ht1 : |t| ≤ 1 / 2) :
    2 ≤ |Real.sin (Real.pi * t) / t| := by
  have hpi : |Real.pi * t| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    exact (mul_le_mul_of_nonneg_left ht1 Real.pi_pos.le).trans_eq (by ring)
  have h := Real.mul_abs_le_abs_sin hpi
  rw [abs_mul, abs_of_pos Real.pi_pos,
    show 2 / Real.pi * (Real.pi * |t|) = 2 * |t| by field_simp] at h
  rw [abs_div, le_div_iff₀ (abs_pos.mpr ht0)]
  exact h

/-- Smooth integral extension of `t ↦ Real.sin (Real.pi * t) / t` taking value `Real.pi` at `0`. -/
noncomputable def sincPi (t : ℝ) : ℝ := Real.pi * ∫ u in (0 : ℝ)..1, Real.cos (Real.pi * t * u)

/-- Definitional unfolding of `sincPi`. -/
theorem sincPi_def (t : ℝ) :
    sincPi t = Real.pi * ∫ u in (0 : ℝ)..1, Real.cos (Real.pi * t * u) := rfl

/-- At `0`, `sincPi 0 = Real.pi`. -/
@[simp, grind =]
theorem sincPi_zero : sincPi 0 = Real.pi := by simp [sincPi]

/-- `sincPi` is an even function. -/
@[simp, grind =]
theorem sincPi_neg (t : ℝ) : sincPi (-t) = sincPi t := by simp [sincPi, Real.cos_neg]

/-- Away from `0`, `sincPi t = Real.sin (Real.pi * t) / t`. -/
theorem sincPi_eq_div {t : ℝ} (ht : t ≠ 0) : sincPi t = Real.sin (Real.pi * t) / t := by
  set a : ℝ := Real.pi * t
  have ha : a ≠ 0 := mul_ne_zero Real.pi_ne_zero ht
  rw [sincPi_def]; simp_rw [show ∀ u : ℝ, Real.pi * t * u = a * u by intro u; rfl]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hasDerivAt_sin_mul_div ha u)
    ((by fun_prop : Continuous fun u ↦ Real.cos (a * u)).intervalIntegrable _ _)]
  simp only [mul_one, mul_zero, Real.sin_zero, zero_div, sub_zero, a]; field_simp

/-- `sincPi` is `C^∞` on `ℝ`. -/
theorem contDiff_sincPi : ContDiff ℝ (⊤ : ℕ∞) sincPi := by
  have h : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ ↦ ∫ u in (0 : ℝ)..1, Real.cos (Real.pi * t * u)) :=
    ContDiff.parametric_intervalIntegral (n := (⊤ : ℕ∞))
      (f := fun p : ℝ × ℝ ↦ Real.cos (Real.pi * p.1 * p.2)) (by fun_prop)
  exact ContDiff.const_smul Real.pi h

/-- Lower bound `2 ≤ sincPi t` on `[-1 / 2, 1 / 2]`. -/
theorem two_le_sincPi {t : ℝ} (ht : |t| ≤ 1 / 2) : 2 ≤ sincPi t := by
  wlog ht0 : 0 ≤ t generalizing t
  · have hneg : 2 ≤ sincPi (-t) := this (by simpa using ht) (by linarith)
    rwa [sincPi_neg] at hneg
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [sincPi_zero]; exact Real.two_le_pi
  · rw [sincPi_eq_div ht_pos.ne', le_div_iff₀ ht_pos]
    exact two_mul_le_sin_pi_mul ht0 (abs_le.mp ht).2

/-- Smooth reciprocal of `sincPi`, extending `t / Real.sin (Real.pi * t)` smoothly across `0`. -/
noncomputable def sincPiInv (t : ℝ) : ℝ := (sincPi t)⁻¹

/-- Definitional unfolding of `sincPiInv`. -/
theorem sincPiInv_def (t : ℝ) : sincPiInv t = (sincPi t)⁻¹ := rfl

/-- At `0`, `sincPiInv 0 = Real.pi⁻¹`. -/
@[simp, grind =]
theorem sincPiInv_zero : sincPiInv 0 = Real.pi⁻¹ := by simp [sincPiInv]

/-- `sincPiInv` is an even function. -/
@[simp, grind =]
theorem sincPiInv_neg (t : ℝ) : sincPiInv (-t) = sincPiInv t := by simp [sincPiInv]

/-- Away from `0`, `sincPiInv t = t / Real.sin (Real.pi * t)`. -/
theorem sincPiInv_eq_div {t : ℝ} (ht : t ≠ 0) : sincPiInv t = t / Real.sin (Real.pi * t) := by
  rw [sincPiInv_def, sincPi_eq_div ht, inv_div]

/-- `sincPiInv` is `C^∞` at every point of `[-1 / 2, 1 / 2]`. -/
theorem contDiffAt_sincPiInv {t : ℝ} (ht : |t| ≤ 1 / 2) : ContDiffAt ℝ (⊤ : ℕ∞) sincPiInv t :=
  contDiff_sincPi.contDiffAt.inv (by linarith [two_le_sincPi ht])

/-- `sincPiInv` is `C^2` on `Set.Icc (-1 / 2) (1 / 2)`. -/
theorem contDiffOn_sincPiInv : ContDiffOn ℝ 2 sincPiInv (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
  fun _ ht ↦ (contDiffAt_sincPiInv (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)).contDiffWithinAt.of_le
    (by simp)

/-- Smooth integral representation of the cotangent-type defect `(π * t)⁻¹ - (sin (π * t))⁻¹`. -/
noncomputable def cotPiDefect (t : ℝ) : ℝ :=
  -Real.pi * t * (∫ u in (0 : ℝ)..1, ((1 - u) ^ 2 / 2) * Real.cos (Real.pi * t * u)) /
    (∫ v in (0 : ℝ)..1, Real.cos (Real.pi * t * v))

/-- Definitional unfolding of `cotPiDefect`. -/
theorem cotPiDefect_def (t : ℝ) :
    cotPiDefect t =
      -Real.pi * t * (∫ u in (0 : ℝ)..1, ((1 - u) ^ 2 / 2) * Real.cos (Real.pi * t * u)) /
        (∫ v in (0 : ℝ)..1, Real.cos (Real.pi * t * v)) := rfl

/-- At `0`, `cotPiDefect 0 = 0`. -/
@[simp, grind =]
theorem cotPiDefect_zero : cotPiDefect 0 = 0 := by simp [cotPiDefect]

/-- `cotPiDefect` is an odd function. -/
@[simp, grind =]
theorem cotPiDefect_neg (t : ℝ) : cotPiDefect (-t) = -cotPiDefect t := by
  simp only [cotPiDefect, mul_neg, neg_mul, Real.cos_neg]; ring

private lemma integral_one_sub_sq_div_two_mul_cos {a : ℝ} (ha : a ≠ 0) :
    ∫ u in (0 : ℝ)..1, ((1 - u) ^ 2 / 2) * Real.cos (a * u) = (a - Real.sin a) / a ^ 3 := by
  let F : ℝ → ℝ := fun u ↦
    ((1 - u) ^ 2 / (2 * a)) * Real.sin (a * u) -
      ((1 - u) / a ^ 2) * Real.cos (a * u) - Real.sin (a * u) / a ^ 3
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (((1 - u) ^ 2 / 2) * Real.cos (a * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have ds : HasDerivAt (fun v : ℝ ↦ Real.sin (a * v)) (Real.cos (a * u) * a) u :=
      (Real.hasDerivAt_sin (a * u)).comp u (by simpa using (hasDerivAt_id u).const_mul a)
    have dc : HasDerivAt (fun v : ℝ ↦ Real.cos (a * v)) (-Real.sin (a * u) * a) u :=
      (Real.hasDerivAt_cos (a * u)).comp u (by simpa using (hasDerivAt_id u).const_mul a)
    convert (((hlin.pow 2).div_const (2 * a)).mul ds |>.sub
      ((hlin.div_const (a ^ 2)).mul dc)).sub (ds.div_const (a ^ 3)) using 1
    simp only [Pi.pow_apply]; field_simp; ring
  have hint : IntervalIntegrable (fun u ↦ ((1 - u) ^ 2 / 2) * Real.cos (a * u)) volume 0 1 :=
    (by fun_prop : Continuous fun u ↦
      ((1 - u) ^ 2 / 2) * Real.cos (a * u)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [F, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    zero_mul, mul_one, mul_zero, sub_zero, zero_sub, Real.sin_zero, Real.cos_zero]
  field_simp; ring

/-- Away from `0` in `[-1 / 2, 1 / 2]`,
`cotPiDefect t = (Real.pi * t)⁻¹ - (Real.sin (Real.pi * t))⁻¹`. -/
theorem cotPiDefect_eq_sub {t : ℝ} (ht0 : t ≠ 0) (ht1 : |t| ≤ 1 / 2) :
    cotPiDefect t = (Real.pi * t)⁻¹ - (Real.sin (Real.pi * t))⁻¹ := by
  set a : ℝ := Real.pi * t
  have ha : a ≠ 0 := mul_ne_zero Real.pi_ne_zero ht0
  have hsin : Real.sin a ≠ 0 := sin_pi_mul_ne_zero_of_not_int fun m hm ↦ by
    rw [hm] at ht1
    rcases eq_or_ne m 0 with rfl | hm0
    · exact ht0 (by simpa using hm)
    · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      linarith
  have hden : ∫ v in (0 : ℝ)..1, Real.cos (a * v) = Real.sin a / a := by
    have hs := sincPi_eq_div ht0
    rw [sincPi_def] at hs
    rw [← mul_right_inj' Real.pi_ne_zero]
    calc
      Real.pi * ∫ v in (0 : ℝ)..1, Real.cos (a * v) =
          Real.pi * ∫ u in (0 : ℝ)..1, Real.cos (Real.pi * t * u) := rfl
      _ = Real.sin (Real.pi * t) / t := hs
      _ = Real.pi * (Real.sin a / a) := by simp only [a]; field_simp
  rw [cotPiDefect_def]
  simp_rw [show ∀ u : ℝ, Real.pi * t * u = a * u by intro u; rfl]
  rw [integral_one_sub_sq_div_two_mul_cos ha, hden, show -Real.pi * t = -a by simp only [a]; ring]
  field_simp; ring

/-- `cotPiDefect` is `C^∞` at every point of `[-1 / 2, 1 / 2]`. -/
theorem contDiffAt_cotPiDefect {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ContDiffAt ℝ (⊤ : ℕ∞) cotPiDefect t := by
  let num : ℝ → ℝ := fun x ↦
    -Real.pi * x * ∫ u in (0 : ℝ)..1, ((1 - u) ^ 2 / 2) * Real.cos (Real.pi * x * u)
  let den : ℝ → ℝ := fun x ↦ ∫ v in (0 : ℝ)..1, Real.cos (Real.pi * x * v)
  have hnum : ContDiff ℝ (⊤ : ℕ∞) num :=
    (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ -Real.pi * x)).mul
      (ContDiff.parametric_intervalIntegral (n := (⊤ : ℕ∞))
        (f := fun p : ℝ × ℝ ↦ ((1 - p.2) ^ 2 / 2) * Real.cos (Real.pi * p.1 * p.2))
        (by fun_prop))
  have hden : ContDiff ℝ (⊤ : ℕ∞) den :=
    ContDiff.parametric_intervalIntegral (n := (⊤ : ℕ∞))
      (f := fun p : ℝ × ℝ ↦ Real.cos (Real.pi * p.1 * p.2)) (by fun_prop)
  have hden_ne : den t ≠ 0 := by
    have hs := two_le_sincPi ht
    rw [sincPi_def] at hs
    intro hzero
    change ∫ v in (0 : ℝ)..1, Real.cos (Real.pi * t * v) = 0 at hzero
    rw [hzero, mul_zero] at hs
    linarith
  exact hnum.contDiffAt.div hden.contDiffAt hden_ne

/-- Uniform bounds on `cotPiDefect` and its first two derivatives on `[0, 1 / 2]`. -/
theorem cotPiDefect_bounds :
    ∃ C₀ C₁ C₂ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      |cotPiDefect t| ≤ C₀ * t ∧
      |deriv cotPiDefect t| ≤ C₁ ∧
      |iteratedDeriv 2 cotPiDefect t| ≤ C₂ := by
  set s : Set ℝ := Set.Icc (0 : ℝ) (1 / 2)
  have hs_uniq : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by norm_num)
  have h_smooth : ∀ t ∈ s, ContDiffAt ℝ (⊤ : ℕ∞) cotPiDefect t := fun t ht ↦
    contDiffAt_cotPiDefect (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
  have h_cd : ContDiffOn ℝ (⊤ : ℕ∞) cotPiDefect s := fun t ht ↦
    (h_smooth t ht).contDiffWithinAt
  have h_cont1 : ContinuousOn (deriv cotPiDefect) s :=
    (h_cd.continuousOn_iteratedDerivWithin (m := 1) (by simp) hs_uniq).congr fun t ht ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv hs_uniq ((h_smooth t ht).of_le (by simp)) ht,
        iteratedDeriv_one]
  have h_cont2 : ContinuousOn (iteratedDeriv 2 cotPiDefect) s :=
    (h_cd.continuousOn_iteratedDerivWithin (m := 2) (by simp) hs_uniq).congr fun t ht ↦
      (iteratedDerivWithin_eq_iteratedDeriv hs_uniq ((h_smooth t ht).of_le (by simp)) ht).symm
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn h_cont1
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn h_cont2
  refine ⟨C₁, C₁, C₂, fun t ht ↦ ?_⟩
  have hmv := (convex_Icc (0 : ℝ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy ↦ ((h_smooth y hy).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt)
    (fun y hy ↦ hC₁ y hy) ⟨le_rfl, by norm_num⟩ ht
  rw [cotPiDefect_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht.1] at hmv
  exact ⟨hmv, by simpa [Real.norm_eq_abs] using hC₁ t ht,
    by simpa [Real.norm_eq_abs] using hC₂ t ht⟩

/-! ### 3. Dirichlet remainder decompositions and repaired Lemma 3.1 -/

/-- Asymmetric split Dirichlet remainder series `R(f, x)` for continuous functions on `(0, ∞)`. -/
noncomputable def dirichletRemainder (f : ℝ → ℂ) (l : ℕ) (x : ℝ) : ℂ :=
  (∑' m : ℕ+, ∫ t in (m : ℝ)..((m : ℝ) + 1 / 2), (f (t * x) - f ((m : ℝ) * x)) *
    ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)) +
  ∑' m : ℕ+, ∫ t in ((m : ℝ) - 1 / 2)..(m : ℝ), (f (t * x) - f ((m : ℝ) * x)) *
    ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)

/-- Symmetric centered Dirichlet remainder series over `[-1 / 2, 1 / 2]`. -/
noncomputable def dirichletRemainderSymmetric (f : ℝ → ℂ) (l : ℕ) (x : ℝ) : ℂ :=
  ∑' m : ℕ+, ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
    ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)

/-- Definitional unfolding of `dirichletRemainderSymmetric`. -/
theorem dirichletRemainderSymmetric_def (f : ℝ → ℂ) (l : ℕ) (x : ℝ) :
    dirichletRemainderSymmetric f l x =
      ∑' m : ℕ+, ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ) := rfl

/-- One-sided limit Dirichlet remainder series with right/left limits `fPlus m` and `fMinus m`. -/
noncomputable def dirichletRemainderSided (f : ℝ → ℂ) (fPlus fMinus : ℕ+ → ℂ)
    (l : ℕ) (x : ℝ) : ℂ :=
  (∑' m : ℕ+, ∫ t in (m : ℝ)..((m : ℝ) + 1 / 2), (f (t * x) - fPlus m) *
    ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)) +
  ∑' m : ℕ+, ∫ t in ((m : ℝ) - 1 / 2)..(m : ℝ), (f (t * x) - fMinus m) *
    ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)

/-- When `fPlus m = fMinus m = f (m * x)`, `dirichletRemainderSided` reduces to
`dirichletRemainder`. -/
theorem dirichletRemainderSided_eq (f : ℝ → ℂ) (l : ℕ) (x : ℝ) :
    dirichletRemainderSided f (fun m ↦ f ((m : ℝ) * x)) (fun m ↦ f ((m : ℝ) * x)) l x =
      dirichletRemainder f l x := rfl

private lemma dirichlet_kernel_sub_nat (l : ℕ) (m : ℕ) (u : ℝ) :
    Real.sin ((2 * (l : ℝ) + 1) * Real.pi * (u - m)) / Real.sin (Real.pi * (u - m)) =
      Real.sin ((2 * (l : ℝ) + 1) * Real.pi * u) / Real.sin (Real.pi * u) := by
  have h1 : (2 * (l : ℝ) + 1) * Real.pi * (u - (m : ℝ)) =
      (2 * (l : ℝ) + 1) * Real.pi * u - (((2 * l + 1) * m : ℕ) : ℝ) * Real.pi := by
    push_cast; ring
  have h2 : Real.pi * (u - (m : ℝ)) = Real.pi * u - (m : ℝ) * Real.pi := by ring
  rw [h1, h2, Real.sin_sub_nat_mul_pi, Real.sin_sub_nat_mul_pi]
  have hpow : (-1 : ℝ) ^ ((2 * l + 1) * m) = (-1 : ℝ) ^ m := by
    rw [pow_mul, show (-1 : ℝ) ^ (2 * l + 1) = -1 from by rw [pow_add, pow_mul]; norm_num]
  rw [hpow, mul_div_mul_left _ _ (pow_ne_zero m (by norm_num))]

private lemma symmetric_term_intervalIntegrable {f : ℝ → ℂ} {l : ℕ} {x : ℝ} (hx : 0 < x)
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (m : ℕ+) :
    IntervalIntegrable (fun t ↦
      (f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ))
      volume (-1 / 2) (1 / 2) := by
  have hcont_f : ContinuousOn (fun t : ℝ ↦
      (f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
        ((dirichletKernelSum l t : ℝ) : ℂ)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    refine ContinuousOn.mul ?_
      (Complex.continuous_ofReal.comp (continuous_dirichletKernelSum l)).continuousOn
    refine ContinuousOn.sub ?_ continuousOn_const
    refine hf_cont.comp (by fun_prop) fun t ht ↦ ?_
    rw [Set.mem_Icc] at ht
    rw [Set.mem_Ioi]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m.pos
    nlinarith
  have hint_sum : IntervalIntegrable (fun t : ℝ ↦
      (f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
        ((dirichletKernelSum l t : ℝ) : ℂ)) volume (-1 / 2) (1 / 2) :=
    hcont_f.intervalIntegrable_of_Icc (by norm_num)
  refine hint_sum.congr_ae ?_
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))),
    ae_restrict_mem measurableSet_uIoc] with t ht ht_mem
  rw [Set.uIoc_of_le (by norm_num), Set.mem_Ioc] at ht_mem
  have hne : Real.sin (Real.pi * t) ≠ 0 :=
    sin_pi_mul_ne_zero_of_not_int fun k hk ↦ by
      have habs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht_mem.1], ht_mem.2⟩
      rw [hk] at habs
      rcases eq_or_ne k 0 with rfl | hk0
      · exact ht (by simpa using hk)
      · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        linarith
  rw [dirichletKernelSum_def, dirichletKernel_eq l hne]

private lemma integral_dirichletRemainder_half_eq (f : ℝ → ℂ) (l : ℕ) (x : ℝ) (m : ℕ+)
    (a b : ℝ) :
    (∫ t in (a + (m : ℝ))..(b + (m : ℝ)),
      (f (t * x) - f ((m : ℝ) * x)) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)) =
      ∫ t in a..b,
        (f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ) := by
  let φ : ℝ → ℂ := fun u ↦
    (f (u * x) - f ((m : ℝ) * x)) *
      ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * u) / Real.sin (Real.pi * u) : ℝ) : ℂ)
  rw [← intervalIntegral.integral_comp_add_right φ (m : ℝ) (a := a) (b := b)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hker := dirichlet_kernel_sub_nat l m (t + (m : ℝ))
  rw [add_sub_cancel_right] at hker
  dsimp only [φ]
  rw [add_mul, hker]

/-- Equality of the split remainder `dirichletRemainder` and symmetric remainder
`dirichletRemainderSymmetric` when both half-interval series are summable. -/
theorem dirichletRemainder_eq_symmetric {f : ℝ → ℂ} {l : ℕ} {x : ℝ} (hx : 0 < x)
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (h_sum_pos : Summable (fun m : ℕ+ ↦ ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
      (f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)))
    (h_sum_neg : Summable (fun m : ℕ+ ↦ ∫ t in (-1 / 2 : ℝ)..(0 : ℝ),
      (f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ))) :
    dirichletRemainder f l x = dirichletRemainderSymmetric f l x := by
  rw [dirichletRemainder, dirichletRemainderSymmetric]
  have hpos_eq : ∀ m : ℕ+,
      (∫ t in (m : ℝ)..((m : ℝ) + 1 / 2),
        (f (t * x) - f ((m : ℝ) * x)) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)) =
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
          (f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
            ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ) :=
    fun m ↦ by simpa [add_comm] using integral_dirichletRemainder_half_eq f l x m 0 (1 / 2)
  have hneg_eq : ∀ m : ℕ+,
      (∫ t in ((m : ℝ) - 1 / 2)..(m : ℝ),
        (f (t * x) - f ((m : ℝ) * x)) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)) =
        ∫ t in (-1 / 2 : ℝ)..(0 : ℝ),
          (f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
            ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ) := by
    intro m
    have h := integral_dirichletRemainder_half_eq f l x m (-1 / 2) 0
    rwa [show (-1 / 2 : ℝ) + (m : ℝ) = (m : ℝ) - 1 / 2 by ring, zero_add] at h
  simp_rw [hpos_eq, hneg_eq]
  rw [← h_sum_pos.tsum_add h_sum_neg]
  refine tsum_congr fun m ↦ ?_
  have hint := symmetric_term_intervalIntegrable hx hf_cont (l := l) m
  rw [add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (Set.uIcc_subset_uIcc_left (by norm_num)))
    (hint.mono_set (Set.uIcc_subset_uIcc_right (by norm_num)))

/-- Equality of `dirichletRemainder` and `dirichletRemainderSymmetric` under summability of the
symmetric `L¹` norm integrals on `[-1 / 2, 1 / 2]`. -/
theorem dirichletRemainder_eq_symmetric_of_norm_summable {f : ℝ → ℂ} {l : ℕ} {x : ℝ}
    (hx : 0 < x) (hf_cont : ContinuousOn f (Set.Ioi 0))
    (h_sum : Summable (fun m : ℕ+ ↦ ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      ‖(f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)‖)) :
    dirichletRemainder f l x = dirichletRemainderSymmetric f l x := by
  let H : ℕ+ → ℝ → ℂ := fun m t ↦
    (f (t * x + (m : ℝ) * x) - f ((m : ℝ) * x)) *
      ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)
  have hsub : ∀ {a b : ℝ}, -1 / 2 ≤ a → a ≤ b → b ≤ 1 / 2 →
      Summable (fun m : ℕ+ ↦ ∫ t in a..b, H m t) := by
    intro a b ha hab hb
    refine Summable.of_norm_bounded h_sum fun m ↦ ?_
    have hm := symmetric_term_intervalIntegrable hx hf_cont (l := l) m
    calc
      ‖∫ t in a..b, H m t‖ ≤ ∫ t in a..b, ‖H m t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖H m t‖ :=
        intervalIntegral.integral_mono_interval ha hab hb
          (ae_of_all _ fun _ ↦ norm_nonneg _) hm.norm
  exact dirichletRemainder_eq_symmetric hx hf_cont
    (hsub (by norm_num) (by norm_num) le_rfl) (hsub le_rfl (by norm_num) (by norm_num))

private lemma integral_even_mul_exp_eq {f : ℝ → ℂ} (hf_int : Integrable f)
    (hf_even : ∀ t : ℝ, f (-t) = f t) (ξ : ℝ) :
    (∫ u : ℝ, f u * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ))) =
      2 * ∫ u in Set.Ioi (0 : ℝ), f u * (Real.cos (2 * Real.pi * u * ξ) : ℂ) := by
  let g : ℝ → ℂ := fun u ↦ f u * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ))
  have hg_int : Integrable g :=
    hf_int.mul_bdd ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun u ↦ by
        rw [show 2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ) =
            ((2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
  have hsplit : (∫ u : ℝ, g u) = (∫ u in Set.Ioi (0 : ℝ), g u) + ∫ u in Set.Iic (0 : ℝ), g u := by
    simpa [Set.compl_Ioi] using (integral_add_compl measurableSet_Ioi hg_int).symm
  have hIic : (∫ u in Set.Iic (0 : ℝ), g u) = ∫ u in Set.Ioi (0 : ℝ), g (-u) := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
    have hmp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding g (Set.Iio (0 : ℝ))
    have hpre : (Homeomorph.neg ℝ) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by ext u; simp
    simpa [hpre] using hmp.symm
  rw [hsplit, hIic, ← integral_add hg_int.integrableOn hg_int.comp_neg.integrableOn,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  have hexp1 : 2 * Real.pi * Complex.I * (u : ℂ) * (ξ : ℂ) =
      ((2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hexp2 : 2 * Real.pi * Complex.I * ((-u : ℝ) : ℂ) * (ξ : ℂ) =
      ((-(2 * Real.pi * u * ξ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  simp only [g, hf_even u, hexp1, hexp2, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private noncomputable def halfOpenPartition (n : ℕ) : Set ℝ :=
  if n = 0 then Set.Ioc 0 (1 / 2) else Set.Ioc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)

private lemma halfOpenPartition_measurable (n : ℕ) : MeasurableSet (halfOpenPartition n) := by
  by_cases hn : n = 0 <;> simp [halfOpenPartition, hn, measurableSet_Ioc]

private lemma halfOpenPartition_pairwiseDisjoint :
    Pairwise (fun i j ↦ Disjoint (halfOpenPartition i) (halfOpenPartition j)) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (by omega)).symm
  by_cases hi : i = 0
  · subst hi; have hj0 : j ≠ 0 := by omega
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.pos_of_ne_zero hj0
    simp only [halfOpenPartition, ↓reduceIte, hj0]
    exact Set.Ioc_disjoint_Ioc_of_le (by linarith)
  · have hj0 : j ≠ 0 := by omega
    have hij1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
    simp only [halfOpenPartition, hi, ↓reduceIte, hj0]
    exact Set.Ioc_disjoint_Ioc_of_le (by linarith)

private lemma iUnion_halfOpenPartition : (⋃ n : ℕ, halfOpenPartition n) = Set.Ioi (0 : ℝ) := by
  ext t; simp only [Set.mem_iUnion, Set.mem_Ioi]
  constructor
  · rintro ⟨n, hn⟩
    by_cases hn0 : n = 0
    · simp only [halfOpenPartition, hn0, ↓reduceIte, Set.mem_Ioc] at hn; exact hn.1
    · simp only [halfOpenPartition, hn0, ↓reduceIte, Set.mem_Ioc] at hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      linarith [hn.1]
  · intro ht
    by_cases ht1 : t ≤ 1 / 2
    · exact ⟨0, by simp [halfOpenPartition, ht, show t ≤ 2⁻¹ by norm_num at ht1 ⊢; exact ht1]⟩
    · refine ⟨Nat.ceil (t - 1 / 2), ?_⟩
      have hpos : 0 < t - 1 / 2 := by linarith
      have hne : Nat.ceil (t - 1 / 2) ≠ 0 := (Nat.ceil_pos.mpr hpos).ne'
      simp only [halfOpenPartition, hne, ↓reduceIte, Set.mem_Ioc]
      have h1 : (Nat.ceil (t - 1 / 2) : ℝ) < (t - 1 / 2) + 1 := Nat.ceil_lt_add_one hpos.le
      have h2 : t - 1 / 2 ≤ (Nat.ceil (t - 1 / 2) : ℝ) := Nat.le_ceil _
      exact ⟨by linarith, by linarith⟩

private lemma hasSum_halfOpenPartition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → E} (hG : IntegrableOn G (Set.Ioi 0)) :
    HasSum (fun m : ℕ+ ↦ ∫ t in Set.Ioc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2), G t)
      ((∫ t in Set.Ioi (0 : ℝ), G t) - ∫ t in Set.Ioc (0 : ℝ) (1 / 2), G t) := by
  have hsum := hasSum_integral_iUnion halfOpenPartition_measurable
    halfOpenPartition_pairwiseDisjoint (by rwa [iUnion_halfOpenPartition])
  rw [iUnion_halfOpenPartition] at hsum
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum
  simp only [Finset.sum_range_one, halfOpenPartition, ↓reduceIte] at hshift
  refine Equiv.pnatEquivNat.symm.hasSum_iff.mp (hshift.congr_fun fun k ↦ ?_)
  have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
  simp only [Function.comp_apply, Equiv.pnatEquivNat_symm_apply]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  simp [Nat.succPNat]

private lemma integral_Ioc_sub_add_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ → E) (m : ℕ+) (hG : IntegrableOn G (Set.Ioc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2))) :
    (∫ t in Set.Ioc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2), G t) =
      (∫ t in ((m : ℝ) - 1 / 2)..(m : ℝ), G t) +
        (∫ t in (m : ℝ)..((m : ℝ) + 1 / 2), G t) := by
  rw [← intervalIntegral.integral_of_le (by linarith)]
  have hint : IntervalIntegrable G volume ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hG
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (by rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
                       exact Set.Icc_subset_Icc le_rfl (by linarith)))
    (hint.mono_set (by rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
                       exact Set.Icc_subset_Icc (by linarith) le_rfl))).symm

private lemma norm_integral_dirichlet_le {f : ℝ → ℂ} {x : ℝ} {l : ℕ}
    (hfx_int : Integrable (fun t : ℝ ↦ f (x * t)))
    (hF_int : Integrable (fun t : ℝ ↦ f (x * t) * ((dirichletKernelSum l t : ℝ) : ℂ)))
    {a b c d : ℝ} (hab : a ≤ b) (hsub : Set.Ioc a b ⊆ Set.Ioc c d) :
    ‖∫ t in a..b, f (x * t) * ((dirichletKernelSum l t : ℝ) : ℂ)‖ ≤
      (2 * (l : ℝ) + 1) * ∫ t in Set.Ioc c d, ‖f (x * t)‖ := by
  calc
    ‖∫ t in a..b, f (x * t) * ((dirichletKernelSum l t : ℝ) : ℂ)‖
        ≤ ∫ t in a..b, ‖f (x * t) * ((dirichletKernelSum l t : ℝ) : ℂ)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ = ∫ t in Set.Ioc a b, ‖f (x * t) * ((dirichletKernelSum l t : ℝ) : ℂ)‖ :=
      intervalIntegral.integral_of_le hab
    _ ≤ ∫ t in Set.Ioc a b, (2 * (l : ℝ) + 1) * ‖f (x * t)‖ := by
      refine setIntegral_mono_on hF_int.norm.integrableOn
        (hfx_int.norm.const_mul _).integrableOn measurableSet_Ioc fun t _ ↦ ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [mul_comm (2 * (l : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_left (abs_dirichletKernelSum_le l t) (norm_nonneg _)
    _ = (2 * (l : ℝ) + 1) * ∫ t in Set.Ioc a b, ‖f (x * t)‖ :=
      integral_const_mul _ _
    _ ≤ (2 * (l : ℝ) + 1) * ∫ t in Set.Ioc c d, ‖f (x * t)‖ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact setIntegral_mono_set hfx_int.norm.integrableOn
        (ae_of_all _ fun _ ↦ norm_nonneg _) (Filter.Eventually.of_forall fun _ hx ↦ hsub hx)

private lemma integral_sub_const_mul_dirichlet_eq {f : ℝ → ℂ} {x : ℝ} {l : ℕ}
    (hF_int : Integrable (fun t : ℝ ↦ f (x * t) * ((dirichletKernelSum l t : ℝ) : ℂ)))
    {a b : ℝ} (c : ℂ)
    (hker_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b →
      Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) =
        dirichletKernelSum l t)
    (hker_int : ∫ t in a..b, dirichletKernelSum l t = 1 / 2) :
    (∫ t in a..b, (f (t * x) - c) *
      ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)) =
      (∫ t in a..b, f (x * t) * ((dirichletKernelSum l t : ℝ) : ℂ)) - (1 / 2 : ℂ) * c := by
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b →
      (f (t * x) - c) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ) =
        f (x * t) * ((dirichletKernelSum l t : ℝ) : ℂ) -
          c * ((dirichletKernelSum l t : ℝ) : ℂ) := by
    filter_upwards [hker_ae] with t ht_ae ht_mem
    rw [ht_ae ht_mem]; simp only [mul_comm t x, sub_mul]
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_sub (hF_int.intervalIntegrable : IntervalIntegrable _ volume a b)
      ((by fun_prop : Continuous fun t : ℝ ↦
        c * ((dirichletKernelSum l t : ℝ) : ℂ)).intervalIntegrable (μ := volume) a b),
    intervalIntegral.integral_const_mul]
  have hc : (∫ t in a..b, ((dirichletKernelSum l t : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
    have hcom := Complex.ofRealCLM.intervalIntegral_comp_comm
      ((continuous_dirichletKernelSum l).intervalIntegrable (μ := volume) a b)
    rw [hker_int] at hcom
    exact hcom
  rw [hc, mul_comm c]; norm_num

/-- Repaired Lemma 3.1 for even integrable functions with summable right and
left limits at `m * x`. -/
theorem lem3_1_sided {f : ℝ → ℂ} (hf_int : Integrable f) (hf_even : ∀ t : ℝ, f (-t) = f t)
    (hf_zero : (∫ t : ℝ, f t) = 0) {x : ℝ} (hx : 0 < x) (l : ℕ)
    (hf_plus_sum : Summable (fun m : ℕ+ ↦ Filter.limUnder (𝓝[>] ((m : ℝ) * x)) f))
    (hf_minus_sum : Summable (fun m : ℕ+ ↦ Filter.limUnder (𝓝[<] ((m : ℝ) * x)) f)) :
    (x : ℂ)⁻¹ * (∑ m ∈ Finset.Icc 1 l,
      ∫ u : ℝ, f u * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * ((m : ℝ) / x : ℂ))) =
      (∑' m : ℕ+, (Filter.limUnder (𝓝[>] ((m : ℝ) * x)) f +
          Filter.limUnder (𝓝[<] ((m : ℝ) * x)) f) / 2) +
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ), f (x * t) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)) +
        dirichletRemainderSided f
          (fun m ↦ Filter.limUnder (𝓝[>] ((m : ℝ) * x)) f)
          (fun m ↦ Filter.limUnder (𝓝[<] ((m : ℝ) * x)) f) l x := by
  let fPlus : ℕ+ → ℂ := fun m ↦ Filter.limUnder (𝓝[>] ((m : ℝ) * x)) f
  let fMinus : ℕ+ → ℂ := fun m ↦ Filter.limUnder (𝓝[<] ((m : ℝ) * x)) f
  let F : ℝ → ℂ := fun t ↦ f (x * t) * ((dirichletKernelSum l t : ℝ) : ℂ)
  have hfx_int : Integrable (fun t : ℝ ↦ f (x * t)) := hf_int.comp_mul_left' hx.ne'
  have hF_int : Integrable F :=
    hfx_int.mul_bdd ((Complex.continuous_ofReal.comp
      (continuous_dirichletKernelSum l)).aestronglyMeasurable) (ae_of_all _ fun t ↦ by
        simpa [Complex.norm_real, Real.norm_eq_abs] using abs_dirichletKernelSum_le l t)
  have hIoi_zero : (∫ t in Set.Ioi (0 : ℝ), f (x * t)) = 0 := by
    have h0 := integral_even_mul_exp_eq hf_int hf_even 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Real.cos_zero,
      Complex.ofReal_one, hf_zero] at h0
    have hIoi_u : (∫ u in Set.Ioi (0 : ℝ), f u) = 0 :=
      (mul_eq_zero.mp h0.symm).resolve_left (by norm_num)
    rw [integral_comp_mul_left_Ioi f 0 hx, mul_zero, hIoi_u, smul_zero]
  have hLHS : (x : ℂ)⁻¹ * (∑ m ∈ Finset.Icc 1 l,
      ∫ u : ℝ, f u * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * ((m : ℝ) / x : ℂ))) =
      ∫ t in Set.Ioi (0 : ℝ), F t := by
    have hterm : ∀ m ∈ Finset.Icc 1 l,
        (x : ℂ)⁻¹ * (∫ u : ℝ, f u *
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * ((m : ℝ) / x : ℂ))) =
          2 * ∫ t in Set.Ioi (0 : ℝ), f (x * t) * (Real.cos (2 * Real.pi * (m : ℝ) * t) : ℂ) := by
      intro m _
      rw [← Complex.ofReal_div (m : ℝ) x, integral_even_mul_exp_eq hf_int hf_even ((m : ℝ) / x)]
      have hscale := integral_comp_mul_left_Ioi
        (fun u : ℝ ↦ f u * (Real.cos (2 * Real.pi * u * ((m : ℝ) / x)) : ℂ)) 0 hx
      simp only [mul_zero, Complex.real_smul] at hscale
      rw [← mul_assoc, mul_comm ((x : ℂ)⁻¹) 2, mul_assoc, ← Complex.ofReal_inv, ← hscale]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_; congr 2; field_simp
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hint_m : ∀ m ∈ Finset.Icc 1 l,
        Integrable (fun t : ℝ ↦ f (x * t) * (Real.cos (2 * Real.pi * (m : ℝ) * t) : ℂ)) :=
      fun m _ ↦ hfx_int.mul_bdd ((Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
        (ae_of_all _ fun t ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    rw [← integral_finsetSum _ fun m hm ↦ (hint_m m hm).integrableOn, ← integral_const_mul,
      ← zero_add (∫ t in Set.Ioi (0 : ℝ), _), ← hIoi_zero,
      ← integral_add hfx_int.integrableOn
        ((integrable_finsetSum _ hint_m).const_mul 2).integrableOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [F, dirichletKernelSum_def]; push_cast
    rw [← Finset.mul_sum]; ring
  have hpart := hasSum_halfOpenPartition hF_int.integrableOn
  have h0_eq : (∫ t in Set.Ioc (0 : ℝ) (1 / 2), F t) =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), f (x * t) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_of_le (by norm_num)]
    refine intervalIntegral.integral_congr_ae (ae_of_all volume fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num)] at ht
    simp only [F, dirichletKernel_eq_of_mem_Ioo_int l 0 (by simpa using ht.1)
      (by push_cast; linarith [ht.2])]
  have hnorm_part := hasSum_halfOpenPartition hfx_int.norm.integrableOn
  have hI_pos_sum : Summable (fun m : ℕ+ ↦ ∫ t in (m : ℝ)..((m : ℝ) + 1 / 2), F t) :=
    Summable.of_norm_bounded (hnorm_part.summable.const_smul (2 * (l : ℝ) + 1)) fun m ↦
      norm_integral_dirichlet_le hfx_int hF_int (by linarith)
        (Set.Ioc_subset_Ioc_left (by linarith))
  have hI_neg_sum : Summable (fun m : ℕ+ ↦ ∫ t in ((m : ℝ) - 1 / 2)..(m : ℝ), F t) :=
    Summable.of_norm_bounded (hnorm_part.summable.const_smul (2 * (l : ℝ) + 1)) fun m ↦
      norm_integral_dirichlet_le hfx_int hF_int (by linarith)
        (Set.Ioc_subset_Ioc_right (by linarith))
  have hrem_pos_eq : ∀ m : ℕ+,
      (∫ t in (m : ℝ)..((m : ℝ) + 1 / 2), (f (t * x) - fPlus m) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)) =
        (∫ t in (m : ℝ)..((m : ℝ) + 1 / 2), F t) - (1 / 2 : ℂ) * fPlus m := fun m ↦
    integral_sub_const_mul_dirichlet_eq hF_int (fPlus m) (ae_of_all volume fun t ht ↦ by
      rw [Set.uIoc_of_le (by linarith)] at ht
      exact dirichletKernel_eq_of_mem_Ioo_int l (m : ℤ)
        (by push_cast; exact ht.1) (by push_cast; linarith [ht.2]))
      (integral_dirichletKernelSum_nat_add_half l m)
  have hrem_neg_eq : ∀ m : ℕ+,
      (∫ t in ((m : ℝ) - 1 / 2)..(m : ℝ), (f (t * x) - fMinus m) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)) =
        (∫ t in ((m : ℝ) - 1 / 2)..(m : ℝ), F t) - (1 / 2 : ℂ) * fMinus m := fun m ↦
    integral_sub_const_mul_dirichlet_eq hF_int (fMinus m) (by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (m : ℝ))] with t ht_ne ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      have ht_lt : t < (m : ℝ) := lt_of_le_of_ne ht.2 ht_ne
      exact dirichletKernel_eq_of_mem_Ioo_int l ((m : ℤ) - 1)
        (by push_cast; linarith [ht.1]) (by push_cast; linarith))
      (integral_dirichletKernelSum_nat_sub_half l m)
  have hrem_pos_sum := hI_pos_sum.sub (hf_plus_sum.const_smul (1 / 2 : ℂ))
  have hrem_neg_sum := hI_neg_sum.sub (hf_minus_sum.const_smul (1 / 2 : ℂ))
  simp only [smul_eq_mul] at hrem_pos_sum hrem_neg_sum
  have hrem_sum := hrem_pos_sum.add hrem_neg_sum
  have havg_sum := (hf_plus_sum.add hf_minus_sum).div_const 2
  rw [hLHS]
  change (∫ t in Set.Ioi (0 : ℝ), F t) =
    (∑' m : ℕ+, (fPlus m + fMinus m) / 2) +
      (∫ t in (0 : ℝ)..(1 / 2 : ℝ), f (x * t) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)) +
      dirichletRemainderSided f fPlus fMinus l x
  rw [eq_add_of_sub_eq' hpart.tsum_eq.symm, h0_eq, dirichletRemainderSided]
  simp_rw [hrem_pos_eq, hrem_neg_eq]
  rw [add_assoc, ← hrem_pos_sum.tsum_add hrem_neg_sum,
    add_left_comm (∑' m : ℕ+, (fPlus m + fMinus m) / 2), ← havg_sum.tsum_add hrem_sum]
  congr 1; refine tsum_congr fun m ↦ ?_
  rw [integral_Ioc_sub_add_half F m hF_int.integrableOn]; ring

/-- Repaired Lemma 3.1 for even integrable functions continuous on `(0, ∞)`
with vanishing mean. -/
theorem lem3_1 {f : ℝ → ℂ} (hf_int : Integrable f) (hf_even : ∀ t : ℝ, f (-t) = f t)
    (hf_zero : (∫ t : ℝ, f t) = 0) (hf_cont : ContinuousOn f (Set.Ioi 0))
    {x : ℝ} (hx : 0 < x) (l : ℕ)
    (hf_sum : Summable (fun m : ℕ+ ↦ f ((m : ℝ) * x))) :
    (x : ℂ)⁻¹ * (∑ m ∈ Finset.Icc 1 l,
      ∫ u : ℝ, f u * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * ((m : ℝ) / x : ℂ))) =
      (∑' m : ℕ+, f ((m : ℝ) * x)) +
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ), f (x * t) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)) +
        dirichletRemainder f l x := by
  have hlim : ∀ m : ℕ+, ContinuousAt f ((m : ℝ) * x) := fun m ↦
    hf_cont.continuousAt (isOpen_Ioi.mem_nhds (mul_pos (by exact_mod_cast m.pos) hx))
  have hp : ∀ m : ℕ+, Filter.limUnder (𝓝[>] ((m : ℝ) * x)) f = f ((m : ℝ) * x) :=
    fun m ↦ ((hlim m).tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hm : ∀ m : ℕ+, Filter.limUnder (𝓝[<] ((m : ℝ) * x)) f = f ((m : ℝ) * x) :=
    fun m ↦ ((hlim m).tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have h1 := lem3_1_sided hf_int hf_even hf_zero hx l
    (by simp_rw [hp]; exact hf_sum) (by simp_rw [hm]; exact hf_sum)
  simp only [hp, hm, dirichletRemainderSided_eq] at h1
  simpa using h1

/-! ### 4. Counterexample to the literal unguarded statement of Lemma 3.1 -/

private noncomputable def bump (s : ℝ) : ℝ := Real.smoothTransition (1 - 16 * s ^ 2)

private lemma bump_contDiff : ContDiff ℝ (⊤ : ℕ∞) bump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

private lemma bump_neg (s : ℝ) : bump (-s) = bump s := by simp [bump]
private lemma bump_nonneg (s : ℝ) : 0 ≤ bump s := Real.smoothTransition.nonneg _
private lemma bump_le_one (s : ℝ) : bump s ≤ 1 := Real.smoothTransition.le_one _
private lemma bump_zero : bump 0 = 1 := by simp [bump, Real.smoothTransition.one_of_one_le le_rfl]

private lemma bump_eq_zero_of_abs_ge {s : ℝ} (hs : 1 / 4 ≤ |s|) : bump s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : (1 / 4 : ℝ) ^ 2 ≤ s ^ 2 := by rw [← sq_abs s]; exact sq_le_sq' (by linarith) hs
  linarith

private lemma bump_support_subset : Function.support bump ⊆ Set.Icc (-1 / 4 : ℝ) (1 / 4) := by
  intro s hs; by_contra hnot
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  refine hs (bump_eq_zero_of_abs_ge ?_)
  rcases hnot with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

private lemma bump_integrable : Integrable bump :=
  bump_contDiff.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc bump_support_subset)

private lemma bump_integral_le_half : (∫ s : ℝ, bump s) ≤ 1 / 2 := by
  have hind : (Set.Icc (-1 / 4 : ℝ) (1 / 4)).indicator bump = bump :=
    Set.indicator_eq_self.mpr bump_support_subset
  rw [← hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (a := (-1 / 4 : ℝ)) (b := (1 / 4 : ℝ)) (by norm_num)]
  have hmono := intervalIntegral.integral_mono_on (a := (-1 / 4 : ℝ)) (b := (1 / 4 : ℝ))
    (by norm_num) bump_integrable.intervalIntegrable intervalIntegrable_const
    fun s _ ↦ bump_le_one s
  simpa using hmono.trans_eq (by norm_num)

private noncomputable def innerBump (t : ℝ) : ℝ :=
  bump (8 * (t - 1 / 4)) + bump (8 * (t + 1 / 4))

private lemma innerBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) innerBump :=
  (bump_contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).add
    (bump_contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const)))

private lemma innerBump_neg (t : ℝ) : innerBump (-t) = innerBump t := by
  simp only [innerBump]
  rw [show 8 * (-t - 1 / 4) = -(8 * (t + 1 / 4)) by ring,
    show 8 * (-t + 1 / 4) = -(8 * (t - 1 / 4)) by ring, bump_neg, bump_neg, add_comm]

private lemma innerBump_zero : innerBump 0 = 0 := by
  simp only [innerBump]
  rw [bump_eq_zero_of_abs_ge (by norm_num), bump_eq_zero_of_abs_ge (by norm_num), add_zero]

private lemma innerBump_eq_zero_of_abs_ge {t : ℝ} (ht : 3 / 8 ≤ |t|) : innerBump t = 0 := by
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht
    rw [innerBump, bump_eq_zero_of_abs_ge (by rw [abs_of_nonneg (by linarith)]; linarith),
      bump_eq_zero_of_abs_ge (by rw [abs_of_nonneg (by linarith)]; linarith), add_zero]
  · rw [abs_of_nonpos ht0] at ht
    rw [innerBump, bump_eq_zero_of_abs_ge (by rw [abs_of_nonpos (by linarith)]; linarith),
      bump_eq_zero_of_abs_ge (by rw [abs_of_nonpos (by linarith)]; linarith), add_zero]

private lemma innerBump_integrable : Integrable innerBump :=
  (bump_integrable.comp_mul_left' (by norm_num)).comp_sub_right (1 / 4) |>.add
    ((bump_integrable.comp_mul_left' (by norm_num)).comp_add_right (1 / 4))

private lemma innerBump_fourier_one :
    (∫ t : ℝ, innerBump t * Real.cos (2 * Real.pi * t)) = 0 := by
  have hcos_meas : AEStronglyMeasurable (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) volume :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hint1 : Integrable (fun t : ℝ ↦ bump (8 * (t - 1 / 4)) * Real.cos (2 * Real.pi * t)) :=
    ((bump_integrable.comp_mul_left' (by norm_num)).comp_sub_right (1 / 4)).mul_bdd
      hcos_meas (ae_of_all _ fun _ ↦ Real.abs_cos_le_one _)
  have hint2 : Integrable (fun t : ℝ ↦ bump (8 * (t + 1 / 4)) * Real.cos (2 * Real.pi * t)) :=
    ((bump_integrable.comp_mul_left' (by norm_num)).comp_add_right (1 / 4)).mul_bdd
      hcos_meas (ae_of_all _ fun _ ↦ Real.abs_cos_le_one _)
  have hzero1 : (∫ t : ℝ, bump (8 * (t - 1 / 4)) * Real.cos (2 * Real.pi * t)) = 0 := by
    rw [← integral_add_right_eq_self
      (fun t : ℝ ↦ bump (8 * (t - 1 / 4)) * Real.cos (2 * Real.pi * t)) (1 / 4)]
    have hself := integral_neg_eq_self
      (fun s : ℝ ↦ bump (8 * (s + 1 / 4 - 1 / 4)) * Real.cos (2 * Real.pi * (s + 1 / 4))) volume
    have hneg : (fun s : ℝ ↦ bump (8 * (-s + 1 / 4 - 1 / 4)) *
        Real.cos (2 * Real.pi * (-s + 1 / 4))) =
        fun s : ℝ ↦ -(bump (8 * (s + 1 / 4 - 1 / 4)) * Real.cos (2 * Real.pi * (s + 1 / 4))) := by
      ext s
      rw [add_sub_cancel_right, add_sub_cancel_right, mul_neg (8 : ℝ) s, bump_neg,
        show 2 * Real.pi * (-s + 1 / 4) = -(2 * Real.pi * s) + Real.pi / 2 by ring,
        show 2 * Real.pi * (s + 1 / 4) = 2 * Real.pi * s + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, Real.cos_add_pi_div_two, Real.sin_neg]
      ring
    rw [hneg, integral_neg] at hself; linarith
  have hzero2 : (∫ t : ℝ, bump (8 * (t + 1 / 4)) * Real.cos (2 * Real.pi * t)) =
      ∫ t : ℝ, bump (8 * (t - 1 / 4)) * Real.cos (2 * Real.pi * t) := by
    rw [← integral_neg_eq_self (fun t : ℝ ↦ bump (8 * (t + 1 / 4)) * Real.cos (2 * Real.pi * t))]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
    rw [show 8 * (-t + 1 / 4) = -(8 * (t - 1 / 4)) by ring, bump_neg, mul_neg, Real.cos_neg]
  simp_rw [innerBump, add_mul]
  rw [integral_add hint1 hint2, hzero2, hzero1, add_zero]

private lemma innerBump_dirichlet_pos :
    0 < ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
      innerBump t * (Real.sin (3 * Real.pi * t) / Real.sin (Real.pi * t)) := by
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) (1 / 2) →
      innerBump t * (Real.sin (3 * Real.pi * t) / Real.sin (Real.pi * t)) =
        innerBump t * dirichletKernelSum 1 t := by
    refine ae_of_all volume fun t ht ↦ ?_
    rw [Set.uIoc_of_le (by norm_num)] at ht
    rw [show (3 : ℝ) * Real.pi * t = (2 * ((1 : ℕ) : ℝ) + 1) * Real.pi * t by norm_num,
      dirichletKernel_eq_of_mem_Ioo_int 1 0 (by simpa using ht.1) (by push_cast; linarith [ht.2])]
  rw [intervalIntegral.integral_congr_ae hae]
  refine intervalIntegral.integral_pos (by norm_num)
    (innerBump_contDiff.continuous.mul (continuous_dirichletKernelSum 1)).continuousOn
    (fun t ht ↦ ?_) ?_
  · by_cases hzero : innerBump t = 0
    · simp [hzero]
    · have hlt : |8 * (t - 1 / 4)| < 1 / 4 ∨ |8 * (t + 1 / 4)| < 1 / 4 := by
        by_contra hnot; push Not at hnot
        exact hzero (by rw [innerBump, bump_eq_zero_of_abs_ge hnot.1,
          bump_eq_zero_of_abs_ge hnot.2, add_zero])
      have ht_pos : 0 < t := by rcases hlt with h1 | h2 <;> rw [abs_lt] at * <;> linarith [ht.1]
      have hker : dirichletKernelSum 1 t = Real.sin (3 * Real.pi * t) / Real.sin (Real.pi * t) := by
        rw [show (3 : ℝ) * Real.pi * t = (2 * ((1 : ℕ) : ℝ) + 1) * Real.pi * t by norm_num]
        exact (dirichletKernel_eq_of_mem_Ioo_int 1 0 (by simpa using ht_pos)
          (by push_cast; linarith [ht.2])).symm
      rw [hker]
      have hlt_pi : Real.pi * t < Real.pi := by nlinarith [ht.2, Real.pi_pos]
      have hsin1 : 0 < Real.sin (Real.pi * t) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht_pos) hlt_pi
      have hsin3 : 0 ≤ Real.sin (3 * Real.pi * t) := by
        rcases hlt with h1 | h2
        · rw [abs_lt] at h1
          exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).le
        · rw [abs_lt] at h2; linarith [ht.1]
      exact mul_nonneg (add_nonneg (bump_nonneg _) (bump_nonneg _)) (div_nonneg hsin3 hsin1.le)
  · refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hib : 0 < innerBump (1 / 4) := by
      simp only [innerBump, sub_self, mul_zero, bump_zero]
      linarith [bump_nonneg (8 * ((1 / 4 : ℝ) + 1 / 4))]
    have hker : dirichletKernelSum 1 (1 / 4) = 1 := by
      simp only [dirichletKernelSum, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
      rw [show 2 * Real.pi * 1 * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]; norm_num
    rwa [hker, mul_one]

private noncomputable def spikeTerm (m : ℕ+) (t : ℝ) : ℝ :=
  bump (2 ^ ((m : ℕ) + 2) * (t - (m : ℝ))) + bump (2 ^ ((m : ℕ) + 2) * (t + (m : ℝ)))

private noncomputable def spikeTrain (t : ℝ) : ℝ := ∑' m : ℕ+, spikeTerm m t

private lemma spikeTerm_contDiff (m : ℕ+) : ContDiff ℝ (⊤ : ℕ∞) (spikeTerm m) :=
  (bump_contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).add
    (bump_contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const)))

private lemma spikeTerm_neg (m : ℕ+) (t : ℝ) : spikeTerm m (-t) = spikeTerm m t := by
  simp only [spikeTerm]
  rw [show 2 ^ ((m : ℕ) + 2) * (-t - (m : ℝ)) = -(2 ^ ((m : ℕ) + 2) * (t + (m : ℝ))) by ring,
    show 2 ^ ((m : ℕ) + 2) * (-t + (m : ℝ)) = -(2 ^ ((m : ℕ) + 2) * (t - (m : ℝ))) by ring,
    bump_neg, bump_neg, add_comm]

private lemma spikeTerm_nonneg (m : ℕ+) (t : ℝ) : 0 ≤ spikeTerm m t :=
  add_nonneg (bump_nonneg _) (bump_nonneg _)

private lemma eight_le_two_pow_add_two (m : ℕ+) : (8 : ℝ) ≤ 2 ^ ((m : ℕ) + 2) := by
  have hm : 3 ≤ (m : ℕ) + 2 := by have := m.pos; omega
  exact_mod_cast (by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hm :
    (2 ^ 3 : ℕ) ≤ 2 ^ ((m : ℕ) + 2))

private lemma spikeTerm_eq_zero_of_dist {m : ℕ+} {t : ℝ} (ht1 : 1 / 32 ≤ |t - (m : ℝ)|)
    (ht2 : 1 / 32 ≤ |t + (m : ℝ)|) : spikeTerm m t = 0 := by
  have h2 := eight_le_two_pow_add_two m
  rw [spikeTerm,
    bump_eq_zero_of_abs_ge (by rw [abs_mul, abs_of_pos (by positivity)]; nlinarith),
    bump_eq_zero_of_abs_ge (by rw [abs_mul, abs_of_pos (by positivity)]; nlinarith), add_zero]

private lemma spikeTerm_eq_zero_of_abs_lt {m : ℕ+} {t : ℝ} (ht : |t| + 1 ≤ (m : ℝ)) :
    spikeTerm m t = 0 := by
  apply spikeTerm_eq_zero_of_dist
  · have htri := abs_sub_abs_le_abs_sub (m : ℝ) t
    rw [abs_of_pos (by exact_mod_cast m.pos), abs_sub_comm] at htri; linarith
  · have htri := abs_sub_abs_le_abs_sub (m : ℝ) (-t)
    rw [abs_of_pos (by exact_mod_cast m.pos), abs_neg, sub_neg_eq_add, add_comm] at htri; linarith

private lemma spikeTrain_contDiff : ContDiff ℝ (⊤ : ℕ∞) spikeTrain := by
  rw [contDiff_iff_contDiffAt]; intro t₀
  let s : Finset ℕ+ := (Finset.Icc 1 (Nat.ceil (|t₀| + 2) + 1)).attach.map
    ⟨fun k ↦ ⟨k.1, (Finset.mem_Icc.mp k.2).1⟩, fun a b h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hev : (fun t : ℝ ↦ ∑ m ∈ s, spikeTerm m t) =ᶠ[𝓝 t₀] spikeTrain := by
    filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have habs : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
    symm; refine tsum_eq_sum fun m hm ↦ ?_
    apply spikeTerm_eq_zero_of_abs_lt
    by_contra hlt; push Not at hlt; apply hm
    simp only [s, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc]
    refine ⟨m.1, ⟨m.pos, ?_⟩, Subtype.ext rfl⟩
    have hm_lt : (m : ℝ) < ((Nat.ceil (|t₀| + 2) + 1 : ℕ) : ℝ) := by
      have hceil : (|t₀| + 2 : ℝ) ≤ Nat.ceil (|t₀| + 2) := Nat.le_ceil _
      push_cast; linarith
    exact Nat.le_succ_of_le (Nat.le_of_lt_succ (Nat.cast_lt.mp hm_lt))
  exact (ContDiff.sum fun m _ ↦ spikeTerm_contDiff m).contDiffAt.congr_of_eventuallyEq hev.symm

private lemma spikeTrain_neg (t : ℝ) : spikeTrain (-t) = spikeTrain t := by
  simp only [spikeTrain, spikeTerm_neg]

private lemma spikeTrain_eq_zero_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) : spikeTrain t = 0 := by
  rw [spikeTrain, show (fun m : ℕ+ ↦ spikeTerm m t) = fun _ ↦ 0 from funext fun m ↦ by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m.pos
    rw [abs_le] at ht
    exact spikeTerm_eq_zero_of_dist
      (by rw [abs_of_neg (by linarith)]; linarith)
      (by rw [abs_of_pos (by linarith)]; linarith), tsum_zero]

private lemma spikeTrain_pnat (k : ℕ+) : spikeTrain (k : ℝ) = 1 := by
  rw [spikeTrain, tsum_eq_single k (fun m hm ↦ ?_)]
  · simp only [spikeTerm, sub_self, mul_zero, bump_zero]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
    have hpow := eight_le_two_pow_add_two k
    rw [bump_eq_zero_of_abs_ge (s := 2 ^ ((k : ℕ) + 2) * ((k : ℝ) + (k : ℝ)))
      (by rw [abs_of_pos (by positivity)]; nlinarith), add_zero]
  · apply spikeTerm_eq_zero_of_dist
    · have hne : (m : ℤ) ≠ (k : ℤ) := fun h ↦ hm (Subtype.ext (Int.ofNat.inj h))
      have h1 : (1 : ℝ) ≤ |(k : ℝ) - (m : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne.symm)
      linarith
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m.pos
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
      rw [abs_of_pos (by positivity)]; linarith

private lemma spikeTerm_integrable (m : ℕ+) : Integrable (spikeTerm m) := by
  have hpos : (2 : ℝ) ^ ((m : ℕ) + 2) ≠ 0 := by positivity
  exact (bump_integrable.comp_mul_left' hpos).comp_sub_right (m : ℝ) |>.add
    ((bump_integrable.comp_mul_left' hpos).comp_add_right (m : ℝ))

private lemma spikeTerm_integral (m : ℕ+) :
    (∫ t : ℝ, spikeTerm m t) = (1 / 2 : ℝ) ^ ((m : ℕ) + 1) * ∫ s : ℝ, bump s := by
  have hpos : (2 : ℝ) ^ ((m : ℕ) + 2) ≠ 0 := by positivity
  have h1 : (∫ t : ℝ, bump (2 ^ ((m : ℕ) + 2) * (t - (m : ℝ)))) =
      (2 ^ ((m : ℕ) + 2))⁻¹ * ∫ s : ℝ, bump s := by
    rw [integral_sub_right_eq_self (fun u ↦ bump (2 ^ ((m : ℕ) + 2) * u)) (m : ℝ),
      Measure.integral_comp_mul_left bump ((2 : ℝ) ^ ((m : ℕ) + 2)), abs_of_pos (by positivity),
      smul_eq_mul]
  have h2 : (∫ t : ℝ, bump (2 ^ ((m : ℕ) + 2) * (t + (m : ℝ)))) =
      ∫ t : ℝ, bump (2 ^ ((m : ℕ) + 2) * (t - (m : ℝ))) := by
    rw [← integral_neg_eq_self (fun t : ℝ ↦ bump (2 ^ ((m : ℕ) + 2) * (t + (m : ℝ))))]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
    rw [show 2 ^ ((m : ℕ) + 2) * (-t + (m : ℝ)) = -(2 ^ ((m : ℕ) + 2) * (t - (m : ℝ))) by ring,
      bump_neg]
  simp only [spikeTerm]
  rw [integral_add ((bump_integrable.comp_mul_left' hpos).comp_sub_right (m : ℝ))
    ((bump_integrable.comp_mul_left' hpos).comp_add_right (m : ℝ)), h2, h1]
  have hpow_eq : (2 ^ ((m : ℕ) + 2))⁻¹ + (2 ^ ((m : ℕ) + 2))⁻¹ = (1 / 2 : ℝ) ^ ((m : ℕ) + 1) := by
    rw [← two_mul, pow_add]; simp only [one_div, inv_pow]; ring
  rw [← add_mul, hpow_eq]

private lemma summable_half_pow_pnat : Summable (fun m : ℕ+ ↦ (1 / 2 : ℝ) ^ ((m : ℕ) + 1)) := by
  have hs : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective (fun a b h ↦ by omega)
  rw [show (fun m : ℕ+ ↦ (1 / 2 : ℝ) ^ ((m : ℕ) + 1)) =
      (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) ∘ Equiv.pnatEquivNat from funext fun m ↦ by
    simp [Equiv.pnatEquivNat]]
  exact hs.comp_injective Equiv.pnatEquivNat.injective

private lemma spikeTrain_integrable : Integrable spikeTrain := by
  have hne_top : (∑' m : ℕ+, ∫⁻ t : ℝ, ‖spikeTerm m t‖ₑ) ≠ ⊤ := by
    have heq : ∀ m : ℕ+, (∫⁻ t : ℝ, ‖spikeTerm m t‖ₑ) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ ((m : ℕ) + 1) * ∫ s : ℝ, bump s) := fun m ↦ by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (spikeTerm_integrable m)]
      simp_rw [Real.norm_of_nonneg (spikeTerm_nonneg m _)]; rw [spikeTerm_integral m]
    rw [tsum_congr heq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ mul_nonneg (by positivity) (integral_nonneg bump_nonneg))
      (summable_half_pow_pnat.mul_right _)]
    exact ENNReal.ofReal_ne_top
  refine ⟨spikeTrain_contDiff.continuous.aestronglyMeasurable,
    (lintegral_mono fun t ↦ eNorm_tsum_le_tsum_eNorm).trans_lt ?_⟩
  rw [lintegral_tsum fun m ↦ (spikeTerm_integrable m).1.eNorm]; exact lt_top_iff_ne_top.mpr hne_top

private lemma spikeTrain_fourier_one_pos :
    0 < ∫ t : ℝ, spikeTrain t * Real.cos (2 * Real.pi * t) := by
  have hcos_meas : AEStronglyMeasurable (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) volume :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hterm_int : ∀ m : ℕ+, Integrable (fun t : ℝ ↦ spikeTerm m t * Real.cos (2 * Real.pi * t)) :=
    fun m ↦ (spikeTerm_integrable m).mul_bdd hcos_meas (ae_of_all _ fun _ ↦ Real.abs_cos_le_one _)
  have hsum_norm :
      Summable (fun m : ℕ+ ↦ ∫ t : ℝ, ‖spikeTerm m t * Real.cos (2 * Real.pi * t)‖) := by
    refine Summable.of_nonneg_of_le
      (g := fun m : ℕ+ ↦ ∫ t : ℝ, ‖spikeTerm m t * Real.cos (2 * Real.pi * t)‖)
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_half_pow_pnat.mul_right (∫ s : ℝ, bump s))
    rw [← spikeTerm_integral m]
    refine integral_mono (hterm_int m).norm (spikeTerm_integrable m) fun t ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (spikeTerm_nonneg m t), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (spikeTerm_nonneg m t) (Real.abs_cos_le_one _)
  have hint_eq : (∫ t : ℝ, spikeTrain t * Real.cos (2 * Real.pi * t)) =
      ∑' m : ℕ+, ∫ t : ℝ, spikeTerm m t * Real.cos (2 * Real.pi * t) := by
    rw [show (fun t : ℝ ↦ spikeTrain t * Real.cos (2 * Real.pi * t)) =
        fun t : ℝ ↦ ∑' m : ℕ+, spikeTerm m t * Real.cos (2 * Real.pi * t) from
      funext fun t ↦ by rw [spikeTrain, tsum_mul_right]]
    exact (integral_tsum_of_summable_integral_norm hterm_int hsum_norm).symm
  have hterm_pos : ∀ m : ℕ+, 0 < ∫ t : ℝ, spikeTerm m t * Real.cos (2 * Real.pi * t) := by
    intro m; have hpos : (2 : ℝ) ^ ((m : ℕ) + 2) ≠ 0 := by positivity
    have h1 : (∫ t : ℝ, bump (2 ^ ((m : ℕ) + 2) * (t - (m : ℝ))) * Real.cos (2 * Real.pi * t)) =
        ∫ s : ℝ, bump (2 ^ ((m : ℕ) + 2) * s) * Real.cos (2 * Real.pi * s) := by
      rw [← integral_add_right_eq_self
        (fun t : ℝ ↦ bump (2 ^ ((m : ℕ) + 2) * (t - (m : ℝ))) * Real.cos (2 * Real.pi * t))
        (m : ℝ)]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_); dsimp only
      rw [add_sub_cancel_right,
        show 2 * Real.pi * (s + (m : ℝ)) = 2 * Real.pi * s + (m : ℕ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi]
    have h2 : (∫ t : ℝ, bump (2 ^ ((m : ℕ) + 2) * (t + (m : ℝ))) * Real.cos (2 * Real.pi * t)) =
        ∫ t : ℝ, bump (2 ^ ((m : ℕ) + 2) * (t - (m : ℝ))) * Real.cos (2 * Real.pi * t) := by
      rw [← integral_neg_eq_self
        (fun t : ℝ ↦ bump (2 ^ ((m : ℕ) + 2) * (t + (m : ℝ))) * Real.cos (2 * Real.pi * t))]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
      rw [show 2 ^ ((m : ℕ) + 2) * (-t + (m : ℝ)) = -(2 ^ ((m : ℕ) + 2) * (t - (m : ℝ))) by ring,
        bump_neg, mul_neg, Real.cos_neg]
    have hnonneg_s : ∀ s : ℝ, 0 ≤ bump (2 ^ ((m : ℕ) + 2) * s) * Real.cos (2 * Real.pi * s) := by
      intro s
      by_cases hs : 1 / 4 ≤ |2 ^ ((m : ℕ) + 2) * s|
      · simp [bump_eq_zero_of_abs_ge hs]
      · rw [not_le, abs_mul, abs_of_pos (by positivity)] at hs
        have h2pow := eight_le_two_pow_add_two m; have habs_s : |s| < 1 / 32 := by nlinarith
        refine mul_nonneg (bump_nonneg _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp (by
          rw [abs_mul, abs_of_pos (by positivity)]; nlinarith [Real.pi_pos]))).le
    have hs_pos : 0 < ∫ s : ℝ, bump (2 ^ ((m : ℕ) + 2) * s) * Real.cos (2 * Real.pi * s) :=
      integral_pos_of_integrable_nonneg_ne_zero
        ((bump_contDiff.continuous.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
        ((bump_integrable.comp_mul_left' hpos).mul_bdd hcos_meas
          (ae_of_all _ fun _ ↦ Real.abs_cos_le_one _))
        hnonneg_s (x := (0 : ℝ)) (by simp [bump_zero])
    simp_rw [spikeTerm, add_mul]
    rw [integral_add
      ((bump_integrable.comp_mul_left' hpos).comp_sub_right (m : ℝ) |>.mul_bdd hcos_meas
        (ae_of_all _ fun _ ↦ Real.abs_cos_le_one _))
      ((bump_integrable.comp_mul_left' hpos).comp_add_right (m : ℝ) |>.mul_bdd hcos_meas
        (ae_of_all _ fun _ ↦ Real.abs_cos_le_one _)), h2, h1]
    linarith
  have hsum_int : Summable (fun m : ℕ+ ↦ ∫ t : ℝ, spikeTerm m t * Real.cos (2 * Real.pi * t)) :=
    Summable.of_norm_bounded hsum_norm fun m ↦ norm_integral_le_integral_norm _
  rw [hint_eq]; exact hsum_int.tsum_pos (fun m ↦ (hterm_pos m).le) 1 (hterm_pos 1)

private lemma counterexample_spike_eq_on {m : ℕ+} {a b : ℝ} (ha : (m : ℝ) - 1 / 2 ≤ a)
    (hb : b ≤ (m : ℝ) + 1 / 2) {t : ℝ} (ht : t ∈ Set.Ioc a b) :
    spikeTrain t = bump (2 ^ ((m : ℕ) + 2) * (t - (m : ℝ))) ∧ innerBump t = 0 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m.pos
  refine ⟨?_, innerBump_eq_zero_of_abs_ge
    (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1])⟩
  rw [spikeTrain, tsum_eq_single m (fun k hk ↦ ?_)]
  · simp only [spikeTerm]
    have hpow := eight_le_two_pow_add_two m
    have ht_pos : 0 < t + (m : ℝ) := by linarith [ht.1]
    rw [bump_eq_zero_of_abs_ge (s := 2 ^ ((m : ℕ) + 2) * (t + (m : ℝ)))
      (by rw [abs_of_pos (by positivity)]; nlinarith [ht.1]), add_zero]
  · apply spikeTerm_eq_zero_of_dist
    · have hne : (k : ℤ) ≠ (m : ℤ) := fun h ↦ hk (Subtype.ext (Int.ofNat.inj h))
      rcases lt_or_gt_of_ne hne with hkm | hmk
      · have hkm1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hkm
        rw [abs_of_pos (by linarith [ht.1, ha])]; linarith [ht.1, ha]
      · have hmk1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hmk
        rw [abs_of_neg (by linarith [ht.2, hb])]; linarith [ht.2, hb]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
      rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]

private lemma counterexample_half_rem_norm_ge (m : ℕ+) (c : ℝ) {a b : ℝ} (hab : a ≤ b)
    (ha : (m : ℝ) - 1 / 2 ≤ a) (hb : b ≤ (m : ℝ) + 1 / 2)
    (hker_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b →
      Real.sin ((2 * ((1 : ℕ) : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) =
        dirichletKernelSum 1 t)
    (hker_int : ∫ t in a..b, dirichletKernelSum 1 t = 1 / 2) :
    5 / 16 ≤ ‖∫ t in a..b, (((spikeTrain t - c * innerBump t : ℝ) : ℂ) - 1) *
      ((Real.sin ((2 * ((1 : ℕ) : ℝ) + 1) * Real.pi * t) /
        Real.sin (Real.pi * t) : ℝ) : ℂ)‖ := by
  have hbump_cont : Continuous (fun t : ℝ ↦ bump (2 ^ ((m : ℕ) + 2) * (t - (m : ℝ)))) :=
    bump_contDiff.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))
  set J : ℝ := ∫ t in a..b, bump (2 ^ ((m : ℕ) + 2) * (t - (m : ℝ))) * dirichletKernelSum 1 t
  have hm_int : (∫ t in a..b, (((spikeTrain t - c * innerBump t : ℝ) : ℂ) - 1) *
      ((Real.sin ((2 * ((1 : ℕ) : ℝ) + 1) * Real.pi * t) /
        Real.sin (Real.pi * t) : ℝ) : ℂ)) = ((J - 1 / 2 : ℝ) : ℂ) := by
    let φ : ℝ → ℝ := fun t ↦
      bump (2 ^ ((m : ℕ) + 2) * (t - (m : ℝ))) * dirichletKernelSum 1 t - dirichletKernelSum 1 t
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b →
        (((spikeTrain t - c * innerBump t : ℝ) : ℂ) - 1) *
          ((Real.sin ((2 * ((1 : ℕ) : ℝ) + 1) * Real.pi * t) /
            Real.sin (Real.pi * t) : ℝ) : ℂ) = ((φ t : ℝ) : ℂ) := by
      filter_upwards [hker_ae] with t ht_ae ht_mem
      obtain ⟨hspike, hib⟩ := counterexample_spike_eq_on ha hb
        (by rwa [Set.uIoc_of_le hab] at ht_mem)
      dsimp only [φ]; rw [ht_ae ht_mem, hspike, hib]; push_cast; ring
    have hint1 : IntervalIntegrable
        (fun t : ℝ ↦ bump (2 ^ ((m : ℕ) + 2) * (t - (m : ℝ))) * dirichletKernelSum 1 t)
        volume a b :=
      (hbump_cont.mul (continuous_dirichletKernelSum 1)).intervalIntegrable (μ := volume) a b
    have hint2 : IntervalIntegrable (dirichletKernelSum 1) volume a b :=
      (continuous_dirichletKernelSum 1).intervalIntegrable (μ := volume) a b
    have hsub_eq := (Complex.ofRealCLM.intervalIntegral_comp_comm (hint1.sub hint2)).symm
    change _ = Complex.ofRealCLM (J - 1 / 2)
    rw [intervalIntegral.integral_congr_ae hae]
    change (∫ t in a..b, Complex.ofRealCLM
        (bump (2 ^ ((m : ℕ) + 2) * (t - (m : ℝ))) * dirichletKernelSum 1 t -
          dirichletKernelSum 1 t)) = Complex.ofRealCLM (J - 1 / 2)
    rw [← hsub_eq, intervalIntegral.integral_sub hint1 hint2, hker_int]
  rw [hm_int, Complex.norm_real, Real.norm_eq_abs]
  have hpos : (2 : ℝ) ^ ((m : ℕ) + 2) ≠ 0 := by positivity
  have hinv : (2 ^ ((m : ℕ) + 2))⁻¹ ≤ (1 / 8 : ℝ) := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (eight_le_two_pow_add_two m)
  have hbound : |J| ≤ 3 / 16 := by
    calc |J| ≤ ∫ t in a..b, |bump (2 ^ ((m : ℕ) + 2) * (t - (m : ℝ))) * dirichletKernelSum 1 t| :=
        intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ t in a..b, 3 * bump (2 ^ ((m : ℕ) + 2) * (t - (m : ℝ))) := by
        refine intervalIntegral.integral_mono_on hab
          ((hbump_cont.mul (continuous_dirichletKernelSum 1)).abs.intervalIntegrable a b)
          ((continuous_const.mul hbump_cont).intervalIntegrable a b) fun t _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (bump_nonneg _), mul_comm]
        have hker_le := abs_dirichletKernelSum_le 1 t; simp only [Nat.cast_one] at hker_le
        exact mul_le_mul_of_nonneg_right (by linarith) (bump_nonneg _)
      _ = 3 * ∫ t in a..b, bump (2 ^ ((m : ℕ) + 2) * (t - (m : ℝ))) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ 3 * ∫ t : ℝ, bump (2 ^ ((m : ℕ) + 2) * (t - (m : ℝ))) := mul_le_mul_of_nonneg_left
        (by rw [intervalIntegral.integral_of_le hab]
            exact setIntegral_le_integral
              ((bump_integrable.comp_mul_left' hpos).comp_sub_right (m : ℝ))
              (ae_of_all _ fun _ ↦ bump_nonneg _)) (by norm_num)
      _ = 3 * ((2 ^ ((m : ℕ) + 2))⁻¹ * ∫ s : ℝ, bump s) := by
        rw [integral_sub_right_eq_self (fun u ↦ bump (2 ^ ((m : ℕ) + 2) * u)) (m : ℝ),
          Measure.integral_comp_mul_left bump ((2 : ℝ) ^ ((m : ℕ) + 2)),
          abs_of_pos (by positivity), smul_eq_mul]
      _ ≤ 3 * ((1 / 8 : ℝ) * (1 / 2)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hinv bump_integral_le_half (integral_nonneg bump_nonneg) (by norm_num))
        (by norm_num)
      _ = 3 / 16 := by norm_num
  have htri : 1 / 2 - |J| ≤ |J - 1 / 2| := by
    simpa [abs_sub_comm, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
      abs_sub_abs_le_abs_sub (1 / 2 : ℝ) J
  linarith

private lemma not_summable_of_norm_ge_five_sixteenths {u : ℕ+ → ℂ}
    (hu : ∀ m : ℕ+, 5 / 16 ≤ ‖u m‖) : ¬ Summable u := by
  intro hsum
  have htend := (Equiv.pnatEquivNat.symm.summable_iff.mpr hsum).tendsto_atTop_zero
  rw [NormedAddCommGroup.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (5 / 16) (by norm_num)
  have hspec := hN N le_rfl; rw [Function.comp_apply, sub_zero] at hspec
  linarith [hu (Equiv.pnatEquivNat.symm N)]

/-- Compiling smooth counterexample to the literal unguarded statement of Lemma 3.1: there
exists `f : ℝ → ℂ` with `ContDiff ℝ (⊤ : ℕ∞) f`, `Integrable f`,
`∀ t, f (-t) = f t`, `f 0 = 0`, and `(∫ t, f t) = 0`, such that `¬ Summable (fun m : ℕ+ ↦ f m)`
and the identity fails at `x = 1`, `l = 1`. -/
theorem lem3_1_counterexample :
    ∃ f : ℝ → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      Integrable f ∧
      (∀ t : ℝ, f (-t) = f t) ∧
      f 0 = 0 ∧
      (∫ t : ℝ, f t) = 0 ∧
      ¬ Summable (fun m : ℕ+ ↦ f (m : ℝ)) ∧
      ((1 : ℝ) : ℂ)⁻¹ * (∑ m ∈ Finset.Icc (1 : ℕ) 1,
        ∫ u : ℝ, f u *
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * ((m : ℝ) / (1 : ℝ) : ℂ))) ≠
        (∑' m : ℕ+, f ((m : ℝ) * (1 : ℝ))) +
          (∫ t in (0 : ℝ)..(1 / 2 : ℝ), f ((1 : ℝ) * t) *
            ((Real.sin ((2 * ((1 : ℕ) : ℝ) + 1) * Real.pi * t) /
              Real.sin (Real.pi * t) : ℝ) : ℂ)) +
          dirichletRemainder f 1 1 := by
  have hinner_pos : 0 < ∫ t : ℝ, innerBump t :=
    integral_pos_of_integrable_nonneg_ne_zero innerBump_contDiff.continuous innerBump_integrable
      (fun _ ↦ add_nonneg (bump_nonneg _) (bump_nonneg _)) (x := (1 / 4 : ℝ))
      (by simp only [innerBump, sub_self, mul_zero, bump_zero]
          linarith [bump_nonneg (8 * ((1 / 4 : ℝ) + 1 / 4))])
  have hsp1 : spikeTrain (1 : ℝ) = 1 := by simpa using spikeTrain_pnat 1
  have hspike_pos : 0 < ∫ t : ℝ, spikeTrain t :=
    integral_pos_of_integrable_nonneg_ne_zero spikeTrain_contDiff.continuous spikeTrain_integrable
      (fun t ↦ tsum_nonneg fun m ↦ spikeTerm_nonneg m t) (x := (1 : ℝ))
      (by rw [hsp1]; exact one_ne_zero)
  let c : ℝ := (∫ t : ℝ, spikeTrain t) / (∫ t : ℝ, innerBump t)
  have hc_pos : 0 < c := div_pos hspike_pos hinner_pos
  let g : ℝ → ℝ := fun t ↦ spikeTrain t - c * innerBump t
  let f : ℝ → ℂ := fun t ↦ (g t : ℂ)
  have hfm : ∀ m : ℕ+, f (m : ℝ) = 1 := fun m ↦ by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m.pos
    simp [f, g, spikeTrain_pnat m, innerBump_eq_zero_of_abs_ge
      (by rw [abs_of_pos (by linarith)]; linarith : 3 / 8 ≤ |(m : ℝ)|)]
  refine ⟨f, Complex.ofRealCLM.contDiff.comp (spikeTrain_contDiff.sub
      (contDiff_const.mul innerBump_contDiff)),
    (spikeTrain_integrable.sub (innerBump_integrable.const_mul c)).ofReal,
    fun t ↦ by simp [f, g, spikeTrain_neg, innerBump_neg],
    by simp [f, g, spikeTrain_eq_zero_of_abs_le_half (by norm_num : |(0 : ℝ)| ≤ 1 / 2),
      innerBump_zero], ?_, ?_, ?_⟩
  · have hg_int : (∫ t : ℝ, g t) = 0 := by
      rw [integral_sub spikeTrain_integrable (innerBump_integrable.const_mul c),
        integral_const_mul, div_mul_cancel₀ _ hinner_pos.ne', sub_self]
    have hcast := (Complex.ofRealCLM.integral_comp_comm
      (spikeTrain_integrable.sub (innerBump_integrable.const_mul c))).symm
    change (∫ t : ℝ, Complex.ofRealCLM (g t)) = 0
    rw [show (fun t : ℝ ↦ Complex.ofRealCLM (g t)) = fun x : ℝ ↦
      Complex.ofRealCLM ((spikeTrain - fun t ↦ c * innerBump t) x) from rfl, ← hcast]
    exact congrArg Complex.ofRealCLM hg_int |>.trans (map_zero _)
  · simp_rw [hfm]; exact not_summable_of_norm_ge_five_sixteenths (fun _ ↦ by norm_num)
  · have hnot_sum : ¬ Summable (fun m : ℕ+ ↦ f ((m : ℝ) * (1 : ℝ))) := by
      simp_rw [mul_one, hfm]; exact not_summable_of_norm_ge_five_sixteenths (fun _ ↦ by norm_num)
    have hrem_pos : (∑' m : ℕ+, ∫ t in (m : ℝ)..((m : ℝ) + 1 / 2),
        (f (t * 1) - f ((m : ℝ) * 1)) *
          ((Real.sin ((2 * ((1 : ℕ) : ℝ) + 1) * Real.pi * t) /
            Real.sin (Real.pi * t) : ℝ) : ℂ)) = 0 := by
      refine tsum_eq_zero_of_not_summable (not_summable_of_norm_ge_five_sixteenths fun m ↦ ?_)
      simp_rw [mul_one, hfm m]
      refine counterexample_half_rem_norm_ge m c (by linarith) (by linarith) le_rfl
        (ae_of_all volume fun t ht ↦ ?_) (integral_dirichletKernelSum_nat_add_half 1 m)
      rw [Set.uIoc_of_le (by linarith)] at ht
      exact dirichletKernel_eq_of_mem_Ioo_int 1 (m : ℤ)
        (by push_cast; exact ht.1) (by push_cast; linarith [ht.2])
    have hrem_neg : (∑' m : ℕ+, ∫ t in ((m : ℝ) - 1 / 2)..(m : ℝ),
        (f (t * 1) - f ((m : ℝ) * 1)) *
          ((Real.sin ((2 * ((1 : ℕ) : ℝ) + 1) * Real.pi * t) /
            Real.sin (Real.pi * t) : ℝ) : ℂ)) = 0 := by
      refine tsum_eq_zero_of_not_summable (not_summable_of_norm_ge_five_sixteenths fun m ↦ ?_)
      simp_rw [mul_one, hfm m]
      refine counterexample_half_rem_norm_ge m c (by linarith) le_rfl (by linarith) (by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (m : ℝ))] with t ht_ne ht
        rw [Set.uIoc_of_le (by linarith)] at ht
        have ht_lt : t < (m : ℝ) := lt_of_le_of_ne ht.2 ht_ne
        exact dirichletKernel_eq_of_mem_Ioo_int 1 ((m : ℤ) - 1)
          (by push_cast; linarith [ht.1]) (by push_cast; linarith))
        (integral_dirichletKernelSum_nat_sub_half 1 m)
    have hrem_zero : dirichletRemainder f 1 1 = 0 := by
      rw [dirichletRemainder, hrem_pos, hrem_neg, add_zero]
    have hcos_meas : AEStronglyMeasurable (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) volume :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    have hLHS_re : 0 < (((1 : ℝ) : ℂ)⁻¹ * (∑ m ∈ Finset.Icc (1 : ℕ) 1,
        ∫ u : ℝ, f u *
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * ((m : ℝ) / (1 : ℝ) : ℂ)))).re := by
      simp only [Complex.ofReal_one, inv_one, one_mul, Finset.Icc_self, Finset.sum_singleton,
        Nat.cast_one, div_one, mul_one]
      have hint_exp : Integrable (fun u : ℝ ↦
          f u * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))) :=
        (spikeTrain_integrable.sub (innerBump_integrable.const_mul c)).ofReal.mul_bdd
          ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun u ↦ by
            rw [show 2 * Real.pi * Complex.I * (u : ℂ) =
                ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I])
      change 0 < Complex.reCLM (∫ u : ℝ, f u * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)))
      rw [← Complex.reCLM.integral_comp_comm hint_exp]
      have hre_fun : (fun u : ℝ ↦ Complex.reCLM
          (f u * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)))) =
          fun u : ℝ ↦ spikeTrain u * Real.cos (2 * Real.pi * u) -
            c * (innerBump u * Real.cos (2 * Real.pi * u)) := by
        ext u
        rw [show 2 * Real.pi * Complex.I * (u : ℂ) =
            ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I]
        simp only [f, g, Complex.reCLM_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero]
        ring
      rw [hre_fun, integral_sub
        (spikeTrain_integrable.mul_bdd hcos_meas (ae_of_all _ fun _ ↦ Real.abs_cos_le_one _))
        ((innerBump_integrable.mul_bdd hcos_meas
          (ae_of_all _ fun _ ↦ Real.abs_cos_le_one _)).const_mul c),
        integral_const_mul, innerBump_fourier_one, mul_zero, sub_zero]
      exact spikeTrain_fourier_one_pos
    have hRHS_re : ((∑' m : ℕ+, f ((m : ℝ) * (1 : ℝ))) +
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ), f ((1 : ℝ) * t) *
          ((Real.sin ((2 * ((1 : ℕ) : ℝ) + 1) * Real.pi * t) /
            Real.sin (Real.pi * t) : ℝ) : ℂ)) + dirichletRemainder f 1 1).re < 0 := by
      rw [tsum_eq_zero_of_not_summable hnot_sum, hrem_zero, zero_add, add_zero]
      have hf_cont : Continuous (fun t : ℝ ↦ f ((1 : ℝ) * t)) :=
        Complex.continuous_ofReal.comp ((spikeTrain_contDiff.continuous.sub
          (continuous_const.mul innerBump_contDiff.continuous)).comp (continuous_const_mul 1))
      have hint_mid : IntervalIntegrable (fun t : ℝ ↦ f ((1 : ℝ) * t) * ((Real.sin
          ((2 * ((1 : ℕ) : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ))
          volume 0 (1 / 2) := by
        refine ((hf_cont.mul (Complex.continuous_ofReal.comp
          (continuous_dirichletKernelSum 1))).intervalIntegrable (μ := volume) 0 (1 / 2)).congr_ae
            (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_)
        rw [Set.uIoc_of_le (by norm_num)] at ht
        simp only [one_mul, Pi.mul_apply, Function.comp_apply, dirichletKernel_eq_of_mem_Ioo_int
          1 0 (by simpa using ht.1) (by push_cast; linarith [ht.2])]
      change Complex.reCLM (∫ t in (0 : ℝ)..(1 / 2 : ℝ), f ((1 : ℝ) * t) * ((Real.sin
          ((2 * ((1 : ℕ) : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)) < 0
      rw [← Complex.reCLM.intervalIntegral_comp_comm hint_mid]
      have hre_mid : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), Complex.reCLM (f ((1 : ℝ) * t) * ((Real.sin
          ((2 * ((1 : ℕ) : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ))) =
          -c * ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
            innerBump t * (Real.sin (3 * Real.pi * t) / Real.sin (Real.pi * t)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae (ae_of_all volume fun t ht ↦ ?_)
        rw [Set.uIoc_of_le (by norm_num)] at ht
        rw [one_mul]; dsimp only [f, g]
        rw [spikeTrain_eq_zero_of_abs_le_half (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩), zero_sub,
          ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re,
          show (2 * ((1 : ℕ) : ℝ) + 1) = 3 by norm_num]; ring
      rw [hre_mid]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc_pos) innerBump_dirichlet_pos
    intro heq; rw [heq] at hLHS_re; linarith

end Papers.arxiv_2404_11902
