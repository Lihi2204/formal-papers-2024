module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, "A stochastic first-order method
   with multi-extrapolated momentum for highly smooth unconstrained optimization",
   arXiv:2412.14488, https://arxiv.org/abs/2412.14488. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Lagrange

/-!
# Analytical, Interpolation, and Vandermonde Estimates for Multi-Extrapolated Momentum

This module formalizes the deterministic analytical, polynomial interpolation, and Vandermonde
linear-system estimates used in the convergence rate analysis of multi-extrapolated momentum
(`arXiv:2412.14488`, Sections 3 and 5):

- Convex midpoint integral upper bound (`sum_Icc_le_integral_of_convexOn`) and power-series bounds
  (`sum_Icc_inv_le`, `sum_Icc_rpow_neg_le`).
- Asymptotic logarithmic complexity inversion lemma (`rpow_neg_mul_log_le`).
- Lagrange polynomial interpolation uniqueness and explicit formula
  (`existsUnique_eval_eq_of_injOn`, `eval_eq_lagrange_sum`).
- Explicit solution, alternating-sign property, and sum identity for the Vandermonde
  extrapolation-weight linear system (`vandermondeWeight`, `vandermondeWeight_spec`,
  `vandermondeWeight_unique`, `vandermondeWeight_sign`, `sum_vandermondeWeight_eq`,
  `sum_vandermondeWeight_eq_one_sub_prod`).

## Main declarations

- `Papers.«arxiv-2412.14488».sum_Icc_le_integral_of_convexOn`
- `Papers.«arxiv-2412.14488».sum_Icc_inv_le`
- `Papers.«arxiv-2412.14488».sum_Icc_rpow_neg_le`
- `Papers.«arxiv-2412.14488».sum_Icc_rpow_neg_le_of_one_lt`
- `Papers.«arxiv-2412.14488».rpow_neg_mul_log_le`
- `Papers.«arxiv-2412.14488».existsUnique_eval_eq_of_injOn`
- `Papers.«arxiv-2412.14488».eval_eq_lagrange_sum`
- `Papers.«arxiv-2412.14488».vandermondeWeight`
- `Papers.«arxiv-2412.14488».vandermondeWeight_spec`
- `Papers.«arxiv-2412.14488».vandermondeWeight_unique`
- `Papers.«arxiv-2412.14488».vandermondeWeight_sign`
- `Papers.«arxiv-2412.14488».sum_vandermondeWeight_eq`
- `Papers.«arxiv-2412.14488».sum_vandermondeWeight_eq_one_sub_prod`

## Source correspondence

- `\label{lem:series}` (`\label{upbd:series-ka}`): `sum_Icc_le_integral_of_convexOn`,
  `sum_Icc_inv_le`, `sum_Icc_rpow_neg_le`, `sum_Icc_rpow_neg_le_of_one_lt`.
- `\label{lem:rate-complexity}`: `rpow_neg_mul_log_le`.
- `\label{lem:lag-inter}`: `existsUnique_eval_eq_of_injOn`, `eval_eq_lagrange_sum`.
- `\label{lem:p-sol}` (`\label{theta-kt-explicit}`, `\label{sum-q-theta}`):
  `vandermondeWeight`, `vandermondeWeight_spec`, `vandermondeWeight_unique`,
  `vandermondeWeight_sign`, `sum_vandermondeWeight_eq`,
  `sum_vandermondeWeight_eq_one_sub_prod`.
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial Set Topology
open scoped BigOperators

namespace Papers.arxiv_2412_14488

/-! ### Section 1: Convex Midpoint Integral Bound and Power-Sum Estimates -/

section SeriesBounds

private lemma convexOn_intervalIntegrable_clean {ζ : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hconv : ConvexOn ℝ (Set.Icc c d) ζ) :
    IntervalIntegrable ζ volume c d := by
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · exact IntervalIntegrable.refl
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
  have hcont : ContinuousOn ζ (Set.Ioo c d) := by
    have h := hconv.continuousOn_interior
    rwa [interior_Icc] at h
  have haes : AEStronglyMeasurable ζ (volume.restrict (Set.Ioc c d)) := by
    have haes_oo : AEStronglyMeasurable ζ (volume.restrict (Set.Ioo c d)) :=
      hcont.aestronglyMeasurable measurableSet_Ioo
    have hrest : volume.restrict (Set.Ioc c d) = volume.restrict (Set.Ioo c d) :=
      (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm
    rwa [hrest]
  let m : ℝ := (c + d) / 2
  let M : ℝ := max (ζ c) (ζ d)
  let B : ℝ := max (|M|) (|2 * ζ m - M|)
  refine ⟨haes, ?_⟩
  refine HasFiniteIntegral.of_bounded (C := B) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx_mem : x ∈ Set.Icc c d := Set.Ioc_subset_Icc_self hx
  have h_upper : ζ x ≤ M := by
    let t : ℝ := (x - c) / (d - c)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx_mem.1) (sub_pos.mpr hlt).le
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hx_mem.2 c)
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hcomb : (1 - t) • c + t • d = x := by
      simp only [smul_eq_mul, t]
      field_simp [(sub_pos.mpr hlt).ne']
      ring
    have hcv := hconv.2 (left_mem_Icc.mpr hcd) (right_mem_Icc.mpr hcd) h1t ht0 (by ring)
    rw [hcomb] at hcv
    simp only [smul_eq_mul] at hcv
    have hle : (1 - t) * ζ c + t * ζ d ≤ (1 - t) * M + t * M :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1t)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
    linarith
  have h_lower : 2 * ζ m - M ≤ ζ x := by
    let y : ℝ := 2 * m - x
    have hy_eq : y = c + d - x := by simp only [y, m]; ring
    have hy_mem : y ∈ Set.Icc c d := ⟨by linarith [hx_mem.2], by linarith [hx_mem.1]⟩
    have hy_upper : ζ y ≤ M := by
      let t : ℝ := (y - c) / (d - c)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy_mem.1) (sub_pos.mpr hlt).le
      have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hy_mem.2 c)
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have hcomb : (1 - t) • c + t • d = y := by
        simp only [smul_eq_mul, t]
        field_simp [(sub_pos.mpr hlt).ne']
        ring
      have hcv := hconv.2 (left_mem_Icc.mpr hcd) (right_mem_Icc.mpr hcd) h1t ht0 (by ring)
      rw [hcomb] at hcv
      simp only [smul_eq_mul] at hcv
      have hle : (1 - t) * ζ c + t * ζ d ≤ (1 - t) * M + t * M :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1t)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
      linarith
    have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = m := by
      simp only [smul_eq_mul, y]; ring
    have hcv := hconv.2 hx_mem hy_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid] at hcv
    simp only [smul_eq_mul] at hcv
    linarith
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hB : |2 * ζ m - M| ≤ B := le_max_right _ _
    linarith [(abs_le.mp hB).1, h_lower]
  · have hB : |M| ≤ B := le_max_left _ _
    linarith [(abs_le.mp hB).2, h_upper]

private lemma intervalIntegral_adjacent_sum {ζ : ℝ → ℝ} {a : ℤ} :
    ∀ n : ℕ, ∀ b : ℤ, a ≤ b → a + (n : ℤ) = b →
      IntervalIntegrable ζ volume ((a : ℝ) - 1 / 2) ((b : ℝ) + 1 / 2) →
      ∑ k ∈ Finset.Icc a b, ∫ τ in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), ζ τ =
        ∫ τ in ((a : ℝ) - 1 / 2)..((b : ℝ) + 1 / 2), ζ τ
  | 0, b, _, hn, _ => by
    have heq : a = b := by omega
    subst heq
    simp
  | n + 1, b, hab, hn, hint_all => by
    have hab' : a ≤ b - 1 := by omega
    have hIcc : Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hle_b1 : (a : ℝ) - 1 / 2 ≤ ((b - 1 : ℤ) : ℝ) + 1 / 2 := by
      have : (a : ℝ) ≤ ((b - 1 : ℤ) : ℝ) := by exact_mod_cast hab'
      linarith
    have hle_b : (a : ℝ) - 1 / 2 ≤ (b : ℝ) + 1 / 2 := by
      have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      linarith
    have h1 : IntervalIntegrable ζ volume ((a : ℝ) - 1 / 2) (((b - 1 : ℤ) : ℝ) + 1 / 2) :=
      hint_all.mono_set (by
        rw [Set.uIcc_of_le hle_b1, Set.uIcc_of_le hle_b]
        push_cast
        exact Set.Icc_subset_Icc le_rfl (by linarith))
    have h2 : IntervalIntegrable ζ volume (((b - 1 : ℤ) : ℝ) + 1 / 2) ((b : ℝ) + 1 / 2) :=
      hint_all.mono_set (by
        have hle1 : ((b - 1 : ℤ) : ℝ) + 1 / 2 ≤ (b : ℝ) + 1 / 2 := by push_cast; linarith
        rw [Set.uIcc_of_le hle1, Set.uIcc_of_le hle_b]
        exact Set.Icc_subset_Icc (by linarith) le_rfl)
    have ih := intervalIntegral_adjacent_sum n (b - 1) hab' (by omega) h1
    rw [hIcc, Finset.sum_insert (by simp), ih]
    have hb_eq : ((b : ℝ) - 1 / 2) = (((b - 1 : ℤ) : ℝ) + 1 / 2) := by push_cast; ring
    rw [hb_eq, add_comm (∫ τ in (((b - 1 : ℤ) : ℝ) + 1 / 2)..((b : ℝ) + 1 / 2), ζ τ)]
    exact intervalIntegral.integral_add_adjacent_intervals h1 h2

/-- Midpoint integral upper bound for a univariate convex function on `[a - 1/2, b + 1/2]`
(`lem:series` in the source): `∑ k ∈ Icc a b, ζ k ≤ ∫ τ in (a - 1/2)..(b + 1/2), ζ τ`. -/
theorem sum_Icc_le_integral_of_convexOn {ζ : ℝ → ℝ} {a b : ℤ} (hab : a ≤ b)
    (hconv : ConvexOn ℝ (Set.Icc ((a : ℝ) - 1 / 2) ((b : ℝ) + 1 / 2)) ζ) :
    ∑ k ∈ Finset.Icc a b, ζ (k : ℝ) ≤
      ∫ τ in ((a : ℝ) - 1 / 2)..((b : ℝ) + 1 / 2), ζ τ := by
  have hle_ab : (a : ℝ) - 1 / 2 ≤ (b : ℝ) + 1 / 2 := by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  have hint_all : IntervalIntegrable ζ volume ((a : ℝ) - 1 / 2) ((b : ℝ) + 1 / 2) :=
    convexOn_intervalIntegrable_clean hle_ab hconv
  have hstep : ∀ k ∈ Finset.Icc a b,
      ζ (k : ℝ) ≤ ∫ τ in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), ζ τ := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hka : (a : ℝ) ≤ k := by exact_mod_cast hk.1
    have hkb : (k : ℝ) ≤ b := by exact_mod_cast hk.2
    have h_l_int : IntervalIntegrable ζ volume ((k : ℝ) - 1 / 2) (k : ℝ) :=
      hint_all.mono_set (by
        rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hle_ab]
        exact Set.Icc_subset_Icc (by linarith) (by linarith))
    have h_r_int : IntervalIntegrable ζ volume (k : ℝ) ((k : ℝ) + 1 / 2) :=
      hint_all.mono_set (by
        rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hle_ab]
        exact Set.Icc_subset_Icc (by linarith) (by linarith))
    have hint_left : IntervalIntegrable (fun t : ℝ ↦ ζ ((k : ℝ) - t)) volume 0 (1 / 2) := by
      simpa using (h_l_int.comp_sub_left (k : ℝ)).symm
    have hint_right : IntervalIntegrable (fun t : ℝ ↦ ζ ((k : ℝ) + t)) volume 0 (1 / 2) := by
      simpa using h_r_int.comp_add_left (k : ℝ)
    have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        (2 : ℝ) * ζ (k : ℝ) ≤ ζ ((k : ℝ) - t) + ζ ((k : ℝ) + t) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 / 2 := ht.2
      have hm1 : (k : ℝ) - t ∈ Set.Icc ((a : ℝ) - 1 / 2) ((b : ℝ) + 1 / 2) :=
        ⟨by linarith, by linarith⟩
      have hm2 : (k : ℝ) + t ∈ Set.Icc ((a : ℝ) - 1 / 2) ((b : ℝ) + 1 / 2) :=
        ⟨by linarith, by linarith⟩
      have hmid : (1 / 2 : ℝ) • ((k : ℝ) - t) + (1 / 2 : ℝ) • ((k : ℝ) + t) = (k : ℝ) := by
        simp only [smul_eq_mul]; ring
      have hcv := hconv.2 hm1 hm2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [hmid] at hcv
      simp only [smul_eq_mul] at hcv
      linarith
    have hint_ineq := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
      intervalIntegrable_const (hint_left.add hint_right) hpoint
    have hconst : ∫ _t in (0 : ℝ)..(1 / 2), (2 : ℝ) * ζ (k : ℝ) = ζ (k : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
    rw [hconst, intervalIntegral.integral_add hint_left hint_right] at hint_ineq
    have hsplit_l : ∫ t in (0 : ℝ)..(1 / 2), ζ ((k : ℝ) - t) =
        ∫ τ in ((k : ℝ) - 1 / 2)..(k : ℝ), ζ τ := by
      simp
    have hsplit_r : ∫ t in (0 : ℝ)..(1 / 2), ζ ((k : ℝ) + t) =
        ∫ τ in (k : ℝ)..((k : ℝ) + 1 / 2), ζ τ := by
      simp
    rw [hsplit_l, hsplit_r] at hint_ineq
    have hjoin := intervalIntegral.integral_add_adjacent_intervals h_l_int h_r_int
    linarith [hjoin]
  refine (Finset.sum_le_sum hstep).trans_eq ?_
  exact intervalIntegral_adjacent_sum (Int.toNat (b - a)) b hab (by omega) hint_all

private lemma convexOn_rpow_neg_Ioi (α : ℝ) (hα : 0 < α) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun τ : ℝ ↦ τ ^ (-α)) := by
  have hd1 : DifferentiableOn ℝ (fun τ : ℝ ↦ τ ^ (-α)) (Set.Ioi 0) :=
    DifferentiableOn.rpow_const differentiableOn_id fun x hx ↦ Or.inl hx.ne'
  have hd_eq : ∀ x ∈ Set.Ioi (0 : ℝ),
      deriv (fun t : ℝ ↦ t ^ (-α)) x = (-α) * x ^ (-α - 1) := fun x hx ↦ by
    simpa using ((hasDerivAt_id x).rpow_const (p := -α) (Or.inl hx.ne')).deriv
  refine convexOn_of_deriv2_nonneg' (convex_Ioi (0 : ℝ)) hd1 ?_ ?_
  · refine (((differentiableOn_const (-α)).mul
      (DifferentiableOn.rpow_const differentiableOn_id
        fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦ Or.inl hx.ne'))).congr hd_eq
  · intro x hx
    have hx' : x ∈ Set.Ioi (0 : ℝ) := by simpa [interior_Ioi] using hx
    have h1 : deriv (fun t : ℝ ↦ t ^ (-α)) =ᶠ[𝓝 x] fun t : ℝ ↦ (-α) * t ^ (-α - 1) := by
      filter_upwards [Ioi_mem_nhds hx'] with t ht
      exact hd_eq t ht
    change 0 ≤ deriv (deriv (fun t : ℝ ↦ t ^ (-α))) x
    rw [h1.deriv_eq]
    have h2 : HasDerivAt (fun t : ℝ ↦ (-α) * t ^ (-α - 1))
        ((-α) * (1 * (-α - 1) * x ^ (-α - 1 - 1))) x :=
      ((hasDerivAt_id x).rpow_const (p := -α - 1) (Or.inl hx'.ne')).const_mul (-α)
    rw [h2.deriv]
    have hcoeff : 0 ≤ (-α) * (-α - 1) := by nlinarith
    have hrew : (-α) * (1 * (-α - 1) * x ^ (-α - 1 - 1)) =
        ((-α) * (-α - 1)) * x ^ (-α - 1 - 1) := by ring
    rw [hrew]
    exact mul_nonneg hcoeff (Real.rpow_nonneg hx'.le _)

/-- Harmonic partial-sum bound via the convex midpoint integral bound (`upbd:series-ka`, `α = 1`).
For `1 ≤ a ≤ b`, `∑ k ∈ Icc a b, (k : ℝ)⁻¹ ≤ log (b + 1/2) - log (a - 1/2)`. -/
theorem sum_Icc_inv_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, ((k : ℝ)⁻¹) ≤
      Real.log ((b : ℝ) + 1 / 2) - Real.log ((a : ℝ) - 1 / 2) := by
  have ha' : (0 : ℝ) < (a : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have hconv : ConvexOn ℝ (Set.Icc (((a : ℤ) : ℝ) - 1 / 2) (((b : ℤ) : ℝ) + 1 / 2))
      (fun τ : ℝ ↦ τ ^ (-1 : ℝ)) := by
    simpa using (convexOn_rpow_neg_Ioi 1 one_pos).subset
      (fun x (hx : x ∈ Set.Icc ((a : ℝ) - 1 / 2) ((b : ℝ) + 1 / 2)) ↦ lt_of_lt_of_le ha' hx.1)
      (convex_Icc _ _)
  have hsum := sum_Icc_le_integral_of_convexOn (a := (a : ℤ)) (b := (b : ℤ))
    (by exact_mod_cast hab) hconv
  have hlhs : ∑ k ∈ Finset.Icc a b, ((k : ℝ)⁻¹) =
      ∑ k ∈ Finset.Icc (a : ℤ) (b : ℤ), ((k : ℝ) ^ (-1 : ℝ)) := by
    refine Finset.sum_bij (fun k _ ↦ (k : ℤ)) (fun k hk ↦ by
      rw [Finset.mem_Icc] at hk ⊢; exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩)
      (fun _ _ _ _ h ↦ by exact_mod_cast h) (fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      refine ⟨Int.toNat k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · omega
      · omega
      · omega) (fun k _ ↦ by simp [Real.rpow_neg_one])
  have hrhs : ∫ τ in ((a : ℝ) - 1 / 2)..((b : ℝ) + 1 / 2), τ ^ (-1 : ℝ) =
      Real.log ((b : ℝ) + 1 / 2) - Real.log ((a : ℝ) - 1 / 2) := by
    have hb' : (0 : ℝ) < (b : ℝ) + 1 / 2 := by positivity
    simp_rw [Real.rpow_neg_one]
    exact (integral_inv_of_pos ha' hb').trans (Real.log_div hb'.ne' ha'.ne')
  push_cast at hsum
  rw [← hlhs, hrhs] at hsum
  exact hsum

/-- Power-sum upper bound via the convex midpoint integral bound (`upbd:series-ka`, `α ≠ 1`).
For `1 ≤ a ≤ b` and `0 < α` with `α ≠ 1`,
`∑ k ∈ Icc a b, (k : ℝ) ^ (-α) ≤ ((b + 1/2)^(1 - α) - (a - 1/2)^(1 - α)) / (1 - α)`. -/
theorem sum_Icc_rpow_neg_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≠ 1) :
    ∑ k ∈ Finset.Icc a b, ((k : ℝ) ^ (-α)) ≤
      (((b : ℝ) + 1 / 2) ^ (1 - α) - ((a : ℝ) - 1 / 2) ^ (1 - α)) / (1 - α) := by
  have ha' : (0 : ℝ) < (a : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have hconv : ConvexOn ℝ (Set.Icc (((a : ℤ) : ℝ) - 1 / 2) (((b : ℤ) : ℝ) + 1 / 2))
      (fun τ : ℝ ↦ τ ^ (-α)) := by
    simpa using (convexOn_rpow_neg_Ioi α hα).subset
      (fun x (hx : x ∈ Set.Icc ((a : ℝ) - 1 / 2) ((b : ℝ) + 1 / 2)) ↦ lt_of_lt_of_le ha' hx.1)
      (convex_Icc _ _)
  have hsum := sum_Icc_le_integral_of_convexOn (a := (a : ℤ)) (b := (b : ℤ))
    (by exact_mod_cast hab) hconv
  have hlhs : ∑ k ∈ Finset.Icc a b, ((k : ℝ) ^ (-α)) =
      ∑ k ∈ Finset.Icc (a : ℤ) (b : ℤ), ((k : ℝ) ^ (-α)) := by
    refine Finset.sum_bij (fun k _ ↦ (k : ℤ)) (fun k hk ↦ by
      rw [Finset.mem_Icc] at hk ⊢; exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩)
      (fun _ _ _ _ h ↦ by exact_mod_cast h) (fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      refine ⟨Int.toNat k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · omega
      · omega
      · omega) (fun k _ ↦ by simp)
  have h0 : (0 : ℝ) ∉ Set.uIcc ((a : ℝ) - 1 / 2) ((b : ℝ) + 1 / 2) := by
    have hab_r : (a : ℝ) - 1 / 2 ≤ (b : ℝ) + 1 / 2 := by
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith
    rw [Set.uIcc_of_le hab_r]
    rintro ⟨h1, _⟩; linarith
  have hne : -α ≠ -1 := fun h ↦ hα1 (by linarith)
  have hrhs : ∫ τ in ((a : ℝ) - 1 / 2)..((b : ℝ) + 1 / 2), τ ^ (-α) =
      (((b : ℝ) + 1 / 2) ^ (1 - α) - ((a : ℝ) - 1 / 2) ^ (1 - α)) / (1 - α) := by
    have hi := integral_rpow (a := (a : ℝ) - 1 / 2) (b := (b : ℝ) + 1 / 2) (Or.inr ⟨hne, h0⟩)
    simpa [sub_eq_add_neg, add_comm (-α) 1] using hi
  push_cast at hsum
  rw [← hlhs, hrhs] at hsum
  exact hsum

/-- Specialized power-sum tail bound for `1 < α`:
`∑ k ∈ Icc a b, (k : ℝ) ^ (-α) ≤ ((a - 1/2) ^ (1 - α)) / (α - 1)`. -/
theorem sum_Icc_rpow_neg_le_of_one_lt {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) {α : ℝ}
    (hα : 1 < α) :
    ∑ k ∈ Finset.Icc a b, ((k : ℝ) ^ (-α)) ≤
      ((a : ℝ) - 1 / 2) ^ (1 - α) / (α - 1) := by
  have h := sum_Icc_rpow_neg_le ha hab (by linarith) (by linarith)
  have hb_nonneg : 0 ≤ ((b : ℝ) + 1 / 2) ^ (1 - α) := Real.rpow_nonneg (by positivity) _
  have hden : 0 < α - 1 := by linarith
  have hrew :
      (((b : ℝ) + 1 / 2) ^ (1 - α) - ((a : ℝ) - 1 / 2) ^ (1 - α)) / (1 - α) =
        (((a : ℝ) - 1 / 2) ^ (1 - α) - ((b : ℝ) + 1 / 2) ^ (1 - α)) / (α - 1) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [hrew] at h
  exact h.trans (div_le_div_of_nonneg_right (by linarith) hden.le)

/-- Asymptotic complexity-bound inversion (`lem:rate-complexity`):
for `α ∈ (0, 1)` and `u ∈ (0, exp (-1))`, if `v ≥ (u⁻¹ * log (u⁻¹)) ^ (α⁻¹)` then
`v ^ (-α) * log v ≤ 2 * u / α`. -/
theorem rpow_neg_mul_log_le {α u v : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu0 : 0 < u)
    (hu1 : u < Real.exp (-1)) (hv : (u⁻¹ * Real.log u⁻¹) ^ α⁻¹ ≤ v) :
    v ^ (-α) * Real.log v ≤ 2 * u / α := by
  have hu_inv : Real.exp 1 < u⁻¹ := by
    rw [Real.exp_neg] at hu1
    have hmul : Real.exp 1 * u < 1 := by
      calc Real.exp 1 * u < Real.exp 1 * (Real.exp 1)⁻¹ :=
            mul_lt_mul_of_pos_left hu1 (Real.exp_pos 1)
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos 1).ne'
    rw [← one_div]
    exact (lt_div_iff₀ hu0).mpr hmul
  have hlog_u : 1 < Real.log u⁻¹ := by
    have := Real.log_lt_log (Real.exp_pos 1) hu_inv
    rwa [Real.log_exp] at this
  have hbase : Real.exp 1 < u⁻¹ * Real.log u⁻¹ := by
    nlinarith [Real.exp_pos 1]
  have hv0_pos : 0 < (u⁻¹ * Real.log u⁻¹) ^ α⁻¹ := Real.rpow_pos_of_pos (by positivity) _
  have hv_pos : 0 < v := lt_of_lt_of_le hv0_pos hv
  let x₀ : ℝ := α⁻¹ * Real.log (u⁻¹ * Real.log u⁻¹)
  let x : ℝ := Real.log v
  have hx₀_gt : α⁻¹ < x₀ := by
    have hl : 1 < Real.log (u⁻¹ * Real.log u⁻¹) := by
      have := Real.log_lt_log (Real.exp_pos 1) hbase
      rwa [Real.log_exp] at this
    nlinarith [inv_pos.mpr hα0]
  have hx₀_le_x : x₀ ≤ x := by
    have hlog := Real.log_le_log hv0_pos hv
    rwa [Real.log_rpow (by positivity)] at hlog
  have h_anti : AntitoneOn (fun t : ℝ ↦ t * Real.exp (-α * t)) (Set.Ici α⁻¹) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici α⁻¹) (by fun_prop) (by fun_prop) ?_
    intro t ht
    rw [interior_Ici] at ht
    have h_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-α * s)) (Real.exp (-α * t) * (-α)) t := by
      have h0 : HasDerivAt (fun s : ℝ ↦ -α * s) (-α) t := by
        simpa using (hasDerivAt_id t).const_mul (-α)
      exact h0.exp
    have hd : HasDerivAt (fun s : ℝ ↦ s * Real.exp (-α * s))
        (1 * Real.exp (-α * t) + t * (Real.exp (-α * t) * (-α))) t :=
      (hasDerivAt_id t).mul h_exp
    rw [hd.deriv]
    have hfac : 1 * Real.exp (-α * t) + t * (Real.exp (-α * t) * (-α)) =
        (1 - α * t) * Real.exp (-α * t) := by ring
    rw [hfac]
    have h1at : 1 - α * t ≤ 0 := by
      have := mul_le_mul_of_nonneg_left ht.le hα0.le
      rw [mul_inv_cancel₀ hα0.ne'] at this
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg h1at (Real.exp_pos _).le
  have hmon : x * Real.exp (-α * x) ≤ x₀ * Real.exp (-α * x₀) :=
    h_anti hx₀_gt.le (le_trans hx₀_gt.le hx₀_le_x) hx₀_le_x
  have hLHS : v ^ (-α) * Real.log v = x * Real.exp (-α * x) := by
    rw [Real.rpow_def_of_pos hv_pos]
    simp only [x]; ring_nf
  have hexp_x₀ : Real.exp (-α * x₀) = u / Real.log u⁻¹ := by
    have hprod : -α * x₀ = -Real.log (u⁻¹ * Real.log u⁻¹) := by
      simp only [x₀]; field_simp [hα0.ne']
    rw [hprod, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  have hx₀_eval : x₀ * Real.exp (-α * x₀) =
      (u / α) * (1 + Real.log (Real.log u⁻¹) / Real.log u⁻¹) := by
    rw [hexp_x₀]
    simp only [x₀]
    rw [Real.log_mul (inv_ne_zero hu0.ne') (by positivity)]
    have hlu_ne : Real.log (1 / u) ≠ 0 := by
      rw [← one_div] at hlog_u; linarith
    field_simp [hα0.ne', hlu_ne]
  have hlog_log : Real.log (Real.log u⁻¹) ≤ Real.log u⁻¹ :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hfrac : 1 + Real.log (Real.log u⁻¹) / Real.log u⁻¹ ≤ 2 := by
    have := (div_le_one (by positivity : 0 < Real.log u⁻¹)).mpr hlog_log
    linarith
  rw [hLHS]
  refine hmon.trans ?_
  rw [hx₀_eval]
  calc (u / α) * (1 + Real.log (Real.log u⁻¹) / Real.log u⁻¹)
      ≤ (u / α) * 2 := mul_le_mul_of_nonneg_left hfrac (div_nonneg hu0.le hα0.le)
    _ = 2 * u / α := by ring

end SeriesBounds

/-! ### Section 2: Lagrange Interpolation and Vandermonde Weight System -/

section VandermondeSystem

/-- Existence and uniqueness of a polynomial of degree at most `m` interpolating `m + 1` distinct
nodes (`lem:lag-inter`). -/
theorem existsUnique_eval_eq_of_injOn {m : ℕ} {a b : Fin (m + 1) → ℝ}
    (ha : Function.Injective a) :
    ∃! ψ : ℝ[X], ψ.degree ≤ m ∧ ∀ i, ψ.eval (a i) = b i := by
  let ψ₀ : ℝ[X] := Lagrange.interpolate Finset.univ a b
  have hdeg : ψ₀.degree < (Finset.univ : Finset (Fin (m + 1))).card :=
    Lagrange.degree_interpolate_lt b (ha.injOn)
  have hdeg_le : ψ₀.degree ≤ m := by
    rw [Finset.card_univ, Fintype.card_fin] at hdeg
    cases hd : ψ₀.degree with
    | bot => exact bot_le
    | coe n =>
      rw [hd] at hdeg
      exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hdeg))
  have heval : ∀ i, ψ₀.eval (a i) = b i := fun i ↦
    Lagrange.eval_interpolate_at_node b ha.injOn (Finset.mem_univ i)
  refine ⟨ψ₀, ⟨hdeg_le, heval⟩, fun ψ ⟨hψ_deg, hψ_eval⟩ ↦ ?_⟩
  have hψ_lt : ψ.degree < ((Finset.univ : Finset (Fin (m + 1))).card : ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt hψ_deg (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))
  have hψ₀_lt : ψ₀.degree < ((Finset.univ : Finset (Fin (m + 1))).card : ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt hdeg_le (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))
  exact Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ ha.injOn hψ_lt hψ₀_lt
    fun i _ ↦ (hψ_eval i).trans (heval i).symm

/-- Explicit Lagrange interpolation formula (`lem:lag-inter`): any polynomial `ψ` of degree at
most `m` taking values `b i` at distinct nodes `a i` (`i : Fin (m + 1)`) evaluates to
`∑ i, ((∏ j ∈ univ.erase i, (α - a j)) / ∏ j ∈ univ.erase i, (a i - a j)) * b i`. -/
theorem eval_eq_lagrange_sum {m : ℕ} {a b : Fin (m + 1) → ℝ}
    (ha : Function.Injective a) {ψ : ℝ[X]} (hdeg : ψ.degree ≤ m)
    (heval : ∀ i, ψ.eval (a i) = b i) (α : ℝ) :
    ψ.eval α =
      ∑ i : Fin (m + 1),
        ((∏ j ∈ Finset.univ.erase i, (α - a j)) /
          (∏ j ∈ Finset.univ.erase i, (a i - a j))) * b i := by
  let ψ₀ : ℝ[X] := Lagrange.interpolate Finset.univ a b
  have hdeg0 : ψ₀.degree ≤ m := by
    have h := Lagrange.degree_interpolate_le (s := Finset.univ) (v := a) b ha.injOn
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] using h
  have heval0 : ∀ i, ψ₀.eval (a i) = b i := fun i ↦
    Lagrange.eval_interpolate_at_node b ha.injOn (Finset.mem_univ i)
  have hψ : ψ = ψ₀ := (existsUnique_eval_eq_of_injOn ha).unique ⟨hdeg, heval⟩ ⟨hdeg0, heval0⟩
  rw [hψ]
  simp only [ψ₀, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis, Lagrange.basisDivisor,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, div_eq_mul_inv]
  ring

/-- Explicit closed-form weighting parameters `θ_{k,t}` solving the Vandermonde extrapolation
system for extrapolation parameters `γ : Fin q → ℝ` (`theta-kt-explicit`). -/
noncomputable def vandermondeWeight {q : ℕ} (γ : Fin q → ℝ) (t : Fin q) : ℝ :=
  (∏ s ∈ Finset.univ.erase t, (1 - (γ s)⁻¹)) /
    ((γ t)⁻¹ * ∏ s ∈ Finset.univ.erase t, ((γ t)⁻¹ - (γ s)⁻¹))

/-- Defining formula for `vandermondeWeight`. -/
theorem vandermondeWeight_def {q : ℕ} (γ : Fin q → ℝ) (t : Fin q) :
    vandermondeWeight γ t =
      (∏ s ∈ Finset.univ.erase t, (1 - (γ s)⁻¹)) /
        ((γ t)⁻¹ * ∏ s ∈ Finset.univ.erase t, ((γ t)⁻¹ - (γ s)⁻¹)) := rfl

private noncomputable def lagrangeBasisAtZeroPoly {q : ℕ} (γ : Fin q → ℝ) (t : Fin q) : ℝ[X] :=
  C (1 / ((γ t)⁻¹ * ∏ s ∈ Finset.univ.erase t, ((γ t)⁻¹ - (γ s)⁻¹))) *
    (X * ∏ s ∈ Finset.univ.erase t, (X - C (γ s)⁻¹))

private lemma eval_lagrangeBasisAtZeroPoly_zero {q : ℕ} (γ : Fin q → ℝ) (t : Fin q) :
    (lagrangeBasisAtZeroPoly γ t).eval 0 = 0 := by
  simp [lagrangeBasisAtZeroPoly]

private lemma eval_lagrangeBasisAtZeroPoly_self {q : ℕ} {γ : Fin q → ℝ}
    (hγ_pos : ∀ s, 0 < γ s) (hγ_inj : Function.Injective γ) (t : Fin q) :
    (lagrangeBasisAtZeroPoly γ t).eval (γ t)⁻¹ = 1 := by
  have hprod_ne : (γ t)⁻¹ * ∏ s ∈ Finset.univ.erase t, ((γ t)⁻¹ - (γ s)⁻¹) ≠ 0 := by
    refine mul_ne_zero (inv_ne_zero (hγ_pos t).ne') (Finset.prod_ne_zero_iff.mpr fun s hs ↦ ?_)
    have hst : s ≠ t := (Finset.mem_erase.mp hs).1
    exact sub_ne_zero.mpr (fun h ↦ hst (hγ_inj (inv_injective h.symm)))
  simp only [lagrangeBasisAtZeroPoly, eval_mul, eval_C, eval_X, eval_prod, eval_sub]
  rw [one_div, inv_mul_eq_div, div_self hprod_ne]

private lemma eval_lagrangeBasisAtZeroPoly_ne {q : ℕ} (γ : Fin q → ℝ) {t r : Fin q}
    (htr : r ≠ t) :
    (lagrangeBasisAtZeroPoly γ t).eval (γ r)⁻¹ = 0 := by
  simp only [lagrangeBasisAtZeroPoly, eval_mul, eval_C, eval_X, eval_prod, eval_sub]
  have hr_mem : r ∈ Finset.univ.erase t := Finset.mem_erase.mpr ⟨htr, Finset.mem_univ r⟩
  have hzero : ∏ s ∈ Finset.univ.erase t, ((γ r)⁻¹ - (γ s)⁻¹) = 0 :=
    Finset.prod_eq_zero hr_mem (sub_self _)
  rw [hzero, mul_zero, mul_zero]

private lemma eval_lagrangeBasisAtZeroPoly_one {q : ℕ} (γ : Fin q → ℝ) (t : Fin q) :
    (lagrangeBasisAtZeroPoly γ t).eval 1 = vandermondeWeight γ t := by
  simp only [lagrangeBasisAtZeroPoly, vandermondeWeight_def, eval_mul, eval_C, eval_X, eval_prod,
    eval_sub, one_div]
  ring

private lemma natDegree_lagrangeBasisAtZeroPoly_le {q : ℕ} (γ : Fin q → ℝ) (t : Fin q) :
    (lagrangeBasisAtZeroPoly γ t).natDegree ≤ q := by
  simp only [lagrangeBasisAtZeroPoly]
  have h1 : (X * ∏ s ∈ Finset.univ.erase t, (X - C (γ s)⁻¹)).natDegree ≤
      1 + ∑ _s ∈ Finset.univ.erase t, 1 := by
    refine (natDegree_mul_le).trans (add_le_add (by simp) ?_)
    refine (natDegree_prod_le _ _).trans ?_
    refine Finset.sum_le_sum fun _ _ ↦ ?_
    exact (natDegree_sub_le _ _).trans (by simp)
  have hcard : (Finset.univ.erase t : Finset (Fin q)).card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin]
  have hq : 1 ≤ q := t.pos
  have hsum : 1 + ∑ _s ∈ Finset.univ.erase t, (1 : ℕ) = q := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, hcard]; omega
  refine (natDegree_C_mul_le _ _).trans (h1.trans_eq hsum)

private lemma coeff_zero_lagrangeBasisAtZeroPoly {q : ℕ} (γ : Fin q → ℝ) (t : Fin q) :
    (lagrangeBasisAtZeroPoly γ t).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact eval_lagrangeBasisAtZeroPoly_zero γ t

/-- The explicit Vandermonde weights `vandermondeWeight γ` satisfy the linear system
`∑ t, θ t / (γ t) ^ (s + 1) = 1` for all `s : Fin q` (`lem:p-sol`). -/
theorem vandermondeWeight_spec {q : ℕ} {γ : Fin q → ℝ} (hγ_pos : ∀ t, 0 < γ t)
    (hγ_inj : Function.Injective γ) (s : Fin q) :
    ∑ t : Fin q, vandermondeWeight γ t / (γ t) ^ ((s : ℕ) + 1) = 1 := by
  let V : Fin q → Fin q → ℝ := fun i j ↦ (lagrangeBasisAtZeroPoly γ i).coeff ((j : ℕ) + 1)
  let Γ : Fin q → Fin q → ℝ := fun i j ↦ (γ j)⁻¹ ^ ((i : ℕ) + 1)
  have hrow_col : ∀ t r : Fin q, ∑ j : Fin q, V t j * Γ j r = if r = t then 1 else 0 := by
    intro t r
    have hpoly_eq : (lagrangeBasisAtZeroPoly γ t).eval (γ r)⁻¹ =
        ∑ j : Fin q, V t j * Γ j r := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_lagrangeBasisAtZeroPoly_le γ t))]
      rw [Finset.sum_range_succ', coeff_zero_lagrangeBasisAtZeroPoly, pow_zero, mul_one, add_zero]
      rw [← Fin.sum_univ_eq_sum_range]
    rw [← hpoly_eq]
    split_ifs with hrt
    · rw [hrt]; exact eval_lagrangeBasisAtZeroPoly_self hγ_pos hγ_inj t
    · exact eval_lagrangeBasisAtZeroPoly_ne γ hrt
  have hV_mul_Γ : Matrix.of V * Matrix.of Γ = 1 := by
    ext t r
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    exact (hrow_col t r).trans (by simp [eq_comm])
  have hΓ_mul_V : Matrix.of Γ * Matrix.of V = 1 :=
    mul_eq_one_comm.mp hV_mul_Γ
  have hcol_sum : ∀ t : Fin q, vandermondeWeight γ t = ∑ j : Fin q, V t j := by
    intro t
    rw [← eval_lagrangeBasisAtZeroPoly_one γ t]
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_lagrangeBasisAtZeroPoly_le γ t))]
    rw [Finset.sum_range_succ', coeff_zero_lagrangeBasisAtZeroPoly, pow_zero, mul_one, add_zero]
    rw [← Fin.sum_univ_eq_sum_range]
    simp [V]
  calc ∑ t : Fin q, vandermondeWeight γ t / (γ t) ^ ((s : ℕ) + 1)
      = ∑ t : Fin q, (∑ j : Fin q, V t j) * Γ s t := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hcol_sum t, div_eq_mul_inv, ← inv_pow]
    _ = ∑ j : Fin q, ∑ t : Fin q, Γ s t * V t j := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
    _ = ∑ j : Fin q, (Matrix.of Γ * Matrix.of V) s j := by rfl
    _ = ∑ j : Fin q, (if s = j then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hΓ_mul_V, Matrix.one_apply]
    _ = 1 := by simp

/-- Uniqueness of the solution to the Vandermonde extrapolation linear system (`lem:p-sol`). -/
theorem vandermondeWeight_unique {q : ℕ} {γ : Fin q → ℝ} (hγ_pos : ∀ t, 0 < γ t)
    (hγ_inj : Function.Injective γ) {θ : Fin q → ℝ}
    (hθ : ∀ s : Fin q, ∑ t : Fin q, θ t / (γ t) ^ ((s : ℕ) + 1) = 1) :
    θ = vandermondeWeight γ := by
  let V : Fin q → Fin q → ℝ := fun i j ↦ (lagrangeBasisAtZeroPoly γ i).coeff ((j : ℕ) + 1)
  let Γ : Fin q → Fin q → ℝ := fun i j ↦ (γ j)⁻¹ ^ ((i : ℕ) + 1)
  have hrow_col : ∀ t r : Fin q, ∑ j : Fin q, V t j * Γ j r = if r = t then 1 else 0 := by
    intro t r
    have hpoly_eq : (lagrangeBasisAtZeroPoly γ t).eval (γ r)⁻¹ =
        ∑ j : Fin q, V t j * Γ j r := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_lagrangeBasisAtZeroPoly_le γ t))]
      rw [Finset.sum_range_succ', coeff_zero_lagrangeBasisAtZeroPoly, pow_zero, mul_one, add_zero]
      rw [← Fin.sum_univ_eq_sum_range]
    rw [← hpoly_eq]
    split_ifs with hrt
    · rw [hrt]; exact eval_lagrangeBasisAtZeroPoly_self hγ_pos hγ_inj t
    · exact eval_lagrangeBasisAtZeroPoly_ne γ hrt
  ext t
  have hcol_sum : vandermondeWeight γ t = ∑ s : Fin q, V t s := by
    rw [← eval_lagrangeBasisAtZeroPoly_one γ t]
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_lagrangeBasisAtZeroPoly_le γ t))]
    rw [Finset.sum_range_succ', coeff_zero_lagrangeBasisAtZeroPoly, pow_zero, mul_one, add_zero]
    rw [← Fin.sum_univ_eq_sum_range]
    simp [V]
  calc θ t = ∑ r : Fin q, (if r = t then (1 : ℝ) else 0) * θ r := by simp
    _ = ∑ r : Fin q, (∑ s : Fin q, V t s * Γ s r) * θ r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hrow_col t r]
    _ = ∑ s : Fin q, V t s * ∑ r : Fin q, Γ s r * θ r := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    _ = ∑ s : Fin q, V t s * 1 := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        congr 1
        have hs := hθ s
        rw [← hs]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [Γ, div_eq_mul_inv, inv_pow, mul_comm]
    _ = vandermondeWeight γ t := by simp [hcol_sum]

/-- Sign characterization of `vandermondeWeight` for strictly decreasing nodes in `(0, 1)`:
`0 < vandermondeWeight γ t` for even 0-based index `t` (odd 1-based index), and
`vandermondeWeight γ t < 0` for odd 0-based index `t` (even 1-based index) (`lem:p-sol`). -/
theorem vandermondeWeight_sign {q : ℕ} {γ : Fin q → ℝ} (hγ_mem : ∀ t, γ t ∈ Set.Ioo 0 1)
    (hγ_anti : StrictAnti γ) (t : Fin q) :
    (Even (t : ℕ) → 0 < vandermondeWeight γ t) ∧
      (Odd (t : ℕ) → vandermondeWeight γ t < 0) := by
  have hgt1 : ∀ s : Fin q, 1 < (γ s)⁻¹ := fun s ↦ one_lt_inv₀ (hγ_mem s).1 |>.mpr (hγ_mem s).2
  have hinv_strict : StrictMono (fun s : Fin q ↦ (γ s)⁻¹) := fun i j hij ↦
    (inv_lt_inv₀ (hγ_mem i).1 (hγ_mem j).1).mpr (hγ_anti hij)
  let num : ℝ := ∏ s ∈ Finset.univ.erase t, (1 - (γ s)⁻¹)
  let den : ℝ := ∏ s ∈ Finset.univ.erase t, ((γ t)⁻¹ - (γ s)⁻¹)
  have hnum_sign : 0 < (-1 : ℝ) ^ (q - 1) * num := by
    have hrewrite : (-1 : ℝ) ^ (q - 1) * num = ∏ s ∈ Finset.univ.erase t, ((γ s)⁻¹ - 1) := by
      have hcard : (Finset.univ.erase t : Finset (Fin q)).card = q - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin]
      rw [← hcard, ← Finset.prod_const (b := (-1 : ℝ)), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ ↦ by ring
    rw [hrewrite]
    exact Finset.prod_pos fun s _ ↦ sub_pos.mpr (hgt1 s)
  have hsplit : Finset.univ.erase t =
      (Finset.univ.filter (fun s : Fin q ↦ s < t)) ∪
        (Finset.univ.filter (fun s : Fin q ↦ t < s)) := by
    ext s; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (Finset.univ.filter (fun s : Fin q ↦ s < t))
      (Finset.univ.filter (fun s : Fin q ↦ t < s)) := by
    rw [Finset.disjoint_filter]
    intro s _ h1 h2; exact absurd (lt_trans h1 h2) (lt_irrefl s)
  let Slt := Finset.univ.filter (fun s : Fin q ↦ s < t)
  let Sgt := Finset.univ.filter (fun s : Fin q ↦ t < s)
  have hcard_lt : Slt.card = (t : ℕ) := by
    have heq : Slt = Finset.univ.map ⟨fun i : Fin (t : ℕ) ↦ ⟨i, lt_trans i.isLt t.isLt⟩,
        fun i j h ↦ by ext; simpa using congrArg Fin.val h⟩ := by
      ext s
      simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hst; exact ⟨⟨s, hst⟩, rfl⟩
      · rintro ⟨i, hi⟩; subst hi; exact i.isLt
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcard_gt : Sgt.card = q - 1 - (t : ℕ) := by
    have hcard_er : (Finset.univ.erase t : Finset (Fin q)).card = Slt.card + Sgt.card := by
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have h1 : (Finset.univ.erase t : Finset (Fin q)).card = q - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin]
    omega
  have hden_sign : 0 < (-1 : ℝ) ^ (q - 1 - (t : ℕ)) * den := by
    have hden_eq : den =
        (∏ s ∈ Slt, ((γ t)⁻¹ - (γ s)⁻¹)) * (∏ s ∈ Sgt, ((γ t)⁻¹ - (γ s)⁻¹)) := by
      simp only [den]
      rw [hsplit, Finset.prod_union hdisj]
    have h1 : 0 < ∏ s ∈ Slt, ((γ t)⁻¹ - (γ s)⁻¹) := by
      refine Finset.prod_pos fun s hs ↦ ?_
      rw [Finset.mem_filter] at hs
      exact sub_pos.mpr (hinv_strict hs.2)
    have h2 : 0 < (-1 : ℝ) ^ (q - 1 - (t : ℕ)) * ∏ s ∈ Sgt, ((γ t)⁻¹ - (γ s)⁻¹) := by
      have hrw : (-1 : ℝ) ^ (q - 1 - (t : ℕ)) * ∏ s ∈ Sgt, ((γ t)⁻¹ - (γ s)⁻¹) =
          ∏ s ∈ Sgt, ((γ s)⁻¹ - (γ t)⁻¹) := by
        rw [← hcard_gt, ← Finset.prod_const (b := (-1 : ℝ)), ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun s _ ↦ by ring
      rw [hrw]
      refine Finset.prod_pos fun s hs ↦ ?_
      rw [Finset.mem_filter] at hs
      exact sub_pos.mpr (hinv_strict hs.2)
    rw [hden_eq, mul_left_comm]
    exact mul_pos h1 h2
  have hprod_pos : 0 < (-1 : ℝ) ^ (t : ℕ) * (num / den) := by
    have ht_le : (t : ℕ) ≤ q - 1 := Nat.le_pred_of_lt t.isLt
    have hpow : (-1 : ℝ) ^ (q - 1) * (-1 : ℝ) ^ (q - 1 - (t : ℕ)) = (-1 : ℝ) ^ (t : ℕ) := by
      rw [← pow_add]
      have : (q - 1) + (q - 1 - (t : ℕ)) = 2 * (q - 1 - (t : ℕ)) + (t : ℕ) := by omega
      rw [this, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    have hmul := mul_pos hnum_sign hden_sign
    have hne : den ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hden_sign; exact lt_irrefl 0 hden_sign
    have hpos_sq : 0 < den ^ 2 := sq_pos_of_ne_zero hne
    have hdiv := div_pos hmul hpos_sq
    have hrew : ((-1 : ℝ) ^ (q - 1) * num) * ((-1 : ℝ) ^ (q - 1 - (t : ℕ)) * den) / den ^ 2 =
        (-1 : ℝ) ^ (t : ℕ) * (num / den) := by
      calc ((-1 : ℝ) ^ (q - 1) * num) * ((-1 : ℝ) ^ (q - 1 - (t : ℕ)) * den) / den ^ 2
          = ((-1 : ℝ) ^ (q - 1) * (-1 : ℝ) ^ (q - 1 - (t : ℕ))) * (num / den) := by
            field_simp [hne]
        _ = (-1 : ℝ) ^ (t : ℕ) * (num / den) := by rw [hpow]
    rwa [hrew] at hdiv
  have hw_eq : vandermondeWeight γ t = (num / den) / (γ t)⁻¹ := by
    simp only [vandermondeWeight_def, num, den]; ring
  have hgt_inv : 0 < (γ t)⁻¹ := inv_pos.mpr (hγ_mem t).1
  constructor
  · intro hev
    rw [Even.neg_one_pow hev, one_mul] at hprod_pos
    rw [hw_eq]
    exact div_pos hprod_pos hgt_inv
  · intro hodd
    rw [Odd.neg_one_pow hodd, neg_one_mul, neg_pos] at hprod_pos
    rw [hw_eq]
    exact div_neg_of_neg_of_pos hprod_pos hgt_inv

/-- Sum identity for `vandermondeWeight` (`sum-q-theta`):
`∑ t, vandermondeWeight γ t = 1 - (∏ t, ((γ t)⁻¹ - 1)) / (∏ t, (γ t)⁻¹)`. -/
theorem sum_vandermondeWeight_eq {q : ℕ} {γ : Fin q → ℝ}
    (hγ_pos : ∀ t, 0 < γ t) (hγ_inj : Function.Injective γ) :
    ∑ t : Fin q, vandermondeWeight γ t =
      1 - (∏ t : Fin q, ((γ t)⁻¹ - 1)) / (∏ t : Fin q, (γ t)⁻¹) := by
  let h : ℝ[X] := ∑ t : Fin q, lagrangeBasisAtZeroPoly γ t
  let h' : ℝ[X] := 1 - C (1 / ∏ t : Fin q, (γ t)⁻¹) * ∏ t : Fin q, (C (γ t)⁻¹ - X)
  have hdeg_h : h.degree ≤ q := by
    refine (degree_sum_le Finset.univ _).trans (Finset.sup_le fun t _ ↦ ?_)
    exact (natDegree_le_iff_degree_le.mp (natDegree_lagrangeBasisAtZeroPoly_le γ t))
  have hdeg_h' : h'.degree ≤ q := by
    have hprod_deg : (∏ t : Fin q, (C (γ t)⁻¹ - X)).natDegree ≤ q := by
      refine (natDegree_prod_le _ _).trans ?_
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q)))
        (f := fun t ↦ (C (γ t)⁻¹ - X).natDegree) (g := fun _ ↦ 1) fun _ _ ↦ by
        exact (natDegree_sub_le _ _).trans (by simp)
      simpa using this
    have h2 : (C (1 / ∏ t : Fin q, (γ t)⁻¹) * ∏ t : Fin q, (C (γ t)⁻¹ - X)).natDegree ≤ q :=
      (natDegree_C_mul_le _ _).trans hprod_deg
    refine (degree_sub_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_le_iff_degree_le.mp h2
  let pts : Fin (q + 1) → ℝ := Fin.cases 0 (fun t ↦ (γ t)⁻¹)
  have hpts_inj : Function.Injective pts := by
    intro i j hij
    refine Fin.cases (fun j ↦ Fin.cases (fun _ ↦ rfl) (fun t h ↦ ?_) j)
      (fun i j ↦ Fin.cases (fun h ↦ ?_) (fun t h ↦ ?_) j) i j hij
    · simp only [pts, Fin.cases_zero, Fin.cases_succ] at h
      exact absurd h.symm (inv_ne_zero (hγ_pos t).ne')
    · simp only [pts, Fin.cases_zero, Fin.cases_succ] at h
      exact absurd h (inv_ne_zero (hγ_pos i).ne')
    · simp only [pts, Fin.cases_succ] at h
      exact congrArg Fin.succ (hγ_inj (inv_injective h))
  have heval_eq : ∀ i : Fin (q + 1), h.eval (pts i) = h'.eval (pts i) := by
    refine Fin.cases ?_ fun r ↦ ?_
    · simp only [pts, Fin.cases_zero, h, h', Polynomial.eval_finsetSum, eval_sub, eval_one,
        eval_mul, eval_C, eval_prod, eval_X, sub_zero]
      have h0 : ∑ t : Fin q, (lagrangeBasisAtZeroPoly γ t).eval 0 = 0 :=
        Finset.sum_eq_zero fun t _ ↦ eval_lagrangeBasisAtZeroPoly_zero γ t
      have hprod_ne : ∏ t : Fin q, (γ t)⁻¹ ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun t _ ↦ inv_ne_zero (hγ_pos t).ne'
      rw [h0, one_div_mul_cancel hprod_ne, sub_self]
    · simp only [pts, Fin.cases_succ, h, h', Polynomial.eval_finsetSum, eval_sub, eval_one,
        eval_mul, eval_C, eval_prod, eval_X]
      have hsum1 : ∑ t : Fin q, (lagrangeBasisAtZeroPoly γ t).eval (γ r)⁻¹ = 1 := by
        rw [Finset.sum_eq_single r (fun t _ htr ↦ eval_lagrangeBasisAtZeroPoly_ne γ htr.symm)
          (fun hr ↦ absurd (Finset.mem_univ r) hr)]
        exact eval_lagrangeBasisAtZeroPoly_self hγ_pos hγ_inj r
      have hprod0 : ∏ t : Fin q, ((γ t)⁻¹ - (γ r)⁻¹) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) (sub_self _)
      rw [hsum1, hprod0, mul_zero, sub_zero]
  have huniq := existsUnique_eval_eq_of_injOn (b := fun i ↦ h.eval (pts i)) hpts_inj
  have hh_eq : h = h' := by
    exact huniq.unique ⟨hdeg_h, fun _ ↦ rfl⟩ ⟨hdeg_h', fun i ↦ (heval_eq i).symm⟩
  have h1 := congrArg (fun p : ℝ[X] ↦ p.eval 1) hh_eq
  simp only [h, h', Polynomial.eval_finsetSum, eval_sub, eval_one, eval_mul, eval_C, eval_prod,
    eval_X, one_div] at h1
  rw [show ∑ t : Fin q, vandermondeWeight γ t = ∑ t : Fin q,
      (lagrangeBasisAtZeroPoly γ t).eval 1 from
    Finset.sum_congr rfl fun t _ ↦ (eval_lagrangeBasisAtZeroPoly_one γ t).symm]
  rw [h1]
  ring

/-- Equivalent product form of the Vandermonde weight sum:
`∑ t, vandermondeWeight γ t = 1 - ∏ t, (1 - γ t)`. -/
theorem sum_vandermondeWeight_eq_one_sub_prod {q : ℕ} {γ : Fin q → ℝ}
    (hγ_pos : ∀ t, 0 < γ t) (hγ_inj : Function.Injective γ) :
    ∑ t : Fin q, vandermondeWeight γ t = 1 - ∏ t : Fin q, (1 - γ t) := by
  rw [sum_vandermondeWeight_eq hγ_pos hγ_inj]
  have hprod_ne : ∏ t : Fin q, (γ t)⁻¹ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ ↦ inv_ne_zero (hγ_pos t).ne'
  congr 1
  rw [div_eq_iff hprod_ne, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [sub_mul, one_mul, mul_inv_cancel₀ (hγ_pos t).ne']

end VandermondeSystem

end Papers.arxiv_2412_14488
