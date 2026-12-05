module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Ponomarev, "A Method to Extrapolate
   the Data for the Inverse Magnetisation Problem with a Planar Sample", arXiv:2411.09331,
   https://arxiv.org/abs/2411.09331. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# 2D Poisson Kernel, Forward Vertical Magnetic Field Operator, and Analyticity

This module formalizes the two-dimensional Poisson kernel `p_h`, its spatial and vertical partial
derivatives, the forward vertical magnetic field operator `B_3(x, h)` on the measurement plane
`ℝ² × {h}` (`h > 0`), and the real-analyticity and unique continuation of `B_3(·, h)` from any
nonempty open patch `Q ⊆ ℝ²`.

## Main declarations

* `Papers.«arxiv-2411.09331».Plane`: the two-dimensional Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `Papers.«arxiv-2411.09331».poissonKernel`: the 2D Poisson kernel
  `p_h(x) = h / (2π (‖x‖² + h²)^{3/2})`.
* `Papers.«arxiv-2411.09331».poissonKernelDx`, `Papers.«arxiv-2411.09331».poissonKernelDh`:
  the spatial partial derivatives `∂_{x_i} p_h(x)` (`i ∈ {0, 1}`) and the vertical derivative
  `∂_h p_h(x)`.
* `Papers.«arxiv-2411.09331».forwardB3`, `Papers.«arxiv-2411.09331».forwardB3Univ`:
  the forward vertical magnetic field operator `B_3(x, h)` integrated over `Q` and over `ℝ²`.
* `Papers.«arxiv-2411.09331».hasFDerivAt_poissonKernel`,
  `Papers.«arxiv-2411.09331».hasDerivAt_poissonKernel_height`:
  exact Fréchet and height derivatives of `p_h`.
* `Papers.«arxiv-2411.09331».integrable_poissonKernel`,
  `Papers.«arxiv-2411.09331».integrable_poissonKernelDx`,
  `Papers.«arxiv-2411.09331».integrable_poissonKernelDh`,
  `Papers.«arxiv-2411.09331».memLp_poissonKernel`,
  `Papers.«arxiv-2411.09331».memLp_poissonKernelDx`,
  `Papers.«arxiv-2411.09331».memLp_poissonKernelDh`:
  `L¹(ℝ²)` and `L²(ℝ²)` regularity of the Poisson kernel and its first derivatives for `h > 0`.
* `Papers.«arxiv-2411.09331».analyticOnNhd_forwardB3Univ`,
  `Papers.«arxiv-2411.09331».eqOn_univ_of_forwardB3Univ_eqOn`,
  `Papers.«arxiv-2411.09331».eqOn_univ_of_forwardB3_eqOn`:
  real-analyticity of `x ↦ B_3(x, h)` on `ℝ²` for `L²(ℝ²)` magnetizations and unique continuation
  from any nonempty open set `Q ⊆ ℝ²`.

## Source correspondence

In `ponomarev_paper_preprint.tex` (`arXiv:2411.09331`):
* Equation `\label{eq:B3_via_M1M2M3}` (Section 1, lines 87–90): `forwardB3`, `poissonKernel`.
* Proposition `\label{prop:ext_uniq}` (Section 2, lines 93–109, real-analyticity and unique
  continuation step): `analyticOnNhd_forwardB3Univ`, `eqOn_univ_of_forwardB3Univ_eqOn`,
  `eqOn_univ_of_forwardB3_eqOn`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal RealInnerProductSpace

namespace Papers.arxiv_2411_09331

/-! ### 1. Definitions, symmetries, and positivity -/

/-- The two-dimensional Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The two-dimensional Poisson kernel `p_h(x) = h / (2π (‖x‖² + h²)^{3/2})` at height `h`. -/
def poissonKernel (h : ℝ) (x : Plane) : ℝ :=
  h / (2 * Real.pi * (‖x‖ ^ 2 + h ^ 2) ^ ((3 : ℝ) / 2))

/-- The `i`-th spatial partial derivative `∂_{x_i} p_h(x) = -3 h x_i / (2π (‖x‖² + h²)^{5/2})`. -/
def poissonKernelDx (h : ℝ) (i : Fin 2) (x : Plane) : ℝ :=
  -(3 * h * x i) / (2 * Real.pi * (‖x‖ ^ 2 + h ^ 2) ^ ((5 : ℝ) / 2))

/-- The vertical partial derivative `∂_h p_h(x) = (‖x‖² - 2 h²) / (2π (‖x‖² + h²)^{5/2})`. -/
def poissonKernelDh (h : ℝ) (x : Plane) : ℝ :=
  (‖x‖ ^ 2 - 2 * h ^ 2) / (2 * Real.pi * (‖x‖ ^ 2 + h ^ 2) ^ ((5 : ℝ) / 2))

/-- The forward vertical magnetic field `B_3(x, h)` at height `h` produced by a planar
magnetization `(M₁, M₂, M₃)` integrated over `Q ⊆ ℝ²` (`\label{eq:B3_via_M1M2M3}`). -/
def forwardB3 (h : ℝ) (Q : Set Plane) (M₁ M₂ M₃ : Plane → ℝ) (x : Plane) : ℝ :=
  -(1 / 2) * (∫ t in Q, poissonKernelDx h 0 (x - t) * M₁ t) -
    (1 / 2) * (∫ t in Q, poissonKernelDx h 1 (x - t) * M₂ t) -
    (1 / 2) * (∫ t in Q, poissonKernelDh h (x - t) * M₃ t)

/-- The forward vertical magnetic field `B_3(x, h)` integrated over the whole plane `ℝ²`. -/
def forwardB3Univ (h : ℝ) (M₁ M₂ M₃ : Plane → ℝ) (x : Plane) : ℝ :=
  forwardB3 h Set.univ M₁ M₂ M₃ x

theorem poissonKernel_def (h : ℝ) (x : Plane) :
    poissonKernel h x = h / (2 * Real.pi * (‖x‖ ^ 2 + h ^ 2) ^ ((3 : ℝ) / 2)) := rfl

theorem poissonKernelDx_def (h : ℝ) (i : Fin 2) (x : Plane) :
    poissonKernelDx h i x = -(3 * h * x i) / (2 * Real.pi * (‖x‖ ^ 2 + h ^ 2) ^ ((5 : ℝ) / 2)) :=
  rfl

theorem poissonKernelDh_def (h : ℝ) (x : Plane) :
    poissonKernelDh h x =
      (‖x‖ ^ 2 - 2 * h ^ 2) / (2 * Real.pi * (‖x‖ ^ 2 + h ^ 2) ^ ((5 : ℝ) / 2)) :=
  rfl

theorem forwardB3_def (h : ℝ) (Q : Set Plane) (M₁ M₂ M₃ : Plane → ℝ) (x : Plane) :
    forwardB3 h Q M₁ M₂ M₃ x =
      -(1 / 2) * (∫ t in Q, poissonKernelDx h 0 (x - t) * M₁ t) -
        (1 / 2) * (∫ t in Q, poissonKernelDx h 1 (x - t) * M₂ t) -
        (1 / 2) * (∫ t in Q, poissonKernelDh h (x - t) * M₃ t) := rfl

theorem forwardB3Univ_def (h : ℝ) (M₁ M₂ M₃ : Plane → ℝ) (x : Plane) :
    forwardB3Univ h M₁ M₂ M₃ x = forwardB3 h Set.univ M₁ M₂ M₃ x := rfl

/-- Unfolding `forwardB3Univ` directly into Bochner integrals over `volume`. -/
theorem forwardB3Univ_eq (h : ℝ) (M₁ M₂ M₃ : Plane → ℝ) (x : Plane) :
    forwardB3Univ h M₁ M₂ M₃ x =
      -(1 / 2) * (∫ t, poissonKernelDx h 0 (x - t) * M₁ t) -
        (1 / 2) * (∫ t, poissonKernelDx h 1 (x - t) * M₂ t) -
        (1 / 2) * (∫ t, poissonKernelDh h (x - t) * M₃ t) := by
  simp [forwardB3Univ_def, forwardB3_def]

/-- Radial reflection symmetry `p_h(-x) = p_h(x)`. -/
@[simp]
theorem poissonKernel_neg (h : ℝ) (x : Plane) : poissonKernel h (-x) = poissonKernel h x := by
  simp [poissonKernel_def]

/-- Strict positivity of `p_h(x)` for `h > 0`. -/
theorem poissonKernel_pos {h : ℝ} (hh : 0 < h) (x : Plane) : 0 < poissonKernel h x := by
  rw [poissonKernel_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < ‖x‖ ^ 2 + h ^ 2 := by positivity
  positivity

/-- Nonnegativity of `p_h(x)` for `h ≥ 0`. -/
theorem poissonKernel_nonneg {h : ℝ} (hh : 0 ≤ h) (x : Plane) : 0 ≤ poissonKernel h x := by
  rcases eq_or_lt_of_le hh with rfl | hpos
  · simp [poissonKernel_def]
  · exact (poissonKernel_pos hpos x).le

/-- Odd reflection symmetry `∂_{x_i} p_h(-x) = -∂_{x_i} p_h(x)`. -/
@[simp]
theorem poissonKernelDx_neg (h : ℝ) (i : Fin 2) (x : Plane) :
    poissonKernelDx h i (-x) = -poissonKernelDx h i x := by
  simp [poissonKernelDx_def, neg_div]

/-- Even reflection symmetry `∂_h p_h(-x) = ∂_h p_h(x)`. -/
@[simp]
theorem poissonKernelDh_neg (h : ℝ) (x : Plane) :
    poissonKernelDh h (-x) = poissonKernelDh h x := by
  simp [poissonKernelDh_def]

/-- Difference symmetry `p_h(x - y) = p_h(y - x)`. -/
theorem poissonKernel_comm (h : ℝ) (x y : Plane) :
    poissonKernel h (x - y) = poissonKernel h (y - x) := by
  rw [← neg_sub x y, poissonKernel_neg]

/-- Difference symmetry `∂_h p_h(x - y) = ∂_h p_h(y - x)`. -/
theorem poissonKernelDh_comm (h : ℝ) (x y : Plane) :
    poissonKernelDh h (x - y) = poissonKernelDh h (y - x) := by
  rw [← neg_sub x y, poissonKernelDh_neg]

/-- Skew-symmetry `∂_{x_i} p_h(x - y) = -∂_{x_i} p_h(y - x)`. -/
theorem poissonKernelDx_skew (h : ℝ) (i : Fin 2) (x y : Plane) :
    poissonKernelDx h i (x - y) = -poissonKernelDx h i (y - x) := by
  conv_lhs => rw [← neg_sub y x, poissonKernelDx_neg]

/-! ### 2. Derivatives and smoothness of the Poisson kernel -/

private lemma norm_sq_add_sq_pos {h : ℝ} (hh : 0 < h) (x : Plane) : 0 < ‖x‖ ^ 2 + h ^ 2 := by
  positivity

private lemma inner_plane_eq_sum (x v : Plane) : ⟪x, v⟫ = ∑ i : Fin 2, x i * v i := by
  simp [PiLp.inner_apply, mul_comm]

/-- Spatial Fréchet derivative of `x ↦ p_h(x)` for `h > 0`. -/
theorem hasFDerivAt_poissonKernel {h : ℝ} (hh : 0 < h) (x : Plane) :
    HasFDerivAt (poissonKernel h)
      (∑ i : Fin 2, poissonKernelDx h i x • (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i : Plane →L[ℝ] ℝ))
      x := by
  have hnormsq : HasFDerivAt (fun y : Plane ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    convert ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)) using 1
    · ext y; exact (real_inner_self_eq_norm_sq y).symm
    · ext v; simp [two_mul, real_inner_comm]
  have hbase : HasFDerivAt (fun y : Plane ↦ ‖y‖ ^ 2 + h ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
    hnormsq.add_const (h ^ 2)
  have hrpow : HasFDerivAt (fun y : Plane ↦ (‖y‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2))
      (((-(3 : ℝ) / 2) * (‖x‖ ^ 2 + h ^ 2) ^ ((-(3 : ℝ) / 2) - 1)) •
        ((2 : ℝ) • innerSL ℝ x)) x :=
    hbase.rpow_const (Or.inl (norm_sq_add_sq_pos hh x).ne')
  have hmul := hrpow.const_mul (h / (2 * Real.pi))
  have hfun : (fun y : Plane ↦ (h / (2 * Real.pi)) * (‖y‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2)) =
      poissonKernel h := by
    ext y
    rw [poissonKernel_def, neg_div, Real.rpow_neg (norm_sq_add_sq_pos hh y).le]
    ring
  rw [hfun] at hmul
  convert hmul using 1
  ext v
  simp only [sum_apply, smul_apply, PiLp.proj_apply,
    innerSL_apply_apply, smul_eq_mul, poissonKernelDx_def]
  rw [inner_plane_eq_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow : (‖x‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2 - 1) =
      ((‖x‖ ^ 2 + h ^ 2) ^ ((5 : ℝ) / 2))⁻¹ := by
    rw [show -(3 : ℝ) / 2 - 1 = -((5 : ℝ) / 2) by norm_num,
      Real.rpow_neg (norm_sq_add_sq_pos hh x).le]
  rw [hpow]
  ring

/-- Height derivative `∂_h p_h(x)` for `h > 0`. -/
theorem hasDerivAt_poissonKernel_height {h : ℝ} (hh : 0 < h) (x : Plane) :
    HasDerivAt (fun s : ℝ ↦ poissonKernel s x) (poissonKernelDh h x) h := by
  have hsq : HasDerivAt (fun s : ℝ ↦ ‖x‖ ^ 2 + s ^ 2) (2 * h) h := by
    simpa using ((hasDerivAt_pow 2 h).const_add (‖x‖ ^ 2))
  have hrpow : HasDerivAt (fun s : ℝ ↦ (‖x‖ ^ 2 + s ^ 2) ^ (-(3 : ℝ) / 2))
      (((-(3 : ℝ) / 2) * (‖x‖ ^ 2 + h ^ 2) ^ ((-(3 : ℝ) / 2) - 1)) * (2 * h)) h := by
    convert hsq.rpow_const (Or.inl (norm_sq_add_sq_pos hh x).ne') using 1
    ring
  have hprod := ((hasDerivAt_id h).mul hrpow).const_mul (2 * Real.pi)⁻¹
  dsimp only [Pi.mul_apply, id_eq] at hprod
  have hfun : (fun s : ℝ ↦ (2 * Real.pi)⁻¹ * (s * (‖x‖ ^ 2 + s ^ 2) ^ (-(3 : ℝ) / 2))) =
      fun s : ℝ ↦ poissonKernel s x := by
    ext s
    rw [poissonKernel_def, neg_div, Real.rpow_neg (by positivity)]
    ring
  rw [hfun] at hprod
  convert hprod using 1
  have hpos : 0 < ‖x‖ ^ 2 + h ^ 2 := norm_sq_add_sq_pos hh x
  have hpow5 : (‖x‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2 - 1) =
      ((‖x‖ ^ 2 + h ^ 2) ^ ((5 : ℝ) / 2))⁻¹ := by
    rw [show -(3 : ℝ) / 2 - 1 = -((5 : ℝ) / 2) by norm_num, Real.rpow_neg hpos.le]
  have hpow3 : (‖x‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2) =
      (‖x‖ ^ 2 + h ^ 2) * ((‖x‖ ^ 2 + h ^ 2) ^ ((5 : ℝ) / 2))⁻¹ := by
    rw [← hpow5, ← Real.rpow_one_add' hpos.le (by norm_num)]
    congr 1
    norm_num
  rw [poissonKernelDh_def, hpow5, hpow3]
  ring

private lemma contDiff_norm_sq_add_sq_rpow {h : ℝ} (hh : 0 < h) (p : ℝ) :
    ContDiff ℝ ⊤ (fun x : Plane ↦ (‖x‖ ^ 2 + h ^ 2) ^ p) := by
  have hsq : ContDiff ℝ ⊤ (fun x : Plane ↦ ‖x‖ ^ 2 + h ^ 2) := by
    convert (contDiff_id.inner ℝ contDiff_id).add
      (contDiff_const : ContDiff ℝ ⊤ (fun _ : Plane ↦ h ^ 2)) using 1
    ext x
    simp
  exact hsq.rpow_const_of_ne (fun x ↦ (norm_sq_add_sq_pos hh x).ne')

/-- Smoothness (`C^∞`) of `x ↦ p_h(x)` on `ℝ²` for `h > 0`. -/
theorem contDiff_poissonKernel {h : ℝ} (hh : 0 < h) :
    ContDiff ℝ ⊤ (poissonKernel h) := by
  have hfun : poissonKernel h =
      fun x : Plane ↦ (h / (2 * Real.pi)) * (‖x‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2) := by
    ext x
    rw [poissonKernel_def, neg_div, Real.rpow_neg (norm_sq_add_sq_pos hh x).le]
    ring
  rw [hfun]
  exact contDiff_const.mul (contDiff_norm_sq_add_sq_rpow hh (-(3 : ℝ) / 2))

/-- Smoothness (`C^∞`) of `x ↦ ∂_{x_i} p_h(x)` on `ℝ²` for `h > 0`. -/
theorem contDiff_poissonKernelDx {h : ℝ} (hh : 0 < h) (i : Fin 2) :
    ContDiff ℝ ⊤ (poissonKernelDx h i) := by
  have hfun : poissonKernelDx h i =
      fun x : Plane ↦ (-(3 * h) / (2 * Real.pi)) *
        (x i * (‖x‖ ^ 2 + h ^ 2) ^ (-(5 : ℝ) / 2)) := by
    ext x
    rw [poissonKernelDx_def, show -(5 : ℝ) / 2 = -((5 : ℝ) / 2) by norm_num,
      Real.rpow_neg (norm_sq_add_sq_pos hh x).le]
    ring
  rw [hfun]
  have hcoord : ContDiff ℝ ⊤ (fun x : Plane ↦ x i) :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i : Plane →L[ℝ] ℝ).contDiff
  exact contDiff_const.mul (hcoord.mul (contDiff_norm_sq_add_sq_rpow hh (-(5 : ℝ) / 2)))

/-- Smoothness (`C^∞`) of `x ↦ ∂_h p_h(x)` on `ℝ²` for `h > 0`. -/
theorem contDiff_poissonKernelDh {h : ℝ} (hh : 0 < h) :
    ContDiff ℝ ⊤ (poissonKernelDh h) := by
  have hfun : poissonKernelDh h =
      fun x : Plane ↦ (2 * Real.pi)⁻¹ *
        ((‖x‖ ^ 2 - 2 * h ^ 2) * (‖x‖ ^ 2 + h ^ 2) ^ (-(5 : ℝ) / 2)) := by
    ext x
    rw [poissonKernelDh_def, neg_div, Real.rpow_neg (norm_sq_add_sq_pos hh x).le]
    ring
  rw [hfun]
  have hnum : ContDiff ℝ ⊤ (fun x : Plane ↦ ‖x‖ ^ 2 - 2 * h ^ 2) := by
    convert (contDiff_id.inner ℝ contDiff_id).sub
      (contDiff_const : ContDiff ℝ ⊤ (fun _ : Plane ↦ 2 * h ^ 2)) using 1
    ext x
    simp
  exact contDiff_const.mul (hnum.mul (contDiff_norm_sq_add_sq_rpow hh (-(5 : ℝ) / 2)))

/-! ### 3. Decay bounds, `L¹(ℝ²)` integrability, and `L²(ℝ²)` membership -/

/-- Pointwise radial decay `|p_h(x)| ≤ (h / (2π)) (‖x‖² + h²)^{-3/2}` for `h > 0`. -/
theorem abs_poissonKernel_le {h : ℝ} (hh : 0 < h) (x : Plane) :
    |poissonKernel h x| ≤ (h / (2 * Real.pi)) * (‖x‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2) := by
  rw [abs_of_pos (poissonKernel_pos hh x), poissonKernel_def, neg_div,
    Real.rpow_neg (norm_sq_add_sq_pos hh x).le]
  linarith [show (h / (2 * Real.pi)) * ((‖x‖ ^ 2 + h ^ 2) ^ ((3 : ℝ) / 2))⁻¹ =
      h / (2 * Real.pi * (‖x‖ ^ 2 + h ^ 2) ^ ((3 : ℝ) / 2)) by ring]

/-- Pointwise radial decay `|∂_{x_i} p_h(x)| ≤ (3h / (2π)) (‖x‖² + h²)^{-2}` for `h > 0`. -/
theorem abs_poissonKernelDx_le {h : ℝ} (hh : 0 < h) (i : Fin 2) (x : Plane) :
    |poissonKernelDx h i x| ≤ (3 * h / (2 * Real.pi)) * (‖x‖ ^ 2 + h ^ 2) ^ (-2 : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < ‖x‖ ^ 2 + h ^ 2 := norm_sq_add_sq_pos hh x
  rw [poissonKernelDx_def, abs_div, abs_neg, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hh,
    abs_of_pos (by positivity : 0 < 2 * Real.pi * (‖x‖ ^ 2 + h ^ 2) ^ ((5 : ℝ) / 2))]
  have hxi : |x i| ≤ (‖x‖ ^ 2 + h ^ 2) ^ ((1 : ℝ) / 2) := by
    have h1 : |x i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have h2 : ‖x‖ ≤ √(‖x‖ ^ 2 + h ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg h])
    rw [← Real.sqrt_eq_rpow]
    exact h1.trans h2
  calc 3 * h * |x i| / (2 * Real.pi * (‖x‖ ^ 2 + h ^ 2) ^ ((5 : ℝ) / 2))
    _ ≤ 3 * h * (‖x‖ ^ 2 + h ^ 2) ^ ((1 : ℝ) / 2) /
          (2 * Real.pi * (‖x‖ ^ 2 + h ^ 2) ^ ((5 : ℝ) / 2)) := by gcongr
    _ = (3 * h / (2 * Real.pi)) * (‖x‖ ^ 2 + h ^ 2) ^ (-2 : ℝ) := by
        have hpow : (‖x‖ ^ 2 + h ^ 2) ^ ((5 : ℝ) / 2) =
            (‖x‖ ^ 2 + h ^ 2) ^ ((1 : ℝ) / 2) * (‖x‖ ^ 2 + h ^ 2) ^ (2 : ℝ) := by
          rw [← Real.rpow_add hpos]
          congr 1
          norm_num
        rw [hpow, Real.rpow_neg hpos.le]
        have hhalf : (‖x‖ ^ 2 + h ^ 2) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
        field_simp [hhalf, hpi.ne']

/-- Pointwise radial decay `|∂_h p_h(x)| ≤ (1 / π) (‖x‖² + h²)^{-3/2}` for `h > 0`. -/
theorem abs_poissonKernelDh_le {h : ℝ} (hh : 0 < h) (x : Plane) :
    |poissonKernelDh h x| ≤ (1 / Real.pi) * (‖x‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < ‖x‖ ^ 2 + h ^ 2 := norm_sq_add_sq_pos hh x
  rw [poissonKernelDh_def, abs_div,
    abs_of_pos (by positivity : 0 < 2 * Real.pi * (‖x‖ ^ 2 + h ^ 2) ^ ((5 : ℝ) / 2))]
  have hnum : |‖x‖ ^ 2 - 2 * h ^ 2| ≤ 2 * (‖x‖ ^ 2 + h ^ 2) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ‖x‖, sq_nonneg h]
  calc |‖x‖ ^ 2 - 2 * h ^ 2| / (2 * Real.pi * (‖x‖ ^ 2 + h ^ 2) ^ ((5 : ℝ) / 2))
    _ ≤ 2 * (‖x‖ ^ 2 + h ^ 2) / (2 * Real.pi * (‖x‖ ^ 2 + h ^ 2) ^ ((5 : ℝ) / 2)) := by
        gcongr
    _ = (1 / Real.pi) * (‖x‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2) := by
        have hpow : (‖x‖ ^ 2 + h ^ 2) ^ ((5 : ℝ) / 2) =
            (‖x‖ ^ 2 + h ^ 2) * (‖x‖ ^ 2 + h ^ 2) ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_one_add' hpos.le (by norm_num)]
          congr 1
          norm_num
        rw [hpow, neg_div, Real.rpow_neg hpos.le]
        have hne : ‖x‖ ^ 2 + h ^ 2 ≠ 0 := hpos.ne'
        field_simp [hne, hpi.ne']

private lemma integrable_norm_sq_add_sq_rpow {h r : ℝ} (hh : 0 < h) (hr : 2 < r) :
    Integrable (fun x : Plane ↦ (‖x‖ ^ 2 + h ^ 2) ^ (-r / 2)) volume := by
  have hcomm : (fun x : Plane ↦ (‖x‖ ^ 2 + h ^ 2) ^ (-r / 2)) =
      fun x : Plane ↦ (h ^ 2 + ‖x‖ ^ 2) ^ (-r / 2) := by
    ext x
    rw [add_comm]
  rw [hcomm]
  exact TauCeti.integrable_rpow_neg_sq_add_norm_sq volume hh.ne' (by simpa using hr)

private lemma memLp_two_norm_sq_add_sq_rpow {h r : ℝ} (hh : 0 < h) (hr : 1 < r) :
    MemLp (fun x : Plane ↦ (‖x‖ ^ 2 + h ^ 2) ^ (-r / 2)) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm
    ((contDiff_norm_sq_add_sq_rpow hh (-r / 2)).continuous.aestronglyMeasurable)]
  have hsq : (fun x : Plane ↦ ‖(‖x‖ ^ 2 + h ^ 2) ^ (-r / 2)‖ ^ 2) =
      fun x : Plane ↦ (‖x‖ ^ 2 + h ^ 2) ^ (-(2 * r) / 2) := by
    ext x
    have hpos : 0 < ‖x‖ ^ 2 + h ^ 2 := norm_sq_add_sq_pos hh x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.rpow_natCast,
      ← Real.rpow_mul hpos.le]
    congr 1
    push_cast
    ring
  rw [hsq]
  exact integrable_norm_sq_add_sq_rpow hh (by linarith)

/-- Integrability of `x ↦ p_h(x)` on `ℝ²` for `h > 0`. -/
theorem integrable_poissonKernel {h : ℝ} (hh : 0 < h) :
    Integrable (poissonKernel h) volume := by
  refine ((integrable_norm_sq_add_sq_rpow hh (by norm_num : (2 : ℝ) < 3)).const_mul
    (h / (2 * Real.pi))).mono' (contDiff_poissonKernel hh).continuous.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_poissonKernel_le hh x

/-- Integrability of `x ↦ ∂_{x_i} p_h(x)` on `ℝ²` for `h > 0`. -/
theorem integrable_poissonKernelDx {h : ℝ} (hh : 0 < h) (i : Fin 2) :
    Integrable (poissonKernelDx h i) volume := by
  have hint : Integrable (fun x : Plane ↦ (‖x‖ ^ 2 + h ^ 2) ^ (-2 : ℝ)) volume := by
    simpa [show -(4 : ℝ) / 2 = -2 by norm_num] using
      integrable_norm_sq_add_sq_rpow hh (by norm_num : (2 : ℝ) < 4)
  refine (hint.const_mul (3 * h / (2 * Real.pi))).mono'
    (contDiff_poissonKernelDx hh i).continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_poissonKernelDx_le hh i x

/-- Integrability of `x ↦ ∂_h p_h(x)` on `ℝ²` for `h > 0`. -/
theorem integrable_poissonKernelDh {h : ℝ} (hh : 0 < h) :
    Integrable (poissonKernelDh h) volume := by
  refine ((integrable_norm_sq_add_sq_rpow hh (by norm_num : (2 : ℝ) < 3)).const_mul
    (1 / Real.pi)).mono' (contDiff_poissonKernelDh hh).continuous.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_poissonKernelDh_le hh x

/-- Square-integrability `p_h ∈ L²(ℝ²)` for `h > 0`. -/
theorem memLp_poissonKernel {h : ℝ} (hh : 0 < h) :
    MemLp (poissonKernel h) 2 volume := by
  refine ((memLp_two_norm_sq_add_sq_rpow hh (by norm_num : (1 : ℝ) < 3)).const_mul
    (h / (2 * Real.pi))).of_le_mul (c := 1)
    (contDiff_poissonKernel hh).continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  simpa [Real.norm_eq_abs, abs_of_pos hh,
    abs_of_pos (Real.rpow_pos_of_pos (norm_sq_add_sq_pos hh x) _)] using abs_poissonKernel_le hh x

/-- Square-integrability `∂_{x_i} p_h ∈ L²(ℝ²)` for `h > 0`. -/
theorem memLp_poissonKernelDx {h : ℝ} (hh : 0 < h) (i : Fin 2) :
    MemLp (poissonKernelDx h i) 2 volume := by
  have hmem : MemLp (fun x : Plane ↦ (‖x‖ ^ 2 + h ^ 2) ^ (-2 : ℝ)) 2 volume := by
    simpa [show -(4 : ℝ) / 2 = -2 by norm_num] using
      memLp_two_norm_sq_add_sq_rpow hh (by norm_num : (1 : ℝ) < 4)
  refine (hmem.const_mul (3 * h / (2 * Real.pi))).of_le_mul (c := 1)
    (contDiff_poissonKernelDx hh i).continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  simpa [Real.norm_eq_abs, abs_of_pos hh] using abs_poissonKernelDx_le hh i x

/-- Square-integrability `∂_h p_h ∈ L²(ℝ²)` for `h > 0`. -/
theorem memLp_poissonKernelDh {h : ℝ} (hh : 0 < h) :
    MemLp (poissonKernelDh h) 2 volume := by
  refine ((memLp_two_norm_sq_add_sq_rpow hh (by norm_num : (1 : ℝ) < 3)).const_mul
    (1 / Real.pi)).of_le_mul (c := 1)
    (contDiff_poissonKernelDh hh).continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  simpa [Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (norm_sq_add_sq_pos hh x) _)] using abs_poissonKernelDh_le hh x

/-- Square-integrability of `t ↦ ∂_{x_i} p_h(x - t)` on `ℝ²` for `h > 0`. -/
theorem memLp_poissonKernelDx_sub {h : ℝ} (hh : 0 < h) (i : Fin 2) (x : Plane) :
    MemLp (fun t : Plane ↦ poissonKernelDx h i (x - t)) 2 volume :=
  (memLp_poissonKernelDx hh i).comp_measurePreserving (volume.measurePreserving_sub_left x)

/-- Square-integrability of `t ↦ ∂_h p_h(x - t)` on `ℝ²` for `h > 0`. -/
theorem memLp_poissonKernelDh_sub {h : ℝ} (hh : 0 < h) (x : Plane) :
    MemLp (fun t : Plane ↦ poissonKernelDh h (x - t)) 2 volume :=
  (memLp_poissonKernelDh hh).comp_measurePreserving (volume.measurePreserving_sub_left x)

/-- Integrability of `t ↦ ∂_{x_i} p_h(x - t) * M(t)` for `M ∈ L²(ℝ²)` and `h > 0`. -/
theorem integrable_poissonKernelDx_mul_of_memLp {h : ℝ} (hh : 0 < h) (i : Fin 2)
    {M : Plane → ℝ} (hM : MemLp M 2 volume) (x : Plane) :
    Integrable (fun t : Plane ↦ poissonKernelDx h i (x - t) * M t) volume :=
  (memLp_poissonKernelDx_sub hh i x).integrable_mul hM

/-- Integrability of `t ↦ ∂_h p_h(x - t) * M(t)` for `M ∈ L²(ℝ²)` and `h > 0`. -/
theorem integrable_poissonKernelDh_mul_of_memLp {h : ℝ} (hh : 0 < h)
    {M : Plane → ℝ} (hM : MemLp M 2 volume) (x : Plane) :
    Integrable (fun t : Plane ↦ poissonKernelDh h (x - t) * M t) volume :=
  (memLp_poissonKernelDh_sub hh x).integrable_mul hM

theorem integrable_bracket_inv_sq_mul {h : ℝ} (hh : 0 < h) (x₀ : Plane)
    {M : Plane → ℝ} (hM : MemLp M 2 volume) :
    Integrable (fun t : Plane ↦ (‖x₀ - t‖ ^ 2 + h ^ 2) ^ (-2 : ℝ) * ‖M t‖) volume := by
  have hmem : MemLp (fun t : Plane ↦ (‖x₀ - t‖ ^ 2 + h ^ 2) ^ (-2 : ℝ)) 2 volume := by
    have h0 : MemLp (fun t : Plane ↦ (‖t‖ ^ 2 + h ^ 2) ^ (-2 : ℝ)) 2 volume := by
      simpa [show -(4 : ℝ) / 2 = -2 by norm_num] using
        memLp_two_norm_sq_add_sq_rpow hh (by norm_num : (1 : ℝ) < 4)
    exact h0.comp_measurePreserving (volume.measurePreserving_sub_left x₀)
  exact hmem.integrable_mul hM.norm

theorem integrable_bracket_inv_three_halves_mul {h : ℝ} (hh : 0 < h) (x₀ : Plane)
    {M : Plane → ℝ} (hM : MemLp M 2 volume) :
    Integrable (fun t : Plane ↦ (‖x₀ - t‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2) * ‖M t‖) volume := by
  have hmem : MemLp (fun t : Plane ↦ (‖x₀ - t‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2)) 2 volume := by
    have h0 : MemLp (fun t : Plane ↦ (‖t‖ ^ 2 + h ^ 2) ^ (-(3 : ℝ) / 2)) 2 volume :=
      memLp_two_norm_sq_add_sq_rpow hh (by norm_num : (1 : ℝ) < 3)
    exact h0.comp_measurePreserving (volume.measurePreserving_sub_left x₀)
  exact hmem.integrable_mul hM.norm


end Papers.arxiv_2411_09331
