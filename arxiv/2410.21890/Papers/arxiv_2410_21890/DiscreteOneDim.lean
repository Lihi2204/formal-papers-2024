module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Kai Hinzmann, Siegfried
   Müller, and Ferdinand Thein, "Numerical Boundary Control of Multi-Dimensional Hyperbolic
   Equations", arXiv:2410.21890 (v1), https://arxiv.org/abs/2410.21890. Original paper copyright
   (c) 2024 Michael Herty, Kai Hinzmann, Siegfried Müller, and Ferdinand Thein, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# One-Dimensional Finite-Volume Boundary Control and Discrete Lyapunov Residuals

This module formalizes the one-dimensional scalar advection initial-boundary value problem, its
uniform 3-point viscous finite-volume discretization with ghost-cell boundary feedback control,
monotonicity and discrete maximum-principle bounds under the CFL condition, and Parts I–II of the
discrete Lyapunov decay analysis (including the six-term discrete residual definitions) of Herty,
Hinzmann, Müller, and Thein (`arXiv:2410.21890v1`, Sections 3.1 and 4.1). The Part III–IV Taylor
remainder theorems, exponential decay bounds, and Section 4.1 benchmark live in
`Papers.arxiv_2410_21890.DiscreteOneDimDecay`.

## Main declarations

* `Papers.arxiv_2410_21890.inflowBoundary1D`, `Papers.arxiv_2410_21890.solvesScalarIBVP1D`:
  continuous 1D scalar advection IBVP on `[aBar, bBar]` with inflow Dirichlet boundary control.
* `Papers.arxiv_2410_21890.gridDx`, `Papers.arxiv_2410_21890.iface`,
  `Papers.arxiv_2410_21890.cellCenter1D`, `Papers.arxiv_2410_21890.cellAvg1D`: uniform 1D mesh
  geometry (including ghost cells `0` and `M + 1`) and initial cell averages.
* `Papers.arxiv_2410_21890.threePointStep`, `Papers.arxiv_2410_21890.applyGhostCells1D`,
  `Papers.arxiv_2410_21890.runThreePoint1D`,
  `Papers.arxiv_2410_21890.runThreePointFeedback1D`: 3-point viscous finite-volume evolution with
  inflow control and constant outflow ghost extension.
* `Papers.arxiv_2410_21890.runThreePoint1D_step_min_max`,
  `Papers.arxiv_2410_21890.runThreePoint1D_bounded`: convex-combination monotonicity and discrete
  maximum principle under `|a * lam| ≤ q ≤ 1`.
* `Papers.arxiv_2410_21890.expWeight1D`, `Papers.arxiv_2410_21890.discLyapunov1D`:
  midpoint-discretized exponentially weighted `L²` Lyapunov functional.
* `Papers.arxiv_2410_21890.res1OneDim`, `Papers.arxiv_2410_21890.resEOneDim`,
  `Papers.arxiv_2410_21890.res2OneDim`, `Papers.arxiv_2410_21890.resUOneDim`,
  `Papers.arxiv_2410_21890.res0OneDim`, `Papers.arxiv_2410_21890.resE1OneDim`,
  `Papers.arxiv_2410_21890.resE2OneDim`, `Papers.arxiv_2410_21890.resTotal1D`: exact discrete
  residuals from Parts I–III of the Lyapunov decay analysis.
* `Papers.arxiv_2410_21890.discLyapunov1D_diff_part1`,
  `Papers.arxiv_2410_21890.discLyapunov1D_diff_le_part2`,
  `Papers.arxiv_2410_21890.discLyapunov1D_diff_eq_part2`: Parts I–II of the discrete Lyapunov
  decay proof.

## Source correspondence

* `\label{prob:IBVP-scalar-1D}`, `\label{1D_IBVP}` (`\label{1D_IBVP_A}`–`\label{1D_IBVP_C}`):
  `Papers.arxiv_2410_21890.inflowBoundary1D`, `Papers.arxiv_2410_21890.solvesScalarIBVP1D`,
  `Papers.arxiv_2410_21890.solvesScalarIBVP1D_traveling_wave`.
* `\label{discr_inital_data}` and 1D mesh definitions (`lines 853–902`):
  `Papers.arxiv_2410_21890.gridDx`, `Papers.arxiv_2410_21890.iface`,
  `Papers.arxiv_2410_21890.cellCenter1D`, `Papers.arxiv_2410_21890.cellAvg1D`.
* `\label{3point_scheme}`, and boundedness remark
  (`lines 776–779`): `Papers.arxiv_2410_21890.threePointStep`,
  `Papers.arxiv_2410_21890.runThreePoint1D`,
  `Papers.arxiv_2410_21890.runThreePoint1D_step_min_max`,
  `Papers.arxiv_2410_21890.runThreePoint1D_bounded`.
* `\label{disc_Lyapunov}`: `Papers.arxiv_2410_21890.expWeight1D`,
  `Papers.arxiv_2410_21890.discLyapunov1D`.
* `\label{Bed_BC_discr}`, `\label{Bed_u_discr}`:
  `Papers.arxiv_2410_21890.ghostBoundaryCond1D`,
  `Papers.arxiv_2410_21890.controlDissipationLe1D`,
  `Papers.arxiv_2410_21890.controlDissipationEq1D`.
* Part I: `Papers.arxiv_2410_21890.res1OneDim`,
  `Papers.arxiv_2410_21890.discLyapunov1D_diff_part1`.
* Part II:
  `Papers.arxiv_2410_21890.centralDiffFlux1D`, `Papers.arxiv_2410_21890.resEOneDim`,
  `Papers.arxiv_2410_21890.res2OneDim`, `Papers.arxiv_2410_21890.resUOneDim`,
  `Papers.arxiv_2410_21890.discLyapunov1D_diff_le_part2`.
* Part III residual pieces:
  `Papers.arxiv_2410_21890.res0OneDim`, `Papers.arxiv_2410_21890.resE1OneDim`,
  `Papers.arxiv_2410_21890.resE2OneDim`, `Papers.arxiv_2410_21890.resTotal1D`,
  `Papers.arxiv_2410_21890.res2OneDim_eq_second_diff`.

## Formalization Notes

None in this module; see `DiscreteOneDimDecay.lean` and `README.md#formalization-notes` for Section
4.1 (`lines
1329–1330`).
-/

@[expose] public section

namespace Papers.arxiv_2410_21890

open MeasureTheory Set

noncomputable section

/-! ### 1. One-Dimensional Continuous Scalar IBVP -/

/-- Inflow boundary `Γ⁻` of the compact interval `[aBar, bBar]` for scalar advection velocity `a`:
`{aBar}` when `0 < a`, `{bBar}` when `a < 0`, and `∅` when `a = 0`. -/
def inflowBoundary1D (aBar bBar a : ℝ) : Set ℝ :=
  if 0 < a then {aBar} else if a < 0 then {bBar} else ∅

@[simp]
theorem inflowBoundary1D_of_pos (aBar bBar : ℝ) {a : ℝ} (ha : 0 < a) :
    inflowBoundary1D aBar bBar a = {aBar} := by
  simp [inflowBoundary1D, ha]

@[simp]
theorem inflowBoundary1D_of_neg (aBar bBar : ℝ) {a : ℝ} (ha : a < 0) :
    inflowBoundary1D aBar bBar a = {bBar} := by
  have hna : ¬ 0 < a := not_lt.mpr ha.le
  simp [inflowBoundary1D, hna, ha]

/-- Classical solution predicate for the one-dimensional linear advection initial-boundary value
problem `∂_t w + a ∂_x w = 0` on `[0, T) × [aBar, bBar]` with initial profile `w(0, x) = w₀(x)` on
`[aBar, bBar]` and inflow boundary condition `w(t, x) = u(t, x)` on `[0, T) × Γ⁻`. -/
def solvesScalarIBVP1D (aBar bBar T a : ℝ) (w₀ : ℝ → ℝ) (u w : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Ico 0 T, ∀ x ∈ Icc aBar bBar,
    DifferentiableAt ℝ (fun s ↦ w s x) t ∧
    DifferentiableWithinAt ℝ (fun y ↦ w t y) (Icc aBar bBar) x ∧
    deriv (fun s ↦ w s x) t + a * derivWithin (fun y ↦ w t y) (Icc aBar bBar) x = 0) ∧
  (∀ x ∈ Icc aBar bBar, w 0 x = w₀ x) ∧
  (∀ t ∈ Ico 0 T, ∀ x ∈ inflowBoundary1D aBar bBar a, w t x = u t x)

@[simp]
theorem solvesScalarIBVP1D_iff (aBar bBar T a : ℝ) (w₀ : ℝ → ℝ) (u w : ℝ → ℝ → ℝ) :
    solvesScalarIBVP1D aBar bBar T a w₀ u w ↔
      (∀ t ∈ Ico 0 T, ∀ x ∈ Icc aBar bBar,
        DifferentiableAt ℝ (fun s ↦ w s x) t ∧
        DifferentiableWithinAt ℝ (fun y ↦ w t y) (Icc aBar bBar) x ∧
        deriv (fun s ↦ w s x) t + a * derivWithin (fun y ↦ w t y) (Icc aBar bBar) x = 0) ∧
      (∀ x ∈ Icc aBar bBar, w 0 x = w₀ x) ∧
      (∀ t ∈ Ico 0 T, ∀ x ∈ inflowBoundary1D aBar bBar a, w t x = u t x) :=
  Iff.rfl

/-- Any globally differentiable profile `f : ℝ → ℝ` generates a smooth traveling-wave solution
`w(t, x) = f(x - a t)` to the 1D scalar advection IBVP on `[aBar, bBar]` when paired with inflow
trace `u(t, x) = f(x - a t)`. -/
theorem solvesScalarIBVP1D_traveling_wave {aBar bBar : ℝ} (hab : aBar < bBar) (T a : ℝ)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    solvesScalarIBVP1D aBar bBar T a f (fun t x ↦ f (x - a * t)) (fun t x ↦ f (x - a * t)) := by
  have hu : UniqueDiffOn ℝ (Icc aBar bBar) := uniqueDiffOn_Icc hab
  refine ⟨fun t _ x hx ↦ ?_, fun x _ ↦ by simp, fun t _ x _ ↦ rfl⟩
  have hdt : HasDerivAt (fun s ↦ f (x - a * s)) (deriv f (x - a * t) * (-a)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (-a) * s + x) (-a) t := by
      have h := ((hasDerivAt_id t).const_mul (-a)).add_const x
      rwa [mul_one] at h
    have hlin : HasDerivAt (fun s ↦ x - a * s) (-a) t :=
      h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by ring)
    exact (hf (x - a * t)).hasDerivAt.comp t hlin
  have hdx : HasDerivWithinAt (fun y ↦ f (y - a * t)) (deriv f (x - a * t)) (Icc aBar bBar) x := by
    have hlin : HasDerivAt (fun y ↦ y - a * t) 1 x := (hasDerivAt_id x).sub_const (a * t)
    have hcomp := (hf (x - a * t)).hasDerivAt.comp x hlin
    rw [mul_one] at hcomp
    exact hcomp.hasDerivWithinAt
  refine ⟨hdt.differentiableAt, hdx.differentiableWithinAt, ?_⟩
  rw [hdt.deriv, hdx.derivWithin (hu x hx)]
  ring

/-! ### 2. Uniform 1D Finite-Volume Grid and Cell Averages -/

/-- Uniform spatial mesh width `Δx = (bBar - aBar) / M` for `M` interior finite-volume cells. -/
def gridDx (aBar bBar : ℝ) (M : ℕ) : ℝ :=
  (bBar - aBar) / (M : ℝ)

/-- On a non-degenerate interval `aBar < bBar` with `0 < M` cells, the mesh width `Δx` is
strictly positive. -/
theorem gridDx_pos {aBar bBar : ℝ} {M : ℕ} (hab : aBar < bBar) (hM : 0 < M) :
    0 < gridDx aBar bBar M :=
  div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hM)

/-- On a non-degenerate interval `aBar < bBar` with `0 < M` cells, the mesh width `Δx` is
nonzero. -/
theorem gridDx_ne_zero {aBar bBar : ℝ} {M : ℕ} (hab : aBar < bBar) (hM : 0 < M) :
    gridDx aBar bBar M ≠ 0 :=
  (gridDx_pos hab hM).ne'

/-- Cell-interface coordinate `x_{j - 1/2} = aBar + (j - 1) Δx`, so `x_{1/2} = aBar` at `j = 1`
and `x_{M + 1/2} = bBar` at `j = M + 1`. -/
def iface (aBar bBar : ℝ) (M j : ℕ) : ℝ :=
  aBar + ((j : ℝ) - 1) * gridDx aBar bBar M

@[simp]
theorem iface_one (aBar bBar : ℝ) (M : ℕ) :
    iface aBar bBar M 1 = aBar := by
  simp [iface]

/-- For `0 < M`, the right domain boundary coincides with interface `M + 1`:
`x_{M + 1/2} = bBar`. -/
theorem iface_succ_M (aBar bBar : ℝ) {M : ℕ} (hM : 0 < M) :
    iface aBar bBar M (M + 1) = bBar := by
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [iface, gridDx, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, mul_div_cancel₀ _ hMr]
  ring

@[simp]
theorem iface_succ_sub (aBar bBar : ℝ) (M j : ℕ) :
    iface aBar bBar M (j + 1) - iface aBar bBar M j = gridDx aBar bBar M := by
  simp only [iface, Nat.cast_add, Nat.cast_one]
  ring

/-- Cell-center coordinate `x_j = (x_{j - 1/2} + x_{j + 1/2}) / 2 = aBar + (j - 1/2) Δx` for
interior cells `1 ≤ j ≤ M` and boundary ghost cells `j = 0` and `j = M + 1`. -/
def cellCenter1D (aBar bBar : ℝ) (M j : ℕ) : ℝ :=
  (iface aBar bBar M j + iface aBar bBar M (j + 1)) / 2

/-- Explicit midpoint representation `x_j = aBar + (j - 1/2) Δx`. -/
theorem cellCenter1D_eq_add_sub_half (aBar bBar : ℝ) (M j : ℕ) :
    cellCenter1D aBar bBar M j = aBar + ((j : ℝ) - 1 / 2) * gridDx aBar bBar M := by
  simp only [cellCenter1D, iface, Nat.cast_add, Nat.cast_one]
  ring

/-- Left ghost-cell center `x_0 = aBar - Δx / 2`. -/
theorem cellCenter1D_zero (aBar bBar : ℝ) (M : ℕ) :
    cellCenter1D aBar bBar M 0 = aBar - gridDx aBar bBar M / 2 := by
  rw [cellCenter1D_eq_add_sub_half]
  simp
  ring

/-- Right ghost-cell center `x_{M+1} = bBar + Δx / 2` when `0 < M`. -/
theorem cellCenter1D_succ_M (aBar bBar : ℝ) {M : ℕ} (hM : 0 < M) :
    cellCenter1D aBar bBar M (M + 1) = bBar + gridDx aBar bBar M / 2 := by
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [cellCenter1D_eq_add_sub_half, gridDx, Nat.cast_add, Nat.cast_one]
  field_simp [hMr]
  ring

@[simp]
theorem cellCenter1D_succ_sub (aBar bBar : ℝ) (M j : ℕ) :
    cellCenter1D aBar bBar M (j + 1) - cellCenter1D aBar bBar M j = gridDx aBar bBar M := by
  simp only [cellCenter1D_eq_add_sub_half, Nat.cast_add, Nat.cast_one]
  ring

/-- Cell centers are strictly increasing in the cell index when `aBar < bBar` and `0 < M`. -/
theorem cellCenter1D_strictMono {aBar bBar : ℝ} {M : ℕ} (hab : aBar < bBar) (hM : 0 < M) :
    StrictMono (cellCenter1D aBar bBar M) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have hpos := gridDx_pos hab hM
  linarith [cellCenter1D_succ_sub aBar bBar M j]

/-- Monotonicity of cell centers with respect to `≤` when `aBar < bBar` and `0 < M`. -/
theorem cellCenter1D_le_of_le {aBar bBar : ℝ} {M i j : ℕ} (hab : aBar < bBar) (hM : 0 < M)
    (hij : i ≤ j) :
    cellCenter1D aBar bBar M i ≤ cellCenter1D aBar bBar M j :=
  (cellCenter1D_strictMono hab hM).monotone hij

/-- Initial finite-volume cell average `w_j^0 = (Δx)⁻¹ ∫_{x_{j-1/2}}^{x_{j+1/2}} w₀(x) dx`. -/
def cellAvg1D (aBar bBar : ℝ) (M : ℕ) (w₀ : ℝ → ℝ) (j : ℕ) : ℝ :=
  (gridDx aBar bBar M)⁻¹ * ∫ x in iface aBar bBar M j..iface aBar bBar M (j + 1), w₀ x

/-- Cell averaging reproduces constant profiles exactly when `aBar < bBar` and `0 < M`. -/
theorem cellAvg1D_const {aBar bBar : ℝ} {M : ℕ} (hab : aBar < bBar) (hM : 0 < M) (c : ℝ)
    (j : ℕ) :
    cellAvg1D aBar bBar M (fun _ ↦ c) j = c := by
  rw [cellAvg1D, intervalIntegral.integral_const, smul_eq_mul, iface_succ_sub]
  exact inv_mul_cancel_left₀ (gridDx_ne_zero hab hM) c

/-- Cell averages preserve pointwise bounds `B_lo ≤ w₀(x) ≤ B_hi` on `[x_{j-1/2}, x_{j+1/2}]`. -/
theorem cellAvg1D_mem_Icc {aBar bBar B_lo B_hi : ℝ} {M j : ℕ} {w₀ : ℝ → ℝ}
    (hab : aBar < bBar) (hM : 0 < M)
    (hint : IntervalIntegrable w₀ volume (iface aBar bBar M j) (iface aBar bBar M (j + 1)))
    (hbnd : ∀ x ∈ Icc (iface aBar bBar M j) (iface aBar bBar M (j + 1)),
      w₀ x ∈ Icc B_lo B_hi) :
    cellAvg1D aBar bBar M w₀ j ∈ Icc B_lo B_hi := by
  have hdx : 0 < gridDx aBar bBar M := gridDx_pos hab hM
  have hij : iface aBar bBar M j ≤ iface aBar bBar M (j + 1) := by
    linarith [iface_succ_sub aBar bBar M j]
  have hlo_int :
      B_lo * gridDx aBar bBar M ≤
        ∫ x in iface aBar bBar M j..iface aBar bBar M (j + 1), w₀ x := by
    have h1 := intervalIntegral.integral_mono_on hij intervalIntegrable_const hint
      fun x hx ↦ (hbnd x hx).1
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
  have hhi_int :
      (∫ x in iface aBar bBar M j..iface aBar bBar M (j + 1), w₀ x) ≤
        B_hi * gridDx aBar bBar M := by
    have h2 := intervalIntegral.integral_mono_on hij hint intervalIntegrable_const
      fun x hx ↦ (hbnd x hx).2
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h2
  rw [cellAvg1D, mem_Icc]
  constructor
  · have := mul_le_mul_of_nonneg_left hlo_int (inv_nonneg.mpr hdx.le)
    rwa [mul_comm B_lo, inv_mul_cancel_left₀ hdx.ne'] at this
  · have := mul_le_mul_of_nonneg_left hhi_int (inv_nonneg.mpr hdx.le)
    rwa [mul_comm B_hi, inv_mul_cancel_left₀ hdx.ne'] at this

/-! ### 3. Three-Point Viscous Scheme, Trajectory, and Discrete Maximum Principle -/

/-- One-step 3-point finite-volume update in viscous form:
`w_j - (a λ / 2) (w_{j+1} - w_{j-1}) + (q / 2) (w_{j-1} - 2 w_j + w_{j+1})`. -/
def threePointStep (lam a q : ℝ) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  w j - (a * lam / 2) * (w (j + 1) - w (j - 1)) +
    (q / 2) * (w (j - 1) - 2 * w j + w (j + 1))

/-- Convex-combination rewrite of the 3-point viscous update with weights `(q + a λ) / 2`,
`1 - q`, and `(q - a λ) / 2`. -/
theorem threePointStep_eq_convex_comb (lam a q : ℝ) (w : ℕ → ℝ) (j : ℕ) :
    threePointStep lam a q w j =
      ((q + a * lam) / 2) * w (j - 1) + (1 - q) * w j + ((q - a * lam) / 2) * w (j + 1) := by
  rw [threePointStep]
  ring

/-- Monotonicity of `threePointStep`: when `|a * lam| ≤ q` and `q ≤ 1`, the updated value lies in
`[B_lo, B_hi]` whenever the three stencil inputs lie in `[B_lo, B_hi]`. -/
theorem threePointStep_mem_Icc {lam a q B_lo B_hi : ℝ} {w : ℕ → ℝ} {j : ℕ}
    (hcfl : |a * lam| ≤ q) (hq : q ≤ 1)
    (hjm1 : w (j - 1) ∈ Icc B_lo B_hi) (hj : w j ∈ Icc B_lo B_hi)
    (hjp1 : w (j + 1) ∈ Icc B_lo B_hi) :
    threePointStep lam a q w j ∈ Icc B_lo B_hi := by
  rcases abs_le.mp hcfl with ⟨hl, hr⟩
  rw [threePointStep_eq_convex_comb, mem_Icc]
  exact ⟨by nlinarith [hjm1.1, hj.1, hjp1.1], by nlinarith [hjm1.2, hj.2, hjp1.2]⟩

/-- Populates ghost cells `0` and `M + 1` around an interior profile `wInt` using inflow control
`uVal` (`w_0 = uVal` and `w_{M+1} = wInt M` when `0 < a`; `w_0 = wInt 1` and `w_{M+1} = uVal`
otherwise). -/
def applyGhostCells1D (M : ℕ) (a uVal : ℝ) (wInt : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then (if 0 < a then uVal else wInt 1)
  else if j ≤ M then wInt j
  else (if 0 < a then wInt M else uVal)

@[simp]
theorem applyGhostCells1D_zero (M : ℕ) (a uVal : ℝ) (wInt : ℕ → ℝ) :
    applyGhostCells1D M a uVal wInt 0 = if 0 < a then uVal else wInt 1 := by
  simp [applyGhostCells1D]

/-- On interior cells `1 ≤ j ≤ M`, `applyGhostCells1D` returns `wInt j` unchanged. -/
theorem applyGhostCells1D_of_mem_Icc {M j : ℕ} (hj : j ∈ Finset.Icc 1 M) (a uVal : ℝ)
    (wInt : ℕ → ℝ) :
    applyGhostCells1D M a uVal wInt j = wInt j := by
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjM⟩
  have hj0 : j ≠ 0 := by omega
  simp [applyGhostCells1D, hj0, hjM]

@[simp]
theorem applyGhostCells1D_succ_M (M : ℕ) (a uVal : ℝ) (wInt : ℕ → ℝ) :
    applyGhostCells1D M a uVal wInt (M + 1) = if 0 < a then wInt M else uVal := by
  have hnle : ¬ M + 1 ≤ M := Nat.not_succ_le_self M
  simp [applyGhostCells1D, hnle]

/-- Recursive interior state sequence for the 3-point finite-volume scheme with control sequence
`u : ℕ → ℝ`. -/
def runThreePointInt1D (M : ℕ) (lam a q : ℝ) (wInit u : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => wInit
  | n + 1 =>
    threePointStep lam a q
      (applyGhostCells1D M a (u n) (runThreePointInt1D M lam a q wInit u n))

/-- Full space-time trajectory `w : ℕ → ℕ → ℝ` (including ghost cells `0` and `M + 1`) generated
by the 1D 3-point viscous scheme from initial interior profile `wInit` and inflow control sequence
`u : ℕ → ℝ`. -/
def runThreePoint1D (M : ℕ) (lam a q : ℝ) (wInit u : ℕ → ℝ) (n j : ℕ) : ℝ :=
  applyGhostCells1D M a (u n) (runThreePointInt1D M lam a q wInit u n) j

/-- At `n = 0`, `runThreePoint1D` agrees with `wInit` on all interior cells `1 ≤ j ≤ M`. -/
theorem runThreePoint1D_zero_of_mem_Icc {M j : ℕ} (hj : j ∈ Finset.Icc 1 M) (lam a q : ℝ)
    (wInit u : ℕ → ℝ) :
    runThreePoint1D M lam a q wInit u 0 j = wInit j :=
  applyGhostCells1D_of_mem_Icc hj a (u 0) wInit

/-- Interior recurrence: on `1 ≤ j ≤ M`, `runThreePoint1D` evolves by `threePointStep` applied to
the full ghost-extended profile at step `n`. -/
theorem runThreePoint1D_succ_of_mem_Icc {M j : ℕ} (hj : j ∈ Finset.Icc 1 M) (lam a q : ℝ)
    (wInit u : ℕ → ℝ) (n : ℕ) :
    runThreePoint1D M lam a q wInit u (n + 1) j =
      threePointStep lam a q (runThreePoint1D M lam a q wInit u n) j := by
  rw [runThreePoint1D, applyGhostCells1D_of_mem_Icc hj]
  rfl

/-- Left ghost cell for positive velocity `0 < a`: `w_0^n = u^n`. -/
theorem runThreePoint1D_zero_pos (M : ℕ) (lam : ℝ) {a : ℝ} (ha : 0 < a) (q : ℝ)
    (wInit u : ℕ → ℝ) (n : ℕ) :
    runThreePoint1D M lam a q wInit u n 0 = u n := by
  simp [runThreePoint1D, ha]

/-- Right outflow ghost cell for positive velocity `0 < a` and `0 < M`: `w_{M+1}^n = w_M^n`. -/
theorem runThreePoint1D_succ_M_pos {M : ℕ} (hM : 0 < M) (lam : ℝ) {a : ℝ} (ha : 0 < a) (q : ℝ)
    (wInit u : ℕ → ℝ) (n : ℕ) :
    runThreePoint1D M lam a q wInit u n (M + 1) = runThreePoint1D M lam a q wInit u n M := by
  have hmem : M ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hM, le_rfl⟩
  rw [runThreePoint1D, applyGhostCells1D_succ_M, ite_eq_left ha,
    runThreePoint1D, applyGhostCells1D_of_mem_Icc hmem]

/-- Left outflow ghost cell for negative velocity `a < 0` and `0 < M`: `w_0^n = w_1^n`. -/
theorem runThreePoint1D_zero_neg {M : ℕ} (hM : 0 < M) (lam : ℝ) {a : ℝ} (ha : a < 0) (q : ℝ)
    (wInit u : ℕ → ℝ) (n : ℕ) :
    runThreePoint1D M lam a q wInit u n 0 = runThreePoint1D M lam a q wInit u n 1 := by
  have hna : ¬ 0 < a := not_lt.mpr ha.le
  have hmem : 1 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, hM⟩
  rw [runThreePoint1D, applyGhostCells1D_zero, ite_eq_right hna,
    runThreePoint1D, applyGhostCells1D_of_mem_Icc hmem]

/-- Right ghost cell for negative velocity `a < 0`: `w_{M+1}^n = u^n`. -/
theorem runThreePoint1D_succ_M_neg (M : ℕ) (lam : ℝ) {a : ℝ} (ha : a < 0) (q : ℝ)
    (wInit u : ℕ → ℝ) (n : ℕ) :
    runThreePoint1D M lam a q wInit u n (M + 1) = u n := by
  have hna : ¬ 0 < a := not_lt.mpr ha.le
  simp [runThreePoint1D, hna]

lemma applyGhostCells1D_mem_Icc {M j : ℕ} {a uVal B_lo B_hi : ℝ} {wInt : ℕ → ℝ}
    (hM : 0 < M) (hj : j ∈ Finset.Icc 0 (M + 1)) (hu : uVal ∈ Icc B_lo B_hi)
    (hw : ∀ i ∈ Finset.Icc 1 M, wInt i ∈ Icc B_lo B_hi) :
    applyGhostCells1D M a uVal wInt j ∈ Icc B_lo B_hi := by
  rcases Finset.mem_Icc.mp hj with ⟨_, hjM1⟩
  by_cases hj0 : j = 0
  · subst hj0
    rw [applyGhostCells1D_zero]
    split_ifs
    · exact hu
    · exact hw 1 (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩)
  · by_cases hjM : j ≤ M
    · have hmem : j ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj0, hjM⟩
      rw [applyGhostCells1D_of_mem_Icc hmem]
      exact hw j hmem
    · have hjEq : j = M + 1 := by omega
      subst hjEq
      rw [applyGhostCells1D_succ_M]
      split_ifs
      · exact hw M (Finset.mem_Icc.mpr ⟨hM, le_rfl⟩)
      · exact hu

/-- Discrete maximum principle over one time step: under the monotonicity condition
`|a * lam| ≤ q ≤ 1`, every interior cell at `t_{n+1}` is bounded between the minimum and the
maximum of the interior cell values and inflow boundary value at `t_n`. -/
theorem runThreePoint1D_step_min_max {M : ℕ} (hM : 0 < M) {lam a q : ℝ}
    (hcfl : |a * lam| ≤ q) (hq : q ≤ 1) (wInit u : ℕ → ℝ) (n : ℕ)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 M) :
    let S := insert (u n) ((Finset.Icc 1 M).image (runThreePoint1D M lam a q wInit u n))
    S.min' (Finset.insert_nonempty _ _) ≤ runThreePoint1D M lam a q wInit u (n + 1) j ∧
      runThreePoint1D M lam a q wInit u (n + 1) j ≤ S.max' (Finset.insert_nonempty _ _) := by
  intro S
  have hne : S.Nonempty := Finset.insert_nonempty _ _
  have hu_mem : u n ∈ Icc (S.min' hne) (S.max' hne) :=
    ⟨Finset.min'_le S (u n) (Finset.mem_insert_self _ _),
      Finset.le_max' S (u n) (Finset.mem_insert_self _ _)⟩
  have hw_mem : ∀ i ∈ Finset.Icc 1 M,
      runThreePointInt1D M lam a q wInit u n i ∈ Icc (S.min' hne) (S.max' hne) := by
    intro i hi
    have hval : runThreePoint1D M lam a q wInit u n i ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)
    rw [runThreePoint1D, applyGhostCells1D_of_mem_Icc hi] at hval
    exact ⟨Finset.min'_le S _ hval, Finset.le_max' S _ hval⟩
  have hstencil : ∀ k ∈ Finset.Icc 0 (M + 1),
      runThreePoint1D M lam a q wInit u n k ∈ Icc (S.min' hne) (S.max' hne) :=
    fun k hk ↦ applyGhostCells1D_mem_Icc hM hk hu_mem hw_mem
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjM⟩
  rw [runThreePoint1D_succ_of_mem_Icc hj, ← mem_Icc]
  exact threePointStep_mem_Icc hcfl hq
    (hstencil (j - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    (hstencil j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    (hstencil (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

/-- Uniform `L^∞` boundedness over `0 ≤ n ≤ N`: if `|a * lam| ≤ q ≤ 1` and both initial cell data
and boundary controls up to step `N` lie in `[B_lo, B_hi]`, then the entire discrete solution
(including ghost cells `0` and `M + 1`) remains in `[B_lo, B_hi]` for all `n ≤ N`. -/
theorem runThreePoint1D_bounded {M N : ℕ} (hM : 0 < M) {lam a q B_lo B_hi : ℝ}
    (hcfl : |a * lam| ≤ q) (hq : q ≤ 1) {wInit u : ℕ → ℝ}
    (hw₀ : ∀ i ∈ Finset.Icc 1 M, wInit i ∈ Icc B_lo B_hi)
    (hu : ∀ n ≤ N, u n ∈ Icc B_lo B_hi) :
    ∀ n ≤ N, ∀ j ∈ Finset.Icc 0 (M + 1),
      runThreePoint1D M lam a q wInit u n j ∈ Icc B_lo B_hi := by
  have hint : ∀ n ≤ N, ∀ i ∈ Finset.Icc 1 M,
      runThreePointInt1D M lam a q wInit u n i ∈ Icc B_lo B_hi := by
    intro n
    induction n with
    | zero => exact fun _ i hi ↦ hw₀ i hi
    | succ n ih =>
      intro hn i hi
      have hprev := ih (Nat.le_of_succ_le hn)
      have hghost : ∀ k ∈ Finset.Icc 0 (M + 1),
          applyGhostCells1D M a (u n) (runThreePointInt1D M lam a q wInit u n) k ∈ Icc B_lo B_hi :=
        fun k hk ↦ applyGhostCells1D_mem_Icc hM hk (hu n (Nat.le_of_succ_le hn)) hprev
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hiM⟩
      exact threePointStep_mem_Icc hcfl hq
        (hghost (i - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (hghost i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (hghost (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  intro n hn j hj
  exact applyGhostCells1D_mem_Icc hM hj (hu n hn) (hint n hn)

/-- Closed-loop interior state sequence under boundary feedback `feedback : ℝ → ℝ` observing the
outflow cell (`w_M^n` when `0 < a`, `w_1^n` otherwise). -/
def runThreePointFeedbackInt1D (M : ℕ) (lam a q : ℝ) (wInit : ℕ → ℝ)
    (feedback : ℝ → ℝ) : ℕ → ℕ → ℝ
  | 0 => wInit
  | n + 1 =>
    let prev := runThreePointFeedbackInt1D M lam a q wInit feedback n
    let uVal := feedback (if 0 < a then prev M else prev 1)
    threePointStep lam a q (applyGhostCells1D M a uVal prev)

/-- Realized scalar control sequence `u^n` produced along `runThreePointFeedbackInt1D`. -/
def feedbackControlSeq1D (M : ℕ) (lam a q : ℝ) (wInit : ℕ → ℝ)
    (feedback : ℝ → ℝ) (n : ℕ) : ℝ :=
  let prev := runThreePointFeedbackInt1D M lam a q wInit feedback n
  feedback (if 0 < a then prev M else prev 1)

/-- Full space-time closed-loop trajectory (including ghost cells `0` and `M + 1`) generated by the
state-feedback control `feedback`. -/
def runThreePointFeedback1D (M : ℕ) (lam a q : ℝ) (wInit : ℕ → ℝ)
    (feedback : ℝ → ℝ) (n j : ℕ) : ℝ :=
  applyGhostCells1D M a (feedbackControlSeq1D M lam a q wInit feedback n)
    (runThreePointFeedbackInt1D M lam a q wInit feedback n) j

/-- Closed-loop equivalence: `runThreePointFeedback1D` is identically `runThreePoint1D` driven by
`feedbackControlSeq1D`. -/
theorem runThreePointFeedback1D_eq_runThreePoint1D (M : ℕ) (lam a q : ℝ) (wInit : ℕ → ℝ)
    (feedback : ℝ → ℝ) :
    runThreePointFeedback1D M lam a q wInit feedback =
      runThreePoint1D M lam a q wInit (feedbackControlSeq1D M lam a q wInit feedback) := by
  have hint : ∀ n, runThreePointFeedbackInt1D M lam a q wInit feedback n =
      runThreePointInt1D M lam a q wInit (feedbackControlSeq1D M lam a q wInit feedback) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [runThreePointFeedbackInt1D, runThreePointInt1D, feedbackControlSeq1D, ih]
  ext n j
  simp only [runThreePointFeedback1D, runThreePoint1D, hint]

/-- For `0 < a` and `0 < M`, the realized feedback control at time step `n` equals
`feedback (w_{M+1}^n)`. -/
theorem feedbackControlSeq1D_pos {M : ℕ} (hM : 0 < M) (lam : ℝ) {a : ℝ} (ha : 0 < a) (q : ℝ)
    (wInit : ℕ → ℝ) (feedback : ℝ → ℝ) (n : ℕ) :
    feedbackControlSeq1D M lam a q wInit feedback n =
      feedback (runThreePointFeedback1D M lam a q wInit feedback n (M + 1)) := by
  rw [runThreePointFeedback1D_eq_runThreePoint1D, runThreePoint1D_succ_M_pos hM lam ha]
  have hmem : M ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hM, le_rfl⟩
  rw [runThreePoint1D, applyGhostCells1D_of_mem_Icc hmem]
  have hint : runThreePointFeedbackInt1D M lam a q wInit feedback n =
      runThreePointInt1D M lam a q wInit (feedbackControlSeq1D M lam a q wInit feedback) n := by
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [runThreePointFeedbackInt1D, runThreePointInt1D, feedbackControlSeq1D, ih]
  simp [feedbackControlSeq1D, ha, hint]

/-! ### 4. Discrete Lyapunov Function, Residuals, and Decay Proof -/

/-- Midpoint exponential weight `E_j = exp(μ(x_j))` evaluated at the 1D cell centers. -/
def expWeight1D (aBar bBar : ℝ) (M : ℕ) (μ : ℝ → ℝ) (j : ℕ) : ℝ :=
  Real.exp (μ (cellCenter1D aBar bBar M j))

/-- Every midpoint exponential weight `E_j` is strictly positive. -/
theorem expWeight1D_pos {aBar bBar : ℝ} {M : ℕ} {μ : ℝ → ℝ} (j : ℕ) :
    0 < expWeight1D aBar bBar M μ j :=
  Real.exp_pos _

/-- Midpoint-rule discrete Lyapunov functional `L = ∑_{j=1}^M w_j^2 E_j Δx`. -/
def discLyapunov1D (M : ℕ) (dx : ℝ) (E w : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 M, (w j) ^ 2 * E j * dx

/-- Nonnegativity of the discrete Lyapunov functional whenever `0 ≤ dx` and `0 ≤ E j` on
`1 ≤ j ≤ M`. -/
theorem discLyapunov1D_nonneg (M : ℕ) {dx : ℝ} (hdx : 0 ≤ dx) {E : ℕ → ℝ}
    (hE : ∀ j ∈ Finset.Icc 1 M, 0 ≤ E j) (w : ℕ → ℝ) :
    0 ≤ discLyapunov1D M dx E w := by
  refine Finset.sum_nonneg fun j hj ↦ ?_
  exact mul_nonneg (mul_nonneg (sq_nonneg (w j)) (hE j hj)) hdx

/-- Numerical-viscosity and Courant-number residual `R_1^n(λ, a, q)` in the discrete Lyapunov time
difference. -/
def res1OneDim (M : ℕ) (lam a q : ℝ) (E w : ℕ → ℝ) : ℝ :=
  lam⁻¹ * ∑ i ∈ Finset.Icc 1 M, q * w i * (w (i + 1) - 2 * w i + w (i - 1)) * E i +
  lam⁻¹ * ∑ i ∈ Finset.Icc 1 M,
    (-(lam * a / 2) * (w (i + 1) - w (i - 1)) +
      (q / 2) * (w (i + 1) - 2 * w i + w (i - 1))) ^ 2 * E i

/-- Discrete time-difference identity for `discLyapunov1D` along any step satisfying
`threePointStep` on `1 ≤ i ≤ M` with Courant ratio `lam = dt / dx`. -/
theorem discLyapunov1D_diff_part1 (M : ℕ) {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0) (a q : ℝ)
    (E w wNext : ℕ → ℝ)
    (hstep : ∀ i ∈ Finset.Icc 1 M, wNext i = threePointStep (dt / dx) a q w i) :
    (discLyapunov1D M dx E wNext - discLyapunov1D M dx E w) / dt =
      -(∑ i ∈ Finset.Icc 1 M, 2 * a * w i * ((w (i + 1) - w (i - 1)) / (2 * dx)) * E i * dx) +
        res1OneDim M (dt / dx) a q E w := by
  simp only [discLyapunov1D, res1OneDim, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hstep i hi, threePointStep]
  field_simp [hdt, hdx]
  ring

/-- Central-difference discrete energy flux
`D_i = (a w_{i+1}^2 E_{i+1} - a w_{i-1}^2 E_{i-1}) / (2 Δx)`. -/
def centralDiffFlux1D (dx a : ℝ) (E w : ℕ → ℝ) (i : ℕ) : ℝ :=
  (a * (w (i + 1)) ^ 2 * E (i + 1) - a * (w (i - 1)) ^ 2 * E (i - 1)) / (2 * dx)

/-- Weight-difference residual `R_E^n(a)` in the central-difference flux decomposition. -/
def resEOneDim (M : ℕ) (a : ℝ) (E w : ℕ → ℝ) : ℝ :=
  (a / 2) * ∑ i ∈ Finset.Icc 1 M,
    ((w (i + 1)) ^ 2 * (E (i + 1) - E i) + (w (i - 1)) ^ 2 * (E i - E (i - 1)))

/-- Quadratic cell-jump residual `R_2^n(a)` in the central-difference flux decomposition. -/
def res2OneDim (M : ℕ) (a : ℝ) (E w : ℕ → ℝ) : ℝ :=
  (a / 2) * ∑ i ∈ Finset.Icc 1 M,
    E i * ((w (i + 1) - w i) ^ 2 - (w i - w (i - 1)) ^ 2)

/-- Equivalent factored second-difference representation of `res2OneDim`. -/
theorem res2OneDim_eq_second_diff (M : ℕ) (a : ℝ) (E w : ℕ → ℝ) :
    res2OneDim M a E w =
      (a / 2) * ∑ i ∈ Finset.Icc 1 M,
        E i * (w (i + 1) - w (i - 1)) * (w (i + 1) - 2 * w i + w (i - 1)) := by
  simp only [res2OneDim]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Boundary control residual `R_u^n(a)` arising after telescoping the central-difference flux. -/
def resUOneDim (M : ℕ) (a u : ℝ) (E w : ℕ → ℝ) : ℝ :=
  (a / 2) * if 0 < a then ((w 1) ^ 2 - u ^ 2) * E 1 else (u ^ 2 - (w M) ^ 2) * E M

/-- Ghost-cell boundary realization predicate for velocity `a` and inflow control `u`:
`w 0 = u ∧ w (M + 1) = w M` when `0 < a`, and `w 0 = w 1 ∧ w (M + 1) = u` when `a < 0`. -/
def ghostBoundaryCond1D (M : ℕ) (a u : ℝ) (w : ℕ → ℝ) : Prop :=
  (0 < a → w 0 = u ∧ w (M + 1) = w M) ∧ (a < 0 → w 0 = w 1 ∧ w (M + 1) = u)

/-- Every time level of `runThreePoint1D` satisfies `ghostBoundaryCond1D` when `0 < M`. -/
theorem runThreePoint1D_ghostBoundaryCond1D {M : ℕ} (hM : 0 < M) (lam a q : ℝ)
    (wInit u : ℕ → ℝ) (n : ℕ) :
    ghostBoundaryCond1D M a (u n) (runThreePoint1D M lam a q wInit u n) :=
  ⟨fun ha ↦ ⟨runThreePoint1D_zero_pos M lam ha q wInit u n,
      runThreePoint1D_succ_M_pos hM lam ha q wInit u n⟩,
    fun ha ↦ ⟨runThreePoint1D_zero_neg hM lam ha q wInit u n,
      runThreePoint1D_succ_M_neg M lam ha q wInit u n⟩⟩

/-- Discrete boundary dissipation inequality on the inflow control `u`:
`a u^2 (E_0 + E_1) / 2 ≤ a w_{M+1}^2 (E_M + E_{M+1}) / 2` when `0 < a`, and
`a w_0^2 (E_0 + E_1) / 2 ≤ a u^2 (E_M + E_{M+1}) / 2` when `a < 0`. -/
def controlDissipationLe1D (M : ℕ) (a u : ℝ) (E w : ℕ → ℝ) : Prop :=
  (0 < a → a * u ^ 2 * ((E 0 + E 1) / 2) ≤ a * (w (M + 1)) ^ 2 * ((E M + E (M + 1)) / 2)) ∧
  (a < 0 → a * (w 0) ^ 2 * ((E 0 + E 1) / 2) ≤ a * u ^ 2 * ((E M + E (M + 1)) / 2))

/-- Exact boundary energy-balance equality version of `controlDissipationLe1D`. -/
def controlDissipationEq1D (M : ℕ) (a u : ℝ) (E w : ℕ → ℝ) : Prop :=
  (0 < a → a * u ^ 2 * ((E 0 + E 1) / 2) = a * (w (M + 1)) ^ 2 * ((E M + E (M + 1)) / 2)) ∧
  (a < 0 → a * (w 0) ^ 2 * ((E 0 + E 1) / 2) = a * u ^ 2 * ((E M + E (M + 1)) / 2))

/-- Exact boundary energy balance implies the boundary dissipation inequality. -/
theorem controlDissipationEq1D.le {M : ℕ} {a u : ℝ} {E w : ℕ → ℝ}
    (h : controlDissipationEq1D M a u E w) :
    controlDissipationLe1D M a u E w :=
  ⟨fun ha ↦ (h.1 ha).le, fun ha ↦ (h.2 ha).le⟩

lemma sum_Icc_succ_sub_pred_1D {M : ℕ} (hM : 0 < M) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 M, (f (i + 1) - f (i - 1)) = -f 0 - f 1 + f M + f (M + 1) := by
  induction M with
  | zero => omega
  | succ k ih =>
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
      ring
    · rw [Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel, ih hk]
      ring

lemma sum_Icc_succ_add_pred_1D {M : ℕ} (hM : 0 < M) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 M, (f (i + 1) + f (i - 1)) =
      2 * (∑ i ∈ Finset.Icc 1 M, f i) + (f 0 - f 1 - f M + f (M + 1)) := by
  induction M with
  | zero => omega
  | succ k ih =>
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
      ring
    · rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
        Nat.add_sub_cancel, ih hk]
      ring

/-- Central-difference decomposition identity summing `2 a w_i E_i (w_{i+1} - w_{i-1}) / (2 Δx)`
into `centralDiffFlux1D`, `resEOneDim`, and `res2OneDim`. -/
theorem sum_advection_eq_centralDiff_sub_res (M : ℕ) {dx : ℝ} (hdx : dx ≠ 0) (a : ℝ)
    (E w : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 M, 2 * a * w i * E i * ((w (i + 1) - w (i - 1)) / (2 * dx)) =
      (∑ i ∈ Finset.Icc 1 M, centralDiffFlux1D dx a E w i) -
        dx⁻¹ * resEOneDim M a E w - dx⁻¹ * res2OneDim M a E w := by
  simp only [centralDiffFlux1D, resEOneDim, res2OneDim, ← mul_assoc, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hdx]
  ring

private lemma discLyapunov1D_diff_eq_boundary_sum {M : ℕ} (hM : 0 < M) {dt dx : ℝ}
    (hdt : dt ≠ 0) (hdx : dx ≠ 0) (a q : ℝ) (E w wNext : ℕ → ℝ)
    (hstep : ∀ i ∈ Finset.Icc 1 M, wNext i = threePointStep (dt / dx) a q w i) :
    (discLyapunov1D M dx E wNext - discLyapunov1D M dx E w) / dt =
      -(a / 2) * (-(w 0) ^ 2 * E 0 - (w 1) ^ 2 * E 1 +
          (w M) ^ 2 * E M + (w (M + 1)) ^ 2 * E (M + 1)) +
        resEOneDim M a E w + res2OneDim M a E w + res1OneDim M (dt / dx) a q E w := by
  rw [discLyapunov1D_diff_part1 M hdt hdx a q E w wNext hstep]
  have hsum :
      ∑ i ∈ Finset.Icc 1 M, 2 * a * w i * ((w (i + 1) - w (i - 1)) / (2 * dx)) * E i * dx =
        (∑ i ∈ Finset.Icc 1 M, 2 * a * w i * E i * ((w (i + 1) - w (i - 1)) / (2 * dx))) * dx := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hflux :
      (∑ i ∈ Finset.Icc 1 M, centralDiffFlux1D dx a E w i) * dx =
        (a / 2) * (-(w 0) ^ 2 * E 0 - (w 1) ^ 2 * E 1 +
          (w M) ^ 2 * E M + (w (M + 1)) ^ 2 * E (M + 1)) := by
    have hterm : ∀ i, centralDiffFlux1D dx a E w i * dx =
        (a / 2) * ((w (i + 1)) ^ 2 * E (i + 1) - (w (i - 1)) ^ 2 * E (i - 1)) := fun i ↦ by
      rw [centralDiffFlux1D]
      field_simp [hdx]
    rw [Finset.sum_mul, Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum,
      sum_Icc_succ_sub_pred_1D hM (fun k ↦ (w k) ^ 2 * E k)]
    ring
  rw [hsum, sum_advection_eq_centralDiff_sub_res M hdx a E w]
  have hexp :
      -((∑ i ∈ Finset.Icc 1 M, centralDiffFlux1D dx a E w i -
          dx⁻¹ * resEOneDim M a E w - dx⁻¹ * res2OneDim M a E w) * dx) =
        -((∑ i ∈ Finset.Icc 1 M, centralDiffFlux1D dx a E w i) * dx) +
          resEOneDim M a E w + res2OneDim M a E w := by
    field_simp [hdx]
    ring
  rw [hexp, hflux]
  ring

/-- Discrete Lyapunov difference estimate bounding `(L^{n+1} - L^n) / dt` by
`R_E^n(a) + R_u^n(a) + R_2^n(a) + R_1^n(λ, a, q)` under `controlDissipationLe1D`. -/
theorem discLyapunov1D_diff_le_part2 {M : ℕ} (hM : 0 < M) {dt dx : ℝ} (hdt : dt ≠ 0)
    (hdx : dx ≠ 0) {a : ℝ} (ha : a ≠ 0) (q u : ℝ) (E w wNext : ℕ → ℝ)
    (hstep : ∀ i ∈ Finset.Icc 1 M, wNext i = threePointStep (dt / dx) a q w i)
    (hbc : ghostBoundaryCond1D M a u w) (hu : controlDissipationLe1D M a u E w) :
    (discLyapunov1D M dx E wNext - discLyapunov1D M dx E w) / dt ≤
      resEOneDim M a E w + resUOneDim M a u E w + res2OneDim M a E w +
        res1OneDim M (dt / dx) a q E w := by
  rw [discLyapunov1D_diff_eq_boundary_sum hM hdt hdx a q E w wNext hstep]
  suffices hbound :
      -(a / 2) * (-(w 0) ^ 2 * E 0 - (w 1) ^ 2 * E 1 +
          (w M) ^ 2 * E M + (w (M + 1)) ^ 2 * E (M + 1)) ≤ resUOneDim M a u E w by
    linarith
  rcases lt_or_gt_of_ne ha with haneg | hapos
  · rcases hbc.2 haneg with ⟨hw0, hwM1⟩
    have hna : ¬ 0 < a := not_lt.mpr haneg.le
    have hule := hu.2 haneg
    rw [hw0] at hule
    rw [resUOneDim, ite_eq_right hna, hw0, hwM1]
    linarith
  · rcases hbc.1 hapos with ⟨hw0, hwM1⟩
    have hule := hu.1 hapos
    rw [resUOneDim, ite_eq_left hapos, hw0, ← hwM1]
    linarith

/-- Exact discrete Lyapunov difference identity equating `(L^{n+1} - L^n) / dt` to
`R_E^n(a) + R_u^n(a) + R_2^n(a) + R_1^n(λ, a, q)` under `controlDissipationEq1D`. -/
theorem discLyapunov1D_diff_eq_part2 {M : ℕ} (hM : 0 < M) {dt dx : ℝ} (hdt : dt ≠ 0)
    (hdx : dx ≠ 0) {a : ℝ} (ha : a ≠ 0) (q u : ℝ) (E w wNext : ℕ → ℝ)
    (hstep : ∀ i ∈ Finset.Icc 1 M, wNext i = threePointStep (dt / dx) a q w i)
    (hbc : ghostBoundaryCond1D M a u w) (hu : controlDissipationEq1D M a u E w) :
    (discLyapunov1D M dx E wNext - discLyapunov1D M dx E w) / dt =
      resEOneDim M a E w + resUOneDim M a u E w + res2OneDim M a E w +
        res1OneDim M (dt / dx) a q E w := by
  rw [discLyapunov1D_diff_eq_boundary_sum hM hdt hdx a q E w wNext hstep]
  suffices hbound :
      -(a / 2) * (-(w 0) ^ 2 * E 0 - (w 1) ^ 2 * E 1 +
          (w M) ^ 2 * E M + (w (M + 1)) ^ 2 * E (M + 1)) = resUOneDim M a u E w by
    linarith
  rcases lt_or_gt_of_ne ha with haneg | hapos
  · rcases hbc.2 haneg with ⟨hw0, hwM1⟩
    have hna : ¬ 0 < a := not_lt.mpr haneg.le
    have hueq := hu.2 haneg
    rw [hw0] at hueq
    rw [resUOneDim, ite_eq_right hna, hw0, hwM1]
    linarith
  · rcases hbc.1 hapos with ⟨hw0, hwM1⟩
    have hueq := hu.1 hapos
    rw [resUOneDim, ite_eq_left hapos, hw0, ← hwM1]
    linarith

/-- First-order boundary index-shift residual `R_0^n`. -/
def res0OneDim (M : ℕ) (C_L : ℝ) (E w : ℕ → ℝ) : ℝ :=
  -(C_L / 2) * ((w 0) ^ 2 * E 0 - (w 1) ^ 2 * E 1 -
    (w M) ^ 2 * E M + (w (M + 1)) ^ 2 * E (M + 1))

/-- Second-order boundary Taylor residual `R_{E,1}^n(a)`. -/
def resE1OneDim (M : ℕ) (C_L a : ℝ) (E w : ℕ → ℝ) : ℝ :=
  (C_L ^ 2 / (4 * a)) * ((w 0) ^ 2 * E 0 + (w 1) ^ 2 * E 1 -
    (w M) ^ 2 * E M - (w (M + 1)) ^ 2 * E (M + 1))

/-- Third-order Lagrange-remainder Taylor residual `R_{E,2}^n(a)` evaluated at intermediate stencil
points `xiPlus i` and `xiMinus i`. -/
def resE2OneDim (M : ℕ) (C_L a : ℝ) (μ : ℝ → ℝ) (xiPlus xiMinus w : ℕ → ℝ) : ℝ :=
  -(1 / 12) * (C_L ^ 3 / a ^ 2) * ∑ i ∈ Finset.Icc 1 M,
    ((w (i + 1)) ^ 2 * Real.exp (μ (xiPlus i)) +
      (w (i - 1)) ^ 2 * Real.exp (μ (xiMinus i)))

/-- Combined six-term discrete residual `R^n` parameterized by intermediate points `xiPlus`,
`xiMinus`. -/
def resTotal1D (M : ℕ) (dt dx C_L a q : ℝ) (μ : ℝ → ℝ)
    (xiPlus xiMinus : ℕ → ℝ) (u : ℝ) (E w : ℕ → ℝ) : ℝ :=
  res0OneDim M C_L E w * dx +
    resE1OneDim M C_L a E w * dx ^ 2 +
    resE2OneDim M C_L a μ xiPlus xiMinus w * dx ^ 3 +
    resUOneDim M a u E w +
    res2OneDim M a E w +
    res1OneDim M (dt / dx) a q E w

lemma gridDx_def (aBar bBar : ℝ) (M : ℕ) :
    gridDx aBar bBar M = (bBar - aBar) / (M : ℝ) :=
  rfl

lemma iface_def (aBar bBar : ℝ) (M j : ℕ) :
    iface aBar bBar M j = aBar + ((j : ℝ) - 1) * gridDx aBar bBar M :=
  rfl

lemma feedbackControlSeq1D_def (M : ℕ) (lam a q : ℝ) (wInit : ℕ → ℝ)
    (feedback : ℝ → ℝ) (n : ℕ) :
    feedbackControlSeq1D M lam a q wInit feedback n =
      feedback (if 0 < a then runThreePointFeedbackInt1D M lam a q wInit feedback n M
        else runThreePointFeedbackInt1D M lam a q wInit feedback n 1) :=
  rfl

lemma discLyapunov1D_def (M : ℕ) (dx : ℝ) (E w : ℕ → ℝ) :
    discLyapunov1D M dx E w = ∑ j ∈ Finset.Icc 1 M, (w j) ^ 2 * E j * dx :=
  rfl

lemma resEOneDim_def (M : ℕ) (a : ℝ) (E w : ℕ → ℝ) :
    resEOneDim M a E w =
      (a / 2) * ∑ i ∈ Finset.Icc 1 M,
        ((w (i + 1)) ^ 2 * (E (i + 1) - E i) + (w (i - 1)) ^ 2 * (E i - E (i - 1))) :=
  rfl

lemma res0OneDim_def (M : ℕ) (C_L : ℝ) (E w : ℕ → ℝ) :
    res0OneDim M C_L E w =
      -(C_L / 2) * ((w 0) ^ 2 * E 0 - (w 1) ^ 2 * E 1 -
        (w M) ^ 2 * E M + (w (M + 1)) ^ 2 * E (M + 1)) :=
  rfl

lemma resE1OneDim_def (M : ℕ) (C_L a : ℝ) (E w : ℕ → ℝ) :
    resE1OneDim M C_L a E w =
      (C_L ^ 2 / (4 * a)) * ((w 0) ^ 2 * E 0 + (w 1) ^ 2 * E 1 -
        (w M) ^ 2 * E M - (w (M + 1)) ^ 2 * E (M + 1)) :=
  rfl

lemma resE2OneDim_def (M : ℕ) (C_L a : ℝ) (μ : ℝ → ℝ) (xiPlus xiMinus w : ℕ → ℝ) :
    resE2OneDim M C_L a μ xiPlus xiMinus w =
      -(1 / 12) * (C_L ^ 3 / a ^ 2) * ∑ i ∈ Finset.Icc 1 M,
        ((w (i + 1)) ^ 2 * Real.exp (μ (xiPlus i)) +
          (w (i - 1)) ^ 2 * Real.exp (μ (xiMinus i))) :=
  rfl

lemma resTotal1D_def (M : ℕ) (dt dx C_L a q : ℝ) (μ : ℝ → ℝ)
    (xiPlus xiMinus : ℕ → ℝ) (u : ℝ) (E w : ℕ → ℝ) :
    resTotal1D M dt dx C_L a q μ xiPlus xiMinus u E w =
      res0OneDim M C_L E w * dx +
        resE1OneDim M C_L a E w * dx ^ 2 +
        resE2OneDim M C_L a μ xiPlus xiMinus w * dx ^ 3 +
        resUOneDim M a u E w +
        res2OneDim M a E w +
        res1OneDim M (dt / dx) a q E w :=
  rfl

end

end Papers.arxiv_2410_21890
