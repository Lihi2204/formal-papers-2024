module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Francisco J.
   Cruz-Zamorano, Luis Rodríguez-Piazza, "Examples in Discrete Iteration of Arbitrary Intervals
   of Slopes", arXiv:2411.11975, https://arxiv.org/abs/2411.11975v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Series Construction and Sector Invariance

Section 2 series construction `p(z) = ∑_{k=1}^∞ a_k e^{i θ_k} / (z + γ_k)^{ε_k}` and
`F(z) = z + p(z)` on the slit plane `Ω = ℂ \ (-∞, 0]`:

1. **Cones, Half-Planes, and Parameter Conditions**:
   - `openCone θ` (`A_θ = {z ≠ 0 | arg z ∈ (-θ, θ)}`),
   - `rotatedHalfPlane φ` (`H_φ = {z | 0 < (e^{i φ} z).im}`),
   - `deltaConst θ` (`Δ(θ) = (4 + tan² θ)^{-1/2}`),
   - `SlopeSeriesParams` encoding conditions `\label{cond:all-positive}`–`\label{cond:big-gamma}`
     of Section 2,
   - `HasSmallArgCond` encoding the small-argument bounds of Section 2,
   - `HasLogAndInvEpsSummable` encoding the summability conditions of Section 3.
2. **Concrete Coefficient Witness**:
   `exists_slopeSeriesParams_example`, instantiating `SlopeSeriesParams`, `HasSmallArgCond`, and
   `HasLogAndInvEpsSummable` via `ε_k = (θ / π) 2^{-(k+1)}`, `a_k = C₁^{k+1} ((k+1)!)²`, and
   `γ_k^{ε_k} = (C₂ (k+1)!)^{3^{k+1}}` for sufficiently large `C₁, C₂ > 1`.
3. **Holomorphicity, Sector Invariance, Boundedness, and Decay**:
   - `differentiableOn_seriesMap_slitPlane`, `seriesMap_mapsTo_openCone`,
   - `differentiableOn_seriesMap_slitPlane_shifted`,
   - `perturbedIdMap_mapsTo_openCone`, `perturbedIdMap_mapsTo_rotatedHalfPlane`,
   - `norm_seriesMap_le_of_im_rot_nonneg`, `tendsto_seriesMap_zero_along_rotated_I`.

## Main declarations

* `Papers.arxiv_2411_11975.openCone`, `Papers.arxiv_2411_11975.rotatedHalfPlane`,
  `Papers.arxiv_2411_11975.deltaConst`, `Papers.arxiv_2411_11975.SlopeSeriesParams`,
  `Papers.arxiv_2411_11975.HasSmallArgCond`,
  `Papers.arxiv_2411_11975.HasLogAndInvEpsSummable`, `Papers.arxiv_2411_11975.seriesTerm`,
  `Papers.arxiv_2411_11975.seriesMap`, `Papers.arxiv_2411_11975.perturbedIdMap`.
* `Papers.arxiv_2411_11975.exists_slopeSeriesParams_example`.
* `Papers.arxiv_2411_11975.differentiableOn_seriesMap_slitPlane`,
  `Papers.arxiv_2411_11975.seriesMap_mapsTo_openCone`.
* `Papers.arxiv_2411_11975.differentiableOn_seriesMap_slitPlane_shifted`.
* `Papers.arxiv_2411_11975.perturbedIdMap_mapsTo_openCone`,
  `Papers.arxiv_2411_11975.perturbedIdMap_mapsTo_rotatedHalfPlane`.
* `Papers.arxiv_2411_11975.norm_seriesMap_le_of_im_rot_nonneg`,
  `Papers.arxiv_2411_11975.tendsto_seriesMap_zero_along_rotated_I`.

## Source correspondence

* Section 2 (`arXiv:2411.11975v1`): `\label{eq:map-F}`,
  `\label{cond:all-positive}`–`\label{cond:small-arg}`, and `\label{cond:sum-for-l1}`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped BigOperators Real

namespace Papers.arxiv_2411_11975

/-! ### Cones, Rotated Half-Planes, and Geometric Constants -/

/-- The open angular cone `A_θ = {z ∈ ℂ | z ≠ 0 ∧ arg z ∈ (-θ, θ)}`. -/
def openCone (θ : ℝ) : Set ℂ :=
  {z : ℂ | z ≠ 0 ∧ Complex.arg z ∈ Ioo (-θ) θ}

/-- Unfolding lemma for `openCone`. -/
theorem openCone_def (θ : ℝ) :
    openCone θ = {z : ℂ | z ≠ 0 ∧ Complex.arg z ∈ Ioo (-θ) θ} := by rfl

/-- Membership characterization for `openCone`. -/
@[simp, grind =]
theorem mem_openCone_iff {θ : ℝ} {z : ℂ} :
    z ∈ openCone θ ↔ z ≠ 0 ∧ Complex.arg z ∈ Ioo (-θ) θ := by rfl

/-- For `θ ∈ (0, π / 2)`, `z ∈ openCone θ` if and only if `0 < z.re` and
`|z.im| < z.re * tan θ`. -/
theorem mem_openCone_iff_re_pos_and_abs_im_lt {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    {z : ℂ} :
    z ∈ openCone θ ↔ 0 < z.re ∧ |z.im| < z.re * Real.tan θ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ_Ioo : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hθ.1], hθ.2⟩
  have hnegθ_Ioo : -θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  constructor
  · rintro ⟨hz0, harg⟩
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have harg_Ioo : Complex.arg z ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [harg.1, hθ.2], by linarith [harg.2, hθ.2]⟩
    have hcosz : 0 < Real.cos (Complex.arg z) := Real.cos_pos_of_mem_Ioo harg_Ioo
    have hre : 0 < z.re := by
      have h := Complex.cos_arg hz0
      have : 0 < z.re / ‖z‖ := h ▸ hcosz
      exact (div_pos_iff_of_pos_right hnorm).mp this
    refine ⟨hre, ?_⟩
    have htan_eq : Real.tan (Complex.arg z) = z.im / z.re := by
      rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hz0,
        div_div_div_cancel_right₀ hnorm.ne']
    have htan_lt : Real.tan (Complex.arg z) < Real.tan θ :=
      Real.strictMonoOn_tan harg_Ioo hθ_Ioo harg.2
    have htan_gt : -Real.tan θ < Real.tan (Complex.arg z) := by
      rw [← Real.tan_neg]
      exact Real.strictMonoOn_tan hnegθ_Ioo harg_Ioo harg.1
    rw [abs_lt]
    constructor
    · rw [htan_eq] at htan_gt
      have := (lt_div_iff₀ hre).mp htan_gt
      linarith
    · rw [htan_eq] at htan_lt
      have := (div_lt_iff₀ hre).mp htan_lt
      linarith
  · rintro ⟨hre, him⟩
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0] at hre; simp at hre
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have harg_Ioo : Complex.arg z ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre),
        Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)⟩
    have htan_eq : Real.tan (Complex.arg z) = z.im / z.re := by
      rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hz0,
        div_div_div_cancel_right₀ hnorm.ne']
    have him' := abs_lt.mp him
    have htan_gt : Real.tan (-θ) < Real.tan (Complex.arg z) := by
      rw [Real.tan_neg, htan_eq, lt_div_iff₀ hre]; linarith [him'.1]
    have htan_lt : Real.tan (Complex.arg z) < Real.tan θ := by
      rw [htan_eq, div_lt_iff₀ hre]; linarith [him'.2]
    refine ⟨hz0, ?_, ?_⟩
    · by_contra hle
      push Not at hle
      have := Real.strictMonoOn_tan.monotoneOn harg_Ioo hnegθ_Ioo hle
      linarith
    · by_contra hle
      push Not at hle
      have := Real.strictMonoOn_tan.monotoneOn hθ_Ioo harg_Ioo hle
      linarith

/-- The open cone `openCone θ` is closed under addition for `θ ∈ (0, π / 2)`. -/
theorem openCone_add_mem {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) {z w : ℂ}
    (hz : z ∈ openCone θ) (hw : w ∈ openCone θ) : z + w ∈ openCone θ := by
  rw [mem_openCone_iff_re_pos_and_abs_im_lt hθ] at hz hw ⊢
  refine ⟨by simp; linarith [hz.1, hw.1], ?_⟩
  simp only [Complex.add_im, Complex.add_re]
  calc |z.im + w.im| ≤ |z.im| + |w.im| := abs_add_le z.im w.im
    _ < z.re * Real.tan θ + w.re * Real.tan θ := add_lt_add hz.2 hw.2
    _ = (z.re + w.re) * Real.tan θ := by ring

/-- Adding a point of `closure (openCone θ)` to a point of `openCone θ` remains in `openCone θ`. -/
theorem openCone_add_closure_mem {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) {z w : ℂ}
    (hz : z ∈ openCone θ) (hw : w ∈ closure (openCone θ)) : z + w ∈ openCone θ := by
  have hw_closed : 0 ≤ w.re ∧ |w.im| ≤ w.re * Real.tan θ := by
    let S : Set ℂ := {u : ℂ | 0 ≤ u.re} ∩ {u : ℂ | |u.im| ≤ u.re * Real.tan θ}
    have hS_closed : IsClosed S :=
      (isClosed_le (continuous_const (X := ℂ) (y := (0 : ℝ))) Complex.continuous_re).inter
        (isClosed_le (continuous_abs.comp Complex.continuous_im)
          (Complex.continuous_re.mul (continuous_const (X := ℂ))))
    have hsub : openCone θ ⊆ S := by
      intro u hu
      rw [mem_openCone_iff_re_pos_and_abs_im_lt hθ] at hu
      exact ⟨hu.1.le, hu.2.le⟩
    exact closure_minimal hsub hS_closed hw
  rw [mem_openCone_iff_re_pos_and_abs_im_lt hθ] at hz ⊢
  refine ⟨by simp; linarith [hz.1, hw_closed.1], ?_⟩
  simp only [Complex.add_im, Complex.add_re]
  calc |z.im + w.im| ≤ |z.im| + |w.im| := abs_add_le z.im w.im
    _ < z.re * Real.tan θ + w.re * Real.tan θ := add_lt_add_of_lt_of_le hz.2 hw_closed.2
    _ = (z.re + w.re) * Real.tan θ := by ring

/-- The rotated open half-plane `H_φ = {z ∈ ℂ | 0 < (e^{i φ} z).im}`. -/
def rotatedHalfPlane (φ : ℝ) : Set ℂ :=
  {z : ℂ | 0 < (Complex.exp (Complex.I * (φ : ℂ)) * z).im}

/-- Unfolding lemma for `rotatedHalfPlane`. -/
theorem rotatedHalfPlane_def (φ : ℝ) :
    rotatedHalfPlane φ = {z : ℂ | 0 < (Complex.exp (Complex.I * (φ : ℂ)) * z).im} := by rfl

/-- Membership characterization for `rotatedHalfPlane`. -/
@[simp, grind =]
theorem mem_rotatedHalfPlane_iff {φ : ℝ} {z : ℂ} :
    z ∈ rotatedHalfPlane φ ↔ 0 < (Complex.exp (Complex.I * (φ : ℂ)) * z).im := by rfl

private theorem im_exp_I_mul (φ : ℝ) (z : ℂ) :
    (Complex.exp (Complex.I * (φ : ℂ)) * z).im =
      Real.sin φ * z.re + Real.cos φ * z.im := by
  have h : Complex.exp (Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [h, Complex.mul_im]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, add_zero, zero_add]
  ring

/-- For `φ ∈ (0, π)`, the rotated half-plane `H_φ` is contained in the slit plane. -/
theorem rotatedHalfPlane_subset_slitPlane {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) Real.pi) :
    rotatedHalfPlane φ ⊆ Complex.slitPlane := by
  intro z hz
  rw [mem_rotatedHalfPlane_iff, im_exp_I_mul] at hz
  rw [Complex.mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left
    rw [him, mul_zero, add_zero] at hz
    have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    nlinarith
  · exact Or.inr him

/-- For `0 ≤ a < b ≤ π` with `θ = (b - a) / 2 < π / 2` and `φ = a + θ`, the open cone
`openCone θ` is contained in `rotatedHalfPlane φ`. -/
theorem openCone_subset_rotatedHalfPlane {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi)
    (hθ : (b - a) / 2 < Real.pi / 2) :
    openCone ((b - a) / 2) ⊆ rotatedHalfPlane (a + (b - a) / 2) := by
  set θ := (b - a) / 2 with hθ_def
  set φ := a + θ with hφ_def
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ_pos : 0 < θ := by rw [hθ_def]; linarith
  have hθ_mem : θ ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨hθ_pos, hθ⟩
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ⟩
  intro z hz
  rw [mem_openCone_iff_re_pos_and_abs_im_lt hθ_mem] at hz
  rw [mem_rotatedHalfPlane_iff, im_exp_I_mul]
  have hsin_sub : 0 ≤ Real.sin (φ - θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ_def]) (by linarith [hφ_def])
  have hsin_add : 0 ≤ Real.sin (φ + θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ_def, hθ_def])
      (by linarith [hφ_def, hθ_def])
  have h1 : Real.sin φ * Real.cos θ ≥ Real.cos φ * Real.sin θ := by
    have := Real.sin_sub φ θ; linarith
  have h2 : Real.sin φ * Real.cos θ ≥ -Real.cos φ * Real.sin θ := by
    have := Real.sin_add φ θ; linarith
  have habs_cos : |Real.cos φ| * Real.tan θ ≤ Real.sin φ := by
    rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, div_le_iff₀ hcosθ]
    rcases le_total 0 (Real.cos φ) with hc | hc
    · rw [abs_of_nonneg hc]; linarith
    · rw [abs_of_nonpos hc]; linarith
  by_cases hc0 : Real.cos φ = 0
  · have hsin_pos : 0 < Real.sin φ :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ_def, hθ_def]) (by linarith [hφ_def, hθ_def])
    rw [hc0, zero_mul, add_zero]
    exact mul_pos hsin_pos hz.1
  · have h_strict : |Real.cos φ * z.im| < Real.sin φ * z.re := by
      rw [abs_mul]
      calc |Real.cos φ| * |z.im| < |Real.cos φ| * (z.re * Real.tan θ) :=
            mul_lt_mul_of_pos_left hz.2 (abs_pos.mpr hc0)
        _ = (|Real.cos φ| * Real.tan θ) * z.re := by ring
        _ ≤ Real.sin φ * z.re := mul_le_mul_of_nonneg_right habs_cos hz.1.le
    linarith [neg_abs_le (Real.cos φ * z.im)]

/-- If `openCone θ ⊆ rotatedHalfPlane φ`, then adding an element of `openCone θ` to an element of
`rotatedHalfPlane φ` remains in `rotatedHalfPlane φ`. -/
theorem rotatedHalfPlane_add_openCone {θ φ : ℝ} (hsub : openCone θ ⊆ rotatedHalfPlane φ)
    {z w : ℂ} (hz : z ∈ rotatedHalfPlane φ) (hw : w ∈ openCone θ) :
    z + w ∈ rotatedHalfPlane φ := by
  have hw' : w ∈ rotatedHalfPlane φ := hsub hw
  rw [mem_rotatedHalfPlane_iff] at hz hw' ⊢
  rw [mul_add, Complex.add_im]
  exact add_pos hz hw'

/-- The geometric constant `Δ(θ) = (4 + tan² θ)^{-1/2}` used in the series conditions. -/
def deltaConst (θ : ℝ) : ℝ :=
  (Real.sqrt (4 + (Real.tan θ) ^ 2))⁻¹

/-- Unfolding lemma for `deltaConst`. -/
theorem deltaConst_def (θ : ℝ) :
    deltaConst θ = (Real.sqrt (4 + (Real.tan θ) ^ 2))⁻¹ := by rfl

/-- `deltaConst θ` is strictly positive for all `θ : ℝ`. -/
theorem deltaConst_pos (θ : ℝ) : 0 < deltaConst θ := by
  rw [deltaConst_def]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

/-- `deltaConst θ < 1` for all `θ : ℝ` (in fact `deltaConst θ ≤ 1 / 2`). -/
theorem deltaConst_lt_one (θ : ℝ) : deltaConst θ < 1 := by
  rw [deltaConst_def]
  have h1 : (1 : ℝ) < Real.sqrt (4 + (Real.tan θ) ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ < Real.sqrt (4 + (Real.tan θ) ^ 2) :=
        Real.sqrt_lt_sqrt (by norm_num) (by nlinarith [sq_nonneg (Real.tan θ)])
  exact inv_lt_one_of_one_lt₀ h1

/-! ### Parameter Structure and Basic Consequences -/

/-- Parameters `(a_k, γ_k, ε_k, θ_k)_{k ≥ 0}` (0-based, corresponding to paper index `k + 1`)
satisfying conditions `\label{cond:all-positive}`–`\label{cond:big-gamma}` for an angle `θ`. -/
structure SlopeSeriesParams (θ : ℝ) where
  /-- Positive amplitudes `a_k > 0`. -/
  a : ℕ → ℝ
  /-- Positive real shifts `γ_k > 0`. -/
  γ : ℕ → ℝ
  /-- Positive exponents `ε_k > 0`. -/
  ε : ℕ → ℝ
  /-- Phase angles `θ_k`. -/
  θseq : ℕ → ℝ
  a_pos : ∀ k, 0 < a k
  γ_pos : ∀ k, 0 < γ k
  ε_pos : ∀ k, 0 < ε k
  pi_mul_ε_le : ∀ k, Real.pi * ε k ≤ θ
  ε_tendsto_zero : Tendsto ε atTop (𝓝 0)
  θseq_even : ∀ k, θseq (2 * k + 1) + Real.pi * ε (2 * k + 1) = θ
  θseq_odd : ∀ k, θseq (2 * k) - Real.pi * ε (2 * k) = -θ
  summable_step : Summable (fun l ↦ a l / γ l ^ ε l)
  tsum_step_le : ∑' l, a l / γ l ^ ε l ≤ γ 0 / 2
  γ_zero_ge : 2 ≤ γ 0
  γ_sq_lt : ∀ k, (γ k) ^ 2 < γ (k + 1)

namespace SlopeSeriesParams

variable {θ : ℝ} (P : SlopeSeriesParams θ)

/-- Every shift `γ k` is at least `2`. -/
theorem γ_ge_two (k : ℕ) : 2 ≤ P.γ k := by
  induction k with
  | zero => exact P.γ_zero_ge
  | succ k ih =>
    have hsq := P.γ_sq_lt k
    nlinarith

/-- Each shift satisfies `2 * γ k ≤ γ (k + 1)`. -/
theorem γ_ge_two_mul_prev (k : ℕ) : 2 * P.γ k ≤ P.γ (k + 1) := by
  have h1 := P.γ_ge_two k
  have h2 := P.γ_sq_lt k
  nlinarith

/-- The sequence `γ` is strictly increasing. -/
theorem γ_strictMono : StrictMono P.γ :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have h1 := P.γ_ge_two k
    have h2 := P.γ_sq_lt k
    nlinarith

/-- Exponential lower bound `2 ^ (k + 1) ≤ γ k`. -/
theorem two_pow_le_γ (k : ℕ) : (2 : ℝ) ^ (k + 1) ≤ P.γ k := by
  induction k with
  | zero => simpa using P.γ_zero_ge
  | succ k ih =>
    calc (2 : ℝ) ^ (k + 1 + 1) = 2 * (2 : ℝ) ^ (k + 1) := by ring
      _ ≤ 2 * P.γ k := by linarith
      _ ≤ P.γ (k + 1) := P.γ_ge_two_mul_prev k

/-- The sequence `γ` tends to `+∞`. -/
theorem γ_tendsto_atTop : Tendsto P.γ atTop atTop := by
  refine tendsto_atTop_mono P.two_pow_le_γ ?_
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
    (tendsto_add_atTop_nat 1)

/-- For `θ < π / 2`, every exponent satisfies `ε k < 1 / 2`. -/
theorem ε_lt_half (hθ : θ < Real.pi / 2) (k : ℕ) : P.ε k < 1 / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h := P.pi_mul_ε_le k
  nlinarith

/-- For `θ < π / 2`, every exponent satisfies `ε k < 1`. -/
theorem ε_lt_one (hθ : θ < Real.pi / 2) (k : ℕ) : P.ε k < 1 := by
  linarith [P.ε_lt_half hθ k]

/-- For every `k`, `1 ≤ γ k ^ ε k`. -/
theorem one_le_γ_rpow_ε (k : ℕ) : 1 ≤ P.γ k ^ P.ε k :=
  Real.one_le_rpow (by linarith [P.γ_ge_two k]) (P.ε_pos k).le

/-- For every `k`, `0 < γ k ^ ε k`. -/
theorem γ_rpow_ε_pos (k : ℕ) : 0 < P.γ k ^ P.ε k :=
  Real.rpow_pos_of_pos (P.γ_pos k) _

end SlopeSeriesParams

/-- Small-argument prefix and tail bounds of Section 2. -/
def HasSmallArgCond {θ : ℝ} (P : SlopeSeriesParams θ) : Prop :=
  (∀ k, ∑ l ∈ Finset.range k, P.a l / P.γ k ^ P.ε l ≤
      deltaConst θ * P.a k / (2 * (k + 1 : ℝ) * P.γ k ^ (2 * P.ε k))) ∧
    (∀ k, ∑' j, P.a (k + 1 + j) / P.γ (k + 1 + j) ^ P.ε (k + 1 + j) ≤
      deltaConst θ * P.a k / (2 * (k + 1 : ℝ) * P.γ k ^ (2 * P.ε k)))

/-- Unfolding lemma for `HasSmallArgCond`. -/
theorem hasSmallArgCond_def {θ : ℝ} (P : SlopeSeriesParams θ) :
    HasSmallArgCond P ↔
      (∀ k, ∑ l ∈ Finset.range k, P.a l / P.γ k ^ P.ε l ≤
          deltaConst θ * P.a k / (2 * (k + 1 : ℝ) * P.γ k ^ (2 * P.ε k))) ∧
        (∀ k, ∑' j, P.a (k + 1 + j) / P.γ (k + 1 + j) ^ P.ε (k + 1 + j) ≤
          deltaConst θ * P.a k / (2 * (k + 1 : ℝ) * P.γ k ^ (2 * P.ε k))) := by rfl

/-- Projection for the prefix bound of `HasSmallArgCond`. -/
theorem HasSmallArgCond.sum_prefix_le {θ : ℝ} {P : SlopeSeriesParams θ}
    (h : HasSmallArgCond P) (k : ℕ) :
    ∑ l ∈ Finset.range k, P.a l / P.γ k ^ P.ε l ≤
      deltaConst θ * P.a k / (2 * (k + 1 : ℝ) * P.γ k ^ (2 * P.ε k)) :=
  h.1 k

/-- Projection for the tail bound of `HasSmallArgCond`. -/
theorem HasSmallArgCond.tsum_tail_le {θ : ℝ} {P : SlopeSeriesParams θ}
    (h : HasSmallArgCond P) (k : ℕ) :
    ∑' j, P.a (k + 1 + j) / P.γ (k + 1 + j) ^ P.ε (k + 1 + j) ≤
      deltaConst θ * P.a k / (2 * (k + 1 : ℝ) * P.γ k ^ (2 * P.ε k)) :=
  h.2 k

/-- Extra summability conditions of Section 3 ensuring finite first
moment of the Herglotz measure. -/
def HasLogAndInvEpsSummable {θ : ℝ} (P : SlopeSeriesParams θ) : Prop :=
  Summable (fun k ↦ P.a k * Real.log (1 + P.γ k ^ 2) / P.γ k ^ P.ε k) ∧
    Summable (fun k ↦ P.a k / (P.ε k * P.γ k ^ P.ε k))

/-- Unfolding lemma for `HasLogAndInvEpsSummable`. -/
theorem hasLogAndInvEpsSummable_def {θ : ℝ} (P : SlopeSeriesParams θ) :
    HasLogAndInvEpsSummable P ↔
      Summable (fun k ↦ P.a k * Real.log (1 + P.γ k ^ 2) / P.γ k ^ P.ε k) ∧
        Summable (fun k ↦ P.a k / (P.ε k * P.γ k ^ P.ε k)) := by rfl

/-! ### The Series Terms, Series Map `p`, and Perturbed Identity `F` -/

/-- The `k`-th term `p_k(z) = a_k e^{i θ_k} / (z + γ_k)^{ε_k}` of the series `p`. -/
def seriesTerm {θ : ℝ} (P : SlopeSeriesParams θ) (k : ℕ) (z : ℂ) : ℂ :=
  (P.a k : ℂ) * Complex.exp (Complex.I * (P.θseq k : ℂ)) /
    (z + (P.γ k : ℂ)) ^ (P.ε k : ℂ)

/-- Unfolding lemma for `seriesTerm`. -/
theorem seriesTerm_def {θ : ℝ} (P : SlopeSeriesParams θ) (k : ℕ) (z : ℂ) :
    seriesTerm P k z =
      (P.a k : ℂ) * Complex.exp (Complex.I * (P.θseq k : ℂ)) /
        (z + (P.γ k : ℂ)) ^ (P.ε k : ℂ) := by rfl

/-- The norm of `seriesTerm P k z` equals `a_k / ‖z + γ_k‖ ^ ε_k`. -/
theorem norm_seriesTerm {θ : ℝ} (P : SlopeSeriesParams θ) (k : ℕ) (z : ℂ) :
    ‖seriesTerm P k z‖ = P.a k / ‖z + (P.γ k : ℂ)‖ ^ P.ε k := by
  rw [seriesTerm_def, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (P.a_pos k).le,
    Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_cpow_real]

/-- The infinite series `p(z) = ∑' k, seriesTerm P k z`. -/
def seriesMap {θ : ℝ} (P : SlopeSeriesParams θ) (z : ℂ) : ℂ :=
  ∑' k, seriesTerm P k z

/-- Unfolding lemma for `seriesMap`. -/
theorem seriesMap_def {θ : ℝ} (P : SlopeSeriesParams θ) (z : ℂ) :
    seriesMap P z = ∑' k, seriesTerm P k z := by rfl

/-- The perturbed identity map `F(z) = z + p(z)`. -/
def perturbedIdMap {θ : ℝ} (P : SlopeSeriesParams θ) (z : ℂ) : ℂ :=
  z + seriesMap P z

/-- Unfolding lemma for `perturbedIdMap`. -/
theorem perturbedIdMap_def {θ : ℝ} (P : SlopeSeriesParams θ) (z : ℂ) :
    perturbedIdMap P z = z + seriesMap P z := by rfl

/-! ### Example 2.1: Explicit Parameter Witness -/

private theorem three_pow_ne_zero (n : ℕ) : (3 : ℕ) ^ n ≠ 0 :=
  pow_ne_zero n (by norm_num)

private theorem fac_ge_one (n : ℕ) : (1 : ℝ) ≤ (n.factorial : ℝ) := by
  exact_mod_cast Nat.factorial_pos n

private theorem fac_pos (n : ℕ) : (0 : ℝ) < (n.factorial : ℝ) := by
  exact_mod_cast Nat.factorial_pos n

private theorem sum_geom_half_le (n : ℕ) :
    ∑ i ∈ Finset.range n, ((1 / 2 : ℝ) ^ i) ≤ 2 := by
  have hsum : ∑ i ∈ Finset.range n, ((1 / 2 : ℝ) ^ i) = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hsum]
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

private theorem tsum_geom_half_eq : ∑' j : ℕ, ((1 / 2 : ℝ) ^ j) = 2 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private theorem ex_M_lb {C₂ : ℝ} (hC₂ : 1 < C₂) (k : ℕ) :
    let M : ℕ → ℝ := fun n ↦ (C₂ * ((n + 1).factorial : ℝ)) ^ (3 ^ (n + 1))
    C₂ * (k + 2 : ℝ) ^ 3 * (M k) ^ 2 ≤ M (k + 1) := by
  intro M
  have hC₂_pos : 0 < C₂ := by linarith
  have hfac_succ : ((k + 2).factorial : ℝ) = (k + 2 : ℝ) * ((k + 1).factorial : ℝ) := by
    have : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
    exact_mod_cast this
  set x : ℝ := C₂ * ((k + 1).factorial : ℝ)
  set m : ℕ := 3 ^ (k + 1)
  have hx_ge : C₂ ≤ x := le_mul_of_one_le_right hC₂_pos.le (fac_ge_one _)
  have hx_ge1 : 1 ≤ x := by linarith
  have hm_ge3 : 3 ≤ m := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos k)
  have hM_succ : M (k + 1) = (x * (k + 2 : ℝ)) ^ (3 * m) := by
    dsimp only [M, x, m]
    rw [show 3 ^ (k + 1 + 1) = 3 * 3 ^ (k + 1) by ring, hfac_succ]
    congr 1; ring
  have hM_k : M k = x ^ m := rfl
  rw [hM_succ, hM_k]
  have hsplit : (x * (k + 2 : ℝ)) ^ (3 * m) =
      x ^ m * (k + 2 : ℝ) ^ (3 * m) * (x ^ m) ^ 2 := by
    rw [mul_pow, show 3 * m = m + (m + m) by omega, pow_add, pow_add, pow_two]
    ring
  rw [hsplit]
  have h1 : C₂ ≤ x ^ m := by
    calc C₂ ≤ x := hx_ge
      _ ≤ x ^ m := le_self_pow₀ hx_ge1 (three_pow_ne_zero _)
  have h2 : (k + 2 : ℝ) ^ 3 ≤ (k + 2 : ℝ) ^ (3 * m) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have h12 : C₂ * (k + 2 : ℝ) ^ 3 ≤ x ^ m * (k + 2 : ℝ) ^ (3 * m) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right h12 (sq_nonneg _)

private theorem ex_ratio_strong {θ C₁ C₂ : ℝ} (hΔ : 0 < deltaConst θ)
    (hC₁ : 0 < C₁) (hC₂_gt1 : 1 < C₂) (hC₂_4C₁Δ : 4 * C₁ / deltaConst θ ≤ C₂) (k : ℕ) :
    let a : ℕ → ℝ := fun n ↦ C₁ ^ (n + 1) * ((n + 1).factorial : ℝ) ^ 2
    let M : ℕ → ℝ := fun n ↦ (C₂ * ((n + 1).factorial : ℝ)) ^ (3 ^ (n + 1))
    (a (k + 1) / M (k + 1)) * M k ≤ deltaConst θ / (4 * (k + 1 : ℝ)) * (a k / M k) := by
  intro a M
  have hC₂_pos : 0 < C₂ := by linarith
  have ha_pos : 0 < a k := mul_pos (pow_pos hC₁ _) (pow_pos (fac_pos _) _)
  have hM_pos : ∀ n, 0 < M n := fun n ↦ pow_pos (mul_pos hC₂_pos (fac_pos _)) _
  have hfac_succ : ((k + 2).factorial : ℝ) = (k + 2 : ℝ) * ((k + 1).factorial : ℝ) := by
    have : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
    exact_mod_cast this
  have ha_ratio : a (k + 1) = C₁ * (k + 2 : ℝ) ^ 2 * a k := by
    dsimp only [a]; rw [pow_succ, hfac_succ]; ring
  have hM_lb : C₂ * (k + 2 : ℝ) ^ 3 * (M k) ^ 2 ≤ M (k + 1) := ex_M_lb hC₂_gt1 k
  have h4kC₁ : 4 * (k + 1 : ℝ) * C₁ ≤ deltaConst θ * (C₂ * (k + 2 : ℝ)) := by
    have hC₂_mul : 4 * C₁ ≤ deltaConst θ * C₂ := by
      have := (div_le_iff₀ hΔ).mp hC₂_4C₁Δ; linarith
    calc 4 * (k + 1 : ℝ) * C₁ = (k + 1 : ℝ) * (4 * C₁) := by ring
      _ ≤ (k + 2 : ℝ) * (deltaConst θ * C₂) :=
        mul_le_mul (by linarith) hC₂_mul (by positivity) (by positivity)
      _ = deltaConst θ * (C₂ * (k + 2 : ℝ)) := by ring
  have hmul_goal :
      C₁ * (k + 2 : ℝ) ^ 2 * a k * M k * (4 * (k + 1 : ℝ) * M k) ≤
        deltaConst θ * a k * M (k + 1) := by
    calc C₁ * (k + 2 : ℝ) ^ 2 * a k * M k * (4 * (k + 1 : ℝ) * M k)
        = (4 * (k + 1 : ℝ) * C₁) * ((k + 2 : ℝ) ^ 2 * a k * (M k) ^ 2) := by ring
      _ ≤ (deltaConst θ * (C₂ * (k + 2 : ℝ))) * ((k + 2 : ℝ) ^ 2 * a k * (M k) ^ 2) :=
        mul_le_mul_of_nonneg_right h4kC₁ (by positivity)
      _ = deltaConst θ * a k * (C₂ * (k + 2 : ℝ) ^ 3 * (M k) ^ 2) := by ring
      _ ≤ deltaConst θ * a k * M (k + 1) :=
        mul_le_mul_of_nonneg_left hM_lb (by positivity)
  rw [ha_ratio, div_mul_eq_mul_div, div_mul_div_comm,
    div_le_div_iff₀ (hM_pos (k + 1)) (by positivity [hM_pos k])]
  linarith

private theorem ex_prefix_bound {θ C₁ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (hC₁_ge2 : 2 ≤ C₁) (hC₁_Δ : 4 / deltaConst θ ≤ C₁) {γ : ℕ → ℝ} (hγ_ge1 : ∀ k, 1 ≤ γ k) (k : ℕ) :
    let ε : ℕ → ℝ := fun n ↦ (θ / Real.pi) / 2 ^ (n + 1)
    let a : ℕ → ℝ := fun n ↦ C₁ ^ (n + 1) * ((n + 1).factorial : ℝ) ^ 2
    ∑ l ∈ Finset.range k, a l / γ k ^ ε l ≤
      deltaConst θ * a k / (2 * (k + 1 : ℝ) * γ k ^ (2 * ε k)) := by
  intro ε a
  have hΔ_pos : 0 < deltaConst θ := deltaConst_pos θ
  have hC₁_pos : 0 < C₁ := by linarith
  have hθpi_pos : 0 < θ / Real.pi := div_pos hθ.1 Real.pi_pos
  have ha_pos : ∀ n, 0 < a n := fun n ↦ mul_pos (pow_pos hC₁_pos _) (pow_pos (fac_pos _) _)
  have hγ_pos : ∀ n, 0 < γ n := fun n ↦ by linarith [hγ_ge1 n]
  cases k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have hpow_pos : 0 < γ 0 ^ (2 * ε 0) := Real.rpow_pos_of_pos (hγ_pos 0) _
    exact div_nonneg (mul_nonneg hΔ_pos.le (ha_pos 0).le) (by positivity)
  | succ k =>
    have ha_step : ∀ j, a j ≤ a (j + 1) / 2 := fun j ↦ by
      dsimp only [a]
      have hfac : ((j + 1).factorial : ℝ) ≤ ((j + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      have hsq : ((j + 1).factorial : ℝ) ^ 2 ≤ ((j + 2).factorial : ℝ) ^ 2 :=
        pow_le_pow_left₀ (fac_pos _).le hfac 2
      have hpow : 2 * C₁ ^ (j + 1) ≤ C₁ ^ (j + 2) := by
        calc 2 * C₁ ^ (j + 1) ≤ C₁ * C₁ ^ (j + 1) :=
              mul_le_mul_of_nonneg_right hC₁_ge2 (pow_nonneg hC₁_pos.le _)
          _ = C₁ ^ (j + 2) := by rw [mul_comm, ← pow_succ]
      have hmul : 2 * (C₁ ^ (j + 1) * ((j + 1).factorial : ℝ) ^ 2) ≤
          C₁ ^ (j + 2) * ((j + 2).factorial : ℝ) ^ 2 := by
        calc 2 * (C₁ ^ (j + 1) * ((j + 1).factorial : ℝ) ^ 2)
            = (2 * C₁ ^ (j + 1)) * ((j + 1).factorial : ℝ) ^ 2 := by ring
          _ ≤ C₁ ^ (j + 2) * ((j + 2).factorial : ℝ) ^ 2 :=
            mul_le_mul hpow hsq (by positivity) (by positivity)
      linarith
    have ha_back : ∀ l ≤ k, a l ≤ a k * (1 / 2 : ℝ) ^ (k - l) := by
      intro l hl
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
      clear hl
      induction d with
      | zero => simp
      | succ d ih =>
        have hsub : l + (d + 1) - l = d + 1 := by omega
        have hsub' : l + d - l = d := by omega
        rw [hsub]
        have ih' : a l ≤ a (l + d) * (1 / 2 : ℝ) ^ d := by simpa [hsub'] using ih
        have hst := ha_step (l + d)
        calc a l ≤ a (l + d) * (1 / 2 : ℝ) ^ d := ih'
          _ ≤ (a (l + d + 1) / 2) * (1 / 2 : ℝ) ^ d :=
            mul_le_mul_of_nonneg_right hst (by positivity)
          _ = a (l + (d + 1)) * (1 / 2 : ℝ) ^ (d + 1) := by
            rw [show l + d + 1 = l + (d + 1) by omega, pow_succ]; ring
    have hsum_a : ∑ l ∈ Finset.range (k + 1), a l ≤ 2 * a k := by
      calc ∑ l ∈ Finset.range (k + 1), a l
          ≤ ∑ l ∈ Finset.range (k + 1), a k * (1 / 2 : ℝ) ^ (k - l) :=
            Finset.sum_le_sum fun l hl ↦ ha_back l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
        _ = a k * ∑ l ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (k - l) := by rw [← Finset.mul_sum]
        _ = a k * ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i := by
            congr 1
            refine Finset.sum_nbij (fun l ↦ k - l) ?_ ?_ ?_ ?_
            · intro l hl; rw [Finset.mem_range] at hl ⊢; omega
            · intro l₁ hl₁ l₂ hl₂ heq
              dsimp only at heq
              rw [Finset.mem_coe, Finset.mem_range] at hl₁ hl₂; omega
            · intro i hi
              rw [Finset.mem_coe, Finset.mem_range] at hi
              exact ⟨k - i, by rw [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
            · intro _ _; rfl
        _ ≤ a k * 2 := mul_le_mul_of_nonneg_left (sum_geom_half_le (k + 1)) (ha_pos k).le
        _ = 2 * a k := by ring
    have h2a_le : 2 * a k ≤ deltaConst θ * a (k + 1) / (2 * (k + 1 + 1 : ℝ)) := by
      have hfac_succ : ((k + 2).factorial : ℝ) = (k + 2 : ℝ) * ((k + 1).factorial : ℝ) := by
        have : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
        exact_mod_cast this
      have ha_ratio : a (k + 1) = C₁ * (k + 2 : ℝ) ^ 2 * a k := by
        dsimp only [a]; rw [pow_succ, hfac_succ]; ring
      rw [ha_ratio, le_div_iff₀ (by positivity)]
      have hC₁_mul : 4 ≤ deltaConst θ * C₁ := by
        have := (div_le_iff₀ hΔ_pos).mp hC₁_Δ; linarith
      have hk2_ge1 : (1 : ℝ) ≤ (k + 2 : ℝ) := by linarith
      have hsq : (k + 2 : ℝ) ≤ (k + 2 : ℝ) ^ 2 := by nlinarith
      calc 2 * a k * (2 * (k + 1 + 1 : ℝ)) = 4 * (k + 2 : ℝ) * a k := by ring
        _ ≤ (deltaConst θ * C₁) * (k + 2 : ℝ) ^ 2 * a k := by
          have : 4 * (k + 2 : ℝ) ≤ deltaConst θ * C₁ * (k + 2 : ℝ) ^ 2 :=
            mul_le_mul hC₁_mul hsq (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right this (ha_pos k).le
        _ = deltaConst θ * (C₁ * (k + 2 : ℝ) ^ 2 * a k) := by ring
    have hterm_le : ∀ l ∈ Finset.range (k + 1),
        a l / γ (k + 1) ^ ε l ≤ a l / γ (k + 1) ^ (2 * ε (k + 1)) := by
      intro l hl
      rw [Finset.mem_range] at hl
      have hε_le : 2 * ε (k + 1) ≤ ε l := by
        dsimp only [ε]
        have hpow : (2 : ℝ) ^ (l + 1) ≤ (2 : ℝ) ^ (k + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        calc 2 * ((θ / Real.pi) / 2 ^ (k + 1 + 1))
            = (θ / Real.pi) / 2 ^ (k + 1) := by rw [pow_succ]; ring
          _ ≤ (θ / Real.pi) / 2 ^ (l + 1) :=
            div_le_div_of_nonneg_left hθpi_pos.le (by positivity) hpow
      exact div_le_div_of_nonneg_left (ha_pos l).le (Real.rpow_pos_of_pos (hγ_pos _) _)
        (Real.rpow_le_rpow_of_exponent_le (hγ_ge1 _) hε_le)
    calc ∑ l ∈ Finset.range (k + 1), a l / γ (k + 1) ^ ε l
        ≤ ∑ l ∈ Finset.range (k + 1), a l / γ (k + 1) ^ (2 * ε (k + 1)) :=
          Finset.sum_le_sum hterm_le
      _ = (∑ l ∈ Finset.range (k + 1), a l) / γ (k + 1) ^ (2 * ε (k + 1)) := by
          rw [Finset.sum_div]
      _ ≤ (2 * a k) / γ (k + 1) ^ (2 * ε (k + 1)) :=
          div_le_div_of_nonneg_right hsum_a (Real.rpow_pos_of_pos (hγ_pos _) _).le
      _ ≤ (deltaConst θ * a (k + 1) / (2 * (k + 1 + 1 : ℝ))) / γ (k + 1) ^ (2 * ε (k + 1)) :=
          div_le_div_of_nonneg_right h2a_le (Real.rpow_pos_of_pos (hγ_pos _) _).le
      _ = deltaConst θ * a (k + 1) / (2 * (↑(k + 1) + 1 : ℝ) * γ (k + 1) ^ (2 * ε (k + 1))) := by
          push_cast; rw [div_div]

private theorem ex_log_summable {θ C₁ C₂ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (hC₁_pos : 0 < C₁) (hC₂_ge4 : 4 ≤ C₂)
    {M γ b : ℕ → ℝ} (hM_def : ∀ k, M k = (C₂ * ((k + 1).factorial : ℝ)) ^ (3 ^ (k + 1)))
    (hγ_def : ∀ k, γ k = M k ^ (((θ / Real.pi) / 2 ^ (k + 1))⁻¹))
    (hb_def : ∀ k, b k = (C₁ ^ (k + 1) * ((k + 1).factorial : ℝ) ^ 2) / M k)
    (hb_pos : ∀ k, 0 < b k)
    (hb_summable : Summable b)
    (hb_ratio_strong : ∀ k, b (k + 1) * M k ≤ deltaConst θ / (4 * (k + 1 : ℝ)) * b k) :
    Summable (fun k ↦ (C₁ ^ (k + 1) * ((k + 1).factorial : ℝ) ^ 2) *
      Real.log (1 + γ k ^ 2) / M k) := by
  have hC₂_gt1 : 1 < C₂ := by linarith
  have hC₂_pos : 0 < C₂ := by linarith
  have hθpi_pos : 0 < θ / Real.pi := div_pos hθ.1 Real.pi_pos
  have hM_pos : ∀ k, 0 < M k := fun k ↦ by
    rw [hM_def]; exact pow_pos (mul_pos hC₂_pos (fac_pos _)) _
  have hγ_ge2 : ∀ k, 2 ≤ γ k := fun k ↦ by
    have hM_ge4 : 4 ≤ M k := by
      rw [hM_def]
      calc (4 : ℝ) ≤ C₂ := hC₂_ge4
        _ ≤ C₂ * ((k + 1).factorial : ℝ) := le_mul_of_one_le_right hC₂_pos.le (fac_ge_one _)
        _ ≤ (C₂ * ((k + 1).factorial : ℝ)) ^ (3 ^ (k + 1)) :=
          le_self_pow₀ (by nlinarith [fac_ge_one (k + 1)]) (three_pow_ne_zero _)
    have hε_pos : 0 < (θ / Real.pi) / 2 ^ (k + 1) := div_pos hθpi_pos (by positivity)
    have hε_le1 : (θ / Real.pi) / 2 ^ (k + 1) ≤ 1 := by
      have hθpi_lt : θ / Real.pi < 1 / 2 := by
        rw [div_lt_div_iff₀ Real.pi_pos (by norm_num : (0 : ℝ) < 2)]; linarith [hθ.2]
      have h2 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
      calc (θ / Real.pi) / 2 ^ (k + 1) ≤ (θ / Real.pi) / 1 :=
            div_le_div_of_nonneg_left hθpi_pos.le (by norm_num) h2
        _ ≤ 1 := by linarith
    have hinv_ge : (1 : ℝ) ≤ ((θ / Real.pi) / 2 ^ (k + 1))⁻¹ :=
      (one_le_inv₀ hε_pos).mpr hε_le1
    rw [hγ_def]
    calc (2 : ℝ) ≤ M k := by linarith
      _ = M k ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ M k ^ ((θ / Real.pi) / 2 ^ (k + 1))⁻¹ :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hinv_ge
  let c : ℕ → ℝ := fun k ↦ (6 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) * b k
  have hc_pos : ∀ k, 0 < c k := fun k ↦
    mul_pos (mul_pos (pow_pos (by norm_num) _) (fac_pos _)) (hb_pos k)
  have hc_ratio : ∀ k ≥ 1, c (k + 1) ≤ c k / 2 := by
    intro k hk
    have hfac_succ : ((k + 2).factorial : ℝ) = (k + 2 : ℝ) * ((k + 1).factorial : ℝ) := by
      have : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
      exact_mod_cast this
    have h3k2_le_M : 3 * (k + 2 : ℝ) ≤ M k := by
      rw [hM_def]
      have h3ge : 3 ≤ 3 ^ (k + 1) := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos k)
      have hfac_ge : (k + 1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by
        exact_mod_cast Nat.self_le_factorial (k + 1)
      have hbase : 4 * (k + 1 : ℝ) ≤ C₂ * ((k + 1).factorial : ℝ) :=
        mul_le_mul hC₂_ge4 hfac_ge (by positivity) (by positivity)
      have hbase_ge1 : (1 : ℝ) ≤ C₂ * ((k + 1).factorial : ℝ) := by linarith
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      calc 3 * (k + 2 : ℝ) ≤ 4 * (k + 1 : ℝ) + 4 * (k + 1 : ℝ) := by linarith
        _ ≤ (4 * (k + 1 : ℝ)) ^ 2 := by nlinarith
        _ ≤ (C₂ * ((k + 1).factorial : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hbase 2
        _ ≤ (C₂ * ((k + 1).factorial : ℝ)) ^ (3 ^ (k + 1)) :=
          pow_le_pow_right₀ hbase_ge1 (by omega)
    have h1 := hb_ratio_strong k
    have hΔ_lt1 : deltaConst θ < 1 := deltaConst_lt_one θ
    have hcoeff : deltaConst θ / (4 * (k + 1 : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hbm : b (k + 1) * M k ≤ b k / 4 := by
      have h3 : deltaConst θ / (4 * (k + 1 : ℝ)) * b k ≤ (1 / 4) * b k :=
        mul_le_mul_of_nonneg_right hcoeff (hb_pos k).le
      linarith
    have h12 : 12 * (k + 2 : ℝ) * b (k + 1) ≤ b k := by
      have : 3 * (k + 2 : ℝ) * b (k + 1) ≤ b (k + 1) * M k := by
        nlinarith [hb_pos (k + 1)]
      linarith
    dsimp only [c]
    rw [pow_succ, hfac_succ]
    have hpos_fac : (0 : ℝ) < (6 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) := by positivity
    nlinarith
  have hc_le : ∀ j, c (1 + j) ≤ c 1 * (1 / 2 : ℝ) ^ j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      calc c (1 + (j + 1)) = c ((1 + j) + 1) := by ring_nf
        _ ≤ c (1 + j) / 2 := hc_ratio (1 + j) (by omega)
        _ ≤ (c 1 * (1 / 2 : ℝ) ^ j) / 2 := by linarith
        _ = c 1 * (1 / 2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
  have hc_summable : Summable c := by
    have hdom : Summable (fun j : ℕ ↦ c 1 * (1 / 2 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (c 1)
    have hshift : Summable (fun j ↦ c (1 + j)) :=
      Summable.of_nonneg_of_le (fun j ↦ (hc_pos _).le) hc_le hdom
    exact (summable_nat_add_iff 1).mp (hshift.congr fun j ↦ by ring_nf)
  have hlog_bound : ∀ k,
      (C₁ ^ (k + 1) * ((k + 1).factorial : ℝ) ^ 2) * Real.log (1 + γ k ^ 2) / M k ≤
        Real.log 2 * b k + (2 * Real.pi / θ) * C₂ * c k := fun k ↦ by
    have h1_le : 1 + γ k ^ 2 ≤ 2 * γ k ^ 2 := by nlinarith [hγ_ge2 k]
    have hlog1 : Real.log (1 + γ k ^ 2) ≤ Real.log (2 * γ k ^ 2) :=
      Real.log_le_log (by positivity) h1_le
    have hγ_pos : 0 < γ k := by linarith [hγ_ge2 k]
    have hlog2 : Real.log (2 * γ k ^ 2) =
        Real.log 2 + 2 * ((θ / Real.pi) / 2 ^ (k + 1))⁻¹ * Real.log (M k) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hγ_def k,
        Real.log_rpow (hM_pos k)]
      ring
    have hlogM : Real.log (M k) ≤ (3 : ℝ) ^ (k + 1) * (C₂ * ((k + 1).factorial : ℝ)) := by
      rw [hM_def, Real.log_pow]
      have hle : Real.log (C₂ * ((k + 1).factorial : ℝ)) ≤ C₂ * ((k + 1).factorial : ℝ) :=
        Real.log_le_self (by positivity)
      have hcast : ((3 ^ (k + 1) : ℕ) : ℝ) = (3 : ℝ) ^ (k + 1) := by push_cast; rfl
      rw [hcast]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    have hε_inv : ((θ / Real.pi) / 2 ^ (k + 1))⁻¹ = (Real.pi / θ) * (2 : ℝ) ^ (k + 1) := by
      field_simp
    have h6 : (2 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (k + 1) = (6 : ℝ) ^ (k + 1) := by
      rw [← mul_pow]; norm_num
    have hlog_tot : Real.log (1 + γ k ^ 2) ≤
        Real.log 2 + (2 * Real.pi / θ) * C₂ * ((6 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hlogM
        (show 0 ≤ 2 * ((θ / Real.pi) / 2 ^ (k + 1))⁻¹ by positivity)
      have hsimp : 2 * ((θ / Real.pi) / 2 ^ (k + 1))⁻¹ *
          ((3 : ℝ) ^ (k + 1) * (C₂ * ((k + 1).factorial : ℝ))) =
          (2 * Real.pi / θ) * C₂ * ((6 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ)) := by
        rw [hε_inv]
        calc 2 * (Real.pi / θ * (2 : ℝ) ^ (k + 1)) *
              ((3 : ℝ) ^ (k + 1) * (C₂ * ((k + 1).factorial : ℝ)))
            = (2 * Real.pi / θ) * C₂ *
                (((2 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (k + 1)) * ((k + 1).factorial : ℝ)) := by ring
          _ = _ := by rw [h6]
      linarith
    rw [mul_div_right_comm, ← hb_def k]
    have hmul := mul_le_mul_of_nonneg_left hlog_tot (hb_pos k).le
    dsimp only [c]
    linarith
  have hdom : Summable (fun k ↦ Real.log 2 * b k + (2 * Real.pi / θ) * C₂ * c k) :=
    (hb_summable.mul_left (Real.log 2)).add (hc_summable.mul_left ((2 * Real.pi / θ) * C₂))
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) hlog_bound hdom
  have hlog_nn : 0 ≤ Real.log (1 + γ k ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg (γ k)])
  have ha_nn : 0 ≤ C₁ ^ (k + 1) * ((k + 1).factorial : ℝ) ^ 2 := by positivity
  exact div_nonneg (mul_nonneg ha_nn hlog_nn) (hM_pos k).le

/-- Explicit witness (`\label{ex:coefficients-arbitrary-slope}` and `\label{cond:sum-for-l1}`):
for any `θ ∈ (0, π / 2)`, there exist constants `C₁, C₂ > 1` and `P : SlopeSeriesParams θ`
with `ε_k = (θ / π) / 2^{k+1}`, `a_k = C₁^{k+1} ((k+1)!)²`, `γ_k^{ε_k} = (C₂ (k+1)!)^{3^{k+1}}`,
satisfying also `HasSmallArgCond P` and `HasLogAndInvEpsSummable P`. -/
theorem exists_slopeSeriesParams_example {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    ∃ (C₁ C₂ : ℝ) (P : SlopeSeriesParams θ),
      1 < C₁ ∧ 1 < C₂ ∧
      (∀ k, P.ε k = (θ / Real.pi) / 2 ^ (k + 1)) ∧
      (∀ k, P.a k = C₁ ^ (k + 1) * ((k + 1).factorial : ℝ) ^ 2) ∧
      (∀ k, P.γ k ^ P.ε k = (C₂ * ((k + 1).factorial : ℝ)) ^ (3 ^ (k + 1))) ∧
      HasSmallArgCond P ∧
      HasLogAndInvEpsSummable P := by
  have hΔ_pos : 0 < deltaConst θ := deltaConst_pos θ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθpi_pos : 0 < θ / Real.pi := div_pos hθ.1 hpi
  have hθpi_lt : θ / Real.pi < 1 / 2 := by
    rw [div_lt_div_iff₀ hpi (by norm_num : (0 : ℝ) < 2)]
    linarith [hθ.2]
  set C₁ : ℝ := max 2 (4 / deltaConst θ)
  have hC₁_ge2 : 2 ≤ C₁ := le_max_left _ _
  have hC₁_gt1 : 1 < C₁ := by linarith
  have hC₁_pos : 0 < C₁ := by linarith
  have hC₁_Δ : 4 / deltaConst θ ≤ C₁ := le_max_right _ _
  set C₂ : ℝ := max 4 (max (2 * C₁) (4 * C₁ / deltaConst θ))
  have hC₂_ge4 : 4 ≤ C₂ := le_max_left _ _
  have hC₂_gt1 : 1 < C₂ := by linarith
  have hC₂_pos : 0 < C₂ := by linarith
  have hC₂_2C₁ : 2 * C₁ ≤ C₂ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC₂_4C₁Δ : 4 * C₁ / deltaConst θ ≤ C₂ := le_trans (le_max_right _ _) (le_max_right _ _)
  let ε : ℕ → ℝ := fun k ↦ (θ / Real.pi) / 2 ^ (k + 1)
  let a : ℕ → ℝ := fun k ↦ C₁ ^ (k + 1) * ((k + 1).factorial : ℝ) ^ 2
  let M : ℕ → ℝ := fun k ↦ (C₂ * ((k + 1).factorial : ℝ)) ^ (3 ^ (k + 1))
  let γ : ℕ → ℝ := fun k ↦ M k ^ (ε k)⁻¹
  let θseq : ℕ → ℝ := fun k ↦ if k % 2 = 1 then θ - Real.pi * ε k else -θ + Real.pi * ε k
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ div_pos hθpi_pos (by positivity)
  have hε_lt_half : ∀ k, ε k < 1 / 2 := fun k ↦ by
    dsimp only [ε]
    have h2 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
    calc (θ / Real.pi) / 2 ^ (k + 1) ≤ (θ / Real.pi) / 1 :=
          div_le_div_of_nonneg_left hθpi_pos.le (by norm_num) h2
      _ < 1 / 2 := by simpa using hθpi_lt
  have hpi_ε : ∀ k, Real.pi * ε k ≤ θ := fun k ↦ by
    dsimp only [ε]
    have h2 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
    have : Real.pi * ((θ / Real.pi) / 2 ^ (k + 1)) = θ / 2 ^ (k + 1) := by field_simp
    rw [this]
    exact div_le_self hθ.1.le h2
  have ha_pos : ∀ k, 0 < a k := fun k ↦ mul_pos (pow_pos hC₁_pos _) (pow_pos (fac_pos _) _)
  have hM_ge_C₂ : ∀ k, C₂ ^ (3 ^ (k + 1)) ≤ M k := fun k ↦
    pow_le_pow_left₀ hC₂_pos.le (le_mul_of_one_le_right hC₂_pos.le (fac_ge_one _)) _
  have hM_gt1 : ∀ k, 1 < M k := fun k ↦
    lt_of_lt_of_le (one_lt_pow₀ hC₂_gt1 (three_pow_ne_zero _)) (hM_ge_C₂ k)
  have hM_ge4 : ∀ k, 4 ≤ M k := fun k ↦ by
    calc (4 : ℝ) ≤ C₂ := hC₂_ge4
      _ ≤ C₂ ^ (3 ^ (k + 1)) := le_self_pow₀ hC₂_gt1.le (three_pow_ne_zero _)
      _ ≤ M k := hM_ge_C₂ k
  have hM_pos : ∀ k, 0 < M k := fun k ↦ by linarith [hM_gt1 k]
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ Real.rpow_pos_of_pos (hM_pos k) _
  have hγ_rpow_ε : ∀ k, γ k ^ ε k = M k := fun k ↦ by
    dsimp only [γ]
    rw [← Real.rpow_mul (hM_pos k).le, inv_mul_cancel₀ (hε_pos k).ne', Real.rpow_one]
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        (tendsto_add_atTop_nat 1)
    simpa [ε] using tendsto_const_nhds.div_atTop hpow
  have hγ_ge_M : ∀ k, M k ≤ γ k := fun k ↦ by
    dsimp only [γ]
    have hinv_ge : (1 : ℝ) ≤ (ε k)⁻¹ := by
      rw [one_le_inv₀ (hε_pos k)]; linarith [hε_lt_half k]
    calc M k = M k ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ M k ^ (ε k)⁻¹ := Real.rpow_le_rpow_of_exponent_le (hM_gt1 k).le hinv_ge
  have hγ_ge1 : ∀ k, 1 ≤ γ k := fun k ↦ le_trans (hM_gt1 k).le (hγ_ge_M k)
  have hγ0_ge : 2 ≤ γ 0 := by linarith [hM_ge4 0, hγ_ge_M 0]
  have hγ_sq_lt : ∀ k, (γ k) ^ 2 < γ (k + 1) := fun k ↦ by
    have hε_succ : ε (k + 1) = ε k / 2 := by dsimp only [ε]; rw [pow_succ]; ring
    have hM_le : M k ^ 3 ≤ M (k + 1) := by
      dsimp only [M]
      rw [← pow_mul, mul_comm (3 ^ (k + 1)) 3, ← pow_succ']
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have hfac : ((k + 1).factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      exact mul_le_mul_of_nonneg_left hfac hC₂_pos.le
    have hγ_cube : (γ k) ^ 3 ≤ γ (k + 1) := by
      calc (γ k) ^ 3 = (γ k) ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast _ 3).symm
        _ = (M k ^ (ε k)⁻¹) ^ ((3 : ℕ) : ℝ) := rfl
        _ = (M k ^ ((3 : ℕ) : ℝ)) ^ (ε k)⁻¹ := by
          rw [← Real.rpow_mul (hM_pos k).le, ← Real.rpow_mul (hM_pos k).le, mul_comm]
        _ = (M k ^ 3) ^ (ε k)⁻¹ := by rw [Real.rpow_natCast]
        _ ≤ M (k + 1) ^ (ε k)⁻¹ :=
          Real.rpow_le_rpow (pow_nonneg (hM_pos k).le 3) hM_le (inv_nonneg.mpr (hε_pos k).le)
        _ ≤ M (k + 1) ^ (ε (k + 1))⁻¹ := by
          refine Real.rpow_le_rpow_of_exponent_le (hM_gt1 (k + 1)).le ?_
          rw [hε_succ]
          have : (ε k / 2)⁻¹ = 2 * (ε k)⁻¹ := by field_simp
          rw [this]; linarith [inv_pos.mpr (hε_pos k)]
        _ = γ (k + 1) := rfl
    have hγk_gt1 : 1 < γ k := lt_of_lt_of_le (hM_gt1 k) (hγ_ge_M k)
    have hsq_lt : (γ k) ^ 2 < (γ k) ^ 3 := by
      have : (γ k) ^ 3 = (γ k) ^ 2 * γ k := by ring
      rw [this]; exact lt_mul_of_one_lt_right (sq_pos_of_pos (hγ_pos k)) hγk_gt1
    exact lt_of_lt_of_le hsq_lt hγ_cube
  let b : ℕ → ℝ := fun k ↦ a k / M k
  have hb_pos : ∀ k, 0 < b k := fun k ↦ div_pos (ha_pos k) (hM_pos k)
  have hb_ratio_strong : ∀ k,
      b (k + 1) * M k ≤ deltaConst θ / (4 * (k + 1 : ℝ)) * b k :=
    ex_ratio_strong hΔ_pos hC₁_pos hC₂_gt1 hC₂_4C₁Δ
  have hb_quarter : ∀ k, b (k + 1) ≤ b k / 4 := fun k ↦ by
    have h1 := hb_ratio_strong k
    have hΔ_lt1 : deltaConst θ < 1 := deltaConst_lt_one θ
    have hcoeff : deltaConst θ / (4 * (k + 1 : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 4 * b (k + 1) ≤ b (k + 1) * M k := by
      nlinarith [hM_ge4 k, hb_pos (k + 1)]
    have h3 : deltaConst θ / (4 * (k + 1 : ℝ)) * b k ≤ (1 / 4) * b k :=
      mul_le_mul_of_nonneg_right hcoeff (hb_pos k).le
    have h4 : 4 * b (k + 1) ≤ (1 / 4) * b k := le_trans (le_trans h2 h1) h3
    linarith [hb_pos (k + 1)]
  have hb_ratio_half : ∀ k, b (k + 1) ≤ b k / 2 := fun k ↦ by
    linarith [hb_quarter k, hb_pos k]
  have hb_le_geom : ∀ k j, b (k + j) ≤ b k * (1 / 2 : ℝ) ^ j := fun k j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      calc b (k + (j + 1)) = b ((k + j) + 1) := by ring_nf
        _ ≤ b (k + j) / 2 := hb_ratio_half (k + j)
        _ ≤ (b k * (1 / 2 : ℝ) ^ j) / 2 := by linarith
        _ = b k * (1 / 2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
  have hb_summable : Summable b := by
    have hdom : Summable (fun j : ℕ ↦ b 0 * (1 / 2 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (b 0)
    exact Summable.of_nonneg_of_le (fun j ↦ (hb_pos j).le)
      (fun j ↦ by simpa using hb_le_geom 0 j) hdom
  have htsum_b_le : ∑' l, b l ≤ γ 0 / 2 := by
    have hdom : Summable (fun j : ℕ ↦ b 0 * (1 / 2 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (b 0)
    have hsum_le : ∑' l, b l ≤ 2 * b 0 := by
      calc ∑' l, b l ≤ ∑' j, b 0 * (1 / 2 : ℝ) ^ j :=
            hb_summable.tsum_le_tsum (fun j ↦ by simpa using hb_le_geom 0 j) hdom
        _ = b 0 * ∑' j, (1 / 2 : ℝ) ^ j := tsum_mul_left
        _ = 2 * b 0 := by rw [tsum_geom_half_eq]; ring
    have hb0_le : 2 * b 0 ≤ 1 := by
      dsimp only [b, a, M]
      have hfac1 : ((0 + 1).factorial : ℝ) = 1 := by norm_num
      simp only [hfac1, mul_one, one_pow, zero_add, pow_one]
      rw [mul_div_assoc', div_le_one (by positivity)]
      calc 2 * C₁ ≤ C₂ := hC₂_2C₁
        _ ≤ C₂ ^ (3 : ℕ) := le_self_pow₀ hC₂_gt1.le (by norm_num)
    linarith [hγ0_ge]
  have hsum_prefix : ∀ k,
      ∑ l ∈ Finset.range k, a l / γ k ^ ε l ≤
        deltaConst θ * a k / (2 * (k + 1 : ℝ) * γ k ^ (2 * ε k)) :=
    ex_prefix_bound hθ hC₁_ge2 hC₁_Δ hγ_ge1
  have htsum_tail : ∀ k,
      ∑' j, a (k + 1 + j) / γ (k + 1 + j) ^ ε (k + 1 + j) ≤
        deltaConst θ * a k / (2 * (k + 1 : ℝ) * γ k ^ (2 * ε k)) := fun k ↦ by
    have hshift : Summable (fun j ↦ b (k + 1 + j)) :=
      (summable_nat_add_iff (k + 1)).mpr hb_summable |>.congr fun j ↦ by ring_nf
    have hdom : Summable (fun j : ℕ ↦ b (k + 1) * (1 / 2 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (b (k + 1))
    have hsum_le : ∑' j, b (k + 1 + j) ≤ 2 * b (k + 1) := by
      calc ∑' j, b (k + 1 + j) ≤ ∑' j, b (k + 1) * (1 / 2 : ℝ) ^ j :=
            hshift.tsum_le_tsum (fun j ↦ hb_le_geom (k + 1) j) hdom
        _ = b (k + 1) * ∑' j, (1 / 2 : ℝ) ^ j := tsum_mul_left
        _ = 2 * b (k + 1) := by rw [tsum_geom_half_eq]; ring
    have h2b : 2 * b (k + 1) ≤ deltaConst θ * a k / (2 * (k + 1 : ℝ) * γ k ^ (2 * ε k)) := by
      have h1 := hb_ratio_strong k
      have hγ2 : γ k ^ (2 * ε k) = (M k) ^ 2 := by
        rw [mul_comm, Real.rpow_mul (hγ_pos k).le, hγ_rpow_ε k, Real.rpow_two]
      rw [hγ2]
      have hMk_pos := hM_pos k
      have h2 : 2 * b (k + 1) * M k ≤ 2 * (deltaConst θ / (4 * (k + 1 : ℝ)) * b k) := by linarith
      have h3 : 2 * b (k + 1) ≤ (2 * (deltaConst θ / (4 * (k + 1 : ℝ)) * b k)) / M k :=
        (le_div_iff₀ hMk_pos).mpr h2
      have heq : (2 * (deltaConst θ / (4 * (k + 1 : ℝ)) * b k)) / M k =
          deltaConst θ * a k / (2 * (k + 1 : ℝ) * (M k) ^ 2) := by
        dsimp only [b]; field_simp; ring
      linarith
    have heq_fn : (fun j ↦ a (k + 1 + j) / γ (k + 1 + j) ^ ε (k + 1 + j)) =
        fun j ↦ b (k + 1 + j) := by
      funext j; dsimp only [b]; rw [hγ_rpow_ε]
    rw [heq_fn]
    exact le_trans hsum_le h2b
  let P : SlopeSeriesParams θ := {
    a := a
    γ := γ
    ε := ε
    θseq := θseq
    a_pos := ha_pos
    γ_pos := hγ_pos
    ε_pos := hε_pos
    pi_mul_ε_le := hpi_ε
    ε_tendsto_zero := hε_tendsto
    θseq_even := fun k ↦ by
      dsimp only [θseq]
      simp only [show (2 * k + 1) % 2 = 1 by omega, ↓reduceIte]
      ring
    θseq_odd := fun k ↦ by
      dsimp only [θseq]
      simp only [show (2 * k) % 2 = 0 by omega, zero_ne_one, ↓reduceIte]
      ring
    summable_step := hb_summable.congr fun l ↦ by dsimp only [b]; rw [hγ_rpow_ε]
    tsum_step_le := by
      have : (fun l ↦ a l / γ l ^ ε l) = b := by funext l; dsimp only [b]; rw [hγ_rpow_ε]
      rw [this]; exact htsum_b_le
    γ_zero_ge := hγ0_ge
    γ_sq_lt := hγ_sq_lt
  }
  have hInvEps_summable : Summable (fun k ↦ P.a k / (P.ε k * P.γ k ^ P.ε k)) := by
    have hb_le_q : ∀ k, b k ≤ b 0 * (1 / 4 : ℝ) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        calc b (k + 1) ≤ b k / 4 := hb_quarter k
          _ ≤ (b 0 * (1 / 4 : ℝ) ^ k) / 4 := by linarith
          _ = b 0 * (1 / 4 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    have hgeom : Summable (fun k : ℕ ↦ (Real.pi / θ) * 2 * b 0 * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hdom : Summable (fun k : ℕ ↦ (Real.pi / θ) * (2 : ℝ) ^ (k + 1) * b k) := by
      refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hgeom
      · exact mul_nonneg (mul_nonneg (div_nonneg hpi.le hθ.1.le) (by positivity)) (hb_pos k).le
      · have h2q : (2 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ k := by
          rw [pow_succ, mul_comm ((2 : ℝ) ^ k) 2, mul_assoc, ← mul_pow]; norm_num
        have hmul_nn : 0 ≤ (Real.pi / θ) * (2 : ℝ) ^ (k + 1) :=
          mul_nonneg (div_nonneg hpi.le hθ.1.le) (by positivity)
        calc (Real.pi / θ) * (2 : ℝ) ^ (k + 1) * b k
            ≤ (Real.pi / θ) * (2 : ℝ) ^ (k + 1) * (b 0 * (1 / 4 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left (hb_le_q k) hmul_nn
          _ = (Real.pi / θ) * b 0 * ((2 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) ^ k) := by ring
          _ = (Real.pi / θ) * 2 * b 0 * (1 / 2 : ℝ) ^ k := by rw [h2q]; ring
    refine hdom.congr fun k ↦ ?_
    change (Real.pi / θ) * (2 : ℝ) ^ (k + 1) * b k = a k / (ε k * γ k ^ ε k)
    rw [hγ_rpow_ε k]
    dsimp only [b, ε]
    field_simp
  have hLog_summable :
      Summable (fun k ↦ P.a k * Real.log (1 + P.γ k ^ 2) / P.γ k ^ P.ε k) := by
    have hbase := ex_log_summable hθ hC₁_pos hC₂_ge4 (M := M) (γ := γ) (b := b)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hb_pos hb_summable hb_ratio_strong
    exact hbase.congr fun k ↦ by change a k * Real.log (1 + γ k ^ 2) / M k = _; rw [hγ_rpow_ε k]
  exact ⟨C₁, C₂, P, hC₁_gt1, hC₂_gt1, fun _ ↦ rfl, fun _ ↦ rfl, hγ_rpow_ε,
    ⟨hsum_prefix, htsum_tail⟩, ⟨hLog_summable, hInvEps_summable⟩⟩

/-! ### Lemma 2.2, Remark 2.3, Remark 2.4, and Half-Plane Bounds -/

private theorem add_γ_mem_slitPlane_of_shifted {θ : ℝ} (P : SlopeSeriesParams θ)
    {z : ℂ} (hz : z + (P.γ 0 : ℂ) ∈ Complex.slitPlane) (k : ℕ) :
    z + (P.γ k : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero] at hz ⊢
  rcases hz with hre | him
  · left
    have hmono : P.γ 0 ≤ P.γ k := P.γ_strictMono.monotone (Nat.zero_le k)
    linarith
  · exact Or.inr him

private theorem add_γ_mem_slitPlane {θ : ℝ} (P : SlopeSeriesParams θ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (k : ℕ) :
    z + (P.γ k : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
  rcases hz with hre | him
  · exact Or.inl (by linarith [P.γ_pos k])
  · exact Or.inr him

private theorem add_γ_ne_zero_of_shifted {θ : ℝ} (P : SlopeSeriesParams θ)
    {z : ℂ} (hz : z + (P.γ 0 : ℂ) ∈ Complex.slitPlane) (k : ℕ) :
    z + (P.γ k : ℂ) ≠ 0 :=
  Complex.slitPlane_ne_zero (add_γ_mem_slitPlane_of_shifted P hz k)

private theorem norm_seriesTerm_le_of_norm_le {θ : ℝ} (hθ : θ < Real.pi / 2)
    (P : SlopeSeriesParams θ) {k₀ : ℕ} {z : ℂ} (hz : ‖z‖ ≤ P.γ k₀ / 2)
    {l : ℕ} (hl : k₀ < l) :
    ‖seriesTerm P l z‖ ≤ 2 * (P.a l / P.γ l ^ P.ε l) := by
  have hγ_ge : 2 * P.γ k₀ ≤ P.γ l := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hl)
    have h1 := P.γ_ge_two_mul_prev k₀
    have h2 := P.γ_strictMono.monotone (Nat.le_add_right (k₀ + 1) m)
    linarith
  have hnorm_lb : P.γ l / 2 ≤ ‖z + (P.γ l : ℂ)‖ := by
    have htri := norm_sub_norm_le (P.γ l : ℂ) (-z)
    simp only [sub_neg_eq_add, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (P.γ_pos l).le] at htri
    rw [add_comm] at htri
    linarith [P.γ_pos k₀]
  rw [norm_seriesTerm]
  have hpow_le : (P.γ l / 2) ^ P.ε l ≤ ‖z + (P.γ l : ℂ)‖ ^ P.ε l :=
    Real.rpow_le_rpow (by positivity [P.γ_pos l]) hnorm_lb (P.ε_pos l).le
  have hdiv_rpow : (P.γ l / 2) ^ P.ε l = P.γ l ^ P.ε l / (2 : ℝ) ^ P.ε l :=
    Real.div_rpow (P.γ_pos l).le (by norm_num) (P.ε l)
  have h2_rpow : (2 : ℝ) ^ P.ε l ≤ 2 := by
    calc (2 : ℝ) ^ P.ε l ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (P.ε_lt_one hθ l).le
      _ = 2 := Real.rpow_one 2
  calc P.a l / ‖z + (P.γ l : ℂ)‖ ^ P.ε l
      ≤ P.a l / (P.γ l / 2) ^ P.ε l :=
        div_le_div_of_nonneg_left (P.a_pos l).le
          (Real.rpow_pos_of_pos (by positivity [P.γ_pos l]) _) hpow_le
    _ = (2 : ℝ) ^ P.ε l * (P.a l / P.γ l ^ P.ε l) := by
        rw [hdiv_rpow]; field_simp
    _ ≤ 2 * (P.a l / P.γ l ^ P.ε l) :=
        mul_le_mul_of_nonneg_right h2_rpow (div_nonneg (P.a_pos l).le (P.γ_rpow_ε_pos l).le)

/-- Summability of the series defining `p(z)` for every `z` with `z + γ_0 ∈ slitPlane`. -/
theorem summable_seriesTerm_of_mem_slitPlane_shifted {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) {z : ℂ} (_hz : z + (P.γ 0 : ℂ) ∈ Complex.slitPlane) :
    Summable (fun k ↦ seriesTerm P k z) := by
  obtain ⟨k₀, hk₀⟩ := (P.γ_tendsto_atTop.eventually_ge_atTop (2 * ‖z‖)).exists
  have hz_le : ‖z‖ ≤ P.γ k₀ / 2 := by linarith
  have hdom : Summable (fun l ↦ 2 * (P.a l / P.γ l ^ P.ε l)) :=
    P.summable_step.mul_left 2
  refine Summable.of_norm_bounded_eventually_nat hdom ?_
  filter_upwards [eventually_gt_atTop k₀] with l hl
  exact norm_seriesTerm_le_of_norm_le hθ.2 P hz_le hl

/-- The series `p` is holomorphic on the shifted slit plane `{z | z + γ_0 ∈ slitPlane}`. -/
theorem differentiableOn_seriesMap_slitPlane_shifted {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) :
    DifferentiableOn ℂ (seriesMap P) {z : ℂ | z + (P.γ 0 : ℂ) ∈ Complex.slitPlane} := by
  set U : Set ℂ := {z : ℂ | z + (P.γ 0 : ℂ) ∈ Complex.slitPlane}
  have hU_open : IsOpen U :=
    Complex.isOpen_slitPlane.preimage (continuous_id.add continuous_const)
  have hterm_diff : ∀ k, DifferentiableOn ℂ (fun z ↦ seriesTerm P k z) U := fun k z hz ↦ by
    have hadd : DifferentiableAt ℂ (fun w : ℂ ↦ w + (P.γ k : ℂ)) z :=
      differentiableAt_id.add (differentiableAt_const _)
    have hcpow : DifferentiableAt ℂ (fun w : ℂ ↦ (w + (P.γ k : ℂ)) ^ (P.ε k : ℂ)) z :=
      hadd.cpow_const (add_γ_mem_slitPlane_of_shifted P hz k)
    have hne : (z + (P.γ k : ℂ)) ^ (P.ε k : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (add_γ_ne_zero_of_shifted P hz k)]
      exact Complex.exp_ne_zero _
    have hdiv : DifferentiableAt ℂ (fun w ↦ seriesTerm P k w) z := by
      have hfn : (fun w ↦ seriesTerm P k w) =
          fun w ↦ ((P.a k : ℂ) * Complex.exp (Complex.I * (P.θseq k : ℂ))) /
            (w + (P.γ k : ℂ)) ^ (P.ε k : ℂ) := by
        funext w; exact seriesTerm_def P k w
      rw [hfn]
      exact (differentiableAt_const _).div hcpow hne
    exact hdiv.differentiableWithinAt
  have hpart_diff : ∀ N, DifferentiableOn ℂ (fun z ↦ ∑ k ∈ Finset.range N, seriesTerm P k z) U :=
    fun N ↦ DifferentiableOn.fun_sum fun k _ ↦ hterm_diff k
  have hloc : TendstoLocallyUniformlyOn
      (fun N z ↦ ∑ k ∈ Finset.range N, seriesTerm P k z) (seriesMap P) atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open]
    intro K _hKU hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨k₀, hk₀⟩ := (P.γ_tendsto_atTop.eventually_ge_atTop (2 * R)).exists
    have hdom : Summable (fun l ↦ 2 * (P.a l / P.γ l ^ P.ε l)) :=
      P.summable_step.mul_left 2
    have htsum : TendstoUniformlyOn (fun N z ↦ ∑ k ∈ Finset.range N, seriesTerm P k z)
        (fun z ↦ ∑' k, seriesTerm P k z) atTop K := by
      refine tendstoUniformlyOn_tsum_nat_eventually hdom ?_
      filter_upwards [eventually_gt_atTop k₀] with l hl z hzK
      have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hzK
      exact norm_seriesTerm_le_of_norm_le hθ.2 P (by linarith) hl
    exact htsum
  exact hloc.differentiableOn (Eventually.of_forall hpart_diff) hU_open

/-- The series `p` is holomorphic on `Complex.slitPlane`. -/
theorem differentiableOn_seriesMap_slitPlane {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) :
    DifferentiableOn ℂ (seriesMap P) Complex.slitPlane := by
  refine (differentiableOn_seriesMap_slitPlane_shifted hθ P).mono ?_
  intro z hz
  exact add_γ_mem_slitPlane P hz 0

private theorem arg_seriesTerm_eq {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) (k : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Complex.arg (seriesTerm P k z) = P.θseq k - P.ε k * Complex.arg (z + (P.γ k : ℂ)) := by
  have hw : z + (P.γ k : ℂ) ∈ Complex.slitPlane := add_γ_mem_slitPlane P hz k
  have hw0 : z + (P.γ k : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hw
  have hε0 : 0 < P.ε k := P.ε_pos k
  have harg_lt : Complex.arg (z + (P.γ k : ℂ)) < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hw)
  have harg_gt : -Real.pi < Complex.arg (z + (P.γ k : ℂ)) := Complex.neg_pi_lt_arg _
  set α : ℝ := P.θseq k - P.ε k * Complex.arg (z + (P.γ k : ℂ))
  have hθ_range : α ∈ Ioo (-θ) θ := by
    dsimp only [α]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hodd := P.θseq_odd m
      rw [show m + m = 2 * m by omega] at *
      have hpi_le := P.pi_mul_ε_le (2 * m)
      constructor <;> nlinarith
    · have heven := P.θseq_even m
      have hpi_le := P.pi_mul_ε_le (2 * m + 1)
      constructor <;> nlinarith
  have hangle_Ioc : α ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [hθ_range.1, hθ.2], by linarith [hθ_range.2, hθ.2]⟩
  have hterm_polar : seriesTerm P k z =
      ((P.a k * Real.exp (-P.ε k * Real.log ‖z + (P.γ k : ℂ)‖) : ℝ) : ℂ) *
        (Complex.cos (α : ℂ) + Complex.sin (α : ℂ) * Complex.I) := by
    rw [seriesTerm_def, Complex.cpow_def_of_ne_zero hw0, div_eq_mul_inv, ← Complex.exp_neg,
      mul_assoc, ← Complex.exp_add]
    have hexp_eq : Complex.exp (Complex.I * (P.θseq k : ℂ) + -(Complex.log (z + (P.γ k : ℂ)) *
        (P.ε k : ℂ))) =
        (Real.exp (-P.ε k * Real.log ‖z + (P.γ k : ℂ)‖) : ℂ) *
          (Complex.cos (α : ℂ) + Complex.sin (α : ℂ) * Complex.I) := by
      rw [← Complex.exp_mul_I, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      apply Complex.ext
      · simp [Complex.log_re]; ring
      · simp [Complex.log_im, α]; ring
    rw [hexp_eq, ← mul_assoc, Complex.ofReal_mul]
  rw [hterm_polar]
  exact Complex.arg_mul_cos_add_sin_mul_I
    (mul_pos (P.a_pos k) (Real.exp_pos _)) hangle_Ioc

/-- For even-numbered paper terms (0-based index `2 * k + 1`), the argument of `seriesTerm` lies
in `(θ - 2 π ε_{2k+1}, θ)`. -/
theorem arg_seriesTerm_mem_Ioo_even {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) (k : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Complex.arg (seriesTerm P (2 * k + 1) z) ∈ Ioo (θ - 2 * Real.pi * P.ε (2 * k + 1)) θ := by
  rw [arg_seriesTerm_eq hθ P (2 * k + 1) hz]
  have hw := add_γ_mem_slitPlane P hz (2 * k + 1)
  have harg_lt : Complex.arg (z + (P.γ (2 * k + 1) : ℂ)) < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hw)
  have harg_gt : -Real.pi < Complex.arg (z + (P.γ (2 * k + 1) : ℂ)) := Complex.neg_pi_lt_arg _
  have heven := P.θseq_even k
  have hε := P.ε_pos (2 * k + 1)
  constructor <;> nlinarith

/-- For odd-numbered paper terms (0-based index `2 * k`), the argument of `seriesTerm` lies
in `(-θ, -θ + 2 π ε_{2k})`. -/
theorem arg_seriesTerm_mem_Ioo_odd {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) (k : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Complex.arg (seriesTerm P (2 * k) z) ∈ Ioo (-θ) (-θ + 2 * Real.pi * P.ε (2 * k)) := by
  rw [arg_seriesTerm_eq hθ P (2 * k) hz]
  have hw := add_γ_mem_slitPlane P hz (2 * k)
  have harg_lt : Complex.arg (z + (P.γ (2 * k) : ℂ)) < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hw)
  have harg_gt : -Real.pi < Complex.arg (z + (P.γ (2 * k) : ℂ)) := Complex.neg_pi_lt_arg _
  have hodd := P.θseq_odd k
  have hε := P.ε_pos (2 * k)
  constructor <;> nlinarith

/-- Every term `seriesTerm P k z` maps `Complex.slitPlane` into `openCone θ`. -/
theorem seriesTerm_mem_openCone {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) (k : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    seriesTerm P k z ∈ openCone θ := by
  have hne : seriesTerm P k z ≠ 0 := by
    rw [seriesTerm_def]
    have ha : (P.a k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (P.a_pos k).ne'
    have hexp : Complex.exp (Complex.I * (P.θseq k : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hden : (z + (P.γ k : ℂ)) ^ (P.ε k : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (add_γ_mem_slitPlane P hz k))]
      exact Complex.exp_ne_zero _
    exact div_ne_zero (mul_ne_zero ha hexp) hden
  rw [mem_openCone_iff]
  refine ⟨hne, ?_⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega]
    have h := arg_seriesTerm_mem_Ioo_odd hθ P m hz
    exact ⟨h.1, by linarith [h.2, P.pi_mul_ε_le (2 * m)]⟩
  · have h := arg_seriesTerm_mem_Ioo_even hθ P m hz
    exact ⟨by linarith [h.1, P.pi_mul_ε_le (2 * m + 1)], h.2⟩

/-- The series `p` maps `Complex.slitPlane` into the open cone `openCone θ`. -/
theorem seriesMap_mapsTo_openCone {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) :
    MapsTo (seriesMap P) Complex.slitPlane (openCone θ) := by
  intro z hz
  have hsum : Summable (fun k ↦ seriesTerm P k z) :=
    summable_seriesTerm_of_mem_slitPlane_shifted hθ P (add_γ_mem_slitPlane P hz 0)
  have hsplit : seriesMap P z = seriesTerm P 0 z + ∑' k, seriesTerm P (k + 1) z := by
    rw [seriesMap_def]
    exact hsum.tsum_eq_zero_add
  rw [hsplit]
  refine openCone_add_closure_mem hθ (seriesTerm_mem_openCone hθ P 0 hz) ?_
  have hshift : Summable (fun k ↦ seriesTerm P (k + 1) z) :=
    (summable_nat_add_iff 1).mpr hsum
  have htend : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, seriesTerm P (k + 1) z)
      atTop (𝓝 (∑' k, seriesTerm P (k + 1) z)) := hshift.hasSum.tendsto_sum_nat
  have hpart_mem : ∀ N, 1 ≤ N →
      (∑ k ∈ Finset.range N, seriesTerm P (k + 1) z) ∈ openCone θ := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      cases N with
      | zero =>
        simpa using seriesTerm_mem_openCone hθ P 1 hz
      | succ N =>
        rw [Finset.sum_range_succ]
        exact openCone_add_mem hθ (ih (by omega)) (seriesTerm_mem_openCone hθ P (N + 2) hz)
  exact mem_closure_of_tendsto htend (eventually_atTop.mpr ⟨1, hpart_mem⟩)

/-- The perturbed identity `F(z) = z + p(z)` maps `openCone θ` into itself. -/
theorem perturbedIdMap_mapsTo_openCone {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (P : SlopeSeriesParams θ) :
    MapsTo (perturbedIdMap P) (openCone θ) (openCone θ) := by
  intro z hz
  have hz_slit : z ∈ Complex.slitPlane := by
    rw [mem_openCone_iff_re_pos_and_abs_im_lt hθ] at hz
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hz.1)
  rw [perturbedIdMap_def]
  exact openCone_add_mem hθ hz (seriesMap_mapsTo_openCone hθ P hz_slit)

/-- The perturbed identity `F(z) = z + p(z)` maps every rotated half-plane `H_φ` containing
`openCone θ` into itself. -/
theorem perturbedIdMap_mapsTo_rotatedHalfPlane {θ φ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (hφ : φ ∈ Ioo (0 : ℝ) Real.pi) (hsub : openCone θ ⊆ rotatedHalfPlane φ)
    (P : SlopeSeriesParams θ) :
    MapsTo (perturbedIdMap P) (rotatedHalfPlane φ) (rotatedHalfPlane φ) := by
  intro z hz
  have hz_slit : z ∈ Complex.slitPlane := rotatedHalfPlane_subset_slitPlane hφ hz
  rw [perturbedIdMap_def]
  exact rotatedHalfPlane_add_openCone hsub hz (seriesMap_mapsTo_openCone hθ P hz_slit)

private theorem norm_add_γ_ge_sin_mul {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) Real.pi)
    {z : ℂ} (hz : 0 ≤ (Complex.exp (Complex.I * (φ : ℂ)) * z).im) {γ : ℝ} :
    γ * Real.sin φ ≤ ‖z + (γ : ℂ)‖ := by
  have h1 : ‖Complex.exp (Complex.I * (φ : ℂ)) * (z + (γ : ℂ))‖ = ‖z + (γ : ℂ)‖ := by
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have him : (Complex.exp (Complex.I * (φ : ℂ)) * (z + (γ : ℂ))).im =
      (Complex.exp (Complex.I * (φ : ℂ)) * z).im + γ * Real.sin φ := by
    rw [mul_add, Complex.add_im]
    congr 1
    rw [im_exp_I_mul]
    simp [mul_comm]
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  calc γ * Real.sin φ ≤ (Complex.exp (Complex.I * (φ : ℂ)) * z).im + γ * Real.sin φ := by
        linarith [hsin_pos]
    _ = (Complex.exp (Complex.I * (φ : ℂ)) * (z + (γ : ℂ))).im := him.symm
    _ ≤ |(Complex.exp (Complex.I * (φ : ℂ)) * (z + (γ : ℂ))).im| := le_abs_self _
    _ ≤ ‖Complex.exp (Complex.I * (φ : ℂ)) * (z + (γ : ℂ))‖ := Complex.abs_im_le_norm _
    _ = ‖z + (γ : ℂ)‖ := h1

/-- Uniform bound on `seriesMap P z` on the closed rotated half-plane
`{z | 0 ≤ (e^{i φ} z).im}`. -/
theorem norm_seriesMap_le_of_im_rot_nonneg {θ φ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (hφ : φ ∈ Ioo (0 : ℝ) Real.pi) (P : SlopeSeriesParams θ) {z : ℂ}
    (hz : 0 ≤ (Complex.exp (Complex.I * (φ : ℂ)) * z).im) :
    ‖seriesMap P z‖ ≤ (Real.sin φ)⁻¹ * ∑' k, P.a k / P.γ k ^ P.ε k := by
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have hsin_le1 : Real.sin φ ≤ 1 := Real.sin_le_one φ
  have hterm : ∀ k, ‖seriesTerm P k z‖ ≤ (Real.sin φ)⁻¹ * (P.a k / P.γ k ^ P.ε k) := fun k ↦ by
    rw [norm_seriesTerm]
    have hlb := norm_add_γ_ge_sin_mul hφ hz (γ := P.γ k)
    have hpow : (P.γ k * Real.sin φ) ^ P.ε k ≤ ‖z + (P.γ k : ℂ)‖ ^ P.ε k :=
      Real.rpow_le_rpow (by positivity [P.γ_pos k]) hlb (P.ε_pos k).le
    have hsin_rpow : Real.sin φ ≤ (Real.sin φ) ^ P.ε k := by
      calc Real.sin φ = (Real.sin φ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (Real.sin φ) ^ P.ε k :=
          Real.rpow_le_rpow_of_exponent_ge hsin_pos hsin_le1 (P.ε_lt_one hθ.2 k).le
    calc P.a k / ‖z + (P.γ k : ℂ)‖ ^ P.ε k
        ≤ P.a k / (P.γ k * Real.sin φ) ^ P.ε k :=
          div_le_div_of_nonneg_left (P.a_pos k).le
            (Real.rpow_pos_of_pos (by positivity [P.γ_pos k]) _) hpow
      _ = P.a k / (P.γ k ^ P.ε k * (Real.sin φ) ^ P.ε k) := by
          rw [Real.mul_rpow (P.γ_pos k).le hsin_pos.le]
      _ ≤ P.a k / (P.γ k ^ P.ε k * Real.sin φ) :=
          div_le_div_of_nonneg_left (P.a_pos k).le
            (mul_pos (P.γ_rpow_ε_pos k) hsin_pos)
            (mul_le_mul_of_nonneg_left hsin_rpow (P.γ_rpow_ε_pos k).le)
      _ = (Real.sin φ)⁻¹ * (P.a k / P.γ k ^ P.ε k) := by field_simp
  have hdom : Summable (fun k ↦ (Real.sin φ)⁻¹ * (P.a k / P.γ k ^ P.ε k)) :=
    P.summable_step.mul_left (Real.sin φ)⁻¹
  have hnorm_sum : Summable (fun k ↦ ‖seriesTerm P k z‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hdom
  calc ‖seriesMap P z‖ = ‖∑' k, seriesTerm P k z‖ := rfl
    _ ≤ ∑' k, ‖seriesTerm P k z‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k, (Real.sin φ)⁻¹ * (P.a k / P.γ k ^ P.ε k) := hnorm_sum.tsum_le_tsum hterm hdom
    _ = (Real.sin φ)⁻¹ * ∑' k, P.a k / P.γ k ^ P.ε k := tsum_mul_left

/-- Along the rotated positive imaginary ray `y ↦ conj(e^{i φ}) * (y * i)` (for `y → +∞`),
the series `seriesMap P` tends to `0`. -/
theorem tendsto_seriesMap_zero_along_rotated_I {θ φ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (hφ : φ ∈ Ioo (0 : ℝ) Real.pi) (P : SlopeSeriesParams θ) :
    Tendsto (fun y : ℝ ↦
      seriesMap P (starRingEnd ℂ (Complex.exp (Complex.I * (φ : ℂ))) * ((y : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have hsin_le1 : Real.sin φ ≤ 1 := Real.sin_le_one φ
  let ξ : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have hξ_norm : ‖ξ‖ = 1 := Complex.norm_exp_I_mul_ofReal φ
  have hξ_mul_conj : ξ * starRingEnd ℂ ξ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hξ_norm]
    norm_num
  have hdom : Summable (fun k ↦ (Real.sin φ)⁻¹ * (P.a k / P.γ k ^ P.ε k)) :=
    P.summable_step.mul_left (Real.sin φ)⁻¹
  have hzero : (0 : ℂ) = ∑' (_ : ℕ), (0 : ℂ) := by simp
  rw [hzero]
  refine tendsto_tsum_of_dominated_convergence hdom (fun k ↦ ?_) ?_
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_tend : Tendsto (fun y : ℝ ↦
        ‖starRingEnd ℂ ξ * ((y : ℂ) * Complex.I) + (P.γ k : ℂ)‖) atTop atTop := by
      refine tendsto_atTop_mono (f := fun y : ℝ ↦ y - P.γ k) (fun y ↦ ?_)
        (tendsto_id.atTop_add tendsto_const_nhds)
      have htri := norm_sub_norm_le (starRingEnd ℂ ξ * ((y : ℂ) * Complex.I)) (-(P.γ k : ℂ))
      simp only [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_conj, hξ_norm, one_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (P.γ_pos k).le] at htri
      linarith [le_abs_self y]
    have hrpow_tend : Tendsto (fun y : ℝ ↦
        ‖starRingEnd ℂ ξ * ((y : ℂ) * Complex.I) + (P.γ k : ℂ)‖ ^ P.ε k) atTop atTop :=
      (tendsto_rpow_atTop (P.ε_pos k)).comp hnorm_tend
    have hdiv_tend : Tendsto (fun y : ℝ ↦
        P.a k / ‖starRingEnd ℂ ξ * ((y : ℂ) * Complex.I) + (P.γ k : ℂ)‖ ^ P.ε k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hrpow_tend
    exact hdiv_tend.congr fun y ↦ (norm_seriesTerm P k _).symm
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy k
    have him : 0 ≤ (ξ * (starRingEnd ℂ ξ * ((y : ℂ) * Complex.I))).im := by
      rw [← mul_assoc, hξ_mul_conj, one_mul]
      simpa using hy
    rw [norm_seriesTerm]
    have hlb := norm_add_γ_ge_sin_mul hφ him (γ := P.γ k)
    have hpow : (P.γ k * Real.sin φ) ^ P.ε k ≤
        ‖starRingEnd ℂ ξ * ((y : ℂ) * Complex.I) + (P.γ k : ℂ)‖ ^ P.ε k :=
      Real.rpow_le_rpow (by positivity [P.γ_pos k]) hlb (P.ε_pos k).le
    have hsin_rpow : Real.sin φ ≤ (Real.sin φ) ^ P.ε k := by
      calc Real.sin φ = (Real.sin φ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (Real.sin φ) ^ P.ε k :=
          Real.rpow_le_rpow_of_exponent_ge hsin_pos hsin_le1 (P.ε_lt_one hθ.2 k).le
    calc P.a k / ‖starRingEnd ℂ ξ * ((y : ℂ) * Complex.I) + (P.γ k : ℂ)‖ ^ P.ε k
        ≤ P.a k / (P.γ k * Real.sin φ) ^ P.ε k :=
          div_le_div_of_nonneg_left (P.a_pos k).le
            (Real.rpow_pos_of_pos (by positivity [P.γ_pos k]) _) hpow
      _ = P.a k / (P.γ k ^ P.ε k * (Real.sin φ) ^ P.ε k) := by
          rw [Real.mul_rpow (P.γ_pos k).le hsin_pos.le]
      _ ≤ P.a k / (P.γ k ^ P.ε k * Real.sin φ) :=
          div_le_div_of_nonneg_left (P.a_pos k).le
            (mul_pos (P.γ_rpow_ε_pos k) hsin_pos)
            (mul_le_mul_of_nonneg_left hsin_rpow (P.γ_rpow_ε_pos k).le)
      _ = (Real.sin φ)⁻¹ * (P.a k / P.γ k ^ P.ε k) := by field_simp

end Papers.arxiv_2411_11975
