module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy J. Healey, Roberto Paroni, Phoebus
   Rosakis, "Sharp-interface limits for brittle fracture via the inverse-deformation
   formulation", arXiv:2403.00838, https://arxiv.org/abs/2403.00838. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Stored Energy and Inverse Stored Energy Densities

This module formalizes the stored energy density `W : (0, ∞) → [0, ∞)` and the corresponding
inverse stored energy density `W*(H) := H W(H⁻¹)` (`H > 0`, `W*(0) = 0`) from Section 2 of
Healey, Paroni, and Rosakis (`arXiv:2403.00838`), together with the growth condition equivalence,
the surface energy constant `C_{W*} = ∫_0^1 √(2 W*(τ)) dτ`, and the Lennard-Jones-type
example `W(F) = (1 - F⁻¹)²`.

## Main declarations

* `Papers.«arxiv-2403.00838».IsStoredEnergy`: qualitative hypotheses on the direct stored energy
  density `W` (continuously differentiable and nonnegative on `(0, ∞)`, convex on `(0, 1)`,
  isolated potential well at `F = 1` with `W(1) = 0`, and positive horizontal asymptote as
  `F → +∞`).
* `Papers.«arxiv-2403.00838».inverseStoredEnergy`: the inverse stored energy density `W*(H)`
  defined for `H > 0` by `H * W H⁻¹` and extended by `0` for `H ≤ 0`.
* `Papers.«arxiv-2403.00838».continuousOn_inverseStoredEnergy`: continuity of `W*` on `[0, ∞)`.
* `Papers.«arxiv-2403.00838».convexOn_inverseStoredEnergy_Ici_one`: convexity of `W*` on `[1, ∞)`
  deduced from convexity of `W` on `(0, 1)` and continuity at `1`.
* `Papers.«arxiv-2403.00838».growth_condition_iff`: equivalence between `W(F) ≥ C / F` for
  `0 < F ≤ 1 / M` and `W*(H) ≥ C H²` for `H ≥ M`.
* `Papers.«arxiv-2403.00838».surfaceEnergyConst`,
  `Papers.«arxiv-2403.00838».surfaceEnergyConst_pos`: the surface energy constant `C_{W*}` and
  positivity for any stored energy density.
* `Papers.«arxiv-2403.00838».lennardJonesEnergy`,
  `Papers.«arxiv-2403.00838».isStoredEnergy_lennardJonesEnergy`,
  `Papers.«arxiv-2403.00838».inverseStoredEnergy_lennardJonesEnergy`,
  `Papers.«arxiv-2403.00838».surfaceEnergyConst_lennardJonesEnergy`: the Lennard-Jones-type
  stored energy `W(F) = (1 - F⁻¹)²`, its inverse `W*(H) = H(1 - H)²`, and exact surface energy
  constant `4 √2 / 15`.

## Source correspondence

In `paper_jmps_5.tex`:
* Section 2, `\label{eq1}`: `IsStoredEnergy`, `inverseStoredEnergy`,
  `continuousOn_inverseStoredEnergy`, `convexOn_inverseStoredEnergy_Ici_one`.
* Section 3, `\label{eq8}`: `growth_condition_iff`.
* Section 3, `\label{eq9}`: `surfaceEnergyConst`, `surfaceEnergyConst_pos`.
* Section 2 (line 220) and Section 4 (lines 1003–1007): `lennardJonesEnergy`,
  `isStoredEnergy_lennardJonesEnergy`, `inverseStoredEnergy_lennardJonesEnergy`,
  `surfaceEnergyConst_lennardJonesEnergy`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2403_00838

/-! ### Qualitative Stored Energy Assumptions and Inverse Stored Energy -/

/-- Qualitative assumptions on a direct stored energy density `W : ℝ → ℝ` on `(0, ∞)` in
Section 2 of Healey, Paroni, and Rosakis (`arXiv:2403.00838`): `W` is `C¹` and nonnegative on
`(0, ∞)`, convex on `(0, 1)`, has an isolated zero well at `F = 1`, and approaches a finite
positive horizontal asymptote as `F → +∞`. -/
structure IsStoredEnergy (W : ℝ → ℝ) : Prop where
  /-- `W` is continuously differentiable on `(0, ∞)`. -/
  contDiffOn : ContDiffOn ℝ 1 W (Ioi 0)
  /-- `W` is nonnegative on `(0, ∞)`. -/
  nonneg : ∀ F, 0 < F → 0 ≤ W F
  /-- `W` is convex on the compressive interval `(0, 1)`. -/
  convexOn : ConvexOn ℝ (Ioo 0 1) W
  /-- `W` vanishes at the undeformed stretch `F = 1`. -/
  well_at_one : W 1 = 0
  /-- `W` is strictly positive away from `F = 1` on `(0, ∞)`. -/
  pos_of_ne_one : ∀ F, 0 < F → F ≠ 1 → 0 < W F
  /-- `W` has a positive horizontal asymptote as `F → +∞`. -/
  tendsto_atTop : ∃ W_inf : ℝ, 0 < W_inf ∧ Tendsto W atTop (𝓝 W_inf)

/-- The inverse stored energy density `W*(H) = H W(H⁻¹)` for `H > 0`, extended by `0` for
`H ≤ 0` (`\label{eq1}`). -/
def inverseStoredEnergy (W : ℝ → ℝ) (H : ℝ) : ℝ :=
  if 0 < H then H * W H⁻¹ else 0

/-- Unfolding identity for `inverseStoredEnergy`. -/
theorem inverseStoredEnergy_def (W : ℝ → ℝ) (H : ℝ) :
    inverseStoredEnergy W H = if 0 < H then H * W H⁻¹ else 0 := rfl

/-- Evaluation of `inverseStoredEnergy` for `0 < H`. -/
@[simp]
theorem inverseStoredEnergy_of_pos (W : ℝ → ℝ) {H : ℝ} (hH : 0 < H) :
    inverseStoredEnergy W H = H * W H⁻¹ := by
  simp [inverseStoredEnergy, hH]

/-- Evaluation of `inverseStoredEnergy` for `H ≤ 0`. -/
@[simp]
theorem inverseStoredEnergy_of_nonpos (W : ℝ → ℝ) {H : ℝ} (hH : H ≤ 0) :
    inverseStoredEnergy W H = 0 := by
  simp [inverseStoredEnergy, not_lt.mpr hH]

/-- `W*(0) = 0`. -/
theorem inverseStoredEnergy_zero (W : ℝ → ℝ) : inverseStoredEnergy W 0 = 0 :=
  inverseStoredEnergy_of_nonpos W le_rfl

/-- `W*(1) = 0` when `W(1) = 0`. -/
theorem inverseStoredEnergy_one {W : ℝ → ℝ} (hW : IsStoredEnergy W) :
    inverseStoredEnergy W 1 = 0 := by
  simp [hW.well_at_one]

/-- `W*(H) ≥ 0` for all `H : ℝ` whenever `W` is a stored energy density. -/
theorem inverseStoredEnergy_nonneg {W : ℝ → ℝ} (hW : IsStoredEnergy W) (H : ℝ) :
    0 ≤ inverseStoredEnergy W H := by
  by_cases hH : 0 < H
  · rw [inverseStoredEnergy_of_pos W hH]
    exact mul_nonneg hH.le (hW.nonneg H⁻¹ (inv_pos.mpr hH))
  · rw [inverseStoredEnergy_of_nonpos W (not_lt.mp hH)]

/-- `W*(H) > 0` for all `H > 0` with `H ≠ 1`. -/
theorem inverseStoredEnergy_pos {W : ℝ → ℝ} (hW : IsStoredEnergy W) {H : ℝ}
    (hH : 0 < H) (hH1 : H ≠ 1) : 0 < inverseStoredEnergy W H := by
  rw [inverseStoredEnergy_of_pos W hH]
  have hinv : H⁻¹ ≠ 1 := fun h ↦ hH1 (inv_eq_one.mp h)
  exact mul_pos hH (hW.pos_of_ne_one H⁻¹ (inv_pos.mpr hH) hinv)

/-- Continuity of `W*` on `(0, ∞)`. -/
theorem continuousOn_inverseStoredEnergy_Ioi {W : ℝ → ℝ} (hW : IsStoredEnergy W) :
    ContinuousOn (inverseStoredEnergy W) (Ioi 0) := by
  have hcontW : ContinuousOn W (Ioi 0) := hW.contDiffOn.continuousOn
  have hprod : ContinuousOn (fun H : ℝ ↦ H * W H⁻¹) (Ioi 0) := by
    refine continuousOn_id.mul (hcontW.comp (continuousOn_inv₀.mono ?_) ?_)
    · intro x hx
      exact ne_of_gt hx
    · intro x hx
      exact inv_pos.mpr hx
  refine hprod.congr fun H hH ↦ ?_
  exact inverseStoredEnergy_of_pos W hH

/-- Right-hand limit `lim_{H → 0⁺} W*(H) = 0` from the horizontal asymptote of `W` at `+∞`. -/
theorem tendsto_inverseStoredEnergy_nhdsGT_zero {W : ℝ → ℝ} (hW : IsStoredEnergy W) :
    Tendsto (inverseStoredEnergy W) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨W_inf, -, hlim⟩ := hW.tendsto_atTop
  have hinv : Tendsto (fun H : ℝ ↦ H⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hWcomp : Tendsto (fun H : ℝ ↦ W H⁻¹) (𝓝[>] 0) (𝓝 W_inf) := hlim.comp hinv
  have hid : Tendsto (fun H : ℝ ↦ H) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun H : ℝ ↦ H * W H⁻¹) (𝓝[>] 0) (𝓝 (0 * W_inf)) := hid.mul hWcomp
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with H hH
  exact (inverseStoredEnergy_of_pos W hH).symm

/-- Continuity of `W*` on `[0, ∞)`. -/
theorem continuousOn_inverseStoredEnergy {W : ℝ → ℝ} (hW : IsStoredEnergy W) :
    ContinuousOn (inverseStoredEnergy W) (Ici 0) := by
  intro H hH
  rcases eq_or_lt_of_le hH with rfl | hpos
  · rw [Metric.continuousWithinAt_iff, inverseStoredEnergy_zero]
    intro ε hε
    obtain ⟨δ, hδ, hlim⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (tendsto_inverseStoredEnergy_nhdsGT_zero hW) ε hε
    refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · simpa using hε
    · exact hlim hxpos hdist
  · exact ((continuousOn_inverseStoredEnergy_Ioi hW).continuousAt
      (Ioi_mem_nhds hpos)).continuousWithinAt

/-! ### Perspective Convexity of `W*` on `[1, ∞)` -/

/-- Convexity of `W*` on `(1, ∞)` from convexity of `W` on `(0, 1)`. -/
private theorem convexOn_inverseStoredEnergy_Ioi_one {W : ℝ → ℝ} (hW : IsStoredEnergy W) :
    ConvexOn ℝ (Ioi 1) (inverseStoredEnergy W) := by
  refine ⟨convex_Ioi 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx1 : (1 : ℝ) < x := hx
  have hy1 : (1 : ℝ) < y := hy
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hy0 : 0 < y := zero_lt_one.trans hy1
  have hcomb1 : 1 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · have h1 : a < a * x := by nlinarith
      have h2 : b ≤ b * y := by nlinarith
      linarith
  have hcomb0 : 0 < a * x + b * y := zero_lt_one.trans hcomb1
  set z : ℝ := a * x + b * y
  rw [smul_eq_mul, smul_eq_mul,
    inverseStoredEnergy_of_pos W hx0,
    inverseStoredEnergy_of_pos W hy0,
    inverseStoredEnergy_of_pos W hcomb0]
  set α : ℝ := a * x / z
  set β : ℝ := b * y / z
  have hα : 0 ≤ α := div_nonneg (mul_nonneg ha hx0.le) hcomb0.le
  have hβ : 0 ≤ β := div_nonneg (mul_nonneg hb hy0.le) hcomb0.le
  have hαβ : α + β = 1 := by
    dsimp [α, β]
    rw [← add_div, div_self hcomb0.ne']
  have hinv_comb : z⁻¹ = α * x⁻¹ + β * y⁻¹ := by
    have hz_ne : z ≠ 0 := hcomb0.ne'
    have hx_ne : x ≠ 0 := hx0.ne'
    have hy_ne : y ≠ 0 := hy0.ne'
    dsimp [α, β]
    field_simp [hz_ne, hx_ne, hy_ne]
    linarith
  have hxinv_mem : x⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hx0, inv_lt_one_of_one_lt₀ hx1⟩
  have hyinv_mem : y⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hy0, inv_lt_one_of_one_lt₀ hy1⟩
  have hconv := hW.convexOn.2 hxinv_mem hyinv_mem hα hβ hαβ
  rw [smul_eq_mul, smul_eq_mul, ← hinv_comb] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hcomb0.le
  have hz_ne : z ≠ 0 := hcomb0.ne'
  have h1 : z * (α * W x⁻¹) = a * (x * W x⁻¹) := by
    dsimp [α]; field_simp [hz_ne]
  have h2 : z * (β * W y⁻¹) = b * (y * W y⁻¹) := by
    dsimp [β]; field_simp [hz_ne]
  calc
    z * W z⁻¹ ≤ z * (α * W x⁻¹ + β * W y⁻¹) := hmul
    _ = z * (α * W x⁻¹) + z * (β * W y⁻¹) := mul_add _ _ _
    _ = a * (x * W x⁻¹) + b * (y * W y⁻¹) := by rw [h1, h2]

/-- Convexity of `W*` on `[1, ∞)` (used in Proposition 1, line 372). -/
theorem convexOn_inverseStoredEnergy_Ici_one {W : ℝ → ℝ} (hW : IsStoredEnergy W) :
    ConvexOn ℝ (Ici 1) (inverseStoredEnergy W) := by
  have hconv_open := convexOn_inverseStoredEnergy_Ioi_one hW
  have hcont : ContinuousOn (inverseStoredEnergy W) (Ici 1) :=
    (continuousOn_inverseStoredEnergy hW).mono (Ici_subset_Ici.mpr zero_le_one)
  refine ⟨convex_Ici 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx1 : 1 ≤ x := hx
  have hy1 : 1 ≤ y := hy
  have hz1 : 1 ≤ a * x + b * y := by nlinarith
  have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hxt : Tendsto (fun t : ℝ ↦ x + t) (𝓝[>] 0) (𝓝 x) := by
    simpa using tendsto_const_nhds.add ht0
  have hyt : Tendsto (fun t : ℝ ↦ y + t) (𝓝[>] 0) (𝓝 y) := by
    simpa using tendsto_const_nhds.add ht0
  have hzt : Tendsto (fun t : ℝ ↦ a * (x + t) + b * (y + t)) (𝓝[>] 0) (𝓝 (a * x + b * y)) := by
    simpa using (tendsto_const_nhds.mul hxt).add (tendsto_const_nhds.mul hyt)
  have hLHS : Tendsto
      (fun t : ℝ ↦ inverseStoredEnergy W (a * (x + t) + b * (y + t)))
      (𝓝[>] 0) (𝓝 (inverseStoredEnergy W (a * x + b * y))) := by
    refine (hcont (a * x + b * y) hz1).tendsto.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hzt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    change 1 ≤ a * (x + t) + b * (y + t)
    have hlin : a * (x + t) + b * (y + t) = (a * x + b * y) + t := by
      linear_combination t * hab
    linarith
  have hRHS_x : Tendsto (fun t : ℝ ↦ inverseStoredEnergy W (x + t)) (𝓝[>] 0)
      (𝓝 (inverseStoredEnergy W x)) := by
    refine (hcont x hx1).tendsto.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hxt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    change 1 ≤ x + t
    linarith
  have hRHS_y : Tendsto (fun t : ℝ ↦ inverseStoredEnergy W (y + t)) (𝓝[>] 0)
      (𝓝 (inverseStoredEnergy W y)) := by
    refine (hcont y hy1).tendsto.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hyt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    change 1 ≤ y + t
    linarith
  have hRHS : Tendsto
      (fun t : ℝ ↦ a * inverseStoredEnergy W (x + t) + b * inverseStoredEnergy W (y + t))
      (𝓝[>] 0)
      (𝓝 (a * inverseStoredEnergy W x + b * inverseStoredEnergy W y)) :=
    (tendsto_const_nhds.mul hRHS_x).add (tendsto_const_nhds.mul hRHS_y)
  rw [smul_eq_mul, smul_eq_mul]
  refine le_of_tendsto_of_tendsto hLHS hRHS ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hxt_mem : x + t ∈ Ioi (1 : ℝ) := by change 1 < x + t; linarith
  have hyt_mem : y + t ∈ Ioi (1 : ℝ) := by change 1 < y + t; linarith
  simpa [smul_eq_mul] using hconv_open.2 hxt_mem hyt_mem ha hb hab

/-! ### Growth Condition Equivalence and Surface Energy Constant -/

/-- Equivalence of the small-stretch growth condition `W(F) ≥ C / F` for `0 < F ≤ 1 / M`
and the large-inverse-stretch quadratic growth `W*(H) ≥ C H²` for `H ≥ M` (`\label{eq8}`). -/
theorem growth_condition_iff (W : ℝ → ℝ) {M : ℝ} (hM : 0 < M) (C : ℝ) :
    (∀ F, 0 < F → F ≤ M⁻¹ → C * F⁻¹ ≤ W F) ↔
      (∀ H, M ≤ H → C * H ^ 2 ≤ inverseStoredEnergy W H) := by
  constructor
  · intro h H hH
    have hH0 : 0 < H := lt_of_lt_of_le hM hH
    have hF0 : 0 < H⁻¹ := inv_pos.mpr hH0
    have hFM : H⁻¹ ≤ M⁻¹ := inv_anti₀ hM hH
    have hW := h H⁻¹ hF0 hFM
    rw [inv_inv] at hW
    rw [inverseStoredEnergy_of_pos W hH0]
    have hmul := mul_le_mul_of_nonneg_left hW hH0.le
    calc
      C * H ^ 2 = H * (C * H) := by ring
      _ ≤ H * W H⁻¹ := hmul
  · intro h F hF hFM
    have hH0 : 0 < F⁻¹ := inv_pos.mpr hF
    have hHM : M ≤ F⁻¹ := by
      rw [← inv_inv M]
      exact inv_anti₀ hF hFM
    have hW := h F⁻¹ hHM
    rw [inverseStoredEnergy_of_pos W hH0, inv_inv] at hW
    have hmul := mul_le_mul_of_nonneg_left hW hF.le
    have hFne : F ≠ 0 := hF.ne'
    calc
      C * F⁻¹ = F * (C * F⁻¹ ^ 2) := by field_simp [hFne]
      _ ≤ F * (F⁻¹ * W F) := hmul
      _ = W F := by field_simp [hFne]

/-- The surface energy constant `C_{W*} := ∫_0^1 √(2 W*(τ)) dτ` (`\label{eq9}`). -/
def surfaceEnergyConst (W : ℝ → ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, Real.sqrt (2 * inverseStoredEnergy W τ)

/-- Unfolding identity for `surfaceEnergyConst`. -/
theorem surfaceEnergyConst_def (W : ℝ → ℝ) :
    surfaceEnergyConst W = ∫ τ in (0 : ℝ)..1, Real.sqrt (2 * inverseStoredEnergy W τ) := rfl

/-- Positivity of `C_{W*}` for any stored energy density `W`. -/
theorem surfaceEnergyConst_pos {W : ℝ → ℝ} (hW : IsStoredEnergy W) :
    0 < surfaceEnergyConst W := by
  rw [surfaceEnergyConst_def]
  have hcont : ContinuousOn (fun τ : ℝ ↦ Real.sqrt (2 * inverseStoredEnergy W τ)) (Icc 0 1) := by
    refine Continuous.comp_continuousOn Real.continuous_sqrt ?_
    exact continuousOn_const.mul ((continuousOn_inverseStoredEnergy hW).mono Icc_subset_Ici_self)
  refine intervalIntegral.integral_pos zero_lt_one hcont ?_ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro τ _
    exact Real.sqrt_nonneg _
  · refine Real.sqrt_pos.mpr (mul_pos two_pos ?_)
    exact inverseStoredEnergy_pos hW (by norm_num) (by norm_num)

/-! ### Lennard-Jones-Type Stored Energy Example -/

/-- The Lennard-Jones-type stored energy density `W(F) = (1 - F⁻¹)²` (Section 2, line 220). -/
def lennardJonesEnergy (F : ℝ) : ℝ :=
  (1 - F⁻¹) ^ 2

/-- Unfolding identity for `lennardJonesEnergy`. -/
theorem lennardJonesEnergy_def (F : ℝ) : lennardJonesEnergy F = (1 - F⁻¹) ^ 2 := rfl

/-- The Lennard-Jones-type stored energy satisfies all qualitative hypotheses of
`IsStoredEnergy`. -/
theorem isStoredEnergy_lennardJonesEnergy : IsStoredEnergy lennardJonesEnergy where
  contDiffOn := by
    have hinv : ContDiffOn ℝ 1 (fun F : ℝ ↦ F⁻¹) (Ioi 0) :=
      contDiffOn_id.inv (fun x hx ↦ ne_of_gt hx)
    exact (contDiffOn_const.sub hinv).pow 2
  nonneg _ _ := sq_nonneg _
  convexOn := by
    refine convexOn_of_deriv2_nonneg (convex_Ioo 0 1) ?_ ?_ ?_ ?_
    · have hinv : ContDiffOn ℝ 1 (fun F : ℝ ↦ F⁻¹) (Ioo 0 1) :=
        contDiffOn_id.inv (fun x hx ↦ ne_of_gt hx.1)
      exact ((contDiffOn_const.sub hinv).pow 2).continuousOn
    · rw [interior_Ioo]
      have hinv : DifferentiableOn ℝ (fun F : ℝ ↦ F⁻¹) (Ioo 0 1) :=
        differentiableOn_inv.mono (fun x hx ↦ ne_of_gt hx.1)
      exact ((differentiableOn_const 1).sub hinv).pow 2
    · rw [interior_Ioo]
      have hinv : DifferentiableOn ℝ (fun F : ℝ ↦ F⁻¹) (Ioo 0 1) :=
        differentiableOn_inv.mono (fun x hx ↦ ne_of_gt hx.1)
      have hderiv_eq : EqOn (deriv lennardJonesEnergy)
          (fun y : ℝ ↦ 2 * (1 - y⁻¹) * y⁻¹ ^ 2) (Ioo 0 1) := by
        intro y hy
        have hy0 : y ≠ 0 := hy.1.ne'
        have hd : HasDerivAt (fun x : ℝ ↦ (1 - x⁻¹) ^ 2)
            (2 * (1 - y⁻¹) ^ 1 * (0 - -(y ^ 2)⁻¹)) y :=
          ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_inv hy0)).pow 2
        change deriv (fun x : ℝ ↦ (1 - x⁻¹) ^ 2) y = _
        rw [hd.deriv]
        field_simp [hy0]
        ring
      exact ((differentiableOn_const 2).mul ((differentiableOn_const 1).sub hinv) |>.mul
        (hinv.pow 2)).congr hderiv_eq
    · intro x hx
      rw [interior_Ioo] at hx
      have hx0 : x ≠ 0 := hx.1.ne'
      have hderiv1 : ∀ᶠ y in 𝓝 x, deriv lennardJonesEnergy y = 2 * (1 - y⁻¹) * y⁻¹ ^ 2 := by
        filter_upwards [eventually_ne_nhds hx0] with y hy
        have hd : HasDerivAt (fun x : ℝ ↦ (1 - x⁻¹) ^ 2)
            (2 * (1 - y⁻¹) ^ 1 * (0 - -(y ^ 2)⁻¹)) y :=
          ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_inv hy)).pow 2
        change deriv (fun x : ℝ ↦ (1 - x⁻¹) ^ 2) y = _
        rw [hd.deriv]
        field_simp [hy]
        ring
      have hderiv2 : HasDerivAt (fun y : ℝ ↦ 2 * (1 - y⁻¹) * y⁻¹ ^ 2)
          (2 * (0 - -(x ^ 2)⁻¹) * x⁻¹ ^ 2 + 2 * (1 - x⁻¹) * (2 * x⁻¹ ^ 1 * -(x ^ 2)⁻¹)) x := by
        have h1 : HasDerivAt (fun y : ℝ ↦ 2 * (1 - y⁻¹)) (2 * (0 - -(x ^ 2)⁻¹)) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_inv hx0)).const_mul 2
        have h2 : HasDerivAt (fun y : ℝ ↦ y⁻¹ ^ 2) (2 * x⁻¹ ^ 1 * -(x ^ 2)⁻¹) x :=
          (hasDerivAt_inv hx0).pow 2
        exact h1.mul h2
      rw [Function.iterate_succ_apply', Function.iterate_one,
        Filter.EventuallyEq.deriv_eq hderiv1, hderiv2.deriv]
      have hval : 2 * (0 - -(x ^ 2)⁻¹) * x⁻¹ ^ 2 +
          2 * (1 - x⁻¹) * (2 * x⁻¹ ^ 1 * -(x ^ 2)⁻¹) = 2 * (3 - 2 * x) * x⁻¹ ^ 4 := by
        field_simp [hx0]
        ring
      rw [hval]
      have h32 : 0 < 3 - 2 * x := by linarith [hx.2]
      exact mul_nonneg (mul_nonneg two_pos.le h32.le) (pow_nonneg (inv_nonneg.mpr hx.1.le) 4)
  well_at_one := by simp [lennardJonesEnergy]
  pos_of_ne_one F hF hF1 := by
    rw [lennardJonesEnergy]
    refine sq_pos_of_ne_zero ?_
    intro h
    have h1 : F⁻¹ = 1 := by linear_combination -h
    exact hF1 (inv_eq_one.mp h1)
  tendsto_atTop := by
    refine ⟨1, zero_lt_one, ?_⟩
    have hinv : Tendsto (fun F : ℝ ↦ F⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hsub : Tendsto (fun F : ℝ ↦ 1 - F⁻¹) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hinv
    have hpow : Tendsto (fun F : ℝ ↦ (1 - F⁻¹) ^ 2) atTop (𝓝 ((1 - 0) ^ 2)) := hsub.pow 2
    rw [sub_zero, one_pow] at hpow
    exact hpow

/-- Closed-form inverse stored energy `W*(H) = H(1 - H)²` for `H ≥ 0` (Section 2, line 232). -/
theorem inverseStoredEnergy_lennardJonesEnergy {H : ℝ} (hH : 0 ≤ H) :
    inverseStoredEnergy lennardJonesEnergy H = H * (1 - H) ^ 2 := by
  rcases eq_or_lt_of_le hH with rfl | hpos
  · simp
  · rw [inverseStoredEnergy_of_pos lennardJonesEnergy hpos, lennardJonesEnergy, inv_inv]

/-- Quadratic large-`H` growth bound (`\label{eq8}`) for `W*(H) = H(1 - H)²`. -/
theorem lennardJonesEnergy_growth {H : ℝ} (hH : 2 ≤ H) :
    (1 / 4 : ℝ) * H ^ 2 ≤ inverseStoredEnergy lennardJonesEnergy H := by
  have hH0 : 0 ≤ H := by linarith
  rw [inverseStoredEnergy_lennardJonesEnergy hH0]
  have h1 : 1 ≤ H - 1 := by linarith
  have h2 : 1 ≤ (1 - H) ^ 2 := by nlinarith
  nlinarith

/-- Exact surface energy constant `C_{W*} = 4 √2 / 15` for `W*(H) = H(1 - H)²`
(Section 4, line 1006). -/
theorem surfaceEnergyConst_lennardJonesEnergy :
    surfaceEnergyConst lennardJonesEnergy = 4 * Real.sqrt 2 / 15 := by
  rw [surfaceEnergyConst_def]
  have hcongr : EqOn (fun τ : ℝ ↦ Real.sqrt (2 * inverseStoredEnergy lennardJonesEnergy τ))
      (fun τ : ℝ ↦ Real.sqrt 2 * ((1 - τ) * Real.sqrt τ)) (uIcc 0 1) := by
    intro τ hτ
    rw [uIcc_of_le zero_le_one] at hτ
    dsimp only
    rw [inverseStoredEnergy_lennardJonesEnergy hτ.1]
    have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
    calc
      Real.sqrt (2 * (τ * (1 - τ) ^ 2))
          = Real.sqrt 2 * Real.sqrt (τ * (1 - τ) ^ 2) :=
          Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * (Real.sqrt τ * Real.sqrt ((1 - τ) ^ 2)) := by
          rw [Real.sqrt_mul hτ.1]
      _ = Real.sqrt 2 * (Real.sqrt τ * (1 - τ)) := by
          rw [Real.sqrt_sq h1τ]
      _ = Real.sqrt 2 * ((1 - τ) * Real.sqrt τ) := by ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  -- Evaluate `∫_0^1 (1 - τ) √τ dτ = 2 ∫_0^1 (1 - s²) s² ds = 4 / 15` via `τ = s²` (line 1006)
  have hsub : ∫ τ in (0 : ℝ)..1, (1 - τ) * Real.sqrt τ =
      ∫ s in (0 : ℝ)..1, ((1 - s ^ 2) * Real.sqrt (s ^ 2)) * (2 * s) := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := (1 : ℝ))
      (f := fun s : ℝ ↦ s ^ 2) (f' := fun s : ℝ ↦ 2 * s)
      (g := fun τ : ℝ ↦ (1 - τ) * Real.sqrt τ)
      (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
      (by fun_prop)
      (by fun_prop)
    norm_num at hcomp
    exact hcomp.symm
  have hpoly : EqOn (fun s : ℝ ↦ ((1 - s ^ 2) * Real.sqrt (s ^ 2)) * (2 * s))
      (fun s : ℝ ↦ 2 * s ^ 2 - 2 * s ^ 4) (uIcc 0 1) := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    dsimp only
    rw [Real.sqrt_sq hs.1]
    ring
  rw [hsub, intervalIntegral.integral_congr hpoly, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun x : ℝ ↦ 2 * x ^ 2).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun x : ℝ ↦ 2 * x ^ 4).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  norm_num
  ring

end Papers.arxiv_2403_00838
