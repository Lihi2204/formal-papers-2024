module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Borghi, Hui Huang, Jinniao Qiu, "A
   Particle Consensus Approach to Solving Nonconvex-Nonconcave Min-Max Problems",
   arXiv:2407.17373v1, https://arxiv.org/abs/2407.17373, DOI: https://doi.org/10.1137/25m1766760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.SaddlePoint

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Core Definitions for Consensus-Based Min-Max Optimization

Formalizes the foundational definitions, illustrative examples, CBO consensus points,
landscape assumptions (Assumption 1), intended-domain nonconvex-nonconcave witness,
Euler--Maruyama particle step, and benchmark objectives for min-max consensus-based
optimization (CBO).

## Main declarations

- **Min-max optimality concepts**:
  - `Papers.«arxiv-2407.17373».IsNashEquilibrium`, `isNashEquilibrium_iff_isSaddlePointOn`,
    `isNashEquilibrium_iff_isMinOn_isMaxOn`.
  - `Papers.«arxiv-2407.17373».upperEnvelope`, `Papers.«arxiv-2407.17373».lowerEnvelope`,
    `upperEnvelope_eq_coe_of_isMaxOn`, `lowerEnvelope_eq_coe_of_isMinOn`.
  - `Papers.«arxiv-2407.17373».IsGlobalMinMax`, `Papers.«arxiv-2407.17373».IsGlobalMaxMin`,
    `isGlobalMinMax_iff_envelope`, `isGlobalMaxMin_iff_envelope`,
    `IsNashEquilibrium.isGlobalMinMax`, `IsNashEquilibrium.isGlobalMaxMin`,
    `isNashEquilibrium_iff_isGlobalMinMax_and_isGlobalMaxMin`.
- **Illustrative examples**:
  - `Papers.«arxiv-2407.17373».bilinearObj`, `isGlobalMinMax_bilinearObj_iff`,
    `isGlobalMaxMin_bilinearObj_iff`, `isNashEquilibrium_bilinearObj_iff`.
  - `Papers.«arxiv-2407.17373».bivariateObj`, `isGlobalMinMax_bivariateObj_iff`,
    `isGlobalMaxMin_bivariateObj_iff`, `not_exists_isNashEquilibrium_bivariateObj`.
- **$\ell^\infty$ balls, CBO weights, and consensus points**:
  - `Papers.«arxiv-2407.17373».linfClosedBall`, `Papers.«arxiv-2407.17373».linfOpenBall`,
    `isClosed_linfClosedBall`, `measurableSet_linfClosedBall`, `isCompact_linfClosedBall`,
    `norm_sub_le_of_mem_linfClosedBall`, `abs_sub_le_norm`, `isOpen_linfOpenBall`.
  - `Papers.«arxiv-2407.17373».cboWeight`, `Papers.«arxiv-2407.17373».innerConsensus`,
    `Papers.«arxiv-2407.17373».outerConsensus`, `Papers.«arxiv-2407.17373».exactOuterConsensus`.
- **Landscape assumptions (Assumption 1) and nonconvex-nonconcave witness**:
  - `Papers.«arxiv-2407.17373».IsInnerMinMaxLandscape`,
    `Papers.«arxiv-2407.17373».IsMinMaxLandscape`, `IsMinMaxLandscape.isGlobalMinMax`.
  - `Papers.«arxiv-2407.17373».sampleNonconvexObj`,
    `Papers.«arxiv-2407.17373».sampleNonconvexYBar`,
    `isMinMaxLandscape_sampleNonconvexObj`, `not_convexOn_sampleNonconvexObj_left`,
    `not_concaveOn_sampleNonconvexObj_right`, `not_differentiableAt_sampleNonconvexObj_left`.
- **Finite-particle Euler--Maruyama step and benchmark problems**:
  - `Papers.«arxiv-2407.17373».empiricalMeasure`, `isProbabilityMeasure_empiricalMeasure`,
    `Papers.«arxiv-2407.17373».anisotropicDiag`, `Papers.«arxiv-2407.17373».eulerMaruyamaStep`.
  - `Papers.«arxiv-2407.17373».problemAObj`, `Papers.«arxiv-2407.17373».problemBObj`,
    `Papers.«arxiv-2407.17373».problemCObj`, `isGlobalMinMax_problemCObj_iff`,
    `isGlobalMinMax_problemCObj_zero`.

## Source correspondence

- `defnash` (`CBO_for_MinMax_Problems.tex`): `IsNashEquilibrium`,
  `isNashEquilibrium_iff_isMinOn_isMaxOn`, `isNashEquilibrium_iff_isSaddlePointOn`.
- `defsolminmax` (`CBO_for_MinMax_Problems.tex`): `upperEnvelope`, `lowerEnvelope`,
  `IsGlobalMinMax`, `IsGlobalMaxMin`, `isGlobalMinMax_iff_envelope`.
- `ex_bilinear` (`CBO_for_MinMax_Problems.tex`): `bilinearObj`, `isGlobalMinMax_bilinearObj_iff`,
  `isGlobalMaxMin_bilinearObj_iff`, `isNashEquilibrium_bilinearObj_iff`.
- `ex_bivariate` (`CBO_for_MinMax_Problems.tex`): `bivariateObj`, `isGlobalMinMax_bivariateObj_iff`,
  `isGlobalMaxMin_bivariateObj_iff`, `not_exists_isNashEquilibrium_bivariateObj`.
- `eq:weight_function`, `Ya`, `Xa`: `cboWeight`, `innerConsensus`, `outerConsensus`,
  `exactOuterConsensus`.
- `assum2` (`CBO_for_MinMax_Problems.tex`, lines 465--510): `IsInnerMinMaxLandscape`
  (inner-landscape clauses from (i)--(v) with continuity), `IsMinMaxLandscape`
  (full (i)--(vii)), `linfClosedBall`. Constructed witness satisfying `IsMinMaxLandscape`:
  `isMinMaxLandscape_sampleNonconvexObj` (see `Remark31.lean` for Remark 3.1's formula, lines
  513--516).
- `discrete_particle` & Section 4.1: `empiricalMeasure`, `anisotropicDiag`,
  `eulerMaruyamaStep`, `problemAObj`, `problemBObj`, `problemCObj`,
  `isGlobalMinMax_problemCObj_iff`.
-/

public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2407_17373

/-! ### Min-Max Optimality Concepts -/

section Optimality

variable {X Y : Type*}

/-- A point `(xStar, yStar) ∈ SX × SY` is a Nash equilibrium (global saddle point) of
`E : X → Y → ℝ` on `SX × SY` if `E xStar y ≤ E xStar yStar ≤ E x yStar` for all
`x ∈ SX` and `y ∈ SY`. -/
def IsNashEquilibrium (E : X → Y → ℝ) (SX : Set X) (SY : Set Y) (xStar : X) (yStar : Y) : Prop :=
  xStar ∈ SX ∧ yStar ∈ SY ∧
    ∀ x ∈ SX, ∀ y ∈ SY, E xStar y ≤ E xStar yStar ∧ E xStar yStar ≤ E x yStar

lemma isNashEquilibrium_def (E : X → Y → ℝ) (SX : Set X) (SY : Set Y) (xStar : X) (yStar : Y) :
    IsNashEquilibrium E SX SY xStar yStar ↔
      xStar ∈ SX ∧ yStar ∈ SY ∧
        ∀ x ∈ SX, ∀ y ∈ SY, E xStar y ≤ E xStar yStar ∧ E xStar yStar ≤ E x yStar :=
  Iff.rfl

@[simp, grind =]
lemma isNashEquilibrium_iff (E : X → Y → ℝ) (SX : Set X) (SY : Set Y) (xStar : X) (yStar : Y) :
    IsNashEquilibrium E SX SY xStar yStar ↔
      xStar ∈ SX ∧ yStar ∈ SY ∧
        ∀ x ∈ SX, ∀ y ∈ SY, E xStar y ≤ E xStar yStar ∧ E xStar yStar ≤ E x yStar :=
  Iff.rfl

/-- Nash equilibrium is equivalent to membership in `SX × SY` together with Mathlib's
`IsSaddlePointOn`. -/
theorem isNashEquilibrium_iff_isSaddlePointOn
    (E : X → Y → ℝ) (SX : Set X) (SY : Set Y) (xStar : X) (yStar : Y) :
    IsNashEquilibrium E SX SY xStar yStar ↔
      xStar ∈ SX ∧ yStar ∈ SY ∧ IsSaddlePointOn SX SY E xStar yStar :=
  ⟨fun ⟨hx, hy, h⟩ ↦ ⟨hx, hy, fun x hx' y hy' ↦ (h x hx' y hy').1.trans (h x hx' y hy').2⟩,
   fun ⟨hx, hy, h⟩ ↦ ⟨hx, hy, fun x hx' y hy' ↦ ⟨h xStar hx y hy', h x hx' yStar hy⟩⟩⟩

/-- Nash equilibrium is equivalent to simultaneous optimality: `xStar` minimizes `E · yStar`
on `SX` and `yStar` maximizes `E xStar ·` on `SY`. -/
theorem isNashEquilibrium_iff_isMinOn_isMaxOn
    (E : X → Y → ℝ) (SX : Set X) (SY : Set Y) (xStar : X) (yStar : Y) :
    IsNashEquilibrium E SX SY xStar yStar ↔
      xStar ∈ SX ∧ yStar ∈ SY ∧
        IsMinOn (fun x ↦ E x yStar) SX xStar ∧ IsMaxOn (E xStar) SY yStar :=
  ⟨fun ⟨hx, hy, h⟩ ↦ ⟨hx, hy, fun x hx' ↦ (h x hx' yStar hy).2, fun y hy' ↦ (h xStar hx y hy').1⟩,
   fun ⟨hx, hy, hmin, hmax⟩ ↦ ⟨hx, hy, fun _ hx' _ hy' ↦ ⟨hmax hy', hmin hx'⟩⟩⟩

/-- The upper envelope `x ↦ ⨆ y ∈ SY, (E x y : EReal)`, taking values in `EReal` so that
unbounded suprema evaluate to `+∞`. -/
@[expose] noncomputable def upperEnvelope (E : X → Y → ℝ) (SY : Set Y) (x : X) : EReal :=
  ⨆ y ∈ SY, (E x y : EReal)

/-- The lower envelope `y ↦ ⨅ x ∈ SX, (E x y : EReal)`, taking values in `EReal` so that
unbounded infima evaluate to `-∞`. -/
@[expose] noncomputable def lowerEnvelope (E : X → Y → ℝ) (SX : Set X) (y : Y) : EReal :=
  ⨅ x ∈ SX, (E x y : EReal)

lemma upperEnvelope_def (E : X → Y → ℝ) (SY : Set Y) (x : X) :
    upperEnvelope E SY x = ⨆ y ∈ SY, (E x y : EReal) := rfl

@[simp, grind =]
lemma upperEnvelope_apply (E : X → Y → ℝ) (SY : Set Y) (x : X) :
    upperEnvelope E SY x = ⨆ y ∈ SY, (E x y : EReal) := rfl

lemma lowerEnvelope_def (E : X → Y → ℝ) (SX : Set X) (y : Y) :
    lowerEnvelope E SX y = ⨅ x ∈ SX, (E x y : EReal) := rfl

@[simp, grind =]
lemma lowerEnvelope_apply (E : X → Y → ℝ) (SX : Set X) (y : Y) :
    lowerEnvelope E SX y = ⨅ x ∈ SX, (E x y : EReal) := rfl

/-- If `yStar ∈ SY` maximizes `E x ·` over `SY`, then `upperEnvelope E SY x = E x yStar`. -/
theorem upperEnvelope_eq_coe_of_isMaxOn
    {E : X → Y → ℝ} {SY : Set Y} {x : X} {yStar : Y}
    (hyStar : yStar ∈ SY) (hmax : IsMaxOn (E x) SY yStar) :
    upperEnvelope E SY x = (E x yStar : EReal) :=
  le_antisymm (iSup₂_le fun _ hy ↦ EReal.coe_le_coe_iff.mpr (hmax hy))
    (le_iSup₂ (f := fun y (_ : y ∈ SY) ↦ (E x y : EReal)) yStar hyStar)

/-- If `xStar ∈ SX` minimizes `E · y` over `SX`, then `lowerEnvelope E SX y = E xStar y`. -/
theorem lowerEnvelope_eq_coe_of_isMinOn
    {E : X → Y → ℝ} {SX : Set X} {xStar : X} {y : Y}
    (hxStar : xStar ∈ SX) (hmin : IsMinOn (fun x ↦ E x y) SX xStar) :
    lowerEnvelope E SX y = (E xStar y : EReal) :=
  le_antisymm (iInf₂_le (f := fun x (_ : x ∈ SX) ↦ (E x y : EReal)) xStar hxStar)
    (le_iInf₂ fun _ hx ↦ EReal.coe_le_coe_iff.mpr (hmin hx))

/-- A point `(xStar, yStar) ∈ SX × SY` is a global min-max solution of `E` on `SX × SY` if
`yStar` maximizes `E xStar ·` on `SY` and `E xStar yStar ≤ upperEnvelope E SY x` for all
`x ∈ SX`. -/
def IsGlobalMinMax (E : X → Y → ℝ) (SX : Set X) (SY : Set Y) (xStar : X) (yStar : Y) : Prop :=
  xStar ∈ SX ∧ yStar ∈ SY ∧ IsMaxOn (E xStar) SY yStar ∧
    ∀ x ∈ SX, (E xStar yStar : EReal) ≤ upperEnvelope E SY x

lemma isGlobalMinMax_def (E : X → Y → ℝ) (SX : Set X) (SY : Set Y) (xStar : X) (yStar : Y) :
    IsGlobalMinMax E SX SY xStar yStar ↔
      xStar ∈ SX ∧ yStar ∈ SY ∧ IsMaxOn (E xStar) SY yStar ∧
        ∀ x ∈ SX, (E xStar yStar : EReal) ≤ upperEnvelope E SY x := Iff.rfl

@[simp, grind =]
lemma isGlobalMinMax_iff (E : X → Y → ℝ) (SX : Set X) (SY : Set Y) (xStar : X) (yStar : Y) :
    IsGlobalMinMax E SX SY xStar yStar ↔
      xStar ∈ SX ∧ yStar ∈ SY ∧ IsMaxOn (E xStar) SY yStar ∧
        ∀ x ∈ SX, (E xStar yStar : EReal) ≤ upperEnvelope E SY x := Iff.rfl

/-- Characterization of global min-max solutions directly via the upper envelope inequality
`E xStar y ≤ E xStar yStar = upperEnvelope E SY xStar ≤ upperEnvelope E SY x`. -/
theorem isGlobalMinMax_iff_envelope
    (E : X → Y → ℝ) (SX : Set X) (SY : Set Y) (xStar : X) (yStar : Y) :
    IsGlobalMinMax E SX SY xStar yStar ↔
      xStar ∈ SX ∧ yStar ∈ SY ∧
        (∀ y ∈ SY, E xStar y ≤ E xStar yStar) ∧
        (∀ x ∈ SX, upperEnvelope E SY xStar ≤ upperEnvelope E SY x) := by
  constructor
  · rintro ⟨hx, hy, hmax, hle⟩
    exact ⟨hx, hy, fun _ hy' ↦ hmax hy', fun x hx' ↦ by
      rw [upperEnvelope_eq_coe_of_isMaxOn hy hmax]; exact hle x hx'⟩
  · rintro ⟨hx, hy, hmax, hle⟩
    have hmax' : IsMaxOn (E xStar) SY yStar := fun y hy' ↦ hmax y hy'
    exact ⟨hx, hy, hmax', fun x hx' ↦ by
      rw [← upperEnvelope_eq_coe_of_isMaxOn hy hmax']; exact hle x hx'⟩

/-- A point `(xStar, yStar) ∈ SX × SY` is a global max-min solution of `E` on `SX × SY` if
`xStar` minimizes `E · yStar` on `SX` and `lowerEnvelope E SX y ≤ E xStar yStar` for all
`y ∈ SY`. -/
def IsGlobalMaxMin (E : X → Y → ℝ) (SX : Set X) (SY : Set Y) (xStar : X) (yStar : Y) : Prop :=
  xStar ∈ SX ∧ yStar ∈ SY ∧ IsMinOn (fun x ↦ E x yStar) SX xStar ∧
    ∀ y ∈ SY, lowerEnvelope E SX y ≤ (E xStar yStar : EReal)

lemma isGlobalMaxMin_def (E : X → Y → ℝ) (SX : Set X) (SY : Set Y) (xStar : X) (yStar : Y) :
    IsGlobalMaxMin E SX SY xStar yStar ↔
      xStar ∈ SX ∧ yStar ∈ SY ∧ IsMinOn (fun x ↦ E x yStar) SX xStar ∧
        ∀ y ∈ SY, lowerEnvelope E SX y ≤ (E xStar yStar : EReal) := Iff.rfl

@[simp, grind =]
lemma isGlobalMaxMin_iff (E : X → Y → ℝ) (SX : Set X) (SY : Set Y) (xStar : X) (yStar : Y) :
    IsGlobalMaxMin E SX SY xStar yStar ↔
      xStar ∈ SX ∧ yStar ∈ SY ∧ IsMinOn (fun x ↦ E x yStar) SX xStar ∧
        ∀ y ∈ SY, lowerEnvelope E SX y ≤ (E xStar yStar : EReal) := Iff.rfl

/-- Characterization of global max-min solutions directly via the lower envelope inequality
`lowerEnvelope E SX y ≤ lowerEnvelope E SX yStar = E xStar yStar ≤ E x yStar`. -/
theorem isGlobalMaxMin_iff_envelope
    (E : X → Y → ℝ) (SX : Set X) (SY : Set Y) (xStar : X) (yStar : Y) :
    IsGlobalMaxMin E SX SY xStar yStar ↔
      xStar ∈ SX ∧ yStar ∈ SY ∧
        (∀ x ∈ SX, E xStar yStar ≤ E x yStar) ∧
        (∀ y ∈ SY, lowerEnvelope E SX y ≤ lowerEnvelope E SX yStar) := by
  constructor
  · rintro ⟨hx, hy, hmin, hle⟩
    exact ⟨hx, hy, fun _ hx' ↦ hmin hx', fun y hy' ↦ by
      rw [lowerEnvelope_eq_coe_of_isMinOn hx hmin]; exact hle y hy'⟩
  · rintro ⟨hx, hy, hmin, hle⟩
    have hmin' : IsMinOn (fun x ↦ E x yStar) SX xStar := fun x hx' ↦ hmin x hx'
    exact ⟨hx, hy, hmin', fun y hy' ↦ by
      rw [← lowerEnvelope_eq_coe_of_isMinOn hx hmin']; exact hle y hy'⟩

/-- Every Nash equilibrium is a global min-max solution. -/
theorem IsNashEquilibrium.isGlobalMinMax
    {E : X → Y → ℝ} {SX : Set X} {SY : Set Y} {xStar : X} {yStar : Y}
    (h : IsNashEquilibrium E SX SY xStar yStar) :
    IsGlobalMinMax E SX SY xStar yStar := by
  rcases (isNashEquilibrium_iff_isMinOn_isMaxOn E SX SY xStar yStar).mp h with
    ⟨hx, hy, hmin, hmax⟩
  exact ⟨hx, hy, hmax, fun x hx' ↦ (EReal.coe_le_coe_iff.mpr (hmin hx')).trans
    (le_iSup₂ (f := fun y (_ : y ∈ SY) ↦ (E x y : EReal)) yStar hy)⟩

/-- Every Nash equilibrium is a global max-min solution. -/
theorem IsNashEquilibrium.isGlobalMaxMin
    {E : X → Y → ℝ} {SX : Set X} {SY : Set Y} {xStar : X} {yStar : Y}
    (h : IsNashEquilibrium E SX SY xStar yStar) :
    IsGlobalMaxMin E SX SY xStar yStar := by
  rcases (isNashEquilibrium_iff_isMinOn_isMaxOn E SX SY xStar yStar).mp h with
    ⟨hx, hy, hmin, hmax⟩
  exact ⟨hx, hy, hmin, fun y hy' ↦
    (iInf₂_le (f := fun x (_ : x ∈ SX) ↦ (E x y : EReal)) xStar hx).trans
      (EReal.coe_le_coe_iff.mpr (hmax hy'))⟩

/-- A point is a Nash equilibrium if and only if it is simultaneously a global min-max
solution and a global max-min solution. -/
theorem isNashEquilibrium_iff_isGlobalMinMax_and_isGlobalMaxMin
    (E : X → Y → ℝ) (SX : Set X) (SY : Set Y) (xStar : X) (yStar : Y) :
    IsNashEquilibrium E SX SY xStar yStar ↔
      IsGlobalMinMax E SX SY xStar yStar ∧ IsGlobalMaxMin E SX SY xStar yStar :=
  ⟨fun h ↦ ⟨h.isGlobalMinMax, h.isGlobalMaxMin⟩,
   fun ⟨⟨hx, hy, hmax, _⟩, ⟨_, _, hmin, _⟩⟩ ↦
     (isNashEquilibrium_iff_isMinOn_isMaxOn E SX SY xStar yStar).mpr ⟨hx, hy, hmin, hmax⟩⟩

end Optimality

/-! ### Illustrative Examples -/

section Examples

/-- The bilinear objective `E(x, y) = x * y` on `ℝ × ℝ`. -/
@[expose] def bilinearObj (x y : ℝ) : ℝ := x * y

lemma bilinearObj_def (x y : ℝ) : bilinearObj x y = x * y := rfl

@[simp, grind =]
lemma bilinearObj_apply (x y : ℝ) : bilinearObj x y = x * y := rfl

private lemma upperEnvelope_add_mul_eq_top {c a : ℝ} (ha : a ≠ 0) :
    upperEnvelope (fun _ y ↦ c + a * y) Set.univ () = ⊤ := by
  rw [upperEnvelope_apply, eq_top_iff]
  refine le_of_forall_lt fun z hz ↦ ?_
  obtain ⟨r, hr⟩ : ∃ r : ℝ, z < (r : EReal) := by
    induction z using EReal.rec with
    | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
    | top => exact (lt_irrefl _ hz).elim
    | coe s => exact ⟨s + 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  have hy0 : c + a * ((r - c) / a) = r := by field_simp [ha]; ring
  exact lt_of_lt_of_le hr (by
    rw [← hy0]
    exact le_iSup₂ (f := fun y (_ : y ∈ Set.univ) ↦ ((c + a * y : ℝ) : EReal))
      ((r - c) / a) trivial)

private lemma lowerEnvelope_bilinearObj_eq_bot {y : ℝ} (hy : y ≠ 0) :
    lowerEnvelope bilinearObj Set.univ y = ⊥ := by
  rw [lowerEnvelope_apply, eq_bot_iff]
  refine le_of_forall_gt fun z hz ↦ ?_
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : EReal) < z := by
    induction z using EReal.rec with
    | bot => exact (lt_irrefl _ hz).elim
    | top => exact ⟨0, EReal.coe_lt_top 0⟩
    | coe s => exact ⟨s - 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  have hx0 : (r / y) * y = r := by field_simp [hy]
  exact lt_of_le_of_lt (by
    have h := iInf₂_le (f := fun x (_ : x ∈ Set.univ) ↦ (bilinearObj x y : EReal)) (r / y) trivial
    simpa [bilinearObj_apply, hx0] using h) hr

/-- The global min-max solutions of `bilinearObj` on `ℝ × ℝ` are precisely `{0} × ℝ`. -/
theorem isGlobalMinMax_bilinearObj_iff (x y : ℝ) :
    IsGlobalMinMax bilinearObj Set.univ Set.univ x y ↔ x = 0 := by
  constructor
  · rintro ⟨_, _, hmax, _⟩
    by_contra hx
    have h1 : bilinearObj x (y + x) ≤ bilinearObj x y := hmax (Set.mem_univ _)
    simp only [bilinearObj_apply] at h1
    nlinarith [sq_pos_of_ne_zero hx]
  · rintro rfl
    refine ⟨trivial, trivial, fun _ _ ↦ by simp, fun x' _ ↦ ?_⟩
    by_cases hx' : x' = 0
    · subst hx'; simp [upperEnvelope_apply]
    · have htop : upperEnvelope bilinearObj Set.univ x' = ⊤ := by
        simpa [upperEnvelope_apply, bilinearObj_apply] using
          upperEnvelope_add_mul_eq_top (c := 0) hx'
      rw [htop]; exact le_top

/-- The global max-min solutions of `bilinearObj` on `ℝ × ℝ` are precisely `ℝ × {0}`. -/
theorem isGlobalMaxMin_bilinearObj_iff (x y : ℝ) :
    IsGlobalMaxMin bilinearObj Set.univ Set.univ x y ↔ y = 0 := by
  constructor
  · rintro ⟨_, _, hmin, _⟩
    by_contra hy
    have h1 : bilinearObj x y ≤ bilinearObj (x - y) y := hmin (Set.mem_univ _)
    simp only [bilinearObj_apply] at h1
    nlinarith [sq_pos_of_ne_zero hy]
  · rintro rfl
    refine ⟨trivial, trivial, fun _ _ ↦ by simp, fun y' _ ↦ ?_⟩
    by_cases hy' : y' = 0
    · subst hy'; simp [lowerEnvelope_apply]
    · rw [lowerEnvelope_bilinearObj_eq_bot hy']; exact bot_le

/-- The unique Nash equilibrium of `bilinearObj` on `ℝ × ℝ` is `(0, 0)`. -/
theorem isNashEquilibrium_bilinearObj_iff (x y : ℝ) :
    IsNashEquilibrium bilinearObj Set.univ Set.univ x y ↔ x = 0 ∧ y = 0 := by
  rw [isNashEquilibrium_iff_isGlobalMinMax_and_isGlobalMaxMin,
    isGlobalMinMax_bilinearObj_iff, isGlobalMaxMin_bilinearObj_iff]

/-- The nonconvex-concave bivariate objective `E(x, y) = x ^ 4 / 4 - x ^ 2 / 2 + x * y`. -/
@[expose] noncomputable def bivariateObj (x y : ℝ) : ℝ :=
  x ^ 4 / 4 - x ^ 2 / 2 + x * y

lemma bivariateObj_def (x y : ℝ) : bivariateObj x y = x ^ 4 / 4 - x ^ 2 / 2 + x * y := rfl

@[simp, grind =]
lemma bivariateObj_apply (x y : ℝ) : bivariateObj x y = x ^ 4 / 4 - x ^ 2 / 2 + x * y := rfl

/-- The global min-max solutions of `bivariateObj` on `ℝ × ℝ` are precisely `{0} × ℝ`. -/
theorem isGlobalMinMax_bivariateObj_iff (x y : ℝ) :
    IsGlobalMinMax bivariateObj Set.univ Set.univ x y ↔ x = 0 := by
  constructor
  · rintro ⟨_, _, hmax, _⟩
    by_contra hx
    have h1 : bivariateObj x (y + x) ≤ bivariateObj x y := hmax (Set.mem_univ _)
    simp only [bivariateObj_apply] at h1
    nlinarith [sq_pos_of_ne_zero hx]
  · rintro rfl
    refine ⟨trivial, trivial, fun _ _ ↦ by simp, fun x' _ ↦ ?_⟩
    by_cases hx' : x' = 0
    · subst hx'; simp [upperEnvelope_apply]
    · have htop : upperEnvelope bivariateObj Set.univ x' = ⊤ := by
        have h := upperEnvelope_add_mul_eq_top (c := x' ^ 4 / 4 - x' ^ 2 / 2) hx'
        simpa only [upperEnvelope_apply, bivariateObj_apply] using h
      rw [htop]; exact le_top

/-- The global max-min solutions of `bivariateObj` on `ℝ × ℝ` are precisely `(±1, 0)`. -/
theorem isGlobalMaxMin_bivariateObj_iff (x y : ℝ) :
    IsGlobalMaxMin bivariateObj Set.univ Set.univ x y ↔ (x = 1 ∨ x = -1) ∧ y = 0 := by
  constructor
  · rintro ⟨_, _, hmin, hle⟩
    have hmin1 : IsMinOn (fun x' ↦ bivariateObj x' 0) Set.univ 1 := by
      rw [isMinOn_iff]
      intro x' _
      simp only [bivariateObj_apply]
      nlinarith [sq_nonneg (x' ^ 2 - 1)]
    have hlow0 : lowerEnvelope bivariateObj Set.univ 0 = ((-1 / 4 : ℝ) : EReal) := by
      have h := lowerEnvelope_eq_coe_of_isMinOn (xStar := 1) (y := 0) (Set.mem_univ 1) hmin1
      have hv : bivariateObj 1 0 = -1 / 4 := by norm_num [bivariateObj_apply]
      rwa [hv] at h
    have hge : (-1 / 4 : ℝ) ≤ bivariateObj x y := by
      have h0 := hle 0 (Set.mem_univ 0)
      rwa [hlow0, EReal.coe_le_coe_iff] at h0
    have hy0 : y = 0 := by
      by_contra hy
      have h1 : bivariateObj x y ≤ bivariateObj 1 y := isMinOn_iff.mp hmin 1 (Set.mem_univ 1)
      have h2 : bivariateObj x y ≤ bivariateObj (-1) y :=
        isMinOn_iff.mp hmin (-1) (Set.mem_univ (-1))
      simp only [bivariateObj_apply] at hge h1 h2
      rcases lt_or_gt_of_ne hy with _ | _ <;> linarith
    subst hy0
    have hle1 : bivariateObj x 0 ≤ -1 / 4 := by
      have h1 : bivariateObj x 0 ≤ bivariateObj 1 0 := isMinOn_iff.mp hmin 1 (Set.mem_univ 1)
      have hv : bivariateObj 1 0 = -1 / 4 := by norm_num [bivariateObj_apply]
      linarith
    simp only [bivariateObj_apply] at hge hle1
    have hx2 : x ^ 2 = 1 := by nlinarith [sq_nonneg (x ^ 2 - 1)]
    exact ⟨sq_eq_one_iff.mp hx2, rfl⟩
  · rintro ⟨hx_cases, rfl⟩
    have hval : bivariateObj x 0 = -1 / 4 := by
      rcases hx_cases with rfl | rfl <;> norm_num [bivariateObj_apply]
    have hmin : IsMinOn (fun x' ↦ bivariateObj x' 0) Set.univ x := by
      rw [isMinOn_iff]
      intro x' _
      rw [hval, bivariateObj_apply]
      nlinarith [sq_nonneg (x' ^ 2 - 1)]
    refine ⟨trivial, trivial, hmin, fun y' _ ↦ ?_⟩
    rw [hval, lowerEnvelope_apply]
    by_cases hy' : y' ≤ 0
    · exact (iInf₂_le (f := fun x' (_ : x' ∈ Set.univ) ↦ (bivariateObj x' y' : EReal)) 1 trivial
        ).trans (EReal.coe_le_coe_iff.mpr (by rw [bivariateObj_apply]; linarith))
    · push Not at hy'
      exact (iInf₂_le (f := fun x' (_ : x' ∈ Set.univ) ↦ (bivariateObj x' y' : EReal)) (-1) trivial
        ).trans (EReal.coe_le_coe_iff.mpr (by rw [bivariateObj_apply]; linarith))

/-- `bivariateObj` admits no Nash equilibrium on `ℝ × ℝ`. -/
theorem not_exists_isNashEquilibrium_bivariateObj :
    ¬ ∃ x y : ℝ, IsNashEquilibrium bivariateObj Set.univ Set.univ x y := by
  rintro ⟨x, y, hne⟩
  rw [isNashEquilibrium_iff_isGlobalMinMax_and_isGlobalMaxMin,
    isGlobalMinMax_bivariateObj_iff, isGlobalMaxMin_bivariateObj_iff] at hne
  rcases hne with ⟨rfl, hx, _⟩
  norm_num at hx

end Examples

/-! ### $\ell^\infty$ Balls, CBO Weights, and Consensus Points -/

section Consensus

/-- The closed $\ell^\infty$ ball centered at `x` with radius `r` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def linfClosedBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x' | ∀ k : Fin d, |x' k - x k| ≤ r}

lemma linfClosedBall_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    linfClosedBall x r = {x' | ∀ k : Fin d, |x' k - x k| ≤ r} := rfl

@[simp, grind =]
lemma mem_linfClosedBall_iff {d : ℕ} {x x' : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    x' ∈ linfClosedBall x r ↔ ∀ k : Fin d, |x' k - x k| ≤ r := Iff.rfl

/-- The open $\ell^\infty$ ball centered at `x` with radius `r` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def linfOpenBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x' | ∀ k : Fin d, |x' k - x k| < r}

lemma linfOpenBall_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    linfOpenBall x r = {x' | ∀ k : Fin d, |x' k - x k| < r} := rfl

@[simp, grind =]
lemma mem_linfOpenBall_iff {d : ℕ} {x x' : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    x' ∈ linfOpenBall x r ↔ ∀ k : Fin d, |x' k - x k| < r := Iff.rfl

/-- Every closed $\ell^\infty$ ball is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_linfClosedBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsClosed (linfClosedBall x r) := by
  have hEq : linfClosedBall x r = ⋂ k : Fin d, {x' | |x' k - x k| ≤ r} := by
    ext x'; simp [mem_linfClosedBall_iff]
  rw [hEq]
  exact isClosed_iInter fun k ↦
    isClosed_le (((EuclideanSpace.proj k).continuous.sub continuous_const).abs) continuous_const

/-- Every closed $\ell^\infty$ ball is Borel measurable. -/
theorem measurableSet_linfClosedBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    MeasurableSet (linfClosedBall x r) :=
  (isClosed_linfClosedBall x r).measurableSet

/-- Every open $\ell^\infty$ ball is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_linfOpenBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsOpen (linfOpenBall x r) := by
  have hEq : linfOpenBall x r = ⋂ k : Fin d, {x' | |x' k - x k| < r} := by
    ext x'; simp [mem_linfOpenBall_iff]
  rw [hEq]
  exact isOpen_iInter_of_finite fun k ↦
    isOpen_lt (((EuclideanSpace.proj k).continuous.sub continuous_const).abs) continuous_const

/-- The open $\ell^\infty$ ball is contained in the closed $\ell^\infty$ ball of the same
center and radius. -/
theorem linfOpenBall_subset_linfClosedBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    linfOpenBall x r ⊆ linfClosedBall x r :=
  fun _ hx' k ↦ le_of_lt (hx' k)

/-- The center lies in `linfClosedBall x r` whenever `0 ≤ r`. -/
theorem center_mem_linfClosedBall {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ linfClosedBall x r :=
  fun k ↦ by simp [hr]

/-- Monotonicity of closed $\ell^\infty$ balls in the radius. -/
theorem linfClosedBall_mono {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    linfClosedBall x r₁ ⊆ linfClosedBall x r₂ :=
  fun _ hx' k ↦ (hx' k).trans h

/-- Points in `linfClosedBall x r` satisfy the Euclidean bound `‖x' - x‖ ≤ √d * r`. -/
theorem norm_sub_le_of_mem_linfClosedBall {d : ℕ} {x x' : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : 0 ≤ r) (hx' : x' ∈ linfClosedBall x r) :
    ‖x' - x‖ ≤ Real.sqrt d * r := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ k : Fin d, ‖(x' - x) k‖ ^ 2 ≤ (d : ℝ) * r ^ 2 := by
    calc ∑ k : Fin d, ‖(x' - x) k‖ ^ 2 ≤ ∑ _k : Fin d, r ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk : ‖(x' - x) k‖ ≤ r := by simpa [Real.norm_eq_abs, PiLp.sub_apply] using hx' k
          exact sq_le_sq' (by linarith [norm_nonneg ((x' - x) k)]) hk
      _ = (d : ℝ) * r ^ 2 := by simp
  calc Real.sqrt (∑ k : Fin d, ‖(x' - x) k‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * r ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * r := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr]

/-- Coordinatewise difference is bounded by the Euclidean norm. -/
theorem abs_sub_le_norm {d : ℕ} (x x' : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    |x' k - x k| ≤ ‖x' - x‖ := by
  simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x' - x) k

/-- Every closed $\ell^\infty$ ball in `EuclideanSpace ℝ (Fin d)` is compact. -/
theorem isCompact_linfClosedBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsCompact (linfClosedBall x r) := by
  by_cases hr : 0 ≤ r
  · refine (isCompact_closedBall x (Real.sqrt d * r)).of_isClosed_subset
      (isClosed_linfClosedBall x r) fun x' hx' ↦ ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact norm_sub_le_of_mem_linfClosedBall hr hx'
  · push Not at hr
    by_cases hd : d = 0
    · subst hd; exact Set.Subsingleton.isCompact Set.subsingleton_of_subsingleton
    · let k0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
      have hempty : linfClosedBall x r = ∅ := by
        ext x'
        simp only [mem_linfClosedBall_iff, Set.mem_empty_iff_false, iff_false]
        intro h; linarith [abs_nonneg (x' k0 - x k0), h k0]
      rw [hempty]; exact isCompact_empty

/-- The Gibbs-Boltzmann CBO weight function `ω_α^E(x, y) = exp(-α * E(x, y))`. -/
@[expose] noncomputable def cboWeight {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-α * E x y)

lemma cboWeight_def {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    cboWeight E α x y = Real.exp (-α * E x y) := rfl

@[simp, grind =]
lemma cboWeight_apply {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    cboWeight E α x y = Real.exp (-α * E x y) := rfl

/-- The CBO weight is strictly positive everywhere. -/
theorem cboWeight_pos {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 < cboWeight E α x y :=
  Real.exp_pos _

/-- Upper bound on `cboWeight E α x y` from a lower bound `cLow ≤ E x y` when `0 ≤ α`. -/
theorem cboWeight_le {d : ℕ}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {α cLow : ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hα : 0 ≤ α) (hLow : cLow ≤ E x y) :
    cboWeight E α x y ≤ Real.exp (-α * cLow) :=
  Real.exp_le_exp.mpr (by nlinarith)

/-- Lower bound on `cboWeight E α x y` from an upper bound `E x y ≤ cHigh` when `0 ≤ α`. -/
theorem le_cboWeight {d : ℕ}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {α cHigh : ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hα : 0 ≤ α) (hHigh : E x y ≤ cHigh) :
    Real.exp (-α * cHigh) ≤ cboWeight E α x y :=
  Real.exp_le_exp.mpr (by nlinarith)

/-- Inner consensus point `Y_β(ρY, x) = (∫ ω_{-β}^E(x, y) dρY)⁻¹ • ∫ ω_{-β}^E(x, y) • y dρY`
targeting `arg max_y E(x, y)`. -/
@[expose] noncomputable def innerConsensus {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (ρY : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (∫ y, cboWeight E (-β) x y ∂ρY)⁻¹ • ∫ y, cboWeight E (-β) x y • y ∂ρY

lemma innerConsensus_def {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (ρY : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    innerConsensus E β ρY x =
      (∫ y, cboWeight E (-β) x y ∂ρY)⁻¹ • ∫ y, cboWeight E (-β) x y • y ∂ρY := rfl

lemma innerConsensus_apply {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ) (ρY : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    innerConsensus E β ρY x =
      (∫ y, cboWeight E (-β) x y ∂ρY)⁻¹ • ∫ y, cboWeight E (-β) x y • y ∂ρY := rfl

/-- Outer consensus point `X_{α, β}(ρX, ρY)` weighted by `ω_α^E(x, Y_β(ρY, x))`. -/
@[expose] noncomputable def outerConsensus {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α β : ℝ) (ρX ρY : Measure (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  (∫ x, cboWeight E α x (innerConsensus E β ρY x) ∂ρX)⁻¹ •
    ∫ x, cboWeight E α x (innerConsensus E β ρY x) • x ∂ρX

lemma outerConsensus_def {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α β : ℝ) (ρX ρY : Measure (EuclideanSpace ℝ (Fin d))) :
    outerConsensus E α β ρX ρY =
      (∫ x, cboWeight E α x (innerConsensus E β ρY x) ∂ρX)⁻¹ •
        ∫ x, cboWeight E α x (innerConsensus E β ρY x) • x ∂ρX := rfl

lemma outerConsensus_apply {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (α β : ℝ) (ρX ρY : Measure (EuclideanSpace ℝ (Fin d))) :
    outerConsensus E α β ρX ρY =
      (∫ x, cboWeight E α x (innerConsensus E β ρY x) ∂ρX)⁻¹ •
        ∫ x, cboWeight E α x (innerConsensus E β ρY x) • x ∂ρX := rfl

/-- Idealized outer consensus point weighted by the exact inner maximizer `yBar x`,
matching `X_{α, ∞}(ρX)` in the Laplace principle analysis. -/
@[expose] noncomputable def exactOuterConsensus {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (yBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (ρX : Measure (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  (∫ x, cboWeight E α x (yBar x) ∂ρX)⁻¹ • ∫ x, cboWeight E α x (yBar x) • x ∂ρX

lemma exactOuterConsensus_def {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (yBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (ρX : Measure (EuclideanSpace ℝ (Fin d))) :
    exactOuterConsensus E yBar α ρX =
      (∫ x, cboWeight E α x (yBar x) ∂ρX)⁻¹ • ∫ x, cboWeight E α x (yBar x) • x ∂ρX := rfl

lemma exactOuterConsensus_apply {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (yBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (ρX : Measure (EuclideanSpace ℝ (Fin d))) :
    exactOuterConsensus E yBar α ρX =
      (∫ x, cboWeight E α x (yBar x) ∂ρX)⁻¹ • ∫ x, cboWeight E α x (yBar x) • x ∂ρX := rfl

end Consensus

/-! ### Landscape Assumption (Assumption 1) and Nonconvex-Nonconcave Witness -/

section Landscape

/-- Inner-landscape regularity, global bounds, inner maximizer, inverse-continuity, and uniform
continuity modulus conditions for min-max CBO convergence. -/
structure IsInnerMinMaxLandscape {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (yBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (cLow cHigh EInf eta nu R0 : ℝ) : Prop where
  /-- Joint continuity of the objective function `E`. -/
  continuous_E : Continuous (Function.uncurry E)
  /-- Global lower bound on `E`. -/
  cLow_le : ∀ x y, cLow ≤ E x y
  /-- Global upper bound on `E`. -/
  le_cHigh : ∀ x y, E x y ≤ cHigh
  /-- Inner maximizer property `E(x, y) ≤ E(x, yBar(x))`. -/
  isMax_yBar : ∀ x y, E x y ≤ E x (yBar x)
  /-- Positivity of the inner far-field gap `EInf`. -/
  EInf_pos : 0 < EInf
  /-- Positivity of the inner inverse-continuity constant `eta`. -/
  eta_pos : 0 < eta
  /-- Positivity of the inverse-continuity exponent `nu`. -/
  nu_pos : 0 < nu
  /-- Positivity of the local ball radius `R0`. -/
  R0_pos : 0 < R0
  /-- Inner inverse continuity on `B_{R0}(yBar(x))`. -/
  invCont_y : ∀ x y, y ∈ linfClosedBall (yBar x) R0 →
    eta * ‖y - yBar x‖ ≤ |E x y - E x (yBar x)| ^ nu
  /-- Inner far-field separation outside `B_{R0}(yBar(x))`. -/
  farField_y : ∀ x y, y ∉ linfClosedBall (yBar x) R0 → EInf < E x (yBar x) - E x y
  /-- Uniform modulus of continuity in `y` around `yBar(x)`. -/
  unifMod_y : ∀ q > 0, ∃ r ∈ Set.Ioc 0 R0,
    ∀ x, ∀ y ∈ linfClosedBall (yBar x) r, |E x y - E x (yBar x)| ≤ q

/-- Full landscape regularity, Lipschitz, inverse-continuity, and far-field growth conditions
for min-max CBO convergence together with joint continuity of `E`. -/
structure IsMinMaxLandscape {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar yStar : EuclideanSpace ℝ (Fin d))
    (yBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (cLow cHigh L cBar1 cBar2 EInf eta nu R0 EInfStar etaStar : ℝ) : Prop
    extends IsInnerMinMaxLandscape E yBar cLow cHigh EInf eta nu R0 where
  /-- Positivity of the local Lipschitz constant `L`. -/
  L_pos : 0 < L
  /-- Quadratic-growth local Lipschitz continuity of `E`. -/
  lip_E : ∀ x₁ x₂ y₁ y₂,
    |E x₁ y₁ - E x₂ y₂| ≤
      L * (1 + ‖x₁‖ + ‖x₂‖ + ‖y₁‖ + ‖y₂‖) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)
  /-- Consistency `yBar(xStar) = yStar` at the global min-max point. -/
  yBar_xStar : yBar xStar = yStar
  /-- Outer minimizer property `E(xStar, yBar(xStar)) ≤ E(x, yBar(x))`. -/
  isMin_xStar : ∀ x, E xStar (yBar xStar) ≤ E x (yBar x)
  /-- Positivity of the Lipschitz constant `cBar1` of `yBar`. -/
  cBar1_pos : 0 < cBar1
  /-- Positivity of the uniform bound `cBar2` on `yBar`. -/
  cBar2_pos : 0 < cBar2
  /-- Global Lipschitz continuity of `yBar`. -/
  lip_yBar : ∀ x₁ x₂, ‖yBar x₁ - yBar x₂‖ ≤ cBar1 * ‖x₁ - x₂‖
  /-- Uniform boundedness of `yBar`. -/
  norm_yBar_le : ∀ x, ‖yBar x‖ ≤ cBar2
  /-- Positivity of the outer far-field gap `EInfStar`. -/
  EInfStar_pos : 0 < EInfStar
  /-- Positivity of the outer inverse-continuity constant `etaStar`. -/
  etaStar_pos : 0 < etaStar
  /-- Outer inverse continuity on `B_{R0}(xStar)`. -/
  invCont_x : ∀ x, x ∈ linfClosedBall xStar R0 →
    etaStar * ‖x - xStar‖ ≤ |E x (yBar x) - E xStar (yBar xStar)| ^ nu
  /-- Outer far-field separation outside `B_{R0}(xStar)`. -/
  farField_x : ∀ x, x ∉ linfClosedBall xStar R0 →
    EInfStar < E x (yBar x) - E xStar (yBar xStar)
  /-- Modulus of continuity of the upper envelope at `xStar`. -/
  unifMod_x : ∀ q > 0, ∃ r ∈ Set.Ioc 0 R0,
    ∀ x ∈ linfClosedBall xStar r, |E x (yBar x) - E xStar (yBar xStar)| ≤ q

/-- Any objective satisfying `IsMinMaxLandscape` achieves a global min-max solution at
`(xStar, yStar)` over `Set.univ × Set.univ`. -/
theorem IsMinMaxLandscape.isGlobalMinMax {d : ℕ}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar yStar : EuclideanSpace ℝ (Fin d)}
    {yBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {cLow cHigh L cBar1 cBar2 EInf eta nu R0 EInfStar etaStar : ℝ}
    (h : IsMinMaxLandscape E xStar yStar yBar cLow cHigh L cBar1 cBar2 EInf eta nu R0
      EInfStar etaStar) :
    IsGlobalMinMax E Set.univ Set.univ xStar yStar := by
  refine ⟨trivial, trivial, fun y _ ↦ h.yBar_xStar ▸ h.isMax_yBar xStar y, fun x _ ↦ ?_⟩
  rw [← h.yBar_xStar]
  have hmax_x : IsMaxOn (E x) Set.univ (yBar x) := fun y _ ↦ h.isMax_yBar x y
  rw [upperEnvelope_eq_coe_of_isMaxOn (Set.mem_univ (yBar x)) hmax_x]
  exact EReal.coe_le_coe_iff.mpr (h.isMin_xStar x)

/-- Intended-domain nonconvex-nonconcave nondifferentiable objective witness on
`EuclideanSpace ℝ (Fin 1)`:
`E(x, y) = -(y₀ - (1/10) tanh(x₀))² / (1 + (y₀ - (1/10) tanh(x₀))²) + |tanh(x₀)|`. -/
@[expose] noncomputable def sampleNonconvexObj (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -(y 0 - (1 / 10 : ℝ) * Real.tanh (x 0)) ^ 2 /
      (1 + (y 0 - (1 / 10 : ℝ) * Real.tanh (x 0)) ^ 2) +
    |Real.tanh (x 0)|

lemma sampleNonconvexObj_def (x y : EuclideanSpace ℝ (Fin 1)) :
    sampleNonconvexObj x y =
      -(y 0 - (1 / 10 : ℝ) * Real.tanh (x 0)) ^ 2 /
          (1 + (y 0 - (1 / 10 : ℝ) * Real.tanh (x 0)) ^ 2) +
        |Real.tanh (x 0)| := rfl

@[simp, grind =]
lemma sampleNonconvexObj_apply (x y : EuclideanSpace ℝ (Fin 1)) :
    sampleNonconvexObj x y =
      -(y 0 - (1 / 10 : ℝ) * Real.tanh (x 0)) ^ 2 /
          (1 + (y 0 - (1 / 10 : ℝ) * Real.tanh (x 0)) ^ 2) +
        |Real.tanh (x 0)| := rfl

/-- Exact inner maximizer `yBar(x) = (1/10) • e₀ * tanh(x₀)` for `sampleNonconvexObj`. -/
@[expose] noncomputable def sampleNonconvexYBar (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  (1 / 10 : ℝ) • PiLp.single 2 (0 : Fin 1) (Real.tanh (x 0))

lemma sampleNonconvexYBar_def (x : EuclideanSpace ℝ (Fin 1)) :
    sampleNonconvexYBar x = (1 / 10 : ℝ) • PiLp.single 2 (0 : Fin 1) (Real.tanh (x 0)) := rfl

@[simp, grind =]
lemma sampleNonconvexYBar_apply_zero (x : EuclideanSpace ℝ (Fin 1)) :
    sampleNonconvexYBar x 0 = (1 / 10 : ℝ) * Real.tanh (x 0) := by
  simp [sampleNonconvexYBar]

private lemma norm_fin1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma hasDerivAt_real_tanh (t : ℝ) :
    HasDerivAt Real.tanh (1 / (Real.cosh t) ^ 2) t := by
  have hEq : Real.tanh = fun s ↦ Real.sinh s / Real.cosh s := funext Real.tanh_eq_sinh_div_cosh
  rw [hEq]
  have hpos : Real.cosh t ≠ 0 := ne_of_gt (Real.cosh_pos t)
  convert (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hpos using 1
  have hid : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
  field_simp [hpos]; linarith

private lemma continuous_real_tanh : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_real_tanh t).continuousAt

private lemma abs_tanh_sub_le (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  have hlip : LipschitzWith 1 Real.tanh := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hasDerivAt_real_tanh t).differentiableAt)
      fun t ↦ ?_
    rw [(hasDerivAt_real_tanh t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (by nlinarith [Real.one_le_cosh t])
  simpa [Real.dist_eq] using hlip.dist_le_mul a b

private lemma strictMono_real_tanh : StrictMono Real.tanh :=
  strictMono_of_deriv_pos fun t ↦ by
    rw [(hasDerivAt_real_tanh t).deriv]
    exact div_pos one_pos (sq_pos_of_pos (Real.cosh_pos t))

private lemma abs_tanh_ge_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) :
    (1 / 4 : ℝ) * |t| ≤ |Real.tanh t| := by
  wlog hnonneg : 0 ≤ t generalizing t
  · simpa [Real.tanh_neg, abs_neg] using this (t := -t) (by simpa using ht) (by linarith)
  have ht1 : t ≤ 1 := (abs_le.mp ht).2
  have htan_nn : 0 ≤ Real.tanh t := by
    rw [← Real.tanh_zero]; exact strictMono_real_tanh.monotone hnonneg
  rw [abs_of_nonneg hnonneg, abs_of_nonneg htan_nn]
  by_cases h0 : t = 0
  · subst h0; simp [Real.tanh_zero]
  · have hpos : 0 < t := lt_of_le_of_ne hnonneg (Ne.symm h0)
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope Real.tanh hpos continuous_real_tanh.continuousOn
      fun s _ ↦ (hasDerivAt_real_tanh s).differentiableAt.differentiableWithinAt
    have hderiv : (1 / 4 : ℝ) ≤ deriv Real.tanh c := by
      rw [(hasDerivAt_real_tanh c).deriv]
      have hc_le : Real.cosh c ≤ (2.72 + 1) / 2 := by
        rw [Real.cosh_eq]
        have h1 : Real.exp c ≤ Real.exp 1 := Real.exp_le_exp.mpr (le_of_lt hc.2 |>.trans ht1)
        have h2 : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hc.1])
        linarith [Real.exp_one_lt_d9]
      rw [le_div_iff₀ (sq_pos_of_pos (Real.cosh_pos c))]
      nlinarith [Real.cosh_pos c]
    rw [hmv, Real.tanh_zero, sub_zero, sub_zero, le_div_iff₀ hpos] at hderiv
    linarith

private lemma ratSq_lip (u v : ℝ) :
    |u ^ 2 / (1 + u ^ 2) - v ^ 2 / (1 + v ^ 2)| ≤ |u - v| := by
  have hu : 0 < 1 + u ^ 2 := by positivity
  have hv : 0 < 1 + v ^ 2 := by positivity
  have hdiff : u ^ 2 / (1 + u ^ 2) - v ^ 2 / (1 + v ^ 2) =
      (u - v) * ((u + v) / ((1 + u ^ 2) * (1 + v ^ 2))) := by
    field_simp [ne_of_gt hu, ne_of_gt hv]; ring
  rw [hdiff, abs_mul]
  have hbound : |(u + v) / ((1 + u ^ 2) * (1 + v ^ 2))| ≤ 1 := by
    rw [abs_div, abs_of_pos (mul_pos hu hv), div_le_one (mul_pos hu hv)]
    have h1 : |u| ≤ (1 + u ^ 2) / 2 := by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
    have h2 : |v| ≤ (1 + v ^ 2) / 2 := by nlinarith [sq_abs v, sq_nonneg (|v| - 1)]
    have htri : |u + v| ≤ |u| + |v| := abs_add_le u v
    nlinarith [sq_nonneg u, sq_nonneg v]
  calc |u - v| * |(u + v) / ((1 + u ^ 2) * (1 + v ^ 2))| ≤ |u - v| * 1 :=
        mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
    _ = |u - v| := mul_one _

/-- `sampleNonconvexObj` satisfies `IsMinMaxLandscape` with global min-max solution `(0, 0)`,
`yBar = sampleNonconvexYBar`, `cBar1 = 1/10`, `nu = 1/2`, and `R0 = 1`. -/
theorem isMinMaxLandscape_sampleNonconvexObj :
    IsMinMaxLandscape sampleNonconvexObj 0 0 sampleNonconvexYBar
      (-1) 1 2 (1 / 10) (1 / 10) (1 / 3) (1 / 2) (1 / 2) 1 (1 / 2) (1 / 2) where
  continuous_E := by
    have hx : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst
    have hy : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd
    have hu : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        p.2 0 - (1 / 10 : ℝ) * Real.tanh (p.1 0)) :=
      hy.sub (continuous_const.mul (continuous_real_tanh.comp hx))
    have hden : ∀ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        1 + (p.2 0 - (1 / 10 : ℝ) * Real.tanh (p.1 0)) ^ 2 ≠ 0 :=
      fun _ ↦ ne_of_gt (by positivity)
    exact ((hu.pow 2).neg.div (continuous_const.add (hu.pow 2)) hden).add
      ((continuous_real_tanh.comp hx).abs)
  cLow_le x y := by
    rw [sampleNonconvexObj_apply]
    set u := y 0 - (1 / 10 : ℝ) * Real.tanh (x 0)
    have h1 : u ^ 2 / (1 + u ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [neg_div]; linarith [abs_nonneg (Real.tanh (x 0))]
  le_cHigh x y := by
    rw [sampleNonconvexObj_apply]
    set u := y 0 - (1 / 10 : ℝ) * Real.tanh (x 0)
    have h1 : -u ^ 2 / (1 + u ^ 2) ≤ 0 := by
      rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (sq_nonneg u) (by positivity))
    linarith [le_of_lt (Real.abs_tanh_lt_one (x 0))]
  L_pos := by norm_num
  lip_E x₁ x₂ y₁ y₂ := by
    rw [sampleNonconvexObj_apply, sampleNonconvexObj_apply]
    set u₁ := y₁ 0 - (1 / 10 : ℝ) * Real.tanh (x₁ 0)
    set u₂ := y₂ 0 - (1 / 10 : ℝ) * Real.tanh (x₂ 0)
    have hsplit : (-u₁ ^ 2 / (1 + u₁ ^ 2) + |Real.tanh (x₁ 0)|) -
        (-u₂ ^ 2 / (1 + u₂ ^ 2) + |Real.tanh (x₂ 0)|) =
        -(u₁ ^ 2 / (1 + u₁ ^ 2) - u₂ ^ 2 / (1 + u₂ ^ 2)) +
          (|Real.tanh (x₁ 0)| - |Real.tanh (x₂ 0)|) := by ring
    rw [hsplit]
    have h1 : |-(u₁ ^ 2 / (1 + u₁ ^ 2) - u₂ ^ 2 / (1 + u₂ ^ 2))| ≤ |u₁ - u₂| := by
      rw [abs_neg]; exact ratSq_lip u₁ u₂
    have hu_diff : |u₁ - u₂| ≤ |y₁ 0 - y₂ 0| + (1 / 10 : ℝ) * |x₁ 0 - x₂ 0| := by
      have heq : u₁ - u₂ =
          (y₁ 0 - y₂ 0) - (1 / 10 : ℝ) * (Real.tanh (x₁ 0) - Real.tanh (x₂ 0)) := by
        dsimp [u₁, u₂]; ring
      rw [heq]
      calc |(y₁ 0 - y₂ 0) - (1 / 10 : ℝ) * (Real.tanh (x₁ 0) - Real.tanh (x₂ 0))|
          ≤ |y₁ 0 - y₂ 0| + |(1 / 10 : ℝ) * (Real.tanh (x₁ 0) - Real.tanh (x₂ 0))| := abs_sub _ _
        _ = |y₁ 0 - y₂ 0| + (1 / 10 : ℝ) * |Real.tanh (x₁ 0) - Real.tanh (x₂ 0)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
        _ ≤ |y₁ 0 - y₂ 0| + (1 / 10 : ℝ) * |x₁ 0 - x₂ 0| := by
          linarith [abs_tanh_sub_le (x₁ 0) (x₂ 0)]
    have h2 : |(|Real.tanh (x₁ 0)| - |Real.tanh (x₂ 0)|)| ≤ |x₁ 0 - x₂ 0| :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_tanh_sub_le (x₁ 0) (x₂ 0))
    have hnx : |x₁ 0 - x₂ 0| = ‖x₁ - x₂‖ := by rw [norm_fin1, PiLp.sub_apply]
    have hny : |y₁ 0 - y₂ 0| = ‖y₁ - y₂‖ := by rw [norm_fin1, PiLp.sub_apply]
    have htri := abs_add_le (-(u₁ ^ 2 / (1 + u₁ ^ 2) - u₂ ^ 2 / (1 + u₂ ^ 2)))
      (|Real.tanh (x₁ 0)| - |Real.tanh (x₂ 0)|)
    have hfactor : 1 ≤ 1 + ‖x₁‖ + ‖x₂‖ + ‖y₁‖ + ‖y₂‖ := by
      linarith [norm_nonneg x₁, norm_nonneg x₂, norm_nonneg y₁, norm_nonneg y₂]
    nlinarith [htri, h1, hu_diff, h2, hnx, hny, hfactor, norm_nonneg (x₁ - x₂),
      norm_nonneg (y₁ - y₂)]
  isMax_yBar x y := by
    rw [sampleNonconvexObj_apply, sampleNonconvexObj_apply, sampleNonconvexYBar_apply_zero]
    set u := y 0 - (1 / 10 : ℝ) * Real.tanh (x 0)
    have hnonpos : -u ^ 2 / (1 + u ^ 2) ≤ 0 := by
      rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (sq_nonneg u) (by positivity))
    simp only [sub_self, zero_pow two_ne_zero, neg_zero, zero_div, zero_add]; linarith
  yBar_xStar := by
    ext k; fin_cases k; simp [sampleNonconvexYBar_apply_zero, Real.tanh_zero]
  isMin_xStar x := by
    rw [sampleNonconvexObj_apply, sampleNonconvexObj_apply,
      sampleNonconvexYBar_apply_zero, sampleNonconvexYBar_apply_zero]
    simp [Real.tanh_zero]
  cBar1_pos := by norm_num
  cBar2_pos := by norm_num
  lip_yBar x₁ x₂ := by
    rw [norm_fin1, norm_fin1, PiLp.sub_apply, PiLp.sub_apply,
      sampleNonconvexYBar_apply_zero, sampleNonconvexYBar_apply_zero]
    have heq : (1 / 10 : ℝ) * Real.tanh (x₁ 0) - (1 / 10 : ℝ) * Real.tanh (x₂ 0) =
        (1 / 10 : ℝ) * (Real.tanh (x₁ 0) - Real.tanh (x₂ 0)) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    exact mul_le_mul_of_nonneg_left (abs_tanh_sub_le (x₁ 0) (x₂ 0)) (by norm_num)
  norm_yBar_le x := by
    rw [norm_fin1, sampleNonconvexYBar_apply_zero, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    linarith [le_of_lt (Real.abs_tanh_lt_one (x 0))]
  EInf_pos := by norm_num
  eta_pos := by norm_num
  nu_pos := by norm_num
  R0_pos := by norm_num
  invCont_y x y hy := by
    rw [← Real.sqrt_eq_rpow, sampleNonconvexObj_apply, sampleNonconvexObj_apply,
      sampleNonconvexYBar_apply_zero, norm_fin1, PiLp.sub_apply, sampleNonconvexYBar_apply_zero]
    set u := y 0 - (1 / 10 : ℝ) * Real.tanh (x 0)
    have hu_le : |u| ≤ 1 := by simpa [u, sampleNonconvexYBar_apply_zero] using hy 0
    have hu_sq : u ^ 2 ≤ 1 := by nlinarith [sq_abs u, abs_nonneg u]
    have hdiff : (-u ^ 2 / (1 + u ^ 2) + |Real.tanh (x 0)|) -
        (-(0 : ℝ) ^ 2 / (1 + (0 : ℝ) ^ 2) + |Real.tanh (x 0)|) = -(u ^ 2 / (1 + u ^ 2)) := by ring
    simp only [sub_self]
    rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg u) (by positivity))]
    have hsq_le : ((1 / 2 : ℝ) * |u|) ^ 2 ≤ u ^ 2 / (1 + u ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [sq_abs u, sq_nonneg u]
    simpa [Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * |u|)] using Real.sqrt_le_sqrt hsq_le
  farField_y x y hy := by
    rw [mem_linfClosedBall_iff] at hy; push Not at hy
    obtain ⟨k, hk⟩ := hy
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    rw [sampleNonconvexYBar_apply_zero] at hk
    rw [sampleNonconvexObj_apply, sampleNonconvexObj_apply, sampleNonconvexYBar_apply_zero]
    set u := y 0 - (1 / 10 : ℝ) * Real.tanh (x 0)
    have hu_sq : 1 < u ^ 2 := by nlinarith [sq_abs u, hk]
    have hdiff : (-(0 : ℝ) ^ 2 / (1 + (0 : ℝ) ^ 2) + |Real.tanh (x 0)|) -
        (-u ^ 2 / (1 + u ^ 2) + |Real.tanh (x 0)|) = u ^ 2 / (1 + u ^ 2) := by ring
    simp only [sub_self]; rw [hdiff, lt_div_iff₀ (by positivity)]; linarith
  unifMod_y q hq := by
    refine ⟨min 1 q, ⟨lt_min one_pos hq, min_le_left 1 q⟩, fun x y hy ↦ ?_⟩
    rw [sampleNonconvexObj_apply, sampleNonconvexObj_apply, sampleNonconvexYBar_apply_zero]
    set u := y 0 - (1 / 10 : ℝ) * Real.tanh (x 0)
    have hu_le : |u| ≤ min 1 q := by simpa [u, sampleNonconvexYBar_apply_zero] using hy 0
    have hdiff : (-u ^ 2 / (1 + u ^ 2) + |Real.tanh (x 0)|) -
        (-(0 : ℝ) ^ 2 / (1 + (0 : ℝ) ^ 2) + |Real.tanh (x 0)|) = -(u ^ 2 / (1 + u ^ 2)) := by ring
    simp only [sub_self]
    rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg u) (by positivity))]
    calc u ^ 2 / (1 + u ^ 2) ≤ u ^ 2 / 1 :=
          div_le_div_of_nonneg_left (sq_nonneg u) one_pos (by nlinarith [sq_nonneg u])
      _ = |u| * |u| := by rw [div_one, ← sq_abs, sq]
      _ ≤ 1 * q := mul_le_mul (hu_le.trans (min_le_left 1 q)) (hu_le.trans (min_le_right 1 q))
          (abs_nonneg u) zero_le_one
      _ = q := one_mul q
  EInfStar_pos := by norm_num
  etaStar_pos := by norm_num
  invCont_x x hx := by
    rw [← Real.sqrt_eq_rpow, sampleNonconvexObj_apply, sampleNonconvexObj_apply,
      sampleNonconvexYBar_apply_zero, sampleNonconvexYBar_apply_zero, norm_fin1, sub_zero]
    simp only [sub_self, zero_pow two_ne_zero, neg_zero, zero_div, zero_add,
      PiLp.zero_apply, Real.tanh_zero, abs_zero, sub_zero, abs_abs]
    have hx_le : |x 0| ≤ 1 := by simpa using hx 0
    have htan : (1 / 4 : ℝ) * |x 0| ≤ |Real.tanh (x 0)| := abs_tanh_ge_of_abs_le_one hx_le
    have hsq_le : ((1 / 2 : ℝ) * |x 0|) ^ 2 ≤ |Real.tanh (x 0)| := by
      nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
    simpa [Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * |x 0|)] using Real.sqrt_le_sqrt hsq_le
  farField_x x hx := by
    rw [mem_linfClosedBall_iff] at hx; push Not at hx
    obtain ⟨k, hk⟩ := hx
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    simp only [PiLp.zero_apply, sub_zero] at hk
    rw [sampleNonconvexObj_apply, sampleNonconvexObj_apply,
      sampleNonconvexYBar_apply_zero, sampleNonconvexYBar_apply_zero]
    simp only [sub_self, zero_pow two_ne_zero, neg_zero, zero_div, zero_add,
      PiLp.zero_apply, Real.tanh_zero, abs_zero, sub_zero]
    have htanh1 : (1 / 2 : ℝ) < Real.tanh 1 := by
      rw [Real.tanh_eq, lt_div_iff₀ (by positivity)]
      have hmul : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
      have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith [Real.exp_pos 1]
    rcases lt_or_gt_of_ne (show x 0 ≠ 0 by intro h0; rw [h0, abs_zero] at hk; linarith) with
      hneg | hpos
    · have h1 : Real.tanh (x 0) < Real.tanh (-1) :=
        strictMono_real_tanh (by rw [abs_of_neg hneg] at hk; linarith)
      rw [Real.tanh_neg] at h1
      rw [abs_of_neg (by linarith : Real.tanh (x 0) < 0)]; linarith
    · have h1 : Real.tanh 1 < Real.tanh (x 0) :=
        strictMono_real_tanh (by rw [abs_of_pos hpos] at hk; linarith)
      rw [abs_of_pos (by linarith : 0 < Real.tanh (x 0))]; linarith
  unifMod_x q hq := by
    refine ⟨min 1 q, ⟨lt_min one_pos hq, min_le_left 1 q⟩, fun x hx ↦ ?_⟩
    rw [sampleNonconvexObj_apply, sampleNonconvexObj_apply,
      sampleNonconvexYBar_apply_zero, sampleNonconvexYBar_apply_zero]
    simp only [sub_self, zero_pow two_ne_zero, neg_zero, zero_div, zero_add,
      PiLp.zero_apply, Real.tanh_zero, abs_zero, sub_zero, abs_abs]
    have hx_le : |x 0| ≤ min 1 q := by simpa using hx 0
    have htan : |Real.tanh (x 0)| ≤ |x 0| := by
      simpa [Real.tanh_zero] using abs_tanh_sub_le (x 0) 0
    exact htan.trans (hx_le.trans (min_le_right 1 q))

/-- `sampleNonconvexObj` is not convex in `x` (at `y = 0`). -/
theorem not_convexOn_sampleNonconvexObj_left :
    ¬ ConvexOn ℝ Set.univ (fun x ↦ sampleNonconvexObj x 0) := by
  intro hconv
  let x1 : EuclideanSpace ℝ (Fin 1) := 0
  let x2 : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 (0 : Fin 1) (2 : ℝ)
  have hmid := hconv.2 (Set.mem_univ x1) (Set.mem_univ x2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have h0_mid : ((1 / 2 : ℝ) • x1 + (1 / 2 : ℝ) • x2) 0 = 1 := by simp [x1, x2]
  have h0_x1 : x1 0 = 0 := rfl
  have h0_x2 : x2 0 = 2 := by simp [x2]
  simp only [sampleNonconvexObj_apply, PiLp.zero_apply, h0_mid, h0_x1, h0_x2, Real.tanh_zero,
    mul_zero, sub_zero, zero_pow two_ne_zero, neg_zero, zero_div, abs_zero, add_zero, smul_eq_mul,
    zero_add] at hmid
  have ht1 : (3 / 4 : ℝ) < Real.tanh 1 := by
    rw [Real.tanh_eq, lt_div_iff₀ (by positivity)]
    have hmul : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    nlinarith [Real.exp_pos 1]
  have ht2_pos : 0 < Real.tanh 2 := by
    rw [← Real.tanh_zero]; exact strictMono_real_tanh (by norm_num)
  rw [abs_of_pos (by linarith : 0 < Real.tanh 1), abs_of_pos ht2_pos] at hmid
  set a := (1 / 10 : ℝ) * Real.tanh 1
  set b := (1 / 10 : ℝ) * Real.tanh 2
  have ha_sq : a ^ 2 / (1 + a ^ 2) < 1 / 100 := by
    rw [div_lt_iff₀ (by positivity)]
    have ha_le : a < 1 / 10 := by dsimp [a]; linarith [Real.tanh_lt_one 1]
    have ha_pos : 0 < a := by dsimp [a]; linarith
    nlinarith
  have hb_nn : 0 ≤ b ^ 2 / (1 + b ^ 2) := div_nonneg (sq_nonneg b) (by positivity)
  have h1 : -(0 - a) ^ 2 / (1 + (0 - a) ^ 2) = -(a ^ 2 / (1 + a ^ 2)) := by ring
  have h2 : -(0 - b) ^ 2 / (1 + (0 - b) ^ 2) = -(b ^ 2 / (1 + b ^ 2)) := by ring
  rw [h1, h2] at hmid
  linarith [Real.tanh_lt_one 2]

/-- `sampleNonconvexObj` is not concave in `y` (at `x = 0`). -/
theorem not_concaveOn_sampleNonconvexObj_right :
    ¬ ConcaveOn ℝ Set.univ (fun y ↦ sampleNonconvexObj 0 y) := by
  intro hconc
  let y1 : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 (0 : Fin 1) (1 : ℝ)
  let y2 : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 (0 : Fin 1) (3 : ℝ)
  have hmid := hconc.2 (Set.mem_univ y1) (Set.mem_univ y2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have h0_mid : ((1 / 2 : ℝ) • y1 + (1 / 2 : ℝ) • y2) 0 = 2 := by simp [y1, y2]; norm_num
  have h0_y1 : y1 0 = 1 := by simp [y1]
  have h0_y2 : y2 0 = 3 := by simp [y2]
  simp only [sampleNonconvexObj_apply, PiLp.zero_apply, h0_mid, h0_y1, h0_y2, Real.tanh_zero,
    mul_zero, sub_zero, abs_zero, add_zero, smul_eq_mul] at hmid
  norm_num at hmid

/-- `sampleNonconvexObj` is not differentiable in `x` at `0` (with `y = 0`). -/
theorem not_differentiableAt_sampleNonconvexObj_left :
    ¬ DifferentiableAt ℝ (fun x ↦ sampleNonconvexObj x 0) 0 := by
  intro hdiff
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (PiLp.single 2 (0 : Fin 1) (1 : ℝ))
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ sampleNonconvexObj (e t) 0) 0 :=
    (show DifferentiableAt ℝ (fun x ↦ sampleNonconvexObj x 0) (e 0) by
      rwa [map_zero e]).comp 0 e.differentiableAt
  have hfun : (fun t : ℝ ↦ sampleNonconvexObj (e t) 0) =
      fun t : ℝ ↦ -((1 / 10 : ℝ) * Real.tanh t) ^ 2 / (1 + ((1 / 10 : ℝ) * Real.tanh t) ^ 2) +
        |Real.tanh t| := by
    ext t; have het : (e t) 0 = t := by simp [e]
    simp only [sampleNonconvexObj_apply, PiLp.zero_apply, het, zero_sub, neg_sq]
  rw [hfun] at hcomp
  have hsmooth : DifferentiableAt ℝ
      (fun t : ℝ ↦ -((1 / 10 : ℝ) * Real.tanh t) ^ 2 /
        (1 + ((1 / 10 : ℝ) * Real.tanh t) ^ 2)) 0 := by
    have ht : DifferentiableAt ℝ (fun t : ℝ ↦ (1 / 10 : ℝ) * Real.tanh t) 0 :=
      (differentiableAt_const _).mul (hasDerivAt_real_tanh 0).differentiableAt
    exact ((ht.fun_pow 2).neg).div ((differentiableAt_const _).add (ht.fun_pow 2)) (by positivity)
  have habs_diff : DifferentiableAt ℝ (fun t : ℝ ↦ |Real.tanh t|) 0 := by
    have hsub := hcomp.sub hsmooth
    have hEq : (fun t : ℝ ↦ |Real.tanh t|) =
        (fun t : ℝ ↦ -((1 / 10 : ℝ) * Real.tanh t) ^ 2 / (1 + ((1 / 10 : ℝ) * Real.tanh t) ^ 2) +
          |Real.tanh t|) -
        (fun t : ℝ ↦ -((1 / 10 : ℝ) * Real.tanh t) ^ 2 /
          (1 + ((1 / 10 : ℝ) * Real.tanh t) ^ 2)) := by
      ext t; simp
    rwa [hEq]
  have hd0 : HasDerivAt Real.tanh 1 0 := by simpa [Real.cosh_zero] using hasDerivAt_real_tanh 0
  have hsub_pos : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ ht ↦ ne_of_gt ht
  have hsub_neg : Iio (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ ht ↦ ne_of_lt ht
  have hlim_pos : Tendsto (fun t : ℝ ↦ (|Real.tanh t| - |Real.tanh 0|) / t)
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hEq : (fun t : ℝ ↦ (|Real.tanh t| - |Real.tanh 0|) / t) =ᶠ[nhdsWithin 0 (Ioi 0)]
        fun t : ℝ ↦ (Real.tanh t - Real.tanh 0) / t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htp : 0 < Real.tanh t := by rw [← Real.tanh_zero]; exact strictMono_real_tanh ht
      simp [Real.tanh_zero, abs_of_pos htp]
    have hs : Tendsto (fun t : ℝ ↦ (Real.tanh t - Real.tanh 0) / t)
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hd0).mono_left (nhdsWithin_mono 0 hsub_pos)
      simpa [div_eq_inv_mul] using h0
    exact hs.congr' hEq.symm
  have hlim_neg : Tendsto (fun t : ℝ ↦ (|Real.tanh t| - |Real.tanh 0|) / t)
      (nhdsWithin 0 (Iio 0)) (nhds (-1)) := by
    have hEq : (fun t : ℝ ↦ (|Real.tanh t| - |Real.tanh 0|) / t) =ᶠ[nhdsWithin 0 (Iio 0)]
        fun t : ℝ ↦ -((Real.tanh t - Real.tanh 0) / t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htn : Real.tanh t < 0 := by rw [← Real.tanh_zero]; exact strictMono_real_tanh ht
      simp [Real.tanh_zero, abs_of_neg htn, neg_div]
    have hs : Tendsto (fun t : ℝ ↦ -((Real.tanh t - Real.tanh 0) / t))
        (nhdsWithin 0 (Iio 0)) (nhds (-1)) := by
      have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hd0).mono_left (nhdsWithin_mono 0 hsub_neg)
      simpa [div_eq_inv_mul] using h0.neg
    exact hs.congr' hEq.symm
  have hd_pos : Tendsto (fun t : ℝ ↦ (|Real.tanh t| - |Real.tanh 0|) / t)
      (nhdsWithin 0 (Ioi 0)) (nhds (deriv (fun t : ℝ ↦ |Real.tanh t|) 0)) := by
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp habs_diff.hasDerivAt).mono_left
      (nhdsWithin_mono 0 hsub_pos)
    simpa [div_eq_inv_mul] using hs
  have hd_neg : Tendsto (fun t : ℝ ↦ (|Real.tanh t| - |Real.tanh 0|) / t)
      (nhdsWithin 0 (Iio 0)) (nhds (deriv (fun t : ℝ ↦ |Real.tanh t|) 0)) := by
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp habs_diff.hasDerivAt).mono_left
      (nhdsWithin_mono 0 hsub_neg)
    simpa [div_eq_inv_mul] using hs
  linarith [tendsto_nhds_unique hd_pos hlim_pos, tendsto_nhds_unique hd_neg hlim_neg]

end Landscape

/-! ### Finite-Particle Euler--Maruyama Step and Benchmark Problems -/

section DiscreteAndBenchmarks

/-- The empirical measure `ρ^N = (1 / N) ∑_{i=1}^N δ_{X_i}` associated to `N` particles in
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def empiricalMeasure {d N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, Measure.dirac (X i)

lemma empiricalMeasure_def {d N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    empiricalMeasure X = ((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, Measure.dirac (X i) := rfl

@[simp, grind =]
lemma empiricalMeasure_apply {d N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    empiricalMeasure X s = ((N : ℝ≥0∞)⁻¹) * ∑ i : Fin N, Measure.dirac (X i) s := by
  simp [empiricalMeasure]

/-- For `0 < N`, the empirical measure of `N` particles is a probability measure. -/
theorem isProbabilityMeasure_empiricalMeasure {d N : ℕ} (hN : 0 < N)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (empiricalMeasure X) := by
  constructor
  rw [empiricalMeasure_apply]
  have hsum : ∑ i : Fin N, Measure.dirac (X i) Set.univ = (N : ℝ≥0∞) := by simp
  rw [hsum]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)) (ENNReal.natCast_ne_top N)

/-- Anisotropic diagonal diffusion operator `D(v) w = (v_1 w_1, ..., v_d w_d)` as a continuous
linear map on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def anisotropicDiag {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp <|
    (ContinuousLinearMap.pi fun k : Fin d ↦
      (v k) • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))

lemma anisotropicDiag_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    anisotropicDiag v =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k : Fin d ↦
          (v k) • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) := rfl

@[simp, grind =]
lemma anisotropicDiag_apply {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    anisotropicDiag v w k = v k * w k := by
  simp [anisotropicDiag]

/-- One explicit Euler--Maruyama time step for the `2N`-particle anisotropic min-max CBO
system with step size `dt`, drift `λ`, diffusion `σ`, temperatures `α, β`, and Gaussian
increments `(BX, BY)`. -/
@[expose] noncomputable def eulerMaruyamaStep {d N : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam sig dt α β : ℝ)
    (X Y BX BY : Fin N → EuclideanSpace ℝ (Fin d)) :
    (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) :=
  let ρX := empiricalMeasure X
  let ρY := empiricalMeasure Y
  let xCons := outerConsensus E α β ρX ρY
  let X' := fun i : Fin N ↦
    X i - (lam * dt) • (X i - xCons) +
      (sig * Real.sqrt dt) • anisotropicDiag (X i - xCons) (BX i)
  let Y' := fun i : Fin N ↦
    let yCons := innerConsensus E β ρY (X i)
    Y i - (lam * dt) • (Y i - yCons) +
      (sig * Real.sqrt dt) • anisotropicDiag (Y i - yCons) (BY i)
  (X', Y')

lemma eulerMaruyamaStep_def {d N : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam sig dt α β : ℝ)
    (X Y BX BY : Fin N → EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaStep E lam sig dt α β X Y BX BY =
      (fun i : Fin N ↦
        X i - (lam * dt) • (X i - outerConsensus E α β (empiricalMeasure X) (empiricalMeasure Y)) +
          (sig * Real.sqrt dt) •
            anisotropicDiag (X i - outerConsensus E α β (empiricalMeasure X) (empiricalMeasure Y))
              (BX i),
      fun i : Fin N ↦
        Y i - (lam * dt) • (Y i - innerConsensus E β (empiricalMeasure Y) (X i)) +
          (sig * Real.sqrt dt) •
            anisotropicDiag (Y i - innerConsensus E β (empiricalMeasure Y) (X i)) (BY i)) := rfl

/-- Problem A ("Bilinearly-coupled minimax") benchmark objective on `[-4, 4]^2`:
`E(x, y) = f(x) + 10 x y - f(y)` with `f(z) = (z + 1)(z - 1)(z + 3)(z - 3)`. -/
@[expose] def problemAObj (x y : ℝ) : ℝ :=
  (x + 1) * (x - 1) * (x + 3) * (x - 3) + 10 * x * y -
    (y + 1) * (y - 1) * (y + 3) * (y - 3)

lemma problemAObj_def (x y : ℝ) :
    problemAObj x y = (x + 1) * (x - 1) * (x + 3) * (x - 3) + 10 * x * y -
      (y + 1) * (y - 1) * (y + 3) * (y - 3) := rfl

@[simp, grind =]
lemma problemAObj_apply (x y : ℝ) :
    problemAObj x y = (x + 1) * (x - 1) * (x + 3) * (x - 3) + 10 * x * y -
      (y + 1) * (y - 1) * (y + 3) * (y - 3) := rfl

/-- Problem B ("Forsaken") benchmark objective on `[-1.5, 1.5]^2`:
`E(x, y) = x (y - 0.45) + φ(x) - φ(y)` with `φ(z) = z²/4 - z⁴/2 + z⁶/6`. -/
@[expose] noncomputable def problemBObj (x y : ℝ) : ℝ :=
  x * (y - 45 / 100) + (x ^ 2 / 4 - x ^ 4 / 2 + x ^ 6 / 6) -
    (y ^ 2 / 4 - y ^ 4 / 2 + y ^ 6 / 6)

lemma problemBObj_def (x y : ℝ) :
    problemBObj x y = x * (y - 45 / 100) + (x ^ 2 / 4 - x ^ 4 / 2 + x ^ 6 / 6) -
      (y ^ 2 / 4 - y ^ 4 / 2 + y ^ 6 / 6) := rfl

@[simp, grind =]
lemma problemBObj_apply (x y : ℝ) :
    problemBObj x y = x * (y - 45 / 100) + (x ^ 2 / 4 - x ^ 4 / 2 + x ^ 6 / 6) -
      (y ^ 2 / 4 - y ^ 4 / 2 + y ^ 6 / 6) := rfl

/-- Problem C ("Sixth-order polynomial") benchmark objective on `[-2, 2]^2`:
`E(x, y) = (4 x² - (y - 3x + 0.05 x³)² - 0.1 y⁴) exp(-0.01 (x² + y²))`. -/
@[expose] noncomputable def problemCObj (x y : ℝ) : ℝ :=
  (4 * x ^ 2 - (y - 3 * x + (5 / 100 : ℝ) * x ^ 3) ^ 2 - (1 / 10 : ℝ) * y ^ 4) *
    Real.exp (-(1 / 100 : ℝ) * (x ^ 2 + y ^ 2))

lemma problemCObj_def (x y : ℝ) :
    problemCObj x y =
      (4 * x ^ 2 - (y - 3 * x + (5 / 100 : ℝ) * x ^ 3) ^ 2 - (1 / 10 : ℝ) * y ^ 4) *
        Real.exp (-(1 / 100 : ℝ) * (x ^ 2 + y ^ 2)) := rfl

@[simp, grind =]
lemma problemCObj_apply (x y : ℝ) :
    problemCObj x y =
      (4 * x ^ 2 - (y - 3 * x + (5 / 100 : ℝ) * x ^ 3) ^ 2 - (1 / 10 : ℝ) * y ^ 4) *
        Real.exp (-(1 / 100 : ℝ) * (x ^ 2 + y ^ 2)) := rfl

private lemma problemCObj_zero_y_le (y : ℝ) : problemCObj 0 y ≤ 0 := by
  rw [problemCObj_apply]
  refine mul_nonpos_of_nonpos_of_nonneg ?_ (le_of_lt (Real.exp_pos _))
  have h2 : 0 ≤ y ^ 2 := sq_nonneg y
  have h4 : 0 ≤ y ^ 4 := by positivity
  linarith

private lemma problemCObj_zero_y_lt {y : ℝ} (hy : y ≠ 0) : problemCObj 0 y < 0 := by
  rw [problemCObj_apply]
  refine mul_neg_of_neg_of_pos ?_ (Real.exp_pos _)
  have h2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have h4 : 0 ≤ y ^ 4 := by positivity
  linarith

private lemma exists_problemCObj_pos_of_ne_zero {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2)
    (hx0 : x ≠ 0) : ∃ y ∈ Set.Icc (-2 : ℝ) 2, 0 < problemCObj x y := by
  refine ⟨x, hx, ?_⟩
  rw [problemCObj_apply]
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
  have hx2_le : x ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
  have hident :
      4 * x ^ 2 - (x - 3 * x + (5 / 100 : ℝ) * x ^ 3) ^ 2 - (1 / 10 : ℝ) * x ^ 4 =
      x ^ 2 * (x ^ 2 * (1 / 10 - (1 / 400 : ℝ) * x ^ 2)) := by ring
  rw [hident]
  exact mul_pos (mul_pos hx2_pos (mul_pos hx2_pos (by linarith))) (Real.exp_pos _)

/-- The unique global min-max solution of `problemCObj` on `[-2, 2] × [-2, 2]` is `(0, 0)`. -/
theorem isGlobalMinMax_problemCObj_iff (x y : ℝ) :
    IsGlobalMinMax problemCObj (Set.Icc (-2 : ℝ) 2) (Set.Icc (-2 : ℝ) 2) x y ↔
      x = 0 ∧ y = 0 := by
  constructor
  · rintro ⟨hx, hy, hmax, hle⟩
    have hupper0 : upperEnvelope problemCObj (Set.Icc (-2 : ℝ) 2) 0 = ((0 : ℝ) : EReal) := by
      have hmax0 : IsMaxOn (problemCObj 0) (Set.Icc (-2 : ℝ) 2) 0 := by
        intro y' _
        have h00 : problemCObj 0 0 = 0 := by norm_num [problemCObj_apply]
        rw [h00]; exact problemCObj_zero_y_le y'
      have h := upperEnvelope_eq_coe_of_isMaxOn (by norm_num : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2) hmax0
      simpa [problemCObj_apply] using h
    have hExy_le : problemCObj x y ≤ 0 := by
      have h0 := hle 0 (by norm_num : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2)
      rw [hupper0] at h0
      exact EReal.coe_le_coe_iff.mp h0
    have hx0 : x = 0 := by
      by_contra hne
      obtain ⟨y', hy', hpos⟩ := exists_problemCObj_pos_of_ne_zero hx hne
      linarith [isMaxOn_iff.mp hmax y' hy']
    subst hx0
    have hy0 : y = 0 := by
      by_contra hne
      have hge : problemCObj 0 0 ≤ problemCObj 0 y := isMaxOn_iff.mp hmax 0 (by norm_num)
      have h00 : problemCObj 0 0 = 0 := by norm_num [problemCObj_apply]
      linarith [problemCObj_zero_y_lt hne]
    exact ⟨rfl, hy0⟩
  · rintro ⟨rfl, rfl⟩
    have h00 : problemCObj 0 0 = 0 := by norm_num [problemCObj_apply]
    refine ⟨by norm_num, by norm_num, fun y' _ ↦ by rw [h00]; exact problemCObj_zero_y_le y',
      fun x' hx' ↦ ?_⟩
    rw [h00, upperEnvelope_apply]
    by_cases hx0 : x' = 0
    · subst hx0
      exact (le_of_eq (by rw [h00])).trans
        (le_iSup₂ (f := fun y' (_ : y' ∈ Set.Icc (-2 : ℝ) 2) ↦ (problemCObj 0 y' : EReal))
          0 (by norm_num))
    · obtain ⟨y', hy', hpos⟩ := exists_problemCObj_pos_of_ne_zero hx' hx0
      exact (EReal.coe_le_coe_iff.mpr (le_of_lt hpos)).trans
        (le_iSup₂ (f := fun y'' (_ : y'' ∈ Set.Icc (-2 : ℝ) 2) ↦ (problemCObj x' y'' : EReal))
          y' hy')

/-- `(0, 0)` is a global min-max solution of `problemCObj` on `[-2, 2] × [-2, 2]`. -/
theorem isGlobalMinMax_problemCObj_zero :
    IsGlobalMinMax problemCObj (Set.Icc (-2 : ℝ) 2) (Set.Icc (-2 : ℝ) 2) 0 0 :=
  (isGlobalMinMax_problemCObj_iff 0 0).mpr ⟨rfl, rfl⟩

end DiscreteAndBenchmarks

end Papers.arxiv_2407_17373
