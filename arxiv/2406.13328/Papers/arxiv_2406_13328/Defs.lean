module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prachi Prajna Dash, Jugal Kishore Prajapat,
   Naveen Kumari, "Radii for sections of functions convex in one direction", arXiv:2406.13328,
   https://arxiv.org/abs/2406.13328. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Definitions, Function Classes, Sections, and Tail Remainders

Foundational definitions for the paper *"Radii for sections of functions convex in one
direction"* (`arXiv:2406.13328`):

- Analytic convexity, starlikeness, and close-to-convexity of order $\beta \in [0, 1)$ on open
  disks `Metric.ball (0 : ℂ) r` (`IsConvexOfOrderOn`, `IsStarlikeOfOrderOn`,
  `IsCloseToConvexOfOrderOn`), together with closed-disk starlikeness on
  `Metric.closedBall (0 : ℂ) r` (`IsStarlikeOnClosed`).
- The class $\mathcal{G}(\alpha)$ of locally univalent normalized analytic functions on
  `Metric.ball (0 : ℂ) 1` satisfying $\Re(1 + z f''(z)/f'(z)) < 1 + \alpha/2$, and
  $\mathcal{G} = \mathcal{G}(1)$ (`InClassGAlpha`, `InClassG`), with non-vacuity and extremal
  witnesses (`inClassGAlpha_id`, `inClassGAlpha_extremalTwo`).
- The $n$-th section (Taylor partial sum) `sectionPoly n f` and tail remainder
  `tailRemainder n f`, together with their power-series and derivative formulas
  (`hasSum_tailRemainder`, `deriv_tailRemainder`, `deriv_deriv_tailRemainder`).

## Main declarations

- `Papers.arxiv_2406_13328.IsConvexOfOrderOn`, `Papers.arxiv_2406_13328.IsConvexOn`
- `Papers.arxiv_2406_13328.IsStarlikeOfOrderOn`, `Papers.arxiv_2406_13328.IsStarlikeOn`,
  `Papers.arxiv_2406_13328.IsStarlikeOnClosed`
- `Papers.arxiv_2406_13328.IsCloseToConvexOfOrderOn`,
  `Papers.arxiv_2406_13328.IsCloseToConvexOn`
- `Papers.arxiv_2406_13328.InClassGAlpha`, `Papers.arxiv_2406_13328.InClassG`
- `Papers.arxiv_2406_13328.sectionPoly`, `Papers.arxiv_2406_13328.tailRemainder`,
  `Papers.arxiv_2406_13328.hasSum_tailRemainder`

## Source correspondence

In `maing.tex`:
- Section 1 (`\eqref{taylor}`, `\eqref{geq}`, `\eqref{partial_sum}`, `\eqref{geqa}`):
  `IsConvexOfOrderOn`, `IsStarlikeOfOrderOn`, `IsCloseToConvexOfOrderOn`, `InClassGAlpha`,
  `InClassG`, `sectionPoly`.
- Section 2 (`\label{lemma2.1}`, `\eqref{2.4}`): `inClassGAlpha_extremalTwo`, `tailRemainder`,
  `hasSum_tailRemainder`.
- Section 3.2: `IsStarlikeOnClosed`, `isStarlikeOnClosed_of_ne_zero`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2406_13328

/-! ### 1. Convexity, starlikeness, and close-to-convexity of order $\beta$ on disks -/

section DiskClasses

/-- A function `f : ℂ → ℂ` is analytic, normalized (`f 0 = 0`, `deriv f 0 = 1`), and convex of
order `β` on `Metric.ball (0 : ℂ) r` (`0 < r`) if `deriv f z ≠ 0` and
`β < (1 + z * deriv (deriv f) z / deriv f z).re` for all `z ∈ Metric.ball 0 r`. -/
def IsConvexOfOrderOn (f : ℂ → ℂ) (β r : ℝ) : Prop :=
  0 < r ∧ DifferentiableOn ℂ f (Metric.ball 0 r) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
    (∀ z ∈ Metric.ball (0 : ℂ) r, deriv f z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) r, β < (1 + z * deriv (deriv f) z / deriv f z).re

@[simp, grind =]
theorem isConvexOfOrderOn_iff {f : ℂ → ℂ} {β r : ℝ} :
    IsConvexOfOrderOn f β r ↔
      0 < r ∧ DifferentiableOn ℂ f (Metric.ball 0 r) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, deriv f z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, β < (1 + z * deriv (deriv f) z / deriv f z).re := by
  rfl

/-- A function `f : ℂ → ℂ` is convex on `Metric.ball (0 : ℂ) r` (`β = 0`). -/
abbrev IsConvexOn (f : ℂ → ℂ) (r : ℝ) : Prop := IsConvexOfOrderOn f 0 r

/-- On the open unit disk `Metric.ball (0 : ℂ) 1`, `IsConvexOfOrderOn f β 1` agrees with
`Complex.IsConvexOfOrder β f`. -/
theorem isConvexOfOrderOn_one_iff {f : ℂ → ℂ} {β : ℝ} :
    IsConvexOfOrderOn f β 1 ↔ Complex.IsConvexOfOrder β f := by
  simp [isConvexOfOrderOn_iff, Complex.isConvexOfOrder_iff,
    Complex.isNormalizedAnalytic_iff, and_assoc]

/-- On the open unit disk `Metric.ball (0 : ℂ) 1`, `IsConvexOn f 1` agrees with
`Complex.IsConvexAnalytic f`. -/
theorem isConvexOn_one_iff_isConvexAnalytic {f : ℂ → ℂ} :
    IsConvexOn f 1 ↔ Complex.IsConvexAnalytic f := by
  simpa [IsConvexOn, Complex.isConvexOfOrder_zero_iff_isConvexAnalytic] using
    (isConvexOfOrderOn_one_iff (f := f) (β := 0))

/-- The identity map is convex on `Metric.ball (0 : ℂ) r` for every `0 < r`. -/
theorem isConvexOn_id (r : ℝ) (hr : 0 < r) : IsConvexOn id r := by
  have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  refine ⟨hr, differentiableOn_id, rfl, deriv_id 0, fun _ _ ↦ by rw [hd]; exact one_ne_zero, ?_⟩
  intro z _
  rw [hd, deriv_const]
  simp

/-- A function `f : ℂ → ℂ` is analytic, normalized (`f 0 = 0`, `deriv f 0 = 1`), and starlike of
order `β` on `Metric.ball (0 : ℂ) r` (`0 < r`) if `dslope f 0 z ≠ 0` and
`β < (Complex.logDerivNormalized f z).re` for all `z ∈ Metric.ball 0 r` (away from `0`,
`Complex.logDerivNormalized f z = z * deriv f z / f z`). -/
def IsStarlikeOfOrderOn (f : ℂ → ℂ) (β r : ℝ) : Prop :=
  0 < r ∧ DifferentiableOn ℂ f (Metric.ball 0 r) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
    (∀ z ∈ Metric.ball (0 : ℂ) r, dslope f 0 z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) r, β < (Complex.logDerivNormalized f z).re

@[simp, grind =]
theorem isStarlikeOfOrderOn_iff {f : ℂ → ℂ} {β r : ℝ} :
    IsStarlikeOfOrderOn f β r ↔
      0 < r ∧ DifferentiableOn ℂ f (Metric.ball 0 r) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, dslope f 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, β < (Complex.logDerivNormalized f z).re := by
  rfl

/-- A function `f : ℂ → ℂ` is starlike on `Metric.ball (0 : ℂ) r` (`β = 0`). -/
abbrev IsStarlikeOn (f : ℂ → ℂ) (r : ℝ) : Prop := IsStarlikeOfOrderOn f 0 r

/-- On the open unit disk `Metric.ball (0 : ℂ) 1`, `IsStarlikeOfOrderOn f β 1` agrees with
`Complex.IsStarlikeOfOrder β f`. -/
theorem isStarlikeOfOrderOn_one_iff {f : ℂ → ℂ} {β : ℝ} :
    IsStarlikeOfOrderOn f β 1 ↔ Complex.IsStarlikeOfOrder β f := by
  simp [isStarlikeOfOrderOn_iff, Complex.isStarlikeOfOrder_iff, and_assoc]

/-- Criterion for `IsStarlikeOfOrderOn f β r` from `0 < r`, nonvanishing away from `0`, and the
radial logarithmic derivative inequality `β < (z * deriv f z / f z).re` for `z ≠ 0`. -/
theorem isStarlikeOfOrderOn_of_ne_zero {f : ℂ → ℂ} {β r : ℝ} (hr : 0 < r) (hβ : β < 1)
    (hdiff : DifferentiableOn ℂ f (Metric.ball 0 r)) (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 1)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → f z ≠ 0)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → β < (z * deriv f z / f z).re) :
    IsStarlikeOfOrderOn f β r := by
  refine ⟨hr, hdiff, hf0, hdf0, ?_, ?_⟩
  · intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [dslope_same, hdf0]
      exact one_ne_zero
    · rw [dslope_of_ne _ hz0, slope_def_field, hf0, sub_zero, sub_zero]
      exact div_ne_zero (hne z hz hz0) hz0
  · intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simpa using hβ
    · have hda : DifferentiableAt ℂ f z := hdiff.differentiableAt (isOpen_ball.mem_nhds hz)
      rw [Complex.logDerivNormalized_eq_mul_deriv_div hda hf0 hz0 (hne z hz hz0)]
      exact hre z hz hz0

/-- A function `f : ℂ → ℂ` is analytic on an open neighborhood of `Metric.closedBall (0 : ℂ) r`
(`0 < r`), normalized (`f 0 = 0`, `deriv f 0 = 1`), and starlike on the closed disk
`Metric.closedBall (0 : ℂ) r` if `dslope f 0 z ≠ 0` and
`0 < (Complex.logDerivNormalized f z).re` for all `z ∈ Metric.closedBall 0 r`. -/
def IsStarlikeOnClosed (f : ℂ → ℂ) (r : ℝ) : Prop :=
  0 < r ∧ (∃ R > r, DifferentiableOn ℂ f (Metric.ball 0 R)) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
    (∀ z ∈ Metric.closedBall (0 : ℂ) r, dslope f 0 z ≠ 0) ∧
    ∀ z ∈ Metric.closedBall (0 : ℂ) r, 0 < (Complex.logDerivNormalized f z).re

@[simp, grind =]
theorem isStarlikeOnClosed_iff {f : ℂ → ℂ} {r : ℝ} :
    IsStarlikeOnClosed f r ↔
      0 < r ∧ (∃ R > r, DifferentiableOn ℂ f (Metric.ball 0 R)) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) r, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.closedBall (0 : ℂ) r, 0 < (Complex.logDerivNormalized f z).re := by
  rfl

/-- Starlikeness on `Metric.closedBall (0 : ℂ) r` implies starlikeness on `Metric.ball 0 r`. -/
theorem IsStarlikeOnClosed.isStarlikeOn {f : ℂ → ℂ} {r : ℝ} (h : IsStarlikeOnClosed f r) :
    IsStarlikeOn f r := by
  rcases h with ⟨hr, ⟨R, hRr, hdiff⟩, hf0, hdf0, hdslope, hre⟩
  exact ⟨hr, hdiff.mono (Metric.ball_subset_ball hRr.le), hf0, hdf0,
    fun z hz ↦ hdslope z (Metric.ball_subset_closedBall hz),
    fun z hz ↦ hre z (Metric.ball_subset_closedBall hz)⟩

/-- Criterion for `IsStarlikeOnClosed f r` from `0 < r`, analyticity on a larger open disk
`Metric.ball (0 : ℂ) R` (`r < R`), nonvanishing away from `0` on `Metric.closedBall 0 r`, and the
radial logarithmic derivative inequality `0 < (z * deriv f z / f z).re` for `z ≠ 0` in
`Metric.closedBall 0 r`. -/
theorem isStarlikeOnClosed_of_ne_zero {f : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hdiff : DifferentiableOn ℂ f (Metric.ball 0 R)) (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 1)
    (hne : ∀ z ∈ Metric.closedBall (0 : ℂ) r, z ≠ 0 → f z ≠ 0)
    (hre : ∀ z ∈ Metric.closedBall (0 : ℂ) r, z ≠ 0 → 0 < (z * deriv f z / f z).re) :
    IsStarlikeOnClosed f r := by
  refine ⟨hr, ⟨R, hrR, hdiff⟩, hf0, hdf0, ?_, ?_⟩
  · intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [dslope_same, hdf0]
      exact one_ne_zero
    · rw [dslope_of_ne _ hz0, slope_def_field, hf0, sub_zero, sub_zero]
      exact div_ne_zero (hne z hz hz0) hz0
  · intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · have hzR : z ∈ Metric.ball (0 : ℂ) R := (Metric.closedBall_subset_ball hrR) hz
      have hda : DifferentiableAt ℂ f z := hdiff.differentiableAt (isOpen_ball.mem_nhds hzR)
      rw [Complex.logDerivNormalized_eq_mul_deriv_div hda hf0 hz0 (hne z hz hz0)]
      exact hre z hz hz0

/-- The identity map is starlike on `Metric.closedBall (0 : ℂ) r` for every `0 < r`. -/
theorem isStarlikeOnClosed_id (r : ℝ) (hr : 0 < r) : IsStarlikeOnClosed id r := by
  refine isStarlikeOnClosed_of_ne_zero hr (lt_add_one r) differentiableOn_id rfl (deriv_id 0)
    (fun _ _ hz ↦ hz) fun z _ hz ↦ ?_
  simp [deriv_id, hz]

/-- A function `f : ℂ → ℂ` is analytic, normalized (`f 0 = 0`, `deriv f 0 = 1`), and
close-to-convex of order `β` on `Metric.ball (0 : ℂ) r` (`0 < r`) if there exist a convex
function `ψ` on `Metric.ball 0 r` and an angle `θ : ℝ` such that
`β < (Complex.exp (Complex.I * θ) * deriv f z / deriv ψ z).re` for all `z ∈ Metric.ball 0 r`. -/
def IsCloseToConvexOfOrderOn (f : ℂ → ℂ) (β r : ℝ) : Prop :=
  0 < r ∧ DifferentiableOn ℂ f (Metric.ball 0 r) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
    ∃ (ψ : ℂ → ℂ) (θ : ℝ), IsConvexOn ψ r ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, β < (Complex.exp (Complex.I * θ) * deriv f z / deriv ψ z).re

@[simp, grind =]
theorem isCloseToConvexOfOrderOn_iff {f : ℂ → ℂ} {β r : ℝ} :
    IsCloseToConvexOfOrderOn f β r ↔
      0 < r ∧ DifferentiableOn ℂ f (Metric.ball 0 r) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
      ∃ (ψ : ℂ → ℂ) (θ : ℝ), IsConvexOn ψ r ∧
        ∀ z ∈ Metric.ball (0 : ℂ) r,
          β < (Complex.exp (Complex.I * θ) * deriv f z / deriv ψ z).re := by rfl

/-- A function `f : ℂ → ℂ` is close-to-convex on `Metric.ball (0 : ℂ) r` (`β = 0`). -/
abbrev IsCloseToConvexOn (f : ℂ → ℂ) (r : ℝ) : Prop := IsCloseToConvexOfOrderOn f 0 r

/-- Every function in `Complex.IsCloseToConvex` satisfies `IsCloseToConvexOn f 1`
(witnessed by `θ = 0` and the same convex function `g`). -/
theorem isCloseToConvexOn_of_complex {f : ℂ → ℂ} (hf : Complex.IsCloseToConvex f) :
    IsCloseToConvexOn f 1 := by
  rcases Complex.isCloseToConvex_iff.mp hf with ⟨hfA, g, hg, hre⟩
  refine ⟨one_pos, hfA.differentiableOn, hfA.map_zero, hfA.deriv_zero,
    g, 0, isConvexOn_one_iff_isConvexAnalytic.mpr hg, fun z hz ↦ ?_⟩
  simpa using hre z hz

/-- Noshiro–Warschawski criterion for `Complex.IsCloseToConvex`: if `f` is analytic and
normalized on `Metric.ball (0 : ℂ) 1` with `0 < (deriv f z).re` for all `z ∈ Metric.ball 0 1`,
then `Complex.IsCloseToConvex f`. -/
theorem isCloseToConvex_of_re_deriv_pos {f : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 1)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (deriv f z).re) : Complex.IsCloseToConvex f :=
  (Complex.isNoshiroWarschawski_iff_deriv_re_pos.mpr
    ⟨Complex.isNormalizedAnalytic_iff.mpr ⟨hdiff, hf0, hdf0⟩, hre⟩).isCloseToConvex

/-- Noshiro–Warschawski sufficient condition: if `0 < r`, `f` is analytic and normalized on
`Metric.ball (0 : ℂ) r`, and `β < (deriv f z).re` for all `z ∈ Metric.ball 0 r`, then `f`
is close-to-convex of order `β` on `Metric.ball 0 r` (witnessed by `ψ = id` and `θ = 0`). -/
theorem isCloseToConvexOfOrderOn_of_re_deriv_gt {f : ℂ → ℂ} {β r : ℝ} (hr : 0 < r)
    (hdiff : DifferentiableOn ℂ f (Metric.ball 0 r)) (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 1)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) r, β < (deriv f z).re) :
    IsCloseToConvexOfOrderOn f β r := by
  refine ⟨hr, hdiff, hf0, hdf0, id, 0, isConvexOn_id r hr, fun z hz ↦ ?_⟩
  have hd : deriv (id : ℂ → ℂ) z = 1 := deriv_id z
  simpa [hd] using hre z hz

end DiskClasses

/-! ### 2. The class $\mathcal{G}(\alpha)$ and $\mathcal{G} = \mathcal{G}(1)$ -/

section ClassGAlpha

/-- The class $\mathcal{G}(\alpha)$ of locally univalent normalized analytic functions
`f ∈ Complex.IsNormalizedAnalytic` on `Metric.ball (0 : ℂ) 1` satisfying
`(1 + z * deriv (deriv f) z / deriv f z).re < 1 + α / 2` for all `z ∈ Metric.ball 0 1`. -/
def InClassGAlpha (α : ℝ) (f : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z * deriv (deriv f) z / deriv f z).re < 1 + α / 2

@[simp, grind =]
theorem inClassGAlpha_iff {α : ℝ} {f : ℂ → ℂ} :
    InClassGAlpha α f ↔
      Complex.IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z * deriv (deriv f) z / deriv f z).re < 1 + α / 2 := by
  rfl

/-- The class $\mathcal{G} := \mathcal{G}(1)$ of functions convex in one direction. -/
abbrev InClassG (f : ℂ → ℂ) : Prop := InClassGAlpha 1 f

/-- Every function in `InClassGAlpha α` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem InClassGAlpha.isNormalizedAnalytic {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f) :
    Complex.IsNormalizedAnalytic f := hf.1

/-- Every function in `InClassGAlpha α` has nonvanishing derivative on `Metric.ball (0 : ℂ) 1`. -/
theorem InClassGAlpha.deriv_ne_zero {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 := hf.2.1 z hz

/-- Every function in `InClassGAlpha α` satisfies
`(1 + z * deriv (deriv f) z / deriv f z).re < 1 + α / 2` on `Metric.ball (0 : ℂ) 1`. -/
theorem InClassGAlpha.re_one_add_mul_deriv_div_lt {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + z * deriv (deriv f) z / deriv f z).re < 1 + α / 2 := hf.2.2 z hz

/-- Every function in `InClassGAlpha α` forces `0 < α` (by evaluating at `z = 0`). -/
theorem InClassGAlpha.alpha_pos {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f) : 0 < α := by
  have h0 := hf.re_one_add_mul_deriv_div_lt (mem_ball_self one_pos)
  simp only [zero_mul, zero_div, add_zero, Complex.one_re] at h0
  linarith

/-- Monotonicity of $\mathcal{G}(\alpha)$ in the parameter $\alpha$: if `α₁ ≤ α₂`, then
`InClassGAlpha α₁ f → InClassGAlpha α₂ f`. -/
theorem InClassGAlpha.mono {α₁ α₂ : ℝ} {f : ℂ → ℂ} (hα : α₁ ≤ α₂) (hf : InClassGAlpha α₁ f) :
    InClassGAlpha α₂ f :=
  ⟨hf.1, hf.2.1, fun z hz ↦ (hf.2.2 z hz).trans_le (by linarith)⟩

/-- Positive non-vacuity witness: the identity function belongs to `InClassGAlpha α` for every
`0 < α`. -/
theorem inClassGAlpha_id {α : ℝ} (hα : 0 < α) : InClassGAlpha α id := by
  have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  refine ⟨Complex.isNormalizedAnalytic_id, fun _ _ ↦ by rw [hd]; exact one_ne_zero, ?_⟩
  intro z _
  rw [hd, deriv_const]
  simp only [mul_zero, zero_div, add_zero, Complex.one_re]
  linarith

/-- Negative non-tautology witness: for `α ≤ 0`, the identity function does not belong to
`InClassGAlpha α`. -/
theorem not_inClassGAlpha_id_of_nonpos {α : ℝ} (hα : α ≤ 0) : ¬ InClassGAlpha α id := by
  intro hf
  have h0 := hf.re_one_add_mul_deriv_div_lt (mem_ball_self one_pos)
  simp only [zero_mul, zero_div, add_zero, Complex.one_re] at h0
  linarith

/-- The extremal function $f_{2,\alpha}(z) = (1 - (1 - z)^{1 + \alpha}) / (1 + \alpha)$ with
derivative $(1 - z)^\alpha$, achieving equality in the coefficient bound $|a_2| = \alpha / 2$. -/
noncomputable def extremalTwo (α : ℝ) (z : ℂ) : ℂ :=
  (1 - (1 - z) ^ (1 + (α : ℂ))) / (1 + (α : ℂ))

theorem extremalTwo_def (α : ℝ) :
    extremalTwo α = fun z ↦ (1 - (1 - z) ^ (1 + (α : ℂ))) / (1 + (α : ℂ)) := by rfl

@[simp, grind =]
theorem extremalTwo_apply (α : ℝ) (z : ℂ) :
    extremalTwo α z = (1 - (1 - z) ^ (1 + (α : ℂ))) / (1 + (α : ℂ)) := by rfl

/-- First derivative of `extremalTwo α` on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_extremalTwo {α : ℝ} (hα : α ≠ -1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (extremalTwo α) z = (1 - z) ^ (α : ℂ) := by
  have hslit : 1 - z ∈ Complex.slitPlane :=
    Complex.one_sub_mem_slitPlane_iff.mpr (Complex.ball_zero_one_subset_slitPlaneOne hz)
  have h1α : (1 : ℂ) + (α : ℂ) ≠ 0 := by
    intro h
    have hre : ((1 : ℂ) + (α : ℂ)).re = (0 : ℂ).re := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
    exact hα (by linarith)
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
  have hpow : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ ((1 : ℂ) + α))
      (((1 : ℂ) + α) * (1 - z) ^ ((1 : ℂ) + α - 1) * (-1)) z :=
    hsub.cpow_const hslit
  have hd : HasDerivAt (extremalTwo α) ((1 - z) ^ (α : ℂ)) z := by
    refine ((hpow.const_sub (1 : ℂ)).div_const ((1 : ℂ) + α)).congr_deriv ?_
    have hexp : (1 : ℂ) + α - 1 = α := by ring
    rw [hexp]
    field_simp [h1α]
  exact hd.deriv

/-- Second derivative of `extremalTwo α` on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_deriv_extremalTwo {α : ℝ} (hα : α ≠ -1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (deriv (extremalTwo α)) z = -(α : ℂ) * (1 - z) ^ ((α : ℂ) - 1) := by
  have hev : deriv (extremalTwo α) =ᶠ[𝓝 z] fun w ↦ (1 - w) ^ (α : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact deriv_extremalTwo hα hw
  rw [hev.deriv_eq]
  have hslit : 1 - z ∈ Complex.slitPlane :=
    Complex.one_sub_mem_slitPlane_iff.mpr (Complex.ball_zero_one_subset_slitPlaneOne hz)
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
  exact ((hsub.cpow_const hslit).congr_deriv (by ring)).deriv

/-- The extremal function `extremalTwo α` belongs to `InClassGAlpha α` for every `0 < α`. -/
theorem inClassGAlpha_extremalTwo {α : ℝ} (hα : 0 < α) : InClassGAlpha α (extremalTwo α) := by
  have hα1 : α ≠ -1 := by linarith
  have hdiff : DifferentiableOn ℂ (extremalTwo α) (Metric.ball 0 1) := by
    intro z hz
    have hslit : 1 - z ∈ Complex.slitPlane :=
      Complex.one_sub_mem_slitPlane_iff.mpr (Complex.ball_zero_one_subset_slitPlaneOne hz)
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
    exact (((hsub.cpow_const hslit).const_sub (1 : ℂ)).div_const
      ((1 : ℂ) + α)).differentiableAt.differentiableWithinAt
  have h0 : extremalTwo α 0 = 0 := by simp [extremalTwo_apply]
  have hd0 : deriv (extremalTwo α) 0 = 1 := by
    rw [deriv_extremalTwo hα1 (mem_ball_self one_pos)]
    simp
  have hnorm : Complex.IsNormalizedAnalytic (extremalTwo α) :=
    Complex.isNormalizedAnalytic_iff.mpr ⟨hdiff, h0, hd0⟩
  refine ⟨hnorm, ?_, ?_⟩
  · intro z hz
    rw [deriv_extremalTwo hα1 hz]
    have h1z : 1 - z ≠ 0 := by
      rw [sub_ne_zero]
      rintro rfl
      simp at hz
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl h1z)
  · intro z hz
    rw [deriv_extremalTwo hα1 hz, deriv_deriv_extremalTwo hα1 hz]
    have h1z : 1 - z ≠ 0 := by
      rw [sub_ne_zero]
      rintro rfl
      simp at hz
    have hpow_ne : (1 - z) ^ (α : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h1z)
    have hpow_split : (1 - z) ^ ((α : ℂ) - 1) = (1 - z) ^ (α : ℂ) * (1 - z)⁻¹ := by
      rw [sub_eq_add_neg (α : ℂ) 1, Complex.cpow_add _ _ h1z, Complex.cpow_neg_one]
    have hrat : (1 : ℂ) + z * (-(α : ℂ) * (1 - z) ^ ((α : ℂ) - 1)) / (1 - z) ^ (α : ℂ) =
        1 - (α : ℂ) * (z / (1 - z)) := by
      rw [hpow_split]
      field_simp [hpow_ne, h1z]
      ring
    rw [hrat]
    have hre_div : -(1 / 2 : ℝ) < (z / (1 - z)).re := by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hhalf : (1 / 2 : ℝ) < (1 / (1 - z)).re := by
        have h3 : (1 / 2 : ℝ) < ((1 - z)⁻¹).re := by
          rw [Complex.inv_re, lt_div_iff₀ (Complex.normSq_pos.mpr h1z)]
          have hnsq_z : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
          have hz_sq : ‖z‖ ^ 2 < 1 := by
            nlinarith [norm_nonneg z]
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
            Complex.one_im, zero_sub]
          nlinarith
        simpa [one_div] using h3
      have hdecomp : z / (1 - z) = 1 / (1 - z) - 1 := by
        field_simp [h1z]
        ring
      rw [hdecomp]
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith

end ClassGAlpha

/-! ### 3. Sections $s_n(z; f)$ and tail remainders $\sigma_n(z; f)$ -/

section SectionsAndTails

/-- The $n$-th section (partial sum) $s_n(z; f) = \sum_{k=1}^n a_k z^k$ of `f` around `0`, where
$a_k = \mathrm{Complex.taylorCoeffZero}\ f\ k = f^{(k)}(0) / k!$. -/
noncomputable def sectionPoly (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, Complex.taylorCoeffZero f k * z ^ k

theorem sectionPoly_def (n : ℕ) (f : ℂ → ℂ) :
    sectionPoly n f = fun z ↦ ∑ k ∈ Finset.Icc 1 n, Complex.taylorCoeffZero f k * z ^ k := by rfl

theorem sectionPoly_apply (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    sectionPoly n f z = ∑ k ∈ Finset.Icc 1 n, Complex.taylorCoeffZero f k * z ^ k := by rfl

/-- Every section `sectionPoly n f` vanishes at `0`. -/
@[simp]
theorem sectionPoly_zero (n : ℕ) (f : ℂ → ℂ) : sectionPoly n f 0 = 0 := by
  simp only [sectionPoly_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by
    have := (Finset.mem_Icc.mp hk).1
    omega
  simp [zero_pow hk0]

/-- Every section `sectionPoly n f` is entire (`Differentiable ℂ`). -/
theorem differentiable_sectionPoly (n : ℕ) (f : ℂ → ℂ) : Differentiable ℂ (sectionPoly n f) := by
  intro z
  unfold sectionPoly
  fun_prop

/-- First derivative of `sectionPoly n f`. -/
theorem hasDerivAt_sectionPoly (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    HasDerivAt (sectionPoly n f)
      (∑ k ∈ Finset.Icc 1 n, (k : ℂ) * Complex.taylorCoeffZero f k * z ^ (k - 1)) z := by
  have hfn : sectionPoly n f =
      fun w ↦ ∑ k ∈ Finset.Icc 1 n, Complex.taylorCoeffZero f k * w ^ k := rfl
  rw [hfn]
  exact HasDerivAt.fun_sum (u := Finset.Icc 1 n)
    (A := fun k w ↦ Complex.taylorCoeffZero f k * w ^ k)
    (A' := fun k ↦ (k : ℂ) * Complex.taylorCoeffZero f k * z ^ (k - 1))
    fun k _ ↦ ((hasDerivAt_pow k z).const_mul (Complex.taylorCoeffZero f k)).congr_deriv (by ring)

/-- Evaluation of `deriv (sectionPoly n f) z`. -/
theorem deriv_sectionPoly (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    deriv (sectionPoly n f) z =
      ∑ k ∈ Finset.Icc 1 n, (k : ℂ) * Complex.taylorCoeffZero f k * z ^ (k - 1) :=
  (hasDerivAt_sectionPoly n f z).deriv

/-- For `1 ≤ n` and `deriv f 0 = 1`, `deriv (sectionPoly n f) 0 = 1`. -/
theorem deriv_sectionPoly_zero {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ} (hdf0 : deriv f 0 = 1) :
    deriv (sectionPoly n f) 0 = 1 := by
  rw [deriv_sectionPoly, Finset.sum_eq_single 1]
  · simp [Complex.taylorCoeffZero_one, hdf0]
  · intro k hk hk1
    have hk2 : 2 ≤ k := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    have hksub : k - 1 ≠ 0 := by omega
    simp [zero_pow hksub]
  · intro h1
    exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) h1

/-- Second derivative of `sectionPoly n f`. -/
theorem hasDerivAt_deriv_sectionPoly (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    HasDerivAt (deriv (sectionPoly n f))
      (∑ k ∈ Finset.Icc 2 n,
        (k : ℂ) * ((k : ℂ) - 1) * Complex.taylorCoeffZero f k * z ^ (k - 2)) z := by
  have heq : deriv (sectionPoly n f) = fun w ↦
      ∑ k ∈ Finset.Icc 1 n, (k : ℂ) * Complex.taylorCoeffZero f k * w ^ (k - 1) :=
    funext (deriv_sectionPoly n f)
  rw [heq]
  have hsum := HasDerivAt.fun_sum (u := Finset.Icc 1 n)
    (A := fun k w ↦ (k : ℂ) * Complex.taylorCoeffZero f k * w ^ (k - 1))
    (A' := fun k ↦ if 2 ≤ k then
      (k : ℂ) * ((k : ℂ) - 1) * Complex.taylorCoeffZero f k * z ^ (k - 2) else 0)
    fun k _ ↦ by
      by_cases hk2 : 2 ≤ k
      · simp only [hk2, ↓reduceIte]
        have h1 : 1 ≤ k := by omega
        have hcast : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
          simpa using (Nat.cast_sub h1 : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - (1 : ℕ))
        have hsub2 : k - 1 - 1 = k - 2 := by omega
        refine ((hasDerivAt_pow (k - 1) z).const_mul
          ((k : ℂ) * Complex.taylorCoeffZero f k)).congr_deriv ?_
        rw [hcast, hsub2]
        ring
      · simp only [hk2, ↓reduceIte]
        have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl <;> simp [hasDerivAt_const]
  refine hsum.congr_deriv ?_
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

/-- Evaluation of `deriv (deriv (sectionPoly n f)) z`. -/
theorem deriv_deriv_sectionPoly (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    deriv (deriv (sectionPoly n f)) z =
      ∑ k ∈ Finset.Icc 2 n,
        (k : ℂ) * ((k : ℂ) - 1) * Complex.taylorCoeffZero f k * z ^ (k - 2) :=
  (hasDerivAt_deriv_sectionPoly n f z).deriv

/-- The tail remainder $\sigma_n(z; f) = f(z) - s_n(z; f) = \sum_{k=n+1}^\infty a_k z^k$. -/
noncomputable def tailRemainder (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z - sectionPoly n f z

theorem tailRemainder_def (n : ℕ) (f : ℂ → ℂ) :
    tailRemainder n f = fun z ↦ f z - sectionPoly n f z := by rfl

@[simp, grind =]
theorem tailRemainder_apply (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    tailRemainder n f z = f z - sectionPoly n f z := by rfl

/-- Decomposition `f z = sectionPoly n f z + tailRemainder n f z`. -/
theorem eq_sectionPoly_add_tailRemainder (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    f z = sectionPoly n f z + tailRemainder n f z := by
  simp [tailRemainder_apply]

/-- First derivative of `tailRemainder n f` on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_tailRemainder {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (tailRemainder n f) z = deriv f z - deriv (sectionPoly n f) z := by
  have hda : DifferentiableAt ℂ f z := hf.differentiableAt (isOpen_ball.mem_nhds hz)
  have hds : DifferentiableAt ℂ (sectionPoly n f) z := (differentiable_sectionPoly n f) z
  exact (hda.hasDerivAt.sub hds.hasDerivAt).deriv

/-- Second derivative of `tailRemainder n f` on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_deriv_tailRemainder {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (n : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (deriv (tailRemainder n f)) z =
      deriv (deriv f) z - deriv (deriv (sectionPoly n f)) z := by
  have hev : deriv (tailRemainder n f) =ᶠ[𝓝 z]
      fun w ↦ deriv f w - deriv (sectionPoly n f) w := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact deriv_tailRemainder hf n hw
  rw [hev.deriv_eq]
  have hd2f : DifferentiableAt ℂ (deriv f) z :=
    (hf.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)
  have hd2s : DifferentiableAt ℂ (deriv (sectionPoly n f)) z :=
    (hasDerivAt_deriv_sectionPoly n f z).differentiableAt
  exact (hd2f.hasDerivAt.sub hd2s.hasDerivAt).deriv

/-- Power-series expansion of `tailRemainder n f z` on `Metric.ball (0 : ℂ) 1` for a function
analytic on `Metric.ball 0 1` with `f 0 = 0`. -/
theorem hasSum_tailRemainder {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf0 : f 0 = 0) (n : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ Complex.taylorCoeffZero f (k + n + 1) * z ^ (k + n + 1))
      (tailRemainder n f z) := by
  have hfull := Complex.hasSum_taylorCoeffZero_mul_pow hf hz
  have hshift := (hasSum_nat_add_iff' (n + 1)).mpr hfull
  have hsum_eq : (∑ k ∈ Finset.range (n + 1), Complex.taylorCoeffZero f k * z ^ k) =
      sectionPoly n f z := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
    have h0 : Complex.taylorCoeffZero f 0 * z ^ 0 = 0 := by
      simp [Complex.taylorCoeffZero_zero, hf0]
    have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [h0, zero_add, hIco, ← sectionPoly_apply]
  simpa [Nat.add_assoc, hsum_eq, tailRemainder_apply] using hshift

end SectionsAndTails

end Papers.arxiv_2406_13328
