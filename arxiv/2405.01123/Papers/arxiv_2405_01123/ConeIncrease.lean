module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Uderzo, "On some global implicit
   function theorems for set-valued inclusions with applications to parametric vector
   optimization", arXiv:2405.01123, https://arxiv.org/abs/2405.01123v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2405_01123.Preliminaries

/-!
# Metric Cone-Increase Property, Exact Increase Bounds, and Cone Concavity

This module formalizes the metric cone-increase theory, benchmark examples, Lipschitz additive
perturbation stability, and set-valued cone concavity from Amos Uderzo,
*"On some global implicit function theorems for set-valued inclusions with applications to
parametric vector optimization"* (`arXiv:2405.01123v1`), in Lean 4 under standard Lean axioms.

It develops:
1. **The metric cone-increase property** (`IsConeIncreasingWithAt`, `IsConeIncreasingAt`,
   `IsConeIncreasingOn`, `IsConeIncreasing`) and the **exact bound of `C`-increase**
   (`exactConeIncreaseBound`), valued in `[1, ∞]` inside `ℝ≥0∞` under the convention
   `\sup \varnothing = 1`, together with strict displacement of witness points when excess is
   finite.
2. **Canonical examples and additive perturbation stability**: positively rescaled orthogonal
   linear maps and planar rotations on `\mathbb{R}^n` and `\mathbb{R}^2`
   (`matrixToEuclideanCLM`, `rot2Matrix`), the unbounded minimum-coordinate level multifunction
   (`minCoordLevel`), and persistence of the metric `C`-increase property under Lipschitz additive
   multifunction perturbations (`exactConeIncreaseBound_add_ge_of_isSetLipschitzWith`).
3. **Set-valued `C`-concavity** (`IsConeConcaveOn`, `IsConeConcave`) for multifunctions between
   real modules.

## Main declarations

- `Papers.arxiv_2405_01123.IsConeIncreasingWithAt`,
  `Papers.arxiv_2405_01123.IsConeIncreasingAt`,
  `Papers.arxiv_2405_01123.IsConeIncreasingOn`,
  `Papers.arxiv_2405_01123.IsConeIncreasing`,
  `Papers.arxiv_2405_01123.exactConeIncreaseBound`,
  `Papers.arxiv_2405_01123.one_le_exactConeIncreaseBound`,
  `Papers.arxiv_2405_01123.exactConeIncreaseBound_eq_one_of_not_exists`,
  `Papers.arxiv_2405_01123.exists_delta_of_lt_exactConeIncreaseBound`,
  `Papers.arxiv_2405_01123.ne_of_isConeIncreasingWithAt_of_not_subset`.
- `Papers.arxiv_2405_01123.matrixToEuclideanCLM`,
  `Papers.arxiv_2405_01123.rot2Matrix`,
  `Papers.arxiv_2405_01123.exactConeIncreaseBound_orthogonal_eq`,
  `Papers.arxiv_2405_01123.isConeIncreasing_rescaledRotation`,
  `Papers.arxiv_2405_01123.exactConeIncreaseBound_rot2Matrix_eq`,
  `Papers.arxiv_2405_01123.minCoordLevel`,
  `Papers.arxiv_2405_01123.isConeIncreasing_minCoordLevel`,
  `Papers.arxiv_2405_01123.isConeIncreasingAt_add_of_isSetLipschitzWith`,
  `Papers.arxiv_2405_01123.exactConeIncreaseBound_add_ge_of_isSetLipschitzWith`.
- `Papers.arxiv_2405_01123.IsConeConcaveOn`,
  `Papers.arxiv_2405_01123.IsConeConcave`.

## Source correspondence

- Definition 2.1
  and Remark 4:
  `IsConeIncreasingWithAt`, `IsConeIncreasingAt`, `IsConeIncreasingOn`, `IsConeIncreasing`,
  `exactConeIncreaseBound`, `one_le_exactConeIncreaseBound`,
  `exactConeIncreaseBound_eq_one_of_not_exists`,
  `ne_of_isConeIncreasingWithAt_of_not_subset`,
  `exists_self_witness_coneIncreasing_of_excess_eq_top`.
- Example 2.2:
  `matrixToEuclideanCLM`, `rot2Matrix`, `exactConeIncreaseBound_orthogonal_eq`,
  `isConeIncreasing_rescaledRotation`, `exactConeIncreaseBound_rot2Matrix_eq`.
- Example 2.3 (Section 2, lines 564–579, unbounded minimum-coordinate level multifunction):
  `minCoordLevel`, `isClosed_minCoordLevel`, `not_isBounded_minCoordLevel`,
  `isConeIncreasing_minCoordLevel`, `two_le_exactConeIncreaseBound_minCoordLevel`.
- Proposition 2.4:
  `exactConeIncreaseBound_add_ge_of_isSetLipschitzWith`,
  `isConeIncreasingAt_add_of_isSetLipschitzWith`.
- Set-valued `C`-concavity (Section 3.1, lines 806–812):
  `IsConeConcaveOn`, `IsConeConcave`, `isConeConcaveOn_univ_iff`.

## Formalization Notes

- In `arXiv:2405.01123v1`, Remark 4 (`\label{rem:unexCincrprop}`, lines 459–479) cancels
  `\mathrm{exc}(\mathcal{G}(x_0); C)` from both sides of
  `\mathrm{exc}(\mathcal{G}(x_0); C) + \alpha r \le \mathrm{exc}(\mathcal{G}(x_0); C) + r` without
  assuming `\mathrm{exc}(\mathcal{G}(x_0); C) < +\infty`. When
  `\mathrm{exc}(\mathcal{G}(x_0); C) = +\infty`, the inclusion
  `\mathrm{B}[\mathcal{G}(x_0); \alpha r] \subseteq \mathrm{B}[\mathcal{G}(x_0) + C; r]` can hold
  at `u = x_0`: for instance, on `X = Y = \mathbb{R}^2` with `C = \mathbb{R}^2_+` and constant
  closed-valued `\mathcal{G}(x) = -\mathbb{R}^2_+`, one has `\mathcal{G}(x_0) + C = \mathbb{R}^2`
  so `u = x_0` satisfies the inclusion for every `\alpha > 1` and `r > 0`
  (`exists_self_witness_coneIncreasing_of_excess_eq_top`). Adding the finiteness hypothesis
  `Metric.hausdorffESemidist (G x₀) C ≠ ⊤` repairs the remark
  (`ne_of_isConeIncreasingWithAt_of_not_subset`), and restricting Ekeland's variational principle
  to finite sublevel sets (`exists_eq_zero_and_edist_le_of_forall_lt_top` in `Preliminaries`)
  preserves all downstream solvability theorems in Section 3 without extra hypotheses.
-/

@[expose] public section

namespace Papers.arxiv_2405_01123

open Bornology Filter Function Metric Set
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Metric Cone-Increase Property and Witness Displacement -/

section ConeIncrease

variable {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]

/-- Quantitative `(α, δ)`-witness for the metric `C`-increase property of `G : X → Set Y` at `x₀`:
`1 < α`, `0 < δ`, and for every `r ∈ (0, δ]` there exists `u ∈ Metric.closedBall x₀ r` with
`Metric.cthickening (α * r) (G u) ⊆ Metric.cthickening r (G x₀ + C)`. -/
def IsConeIncreasingWithAt (C : Set Y) (G : X → Set Y) (x₀ : X) (α δ : ℝ) : Prop :=
  1 < α ∧ 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
    ∃ u ∈ Metric.closedBall x₀ r,
      Metric.cthickening (α * r) (G u) ⊆ Metric.cthickening r (G x₀ + C)

/-- Definitional equation for `IsConeIncreasingWithAt`. -/
theorem isConeIncreasingWithAt_def (C : Set Y) (G : X → Set Y) (x₀ : X) (α δ : ℝ) :
    IsConeIncreasingWithAt C G x₀ α δ =
      (1 < α ∧ 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
        ∃ u ∈ Metric.closedBall x₀ r,
          Metric.cthickening (α * r) (G u) ⊆ Metric.cthickening r (G x₀ + C)) :=
  rfl

/-- Unfolding equivalence for `IsConeIncreasingWithAt`. -/
@[simp, grind =]
theorem isConeIncreasingWithAt_iff {C : Set Y} {G : X → Set Y} {x₀ : X} {α δ : ℝ} :
    IsConeIncreasingWithAt C G x₀ α δ ↔
      1 < α ∧ 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
        ∃ u ∈ Metric.closedBall x₀ r,
          Metric.cthickening (α * r) (G u) ⊆ Metric.cthickening r (G x₀ + C) :=
  Iff.rfl

/-- Monotonicity of `IsConeIncreasingWithAt` when lowering the rate from `α'` to `α ∈ (1, α']`
and shrinking the radius threshold from `δ'` to `δ ∈ (0, δ']`. -/
theorem IsConeIncreasingWithAt.mono {C : Set Y} {G : X → Set Y} {x₀ : X}
    {α α' δ δ' : ℝ} (h : IsConeIncreasingWithAt C G x₀ α' δ')
    (hα₁ : 1 < α) (hα : α ≤ α') (hδ₀ : 0 < δ) (hδ : δ ≤ δ') :
    IsConeIncreasingWithAt C G x₀ α δ := by
  refine ⟨hα₁, hδ₀, fun r hr0 hrδ ↦ ?_⟩
  obtain ⟨u, hu_ball, hu_inc⟩ := h.2.2 r hr0 (hrδ.trans hδ)
  refine ⟨u, hu_ball, ?_⟩
  exact (Metric.cthickening_mono (mul_le_mul_of_nonneg_right hα hr0.le) (G u)).trans hu_inc

/-- A set-valued mapping `G : X → Set Y` is *(metrically) `C`-increasing at `x₀`* if `x₀ ∈ dom G`
(`(G x₀).Nonempty`) and `IsConeIncreasingWithAt C G x₀ α δ` holds for some `α > 1` and `δ > 0`. -/
def IsConeIncreasingAt (C : Set Y) (G : X → Set Y) (x₀ : X) : Prop :=
  (G x₀).Nonempty ∧ ∃ α δ : ℝ, IsConeIncreasingWithAt C G x₀ α δ

/-- Definitional equation for `IsConeIncreasingAt`. -/
theorem isConeIncreasingAt_def (C : Set Y) (G : X → Set Y) (x₀ : X) :
    IsConeIncreasingAt C G x₀ =
      ((G x₀).Nonempty ∧ ∃ α δ : ℝ, IsConeIncreasingWithAt C G x₀ α δ) :=
  rfl

/-- Unfolding equivalence for `IsConeIncreasingAt`. -/
@[simp, grind =]
theorem isConeIncreasingAt_iff {C : Set Y} {G : X → Set Y} {x₀ : X} :
    IsConeIncreasingAt C G x₀ ↔
      (G x₀).Nonempty ∧ ∃ α δ : ℝ, IsConeIncreasingWithAt C G x₀ α δ :=
  Iff.rfl

/-- Metric `C`-increase property on a subset `S ⊆ X`. -/
def IsConeIncreasingOn (C : Set Y) (G : X → Set Y) (S : Set X) : Prop :=
  ∀ x₀ ∈ S, IsConeIncreasingAt C G x₀

/-- Definitional equation for `IsConeIncreasingOn`. -/
theorem isConeIncreasingOn_def (C : Set Y) (G : X → Set Y) (S : Set X) :
    IsConeIncreasingOn C G S = ∀ x₀ ∈ S, IsConeIncreasingAt C G x₀ :=
  rfl

/-- Unfolding equivalence for `IsConeIncreasingOn`. -/
@[simp, grind =]
theorem isConeIncreasingOn_iff {C : Set Y} {G : X → Set Y} {S : Set X} :
    IsConeIncreasingOn C G S ↔ ∀ x₀ ∈ S, IsConeIncreasingAt C G x₀ :=
  Iff.rfl

/-- Global metric `C`-increase property on `X`. -/
def IsConeIncreasing (C : Set Y) (G : X → Set Y) : Prop :=
  ∀ x₀ : X, IsConeIncreasingAt C G x₀

/-- Definitional equation for `IsConeIncreasing`. -/
theorem isConeIncreasing_def (C : Set Y) (G : X → Set Y) :
    IsConeIncreasing C G = ∀ x₀ : X, IsConeIncreasingAt C G x₀ :=
  rfl

/-- Unfolding equivalence for `IsConeIncreasing`. -/
@[simp, grind =]
theorem isConeIncreasing_iff {C : Set Y} {G : X → Set Y} :
    IsConeIncreasing C G ↔ ∀ x₀ : X, IsConeIncreasingAt C G x₀ :=
  Iff.rfl

/-- The *exact bound of `C`-increase* `\mathrm{inc}(G; C; x_0)` of `G` at `x₀`, valued in `ℝ≥0∞`:
the supremum in `[1, ∞]` over all `α > 1` admitting `δ > 0` with
`IsConeIncreasingWithAt C G x₀ α δ` (taking the value `1` when no such witness exists). -/
noncomputable def exactConeIncreaseBound (C : Set Y) (G : X → Set Y) (x₀ : X) : ℝ≥0∞ :=
  1 ⊔ ⨆ (α : ℝ) (_ : ∃ δ : ℝ, IsConeIncreasingWithAt C G x₀ α δ), ENNReal.ofReal α

/-- Definitional equation for `exactConeIncreaseBound`. -/
theorem exactConeIncreaseBound_def (C : Set Y) (G : X → Set Y) (x₀ : X) :
    exactConeIncreaseBound C G x₀ =
      (1 ⊔ ⨆ (α : ℝ) (_ : ∃ δ : ℝ, IsConeIncreasingWithAt C G x₀ α δ), ENNReal.ofReal α) :=
  rfl

/-- The exact bound of `C`-increase is always at least `1`. -/
@[simp]
theorem one_le_exactConeIncreaseBound {C : Set Y} {G : X → Set Y} {x₀ : X} :
    1 ≤ exactConeIncreaseBound C G x₀ :=
  le_sup_left

/-- When no `(α, δ)`-witness for `IsConeIncreasingWithAt C G x₀ α δ` exists,
`exactConeIncreaseBound C G x₀` equals `1`. -/
theorem exactConeIncreaseBound_eq_one_of_not_exists {C : Set Y} {G : X → Set Y} {x₀ : X}
    (h : ¬ ∃ α δ : ℝ, IsConeIncreasingWithAt C G x₀ α δ) :
    exactConeIncreaseBound C G x₀ = 1 :=
  sup_eq_left.mpr (iSup₂_le fun α ⟨δ, hαδ⟩ ↦ absurd ⟨α, δ, hαδ⟩ h)

/-- When `(G x₀).Nonempty` and `G` is not `C`-increasing at `x₀`,
`exactConeIncreaseBound C G x₀ = 1`. -/
theorem exactConeIncreaseBound_eq_one_of_not_isConeIncreasingAt {C : Set Y} {G : X → Set Y}
    {x₀ : X} (hne : (G x₀).Nonempty) (hnot : ¬ IsConeIncreasingAt C G x₀) :
    exactConeIncreaseBound C G x₀ = 1 :=
  exactConeIncreaseBound_eq_one_of_not_exists fun ⟨α, δ, hαδ⟩ ↦ hnot ⟨hne, α, δ, hαδ⟩

/-- Whenever at least one `(α₀, δ₀)`-witness exists, `exactConeIncreaseBound C G x₀` coincides with
the raw supremum over valid rates `α`. -/
theorem exactConeIncreaseBound_eq_iSup_of_isConeIncreasingWithAt {C : Set Y} {G : X → Set Y}
    {x₀ : X} {α₀ δ₀ : ℝ} (h₀ : IsConeIncreasingWithAt C G x₀ α₀ δ₀) :
    exactConeIncreaseBound C G x₀ =
      ⨆ (α : ℝ) (_ : ∃ δ : ℝ, IsConeIncreasingWithAt C G x₀ α δ), ENNReal.ofReal α := by
  refine sup_eq_right.mpr ?_
  calc
    (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal α₀ := ENNReal.ofReal_le_ofReal h₀.1.le
    _ ≤ ⨆ (α : ℝ) (_ : ∃ δ : ℝ, IsConeIncreasingWithAt C G x₀ α δ), ENNReal.ofReal α :=
      le_iSup₂_of_le α₀ ⟨δ₀, h₀⟩ le_rfl

/-- Every valid `C`-increase rate `α` bounds `exactConeIncreaseBound C G x₀` from below. -/
theorem le_exactConeIncreaseBound_of_isConeIncreasingWithAt {C : Set Y} {G : X → Set Y}
    {x₀ : X} {α δ : ℝ} (h : IsConeIncreasingWithAt C G x₀ α δ) :
    ENNReal.ofReal α ≤ exactConeIncreaseBound C G x₀ :=
  le_sup_of_le_right (le_iSup₂_of_le α ⟨δ, h⟩ le_rfl)

/-- If `IsConeIncreasingAt C G x₀`, then `1 < exactConeIncreaseBound C G x₀`. -/
theorem one_lt_exactConeIncreaseBound {C : Set Y} {G : X → Set Y} {x₀ : X}
    (h : IsConeIncreasingAt C G x₀) :
    1 < exactConeIncreaseBound C G x₀ := by
  obtain ⟨_, α, δ, hαδ⟩ := h
  have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal α := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hαδ.1)).mpr hαδ.1
  exact lt_of_lt_of_le h1 (le_exactConeIncreaseBound_of_isConeIncreasingWithAt hαδ)

/-- Conversely, if `(G x₀).Nonempty` and `1 < exactConeIncreaseBound C G x₀`, then
`IsConeIncreasingAt C G x₀`. -/
theorem isConeIncreasingAt_of_one_lt_exactConeIncreaseBound {C : Set Y} {G : X → Set Y} {x₀ : X}
    (hne : (G x₀).Nonempty) (hlt : 1 < exactConeIncreaseBound C G x₀) :
    IsConeIncreasingAt C G x₀ := by
  simp only [exactConeIncreaseBound, lt_sup_iff, lt_self_iff_false, false_or, lt_iSup_iff] at hlt
  obtain ⟨α, ⟨δ, hαδ⟩, _⟩ := hlt
  exact ⟨hne, α, δ, hαδ⟩

/-- When `(G x₀).Nonempty`, `IsConeIncreasingAt C G x₀` holds if and only if
`1 < exactConeIncreaseBound C G x₀`. -/
theorem isConeIncreasingAt_iff_one_lt_exactConeIncreaseBound {C : Set Y} {G : X → Set Y}
    {x₀ : X} (hne : (G x₀).Nonempty) :
    IsConeIncreasingAt C G x₀ ↔ 1 < exactConeIncreaseBound C G x₀ :=
  ⟨one_lt_exactConeIncreaseBound, isConeIncreasingAt_of_one_lt_exactConeIncreaseBound hne⟩

/-- Downward-closedness of valid rates below `exactConeIncreaseBound`: for every `α > 1` with
`ENNReal.ofReal α < exactConeIncreaseBound C G x₀`, there exists `δ > 0` such that
`IsConeIncreasingWithAt C G x₀ α δ`. -/
theorem exists_delta_of_lt_exactConeIncreaseBound {C : Set Y} {G : X → Set Y} {x₀ : X}
    {α : ℝ} (hα : 1 < α) (hlt : ENNReal.ofReal α < exactConeIncreaseBound C G x₀) :
    ∃ δ : ℝ, IsConeIncreasingWithAt C G x₀ α δ := by
  have h1_lt : (1 : ℝ≥0∞) < ENNReal.ofReal α := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hα)).mpr hα
  rw [exactConeIncreaseBound, lt_sup_iff] at hlt
  rcases hlt with hlt1 | hlt_sup
  · exact absurd hlt1 (not_lt_of_gt h1_lt)
  · simp only [lt_iSup_iff] at hlt_sup
    obtain ⟨α', ⟨δ, hα'δ⟩, hlt'⟩ := hlt_sup
    have hle : α ≤ α' := ((ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hα'δ.1)).mp hlt').le
    exact ⟨δ, hα'δ.mono hα hle hα'δ.2.1 le_rfl⟩

end ConeIncrease

section Displacement

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Core impossibility helper: if `C` is a proper nontrivial cone, `¬ S ⊆ C`,
`Metric.hausdorffESemidist S C ≠ ⊤`, `1 < α`, and `0 < r`, then `Metric.cthickening (α * r) S`
cannot be contained in `Metric.cthickening r (S + C)`. -/
theorem false_of_cthickening_self_subset_of_not_subset {C : Set Y} (hC : IsProperNontrivialCone C)
    {S : Set Y} (hsub : ¬ S ⊆ C) (htop : Metric.hausdorffESemidist S C ≠ ⊤)
    {α r : ℝ} (hα : 1 < α) (hr : 0 < r)
    (hinc : Metric.cthickening (α * r) S ⊆ Metric.cthickening r (S + C)) : False := by
  have hpos : 0 < Metric.hausdorffESemidist S C :=
    (hausdorffESemidist_pos_iff_not_subset hC.isClosed).mpr hsub
  have hpos_add : 0 < Metric.hausdorffESemidist (S + C) C := by
    rwa [hC.hausdorffESemidist_add_eq]
  have hαr_pos : 0 < α * r := mul_pos (zero_lt_one.trans hα) hr
  have hineq : Metric.hausdorffESemidist S C + ENNReal.ofReal (α * r) ≤
      Metric.hausdorffESemidist S C + ENNReal.ofReal r := by
    calc
      Metric.hausdorffESemidist S C + ENNReal.ofReal (α * r)
        = Metric.hausdorffESemidist (Metric.cthickening (α * r) S) C :=
          (hC.hausdorffESemidist_cthickening_eq hαr_pos.le hpos).symm
      _ ≤ Metric.hausdorffESemidist (Metric.cthickening r (S + C)) C :=
          Metric.hausdorffESemidist_mono_left hinc
      _ = Metric.hausdorffESemidist (S + C) C + ENNReal.ofReal r :=
          hC.hausdorffESemidist_cthickening_eq hr.le hpos_add
      _ = Metric.hausdorffESemidist S C + ENNReal.ofReal r := by
          rw [hC.hausdorffESemidist_add_eq]
  have hle_real : ENNReal.ofReal (α * r) ≤ ENNReal.ofReal r :=
    (ENNReal.add_le_add_iff_left htop).mp hineq
  have hle : α * r ≤ r := (ENNReal.ofReal_le_ofReal_iff hr.le).mp hle_real
  nlinarith

/-- Strict displacement of `C`-increase witnesses when `Metric.hausdorffESemidist (G x₀) C ≠ ⊤`. -/
theorem ne_of_cthickening_subset_of_not_subset {X : Type*} {C : Set Y}
    (hC : IsProperNontrivialCone C) {G : X → Set Y} {x₀ u : X}
    (hsub : ¬ G x₀ ⊆ C) (htop : Metric.hausdorffESemidist (G x₀) C ≠ ⊤)
    {α r : ℝ} (hα : 1 < α) (hr : 0 < r)
    (hinc : Metric.cthickening (α * r) (G u) ⊆ Metric.cthickening r (G x₀ + C)) :
    u ≠ x₀ := by
  rintro rfl
  exact false_of_cthickening_self_subset_of_not_subset hC hsub htop hα hr hinc

/-- Strict displacement of `C`-increase witnesses packaged directly from
`IsConeIncreasingWithAt C G x₀ α δ` when `Metric.hausdorffESemidist (G x₀) C ≠ ⊤`. -/
theorem ne_of_isConeIncreasingWithAt_of_not_subset {X : Type*} [PseudoMetricSpace X] {C : Set Y}
    (hC : IsProperNontrivialCone C) {G : X → Set Y} {x₀ u : X}
    (hsub : ¬ G x₀ ⊆ C) (htop : Metric.hausdorffESemidist (G x₀) C ≠ ⊤)
    {α δ r : ℝ} (hG : IsConeIncreasingWithAt C G x₀ α δ) (hr : 0 < r)
    (hinc : Metric.cthickening (α * r) (G u) ⊆ Metric.cthickening r (G x₀ + C)) :
    u ≠ x₀ :=
  ne_of_cthickening_subset_of_not_subset hC hsub htop hG.1 hr hinc

/-- Sharpness witness showing that the finiteness condition
`Metric.hausdorffESemidist (G x₀) C ≠ ⊤` in `ne_of_isConeIncreasingWithAt_of_not_subset` cannot be
omitted: on `EuclideanSpace ℝ (Fin 2)` with `C = nonnegOrthant 2`, the constant nonempty
closed-valued multifunction `G _ = -nonnegOrthant 2` satisfies `¬ G 0 ⊆ C` and
`IsConeIncreasingWithAt C G 0 2 1`, yet the enlargement inclusion holds at `u = 0` itself for every
`r > 0`. -/
theorem exists_self_witness_coneIncreasing_of_excess_eq_top :
    let C := nonnegOrthant 2
    let G : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ {y | ∀ i : Fin 2, y i ≤ 0}
    IsProperNontrivialCone C ∧ (∀ x, (G x).Nonempty ∧ IsClosed (G x)) ∧
      ¬ G 0 ⊆ C ∧ IsConeIncreasingWithAt C G 0 2 1 ∧
      ∀ r : ℝ, 0 < r → Metric.cthickening (2 * r) (G 0) ⊆ Metric.cthickening r (G 0 + C) := by
  dsimp only
  let C := nonnegOrthant 2
  let G : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun _ ↦ {y | ∀ i : Fin 2, y i ≤ 0}
  have hsum : G 0 + C = univ := by
    ext y
    simp only [mem_univ, iff_true]
    refine ⟨WithLp.toLp 2 (fun i ↦ min (y i) 0), fun i ↦ min_le_right _ _,
      WithLp.toLp 2 (fun i ↦ max (y i) 0), fun i ↦ le_max_right _ _, ?_⟩
    ext i
    simp only [PiLp.add_apply]
    rcases le_total (y i) 0 with hle | hge
    · simp [min_eq_left hle, max_eq_right hle]
    · simp [min_eq_right hge, max_eq_left hge]
  have hinc_self :
      ∀ r : ℝ, 0 < r → Metric.cthickening (2 * r) (G 0) ⊆ Metric.cthickening r (G 0 + C) := by
    intro r _ y _
    exact Metric.self_subset_cthickening (G 0 + C) (hsum ▸ mem_univ y)
  refine ⟨isProperNontrivialCone_nonnegOrthant 2, ?_, ?_, ?_, hinc_self⟩
  · intro _
    refine ⟨⟨0, fun i ↦ by simp⟩, ?_⟩
    have h_eq : {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, y i ≤ 0} =
        ⋂ i : Fin 2, {y : EuclideanSpace ℝ (Fin 2) | y i ≤ 0} := by
      ext y; simp
    rw [h_eq]
    exact isClosed_iInter fun i ↦
      isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i) continuous_const
  · intro hsub
    have hmem : WithLp.toLp 2 (fun _ : Fin 2 ↦ (-1 : ℝ)) ∈ G 0 := fun _ ↦ by
      change (-1 : ℝ) ≤ 0
      norm_num
    have hnonneg : (0 : ℝ) ≤ -1 := hsub hmem 0
    norm_num at hnonneg
  · exact ⟨by norm_num, zero_lt_one, fun r hr _ ↦
      ⟨0, Metric.mem_closedBall_self hr.le, hinc_self r hr⟩⟩

end Displacement

/-! ### 2. Rescaled Rotations, Unbounded Min-Level Multifunction, and Perturbation Stability -/

section ExamplesAndPerturbation

/-- Elementary finite-sum inequality: for nonnegative reals `a i ≥ 0`,
`∑ i ∈ S, (a i) ^ 2 ≤ (∑ i ∈ S, a i) ^ 2`. -/
private theorem sum_sq_le_sq_sum_of_nonneg {ι : Type*} (S : Finset ι)
    {a : ι → ℝ} (ha : ∀ i ∈ S, 0 ≤ a i) :
    ∑ i ∈ S, (a i) ^ 2 ≤ (∑ i ∈ S, a i) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have hj0 : 0 ≤ a j := ha j (Finset.mem_insert_self j s)
    have hs0 : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have ihs := ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Key Euclidean geometry lemma for the nonnegative orthant: if `e = (1, …, 1)` in
`EuclideanSpace ℝ (Fin n)`, `0 ≤ c`, and `0 ≤ r`, then every point within Euclidean
distance `c + r` of `c • e` lies within Euclidean distance `r` of `nonnegOrthant n`. -/
theorem closedBall_ones_subset_cthickening_nonnegOrthant (n : ℕ)
    {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    Metric.closedBall (c • WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))) (c + r) ⊆
      Metric.cthickening r (nonnegOrthant n) := by
  classical
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hz_sq : ∑ i : Fin n, (z i - c) ^ 2 ≤ (c + r) ^ 2 := by
    have h1 := (sq_le_sq₀ (norm_nonneg _) (add_nonneg hc hr)).mpr hz
    rw [EuclideanSpace.real_norm_sq_eq] at h1
    simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using h1
  let p : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ max 0 (z i))
  have hp_mem : p ∈ nonnegOrthant n := fun i ↦ le_max_left 0 (z i)
  refine Metric.mem_cthickening_of_dist_le z p r (nonnegOrthant n) hp_mem ?_
  rw [dist_eq_norm]
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ z i < 0)
  let a : Fin n → ℝ := fun i ↦ -z i
  have hnorm_sq : ‖z - p‖ ^ 2 = ∑ i ∈ S, (a i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ z i < 0)]
    have h_compl : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ z i < 0), ((z - p) i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hzi : 0 ≤ z i := not_lt.mp (Finset.mem_filter.mp hi).2
      simp [p, max_eq_right hzi]
    rw [h_compl, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hzi : z i ≤ 0 := (Finset.mem_filter.mp hi).2.le
    simp [p, a, max_eq_left hzi]
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · have hzero : ‖z - p‖ ^ 2 = 0 := by simp [hnorm_sq, hS_empty]
    have hn0 : ‖z - p‖ = 0 := sq_eq_zero_iff.mp hzero
    linarith
  · have ha_pos : ∀ i ∈ S, 0 ≤ a i := fun i hi ↦ by
      have hzi : z i < 0 := (Finset.mem_filter.mp hi).2
      dsimp [a]; linarith
    set A : ℝ := Real.sqrt (∑ i ∈ S, (a i) ^ 2)
    have hA_nonneg : 0 ≤ A := Real.sqrt_nonneg _
    have hA_sq : A ^ 2 = ∑ i ∈ S, (a i) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i))
    have hA_le_sum : A ≤ ∑ i ∈ S, a i := by
      have hsum_nonneg : 0 ≤ ∑ i ∈ S, a i := Finset.sum_nonneg ha_pos
      have hsq_le : A ^ 2 ≤ (∑ i ∈ S, a i) ^ 2 :=
        hA_sq.trans_le (sum_sq_le_sq_sum_of_nonneg S ha_pos)
      exact (sq_le_sq₀ hA_nonneg hsum_nonneg).mp hsq_le
    have hcard_ge : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast S.card_pos.mpr hS_ne
    have hAc_sq : (A + c) ^ 2 ≤ (c + r) ^ 2 := by
      calc
        (A + c) ^ 2 = A ^ 2 + 2 * c * A + 1 * c ^ 2 := by ring
        _ ≤ ∑ i ∈ S, (a i) ^ 2 + 2 * c * (∑ i ∈ S, a i) + (S.card : ℝ) * c ^ 2 := by
          rw [hA_sq]
          have h1 : 2 * c * A ≤ 2 * c * (∑ i ∈ S, a i) := by nlinarith
          have h2 : 1 * c ^ 2 ≤ (S.card : ℝ) * c ^ 2 :=
            mul_le_mul_of_nonneg_right hcard_ge (sq_nonneg c)
          linarith
        _ = ∑ i ∈ S, (a i + c) ^ 2 := by
          have expand : ∀ i : Fin n, (a i + c) ^ 2 = (a i) ^ 2 + 2 * c * a i + c ^ 2 :=
            fun _ ↦ by ring
          simp_rw [expand, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            nsmul_eq_mul]
        _ = ∑ i ∈ S, (z i - c) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [a]; ring
        _ ≤ ∑ i : Fin n, (z i - c) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (z i - c)
        _ ≤ (c + r) ^ 2 := hz_sq
    have hAc_le : A + c ≤ c + r :=
      (sq_le_sq₀ (add_nonneg hA_nonneg hc) (add_nonneg hc hr)).mp hAc_sq
    have hnorm_eq : ‖z - p‖ = A := by
      rw [← Real.sqrt_sq (norm_nonneg (z - p)), hnorm_sq]
    linarith

/-- Continuous linear map `EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)` induced by an
`m × n` real matrix `M`. -/
noncomputable def matrixToEuclideanCLM {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)

/-- Definitional equation for `matrixToEuclideanCLM`. -/
theorem matrixToEuclideanCLM_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    matrixToEuclideanCLM M = LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) :=
  rfl

/-- Coordinate formula for `matrixToEuclideanCLM`. -/
@[simp]
theorem matrixToEuclideanCLM_apply_coord {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (matrixToEuclideanCLM M x) i = ∑ j : Fin n, M i j * x j := by
  simp [matrixToEuclideanCLM, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Matrix multiplication corresponds to composition of `matrixToEuclideanCLM`. -/
theorem matrixToEuclideanCLM_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    matrixToEuclideanCLM (A * B) =
      (matrixToEuclideanCLM A).comp (matrixToEuclideanCLM B) := by
  ext x i
  simp [ContinuousLinearMap.comp_apply, matrixToEuclideanCLM, Matrix.toLpLin_apply,
    Matrix.mulVec_mulVec]

/-- Identity matrix induces the identity continuous linear map on `EuclideanSpace ℝ (Fin n)`. -/
@[simp]
theorem matrixToEuclideanCLM_one (n : ℕ) :
    matrixToEuclideanCLM (1 : Matrix (Fin n) (Fin n) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext x i
  simp [matrixToEuclideanCLM]

/-- Every orthogonal matrix `O ∈ Matrix.orthogonalGroup (Fin n) ℝ` induces a norm-preserving map on
`EuclideanSpace ℝ (Fin n)`. -/
theorem norm_matrixToEuclideanCLM_of_mem_orthogonalGroup {n : ℕ}
    {O : Matrix (Fin n) (Fin n) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖matrixToEuclideanCLM O x‖ = ‖x‖ := by
  have hOO : O.transpose * O = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := O)).mp hO
  have hsq : ‖matrixToEuclideanCLM O x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hdot1 : ∑ i : Fin n, (matrixToEuclideanCLM O x i) ^ 2 =
        dotProduct (Matrix.mulVec O x.ofLp) (Matrix.mulVec O x.ofLp) := by
      simp [matrixToEuclideanCLM, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sq]
    have hdot2 : ∑ i : Fin n, (x i) ^ 2 = dotProduct x.ofLp x.ofLp := by
      simp [dotProduct, sq]
    rw [hdot1, hdot2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hOO, Matrix.one_mulVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Transpose of an orthogonal matrix is orthogonal. -/
theorem transpose_mem_orthogonalGroup {n : ℕ} {O : Matrix (Fin n) (Fin n) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    O.transpose ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' (A := O)).mp hO

/-- Planar rotation matrix `O_θ ∈ \mathbf{SO}(2)` for angle `θ : ℝ`. -/
noncomputable def rot2Matrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

/-- Definitional equation for `rot2Matrix`. -/
theorem rot2Matrix_def (θ : ℝ) :
    rot2Matrix θ = Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] :=
  rfl

/-- Every planar rotation matrix `rot2Matrix θ` belongs to
`Matrix.specialOrthogonalGroup (Fin 2) ℝ`. -/
theorem rot2Matrix_mem_specialOrthogonalGroup (θ : ℝ) :
    rot2Matrix θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
  refine ⟨rfl, ?_, ?_⟩
  · simp [rot2Matrix]
  · simp [rot2Matrix, Real.cos_sq_add_sin_sq]

/-- Addition formula `rot2Matrix θ * rot2Matrix η = rot2Matrix (θ + η)` for planar rotations. -/
theorem rot2Matrix_mul (θ η : ℝ) :
    rot2Matrix θ * rot2Matrix η = rot2Matrix (θ + η) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot2Matrix, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;>
    ring

/-- Exact bound of `nonnegOrthant n`-increase for any positively rescaled orthogonal linear map
`y ↦ {μ • O y}` on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`): for every `O ∈ orthogonalGroup`
and `0 < μ`, the map is `nonnegOrthant n`-increasing at every `x₀` with exact bound
`ENNReal.ofReal (μ / Real.sqrt n + 1)`. -/
theorem exactConeIncreaseBound_orthogonal_eq (n : ℕ) [NeZero n]
    {O : Matrix (Fin n) (Fin n) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {μ : ℝ} (hμ : 0 < μ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsConeIncreasingAt (nonnegOrthant n) (fun y ↦ {μ • matrixToEuclideanCLM O y}) x₀ ∧
      exactConeIncreaseBound (nonnegOrthant n)
        (fun y ↦ {μ • matrixToEuclideanCLM O y}) x₀ =
        ENNReal.ofReal (μ / Real.sqrt n + 1) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  set α₀ : ℝ := μ / Real.sqrt n + 1
  have hα₀_gt : 1 < α₀ := by dsimp [α₀]; linarith [div_pos hμ hsqrt_pos]
  let e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  have he_norm : ‖e‖ = Real.sqrt n := by
    rw [← Real.sqrt_sq (norm_nonneg e), EuclideanSpace.real_norm_sq_eq]
    simp [e]
  have h_witness : IsConeIncreasingWithAt (nonnegOrthant n)
      (fun y ↦ {μ • matrixToEuclideanCLM O y}) x₀ α₀ 1 := by
    refine ⟨hα₀_gt, zero_lt_one, fun r hr0 _ ↦ ?_⟩
    let u : EuclideanSpace ℝ (Fin n) :=
      x₀ + (r / Real.sqrt n) • matrixToEuclideanCLM O.transpose e
    have hu_ball : u ∈ Metric.closedBall x₀ r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr0.le hsqrt_pos.le),
        norm_matrixToEuclideanCLM_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hO),
        he_norm, div_mul_cancel₀ _ hsqrt_pos.ne']
    refine ⟨u, hu_ball, ?_⟩
    have hOu : matrixToEuclideanCLM O u =
        matrixToEuclideanCLM O x₀ + (r / Real.sqrt n) • e := by
      simp only [u, map_add, map_smul]
      congr 2
      have hcomp := matrixToEuclideanCLM_mul O O.transpose
      have h1 : O * O.transpose = 1 :=
        (Matrix.mem_orthogonalGroup_iff (A := O)).mp hO
      rw [h1, matrixToEuclideanCLM_one] at hcomp
      exact DFunLike.congr_fun hcomp.symm e
    intro y hy
    rw [Metric.cthickening_singleton _ (mul_pos (zero_lt_one.trans hα₀_gt) hr0).le,
      Metric.mem_closedBall, dist_eq_norm] at hy
    set w₀ : EuclideanSpace ℝ (Fin n) := μ • matrixToEuclideanCLM O x₀
    set c : ℝ := μ * r / Real.sqrt n
    have hc_nonneg : 0 ≤ c := div_nonneg (mul_nonneg hμ.le hr0.le) hsqrt_pos.le
    have hy_shift : y - w₀ ∈ Metric.closedBall (c • e) (c + r) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have heq1 : y - w₀ - c • e = y - μ • matrixToEuclideanCLM O u := by
        simp only [w₀, c, hOu, smul_add, smul_smul]
        have hmul : μ * (r / Real.sqrt n) = μ * r / Real.sqrt n := by ring
        rw [hmul]
        abel
      have heq2 : c + r = α₀ * r := by dsimp [c, α₀]; ring
      rw [heq1, heq2]
      exact hy
    have hy_thick :=
      closedBall_ones_subset_cthickening_nonnegOrthant n hc_nonneg hr0.le hy_shift
    rw [Metric.mem_cthickening_iff] at hy_thick ⊢
    refine le_trans ?_ hy_thick
    rw [Metric.le_infEDist]
    intro p hp
    have hp_mem : w₀ + p ∈ ({w₀} : Set (EuclideanSpace ℝ (Fin n))) + nonnegOrthant n :=
      ⟨w₀, rfl, p, hp, rfl⟩
    calc
      Metric.infEDist y ({w₀} + nonnegOrthant n) ≤ edist y (w₀ + p) :=
        Metric.infEDist_le_edist_of_mem hp_mem
      _ = edist (y - w₀) p := by
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
        congr 2; abel
  refine ⟨⟨⟨_, rfl⟩, α₀, 1, h_witness⟩, le_antisymm ?_
    (le_exactConeIncreaseBound_of_isConeIncreasingWithAt h_witness)⟩
  rw [exactConeIncreaseBound_eq_iSup_of_isConeIncreasingWithAt h_witness]
  simp only [iSup_le_iff]
  rintro α ⟨δ, hα, hδ, hstep⟩
  obtain ⟨u, hu_ball, hu_inc⟩ := hstep δ hδ le_rfl
  set v : EuclideanSpace ℝ (Fin n) := μ • matrixToEuclideanCLM O (u - x₀)
  have hv_norm : ‖v‖ ≤ μ * δ := by
    simp only [v, norm_smul, Real.norm_of_nonneg hμ.le,
      norm_matrixToEuclideanCLM_of_mem_orthogonalGroup hO]
    rw [Metric.mem_closedBall, dist_eq_norm] at hu_ball
    exact mul_le_mul_of_nonneg_left hu_ball hμ.le
  have hv_coord : ∀ i : Fin n, (α - 1) * δ ≤ v i := by
    intro i
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let b_i : EuclideanSpace ℝ (Fin n) := PiLp.single 2 i (1 : ℝ)
    let z : EuclideanSpace ℝ (Fin n) := μ • matrixToEuclideanCLM O u - (α * δ) • b_i
    have hz_mem : z ∈ Metric.cthickening (α * δ) {μ • matrixToEuclideanCLM O u} := by
      rw [Metric.cthickening_singleton _ (mul_pos (zero_lt_one.trans hα) hδ).le,
        Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (mul_pos (zero_lt_one.trans hα) hδ).le,
        PiLp.norm_single, norm_one, mul_one]
    have hz_rhs := hu_inc hz_mem
    have hlt : Metric.infEDist z ({μ • matrixToEuclideanCLM O x₀} + nonnegOrthant n) <
        ENNReal.ofReal (δ + ε) :=
      lt_of_le_of_lt hz_rhs ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
    obtain ⟨_, ⟨_, rfl, p, hp, rfl⟩, hzp⟩ := Metric.infEDist_lt_iff.mp hlt
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity), dist_eq_norm] at hzp
    have hcoord_le : |((z - (μ • matrixToEuclideanCLM O x₀ + p)) i)| ≤
        ‖z - (μ • matrixToEuclideanCLM O x₀ + p)‖ := by
      have hsq : ((z - (μ • matrixToEuclideanCLM O x₀ + p)) i) ^ 2 ≤
          ‖z - (μ • matrixToEuclideanCLM O x₀ + p)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa [sq_abs] using hsq)
    have hcoord_eq : (z - (μ • matrixToEuclideanCLM O x₀ + p)) i = v i - α * δ - p i := by
      simp only [z, v, b_i, map_sub, smul_sub, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        PiLp.single_eq_same, smul_eq_mul, mul_one]
      ring
    have hneg : -(δ + ε) < v i - α * δ - p i :=
      lt_of_lt_of_le (neg_lt_neg hzp) (neg_le_of_abs_le (hcoord_eq ▸ hcoord_le))
    have hp_i : 0 ≤ p i := hp i
    linarith
  have hsum_sq : (n : ℝ) * ((α - 1) * δ) ^ 2 ≤ (μ * δ) ^ 2 := by
    have hpos_lhs : 0 ≤ (α - 1) * δ := mul_nonneg (by linarith) hδ.le
    calc
      (n : ℝ) * ((α - 1) * δ) ^ 2 = ∑ _i : Fin n, ((α - 1) * δ) ^ 2 := by simp
      _ ≤ ∑ i : Fin n, (v i) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          (sq_le_sq₀ hpos_lhs (hpos_lhs.trans (hv_coord i))).mpr (hv_coord i)
      _ = ‖v‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq v).symm
      _ ≤ (μ * δ) ^ 2 := (sq_le_sq₀ (norm_nonneg v) (mul_nonneg hμ.le hδ.le)).mpr hv_norm
  have hroot_le : Real.sqrt n * ((α - 1) * δ) ≤ μ * δ := by
    have h1 : (Real.sqrt n * ((α - 1) * δ)) ^ 2 ≤ (μ * δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      exact hsum_sq
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp h1
  have hα_le : α ≤ α₀ := by
    have hmul : Real.sqrt n * (α - 1) ≤ μ :=
      le_of_mul_le_mul_right (by simpa [mul_assoc] using hroot_le) hδ
    have hdiv : α - 1 ≤ μ / Real.sqrt n := (le_div_iff₀' hsqrt_pos).mpr hmul
    dsimp [α₀]
    linarith
  exact ENNReal.ofReal_le_ofReal hα_le

/-- Rescaled rotations on `\mathbb{R}^n` (`2 ≤ n`): for every
`O ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ` and `μ > n`, the singleton-valued map
`y ↦ {μ • matrixToEuclideanCLM O y}` is `nonnegOrthant n`-increasing on
`EuclideanSpace ℝ (Fin n)` with `ENNReal.ofReal (Real.sqrt n) ≤ exactConeIncreaseBound` at every
point. -/
theorem isConeIncreasing_rescaledRotation {n : ℕ} (hn : 2 ≤ n)
    {O : Matrix (Fin n) (Fin n) ℝ} (hO : O ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {μ : ℝ} (hμ : (n : ℝ) < μ) :
    IsConeIncreasing (nonnegOrthant n) (fun y ↦ {μ • matrixToEuclideanCLM O y}) ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (Real.sqrt n) ≤
          exactConeIncreaseBound (nonnegOrthant n) (fun y ↦ {μ • matrixToEuclideanCLM O y}) x := by
  have : NeZero n := ⟨by omega⟩
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hμ_pos : 0 < μ := lt_trans hn_pos hμ
  have hO_orth : O ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hO).1
  refine ⟨fun x ↦ (exactConeIncreaseBound_orthogonal_eq n hO_orth hμ_pos x).1, fun x ↦ ?_⟩
  rw [(exactConeIncreaseBound_orthogonal_eq n hO_orth hμ_pos x).2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hdiv : Real.sqrt n < μ / Real.sqrt n := by
    rw [lt_div_iff₀ hsqrt_pos, Real.mul_self_sqrt hn_pos.le]
    exact hμ
  linarith

/-- Exact bound of `\mathbb{R}^2_+`-increase for planar rescaled rotations `μ • rot2Matrix θ`:
for every `θ : ℝ`, `0 < μ`, and `x : EuclideanSpace ℝ (Fin 2)`,
`exactConeIncreaseBound (nonnegOrthant 2) (fun y ↦ {μ • matrixToEuclideanCLM (rot2Matrix θ) y}) x =
ENNReal.ofReal (μ / Real.sqrt 2 + 1)`. -/
theorem exactConeIncreaseBound_rot2Matrix_eq (θ : ℝ) {μ : ℝ} (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    IsConeIncreasingAt (nonnegOrthant 2)
        (fun y ↦ {μ • matrixToEuclideanCLM (rot2Matrix θ) y}) x ∧
      exactConeIncreaseBound (nonnegOrthant 2)
        (fun y ↦ {μ • matrixToEuclideanCLM (rot2Matrix θ) y}) x =
        ENNReal.ofReal (μ / Real.sqrt 2 + 1) := by
  have hO : rot2Matrix θ ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp (rot2Matrix_mem_specialOrthogonalGroup θ)).1
  simpa using exactConeIncreaseBound_orthogonal_eq 2 hO hμ x

/-- The unbounded closed-valued minimum-coordinate level multifunction
`\mathcal{G}(x) = \{y \in \mathbb{R}^2 : \min(y_0, y_1) = x\}`. -/
def minCoordLevel (x : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | min (y 0) (y 1) = x}

/-- Definitional equation for `minCoordLevel`. -/
theorem minCoordLevel_def (x : ℝ) :
    minCoordLevel x = {y : EuclideanSpace ℝ (Fin 2) | min (y 0) (y 1) = x} :=
  rfl

/-- Membership characterization for `minCoordLevel`. -/
@[simp, grind =]
theorem mem_minCoordLevel_iff {x : ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ minCoordLevel x ↔ min (y 0) (y 1) = x :=
  Iff.rfl

/-- `minCoordLevel x` is nonempty for every `x : ℝ`. -/
theorem nonempty_minCoordLevel (x : ℝ) : (minCoordLevel x).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ x), by simp [minCoordLevel]⟩

/-- `minCoordLevel x` is closed in `EuclideanSpace ℝ (Fin 2)` for every `x : ℝ`. -/
theorem isClosed_minCoordLevel (x : ℝ) : IsClosed (minCoordLevel x) := by
  refine isClosed_eq ?_ continuous_const
  exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).min
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)

/-- `minCoordLevel x` is unbounded in `EuclideanSpace ℝ (Fin 2)` for every `x : ℝ`. -/
theorem not_isBounded_minCoordLevel (x : ℝ) : ¬ IsBounded (minCoordLevel x) := by
  rw [isBounded_iff_forall_norm_le]
  push Not
  intro M
  let t : ℝ := max x (|M| + 1)
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, t]
  refine ⟨y, ?_, ?_⟩
  · simp only [mem_minCoordLevel_iff, y, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact min_eq_left (le_max_left x (|M| + 1))
  · have ht : |M| + 1 ≤ y 1 := le_max_right x (|M| + 1)
    have ht_pos : 0 < |M| + 1 := by positivity
    have hy_norm : y 1 ≤ ‖y‖ := by
      have hsq : (y 1) ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (y i)) (Finset.mem_univ 1)
      exact (sq_le_sq₀ (ht_pos.le.trans ht) (norm_nonneg y)).mp hsq
    linarith [le_abs_self M]

/-- `minCoordLevel` is `nonnegOrthant 2`-increasing on `ℝ` with exact bound at least `2` at every
`x : ℝ`. -/
theorem isConeIncreasing_minCoordLevel :
    IsConeIncreasing (nonnegOrthant 2) minCoordLevel ∧
      ∀ x : ℝ, (2 : ℝ≥0∞) ≤ exactConeIncreaseBound (nonnegOrthant 2) minCoordLevel x := by
  have hwitness : ∀ x : ℝ, IsConeIncreasingWithAt (nonnegOrthant 2) minCoordLevel x 2 1 := by
    intro x
    refine ⟨by norm_num, zero_lt_one, fun r hr0 _ ↦ ?_⟩
    refine ⟨x + r, ?_, ?_⟩
    · rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_of_pos hr0]
    · intro z hz
      rw [Metric.mem_cthickening_iff] at hz ⊢
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hlt : Metric.infEDist z (minCoordLevel (x + r)) < ENNReal.ofReal (2 * r + (ε : ℝ)) := by
        refine lt_of_le_of_lt hz ?_
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (lt_add_of_pos_right _ (NNReal.coe_pos.mpr hε))
      obtain ⟨y, hy_mem, hzy⟩ := Metric.infEDist_lt_iff.mp hlt
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hzy
      let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
      let q : EuclideanSpace ℝ (Fin 2) := y - (x + r) • e
      have hq_mem : q ∈ nonnegOrthant 2 := by
        intro i
        have hmin : x + r ≤ y i := by
          rw [mem_minCoordLevel_iff] at hy_mem
          fin_cases i
          · exact hy_mem ▸ min_le_left _ _
          · exact hy_mem ▸ min_le_right _ _
        simp only [q, e, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_one]
        linarith
      have hshift : z - q - x • e ∈ Metric.closedBall (r • e) (r + (r + (ε : ℝ))) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have heq : z - q - x • e - r • e = z - y := by
          simp only [q, add_smul]
          abel
        rw [heq, ← dist_eq_norm]
        linarith
      have hthick :=
        closedBall_ones_subset_cthickening_nonnegOrthant 2 hr0.le (by positivity) hshift
      rw [Metric.mem_cthickening_iff] at hthick
      have h_le : Metric.infEDist z (minCoordLevel x + nonnegOrthant 2) ≤
          Metric.infEDist (z - q - x • e) (nonnegOrthant 2) := by
        rw [Metric.le_infEDist]
        intro p hp
        have hxe_mem : x • e ∈ minCoordLevel x := by
          simp [minCoordLevel, e]
        have hqp_mem : q + p ∈ nonnegOrthant 2 :=
          (isProperNontrivialCone_nonnegOrthant 2).add_mem hq_mem hp
        have hsum_mem : x • e + (q + p) ∈ minCoordLevel x + nonnegOrthant 2 :=
          ⟨x • e, hxe_mem, q + p, hqp_mem, rfl⟩
        calc
          Metric.infEDist z (minCoordLevel x + nonnegOrthant 2)
            ≤ edist z (x • e + (q + p)) := Metric.infEDist_le_edist_of_mem hsum_mem
          _ = edist (z - q - x • e) p := by
            rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
            congr 2; abel
      calc
        Metric.infEDist z (minCoordLevel x + nonnegOrthant 2)
          ≤ ENNReal.ofReal (r + (ε : ℝ)) := h_le.trans hthick
        _ = ENNReal.ofReal r + ε := by
          rw [ENNReal.ofReal_add hr0.le (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
  refine ⟨fun x ↦ ⟨nonempty_minCoordLevel x, 2, 1, hwitness x⟩, fun x ↦ ?_⟩
  simpa using le_exactConeIncreaseBound_of_isConeIncreasingWithAt (hwitness x)

/-- Separate corollary giving `2 ≤ exactConeIncreaseBound (nonnegOrthant 2) minCoordLevel x`. -/
theorem two_le_exactConeIncreaseBound_minCoordLevel (x : ℝ) :
    (2 : ℝ≥0∞) ≤ exactConeIncreaseBound (nonnegOrthant 2) minCoordLevel x :=
  isConeIncreasing_minCoordLevel.2 x

/-- **Additive Lipschitz perturbation stability of the metric `C`-increase property**:
if `G : X → Set Y` is metrically `C`-increasing at `x₀`, `(H x₀).Nonempty`, and `H : X → Set Y`
satisfies `IsSetLipschitzWith ℓ H` with
`ENNReal.ofReal ℓ < 1 - 1 / exactConeIncreaseBound C G x₀`, then `x ↦ G x + H x` is metrically
`C`-increasing at `x₀` with
`ENNReal.ofReal (1 - ℓ) * exactConeIncreaseBound C G x₀ ≤
  exactConeIncreaseBound C (fun x ↦ G x + H x) x₀`. -/
theorem exactConeIncreaseBound_add_ge_of_isSetLipschitzWith
    {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    {C : Set Y} {G H : X → Set Y} {x₀ : X} {ℓ : ℝ}
    (hG : IsConeIncreasingAt C G x₀) (hH₀ : (H x₀).Nonempty)
    (hH_lip : IsSetLipschitzWith ℓ H)
    (hℓ : ENNReal.ofReal ℓ < 1 - 1 / exactConeIncreaseBound C G x₀) :
    IsConeIncreasingAt C (fun x ↦ G x + H x) x₀ ∧
      ENNReal.ofReal (1 - ℓ) * exactConeIncreaseBound C G x₀ ≤
        exactConeIncreaseBound C (fun x ↦ G x + H x) x₀ := by
  set inc := exactConeIncreaseBound C G x₀
  have h1_lt_inc : 1 < inc := one_lt_exactConeIncreaseBound hG
  have hℓ_nonneg : 0 ≤ ℓ := hH_lip.1
  have hℓ_lt_one : ℓ < 1 := by
    have hlt1 : ENNReal.ofReal ℓ < 1 := lt_of_lt_of_le hℓ tsub_le_self
    rw [← ENNReal.ofReal_one] at hlt1
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hlt1
  have h1ℓ_pos : 0 < 1 - ℓ := sub_pos.mpr hℓ_lt_one
  have h_rate : ∀ α : ℝ, 1 < α → ENNReal.ofReal α < inc → 1 < (1 - ℓ) * α →
      ∀ β : ℝ, 1 < β → β < (1 - ℓ) * α →
        ∃ δ : ℝ, IsConeIncreasingWithAt C (fun x ↦ G x + H x) x₀ β δ := by
    intro α hα1 hα_lt _ β hβ1 hβ_lt
    obtain ⟨δ, hG_αδ⟩ := exists_delta_of_lt_exactConeIncreaseBound hα1 hα_lt
    refine ⟨δ, hβ1, hG_αδ.2.1, fun r hr0 hrδ ↦ ?_⟩
    obtain ⟨u, hu_ball, hu_inc⟩ := hG_αδ.2.2 r hr0 hrδ
    refine ⟨u, hu_ball, ?_⟩
    intro y hy
    have hgap : β + ℓ < α := by
      have : (1 - ℓ) * α + ℓ ≤ α := by nlinarith
      linarith
    set η : ℝ := (α - (β + ℓ)) * r / 2
    have hη_pos : 0 < η := div_pos (mul_pos (sub_pos.mpr hgap) hr0) two_pos
    have hy_lt : Metric.infEDist y (G u + H u) < ENNReal.ofReal (β * r + η) := by
      refine lt_of_le_of_lt hy ?_
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ hη_pos)
    obtain ⟨_, ⟨gu, hgu, hu_h, hhu, rfl⟩, hy_gh⟩ := Metric.infEDist_lt_iff.mp hy_lt
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hy_gh
    have hdist_u : dist u x₀ ≤ r := Metric.mem_closedBall.mp hu_ball
    have hhaus_le : Metric.infEDist hu_h (H x₀) < ENNReal.ofReal (ℓ * r + η) := by
      calc
        Metric.infEDist hu_h (H x₀)
          ≤ Metric.hausdorffEDist (H u) (H x₀) := Metric.infEDist_le_hausdorffEDist_of_mem hhu
        _ ≤ ENNReal.ofReal (ℓ * dist u x₀) := hH_lip.2 u x₀
        _ ≤ ENNReal.ofReal (ℓ * r) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdist_u hℓ_nonneg)
        _ < ENNReal.ofReal (ℓ * r + η) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ hη_pos)
    obtain ⟨h₀, hh₀, hhu_h₀⟩ := Metric.infEDist_lt_iff.mp hhaus_le
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hhu_h₀
    have hy_h0_mem : y - h₀ ∈ Metric.cthickening (α * r) (G u) := by
      refine Metric.mem_cthickening_of_dist_le (y - h₀) gu (α * r) (G u) hgu ?_
      have heq_norm : dist (y - h₀) gu ≤ dist y (gu + hu_h) + dist hu_h h₀ := by
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
        have hsplit : y - h₀ - gu = (y - (gu + hu_h)) + (hu_h - h₀) := by abel
        rw [hsplit]
        exact norm_add_le _ _
      have hsum_eq : (β * r + η) + (ℓ * r + η) = α * r := by dsimp [η]; ring
      linarith
    have hy_rhs := hu_inc hy_h0_mem
    rw [Metric.mem_cthickening_iff] at hy_rhs ⊢
    refine le_trans ?_ hy_rhs
    rw [Metric.le_infEDist]
    rintro _ ⟨g₀, hg₀, c, hc, rfl⟩
    have hmem_sum : (g₀ + h₀) + c ∈ (G x₀ + H x₀) + C :=
      ⟨g₀ + h₀, ⟨g₀, hg₀, h₀, hh₀, rfl⟩, c, hc, rfl⟩
    calc
      Metric.infEDist y ((G x₀ + H x₀) + C) ≤ edist y ((g₀ + h₀) + c) :=
        Metric.infEDist_le_edist_of_mem hmem_sum
      _ = edist (y - h₀) (g₀ + c) := by
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
        congr 2; abel
  have hinv_lt_inc : ENNReal.ofReal (1 / (1 - ℓ)) < inc := by
    by_cases hinc_top : inc = ⊤
    · rw [hinc_top]
      exact ENNReal.ofReal_lt_top
    · have hdiv_le_one : 1 / inc ≤ 1 := by
        rw [ENNReal.div_le_iff_le_mul (Or.inl (zero_lt_one.trans h1_lt_inc).ne') (Or.inl hinc_top),
          one_mul]
        exact h1_lt_inc.le
      have hadd_lt : ENNReal.ofReal ℓ + 1 / inc < 1 := by
        calc
          ENNReal.ofReal ℓ + 1 / inc < (1 - 1 / inc) + 1 / inc :=
            ENNReal.add_lt_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top hdiv_le_one) hℓ
          _ = 1 := tsub_add_cancel_of_le hdiv_le_one
      have h1_split : ENNReal.ofReal ℓ + ENNReal.ofReal (1 - ℓ) = 1 := by
        rw [← ENNReal.ofReal_add hℓ_nonneg h1ℓ_pos.le, add_sub_cancel, ENNReal.ofReal_one]
      have hdiv_lt : 1 / inc < ENNReal.ofReal (1 - ℓ) := by
        have hlt_sum : ENNReal.ofReal ℓ + 1 / inc < ENNReal.ofReal ℓ + ENNReal.ofReal (1 - ℓ) :=
          h1_split ▸ hadd_lt
        exact lt_of_add_lt_add_left hlt_sum
      have h1_lt_prod : 1 < ENNReal.ofReal (1 - ℓ) * inc :=
        (ENNReal.div_lt_iff (Or.inl (zero_lt_one.trans h1_lt_inc).ne') (Or.inl hinc_top)).mp hdiv_lt
      have h_ofReal_pos : ENNReal.ofReal (1 - ℓ) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr h1ℓ_pos).ne'
      rw [ENNReal.ofReal_div_of_pos h1ℓ_pos, ENNReal.ofReal_one]
      exact (ENNReal.div_lt_iff (Or.inl h_ofReal_pos) (Or.inl ENNReal.ofReal_ne_top)).mpr
        (by simpa [mul_comm] using h1_lt_prod)
  have hGH_ne : (G x₀ + H x₀).Nonempty := hG.1.add hH₀
  have hbound :
      ENNReal.ofReal (1 - ℓ) * inc ≤ exactConeIncreaseBound C (fun x ↦ G x + H x) x₀ := by
    have hsup_α : ∀ α : ℝ, 1 / (1 - ℓ) < α → ENNReal.ofReal α < inc →
        ENNReal.ofReal ((1 - ℓ) * α) ≤ exactConeIncreaseBound C (fun x ↦ G x + H x) x₀ := by
      intro α hα_gt hα_lt
      have hα1 : 1 < α := by
        have : 1 ≤ 1 / (1 - ℓ) := (one_le_div h1ℓ_pos).mpr (by linarith)
        linarith
      have hprod_gt : 1 < (1 - ℓ) * α := (div_lt_iff₀' h1ℓ_pos).mp hα_gt
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      set η : ℝ := min ((ε : ℝ)) (((1 - ℓ) * α - 1) / 2)
      have hη_pos : 0 < η := lt_min (NNReal.coe_pos.mpr hε) (by linarith)
      set β : ℝ := (1 - ℓ) * α - η
      have hβ1 : 1 < β := by
        have : η ≤ ((1 - ℓ) * α - 1) / 2 := min_le_right _ _
        dsimp [β]; linarith
      have hβ_lt : β < (1 - ℓ) * α := by dsimp [β]; linarith
      obtain ⟨δ, hβδ⟩ := h_rate α hα1 hα_lt hprod_gt β hβ1 hβ_lt
      have hβ_le := le_exactConeIncreaseBound_of_isConeIncreasingWithAt hβδ
      have hη_le : η ≤ (ε : ℝ) := min_le_left _ _
      calc
        ENNReal.ofReal ((1 - ℓ) * α)
          = ENNReal.ofReal (β + η) := by dsimp [β]; ring_nf
        _ = ENNReal.ofReal β + ENNReal.ofReal η :=
          ENNReal.ofReal_add (zero_lt_one.trans hβ1).le hη_pos.le
        _ ≤ exactConeIncreaseBound C (fun x ↦ G x + H x) x₀ + ENNReal.ofReal (ε : ℝ) :=
          add_le_add hβ_le (ENNReal.ofReal_le_ofReal hη_le)
        _ = exactConeIncreaseBound C (fun x ↦ G x + H x) x₀ + ε := by
          rw [ENNReal.ofReal_coe_nnreal]
    by_cases hinc_top : inc = ⊤
    · rw [hinc_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr h1ℓ_pos).ne']
      refine le_of_forall_lt fun b hb ↦ ?_
      have hb_ne : b ≠ ⊤ := hb.ne
      let α : ℝ := max (1 / (1 - ℓ) + 1) ((b.toReal + 1) / (1 - ℓ))
      have hα_gt : 1 / (1 - ℓ) < α := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
      have hα_lt : ENNReal.ofReal α < inc := hinc_top ▸ ENNReal.ofReal_lt_top
      have hle := hsup_α α hα_gt hα_lt
      have hb_lt : b < ENNReal.ofReal ((1 - ℓ) * α) := by
        rw [← ENNReal.ofReal_toReal hb_ne]
        refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
        have hmax : (b.toReal + 1) / (1 - ℓ) ≤ α := le_max_right _ _
        have hmul := (div_le_iff₀' h1ℓ_pos).mp hmax
        linarith
      exact lt_of_lt_of_le hb_lt hle
    · have hinc_pos : 0 < inc.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans h1_lt_inc).ne' hinc_top
      have hinv_lt_real : 1 / (1 - ℓ) < inc.toReal := by
        rw [← ENNReal.ofReal_toReal hinc_top] at hinv_lt_inc
        exact (ENNReal.ofReal_lt_ofReal_iff hinc_pos).mp hinv_lt_inc
      rw [← ENNReal.ofReal_toReal hinc_top, ← ENNReal.ofReal_mul h1ℓ_pos.le]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      set η : ℝ := min ((ε : ℝ) / (1 - ℓ)) ((inc.toReal - 1 / (1 - ℓ)) / 2)
      have hη_pos : 0 < η := lt_min (div_pos (NNReal.coe_pos.mpr hε) h1ℓ_pos) (by linarith)
      set α : ℝ := inc.toReal - η
      have hα_gt : 1 / (1 - ℓ) < α := by
        have : η ≤ (inc.toReal - 1 / (1 - ℓ)) / 2 := min_le_right _ _
        dsimp [α]; linarith
      have hα_lt : ENNReal.ofReal α < inc := by
        rw [← ENNReal.ofReal_toReal hinc_top]
        exact (ENNReal.ofReal_lt_ofReal_iff hinc_pos).mpr (by dsimp [α]; linarith)
      have hle := hsup_α α hα_gt hα_lt
      have h1ℓ_η : (1 - ℓ) * η ≤ (ε : ℝ) := by
        have : η ≤ (ε : ℝ) / (1 - ℓ) := min_le_left _ _
        exact (le_div_iff₀' h1ℓ_pos).mp this
      have hα_pos : 0 ≤ (1 - ℓ) * α :=
        mul_nonneg h1ℓ_pos.le ((div_pos one_pos h1ℓ_pos).trans hα_gt).le
      calc
        ENNReal.ofReal ((1 - ℓ) * inc.toReal)
          = ENNReal.ofReal ((1 - ℓ) * α + (1 - ℓ) * η) := by dsimp [α]; ring_nf
        _ = ENNReal.ofReal ((1 - ℓ) * α) + ENNReal.ofReal ((1 - ℓ) * η) :=
          ENNReal.ofReal_add hα_pos (mul_nonneg h1ℓ_pos.le hη_pos.le)
        _ ≤ exactConeIncreaseBound C (fun x ↦ G x + H x) x₀ + ENNReal.ofReal (ε : ℝ) :=
          add_le_add hle (ENNReal.ofReal_le_ofReal h1ℓ_η)
        _ = exactConeIncreaseBound C (fun x ↦ G x + H x) x₀ + ε := by
          rw [ENNReal.ofReal_coe_nnreal]
  have h1_lt_GH : 1 < exactConeIncreaseBound C (fun x ↦ G x + H x) x₀ := by
    have h1_lt_lhs : 1 < ENNReal.ofReal (1 - ℓ) * inc := by
      have h_pos : ENNReal.ofReal (1 - ℓ) ≠ 0 := (ENNReal.ofReal_pos.mpr h1ℓ_pos).ne'
      rw [ENNReal.ofReal_div_of_pos h1ℓ_pos, ENNReal.ofReal_one] at hinv_lt_inc
      have := (ENNReal.div_lt_iff (Or.inl h_pos) (Or.inl ENNReal.ofReal_ne_top)).mp hinv_lt_inc
      simpa [mul_comm] using this
    exact lt_of_lt_of_le h1_lt_lhs hbound
  exact ⟨isConeIncreasingAt_of_one_lt_exactConeIncreaseBound hGH_ne h1_lt_GH, hbound⟩

/-- Convenience projection of `exactConeIncreaseBound_add_ge_of_isSetLipschitzWith` asserting
`IsConeIncreasingAt C (fun x ↦ G x + H x) x₀`. -/
theorem isConeIncreasingAt_add_of_isSetLipschitzWith
    {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    {C : Set Y} {G H : X → Set Y} {x₀ : X} {ℓ : ℝ}
    (hG : IsConeIncreasingAt C G x₀) (hH₀ : (H x₀).Nonempty)
    (hH_lip : IsSetLipschitzWith ℓ H)
    (hℓ : ENNReal.ofReal ℓ < 1 - 1 / exactConeIncreaseBound C G x₀) :
    IsConeIncreasingAt C (fun x ↦ G x + H x) x₀ :=
  (exactConeIncreaseBound_add_ge_of_isSetLipschitzWith hG hH₀ hH_lip hℓ).1

end ExamplesAndPerturbation

/-! ### 3. Set-Valued Cone Concavity -/

section ConeConcavity

variable {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]

/-- A set-valued mapping `G : X → Set Y` between real modules is *`C`-concave on `S ⊆ X`* if
`G (t • x₁ + (1 - t) • x₂) ⊆ t • G x₁ + (1 - t) • G x₂ + C` for all `x₁, x₂ ∈ S` and
`t ∈ [0, 1]`. -/
def IsConeConcaveOn (C : Set Y) (G : X → Set Y) (S : Set X) : Prop :=
  ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    G (t • x₁ + (1 - t) • x₂) ⊆ t • G x₁ + (1 - t) • G x₂ + C

/-- Definitional equation for `IsConeConcaveOn`. -/
theorem isConeConcaveOn_def (C : Set Y) (G : X → Set Y) (S : Set X) :
    IsConeConcaveOn C G S =
      (∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        G (t • x₁ + (1 - t) • x₂) ⊆ t • G x₁ + (1 - t) • G x₂ + C) :=
  rfl

/-- Unfolding equivalence for `IsConeConcaveOn`. -/
@[simp, grind =]
theorem isConeConcaveOn_iff {C : Set Y} {G : X → Set Y} {S : Set X} :
    IsConeConcaveOn C G S ↔
      ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        G (t • x₁ + (1 - t) • x₂) ⊆ t • G x₁ + (1 - t) • G x₂ + C :=
  Iff.rfl

/-- Restriction of `IsConeConcaveOn` to a smaller subset `S₁ ⊆ S₂`. -/
theorem IsConeConcaveOn.mono {C : Set Y} {G : X → Set Y} {S₁ S₂ : Set X}
    (h : IsConeConcaveOn C G S₂) (hsub : S₁ ⊆ S₂) :
    IsConeConcaveOn C G S₁ :=
  fun x₁ hx₁ x₂ hx₂ t ht0 ht1 ↦ h x₁ (hsub hx₁) x₂ (hsub hx₂) t ht0 ht1

/-- Global *`C`-concavity* of a set-valued mapping `G : X → Set Y` on `X`. -/
def IsConeConcave (C : Set Y) (G : X → Set Y) : Prop :=
  ∀ x₁ x₂ : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    G (t • x₁ + (1 - t) • x₂) ⊆ t • G x₁ + (1 - t) • G x₂ + C

/-- Definitional equation for `IsConeConcave`. -/
theorem isConeConcave_def (C : Set Y) (G : X → Set Y) :
    IsConeConcave C G =
      (∀ x₁ x₂ : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        G (t • x₁ + (1 - t) • x₂) ⊆ t • G x₁ + (1 - t) • G x₂ + C) :=
  rfl

/-- Unfolding equivalence for `IsConeConcave`. -/
@[simp, grind =]
theorem isConeConcave_iff {C : Set Y} {G : X → Set Y} :
    IsConeConcave C G ↔
      ∀ x₁ x₂ : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        G (t • x₁ + (1 - t) • x₂) ⊆ t • G x₁ + (1 - t) • G x₂ + C :=
  Iff.rfl

/-- `IsConeConcaveOn C G univ` is equivalent to `IsConeConcave C G`. -/
theorem isConeConcaveOn_univ_iff {C : Set Y} {G : X → Set Y} :
    IsConeConcaveOn C G univ ↔ IsConeConcave C G := by
  simp

/-- Global `IsConeConcave C G` implies `IsConeConcaveOn C G S` on every subset `S ⊆ X`. -/
theorem IsConeConcave.isConeConcaveOn {C : Set Y} {G : X → Set Y}
    (h : IsConeConcave C G) (S : Set X) :
    IsConeConcaveOn C G S :=
  fun x₁ _ x₂ _ t ht0 ht1 ↦ h x₁ x₂ t ht0 ht1

end ConeConcavity

end Papers.arxiv_2405_01123
