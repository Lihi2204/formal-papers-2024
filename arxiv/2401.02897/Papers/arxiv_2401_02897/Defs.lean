module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Core Definitions, Duality, and Outlier Counts for Two-Line Classification

This module establishes the planar geometry carriers, outlier counts, general-position
standing assumptions, and point-line duality for *Robust Bichromatic Classification using Two
Lines* (`arXiv:2401.02897`, Sections 1–2).

## Main definitions

- `Line`, `HalfPlane`, `Strip`, `SingleWedge`, `DoubleWedge`: genuine planar regions in `ℝ × ℝ`.
- `dualLine`, `dualPoint`: standard point-line duality `p = (a, b) ↦ y = ax - b`.
- `redOutliers`, `blueOutliers`, `kR`, `kB`, `kTotal`: outlier sets via topological `interior`.
- `GeneralPosition`: standing assumption from Section 2 (distinct coordinates, no 3 collinear).

## Main results

- Topological `interior` and `IsClosed` characterizations for halfplanes, strips, single wedges,
  and double wedges.
- Duality incidence, halfplane-side, and bowtie segment-crossing equivalences.
-/

public section

namespace Papers.arxiv_2401_02897

/-! ### Classical Boolean Decision Helper -/

/-- Decides a proposition as a `Bool` using classical choice, without exporting any
`noncomputable Decidable` typeclass instance. -/
noncomputable def decProp (P : Prop) : Bool :=
  @decide P (Classical.propDecidable P)

/-- `decProp P = true` if and only if `P` holds. -/
@[simp]
theorem decProp_eq_true (P : Prop) : decProp P = true ↔ P := by
  simp [decProp]

/-- `decProp P = false` if and only if `¬ P` holds. -/
@[simp]
theorem decProp_eq_false (P : Prop) : decProp P = false ↔ ¬ P := by
  simp [decProp]

/-! ### Planar Lines and Halfplanes -/

/-- A line in the Euclidean plane `ℝ × ℝ`, either non-vertical `y = slope * x + intercept`
or vertical `x = xCoord`. -/
inductive Line where
  /-- Non-vertical line `y = slope * x + intercept`. -/
  | nonVert (slope intercept : ℝ) : Line
  /-- Vertical line `x = xCoord`. -/
  | vert (xCoord : ℝ) : Line

/-- The set of points on a line `ℓ` in `ℝ × ℝ`. -/
@[expose]
def Line.locus : Line → Set (ℝ × ℝ)
  | .nonVert a b => {p | p.2 = a * p.1 + b}
  | .vert c => {p | p.1 = c}

/-- Locus of a non-vertical line `y = a * x + b`. -/
theorem Line.locus_nonVert (a b : ℝ) : (Line.nonVert a b).locus = {p | p.2 = a * p.1 + b} := rfl

/-- Locus of a vertical line `x = c`. -/
theorem Line.locus_vert (c : ℝ) : (Line.vert c).locus = {p | p.1 = c} := rfl

/-- Membership in the locus of a non-vertical line. -/
theorem Line.mem_locus_nonVert (a b : ℝ) (p : ℝ × ℝ) :
    p ∈ (Line.nonVert a b).locus ↔ p.2 = a * p.1 + b := Iff.rfl

/-- Membership in the locus of a vertical line. -/
theorem Line.mem_locus_vert (c : ℝ) (p : ℝ × ℝ) : p ∈ (Line.vert c).locus ↔ p.1 = c := Iff.rfl

/-- The closed upper halfplane `ℓ⁺` (or right halfplane `x ≥ c` if `ℓ` is vertical). -/
@[expose]
def Line.upperHalf : Line → Set (ℝ × ℝ)
  | .nonVert a b => {p | a * p.1 + b ≤ p.2}
  | .vert c => {p | c ≤ p.1}

/-- Closed upper halfplane of a non-vertical line. -/
theorem Line.upperHalf_nonVert (a b : ℝ) :
    (Line.nonVert a b).upperHalf = {p | a * p.1 + b ≤ p.2} := rfl

/-- Closed right halfplane of a vertical line. -/
theorem Line.upperHalf_vert (c : ℝ) : (Line.vert c).upperHalf = {p | c ≤ p.1} := rfl

/-- Membership in the closed upper halfplane of a non-vertical line. -/
theorem Line.mem_upperHalf_nonVert (a b : ℝ) (p : ℝ × ℝ) :
    p ∈ (Line.nonVert a b).upperHalf ↔ a * p.1 + b ≤ p.2 := Iff.rfl

/-- Membership in the closed right halfplane of a vertical line. -/
theorem Line.mem_upperHalf_vert (c : ℝ) (p : ℝ × ℝ) :
    p ∈ (Line.vert c).upperHalf ↔ c ≤ p.1 := Iff.rfl

/-- The closed lower halfplane `ℓ⁻` (or left halfplane `x ≤ c` if `ℓ` is vertical). -/
@[expose]
def Line.lowerHalf : Line → Set (ℝ × ℝ)
  | .nonVert a b => {p | p.2 ≤ a * p.1 + b}
  | .vert c => {p | p.1 ≤ c}

/-- Closed lower halfplane of a non-vertical line. -/
theorem Line.lowerHalf_nonVert (a b : ℝ) :
    (Line.nonVert a b).lowerHalf = {p | p.2 ≤ a * p.1 + b} := rfl

/-- Closed left halfplane of a vertical line. -/
theorem Line.lowerHalf_vert (c : ℝ) : (Line.vert c).lowerHalf = {p | p.1 ≤ c} := rfl

/-- Membership in the closed lower halfplane of a non-vertical line. -/
theorem Line.mem_lowerHalf_nonVert (a b : ℝ) (p : ℝ × ℝ) :
    p ∈ (Line.nonVert a b).lowerHalf ↔ p.2 ≤ a * p.1 + b := Iff.rfl

/-- Membership in the closed left halfplane of a vertical line. -/
theorem Line.mem_lowerHalf_vert (c : ℝ) (p : ℝ × ℝ) :
    p ∈ (Line.vert c).lowerHalf ↔ p.1 ≤ c := Iff.rfl

/-- The open upper halfplane `int(ℓ⁺)` (or open right halfplane `x > c` if `ℓ` is vertical). -/
@[expose]
def Line.openUpperHalf : Line → Set (ℝ × ℝ)
  | .nonVert a b => {p | a * p.1 + b < p.2}
  | .vert c => {p | c < p.1}

/-- Open upper halfplane of a non-vertical line. -/
theorem Line.openUpperHalf_nonVert (a b : ℝ) :
    (Line.nonVert a b).openUpperHalf = {p | a * p.1 + b < p.2} := rfl

/-- Open right halfplane of a vertical line. -/
theorem Line.openUpperHalf_vert (c : ℝ) : (Line.vert c).openUpperHalf = {p | c < p.1} := rfl

/-- Membership in the open upper halfplane of a non-vertical line. -/
theorem Line.mem_openUpperHalf_nonVert (a b : ℝ) (p : ℝ × ℝ) :
    p ∈ (Line.nonVert a b).openUpperHalf ↔ a * p.1 + b < p.2 := Iff.rfl

/-- Membership in the open right halfplane of a vertical line. -/
theorem Line.mem_openUpperHalf_vert (c : ℝ) (p : ℝ × ℝ) :
    p ∈ (Line.vert c).openUpperHalf ↔ c < p.1 := Iff.rfl

/-- The open lower halfplane `int(ℓ⁻)` (or open left halfplane `x < c` if `ℓ` is vertical). -/
@[expose]
def Line.openLowerHalf : Line → Set (ℝ × ℝ)
  | .nonVert a b => {p | p.2 < a * p.1 + b}
  | .vert c => {p | p.1 < c}

/-- Open lower halfplane of a non-vertical line. -/
theorem Line.openLowerHalf_nonVert (a b : ℝ) :
    (Line.nonVert a b).openLowerHalf = {p | p.2 < a * p.1 + b} := rfl

/-- Open left halfplane of a vertical line. -/
theorem Line.openLowerHalf_vert (c : ℝ) : (Line.vert c).openLowerHalf = {p | p.1 < c} := rfl

/-- Membership in the open lower halfplane of a non-vertical line. -/
theorem Line.mem_openLowerHalf_nonVert (a b : ℝ) (p : ℝ × ℝ) :
    p ∈ (Line.nonVert a b).openLowerHalf ↔ p.2 < a * p.1 + b := Iff.rfl

/-- Membership in the open left halfplane of a vertical line. -/
theorem Line.mem_openLowerHalf_vert (c : ℝ) (p : ℝ × ℝ) :
    p ∈ (Line.vert c).openLowerHalf ↔ p.1 < c := Iff.rfl

/-- The extended slope of a line in `WithBot ℝ`, assigning `⊥` (`-∞`) to vertical lines so that
`ℓ⁺` transitions continuously from `x ≥ c` to `y ≥ a * x + b` as the slope increases from `-∞`. -/
@[expose]
def Line.slopeVal : Line → WithBot ℝ
  | .nonVert a _ => (a : WithBot ℝ)
  | .vert _ => ⊥

/-- Extended slope of a non-vertical line. -/
@[simp]
theorem Line.slopeVal_nonVert (a b : ℝ) : (Line.nonVert a b).slopeVal = (a : WithBot ℝ) := rfl

/-- Extended slope of a vertical line. -/
@[simp]
theorem Line.slopeVal_vert (c : ℝ) : (Line.vert c).slopeVal = ⊥ := rfl

/-- Predicate stating that `ℓ₁` and `ℓ₂` are parallel with `ℓ₁` below (or left of) `ℓ₂`. -/
@[expose]
def Line.BelowParallel : Line → Line → Prop
  | .nonVert a₁ b₁, .nonVert a₂ b₂ => a₁ = a₂ ∧ b₁ ≤ b₂
  | .vert c₁, .vert c₂ => c₁ ≤ c₂
  | _, _ => False

/-- Parallel-below characterization for two non-vertical lines. -/
theorem Line.belowParallel_nonVert_nonVert (a₁ b₁ a₂ b₂ : ℝ) :
    Line.BelowParallel (.nonVert a₁ b₁) (.nonVert a₂ b₂) ↔ a₁ = a₂ ∧ b₁ ≤ b₂ := Iff.rfl

/-- Parallel-below characterization for two vertical lines. -/
@[simp]
theorem Line.belowParallel_vert_vert (c₁ c₂ : ℝ) :
    Line.BelowParallel (.vert c₁) (.vert c₂) ↔ c₁ ≤ c₂ := Iff.rfl

/-- A non-vertical line is never parallel to a vertical line. -/
@[simp]
theorem Line.belowParallel_nonVert_vert (a b c : ℝ) :
    Line.BelowParallel (.nonVert a b) (.vert c) ↔ False := Iff.rfl

/-- A vertical line is never parallel to a non-vertical line. -/
@[simp]
theorem Line.belowParallel_vert_nonVert (c a b : ℝ) :
    Line.BelowParallel (.vert c) (.nonVert a b) ↔ False := Iff.rfl

/-- Predicate stating that a line is non-vertical. -/
@[expose]
def Line.IsNonVert : Line → Prop
  | .nonVert _ _ => True
  | .vert _ => False

/-- Non-vertical lines satisfy `Line.IsNonVert`. -/
@[simp]
theorem Line.isNonVert_nonVert (a b : ℝ) : (Line.nonVert a b).IsNonVert ↔ True := Iff.rfl

/-- Vertical lines do not satisfy `Line.IsNonVert`. -/
@[simp]
theorem Line.isNonVert_vert (c : ℝ) : (Line.vert c).IsNonVert ↔ False := Iff.rfl

/-- Evaluates the affine function `x ↦ a * x + b` of a non-vertical line. -/
@[expose]
def lineEval (a b x : ℝ) : ℝ := a * x + b

/-- The unique line through two points `p, q ∈ ℝ × ℝ` (returning `Line.vert p.1` when
`p.1 = q.1`). -/
noncomputable def lineThrough (p q : ℝ × ℝ) : Line :=
  if decProp (p.1 = q.1) then
    .vert p.1
  else
    let a := (q.2 - p.2) / (q.1 - p.1)
    .nonVert a (p.2 - a * p.1)

/-- `lineThrough p q` is non-vertical whenever `p.1 ≠ q.1`. -/
theorem lineThrough_eq_nonVert {p q : ℝ × ℝ} (hx : p.1 ≠ q.1) :
    lineThrough p q =
      .nonVert ((q.2 - p.2) / (q.1 - p.1))
        (p.2 - (q.2 - p.2) / (q.1 - p.1) * p.1) := by
  simp [lineThrough, hx]

/-- `p` lies on `lineThrough p q`. -/
theorem mem_lineThrough_left (p q : ℝ × ℝ) : p ∈ (lineThrough p q).locus := by
  by_cases hx : p.1 = q.1
  · simp [lineThrough, hx, Line.locus]
  · rw [lineThrough_eq_nonVert hx]
    simp [Line.locus]

/-- `q` lies on `lineThrough p q`. -/
theorem mem_lineThrough_right (p q : ℝ × ℝ) : q ∈ (lineThrough p q).locus := by
  by_cases hx : p.1 = q.1
  · simp [lineThrough, hx, Line.locus]
  · rw [lineThrough_eq_nonVert hx]
    have hne : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    simp only [Line.locus, Set.mem_ofPred_eq]
    field_simp [hne]
    ring

/-- The signed vertical residual `p.2 - (a * p.1 + b)` (or `p.1 - c` for vertical lines). -/
@[expose]
def Line.signedVal : Line → ℝ × ℝ → ℝ
  | .nonVert a b, p => p.2 - (a * p.1 + b)
  | .vert c, p => p.1 - c

/-- Signed value of a non-vertical line at `p`. -/
@[simp]
theorem Line.signedVal_nonVert (a b : ℝ) (p : ℝ × ℝ) :
    (Line.nonVert a b).signedVal p = p.2 - (a * p.1 + b) := rfl

/-- Signed value of a vertical line at `p`. -/
@[simp]
theorem Line.signedVal_vert (c : ℝ) (p : ℝ × ℝ) :
    (Line.vert c).signedVal p = p.1 - c := rfl

/-- Continuity of `Line.signedVal ℓ`. -/
@[fun_prop]
theorem Line.continuous_signedVal (ℓ : Line) : Continuous ℓ.signedVal := by
  cases ℓ with
  | nonVert a b =>
    unfold Line.signedVal
    fun_prop
  | vert c =>
    unfold Line.signedVal
    fun_prop

/-- `p ∈ ℓ.upperHalf` iff `0 ≤ ℓ.signedVal p`. -/
theorem Line.mem_upperHalf_iff_signedVal (ℓ : Line) (p : ℝ × ℝ) :
    p ∈ ℓ.upperHalf ↔ 0 ≤ ℓ.signedVal p := by
  cases ℓ <;> simp [Line.upperHalf, Line.signedVal]

/-- `p ∈ ℓ.lowerHalf` iff `ℓ.signedVal p ≤ 0`. -/
theorem Line.mem_lowerHalf_iff_signedVal (ℓ : Line) (p : ℝ × ℝ) :
    p ∈ ℓ.lowerHalf ↔ ℓ.signedVal p ≤ 0 := by
  cases ℓ <;> simp [Line.lowerHalf, Line.signedVal]

/-- `p ∈ ℓ.openUpperHalf` iff `0 < ℓ.signedVal p`. -/
theorem Line.mem_openUpperHalf_iff_signedVal (ℓ : Line) (p : ℝ × ℝ) :
    p ∈ ℓ.openUpperHalf ↔ 0 < ℓ.signedVal p := by
  cases ℓ <;> simp [Line.openUpperHalf, Line.signedVal]

/-- `p ∈ ℓ.openLowerHalf` iff `ℓ.signedVal p < 0`. -/
theorem Line.mem_openLowerHalf_iff_signedVal (ℓ : Line) (p : ℝ × ℝ) :
    p ∈ ℓ.openLowerHalf ↔ ℓ.signedVal p < 0 := by
  cases ℓ <;> simp [Line.openLowerHalf, Line.signedVal]

/-- `p ∈ ℓ.locus` iff `ℓ.signedVal p = 0`. -/
theorem Line.mem_locus_iff_signedVal (ℓ : Line) (p : ℝ × ℝ) :
    p ∈ ℓ.locus ↔ ℓ.signedVal p = 0 := by
  cases ℓ <;> simp [Line.locus, Line.signedVal, sub_eq_zero]

/-- `ℓ.upperHalf` is closed in `ℝ × ℝ`. -/
theorem Line.isClosed_upperHalf (ℓ : Line) : IsClosed ℓ.upperHalf := by
  have h : ℓ.upperHalf = ℓ.signedVal ⁻¹' Set.Ici 0 := by
    ext p; exact ℓ.mem_upperHalf_iff_signedVal p
  rw [h]
  exact isClosed_Ici.preimage ℓ.continuous_signedVal

/-- `ℓ.lowerHalf` is closed in `ℝ × ℝ`. -/
theorem Line.isClosed_lowerHalf (ℓ : Line) : IsClosed ℓ.lowerHalf := by
  have h : ℓ.lowerHalf = ℓ.signedVal ⁻¹' Set.Iic 0 := by
    ext p; exact ℓ.mem_lowerHalf_iff_signedVal p
  rw [h]
  exact isClosed_Iic.preimage ℓ.continuous_signedVal

/-- `ℓ.openUpperHalf` is open in `ℝ × ℝ`. -/
theorem Line.isOpen_openUpperHalf (ℓ : Line) : IsOpen ℓ.openUpperHalf := by
  have h : ℓ.openUpperHalf = ℓ.signedVal ⁻¹' Set.Ioi 0 := by
    ext p; exact ℓ.mem_openUpperHalf_iff_signedVal p
  rw [h]
  exact isOpen_Ioi.preimage ℓ.continuous_signedVal

/-- `ℓ.openLowerHalf` is open in `ℝ × ℝ`. -/
theorem Line.isOpen_openLowerHalf (ℓ : Line) : IsOpen ℓ.openLowerHalf := by
  have h : ℓ.openLowerHalf = ℓ.signedVal ⁻¹' Set.Iio 0 := by
    ext p; exact ℓ.mem_openLowerHalf_iff_signedVal p
  rw [h]
  exact isOpen_Iio.preimage ℓ.continuous_signedVal

/-- `ℓ.openUpperHalf` is a subset of `ℓ.upperHalf`. -/
theorem Line.openUpperHalf_subset_upperHalf (ℓ : Line) : ℓ.openUpperHalf ⊆ ℓ.upperHalf := by
  intro p hp
  rw [ℓ.mem_upperHalf_iff_signedVal]
  rw [ℓ.mem_openUpperHalf_iff_signedVal] at hp
  exact le_of_lt hp

/-- `ℓ.openLowerHalf` is a subset of `ℓ.lowerHalf`. -/
theorem Line.openLowerHalf_subset_lowerHalf (ℓ : Line) : ℓ.openLowerHalf ⊆ ℓ.lowerHalf := by
  intro p hp
  rw [ℓ.mem_lowerHalf_iff_signedVal]
  rw [ℓ.mem_openLowerHalf_iff_signedVal] at hp
  exact le_of_lt hp

/-- The topological interior of `ℓ.upperHalf` is `ℓ.openUpperHalf`. -/
theorem Line.interior_upperHalf (ℓ : Line) : interior ℓ.upperHalf = ℓ.openUpperHalf := by
  apply Set.Subset.antisymm
  · intro p hp
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
    rcases hp with ⟨ε, hε, hball⟩
    rw [ℓ.mem_openUpperHalf_iff_signedVal]
    cases ℓ with
    | nonVert a b =>
      have hmem : (p.1, p.2 - ε / 2) ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, Prod.dist_eq]
        simp only [dist_self, Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos (half_pos hε), max_eq_right (le_of_lt (half_pos hε))]
        linarith
      have hle := hball hmem
      simp only [Line.upperHalf, Set.mem_ofPred_eq] at hle
      simp only [Line.signedVal]
      linarith
    | vert c =>
      have hmem : (p.1 - ε / 2, p.2) ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, Prod.dist_eq]
        simp only [dist_self, Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos (half_pos hε), max_eq_left (le_of_lt (half_pos hε))]
        linarith
      have hle := hball hmem
      simp only [Line.upperHalf, Set.mem_ofPred_eq] at hle
      simp only [Line.signedVal]
      linarith
  · exact interior_maximal ℓ.openUpperHalf_subset_upperHalf ℓ.isOpen_openUpperHalf

/-- The topological interior of `ℓ.lowerHalf` is `ℓ.openLowerHalf`. -/
theorem Line.interior_lowerHalf (ℓ : Line) : interior ℓ.lowerHalf = ℓ.openLowerHalf := by
  apply Set.Subset.antisymm
  · intro p hp
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
    rcases hp with ⟨ε, hε, hball⟩
    rw [ℓ.mem_openLowerHalf_iff_signedVal]
    cases ℓ with
    | nonVert a b =>
      have hmem : (p.1, p.2 + ε / 2) ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, Prod.dist_eq]
        simp only [dist_self, Real.dist_eq, add_sub_cancel_left,
          abs_of_pos (half_pos hε), max_eq_right (le_of_lt (half_pos hε))]
        linarith
      have hle := hball hmem
      simp only [Line.lowerHalf, Set.mem_ofPred_eq] at hle
      simp only [Line.signedVal]
      linarith
    | vert c =>
      have hmem : (p.1 + ε / 2, p.2) ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, Prod.dist_eq]
        simp only [dist_self, Real.dist_eq, add_sub_cancel_left,
          abs_of_pos (half_pos hε), max_eq_left (le_of_lt (half_pos hε))]
        linarith
      have hle := hball hmem
      simp only [Line.lowerHalf, Set.mem_ofPred_eq] at hle
      simp only [Line.signedVal]
      linarith
  · exact interior_maximal ℓ.openLowerHalf_subset_lowerHalf ℓ.isOpen_openLowerHalf

/-- The complement of `ℓ.upperHalf` is `ℓ.openLowerHalf`. -/
theorem Line.compl_upperHalf (ℓ : Line) : ℓ.upperHalfᶜ = ℓ.openLowerHalf := by
  ext p
  simp [Line.mem_upperHalf_iff_signedVal, Line.mem_openLowerHalf_iff_signedVal]

/-- The complement of `ℓ.lowerHalf` is `ℓ.openUpperHalf`. -/
theorem Line.compl_lowerHalf (ℓ : Line) : ℓ.lowerHalfᶜ = ℓ.openUpperHalf := by
  ext p
  simp [Line.mem_lowerHalf_iff_signedVal, Line.mem_openUpperHalf_iff_signedVal]

/-! ### Classification Regions: Halfplanes, Strips, Single Wedges, and Double Wedges -/

/-- Side of a halfplane classifier (`upper` = `ℓ⁺`, `lower` = `ℓ⁻`). -/
inductive HalfSide where
  /-- Upper (or right, if vertical) closed halfplane `ℓ⁺`. -/
  | upper
  /-- Lower (or left, if vertical) closed halfplane `ℓ⁻`. -/
  | lower
  deriving DecidableEq, Repr

/-- A halfplane classifier bounded by a single line. -/
@[ext]
structure HalfPlane where
  /-- Bounding line `ℓ`. -/
  line : Line
  /-- Chosen side of `ℓ`. -/
  side : HalfSide

/-- The planar region `W_B` of a `HalfPlane`. -/
@[expose]
def HalfPlane.region (H : HalfPlane) : Set (ℝ × ℝ) :=
  match H.side with
  | .upper => H.line.upperHalf
  | .lower => H.line.lowerHalf

/-- Region of an upper halfplane. -/
@[simp]
theorem HalfPlane.region_upper (ℓ : Line) :
    (HalfPlane.mk ℓ .upper).region = ℓ.upperHalf := rfl

/-- Region of a lower halfplane. -/
@[simp]
theorem HalfPlane.region_lower (ℓ : Line) :
    (HalfPlane.mk ℓ .lower).region = ℓ.lowerHalf := rfl

/-- Region of a halfplane when `H.side = .upper`. -/
theorem HalfPlane.region_of_upper {H : HalfPlane} (h : H.side = .upper) :
    H.region = H.line.upperHalf := by cases H; cases h; rfl

/-- Region of a halfplane when `H.side = .lower`. -/
theorem HalfPlane.region_of_lower {H : HalfPlane} (h : H.side = .lower) :
    H.region = H.line.lowerHalf := by cases H; cases h; rfl

/-- `HalfPlane.region` is closed. -/
theorem HalfPlane.isClosed_region (H : HalfPlane) : IsClosed H.region := by
  cases h : H.side <;> simp [HalfPlane.region, h, Line.isClosed_upperHalf, Line.isClosed_lowerHalf]

/-- Interior of a `HalfPlane.region`. -/
theorem HalfPlane.interior_region (H : HalfPlane) :
    interior H.region = match H.side with
      | .upper => H.line.openUpperHalf
      | .lower => H.line.openLowerHalf := by
  cases h : H.side <;>
    simp [HalfPlane.region, h, Line.interior_upperHalf, Line.interior_lowerHalf]

/-- A strip bounded by two parallel lines `lower` and `upper` with `lower` below/left of `upper`. -/
@[ext]
structure Strip where
  /-- Lower (or left, if vertical) bounding line `ℓ₁`. -/
  lower : Line
  /-- Upper (or right, if vertical) bounding line `ℓ₂`. -/
  upper : Line
  /-- `lower` and `upper` are parallel with `lower` below/left of `upper`. -/
  belowParallel : lower.BelowParallel upper

/-- The planar region `W_B = ℓ₁⁺ ∩ ℓ₂⁻` of a `Strip`. -/
@[expose]
def Strip.region (S : Strip) : Set (ℝ × ℝ) :=
  S.lower.upperHalf ∩ S.upper.lowerHalf

/-- Intersection characterization of `Strip.region`. -/
theorem Strip.region_eq_inter (S : Strip) :
    S.region = S.lower.upperHalf ∩ S.upper.lowerHalf := rfl

/-- `Strip.region` is closed. -/
theorem Strip.isClosed_region (S : Strip) : IsClosed S.region :=
  S.lower.isClosed_upperHalf.inter S.upper.isClosed_lowerHalf

/-- Interior of a `Strip.region`. -/
theorem Strip.interior_region (S : Strip) :
    interior S.region = S.lower.openUpperHalf ∩ S.upper.openLowerHalf := by
  rw [Strip.region, interior_inter, S.lower.interior_upperHalf, S.upper.interior_lowerHalf]

/-- The four wedge quadrants induced by two lines `ℓ₁, ℓ₂` with `slope(ℓ₁) < slope(ℓ₂)`. -/
inductive WedgeDir where
  /-- `North(ℓ₁, ℓ₂) = ℓ₁⁺ ∩ ℓ₂⁺`. -/
  | north
  /-- `East(ℓ₁, ℓ₂) = ℓ₁⁺ ∩ ℓ₂⁻`. -/
  | east
  /-- `South(ℓ₁, ℓ₂) = ℓ₁⁻ ∩ ℓ₂⁻`. -/
  | south
  /-- `West(ℓ₁, ℓ₂) = ℓ₁⁻ ∩ ℓ₂⁺`. -/
  | west
  deriving DecidableEq, Repr

/-- `North(ℓ₁, ℓ₂) = ℓ₁⁺ ∩ ℓ₂⁺`. -/
@[expose]
def northRegion (ℓ₁ ℓ₂ : Line) : Set (ℝ × ℝ) := ℓ₁.upperHalf ∩ ℓ₂.upperHalf

/-- Intersection formula for `northRegion`. -/
theorem northRegion_eq_inter (ℓ₁ ℓ₂ : Line) :
    northRegion ℓ₁ ℓ₂ = ℓ₁.upperHalf ∩ ℓ₂.upperHalf := rfl

/-- `East(ℓ₁, ℓ₂) = ℓ₁⁺ ∩ ℓ₂⁻`. -/
@[expose]
def eastRegion (ℓ₁ ℓ₂ : Line) : Set (ℝ × ℝ) := ℓ₁.upperHalf ∩ ℓ₂.lowerHalf

/-- Intersection formula for `eastRegion`. -/
theorem eastRegion_eq_inter (ℓ₁ ℓ₂ : Line) :
    eastRegion ℓ₁ ℓ₂ = ℓ₁.upperHalf ∩ ℓ₂.lowerHalf := rfl

/-- `South(ℓ₁, ℓ₂) = ℓ₁⁻ ∩ ℓ₂⁻`. -/
@[expose]
def southRegion (ℓ₁ ℓ₂ : Line) : Set (ℝ × ℝ) := ℓ₁.lowerHalf ∩ ℓ₂.lowerHalf

/-- Intersection formula for `southRegion`. -/
theorem southRegion_eq_inter (ℓ₁ ℓ₂ : Line) :
    southRegion ℓ₁ ℓ₂ = ℓ₁.lowerHalf ∩ ℓ₂.lowerHalf := rfl

/-- `West(ℓ₁, ℓ₂) = ℓ₁⁻ ∩ ℓ₂⁺`. -/
@[expose]
def westRegion (ℓ₁ ℓ₂ : Line) : Set (ℝ × ℝ) := ℓ₁.lowerHalf ∩ ℓ₂.upperHalf

/-- Intersection formula for `westRegion`. -/
theorem westRegion_eq_inter (ℓ₁ ℓ₂ : Line) :
    westRegion ℓ₁ ℓ₂ = ℓ₁.lowerHalf ∩ ℓ₂.upperHalf := rfl

/-- A single wedge defined by two intersecting lines `line1`, `line2` with
`line1.slopeVal < line2.slopeVal` and a direction `dir ∈ {North, East, South, West}`. -/
@[ext]
structure SingleWedge where
  /-- First bounding line `ℓ₁` (smaller slope). -/
  line1 : Line
  /-- Second bounding line `ℓ₂` (larger slope). -/
  line2 : Line
  /-- `slope(ℓ₁) < slope(ℓ₂)`. -/
  slope_lt : line1.slopeVal < line2.slopeVal
  /-- Selected quadrant among `North`, `East`, `South`, `West`. -/
  dir : WedgeDir

/-- The planar region `W_B` of a `SingleWedge`. -/
@[expose]
def SingleWedge.region (W : SingleWedge) : Set (ℝ × ℝ) :=
  match W.dir with
  | .north => northRegion W.line1 W.line2
  | .east => eastRegion W.line1 W.line2
  | .south => southRegion W.line1 W.line2
  | .west => westRegion W.line1 W.line2

/-- Region of a `.north` single wedge constructor. -/
@[simp]
theorem SingleWedge.region_north (ℓ₁ ℓ₂ : Line) (h : ℓ₁.slopeVal < ℓ₂.slopeVal) :
    (SingleWedge.mk ℓ₁ ℓ₂ h .north).region = northRegion ℓ₁ ℓ₂ := rfl

/-- Region of an `.east` single wedge constructor. -/
@[simp]
theorem SingleWedge.region_east (ℓ₁ ℓ₂ : Line) (h : ℓ₁.slopeVal < ℓ₂.slopeVal) :
    (SingleWedge.mk ℓ₁ ℓ₂ h .east).region = eastRegion ℓ₁ ℓ₂ := rfl

/-- Region of a `.south` single wedge constructor. -/
@[simp]
theorem SingleWedge.region_south (ℓ₁ ℓ₂ : Line) (h : ℓ₁.slopeVal < ℓ₂.slopeVal) :
    (SingleWedge.mk ℓ₁ ℓ₂ h .south).region = southRegion ℓ₁ ℓ₂ := rfl

/-- Region of a `.west` single wedge constructor. -/
@[simp]
theorem SingleWedge.region_west (ℓ₁ ℓ₂ : Line) (h : ℓ₁.slopeVal < ℓ₂.slopeVal) :
    (SingleWedge.mk ℓ₁ ℓ₂ h .west).region = westRegion ℓ₁ ℓ₂ := rfl

/-- Region of a `.north` single wedge. -/
theorem SingleWedge.region_of_north {W : SingleWedge} (h : W.dir = .north) :
    W.region = northRegion W.line1 W.line2 := by cases W; cases h; rfl

/-- Region of an `.east` single wedge. -/
theorem SingleWedge.region_of_east {W : SingleWedge} (h : W.dir = .east) :
    W.region = eastRegion W.line1 W.line2 := by cases W; cases h; rfl

/-- Region of a `.south` single wedge. -/
theorem SingleWedge.region_of_south {W : SingleWedge} (h : W.dir = .south) :
    W.region = southRegion W.line1 W.line2 := by cases W; cases h; rfl

/-- Region of a `.west` single wedge. -/
theorem SingleWedge.region_of_west {W : SingleWedge} (h : W.dir = .west) :
    W.region = westRegion W.line1 W.line2 := by cases W; cases h; rfl

/-- `SingleWedge.region` is closed. -/
theorem SingleWedge.isClosed_region (W : SingleWedge) : IsClosed W.region := by
  cases h : W.dir <;>
    simp only [SingleWedge.region, h, northRegion, eastRegion, southRegion, westRegion]
  · exact W.line1.isClosed_upperHalf.inter W.line2.isClosed_upperHalf
  · exact W.line1.isClosed_upperHalf.inter W.line2.isClosed_lowerHalf
  · exact W.line1.isClosed_lowerHalf.inter W.line2.isClosed_lowerHalf
  · exact W.line1.isClosed_lowerHalf.inter W.line2.isClosed_upperHalf

/-- Interior of a `SingleWedge.region`. -/
theorem SingleWedge.interior_region (W : SingleWedge) :
    interior W.region = match W.dir with
      | .north => W.line1.openUpperHalf ∩ W.line2.openUpperHalf
      | .east => W.line1.openUpperHalf ∩ W.line2.openLowerHalf
      | .south => W.line1.openLowerHalf ∩ W.line2.openLowerHalf
      | .west => W.line1.openLowerHalf ∩ W.line2.openUpperHalf := by
  cases h : W.dir <;>
    simp only [SingleWedge.region, h, northRegion, eastRegion, southRegion, westRegion,
      interior_inter, Line.interior_upperHalf, Line.interior_lowerHalf]

/-- Type of a double wedge: `bowtie` (`East ∪ West`) or `hourglass` (`North ∪ South`). -/
inductive DoubleWedgeKind where
  /-- Bowtie double wedge `East(ℓ₁, ℓ₂) ∪ West(ℓ₁, ℓ₂)` (contains no vertical line when
  both lines are non-vertical). -/
  | bowtie
  /-- Hourglass double wedge `North(ℓ₁, ℓ₂) ∪ South(ℓ₁, ℓ₂)` (contains a vertical line). -/
  | hourglass
  deriving DecidableEq, Repr

/-- A double wedge defined by two intersecting lines `line1`, `line2` with
`line1.slopeVal < line2.slopeVal` and a kind (`bowtie` or `hourglass`). -/
@[ext]
structure DoubleWedge where
  /-- First bounding line `ℓ₁` (smaller slope). -/
  line1 : Line
  /-- Second bounding line `ℓ₂` (larger slope). -/
  line2 : Line
  /-- `slope(ℓ₁) < slope(ℓ₂)`. -/
  slope_lt : line1.slopeVal < line2.slopeVal
  /-- `bowtie` (`East ∪ West`) or `hourglass` (`North ∪ South`). -/
  kind : DoubleWedgeKind

/-- The planar region `W_B` of a `DoubleWedge`. -/
@[expose]
def DoubleWedge.region (W : DoubleWedge) : Set (ℝ × ℝ) :=
  match W.kind with
  | .bowtie => eastRegion W.line1 W.line2 ∪ westRegion W.line1 W.line2
  | .hourglass => northRegion W.line1 W.line2 ∪ southRegion W.line1 W.line2

/-- Region of a `.bowtie` double wedge constructor. -/
@[simp]
theorem DoubleWedge.region_bowtie (ℓ₁ ℓ₂ : Line) (h : ℓ₁.slopeVal < ℓ₂.slopeVal) :
    (DoubleWedge.mk ℓ₁ ℓ₂ h .bowtie).region = eastRegion ℓ₁ ℓ₂ ∪ westRegion ℓ₁ ℓ₂ := rfl

/-- Region of an `.hourglass` double wedge constructor. -/
@[simp]
theorem DoubleWedge.region_hourglass (ℓ₁ ℓ₂ : Line) (h : ℓ₁.slopeVal < ℓ₂.slopeVal) :
    (DoubleWedge.mk ℓ₁ ℓ₂ h .hourglass).region = northRegion ℓ₁ ℓ₂ ∪ southRegion ℓ₁ ℓ₂ := rfl

/-- Region of a `.bowtie` double wedge. -/
theorem DoubleWedge.region_of_bowtie {W : DoubleWedge} (h : W.kind = .bowtie) :
    W.region = eastRegion W.line1 W.line2 ∪ westRegion W.line1 W.line2 := by
  cases W; cases h; rfl

/-- Region of an `.hourglass` double wedge. -/
theorem DoubleWedge.region_of_hourglass {W : DoubleWedge} (h : W.kind = .hourglass) :
    W.region = northRegion W.line1 W.line2 ∪ southRegion W.line1 W.line2 := by
  cases W; cases h; rfl

/-- `DoubleWedge.region` is closed. -/
theorem DoubleWedge.isClosed_region (W : DoubleWedge) : IsClosed W.region := by
  cases h : W.kind <;>
    simp only [DoubleWedge.region, h, northRegion, eastRegion, southRegion, westRegion]
  · exact (W.line1.isClosed_upperHalf.inter W.line2.isClosed_lowerHalf).union
      (W.line1.isClosed_lowerHalf.inter W.line2.isClosed_upperHalf)
  · exact (W.line1.isClosed_upperHalf.inter W.line2.isClosed_upperHalf).union
      (W.line1.isClosed_lowerHalf.inter W.line2.isClosed_lowerHalf)

/-- Helper: if `ℓ₁.slopeVal < ℓ₂.slopeVal` and `ℓ₁.signedVal p = 0`, then in every neighborhood
of `p` there are points with strictly prescribed signs on `ℓ₁` and `ℓ₂`. -/
private lemma exists_nearby_sign_pair {ℓ₁ ℓ₂ : Line} (hlt : ℓ₁.slopeVal < ℓ₂.slopeVal)
    (p : ℝ × ℝ) (s₁ s₂ : ℝ) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ Metric.ball p ε,
      (ℓ₁.signedVal p = 0 → 0 < s₁ * ℓ₁.signedVal q) ∧
      (ℓ₂.signedVal p = 0 → 0 < s₂ * ℓ₂.signedVal q) ∧
      (ℓ₁.signedVal p ≠ 0 → 0 < ℓ₁.signedVal p * ℓ₁.signedVal q) ∧
      (ℓ₂.signedVal p ≠ 0 → 0 < ℓ₂.signedVal p * ℓ₂.signedVal q) := by
  cases ℓ₁ with
  | vert c₁ =>
    cases ℓ₂ with
    | vert c₂ => simp [Line.slopeVal] at hlt
    | nonVert a₂ b₂ =>
      -- Choose a small displacement `(dx, dy)` in `Metric.ball 0 ε`.
      -- `signedVal (vert c₁) (p + d) = signedVal p + dx`.
      -- `signedVal (nonVert a₂ b₂) (p + d) = signedVal p + dy - a₂ * dx`.
      let r₁ : ℝ := if ℓ₁_z : p.1 - c₁ = 0 then (if 0 < s₁ then 1 else -1)
        else (if 0 < p.1 - c₁ then 1 else -1)
      let r₂ : ℝ := if ℓ₂_z : p.2 - (a₂ * p.1 + b₂) = 0 then (if 0 < s₂ then 1 else -1)
        else (if 0 < p.2 - (a₂ * p.1 + b₂) then 1 else -1)
      let M : ℝ := |a₂| + 2
      have hM : 0 < M := by positivity
      let δ : ℝ := ε / (2 * M)
      have hδ : 0 < δ := by positivity
      let dx : ℝ := δ * r₁
      let dy : ℝ := (a₂ * r₁ + r₂) * δ
      refine ⟨(p.1 + dx, p.2 + dy), ?_, ?_, ?_, ?_, ?_⟩
      · rw [Metric.mem_ball, Prod.dist_eq]
        have hr₁ : |r₁| = 1 := by simp only [r₁]; split_ifs <;> norm_num
        have hr₂ : |r₂| = 1 := by simp only [r₂]; split_ifs <;> norm_num
        have hdx : dist (p.1 + dx) p.1 < ε := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδ, hr₁, mul_one]
          have : 1 < 2 * M := by linarith [abs_nonneg a₂]
          exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
        have hdy : dist (p.2 + dy) p.2 < ε := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
          have htri : |a₂ * r₁ + r₂| ≤ |a₂| + 1 := by
            calc |a₂ * r₁ + r₂| ≤ |a₂ * r₁| + |r₂| := abs_add_le _ _
              _ = |a₂| * |r₁| + |r₂| := by rw [abs_mul]
              _ = |a₂| + 1 := by rw [hr₁, hr₂, mul_one]
          have h1 : |a₂ * r₁ + r₂| * δ ≤ (|a₂| + 1) * δ :=
            mul_le_mul_of_nonneg_right htri (le_of_lt hδ)
          have h2 : (|a₂| + 1) * (ε / (2 * M)) < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            have : |a₂| + 1 < 2 * M := by linarith [abs_nonneg a₂]
            nlinarith
          exact lt_of_le_of_lt h1 h2
        exact max_lt hdx hdy
      · intro hz
        simp only [Line.signedVal] at hz ⊢
        have hval : p.1 + dx - c₁ = δ * r₁ := by linarith
        rw [hval]
        simp only [r₁, hz, ↓reduceDIte]
        split_ifs with h
        · nlinarith
        · have : s₁ < 0 := lt_of_le_of_ne (not_lt.mp h) hs₁
          nlinarith
      · intro hz
        simp only [Line.signedVal] at hz ⊢
        have hval : p.2 + dy - (a₂ * (p.1 + dx) + b₂) = r₂ * δ := by
          dsimp only [dx, dy]; linarith
        rw [hval]
        simp only [r₂, hz, ↓reduceDIte]
        split_ifs with h
        · nlinarith
        · have : s₂ < 0 := lt_of_le_of_ne (not_lt.mp h) hs₂
          nlinarith
      · intro hnz
        simp only [Line.signedVal] at hnz ⊢
        have hval : p.1 + dx - c₁ = (p.1 - c₁) + δ * r₁ := by ring
        rw [hval]
        simp only [r₁, hnz, ↓reduceDIte]
        split_ifs with h
        · nlinarith
        · have : p.1 - c₁ < 0 := lt_of_le_of_ne (not_lt.mp h) hnz
          nlinarith
      · intro hnz
        simp only [Line.signedVal] at hnz ⊢
        have hval : p.2 + dy - (a₂ * (p.1 + dx) + b₂) = (p.2 - (a₂ * p.1 + b₂)) + r₂ * δ := by
          dsimp only [dx, dy]; ring
        rw [hval]
        simp only [r₂, hnz, ↓reduceDIte]
        split_ifs with h
        · nlinarith
        · have : p.2 - (a₂ * p.1 + b₂) < 0 := lt_of_le_of_ne (not_lt.mp h) hnz
          nlinarith
  | nonVert a₁ b₁ =>
    cases ℓ₂ with
    | vert c₂ => simp [Line.slopeVal] at hlt
    | nonVert a₂ b₂ =>
      have ha : a₁ < a₂ := WithBot.coe_lt_coe.mp hlt
      have hdiff : 0 < a₂ - a₁ := sub_pos.mpr ha
      let r₁ : ℝ := if p.2 - (a₁ * p.1 + b₁) = 0 then (if 0 < s₁ then 1 else -1)
        else (if 0 < p.2 - (a₁ * p.1 + b₁) then 1 else -1)
      let r₂ : ℝ := if p.2 - (a₂ * p.1 + b₂) = 0 then (if 0 < s₂ then 1 else -1)
        else (if 0 < p.2 - (a₂ * p.1 + b₂) then 1 else -1)
      -- Solve `dy - a₁ * dx = r₁ * δ` and `dy - a₂ * dx = r₂ * δ`:
      -- `(a₂ - a₁) * dx = (r₁ - r₂) * δ`, `dy = (a₂ * r₁ - a₁ * r₂) / (a₂ - a₁) * δ`.
      let vx : ℝ := (r₁ - r₂) / (a₂ - a₁)
      let vy : ℝ := (a₂ * r₁ - a₁ * r₂) / (a₂ - a₁)
      let M : ℝ := |vx| + |vy| + 1
      have hM : 0 < M := by positivity
      let δ : ℝ := ε / (2 * M)
      have hδ : 0 < δ := by positivity
      refine ⟨(p.1 + vx * δ, p.2 + vy * δ), ?_, ?_, ?_, ?_, ?_⟩
      · rw [Metric.mem_ball, Prod.dist_eq]
        have hdx : dist (p.1 + vx * δ) p.1 < ε := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
          have hltM : |vx| < 2 * M := by linarith [abs_nonneg vx, abs_nonneg vy]
          rw [show |vx| * (ε / (2 * M)) = |vx| * ε / (2 * M) by ring,
            div_lt_iff₀ (by positivity)]
          nlinarith
        have hdy : dist (p.2 + vy * δ) p.2 < ε := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
          have hltM : |vy| < 2 * M := by linarith [abs_nonneg vx, abs_nonneg vy]
          rw [show |vy| * (ε / (2 * M)) = |vy| * ε / (2 * M) by ring,
            div_lt_iff₀ (by positivity)]
          nlinarith
        exact max_lt hdx hdy
      · intro hz
        simp only [Line.signedVal] at hz ⊢
        have hval : p.2 + vy * δ - (a₁ * (p.1 + vx * δ) + b₁) = r₁ * δ := by
          dsimp only [vx, vy]
          have hne : a₂ - a₁ ≠ 0 := ne_of_gt hdiff
          field_simp [hne]
          nlinarith
        rw [hval]
        simp only [r₁, hz, ↓reduceIte]
        split_ifs with h
        · nlinarith
        · have : s₁ < 0 := lt_of_le_of_ne (not_lt.mp h) hs₁
          nlinarith
      · intro hz
        simp only [Line.signedVal] at hz ⊢
        have hval : p.2 + vy * δ - (a₂ * (p.1 + vx * δ) + b₂) = r₂ * δ := by
          dsimp only [vx, vy]
          have hne : a₂ - a₁ ≠ 0 := ne_of_gt hdiff
          field_simp [hne]
          nlinarith
        rw [hval]
        simp only [r₂, hz, ↓reduceIte]
        split_ifs with h
        · nlinarith
        · have : s₂ < 0 := lt_of_le_of_ne (not_lt.mp h) hs₂
          nlinarith
      · intro hnz
        simp only [Line.signedVal] at hnz ⊢
        have hval : p.2 + vy * δ - (a₁ * (p.1 + vx * δ) + b₁) =
            (p.2 - (a₁ * p.1 + b₁)) + r₁ * δ := by
          dsimp only [vx, vy]
          have hne : a₂ - a₁ ≠ 0 := ne_of_gt hdiff
          field_simp [hne]
          ring
        rw [hval]
        simp only [r₁, hnz, ↓reduceIte]
        split_ifs with h
        · nlinarith
        · have : p.2 - (a₁ * p.1 + b₁) < 0 := lt_of_le_of_ne (not_lt.mp h) hnz
          nlinarith
      · intro hnz
        simp only [Line.signedVal] at hnz ⊢
        have hval : p.2 + vy * δ - (a₂ * (p.1 + vx * δ) + b₂) =
            (p.2 - (a₂ * p.1 + b₂)) + r₂ * δ := by
          dsimp only [vx, vy]
          have hne : a₂ - a₁ ≠ 0 := ne_of_gt hdiff
          field_simp [hne]
          ring
        rw [hval]
        simp only [r₂, hnz, ↓reduceIte]
        split_ifs with h
        · nlinarith
        · have : p.2 - (a₂ * p.1 + b₂) < 0 := lt_of_le_of_ne (not_lt.mp h) hnz
          nlinarith

/-- Interior of a `DoubleWedge.region`: strictly inside either opposing open quadrant, with
no points on either bounding line `ℓ₁ ∪ ℓ₂`. -/
theorem DoubleWedge.interior_region (W : DoubleWedge) :
    interior W.region = match W.kind with
      | .bowtie =>
          (W.line1.openUpperHalf ∩ W.line2.openLowerHalf) ∪
          (W.line1.openLowerHalf ∩ W.line2.openUpperHalf)
      | .hourglass =>
          (W.line1.openUpperHalf ∩ W.line2.openUpperHalf) ∪
          (W.line1.openLowerHalf ∩ W.line2.openLowerHalf) := by
  cases hk : W.kind with
  | bowtie =>
    apply Set.Subset.antisymm
    · intro p hp
      have hmem := interior_subset hp
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
      rcases hp with ⟨ε, hε, hball⟩
      simp only [DoubleWedge.region, hk, eastRegion, westRegion, Set.mem_union, Set.mem_inter_iff,
        Line.mem_upperHalf_iff_signedVal, Line.mem_lowerHalf_iff_signedVal] at hmem
      by_cases hz₁ : W.line1.signedVal p = 0
      · -- Perturb into `North` (both > 0) or `South` (both < 0) to contradict `hball`.
        let s₂ : ℝ := if W.line2.signedVal p < 0 then -1 else 1
        have hs₂ : s₂ ≠ 0 := by dsimp only [s₂]; split_ifs <;> norm_num
        obtain ⟨q, hq, h1, h2, _, h4⟩ :=
          exists_nearby_sign_pair W.slope_lt p s₂ s₂ hs₂ hs₂ hε
        have hq1 : 0 < s₂ * W.line1.signedVal q := h1 hz₁
        have hq2 : 0 < s₂ * W.line2.signedVal q := by
          by_cases hz₂ : W.line2.signedVal p = 0
          · exact h2 hz₂
          · have hpq := h4 hz₂
            dsimp only [s₂] at hq1 ⊢
            split_ifs with hlt
            · nlinarith
            · have : 0 < W.line2.signedVal p := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hz₂)
              nlinarith
        have hqmem := hball hq
        simp only [DoubleWedge.region, hk, eastRegion, westRegion, Set.mem_union, Set.mem_inter_iff,
          Line.mem_upperHalf_iff_signedVal, Line.mem_lowerHalf_iff_signedVal] at hqmem
        dsimp only [s₂] at hq1 hq2
        split_ifs at hq1 hq2 <;> rcases hqmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> linarith
      · by_cases hz₂ : W.line2.signedVal p = 0
        · let s₁ : ℝ := if W.line1.signedVal p < 0 then -1 else 1
          have hs₁ : s₁ ≠ 0 := by dsimp only [s₁]; split_ifs <;> norm_num
          obtain ⟨q, hq, _, h2, h3, _⟩ :=
            exists_nearby_sign_pair W.slope_lt p s₁ s₁ hs₁ hs₁ hε
          have hq2 : 0 < s₁ * W.line2.signedVal q := h2 hz₂
          have hq1 : 0 < s₁ * W.line1.signedVal q := by
            have hpq := h3 hz₁
            dsimp only [s₁] at hq2 ⊢
            split_ifs with hlt
            · nlinarith
            · have : 0 < W.line1.signedVal p := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hz₁)
              nlinarith
          have hqmem := hball hq
          simp only [DoubleWedge.region, hk, eastRegion, westRegion, Set.mem_union,
            Set.mem_inter_iff, Line.mem_upperHalf_iff_signedVal,
            Line.mem_lowerHalf_iff_signedVal] at hqmem
          dsimp only [s₁] at hq1 hq2
          split_ifs at hq1 hq2 <;> rcases hqmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> linarith
        · simp only [Set.mem_union, Set.mem_inter_iff, Line.mem_openUpperHalf_iff_signedVal,
            Line.mem_openLowerHalf_iff_signedVal]
          rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨lt_of_le_of_ne h1 (Ne.symm hz₁), lt_of_le_of_ne h2 hz₂⟩
          · exact Or.inr ⟨lt_of_le_of_ne h1 hz₁, lt_of_le_of_ne h2 (Ne.symm hz₂)⟩
    · apply interior_maximal
      · intro p hp
        simp only [DoubleWedge.region, hk, eastRegion, westRegion]
        rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨W.line1.openUpperHalf_subset_upperHalf h1,
            W.line2.openLowerHalf_subset_lowerHalf h2⟩
        · exact Or.inr ⟨W.line1.openLowerHalf_subset_lowerHalf h1,
            W.line2.openUpperHalf_subset_upperHalf h2⟩
      · exact (W.line1.isOpen_openUpperHalf.inter W.line2.isOpen_openLowerHalf).union
          (W.line1.isOpen_openLowerHalf.inter W.line2.isOpen_openUpperHalf)
  | hourglass =>
    apply Set.Subset.antisymm
    · intro p hp
      have hmem := interior_subset hp
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
      rcases hp with ⟨ε, hε, hball⟩
      simp only [DoubleWedge.region, hk, northRegion, southRegion, Set.mem_union, Set.mem_inter_iff,
        Line.mem_upperHalf_iff_signedVal, Line.mem_lowerHalf_iff_signedVal] at hmem
      by_cases hz₁ : W.line1.signedVal p = 0
      · let s₂ : ℝ := if W.line2.signedVal p < 0 then -1 else 1
        have hs₂ : s₂ ≠ 0 := by dsimp only [s₂]; split_ifs <;> norm_num
        obtain ⟨q, hq, h1, h2, _, h4⟩ :=
          exists_nearby_sign_pair W.slope_lt p (-s₂) s₂ (neg_ne_zero.mpr hs₂) hs₂ hε
        have hq1 : 0 < (-s₂) * W.line1.signedVal q := h1 hz₁
        have hq2 : 0 < s₂ * W.line2.signedVal q := by
          by_cases hz₂ : W.line2.signedVal p = 0
          · exact h2 hz₂
          · have hpq := h4 hz₂
            dsimp only [s₂] at hq1 ⊢
            split_ifs with hlt
            · nlinarith
            · have : 0 < W.line2.signedVal p := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hz₂)
              nlinarith
        have hqmem := hball hq
        simp only [DoubleWedge.region, hk, northRegion, southRegion, Set.mem_union,
          Set.mem_inter_iff, Line.mem_upperHalf_iff_signedVal,
          Line.mem_lowerHalf_iff_signedVal] at hqmem
        dsimp only [s₂] at hq1 hq2
        split_ifs at hq1 hq2 <;> rcases hqmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> linarith
      · by_cases hz₂ : W.line2.signedVal p = 0
        · let s₁ : ℝ := if W.line1.signedVal p < 0 then -1 else 1
          have hs₁ : s₁ ≠ 0 := by dsimp only [s₁]; split_ifs <;> norm_num
          obtain ⟨q, hq, _, h2, h3, _⟩ :=
            exists_nearby_sign_pair W.slope_lt p s₁ (-s₁) hs₁ (neg_ne_zero.mpr hs₁) hε
          have hq2 : 0 < (-s₁) * W.line2.signedVal q := h2 hz₂
          have hq1 : 0 < s₁ * W.line1.signedVal q := by
            have hpq := h3 hz₁
            dsimp only [s₁] at hq2 ⊢
            split_ifs with hlt
            · nlinarith
            · have : 0 < W.line1.signedVal p := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hz₁)
              nlinarith
          have hqmem := hball hq
          simp only [DoubleWedge.region, hk, northRegion, southRegion, Set.mem_union,
            Set.mem_inter_iff, Line.mem_upperHalf_iff_signedVal,
            Line.mem_lowerHalf_iff_signedVal] at hqmem
          dsimp only [s₁] at hq1 hq2
          split_ifs at hq1 hq2 <;> rcases hqmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> linarith
        · simp only [Set.mem_union, Set.mem_inter_iff, Line.mem_openUpperHalf_iff_signedVal,
            Line.mem_openLowerHalf_iff_signedVal]
          rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨lt_of_le_of_ne h1 (Ne.symm hz₁), lt_of_le_of_ne h2 (Ne.symm hz₂)⟩
          · exact Or.inr ⟨lt_of_le_of_ne h1 hz₁, lt_of_le_of_ne h2 hz₂⟩
    · apply interior_maximal
      · intro p hp
        simp only [DoubleWedge.region, hk, northRegion, southRegion]
        rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨W.line1.openUpperHalf_subset_upperHalf h1,
            W.line2.openUpperHalf_subset_upperHalf h2⟩
        · exact Or.inr ⟨W.line1.openLowerHalf_subset_lowerHalf h1,
            W.line2.openLowerHalf_subset_lowerHalf h2⟩
      · exact (W.line1.isOpen_openUpperHalf.inter W.line2.isOpen_openUpperHalf).union
          (W.line1.isOpen_openLowerHalf.inter W.line2.isOpen_openLowerHalf)

/-! ### Outlier Sets, Counts, and General Position -/

/-- The set `E_R = R ∩ int(W_B)` of red outliers for a classification region `W_B`. -/
noncomputable def redOutliers (R : Finset (ℝ × ℝ)) (W : Set (ℝ × ℝ)) : Finset (ℝ × ℝ) :=
  R.filter (fun r ↦ decProp (r ∈ interior W))

/-- The set `E_B = B ∩ int(R^2 \ W_B)` of blue outliers for a classification region `W_B`. -/
noncomputable def blueOutliers (B : Finset (ℝ × ℝ)) (W : Set (ℝ × ℝ)) : Finset (ℝ × ℝ) :=
  B.filter (fun b ↦ decProp (b ∈ interior Wᶜ))

/-- The combined set `E = E_R ∪ E_B` of all outliers for `W_B`. -/
noncomputable def allOutliers (B R : Finset (ℝ × ℝ)) (W : Set (ℝ × ℝ)) : Finset (ℝ × ℝ) :=
  redOutliers R W ∪ blueOutliers B W

/-- Number `k_R = |E_R|` of red outliers. -/
noncomputable def kR (R : Finset (ℝ × ℝ)) (W : Set (ℝ × ℝ)) : ℕ :=
  (redOutliers R W).card

/-- Number `k_B = |E_B|` of blue outliers. -/
noncomputable def kB (B : Finset (ℝ × ℝ)) (W : Set (ℝ × ℝ)) : ℕ :=
  (blueOutliers B W).card

/-- Total number `k = k_R + k_B` of outliers. -/
noncomputable def kTotal (B R : Finset (ℝ × ℝ)) (W : Set (ℝ × ℝ)) : ℕ :=
  kR R W + kB B W

/-- Membership characterization for `redOutliers`. -/
theorem mem_redOutliers {R : Finset (ℝ × ℝ)} {W : Set (ℝ × ℝ)} {r : ℝ × ℝ} :
    r ∈ redOutliers R W ↔ r ∈ R ∧ r ∈ interior W := by
  simp [redOutliers]

/-- Membership characterization for `blueOutliers`. -/
theorem mem_blueOutliers {B : Finset (ℝ × ℝ)} {W : Set (ℝ × ℝ)} {b : ℝ × ℝ} :
    b ∈ blueOutliers B W ↔ b ∈ B ∧ b ∈ interior Wᶜ := by
  simp [blueOutliers]

/-- Membership characterization for `allOutliers`. -/
theorem mem_allOutliers {B R : Finset (ℝ × ℝ)} {W : Set (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ allOutliers B R W ↔ p ∈ redOutliers R W ∨ p ∈ blueOutliers B W := by
  simp [allOutliers]

/-- For any closed region `W`, `b ∈ blueOutliers B W` iff `b ∈ B ∧ b ∉ W`. -/
theorem mem_blueOutliers_of_isClosed {B : Finset (ℝ × ℝ)} {W : Set (ℝ × ℝ)}
    (hW : IsClosed W) {b : ℝ × ℝ} :
    b ∈ blueOutliers B W ↔ b ∈ B ∧ b ∉ W := by
  rw [mem_blueOutliers, hW.isOpen_compl.interior_eq]
  rfl

/-- For any closed region `W`, `kB B W = 0` iff every blue point belongs to `W`. -/
theorem kB_eq_zero_iff_of_isClosed {B : Finset (ℝ × ℝ)} {W : Set (ℝ × ℝ)} (hW : IsClosed W) :
    kB B W = 0 ↔ ∀ b ∈ B, b ∈ W := by
  simp only [kB, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    mem_blueOutliers_of_isClosed hW, not_and, not_not]

/-- `kR R W = 0` iff no red point lies in `interior W`. -/
theorem kR_eq_zero_iff {R : Finset (ℝ × ℝ)} {W : Set (ℝ × ℝ)} :
    kR R W = 0 ↔ ∀ r ∈ R, r ∉ interior W := by
  simp only [kR, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, mem_redOutliers, not_and]

/-- Monotonicity of `kR` and `kB` when outlier sets shrink. -/
theorem kR_le_of_subset {R : Finset (ℝ × ℝ)} {W₁ W₂ : Set (ℝ × ℝ)}
    (h : redOutliers R W₁ ⊆ redOutliers R W₂) : kR R W₁ ≤ kR R W₂ :=
  Finset.card_le_card h

/-- Monotonicity of `kB` when blue outlier sets shrink. -/
theorem kB_le_of_subset {B : Finset (ℝ × ℝ)} {W₁ W₂ : Set (ℝ × ℝ)}
    (h : blueOutliers B W₁ ⊆ blueOutliers B W₂) : kB B W₁ ≤ kB B W₂ :=
  Finset.card_le_card h

/-- `kR` as the cardinality of `redOutliers`. -/
theorem kR_eq_card (R : Finset (ℝ × ℝ)) (W : Set (ℝ × ℝ)) :
    kR R W = (redOutliers R W).card := by simp [kR]

/-- `kB` as the cardinality of `blueOutliers`. -/
theorem kB_eq_card (B : Finset (ℝ × ℝ)) (W : Set (ℝ × ℝ)) :
    kB B W = (blueOutliers B W).card := by simp [kB]

/-- `kTotal` as `kR + kB`. -/
theorem kTotal_eq (B R : Finset (ℝ × ℝ)) (W : Set (ℝ × ℝ)) :
    kTotal B R W = kR R W + kB B W := by simp [kTotal]

/-- No red outliers when `R = ∅`. -/
@[simp]
theorem kR_empty (W : Set (ℝ × ℝ)) : kR ∅ W = 0 := by
  simp [kR, redOutliers]

/-- No blue outliers when `B = ∅`. -/
@[simp]
theorem kB_empty (W : Set (ℝ × ℝ)) : kB ∅ W = 0 := by
  simp [kB, blueOutliers]

/-- `kR R W` plus the number of correctly classified red points equals `R.card`. -/
theorem kR_add_correct_eq_card (R : Finset (ℝ × ℝ)) (W : Set (ℝ × ℝ)) :
    kR R W + (R.filter (fun r ↦ decProp (r ∉ interior W))).card = R.card := by
  unfold kR redOutliers
  have hdisj : Disjoint (R.filter (fun r ↦ decProp (r ∈ interior W)))
      (R.filter (fun r ↦ decProp (r ∉ interior W))) := by
    rw [Finset.disjoint_filter]
    intro r _ h1 h2
    simp only [decProp_eq_true] at h1 h2
    exact h2 h1
  have hunion : R.filter (fun r ↦ decProp (r ∈ interior W)) ∪
      R.filter (fun r ↦ decProp (r ∉ interior W)) = R := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, decProp_eq_true]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- For a closed region `W`, `kB B W` plus the number of blue points in `W` equals `B.card`. -/
theorem kB_add_mem_eq_card_of_isClosed {B : Finset (ℝ × ℝ)} {W : Set (ℝ × ℝ)} (hW : IsClosed W) :
    kB B W + (B.filter (fun b ↦ decProp (b ∈ W))).card = B.card := by
  have hfilt : blueOutliers B W = B.filter (fun b ↦ decProp (b ∉ W)) := by
    ext b
    simp only [mem_blueOutliers_of_isClosed hW, Finset.mem_filter, decProp_eq_true]
  rw [kB_eq_card, hfilt]
  have hdisj : Disjoint (B.filter (fun b ↦ decProp (b ∉ W)))
      (B.filter (fun b ↦ decProp (b ∈ W))) := by
    rw [Finset.disjoint_filter]
    intro b _ h1 h2
    simp only [decProp_eq_true] at h1 h2
    exact h1 h2
  have hunion : B.filter (fun b ↦ decProp (b ∉ W)) ∪
      B.filter (fun b ↦ decProp (b ∈ W)) = B := by
    ext b
    simp only [Finset.mem_union, Finset.mem_filter, decProp_eq_true]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Monotonicity of `kR` via `Finset.card_le_card` directly on membership. -/
theorem kR_le_of_imp {R : Finset (ℝ × ℝ)} {W₁ W₂ : Set (ℝ × ℝ)}
    (h : ∀ r ∈ R, r ∈ interior W₁ → r ∈ interior W₂) : kR R W₁ ≤ kR R W₂ := by
  apply kR_le_of_subset
  intro r hr
  rw [mem_redOutliers] at hr ⊢
  exact ⟨hr.1, h r hr.1 hr.2⟩

/-- Monotonicity of `kB` for closed regions via membership implication. -/
theorem kB_le_of_imp_of_isClosed {B : Finset (ℝ × ℝ)} {W₁ W₂ : Set (ℝ × ℝ)}
    (h₁ : IsClosed W₁) (h₂ : IsClosed W₂)
    (h : ∀ b ∈ B, b ∈ W₂ → b ∈ W₁) : kB B W₁ ≤ kB B W₂ := by
  apply kB_le_of_subset
  intro b hb
  rw [mem_blueOutliers_of_isClosed h₁] at hb
  rw [mem_blueOutliers_of_isClosed h₂]
  exact ⟨hb.1, fun hmem ↦ hb.2 (h b hb.1 hmem)⟩

/-- Standing general-position assumption of Section 2 (`main.tex:341-343`): `B` and `R` are
disjoint, `B ∪ R` has at least 3 points, all `x`- and `y`-coordinates are unique, and no three
points are collinear. -/
structure GeneralPosition (B R : Finset (ℝ × ℝ)) : Prop where
  /-- The red and blue point sets are disjoint. -/
  disjoint : Disjoint B R
  /-- `B ∪ R` contains at least three points. -/
  three_le_card : 3 ≤ (B ∪ R).card
  /-- All `x`-coordinates in `B ∪ R` are unique. -/
  distinctX : ∀ p ∈ B ∪ R, ∀ q ∈ B ∪ R, p ≠ q → p.1 ≠ q.1
  /-- All `y`-coordinates in `B ∪ R` are unique. -/
  distinctY : ∀ p ∈ B ∪ R, ∀ q ∈ B ∪ R, p ≠ q → p.2 ≠ q.2
  /-- No three distinct points of `B ∪ R` are collinear. -/
  noThreeCollinear : ∀ p ∈ B ∪ R, ∀ q ∈ B ∪ R, ∀ r ∈ B ∪ R,
    p ≠ q → p ≠ r → q ≠ r → ¬ Collinear ℝ ({p, q, r} : Set (ℝ × ℝ))

/-- Orientation determinant `(q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)`. -/
@[expose]
def orient2D (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- Coordinate determinant formula for `orient2D`. -/
theorem orient2D_eq_det (p q r : ℝ × ℝ) :
    orient2D p q r = (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) := rfl

/-- Three points in `ℝ × ℝ` are collinear iff their 2D orientation determinant vanishes. -/
theorem collinear_iff_orient2D_eq_zero (p q r : ℝ × ℝ) :
    Collinear ℝ ({p, q, r} : Set (ℝ × ℝ)) ↔ orient2D p q r = 0 := by
  constructor
  · intro hcol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    rcases hcol with ⟨p₀, v, hv⟩
    obtain ⟨tp, htp⟩ := hv p (by simp)
    obtain ⟨tq, htq⟩ := hv q (by simp)
    obtain ⟨tr, htr⟩ := hv r (by simp)
    have hp1 : p.1 = tp * v.1 + p₀.1 := congrArg Prod.fst htp
    have hp2 : p.2 = tp * v.2 + p₀.2 := congrArg Prod.snd htp
    have hq1 : q.1 = tq * v.1 + p₀.1 := congrArg Prod.fst htq
    have hq2 : q.2 = tq * v.2 + p₀.2 := congrArg Prod.snd htq
    have hr1 : r.1 = tr * v.1 + p₀.1 := congrArg Prod.fst htr
    have hr2 : r.2 = tr * v.2 + p₀.2 := congrArg Prod.snd htr
    unfold orient2D
    rw [hp1, hp2, hq1, hq2, hr1, hr2]
    ring
  · intro hdet
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    by_cases hpq : q = p
    · refine ⟨p, (r.1 - p.1, r.2 - p.2), ?_⟩
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hpq]⟩
      · exact ⟨1, by ext <;> simp⟩
    · refine ⟨p, (q.1 - p.1, q.2 - p.2), ?_⟩
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by ext <;> simp⟩
      · by_cases hx1 : q.1 - p.1 ≠ 0
        · refine ⟨(x.1 - p.1) / (q.1 - p.1), ?_⟩
          ext
          · simp only [vadd_eq_add, Prod.smul_mk, smul_eq_mul, Prod.fst_add]
            field_simp [hx1]
            ring
          · simp only [vadd_eq_add, Prod.smul_mk, smul_eq_mul, Prod.snd_add]
            unfold orient2D at hdet
            field_simp [hx1]
            linarith
        · push Not at hx1
          have hx2 : q.2 - p.2 ≠ 0 := by
            intro h2
            apply hpq
            ext <;> linarith
          have hr1 : x.1 - p.1 = 0 := by
            unfold orient2D at hdet
            rw [hx1, zero_mul, zero_sub, neg_eq_zero] at hdet
            exact (mul_eq_zero.mp hdet).resolve_left hx2
          refine ⟨(x.2 - p.2) / (q.2 - p.2), ?_⟩
          ext
          · simp only [vadd_eq_add, Prod.smul_mk, smul_eq_mul, Prod.fst_add, hx1, mul_zero,
              zero_add]
            linarith
          · simp only [vadd_eq_add, Prod.smul_mk, smul_eq_mul, Prod.snd_add]
            field_simp [hx2]
            ring

/-- In general position, no line passes through three distinct points of `B ∪ R`. -/
theorem GeneralPosition.not_three_on_line {B R : Finset (ℝ × ℝ)}
    (hgp : GeneralPosition B R) (ℓ : Line) {p q r : ℝ × ℝ}
    (hp : p ∈ B ∪ R) (hq : q ∈ B ∪ R) (hr : r ∈ B ∪ R)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ (p ∈ ℓ.locus ∧ q ∈ ℓ.locus ∧ r ∈ ℓ.locus) := by
  rintro ⟨h1, h2, h3⟩
  apply hgp.noThreeCollinear p hp q hq r hr hpq hpr hqr
  rw [collinear_iff_orient2D_eq_zero]
  cases ℓ with
  | nonVert a b =>
    simp only [Line.locus, Set.mem_ofPred_eq] at h1 h2 h3
    unfold orient2D
    rw [h1, h2, h3]
    ring
  | vert c =>
    simp only [Line.locus, Set.mem_ofPred_eq] at h1 h2 h3
    unfold orient2D
    rw [h1, h2, h3]
    ring

/-! ### Point-Line Duality -/

/-- Dual line `p* : y = p.1 * x - p.2` of a primal point `p = (p.1, p.2)`. -/
@[expose]
def dualLine (p : ℝ × ℝ) : Line :=
  .nonVert p.1 (-p.2)

/-- Evaluates the dual line `p*` at dual `x`-coordinate `t`: `p*(t) = p.1 * t - p.2`. -/
@[expose]
def dualEval (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  p.1 * t - p.2

/-- Coordinate formula for `dualEval p t`. -/
theorem dualEval_eq_mul_sub (p : ℝ × ℝ) (t : ℝ) : dualEval p t = p.1 * t - p.2 := rfl

/-- Dual point `ℓ* = (a, -b)` of a non-vertical primal line `y = a * x + b`. -/
@[expose]
def dualPoint (a b : ℝ) : ℝ × ℝ :=
  (a, -b)

/-- Primal line `y = q.1 * x - q.2` corresponding to a dual point `q = (a, -b)`. -/
@[expose]
def primalLine (q : ℝ × ℝ) : Line :=
  .nonVert q.1 (-q.2)

/-- Non-vertical line formula for `primalLine q`. -/
theorem primalLine_eq_nonVert (q : ℝ × ℝ) : primalLine q = .nonVert q.1 (-q.2) := rfl

/-- Dualizing twice is the identity on non-vertical lines. -/
@[simp]
theorem primalLine_dualPoint (a b : ℝ) : primalLine (dualPoint a b) = .nonVert a b := by
  simp [primalLine, dualPoint]

/-- `p` lies in `(primalLine q).upperHalf` iff `q` lies in `(dualLine p).upperHalf`
(equivalently, `dualEval p q.1 ≤ q.2`). -/
theorem mem_primal_upperHalf_iff_dual (p q : ℝ × ℝ) :
    p ∈ (primalLine q).upperHalf ↔ dualEval p q.1 ≤ q.2 := by
  simp only [primalLine, Line.upperHalf, dualEval, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- `p` lies in `(primalLine q).lowerHalf` iff `q.2 ≤ dualEval p q.1`. -/
theorem mem_primal_lowerHalf_iff_dual (p q : ℝ × ℝ) :
    p ∈ (primalLine q).lowerHalf ↔ q.2 ≤ dualEval p q.1 := by
  simp only [primalLine, Line.lowerHalf, dualEval, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- `p` lies in `(primalLine q).openUpperHalf` iff `dualEval p q.1 < q.2`. -/
theorem mem_primal_openUpperHalf_iff_dual (p q : ℝ × ℝ) :
    p ∈ (primalLine q).openUpperHalf ↔ dualEval p q.1 < q.2 := by
  simp only [primalLine, Line.openUpperHalf, dualEval, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- `p` lies in `(primalLine q).openLowerHalf` iff `q.2 < dualEval p q.1`. -/
theorem mem_primal_openLowerHalf_iff_dual (p q : ℝ × ℝ) :
    p ∈ (primalLine q).openLowerHalf ↔ q.2 < dualEval p q.1 := by
  simp only [primalLine, Line.openLowerHalf, dualEval, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- `p` lies on `primalLine q` iff `q` lies on `dualLine p`. -/
theorem mem_primal_locus_iff_dual (p q : ℝ × ℝ) :
    p ∈ (primalLine q).locus ↔ dualEval p q.1 = q.2 := by
  simp only [primalLine, Line.locus, dualEval, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- Duality for a non-vertical bowtie double wedge: `p` belongs to the bowtie region iff
the closed dual segment `q₁ q₂` intersects `p*` (i.e. `q₁, q₂` are not strictly on the same
side of `p*`). -/
theorem mem_bowtie_iff_dual_crosses {q₁ q₂ : ℝ × ℝ} (hlt : q₁.1 < q₂.1) (p : ℝ × ℝ) :
    let W : DoubleWedge := ⟨primalLine q₁, primalLine q₂, WithBot.coe_lt_coe.mpr hlt, .bowtie⟩
    p ∈ W.region ↔ (q₁.2 - dualEval p q₁.1) * (q₂.2 - dualEval p q₂.1) ≤ 0 := by
  intro W
  simp only [W, DoubleWedge.region, eastRegion, westRegion, Set.mem_union, Set.mem_inter_iff,
    mem_primal_upperHalf_iff_dual, mem_primal_lowerHalf_iff_dual]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · nlinarith
    · nlinarith
  · intro hprod
    rcases le_total (dualEval p q₁.1) q₁.2 with h1 | h1
    · rcases le_total q₂.2 (dualEval p q₂.1) with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · have hzero : (q₁.2 - dualEval p q₁.1) * (q₂.2 - dualEval p q₂.1) = 0 :=
          le_antisymm hprod (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))
        rcases mul_eq_zero.mp hzero with hz | hz
        · exact Or.inr ⟨le_of_eq (sub_eq_zero.mp hz), h2⟩
        · exact Or.inl ⟨h1, le_of_eq (sub_eq_zero.mp hz)⟩
    · rcases le_total (dualEval p q₂.1) q₂.2 with h2 | h2
      · exact Or.inr ⟨h1, h2⟩
      · have hzero : (q₁.2 - dualEval p q₁.1) * (q₂.2 - dualEval p q₂.1) = 0 :=
          le_antisymm hprod (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1) (sub_nonpos.mpr h2))
        rcases mul_eq_zero.mp hzero with hz | hz
        · exact Or.inl ⟨le_of_eq (sub_eq_zero.mp hz).symm, h2⟩
        · exact Or.inr ⟨h1, le_of_eq (sub_eq_zero.mp hz).symm⟩

/-- Strict duality for a non-vertical bowtie double wedge: `p` is a red outlier (`p ∈ int(W)`)
iff `q₁` and `q₂` lie strictly on opposite sides of `p*`. -/
theorem mem_interior_bowtie_iff_dual_strict {q₁ q₂ : ℝ × ℝ} (hlt : q₁.1 < q₂.1) (p : ℝ × ℝ) :
    let W : DoubleWedge := ⟨primalLine q₁, primalLine q₂, WithBot.coe_lt_coe.mpr hlt, .bowtie⟩
    p ∈ interior W.region ↔ (q₁.2 - dualEval p q₁.1) * (q₂.2 - dualEval p q₂.1) < 0 := by
  intro W
  rw [W.interior_region]
  simp only [W, Set.mem_union, Set.mem_inter_iff, mem_primal_openUpperHalf_iff_dual,
    mem_primal_openLowerHalf_iff_dual]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> nlinarith
  · intro hprod
    rcases lt_trichotomy (dualEval p q₁.1) q₁.2 with h1 | h1 | h1
    · exact Or.inl ⟨h1, by nlinarith⟩
    · exfalso; rw [h1, sub_self, zero_mul] at hprod; exact lt_irrefl 0 hprod
    · exact Or.inr ⟨h1, by nlinarith⟩

/-- Two distinct dual lines `p*` and `q*` with `p.1 ≠ q.1` intersect at a unique point
`dualIntersect p q`. -/
noncomputable def dualIntersect (p q : ℝ × ℝ) : ℝ × ℝ :=
  let x := (p.2 - q.2) / (p.1 - q.1)
  (x, p.1 * x - p.2)

/-- `x`-coordinate of `dualIntersect p q`. -/
theorem dualIntersect_fst (p q : ℝ × ℝ) :
    (dualIntersect p q).1 = (p.2 - q.2) / (p.1 - q.1) := by
  simp [dualIntersect]

/-- `y`-coordinate of `dualIntersect p q`. -/
theorem dualIntersect_snd (p q : ℝ × ℝ) :
    (dualIntersect p q).2 = p.1 * (dualIntersect p q).1 - p.2 := by
  simp [dualIntersect]

/-- `dualIntersect p q` lies on `dualLine p`. -/
theorem dualEval_dualIntersect_left (p q : ℝ × ℝ) :
    dualEval p (dualIntersect p q).1 = (dualIntersect p q).2 := by
  simp [dualEval, dualIntersect]

/-- `dualIntersect p q` lies on `dualLine q` whenever `p.1 ≠ q.1`. -/
theorem dualEval_dualIntersect_right {p q : ℝ × ℝ} (hx : p.1 ≠ q.1) :
    dualEval q (dualIntersect p q).1 = (dualIntersect p q).2 := by
  have hne : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr hx
  simp only [dualIntersect, dualEval]
  field_simp [hne]
  ring

/-- Symmetry of `dualIntersect` when `p.1 ≠ q.1`. -/
theorem dualIntersect_comm {p q : ℝ × ℝ} (hx : p.1 ≠ q.1) :
    dualIntersect p q = dualIntersect q p := by
  have hne : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr hx
  have hne' : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  ext
  · simp only [dualIntersect]; field_simp [hne, hne']; ring
  · simp only [dualIntersect]; field_simp [hne, hne']; ring

/-- The primal line corresponding to `dualIntersect p q` passes through both `p` and `q`. -/
theorem primalLine_dualIntersect {p q : ℝ × ℝ} (hx : p.1 ≠ q.1) :
    primalLine (dualIntersect p q) = lineThrough p q := by
  rw [lineThrough_eq_nonVert hx]
  have hne : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr hx
  have hne' : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  simp only [primalLine, dualIntersect, Line.nonVert.injEq]
  constructor
  · field_simp [hne, hne']; ring
  · field_simp [hne, hne']; ring

/-- In general position, no three dual lines are concurrent. -/
theorem GeneralPosition.not_three_dual_concurrent {B R : Finset (ℝ × ℝ)}
    (hgp : GeneralPosition B R) {p q r : ℝ × ℝ}
    (hp : p ∈ B ∪ R) (hq : q ∈ B ∪ R) (hr : r ∈ B ∪ R)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (v : ℝ × ℝ) :
    ¬ (dualEval p v.1 = v.2 ∧ dualEval q v.1 = v.2 ∧ dualEval r v.1 = v.2) := by
  rintro ⟨h1, h2, h3⟩
  exact hgp.not_three_on_line (primalLine v) hp hq hr hpq hpr hqr
    ⟨(mem_primal_locus_iff_dual p v).mpr h1,
     (mem_primal_locus_iff_dual q v).mpr h2,
     (mem_primal_locus_iff_dual r v).mpr h3⟩

end Papers.arxiv_2401_02897
