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

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2401_02897.Defs
public import Papers.arxiv_2401_02897.Primitives
public import Papers.arxiv_2401_02897.IntervalPly

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper and Lower Envelopes of Non-Vertical Lines

This module constructs the upper envelope `U(L)` of a finite set of non-vertical lines in
`O(n log n)` time via Andrew's monotone stack (`buildUpperEnvM`), supports `O(log n)` point
evaluation (`UpperEnv.evalM`), and provides the complement decomposition
`Interval1D.complIntervals` used across Sections 4–6 of `arXiv:2401.02897`.

## Main definitions

- `affEval`, `affX`, `reflectLine`, `listMaxAff`, `listMinAff`: affine lines and pointwise extrema.
- `Interval1D.complIntervals`: exact disjoint decomposition of the complement of a 1D interval.
- `UpperEnv`, `UpperEnv.Valid`, `buildUpperEnvM`, `UpperEnv.evalM`: upper envelope data structure.

## Main results

- `buildUpperEnvM_spec`, `buildUpperEnvM_time_le`, `UpperEnv.active_max`, `UpperEnv.evalM_ret`,
  `UpperEnv.evalM_time_le`.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-! ### Affine Functions and Intersection Algebra -/

/-- Evaluates a non-vertical line `l = (a, b)` at `x`: `l(x) = a * x + b`. -/
@[expose]
def affEval (l : ℝ × ℝ) (x : ℝ) : ℝ :=
  l.1 * x + l.2

/-- Coordinate formula for `affEval l x`. -/
theorem affEval_eq_mul_add (l : ℝ × ℝ) (x : ℝ) : affEval l x = l.1 * x + l.2 :=
  rfl

/-- Intersection `x`-coordinate of two non-parallel lines `l₁, l₂`:
`(l₁.2 - l₂.2) / (l₂.1 - l₁.1)`. -/
@[expose]
noncomputable def affX (l₁ l₂ : ℝ × ℝ) : ℝ :=
  (l₁.2 - l₂.2) / (l₂.1 - l₁.1)

/-- Reflects a line across the `x`-axis: `y = a * x + b ↦ y = -a * x - b`. -/
@[expose]
def reflectLine (l : ℝ × ℝ) : ℝ × ℝ :=
  (-l.1, -l.2)

/-- Evaluating `reflectLine l` negates `affEval l`. -/
@[simp]
theorem affEval_reflectLine (l : ℝ × ℝ) (x : ℝ) :
    affEval (reflectLine l) x = -affEval l x := by
  simp only [affEval, reflectLine]
  ring

/-- `affEval l₁ (affX l₁ l₂) = affEval l₂ (affX l₁ l₂)` when `l₁.1 ≠ l₂.1`. -/
theorem affEval_affX_eq {l₁ l₂ : ℝ × ℝ} (hne : l₁.1 ≠ l₂.1) :
    affEval l₁ (affX l₁ l₂) = affEval l₂ (affX l₁ l₂) := by
  have hd : l₂.1 - l₁.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  simp only [affEval, affX]
  field_simp [hd]
  ring

/-- Ordering of two lines with `l₁.1 < l₂.1` relative to their intersection `affX l₁ l₂`:
`l₁(x) ≤ l₂(x)` iff `affX l₁ l₂ ≤ x`. -/
theorem affEval_le_iff_affX_le {l₁ l₂ : ℝ × ℝ} (hlt : l₁.1 < l₂.1) (x : ℝ) :
    affEval l₁ x ≤ affEval l₂ x ↔ affX l₁ l₂ ≤ x := by
  have hd : 0 < l₂.1 - l₁.1 := sub_pos.mpr hlt
  simp only [affEval, affX]
  rw [div_le_iff₀ hd]
  constructor <;> intro h <;> nlinarith

/-- Strict ordering of two lines with `l₁.1 < l₂.1`: `l₁(x) < l₂(x)` iff `affX l₁ l₂ < x`. -/
theorem affEval_lt_iff_affX_lt {l₁ l₂ : ℝ × ℝ} (hlt : l₁.1 < l₂.1) (x : ℝ) :
    affEval l₁ x < affEval l₂ x ↔ affX l₁ l₂ < x := by
  have hd : 0 < l₂.1 - l₁.1 := sub_pos.mpr hlt
  simp only [affEval, affX]
  rw [div_lt_iff₀ hd]
  constructor <;> intro h <;> nlinarith

/-- Reverse ordering when `l₁.1 < l₂.1`: `l₂(x) ≤ l₁(x)` iff `x ≤ affX l₁ l₂`. -/
theorem affEval_ge_iff_le_affX {l₁ l₂ : ℝ × ℝ} (hlt : l₁.1 < l₂.1) (x : ℝ) :
    affEval l₂ x ≤ affEval l₁ x ↔ x ≤ affX l₁ l₂ := by
  have hd : 0 < l₂.1 - l₁.1 := sub_pos.mpr hlt
  simp only [affEval, affX]
  rw [le_div_iff₀ hd]
  constructor <;> intro h <;> nlinarith

/-- Symmetry of `affX` for non-parallel lines. -/
theorem affX_comm {l₁ l₂ : ℝ × ℝ} (hne : l₁.1 ≠ l₂.1) : affX l₁ l₂ = affX l₂ l₁ := by
  have hd1 : l₂.1 - l₁.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hd2 : l₁.1 - l₂.1 ≠ 0 := sub_ne_zero.mpr hne
  simp only [affX]
  field_simp [hd1, hd2]
  ring

/-- Pointwise maximum of a nonempty list of affine lines at `x`. -/
noncomputable def listMaxAff : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | [l], x => affEval l x
  | l :: rest, x => max (affEval l x) (listMaxAff rest x)

/-- Pointwise minimum of a nonempty list of affine lines at `x`. -/
noncomputable def listMinAff : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | [l], x => affEval l x
  | l :: rest, x => min (affEval l x) (listMinAff rest x)

/-- Every element of a nonempty list is bounded above by `listMaxAff`. -/
theorem le_listMaxAff {ls : List (ℝ × ℝ)} {l : ℝ × ℝ} (hl : l ∈ ls) (x : ℝ) :
    affEval l x ≤ listMaxAff ls x := by
  induction ls with
  | nil => simp at hl
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hl
      subst hl; exact le_rfl
    | cons b t =>
      simp only [listMaxAff]
      rcases List.mem_cons.mp hl with rfl | hmem
      · exact le_max_left _ _
      · exact le_trans (ih hmem) (le_max_right _ _)

/-- `listMaxAff ls x ≤ y` iff every line in `ls` satisfies `affEval l x ≤ y` (for `ls ≠ []`). -/
theorem listMaxAff_le_iff {ls : List (ℝ × ℝ)} (hne : ls ≠ []) (x y : ℝ) :
    listMaxAff ls x ≤ y ↔ ∀ l ∈ ls, affEval l x ≤ y := by
  constructor
  · intro h l hl
    exact le_trans (le_listMaxAff hl x) h
  · intro hall
    induction ls with
    | nil => contradiction
    | cons a rest ih =>
      cases rest with
      | nil => exact hall a (by simp)
      | cons b t =>
        simp only [listMaxAff, max_le_iff]
        exact ⟨hall a (by simp), ih (by simp) (fun l hl ↦ hall l (by simp [hl]))⟩

/-- `listMaxAff` is attained by some line in `ls` when `ls ≠ []`. -/
theorem exists_mem_listMaxAff {ls : List (ℝ × ℝ)} (hne : ls ≠ []) (x : ℝ) :
    ∃ l ∈ ls, affEval l x = listMaxAff ls x := by
  induction ls with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨a, by simp, rfl⟩
    | cons b t =>
      obtain ⟨l, hl, heq⟩ := ih (by simp)
      simp only [listMaxAff]
      rcases le_total (affEval a x) (listMaxAff (b :: t) x) with hle | hle
      · exact ⟨l, by simp [hl], by rw [heq, max_eq_right hle]⟩
      · exact ⟨a, by simp, by rw [max_eq_left hle]⟩

/-- `listMaxAff` is invariant under permutations. -/
theorem listMaxAff_perm {ls₁ ls₂ : List (ℝ × ℝ)} (hp : ls₁.Perm ls₂) (x : ℝ) :
    listMaxAff ls₁ x = listMaxAff ls₂ x := by
  by_cases h1 : ls₁ = []
  · subst h1
    have h2 : ls₂ = [] := List.eq_nil_of_length_eq_zero (by simpa using hp.length_eq.symm)
    subst h2; rfl
  · have h2 : ls₂ ≠ [] := fun h ↦ by
      subst h
      exact h1 (List.eq_nil_of_length_eq_zero (by simpa using hp.length_eq))
    apply le_antisymm
    · rw [listMaxAff_le_iff h1]
      intro l hl
      exact le_listMaxAff (hp.subset hl) x
    · rw [listMaxAff_le_iff h2]
      intro l hl
      exact le_listMaxAff (hp.symm.subset hl) x

/-- Reflection duality between `listMinAff` and `listMaxAff`. -/
theorem listMinAff_eq_neg_listMaxAff (ls : List (ℝ × ℝ)) (x : ℝ) :
    listMinAff ls x = -listMaxAff (ls.map reflectLine) x := by
  induction ls with
  | nil => simp [listMinAff, listMaxAff]
  | cons a rest ih =>
    cases rest with
    | nil => simp [listMinAff, listMaxAff]
    | cons b t =>
      simp only [listMinAff, List.map_cons, listMaxAff, affEval_reflectLine, ih, min_def, max_def]
      split_ifs <;> linarith

/-- `y ≤ listMinAff ls x` iff every line in `ls` satisfies `y ≤ affEval l x` (for `ls ≠ []`). -/
theorem le_listMinAff_iff {ls : List (ℝ × ℝ)} (hne : ls ≠ []) (x y : ℝ) :
    y ≤ listMinAff ls x ↔ ∀ l ∈ ls, y ≤ affEval l x := by
  rw [listMinAff_eq_neg_listMaxAff, le_neg,
    listMaxAff_le_iff (by simpa using hne)]
  constructor
  · intro h l hl
    have h1 := h (reflectLine l) (List.mem_map.mpr ⟨l, hl, rfl⟩)
    simp only [affEval_reflectLine, neg_le_neg_iff] at h1
    exact h1
  · intro h l' hl'
    rcases List.mem_map.mp hl' with ⟨l, hl, rfl⟩
    simp only [affEval_reflectLine, neg_le_neg_iff]
    exact h l hl

/-! ### Complement Decomposition of a 1D Interval -/

/-- Decomposes the complement `ℝ \ I` of a 1D interval `I` into at most two pairwise-disjoint
`Interval1D`s. -/
noncomputable def Interval1D.complIntervals (I : Interval1D) : List Interval1D :=
  match I.lo, I.hi with
  | .negInf, .posInf => []
  | .negInf, .openLt b => [⟨.closedGe b, .posInf⟩]
  | .negInf, .closedLe b => [⟨.openGt b, .posInf⟩]
  | .openGt a, .posInf => [⟨.negInf, .closedLe a⟩]
  | .closedGe a, .posInf => [⟨.negInf, .openLt a⟩]
  | .openGt a, .openLt b =>
      if decProp (a < b) then [⟨.negInf, .closedLe a⟩, ⟨.closedGe b, .posInf⟩]
      else [Interval1D.univ]
  | .openGt a, .closedLe b =>
      if decProp (a < b) then [⟨.negInf, .closedLe a⟩, ⟨.openGt b, .posInf⟩]
      else [Interval1D.univ]
  | .closedGe a, .openLt b =>
      if decProp (a < b) then [⟨.negInf, .openLt a⟩, ⟨.closedGe b, .posInf⟩]
      else [Interval1D.univ]
  | .closedGe a, .closedLe b =>
      if decProp (a ≤ b) then [⟨.negInf, .openLt a⟩, ⟨.openGt b, .posInf⟩]
      else [Interval1D.univ]

/-- Length of `I.complIntervals` is at most 2. -/
theorem Interval1D.length_complIntervals_le (I : Interval1D) :
    I.complIntervals.length ≤ 2 := by
  unfold Interval1D.complIntervals
  cases I.lo <;> cases I.hi <;> simp only [List.length_nil, List.length_cons] <;>
    first | omega | (split_ifs <;> simp)

/-- Exact indicator property of `I.complIntervals`: `ply1D I.complIntervals x` equals `1` if
`¬ I.mem x` and `0` if `I.mem x`. -/
theorem Interval1D.ply1D_complIntervals (I : Interval1D) (x : ℝ) :
    ply1D I.complIntervals x = if decProp (I.mem x) then 0 else 1 := by
  unfold Interval1D.complIntervals
  cases hlo : I.lo <;> cases hhi : I.hi
  · simp [Interval1D.mem_iff, hlo, hhi]
  · rename_i b
    by_cases hx : x < b
    · simp [Interval1D.mem_iff, hlo, hhi, hx, not_le.mpr hx]
    · simp [Interval1D.mem_iff, hlo, hhi, hx, not_lt.mp hx]
  · rename_i b
    by_cases hx : x ≤ b
    · simp [Interval1D.mem_iff, hlo, hhi, hx, not_lt.mpr hx]
    · simp [Interval1D.mem_iff, hlo, hhi, hx, not_le.mp hx]
  · rename_i a
    by_cases hx : a < x
    · simp [Interval1D.mem_iff, hlo, hhi, hx, not_le.mpr hx]
    · simp [Interval1D.mem_iff, hlo, hhi, hx, not_lt.mp hx]
  · rename_i a b
    by_cases hab : a < b
    · simp only [hab, decProp_eq_true, ↓reduceIte]
      by_cases h1 : a < x
      · by_cases h2 : x < b
        · simp [Interval1D.mem_iff, hlo, hhi, h1, h2,
            not_le.mpr h1, not_le.mpr h2]
        · simp [Interval1D.mem_iff, hlo, hhi, h1, h2,
            not_le.mpr h1, not_lt.mp h2]
      · have hxb : ¬ b ≤ x := by linarith
        simp [Interval1D.mem_iff, hlo, hhi, h1, not_lt.mp h1, hxb]
    · simp only [hab, decProp_eq_true, ↓reduceIte]
      have hnot : ¬ (a < x ∧ x < b) := fun ⟨h1, h2⟩ ↦ hab (lt_trans h1 h2)
      simp [Interval1D.mem_iff, hlo, hhi, hnot]
  · rename_i a b
    by_cases hab : a < b
    · simp only [hab, decProp_eq_true, ↓reduceIte]
      by_cases h1 : a < x
      · by_cases h2 : x ≤ b
        · simp [Interval1D.mem_iff, hlo, hhi, h1, h2,
            not_le.mpr h1, not_lt.mpr h2]
        · simp [Interval1D.mem_iff, hlo, hhi, h1, h2,
            not_le.mpr h1, not_le.mp h2]
      · have hxb : ¬ b < x := by linarith
        simp [Interval1D.mem_iff, hlo, hhi, h1, not_lt.mp h1, hxb]
    · simp only [hab, decProp_eq_true, ↓reduceIte]
      have hnot : ¬ (a < x ∧ x ≤ b) := fun ⟨h1, h2⟩ ↦ hab (lt_of_lt_of_le h1 h2)
      simp [Interval1D.mem_iff, hlo, hhi, hnot]
  · rename_i a
    by_cases hx : a ≤ x
    · simp [Interval1D.mem_iff, hlo, hhi, hx, not_lt.mpr hx]
    · simp [Interval1D.mem_iff, hlo, hhi, hx, not_le.mp hx]
  · rename_i a b
    by_cases hab : a < b
    · simp only [hab, decProp_eq_true, ↓reduceIte]
      by_cases h1 : a ≤ x
      · by_cases h2 : x < b
        · simp [Interval1D.mem_iff, hlo, hhi, h1, h2,
            not_lt.mpr h1, not_le.mpr h2]
        · simp [Interval1D.mem_iff, hlo, hhi, h1, h2,
            not_lt.mpr h1, not_lt.mp h2]
      · have hxb : ¬ b ≤ x := by linarith
        simp [Interval1D.mem_iff, hlo, hhi, h1, not_le.mp h1, hxb]
    · simp only [hab, decProp_eq_true, ↓reduceIte]
      have hnot : ¬ (a ≤ x ∧ x < b) := fun ⟨h1, h2⟩ ↦ hab (lt_of_le_of_lt h1 h2)
      simp [Interval1D.mem_iff, hlo, hhi, hnot]
  · rename_i a b
    by_cases hab : a ≤ b
    · simp only [hab, decProp_eq_true, ↓reduceIte]
      by_cases h1 : a ≤ x
      · by_cases h2 : x ≤ b
        · simp [Interval1D.mem_iff, hlo, hhi, h1, h2,
            not_lt.mpr h1, not_lt.mpr h2]
        · simp [Interval1D.mem_iff, hlo, hhi, h1, h2,
            not_lt.mpr h1, not_le.mp h2]
      · have hxb : ¬ b < x := by linarith
        simp [Interval1D.mem_iff, hlo, hhi, h1, not_le.mp h1, hxb]
    · simp only [hab, decProp_eq_true, ↓reduceIte]
      have hnot : ¬ (a ≤ x ∧ x ≤ b) := fun ⟨h1, h2⟩ ↦ hab (le_trans h1 h2)
      simp [Interval1D.mem_iff, hlo, hhi, hnot]

/-! ### Monotone-Stack Upper Envelope (`O(n log n)`) -/

/-- Upper envelope `U(L)` of a nonempty finite set of non-vertical lines, represented as an
array of envelope lines in strictly increasing slope order together with their `m - 1`
strictly increasing consecutive intersection breakpoints. -/
@[ext]
structure UpperEnv where
  /-- Envelope lines `(a_i, b_i)` in strictly increasing slope order. -/
  lines : Array (ℝ × ℝ)
  /-- Breakpoints `x_i = affX lines[i] lines[i + 1]` in strictly increasing order. -/
  breaks : Array ℝ

/-- Structural validity invariant of an `UpperEnv`. -/
structure UpperEnv.Valid (env : UpperEnv) : Prop where
  /-- At least one line is present. -/
  nonempty : 0 < env.lines.size
  /-- Number of breakpoints equals `lines.size - 1`. -/
  breaks_size : env.breaks.size + 1 = env.lines.size
  /-- Slopes of envelope lines are strictly increasing. -/
  slopes_lt : ∀ i j (hi : i < env.lines.size) (hj : j < env.lines.size),
    i < j → env.lines[i].1 < env.lines[j].1
  /-- Breakpoints are strictly increasing. -/
  breaks_lt : ∀ i j (hi : i < env.breaks.size) (hj : j < env.breaks.size),
    i < j → env.breaks[i] < env.breaks[j]
  /-- Each breakpoint is the exact intersection of adjacent envelope lines. -/
  breaks_eq : ∀ i (hi : i < env.breaks.size),
    env.breaks[i] = affX (env.lines[i]'(by omega)) (env.lines[i + 1]'(by omega))

/-- Deduplicates a slope-sorted list of lines in `O(n)` ticks, keeping the maximum intercept
for each distinct slope. -/
private noncomputable def dedupSlopesMaxM : List (ℝ × ℝ) → TimeM ℕ (List (ℝ × ℝ))
  | [] => pure []
  | [l] => do tick1; pure [l]
  | l₁ :: l₂ :: rest =>
    if decProp (l₁.1 = l₂.1) then
      let best := if decProp (l₁.2 ≤ l₂.2) then l₂ else l₁
      do tick1; dedupSlopesMaxM (best :: rest)
    else
      do tick1; let tail ← dedupSlopesMaxM (l₂ :: rest); pure (l₁ :: tail)
termination_by ls => ls.length
decreasing_by all_goals simp

private lemma time_dedupSlopesMaxM_le (ls : List (ℝ × ℝ)) :
    (dedupSlopesMaxM ls).time ≤ ls.length := by
  fun_induction dedupSlopesMaxM ls with
  | case1 => simp
  | case2 l => simp
  | case3 l₁ l₂ rest h best ih =>
    simp only [TimeM.time_bind, time_tick1, List.length_cons] at ih ⊢
    omega
  | case4 l₁ l₂ rest h ih =>
    simp only [TimeM.time_bind, time_tick1, TimeM.time_pure, add_zero,
      List.length_cons] at ih ⊢
    omega

private lemma length_dedupSlopesMaxM_le (ls : List (ℝ × ℝ)) :
    (dedupSlopesMaxM ls).ret.length ≤ ls.length := by
  fun_induction dedupSlopesMaxM ls with
  | case1 => simp
  | case2 l => simp
  | case3 l₁ l₂ rest h best ih =>
    simp only [TimeM.ret_bind, List.length_cons] at ih ⊢
    omega
  | case4 l₁ l₂ rest h ih =>
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.length_cons] at ih ⊢
    omega

private lemma dedupSlopesMaxM_ne_nil {ls : List (ℝ × ℝ)} (hne : ls ≠ []) :
    (dedupSlopesMaxM ls).ret ≠ [] := by
  fun_induction dedupSlopesMaxM ls with
  | case1 => contradiction
  | case2 l => simp
  | case3 l₁ l₂ rest h best ih =>
    simp only [TimeM.ret_bind]
    exact ih (by simp)
  | case4 l₁ l₂ rest h ih =>
    simp

private lemma dedupSlopesMaxM_maxEq (ls : List (ℝ × ℝ)) (x : ℝ) :
    listMaxAff (dedupSlopesMaxM ls).ret x = listMaxAff ls x := by
  fun_induction dedupSlopesMaxM ls with
  | case1 => simp
  | case2 l => simp
  | case3 l₁ l₂ rest h best ih =>
    simp only [TimeM.ret_bind]
    rw [ih]
    rw [decProp_eq_true] at h
    have hmax : affEval best x = max (affEval l₁ x) (affEval l₂ x) := by
      dsimp only [best]
      split_ifs with hle
      · rw [decProp_eq_true] at hle
        rw [max_eq_right]
        simp only [affEval, h]; linarith
      · simp only [decProp_eq_true, not_le] at hle
        rw [max_eq_left]
        simp only [affEval, h]; linarith
    cases rest with
    | nil => simpa [listMaxAff] using hmax
    | cons l₃ t =>
      simp only [listMaxAff, hmax, max_assoc]
  | case4 l₁ l₂ rest h ih =>
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    have hne : (dedupSlopesMaxM (l₂ :: rest)).ret ≠ [] := dedupSlopesMaxM_ne_nil (by simp)
    cases htail : (dedupSlopesMaxM (l₂ :: rest)).ret with
    | nil => exact absurd htail hne
    | cons m ms =>
      rw [htail] at ih
      simp only [listMaxAff, ih]

private lemma dedupSlopesMaxM_pairwise_lt {ls : List (ℝ × ℝ)}
    (hsort : ls.Pairwise (fun a b ↦ a.1 ≤ b.1)) :
    (dedupSlopesMaxM ls).ret.Pairwise (fun a b ↦ a.1 < b.1) ∧
      ∀ a ∈ (dedupSlopesMaxM ls).ret, ∃ b ∈ ls, a.1 = b.1 := by
  fun_induction dedupSlopesMaxM ls with
  | case1 => simp
  | case2 l =>
    exact ⟨by simp, fun a ha ↦ ⟨l, by simp, congrArg Prod.fst (by simpa using ha)⟩⟩
  | case3 l₁ l₂ rest h best ih =>
    rw [decProp_eq_true] at h
    have hbest_s : best.1 = l₂.1 := by
      dsimp only [best]; split_ifs <;> [rfl; exact h]
    have hsort' : (best :: rest).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
      have h2 := (List.pairwise_cons.mp hsort).2
      rw [List.pairwise_cons] at h2 ⊢
      refine ⟨fun b hb ↦ by rw [hbest_s]; exact h2.1 b hb, h2.2⟩
    obtain ⟨hp, hmem⟩ := ih hsort'
    refine ⟨by simpa [TimeM.ret_bind] using hp, ?_⟩
    intro a ha
    simp only [TimeM.ret_bind] at ha
    obtain ⟨b, hb, hab⟩ := hmem a ha
    rcases List.mem_cons.mp hb with rfl | hbr
    · exact ⟨l₂, by simp, by rw [hab, hbest_s]⟩
    · exact ⟨b, by simp [hbr], hab⟩
  | case4 l₁ l₂ rest h ih =>
    simp only [decProp_eq_true] at h
    have htail_sort : (l₂ :: rest).Pairwise (fun a b ↦ a.1 ≤ b.1) :=
      (List.pairwise_cons.mp hsort).2
    obtain ⟨hp, hmem⟩ := ih htail_sort
    have h12 : l₁.1 < l₂.1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsort).1 l₂ (by simp)) h
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    refine ⟨List.pairwise_cons.mpr ⟨?_, hp⟩, ?_⟩
    · intro a ha
      obtain ⟨b, hb, hab⟩ := hmem a ha
      rw [hab]
      rcases List.mem_cons.mp hb with rfl | hbr
      · exact h12
      · exact lt_of_lt_of_le h12 ((List.pairwise_cons.mp htail_sort).1 b hbr)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | hat
      · exact ⟨a, by simp, rfl⟩
      · obtain ⟨b, hb, hab⟩ := hmem a hat
        exact ⟨b, by simp [hb], hab⟩

/-- Stack invariant for Andrew's monotone-chain upper envelope (stored reversed: head = largest
slope). -/
private def StackInv : List (ℝ × ℝ) → Prop
  | [] => True
  | [_] => True
  | l₂ :: l₁ :: rest =>
      l₁.1 < l₂.1 ∧ StackInv (l₁ :: rest) ∧
      match rest with
      | [] => True
      | l₀ :: _ => affX l₀ l₁ < affX l₁ l₂

private lemma stackInv_tail {l : ℝ × ℝ} {st : List (ℝ × ℝ)} (h : StackInv (l :: st)) :
    StackInv st := by
  cases st with
  | nil => trivial
  | cons a t => exact h.2.1

/-- Monotone stack insertion of a line `l` with slope strictly larger than all lines in `st`. -/
private noncomputable def pushUpperLineM (l : ℝ × ℝ) :
    List (ℝ × ℝ) → TimeM ℕ (List (ℝ × ℝ))
  | l₂ :: l₁ :: rest =>
    if decProp (affX l₁ l₂ < affX l₂ l) then
      do tick1; pure (l :: l₂ :: l₁ :: rest)
    else
      do tick1; pushUpperLineM l (l₁ :: rest)
  | st => do
    tick1
    pure (l :: st)

/-- Potential-function time bound for `pushUpperLineM`: `time + newLen = oldLen + 2`. -/
private lemma pushUpperLineM_amortized (l : ℝ × ℝ) (st : List (ℝ × ℝ)) :
    (pushUpperLineM l st).time + (pushUpperLineM l st).ret.length = st.length + 2 := by
  fun_induction pushUpperLineM l st with
  | case1 l₂ l₁ rest h =>
    simp
    omega
  | case2 l₂ l₁ rest h ih =>
    simp only [TimeM.time_bind, time_tick1, TimeM.ret_bind, List.length_cons] at ih ⊢
    omega
  | case3 st h =>
    simp
    omega

private lemma pushUpperLineM_ne_nil (l : ℝ × ℝ) (st : List (ℝ × ℝ)) :
    (pushUpperLineM l st).ret ≠ [] := by
  fun_induction pushUpperLineM l st with
  | case1 l₂ l₁ rest h => simp
  | case2 l₂ l₁ rest h ih => simpa [TimeM.ret_bind] using ih
  | case3 st h => simp

private lemma pushUpperLineM_head (l : ℝ × ℝ) (st : List (ℝ × ℝ)) :
    ∃ t, (pushUpperLineM l st).ret = l :: t := by
  fun_induction pushUpperLineM l st with
  | case1 l₂ l₁ rest h => exact ⟨l₂ :: l₁ :: rest, by simp⟩
  | case2 l₂ l₁ rest h ih => simpa [TimeM.ret_bind] using ih
  | case3 st h => exact ⟨st, by simp⟩

private lemma pushUpperLineM_inv (l : ℝ × ℝ) (st : List (ℝ × ℝ))
    (hst : StackInv st) (hslope : ∀ a ∈ st, a.1 < l.1) :
    StackInv (pushUpperLineM l st).ret ∧
      ∀ a ∈ (pushUpperLineM l st).ret, a = l ∨ a ∈ st := by
  fun_induction pushUpperLineM l st with
  | case1 l₂ l₁ rest h =>
    rw [decProp_eq_true] at h
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    refine ⟨⟨hslope l₂ (by simp), hst, h⟩, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hm
    · exact Or.inl rfl
    · exact Or.inr hm
  | case2 l₂ l₁ rest h ih =>
    have ⟨hinv, hsub⟩ := ih hst.2.1 (fun a ha ↦ hslope a (by simp [ha]))
    simp only [TimeM.ret_bind]
    refine ⟨hinv, fun a ha ↦ ?_⟩
    rcases hsub a ha with rfl | hm
    · exact Or.inl rfl
    · exact Or.inr (by simp [hm])
  | case3 st h =>
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    cases st with
    | nil =>
      exact ⟨trivial, fun a ha ↦ Or.inl (by simpa using ha)⟩
    | cons a t =>
      cases t with
      | nil =>
        refine ⟨⟨hslope a (by simp), trivial, trivial⟩, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hm
        · exact Or.inl rfl
        · exact Or.inr hm
      | cons b t' =>
        exfalso; exact h a b t' rfl

private lemma pushUpperLineM_maxEq (l : ℝ × ℝ) (st : List (ℝ × ℝ))
    (hst : StackInv st) (hslope : ∀ a ∈ st, a.1 < l.1) (x : ℝ) :
    listMaxAff (pushUpperLineM l st).ret x = listMaxAff (l :: st) x := by
  fun_induction pushUpperLineM l st with
  | case1 l₂ l₁ rest h => simp
  | case2 l₂ l₁ rest h ih =>
    simp only [decProp_eq_true, not_lt] at h
    have hih := ih hst.2.1 (fun a ha ↦ hslope a (by simp [ha]))
    simp only [TimeM.ret_bind]
    rw [hih]
    -- Show `affEval l₂ x ≤ max (affEval l x) (affEval l₁ x)` using `affX l₂ l ≤ affX l₁ l₂`.
    have h12 : l₁.1 < l₂.1 := hst.1
    have h2l : l₂.1 < l.1 := hslope l₂ (by simp)
    have hdom : affEval l₂ x ≤ max (affEval l x) (affEval l₁ x) := by
      rcases le_total x (affX l₁ l₂) with hx | hx
      · exact le_trans ((affEval_ge_iff_le_affX h12 x).mpr hx) (le_max_right _ _)
      · have hx2 : affX l₂ l ≤ x := le_trans h hx
        exact le_trans ((affEval_le_iff_affX_le h2l x).mpr hx2) (le_max_left _ _)
    apply le_antisymm
    · rw [listMaxAff_le_iff (by simp)]
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hm
      · exact le_listMaxAff (by simp) x
      · exact le_listMaxAff (by simp [hm]) x
    · rw [listMaxAff_le_iff (by simp)]
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hm
      · exact le_listMaxAff (by simp) x
      · rcases List.mem_cons.mp hm with rfl | hm2
        · exact le_trans hdom (max_le (le_listMaxAff (by simp) x) (le_listMaxAff (by simp) x))
        · exact le_listMaxAff (by simp [hm2]) x
  | case3 st h => simp

private noncomputable def buildStackM : List (ℝ × ℝ) → List (ℝ × ℝ) → TimeM ℕ (List (ℝ × ℝ))
  | [], st => pure st
  | l :: rest, st => do
    let st' ← pushUpperLineM l st
    buildStackM rest st'

private lemma buildStackM_amortized (ls st : List (ℝ × ℝ)) :
    (buildStackM ls st).time + (buildStackM ls st).ret.length = st.length + 2 * ls.length := by
  induction ls generalizing st with
  | nil => simp [buildStackM]
  | cons l rest ih =>
    simp only [buildStackM, TimeM.time_bind, TimeM.ret_bind, List.length_cons]
    have h1 := pushUpperLineM_amortized l st
    have h2 := ih (pushUpperLineM l st).ret
    omega

private lemma buildStackM_spec (ls st : List (ℝ × ℝ))
    (hsort : ls.Pairwise (fun a b ↦ a.1 < b.1))
    (hst : StackInv st)
    (hsep : ∀ a ∈ st, ∀ b ∈ ls, a.1 < b.1) :
    StackInv (buildStackM ls st).ret ∧
      (ls ≠ [] → (buildStackM ls st).ret ≠ []) ∧
      (∀ x, (ls ≠ [] ∨ st ≠ []) →
        listMaxAff (buildStackM ls st).ret x = listMaxAff (ls ++ st) x) := by
  induction ls generalizing st with
  | nil =>
    refine ⟨hst, fun h ↦ absurd rfl h, fun x _ ↦ by simp [buildStackM]⟩
  | cons l rest ih =>
    have hl_lt : ∀ a ∈ st, a.1 < l.1 := fun a ha ↦ hsep a ha l (by simp)
    have ⟨hinv1, hsub1⟩ := pushUpperLineM_inv l st hst hl_lt
    have hrest_sort : rest.Pairwise (fun a b ↦ a.1 < b.1) := (List.pairwise_cons.mp hsort).2
    have hsep1 : ∀ a ∈ (pushUpperLineM l st).ret, ∀ b ∈ rest, a.1 < b.1 := by
      intro a ha b hb
      rcases hsub1 a ha with rfl | hmem
      · exact (List.pairwise_cons.mp hsort).1 b hb
      · exact hsep a hmem b (by simp [hb])
    obtain ⟨hinv2, _, hmax2⟩ := ih (pushUpperLineM l st).ret hrest_sort hinv1 hsep1
    have hne1 : (pushUpperLineM l st).ret ≠ [] := pushUpperLineM_ne_nil l st
    have hne2 : (buildStackM rest (pushUpperLineM l st).ret).ret ≠ [] := by
      cases rest with
      | nil => simpa [buildStackM] using hne1
      | cons r rs =>
        have ⟨_, hne_r, _⟩ := ih (pushUpperLineM l st).ret hrest_sort hinv1 hsep1
        exact hne_r (by simp)
    refine ⟨by simpa [buildStackM] using hinv2,
      fun _ ↦ by simpa [buildStackM] using hne2, ?_⟩
    intro x _
    simp only [buildStackM, TimeM.ret_bind]
    rw [hmax2 x (Or.inr hne1)]
    have hperm1 : (rest ++ (pushUpperLineM l st).ret).Perm ((pushUpperLineM l st).ret ++ rest) :=
      List.perm_append_comm
    have hperm2 : ((l :: rest) ++ st).Perm ((l :: st) ++ rest) := by
      change (l :: (rest ++ st)).Perm (l :: (st ++ rest))
      exact List.Perm.cons l List.perm_append_comm
    rw [listMaxAff_perm hperm1, listMaxAff_perm hperm2]
    have hmax1 : listMaxAff (pushUpperLineM l st).ret x = listMaxAff (l :: st) x :=
      pushUpperLineM_maxEq l st hst hl_lt x
    -- `listMaxAff (A ++ B) = max (listMaxAff A) (listMaxAff B)` when both nonempty.
    cases rest with
    | nil => simpa using hmax1
    | cons r rs =>
      apply le_antisymm
      · rw [listMaxAff_le_iff (by simp [hne1])]
        intro a ha
        rcases List.mem_append.mp ha with ha1 | ha2
        · have hle : affEval a x ≤ listMaxAff (l :: st) x := by
            rw [← hmax1]; exact le_listMaxAff ha1 x
          obtain ⟨m, hm, hmeq⟩ := exists_mem_listMaxAff (by simp : l :: st ≠ []) x
          rw [← hmeq] at hle
          exact le_trans hle (le_listMaxAff (List.mem_append_left _ hm) x)
        · exact le_listMaxAff (List.mem_append_right _ ha2) x
      · rw [listMaxAff_le_iff (by simp)]
        intro a ha
        rcases List.mem_append.mp ha with ha1 | ha2
        · have hle : affEval a x ≤ listMaxAff (pushUpperLineM l st).ret x := by
            rw [hmax1]; exact le_listMaxAff ha1 x
          obtain ⟨m, hm, hmeq⟩ := exists_mem_listMaxAff hne1 x
          rw [← hmeq] at hle
          exact le_trans hle (le_listMaxAff (List.mem_append_left _ hm) x)
        · exact le_listMaxAff (List.mem_append_right _ ha2) x

/-- Converts a valid reversed stack into forward `UpperEnv` arrays in `O(m)` ticks. -/
private noncomputable def buildBreaksM (lines : Array (ℝ × ℝ)) (i : ℕ)
    (acc : Array ℝ) : TimeM ℕ (Array ℝ) :=
  if h : i + 1 < lines.size then
    do
      tick1
      buildBreaksM lines (i + 1) (acc.push (affX lines[i] lines[i + 1]))
  else
    pure acc
termination_by lines.size - i
decreasing_by omega

private lemma time_buildBreaksM_le (lines : Array (ℝ × ℝ)) (i : ℕ) (acc : Array ℝ) :
    (buildBreaksM lines i acc).time ≤ lines.size - i := by
  fun_induction buildBreaksM lines i acc with
  | case1 i acc h ih =>
    simp only [TimeM.time_bind, time_tick1]
    omega
  | case2 i acc h => simp

private lemma buildBreaksM_spec (lines : Array (ℝ × ℝ)) (i : ℕ) (acc : Array ℝ)
    (hacc_sz : acc.size = i) (hi : i ≤ lines.size - 1)
    (hacc_eq : ∀ j (hj : j < acc.size),
      acc[j] = affX (lines[j]'(by omega)) (lines[j + 1]'(by omega))) :
    let br := (buildBreaksM lines i acc).ret
    ∃ hsz : br.size = lines.size - 1,
      ∀ j (hj : j < br.size), br[j] = affX (lines[j]'(by omega)) (lines[j + 1]'(by omega)) := by
  fun_induction buildBreaksM lines i acc with
  | case1 i acc h ih =>
    dsimp only
    unfold buildBreaksM
    simp only [h, ↓reduceDIte, TimeM.ret_bind]
    apply ih (by simp [hacc_sz]) (by omega)
    intro j hj
    simp only [Array.size_push] at hj
    by_cases hlt : j < acc.size
    · rw [Array.getElem_push_lt hlt]
      exact hacc_eq j hlt
    · have hjeq : j = acc.size := by omega
      subst hjeq
      rw [Array.getElem_push_eq]
      simp [hacc_sz]
  | case2 i acc h =>
    dsimp only
    unfold buildBreaksM
    simp only [h, ↓reduceDIte, TimeM.ret_pure]
    exact ⟨by omega, hacc_eq⟩

/-- Constructs the upper envelope `U(L)` of a list of lines in `O(n log n)` time. -/
noncomputable def buildUpperEnvM (ls : List (ℝ × ℝ)) : TimeM ℕ UpperEnv := do
  let sorted ← sortByKeyM Prod.fst ls
  let dedup ← dedupSlopesMaxM sorted
  let revStack ← buildStackM dedup []
  TimeM.tick (revStack.length + 1)
  let lines := revStack.reverse.toArray
  let breaks ← buildBreaksM lines 0 #[]
  pure ⟨lines, breaks⟩

/-- Helper relating `StackInv` on a reversed list to strict slope and breakpoint ordering. -/
private lemma stackInv_rev_props {st : List (ℝ × ℝ)} (h : StackInv st) :
    st.reverse.Pairwise (fun a b ↦ a.1 < b.1) ∧
      ∀ i (hi : i + 2 < st.reverse.length),
        affX st.reverse[i] st.reverse[i + 1] < affX st.reverse[i + 1] st.reverse[i + 2] := by
  induction st with
  | nil => simp
  | cons l₂ rest ih =>
    cases rest with
    | nil => simp
    | cons l₁ tail =>
      obtain ⟨hpair, hbrk⟩ := ih h.2.1
      have h12 : l₁.1 < l₂.1 := h.1
      have htail_lt : ∀ a ∈ (l₁ :: tail).reverse, a.1 < l₂.1 := by
        intro a ha
        rw [List.reverse_cons, List.mem_append, List.mem_singleton] at ha
        rcases ha with hmem | rfl
        · have hle : a.1 < l₁.1 := by
            have hp := hpair
            rw [List.reverse_cons, List.pairwise_append] at hp
            exact hp.2.2 a hmem l₁ (by simp)
          exact lt_trans hle h12
        · exact h12
      constructor
      · rw [List.reverse_cons, List.pairwise_append]
        exact ⟨hpair, List.pairwise_singleton _ _, fun a ha b hb ↦ by
          have hb' : b = l₂ := by simpa using hb
          subst hb'; exact htail_lt a ha⟩
      · intro i hi
        have hlen : (l₂ :: l₁ :: tail).reverse.length = (l₁ :: tail).reverse.length + 1 := by simp
        by_cases hlt : i + 2 < (l₁ :: tail).reverse.length
        · have h0 : (l₂ :: l₁ :: tail).reverse[i]'(by omega) =
              (l₁ :: tail).reverse[i]'(by omega) := by
            have hlt0 : i < (l₁ :: tail).reverse.length := by omega
            simpa only [List.reverse_cons] using
              (List.getElem_append_left (as := (l₁ :: tail).reverse) (bs := [l₂]) hlt0
                (h' := by simp only [List.length_append, List.length_singleton]; omega))
          have h1 : (l₂ :: l₁ :: tail).reverse[i + 1]'(by omega) =
              (l₁ :: tail).reverse[i + 1]'(by omega) := by
            have hlt1 : i + 1 < (l₁ :: tail).reverse.length := by omega
            simpa only [List.reverse_cons] using
              (List.getElem_append_left (as := (l₁ :: tail).reverse) (bs := [l₂]) hlt1
                (h' := by simp only [List.length_append, List.length_singleton]; omega))
          have h2 : (l₂ :: l₁ :: tail).reverse[i + 2]'(by omega) =
              (l₁ :: tail).reverse[i + 2]'hlt := by
            simpa only [List.reverse_cons] using
              (List.getElem_append_left (as := (l₁ :: tail).reverse) (bs := [l₂]) hlt
                (h' := by simp only [List.length_append, List.length_singleton]; omega))
          rw [h0, h1, h2]
          exact hbrk i hlt
        · have hieq : i + 2 = (l₁ :: tail).reverse.length := by omega
          cases tail with
          | nil =>
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
              List.length_singleton] at hieq
            omega
          | cons l₀ tail' =>
            have hinv0 : affX l₀ l₁ < affX l₁ l₂ := h.2.2
            have htot : (l₂ :: l₁ :: l₀ :: tail').length = i + 3 := by
              simp only [List.length_reverse, List.length_cons] at hieq ⊢
              omega
            have h0 : (l₂ :: l₁ :: l₀ :: tail').reverse[i]'(by omega) = l₀ := by
              rw [List.getElem_reverse]
              have hidx : (l₂ :: l₁ :: l₀ :: tail').length - 1 - i = 2 := by omega
              simp only [hidx]
              rfl
            have h1 : (l₂ :: l₁ :: l₀ :: tail').reverse[i + 1]'(by omega) = l₁ := by
              rw [List.getElem_reverse]
              have hidx : (l₂ :: l₁ :: l₀ :: tail').length - 1 - (i + 1) = 1 := by omega
              simp only [hidx]
              rfl
            have h2 : (l₂ :: l₁ :: l₀ :: tail').reverse[i + 2]'(by omega) = l₂ := by
              rw [List.getElem_reverse]
              have hidx : (l₂ :: l₁ :: l₀ :: tail').length - 1 - (i + 2) = 0 := by omega
              simp only [hidx]
              rfl
            rw [h0, h1, h2]
            exact hinv0

/-- Validity and pointwise-maximum correctness of `buildUpperEnvM` for any nonempty list `ls`. -/
theorem buildUpperEnvM_spec {ls : List (ℝ × ℝ)} (hne : ls ≠ []) :
    let env := (buildUpperEnvM ls).ret
    env.Valid ∧ ∀ x, listMaxAff env.lines.toList x = listMaxAff ls x := by
  simp only [buildUpperEnvM, TimeM.ret_bind, TimeM.ret_pure]
  set sorted := (sortByKeyM Prod.fst ls).ret
  set dedup := (dedupSlopesMaxM sorted).ret
  set revStack := (buildStackM dedup []).ret
  set lines := revStack.reverse.toArray
  set breaks := (buildBreaksM lines 0 #[]).ret
  have hperm : sorted.Perm ls := sortByKeyM_perm Prod.fst ls
  have hsort : sorted.Pairwise (fun a b ↦ a.1 ≤ b.1) := sortByKeyM_sorted Prod.fst ls
  have hsorted_ne : sorted ≠ [] := fun h ↦ by
    have hlen := hperm.length_eq
    rw [h] at hlen
    exact hne (List.eq_nil_of_length_eq_zero (by simpa using hlen.symm))
  have hdedup_ne : dedup ≠ [] := dedupSlopesMaxM_ne_nil hsorted_ne
  have hdedup_lt : dedup.Pairwise (fun a b ↦ a.1 < b.1) := (dedupSlopesMaxM_pairwise_lt hsort).1
  obtain ⟨hinv, hst_ne, hst_max⟩ := buildStackM_spec dedup [] hdedup_lt trivial (by simp)
  have hrev_ne : revStack ≠ [] := hst_ne hdedup_ne
  have hlines_pos : 0 < lines.size := by
    simp only [lines, List.size_toArray, List.length_reverse]
    exact List.length_pos_of_ne_nil hrev_ne
  have ⟨hbr_sz, hbr_eq⟩ := buildBreaksM_spec lines 0 #[] rfl (by omega) (by simp)
  have hbr_sz' : breaks.size = lines.size - 1 := hbr_sz
  have hbr_eq' : ∀ j (hj : j < breaks.size),
      breaks[j] = affX (lines[j]'(by omega)) (lines[j + 1]'(by omega)) := hbr_eq
  obtain ⟨hpair, hbrk_step⟩ := stackInv_rev_props hinv
  have hrev_len : (buildStackM dedup []).ret.reverse.length = lines.size := by
    simp [lines, revStack]
  have hvalid : (UpperEnv.mk lines breaks).Valid := {
    nonempty := hlines_pos
    breaks_size := by dsimp only; omega
    slopes_lt := fun i j hi hj hij ↦ by
      dsimp only at hi hj ⊢
      have hi' : i < revStack.reverse.length := by omega
      have hj' : j < revStack.reverse.length := by omega
      simpa [lines, List.getElem_toArray] using
        (List.pairwise_iff_getElem.mp hpair) i j hi' hj' hij
    breaks_lt := fun i j hi hj hij ↦ by
      dsimp only at hi hj ⊢
      suffices ∀ d (k : ℕ) (hk : k + d < breaks.size), 0 < d →
          breaks[k]'(by omega) < breaks[k + d]'hk by
        simpa [show i + (j - i) = j by omega] using this (j - i) i (by omega) (by omega)
      intro d
      induction d with
      | zero => intro _ _ hd; omega
      | succ d ih =>
        intro k hk _
        by_cases hd0 : d = 0
        · subst hd0
          rw [hbr_eq' k (by omega), hbr_eq' (k + 1) hk]
          have hlt := hbrk_step k (by omega)
          simpa [lines, List.getElem_toArray] using hlt
        · have h1 := ih k (by omega) (by omega)
          have h2 : breaks[k + d]'(by omega) < breaks[k + d + 1]'hk := by
            rw [hbr_eq' (k + d) (by omega), hbr_eq' (k + d + 1) hk]
            have hlt := hbrk_step (k + d) (by omega)
            simpa [lines, List.getElem_toArray] using hlt
          exact lt_trans h1 h2
    breaks_eq := hbr_eq'
  }
  refine ⟨hvalid, fun x ↦ ?_⟩
  rw [listMaxAff_perm (List.reverse_perm revStack), hst_max x (Or.inl hdedup_ne)]
  simp only [List.append_nil]
  rw [dedupSlopesMaxM_maxEq sorted x, listMaxAff_perm hperm]

/-- Number of lines in `(buildUpperEnvM ls).ret` is at most `2 * ls.length`. -/
theorem buildUpperEnvM_lines_size_le (ls : List (ℝ × ℝ)) :
    (buildUpperEnvM ls).ret.lines.size ≤ 2 * ls.length := by
  simp only [buildUpperEnvM, TimeM.ret_bind, TimeM.ret_pure, List.size_toArray,
    List.length_reverse]
  have ham := buildStackM_amortized (dedupSlopesMaxM (sortByKeyM Prod.fst ls).ret).ret []
  simp only [List.length_nil, zero_add] at ham
  have hd := length_dedupSlopesMaxM_le (sortByKeyM Prod.fst ls).ret
  have hs := sortByKeyM_length Prod.fst ls
  omega

/-- Time complexity of `buildUpperEnvM`: `O(n log n)`. -/
theorem buildUpperEnvM_time_le (ls : List (ℝ × ℝ)) :
    (buildUpperEnvM ls).time ≤ ls.length * Nat.clog 2 ls.length + 10 * ls.length + 2 := by
  simp only [buildUpperEnvM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  set sorted := (sortByKeyM Prod.fst ls).ret
  set dedup := (dedupSlopesMaxM sorted).ret
  set revStack := (buildStackM dedup []).ret
  have h1 := sortByKeyM_time_le Prod.fst ls
  have hsorted_len : sorted.length = ls.length := sortByKeyM_length Prod.fst ls
  have h2 := time_dedupSlopesMaxM_le sorted
  have hdedup_len : dedup.length ≤ sorted.length := length_dedupSlopesMaxM_le sorted
  have h3 := buildStackM_amortized dedup []
  simp only [List.length_nil, zero_add] at h3
  have h4 := time_buildBreaksM_le revStack.reverse.toArray 0 #[]
  simp only [List.size_toArray, List.length_reverse, Nat.sub_zero] at h4
  have hrev_len : revStack.length = (buildStackM dedup []).ret.length := rfl
  omega

/-! ### `O(log n)` Evaluation and Line-Envelope Intersection Queries -/

/-- Active-segment dominance lemma: if `x` lies in the `i`-th interval of a valid `UpperEnv`,
then `env.lines[i]` attains the maximum over all lines in `env`. -/
theorem UpperEnv.active_max {env : UpperEnv} (hv : env.Valid) {i : ℕ} (hi : i < env.lines.size)
    {x : ℝ}
    (hlo : ∀ (h : 0 < i), env.breaks[i - 1]'(by have := hv.breaks_size; omega) ≤ x)
    (hhi : ∀ (h : i < env.breaks.size), x ≤ env.breaks[i]'h) :
    affEval env.lines[i] x = listMaxAff env.lines.toList x := by
  have hne : env.lines.toList ≠ [] := by
    have hpos := hv.nonempty
    intro hnil
    have hsz : env.lines.size = 0 := by simpa [Array.length_toList] using congrArg List.length hnil
    omega
  apply le_antisymm
  · exact le_listMaxAff (Array.getElem_mem_toList hi) x
  · rw [listMaxAff_le_iff hne]
    intro l hl
    rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hl
    rcases hl with ⟨j, hj, rfl⟩
    rcases lt_trichotomy j i with hji | rfl | hij
    · -- Induct upward from `j` to `i`.
      suffices ∀ d (k : ℕ) (hk : k + d ≤ i),
          affEval (env.lines[k]'(by omega)) x ≤ affEval (env.lines[k + d]'(by omega)) x by
        simpa [show j + (i - j) = i by omega] using this (i - j) j (by omega)
      intro d
      induction d with
      | zero => intro _ _; exact le_rfl
      | succ d ih =>
        intro k hk
        have h1 := ih k (by omega)
        have hstep_idx : k + d < env.breaks.size := by have := hv.breaks_size; omega
        have hbr_le : env.breaks[k + d]'hstep_idx ≤ x := by
          have hi_pos : 0 < i := by omega
          have hlo' := hlo hi_pos
          rcases eq_or_lt_of_le (show k + d ≤ i - 1 by omega) with heq | hlt
          · simpa [heq] using hlo'
          · exact le_trans (le_of_lt (hv.breaks_lt (k + d) (i - 1) hstep_idx
              (by have := hv.breaks_size; omega) hlt)) hlo'
        have hstep : affEval (env.lines[k + d]'(by omega)) x ≤
            affEval (env.lines[k + d + 1]'(by omega)) x := by
          rw [affEval_le_iff_affX_le (hv.slopes_lt (k + d) (k + d + 1) (by omega) (by omega)
            (by omega))]
          rw [← hv.breaks_eq (k + d) hstep_idx]
          exact hbr_le
        exact le_trans h1 hstep
    · exact le_rfl
    · -- Induct downward from `j` to `i`.
      suffices ∀ d (k : ℕ) (hk : i ≤ k) (hkd : k + d < env.lines.size),
          affEval (env.lines[k + d]'hkd) x ≤ affEval (env.lines[k]'(by omega)) x by
        simpa [show i + (j - i) = j by omega] using this (j - i) i le_rfl (by omega)
      intro d
      induction d with
      | zero => intro _ _ _; exact le_rfl
      | succ d ih =>
        intro k hk hkd
        have h1 := ih k hk (by omega)
        have hstep_idx : k + d < env.breaks.size := by have := hv.breaks_size; omega
        have hle_br : x ≤ env.breaks[k + d]'hstep_idx := by
          have hi_lt : i < env.breaks.size := by have := hv.breaks_size; omega
          have hhi' := hhi hi_lt
          rcases eq_or_lt_of_le (show i ≤ k + d by omega) with heq | hlt
          · simpa [heq] using hhi'
          · exact le_trans hhi' (le_of_lt (hv.breaks_lt i (k + d) hi_lt hstep_idx hlt))
        have hstep : affEval (env.lines[k + d + 1]'hkd) x ≤
            affEval (env.lines[k + d]'(by omega)) x := by
          rw [affEval_ge_iff_le_affX (hv.slopes_lt (k + d) (k + d + 1) (by omega) hkd (by omega))]
          rw [← hv.breaks_eq (k + d) hstep_idx]
          exact hle_br
        exact le_trans hstep h1

/-- Evaluates `U(L)(x)` at `x : ℝ` in `O(log n)` time via binary search on `env.breaks`. -/
noncomputable def UpperEnv.evalM (env : UpperEnv) (x : ℝ) : TimeM ℕ ℝ := do
  let idx ← binarySearchM
    (fun m ↦ if hm : m < env.breaks.size then decProp (env.breaks[m] < x) else false)
    0 env.breaks.size
  if h : idx < env.lines.size then
    let l ← arrGetM env.lines idx h
    pure (affEval l x)
  else
    pure 0

/-- Exactness of `UpperEnv.evalM`. -/
theorem UpperEnv.evalM_ret {env : UpperEnv} (hv : env.Valid) (x : ℝ) :
    (env.evalM x).ret = listMaxAff env.lines.toList x := by
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < env.breaks.size →
      (if hm' : m' < env.breaks.size then decProp (env.breaks[m'] < x) else false) = true →
      (if hm : m < env.breaks.size then decProp (env.breaks[m] < x) else false) = true := by
    intro m m' _ hmm' hm' ht
    have hm : m < env.breaks.size := by omega
    simp only [hm', ↓reduceDIte, decProp_eq_true] at ht
    simp only [hm, ↓reduceDIte, decProp_eq_true]
    rcases eq_or_lt_of_le hmm' with rfl | hlt
    · exact ht
    · exact lt_trans (hv.breaks_lt m m' hm hm' hlt) ht
  have hspec := binarySearchM_spec
    (fun m ↦ if hm : m < env.breaks.size then decProp (env.breaks[m] < x) else false) hmono
  simp only [UpperEnv.evalM, TimeM.ret_bind]
  set idx := (binarySearchM
    (fun m ↦ if hm : m < env.breaks.size then decProp (env.breaks[m] < x) else false)
    0 env.breaks.size).ret
  have hidx_lt : idx < env.lines.size := by have := hv.breaks_size; omega
  simp only [hidx_lt, ↓reduceDIte, TimeM.ret_bind, ret_arrGetM, TimeM.ret_pure]
  apply UpperEnv.active_max hv hidx_lt
  · intro hpos
    have hlt := hspec.2.2.1 (idx - 1) (Nat.zero_le _) (by omega)
    have hbr : idx - 1 < env.breaks.size := by have := hv.breaks_size; omega
    simp only [hbr, ↓reduceDIte, decProp_eq_true] at hlt
    exact le_of_lt hlt
  · intro hlt
    have hge := hspec.2.2.2 idx le_rfl hlt
    simp only [hlt, ↓reduceDIte, decProp_eq_false, not_lt] at hge
    exact hge

/-- Time bound of `UpperEnv.evalM`: at most `Nat.log 2 env.lines.size + 2` ticks. -/
theorem UpperEnv.evalM_time_le (env : UpperEnv) (x : ℝ) :
    (env.evalM x).time ≤ Nat.log 2 env.breaks.size + 2 := by
  simp only [UpperEnv.evalM, TimeM.time_bind]
  have h1 := binarySearchM_time_le
    (fun m ↦ if hm : m < env.breaks.size then decProp (env.breaks[m] < x) else false)
    0 env.breaks.size
  simp only [Nat.sub_zero] at h1
  split_ifs
  · simp only [TimeM.time_bind, time_arrGetM, TimeM.time_pure, add_zero]
    omega
  · simp only [TimeM.time_pure]
    omega

end Papers.arxiv_2401_02897
