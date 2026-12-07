module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Brüning, Anne Driemel, Alperen
   Ergür, Heiko Röglin, "On the number of iterations of the DBA algorithm", arXiv:2401.05841,
   https://arxiv.org/abs/2401.05841. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Chain
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components

/-!
# Core Definitions for DBA Iteration Bounds (`arXiv:2401.05841`)

This module defines the fundamental mathematical objects from Section 1 (`sec:prelims`,
`sec:dbadef`) and Section 2 (`sec:upperbounds`) of Frederik Brüning, Anne Driemel, Alperen Ergür,
and Heiko Röglin, *On the number of iterations of the DBA algorithm* (`arXiv:2401.05841`):

* Point sequences in Euclidean space `EuclideanSpace ℝ (Fin d)` and squared Euclidean distance.
* Warping paths `WarpingPath m₁ m₂` from `(0, 0)` to `(m₁ - 1, m₂ - 1)` with monotone step
  increments in `{(1, 0), (0, 1), (1, 1)}`, their finiteness, length bound `≤ m₁ + m₂ - 1`,
  surjectivity onto both coordinates, and contiguous fiber property.
* Dynamic time warping distance `dtwDist`, optimal warping paths, irredundant (L-turn-free)
  warping paths, and realizable optimal warping paths `realizableOptWarpingPaths`.
* Valid assignment maps `AssignmentMap n m k`, cluster index sets `clusterIndices`, mean center
  sequences `meanSeq`, total warping distance `totalWarpingDist`, and inertia `inertia`.
* DBA algorithm runs `DBARun` and the maximum-iteration counting function `dbaMaxSteps`.
* Geometric Normalization (`IsNormalized`) and Separation (`IsSeparated`) properties.
* Semi-algebraically connected sets (`IsSemiAlgebraicallyConnected`, `main.tex:185-189`) on top of
  `TauCeti.IsSemialgebraic`, realizable sign conditions, and the quadratic difference polynomial
  family `warpingDiffFamily`.
-/

public section

namespace Papers.arxiv_2401_05841

open scoped BigOperators

/-! ### Point Sequences and Squared Euclidean Distance -/

/-- A point sequence of length `m` in `ℝ^d` (`EuclideanSpace ℝ (Fin d)`). -/
abbrev PointSeq (d m : ℕ) : Type := Fin m → EuclideanSpace ℝ (Fin d)

/-- An input instance of `n` point sequences of length `m` in `ℝ^d`. -/
abbrev PointSeqInstance (d n m : ℕ) : Type := Fin n → PointSeq d m

/-- Squared Euclidean distance `‖p - q‖ ^ 2` between two points in `ℝ^d`. -/
noncomputable def sqEuclidDist {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖p - q‖ ^ 2

/-- Squared Euclidean distance equals the squared norm of the difference. -/
theorem sqEuclidDist_eq_norm_sq {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) :
    sqEuclidDist p q = ‖p - q‖ ^ 2 := by
  rfl

/-- Squared Euclidean distance is nonnegative. -/
theorem sqEuclidDist_nonneg {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sqEuclidDist p q :=
  sq_nonneg _

/-- Squared Euclidean distance is symmetric. -/
theorem sqEuclidDist_comm {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) :
    sqEuclidDist p q = sqEuclidDist q p := by
  simp [sqEuclidDist, norm_sub_rev]

/-- Squared Euclidean distance vanishes iff the points coincide. -/
theorem sqEuclidDist_eq_zero_iff {d : ℕ} {p q : EuclideanSpace ℝ (Fin d)} :
    sqEuclidDist p q = 0 ↔ p = q := by
  simp [sqEuclidDist, sub_eq_zero]

/-- Squared Euclidean distance equals the coordinatewise sum of squared differences. -/
theorem sqEuclidDist_eq_sum {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) :
    sqEuclidDist p q = ∑ r : Fin d, (p r - q r) ^ 2 := by
  rw [sqEuclidDist, EuclideanSpace.norm_eq, Real.sq_sqrt]
  · simp [Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-! ### Warping Paths -/

/-- Valid single-step transition of a warping path: increment the first coordinate, the second
coordinate, or both by `1`. -/
def IsWarpingStep {m₁ m₂ : ℕ} (a b : Fin m₁ × Fin m₂) : Prop :=
  (b.1.val = a.1.val ∧ b.2.val = a.2.val + 1) ∨
    (b.1.val = a.1.val + 1 ∧ b.2.val = a.2.val) ∨
    (b.1.val = a.1.val + 1 ∧ b.2.val = a.2.val + 1)

/-- Characterization of valid single-step transitions of a warping path. -/
theorem isWarpingStep_iff {m₁ m₂ : ℕ} (a b : Fin m₁ × Fin m₂) :
    IsWarpingStep a b ↔
      (b.1.val = a.1.val ∧ b.2.val = a.2.val + 1) ∨
        (b.1.val = a.1.val + 1 ∧ b.2.val = a.2.val) ∨
        (b.1.val = a.1.val + 1 ∧ b.2.val = a.2.val + 1) :=
  Iff.rfl

instance instDecidableIsWarpingStep {m₁ m₂ : ℕ} (a b : Fin m₁ × Fin m₂) :
    Decidable (IsWarpingStep a b) :=
  inferInstanceAs (Decidable (
    (b.1.val = a.1.val ∧ b.2.val = a.2.val + 1) ∨
      (b.1.val = a.1.val + 1 ∧ b.2.val = a.2.val) ∨
      (b.1.val = a.1.val + 1 ∧ b.2.val = a.2.val + 1)))

/-- A warping step strictly increases the coordinate sum `a.1 + a.2`. -/
theorem IsWarpingStep.sum_lt {m₁ m₂ : ℕ} {a b : Fin m₁ × Fin m₂}
    (h : IsWarpingStep a b) : a.1.val + a.2.val < b.1.val + b.2.val := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- A warping step increases each coordinate by `0` or `1`. -/
theorem IsWarpingStep.le_and_le_succ {m₁ m₂ : ℕ} {a b : Fin m₁ × Fin m₂}
    (h : IsWarpingStep a b) :
    a.1.val ≤ b.1.val ∧ b.1.val ≤ a.1.val + 1 ∧
      a.2.val ≤ b.2.val ∧ b.2.val ≤ a.2.val + 1 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- A warping path between sequences of lengths `m₁` and `m₂` (`main.tex:140-142`): a nonempty
sequence of grid pairs starting at `(0, 0)` and ending at `(m₁ - 1, m₂ - 1)` whose consecutive
increments lie in `{(0, 1), (1, 0), (1, 1)}`. -/
@[ext]
structure WarpingPath (m₁ m₂ : ℕ) where
  /-- The underlying ordered list of matched index pairs. -/
  toList : List (Fin m₁ × Fin m₂)
  /-- A warping path is nonempty. -/
  nonempty : toList ≠ []
  /-- The path starts at `(0, 0)`. -/
  head_eq : (toList.head nonempty).1.val = 0 ∧ (toList.head nonempty).2.val = 0
  /-- The path ends at `(m₁ - 1, m₂ - 1)`. -/
  last_eq : (toList.getLast nonempty).1.val + 1 = m₁ ∧
    (toList.getLast nonempty).2.val + 1 = m₂
  /-- Consecutive pairs satisfy the monotone warping-step condition. -/
  chain : toList.IsChain IsWarpingStep

instance instDecidableEqWarpingPath {m₁ m₂ : ℕ} : DecidableEq (WarpingPath m₁ m₂) := by
  intro w₁ w₂
  by_cases h : w₁.toList = w₂.toList
  · exact isTrue (WarpingPath.ext h)
  · exact isFalse fun heq ↦ h (congrArg WarpingPath.toList heq)

private theorem isChain_isWarpingStep_sum_lt {m₁ m₂ : ℕ} :
    ∀ {l : List (Fin m₁ × Fin m₂)}, l.IsChain IsWarpingStep →
      ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i < j →
        l[i].1.val + l[i].2.val + (j - i) ≤ l[j].1.val + l[j].2.val := by
  intro l hchain i j hi hj hij
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := List.isChain_iff_getElem.mp hchain j (by omega)
    have hsum := hstep.sum_lt
    by_cases hji : i = j
    · subst hji; omega
    · have := ih (by omega) (by omega)
      omega

private theorem isChain_isWarpingStep_mono {m₁ m₂ : ℕ} :
    ∀ {l : List (Fin m₁ × Fin m₂)}, l.IsChain IsWarpingStep →
      ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i ≤ j →
        l[i].1.val ≤ l[j].1.val ∧ l[i].2.val ≤ l[j].2.val := by
  intro l hchain i j hi hj hij
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this
    exact ⟨le_rfl, le_rfl⟩
  | succ j ih =>
    by_cases hji : i = j + 1
    · subst hji; exact ⟨le_rfl, le_rfl⟩
    · have hprev := ih (by omega) (by omega)
      have hstep := (List.isChain_iff_getElem.mp hchain j (by omega)).le_and_le_succ
      omega

/-- The coordinate sum strictly increases along a warping path. -/
theorem WarpingPath.sum_strictMono {m₁ m₂ : ℕ} (w : WarpingPath m₁ m₂)
    {i j : ℕ} (hi : i < w.toList.length) (hj : j < w.toList.length) (hij : i < j) :
    w.toList[i].1.val + w.toList[i].2.val < w.toList[j].1.val + w.toList[j].2.val := by
  have h := isChain_isWarpingStep_sum_lt w.chain hi hj hij
  omega

/-- Both coordinates are weakly monotone along a warping path. -/
theorem WarpingPath.coord_mono {m₁ m₂ : ℕ} (w : WarpingPath m₁ m₂)
    {i j : ℕ} (hi : i < w.toList.length) (hj : j < w.toList.length) (hij : i ≤ j) :
    w.toList[i].1.val ≤ w.toList[j].1.val ∧ w.toList[i].2.val ≤ w.toList[j].2.val :=
  isChain_isWarpingStep_mono w.chain hi hj hij

/-- A warping path has no duplicate pairs. -/
theorem WarpingPath.nodup {m₁ m₂ : ℕ} (w : WarpingPath m₁ m₂) : w.toList.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := w.sum_strictMono hi hj hlt
    dsimp only at heq
    rw [heq] at h
    exact lt_irrefl _ h
  · have h := w.sum_strictMono hj hi hgt
    dsimp only at heq
    rw [heq] at h
    exact lt_irrefl _ h

/-- Every warping path between sequences of lengths `m₁` and `m₂` has at most `m₁ + m₂ - 1`
pairs (and hence at most `m₁ + m₂` pairs, `main.tex:269`). -/
theorem WarpingPath.length_le {m₁ m₂ : ℕ} (w : WarpingPath m₁ m₂) :
    w.toList.length ≤ m₁ + m₂ - 1 := by
  have hlen : 0 < w.toList.length := List.length_pos_of_ne_nil w.nonempty
  by_cases h1 : w.toList.length = 1
  · have hlast := w.last_eq
    omega
  · have h0 : 0 < w.toList.length - 1 := by omega
    have hsum := isChain_isWarpingStep_sum_lt w.chain hlen (by omega) h0
    have hhead : w.toList[0] = w.toList.head w.nonempty := (List.head_eq_getElem w.nonempty).symm
    have hlast : w.toList[w.toList.length - 1] = w.toList.getLast w.nonempty :=
      (List.getLast_eq_getElem w.nonempty).symm
    rw [hhead, hlast] at hsum
    have hh := w.head_eq
    have hl := w.last_eq
    omega

/-- Every warping path has length at most `m₁ + m₂`. -/
theorem WarpingPath.length_le_add {m₁ m₂ : ℕ} (w : WarpingPath m₁ m₂) :
    w.toList.length ≤ m₁ + m₂ :=
  w.length_le.trans (Nat.sub_le _ _)

/-- The underlying finite set of matched pairs uniquely determines a warping path. -/
def WarpingPath.toFinset {m₁ m₂ : ℕ} (w : WarpingPath m₁ m₂) : Finset (Fin m₁ × Fin m₂) :=
  w.toList.toFinset

/-- Membership in `w.toFinset` coincides with membership in `w.toList`. -/
@[simp]
theorem WarpingPath.mem_toFinset {m₁ m₂ : ℕ} (w : WarpingPath m₁ m₂) (p : Fin m₁ × Fin m₂) :
    p ∈ w.toFinset ↔ p ∈ w.toList :=
  List.mem_toFinset (a := p) (l := w.toList)

/-- Cardinality of `w.toFinset` equals `w.toList.length`. -/
theorem WarpingPath.card_toFinset {m₁ m₂ : ℕ} (w : WarpingPath m₁ m₂) :
    w.toFinset.card = w.toList.length :=
  List.toFinset_card_of_nodup w.nodup

private theorem list_eq_of_strictMono_sum_eq_toFinset {m₁ m₂ : ℕ}
    {l₁ l₂ : List (Fin m₁ × Fin m₂)}
    (h₁ : ∀ {i j} (hi : i < l₁.length) (hj : j < l₁.length), i < j →
      l₁[i].1.val + l₁[i].2.val < l₁[j].1.val + l₁[j].2.val)
    (h₂ : ∀ {i j} (hi : i < l₂.length) (hj : j < l₂.length), i < j →
      l₂[i].1.val + l₂[i].2.val < l₂[j].1.val + l₂[j].2.val)
    (hset : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      have := (hset b).mpr (by simp)
      simp at this
  | cons a as ih =>
    cases l₂ with
    | nil =>
      have := (hset a).mp (by simp)
      simp at this
    | cons b bs =>
      have hab : a = b := by
        have ha : a ∈ b :: bs := (hset a).mp (by simp)
        have hb : b ∈ a :: as := (hset b).mpr (by simp)
        rcases List.mem_cons.mp ha with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha'
            obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hb'
            have hlt1 := h₁ (i := 0) (j := j + 1) (by simp) (by simp [hj]) (by omega)
            have hlt2 := h₂ (i := 0) (j := i + 1) (by simp) (by simp [hi]) (by omega)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt1 hlt2
            rw [heq] at hlt1
            omega
      subst hab
      congr 1
      refine ih (fun {i j} hi hj hij ↦ ?_) (fun {i j} hi hj hij ↦ ?_) (fun x ↦ ?_)
      · exact h₁ (i := i + 1) (j := j + 1) (by simpa using hi) (by simpa using hj) (by omega)
      · exact h₂ (i := i + 1) (j := j + 1) (by simpa using hi) (by simpa using hj) (by omega)
      · have hxa : x ∈ as → x ≠ a := fun hx hxeq ↦ by
          subst hxeq
          obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
          have hlt := h₁ (i := 0) (j := i + 1) (by simp) (by simp [hi]) (by omega)
          simp [heq] at hlt
        have hxb : x ∈ bs → x ≠ a := fun hx hxeq ↦ by
          subst hxeq
          obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
          have hlt := h₂ (i := 0) (j := i + 1) (by simp) (by simp [hi]) (by omega)
          simp [heq] at hlt
        constructor
        · intro hx
          have := (hset x).mp (List.mem_cons_of_mem _ hx)
          exact (List.mem_cons.mp this).resolve_left (hxa hx)
        · intro hx
          have := (hset x).mpr (List.mem_cons_of_mem _ hx)
          exact (List.mem_cons.mp this).resolve_left (hxb hx)

/-- `WarpingPath.toFinset` is injective: a warping path is uniquely determined by its set of
visited grid pairs. -/
theorem WarpingPath.toFinset_injective {m₁ m₂ : ℕ} :
    Function.Injective (WarpingPath.toFinset (m₁ := m₁) (m₂ := m₂)) := by
  intro w₁ w₂ h
  apply WarpingPath.ext
  refine list_eq_of_strictMono_sum_eq_toFinset w₁.sum_strictMono w₂.sum_strictMono fun x ↦ ?_
  simpa [WarpingPath.toFinset] using Finset.ext_iff.mp h x

noncomputable instance instFintypeWarpingPath {m₁ m₂ : ℕ} : Fintype (WarpingPath m₁ m₂) :=
  Fintype.ofInjective WarpingPath.toFinset WarpingPath.toFinset_injective

private theorem exists_mem_of_step_le_one {α : Type*} (f : α → ℕ) :
    ∀ {l : List α} (hne : l ≠ []),
      (∀ i (hi : i + 1 < l.length), f l[i + 1] ≤ f l[i] + 1) →
      ∀ v, f (l.head hne) ≤ v → v ≤ f (l.getLast hne) → ∃ x ∈ l, f x = v := by
  intro l
  induction l with
  | nil => intro hne; exact absurd rfl hne
  | cons a as ih =>
    intro hne hstep v hlo hhi
    cases as with
    | nil =>
      simp only [List.head_cons, List.getLast_singleton] at hlo hhi
      exact ⟨a, by simp, by omega⟩
    | cons b bs =>
      by_cases hva : v = f a
      · exact ⟨a, by simp, hva.symm⟩
      · have h0 := hstep 0 (by simp)
        simp only [List.head_cons] at hlo
        have hvb : f b ≤ v := by
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h0
          omega
        have hstep' : ∀ i (hi : i + 1 < (b :: bs).length),
            f (b :: bs)[i + 1] ≤ f (b :: bs)[i] + 1 := fun i hi ↦ by
          have hi' : (i + 1) + 1 < (a :: b :: bs).length := by simp at hi ⊢; omega
          simpa using hstep (i + 1) hi'
        have hhi' : v ≤ f ((b :: bs).getLast (List.cons_ne_nil b bs)) := by
          simpa [List.getLast_cons (List.cons_ne_nil b bs)] using hhi
        obtain ⟨x, hx, hfx⟩ := ih (List.cons_ne_nil b bs) hstep' v hvb hhi'
        exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

/-- Every index `i : Fin m₁` is visited by every warping path `w : WarpingPath m₁ m₂`. -/
theorem WarpingPath.exists_snd_mem {m₁ m₂ : ℕ} (w : WarpingPath m₁ m₂) (i : Fin m₁) :
    ∃ j : Fin m₂, (i, j) ∈ w.toList := by
  have hstep : ∀ r (hr : r + 1 < w.toList.length),
      w.toList[r + 1].1.val ≤ w.toList[r].1.val + 1 := fun r hr ↦
    (List.isChain_iff_getElem.mp w.chain r hr).le_and_le_succ.2.1
  obtain ⟨⟨i', j⟩, hmem, hval⟩ := exists_mem_of_step_le_one (fun p : Fin m₁ × Fin m₂ ↦ p.1.val)
    w.nonempty hstep i.val (by rw [w.head_eq.1]; exact Nat.zero_le _)
    (by have := w.last_eq.1; omega)
  have hi : i' = i := Fin.ext hval
  exact ⟨j, hi ▸ hmem⟩

/-- Every index `j : Fin m₂` is visited by every warping path `w : WarpingPath m₁ m₂`. -/
theorem WarpingPath.exists_fst_mem {m₁ m₂ : ℕ} (w : WarpingPath m₁ m₂) (j : Fin m₂) :
    ∃ i : Fin m₁, (i, j) ∈ w.toList := by
  have hstep : ∀ r (hr : r + 1 < w.toList.length),
      w.toList[r + 1].2.val ≤ w.toList[r].2.val + 1 := fun r hr ↦
    (List.isChain_iff_getElem.mp w.chain r hr).le_and_le_succ.2.2.2
  obtain ⟨⟨i, j'⟩, hmem, hval⟩ := exists_mem_of_step_le_one (fun p : Fin m₁ × Fin m₂ ↦ p.2.val)
    w.nonempty hstep j.val (by rw [w.head_eq.2]; exact Nat.zero_le _)
    (by have := w.last_eq.2; omega)
  have hj : j' = j := Fin.ext hval
  exact ⟨i, hj ▸ hmem⟩

/-- For any `j : Fin m₂`, the set of first-coordinate indices paired with `j` in a warping path
is an order interval: if `(i₁, j)` and `(i₂, j)` lie on `w` with `i₁ ≤ i ≤ i₂`, then `(i, j)`
also lies on `w` (`main.tex:332-333`). -/
theorem WarpingPath.mem_of_le_of_le_snd {m₁ m₂ : ℕ} (w : WarpingPath m₁ m₂) {j : Fin m₂}
    {i₁ i i₂ : Fin m₁} (h₁ : (i₁, j) ∈ w.toList) (h₂ : (i₂, j) ∈ w.toList)
    (hle₁ : i₁ ≤ i) (hle₂ : i ≤ i₂) : (i, j) ∈ w.toList := by
  obtain ⟨r₁, hr₁, heq₁⟩ := List.getElem_of_mem h₁
  obtain ⟨r₂, hr₂, heq₂⟩ := List.getElem_of_mem h₂
  have hrle : r₁ ≤ r₂ := by
    by_contra hlt
    have hgt : r₂ < r₁ := Nat.lt_of_not_ge hlt
    have hmono := w.coord_mono hr₂ hr₁ hgt.le
    rw [heq₁, heq₂] at hmono
    have hsum := w.sum_strictMono hr₂ hr₁ hgt
    rw [heq₁, heq₂] at hsum
    simp only at hmono hsum
    have : i₁.val ≤ i₂.val := le_trans hle₁ hle₂
    omega
  -- Restrict to the sublist from `r₁` to `r₂`
  let sub := (w.toList.drop r₁).take (r₂ - r₁ + 1)
  have hsub_len : sub.length = r₂ - r₁ + 1 := by
    simp only [sub, List.length_take, List.length_drop]
    omega
  have hsub_ne : sub ≠ [] := by
    intro h
    have : sub.length = 0 := by simp [h]
    omega
  have hsub_get : ∀ t (ht : t < sub.length), sub[t] = w.toList[r₁ + t]'(by omega) := fun t ht ↦ by
    simp [sub]
  have hstep : ∀ t (ht : t + 1 < sub.length), sub[t + 1].1.val ≤ sub[t].1.val + 1 := fun t ht ↦ by
    rw [hsub_get (t + 1) ht, hsub_get t (by omega)]
    have := (List.isChain_iff_getElem.mp w.chain (r₁ + t) (by omega)).le_and_le_succ.2.1
    simpa [Nat.add_assoc] using this
  have hhead : sub.head hsub_ne = (i₁, j) := by
    rw [List.head_eq_getElem, hsub_get 0 (by omega)]
    simpa using heq₁
  have hlast : sub.getLast hsub_ne = (i₂, j) := by
    rw [List.getLast_eq_getElem, hsub_get (sub.length - 1) (by omega)]
    have hidx : r₁ + (sub.length - 1) = r₂ := by omega
    simpa [hidx] using heq₂
  obtain ⟨p, hp_mem, hp_fst⟩ := exists_mem_of_step_le_one (fun q : Fin m₁ × Fin m₂ ↦ q.1.val)
    hsub_ne hstep i.val (by rw [hhead]; exact hle₁) (by rw [hlast]; exact hle₂)
  obtain ⟨t, ht, hpt⟩ := List.getElem_of_mem hp_mem
  rw [hsub_get t ht] at hpt
  have hmono1 := (w.coord_mono hr₁ (by omega) (Nat.le_add_right r₁ t)).2
  have hmono2 := (w.coord_mono (by omega) hr₂ (by omega : r₁ + t ≤ r₂)).2
  rw [heq₁, hpt] at hmono1
  rw [heq₂, hpt] at hmono2
  have hp_snd : p.2 = j := Fin.ext (le_antisymm hmono2 hmono1)
  have hp_eq : p = (i, j) := Prod.ext (Fin.ext hp_fst) hp_snd
  rw [← hp_eq, ← hpt]
  exact List.getElem_mem _

/-- Construct a canonical L-shaped warping path whenever `0 < m₁` and `0 < m₂`. -/
def WarpingPath.canonical {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    WarpingPath m₁ m₂ := by
  let l₁ : List (Fin m₁ × Fin m₂) :=
    (List.finRange m₁).map fun i ↦ (i, ⟨0, hm₂⟩)
  let l₂ : List (Fin m₁ × Fin m₂) :=
    ((List.finRange m₂).tail).map fun j ↦ (⟨m₁ - 1, Nat.sub_lt hm₁ Nat.one_pos⟩, j)
  refine ⟨l₁ ++ l₂, ?_, ?_, ?_, ?_⟩
  · intro h
    have hlen : (l₁ ++ l₂).length = 0 := by simp [h]
    simp only [l₁, List.length_append, List.length_map, List.length_finRange] at hlen
    omega
  · have hl₁_ne : l₁ ≠ [] := by
      intro h
      have hlen : l₁.length = 0 := by simp [h]
      simp only [l₁, List.length_map, List.length_finRange] at hlen
      omega
    rw [List.head_append_of_ne_nil hl₁_ne, List.head_eq_getElem]
    simp [l₁]
  · by_cases hm₂1 : m₂ = 1
    · subst hm₂1
      have hl₂ : l₂ = [] := by simp [l₂, List.finRange_succ]
      simp only [hl₂, List.append_nil]
      rw [List.getLast_eq_getElem]
      simp [l₁]
      omega
    · have hl₂_ne : l₂ ≠ [] := by
        intro h
        have hlen : l₂.length = 0 := by simp [h]
        simp only [l₂, List.length_map, List.length_tail, List.length_finRange] at hlen
        omega
      rw [List.getLast_append_of_ne_nil _ hl₂_ne, List.getLast_eq_getElem]
      simp [l₂]
      omega
  · rw [List.isChain_iff_getElem]
    intro r hr
    have hl₁_len : l₁.length = m₁ := by simp [l₁]
    have hl₂_len : l₂.length = m₂ - 1 := by simp [l₂]
    by_cases hr1 : r + 1 < m₁
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      simp [l₁, IsWarpingStep]
    · by_cases hr2 : r + 1 = m₁
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp only [l₁, l₂, List.length_map, List.length_finRange, List.getElem_map,
          List.getElem_tail, List.getElem_finRange, Fin.val_cast, Fin.val_mk, IsWarpingStep]
        left
        exact ⟨by omega, by omega⟩
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [l₂, List.getElem_map, List.getElem_tail, List.getElem_finRange,
          Fin.val_cast, Fin.val_mk, IsWarpingStep]
        left
        exact ⟨trivial, by omega⟩

/-- `WarpingPath m₁ m₂` is nonempty whenever `0 < m₁` and `0 < m₂`. -/
theorem WarpingPath.nonempty_of_pos {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    Nonempty (WarpingPath m₁ m₂) :=
  ⟨WarpingPath.canonical hm₁ hm₂⟩

/-! ### Dynamic Time Warping Distance and Irredundant Warping Paths -/

/-- The cost of a warping path `w` between two point sequences `γ₁` and `γ₂` (`main.tex:145`). -/
noncomputable def warpingCost {d m₁ m₂ : ℕ} (γ₁ : PointSeq d m₁) (γ₂ : PointSeq d m₂)
    (w : WarpingPath m₁ m₂) : ℝ :=
  ∑ p ∈ w.toFinset, sqEuclidDist (γ₁ p.1) (γ₂ p.2)

/-- Warping cost is nonnegative. -/
theorem warpingCost_nonneg {d m₁ m₂ : ℕ} (γ₁ : PointSeq d m₁) (γ₂ : PointSeq d m₂)
    (w : WarpingPath m₁ m₂) : 0 ≤ warpingCost γ₁ γ₂ w :=
  Finset.sum_nonneg (s := w.toFinset) fun _ _ ↦ sqEuclidDist_nonneg _ _

/-- Warping cost can also be written as a sum along `w.toList`. -/
theorem warpingCost_eq_list_sum {d m₁ m₂ : ℕ} (γ₁ : PointSeq d m₁) (γ₂ : PointSeq d m₂)
    (w : WarpingPath m₁ m₂) :
    warpingCost γ₁ γ₂ w = (w.toList.map fun p ↦ sqEuclidDist (γ₁ p.1) (γ₂ p.2)).sum := by
  rw [warpingCost, WarpingPath.toFinset, List.sum_toFinset _ w.nodup]

/-- A warping path `w` is optimal between `γ₁` and `γ₂` if its cost is at most the cost of every
other warping path (`main.tex:146-147`). -/
def IsOptimalWarpingPath {d m₁ m₂ : ℕ} (γ₁ : PointSeq d m₁) (γ₂ : PointSeq d m₂)
    (w : WarpingPath m₁ m₂) : Prop :=
  ∀ w' : WarpingPath m₁ m₂, warpingCost γ₁ γ₂ w ≤ warpingCost γ₁ γ₂ w'

/-- Characterization of optimal warping paths. -/
theorem isOptimalWarpingPath_iff {d m₁ m₂ : ℕ} {γ₁ : PointSeq d m₁} {γ₂ : PointSeq d m₂}
    {w : WarpingPath m₁ m₂} :
    IsOptimalWarpingPath γ₁ γ₂ w ↔
      ∀ w' : WarpingPath m₁ m₂, warpingCost γ₁ γ₂ w ≤ warpingCost γ₁ γ₂ w' :=
  Iff.rfl

/-- A warping path `w` is uniquely optimal between `γ₁` and `γ₂` if every other warping path has
strictly larger cost. -/
def IsUniquelyOptimalWarpingPath {d m₁ m₂ : ℕ} (γ₁ : PointSeq d m₁) (γ₂ : PointSeq d m₂)
    (w : WarpingPath m₁ m₂) : Prop :=
  ∀ w' : WarpingPath m₁ m₂, w' ≠ w → warpingCost γ₁ γ₂ w < warpingCost γ₁ γ₂ w'

/-- Characterization of uniquely optimal warping paths. -/
theorem isUniquelyOptimalWarpingPath_iff {d m₁ m₂ : ℕ} {γ₁ : PointSeq d m₁} {γ₂ : PointSeq d m₂}
    {w : WarpingPath m₁ m₂} :
    IsUniquelyOptimalWarpingPath γ₁ γ₂ w ↔
      ∀ w' : WarpingPath m₁ m₂, w' ≠ w → warpingCost γ₁ γ₂ w < warpingCost γ₁ γ₂ w' :=
  Iff.rfl

/-- Dynamic time warping distance `d_DTW(γ₁, γ₂)` (`main.tex:145`), defined as the minimum warping
path cost (and `0` when no warping path exists). -/
noncomputable def dtwDist {d m₁ m₂ : ℕ} (γ₁ : PointSeq d m₁) (γ₂ : PointSeq d m₂) : ℝ :=
  if h : (Finset.univ : Finset (WarpingPath m₁ m₂)).Nonempty then
    (Finset.univ.image (warpingCost γ₁ γ₂)).min' (h.image _)
  else 0

/-- Every nonempty pair of point sequences admits an optimal warping path achieving `dtwDist`. -/
theorem exists_isOptimalWarpingPath {d m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (γ₁ : PointSeq d m₁) (γ₂ : PointSeq d m₂) :
    ∃ w : WarpingPath m₁ m₂, IsOptimalWarpingPath γ₁ γ₂ w ∧
      warpingCost γ₁ γ₂ w = dtwDist γ₁ γ₂ := by
  have hne : (Finset.univ : Finset (WarpingPath m₁ m₂)).Nonempty :=
    ⟨WarpingPath.canonical hm₁ hm₂, Finset.mem_univ _⟩
  have hmem := Finset.min'_mem (Finset.univ.image (warpingCost γ₁ γ₂)) (hne.image _)
  obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hmem
  refine ⟨w, fun w' ↦ ?_, by simp [dtwDist, hne, hw]⟩
  rw [hw]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ w'))

/-- An optimal warping path achieves `dtwDist`. -/
theorem IsOptimalWarpingPath.cost_eq_dtwDist {d m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {γ₁ : PointSeq d m₁} {γ₂ : PointSeq d m₂} {w : WarpingPath m₁ m₂}
    (hw : IsOptimalWarpingPath γ₁ γ₂ w) : warpingCost γ₁ γ₂ w = dtwDist γ₁ γ₂ := by
  obtain ⟨w₀, hw₀, hcost⟩ := exists_isOptimalWarpingPath hm₁ hm₂ γ₁ γ₂
  exact hcost ▸ le_antisymm (hw w₀) (hw₀ w)

/-- A warping path is *irredundant* (L-turn-free) if it never takes an orthogonal corner
`(i, j) → (i + 1, j) → (i + 1, j + 1)` or `(i, j) → (i, j + 1) → (i + 1, j + 1)`, which could
always be shortcut by the diagonal step `(i, j) → (i + 1, j + 1)` without increasing cost
(`main.tex:241`). -/
def WarpingPath.IsIrredundant {m₁ m₂ : ℕ} (w : WarpingPath m₁ m₂) : Prop :=
  ∀ r (hr : r + 2 < w.toList.length),
    ¬(w.toList[r + 2].1.val = w.toList[r].1.val + 1 ∧
      w.toList[r + 2].2.val = w.toList[r].2.val + 1)

/-- Finite-index characterization of `WarpingPath.IsIrredundant`. -/
theorem WarpingPath.isIrredundant_iff_fin {m₁ m₂ : ℕ} (w : WarpingPath m₁ m₂) :
    w.IsIrredundant ↔
      ∀ r : Fin (w.toList.length - 2),
        ¬((w.toList[r.val + 2]'(by omega)).1.val = (w.toList[r.val]'(by omega)).1.val + 1 ∧
          (w.toList[r.val + 2]'(by omega)).2.val = (w.toList[r.val]'(by omega)).2.val + 1) :=
  ⟨fun h ⟨r, hr⟩ ↦ h r (by omega), fun h r hr ↦ h ⟨r, by omega⟩⟩

instance instDecidablePredIsIrredundant {m₁ m₂ : ℕ} :
    DecidablePred (WarpingPath.IsIrredundant (m₁ := m₁) (m₂ := m₂)) := fun w ↦
  decidable_of_iff _ (w.isIrredundant_iff_fin.symm)

/-- The finite set of irredundant (L-turn-free) warping paths `W*_{m₁, m₂}` (`main.tex:147,237`).
As shown in `exists_irredundant_isOptimalWarpingPath`, every pair of point sequences admits an
optimal warping path in this set, and every uniquely optimal warping path belongs to it. -/
noncomputable def irredundantWarpingPaths (m₁ m₂ : ℕ) : Finset (WarpingPath m₁ m₂) :=
  Finset.univ.filter WarpingPath.IsIrredundant

/-- Membership in `irredundantWarpingPaths m₁ m₂` is equivalent to `WarpingPath.IsIrredundant`. -/
theorem mem_irredundantWarpingPaths_iff {m₁ m₂ : ℕ} {w : WarpingPath m₁ m₂} :
    w ∈ irredundantWarpingPaths m₁ m₂ ↔ w.IsIrredundant := by
  simp [irredundantWarpingPaths]

/-- The set of warping paths that are optimal for some pair of point sequences in `ℝ^d`
(`main.tex:147`), parameterized by irredundancy vs. arbitrary ties. -/
def IsRealizableUniquelyOptWarpingPath (d m₁ m₂ : ℕ) (w : WarpingPath m₁ m₂) : Prop :=
  ∃ (γ₁ : PointSeq d m₁) (γ₂ : PointSeq d m₂), IsUniquelyOptimalWarpingPath γ₁ γ₂ w

/-- Characterization of `IsRealizableUniquelyOptWarpingPath`. -/
theorem isRealizableUniquelyOptWarpingPath_iff {d m₁ m₂ : ℕ} {w : WarpingPath m₁ m₂} :
    IsRealizableUniquelyOptWarpingPath d m₁ m₂ w ↔
      ∃ (γ₁ : PointSeq d m₁) (γ₂ : PointSeq d m₂), IsUniquelyOptimalWarpingPath γ₁ γ₂ w :=
  Iff.rfl

/-- Deleting the middle vertex of an L-turn yields a valid warping path of strictly smaller
length and at most the same cost. -/
private theorem exists_shortcut_of_lturn {m₁ m₂ : ℕ} (w : WarpingPath m₁ m₂)
    {r : ℕ} (hr : r + 2 < w.toList.length)
    (h1 : w.toList[r + 2].1.val = w.toList[r].1.val + 1)
    (h2 : w.toList[r + 2].2.val = w.toList[r].2.val + 1) :
    ∃ w' : WarpingPath m₁ m₂, w'.toList.length < w.toList.length ∧
      w'.toFinset ⊆ w.toFinset := by
  let l' := w.toList.eraseIdx (r + 1)
  have hl'_len : l'.length = w.toList.length - 1 := by
    simp only [l', List.length_eraseIdx, show r + 1 < w.toList.length by omega, ↓reduceIte]
  have hl'_ne : l' ≠ [] := by
    intro h
    have : l'.length = 0 := by simp [h]
    omega
  have hl'_head : l'.head hl'_ne = w.toList.head w.nonempty := by
    rw [List.head_eq_getElem, List.head_eq_getElem]
    simp [l', List.getElem_eraseIdx]
  have hl'_last : l'.getLast hl'_ne = w.toList.getLast w.nonempty := by
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
    have hge : r + 1 ≤ l'.length - 1 := by omega
    have hlt : l'.length - 1 < (w.toList.eraseIdx (r + 1)).length := by
      change l'.length - 1 < l'.length; omega
    change (w.toList.eraseIdx (r + 1))[l'.length - 1]'hlt = _
    rw [List.getElem_eraseIdx_of_ge hlt hge]
    congr 1
    omega
  have hl'_chain : l'.IsChain IsWarpingStep := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [l', List.getElem_eraseIdx]
    by_cases hi1 : i < r
    · simp only [show i < r + 1 by omega, show i + 1 < r + 1 by omega]
      exact List.isChain_iff_getElem.mp w.chain i (by omega)
    · by_cases hi2 : i = r
      · subst i
        simp only [show r < r + 1 by omega, show ¬(r + 1 < r + 1) by omega]
        exact Or.inr (Or.inr ⟨h1, h2⟩)
      · simp only [show ¬(i < r + 1) by omega, show ¬(i + 1 < r + 1) by omega]
        exact List.isChain_iff_getElem.mp w.chain (i + 1) (by omega)
  refine ⟨⟨l', hl'_ne, hl'_head ▸ w.head_eq, hl'_last ▸ w.last_eq, hl'_chain⟩, ?_, ?_⟩
  · change l'.length < w.toList.length
    omega
  intro p hp
  rw [WarpingPath.mem_toFinset] at hp ⊢
  exact List.mem_of_mem_eraseIdx hp

/-- Every uniquely optimal warping path is irredundant (L-turn-free). -/
theorem WarpingPath.isIrredundant_of_isUniquelyOptimal {d m₁ m₂ : ℕ}
    {γ₁ : PointSeq d m₁} {γ₂ : PointSeq d m₂} {w : WarpingPath m₁ m₂}
    (hw : IsUniquelyOptimalWarpingPath γ₁ γ₂ w) : w.IsIrredundant := by
  intro r hr ⟨h1, h2⟩
  obtain ⟨w', hlen, hsub⟩ := exists_shortcut_of_lturn w hr h1 h2
  have hne : w' ≠ w := fun heq ↦ by subst heq; exact lt_irrefl _ hlen
  have hlt := hw w' hne
  have hle : warpingCost γ₁ γ₂ w' ≤ warpingCost γ₁ γ₂ w :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sqEuclidDist_nonneg _ _
  linarith

/-- Every pair of nonempty point sequences admits an irredundant (L-turn-free) optimal warping
path. -/
theorem exists_irredundant_isOptimalWarpingPath {d m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (γ₁ : PointSeq d m₁) (γ₂ : PointSeq d m₂) :
    ∃ w : WarpingPath m₁ m₂, w.IsIrredundant ∧ IsOptimalWarpingPath γ₁ γ₂ w := by
  obtain ⟨w₀, hw₀, -⟩ := exists_isOptimalWarpingPath hm₁ hm₂ γ₁ γ₂
  suffices ∀ n (w : WarpingPath m₁ m₂), w.toList.length ≤ n → IsOptimalWarpingPath γ₁ γ₂ w →
      ∃ w' : WarpingPath m₁ m₂, w'.IsIrredundant ∧ IsOptimalWarpingPath γ₁ γ₂ w' from
    this w₀.toList.length w₀ le_rfl hw₀
  intro n
  induction n with
  | zero =>
    intro w hlen _
    have := List.length_pos_of_ne_nil w.nonempty
    omega
  | succ n ih =>
    intro w hlen hopt
    by_cases hirr : w.IsIrredundant
    · exact ⟨w, hirr, hopt⟩
    · simp only [WarpingPath.IsIrredundant, not_forall, not_not] at hirr
      obtain ⟨r, hr, h1, h2⟩ := hirr
      obtain ⟨w', hw'_len, hsub⟩ := exists_shortcut_of_lturn w hr h1 h2
      have hcost : warpingCost γ₁ γ₂ w' ≤ warpingCost γ₁ γ₂ w :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sqEuclidDist_nonneg _ _
      exact ih w' (by omega) fun w'' ↦ hcost.trans (hopt w'')

/-! ### Assignment Maps, Means, Total Warping Distance, and Inertia -/

/-- A valid assignment map (`main.tex:150,251`) between `n` point sequences of length `m` and a
center sequence of length `k`: a tuple of `n` warping paths in `WarpingPath m k`. -/
abbrev AssignmentMap (n m k : ℕ) : Type := Fin n → WarpingPath m k

/-- An assignment map is irredundant if every constituent warping path is irredundant. -/
def AssignmentMap.IsIrredundant {n m k : ℕ} (π : AssignmentMap n m k) : Prop :=
  ∀ i : Fin n, (π i).IsIrredundant

/-- Characterization of irredundant assignment maps. -/
theorem AssignmentMap.isIrredundant_iff {n m k : ℕ} {π : AssignmentMap n m k} :
    π.IsIrredundant ↔ ∀ i : Fin n, (π i).IsIrredundant :=
  Iff.rfl

/-- The finite set of input point indices `(j, t) : Fin n × Fin m` assigned to center `i : Fin k`
by a valid assignment map `π` (`main.tex:159`). Using index pairs preserves point multiplicities
when distinct input positions coincide in `ℝ^d`. -/
def clusterIndices {n m k : ℕ} (π : AssignmentMap n m k) (i : Fin k) :
    Finset (Fin n × Fin m) :=
  Finset.univ.filter fun p ↦ (p.2, i) ∈ (π p.1).toList

/-- Membership characterization for `clusterIndices`. -/
theorem mem_clusterIndices_iff {n m k : ℕ} (π : AssignmentMap n m k) (i : Fin k)
    (p : Fin n × Fin m) : p ∈ clusterIndices π i ↔ (p.2, i) ∈ (π p.1).toList := by
  simp [clusterIndices]

/-- Every center `i : Fin k` receives at least `n` assigned input-sequence positions
(`main.tex:283`). -/
theorem le_card_clusterIndices {n m k : ℕ} (π : AssignmentMap n m k) (i : Fin k) :
    n ≤ (clusterIndices π i).card := by
  have hex : ∀ j : Fin n, ∃ t : Fin m, (t, i) ∈ (π j).toList := fun j ↦ (π j).exists_fst_mem i
  choose t ht using hex
  have hinj : Function.Injective (fun j : Fin n ↦ (j, t j)) := fun _ _ h ↦ congrArg Prod.fst h
  have hsub : Finset.univ.image (fun j : Fin n ↦ (j, t j)) ⊆ clusterIndices π i := by
    intro p hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
    rw [mem_clusterIndices_iff]
    exact ht j
  calc n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
    _ = (Finset.univ.image (fun j : Fin n ↦ (j, t j))).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (clusterIndices π i).card := Finset.card_le_card hsub

/-- The cluster index sets over `i : Fin k` partition the union of warping-path edges across all
`n` input sequences, so their total size is the sum of warping-path lengths. -/
theorem sum_card_clusterIndices {n m k : ℕ} (π : AssignmentMap n m k) :
    ∑ i : Fin k, (clusterIndices π i).card = ∑ j : Fin n, (π j).toList.length := by
  classical
  have h1 : ∀ i : Fin k, (clusterIndices π i).card =
      ∑ j : Fin n, (Finset.univ.filter fun t : Fin m ↦ (t, i) ∈ (π j).toList).card := by
    intro i
    rw [clusterIndices, Finset.card_filter]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← (π j).card_toFinset]
  have h2 : (π j).toFinset.card =
      ∑ i : Fin k, (Finset.univ.filter fun t : Fin m ↦ (t, i) ∈ (π j).toList).card := by
    rw [Finset.card_eq_sum_ones]
    have hfilt : (π j).toFinset = Finset.univ.filter fun p : Fin m × Fin k ↦ p ∈ (π j).toList := by
      ext p; simp
    rw [hfilt, Finset.sum_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_filter]
  exact h2.symm

/-- The arithmetic mean `c_i(π)` of the input points assigned to center `i` (`main.tex:164`). -/
noncomputable def meanCenter {d n m k : ℕ} (X : PointSeqInstance d n m)
    (π : AssignmentMap n m k) (i : Fin k) : EuclideanSpace ℝ (Fin d) :=
  ((clusterIndices π i).card : ℝ)⁻¹ • ∑ p ∈ clusterIndices π i, X p.1 p.2

/-- Explicit formula for `meanCenter X π i`. -/
theorem meanCenter_eq_smul_sum {d n m k : ℕ} (X : PointSeqInstance d n m)
    (π : AssignmentMap n m k) (i : Fin k) :
    meanCenter X π i = ((clusterIndices π i).card : ℝ)⁻¹ • ∑ p ∈ clusterIndices π i, X p.1 p.2 := by
  rfl

/-- The average point sequence `C_π = (c_1(π), ..., c_k(π))` associated with `π`
(`main.tex:164`). -/
noncomputable def meanSeq {d n m k : ℕ} (X : PointSeqInstance d n m)
    (π : AssignmentMap n m k) : PointSeq d k :=
  fun i ↦ meanCenter X π i

/-- Pointwise evaluation of `meanSeq`. -/
theorem meanSeq_apply {d n m k : ℕ} (X : PointSeqInstance d n m)
    (π : AssignmentMap n m k) (i : Fin k) : meanSeq X π i = meanCenter X π i := by
  rfl

/-- Total warping distance `Ψ_π(x)` of a valid assignment map `π` with respect to a center
sequence `x` (`main.tex:151,255`). -/
noncomputable def totalWarpingDist {d n m k : ℕ} (X : PointSeqInstance d n m)
    (π : AssignmentMap n m k) (x : PointSeq d k) : ℝ :=
  ∑ j : Fin n, warpingCost (X j) x (π j)

/-- Sum expansion of `totalWarpingDist`. -/
theorem totalWarpingDist_eq_sum {d n m k : ℕ} (X : PointSeqInstance d n m)
    (π : AssignmentMap n m k) (x : PointSeq d k) :
    totalWarpingDist X π x = ∑ j : Fin n, warpingCost (X j) x (π j) := by
  rfl

/-- Total warping distance is nonnegative. -/
theorem totalWarpingDist_nonneg {d n m k : ℕ} (X : PointSeqInstance d n m)
    (π : AssignmentMap n m k) (x : PointSeq d k) : 0 ≤ totalWarpingDist X π x :=
  Finset.sum_nonneg fun j _ ↦ warpingCost_nonneg (X j) x (π j)

/-- Rewriting `Ψ_π(x)` grouped by center index `i : Fin k` (`main.tex:255`). -/
theorem totalWarpingDist_eq_sum_clusterIndices {d n m k : ℕ} (X : PointSeqInstance d n m)
    (π : AssignmentMap n m k) (x : PointSeq d k) :
    totalWarpingDist X π x =
      ∑ i : Fin k, ∑ p ∈ clusterIndices π i, sqEuclidDist (X p.1 p.2) (x i) := by
  classical
  calc totalWarpingDist X π x
      = ∑ j : Fin n, ∑ p ∈ (π j).toFinset, sqEuclidDist (X j p.1) (x p.2) := rfl
    _ = ∑ j : Fin n, ∑ p : Fin m × Fin k,
          if p ∈ (π j).toList then sqEuclidDist (X j p.1) (x p.2) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext p; simp
    _ = ∑ j : Fin n, ∑ i : Fin k, ∑ t : Fin m,
          if (t, i) ∈ (π j).toList then sqEuclidDist (X j t) (x i) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Fintype.sum_prod_type_right]
    _ = ∑ i : Fin k, ∑ j : Fin n, ∑ t : Fin m,
          if (t, i) ∈ (π j).toList then sqEuclidDist (X j t) (x i) else 0 := Finset.sum_comm
    _ = ∑ i : Fin k, ∑ p ∈ clusterIndices π i, sqEuclidDist (X p.1 p.2) (x i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [clusterIndices, Finset.sum_filter, Fintype.sum_prod_type]

/-- The inertia `I_π = ∑_i ∑_{y ∈ S_i(π)} (‖y‖² - ‖c_i(π)‖²)` of an assignment map `π`
(`main.tex:257`). -/
noncomputable def inertia {d n m k : ℕ} (X : PointSeqInstance d n m)
    (π : AssignmentMap n m k) : ℝ :=
  ∑ i : Fin k, ∑ p ∈ clusterIndices π i, (‖X p.1 p.2‖ ^ 2 - ‖meanCenter X π i‖ ^ 2)

/-- Sum expansion of `inertia`. -/
theorem inertia_eq_sum {d n m k : ℕ} (X : PointSeqInstance d n m)
    (π : AssignmentMap n m k) :
    inertia X π =
      ∑ i : Fin k, ∑ p ∈ clusterIndices π i, (‖X p.1 p.2‖ ^ 2 - ‖meanCenter X π i‖ ^ 2) := by
  rfl

/-- An assignment map `π` is optimal with respect to center sequence `C` if each constituent
warping path `π j` is optimal between `X j` and `C` (`main.tex:150`). -/
def IsOptimalAssignment {d n m k : ℕ} (X : PointSeqInstance d n m) (C : PointSeq d k)
    (π : AssignmentMap n m k) : Prop :=
  ∀ j : Fin n, IsOptimalWarpingPath (X j) C (π j)

/-- Characterization of optimal assignment maps. -/
theorem isOptimalAssignment_iff {d n m k : ℕ} {X : PointSeqInstance d n m} {C : PointSeq d k}
    {π : AssignmentMap n m k} :
    IsOptimalAssignment X C π ↔ ∀ j : Fin n, IsOptimalWarpingPath (X j) C (π j) :=
  Iff.rfl

/-- An optimal assignment minimizes `totalWarpingDist X · C` over all valid assignments. -/
theorem IsOptimalAssignment.totalWarpingDist_le {d n m k : ℕ} {X : PointSeqInstance d n m}
    {C : PointSeq d k} {π : AssignmentMap n m k} (hπ : IsOptimalAssignment X C π)
    (π' : AssignmentMap n m k) : totalWarpingDist X π C ≤ totalWarpingDist X π' C :=
  Finset.sum_le_sum fun j _ ↦ hπ j (π' j)

/-- Squared Euclidean distance between two center point sequences
`‖C₁ - C₂‖² := ∑_{i=1}^k ‖C₁ i - C₂ i‖²` (`main.tex:262`). -/
noncomputable def seqSqDist {d k : ℕ} (C₁ C₂ : PointSeq d k) : ℝ :=
  ∑ i : Fin k, sqEuclidDist (C₁ i) (C₂ i)

/-- Sum expansion of `seqSqDist`. -/
theorem seqSqDist_eq_sum {d k : ℕ} (C₁ C₂ : PointSeq d k) :
    seqSqDist C₁ C₂ = ∑ i : Fin k, sqEuclidDist (C₁ i) (C₂ i) := by
  rfl

/-- `seqSqDist` is nonnegative. -/
theorem seqSqDist_nonneg {d k : ℕ} (C₁ C₂ : PointSeq d k) : 0 ≤ seqSqDist C₁ C₂ :=
  Finset.sum_nonneg fun _ _ ↦ sqEuclidDist_nonneg _ _

/-! ### DBA Algorithm Execution Model -/

/-- A `T`-step run of the DBA algorithm (`main.tex:168-173`): a sequence of `T + 1` valid
assignment maps `π 0, π 1, ..., π T` where for every step `j < T`, `π (j + 1)` is an optimal
assignment map for `C_{π j}` that strictly reduces the total warping distance at `C_{π j}`
(`main.tex:213,223,280`). -/
structure DBARun {d n m : ℕ} (X : PointSeqInstance d n m) (k T : ℕ) where
  /-- The assignment map at iteration `j ∈ {0, ..., T}`. -/
  assign : Fin (T + 1) → AssignmentMap n m k
  /-- At each step `j < T`, `assign (j + 1)` is optimal for `meanSeq X (assign j)`. -/
  optimal_step : ∀ j : Fin T,
    IsOptimalAssignment X (meanSeq X (assign j.castSucc)) (assign j.succ)
  /-- Each non-terminating step strictly decreases the total warping cost. -/
  strict_decrease : ∀ j : Fin T,
    totalWarpingDist X (assign j.succ) (meanSeq X (assign j.castSucc)) <
      totalWarpingDist X (assign j.castSucc) (meanSeq X (assign j.castSucc))

/-- A DBA run is irredundant if every optimal assignment map computed at steps `j = 1, ..., T`
consists of irredundant (L-turn-free) warping paths (the initial assignment `π₀` may be
arbitrary). -/
def DBARun.IsIrredundant {d n m k T : ℕ} {X : PointSeqInstance d n m}
    (run : DBARun X k T) : Prop :=
  ∀ j : Fin T, (run.assign j.succ).IsIrredundant

/-- Characterization of irredundant DBA runs. -/
theorem DBARun.isIrredundant_iff {d n m k T : ℕ} {X : PointSeqInstance d n m}
    {run : DBARun X k T} :
    run.IsIrredundant ↔ ∀ j : Fin T, (run.assign j.succ).IsIrredundant :=
  Iff.rfl

/-- A DBA run has converged at step `T` if no valid assignment map strictly improves the total
warping distance at the final average sequence `meanSeq X (run.assign (Fin.last T))`. -/
def DBARun.IsConverged {d n m k T : ℕ} {X : PointSeqInstance d n m}
    (run : DBARun X k T) : Prop :=
  IsOptimalAssignment X (meanSeq X (run.assign (Fin.last T))) (run.assign (Fin.last T))

/-- Characterization of converged DBA runs. -/
theorem DBARun.isConverged_iff {d n m k T : ℕ} {X : PointSeqInstance d n m}
    {run : DBARun X k T} :
    run.IsConverged ↔
      IsOptimalAssignment X (meanSeq X (run.assign (Fin.last T))) (run.assign (Fin.last T)) :=
  Iff.rfl

/-- Worst-case number of iterations `T` performed by any irredundant DBA run on input `X`
(bounded above by the number of valid assignment maps, hence well-defined via `sSup`). -/
noncomputable def dbaMaxSteps {d n m : ℕ} (k : ℕ) (X : PointSeqInstance d n m) : ℕ :=
  sSup {T : ℕ | ∃ run : DBARun X k T, run.IsIrredundant}

/-- If every irredundant DBA run on `X` has at most `N` steps, then `dbaMaxSteps k X ≤ N`. -/
theorem dbaMaxSteps_le {d n m : ℕ} {k N : ℕ} {X : PointSeqInstance d n m}
    (h : ∀ T (run : DBARun X k T), run.IsIrredundant → T ≤ N) :
    dbaMaxSteps k X ≤ N := by
  refine csSup_le' ?_
  rintro T ⟨run, hirr⟩
  exact h T run hirr

/-- Any irredundant `T`-step DBA run gives a lower bound `T ≤ dbaMaxSteps k X` once steps are
uniformly bounded above. -/
theorem le_dbaMaxSteps {d n m : ℕ} {k T N : ℕ} {X : PointSeqInstance d n m}
    (hbdd : ∀ T' (run : DBARun X k T'), run.IsIrredundant → T' ≤ N)
    (run : DBARun X k T) (hirr : run.IsIrredundant) :
    T ≤ dbaMaxSteps k X :=
  le_csSup ⟨N, fun _ ⟨r, hr⟩ ↦ hbdd _ r hr⟩ ⟨run, hirr⟩

/-! ### Geometric Normalization and Separation Properties (`main.tex:259-262`) -/

/-- **Normalization Property** (`main.tex:260`): every point `y` in every input sequence of `X`
satisfies `‖y‖² ≤ B`. -/
def IsNormalized {d n m : ℕ} (X : PointSeqInstance d n m) (B : ℝ) : Prop :=
  ∀ (j : Fin n) (t : Fin m), ‖X j t‖ ^ 2 ≤ B

/-- Characterization of `IsNormalized`. -/
theorem isNormalized_iff {d n m : ℕ} {X : PointSeqInstance d n m} {B : ℝ} :
    IsNormalized X B ↔ ∀ (j : Fin n) (t : Fin m), ‖X j t‖ ^ 2 ≤ B :=
  Iff.rfl

/-- **Separation Property** (`main.tex:261-262`): any two distinct valid assignment maps `α ≠ β`
have average point sequences at squared Euclidean distance `‖C_α - C_β‖² ≥ ε`. -/
def IsSeparated {d n m k : ℕ} (X : PointSeqInstance d n m) (ε : ℝ) : Prop :=
  ∀ α β : AssignmentMap n m k, α ≠ β → ε ≤ seqSqDist (meanSeq X α) (meanSeq X β)

/-- Characterization of `IsSeparated`. -/
theorem isSeparated_iff {d n m k : ℕ} {X : PointSeqInstance d n m} {ε : ℝ} :
    IsSeparated (k := k) X ε ↔
      ∀ α β : AssignmentMap n m k, α ≠ β → ε ≤ seqSqDist (meanSeq X α) (meanSeq X β) :=
  Iff.rfl

/-! ### Semi-Algebraically Connected Sets and Sign-Condition Components (`main.tex:185-208`) -/

/-- A semi-algebraic set `S ⊆ (σ → ℝ)` is *semi-algebraically connected* (`main.tex:188`) if it
cannot be written as the disjoint union of two nonempty relatively closed semi-algebraic
subsets. -/
def IsSemiAlgebraicallyConnected {σ : Type*} (S : Set (σ → ℝ)) : Prop :=
  TauCeti.IsSemialgebraic S ∧
    ∀ S₁ S₂ : Set (σ → ℝ),
      TauCeti.IsSemialgebraic S₁ → TauCeti.IsSemialgebraic S₂ →
      (∃ C₁, IsClosed C₁ ∧ S₁ = S ∩ C₁) → (∃ C₂, IsClosed C₂ ∧ S₂ = S ∩ C₂) →
      Disjoint S₁ S₂ → S = S₁ ∪ S₂ → S = S₁ ∨ S = S₂

/-- For a semi-algebraic subset `S ⊆ (σ → ℝ)` (with `σ` finite), semi-algebraic connectedness
coincides with topological preconnectedness (since connected components of semialgebraic sets are
semialgebraic, `TauCeti.IsSemialgebraic.connectedComponentIn`). -/
theorem isSemiAlgebraicallyConnected_iff_isPreconnected {σ : Type*} [Finite σ]
    {S : Set (σ → ℝ)} (hS : TauCeti.IsSemialgebraic S) :
    IsSemiAlgebraicallyConnected S ↔ IsPreconnected S := by
  constructor
  · intro ⟨_, hconn⟩
    by_cases hne : S.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hcomp_sa : TauCeti.IsSemialgebraic (connectedComponentIn S x) :=
        hS.connectedComponentIn x
      have hfin : (connectedComponentIn S '' S).Finite := hS.finite_image_connectedComponentIn
      -- `S` is a finite union of its connected components, each closed in `S` and semialgebraic.
      have hcomp_closed : ∀ y ∈ S, ∃ C, IsClosed C ∧ connectedComponentIn S y = S ∩ C := by
        intro y hy
        exact ⟨closure (connectedComponentIn S y), isClosed_closure, by
          ext z
          constructor
          · intro hz
            exact ⟨connectedComponentIn_subset S y hz, subset_closure hz⟩
          · rintro ⟨hzS, hzcl⟩
            have hcl : IsClosed (connectedComponent (⟨y, hy⟩ : S)) := isClosed_connectedComponent
            have hval : (⟨z, hzS⟩ : S) ∈ closure ((Subtype.val : S → σ → ℝ) ⁻¹'
                connectedComponentIn S y) := by
              rw [mem_closure_iff]
              intro U hUo hzU
              rw [isOpen_induced_iff] at hUo
              obtain ⟨V, hVo, rfl⟩ := hUo
              obtain ⟨w, hwV, hwC⟩ := mem_closure_iff.mp hzcl V hVo hzU
              exact ⟨⟨w, connectedComponentIn_subset S y hwC⟩, hwV, hwC⟩
            have hcl' : IsClosed ((Subtype.val : S → σ → ℝ) ⁻¹' connectedComponentIn S y) := by
              convert hcl using 1
              ext ⟨w, hw⟩
              simp [connectedComponentIn, hy]
            rw [hcl'.closure_eq] at hval
            exact hval⟩
      -- Show `S = connectedComponentIn S x` by splitting into `C_x` and the finite union of others
      let rest : Set (σ → ℝ) := S \ connectedComponentIn S x
      have hrest_eq : rest =
          ⋃ C ∈ (connectedComponentIn S '' S) \ {connectedComponentIn S x}, C := by
        ext z
        simp only [rest, Set.mem_sdiff, Set.mem_iUnion, Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hzS, hzx⟩
          refine ⟨connectedComponentIn S z, ⟨⟨z, hzS, rfl⟩, ?_⟩, mem_connectedComponentIn hzS⟩
          intro heq
          exact hzx (heq ▸ mem_connectedComponentIn hzS)
        · rintro ⟨C, ⟨⟨y, hyS, rfl⟩, hneC⟩, hzC⟩
          refine ⟨connectedComponentIn_subset S y hzC, fun hzx ↦ hneC ?_⟩
          exact (connectedComponentIn_eq hzC).trans (connectedComponentIn_eq hzx).symm
      have hrest_closed : ∃ C₂, IsClosed C₂ ∧ rest = S ∩ C₂ := by
        let otherComps := (connectedComponentIn S '' S) \ {connectedComponentIn S x}
        have hfin_other : otherComps.Finite := hfin.sdiff
        refine ⟨⋃ C ∈ otherComps, closure C,
          hfin_other.isClosed_biUnion fun _ _ ↦ isClosed_closure, ?_⟩
        rw [hrest_eq]
        ext z
        simp only [Set.mem_inter_iff, Set.mem_iUnion, otherComps]
        constructor
        · rintro ⟨C, hC, hzC⟩
          have hC' := hC
          obtain ⟨⟨y, hyS, rfl⟩, _⟩ := hC
          exact ⟨connectedComponentIn_subset S y hzC, connectedComponentIn S y, hC',
            subset_closure hzC⟩
        · rintro ⟨hzS, C, hC, hzcl⟩
          have hC' := hC
          obtain ⟨⟨y, hyS, rfl⟩, _⟩ := hC
          obtain ⟨K, hKc, hKeq⟩ := hcomp_closed y hyS
          have hsub : closure (connectedComponentIn S y) ⊆ K :=
            closure_minimal (hKeq ▸ Set.inter_subset_right) hKc
          have hzmem : z ∈ connectedComponentIn S y := hKeq ▸ ⟨hzS, hsub hzcl⟩
          exact ⟨connectedComponentIn S y, hC', hzmem⟩
      have hdisj : Disjoint (connectedComponentIn S x) rest := disjoint_sdiff_self_right
      have hunion : S = connectedComponentIn S x ∪ rest :=
        (Set.union_sdiff_cancel (connectedComponentIn_subset S x)).symm
      rcases hconn _ rest hcomp_sa (hS.sdiff hcomp_sa) (hcomp_closed x hx) hrest_closed
          hdisj hunion with hEq | hEq
      · rw [hEq]
        exact isPreconnected_connectedComponentIn
      · exfalso
        have : x ∈ rest := hEq ▸ hx
        exact this.2 (mem_connectedComponentIn hx)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact isPreconnected_empty
  · intro hpre
    refine ⟨hS, fun S₁ S₂ _ _ ⟨C₁, hC₁, hS₁⟩ ⟨C₂, hC₂, hS₂⟩ hdisj hunion ↦ ?_⟩
    have hsub : S ⊆ C₁ ∪ C₂ := by
      intro x hx
      rw [hunion] at hx
      rcases hx with hx1 | hx2
      · exact Or.inl ((hS₁ ▸ hx1).2)
      · exact Or.inr ((hS₂ ▸ hx2).2)
    have hdisj' : S ∩ (C₁ ∩ C₂) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hxS, hx1, hx2⟩
      have h1 : x ∈ S₁ := by rw [hS₁]; exact ⟨hxS, hx1⟩
      have h2 : x ∈ S₂ := by rw [hS₂]; exact ⟨hxS, hx2⟩
      exact Set.disjoint_left.mp hdisj h1 h2
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre C₁ C₂ hC₁ hC₂ hsub
        hdisj' with h1 | h2
    · left; rw [hS₁]; exact (Set.inter_eq_left.mpr h1).symm
    · right; rw [hS₂]; exact (Set.inter_eq_left.mpr h2).symm

/-- The sign vector `x ↦ (i ↦ sign (Q i (x)))` of a finite family of polynomials `Q` on `σ → ℝ`. -/
noncomputable def polySignVector {σ ι : Type*} (Q : ι → MvPolynomial σ ℝ) (x : σ → ℝ) :
    ι → SignType :=
  fun i ↦ SignType.sign (MvPolynomial.eval x (Q i))

/-- Pointwise evaluation of `polySignVector`. -/
theorem polySignVector_apply {σ ι : Type*} (Q : ι → MvPolynomial σ ℝ) (x : σ → ℝ) (i : ι) :
    polySignVector Q x i = SignType.sign (MvPolynomial.eval x (Q i)) := by
  rfl

/-- The realization set `{x | polySignVector Q x = ε}` of a sign condition `ε : ι → SignType`. -/
def signConditionSet {σ ι : Type*} (Q : ι → MvPolynomial σ ℝ) (ε : ι → SignType) :
    Set (σ → ℝ) :=
  {x | polySignVector Q x = ε}

/-- Membership characterization for `signConditionSet`. -/
theorem mem_signConditionSet_iff {σ ι : Type*} {Q : ι → MvPolynomial σ ℝ}
    {ε : ι → SignType} {x : σ → ℝ} :
    x ∈ signConditionSet Q ε ↔ polySignVector Q x = ε :=
  Iff.rfl

/-- Every sign-condition set of finitely many polynomials is semialgebraic. -/
theorem isSemialgebraic_signConditionSet {σ ι : Type*} [Finite ι]
    (Q : ι → MvPolynomial σ ℝ) (ε : ι → SignType) :
    TauCeti.IsSemialgebraic (signConditionSet Q ε) :=
  TauCeti.isSemialgebraic_setOf_sign_eval Q (fun s ↦ s = ε)

/-- The set of all nonempty connected components of all realizable sign conditions of a finite
polynomial family `Q` on `σ → ℝ` (`main.tex:193`). -/
def signConditionComponents {σ ι : Type*} (Q : ι → MvPolynomial σ ℝ) :
    Set (Set (σ → ℝ)) :=
  {C | ∃ x : σ → ℝ, C = connectedComponentIn (signConditionSet Q (polySignVector Q x)) x}

/-- Membership characterization for `signConditionComponents`. -/
theorem mem_signConditionComponents_iff {σ ι : Type*} {Q : ι → MvPolynomial σ ℝ}
    {C : Set (σ → ℝ)} :
    C ∈ signConditionComponents Q ↔
      ∃ x : σ → ℝ, C = connectedComponentIn (signConditionSet Q (polySignVector Q x)) x :=
  Iff.rfl

/-- The set of all connected components of realizable sign conditions of a finite polynomial
family on `σ → ℝ` (for finite `σ`, `ι`) is finite. -/
theorem finite_signConditionComponents {σ ι : Type*} [Finite σ] [Finite ι]
    (Q : ι → MvPolynomial σ ℝ) : (signConditionComponents Q).Finite := by
  have hsub : signConditionComponents Q ⊆
      ⋃ ε : ι → SignType, connectedComponentIn (signConditionSet Q ε) '' signConditionSet Q ε := by
    rintro C ⟨x, rfl⟩
    exact Set.mem_iUnion.mpr ⟨polySignVector Q x, x, rfl, rfl⟩
  exact (Set.finite_iUnion fun ε ↦
    (isSemialgebraic_signConditionSet Q ε).finite_image_connectedComponentIn).subset hsub

/-- Every element of `signConditionComponents Q` is nonempty and semi-algebraically connected. -/
theorem mem_signConditionComponents_isSemiAlgebraicallyConnected {σ ι : Type*} [Finite σ]
    [Finite ι] (Q : ι → MvPolynomial σ ℝ) {C : Set (σ → ℝ)}
    (hC : C ∈ signConditionComponents Q) :
    C.Nonempty ∧ IsSemiAlgebraicallyConnected C := by
  obtain ⟨x, rfl⟩ := hC
  have hS := isSemialgebraic_signConditionSet Q (polySignVector Q x)
  refine ⟨⟨x, mem_connectedComponentIn rfl⟩,
    (isSemiAlgebraicallyConnected_iff_isPreconnected (hS.connectedComponentIn x)).mpr
      isPreconnected_connectedComponentIn⟩

/-! ### Quadratic Warping-Cost Polynomials (`main.tex:202-208`) -/

/-- Flattening a center sequence `C : PointSeq d k` into coordinate space `(Fin k × Fin d) → ℝ`. -/
def flattenSeq {d k : ℕ} (C : PointSeq d k) : (Fin k × Fin d) → ℝ :=
  fun p ↦ C p.1 p.2

/-- Pointwise evaluation of `flattenSeq`. -/
theorem flattenSeq_apply {d k : ℕ} (C : PointSeq d k) (p : Fin k × Fin d) :
    flattenSeq C p = C p.1 p.2 := by
  rfl

/-- The quadratic polynomial `F_{γ, w}(x) = ∑_{(j₁, j₂) ∈ w} ‖γ_{j₁} - x_{j₂}‖²` encoding the
cost of warping path `w` on input sequence `γ` (`main.tex:203`). -/
noncomputable def warpingCostPoly {d m k : ℕ} (γ : PointSeq d m) (w : WarpingPath m k) :
    MvPolynomial (Fin k × Fin d) ℝ :=
  ∑ p ∈ w.toFinset, ∑ r : Fin d,
    (MvPolynomial.C (γ p.1 r) - MvPolynomial.X (p.2, r)) ^ 2

/-- Evaluating `warpingCostPoly γ w` at `flattenSeq x` yields `warpingCost γ x w`. -/
theorem eval_warpingCostPoly {d m k : ℕ} (γ : PointSeq d m) (w : WarpingPath m k)
    (x : PointSeq d k) :
    MvPolynomial.eval (flattenSeq x) (warpingCostPoly γ w) = warpingCost γ x w := by
  dsimp only [warpingCostPoly, warpingCost]
  rw [map_sum]
  refine Finset.sum_congr (rfl : w.toFinset = w.toFinset) fun p _ ↦ ?_
  simp only [map_sum, map_pow, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
    flattenSeq, sqEuclidDist_eq_sum]

private theorem mvPoly_totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add p (-q)).trans (max_le (le_max_left _ _) ?_)
  calc (-q).totalDegree = ((-1 : ℝ) • q).totalDegree := by simp
    _ ≤ q.totalDegree := MvPolynomial.totalDegree_smul_le (-1 : ℝ) q
    _ ≤ max p.totalDegree q.totalDegree := le_max_right _ _

/-- `warpingCostPoly γ w` has total degree at most `2`. -/
theorem totalDegree_warpingCostPoly_le {d m k : ℕ} (γ : PointSeq d m) (w : WarpingPath m k) :
    (warpingCostPoly γ w).totalDegree ≤ 2 := by
  refine MvPolynomial.totalDegree_finsetSum_le (s := w.toFinset) fun p _ ↦
    MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ ?_
  have hsub : (MvPolynomial.C (γ p.1 r) - MvPolynomial.X (p.2, r) :
      MvPolynomial (Fin k × Fin d) ℝ).totalDegree ≤ 1 := by
    refine (mvPoly_totalDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simp [MvPolynomial.totalDegree_C]
    · simp [MvPolynomial.totalDegree_X]
  calc ((MvPolynomial.C (γ p.1 r) - MvPolynomial.X (p.2, r)) ^ 2).totalDegree
      ≤ 2 * (MvPolynomial.C (γ p.1 r) - MvPolynomial.X (p.2, r)).totalDegree :=
        MvPolynomial.totalDegree_pow _ 2
    _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 hsub
    _ = 2 := by norm_num

/-- Index type for the quadratic difference family `ℱ` (`main.tex:207`): triples `(i, w, v)` with
`i : Fin n` and `w, v` irredundant warping paths. -/
abbrev WarpingDiffIdx (n m k : ℕ) : Type :=
  Fin n × {w : WarpingPath m k // w.IsIrredundant} × {v : WarpingPath m k // v.IsIrredundant}

/-- Cardinality of `WarpingDiffIdx n m k`. -/
theorem card_warpingDiffIdx (n m k : ℕ) :
    Fintype.card (WarpingDiffIdx n m k) = n * (irredundantWarpingPaths m k).card ^ 2 := by
  have hcard_sub : Fintype.card {w : WarpingPath m k // w.IsIrredundant} =
      (irredundantWarpingPaths m k).card := by
    have hset : Finset.univ.filter WarpingPath.IsIrredundant = irredundantWarpingPaths m k := by
      ext w; simp [mem_irredundantWarpingPaths_iff]
    rw [Fintype.card_subtype, hset]
  dsimp only [WarpingDiffIdx]
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, hcard_sub, sq]

/-- The family `ℱ = { F_{γ_i, w} - F_{γ_i, v} : 1 ≤ i ≤ n, w, v ∈ W*_{m, k} }` of quadratic
polynomials comparing irredundant warping paths (`main.tex:207`). -/
noncomputable def warpingDiffFamily {d n m k : ℕ} (X : PointSeqInstance d n m) :
    WarpingDiffIdx n m k → MvPolynomial (Fin k × Fin d) ℝ :=
  fun idx ↦ warpingCostPoly (X idx.1) idx.2.1.1 - warpingCostPoly (X idx.1) idx.2.2.1

/-- Every polynomial in `warpingDiffFamily X` has total degree at most `2`. -/
theorem totalDegree_warpingDiffFamily_le {d n m k : ℕ} (X : PointSeqInstance d n m)
    (idx : WarpingDiffIdx n m k) : (warpingDiffFamily X idx).totalDegree ≤ 2 :=
  (mvPoly_totalDegree_sub_le _ _).trans
    (max_le (totalDegree_warpingCostPoly_le _ _) (totalDegree_warpingCostPoly_le _ _))

/-- Evaluating `warpingDiffFamily X (i, w, v)` at `flattenSeq x` yields the cost difference. -/
theorem eval_warpingDiffFamily {d n m k : ℕ} (X : PointSeqInstance d n m)
    (idx : WarpingDiffIdx n m k) (x : PointSeq d k) :
    MvPolynomial.eval (flattenSeq x) (warpingDiffFamily X idx) =
      warpingCost (X idx.1) x idx.2.1.1 - warpingCost (X idx.1) x idx.2.2.1 := by
  simp [warpingDiffFamily, eval_warpingCostPoly]

end Papers.arxiv_2401_05841
