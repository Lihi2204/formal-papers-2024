module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Titov, "Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals",
arXiv:2407.14445 (2024), https://arxiv.org/abs/2407.14445. Original paper copyright (c) 2024
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2407_14445.BoundedComb

import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-!
# Staircase Partition and Measure Bound for the Boundedness Test

This module formalizes the staircase decomposition `0 = i_0 < i_1 < … < i_s < pts.length`,
dominating-interval lemma, uncovered gap intervals, and strict Lebesgue-measure upper bound
`volume (boundedUnion i pts) < (2 : ℝ≥0∞)⁻¹ ^ (i + 1)` from Section 2.1 of `arXiv:2407.14445`.

## Main declarations

- `nextStairIdx`, `staircaseAux`, `staircaseIndices`: staircase index construction.
- `staircaseIndices_props`, `staircase_elem_lt`, `staircase_step_le`, `staircase_inner_gt`:
  structural properties of the staircase indices.
- `boundedIntervalSet_dominating`, `stairX`, `stairY`, `not_mem_boundedIntervalSet_gap`:
  dominating-interval lemma and uncovered gap intervals.
- `volume_boundedUnion_lt_of_sorted`, `volume_boundedUnion_lt`: strict Lebesgue measure bound
  `claim:bounded` for sorted and unsorted monotone point lists in `[0, 1) × [0, 1)`.

## Source correspondence

- `main.tex` (`arXiv:2407.14445`):
  - `\label{claim-about-dominating-interval}`: `boundedIntervalSet_dominating`.
  - `\label{non-covered-point}`: `not_mem_boundedIntervalSet_gap`.
  - `\label{claim:bounded}`: `volume_boundedUnion_lt_of_sorted`, `volume_boundedUnion_lt`.

## Formalization Notes

- In `\label{claim-about-dominating-interval}` (`main.tex:551`), the literal assertion
  `I[k, i_j] = ∅` fails when `(g(q_{i_j}) - g(q_k)) / (q_{i_j} - q_k) = 2^{i+1}`, in which case
  `I[k, i_j] = {q_{i_j}} ≠ ∅` (`boundedIntervalSet_dominating_eq_slope_counterexample`). The
  singleton inclusion `I[k, i_j] ⊆ {q_{i_j}}` still holds everywhere and suffices for excluding
  all points `x > q_{i_j}` in the open gap intervals `(q_{i_j} + ..., q_{i_{j+1}})`.
-/

public section

namespace Papers.arxiv_2407_14445

open MeasureTheory
open scoped ENNReal

/-! ### Staircase indices, dominating interval, and uncovered gaps -/

/-- Next staircase index after `cur` in `pts` at test level `i`: the least index `m > cur`
with secant slope at most `2^(i+1)`, or `none` if none exists. -/
def nextStairIdx (i : ℕ) (pts : List (ℚ × ℚ)) (cur : ℕ) : Option ℕ :=
  ((List.range pts.length).filter fun m ↦
    decide (cur < m ∧
      (pts.getD m (0, 0)).2 - (pts.getD cur (0, 0)).2 ≤
        (2 : ℚ) ^ (i + 1) * ((pts.getD m (0, 0)).1 - (pts.getD cur (0, 0)).1))).head?

/-- Unfolding identity for `nextStairIdx`. -/
theorem nextStairIdx_def (i : ℕ) (pts : List (ℚ × ℚ)) (cur : ℕ) :
    nextStairIdx i pts cur =
      ((List.range pts.length).filter fun m ↦
        decide (cur < m ∧
          (pts.getD m (0, 0)).2 - (pts.getD cur (0, 0)).2 ≤
            (2 : ℚ) ^ (i + 1) *
              ((pts.getD m (0, 0)).1 - (pts.getD cur (0, 0)).1))).head? := by rfl

/-- Fuel-bounded recursive builder for `staircaseIndices`. -/
def staircaseAux (i : ℕ) (pts : List (ℚ × ℚ)) (cur : ℕ) : ℕ → List ℕ
  | 0 => [cur]
  | fuel + 1 =>
    match nextStairIdx i pts cur with
    | none => [cur]
    | some nxt => cur :: staircaseAux i pts nxt fuel

/-- Base equation for `staircaseAux`. -/
@[simp]
theorem staircaseAux_zero (i : ℕ) (pts : List (ℚ × ℚ)) (cur : ℕ) :
    staircaseAux i pts cur 0 = [cur] := by rfl

/-- Step equation for `staircaseAux`. -/
@[simp]
theorem staircaseAux_succ (i : ℕ) (pts : List (ℚ × ℚ)) (cur fuel : ℕ) :
    staircaseAux i pts cur (fuel + 1) =
      match nextStairIdx i pts cur with
      | none => [cur]
      | some nxt => cur :: staircaseAux i pts nxt fuel := by rfl

/-- The strictly increasing staircase index list `0 = i_0 < i_1 < … < i_s < pts.length`
associated with a point list `pts` at test level `i` (empty when `pts = []`). -/
def staircaseIndices (i : ℕ) (pts : List (ℚ × ℚ)) : List ℕ :=
  if pts.length = 0 then [] else staircaseAux i pts 0 pts.length

/-- Unfolding identity for `staircaseIndices`. -/
theorem staircaseIndices_def (i : ℕ) (pts : List (ℚ × ℚ)) :
    staircaseIndices i pts =
      if pts.length = 0 then [] else staircaseAux i pts 0 pts.length := by rfl

private lemma getD_eq_getElem_of_lt {pts : List (ℚ × ℚ)} {idx : ℕ} (h : idx < pts.length) :
    pts.getD idx (0, 0) = pts[idx] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

private lemma nextStairIdx_eq_some_iff {i : ℕ} {pts : List (ℚ × ℚ)} {cur nxt : ℕ}
    (hcur : cur < pts.length) :
    nextStairIdx i pts cur = some nxt ↔
      cur < nxt ∧ ∃ hnxt : nxt < pts.length,
        pts[nxt].2 - pts[cur].2 ≤ (2 : ℚ) ^ (i + 1) * (pts[nxt].1 - pts[cur].1) ∧
        ∀ m, cur < m → ∀ hmn : m < nxt,
          (2 : ℚ) ^ (i + 1) * ((pts[m]'(hmn.trans hnxt)).1 - pts[cur].1) <
            (pts[m]'(hmn.trans hnxt)).2 - pts[cur].2 := by
  unfold nextStairIdx
  set P : ℕ → Bool := fun m ↦ decide (cur < m ∧
    (pts.getD m (0, 0)).2 - (pts.getD cur (0, 0)).2 ≤
      (2 : ℚ) ^ (i + 1) * ((pts.getD m (0, 0)).1 - (pts.getD cur (0, 0)).1))
  have hcur_d := getD_eq_getElem_of_lt hcur
  have hpw := List.Pairwise.filter P (List.pairwise_lt_range (n := pts.length))
  constructor
  · intro h
    have hmem := List.mem_of_head? h; rw [List.mem_filter, List.mem_range] at hmem
    have hnxt : nxt < pts.length := hmem.1; have hP := hmem.2
    simp only [P, decide_eq_true_eq, hcur_d, getD_eq_getElem_of_lt hnxt] at hP
    refine ⟨hP.1, hnxt, hP.2, fun m hcm hmn ↦ ?_⟩
    have hm : m < pts.length := hmn.trans hnxt
    by_contra hle; push Not at hle
    have hm_mem : m ∈ (List.range pts.length).filter P := by
      rw [List.mem_filter, List.mem_range]; refine ⟨hm, ?_⟩
      simp only [P, decide_eq_true_eq, hcur_d, getD_eq_getElem_of_lt hm]; exact ⟨hcm, hle⟩
    cases hf : (List.range pts.length).filter P with
    | nil => simp [hf] at h
    | cons a l =>
      rw [hf] at h hpw hm_mem; simp only [List.head?_cons, Option.some.injEq] at h; subst h
      rcases List.mem_cons.mp hm_mem with rfl | hml
      · exact hmn.false
      · exact (lt_asymm hmn ((List.pairwise_cons.mp hpw).1 m hml)).elim
  · rintro ⟨hcn, hnxt, hslope, hmin⟩
    have hnxt_mem : nxt ∈ (List.range pts.length).filter P := by
      rw [List.mem_filter, List.mem_range]; refine ⟨hnxt, ?_⟩
      simp only [P, decide_eq_true_eq, hcur_d, getD_eq_getElem_of_lt hnxt]; exact ⟨hcn, hslope⟩
    cases hf : (List.range pts.length).filter P with
    | nil => simp [hf] at hnxt_mem
    | cons a l =>
      rw [hf] at hpw hnxt_mem; simp only [List.head?_cons, Option.some.injEq]
      rcases List.mem_cons.mp hnxt_mem with rfl | hal
      · rfl
      · have han : a < nxt := (List.pairwise_cons.mp hpw).1 nxt hal
        have ha_mem : a ∈ (List.range pts.length).filter P := by rw [hf]; simp
        rw [List.mem_filter, List.mem_range] at ha_mem
        have ha : a < pts.length := ha_mem.1; have hPa := ha_mem.2
        simp only [P, decide_eq_true_eq, hcur_d, getD_eq_getElem_of_lt ha] at hPa
        exact absurd hPa.2 (not_le.mpr (hmin a hPa.1 han))

private lemma nextStairIdx_eq_none_iff {i : ℕ} {pts : List (ℚ × ℚ)} {cur : ℕ}
    (hcur : cur < pts.length) :
    nextStairIdx i pts cur = none ↔
      ∀ m, cur < m → ∀ hm : m < pts.length,
        (2 : ℚ) ^ (i + 1) * (pts[m].1 - pts[cur].1) < pts[m].2 - pts[cur].2 := by
  unfold nextStairIdx; rw [List.head?_eq_none_iff, List.filter_eq_nil_iff]
  have hcur_d := getD_eq_getElem_of_lt hcur
  constructor
  · intro h m hcm hm
    have hfalse := h m (List.mem_range.mpr hm)
    simp only [decide_eq_true_eq, hcur_d, getD_eq_getElem_of_lt hm, not_and, not_le] at hfalse
    exact hfalse hcm
  · intro h m hm; rw [List.mem_range] at hm
    simp only [decide_eq_true_eq, hcur_d, getD_eq_getElem_of_lt hm, not_and, not_le]
    exact fun hcm ↦ h m hcm hm

private lemma staircaseAux_head? (i : ℕ) (pts : List (ℚ × ℚ)) (cur fuel : ℕ) :
    (staircaseAux i pts cur fuel).head? = some cur := by
  cases fuel with
  | zero => rfl
  | succ fuel => unfold staircaseAux; cases nextStairIdx i pts cur <;> rfl

private lemma staircaseAux_ne_nil (i : ℕ) (pts : List (ℚ × ℚ)) (cur fuel : ℕ) :
    staircaseAux i pts cur fuel ≠ [] := fun h ↦ by
  have := staircaseAux_head? i pts cur fuel; simp [h] at this

private lemma staircaseAux_mem_lt {i : ℕ} {pts : List (ℚ × ℚ)} :
    ∀ (fuel cur : ℕ), cur < pts.length →
      ∀ idx ∈ staircaseAux i pts cur fuel, cur ≤ idx ∧ idx < pts.length := by
  intro fuel; induction fuel with
  | zero =>
    intro cur hcur idx hidx; simp only [staircaseAux, List.mem_singleton] at hidx
    subst hidx; exact ⟨le_rfl, hcur⟩
  | succ fuel ih =>
    intro cur hcur idx hidx; unfold staircaseAux at hidx
    cases hnxt : nextStairIdx i pts cur with
    | none => simp only [hnxt, List.mem_singleton] at hidx; subst hidx; exact ⟨le_rfl, hcur⟩
    | some nxt =>
      simp only [hnxt, List.mem_cons] at hidx
      obtain ⟨hcn, hnxt_lt, _, _⟩ := (nextStairIdx_eq_some_iff hcur).mp hnxt
      rcases hidx with rfl | htail
      · exact ⟨le_rfl, hcur⟩
      · obtain ⟨h1, h2⟩ := ih nxt hnxt_lt idx htail; exact ⟨hcn.le.trans h1, h2⟩

private lemma staircaseAux_pairwise {i : ℕ} {pts : List (ℚ × ℚ)} :
    ∀ (fuel cur : ℕ), cur < pts.length → (staircaseAux i pts cur fuel).Pairwise (· < ·) := by
  intro fuel; induction fuel with
  | zero => intro cur _; simp [staircaseAux]
  | succ fuel ih =>
    intro cur hcur; unfold staircaseAux
    cases hnxt : nextStairIdx i pts cur with
    | none => simp
    | some nxt =>
      obtain ⟨hcn, hnxt_lt, _, _⟩ := (nextStairIdx_eq_some_iff hcur).mp hnxt
      rw [List.pairwise_cons]
      exact ⟨fun idx hidx ↦ lt_of_lt_of_le hcn (staircaseAux_mem_lt fuel nxt hnxt_lt idx hidx).1,
        ih nxt hnxt_lt⟩

private lemma staircaseAux_step {i : ℕ} {pts : List (ℚ × ℚ)} :
    ∀ (fuel cur : ℕ), cur < pts.length → pts.length ≤ cur + fuel + 1 →
      ∀ (j : ℕ) (hj : j + 1 < (staircaseAux i pts cur fuel).length),
        nextStairIdx i pts ((staircaseAux i pts cur fuel)[j]'(Nat.lt_of_succ_lt hj)) =
          some ((staircaseAux i pts cur fuel)[j + 1]'hj) := by
  intro fuel; induction fuel with
  | zero => intro cur _ _ j hj; simp [staircaseAux] at hj
  | succ fuel ih =>
    intro cur hcur hfuel j hj
    cases hnxt : nextStairIdx i pts cur with
    | none =>
      have hEq : staircaseAux i pts cur (fuel + 1) = [cur] := by rw [staircaseAux_succ, hnxt]
      rw [hEq] at hj; simp at hj
    | some nxt =>
      have hEq : staircaseAux i pts cur (fuel + 1) = cur :: staircaseAux i pts nxt fuel := by
        rw [staircaseAux_succ, hnxt]
      obtain ⟨hcn, hnxt_lt, _, _⟩ := (nextStairIdx_eq_some_iff hcur).mp hnxt
      have hj_cons : j + 1 < (cur :: staircaseAux i pts nxt fuel).length := hEq ▸ hj
      have hget : ∀ (k : ℕ) (hk : k < (staircaseAux i pts cur (fuel + 1)).length),
          (staircaseAux i pts cur (fuel + 1))[k]'hk =
            (cur :: staircaseAux i pts nxt fuel)[k]'(hEq ▸ hk) := fun k hk ↦ by
        simp only [hEq]
      rw [hget j (Nat.lt_of_succ_lt hj), hget (j + 1) hj]
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, hnxt]
        have hhd := staircaseAux_head? i pts nxt fuel
        have h0 : 0 < (staircaseAux i pts nxt fuel).length := Nat.lt_of_succ_lt_succ hj_cons
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at hhd; exact hhd.symm
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact ih nxt hnxt_lt (by omega) j (by simpa using hj_cons)

private lemma staircaseAux_last_none {i : ℕ} {pts : List (ℚ × ℚ)} :
    ∀ (fuel cur : ℕ), cur < pts.length → pts.length ≤ cur + fuel + 1 →
      nextStairIdx i pts
        ((staircaseAux i pts cur fuel).getLast (staircaseAux_ne_nil i pts cur fuel)) = none :=
  by
  intro fuel; induction fuel with
  | zero =>
    intro cur hcur hfuel; simp only [staircaseAux_zero, List.getLast_singleton]
    rw [nextStairIdx_eq_none_iff hcur]; intro m hcm hm; omega
  | succ fuel ih =>
    intro cur hcur hfuel
    cases hnxt : nextStairIdx i pts cur with
    | none =>
      simp [hnxt]
    | some nxt =>
      obtain ⟨hcn, hnxt_lt, _, _⟩ := (nextStairIdx_eq_some_iff hcur).mp hnxt
      have hEq : staircaseAux i pts cur (fuel + 1) = cur :: staircaseAux i pts nxt fuel := by
        rw [staircaseAux_succ, hnxt]
      have hlast : (staircaseAux i pts cur (fuel + 1)).getLast
          (staircaseAux_ne_nil i pts cur (fuel + 1)) =
          (staircaseAux i pts nxt fuel).getLast (staircaseAux_ne_nil i pts nxt fuel) := by
        simp only [hEq, List.getLast_cons (staircaseAux_ne_nil i pts nxt fuel)]
      rw [hlast]; exact ih nxt hnxt_lt (by omega)

/-- The staircase index list for a nonempty point list is strictly increasing, starts at `0`, and
lies inside `{0, …, pts.length - 1}`. -/
theorem staircaseIndices_props {i : ℕ} {pts : List (ℚ × ℚ)} (hne : pts ≠ []) :
    let L := staircaseIndices i pts
    L ≠ [] ∧ L.head? = some 0 ∧ L.Pairwise (· < ·) ∧ ∀ idx ∈ L, idx < pts.length := by
  have hpos : 0 < pts.length := List.length_pos_iff.mpr hne
  have hEq : staircaseIndices i pts = staircaseAux i pts 0 pts.length := by
    unfold staircaseIndices; simp [Nat.ne_of_gt hpos]
  rw [hEq]
  exact ⟨staircaseAux_ne_nil i pts 0 pts.length, staircaseAux_head? i pts 0 pts.length,
    staircaseAux_pairwise pts.length 0 hpos,
    fun idx hidx ↦ (staircaseAux_mem_lt pts.length 0 hpos idx hidx).2⟩

/-- Every entry of `staircaseIndices i pts` is a valid index into `pts`. -/
theorem staircase_elem_lt {i : ℕ} {pts : List (ℚ × ℚ)} (hne : pts ≠ [])
    {j : ℕ} (hj : j < (staircaseIndices i pts).length) :
    (staircaseIndices i pts)[j]'hj < pts.length :=
  (staircaseIndices_props hne).2.2.2 _ (List.getElem_mem hj)

/-- Between consecutive staircase indices `i_j < i_{j+1}`, the secant slope is at most `2^(i+1)`. -/
theorem staircase_step_le {i : ℕ} {pts : List (ℚ × ℚ)} (hne : pts ≠ [])
    {j : ℕ} (hj : j + 1 < (staircaseIndices i pts).length) :
    (pts[(staircaseIndices i pts)[j + 1]'hj]'(staircase_elem_lt hne hj)).2 -
      (pts[(staircaseIndices i pts)[j]'(Nat.lt_of_succ_lt hj)]'(
        staircase_elem_lt hne (Nat.lt_of_succ_lt hj))).2 ≤
      (2 : ℚ) ^ (i + 1) *
        ((pts[(staircaseIndices i pts)[j + 1]'hj]'(staircase_elem_lt hne hj)).1 -
          (pts[(staircaseIndices i pts)[j]'(Nat.lt_of_succ_lt hj)]'(
            staircase_elem_lt hne (Nat.lt_of_succ_lt hj))).1) := by
  have hpos : 0 < pts.length := List.length_pos_iff.mpr hne
  have hEq : staircaseIndices i pts = staircaseAux i pts 0 pts.length := by
    unfold staircaseIndices; simp [Nat.ne_of_gt hpos]
  have hcur := staircase_elem_lt (i := i) hne (Nat.lt_of_succ_lt hj)
  have hstep : nextStairIdx i pts ((staircaseIndices i pts)[j]'(Nat.lt_of_succ_lt hj)) =
      some ((staircaseIndices i pts)[j + 1]'hj) := by
    simp only [hEq] at hj ⊢; exact staircaseAux_step pts.length 0 hpos (by omega) j hj
  exact ((nextStairIdx_eq_some_iff hcur).mp hstep).2.2.1

/-- For every staircase step `j` and every index `m` strictly between `i_j` and `i_{j+1}` (where
`i_{s+1} = pts.length`), the secant slope from `i_j` to `m` is strictly greater than `2^(i+1)`. -/
theorem staircase_inner_gt {i : ℕ} {pts : List (ℚ × ℚ)} (hne : pts ≠ [])
    {j : ℕ} (hj : j < (staircaseIndices i pts).length)
    {m : ℕ} (hm : m < pts.length) (hlo : (staircaseIndices i pts)[j]'hj < m)
    (hhi : m < if h : j + 1 < (staircaseIndices i pts).length
      then (staircaseIndices i pts)[j + 1]'h else pts.length) :
    (2 : ℚ) ^ (i + 1) *
      ((pts[m]'hm).1 - (pts[(staircaseIndices i pts)[j]'hj]'(staircase_elem_lt hne hj)).1) <
      (pts[m]'hm).2 - (pts[(staircaseIndices i pts)[j]'hj]'(staircase_elem_lt hne hj)).2 := by
  have hpos : 0 < pts.length := List.length_pos_iff.mpr hne
  have hEq : staircaseIndices i pts = staircaseAux i pts 0 pts.length := by
    unfold staircaseIndices; simp [Nat.ne_of_gt hpos]
  have hcur := staircase_elem_lt (i := i) hne hj
  by_cases hj1 : j + 1 < (staircaseIndices i pts).length
  · simp only [hj1, ↓reduceDIte] at hhi
    have hstep : nextStairIdx i pts ((staircaseIndices i pts)[j]'hj) =
        some ((staircaseIndices i pts)[j + 1]'hj1) := by
      simp only [hEq] at hj1 ⊢; exact staircaseAux_step pts.length 0 hpos (by omega) j hj1
    exact ((nextStairIdx_eq_some_iff hcur).mp hstep).2.2.2 m hlo hhi
  · simp only [hj1, ↓reduceDIte] at hhi
    have hlast_idx : j = (staircaseIndices i pts).length - 1 := by omega
    have hlast_eq : (staircaseIndices i pts)[j]'hj =
        (staircaseIndices i pts).getLast (staircaseIndices_props hne).1 := by
      rw [List.getLast_eq_getElem]; congr 1
    have hnone : nextStairIdx i pts ((staircaseIndices i pts)[j]'hj) = none := by
      rw [hlast_eq]; simp only [hEq]; exact staircaseAux_last_none pts.length 0 hpos (by omega)
    exact (nextStairIdx_eq_none_iff hcur).mp hnone m hlo hm

private lemma staircase_slope_le_between {i : ℕ} {pts : List (ℚ × ℚ)} (hne : pts ≠ [])
    {h j : ℕ} (hhj : h ≤ j) (hj : j < (staircaseIndices i pts).length) :
    (pts[(staircaseIndices i pts)[j]'hj]'(staircase_elem_lt hne hj)).2 -
      (pts[(staircaseIndices i pts)[h]'(Nat.lt_of_le_of_lt hhj hj)]'(
        staircase_elem_lt hne (Nat.lt_of_le_of_lt hhj hj))).2 ≤
      (2 : ℚ) ^ (i + 1) *
        ((pts[(staircaseIndices i pts)[j]'hj]'(staircase_elem_lt hne hj)).1 -
          (pts[(staircaseIndices i pts)[h]'(Nat.lt_of_le_of_lt hhj hj)]'(
            staircase_elem_lt hne (Nat.lt_of_le_of_lt hhj hj))).1) := by
  induction j, hhj using Nat.le_induction with
  | base => simp
  | succ j hhj ih =>
    have hprev := ih (Nat.lt_of_succ_lt hj); have hstep := staircase_step_le (i := i) hne hj
    linarith

private lemma staircase_locate {i : ℕ} {pts : List (ℚ × ℚ)} (hne : pts ≠ [])
    {j k : ℕ} (hj : j < (staircaseIndices i pts).length)
    (hk : k < (staircaseIndices i pts)[j]'hj) :
    ∃ (h : ℕ) (hhj : h < j),
      (staircaseIndices i pts)[h]'(hhj.trans hj) ≤ k ∧
      k < (staircaseIndices i pts)[h + 1]'(Nat.succ_le_of_lt hhj |>.trans_lt hj) := by
  induction j with
  | zero =>
    have h0 : (staircaseIndices i pts)[0]'hj = 0 := by
      have hhd := (staircaseIndices_props (i := i) hne).2.1
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hj] at hhd
      exact Option.some.inj hhd
    omega
  | succ j ih =>
    by_cases hkj : (staircaseIndices i pts)[j]'(Nat.lt_of_succ_lt hj) ≤ k
    · exact ⟨j, Nat.lt_succ_self j, hkj, hk⟩
    · obtain ⟨h, hhj, hlo, hhi⟩ := ih (Nat.lt_of_succ_lt hj) (not_le.mp hkj)
      exact ⟨h, hhj.trans (Nat.lt_succ_self j), hlo, hhi⟩

/-- Dominating-interval lemma: for every staircase step `j` and every `k < i_{j+1}` (with
`i_{s+1} = pts.length`),
1. `I[k, i_j] ⊆ {q_{i_j}}` (so no real `x ≠ q_{i_j}` lies in `I[k, i_j]`), and
2. for every `m` with `i_j < m < pts.length`, `I[k, m] ⊆ I[i_j, m]`. -/
theorem boundedIntervalSet_dominating {i : ℕ} {pts : List (ℚ × ℚ)} (hne : pts ≠ [])
    {j : ℕ} (hj : j < (staircaseIndices i pts).length)
    {k : ℕ} (hk_hi : k < if h : j + 1 < (staircaseIndices i pts).length
      then (staircaseIndices i pts)[j + 1]'h else pts.length) :
    (boundedIntervalSet i pts k ((staircaseIndices i pts)[j]'hj) ⊆
      {((pts[(staircaseIndices i pts)[j]'hj]'(staircase_elem_lt hne hj)).1 : ℝ)}) ∧
    (∀ m, (staircaseIndices i pts)[j]'hj < m → m < pts.length →
      boundedIntervalSet i pts k m ⊆
        boundedIntervalSet i pts ((staircaseIndices i pts)[j]'hj) m) := by
  have hij := staircase_elem_lt (i := i) hne hj
  have hk_lt : k < pts.length := by
    split_ifs at hk_hi with h1
    · exact hk_hi.trans (staircase_elem_lt hne h1)
    · exact hk_hi
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
  by_cases hkj : k < (staircaseIndices i pts)[j]'hj
  · obtain ⟨h, hhj, hlo, hhi⟩ := staircase_locate (i := i) hne hj hkj
    have hh_len : h < (staircaseIndices i pts).length := hhj.trans hj
    have hh_lt := staircase_elem_lt (i := i) hne hh_len
    have hstep_hj := staircase_slope_le_between (i := i) hne hhj.le hj
    rcases eq_or_lt_of_le hlo with rfl | hhk
    · refine ⟨fun x hmem ↦ ?_, fun m hm_lo hm_hi ↦
        boundedIntervalSet_subset_of_slope_le hh_lt hij hm_hi hm_lo hstep_hj⟩
      obtain ⟨_, _, hxlo, hxhi⟩ := (mem_boundedIntervalSet_iff hh_lt hij).mp hmem
      have hdiv := (div_le_iff₀' hpow).mpr (show
          ((pts[(staircaseIndices i pts)[j]'hj]'hij).2 : ℝ) -
            (pts[(staircaseIndices i pts)[h]'hh_len]'hh_lt).2 ≤
          (2 : ℝ) ^ (i + 1) * (((pts[(staircaseIndices i pts)[j]'hj]'hij).1 : ℝ) -
            (pts[(staircaseIndices i pts)[h]'hh_len]'hh_lt).1) by exact_mod_cast hstep_hj)
      exact Set.mem_singleton_iff.mpr (le_antisymm (by linarith) hxlo)
    · have hhi' : k < if h1 : h + 1 < (staircaseIndices i pts).length
          then (staircaseIndices i pts)[h + 1]'h1 else pts.length := by
        have hh1 : h + 1 < (staircaseIndices i pts).length := Nat.succ_le_of_lt hhj |>.trans_lt hj
        simpa [hh1] using hhi
      have hhk_gt := staircase_inner_gt (i := i) hne hh_len hk_lt hhk hhi'
      have hkj_le : (pts[(staircaseIndices i pts)[j]'hj]'hij).2 - (pts[k]'hk_lt).2 ≤
          (2 : ℚ) ^ (i + 1) * ((pts[(staircaseIndices i pts)[j]'hj]'hij).1 - (pts[k]'hk_lt).1) := by
        linarith
      refine ⟨fun x hmem ↦ ?_, fun m hm_lo hm_hi ↦
        (boundedIntervalSet_subset_of_slope_ge hh_lt hk_lt hm_hi hhk hhk_gt.le).trans
          (boundedIntervalSet_subset_of_slope_le hh_lt hij hm_hi hm_lo hstep_hj)⟩
      obtain ⟨_, _, hxlo, hxhi⟩ := (mem_boundedIntervalSet_iff hk_lt hij).mp hmem
      have hdiv := (div_le_iff₀' hpow).mpr (show
          ((pts[(staircaseIndices i pts)[j]'hj]'hij).2 : ℝ) - (pts[k]'hk_lt).2 ≤
          (2 : ℝ) ^ (i + 1) *
            (((pts[(staircaseIndices i pts)[j]'hj]'hij).1 : ℝ) - (pts[k]'hk_lt).1) by
          exact_mod_cast hkj_le)
      exact Set.mem_singleton_iff.mpr (le_antisymm (by linarith) hxlo)
  · have hjk : (staircaseIndices i pts)[j]'hj ≤ k := not_lt.mp hkj
    refine ⟨fun x hmem ↦ by
      rw [boundedIntervalSet_eq_empty_of_ge hjk] at hmem
      exact False.elim hmem,
      fun m hm_lo hm_hi ↦ ?_⟩
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact Set.Subset.rfl
    · exact boundedIntervalSet_subset_of_slope_ge hij hk_lt hm_hi hlt
        (staircase_inner_gt (i := i) hne hj hk_lt hlt hk_hi).le

/-- Virtual staircase endpoint `a_j = q_{i_j}` for `j < L.length` and `1` for `j ≥ L.length`. -/
def stairX (i : ℕ) (pts : List (ℚ × ℚ)) (hne : pts ≠ []) (j : ℕ) : ℝ :=
  if h : j < (staircaseIndices i pts).length then
    ((pts[(staircaseIndices i pts)[j]'h]'(staircase_elem_lt hne h)).1 : ℝ)
  else 1

/-- Unfolding identity for `stairX`. -/
theorem stairX_def (i : ℕ) (pts : List (ℚ × ℚ)) (hne : pts ≠ []) (j : ℕ) :
    stairX i pts hne j =
      if h : j < (staircaseIndices i pts).length then
        ((pts[(staircaseIndices i pts)[j]'h]'(staircase_elem_lt hne h)).1 : ℝ)
      else 1 := by rfl

/-- Virtual staircase value `v_j = g(q_{i_j})` for `j < L.length` and `g(q_n)` (the last sample
value, strictly below `1`) for `j ≥ L.length`. -/
def stairY (i : ℕ) (pts : List (ℚ × ℚ)) (hne : pts ≠ []) (j : ℕ) : ℝ :=
  if h : j < (staircaseIndices i pts).length then
    ((pts[(staircaseIndices i pts)[j]'h]'(staircase_elem_lt hne h)).2 : ℝ)
  else ((pts[pts.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos)).2 : ℝ)

/-- Unfolding identity for `stairY`. -/
theorem stairY_def (i : ℕ) (pts : List (ℚ × ℚ)) (hne : pts ≠ []) (j : ℕ) :
    stairY i pts hne j =
      if h : j < (staircaseIndices i pts).length then
        ((pts[(staircaseIndices i pts)[j]'h]'(staircase_elem_lt hne h)).2 : ℝ)
      else
        ((pts[pts.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos)).2 : ℝ) :=
  by rfl

private lemma getElem_eq_of_eq {α : Type*} {l : List α} {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) (h : a = b) : l[a]'ha = l[b]'hb := by subst h; rfl

private lemma fst_le_of_le {pts : List (ℚ × ℚ)} (hfst : (pts.map Prod.fst).Pairwise (· < ·))
    {k m : ℕ} (hkm : k ≤ m) (hm : m < pts.length) : pts[k].1 ≤ pts[m].1 :=
  (eq_or_lt_of_le hkm).elim (fun h ↦ by subst h; exact le_rfl) fun h ↦
    (List.pairwise_iff_getElem.mp (List.pairwise_map.mp hfst) k m (h.trans hm) hm h).le

private lemma snd_le_of_le {pts : List (ℚ × ℚ)} (hsnd : (pts.map Prod.snd).Pairwise (· ≤ ·))
    {k m : ℕ} (hkm : k ≤ m) (hm : m < pts.length) : pts[k].2 ≤ pts[m].2 :=
  (eq_or_lt_of_le hkm).elim (fun h ↦ by subst h; exact le_rfl) fun h ↦
    List.pairwise_iff_getElem.mp (List.pairwise_map.mp hsnd) k m (h.trans hm) hm h

/-- Uncovered-gap lemma: for every staircase step `j`, using the virtual endpoint `q_{n+1} = 1`
and virtual value `g(q_{n+1}) = g(q_n)`, no real `x` in the open interval
`(stairX j + (stairY (j+1) - stairY j) / 2^(i+1), stairX (j+1))` lies in any `I[k, l]`. -/
theorem not_mem_boundedIntervalSet_gap {i : ℕ} {pts : List (ℚ × ℚ)} (hne : pts ≠ [])
    (hfst : (pts.map Prod.fst).Pairwise (· < ·)) (hsnd : (pts.map Prod.snd).Pairwise (· ≤ ·))
    {j : ℕ} (hj : j < (staircaseIndices i pts).length) {x : ℝ}
    (hxlo : stairX i pts hne j +
        (stairY i pts hne (j + 1) - stairY i pts hne j) / (2 : ℝ) ^ (i + 1) < x)
    (hxhi : x < stairX i pts hne (j + 1)) :
    ∀ k l, k < pts.length → l < pts.length → x ∉ boundedIntervalSet i pts k l := by
  have hpos : 0 < pts.length := List.length_pos_iff.mpr hne
  have hij := staircase_elem_lt (i := i) hne hj
  set nxt : ℕ := if h : j + 1 < (staircaseIndices i pts).length
    then (staircaseIndices i pts)[j + 1]'h else pts.length
  have hcur_lt_nxt : (staircaseIndices i pts)[j]'hj < nxt := by
    dsimp only [nxt]; split_ifs with h1
    · exact List.pairwise_iff_getElem.mp (staircaseIndices_props hne).2.2.1 j (j + 1) hj h1
        (Nat.lt_succ_self j)
    · exact hij
  have hnxt_le : nxt ≤ pts.length := by
    dsimp only [nxt]; split_ifs with h1
    · exact (staircase_elem_lt hne h1).le
    · exact le_rfl
  set m : ℕ := nxt - 1
  have hm : m < pts.length := by omega
  have hij_le_m : (staircaseIndices i pts)[j]'hj ≤ m := by omega
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
  have hx_j : stairX i pts hne j = ((pts[(staircaseIndices i pts)[j]'hj]'hij).1 : ℝ) := by
    simp [stairX, hj]
  have hy_j : stairY i pts hne j = ((pts[(staircaseIndices i pts)[j]'hj]'hij).2 : ℝ) := by
    simp [stairY, hj]
  have hval_ge : ((pts[m]'hm).2 : ℝ) ≤ stairY i pts hne (j + 1) := by
    unfold stairY; split_ifs with h1
    · have hnxt_eq : nxt = (staircaseIndices i pts)[j + 1]'h1 := by simp [nxt, h1]
      exact_mod_cast snd_le_of_le hsnd (by omega : m ≤ (staircaseIndices i pts)[j + 1]'h1)
        (staircase_elem_lt hne h1)
    · have hm_eq : m = pts.length - 1 := by simp [m, nxt, h1]
      rw [getElem_eq_of_eq hm (Nat.sub_lt hpos Nat.one_pos) hm_eq]
  have hxlo_m : ((pts[m]'hm).1 : ℝ) < x := by
    rw [hx_j, hy_j] at hxlo
    rcases eq_or_lt_of_le hij_le_m with heq | hlt
    · have hpt := getElem_eq_of_eq hm hij heq.symm
      have hnonneg : 0 ≤ (stairY i pts hne (j + 1) -
          ((pts[(staircaseIndices i pts)[j]'hj]'hij).2 : ℝ)) / (2 : ℝ) ^ (i + 1) :=
        div_nonneg (sub_nonneg.mpr (by rw [← hpt]; exact hval_ge)) hpow.le
      rw [hpt]; linarith
    · have hgt := staircase_inner_gt (i := i) hne hj hm hlt (by omega : m < nxt)
      have hdiv1 := (lt_div_iff₀' hpow).mpr (show (2 : ℝ) ^ (i + 1) *
          (((pts[m]'hm).1 : ℝ) - (pts[(staircaseIndices i pts)[j]'hj]'hij).1) <
          ((pts[m]'hm).2 : ℝ) - (pts[(staircaseIndices i pts)[j]'hj]'hij).2 by exact_mod_cast hgt)
      have hdiv2 : (((pts[m]'hm).2 : ℝ) - (pts[(staircaseIndices i pts)[j]'hj]'hij).2) /
            (2 : ℝ) ^ (i + 1) ≤
          (stairY i pts hne (j + 1) - ((pts[(staircaseIndices i pts)[j]'hj]'hij).2 : ℝ)) /
            (2 : ℝ) ^ (i + 1) :=
        div_le_div_of_nonneg_right (by linarith) hpow.le
      linarith
  have hxhi_m : x < if h : m + 1 < pts.length then ((pts[m + 1]'h).1 : ℝ) else 1 := by
    have hm1 : m + 1 = nxt := by omega
    by_cases h1 : j + 1 < (staircaseIndices i pts).length
    · have hm1_eq : m + 1 = (staircaseIndices i pts)[j + 1]'h1 := hm1.trans (by simp [nxt, h1])
      have hm1_lt : m + 1 < pts.length := by rw [hm1_eq]; exact staircase_elem_lt hne h1
      simp only [hm1_lt, ↓reduceDIte]
      rw [getElem_eq_of_eq hm1_lt (staircase_elem_lt hne h1) hm1_eq]
      simpa [stairX, h1] using hxhi
    · have hnxt_eq : nxt = pts.length := by simp [nxt, h1]
      have hm1_not : ¬ m + 1 < pts.length := by omega
      simp only [hm1_not, ↓reduceDIte]; simpa [stairX, h1] using hxhi
  have hnot_ij_m : x ∉ boundedIntervalSet i pts ((staircaseIndices i pts)[j]'hj) m := by
    intro hmem
    obtain ⟨_, _, _, hx_ub⟩ := (mem_boundedIntervalSet_iff hij hm).mp hmem
    rw [hx_j, hy_j] at hxlo
    have hdiv : (((pts[m]'hm).2 : ℝ) - (pts[(staircaseIndices i pts)[j]'hj]'hij).2) /
          (2 : ℝ) ^ (i + 1) ≤
        (stairY i pts hne (j + 1) - ((pts[(staircaseIndices i pts)[j]'hj]'hij).2 : ℝ)) /
          (2 : ℝ) ^ (i + 1) :=
      div_le_div_of_nonneg_right (by linarith) hpow.le
    linarith
  have hnot_k_m : ∀ k < pts.length, x ∉ boundedIntervalSet i pts k m := by
    intro k _ hmem
    by_cases hkm : k < m
    · have hdom := boundedIntervalSet_dominating (i := i) hne hj (by omega : k < nxt)
      rcases eq_or_lt_of_le hij_le_m with heq | hlt
      · have hpt := getElem_eq_of_eq hm hij heq.symm
        have hmem_sing := hdom.1 (heq ▸ hmem)
        rw [Set.mem_singleton_iff, ← hpt] at hmem_sing
        linarith
      · exact hnot_ij_m (hdom.2 m hlt hm hmem)
    · rw [boundedIntervalSet_eq_empty_of_ge (not_lt.mp hkm)] at hmem; exact hmem
  intro k l hk hl hmem
  by_cases hkm : k < m
  · exact hnot_k_m k hk
      ((mem_boundedIntervalSet_exists_iff (i := i) hfst hsnd hm hkm hxlo_m.le hxhi_m).mp
        ⟨l, hl, hmem⟩)
  · obtain ⟨hkl, _, hxlo_l, _⟩ := (mem_boundedIntervalSet_iff hk hl).mp hmem
    have hm1_le_l : m + 1 ≤ l := by omega
    have hm1_lt : m + 1 < pts.length := Nat.lt_of_le_of_lt hm1_le_l hl
    have hle_R : ((pts[m + 1]'hm1_lt).1 : ℝ) ≤ (pts[l]'hl).1 := by
      exact_mod_cast fst_le_of_le hfst hm1_le_l hl
    simp only [hm1_lt, ↓reduceDIte] at hxhi_m; linarith

/-- Counterexample showing that `I[k, i_j] = ∅` fails when the secant slope equals `2^{i+1}`:
for `i = 0` and sample `pts = [(0, 0), (1 / 4, 1 / 2)]` (arising from `g(q) = 2 * q` on
`[0, 3 / 8)`), the staircase is `[0, 1]` and `I[0, 1] = {1 / 4} ≠ ∅`. -/
theorem boundedIntervalSet_dominating_eq_slope_counterexample :
    let i : ℕ := 0
    let pts : List (ℚ × ℚ) := [(0, 0), (1 / 4, 1 / 2)]
    (pts.map Prod.fst).Pairwise (· < ·) ∧ (pts.map Prod.snd).Pairwise (· ≤ ·) ∧
      (∀ p ∈ pts, (0 : ℚ) ≤ p.1 ∧ p.1 < 1 ∧ (0 : ℚ) ≤ p.2 ∧ p.2 < 1) ∧
      staircaseIndices i pts = [0, 1] ∧
      boundedIntervalSet i pts 0 1 = {((1 / 4 : ℚ) : ℝ)} ∧
      boundedIntervalSet i pts 0 1 ≠ ∅ := by
  intro i pts
  have hfst : (pts.map Prod.fst).Pairwise (· < ·) :=
    List.Pairwise.cons (fun b hb ↦ by rw [List.mem_singleton.mp hb]; norm_num)
      (List.Pairwise.cons (fun _ h ↦ absurd h List.not_mem_nil) List.Pairwise.nil)
  have hsnd : (pts.map Prod.snd).Pairwise (· ≤ ·) :=
    List.Pairwise.cons (fun b hb ↦ by rw [List.mem_singleton.mp hb]; norm_num)
      (List.Pairwise.cons (fun _ h ↦ absurd h List.not_mem_nil) List.Pairwise.nil)
  have hnext0 : nextStairIdx i pts 0 = some 1 := by
    rw [nextStairIdx_def]
    have hfl : (List.range 2).filter (fun m ↦ decide (0 < m ∧
        (pts.getD m (0, 0)).2 - (pts.getD 0 (0, 0)).2 ≤
          (2 : ℚ) ^ (i + 1) * ((pts.getD m (0, 0)).1 - (pts.getD 0 (0, 0)).1))) = [1] := by
      simp only [show List.range 2 = [0, 1] from rfl, List.filter_cons, List.filter_nil]
      norm_num [pts, i]
    simpa [pts, i] using congrArg List.head? hfl
  have hnext1 : nextStairIdx i pts 1 = none := by
    rw [nextStairIdx_def]
    have hfl : (List.range 2).filter (fun m ↦ decide (1 < m ∧
        (pts.getD m (0, 0)).2 - (pts.getD 1 (0, 0)).2 ≤
          (2 : ℚ) ^ (i + 1) * ((pts.getD m (0, 0)).1 - (pts.getD 1 (0, 0)).1))) = [] := by
      simp [show List.range 2 = [0, 1] from rfl]
    simpa [pts, i] using congrArg List.head? hfl
  have hstair : staircaseIndices i pts = [0, 1] := by
    rw [staircaseIndices_def]
    simp only [pts, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.add_one_ne_zero, ↓reduceIte, staircaseAux_succ, hnext0, hnext1]
  have hset : boundedIntervalSet i pts 0 1 = {((1 / 4 : ℚ) : ℝ)} := by
    rw [boundedIntervalSet_def]
    simp only [pts, i, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_lt_succ,
      Nat.one_lt_ofNat, ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ, true_and]
    split_ifs with hslope
    · norm_num [Set.Icc_self]
    · exfalso; apply hslope; norm_num
  refine ⟨hfst, hsnd, ?_, hstair, hset, ?_⟩
  · intro p hp
    simp only [pts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  · rw [hset]; exact Set.singleton_ne_empty _

/-! ### Measure bound -/

/-- Strict Lebesgue measure bound for a sorted monotone list of points in `[0, 1) × [0, 1)`:
`volume (boundedUnion i pts) < (2 : ℝ≥0∞)⁻¹ ^ (i + 1)`. -/
theorem volume_boundedUnion_lt_of_sorted {i : ℕ} {pts : List (ℚ × ℚ)}
    (hfst : (pts.map Prod.fst).Pairwise (· < ·)) (hsnd : (pts.map Prod.snd).Pairwise (· ≤ ·))
    (hdom : ∀ p ∈ pts, (0 : ℚ) ≤ p.1 ∧ p.1 < 1 ∧ (0 : ℚ) ≤ p.2 ∧ p.2 < 1) :
    volume (boundedUnion i pts) < (2 : ℝ≥0∞)⁻¹ ^ (i + 1) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
  have htarget_eq : (2 : ℝ≥0∞)⁻¹ ^ (i + 1) = ENNReal.ofReal (1 / (2 : ℝ) ^ (i + 1)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hpow_pos, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_ofNat, ENNReal.inv_pow]
  by_cases hne : pts = []
  · subst hne
    rw [boundedUnion_nil, measure_empty, htarget_eq]; exact ENNReal.ofReal_pos.mpr (by positivity)
  have hL_props := staircaseIndices_props (i := i) hne
  have hpos : 0 < pts.length := List.length_pos_iff.mpr hne
  have hL_pos : 0 < (staircaseIndices i pts).length := List.length_pos_iff.mpr hL_props.1
  let a : ℕ → ℝ := stairX i pts hne; let v : ℕ → ℝ := stairY i pts hne
  have hL0 : (staircaseIndices i pts)[0]'hL_pos = 0 := by
    have h := hL_props.2.1; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hL_pos] at h
    exact Option.some.inj h
  have ha0 : a 0 = ((pts[0]'hpos).1 : ℝ) := by
    simp only [a, stairX, hL_pos, ↓reduceDIte]
    rw [getElem_eq_of_eq (staircase_elem_lt hne hL_pos) hpos hL0]
  have hv0 : v 0 = ((pts[0]'hpos).2 : ℝ) := by
    simp only [v, stairY, hL_pos, ↓reduceDIte]
    rw [getElem_eq_of_eq (staircase_elem_lt hne hL_pos) hpos hL0]
  have hv_last : v (staircaseIndices i pts).length =
      ((pts[pts.length - 1]'(Nat.sub_lt hpos Nat.one_pos)).2 : ℝ) := by
    simp only [v, stairY, lt_irrefl, ↓reduceDIte]
  have hv_mono : ∀ j < (staircaseIndices i pts).length, v j ≤ v (j + 1) := by
    intro j hj; simp only [v, stairY, hj, ↓reduceDIte]
    by_cases hj1 : j + 1 < (staircaseIndices i pts).length
    · simp only [hj1, ↓reduceDIte]
      have hlt_idx := List.pairwise_iff_getElem.mp hL_props.2.2.1 j (j + 1) hj hj1
        (Nat.lt_succ_self j)
      exact_mod_cast snd_le_of_le hsnd hlt_idx.le (staircase_elem_lt hne hj1)
    · simp only [hj1, ↓reduceDIte]
      have hcur_lt := staircase_elem_lt (i := i) hne hj
      exact_mod_cast snd_le_of_le hsnd (by omega : (staircaseIndices i pts)[j]'hj ≤ pts.length - 1)
        (Nat.sub_lt hpos Nat.one_pos)
  have hcover : boundedUnion i pts ⊆
      (⋃ j ∈ Finset.range (staircaseIndices i pts).length,
        Set.Icc (a j) (a j + (v (j + 1) - v j) / (2 : ℝ) ^ (i + 1))) ∪
      (⋃ j ∈ Finset.range ((staircaseIndices i pts).length + 1), ({a j} : Set ℝ)) := by
    intro x hx
    obtain ⟨hmem_U, _, hx1⟩ := boundedUnion_subset_iUnion_boundedIntervalSet hfst hdom hx
    simp only [Set.mem_iUnion] at hmem_U
    obtain ⟨⟨k, hk⟩, ⟨l, hl⟩, hxkl⟩ := hmem_U
    obtain ⟨_, _, hxlo_l, _⟩ := (mem_boundedIntervalSet_iff hk hl).mp hxkl
    have hxa0 : a 0 ≤ x := by
      rw [ha0]; exact le_trans (by exact_mod_cast fst_le_of_le hfst (Nat.zero_le l) hl) hxlo_l
    have hxa_end : x ≤ a (staircaseIndices i pts).length := by
      simpa only [a, stairX, lt_irrefl, ↓reduceDIte] using hx1
    by_cases hpt : ∃ j ∈ Finset.range ((staircaseIndices i pts).length + 1), x = a j
    · right; rcases hpt with ⟨j, hj, rfl⟩; exact Set.mem_biUnion hj rfl
    · left; push Not at hpt
      have hxa0_lt : a 0 < x := lt_of_le_of_ne hxa0 (Ne.symm (hpt 0 (by simp)))
      have hstep_find : ∀ n ≤ (staircaseIndices i pts).length, a 0 < x → x < a n →
          ∃ j < n, a j < x ∧ x < a (j + 1) := by
        intro n; induction n with
        | zero => intro _ h1 h2; linarith
        | succ n ih =>
          intro hn h1 h2
          by_cases hxn : a n < x
          · exact ⟨n, Nat.lt_succ_self n, hxn, h2⟩
          · have hlt_n := lt_of_le_of_ne (not_lt.mp hxn) (hpt n (Finset.mem_range.mpr (by omega)))
            obtain ⟨j, hjn, hlo, hhi⟩ := ih (by omega) h1 hlt_n
            exact ⟨j, hjn.trans (Nat.lt_succ_self n), hlo, hhi⟩
      have hlt_end := lt_of_le_of_ne hxa_end (hpt _ (Finset.mem_range.mpr (Nat.lt_succ_self _)))
      obtain ⟨j, hj, hxlo_j, hxhi_j⟩ := hstep_find _ le_rfl hxa0_lt hlt_end
      refine Set.mem_biUnion (Finset.mem_range.mpr hj) ⟨hxlo_j.le, ?_⟩
      by_contra hgt; push Not at hgt
      exact not_mem_boundedIntervalSet_gap (i := i) hne hfst hsnd hj hgt hxhi_j k l hk hl hxkl
  have hpts_zero :
      volume (⋃ j ∈ Finset.range ((staircaseIndices i pts).length + 1), ({a j} : Set ℝ)) = 0 :=
    le_antisymm ((measure_biUnion_finset_le _ _).trans (by simp)) bot_le
  have hmeas_le : volume (boundedUnion i pts) ≤
      ENNReal.ofReal ((v (staircaseIndices i pts).length - v 0) / (2 : ℝ) ^ (i + 1)) := by
    calc volume (boundedUnion i pts)
        ≤ volume ((⋃ j ∈ Finset.range (staircaseIndices i pts).length,
              Set.Icc (a j) (a j + (v (j + 1) - v j) / (2 : ℝ) ^ (i + 1))) ∪
            (⋃ j ∈ Finset.range ((staircaseIndices i pts).length + 1), ({a j} : Set ℝ))) :=
          measure_mono hcover
      _ ≤ volume (⋃ j ∈ Finset.range (staircaseIndices i pts).length,
              Set.Icc (a j) (a j + (v (j + 1) - v j) / (2 : ℝ) ^ (i + 1))) +
            volume (⋃ j ∈ Finset.range ((staircaseIndices i pts).length + 1), ({a j} : Set ℝ)) :=
          measure_union_le _ _
      _ = volume (⋃ j ∈ Finset.range (staircaseIndices i pts).length,
              Set.Icc (a j) (a j + (v (j + 1) - v j) / (2 : ℝ) ^ (i + 1))) := by
          rw [hpts_zero, add_zero]
      _ ≤ ∑ j ∈ Finset.range (staircaseIndices i pts).length,
            volume (Set.Icc (a j) (a j + (v (j + 1) - v j) / (2 : ℝ) ^ (i + 1))) :=
          measure_biUnion_finset_le _ _
      _ = ∑ j ∈ Finset.range (staircaseIndices i pts).length,
            ENNReal.ofReal ((v (j + 1) - v j) / (2 : ℝ) ^ (i + 1)) := by
          congr 1; ext j; rw [Real.volume_Icc, add_sub_cancel_left]
      _ = ENNReal.ofReal (∑ j ∈ Finset.range (staircaseIndices i pts).length,
            (v (j + 1) - v j) / (2 : ℝ) ^ (i + 1)) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          exact fun j hj ↦ div_nonneg (sub_nonneg.mpr (hv_mono j (Finset.mem_range.mp hj)))
            hpow_pos.le
      _ = ENNReal.ofReal ((v (staircaseIndices i pts).length - v 0) / (2 : ℝ) ^ (i + 1)) := by
          congr 1; rw [← Finset.sum_div, Finset.sum_range_sub]
  have hv_lt_one : v (staircaseIndices i pts).length - v 0 < 1 := by
    rw [hv_last, hv0]
    have h0 : (0 : ℝ) ≤ ((pts[0]'hpos).2 : ℝ) := by
      exact_mod_cast (hdom _ (List.getElem_mem hpos)).2.2.1
    have hlast : ((pts[pts.length - 1]'(Nat.sub_lt hpos Nat.one_pos)).2 : ℝ) < 1 := by
      exact_mod_cast (hdom _ (List.getElem_mem (Nat.sub_lt hpos Nat.one_pos))).2.2.2
    linarith
  rw [htarget_eq]
  have hstrict : (v (staircaseIndices i pts).length - v 0) / (2 : ℝ) ^ (i + 1) <
      1 / (2 : ℝ) ^ (i + 1) := div_lt_div_of_pos_right hv_lt_one hpow_pos
  exact lt_of_le_of_lt hmeas_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hstrict)

/-- For any finite list `pts` of rational pairs in `[0, 1) × [0, 1)` that is monotone
(`p.1 ≤ q.1 → p.2 ≤ q.2`), the Lebesgue measure of `boundedUnion i pts` is strictly less than
`(2 : ℝ≥0∞)⁻¹ ^ (i + 1)`. -/
theorem volume_boundedUnion_lt {i : ℕ} {pts : List (ℚ × ℚ)}
    (hdom : ∀ p ∈ pts, (0 : ℚ) ≤ p.1 ∧ p.1 < 1 ∧ (0 : ℚ) ≤ p.2 ∧ p.2 < 1)
    (hmono : ∀ p ∈ pts, ∀ q ∈ pts, p.1 ≤ q.1 → p.2 ≤ q.2) :
    volume (boundedUnion i pts) < (2 : ℝ≥0∞)⁻¹ ^ (i + 1) := by
  let sorted := (pts.mergeSort fun a b ↦ decide (a.1 ≤ b.1)).dedup
  have hmem_sorted : ∀ p, p ∈ sorted ↔ p ∈ pts := fun p ↦ by
    simp [sorted, List.mem_dedup, List.mem_mergeSort]
  have hpw_le : sorted.Pairwise (fun a b ↦ a.1 ≤ b.1) := by
    have h1 : (pts.mergeSort fun a b ↦ decide (a.1 ≤ b.1)).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
      simpa using List.pairwise_mergeSort' (r := fun a b : ℚ × ℚ ↦ a.1 ≤ b.1) pts
    exact h1.sublist (List.dedup_sublist _)
  have hfst : (sorted.map Prod.fst).Pairwise (· < ·) := by
    refine List.pairwise_map.mpr <| List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ ?_
    have h1 := List.pairwise_iff_getElem.mp hpw_le a b ha hb hab
    have h2 := List.pairwise_iff_getElem.mp (List.nodup_dedup _) a b ha hb hab
    refine lt_of_le_of_ne h1 fun heq ↦ h2 (Prod.ext heq ?_)
    have ha_mem := (hmem_sorted _).mp (List.getElem_mem ha)
    have hb_mem := (hmem_sorted _).mp (List.getElem_mem hb)
    exact le_antisymm (hmono _ ha_mem _ hb_mem heq.le) (hmono _ hb_mem _ ha_mem heq.symm.le)
  have hsnd : (sorted.map Prod.snd).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr <| List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦
      hmono _ ((hmem_sorted _).mp (List.getElem_mem ha))
        _ ((hmem_sorted _).mp (List.getElem_mem hb))
        (List.pairwise_iff_getElem.mp hpw_le a b ha hb hab)
  exact lt_of_le_of_lt
    (measure_mono (boundedUnion_mono fun p hp ↦ (hmem_sorted p).mpr hp))
    (volume_boundedUnion_lt_of_sorted hfst hsnd fun p hp ↦ hdom p ((hmem_sorted p).mp hp))

end Papers.arxiv_2407_14445
