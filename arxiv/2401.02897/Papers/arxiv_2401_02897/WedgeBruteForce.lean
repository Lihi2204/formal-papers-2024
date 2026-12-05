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

public import Papers.arxiv_2401_02897.WedgeBruteForceBase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Brute-Force `O(n⁴)` Wedge and Double-Wedge Classification (Section 3.1, Theorem 3.5)

This module completes **Theorem 3.5** (`main.tex:476-478`) of *Robust Bichromatic Classification
using Two Lines* (`arXiv:2401.02897`), computing an optimal single wedge or double wedge minimizing
`kR` (with `kB = 0`), `kB` (with `kR = 0`), or total outliers `kTotal = kR + kB` in `O(n⁴)` time.

We pre-sort `(B ∪ R) \ {b₂}` by slope around each blue pivot `b₂ ∈ B` once in `O(n² log n)` time,
and then for each fixed red-blue line `ℓ₁` (through `(b₁, r₁) ∈ B × R`) and each blue pivot
`b₂ ∈ B` execute a single `O(n)` radial sweep updating the 4-quadrant red/blue counts in `O(1)`
time per step, achieving `O(n⁴)` total time. Checking the full and empty bounding wedges upfront
in `O(n)` time makes Theorem 3.5 hold unconditionally even on configurations where Lemma 3.2's
red-blue condition requires the non-degeneracy hypothesis.

## Main definitions

- `singleWedgeBruteForceM`: `O(n⁴)` optimal `SingleWedge` algorithm for all three `OutlierMode`s.
- `doubleWedgeBruteForceM`: `O(n⁴)` optimal `DoubleWedge` algorithm for all three `OutlierMode`s.

## Main results

- `thm_single_wedge_brute_force`: **Theorem 3.5 (`main.tex:476-478`)** for `SingleWedge`.
- `thm_double_wedge_brute_force`: **Theorem 3.5 (`main.tex:476-478`)** for `DoubleWedge`.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-! ### Section 1: Monadic List, Bound, and Pre-Sorting Primitives -/

private noncomputable def maxAbsSumM : List (ℝ × ℝ) → ℝ → TimeM ℕ ℝ
  | [], acc => pure acc
  | p :: rest, acc => do
    tick1
    maxAbsSumM rest (max acc (|p.1| + |p.2| + 1))

private lemma time_maxAbsSumM (ps : List (ℝ × ℝ)) (acc : ℝ) :
    (maxAbsSumM ps acc).time = ps.length := by
  induction ps generalizing acc with
  | nil => simp [maxAbsSumM]
  | cons p rest ih => simp [maxAbsSumM, ih]; omega

private lemma ret_maxAbsSumM_spec (ps : List (ℝ × ℝ)) (acc : ℝ) :
    acc ≤ (maxAbsSumM ps acc).ret ∧
    ∀ p ∈ ps, |p.1| + |p.2| < (maxAbsSumM ps acc).ret := by
  induction ps generalizing acc with
  | nil => simp [maxAbsSumM]
  | cons p rest ih =>
    simp only [maxAbsSumM, TimeM.ret_bind]
    have ⟨hge, hall⟩ := ih (max acc (|p.1| + |p.2| + 1))
    refine ⟨le_trans (le_max_left _ _) hge, fun q hq ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hmem
    · linarith [le_max_right acc (|q.1| + |q.2| + 1)]
    · exact hall q hmem

private noncomputable def tagPointsM (c : Bool) : List (ℝ × ℝ) → TimeM ℕ (List ColoredPt)
  | [] => pure []
  | p :: rest => do
    tick1
    let tl ← tagPointsM c rest
    pure ((p, c) :: tl)

private lemma ret_tagPointsM (c : Bool) (ps : List (ℝ × ℝ)) :
    (tagPointsM c ps).ret = ps.map (·, c) := by
  induction ps with
  | nil => simp [tagPointsM]
  | cons p rest ih => simp [tagPointsM, ih]

private lemma time_tagPointsM (c : Bool) (ps : List (ℝ × ℝ)) :
    (tagPointsM c ps).time = ps.length := by
  induction ps with
  | nil => simp [tagPointsM]
  | cons p rest ih => simp [tagPointsM, ih]; omega

private noncomputable def appendColoredM :
    List ColoredPt → List ColoredPt → TimeM ℕ (List ColoredPt)
  | [], ys => pure ys
  | x :: xs, ys => do
    tick1
    let tl ← appendColoredM xs ys
    pure (x :: tl)

private lemma ret_appendColoredM (xs ys : List ColoredPt) :
    (appendColoredM xs ys).ret = xs ++ ys := by
  induction xs with
  | nil => simp [appendColoredM]
  | cons x rest ih => simp [appendColoredM, ih]

private lemma time_appendColoredM (xs ys : List ColoredPt) :
    (appendColoredM xs ys).time = xs.length := by
  induction xs with
  | nil => simp [appendColoredM]
  | cons x rest ih => simp [appendColoredM, ih]; omega

private noncomputable def filterNePivotM (b₂ : ℝ × ℝ) :
    List ColoredPt → TimeM ℕ (List ColoredPt)
  | [] => pure []
  | x :: rest => do
    tick1
    let tl ← filterNePivotM b₂ rest
    if decProp (x.1 ≠ b₂) then pure (x :: tl) else pure tl

private lemma ret_filterNePivotM (b₂ : ℝ × ℝ) (xs : List ColoredPt) :
    (filterNePivotM b₂ xs).ret = xs.filter (fun x ↦ decProp (x.1 ≠ b₂)) := by
  induction xs with
  | nil => simp [filterNePivotM]
  | cons x rest ih =>
    simp only [filterNePivotM, TimeM.ret_bind, List.filter_cons, ih]
    cases h : decProp (x.1 ≠ b₂) <;> simp

private lemma time_filterNePivotM (b₂ : ℝ × ℝ) (xs : List ColoredPt) :
    (filterNePivotM b₂ xs).time = xs.length := by
  induction xs with
  | nil => simp [filterNePivotM]
  | cons x rest ih =>
    simp only [filterNePivotM, TimeM.time_bind, time_tick1, ih, List.length_cons]
    cases decProp (x.1 ≠ b₂) <;> simp <;> omega

private noncomputable def buildSortedListsM (allPts : List ColoredPt) :
    List (ℝ × ℝ) → TimeM ℕ (List ((ℝ × ℝ) × List ColoredPt))
  | [] => pure []
  | b₂ :: rest => do
    let filt ← filterNePivotM b₂ allPts
    let sorted ← sortByKeyM (fun x : ColoredPt ↦ slopeFrom b₂ x.1) filt
    let tl ← buildSortedListsM allPts rest
    tick1
    pure ((b₂, sorted) :: tl)

private lemma buildSortedListsM_spec (allPts : List ColoredPt) (bs : List (ℝ × ℝ)) :
    let res := buildSortedListsM allPts bs
    res.ret.length = bs.length ∧
    (∀ b₂ ∈ bs, ∃ sorted, (b₂, sorted) ∈ res.ret) ∧
    (∀ entry ∈ res.ret,
      entry.1 ∈ bs ∧
      entry.2.Perm (allPts.filter (fun x ↦ decProp (x.1 ≠ entry.1))) ∧
      entry.2.Pairwise (fun x y ↦ slopeFrom entry.1 x.1 ≤ slopeFrom entry.1 y.1)) ∧
    res.time ≤
      bs.length * (6 * allPts.length + allPts.length * Nat.clog 2 allPts.length + 5) := by
  induction bs with
  | nil => simp [buildSortedListsM]
  | cons b₂ rest ih =>
    simp only [buildSortedListsM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_pure, time_tick1, add_zero]
    set filt := (filterNePivotM b₂ allPts).ret
    have hfilt : filt = allPts.filter (fun x ↦ decProp (x.1 ≠ b₂)) :=
      ret_filterNePivotM b₂ allPts
    have hfilt_len : filt.length ≤ allPts.length := by
      rw [hfilt]; exact List.length_filter_le _ _
    set sorted := (sortByKeyM (fun x : ColoredPt ↦ slopeFrom b₂ x.1) filt).ret
    have hperm : sorted.Perm filt := sortByKeyM_perm _ filt
    have hpw : sorted.Pairwise (fun x y ↦ slopeFrom b₂ x.1 ≤ slopeFrom b₂ y.1) :=
      sortByKeyM_sorted _ filt
    refine ⟨by simp [ih.1], ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact ⟨sorted, List.mem_cons_self⟩
      · obtain ⟨s, hs⟩ := ih.2.1 b hmem
        exact ⟨s, List.mem_cons_of_mem _ hs⟩
    · intro entry hentry
      rcases List.mem_cons.mp hentry with rfl | hmem
      · exact ⟨List.mem_cons_self, hfilt ▸ hperm, hpw⟩
      · have h := ih.2.2.1 entry hmem
        exact ⟨List.mem_cons_of_mem _ h.1, h.2.1, h.2.2⟩
    · have ht_f := time_filterNePivotM b₂ allPts
      have ht_s := sortByKeyM_time_le (fun x : ColoredPt ↦ slopeFrom b₂ x.1) filt
      have hclog : Nat.clog 2 filt.length ≤ Nat.clog 2 allPts.length :=
        Nat.clog_mono_right 2 hfilt_len
      have hmul : filt.length * Nat.clog 2 filt.length ≤
          allPts.length * Nat.clog 2 allPts.length := Nat.mul_le_mul hfilt_len hclog
      have hih := ih.2.2.2
      simp only [List.length_cons]
      have hexp : (rest.length + 1) *
          (6 * allPts.length + allPts.length * Nat.clog 2 allPts.length + 5) =
          rest.length * (6 * allPts.length + allPts.length * Nat.clog 2 allPts.length + 5) +
          (6 * allPts.length + allPts.length * Nat.clog 2 allPts.length + 5) := by ring
      rw [hexp]; omega

/-! ### Section 2: Radial Sweep and Outer Nested Loops -/

/-- Performs one `O(n)` radial sweep of `rem` around pivot `b₂` for fixed line `(a₁, c₁)`,
updating `qc` in `O(1)` time per step and invoking `stepFn` at every red point. -/
private noncomputable def radialSweepM {α : Type} (a₁ c₁ : ℝ) (b₂ : ℝ × ℝ)
    (stepFn : ℝ → ℝ → QuadCounts → ScoredCand α → ScoredCand α) :
    List ColoredPt → QuadCounts → ScoredCand α → TimeM ℕ (ScoredCand α)
  | [], _, best => pure best
  | item :: rest, qc, best => do
    tick1
    let qcRemoved := quadSub a₁ c₁ item (sideAfter b₂ item.1) qc
    let best' :=
      if !item.2 then
        let a₂ := slopeFrom b₂ item.1
        let c₂ := b₂.2 - a₂ * b₂.1
        stepFn a₂ c₂ qcRemoved best
      else best
    let qcNext := quadAdd a₁ c₁ item (!sideAfter b₂ item.1) qcRemoved
    radialSweepM a₁ c₁ b₂ stepFn rest qcNext best'

private lemma time_radialSweepM {α : Type} (a₁ c₁ : ℝ) (b₂ : ℝ × ℝ)
    (stepFn : ℝ → ℝ → QuadCounts → ScoredCand α → ScoredCand α)
    (rem : List ColoredPt) (qc : QuadCounts) (best : ScoredCand α) :
    (radialSweepM a₁ c₁ b₂ stepFn rem qc best).time = rem.length := by
  induction rem generalizing qc best with
  | nil => simp [radialSweepM]
  | cons item rest ih =>
    simp only [radialSweepM, TimeM.time_bind, time_tick1, ih, List.length_cons]
    omega

private lemma radialSweepM_spec {α : Type} (regOf : α → Set (ℝ × ℝ))
    (cond : α → ℝ → ℝ → Prop)
    {B R : List (ℝ × ℝ)} (hBnd : B.Nodup) (hRnd : R.Nodup)
    (hgp : GeneralPosition B.toFinset R.toFinset)
    (mode : OutlierMode) (a₁ c₁ : ℝ) {b₂ : ℝ × ℝ} (hb₂ : b₂ ∈ B)
    (stepFn : ℝ → ℝ → QuadCounts → ScoredCand α → ScoredCand α)
    (hstep : ∀ (r₂ : ℝ × ℝ) (pref suff : List ColoredPt) (best : ScoredCand α),
      r₂ ∈ R →
      (pref ++ (r₂, false) :: suff).Perm
        (((B.map (·, true)) ++ (R.map (·, false))).filter (fun x ↦ decProp (x.1 ≠ b₂))) →
      (∀ x ∈ pref, slopeFrom b₂ x.1 < slopeFrom b₂ r₂) →
      (∀ x ∈ suff, slopeFrom b₂ r₂ < slopeFrom b₂ x.1) →
      (best.kb = kB B.toFinset (regOf best.wedge) ∧
       best.kr = kR R.toFinset (regOf best.wedge) ∧ mode.feasible best.kb best.kr) →
      let a₂ := slopeFrom b₂ r₂
      let c₂ := b₂.2 - a₂ * b₂.1
      let qc := (sumQuads a₁ c₁ (fun x ↦ !sideAfter b₂ x.1) pref).add
                (sumQuads a₁ c₁ (fun x ↦ sideAfter b₂ x.1) suff)
      let out := stepFn a₂ c₂ qc best
      out.kb = kB B.toFinset (regOf out.wedge) ∧
      out.kr = kR R.toFinset (regOf out.wedge) ∧
      mode.feasible out.kb out.kr ∧
      mode.score out.kb out.kr ≤ mode.score best.kb best.kr ∧
      (∀ W : α, cond W a₂ c₂ →
        mode.feasible (kB B.toFinset (regOf W)) (kR R.toFinset (regOf W)) →
        mode.score out.kb out.kr ≤
          mode.score (kB B.toFinset (regOf W)) (kR R.toFinset (regOf W)))) :
    ∀ (pref rem : List ColoredPt) (best : ScoredCand α),
      (pref ++ rem).Perm
        (((B.map (·, true)) ++ (R.map (·, false))).filter (fun x ↦ decProp (x.1 ≠ b₂))) →
      (pref ++ rem).Pairwise (fun x y ↦ slopeFrom b₂ x.1 ≤ slopeFrom b₂ y.1) →
      (best.kb = kB B.toFinset (regOf best.wedge) ∧
       best.kr = kR R.toFinset (regOf best.wedge) ∧ mode.feasible best.kb best.kr) →
      let qc := (sumQuads a₁ c₁ (fun x ↦ !sideAfter b₂ x.1) pref).add
                (sumQuads a₁ c₁ (fun x ↦ sideAfter b₂ x.1) rem)
      let out := (radialSweepM a₁ c₁ b₂ stepFn rem qc best).ret
      out.kb = kB B.toFinset (regOf out.wedge) ∧
      out.kr = kR R.toFinset (regOf out.wedge) ∧
      mode.feasible out.kb out.kr ∧
      mode.score out.kb out.kr ≤ mode.score best.kb best.kr ∧
      (∀ r₂ : ℝ × ℝ, (r₂, false) ∈ rem →
        ∀ W : α, cond W (slopeFrom b₂ r₂) (b₂.2 - slopeFrom b₂ r₂ * b₂.1) →
        mode.feasible (kB B.toFinset (regOf W)) (kR R.toFinset (regOf W)) →
        mode.score out.kb out.kr ≤
          mode.score (kB B.toFinset (regOf W)) (kR R.toFinset (regOf W))) := by
  have hall_nd :
      (((B.map (·, true)) ++ (R.map (·, false))).filter (fun x ↦ decProp (x.1 ≠ b₂))).Nodup := by
    apply List.Nodup.filter
    rw [List.nodup_append]
    refine ⟨hBnd.map (fun _ _ h ↦ congrArg Prod.fst h),
      hRnd.map (fun _ _ h ↦ congrArg Prod.fst h), fun x hx y hy hxy ↦ ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact Bool.noConfusion (Prod.mk.inj hxy).2
  intro pref rem
  induction rem generalizing pref with
  | nil =>
    intro best _ _ hbest
    simp only [radialSweepM, TimeM.ret_pure]
    exact ⟨hbest.1, hbest.2.1, hbest.2.2, le_rfl, fun _ h ↦ by simp at h⟩
  | cons item rest ih =>
    intro best hperm hpw hbest
    set qc := (sumQuads a₁ c₁ (fun x ↦ !sideAfter b₂ x.1) pref).add
              (sumQuads a₁ c₁ (fun x ↦ sideAfter b₂ x.1) (item :: rest))
    have hnd : (pref ++ item :: rest).Nodup := hperm.nodup_iff.mpr hall_nd
    -- Algebraic identities for `qcRemoved` and `qcNext`.
    have hqc_eq : qc =
        (quadSingle a₁ c₁ item (sideAfter b₂ item.1)).add
          ((sumQuads a₁ c₁ (fun x ↦ !sideAfter b₂ x.1) pref).add
            (sumQuads a₁ c₁ (fun x ↦ sideAfter b₂ x.1) rest)) := by
      dsimp only [qc]
      rw [sumQuads_cons,
        QuadCounts.add_comm (sumQuads a₁ c₁ (fun x ↦ !sideAfter b₂ x.1) pref),
        QuadCounts.add_assoc,
        QuadCounts.add_comm (sumQuads a₁ c₁ (fun x ↦ sideAfter b₂ x.1) rest)]
    set qcRemoved := quadSub a₁ c₁ item (sideAfter b₂ item.1) qc
    have hqcRem_eq : qcRemoved =
        (sumQuads a₁ c₁ (fun x ↦ !sideAfter b₂ x.1) pref).add
          (sumQuads a₁ c₁ (fun x ↦ sideAfter b₂ x.1) rest) := by
      dsimp only [qcRemoved]; rw [hqc_eq, quadSub_add_cancel]
    set qcNext := quadAdd a₁ c₁ item (!sideAfter b₂ item.1) qcRemoved
    have hqcNext_eq : qcNext =
        (sumQuads a₁ c₁ (fun x ↦ !sideAfter b₂ x.1) (pref ++ [item])).add
          (sumQuads a₁ c₁ (fun x ↦ sideAfter b₂ x.1) rest) := by
      dsimp only [qcNext]
      rw [quadAdd_eq_add, hqcRem_eq, sumQuads_append, sumQuads_cons, sumQuads_nil,
        QuadCounts.add_zero]
      rw [QuadCounts.add_assoc,
        QuadCounts.add_comm (sumQuads a₁ c₁ (fun x ↦ sideAfter b₂ x.1) rest),
        ← QuadCounts.add_assoc]
    -- Helper: distinct elements of `pref ++ item :: rest` have distinct point coordinates and
    -- distinct slopes from `b₂`.
    have hmem_pt : ∀ z ∈ pref ++ item :: rest, z.1 ∈ B.toFinset ∪ R.toFinset ∧ z.1 ≠ b₂ := by
      intro z hz
      have hm := hperm.subset hz
      rw [List.mem_filter] at hm
      refine ⟨?_, (decProp_eq_true _).mp hm.2⟩
      rcases List.mem_append.mp hm.1 with h1 | h2
      · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h1
        exact Finset.mem_union_left _ (List.mem_toFinset.mpr ((congrArg Prod.fst hpe).symm ▸ hp))
      · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h2
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr ((congrArg Prod.fst hpe).symm ▸ hp))
    have hfst_ne : ∀ x y : ColoredPt, x ∈ pref ++ item :: rest → y ∈ pref ++ item :: rest →
        x ≠ y → x.1 ≠ y.1 := by
      intro x y hx hy hne heq
      have hmx := (List.mem_filter.mp (hperm.subset hx)).1
      have hmy := (List.mem_filter.mp (hperm.subset hy)).1
      rcases List.mem_append.mp hmx with hxB | hxR <;>
        rcases List.mem_append.mp hmy with hyB | hyR
      · obtain ⟨px, _, hxe⟩ := List.mem_map.mp hxB
        obtain ⟨py, _, hye⟩ := List.mem_map.mp hyB
        apply hne; apply Prod.ext heq
        rw [← hxe, ← hye]
      · obtain ⟨px, hpx, hxe⟩ := List.mem_map.mp hxB
        obtain ⟨py, hpy, hye⟩ := List.mem_map.mp hyR
        have hpx_eq : px = py :=
          ((congrArg Prod.fst hxe).trans heq).trans (congrArg Prod.fst hye).symm
        exact Finset.disjoint_left.mp hgp.disjoint
          (List.mem_toFinset.mpr hpx) (List.mem_toFinset.mpr (hpx_eq ▸ hpy))
      · obtain ⟨px, hpx, hxe⟩ := List.mem_map.mp hxR
        obtain ⟨py, hpy, hye⟩ := List.mem_map.mp hyB
        have hpy_eq : py = px :=
          ((congrArg Prod.fst hye).trans heq.symm).trans (congrArg Prod.fst hxe).symm
        exact Finset.disjoint_left.mp hgp.disjoint
          (List.mem_toFinset.mpr hpy) (List.mem_toFinset.mpr (hpy_eq ▸ hpx))
      · obtain ⟨px, _, hxe⟩ := List.mem_map.mp hxR
        obtain ⟨py, _, hye⟩ := List.mem_map.mp hyR
        apply hne; apply Prod.ext heq
        rw [← hxe, ← hye]
    have hslope_ne : ∀ x y : ColoredPt, x ∈ pref ++ item :: rest → y ∈ pref ++ item :: rest →
        x ≠ y → slopeFrom b₂ x.1 ≠ slopeFrom b₂ y.1 := by
      intro x y hx hy hne heq
      have hptne := hfst_ne x y hx hy hne
      have hx' := hmem_pt x hx
      have hy' := hmem_pt y hy
      have hdx1 : x.1.1 ≠ b₂.1 :=
        hgp.distinctX x.1 hx'.1 b₂ (Finset.mem_union_left _ (List.mem_toFinset.mpr hb₂)) hx'.2
      have hdx2 : y.1.1 ≠ b₂.1 :=
        hgp.distinctX y.1 hy'.1 b₂ (Finset.mem_union_left _ (List.mem_toFinset.mpr hb₂)) hy'.2
      have hcol : orient2D b₂ x.1 y.1 = 0 := by
        simp only [orient2D_eq_det]; simp only [slopeFrom_eq_div] at heq
        have h1 : x.1.1 - b₂.1 ≠ 0 := sub_ne_zero.mpr hdx1
        have h2 : y.1.1 - b₂.1 ≠ 0 := sub_ne_zero.mpr hdx2
        have hmul : (x.1.2 - b₂.2) * (y.1.1 - b₂.1) = (y.1.2 - b₂.2) * (x.1.1 - b₂.1) := by
          have := congrArg (· * ((x.1.1 - b₂.1) * (y.1.1 - b₂.1))) heq
          field_simp [h1, h2] at this; linarith
        linarith
      exact hgp.noThreeCollinear b₂
        (Finset.mem_union_left _ (List.mem_toFinset.mpr hb₂)) x.1 hx'.1 y.1 hy'.1
        hx'.2.symm hy'.2.symm hptne ((collinear_iff_orient2D_eq_zero b₂ x.1 y.1).mpr hcol)
    have hpref_lt : ∀ x ∈ pref, slopeFrom b₂ x.1 < slopeFrom b₂ item.1 := by
      intro x hx
      have hle : slopeFrom b₂ x.1 ≤ slopeFrom b₂ item.1 :=
        ((List.pairwise_append.mp hpw).2.2 x hx item List.mem_cons_self)
      have hne : x ≠ item := by
        intro h; subst h
        have hdj := (List.nodup_append.mp hnd).2.2 x hx x List.mem_cons_self
        exact hdj rfl
      exact lt_of_le_of_ne hle (hslope_ne x item (List.mem_append_left _ hx)
        (List.mem_append_right _ List.mem_cons_self) hne)
    have hrest_gt : ∀ x ∈ rest, slopeFrom b₂ item.1 < slopeFrom b₂ x.1 := by
      intro x hx
      have hpw2 := (List.pairwise_append.mp hpw).2.1
      have hle : slopeFrom b₂ item.1 ≤ slopeFrom b₂ x.1 := (List.pairwise_cons.mp hpw2).1 x hx
      have hne : item ≠ x := by
        intro h; subst h
        have hnd2 := (List.nodup_append.mp hnd).2.1
        exact (List.nodup_cons.mp hnd2).1 hx
      exact lt_of_le_of_ne hle (hslope_ne item x (List.mem_append_right _ List.mem_cons_self)
        (List.mem_append_right _ (List.mem_cons_of_mem _ hx)) hne)
    set best' :=
      if !item.2 then
        let a₂ := slopeFrom b₂ item.1
        let c₂ := b₂.2 - a₂ * b₂.1
        stepFn a₂ c₂ qcRemoved best
      else best
    have hbest'_props :
        best'.kb = kB B.toFinset (regOf best'.wedge) ∧
        best'.kr = kR R.toFinset (regOf best'.wedge) ∧
        mode.feasible best'.kb best'.kr ∧
        mode.score best'.kb best'.kr ≤ mode.score best.kb best.kr ∧
        (item.2 = false → ∀ W : α,
          cond W (slopeFrom b₂ item.1) (b₂.2 - slopeFrom b₂ item.1 * b₂.1) →
          mode.feasible (kB B.toFinset (regOf W)) (kR R.toFinset (regOf W)) →
          mode.score best'.kb best'.kr ≤
            mode.score (kB B.toFinset (regOf W)) (kR R.toFinset (regOf W))) := by
      rcases item with ⟨p, c⟩
      cases c with
      | true =>
        dsimp only [best']
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hbest.1, hbest.2.1, hbest.2.2, le_rfl, fun h ↦ absurd h (by decide)⟩
      | false =>
        dsimp only [best']
        simp only [Bool.not_false, ↓reduceIte]
        have hpR : p ∈ R := by
          have hm := (List.mem_filter.mp
            (hperm.subset (List.mem_append_right _ List.mem_cons_self))).1
          rcases List.mem_append.mp hm with h1 | h2
          · obtain ⟨_, _, heq⟩ := List.mem_map.mp h1
            exact Bool.noConfusion (Prod.mk.inj heq).2
          · obtain ⟨q, hq, heq⟩ := List.mem_map.mp h2
            have hqp : q = p := (Prod.mk.inj heq).1
            exact hqp ▸ hq
        rw [hqcRem_eq]
        have hs := hstep p pref rest best hpR hperm hpref_lt hrest_gt hbest
        exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, fun _ ↦ hs.2.2.2.2⟩
    have hperm_next : ((pref ++ [item]) ++ rest).Perm
        (((B.map (·, true)) ++ (R.map (·, false))).filter (fun x ↦ decProp (x.1 ≠ b₂))) := by
      simpa [List.append_assoc] using hperm
    have hpw_next : ((pref ++ [item]) ++ rest).Pairwise
        (fun x y ↦ slopeFrom b₂ x.1 ≤ slopeFrom b₂ y.1) := by
      simpa [List.append_assoc] using hpw
    have hih := ih (pref ++ [item]) best' hperm_next hpw_next
      ⟨hbest'_props.1, hbest'_props.2.1, hbest'_props.2.2.1⟩
    have hret_eq : (radialSweepM a₁ c₁ b₂ stepFn (item :: rest) qc best).ret =
        (radialSweepM a₁ c₁ b₂ stepFn rest qcNext best').ret := by
      simp only [radialSweepM, TimeM.ret_bind]; rfl
    dsimp only
    rw [hret_eq, hqcNext_eq]
    refine ⟨hih.1, hih.2.1, hih.2.2.1, le_trans hih.2.2.2.1 hbest'_props.2.2.2.1, ?_⟩
    intro r₂ hr₂ W hcond hfeas
    rcases List.mem_cons.mp hr₂ with heq | hmem
    · have hc : item.2 = false := by rw [← heq]
      have hp : item.1 = r₂ := by rw [← heq]
      rw [← hp] at hcond
      exact le_trans hih.2.2.2.1 (hbest'_props.2.2.2.2 hc W hcond hfeas)
    · exact hih.2.2.2.2 r₂ hmem W hcond hfeas

/-- Inner loop over all pre-sorted blue pivots `(b₂, sorted)` for a fixed line `(a₁, c₁)`. -/
private noncomputable def sweepPivotsM {α : Type} (a₁ c₁ : ℝ)
    (stepFnOf : ℝ × ℝ → ℝ → ℝ → QuadCounts → ScoredCand α → ScoredCand α) :
    List ((ℝ × ℝ) × List ColoredPt) → ScoredCand α → TimeM ℕ (ScoredCand α)
  | [], best => pure best
  | (b₂, sorted) :: rest, best => do
    let qc0 ← initQuadsM a₁ c₁ b₂ sorted QuadCounts.zero
    let best' ← radialSweepM a₁ c₁ b₂ (stepFnOf b₂) sorted qc0 best
    sweepPivotsM a₁ c₁ stepFnOf rest best'

private lemma time_sweepPivotsM_le {α : Type} (a₁ c₁ : ℝ)
    (stepFnOf : ℝ × ℝ → ℝ → ℝ → QuadCounts → ScoredCand α → ScoredCand α)
    (pivots : List ((ℝ × ℝ) × List ColoredPt)) (m : ℕ)
    (hlen : ∀ entry ∈ pivots, entry.2.length ≤ m) (best : ScoredCand α) :
    (sweepPivotsM a₁ c₁ stepFnOf pivots best).time ≤ pivots.length * (2 * m) := by
  induction pivots generalizing best with
  | nil => simp [sweepPivotsM]
  | cons entry rest ih =>
    rcases entry with ⟨b₂, sorted⟩
    simp only [sweepPivotsM, TimeM.time_bind, time_initQuadsM, time_radialSweepM, List.length_cons]
    have h1 : sorted.length ≤ m := hlen (b₂, sorted) List.mem_cons_self
    have h2 := ih (fun e he ↦ hlen e (List.mem_cons_of_mem _ he))
      (radialSweepM a₁ c₁ b₂ (stepFnOf b₂) sorted
        (initQuadsM a₁ c₁ b₂ sorted QuadCounts.zero).ret best).ret
    have hexp : (rest.length + 1) * (2 * m) = rest.length * (2 * m) + 2 * m := by ring
    rw [hexp]; omega

private lemma sweepPivotsM_spec {α : Type} (regOf : α → Set (ℝ × ℝ))
    (cond : α → ℝ → ℝ → Prop)
    {B R : List (ℝ × ℝ)} (hBnd : B.Nodup) (hRnd : R.Nodup)
    (hgp : GeneralPosition B.toFinset R.toFinset)
    (mode : OutlierMode) (a₁ c₁ : ℝ)
    (stepFnOf : ℝ × ℝ → ℝ → ℝ → QuadCounts → ScoredCand α → ScoredCand α)
    (hstepOf : ∀ b₂ ∈ B, ∀ (r₂ : ℝ × ℝ) (pref suff : List ColoredPt) (best : ScoredCand α),
      r₂ ∈ R →
      (pref ++ (r₂, false) :: suff).Perm
        (((B.map (·, true)) ++ (R.map (·, false))).filter (fun x ↦ decProp (x.1 ≠ b₂))) →
      (∀ x ∈ pref, slopeFrom b₂ x.1 < slopeFrom b₂ r₂) →
      (∀ x ∈ suff, slopeFrom b₂ r₂ < slopeFrom b₂ x.1) →
      (best.kb = kB B.toFinset (regOf best.wedge) ∧
       best.kr = kR R.toFinset (regOf best.wedge) ∧ mode.feasible best.kb best.kr) →
      let a₂ := slopeFrom b₂ r₂
      let c₂ := b₂.2 - a₂ * b₂.1
      let qc := (sumQuads a₁ c₁ (fun x ↦ !sideAfter b₂ x.1) pref).add
                (sumQuads a₁ c₁ (fun x ↦ sideAfter b₂ x.1) suff)
      let out := stepFnOf b₂ a₂ c₂ qc best
      out.kb = kB B.toFinset (regOf out.wedge) ∧
      out.kr = kR R.toFinset (regOf out.wedge) ∧
      mode.feasible out.kb out.kr ∧
      mode.score out.kb out.kr ≤ mode.score best.kb best.kr ∧
      (∀ W : α, cond W a₂ c₂ →
        mode.feasible (kB B.toFinset (regOf W)) (kR R.toFinset (regOf W)) →
        mode.score out.kb out.kr ≤
          mode.score (kB B.toFinset (regOf W)) (kR R.toFinset (regOf W)))) :
    ∀ (pivots : List ((ℝ × ℝ) × List ColoredPt)) (best : ScoredCand α),
      (∀ entry ∈ pivots,
        entry.1 ∈ B ∧
        entry.2.Perm
          (((B.map (·, true)) ++ (R.map (·, false))).filter (fun x ↦ decProp (x.1 ≠ entry.1))) ∧
        entry.2.Pairwise (fun x y ↦ slopeFrom entry.1 x.1 ≤ slopeFrom entry.1 y.1)) →
      (best.kb = kB B.toFinset (regOf best.wedge) ∧
       best.kr = kR R.toFinset (regOf best.wedge) ∧ mode.feasible best.kb best.kr) →
      let out := (sweepPivotsM a₁ c₁ stepFnOf pivots best).ret
      out.kb = kB B.toFinset (regOf out.wedge) ∧
      out.kr = kR R.toFinset (regOf out.wedge) ∧
      mode.feasible out.kb out.kr ∧
      mode.score out.kb out.kr ≤ mode.score best.kb best.kr ∧
      (∀ entry ∈ pivots, ∀ r₂ ∈ R, ∀ W : α,
        cond W (slopeFrom entry.1 r₂) (entry.1.2 - slopeFrom entry.1 r₂ * entry.1.1) →
        mode.feasible (kB B.toFinset (regOf W)) (kR R.toFinset (regOf W)) →
        mode.score out.kb out.kr ≤
          mode.score (kB B.toFinset (regOf W)) (kR R.toFinset (regOf W))) := by
  intro pivots
  induction pivots with
  | nil =>
    intro best _ hbest
    simp only [sweepPivotsM, TimeM.ret_pure]
    exact ⟨hbest.1, hbest.2.1, hbest.2.2, le_rfl, fun _ h ↦ by simp at h⟩
  | cons entry rest ih =>
    rcases entry with ⟨b₂, sorted⟩
    intro best hpiv hbest
    have hcur := hpiv (b₂, sorted) List.mem_cons_self
    have hqc0 : (initQuadsM a₁ c₁ b₂ sorted QuadCounts.zero).ret =
        (sumQuads a₁ c₁ (fun x ↦ !sideAfter b₂ x.1) []).add
          (sumQuads a₁ c₁ (fun x ↦ sideAfter b₂ x.1) sorted) := by
      rw [ret_initQuadsM, sumQuads_nil]
    have hrad := radialSweepM_spec regOf cond hBnd hRnd hgp mode a₁ c₁ hcur.1 (stepFnOf b₂)
      (hstepOf b₂ hcur.1) [] sorted best (by simpa using hcur.2.1) (by simpa using hcur.2.2) hbest
    set best' := (radialSweepM a₁ c₁ b₂ (stepFnOf b₂) sorted
      (initQuadsM a₁ c₁ b₂ sorted QuadCounts.zero).ret best).ret
    have hbest'_eq : best' = (radialSweepM a₁ c₁ b₂ (stepFnOf b₂) sorted
        ((sumQuads a₁ c₁ (fun x ↦ !sideAfter b₂ x.1) []).add
          (sumQuads a₁ c₁ (fun x ↦ sideAfter b₂ x.1) sorted)) best).ret := by
      dsimp only [best']; rw [hqc0]
    have hrad' : best'.kb = kB B.toFinset (regOf best'.wedge) ∧
        best'.kr = kR R.toFinset (regOf best'.wedge) ∧
        mode.feasible best'.kb best'.kr ∧
        mode.score best'.kb best'.kr ≤ mode.score best.kb best.kr ∧
        (∀ r₂ : ℝ × ℝ, (r₂, false) ∈ sorted →
          ∀ W : α, cond W (slopeFrom b₂ r₂) (b₂.2 - slopeFrom b₂ r₂ * b₂.1) →
          mode.feasible (kB B.toFinset (regOf W)) (kR R.toFinset (regOf W)) →
          mode.score best'.kb best'.kr ≤
            mode.score (kB B.toFinset (regOf W)) (kR R.toFinset (regOf W))) := by
      rw [hbest'_eq]; exact hrad
    have hih := ih best' (fun e he ↦ hpiv e (List.mem_cons_of_mem _ he))
      ⟨hrad'.1, hrad'.2.1, hrad'.2.2.1⟩
    simp only [sweepPivotsM, TimeM.ret_bind]
    refine ⟨hih.1, hih.2.1, hih.2.2.1, le_trans hih.2.2.2.1 hrad'.2.2.2.1, ?_⟩
    intro e he r₂ hr₂ W hcond hfeas
    rcases List.mem_cons.mp he with rfl | hmem
    · have hr2_in : (r₂, false) ∈ sorted := by
        rw [hcur.2.1.mem_iff, List.mem_filter]
        refine ⟨List.mem_append_right _ (List.mem_map.mpr ⟨r₂, hr₂, rfl⟩), ?_⟩
        rw [decProp_eq_true]
        intro heq
        exact Finset.disjoint_left.mp hgp.disjoint
          (List.mem_toFinset.mpr hcur.1) (List.mem_toFinset.mpr (heq ▸ hr₂))
      exact le_trans hih.2.2.2.1 (hrad'.2.2.2.2 r₂ hr2_in W hcond hfeas)
    · exact hih.2.2.2.2 e hmem r₂ hr₂ W hcond hfeas

/-- Middle loop over `r₁ ∈ R` for a fixed blue point `b₁ ∈ B`. -/
private noncomputable def sweepRedForLine1M {α : Type}
    (pivots : List ((ℝ × ℝ) × List ColoredPt))
    (stepFnOf : ℝ → ℝ → ℝ × ℝ → ℝ → ℝ → QuadCounts → ScoredCand α → ScoredCand α)
    (b₁ : ℝ × ℝ) : List (ℝ × ℝ) → ScoredCand α → TimeM ℕ (ScoredCand α)
  | [], best => pure best
  | r₁ :: rest, best => do
    let a₁ := slopeFrom b₁ r₁
    let c₁ := b₁.2 - a₁ * b₁.1
    let best' ← sweepPivotsM a₁ c₁ (stepFnOf a₁ c₁) pivots best
    sweepRedForLine1M pivots stepFnOf b₁ rest best'

private lemma time_sweepRedForLine1M_le {α : Type}
    (pivots : List ((ℝ × ℝ) × List ColoredPt))
    (stepFnOf : ℝ → ℝ → ℝ × ℝ → ℝ → ℝ → QuadCounts → ScoredCand α → ScoredCand α)
    (b₁ : ℝ × ℝ) (rs : List (ℝ × ℝ)) (m : ℕ)
    (hlen : ∀ entry ∈ pivots, entry.2.length ≤ m) (best : ScoredCand α) :
    (sweepRedForLine1M pivots stepFnOf b₁ rs best).time ≤
      rs.length * (pivots.length * (2 * m)) := by
  induction rs generalizing best with
  | nil => simp [sweepRedForLine1M]
  | cons r₁ rest ih =>
    simp only [sweepRedForLine1M, TimeM.time_bind, List.length_cons]
    have h1 := time_sweepPivotsM_le (slopeFrom b₁ r₁) (b₁.2 - slopeFrom b₁ r₁ * b₁.1)
      (stepFnOf (slopeFrom b₁ r₁) (b₁.2 - slopeFrom b₁ r₁ * b₁.1)) pivots m hlen best
    have h2 := ih (sweepPivotsM (slopeFrom b₁ r₁) (b₁.2 - slopeFrom b₁ r₁ * b₁.1)
      (stepFnOf (slopeFrom b₁ r₁) (b₁.2 - slopeFrom b₁ r₁ * b₁.1)) pivots best).ret
    have hexp : (rest.length + 1) * (pivots.length * (2 * m)) =
        rest.length * (pivots.length * (2 * m)) + pivots.length * (2 * m) := by ring
    rw [hexp]; omega

/-- Outer loop over `b₁ ∈ B` and `r₁ ∈ R`, sweeping all pre-sorted pivots for each `(b₁, r₁)`. -/
private noncomputable def sweepBlueForLine1M {α : Type}
    (pivots : List ((ℝ × ℝ) × List ColoredPt))
    (stepFnOf : ℝ → ℝ → ℝ × ℝ → ℝ → ℝ → QuadCounts → ScoredCand α → ScoredCand α)
    (R : List (ℝ × ℝ)) : List (ℝ × ℝ) → ScoredCand α → TimeM ℕ (ScoredCand α)
  | [], best => pure best
  | b₁ :: rest, best => do
    let best' ← sweepRedForLine1M pivots stepFnOf b₁ R best
    sweepBlueForLine1M pivots stepFnOf R rest best'

private lemma time_sweepBlueForLine1M_le {α : Type}
    (pivots : List ((ℝ × ℝ) × List ColoredPt))
    (stepFnOf : ℝ → ℝ → ℝ × ℝ → ℝ → ℝ → QuadCounts → ScoredCand α → ScoredCand α)
    (R bs : List (ℝ × ℝ)) (m : ℕ)
    (hlen : ∀ entry ∈ pivots, entry.2.length ≤ m) (best : ScoredCand α) :
    (sweepBlueForLine1M pivots stepFnOf R bs best).time ≤
      bs.length * (R.length * (pivots.length * (2 * m))) := by
  induction bs generalizing best with
  | nil => simp [sweepBlueForLine1M]
  | cons b₁ rest ih =>
    simp only [sweepBlueForLine1M, TimeM.time_bind, List.length_cons]
    have h1 := time_sweepRedForLine1M_le pivots stepFnOf b₁ R m hlen best
    have h2 := ih (sweepRedForLine1M pivots stepFnOf b₁ R best).ret
    have hexp : (rest.length + 1) * (R.length * (pivots.length * (2 * m))) =
        rest.length * (R.length * (pivots.length * (2 * m))) +
        R.length * (pivots.length * (2 * m)) := by ring
    rw [hexp]; omega

private lemma sweepBlueForLine1M_spec {α : Type} (regOf : α → Set (ℝ × ℝ))
    (cond : α → ℝ → ℝ → ℝ → ℝ → Prop)
    {B R : List (ℝ × ℝ)} (hBnd : B.Nodup) (hRnd : R.Nodup)
    (hgp : GeneralPosition B.toFinset R.toFinset)
    (mode : OutlierMode) (pivots : List ((ℝ × ℝ) × List ColoredPt))
    (hpiv : ∀ entry ∈ pivots,
      entry.1 ∈ B ∧
      entry.2.Perm
        (((B.map (·, true)) ++ (R.map (·, false))).filter (fun x ↦ decProp (x.1 ≠ entry.1))) ∧
      entry.2.Pairwise (fun x y ↦ slopeFrom entry.1 x.1 ≤ slopeFrom entry.1 y.1))
    (hpiv_cov : ∀ b₂ ∈ B, ∃ sorted, (b₂, sorted) ∈ pivots)
    (stepFnOf : ℝ → ℝ → ℝ × ℝ → ℝ → ℝ → QuadCounts → ScoredCand α → ScoredCand α)
    (hstepOf : ∀ (a₁ c₁ : ℝ), ∀ b₂ ∈ B, ∀ (r₂ : ℝ × ℝ) (pref suff : List ColoredPt)
      (best : ScoredCand α),
      r₂ ∈ R →
      (pref ++ (r₂, false) :: suff).Perm
        (((B.map (·, true)) ++ (R.map (·, false))).filter (fun x ↦ decProp (x.1 ≠ b₂))) →
      (∀ x ∈ pref, slopeFrom b₂ x.1 < slopeFrom b₂ r₂) →
      (∀ x ∈ suff, slopeFrom b₂ r₂ < slopeFrom b₂ x.1) →
      (best.kb = kB B.toFinset (regOf best.wedge) ∧
       best.kr = kR R.toFinset (regOf best.wedge) ∧ mode.feasible best.kb best.kr) →
      let a₂ := slopeFrom b₂ r₂
      let c₂ := b₂.2 - a₂ * b₂.1
      let qc := (sumQuads a₁ c₁ (fun x ↦ !sideAfter b₂ x.1) pref).add
                (sumQuads a₁ c₁ (fun x ↦ sideAfter b₂ x.1) suff)
      let out := stepFnOf a₁ c₁ b₂ a₂ c₂ qc best
      out.kb = kB B.toFinset (regOf out.wedge) ∧
      out.kr = kR R.toFinset (regOf out.wedge) ∧
      mode.feasible out.kb out.kr ∧
      mode.score out.kb out.kr ≤ mode.score best.kb best.kr ∧
      (∀ W : α, cond W a₁ c₁ a₂ c₂ →
        mode.feasible (kB B.toFinset (regOf W)) (kR R.toFinset (regOf W)) →
        mode.score out.kb out.kr ≤
          mode.score (kB B.toFinset (regOf W)) (kR R.toFinset (regOf W)))) :
    ∀ (bs : List (ℝ × ℝ)) (best : ScoredCand α),
      (best.kb = kB B.toFinset (regOf best.wedge) ∧
       best.kr = kR R.toFinset (regOf best.wedge) ∧ mode.feasible best.kb best.kr) →
      let out := (sweepBlueForLine1M pivots stepFnOf R bs best).ret
      out.kb = kB B.toFinset (regOf out.wedge) ∧
      out.kr = kR R.toFinset (regOf out.wedge) ∧
      mode.feasible out.kb out.kr ∧
      mode.score out.kb out.kr ≤ mode.score best.kb best.kr ∧
      (∀ b₁ ∈ bs, ∀ r₁ ∈ R, ∀ b₂ ∈ B, ∀ r₂ ∈ R, ∀ W : α,
        cond W (slopeFrom b₁ r₁) (b₁.2 - slopeFrom b₁ r₁ * b₁.1)
               (slopeFrom b₂ r₂) (b₂.2 - slopeFrom b₂ r₂ * b₂.1) →
        mode.feasible (kB B.toFinset (regOf W)) (kR R.toFinset (regOf W)) →
        mode.score out.kb out.kr ≤
          mode.score (kB B.toFinset (regOf W)) (kR R.toFinset (regOf W))) := by
  have hred : ∀ (b₁ : ℝ × ℝ) (rs : List (ℝ × ℝ)) (best : ScoredCand α),
      (best.kb = kB B.toFinset (regOf best.wedge) ∧
       best.kr = kR R.toFinset (regOf best.wedge) ∧ mode.feasible best.kb best.kr) →
      let out := (sweepRedForLine1M pivots stepFnOf b₁ rs best).ret
      out.kb = kB B.toFinset (regOf out.wedge) ∧
      out.kr = kR R.toFinset (regOf out.wedge) ∧
      mode.feasible out.kb out.kr ∧
      mode.score out.kb out.kr ≤ mode.score best.kb best.kr ∧
      (∀ r₁ ∈ rs, ∀ b₂ ∈ B, ∀ r₂ ∈ R, ∀ W : α,
        cond W (slopeFrom b₁ r₁) (b₁.2 - slopeFrom b₁ r₁ * b₁.1)
               (slopeFrom b₂ r₂) (b₂.2 - slopeFrom b₂ r₂ * b₂.1) →
        mode.feasible (kB B.toFinset (regOf W)) (kR R.toFinset (regOf W)) →
        mode.score out.kb out.kr ≤
          mode.score (kB B.toFinset (regOf W)) (kR R.toFinset (regOf W))) := by
    intro b₁ rs
    induction rs with
    | nil =>
      intro best hbest
      simp only [sweepRedForLine1M, TimeM.ret_pure]
      exact ⟨hbest.1, hbest.2.1, hbest.2.2, le_rfl, fun _ h ↦ by simp at h⟩
    | cons r₁ rest ih =>
      intro best hbest
      set a₁ := slopeFrom b₁ r₁
      set c₁ := b₁.2 - a₁ * b₁.1
      have hp := sweepPivotsM_spec regOf (fun W a₂ c₂ ↦ cond W a₁ c₁ a₂ c₂)
        hBnd hRnd hgp mode a₁ c₁ (stepFnOf a₁ c₁) (hstepOf a₁ c₁) pivots best hpiv hbest
      have hih := ih (sweepPivotsM a₁ c₁ (stepFnOf a₁ c₁) pivots best).ret
        ⟨hp.1, hp.2.1, hp.2.2.1⟩
      simp only [sweepRedForLine1M, TimeM.ret_bind]
      refine ⟨hih.1, hih.2.1, hih.2.2.1, le_trans hih.2.2.2.1 hp.2.2.2.1, ?_⟩
      intro r hr b₂ hb₂ r₂ hr₂ W hcond hfeas
      rcases List.mem_cons.mp hr with rfl | hmem
      · obtain ⟨sorted, hsorted⟩ := hpiv_cov b₂ hb₂
        exact le_trans hih.2.2.2.1 (hp.2.2.2.2 (b₂, sorted) hsorted r₂ hr₂ W hcond hfeas)
      · exact hih.2.2.2.2 r hmem b₂ hb₂ r₂ hr₂ W hcond hfeas
  intro bs
  induction bs with
  | nil =>
    intro best hbest
    simp only [sweepBlueForLine1M, TimeM.ret_pure]
    exact ⟨hbest.1, hbest.2.1, hbest.2.2, le_rfl, fun _ h ↦ by simp at h⟩
  | cons b₁ rest ih =>
    intro best hbest
    have hr := hred b₁ R best hbest
    have hih := ih (sweepRedForLine1M pivots stepFnOf b₁ R best).ret ⟨hr.1, hr.2.1, hr.2.2.1⟩
    simp only [sweepBlueForLine1M, TimeM.ret_bind]
    refine ⟨hih.1, hih.2.1, hih.2.2.1, le_trans hih.2.2.2.1 hr.2.2.2.1, ?_⟩
    intro b hb r₁ hr₁ b₂ hb₂ r₂ hr₂ W hcond hfeas
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact le_trans hih.2.2.2.1 (hr.2.2.2.2 r₁ hr₁ b₂ hb₂ r₂ hr₂ W hcond hfeas)
    · exact hih.2.2.2.2 b hmem r₁ hr₁ b₂ hb₂ r₂ hr₂ W hcond hfeas

/-! ### Section 3: Theorem 3.5 Algorithms and Correctness (`SingleWedge` & `DoubleWedge`) -/

private lemma line_eq_nonVert_slopeFrom {B R : List (ℝ × ℝ)}
    (hgp : GeneralPosition B.toFinset R.toFinset) {ℓ : Line}
    (hrb : ℓ.hasRedAndBlue B.toFinset R.toFinset) :
    ∃ b ∈ B, ∃ r ∈ R,
      ℓ = .nonVert (slopeFrom b r) (b.2 - slopeFrom b r * b.1) := by
  obtain ⟨⟨b, hbB, hb_on⟩, ⟨r, hrR, hr_on⟩⟩ := hrb
  have hbL : b ∈ B := List.mem_toFinset.mp hbB
  have hrL : r ∈ R := List.mem_toFinset.mp hrR
  have hne : b ≠ r := fun h ↦ Finset.disjoint_left.mp hgp.disjoint hbB (h ▸ hrR)
  have hdx : b.1 ≠ r.1 :=
    hgp.distinctX b (Finset.mem_union_left _ hbB) r (Finset.mem_union_right _ hrR) hne
  refine ⟨b, hbL, r, hrL, ?_⟩
  cases ℓ with
  | vert c0 =>
    simp only [Line.locus_vert, Set.mem_ofPred_eq] at hb_on hr_on
    exact absurd (hb_on.trans hr_on.symm) hdx
  | nonVert a c =>
    simp only [Line.locus_nonVert, Set.mem_ofPred_eq] at hb_on hr_on
    have hne0 : r.1 - b.1 ≠ 0 := sub_ne_zero.mpr hdx.symm
    have ha : a = slopeFrom b r := by
      simp only [slopeFrom_eq_div]; rw [eq_div_iff hne0]; linarith
    have hc : c = b.2 - slopeFrom b r * b.1 := by rw [← ha]; linarith
    rw [ha, hc]

/-- `O(n⁴)` brute-force algorithm for **Theorem 3.5** (`main.tex:476-478`) on `SingleWedge`s,
supporting all three outlier objectives (`redOnly`, `blueOnly`, `both`). -/
noncomputable def singleWedgeBruteForceM (mode : OutlierMode) (B R : List (ℝ × ℝ)) :
    TimeM ℕ SingleWedge := do
  let mB ← maxAbsSumM B 1
  let M ← maxAbsSumM R mB
  let Wfull : SingleWedge :=
    ⟨.nonVert (-1) (-M), .nonVert 1 (-M), WithBot.coe_lt_coe.mpr (by norm_num), .north⟩
  let Wempty : SingleWedge :=
    ⟨.nonVert (-1) M, .nonVert 1 M, WithBot.coe_lt_coe.mpr (by norm_num), .north⟩
  let cFull : ScoredCand SingleWedge := ⟨Wfull, 0, R.length⟩
  let cEmpty : ScoredCand SingleWedge := ⟨Wempty, B.length, 0⟩
  let init : ScoredCand SingleWedge :=
    match mode with
    | .blueOnly => pickBetter mode cEmpty cFull
    | _ => pickBetter mode cFull cEmpty
  let bTag ← tagPointsM true B
  let rTag ← tagPointsM false R
  let allPts ← appendColoredM bTag rTag
  let pivots ← buildSortedListsM allPts B
  let stepFnOf : ℝ → ℝ → ℝ × ℝ → ℝ → ℝ → QuadCounts → ScoredCand SingleWedge →
      ScoredCand SingleWedge :=
    fun a₁ c₁ b₂ a₂ c₂ qc best ↦
      if hne : a₁ ≠ a₂ then evalSingleAt mode B.length a₁ c₁ a₂ c₂ hne b₂ qc best
      else best
  let final ← sweepBlueForLine1M pivots stepFnOf R B init
  pure final.wedge

/-- `O(n⁴)` brute-force algorithm for **Theorem 3.5** (`main.tex:476-478`) on `DoubleWedge`s,
supporting all three outlier objectives (`redOnly`, `blueOnly`, `both`). -/
noncomputable def doubleWedgeBruteForceM (mode : OutlierMode) (B R : List (ℝ × ℝ)) :
    TimeM ℕ DoubleWedge := do
  let mB ← maxAbsSumM B 1
  let M ← maxAbsSumM R mB
  let Wfull : DoubleWedge :=
    ⟨.nonVert (-1) (-M), .nonVert 1 (-M), WithBot.coe_lt_coe.mpr (by norm_num), .hourglass⟩
  let Wempty : DoubleWedge :=
    ⟨.nonVert (-1) (-M), .nonVert 1 (-M), WithBot.coe_lt_coe.mpr (by norm_num), .bowtie⟩
  let cFull : ScoredCand DoubleWedge := ⟨Wfull, 0, R.length⟩
  let cEmpty : ScoredCand DoubleWedge := ⟨Wempty, B.length, 0⟩
  let init : ScoredCand DoubleWedge :=
    match mode with
    | .blueOnly => pickBetter mode cEmpty cFull
    | _ => pickBetter mode cFull cEmpty
  let bTag ← tagPointsM true B
  let rTag ← tagPointsM false R
  let allPts ← appendColoredM bTag rTag
  let pivots ← buildSortedListsM allPts B
  let stepFnOf : ℝ → ℝ → ℝ × ℝ → ℝ → ℝ → QuadCounts → ScoredCand DoubleWedge →
      ScoredCand DoubleWedge :=
    fun a₁ c₁ _ a₂ c₂ qc best ↦
      if hne : a₁ ≠ a₂ then evalDoubleAt mode B.length a₁ c₁ a₂ c₂ hne qc best
      else best
  let final ← sweepBlueForLine1M pivots stepFnOf R B init
  pure final.wedge

/-- **Theorem 3.5 (`main.tex:476-478`, single-wedge version)**: Given `B, R ⊂ ℝ²` in general
position with `|B|, |R| ≤ n`, `singleWedgeBruteForceM mode B R` computes an optimal `SingleWedge`
minimizing `kR` (`kB = 0`), `kB` (`kR = 0`), or `kTotal = kR + kB` in `O(n⁴)` time. -/
theorem thm_single_wedge_brute_force :
    ∃ C : ℕ, ∀ (mode : OutlierMode) (n : ℕ) (B R : List (ℝ × ℝ)),
      B.Nodup → R.Nodup → B.length ≤ n → R.length ≤ n →
      GeneralPosition B.toFinset R.toFinset →
      let res := singleWedgeBruteForceM mode B R
      mode.feasible (kB B.toFinset res.ret.region) (kR R.toFinset res.ret.region) ∧
      (∀ W : SingleWedge,
        mode.feasible (kB B.toFinset W.region) (kR R.toFinset W.region) →
        mode.score (kB B.toFinset res.ret.region) (kR R.toFinset res.ret.region) ≤
          mode.score (kB B.toFinset W.region) (kR R.toFinset W.region)) ∧
      res.time ≤ C * (n + 1) ^ 4 := by
  refine ⟨32, fun mode n B R hBnd hRnd hBn hRn hgp ↦ ?_⟩
  set mB := (maxAbsSumM B 1).ret
  set M := (maxAbsSumM R mB).ret
  have hmB := ret_maxAbsSumM_spec B 1
  have hM := ret_maxAbsSumM_spec R mB
  have hB_ltM : ∀ p ∈ B, |p.1| + |p.2| < M := fun p hp ↦ lt_of_lt_of_le (hmB.2 p hp) hM.1
  have hR_ltM : ∀ p ∈ R, |p.1| + |p.2| < M := hM.2
  let Wfull : SingleWedge :=
    ⟨.nonVert (-1) (-M), .nonVert 1 (-M), WithBot.coe_lt_coe.mpr (by norm_num), .north⟩
  let Wempty : SingleWedge :=
    ⟨.nonVert (-1) M, .nonVert 1 M, WithBot.coe_lt_coe.mpr (by norm_num), .north⟩
  have hfull_kB : kB B.toFinset Wfull.region = 0 := by
    rw [kB_eq_zero_iff_of_isClosed Wfull.isClosed_region]
    intro b hb
    have hlt := hB_ltM b (List.mem_toFinset.mp hb)
    have h1 := neg_abs_le b.1; have h2 := le_abs_self b.1; have h3 := neg_abs_le b.2
    rw [SingleWedge.region_of_north rfl]
    simp only [Wfull, northRegion_eq_inter, Set.mem_inter_iff, Line.upperHalf_nonVert,
      Set.mem_ofPred_eq]
    exact ⟨by linarith, by linarith⟩
  have hfull_kR : kR R.toFinset Wfull.region = R.length := by
    rw [kR_eq_card, ← List.toFinset_card_of_nodup hRnd]
    congr 1; ext r
    simp only [mem_redOutliers, and_iff_left_iff_imp]
    intro hr
    have hlt := hR_ltM r (List.mem_toFinset.mp hr)
    have h1 := neg_abs_le r.1; have h2 := le_abs_self r.1; have h3 := neg_abs_le r.2
    rw [Wfull.interior_region]
    simp only [Wfull, Set.mem_inter_iff, Line.openUpperHalf_nonVert, Set.mem_ofPred_eq]
    exact ⟨by linarith, by linarith⟩
  have hempty_kB : kB B.toFinset Wempty.region = B.length := by
    rw [kB_eq_card, ← List.toFinset_card_of_nodup hBnd]
    congr 1; ext b
    simp only [mem_blueOutliers_of_isClosed Wempty.isClosed_region, and_iff_left_iff_imp]
    intro hb hmem
    have hlt := hB_ltM b (List.mem_toFinset.mp hb)
    have h1 := le_abs_self b.1; have h2 := le_abs_self b.2
    rw [SingleWedge.region_of_north rfl] at hmem
    simp only [Wempty, northRegion_eq_inter, Set.mem_inter_iff, Line.upperHalf_nonVert,
      Set.mem_ofPred_eq] at hmem
    linarith
  have hempty_kR : kR R.toFinset Wempty.region = 0 := by
    rw [kR_eq_zero_iff]
    intro r hr hmem
    have hlt := hR_ltM r (List.mem_toFinset.mp hr)
    have h1 := le_abs_self r.1; have h2 := le_abs_self r.2
    rw [Wempty.interior_region] at hmem
    simp only [Wempty, Set.mem_inter_iff, Line.openUpperHalf_nonVert, Set.mem_ofPred_eq] at hmem
    linarith
  let cFull : ScoredCand SingleWedge := ⟨Wfull, 0, R.length⟩
  let cEmpty : ScoredCand SingleWedge := ⟨Wempty, B.length, 0⟩
  let init : ScoredCand SingleWedge :=
    match mode with
    | .blueOnly => pickBetter mode cEmpty cFull
    | _ => pickBetter mode cFull cEmpty
  have hinit : init.kb = kB B.toFinset init.wedge.region ∧
      init.kr = kR R.toFinset init.wedge.region ∧
      mode.feasible init.kb init.kr ∧
      (mode.feasible 0 R.length → mode.score init.kb init.kr ≤ mode.score 0 R.length) ∧
      (mode.feasible B.length 0 → mode.score init.kb init.kr ≤ mode.score B.length 0) := by
    cases mode with
    | redOnly =>
      have hf : OutlierMode.redOnly.feasible cFull.kb cFull.kr := rfl
      refine ⟨?_, ?_, pickBetter_feasible .redOnly cFull cEmpty hf,
        fun _ ↦ pickBetter_le_left .redOnly cFull cEmpty hf,
        fun he ↦ pickBetter_le_right .redOnly cFull cEmpty he⟩
      · dsimp only [init]
        rcases pickBetter_eq_or .redOnly cFull cEmpty with h | h <;>
          rw [h] <;> simp [cFull, cEmpty, hfull_kB, hempty_kB]
      · dsimp only [init]
        rcases pickBetter_eq_or .redOnly cFull cEmpty with h | h <;>
          rw [h] <;> simp [cFull, cEmpty, hfull_kR, hempty_kR]
    | blueOnly =>
      have he : OutlierMode.blueOnly.feasible cEmpty.kb cEmpty.kr := rfl
      refine ⟨?_, ?_, pickBetter_feasible .blueOnly cEmpty cFull he,
        fun hf ↦ pickBetter_le_right .blueOnly cEmpty cFull hf,
        fun _ ↦ pickBetter_le_left .blueOnly cEmpty cFull he⟩
      · dsimp only [init]
        rcases pickBetter_eq_or .blueOnly cEmpty cFull with h | h <;>
          rw [h] <;> simp [cFull, cEmpty, hfull_kB, hempty_kB]
      · dsimp only [init]
        rcases pickBetter_eq_or .blueOnly cEmpty cFull with h | h <;>
          rw [h] <;> simp [cFull, cEmpty, hfull_kR, hempty_kR]
    | both =>
      have hf : OutlierMode.both.feasible cFull.kb cFull.kr := trivial
      refine ⟨?_, ?_, pickBetter_feasible .both cFull cEmpty hf,
        fun _ ↦ pickBetter_le_left .both cFull cEmpty hf,
        fun he ↦ pickBetter_le_right .both cFull cEmpty he⟩
      · dsimp only [init]
        rcases pickBetter_eq_or .both cFull cEmpty with h | h <;>
          rw [h] <;> simp [cFull, cEmpty, hfull_kB, hempty_kB]
      · dsimp only [init]
        rcases pickBetter_eq_or .both cFull cEmpty with h | h <;>
          rw [h] <;> simp [cFull, cEmpty, hfull_kR, hempty_kR]
  set bTag := (tagPointsM true B).ret
  set rTag := (tagPointsM false R).ret
  set allPts := (appendColoredM bTag rTag).ret
  have hall_eq : allPts = (B.map (·, true)) ++ (R.map (·, false)) := by
    dsimp only [allPts, bTag, rTag]
    rw [ret_appendColoredM, ret_tagPointsM, ret_tagPointsM]
  set pivots := (buildSortedListsM allPts B).ret
  have hpiv_all := buildSortedListsM_spec allPts B
  let stepFnOf : ℝ → ℝ → ℝ × ℝ → ℝ → ℝ → QuadCounts → ScoredCand SingleWedge →
      ScoredCand SingleWedge :=
    fun a₁ c₁ b₂ a₂ c₂ qc best ↦
      if hne : a₁ ≠ a₂ then evalSingleAt mode B.length a₁ c₁ a₂ c₂ hne b₂ qc best
      else best
  let cond : SingleWedge → ℝ → ℝ → ℝ → ℝ → Prop :=
    fun W a₁ c₁ a₂ c₂ ↦
      (W.line1 = .nonVert a₁ c₁ ∧ W.line2 = .nonVert a₂ c₂) ∨
      (W.line1 = .nonVert a₂ c₂ ∧ W.line2 = .nonVert a₁ c₁)
  have hstepOf : ∀ (a₁ c₁ : ℝ), ∀ b₂ ∈ B, ∀ (r₂ : ℝ × ℝ) (pref suff : List ColoredPt)
      (best : ScoredCand SingleWedge),
      r₂ ∈ R →
      (pref ++ (r₂, false) :: suff).Perm
        (((B.map (·, true)) ++ (R.map (·, false))).filter (fun x ↦ decProp (x.1 ≠ b₂))) →
      (∀ x ∈ pref, slopeFrom b₂ x.1 < slopeFrom b₂ r₂) →
      (∀ x ∈ suff, slopeFrom b₂ r₂ < slopeFrom b₂ x.1) →
      (best.kb = kB B.toFinset best.wedge.region ∧
       best.kr = kR R.toFinset best.wedge.region ∧ mode.feasible best.kb best.kr) →
      let a₂ := slopeFrom b₂ r₂
      let c₂ := b₂.2 - a₂ * b₂.1
      let qc := (sumQuads a₁ c₁ (fun x ↦ !sideAfter b₂ x.1) pref).add
                (sumQuads a₁ c₁ (fun x ↦ sideAfter b₂ x.1) suff)
      let out := stepFnOf a₁ c₁ b₂ a₂ c₂ qc best
      out.kb = kB B.toFinset out.wedge.region ∧
      out.kr = kR R.toFinset out.wedge.region ∧
      mode.feasible out.kb out.kr ∧
      mode.score out.kb out.kr ≤ mode.score best.kb best.kr ∧
      (∀ W : SingleWedge, cond W a₁ c₁ a₂ c₂ →
        mode.feasible (kB B.toFinset W.region) (kR R.toFinset W.region) →
        mode.score out.kb out.kr ≤
          mode.score (kB B.toFinset W.region) (kR R.toFinset W.region)) := by
    intro a₁ c₁ b₂ hb₂ r₂ pref suff best hr₂ hperm hplt hsgt hbest
    dsimp only [stepFnOf]
    split_ifs with hne
    · exact evalSingleAt_spec hBnd hRnd hgp mode hb₂ hr₂ a₁ c₁ hne hperm hplt hsgt best hbest
    · refine ⟨hbest.1, hbest.2.1, hbest.2.2, le_rfl, fun W hcond _ ↦ ?_⟩
      exfalso
      have heq : a₁ = slopeFrom b₂ r₂ := not_ne_iff.mp hne
      have hsl := W.slope_lt
      rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [h1, h2, Line.slopeVal_nonVert, Line.slopeVal_nonVert,
          WithBot.coe_lt_coe] at hsl <;> linarith
  have hsweep := sweepBlueForLine1M_spec SingleWedge.region cond hBnd hRnd hgp mode pivots
    (fun e he ↦ by have h := hpiv_all.2.2.1 e he; exact ⟨h.1, hall_eq ▸ h.2.1, h.2.2⟩)
    hpiv_all.2.1 stepFnOf hstepOf B init ⟨hinit.1, hinit.2.1, hinit.2.2.1⟩
  set final := (sweepBlueForLine1M pivots stepFnOf R B init).ret
  have hret : (singleWedgeBruteForceM mode B R).ret = final.wedge := by
    unfold singleWedgeBruteForceM
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    rfl
  dsimp only
  rw [hret]
  refine ⟨by rw [← hsweep.1, ← hsweep.2.1]; exact hsweep.2.2.1, ?_, ?_⟩
  · intro W hWfeas
    rw [← hsweep.1, ← hsweep.2.1]
    by_cases hB_ok : ∃ b ∈ B.toFinset, b ∈ W.region
    · by_cases hR_ok : ∃ r ∈ R.toFinset, r ∉ interior W.region
      · obtain ⟨W', h1, h2, hkR, hkB, hkT⟩ := lem_redBlueOptimum_single hgp W hB_ok hR_ok
        obtain ⟨b₁, hb₁, r₁, hr₁, hl1⟩ := line_eq_nonVert_slopeFrom hgp h1
        obtain ⟨b₂, hb₂, r₂, hr₂, hl2⟩ := line_eq_nonVert_slopeFrom hgp h2
        have hW'_feas : mode.feasible (kB B.toFinset W'.region) (kR R.toFinset W'.region) := by
          cases mode <;> simp only [OutlierMode.feasible_redOnly, OutlierMode.feasible_blueOnly,
            OutlierMode.feasible_both] at hWfeas ⊢ <;> omega
        have hW'_score :
            mode.score (kB B.toFinset W'.region) (kR R.toFinset W'.region) ≤
              mode.score (kB B.toFinset W.region) (kR R.toFinset W.region) := by
          cases mode <;> simp only [OutlierMode.score_redOnly, OutlierMode.score_blueOnly,
            OutlierMode.score_both]
          · exact hkR
          · exact hkB
          · rw [kTotal_eq, kTotal_eq] at hkT; omega
        exact le_trans
          (hsweep.2.2.2.2 b₁ hb₁ r₁ hr₁ b₂ hb₂ r₂ hr₂ W' (Or.inl ⟨hl1, hl2⟩) hW'_feas) hW'_score
      · push Not at hR_ok
        have hkR_W : kR R.toFinset W.region = R.length := by
          rw [kR_eq_card, ← List.toFinset_card_of_nodup hRnd]
          congr 1; ext r; simp only [mem_redOutliers, and_iff_left_iff_imp]; exact hR_ok r
        have hfeas_full : mode.feasible 0 R.length := by
          cases mode <;> simp only [OutlierMode.feasible_redOnly, OutlierMode.feasible_blueOnly,
            OutlierMode.feasible_both] at hWfeas ⊢
          omega
        have hscore_le : mode.score 0 R.length ≤
            mode.score (kB B.toFinset W.region) (kR R.toFinset W.region) := by
          cases mode <;> simp only [OutlierMode.score_redOnly, OutlierMode.score_blueOnly,
            OutlierMode.score_both] <;> omega
        exact le_trans hsweep.2.2.2.1 (le_trans (hinit.2.2.2.1 hfeas_full) hscore_le)
    · push Not at hB_ok
      have hkB_W : kB B.toFinset W.region = B.length := by
        rw [kB_eq_card, ← List.toFinset_card_of_nodup hBnd]
        congr 1; ext b; simp only [mem_blueOutliers_of_isClosed W.isClosed_region,
          and_iff_left_iff_imp]; exact hB_ok b
      have hfeas_empty : mode.feasible B.length 0 := by
        cases mode <;> simp only [OutlierMode.feasible_redOnly, OutlierMode.feasible_blueOnly,
          OutlierMode.feasible_both] at hWfeas ⊢
        omega
      have hscore_le : mode.score B.length 0 ≤
          mode.score (kB B.toFinset W.region) (kR R.toFinset W.region) := by
        cases mode <;> simp only [OutlierMode.score_redOnly, OutlierMode.score_blueOnly,
          OutlierMode.score_both] <;> omega
      exact le_trans hsweep.2.2.2.1 (le_trans (hinit.2.2.2.2 hfeas_empty) hscore_le)
  · have htime_eq : (singleWedgeBruteForceM mode B R).time =
        (maxAbsSumM B 1).time + (maxAbsSumM R mB).time + (tagPointsM true B).time +
        (tagPointsM false R).time + (appendColoredM bTag rTag).time +
        (buildSortedListsM allPts B).time +
        (sweepBlueForLine1M pivots stepFnOf R B init).time := by
      unfold singleWedgeBruteForceM
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
      ring
    rw [htime_eq, time_maxAbsSumM, time_maxAbsSumM, time_tagPointsM, time_tagPointsM,
      time_appendColoredM]
    have hbTag_len : bTag.length = B.length := by
      dsimp only [bTag]; rw [ret_tagPointsM, List.length_map]
    have hall_len : allPts.length ≤ 2 * n := by
      rw [hall_eq, List.length_append, List.length_map, List.length_map]; omega
    have hpiv_len : pivots.length = B.length := hpiv_all.1
    have hpiv_elem : ∀ entry ∈ pivots, entry.2.length ≤ 2 * n := by
      intro entry he
      have hperm := (hpiv_all.2.2.1 entry he).2.1
      have h1 : entry.2.length = (allPts.filter (fun x ↦ decProp (x.1 ≠ entry.1))).length :=
        hperm.length_eq
      have h2 := List.length_filter_le (fun x : ColoredPt ↦ decProp (x.1 ≠ entry.1)) allPts
      omega
    have ht_piv := hpiv_all.2.2.2
    have hclog_le : Nat.clog 2 allPts.length ≤ 2 * n + 1 := by
      have h1 : Nat.clog 2 allPts.length ≤ allPts.length :=
        (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr (le_of_lt Nat.lt_two_pow_self)
      omega
    have ht_piv_bound : (buildSortedListsM allPts B).time ≤
        n * (6 * (2 * n) + (2 * n) * (2 * n + 1) + 5) := by
      have h1 : allPts.length * Nat.clog 2 allPts.length ≤ (2 * n) * (2 * n + 1) :=
        Nat.mul_le_mul hall_len hclog_le
      calc (buildSortedListsM allPts B).time
          ≤ B.length * (6 * allPts.length + allPts.length * Nat.clog 2 allPts.length + 5) :=
            ht_piv
        _ ≤ n * (6 * (2 * n) + (2 * n) * (2 * n + 1) + 5) :=
            Nat.mul_le_mul hBn (by omega)
    have ht_sw := time_sweepBlueForLine1M_le pivots stepFnOf R B (2 * n) hpiv_elem init
    have ht_sw_bound : (sweepBlueForLine1M pivots stepFnOf R B init).time ≤ 4 * n ^ 4 := by
      have h1 : B.length * (R.length * (pivots.length * (2 * (2 * n)))) ≤
          n * (n * (n * (4 * n))) :=
        Nat.mul_le_mul hBn (Nat.mul_le_mul hRn (Nat.mul_le_mul (by omega) (by omega)))
      calc (sweepBlueForLine1M pivots stepFnOf R B init).time
          ≤ B.length * (R.length * (pivots.length * (2 * (2 * n)))) := ht_sw
        _ ≤ n * (n * (n * (4 * n))) := h1
        _ = 4 * n ^ 4 := by ring
    nlinarith [sq_nonneg n, sq_nonneg (n ^ 2)]

/-- **Theorem 3.5 (`main.tex:476-478`, double-wedge version)**: Given `B, R ⊂ ℝ²` in general
position with `|B|, |R| ≤ n`, `doubleWedgeBruteForceM mode B R` computes an optimal `DoubleWedge`
minimizing `kR` (`kB = 0`), `kB` (`kR = 0`), or `kTotal = kR + kB` in `O(n⁴)` time. -/
theorem thm_double_wedge_brute_force :
    ∃ C : ℕ, ∀ (mode : OutlierMode) (n : ℕ) (B R : List (ℝ × ℝ)),
      B.Nodup → R.Nodup → B.length ≤ n → R.length ≤ n →
      GeneralPosition B.toFinset R.toFinset →
      let res := doubleWedgeBruteForceM mode B R
      mode.feasible (kB B.toFinset res.ret.region) (kR R.toFinset res.ret.region) ∧
      (∀ W : DoubleWedge,
        mode.feasible (kB B.toFinset W.region) (kR R.toFinset W.region) →
        mode.score (kB B.toFinset res.ret.region) (kR R.toFinset res.ret.region) ≤
          mode.score (kB B.toFinset W.region) (kR R.toFinset W.region)) ∧
      res.time ≤ C * (n + 1) ^ 4 := by
  refine ⟨32, fun mode n B R hBnd hRnd hBn hRn hgp ↦ ?_⟩
  set mB := (maxAbsSumM B 1).ret
  set M := (maxAbsSumM R mB).ret
  have hmB := ret_maxAbsSumM_spec B 1
  have hM := ret_maxAbsSumM_spec R mB
  have hB_ltM : ∀ p ∈ B, |p.1| + |p.2| < M := fun p hp ↦ lt_of_lt_of_le (hmB.2 p hp) hM.1
  have hR_ltM : ∀ p ∈ R, |p.1| + |p.2| < M := hM.2
  let Wfull : DoubleWedge :=
    ⟨.nonVert (-1) (-M), .nonVert 1 (-M), WithBot.coe_lt_coe.mpr (by norm_num), .hourglass⟩
  let Wempty : DoubleWedge :=
    ⟨.nonVert (-1) (-M), .nonVert 1 (-M), WithBot.coe_lt_coe.mpr (by norm_num), .bowtie⟩
  have hfull_kB : kB B.toFinset Wfull.region = 0 := by
    rw [kB_eq_zero_iff_of_isClosed Wfull.isClosed_region]
    intro b hb
    have hlt := hB_ltM b (List.mem_toFinset.mp hb)
    have h1 := neg_abs_le b.1; have h2 := le_abs_self b.1; have h3 := neg_abs_le b.2
    rw [DoubleWedge.region_of_hourglass rfl]
    simp only [Wfull, northRegion_eq_inter, southRegion_eq_inter, Set.mem_union,
      Set.mem_inter_iff, Line.upperHalf_nonVert, Set.mem_ofPred_eq]
    exact Or.inl ⟨by linarith, by linarith⟩
  have hfull_kR : kR R.toFinset Wfull.region = R.length := by
    rw [kR_eq_card, ← List.toFinset_card_of_nodup hRnd]
    congr 1; ext r
    simp only [mem_redOutliers, and_iff_left_iff_imp]
    intro hr
    have hlt := hR_ltM r (List.mem_toFinset.mp hr)
    have h1 := neg_abs_le r.1; have h2 := le_abs_self r.1; have h3 := neg_abs_le r.2
    rw [Wfull.interior_region]
    simp only [Wfull, Set.mem_union, Set.mem_inter_iff, Line.openUpperHalf_nonVert,
      Set.mem_ofPred_eq]
    exact Or.inl ⟨by linarith, by linarith⟩
  have hempty_kB : kB B.toFinset Wempty.region = B.length := by
    rw [kB_eq_card, ← List.toFinset_card_of_nodup hBnd]
    congr 1; ext b
    simp only [mem_blueOutliers_of_isClosed Wempty.isClosed_region, and_iff_left_iff_imp]
    intro hb hmem
    have hlt := hB_ltM b (List.mem_toFinset.mp hb)
    have h1 := neg_abs_le b.1; have h2 := le_abs_self b.1; have h3 := neg_abs_le b.2
    rw [DoubleWedge.region_of_bowtie rfl] at hmem
    simp only [Wempty, eastRegion_eq_inter, westRegion_eq_inter, Set.mem_union,
      Set.mem_inter_iff, Line.upperHalf_nonVert, Line.lowerHalf_nonVert, Set.mem_ofPred_eq] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
  have hempty_kR : kR R.toFinset Wempty.region = 0 := by
    rw [kR_eq_zero_iff]
    intro r hr hmem
    have hlt := hR_ltM r (List.mem_toFinset.mp hr)
    have h1 := neg_abs_le r.1; have h2 := le_abs_self r.1; have h3 := neg_abs_le r.2
    rw [Wempty.interior_region] at hmem
    simp only [Wempty, Set.mem_union, Set.mem_inter_iff, Line.openUpperHalf_nonVert,
      Line.openLowerHalf_nonVert,
      Set.mem_ofPred_eq] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
  let cFull : ScoredCand DoubleWedge := ⟨Wfull, 0, R.length⟩
  let cEmpty : ScoredCand DoubleWedge := ⟨Wempty, B.length, 0⟩
  let init : ScoredCand DoubleWedge :=
    match mode with
    | .blueOnly => pickBetter mode cEmpty cFull
    | _ => pickBetter mode cFull cEmpty
  have hinit : init.kb = kB B.toFinset init.wedge.region ∧
      init.kr = kR R.toFinset init.wedge.region ∧
      mode.feasible init.kb init.kr ∧
      (mode.feasible 0 R.length → mode.score init.kb init.kr ≤ mode.score 0 R.length) ∧
      (mode.feasible B.length 0 → mode.score init.kb init.kr ≤ mode.score B.length 0) := by
    cases mode with
    | redOnly =>
      have hf : OutlierMode.redOnly.feasible cFull.kb cFull.kr := rfl
      refine ⟨?_, ?_, pickBetter_feasible .redOnly cFull cEmpty hf,
        fun _ ↦ pickBetter_le_left .redOnly cFull cEmpty hf,
        fun he ↦ pickBetter_le_right .redOnly cFull cEmpty he⟩
      · dsimp only [init]
        rcases pickBetter_eq_or .redOnly cFull cEmpty with h | h <;>
          rw [h] <;> simp [cFull, cEmpty, hfull_kB, hempty_kB]
      · dsimp only [init]
        rcases pickBetter_eq_or .redOnly cFull cEmpty with h | h <;>
          rw [h] <;> simp [cFull, cEmpty, hfull_kR, hempty_kR]
    | blueOnly =>
      have he : OutlierMode.blueOnly.feasible cEmpty.kb cEmpty.kr := rfl
      refine ⟨?_, ?_, pickBetter_feasible .blueOnly cEmpty cFull he,
        fun hf ↦ pickBetter_le_right .blueOnly cEmpty cFull hf,
        fun _ ↦ pickBetter_le_left .blueOnly cEmpty cFull he⟩
      · dsimp only [init]
        rcases pickBetter_eq_or .blueOnly cEmpty cFull with h | h <;>
          rw [h] <;> simp [cFull, cEmpty, hfull_kB, hempty_kB]
      · dsimp only [init]
        rcases pickBetter_eq_or .blueOnly cEmpty cFull with h | h <;>
          rw [h] <;> simp [cFull, cEmpty, hfull_kR, hempty_kR]
    | both =>
      have hf : OutlierMode.both.feasible cFull.kb cFull.kr := trivial
      refine ⟨?_, ?_, pickBetter_feasible .both cFull cEmpty hf,
        fun _ ↦ pickBetter_le_left .both cFull cEmpty hf,
        fun he ↦ pickBetter_le_right .both cFull cEmpty he⟩
      · dsimp only [init]
        rcases pickBetter_eq_or .both cFull cEmpty with h | h <;>
          rw [h] <;> simp [cFull, cEmpty, hfull_kB, hempty_kB]
      · dsimp only [init]
        rcases pickBetter_eq_or .both cFull cEmpty with h | h <;>
          rw [h] <;> simp [cFull, cEmpty, hfull_kR, hempty_kR]
  set bTag := (tagPointsM true B).ret
  set rTag := (tagPointsM false R).ret
  set allPts := (appendColoredM bTag rTag).ret
  have hall_eq : allPts = (B.map (·, true)) ++ (R.map (·, false)) := by
    dsimp only [allPts, bTag, rTag]
    rw [ret_appendColoredM, ret_tagPointsM, ret_tagPointsM]
  set pivots := (buildSortedListsM allPts B).ret
  have hpiv_all := buildSortedListsM_spec allPts B
  let stepFnOf : ℝ → ℝ → ℝ × ℝ → ℝ → ℝ → QuadCounts → ScoredCand DoubleWedge →
      ScoredCand DoubleWedge :=
    fun a₁ c₁ _ a₂ c₂ qc best ↦
      if hne : a₁ ≠ a₂ then evalDoubleAt mode B.length a₁ c₁ a₂ c₂ hne qc best
      else best
  let cond : DoubleWedge → ℝ → ℝ → ℝ → ℝ → Prop :=
    fun W a₁ c₁ a₂ c₂ ↦
      (W.line1 = .nonVert a₁ c₁ ∧ W.line2 = .nonVert a₂ c₂) ∨
      (W.line1 = .nonVert a₂ c₂ ∧ W.line2 = .nonVert a₁ c₁)
  have hstepOf : ∀ (a₁ c₁ : ℝ), ∀ b₂ ∈ B, ∀ (r₂ : ℝ × ℝ) (pref suff : List ColoredPt)
      (best : ScoredCand DoubleWedge),
      r₂ ∈ R →
      (pref ++ (r₂, false) :: suff).Perm
        (((B.map (·, true)) ++ (R.map (·, false))).filter (fun x ↦ decProp (x.1 ≠ b₂))) →
      (∀ x ∈ pref, slopeFrom b₂ x.1 < slopeFrom b₂ r₂) →
      (∀ x ∈ suff, slopeFrom b₂ r₂ < slopeFrom b₂ x.1) →
      (best.kb = kB B.toFinset best.wedge.region ∧
       best.kr = kR R.toFinset best.wedge.region ∧ mode.feasible best.kb best.kr) →
      let a₂ := slopeFrom b₂ r₂
      let c₂ := b₂.2 - a₂ * b₂.1
      let qc := (sumQuads a₁ c₁ (fun x ↦ !sideAfter b₂ x.1) pref).add
                (sumQuads a₁ c₁ (fun x ↦ sideAfter b₂ x.1) suff)
      let out := stepFnOf a₁ c₁ b₂ a₂ c₂ qc best
      out.kb = kB B.toFinset out.wedge.region ∧
      out.kr = kR R.toFinset out.wedge.region ∧
      mode.feasible out.kb out.kr ∧
      mode.score out.kb out.kr ≤ mode.score best.kb best.kr ∧
      (∀ W : DoubleWedge, cond W a₁ c₁ a₂ c₂ →
        mode.feasible (kB B.toFinset W.region) (kR R.toFinset W.region) →
        mode.score out.kb out.kr ≤
          mode.score (kB B.toFinset W.region) (kR R.toFinset W.region)) := by
    intro a₁ c₁ b₂ hb₂ r₂ pref suff best hr₂ hperm hplt hsgt hbest
    dsimp only [stepFnOf]
    split_ifs with hne
    · exact evalDoubleAt_spec hBnd hRnd hgp mode hb₂ hr₂ a₁ c₁ hne hperm hplt hsgt best hbest
    · refine ⟨hbest.1, hbest.2.1, hbest.2.2, le_rfl, fun W hcond _ ↦ ?_⟩
      exfalso
      have heq : a₁ = slopeFrom b₂ r₂ := not_ne_iff.mp hne
      have hsl := W.slope_lt
      rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [h1, h2, Line.slopeVal_nonVert, Line.slopeVal_nonVert,
          WithBot.coe_lt_coe] at hsl <;> linarith
  have hsweep := sweepBlueForLine1M_spec DoubleWedge.region cond hBnd hRnd hgp mode pivots
    (fun e he ↦ by have h := hpiv_all.2.2.1 e he; exact ⟨h.1, hall_eq ▸ h.2.1, h.2.2⟩)
    hpiv_all.2.1 stepFnOf hstepOf B init ⟨hinit.1, hinit.2.1, hinit.2.2.1⟩
  set final := (sweepBlueForLine1M pivots stepFnOf R B init).ret
  have hret : (doubleWedgeBruteForceM mode B R).ret = final.wedge := by
    unfold doubleWedgeBruteForceM
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    rfl
  dsimp only
  rw [hret]
  refine ⟨by rw [← hsweep.1, ← hsweep.2.1]; exact hsweep.2.2.1, ?_, ?_⟩
  · intro W hWfeas
    rw [← hsweep.1, ← hsweep.2.1]
    by_cases hB_ok : ∃ b ∈ B.toFinset, b ∈ W.region
    · by_cases hR_ok : ∃ r ∈ R.toFinset, r ∉ interior W.region
      · obtain ⟨W', h1, h2, hkR, hkB, hkT⟩ := lem_redBlueOptimum_double hgp W hB_ok hR_ok
        obtain ⟨b₁, hb₁, r₁, hr₁, hl1⟩ := line_eq_nonVert_slopeFrom hgp h1
        obtain ⟨b₂, hb₂, r₂, hr₂, hl2⟩ := line_eq_nonVert_slopeFrom hgp h2
        have hW'_feas : mode.feasible (kB B.toFinset W'.region) (kR R.toFinset W'.region) := by
          cases mode <;> simp only [OutlierMode.feasible_redOnly, OutlierMode.feasible_blueOnly,
            OutlierMode.feasible_both] at hWfeas ⊢ <;> omega
        have hW'_score :
            mode.score (kB B.toFinset W'.region) (kR R.toFinset W'.region) ≤
              mode.score (kB B.toFinset W.region) (kR R.toFinset W.region) := by
          cases mode <;> simp only [OutlierMode.score_redOnly, OutlierMode.score_blueOnly,
            OutlierMode.score_both]
          · exact hkR
          · exact hkB
          · rw [kTotal_eq, kTotal_eq] at hkT; omega
        exact le_trans
          (hsweep.2.2.2.2 b₁ hb₁ r₁ hr₁ b₂ hb₂ r₂ hr₂ W' (Or.inl ⟨hl1, hl2⟩) hW'_feas) hW'_score
      · push Not at hR_ok
        have hkR_W : kR R.toFinset W.region = R.length := by
          rw [kR_eq_card, ← List.toFinset_card_of_nodup hRnd]
          congr 1; ext r; simp only [mem_redOutliers, and_iff_left_iff_imp]; exact hR_ok r
        have hfeas_full : mode.feasible 0 R.length := by
          cases mode <;> simp only [OutlierMode.feasible_redOnly, OutlierMode.feasible_blueOnly,
            OutlierMode.feasible_both] at hWfeas ⊢
          omega
        have hscore_le : mode.score 0 R.length ≤
            mode.score (kB B.toFinset W.region) (kR R.toFinset W.region) := by
          cases mode <;> simp only [OutlierMode.score_redOnly, OutlierMode.score_blueOnly,
            OutlierMode.score_both] <;> omega
        exact le_trans hsweep.2.2.2.1 (le_trans (hinit.2.2.2.1 hfeas_full) hscore_le)
    · push Not at hB_ok
      have hkB_W : kB B.toFinset W.region = B.length := by
        rw [kB_eq_card, ← List.toFinset_card_of_nodup hBnd]
        congr 1; ext b; simp only [mem_blueOutliers_of_isClosed W.isClosed_region,
          and_iff_left_iff_imp]; exact hB_ok b
      have hfeas_empty : mode.feasible B.length 0 := by
        cases mode <;> simp only [OutlierMode.feasible_redOnly, OutlierMode.feasible_blueOnly,
          OutlierMode.feasible_both] at hWfeas ⊢
        omega
      have hscore_le : mode.score B.length 0 ≤
          mode.score (kB B.toFinset W.region) (kR R.toFinset W.region) := by
        cases mode <;> simp only [OutlierMode.score_redOnly, OutlierMode.score_blueOnly,
          OutlierMode.score_both] <;> omega
      exact le_trans hsweep.2.2.2.1 (le_trans (hinit.2.2.2.2 hfeas_empty) hscore_le)
  · have htime_eq : (doubleWedgeBruteForceM mode B R).time =
        (maxAbsSumM B 1).time + (maxAbsSumM R mB).time + (tagPointsM true B).time +
        (tagPointsM false R).time + (appendColoredM bTag rTag).time +
        (buildSortedListsM allPts B).time +
        (sweepBlueForLine1M pivots stepFnOf R B init).time := by
      unfold doubleWedgeBruteForceM
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
      ring
    rw [htime_eq, time_maxAbsSumM, time_maxAbsSumM, time_tagPointsM, time_tagPointsM,
      time_appendColoredM]
    have hbTag_len : bTag.length = B.length := by
      dsimp only [bTag]; rw [ret_tagPointsM, List.length_map]
    have hall_len : allPts.length ≤ 2 * n := by
      rw [hall_eq, List.length_append, List.length_map, List.length_map]; omega
    have hpiv_len : pivots.length = B.length := hpiv_all.1
    have hpiv_elem : ∀ entry ∈ pivots, entry.2.length ≤ 2 * n := by
      intro entry he
      have hperm := (hpiv_all.2.2.1 entry he).2.1
      have h1 : entry.2.length = (allPts.filter (fun x ↦ decProp (x.1 ≠ entry.1))).length :=
        hperm.length_eq
      have h2 := List.length_filter_le (fun x : ColoredPt ↦ decProp (x.1 ≠ entry.1)) allPts
      omega
    have ht_piv := hpiv_all.2.2.2
    have hclog_le : Nat.clog 2 allPts.length ≤ 2 * n + 1 := by
      have h1 : Nat.clog 2 allPts.length ≤ allPts.length :=
        (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr (le_of_lt Nat.lt_two_pow_self)
      omega
    have ht_piv_bound : (buildSortedListsM allPts B).time ≤
        n * (6 * (2 * n) + (2 * n) * (2 * n + 1) + 5) := by
      have h1 : allPts.length * Nat.clog 2 allPts.length ≤ (2 * n) * (2 * n + 1) :=
        Nat.mul_le_mul hall_len hclog_le
      calc (buildSortedListsM allPts B).time
          ≤ B.length * (6 * allPts.length + allPts.length * Nat.clog 2 allPts.length + 5) :=
            ht_piv
        _ ≤ n * (6 * (2 * n) + (2 * n) * (2 * n + 1) + 5) :=
            Nat.mul_le_mul hBn (by omega)
    have ht_sw := time_sweepBlueForLine1M_le pivots stepFnOf R B (2 * n) hpiv_elem init
    have ht_sw_bound : (sweepBlueForLine1M pivots stepFnOf R B init).time ≤ 4 * n ^ 4 := by
      have h1 : B.length * (R.length * (pivots.length * (2 * (2 * n)))) ≤
          n * (n * (n * (4 * n))) :=
        Nat.mul_le_mul hBn (Nat.mul_le_mul hRn (Nat.mul_le_mul (by omega) (by omega)))
      calc (sweepBlueForLine1M pivots stepFnOf R B init).time
          ≤ B.length * (R.length * (pivots.length * (2 * (2 * n)))) := ht_sw
        _ ≤ n * (n * (n * (4 * n))) := h1
        _ = 4 * n ^ 4 := by ring
    nlinarith [sq_nonneg n, sq_nonneg (n ^ 2)]

end Papers.arxiv_2401_02897
