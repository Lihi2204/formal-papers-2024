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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 2D Orthogonal Regions and `O(n log n)` Minimum/Maximum Ply Sweep (Lemma 6.1)

This module formalizes axis-aligned orthogonal regions (`AxisRect`, `OrthoRegion`), a skeleton
segment tree (`SegTree`) supporting `O(log n)` range updates and `O(1)` minimum/maximum ply
queries, and the `O(n log n)` plane-sweep algorithm of Lemma 6.1 (`lem:minimum_ply`,
`main.tex:743-746`) together with its maximum-ply companion (used in Section 7.2).

## Main definitions

- `AxisRect`, `OrthoRegion`, `rectPly`, `orthoPly`: axis-aligned rectangles, constant-complexity
  orthogonal regions (as pairwise-disjoint unions of rectangles), and 2D ply counts.
- `Ply2DResult`, `rectPly2DSweepM`, `orthoPly2DSweepM`: exact `O(m log m)` 2D plane sweep
  computing both minimum-ply and maximum-ply points in `ℝ²`.

## Main results

- `orthoPly_eq_rectPly_flatMap`: ply of orthogonal regions equals ply of their constituent
  rectangles.
- `rectPly2DSweepM_spec`, `rectPly2DSweepM_time_le`: correctness and `O(m log m)` complexity.
- `lem_minimum_ply`: **Lemma 6.1 (`lem:minimum_ply`, `main.tex:743-746`)**.
- `lem_maximum_ply`: maximum-ply companion for Section 7.2.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-! ### Axis-Aligned Rectangles and Orthogonal Regions -/

/-- A (possibly open, closed, half-open, or unbounded) axis-aligned rectangle `I_x × I_y` in
`ℝ²`. -/
@[ext]
structure AxisRect where
  /-- Horizontal interval `I_x`. -/
  xInt : Interval1D
  /-- Vertical interval `I_y`. -/
  yInt : Interval1D

/-- Membership of `p : ℝ × ℝ` in an axis-aligned rectangle `R`. -/
@[expose]
def AxisRect.mem (R : AxisRect) (p : ℝ × ℝ) : Prop :=
  R.xInt.mem p.1 ∧ R.yInt.mem p.2

/-- Membership characterization for `AxisRect`. -/
theorem AxisRect.mem_iff (R : AxisRect) (p : ℝ × ℝ) :
    R.mem p ↔ R.xInt.mem p.1 ∧ R.yInt.mem p.2 := Iff.rfl

/-- The whole plane `ℝ²` as an `AxisRect`. -/
def AxisRect.univ : AxisRect :=
  ⟨Interval1D.univ, Interval1D.univ⟩

/-- The empty rectangle. -/
def AxisRect.empty : AxisRect :=
  ⟨Interval1D.empty, Interval1D.empty⟩

/-- Membership in `AxisRect.univ`. -/
@[simp]
theorem AxisRect.mem_univ (p : ℝ × ℝ) : AxisRect.univ.mem p :=
  ⟨Interval1D.mem_univ p.1, Interval1D.mem_univ p.2⟩

/-- Membership in `AxisRect.empty` is always false. -/
@[simp]
theorem AxisRect.not_mem_empty (p : ℝ × ℝ) : ¬ AxisRect.empty.mem p :=
  fun h ↦ Interval1D.not_mem_empty p.1 h.1

/-- Ply of a list of axis-aligned rectangles at a point `p : ℝ × ℝ`. -/
noncomputable def rectPly (rects : List AxisRect) (p : ℝ × ℝ) : ℕ :=
  (rects.filter (fun R ↦ decProp (R.mem p))).length

/-- `rectPly` on the empty list is `0`. -/
@[simp]
theorem rectPly_nil (p : ℝ × ℝ) : rectPly [] p = 0 := by
  simp [rectPly]

/-- `rectPly` on a cons list. -/
@[simp]
theorem rectPly_cons (R : AxisRect) (rest : List AxisRect) (p : ℝ × ℝ) :
    rectPly (R :: rest) p = (if decProp (R.mem p) then 1 else 0) + rectPly rest p := by
  unfold rectPly
  rw [List.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

/-- `rectPly` distributes over list append. -/
@[simp]
theorem rectPly_append (rs₁ rs₂ : List AxisRect) (p : ℝ × ℝ) :
    rectPly (rs₁ ++ rs₂) p = rectPly rs₁ p + rectPly rs₂ p := by
  induction rs₁ with
  | nil => simp
  | cons R rest ih => simp [ih, Nat.add_assoc]

/-- An axis-aligned orthogonal region represented as a disjoint union of axis-aligned rectangles
(matching the decomposition in the proof of Lemma 6.1, `main.tex:749`). -/
structure OrthoRegion where
  /-- Constituent axis-aligned rectangles whose disjoint union is the region. -/
  rects : List AxisRect
  /-- Pairwise disjointness of the constituent rectangles. -/
  pairwiseDisjoint : rects.Pairwise (fun R₁ R₂ ↦ ∀ p, ¬ (R₁.mem p ∧ R₂.mem p))

/-- Membership of `p : ℝ × ℝ` in an orthogonal region `O`. -/
@[expose]
def OrthoRegion.mem (O : OrthoRegion) (p : ℝ × ℝ) : Prop :=
  ∃ R ∈ O.rects, R.mem p

/-- Membership characterization for `OrthoRegion`. -/
theorem OrthoRegion.mem_iff (O : OrthoRegion) (p : ℝ × ℝ) :
    O.mem p ↔ ∃ R ∈ O.rects, R.mem p := Iff.rfl

/-- Ply of a list of orthogonal regions at a point `p : ℝ × ℝ`. -/
noncomputable def orthoPly (regions : List OrthoRegion) (p : ℝ × ℝ) : ℕ :=
  (regions.filter (fun O ↦ decProp (O.mem p))).length

/-- `orthoPly` on the empty list is `0`. -/
@[simp]
theorem orthoPly_nil (p : ℝ × ℝ) : orthoPly [] p = 0 := by
  simp [orthoPly]

/-- `orthoPly` on a cons list. -/
@[simp]
theorem orthoPly_cons (O : OrthoRegion) (rest : List OrthoRegion) (p : ℝ × ℝ) :
    orthoPly (O :: rest) p = (if decProp (O.mem p) then 1 else 0) + orthoPly rest p := by
  unfold orthoPly
  rw [List.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

private lemma rectPly_pairwiseDisjoint {rects : List AxisRect}
    (hpd : rects.Pairwise (fun R₁ R₂ ↦ ∀ p, ¬ (R₁.mem p ∧ R₂.mem p))) (p : ℝ × ℝ) :
    rectPly rects p = if decProp (∃ R ∈ rects, R.mem p) then 1 else 0 := by
  induction rects with
  | nil => simp
  | cons R rest ih =>
    rw [List.pairwise_cons] at hpd
    rw [rectPly_cons, ih hpd.2]
    by_cases hR : R.mem p
    · have hnone : ¬ ∃ R' ∈ rest, R'.mem p := by
        rintro ⟨R', hR', hm'⟩
        exact hpd.1 R' hR' p ⟨hR, hm'⟩
      simp [hR, hnone]
    · by_cases hrest : ∃ R' ∈ rest, R'.mem p
      · simp [hR, hrest]
      · simp [hR, hrest]

/-- The ply of a list of orthogonal regions equals the rectangle ply of their flattened
constituent rectangles. -/
theorem orthoPly_eq_rectPly_flatMap (regions : List OrthoRegion) (p : ℝ × ℝ) :
    orthoPly regions p = rectPly (regions.flatMap OrthoRegion.rects) p := by
  induction regions with
  | nil => simp
  | cons O rest ih =>
    simp only [orthoPly_cons, List.flatMap_cons, rectPly_append, ih]
    rw [rectPly_pairwiseDisjoint O.pairwiseDisjoint p]
    rfl

/-! ### Skeleton Segment Tree for 1D Range-Add and Global Min/Max Queries -/

/-- Skeleton binary segment tree over elementary `y`-cells `[lo, hi)` storing canonical-subset
cover counts (`cover`), subtree minimum (`minVal`, `minIdx`), and subtree maximum
(`maxVal`, `maxIdx`). -/
private inductive SegTree where
  | leaf (idx : ℕ) (cover : ℤ)
  | node (lo hi : ℕ) (cover minVal : ℤ) (minIdx : ℕ) (maxVal : ℤ) (maxIdx : ℕ)
      (left right : SegTree)

private def SegTree.minVal : SegTree → ℤ
  | .leaf _ c => c
  | .node _ _ _ mv _ _ _ _ _ => mv

private def SegTree.minIdx : SegTree → ℕ
  | .leaf idx _ => idx
  | .node _ _ _ _ mi _ _ _ _ => mi

private def SegTree.maxVal : SegTree → ℤ
  | .leaf _ c => c
  | .node _ _ _ _ _ Mv _ _ _ => Mv

private def SegTree.maxIdx : SegTree → ℕ
  | .leaf idx _ => idx
  | .node _ _ _ _ _ _ Mi _ _ => Mi

private def SegTree.height : SegTree → ℕ
  | .leaf _ _ => 0
  | .node _ _ _ _ _ _ _ L R => max L.height R.height + 1

private def SegTree.eval : SegTree → ℕ → ℤ
  | .leaf _ c, _ => c
  | .node lo hi c _ _ _ _ L R, i =>
    c + if i < (lo + hi) / 2 then L.eval i else R.eval i

private def SegTree.Valid (lo hi : ℕ) : SegTree → Prop
  | .leaf idx _ => lo + 1 = hi ∧ idx = lo
  | .node lo' hi' c mv mi Mv Mi L R =>
    lo' = lo ∧ hi' = hi ∧ lo + 1 < hi ∧
    L.Valid lo ((lo + hi) / 2) ∧ R.Valid ((lo + hi) / 2) hi ∧
    mv = c + min L.minVal R.minVal ∧
    mi = (if L.minVal ≤ R.minVal then L.minIdx else R.minIdx) ∧
    Mv = c + max L.maxVal R.maxVal ∧
    Mi = (if R.maxVal ≤ L.maxVal then L.maxIdx else R.maxIdx)

private lemma SegTree.valid_min_spec {lo hi : ℕ} {t : SegTree} (hv : t.Valid lo hi) :
    lo ≤ t.minIdx ∧ t.minIdx < hi ∧ t.eval t.minIdx = t.minVal ∧
      ∀ i, lo ≤ i → i < hi → t.minVal ≤ t.eval i := by
  induction t generalizing lo hi with
  | leaf idx c =>
    rcases hv with ⟨h1, rfl⟩
    refine ⟨le_rfl, by dsimp [SegTree.minIdx]; omega, rfl, fun i _ _ ↦ le_rfl⟩
  | node lo' hi' c mv mi Mv Mi L R ihL ihR =>
    rcases hv with ⟨hlo_eq, hhi_eq, hlt, hvL, hvR, hmv, hmi, _, _⟩
    subst hlo_eq; subst hhi_eq
    set mid := (lo' + hi') / 2
    obtain ⟨hL1, hL2, hL3, hL4⟩ := ihL hvL
    obtain ⟨hR1, hR2, hR3, hR4⟩ := ihR hvR
    have hmid1 : lo' < mid := by omega
    have hmid2 : mid < hi' := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [SegTree.minIdx]; rw [hmi]; split_ifs <;> omega
    · dsimp only [SegTree.minIdx]; rw [hmi]; split_ifs <;> omega
    · dsimp only [SegTree.eval, SegTree.minIdx, SegTree.minVal]
      rw [hmi, hmv]
      by_cases hcmp : L.minVal ≤ R.minVal
      · simp only [hcmp, ↓reduceIte, min_eq_left hcmp]
        have hltL : L.minIdx < (lo' + hi') / 2 := hL2
        simp only [hltL, ↓reduceIte, hL3]
      · simp only [hcmp, ↓reduceIte, min_eq_right (le_of_not_ge hcmp)]
        have hgeR : ¬ (R.minIdx < (lo' + hi') / 2) := by omega
        simp only [hgeR, ↓reduceIte, hR3]
    · intro i hlo hhi
      dsimp only [SegTree.eval, SegTree.minVal]
      rw [hmv]
      split_ifs with hlti
      · have := hL4 i hlo hlti
        linarith [min_le_left L.minVal R.minVal]
      · have := hR4 i (by omega) hhi
        linarith [min_le_right L.minVal R.minVal]

private lemma SegTree.valid_max_spec {lo hi : ℕ} {t : SegTree} (hv : t.Valid lo hi) :
    lo ≤ t.maxIdx ∧ t.maxIdx < hi ∧ t.eval t.maxIdx = t.maxVal ∧
      ∀ i, lo ≤ i → i < hi → t.eval i ≤ t.maxVal := by
  induction t generalizing lo hi with
  | leaf idx c =>
    rcases hv with ⟨h1, rfl⟩
    refine ⟨le_rfl, by dsimp [SegTree.maxIdx]; omega, rfl, fun i _ _ ↦ le_rfl⟩
  | node lo' hi' c mv mi Mv Mi L R ihL ihR =>
    rcases hv with ⟨hlo_eq, hhi_eq, hlt, hvL, hvR, _, _, hMv, hMi⟩
    subst hlo_eq; subst hhi_eq
    set mid := (lo' + hi') / 2
    obtain ⟨hL1, hL2, hL3, hL4⟩ := ihL hvL
    obtain ⟨hR1, hR2, hR3, hR4⟩ := ihR hvR
    have hmid1 : lo' < mid := by omega
    have hmid2 : mid < hi' := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [SegTree.maxIdx]; rw [hMi]; split_ifs <;> omega
    · dsimp only [SegTree.maxIdx]; rw [hMi]; split_ifs <;> omega
    · dsimp only [SegTree.eval, SegTree.maxIdx, SegTree.maxVal]
      rw [hMi, hMv]
      by_cases hcmp : R.maxVal ≤ L.maxVal
      · simp only [hcmp, ↓reduceIte, max_eq_left hcmp]
        have hltL : L.maxIdx < (lo' + hi') / 2 := hL2
        simp only [hltL, ↓reduceIte, hL3]
      · simp only [hcmp, ↓reduceIte, max_eq_right (le_of_not_ge hcmp)]
        have hgeR : ¬ (R.maxIdx < (lo' + hi') / 2) := by omega
        simp only [hgeR, ↓reduceIte, hR3]
    · intro i hlo hhi
      dsimp only [SegTree.eval, SegTree.maxVal]
      rw [hMv]
      split_ifs with hlti
      · have := hL4 i hlo hlti
        linarith [le_max_left L.maxVal R.maxVal]
      · have := hR4 i (by omega) hhi
        linarith [le_max_right L.maxVal R.maxVal]

/-- Builds the all-zero skeleton segment tree over `[lo, hi)` in `O(hi - lo)` ticks. -/
private def buildSegTreeM (lo hi : ℕ) : TimeM ℕ SegTree :=
  if h : lo + 1 < hi then
    do
      let mid := (lo + hi) / 2
      let L ← buildSegTreeM lo mid
      let R ← buildSegTreeM mid hi
      tick1
      pure (.node lo hi 0 0 L.minIdx 0 L.maxIdx L R)
  else
    do
      tick1
      pure (.leaf lo 0)
termination_by hi - lo
decreasing_by all_goals omega

private lemma buildSegTreeM_spec (lo hi : ℕ) (hlt : lo < hi) :
    let t := (buildSegTreeM lo hi).ret
    t.Valid lo hi ∧ (∀ i, t.eval i = 0) ∧
      t.height ≤ Nat.clog 2 (hi - lo) ∧ (buildSegTreeM lo hi).time ≤ 2 * (hi - lo) - 1 := by
  fun_induction buildSegTreeM lo hi with
  | case1 lo hi h mid ihL ihR =>
    dsimp only
    simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_pure, time_tick1, add_zero]
    have hmid1 : lo < mid := by omega
    have hmid2 : mid < hi := by omega
    obtain ⟨hvL, heL, hhL, htL⟩ := ihL hmid1
    obtain ⟨hvR, heR, hhR, htR⟩ := ihR hmid2
    set L := (buildSegTreeM lo mid).ret
    set R := (buildSegTreeM mid hi).ret
    have hLmin : L.minVal = 0 := by
      have ⟨_, _, h3, _⟩ := L.valid_min_spec hvL; rw [← h3, heL]
    have hRmin : R.minVal = 0 := by
      have ⟨_, _, h3, _⟩ := R.valid_min_spec hvR; rw [← h3, heR]
    have hLmax : L.maxVal = 0 := by
      have ⟨_, _, h3, _⟩ := L.valid_max_spec hvL; rw [← h3, heL]
    have hRmax : R.maxVal = 0 := by
      have ⟨_, _, h3, _⟩ := R.valid_max_spec hvR; rw [← h3, heR]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨rfl, rfl, h, hvL, hvR, ?_, ?_, ?_, ?_⟩
      · simp [hLmin, hRmin]
      · simp [hLmin, hRmin]
      · simp [hLmax, hRmax]
      · simp [hLmax, hRmax]
    · intro i; dsimp only [SegTree.eval]; rw [heL i, heR i]; split_ifs <;> rfl
    · simp only [SegTree.height]
      have hd : 1 < hi - lo := by omega
      rw [Nat.clog_of_one_lt (by omega : 1 < 2) hd]
      have hdiv : (hi - lo + 2 - 1) / 2 = (hi - lo + 1) / 2 := by omega
      rw [hdiv]
      have h1 : mid - lo ≤ (hi - lo + 1) / 2 := by omega
      have h2 : hi - mid ≤ (hi - lo + 1) / 2 := by omega
      have hc1 : Nat.clog 2 (mid - lo) ≤ Nat.clog 2 ((hi - lo + 1) / 2) :=
        Nat.clog_mono_right 2 h1
      have hc2 : Nat.clog 2 (hi - mid) ≤ Nat.clog 2 ((hi - lo + 1) / 2) :=
        Nat.clog_mono_right 2 h2
      omega
    · omega
  | case2 lo hi h =>
    dsimp only
    simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_pure, time_tick1, add_zero]
    refine ⟨⟨by omega, rfl⟩, fun _ ↦ rfl, by simp [SegTree.height], by omega⟩

/-- Range-adds `δ` to all leaves in `[ql, qr)` in `O(t.height)` ticks. -/
private def segUpdateM (ql qr : ℕ) (δ : ℤ) : SegTree → TimeM ℕ SegTree
  | .leaf idx c => do
    tick1
    if ql ≤ idx ∧ idx + 1 ≤ qr then pure (.leaf idx (c + δ)) else pure (.leaf idx c)
  | .node lo hi c mv mi Mv Mi L R => do
    tick1
    if qr ≤ lo ∨ hi ≤ ql then
      pure (.node lo hi c mv mi Mv Mi L R)
    else if ql ≤ lo ∧ hi ≤ qr then
      pure (.node lo hi (c + δ) (mv + δ) mi (Mv + δ) Mi L R)
    else
      let L' ← segUpdateM ql qr δ L
      let R' ← segUpdateM ql qr δ R
      let mv' := c + min L'.minVal R'.minVal
      let mi' := if L'.minVal ≤ R'.minVal then L'.minIdx else R'.minIdx
      let Mv' := c + max L'.maxVal R'.maxVal
      let Mi' := if R'.maxVal ≤ L'.maxVal then L'.maxIdx else R'.maxIdx
      pure (.node lo hi c mv' mi' Mv' Mi' L' R')

private lemma segUpdateM_spec (ql qr : ℕ) (δ : ℤ) {lo hi : ℕ} {t : SegTree}
    (hv : t.Valid lo hi) :
    let t' := (segUpdateM ql qr δ t).ret
    t'.Valid lo hi ∧ t'.height = t.height ∧
      ∀ i, lo ≤ i → i < hi → t'.eval i = t.eval i + if ql ≤ i ∧ i < qr then δ else 0 := by
  induction t generalizing lo hi with
  | leaf idx c =>
    rcases hv with ⟨h1, hidx⟩
    subst hidx
    simp only [segUpdateM, TimeM.ret_bind]
    split_ifs with h
    · simp only [TimeM.ret_pure]
      refine ⟨⟨h1, rfl⟩, rfl, fun i hlo hhi ↦ ?_⟩
      have hi_eq : i = idx := by omega
      subst hi_eq
      have hcond : ql ≤ i ∧ i < qr := by omega
      simp [SegTree.eval, hcond]
    · simp only [TimeM.ret_pure]
      refine ⟨⟨h1, rfl⟩, trivial, fun i hlo hhi ↦ ?_⟩
      have hi_eq : i = idx := by omega
      subst hi_eq
      have hcond : ¬ (ql ≤ i ∧ i < qr) := by omega
      simp [SegTree.eval, hcond]
  | node lo' hi' c mv mi Mv Mi L R ihL ihR =>
    rcases hv with ⟨hlo_eq, hhi_eq, hlt, hvL, hvR, hmv, hmi, hMv, hMi⟩
    subst hlo_eq; subst hhi_eq
    simp only [segUpdateM, TimeM.ret_bind]
    split_ifs with hdisj hcov
    · simp only [TimeM.ret_pure]
      refine ⟨⟨rfl, rfl, hlt, hvL, hvR, hmv, hmi, hMv, hMi⟩, trivial, fun i hlo hhi ↦ ?_⟩
      have hnot : ¬ (ql ≤ i ∧ i < qr) := by omega
      simp [hnot]
    · simp only [TimeM.ret_pure]
      refine ⟨?_, rfl, fun i hlo hhi ↦ ?_⟩
      · refine ⟨rfl, rfl, hlt, hvL, hvR, ?_, hmi, ?_, hMi⟩ <;> omega
      · have hin : ql ≤ i ∧ i < qr := by omega
        simp only [SegTree.eval, hin, and_self, ↓reduceIte]
        ring
    · simp only [TimeM.ret_bind, TimeM.ret_pure]
      obtain ⟨hvL', hhL', heL'⟩ := ihL hvL
      obtain ⟨hvR', hhR', heR'⟩ := ihR hvR
      refine ⟨⟨rfl, rfl, hlt, hvL', hvR', rfl, rfl, rfl, rfl⟩, ?_, fun i hlo hhi ↦ ?_⟩
      · simp [SegTree.height, hhL', hhR']
      · dsimp only [SegTree.eval]
        by_cases hlti : i < (lo' + hi') / 2
        · simp only [hlti, ↓reduceIte, heL' i hlo hlti]; ring
        · simp only [hlti, ↓reduceIte, heR' i (by omega) hhi]; ring

private lemma time_segUpdateM_disjoint (ql qr : ℕ) (δ : ℤ) {lo hi : ℕ} {t : SegTree}
    (hv : t.Valid lo hi) (hdisj : qr ≤ lo ∨ hi ≤ ql) :
    (segUpdateM ql qr δ t).time = 1 := by
  cases t with
  | leaf idx c =>
    simp only [segUpdateM, TimeM.time_bind, time_tick1]
    split_ifs <;> simp
  | node lo' hi' c mv mi Mv Mi L R =>
    rcases hv with ⟨hlo_eq, hhi_eq, _⟩
    subst hlo_eq; subst hhi_eq
    simp only [segUpdateM, TimeM.time_bind, time_tick1, hdisj, ↓reduceIte,
      TimeM.time_pure, add_zero]

private lemma time_segUpdateM_cover (ql qr : ℕ) (δ : ℤ) {lo hi : ℕ} {t : SegTree}
    (hv : t.Valid lo hi) (hcov : ql ≤ lo ∧ hi ≤ qr) :
    (segUpdateM ql qr δ t).time = 1 := by
  cases t with
  | leaf idx c =>
    simp only [segUpdateM, TimeM.time_bind, time_tick1]
    split_ifs <;> simp
  | node lo' hi' c mv mi Mv Mi L R =>
    rcases hv with ⟨hlo_eq, hhi_eq, _⟩
    subst hlo_eq; subst hhi_eq
    simp only [segUpdateM, TimeM.time_bind, time_tick1]
    split_ifs <;> simp_all

private lemma time_segUpdateM_one_sided (ql qr : ℕ) (δ : ℤ) {lo hi : ℕ} {t : SegTree}
    (hv : t.Valid lo hi) (hside : ql ≤ lo ∨ hi ≤ qr) :
    (segUpdateM ql qr δ t).time ≤ 2 * t.height + 1 := by
  induction t generalizing lo hi with
  | leaf idx c =>
    simp only [segUpdateM, TimeM.time_bind, time_tick1, SegTree.height]
    split_ifs <;> simp
  | node lo' hi' c mv mi Mv Mi L R ihL ihR =>
    rcases hv with ⟨hlo_eq, hhi_eq, hlt, hvL, hvR, _⟩
    subst hlo_eq; subst hhi_eq
    set mid := (lo' + hi') / 2
    simp only [segUpdateM, TimeM.time_bind, time_tick1, SegTree.height]
    split_ifs with hdisj hcov
    · simp only [TimeM.time_pure]; omega
    · simp only [TimeM.time_pure]; omega
    · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
      rcases hside with hL | hR
      · by_cases hmid : qr ≤ mid
        · have htR := time_segUpdateM_disjoint ql qr δ hvR (Or.inl hmid)
          have htL := ihL hvL (Or.inl hL)
          omega
        · have htL := time_segUpdateM_cover ql qr δ hvL ⟨hL, by omega⟩
          have htR := ihR hvR (Or.inl (by omega))
          omega
      · by_cases hmid : mid ≤ ql
        · have htL := time_segUpdateM_disjoint ql qr δ hvL (Or.inr hmid)
          have htR := ihR hvR (Or.inr hR)
          omega
        · have htR := time_segUpdateM_cover ql qr δ hvR ⟨by omega, hR⟩
          have htL := ihL hvL (Or.inr (by omega))
          omega

private lemma time_segUpdateM_le (ql qr : ℕ) (δ : ℤ) {lo hi : ℕ} {t : SegTree}
    (hv : t.Valid lo hi) :
    (segUpdateM ql qr δ t).time ≤ 4 * t.height + 1 := by
  induction t generalizing lo hi with
  | leaf idx c =>
    simp only [segUpdateM, TimeM.time_bind, time_tick1, SegTree.height]
    split_ifs <;> simp
  | node lo' hi' c mv mi Mv Mi L R ihL ihR =>
    rcases hv with ⟨hlo_eq, hhi_eq, hlt, hvL, hvR, _⟩
    subst hlo_eq; subst hhi_eq
    set mid := (lo' + hi') / 2
    by_cases hside : ql ≤ lo' ∨ hi' ≤ qr
    · have hv_node : (SegTree.node lo' hi' c (c + min L.minVal R.minVal)
          (if L.minVal ≤ R.minVal then L.minIdx else R.minIdx)
          (c + max L.maxVal R.maxVal)
          (if R.maxVal ≤ L.maxVal then L.maxIdx else R.maxIdx) L R).Valid lo' hi' :=
        ⟨rfl, rfl, hlt, hvL, hvR, rfl, rfl, rfl, rfl⟩
      have h1 := time_segUpdateM_one_sided ql qr δ hv_node hside
      simp only [segUpdateM, TimeM.time_bind, time_tick1, SegTree.height] at h1 ⊢
      split_ifs at h1 ⊢ <;>
        simp only [TimeM.time_bind, TimeM.time_pure, add_zero] at h1 ⊢ <;> omega
    · simp only [segUpdateM, TimeM.time_bind, time_tick1, SegTree.height]
      split_ifs with hdisj hcov
      · simp only [TimeM.time_pure]; omega
      · simp only [TimeM.time_pure]; omega
      · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
        by_cases h1 : qr ≤ mid
        · have htR := time_segUpdateM_disjoint ql qr δ hvR (Or.inl h1)
          have htL := ihL hvL
          omega
        · by_cases h2 : mid ≤ ql
          · have htL := time_segUpdateM_disjoint ql qr δ hvL (Or.inr h2)
            have htR := ihR hvR
            omega
          · have htL := time_segUpdateM_one_sided ql qr δ hvL (Or.inr (by omega))
            have htR := time_segUpdateM_one_sided ql qr δ hvR (Or.inl (by omega))
            omega

/-! ### Bucketed Event Construction and 2D Sweep -/

/-- Net weight of a list of vertical segment events `(δ, yl, yr)` at elementary `y`-cell `iy`. -/
private def listEval : List (ℤ × ℕ × ℕ) → ℕ → ℤ
  | [], _ => 0
  | (δ, a, b) :: rest, iy => (if a ≤ iy ∧ iy < b then δ else 0) + listEval rest iy

/-- Cumulative weight of all events in `buckets[0..ix]` at elementary `y`-cell `iy`. -/
private def bucketPrefixEval (buckets : Array (List (ℤ × ℕ × ℕ))) (ix iy : ℕ) : ℤ :=
  (List.range (ix + 1)).foldl (fun acc j ↦ acc + listEval (buckets.getD j []) iy) 0

private lemma bucketPrefixEval_zero (buckets : Array (List (ℤ × ℕ × ℕ))) (iy : ℕ) :
    bucketPrefixEval buckets 0 iy = listEval (buckets.getD 0 []) iy := by
  simp [bucketPrefixEval]

private lemma bucketPrefixEval_succ (buckets : Array (List (ℤ × ℕ × ℕ))) (ix iy : ℕ) :
    bucketPrefixEval buckets (ix + 1) iy =
      bucketPrefixEval buckets ix iy + listEval (buckets.getD (ix + 1) []) iy := by
  simp [bucketPrefixEval, List.range_succ, List.foldl_append]

private lemma bucketPrefixEval_replicate_nil (n ix iy : ℕ) :
    bucketPrefixEval (Array.replicate n []) ix iy = 0 := by
  induction ix with
  | zero =>
    simp only [bucketPrefixEval_zero, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split_ifs <;> rfl
  | succ ix ih =>
    rw [bucketPrefixEval_succ, ih, zero_add]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split_ifs <;> rfl

private lemma bucketPrefixEval_push (buckets : Array (List (ℤ × ℕ × ℕ)))
    {idx : ℕ} (hidx : idx < buckets.size) (e : ℤ × ℕ × ℕ) (ix iy : ℕ) :
    bucketPrefixEval (buckets.setIfInBounds idx (e :: buckets[idx])) ix iy =
      bucketPrefixEval buckets ix iy +
        if idx ≤ ix ∧ e.2.1 ≤ iy ∧ iy < e.2.2 then e.1 else 0 := by
  induction ix with
  | zero =>
    simp only [bucketPrefixEval_zero, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    by_cases h0 : idx = 0
    · subst h0
      simp only [hidx, ↓reduceIte, Array.getElem?_eq_getElem hidx, Option.getD_some,
        Nat.zero_le, true_and]
      rcases e with ⟨δ, a, b⟩
      simp only [listEval]
      ring
    · have hnot : ¬ idx ≤ 0 := by omega
      simp [h0, hnot]
  | succ ix ih =>
    rw [bucketPrefixEval_succ, bucketPrefixEval_succ, ih]
    have hget : listEval ((buckets.setIfInBounds idx (e :: buckets[idx])).getD (ix + 1) []) iy =
        listEval (buckets.getD (ix + 1) []) iy +
          if idx = ix + 1 ∧ e.2.1 ≤ iy ∧ iy < e.2.2 then e.1 else 0 := by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
      by_cases heq : idx = ix + 1
      · subst heq
        simp only [hidx, ↓reduceIte, Array.getElem?_eq_getElem hidx, Option.getD_some, true_and]
        rcases e with ⟨δ, a, b⟩
        simp only [listEval]
        ring
      · simp [heq]
    rw [hget]
    by_cases h1 : idx ≤ ix <;> by_cases h2 : idx = ix + 1 <;>
      by_cases h3 : idx ≤ ix + 1 <;> by_cases h4 : e.2.1 ≤ iy ∧ iy < e.2.2 <;>
      simp [h1, h2, h3, h4] <;> omega

/-- Total number of events in `buckets[0..k-1]`. -/
private def bucketLenSum (buckets : Array (List (ℤ × ℕ × ℕ))) (k : ℕ) : ℕ :=
  (List.range k).foldl (fun acc j ↦ acc + (buckets.getD j []).length) 0

private lemma bucketLenSum_zero (buckets : Array (List (ℤ × ℕ × ℕ))) :
    bucketLenSum buckets 0 = 0 := rfl

private lemma bucketLenSum_succ (buckets : Array (List (ℤ × ℕ × ℕ))) (k : ℕ) :
    bucketLenSum buckets (k + 1) = bucketLenSum buckets k + (buckets.getD k []).length := by
  simp [bucketLenSum, List.range_succ, List.foldl_append]

private lemma bucketLenSum_mono (buckets : Array (List (ℤ × ℕ × ℕ))) {a b : ℕ} (h : a ≤ b) :
    bucketLenSum buckets a ≤ bucketLenSum buckets b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · rw [bucketLenSum_succ]
      exact le_trans (ih (by omega)) (Nat.le_add_right _ _)

private lemma bucketLenSum_replicate_nil (n k : ℕ) :
    bucketLenSum (Array.replicate n []) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bucketLenSum_succ, ih, zero_add]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split_ifs <;> rfl

private lemma bucketLenSum_push_le (buckets : Array (List (ℤ × ℕ × ℕ)))
    {idx : ℕ} (hidx : idx < buckets.size) (e : ℤ × ℕ × ℕ) (k : ℕ) :
    bucketLenSum (buckets.setIfInBounds idx (e :: buckets[idx])) k ≤
      bucketLenSum buckets k + 1 := by
  suffices h : bucketLenSum (buckets.setIfInBounds idx (e :: buckets[idx])) k =
      bucketLenSum buckets k + if idx < k then 1 else 0 by
    rw [h]; split_ifs <;> omega
  induction k with
  | zero => simp [bucketLenSum_zero]
  | succ k ih =>
    rw [bucketLenSum_succ, bucketLenSum_succ, ih]
    have hget : ((buckets.setIfInBounds idx (e :: buckets[idx])).getD k []).length =
        (buckets.getD k []).length + if idx = k then 1 else 0 := by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
      by_cases heq : idx = k
      · subst heq; simp [hidx]
      · simp [heq]
    rw [hget]
    by_cases h1 : idx < k <;> by_cases h2 : idx = k <;> by_cases h3 : idx < k + 1 <;>
      simp [h1, h2, h3] <;> omega

/-- Buckets all rectangle enter (`+1`) and leave (`-1`) vertical-segment events by `x`-cell in
`O(m log m)` ticks. -/
private noncomputable def bucketRectsM (xs ys : Array ℝ) :
    List AxisRect → Array (List (ℤ × ℕ × ℕ)) → TimeM ℕ (Array (List (ℤ × ℕ × ℕ)))
  | [], buckets => pure buckets
  | R :: rest, buckets => do
    let lrx ← intervalCellRangeM xs R.xInt
    let lry ← intervalCellRangeM ys R.yInt
    if h : lrx.1 ≤ lrx.2 ∧ lrx.2 + 1 < buckets.size ∧ lry.1 ≤ lry.2 then
      tick1
      let b1 := buckets.setIfInBounds lrx.1 ((1, lry.1, lry.2 + 1) :: buckets[lrx.1]'(by omega))
      tick1
      let b2 := b1.setIfInBounds (lrx.2 + 1)
        ((-1, lry.1, lry.2 + 1) :: b1[lrx.2 + 1]'(by simp [b1]; omega))
      bucketRectsM xs ys rest b2
    else
      bucketRectsM xs ys rest buckets

private lemma size_bucketRectsM (xs ys : Array ℝ) (rects : List AxisRect)
    (buckets : Array (List (ℤ × ℕ × ℕ))) :
    (bucketRectsM xs ys rects buckets).ret.size = buckets.size := by
  induction rects generalizing buckets with
  | nil => simp [bucketRectsM]
  | cons R rest ih =>
    simp only [bucketRectsM, TimeM.ret_bind]
    split_ifs
    · simp only [TimeM.ret_bind]; rw [ih]; simp
    · exact ih buckets

private lemma time_bucketRectsM_le (xs ys : Array ℝ) (rects : List AxisRect)
    (buckets : Array (List (ℤ × ℕ × ℕ))) :
    (bucketRectsM xs ys rects buckets).time ≤
      rects.length * (2 * Nat.log 2 xs.size + 2 * Nat.log 2 ys.size + 12) := by
  induction rects generalizing buckets with
  | nil => simp [bucketRectsM]
  | cons R rest ih =>
    simp only [bucketRectsM, TimeM.time_bind, List.length_cons]
    have hx := intervalCellRangeM_time_le xs R.xInt
    have hy := intervalCellRangeM_time_le ys R.yInt
    split_ifs with h
    · simp only [TimeM.time_bind, time_tick1]
      set lrx := (intervalCellRangeM xs R.xInt).ret
      set lry := (intervalCellRangeM ys R.yInt).ret
      let b1 := buckets.setIfInBounds lrx.1 ((1, lry.1, lry.2 + 1) :: buckets[lrx.1]'(by omega))
      let b2 := b1.setIfInBounds (lrx.2 + 1)
        ((-1, lry.1, lry.2 + 1) :: b1[lrx.2 + 1]'(by simp [b1]; omega))
      have hrest := ih b2
      nlinarith
    · have hrest := ih buckets
      nlinarith

private lemma bucketLenSum_bucketRectsM_le (xs ys : Array ℝ) (rects : List AxisRect)
    (buckets : Array (List (ℤ × ℕ × ℕ))) (k : ℕ) :
    bucketLenSum (bucketRectsM xs ys rects buckets).ret k ≤
      bucketLenSum buckets k + 2 * rects.length := by
  induction rects generalizing buckets with
  | nil => simp [bucketRectsM]
  | cons R rest ih =>
    simp only [bucketRectsM, TimeM.ret_bind, List.length_cons]
    set lrx := (intervalCellRangeM xs R.xInt).ret
    set lry := (intervalCellRangeM ys R.yInt).ret
    split_ifs with h
    · simp only [TimeM.ret_bind]
      set b1 := buckets.setIfInBounds lrx.1 ((1, lry.1, lry.2 + 1) :: buckets[lrx.1]'(by omega))
      set b2 := b1.setIfInBounds (lrx.2 + 1)
        ((-1, lry.1, lry.2 + 1) :: b1[lrx.2 + 1]'(by simp [b1]; omega))
      have h1 : bucketLenSum b1 k ≤ bucketLenSum buckets k + 1 :=
        bucketLenSum_push_le buckets (idx := lrx.1) (by omega) (1, lry.1, lry.2 + 1) k
      have h2 : bucketLenSum b2 k ≤ bucketLenSum b1 k + 1 :=
        bucketLenSum_push_le b1 (idx := lrx.2 + 1) (by simp [b1]; omega)
          (-1, lry.1, lry.2 + 1) k
      have h3 := ih b2
      omega
    · have h3 := ih buckets
      omega

private lemma bucketPrefixEval_bucketRectsM {xs ys : Array ℝ}
    (hxs : StrictSortedArr xs) (hys : StrictSortedArr ys) (rects : List AxisRect)
    (hloX : ∀ R ∈ rects, ∀ a, R.xInt.lo = .openGt a ∨ R.xInt.lo = .closedGe a → a ∈ xs.toList)
    (hhiX : ∀ R ∈ rects, ∀ b, R.xInt.hi = .openLt b ∨ R.xInt.hi = .closedLe b → b ∈ xs.toList)
    (hloY : ∀ R ∈ rects, ∀ a, R.yInt.lo = .openGt a ∨ R.yInt.lo = .closedGe a → a ∈ ys.toList)
    (hhiY : ∀ R ∈ rects, ∀ b, R.yInt.hi = .openLt b ∨ R.yInt.hi = .closedLe b → b ∈ ys.toList)
    (buckets : Array (List (ℤ × ℕ × ℕ))) (hsz : 2 * xs.size + 2 ≤ buckets.size)
    {ix iy : ℕ} (hix : ix ≤ 2 * xs.size) (hiy : iy ≤ 2 * ys.size) :
    bucketPrefixEval (bucketRectsM xs ys rects buckets).ret ix iy =
      bucketPrefixEval buckets ix iy + (rectPly rects (cellRep xs ix, cellRep ys iy) : ℤ) := by
  induction rects generalizing buckets with
  | nil => simp [bucketRectsM]
  | cons R rest ih =>
    have hRx_lo := hloX R (by simp)
    have hRx_hi := hhiX R (by simp)
    have hRy_lo := hloY R (by simp)
    have hRy_hi := hhiY R (by simp)
    have hspecX := intervalCellRangeM_spec hxs R.xInt hRx_lo hRx_hi ix hix
    have hspecY := intervalCellRangeM_spec hys R.yInt hRy_lo hRy_hi iy hiy
    have hrX_le := intervalCellRangeM_snd_le hxs R.xInt hRx_hi
    simp only [bucketRectsM, TimeM.ret_bind]
    set lrx := (intervalCellRangeM xs R.xInt).ret
    set lry := (intervalCellRangeM ys R.yInt).ret
    have hrest_loX := fun R' hR' ↦ hloX R' (List.mem_cons_of_mem R hR')
    have hrest_hiX := fun R' hR' ↦ hhiX R' (List.mem_cons_of_mem R hR')
    have hrest_loY := fun R' hR' ↦ hloY R' (List.mem_cons_of_mem R hR')
    have hrest_hiY := fun R' hR' ↦ hhiY R' (List.mem_cons_of_mem R hR')
    by_cases h : lrx.1 ≤ lrx.2 ∧ lrx.2 + 1 < buckets.size ∧ lry.1 ≤ lry.2
    · simp only [h, and_self, ↓reduceDIte, TimeM.ret_bind]
      set b1 := buckets.setIfInBounds lrx.1 ((1, lry.1, lry.2 + 1) :: buckets[lrx.1]'(by omega))
      set b2 := b1.setIfInBounds (lrx.2 + 1)
        ((-1, lry.1, lry.2 + 1) :: b1[lrx.2 + 1]'(by simp [b1]; omega))
      have hsz2 : 2 * xs.size + 2 ≤ b2.size := by simp [b2, b1]; omega
      rw [ih hrest_loX hrest_hiX hrest_loY hrest_hiY b2 hsz2]
      have hstep2 := bucketPrefixEval_push b1 (idx := lrx.2 + 1) (by simp [b1]; omega)
        (-1, lry.1, lry.2 + 1) ix iy
      have hstep1 := bucketPrefixEval_push buckets (idx := lrx.1) (by omega)
        (1, lry.1, lry.2 + 1) ix iy
      rw [show b2 = b1.setIfInBounds (lrx.2 + 1)
          ((-1, lry.1, lry.2 + 1) :: b1[lrx.2 + 1]'(by simp [b1]; omega)) from rfl,
        hstep2,
        show b1 = buckets.setIfInBounds lrx.1
          ((1, lry.1, lry.2 + 1) :: buckets[lrx.1]'(by omega)) from rfl,
        hstep1]
      rw [rectPly_cons, Nat.cast_add]
      have hmem_iff : R.mem (cellRep xs ix, cellRep ys iy) ↔
          (lrx.1 ≤ ix ∧ ix ≤ lrx.2) ∧ (lry.1 ≤ iy ∧ iy ≤ lry.2) := by
        simp only [AxisRect.mem, hspecX, hspecY]
      by_cases h1 : lrx.1 ≤ ix <;> by_cases h2 : ix ≤ lrx.2 <;>
        by_cases h3 : lry.1 ≤ iy <;> by_cases h4 : iy ≤ lry.2 <;>
        simp [hmem_iff, h1, h2, h3, h4, show iy < lry.2 + 1 ↔ iy ≤ lry.2 by omega] <;> omega
    · simp only [h, ↓reduceDIte]
      rw [ih hrest_loX hrest_hiX hrest_loY hrest_hiY buckets hsz]
      have hnot : ¬ R.mem (cellRep xs ix, cellRep ys iy) := by
        intro hm
        have hx' := hspecX.mp hm.1
        have hy' := hspecY.mp hm.2
        exact h ⟨by omega, by omega, by omega⟩
      rw [rectPly_cons]
      simp [hnot]

/-- Applies all events in one `x`-bucket to the segment tree. -/
private def applyBucketM : List (ℤ × ℕ × ℕ) → SegTree → TimeM ℕ SegTree
  | [], t => pure t
  | (δ, a, b) :: rest, t => do
    let t' ← segUpdateM a b δ t
    applyBucketM rest t'

private lemma applyBucketM_spec (evs : List (ℤ × ℕ × ℕ)) {ny : ℕ} {t : SegTree}
    (hv : t.Valid 0 ny) :
    let t' := (applyBucketM evs t).ret
    t'.Valid 0 ny ∧ t'.height = t.height ∧
      (∀ iy, iy < ny → t'.eval iy = t.eval iy + listEval evs iy) ∧
      (applyBucketM evs t).time ≤ evs.length * (4 * t.height + 1) := by
  induction evs generalizing t with
  | nil => simp [applyBucketM, listEval, hv]
  | cons e rest ih =>
    rcases e with ⟨δ, a, b⟩
    simp only [applyBucketM, TimeM.ret_bind, TimeM.time_bind, List.length_cons, listEval]
    obtain ⟨hv1, hh1, he1⟩ := segUpdateM_spec a b δ hv
    have ht1 := time_segUpdateM_le a b δ hv
    obtain ⟨hv2, hh2, he2, ht2⟩ := ih hv1
    refine ⟨hv2, by rw [hh2, hh1], fun iy hiy ↦ ?_, ?_⟩
    · rw [he2 iy hiy, he1 iy (Nat.zero_le iy) hiy]; ring
    · rw [hh1] at ht2
      nlinarith

/-- Sweeps `x`-cells `ix .. limitX` updating the segment tree and tracking global min/max ply. -/
private def sweepX2DM (buckets : Array (List (ℤ × ℕ × ℕ))) (limitX : ℕ) (ix : ℕ)
    (t : SegTree) (minX minY : ℕ) (minV : ℤ) (maxX maxY : ℕ) (maxV : ℤ) :
    TimeM ℕ (ℕ × ℕ × ℤ × ℕ × ℕ × ℤ) :=
  if h : ix ≤ limitX then
    do
      let t' ← applyBucketM (buckets.getD ix []) t
      tick1
      let minX' := if t'.minVal < minV then ix else minX
      let minY' := if t'.minVal < minV then t'.minIdx else minY
      let minV' := if t'.minVal < minV then t'.minVal else minV
      let maxX' := if maxV < t'.maxVal then ix else maxX
      let maxY' := if maxV < t'.maxVal then t'.maxIdx else maxY
      let maxV' := if maxV < t'.maxVal then t'.maxVal else maxV
      sweepX2DM buckets limitX (ix + 1) t' minX' minY' minV' maxX' maxY' maxV'
  else
    pure (minX, minY, minV, maxX, maxY, maxV)
termination_by limitX + 1 - ix
decreasing_by omega

private lemma sweepX2DM_spec (buckets : Array (List (ℤ × ℕ × ℕ))) (limitX ny : ℕ) (ix : ℕ)
    (t : SegTree) (minX minY : ℕ) (minV : ℤ) (maxX maxY : ℕ) (maxV : ℤ)
    (hix : 1 ≤ ix) (hix_le : ix ≤ limitX + 1) (hv : t.Valid 0 ny)
    (heval : ∀ iy, iy < ny → t.eval iy = bucketPrefixEval buckets (ix - 1) iy)
    (hminX : minX < ix) (hminY : minY < ny) (hminV : minV = bucketPrefixEval buckets minX minY)
    (hmaxX : maxX < ix) (hmaxY : maxY < ny) (hmaxV : maxV = bucketPrefixEval buckets maxX maxY)
    (hmin_all : ∀ j < ix, ∀ iy < ny, minV ≤ bucketPrefixEval buckets j iy)
    (hmax_all : ∀ j < ix, ∀ iy < ny, bucketPrefixEval buckets j iy ≤ maxV) :
    let res := (sweepX2DM buckets limitX ix t minX minY minV maxX maxY maxV).ret
    res.1 ≤ limitX ∧ res.2.1 < ny ∧ res.2.2.1 = bucketPrefixEval buckets res.1 res.2.1 ∧
    res.2.2.2.1 ≤ limitX ∧ res.2.2.2.2.1 < ny ∧
      res.2.2.2.2.2 = bucketPrefixEval buckets res.2.2.2.1 res.2.2.2.2.1 ∧
    (∀ j ≤ limitX, ∀ iy < ny, res.2.2.1 ≤ bucketPrefixEval buckets j iy) ∧
    (∀ j ≤ limitX, ∀ iy < ny, bucketPrefixEval buckets j iy ≤ res.2.2.2.2.2) ∧
    (sweepX2DM buckets limitX ix t minX minY minV maxX maxY maxV).time ≤
      (limitX + 1 - ix) +
      (bucketLenSum buckets (limitX + 1) - bucketLenSum buckets ix) * (4 * t.height + 1) := by
  fun_induction sweepX2DM buckets limitX ix t minX minY minV maxX maxY maxV with
  | case1 ix t minX minY minV maxX maxY maxV h ih =>
    dsimp only
    simp only [TimeM.ret_bind, TimeM.time_bind, time_tick1]
    obtain ⟨hv', hh', he', ht'⟩ := applyBucketM_spec (buckets.getD ix []) hv
    set t' := (applyBucketM (buckets.getD ix []) t).ret
    have heval' : ∀ iy, iy < ny → t'.eval iy = bucketPrefixEval buckets ix iy := by
      intro iy hiy
      rw [he' iy hiy, heval iy hiy]
      have hsub : ix = (ix - 1) + 1 := by omega
      conv_rhs => rw [hsub, bucketPrefixEval_succ]
      simp [← hsub]
    obtain ⟨_, hminIdx_lt, hmin_eq, hmin_le⟩ := t'.valid_min_spec hv'
    obtain ⟨_, hmaxIdx_lt, hmax_eq, hmax_le⟩ := t'.valid_max_spec hv'
    have hmin_at : t'.minVal = bucketPrefixEval buckets ix t'.minIdx := by
      rw [← hmin_eq, heval' t'.minIdx hminIdx_lt]
    have hmax_at : t'.maxVal = bucketPrefixEval buckets ix t'.maxIdx := by
      rw [← hmax_eq, heval' t'.maxIdx hmaxIdx_lt]
    have hrec := ih t' (by omega) (by omega) hv'
      (fun iy hiy ↦ by simpa using heval' iy hiy)
      (by split_ifs <;> omega) (by split_ifs <;> omega)
      (by split_ifs <;> assumption)
      (by split_ifs <;> omega) (by split_ifs <;> omega)
      (by split_ifs <;> assumption)
      (fun j hj iy hiy ↦ by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
        · rw [← heval' iy hiy]
          have h1 := hmin_le iy (Nat.zero_le iy) hiy
          split_ifs <;> linarith
        · have h1 := hmin_all j hlt iy hiy
          split_ifs <;> linarith)
      (fun j hj iy hiy ↦ by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
        · rw [← heval' iy hiy]
          have h1 := hmax_le iy (Nat.zero_le iy) hiy
          split_ifs <;> linarith
        · have h1 := hmax_all j hlt iy hiy
          split_ifs <;> linarith)
    refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1,
      hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1, ?_⟩
    have ht_rec : (sweepX2DM buckets limitX (ix + 1) t'
          (if t'.minVal < minV then ix else minX)
          (if t'.minVal < minV then t'.minIdx else minY)
          (if t'.minVal < minV then t'.minVal else minV)
          (if maxV < t'.maxVal then ix else maxX)
          (if maxV < t'.maxVal then t'.maxIdx else maxY)
          (if maxV < t'.maxVal then t'.maxVal else maxV)).time ≤
        (limitX + 1 - (ix + 1)) +
        (bucketLenSum buckets (limitX + 1) - bucketLenSum buckets (ix + 1)) *
          (4 * t'.height + 1) := by
      simpa only [dite_eq_ite] using hrec.2.2.2.2.2.2.2.2
    rw [hh'] at ht_rec
    have hsum_step : bucketLenSum buckets (ix + 1) =
        bucketLenSum buckets ix + (buckets.getD ix []).length := bucketLenSum_succ buckets ix
    have hsum_mono : bucketLenSum buckets (ix + 1) ≤ bucketLenSum buckets (limitX + 1) :=
      bucketLenSum_mono buckets (by omega)
    have hmul_split :
        (buckets.getD ix []).length * (4 * t.height + 1) +
        (bucketLenSum buckets (limitX + 1) - bucketLenSum buckets (ix + 1)) * (4 * t.height + 1) =
        (bucketLenSum buckets (limitX + 1) - bucketLenSum buckets ix) * (4 * t.height + 1) := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega
  | case2 ix t minX minY minV maxX maxY maxV h =>
    dsimp only
    simp only [TimeM.ret_pure, TimeM.time_pure]
    have hix_eq : ix = limitX + 1 := by omega
    refine ⟨by omega, hminY, hminV, by omega, hmaxY, hmaxV,
      fun j hj iy hiy ↦ hmin_all j (by omega) iy hiy,
      fun j hj iy hiy ↦ hmax_all j (by omega) iy hiy, by omega⟩

/-! ### Top-Level 2D Plane Sweep and Lemma 6.1 -/

/-- Result of the 2D orthogonal ply sweep: both a global minimum-ply point and a global
maximum-ply point over `ℝ²`, together with their exact ply counts. -/
structure Ply2DResult where
  /-- Point in `ℝ²` attaining the global minimum ply. -/
  minPoint : ℝ × ℝ
  /-- Minimum ply attained at `minPoint`. -/
  minPly : ℕ
  /-- Point in `ℝ²` attaining the global maximum ply. -/
  maxPoint : ℝ × ℝ
  /-- Maximum ply attained at `maxPoint`. -/
  maxPly : ℕ

/-- Exact `O(m log m)` 2D plane-sweep algorithm computing both a minimum-ply point and a
maximum-ply point for an arbitrary list of axis-aligned rectangles `rects`. -/
noncomputable def rectPly2DSweepM (rects : List AxisRect) : TimeM ℕ Ply2DResult := do
  let rawX ← extractEndpoints1DM (rects.map AxisRect.xInt)
  let sortedX ← sortByKeyM id rawX
  let dedupX ← dedupSortedM sortedX
  let xs := dedupX.toArray
  let rawY ← extractEndpoints1DM (rects.map AxisRect.yInt)
  let sortedY ← sortByKeyM id rawY
  let dedupY ← dedupSortedM sortedY
  let ys := dedupY.toArray
  let limitX := 2 * xs.size
  let ny := 2 * ys.size + 1
  TimeM.tick (limitX + 2)
  let buckets0 : Array (List (ℤ × ℕ × ℕ)) := Array.replicate (limitX + 2) []
  let buckets ← bucketRectsM xs ys rects buckets0
  let tInit ← buildSegTreeM 0 ny
  let t0 ← applyBucketM (buckets.getD 0 []) tInit
  let res ← sweepX2DM buckets limitX 1 t0 0 t0.minIdx t0.minVal 0 t0.maxIdx t0.maxVal
  pure ⟨(cellRep xs res.1, cellRep ys res.2.1), res.2.2.1.toNat,
    (cellRep xs res.2.2.2.1, cellRep ys res.2.2.2.2.1), res.2.2.2.2.2.toNat⟩

private lemma interval1D_mem_iff_cellRep {xs : Array ℝ} {I : Interval1D}
    (hlo : ∀ a, I.lo = .openGt a ∨ I.lo = .closedGe a → a ∈ xs.toList)
    (hhi : ∀ b, I.hi = .openLt b ∨ I.hi = .closedLe b → b ∈ xs.toList)
    {x : ℝ} {c : ℕ}
    (hce : ∀ j (hj : j < xs.size), (x < xs[j] ↔ cellRep xs c < xs[j]) ∧
      (x = xs[j] ↔ cellRep xs c = xs[j])) :
    I.mem x ↔ I.mem (cellRep xs c) := by
  constructor <;> rintro ⟨hl, hr⟩
  · refine ⟨?_, ?_⟩
    · cases h : I.lo with
      | negInf => trivial
      | openGt a =>
        have ha := hlo a (Or.inl h)
        rw [Array.mem_toList_iff, Array.mem_iff_getElem] at ha
        rcases ha with ⟨j, hj, rfl⟩
        have ⟨hlt, heq⟩ := hce j hj
        simp only [h, LowerBound1D.sat_openGt] at hl ⊢
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with h1 | h1
        · linarith [heq.mpr h1]
        · linarith [hlt.mpr h1]
      | closedGe a =>
        have ha := hlo a (Or.inr h)
        rw [Array.mem_toList_iff, Array.mem_iff_getElem] at ha
        rcases ha with ⟨j, hj, rfl⟩
        have ⟨hlt, _⟩ := hce j hj
        simp only [h, LowerBound1D.sat_closedGe] at hl ⊢
        exact not_lt.mp (fun h1 ↦ not_lt.mpr hl (hlt.mpr h1))
    · cases h : I.hi with
      | posInf => trivial
      | openLt b =>
        have hb := hhi b (Or.inl h)
        rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hb
        rcases hb with ⟨j, hj, rfl⟩
        have ⟨hlt, _⟩ := hce j hj
        simp only [h, UpperBound1D.sat_openLt] at hr ⊢
        exact hlt.mp hr
      | closedLe b =>
        have hb := hhi b (Or.inr h)
        rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hb
        rcases hb with ⟨j, hj, rfl⟩
        have ⟨hlt, heq⟩ := hce j hj
        simp only [h, UpperBound1D.sat_closedLe] at hr ⊢
        rcases lt_or_eq_of_le hr with h1 | h1
        · exact le_of_lt (hlt.mp h1)
        · exact le_of_eq (heq.mp h1)
  · refine ⟨?_, ?_⟩
    · cases h : I.lo with
      | negInf => trivial
      | openGt a =>
        have ha := hlo a (Or.inl h)
        rw [Array.mem_toList_iff, Array.mem_iff_getElem] at ha
        rcases ha with ⟨j, hj, rfl⟩
        have ⟨hlt, heq⟩ := hce j hj
        simp only [h, LowerBound1D.sat_openGt] at hl ⊢
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with h1 | h1
        · linarith [heq.mp h1]
        · linarith [hlt.mp h1]
      | closedGe a =>
        have ha := hlo a (Or.inr h)
        rw [Array.mem_toList_iff, Array.mem_iff_getElem] at ha
        rcases ha with ⟨j, hj, rfl⟩
        have ⟨hlt, _⟩ := hce j hj
        simp only [h, LowerBound1D.sat_closedGe] at hl ⊢
        exact not_lt.mp (fun h1 ↦ not_lt.mpr hl (hlt.mp h1))
    · cases h : I.hi with
      | posInf => trivial
      | openLt b =>
        have hb := hhi b (Or.inl h)
        rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hb
        rcases hb with ⟨j, hj, rfl⟩
        have ⟨hlt, _⟩ := hce j hj
        simp only [h, UpperBound1D.sat_openLt] at hr ⊢
        exact hlt.mpr hr
      | closedLe b =>
        have hb := hhi b (Or.inr h)
        rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hb
        rcases hb with ⟨j, hj, rfl⟩
        have ⟨hlt, heq⟩ := hce j hj
        simp only [h, UpperBound1D.sat_closedLe] at hr ⊢
        rcases lt_or_eq_of_le hr with h1 | h1
        · exact le_of_lt (hlt.mpr h1)
        · exact le_of_eq (heq.mpr h1)

/-- Exact optimality of `rectPly2DSweepM`: `minPoint` attains the global minimum 2D ply over
`ℝ²`, `maxPoint` attains the global maximum 2D ply over `ℝ²`, and both counts are exact. -/
theorem rectPly2DSweepM_spec (rects : List AxisRect) :
    (rectPly2DSweepM rects).ret.minPly = rectPly rects (rectPly2DSweepM rects).ret.minPoint ∧
    (rectPly2DSweepM rects).ret.maxPly = rectPly rects (rectPly2DSweepM rects).ret.maxPoint ∧
    (∀ p : ℝ × ℝ, rectPly rects (rectPly2DSweepM rects).ret.minPoint ≤ rectPly rects p) ∧
    (∀ p : ℝ × ℝ, rectPly rects p ≤ rectPly rects (rectPly2DSweepM rects).ret.maxPoint) := by
  simp only [rectPly2DSweepM, TimeM.ret_bind, TimeM.ret_pure]
  set rawX := (extractEndpoints1DM (rects.map AxisRect.xInt)).ret
  set sortedX := (sortByKeyM id rawX).ret
  set dedupX := (dedupSortedM sortedX).ret
  set xs := dedupX.toArray
  set rawY := (extractEndpoints1DM (rects.map AxisRect.yInt)).ret
  set sortedY := (sortByKeyM id rawY).ret
  set dedupY := (dedupSortedM sortedY).ret
  set ys := dedupY.toArray
  set limitX := 2 * xs.size
  set ny := 2 * ys.size + 1
  set buckets0 : Array (List (ℤ × ℕ × ℕ)) := Array.replicate (limitX + 2) []
  set buckets := (bucketRectsM xs ys rects buckets0).ret
  set tInit := (buildSegTreeM 0 ny).ret
  set t0 := (applyBucketM (buckets.getD 0 []) tInit).ret
  have hxs : StrictSortedArr xs :=
    strictSortedArr_toArray (dedupSortedM_pairwise_lt (sortByKeyM_sorted id rawX))
  have hys : StrictSortedArr ys :=
    strictSortedArr_toArray (dedupSortedM_pairwise_lt (sortByKeyM_sorted id rawY))
  have hmem_xs : ∀ z : ℝ, z ∈ xs.toList ↔ z ∈ rawX := fun z ↦ by
    simp only [xs, dedupX, mem_dedupSortedM_iff, sortedX]
    exact (sortByKeyM_perm id rawX).mem_iff
  have hmem_ys : ∀ z : ℝ, z ∈ ys.toList ↔ z ∈ rawY := fun z ↦ by
    simp only [ys, dedupY, mem_dedupSortedM_iff, sortedY]
    exact (sortByKeyM_perm id rawY).mem_iff
  have hloX : ∀ R ∈ rects, ∀ a, R.xInt.lo = .openGt a ∨ R.xInt.lo = .closedGe a →
      a ∈ xs.toList := fun R hR a ha ↦
    (hmem_xs a).mpr (mem_extractEndpoints1DM_of_lo (List.mem_map.mpr ⟨R, hR, rfl⟩) ha)
  have hhiX : ∀ R ∈ rects, ∀ b, R.xInt.hi = .openLt b ∨ R.xInt.hi = .closedLe b →
      b ∈ xs.toList := fun R hR b hb ↦
    (hmem_xs b).mpr (mem_extractEndpoints1DM_of_hi (List.mem_map.mpr ⟨R, hR, rfl⟩) hb)
  have hloY : ∀ R ∈ rects, ∀ a, R.yInt.lo = .openGt a ∨ R.yInt.lo = .closedGe a →
      a ∈ ys.toList := fun R hR a ha ↦
    (hmem_ys a).mpr (mem_extractEndpoints1DM_of_lo (List.mem_map.mpr ⟨R, hR, rfl⟩) ha)
  have hhiY : ∀ R ∈ rects, ∀ b, R.yInt.hi = .openLt b ∨ R.yInt.hi = .closedLe b →
      b ∈ ys.toList := fun R hR b hb ↦
    (hmem_ys b).mpr (mem_extractEndpoints1DM_of_hi (List.mem_map.mpr ⟨R, hR, rfl⟩) hb)
  have hpref : ∀ ix ≤ limitX, ∀ iy < ny,
      bucketPrefixEval buckets ix iy = (rectPly rects (cellRep xs ix, cellRep ys iy) : ℤ) := by
    intro ix hix iy hiy
    have hiy' : iy ≤ 2 * ys.size := by dsimp only [ny] at hiy; omega
    have h := bucketPrefixEval_bucketRectsM hxs hys rects hloX hhiX hloY hhiY buckets0
      (by simp [buckets0, limitX]) hix hiy'
    simpa [buckets, buckets0, bucketPrefixEval_replicate_nil] using h
  obtain ⟨hvInit, heInit, _, _⟩ := buildSegTreeM_spec 0 ny (by omega)
  obtain ⟨hv0, _, he0, _⟩ := applyBucketM_spec (buckets.getD 0 []) hvInit
  have heval0 : ∀ iy, iy < ny → t0.eval iy = bucketPrefixEval buckets 0 iy := by
    intro iy hiy
    rw [show t0 = (applyBucketM (buckets.getD 0 []) tInit).ret from rfl, he0 iy hiy, heInit iy,
      zero_add, bucketPrefixEval_zero]
  obtain ⟨_, hmin0_lt, hmin0_eq, hmin0_le⟩ := t0.valid_min_spec hv0
  obtain ⟨_, hmax0_lt, hmax0_eq, hmax0_le⟩ := t0.valid_max_spec hv0
  have hsw := sweepX2DM_spec buckets limitX ny 1 t0 0 t0.minIdx t0.minVal 0 t0.maxIdx t0.maxVal
    le_rfl (by omega) hv0 (fun iy hiy ↦ by simpa using heval0 iy hiy)
    Nat.zero_lt_one hmin0_lt (by rw [← hmin0_eq, heval0 t0.minIdx hmin0_lt])
    Nat.zero_lt_one hmax0_lt (by rw [← hmax0_eq, heval0 t0.maxIdx hmax0_lt])
    (fun j hj iy hiy ↦ by
      have hj0 : j = 0 := by omega
      subst hj0
      rw [← heval0 iy hiy]
      exact hmin0_le iy (Nat.zero_le iy) hiy)
    (fun j hj iy hiy ↦ by
      have hj0 : j = 0 := by omega
      subst hj0
      rw [← heval0 iy hiy]
      exact hmax0_le iy (Nat.zero_le iy) hiy)
  dsimp only at hsw ⊢
  set res := (sweepX2DM buckets limitX 1 t0 0 t0.minIdx t0.minVal 0 t0.maxIdx t0.maxVal).ret
  have hminV : res.2.2.1 = (rectPly rects (cellRep xs res.1, cellRep ys res.2.1) : ℤ) := by
    rw [hsw.2.2.1, hpref res.1 hsw.1 res.2.1 hsw.2.1]
  have hmaxV : res.2.2.2.2.2 =
      (rectPly rects (cellRep xs res.2.2.2.1, cellRep ys res.2.2.2.2.1) : ℤ) := by
    rw [hsw.2.2.2.2.2.1, hpref res.2.2.2.1 hsw.2.2.2.1 res.2.2.2.2.1 hsw.2.2.2.2.1]
  have hply_eq : ∀ p : ℝ × ℝ, ∃ ix ≤ limitX, ∃ iy < ny,
      rectPly rects p = rectPly rects (cellRep xs ix, cellRep ys iy) := by
    intro p
    obtain ⟨ix, hix, hcex⟩ := exists_cell_equiv xs hxs p.1
    obtain ⟨iy, hiy, hcey⟩ := exists_cell_equiv ys hys p.2
    have hiy_lt : iy < ny := by dsimp only [ny]; omega
    refine ⟨ix, hix, iy, hiy_lt, ?_⟩
    unfold rectPly
    congr 1
    apply List.filter_congr
    intro R hR
    have hsat : R.mem p ↔ R.mem (cellRep xs ix, cellRep ys iy) := by
      simp only [AxisRect.mem]
      exact and_congr
        (interval1D_mem_iff_cellRep (hloX R hR) (hhiX R hR) hcex)
        (interval1D_mem_iff_cellRep (hloY R hR) (hhiY R hR) hcey)
    by_cases h : R.mem p
    · simp [h, hsat.mp h]
    · simp [h, mt hsat.mpr h]
  refine ⟨by rw [hminV]; simp, by rw [hmaxV]; simp, ?_, ?_⟩
  · intro p
    obtain ⟨ix, hix, iy, hiy, hpeq⟩ := hply_eq p
    rw [hpeq]
    have hle := hsw.2.2.2.2.2.2.1 ix hix iy hiy
    rw [hminV, hpref ix hix iy hiy] at hle
    exact Int.ofNat_le.mp hle
  · intro p
    obtain ⟨ix, hix, iy, hiy, hpeq⟩ := hply_eq p
    rw [hpeq]
    have hle := hsw.2.2.2.2.2.2.2.1 ix hix iy hiy
    rw [hmaxV, hpref ix hix iy hiy] at hle
    exact Int.ofNat_le.mp hle

/-- Exact `O(m log m)` time complexity bound for `rectPly2DSweepM` on `m = rects.length`
axis-aligned rectangles. -/
theorem rectPly2DSweepM_time_le (rects : List AxisRect) :
    (rectPly2DSweepM rects).time ≤
      65 * (rects.length + 1) * (Nat.clog 2 (2 * rects.length + 1) + 1) := by
  set m := rects.length
  set L := Nat.clog 2 (2 * m + 1)
  set rawX := (extractEndpoints1DM (rects.map AxisRect.xInt)).ret
  set sortedX := (sortByKeyM id rawX).ret
  set dedupX := (dedupSortedM sortedX).ret
  set xs := dedupX.toArray
  set rawY := (extractEndpoints1DM (rects.map AxisRect.yInt)).ret
  set sortedY := (sortByKeyM id rawY).ret
  set dedupY := (dedupSortedM sortedY).ret
  set ys := dedupY.toArray
  set limitX := 2 * xs.size
  set ny := 2 * ys.size + 1
  set buckets0 : Array (List (ℤ × ℕ × ℕ)) := Array.replicate (limitX + 2) []
  set buckets := (bucketRectsM xs ys rects buckets0).ret
  set tInit := (buildSegTreeM 0 ny).ret
  set t0 := (applyBucketM (buckets.getD 0 []) tInit).ret
  have htime_eq : (rectPly2DSweepM rects).time =
      (extractEndpoints1DM (rects.map AxisRect.xInt)).time +
      (sortByKeyM id rawX).time + (dedupSortedM sortedX).time +
      (extractEndpoints1DM (rects.map AxisRect.yInt)).time +
      (sortByKeyM id rawY).time + (dedupSortedM sortedY).time +
      (limitX + 2) + (bucketRectsM xs ys rects buckets0).time +
      (buildSegTreeM 0 ny).time + (applyBucketM (buckets.getD 0 []) tInit).time +
      (sweepX2DM buckets limitX 1 t0 0 t0.minIdx t0.minVal 0 t0.maxIdx t0.maxVal).time := by
    simp only [rectPly2DSweepM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      rawX, sortedX, dedupX, xs, rawY, sortedY, dedupY, ys, limitX, ny, buckets0, buckets,
      tInit, t0, add_assoc]
  rw [htime_eq]
  have ht_exX : (extractEndpoints1DM (rects.map AxisRect.xInt)).time = m := by
    rw [time_extractEndpoints1DM, List.length_map]
  have ht_exY : (extractEndpoints1DM (rects.map AxisRect.yInt)).time = m := by
    rw [time_extractEndpoints1DM, List.length_map]
  have hrawX : rawX.length ≤ 2 * m := by
    have := length_extractEndpoints1DM_le (rects.map AxisRect.xInt)
    simpa [rawX, List.length_map] using this
  have hrawY : rawY.length ≤ 2 * m := by
    have := length_extractEndpoints1DM_le (rects.map AxisRect.yInt)
    simpa [rawY, List.length_map] using this
  have ht_sX := sortByKeyM_time_le id rawX
  have ht_sY := sortByKeyM_time_le id rawY
  have hsX_len : sortedX.length = rawX.length := sortByKeyM_length id rawX
  have hsY_len : sortedY.length = rawY.length := sortByKeyM_length id rawY
  have ht_dX := time_dedupSortedM_le sortedX
  have ht_dY := time_dedupSortedM_le sortedY
  have hdX_len : dedupX.length ≤ sortedX.length := length_dedupSortedM_le sortedX
  have hdY_len : dedupY.length ≤ sortedY.length := length_dedupSortedM_le sortedY
  have hxs_sz : xs.size ≤ 2 * m := by simp only [xs, List.size_toArray]; omega
  have hys_sz : ys.size ≤ 2 * m := by simp only [ys, List.size_toArray]; omega
  have hny_le : ny ≤ 4 * m + 1 := by omega
  have hlimX_le : limitX ≤ 4 * m := by omega
  have ht_bk : (bucketRectsM xs ys rects buckets0).time ≤
      m * (2 * Nat.log 2 xs.size + 2 * Nat.log 2 ys.size + 12) :=
    time_bucketRectsM_le xs ys rects buckets0
  have hInit := buildSegTreeM_spec 0 ny (by omega)
  have hvInit : tInit.Valid 0 ny := hInit.1
  have hhInit : tInit.height ≤ Nat.clog 2 ny := by simpa [tInit] using hInit.2.2.1
  have ht_Init : (buildSegTreeM 0 ny).time ≤ 2 * ny := by
    have := hInit.2.2.2; omega
  have hA0 := applyBucketM_spec (buckets.getD 0 []) hvInit
  have hv0 : t0.Valid 0 ny := hA0.1
  have hh0 : t0.height = tInit.height := hA0.2.1
  have ht_A0 : (applyBucketM (buckets.getD 0 []) tInit).time ≤
      (buckets.getD 0 []).length * (4 * tInit.height + 1) := hA0.2.2.2
  have heval0 : ∀ iy, iy < ny → t0.eval iy = bucketPrefixEval buckets 0 iy := by
    intro iy hiy
    rw [show t0 = (applyBucketM (buckets.getD 0 []) tInit).ret from rfl,
      hA0.2.2.1 iy hiy, hInit.2.1 iy, zero_add, bucketPrefixEval_zero]
  obtain ⟨_, hmin0_lt, hmin0_eq, hmin0_le⟩ := t0.valid_min_spec hv0
  obtain ⟨_, hmax0_lt, hmax0_eq, hmax0_le⟩ := t0.valid_max_spec hv0
  have ht_sw :
      (sweepX2DM buckets limitX 1 t0 0 t0.minIdx t0.minVal 0 t0.maxIdx t0.maxVal).time ≤
      limitX +
      (bucketLenSum buckets (limitX + 1) - bucketLenSum buckets 1) * (4 * t0.height + 1) := by
    have hsw := sweepX2DM_spec buckets limitX ny 1 t0 0 t0.minIdx t0.minVal 0 t0.maxIdx t0.maxVal
      le_rfl (by omega) hv0 (fun iy hiy ↦ by simpa using heval0 iy hiy)
      Nat.zero_lt_one hmin0_lt (by rw [← hmin0_eq, heval0 t0.minIdx hmin0_lt])
      Nat.zero_lt_one hmax0_lt (by rw [← hmax0_eq, heval0 t0.maxIdx hmax0_lt])
      (fun j hj iy hiy ↦ by
        have hj0 : j = 0 := by omega
        subst hj0; rw [← heval0 iy hiy]; exact hmin0_le iy (Nat.zero_le iy) hiy)
      (fun j hj iy hiy ↦ by
        have hj0 : j = 0 := by omega
        subst hj0; rw [← heval0 iy hiy]; exact hmax0_le iy (Nat.zero_le iy) hiy)
    simpa using hsw.2.2.2.2.2.2.2.2
  rw [hh0] at ht_sw
  have hsum_tot : bucketLenSum buckets (limitX + 1) ≤ 2 * m := by
    have h1 := bucketLenSum_bucketRectsM_le xs ys rects buckets0 (limitX + 1)
    simpa [buckets, buckets0, bucketLenSum_replicate_nil] using h1
  have hsum_1 : bucketLenSum buckets 1 = (buckets.getD 0 []).length := by
    simp [bucketLenSum_succ, bucketLenSum_zero]
  have hsum_1_le : bucketLenSum buckets 1 ≤ bucketLenSum buckets (limitX + 1) :=
    bucketLenSum_mono buckets (by omega)
  have hclog_ny : Nat.clog 2 ny ≤ L + 1 := by
    have h1 : ny ≤ 2 * (2 * m + 1) := by omega
    calc Nat.clog 2 ny ≤ Nat.clog 2 (2 * (2 * m + 1)) := Nat.clog_mono_right 2 h1
      _ = L + 1 := by
        rw [Nat.clog_of_one_lt (by omega : 1 < 2) (by omega : 1 < 2 * (2 * m + 1))]
        have hdiv : (2 * (2 * m + 1) + 2 - 1) / 2 = 2 * m + 1 := by omega
        rw [hdiv]
  have hh_bound : tInit.height ≤ L + 1 := le_trans hhInit hclog_ny
  have hlog_rX : Nat.clog 2 rawX.length ≤ L := Nat.clog_mono_right 2 (by omega)
  have hlog_rY : Nat.clog 2 rawY.length ≤ L := Nat.clog_mono_right 2 (by omega)
  have hlog_xs : Nat.log 2 xs.size ≤ L :=
    le_trans (Nat.log_le_clog 2 _) (Nat.clog_mono_right 2 (by omega))
  have hlog_ys : Nat.log 2 ys.size ≤ L :=
    le_trans (Nat.log_le_clog 2 _) (Nat.clog_mono_right 2 (by omega))
  have hm_sX : rawX.length * Nat.clog 2 rawX.length ≤ 2 * (m * L) := by
    calc rawX.length * Nat.clog 2 rawX.length
        ≤ (2 * m) * L := Nat.mul_le_mul hrawX hlog_rX
      _ = 2 * (m * L) := by ring
  have hm_sY : rawY.length * Nat.clog 2 rawY.length ≤ 2 * (m * L) := by
    calc rawY.length * Nat.clog 2 rawY.length
        ≤ (2 * m) * L := Nat.mul_le_mul hrawY hlog_rY
      _ = 2 * (m * L) := by ring
  have hm_bk : m * (2 * Nat.log 2 xs.size + 2 * Nat.log 2 ys.size + 12) ≤
      4 * (m * L) + 12 * m := by
    calc m * (2 * Nat.log 2 xs.size + 2 * Nat.log 2 ys.size + 12)
        ≤ m * (4 * L + 12) := Nat.mul_le_mul_left m (by omega)
      _ = 4 * (m * L) + 12 * m := by ring
  have hm_sw : (buckets.getD 0 []).length * (4 * tInit.height + 1) +
      (bucketLenSum buckets (limitX + 1) - bucketLenSum buckets 1) * (4 * tInit.height + 1) ≤
      8 * (m * L) + 10 * m := by
    have hcomb : (buckets.getD 0 []).length * (4 * tInit.height + 1) +
        (bucketLenSum buckets (limitX + 1) - bucketLenSum buckets 1) * (4 * tInit.height + 1) =
        bucketLenSum buckets (limitX + 1) * (4 * tInit.height + 1) := by
      rw [← Nat.add_mul]
      congr 1
      omega
    rw [hcomb]
    calc bucketLenSum buckets (limitX + 1) * (4 * tInit.height + 1)
        ≤ (2 * m) * (4 * (L + 1) + 1) := Nat.mul_le_mul hsum_tot (by omega)
      _ = 8 * (m * L) + 10 * m := by ring
  have hexp : 65 * (m + 1) * (L + 1) = 65 * (m * L) + 65 * m + 65 * L + 65 := by ring
  rw [hexp]
  omega

/-- Flattens a list of `OrthoRegion`s into their constituent `AxisRect`s in linear time. -/
private def flattenRegionsM : List OrthoRegion → TimeM ℕ (List AxisRect)
  | [] => pure []
  | O :: rest => do
    TimeM.tick (O.rects.length + 1)
    let tail ← flattenRegionsM rest
    pure (O.rects ++ tail)

private lemma ret_flattenRegionsM (regions : List OrthoRegion) :
    (flattenRegionsM regions).ret = regions.flatMap OrthoRegion.rects := by
  induction regions with
  | nil => simp [flattenRegionsM]
  | cons O rest ih => simp [flattenRegionsM, ih]

private lemma time_flattenRegionsM (regions : List OrthoRegion) :
    (flattenRegionsM regions).time =
      (regions.flatMap OrthoRegion.rects).length + regions.length := by
  induction regions with
  | nil => simp [flattenRegionsM]
  | cons O rest ih =>
    simp only [flattenRegionsM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      List.flatMap_cons, List.length_append, List.length_cons, ih]
    omega

private lemma length_flatMap_le_of_bound {K : ℕ} (regions : List OrthoRegion)
    (hK : ∀ O ∈ regions, O.rects.length ≤ K) :
    (regions.flatMap OrthoRegion.rects).length ≤ K * regions.length := by
  induction regions with
  | nil => simp
  | cons O rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hK O (by simp)
    have h2 := ih (fun O' hO' ↦ hK O' (List.mem_cons_of_mem O hO'))
    nlinarith

/-- Algorithm for Lemma 6.1 (`lem:minimum_ply`, `main.tex:743-746`): computes both a global
minimum-ply point and a global maximum-ply point for a list of orthogonal regions. -/
noncomputable def orthoPly2DSweepM (regions : List OrthoRegion) : TimeM ℕ Ply2DResult := do
  let rects ← flattenRegionsM regions
  rectPly2DSweepM rects

/-- Exact optimality of `orthoPly2DSweepM` for any list of orthogonal regions. -/
theorem orthoPly2DSweepM_spec (regions : List OrthoRegion) :
    (orthoPly2DSweepM regions).ret.minPly =
      orthoPly regions (orthoPly2DSweepM regions).ret.minPoint ∧
    (orthoPly2DSweepM regions).ret.maxPly =
      orthoPly regions (orthoPly2DSweepM regions).ret.maxPoint ∧
    (∀ p : ℝ × ℝ,
      orthoPly regions (orthoPly2DSweepM regions).ret.minPoint ≤ orthoPly regions p) ∧
    (∀ p : ℝ × ℝ,
      orthoPly regions p ≤ orthoPly regions (orthoPly2DSweepM regions).ret.maxPoint) := by
  have hret : (orthoPly2DSweepM regions).ret =
      (rectPly2DSweepM (regions.flatMap OrthoRegion.rects)).ret := by
    unfold orthoPly2DSweepM
    rw [TimeM.ret_bind, ret_flattenRegionsM]
  rw [hret]
  have h := rectPly2DSweepM_spec (regions.flatMap OrthoRegion.rects)
  exact ⟨by rw [orthoPly_eq_rectPly_flatMap]; exact h.1,
    by rw [orthoPly_eq_rectPly_flatMap]; exact h.2.1,
    fun p ↦ by rw [orthoPly_eq_rectPly_flatMap, orthoPly_eq_rectPly_flatMap]; exact h.2.2.1 p,
    fun p ↦ by rw [orthoPly_eq_rectPly_flatMap, orthoPly_eq_rectPly_flatMap]; exact h.2.2.2 p⟩

private lemma clog_mul_le (K n : ℕ) :
    Nat.clog 2 (2 * (K * n) + 1) ≤ Nat.clog 2 (2 * n + 1) + Nat.clog 2 (K + 1) + 1 := by
  have hle : 2 * (K * n) + 1 ≤ (2 * n + 1) * (K + 1) := by nlinarith
  have h1 : Nat.clog 2 (2 * (K * n) + 1) ≤ Nat.clog 2 ((2 * n + 1) * (K + 1)) :=
    Nat.clog_mono_right 2 hle
  have hpow : (2 * n + 1) * (K + 1) ≤
      2 ^ Nat.clog 2 (2 * n + 1) * 2 ^ Nat.clog 2 (K + 1) :=
    Nat.mul_le_mul (Nat.le_pow_clog (by omega : 1 < 2) _) (Nat.le_pow_clog (by omega : 1 < 2) _)
  rw [← pow_add] at hpow
  have h2 : Nat.clog 2 ((2 * n + 1) * (K + 1)) ≤
      Nat.clog 2 (2 * n + 1) + Nat.clog 2 (K + 1) := by
    calc Nat.clog 2 ((2 * n + 1) * (K + 1))
        ≤ Nat.clog 2 (2 ^ (Nat.clog 2 (2 * n + 1) + Nat.clog 2 (K + 1))) :=
          Nat.clog_mono_right 2 hpow
      _ = Nat.clog 2 (2 * n + 1) + Nat.clog 2 (K + 1) :=
          Nat.clog_pow 2 _ (by omega : 1 < 2)
  omega

/-- **Lemma 6.1 (`lem:minimum_ply`, `main.tex:743-746`)**: Given `n` constant-complexity (at most
`K` constituent rectangles each) axis-aligned orthogonal regions, `orthoPly2DSweepM` computes a
point in `ℝ²` of minimum ply in `O(n log n)` time. -/
theorem lem_minimum_ply :
    ∀ K : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (regions : List OrthoRegion),
      regions.length ≤ n →
      (∀ O ∈ regions, O.rects.length ≤ K) →
      let res := orthoPly2DSweepM regions
      res.ret.minPly = orthoPly regions res.ret.minPoint ∧
      (∀ p : ℝ × ℝ, orthoPly regions res.ret.minPoint ≤ orthoPly regions p) ∧
      res.time ≤ C * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by
  intro K
  refine ⟨65 * (K + 1) * (Nat.clog 2 (K + 1) + 2) + K + 2, fun n regions hlen hK ↦ ?_⟩
  have hspec := orthoPly2DSweepM_spec regions
  refine ⟨hspec.1, hspec.2.2.1, ?_⟩
  simp only [orthoPly2DSweepM, TimeM.time_bind, ret_flattenRegionsM, time_flattenRegionsM]
  set m := (regions.flatMap OrthoRegion.rects).length
  have hm_le : m ≤ K * n :=
    le_trans (length_flatMap_le_of_bound regions hK) (Nat.mul_le_mul_left K hlen)
  have ht_sw : (rectPly2DSweepM (regions.flatMap OrthoRegion.rects)).time ≤
      65 * (m + 1) * (Nat.clog 2 (2 * m + 1) + 1) :=
    rectPly2DSweepM_time_le (regions.flatMap OrthoRegion.rects)
  have hlog : Nat.clog 2 (2 * m + 1) ≤ Nat.clog 2 (2 * n + 1) + Nat.clog 2 (K + 1) + 1 :=
    le_trans (Nat.clog_mono_right 2 (by omega)) (clog_mul_le K n)
  set L := Nat.clog 2 (2 * n + 1)
  set LK := Nat.clog 2 (K + 1)
  have h1 : 65 * (m + 1) * (Nat.clog 2 (2 * m + 1) + 1) ≤
      65 * ((K + 1) * (n + 1)) * ((LK + 2) * (L + 1)) := by
    apply Nat.mul_le_mul
    · apply Nat.mul_le_mul_left
      nlinarith
    · nlinarith
  have h2 : m + regions.length ≤ (K + 2) * (n + 1) * (L + 1) := by
    have hpos : 1 ≤ L + 1 := Nat.succ_pos L
    calc m + regions.length ≤ K * n + n := by omega
      _ ≤ (K + 2) * (n + 1) * 1 := by nlinarith
      _ ≤ (K + 2) * (n + 1) * (L + 1) := Nat.mul_le_mul_left _ hpos
  have h3 : 65 * ((K + 1) * (n + 1)) * ((LK + 2) * (L + 1)) + (K + 2) * (n + 1) * (L + 1) =
      (65 * (K + 1) * (LK + 2) + K + 2) * (n + 1) * (L + 1) := by ring
  omega

/-- Maximum-ply companion to Lemma 6.1 (used in Section 7.2, `main.tex:977`): given `n`
constant-complexity axis-aligned orthogonal regions, `orthoPly2DSweepM` computes a point in `ℝ²`
of maximum ply in `O(n log n)` time. -/
theorem lem_maximum_ply :
    ∀ K : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (regions : List OrthoRegion),
      regions.length ≤ n →
      (∀ O ∈ regions, O.rects.length ≤ K) →
      let res := orthoPly2DSweepM regions
      res.ret.maxPly = orthoPly regions res.ret.maxPoint ∧
      (∀ p : ℝ × ℝ, orthoPly regions p ≤ orthoPly regions res.ret.maxPoint) ∧
      res.time ≤ C * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by
  intro K
  obtain ⟨C, hC⟩ := lem_minimum_ply K
  refine ⟨C, fun n regions hlen hK ↦ ?_⟩
  have hspec := orthoPly2DSweepM_spec regions
  have ht := (hC n regions hlen hK).2.2
  exact ⟨hspec.2.1, hspec.2.2.2, ht⟩

end Papers.arxiv_2401_02897
