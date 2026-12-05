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
public import Papers.arxiv_2401_02897.SingleLine
public import Papers.arxiv_2401_02897.WedgeStructure
public import Papers.arxiv_2401_02897.WedgeBlueBase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Single-Wedge Classification with Blue Outliers (Section 6.2, Theorem 6.5)

This module formalizes **Theorem 6.5 (`thm:single_wedge_blue_outliers`, `main.tex:861-864`)** of
*Robust Bichromatic Classification using Two Lines* (`arXiv:2401.02897`): an `O(n³ log n)` time
algorithm (`singleWedgeBlueOutliersM`) computing a single wedge with zero red outliers (`kR = 0`)
minimizing blue outliers `kB`.

## Main definitions

- `singleWedgeBlueOutliersM`: `O(n³ log n)` algorithm for Theorem 6.5.

## Main results

- `thm_single_wedge_blue_outliers`: **Theorem 6.5 (`thm:single_wedge_blue_outliers`,
  `main.tex:861-864`)**.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-! ### Section 1: Vertical Reflection Symmetry -/

private def reflectY (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)

private def reflectYLine : Line → Line
  | .nonVert a c => .nonVert (-a) (-c)
  | .vert c => .vert c

private def reflectYDir : WedgeDir → WedgeDir
  | .north => .south
  | .south => .north
  | .east => .east
  | .west => .west

private def reflectYNonVertWedge (a₁ c₁ a₂ c₂ : ℝ) (hlt : a₁ < a₂) (d : WedgeDir) :
    SingleWedge :=
  ⟨.nonVert (-a₂) (-c₂), .nonVert (-a₁) (-c₁), WithBot.coe_lt_coe.mpr (by linarith),
    reflectYDir d⟩

private lemma reflectY_inj : Function.Injective reflectY := by
  intro p q h
  simp only [reflectY, Prod.mk.injEq, neg_inj] at h
  exact Prod.ext h.1 h.2

private lemma mem_reflectYNonVertWedge_iff {a₁ c₁ a₂ c₂ : ℝ} (hlt : a₁ < a₂) (d : WedgeDir)
    (p : ℝ × ℝ) :
    let W : SingleWedge := ⟨.nonVert a₁ c₁, .nonVert a₂ c₂, WithBot.coe_lt_coe.mpr hlt, d⟩
    p ∈ (reflectYNonVertWedge a₁ c₁ a₂ c₂ hlt d).region ↔ reflectY p ∈ W.region := by
  intro W
  cases d with
  | north =>
    rw [SingleWedge.region_of_south rfl, SingleWedge.region_of_north rfl]
    simp only [W, reflectYNonVertWedge, reflectY, southRegion_eq_inter, northRegion_eq_inter,
      Set.mem_inter_iff, Line.upperHalf_nonVert, Line.lowerHalf_nonVert, Set.mem_ofPred_eq,
      neg_mul]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  | east =>
    rw [SingleWedge.region_of_east rfl, SingleWedge.region_of_east rfl]
    simp only [W, reflectYNonVertWedge, reflectY, eastRegion_eq_inter, Set.mem_inter_iff,
      Line.upperHalf_nonVert, Line.lowerHalf_nonVert, Set.mem_ofPred_eq, neg_mul]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  | south =>
    rw [SingleWedge.region_of_north rfl, SingleWedge.region_of_south rfl]
    simp only [W, reflectYNonVertWedge, reflectY, northRegion_eq_inter, southRegion_eq_inter,
      Set.mem_inter_iff, Line.upperHalf_nonVert, Line.lowerHalf_nonVert, Set.mem_ofPred_eq,
      neg_mul]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  | west =>
    rw [SingleWedge.region_of_west rfl, SingleWedge.region_of_west rfl]
    simp only [W, reflectYNonVertWedge, reflectY, westRegion_eq_inter, Set.mem_inter_iff,
      Line.upperHalf_nonVert, Line.lowerHalf_nonVert, Set.mem_ofPred_eq, neg_mul]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma mem_interior_reflectYNonVertWedge_iff {a₁ c₁ a₂ c₂ : ℝ} (hlt : a₁ < a₂) (d : WedgeDir)
    (p : ℝ × ℝ) :
    let W : SingleWedge := ⟨.nonVert a₁ c₁, .nonVert a₂ c₂, WithBot.coe_lt_coe.mpr hlt, d⟩
    p ∈ interior (reflectYNonVertWedge a₁ c₁ a₂ c₂ hlt d).region ↔
      reflectY p ∈ interior W.region := by
  intro W
  rw [SingleWedge.interior_region, SingleWedge.interior_region]
  cases d <;>
    simp only [W, reflectYNonVertWedge, reflectYDir, reflectY, Set.mem_inter_iff,
      Line.openUpperHalf_nonVert, Line.openLowerHalf_nonVert, Set.mem_ofPred_eq, neg_mul] <;>
    (constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩)

private lemma kB_reflectYNonVertWedge (B : List (ℝ × ℝ)) {a₁ c₁ a₂ c₂ : ℝ} (hlt : a₁ < a₂)
    (d : WedgeDir) :
    let W : SingleWedge := ⟨.nonVert a₁ c₁, .nonVert a₂ c₂, WithBot.coe_lt_coe.mpr hlt, d⟩
    kB B.toFinset (reflectYNonVertWedge a₁ c₁ a₂ c₂ hlt d).region =
      kB (B.map reflectY).toFinset W.region := by
  intro W
  rw [kB_eq_card, kB_eq_card]
  have hmap : (B.map reflectY).toFinset = B.toFinset.image reflectY := by
    ext q; simp
  rw [hmap]
  have himg : blueOutliers (B.toFinset.image reflectY) W.region =
      (blueOutliers B.toFinset (reflectYNonVertWedge a₁ c₁ a₂ c₂ hlt d).region).image reflectY := by
    ext q
    simp only [mem_blueOutliers_of_isClosed (SingleWedge.isClosed_region _), Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hnot⟩
      exact ⟨p, ⟨hp, fun hm ↦ hnot ((mem_reflectYNonVertWedge_iff hlt d p).mp hm)⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hnot⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, fun hm ↦ hnot ((mem_reflectYNonVertWedge_iff hlt d p).mpr hm)⟩
  rw [himg, Finset.card_image_of_injective _ reflectY_inj]

private lemma kR_reflectYNonVertWedge (R : List (ℝ × ℝ)) {a₁ c₁ a₂ c₂ : ℝ} (hlt : a₁ < a₂)
    (d : WedgeDir) :
    let W : SingleWedge := ⟨.nonVert a₁ c₁, .nonVert a₂ c₂, WithBot.coe_lt_coe.mpr hlt, d⟩
    kR R.toFinset (reflectYNonVertWedge a₁ c₁ a₂ c₂ hlt d).region =
      kR (R.map reflectY).toFinset W.region := by
  intro W
  rw [kR_eq_card, kR_eq_card]
  have hmap : (R.map reflectY).toFinset = R.toFinset.image reflectY := by
    ext q; simp
  rw [hmap]
  have himg : redOutliers (R.toFinset.image reflectY) W.region =
      (redOutliers R.toFinset (reflectYNonVertWedge a₁ c₁ a₂ c₂ hlt d).region).image reflectY := by
    ext q
    simp only [mem_redOutliers, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hmem⟩
      exact ⟨p, ⟨hp, (mem_interior_reflectYNonVertWedge_iff hlt d p).mpr hmem⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hmem⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, (mem_interior_reflectYNonVertWedge_iff hlt d p).mp hmem⟩
  rw [himg, Finset.card_image_of_injective _ reflectY_inj]

/-! ### Section 3: `O(n log n)` Fixed-Line Single-Wedge Blue-Outlier Solver -/

private noncomputable def mapListM {α β : Type} (f : α → β) : List α → TimeM ℕ (List β)
  | [] => pure []
  | x :: rest => do
    tick1
    let tail ← mapListM f rest
    pure (f x :: tail)

private lemma ret_mapListM {α β : Type} (f : α → β) (l : List α) :
    (mapListM f l).ret = l.map f := by
  induction l with
  | nil => simp [mapListM]
  | cons x rest ih => simp [mapListM, ih]

private lemma time_mapListM {α β : Type} (f : α → β) (l : List α) :
    (mapListM f l).time = l.length := by
  induction l with
  | nil => simp [mapListM]
  | cons x rest ih => simp [mapListM, ih]; omega

private noncomputable def filterListM {α : Type} (p : α → Bool) : List α → TimeM ℕ (List α)
  | [] => pure []
  | x :: rest => do
    tick1
    let tail ← filterListM p rest
    if p x then pure (x :: tail) else pure tail

private lemma ret_filterListM {α : Type} (p : α → Bool) (l : List α) :
    (filterListM p l).ret = l.filter p := by
  induction l with
  | nil => simp [filterListM]
  | cons x rest ih =>
    simp only [filterListM, TimeM.ret_bind, List.filter_cons]
    split_ifs <;> simp [ih]

private lemma time_filterListM {α : Type} (p : α → Bool) (l : List α) :
    (filterListM p l).time = l.length := by
  induction l with
  | nil => simp [filterListM]
  | cons x rest ih =>
    simp only [filterListM, TimeM.time_bind, time_tick1, List.length_cons]
    split_ifs <;> simp only [TimeM.time_pure, add_zero] <;> omega

private noncomputable def maxDualEvalM (a : ℝ) : List (ℝ × ℝ) → ℝ → TimeM ℕ ℝ
  | [], cur => pure cur
  | p :: rest, cur => do
    tick1
    maxDualEvalM a rest (max cur (dualEval p a))

private lemma time_maxDualEvalM (a : ℝ) (ps : List (ℝ × ℝ)) (cur : ℝ) :
    (maxDualEvalM a ps cur).time = ps.length := by
  induction ps generalizing cur with
  | nil => simp [maxDualEvalM]
  | cons p rest ih => simp [maxDualEvalM, ih]; omega

private lemma le_ret_maxDualEvalM (a : ℝ) (ps : List (ℝ × ℝ)) (cur : ℝ) :
    cur ≤ (maxDualEvalM a ps cur).ret ∧ ∀ p ∈ ps, dualEval p a ≤ (maxDualEvalM a ps cur).ret := by
  induction ps generalizing cur with
  | nil => simp [maxDualEvalM]
  | cons p rest ih =>
    simp only [maxDualEvalM, TimeM.ret_bind]
    have ⟨hge, hall⟩ := ih (max cur (dualEval p a))
    refine ⟨le_trans (le_max_left _ _) hge, fun q hq ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact le_trans (le_max_right _ _) hge
    · exact hall q hmem

private noncomputable def maxAbsSumPlusOneM : List (ℝ × ℝ) → ℝ → TimeM ℕ ℝ
  | [], cur => pure cur
  | p :: rest, cur => do
    tick1
    maxAbsSumPlusOneM rest (max cur (|p.1| + |p.2| + 1))

private lemma time_maxAbsSumPlusOneM (ps : List (ℝ × ℝ)) (cur : ℝ) :
    (maxAbsSumPlusOneM ps cur).time = ps.length := by
  induction ps generalizing cur with
  | nil => simp [maxAbsSumPlusOneM]
  | cons p rest ih => simp [maxAbsSumPlusOneM, ih]; omega

private lemma lt_ret_maxAbsSumPlusOneM (ps : List (ℝ × ℝ)) (cur : ℝ) :
    cur ≤ (maxAbsSumPlusOneM ps cur).ret ∧
    ∀ p ∈ ps, |p.1| + |p.2| < (maxAbsSumPlusOneM ps cur).ret := by
  induction ps generalizing cur with
  | nil => simp [maxAbsSumPlusOneM]
  | cons p rest ih =>
    simp only [maxAbsSumPlusOneM, TimeM.ret_bind]
    have ⟨hge, hall⟩ := ih (max cur (|p.1| + |p.2| + 1))
    refine ⟨le_trans (le_max_left _ _) hge, fun q hq ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hmem
    · linarith [le_max_right cur (|q.1| + |q.2| + 1)]
    · exact hall q hmem

/-- A non-vertical `SingleWedge` representation `(a₁, c₁, a₂, c₂, hlt, dir)` bundled with its
blue-capture count `cap` (`|B ∩ W.region|`), avoiding vertical-case pattern matching under
`reflectY`. -/
private structure NVWedgeCand where
  a₁ : ℝ
  c₁ : ℝ
  a₂ : ℝ
  c₂ : ℝ
  hlt : a₁ < a₂
  dir : WedgeDir
  cap : ℕ

private def NVWedgeCand.toWedge (c : NVWedgeCand) : SingleWedge :=
  ⟨.nonVert c.a₁ c.c₁, .nonVert c.a₂ c.c₂, WithBot.coe_lt_coe.mpr c.hlt, c.dir⟩

private def NVWedgeCand.reflectY (c : NVWedgeCand) : NVWedgeCand :=
  ⟨-c.a₂, -c.c₂, -c.a₁, -c.c₁, by linarith [c.hlt], reflectYDir c.dir, c.cap⟩

private lemma NVWedgeCand.reflectY_toWedge (c : NVWedgeCand) :
    c.reflectY.toWedge = reflectYNonVertWedge c.a₁ c.c₁ c.a₂ c.c₂ c.hlt c.dir := rfl

/-- Given a fixed non-vertical line `ℓ₂ = .nonVert a₂ c₂`, finds a `kR = 0` non-vertical
`SingleWedge` contained in `ℓ₂.lowerHalf` maximizing `|B ∩ W.region|` across `East`, `West`, and
`South` wedges bounded by `ℓ₂`, in `O(n log n)` time. -/
private noncomputable def bestNVWedgeBelowNonemptyM (B_lo R_lo : List (ℝ × ℝ)) (a₂ c₂ : ℝ) :
    TimeM ℕ NVWedgeCand := do
  -- (1) `ℓ₁⁺ ∩ ℓ₂⁻` (`East` for `a₁ < a₂`, `West` for `a₂ < a₁`) via `L(R_lo*)`:
  let rRefl ← reflectedDualLinesM R_lo
  let envL ← buildUpperEnvM rRefl
  let bRefl ← reflectedDualLinesM B_lo
  let intsL ← queryLinesAboveEnvM envL bRefl
  let intsL_lt ← mapListM (intersectInterval ⟨.negInf, .openLt a₂⟩) intsL
  let resL_lt ← ply1DSweepM intsL_lt
  let xL_lt := if resL_lt.maxPoint < a₂ then resL_lt.maxPoint else a₂ - 1
  let yL_lt ← envL.evalM xL_lt
  let capL_lt := if resL_lt.maxPoint < a₂ then resL_lt.maxPly else 0
  let candE : NVWedgeCand :=
    ⟨xL_lt, yL_lt, a₂, c₂, by dsimp only [xL_lt]; split_ifs with h <;> linarith, .east, capL_lt⟩
  let intsL_gt ← mapListM (intersectInterval ⟨.openGt a₂, .posInf⟩) intsL
  let resL_gt ← ply1DSweepM intsL_gt
  let xL_gt := if a₂ < resL_gt.maxPoint then resL_gt.maxPoint else a₂ + 1
  let yL_gt ← envL.evalM xL_gt
  let capL_gt := if a₂ < resL_gt.maxPoint then resL_gt.maxPly else 0
  let candW : NVWedgeCand :=
    ⟨a₂, c₂, xL_gt, yL_gt, by dsimp only [xL_gt]; split_ifs with h <;> linarith, .west, capL_gt⟩
  -- (2) `ℓ₁⁻ ∩ ℓ₂⁻` (`South` for both `a₁ < a₂` and `a₂ < a₁`) via `U(R_lo*)`:
  let rDual ← dualLinesM R_lo
  let envU ← buildUpperEnvM rDual
  let bDual ← dualLinesM B_lo
  let intsU ← queryLinesAboveEnvM envU bDual
  let intsU_lt ← mapListM (intersectInterval ⟨.negInf, .openLt a₂⟩) intsU
  let resU_lt ← ply1DSweepM intsU_lt
  let xU_lt := if resU_lt.maxPoint < a₂ then resU_lt.maxPoint else a₂ - 1
  let yU_lt ← envU.evalM xU_lt
  let capU_lt := if resU_lt.maxPoint < a₂ then resU_lt.maxPly else 0
  let candS1 : NVWedgeCand :=
    ⟨xU_lt, -yU_lt, a₂, c₂, by dsimp only [xU_lt]; split_ifs with h <;> linarith, .south, capU_lt⟩
  let intsU_gt ← mapListM (intersectInterval ⟨.openGt a₂, .posInf⟩) intsU
  let resU_gt ← ply1DSweepM intsU_gt
  let xU_gt := if a₂ < resU_gt.maxPoint then resU_gt.maxPoint else a₂ + 1
  let yU_gt ← envU.evalM xU_gt
  let capU_gt := if a₂ < resU_gt.maxPoint then resU_gt.maxPly else 0
  let candS2 : NVWedgeCand :=
    ⟨a₂, c₂, xU_gt, -yU_gt, by dsimp only [xU_gt]; split_ifs with h <;> linarith, .south, capU_gt⟩
  tick1
  let best1 := if candW.cap ≤ candE.cap then candE else candW
  let best2 := if candS2.cap ≤ candS1.cap then candS1 else candS2
  let bestAll := if best2.cap ≤ best1.cap then best1 else best2
  pure bestAll

private noncomputable def bestNVWedgeBelowAuxM (B_lo : List (ℝ × ℝ)) (a₂ c₂ : ℝ) :
    List (ℝ × ℝ) → TimeM ℕ NVWedgeCand
  | [] => do
    let y₁ ← maxDualEvalM (a₂ - 1) B_lo 0
    pure ⟨a₂ - 1, -y₁, a₂, c₂, by linarith, .east, B_lo.length⟩
  | r₀ :: rRest => bestNVWedgeBelowNonemptyM B_lo (r₀ :: rRest) a₂ c₂

private noncomputable def bestNVWedgeBelowLineM (B R : List (ℝ × ℝ)) (a₂ c₂ : ℝ) :
    TimeM ℕ NVWedgeCand := do
  let B_lo ← filterListM (fun b ↦ decProp (b.2 ≤ a₂ * b.1 + c₂)) B
  let R_lo ← filterListM (fun r ↦ decProp (r.2 < a₂ * r.1 + c₂)) R
  bestNVWedgeBelowAuxM B_lo a₂ c₂ R_lo

private lemma ply1D_map_eq_card {ps : List (ℝ × ℝ)} (hnd : ps.Nodup)
    (f : ℝ × ℝ → Interval1D) (x : ℝ) :
    ply1D (ps.map f) x = (ps.toFinset.filter (fun p ↦ decProp ((f p).mem x))).card := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, ply1D_cons, List.toFinset_cons, Finset.filter_insert]
    have hnot : p ∉ rest.toFinset.filter (fun q ↦ decProp ((f q).mem x)) := by simp [hnd.1]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem hnot, ih hnd.2]; omega
    · rw [ih hnd.2]; omega

private lemma bestNVWedgeBelowLineM_spec {n : ℕ} {B R : List (ℝ × ℝ)}
    (hBnd : B.Nodup) (hBn : B.length ≤ n) (hRn : R.length ≤ n) (a₂ c₂ : ℝ) :
    let res := bestNVWedgeBelowLineM B R a₂ c₂
    let W := res.ret.toWedge
    kR R.toFinset W.region = 0 ∧
    res.ret.cap ≤ (B.toFinset.filter (fun b ↦ decProp (b ∈ W.region))).card ∧
    (∀ (a₁ c₁ : ℝ) (_ : a₁ ≠ a₂) (s₁ : HalfSide),
      let reg := (match s₁ with | .upper => (Line.nonVert a₁ c₁).upperHalf
                                | .lower => (Line.nonVert a₁ c₁).lowerHalf) ∩
                 (Line.nonVert a₂ c₂).lowerHalf
      kR R.toFinset reg = 0 →
      (B.toFinset.filter (fun b ↦ decProp (b ∈ reg))).card ≤ res.ret.cap) ∧
    res.time ≤ 180 * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by
  set B_lo := (filterListM (fun b ↦ decProp (b.2 ≤ a₂ * b.1 + c₂)) B).ret
  have hBlo_eq : B_lo = B.filter (fun b ↦ decProp (b.2 ≤ a₂ * b.1 + c₂)) := ret_filterListM _ B
  have hBlo_nd : B_lo.Nodup := by rw [hBlo_eq]; exact hBnd.filter _
  have hBlo_len : B_lo.length ≤ n := by
    rw [hBlo_eq]; exact le_trans (List.length_filter_le _ _) hBn
  set R_lo := (filterListM (fun r ↦ decProp (r.2 < a₂ * r.1 + c₂)) R).ret
  have hRlo_eq : R_lo = R.filter (fun r ↦ decProp (r.2 < a₂ * r.1 + c₂)) := ret_filterListM _ R
  have hRlo_len : R_lo.length ≤ n := by
    rw [hRlo_eq]; exact le_trans (List.length_filter_le _ _) hRn
  have hBlo_fin : ∀ b, b ∈ B_lo.toFinset ↔ b ∈ B.toFinset ∧ b.2 ≤ a₂ * b.1 + c₂ := fun b ↦ by
    simp [hBlo_eq]
  have hRlo_fin : ∀ r, r ∈ R_lo ↔ r ∈ R ∧ r.2 < a₂ * r.1 + c₂ := fun r ↦ by
    simp [hRlo_eq]
  -- Helper: any region `H₁ ∩ ℓ₂⁻` has `kR = 0` iff every `r ∈ R_lo` avoids `interior H₁`.
  have hreg_int : ∀ (ℓ₁ : Line) (s₁ : HalfSide),
      interior ((match s₁ with | .upper => ℓ₁.upperHalf | .lower => ℓ₁.lowerHalf) ∩
        (Line.nonVert a₂ c₂).lowerHalf) =
      (match s₁ with | .upper => ℓ₁.openUpperHalf | .lower => ℓ₁.openLowerHalf) ∩
        (Line.nonVert a₂ c₂).openLowerHalf := fun ℓ₁ s₁ ↦ by
    cases s₁ <;> rw [interior_inter, Line.interior_lowerHalf]
    · rw [Line.interior_upperHalf]
    · rw [Line.interior_lowerHalf]
  cases hRlo_cases : R_lo with
  | nil =>
    have hRlo_empty : ∀ r ∈ R.toFinset, ¬ r.2 < a₂ * r.1 + c₂ := fun r hr hlt ↦ by
      have hmem : r ∈ R_lo := (hRlo_fin r).mpr ⟨List.mem_toFinset.mp hr, hlt⟩
      rw [hRlo_cases] at hmem; simp at hmem
    set y₁ := (maxDualEvalM (a₂ - 1) B_lo 0).ret
    have hy1_ge := (le_ret_maxDualEvalM (a₂ - 1) B_lo 0).2
    have hret_nil : (bestNVWedgeBelowLineM B R a₂ c₂).ret =
        ⟨a₂ - 1, -y₁, a₂, c₂, by linarith, .east, B_lo.length⟩ := by
      unfold bestNVWedgeBelowLineM
      simp only [TimeM.ret_bind]
      change (bestNVWedgeBelowAuxM B_lo a₂ c₂ R_lo).ret = _
      rw [hRlo_cases]; simp [bestNVWedgeBelowAuxM, y₁]
    have htime_nil :
        (bestNVWedgeBelowLineM B R a₂ c₂).time = B.length + R.length + B_lo.length := by
      unfold bestNVWedgeBelowLineM
      simp only [TimeM.time_bind, time_filterListM]
      change B.length + (R.length + (bestNVWedgeBelowAuxM B_lo a₂ c₂ R_lo).time) = _
      rw [hRlo_cases]; simp [bestNVWedgeBelowAuxM, time_maxDualEvalM]; omega
    dsimp only; rw [hret_nil, htime_nil]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [kR_eq_zero_iff]
      intro r hr hmem
      rw [SingleWedge.interior_region] at hmem
      simp only [NVWedgeCand.toWedge, Set.mem_inter_iff, Line.openLowerHalf_nonVert,
        Set.mem_ofPred_eq] at hmem
      exact hRlo_empty r hr hmem.2
    · have hsub : B_lo.toFinset ⊆
          B.toFinset.filter (fun b ↦ decProp (b ∈ (NVWedgeCand.mk (a₂ - 1) (-y₁) a₂ c₂
            (by linarith) .east B_lo.length).toWedge.region)) := by
        intro b hb
        have hb' := (hBlo_fin b).mp hb
        simp only [Finset.mem_filter, decProp_eq_true]
        rw [SingleWedge.region_of_east rfl]
        simp only [NVWedgeCand.toWedge, eastRegion_eq_inter, Set.mem_inter_iff,
          Line.upperHalf_nonVert, Line.lowerHalf_nonVert, Set.mem_ofPred_eq]
        have hle := hy1_ge b (List.mem_toFinset.mp hb)
        simp only [dualEval_eq_mul_sub] at hle
        exact ⟨hb'.1, by linarith, hb'.2⟩
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hBlo_nd] at hcard
      exact hcard
    · intro a₁ c₁ _ s₁ hk
      clear hk
      have hsub : B.toFinset.filter (fun b ↦ decProp (b ∈
          (match s₁ with | .upper => (Line.nonVert a₁ c₁).upperHalf
                         | .lower => (Line.nonVert a₁ c₁).lowerHalf) ∩
          (Line.nonVert a₂ c₂).lowerHalf)) ⊆ B_lo.toFinset := by
        rw [Finset.subset_iff]; intro b hb
        rw [Finset.mem_filter] at hb
        have hmem := (decProp_eq_true _).mp hb.2
        have hlo : b.2 ≤ a₂ * b.1 + c₂ := hmem.2
        exact (hBlo_fin b).mpr ⟨hb.1, hlo⟩
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hBlo_nd] at hcard
      exact hcard
    · have hpos : 1 ≤ Nat.clog 2 (2 * n + 1) + 1 := Nat.succ_pos _
      calc B.length + R.length + B_lo.length ≤ 3 * n := by omega
        _ ≤ 180 * (n + 1) * 1 := by nlinarith
        _ ≤ 180 * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := Nat.mul_le_mul_left _ hpos
  | cons r₀ rRest =>
    have hRlo_ne : R_lo ≠ [] := by rw [hRlo_cases]; exact List.cons_ne_nil _ _
    set rRefl := (reflectedDualLinesM R_lo).ret
    have hrRefl_eq : rRefl = R_lo.map (fun p ↦ (-p.1, p.2)) := ret_reflectedDualLinesM R_lo
    have hrRefl_ne : rRefl ≠ [] := by rw [hrRefl_eq]; simp [hRlo_ne]
    set envL := (buildUpperEnvM rRefl).ret
    have hvL : envL.Valid := (buildUpperEnvM_spec hrRefl_ne).1
    have hmaxL : ∀ x, listMaxAff envL.lines.toList x = listMaxAff rRefl x :=
      (buildUpperEnvM_spec hrRefl_ne).2
    set bRefl := (reflectedDualLinesM B_lo).ret
    have hbRefl_eq : bRefl = B_lo.map (fun p ↦ (-p.1, p.2)) := ret_reflectedDualLinesM B_lo
    set intsL := (queryLinesAboveEnvM envL bRefl).ret
    have hintsL_eq : intsL = B_lo.map (fun b ↦ (lineAboveUpperEnvM envL (-b.1, b.2)).ret) := by
      dsimp only [intsL]; rw [ret_queryLinesAboveEnvM, hbRefl_eq, List.map_map]; rfl
    set intsL_lt := (mapListM (intersectInterval ⟨.negInf, .openLt a₂⟩) intsL).ret
    have hintsL_lt_eq : intsL_lt = B_lo.map (fun b ↦
        intersectInterval ⟨.negInf, .openLt a₂⟩ (lineAboveUpperEnvM envL (-b.1, b.2)).ret) := by
      dsimp only [intsL_lt]; rw [ret_mapListM, hintsL_eq, List.map_map]; rfl
    set resL_lt := (ply1DSweepM intsL_lt).ret
    have hspL_lt := ply1DSweepM_spec intsL_lt
    set xL_lt := if resL_lt.maxPoint < a₂ then resL_lt.maxPoint else a₂ - 1
    set yL_lt := (envL.evalM xL_lt).ret
    have hyL_lt : yL_lt = listMaxAff rRefl xL_lt := by
      dsimp only [yL_lt]; rw [envL.evalM_ret hvL, hmaxL]
    set capL_lt := if resL_lt.maxPoint < a₂ then resL_lt.maxPly else 0
    set candE : NVWedgeCand :=
      ⟨xL_lt, yL_lt, a₂, c₂, by dsimp only [xL_lt]; split_ifs with h <;> linarith, .east, capL_lt⟩
    set intsL_gt := (mapListM (intersectInterval ⟨.openGt a₂, .posInf⟩) intsL).ret
    have hintsL_gt_eq : intsL_gt = B_lo.map (fun b ↦
        intersectInterval ⟨.openGt a₂, .posInf⟩ (lineAboveUpperEnvM envL (-b.1, b.2)).ret) := by
      dsimp only [intsL_gt]; rw [ret_mapListM, hintsL_eq, List.map_map]; rfl
    set resL_gt := (ply1DSweepM intsL_gt).ret
    have hspL_gt := ply1DSweepM_spec intsL_gt
    set xL_gt := if a₂ < resL_gt.maxPoint then resL_gt.maxPoint else a₂ + 1
    set yL_gt := (envL.evalM xL_gt).ret
    have hyL_gt : yL_gt = listMaxAff rRefl xL_gt := by
      dsimp only [yL_gt]; rw [envL.evalM_ret hvL, hmaxL]
    set capL_gt := if a₂ < resL_gt.maxPoint then resL_gt.maxPly else 0
    set candW : NVWedgeCand :=
      ⟨a₂, c₂, xL_gt, yL_gt, by dsimp only [xL_gt]; split_ifs with h <;> linarith, .west, capL_gt⟩
    set rDual := (dualLinesM R_lo).ret
    have hrDual_eq : rDual = R_lo.map (fun p ↦ (p.1, -p.2)) := ret_dualLinesM R_lo
    have hrDual_ne : rDual ≠ [] := by rw [hrDual_eq]; simp [hRlo_ne]
    set envU := (buildUpperEnvM rDual).ret
    have hvU : envU.Valid := (buildUpperEnvM_spec hrDual_ne).1
    have hmaxU : ∀ x, listMaxAff envU.lines.toList x = listMaxAff rDual x :=
      (buildUpperEnvM_spec hrDual_ne).2
    set bDual := (dualLinesM B_lo).ret
    have hbDual_eq : bDual = B_lo.map (fun p ↦ (p.1, -p.2)) := ret_dualLinesM B_lo
    set intsU := (queryLinesAboveEnvM envU bDual).ret
    have hintsU_eq : intsU = B_lo.map (fun b ↦ (lineAboveUpperEnvM envU (b.1, -b.2)).ret) := by
      dsimp only [intsU]; rw [ret_queryLinesAboveEnvM, hbDual_eq, List.map_map]; rfl
    set intsU_lt := (mapListM (intersectInterval ⟨.negInf, .openLt a₂⟩) intsU).ret
    have hintsU_lt_eq : intsU_lt = B_lo.map (fun b ↦
        intersectInterval ⟨.negInf, .openLt a₂⟩ (lineAboveUpperEnvM envU (b.1, -b.2)).ret) := by
      dsimp only [intsU_lt]; rw [ret_mapListM, hintsU_eq, List.map_map]; rfl
    set resU_lt := (ply1DSweepM intsU_lt).ret
    have hspU_lt := ply1DSweepM_spec intsU_lt
    set xU_lt := if resU_lt.maxPoint < a₂ then resU_lt.maxPoint else a₂ - 1
    set yU_lt := (envU.evalM xU_lt).ret
    have hyU_lt : yU_lt = listMaxAff rDual xU_lt := by
      dsimp only [yU_lt]; rw [envU.evalM_ret hvU, hmaxU]
    set capU_lt := if resU_lt.maxPoint < a₂ then resU_lt.maxPly else 0
    set candS1 : NVWedgeCand :=
      ⟨xU_lt, -yU_lt, a₂, c₂, by dsimp only [xU_lt]; split_ifs with h <;> linarith, .south, capU_lt⟩
    set intsU_gt := (mapListM (intersectInterval ⟨.openGt a₂, .posInf⟩) intsU).ret
    have hintsU_gt_eq : intsU_gt = B_lo.map (fun b ↦
        intersectInterval ⟨.openGt a₂, .posInf⟩ (lineAboveUpperEnvM envU (b.1, -b.2)).ret) := by
      dsimp only [intsU_gt]; rw [ret_mapListM, hintsU_eq, List.map_map]; rfl
    set resU_gt := (ply1DSweepM intsU_gt).ret
    have hspU_gt := ply1DSweepM_spec intsU_gt
    set xU_gt := if a₂ < resU_gt.maxPoint then resU_gt.maxPoint else a₂ + 1
    set yU_gt := (envU.evalM xU_gt).ret
    have hyU_gt : yU_gt = listMaxAff rDual xU_gt := by
      dsimp only [yU_gt]; rw [envU.evalM_ret hvU, hmaxU]
    set capU_gt := if a₂ < resU_gt.maxPoint then resU_gt.maxPly else 0
    set candS2 : NVWedgeCand :=
      ⟨a₂, c₂, xU_gt, -yU_gt, by dsimp only [xU_gt]; split_ifs with h <;> linarith, .south, capU_gt⟩
    -- Prove validity (`kR = 0` and `cap ≤ |B ∩ W|`) for all 4 candidates!
    have hkR_L : ∀ x : ℝ, ∀ r ∈ R.toFinset, r.2 < a₂ * r.1 + c₂ →
        ¬ (x * r.1 + listMaxAff rRefl x < r.2) := fun x r hr hlo hgt ↦ by
      have hrm : r ∈ R_lo := (hRlo_fin r).mpr ⟨List.mem_toFinset.mp hr, hlo⟩
      have hle := le_listMaxAff (ls := rRefl) (hrRefl_eq ▸ List.mem_map.mpr ⟨r, hrm, rfl⟩) x
      simp only [affEval_eq_mul_add, neg_mul] at hle; linarith [mul_comm r.1 x]
    have hkR_U : ∀ x : ℝ, ∀ r ∈ R.toFinset, r.2 < a₂ * r.1 + c₂ →
        ¬ (r.2 < x * r.1 - listMaxAff rDual x) := fun x r hr hlo hlt ↦ by
      have hrm : r ∈ R_lo := (hRlo_fin r).mpr ⟨List.mem_toFinset.mp hr, hlo⟩
      have hle := le_listMaxAff (ls := rDual) (hrDual_eq ▸ List.mem_map.mpr ⟨r, hrm, rfl⟩) x
      simp only [affEval_eq_mul_add] at hle; linarith [mul_comm r.1 x]
    have hcandE_ok : kR R.toFinset candE.toWedge.region = 0 ∧
        candE.cap ≤ (B.toFinset.filter (fun b ↦ decProp (b ∈ candE.toWedge.region))).card := by
      refine ⟨?_, ?_⟩
      · rw [kR_eq_zero_iff]; intro r hr hmem
        rw [SingleWedge.interior_region] at hmem
        simp only [candE, NVWedgeCand.toWedge, Set.mem_inter_iff, Line.openUpperHalf_nonVert,
          Line.openLowerHalf_nonVert, Set.mem_ofPred_eq, hyL_lt] at hmem
        exact hkR_L xL_lt r hr hmem.2 hmem.1
      · dsimp only [candE, capL_lt]; split_ifs with hlt
        · have hx_eq : xL_lt = resL_lt.maxPoint := by simp [xL_lt, hlt]
          have hply_eq : resL_lt.maxPly = ply1D intsL_lt resL_lt.maxPoint := hspL_lt.2.1
          rw [hply_eq, hintsL_lt_eq, ply1D_map_eq_card hBlo_nd]
          apply Finset.card_le_card; rw [Finset.subset_iff]; intro b hb
          rw [Finset.mem_filter] at hb ⊢
          simp only [decProp_eq_true, mem_intersectInterval_iff,
            lineAboveUpperEnvM_spec hvL, hmaxL, affEval_eq_mul_add, neg_mul] at hb ⊢
          have hb' := (hBlo_fin b).mp hb.1
          refine ⟨hb'.1, ?_⟩
          simp only [NVWedgeCand.toWedge, SingleWedge.region_east, eastRegion_eq_inter,
            Set.mem_inter_iff,
            Line.upperHalf_nonVert, Line.lowerHalf_nonVert, Set.mem_ofPred_eq, hyL_lt, hx_eq]
          exact ⟨by linarith [hb.2.2, mul_comm b.1 resL_lt.maxPoint], hb'.2⟩
        · exact Nat.zero_le _
    have hcandW_ok : kR R.toFinset candW.toWedge.region = 0 ∧
        candW.cap ≤ (B.toFinset.filter (fun b ↦ decProp (b ∈ candW.toWedge.region))).card := by
      refine ⟨?_, ?_⟩
      · rw [kR_eq_zero_iff]; intro r hr hmem
        rw [SingleWedge.interior_region] at hmem
        simp only [candW, NVWedgeCand.toWedge, Set.mem_inter_iff, Line.openUpperHalf_nonVert,
          Line.openLowerHalf_nonVert, Set.mem_ofPred_eq, hyL_gt] at hmem
        exact hkR_L xL_gt r hr hmem.1 hmem.2
      · dsimp only [candW, capL_gt]; split_ifs with hgt
        · have hx_eq : xL_gt = resL_gt.maxPoint := by simp [xL_gt, hgt]
          have hply_eq : resL_gt.maxPly = ply1D intsL_gt resL_gt.maxPoint := hspL_gt.2.1
          rw [hply_eq, hintsL_gt_eq, ply1D_map_eq_card hBlo_nd]
          apply Finset.card_le_card; rw [Finset.subset_iff]; intro b hb
          rw [Finset.mem_filter] at hb ⊢
          simp only [decProp_eq_true, mem_intersectInterval_iff,
            lineAboveUpperEnvM_spec hvL, hmaxL, affEval_eq_mul_add, neg_mul] at hb ⊢
          have hb' := (hBlo_fin b).mp hb.1
          refine ⟨hb'.1, ?_⟩
          simp only [NVWedgeCand.toWedge, SingleWedge.region_west, westRegion_eq_inter,
            Set.mem_inter_iff,
            Line.upperHalf_nonVert, Line.lowerHalf_nonVert, Set.mem_ofPred_eq, hyL_gt, hx_eq]
          exact ⟨hb'.2, by linarith [hb.2.2, mul_comm b.1 resL_gt.maxPoint]⟩
        · exact Nat.zero_le _
    have hcandS1_ok : kR R.toFinset candS1.toWedge.region = 0 ∧
        candS1.cap ≤ (B.toFinset.filter (fun b ↦ decProp (b ∈ candS1.toWedge.region))).card := by
      refine ⟨?_, ?_⟩
      · rw [kR_eq_zero_iff]; intro r hr hmem
        rw [SingleWedge.interior_region] at hmem
        simp only [candS1, NVWedgeCand.toWedge, Set.mem_inter_iff, Line.openLowerHalf_nonVert,
          Set.mem_ofPred_eq, hyU_lt] at hmem
        exact hkR_U xU_lt r hr hmem.2 (by linarith [hmem.1])
      · dsimp only [candS1, capU_lt]; split_ifs with hlt
        · have hx_eq : xU_lt = resU_lt.maxPoint := by simp [xU_lt, hlt]
          have hply_eq : resU_lt.maxPly = ply1D intsU_lt resU_lt.maxPoint := hspU_lt.2.1
          rw [hply_eq, hintsU_lt_eq, ply1D_map_eq_card hBlo_nd]
          apply Finset.card_le_card; rw [Finset.subset_iff]; intro b hb
          rw [Finset.mem_filter] at hb ⊢
          simp only [decProp_eq_true, mem_intersectInterval_iff,
            lineAboveUpperEnvM_spec hvU, hmaxU, affEval_eq_mul_add] at hb ⊢
          have hb' := (hBlo_fin b).mp hb.1
          refine ⟨hb'.1, ?_⟩
          simp only [NVWedgeCand.toWedge, SingleWedge.region_south, southRegion_eq_inter,
            Set.mem_inter_iff,
            Line.lowerHalf_nonVert, Set.mem_ofPred_eq, hyU_lt, hx_eq]
          exact ⟨by linarith [hb.2.2, mul_comm b.1 resU_lt.maxPoint], hb'.2⟩
        · exact Nat.zero_le _
    have hcandS2_ok : kR R.toFinset candS2.toWedge.region = 0 ∧
        candS2.cap ≤ (B.toFinset.filter (fun b ↦ decProp (b ∈ candS2.toWedge.region))).card := by
      refine ⟨?_, ?_⟩
      · rw [kR_eq_zero_iff]; intro r hr hmem
        rw [SingleWedge.interior_region] at hmem
        simp only [candS2, NVWedgeCand.toWedge, Set.mem_inter_iff, Line.openLowerHalf_nonVert,
          Set.mem_ofPred_eq, hyU_gt] at hmem
        exact hkR_U xU_gt r hr hmem.1 (by linarith [hmem.2])
      · dsimp only [candS2, capU_gt]; split_ifs with hgt
        · have hx_eq : xU_gt = resU_gt.maxPoint := by simp [xU_gt, hgt]
          have hply_eq : resU_gt.maxPly = ply1D intsU_gt resU_gt.maxPoint := hspU_gt.2.1
          rw [hply_eq, hintsU_gt_eq, ply1D_map_eq_card hBlo_nd]
          apply Finset.card_le_card; rw [Finset.subset_iff]; intro b hb
          rw [Finset.mem_filter] at hb ⊢
          simp only [decProp_eq_true, mem_intersectInterval_iff,
            lineAboveUpperEnvM_spec hvU, hmaxU, affEval_eq_mul_add] at hb ⊢
          have hb' := (hBlo_fin b).mp hb.1
          refine ⟨hb'.1, ?_⟩
          simp only [NVWedgeCand.toWedge, SingleWedge.region_south, southRegion_eq_inter,
            Set.mem_inter_iff,
            Line.lowerHalf_nonVert, Set.mem_ofPred_eq, hyU_gt, hx_eq]
          exact ⟨hb'.2, by linarith [hb.2.2, mul_comm b.1 resU_gt.maxPoint]⟩
        · exact Nat.zero_le _
    -- Prove optimality against any feasible `(a₁, c₁, s₁)` with `a₁ ≠ a₂`!
    have hopt_any : ∀ (a₁ c₁ : ℝ) (hne : a₁ ≠ a₂) (s₁ : HalfSide),
        let reg := (match s₁ with | .upper => (Line.nonVert a₁ c₁).upperHalf
                                  | .lower => (Line.nonVert a₁ c₁).lowerHalf) ∩
                   (Line.nonVert a₂ c₂).lowerHalf
        kR R.toFinset reg = 0 →
        (B.toFinset.filter (fun b ↦ decProp (b ∈ reg))).card ≤
          max (max candE.cap candW.cap) (max candS1.cap candS2.cap) := by
      intro a₁ c₁ hne s₁ reg hkR0
      rw [kR_eq_zero_iff] at hkR0
      cases s₁ with
      | upper =>
        have hLle : listMaxAff rRefl a₁ ≤ c₁ := by
          rw [listMaxAff_le_iff hrRefl_ne]; intro l hl
          rw [hrRefl_eq] at hl
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
          have hr' := (hRlo_fin r).mp hr
          have hnot := hkR0 r (List.mem_toFinset.mpr hr'.1)
          rw [hreg_int (.nonVert a₁ c₁) .upper] at hnot
          simp only [Set.mem_inter_iff, Line.openUpperHalf_nonVert, Line.openLowerHalf_nonVert,
            Set.mem_ofPred_eq, not_and_or, not_lt] at hnot
          have hle := hnot.resolve_right (not_le.mpr hr'.2)
          simp only [affEval_eq_mul_add, neg_mul]; linarith [mul_comm r.1 a₁]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hply_ge : (B.toFinset.filter (fun b ↦ decProp (b ∈ reg))).card ≤
              ply1D intsL_lt a₁ := by
            rw [hintsL_lt_eq, ply1D_map_eq_card hBlo_nd]
            apply Finset.card_le_card; rw [Finset.subset_iff]; intro b hb
            rw [Finset.mem_filter] at hb ⊢
            rw [decProp_eq_true, mem_intersectInterval_iff, lineAboveUpperEnvM_spec hvL, hmaxL]
            simp only [decProp_eq_true, reg, Set.mem_inter_iff, Line.upperHalf_nonVert,
              Line.lowerHalf_nonVert,
              Set.mem_ofPred_eq] at hb
            refine ⟨(hBlo_fin b).mpr ⟨hb.1, hb.2.2⟩, ⟨trivial, hlt⟩, ?_⟩
            simp only [affEval_eq_mul_add, neg_mul]; linarith [hb.2.1, mul_comm b.1 a₁]
          have hmax_ge : ply1D intsL_lt a₁ ≤ resL_lt.maxPly := by
            rw [hspL_lt.2.1]; exact hspL_lt.2.2.2 a₁
          have hcap_ge : ply1D intsL_lt a₁ ≤ candE.cap := by
            dsimp only [candE, capL_lt]; split_ifs with hmp
            · exact hmax_ge
            · by_cases hpos : 0 < resL_lt.maxPly
              · exfalso
                have hply_eq : resL_lt.maxPly = ply1D intsL_lt resL_lt.maxPoint := hspL_lt.2.1
                rw [hply_eq, hintsL_lt_eq, ply1D_map_eq_card hBlo_nd] at hpos
                obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
                rw [Finset.mem_filter, decProp_eq_true, mem_intersectInterval_iff] at hb
                exact hmp hb.2.1.2
              · omega
          exact le_trans (le_trans hply_ge hcap_ge)
            (le_trans (le_max_left _ _) (le_max_left _ _))
        · have hply_ge : (B.toFinset.filter (fun b ↦ decProp (b ∈ reg))).card ≤
              ply1D intsL_gt a₁ := by
            rw [hintsL_gt_eq, ply1D_map_eq_card hBlo_nd]
            apply Finset.card_le_card; rw [Finset.subset_iff]; intro b hb
            rw [Finset.mem_filter] at hb ⊢
            rw [decProp_eq_true, mem_intersectInterval_iff, lineAboveUpperEnvM_spec hvL, hmaxL]
            simp only [decProp_eq_true, reg, Set.mem_inter_iff, Line.upperHalf_nonVert,
              Line.lowerHalf_nonVert,
              Set.mem_ofPred_eq] at hb
            refine ⟨(hBlo_fin b).mpr ⟨hb.1, hb.2.2⟩, ⟨hgt, trivial⟩, ?_⟩
            simp only [affEval_eq_mul_add, neg_mul]; linarith [hb.2.1, mul_comm b.1 a₁]
          have hmax_ge : ply1D intsL_gt a₁ ≤ resL_gt.maxPly := by
            rw [hspL_gt.2.1]; exact hspL_gt.2.2.2 a₁
          have hcap_ge : ply1D intsL_gt a₁ ≤ candW.cap := by
            dsimp only [candW, capL_gt]; split_ifs with hmp
            · exact hmax_ge
            · by_cases hpos : 0 < resL_gt.maxPly
              · exfalso
                have hply_eq : resL_gt.maxPly = ply1D intsL_gt resL_gt.maxPoint := hspL_gt.2.1
                rw [hply_eq, hintsL_gt_eq, ply1D_map_eq_card hBlo_nd] at hpos
                obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
                rw [Finset.mem_filter, decProp_eq_true, mem_intersectInterval_iff] at hb
                exact hmp hb.2.1.1
              · omega
          exact le_trans (le_trans hply_ge hcap_ge)
            (le_trans (le_max_right _ _) (le_max_left _ _))
      | lower =>
        have hUle : listMaxAff rDual a₁ ≤ -c₁ := by
          rw [listMaxAff_le_iff hrDual_ne]; intro l hl
          rw [hrDual_eq] at hl
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
          have hr' := (hRlo_fin r).mp hr
          have hnot := hkR0 r (List.mem_toFinset.mpr hr'.1)
          rw [hreg_int (.nonVert a₁ c₁) .lower] at hnot
          simp only [Set.mem_inter_iff, Line.openLowerHalf_nonVert, Set.mem_ofPred_eq,
            not_and_or, not_lt] at hnot
          have hle := hnot.resolve_right (not_le.mpr hr'.2)
          simp only [affEval_eq_mul_add]; linarith [mul_comm r.1 a₁]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hply_ge : (B.toFinset.filter (fun b ↦ decProp (b ∈ reg))).card ≤
              ply1D intsU_lt a₁ := by
            rw [hintsU_lt_eq, ply1D_map_eq_card hBlo_nd]
            apply Finset.card_le_card; rw [Finset.subset_iff]; intro b hb
            rw [Finset.mem_filter] at hb ⊢
            rw [decProp_eq_true, mem_intersectInterval_iff, lineAboveUpperEnvM_spec hvU, hmaxU]
            simp only [decProp_eq_true, reg, Set.mem_inter_iff, Line.lowerHalf_nonVert,
              Set.mem_ofPred_eq] at hb
            refine ⟨(hBlo_fin b).mpr ⟨hb.1, hb.2.2⟩, ⟨trivial, hlt⟩, ?_⟩
            simp only [affEval_eq_mul_add]; linarith [hb.2.1, mul_comm b.1 a₁]
          have hmax_ge : ply1D intsU_lt a₁ ≤ resU_lt.maxPly := by
            rw [hspU_lt.2.1]; exact hspU_lt.2.2.2 a₁
          have hcap_ge : ply1D intsU_lt a₁ ≤ candS1.cap := by
            dsimp only [candS1, capU_lt]; split_ifs with hmp
            · exact hmax_ge
            · by_cases hpos : 0 < resU_lt.maxPly
              · exfalso
                have hply_eq : resU_lt.maxPly = ply1D intsU_lt resU_lt.maxPoint := hspU_lt.2.1
                rw [hply_eq, hintsU_lt_eq, ply1D_map_eq_card hBlo_nd] at hpos
                obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
                rw [Finset.mem_filter, decProp_eq_true, mem_intersectInterval_iff] at hb
                exact hmp hb.2.1.2
              · omega
          exact le_trans (le_trans hply_ge hcap_ge)
            (le_trans (le_max_left _ _) (le_max_right _ _))
        · have hply_ge : (B.toFinset.filter (fun b ↦ decProp (b ∈ reg))).card ≤
              ply1D intsU_gt a₁ := by
            rw [hintsU_gt_eq, ply1D_map_eq_card hBlo_nd]
            apply Finset.card_le_card; rw [Finset.subset_iff]; intro b hb
            rw [Finset.mem_filter] at hb ⊢
            rw [decProp_eq_true, mem_intersectInterval_iff, lineAboveUpperEnvM_spec hvU, hmaxU]
            simp only [decProp_eq_true, reg, Set.mem_inter_iff, Line.lowerHalf_nonVert,
              Set.mem_ofPred_eq] at hb
            refine ⟨(hBlo_fin b).mpr ⟨hb.1, hb.2.2⟩, ⟨hgt, trivial⟩, ?_⟩
            simp only [affEval_eq_mul_add]; linarith [hb.2.1, mul_comm b.1 a₁]
          have hmax_ge : ply1D intsU_gt a₁ ≤ resU_gt.maxPly := by
            rw [hspU_gt.2.1]; exact hspU_gt.2.2.2 a₁
          have hcap_ge : ply1D intsU_gt a₁ ≤ candS2.cap := by
            dsimp only [candS2, capU_gt]; split_ifs with hmp
            · exact hmax_ge
            · by_cases hpos : 0 < resU_gt.maxPly
              · exfalso
                have hply_eq : resU_gt.maxPly = ply1D intsU_gt resU_gt.maxPoint := hspU_gt.2.1
                rw [hply_eq, hintsU_gt_eq, ply1D_map_eq_card hBlo_nd] at hpos
                obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
                rw [Finset.mem_filter, decProp_eq_true, mem_intersectInterval_iff] at hb
                exact hmp hb.2.1.1
              · omega
          exact le_trans (le_trans hply_ge hcap_ge)
            (le_trans (le_max_right _ _) (le_max_right _ _))
    -- Connect return value and time of `bestNVWedgeBelowLineM`!
    set best1 := if candW.cap ≤ candE.cap then candE else candW
    set best2 := if candS2.cap ≤ candS1.cap then candS1 else candS2
    set bestAll := if best2.cap ≤ best1.cap then best1 else best2
    have hret_eq : (bestNVWedgeBelowLineM B R a₂ c₂).ret = bestAll := by
      unfold bestNVWedgeBelowLineM
      simp only [TimeM.ret_bind]
      change (bestNVWedgeBelowAuxM B_lo a₂ c₂ R_lo).ret = bestAll
      rw [hRlo_cases, bestNVWedgeBelowAuxM, ← hRlo_cases]
      unfold bestNVWedgeBelowNonemptyM; simp only [TimeM.ret_bind, TimeM.ret_pure]; rfl
    have hbest_cap : bestAll.cap = max (max candE.cap candW.cap) (max candS1.cap candS2.cap) := by
      dsimp only [bestAll, best1, best2]; split_ifs <;> omega
    have hbest_ok : kR R.toFinset bestAll.toWedge.region = 0 ∧
        bestAll.cap ≤ (B.toFinset.filter (fun b ↦ decProp (b ∈ bestAll.toWedge.region))).card := by
      dsimp only [bestAll, best1, best2]
      split_ifs <;> assumption
    refine ⟨by rw [hret_eq]; exact hbest_ok.1, by rw [hret_eq]; exact hbest_ok.2,
      fun a₁ c₁ hne s₁ hkR0 ↦ by rw [hret_eq, hbest_cap]; exact hopt_any a₁ c₁ hne s₁ hkR0, ?_⟩
    -- Time bound `≤ 180 * (n + 1) * (L + 1)`!
    have htime_eq : (bestNVWedgeBelowLineM B R a₂ c₂).time =
        B.length + R.length +
        (reflectedDualLinesM R_lo).time + (buildUpperEnvM rRefl).time +
        (reflectedDualLinesM B_lo).time + (queryLinesAboveEnvM envL bRefl).time +
        (mapListM (intersectInterval ⟨.negInf, .openLt a₂⟩) intsL).time +
        (ply1DSweepM intsL_lt).time + (envL.evalM xL_lt).time +
        (mapListM (intersectInterval ⟨.openGt a₂, .posInf⟩) intsL).time +
        (ply1DSweepM intsL_gt).time + (envL.evalM xL_gt).time +
        (dualLinesM R_lo).time + (buildUpperEnvM rDual).time +
        (dualLinesM B_lo).time + (queryLinesAboveEnvM envU bDual).time +
        (mapListM (intersectInterval ⟨.negInf, .openLt a₂⟩) intsU).time +
        (ply1DSweepM intsU_lt).time + (envU.evalM xU_lt).time +
        (mapListM (intersectInterval ⟨.openGt a₂, .posInf⟩) intsU).time +
        (ply1DSweepM intsU_gt).time + (envU.evalM xU_gt).time + 1 := by
      unfold bestNVWedgeBelowLineM
      simp only [TimeM.time_bind, time_filterListM]
      change B.length + (R.length + (bestNVWedgeBelowAuxM B_lo a₂ c₂ R_lo).time) = _
      rw [hRlo_cases, bestNVWedgeBelowAuxM, ← hRlo_cases]
      unfold bestNVWedgeBelowNonemptyM
      simp only [TimeM.time_bind, time_tick1, TimeM.time_pure, add_zero]
      ring
    rw [htime_eq]
    have ht_rR := time_reflectedDualLinesM R_lo
    have ht_bR := time_reflectedDualLinesM B_lo
    have ht_rD := time_dualLinesM R_lo
    have ht_bD := time_dualLinesM B_lo
    have ht_envL := buildUpperEnvM_time_le rRefl
    have ht_envU := buildUpperEnvM_time_le rDual
    have ht_qL := time_queryLinesAboveEnvM_le hvL bRefl
    have ht_qU := time_queryLinesAboveEnvM_le hvU bDual
    have ht_m1 := time_mapListM (intersectInterval ⟨.negInf, .openLt a₂⟩) intsL
    have ht_m2 := time_mapListM (intersectInterval ⟨.openGt a₂, .posInf⟩) intsL
    have ht_m3 := time_mapListM (intersectInterval ⟨.negInf, .openLt a₂⟩) intsU
    have ht_m4 := time_mapListM (intersectInterval ⟨.openGt a₂, .posInf⟩) intsU
    have ht_p1 := ply1DSweepM_time_le intsL_lt
    have ht_p2 := ply1DSweepM_time_le intsL_gt
    have ht_p3 := ply1DSweepM_time_le intsU_lt
    have ht_p4 := ply1DSweepM_time_le intsU_gt
    have ht_e1 := envL.evalM_time_le xL_lt
    have ht_e2 := envL.evalM_time_le xL_gt
    have ht_e3 := envU.evalM_time_le xU_lt
    have ht_e4 := envU.evalM_time_le xU_gt
    have hrR_len : rRefl.length ≤ n := by rw [hrRefl_eq, List.length_map]; exact hRlo_len
    have hrD_len : rDual.length ≤ n := by rw [hrDual_eq, List.length_map]; exact hRlo_len
    have hbR_len : bRefl.length ≤ n := by rw [hbRefl_eq, List.length_map]; exact hBlo_len
    have hbD_len : bDual.length ≤ n := by rw [hbDual_eq, List.length_map]; exact hBlo_len
    have hiL_len : intsL.length ≤ n := by rw [hintsL_eq, List.length_map]; exact hBlo_len
    have hiU_len : intsU.length ≤ n := by rw [hintsU_eq, List.length_map]; exact hBlo_len
    have hi1_len : intsL_lt.length ≤ n := by rw [hintsL_lt_eq, List.length_map]; exact hBlo_len
    have hi2_len : intsL_gt.length ≤ n := by rw [hintsL_gt_eq, List.length_map]; exact hBlo_len
    have hi3_len : intsU_lt.length ≤ n := by rw [hintsU_lt_eq, List.length_map]; exact hBlo_len
    have hi4_len : intsU_gt.length ≤ n := by rw [hintsU_gt_eq, List.length_map]; exact hBlo_len
    have henvL_sz : envL.lines.size ≤ 2 * n :=
      le_trans (buildUpperEnvM_lines_size_le rRefl) (by omega)
    have henvU_sz : envU.lines.size ≤ 2 * n :=
      le_trans (buildUpperEnvM_lines_size_le rDual) (by omega)
    set L := Nat.clog 2 (2 * n + 1)
    have hlog_rR : Nat.clog 2 rRefl.length ≤ L := Nat.clog_mono_right 2 (by omega)
    have hlog_rD : Nat.clog 2 rDual.length ≤ L := Nat.clog_mono_right 2 (by omega)
    have hlog_eL : Nat.log 2 envL.lines.size ≤ L :=
      le_trans (Nat.log_le_clog 2 _) (Nat.clog_mono_right 2 (by omega))
    have hlog_eU : Nat.log 2 envU.lines.size ≤ L :=
      le_trans (Nat.log_le_clog 2 _) (Nat.clog_mono_right 2 (by omega))
    have hlog_brL : Nat.log 2 envL.breaks.size ≤ L :=
      le_trans (Nat.log_mono_right (by have := hvL.breaks_size; omega)) hlog_eL
    have hlog_brU : Nat.log 2 envU.breaks.size ≤ L :=
      le_trans (Nat.log_mono_right (by have := hvU.breaks_size; omega)) hlog_eU
    have hlog_i1 : Nat.clog 2 (2 * intsL_lt.length + 1) ≤ L := Nat.clog_mono_right 2 (by omega)
    have hlog_i2 : Nat.clog 2 (2 * intsL_gt.length + 1) ≤ L := Nat.clog_mono_right 2 (by omega)
    have hlog_i3 : Nat.clog 2 (2 * intsU_lt.length + 1) ≤ L := Nat.clog_mono_right 2 (by omega)
    have hlog_i4 : Nat.clog 2 (2 * intsU_gt.length + 1) ≤ L := Nat.clog_mono_right 2 (by omega)
    have hm_rR : rRefl.length * Nat.clog 2 rRefl.length ≤ n * L := Nat.mul_le_mul hrR_len hlog_rR
    have hm_rD : rDual.length * Nat.clog 2 rDual.length ≤ n * L := Nat.mul_le_mul hrD_len hlog_rD
    have hm_qL : bRefl.length * (3 * Nat.log 2 envL.lines.size + 10) ≤ 3 * (n * L) + 10 * n := by
      calc bRefl.length * (3 * Nat.log 2 envL.lines.size + 10)
          ≤ n * (3 * L + 10) := Nat.mul_le_mul hbR_len (by omega)
        _ = 3 * (n * L) + 10 * n := by ring
    have hm_qU : bDual.length * (3 * Nat.log 2 envU.lines.size + 10) ≤ 3 * (n * L) + 10 * n := by
      calc bDual.length * (3 * Nat.log 2 envU.lines.size + 10)
          ≤ n * (3 * L + 10) := Nat.mul_le_mul hbD_len (by omega)
        _ = 3 * (n * L) + 10 * n := by ring
    have hm_p : ∀ m : ℕ, m ≤ n → Nat.clog 2 (2 * m + 1) ≤ L →
        4 * (m + 1) * (Nat.clog 2 (2 * m + 1) + 7) ≤ 4 * (n * L) + 28 * n + 4 * L + 28 := by
      intro m hmn hml
      calc 4 * (m + 1) * (Nat.clog 2 (2 * m + 1) + 7)
          ≤ 4 * (n + 1) * (L + 7) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * (n * L) + 28 * n + 4 * L + 28 := by ring
    have hp1' := le_trans ht_p1 (hm_p intsL_lt.length hi1_len hlog_i1)
    have hp2' := le_trans ht_p2 (hm_p intsL_gt.length hi2_len hlog_i2)
    have hp3' := le_trans ht_p3 (hm_p intsU_lt.length hi3_len hlog_i3)
    have hp4' := le_trans ht_p4 (hm_p intsU_gt.length hi4_len hlog_i4)
    have hexp : 180 * (n + 1) * (L + 1) = 180 * (n * L) + 180 * n + 180 * L + 180 := by ring
    rw [hexp]; omega

/-- Fixed-line solver over BOTH sides of `ℓ₂ = .nonVert a₂ c₂`, using precomputed `B_ref, R_ref`
(vertical reflections of `B, R`) in `O(n log n)` time. -/
private noncomputable def bestNVWedgeForLineM (B R B_ref R_ref : List (ℝ × ℝ)) (a₂ c₂ : ℝ) :
    TimeM ℕ NVWedgeCand := do
  let cLo ← bestNVWedgeBelowLineM B R a₂ c₂
  let cUpRef ← bestNVWedgeBelowLineM B_ref R_ref (-a₂) (-c₂)
  let cUp := cUpRef.reflectY
  tick1
  if cUp.cap ≤ cLo.cap then pure cLo else pure cUp

private noncomputable def scanRedListM (B R B_ref R_ref : List (ℝ × ℝ)) (b₂ : ℝ × ℝ) :
    List (ℝ × ℝ) → NVWedgeCand → TimeM ℕ NVWedgeCand
  | [], best => pure best
  | r₂ :: rest, best => do
    let a₂ := (r₂.2 - b₂.2) / (r₂.1 - b₂.1)
    let c₂ := b₂.2 - a₂ * b₂.1
    let cand ← bestNVWedgeForLineM B R B_ref R_ref a₂ c₂
    tick1
    let best' := if cand.cap ≤ best.cap then best else cand
    scanRedListM B R B_ref R_ref b₂ rest best'

private noncomputable def scanBlueListM (B R B_ref R_ref : List (ℝ × ℝ)) :
    List (ℝ × ℝ) → List (ℝ × ℝ) → NVWedgeCand → TimeM ℕ NVWedgeCand
  | [], _, best => pure best
  | b₂ :: rest, rList, best => do
    let best' ← scanRedListM B R B_ref R_ref b₂ rList best
    scanBlueListM B R B_ref R_ref rest rList best'

/-- Algorithm for **Theorem 6.5 (`thm:single_wedge_blue_outliers`, `main.tex:861-864`)**:
computes a single wedge with zero red outliers (`kR = 0`) minimizing blue outliers `kB` in
`O(n³ log n)` time. -/
noncomputable def singleWedgeBlueOutliersM (B R : List (ℝ × ℝ)) : TimeM ℕ SingleWedge :=
  match B, R with
  | [], _ => do
    let M ← maxAbsSumPlusOneM R 0
    pure ⟨.nonVert (-1) M, .nonVert 1 M, WithBot.coe_lt_coe.mpr (by norm_num), .north⟩
  | _ :: _, [] => do
    let M ← maxAbsSumPlusOneM B 0
    pure ⟨.nonVert (-1) (-M), .nonVert 1 (-M), WithBot.coe_lt_coe.mpr (by norm_num), .north⟩
  | b₀ :: bRest, r₀ :: rRest => do
    let B' := b₀ :: bRest
    let R' := r₀ :: rRest
    let B_ref ← mapListM reflectY B'
    let R_ref ← mapListM reflectY R'
    let M ← maxAbsSumPlusOneM R' 0
    let init : NVWedgeCand := ⟨-1, M, 1, M, by norm_num, .north, 0⟩
    let best ← scanBlueListM B' R' B_ref R_ref B' R' init
    pure best.toWedge

private lemma bestNVWedgeForLineM_spec {n : ℕ} {B R : List (ℝ × ℝ)}
    (hBnd : B.Nodup) (hBn : B.length ≤ n) (hRn : R.length ≤ n) (a₂ c₂ : ℝ) :
    let res := bestNVWedgeForLineM B R (B.map reflectY) (R.map reflectY) a₂ c₂
    kR R.toFinset res.ret.toWedge.region = 0 ∧
    res.ret.cap ≤ (B.toFinset.filter (fun b ↦ decProp (b ∈ res.ret.toWedge.region))).card ∧
    (∀ W : SingleWedge, W.line1.IsNonVert → W.line2 = .nonVert a₂ c₂ →
      kR R.toFinset W.region = 0 →
      (B.toFinset.filter (fun b ↦ decProp (b ∈ W.region))).card ≤ res.ret.cap) ∧
    res.time ≤ 361 * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by
  have hBref_nd : (B.map reflectY).Nodup := hBnd.map reflectY_inj
  have hBref_len : (B.map reflectY).length ≤ n := by rw [List.length_map]; exact hBn
  have hRref_len : (R.map reflectY).length ≤ n := by rw [List.length_map]; exact hRn
  have hLo := bestNVWedgeBelowLineM_spec hBnd hBn hRn a₂ c₂
  have hUp := bestNVWedgeBelowLineM_spec hBref_nd hBref_len hRref_len (-a₂) (-c₂)
  set cLo := (bestNVWedgeBelowLineM B R a₂ c₂).ret
  set cUpRef := (bestNVWedgeBelowLineM (B.map reflectY) (R.map reflectY) (-a₂) (-c₂)).ret
  set cUp := cUpRef.reflectY
  have hcUp_kR : kR R.toFinset cUp.toWedge.region = 0 := by
    rw [NVWedgeCand.reflectY_toWedge, kR_reflectYNonVertWedge]; exact hUp.1
  have hcUp_cap : cUp.cap ≤
    (B.toFinset.filter (fun b ↦ decProp (b ∈ cUp.toWedge.region))).card := by
    have hsum1 := kB_add_mem_eq_card_of_isClosed (B := B.toFinset) cUp.toWedge.isClosed_region
    have hsum2 := kB_add_mem_eq_card_of_isClosed (B := (B.map reflectY).toFinset)
      cUpRef.toWedge.isClosed_region
    have hkB_eq : kB B.toFinset cUp.toWedge.region =
        kB (B.map reflectY).toFinset cUpRef.toWedge.region := by
      rw [NVWedgeCand.reflectY_toWedge, kB_reflectYNonVertWedge]; rfl
    have hcard_eq : (B.map reflectY).toFinset.card = B.toFinset.card := by
      have hm : (B.map reflectY).toFinset = B.toFinset.image reflectY := by ext q; simp
      rw [hm, Finset.card_image_of_injective _ reflectY_inj]
    have hcap2 : cUpRef.cap ≤
        ((B.map reflectY).toFinset.filter (fun b ↦ decProp (b ∈ cUpRef.toWedge.region))).card :=
      hUp.2.1
    have hcap_eq : cUp.cap = cUpRef.cap := rfl
    rw [hcap_eq]
    omega
  simp only [bestNVWedgeForLineM, TimeM.ret_bind, TimeM.time_bind, time_tick1]
  have hmax_all : ∀ W : SingleWedge, W.line1.IsNonVert → W.line2 = .nonVert a₂ c₂ →
      kR R.toFinset W.region = 0 →
      (B.toFinset.filter (fun b ↦ decProp (b ∈ W.region))).card ≤ max cLo.cap cUp.cap := by
    intro W hnv1 hl2 hkR0
    cases hl1 : W.line1 with
    | vert _ => simp [hl1] at hnv1
    | nonVert a₁ c₁ =>
      have hlt : a₁ < a₂ := by
        have := W.slope_lt; rw [hl1, hl2, Line.slopeVal_nonVert, Line.slopeVal_nonVert,
          WithBot.coe_lt_coe] at this
        exact this
      cases hd : W.dir with
      | east =>
        have hreg : W.region = (Line.nonVert a₁ c₁).upperHalf ∩ (Line.nonVert a₂ c₂).lowerHalf := by
          simp [SingleWedge.region_of_east, hd, eastRegion_eq_inter, hl1, hl2]
        rw [hreg] at hkR0 ⊢
        exact le_trans (hLo.2.2.1 a₁ c₁ (ne_of_lt hlt) .upper hkR0) (le_max_left _ _)
      | south =>
        have hreg : W.region = (Line.nonVert a₁ c₁).lowerHalf ∩ (Line.nonVert a₂ c₂).lowerHalf := by
          simp [SingleWedge.region_of_south, hd, southRegion_eq_inter, hl1, hl2]
        rw [hreg] at hkR0 ⊢
        exact le_trans (hLo.2.2.1 a₁ c₁ (ne_of_lt hlt) .lower hkR0) (le_max_left _ _)
      | west =>
        -- Reflect across `y = 0`: `West(ℓ₁, ℓ₂)` maps to `(ρ ℓ₁)⁺ ∩ (ρ ℓ₂)⁻`!
        let Wref := reflectYNonVertWedge a₁ c₁ a₂ c₂ hlt .west
        have hW_eq : W = ⟨.nonVert a₁ c₁, .nonVert a₂ c₂, WithBot.coe_lt_coe.mpr hlt, .west⟩ := by
          ext <;> assumption
        have hkR_ref : kR (R.map reflectY).toFinset Wref.region = 0 := by
          rw [kR_eq_zero_iff] at hkR0 ⊢
          intro r hr hmem
          have hm : (R.map reflectY).toFinset = R.toFinset.image reflectY := by ext q; simp
          rw [hm] at hr
          obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hr
          apply hkR0 r₀ hr₀
          rw [hW_eq, SingleWedge.interior_region]
          rw [SingleWedge.interior_region] at hmem
          simp only [Wref, reflectYNonVertWedge, reflectYDir, reflectY, Set.mem_inter_iff,
            Line.openUpperHalf_nonVert, Line.openLowerHalf_nonVert, Set.mem_ofPred_eq,
              neg_mul] at hmem ⊢
          exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
        have hcard_eq : (B.toFinset.filter (fun b ↦ decProp (b ∈ W.region))).card =
            ((B.map reflectY).toFinset.filter (fun b ↦ decProp (b ∈ Wref.region))).card := by
          have hm : (B.map reflectY).toFinset = B.toFinset.image reflectY := by ext q; simp
          rw [hm]
          have himg : (B.toFinset.image reflectY).filter (fun b ↦ decProp (b ∈ Wref.region)) =
              (B.toFinset.filter (fun b ↦ decProp (b ∈ W.region))).image reflectY := by
            ext q; simp only [Finset.mem_filter, Finset.mem_image, decProp_eq_true]
            constructor
            · rintro ⟨⟨p, hp, rfl⟩, hmem⟩
              refine ⟨p, ⟨hp, ?_⟩, rfl⟩
              rw [hW_eq, SingleWedge.region_of_west rfl]
              rw [SingleWedge.region_of_west rfl] at hmem
              simp only [Wref, reflectYNonVertWedge, reflectY, westRegion_eq_inter,
                Set.mem_inter_iff, Line.upperHalf_nonVert, Line.lowerHalf_nonVert,
                Set.mem_ofPred_eq, neg_mul] at hmem ⊢
              exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
            · rintro ⟨p, ⟨hp, hmem⟩, rfl⟩
              refine ⟨⟨p, hp, rfl⟩, ?_⟩
              rw [hW_eq, SingleWedge.region_of_west rfl] at hmem
              rw [SingleWedge.region_of_west rfl]
              simp only [Wref, reflectYNonVertWedge, reflectY, westRegion_eq_inter,
                Set.mem_inter_iff, Line.upperHalf_nonVert, Line.lowerHalf_nonVert,
                Set.mem_ofPred_eq, neg_mul] at hmem ⊢
              exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
          rw [himg, Finset.card_image_of_injective _ reflectY_inj]
        have hreg_ref : Wref.region =
            (Line.nonVert (-a₁) (-c₁)).upperHalf ∩ (Line.nonVert (-a₂) (-c₂)).lowerHalf := by
          rw [SingleWedge.region_of_west rfl, westRegion_eq_inter, Set.inter_comm]; rfl
        rw [hreg_ref] at hkR_ref
        rw [hcard_eq, hreg_ref]
        have hbound := hUp.2.2.1 (-a₁) (-c₁) (by linarith) .upper hkR_ref
        exact le_trans hbound (le_max_right _ _)
      | north =>
        let Wref := reflectYNonVertWedge a₁ c₁ a₂ c₂ hlt .north
        have hW_eq : W = ⟨.nonVert a₁ c₁, .nonVert a₂ c₂, WithBot.coe_lt_coe.mpr hlt, .north⟩ := by
          ext <;> assumption
        have hkR_ref : kR (R.map reflectY).toFinset Wref.region = 0 := by
          rw [kR_eq_zero_iff] at hkR0 ⊢
          intro r hr hmem
          have hm : (R.map reflectY).toFinset = R.toFinset.image reflectY := by ext q; simp
          rw [hm] at hr
          obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hr
          apply hkR0 r₀ hr₀
          rw [hW_eq, SingleWedge.interior_region]
          rw [SingleWedge.interior_region] at hmem
          simp only [Wref, reflectYNonVertWedge, reflectYDir, reflectY, Set.mem_inter_iff,
            Line.openUpperHalf_nonVert, Line.openLowerHalf_nonVert, Set.mem_ofPred_eq,
              neg_mul] at hmem ⊢
          exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
        have hcard_eq : (B.toFinset.filter (fun b ↦ decProp (b ∈ W.region))).card =
            ((B.map reflectY).toFinset.filter (fun b ↦ decProp (b ∈ Wref.region))).card := by
          have hm : (B.map reflectY).toFinset = B.toFinset.image reflectY := by ext q; simp
          rw [hm]
          have himg : (B.toFinset.image reflectY).filter (fun b ↦ decProp (b ∈ Wref.region)) =
              (B.toFinset.filter (fun b ↦ decProp (b ∈ W.region))).image reflectY := by
            ext q; simp only [Finset.mem_filter, Finset.mem_image, decProp_eq_true]
            constructor
            · rintro ⟨⟨p, hp, rfl⟩, hmem⟩
              refine ⟨p, ⟨hp, ?_⟩, rfl⟩
              rw [hW_eq, SingleWedge.region_of_north rfl]
              rw [SingleWedge.region_of_south rfl] at hmem
              simp only [Wref, reflectYNonVertWedge, reflectY, northRegion_eq_inter,
                southRegion_eq_inter, Set.mem_inter_iff, Line.upperHalf_nonVert,
                Line.lowerHalf_nonVert, Set.mem_ofPred_eq, neg_mul] at hmem ⊢
              exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
            · rintro ⟨p, ⟨hp, hmem⟩, rfl⟩
              refine ⟨⟨p, hp, rfl⟩, ?_⟩
              rw [hW_eq, SingleWedge.region_of_north rfl] at hmem
              rw [SingleWedge.region_of_south rfl]
              simp only [Wref, reflectYNonVertWedge, reflectY, northRegion_eq_inter,
                southRegion_eq_inter, Set.mem_inter_iff, Line.upperHalf_nonVert,
                Line.lowerHalf_nonVert, Set.mem_ofPred_eq, neg_mul] at hmem ⊢
              exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
          rw [himg, Finset.card_image_of_injective _ reflectY_inj]
        have hreg_ref : Wref.region =
            (Line.nonVert (-a₁) (-c₁)).lowerHalf ∩ (Line.nonVert (-a₂) (-c₂)).lowerHalf := by
          rw [SingleWedge.region_of_south rfl, southRegion_eq_inter, Set.inter_comm]; rfl
        rw [hreg_ref] at hkR_ref
        rw [hcard_eq, hreg_ref]
        have hbound := hUp.2.2.1 (-a₁) (-c₁) (by linarith) .lower hkR_ref
        exact le_trans hbound (le_max_right _ _)
  split_ifs with hle
  · simp only [TimeM.ret_pure, TimeM.time_pure, add_zero]
    refine ⟨hLo.1, hLo.2.1, fun W h1 h2 h3 ↦ ?_, ?_⟩
    · have hm := hmax_all W h1 h2 h3
      have hmax_eq : max cLo.cap cUp.cap = cLo.cap := max_eq_left hle
      exact hmax_eq ▸ hm
    · have ht1 := hLo.2.2.2; have ht2 := hUp.2.2.2
      have hpos : 1 ≤ (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by nlinarith
      nlinarith
  · simp only [TimeM.ret_pure, TimeM.time_pure, add_zero]
    refine ⟨hcUp_kR, hcUp_cap, fun W h1 h2 h3 ↦ ?_, ?_⟩
    · have hm := hmax_all W h1 h2 h3
      have hmax_eq : max cLo.cap cUp.cap = cUp.cap := max_eq_right (le_of_lt (not_le.mp hle))
      exact hmax_eq ▸ hm
    · have ht1 := hLo.2.2.2; have ht2 := hUp.2.2.2
      have hpos : 1 ≤ (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by nlinarith
      nlinarith

private lemma scanRedListM_spec {n : ℕ} {B R : List (ℝ × ℝ)}
    (hBnd : B.Nodup) (hBn : B.length ≤ n) (hRn : R.length ≤ n)
    (b₂ : ℝ × ℝ) (rs : List (ℝ × ℝ)) (best : NVWedgeCand)
    (hbest_kR : kR R.toFinset best.toWedge.region = 0)
    (hbest_cap : best.cap ≤ (B.toFinset.filter (fun b ↦ decProp (b ∈ best.toWedge.region))).card) :
    let res := scanRedListM B R (B.map reflectY) (R.map reflectY) b₂ rs best
    kR R.toFinset res.ret.toWedge.region = 0 ∧
    res.ret.cap ≤ (B.toFinset.filter (fun b ↦ decProp (b ∈ res.ret.toWedge.region))).card ∧
    best.cap ≤ res.ret.cap ∧
    (∀ r₂ ∈ rs, ∀ W : SingleWedge, W.line1.IsNonVert →
      W.line2 = .nonVert ((r₂.2 - b₂.2) / (r₂.1 - b₂.1))
        (b₂.2 - ((r₂.2 - b₂.2) / (r₂.1 - b₂.1)) * b₂.1) →
      kR R.toFinset W.region = 0 →
      (B.toFinset.filter (fun b ↦ decProp (b ∈ W.region))).card ≤ res.ret.cap) ∧
    res.time ≤ rs.length * (362 * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1)) := by
  induction rs generalizing best with
  | nil =>
    exact ⟨hbest_kR, hbest_cap, le_rfl, by simp, by simp [scanRedListM]⟩
  | cons r₂ rest ih =>
    simp only [scanRedListM, TimeM.ret_bind, TimeM.time_bind, time_tick1]
    set a₂ := (r₂.2 - b₂.2) / (r₂.1 - b₂.1)
    set c₂ := b₂.2 - a₂ * b₂.1
    have hcand := bestNVWedgeForLineM_spec hBnd hBn hRn a₂ c₂
    set cand := (bestNVWedgeForLineM B R (B.map reflectY) (R.map reflectY) a₂ c₂).ret
    set best' := if cand.cap ≤ best.cap then best else cand
    have hb'_kR : kR R.toFinset best'.toWedge.region = 0 := by
      dsimp only [best']; split_ifs
      · exact hbest_kR
      · exact hcand.1
    have hb'_cap : best'.cap ≤
        (B.toFinset.filter (fun b ↦ decProp (b ∈ best'.toWedge.region))).card := by
      dsimp only [best']; split_ifs
      · exact hbest_cap
      · exact hcand.2.1
    have hih := ih best' hb'_kR hb'_cap
    refine ⟨hih.1, hih.2.1, ?_, ?_, ?_⟩
    · have h1 : best.cap ≤ best'.cap := by dsimp only [best']; split_ifs <;> omega
      exact le_trans h1 hih.2.2.1
    · intro r hr W hnv1 hl2 hkR0
      rcases List.mem_cons.mp hr with rfl | hmem
      · have h1 := hcand.2.2.1 W hnv1 hl2 hkR0
        have h2 : cand.cap ≤ best'.cap := by dsimp only [best']; split_ifs <;> omega
        exact le_trans (le_trans h1 h2) hih.2.2.1
      · exact hih.2.2.2.1 r hmem W hnv1 hl2 hkR0
    · have ht1 := hcand.2.2.2
      have ht2 := hih.2.2.2.2
      have hpos : 1 ≤ (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by nlinarith
      change (bestNVWedgeForLineM B R (B.map reflectY) (R.map reflectY) a₂ c₂).time +
          (1 + (scanRedListM B R (B.map reflectY) (R.map reflectY) b₂ rest best').time) ≤ _
      simp only [List.length_cons]
      have hexp : (rest.length + 1) * (362 * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1)) =
          rest.length * (362 * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1)) +
          361 * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) +
          (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by ring
      rw [hexp]; omega

private lemma scanBlueListM_spec {n : ℕ} {B R : List (ℝ × ℝ)}
    (hBnd : B.Nodup) (hBn : B.length ≤ n) (hRn : R.length ≤ n)
    (bs rs : List (ℝ × ℝ)) (best : NVWedgeCand)
    (hbest_kR : kR R.toFinset best.toWedge.region = 0)
    (hbest_cap : best.cap ≤ (B.toFinset.filter (fun b ↦ decProp (b ∈ best.toWedge.region))).card) :
    let res := scanBlueListM B R (B.map reflectY) (R.map reflectY) bs rs best
    kR R.toFinset res.ret.toWedge.region = 0 ∧
    res.ret.cap ≤ (B.toFinset.filter (fun b ↦ decProp (b ∈ res.ret.toWedge.region))).card ∧
    best.cap ≤ res.ret.cap ∧
    (∀ b₂ ∈ bs, ∀ r₂ ∈ rs, ∀ W : SingleWedge, W.line1.IsNonVert →
      W.line2 = .nonVert ((r₂.2 - b₂.2) / (r₂.1 - b₂.1))
        (b₂.2 - ((r₂.2 - b₂.2) / (r₂.1 - b₂.1)) * b₂.1) →
      kR R.toFinset W.region = 0 →
      (B.toFinset.filter (fun b ↦ decProp (b ∈ W.region))).card ≤ res.ret.cap) ∧
    res.time ≤ bs.length * rs.length * (362 * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1)) := by
  induction bs generalizing best with
  | nil =>
    exact ⟨hbest_kR, hbest_cap, le_rfl, by simp, by simp [scanBlueListM]⟩
  | cons b₂ rest ih =>
    simp only [scanBlueListM, TimeM.ret_bind, TimeM.time_bind]
    have hrow := scanRedListM_spec hBnd hBn hRn b₂ rs best hbest_kR hbest_cap
    set best' := (scanRedListM B R (B.map reflectY) (R.map reflectY) b₂ rs best).ret
    have hih := ih best' hrow.1 hrow.2.1
    refine ⟨hih.1, hih.2.1, le_trans hrow.2.2.1 hih.2.2.1, ?_, ?_⟩
    · intro b hb r hr W hnv1 hl2 hkR0
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact le_trans (hrow.2.2.2.1 r hr W hnv1 hl2 hkR0) hih.2.2.1
      · exact hih.2.2.2.1 b hmem r hr W hnv1 hl2 hkR0
    · have ht1 := hrow.2.2.2.2
      have ht2 := hih.2.2.2.2
      change (scanRedListM B R (B.map reflectY) (R.map reflectY) b₂ rs best).time +
          (scanBlueListM B R (B.map reflectY) (R.map reflectY) rest rs best').time ≤ _
      simp only [List.length_cons]
      have hmul : (rest.length + 1) * rs.length * (362 * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1)) =
          rs.length * (362 * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1)) +
          rest.length * rs.length * (362 * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1)) := by ring
      rw [hmul]; omega

/-- **Theorem 6.5 (`thm:single_wedge_blue_outliers`, `main.tex:861-864`)**: Given two point sets
`B, R ⊂ ℝ²` in general position with `|B|, |R| ≤ n`, `singleWedgeBlueOutliersM B R` computes a
single wedge with zero red outliers (`kR = 0`) minimizing blue outliers `kB` in `O(n³ log n)`
time. -/
theorem thm_single_wedge_blue_outliers :
    ∃ C : ℕ, ∀ (n : ℕ) (B R : List (ℝ × ℝ)),
      B.Nodup → R.Nodup → B.length ≤ n → R.length ≤ n →
      GeneralPosition B.toFinset R.toFinset →
      let res := singleWedgeBlueOutliersM B R
      kR R.toFinset res.ret.region = 0 ∧
      (∀ W : SingleWedge, kR R.toFinset W.region = 0 →
        kB B.toFinset res.ret.region ≤ kB B.toFinset W.region) ∧
      res.time ≤ C * (n + 1) ^ 3 * (Nat.clog 2 (2 * n + 1) + 1) := by
  refine ⟨365, fun n B R hBnd _ hBn hRn hgp ↦ ?_⟩
  cases B with
  | nil =>
    simp only [singleWedgeBlueOutliersM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_pure, add_zero]
    set M := (maxAbsSumPlusOneM R 0).ret
    have hM := (lt_ret_maxAbsSumPlusOneM R 0).2
    let W0 : SingleWedge :=
      ⟨.nonVert (-1) M, .nonVert 1 M, WithBot.coe_lt_coe.mpr (by norm_num), .north⟩
    have hkR0 : kR R.toFinset W0.region = 0 := by
      rw [kR_eq_zero_iff]; intro r hr hmem
      rw [W0.interior_region] at hmem
      simp only [W0, Set.mem_inter_iff, Line.openUpperHalf_nonVert, Set.mem_ofPred_eq] at hmem
      have hlt := hM r (List.mem_toFinset.mp hr)
      have habs := le_abs_self r.2
      linarith [abs_nonneg r.1]
    refine ⟨hkR0, fun W _ ↦ ?_, ?_⟩
    · have hk0 : kB ([] : List (ℝ × ℝ)).toFinset W0.region = 0 := by
        rw [kB_eq_zero_iff_of_isClosed W0.isClosed_region]; intro b hb; simp at hb
      rw [hk0]; exact Nat.zero_le _
    rw [time_maxAbsSumPlusOneM]
    have hpos : 1 ≤ Nat.clog 2 (2 * n + 1) + 1 := Nat.succ_pos _
    calc R.length ≤ n := hRn
      _ ≤ 365 * (n + 1) ^ 3 * 1 := by
        have h1 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by norm_num) (n + 1)
        omega
      _ ≤ 365 * (n + 1) ^ 3 * (Nat.clog 2 (2 * n + 1) + 1) := Nat.mul_le_mul_left _ hpos
  | cons b₀ bRest =>
    cases R with
    | nil =>
      simp only [singleWedgeBlueOutliersM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
        TimeM.time_pure, add_zero]
      set B' := b₀ :: bRest
      set M := (maxAbsSumPlusOneM B' 0).ret
      have hM := (lt_ret_maxAbsSumPlusOneM B' 0).2
      let W0 : SingleWedge :=
        ⟨.nonVert (-1) (-M), .nonVert 1 (-M), WithBot.coe_lt_coe.mpr (by norm_num), .north⟩
      have hkB0 : kB B'.toFinset W0.region = 0 := by
        rw [kB_eq_zero_iff_of_isClosed W0.isClosed_region]
        intro b hb
        rw [SingleWedge.region_of_north rfl]
        simp only [W0, northRegion_eq_inter, Set.mem_inter_iff, Line.upperHalf_nonVert,
          Set.mem_ofPred_eq]
        have hlt := hM b (List.mem_toFinset.mp hb)
        have h1 := le_abs_self b.1; have h2 := neg_le_abs b.1; have h3 := neg_le_abs b.2
        exact ⟨by linarith, by linarith⟩
      have hkR0 : kR ([] : List (ℝ × ℝ)).toFinset W0.region = 0 := by
        rw [kR_eq_zero_iff]; intro r hr; simp at hr
      refine ⟨hkR0, fun W _ ↦ by rw [hkB0]; exact Nat.zero_le _, ?_⟩
      rw [time_maxAbsSumPlusOneM]
      have hpos : 1 ≤ Nat.clog 2 (2 * n + 1) + 1 := Nat.succ_pos _
      calc B'.length ≤ n := hBn
        _ ≤ 365 * (n + 1) ^ 3 * 1 := by
          have h1 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by norm_num) (n + 1)
          omega
        _ ≤ 365 * (n + 1) ^ 3 * (Nat.clog 2 (2 * n + 1) + 1) := Nat.mul_le_mul_left _ hpos
    | cons r₀ rRest =>
      set B' := b₀ :: bRest
      set R' := r₀ :: rRest
      have hB'_ne : B'.toFinset.Nonempty := ⟨b₀, by simp [B']⟩
      have hR'_ne : R'.toFinset.Nonempty := ⟨r₀, by simp [R']⟩
      set M := (maxAbsSumPlusOneM R' 0).ret
      have hM := (lt_ret_maxAbsSumPlusOneM R' 0).2
      let init : NVWedgeCand := ⟨-1, M, 1, M, by norm_num, .north, 0⟩
      have hinit_kR : kR R'.toFinset init.toWedge.region = 0 := by
        rw [kR_eq_zero_iff]; intro r hr hmem
        rw [SingleWedge.interior_region] at hmem
        simp only [init, NVWedgeCand.toWedge, Set.mem_inter_iff, Line.openUpperHalf_nonVert,
          Set.mem_ofPred_eq] at hmem
        have hlt := hM r (List.mem_toFinset.mp hr)
        have habs := le_abs_self r.2
        linarith [abs_nonneg r.1]
      have hscan := scanBlueListM_spec hBnd hBn hRn B' R' init hinit_kR (Nat.zero_le _)
      have hret_eq : (singleWedgeBlueOutliersM B' R').ret =
          (scanBlueListM B' R' (B'.map reflectY) (R'.map reflectY) B' R' init).ret.toWedge := by
        simp only [singleWedgeBlueOutliersM, TimeM.ret_bind, TimeM.ret_pure, ret_mapListM,
          B', R', M, init]
      dsimp only
      rw [hret_eq]
      refine ⟨hscan.1, ?_, ?_⟩
      · intro W hkR0
        -- Apply `claim_lines_on_points_single` (via `lem_redBlueOptimum_single`) if `W` captures
        -- at least one blue point; otherwise `kB B' W = |B'| ≥ kB B' res`!
        by_cases hB_ok : ∃ b ∈ B'.toFinset, b ∈ W.region
        · have hR_ok : ∃ r ∈ R'.toFinset, r ∉ interior W.region :=
            ⟨r₀, by simp [R'], (kR_eq_zero_iff.mp hkR0) r₀ (by simp [R'])⟩
          obtain ⟨W', hrb1, hrb2, hkR', hkB', _⟩ := lem_redBlueOptimum_single hgp W hB_ok hR_ok
          have hW'_kR : kR R'.toFinset W'.region = 0 := by omega
          -- Both lines of `W'` pass through a red and a blue point, hence are non-vertical!
          obtain ⟨⟨b₁, hb₁, hb₁_on⟩, ⟨r₁, hr₁, hr₁_on⟩⟩ := hrb1
          obtain ⟨⟨b₂, hb₂, hb₂_on⟩, ⟨r₂, hr₂, hr₂_on⟩⟩ := hrb2
          have hline_nv : ∀ (ℓ : Line) (b r : ℝ × ℝ), b ∈ B'.toFinset → r ∈ R'.toFinset →
              b ∈ ℓ.locus → r ∈ ℓ.locus →
              ℓ = .nonVert ((r.2 - b.2) / (r.1 - b.1))
                (b.2 - ((r.2 - b.2) / (r.1 - b.1)) * b.1) := by
            intro ℓ b r hb hr hb_on hr_on
            have hne : b ≠ r := fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb (h ▸ hr)
            have hdx : b.1 ≠ r.1 :=
              hgp.distinctX b (Finset.mem_union_left _ hb) r (Finset.mem_union_right _ hr) hne
            cases ℓ with
            | vert c =>
              simp only [Line.locus_vert, Set.mem_ofPred_eq] at hb_on hr_on
              exact False.elim (hdx (hb_on.trans hr_on.symm))
            | nonVert a c =>
              simp only [Line.locus_nonVert, Set.mem_ofPred_eq] at hb_on hr_on
              have hne0 : r.1 - b.1 ≠ 0 := sub_ne_zero.mpr hdx.symm
              have ha : a = (r.2 - b.2) / (r.1 - b.1) := by
                rw [eq_div_iff hne0]; linarith
              have hc : c = b.2 - ((r.2 - b.2) / (r.1 - b.1)) * b.1 := by rw [← ha]; linarith
              rw [ha, hc]
          have hl1_eq := hline_nv W'.line1 b₁ r₁ hb₁ hr₁ hb₁_on hr₁_on
          have hl2_eq := hline_nv W'.line2 b₂ r₂ hb₂ hr₂ hb₂_on hr₂_on
          have hnv1 : W'.line1.IsNonVert := by rw [hl1_eq]; trivial
          have hcap_ge := hscan.2.2.2.1 b₂ (List.mem_toFinset.mp hb₂)
            r₂ (List.mem_toFinset.mp hr₂) W' hnv1 hl2_eq hW'_kR
          have hsum_res := kB_add_mem_eq_card_of_isClosed (B := B'.toFinset)
            (scanBlueListM B' R' (B'.map reflectY) (R'.map reflectY)
              B' R' init).ret.toWedge.isClosed_region
          have hsum_W' := kB_add_mem_eq_card_of_isClosed (B := B'.toFinset) W'.isClosed_region
          have hcap_res := hscan.2.1
          omega
        · push Not at hB_ok
          have hkB_full : kB B'.toFinset W.region = B'.toFinset.card := by
            have hsum := kB_add_mem_eq_card_of_isClosed (B := B'.toFinset) W.isClosed_region
            have h0 : (B'.toFinset.filter (fun b ↦ decProp (b ∈ W.region))).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro b hb; simp [hB_ok b hb]
            omega
          have hle := kB_add_mem_eq_card_of_isClosed (B := B'.toFinset)
            (scanBlueListM B' R' (B'.map reflectY) (R'.map reflectY)
              B' R' init).ret.toWedge.isClosed_region
          omega
      · have htime_eq : (singleWedgeBlueOutliersM B' R').time =
            B'.length + R'.length + R'.length +
            (scanBlueListM B' R' (B'.map reflectY) (R'.map reflectY) B' R' init).time := by
          change (singleWedgeBlueOutliersM (b₀ :: bRest) (r₀ :: rRest)).time = _
          unfold singleWedgeBlueOutliersM
          simp only [TimeM.time_bind, TimeM.time_pure, add_zero,
            time_mapListM, time_maxAbsSumPlusOneM, ret_mapListM]
          have hscan_eq :
              (scanBlueListM B' R' (B'.map reflectY) (R'.map reflectY) B' R'
                ⟨-1, M, 1, M, by norm_num, .north, 0⟩).time =
              (scanBlueListM B' R' (B'.map reflectY) (R'.map reflectY) B' R' init).time := rfl
          change B'.length + (R'.length + (R'.length + _)) = _
          rw [hscan_eq]; ring
        rw [htime_eq]
        have ht_sc := hscan.2.2.2.2
        set L := Nat.clog 2 (2 * n + 1)
        have hmul_le : B'.length * R'.length ≤ (n + 1) ^ 2 := by
          have : B'.length * R'.length ≤ n * n := Nat.mul_le_mul hBn hRn
          nlinarith
        have ht1 : B'.length * R'.length * (362 * (n + 1) * (L + 1)) ≤
            362 * (n + 1) ^ 3 * (L + 1) := by
          calc B'.length * R'.length * (362 * (n + 1) * (L + 1))
              ≤ (n + 1) ^ 2 * (362 * (n + 1) * (L + 1)) := Nat.mul_le_mul_right _ hmul_le
            _ = 362 * (n + 1) ^ 3 * (L + 1) := by ring
        have ht2 : B'.length + R'.length + R'.length ≤ 3 * (n + 1) ^ 3 * (L + 1) := by
          have hpos : 1 ≤ L + 1 := Nat.succ_pos L
          have hpow : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by norm_num) (n + 1)
          calc B'.length + R'.length + R'.length ≤ 3 * n := by omega
            _ ≤ 3 * (n + 1) ^ 3 * 1 := by omega
            _ ≤ 3 * (n + 1) ^ 3 * (L + 1) := Nat.mul_le_mul_left _ hpos
        have hexp : 365 * (n + 1) ^ 3 * (L + 1) =
            362 * (n + 1) ^ 3 * (L + 1) + 3 * (n + 1) ^ 3 * (L + 1) := by ring
        rw [hexp]; omega

end Papers.arxiv_2401_02897
