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
public import Papers.arxiv_2401_02897.WedgeStructure

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Base Definitions and Exact Quadrant Counts for Theorem 3.5

This module formalizes Section 3.1 (Theorem 3.5, `main.tex:476-478`) of *Robust Bichromatic
Classification using Two Lines* (`arXiv:2401.02897`): computing an optimal single wedge or double
wedge minimizing `kR` (with `kB = 0`), `kB` (with `kR = 0`), or total outliers `kTotal = kR + kB`
in `O(n⁴)` time.

Rather than repeating an `O(n)` point scan for each of the `O(n⁴)` pairs of red-blue candidate
lines, we pre-sort `(B ∪ R) \ {b₂}` by slope around each blue pivot `b₂ ∈ B` once in `O(n² log n)`
total time, and then for each fixed red-blue line `ℓ₁` and each blue pivot `b₂` perform a single
`O(n)` radial sweep updating the 4-quadrant red/blue counts in `O(1)` time per step, for `O(n⁴)`
total time. For single wedges, we also check the two degenerate full/empty wedges in `O(n)` time
so Theorem 3.5 holds unconditionally even on inputs where Lemma 3.2's red-blue condition fails.

## Main definitions

- `OutlierMode`: selects `redOnly` (minimize `kR` with `kB = 0`), `blueOnly` (minimize `kB` with
  `kR = 0`), or `both` (minimize `kTotal`).
- `QuadCounts`, `evalSingleAt`, `evalDoubleAt`: `O(1)` 4-quadrant evaluation helpers.

## Main results

- `evalSingleAt_spec`, `evalDoubleAt_spec`: exact quadrant-count correctness.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-! ### Section 1: Outlier Mode and Feasibility/Score Helpers -/

/-- Outlier objective mode for Theorem 3.5 (`main.tex:476-478`). -/
inductive OutlierMode where
  /-- Minimize red outliers `kR` subject to zero blue outliers (`kB = 0`). -/
  | redOnly
  /-- Minimize blue outliers `kB` subject to zero red outliers (`kR = 0`). -/
  | blueOnly
  /-- Minimize total outliers `kTotal = kR + kB` unconditionally. -/
  | both
  deriving DecidableEq, Repr

/-- Feasibility predicate for a `(kB, kR)` pair under `mode`. -/
@[expose]
def OutlierMode.feasible : OutlierMode → ℕ → ℕ → Prop
  | .redOnly, kb, _ => kb = 0
  | .blueOnly, _, kr => kr = 0
  | .both, _, _ => True

/-- Feasibility in `.redOnly` mode. -/
@[simp]
theorem OutlierMode.feasible_redOnly (kb kr : ℕ) :
    OutlierMode.redOnly.feasible kb kr ↔ kb = 0 := Iff.rfl

/-- Feasibility in `.blueOnly` mode. -/
@[simp]
theorem OutlierMode.feasible_blueOnly (kb kr : ℕ) :
    OutlierMode.blueOnly.feasible kb kr ↔ kr = 0 := Iff.rfl

/-- Feasibility in `.both` mode. -/
@[simp]
theorem OutlierMode.feasible_both (kb kr : ℕ) :
    OutlierMode.both.feasible kb kr ↔ True := Iff.rfl

/-- Objective score for a `(kB, kR)` pair under `mode`. -/
@[expose]
def OutlierMode.score : OutlierMode → ℕ → ℕ → ℕ
  | .redOnly, _, kr => kr
  | .blueOnly, kb, _ => kb
  | .both, kb, kr => kb + kr

/-- Score in `.redOnly` mode. -/
@[simp]
theorem OutlierMode.score_redOnly (kb kr : ℕ) : OutlierMode.redOnly.score kb kr = kr := rfl

/-- Score in `.blueOnly` mode. -/
@[simp]
theorem OutlierMode.score_blueOnly (kb kr : ℕ) : OutlierMode.blueOnly.score kb kr = kb := rfl

/-- Score in `.both` mode. -/
@[simp]
theorem OutlierMode.score_both (kb kr : ℕ) : OutlierMode.both.score kb kr = kb + kr := rfl

private def OutlierMode.feasibleBool : OutlierMode → ℕ → ℕ → Bool
  | .redOnly, kb, _ => kb == 0
  | .blueOnly, _, kr => kr == 0
  | .both, _, _ => true

/-- Boolean reflection of `OutlierMode.feasible`. -/
private theorem OutlierMode.feasibleBool_eq_true (m : OutlierMode) (kb kr : ℕ) :
    m.feasibleBool kb kr = true ↔ m.feasible kb kr := by
  cases m <;> simp [OutlierMode.feasibleBool, OutlierMode.feasible]

/-! ### Section 2: Tagged Points, Slope Pre-Sorting, and 4-Quadrant Sweep State -/

/-- A point tagged with its color (`true` = blue, `false` = red). -/
abbrev ColoredPt := (ℝ × ℝ) × Bool

/-- Slope of the line through pivot `b₂` and point `p`. -/
@[expose]
noncomputable def slopeFrom (b₂ p : ℝ × ℝ) : ℝ :=
  (p.2 - b₂.2) / (p.1 - b₂.1)

/-- Quotient formula for `slopeFrom b₂ p`. -/
theorem slopeFrom_eq_div (b₂ p : ℝ × ℝ) : slopeFrom b₂ p = (p.2 - b₂.2) / (p.1 - b₂.1) := rfl

/-- 4-quadrant counts for all points of `(B ∪ R) \ {b₂}` relative to a fixed non-vertical line
`ℓ₁` and a rotating line `ℓ₂` through `b₂`. -/
structure QuadCounts where
  /-- Blue points in `ℓ₁⁺ ∩ ℓ₂.openUpperHalf`. -/
  bUp1_Up2 : ℕ
  /-- Blue points in `ℓ₁⁺ ∩ ℓ₂.openLowerHalf`. -/
  bUp1_Lo2 : ℕ
  /-- Blue points in `ℓ₁⁻ ∩ ℓ₂.openUpperHalf`. -/
  bLo1_Up2 : ℕ
  /-- Blue points in `ℓ₁⁻ ∩ ℓ₂.openLowerHalf`. -/
  bLo1_Lo2 : ℕ
  /-- Red points in `ℓ₁.openUpperHalf ∩ ℓ₂.openUpperHalf`. -/
  rOpUp1_Up2 : ℕ
  /-- Red points in `ℓ₁.openUpperHalf ∩ ℓ₂.openLowerHalf`. -/
  rOpUp1_Lo2 : ℕ
  /-- Red points in `ℓ₁.openLowerHalf ∩ ℓ₂.openUpperHalf`. -/
  rOpLo1_Up2 : ℕ
  /-- Red points in `ℓ₁.openLowerHalf ∩ ℓ₂.openLowerHalf`. -/
  rOpLo1_Lo2 : ℕ

/-- Signed side of `q` relative to `ℓ₂` when `q` is strictly AFTER `a₂` (`a₂ < slopeFrom b₂ q`):
`true` means `q ∈ ℓ₂.openUpperHalf`, `false` means `q ∈ ℓ₂.openLowerHalf`. -/
noncomputable def sideAfter (b₂ q : ℝ × ℝ) : Bool :=
  decProp (b₂.1 < q.1)

/-- Adds or removes `item` from `qc` assuming `item` currently sits on `ℓ₂`-side `isUp2`. -/
noncomputable def quadAdd (a₁ c₁ : ℝ) (item : ColoredPt) (isUp2 : Bool)
    (qc : QuadCounts) : QuadCounts :=
  let q := item.1
  if item.2 then
    let up1 := decProp (a₁ * q.1 + c₁ ≤ q.2)
    let lo1 := decProp (q.2 ≤ a₁ * q.1 + c₁)
    { qc with
      bUp1_Up2 := qc.bUp1_Up2 + (if up1 && isUp2 then 1 else 0)
      bUp1_Lo2 := qc.bUp1_Lo2 + (if up1 && !isUp2 then 1 else 0)
      bLo1_Up2 := qc.bLo1_Up2 + (if lo1 && isUp2 then 1 else 0)
      bLo1_Lo2 := qc.bLo1_Lo2 + (if lo1 && !isUp2 then 1 else 0) }
  else
    let oup1 := decProp (a₁ * q.1 + c₁ < q.2)
    let olo1 := decProp (q.2 < a₁ * q.1 + c₁)
    { qc with
      rOpUp1_Up2 := qc.rOpUp1_Up2 + (if oup1 && isUp2 then 1 else 0)
      rOpUp1_Lo2 := qc.rOpUp1_Lo2 + (if oup1 && !isUp2 then 1 else 0)
      rOpLo1_Up2 := qc.rOpLo1_Up2 + (if olo1 && isUp2 then 1 else 0)
      rOpLo1_Lo2 := qc.rOpLo1_Lo2 + (if olo1 && !isUp2 then 1 else 0) }

/-- Subtract one colored point's contribution from `QuadCounts` for a fixed line `y = a₁ * x + c₁`
and side flag `isUp2` relative to the second line. -/
noncomputable def quadSub (a₁ c₁ : ℝ) (item : ColoredPt) (isUp2 : Bool)
    (qc : QuadCounts) : QuadCounts :=
  let q := item.1
  if item.2 then
    let up1 := decProp (a₁ * q.1 + c₁ ≤ q.2)
    let lo1 := decProp (q.2 ≤ a₁ * q.1 + c₁)
    { qc with
      bUp1_Up2 := qc.bUp1_Up2 - (if up1 && isUp2 then 1 else 0)
      bUp1_Lo2 := qc.bUp1_Lo2 - (if up1 && !isUp2 then 1 else 0)
      bLo1_Up2 := qc.bLo1_Up2 - (if lo1 && isUp2 then 1 else 0)
      bLo1_Lo2 := qc.bLo1_Lo2 - (if lo1 && !isUp2 then 1 else 0) }
  else
    let oup1 := decProp (a₁ * q.1 + c₁ < q.2)
    let olo1 := decProp (q.2 < a₁ * q.1 + c₁)
    { qc with
      rOpUp1_Up2 := qc.rOpUp1_Up2 - (if oup1 && isUp2 then 1 else 0)
      rOpUp1_Lo2 := qc.rOpUp1_Lo2 - (if oup1 && !isUp2 then 1 else 0)
      rOpLo1_Up2 := qc.rOpLo1_Up2 - (if olo1 && isUp2 then 1 else 0)
      rOpLo1_Lo2 := qc.rOpLo1_Lo2 - (if olo1 && !isUp2 then 1 else 0) }

/-- All-zero quadrant counts. -/
def QuadCounts.zero : QuadCounts := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Componentwise sum of two `QuadCounts`. -/
def QuadCounts.add (u v : QuadCounts) : QuadCounts :=
  ⟨u.bUp1_Up2 + v.bUp1_Up2, u.bUp1_Lo2 + v.bUp1_Lo2, u.bLo1_Up2 + v.bLo1_Up2,
   u.bLo1_Lo2 + v.bLo1_Lo2, u.rOpUp1_Up2 + v.rOpUp1_Up2, u.rOpUp1_Lo2 + v.rOpUp1_Lo2,
   u.rOpLo1_Up2 + v.rOpLo1_Up2, u.rOpLo1_Lo2 + v.rOpLo1_Lo2⟩

/-- Quadrant counts contributed by a single colored point. -/
noncomputable def quadSingle (a₁ c₁ : ℝ) (item : ColoredPt) (isUp2 : Bool) : QuadCounts :=
  quadAdd a₁ c₁ item isUp2 QuadCounts.zero

/-- Sum of quadrant counts over a list of colored points. -/
noncomputable def sumQuads (a₁ c₁ : ℝ) (f : ColoredPt → Bool) :
    List ColoredPt → QuadCounts
  | [] => QuadCounts.zero
  | x :: rest => (quadSingle a₁ c₁ x (f x)).add (sumQuads a₁ c₁ f rest)

/-- `sumQuads` on the empty list is `QuadCounts.zero`. -/
theorem sumQuads_nil (a₁ c₁ : ℝ) (f : ColoredPt → Bool) :
    sumQuads a₁ c₁ f [] = QuadCounts.zero := by rfl

/-- `sumQuads` on a cons list. -/
theorem sumQuads_cons (a₁ c₁ : ℝ) (f : ColoredPt → Bool) (x : ColoredPt) (rest : List ColoredPt) :
    sumQuads a₁ c₁ f (x :: rest) =
      (quadSingle a₁ c₁ x (f x)).add (sumQuads a₁ c₁ f rest) := by rfl

/-- `quadAdd` adds `quadSingle`. -/
theorem quadAdd_eq_add (a₁ c₁ : ℝ) (x : ColoredPt) (isUp2 : Bool) (qc : QuadCounts) :
    quadAdd a₁ c₁ x isUp2 qc = qc.add (quadSingle a₁ c₁ x isUp2) := by
  cases qc
  unfold quadSingle
  unfold quadAdd QuadCounts.add QuadCounts.zero
  by_cases hc : x.2 = true <;> simp [hc]

/-- `quadSub` cancels `quadSingle` from the front of `QuadCounts.add`. -/
theorem quadSub_add_cancel (a₁ c₁ : ℝ) (x : ColoredPt) (isUp2 : Bool) (qc : QuadCounts) :
    quadSub a₁ c₁ x isUp2 ((quadSingle a₁ c₁ x isUp2).add qc) = qc := by
  cases qc
  unfold quadSub quadSingle quadAdd QuadCounts.add QuadCounts.zero
  by_cases hc : x.2 = true <;> simp [hc]

/-- Associativity of `QuadCounts.add`. -/
theorem QuadCounts.add_assoc (u v w : QuadCounts) :
    (u.add v).add w = u.add (v.add w) := by
  cases u; cases v; cases w; simp [QuadCounts.add, Nat.add_assoc]

/-- Commutativity of `QuadCounts.add`. -/
theorem QuadCounts.add_comm (u v : QuadCounts) : u.add v = v.add u := by
  cases u; cases v; simp [QuadCounts.add, Nat.add_comm]

/-- Left identity for `QuadCounts.add`. -/
theorem QuadCounts.zero_add (u : QuadCounts) : QuadCounts.zero.add u = u := by
  cases u; simp [QuadCounts.add, QuadCounts.zero]

/-- Right identity for `QuadCounts.add`. -/
theorem QuadCounts.add_zero (u : QuadCounts) : u.add QuadCounts.zero = u := by
  cases u; simp [QuadCounts.add, QuadCounts.zero]

/-- `sumQuads` distributes over list append. -/
theorem sumQuads_append (a₁ c₁ : ℝ) (f : ColoredPt → Bool) (l₁ l₂ : List ColoredPt) :
    sumQuads a₁ c₁ f (l₁ ++ l₂) = (sumQuads a₁ c₁ f l₁).add (sumQuads a₁ c₁ f l₂) := by
  induction l₁ with
  | nil => simp [sumQuads, QuadCounts.zero_add]
  | cons x rest ih => simp [sumQuads, ih, QuadCounts.add_assoc]

/-- Initializes `QuadCounts` for `items` all placed in the AFTER state (`sideAfter b₂`), in
`|items|` ticks. -/
noncomputable def initQuadsM (a₁ c₁ : ℝ) (b₂ : ℝ × ℝ) :
    List ColoredPt → QuadCounts → TimeM ℕ QuadCounts
  | [], acc => pure acc
  | x :: rest, acc => do
    tick1
    initQuadsM a₁ c₁ b₂ rest (quadAdd a₁ c₁ x (sideAfter b₂ x.1) acc)

/-- Return value of `initQuadsM`. -/
theorem ret_initQuadsM (a₁ c₁ : ℝ) (b₂ : ℝ × ℝ) (items : List ColoredPt) (acc : QuadCounts) :
    (initQuadsM a₁ c₁ b₂ items acc).ret =
      acc.add (sumQuads a₁ c₁ (fun x ↦ sideAfter b₂ x.1) items) := by
  induction items generalizing acc with
  | nil => simp [initQuadsM, sumQuads, QuadCounts.add_zero]
  | cons x rest ih =>
    simp only [initQuadsM, TimeM.ret_bind, ih, sumQuads, quadAdd_eq_add, QuadCounts.add_assoc]

/-- Time bound of `initQuadsM`. -/
theorem time_initQuadsM (a₁ c₁ : ℝ) (b₂ : ℝ × ℝ) (items : List ColoredPt) (acc : QuadCounts) :
    (initQuadsM a₁ c₁ b₂ items acc).time = items.length := by
  induction items generalizing acc with
  | nil => simp [initQuadsM]
  | cons x rest ih => simp [initQuadsM, ih]; omega

/-! ### Section 3: Candidate Selection and Exact Radial Sweep -/

/-- A scored candidate classifier (`α` = `SingleWedge` or `DoubleWedge`). -/
structure ScoredCand (α : Type) where
  /-- Candidate wedge classifier. -/
  wedge : α
  /-- Number of blue outliers `kB`. -/
  kb : ℕ
  /-- Number of red outliers `kR`. -/
  kr : ℕ

/-- Picks the better feasible scored candidate under `mode`. -/
def pickBetter {α : Type} (mode : OutlierMode) (best cand : ScoredCand α) :
    ScoredCand α :=
  if mode.feasibleBool cand.kb cand.kr then
    if !mode.feasibleBool best.kb best.kr then cand
    else if mode.score cand.kb cand.kr < mode.score best.kb best.kr then cand
    else best
  else best

/-- `pickBetter` returns either `best` or `cand`. -/
theorem pickBetter_eq_or {α : Type} (mode : OutlierMode) (best cand : ScoredCand α) :
    pickBetter mode best cand = best ∨ pickBetter mode best cand = cand := by
  unfold pickBetter
  split_ifs <;> simp

/-- `pickBetter` preserves feasibility. -/
theorem pickBetter_feasible {α : Type} (mode : OutlierMode) (best cand : ScoredCand α)
    (hbest : mode.feasible best.kb best.kr) :
    mode.feasible (pickBetter mode best cand).kb (pickBetter mode best cand).kr := by
  unfold pickBetter
  have hb : mode.feasibleBool best.kb best.kr = true := (mode.feasibleBool_eq_true _ _).mpr hbest
  split_ifs with hc
  · simp [hb] at *
  · exact (mode.feasibleBool_eq_true _ _).mp hc
  · exact hbest
  · exact hbest

/-- `pickBetter` never worsens a feasible incumbent. -/
theorem pickBetter_le_left {α : Type} (mode : OutlierMode) (best cand : ScoredCand α)
    (hbest : mode.feasible best.kb best.kr) :
    mode.score (pickBetter mode best cand).kb (pickBetter mode best cand).kr ≤
      mode.score best.kb best.kr := by
  unfold pickBetter
  have hb : mode.feasibleBool best.kb best.kr = true := (mode.feasibleBool_eq_true _ _).mpr hbest
  split_ifs with hc hnb hlt
  · simp [hb] at hnb
  · exact le_of_lt hlt
  · exact le_rfl
  · exact le_rfl

/-- `pickBetter` is at least as good as any feasible challenger. -/
theorem pickBetter_le_right {α : Type} (mode : OutlierMode) (best cand : ScoredCand α)
    (hcand : mode.feasible cand.kb cand.kr) :
    mode.score (pickBetter mode best cand).kb (pickBetter mode best cand).kr ≤
      mode.score cand.kb cand.kr := by
  unfold pickBetter
  have hc : mode.feasibleBool cand.kb cand.kr = true := (mode.feasibleBool_eq_true _ _).mpr hcand
  simp only [hc, ↓reduceIte]
  split_ifs with hnb hlt
  · exact le_rfl
  · exact le_rfl
  · omega

/-- Evaluates all 4 `SingleWedge` directions for non-parallel `(a₁, c₁)` and `(a₂, c₂)` through
`b₂` using the current `QuadCounts` `qc` (covering all of `(B ∪ R) \ {b₂, r₂}`), in `O(1)` time. -/
noncomputable def evalSingleAt (mode : OutlierMode) (bCard : ℕ) (a₁ c₁ a₂ c₂ : ℝ)
    (hne : a₁ ≠ a₂) (b₂ : ℝ × ℝ) (qc : QuadCounts) (best : ScoredCand SingleWedge) :
    ScoredCand SingleWedge :=
  let b2Up1 : ℕ := if decProp (a₁ * b₂.1 + c₁ ≤ b₂.2) then 1 else 0
  let b2Lo1 : ℕ := if decProp (b₂.2 ≤ a₁ * b₂.1 + c₁) then 1 else 0
  let kb_UU := bCard - (qc.bUp1_Up2 + b2Up1)
  let kb_UL := bCard - (qc.bUp1_Lo2 + b2Up1)
  let kb_LL := bCard - (qc.bLo1_Lo2 + b2Lo1)
  let kb_LU := bCard - (qc.bLo1_Up2 + b2Lo1)
  if hlt : a₁ < a₂ then
    let cN : ScoredCand SingleWedge :=
      ⟨⟨.nonVert a₁ c₁, .nonVert a₂ c₂, WithBot.coe_lt_coe.mpr hlt, .north⟩, kb_UU, qc.rOpUp1_Up2⟩
    let cE : ScoredCand SingleWedge :=
      ⟨⟨.nonVert a₁ c₁, .nonVert a₂ c₂, WithBot.coe_lt_coe.mpr hlt, .east⟩, kb_UL, qc.rOpUp1_Lo2⟩
    let cS : ScoredCand SingleWedge :=
      ⟨⟨.nonVert a₁ c₁, .nonVert a₂ c₂, WithBot.coe_lt_coe.mpr hlt, .south⟩, kb_LL, qc.rOpLo1_Lo2⟩
    let cW : ScoredCand SingleWedge :=
      ⟨⟨.nonVert a₁ c₁, .nonVert a₂ c₂, WithBot.coe_lt_coe.mpr hlt, .west⟩, kb_LU, qc.rOpLo1_Up2⟩
    pickBetter mode (pickBetter mode (pickBetter mode (pickBetter mode best cN) cE) cS) cW
  else
    let hgt : a₂ < a₁ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    let cN : ScoredCand SingleWedge :=
      ⟨⟨.nonVert a₂ c₂, .nonVert a₁ c₁, WithBot.coe_lt_coe.mpr hgt, .north⟩, kb_UU, qc.rOpUp1_Up2⟩
    let cE : ScoredCand SingleWedge :=
      ⟨⟨.nonVert a₂ c₂, .nonVert a₁ c₁, WithBot.coe_lt_coe.mpr hgt, .east⟩, kb_LU, qc.rOpLo1_Up2⟩
    let cS : ScoredCand SingleWedge :=
      ⟨⟨.nonVert a₂ c₂, .nonVert a₁ c₁, WithBot.coe_lt_coe.mpr hgt, .south⟩, kb_LL, qc.rOpLo1_Lo2⟩
    let cW : ScoredCand SingleWedge :=
      ⟨⟨.nonVert a₂ c₂, .nonVert a₁ c₁, WithBot.coe_lt_coe.mpr hgt, .west⟩, kb_UL, qc.rOpUp1_Lo2⟩
    pickBetter mode (pickBetter mode (pickBetter mode (pickBetter mode best cN) cE) cS) cW

/-- Evaluates both `DoubleWedge` kinds (`bowtie`, `hourglass`) for non-parallel `(a₁, c₁)` and
`(a₂, c₂)` through `b₂` using `qc`, in `O(1)` time. -/
noncomputable def evalDoubleAt (mode : OutlierMode) (bCard : ℕ) (a₁ c₁ a₂ c₂ : ℝ)
    (hne : a₁ ≠ a₂) (qc : QuadCounts) (best : ScoredCand DoubleWedge) :
    ScoredCand DoubleWedge :=
  let kb_BT := bCard - (qc.bUp1_Lo2 + qc.bLo1_Up2 + 1)
  let kr_BT := qc.rOpUp1_Lo2 + qc.rOpLo1_Up2
  let kb_HG := bCard - (qc.bUp1_Up2 + qc.bLo1_Lo2 + 1)
  let kr_HG := qc.rOpUp1_Up2 + qc.rOpLo1_Lo2
  if hlt : a₁ < a₂ then
    let cBT : ScoredCand DoubleWedge :=
      ⟨⟨.nonVert a₁ c₁, .nonVert a₂ c₂, WithBot.coe_lt_coe.mpr hlt, .bowtie⟩, kb_BT, kr_BT⟩
    let cHG : ScoredCand DoubleWedge :=
      ⟨⟨.nonVert a₁ c₁, .nonVert a₂ c₂, WithBot.coe_lt_coe.mpr hlt, .hourglass⟩, kb_HG, kr_HG⟩
    pickBetter mode (pickBetter mode best cBT) cHG
  else
    let hgt : a₂ < a₁ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    let cBT : ScoredCand DoubleWedge :=
      ⟨⟨.nonVert a₂ c₂, .nonVert a₁ c₁, WithBot.coe_lt_coe.mpr hgt, .bowtie⟩, kb_BT, kr_BT⟩
    let cHG : ScoredCand DoubleWedge :=
      ⟨⟨.nonVert a₂ c₂, .nonVert a₁ c₁, WithBot.coe_lt_coe.mpr hgt, .hourglass⟩, kb_HG, kr_HG⟩
    pickBetter mode (pickBetter mode best cBT) cHG

/-! ### Section 4: Correctness of `QuadCounts` Along the Radial Sweep -/

private lemma not_on_lineThrough_b2_r2 {B R : List (ℝ × ℝ)}
    (hgp : GeneralPosition B.toFinset R.toFinset)
    {b₂ r₂ q : ℝ × ℝ} (hb₂ : b₂ ∈ B) (hr₂ : r₂ ∈ R)
    (hq : q ∈ B.toFinset ∪ R.toFinset) (hqb : b₂ ≠ q) (hqr : r₂ ≠ q) :
    q.2 ≠ slopeFrom b₂ r₂ * q.1 + (b₂.2 - slopeFrom b₂ r₂ * b₂.1) := by
  intro heq
  have hbr : b₂ ≠ r₂ := fun h ↦ Finset.disjoint_left.mp hgp.disjoint
    (List.mem_toFinset.mpr hb₂) (h ▸ List.mem_toFinset.mpr hr₂)
  have hdx : b₂.1 ≠ r₂.1 :=
    hgp.distinctX b₂ (Finset.mem_union_left _ (List.mem_toFinset.mpr hb₂))
      r₂ (Finset.mem_union_right _ (List.mem_toFinset.mpr hr₂)) hbr
  have hne0 : r₂.1 - b₂.1 ≠ 0 := sub_ne_zero.mpr hdx.symm
  have ha2 : slopeFrom b₂ r₂ * (r₂.1 - b₂.1) = r₂.2 - b₂.2 := by
    dsimp only [slopeFrom]; field_simp [hne0]
  have hq_eq : q.2 - b₂.2 = slopeFrom b₂ r₂ * (q.1 - b₂.1) := by linarith
  have hcol : orient2D b₂ r₂ q = 0 := by
    simp only [orient2D_eq_det]; rw [hq_eq, ← ha2]; ring
  exact hgp.noThreeCollinear
    b₂ (Finset.mem_union_left _ (List.mem_toFinset.mpr hb₂))
    r₂ (Finset.mem_union_right _ (List.mem_toFinset.mpr hr₂))
    q hq hbr hqb hqr ((collinear_iff_orient2D_eq_zero b₂ r₂ q).mpr hcol)

/-- Exact evaluation invariant: if `qc` equals the `sumQuads` of `B ∪ R \ {b₂, r₂}` with exact
`ℓ₂`-sides, then `qc`'s 8 fields equal the exact cardinalities of the 8 quadrant filters! -/
private lemma quadCounts_eq_finset_cards {B R : List (ℝ × ℝ)}
    (hBnd : B.Nodup) (hRnd : R.Nodup) (hgp : GeneralPosition B.toFinset R.toFinset)
    {b₂ r₂ : ℝ × ℝ} (hb₂ : b₂ ∈ B) (hr₂ : r₂ ∈ R) (a₁ c₁ : ℝ)
    {pref suff : List ColoredPt}
    (hperm : (pref ++ (r₂, false) :: suff).Perm
      (((B.map (·, true)) ++ (R.map (·, false))).filter (fun x ↦ decProp (x.1 ≠ b₂))))
    (hpref_lt : ∀ x ∈ pref, slopeFrom b₂ x.1 < slopeFrom b₂ r₂)
    (hsuff_gt : ∀ x ∈ suff, slopeFrom b₂ r₂ < slopeFrom b₂ x.1) :
    let a₂ := slopeFrom b₂ r₂
    let c₂ := b₂.2 - a₂ * b₂.1
    let ℓ₁ : Line := .nonVert a₁ c₁
    let ℓ₂ : Line := .nonVert a₂ c₂
    let qc := (sumQuads a₁ c₁ (fun x ↦ !sideAfter b₂ x.1) pref).add
              (sumQuads a₁ c₁ (fun x ↦ sideAfter b₂ x.1) suff)
    let B' := B.toFinset.erase b₂
    let R' := R.toFinset.erase r₂
    qc.bUp1_Up2 = (B'.filter (fun b ↦ decProp (b ∈ ℓ₁.upperHalf ∧ b ∈ ℓ₂.openUpperHalf))).card ∧
    qc.bUp1_Lo2 = (B'.filter (fun b ↦ decProp (b ∈ ℓ₁.upperHalf ∧ b ∈ ℓ₂.openLowerHalf))).card ∧
    qc.bLo1_Up2 = (B'.filter (fun b ↦ decProp (b ∈ ℓ₁.lowerHalf ∧ b ∈ ℓ₂.openUpperHalf))).card ∧
    qc.bLo1_Lo2 = (B'.filter (fun b ↦ decProp (b ∈ ℓ₁.lowerHalf ∧ b ∈ ℓ₂.openLowerHalf))).card ∧
    qc.rOpUp1_Up2 =
      (R'.filter (fun r ↦ decProp (r ∈ ℓ₁.openUpperHalf ∧ r ∈ ℓ₂.openUpperHalf))).card ∧
    qc.rOpUp1_Lo2 =
      (R'.filter (fun r ↦ decProp (r ∈ ℓ₁.openUpperHalf ∧ r ∈ ℓ₂.openLowerHalf))).card ∧
    qc.rOpLo1_Up2 =
      (R'.filter (fun r ↦ decProp (r ∈ ℓ₁.openLowerHalf ∧ r ∈ ℓ₂.openUpperHalf))).card ∧
    qc.rOpLo1_Lo2 =
      (R'.filter (fun r ↦ decProp (r ∈ ℓ₁.openLowerHalf ∧ r ∈ ℓ₂.openLowerHalf))).card := by
  intro a₂ c₂ ℓ₁ ℓ₂ qc B' R'
  -- For any `q ∈ B ∪ R` with `q ≠ b₂`:
  -- `q ∈ ℓ₂.openUpperHalf ↔ (slope < a₂ ∧ q.1 < b₂.1) ∨ (a₂ < slope ∧ b₂.1 < q.1)`!
  have hside_pref : ∀ x ∈ pref,
      (x.1 ∈ ℓ₂.openUpperHalf ↔ (!sideAfter b₂ x.1) = true) ∧
      (x.1 ∈ ℓ₂.openLowerHalf ↔ (!(!sideAfter b₂ x.1)) = true) := by
    intro x hx
    have hmem_all := hperm.subset (List.mem_append_left _ hx)
    rw [List.mem_filter] at hmem_all
    have hne : x.1 ≠ b₂ := (decProp_eq_true _).mp hmem_all.2
    have hxU : x.1 ∈ B.toFinset ∪ R.toFinset := by
      rcases List.mem_append.mp hmem_all.1 with h1 | h2
      · obtain ⟨p, hp, heq⟩ := List.mem_map.mp h1
        have : x.1 = p := congrArg Prod.fst heq.symm
        exact Finset.mem_union_left _ (List.mem_toFinset.mpr (this ▸ hp))
      · obtain ⟨p, hp, heq⟩ := List.mem_map.mp h2
        have : x.1 = p := congrArg Prod.fst heq.symm
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr (this ▸ hp))
    have hdx : x.1.1 ≠ b₂.1 :=
      hgp.distinctX x.1 hxU b₂ (Finset.mem_union_left _ (List.mem_toFinset.mpr hb₂)) hne
    have hlt : (x.1.2 - b₂.2) / (x.1.1 - b₂.1) < a₂ := hpref_lt x hx
    simp only [ℓ₂, Line.openUpperHalf_nonVert, Line.openLowerHalf_nonVert, Set.mem_ofPred_eq,
      sideAfter,
      Bool.not_eq_true', Bool.not_not, decProp_eq_false, decProp_eq_true, not_lt, c₂]
    rcases lt_or_gt_of_ne hdx with hxl | hxr
    · have hneg : x.1.1 - b₂.1 < 0 := sub_neg.mpr hxl
      have hmul := (div_lt_iff_of_neg hneg).mp hlt
      rw [mul_sub] at hmul
      constructor <;> constructor <;> intro _ <;> linarith
    · have hpos : 0 < x.1.1 - b₂.1 := sub_pos.mpr hxr
      have hmul := (div_lt_iff₀ hpos).mp hlt
      rw [mul_sub] at hmul
      constructor <;> constructor <;> intro _ <;> linarith
  have hside_suff : ∀ x ∈ suff,
      (x.1 ∈ ℓ₂.openUpperHalf ↔ sideAfter b₂ x.1 = true) ∧
      (x.1 ∈ ℓ₂.openLowerHalf ↔ (!sideAfter b₂ x.1) = true) := by
    intro x hx
    have hmem_all := hperm.subset (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    rw [List.mem_filter] at hmem_all
    have hne : x.1 ≠ b₂ := (decProp_eq_true _).mp hmem_all.2
    have hxU : x.1 ∈ B.toFinset ∪ R.toFinset := by
      rcases List.mem_append.mp hmem_all.1 with h1 | h2
      · obtain ⟨p, hp, heq⟩ := List.mem_map.mp h1
        have : x.1 = p := congrArg Prod.fst heq.symm
        exact Finset.mem_union_left _ (List.mem_toFinset.mpr (this ▸ hp))
      · obtain ⟨p, hp, heq⟩ := List.mem_map.mp h2
        have : x.1 = p := congrArg Prod.fst heq.symm
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr (this ▸ hp))
    have hdx : x.1.1 ≠ b₂.1 :=
      hgp.distinctX x.1 hxU b₂ (Finset.mem_union_left _ (List.mem_toFinset.mpr hb₂)) hne
    have hgt : a₂ < (x.1.2 - b₂.2) / (x.1.1 - b₂.1) := hsuff_gt x hx
    simp only [ℓ₂, Line.openUpperHalf_nonVert, Line.openLowerHalf_nonVert, Set.mem_ofPred_eq,
      sideAfter,
      Bool.not_eq_true', decProp_eq_false, decProp_eq_true, not_lt, c₂]
    rcases lt_or_gt_of_ne hdx with hxl | hxr
    · have hneg : x.1.1 - b₂.1 < 0 := sub_neg.mpr hxl
      have hmul := (lt_div_iff_of_neg hneg).mp hgt
      rw [mul_sub] at hmul
      constructor <;> constructor <;> intro _ <;> linarith
    · have hpos : 0 < x.1.1 - b₂.1 := sub_pos.mpr hxr
      have hmul := (lt_div_iff₀ hpos).mp hgt
      rw [mul_sub] at hmul
      constructor <;> constructor <;> intro _ <;> linarith
  -- Rewrite `qc` using uniform geometric function `geomUp2 x := decProp (x.1 ∈ ℓ₂.openUpperHalf)`!
  let geomUp2 (x : ColoredPt) : Bool := decProp (x.1 ∈ ℓ₂.openUpperHalf)
  have hsum_eq : ∀ (l : List ColoredPt) (f : ColoredPt → Bool),
      (∀ x ∈ l, (x.1 ∈ ℓ₂.openUpperHalf ↔ f x = true) ∧
                (x.1 ∈ ℓ₂.openLowerHalf ↔ (!f x) = true)) →
      sumQuads a₁ c₁ f l = sumQuads a₁ c₁ geomUp2 l := by
    intro l f hf
    induction l with
    | nil => rfl
    | cons x rest ih =>
      simp only [sumQuads]
      have hfx : f x = geomUp2 x := by
        have h1 := (hf x (List.mem_cons_self ..)).1
        dsimp only [geomUp2]
        cases hfx' : f x
        · rw [hfx'] at h1
          exact ((decProp_eq_false _).mpr (fun hx ↦ Bool.false_ne_true (h1.mp hx))).symm
        · rw [hfx'] at h1
          exact ((decProp_eq_true _).mpr (h1.mpr rfl)).symm
      rw [hfx, ih (fun y hy ↦ hf y (List.mem_cons_of_mem _ hy))]
  have hqc_eq : qc = sumQuads a₁ c₁ geomUp2 (pref ++ suff) := by
    dsimp only [qc]
    rw [hsum_eq pref _ hside_pref, hsum_eq suff _ hside_suff, ← sumQuads_append]
  -- `pref ++ suff` is a permutation of `B'.map (·, true) ++ R'.map (·, false)`!
  have hnd_all : (((B.map (·, true)) ++ (R.map (·, false))).filter
      (fun x ↦ decProp (x.1 ≠ b₂))).Nodup := by
    apply List.Nodup.filter
    rw [List.nodup_append]
    refine ⟨hBnd.map (fun _ _ h ↦ congrArg Prod.fst h),
            hRnd.map (fun _ _ h ↦ congrArg Prod.fst h), ?_⟩
    intro x hx y hy heq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, hy'⟩ := List.mem_map.mp hy
    rw [← hy'] at heq; cases heq
  have hperm_ps : (pref ++ suff).Perm
      ((B.filter (fun b ↦ decProp (b ≠ b₂))).map (·, true) ++
       (R.filter (fun r ↦ decProp (r ≠ r₂))).map (·, false)) := by
    have hr2_ne_b2 : r₂ ≠ b₂ := fun h ↦
      Finset.disjoint_left.mp hgp.disjoint (List.mem_toFinset.mpr hb₂)
        (h ▸ List.mem_toFinset.mpr hr₂)
    have hfilt_app : (((B.map (·, true)) ++ (R.map (·, false))).filter
        (fun x ↦ decProp (x.1 ≠ b₂))) =
        (B.filter (fun b ↦ decProp (b ≠ b₂))).map (·, true) ++
        (R.filter (fun r ↦ decProp (r ≠ b₂))).map (·, false) := by
      rw [List.filter_append, List.filter_map, List.filter_map]; rfl
    have hR_eq : R.filter (fun r ↦ decProp (r ≠ b₂)) = R := by
      rw [List.filter_eq_self]
      intro r hr; simp only [decProp_eq_true]
      exact fun h ↦ Finset.disjoint_left.mp hgp.disjoint (List.mem_toFinset.mpr hb₂)
        (h ▸ List.mem_toFinset.mpr hr)
    have hR_perm : R.Perm (r₂ :: R.filter (fun r ↦ decProp (r ≠ r₂))) := by
      have hgen : ∀ (L : List (ℝ × ℝ)), L.Nodup → r₂ ∈ L →
          L.Perm (r₂ :: L.filter (fun r ↦ decProp (r ≠ r₂))) := by
        intro L hnd hmem
        induction L with
        | nil => simp at hmem
        | cons r rest ih =>
          rw [List.nodup_cons] at hnd
          rw [List.filter_cons]
          rcases List.mem_cons.mp hmem with rfl | hrest
          · have hf : decProp (r₂ ≠ r₂) = false := (decProp_eq_false _).mpr (not_not.mpr rfl)
            simp only [hf, Bool.false_eq_true, ↓reduceIte]
            have hfilt : rest.filter (fun x ↦ decProp (x ≠ r₂)) = rest := by
              rw [List.filter_eq_self]; intro x hx
              exact (decProp_eq_true _).mpr (fun h ↦ hnd.1 (h ▸ hx))
            rw [hfilt]
          · have hne : r ≠ r₂ := fun h ↦ hnd.1 (h ▸ hrest)
            have ht : decProp (r ≠ r₂) = true := (decProp_eq_true _).mpr hne
            simp only [ht, ↓reduceIte]
            exact ((ih hnd.2 hrest).cons r).trans (List.Perm.swap r₂ r _)
      exact hgen R hRnd hr₂
    have htarget : (((B.map (·, true)) ++ (R.map (·, false))).filter
        (fun x ↦ decProp (x.1 ≠ b₂))).Perm
        ((r₂, false) :: ((B.filter (fun b ↦ decProp (b ≠ b₂))).map (·, true) ++
          (R.filter (fun r ↦ decProp (r ≠ r₂))).map (·, false))) := by
      rw [hfilt_app, hR_eq]
      exact (List.Perm.append_left _ (hR_perm.map _)).trans List.perm_middle
    have hcomb : ((r₂, false) :: (pref ++ suff)).Perm
        ((r₂, false) :: ((B.filter (fun b ↦ decProp (b ≠ b₂))).map (·, true) ++
          (R.filter (fun r ↦ decProp (r ≠ r₂))).map (·, false))) :=
      List.perm_middle.symm.trans (hperm.trans htarget)
    exact hcomb.cons_inv
  -- `sumQuads` is permutation-invariant (since `QuadCounts.add` is commutative & associative)!
  have hsum_perm : ∀ {l₁ l₂ : List ColoredPt}, l₁.Perm l₂ →
      sumQuads a₁ c₁ geomUp2 l₁ = sumQuads a₁ c₁ geomUp2 l₂ := by
    intro l₁ l₂ hp
    induction hp with
    | nil => rfl
    | cons x _ ih => simp [sumQuads, ih]
    | swap x y l =>
      simp only [sumQuads, ← QuadCounts.add_assoc]
      rw [QuadCounts.add_comm (quadSingle a₁ c₁ y _) (quadSingle a₁ c₁ x _)]
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  -- Helper: compute each field of `sumQuads` on a `Nodup` blue list / red list!
  have hsum_blue : ∀ (bs : List (ℝ × ℝ)), bs.Nodup →
      (∀ b ∈ bs, b ∈ B.toFinset ∧ b ≠ b₂) →
      let q := sumQuads a₁ c₁ geomUp2 (bs.map (·, true))
      q.bUp1_Up2 =
        (bs.toFinset.filter (fun b ↦ decProp (b ∈ ℓ₁.upperHalf ∧ b ∈ ℓ₂.openUpperHalf))).card ∧
      q.bUp1_Lo2 =
        (bs.toFinset.filter (fun b ↦ decProp (b ∈ ℓ₁.upperHalf ∧ b ∈ ℓ₂.openLowerHalf))).card ∧
      q.bLo1_Up2 =
        (bs.toFinset.filter (fun b ↦ decProp (b ∈ ℓ₁.lowerHalf ∧ b ∈ ℓ₂.openUpperHalf))).card ∧
      q.bLo1_Lo2 =
        (bs.toFinset.filter (fun b ↦ decProp (b ∈ ℓ₁.lowerHalf ∧ b ∈ ℓ₂.openLowerHalf))).card ∧
      q.rOpUp1_Up2 = 0 ∧ q.rOpUp1_Lo2 = 0 ∧ q.rOpLo1_Up2 = 0 ∧ q.rOpLo1_Lo2 = 0 := by
    intro bs hnd hbs
    induction bs with
    | nil => simp [sumQuads, QuadCounts.zero]
    | cons b rest ih =>
      rw [List.nodup_cons] at hnd
      have hih := ih hnd.2 (fun x hx ↦ hbs x (List.mem_cons_of_mem _ hx))
      have hb_props := hbs b (List.mem_cons_self ..)
      have hb_not_on : b.2 ≠ a₂ * b.1 + c₂ :=
        not_on_lineThrough_b2_r2 hgp hb₂ hr₂ (Finset.mem_union_left _ hb_props.1) hb_props.2.symm
          (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb_props.1
            (h.symm ▸ List.mem_toFinset.mpr hr₂))
      have hlo2_iff : b ∈ ℓ₂.openLowerHalf ↔ (!geomUp2 (b, true)) = true := by
        simp only [ℓ₂, Line.openLowerHalf_nonVert, Line.openUpperHalf_nonVert, Set.mem_ofPred_eq,
          geomUp2,
          Bool.not_eq_true', decProp_eq_false, not_lt]
        exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h hb_not_on⟩
      have hup2_iff : b ∈ ℓ₂.openUpperHalf ↔ geomUp2 (b, true) = true := by
        simp [geomUp2]
      simp only [List.map_cons, sumQuads, QuadCounts.add, quadSingle, quadAdd, QuadCounts.zero,
        zero_add, ↓reduceIte, List.toFinset_cons, Finset.filter_insert]
      have hstep : ∀ (P : ℝ × ℝ → Prop) (fB : Bool), (P b ↔ fB = true) →
          (if fB = true then 1 else 0) + (rest.toFinset.filter (fun x ↦ decProp (P x))).card =
          (if decProp (P b) = true then insert b (rest.toFinset.filter (fun x ↦ decProp (P x)))
           else rest.toFinset.filter (fun x ↦ decProp (P x))).card := by
        intro P fB hiff
        have hnot : b ∉ rest.toFinset.filter (fun x ↦ decProp (P x)) := by simp [hnd.1]
        by_cases hP : P b
        · have hf : fB = true := hiff.mp hP
          simp [hP, hf, Finset.card_insert_of_notMem hnot, Nat.add_comm]
        · have hf : fB = false := Bool.eq_false_iff.mpr (fun h ↦ hP (hiff.mpr h))
          simp [hP, hf]
      refine ⟨?_, ?_, ?_, ?_, by omega, by omega, by omega, by omega⟩
      · rw [hih.1]; apply hstep; simp [ℓ₁, Line.upperHalf_nonVert, hup2_iff]
      · rw [hih.2.1]; apply hstep; simp [ℓ₁, Line.upperHalf_nonVert, hlo2_iff]
      · rw [hih.2.2.1]; apply hstep; simp [ℓ₁, Line.lowerHalf_nonVert, hup2_iff]
      · rw [hih.2.2.2.1]; apply hstep; simp [ℓ₁, Line.lowerHalf_nonVert, hlo2_iff]
  have hsum_red : ∀ (rs : List (ℝ × ℝ)), rs.Nodup →
      (∀ r ∈ rs, r ∈ R.toFinset ∧ r ≠ r₂) →
      let q := sumQuads a₁ c₁ geomUp2 (rs.map (·, false))
      q.bUp1_Up2 = 0 ∧ q.bUp1_Lo2 = 0 ∧ q.bLo1_Up2 = 0 ∧ q.bLo1_Lo2 = 0 ∧
      q.rOpUp1_Up2 =
        (rs.toFinset.filter (fun r ↦ decProp (r ∈ ℓ₁.openUpperHalf ∧ r ∈ ℓ₂.openUpperHalf))).card ∧
      q.rOpUp1_Lo2 =
        (rs.toFinset.filter (fun r ↦ decProp (r ∈ ℓ₁.openUpperHalf ∧ r ∈ ℓ₂.openLowerHalf))).card ∧
      q.rOpLo1_Up2 =
        (rs.toFinset.filter (fun r ↦ decProp (r ∈ ℓ₁.openLowerHalf ∧ r ∈ ℓ₂.openUpperHalf))).card ∧
      q.rOpLo1_Lo2 =
        (rs.toFinset.filter
          (fun r ↦ decProp (r ∈ ℓ₁.openLowerHalf ∧ r ∈ ℓ₂.openLowerHalf))).card := by
    intro rs hnd hrs
    induction rs with
    | nil => simp [sumQuads, QuadCounts.zero]
    | cons r rest ih =>
      rw [List.nodup_cons] at hnd
      have hih := ih hnd.2 (fun x hx ↦ hrs x (List.mem_cons_of_mem _ hx))
      have hr_props := hrs r (List.mem_cons_self ..)
      have hr_not_on : r.2 ≠ a₂ * r.1 + c₂ :=
        not_on_lineThrough_b2_r2 hgp hb₂ hr₂ (Finset.mem_union_right _ hr_props.1)
          (fun h ↦ Finset.disjoint_left.mp hgp.disjoint (List.mem_toFinset.mpr hb₂)
            (h ▸ hr_props.1)) hr_props.2.symm
      have hlo2_iff : r ∈ ℓ₂.openLowerHalf ↔ (!geomUp2 (r, false)) = true := by
        simp only [ℓ₂, Line.openLowerHalf_nonVert, Line.openUpperHalf_nonVert, Set.mem_ofPred_eq,
          geomUp2,
          Bool.not_eq_true', decProp_eq_false, not_lt]
        exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h hr_not_on⟩
      have hup2_iff : r ∈ ℓ₂.openUpperHalf ↔ geomUp2 (r, false) = true := by simp [geomUp2]
      simp only [List.map_cons, sumQuads, QuadCounts.add, quadSingle, quadAdd, QuadCounts.zero,
        zero_add, Bool.false_eq_true, ↓reduceIte, List.toFinset_cons, Finset.filter_insert]
      have hstep : ∀ (P : ℝ × ℝ → Prop) (fB : Bool), (P r ↔ fB = true) →
          (if fB = true then 1 else 0) + (rest.toFinset.filter (fun x ↦ decProp (P x))).card =
          (if decProp (P r) = true then insert r (rest.toFinset.filter (fun x ↦ decProp (P x)))
           else rest.toFinset.filter (fun x ↦ decProp (P x))).card := by
        intro P fB hiff
        have hnot : r ∉ rest.toFinset.filter (fun x ↦ decProp (P x)) := by simp [hnd.1]
        by_cases hP : P r
        · have hf : fB = true := hiff.mp hP
          simp [hP, hf, Finset.card_insert_of_notMem hnot, Nat.add_comm]
        · have hf : fB = false := Bool.eq_false_iff.mpr (fun h ↦ hP (hiff.mpr h))
          simp [hP, hf]
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · rw [hih.2.2.2.2.1]; apply hstep; rw [hup2_iff]; simp [ℓ₁, Line.openUpperHalf_nonVert]
      · rw [hih.2.2.2.2.2.1]; apply hstep; rw [hlo2_iff]; simp [ℓ₁, Line.openUpperHalf_nonVert]
      · rw [hih.2.2.2.2.2.2.1]; apply hstep; rw [hup2_iff]; simp [ℓ₁, Line.openLowerHalf_nonVert]
      · rw [hih.2.2.2.2.2.2.2]; apply hstep; rw [hlo2_iff]; simp [ℓ₁, Line.openLowerHalf_nonVert]
  rw [hqc_eq, hsum_perm hperm_ps, sumQuads_append]
  have hB_fin : (B.filter (fun b ↦ decProp (b ≠ b₂))).toFinset = B' := by
    ext x; simp [B', Finset.mem_erase, and_comm]
  have hR_fin : (R.filter (fun r ↦ decProp (r ≠ r₂))).toFinset = R' := by
    ext x; simp [R', Finset.mem_erase, and_comm]
  have hB_res := hsum_blue (B.filter (fun b ↦ decProp (b ≠ b₂))) (hBnd.filter _) (fun b hb ↦ by
    simp only [List.mem_filter, decProp_eq_true] at hb
    exact ⟨List.mem_toFinset.mpr hb.1, hb.2⟩)
  have hR_res := hsum_red (R.filter (fun r ↦ decProp (r ≠ r₂))) (hRnd.filter _) (fun r hr ↦ by
    simp only [List.mem_filter, decProp_eq_true] at hr
    exact ⟨List.mem_toFinset.mpr hr.1, hr.2⟩)
  rw [hB_fin] at hB_res
  rw [hR_fin] at hR_res
  simp only [QuadCounts.add]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Exactness of `evalSingleAt`: preserves soundness (`kb = kB`, `kr = kR`, feasibility) and beats
all 4 `SingleWedge` directions of `(ℓ₁, ℓ₂)`! -/
theorem evalSingleAt_spec {B R : List (ℝ × ℝ)}
    (hBnd : B.Nodup) (hRnd : R.Nodup) (hgp : GeneralPosition B.toFinset R.toFinset)
    (mode : OutlierMode) {b₂ r₂ : ℝ × ℝ} (hb₂ : b₂ ∈ B) (hr₂ : r₂ ∈ R)
    (a₁ c₁ : ℝ) (hne : a₁ ≠ slopeFrom b₂ r₂)
    {pref suff : List ColoredPt}
    (hperm : (pref ++ (r₂, false) :: suff).Perm
      (((B.map (·, true)) ++ (R.map (·, false))).filter (fun x ↦ decProp (x.1 ≠ b₂))))
    (hpref_lt : ∀ x ∈ pref, slopeFrom b₂ x.1 < slopeFrom b₂ r₂)
    (hsuff_gt : ∀ x ∈ suff, slopeFrom b₂ r₂ < slopeFrom b₂ x.1)
    (best : ScoredCand SingleWedge)
    (hbest : best.kb = kB B.toFinset best.wedge.region ∧
             best.kr = kR R.toFinset best.wedge.region ∧
             mode.feasible best.kb best.kr) :
    let a₂ := slopeFrom b₂ r₂
    let c₂ := b₂.2 - a₂ * b₂.1
    let qc := (sumQuads a₁ c₁ (fun x ↦ !sideAfter b₂ x.1) pref).add
              (sumQuads a₁ c₁ (fun x ↦ sideAfter b₂ x.1) suff)
    let out := evalSingleAt mode B.length a₁ c₁ a₂ c₂ hne b₂ qc best
    out.kb = kB B.toFinset out.wedge.region ∧
    out.kr = kR R.toFinset out.wedge.region ∧
    mode.feasible out.kb out.kr ∧
    mode.score out.kb out.kr ≤ mode.score best.kb best.kr ∧
    ∀ W : SingleWedge,
      ((W.line1 = .nonVert a₁ c₁ ∧ W.line2 = .nonVert a₂ c₂) ∨
       (W.line1 = .nonVert a₂ c₂ ∧ W.line2 = .nonVert a₁ c₁)) →
      mode.feasible (kB B.toFinset W.region) (kR R.toFinset W.region) →
      mode.score out.kb out.kr ≤
        mode.score (kB B.toFinset W.region) (kR R.toFinset W.region) := by
  intro a₂ c₂ qc out
  have hqc := quadCounts_eq_finset_cards hBnd hRnd hgp hb₂ hr₂ a₁ c₁ hperm hpref_lt hsuff_gt
  have hBcard : B.length = B.toFinset.card := (List.toFinset_card_of_nodup hBnd).symm
  let ℓ₁ : Line := .nonVert a₁ c₁
  let ℓ₂ : Line := .nonVert a₂ c₂
  have hb2_on2 : b₂ ∈ ℓ₂.upperHalf ∧ b₂ ∈ ℓ₂.lowerHalf := by
    simp [ℓ₂, c₂, Line.upperHalf_nonVert, Line.lowerHalf_nonVert]
  have hr2_not_int2 : r₂ ∉ ℓ₂.openUpperHalf ∧ r₂ ∉ ℓ₂.openLowerHalf := by
    have hdx : b₂.1 ≠ r₂.1 :=
      hgp.distinctX b₂ (Finset.mem_union_left _ (List.mem_toFinset.mpr hb₂))
        r₂ (Finset.mem_union_right _ (List.mem_toFinset.mpr hr₂))
        (fun h ↦ Finset.disjoint_left.mp hgp.disjoint (List.mem_toFinset.mpr hb₂)
          (h ▸ List.mem_toFinset.mpr hr₂))
    have hne0 : r₂.1 - b₂.1 ≠ 0 := sub_ne_zero.mpr hdx.symm
    have hval : a₂ * r₂.1 + c₂ = r₂.2 := by dsimp only [c₂, a₂, slopeFrom]; field_simp [hne0]; ring
    simp [ℓ₂, Line.openUpperHalf_nonVert, Line.openLowerHalf_nonVert, hval]
  -- Helper computing `kB` and `kR` for any `(s₁, s₂)` quadrant of `(ℓ₁, ℓ₂)`!
  have hquad_exact : ∀ (W : SingleWedge) (s₁ s₂ : HalfSide),
      W.region = (match s₁ with | .upper => ℓ₁.upperHalf | .lower => ℓ₁.lowerHalf) ∩
                 (match s₂ with | .upper => ℓ₂.upperHalf | .lower => ℓ₂.lowerHalf) →
      kB B.toFinset W.region =
        B.length -
          ((match s₁, s₂ with
            | .upper, .upper => qc.bUp1_Up2
            | .upper, .lower => qc.bUp1_Lo2
            | .lower, .upper => qc.bLo1_Up2
            | .lower, .lower => qc.bLo1_Lo2) +
           if decProp (match s₁ with | .upper => a₁ * b₂.1 + c₁ ≤ b₂.2
                                     | .lower => b₂.2 ≤ a₁ * b₂.1 + c₁) then 1 else 0) ∧
      kR R.toFinset W.region =
        match s₁, s₂ with
        | .upper, .upper => qc.rOpUp1_Up2
        | .upper, .lower => qc.rOpUp1_Lo2
        | .lower, .upper => qc.rOpLo1_Up2
        | .lower, .lower => qc.rOpLo1_Lo2 := by
    intro W s₁ s₂ hreg
    have hsumB := kB_add_mem_eq_card_of_isClosed (B := B.toFinset) W.isClosed_region
    have hB_split : (B.toFinset.filter (fun b ↦ decProp (b ∈ W.region))).card =
        ((B.toFinset.erase b₂).filter (fun b ↦ decProp (b ∈ W.region))).card +
        (if decProp (b₂ ∈ W.region) then 1 else 0) := by
      have hmem : b₂ ∈ B.toFinset := List.mem_toFinset.mpr hb₂
      have hins : insert b₂ (B.toFinset.erase b₂) = B.toFinset := Finset.insert_erase hmem
      conv_lhs => rw [← hins, Finset.filter_insert]
      have hnot : b₂ ∉ (B.toFinset.erase b₂).filter (fun b ↦ decProp (b ∈ W.region)) := by simp
      split_ifs <;> simp [Finset.card_insert_of_notMem hnot, Nat.add_comm]
    have hB_other_eq : ∀ b ∈ B.toFinset.erase b₂,
        (b ∈ ℓ₂.upperHalf ↔ b ∈ ℓ₂.openUpperHalf) ∧
        (b ∈ ℓ₂.lowerHalf ↔ b ∈ ℓ₂.openLowerHalf) := fun b hb ↦ by
      have hne_b : b ≠ b₂ := (Finset.mem_erase.mp hb).1
      have hbB : b ∈ B.toFinset := (Finset.mem_erase.mp hb).2
      have hnot_on : b.2 ≠ a₂ * b.1 + c₂ :=
        not_on_lineThrough_b2_r2 hgp hb₂ hr₂ (Finset.mem_union_left _ hbB) hne_b.symm
          (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hbB
            (h.symm ▸ List.mem_toFinset.mpr hr₂))
      simp only [ℓ₂, Line.upperHalf_nonVert, Line.lowerHalf_nonVert, Line.openUpperHalf_nonVert,
        Line.openLowerHalf_nonVert,
        Set.mem_ofPred_eq]
      exact ⟨⟨fun h ↦ lt_of_le_of_ne h hnot_on.symm, le_of_lt⟩,
             ⟨fun h ↦ lt_of_le_of_ne h hnot_on, le_of_lt⟩⟩
    have hint_eq : interior W.region =
        (match s₁ with | .upper => ℓ₁.openUpperHalf | .lower => ℓ₁.openLowerHalf) ∩
        (match s₂ with | .upper => ℓ₂.openUpperHalf | .lower => ℓ₂.openLowerHalf) := by
      cases s₁ <;> cases s₂ <;> dsimp only at hreg ⊢ <;>
        rw [hreg, interior_inter] <;>
        simp only [Line.interior_upperHalf, Line.interior_lowerHalf]
    cases s₁ <;> cases s₂ <;> dsimp only at hreg hint_eq ⊢
    · have hcard_er : ((B.toFinset.erase b₂).filter (fun b ↦ decProp (b ∈ W.region))).card =
          qc.bUp1_Up2 := by
        rw [hqc.1]; congr 1; apply Finset.filter_congr; intro b hb
        rw [hreg]; simp only [Set.mem_inter_iff, (hB_other_eq b hb).1]; rfl
      have hb2_in : (b₂ ∈ W.region) ↔ a₁ * b₂.1 + c₁ ≤ b₂.2 := by
        rw [hreg, Set.mem_inter_iff]; simp only [hb2_on2.1, and_true]; rfl
      have hif_eq : (if decProp (b₂ ∈ W.region) then 1 else 0) =
          (if decProp (a₁ * b₂.1 + c₁ ≤ b₂.2) then 1 else 0) := by
        by_cases h : b₂ ∈ W.region
        · have h' := hb2_in.mp h; simp [h, h']
        · have h' := mt hb2_in.mpr h; simp [h, h']
      refine ⟨by rw [hBcard]; omega, ?_⟩
      rw [kR_eq_card, hqc.2.2.2.2.1]; congr 1; ext r
      simp only [mem_redOutliers, Finset.mem_filter, Finset.mem_erase, decProp_eq_true, hint_eq]
      exact ⟨fun ⟨hr, hm⟩ ↦ ⟨⟨fun heq ↦ hr2_not_int2.1 (heq ▸ hm.2), hr⟩, hm⟩,
        fun ⟨⟨_, hr⟩, hm⟩ ↦ ⟨hr, hm⟩⟩
    · have hcard_er : ((B.toFinset.erase b₂).filter (fun b ↦ decProp (b ∈ W.region))).card =
          qc.bUp1_Lo2 := by
        rw [hqc.2.1]; congr 1; apply Finset.filter_congr; intro b hb
        rw [hreg]; simp only [Set.mem_inter_iff, (hB_other_eq b hb).2]; rfl
      have hb2_in : (b₂ ∈ W.region) ↔ a₁ * b₂.1 + c₁ ≤ b₂.2 := by
        rw [hreg, Set.mem_inter_iff]; simp only [hb2_on2.2, and_true]; rfl
      have hif_eq : (if decProp (b₂ ∈ W.region) then 1 else 0) =
          (if decProp (a₁ * b₂.1 + c₁ ≤ b₂.2) then 1 else 0) := by
        by_cases h : b₂ ∈ W.region
        · have h' := hb2_in.mp h; simp [h, h']
        · have h' := mt hb2_in.mpr h; simp [h, h']
      refine ⟨by rw [hBcard]; omega, ?_⟩
      rw [kR_eq_card, hqc.2.2.2.2.2.1]; congr 1; ext r
      simp only [mem_redOutliers, Finset.mem_filter, Finset.mem_erase, decProp_eq_true, hint_eq]
      exact ⟨fun ⟨hr, hm⟩ ↦ ⟨⟨fun heq ↦ hr2_not_int2.2 (heq ▸ hm.2), hr⟩, hm⟩,
        fun ⟨⟨_, hr⟩, hm⟩ ↦ ⟨hr, hm⟩⟩
    · have hcard_er : ((B.toFinset.erase b₂).filter (fun b ↦ decProp (b ∈ W.region))).card =
          qc.bLo1_Up2 := by
        rw [hqc.2.2.1]; congr 1; apply Finset.filter_congr; intro b hb
        rw [hreg]; simp only [Set.mem_inter_iff, (hB_other_eq b hb).1]; rfl
      have hb2_in : (b₂ ∈ W.region) ↔ b₂.2 ≤ a₁ * b₂.1 + c₁ := by
        rw [hreg, Set.mem_inter_iff]; simp only [hb2_on2.1, and_true]; rfl
      have hif_eq : (if decProp (b₂ ∈ W.region) then 1 else 0) =
          (if decProp (b₂.2 ≤ a₁ * b₂.1 + c₁) then 1 else 0) := by
        by_cases h : b₂ ∈ W.region
        · have h' := hb2_in.mp h; simp [h, h']
        · have h' := mt hb2_in.mpr h; simp [h, h']
      refine ⟨by rw [hBcard]; omega, ?_⟩
      rw [kR_eq_card, hqc.2.2.2.2.2.2.1]; congr 1; ext r
      simp only [mem_redOutliers, Finset.mem_filter, Finset.mem_erase, decProp_eq_true, hint_eq]
      exact ⟨fun ⟨hr, hm⟩ ↦ ⟨⟨fun heq ↦ hr2_not_int2.1 (heq ▸ hm.2), hr⟩, hm⟩,
        fun ⟨⟨_, hr⟩, hm⟩ ↦ ⟨hr, hm⟩⟩
    · have hcard_er : ((B.toFinset.erase b₂).filter (fun b ↦ decProp (b ∈ W.region))).card =
          qc.bLo1_Lo2 := by
        rw [hqc.2.2.2.1]; congr 1; apply Finset.filter_congr; intro b hb
        rw [hreg]; simp only [Set.mem_inter_iff, (hB_other_eq b hb).2]; rfl
      have hb2_in : (b₂ ∈ W.region) ↔ b₂.2 ≤ a₁ * b₂.1 + c₁ := by
        rw [hreg, Set.mem_inter_iff]; simp only [hb2_on2.2, and_true]; rfl
      have hif_eq : (if decProp (b₂ ∈ W.region) then 1 else 0) =
          (if decProp (b₂.2 ≤ a₁ * b₂.1 + c₁) then 1 else 0) := by
        by_cases h : b₂ ∈ W.region
        · have h' := hb2_in.mp h; simp [h, h']
        · have h' := mt hb2_in.mpr h; simp [h, h']
      refine ⟨by rw [hBcard]; omega, ?_⟩
      rw [kR_eq_card, hqc.2.2.2.2.2.2.2]; congr 1; ext r
      simp only [mem_redOutliers, Finset.mem_filter, Finset.mem_erase, decProp_eq_true, hint_eq]
      exact ⟨fun ⟨hr, hm⟩ ↦ ⟨⟨fun heq ↦ hr2_not_int2.2 (heq ▸ hm.2), hr⟩, hm⟩,
        fun ⟨⟨_, hr⟩, hm⟩ ↦ ⟨hr, hm⟩⟩
  -- Helper: chain of `pickBetter` over 4 valid candidates!
  have hpick_valid : ∀ (b c : ScoredCand SingleWedge),
      (b.kb = kB B.toFinset b.wedge.region ∧ b.kr = kR R.toFinset b.wedge.region ∧
        mode.feasible b.kb b.kr) →
      (c.kb = kB B.toFinset c.wedge.region ∧ c.kr = kR R.toFinset c.wedge.region) →
      let r := pickBetter mode b c
      r.kb = kB B.toFinset r.wedge.region ∧ r.kr = kR R.toFinset r.wedge.region ∧
      mode.feasible r.kb r.kr := by
    intro b c hb hc
    refine ⟨?_, ?_, pickBetter_feasible mode b c hb.2.2⟩
    · unfold pickBetter; split_ifs <;> first | exact hb.1 | exact hc.1
    · unfold pickBetter; split_ifs <;> first | exact hb.2.1 | exact hc.2
  dsimp only [out, evalSingleAt]
  by_cases hlt : a₁ < a₂
  · simp only [hlt, ↓reduceDIte]
    set cN : ScoredCand SingleWedge :=
      ⟨⟨.nonVert a₁ c₁, .nonVert a₂ c₂, WithBot.coe_lt_coe.mpr hlt, .north⟩,
        B.length - (qc.bUp1_Up2 + if decProp (a₁ * b₂.1 + c₁ ≤ b₂.2) then 1 else 0),
        qc.rOpUp1_Up2⟩
    set cE : ScoredCand SingleWedge :=
      ⟨⟨.nonVert a₁ c₁, .nonVert a₂ c₂, WithBot.coe_lt_coe.mpr hlt, .east⟩,
        B.length - (qc.bUp1_Lo2 + if decProp (a₁ * b₂.1 + c₁ ≤ b₂.2) then 1 else 0),
        qc.rOpUp1_Lo2⟩
    set cS : ScoredCand SingleWedge :=
      ⟨⟨.nonVert a₁ c₁, .nonVert a₂ c₂, WithBot.coe_lt_coe.mpr hlt, .south⟩,
        B.length - (qc.bLo1_Lo2 + if decProp (b₂.2 ≤ a₁ * b₂.1 + c₁) then 1 else 0),
        qc.rOpLo1_Lo2⟩
    set cW : ScoredCand SingleWedge :=
      ⟨⟨.nonVert a₁ c₁, .nonVert a₂ c₂, WithBot.coe_lt_coe.mpr hlt, .west⟩,
        B.length - (qc.bLo1_Up2 + if decProp (b₂.2 ≤ a₁ * b₂.1 + c₁) then 1 else 0),
        qc.rOpLo1_Up2⟩
    have hcN : kB B.toFinset cN.wedge.region = cN.kb ∧ kR R.toFinset cN.wedge.region = cN.kr :=
      hquad_exact cN.wedge .upper .upper rfl
    have hcE : kB B.toFinset cE.wedge.region = cE.kb ∧ kR R.toFinset cE.wedge.region = cE.kr :=
      hquad_exact cE.wedge .upper .lower rfl
    have hcS : kB B.toFinset cS.wedge.region = cS.kb ∧ kR R.toFinset cS.wedge.region = cS.kr :=
      hquad_exact cS.wedge .lower .lower rfl
    have hcW : kB B.toFinset cW.wedge.region = cW.kb ∧ kR R.toFinset cW.wedge.region = cW.kr :=
      hquad_exact cW.wedge .lower .upper rfl
    have hv1 := hpick_valid best cN hbest ⟨hcN.1.symm, hcN.2.symm⟩
    have hv2 := hpick_valid _ cE hv1 ⟨hcE.1.symm, hcE.2.symm⟩
    have hv3 := hpick_valid _ cS hv2 ⟨hcS.1.symm, hcS.2.symm⟩
    have hv4 := hpick_valid _ cW hv3 ⟨hcW.1.symm, hcW.2.symm⟩
    have hle1 := pickBetter_le_left mode best cN hbest.2.2
    have hle2 := pickBetter_le_left mode _ cE hv1.2.2
    have hle3 := pickBetter_le_left mode _ cS hv2.2.2
    have hle4 := pickBetter_le_left mode _ cW hv3.2.2
    refine ⟨hv4.1, hv4.2.1, hv4.2.2, by omega, fun W hlines hfeas ↦ ?_⟩
    rcases hlines with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩
    · cases hd : W.dir with
      | north =>
        have hW : W = cN.wedge := by ext <;> simp [cN, hl1, hl2, hd]
        rw [hW, hcN.1, hcN.2] at hfeas ⊢
        have hr := pickBetter_le_right mode best cN hfeas; omega
      | east =>
        have hW : W = cE.wedge := by ext <;> simp [cE, hl1, hl2, hd]
        rw [hW, hcE.1, hcE.2] at hfeas ⊢
        have hr := pickBetter_le_right mode (pickBetter mode best cN) cE hfeas; omega
      | south =>
        have hW : W = cS.wedge := by ext <;> simp [cS, hl1, hl2, hd]
        rw [hW, hcS.1, hcS.2] at hfeas ⊢
        have hr := pickBetter_le_right mode
          (pickBetter mode (pickBetter mode best cN) cE) cS hfeas
        omega
      | west =>
        have hW : W = cW.wedge := by ext <;> simp [cW, hl1, hl2, hd]
        rw [hW, hcW.1, hcW.2] at hfeas ⊢
        have hr := pickBetter_le_right mode
          (pickBetter mode (pickBetter mode (pickBetter mode best cN) cE) cS) cW hfeas
        omega
    · exfalso; have hsl := W.slope_lt
      rw [hl1, hl2, Line.slopeVal_nonVert, Line.slopeVal_nonVert,
        WithBot.coe_lt_coe] at hsl; linarith
  · simp only [hlt, ↓reduceDIte]
    have hgt : a₂ < a₁ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    set cN : ScoredCand SingleWedge :=
      ⟨⟨.nonVert a₂ c₂, .nonVert a₁ c₁, WithBot.coe_lt_coe.mpr hgt, .north⟩,
        B.length - (qc.bUp1_Up2 + if decProp (a₁ * b₂.1 + c₁ ≤ b₂.2) then 1 else 0),
        qc.rOpUp1_Up2⟩
    set cE : ScoredCand SingleWedge :=
      ⟨⟨.nonVert a₂ c₂, .nonVert a₁ c₁, WithBot.coe_lt_coe.mpr hgt, .east⟩,
        B.length - (qc.bLo1_Up2 + if decProp (b₂.2 ≤ a₁ * b₂.1 + c₁) then 1 else 0),
        qc.rOpLo1_Up2⟩
    set cS : ScoredCand SingleWedge :=
      ⟨⟨.nonVert a₂ c₂, .nonVert a₁ c₁, WithBot.coe_lt_coe.mpr hgt, .south⟩,
        B.length - (qc.bLo1_Lo2 + if decProp (b₂.2 ≤ a₁ * b₂.1 + c₁) then 1 else 0),
        qc.rOpLo1_Lo2⟩
    set cW : ScoredCand SingleWedge :=
      ⟨⟨.nonVert a₂ c₂, .nonVert a₁ c₁, WithBot.coe_lt_coe.mpr hgt, .west⟩,
        B.length - (qc.bUp1_Lo2 + if decProp (a₁ * b₂.1 + c₁ ≤ b₂.2) then 1 else 0),
        qc.rOpUp1_Lo2⟩
    have hcN : kB B.toFinset cN.wedge.region = cN.kb ∧ kR R.toFinset cN.wedge.region = cN.kr :=
      hquad_exact cN.wedge .upper .upper (by
        rw [SingleWedge.region_of_north rfl, northRegion_eq_inter, Set.inter_comm])
    have hcE : kB B.toFinset cE.wedge.region = cE.kb ∧ kR R.toFinset cE.wedge.region = cE.kr :=
      hquad_exact cE.wedge .lower .upper (by
        rw [SingleWedge.region_of_east rfl, eastRegion_eq_inter, Set.inter_comm])
    have hcS : kB B.toFinset cS.wedge.region = cS.kb ∧ kR R.toFinset cS.wedge.region = cS.kr :=
      hquad_exact cS.wedge .lower .lower (by
        rw [SingleWedge.region_of_south rfl, southRegion_eq_inter, Set.inter_comm])
    have hcW : kB B.toFinset cW.wedge.region = cW.kb ∧ kR R.toFinset cW.wedge.region = cW.kr :=
      hquad_exact cW.wedge .upper .lower (by
        rw [SingleWedge.region_of_west rfl, westRegion_eq_inter, Set.inter_comm])
    have hv1 := hpick_valid best cN hbest ⟨hcN.1.symm, hcN.2.symm⟩
    have hv2 := hpick_valid _ cE hv1 ⟨hcE.1.symm, hcE.2.symm⟩
    have hv3 := hpick_valid _ cS hv2 ⟨hcS.1.symm, hcS.2.symm⟩
    have hv4 := hpick_valid _ cW hv3 ⟨hcW.1.symm, hcW.2.symm⟩
    have hle1 := pickBetter_le_left mode best cN hbest.2.2
    have hle2 := pickBetter_le_left mode _ cE hv1.2.2
    have hle3 := pickBetter_le_left mode _ cS hv2.2.2
    have hle4 := pickBetter_le_left mode _ cW hv3.2.2
    refine ⟨hv4.1, hv4.2.1, hv4.2.2, by omega, fun W hlines hfeas ↦ ?_⟩
    rcases hlines with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩
    · exfalso; have hsl := W.slope_lt
      rw [hl1, hl2, Line.slopeVal_nonVert, Line.slopeVal_nonVert,
        WithBot.coe_lt_coe] at hsl; linarith
    · cases hd : W.dir with
      | north =>
        have hW : W = cN.wedge := by ext <;> simp [cN, hl1, hl2, hd]
        rw [hW, hcN.1, hcN.2] at hfeas ⊢
        have hr := pickBetter_le_right mode best cN hfeas; omega
      | east =>
        have hW : W = cE.wedge := by ext <;> simp [cE, hl1, hl2, hd]
        rw [hW, hcE.1, hcE.2] at hfeas ⊢
        have hr := pickBetter_le_right mode (pickBetter mode best cN) cE hfeas; omega
      | south =>
        have hW : W = cS.wedge := by ext <;> simp [cS, hl1, hl2, hd]
        rw [hW, hcS.1, hcS.2] at hfeas ⊢
        have hr := pickBetter_le_right mode
          (pickBetter mode (pickBetter mode best cN) cE) cS hfeas
        omega
      | west =>
        have hW : W = cW.wedge := by ext <;> simp [cW, hl1, hl2, hd]
        rw [hW, hcW.1, hcW.2] at hfeas ⊢
        have hr := pickBetter_le_right mode
          (pickBetter mode (pickBetter mode (pickBetter mode best cN) cE) cS) cW hfeas
        omega

/-- Exactness of `evalDoubleAt`: preserves soundness (`kb = kB`, `kr = kR`, feasibility) and beats
both `DoubleWedge` kinds (`bowtie`, `hourglass`) of `(ℓ₁, ℓ₂)`! -/
theorem evalDoubleAt_spec {B R : List (ℝ × ℝ)}
    (hBnd : B.Nodup) (hRnd : R.Nodup) (hgp : GeneralPosition B.toFinset R.toFinset)
    (mode : OutlierMode) {b₂ r₂ : ℝ × ℝ} (hb₂ : b₂ ∈ B) (hr₂ : r₂ ∈ R)
    (a₁ c₁ : ℝ) (hne : a₁ ≠ slopeFrom b₂ r₂)
    {pref suff : List ColoredPt}
    (hperm : (pref ++ (r₂, false) :: suff).Perm
      (((B.map (·, true)) ++ (R.map (·, false))).filter (fun x ↦ decProp (x.1 ≠ b₂))))
    (hpref_lt : ∀ x ∈ pref, slopeFrom b₂ x.1 < slopeFrom b₂ r₂)
    (hsuff_gt : ∀ x ∈ suff, slopeFrom b₂ r₂ < slopeFrom b₂ x.1)
    (best : ScoredCand DoubleWedge)
    (hbest : best.kb = kB B.toFinset best.wedge.region ∧
             best.kr = kR R.toFinset best.wedge.region ∧
             mode.feasible best.kb best.kr) :
    let a₂ := slopeFrom b₂ r₂
    let c₂ := b₂.2 - a₂ * b₂.1
    let qc := (sumQuads a₁ c₁ (fun x ↦ !sideAfter b₂ x.1) pref).add
              (sumQuads a₁ c₁ (fun x ↦ sideAfter b₂ x.1) suff)
    let out := evalDoubleAt mode B.length a₁ c₁ a₂ c₂ hne qc best
    out.kb = kB B.toFinset out.wedge.region ∧
    out.kr = kR R.toFinset out.wedge.region ∧
    mode.feasible out.kb out.kr ∧
    mode.score out.kb out.kr ≤ mode.score best.kb best.kr ∧
    ∀ W : DoubleWedge,
      ((W.line1 = .nonVert a₁ c₁ ∧ W.line2 = .nonVert a₂ c₂) ∨
       (W.line1 = .nonVert a₂ c₂ ∧ W.line2 = .nonVert a₁ c₁)) →
      mode.feasible (kB B.toFinset W.region) (kR R.toFinset W.region) →
      mode.score out.kb out.kr ≤
        mode.score (kB B.toFinset W.region) (kR R.toFinset W.region) := by
  intro a₂ c₂ qc out
  have hqc := quadCounts_eq_finset_cards hBnd hRnd hgp hb₂ hr₂ a₁ c₁ hperm hpref_lt hsuff_gt
  have hBcard : B.length = B.toFinset.card := (List.toFinset_card_of_nodup hBnd).symm
  let ℓ₁ : Line := .nonVert a₁ c₁
  let ℓ₂ : Line := .nonVert a₂ c₂
  have hb2_on2 : b₂ ∈ ℓ₂.upperHalf ∧ b₂ ∈ ℓ₂.lowerHalf := by
    simp [ℓ₂, c₂, Line.upperHalf_nonVert, Line.lowerHalf_nonVert]
  have hr2_not_int2 : r₂ ∉ ℓ₂.openUpperHalf ∧ r₂ ∉ ℓ₂.openLowerHalf := by
    have hdx : b₂.1 ≠ r₂.1 :=
      hgp.distinctX b₂ (Finset.mem_union_left _ (List.mem_toFinset.mpr hb₂))
        r₂ (Finset.mem_union_right _ (List.mem_toFinset.mpr hr₂))
        (fun h ↦ Finset.disjoint_left.mp hgp.disjoint (List.mem_toFinset.mpr hb₂)
          (h ▸ List.mem_toFinset.mpr hr₂))
    have hne0 : r₂.1 - b₂.1 ≠ 0 := sub_ne_zero.mpr hdx.symm
    have hval : a₂ * r₂.1 + c₂ = r₂.2 := by dsimp only [c₂, a₂, slopeFrom]; field_simp [hne0]; ring
    simp [ℓ₂, Line.openUpperHalf_nonVert, Line.openLowerHalf_nonVert, hval]
  have hB_other_eq : ∀ b ∈ B.toFinset.erase b₂,
      (b ∈ ℓ₂.upperHalf ↔ b ∈ ℓ₂.openUpperHalf) ∧
      (b ∈ ℓ₂.lowerHalf ↔ b ∈ ℓ₂.openLowerHalf) := fun b hb ↦ by
    have hne_b : b ≠ b₂ := (Finset.mem_erase.mp hb).1
    have hbB : b ∈ B.toFinset := (Finset.mem_erase.mp hb).2
    have hnot_on : b.2 ≠ a₂ * b.1 + c₂ :=
      not_on_lineThrough_b2_r2 hgp hb₂ hr₂ (Finset.mem_union_left _ hbB) hne_b.symm
        (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hbB
          (h.symm ▸ List.mem_toFinset.mpr hr₂))
    simp only [ℓ₂, Line.upperHalf_nonVert, Line.lowerHalf_nonVert, Line.openUpperHalf_nonVert,
      Line.openLowerHalf_nonVert,
      Set.mem_ofPred_eq]
    exact ⟨⟨fun h ↦ lt_of_le_of_ne h hnot_on.symm, le_of_lt⟩,
           ⟨fun h ↦ lt_of_le_of_ne h hnot_on, le_of_lt⟩⟩
  have hdw_exact : ∀ (W : DoubleWedge),
      ((W.line1 = ℓ₁ ∧ W.line2 = ℓ₂) ∨ (W.line1 = ℓ₂ ∧ W.line2 = ℓ₁)) →
      kB B.toFinset W.region =
        B.length - (match W.kind with
          | .bowtie => qc.bUp1_Lo2 + qc.bLo1_Up2 + 1
          | .hourglass => qc.bUp1_Up2 + qc.bLo1_Lo2 + 1) ∧
      kR R.toFinset W.region =
        match W.kind with
        | .bowtie => qc.rOpUp1_Lo2 + qc.rOpLo1_Up2
        | .hourglass => qc.rOpUp1_Up2 + qc.rOpLo1_Lo2 := by
    intro W hlines
    have hreg_eq : W.region = match W.kind with
        | .bowtie => (ℓ₁.upperHalf ∩ ℓ₂.lowerHalf) ∪ (ℓ₁.lowerHalf ∩ ℓ₂.upperHalf)
        | .hourglass => (ℓ₁.upperHalf ∩ ℓ₂.upperHalf) ∪ (ℓ₁.lowerHalf ∩ ℓ₂.lowerHalf) := by
      rcases hlines with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases hk : W.kind <;>
        simp [DoubleWedge.region_of_bowtie, DoubleWedge.region_of_hourglass, eastRegion_eq_inter,
          westRegion_eq_inter, northRegion_eq_inter,
          southRegion_eq_inter, h1, h2, hk,
          Set.inter_comm, Set.union_comm]
    have hint_eq : interior W.region = match W.kind with
        | .bowtie => (ℓ₁.openUpperHalf ∩ ℓ₂.openLowerHalf) ∪ (ℓ₁.openLowerHalf ∩ ℓ₂.openUpperHalf)
        | .hourglass =>
            (ℓ₁.openUpperHalf ∩ ℓ₂.openUpperHalf) ∪ (ℓ₁.openLowerHalf ∩ ℓ₂.openLowerHalf) := by
      rw [W.interior_region]
      rcases hlines with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases hk : W.kind <;> simp [h1, h2]
      · cases hk : W.kind <;> simp [h1, h2, Set.inter_comm, Set.union_comm]
    have hb2_in : b₂ ∈ W.region := by
      rw [hreg_eq]
      rcases le_total (a₁ * b₂.1 + c₁) b₂.2 with h | h <;> cases W.kind
      · exact Or.inl ⟨h, hb2_on2.2⟩
      · exact Or.inl ⟨h, hb2_on2.1⟩
      · exact Or.inr ⟨h, hb2_on2.1⟩
      · exact Or.inr ⟨h, hb2_on2.2⟩
    have hsumB := kB_add_mem_eq_card_of_isClosed (B := B.toFinset) W.isClosed_region
    have hB_split : (B.toFinset.filter (fun b ↦ decProp (b ∈ W.region))).card =
        ((B.toFinset.erase b₂).filter (fun b ↦ decProp (b ∈ W.region))).card + 1 := by
      have hmem : b₂ ∈ B.toFinset := List.mem_toFinset.mpr hb₂
      have hins : insert b₂ (B.toFinset.erase b₂) = B.toFinset := Finset.insert_erase hmem
      conv_lhs => rw [← hins, Finset.filter_insert]
      have hnot : b₂ ∉ (B.toFinset.erase b₂).filter (fun b ↦ decProp (b ∈ W.region)) := by simp
      simp [hb2_in, Finset.card_insert_of_notMem hnot]
    have hR_eq : kR R.toFinset W.region =
        ((R.toFinset.erase r₂).filter (fun r ↦ decProp (r ∈ interior W.region))).card := by
      rw [kR_eq_card]; congr 1; ext r
      simp only [mem_redOutliers, Finset.mem_filter, Finset.mem_erase, decProp_eq_true]
      constructor
      · rintro ⟨hr, hint⟩
        refine ⟨⟨fun heq ↦ ?_, hr⟩, hint⟩
        rw [heq, hint_eq] at hint
        cases hk : W.kind <;> rw [hk] at hint <;> rcases hint with ⟨_, h⟩ | ⟨_, h⟩ <;>
          first | exact hr2_not_int2.1 h | exact hr2_not_int2.2 h
      · rintro ⟨⟨_, hr⟩, hint⟩; exact ⟨hr, hint⟩
    have hdisj2 : ∀ p : ℝ × ℝ, ¬ (p ∈ ℓ₂.openUpperHalf ∧ p ∈ ℓ₂.openLowerHalf) := by
      intro p ⟨h1, h2⟩
      simp only [ℓ₂, Line.openUpperHalf_nonVert, Line.openLowerHalf_nonVert,
        Set.mem_ofPred_eq] at h1 h2; linarith
    constructor
    · cases hk : W.kind <;> rw [hk] at hreg_eq
      · have hfilt : (B.toFinset.erase b₂).filter (fun b ↦ decProp (b ∈ W.region)) =
            ((B.toFinset.erase b₂).filter
              (fun b ↦ decProp (b ∈ ℓ₁.upperHalf ∧ b ∈ ℓ₂.openLowerHalf))) ∪
            ((B.toFinset.erase b₂).filter
              (fun b ↦ decProp (b ∈ ℓ₁.lowerHalf ∧ b ∈ ℓ₂.openUpperHalf))) := by
          ext b; simp only [Finset.mem_union, Finset.mem_filter, decProp_eq_true]
          constructor
          · rintro ⟨hb, hm⟩; rw [hreg_eq] at hm
            rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨hb, h1, (hB_other_eq b hb).2.mp h2⟩
            · exact Or.inr ⟨hb, h1, (hB_other_eq b hb).1.mp h2⟩
          · rintro (⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩) <;> refine ⟨hb, ?_⟩ <;> rw [hreg_eq]
            · exact Or.inl ⟨h1, (hB_other_eq b hb).2.mpr h2⟩
            · exact Or.inr ⟨h1, (hB_other_eq b hb).1.mpr h2⟩
        have hdj : Disjoint
            ((B.toFinset.erase b₂).filter
              (fun b ↦ decProp (b ∈ ℓ₁.upperHalf ∧ b ∈ ℓ₂.openLowerHalf)))
            ((B.toFinset.erase b₂).filter
              (fun b ↦ decProp (b ∈ ℓ₁.lowerHalf ∧ b ∈ ℓ₂.openUpperHalf))) := by
          rw [Finset.disjoint_left]; intro b h1 h2
          simp only [Finset.mem_filter, decProp_eq_true] at h1 h2
          exact hdisj2 b ⟨h2.2.2, h1.2.2⟩
        rw [hfilt, Finset.card_union_of_disjoint hdj, ← hqc.2.1, ← hqc.2.2.1] at hB_split
        change (B.toFinset.filter (fun b ↦ decProp (b ∈ W.region))).card =
          qc.bUp1_Lo2 + qc.bLo1_Up2 + 1 at hB_split
        dsimp only; rw [hBcard, ← hsumB, hB_split]; omega
      · have hfilt : (B.toFinset.erase b₂).filter (fun b ↦ decProp (b ∈ W.region)) =
            ((B.toFinset.erase b₂).filter
              (fun b ↦ decProp (b ∈ ℓ₁.upperHalf ∧ b ∈ ℓ₂.openUpperHalf))) ∪
            ((B.toFinset.erase b₂).filter
              (fun b ↦ decProp (b ∈ ℓ₁.lowerHalf ∧ b ∈ ℓ₂.openLowerHalf))) := by
          ext b; simp only [Finset.mem_union, Finset.mem_filter, decProp_eq_true]
          constructor
          · rintro ⟨hb, hm⟩; rw [hreg_eq] at hm
            rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨hb, h1, (hB_other_eq b hb).1.mp h2⟩
            · exact Or.inr ⟨hb, h1, (hB_other_eq b hb).2.mp h2⟩
          · rintro (⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩) <;> refine ⟨hb, ?_⟩ <;> rw [hreg_eq]
            · exact Or.inl ⟨h1, (hB_other_eq b hb).1.mpr h2⟩
            · exact Or.inr ⟨h1, (hB_other_eq b hb).2.mpr h2⟩
        have hdj : Disjoint
            ((B.toFinset.erase b₂).filter
              (fun b ↦ decProp (b ∈ ℓ₁.upperHalf ∧ b ∈ ℓ₂.openUpperHalf)))
            ((B.toFinset.erase b₂).filter
              (fun b ↦ decProp (b ∈ ℓ₁.lowerHalf ∧ b ∈ ℓ₂.openLowerHalf))) := by
          rw [Finset.disjoint_left]; intro b h1 h2
          simp only [Finset.mem_filter, decProp_eq_true] at h1 h2
          exact hdisj2 b ⟨h1.2.2, h2.2.2⟩
        rw [hfilt, Finset.card_union_of_disjoint hdj, ← hqc.1, ← hqc.2.2.2.1] at hB_split
        change (B.toFinset.filter (fun b ↦ decProp (b ∈ W.region))).card =
          qc.bUp1_Up2 + qc.bLo1_Lo2 + 1 at hB_split
        dsimp only; rw [hBcard, ← hsumB, hB_split]; omega
    · rw [hR_eq]
      cases hk : W.kind <;> rw [hk] at hint_eq
      · have hfilt : (R.toFinset.erase r₂).filter (fun r ↦ decProp (r ∈ interior W.region)) =
            ((R.toFinset.erase r₂).filter
              (fun r ↦ decProp (r ∈ ℓ₁.openUpperHalf ∧ r ∈ ℓ₂.openLowerHalf))) ∪
            ((R.toFinset.erase r₂).filter
              (fun r ↦ decProp (r ∈ ℓ₁.openLowerHalf ∧ r ∈ ℓ₂.openUpperHalf))) := by
          ext r; simp [hint_eq, and_or_left]
        have hdj : Disjoint
            ((R.toFinset.erase r₂).filter
              (fun r ↦ decProp (r ∈ ℓ₁.openUpperHalf ∧ r ∈ ℓ₂.openLowerHalf)))
            ((R.toFinset.erase r₂).filter
              (fun r ↦ decProp (r ∈ ℓ₁.openLowerHalf ∧ r ∈ ℓ₂.openUpperHalf))) := by
          rw [Finset.disjoint_left]; intro r h1 h2
          simp only [Finset.mem_filter, decProp_eq_true] at h1 h2
          exact hdisj2 r ⟨h2.2.2, h1.2.2⟩
        rw [hfilt, Finset.card_union_of_disjoint hdj, hqc.2.2.2.2.2.1, hqc.2.2.2.2.2.2.1]
      · have hfilt : (R.toFinset.erase r₂).filter (fun r ↦ decProp (r ∈ interior W.region)) =
            ((R.toFinset.erase r₂).filter
              (fun r ↦ decProp (r ∈ ℓ₁.openUpperHalf ∧ r ∈ ℓ₂.openUpperHalf))) ∪
            ((R.toFinset.erase r₂).filter
              (fun r ↦ decProp (r ∈ ℓ₁.openLowerHalf ∧ r ∈ ℓ₂.openLowerHalf))) := by
          ext r; simp [hint_eq, and_or_left]
        have hdj : Disjoint
            ((R.toFinset.erase r₂).filter
              (fun r ↦ decProp (r ∈ ℓ₁.openUpperHalf ∧ r ∈ ℓ₂.openUpperHalf)))
            ((R.toFinset.erase r₂).filter
              (fun r ↦ decProp (r ∈ ℓ₁.openLowerHalf ∧ r ∈ ℓ₂.openLowerHalf))) := by
          rw [Finset.disjoint_left]; intro r h1 h2
          simp only [Finset.mem_filter, decProp_eq_true] at h1 h2
          exact hdisj2 r ⟨h1.2.2, h2.2.2⟩
        rw [hfilt, Finset.card_union_of_disjoint hdj, hqc.2.2.2.2.1, hqc.2.2.2.2.2.2.2]
  have hpick_valid : ∀ (b c : ScoredCand DoubleWedge),
      (b.kb = kB B.toFinset b.wedge.region ∧ b.kr = kR R.toFinset b.wedge.region ∧
        mode.feasible b.kb b.kr) →
      (c.kb = kB B.toFinset c.wedge.region ∧ c.kr = kR R.toFinset c.wedge.region) →
      let r := pickBetter mode b c
      r.kb = kB B.toFinset r.wedge.region ∧ r.kr = kR R.toFinset r.wedge.region ∧
      mode.feasible r.kb r.kr := by
    intro b c hb hc
    refine ⟨?_, ?_, pickBetter_feasible mode b c hb.2.2⟩
    · unfold pickBetter; split_ifs <;> first | exact hb.1 | exact hc.1
    · unfold pickBetter; split_ifs <;> first | exact hb.2.1 | exact hc.2
  dsimp only [out, evalDoubleAt]
  by_cases hlt : a₁ < a₂
  · simp only [hlt, ↓reduceDIte]
    set cBT : ScoredCand DoubleWedge :=
      ⟨⟨.nonVert a₁ c₁, .nonVert a₂ c₂, WithBot.coe_lt_coe.mpr hlt, .bowtie⟩,
        B.length - (qc.bUp1_Lo2 + qc.bLo1_Up2 + 1), qc.rOpUp1_Lo2 + qc.rOpLo1_Up2⟩
    set cHG : ScoredCand DoubleWedge :=
      ⟨⟨.nonVert a₁ c₁, .nonVert a₂ c₂, WithBot.coe_lt_coe.mpr hlt, .hourglass⟩,
        B.length - (qc.bUp1_Up2 + qc.bLo1_Lo2 + 1), qc.rOpUp1_Up2 + qc.rOpLo1_Lo2⟩
    have hcBT : kB B.toFinset cBT.wedge.region = cBT.kb ∧ kR R.toFinset cBT.wedge.region = cBT.kr :=
      hdw_exact cBT.wedge (Or.inl ⟨rfl, rfl⟩)
    have hcHG : kB B.toFinset cHG.wedge.region = cHG.kb ∧ kR R.toFinset cHG.wedge.region = cHG.kr :=
      hdw_exact cHG.wedge (Or.inl ⟨rfl, rfl⟩)
    have hv1 := hpick_valid best cBT hbest ⟨hcBT.1.symm, hcBT.2.symm⟩
    have hv2 := hpick_valid _ cHG hv1 ⟨hcHG.1.symm, hcHG.2.symm⟩
    have hle1 := pickBetter_le_left mode best cBT hbest.2.2
    have hle2 := pickBetter_le_left mode _ cHG hv1.2.2
    refine ⟨hv2.1, hv2.2.1, hv2.2.2, by omega, fun W hlines hfeas ↦ ?_⟩
    rcases hlines with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩
    · cases hk : W.kind with
      | bowtie =>
        have hW : W = cBT.wedge := by ext <;> simp [cBT, hl1, hl2, hk]
        rw [hW, hcBT.1, hcBT.2] at hfeas ⊢
        have hr := pickBetter_le_right mode best cBT hfeas; omega
      | hourglass =>
        have hW : W = cHG.wedge := by ext <;> simp [cHG, hl1, hl2, hk]
        rw [hW, hcHG.1, hcHG.2] at hfeas ⊢
        have hr := pickBetter_le_right mode (pickBetter mode best cBT) cHG hfeas; omega
    · exfalso; have hsl := W.slope_lt
      rw [hl1, hl2, Line.slopeVal_nonVert, Line.slopeVal_nonVert,
        WithBot.coe_lt_coe] at hsl; linarith
  · simp only [hlt, ↓reduceDIte]
    have hgt : a₂ < a₁ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    set cBT : ScoredCand DoubleWedge :=
      ⟨⟨.nonVert a₂ c₂, .nonVert a₁ c₁, WithBot.coe_lt_coe.mpr hgt, .bowtie⟩,
        B.length - (qc.bUp1_Lo2 + qc.bLo1_Up2 + 1), qc.rOpUp1_Lo2 + qc.rOpLo1_Up2⟩
    set cHG : ScoredCand DoubleWedge :=
      ⟨⟨.nonVert a₂ c₂, .nonVert a₁ c₁, WithBot.coe_lt_coe.mpr hgt, .hourglass⟩,
        B.length - (qc.bUp1_Up2 + qc.bLo1_Lo2 + 1), qc.rOpUp1_Up2 + qc.rOpLo1_Lo2⟩
    have hcBT : kB B.toFinset cBT.wedge.region = cBT.kb ∧ kR R.toFinset cBT.wedge.region = cBT.kr :=
      hdw_exact cBT.wedge (Or.inr ⟨rfl, rfl⟩)
    have hcHG : kB B.toFinset cHG.wedge.region = cHG.kb ∧ kR R.toFinset cHG.wedge.region = cHG.kr :=
      hdw_exact cHG.wedge (Or.inr ⟨rfl, rfl⟩)
    have hv1 := hpick_valid best cBT hbest ⟨hcBT.1.symm, hcBT.2.symm⟩
    have hv2 := hpick_valid _ cHG hv1 ⟨hcHG.1.symm, hcHG.2.symm⟩
    have hle1 := pickBetter_le_left mode best cBT hbest.2.2
    have hle2 := pickBetter_le_left mode _ cHG hv1.2.2
    refine ⟨hv2.1, hv2.2.1, hv2.2.2, by omega, fun W hlines hfeas ↦ ?_⟩
    rcases hlines with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩
    · exfalso; have hsl := W.slope_lt
      rw [hl1, hl2, Line.slopeVal_nonVert, Line.slopeVal_nonVert,
        WithBot.coe_lt_coe] at hsl; linarith
    · cases hk : W.kind with
      | bowtie =>
        have hW : W = cBT.wedge := by ext <;> simp [cBT, hl1, hl2, hk]
        rw [hW, hcBT.1, hcBT.2] at hfeas ⊢
        have hr := pickBetter_le_right mode best cBT hfeas; omega
      | hourglass =>
        have hW : W = cHG.wedge := by ext <;> simp [cHG, hl1, hl2, hk]
        rw [hW, hcHG.1, hcHG.2] at hfeas ⊢
        have hr := pickBetter_le_right mode (pickBetter mode best cBT) cHG hfeas; omega

end Papers.arxiv_2401_02897
