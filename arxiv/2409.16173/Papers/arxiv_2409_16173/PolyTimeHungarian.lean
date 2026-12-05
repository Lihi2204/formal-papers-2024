module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Extending Stable and
   Popular Matching Algorithms from Bipartite to Arbitrary Instances", arXiv:2409.16173,
   https://arxiv.org/abs/2409.16173. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Executable List-Encoded Hungarian Dual Solver (`hungarianDualList`)

Implements an executable list-encoded mirror of `Cslib.Algorithms.Lean.MaxFlow.hungarian` on flat
binary-integer `n × n` cost matrices `(n, cost)` encoded via `encPair encUnary (encList encIntBin)`,
and proves exact pointwise agreement with `Cslib.Algorithms.Lean.MaxFlow.hungarian`:

- `hungarianDualList_eq_hungarian`: exact agreement with
  `(Cslib.Algorithms.Lean.MaxFlow.hungarian c).y` and `.z` on `c (u, v) = cost.getD (u * n + v) 0`.

Polynomial-time computability (`hungarianDualList_polyTime`) is proved in
`PolyTimeHungarianComp.lean`.
-/

public section

namespace Papers.arxiv_2409_16173

open Cslib.Algorithms.Lean.MaxFlow
open Turing.MultiTapeTM

/-! ### Executable List-Encoded Hungarian Algorithm -/

section HungarianExecutable

/-- Outer between-phase state `((y, z), mate)`. -/
abbrev HgOuterList := (List ℤ × List ℤ) × List (Option ℕ)

/-- Within-phase state `(((y, z), mate), (used, tree)), ((minv, path), done)`. -/
abbrev HgPhaseList :=
  (HgOuterList × (List Bool × List Bool)) × ((List ℤ × List (List (ℕ × ℕ))) × Bool)

/-- Encoding for `HgOuterList`. -/
abbrev encHgOuterList : HgOuterList ↪ List Bool :=
  encPair (encPair (encList encIntBin) (encList encIntBin)) (encList (encOption encUnary))

/-- Encoding for `HgPhaseList`. -/
abbrev encHgPhaseList : HgPhaseList ↪ List Bool :=
  encPair
    (encPair encHgOuterList (encPair (encList encBool) (encList encBool)))
    (encPair (encPair (encList encIntBin) (encList (encList (encPair encUnary encUnary)))) encBool)

/-- Matrix lookup `cost[u * n + v]` with default `0`. -/
@[expose] def matGet (n : ℕ) (cost : List ℤ) (u v : ℕ) : ℤ :=
  cost.getD (u * n + v) 0

/-- Single step updating a running maximum absolute value. -/
@[expose] def maxAbsStep (acc z : ℤ) : ℤ :=
  let az := if decide (z < 0) then -z else z
  if decide (acc < az) then az else acc

/-- Maximum absolute value `max_{z ∈ cost} |z|` (nonnegative). -/
@[expose] def maxAbsList (cost : List ℤ) : ℤ :=
  cost.foldl maxAbsStep 0

/-- Shifted nonnegative `n × n` cost matrix `C[u * n + v] = cost[u * n + v] + M`. -/
@[expose] def shiftCostList (n : ℕ) (cost : List ℤ) (M : ℤ) : List ℤ :=
  (List.range (n * n)).map fun idx => cost.getD idx 0 + M

/-- Row minimum `min_{v < n} C(u, v)` matching `hgRowMin`. -/
@[expose] def hgRowMinList (n : ℕ) (C : List ℤ) (u : ℕ) : ℤ :=
  (List.range n).foldl (fun acc v =>
    let cv := matGet n C u v
    if decide (cv < acc) then cv else acc) (matGet n C u u)

/-- Reduced cost `C(u, v) - y[u] - z[v]`. -/
@[expose] def hgRedList (n : ℕ) (C : List ℤ) (y z : List ℤ) (u v : ℕ) : ℤ :=
  matGet n C u v - y.getD u 0 - z.getD v 0

/-- Single argmin scan step over unused columns. -/
@[expose] def hgArgminStepList (used : List Bool) (minv : List ℤ) (b : Option ℕ) (j : ℕ) :
    Option ℕ :=
  if used.getD j false then b
  else b.elim (some j) fun k =>
    if decide (minv.getD j 0 < minv.getD k 0) then some j else some k

/-- Unused column of minimum slack, matching `hgArgmin`. -/
@[expose] def hgArgminList (n : ℕ) (used : List Bool) (minv : List ℤ) : Option ℕ :=
  (List.range n).foldl (hgArgminStepList used minv) none

/-- Dual adjustment by `δ`, matching `hgDual`. -/
@[expose] def hgDualList (n : ℕ) (s : HgPhaseList) (δ : ℤ) : HgPhaseList :=
  let y := s.1.1.1.1
  let z := s.1.1.1.2
  let mate := s.1.1.2
  let used := s.1.2.1
  let tree := s.1.2.2
  let minv := s.2.1.1
  let path := s.2.1.2
  let done := s.2.2
  let y' := (List.range n).map fun i => if tree.getD i false then y.getD i 0 + δ else y.getD i 0
  let z' := (List.range n).map fun j => if used.getD j false then z.getD j 0 - δ else z.getD j 0
  let minv' := (List.range n).map fun j =>
    if used.getD j false then minv.getD j 0 else minv.getD j 0 - δ
  ((((y', z'), mate), (used, tree)), ((minv', path), done))

/-- List entry update `l[idx := val]` preserving length `n`. -/
@[expose] def listSetN {α : Type} (n : ℕ) (l : List α) (idx : ℕ) (val fallback : α) : List α :=
  (List.range n).map fun k => if k == idx then val else l.getD k fallback

/-- Slack relaxation and alternating-tree path update through `(i₀, j₁)`, matching `hgExtend`. -/
@[expose] def hgExtendList (n : ℕ) (C : List ℤ) (s : HgPhaseList) (j₁ i₀ : ℕ) : HgPhaseList :=
  let y := s.1.1.1.1
  let z := s.1.1.1.2
  let mate := s.1.1.2
  let used' := listSetN n s.1.2.1 j₁ true false
  let tree' := listSetN n s.1.2.2 i₀ true false
  let minv := s.2.1.1
  let path := s.2.1.2
  let pj₁ := path.getD j₁ []
  let minv' := (List.range n).map fun j =>
    if used'.getD j false then minv.getD j 0
    else
      let r := hgRedList n C y z i₀ j
      let m := minv.getD j 0
      if decide (r < m) then r else m
  let path' := (List.range n).map fun j =>
    if !used'.getD j false && decide (hgRedList n C y z i₀ j < minv.getD j 0) then
      (i₀, j) :: pj₁
    else path.getD j []
  ((((y, z), mate), (used', tree')), ((minv', path'), false))

/-- Applies augmenting path edges `es` to `mate`, matching `hgApplyEdges`. -/
@[expose] def hgApplyEdgesList (n : ℕ) (mate : List (Option ℕ)) (es : List (ℕ × ℕ)) :
    List (Option ℕ) :=
  es.foldl (fun mt e => listSetN n mt e.2 (some e.1) none) mate

/-- Initial phase state rooted at row `r`, matching `hgInit`. -/
@[expose] def hgInitList (n : ℕ) (C : List ℤ) (o : HgOuterList) (r : ℕ) : HgPhaseList :=
  let y := o.1.1
  let z := o.1.2
  let mate := o.2
  let used := List.replicate n false
  let tree := (List.range n).map fun i => i == r
  let minv := (List.range n).map fun j => hgRedList n C y z r j
  let path := (List.range n).map fun j => [(r, j)]
  ((((y, z), mate), (used, tree)), ((minv, path), false))

/-- One step of the inner tree-growing loop (fixed once `done = true`), matching `hgLoop`. -/
@[expose] def hgLoopStepList (n : ℕ) (C : List ℤ) (s : HgPhaseList) : HgPhaseList :=
  if s.2.2 then s
  else
    (hgArgminList n s.1.2.1 s.2.1.1).elim
      (s.1, (s.2.1, true))
      fun j₁ =>
        let s1 := hgDualList n s (s.2.1.1.getD j₁ 0)
        (s1.1.1.2.getD j₁ none).elim
          ((((s1.1.1.1, hgApplyEdgesList n s1.1.1.2 (s1.2.1.2.getD j₁ [])), s1.1.2),
            (s1.2.1, true)))
          fun i₀ => hgExtendList n C s1 j₁ i₀

/-- Runs one Hungarian phase for row `r`, returning the updated outer state `((y, z), mate)`. -/
@[expose] def hgPhaseList (n : ℕ) (C : List ℤ) (o : HgOuterList) (r : ℕ) : HgOuterList :=
  ((hgLoopStepList n C)^[n] (hgInitList n C o r)).1.1

/-- Runs all `n` Hungarian phases on nonnegative shifted cost matrix `C`. -/
@[expose] def hgRunShifted (n : ℕ) (C : List ℤ) : List ℤ × List ℤ :=
  let y0 := (List.range n).map (hgRowMinList n C)
  let z0 := List.replicate n (0 : ℤ)
  let mate0 := List.replicate n (none : Option ℕ)
  let out := (List.range n).foldl (hgPhaseList n C) ((y0, z0), mate0)
  out.1

/-- Complete executable Hungarian dual solver: shifts costs to nonnegative, runs `n` phases, and
unshifts row potentials by `-M` to recover `(hungarian c).y` and `(hungarian c).z`. -/
@[expose] def hungarianDualList (n : ℕ) (cost : List ℤ) : List ℤ × List ℤ :=
  let M := maxAbsList cost
  let C := shiftCostList n cost M
  let yz := hgRunShifted n C
  (yz.1.map (· - M), yz.2)

/-- Characterization equation for `encHgOuterList`. -/
theorem encHgOuterList_eq :
    encHgOuterList =
      encPair (encPair (encList encIntBin) (encList encIntBin)) (encList (encOption encUnary)) := by
  rfl

/-- Characterization equation for `encHgPhaseList`. -/
theorem encHgPhaseList_eq :
    encHgPhaseList =
      encPair
        (encPair encHgOuterList (encPair (encList encBool) (encList encBool)))
        (encPair (encPair (encList encIntBin)
          (encList (encList (encPair encUnary encUnary)))) encBool) := by
  rfl

/-- Characterization equation for `matGet`. -/
theorem matGet_eq (n : ℕ) (cost : List ℤ) (u v : ℕ) :
    matGet n cost u v = cost.getD (u * n + v) 0 := by rfl

/-- Characterization equation for `maxAbsStep`. -/
theorem maxAbsStep_eq (acc z : ℤ) :
    maxAbsStep acc z =
      let az := if decide (z < 0) then -z else z
      if decide (acc < az) then az else acc := by rfl

/-- Characterization equation for `maxAbsList`. -/
theorem maxAbsList_eq (cost : List ℤ) :
    maxAbsList cost = cost.foldl maxAbsStep 0 := by rfl

/-- Characterization equation for `shiftCostList`. -/
theorem shiftCostList_eq (n : ℕ) (cost : List ℤ) (M : ℤ) :
    shiftCostList n cost M = (List.range (n * n)).map fun idx => cost.getD idx 0 + M := by rfl

/-- Characterization equation for `hgRowMinList`. -/
theorem hgRowMinList_eq_foldl (n : ℕ) (C : List ℤ) (u : ℕ) :
    hgRowMinList n C u =
      (List.range n).foldl (fun acc v =>
        let cv := matGet n C u v
        if decide (cv < acc) then cv else acc) (matGet n C u u) := by rfl

/-- Characterization equation for `hgRedList`. -/
theorem hgRedList_eq (n : ℕ) (C y z : List ℤ) (u v : ℕ) :
    hgRedList n C y z u v = matGet n C u v - y.getD u 0 - z.getD v 0 := by rfl

/-- Characterization equation for `hgArgminStepList`. -/
theorem hgArgminStepList_eq (used : List Bool) (minv : List ℤ) (b : Option ℕ) (j : ℕ) :
    hgArgminStepList used minv b j =
      if used.getD j false then b
      else b.elim (some j) fun k =>
        if decide (minv.getD j 0 < minv.getD k 0) then some j else some k := by rfl

/-- Characterization equation for `hgArgminList`. -/
theorem hgArgminList_eq_foldl (n : ℕ) (used : List Bool) (minv : List ℤ) :
    hgArgminList n used minv = (List.range n).foldl (hgArgminStepList used minv) none := by rfl

/-- Characterization equation for `hgDualList`. -/
theorem hgDualList_eq (n : ℕ) (s : HgPhaseList) (δ : ℤ) :
    hgDualList n s δ =
      let y := s.1.1.1.1
      let z := s.1.1.1.2
      let mate := s.1.1.2
      let used := s.1.2.1
      let tree := s.1.2.2
      let minv := s.2.1.1
      let path := s.2.1.2
      let done := s.2.2
      let y' := (List.range n).map fun i => if tree.getD i false then y.getD i 0 + δ else y.getD i 0
      let z' := (List.range n).map fun j => if used.getD j false then z.getD j 0 - δ else z.getD j 0
      let minv' := (List.range n).map fun j =>
        if used.getD j false then minv.getD j 0 else minv.getD j 0 - δ
      ((((y', z'), mate), (used, tree)), ((minv', path), done)) := by rfl

/-- Characterization equation for `listSetN`. -/
theorem listSetN_eq {α : Type} (n : ℕ) (l : List α) (idx : ℕ) (val fallback : α) :
    listSetN n l idx val fallback =
      (List.range n).map fun k => if k == idx then val else l.getD k fallback := by rfl

/-- `listSetN` always produces a list of length `n`. -/
theorem listSetN_length {α : Type} (n : ℕ) (l : List α) (idx : ℕ) (val fallback : α) :
    (listSetN n l idx val fallback).length = n := by
  simp [listSetN]

/-- Characterization equation for `hgApplyEdgesList`. -/
theorem hgApplyEdgesList_eq (n : ℕ) (mate : List (Option ℕ)) (es : List (ℕ × ℕ)) :
    hgApplyEdgesList n mate es =
      es.foldl (fun mt e => listSetN n mt e.2 (some e.1) none) mate := by rfl

/-- Characterization equation for `hgLoopStepList`. -/
theorem hgLoopStepList_eq (n : ℕ) (C : List ℤ) (s : HgPhaseList) :
    hgLoopStepList n C s =
      if s.2.2 then s
      else
        (hgArgminList n s.1.2.1 s.2.1.1).elim
          (s.1, (s.2.1, true))
          fun j₁ =>
            let s1 := hgDualList n s (s.2.1.1.getD j₁ 0)
            (s1.1.1.2.getD j₁ none).elim
              ((((s1.1.1.1, hgApplyEdgesList n s1.1.1.2 (s1.2.1.2.getD j₁ [])), s1.1.2),
                (s1.2.1, true)))
              fun i₀ => hgExtendList n C s1 j₁ i₀ := by rfl

/-- Characterization equation for `hgPhaseList`. -/
theorem hgPhaseList_eq (n : ℕ) (C : List ℤ) (o : HgOuterList) (r : ℕ) :
    hgPhaseList n C o r = ((hgLoopStepList n C)^[n] (hgInitList n C o r)).1.1 := by rfl

/-- Characterization equation for `hgRunShifted`. -/
theorem hgRunShifted_eq (n : ℕ) (C : List ℤ) :
    hgRunShifted n C =
      let y0 := (List.range n).map (hgRowMinList n C)
      let z0 := List.replicate n (0 : ℤ)
      let mate0 := List.replicate n (none : Option ℕ)
      let out := (List.range n).foldl (hgPhaseList n C) ((y0, z0), mate0)
      out.1 := by rfl

/-- Characterization equation for `hungarianDualList`. -/
theorem hungarianDualList_eq (n : ℕ) (cost : List ℤ) :
    hungarianDualList n cost =
      let M := maxAbsList cost
      let C := shiftCostList n cost M
      let yz := hgRunShifted n C
      (yz.1.map (· - M), yz.2) := by rfl

end HungarianExecutable

/-! ### Exact Correspondence with `Cslib.Algorithms.Lean.MaxFlow.hungarian` -/

section HungarianAgreement

private lemma getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma getD_of_ge {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

/-- Decoded `Fin n × Fin n → ℤ` cost matrix from flat list `cost`. -/
@[expose] def decodeCostMatrix (n : ℕ) (cost : List ℤ) (p : Fin n × Fin n) : ℤ :=
  cost.getD (p.1.val * n + p.2.val) 0

/-- Characterization equation for `decodeCostMatrix`. -/
theorem decodeCostMatrix_eq (n : ℕ) (cost : List ℤ) (p : Fin n × Fin n) :
    decodeCostMatrix n cost p = cost.getD (p.1.val * n + p.2.val) 0 := by rfl

/-- `maxAbsList cost` is nonnegative and bounds the absolute value of every entry of `cost`. -/
theorem maxAbsList_spec (cost : List ℤ) :
    0 ≤ maxAbsList cost ∧ ∀ z ∈ cost, -maxAbsList cost ≤ z ∧ z ≤ maxAbsList cost := by
  have hstep : ∀ (acc x : ℤ), 0 ≤ acc →
      0 ≤ maxAbsStep acc x ∧ acc ≤ maxAbsStep acc x ∧
      -maxAbsStep acc x ≤ x ∧ x ≤ maxAbsStep acc x := by
    intro acc x hacc
    unfold maxAbsStep
    by_cases hx : x < 0
    · simp only [decide_eq_true hx, ↓reduceIte]
      by_cases ha : acc < -x
      · simp only [decide_eq_true ha, ↓reduceIte]; omega
      · simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte]
      by_cases ha : acc < x
      · simp only [decide_eq_true ha, ↓reduceIte]; omega
      · simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte]; omega
  have haux : ∀ (l : List ℤ) (acc : ℤ), 0 ≤ acc →
      acc ≤ l.foldl maxAbsStep acc ∧
      ∀ z ∈ l, -(l.foldl maxAbsStep acc) ≤ z ∧ z ≤ l.foldl maxAbsStep acc := by
    intro l
    induction l with
    | nil => intro acc _; exact ⟨le_refl acc, fun _ h => nomatch h⟩
    | cons x l ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      obtain ⟨h0, hle1, hnx, hx⟩ := hstep acc x hacc
      obtain ⟨hle2, hmem⟩ := ih (maxAbsStep acc x) h0
      refine ⟨hle1.trans hle2, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzl
      · omega
      · exact hmem z hzl
  exact haux cost 0 (le_refl 0)

/-- `maxAbsList cost` is either `0` or equals `|z|` for some entry `z ∈ cost`. -/
theorem maxAbsList_mem_or_zero (cost : List ℤ) :
    maxAbsList cost = 0 ∨ ∃ z ∈ cost, maxAbsList cost = |z| := by
  have hstep : ∀ (acc x : ℤ), maxAbsStep acc x = acc ∨ maxAbsStep acc x = |x| := by
    intro acc x
    unfold maxAbsStep
    by_cases hx : x < 0
    · simp only [decide_eq_true hx, ↓reduceIte]
      by_cases ha : acc < -x
      · simp only [decide_eq_true ha, ↓reduceIte]; exact Or.inr (abs_of_neg hx).symm
      · simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte]; left; trivial
    · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte]
      by_cases ha : acc < x
      · simp only [decide_eq_true ha, ↓reduceIte]
        exact Or.inr (abs_of_nonneg (not_lt.mp hx)).symm
      · simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte]; left; trivial
  have haux : ∀ (l : List ℤ) (acc : ℤ),
      (acc = 0 ∨ ∃ z ∈ cost, acc = |z|) → (∀ z ∈ l, z ∈ cost) →
      l.foldl maxAbsStep acc = 0 ∨ ∃ z ∈ cost, l.foldl maxAbsStep acc = |z| := by
    intro l
    induction l with
    | nil => intro acc h _; exact h
    | cons x l ih =>
      intro acc hacc hl
      simp only [List.foldl_cons]
      apply ih _ _ (fun z hz => hl z (List.mem_cons_of_mem _ hz))
      rcases hstep acc x with h | h
      · rw [h]; exact hacc
      · exact Or.inr ⟨x, hl x (List.mem_cons_self ..), h⟩
  exact haux cost 0 (Or.inl rfl) (fun _ h => h)

/-- Matrix lookup in `shiftCostList n cost M` shifts `decodeCostMatrix` by `+M`. -/
theorem shiftCostList_matGet (n : ℕ) (cost : List ℤ) (M : ℤ) (u v : Fin n) :
    matGet n (shiftCostList n cost M) u.val v.val = decodeCostMatrix n cost (u, v) + M := by
  have hidx : u.val * n + v.val < n * n := by
    calc u.val * n + v.val < u.val * n + n := Nat.add_lt_add_left v.isLt _
      _ = (u.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n u.isLt
  unfold matGet shiftCostList decodeCostMatrix
  rw [getD_of_lt _ _ (by simp [hidx])]
  simp

/-- Shifting `decodeCostMatrix` by `M = maxAbsList cost` places every entry in `[0, 2 * M]`. -/
theorem shiftCost_bounds (n : ℕ) (cost : List ℤ) :
    let M := maxAbsList cost
    let W := (2 * M).toNat
    ∀ u v : Fin n,
      0 ≤ decodeCostMatrix n cost (u, v) + M ∧
      decodeCostMatrix n cost (u, v) + M ≤ (W : ℤ) := by
  intro M W u v
  obtain ⟨hM0, hMmem⟩ := maxAbsList_spec cost
  have hbd : -M ≤ decodeCostMatrix n cost (u, v) ∧ decodeCostMatrix n cost (u, v) ≤ M := by
    unfold decodeCostMatrix
    by_cases hlt : u.val * n + v.val < cost.length
    · rw [getD_of_lt _ _ hlt]
      exact hMmem _ (List.getElem_mem hlt)
    · rw [getD_of_ge _ _ (not_lt.mp hlt)]
      omega
  have hW : (W : ℤ) = 2 * M := Int.toNat_of_nonneg (by omega)
  omega

/-- Pointwise agreement between list-encoded outer state and `Vector`-based Hungarian state. -/
structure HgOuterRel (n : ℕ) (o : HgOuterList)
    (y z : Vector ℤ n) (mate : Vector (Option (Fin n)) n) : Prop where
  /-- Length of row potential list `y`. -/
  len_y : o.1.1.length = n
  /-- Length of column potential list `z`. -/
  len_z : o.1.2.length = n
  /-- Length of column-to-row matching list `mate`. -/
  len_mate : o.2.length = n
  /-- Entrywise agreement of `y`. -/
  eq_y : ∀ i : Fin n, o.1.1.getD i.val 0 = vget y i
  /-- Entrywise agreement of `z`. -/
  eq_z : ∀ j : Fin n, o.1.2.getD j.val 0 = vget z j
  /-- Entrywise agreement of `mate`. -/
  eq_mate : ∀ j : Fin n, o.2.getD j.val none = (vget mate j).map Fin.val

/-- Pointwise agreement between list-encoded phase state and `HgState n`. -/
structure HgPhaseRel (n : ℕ) (sL : HgPhaseList) (s : HgState n) : Prop extends
    HgOuterRel n sL.1.1 s.y s.z s.mate where
  /-- Length of `used`. -/
  len_used : sL.1.2.1.length = n
  /-- Length of `tree`. -/
  len_tree : sL.1.2.2.length = n
  /-- Length of `minv`. -/
  len_minv : sL.2.1.1.length = n
  /-- Length of `path`. -/
  len_path : sL.2.1.2.length = n
  /-- Entrywise agreement of `used`. -/
  eq_used : ∀ j : Fin n, sL.1.2.1.getD j.val false = vget s.used j
  /-- Entrywise agreement of `tree`. -/
  eq_tree : ∀ i : Fin n, sL.1.2.2.getD i.val false = vget s.tree i
  /-- Entrywise agreement of `minv`. -/
  eq_minv : ∀ j : Fin n, sL.2.1.1.getD j.val 0 = vget s.minv j
  /-- Entrywise agreement of `path`. -/
  eq_path : ∀ j : Fin n, sL.2.1.2.getD j.val [] = (vget s.path j).map fun e => (e.1.val, e.2.val)

private lemma hgRowMinList_eq (n : ℕ) (C : List ℤ) (c : Fin n × Fin n → ℤ)
    (hC : ∀ u v : Fin n, matGet n C u.val v.val = c (u, v)) (u : Fin n) :
    hgRowMinList n C u.val = hgRowMin c u := by
  unfold hgRowMinList hgRowMin
  rw [hC u u]
  have haux : ∀ (k : ℕ) (hk : k ≤ n) (a : ℤ),
      (List.range k).foldl (fun acc v =>
        let cv := matGet n C u.val v
        if decide (cv < acc) then cv else acc) a =
      ((List.finRange n).take k).foldl (fun acc v => min acc (c (u, v))) a := by
    intro k
    induction k with
    | zero => intro _ a; simp
    | succ k ih =>
      intro hk a
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have htake : (List.finRange n).take (k + 1) =
          (List.finRange n).take k ++ [⟨k, hk⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, hC u ⟨k, hk⟩]
      dsimp only
      by_cases hlt : c (u, ⟨k, hk⟩) < ((List.finRange n).take k).foldl
          (fun acc v => min acc (c (u, v))) a
      · simp only [decide_eq_true hlt, ↓reduceIte]
        exact (min_eq_right (le_of_lt hlt)).symm
      · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
        exact (min_eq_left (not_lt.mp hlt)).symm
  have htake : (List.finRange n).take n = List.finRange n :=
    List.take_of_length_le (by simp)
  simpa [htake] using haux n (le_refl n) (c (u, u))

private lemma hgArgminList_eq {n : ℕ} {sL : HgPhaseList} {s : HgState n}
    (hrel : HgPhaseRel n sL s) :
    hgArgminList n sL.1.2.1 sL.2.1.1 = (hgArgmin s).map Fin.val := by
  unfold hgArgminList hgArgmin
  have haux : ∀ (k : ℕ) (hk : k ≤ n) (b : Option (Fin n)),
      (List.range k).foldl (hgArgminStepList sL.1.2.1 sL.2.1.1) (b.map Fin.val) =
      (((List.finRange n).take k).foldl (hgArgminStep s) b).map Fin.val := by
    intro k
    induction k with
    | zero => intro _ b; simp
    | succ k ih =>
      intro hk b
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have htake : (List.finRange n).take (k + 1) =
          (List.finRange n).take k ++ [⟨k, hk⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize ((List.finRange n).take k).foldl (hgArgminStep s) b = cur
      unfold hgArgminStepList hgArgminStep
      rw [hrel.eq_used ⟨k, hk⟩]
      cases hused : vget s.used ⟨k, hk⟩ with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases cur with
        | none => simp
        | some j =>
          simp only [Option.map_some, Option.elim_some, hrel.eq_minv ⟨k, hk⟩, hrel.eq_minv j]
          by_cases hlt : vget s.minv ⟨k, hk⟩ < vget s.minv j
          · simp [hlt]
          · simp [hlt]
  have htake : (List.finRange n).take n = List.finRange n :=
    List.take_of_length_le (by simp)
  simpa [htake] using haux n (le_refl n) none

private lemma hgDualList_rel {n : ℕ} {sL : HgPhaseList} {s : HgState n}
    (hrel : HgPhaseRel n sL s) (δ : ℤ) :
    HgPhaseRel n (hgDualList n sL δ) (hgDual s δ) := by
  unfold hgDualList
  refine ⟨⟨by simp, by simp, hrel.len_mate, fun i => ?_, fun j => ?_, hrel.eq_mate⟩,
    hrel.len_used, hrel.len_tree, by simp, hrel.len_path,
    hrel.eq_used, hrel.eq_tree, fun j => ?_, hrel.eq_path⟩
  · rw [getD_of_lt _ _ (by simp [i.isLt])]
    simp only [List.getElem_map, List.getElem_range]
    rw [hrel.eq_tree i, hrel.eq_y i, hgDual_y]
  · rw [getD_of_lt _ _ (by simp [j.isLt])]
    simp only [List.getElem_map, List.getElem_range]
    rw [hrel.eq_used j, hrel.eq_z j, hgDual_z]
  · rw [getD_of_lt _ _ (by simp [j.isLt])]
    simp only [List.getElem_map, List.getElem_range]
    rw [hrel.eq_used j, hrel.eq_minv j, hgDual_minv]

private lemma listSetN_getD {α : Type} {n : ℕ} (l : List α) (idx : Fin n) (val fallback : α)
    (k : Fin n) :
    (listSetN n l idx.val val fallback).getD k.val fallback =
      if k = idx then val else l.getD k.val fallback := by
  unfold listSetN
  rw [getD_of_lt _ _ (by simp [k.isLt])]
  simp only [List.getElem_map, List.getElem_range, beq_iff_eq]
  by_cases h : k = idx
  · subst h; simp
  · have hne : k.val ≠ idx.val := fun hv => h (Fin.ext hv)
    simp [h, hne]

private lemma hgExtendList_rel {n : ℕ} {C : List ℤ} {c : Fin n × Fin n → ℤ}
    (hC : ∀ u v : Fin n, matGet n C u.val v.val = c (u, v))
    {sL : HgPhaseList} {s : HgState n} (hrel : HgPhaseRel n sL s) (j₁ i₀ : Fin n) :
    HgPhaseRel n (hgExtendList n C sL j₁.val i₀.val) (hgExtend c s j₁ i₀) := by
  unfold hgExtendList
  have hused' : ∀ j : Fin n,
      (listSetN n sL.1.2.1 j₁.val true false).getD j.val false =
        vget (vset s.used j₁ true) j := fun j => by
    rw [listSetN_getD]
    by_cases h : j = j₁
    · subst h; simp [vget_vset_self]
    · simp only [h, ↓reduceIte]; rw [vget_vset_ne _ _ (Ne.symm h), hrel.eq_used j]
  have htree' : ∀ i : Fin n,
      (listSetN n sL.1.2.2 i₀.val true false).getD i.val false =
        vget (vset s.tree i₀ true) i := fun i => by
    rw [listSetN_getD]
    by_cases h : i = i₀
    · subst h; simp [vget_vset_self]
    · simp only [h, ↓reduceIte]; rw [vget_vset_ne _ _ (Ne.symm h), hrel.eq_tree i]
  have hred : ∀ j : Fin n,
      hgRedList n C sL.1.1.1.1 sL.1.1.1.2 i₀.val j.val = hgRed c s.y s.z i₀ j := fun j => by
    unfold hgRedList hgRed
    rw [hC i₀ j, hrel.eq_y i₀, hrel.eq_z j]
  refine ⟨⟨hrel.len_y, hrel.len_z, hrel.len_mate, hrel.eq_y, hrel.eq_z, hrel.eq_mate⟩,
    by simp [listSetN], by simp [listSetN], by simp, by simp,
    hused', htree', fun j => ?_, fun j => ?_⟩
  · rw [getD_of_lt _ _ (by simp [j.isLt])]
    simp only [List.getElem_map, List.getElem_range, hused' j, hrel.eq_minv j, hred j,
      hgExtend, hgRelax_minv]
    by_cases hu : vget (vset s.used j₁ true) j = true
    · simp [hu]
    · simp only [hu]
      by_cases hlt : hgRed c s.y s.z i₀ j < vget s.minv j
      · simp only [decide_eq_true hlt, ↓reduceIte]
        exact (min_eq_right (le_of_lt hlt)).symm
      · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
        exact (min_eq_left (not_lt.mp hlt)).symm
  · rw [getD_of_lt _ _ (by simp [j.isLt])]
    simp only [List.getElem_map, List.getElem_range, hused' j, hrel.eq_minv j, hred j,
      hrel.eq_path j₁, hrel.eq_path j, hgExtend, hgRelax_path]
    by_cases h1 : vget (vset s.used j₁ true) j = false <;>
      by_cases h2 : hgRed c s.y s.z i₀ j < vget s.minv j <;> simp [h1, h2]

private lemma hgApplyEdgesList_rel {n : ℕ} (mateL : List (Option ℕ))
    (mate : Vector (Option (Fin n)) n) (hlen : mateL.length = n)
    (heq : ∀ j : Fin n, mateL.getD j.val none = (vget mate j).map Fin.val)
    (es : List (Fin n × Fin n)) :
    (hgApplyEdgesList n mateL (es.map fun e => (e.1.val, e.2.val))).length = n ∧
    ∀ j : Fin n,
      (hgApplyEdgesList n mateL (es.map fun e => (e.1.val, e.2.val))).getD j.val none =
        (vget (hgApplyEdges mate es) j).map Fin.val := by
  induction es generalizing mateL mate with
  | nil => exact ⟨hlen, heq⟩
  | cons e es ih =>
    unfold hgApplyEdgesList hgApplyEdges
    simp only [List.map_cons, List.foldl_cons]
    refine ih (listSetN n mateL e.2.val (some e.1.val) none) (vset mate e.2 (some e.1))
      (by simp [listSetN]) fun j => ?_
    rw [listSetN_getD]
    by_cases h : j = e.2
    · subst h; simp [vget_vset_self]
    · simp only [h, ↓reduceIte]; rw [vget_vset_ne _ _ (Ne.symm h), heq j]

private lemma hgInitList_rel {n : ℕ} {C : List ℤ} {c : Fin n × Fin n → ℤ}
    (hC : ∀ u v : Fin n, matGet n C u.val v.val = c (u, v))
    {o : HgOuterList} {y z : Vector ℤ n} {mate : Vector (Option (Fin n)) n}
    (hrel : HgOuterRel n o y z mate) (r : Fin n) :
    HgPhaseRel n (hgInitList n C o r.val) (hgInit c y z mate r) ∧
    (hgInitList n C o r.val).2.2 = false := by
  unfold hgInitList hgInit
  refine ⟨⟨hrel, by simp, by simp, by simp, by simp,
    fun j => by rw [getD_of_lt _ _ (by simp [j.isLt])]; simp [vget_replicate],
    fun i => by
      rw [getD_of_lt _ _ (by simp [i.isLt])]
      simp only [List.getElem_map, List.getElem_range, vget, Vector.getElem_ofFn, Fin.ext_iff]
      by_cases h : i.val = r.val <;> simp [h],
    fun j => by
      rw [getD_of_lt _ _ (by simp [j.isLt])]
      simp only [List.getElem_map, List.getElem_range, vget, Vector.getElem_ofFn, Fin.eta]
      unfold hgRedList hgRed
      rw [hC r j, hrel.eq_y r, hrel.eq_z j],
    fun j => by
      rw [getD_of_lt _ _ (by simp [j.isLt])]
      simp [vget]⟩, rfl⟩

/-- Combined phase-loop trace invariant recording all length, potential, slack, and path bounds
preserved by `hgLoopStepList` on every iterate `0 ≤ k ≤ n`. -/
structure HgLoopTrace (n W : ℕ) (c : Fin n × Fin n → ℤ) (r : Fin n)
    (mate : Vector (Option (Fin n)) n) (sL : HgPhaseList) (fuel : ℕ) (s_target : HgState n) :
    Prop where
  /-- Length of `y`. -/
  len_y : sL.1.1.1.1.length = n
  /-- Length of `z`. -/
  len_z : sL.1.1.1.2.length = n
  /-- Length of `mate`. -/
  len_mate : sL.1.1.2.length = n
  /-- Length of `used`. -/
  len_used : sL.1.2.1.length = n
  /-- Length of `tree`. -/
  len_tree : sL.1.2.2.length = n
  /-- Length of `minv`. -/
  len_minv : sL.2.1.1.length = n
  /-- Length of `path`. -/
  len_path : sL.2.1.2.length = n
  /-- Bounds `0 ≤ y[i] ≤ W`. -/
  y_bd : ∀ z ∈ sL.1.1.1.1, 0 ≤ z ∧ z ≤ (W : ℤ)
  /-- Bounds `-W ≤ z[j] ≤ 0`. -/
  z_bd : ∀ z ∈ sL.1.1.1.2, -(W : ℤ) ≤ z ∧ z ≤ 0
  /-- Bounds `i < n` on every `some i` entry of `mate`. -/
  mate_bd : ∀ m ∈ sL.1.1.2, ∀ i, m = some i → i < n
  /-- Bounds `0 ≤ minv[j] ≤ 2 * W`. -/
  minv_bd : ∀ z ∈ sL.2.1.1, 0 ≤ z ∧ z ≤ 2 * (W : ℤ)
  /-- Path length `≤ n` and endpoint bounds `< n`. -/
  path_bd : ∀ p ∈ sL.2.1.2, p.length ≤ n ∧ ∀ e ∈ p, e.1 < n ∧ e.2 < n
  /-- Either still actively executing `hgLoop` with unchanged `mate`, or finished at `s_target`. -/
  active_or_done :
    (sL.2.2 = false ∧ ∃ (s : HgState n) (bestRow : Fin n → Fin n),
      HgPhaseRel n sL s ∧ HgStepInv c W r s bestRow ∧ s.mate = mate ∧
      hgLoop c fuel s = s_target) ∨
    (sL.2.2 = true ∧ HgOuterRel n sL.1.1 s_target.y s_target.z s_target.mate ∧
      HgOuterBound c W s_target.y s_target.z s_target.mate)

private lemma bounds_of_hgPhaseRel_stepInv {n W : ℕ} {c : Fin n × Fin n → ℤ} {r : Fin n}
    {sL : HgPhaseList} {s : HgState n} {bestRow : Fin n → Fin n}
    (hrel : HgPhaseRel n sL s) (hinv : HgStepInv c W r s bestRow) :
    (∀ z ∈ sL.1.1.1.1, 0 ≤ z ∧ z ≤ (W : ℤ)) ∧
    (∀ z ∈ sL.1.1.1.2, -(W : ℤ) ≤ z ∧ z ≤ 0) ∧
    (∀ m ∈ sL.1.1.2, ∀ i, m = some i → i < n) ∧
    (∀ z ∈ sL.2.1.1, 0 ≤ z ∧ z ≤ 2 * (W : ℤ)) ∧
    (∀ p ∈ sL.2.1.2, p.length ≤ n ∧ ∀ e ∈ p, e.1 < n ∧ e.2 < n) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun m hm i hi => ?_, fun z hz => ?_, fun p hp => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    have hk' : k < n := by have := hrel.len_y; omega
    have hget : sL.1.1.1.1.getD k 0 = sL.1.1.1.1[k]'hk := getD_of_lt _ _ hk
    rw [← hget, hrel.eq_y ⟨k, hk'⟩]; exact hinv.y_bounds ⟨k, hk'⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    have hk' : k < n := by have := hrel.len_z; omega
    have hget : sL.1.1.1.2.getD k 0 = sL.1.1.1.2[k]'hk := getD_of_lt _ _ hk
    rw [← hget, hrel.eq_z ⟨k, hk'⟩]; exact hinv.z_bounds ⟨k, hk'⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm
    have hk' : k < n := by have := hrel.len_mate; omega
    have hget : sL.1.1.2.getD k none = sL.1.1.2[k]'hk := getD_of_lt _ _ hk
    rw [← hget, hrel.eq_mate ⟨k, hk'⟩] at hi
    cases hv : vget s.mate ⟨k, hk'⟩ with
    | none => simp [hv] at hi
    | some u => simp only [hv, Option.map_some, Option.some.injEq] at hi; subst hi; exact u.isLt
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    have hk' : k < n := by have := hrel.len_minv; omega
    have hget : sL.2.1.1.getD k 0 = sL.2.1.1[k]'hk := getD_of_lt _ _ hk
    rw [← hget, hrel.eq_minv ⟨k, hk'⟩]; exact hinv.minv_bounds ⟨k, hk'⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hk' : k < n := by have := hrel.len_path; omega
    have hget : sL.2.1.2.getD k [] = sL.2.1.2[k]'hk := getD_of_lt _ _ hk
    rw [← hget, hrel.eq_path ⟨k, hk'⟩]
    refine ⟨by simpa using hinv.length_path_le ⟨k, hk'⟩, fun e he => ?_⟩
    obtain ⟨e', _, rfl⟩ := List.mem_map.mp he
    exact ⟨e'.1.isLt, e'.2.isLt⟩

/-- Full trace soundness and boundedness of one phase `hgPhaseList` on bounded nonnegative costs. -/
theorem hgPhaseList_trace {n W : ℕ} {C : List ℤ} {c : Fin n × Fin n → ℤ}
    (hC : ∀ u v : Fin n, matGet n C u.val v.val = c (u, v))
    (hcb : ∀ u v : Fin n, 0 ≤ c (u, v) ∧ c (u, v) ≤ (W : ℤ))
    {o : HgOuterList} {y z : Vector ℤ n} {mate : Vector (Option (Fin n)) n}
    (hrel : HgOuterRel n o y z mate) (hob : HgOuterBound c W y z mate)
    {r : Fin n} (hr : r ∉ matchedLeft (mateMatching mate)) :
    (∀ k ≤ n,
      HgLoopTrace n W c r mate ((hgLoopStepList n C)^[k] (hgInitList n C o r.val))
        (n - k) (hgPhase c y z mate r)) ∧
    HgOuterRel n (hgPhaseList n C o r.val)
      (hgPhase c y z mate r).y (hgPhase c y z mate r).z (hgPhase c y z mate r).mate ∧
    HgOuterBound c W
      (hgPhase c y z mate r).y (hgPhase c y z mate r).z (hgPhase c y z mate r).mate ∧
    matchedLeft (mateMatching (hgPhase c y z mate r).mate) =
      insert r (matchedLeft (mateMatching mate)) := by
  have hmain : ∀ k ≤ n,
      HgLoopTrace n W c r mate ((hgLoopStepList n C)^[k] (hgInitList n C o r.val))
        (n - k) (hgPhase c y z mate r) ∧
      (∀ s bestRow, HgPhaseRel n ((hgLoopStepList n C)^[k] (hgInitList n C o r.val)) s →
        HgStepInv c W r s bestRow →
        ((hgLoopStepList n C)^[k] (hgInitList n C o r.val)).2.2 = false →
        k ≤ (Finset.univ.filter fun j : Fin n => vget s.used j = true).card) ∧
      (∀ (hdone : ((hgLoopStepList n C)^[k] (hgInitList n C o r.val)).2.2 = true),
        matchedLeft (mateMatching (hgPhase c y z mate r).mate) =
          insert r (matchedLeft (mateMatching mate))) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨hinit_rel, hinit_done⟩ := hgInitList_rel hC hrel r
      have hinv0 := hgStepInv_init hcb hob hr
      obtain ⟨hyb, hzb, hmb, hmvb, hpb⟩ := bounds_of_hgPhaseRel_stepInv hinit_rel hinv0
      refine ⟨⟨hinit_rel.len_y, hinit_rel.len_z, hinit_rel.len_mate, hinit_rel.len_used,
          hinit_rel.len_tree, hinit_rel.len_minv, hinit_rel.len_path, hyb, hzb, hmb, hmvb, hpb,
          Or.inl ⟨hinit_done, hgInit c y z mate r, fun _ => r, hinit_rel, hinv0, rfl, rfl⟩⟩,
        fun _ _ _ _ _ => Nat.zero_le _,
        fun hdone => by simp [hinit_done] at hdone⟩
    | succ k ih =>
      intro hk_le
      obtain ⟨htr, hused_cnt, hdone_ml⟩ := ih (by omega)
      set sL := (hgLoopStepList n C)^[k] (hgInitList n C o r.val)
      rw [Function.iterate_succ_apply']
      rcases htr.active_or_done with ⟨hndone, s, bestRow, hsrel, hsinv, hsmate, hsloop⟩ |
          ⟨hdone, horel, hob'⟩
      · have hfuel : n - k = (n - (k + 1)) + 1 := by omega
        have hstep_unfold : hgLoopStepList n C sL =
            (hgArgminList n sL.1.2.1 sL.2.1.1).elim (sL.1, (sL.2.1, true)) fun j₁ =>
              let s1 := hgDualList n sL (sL.2.1.1.getD j₁ 0)
              (s1.1.1.2.getD j₁ none).elim
                ((((s1.1.1.1, hgApplyEdgesList n s1.1.1.2 (s1.2.1.2.getD j₁ [])), s1.1.2),
                  (s1.2.1, true)))
                fun i₀ => hgExtendList n C s1 j₁ i₀ := by
          unfold hgLoopStepList; simp [hndone]
        rw [hstep_unfold, hgArgminList_eq hsrel]
        have hcnt := hused_cnt s bestRow hsrel hsinv hndone
        cases harg : hgArgmin s with
        | none =>
          exfalso
          have hall := hgArgmin_none harg
          obtain ⟨j_free, hj_free⟩ : ∃ j : Fin n, vget s.mate j = none := by
            by_contra hnone
            push Not at hnone
            have hcard_l := card_matchedLeft hsinv.matching
            have hcard_r := card_matchedRight hsinv.matching
            have hmr : matchedRight (mateMatching s.mate) = Finset.univ := by
              ext j
              simp only [Finset.mem_univ, iff_true, mem_matchedRight, mem_mateMatching]
              cases hm : vget s.mate j with
              | none => exact absurd hm (hnone j)
              | some u => exact ⟨u, rfl⟩
            have hml_lt : (matchedLeft (mateMatching s.mate)).card < n := by
              have hss : matchedLeft (mateMatching s.mate) ⊂ Finset.univ :=
                Finset.ssubset_univ_iff.mpr fun heq => by
                  have : r ∈ matchedLeft (mateMatching s.mate) := heq ▸ Finset.mem_univ r
                  obtain ⟨j, hj⟩ := mem_matchedLeft.mp this
                  exact hsinv.root_free j (mem_mateMatching.mp hj)
              simpa using Finset.card_lt_card hss
            rw [hmr, Finset.card_univ, Fintype.card_fin] at hcard_r
            omega
          have hu_true := hall j_free
          have := hsinv.used_mate j_free hu_true
          simp [hj_free] at this
        | some j₁ =>
          simp only [Option.map_some, Option.elim_some]
          obtain ⟨hj₁_unused, hj₁_min⟩ := hgArgmin_some harg
          let s1 := hgDual s (vget s.minv j₁)
          have hs1_rel : HgPhaseRel n (hgDualList n sL (sL.2.1.1.getD j₁.val 0)) s1 := by
            rw [hsrel.eq_minv j₁]; exact hgDualList_rel hsrel (vget s.minv j₁)
          have hs1_inv : HgStepInv c W r s1 bestRow :=
            hgStepInv_dual hcb hsinv hj₁_unused hj₁_min
          have hs1_minv0 : vget s1.minv j₁ = 0 := by
            simp [s1, hgDual_minv, hj₁_unused]
          rw [hs1_rel.eq_mate j₁]
          rw [hfuel] at hsloop
          unfold hgLoop at hsloop
          rw [harg] at hsloop
          dsimp only at hsloop
          change (match vget s1.mate j₁ with | none => _ | some i₀ => _) = _ at hsloop
          cases hmate : vget s1.mate j₁ with
          | none =>
            simp only [Option.map_none, Option.elim_none]
            rw [hmate] at hsloop
            have ⟨happly_len, happly_eq⟩ := hgApplyEdgesList_rel
              (hgDualList n sL (sL.2.1.1.getD j₁.val 0)).1.1.2 s1.mate hs1_rel.len_mate
              hs1_rel.eq_mate (vget s1.path j₁)
            rw [← hs1_rel.eq_path j₁] at happly_len happly_eq
            have haug_ob := hgOuterBound_augment hs1_inv hj₁_unused hs1_minv0 hmate
            have hres_eq : hgPhase c y z mate r =
                { s1 with mate := hgApplyEdges s1.mate (vget s1.path j₁) } := hsloop.symm
            have hs1_bds := bounds_of_hgPhaseRel_stepInv hs1_rel hs1_inv
            have horel' : HgOuterRel n
                ((hgDualList n sL (sL.2.1.1.getD j₁.val 0)).1.1.1,
                  hgApplyEdgesList n (hgDualList n sL (sL.2.1.1.getD j₁.val 0)).1.1.2
                    ((hgDualList n sL (sL.2.1.1.getD j₁.val 0)).2.1.2.getD j₁.val []))
                (hgPhase c y z mate r).y (hgPhase c y z mate r).z (hgPhase c y z mate r).mate := by
              rw [hres_eq]
              exact ⟨hs1_rel.len_y, hs1_rel.len_z, happly_len, hs1_rel.eq_y, hs1_rel.eq_z,
                happly_eq⟩
            have hmate_bd' : ∀ m ∈ hgApplyEdgesList n
                (hgDualList n sL (sL.2.1.1.getD j₁.val 0)).1.1.2
                ((hgDualList n sL (sL.2.1.1.getD j₁.val 0)).2.1.2.getD j₁.val []),
                ∀ i, m = some i → i < n := by
              intro m hm i hi
              obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hm
              have hidx' : idx < n := by omega
              have hget := getD_of_lt _ none hidx
              rw [← hget, happly_eq ⟨idx, hidx'⟩] at hi
              cases hmv : vget (hgApplyEdges s1.mate (vget s1.path j₁)) ⟨idx, hidx'⟩ with
              | none => simp [hmv] at hi
              | some u =>
                simp only [hmv, Option.map_some, Option.some.injEq] at hi
                subst hi; exact u.isLt
            have hml_eq : matchedLeft (mateMatching (hgPhase c y z mate r).mate) =
                insert r (matchedLeft (mateMatching mate)) := by
              rw [hres_eq]
              have hs1_mate : s1.mate = mate := hsmate
              simpa [hs1_mate] using haug_ob.2
            refine ⟨⟨hs1_rel.len_y, hs1_rel.len_z, happly_len, hs1_rel.len_used, hs1_rel.len_tree,
                hs1_rel.len_minv, hs1_rel.len_path, hs1_bds.1, hs1_bds.2.1, hmate_bd',
                hs1_bds.2.2.2.1, hs1_bds.2.2.2.2,
                Or.inr ⟨rfl, horel', hres_eq ▸ haug_ob.1⟩⟩,
              fun _ _ _ _ hf => by simp at hf, fun _ => hml_eq⟩
          | some i₀ =>
            simp only [Option.map_some, Option.elim_some]
            rw [hmate] at hsloop
            let s2 := hgExtend c s1 j₁ i₀
            have hs2_rel : HgPhaseRel n
                (hgExtendList n C (hgDualList n sL (sL.2.1.1.getD j₁.val 0)) j₁.val i₀.val) s2 :=
              hgExtendList_rel hC hs1_rel j₁ i₀
            let bestRow' : Fin n → Fin n := fun j =>
              if vget (vset s1.used j₁ true) j = false ∧ hgRed c s1.y s1.z i₀ j < vget s1.minv j
              then i₀ else bestRow j
            have hs2_inv : HgStepInv c W r s2 bestRow' :=
              hgStepInv_extend hcb hs1_inv hj₁_unused hs1_minv0 hmate
            have hs2_bds := bounds_of_hgPhaseRel_stepInv hs2_rel hs2_inv
            have hs2_mate : s2.mate = mate := hsmate
            have hused_gt : (Finset.univ.filter fun j : Fin n => vget s.used j = true).card <
                (Finset.univ.filter fun j : Fin n => vget s2.used j = true).card := by
              refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                simp only [s2, hgExtend, hgRelax_used]
                by_cases hjj : j = j₁
                · subst hjj; simp [vget_vset_self]
                · rw [vget_vset_ne _ _ (Ne.symm hjj)]; exact hj
              · refine ⟨j₁, ?_, ?_⟩
                · simp [s2, hgExtend, hgRelax_used, vget_vset_self]
                · simp [hj₁_unused]
            refine ⟨⟨hs2_rel.len_y, hs2_rel.len_z, hs2_rel.len_mate, hs2_rel.len_used,
                hs2_rel.len_tree, hs2_rel.len_minv, hs2_rel.len_path, hs2_bds.1, hs2_bds.2.1,
                hs2_bds.2.2.1, hs2_bds.2.2.2.1, hs2_bds.2.2.2.2,
                Or.inl ⟨rfl, s2, bestRow', hs2_rel, hs2_inv, hs2_mate, hsloop⟩⟩,
              fun s' _ hs'rel _ _ => by
                have heq_u : ∀ j : Fin n, vget s'.used j = vget s2.used j := fun j => by
                  rw [← hs'rel.eq_used j, hs2_rel.eq_used j]
                have : (Finset.univ.filter fun j : Fin n => vget s'.used j = true) =
                    (Finset.univ.filter fun j : Fin n => vget s2.used j = true) := by
                  ext j; simp [heq_u j]
                rw [this]; omega,
              fun ht => by simp [hgExtendList] at ht⟩
      · have hfix : hgLoopStepList n C sL = sL := by unfold hgLoopStepList; simp [hdone]
        rw [hfix]
        refine ⟨⟨htr.len_y, htr.len_z, htr.len_mate, htr.len_used, htr.len_tree, htr.len_minv,
            htr.len_path, htr.y_bd, htr.z_bd, htr.mate_bd, htr.minv_bd, htr.path_bd,
            Or.inr ⟨hdone, horel, hob'⟩⟩,
          fun _ _ _ _ hf => by rw [hdone] at hf; simp at hf,
          fun _ => hdone_ml hdone⟩
  obtain ⟨htrn, husedn, hmln⟩ := hmain n (le_refl n)
  have hdone_n : ((hgLoopStepList n C)^[n] (hgInitList n C o r.val)).2.2 = true := by
    rcases htrn.active_or_done with ⟨hndone, s, bestRow, hsrel, hsinv, _, _⟩ | ⟨hdone, _⟩
    · exfalso
      have hcnt := husedn s bestRow hsrel hsinv hndone
      have hcard_le : (Finset.univ.filter fun j : Fin n => vget s.used j = true).card ≤ n := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
      have hall : ∀ j : Fin n, vget s.used j = true := fun j => by
        have hEq : (Finset.univ.filter fun j : Fin n => vget s.used j = true) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simp; omega)
        have hm : j ∈ Finset.univ.filter fun j : Fin n => vget s.used j = true := by
          rw [hEq]; exact Finset.mem_univ j
        exact (Finset.mem_filter.mp hm).2
      obtain ⟨j_free, hj_free⟩ : ∃ j : Fin n, vget s.mate j = none := by
        by_contra hnone; push Not at hnone
        have hcard_l := card_matchedLeft hsinv.matching
        have hcard_r := card_matchedRight hsinv.matching
        have hmr : matchedRight (mateMatching s.mate) = Finset.univ := by
          ext j; simp only [Finset.mem_univ, iff_true, mem_matchedRight, mem_mateMatching]
          cases hm : vget s.mate j with
          | none => exact absurd hm (hnone j)
          | some u => exact ⟨u, rfl⟩
        have hml_lt : (matchedLeft (mateMatching s.mate)).card < n := by
          have hss : matchedLeft (mateMatching s.mate) ⊂ Finset.univ :=
            Finset.ssubset_univ_iff.mpr fun heq => by
              have : r ∈ matchedLeft (mateMatching s.mate) := heq ▸ Finset.mem_univ r
              obtain ⟨j, hj⟩ := mem_matchedLeft.mp this
              exact hsinv.root_free j (mem_mateMatching.mp hj)
          simpa using Finset.card_lt_card hss
        rw [hmr, Finset.card_univ, Fintype.card_fin] at hcard_r; omega
      have := hsinv.used_mate j_free (hall j_free)
      simp [hj_free] at this
    · exact hdone
  rcases htrn.active_or_done with ⟨hndone, _⟩ | ⟨_, horel, hob'⟩
  · rw [hdone_n] at hndone; cases hndone
  · exact ⟨fun k hk => (hmain k hk).1, horel, hob', hmln hdone_n⟩

/-- Prefix invariant relating `k` phases of `hgPhaseList` to `hgRows` on `take k (finRange n)`. -/
theorem hgRowsList_trace {n W : ℕ} {C : List ℤ} {c : Fin n × Fin n → ℤ}
    (hC : ∀ u v : Fin n, matGet n C u.val v.val = c (u, v))
    (hcb : ∀ u v : Fin n, 0 ≤ c (u, v) ∧ c (u, v) ≤ (W : ℤ)) :
    let y0L := (List.range n).map (hgRowMinList n C)
    let z0L := List.replicate n (0 : ℤ)
    let mate0L := List.replicate n (none : Option ℕ)
    let s0 := hgStartState (Vector.ofFn (hgRowMin c)) (Vector.replicate n 0)
      (Vector.replicate n none)
    ∀ k ≤ n,
      let oL := ((List.range n).take k).foldl (hgPhaseList n C) ((y0L, z0L), mate0L)
      let sK := hgRows c ((List.finRange n).take k) s0
      HgOuterRel n oL sK.y sK.z sK.mate ∧
      HgOuterBound c W sK.y sK.z sK.mate ∧
      matchedLeft (mateMatching sK.mate) = ((List.finRange n).take k).toFinset := by
  intro y0L z0L mate0L s0 k
  induction k with
  | zero =>
    intro _
    have hrel0 : HgOuterRel n ((y0L, z0L), mate0L) s0.y s0.z s0.mate :=
      ⟨by simp [y0L], by simp [z0L], by simp [mate0L],
       fun i => by
         rw [getD_of_lt _ _ (by simp [y0L, i.isLt])]
         simp [y0L, s0, hgStartState, vget, hgRowMinList_eq n C c hC i],
       fun j => by
         rw [getD_of_lt _ _ (by simp [z0L, j.isLt])]
         simp [z0L, s0, hgStartState, vget],
       fun j => by
         rw [getD_of_lt _ _ (by simp [mate0L, j.isLt])]
         simp [mate0L, s0, hgStartState, vget]⟩
    have hml0 : matchedLeft (mateMatching s0.mate) = ∅ := by
      ext u; simp [s0, hgStartState, mem_matchedLeft, mem_mateMatching, vget_replicate]
    exact ⟨hrel0, hgOuterBound_start hcb, by simp [hgRows, hml0]⟩
  | succ k ih =>
    intro hk_le
    obtain ⟨hrelK, hobK, hmlK⟩ := ih (by omega)
    have htakeN : (List.range n).take (k + 1) = (List.range n).take k ++ [k] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
    have htakeF : (List.finRange n).take (k + 1) =
        (List.finRange n).take k ++ [⟨k, hk_le⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
    have hrows_append : ∀ (l₁ l₂ : List (Fin n)) (s : HgState n),
        hgRows c (l₁ ++ l₂) s = hgRows c l₂ (hgRows c l₁ s) := by
      intro l₁ l₂; induction l₁ with
      | nil => intro s; rfl
      | cons r rs ih1 => intro s; simp only [List.cons_append, hgRows]; exact ih1 _
    have hfree : (⟨k, hk_le⟩ : Fin n) ∉
        matchedLeft (mateMatching (hgRows c ((List.finRange n).take k) s0).mate) := by
      rw [hmlK, List.mem_toFinset]
      intro hmem
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
      have hj_lt : j < k := by
        have := List.length_take_le k (List.finRange n); omega
      have hget : ((List.finRange n).take k)[j]'hj = ⟨j, by omega⟩ := by simp
      rw [hget] at hjeq
      have : j = k := congrArg Fin.val hjeq
      omega
    obtain ⟨_, hrel', hob', hml'⟩ := hgPhaseList_trace hC hcb hrelK hobK hfree
    rw [htakeN, List.foldl_append, List.foldl_cons, List.foldl_nil, htakeF, hrows_append]
    simp only [hgRows]
    refine ⟨hrel', hob', ?_⟩
    simp [hml', hmlK]

/-- **Exact agreement of `hungarianDualList` with `Cslib.Algorithms.Lean.MaxFlow.hungarian`**. -/
theorem hungarianDualList_eq_hungarian (n : ℕ) (cost : List ℤ) :
    (hungarianDualList n cost).1.length = n ∧
    (hungarianDualList n cost).2.length = n ∧
    (∀ u : Fin n, (hungarianDualList n cost).1.getD u.val 0 =
      (hungarian (decodeCostMatrix n cost)).y u) ∧
    (∀ v : Fin n, (hungarianDualList n cost).2.getD v.val 0 =
      (hungarian (decodeCostMatrix n cost)).z v) := by
  let M := maxAbsList cost
  let C := shiftCostList n cost M
  let c := decodeCostMatrix n cost
  let cShift : Fin n × Fin n → ℤ := fun e => c e + M
  have hC : ∀ u v : Fin n, matGet n C u.val v.val = cShift (u, v) :=
    fun u v => shiftCostList_matGet n cost M u v
  have hcb := shiftCost_bounds n cost
  obtain ⟨hrel, _, _⟩ := hgRowsList_trace hC hcb n (le_refl n)
  have htakeN : (List.range n).take n = List.range n := List.take_of_length_le (by simp)
  have htakeF : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
  rw [htakeN, htakeF] at hrel
  have hshift := hungarian_add_const c M
  unfold hungarianDualList hgRunShifted
  have hlenY : ((List.range n).foldl (hgPhaseList n C)
      (((List.range n).map (hgRowMinList n C), List.replicate n 0),
        List.replicate n none)).1.1.length = n := hrel.len_y
  refine ⟨by simpa [List.length_map] using hlenY, hrel.len_z, fun u => ?_, fun v => ?_⟩
  · have hlt : u.val < (((List.range n).foldl (hgPhaseList n C)
        (((List.range n).map (hgRowMinList n C), List.replicate n 0),
          List.replicate n none)).1.1.map (· - M)).length := by
      rw [List.length_map, hlenY]; exact u.isLt
    rw [getD_of_lt _ _ hlt, List.getElem_map]
    have hget : ((List.range n).foldl (hgPhaseList n C)
        (((List.range n).map (hgRowMinList n C), List.replicate n 0),
          List.replicate n none)).1.1.getD u.val 0 = _ :=
      getD_of_lt _ 0 (by rw [hlenY]; exact u.isLt)
    rw [← hget, hrel.eq_y u]
    have hy_eq : vget (hgRows cShift (List.finRange n)
        (hgStartState (Vector.ofFn (hgRowMin cShift))
          (Vector.replicate n 0) (Vector.replicate n none))).y u =
        (hungarian cShift).y u := rfl
    rw [hy_eq]
    have hs := hshift.2.1 u
    dsimp only [cShift, c] at hs ⊢
    omega
  · rw [hrel.eq_z v]
    exact hshift.2.2 v

end HungarianAgreement

end Papers.arxiv_2409_16173
