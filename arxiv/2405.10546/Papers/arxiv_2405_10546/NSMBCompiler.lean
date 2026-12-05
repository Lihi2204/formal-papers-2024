module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MIT Hardness Group, Erik D. Demaine, Lilly
   Hall, Hayashi Layers, Ricardo Ruiz, Naveen Venkat, "You Can't Solve These Super Mario Bros.
   Levels: Undecidable Mario Games", arXiv:2405.10546, https://arxiv.org/abs/2405.10546, DOI:
   https://doi.org/10.1016/j.tcs.2025.115549. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10546.NSMBModel
import Mathlib.Tactic.FinCases

/-!
# New Super Mario Bros. Series Compiler and Primitive Recursiveness

This module implements `compileToNsmb` compiling any `Inc[1,2]-DecNZ[1,2]-PZ` reachability
problem into a finite 2D `NsmbLevel`, together with `primrec_compileToNsmb` and tile/controller
lookup characterizations used in completeness and soundness.
-/

public section

namespace Papers.arxiv_2405_10546

section NsmbCompiler

/-- Map NSMB port column index `0..5` to `IncDecNZPZLoc` matching `nsmbGadTile`
(`gx = 8, 24, 40, 56, 72, 88`). -/
@[expose] def nsmbPortOfIdx : ℕ → IncDecNZPZLoc
  | 0 => .incIn
  | 1 => .incOut
  | 2 => .pzIn
  | 3 => .pzOut
  | 4 => .decNZIn
  | _ => .decNZOut

/-- Whether NSMB port column index `idx` routes downward (`incIn`, `pzIn`, `decNZIn`). -/
@[expose] def nsmbIdxIsDown : ℕ → Bool
  | 0 => true
  | 2 => true
  | 4 => true
  | _ => false

/-- Total column index `C` (`0 .. C`) of the compiled NSMB level. -/
@[expose] def nsmbColsMax (prob : ReachProblem ℕ IncDecNZPZLoc) : ℕ :=
  1 + 6 * prob.system.gadgets.length + prob.system.edges.length

/-- Disjoint per-gadget event IDs (`0..11`: A, B, C, D, E, F, G, IncTransit, DecTransit,
IncOW, PZOW, DecOW). -/
@[expose] def evGad (k slot : ℕ) : ℕ := 12 * k + slot

/-- One-way door event ID for port `idx` (`0..5`) of gadget `k`. -/
@[expose] def evPortOW (prob : ReachProblem ℕ IncDecNZPZLoc) (k idx : ℕ) : ℕ :=
  12 * prob.system.gadgets.length + 6 * k + idx

/-- One-way door event ID for edge `m`. -/
@[expose] def evEdgeOW (prob : ReachProblem ℕ IncDecNZPZLoc) (m : ℕ) : ℕ :=
  18 * prob.system.gadgets.length + m

/-- Crossover toggle event ID at grid cell `(c, r)`. -/
@[expose] def evXover (prob : ReachProblem ℕ IncDecNZPZLoc) (c r : ℕ) : ℕ :=
  18 * prob.system.gadgets.length + prob.system.edges.length +
    c * (maxVertexBound prob + 1) + r

/-- Crossover tile at cell `(c, r)` with event `evX`: horizontal hallway at `ly = 8`, vertical
hallway at `lx = 8`. -/
@[expose] def nsmbXoverTile (evX lx ly : ℕ) : NsmbTileKind :=
  if ly = 8 then
    if lx = 2 ∨ lx = 13 then openWhenFalse evX else .air
  else if lx = 8 then
    if ly = 2 ∨ ly = 13 then openWhenTrue evX else .air
  else .solid

/-- Tile kind at pixel `(x, y)` inside gadget `k` (`0 ≤ gx < 96`, `0 ≤ y < 16`). -/
@[expose] def nsmbGadTile (k gx y : ℕ) : NsmbTileKind :=
  if y = 0 then
    if gx = 4 ∨ gx = 6 ∨ gx = 7 then .air
    else if gx = 5 then openWhenTrue (evGad k 4)
    else .solid
  else if y = 1 then
    if gx = 1 ∨ gx = 3 ∨ gx = 4 then .air
    else if gx = 2 then openWhenTrue (evGad k 1)
    else .solid
  else if y = 4 ∧ 8 ≤ gx ∧ gx ≤ 24 then
    if gx = 10 then openWhenTrue (evGad k 9)
    else if gx = 13 then openWhenTrue (evGad k 0)
    else if gx = 15 then openWhenFalse (evGad k 0)
    else if gx = 16 then openWhenFalse (evGad k 1)
    else if gx = 17 then openWhenFalse (evGad k 7)
    else .air
  else if y = 8 ∧ 40 ≤ gx ∧ gx ≤ 56 then
    if gx = 41 then openWhenFalse (evGad k 6)
    else if gx = 43 then openWhenTrue (evGad k 10)
    else .air
  else if y = 12 ∧ 72 ≤ gx ∧ gx ≤ 88 then
    if gx = 73 then openWhenTrue (evGad k 6)
    else if gx = 75 then openWhenTrue (evGad k 11)
    else if gx = 78 then openWhenTrue (evGad k 3)
    else if gx = 80 then openWhenFalse (evGad k 3)
    else if gx = 81 then openWhenFalse (evGad k 4)
    else if gx = 82 then openWhenFalse (evGad k 8)
    else .air
  else if 4 ≤ y ∧ (gx = 8 ∨ gx = 24) then .air
  else if 8 ≤ y ∧ (gx = 40 ∨ gx = 56) then .air
  else if 12 ≤ y ∧ (gx = 72 ∨ gx = 88) then .air
  else .solid

/-- Tile kind at grid coordinate `(x, y)` of the compiled NSMB level. -/
@[expose] def nsmbTileAt (prob : ReachProblem ℕ IncDecNZPZLoc) (x y : ℕ) : NsmbTileKind :=
  let c := x / 16
  let r := y / 16
  let lx := x % 16
  let ly := y % 16
  let K := prob.system.gadgets.length
  let E := prob.system.edges.length
  let C := nsmbColsMax prob
  if r = 0 then
    if 1 ≤ c ∧ c ≤ 6 * K then
      let k := (c - 1) / 6
      let gx := x - (16 + 96 * k)
      nsmbGadTile k gx y
    else .solid
  else
    let v := r - 1
    if c = 0 then if lx ≥ 8 ∧ ly = 8 then .air else .solid
    else if c = C then if lx ≤ 8 ∧ ly = 8 then .air else .solid
    else if 1 ≤ c ∧ c ≤ 6 * K then
      let k := (c - 1) / 6
      let idx := (c - 1) % 6
      let g := prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩
      let tgt := g.port (nsmbPortOfIdx idx)
      if v < tgt then nsmbXoverTile (evXover prob c r) lx ly
      else if v = tgt then
        if ly = 8 then .air
        else if lx = 8 ∧ ly ≤ 7 then
          if ly = 6 then openWhenTrue (evPortOW prob k idx) else .air
        else .solid
      else if ly = 8 then .air else .solid
    else if 6 * K + 1 ≤ c ∧ c ≤ 6 * K + E then
      let m := c - (1 + 6 * K)
      let e := prob.system.edges[m]?.getD (0, 0)
      let lo := min e.1 e.2
      let hi := max e.1 e.2
      if lo < hi then
        if v = lo then
          if ly = 8 then .air
          else if lx = 8 ∧ 9 ≤ ly then .air
          else .solid
        else if lo < v ∧ v < hi then nsmbXoverTile (evXover prob c r) lx ly
        else if v = hi then
          if ly = 8 then .air else if lx = 8 ∧ ly ≤ 7 then .air else .solid
        else if ly = 8 then .air else .solid
      else if ly = 8 then .air else .solid
    else .solid

/-- Location controllers for gadget `k`. -/
@[expose] def nsmbGadLocCtrls (k : ℕ) : List NsmbLocCtrl :=
  let x0 := 16 + 96 * k
  [ ⟨x0 + 9, 4, evGad k 9, true, true, false⟩,
    ⟨x0 + 11, 4, evGad k 9, false, true, false⟩,
    ⟨x0 + 12, 4, evGad k 0, true, true, false⟩,
    ⟨x0 + 14, 4, evGad k 0, false, true, false⟩,
    ⟨x0 + 42, 8, evGad k 10, true, true, false⟩,
    ⟨x0 + 44, 8, evGad k 10, false, true, false⟩,
    ⟨x0 + 74, 12, evGad k 11, true, true, false⟩,
    ⟨x0 + 76, 12, evGad k 11, false, true, false⟩,
    ⟨x0 + 77, 12, evGad k 3, true, true, false⟩,
    ⟨x0 + 79, 12, evGad k 3, false, true, false⟩,
    ⟨x0 + 4, 1, evGad k 2, true, false, false⟩,
    ⟨x0 + 7, 0, evGad k 5, true, false, true⟩ ]

/-- Event controllers for gadget `k`. -/
@[expose] def nsmbGadEvCtrls (k : ℕ) : List NsmbEvCtrl :=
  [ ⟨evGad k 0, true, evGad k 2, false⟩,
    ⟨evGad k 0, true, evGad k 1, true⟩,
    ⟨evGad k 2, true, evGad k 1, false⟩,
    ⟨evGad k 3, true, evGad k 5, false⟩,
    ⟨evGad k 3, true, evGad k 4, true⟩,
    ⟨evGad k 5, true, evGad k 4, false⟩ ]

/-- Zone occupancy sensors for gadget `k`. -/
@[expose] def nsmbGadZones (k : ℕ) : List NsmbZone :=
  let x0 := 16 + 96 * k
  [ ⟨evGad k 6, [(x0 + 4, 0)]⟩,
    ⟨evGad k 7, [(x0 + 2, 1), (x0 + 3, 1), (x0 + 4, 1)]⟩,
    ⟨evGad k 8, [(x0 + 5, 0), (x0 + 6, 0)]⟩ ]

/-- Location controllers for directional one-way on port `(k, idx)` or edge `m`. -/
@[expose] def nsmbOneWayCtrls (x y0 y2 ev : ℕ) (goDown : Bool) : List NsmbLocCtrl :=
  if goDown then
    [⟨x, y2, ev, true, true, false⟩, ⟨x, y0, ev, false, true, false⟩]
  else
    [⟨x, y0, ev, true, true, false⟩, ⟨x, y2, ev, false, true, false⟩]

/-- Location controllers inside a crossover cell `(c, r)` with event `evX`. -/
@[expose] def nsmbXoverCtrls (c r evX : ℕ) : List NsmbLocCtrl :=
  let x0 := 16 * c
  let y0 := 16 * r
  [ ⟨x0 + 1, y0 + 8, evX, false, true, false⟩,
    ⟨x0 + 14, y0 + 8, evX, false, true, false⟩,
    ⟨x0 + 8, y0 + 1, evX, true, true, false⟩,
    ⟨x0 + 8, y0 + 14, evX, true, true, false⟩ ]

/-- Crossover controllers at cell `(c, r)` in `prob`. -/
@[expose] def nsmbCellXoverCtrls (prob : ReachProblem ℕ IncDecNZPZLoc) (c r : ℕ) :
    List NsmbLocCtrl :=
  let K := prob.system.gadgets.length
  let E := prob.system.edges.length
  if r = 0 then []
  else
    let v := r - 1
    if 1 ≤ c ∧ c ≤ 6 * K then
      let k := (c - 1) / 6
      let idx := (c - 1) % 6
      let tgt := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx)
      if v < tgt then nsmbXoverCtrls c r (evXover prob c r) else []
    else if 6 * K + 1 ≤ c ∧ c ≤ 6 * K + E then
      let m := c - (1 + 6 * K)
      let e := prob.system.edges[m]?.getD (0, 0)
      if min e.1 e.2 < v ∧ v < max e.1 e.2 then nsmbXoverCtrls c r (evXover prob c r) else []
    else []

/-- Compile an `Inc[1,2]-DecNZ[1,2]-PZ` reachability problem to an `NsmbLevel`. -/
@[expose] def compileToNsmb (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) : NsmbLevel :=
  let K := prob.system.gadgets.length
  let V := maxVertexBound prob
  let C := nsmbColsMax prob
  let W := 16 * (C + 1)
  let H := 16 * (V + 1)
  let tiles := (List.range W).flatMap fun x =>
    (List.range H).flatMap fun y =>
      match nsmbTileAt prob x y with
      | .air => []
      | k => [⟨x, y, k⟩]
  let gadCtrls := (List.range K).flatMap nsmbGadLocCtrls
  let portCtrls := (List.range K).flatMap fun k =>
    (List.range 6).flatMap fun idx =>
      let g := prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩
      let tgt := g.port (nsmbPortOfIdx idx)
      let c := 1 + 6 * k + idx
      nsmbOneWayCtrls (16 * c + 8) (16 * (tgt + 1) + 5) (16 * (tgt + 1) + 7)
        (evPortOW prob k idx) (nsmbIdxIsDown idx)
  let xoverCtrls := (List.range (C + 1)).flatMap fun c =>
    (List.range (V + 1)).flatMap fun r => nsmbCellXoverCtrls prob c r
  let evCtrls := (List.range K).flatMap nsmbGadEvCtrls
  let zones := (List.range K).flatMap nsmbGadZones
  let spawners := (List.range K).map fun k => (16 + 96 * k + 1, 1)
  let initGoombas := (List.range K).flatMap fun k =>
    let g := prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩
    List.replicate g.init (16 + 96 * k + 4, 0)
  { game := game
    width := W
    height := H
    tiles := tiles
    locCtrls := gadCtrls ++ portCtrls ++ xoverCtrls
    evCtrls := evCtrls
    zones := zones
    spawners := spawners
    start := (8, 16 * (prob.start + 1) + 8)
    goal := (8, 16 * (prob.goal + 1) + 8)
    initGoombas := initGoombas
    initEvents := [] }

/-- Unfolding equation for `nsmbPortOfIdx`. -/
theorem nsmbPortOfIdx_eq (idx : ℕ) :
    nsmbPortOfIdx idx =
      match idx with
      | 0 => IncDecNZPZLoc.incIn
      | 1 => .incOut
      | 2 => .pzIn
      | 3 => .pzOut
      | 4 => .decNZIn
      | _ => .decNZOut := by
  cases idx with
  | zero => rfl
  | succ n => rcases n with _ | _ | _ | _ | _ <;> rfl

/-- Unfolding equation for `nsmbIdxIsDown`. -/
theorem nsmbIdxIsDown_eq (idx : ℕ) :
    nsmbIdxIsDown idx =
      match idx with
      | 0 => true
      | 2 => true
      | 4 => true
      | _ => false := by
  cases idx with
  | zero => rfl
  | succ n => rcases n with _ | _ | _ | _ | _ <;> rfl

/-- Unfolding equation for `nsmbColsMax`. -/
theorem nsmbColsMax_eq (prob : ReachProblem ℕ IncDecNZPZLoc) :
    nsmbColsMax prob = 1 + 6 * prob.system.gadgets.length + prob.system.edges.length := rfl

/-- Unfolding equation for `evGad`. -/
theorem evGad_eq (k slot : ℕ) : evGad k slot = 12 * k + slot := rfl

/-- Unfolding equation for `evPortOW`. -/
theorem evPortOW_eq (prob : ReachProblem ℕ IncDecNZPZLoc) (k idx : ℕ) :
    evPortOW prob k idx = 12 * prob.system.gadgets.length + 6 * k + idx := rfl

/-- Unfolding equation for `evXover`. -/
theorem evXover_eq (prob : ReachProblem ℕ IncDecNZPZLoc) (c r : ℕ) :
    evXover prob c r =
      18 * prob.system.gadgets.length + prob.system.edges.length +
        c * (maxVertexBound prob + 1) + r := rfl

/-- Unfolding equation for `nsmbXoverTile`. -/
theorem nsmbXoverTile_eq (evX lx ly : ℕ) :
    nsmbXoverTile evX lx ly =
      (if ly = 8 then
         if lx = 2 ∨ lx = 13 then openWhenFalse evX else .air
       else if lx = 8 then
         if ly = 2 ∨ ly = 13 then openWhenTrue evX else .air
       else .solid) := rfl

/-- Unfolding equation for `nsmbGadTile`. -/
theorem nsmbGadTile_eq (k gx y : ℕ) :
    nsmbGadTile k gx y =
      (if y = 0 then
         if gx = 4 ∨ gx = 6 ∨ gx = 7 then .air
         else if gx = 5 then openWhenTrue (evGad k 4)
         else .solid
       else if y = 1 then
         if gx = 1 ∨ gx = 3 ∨ gx = 4 then .air
         else if gx = 2 then openWhenTrue (evGad k 1)
         else .solid
       else if y = 4 ∧ 8 ≤ gx ∧ gx ≤ 24 then
         if gx = 10 then openWhenTrue (evGad k 9)
         else if gx = 13 then openWhenTrue (evGad k 0)
         else if gx = 15 then openWhenFalse (evGad k 0)
         else if gx = 16 then openWhenFalse (evGad k 1)
         else if gx = 17 then openWhenFalse (evGad k 7)
         else .air
       else if y = 8 ∧ 40 ≤ gx ∧ gx ≤ 56 then
         if gx = 41 then openWhenFalse (evGad k 6)
         else if gx = 43 then openWhenTrue (evGad k 10)
         else .air
       else if y = 12 ∧ 72 ≤ gx ∧ gx ≤ 88 then
         if gx = 73 then openWhenTrue (evGad k 6)
         else if gx = 75 then openWhenTrue (evGad k 11)
         else if gx = 78 then openWhenTrue (evGad k 3)
         else if gx = 80 then openWhenFalse (evGad k 3)
         else if gx = 81 then openWhenFalse (evGad k 4)
         else if gx = 82 then openWhenFalse (evGad k 8)
         else .air
       else if 4 ≤ y ∧ (gx = 8 ∨ gx = 24) then .air
       else if 8 ≤ y ∧ (gx = 40 ∨ gx = 56) then .air
       else if 12 ≤ y ∧ (gx = 72 ∨ gx = 88) then .air
       else .solid) := rfl

/-- Unfolding equation for `nsmbTileAt`. -/
theorem nsmbTileAt_eq (prob : ReachProblem ℕ IncDecNZPZLoc) (x y : ℕ) :
    nsmbTileAt prob x y =
      (let c := x / 16
       let r := y / 16
       let lx := x % 16
       let ly := y % 16
       let K := prob.system.gadgets.length
       let E := prob.system.edges.length
       let C := nsmbColsMax prob
       if r = 0 then
         if 1 ≤ c ∧ c ≤ 6 * K then
           let k := (c - 1) / 6
           let gx := x - (16 + 96 * k)
           nsmbGadTile k gx y
         else .solid
       else
         let v := r - 1
         if c = 0 then if lx ≥ 8 ∧ ly = 8 then .air else .solid
         else if c = C then if lx ≤ 8 ∧ ly = 8 then .air else .solid
         else if 1 ≤ c ∧ c ≤ 6 * K then
           let k := (c - 1) / 6
           let idx := (c - 1) % 6
           let g := prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩
           let tgt := g.port (nsmbPortOfIdx idx)
           if v < tgt then nsmbXoverTile (evXover prob c r) lx ly
           else if v = tgt then
             if ly = 8 then .air
             else if lx = 8 ∧ ly ≤ 7 then
               if ly = 6 then openWhenTrue (evPortOW prob k idx) else .air
             else .solid
           else if ly = 8 then .air else .solid
         else if 6 * K + 1 ≤ c ∧ c ≤ 6 * K + E then
           let m := c - (1 + 6 * K)
           let e := prob.system.edges[m]?.getD (0, 0)
           let lo := min e.1 e.2
           let hi := max e.1 e.2
           if lo < hi then
             if v = lo then
               if ly = 8 then .air
               else if lx = 8 ∧ 9 ≤ ly then .air
               else .solid
             else if lo < v ∧ v < hi then nsmbXoverTile (evXover prob c r) lx ly
             else if v = hi then
               if ly = 8 then .air else if lx = 8 ∧ ly ≤ 7 then .air else .solid
             else if ly = 8 then .air else .solid
           else if ly = 8 then .air else .solid
         else .solid) := rfl

/-- Unfolding equation for `nsmbGadLocCtrls`. -/
theorem nsmbGadLocCtrls_eq (k : ℕ) :
    nsmbGadLocCtrls k =
      (let x0 := 16 + 96 * k
       [ ⟨x0 + 9, 4, evGad k 9, true, true, false⟩,
         ⟨x0 + 11, 4, evGad k 9, false, true, false⟩,
         ⟨x0 + 12, 4, evGad k 0, true, true, false⟩,
         ⟨x0 + 14, 4, evGad k 0, false, true, false⟩,
         ⟨x0 + 42, 8, evGad k 10, true, true, false⟩,
         ⟨x0 + 44, 8, evGad k 10, false, true, false⟩,
         ⟨x0 + 74, 12, evGad k 11, true, true, false⟩,
         ⟨x0 + 76, 12, evGad k 11, false, true, false⟩,
         ⟨x0 + 77, 12, evGad k 3, true, true, false⟩,
         ⟨x0 + 79, 12, evGad k 3, false, true, false⟩,
         ⟨x0 + 4, 1, evGad k 2, true, false, false⟩,
         ⟨x0 + 7, 0, evGad k 5, true, false, true⟩ ]) := rfl

/-- Unfolding equation for `nsmbGadEvCtrls`. -/
theorem nsmbGadEvCtrls_eq (k : ℕ) :
    nsmbGadEvCtrls k =
      [ ⟨evGad k 0, true, evGad k 2, false⟩,
        ⟨evGad k 0, true, evGad k 1, true⟩,
        ⟨evGad k 2, true, evGad k 1, false⟩,
        ⟨evGad k 3, true, evGad k 5, false⟩,
        ⟨evGad k 3, true, evGad k 4, true⟩,
        ⟨evGad k 5, true, evGad k 4, false⟩ ] := rfl

/-- Unfolding equation for `nsmbGadZones`. -/
theorem nsmbGadZones_eq (k : ℕ) :
    nsmbGadZones k =
      (let x0 := 16 + 96 * k
       [ ⟨evGad k 6, [(x0 + 4, 0)]⟩,
         ⟨evGad k 7, [(x0 + 2, 1), (x0 + 3, 1), (x0 + 4, 1)]⟩,
         ⟨evGad k 8, [(x0 + 5, 0), (x0 + 6, 0)]⟩ ]) := rfl

/-- Unfolding equation for `nsmbOneWayCtrls`. -/
theorem nsmbOneWayCtrls_eq (x y0 y2 ev : ℕ) (goDown : Bool) :
    nsmbOneWayCtrls x y0 y2 ev goDown =
      (if goDown then
         [⟨x, y2, ev, true, true, false⟩, ⟨x, y0, ev, false, true, false⟩]
       else
         [⟨x, y0, ev, true, true, false⟩, ⟨x, y2, ev, false, true, false⟩]) := rfl

/-- Unfolding equation for `nsmbXoverCtrls`. -/
theorem nsmbXoverCtrls_eq (c r evX : ℕ) :
    nsmbXoverCtrls c r evX =
      (let x0 := 16 * c
       let y0 := 16 * r
       [ ⟨x0 + 1, y0 + 8, evX, false, true, false⟩,
         ⟨x0 + 14, y0 + 8, evX, false, true, false⟩,
         ⟨x0 + 8, y0 + 1, evX, true, true, false⟩,
         ⟨x0 + 8, y0 + 14, evX, true, true, false⟩ ]) := rfl

/-- Unfolding equation for `nsmbCellXoverCtrls`. -/
theorem nsmbCellXoverCtrls_eq (prob : ReachProblem ℕ IncDecNZPZLoc) (c r : ℕ) :
    nsmbCellXoverCtrls prob c r =
      (let K := prob.system.gadgets.length
       let E := prob.system.edges.length
       if r = 0 then []
       else
         let v := r - 1
         if 1 ≤ c ∧ c ≤ 6 * K then
           let k := (c - 1) / 6
           let idx := (c - 1) % 6
           let tgt := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx)
           if v < tgt then nsmbXoverCtrls c r (evXover prob c r) else []
         else if 6 * K + 1 ≤ c ∧ c ≤ 6 * K + E then
           let m := c - (1 + 6 * K)
           let e := prob.system.edges[m]?.getD (0, 0)
           if min e.1 e.2 < v ∧ v < max e.1 e.2 then nsmbXoverCtrls c r (evXover prob c r) else []
         else []) := rfl

/-- Unfolding equation for `compileToNsmb`. -/
theorem compileToNsmb_eq (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc) :
    compileToNsmb game prob =
      (let K := prob.system.gadgets.length
       let V := maxVertexBound prob
       let C := nsmbColsMax prob
       let W := 16 * (C + 1)
       let H := 16 * (V + 1)
       let tiles := (List.range W).flatMap fun x =>
         (List.range H).flatMap fun y =>
           match nsmbTileAt prob x y with
           | .air => []
           | k => [⟨x, y, k⟩]
       let gadCtrls := (List.range K).flatMap nsmbGadLocCtrls
       let portCtrls := (List.range K).flatMap fun k =>
         (List.range 6).flatMap fun idx =>
           let g := prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩
           let tgt := g.port (nsmbPortOfIdx idx)
           let c := 1 + 6 * k + idx
           nsmbOneWayCtrls (16 * c + 8) (16 * (tgt + 1) + 5) (16 * (tgt + 1) + 7)
             (evPortOW prob k idx) (nsmbIdxIsDown idx)
       let xoverCtrls := (List.range (C + 1)).flatMap fun c =>
         (List.range (V + 1)).flatMap fun r => nsmbCellXoverCtrls prob c r
       let evCtrls := (List.range K).flatMap nsmbGadEvCtrls
       let zones := (List.range K).flatMap nsmbGadZones
       let spawners := (List.range K).map fun k => (16 + 96 * k + 1, 1)
       let initGoombas := (List.range K).flatMap fun k =>
         let g := prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩
         List.replicate g.init (16 + 96 * k + 4, 0)
       { game := game
         width := W
         height := H
         tiles := tiles
         locCtrls := gadCtrls ++ portCtrls ++ xoverCtrls
         evCtrls := evCtrls
         zones := zones
         spawners := spawners
         start := (8, 16 * (prob.start + 1) + 8)
         goal := (8, 16 * (prob.goal + 1) + 8)
         initGoombas := initGoombas
         initEvents := [] }) := rfl

theorem nsmbTileBlocking_compile (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (evs : List ℕ) (x y : ℕ) :
    nsmbTileBlocking (compileToNsmb game prob) evs (x, y) =
      (!(decide (x < 16 * (nsmbColsMax prob + 1)) && decide (y < 16 * (maxVertexBound prob + 1))) ||
        nsmbIsSolidTile (nsmbTileAt prob x y) evs) := by
  simp only [nsmbTileBlocking_eq, compileToNsmb]
  by_cases hx : x < 16 * (nsmbColsMax prob + 1) <;>
    by_cases hy : y < 16 * (maxVertexBound prob + 1)
  · simp only [hx, hy, decide_true, Bool.and_self, Bool.not_true]
    rw [Bool.false_or, Bool.eq_iff_iff, List.any_eq_true]
    simp only [List.mem_flatMap, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨t, ⟨x', _, y', _, hmem⟩, ⟨hx', hy'⟩, hsol⟩
      cases htk : nsmbTileAt prob x' y'
      · simp only [htk, List.not_mem_nil] at hmem
      · simp only [htk, List.mem_singleton] at hmem
        cases hmem; cases hx'; cases hy'; simpa [htk] using hsol
      · simp only [htk, List.mem_singleton] at hmem
        cases hmem; cases hx'; cases hy'; simpa [htk] using hsol
    · intro hsol
      cases htk : nsmbTileAt prob x y with
      | air => simp [htk, nsmbIsSolidTile_eq] at hsol
      | solid => exact ⟨⟨x, y, .solid⟩, ⟨x, hx, y, hy, by simp [htk]⟩, ⟨rfl, rfl⟩, rfl⟩
      | eventBlock ev b =>
        refine ⟨⟨x, y, .eventBlock ev b⟩, ⟨x, hx, y, hy, by simp [htk]⟩, ⟨rfl, rfl⟩, ?_⟩
        simpa [htk] using hsol
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]

end NsmbCompiler

section CompilerPrimrec

private theorem primrec_rpSys : Primrec (ReachProblem.system : ReachProblem ℕ IncDecNZPZLoc → _) :=
  Primrec.fst.comp (Primrec.of_equiv (e := reachProblemEquiv))

private theorem primrec_rpStart : Primrec (ReachProblem.start : ReachProblem ℕ IncDecNZPZLoc → _) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := reachProblemEquiv)))

private theorem primrec_rpGoal : Primrec (ReachProblem.goal : ReachProblem ℕ IncDecNZPZLoc → _) :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := reachProblemEquiv)))

private theorem primrec_sysGads : Primrec (System.gadgets : System ℕ IncDecNZPZLoc → _) :=
  Primrec.fst.comp (Primrec.of_equiv (e := systemEquiv))

private theorem primrec_sysEdges : Primrec (System.edges : System ℕ IncDecNZPZLoc → _) :=
  Primrec.snd.comp (Primrec.of_equiv (e := systemEquiv))

private theorem primrec_gadInit : Primrec (GadgetInst.init : GadgetInst ℕ IncDecNZPZLoc → _) :=
  Primrec.fst.comp (Primrec.of_equiv (e := gadgetInstEquiv incDecNZPZLocEquiv))

private theorem primrec_gadPort :
    Primrec₂ fun (g : GadgetInst ℕ IncDecNZPZLoc) (l : IncDecNZPZLoc) => g.port l :=
  (Primrec.fin_app.comp
    ((Primrec.snd.comp (Primrec.of_equiv (e := gadgetInstEquiv incDecNZPZLocEquiv))).comp
      Primrec.fst)
    ((Primrec.of_equiv (e := incDecNZPZLocEquiv)).comp Primrec.snd)).to₂.of_eq fun g l => by
      simp [gadgetInstEquiv_apply]

private theorem primrec_nsmbColsMax : Primrec nsmbColsMax :=
  (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.const 6)
      (Primrec.list_length.comp (primrec_sysGads.comp primrec_rpSys))))
    (Primrec.list_length.comp (primrec_sysEdges.comp primrec_rpSys))).of_eq fun _ => rfl

private theorem primrec_maxVertexBound : Primrec maxVertexBound := by
  have hgp : Primrec gadgetMaxPort := by
    have p0 := primrec_gadPort.comp Primrec.id (Primrec.const IncDecNZPZLoc.incIn)
    have p1 := primrec_gadPort.comp Primrec.id (Primrec.const IncDecNZPZLoc.incOut)
    have p2 := primrec_gadPort.comp Primrec.id (Primrec.const IncDecNZPZLoc.pzIn)
    have p3 := primrec_gadPort.comp Primrec.id (Primrec.const IncDecNZPZLoc.pzOut)
    have p4 := primrec_gadPort.comp Primrec.id (Primrec.const IncDecNZPZLoc.decNZIn)
    have p5 := primrec_gadPort.comp Primrec.id (Primrec.const IncDecNZPZLoc.decNZOut)
    exact (Primrec.nat_max.comp p0 (Primrec.nat_max.comp p1 (Primrec.nat_max.comp p2
      (Primrec.nat_max.comp p3 (Primrec.nat_max.comp p4 p5))))).of_eq fun _ => rfl
  have hgMax := Primrec.list_foldl (primrec_sysGads.comp primrec_rpSys) (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (hgp.comp (Primrec.snd.comp Primrec.snd))).to₂
  have heMax := Primrec.list_foldl (primrec_sysEdges.comp primrec_rpSys) (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_max.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂
  exact (Primrec.nat_add.comp (Primrec.const 1)
    (Primrec.nat_max.comp primrec_rpStart (Primrec.nat_max.comp primrec_rpGoal
      (Primrec.nat_max.comp hgMax heMax)))).of_eq fun _ => rfl

private theorem primrec_nsmbPortOfIdx : Primrec nsmbPortOfIdx := by
  have f4 := Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 4))
    (Primrec.const IncDecNZPZLoc.decNZIn) (Primrec.const IncDecNZPZLoc.decNZOut)
  have f3 := Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 3))
    (Primrec.const IncDecNZPZLoc.pzOut) f4
  have f2 := Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 2))
    (Primrec.const IncDecNZPZLoc.pzIn) f3
  have f1 := Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1))
    (Primrec.const IncDecNZPZLoc.incOut) f2
  have f0 := Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
    (Primrec.const IncDecNZPZLoc.incIn) f1
  refine f0.of_eq fun n => ?_
  rcases n with _ | _ | _ | _ | _ | _ <;> rfl

private theorem primrec_nsmbIdxIsDown : Primrec nsmbIdxIsDown := by
  have p : PrimrecPred fun n : ℕ => n = 0 ∨ n = 2 ∨ n = 4 :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).or
      ((Primrec.eq.comp Primrec.id (Primrec.const 2)).or
        (Primrec.eq.comp Primrec.id (Primrec.const 4)))
  refine p.decide.of_eq fun n => ?_
  rcases n with _ | _ | _ | _ | _ | _ <;> rfl

private theorem primrec_evGad : Primrec₂ evGad :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 12) Primrec.fst)
    Primrec.snd).to₂.of_eq fun _ _ => rfl

private theorem primrec_evPortOW :
    Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => evPortOW x.1 x.2.1 x.2.2 :=
  (Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 12)
        (Primrec.list_length.comp (primrec_sysGads.comp (primrec_rpSys.comp Primrec.fst))))
      (Primrec.nat_mul.comp (Primrec.const 6) (Primrec.fst.comp Primrec.snd)))
    (Primrec.snd.comp Primrec.snd)).of_eq fun _ => rfl

private theorem primrec_evEdgeOW :
    Primrec₂ fun (p : ReachProblem ℕ IncDecNZPZLoc) (m : ℕ) => evEdgeOW p m :=
  (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 18)
      (Primrec.list_length.comp (primrec_sysGads.comp (primrec_rpSys.comp Primrec.fst))))
    Primrec.snd).to₂.of_eq fun _ _ => rfl

private theorem primrec_evXover :
    Primrec fun x : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => evXover x.1 x.2.1 x.2.2 :=
  (Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 18)
          (Primrec.list_length.comp (primrec_sysGads.comp (primrec_rpSys.comp Primrec.fst))))
        (Primrec.list_length.comp (primrec_sysEdges.comp (primrec_rpSys.comp Primrec.fst))))
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.succ.comp (primrec_maxVertexBound.comp Primrec.fst))))
    (Primrec.snd.comp Primrec.snd)).of_eq fun _ => rfl

private theorem primrec_mkEventBlock :
    Primrec₂ fun (ev : ℕ) (b : Bool) => NsmbTileKind.eventBlock ev b := by
  have hmk : Primrec fun s : Unit ⊕ Unit ⊕ (ℕ × Bool) => nsmbTileKindEquiv.symm s :=
    Primrec.of_equiv_symm (e := nsmbTileKindEquiv)
  exact (hmk.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
    (Primrec.pair Primrec.fst Primrec.snd)))).to₂.of_eq fun _ _ => rfl

private theorem primrec_nsmbXoverTile :
    Primrec fun x : ℕ × ℕ × ℕ => nsmbXoverTile x.1 x.2.1 x.2.2 := by
  have hev : Primrec fun x : ℕ × ℕ × ℕ => x.1 := Primrec.fst
  have hlx : Primrec fun x : ℕ × ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have hly : Primrec fun x : ℕ × ℕ × ℕ => x.2.2 := Primrec.snd.comp Primrec.snd
  have hopenF := primrec_mkEventBlock.comp hev (Primrec.const true)
  have hopenT := primrec_mkEventBlock.comp hev (Primrec.const false)
  have br1 := Primrec.ite
    ((Primrec.eq.comp hlx (Primrec.const 2)).or (Primrec.eq.comp hlx (Primrec.const 13)))
    hopenF (Primrec.const NsmbTileKind.air)
  have br2 := Primrec.ite
    ((Primrec.eq.comp hly (Primrec.const 2)).or (Primrec.eq.comp hly (Primrec.const 13)))
    hopenT (Primrec.const NsmbTileKind.air)
  exact (Primrec.ite (Primrec.eq.comp hly (Primrec.const 8)) br1
    (Primrec.ite (Primrec.eq.comp hlx (Primrec.const 8)) br2
      (Primrec.const NsmbTileKind.solid))).of_eq fun _ => rfl

private theorem primrec_nsmbGadTile :
    Primrec fun x : ℕ × ℕ × ℕ => nsmbGadTile x.1 x.2.1 x.2.2 := by
  have hk : Primrec fun x : ℕ × ℕ × ℕ => x.1 := Primrec.fst
  have hgx : Primrec fun x : ℕ × ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have hy : Primrec fun x : ℕ × ℕ × ℕ => x.2.2 := Primrec.snd.comp Primrec.snd
  have eqx (n : ℕ) := Primrec.eq.comp hgx (Primrec.const n)
  have ot (s : ℕ) := primrec_mkEventBlock.comp (primrec_evGad.comp hk (Primrec.const s))
    (Primrec.const false)
  have of (s : ℕ) := primrec_mkEventBlock.comp (primrec_evGad.comp hk (Primrec.const s))
    (Primrec.const true)
  have b0 := Primrec.ite ((eqx 4).or ((eqx 6).or (eqx 7))) (Primrec.const NsmbTileKind.air)
    (Primrec.ite (eqx 5) (ot 4) (Primrec.const NsmbTileKind.solid))
  have b1 := Primrec.ite ((eqx 1).or ((eqx 3).or (eqx 4))) (Primrec.const NsmbTileKind.air)
    (Primrec.ite (eqx 2) (ot 1) (Primrec.const NsmbTileKind.solid))
  have b4 := Primrec.ite (eqx 10) (ot 9)
    (Primrec.ite (eqx 13) (ot 0)
    (Primrec.ite (eqx 15) (of 0)
    (Primrec.ite (eqx 16) (of 1)
    (Primrec.ite (eqx 17) (of 7) (Primrec.const NsmbTileKind.air)))))
  have b8 := Primrec.ite (eqx 41) (of 6)
    (Primrec.ite (eqx 43) (ot 10) (Primrec.const NsmbTileKind.air))
  have b12 := Primrec.ite (eqx 73) (ot 6)
    (Primrec.ite (eqx 75) (ot 11)
    (Primrec.ite (eqx 78) (ot 3)
    (Primrec.ite (eqx 80) (of 3)
    (Primrec.ite (eqx 81) (of 4)
    (Primrec.ite (eqx 82) (of 8) (Primrec.const NsmbTileKind.air))))))
  have c4 := (Primrec.eq.comp hy (Primrec.const 4)).and
    ((Primrec.nat_le.comp (Primrec.const 8) hgx).and (Primrec.nat_le.comp hgx (Primrec.const 24)))
  have c8 := (Primrec.eq.comp hy (Primrec.const 8)).and
    ((Primrec.nat_le.comp (Primrec.const 40) hgx).and (Primrec.nat_le.comp hgx (Primrec.const 56)))
  have c12 := (Primrec.eq.comp hy (Primrec.const 12)).and
    ((Primrec.nat_le.comp (Primrec.const 72) hgx).and (Primrec.nat_le.comp hgx (Primrec.const 88)))
  have s4 := (Primrec.nat_le.comp (Primrec.const 4) hy).and ((eqx 8).or (eqx 24))
  have s8 := (Primrec.nat_le.comp (Primrec.const 8) hy).and ((eqx 40).or (eqx 56))
  have s12 := (Primrec.nat_le.comp (Primrec.const 12) hy).and ((eqx 72).or (eqx 88))
  have tail := Primrec.ite s4 (Primrec.const NsmbTileKind.air)
    (Primrec.ite s8 (Primrec.const NsmbTileKind.air)
    (Primrec.ite s12 (Primrec.const NsmbTileKind.air) (Primrec.const NsmbTileKind.solid)))
  exact (Primrec.ite (Primrec.eq.comp hy (Primrec.const 0)) b0
    (Primrec.ite (Primrec.eq.comp hy (Primrec.const 1)) b1
    (Primrec.ite c4 b4 (Primrec.ite c8 b8 (Primrec.ite c12 b12 tail))))).of_eq fun _ => rfl

private theorem primrec_nsmbTileAt :
    Primrec fun t : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => nsmbTileAt t.1 t.2.1 t.2.2 := by
  have hp : Primrec fun t : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => t.1 := Primrec.fst
  have hx : Primrec fun t : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => t.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hy : Primrec fun t : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => t.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hc := Primrec.nat_div.comp hx (Primrec.const 16)
  have hr := Primrec.nat_div.comp hy (Primrec.const 16)
  have hlx := Primrec.nat_mod.comp hx (Primrec.const 16)
  have hly := Primrec.nat_mod.comp hy (Primrec.const 16)
  have hK := Primrec.list_length.comp (primrec_sysGads.comp (primrec_rpSys.comp hp))
  have hE := Primrec.list_length.comp (primrec_sysEdges.comp (primrec_rpSys.comp hp))
  have hC := primrec_nsmbColsMax.comp hp
  have hc1 := (Primrec.nat_le.comp (Primrec.const 1) hc).and
    (Primrec.nat_le.comp hc (Primrec.nat_mul.comp (Primrec.const 6) hK))
  have hcm1 := Primrec.nat_sub.comp hc (Primrec.const 1)
  have hk := Primrec.nat_div.comp hcm1 (Primrec.const 6)
  have hidx := Primrec.nat_mod.comp hcm1 (Primrec.const 6)
  have hr0 := Primrec.ite hc1
    (primrec_nsmbGadTile.comp (Primrec.pair hk (Primrec.pair
      (Primrec.nat_sub.comp hx (Primrec.nat_add.comp (Primrec.const 16)
        (Primrec.nat_mul.comp (Primrec.const 96) hk)))
      hy)))
    (Primrec.const NsmbTileKind.solid)
  have hv := Primrec.nat_sub.comp hr (Primrec.const 1)
  have hgad := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (primrec_sysGads.comp (primrec_rpSys.comp hp)) hk)
    (Primrec.const (⟨0, fun _ => 0⟩ : GadgetInst ℕ IncDecNZPZLoc))
  have htgt := primrec_gadPort.comp hgad (primrec_nsmbPortOfIdx.comp hidx)
  have hxover := primrec_nsmbXoverTile.comp
    (Primrec.pair (primrec_evXover.comp (Primrec.pair hp (Primrec.pair hc hr)))
      (Primrec.pair hlx hly))
  have hportOpen := primrec_mkEventBlock.comp
    (primrec_evPortOW.comp (Primrec.pair hp (Primrec.pair hk hidx))) (Primrec.const false)
  have htapPort := Primrec.ite (Primrec.eq.comp hly (Primrec.const 8))
    (Primrec.const NsmbTileKind.air)
    (Primrec.ite ((Primrec.eq.comp hlx (Primrec.const 8)).and
      (Primrec.nat_le.comp hly (Primrec.const 7)))
      (Primrec.ite (Primrec.eq.comp hly (Primrec.const 6)) hportOpen
        (Primrec.const NsmbTileKind.air))
      (Primrec.const NsmbTileKind.solid))
  have hrowAir := Primrec.ite (Primrec.eq.comp hly (Primrec.const 8))
    (Primrec.const NsmbTileKind.air) (Primrec.const NsmbTileKind.solid)
  have hbr1 := Primrec.ite (Primrec.nat_lt.comp hv htgt) hxover
    (Primrec.ite (Primrec.eq.comp hv htgt) htapPort hrowAir)
  have hc2 := (Primrec.nat_le.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6) hK)
    (Primrec.const 1)) hc).and
    (Primrec.nat_le.comp hc (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6) hK) hE))
  have hm := Primrec.nat_sub.comp hc
    (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.const 6) hK))
  have he := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (primrec_sysEdges.comp (primrec_rpSys.comp hp)) hm)
    (Primrec.const (0, 0))
  have hlo := Primrec.nat_min.comp (Primrec.fst.comp he) (Primrec.snd.comp he)
  have hhi := Primrec.nat_max.comp (Primrec.fst.comp he) (Primrec.snd.comp he)
  have htapLo := Primrec.ite (Primrec.eq.comp hly (Primrec.const 8))
    (Primrec.const NsmbTileKind.air)
    (Primrec.ite ((Primrec.eq.comp hlx (Primrec.const 8)).and
      (Primrec.nat_le.comp (Primrec.const 9) hly))
      (Primrec.const NsmbTileKind.air) (Primrec.const NsmbTileKind.solid))
  have htapHi := Primrec.ite (Primrec.eq.comp hly (Primrec.const 8))
    (Primrec.const NsmbTileKind.air)
    (Primrec.ite ((Primrec.eq.comp hlx (Primrec.const 8)).and
      (Primrec.nat_le.comp hly (Primrec.const 7)))
      (Primrec.const NsmbTileKind.air) (Primrec.const NsmbTileKind.solid))
  have hbr2 := Primrec.ite (Primrec.nat_lt.comp hlo hhi)
    (Primrec.ite (Primrec.eq.comp hv hlo) htapLo
      (Primrec.ite ((Primrec.nat_lt.comp hlo hv).and (Primrec.nat_lt.comp hv hhi)) hxover
        (Primrec.ite (Primrec.eq.comp hv hhi) htapHi hrowAir)))
    hrowAir
  have hc0br := Primrec.ite ((Primrec.nat_le.comp (Primrec.const 8) hlx).and
    (Primrec.eq.comp hly (Primrec.const 8)))
    (Primrec.const NsmbTileKind.air) (Primrec.const NsmbTileKind.solid)
  have hcCbr := Primrec.ite ((Primrec.nat_le.comp hlx (Primrec.const 8)).and
    (Primrec.eq.comp hly (Primrec.const 8)))
    (Primrec.const NsmbTileKind.air) (Primrec.const NsmbTileKind.solid)
  have hrpos := Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) hc0br
    (Primrec.ite (Primrec.eq.comp hc hC) hcCbr
      (Primrec.ite hc1 hbr1 (Primrec.ite hc2 hbr2 (Primrec.const NsmbTileKind.solid))))
  exact (Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) hr0 hrpos).of_eq fun _ => rfl

private theorem primrec_compileTiles :
    Primrec fun prob : ReachProblem ℕ IncDecNZPZLoc => (compileToNsmb .ds prob).tiles := by
  have hW : Primrec fun prob : ReachProblem ℕ IncDecNZPZLoc => 16 * (nsmbColsMax prob + 1) :=
    Primrec.nat_mul.comp (Primrec.const 16) (Primrec.succ.comp primrec_nsmbColsMax)
  have hH : Primrec fun prob : ReachProblem ℕ IncDecNZPZLoc => 16 * (maxVertexBound prob + 1) :=
    Primrec.nat_mul.comp (Primrec.const 16) (Primrec.succ.comp primrec_maxVertexBound)
  have htile : Primrec fun z : (ReachProblem ℕ IncDecNZPZLoc × ℕ) × ℕ =>
      (z.1.2, z.2, nsmbTileAt z.1.1 z.1.2 z.2) :=
    Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.pair Primrec.snd
      (primrec_nsmbTileAt.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))))
  have hmk : Primrec fun z : (ReachProblem ℕ IncDecNZPZLoc × ℕ) × ℕ =>
      (⟨z.1.2, z.2, nsmbTileAt z.1.1 z.1.2 z.2⟩ : NsmbTile) :=
    (Primrec.of_equiv_symm (e := nsmbTileEquiv)).comp htile
  have htk := primrec_nsmbTileAt.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
    (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hres : Primrec₂ fun (px : ReachProblem ℕ IncDecNZPZLoc × ℕ) (y : ℕ) =>
      match nsmbTileAt px.1 px.2 y with
      | .air => []
      | k => [(⟨px.2, y, k⟩ : NsmbTile)] :=
    (Primrec.ite (Primrec.eq.comp htk (Primrec.const NsmbTileKind.air))
      (Primrec.const ([] : List NsmbTile))
      (Primrec.list_cons.comp hmk (Primrec.const []))).to₂.of_eq fun px y => by
        dsimp; cases nsmbTileAt px.1 px.2 y <;> simp
  exact (Primrec.list_flatMap (Primrec.list_range.comp hW)
    (Primrec.list_flatMap (Primrec.list_range.comp (hH.comp Primrec.fst)) hres).to₂).of_eq
    fun _ => rfl

private theorem primrec_nsmbGadLocCtrls : Primrec nsmbGadLocCtrls := by
  have hx0 := Primrec.nat_add.comp (Primrec.const 16)
    (Primrec.nat_mul.comp (Primrec.const 96) Primrec.id)
  have hmk : Primrec (fun t : (ℕ × ℕ) × (ℕ × Bool × Bool × Bool) =>
      (⟨t.1.1, t.1.2, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩ : NsmbLocCtrl)) :=
    Primrec.of_equiv_symm (e := nsmbLocCtrlEquiv)
  have mk (dx y s : ℕ) (b p d : Bool) : Primrec fun k : ℕ =>
      (⟨16 + 96 * k + dx, y, evGad k s, b, p, d⟩ : NsmbLocCtrl) :=
    hmk.comp (Primrec.pair
      (Primrec.pair (Primrec.nat_add.comp hx0 (Primrec.const dx)) (Primrec.const y))
      (Primrec.pair (primrec_evGad.comp Primrec.id (Primrec.const s))
        (Primrec.const (b, p, d))))
  have c0 := mk 9 4 9 true true false
  have c1 := mk 11 4 9 false true false
  have c2 := mk 12 4 0 true true false
  have c3 := mk 14 4 0 false true false
  have c4 := mk 42 8 10 true true false
  have c5 := mk 44 8 10 false true false
  have c6 := mk 74 12 11 true true false
  have c7 := mk 76 12 11 false true false
  have c8 := mk 77 12 3 true true false
  have c9 := mk 79 12 3 false true false
  have c10 := mk 4 1 2 true false false
  have c11 := mk 7 0 5 true false true
  exact (Primrec.list_cons.comp c0 (Primrec.list_cons.comp c1 (Primrec.list_cons.comp c2
    (Primrec.list_cons.comp c3 (Primrec.list_cons.comp c4 (Primrec.list_cons.comp c5
    (Primrec.list_cons.comp c6 (Primrec.list_cons.comp c7 (Primrec.list_cons.comp c8
    (Primrec.list_cons.comp c9 (Primrec.list_cons.comp c10
    (Primrec.list_cons.comp c11 (Primrec.const []))))))))))))).of_eq fun _ => rfl

private theorem primrec_nsmbOneWayCtrls :
    Primrec fun t : (ℕ × ℕ × ℕ) × (ℕ × Bool) =>
      nsmbOneWayCtrls t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2 := by
  have hmk : Primrec (fun p : (ℕ × ℕ) × (ℕ × Bool × Bool × Bool) =>
      (⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩ : NsmbLocCtrl)) :=
    Primrec.of_equiv_symm (e := nsmbLocCtrlEquiv)
  have hx : Primrec fun t : (ℕ × ℕ × ℕ) × (ℕ × Bool) => t.1.1 := Primrec.fst.comp Primrec.fst
  have hy0 : Primrec fun t : (ℕ × ℕ × ℕ) × (ℕ × Bool) => t.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hy2 : Primrec fun t : (ℕ × ℕ × ℕ) × (ℕ × Bool) => t.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hev : Primrec fun t : (ℕ × ℕ × ℕ) × (ℕ × Bool) => t.2.1 := Primrec.fst.comp Primrec.snd
  have hgd : Primrec fun t : (ℕ × ℕ × ℕ) × (ℕ × Bool) => t.2.2 := Primrec.snd.comp Primrec.snd
  have mk {f : (ℕ × ℕ × ℕ) × (ℕ × Bool) → ℕ} (hf : Primrec f) (b : Bool) :
      Primrec fun t : (ℕ × ℕ × ℕ) × (ℕ × Bool) =>
        (⟨t.1.1, f t, t.2.1, b, true, false⟩ : NsmbLocCtrl) :=
    hmk.comp (Primrec.pair (Primrec.pair hx hf)
      (Primrec.pair hev (Primrec.const (b, true, false))))
  have m1 := Primrec.list_cons.comp (mk hy2 true)
    (Primrec.list_cons.comp (mk hy0 false) (Primrec.const []))
  have m2 := Primrec.list_cons.comp (mk hy0 true)
    (Primrec.list_cons.comp (mk hy2 false) (Primrec.const []))
  exact (Primrec.ite (Primrec.eq.comp hgd (Primrec.const true)) m1 m2).of_eq fun _ => rfl

private theorem primrec_nsmbXoverCtrls :
    Primrec fun t : ℕ × ℕ × ℕ => nsmbXoverCtrls t.1 t.2.1 t.2.2 := by
  have hx0 : Primrec fun t : ℕ × ℕ × ℕ => 16 * t.1 :=
    Primrec.nat_mul.comp (Primrec.const 16) Primrec.fst
  have hy0 : Primrec fun t : ℕ × ℕ × ℕ => 16 * t.2.1 :=
    Primrec.nat_mul.comp (Primrec.const 16) (Primrec.fst.comp Primrec.snd)
  have hev : Primrec fun t : ℕ × ℕ × ℕ => t.2.2 := Primrec.snd.comp Primrec.snd
  have hmk : Primrec (fun p : (ℕ × ℕ) × (ℕ × Bool × Bool × Bool) =>
      (⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩ : NsmbLocCtrl)) :=
    Primrec.of_equiv_symm (e := nsmbLocCtrlEquiv)
  have mk (dx dy : ℕ) (b : Bool) : Primrec fun t : ℕ × ℕ × ℕ =>
      (⟨16 * t.1 + dx, 16 * t.2.1 + dy, t.2.2, b, true, false⟩ : NsmbLocCtrl) :=
    hmk.comp (Primrec.pair
      (Primrec.pair (Primrec.nat_add.comp hx0 (Primrec.const dx))
        (Primrec.nat_add.comp hy0 (Primrec.const dy)))
      (Primrec.pair hev (Primrec.const (b, true, false))))
  exact (Primrec.list_cons.comp (mk 1 8 false) (Primrec.list_cons.comp (mk 14 8 false)
    (Primrec.list_cons.comp (mk 8 1 true) (Primrec.list_cons.comp (mk 8 14 true)
      (Primrec.const []))))).of_eq fun _ => rfl

private theorem primrec_nsmbCellXoverCtrls :
    Primrec fun z : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ =>
      nsmbCellXoverCtrls z.1 z.2.1 z.2.2 := by
  have hp : Primrec fun z : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => z.1 := Primrec.fst
  have hc : Primrec fun z : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => z.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hr : Primrec fun z : ReachProblem ℕ IncDecNZPZLoc × ℕ × ℕ => z.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hv := Primrec.nat_sub.comp hr (Primrec.const 1)
  have hK' := Primrec.list_length.comp (primrec_sysGads.comp (primrec_rpSys.comp hp))
  have hE' := Primrec.list_length.comp (primrec_sysEdges.comp (primrec_rpSys.comp hp))
  have hxov := primrec_nsmbXoverCtrls.comp (Primrec.pair hc (Primrec.pair hr
    (primrec_evXover.comp (Primrec.pair hp (Primrec.pair hc hr)))))
  have hc1 := (Primrec.nat_le.comp (Primrec.const 1) hc).and
    (Primrec.nat_le.comp hc (Primrec.nat_mul.comp (Primrec.const 6) hK'))
  have hcm1 := Primrec.nat_sub.comp hc (Primrec.const 1)
  have hgad := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (primrec_sysGads.comp (primrec_rpSys.comp hp))
      (Primrec.nat_div.comp hcm1 (Primrec.const 6)))
    (Primrec.const (⟨0, fun _ => 0⟩ : GadgetInst ℕ IncDecNZPZLoc))
  have htgt := primrec_gadPort.comp hgad
    (primrec_nsmbPortOfIdx.comp (Primrec.nat_mod.comp hcm1 (Primrec.const 6)))
  have hc2 := (Primrec.nat_le.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6) hK') (Primrec.const 1)) hc).and
    (Primrec.nat_le.comp hc (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6) hK') hE'))
  have hm := Primrec.nat_sub.comp hc
    (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.const 6) hK'))
  have he := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (primrec_sysEdges.comp (primrec_rpSys.comp hp)) hm)
    (Primrec.const (0, 0))
  have hlo := Primrec.nat_min.comp (Primrec.fst.comp he) (Primrec.snd.comp he)
  have hhi := Primrec.nat_max.comp (Primrec.fst.comp he) (Primrec.snd.comp he)
  have br1 := Primrec.ite (Primrec.nat_lt.comp hv htgt) hxov (Primrec.const ([] : List NsmbLocCtrl))
  have br2 := Primrec.ite ((Primrec.nat_lt.comp hlo hv).and (Primrec.nat_lt.comp hv hhi))
    hxov (Primrec.const ([] : List NsmbLocCtrl))
  exact (Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) (Primrec.const ([] : List NsmbLocCtrl))
    (Primrec.ite hc1 br1 (Primrec.ite hc2 br2
      (Primrec.const ([] : List NsmbLocCtrl))))).of_eq fun _ => rfl

private theorem primrec_compileCtrls :
    Primrec fun prob : ReachProblem ℕ IncDecNZPZLoc => (compileToNsmb .ds prob).locCtrls := by
  have hK := Primrec.list_length.comp (primrec_sysGads.comp primrec_rpSys)
  have hE := Primrec.list_length.comp (primrec_sysEdges.comp primrec_rpSys)
  have hgC : Primrec fun prob : ReachProblem ℕ IncDecNZPZLoc =>
      prob.system.gadgets.length |> List.range |> List.flatMap nsmbGadLocCtrls :=
    (Primrec.list_flatMap (Primrec.list_range.comp hK)
      (primrec_nsmbGadLocCtrls.comp Primrec.snd).to₂).of_eq fun _ => rfl
  have hpC : Primrec fun prob : ReachProblem ℕ IncDecNZPZLoc =>
      (List.range prob.system.gadgets.length).flatMap fun k =>
        (List.range 6).flatMap fun idx =>
          let g := prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩
          let tgt := g.port (nsmbPortOfIdx idx)
          let c := 1 + 6 * k + idx
          nsmbOneWayCtrls (16 * c + 8) (16 * (tgt + 1) + 5) (16 * (tgt + 1) + 7)
            (evPortOW prob k idx) (nsmbIdxIsDown idx) := by
    have hinner : Primrec₂ fun (pk : ReachProblem ℕ IncDecNZPZLoc × ℕ) (idx : ℕ) =>
        let g := pk.1.system.gadgets[pk.2]?.getD ⟨0, fun _ => 0⟩
        let tgt := g.port (nsmbPortOfIdx idx)
        let c := 1 + 6 * pk.2 + idx
        nsmbOneWayCtrls (16 * c + 8) (16 * (tgt + 1) + 5) (16 * (tgt + 1) + 7)
          (evPortOW pk.1 pk.2 idx) (nsmbIdxIsDown idx) := by
      have hp : Primrec fun z : (ReachProblem ℕ IncDecNZPZLoc × ℕ) × ℕ => z.1.1 :=
        Primrec.fst.comp Primrec.fst
      have hk : Primrec fun z : (ReachProblem ℕ IncDecNZPZLoc × ℕ) × ℕ => z.1.2 :=
        Primrec.snd.comp Primrec.fst
      have hidx : Primrec fun z : (ReachProblem ℕ IncDecNZPZLoc × ℕ) × ℕ => z.2 := Primrec.snd
      have hg := Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (primrec_sysGads.comp (primrec_rpSys.comp hp)) hk)
        (Primrec.const (⟨0, fun _ => 0⟩ : GadgetInst ℕ IncDecNZPZLoc))
      have htgt := primrec_gadPort.comp hg (primrec_nsmbPortOfIdx.comp hidx)
      have hc := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1)
        (Primrec.nat_mul.comp (Primrec.const 6) hk)) hidx
      have hx := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 16) hc) (Primrec.const 8)
      have hyb := Primrec.nat_mul.comp (Primrec.const 16) (Primrec.succ.comp htgt)
      have hev := primrec_evPortOW.comp (Primrec.pair hp (Primrec.pair hk hidx))
      exact (primrec_nsmbOneWayCtrls.comp (Primrec.pair
        (Primrec.pair hx (Primrec.pair (Primrec.nat_add.comp hyb (Primrec.const 5))
          (Primrec.nat_add.comp hyb (Primrec.const 7))))
        (Primrec.pair hev (primrec_nsmbIdxIsDown.comp hidx)))).to₂.of_eq fun _ _ => rfl
    exact Primrec.list_flatMap (Primrec.list_range.comp hK)
      (Primrec.list_flatMap (Primrec.const (List.range 6)) hinner).to₂
  have hxC : Primrec fun prob : ReachProblem ℕ IncDecNZPZLoc =>
      (List.range (nsmbColsMax prob + 1)).flatMap fun c =>
        (List.range (maxVertexBound prob + 1)).flatMap fun r => nsmbCellXoverCtrls prob c r := by
    have hinner : Primrec₂ fun (pc : ReachProblem ℕ IncDecNZPZLoc × ℕ) (r : ℕ) =>
        nsmbCellXoverCtrls pc.1 pc.2 r :=
      (primrec_nsmbCellXoverCtrls.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂.of_eq fun _ _ => rfl
    exact Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp primrec_nsmbColsMax))
      (Primrec.list_flatMap
        (Primrec.list_range.comp (Primrec.succ.comp (primrec_maxVertexBound.comp Primrec.fst)))
        hinner).to₂
  exact (Primrec.list_append.comp (Primrec.list_append.comp hgC hpC) hxC).of_eq fun _ => by
    simp [compileToNsmb]

/-- Compilation `compileToNsmb game` is primitive recursive. -/
theorem primrec_compileToNsmb (game : NsmbGame) : Primrec (compileToNsmb game) := by
  have hK := Primrec.list_length.comp (primrec_sysGads.comp primrec_rpSys)
  have hW : Primrec fun prob : ReachProblem ℕ IncDecNZPZLoc => (compileToNsmb game prob).width :=
    Primrec.nat_mul.comp (Primrec.const 16) (Primrec.succ.comp primrec_nsmbColsMax)
  have hH : Primrec fun prob : ReachProblem ℕ IncDecNZPZLoc => (compileToNsmb game prob).height :=
    Primrec.nat_mul.comp (Primrec.const 16) (Primrec.succ.comp primrec_maxVertexBound)
  have heC : Primrec fun prob : ReachProblem ℕ IncDecNZPZLoc =>
      (compileToNsmb game prob).evCtrls := by
    have hgf : Primrec nsmbGadEvCtrls := by
      have hmk : Primrec (fun p : (ℕ × Bool) × (ℕ × Bool) =>
          (⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ : NsmbEvCtrl)) :=
        Primrec.of_equiv_symm (e := nsmbEvCtrlEquiv)
      have mk (s1 : ℕ) (b1 : Bool) (s2 : ℕ) (b2 : Bool) : Primrec fun k : ℕ =>
          (⟨evGad k s1, b1, evGad k s2, b2⟩ : NsmbEvCtrl) :=
        hmk.comp (Primrec.pair
          (Primrec.pair (primrec_evGad.comp Primrec.id (Primrec.const s1)) (Primrec.const b1))
          (Primrec.pair (primrec_evGad.comp Primrec.id (Primrec.const s2)) (Primrec.const b2)))
      exact (Primrec.list_cons.comp (mk 0 true 2 false) (Primrec.list_cons.comp (mk 0 true 1 true)
        (Primrec.list_cons.comp (mk 2 true 1 false) (Primrec.list_cons.comp (mk 3 true 5 false)
        (Primrec.list_cons.comp (mk 3 true 4 true) (Primrec.list_cons.comp (mk 5 true 4 false)
        (Primrec.const []))))))).of_eq fun _ => rfl
    exact (Primrec.list_flatMap (Primrec.list_range.comp hK) (hgf.comp Primrec.snd).to₂).of_eq
      fun _ => rfl
  have hzC : Primrec fun prob : ReachProblem ℕ IncDecNZPZLoc =>
      (compileToNsmb game prob).zones := by
    have hgz : Primrec nsmbGadZones := by
      have hmk : Primrec (fun p : ℕ × List (ℕ × ℕ) => (⟨p.1, p.2⟩ : NsmbZone)) :=
        Primrec.of_equiv_symm (e := nsmbZoneEquiv)
      have hx0 := Primrec.nat_add.comp (Primrec.const 16)
        (Primrec.nat_mul.comp (Primrec.const 96) Primrec.id)
      have pt (dx y : ℕ) := Primrec.pair (Primrec.nat_add.comp hx0 (Primrec.const dx))
        (Primrec.const y)
      have z0 := hmk.comp (Primrec.pair (primrec_evGad.comp Primrec.id (Primrec.const 6))
        (Primrec.list_cons.comp (pt 4 0) (Primrec.const [])))
      have z1 := hmk.comp (Primrec.pair (primrec_evGad.comp Primrec.id (Primrec.const 7))
        (Primrec.list_cons.comp (pt 2 1) (Primrec.list_cons.comp (pt 3 1)
          (Primrec.list_cons.comp (pt 4 1) (Primrec.const [])))))
      have z2 := hmk.comp (Primrec.pair (primrec_evGad.comp Primrec.id (Primrec.const 8))
        (Primrec.list_cons.comp (pt 5 0) (Primrec.list_cons.comp (pt 6 0) (Primrec.const []))))
      exact (Primrec.list_cons.comp z0 (Primrec.list_cons.comp z1
        (Primrec.list_cons.comp z2 (Primrec.const [])))).of_eq fun _ => rfl
    exact (Primrec.list_flatMap (Primrec.list_range.comp hK) (hgz.comp Primrec.snd).to₂).of_eq
      fun _ => rfl
  have hsp : Primrec fun prob : ReachProblem ℕ IncDecNZPZLoc =>
      (compileToNsmb game prob).spawners :=
    (Primrec.list_map (Primrec.list_range.comp hK)
      (Primrec.pair
        (Primrec.nat_add.comp (Primrec.const 17)
          (Primrec.nat_mul.comp (Primrec.const 96) Primrec.snd))
        (Primrec.const 1)).to₂).of_eq fun _ => by
          dsimp [compileToNsmb]; congr 1; funext _; simp only [Prod.mk.injEq, and_true]; omega
  have hig : Primrec fun prob : ReachProblem ℕ IncDecNZPZLoc =>
      (compileToNsmb game prob).initGoombas := by
    have hinner : Primrec₂ fun (prob : ReachProblem ℕ IncDecNZPZLoc) (k : ℕ) =>
        List.replicate (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).init
          (16 + 96 * k + 4, 0) := by
      have hg := Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (primrec_sysGads.comp (primrec_rpSys.comp Primrec.fst))
          Primrec.snd)
        (Primrec.const (⟨0, fun _ => 0⟩ : GadgetInst ℕ IncDecNZPZLoc))
      have hpt : Primrec fun pk : ReachProblem ℕ IncDecNZPZLoc × ℕ => (20 + 96 * pk.2, 0) :=
        Primrec.pair
          (Primrec.nat_add.comp (Primrec.const 20)
            (Primrec.nat_mul.comp (Primrec.const 96) Primrec.snd))
          (Primrec.const 0)
      have hrep := Primrec.list_map (Primrec.list_range.comp (primrec_gadInit.comp hg))
        (hpt.comp Primrec.fst).to₂
      exact hrep.to₂.of_eq fun prob k => by
        simp only [List.map_const', List.length_range]
        congr 1; simp only [Prod.mk.injEq, and_true]; omega
    exact (Primrec.list_flatMap (Primrec.list_range.comp hK) hinner).of_eq fun _ => rfl
  have hstart : Primrec fun prob : ReachProblem ℕ IncDecNZPZLoc =>
      (compileToNsmb game prob).start :=
    Primrec.pair (Primrec.const 8) (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 16)
      (Primrec.succ.comp primrec_rpStart)) (Primrec.const 8))
  have hgoal : Primrec fun prob : ReachProblem ℕ IncDecNZPZLoc =>
      (compileToNsmb game prob).goal :=
    Primrec.pair (Primrec.const 8) (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 16)
      (Primrec.succ.comp primrec_rpGoal)) (Primrec.const 8))
  have htiles : Primrec fun prob : ReachProblem ℕ IncDecNZPZLoc =>
      (compileToNsmb game prob).tiles := primrec_compileTiles.of_eq fun _ => rfl
  have hctrls : Primrec fun prob : ReachProblem ℕ IncDecNZPZLoc =>
      (compileToNsmb game prob).locCtrls := primrec_compileCtrls.of_eq fun _ => rfl
  have hfull := (Primrec.of_equiv_symm (e := nsmbLevelEquiv)).comp
    (Primrec.pair (Primrec.pair (Primrec.const game) (Primrec.pair hW hH))
    (Primrec.pair (Primrec.pair htiles (Primrec.pair hctrls (Primrec.pair heC hzC)))
    (Primrec.pair hsp (Primrec.pair hstart (Primrec.pair hgoal
      (Primrec.pair hig (Primrec.const ([] : List ℕ))))))))
  exact hfull.of_eq fun _ => rfl

end CompilerPrimrec

end Papers.arxiv_2405_10546
