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

public import Papers.arxiv_2405_10546.PlanarCells

/-!
# Planar Layout Compiler and Planarity Verification (Theorem 2.4)

This module defines `compileToPlanar : ReachProblem ℕ IncDecNZPZLoc → PlanarLayout`, embedding any
`Inc-DecNZ-PZ` reachability instance onto a valid planar `40 × 40`-cell grid layout with
pairwise disjoint `PlanarBox`es and pairwise non-crossing wires, and proves
`compileToPlanar_isValid` (`(compileToPlanar prob).isValid = true`) together with structural
coordinate/endpoint lemmas for completeness and soundness.
-/

public section

namespace Papers.arxiv_2405_10546

section PlanarCompiler

/-- Map index `0..5` to the 6 port locations of an `Inc-DecNZ-PZ` gadget, aligned with
`gadLocalWires`. -/
@[expose] def portOfIdx : ℕ → IncDecNZPZLoc
  | 0 => .incIn
  | 1 => .incOut
  | 2 => .pzIn
  | 3 => .decNZIn
  | 4 => .decNZOut
  | _ => .pzOut

/-- Unfolding equation for `portOfIdx`. -/
theorem portOfIdx_eq (i : ℕ) :
    portOfIdx i =
      match i with
      | 0 => .incIn
      | 1 => .incOut
      | 2 => .pzIn
      | 3 => .decNZIn
      | 4 => .decNZOut
      | _ => .pzOut := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl

/-- Inverse of `portOfIdx`. -/
@[expose] def idxOfPort : IncDecNZPZLoc → ℕ
  | .incIn => 0
  | .incOut => 1
  | .pzIn => 2
  | .decNZIn => 3
  | .decNZOut => 4
  | .pzOut => 5

/-- Unfolding equation for `idxOfPort`. -/
theorem idxOfPort_eq (l : IncDecNZPZLoc) :
    idxOfPort l =
      match l with
      | .incIn => 0
      | .incOut => 1
      | .pzIn => 2
      | .decNZIn => 3
      | .decNZOut => 4
      | .pzOut => 5 := by
  cases l <;> rfl

theorem portOfIdx_idxOfPort (l : IncDecNZPZLoc) : portOfIdx (idxOfPort l) = l := by
  cases l <;> rfl

/-- Whether port index `i ∈ 0..5` carries signals downward (`N → S`) from its vertex rail to the
gadget footer row. -/
@[expose] def idxIsDown : ℕ → Bool
  | 0 => true
  | 2 => true
  | 3 => true
  | _ => false

/-- Maximum vertex index referenced by a gadget's 6 ports. -/
@[expose] def gadgetMaxPort (g : GadgetInst ℕ IncDecNZPZLoc) : ℕ :=
  max (g.port .incIn) (max (g.port .incOut) (max (g.port .pzIn)
    (max (g.port .pzOut) (max (g.port .decNZIn) (g.port .decNZOut)))))

/-- Strict upper bound `V > 0` on all vertex IDs referenced anywhere in `prob`. -/
@[expose] def maxVertexBound (prob : ReachProblem ℕ IncDecNZPZLoc) : ℕ :=
  let gMax := prob.system.gadgets.foldl (fun acc g => max acc (gadgetMaxPort g)) 0
  let eMax := prob.system.edges.foldl (fun acc e => max acc (max e.1 e.2)) 0
  1 + max prob.start (max prob.goal (max gMax eMax))

theorem maxVertexBound_pos (prob : ReachProblem ℕ IncDecNZPZLoc) :
    0 < maxVertexBound prob := by
  dsimp [maxVertexBound]; omega

private theorem foldl_max_le {α : Type*} (f : α → ℕ) (l : List α) (acc : ℕ) :
    acc ≤ l.foldl (fun a x => max a (f x)) acc ∧
    ∀ x ∈ l, f x ≤ l.foldl (fun a y => max a (f y)) acc := by
  induction l generalizing acc with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.mem_cons]
    have h := ih (max acc (f y))
    refine ⟨le_trans (le_max_left _ _) h.1, ?_⟩
    rintro x (rfl | hx)
    · exact le_trans (le_max_right _ _) h.1
    · exact h.2 x hx

theorem lt_maxVertexBound_start (prob : ReachProblem ℕ IncDecNZPZLoc) :
    prob.start < maxVertexBound prob := by
  dsimp [maxVertexBound]; omega

theorem lt_maxVertexBound_goal (prob : ReachProblem ℕ IncDecNZPZLoc) :
    prob.goal < maxVertexBound prob := by
  dsimp [maxVertexBound]; omega

theorem lt_maxVertexBound_port (prob : ReachProblem ℕ IncDecNZPZLoc)
    {g : GadgetInst ℕ IncDecNZPZLoc} (hg : g ∈ prob.system.gadgets) (l : IncDecNZPZLoc) :
    g.port l < maxVertexBound prob := by
  have h1 := (foldl_max_le gadgetMaxPort prob.system.gadgets 0).2 g hg
  have h2 : g.port l ≤ gadgetMaxPort g := by
    cases l <;> dsimp [gadgetMaxPort] <;> omega
  dsimp [maxVertexBound]; omega

theorem lt_maxVertexBound_edge (prob : ReachProblem ℕ IncDecNZPZLoc)
    {u w : ℕ} (he : (u, w) ∈ prob.system.edges) :
    u < maxVertexBound prob ∧ w < maxVertexBound prob := by
  have h1 := (foldl_max_le (fun e : ℕ × ℕ => max e.1 e.2) prob.system.edges 0).2 (u, w) he
  dsimp [maxVertexBound] at *; omega

/-- Total column index `C` (`cols 0 .. C`) in the planar grid. -/
@[expose] def planarColsMax (prob : ReachProblem ℕ IncDecNZPZLoc) : ℕ :=
  1 + 6 * prob.system.gadgets.length + 2 * prob.system.edges.length

/-- Crossover orientation placed at cell `(c, r)` if it is a crossing cell, else `none`. -/
@[expose] def xoverOrientOpt (prob : ReachProblem ℕ IncDecNZPZLoc) (c r : ℕ) :
    Option XoverOrient :=
  let K := prob.system.gadgets.length
  let E := prob.system.edges.length
  if r = 0 then none
  else
    let v := (r - 1) / 2
    let isTop := ((r - 1) % 2 == 1)
    if 1 ≤ c ∧ c ≤ 6 * K then
      let k := (c - 1) / 6
      let pIdx := (c - 1) % 6
      let g := prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩
      let tgt := g.port (portOfIdx pIdx)
      if v < tgt then
        if idxIsDown pIdx then some (if isTop then .we_ns else .ns_ew)
        else some (if isTop then .sn_we else .ew_sn)
      else none
    else if 6 * K + 1 ≤ c ∧ c ≤ 6 * K + 2 * E then
      let idx := c - (1 + 6 * K)
      let m := idx / 2
      let dir := idx % 2
      let e := prob.system.edges[m]?.getD (0, 0)
      let lo := min e.1 e.2
      let hi := max e.1 e.2
      if lo < v ∧ v < hi then
        if dir = 0 then some (if isTop then .we_ns else .ns_ew)
        else some (if isTop then .sn_we else .ew_sn)
      else none
    else none

/-- Simple wire cell template placed at cell `(c, r)` when `xoverOrientOpt` is `none`. -/
@[expose] def wireCellOpt (prob : ReachProblem ℕ IncDecNZPZLoc) (c r : ℕ) :
    Option WireCellKind :=
  let K := prob.system.gadgets.length
  let E := prob.system.edges.length
  let C := 1 + 6 * K + 2 * E
  if r = 0 then none
  else
    let v := (r - 1) / 2
    let isTop := ((r - 1) % 2 == 1)
    if c = 0 then some (if isTop then .topCapLeft else .botCapLeft)
    else if c = C then some (if isTop then .topCapRight else .botCapRight)
    else if 1 ≤ c ∧ c ≤ 6 * K then
      let k := (c - 1) / 6
      let pIdx := (c - 1) % 6
      let g := prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩
      let tgt := g.port (portOfIdx pIdx)
      if v < tgt then none
      else if v = tgt ∧ !isTop then some .tapBot
      else some (if isTop then .horizWE else .horizEW)
    else if 6 * K + 1 ≤ c ∧ c ≤ 6 * K + 2 * E then
      let idx := c - (1 + 6 * K)
      let m := idx / 2
      let e := prob.system.edges[m]?.getD (0, 0)
      let lo := min e.1 e.2
      let hi := max e.1 e.2
      if lo < hi then
        if v = lo ∧ isTop then some .tapTop
        else if v = hi ∧ !isTop then some .tapBot
        else if lo < v ∧ v < hi then none
        else some (if isTop then .horizWE else .horizEW)
      else some (if isTop then .horizWE else .horizEW)
    else none

/-- Whether a 2-point vertical bridge wire connects `(40*c + 20, 40*r + 39)` and
`(40*c + 20, 40*(r + 1))`. -/
@[expose] def hasVertBridge (prob : ReachProblem ℕ IncDecNZPZLoc) (c r : ℕ) : Bool :=
  let K := prob.system.gadgets.length
  let E := prob.system.edges.length
  let C := 1 + 6 * K + 2 * E
  if c = 0 ∨ c = C then decide (r % 2 = 1)
  else if 1 ≤ c ∧ c ≤ 6 * K then
    let k := (c - 1) / 6
    let pIdx := (c - 1) % 6
    let g := prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩
    let tgt := g.port (portOfIdx pIdx)
    decide (r ≤ 2 * tgt)
  else if 6 * K + 1 ≤ c ∧ c ≤ 6 * K + 2 * E then
    let idx := c - (1 + 6 * K)
    let m := idx / 2
    let e := prob.system.edges[m]?.getD (0, 0)
    let lo := min e.1 e.2
    let hi := max e.1 e.2
    decide (lo < hi ∧ 2 * lo + 2 ≤ r ∧ r ≤ 2 * hi)
  else false

/-- Shifted crossover boxes for cell `(c, r)` (empty unless `xoverOrientOpt` is `some`). -/
@[expose] def xoverBoxesAt (prob : ReachProblem ℕ IncDecNZPZLoc) (c r : ℕ) : List PlanarBox :=
  match xoverOrientOpt prob c r with
  | some _ => xoverLocalBoxes.map (shiftBox (cellSize * c) (cellSize * r))
  | none => []

/-- Shifted internal wires for non-footer cell `(c, r)`. -/
@[expose] def cellWiresAt (prob : ReachProblem ℕ IncDecNZPZLoc) (c r : ℕ) :
    List (List (ℕ × ℕ)) :=
  match xoverOrientOpt prob c r with
  | some o => (xoverLocalWires o).map (shiftWire (cellSize * c) (cellSize * r))
  | none =>
    match wireCellOpt prob c r with
    | some wk => (wireCellLocalWires wk).map (shiftWire (cellSize * c) (cellSize * r))
    | none => []

/-- Compile any `Inc-DecNZ-PZ` reachability problem into an explicit valid `PlanarLayout`. -/
@[expose] def compileToPlanar (prob : ReachProblem ℕ IncDecNZPZLoc) : PlanarLayout where
  boxes :=
    let K := prob.system.gadgets.length
    let V := maxVertexBound prob
    let C := planarColsMax prob
    let gBoxes := (List.range K).map fun k =>
      shiftBox (cellSize * (1 + 6 * k)) 0
        (gadLocalBox (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).init)
    let xBoxes := ((List.range (C + 1)).flatMap fun c =>
      (List.range (2 * V + 1)).flatMap fun r => xoverBoxesAt prob c r)
    gBoxes ++ xBoxes
  wires :=
    let K := prob.system.gadgets.length
    let V := maxVertexBound prob
    let C := planarColsMax prob
    let gWires := (List.range K).flatMap fun k =>
      gadLocalWires.map (shiftWire (cellSize * (1 + 6 * k)) 0)
    let cWires := (List.range (C + 1)).flatMap fun c =>
      (List.range (2 * V + 1)).flatMap fun r => cellWiresAt prob c r
    let hBridges := (List.range (2 * V + 1)).flatMap fun r =>
      if r = 0 then []
      else (List.range C).map fun c =>
        [(cellSize * c + 39, cellSize * r + 20), (cellSize * (c + 1), cellSize * r + 20)]
    let vBridges := (List.range (C + 1)).flatMap fun c =>
      ((List.range (2 * V)).filter (hasVertBridge prob c)).map fun r =>
        [(cellSize * c + 20, cellSize * r + 39), (cellSize * c + 20, cellSize * (r + 1))]
    gWires ++ cWires ++ hBridges ++ vBridges
  startPt := (20, cellSize * (2 * prob.start + 1) + 39)
  goalPt := (20, cellSize * (2 * prob.goal + 1) + 39)

/-- Unfolding equation for `planarColsMax`. -/
theorem planarColsMax_eq (prob : ReachProblem ℕ IncDecNZPZLoc) :
    planarColsMax prob =
      1 + 6 * prob.system.gadgets.length + 2 * prob.system.edges.length := rfl

/-- Unfolding equation for `xoverOrientOpt`. -/
theorem xoverOrientOpt_eq (prob : ReachProblem ℕ IncDecNZPZLoc) (c r : ℕ) :
    xoverOrientOpt prob c r =
      let K := prob.system.gadgets.length
      let E := prob.system.edges.length
      if r = 0 then none
      else
        let v := (r - 1) / 2
        let isTop := ((r - 1) % 2 == 1)
        if 1 ≤ c ∧ c ≤ 6 * K then
          let k := (c - 1) / 6
          let pIdx := (c - 1) % 6
          let g := prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩
          let tgt := g.port (portOfIdx pIdx)
          if v < tgt then
            if idxIsDown pIdx then some (if isTop then .we_ns else .ns_ew)
            else some (if isTop then .sn_we else .ew_sn)
          else none
        else if 6 * K + 1 ≤ c ∧ c ≤ 6 * K + 2 * E then
          let idx := c - (1 + 6 * K)
          let m := idx / 2
          let dir := idx % 2
          let e := prob.system.edges[m]?.getD (0, 0)
          let lo := min e.1 e.2
          let hi := max e.1 e.2
          if lo < v ∧ v < hi then
            if dir = 0 then some (if isTop then .we_ns else .ns_ew)
            else some (if isTop then .sn_we else .ew_sn)
          else none
        else none := rfl

/-- Unfolding equation for `wireCellOpt`. -/
theorem wireCellOpt_eq (prob : ReachProblem ℕ IncDecNZPZLoc) (c r : ℕ) :
    wireCellOpt prob c r =
      let K := prob.system.gadgets.length
      let E := prob.system.edges.length
      let C := 1 + 6 * K + 2 * E
      if r = 0 then none
      else
        let v := (r - 1) / 2
        let isTop := ((r - 1) % 2 == 1)
        if c = 0 then some (if isTop then .topCapLeft else .botCapLeft)
        else if c = C then some (if isTop then .topCapRight else .botCapRight)
        else if 1 ≤ c ∧ c ≤ 6 * K then
          let k := (c - 1) / 6
          let pIdx := (c - 1) % 6
          let g := prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩
          let tgt := g.port (portOfIdx pIdx)
          if v < tgt then none
          else if v = tgt ∧ !isTop then some .tapBot
          else some (if isTop then .horizWE else .horizEW)
        else if 6 * K + 1 ≤ c ∧ c ≤ 6 * K + 2 * E then
          let idx := c - (1 + 6 * K)
          let m := idx / 2
          let e := prob.system.edges[m]?.getD (0, 0)
          let lo := min e.1 e.2
          let hi := max e.1 e.2
          if lo < hi then
            if v = lo ∧ isTop then some .tapTop
            else if v = hi ∧ !isTop then some .tapBot
            else if lo < v ∧ v < hi then none
            else some (if isTop then .horizWE else .horizEW)
          else some (if isTop then .horizWE else .horizEW)
        else none := rfl

/-- Unfolding equation for `hasVertBridge`. -/
theorem hasVertBridge_eq (prob : ReachProblem ℕ IncDecNZPZLoc) (c r : ℕ) :
    hasVertBridge prob c r =
      let K := prob.system.gadgets.length
      let E := prob.system.edges.length
      let C := 1 + 6 * K + 2 * E
      if c = 0 ∨ c = C then decide (r % 2 = 1)
      else if 1 ≤ c ∧ c ≤ 6 * K then
        let k := (c - 1) / 6
        let pIdx := (c - 1) % 6
        let g := prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩
        let tgt := g.port (portOfIdx pIdx)
        decide (r ≤ 2 * tgt)
      else if 6 * K + 1 ≤ c ∧ c ≤ 6 * K + 2 * E then
        let idx := c - (1 + 6 * K)
        let m := idx / 2
        let e := prob.system.edges[m]?.getD (0, 0)
        let lo := min e.1 e.2
        let hi := max e.1 e.2
        decide (lo < hi ∧ 2 * lo + 2 ≤ r ∧ r ≤ 2 * hi)
      else false := rfl

/-- Unfolding equation for `xoverBoxesAt`. -/
theorem xoverBoxesAt_eq (prob : ReachProblem ℕ IncDecNZPZLoc) (c r : ℕ) :
    xoverBoxesAt prob c r =
      match xoverOrientOpt prob c r with
      | some _ => xoverLocalBoxes.map (shiftBox (cellSize * c) (cellSize * r))
      | none => [] := rfl

/-- Unfolding equation for `cellWiresAt`. -/
theorem cellWiresAt_eq (prob : ReachProblem ℕ IncDecNZPZLoc) (c r : ℕ) :
    cellWiresAt prob c r =
      match xoverOrientOpt prob c r with
      | some o => (xoverLocalWires o).map (shiftWire (cellSize * c) (cellSize * r))
      | none =>
        match wireCellOpt prob c r with
        | some wk => (wireCellLocalWires wk).map (shiftWire (cellSize * c) (cellSize * r))
        | none => [] := rfl

/-- Unfolding equation for `compileToPlanar`. -/
theorem compileToPlanar_eq (prob : ReachProblem ℕ IncDecNZPZLoc) :
    compileToPlanar prob =
      { boxes :=
          let K := prob.system.gadgets.length
          let V := maxVertexBound prob
          let C := planarColsMax prob
          let gBoxes := (List.range K).map fun k =>
            shiftBox (cellSize * (1 + 6 * k)) 0
              (gadLocalBox (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).init)
          let xBoxes := ((List.range (C + 1)).flatMap fun c =>
            (List.range (2 * V + 1)).flatMap fun r => xoverBoxesAt prob c r)
          gBoxes ++ xBoxes
        wires :=
          let K := prob.system.gadgets.length
          let V := maxVertexBound prob
          let C := planarColsMax prob
          let gWires := (List.range K).flatMap fun k =>
            gadLocalWires.map (shiftWire (cellSize * (1 + 6 * k)) 0)
          let cWires := (List.range (C + 1)).flatMap fun c =>
            (List.range (2 * V + 1)).flatMap fun r => cellWiresAt prob c r
          let hBridges := (List.range (2 * V + 1)).flatMap fun r =>
            if r = 0 then []
            else (List.range C).map fun c =>
              [(cellSize * c + 39, cellSize * r + 20), (cellSize * (c + 1), cellSize * r + 20)]
          let vBridges := (List.range (C + 1)).flatMap fun c =>
            ((List.range (2 * V)).filter (hasVertBridge prob c)).map fun r =>
              [(cellSize * c + 20, cellSize * r + 39), (cellSize * c + 20, cellSize * (r + 1))]
          gWires ++ cWires ++ hBridges ++ vBridges
        startPt := (20, cellSize * (2 * prob.start + 1) + 39)
        goalPt := (20, cellSize * (2 * prob.goal + 1) + 39) } := rfl

/-- Logical `(col, row)` `40 × 40` cell owner of any `PlanarBox` emitted by `compileToPlanar`. -/
@[expose] def boxCellOf (b : PlanarBox) : ℕ × ℕ :=
  (b.x / cellSize, b.y / cellSize)

theorem box_in_cell_strict {prob : ReachProblem ℕ IncDecNZPZLoc} (b : PlanarBox)
    (h : b ∈ (compileToPlanar prob).boxes) :
    let (c, r) := boxCellOf b
    cellSize * c + 6 ≤ b.x ∧ b.x + 5 ≤ cellSize * c + 33 ∧
    cellSize * r + 6 ≤ b.y ∧ b.y + 5 ≤ cellSize * r + 33 := by
  dsimp [compileToPlanar] at h
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at h
  rcases h with ⟨k, _, rfl⟩ | ⟨c, _, r, _, hmem⟩
  · simp only [shiftBox_eq, gadLocalBox_eq, boxCellOf, cellSize_eq]
    have hx : (40 * (1 + 6 * k) + 100) / 40 = 1 + 6 * k + 2 := by omega
    rw [hx]; omega
  · dsimp [xoverBoxesAt] at hmem
    cases hxo : xoverOrientOpt prob c r with
    | none => simp [hxo] at hmem
    | some o =>
      simp only [hxo, List.mem_map] at hmem
      obtain ⟨b₀, hb₀, rfl⟩ := hmem
      obtain ⟨hx1, hx2, hy1, hy2⟩ := xoverLocal_boxes_bounds b₀ hb₀
      simp only [shiftBox_eq, boxCellOf, cellSize_eq]
      have hx : (40 * c + b₀.x) / 40 = c := by omega
      have hy : (40 * r + b₀.y) / 40 = r := by omega
      rw [hx, hy]; omega

theorem mem_xoverBoxesAt_iff {prob : ReachProblem ℕ IncDecNZPZLoc} {c r : ℕ} {b : PlanarBox} :
    b ∈ xoverBoxesAt prob c r →
      (∀ p : ℕ × ℕ, b.containsBlocked p = true →
        cellSize * c + 17 ≤ p.1 ∧ p.1 ≤ cellSize * c + 22 ∧
        cellSize * r + 13 ≤ p.2 ∧ p.2 ≤ cellSize * r + 27) := by
  intro hm p hp
  dsimp [xoverBoxesAt] at hm
  cases hxo : xoverOrientOpt prob c r with
  | none => simp [hxo] at hm
  | some o =>
    simp only [hxo, List.mem_map] at hm
    obtain ⟨b₀, hb₀, rfl⟩ := hm
    obtain ⟨hx1, hx2, hy1, hy2⟩ := xoverLocal_boxes_bounds b₀ hb₀
    simp only [PlanarBox.containsBlocked_eq, shiftBox_eq, cellSize_eq] at hp ⊢
    rw [Bool.and_eq_true, decide_eq_true_eq] at hp
    omega

theorem boxes_mem_cell_disjoint {prob : ReachProblem ℕ IncDecNZPZLoc} {b₁ b₂ : PlanarBox}
    (hb₁ : b₁ ∈ (compileToPlanar prob).boxes) (hb₂ : b₂ ∈ (compileToPlanar prob).boxes)
    (hdiff : boxCellOf b₁ ≠ boxCellOf b₂) :
    b₁.disjoint b₂ = true := by
  have h1 := box_in_cell_strict b₁ hb₁
  have h2 := box_in_cell_strict b₂ hb₂
  dsimp at h1 h2
  rcases hcell1 : boxCellOf b₁ with ⟨c₁, r₁⟩
  rcases hcell2 : boxCellOf b₂ with ⟨c₂, r₂⟩
  rw [hcell1] at h1; rw [hcell2] at h2
  simp only [PlanarBox.disjoint_eq, cellSize_eq] at h1 h2 ⊢
  rw [decide_eq_true_eq]
  by_cases hc : c₁ = c₂
  · subst hc
    have hr : r₁ ≠ r₂ := fun h => hdiff (by rw [hcell1, hcell2, h])
    rcases Nat.lt_or_gt_of_ne hr with hlt | hlt <;> omega
  · rcases Nat.lt_or_gt_of_ne hc with hlt | hlt <;> omega

private theorem allBoxPairs_append_cross {xs ys : List PlanarBox}
    (hx : allBoxPairs xs = true) (hy : allBoxPairs ys = true)
    (hcross : ∀ a ∈ xs, ∀ b ∈ ys, a.disjoint b = true) :
    allBoxPairs (xs ++ ys) = true := by
  induction xs with
  | nil => simpa using hy
  | cons a xs ih =>
    simp only [List.cons_append, allBoxPairs_cons, Bool.and_eq_true, List.all_append,
      List.all_eq_true] at hx ⊢
    refine ⟨⟨hx.1, fun b hb => hcross a (by simp) b hb⟩,
      ih hx.2 fun u hu v hv => hcross u (by simp [hu]) v hv⟩

private theorem allBoxPairs_flatten_disjoint {α : Type*} (l : List α) (f : α → List PlanarBox)
    (hf : ∀ x ∈ l, allBoxPairs (f x) = true)
    (hpairs : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ a ∈ f x, ∀ b ∈ f y, a.disjoint b = true)
    (hnd : l.Nodup) : allBoxPairs (l.flatMap f) = true := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons]
    refine allBoxPairs_append_cross (hf x (by simp)) ?_ ?_
    · refine ih (fun y hy => hf y (by simp [hy])) ?_ hnd.2
      intro u hu v hv huv a ha b hb
      exact hpairs u (by simp [hu]) v (by simp [hv]) huv a ha b hb
    · intro a ha b hb
      rw [List.mem_flatMap] at hb
      obtain ⟨y, hy, hby⟩ := hb
      exact hpairs x (by simp) y (by simp [hy]) (fun h => hnd.1 (h ▸ hy)) a ha b hby

private theorem gBoxes_cell (k : ℕ) {init : ℕ} :
    boxCellOf (shiftBox (cellSize * (1 + 6 * k)) 0 (gadLocalBox init)) = (1 + 6 * k + 2, 0) := by
  simp only [boxCellOf, shiftBox_eq, gadLocalBox_eq, cellSize_eq]
  ext <;> simp [Nat.add_comm]; omega

private theorem xoverBoxesAt_cell {prob : ReachProblem ℕ IncDecNZPZLoc} {c r : ℕ} {b : PlanarBox}
    (hb : b ∈ xoverBoxesAt prob c r) : boxCellOf b = (c, r) := by
  dsimp [xoverBoxesAt] at hb
  cases hxo : xoverOrientOpt prob c r with
  | none => simp [hxo] at hb
  | some o =>
    simp only [hxo, List.mem_map] at hb
    obtain ⟨b₀, hb₀, rfl⟩ := hb
    obtain ⟨hx1, hx2, hy1, hy2⟩ := xoverLocal_boxes_bounds b₀ hb₀
    simp only [boxCellOf, shiftBox_eq, cellSize_eq]
    ext <;> simp <;> omega

private theorem allWirePairs_append_cross {xs ys : List (List (ℕ × ℕ))}
    (hx : allWirePairs xs = true) (hy : allWirePairs ys = true)
    (hcross : ∀ w₁ ∈ xs, ∀ w₂ ∈ ys,
      (∀ p ∈ wireInterior w₁, p ∉ w₂) ∧ (∀ p ∈ wireInterior w₂, p ∉ w₁)) :
    allWirePairs (xs ++ ys) = true := by
  induction xs with
  | nil => simpa using hy
  | cons w xs ih =>
    simp only [List.cons_append, allWirePairs_cons, Bool.and_eq_true, List.all_append,
      List.all_eq_true] at hx ⊢
    refine ⟨⟨hx.1, fun w₂ hw₂ => ?_⟩, ih hx.2 fun u hu v hv => hcross u (by simp [hu]) v hv⟩
    obtain ⟨h1, h2⟩ := hcross w (by simp) w₂ hw₂
    simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
    exact ⟨fun p hp q hq heq => h1 p hp (heq ▸ hq), fun p hp q hq heq => h2 p hp (heq ▸ hq)⟩

private theorem allWirePairs_nodup_flatMap {α : Type*} (l : List α) (f : α → List (List (ℕ × ℕ)))
    (hf : ∀ x ∈ l, allWirePairs (f x) = true)
    (hcross : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ w₁ ∈ f x, ∀ w₂ ∈ f y,
      (∀ p ∈ wireInterior w₁, p ∉ w₂) ∧ (∀ p ∈ wireInterior w₂, p ∉ w₁))
    (hnd : l.Nodup) : allWirePairs (l.flatMap f) = true := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons]
    refine allWirePairs_append_cross (hf x (by simp)) ?_ ?_
    · refine ih (fun y hy => hf y (by simp [hy])) ?_ hnd.2
      intro u hu v hv huv w₁ hw₁ w₂ hw₂
      exact hcross u (by simp [hu]) v (by simp [hv]) huv w₁ hw₁ w₂ hw₂
    · intro w₁ hw₁ w₂ hw₂
      rw [List.mem_flatMap] at hw₂
      obtain ⟨y, hy, hwy⟩ := hw₂
      exact hcross x (by simp) y (by simp [hy]) (fun h => hnd.1 (h ▸ hy)) w₁ hw₁ w₂ hwy

private theorem wireInterior_subset (w : List (ℕ × ℕ)) {p : ℕ × ℕ}
    (hp : p ∈ wireInterior w) : p ∈ w :=
  List.mem_of_mem_drop (List.mem_of_mem_take hp)

private theorem wireInRect_shift {dx dy xMax yMax : ℕ} {w : List (ℕ × ℕ)}
    (h : wireInRectBool xMax yMax w = true) :
    (∀ p ∈ shiftWire dx dy w, dx ≤ p.1 ∧ p.1 ≤ dx + xMax ∧ dy ≤ p.2 ∧ p.2 ≤ dy + yMax) ∧
    (∀ p ∈ wireInterior (shiftWire dx dy w),
      dx + 1 ≤ p.1 ∧ p.1 < dx + xMax ∧ dy + 1 ≤ p.2 ∧ p.2 ≤ dy + 38) := by
  simp only [wireInRectBool_eq] at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  simp only [decide_eq_true_eq] at h
  constructor
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := h.1 q hq
    simp only [shiftPt_eq]; omega
  · intro p hp
    rw [shiftWire_wireInterior] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := h.2 q hq
    simp only [shiftPt_eq]; omega

private theorem bridge_validWire (bs : List PlanarBox) (a b : ℕ × ℕ)
    (hadj : gridAdj a b = true)
    (ha : ∀ box ∈ bs, box.containsBlocked a = false)
    (hb : ∀ box ∈ bs, box.containsBlocked b = false) :
    validWire bs [a, b] = true := by
  rw [validWire_eq]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_sub_cancel,
    List.range_one, List.all_cons, List.all_nil, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.not_eq_true']
  exact ⟨⟨by omega, hadj⟩, ha, hb⟩

private theorem mem_xBoxes_compileToPlanar {prob : ReachProblem ℕ IncDecNZPZLoc}
    {c r : ℕ} (hc : c ∈ List.range (planarColsMax prob + 1))
    (hr : r ∈ List.range (2 * maxVertexBound prob + 1)) {b : PlanarBox}
    (hb : b ∈ xoverBoxesAt prob c r) : b ∈ (compileToPlanar prob).boxes := by
  dsimp [compileToPlanar]; rw [List.mem_append]; right
  exact List.mem_flatMap.2 ⟨c, hc, List.mem_flatMap.2 ⟨r, hr, hb⟩⟩

private theorem mem_gBoxes_compileToPlanar {prob : ReachProblem ℕ IncDecNZPZLoc}
    {k : ℕ} (hk : k ∈ List.range prob.system.gadgets.length) :
    shiftBox (cellSize * (1 + 6 * k)) 0
      (gadLocalBox (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).init) ∈
      (compileToPlanar prob).boxes := by
  dsimp [compileToPlanar]; rw [List.mem_append]; left
  exact List.mem_map.2 ⟨k, hk, rfl⟩

/-- Compiled planar layouts are always valid (`allBoxPairs`, non-crossing `validWire`s, and
unblocked `startPt` / `goalPt`). -/
theorem compileToPlanar_isValid (prob : ReachProblem ℕ IncDecNZPZLoc) :
    (compileToPlanar prob).isValid = true := by
  simp only [PlanarLayout.isValid_eq]
  set L := compileToPlanar prob
  let K := prob.system.gadgets.length
  let V := maxVertexBound prob
  let C := planarColsMax prob
  have hBoxes : allBoxPairs L.boxes = true := by
    dsimp [L, compileToPlanar]
    refine allBoxPairs_append_cross ?_ ?_ ?_
    · suffices ∀ ks : List ℕ, ks.Nodup → allBoxPairs (ks.map fun k =>
          shiftBox (cellSize * (1 + 6 * k)) 0
            (gadLocalBox (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).init)) = true from
        this (List.range K) List.nodup_range
      intro ks hnd
      induction ks with
      | nil => rfl
      | cons k ks ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, allBoxPairs_cons, Bool.and_eq_true, List.all_map,
          List.all_eq_true]
        refine ⟨fun k' hk' => ?_, ih hnd.2⟩
        simp only [Function.comp_apply, PlanarBox.disjoint_eq, shiftBox_eq, gadLocalBox_eq,
          cellSize_eq]
        rw [decide_eq_true_eq]
        have hne : k ≠ k' := fun h => hnd.1 (h ▸ hk')
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt <;> omega
    · refine allBoxPairs_flatten_disjoint (List.range (C + 1)) (fun c =>
          (List.range (2 * V + 1)).flatMap fun r => xoverBoxesAt prob c r) ?_ ?_ List.nodup_range
      · intro c hc
        refine allBoxPairs_flatten_disjoint (List.range (2 * V + 1))
          (fun r => xoverBoxesAt prob c r) ?_ ?_ List.nodup_range
        · intro r _
          dsimp [xoverBoxesAt]
          cases xoverOrientOpt prob c r
          · rfl
          · rw [shiftBoxes_allBoxPairs]; exact xoverLocal_boxes_disjoint
        · intro r₁ hr₁ r₂ hr₂ hr a ha b hb
          exact boxes_mem_cell_disjoint
            (mem_xBoxes_compileToPlanar hc hr₁ ha)
            (mem_xBoxes_compileToPlanar hc hr₂ hb)
            (by rw [xoverBoxesAt_cell ha, xoverBoxesAt_cell hb]; simp [hr])
      · intro c₁ hc₁ c₂ hc₂ hc a ha b hb
        rw [List.mem_flatMap] at ha hb
        obtain ⟨r₁, hr₁, ha'⟩ := ha; obtain ⟨r₂, hr₂, hb'⟩ := hb
        exact boxes_mem_cell_disjoint
          (mem_xBoxes_compileToPlanar hc₁ hr₁ ha')
          (mem_xBoxes_compileToPlanar hc₂ hr₂ hb')
          (by rw [xoverBoxesAt_cell ha', xoverBoxesAt_cell hb']; simp [hc])
    · intro a ha b hb
      rw [List.mem_map] at ha
      obtain ⟨k, hk, rfl⟩ := ha
      rw [List.mem_flatMap] at hb
      obtain ⟨c, hc, hb1⟩ := hb
      rw [List.mem_flatMap] at hb1
      obtain ⟨r, hr, hb2⟩ := hb1
      exact boxes_mem_cell_disjoint
        (mem_gBoxes_compileToPlanar hk)
        (mem_xBoxes_compileToPlanar hc hr hb2)
        (by
          rw [gBoxes_cell, xoverBoxesAt_cell hb2]
          intro heq
          have hr0 : r = 0 := (Prod.mk.inj heq).2.symm
          subst hr0
          dsimp [xoverBoxesAt, xoverOrientOpt] at hb2
          simp at hb2)
  have hPtFree : ∀ pt : ℕ × ℕ,
      (∀ k < K, (shiftBox (cellSize * (1 + 6 * k)) 0
        (gadLocalBox (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).init)).containsBlocked pt =
        false) →
      (∀ c r, xoverOrientOpt prob c r ≠ none →
        (pt.1 < cellSize * c + 17 ∨ cellSize * c + 22 < pt.1 ∨
         pt.2 < cellSize * r + 13 ∨ cellSize * r + 27 < pt.2)) →
      ∀ box ∈ L.boxes, box.containsBlocked pt = false := by
    intro pt hg hx box hbox
    dsimp [L, compileToPlanar] at hbox
    rw [List.mem_append] at hbox
    rcases hbox with hg' | hx'
    · rw [List.mem_map] at hg'
      obtain ⟨k, hk, rfl⟩ := hg'
      rw [List.mem_range] at hk
      exact hg k hk
    · rw [List.mem_flatMap] at hx'
      obtain ⟨c, _, hx1⟩ := hx'
      rw [List.mem_flatMap] at hx1
      obtain ⟨r, _, hx2⟩ := hx1
      dsimp [xoverBoxesAt] at hx2
      cases hxo : xoverOrientOpt prob c r with
      | none => simp [hxo] at hx2
      | some o =>
        simp only [hxo, List.mem_map] at hx2
        obtain ⟨b₀, hb₀, rfl⟩ := hx2
        obtain ⟨hx1b, hx2b, hy1b, hy2b⟩ := xoverLocal_boxes_bounds b₀ hb₀
        have hbd := hx c r (by simp [hxo])
        simp only [PlanarBox.containsBlocked_eq, shiftBox_eq, cellSize_eq] at hbd ⊢
        rw [Bool.and_eq_false_iff]; left; rw [decide_eq_false_iff_not]; omega
  have hStartFree : (L.boxes.all fun box => !box.containsBlocked L.startPt) = true := by
    rw [List.all_eq_true]
    intro box hbox
    rw [Bool.not_eq_true']
    refine hPtFree L.startPt ?_ ?_ box hbox
    · intro k _
      simp only [L, PlanarBox.containsBlocked_eq, shiftBox_eq, gadLocalBox_eq, compileToPlanar,
        cellSize_eq]
      rw [Bool.and_eq_false_iff]; left; rw [decide_eq_false_iff_not]; omega
    · intro c r hne
      by_cases hc : c = 0
      · subst hc; dsimp [xoverOrientOpt] at hne; split_ifs at hne <;> exact absurd rfl hne
      · simp only [L, compileToPlanar, cellSize_eq]; left; omega
  have hGoalFree : (L.boxes.all fun box => !box.containsBlocked L.goalPt) = true := by
    rw [List.all_eq_true]
    intro box hbox
    rw [Bool.not_eq_true']
    refine hPtFree L.goalPt ?_ ?_ box hbox
    · intro k _
      simp only [L, PlanarBox.containsBlocked_eq, shiftBox_eq, gadLocalBox_eq, compileToPlanar,
        cellSize_eq]
      rw [Bool.and_eq_false_iff]; left; rw [decide_eq_false_iff_not]; omega
    · intro c r hne
      by_cases hc : c = 0
      · subst hc; dsimp [xoverOrientOpt] at hne; split_ifs at hne <;> exact absurd rfl hne
      · simp only [L, compileToPlanar, cellSize_eq]; left; omega
  -- Helper: bounding a wire inside `[dx, dx+xMax] × [dy, dy+yMax]` excludes all boxes outside
  have hValidWires : (L.wires.all (validWire L.boxes)) = true := by
    rw [List.all_eq_true]
    intro w hw
    dsimp [L, compileToPlanar] at hw
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hw
    have hBoxesDisjCell : ∀ (bsLocal : List PlanarBox) (dx dy xMax yMax : ℕ),
        (∀ b ∈ bsLocal, dx ≤ b.x ∧ b.x + 5 ≤ dx + xMax ∧ dy ≤ b.y ∧ b.y + 5 ≤ dy + yMax) →
        (∀ b ∈ L.boxes, b ∉ bsLocal →
          (∀ p : ℕ × ℕ, dx ≤ p.1 ∧ p.1 ≤ dx + xMax ∧ dy ≤ p.2 ∧ p.2 ≤ dy + yMax →
            b.containsBlocked p = false)) →
        validWire bsLocal w = true →
        (∀ p ∈ w, dx ≤ p.1 ∧ p.1 ≤ dx + xMax ∧ dy ≤ p.2 ∧ p.2 ≤ dy + yMax) →
        validWire L.boxes w = true := by
      intro bsLocal dx dy xMax yMax _ hout hloc hrect
      simp only [validWire_eq] at hloc ⊢
      rw [Bool.and_eq_true, Bool.and_eq_true] at hloc ⊢
      refine ⟨hloc.1, ?_⟩
      rw [List.all_eq_true]; intro pt hpt
      rw [List.all_eq_true]; intro box hbox
      rw [Bool.not_eq_true']
      by_cases hmem : box ∈ bsLocal
      · have h3 := hloc.2
        rw [List.all_eq_true] at h3
        have h4 := h3 pt hpt
        rw [List.all_eq_true] at h4
        simpa [Bool.not_eq_true'] using h4 box hmem
      · exact hout box hbox hmem pt (hrect pt hpt)
    rcases hw with ((⟨k, hk, w₀, hw₀, rfl⟩ | ⟨c, hc, r, hr, hcw⟩) |
        ⟨r, hr, hrb⟩) | ⟨c, hc, r, hr, _, rfl⟩
    · have hv₀ := (Bool.and_eq_true _ _).mp gadLocal_valid
      have hv_w0 : validWire [gadLocalBox 0] w₀ = true :=
        (List.all_eq_true.1 hv₀.1) w₀ hw₀
      have hinit : validWire
          [gadLocalBox (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).init] w₀ = true := by
        simp only [validWire_eq, gadLocalBox_eq] at hv_w0 ⊢
        simpa [gadBox_containsBlocked_init 100 15
          (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).init 0] using hv_w0
      have hsh : validWire [shiftBox (cellSize * (1 + 6 * k)) 0
          (gadLocalBox (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).init)]
          (shiftWire (cellSize * (1 + 6 * k)) 0 w₀) = true := by
        rw [← List.map_singleton, shiftWire_validWire]; exact hinit
      have hbnd₀ : wireInRectBool 239 39 w₀ = true :=
        List.all_eq_true.1 gadLocal_wires_bounds w₀ hw₀
      have hrect := (wireInRect_shift (dx := cellSize * (1 + 6 * k)) (dy := 0) hbnd₀).1
      refine hBoxesDisjCell _ (cellSize * (1 + 6 * k)) 0 239 39 ?_ ?_ hsh hrect
      · intro b hb; simp only [List.mem_singleton] at hb; subst hb
        simp only [shiftBox_eq, gadLocalBox_eq, cellSize_eq]; omega
      · intro b hb hnot p hp
        dsimp [L, compileToPlanar] at hb
        simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hb
        rcases hb with ⟨k', _, rfl⟩ | ⟨c', hc', r', hr', hb'⟩
        · have hne : k' ≠ k := fun heq => hnot (by simp [heq])
          simp only [cellSize_eq] at hp
          simp only [PlanarBox.containsBlocked_eq, shiftBox_eq, gadLocalBox_eq, cellSize_eq]
          rw [Bool.and_eq_false_iff]; left; rw [decide_eq_false_iff_not]
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt <;> omega
        · obtain ⟨_, _, hy1, _⟩ := box_in_cell_strict b
            (mem_xBoxes_compileToPlanar (List.mem_range.2 hc') (List.mem_range.2 hr') hb')
          have hrpos : r' ≠ 0 := by
            intro h0; subst h0
            dsimp [xoverBoxesAt, xoverOrientOpt] at hb'; simp at hb'
          simp only [cellSize_eq] at hp
          simp only [PlanarBox.containsBlocked_eq, cellSize_eq] at hy1 ⊢
          rw [Bool.eq_false_iff]; intro hct
          rw [Bool.and_eq_true, decide_eq_true_eq] at hct
          have : b.y / 40 = r' := by
            have hc'' := xoverBoxesAt_cell hb'
            simp only [boxCellOf, cellSize_eq] at hc''
            exact (Prod.mk.inj hc'').2
          omega
    · dsimp [cellWiresAt] at hcw
      cases hxo : xoverOrientOpt prob c r with
      | some o =>
        simp only [hxo, List.mem_map] at hcw
        obtain ⟨w₀, hw₀, rfl⟩ := hcw
        have hv₀ := (Bool.and_eq_true _ _).mp (xoverLocal_valid o)
        have hsh : validWire (xoverLocalBoxes.map (shiftBox (cellSize * c) (cellSize * r)))
            (shiftWire (cellSize * c) (cellSize * r) w₀) = true := by
          rw [shiftWire_validWire]; exact List.all_eq_true.1 hv₀.1 w₀ hw₀
        have hrect := (wireInRect_shift (dx := cellSize * c) (dy := cellSize * r)
          (List.all_eq_true.1 (xoverLocal_wires_bounds o) w₀ hw₀)).1
        refine hBoxesDisjCell _ (cellSize * c) (cellSize * r) 39 39 ?_ ?_ hsh hrect
        · intro b hb; rw [List.mem_map] at hb; obtain ⟨b₀, hb₀, rfl⟩ := hb
          obtain ⟨hx1, hx2, hy1, hy2⟩ := xoverLocal_boxes_bounds b₀ hb₀
          simp only [shiftBox_eq, cellSize_eq]; omega
        · intro b hb hnot p hp
          have hb_cell := box_in_cell_strict b hb
          dsimp at hb_cell
          by_cases hsame : boxCellOf b = (c, r)
          · exfalso; apply hnot
            dsimp [L, compileToPlanar] at hb
            simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hb
            rcases hb with ⟨k', _, rfl⟩ | ⟨c', _, r', _, hb'⟩
            · rw [gBoxes_cell] at hsame
              have hr0 : r = 0 := (Prod.mk.inj hsame).2.symm
              subst hr0; dsimp [xoverOrientOpt] at hxo; simp at hxo
            · have := xoverBoxesAt_cell hb'
              rw [this] at hsame
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsame
              dsimp [xoverBoxesAt] at hb'
              rw [hxo] at hb'; exact hb'
          · rcases hcb : boxCellOf b with ⟨c', r'⟩
            rw [hcb] at hb_cell hsame
            simp only [cellSize_eq] at hp
            simp only [PlanarBox.containsBlocked_eq, cellSize_eq] at hb_cell ⊢
            rw [Bool.eq_false_iff]; intro hct
            rw [Bool.and_eq_true, decide_eq_true_eq] at hct
            by_cases hc_eq : c' = c
            · subst hc_eq
              have hr_ne : r' ≠ r := fun h => hsame (by simp [h])
              rcases Nat.lt_or_gt_of_ne hr_ne with hlt | hlt <;> omega
            · rcases Nat.lt_or_gt_of_ne hc_eq with hlt | hlt <;> omega
      | none =>
        simp only [hxo] at hcw
        cases hwc : wireCellOpt prob c r with
        | none => simp [hwc] at hcw
        | some wk =>
          simp only [hwc, List.mem_map] at hcw
          obtain ⟨w₀, hw₀, rfl⟩ := hcw
          have hv₀ := (Bool.and_eq_true _ _).mp (wireCell_valid wk)
          have hsh : validWire [] (shiftWire (cellSize * c) (cellSize * r) w₀) = true := by
            have := shiftWire_validWire (cellSize * c) (cellSize * r) [] w₀
            simpa using this.trans (List.all_eq_true.1 hv₀.1 w₀ hw₀)
          have hrect := (wireInRect_shift (dx := cellSize * c) (dy := cellSize * r)
            (List.all_eq_true.1 (wireCell_wires_bounds wk) w₀ hw₀)).1
          refine hBoxesDisjCell [] (cellSize * c) (cellSize * r) 39 39
            (by simp) ?_ hsh hrect
          intro b hb _ p hp
          have hb_cell := box_in_cell_strict b hb
          dsimp at hb_cell
          rcases hcb : boxCellOf b with ⟨c', r'⟩
          rw [hcb] at hb_cell
          have hsame : (c', r') ≠ (c, r) := by
            intro h
            obtain ⟨hcEq, hrEq⟩ := Prod.mk.inj h
            subst hcEq; subst hrEq
            dsimp [L, compileToPlanar] at hb
            simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hb
            rcases hb with ⟨k', _, rfl⟩ | ⟨c₁, _, r₁, _, hb'⟩
            · rw [gBoxes_cell] at hcb
              have hr0 : r' = 0 := (Prod.mk.inj hcb).2.symm
              subst hr0; dsimp [wireCellOpt] at hwc; simp at hwc
            · have heq := xoverBoxesAt_cell hb'
              rw [hcb] at heq
              obtain ⟨hc1, hr1⟩ := Prod.mk.inj heq
              subst hc1; subst hr1
              dsimp [xoverBoxesAt] at hb'; rw [hxo] at hb'; contradiction
          simp only [cellSize_eq] at hp
          simp only [PlanarBox.containsBlocked_eq, cellSize_eq] at hb_cell ⊢
          rw [Bool.eq_false_iff]; intro hct
          rw [Bool.and_eq_true, decide_eq_true_eq] at hct
          by_cases hc_eq : c' = c
          · subst hc_eq
            have hr_ne : r' ≠ r := fun h => hsame (by simp [h])
            rcases Nat.lt_or_gt_of_ne hr_ne with hlt | hlt <;> omega
          · rcases Nat.lt_or_gt_of_ne hc_eq with hlt | hlt <;> omega
    · split_ifs at hrb with hr0
      · simp at hrb
      · obtain ⟨c, _, rfl⟩ := List.mem_map.1 hrb
        refine bridge_validWire L.boxes _ _ (by simp [gridAdj_eq, cellSize_eq]; omega) ?_ ?_
        · intro box hbox
          have hb := box_in_cell_strict box hbox; dsimp at hb
          rcases hcb : boxCellOf box with ⟨c', r'⟩; rw [hcb] at hb
          simp only [PlanarBox.containsBlocked_eq, cellSize_eq] at hb ⊢
          rw [Bool.eq_false_iff]; intro hct
          rw [Bool.and_eq_true, decide_eq_true_eq] at hct
          rcases Nat.lt_trichotomy c c' with hlt | rfl | hlt <;> omega
        · intro box hbox
          have hb := box_in_cell_strict box hbox; dsimp at hb
          rcases hcb : boxCellOf box with ⟨c', r'⟩; rw [hcb] at hb
          simp only [PlanarBox.containsBlocked_eq, cellSize_eq] at hb ⊢
          rw [Bool.eq_false_iff]; intro hct
          rw [Bool.and_eq_true, decide_eq_true_eq] at hct
          rcases Nat.lt_trichotomy c c' with hlt | rfl | hlt <;> omega
    · refine bridge_validWire L.boxes _ _ (by simp [gridAdj_eq, cellSize_eq]; omega) ?_ ?_
      · intro box hbox
        have hb := box_in_cell_strict box hbox; dsimp at hb
        rcases hcb : boxCellOf box with ⟨c', r'⟩; rw [hcb] at hb
        simp only [PlanarBox.containsBlocked_eq, cellSize_eq] at hb ⊢
        rw [Bool.eq_false_iff]; intro hct
        rw [Bool.and_eq_true, decide_eq_true_eq] at hct
        rcases Nat.lt_trichotomy r r' with hlt | rfl | hlt <;> omega
      · intro box hbox
        have hb := box_in_cell_strict box hbox; dsimp at hb
        rcases hcb : boxCellOf box with ⟨c', r'⟩; rw [hcb] at hb
        simp only [PlanarBox.containsBlocked_eq, cellSize_eq] at hb ⊢
        rw [Bool.eq_false_iff]; intro hct
        rw [Bool.and_eq_true, decide_eq_true_eq] at hct
        rcases Nat.lt_trichotomy r r' with hlt | rfl | hlt <;> omega
  have hWiresDisj : allWirePairs L.wires = true := by
    let gWires := (List.range K).flatMap fun k =>
      gadLocalWires.map (shiftWire (cellSize * (1 + 6 * k)) 0)
    let cWires := (List.range (C + 1)).flatMap fun c =>
      (List.range (2 * V + 1)).flatMap fun r => cellWiresAt prob c r
    let hBridges := (List.range (2 * V + 1)).flatMap fun r =>
      if r = 0 then []
      else (List.range C).map fun c =>
        [(cellSize * c + 39, cellSize * r + 20), (cellSize * (c + 1), cellSize * r + 20)]
    let vBridges := (List.range (C + 1)).flatMap fun c =>
      ((List.range (2 * V)).filter (hasVertBridge prob c)).map fun r =>
        [(cellSize * c + 20, cellSize * r + 39), (cellSize * c + 20, cellSize * (r + 1))]
    have hgMem : ∀ {k w}, w ∈ gadLocalWires.map (shiftWire (cellSize * (1 + 6 * k)) 0) →
        ∀ p ∈ w, 40 * (1 + 6 * k) ≤ p.1 ∧ p.1 ≤ 40 * (1 + 6 * k) + 239 ∧ p.2 ≤ 39 := by
      intro k w hw p hp
      rw [List.mem_map] at hw
      obtain ⟨w₀, hw₀, rfl⟩ := hw
      have := (wireInRect_shift (dx := cellSize * (1 + 6 * k)) (dy := 0)
        (List.all_eq_true.1 gadLocal_wires_bounds w₀ hw₀)).1 p hp
      simp only [cellSize_eq] at this; omega
    have hgInt : ∀ {k w}, w ∈ gadLocalWires.map (shiftWire (cellSize * (1 + 6 * k)) 0) →
        ∀ p ∈ wireInterior w, 1 ≤ p.2 ∧ p.2 ≤ 38 := by
      intro k w hw p hp
      rw [List.mem_map] at hw
      obtain ⟨w₀, hw₀, rfl⟩ := hw
      have := (wireInRect_shift (dx := cellSize * (1 + 6 * k)) (dy := 0)
        (List.all_eq_true.1 gadLocal_wires_bounds w₀ hw₀)).2 p hp
      omega
    have hcMem : ∀ {c r w}, w ∈ cellWiresAt prob c r →
        1 ≤ r ∧ (∀ p ∈ w, 40 * c ≤ p.1 ∧ p.1 ≤ 40 * c + 39 ∧
          40 * r ≤ p.2 ∧ p.2 ≤ 40 * r + 39) ∧
        (∀ p ∈ wireInterior w, 40 * c + 1 ≤ p.1 ∧ p.1 < 40 * c + 39 ∧
          40 * r + 1 ≤ p.2 ∧ p.2 ≤ 40 * r + 38) := by
      intro c r w hw
      have hr0 : r ≠ 0 := by
        intro h0; subst h0
        dsimp [cellWiresAt, xoverOrientOpt, wireCellOpt] at hw
        simp at hw
      refine ⟨Nat.pos_of_ne_zero hr0, ?_⟩
      dsimp [cellWiresAt] at hw
      cases hxo : xoverOrientOpt prob c r with
      | some o =>
        simp only [hxo, List.mem_map] at hw
        obtain ⟨w₀, hw₀, rfl⟩ := hw
        have := wireInRect_shift (dx := cellSize * c) (dy := cellSize * r)
          (List.all_eq_true.1 (xoverLocal_wires_bounds o) w₀ hw₀)
        simp only [cellSize_eq] at this; exact this
      | none =>
        simp only [hxo] at hw
        cases hwc : wireCellOpt prob c r with
        | none => simp [hwc] at hw
        | some wk =>
          simp only [hwc, List.mem_map] at hw
          obtain ⟨w₀, hw₀, rfl⟩ := hw
          have := wireInRect_shift (dx := cellSize * c) (dy := cellSize * r)
            (List.all_eq_true.1 (wireCell_wires_bounds wk) w₀ hw₀)
          simp only [cellSize_eq] at this; exact this
    have hgAll : allWirePairs gWires = true := by
      refine allWirePairs_nodup_flatMap (List.range K) _ ?_ ?_ List.nodup_range
      · intro k _
        rw [shiftWires_allWirePairs]
        exact ((Bool.and_eq_true _ _).mp gadLocal_valid).2
      · intro k₁ _ k₂ _ hk w₁ hw₁ w₂ hw₂
        refine ⟨fun p hp h2 => ?_, fun p hp h1 => ?_⟩
        · have := hgMem hw₁ p (wireInterior_subset w₁ hp)
          have := hgMem hw₂ p h2
          rcases Nat.lt_or_gt_of_ne hk with hlt | hlt <;> omega
        · have := hgMem hw₂ p (wireInterior_subset w₂ hp)
          have := hgMem hw₁ p h1
          rcases Nat.lt_or_gt_of_ne hk with hlt | hlt <;> omega
    have hcAll : allWirePairs cWires = true := by
      refine allWirePairs_nodup_flatMap (List.range (C + 1)) _ ?_ ?_ List.nodup_range
      · intro c _
        refine allWirePairs_nodup_flatMap (List.range (2 * V + 1)) _ ?_ ?_ List.nodup_range
        · intro r _
          dsimp [cellWiresAt]
          cases xoverOrientOpt prob c r with
          | some o =>
            rw [shiftWires_allWirePairs]
            exact ((Bool.and_eq_true _ _).mp (xoverLocal_valid o)).2
          | none =>
            cases wireCellOpt prob c r with
            | none => rfl
            | some wk =>
              rw [shiftWires_allWirePairs]
              exact ((Bool.and_eq_true _ _).mp (wireCell_valid wk)).2
        · intro r₁ _ r₂ _ hr w₁ hw₁ w₂ hw₂
          have h1 := (hcMem hw₁).2.1; have h2 := (hcMem hw₂).2.1
          refine ⟨fun p hp hp2 => ?_, fun p hp hp1 => ?_⟩
          · have := h1 p (wireInterior_subset w₁ hp); have := h2 p hp2
            rcases Nat.lt_or_gt_of_ne hr with hlt | hlt <;> omega
          · have := h2 p (wireInterior_subset w₂ hp); have := h1 p hp1
            rcases Nat.lt_or_gt_of_ne hr with hlt | hlt <;> omega
      · intro c₁ _ c₂ _ hc w₁ hw₁ w₂ hw₂
        rw [List.mem_flatMap] at hw₁ hw₂
        obtain ⟨r₁, _, hw₁'⟩ := hw₁; obtain ⟨r₂, _, hw₂'⟩ := hw₂
        have h1 := (hcMem hw₁').2.1; have h2 := (hcMem hw₂').2.1
        refine ⟨fun p hp hp2 => ?_, fun p hp hp1 => ?_⟩
        · have := h1 p (wireInterior_subset w₁ hp); have := h2 p hp2
          rcases Nat.lt_or_gt_of_ne hc with hlt | hlt <;> omega
        · have := h2 p (wireInterior_subset w₂ hp); have := h1 p hp1
          rcases Nat.lt_or_gt_of_ne hc with hlt | hlt <;> omega
    have hgc : allWirePairs (gWires ++ cWires) = true := by
      refine allWirePairs_append_cross hgAll hcAll ?_
      intro w₁ hw₁ w₂ hw₂
      rw [List.mem_flatMap] at hw₁ hw₂
      obtain ⟨k, _, hw₁'⟩ := hw₁
      obtain ⟨c, _, hw₂'⟩ := hw₂
      rw [List.mem_flatMap] at hw₂'
      obtain ⟨r, _, hw₂''⟩ := hw₂'
      have h1 := hgMem hw₁'; have ⟨hr, h2, _⟩ := hcMem hw₂''
      refine ⟨fun p hp hp2 => ?_, fun p hp hp1 => ?_⟩
      · have := h1 p (wireInterior_subset w₁ hp); have := h2 p hp2; omega
      · have := h2 p (wireInterior_subset w₂ hp); have := h1 p hp1; omega
    have allPairs_emptyInt : ∀ ws : List (List (ℕ × ℕ)),
        (∀ w ∈ ws, wireInterior w = []) → allWirePairs ws = true := by
      intro ws hws
      induction ws with
      | nil => rfl
      | cons w ws ih =>
        simp only [allWirePairs_cons, Bool.and_eq_true, List.all_eq_true]
        refine ⟨fun w' hw' => ?_, ih fun u hu => hws u (by simp [hu])⟩
        have h1 := hws w (by simp); have h2 := hws w' (by simp [hw'])
        simp [h1, h2]
    have hhEmpty : ∀ w ∈ hBridges, wireInterior w = [] := by
      intro w hw
      simp only [hBridges, List.mem_flatMap] at hw
      obtain ⟨r, _, h⟩ := hw
      split_ifs at h
      · simp at h
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; rfl
    have hvEmpty : ∀ w ∈ vBridges, wireInterior w = [] := by
      intro w hw
      simp only [vBridges, List.mem_flatMap, List.mem_map] at hw
      obtain ⟨_, _, _, _, rfl⟩ := hw; rfl
    have hgch : allWirePairs ((gWires ++ cWires) ++ hBridges) = true := by
      refine allWirePairs_append_cross hgc (allPairs_emptyInt _ hhEmpty) ?_
      intro w₁ hw₁ w₂ hw₂
      refine ⟨fun p hp hp2 => ?_, fun p hp => by rw [hhEmpty w₂ hw₂] at hp; simp at hp⟩
      simp only [hBridges, List.mem_flatMap] at hw₂
      obtain ⟨r, _, h2'⟩ := hw₂
      split_ifs at h2' with hr0
      · simp at h2'
      · obtain ⟨c, _, rfl⟩ := List.mem_map.1 h2'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp2
        rcases List.mem_append.1 hw₁ with h1 | h1
        · obtain ⟨k, _, hw₁'⟩ := List.mem_flatMap.1 h1
          have := hgMem hw₁' p (wireInterior_subset w₁ hp)
          simp only [cellSize_eq] at hp2; rcases hp2 with rfl | rfl <;> omega
        · obtain ⟨c', _, h1'⟩ := List.mem_flatMap.1 h1
          obtain ⟨r', _, hw₁'⟩ := List.mem_flatMap.1 h1'
          have := (hcMem hw₁').2.2 p hp
          simp only [cellSize_eq] at hp2; rcases hp2 with rfl | rfl <;> omega
    refine allWirePairs_append_cross hgch (allPairs_emptyInt _ hvEmpty) ?_
    intro w₁ hw₁ w₂ hw₂
    refine ⟨fun p hp hp2 => ?_, fun p hp => by rw [hvEmpty w₂ hw₂] at hp; simp at hp⟩
    simp only [List.mem_flatMap, List.mem_map] at hw₂
    obtain ⟨c, _, r, _, rfl⟩ := hw₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp2
    rcases List.mem_append.1 hw₁ with h1 | h1
    · rcases List.mem_append.1 h1 with hg1 | hc1
      · obtain ⟨k, _, hw₁'⟩ := List.mem_flatMap.1 hg1
        have := hgInt hw₁' p hp
        simp only [cellSize_eq] at hp2; rcases hp2 with rfl | rfl <;> omega
      · obtain ⟨c', _, h1'⟩ := List.mem_flatMap.1 hc1
        obtain ⟨r', _, hw₁'⟩ := List.mem_flatMap.1 h1'
        have := (hcMem hw₁').2.2 p hp
        simp only [cellSize_eq] at hp2; rcases hp2 with rfl | rfl <;> omega
    · rw [hhEmpty w₁ h1] at hp; simp at hp
  simp [L, hBoxes, hValidWires, hWiresDisj, hStartFree, hGoalFree]

end PlanarCompiler

end Papers.arxiv_2405_10546
