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

public import Papers.arxiv_2405_10546.Gadgets

/-!
# Planar `Inc-DecNZ-PZ` Cell Templates and Translation Lemmas (Theorem 2.4)

This module constructs `40 × 40` planar `Inc-DecNZ-PZ` cell templates:
1. A 2-box directed crossover (`xoverLocalBoxes`, `xoverLocalWires`) in all 4 planar orientations.
2. A `240 × 40` counter gadget footer block (`gadLocalBox`, `gadLocalWires`) routing all 6
   `IncDecNZPZLoc` ports to 6 disjoint vertical north channels.
3. Left/right loop-cap, horizontal pass-through, and T-junction wire cells.
4. `decide`-verified local planarity properties lifted cleanly via grid translation.
-/

public section

namespace Papers.arxiv_2405_10546

section PlanarCells

/-- Width and height of each grid cell in the planar embedding. -/
@[expose] def cellSize : ℕ := 40

/-- Unfolding equation for `cellSize`. -/
theorem cellSize_eq : cellSize = 40 := rfl

/-- Shift a 2D grid point by `(dx, dy)`. -/
@[expose] def shiftPt (dx dy : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (dx + p.1, dy + p.2)

/-- Unfolding equation for `shiftPt`. -/
theorem shiftPt_eq (dx dy : ℕ) (p : ℕ × ℕ) : shiftPt dx dy p = (dx + p.1, dy + p.2) := rfl

/-- Shift a `PlanarBox` by `(dx, dy)`. -/
@[expose] def shiftBox (dx dy : ℕ) (b : PlanarBox) : PlanarBox :=
  ⟨dx + b.x, dy + b.y, b.init⟩

/-- Unfolding equation for `shiftBox`. -/
theorem shiftBox_eq (dx dy : ℕ) (b : PlanarBox) :
    shiftBox dx dy b = ⟨dx + b.x, dy + b.y, b.init⟩ := rfl

/-- Shift a polyline wire by `(dx, dy)`. -/
@[expose] def shiftWire (dx dy : ℕ) (w : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  w.map (shiftPt dx dy)

/-- Unfolding equation for `shiftWire`. -/
theorem shiftWire_eq (dx dy : ℕ) (w : List (ℕ × ℕ)) :
    shiftWire dx dy w = w.map (shiftPt dx dy) := rfl

/-- Generate intermediate orthogonally adjacent grid steps strictly after `p` up to `q`. -/
@[expose] def gridSegTail (p q : ℕ × ℕ) : List (ℕ × ℕ) :=
  if p.1 = q.1 then
    if p.2 ≤ q.2 then (List.range (q.2 - p.2)).map fun d => (p.1, p.2 + d + 1)
    else (List.range (p.2 - q.2)).map fun d => (p.1, p.2 - (d + 1))
  else
    if p.1 ≤ q.1 then (List.range (q.1 - p.1)).map fun d => (p.1 + d + 1, p.2)
    else (List.range (p.1 - q.1)).map fun d => (p.1 - (d + 1), p.2)

/-- Auxiliary corner-chain builder for `rectWire`. -/
@[expose] def rectWireAux (cur : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | q :: qs => gridSegTail cur q ++ rectWireAux q qs

/-- Build a full unit-step orthogonal grid polyline through a list of corner points. -/
@[expose] def rectWire : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | p :: ps => p :: rectWireAux p ps

theorem shiftPt_inj {dx dy : ℕ} {p q : ℕ × ℕ}
    (h : shiftPt dx dy p = shiftPt dx dy q) : p = q := by
  rcases p with ⟨x₁, y₁⟩; rcases q with ⟨x₂, y₂⟩
  dsimp [shiftPt] at h
  have h1 : dx + x₁ = dx + x₂ := (Prod.mk.inj h).1
  have h2 : dy + y₁ = dy + y₂ := (Prod.mk.inj h).2
  ext <;> omega

theorem shiftBox_portPt (dx dy : ℕ) (b : PlanarBox) (l : IncDecNZPZLoc) :
    (shiftBox dx dy b).portPt l = shiftPt dx dy (b.portPt l) := by
  cases l <;> simp only [PlanarBox.portPt_eq, shiftBox, shiftPt] <;> ext <;> omega

theorem shiftBox_containsBlocked (dx dy : ℕ) (b : PlanarBox) (p : ℕ × ℕ) :
    (shiftBox dx dy b).containsBlocked (shiftPt dx dy p) = b.containsBlocked p := by
  simp only [PlanarBox.containsBlocked_eq]
  have h1 : decide ((shiftBox dx dy b).x ≤ (shiftPt dx dy p).1 ∧
      (shiftPt dx dy p).1 ≤ (shiftBox dx dy b).x + 5 ∧
      (shiftBox dx dy b).y ≤ (shiftPt dx dy p).2 ∧
      (shiftPt dx dy p).2 ≤ (shiftBox dx dy b).y + 5) =
      decide (b.x ≤ p.1 ∧ p.1 ≤ b.x + 5 ∧ b.y ≤ p.2 ∧ p.2 ≤ b.y + 5) := by
    apply decide_eq_decide.2
    dsimp [shiftBox, shiftPt]; omega
  have eqIff : ∀ l : IncDecNZPZLoc,
      (shiftPt dx dy p = shiftPt dx dy (b.portPt l)) ↔ (p = b.portPt l) :=
    fun _ => ⟨shiftPt_inj, congrArg (shiftPt dx dy)⟩
  have h2 : decide (shiftPt dx dy p = (shiftBox dx dy b).portPt .incIn ∨
      shiftPt dx dy p = (shiftBox dx dy b).portPt .incOut ∨
      shiftPt dx dy p = (shiftBox dx dy b).portPt .pzIn ∨
      shiftPt dx dy p = (shiftBox dx dy b).portPt .pzOut ∨
      shiftPt dx dy p = (shiftBox dx dy b).portPt .decNZIn ∨
      shiftPt dx dy p = (shiftBox dx dy b).portPt .decNZOut) =
      decide (p = b.portPt .incIn ∨ p = b.portPt .incOut ∨ p = b.portPt .pzIn ∨
        p = b.portPt .pzOut ∨ p = b.portPt .decNZIn ∨ p = b.portPt .decNZOut) := by
    apply decide_eq_decide.2
    simp only [shiftBox_portPt, eqIff]
  rw [h1, h2]

theorem shiftBox_disjoint_same (dx dy : ℕ) (b₁ b₂ : PlanarBox) :
    (shiftBox dx dy b₁).disjoint (shiftBox dx dy b₂) = b₁.disjoint b₂ := by
  simp only [PlanarBox.disjoint_eq, shiftBox]
  apply decide_eq_decide.2; omega

theorem shiftPt_gridAdj (dx dy : ℕ) (a b : ℕ × ℕ) :
    gridAdj (shiftPt dx dy a) (shiftPt dx dy b) = gridAdj a b := by
  simp only [gridAdj_eq, shiftPt]
  apply decide_eq_decide.2; omega

theorem shiftWire_wireInterior (dx dy : ℕ) (w : List (ℕ × ℕ)) :
    wireInterior (shiftWire dx dy w) = shiftWire dx dy (wireInterior w) := by
  simp only [wireInterior_eq, shiftWire]
  rw [List.length_map, ← List.map_drop, ← List.map_take]

theorem shiftWire_validWire (dx dy : ℕ) (bs : List PlanarBox) (w : List (ℕ × ℕ)) :
    validWire (bs.map (shiftBox dx dy)) (shiftWire dx dy w) = validWire bs w := by
  simp only [validWire_eq, shiftWire]
  rw [List.length_map]
  have h1 : ((List.range (w.length - 1)).all fun i =>
      match (w.map (shiftPt dx dy))[i]?, (w.map (shiftPt dx dy))[i + 1]? with
      | some a, some b => gridAdj a b
      | _, _ => false) =
      ((List.range (w.length - 1)).all fun i =>
      match w[i]?, w[i + 1]? with
      | some a, some b => gridAdj a b
      | _, _ => false) := by
    congr 1; funext i
    rw [List.getElem?_map, List.getElem?_map]
    cases w[i]? <;> cases w[i + 1]? <;> simp [shiftPt_gridAdj]
  have h2 : ((w.map (shiftPt dx dy)).all fun pt =>
      (bs.map (shiftBox dx dy)).all fun box => !box.containsBlocked pt) =
      (w.all fun pt => bs.all fun box => !box.containsBlocked pt) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Bool.not_eq_true']
    constructor
    · intro h pt hpt box hbox
      rw [← shiftBox_containsBlocked dx dy box pt]
      exact h pt hpt box hbox
    · intro h pt hpt box hbox
      rw [shiftBox_containsBlocked dx dy box pt]
      exact h pt hpt box hbox
  exact congrArg₂ (· && ·) (congrArg₂ (· && ·) rfl h1) h2

private theorem shiftWire_disjoint_aux (dx dy : ℕ) (w₁ w₂ : List (ℕ × ℕ)) :
    (∀ p ∈ wireInterior (shiftWire dx dy w₁),
      (!(shiftWire dx dy w₂).any fun q => decide (p = q)) = true) ↔
    (∀ p ∈ wireInterior w₁, (!(w₂.any fun q => decide (p = q))) = true) := by
  rw [shiftWire_wireInterior]
  simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
  dsimp [shiftWire]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun h p hp q hq heq => h p hp q hq (congrArg (shiftPt dx dy) heq),
    fun h p hp q hq heq => h p hp q hq (shiftPt_inj heq)⟩

theorem shiftWires_allWirePairs (dx dy : ℕ) (ws : List (List (ℕ × ℕ))) :
    allWirePairs (ws.map (shiftWire dx dy)) = allWirePairs ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, allWirePairs_cons, ih]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Bool.and_eq_true, shiftWire_disjoint_aux]

theorem shiftBoxes_allBoxPairs (dx dy : ℕ) (bs : List PlanarBox) :
    allBoxPairs (bs.map (shiftBox dx dy)) = allBoxPairs bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, allBoxPairs_cons, ih]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    constructor
    · intro h b' hb'
      rw [← shiftBox_disjoint_same dx dy b b']
      exact h b' hb'
    · intro h b' hb'
      rw [shiftBox_disjoint_same dx dy b b']
      exact h b' hb'

theorem gadBox_containsBlocked_init (x y i₁ i₂ : ℕ) (p : ℕ × ℕ) :
    (⟨x, y, i₁⟩ : PlanarBox).containsBlocked p =
      (⟨x, y, i₂⟩ : PlanarBox).containsBlocked p := rfl

theorem gadBox_disjoint_init (x₁ y₁ i₁ i₁' : ℕ) (b₂ : PlanarBox) :
    (⟨x₁, y₁, i₁⟩ : PlanarBox).disjoint b₂ = (⟨x₁, y₁, i₁'⟩ : PlanarBox).disjoint b₂ := rfl

/-- Orientation of a 2-box directed planar crossover inside a `40 × 40` cell. -/
inductive XoverOrient : Type
  | we_ns -- 0°: W → E and N → S
  | ns_ew -- 90° CW: N → S and E → W
  | ew_sn -- 180°: E → W and S → N
  | sn_we -- 270° CW: S → N and W → E
  deriving DecidableEq

/-- The two `PlanarBox`es `(X, D₂)` forming the core of a planar directed crossover cell at
local origin `(0, 0)` (strictly inside `[17, 22] × [13, 27]`). -/
@[expose] def xoverLocalBoxes : List PlanarBox :=
  [⟨17, 13, 0⟩, ⟨17, 22, 0⟩]

/-- Unfolding equation for `xoverLocalBoxes`. -/
theorem xoverLocalBoxes_eq : xoverLocalBoxes = [⟨17, 13, 0⟩, ⟨17, 22, 0⟩] := rfl

/-- Internal non-crossing wires of a planar directed crossover cell at local origin `(0, 0)`,
with outer boundary terminals `W = (0, 20)`, `E = (39, 20)`, `S = (20, 0)`, `N = (20, 39)`. -/
@[expose] def xoverLocalWires (o : XoverOrient) : List (List (ℕ × ℕ)) :=
  let vMid : ℕ × ℕ := (19, 20)
  let core : List (List (ℕ × ℕ)) :=
    [ rectWire [(17, 17), (15, 17), (15, 20), vMid],
      rectWire [(19, 22), vMid],
      rectWire [vMid, (24, 20), (24, 17), (22, 17)],
      rectWire [vMid, (19, 18)] ]
  let legs : List (List (ℕ × ℕ)) :=
    match o with
    | .we_ns =>
      [ rectWire [(0, 20), (10, 20), (10, 15), (17, 15)],
        rectWire [(20, 39), (20, 32), (19, 32), (19, 27)],
        rectWire [(22, 15), (29, 15), (29, 20), (39, 20)],
        rectWire [(19, 13), (19, 8), (20, 8), (20, 0)] ]
    | .ns_ew =>
      [ rectWire [(20, 39), (20, 35), (8, 35), (8, 15), (17, 15)],
        rectWire [(39, 20), (31, 20), (31, 31), (19, 31), (19, 27)],
        rectWire [(22, 15), (28, 15), (28, 5), (20, 5), (20, 0)],
        rectWire [(19, 13), (19, 9), (4, 9), (4, 20), (0, 20)] ]
    | .ew_sn =>
      [ rectWire [(39, 20), (33, 20), (33, 8), (10, 8), (10, 15), (17, 15)],
        rectWire [(20, 0), (20, 4), (5, 4), (5, 31), (19, 31), (19, 27)],
        rectWire [(22, 15), (27, 15), (27, 35), (2, 35), (2, 20), (0, 20)],
        rectWire [(19, 13), (19, 11), (30, 11), (30, 37), (20, 37), (20, 39)] ]
    | .sn_we =>
      [ rectWire [(20, 0), (20, 5), (12, 5), (12, 15), (17, 15)],
        rectWire [(0, 20), (8, 20), (8, 31), (19, 31), (19, 27)],
        rectWire [(22, 15), (30, 15), (30, 35), (20, 35), (20, 39)],
        rectWire [(19, 13), (19, 10), (35, 10), (35, 20), (39, 20)] ]
  core ++ legs

/-- Single counter gadget box at local origin of a `240 × 40` footer block. -/
@[expose] def gadLocalBox (init : ℕ) : PlanarBox :=
  ⟨100, 15, init⟩

/-- Unfolding equation for `gadLocalBox`. -/
theorem gadLocalBox_eq (init : ℕ) : gadLocalBox init = ⟨100, 15, init⟩ := rfl

/-- Six non-crossing wires routing the 6 ports of `gadLocalBox` to the North ports
`(40 * i + 20, 39)` (`i = 0..5`) of the 6 allocated columns. -/
@[expose] def gadLocalWires : List (List (ℕ × ℕ)) :=
  [ rectWire [(20, 39), (20, 17), (100, 17)],
    rectWire [(100, 19), (60, 19), (60, 39)],
    rectWire [(100, 39), (100, 30), (102, 30), (102, 20)],
    rectWire [(140, 39), (140, 19), (105, 19)],
    rectWire [(105, 17), (180, 17), (180, 39)],
    rectWire [(102, 15), (102, 10), (220, 10), (220, 39)] ]

/-- Simple `40 × 40` wire cell templates (all 0-box cells). -/
inductive WireCellKind : Type
  | horizWE
  | horizEW
  | topCapLeft
  | botCapLeft
  | topCapRight
  | botCapRight
  | tapTop
  | tapBot
  deriving DecidableEq

/-- Local wires for a simple `40 × 40` cell template. -/
@[expose] def wireCellLocalWires : WireCellKind → List (List (ℕ × ℕ))
  | .horizWE => [rectWire [(0, 20), (39, 20)]]
  | .horizEW => [rectWire [(39, 20), (0, 20)]]
  | .topCapLeft => [rectWire [(20, 0), (20, 20), (39, 20)]]
  | .botCapLeft => [rectWire [(39, 20), (20, 20), (20, 39)]]
  | .topCapRight => [rectWire [(0, 20), (20, 20), (20, 0)]]
  | .botCapRight => [rectWire [(20, 39), (20, 20), (0, 20)]]
  | .tapTop =>
      [rectWire [(0, 20), (20, 20)], rectWire [(20, 20), (39, 20)],
       rectWire [(20, 20), (20, 39)]]
  | .tapBot =>
      [rectWire [(0, 20), (20, 20)], rectWire [(20, 20), (39, 20)],
       rectWire [(20, 20), (20, 0)]]

/-- Boolean bounding-box check for a single `40 × 40` cell wire. -/
@[expose] def wireInRectBool (xMax yMax : ℕ) (w : List (ℕ × ℕ)) : Bool :=
  w.all (fun p => decide (p.1 ≤ xMax ∧ p.2 ≤ yMax)) &&
    (wireInterior w).all (fun p => decide (1 ≤ p.1 ∧ p.1 < xMax ∧ 1 ≤ p.2 ∧ p.2 ≤ 38))

/-- Unfolding equation for `wireInRectBool`. -/
theorem wireInRectBool_eq (xMax yMax : ℕ) (w : List (ℕ × ℕ)) :
    wireInRectBool xMax yMax w =
      (w.all (fun p => decide (p.1 ≤ xMax ∧ p.2 ≤ yMax)) &&
        (wireInterior w).all
          (fun p => decide (1 ≤ p.1 ∧ p.1 < xMax ∧ 1 ≤ p.2 ∧ p.2 ≤ 38))) := rfl

theorem xoverLocal_boxes_disjoint : allBoxPairs xoverLocalBoxes = true := by decide +kernel

theorem xoverLocal_valid (o : XoverOrient) :
    ((xoverLocalWires o).all (validWire xoverLocalBoxes) &&
      allWirePairs (xoverLocalWires o)) = true := by
  cases o <;> decide +kernel

theorem gadLocal_valid :
    (gadLocalWires.all (validWire [gadLocalBox 0]) && allWirePairs gadLocalWires) = true := by
  decide +kernel

theorem wireCell_valid (k : WireCellKind) :
    ((wireCellLocalWires k).all (validWire []) && allWirePairs (wireCellLocalWires k)) = true := by
  cases k <;> decide +kernel

theorem xoverLocal_boxes_bounds :
    ∀ b ∈ xoverLocalBoxes, 17 ≤ b.x ∧ b.x + 5 ≤ 22 ∧ 13 ≤ b.y ∧ b.y + 5 ≤ 27 := by
  decide +kernel

theorem xoverLocal_wires_bounds (o : XoverOrient) :
    (xoverLocalWires o).all (wireInRectBool 39 39) = true := by
  cases o <;> decide +kernel

theorem gadLocal_box_bounds (init : ℕ) :
    let b := gadLocalBox init
    100 ≤ b.x ∧ b.x + 5 ≤ 105 ∧ 15 ≤ b.y ∧ b.y + 5 ≤ 20 := by
  dsimp [gadLocalBox]; omega

theorem gadLocal_wires_bounds :
    gadLocalWires.all (wireInRectBool 239 39) = true := by
  decide +kernel

theorem wireCell_wires_bounds (k : WireCellKind) :
    (wireCellLocalWires k).all (wireInRectBool 39 39) = true := by
  cases k <;> decide +kernel

end PlanarCells

end Papers.arxiv_2405_10546
