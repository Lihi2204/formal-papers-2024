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

public import Papers.arxiv_2405_10546.PlanarCompiler

/-! # Completeness of the Planar Layout Compiler (Theorem 2.4)
Proves the forward direction of `compileToPlanar`: any execution in `prob` lifts to
`(compileToPlanar prob).toReachProblem`. -/

public section

namespace Papers.arxiv_2405_10546

section PlanarCompleteness

/-- Endpoint pair `(head, last)` of a wire polyline, matching `PlanarLayout.toReachProblem`. -/
@[expose] def wireEndsOf (w : List (ℕ × ℕ)) : Option ((ℕ × ℕ) × (ℕ × ℕ)) :=
  match w.head?, w[w.length - 1]? with
  | some a, some b => some (a, b)
  | _, _ => none

/-- Outer port coordinates `(in1, in2, out1, out2)` of a crossover cell by orientation. -/
@[expose] def xoverOuterPorts : XoverOrient → (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)
  | .we_ns => ((0, 20), (20, 39), (39, 20), (20, 0))
  | .ns_ew => ((20, 39), (39, 20), (20, 0), (0, 20))
  | .ew_sn => ((39, 20), (20, 0), (0, 20), (20, 39))
  | .sn_we => ((20, 0), (0, 20), (20, 39), (39, 20))

/-- Expected local wire endpoint pairs inside a crossover cell of orientation `o`. -/
@[expose] def xoverExpectedEnds (o : XoverOrient) : List (Option ((ℕ × ℕ) × (ℕ × ℕ))) :=
  let (in1, in2, out1, out2) := xoverOuterPorts o
  [ some ((17, 17), (19, 20)), some ((19, 22), (19, 20)),
    some ((19, 20), (22, 17)), some ((19, 20), (19, 18)),
    some (in1, (17, 15)), some (in2, (19, 27)),
    some ((22, 15), out1), some ((19, 13), out2) ]

/-- Expected local wire endpoint pairs connecting gadget-box ports to outer cell ports. -/
@[expose] def gadExpectedEnds : List (Option ((ℕ × ℕ) × (ℕ × ℕ))) :=
  [ some ((20, 39), (100, 17)), some ((100, 19), (60, 39)),
    some ((100, 39), (102, 20)), some ((140, 39), (105, 19)),
    some ((105, 17), (180, 39)), some ((102, 15), (220, 39)) ]

/-- Expected local wire endpoint pairs for each routing wire-cell kind. -/
@[expose] def wireCellExpectedEnds : WireCellKind → List (Option ((ℕ × ℕ) × (ℕ × ℕ)))
  | .horizWE => [some ((0, 20), (39, 20))]
  | .horizEW => [some ((39, 20), (0, 20))]
  | .topCapLeft => [some ((20, 0), (39, 20))]
  | .botCapLeft => [some ((39, 20), (20, 39))]
  | .topCapRight => [some ((0, 20), (20, 0))]
  | .botCapRight => [some ((20, 39), (0, 20))]
  | .tapTop => [some ((0, 20), (20, 20)), some ((20, 20), (39, 20)), some ((20, 20), (20, 39))]
  | .tapBot => [some ((0, 20), (20, 20)), some ((20, 20), (39, 20)), some ((20, 20), (20, 0))]

theorem xoverLocalWires_ends (o : XoverOrient) :
    (xoverLocalWires o).map wireEndsOf = xoverExpectedEnds o := by
  cases o <;> decide +kernel

theorem gadLocalWires_ends :
    gadLocalWires.map wireEndsOf = gadExpectedEnds := by
  decide +kernel

theorem wireCellLocalWires_ends (wk : WireCellKind) :
    (wireCellLocalWires wk).map wireEndsOf = wireCellExpectedEnds wk := by
  cases wk <;> decide +kernel

theorem wireEndsOf_shift (dx dy : ℕ) (w : List (ℕ × ℕ)) {a b : ℕ × ℕ}
    (h : wireEndsOf w = some (a, b)) :
    wireEndsOf (shiftWire dx dy w) = some (shiftPt dx dy a, shiftPt dx dy b) := by
  simp only [wireEndsOf, shiftWire_eq] at h ⊢
  rw [List.head?_map, List.length_map, List.getElem?_map]
  cases ha : w.head? with
  | none => rw [ha] at h; contradiction
  | some p =>
    cases hb : w[w.length - 1]? with
    | none => rw [ha, hb] at h; contradiction
    | some q =>
      rw [ha, hb] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h ⊢
      exact ⟨congrArg (shiftPt dx dy) h.1, congrArg (shiftPt dx dy) h.2⟩

theorem wireEndsOf_mem_of_map {ws : List (List (ℕ × ℕ))}
    {es : List (Option ((ℕ × ℕ) × (ℕ × ℕ)))} (hm : ws.map wireEndsOf = es)
    {a b : ℕ × ℕ} (hs : some (a, b) ∈ es) :
    ∃ w ∈ ws, wireEndsOf w = some (a, b) := by
  rw [← hm, List.mem_map] at hs
  exact hs

theorem list_set_eq_of_getElem?_eq_some {α : Type*} :
    ∀ (l : List α) (i : ℕ) (a : α), l[i]? = some a → l.set i a = l
  | [], _, _, h => by simp at h
  | x :: xs, 0, a, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; rfl
  | x :: xs, i + 1, a, h => by
    simp only [List.getElem?_cons_succ] at h
    simp [list_set_eq_of_getElem?_eq_some xs i a h]

theorem mem_points_start (L : PlanarLayout) : L.startPt ∈ L.points := by
  simp [PlanarLayout.points_eq]

theorem mem_points_goal (L : PlanarLayout) : L.goalPt ∈ L.points := by
  simp [PlanarLayout.points_eq]

theorem mem_points_port (L : PlanarLayout) {b : PlanarBox} (hb : b ∈ L.boxes)
    (l : IncDecNZPZLoc) : b.portPt l ∈ L.points :=
  List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_append_left _ <|
    List.mem_flatMap.2 ⟨b, hb, by cases l <;> simp⟩

theorem mem_points_wire_ends (L : PlanarLayout) {w : List (ℕ × ℕ)} (hw : w ∈ L.wires)
    {a b : ℕ × ℕ} (hab : wireEndsOf w = some (a, b)) :
    a ∈ L.points ∧ b ∈ L.points := by
  dsimp [wireEndsOf] at hab
  cases ha : w.head? with
  | none => rw [ha] at hab; contradiction
  | some p =>
    cases hb : w[w.length - 1]? with
    | none => rw [ha, hb] at hab; contradiction
    | some q =>
      rw [ha, hb] at hab
      simp only [Option.some.injEq, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩
      have hp : ∀ pt ∈ ([p, q] : List (ℕ × ℕ)), pt ∈ L.points := fun pt hpt =>
        List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_append_right _ <|
          List.mem_flatMap.2 ⟨w, hw, by simpa [ha, hb] using hpt⟩
      exact ⟨hp p (by simp), hp q (by simp)⟩

theorem ptId_inj_mem (L : PlanarLayout) {p q : ℕ × ℕ}
    (hp : p ∈ L.points) (hq : q ∈ L.points) (heq : L.ptId p = L.ptId q) : p = q := by
  simp only [PlanarLayout.ptId_eq] at heq
  have h1 : L.points[L.points.idxOf p]? = some p := by
    have hlt : L.points.idxOf p < L.points.length := List.idxOf_lt_length_iff.2 hp
    rw [List.getElem?_eq_getElem hlt]
    exact congrArg some (List.getElem_idxOf hlt)
  have h2 : L.points[L.points.idxOf q]? = some q := by
    have hlt : L.points.idxOf q < L.points.length := List.idxOf_lt_length_iff.2 hq
    rw [List.getElem?_eq_getElem hlt]
    exact congrArg some (List.getElem_idxOf hlt)
  rw [heq] at h1
  exact Option.some.inj (h1.symm.trans h2)

theorem wire_edge_mem (L : PlanarLayout) {w : List (ℕ × ℕ)} (hw : w ∈ L.wires)
    {a b : ℕ × ℕ} (hab : wireEndsOf w = some (a, b)) :
    (L.ptId a, L.ptId b) ∈ L.toReachProblem.system.edges := by
  dsimp [wireEndsOf] at hab
  cases ha : w.head? with
  | none => rw [ha] at hab; contradiction
  | some p =>
    cases hb : w[w.length - 1]? with
    | none => rw [ha, hb] at hab; contradiction
    | some q =>
      rw [ha, hb] at hab
      simp only [Option.some.injEq, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩
      simp only [PlanarLayout.toReachProblem_eq]
      rw [List.mem_flatMap]
      exact ⟨w, hw, by simp [ha, hb]⟩

theorem wire_step_fwd (L : PlanarLayout) {w : List (ℕ × ℕ)} (hw : w ∈ L.wires)
    {a b : ℕ × ℕ} (hab : wireEndsOf w = some (a, b)) (s : List ℕ) :
    SystemStep incDecNZPZ L.toReachProblem.system ⟨s, L.ptId a⟩ ⟨s, L.ptId b⟩ :=
  SystemStep.wireFwd (wire_edge_mem L hw hab)

theorem wire_step_bwd (L : PlanarLayout) {w : List (ℕ × ℕ)} (hw : w ∈ L.wires)
    {a b : ℕ × ℕ} (hab : wireEndsOf w = some (a, b)) (s : List ℕ) :
    SystemStep incDecNZPZ L.toReachProblem.system ⟨s, L.ptId b⟩ ⟨s, L.ptId a⟩ :=
  SystemStep.wireBwd (wire_edge_mem L hw hab)

theorem box_gadget_step (L : PlanarLayout) {idx : ℕ} {b : PlanarBox}
    (hb : L.boxes[idx]? = some b) {s : List ℕ} {q r : ℕ} (hs : s[idx]? = some q)
    {la lb : IncDecNZPZLoc} (hG : incDecNZPZ q la lb r) :
    SystemStep incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (b.portPt la)⟩ ⟨s.set idx r, L.ptId (b.portPt lb)⟩ := by
  have hg : L.toReachProblem.system.gadgets[idx]? =
      some ⟨b.init, fun loc => L.ptId (b.portPt loc)⟩ := by
    simp only [PlanarLayout.toReachProblem_eq]
    simp [hb]
  exact SystemStep.gadget hg hs hG

theorem mem_xoverWires_compile {prob : ReachProblem ℕ IncDecNZPZLoc} {c r : ℕ}
    (hc : c < planarColsMax prob + 1) (hr : r < 2 * maxVertexBound prob + 1)
    {o : XoverOrient} (hxo : xoverOrientOpt prob c r = some o) {w₀ : List (ℕ × ℕ)}
    (hw₀ : w₀ ∈ xoverLocalWires o) :
    shiftWire (cellSize * c) (cellSize * r) w₀ ∈ (compileToPlanar prob).wires := by
  simp only [compileToPlanar_eq]
  rw [List.mem_append]; left; rw [List.mem_append]; left; rw [List.mem_append]; right
  rw [List.mem_flatMap]
  refine ⟨c, List.mem_range.2 hc, List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, ?_⟩⟩
  simp only [cellWiresAt_eq]; rw [hxo, List.mem_map]; exact ⟨w₀, hw₀, rfl⟩

theorem mem_wireCell_compile {prob : ReachProblem ℕ IncDecNZPZLoc} {c r : ℕ}
    (hc : c < planarColsMax prob + 1) (hr : r < 2 * maxVertexBound prob + 1)
    (hxo : xoverOrientOpt prob c r = none) {wk : WireCellKind}
    (hwc : wireCellOpt prob c r = some wk) {w₀ : List (ℕ × ℕ)}
    (hw₀ : w₀ ∈ wireCellLocalWires wk) :
    shiftWire (cellSize * c) (cellSize * r) w₀ ∈ (compileToPlanar prob).wires := by
  simp only [compileToPlanar_eq]
  rw [List.mem_append]; left; rw [List.mem_append]; left; rw [List.mem_append]; right
  rw [List.mem_flatMap]
  refine ⟨c, List.mem_range.2 hc, List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, ?_⟩⟩
  simp only [cellWiresAt_eq]; rw [hxo, hwc, List.mem_map]; exact ⟨w₀, hw₀, rfl⟩

theorem mem_gadWires_compile {prob : ReachProblem ℕ IncDecNZPZLoc} {k : ℕ}
    (hk : k < prob.system.gadgets.length) {w₀ : List (ℕ × ℕ)} (hw₀ : w₀ ∈ gadLocalWires) :
    shiftWire (cellSize * (1 + 6 * k)) 0 w₀ ∈ (compileToPlanar prob).wires := by
  simp only [compileToPlanar_eq]
  rw [List.mem_append]; left; rw [List.mem_append]; left; rw [List.mem_append]; left
  rw [List.mem_flatMap]
  exact ⟨k, List.mem_range.2 hk, List.mem_map.2 ⟨w₀, hw₀, rfl⟩⟩

theorem mem_hBridge_compile {prob : ReachProblem ℕ IncDecNZPZLoc} {c r : ℕ}
    (hc : c < planarColsMax prob) (hr : r < 2 * maxVertexBound prob + 1) (hr0 : r ≠ 0) :
    [(cellSize * c + 39, cellSize * r + 20), (cellSize * (c + 1), cellSize * r + 20)] ∈
      (compileToPlanar prob).wires := by
  simp only [compileToPlanar_eq]
  rw [List.mem_append]; left; rw [List.mem_append]; right; rw [List.mem_flatMap]
  refine ⟨r, List.mem_range.2 hr, ?_⟩
  simp only [hr0, ↓reduceIte, List.mem_map]
  exact ⟨c, List.mem_range.2 hc, rfl⟩

theorem mem_vBridge_compile {prob : ReachProblem ℕ IncDecNZPZLoc} {c r : ℕ}
    (hc : c < planarColsMax prob + 1) (hr : r < 2 * maxVertexBound prob)
    (hvb : hasVertBridge prob c r = true) :
    [(cellSize * c + 20, cellSize * r + 39), (cellSize * c + 20, cellSize * (r + 1))] ∈
      (compileToPlanar prob).wires := by
  simp only [compileToPlanar_eq]
  rw [List.mem_append]; right; rw [List.mem_flatMap]
  refine ⟨c, List.mem_range.2 hc, List.mem_map.2 ⟨r, ?_, rfl⟩⟩
  simp [List.mem_filter, List.mem_range, hr, hvb]

theorem mem_xoverBox_compile {prob : ReachProblem ℕ IncDecNZPZLoc} {c r : ℕ}
    (hc : c < planarColsMax prob + 1) (hr : r < 2 * maxVertexBound prob + 1)
    {o : XoverOrient} (hxo : xoverOrientOpt prob c r = some o) {b₀ : PlanarBox}
    (hb₀ : b₀ ∈ xoverLocalBoxes) :
    shiftBox (cellSize * c) (cellSize * r) b₀ ∈ (compileToPlanar prob).boxes := by
  simp only [compileToPlanar_eq]
  rw [List.mem_append]; right; rw [List.mem_flatMap]
  refine ⟨c, List.mem_range.2 hc, List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, ?_⟩⟩
  simp only [xoverBoxesAt_eq]; rw [hxo, List.mem_map]; exact ⟨b₀, hb₀, rfl⟩

/-! ### Completeness Proof (`compileToPlanar_complete`) -/

private theorem xover_track_reaches (prob : ReachProblem ℕ IncDecNZPZLoc) {c r : ℕ}
    (hc : c < planarColsMax prob + 1) (hr : r < 2 * maxVertexBound prob + 1)
    {o : XoverOrient} (hxo : xoverOrientOpt prob c r = some o) (s : List ℕ)
    (hx : ∀ b ∈ (compileToPlanar prob).boxes, 40 ≤ b.y →
      s[(compileToPlanar prob).boxes.idxOf b]? = some 0) :
    let L := compileToPlanar prob
    let (in1, in2, out1, out2) := xoverOuterPorts o
    SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (shiftPt (cellSize * c) (cellSize * r) in1)⟩
      ⟨s, L.ptId (shiftPt (cellSize * c) (cellSize * r) out1)⟩ ∧
    SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (shiftPt (cellSize * c) (cellSize * r) in2)⟩
      ⟨s, L.ptId (shiftPt (cellSize * c) (cellSize * r) out2)⟩ := by
  intro L
  dsimp
  rcases hports : xoverOuterPorts o with ⟨in1, in2, out1, out2⟩
  set dx := cellSize * c
  set dy := cellSize * r
  set bX := shiftBox dx dy ⟨17, 13, 0⟩
  set bD := shiftBox dx dy ⟨17, 22, 0⟩
  have hr0 : r ≠ 0 := by
    intro h0; subst h0; simp only [xoverOrientOpt_eq] at hxo; simp at hxo
  have hXmem : bX ∈ L.boxes := mem_xoverBox_compile hc hr hxo (by simp [xoverLocalBoxes_eq])
  have hDmem : bD ∈ L.boxes := mem_xoverBox_compile hc hr hxo (by simp [xoverLocalBoxes_eq])
  have hsX : s[L.boxes.idxOf bX]? = some 0 :=
    hx bX hXmem (by simp only [bX, dy, shiftBox_eq, cellSize_eq]; omega)
  have hsD : s[L.boxes.idxOf bD]? = some 0 :=
    hx bD hDmem (by simp only [bD, dy, shiftBox_eq, cellSize_eq]; omega)
  have hgetX : L.boxes[L.boxes.idxOf bX]? = some bX := by
    have hlt : L.boxes.idxOf bX < L.boxes.length := List.idxOf_lt_length_iff.2 hXmem
    rw [List.getElem?_eq_getElem hlt]; exact congrArg some (List.getElem_idxOf hlt)
  have hgetD : L.boxes[L.boxes.idxOf bD]? = some bD := by
    have hlt : L.boxes.idxOf bD < L.boxes.length := List.idxOf_lt_length_iff.2 hDmem
    rw [List.getElem?_eq_getElem hlt]; exact congrArg some (List.getElem_idxOf hlt)
  have xEdge : ∀ a b : ℕ × ℕ, some (a, b) ∈ xoverExpectedEnds o →
      ∀ s', SystemStep incDecNZPZ L.toReachProblem.system
        ⟨s', L.ptId (shiftPt dx dy a)⟩ ⟨s', L.ptId (shiftPt dx dy b)⟩ := by
    intro a b hab s'
    obtain ⟨w₀, hw₀, hwe⟩ := wireEndsOf_mem_of_map (xoverLocalWires_ends o) hab
    exact wire_step_fwd L (mem_xoverWires_compile hc hr hxo hw₀)
      (wireEndsOf_shift dx dy w₀ hwe) s'
  have h1 : SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (shiftPt dx dy in1)⟩ ⟨s, L.ptId (shiftPt dx dy out1)⟩ := by
    have s1 := xEdge in1 (17, 15) (by dsimp [xoverExpectedEnds]; rw [hports]; simp) s
    have g1 : SystemStep incDecNZPZ L.toReachProblem.system
        ⟨s, L.ptId (shiftPt dx dy (17, 15))⟩
        ⟨s.set (L.boxes.idxOf bX) 1, L.ptId (shiftPt dx dy (17, 17))⟩ := by
      have hp1 : shiftPt dx dy (17, 15) = bX.portPt .incIn := by
        simp [bX, shiftBox_eq, PlanarBox.portPt_eq, shiftPt_eq]
      have hp2 : shiftPt dx dy (17, 17) = bX.portPt .incOut := by
        simp [bX, shiftBox_eq, PlanarBox.portPt_eq, shiftPt_eq]
      rw [hp1, hp2]
      exact box_gadget_step L hgetX hsX (incDecNZPZ.inc 0)
    have s2 := xEdge (17, 17) (19, 20) (by dsimp [xoverExpectedEnds]; simp)
      (s.set (L.boxes.idxOf bX) 1)
    have s3 := xEdge (19, 20) (22, 17) (by dsimp [xoverExpectedEnds]; simp)
      (s.set (L.boxes.idxOf bX) 1)
    have g2 : SystemStep incDecNZPZ L.toReachProblem.system
        ⟨s.set (L.boxes.idxOf bX) 1, L.ptId (shiftPt dx dy (22, 17))⟩
        ⟨(s.set (L.boxes.idxOf bX) 1).set (L.boxes.idxOf bX) 0,
          L.ptId (shiftPt dx dy (22, 15))⟩ := by
      have hp1 : shiftPt dx dy (22, 17) = bX.portPt .decNZIn := by
        simp [bX, shiftBox_eq, PlanarBox.portPt_eq, shiftPt_eq]
      have hp2 : shiftPt dx dy (22, 15) = bX.portPt .decNZOut := by
        simp [bX, shiftBox_eq, PlanarBox.portPt_eq, shiftPt_eq]
      rw [hp1, hp2]
      refine box_gadget_step L hgetX ?_ (incDecNZPZ.decNZ 0)
      rw [List.getElem?_set_self]
      by_contra hge
      have : s[L.boxes.idxOf bX]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
      rw [hsX] at this; contradiction
    have s4 := xEdge (22, 15) out1 (by dsimp [xoverExpectedEnds]; rw [hports]; simp)
      ((s.set (L.boxes.idxOf bX) 1).set (L.boxes.idxOf bX) 0)
    have heqS : (s.set (L.boxes.idxOf bX) 1).set (L.boxes.idxOf bX) 0 = s := by
      rw [List.set_set, list_set_eq_of_getElem?_eq_some s (L.boxes.idxOf bX) 0 hsX]
    rw [heqS] at g2 s4
    exact (Relation.ReflTransGen.single s1).tail g1 |>.tail s2 |>.tail s3 |>.tail g2 |>.tail s4
  have h2 : SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (shiftPt dx dy in2)⟩ ⟨s, L.ptId (shiftPt dx dy out2)⟩ := by
    have s1 := xEdge in2 (19, 27) (by dsimp [xoverExpectedEnds]; rw [hports]; simp) s
    have g1 : SystemStep incDecNZPZ L.toReachProblem.system
        ⟨s, L.ptId (shiftPt dx dy (19, 27))⟩
        ⟨s.set (L.boxes.idxOf bD) 0, L.ptId (shiftPt dx dy (19, 22))⟩ := by
      have hp1 : shiftPt dx dy (19, 27) = bD.portPt .pzIn := by
        simp [bD, shiftBox_eq, PlanarBox.portPt_eq, shiftPt_eq]
      have hp2 : shiftPt dx dy (19, 22) = bD.portPt .pzOut := by
        simp [bD, shiftBox_eq, PlanarBox.portPt_eq, shiftPt_eq]
      rw [hp1, hp2]
      exact box_gadget_step L hgetD hsD incDecNZPZ.pz
    rw [list_set_eq_of_getElem?_eq_some s (L.boxes.idxOf bD) 0 hsD] at g1
    have s2 := xEdge (19, 22) (19, 20) (by dsimp [xoverExpectedEnds]; simp) s
    have s3 := xEdge (19, 20) (19, 18) (by dsimp [xoverExpectedEnds]; simp) s
    have g2 : SystemStep incDecNZPZ L.toReachProblem.system
        ⟨s, L.ptId (shiftPt dx dy (19, 18))⟩
        ⟨s.set (L.boxes.idxOf bX) 0, L.ptId (shiftPt dx dy (19, 13))⟩ := by
      have hp1 : shiftPt dx dy (19, 18) = bX.portPt .pzIn := by
        simp [bX, shiftBox_eq, PlanarBox.portPt_eq, shiftPt_eq]
      have hp2 : shiftPt dx dy (19, 13) = bX.portPt .pzOut := by
        simp [bX, shiftBox_eq, PlanarBox.portPt_eq, shiftPt_eq]
      rw [hp1, hp2]
      exact box_gadget_step L hgetX hsX incDecNZPZ.pz
    rw [list_set_eq_of_getElem?_eq_some s (L.boxes.idxOf bX) 0 hsX] at g2
    have s4 := xEdge (19, 13) out2 (by dsimp [xoverExpectedEnds]; rw [hports]; simp) s
    exact (Relation.ReflTransGen.single s1).tail g1 |>.tail s2 |>.tail s3 |>.tail g2 |>.tail s4
  exact ⟨h1, h2⟩

private theorem xoverOrientOpt_top_of_some {prob : ReachProblem ℕ IncDecNZPZLoc} {c v : ℕ}
    {o : XoverOrient} (hxo : xoverOrientOpt prob c (2 * v + 2) = some o) :
    o = .we_ns ∨ o = .sn_we := by
  have hr0 : 2 * v + 2 ≠ 0 := by omega
  have hsub : 2 * v + 2 - 1 = 2 * v + 1 := by omega
  have hm : ((2 * v + 1) % 2 == 1) = true := beq_iff_eq.2 (by omega)
  simp only [xoverOrientOpt_eq] at hxo
  simp only [hr0, ↓reduceIte, hsub, hm] at hxo
  split_ifs at hxo with hc1 hlt hdn hc2 hbet hev <;> simp_all

private theorem xoverOrientOpt_bot_of_some {prob : ReachProblem ℕ IncDecNZPZLoc} {c v : ℕ}
    {o : XoverOrient} (hxo : xoverOrientOpt prob c (2 * v + 1) = some o) :
    o = .ns_ew ∨ o = .ew_sn := by
  have hr0 : 2 * v + 1 ≠ 0 := by omega
  have hsub : 2 * v + 1 - 1 = 2 * v := by omega
  have hm : (2 * v % 2 == 1) = false :=
    Bool.eq_false_iff.2 fun h => by have := beq_iff_eq.1 h; omega
  simp only [xoverOrientOpt_eq] at hxo
  simp only [hr0, ↓reduceIte, hsub, hm] at hxo
  split_ifs at hxo with hc1 hlt hdn hc2 hbet hev <;> simp_all

private theorem xoverOrientOpt_colC (prob : ReachProblem ℕ IncDecNZPZLoc) (r : ℕ) :
    xoverOrientOpt prob (planarColsMax prob) r = none := by
  simp only [xoverOrientOpt_eq, planarColsMax_eq]
  split_ifs <;> first | omega | rfl

private theorem wireCellOpt_col0_top (prob : ReachProblem ℕ IncDecNZPZLoc) (v : ℕ) :
    wireCellOpt prob 0 (2 * v + 2) = some .topCapLeft := by
  simp only [wireCellOpt_eq]
  have hm : (2 * v + 1) % 2 = 1 := by omega
  simp [hm]

private theorem wireCellOpt_col0_bot (prob : ReachProblem ℕ IncDecNZPZLoc) (v : ℕ) :
    wireCellOpt prob 0 (2 * v + 1) = some .botCapLeft := by
  simp only [wireCellOpt_eq]
  have hm : (2 * v) % 2 = 0 := by omega
  simp [hm]

private theorem wireCellOpt_colC_top (prob : ReachProblem ℕ IncDecNZPZLoc) (v : ℕ) :
    wireCellOpt prob (planarColsMax prob) (2 * v + 2) = some .topCapRight := by
  simp only [wireCellOpt_eq, planarColsMax_eq]
  have hm : (2 * v + 1) % 2 = 1 := by omega
  simp [hm]

private theorem wireCellOpt_colC_bot (prob : ReachProblem ℕ IncDecNZPZLoc) (v : ℕ) :
    wireCellOpt prob (planarColsMax prob) (2 * v + 1) = some .botCapRight := by
  simp only [wireCellOpt_eq, planarColsMax_eq]
  have hm : (2 * v) % 2 = 0 := by omega
  simp [hm]

private theorem wireCellOpt_top_of_none {prob : ReachProblem ℕ IncDecNZPZLoc} {c v : ℕ}
    (hc1 : 1 ≤ c) (hcC : c < planarColsMax prob)
    (hxo : xoverOrientOpt prob c (2 * v + 2) = none) :
    ∃ wk, wireCellOpt prob c (2 * v + 2) = some wk ∧ (wk = .horizWE ∨ wk = .tapTop) := by
  have hr0 : 2 * v + 2 ≠ 0 := by omega
  have hsub : 2 * v + 2 - 1 = 2 * v + 1 := by omega
  have hm : ((2 * v + 1) % 2 == 1) = true := beq_iff_eq.2 (by omega)
  have hv : (2 * v + 1) / 2 = v := by omega
  have hc0 : c ≠ 0 := by omega
  have hcnC : c ≠ 1 + 6 * prob.system.gadgets.length + 2 * prob.system.edges.length := by
    simp only [planarColsMax_eq] at hcC; omega
  simp only [xoverOrientOpt_eq] at hxo
  simp only [wireCellOpt_eq]
  simp only [hr0, ↓reduceIte, hsub, hm, hv] at hxo ⊢
  simp only [hc0, ↓reduceIte, hcnC]
  by_cases h1 : 1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length
  · simp only [h1, and_self, ↓reduceIte] at hxo ⊢
    by_cases hlt : v < (prob.system.gadgets[(c - 1) / 6]?.getD
        ⟨0, fun _ => 0⟩).port (portOfIdx ((c - 1) % 6))
    · simp only [hlt, ↓reduceIte] at hxo; split_ifs at hxo
    · simp only [hlt, ↓reduceIte, Bool.not_true, Bool.false_eq_true, and_false]
      exact ⟨.horizWE, rfl, Or.inl rfl⟩
  · have h2 : 6 * prob.system.gadgets.length + 1 ≤ c ∧
        c ≤ 6 * prob.system.gadgets.length + 2 * prob.system.edges.length := by
      simp only [planarColsMax_eq] at hcC; omega
    simp only [h1, h2, and_self, ↓reduceIte] at hxo ⊢
    set e := prob.system.edges[(c - (1 + 6 * prob.system.gadgets.length)) / 2]?.getD (0, 0)
    by_cases hlo : min e.1 e.2 < max e.1 e.2
    · simp only [hlo, ↓reduceIte]
      by_cases hvlo : v = min e.1 e.2
      · simp only [hvlo, and_self, ↓reduceIte]
        exact ⟨.tapTop, rfl, Or.inr rfl⟩
      · have hne : ¬(v = min e.1 e.2 ∧ True) := fun ⟨h, _⟩ => hvlo h
        simp only [hne, ↓reduceIte, Bool.not_true, Bool.false_eq_true, and_false]
        by_cases hbet : min e.1 e.2 < v ∧ v < max e.1 e.2
        · simp only [hbet, and_self, ↓reduceIte] at hxo; split_ifs at hxo
        · simp only [hbet, ↓reduceIte]
          exact ⟨.horizWE, rfl, Or.inl rfl⟩
    · simp only [hlo, ↓reduceIte]
      exact ⟨.horizWE, rfl, Or.inl rfl⟩

private theorem wireCellOpt_bot_of_none {prob : ReachProblem ℕ IncDecNZPZLoc} {c v : ℕ}
    (hc1 : 1 ≤ c) (hcC : c < planarColsMax prob)
    (hxo : xoverOrientOpt prob c (2 * v + 1) = none) :
    ∃ wk, wireCellOpt prob c (2 * v + 1) = some wk ∧ (wk = .horizEW ∨ wk = .tapBot) := by
  have hr0 : 2 * v + 1 ≠ 0 := by omega
  have hsub : 2 * v + 1 - 1 = 2 * v := by omega
  have hm : (2 * v % 2 == 1) = false :=
    Bool.eq_false_iff.2 fun h => by have := beq_iff_eq.1 h; omega
  have hv : 2 * v / 2 = v := by omega
  have hc0 : c ≠ 0 := by omega
  have hcnC : c ≠ 1 + 6 * prob.system.gadgets.length + 2 * prob.system.edges.length := by
    simp only [planarColsMax_eq] at hcC; omega
  simp only [xoverOrientOpt_eq] at hxo
  simp only [wireCellOpt_eq]
  simp only [hr0, ↓reduceIte, hsub, hm, hv] at hxo ⊢
  simp only [hc0, ↓reduceIte, hcnC]
  by_cases h1 : 1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length
  · simp only [h1, and_self, ↓reduceIte] at hxo ⊢
    by_cases hlt : v < (prob.system.gadgets[(c - 1) / 6]?.getD
        ⟨0, fun _ => 0⟩).port (portOfIdx ((c - 1) % 6))
    · simp only [hlt, ↓reduceIte] at hxo; split_ifs at hxo
    · simp only [hlt, ↓reduceIte, Bool.not_false, Bool.false_eq_true, and_true]
      by_cases heq : v = (prob.system.gadgets[(c - 1) / 6]?.getD
          ⟨0, fun _ => 0⟩).port (portOfIdx ((c - 1) % 6))
      · simp only [heq, ↓reduceIte]
        exact ⟨.tapBot, rfl, Or.inr rfl⟩
      · simp only [heq, ↓reduceIte]
        exact ⟨.horizEW, rfl, Or.inl rfl⟩
  · have h2 : 6 * prob.system.gadgets.length + 1 ≤ c ∧
        c ≤ 6 * prob.system.gadgets.length + 2 * prob.system.edges.length := by
      simp only [planarColsMax_eq] at hcC; omega
    simp only [h1, h2, and_self, ↓reduceIte] at hxo ⊢
    set e := prob.system.edges[(c - (1 + 6 * prob.system.gadgets.length)) / 2]?.getD (0, 0)
    by_cases hlo : min e.1 e.2 < max e.1 e.2
    · simp only [hlo, ↓reduceIte, Bool.false_eq_true, and_false, Bool.not_false, and_true]
      by_cases hvhi : v = max e.1 e.2
      · simp only [hvhi, ↓reduceIte]
        exact ⟨.tapBot, rfl, Or.inr rfl⟩
      · simp only [hvhi, ↓reduceIte]
        by_cases hbet : min e.1 e.2 < v ∧ v < max e.1 e.2
        · simp only [hbet, and_self, ↓reduceIte] at hxo; split_ifs at hxo
        · simp only [hbet, ↓reduceIte]
          exact ⟨.horizEW, rfl, Or.inl rfl⟩
    · simp only [hlo, ↓reduceIte, Bool.false_eq_true]
      exact ⟨.horizEW, rfl, Or.inl rfl⟩

private theorem cell_step_topRail (prob : ReachProblem ℕ IncDecNZPZLoc) {v c : ℕ}
    (hv : v < maxVertexBound prob) (hc1 : 1 ≤ c) (hcC : c < planarColsMax prob) (s : List ℕ)
    (hx : ∀ b ∈ (compileToPlanar prob).boxes, 40 ≤ b.y →
      s[(compileToPlanar prob).boxes.idxOf b]? = some 0) :
    let L := compileToPlanar prob
    SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (cellSize * c, cellSize * (2 * v + 2) + 20)⟩
      ⟨s, L.ptId (cellSize * (c + 1), cellSize * (2 * v + 2) + 20)⟩ := by
  intro L
  have hrB : 2 * v + 2 < 2 * maxVertexBound prob + 1 := by omega
  have hcB : c < planarColsMax prob + 1 := by omega
  have hBr := wire_step_fwd L (mem_hBridge_compile hcC hrB (by omega))
    (a := (cellSize * c + 39, cellSize * (2 * v + 2) + 20))
    (b := (cellSize * (c + 1), cellSize * (2 * v + 2) + 20)) rfl s
  suffices hcell : SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (cellSize * c, cellSize * (2 * v + 2) + 20)⟩
      ⟨s, L.ptId (cellSize * c + 39, cellSize * (2 * v + 2) + 20)⟩ from
    hcell.tail hBr
  cases hxo : xoverOrientOpt prob c (2 * v + 2) with
  | some o =>
    rcases xoverOrientOpt_top_of_some hxo with rfl | rfl
    · simpa [xoverOuterPorts, shiftPt_eq] using (xover_track_reaches prob hcB hrB hxo s hx).1
    · simpa [xoverOuterPorts, shiftPt_eq] using (xover_track_reaches prob hcB hrB hxo s hx).2
  | none =>
    obtain ⟨wk, hwk, hkind⟩ := wireCellOpt_top_of_none hc1 hcC hxo
    have wEdge : ∀ a b : ℕ × ℕ, some (a, b) ∈ wireCellExpectedEnds wk →
        SystemStep incDecNZPZ L.toReachProblem.system
          ⟨s, L.ptId (shiftPt (cellSize * c) (cellSize * (2 * v + 2)) a)⟩
          ⟨s, L.ptId (shiftPt (cellSize * c) (cellSize * (2 * v + 2)) b)⟩ := by
      intro a b hab
      obtain ⟨w₀, hw₀, hwe⟩ := wireEndsOf_mem_of_map (wireCellLocalWires_ends wk) hab
      exact wire_step_fwd L (mem_wireCell_compile hcB hrB hxo hwk hw₀)
        (wireEndsOf_shift (cellSize * c) (cellSize * (2 * v + 2)) w₀ hwe) s
    rcases hkind with rfl | rfl
    · exact Relation.ReflTransGen.single (wEdge (0, 20) (39, 20) (by simp [wireCellExpectedEnds]))
    · exact (Relation.ReflTransGen.single
        (wEdge (0, 20) (20, 20) (by simp [wireCellExpectedEnds]))).tail
        (wEdge (20, 20) (39, 20) (by simp [wireCellExpectedEnds]))

private theorem cell_step_botRail (prob : ReachProblem ℕ IncDecNZPZLoc) {v c : ℕ}
    (hv : v < maxVertexBound prob) (hc1 : 1 ≤ c) (hcC : c < planarColsMax prob) (s : List ℕ)
    (hx : ∀ b ∈ (compileToPlanar prob).boxes, 40 ≤ b.y →
      s[(compileToPlanar prob).boxes.idxOf b]? = some 0) :
    let L := compileToPlanar prob
    SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (cellSize * c + 39, cellSize * (2 * v + 1) + 20)⟩
      ⟨s, L.ptId (cellSize * (c - 1) + 39, cellSize * (2 * v + 1) + 20)⟩ := by
  intro L
  have hrB : 2 * v + 1 < 2 * maxVertexBound prob + 1 := by omega
  have hcB : c < planarColsMax prob + 1 := by omega
  have hcsub : c - 1 < planarColsMax prob := by omega
  have hBr : SystemStep incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (cellSize * c, cellSize * (2 * v + 1) + 20)⟩
      ⟨s, L.ptId (cellSize * (c - 1) + 39, cellSize * (2 * v + 1) + 20)⟩ := by
    have heq : cellSize * ((c - 1) + 1) = cellSize * c := by congr 1; omega
    have hw := wire_step_bwd L (mem_hBridge_compile hcsub hrB (by omega))
      (a := (cellSize * (c - 1) + 39, cellSize * (2 * v + 1) + 20))
      (b := (cellSize * ((c - 1) + 1), cellSize * (2 * v + 1) + 20)) rfl s
    simpa [heq] using hw
  suffices hcell : SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (cellSize * c + 39, cellSize * (2 * v + 1) + 20)⟩
      ⟨s, L.ptId (cellSize * c, cellSize * (2 * v + 1) + 20)⟩ from
    hcell.tail hBr
  cases hxo : xoverOrientOpt prob c (2 * v + 1) with
  | some o =>
    rcases xoverOrientOpt_bot_of_some hxo with rfl | rfl
    · simpa [xoverOuterPorts, shiftPt_eq] using (xover_track_reaches prob hcB hrB hxo s hx).2
    · simpa [xoverOuterPorts, shiftPt_eq] using (xover_track_reaches prob hcB hrB hxo s hx).1
  | none =>
    obtain ⟨wk, hwk, hkind⟩ := wireCellOpt_bot_of_none hc1 hcC hxo
    have wEdge : ∀ a b : ℕ × ℕ, some (a, b) ∈ wireCellExpectedEnds wk →
        SystemStep incDecNZPZ L.toReachProblem.system
          ⟨s, L.ptId (shiftPt (cellSize * c) (cellSize * (2 * v + 1)) a)⟩
          ⟨s, L.ptId (shiftPt (cellSize * c) (cellSize * (2 * v + 1)) b)⟩ := by
      intro a b hab
      obtain ⟨w₀, hw₀, hwe⟩ := wireEndsOf_mem_of_map (wireCellLocalWires_ends wk) hab
      exact wire_step_fwd L (mem_wireCell_compile hcB hrB hxo hwk hw₀)
        (wireEndsOf_shift (cellSize * c) (cellSize * (2 * v + 1)) w₀ hwe) s
    have wEdgeBwd : ∀ a b : ℕ × ℕ, some (a, b) ∈ wireCellExpectedEnds wk →
        SystemStep incDecNZPZ L.toReachProblem.system
          ⟨s, L.ptId (shiftPt (cellSize * c) (cellSize * (2 * v + 1)) b)⟩
          ⟨s, L.ptId (shiftPt (cellSize * c) (cellSize * (2 * v + 1)) a)⟩ := by
      intro a b hab
      obtain ⟨w₀, hw₀, hwe⟩ := wireEndsOf_mem_of_map (wireCellLocalWires_ends wk) hab
      exact wire_step_bwd L (mem_wireCell_compile hcB hrB hxo hwk hw₀)
        (wireEndsOf_shift (cellSize * c) (cellSize * (2 * v + 1)) w₀ hwe) s
    rcases hkind with rfl | rfl
    · exact Relation.ReflTransGen.single (wEdge (39, 20) (0, 20) (by simp [wireCellExpectedEnds]))
    · exact (Relation.ReflTransGen.single
        (wEdgeBwd (20, 20) (39, 20) (by simp [wireCellExpectedEnds]))).tail
        (wEdgeBwd (0, 20) (20, 20) (by simp [wireCellExpectedEnds]))

/-- Port anchor coordinate on the main vertical wire rail for vertex `v`. -/
@[expose] def railAnchor (v : ℕ) : ℕ × ℕ :=
  (20, cellSize * (2 * v + 1) + 39)

private theorem railTop_walk (prob : ReachProblem ℕ IncDecNZPZLoc) {v : ℕ}
    (hv : v < maxVertexBound prob) (c₁ c₂ : ℕ) (hc1 : 1 ≤ c₁) (h12 : c₁ ≤ c₂)
    (hc2 : c₂ ≤ planarColsMax prob) (s : List ℕ)
    (hx : ∀ b ∈ (compileToPlanar prob).boxes, 40 ≤ b.y →
      s[(compileToPlanar prob).boxes.idxOf b]? = some 0) :
    let L := compileToPlanar prob
    SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (cellSize * c₁, cellSize * (2 * v + 2) + 20)⟩
      ⟨s, L.ptId (cellSize * c₂, cellSize * (2 * v + 2) + 20)⟩ := by
  have hgen : ∀ d, ∀ c, 1 ≤ c → c + d ≤ planarColsMax prob →
      SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system
        ⟨s, (compileToPlanar prob).ptId (cellSize * c, cellSize * (2 * v + 2) + 20)⟩
        ⟨s, (compileToPlanar prob).ptId (cellSize * (c + d), cellSize * (2 * v + 2) + 20)⟩ := by
    intro d
    induction d with
    | zero => intro c _ _; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro c hc hcd
      have h1 := cell_step_topRail prob hv hc (by omega) s hx
      have h2 := ih (c + 1) (by omega) (by omega)
      have heq : c + (d + 1) = c + 1 + d := by omega
      rw [heq]
      exact h1.trans h2
  simpa [show c₁ + (c₂ - c₁) = c₂ by omega] using hgen (c₂ - c₁) c₁ hc1 (by omega)

private theorem railBot_walk (prob : ReachProblem ℕ IncDecNZPZLoc) {v : ℕ}
    (hv : v < maxVertexBound prob) (c₁ c₂ : ℕ) (hc1 : c₁ < planarColsMax prob) (h21 : c₂ ≤ c₁)
    (s : List ℕ)
    (hx : ∀ b ∈ (compileToPlanar prob).boxes, 40 ≤ b.y →
      s[(compileToPlanar prob).boxes.idxOf b]? = some 0) :
    let L := compileToPlanar prob
    SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (cellSize * c₁ + 39, cellSize * (2 * v + 1) + 20)⟩
      ⟨s, L.ptId (cellSize * c₂ + 39, cellSize * (2 * v + 1) + 20)⟩ := by
  have hgen : ∀ d, ∀ c, c + d < planarColsMax prob →
      SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system
        ⟨s, (compileToPlanar prob).ptId (cellSize * (c + d) + 39, cellSize * (2 * v + 1) + 20)⟩
        ⟨s, (compileToPlanar prob).ptId (cellSize * c + 39, cellSize * (2 * v + 1) + 20)⟩ := by
    intro d
    induction d with
    | zero => intro c _; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro c hcd
      have h1 := cell_step_botRail prob hv (c := c + d + 1) (by omega) (by omega) s hx
      have heq : c + (d + 1) = c + d + 1 := by omega
      rw [heq]
      exact h1.trans (ih c (by omega))
  simpa [show c₂ + (c₁ - c₂) = c₁ by omega] using hgen (c₁ - c₂) c₂ (by omega)

private theorem railAnchor_to_topCol (prob : ReachProblem ℕ IncDecNZPZLoc) {v c : ℕ}
    (hv : v < maxVertexBound prob) (hc1 : 1 ≤ c) (hcC : c ≤ planarColsMax prob) (s : List ℕ)
    (hx : ∀ b ∈ (compileToPlanar prob).boxes, 40 ≤ b.y →
      s[(compileToPlanar prob).boxes.idxOf b]? = some 0) :
    let L := compileToPlanar prob
    SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (railAnchor v)⟩
      ⟨s, L.ptId (cellSize * c, cellSize * (2 * v + 2) + 20)⟩ := by
  intro L
  have hCpos : 0 < planarColsMax prob := by simp only [planarColsMax_eq]; omega
  have hr1 : 2 * v + 1 < 2 * maxVertexBound prob := by omega
  have hr2 : 2 * v + 2 < 2 * maxVertexBound prob + 1 := by omega
  have hvb : hasVertBridge prob 0 (2 * v + 1) = true := by
    simp only [hasVertBridge_eq]; simp
  have s1 := wire_step_fwd L (mem_vBridge_compile (c := 0) (r := 2 * v + 1)
    (by omega) hr1 hvb)
    (a := (20, cellSize * (2 * v + 1) + 39))
    (b := (20, cellSize * (2 * v + 2))) rfl s
  have hxo0 : xoverOrientOpt prob 0 (2 * v + 2) = none := by
    simp only [xoverOrientOpt_eq]; simp
  obtain ⟨w₀, hw₀, hwe⟩ := wireEndsOf_mem_of_map (wireCellLocalWires_ends .topCapLeft)
    (a := (20, 0)) (b := (39, 20)) (by simp [wireCellExpectedEnds])
  have s2 := wire_step_fwd L (mem_wireCell_compile (by omega) hr2 hxo0
    (wireCellOpt_col0_top prob v) hw₀)
    (wireEndsOf_shift (cellSize * 0) (cellSize * (2 * v + 2)) w₀ hwe) s
  have s3 := wire_step_fwd L (mem_hBridge_compile (c := 0) (r := 2 * v + 2) hCpos hr2 (by omega))
    (a := (39, cellSize * (2 * v + 2) + 20))
    (b := (cellSize * 1, cellSize * (2 * v + 2) + 20)) rfl s
  simp only [shiftPt_eq] at s2
  have s13 : SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (railAnchor v)⟩
      ⟨s, L.ptId (cellSize * 1, cellSize * (2 * v + 2) + 20)⟩ :=
    (Relation.ReflTransGen.single s1).tail s2 |>.tail s3
  exact s13.trans (railTop_walk prob hv 1 c (le_refl 1) hc1 hcC s hx)

private theorem topCol_to_railAnchor (prob : ReachProblem ℕ IncDecNZPZLoc) {v c : ℕ}
    (hv : v < maxVertexBound prob) (hc1 : 1 ≤ c) (hcC : c ≤ planarColsMax prob) (s : List ℕ)
    (hx : ∀ b ∈ (compileToPlanar prob).boxes, 40 ≤ b.y →
      s[(compileToPlanar prob).boxes.idxOf b]? = some 0) :
    let L := compileToPlanar prob
    SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (cellSize * c, cellSize * (2 * v + 2) + 20)⟩
      ⟨s, L.ptId (railAnchor v)⟩ := by
  intro L
  set C := planarColsMax prob
  have hC1 : 1 ≤ C := by simp only [C, planarColsMax_eq]; omega
  have hr1 : 2 * v + 1 < 2 * maxVertexBound prob := by omega
  have hr2 : 2 * v + 2 < 2 * maxVertexBound prob + 1 := by omega
  have w1 := railTop_walk prob hv c C hc1 hcC (le_refl C) s hx
  obtain ⟨wTCR, hwTCR, heTCR⟩ := wireEndsOf_mem_of_map (wireCellLocalWires_ends .topCapRight)
    (a := (0, 20)) (b := (20, 0)) (by simp [wireCellExpectedEnds])
  have sTCR := wire_step_fwd L (mem_wireCell_compile (c := C) (r := 2 * v + 2)
    (by omega) hr2 (xoverOrientOpt_colC prob (2 * v + 2)) (wireCellOpt_colC_top prob v) hwTCR)
    (wireEndsOf_shift (cellSize * C) (cellSize * (2 * v + 2)) wTCR heTCR) s
  have hvbC : hasVertBridge prob C (2 * v + 1) = true := by
    simp only [hasVertBridge_eq, C, planarColsMax_eq]
    have hm : (2 * v + 1) % 2 = 1 := by omega
    simp [hm]
  have sVBC := wire_step_bwd L (mem_vBridge_compile (c := C) (r := 2 * v + 1)
    (by omega) hr1 hvbC)
    (a := (cellSize * C + 20, cellSize * (2 * v + 1) + 39))
    (b := (cellSize * C + 20, cellSize * (2 * v + 2))) rfl s
  obtain ⟨wBCR, hwBCR, heBCR⟩ := wireEndsOf_mem_of_map (wireCellLocalWires_ends .botCapRight)
    (a := (20, 39)) (b := (0, 20)) (by simp [wireCellExpectedEnds])
  have sBCR := wire_step_fwd L (mem_wireCell_compile (c := C) (r := 2 * v + 1)
    (by omega) (by omega) (xoverOrientOpt_colC prob (2 * v + 1))
    (wireCellOpt_colC_bot prob v) hwBCR)
    (wireEndsOf_shift (cellSize * C) (cellSize * (2 * v + 1)) wBCR heBCR) s
  have sHC : SystemStep incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (cellSize * C, cellSize * (2 * v + 1) + 20)⟩
      ⟨s, L.ptId (cellSize * (C - 1) + 39, cellSize * (2 * v + 1) + 20)⟩ := by
    have heq : cellSize * ((C - 1) + 1) = cellSize * C := by congr 1; omega
    have hw := wire_step_bwd L (mem_hBridge_compile (c := C - 1) (r := 2 * v + 1)
      (by omega) (by omega) (by omega))
      (a := (cellSize * (C - 1) + 39, cellSize * (2 * v + 1) + 20))
      (b := (cellSize * ((C - 1) + 1), cellSize * (2 * v + 1) + 20)) rfl s
    simpa [heq] using hw
  have wBot := railBot_walk prob hv (C - 1) 0 (by omega) (Nat.zero_le _) s hx
  have hxo01 : xoverOrientOpt prob 0 (2 * v + 1) = none := by
    simp only [xoverOrientOpt_eq]; simp
  obtain ⟨wBCL, hwBCL, heBCL⟩ := wireEndsOf_mem_of_map (wireCellLocalWires_ends .botCapLeft)
    (a := (39, 20)) (b := (20, 39)) (by simp [wireCellExpectedEnds])
  have sBCL := wire_step_fwd L (mem_wireCell_compile (c := 0) (r := 2 * v + 1)
    (by omega) (by omega) hxo01 (wireCellOpt_col0_bot prob v) hwBCL)
    (wireEndsOf_shift (cellSize * 0) (cellSize * (2 * v + 1)) wBCL heBCL) s
  simp only [shiftPt_eq] at sTCR sBCR sBCL
  exact (((((w1.tail sTCR).tail sVBC).tail sBCR).tail sHC).trans wBot).tail sBCL

private theorem railAnchor_to_botCol (prob : ReachProblem ℕ IncDecNZPZLoc) {v c : ℕ}
    (hv : v < maxVertexBound prob) (hc1 : 1 ≤ c) (hcC : c < planarColsMax prob) (s : List ℕ)
    (hx : ∀ b ∈ (compileToPlanar prob).boxes, 40 ≤ b.y →
      s[(compileToPlanar prob).boxes.idxOf b]? = some 0) :
    let L := compileToPlanar prob
    SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (railAnchor v)⟩
      ⟨s, L.ptId (cellSize * c + 39, cellSize * (2 * v + 1) + 20)⟩ := by
  intro L
  set C := planarColsMax prob
  have wTop := railAnchor_to_topCol prob hv (c := C)
    (by simp only [C, planarColsMax_eq]; omega) (le_refl C) s hx
  have hr1 : 2 * v + 1 < 2 * maxVertexBound prob := by omega
  have hr2 : 2 * v + 2 < 2 * maxVertexBound prob + 1 := by omega
  obtain ⟨wTCR, hwTCR, heTCR⟩ := wireEndsOf_mem_of_map (wireCellLocalWires_ends .topCapRight)
    (a := (0, 20)) (b := (20, 0)) (by simp [wireCellExpectedEnds])
  have sTCR := wire_step_fwd L (mem_wireCell_compile (c := C) (r := 2 * v + 2)
    (by omega) hr2 (xoverOrientOpt_colC prob (2 * v + 2)) (wireCellOpt_colC_top prob v) hwTCR)
    (wireEndsOf_shift (cellSize * C) (cellSize * (2 * v + 2)) wTCR heTCR) s
  have hvbC : hasVertBridge prob C (2 * v + 1) = true := by
    simp only [hasVertBridge_eq, C, planarColsMax_eq]
    have hm : (2 * v + 1) % 2 = 1 := by omega
    simp [hm]
  have sVBC := wire_step_bwd L (mem_vBridge_compile (c := C) (r := 2 * v + 1)
    (by omega) hr1 hvbC)
    (a := (cellSize * C + 20, cellSize * (2 * v + 1) + 39))
    (b := (cellSize * C + 20, cellSize * (2 * v + 2))) rfl s
  obtain ⟨wBCR, hwBCR, heBCR⟩ := wireEndsOf_mem_of_map (wireCellLocalWires_ends .botCapRight)
    (a := (20, 39)) (b := (0, 20)) (by simp [wireCellExpectedEnds])
  have sBCR := wire_step_fwd L (mem_wireCell_compile (c := C) (r := 2 * v + 1)
    (by omega) (by omega) (xoverOrientOpt_colC prob (2 * v + 1))
    (wireCellOpt_colC_bot prob v) hwBCR)
    (wireEndsOf_shift (cellSize * C) (cellSize * (2 * v + 1)) wBCR heBCR) s
  have sHC : SystemStep incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (cellSize * C, cellSize * (2 * v + 1) + 20)⟩
      ⟨s, L.ptId (cellSize * (C - 1) + 39, cellSize * (2 * v + 1) + 20)⟩ := by
    have heq : cellSize * ((C - 1) + 1) = cellSize * C := by congr 1; omega
    have hw := wire_step_bwd L (mem_hBridge_compile (c := C - 1) (r := 2 * v + 1)
      (by omega) (by omega) (by omega))
      (a := (cellSize * (C - 1) + 39, cellSize * (2 * v + 1) + 20))
      (b := (cellSize * ((C - 1) + 1), cellSize * (2 * v + 1) + 20)) rfl s
    simpa [heq] using hw
  simp only [shiftPt_eq] at sTCR sBCR
  exact ((((wTop.tail sTCR).tail sVBC).tail sBCR).tail sHC).trans
    (railBot_walk prob hv (C - 1) c (by omega) (by omega) s hx)

private theorem botCol_to_railAnchor (prob : ReachProblem ℕ IncDecNZPZLoc) {v c : ℕ}
    (hv : v < maxVertexBound prob) (hcC : c < planarColsMax prob) (s : List ℕ)
    (hx : ∀ b ∈ (compileToPlanar prob).boxes, 40 ≤ b.y →
      s[(compileToPlanar prob).boxes.idxOf b]? = some 0) :
    let L := compileToPlanar prob
    SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (cellSize * c + 39, cellSize * (2 * v + 1) + 20)⟩
      ⟨s, L.ptId (railAnchor v)⟩ := by
  intro L
  have hxo01 : xoverOrientOpt prob 0 (2 * v + 1) = none := by
    simp only [xoverOrientOpt_eq]; simp
  obtain ⟨wBCL, hwBCL, heBCL⟩ := wireEndsOf_mem_of_map (wireCellLocalWires_ends .botCapLeft)
    (a := (39, 20)) (b := (20, 39)) (by simp [wireCellExpectedEnds])
  have sBCL := wire_step_fwd L (mem_wireCell_compile (c := 0) (r := 2 * v + 1)
    (by omega) (by omega) hxo01 (wireCellOpt_col0_bot prob v) hwBCL)
    (wireEndsOf_shift (cellSize * 0) (cellSize * (2 * v + 1)) wBCL heBCL) s
  simp only [shiftPt_eq] at sBCL
  exact (railBot_walk prob hv c 0 hcC (Nat.zero_le _) s hx).tail sBCL

private theorem vertCol_down (prob : ReachProblem ℕ IncDecNZPZLoc) {c r₁ r₂ : ℕ}
    (hc : c < planarColsMax prob + 1) (hr2 : r₂ ≤ 2 * maxVertexBound prob) (h12 : r₁ ≤ r₂)
    (hvb : ∀ r, r₁ ≤ r → r < r₂ → hasVertBridge prob c r = true)
    (hxo : ∀ r, r₁ < r → r ≤ r₂ → ∃ o, xoverOrientOpt prob c r = some o ∧
      (o = .we_ns ∨ o = .ns_ew))
    (s : List ℕ)
    (hx : ∀ b ∈ (compileToPlanar prob).boxes, 40 ≤ b.y →
      s[(compileToPlanar prob).boxes.idxOf b]? = some 0) :
    let L := compileToPlanar prob
    SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (cellSize * c + 20, cellSize * r₂ + 39)⟩
      ⟨s, L.ptId (cellSize * c + 20, cellSize * r₁ + 39)⟩ := by
  have hgen : ∀ d r, r + d ≤ 2 * maxVertexBound prob →
      (∀ u, r ≤ u → u < r + d → hasVertBridge prob c u = true) →
      (∀ u, r < u → u ≤ r + d → ∃ o, xoverOrientOpt prob c u = some o ∧
        (o = .we_ns ∨ o = .ns_ew)) →
      SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system
        ⟨s, (compileToPlanar prob).ptId (cellSize * c + 20, cellSize * (r + d) + 39)⟩
        ⟨s, (compileToPlanar prob).ptId (cellSize * c + 20, cellSize * r + 39)⟩ := by
    intro d
    induction d with
    | zero => intro r _ _ _; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro r hrd hvb' hxo'
      obtain ⟨o, ho, hoKind⟩ := hxo' (r + d + 1) (by omega) (by omega)
      have hrB : r + d + 1 < 2 * maxVertexBound prob + 1 := by omega
      have hcell : SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system
          ⟨s, (compileToPlanar prob).ptId (cellSize * c + 20, cellSize * (r + d + 1) + 39)⟩
          ⟨s, (compileToPlanar prob).ptId (cellSize * c + 20, cellSize * (r + d + 1))⟩ := by
        rcases hoKind with rfl | rfl
        · simpa [xoverOuterPorts, shiftPt_eq] using
            (xover_track_reaches prob hc hrB ho s hx).2
        · simpa [xoverOuterPorts, shiftPt_eq] using
            (xover_track_reaches prob hc hrB ho s hx).1
      have hbr := wire_step_bwd (compileToPlanar prob)
        (mem_vBridge_compile hc (by omega) (hvb' (r + d) (by omega) (by omega)))
        (a := (cellSize * c + 20, cellSize * (r + d) + 39))
        (b := (cellSize * c + 20, cellSize * (r + d + 1))) rfl s
      have heq : r + (d + 1) = r + d + 1 := by omega
      rw [heq]
      exact (hcell.tail hbr).trans
        (ih r (by omega) (fun u hu1 hu2 => hvb' u hu1 (by omega))
          (fun u hu1 hu2 => hxo' u hu1 (by omega)))
  simpa [show r₁ + (r₂ - r₁) = r₂ by omega] using hgen (r₂ - r₁) r₁ (by omega)
    (fun u hu1 hu2 => hvb u hu1 (by omega)) (fun u hu1 hu2 => hxo u hu1 (by omega))

private theorem vertCol_up (prob : ReachProblem ℕ IncDecNZPZLoc) {c r₁ r₂ : ℕ}
    (hc : c < planarColsMax prob + 1) (hr2 : r₂ ≤ 2 * maxVertexBound prob) (h12 : r₁ ≤ r₂)
    (hvb : ∀ r, r₁ ≤ r → r < r₂ → hasVertBridge prob c r = true)
    (hxo : ∀ r, r₁ < r → r ≤ r₂ → ∃ o, xoverOrientOpt prob c r = some o ∧
      (o = .sn_we ∨ o = .ew_sn))
    (s : List ℕ)
    (hx : ∀ b ∈ (compileToPlanar prob).boxes, 40 ≤ b.y →
      s[(compileToPlanar prob).boxes.idxOf b]? = some 0) :
    let L := compileToPlanar prob
    SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (cellSize * c + 20, cellSize * r₁ + 39)⟩
      ⟨s, L.ptId (cellSize * c + 20, cellSize * r₂ + 39)⟩ := by
  have hgen : ∀ d r, r + d ≤ 2 * maxVertexBound prob →
      (∀ u, r ≤ u → u < r + d → hasVertBridge prob c u = true) →
      (∀ u, r < u → u ≤ r + d → ∃ o, xoverOrientOpt prob c u = some o ∧
        (o = .sn_we ∨ o = .ew_sn)) →
      SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system
        ⟨s, (compileToPlanar prob).ptId (cellSize * c + 20, cellSize * r + 39)⟩
        ⟨s, (compileToPlanar prob).ptId (cellSize * c + 20, cellSize * (r + d) + 39)⟩ := by
    intro d
    induction d with
    | zero => intro r _ _ _; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro r hrd hvb' hxo'
      obtain ⟨o, ho, hoKind⟩ := hxo' (r + d + 1) (by omega) (by omega)
      have hrB : r + d + 1 < 2 * maxVertexBound prob + 1 := by omega
      have hbr := wire_step_fwd (compileToPlanar prob)
        (mem_vBridge_compile hc (by omega) (hvb' (r + d) (by omega) (by omega)))
        (a := (cellSize * c + 20, cellSize * (r + d) + 39))
        (b := (cellSize * c + 20, cellSize * (r + d + 1))) rfl s
      have hcell : SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system
          ⟨s, (compileToPlanar prob).ptId (cellSize * c + 20, cellSize * (r + d + 1))⟩
          ⟨s, (compileToPlanar prob).ptId (cellSize * c + 20, cellSize * (r + d + 1) + 39)⟩ := by
        rcases hoKind with rfl | rfl
        · simpa [xoverOuterPorts, shiftPt_eq] using
            (xover_track_reaches prob hc hrB ho s hx).1
        · simpa [xoverOuterPorts, shiftPt_eq] using
            (xover_track_reaches prob hc hrB ho s hx).2
      have heq : r + (d + 1) = r + d + 1 := by omega
      rw [heq]
      exact ((ih r (by omega) (fun u hu1 hu2 => hvb' u hu1 (by omega))
        (fun u hu1 hu2 => hxo' u hu1 (by omega))).tail hbr).trans hcell
  simpa [show r₁ + (r₂ - r₁) = r₂ by omega] using hgen (r₂ - r₁) r₁ (by omega)
    (fun u hu1 hu2 => hvb u hu1 (by omega)) (fun u hu1 hu2 => hxo u hu1 (by omega))

private theorem tapBot_down (prob : ReachProblem ℕ IncDecNZPZLoc) {c v : ℕ}
    (hc : c < planarColsMax prob + 1) (hv : v < maxVertexBound prob)
    (hxo : xoverOrientOpt prob c (2 * v + 1) = none)
    (hwc : wireCellOpt prob c (2 * v + 1) = some .tapBot)
    (hvb : hasVertBridge prob c (2 * v) = true) (s : List ℕ) :
    let L := compileToPlanar prob
    SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (cellSize * c + 39, cellSize * (2 * v + 1) + 20)⟩
      ⟨s, L.ptId (cellSize * c + 20, cellSize * (2 * v) + 39)⟩ := by
  intro L
  have hrB : 2 * v + 1 < 2 * maxVertexBound prob + 1 := by omega
  obtain ⟨w1, hw1, he1⟩ := wireEndsOf_mem_of_map (wireCellLocalWires_ends .tapBot)
    (a := (20, 20)) (b := (39, 20)) (by simp [wireCellExpectedEnds])
  obtain ⟨w2, hw2, he2⟩ := wireEndsOf_mem_of_map (wireCellLocalWires_ends .tapBot)
    (a := (20, 20)) (b := (20, 0)) (by simp [wireCellExpectedEnds])
  have sT1 := wire_step_bwd L (mem_wireCell_compile hc hrB hxo hwc hw1)
    (wireEndsOf_shift (cellSize * c) (cellSize * (2 * v + 1)) w1 he1) s
  have sT2 := wire_step_fwd L (mem_wireCell_compile hc hrB hxo hwc hw2)
    (wireEndsOf_shift (cellSize * c) (cellSize * (2 * v + 1)) w2 he2) s
  simp only [shiftPt_eq] at sT1 sT2
  have sVB := wire_step_bwd L (mem_vBridge_compile hc (by omega) hvb)
    (a := (cellSize * c + 20, cellSize * (2 * v) + 39))
    (b := (cellSize * c + 20, cellSize * (2 * v + 1))) rfl s
  exact (Relation.ReflTransGen.single sT1).tail sT2 |>.tail sVB

private theorem tapBot_up (prob : ReachProblem ℕ IncDecNZPZLoc) {c v : ℕ}
    (hc : c < planarColsMax prob + 1) (hv : v < maxVertexBound prob)
    (hxo : xoverOrientOpt prob c (2 * v + 1) = none)
    (hwc : wireCellOpt prob c (2 * v + 1) = some .tapBot)
    (hvb : hasVertBridge prob c (2 * v) = true) (s : List ℕ) :
    let L := compileToPlanar prob
    SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (cellSize * c + 20, cellSize * (2 * v) + 39)⟩
      ⟨s, L.ptId (cellSize * c + 39, cellSize * (2 * v + 1) + 20)⟩ := by
  intro L
  have hrB : 2 * v + 1 < 2 * maxVertexBound prob + 1 := by omega
  have sVB := wire_step_fwd L (mem_vBridge_compile hc (by omega) hvb)
    (a := (cellSize * c + 20, cellSize * (2 * v) + 39))
    (b := (cellSize * c + 20, cellSize * (2 * v + 1))) rfl s
  obtain ⟨w2, hw2, he2⟩ := wireEndsOf_mem_of_map (wireCellLocalWires_ends .tapBot)
    (a := (20, 20)) (b := (20, 0)) (by simp [wireCellExpectedEnds])
  obtain ⟨w1, hw1, he1⟩ := wireEndsOf_mem_of_map (wireCellLocalWires_ends .tapBot)
    (a := (20, 20)) (b := (39, 20)) (by simp [wireCellExpectedEnds])
  have sT2 := wire_step_bwd L (mem_wireCell_compile hc hrB hxo hwc hw2)
    (wireEndsOf_shift (cellSize * c) (cellSize * (2 * v + 1)) w2 he2) s
  have sT1 := wire_step_fwd L (mem_wireCell_compile hc hrB hxo hwc hw1)
    (wireEndsOf_shift (cellSize * c) (cellSize * (2 * v + 1)) w1 he1) s
  simp only [shiftPt_eq] at sT1 sT2
  exact (Relation.ReflTransGen.single sVB).tail sT2 |>.tail sT1

private theorem tapTop_down (prob : ReachProblem ℕ IncDecNZPZLoc) {c v : ℕ}
    (hc : c < planarColsMax prob + 1) (hv : v < maxVertexBound prob)
    (hxo : xoverOrientOpt prob c (2 * v + 2) = none)
    (hwc : wireCellOpt prob c (2 * v + 2) = some .tapTop) (s : List ℕ) :
    let L := compileToPlanar prob
    SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (cellSize * c + 20, cellSize * (2 * v + 2) + 39)⟩
      ⟨s, L.ptId (cellSize * c, cellSize * (2 * v + 2) + 20)⟩ := by
  intro L
  have hrB : 2 * v + 2 < 2 * maxVertexBound prob + 1 := by omega
  obtain ⟨w3, hw3, he3⟩ := wireEndsOf_mem_of_map (wireCellLocalWires_ends .tapTop)
    (a := (20, 20)) (b := (20, 39)) (by simp [wireCellExpectedEnds])
  obtain ⟨w4, hw4, he4⟩ := wireEndsOf_mem_of_map (wireCellLocalWires_ends .tapTop)
    (a := (0, 20)) (b := (20, 20)) (by simp [wireCellExpectedEnds])
  have sT3 := wire_step_bwd L (mem_wireCell_compile hc hrB hxo hwc hw3)
    (wireEndsOf_shift (cellSize * c) (cellSize * (2 * v + 2)) w3 he3) s
  have sT4 := wire_step_bwd L (mem_wireCell_compile hc hrB hxo hwc hw4)
    (wireEndsOf_shift (cellSize * c) (cellSize * (2 * v + 2)) w4 he4) s
  simp only [shiftPt_eq] at sT3 sT4
  exact (Relation.ReflTransGen.single sT3).tail sT4

private theorem tapTop_up (prob : ReachProblem ℕ IncDecNZPZLoc) {c v : ℕ}
    (hc : c < planarColsMax prob + 1) (hv : v < maxVertexBound prob)
    (hxo : xoverOrientOpt prob c (2 * v + 2) = none)
    (hwc : wireCellOpt prob c (2 * v + 2) = some .tapTop) (s : List ℕ) :
    let L := compileToPlanar prob
    SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (cellSize * c, cellSize * (2 * v + 2) + 20)⟩
      ⟨s, L.ptId (cellSize * c + 20, cellSize * (2 * v + 2) + 39)⟩ := by
  intro L
  have hrB : 2 * v + 2 < 2 * maxVertexBound prob + 1 := by omega
  obtain ⟨w4, hw4, he4⟩ := wireEndsOf_mem_of_map (wireCellLocalWires_ends .tapTop)
    (a := (0, 20)) (b := (20, 20)) (by simp [wireCellExpectedEnds])
  obtain ⟨w3, hw3, he3⟩ := wireEndsOf_mem_of_map (wireCellLocalWires_ends .tapTop)
    (a := (20, 20)) (b := (20, 39)) (by simp [wireCellExpectedEnds])
  have sT4 := wire_step_fwd L (mem_wireCell_compile hc hrB hxo hwc hw4)
    (wireEndsOf_shift (cellSize * c) (cellSize * (2 * v + 2)) w4 he4) s
  have sT3 := wire_step_fwd L (mem_wireCell_compile hc hrB hxo hwc hw3)
    (wireEndsOf_shift (cellSize * c) (cellSize * (2 * v + 2)) w3 he3) s
  simp only [shiftPt_eq] at sT3 sT4
  exact (Relation.ReflTransGen.single sT4).tail sT3

private theorem gadCol_props (prob : ReachProblem ℕ IncDecNZPZLoc) {k i : ℕ}
    (hk : k < prob.system.gadgets.length) (hi : i < 6) :
    let g := prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩
    let tgt := g.port (portOfIdx i)
    let c := 1 + 6 * k + i
    1 ≤ c ∧ c < planarColsMax prob ∧ tgt < maxVertexBound prob ∧
    xoverOrientOpt prob c (2 * tgt + 1) = none ∧
    wireCellOpt prob c (2 * tgt + 1) = some .tapBot ∧
    (∀ r, r ≤ 2 * tgt → hasVertBridge prob c r = true) := by
  intro g tgt c
  have hgk : prob.system.gadgets[k]? = some g := by
    have hlt := List.getElem?_eq_getElem hk
    dsimp [g]; simp [hlt]
  have htgtV : tgt < maxVertexBound prob :=
    lt_maxVertexBound_port prob (List.mem_of_getElem? hgk) (portOfIdx i)
  have hc1 : 1 ≤ c := by dsimp [c]; omega
  have hcC : c < planarColsMax prob := by simp only [c, planarColsMax_eq]; omega
  have hcdiv : (c - 1) / 6 = k := by dsimp [c]; omega
  have hcmod : (c - 1) % 6 = i := by dsimp [c]; omega
  have hrange : 1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length := by dsimp [c]; omega
  have hc0 : ¬ (c = 0 ∨ c = 1 + 6 * prob.system.gadgets.length + 2 * prob.system.edges.length) := by
    dsimp [c]; omega
  have hr0 : 2 * tgt + 1 ≠ 0 := by omega
  have hsub : 2 * tgt + 1 - 1 = 2 * tgt := by omega
  have hdiv2 : 2 * tgt / 2 = tgt := by omega
  refine ⟨hc1, hcC, htgtV, ?_, ?_, ?_⟩
  · simp only [xoverOrientOpt_eq]
    simp only [hr0, ↓reduceIte, hsub, hdiv2, hrange, and_self, hcdiv, hcmod]
    dsimp only [tgt, g]
    simp only [Nat.lt_irrefl, ↓reduceIte]
  · simp only [wireCellOpt_eq]
    have hm : (2 * tgt % 2 == 1) = false :=
      Bool.eq_false_iff.2 fun h => by have := beq_iff_eq.1 h; omega
    have hcn0 : c ≠ 0 := by dsimp [c]; omega
    have hcnC : c ≠ 1 + 6 * prob.system.gadgets.length + 2 * prob.system.edges.length := by
      dsimp [c]; omega
    simp only [hr0, ↓reduceIte, hsub, hdiv2, hm, hcn0, hcnC, hrange, and_self, hcdiv, hcmod,
      Bool.not_false]
    dsimp only [tgt, g]
    simp only [Nat.lt_irrefl, ↓reduceIte, and_self]
  · intro r hrle
    simp only [hasVertBridge_eq]
    simp only [hc0, ↓reduceIte, hrange, and_self, hcdiv, hcmod]
    exact decide_eq_true (by dsimp [tgt, g] at hrle ⊢; exact hrle)

private theorem gadCol_down (prob : ReachProblem ℕ IncDecNZPZLoc) {k i : ℕ}
    (hk : k < prob.system.gadgets.length) (hi : i < 6) (hdn : idxIsDown i = true)
    (s : List ℕ)
    (hx : ∀ b ∈ (compileToPlanar prob).boxes, 40 ≤ b.y →
      s[(compileToPlanar prob).boxes.idxOf b]? = some 0) :
    let L := compileToPlanar prob
    let g := prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩
    let tgt := g.port (portOfIdx i)
    let c := 1 + 6 * k + i
    SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (railAnchor tgt)⟩ ⟨s, L.ptId (cellSize * c + 20, 39)⟩ := by
  intro L g tgt c
  obtain ⟨hc1, hcC, htgtV, hxoTap, hwcTap, hvbAll⟩ := gadCol_props prob hk hi
  have hcdiv : (c - 1) / 6 = k := by dsimp [c]; omega
  have hcmod : (c - 1) % 6 = i := by dsimp [c]; omega
  have hrange : 1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length := by dsimp [c]; omega
  have wBot := railAnchor_to_botCol prob htgtV hc1 hcC s hx
  have wTap := tapBot_down prob (by omega) htgtV hxoTap hwcTap (hvbAll _ (le_refl _)) s
  have hxoAll : ∀ r, 0 < r → r ≤ 2 * tgt → ∃ o, xoverOrientOpt prob c r = some o ∧
      (o = .we_ns ∨ o = .ns_ew) := by
    intro r hr0 hrle
    simp only [xoverOrientOpt_eq]
    have hrnz : r ≠ 0 := by omega
    have hlt : (r - 1) / 2 < tgt := by omega
    simp only [hrnz, ↓reduceIte, hrange, and_self, hcdiv, hcmod]
    dsimp [tgt, g] at hlt
    simp only [hlt, ↓reduceIte, hdn]
    cases ((r - 1) % 2 == 1) <;> simp
  have wVert := vertCol_down prob (by omega) (by omega) (Nat.zero_le _)
    (fun r _ hrlt => hvbAll r (Nat.le_of_lt hrlt)) hxoAll s hx
  have heq0 : cellSize * 0 + 39 = 39 := by omega
  rw [heq0] at wVert
  exact (wBot.trans wTap).trans wVert

private theorem gadCol_up (prob : ReachProblem ℕ IncDecNZPZLoc) {k i : ℕ}
    (hk : k < prob.system.gadgets.length) (hi : i < 6) (hup : idxIsDown i = false)
    (s : List ℕ)
    (hx : ∀ b ∈ (compileToPlanar prob).boxes, 40 ≤ b.y →
      s[(compileToPlanar prob).boxes.idxOf b]? = some 0) :
    let L := compileToPlanar prob
    let g := prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩
    let tgt := g.port (portOfIdx i)
    let c := 1 + 6 * k + i
    SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (cellSize * c + 20, 39)⟩ ⟨s, L.ptId (railAnchor tgt)⟩ := by
  intro L g tgt c
  obtain ⟨hc1, hcC, htgtV, hxoTap, hwcTap, hvbAll⟩ := gadCol_props prob hk hi
  have hcdiv : (c - 1) / 6 = k := by dsimp [c]; omega
  have hcmod : (c - 1) % 6 = i := by dsimp [c]; omega
  have hrange : 1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length := by dsimp [c]; omega
  have hxoAll : ∀ r, 0 < r → r ≤ 2 * tgt → ∃ o, xoverOrientOpt prob c r = some o ∧
      (o = .sn_we ∨ o = .ew_sn) := by
    intro r hr0 hrle
    simp only [xoverOrientOpt_eq]
    have hrnz : r ≠ 0 := by omega
    have hlt : (r - 1) / 2 < tgt := by omega
    simp only [hrnz, ↓reduceIte, hrange, and_self, hcdiv, hcmod]
    dsimp [tgt, g] at hlt
    simp only [hlt, ↓reduceIte, hup, Bool.false_eq_true]
    cases ((r - 1) % 2 == 1) <;> simp
  have wVert := vertCol_up prob (by omega) (by omega) (Nat.zero_le _)
    (fun r _ hrlt => hvbAll r (Nat.le_of_lt hrlt)) hxoAll s hx
  have heq0 : cellSize * 0 + 39 = 39 := by omega
  rw [heq0] at wVert
  have wTap := tapBot_up prob (by omega) htgtV hxoTap hwcTap (hvbAll _ (le_refl _)) s
  exact (wVert.trans wTap).trans (botCol_to_railAnchor prob htgtV hcC s hx)

private theorem edgeCol_props (prob : ReachProblem ℕ IncDecNZPZLoc) {m b : ℕ}
    (hm : m < prob.system.edges.length) (hb : b < 2)
    (hlt : min (prob.system.edges[m]?.getD (0, 0)).1 (prob.system.edges[m]?.getD (0, 0)).2 <
      max (prob.system.edges[m]?.getD (0, 0)).1 (prob.system.edges[m]?.getD (0, 0)).2) :
    let e := prob.system.edges[m]?.getD (0, 0)
    let lo := min e.1 e.2
    let hi := max e.1 e.2
    let c := 1 + 6 * prob.system.gadgets.length + 2 * m + b
    1 ≤ c ∧ c < planarColsMax prob ∧ lo < maxVertexBound prob ∧ hi < maxVertexBound prob ∧
    xoverOrientOpt prob c (2 * hi + 1) = none ∧
    wireCellOpt prob c (2 * hi + 1) = some .tapBot ∧
    xoverOrientOpt prob c (2 * lo + 2) = none ∧
    wireCellOpt prob c (2 * lo + 2) = some .tapTop ∧
    (∀ r, 2 * lo + 2 ≤ r → r ≤ 2 * hi → hasVertBridge prob c r = true) := by
  intro e lo hi c
  have hem : prob.system.edges[m]? = some e := by
    have h := List.getElem?_eq_getElem hm
    dsimp [e]; simp [h]
  have hemem : (e.1, e.2) ∈ prob.system.edges := List.mem_of_getElem? hem
  have hloV : lo < maxVertexBound prob := by
    have hV := lt_maxVertexBound_edge prob hemem; dsimp [lo]; omega
  have hhiV : hi < maxVertexBound prob := by
    have hV := lt_maxVertexBound_edge prob hemem; dsimp [hi]; omega
  have hc1 : 1 ≤ c := by dsimp [c]; omega
  have hcC : c < planarColsMax prob := by simp only [c, planarColsMax_eq]; omega
  have hcdiv : (c - (1 + 6 * prob.system.gadgets.length)) / 2 = m := by dsimp [c]; omega
  have hnot1 : ¬ (1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length) := by dsimp [c]; omega
  have hr2 : 6 * prob.system.gadgets.length + 1 ≤ c ∧
      c ≤ 6 * prob.system.gadgets.length + 2 * prob.system.edges.length := by
    dsimp [c]; omega
  have hc0 : ¬ (c = 0 ∨ c = 1 + 6 * prob.system.gadgets.length + 2 * prob.system.edges.length) := by
    dsimp [c]; omega
  have hcn0 : c ≠ 0 := by dsimp [c]; omega
  have hcnC : c ≠ 1 + 6 * prob.system.gadgets.length + 2 * prob.system.edges.length := by
    dsimp [c]; omega
  have hrHi0 : 2 * hi + 1 ≠ 0 := by omega
  have hsubHi : 2 * hi + 1 - 1 = 2 * hi := by omega
  have hdivHi : 2 * hi / 2 = hi := by omega
  have hrLo0 : 2 * lo + 2 ≠ 0 := by omega
  have hsubLo : 2 * lo + 2 - 1 = 2 * lo + 1 := by omega
  have hdivLo : (2 * lo + 1) / 2 = lo := by omega
  refine ⟨hc1, hcC, hloV, hhiV, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [xoverOrientOpt_eq]
    simp only [hrHi0, ↓reduceIte, hsubHi, hdivHi, hnot1, hr2, and_self, hcdiv]
    dsimp only [lo, hi, e]
    simp only [Nat.lt_irrefl, and_false, ↓reduceIte]
  · simp only [wireCellOpt_eq]
    have hmod : (2 * hi % 2 == 1) = false :=
      Bool.eq_false_iff.2 fun h => by have := beq_iff_eq.1 h; omega
    simp only [hrHi0, ↓reduceIte, hsubHi, hdivHi, hmod, hcn0, hcnC, hnot1, hr2, and_self, hcdiv,
      Bool.false_eq_true, Bool.not_false]
    have hne : ¬ (hi = lo ∧ False) := fun ⟨_, h⟩ => h
    dsimp [lo, hi, e] at hlt hne ⊢
    simp only [hlt, ↓reduceIte, hne, and_self]
  · simp only [xoverOrientOpt_eq]
    simp only [hrLo0, ↓reduceIte, hsubLo, hdivLo, hnot1, hr2, and_self, hcdiv]
    dsimp only [lo, hi, e]
    simp only [Nat.lt_irrefl, false_and, ↓reduceIte]
  · simp only [wireCellOpt_eq]
    have hmod : ((2 * lo + 1) % 2 == 1) = true := beq_iff_eq.2 (by omega)
    simp only [hrLo0, ↓reduceIte, hsubLo, hdivLo, hmod, hcn0, hcnC, hnot1, hr2, and_self, hcdiv]
    dsimp [lo, hi, e] at hlt ⊢
    simp only [hlt, ↓reduceIte, and_self]
  · intro r hr1 hr2'
    simp only [hasVertBridge_eq]
    simp only [hc0, ↓reduceIte, hnot1, hr2, and_self, hcdiv]
    exact decide_eq_true ⟨hlt, hr1, hr2'⟩

private theorem edgeCol_down (prob : ReachProblem ℕ IncDecNZPZLoc) {m : ℕ}
    (hm : m < prob.system.edges.length)
    (hlt : min (prob.system.edges[m]?.getD (0, 0)).1 (prob.system.edges[m]?.getD (0, 0)).2 <
      max (prob.system.edges[m]?.getD (0, 0)).1 (prob.system.edges[m]?.getD (0, 0)).2)
    (s : List ℕ)
    (hx : ∀ b ∈ (compileToPlanar prob).boxes, 40 ≤ b.y →
      s[(compileToPlanar prob).boxes.idxOf b]? = some 0) :
    let L := compileToPlanar prob
    let e := prob.system.edges[m]?.getD (0, 0)
    SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (railAnchor (max e.1 e.2))⟩ ⟨s, L.ptId (railAnchor (min e.1 e.2))⟩ := by
  intro L e
  set lo := min e.1 e.2
  set hi := max e.1 e.2
  set c := 1 + 6 * prob.system.gadgets.length + 2 * m + 0
  have hlohi : lo < hi := hlt
  obtain ⟨hc1, hcC, hloV, hhiV, hxoHi, hwcHi, hxoLo, hwcLo, hvbAll⟩ :=
    edgeCol_props prob hm (b := 0) (by omega) hlt
  have hcC1 : c < planarColsMax prob + 1 := Nat.lt_succ_of_lt hcC
  have h2le : 2 * lo + 2 ≤ 2 * hi := by dsimp [lo, hi] at hlohi ⊢; omega
  have wBot := railAnchor_to_botCol prob hhiV hc1 hcC s hx
  have wTap1 := tapBot_down prob hcC1 hhiV hxoHi hwcHi
    (hvbAll (2 * hi) (by dsimp [lo, hi]; exact h2le) (le_refl _)) s
  have hcdiv : (c - (1 + 6 * prob.system.gadgets.length)) / 2 = m := by dsimp [c]; omega
  have hcmod : (c - (1 + 6 * prob.system.gadgets.length)) % 2 = 0 := by dsimp [c]; omega
  have hnot1 : ¬ (1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length) := by dsimp [c]; omega
  have hr2 : 6 * prob.system.gadgets.length + 1 ≤ c ∧
      c ≤ 6 * prob.system.gadgets.length + 2 * prob.system.edges.length := by
    dsimp [c]; omega
  have hxoAll : ∀ r, 2 * lo + 2 < r → r ≤ 2 * hi → ∃ o, xoverOrientOpt prob c r = some o ∧
      (o = .we_ns ∨ o = .ns_ew) := by
    intro r hr1 hr2'
    simp only [xoverOrientOpt_eq]
    have hrnz : r ≠ 0 := by omega
    have hbet : lo < (r - 1) / 2 ∧ (r - 1) / 2 < hi := by omega
    simp only [hrnz, ↓reduceIte, hnot1, hr2, and_self, hcdiv, hcmod]
    dsimp [lo, hi, e] at hbet
    simp only [hbet, and_self, ↓reduceIte]
    cases ((r - 1) % 2 == 1) <;> simp
  have hhiB : 2 * hi ≤ 2 * maxVertexBound prob := by dsimp only [hi, e] at hhiV ⊢; omega
  have wVert := vertCol_down prob hcC1 hhiB h2le
    (fun r hr1 hr2' => hvbAll r hr1 (Nat.le_of_lt hr2')) hxoAll s hx
  have wTap2 := tapTop_down prob hcC1 hloV hxoLo hwcLo s
  exact (((wBot.trans wTap1).trans wVert).trans wTap2).trans
    (topCol_to_railAnchor prob hloV hc1 (Nat.le_of_lt hcC) s hx)

private theorem edgeCol_up (prob : ReachProblem ℕ IncDecNZPZLoc) {m : ℕ}
    (hm : m < prob.system.edges.length)
    (hlt : min (prob.system.edges[m]?.getD (0, 0)).1 (prob.system.edges[m]?.getD (0, 0)).2 <
      max (prob.system.edges[m]?.getD (0, 0)).1 (prob.system.edges[m]?.getD (0, 0)).2)
    (s : List ℕ)
    (hx : ∀ b ∈ (compileToPlanar prob).boxes, 40 ≤ b.y →
      s[(compileToPlanar prob).boxes.idxOf b]? = some 0) :
    let L := compileToPlanar prob
    let e := prob.system.edges[m]?.getD (0, 0)
    SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (railAnchor (min e.1 e.2))⟩ ⟨s, L.ptId (railAnchor (max e.1 e.2))⟩ := by
  intro L e
  set lo := min e.1 e.2
  set hi := max e.1 e.2
  set c := 1 + 6 * prob.system.gadgets.length + 2 * m + 1
  have hlohi : lo < hi := hlt
  obtain ⟨hc1, hcC, hloV, hhiV, hxoHi, hwcHi, hxoLo, hwcLo, hvbAll⟩ :=
    edgeCol_props prob hm (b := 1) (by omega) hlt
  have hcC1 : c < planarColsMax prob + 1 := Nat.lt_succ_of_lt hcC
  have h2le : 2 * lo + 2 ≤ 2 * hi := by dsimp [lo, hi] at hlohi ⊢; omega
  have wTop := railAnchor_to_topCol prob hloV hc1 (Nat.le_of_lt hcC) s hx
  have wTap1 := tapTop_up prob hcC1 hloV hxoLo hwcLo s
  have hcdiv : (c - (1 + 6 * prob.system.gadgets.length)) / 2 = m := by dsimp [c]; omega
  have hcmod : (c - (1 + 6 * prob.system.gadgets.length)) % 2 = 1 := by dsimp [c]; omega
  have hnot1 : ¬ (1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length) := by dsimp [c]; omega
  have hr2 : 6 * prob.system.gadgets.length + 1 ≤ c ∧
      c ≤ 6 * prob.system.gadgets.length + 2 * prob.system.edges.length := by
    dsimp [c]; omega
  have hxoAll : ∀ r, 2 * lo + 2 < r → r ≤ 2 * hi → ∃ o, xoverOrientOpt prob c r = some o ∧
      (o = .sn_we ∨ o = .ew_sn) := by
    intro r hr1 hr2'
    simp only [xoverOrientOpt_eq]
    have hrnz : r ≠ 0 := by omega
    have hbet : lo < (r - 1) / 2 ∧ (r - 1) / 2 < hi := by omega
    simp only [hrnz, ↓reduceIte, hnot1, hr2, and_self, hcdiv, hcmod, Nat.one_ne_zero]
    dsimp [lo, hi, e] at hbet
    simp only [hbet, and_self, ↓reduceIte]
    cases ((r - 1) % 2 == 1) <;> simp
  have hhiB : 2 * hi ≤ 2 * maxVertexBound prob := by dsimp only [hi, e] at hhiV ⊢; omega
  have wVert := vertCol_up prob hcC1 hhiB h2le
    (fun r hr1 hr2' => hvbAll r hr1 (Nat.le_of_lt hr2')) hxoAll s hx
  have wTap2 := tapBot_up prob hcC1 hhiV hxoHi hwcHi
    (hvbAll (2 * hi) (by dsimp [lo, hi]; exact h2le) (le_refl _)) s
  exact (((wTop.trans wTap1).trans wVert).trans wTap2).trans
    (botCol_to_railAnchor prob hhiV hcC s hx)

private theorem lift_step (prob : ReachProblem ℕ IncDecNZPZLoc)
    {c₁ c₂ : SysConfig ℕ} (hstep : SystemStep incDecNZPZ prob.system c₁ c₂)
    (hlen : c₁.states.length = prob.system.gadgets.length) :
    let L := compileToPlanar prob
    let zeros := List.replicate (L.boxes.length - prob.system.gadgets.length) 0
    SysReaches incDecNZPZ L.toReachProblem.system
      ⟨c₁.states ++ zeros, L.ptId (railAnchor c₁.loc)⟩
      ⟨c₂.states ++ zeros, L.ptId (railAnchor c₂.loc)⟩ := by
  intro L zeros
  set s := c₁.states ++ zeros
  have hx : ∀ b ∈ L.boxes, 40 ≤ b.y → s[L.boxes.idxOf b]? = some 0 := by
    intro b hb hby
    have hidx : L.boxes.idxOf b < L.boxes.length := List.idxOf_lt_length_iff.2 hb
    have hge : prob.system.gadgets.length ≤ L.boxes.idxOf b := by
      by_contra hlt
      have hlt' : L.boxes.idxOf b < prob.system.gadgets.length := Nat.lt_of_not_ge hlt
      set idx := L.boxes.idxOf b
      have hmem : L.boxes[idx] = b := List.getElem_idxOf hidx
      have hget : L.boxes[idx]? = some b := by
        rw [List.getElem?_eq_getElem hidx, hmem]
      have hbox : L.boxes[idx]? =
          some (shiftBox (cellSize * (1 + 6 * idx)) 0
            (gadLocalBox (prob.system.gadgets[idx]?.getD ⟨0, fun _ => 0⟩).init)) := by
        simp only [L, compileToPlanar_eq]
        have hltMap : idx < ((List.range prob.system.gadgets.length).map fun k =>
            shiftBox (cellSize * (1 + 6 * k)) 0
              (gadLocalBox (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).init)).length := by
          simp only [List.length_map, List.length_range]; exact hlt'
        rw [List.getElem?_append_left hltMap, List.getElem?_eq_getElem hltMap]
        simp [hlt']
      rw [hget] at hbox
      have hyEq := congrArg PlanarBox.y (Option.some.inj hbox)
      simp only [shiftBox_eq, gadLocalBox_eq] at hyEq; omega
    dsimp [s, zeros]
    rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
    simp [show L.boxes.idxOf b - c₁.states.length < L.boxes.length - prob.system.gadgets.length
      by omega]
  cases hstep with
  | @wireFwd s₀ u v he =>
    obtain ⟨m, hm, heq⟩ := List.mem_iff_getElem.1 he
    set e := prob.system.edges[m]?.getD (0, 0)
    have heEq : e = prob.system.edges[m] := by dsimp [e]; simp [List.getElem?_eq_getElem hm]
    have huv : e = (u, v) := heEq.trans heq
    have hu : u = e.1 := (Prod.ext_iff.1 huv).1.symm
    have hv : v = e.2 := (Prod.ext_iff.1 huv).2.symm
    change SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (railAnchor u)⟩ ⟨s, L.ptId (railAnchor v)⟩
    rw [hu, hv]
    by_cases h12 : e.1 = e.2
    · rw [h12]; exact Relation.ReflTransGen.refl
    · by_cases hlt : e.1 < e.2
      · have hmin : min e.1 e.2 = e.1 := Nat.min_eq_left (Nat.le_of_lt hlt)
        have hmax : max e.1 e.2 = e.2 := Nat.max_eq_right (Nat.le_of_lt hlt)
        have hlt' : min (prob.system.edges[m]?.getD (0, 0)).1
            (prob.system.edges[m]?.getD (0, 0)).2 <
            max (prob.system.edges[m]?.getD (0, 0)).1
            (prob.system.edges[m]?.getD (0, 0)).2 := by
          dsimp [e] at hlt; omega
        have hup := edgeCol_up prob hm hlt' s hx
        change SysReaches incDecNZPZ L.toReachProblem.system
          ⟨s, L.ptId (railAnchor (min e.1 e.2))⟩
          ⟨s, L.ptId (railAnchor (max e.1 e.2))⟩ at hup
        rwa [hmin, hmax] at hup
      · have hgt : e.2 < e.1 := by omega
        have hmin : min e.1 e.2 = e.2 := Nat.min_eq_right (Nat.le_of_lt hgt)
        have hmax : max e.1 e.2 = e.1 := Nat.max_eq_left (Nat.le_of_lt hgt)
        have hlt' : min (prob.system.edges[m]?.getD (0, 0)).1
            (prob.system.edges[m]?.getD (0, 0)).2 <
            max (prob.system.edges[m]?.getD (0, 0)).1
            (prob.system.edges[m]?.getD (0, 0)).2 := by
          dsimp [e] at hgt; omega
        have hdn := edgeCol_down prob hm hlt' s hx
        change SysReaches incDecNZPZ L.toReachProblem.system
          ⟨s, L.ptId (railAnchor (max e.1 e.2))⟩
          ⟨s, L.ptId (railAnchor (min e.1 e.2))⟩ at hdn
        rwa [hmin, hmax] at hdn
  | @wireBwd s₀ u v he =>
    obtain ⟨m, hm, heq⟩ := List.mem_iff_getElem.1 he
    set e := prob.system.edges[m]?.getD (0, 0)
    have heEq : e = prob.system.edges[m] := by dsimp [e]; simp [List.getElem?_eq_getElem hm]
    have huv : e = (u, v) := heEq.trans heq
    have hu : u = e.1 := (Prod.ext_iff.1 huv).1.symm
    have hv : v = e.2 := (Prod.ext_iff.1 huv).2.symm
    change SysReaches incDecNZPZ L.toReachProblem.system
      ⟨s, L.ptId (railAnchor v)⟩ ⟨s, L.ptId (railAnchor u)⟩
    rw [hu, hv]
    by_cases h12 : e.1 = e.2
    · rw [h12]; exact Relation.ReflTransGen.refl
    · by_cases hlt : e.1 < e.2
      · have hmin : min e.1 e.2 = e.1 := Nat.min_eq_left (Nat.le_of_lt hlt)
        have hmax : max e.1 e.2 = e.2 := Nat.max_eq_right (Nat.le_of_lt hlt)
        have hlt' : min (prob.system.edges[m]?.getD (0, 0)).1
            (prob.system.edges[m]?.getD (0, 0)).2 <
            max (prob.system.edges[m]?.getD (0, 0)).1
            (prob.system.edges[m]?.getD (0, 0)).2 := by
          dsimp [e] at hlt; omega
        have hdn := edgeCol_down prob hm hlt' s hx
        change SysReaches incDecNZPZ L.toReachProblem.system
          ⟨s, L.ptId (railAnchor (max e.1 e.2))⟩
          ⟨s, L.ptId (railAnchor (min e.1 e.2))⟩ at hdn
        rwa [hmin, hmax] at hdn
      · have hgt : e.2 < e.1 := by omega
        have hmin : min e.1 e.2 = e.2 := Nat.min_eq_right (Nat.le_of_lt hgt)
        have hmax : max e.1 e.2 = e.1 := Nat.max_eq_left (Nat.le_of_lt hgt)
        have hlt' : min (prob.system.edges[m]?.getD (0, 0)).1
            (prob.system.edges[m]?.getD (0, 0)).2 <
            max (prob.system.edges[m]?.getD (0, 0)).1
            (prob.system.edges[m]?.getD (0, 0)).2 := by
          dsimp [e] at hgt; omega
        have hup := edgeCol_up prob hm hlt' s hx
        change SysReaches incDecNZPZ L.toReachProblem.system
          ⟨s, L.ptId (railAnchor (min e.1 e.2))⟩
          ⟨s, L.ptId (railAnchor (max e.1 e.2))⟩ at hup
        rwa [hmin, hmax] at hup
  | @gadget s₀ k g la lb q r hg hsq hG =>
    have hk : k < prob.system.gadgets.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hg; contradiction
    have hgk : prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩ = g := by simp [hg]
    set b := shiftBox (cellSize * (1 + 6 * k)) 0 (gadLocalBox g.init)
    have hbGet : L.boxes[k]? = some b := by
      simp only [L, compileToPlanar_eq, b]
      rw [List.getElem?_append_left (by simp [hk]), List.getElem?_map, List.getElem?_range hk]
      simp [hgk]
    have hDown : idxIsDown (idxOfPort la) = true := by cases hG <;> rfl
    have hUp : idxIsDown (idxOfPort lb) = false := by cases hG <;> rfl
    have wDown := gadCol_down prob hk (by cases la <;> decide) hDown s hx
    dsimp at wDown
    rw [hgk, portOfIdx_idxOfPort] at wDown
    have hsG : s[k]? = some q := by
      dsimp [s]; rw [List.getElem?_append_left (by dsimp at hlen; omega), hsq]
    have sGad := box_gadget_step L hbGet hsG hG
    have hFootIn : SystemStep incDecNZPZ L.toReachProblem.system
        ⟨s, L.ptId (cellSize * (1 + 6 * k + idxOfPort la) + 20, 39)⟩
        ⟨s, L.ptId (b.portPt la)⟩ := by
      have ha : (cellSize * (1 + 6 * k + idxOfPort la) + 20, 39) =
          shiftPt (cellSize * (1 + 6 * k)) 0 (40 * idxOfPort la + 20, 39) := by
        simp only [shiftPt_eq, cellSize_eq]; ext <;> omega
      have hmem : some ((40 * idxOfPort la + 20, 39),
          (gadLocalBox g.init).portPt la) ∈ gadExpectedEnds := by
        cases hG <;> simp [gadLocalBox_eq, PlanarBox.portPt_eq, idxOfPort_eq, gadExpectedEnds]
      obtain ⟨w₀, hw₀, hwe⟩ := wireEndsOf_mem_of_map gadLocalWires_ends hmem
      have hbPt : b.portPt la = shiftPt (cellSize * (1 + 6 * k)) 0
          ((gadLocalBox g.init).portPt la) := by
        dsimp [b]; rw [shiftBox_portPt]
      rw [ha, hbPt]
      exact wire_step_fwd L (mem_gadWires_compile hk hw₀)
        (wireEndsOf_shift (cellSize * (1 + 6 * k)) 0 w₀ hwe) s
    have hFootOut : SystemStep incDecNZPZ L.toReachProblem.system
        ⟨s.set k r, L.ptId (b.portPt lb)⟩
        ⟨s.set k r, L.ptId (cellSize * (1 + 6 * k + idxOfPort lb) + 20, 39)⟩ := by
      have hb' : (cellSize * (1 + 6 * k + idxOfPort lb) + 20, 39) =
          shiftPt (cellSize * (1 + 6 * k)) 0 (40 * idxOfPort lb + 20, 39) := by
        simp only [shiftPt_eq, cellSize_eq]; ext <;> omega
      have hmem : some ((gadLocalBox g.init).portPt lb,
          (40 * idxOfPort lb + 20, 39)) ∈ gadExpectedEnds := by
        cases hG <;> simp [gadLocalBox_eq, PlanarBox.portPt_eq, idxOfPort_eq, gadExpectedEnds]
      obtain ⟨w₀, hw₀, hwe⟩ := wireEndsOf_mem_of_map gadLocalWires_ends hmem
      have hbPt : b.portPt lb = shiftPt (cellSize * (1 + 6 * k)) 0
          ((gadLocalBox g.init).portPt lb) := by
        dsimp [b]; rw [shiftBox_portPt]
      rw [hb', hbPt]
      exact wire_step_fwd L (mem_gadWires_compile hk hw₀)
        (wireEndsOf_shift (cellSize * (1 + 6 * k)) 0 w₀ hwe) (s.set k r)
    have hx' : ∀ b' ∈ L.boxes, 40 ≤ b'.y → (s.set k r)[L.boxes.idxOf b']? = some 0 := by
      intro b' hb' hby'
      have hne : L.boxes.idxOf b' ≠ k := by
        intro heq
        have hidx' : L.boxes.idxOf b' < L.boxes.length := List.idxOf_lt_length_iff.2 hb'
        have hget' : L.boxes[L.boxes.idxOf b']? = some b' := by
          rw [List.getElem?_eq_getElem hidx', List.getElem_idxOf hidx']
        rw [heq, hbGet] at hget'
        have := Option.some.inj hget'
        subst this
        simp only [b, shiftBox_eq, gadLocalBox_eq] at hby'; omega
      rw [List.getElem?_set_ne hne.symm]
      exact hx b' hb' hby'
    have wUp := gadCol_up prob hk (by cases lb <;> decide) hUp (s.set k r) hx'
    rw [hgk, portOfIdx_idxOfPort] at wUp
    have hsEq : s.set k r = s₀.set k r ++ zeros := by
      dsimp [s]
      simp [List.set_append_left, show k < s₀.length from by dsimp at hlen; omega]
    rw [hsEq] at sGad hFootOut wUp
    exact (wDown.tail hFootIn |>.tail sGad |>.tail hFootOut).trans wUp

private theorem sysStep_preserves_length {G : Gadget ℕ IncDecNZPZLoc}
    {sys : System ℕ IncDecNZPZLoc} {c₁ c₂ : SysConfig ℕ} (h : SystemStep G sys c₁ c₂) :
    c₁.states.length = c₂.states.length := by
  cases h <;> simp

theorem compileToPlanar_complete (prob : ReachProblem ℕ IncDecNZPZLoc) :
    GadgetReach incDecNZPZ prob → PlanarIncDecNZPZReach (compileToPlanar prob) := by
  intro hreach
  refine ⟨compileToPlanar_isValid prob, ?_⟩
  let L := compileToPlanar prob
  let zeros := List.replicate (L.boxes.length - prob.system.gadgets.length) 0
  have hlenInit : (prob.system.gadgets.map (·.init)).length = prob.system.gadgets.length := by
    simp
  have hgen : ∀ cfg : SysConfig ℕ,
      SysReaches incDecNZPZ prob.system ⟨prob.system.gadgets.map (·.init), prob.start⟩ cfg →
      cfg.states.length = prob.system.gadgets.length ∧
      SysReaches incDecNZPZ L.toReachProblem.system
        ⟨(prob.system.gadgets.map (·.init)) ++ zeros, L.ptId (railAnchor prob.start)⟩
        ⟨cfg.states ++ zeros, L.ptId (railAnchor cfg.loc)⟩ := by
    intro cfg hcfg
    induction hcfg with
    | refl => exact ⟨hlenInit, Relation.ReflTransGen.refl⟩
    | @tail b c _ hbc ih =>
      refine ⟨(sysStep_preserves_length hbc).symm.trans ih.1, ?_⟩
      exact ih.2.trans (lift_step prob hbc ih.1)
  obtain ⟨sEnd, hReachOrig⟩ := hreach
  obtain ⟨_, hSim⟩ := hgen ⟨sEnd, prob.goal⟩ hReachOrig
  have hInitEq : L.toReachProblem.system.gadgets.map (·.init) =
      (prob.system.gadgets.map (·.init)) ++ zeros := by
    simp only [PlanarLayout.toReachProblem_eq, L, compileToPlanar_eq, zeros]
    rw [List.map_map, List.map_append, List.map_map]
    congr 1
    · refine List.ext_getElem (by simp) fun k hk _ => by
        have hk' : k < prob.system.gadgets.length := by simpa using hk
        simp [List.getElem?_eq_getElem hk', shiftBox_eq, gadLocalBox_eq]
    · set xBs := (List.range (planarColsMax prob + 1)).flatMap fun c =>
        (List.range (2 * maxVertexBound prob + 1)).flatMap fun r => xoverBoxesAt prob c r
      have hlenG : ((List.range prob.system.gadgets.length).map fun k =>
          shiftBox (cellSize * (1 + 6 * k)) 0
            (gadLocalBox (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).init)).length =
          prob.system.gadgets.length := by simp
      rw [List.length_append, hlenG, Nat.add_sub_cancel_left]
      refine List.eq_replicate_iff.2 ⟨by simp, fun y hy => ?_⟩
      rw [List.mem_map] at hy
      obtain ⟨b, hb, rfl⟩ := hy
      simp only [xBs, List.mem_flatMap, xoverBoxesAt_eq] at hb
      obtain ⟨c, _, r, _, hb'⟩ := hb
      cases hxo : xoverOrientOpt prob c r with
      | none => simp [hxo] at hb'
      | some o =>
        simp only [hxo, List.mem_map] at hb'
        obtain ⟨b₀, hb₀, rfl⟩ := hb'
        simp only [xoverLocalBoxes_eq, List.mem_cons, List.not_mem_nil, or_false] at hb₀
        rcases hb₀ with rfl | rfl <;> rfl
  refine ⟨sEnd ++ zeros, ?_⟩
  change SysReaches incDecNZPZ L.toReachProblem.system
    ⟨L.toReachProblem.system.gadgets.map (·.init), L.toReachProblem.start⟩
    ⟨sEnd ++ zeros, L.toReachProblem.goal⟩
  rw [hInitEq]
  exact by simpa [L, PlanarLayout.toReachProblem_eq, compileToPlanar_eq, railAnchor] using hSim

end PlanarCompleteness

end Papers.arxiv_2405_10546
