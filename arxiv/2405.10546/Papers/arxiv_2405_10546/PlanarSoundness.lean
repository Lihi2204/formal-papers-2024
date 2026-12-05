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

public import Papers.arxiv_2405_10546.PlanarCompleteness
public import Papers.arxiv_2405_10546.PlanarCompletenessEq

/-!
# Soundness of the Planar Layout Compiler (Theorem 2.4)

This module proves the backward (soundness) direction of `compileToPlanar`:
any reaching execution in `(compileToPlanar prob).toReachProblem` refines to a reaching
execution in `prob`, via an invariant tracking the internal state of all crossover gadgets and
prohibiting entry into dead ports of `D₂`. Combined with `compileToPlanar_complete`, this yields
`compileToPlanar_iff`.
-/

public section

namespace Papers.arxiv_2405_10546

section PlanarSoundness

/-! ### Simulation Invariant and Abstract Location Map -/

/-- Points strictly inside the switch-core `(17,17) - (19,20) - (22,17)` and
`(19,22) - (19,20) - (19,18)` of crossover cell `(c, r)`, where `bX` may hold state `1`. -/
@[expose] def isXoverInner (c r : ℕ) (pt : ℕ × ℕ) : Bool :=
  (pt.1 / cellSize == c) && (pt.2 / cellSize == r) &&
    ((pt.1 % cellSize, pt.2 % cellSize) ∈
      [(17, 17), (19, 22), (19, 20), (22, 17), (19, 18)])

/-- Dead-port coordinates (`incIn/incOut/decNZIn/decNZOut` on `D₂`) inside a `40 × 40` cell. -/
@[expose] def isDeadD2Local (p : ℕ × ℕ) : Bool :=
  p ∈ [(17, 24), (17, 26), (22, 26), (22, 24)]

/-- Invariant on machine state vector `s` and physical grid point `pt`:
1. `s.length = L.boxes.length`,
2. `pt` never lies on a dead `D₂` port,
3. Every crossover `D₂` box is at state `0`,
4. Every crossover `X` box is at state `0`, or `∈ {0, 1}` if `pt` is inside its inner switch. -/
@[expose] def boxInv (prob : ReachProblem ℕ IncDecNZPZLoc) (s : List ℕ) (pt : ℕ × ℕ) : Prop :=
  let L := compileToPlanar prob
  s.length = L.boxes.length ∧
  isDeadD2Local (pt.1 % cellSize, pt.2 % cellSize) = false ∧
  ∀ c r o, c < planarColsMax prob + 1 → r < 2 * maxVertexBound prob + 1 →
    xoverOrientOpt prob c r = some o →
    s[L.boxes.idxOf (shiftBox (cellSize * c) (cellSize * r) ⟨17, 22, 0⟩)]? = some 0 ∧
    (s[L.boxes.idxOf (shiftBox (cellSize * c) (cellSize * r) ⟨17, 13, 0⟩)]? = some 0 ∨
      (isXoverInner c r pt = true ∧
        s[L.boxes.idxOf (shiftBox (cellSize * c) (cellSize * r) ⟨17, 13, 0⟩)]? = some 1))

/-- Whether track 1 (`bX` track) is the horizontal rail track in orientation `o`. -/
@[expose] def horizIsTrack1 : XoverOrient → Bool
  | .we_ns => true
  | .ew_sn => true
  | .ns_ew => false
  | .sn_we => false

/-- Vertex carried by vertical channel column `c` above its bottom tap cell. -/
@[expose] def vertChannelVertex (prob : ReachProblem ℕ IncDecNZPZLoc) (c : ℕ) : ℕ :=
  let K := prob.system.gadgets.length
  let E := prob.system.edges.length
  if 1 ≤ c ∧ c ≤ 6 * K then
    (prob.system.gadgets[(c - 1) / 6]?.getD ⟨0, fun _ => 0⟩).port (portOfIdx ((c - 1) % 6))
  else if 6 * K + 1 ≤ c ∧ c ≤ 6 * K + 2 * E then
    let e := prob.system.edges[(c - (1 + 6 * K)) / 2]?.getD (0, 0)
    max e.1 e.2
  else 0

/-- Abstract vertex in `prob` represented by physical point `pt` at state `s`. -/
@[expose] def absLoc (prob : ReachProblem ℕ IncDecNZPZLoc) (pt : ℕ × ℕ) (s : List ℕ) : ℕ :=
  let L := compileToPlanar prob
  if pt.2 < cellSize then
    let k := (pt.1 - cellSize) / (6 * cellSize)
    let lx := pt.1 - cellSize * (1 + 6 * k)
    let g := prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩
    if (lx, pt.2) = (20, 39) ∨ (lx, pt.2) = (100, 17) then g.port .incIn
    else if (lx, pt.2) = (100, 19) ∨ (lx, pt.2) = (60, 39) then g.port .incOut
    else if (lx, pt.2) = (100, 39) ∨ (lx, pt.2) = (102, 20) then g.port .pzIn
    else if (lx, pt.2) = (140, 39) ∨ (lx, pt.2) = (105, 19) then g.port .decNZIn
    else if (lx, pt.2) = (105, 17) ∨ (lx, pt.2) = (180, 39) then g.port .decNZOut
    else if (lx, pt.2) = (102, 15) ∨ (lx, pt.2) = (220, 39) then g.port .pzOut
    else 0
  else
    let c := pt.1 / cellSize
    let r := pt.2 / cellSize
    let vRail := (r - 1) / 2
    let vVert := vertChannelVertex prob c
    match xoverOrientOpt prob c r with
    | none => vRail
    | some o =>
      let t1 := if horizIsTrack1 o then vRail else vVert
      let t2 := if horizIsTrack1 o then vVert else vRail
      let lx := pt.1 % cellSize
      let ly := pt.2 % cellSize
      if (lx, ly) = (0, 20) ∨ (lx, ly) = (39, 20) then vRail
      else if (lx, ly) = (20, 0) ∨ (lx, ly) = (20, 39) then vVert
      else if (lx, ly) = (17, 15) ∨ (lx, ly) = (22, 15) then t1
      else if (lx, ly) = (19, 27) ∨ (lx, ly) = (19, 13) then t2
      else if s[L.boxes.idxOf (shiftBox (cellSize * c) (cellSize * r) ⟨17, 13, 0⟩)]? == some 1
        then t1 else t2

/-! ### Structural Helper Lemmas -/

private theorem disjoint_refl_false (b : PlanarBox) : b.disjoint b = false := by
  simp only [PlanarBox.disjoint_eq]
  simp only [decide_eq_false_iff_not]
  omega

private theorem allBoxPairs_nodup : ∀ bs : List PlanarBox, allBoxPairs bs = true → bs.Nodup
  | [], _ => List.nodup_nil
  | b :: bs, h => by
    simp only [allBoxPairs, Bool.and_eq_true, List.all_eq_true] at h
    refine List.nodup_cons.2 ⟨fun hb => ?_, allBoxPairs_nodup bs h.2⟩
    have := h.1 b hb
    rw [disjoint_refl_false] at this
    contradiction

private theorem boxes_nodup (prob : ReachProblem ℕ IncDecNZPZLoc) :
    (compileToPlanar prob).boxes.Nodup := by
  have hv := compileToPlanar_isValid prob
  simp only [PlanarLayout.isValid_eq] at hv
  simp only [Bool.and_eq_true] at hv
  exact allBoxPairs_nodup _ hv.1.1.1.1

private theorem box_eq_of_getElem? (prob : ReachProblem ℕ IncDecNZPZLoc)
    {idx : ℕ} {b : PlanarBox} (hb : (compileToPlanar prob).boxes[idx]? = some b) :
    b ∈ (compileToPlanar prob).boxes ∧ idx = (compileToPlanar prob).boxes.idxOf b := by
  have hmem : b ∈ (compileToPlanar prob).boxes := List.mem_of_getElem? hb
  have hlt : idx < (compileToPlanar prob).boxes.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hb; contradiction
  have hget : (compileToPlanar prob).boxes[idx] = b := by
    have := List.getElem?_eq_getElem hlt
    rw [hb] at this
    exact (Option.some.inj this).symm
  exact ⟨hmem, (List.Nodup.getElem_inj_iff (boxes_nodup prob)).1
    (hget.trans (List.getElem_idxOf (List.idxOf_lt_length_iff.2 hmem)).symm)⟩

private theorem gBoxes_length (prob : ReachProblem ℕ IncDecNZPZLoc) :
    ((List.range prob.system.gadgets.length).map fun k =>
      shiftBox (cellSize * (1 + 6 * k)) 0
        (gadLocalBox (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).init)).length =
      prob.system.gadgets.length := by
  simp only [List.length_map, List.length_range]

private theorem boxes_lt_K_y (prob : ReachProblem ℕ IncDecNZPZLoc) {k : ℕ} {b : PlanarBox}
    (hk : k < prob.system.gadgets.length) (hb : (compileToPlanar prob).boxes[k]? = some b) :
    b.y = 15 := by
  simp only [compileToPlanar_eq] at hb
  have hkMap : k < ((List.range prob.system.gadgets.length).map fun i =>
      shiftBox (cellSize * (1 + 6 * i)) 0
        (gadLocalBox (prob.system.gadgets[i]?.getD ⟨0, fun _ => 0⟩).init)).length := by
    rw [gBoxes_length]; exact hk
  rw [List.getElem?_append_left hkMap, List.getElem?_eq_getElem hkMap] at hb
  simp only [List.getElem_map, List.getElem_range, Option.some.injEq] at hb
  rw [← hb]; rfl

private theorem boxes_lt_K_eq (prob : ReachProblem ℕ IncDecNZPZLoc) {k : ℕ} {b : PlanarBox}
    (hk : k < prob.system.gadgets.length) (hb : (compileToPlanar prob).boxes[k]? = some b) :
    b = shiftBox (cellSize * (1 + 6 * k)) 0
      (gadLocalBox (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).init) := by
  simp only [compileToPlanar_eq] at hb
  have hkMap : k < ((List.range prob.system.gadgets.length).map fun i =>
      shiftBox (cellSize * (1 + 6 * i)) 0
        (gadLocalBox (prob.system.gadgets[i]?.getD ⟨0, fun _ => 0⟩).init)).length := by
    rw [gBoxes_length]; exact hk
  rw [List.getElem?_append_left hkMap, List.getElem?_eq_getElem hkMap] at hb
  simp only [List.getElem_map, List.getElem_range, Option.some.injEq] at hb
  exact hb.symm

private theorem boxes_ge_K_mem_xover (prob : ReachProblem ℕ IncDecNZPZLoc)
    {idx : ℕ} {b : PlanarBox} (hb : (compileToPlanar prob).boxes[idx]? = some b)
    (hge : prob.system.gadgets.length ≤ idx) :
    ∃ c r o, c < planarColsMax prob + 1 ∧ r < 2 * maxVertexBound prob + 1 ∧
      xoverOrientOpt prob c r = some o ∧
      (b = shiftBox (cellSize * c) (cellSize * r) ⟨17, 13, 0⟩ ∨
       b = shiftBox (cellSize * c) (cellSize * r) ⟨17, 22, 0⟩) := by
  simp only [compileToPlanar_eq] at hb
  rw [List.getElem?_append_right (by rw [gBoxes_length]; exact hge)] at hb
  have hxmem : b ∈ (List.range (planarColsMax prob + 1)).flatMap fun c =>
      (List.range (2 * maxVertexBound prob + 1)).flatMap fun r => xoverBoxesAt prob c r :=
    List.mem_of_getElem? hb
  simp only [List.mem_flatMap, List.mem_range, xoverBoxesAt_eq] at hxmem
  obtain ⟨c, hc, r, hr, hbm⟩ := hxmem
  cases hxo : xoverOrientOpt prob c r with
  | none => simp [hxo] at hbm
  | some o =>
    simp only [hxo, List.mem_map, xoverLocalBoxes_eq, List.mem_cons, List.not_mem_nil,
      or_false] at hbm
    obtain ⟨b₀, rfl | rfl, rfl⟩ := hbm
    · exact ⟨c, r, o, hc, hr, hxo, Or.inl rfl⟩
    · exact ⟨c, r, o, hc, hr, hxo, Or.inr rfl⟩

private theorem xoverOrientOpt_row_pos {prob : ReachProblem ℕ IncDecNZPZLoc} {c r : ℕ}
    {o : XoverOrient} (hxo : xoverOrientOpt prob c r = some o) : 1 ≤ r := by
  by_contra h
  have hr0 : r = 0 := by omega
  subst hr0
  simp only [xoverOrientOpt_eq] at hxo
  simp at hxo

private theorem idxOf_shiftBox_ne (prob : ReachProblem ℕ IncDecNZPZLoc)
    {c₁ r₁ c₂ r₂ : ℕ} {o₁ o₂ : XoverOrient} {b₁ b₂ : PlanarBox}
    (hc1 : c₁ < planarColsMax prob + 1) (hr1 : r₁ < 2 * maxVertexBound prob + 1)
    (hxo1 : xoverOrientOpt prob c₁ r₁ = some o₁)
    (hc2 : c₂ < planarColsMax prob + 1) (hr2 : r₂ < 2 * maxVertexBound prob + 1)
    (hxo2 : xoverOrientOpt prob c₂ r₂ = some o₂)
    (hb1 : b₁ ∈ xoverLocalBoxes) (hb2 : b₂ ∈ xoverLocalBoxes)
    (hdiff : c₁ ≠ c₂ ∨ r₁ ≠ r₂ ∨ b₁ ≠ b₂) :
    let L := compileToPlanar prob
    L.boxes.idxOf (shiftBox (cellSize * c₁) (cellSize * r₁) b₁) ≠
      L.boxes.idxOf (shiftBox (cellSize * c₂) (cellSize * r₂) b₂) := by
  intro L heq
  have hm1 := mem_xoverBox_compile hc1 hr1 hxo1 hb1
  have hm2 := mem_xoverBox_compile hc2 hr2 hxo2 hb2
  have i1 := L.boxes.idxOf_lt_length_iff.2 hm1
  have i2 := L.boxes.idxOf_lt_length_iff.2 hm2
  have h1 : L.boxes[L.boxes.idxOf (shiftBox (cellSize * c₁) (cellSize * r₁) b₁)]? =
      some (shiftBox (cellSize * c₁) (cellSize * r₁) b₁) := by
    rw [List.getElem?_eq_getElem i1, List.getElem_idxOf i1]
  have h2 : L.boxes[L.boxes.idxOf (shiftBox (cellSize * c₂) (cellSize * r₂) b₂)]? =
      some (shiftBox (cellSize * c₂) (cellSize * r₂) b₂) := by
    rw [List.getElem?_eq_getElem i2, List.getElem_idxOf i2]
  rw [heq] at h1
  have hboxEq : shiftBox (cellSize * c₁) (cellSize * r₁) b₁ =
      shiftBox (cellSize * c₂) (cellSize * r₂) b₂ := Option.some.inj (h1.symm.trans h2)
  obtain ⟨hx1, _, hy1, _⟩ := xoverLocal_boxes_bounds b₁ hb1
  obtain ⟨hx2, _, hy2, _⟩ := xoverLocal_boxes_bounds b₂ hb2
  have hxEq := congrArg PlanarBox.x hboxEq
  have hyEq := congrArg PlanarBox.y hboxEq
  simp only [shiftBox_eq, cellSize_eq] at hxEq hyEq
  have hceq : c₁ = c₂ := by omega
  have hreq : r₁ = r₂ := by omega
  subst hceq; subst hreq
  simp only [xoverLocalBoxes_eq, List.mem_cons, List.not_mem_nil, or_false] at hb1 hb2
  have hbeq : b₁ = b₂ := by
    rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl <;> first | rfl | (simp at hyEq)
  exact absurd hbeq (by simpa using hdiff)

private theorem gadLocalBox_idx_ne (prob : ReachProblem ℕ IncDecNZPZLoc)
    {k : ℕ} (hk : k < prob.system.gadgets.length) {c r : ℕ} {o : XoverOrient} {b₀ : PlanarBox}
    (hc : c < planarColsMax prob + 1) (hr : r < 2 * maxVertexBound prob + 1)
    (hxo : xoverOrientOpt prob c r = some o) (hb₀ : b₀ ∈ xoverLocalBoxes) :
    let L := compileToPlanar prob
    L.boxes.idxOf (shiftBox (cellSize * c) (cellSize * r) b₀) ≠ k := by
  intro L heq
  have hr1 : 1 ≤ r := xoverOrientOpt_row_pos hxo
  have hlenK : k < L.boxes.length := by
    simp only [L, compileToPlanar_eq]; rw [List.length_append, gBoxes_length]; omega
  have hbKGet : L.boxes[k]? = some L.boxes[k] := List.getElem?_eq_getElem hlenK
  have hbKy := boxes_lt_K_y prob hk hbKGet
  have hidx := L.boxes.idxOf_lt_length_iff.2 (mem_xoverBox_compile hc hr hxo hb₀)
  have hbXGet : L.boxes[L.boxes.idxOf (shiftBox (cellSize * c) (cellSize * r) b₀)]? =
      some (shiftBox (cellSize * c) (cellSize * r) b₀) := by
    rw [List.getElem?_eq_getElem hidx, List.getElem_idxOf hidx]
  rw [heq, hbKGet] at hbXGet
  have := congrArg PlanarBox.y (Option.some.inj hbXGet)
  obtain ⟨_, _, hy0, _⟩ := xoverLocal_boxes_bounds b₀ hb₀
  simp only [shiftBox_eq, cellSize_eq] at this; omega

/-! ### Wire Decomposition and Refinement -/

private theorem wire_cases (prob : ReachProblem ℕ IncDecNZPZLoc)
    {w : List (ℕ × ℕ)} (hw : w ∈ (compileToPlanar prob).wires)
    {a b : ℕ × ℕ} (hab : wireEndsOf w = some (a, b)) :
    (∃ k < prob.system.gadgets.length, ∃ a₀ b₀, some (a₀, b₀) ∈ gadExpectedEnds ∧
      a = shiftPt (cellSize * (1 + 6 * k)) 0 a₀ ∧
      b = shiftPt (cellSize * (1 + 6 * k)) 0 b₀) ∨
    (∃ c r o a₀ b₀, c < planarColsMax prob + 1 ∧ r < 2 * maxVertexBound prob + 1 ∧
      xoverOrientOpt prob c r = some o ∧ some (a₀, b₀) ∈ xoverExpectedEnds o ∧
      a = shiftPt (cellSize * c) (cellSize * r) a₀ ∧
      b = shiftPt (cellSize * c) (cellSize * r) b₀) ∨
    (∃ c r wk a₀ b₀, c < planarColsMax prob + 1 ∧ r < 2 * maxVertexBound prob + 1 ∧
      xoverOrientOpt prob c r = none ∧ wireCellOpt prob c r = some wk ∧
      some (a₀, b₀) ∈ wireCellExpectedEnds wk ∧
      a = shiftPt (cellSize * c) (cellSize * r) a₀ ∧
      b = shiftPt (cellSize * c) (cellSize * r) b₀) ∨
    (∃ c r, c < planarColsMax prob ∧ 1 ≤ r ∧ r < 2 * maxVertexBound prob + 1 ∧
      a = (cellSize * c + 39, cellSize * r + 20) ∧
      b = (cellSize * (c + 1), cellSize * r + 20)) ∨
    (∃ c r, c < planarColsMax prob + 1 ∧ r < 2 * maxVertexBound prob ∧
      hasVertBridge prob c r = true ∧
      a = (cellSize * c + 20, cellSize * r + 39) ∧
      b = (cellSize * c + 20, cellSize * (r + 1))) := by
  simp only [compileToPlanar_eq] at hw
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hw
  rcases hw with ((⟨k, hk, hw'⟩ | ⟨c, hc, r, hr, hw'⟩) | ⟨r, hr, hw'⟩) | ⟨c, hc, hw'⟩
  · rw [List.mem_map] at hw'
    obtain ⟨w₀, hw₀, rfl⟩ := hw'
    cases hwe : wireEndsOf w₀ with
    | none =>
      have hn : wireEndsOf w₀ ∈ gadExpectedEnds := by
        rw [← gadLocalWires_ends, List.mem_map]; exact ⟨w₀, hw₀, rfl⟩
      rw [hwe] at hn
      simp [gadExpectedEnds_eq] at hn
    | some p =>
      rw [wireEndsOf_shift _ _ _ hwe] at hab
      simp only [Option.some.injEq, Prod.mk.injEq] at hab
      have hm : some (p.1, p.2) ∈ gadExpectedEnds := by
        rw [← gadLocalWires_ends, List.mem_map]; exact ⟨w₀, hw₀, hwe⟩
      exact Or.inl ⟨k, hk, p.1, p.2, hm, hab.1.symm, hab.2.symm⟩
  · simp only [cellWiresAt_eq] at hw'
    cases hxo : xoverOrientOpt prob c r with
    | some o =>
      simp only [hxo, List.mem_map] at hw'
      obtain ⟨w₀, hw₀, rfl⟩ := hw'
      cases hwe : wireEndsOf w₀ with
      | none =>
        have hn : wireEndsOf w₀ ∈ xoverExpectedEnds o := by
          rw [← xoverLocalWires_ends o, List.mem_map]; exact ⟨w₀, hw₀, rfl⟩
        rw [hwe] at hn
        simp only [xoverExpectedEnds_eq] at hn; simp at hn
      | some p =>
        rw [wireEndsOf_shift _ _ _ hwe] at hab
        simp only [Option.some.injEq, Prod.mk.injEq] at hab
        have hm : some (p.1, p.2) ∈ xoverExpectedEnds o := by
          rw [← xoverLocalWires_ends o, List.mem_map]; exact ⟨w₀, hw₀, hwe⟩
        exact Or.inr (Or.inl ⟨c, r, o, p.1, p.2, hc, hr, hxo, hm, hab.1.symm, hab.2.symm⟩)
    | none =>
      simp only [hxo] at hw'
      cases hwc : wireCellOpt prob c r with
      | none => simp [hwc] at hw'
      | some wk =>
        simp only [hwc, List.mem_map] at hw'
        obtain ⟨w₀, hw₀, rfl⟩ := hw'
        cases hwe : wireEndsOf w₀ with
        | none =>
          have hn : wireEndsOf w₀ ∈ wireCellExpectedEnds wk := by
            rw [← wireCellLocalWires_ends wk, List.mem_map]; exact ⟨w₀, hw₀, rfl⟩
          rw [hwe] at hn
          cases wk <;> simp [wireCellExpectedEnds_eq] at hn
        | some p =>
          rw [wireEndsOf_shift _ _ _ hwe] at hab
          simp only [Option.some.injEq, Prod.mk.injEq] at hab
          have hm : some (p.1, p.2) ∈ wireCellExpectedEnds wk := by
            rw [← wireCellLocalWires_ends wk, List.mem_map]; exact ⟨w₀, hw₀, hwe⟩
          exact Or.inr (Or.inr (Or.inl
            ⟨c, r, wk, p.1, p.2, hc, hr, hxo, hwc, hm, hab.1.symm, hab.2.symm⟩))
  · by_cases hr0 : r = 0
    · simp [hr0] at hw'
    · simp only [hr0, ↓reduceIte, List.mem_map, List.mem_range] at hw'
      obtain ⟨c, hc, rfl⟩ := hw'
      simp only [wireEndsOf_eq, List.head?_cons, List.length_cons, List.length_nil, Nat.reduceAdd,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hab
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, r, hc, by omega, hr, hab.1.symm, hab.2.symm⟩)))
  · simp only [List.mem_map, List.mem_filter, List.mem_range] at hw'
    obtain ⟨r, ⟨hr, hvb⟩, rfl⟩ := hw'
    simp only [wireEndsOf_eq, List.head?_cons, List.length_cons, List.length_nil, Nat.reduceAdd,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hab
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, r, hc, hr, hvb, hab.1.symm, hab.2.symm⟩)))

private theorem xoverExpectedEnds_ok (o : XoverOrient) :
    (xoverExpectedEnds o).all (fun e => match e with
      | some (p, q) => decide (p.1 ≤ 39 ∧ p.2 ≤ 39 ∧ q.1 ≤ 39 ∧ q.2 ≤ 39 ∧
          isDeadD2Local p = false ∧ isDeadD2Local q = false ∧
          ((p ∈ [(17, 17), (19, 22), (19, 20), (22, 17), (19, 18)]) ↔
           (q ∈ [(17, 17), (19, 22), (19, 20), (22, 17), (19, 18)])))
      | none => true) = true := by
  cases o <;> decide +kernel

private theorem wireCellExpectedEnds_ok (wk : WireCellKind) :
    (wireCellExpectedEnds wk).all (fun e => match e with
      | some (p, q) => decide (p.1 ≤ 39 ∧ p.2 ≤ 39 ∧ q.1 ≤ 39 ∧ q.2 ≤ 39 ∧
          isDeadD2Local p = false ∧ isDeadD2Local q = false)
      | none => true) = true := by
  cases wk <;> decide +kernel

private theorem gadExpectedEnds_ok :
    gadExpectedEnds.all (fun e => match e with
      | some (p, q) => decide (p.2 < 40 ∧ q.2 < 40)
      | none => true) = true := by
  decide +kernel

private theorem wire_preserves_not_dead (prob : ReachProblem ℕ IncDecNZPZLoc)
    {w : List (ℕ × ℕ)} (hw : w ∈ (compileToPlanar prob).wires)
    {a b : ℕ × ℕ} (hab : wireEndsOf w = some (a, b)) :
    isDeadD2Local (a.1 % cellSize, a.2 % cellSize) = false ∧
    isDeadD2Local (b.1 % cellSize, b.2 % cellSize) = false := by
  rcases wire_cases prob hw hab with
    ⟨k, _, a₀, b₀, hm, rfl, rfl⟩ | ⟨c, r, o, a₀, b₀, _, _, _, hm, rfl, rfl⟩ |
    ⟨c, r, wk, a₀, b₀, _, _, _, _, hm, rfl, rfl⟩ | ⟨c, r, _, _, _, rfl, rfl⟩ |
    ⟨c, r, _, _, _, rfl, rfl⟩
  · have h : ∀ p q, some (p, q) ∈ gadExpectedEnds →
        isDeadD2Local ((cellSize * (1 + 6 * k) + p.1) % cellSize, p.2 % cellSize) = false ∧
        isDeadD2Local ((cellSize * (1 + 6 * k) + q.1) % cellSize, q.2 % cellSize) = false := by
      intro p q hpq
      simp only [gadExpectedEnds_eq, List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq,
        Prod.mk.injEq] at hpq
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ <;> simp only [isDeadD2Local, cellSize_eq] <;>
        simp [Nat.add_mod, Nat.mul_mod_right]
    simpa [shiftPt_eq] using h a₀ b₀ hm
  · have h := List.all_eq_true.1 (xoverExpectedEnds_ok o) _ hm
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨hp1, hp2, hq1, hq2, hd1, hd2, _⟩
    simp only [shiftPt_eq, cellSize_eq]
    simp only [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨hd1, hd2⟩
  · have h := List.all_eq_true.1 (wireCellExpectedEnds_ok wk) _ hm
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨hp1, hp2, hq1, hq2, hd1, hd2⟩
    simp only [shiftPt_eq, cellSize_eq]
    simp only [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨hd1, hd2⟩
  · simp only [isDeadD2Local, cellSize_eq]
    simp only [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
    decide
  · simp only [isDeadD2Local, cellSize_eq]
    simp only [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
    decide

private theorem wire_isXoverInner_eq (prob : ReachProblem ℕ IncDecNZPZLoc)
    {w : List (ℕ × ℕ)} (hw : w ∈ (compileToPlanar prob).wires)
    {a b : ℕ × ℕ} (hab : wireEndsOf w = some (a, b))
    {c₀ r₀ : ℕ} {o₀ : XoverOrient} (hxo₀ : xoverOrientOpt prob c₀ r₀ = some o₀) :
    isXoverInner c₀ r₀ a = isXoverInner c₀ r₀ b := by
  have hr₀ : 1 ≤ r₀ := xoverOrientOpt_row_pos hxo₀
  rcases wire_cases prob hw hab with
    ⟨k, _, a₀, b₀, hm, rfl, rfl⟩ | ⟨c, r, o, a₀, b₀, _, _, hxo, hm, rfl, rfl⟩ |
    ⟨c, r, wk, a₀, b₀, _, _, hxo, _, hm, rfl, rfl⟩ | ⟨c, r, _, _, _, rfl, rfl⟩ |
    ⟨c, r, _, _, _, rfl, rfl⟩
  · have h := List.all_eq_true.1 gadExpectedEnds_ok _ hm
    simp only [decide_eq_true_eq] at h
    simp only [isXoverInner, shiftPt_eq, cellSize_eq]
    have ha' : a₀.2 / 40 = 0 := Nat.div_eq_of_lt h.1
    have hb' : b₀.2 / 40 = 0 := Nat.div_eq_of_lt h.2
    have hne : (0 == r₀) = false := beq_false_of_ne (by omega)
    simp [ha', hb', hne]
  · have h := List.all_eq_true.1 (xoverExpectedEnds_ok o) _ hm
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨hp1, hp2, hq1, hq2, _, _, heqIn⟩
    simp only [isXoverInner, shiftPt_eq, cellSize_eq]
    have hx1 : (40 * c + a₀.1) / 40 = c := by omega
    have hy1 : (40 * r + a₀.2) / 40 = r := by omega
    have hx2 : (40 * c + b₀.1) / 40 = c := by omega
    have hy2 : (40 * r + b₀.2) / 40 = r := by omega
    have mx1 : (40 * c + a₀.1) % 40 = a₀.1 := by omega
    have my1 : (40 * r + a₀.2) % 40 = a₀.2 := by omega
    have mx2 : (40 * c + b₀.1) % 40 = b₀.1 := by omega
    have my2 : (40 * r + b₀.2) % 40 = b₀.2 := by omega
    simp only [hx1, hy1, hx2, hy2, mx1, my1, mx2, my2]
    simp [heqIn]
  · have h := List.all_eq_true.1 (wireCellExpectedEnds_ok wk) _ hm
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨hp1, hp2, hq1, hq2, _⟩
    have hne : ¬ (c = c₀ ∧ r = r₀) := fun ⟨hc, hr⟩ => by subst hc hr; simp [hxo] at hxo₀
    simp only [isXoverInner, shiftPt_eq, cellSize_eq]
    have hx1 : (40 * c + a₀.1) / 40 = c := by omega
    have hy1 : (40 * r + a₀.2) / 40 = r := by omega
    have hx2 : (40 * c + b₀.1) / 40 = c := by omega
    have hy2 : (40 * r + b₀.2) / 40 = r := by omega
    have hff : ((c == c₀) && (r == r₀)) = false := by
      cases hc : (c == c₀) <;> cases hr : (r == r₀) <;> simp_all
    simp only [hx1, hy1, hx2, hy2, hff, Bool.false_and]
  · simp only [isXoverInner, cellSize_eq]
    have mx1 : (40 * c + 39) % 40 = 39 := by omega
    have mx2 : 40 * (c + 1) % 40 = 0 := by omega
    simp [mx1, mx2]
  · simp only [isXoverInner, cellSize_eq]
    have mx : (40 * c + 20) % 40 = 20 := by omega
    have my1 : (40 * r + 39) % 40 = 39 := by omega
    have my2 : 40 * (r + 1) % 40 = 0 := by omega
    simp [mx, my1, my2]

private theorem wire_preserves_boxInv_sym (prob : ReachProblem ℕ IncDecNZPZLoc)
    {w : List (ℕ × ℕ)} (hw : w ∈ (compileToPlanar prob).wires)
    {a b : ℕ × ℕ} (hab : wireEndsOf w = some (a, b))
    {s : List ℕ} (hinv : boxInv prob s a) :
    boxInv prob s b := by
  refine ⟨hinv.1, (wire_preserves_not_dead prob hw hab).2, fun c r o hc hr hxo => ?_⟩
  have h := hinv.2.2 c r o hc hr hxo
  refine ⟨h.1, ?_⟩
  rcases h.2 with h0 | ⟨hIn, h1⟩
  · exact Or.inl h0
  · rw [wire_isXoverInner_eq prob hw hab hxo] at hIn
    exact Or.inr ⟨hIn, h1⟩

private theorem wire_preserves_boxInv_rev (prob : ReachProblem ℕ IncDecNZPZLoc)
    {w : List (ℕ × ℕ)} (hw : w ∈ (compileToPlanar prob).wires)
    {a b : ℕ × ℕ} (hab : wireEndsOf w = some (a, b))
    {s : List ℕ} (hinv : boxInv prob s b) :
    boxInv prob s a := by
  refine ⟨hinv.1, (wire_preserves_not_dead prob hw hab).1, fun c r o hc hr hxo => ?_⟩
  have h := hinv.2.2 c r o hc hr hxo
  refine ⟨h.1, ?_⟩
  rcases h.2 with h0 | ⟨hIn, h1⟩
  · exact Or.inl h0
  · rw [← wire_isXoverInner_eq prob hw hab hxo] at hIn
    exact Or.inr ⟨hIn, h1⟩

private theorem absLoc_gad_pt (prob : ReachProblem ℕ IncDecNZPZLoc) (k x y : ℕ) (s : List ℕ)
    (hx1 : 20 ≤ x) (hx2 : x ≤ 220) (hy : y < 40) :
    absLoc prob (cellSize * (1 + 6 * k) + x, y) s =
      let g := prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩
      if (x, y) = (20, 39) ∨ (x, y) = (100, 17) then g.port .incIn
      else if (x, y) = (100, 19) ∨ (x, y) = (60, 39) then g.port .incOut
      else if (x, y) = (100, 39) ∨ (x, y) = (102, 20) then g.port .pzIn
      else if (x, y) = (140, 39) ∨ (x, y) = (105, 19) then g.port .decNZIn
      else if (x, y) = (105, 17) ∨ (x, y) = (180, 39) then g.port .decNZOut
      else if (x, y) = (102, 15) ∨ (x, y) = (220, 39) then g.port .pzOut
      else 0 := by
  simp only [absLoc, cellSize_eq]
  have hkDiv : (40 * (1 + 6 * k) + x - 40) / 240 = k := by omega
  have hkRem : 40 * (1 + 6 * k) + x - 40 * (1 + 6 * k) = x := by omega
  simp only [hy, ↓reduceIte, hkDiv, hkRem]

private theorem absLoc_cell_pt (prob : ReachProblem ℕ IncDecNZPZLoc) (c r lx ly : ℕ)
    (s : List ℕ) (hr : 1 ≤ r) (hlx : lx < 40) (hly : ly < 40) :
    absLoc prob (cellSize * c + lx, cellSize * r + ly) s =
      match xoverOrientOpt prob c r with
      | none => (r - 1) / 2
      | some o =>
        let t1 := if horizIsTrack1 o then (r - 1) / 2 else vertChannelVertex prob c
        let t2 := if horizIsTrack1 o then vertChannelVertex prob c else (r - 1) / 2
        if (lx, ly) = (0, 20) ∨ (lx, ly) = (39, 20) then (r - 1) / 2
        else if (lx, ly) = (20, 0) ∨ (lx, ly) = (20, 39) then vertChannelVertex prob c
        else if (lx, ly) = (17, 15) ∨ (lx, ly) = (22, 15) then t1
        else if (lx, ly) = (19, 27) ∨ (lx, ly) = (19, 13) then t2
        else if s[(compileToPlanar prob).boxes.idxOf
            (shiftBox (cellSize * c) (cellSize * r) ⟨17, 13, 0⟩)]? == some 1
          then t1 else t2 := by
  simp only [absLoc, cellSize_eq]
  have hny : ¬ (40 * r + ly < 40) := by omega
  have hcx : (40 * c + lx) / 40 = c := by omega
  have hcy : (40 * r + ly) / 40 = r := by omega
  have hmx : (40 * c + lx) % 40 = lx := by omega
  have hmy : (40 * r + ly) % 40 = ly := by omega
  simp only [hny, ↓reduceIte, hcx, hcy, hmx, hmy]
  rfl

private theorem xoverOrientOpt_eq_some_gad {prob : ReachProblem ℕ IncDecNZPZLoc} {c r : ℕ}
    (hr : r ≠ 0) (hc : 1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length)
    (hv : (r - 1) / 2 < (prob.system.gadgets[(c - 1) / 6]?.getD ⟨0, fun _ => 0⟩).port
      (portOfIdx ((c - 1) % 6))) :
    ∃ o, xoverOrientOpt prob c r = some o := by
  simp only [xoverOrientOpt_eq]
  split_ifs <;> first | exact ⟨_, rfl⟩ | contradiction

private theorem xoverOrientOpt_eq_none_gad {prob : ReachProblem ℕ IncDecNZPZLoc} {c r : ℕ}
    (hc : 1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length)
    (hv : ¬ (r - 1) / 2 < (prob.system.gadgets[(c - 1) / 6]?.getD ⟨0, fun _ => 0⟩).port
      (portOfIdx ((c - 1) % 6))) :
    xoverOrientOpt prob c r = none := by
  simp only [xoverOrientOpt_eq]
  split_ifs <;> first | omega | rfl

private theorem xoverOrientOpt_eq_some_edge {prob : ReachProblem ℕ IncDecNZPZLoc} {c r : ℕ}
    (hr : r ≠ 0) (h1 : ¬ (1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length))
    (h2 : 6 * prob.system.gadgets.length + 1 ≤ c ∧
      c ≤ 6 * prob.system.gadgets.length + 2 * prob.system.edges.length)
    (hv : let e := prob.system.edges[(c - (1 + 6 * prob.system.gadgets.length)) / 2]?.getD (0, 0)
      min e.1 e.2 < (r - 1) / 2 ∧ (r - 1) / 2 < max e.1 e.2) :
    ∃ o, xoverOrientOpt prob c r = some o := by
  simp only [xoverOrientOpt_eq]
  split_ifs <;> first | exact ⟨_, rfl⟩ | contradiction

private theorem xoverOrientOpt_eq_none_edge {prob : ReachProblem ℕ IncDecNZPZLoc} {c r : ℕ}
    (h1 : ¬ (1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length))
    (h2 : 6 * prob.system.gadgets.length + 1 ≤ c ∧
      c ≤ 6 * prob.system.gadgets.length + 2 * prob.system.edges.length)
    (hv : ¬ (let e := prob.system.edges[(c - (1 + 6 * prob.system.gadgets.length)) / 2]?.getD (0, 0)
      min e.1 e.2 < (r - 1) / 2 ∧ (r - 1) / 2 < max e.1 e.2)) :
    xoverOrientOpt prob c r = none := by
  simp only [xoverOrientOpt_eq]
  split_ifs <;> first | omega | rfl

private theorem wire_step_refines (prob : ReachProblem ℕ IncDecNZPZLoc)
    {w : List (ℕ × ℕ)} (hw : w ∈ (compileToPlanar prob).wires)
    {a b : ℕ × ℕ} (hab : wireEndsOf w = some (a, b))
    (s : List ℕ) :
    absLoc prob a s = absLoc prob b s ∨
    (absLoc prob a s, absLoc prob b s) ∈ prob.system.edges ∨
    (absLoc prob b s, absLoc prob a s) ∈ prob.system.edges := by
  rcases wire_cases prob hw hab with
    ⟨k, _, a₀, b₀, hm, rfl, rfl⟩ | ⟨c, r, o, a₀, b₀, _, _, hxo, hm, rfl, rfl⟩ |
    ⟨c, r, wk, a₀, b₀, _, _, hxo, _, hm, rfl, rfl⟩ | ⟨c, r, _, hr1, _, rfl, rfl⟩ |
    ⟨c, r, hc, hr, hvb, rfl, rfl⟩
  · left
    simp only [gadExpectedEnds_eq, List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq,
      Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;>
    · simp only [shiftPt_eq]
      rw [absLoc_gad_pt prob k _ _ s (by omega) (by omega) (by omega),
        absLoc_gad_pt prob k _ _ s (by omega) (by omega) (by omega)]
      simp
  · left
    have hr1 : 1 ≤ r := xoverOrientOpt_row_pos hxo
    have h := List.all_eq_true.1 (xoverExpectedEnds_ok o) _ hm
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨ha1, ha2, hb1, hb2, _⟩
    simp only [shiftPt_eq]
    rw [absLoc_cell_pt prob c r a₀.1 a₀.2 s hr1 (by omega) (by omega),
      absLoc_cell_pt prob c r b₀.1 b₀.2 s hr1 (by omega) (by omega), hxo]
    simp only [xoverExpectedEnds_eq, xoverOuterPorts_eq] at hm
    cases o <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq,
      Prod.mk.injEq] at hm <;>
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [horizIsTrack1]
  · left
    have hr1 : 1 ≤ r := by
      by_contra h
      have hr0 : r = 0 := by omega
      subst hr0; simp only [wireCellOpt_eq] at *; simp_all
    have h := List.all_eq_true.1 (wireCellExpectedEnds_ok wk) _ hm
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨ha1, ha2, hb1, hb2, _⟩
    simp only [shiftPt_eq]
    rw [absLoc_cell_pt prob c r a₀.1 a₀.2 s hr1 (by omega) (by omega),
      absLoc_cell_pt prob c r b₀.1 b₀.2 s hr1 (by omega) (by omega), hxo]
  · left
    rw [absLoc_cell_pt prob c r 39 20 s hr1 (by omega) (by omega),
      show (cellSize * (c + 1), cellSize * r + 20) =
        (cellSize * (c + 1) + 0, cellSize * r + 20) by simp,
      absLoc_cell_pt prob (c + 1) r 0 20 s hr1 (by omega) (by omega)]
    cases xoverOrientOpt prob c r <;> cases xoverOrientOpt prob (c + 1) r <;> simp
  · simp only [hasVertBridge_eq] at hvb
    by_cases hC : c = 0 ∨ c = 1 + 6 * prob.system.gadgets.length + 2 * prob.system.edges.length
    · left
      simp only [hC, ↓reduceIte, decide_eq_true_eq] at hvb
      have hr1 : 1 ≤ r := by omega
      have hxoA : xoverOrientOpt prob c r = none := by
        simp only [xoverOrientOpt_eq]
        rcases hC with rfl | rfl <;> split_ifs <;> first | omega | rfl
      have hxoB : xoverOrientOpt prob c (r + 1) = none := by
        simp only [xoverOrientOpt_eq]
        rcases hC with rfl | rfl <;> split_ifs <;> first | omega | rfl
      rw [absLoc_cell_pt prob c r 20 39 s hr1 (by omega) (by omega),
        show (cellSize * c + 20, cellSize * (r + 1)) =
          (cellSize * c + 20, cellSize * (r + 1) + 0) by simp,
        absLoc_cell_pt prob c (r + 1) 20 0 s (by omega) (by omega) (by omega), hxoA, hxoB]
      dsimp
      obtain ⟨k, hk⟩ : ∃ k, r = 2 * k + 1 := ⟨r / 2, by omega⟩
      rw [hk, Nat.add_sub_cancel, Nat.mul_div_right k (by omega),
        Nat.add_comm (2 * k) 1, Nat.add_mul_div_left 1 k (by omega)]
      simp
    · by_cases h1 : 1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length
      · left
        simp only [hC, h1, and_self, ↓reduceIte, decide_eq_true_eq] at hvb
        have hvv : vertChannelVertex prob c =
            (prob.system.gadgets[(c - 1) / 6]?.getD ⟨0, fun _ => 0⟩).port
              (portOfIdx ((c - 1) % 6)) := by
          simp only [vertChannelVertex, h1, and_self, ↓reduceIte]
        have haEq : absLoc prob (cellSize * c + 20, cellSize * r + 39) s =
            vertChannelVertex prob c := by
          by_cases hr0 : r = 0
          · subst hr0
            simp only [absLoc, cellSize_eq]
            have hcEq : c = 1 + 6 * ((c - 1) / 6) + (c - 1) % 6 := by omega
            have hkEq : (40 * c + 20 - 40) / 240 = (c - 1) / 6 := by omega
            have hlx : 40 * c + 20 - 40 * (1 + 6 * ((c - 1) / 6)) =
                40 * ((c - 1) % 6) + 20 := by omega
            simp only [hkEq, hlx, hvv]
            have hcases : (c - 1) % 6 = 0 ∨ (c - 1) % 6 = 1 ∨ (c - 1) % 6 = 2 ∨
                (c - 1) % 6 = 3 ∨ (c - 1) % 6 = 4 ∨ (c - 1) % 6 = 5 := by omega
            rcases hcases with hp | hp | hp | hp | hp | hp <;> simp [portOfIdx_eq, hp]
          · have hvt : (r - 1) / 2 <
                (prob.system.gadgets[(c - 1) / 6]?.getD ⟨0, fun _ => 0⟩).port
                  (portOfIdx ((c - 1) % 6)) := by omega
            obtain ⟨o, hxo⟩ := xoverOrientOpt_eq_some_gad hr0 h1 hvt
            rw [absLoc_cell_pt prob c r 20 39 s (by omega) (by omega) (by omega), hxo]
            simp
        have hbEq : absLoc prob (cellSize * c + 20, cellSize * (r + 1)) s =
            vertChannelVertex prob c := by
          rw [show (cellSize * c + 20, cellSize * (r + 1)) =
                (cellSize * c + 20, cellSize * (r + 1) + 0) by simp,
            absLoc_cell_pt prob c (r + 1) 20 0 s (by omega) (by omega) (by omega)]
          by_cases hrEq : r = 2 * vertChannelVertex prob c
          · have hnot : ¬ ((r + 1 - 1) / 2 <
                (prob.system.gadgets[(c - 1) / 6]?.getD ⟨0, fun _ => 0⟩).port
                  (portOfIdx ((c - 1) % 6))) := by rw [← hvv]; omega
            have hxo := xoverOrientOpt_eq_none_gad h1 hnot
            rw [hxo]; dsimp; rw [hrEq]; exact Nat.mul_div_right _ (by omega)
          · have hlt : (r + 1 - 1) / 2 <
                (prob.system.gadgets[(c - 1) / 6]?.getD ⟨0, fun _ => 0⟩).port
                  (portOfIdx ((c - 1) % 6)) := by rw [← hvv]; omega
            obtain ⟨o, hxo⟩ := xoverOrientOpt_eq_some_gad (by omega) h1 hlt
            rw [hxo]; simp
        rw [haEq, hbEq]
      · have h2 : 6 * prob.system.gadgets.length + 1 ≤ c ∧
            c ≤ 6 * prob.system.gadgets.length + 2 * prob.system.edges.length := by
          simp only [hC, h1, ↓reduceIte] at hvb
          split_ifs at hvb with h2
          exact h2
        simp only [hC, h1, h2, and_self, ↓reduceIte, decide_eq_true_eq] at hvb
        let m := (c - (1 + 6 * prob.system.gadgets.length)) / 2
        let e := prob.system.edges[m]?.getD (0, 0)
        have hmLen : m < prob.system.edges.length := by dsimp [m]; omega
        have heMem : e ∈ prob.system.edges := by
          have : e = prob.system.edges[m] := by dsimp [e]; simp [List.getElem?_eq_getElem hmLen]
          rw [this]; exact List.getElem_mem hmLen
        have hvv : vertChannelVertex prob c = max e.1 e.2 := by
          simp only [vertChannelVertex, h1, h2, ↓reduceIte]; rfl
        have hvb1 : min e.1 e.2 < max e.1 e.2 ∧
            2 * min e.1 e.2 + 2 ≤ r ∧ r ≤ 2 * max e.1 e.2 := hvb
        have hbEq : absLoc prob (cellSize * c + 20, cellSize * (r + 1)) s = max e.1 e.2 := by
          rw [show (cellSize * c + 20, cellSize * (r + 1)) =
                (cellSize * c + 20, cellSize * (r + 1) + 0) by simp,
            absLoc_cell_pt prob c (r + 1) 20 0 s (by omega) (by omega) (by omega)]
          by_cases hrEq : r = 2 * max e.1 e.2
          · have hnot : ¬ (min e.1 e.2 < (r + 1 - 1) / 2 ∧ (r + 1 - 1) / 2 < max e.1 e.2) := by
              omega
            have hxo := xoverOrientOpt_eq_none_edge h1 h2 hnot
            rw [hxo]; dsimp; rw [hrEq]; exact Nat.mul_div_right _ (by omega)
          · have hbet : min e.1 e.2 < (r + 1 - 1) / 2 ∧ (r + 1 - 1) / 2 < max e.1 e.2 := by
              omega
            obtain ⟨o, hxo⟩ := xoverOrientOpt_eq_some_edge (by omega) h1 h2 hbet
            rw [hxo]; dsimp; rw [hvv]
        by_cases hrLo : r = 2 * min e.1 e.2 + 2
        · have haEq : absLoc prob (cellSize * c + 20, cellSize * r + 39) s = min e.1 e.2 := by
            have hnot : ¬ (min e.1 e.2 < (r - 1) / 2 ∧ (r - 1) / 2 < max e.1 e.2) := by omega
            have hxo := xoverOrientOpt_eq_none_edge h1 h2 hnot
            rw [absLoc_cell_pt prob c r 20 39 s (by omega) (by omega) (by omega), hxo]
            dsimp; rw [hrLo]
            have : ∀ x : ℕ, (2 * x + 2 - 1) / 2 = x := fun x => by omega
            exact this _
          rw [haEq, hbEq]
          by_cases he12 : e.1 ≤ e.2
          · right; left
            rw [Nat.min_eq_left he12, Nat.max_eq_right he12]; exact heMem
          · right; right
            rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]; exact heMem
        · left
          have hbet : min e.1 e.2 < (r - 1) / 2 ∧ (r - 1) / 2 < max e.1 e.2 := by omega
          obtain ⟨o, hxo⟩ := xoverOrientOpt_eq_some_edge (by omega) h1 h2 hbet
          have haEq : absLoc prob (cellSize * c + 20, cellSize * r + 39) s = max e.1 e.2 := by
            rw [absLoc_cell_pt prob c r 20 39 s (by omega) (by omega) (by omega), hxo]
            dsimp; rw [hvv]
          rw [haEq, hbEq]

/-! ### Gadget-Step Invariance and Refinement -/

private theorem gadLocalBox_port_absLoc (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k : ℕ) (l : IncDecNZPZLoc) (s : List ℕ) :
    let g := prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩
    let b := shiftBox (cellSize * (1 + 6 * k)) 0 (gadLocalBox g.init)
    absLoc prob (b.portPt l) s = g.port l ∧ (b.portPt l).2 < 40 ∧
    isDeadD2Local ((b.portPt l).1 % cellSize, (b.portPt l).2 % cellSize) = false := by
  intro g b
  cases l <;>
  · simp only [b, shiftBox_eq, gadLocalBox_eq, PlanarBox.portPt_eq]
    simp only [Nat.add_assoc, Nat.zero_add]
    rw [absLoc_gad_pt prob k _ _ s (by omega) (by omega) (by omega)]
    refine ⟨by simp; rfl, by omega, ?_⟩
    simp only [isDeadD2Local, cellSize_eq]
    simp [Nat.add_mod, Nat.mul_mod_right]

private theorem gadget_step_preserves_and_refines (prob : ReachProblem ℕ IncDecNZPZLoc)
    {idx : ℕ} {g : GadgetInst ℕ IncDecNZPZLoc} {s : List ℕ} {la lb : IncDecNZPZLoc} {q r' : ℕ}
    {pt₁ pt₂ : ℕ × ℕ}
    (hg : (compileToPlanar prob).toReachProblem.system.gadgets[idx]? = some g)
    (hs : s[idx]? = some q) (hG : incDecNZPZ q la lb r')
    (hpt1 : pt₁ ∈ (compileToPlanar prob).points) (hpt2 : pt₂ ∈ (compileToPlanar prob).points)
    (hloc1 : g.port la = (compileToPlanar prob).ptId pt₁)
    (hloc2 : g.port lb = (compileToPlanar prob).ptId pt₂)
    (hinv : boxInv prob s pt₁) :
    boxInv prob (s.set idx r') pt₂ ∧
    SysReaches incDecNZPZ prob.system ⟨s.take prob.system.gadgets.length, absLoc prob pt₁ s⟩
      ⟨(s.set idx r').take prob.system.gadgets.length, absLoc prob pt₂ (s.set idx r')⟩ := by
  let L := compileToPlanar prob
  let K := prob.system.gadgets.length
  have hboxOpt : ∃ b, L.boxes[idx]? = some b ∧
      g = ⟨b.init, fun loc => L.ptId (b.portPt loc)⟩ := by
    simp only [PlanarLayout.toReachProblem_eq] at hg
    simp only [List.getElem?_map] at hg
    cases hbx : (compileToPlanar prob).boxes[idx]? with
    | none => simp [hbx] at hg
    | some b =>
      simp only [hbx, Option.map_some, Option.some.injEq] at hg
      dsimp only [L]
      exact ⟨b, rfl, hg.symm⟩
  obtain ⟨b, hbGet, rfl⟩ := hboxOpt
  obtain ⟨hbMem, hidxEq⟩ := box_eq_of_getElem? prob hbGet
  have hp1 : pt₁ = b.portPt la :=
    (ptId_inj_mem L hpt1 (mem_points_port L hbMem la) hloc1.symm)
  have hp2 : pt₂ = b.portPt lb :=
    (ptId_inj_mem L hpt2 (mem_points_port L hbMem lb) hloc2.symm)
  subst hp1; subst hp2
  by_cases hltK : idx < K
  · have hbEq := boxes_lt_K_eq prob hltK hbGet
    have hgOrig : ∃ g₀, prob.system.gadgets[idx]? = some g₀ := ⟨_, List.getElem?_eq_getElem hltK⟩
    obtain ⟨g₀, hg₀⟩ := hgOrig
    have hD : prob.system.gadgets[idx]?.getD ⟨0, fun _ => 0⟩ = g₀ := by simp [hg₀]
    obtain ⟨habs1, hy1, _⟩ := gadLocalBox_port_absLoc prob idx la s
    obtain ⟨habs2, _, hd2⟩ := gadLocalBox_port_absLoc prob idx lb (s.set idx r')
    rw [← hbEq, hD] at habs1 habs2
    rw [← hbEq] at hy1 hd2
    have htake : (s.set idx r').take K = (s.take K).set idx r' := List.take_set
    have hstk : (s.take K)[idx]? = some q := by rw [List.getElem?_take_of_lt hltK, hs]
    have hstep := SystemStep.gadget hg₀ hstk hG
    refine ⟨⟨by simp [hinv.1], hd2, fun c r o hc hr hxo => ?_⟩, ?_⟩
    · have hneD : L.boxes.idxOf (shiftBox (cellSize * c) (cellSize * r) ⟨17, 22, 0⟩) ≠ idx :=
        gadLocalBox_idx_ne prob hltK hc hr hxo (by simp [xoverLocalBoxes_eq])
      have hneX : L.boxes.idxOf (shiftBox (cellSize * c) (cellSize * r) ⟨17, 13, 0⟩) ≠ idx :=
        gadLocalBox_idx_ne prob hltK hc hr hxo (by simp [xoverLocalBoxes_eq])
      have horig := hinv.2.2 c r o hc hr hxo
      rw [List.getElem?_set_ne hneD.symm, List.getElem?_set_ne hneX.symm]
      refine ⟨horig.1, ?_⟩
      rcases horig.2 with h0 | ⟨hIn, _⟩
      · exact Or.inl h0
      · have hr1 := xoverOrientOpt_row_pos hxo
        simp only [isXoverInner, cellSize_eq] at hIn
        simp only [Bool.and_eq_true, beq_iff_eq] at hIn
        omega
    · rw [habs1, habs2, htake]
      exact Relation.ReflTransGen.single hstep
  · have hgeK : K ≤ idx := Nat.le_of_not_lt hltK
    obtain ⟨c, r, o, hc, hr, hxo, rfl | rfl⟩ := boxes_ge_K_mem_xover prob hbGet hgeK
    · have htake : (s.set idx r').take K = s.take K := by
        refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
        · simp only [List.length_take, List.length_set]
        · simp only [List.length_take, List.length_set, Nat.lt_min] at hi1
          have hiK : i < K := hi1.1
          have hne : idx ≠ i := Nat.ne_of_gt (lt_of_lt_of_le hiK hgeK)
          simp only [List.getElem_take]
          exact List.getElem_set_ne hne _
      have horig := hinv.2.2 c r o hc hr hxo
      have hqR : (la = .incIn ∧ lb = .incOut ∧ q = 0 ∧ r' = 1) ∨
          (la = .decNZIn ∧ lb = .decNZOut ∧ q = 1 ∧ r' = 0) ∨
          (la = .pzIn ∧ lb = .pzOut ∧ q = 0 ∧ r' = 0) := by
        cases hG with
        | inc =>
          have hnotIn : isXoverInner c r
              ((shiftBox (cellSize * c) (cellSize * r) ⟨17, 13, 0⟩).portPt .incIn) = false := by
            simp only [isXoverInner, shiftBox_eq, PlanarBox.portPt_eq, cellSize_eq]
            simp [Nat.add_mod, Nat.mul_mod_right]
          have hq0 : q = 0 := by
            rcases horig.2 with h0 | ⟨hIn, _⟩
            · rw [← hidxEq, hs, Option.some.injEq] at h0; exact h0
            · rw [hnotIn] at hIn; contradiction
          subst hq0
          exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
        | decNZ =>
          have hq1 : r' + 1 = 1 := by
            rcases horig.2 with h0 | ⟨_, h1⟩
            · rw [← hidxEq, hs, Option.some.injEq] at h0; omega
            · rw [← hidxEq, hs, Option.some.injEq] at h1; exact h1
          have hr0 : r' = 0 := by omega
          subst hr0
          exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
        | pz => exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
      have hInvBox : boxInv prob (s.set idx r')
          ((shiftBox (cellSize * c) (cellSize * r) ⟨17, 13, 0⟩).portPt lb) := by
        have hboxCell : ∀ l, ((shiftBox (cellSize * c) (cellSize * r) ⟨17, 13, 0⟩).portPt l).1 /
              40 = c ∧
            ((shiftBox (cellSize * c) (cellSize * r) ⟨17, 13, 0⟩).portPt l).2 / 40 = r := by
          intro l; cases l <;> simp only [shiftBox_eq, PlanarBox.portPt_eq, cellSize_eq] <;>
            constructor <;> omega
        have hdead : isDeadD2Local
            (((shiftBox (cellSize * c) (cellSize * r) ⟨17, 13, 0⟩).portPt lb).1 % cellSize,
             ((shiftBox (cellSize * c) (cellSize * r) ⟨17, 13, 0⟩).portPt lb).2 % cellSize) =
            false := by
          cases hG <;> simp only [shiftBox_eq, PlanarBox.portPt_eq, isDeadD2Local, cellSize_eq] <;>
            simp [Nat.add_mod, Nat.mul_mod_right]
        refine ⟨by simp [hinv.1], hdead, fun c₀ r₀ o₀ hc₀ hr₀ hxo₀ => ?_⟩
        have hneD : L.boxes.idxOf (shiftBox (cellSize * c₀) (cellSize * r₀) ⟨17, 22, 0⟩) ≠ idx := by
          rw [hidxEq]
          exact idxOf_shiftBox_ne prob hc₀ hr₀ hxo₀ hc hr hxo (by simp [xoverLocalBoxes_eq])
            (by simp [xoverLocalBoxes_eq]) (Or.inr (Or.inr fun h => by cases h))
        have horig' := hinv.2.2 c₀ r₀ o₀ hc₀ hr₀ hxo₀
        rw [List.getElem?_set_ne hneD.symm]
        refine ⟨horig'.1, ?_⟩
        by_cases hcr : c₀ = c ∧ r₀ = r
        · rcases hcr with ⟨hcEq, hrEq⟩
          subst hcEq
          subst hrEq
          have hidxS : idx < s.length := (List.getElem?_eq_some_iff.1 hs).1
          rw [← hidxEq, List.getElem?_set_self hidxS]
          rcases hqR with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩
          · right; refine ⟨?_, rfl⟩
            simp only [isXoverInner, shiftBox_eq, PlanarBox.portPt_eq, cellSize_eq]
            simp [show (40 * c₀ + 17) / 40 = c₀ by omega, show (40 * r₀ + 17) / 40 =
              r₀ by omega, Nat.add_mod, Nat.mul_mod_right]
          · left; rfl
          · left; rfl
        · have hneX :
              L.boxes.idxOf (shiftBox (cellSize * c₀) (cellSize * r₀) ⟨17, 13, 0⟩) ≠ idx := by
            rw [hidxEq]
            refine idxOf_shiftBox_ne prob hc₀ hr₀ hxo₀ hc hr hxo (by simp [xoverLocalBoxes_eq])
              (by simp [xoverLocalBoxes_eq]) ?_
            by_cases hcEq : c₀ = c
            · exact Or.inr (Or.inl fun hrEq => hcr ⟨hcEq, hrEq⟩)
            · exact Or.inl hcEq
          rw [List.getElem?_set_ne hneX.symm]
          rcases horig'.2 with h0 | ⟨hIn, _⟩
          · exact Or.inl h0
          · exfalso
            obtain ⟨hxc, hyr⟩ := hboxCell la
            simp only [isXoverInner, cellSize_eq] at hIn
            simp only [Bool.and_eq_true, beq_iff_eq] at hIn
            exact hcr ⟨hIn.1.1.symm.trans hxc, hIn.1.2.symm.trans hyr⟩
      refine ⟨hInvBox, ?_⟩
      rw [htake]
      have hr1 := xoverOrientOpt_row_pos hxo
      have hidxBox : (compileToPlanar prob).boxes.idxOf
          { x := 40 * c + 17, y := 40 * r + 13, init := 0 } = idx := hidxEq.symm
      have habs : absLoc prob
          ((shiftBox (cellSize * c) (cellSize * r) ⟨17, 13, 0⟩).portPt la) s =
          absLoc prob
            ((shiftBox (cellSize * c) (cellSize * r) ⟨17, 13, 0⟩).portPt lb) (s.set idx r') := by
        rcases hqR with ⟨rfl, rfl, hq0, rfl⟩ | ⟨rfl, rfl, hq1, rfl⟩ | ⟨rfl, rfl, hq0, rfl⟩
        · have hidxS : idx < s.length := (List.getElem?_eq_some_iff.1 hs).1
          simp only [absLoc, shiftBox_eq, PlanarBox.portPt_eq, cellSize_eq]
          have hna : ¬ (40 * r + 15 < 40) := by omega
          have hnb : ¬ (40 * r + 17 < 40) := by omega
          have hx1 : (40 * c + 17) / 40 = c := by omega
          have hy1 : (40 * r + 15) / 40 = r := by omega
          have hy2 : (40 * r + 17) / 40 = r := by omega
          have mx : (40 * c + 17) % 40 = 17 := by omega
          have my1 : (40 * r + 15) % 40 = 15 := by omega
          have my2 : (40 * r + 17) % 40 = 17 := by omega
          simp only [hna, hnb, ↓reduceIte, hx1, hy1, hy2, mx, my1, my2, hxo, hidxBox]
          rw [List.getElem?_set_self hidxS]
          simp
        · have hs1 : s[idx]? = some 1 := hq1 ▸ hs
          simp only [absLoc, shiftBox_eq, PlanarBox.portPt_eq, cellSize_eq]
          have hna : ¬ (40 * r + 17 < 40) := by omega
          have hnb : ¬ (40 * r + 15 < 40) := by omega
          have hx1 : (40 * c + 22) / 40 = c := by omega
          have hy1 : (40 * r + 17) / 40 = r := by omega
          have hy2 : (40 * r + 15) / 40 = r := by omega
          have mx : (40 * c + 22) % 40 = 22 := by omega
          have my1 : (40 * r + 17) % 40 = 17 := by omega
          have my2 : (40 * r + 15) % 40 = 15 := by omega
          simp only [hna, hnb, ↓reduceIte, hx1, hy1, hy2, mx, my1, my2, hxo, hidxBox]
          rw [hs1]
          simp
        · subst hq0
          rw [list_set_eq_of_getElem?_eq_some s idx 0 hs]
          simp only [absLoc, shiftBox_eq, PlanarBox.portPt_eq, cellSize_eq]
          have hna : ¬ (40 * r + 18 < 40) := by omega
          have hnb : ¬ (40 * r + 13 < 40) := by omega
          have hx1 : (40 * c + 19) / 40 = c := by omega
          have hy1 : (40 * r + 18) / 40 = r := by omega
          have hy2 : (40 * r + 13) / 40 = r := by omega
          have mx : (40 * c + 19) % 40 = 19 := by omega
          have my1 : (40 * r + 18) % 40 = 18 := by omega
          have my2 : (40 * r + 13) % 40 = 13 := by omega
          simp only [hna, hnb, ↓reduceIte, hx1, hy1, hy2, mx, my1, my2, hxo, hidxBox]
          rw [hs]
          simp
      rw [habs]; exact Relation.ReflTransGen.refl
    · have horig := hinv.2.2 c r o hc hr hxo
      have hq0 : q = 0 := by
        rw [← hidxEq, hs, Option.some.injEq] at horig; exact horig.1
      subst hq0
      have hnd := hinv.2.1
      have hlaPz : la = .pzIn ∧ lb = .pzOut ∧ r' = 0 := by
        cases hG with
        | inc =>
          exfalso
          simp only [shiftBox_eq, PlanarBox.portPt_eq, isDeadD2Local, cellSize_eq] at hnd
          simp [Nat.add_mod, Nat.mul_mod_right] at hnd
        | pz => exact ⟨rfl, rfl, rfl⟩
      rcases hlaPz with ⟨rfl, rfl, rfl⟩
      have hsetEq : s.set idx 0 = s := list_set_eq_of_getElem?_eq_some s idx 0 hs
      rw [hsetEq]
      have htake : s.take K = s.take K := rfl
      have hdead2 : isDeadD2Local
          (((shiftBox (cellSize * c) (cellSize * r) ⟨17, 22, 0⟩).portPt .pzOut).1 % cellSize,
           ((shiftBox (cellSize * c) (cellSize * r) ⟨17, 22, 0⟩).portPt .pzOut).2 % cellSize) =
          false := by
        simp only [shiftBox_eq, PlanarBox.portPt_eq, isDeadD2Local, cellSize_eq]
        simp [Nat.add_mod, Nat.mul_mod_right]
      have hr1 := xoverOrientOpt_row_pos hxo
      have hnotIn : isXoverInner c r
          ((shiftBox (cellSize * c) (cellSize * r) ⟨17, 22, 0⟩).portPt .pzIn) = false := by
        simp only [isXoverInner, shiftBox_eq, PlanarBox.portPt_eq, cellSize_eq]
        simp [Nat.add_mod, Nat.mul_mod_right]
      have hX0 : s[L.boxes.idxOf (shiftBox (cellSize * c) (cellSize * r) ⟨17, 13, 0⟩)]? =
          some 0 := by
        rcases horig.2 with h0 | ⟨hIn, _⟩
        · exact h0
        · rw [hnotIn] at hIn; contradiction
      have hInv2 : boxInv prob s
          ((shiftBox (cellSize * c) (cellSize * r) ⟨17, 22, 0⟩).portPt .pzOut) := by
        refine ⟨hinv.1, hdead2, fun c₀ r₀ o₀ hc₀ hr₀ hxo₀ => ?_⟩
        have horig' := hinv.2.2 c₀ r₀ o₀ hc₀ hr₀ hxo₀
        refine ⟨horig'.1, ?_⟩
        by_cases hcr : c₀ = c ∧ r₀ = r
        · rcases hcr with ⟨rfl, rfl⟩; exact Or.inl hX0
        · rcases horig'.2 with h0 | ⟨hIn, _⟩
          · exact Or.inl h0
          · exfalso
            simp only [isXoverInner, shiftBox_eq, PlanarBox.portPt_eq, cellSize_eq] at hIn
            simp only [Bool.and_eq_true, beq_iff_eq] at hIn
            have hxc : (40 * c + 17 + 2) / 40 = c := by omega
            have hyc : (40 * r + 22 + 5) / 40 = r := by omega
            rw [hxc, hyc] at hIn
            exact hcr ⟨hIn.1.1.symm, hIn.1.2.symm⟩
      refine ⟨hInv2, ?_⟩
      have hX0' : s[(compileToPlanar prob).boxes.idxOf
          { x := 40 * c + 17, y := 40 * r + 13, init := 0 }]? = some 0 := hX0
      have habs : absLoc prob
          ((shiftBox (cellSize * c) (cellSize * r) ⟨17, 22, 0⟩).portPt .pzIn) s =
          absLoc prob
            ((shiftBox (cellSize * c) (cellSize * r) ⟨17, 22, 0⟩).portPt .pzOut) s := by
        simp only [absLoc, shiftBox_eq, PlanarBox.portPt_eq, cellSize_eq]
        have hna : ¬ (40 * r + 27 < 40) := by omega
        have hnb : ¬ (40 * r + 22 < 40) := by omega
        have hx1 : (40 * c + 19) / 40 = c := by omega
        have hy1 : (40 * r + 27) / 40 = r := by omega
        have hy2 : (40 * r + 22) / 40 = r := by omega
        have mx : (40 * c + 19) % 40 = 19 := by omega
        have my1 : (40 * r + 27) % 40 = 27 := by omega
        have my2 : (40 * r + 22) % 40 = 22 := by omega
        simp only [hna, hnb, ↓reduceIte, hx1, hy1, hy2, mx, my1, my2, hxo]
        rw [hX0']; simp
      rw [habs]; exact Relation.ReflTransGen.refl

/-! ### Full Simulation Theorem (`compileToPlanar_sound` and `compileToPlanar_iff`) -/

theorem compileToPlanar_sound (prob : ReachProblem ℕ IncDecNZPZLoc) :
    PlanarIncDecNZPZReach (compileToPlanar prob) → GadgetReach incDecNZPZ prob := by
  intro ⟨_, sEnd, hReach⟩
  let L := compileToPlanar prob
  have hgen : ∀ cfg : SysConfig ℕ,
      SysReaches incDecNZPZ L.toReachProblem.system
        (L.toReachProblem.system.initConfig L.toReachProblem.start) cfg →
      ∃ pt ∈ L.points, cfg.loc = L.ptId pt ∧ boxInv prob cfg.states pt ∧
        SysReaches incDecNZPZ prob.system (prob.system.initConfig prob.start)
          ⟨cfg.states.take prob.system.gadgets.length, absLoc prob pt cfg.states⟩ := by
    intro cfg hcfg
    induction hcfg with
    | refl =>
      refine ⟨L.startPt, mem_points_start L, rfl, ?_, ?_⟩
      · refine ⟨by simp [L, PlanarLayout.toReachProblem_eq, System.initConfig_eq], ?_, ?_⟩
        · simp only [L, compileToPlanar_eq, isDeadD2Local, cellSize_eq]
          simp [Nat.add_mod, Nat.mul_mod_right]
        · intro c r o hc hr hxo
          have hmX : shiftBox (cellSize * c) (cellSize * r) ⟨17, 13, 0⟩ ∈ L.boxes :=
            mem_xoverBox_compile hc hr hxo (by simp [xoverLocalBoxes_eq])
          have hmD : shiftBox (cellSize * c) (cellSize * r) ⟨17, 22, 0⟩ ∈ L.boxes :=
            mem_xoverBox_compile hc hr hxo (by simp [xoverLocalBoxes_eq])
          have iX := List.idxOf_lt_length_iff.2 hmX
          have iD := List.idxOf_lt_length_iff.2 hmD
          have h1 : (L.toReachProblem.system.initConfig L.toReachProblem.start).states[
              L.boxes.idxOf (shiftBox (cellSize * c) (cellSize * r) ⟨17, 22, 0⟩)]? = some 0 := by
            simp only [PlanarLayout.toReachProblem_eq, System.initConfig_eq]
            rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem iD,
              List.getElem_idxOf iD]
            rfl
          have h2 : (L.toReachProblem.system.initConfig L.toReachProblem.start).states[
              L.boxes.idxOf (shiftBox (cellSize * c) (cellSize * r) ⟨17, 13, 0⟩)]? = some 0 := by
            simp only [PlanarLayout.toReachProblem_eq, System.initConfig_eq]
            rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem iX,
              List.getElem_idxOf iX]
            rfl
          exact ⟨h1, Or.inl h2⟩
      · have hsEq : (L.toReachProblem.system.initConfig L.toReachProblem.start).states.take
            prob.system.gadgets.length = prob.system.gadgets.map (·.init) := by
          simp only [L, PlanarLayout.toReachProblem_eq, System.initConfig_eq, compileToPlanar_eq]
          rw [List.map_append, List.map_append,
            List.take_left' (by simp only [List.length_map, List.length_range])]
          refine List.ext_getElem (by simp only [List.length_map, List.length_range])
            fun k hk _ => by
              have hk' : k < prob.system.gadgets.length := by
                simpa only [List.length_map, List.length_range] using hk
              simp [List.getElem?_eq_getElem hk', shiftBox_eq, gadLocalBox_eq]
        have hlocEq : absLoc prob L.startPt
            (L.toReachProblem.system.initConfig L.toReachProblem.start).states = prob.start := by
          simp only [absLoc, L, compileToPlanar_eq, cellSize_eq]
          have hny : ¬ (40 * (2 * prob.start + 1) + 39 < 40) := by omega
          have cy : (40 * (2 * prob.start + 1) + 39) / 40 = 2 * prob.start + 1 := by omega
          have hxo : xoverOrientOpt prob 0 (2 * prob.start + 1) = none := by
            simp only [xoverOrientOpt_eq]; simp
          simp only [hny, ↓reduceIte, cy, hxo]
          omega
        rw [hsEq, hlocEq]
        exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      obtain ⟨pt₁, hpt1, hloc1, hinv1, hsim1⟩ := ih
      cases hbc with
      | @wireFwd s₀ u v he =>
        simp only [L, PlanarLayout.toReachProblem_eq] at he
        rw [List.mem_flatMap] at he
        obtain ⟨w, hw, he'⟩ := he
        cases hwe : wireEndsOf w with
        | none =>
          simp only [wireEndsOf_eq] at hwe
          cases hw1 : w.head? <;> cases hw2 : w[w.length - 1]? <;>
            simp [hw1, hw2] at he' hwe
        | some pq =>
          have hEdgeEq : (u, v) = (L.ptId pq.1, L.ptId pq.2) := by
            simp only [wireEndsOf_eq] at hwe
            cases hw1 : w.head? with
            | none => simp [hw1] at hwe
            | some a₀ =>
              cases hw2 : w[w.length - 1]? with
              | none => simp [hw1, hw2] at hwe
              | some b₀ =>
                simp only [hw1, hw2, Option.some.injEq] at hwe
                simp only [hw1, hw2, List.mem_singleton, Prod.mk.injEq] at he'
                rcases Prod.mk.inj hwe with ⟨rfl, rfl⟩
                exact Prod.ext he'.1 he'.2
          obtain ⟨hu, hv⟩ := Prod.ext_iff.1 hEdgeEq
          obtain ⟨hpq1, hpq2⟩ := mem_points_wire_ends L hw hwe
          have hptEq : pt₁ = pq.1 := ptId_inj_mem L hpt1 hpq1 (hloc1.symm.trans hu)
          subst hptEq
          refine ⟨pq.2, hpq2, hv, wire_preserves_boxInv_sym prob hw hwe hinv1, ?_⟩
          rcases wire_step_refines prob hw hwe s₀ with heq | hfwd | hbwd
          · rwa [← heq]
          · exact hsim1.tail (SystemStep.wireFwd hfwd)
          · exact hsim1.tail (SystemStep.wireBwd hbwd)
      | @wireBwd s₀ u v he =>
        simp only [L, PlanarLayout.toReachProblem_eq] at he
        rw [List.mem_flatMap] at he
        obtain ⟨w, hw, he'⟩ := he
        cases hwe : wireEndsOf w with
        | none =>
          simp only [wireEndsOf_eq] at hwe
          cases hw1 : w.head? <;> cases hw2 : w[w.length - 1]? <;>
            simp [hw1, hw2] at he' hwe
        | some pq =>
          have hEdgeEq : (u, v) = (L.ptId pq.1, L.ptId pq.2) := by
            simp only [wireEndsOf_eq] at hwe
            cases hw1 : w.head? with
            | none => simp [hw1] at hwe
            | some a₀ =>
              cases hw2 : w[w.length - 1]? with
              | none => simp [hw1, hw2] at hwe
              | some b₀ =>
                simp only [hw1, hw2, Option.some.injEq] at hwe
                simp only [hw1, hw2, List.mem_singleton, Prod.mk.injEq] at he'
                rcases Prod.mk.inj hwe with ⟨rfl, rfl⟩
                exact Prod.ext he'.1 he'.2
          obtain ⟨hu, hv⟩ := Prod.ext_iff.1 hEdgeEq
          obtain ⟨hpq1, hpq2⟩ := mem_points_wire_ends L hw hwe
          have hptEq : pt₁ = pq.2 := ptId_inj_mem L hpt1 hpq2 (hloc1.symm.trans hv)
          subst hptEq
          refine ⟨pq.1, hpq1, hu, wire_preserves_boxInv_rev prob hw hwe hinv1, ?_⟩
          rcases wire_step_refines prob hw hwe s₀ with heq | hfwd | hbwd
          · rwa [heq]
          · exact hsim1.tail (SystemStep.wireBwd hfwd)
          · exact hsim1.tail (SystemStep.wireFwd hbwd)
      | @gadget s₀ idx g la lb q r' hg hsq hG =>
        have hbx : ∃ box, L.boxes[idx]? = some box ∧
            g = ⟨box.init, fun loc => L.ptId (box.portPt loc)⟩ := by
          have hg' := hg
          simp only [L, PlanarLayout.toReachProblem_eq] at hg'
          rw [List.getElem?_map, Option.map_eq_some_iff] at hg'
          obtain ⟨box, hboxGet, rfl⟩ := hg'
          exact ⟨box, hboxGet, rfl⟩
        obtain ⟨box, hboxGet, rfl⟩ := hbx
        have hboxMem := List.mem_of_getElem? hboxGet
        obtain ⟨hinv2, hsimStep⟩ := gadget_step_preserves_and_refines prob hg hsq hG
          hpt1 (mem_points_port L hboxMem lb) hloc1 rfl hinv1
        exact ⟨box.portPt lb, mem_points_port L hboxMem lb, rfl, hinv2, hsim1.trans hsimStep⟩
  obtain ⟨ptEnd, hptEnd, hlocEnd, _, hsimEnd⟩ := hgen ⟨sEnd, L.toReachProblem.goal⟩ hReach
  have hgoalEq : ptEnd = L.goalPt :=
    ptId_inj_mem L hptEnd (mem_points_goal L) hlocEnd.symm
  subst hgoalEq
  have hAbsGoal : absLoc prob L.goalPt sEnd = prob.goal := by
    simp only [absLoc, L, compileToPlanar_eq, cellSize_eq]
    have hny : ¬ (40 * (2 * prob.goal + 1) + 39 < 40) := by omega
    have cy : (40 * (2 * prob.goal + 1) + 39) / 40 = 2 * prob.goal + 1 := by omega
    have hxo : xoverOrientOpt prob 0 (2 * prob.goal + 1) = none := by
      simp only [xoverOrientOpt_eq]; simp
    simp only [hny, ↓reduceIte, cy, hxo]
    omega
  rw [hAbsGoal] at hsimEnd
  exact ⟨sEnd.take prob.system.gadgets.length, hsimEnd⟩

theorem compileToPlanar_iff (prob : ReachProblem ℕ IncDecNZPZLoc) :
    GadgetReach incDecNZPZ prob ↔ PlanarIncDecNZPZReach (compileToPlanar prob) :=
  ⟨compileToPlanar_complete prob, compileToPlanar_sound prob⟩

end PlanarSoundness

end Papers.arxiv_2405_10546
