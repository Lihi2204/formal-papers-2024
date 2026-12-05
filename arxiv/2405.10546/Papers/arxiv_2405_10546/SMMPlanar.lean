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

public import Papers.arxiv_2405_10546.PlanarGadgets
public import Papers.arxiv_2405_10546.PlanarCompletenessEq

/-!
# Planar Embedding Helpers for Super Mario Maker Levels (Section 4)

Scales any valid planar `Inc-DecNZ-PZ` layout `L = compileToPlanar prob` by `smmScale = 16`,
proving:
1. `compileToPlanar_pointsClean`: no point of `L.points` lies in `wireInterior w` for any wire
   `w ∈ L.wires`.
2. `validWire_no_boxOpenInterior`: wire segments avoid the open interior `(X0, X0+80) × (Y0, Y0+80)`
   of every `PlanarBox` in `compileToPlanar prob`.
3. `wireLocSound_step`, `wireLocSound_enterPort`, `wireLocSound_goal`: abstract vertex tracking
   for any planar Mario Maker corridor outside box interiors, plus `smmWirePath_spec` for
   completeness.
-/

public section

namespace Papers.arxiv_2405_10546

section SmmPlanar

/-- Grid pitch per planar layout coordinate in the Super Mario Maker constructions (`16` tiles). -/
@[expose] def smmScale : ℕ := 16

/-- Relevant screen radius around Mario in tiles (`32` tiles). -/
@[expose] def smmScreenRadius : ℕ := 32

/-- Whether coordinate `(x, y)` lies inside Mario's relevant screen around `(px, py)`. -/
@[expose] def smmInScreen (px py x y : ℕ) : Bool :=
  decide (px ≤ x + smmScreenRadius ∧ x ≤ px + smmScreenRadius ∧
    py ≤ y + smmScreenRadius ∧ y ≤ py + smmScreenRadius)

/-- Tile coordinate corresponding to planar grid point `p`. -/
@[expose] def smmPtCoord (p : ℕ × ℕ) : ℕ × ℕ :=
  (smmScale * p.1 + 8, smmScale * p.2 + 8)

/-- Top-left origin `(X0, Y0)` of the `81 × 81` closed square for a `PlanarBox`. -/
@[expose] def smmBoxOrigin (b : PlanarBox) : ℕ × ℕ :=
  (smmScale * b.x + 8, smmScale * b.y + 8)

/-- Whether tile `pt` lies strictly inside the open box interior `(X0, X0+80) × (Y0, Y0+80)`. -/
@[expose] def inBoxOpenInterior (b : PlanarBox) (pt : ℕ × ℕ) : Bool :=
  decide (smmScale * b.x + 8 < pt.1 ∧ pt.1 < smmScale * (b.x + 5) + 8 ∧
    smmScale * b.y + 8 < pt.2 ∧ pt.2 < smmScale * (b.y + 5) + 8)

/-- Whether tile `pt` lies in the closed box square `[X0, X0+80] × [Y0, Y0+80]`. -/
@[expose] def inBoxClosed (b : PlanarBox) (pt : ℕ × ℕ) : Bool :=
  decide (smmScale * b.x + 8 ≤ pt.1 ∧ pt.1 ≤ smmScale * (b.x + 5) + 8 ∧
    smmScale * b.y + 8 ≤ pt.2 ∧ pt.2 ≤ smmScale * (b.y + 5) + 8)

/-- Whether tile `pt` lies in the `32 × 32` central core `[X0+24, X0+56] × [Y0+24, Y0+56]` of
box `b`. -/
@[expose] def inBoxCore (b : PlanarBox) (pt : ℕ × ℕ) : Bool :=
  decide (smmScale * b.x + 32 ≤ pt.1 ∧ pt.1 ≤ smmScale * b.x + 64 ∧
    smmScale * b.y + 32 ≤ pt.2 ∧ pt.2 ≤ smmScale * b.y + 64)

/-- Whether `pt` lies on the scaled orthogonal segment connecting `a` and `b`. -/
@[expose] def onSegBool (a b pt : ℕ × ℕ) : Bool :=
  let sa := smmPtCoord a
  let sb := smmPtCoord b
  gridAdj a b &&
    ((decide (sa.1 = sb.1 ∧ pt.1 = sa.1 ∧ min sa.2 sb.2 ≤ pt.2 ∧ pt.2 ≤ max sa.2 sb.2)) ||
     (decide (sa.2 = sb.2 ∧ pt.2 = sa.2 ∧ min sa.1 sb.1 ≤ pt.1 ∧ pt.1 ≤ max sa.1 sb.1)))

/-- Whether `pt` lies on any consecutive segment of polyline `w`. -/
@[expose] def onWireBool (w : List (ℕ × ℕ)) (pt : ℕ × ℕ) : Bool :=
  (List.range (w.length - 1)).any fun i =>
    match w[i]?, w[i + 1]? with
    | some a, some b => onSegBool a b pt
    | _, _ => false

/-- Orthogonal tile adjacency (`|x1 - x2| + |y1 - y2| = 1`). -/
@[expose] def smmAdj (a b : ℕ × ℕ) : Bool :=
  decide ((a.1 + 1 = b.1 ∧ a.2 = b.2) ∨ (b.1 + 1 = a.1 ∧ a.2 = b.2) ∨
    (a.1 = b.1 ∧ a.2 + 1 = b.2) ∨ (a.1 = b.1 ∧ b.2 + 1 = a.2))

theorem smmInScreen_eq_false (px py x y : ℕ) :
    smmInScreen px py x y = false ↔
      ¬ (px ≤ x + 32 ∧ x ≤ px + 32 ∧ py ≤ y + 32 ∧ y ≤ py + 32) := by
  rw [smmInScreen, decide_eq_false_iff_not]; dsimp [smmScreenRadius]; exact Iff.rfl

theorem inBoxOpenInterior_eq_false (b : PlanarBox) (pt : ℕ × ℕ) :
    inBoxOpenInterior b pt = false ↔
      ¬ (16 * b.x + 8 < pt.1 ∧ pt.1 < 16 * (b.x + 5) + 8 ∧
        16 * b.y + 8 < pt.2 ∧ pt.2 < 16 * (b.y + 5) + 8) := by
  rw [inBoxOpenInterior, decide_eq_false_iff_not]; dsimp [smmScale]; exact Iff.rfl

/-- Characterization of `inBoxOpenInterior b pt = true` in scaled grid coordinates. -/
theorem inBoxOpenInterior_eq_true (b : PlanarBox) (pt : ℕ × ℕ) :
    inBoxOpenInterior b pt = true ↔
      (16 * b.x + 8 < pt.1 ∧ pt.1 < 16 * (b.x + 5) + 8 ∧
        16 * b.y + 8 < pt.2 ∧ pt.2 < 16 * (b.y + 5) + 8) := by
  rw [inBoxOpenInterior, decide_eq_true_eq]; dsimp [smmScale]; exact Iff.rfl

/-- Local `(dx, dy)` coordinate decomposition inside the open `80 × 80` interior of `b`. -/
theorem inBoxOpenInterior_coords {b : PlanarBox} {px py : ℕ}
    (hin : inBoxOpenInterior b (px, py) = true) :
    ∃ dx dy : ℕ, 1 ≤ dx ∧ dx ≤ 79 ∧ 1 ≤ dy ∧ dy ≤ 79 ∧
      px = (smmBoxOrigin b).1 + dx ∧ py = (smmBoxOrigin b).2 + dy ∧
      px - (smmBoxOrigin b).1 = dx ∧ py - (smmBoxOrigin b).2 = dy := by
  rw [inBoxOpenInterior_eq_true] at hin
  refine ⟨px - (smmBoxOrigin b).1, py - (smmBoxOrigin b).2, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  all_goals dsimp [smmBoxOrigin, smmScale] at hin ⊢; omega

theorem smmAdj_eq_true (a b : ℕ × ℕ) :
    smmAdj a b = true ↔
      ((a.1 + 1 = b.1 ∧ a.2 = b.2) ∨ (b.1 + 1 = a.1 ∧ a.2 = b.2) ∨
        (a.1 = b.1 ∧ a.2 + 1 = b.2) ∨ (a.1 = b.1 ∧ b.2 + 1 = a.2)) := by
  rw [smmAdj, decide_eq_true_eq]

/-- Transfers an open-box-interior point `(px, py)` across an adjacent step `(px', py')` that
stays off the boundary `dx ∈ {0, 80}`, `dy ∈ {0, 80}`. -/
theorem inBoxOpenInterior_step_of_adj {b : PlanarBox} {px py px' py' dx dy : ℕ}
    (hsx : px = (smmBoxOrigin b).1 + dx) (hsy : py = (smmBoxOrigin b).2 + dy)
    (hadj : smmAdj (px, py) (px', py') = true) (hdx1 : 1 ≤ dx) (hdx2 : dx ≤ 79)
    (hdy1 : 1 ≤ dy) (hdy2 : dy ≤ 79)
    (hnb : (dx = 1 → px' ≠ (smmBoxOrigin b).1) ∧
      (dx = 79 → px' ≠ (smmBoxOrigin b).1 + 80) ∧
      (dy = 1 → py' ≠ (smmBoxOrigin b).2) ∧
      (dy = 79 → py' ≠ (smmBoxOrigin b).2 + 80)) :
    ∃ dx' dy' : ℕ, 1 ≤ dx' ∧ dx' ≤ 79 ∧ 1 ≤ dy' ∧ dy' ≤ 79 ∧
      px' = (smmBoxOrigin b).1 + dx' ∧ py' = (smmBoxOrigin b).2 + dy' ∧
      px' - (smmBoxOrigin b).1 = dx' ∧ py' - (smmBoxOrigin b).2 = dy' ∧
      ((dx + 1 = dx' ∧ dy = dy') ∨ (dx' + 1 = dx ∧ dy = dy') ∨
        (dx = dx' ∧ dy + 1 = dy') ∨ (dx = dx' ∧ dy' + 1 = dy)) ∧
      inBoxOpenInterior b (px', py') = true := by
  rw [smmAdj_eq_true, hsx, hsy] at hadj
  have ho' : inBoxOpenInterior b (px', py') = true := by
    rw [inBoxOpenInterior_eq_true]
    dsimp [smmBoxOrigin, smmScale] at hadj hnb ⊢; omega
  obtain ⟨dx', dy', h1, h2, h3, h4, hpx', hpy', hdx', hdy'⟩ := inBoxOpenInterior_coords ho'
  refine ⟨dx', dy', h1, h2, h3, h4, hpx', hpy', hdx', hdy', ?_, ho'⟩
  rw [hpx', hpy'] at hadj; omega

/-- Decomposes an adjacent open-interior destination `(px', py')` relative to `(px, py)`. -/
theorem inBoxOpenInterior_coords_adj {b : PlanarBox} {px py px' py' dx dy : ℕ}
    (hsx : px = (smmBoxOrigin b).1 + dx) (hsy : py = (smmBoxOrigin b).2 + dy)
    (hadj : smmAdj (px, py) (px', py') = true) (ho' : inBoxOpenInterior b (px', py') = true) :
    ∃ dx' dy' : ℕ, 1 ≤ dx' ∧ dx' ≤ 79 ∧ 1 ≤ dy' ∧ dy' ≤ 79 ∧
      px' = (smmBoxOrigin b).1 + dx' ∧ py' = (smmBoxOrigin b).2 + dy' ∧
      px' - (smmBoxOrigin b).1 = dx' ∧ py' - (smmBoxOrigin b).2 = dy' ∧
      ((dx + 1 = dx' ∧ dy = dy') ∨ (dx' + 1 = dx ∧ dy = dy') ∨
        (dx = dx' ∧ dy + 1 = dy') ∨ (dx = dx' ∧ dy' + 1 = dy)) := by
  obtain ⟨dx', dy', h1, h2, h3, h4, hpx', hpy', hdx', hdy'⟩ := inBoxOpenInterior_coords ho'
  rw [smmAdj_eq_true, hsx, hsy, hpx', hpy'] at hadj
  exact ⟨dx', dy', h1, h2, h3, h4, hpx', hpy', hdx', hdy', by omega⟩

theorem inBoxClosed_eq_true (b : PlanarBox) (pt : ℕ × ℕ) :
    inBoxClosed b pt = true ↔
      (16 * b.x + 8 ≤ pt.1 ∧ pt.1 ≤ 16 * (b.x + 5) + 8 ∧
        16 * b.y + 8 ≤ pt.2 ∧ pt.2 ≤ 16 * (b.y + 5) + 8) := by
  rw [inBoxClosed, decide_eq_true_eq]; dsimp [smmScale]; exact Iff.rfl

theorem inBoxCore_eq_true (b : PlanarBox) (pt : ℕ × ℕ) :
    inBoxCore b pt = true ↔
      (16 * b.x + 32 ≤ pt.1 ∧ pt.1 ≤ 16 * b.x + 64 ∧
        16 * b.y + 32 ≤ pt.2 ∧ pt.2 ≤ 16 * b.y + 64) := by
  rw [inBoxCore, decide_eq_true_eq]; dsimp [smmScale]; exact Iff.rfl

theorem onSegBool_eq_true (a b pt : ℕ × ℕ) :
    onSegBool a b pt = true ↔
      ((a.1 + 1 = b.1 ∧ a.2 = b.2) ∨ (b.1 + 1 = a.1 ∧ a.2 = b.2) ∨
        (a.1 = b.1 ∧ a.2 + 1 = b.2) ∨ (a.1 = b.1 ∧ b.2 + 1 = a.2)) ∧
      ((16 * a.1 + 8 = 16 * b.1 + 8 ∧ pt.1 = 16 * a.1 + 8 ∧
          min (16 * a.2 + 8) (16 * b.2 + 8) ≤ pt.2 ∧
          pt.2 ≤ max (16 * a.2 + 8) (16 * b.2 + 8)) ∨
       (16 * a.2 + 8 = 16 * b.2 + 8 ∧ pt.2 = 16 * a.2 + 8 ∧
          min (16 * a.1 + 8) (16 * b.1 + 8) ≤ pt.1 ∧
          pt.1 ≤ max (16 * a.1 + 8) (16 * b.1 + 8))) := by
  rw [onSegBool, Bool.and_eq_true, Bool.or_eq_true, gridAdj_eq, decide_eq_true_eq,
    decide_eq_true_eq, decide_eq_true_eq]
  dsimp [smmPtCoord, smmScale]
  exact Iff.rfl

/-- Maximum bounding coordinates `(width, height)` for a planar SMM compilation. -/
@[expose] def smmPlanarWidth (prob : ReachProblem ℕ IncDecNZPZLoc) : ℕ :=
  smmScale * (cellSize * (planarColsMax prob + 1)) + 16

/-- Maximum vertical bounding coordinate for a planar SMM compilation. -/
@[expose] def smmPlanarHeight (prob : ReachProblem ℕ IncDecNZPZLoc) : ℕ :=
  smmScale * (cellSize * (2 * maxVertexBound prob + 1)) + 16

/-! ### Cleanliness of `compileToPlanar` Wires and Points -/

private def localWireSimple (w : List (ℕ × ℕ)) : Bool :=
  match w.head?, w[w.length - 1]? with
  | some a, some b => !(a ∈ wireInterior w) && !(b ∈ wireInterior w)
  | _, _ => false

private def localWirePortsClean (bs : List PlanarBox) (w : List (ℕ × ℕ)) : Bool :=
  bs.all fun box => (wireInterior w).all fun p =>
    decide (p ≠ box.portPt .incIn ∧ p ≠ box.portPt .incOut ∧
      p ≠ box.portPt .pzIn ∧ p ≠ box.portPt .pzOut ∧
      p ≠ box.portPt .decNZIn ∧ p ≠ box.portPt .decNZOut)

private theorem xoverLocal_clean (o : XoverOrient) :
    ((xoverLocalWires o).all localWireSimple &&
      (xoverLocalWires o).all (localWirePortsClean xoverLocalBoxes)) = true := by
  cases o <;> decide +kernel

private theorem gadLocal_clean :
    (gadLocalWires.all localWireSimple &&
      gadLocalWires.all (localWirePortsClean [gadLocalBox 0])) = true := by
  decide +kernel

private theorem wireCell_clean (wk : WireCellKind) :
    (wireCellLocalWires wk).all localWireSimple = true := by
  cases wk <;> decide +kernel

theorem mem_wireInterior_mem_wire {p : ℕ × ℕ} {w : List (ℕ × ℕ)}
    (h : p ∈ wireInterior w) : p ∈ w := by
  simp only [wireInterior_eq] at h
  exact List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem mem_wire_not_wireInterior_end {p a b : ℕ × ℕ} {w : List (ℕ × ℕ)}
    (hab : wireEndsOf w = some (a, b))
    (hp : p ∈ w) (hnot : p ∉ wireInterior w) : p = a ∨ p = b := by
  simp only [wireEndsOf_eq] at hab
  cases w with
  | nil => simp at hp
  | cons hd tl =>
    cases tl with
    | nil =>
      simp only [List.head?_cons, List.length_singleton, Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      exact Or.inl (hp ▸ hab.1)
    | cons h2 tl2 =>
      have hhd : (hd :: h2 :: tl2).head? = some hd := rfl
      have hlst : (hd :: h2 :: tl2)[(hd :: h2 :: tl2).length - 1]? =
          some ((h2 :: tl2).getLast (by simp)) := by
        rw [List.getElem?_eq_getElem (by simp), List.getLast_eq_getElem]
        simp
      rw [hhd, hlst] at hab
      simp only [Option.some.injEq, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩
      rw [List.mem_cons] at hp
      rcases hp with rfl | htl
      · exact Or.inl rfl
      · by_cases hlast : p = (h2 :: tl2).getLast (by simp)
        · exact Or.inr hlast
        · exfalso; apply hnot
          simp only [wireInterior_eq]
          simp only [List.drop_succ_cons, List.drop_zero]
          have hidx : (h2 :: tl2).idxOf p < (h2 :: tl2).length - 1 := by
            have hin : p ∈ h2 :: tl2 := htl
            have hi := List.idxOf_lt_length_iff.2 hin
            by_contra hge
            have heq : (h2 :: tl2).idxOf p = (h2 :: tl2).length - 1 := by omega
            have hp_get := List.getElem_idxOf hi
            rw [List.getLast_eq_getElem] at hlast
            exact hlast (hp_get.symm.trans (by simp [heq]))
          have hi := List.idxOf_lt_length_iff.2 htl
          have hmem :
              (h2 :: tl2)[(h2 :: tl2).idxOf p] ∈ (h2 :: tl2).take ((h2 :: tl2).length - 1) :=
            List.mem_take_iff_getElem.2 ⟨(h2 :: tl2).idxOf p, Nat.lt_min.2 ⟨hidx, hi⟩, rfl⟩
          rwa [List.getElem_idxOf hi] at hmem

theorem compileToPlanar_wireInterior_bounds {prob : ReachProblem ℕ IncDecNZPZLoc}
    {w : List (ℕ × ℕ)} (hw : w ∈ (compileToPlanar prob).wires)
    {p : ℕ × ℕ} (hp : p ∈ wireInterior w) :
    p.2 % cellSize ≠ 39 := by
  simp only [compileToPlanar_eq] at hw
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hw
  rcases hw with ((⟨k, _, w₀, hw₀, rfl⟩ | ⟨c, _, r, _, hcw⟩) | ⟨r, _, hhb⟩) | ⟨c, _, hvb⟩
  · rw [shiftWire_wireInterior] at hp
    rcases List.mem_map.1 hp with ⟨q, hq, rfl⟩
    have hbd := (List.all_eq_true.1 gadLocal_wires_bounds) w₀ hw₀
    simp only [wireInRectBool_eq] at hbd
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hbd
    have hqbd := hbd.2 q hq
    simp only [shiftPt_eq, cellSize_eq]
    omega
  · simp only [cellWiresAt_eq] at hcw
    cases hxo : xoverOrientOpt prob c r with
    | some o =>
      rw [hxo, List.mem_map] at hcw
      rcases hcw with ⟨w₀, hw₀, rfl⟩
      rw [shiftWire_wireInterior] at hp
      rcases List.mem_map.1 hp with ⟨q, hq, rfl⟩
      have hbd := (List.all_eq_true.1 (xoverLocal_wires_bounds o)) w₀ hw₀
      simp only [wireInRectBool_eq] at hbd
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hbd
      have hqbd := hbd.2 q hq
      simp only [shiftPt_eq, cellSize_eq]
      omega
    | none =>
      rw [hxo] at hcw
      cases hwc : wireCellOpt prob c r with
      | none => rw [hwc] at hcw; cases hcw
      | some wk =>
        rw [hwc, List.mem_map] at hcw
        rcases hcw with ⟨w₀, hw₀, rfl⟩
        rw [shiftWire_wireInterior] at hp
        rcases List.mem_map.1 hp with ⟨q, hq, rfl⟩
        have hbd := (List.all_eq_true.1 (wireCell_wires_bounds wk)) w₀ hw₀
        simp only [wireInRectBool_eq] at hbd
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hbd
        have hqbd := hbd.2 q hq
        simp only [shiftPt_eq, cellSize_eq]
        omega
  · split_ifs at hhb
    · cases hhb
    · simp only [List.mem_map, List.mem_range] at hhb
      rcases hhb with ⟨c, _, rfl⟩
      simp [wireInterior_eq] at hp
  · simp only [List.mem_filter, List.mem_range] at hvb
    rcases hvb with ⟨r, _, rfl⟩
    simp [wireInterior_eq] at hp

theorem compileToPlanar_wireSimple {prob : ReachProblem ℕ IncDecNZPZLoc}
    {w : List (ℕ × ℕ)} (hw : w ∈ (compileToPlanar prob).wires)
    {a b : ℕ × ℕ} (hab : wireEndsOf w = some (a, b)) :
    a ∉ wireInterior w ∧ b ∉ wireInterior w := by
  simp only [compileToPlanar_eq] at hw
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hw
  rcases hw with ((⟨k, _, w₀, hw₀, rfl⟩ | ⟨c, _, r, _, hcw⟩) | ⟨r, _, hhb⟩) | ⟨c, _, hvb⟩
  · have hs := (List.all_eq_true.1 ((Bool.and_eq_true _ _).mp gadLocal_clean).1) w₀ hw₀
    dsimp [localWireSimple] at hs
    simp only [wireEndsOf_eq, shiftWire_eq] at hab
    rw [List.head?_map, List.length_map, List.getElem?_map] at hab
    cases h1 : w₀.head? <;> cases h2 : w₀[w₀.length - 1]? <;> rw [h1, h2] at hab hs
    · cases hab
    · cases hab
    · cases hab
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hab
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hs
      rw [shiftWire_wireInterior]
      rcases hab with ⟨rfl, rfl⟩
      exact
        ⟨fun h => by
          rcases List.mem_map.1 h with ⟨q, hq, heq⟩; exact hs.1 (shiftPt_inj heq ▸ hq),
         fun h => by
          rcases List.mem_map.1 h with ⟨q, hq, heq⟩; exact hs.2 (shiftPt_inj heq ▸ hq)⟩
  · simp only [cellWiresAt_eq] at hcw
    cases hxo : xoverOrientOpt prob c r with
    | some o =>
      rw [hxo, List.mem_map] at hcw
      rcases hcw with ⟨w₀, hw₀, rfl⟩
      have hs := (List.all_eq_true.1 ((Bool.and_eq_true _ _).mp (xoverLocal_clean o)).1) w₀ hw₀
      dsimp [localWireSimple] at hs
      simp only [wireEndsOf_eq, shiftWire_eq] at hab
      rw [List.head?_map, List.length_map, List.getElem?_map] at hab
      cases h1 : w₀.head? <;> cases h2 : w₀[w₀.length - 1]? <;> rw [h1, h2] at hab hs
      · cases hab
      · cases hab
      · cases hab
      · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hab
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hs
        rw [shiftWire_wireInterior]
        rcases hab with ⟨rfl, rfl⟩
        exact
          ⟨fun h => by
            rcases List.mem_map.1 h with ⟨q, hq, heq⟩; exact hs.1 (shiftPt_inj heq ▸ hq),
           fun h => by
            rcases List.mem_map.1 h with ⟨q, hq, heq⟩; exact hs.2 (shiftPt_inj heq ▸ hq)⟩
    | none =>
      rw [hxo] at hcw
      cases hwc : wireCellOpt prob c r with
      | none => rw [hwc] at hcw; cases hcw
      | some wk =>
        rw [hwc, List.mem_map] at hcw
        rcases hcw with ⟨w₀, hw₀, rfl⟩
        have hs := (List.all_eq_true.1 (wireCell_clean wk)) w₀ hw₀
        dsimp [localWireSimple] at hs
        simp only [wireEndsOf_eq, shiftWire_eq] at hab
        rw [List.head?_map, List.length_map, List.getElem?_map] at hab
        cases h1 : w₀.head? <;> cases h2 : w₀[w₀.length - 1]? <;> rw [h1, h2] at hab hs
        · cases hab
        · cases hab
        · cases hab
        · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hab
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hs
          rw [shiftWire_wireInterior]
          rcases hab with ⟨rfl, rfl⟩
          exact
            ⟨fun h => by
              rcases List.mem_map.1 h with ⟨q, hq, heq⟩; exact hs.1 (shiftPt_inj heq ▸ hq),
             fun h => by
              rcases List.mem_map.1 h with ⟨q, hq, heq⟩; exact hs.2 (shiftPt_inj heq ▸ hq)⟩
  · split_ifs at hhb
    · cases hhb
    · simp only [List.mem_map, List.mem_range] at hhb
      rcases hhb with ⟨c, _, rfl⟩
      simp [wireInterior_eq]
  · simp only [List.mem_filter, List.mem_range] at hvb
    rcases hvb with ⟨r, _, rfl⟩
    simp [wireInterior_eq]

theorem allWirePairs_disjoint_mem : ∀ {ws : List (List (ℕ × ℕ))},
    allWirePairs ws = true →
    ∀ {w₁ w₂ : List (ℕ × ℕ)}, w₁ ∈ ws → w₂ ∈ ws → w₁ ≠ w₂ →
      ∀ p ∈ wireInterior w₁, p ∉ w₂ := by
  intro ws hws
  induction ws with
  | nil => intro _ _ h; cases h
  | cons w ws ih =>
    simp only [allWirePairs_cons, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      List.any_eq_false, decide_eq_true_eq] at hws
    intro w₁ w₂ hw₁ hw₂ hne p hp hm
    simp only [List.mem_cons] at hw₁ hw₂
    rcases hw₁ with rfl | hw₁ <;> rcases hw₂ with rfl | hw₂
    · exact hne rfl
    · exact (hws.1 w₂ hw₂).1 p hp p hm rfl
    · exact (hws.1 w₁ hw₁).2 p hp p hm rfl
    · exact ih hws.2 hw₁ hw₂ hne p hp hm

private theorem box_in_cell_or_gad {prob : ReachProblem ℕ IncDecNZPZLoc} {b : PlanarBox}
    (hb : b ∈ (compileToPlanar prob).boxes) :
    (∃ k, b = shiftBox (cellSize * (1 + 6 * k)) 0
        (gadLocalBox (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).init)) ∨
    (∃ c r o b₀, xoverOrientOpt prob c r = some o ∧ b₀ ∈ xoverLocalBoxes ∧
      b = shiftBox (cellSize * c) (cellSize * r) b₀) := by
  simp only [compileToPlanar_eq] at hb
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hb
  rcases hb with ⟨k, _, rfl⟩ | ⟨c, _, r, _, hxb⟩
  · exact Or.inl ⟨k, rfl⟩
  · simp only [xoverBoxesAt_eq] at hxb
    cases hxo : xoverOrientOpt prob c r with
    | none => rw [hxo] at hxb; cases hxb
    | some o =>
      rw [hxo, List.mem_map] at hxb
      rcases hxb with ⟨b₀, hb₀, rfl⟩
      exact Or.inr ⟨c, r, o, b₀, hxo, hb₀, rfl⟩

private theorem portPt_shift_gad_init (dx dy x y i₁ i₂ : ℕ) (loc : IncDecNZPZLoc) :
    (shiftBox dx dy ⟨x, y, i₁⟩).portPt loc = (shiftBox dx dy ⟨x, y, i₂⟩).portPt loc := by
  cases loc <;> rfl

theorem compileToPlanar_pointsClean (prob : ReachProblem ℕ IncDecNZPZLoc) :
    ∀ p ∈ (compileToPlanar prob).points, ∀ w ∈ (compileToPlanar prob).wires,
      p ∉ wireInterior w := by
  have hv := compileToPlanar_isValid prob
  simp only [PlanarLayout.isValid_eq] at hv
  simp only [Bool.and_eq_true] at hv
  have hwp := hv.1.1.2
  intro p hp w hw hpint
  simp only [PlanarLayout.points_eq] at hp
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap, or_assoc] at hp
  rcases hp with rfl | rfl | ⟨b, hb, hbp⟩ | ⟨w', hw', hwp'⟩
  · have hbd := compileToPlanar_wireInterior_bounds hw hpint
    simp only [compileToPlanar_eq, cellSize_eq] at hbd; omega
  · have hbd := compileToPlanar_wireInterior_bounds hw hpint
    simp only [compileToPlanar_eq, cellSize_eq] at hbd; omega
  · have hloc_ex : ∃ loc : IncDecNZPZLoc, p = b.portPt loc := by
      simp only [List.not_mem_nil, or_false] at hbp
      rcases hbp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨.incIn, rfl⟩
      · exact ⟨.incOut, rfl⟩
      · exact ⟨.decNZIn, rfl⟩
      · exact ⟨.decNZOut, rfl⟩
      · exact ⟨.pzIn, rfl⟩
      · exact ⟨.pzOut, rfl⟩
    rcases hloc_ex with ⟨loc, rfl⟩
    simp only [compileToPlanar_eq] at hw
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hw
    rcases hw with ((⟨k, _, w₀, hw₀, rfl⟩ | ⟨c, _, r, _, hcw⟩) | ⟨r, _, hhb⟩) | ⟨c, _, hvb⟩
    · rw [shiftWire_wireInterior] at hpint
      rcases List.mem_map.1 hpint with ⟨q, hq, hqeq⟩
      have hqbd := List.all_eq_true.1
        ((Bool.and_eq_true _ _).mp ((List.all_eq_true.1 gadLocal_wires_bounds) w₀ hw₀)).2 q hq
      rw [decide_eq_true_eq] at hqbd
      have hq1 : (b.portPt loc).1 = 40 * (1 + 6 * k) + q.1 := by
        rw [← hqeq]; simp only [shiftPt_eq, cellSize_eq]
      have hq2 : (b.portPt loc).2 = q.2 := by
        rw [← hqeq]; simp [shiftPt_eq]
      rcases box_in_cell_or_gad hb with ⟨k', rfl⟩ | ⟨c', r', o', b₀, hxo, hb₀, rfl⟩
      · have hk' : k' = k := by
          simp only [shiftBox_eq, gadLocalBox_eq, PlanarBox.portPt_eq, cellSize_eq] at hq1
          cases loc <;> simp only at hq1 <;> omega
        subst hk'
        have hc := (List.all_eq_true.1 ((Bool.and_eq_true _ _).mp gadLocal_clean).2) w₀ hw₀
        have hc0 := (List.all_eq_true.1 ((List.all_eq_true.1 hc) (gadLocalBox 0) (by simp))) q hq
        simp only [gadLocalBox_eq] at hqeq
        rw [portPt_shift_gad_init (cellSize * (1 + 6 * k')) 0 100 15 _ 0 loc,
          shiftBox_portPt] at hqeq
        have heq_q : q = (gadLocalBox 0).portPt loc := shiftPt_inj hqeq
        rw [heq_q] at hc0
        cases loc <;> simp [gadLocalBox_eq, PlanarBox.portPt_eq] at hc0
      · have hxbd := xoverLocal_boxes_bounds b₀ hb₀
        have hr0 : r' = 0 := by
          simp only [shiftBox_eq, PlanarBox.portPt_eq, cellSize_eq] at hq2
          cases loc <;> simp only at hq2 <;> omega
        subst hr0
        simp only [xoverOrientOpt_eq] at hxo; cases hxo
    · simp only [cellWiresAt_eq] at hcw
      cases hxo : xoverOrientOpt prob c r with
      | some o =>
        rw [hxo, List.mem_map] at hcw
        rcases hcw with ⟨w₀, hw₀, rfl⟩
        rw [shiftWire_wireInterior] at hpint
        rcases List.mem_map.1 hpint with ⟨q, hq, hqeq⟩
        have hqbd := List.all_eq_true.1 ((Bool.and_eq_true _ _).mp
          ((List.all_eq_true.1 (xoverLocal_wires_bounds o)) w₀ hw₀)).2 q hq
        rw [decide_eq_true_eq] at hqbd
        rcases box_in_cell_or_gad hb with ⟨k', rfl⟩ | ⟨c', r', o', b₀, hxo', hb₀, rfl⟩
        · have hqy := congrArg Prod.snd hqeq.symm
          simp only [shiftBox_eq, gadLocalBox_eq, PlanarBox.portPt_eq, shiftPt_eq,
            cellSize_eq] at hqy
          have hr0 : r = 0 := by cases loc <;> simp only at hqy <;> omega
          subst hr0; simp only [xoverOrientOpt_eq] at hxo; cases hxo
        · have hc' : c' = c ∧ r' = r := by
            have hxbd := xoverLocal_boxes_bounds b₀ hb₀
            have hqeq' : (shiftBox (cellSize * c') (cellSize * r') b₀).portPt loc =
                (40 * c + q.1, 40 * r + q.2) := by
              simpa [shiftPt_eq, cellSize_eq] using hqeq.symm
            simp only [shiftBox_eq, PlanarBox.portPt_eq, cellSize_eq] at hqeq'
            cases loc <;> simp only [Prod.mk.injEq] at hqeq' <;> omega
          rcases hc' with ⟨rfl, rfl⟩
          have heq_q : q = b₀.portPt loc := by
            rw [shiftBox_portPt] at hqeq
            exact shiftPt_inj hqeq
          have hc := (List.all_eq_true.1 ((Bool.and_eq_true _ _).mp (xoverLocal_clean o)).2) w₀ hw₀
          have hc0 := (List.all_eq_true.1 ((List.all_eq_true.1 hc) b₀ hb₀)) q hq
          rw [heq_q] at hc0
          cases loc <;> simp at hc0
      | none =>
        rw [hxo] at hcw
        cases hwc : wireCellOpt prob c r with
        | none => rw [hwc] at hcw; cases hcw
        | some wk =>
          rw [hwc, List.mem_map] at hcw
          rcases hcw with ⟨w₀, hw₀, rfl⟩
          rw [shiftWire_wireInterior] at hpint
          rcases List.mem_map.1 hpint with ⟨q, hq, hqeq⟩
          have hqbd := List.all_eq_true.1 ((Bool.and_eq_true _ _).mp
            ((List.all_eq_true.1 (wireCell_wires_bounds wk)) w₀ hw₀)).2 q hq
          rw [decide_eq_true_eq] at hqbd
          rcases box_in_cell_or_gad hb with ⟨k', rfl⟩ | ⟨c', r', o', b₀, hxo', hb₀, rfl⟩
          · have hqy := congrArg Prod.snd hqeq.symm
            simp only [shiftBox_eq, gadLocalBox_eq, PlanarBox.portPt_eq, shiftPt_eq,
              cellSize_eq] at hqy
            have hr0 : r = 0 := by cases loc <;> simp only at hqy <;> omega
            subst hr0; simp only [wireCellOpt_eq] at hwc; cases hwc
          · have hc' : c' = c ∧ r' = r := by
              have hxbd := xoverLocal_boxes_bounds b₀ hb₀
              have hqeq' : (shiftBox (cellSize * c') (cellSize * r') b₀).portPt loc =
                  (40 * c + q.1, 40 * r + q.2) := by
                simpa [shiftPt_eq, cellSize_eq] using hqeq.symm
              simp only [shiftBox_eq, PlanarBox.portPt_eq, cellSize_eq] at hqeq'
              cases loc <;> simp only [Prod.mk.injEq] at hqeq' <;> omega
            rcases hc' with ⟨rfl, rfl⟩
            rw [hxo] at hxo'; cases hxo'
    · split_ifs at hhb
      · cases hhb
      · simp only [List.mem_map, List.mem_range] at hhb
        rcases hhb with ⟨c, _, rfl⟩
        simp [wireInterior_eq] at hpint
    · simp only [List.mem_filter, List.mem_range] at hvb
      rcases hvb with ⟨r, _, rfl⟩
      simp [wireInterior_eq] at hpint
  · by_cases hweq : w = w'
    · subst hweq
      cases h1 : w.head? <;> cases h2 : w[w.length - 1]? <;> rw [h1, h2] at hwp'
      · cases hwp'
      · cases hwp'
      · cases hwp'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwp'
        have hs := compileToPlanar_wireSimple hw (by simp only [wireEndsOf_eq]; rw [h1, h2])
        rcases hwp' with rfl | rfl <;> [exact hs.1 hpint; exact hs.2 hpint]
    · have hnm := allWirePairs_disjoint_mem hwp hw hw' hweq p hpint
      cases h1 : w'.head? <;> cases h2 : w'[w'.length - 1]? <;> rw [h1, h2] at hwp'
      · cases hwp'
      · cases hwp'
      · cases hwp'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwp'
        rcases hwp' with rfl | rfl
        · exact hnm (List.mem_of_head? h1)
        · exact hnm (List.mem_of_getElem? h2)

/-! ### Wire and Box Geometry Helpers -/

theorem smmPtCoord_inj {a b : ℕ × ℕ} (h : smmPtCoord a = smmPtCoord b) : a = b := by
  dsimp [smmPtCoord, smmScale] at h
  have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
  ext <;> omega

theorem validSeg_no_boxOpenInterior {b : PlanarBox} {p q pt : ℕ × ℕ}
    (hp : b.containsBlocked p = false) (hq : b.containsBlocked q = false)
    (hseg : onSegBool p q pt = true) : inBoxOpenInterior b pt = false := by
  rw [onSegBool_eq_true] at hseg
  rw [inBoxOpenInterior_eq_false]
  rintro ⟨hx1, hx2, hy1, hy2⟩
  simp only [PlanarBox.containsBlocked_eq, PlanarBox.portPt_eq] at hp hq
  simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not,
    decide_eq_true_eq, Prod.ext_iff] at hp hq
  rcases hseg.2 with ⟨heqx, hptx, hmy1, hmy2⟩ | ⟨heqy, hpty, hmx1, hmx2⟩
  · rw [hptx] at hx1 hx2
    have hpx : b.x + 1 ≤ p.1 ∧ p.1 ≤ b.x + 4 := by omega
    have hqx : b.x + 1 ≤ q.1 ∧ q.1 ≤ b.x + 4 := by omega
    rcases hseg.1 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
    · omega
    · omega
    · by_cases hp_in : b.y + 1 ≤ p.2 ∧ p.2 ≤ b.y + 4
      · rcases hp with hp | hp
        · exact hp ⟨by omega, by omega, by omega, by omega⟩
        · omega
      · have hq_in : b.y + 1 ≤ q.2 ∧ q.2 ≤ b.y + 4 := by omega
        rcases hq with hq | hq
        · exact hq ⟨by omega, by omega, by omega, by omega⟩
        · omega
    · by_cases hq_in : b.y + 1 ≤ q.2 ∧ q.2 ≤ b.y + 4
      · rcases hq with hq | hq
        · exact hq ⟨by omega, by omega, by omega, by omega⟩
        · omega
      · have hp_in : b.y + 1 ≤ p.2 ∧ p.2 ≤ b.y + 4 := by omega
        rcases hp with hp | hp
        · exact hp ⟨by omega, by omega, by omega, by omega⟩
        · omega
  · rw [hpty] at hy1 hy2
    have hpy : b.y + 1 ≤ p.2 ∧ p.2 ≤ b.y + 4 := by omega
    have hqy : b.y + 1 ≤ q.2 ∧ q.2 ≤ b.y + 4 := by omega
    rcases hseg.1 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, _⟩ | ⟨_, _⟩
    · by_cases hp_in : b.x + 1 ≤ p.1 ∧ p.1 ≤ b.x + 4
      · rcases hp with hp | hp
        · exact hp ⟨by omega, by omega, by omega, by omega⟩
        · omega
      · have hq_in : b.x + 1 ≤ q.1 ∧ q.1 ≤ b.x + 4 := by omega
        rcases hq with hq | hq
        · exact hq ⟨by omega, by omega, by omega, by omega⟩
        · omega
    · by_cases hq_in : b.x + 1 ≤ q.1 ∧ q.1 ≤ b.x + 4
      · rcases hq with hq | hq
        · exact hq ⟨by omega, by omega, by omega, by omega⟩
        · omega
      · have hp_in : b.x + 1 ≤ p.1 ∧ p.1 ≤ b.x + 4 := by omega
        rcases hp with hp | hp
        · exact hp ⟨by omega, by omega, by omega, by omega⟩
        · omega
    · omega
    · omega

theorem validWire_no_boxOpenInterior {prob : ReachProblem ℕ IncDecNZPZLoc}
    {w : List (ℕ × ℕ)} (hw : w ∈ (compileToPlanar prob).wires) {pt : ℕ × ℕ}
    (hon : onWireBool w pt = true) (b : PlanarBox) (hb : b ∈ (compileToPlanar prob).boxes) :
    inBoxOpenInterior b pt = false := by
  have hv := compileToPlanar_isValid prob
  simp only [PlanarLayout.isValid_eq] at hv
  simp only [Bool.and_eq_true] at hv
  have hvw := List.all_eq_true.1 hv.1.1.1.2 w hw
  have hpts := ((Bool.and_eq_true _ _).mp hvw).2
  dsimp [onWireBool] at hon
  simp only [List.any_eq_true, List.mem_range] at hon
  rcases hon with ⟨i, _, hseg⟩
  cases h1 : w[i]? with
  | none => rw [h1] at hseg; cases hseg
  | some p =>
    cases h2 : w[i + 1]? with
    | none => rw [h1, h2] at hseg; cases hseg
    | some q =>
      rw [h1, h2] at hseg
      have hp : b.containsBlocked p = false := by
        have hp' := List.all_eq_true.1 (List.all_eq_true.1 hpts p (List.mem_of_getElem? h1)) b hb
        simpa using hp'
      have hq : b.containsBlocked q = false := by
        have hq' := List.all_eq_true.1 (List.all_eq_true.1 hpts q (List.mem_of_getElem? h2)) b hb
        simpa using hq'
      exact validSeg_no_boxOpenInterior hp hq hseg

theorem boxes_core_offscreen {prob : ReachProblem ℕ IncDecNZPZLoc}
    {b₁ b₂ : PlanarBox} (hb₁ : b₁ ∈ (compileToPlanar prob).boxes)
    (hb₂ : b₂ ∈ (compileToPlanar prob).boxes) (hne : b₁ ≠ b₂)
    {p₁ p₂ : ℕ × ℕ} (hc₁ : inBoxCore b₁ p₁ = true) (hc₂ : inBoxCore b₂ p₂ = true) :
    smmInScreen p₁.1 p₁.2 p₂.1 p₂.2 = false := by
  have hv := compileToPlanar_isValid prob
  simp only [PlanarLayout.isValid_eq] at hv
  simp only [Bool.and_eq_true] at hv
  have hd : b₁.disjoint b₂ = true := by
    have hall : ∀ bs : List PlanarBox, allBoxPairs bs = true →
        ∀ a ∈ bs, ∀ c ∈ bs, a ≠ c → a.disjoint c = true := by
      intro bs
      induction bs with
      | nil => intro _ _ h; cases h
      | cons x xs ih =>
        intro hx a ha c hc hac
        simp only [allBoxPairs_cons, Bool.and_eq_true, List.all_eq_true] at hx
        simp only [List.mem_cons] at ha hc
        rcases ha with rfl | ha <;> rcases hc with rfl | hc
        · exact absurd rfl hac
        · exact hx.1 c hc
        · have hdis := hx.1 a ha
          simp only [PlanarBox.disjoint_eq, decide_eq_true_eq] at hdis ⊢
          omega
        · exact ih hx.2 a ha c hc hac
    exact hall _ hv.1.1.1.1 b₁ hb₁ b₂ hb₂ hne
  rw [PlanarBox.disjoint_eq, decide_eq_true_eq] at hd
  rw [inBoxCore_eq_true] at hc₁ hc₂
  rw [smmInScreen_eq_false]
  rcases hd with h | h | h | h <;> omega

theorem inBoxClosed_disjoint {prob : ReachProblem ℕ IncDecNZPZLoc}
    {b₁ b₂ : PlanarBox} (hb₁ : b₁ ∈ (compileToPlanar prob).boxes)
    (hb₂ : b₂ ∈ (compileToPlanar prob).boxes) (hne : b₁ ≠ b₂)
    {pt : ℕ × ℕ} (h₁ : inBoxClosed b₁ pt = true) (h₂ : inBoxClosed b₂ pt = true) : False := by
  have hv := compileToPlanar_isValid prob
  simp only [PlanarLayout.isValid_eq] at hv
  simp only [Bool.and_eq_true] at hv
  have hall : ∀ bs : List PlanarBox, allBoxPairs bs = true →
      ∀ a ∈ bs, ∀ c ∈ bs, a ≠ c → a.disjoint c = true := by
    intro bs; induction bs with
    | nil => intro _ _ h; cases h
    | cons x xs ih =>
      intro hx a ha c hc hac
      simp only [allBoxPairs_cons, Bool.and_eq_true, List.all_eq_true] at hx
      simp only [List.mem_cons] at ha hc
      rcases ha with rfl | ha <;> rcases hc with rfl | hc
      · exact absurd rfl hac
      · exact hx.1 c hc
      · have hdis := hx.1 a ha
        simp only [PlanarBox.disjoint_eq, decide_eq_true_eq] at hdis ⊢; omega
      · exact ih hx.2 a ha c hc hac
  have hd := hall _ hv.1.1.1.1 b₁ hb₁ b₂ hb₂ hne
  rw [PlanarBox.disjoint_eq, decide_eq_true_eq] at hd
  rw [inBoxClosed_eq_true] at h₁ h₂
  rcases hd with h | h | h | h <;> omega

/-! ### Wire Soundness Invariant -/

/-- Soundness location invariant outside box interiors in any `compileToPlanar` embedding. -/
@[expose] def WireLocSound (prob : ReachProblem ℕ IncDecNZPZLoc) (v : ℕ) (pt : ℕ × ℕ) : Prop :=
  let L := compileToPlanar prob
  (∀ b ∈ L.boxes, inBoxOpenInterior b pt = false) ∧
  ((∃ p ∈ L.points, pt = smmPtCoord p ∧ v = L.ptId p) ∨
   (∃ w ∈ L.wires, ∃ a b, wireEndsOf w = some (a, b) ∧
     onWireBool w pt = true ∧ (v = L.ptId a ∨ v = L.ptId b)))

theorem wireEndsOf_of_valid {boxes : List PlanarBox} {w : List (ℕ × ℕ)}
    (hw : validWire boxes w = true) : ∃ a b, wireEndsOf w = some (a, b) := by
  simp only [validWire_eq] at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  have hlen : 2 ≤ w.length := hw.1.1
  cases h1 : w.head? with
  | none =>
    cases w with
    | nil => simp at hlen
    | cons _ _ => simp at h1
  | some a =>
    cases h2 : w[w.length - 1]? with
    | none =>
      have : w.length - 1 < w.length := by omega
      rw [List.getElem?_eq_getElem this] at h2; cases h2
    | some b => exact ⟨a, b, by simp only [wireEndsOf_eq]; rw [h1, h2]⟩

theorem onWireBool_mem_pt {w : List (ℕ × ℕ)} {p : ℕ × ℕ}
    (hon : onWireBool w (smmPtCoord p) = true) : p ∈ w := by
  dsimp [onWireBool] at hon
  simp only [List.any_eq_true, List.mem_range] at hon
  rcases hon with ⟨i, _, hseg⟩
  cases h1 : w[i]? with
  | none => rw [h1] at hseg; cases hseg
  | some a =>
    cases h2 : w[i + 1]? with
    | none => rw [h1, h2] at hseg; cases hseg
    | some b =>
      rw [h1, h2] at hseg
      rw [onSegBool_eq_true] at hseg
      dsimp [smmPtCoord, smmScale] at hseg
      have hp : (p.1 = a.1 ∧ p.2 = a.2) ∨ (p.1 = b.1 ∧ p.2 = b.2) := by
        rcases hseg.2 with ⟨heq1, heq2, hmin, hmax⟩ | ⟨heq1, heq2, hmin, hmax⟩ <;> omega
      rcases hp with ⟨h1p, h2p⟩ | ⟨h1p, h2p⟩
      · exact (Prod.ext h1p h2p) ▸ List.mem_of_getElem? h1
      · exact (Prod.ext h1p h2p) ▸ List.mem_of_getElem? h2

private theorem wireEnd_reach_pt {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ} {v : ℕ}
    {p : ℕ × ℕ} (hp : p ∈ (compileToPlanar prob).points)
    (hws : WireLocSound prob v (smmPtCoord p)) :
    SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system ⟨qs, v⟩
      ⟨qs, (compileToPlanar prob).ptId p⟩ := by
  rcases hws.2 with ⟨q, _, hqe, rfl⟩ | ⟨w, hw, a, b, hab, hon, hv⟩
  · rw [smmPtCoord_inj hqe]; exact Relation.ReflTransGen.refl
  · have hpm : p ∈ w := onWireBool_mem_pt hon
    have hnot : p ∉ wireInterior w := compileToPlanar_pointsClean prob p hp w hw
    rcases mem_wire_not_wireInterior_end hab hpm hnot with rfl | rfl
    · rcases hv with rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single (wire_step_bwd (compileToPlanar prob) hw hab qs)
    · rcases hv with rfl | rfl
      · exact Relation.ReflTransGen.single (wire_step_fwd (compileToPlanar prob) hw hab qs)
      · exact Relation.ReflTransGen.refl

theorem wireLocSound_init (prob : ReachProblem ℕ IncDecNZPZLoc) :
    WireLocSound prob (compileToPlanar prob).toReachProblem.start
      (smmPtCoord (compileToPlanar prob).startPt) := by
  refine ⟨fun b hb => ?_, Or.inl ⟨_, mem_points_start _, rfl, rfl⟩⟩
  have hv := compileToPlanar_isValid prob
  simp only [PlanarLayout.isValid_eq] at hv
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hv
  have hnb := hv.1.2 b hb
  rw [inBoxOpenInterior_eq_false]
  dsimp [smmPtCoord, smmScale]
  rintro ⟨h1, h2, h3, h4⟩
  simp only [PlanarBox.containsBlocked_eq, PlanarBox.portPt_eq] at hnb
  simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not,
    decide_eq_true_eq, Prod.ext_iff] at hnb
  rcases hnb with h | h <;> omega

theorem wireLocSound_goal {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ} {v : ℕ}
    (hws : WireLocSound prob v (smmPtCoord (compileToPlanar prob).goalPt)) :
    SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system ⟨qs, v⟩
      ⟨qs, (compileToPlanar prob).toReachProblem.goal⟩ :=
  wireEnd_reach_pt (mem_points_goal _) hws

theorem wireLocSound_enterPort {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ} {v : ℕ}
    {b : PlanarBox} (hb : b ∈ (compileToPlanar prob).boxes) (loc : IncDecNZPZLoc)
    (hws : WireLocSound prob v (smmPtCoord (b.portPt loc))) :
    SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system ⟨qs, v⟩
      ⟨qs, (compileToPlanar prob).ptId (b.portPt loc)⟩ :=
  wireEnd_reach_pt (mem_points_port _ hb loc) hws

theorem wireLocSound_of_port {prob : ReachProblem ℕ IncDecNZPZLoc}
    {b : PlanarBox} (hb : b ∈ (compileToPlanar prob).boxes) (loc : IncDecNZPZLoc) :
    WireLocSound prob ((compileToPlanar prob).ptId (b.portPt loc))
      (smmPtCoord (b.portPt loc)) := by
  refine ⟨fun b' hb' => ?_, Or.inl ⟨b.portPt loc, mem_points_port _ hb loc, rfl, rfl⟩⟩
  rw [inBoxOpenInterior_eq_false]
  dsimp [smmPtCoord, smmScale]
  have hv := compileToPlanar_isValid prob
  simp only [PlanarLayout.isValid_eq] at hv
  simp only [Bool.and_eq_true] at hv
  by_cases heq : b = b'
  · subst heq; cases loc <;> simp only [PlanarBox.portPt_eq] <;> omega
  · have hd : b.disjoint b' = true := by
      have hall : ∀ bs : List PlanarBox, allBoxPairs bs = true →
          ∀ x ∈ bs, ∀ y ∈ bs, x ≠ y → x.disjoint y = true := by
        intro bs; induction bs with
        | nil => intro _ _ h; cases h
        | cons u us ih =>
          intro hu x hx y hy hxy
          simp only [allBoxPairs_cons, Bool.and_eq_true, List.all_eq_true] at hu
          simp only [List.mem_cons] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact absurd rfl hxy
          · exact hu.1 y hy
          · have hd' := hu.1 x hx
            simp only [PlanarBox.disjoint_eq, decide_eq_true_eq] at hd' ⊢; omega
          · exact ih hu.2 x hx y hy hxy
      exact hall _ hv.1.1.1.1 b hb b' hb' heq
    rw [PlanarBox.disjoint_eq, decide_eq_true_eq] at hd
    cases loc <;> simp only [PlanarBox.portPt_eq] <;> omega

private theorem seg_adj_same_endpoints {p₁ q₁ p₂ q₂ pt pt' : ℕ × ℕ}
    (hadj : smmAdj pt pt' = true)
    (hs1 : onSegBool p₁ q₁ pt = true) (hs2 : onSegBool p₂ q₂ pt' = true)
    (hnv1 : pt.1 % smmScale ≠ 8 ∨ pt.2 % smmScale ≠ 8)
    (hnv2 : pt'.1 % smmScale ≠ 8 ∨ pt'.2 % smmScale ≠ 8) :
    (p₁ = p₂ ∧ q₁ = q₂) ∨ (p₁ = q₂ ∧ q₁ = p₂) := by
  rw [smmAdj_eq_true] at hadj
  rw [onSegBool_eq_true] at hs1 hs2
  dsimp [smmScale] at hnv1 hnv2
  rcases hs1.2 with ⟨hx1, hpt1, hmin1, hmax1⟩ | ⟨hy1, hpt1, hmin1, hmax1⟩ <;>
    rcases hs2.2 with ⟨hx2, hpt2, hmin2, hmax2⟩ | ⟨hy2, hpt2, hmin2, hmax2⟩
  · have heq : p₁.1 = p₂.1 := by rcases hadj with h | h | h | h <;> omega
    have hpy : min p₁.2 q₁.2 = min p₂.2 q₂.2 ∧ max p₁.2 q₁.2 = max p₂.2 q₂.2 := by
      rcases hs1.1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, ha1⟩ | ⟨_, ha1⟩ <;>
        rcases hs2.1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, ha2⟩ | ⟨_, ha2⟩ <;> omega
    rcases hs1.1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨ha1x, _⟩ | ⟨ha1x, _⟩ <;>
      rcases hs2.1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨ha2x, _⟩ | ⟨ha2x, _⟩ <;>
      · simp only [Prod.ext_iff]; omega
  · exfalso; rcases hadj with h | h | h | h <;> omega
  · exfalso; rcases hadj with h | h | h | h <;> omega
  · have heq : p₁.2 = p₂.2 := by rcases hadj with h | h | h | h <;> omega
    have hpx : min p₁.1 q₁.1 = min p₂.1 q₂.1 ∧ max p₁.1 q₁.1 = max p₂.1 q₂.1 := by
      rcases hs1.1 with ⟨ha1, _⟩ | ⟨ha1, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases hs2.1 with ⟨ha2, _⟩ | ⟨ha2, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rcases hs1.1 with ⟨_, ha1y⟩ | ⟨_, ha1y⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases hs2.1 with ⟨_, ha2y⟩ | ⟨_, ha2y⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      · simp only [Prod.ext_iff]; omega

private theorem onSeg_adj_vertex_mem {p q pt r : ℕ × ℕ}
    (hadj : smmAdj (smmPtCoord r) pt = true) (hs : onSegBool p q pt = true)
    (hnon : pt.1 % smmScale ≠ 8 ∨ pt.2 % smmScale ≠ 8) : r = p ∨ r = q := by
  rw [smmAdj_eq_true] at hadj
  rw [onSegBool_eq_true] at hs
  dsimp [smmPtCoord, smmScale] at hadj hnon
  rw [Prod.ext_iff, Prod.ext_iff]
  rcases hs.2 with ⟨hx, hpx, hmin, hmax⟩ | ⟨hy, hpy, hmin, hmax⟩
  · rw [hpx] at hadj hnon
    rcases hadj with h | h | h | h <;> omega
  · rw [hpy] at hadj hnon
    rcases hadj with h | h | h | h <;> omega

private theorem wireLocSound_from_vertex {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ}
    {v : ℕ} {r pt' : ℕ × ℕ} (hr : r ∈ (compileToPlanar prob).points)
    (hws : WireLocSound prob v (smmPtCoord r))
    (hadj : smmAdj (smmPtCoord r) pt' = true)
    (hout : ∀ b ∈ (compileToPlanar prob).boxes, inBoxOpenInterior b pt' = false)
    {w' : List (ℕ × ℕ)} (hw' : w' ∈ (compileToPlanar prob).wires)
    (hon' : onWireBool w' pt' = true) :
    ∃ v', SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system ⟨qs, v⟩ ⟨qs, v'⟩ ∧
      WireLocSound prob v' pt' := by
  have hre := wireEnd_reach_pt (qs := qs) hr hws
  have hnon' : pt'.1 % smmScale ≠ 8 ∨ pt'.2 % smmScale ≠ 8 := by
    rw [smmAdj_eq_true] at hadj
    dsimp [smmPtCoord, smmScale] at hadj ⊢
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hv := compileToPlanar_isValid prob
  simp only [PlanarLayout.isValid_eq] at hv
  simp only [Bool.and_eq_true] at hv
  have hvw' := List.all_eq_true.1 hv.1.1.1.2 w' hw'
  obtain ⟨a', b', hab'⟩ := wireEndsOf_of_valid hvw'
  dsimp [onWireBool] at hon'
  simp only [List.any_eq_true, List.mem_range] at hon'
  rcases hon' with ⟨i, _, hseg⟩
  cases h1 : w'[i]? with
  | none => rw [h1] at hseg; cases hseg
  | some p' =>
    cases h2 : w'[i + 1]? with
    | none => rw [h1, h2] at hseg; cases hseg
    | some q' =>
      rw [h1, h2] at hseg
      rcases onSeg_adj_vertex_mem hadj hseg hnon' with h_eq | h_eq
      · have hrm : p' ∈ w' := List.mem_of_getElem? h1
        have hnot : p' ∉ wireInterior w' := compileToPlanar_pointsClean prob p' (h_eq ▸ hr) w' hw'
        have hp_end := mem_wire_not_wireInterior_end hab' hrm hnot
        refine ⟨(compileToPlanar prob).ptId p', h_eq ▸ hre, hout,
          Or.inr ⟨w', hw', a', b', hab', ?_, ?_⟩⟩
        · dsimp [onWireBool]; simp only [List.any_eq_true, List.mem_range]
          exact ⟨i, by omega, by rw [h1, h2]; exact hseg⟩
        · rcases hp_end with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
      · have hrm : q' ∈ w' := List.mem_of_getElem? h2
        have hnot : q' ∉ wireInterior w' := compileToPlanar_pointsClean prob q' (h_eq ▸ hr) w' hw'
        have hq_end := mem_wire_not_wireInterior_end hab' hrm hnot
        refine ⟨(compileToPlanar prob).ptId q', h_eq ▸ hre, hout,
          Or.inr ⟨w', hw', a', b', hab', ?_, ?_⟩⟩
        · dsimp [onWireBool]; simp only [List.any_eq_true, List.mem_range]
          exact ⟨i, by omega, by rw [h1, h2]; exact hseg⟩
        · rcases hq_end with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]

theorem wireLocSound_step {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ}
    {v : ℕ} {pt pt' : ℕ × ℕ}
    (hws : WireLocSound prob v pt) (hadj : smmAdj pt pt' = true)
    (hout : ∀ b ∈ (compileToPlanar prob).boxes, inBoxOpenInterior b pt' = false)
    (hwire : ∃ w' ∈ (compileToPlanar prob).wires, onWireBool w' pt' = true) :
    ∃ v', SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system ⟨qs, v⟩ ⟨qs, v'⟩ ∧
      WireLocSound prob v' pt' := by
  rcases hwire with ⟨w', hw', hon'⟩
  by_cases hmod : pt.1 % smmScale = 8 ∧ pt.2 % smmScale = 8
  · let r := (pt.1 / smmScale, pt.2 / smmScale)
    have hr_pt : pt = smmPtCoord r := by
      simp only [smmScale] at hmod
      dsimp [r, smmPtCoord, smmScale]; ext <;> omega
    rcases hws.2 with ⟨p, hp, hpeq, hv_eq⟩ | ⟨w, hw, a, b, hab, hon, hv⟩
    · have hpe := smmPtCoord_inj (hr_pt.symm.trans hpeq)
      exact wireLocSound_from_vertex (hpe ▸ hp) (hr_pt ▸ hws) (hr_pt ▸ hadj) hout hw' hon'
    · by_cases hweq : w = w'
      · subst hweq
        exact ⟨v, Relation.ReflTransGen.refl, hout, Or.inr ⟨w, hw, a, b, hab, hon', hv⟩⟩
      · have hr_mem : r ∈ (compileToPlanar prob).points := by
          rw [hr_pt] at hon
          have hrm : r ∈ w := onWireBool_mem_pt hon
          have hv0 := compileToPlanar_isValid prob
          simp only [PlanarLayout.isValid_eq] at hv0; simp only [Bool.and_eq_true] at hv0
          have hwp := hv0.1.1.2
          have hnon' : pt'.1 % smmScale ≠ 8 ∨ pt'.2 % smmScale ≠ 8 := by
            rw [smmAdj_eq_true] at hadj
            dsimp [smmScale] at hmod ⊢
            rcases hadj with h | h | h | h <;> omega
          have hr_w' : r ∈ w' := by
            dsimp [onWireBool] at hon'
            simp only [List.any_eq_true, List.mem_range] at hon'
            rcases hon' with ⟨i, _, hseg⟩
            cases h1 : w'[i]? with
            | none => rw [h1] at hseg; cases hseg
            | some p' =>
              cases h2 : w'[i + 1]? with
              | none => rw [h1, h2] at hseg; cases hseg
              | some q' =>
                rw [h1, h2] at hseg
                rcases onSeg_adj_vertex_mem (hr_pt ▸ hadj) hseg hnon' with rfl | rfl
                · exact List.mem_of_getElem? h1
                · exact List.mem_of_getElem? h2
          have hri : r ∉ wireInterior w := fun hc =>
            allWirePairs_disjoint_mem hwp hw hw' hweq r hc hr_w'
          have hmems := mem_points_wire_ends (compileToPlanar prob) hw hab
          rcases mem_wire_not_wireInterior_end hab hrm hri with rfl | rfl
          · exact hmems.1
          · exact hmems.2
        exact wireLocSound_from_vertex hr_mem (hr_pt ▸ hws) (hr_pt ▸ hadj) hout hw' hon'
  · have hnon1 : pt.1 % smmScale ≠ 8 ∨ pt.2 % smmScale ≠ 8 := by
      simp only [smmScale] at hmod ⊢; omega
    rcases hws.2 with ⟨p, _, rfl, _⟩ | ⟨w, hw, a, b, hab, hon, hv⟩
    · exfalso; dsimp [smmPtCoord, smmScale] at hmod; omega
    · by_cases hmod' : pt'.1 % smmScale = 8 ∧ pt'.2 % smmScale = 8
      · let r' := (pt'.1 / smmScale, pt'.2 / smmScale)
        have hr'_pt : pt' = smmPtCoord r' := by
          simp only [smmScale] at hmod'
          dsimp [r', smmPtCoord, smmScale]; ext <;> omega
        have hadj' : smmAdj (smmPtCoord r') pt = true := by
          rw [← hr'_pt]
          rw [smmAdj_eq_true] at hadj ⊢; omega
        dsimp [onWireBool] at hon
        simp only [List.any_eq_true, List.mem_range] at hon
        rcases hon with ⟨i, hi, hseg⟩
        cases h1 : w[i]? with
        | none => rw [h1] at hseg; cases hseg
        | some p₁ =>
          cases h2 : w[i + 1]? with
          | none => rw [h1, h2] at hseg; cases hseg
          | some q₁ =>
            rw [h1, h2] at hseg
            have hr'_w : r' ∈ w := by
              rcases onSeg_adj_vertex_mem hadj' hseg hnon1 with rfl | rfl
              · exact List.mem_of_getElem? h1
              · exact List.mem_of_getElem? h2
            by_cases hri : r' ∈ wireInterior w
            · refine ⟨v, Relation.ReflTransGen.refl, hout, Or.inr ⟨w, hw, a, b, hab, ?_, hv⟩⟩
              dsimp [onWireBool]; simp only [List.any_eq_true, List.mem_range]
              refine ⟨i, hi, ?_⟩
              rw [h1, h2, hr'_pt]
              rcases onSeg_adj_vertex_mem hadj' hseg hnon1 with rfl | rfl
              · rw [onSegBool_eq_true] at hseg ⊢
                refine ⟨hseg.1, ?_⟩
                dsimp [smmPtCoord, smmScale]
                rcases hseg.2 with ⟨hx, _⟩ | ⟨hy, _⟩
                · left; exact ⟨hx, rfl, by omega, by omega⟩
                · right; exact ⟨hy, rfl, by omega, by omega⟩
              · rw [onSegBool_eq_true] at hseg ⊢
                refine ⟨hseg.1, ?_⟩
                dsimp [smmPtCoord, smmScale]
                rcases hseg.2 with ⟨hx, _⟩ | ⟨hy, _⟩
                · left; exact ⟨hx, hx.symm, by omega, by omega⟩
                · right; exact ⟨hy, hy.symm, by omega, by omega⟩
            · have hmems := mem_points_wire_ends (compileToPlanar prob) hw hab
              rcases mem_wire_not_wireInterior_end hab hr'_w hri with ha_eq | hb_eq
              · have hre : SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system
                    ⟨qs, v⟩ ⟨qs, (compileToPlanar prob).ptId a⟩ := by
                  rcases hv with rfl | rfl
                  · exact Relation.ReflTransGen.refl
                  · exact Relation.ReflTransGen.single (wire_step_bwd _ hw hab qs)
                exact ⟨_, hre, hout, Or.inl ⟨a, hmems.1, hr'_pt.trans (by rw [ha_eq]), rfl⟩⟩
              · have hre : SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system
                    ⟨qs, v⟩ ⟨qs, (compileToPlanar prob).ptId b⟩ := by
                  rcases hv with rfl | rfl
                  · exact Relation.ReflTransGen.single (wire_step_fwd _ hw hab qs)
                  · exact Relation.ReflTransGen.refl
                exact ⟨_, hre, hout, Or.inl ⟨b, hmems.2, hr'_pt.trans (by rw [hb_eq]), rfl⟩⟩
      · have hnon2 : pt'.1 % smmScale ≠ 8 ∨ pt'.2 % smmScale ≠ 8 := by
          simp only [smmScale] at hmod' ⊢; omega
        by_cases hweq : w = w'
        · subst hweq
          exact ⟨v, Relation.ReflTransGen.refl, hout, Or.inr ⟨w, hw, a, b, hab, hon', hv⟩⟩
        · have hv0 := compileToPlanar_isValid prob
          simp only [PlanarLayout.isValid_eq] at hv0; simp only [Bool.and_eq_true] at hv0
          obtain ⟨a', b', hab'⟩ := wireEndsOf_of_valid (List.all_eq_true.1 hv0.1.1.1.2 w' hw')
          dsimp [onWireBool] at hon hon'
          simp only [List.any_eq_true, List.mem_range] at hon hon'
          rcases hon with ⟨i₁, _, hseg₁⟩
          rcases hon' with ⟨i₂, hi₂, hseg₂⟩
          cases h1 : w[i₁]? with
          | none => rw [h1] at hseg₁; cases hseg₁
          | some p₁ =>
            cases h2 : w[i₁ + 1]? with
            | none => rw [h1, h2] at hseg₁; cases hseg₁
            | some q₁ =>
              cases h3 : w'[i₂]? with
              | none => rw [h3] at hseg₂; cases hseg₂
              | some p₂ =>
                cases h4 : w'[i₂ + 1]? with
                | none => rw [h3, h4] at hseg₂; cases hseg₂
                | some q₂ =>
                  rw [h1, h2] at hseg₁; rw [h3, h4] at hseg₂
                  have hsame := seg_adj_same_endpoints hadj hseg₁ hseg₂ hnon1 hnon2
                  have hp₁m : p₁ ∈ w := List.mem_of_getElem? h1
                  have hq₁m : q₁ ∈ w := List.mem_of_getElem? h2
                  have hp₁m' : p₁ ∈ w' := by
                    rcases hsame with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                      [exact List.mem_of_getElem? h3; exact List.mem_of_getElem? h4]
                  have hq₁m' : q₁ ∈ w' := by
                    rcases hsame with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                      [exact List.mem_of_getElem? h4; exact List.mem_of_getElem? h3]
                  have hwp := hv0.1.1.2
                  have hp₁ni : p₁ ∉ wireInterior w := fun hc =>
                    allWirePairs_disjoint_mem hwp hw hw' hweq p₁ hc hp₁m'
                  have hq₁ni : q₁ ∉ wireInterior w := fun hc =>
                    allWirePairs_disjoint_mem hwp hw hw' hweq q₁ hc hq₁m'
                  have hp₁ni' : p₁ ∉ wireInterior w' := fun hc =>
                    allWirePairs_disjoint_mem hwp hw' hw (Ne.symm hweq) p₁ hc hp₁m
                  have hq₁ni' : q₁ ∉ wireInterior w' := fun hc =>
                    allWirePairs_disjoint_mem hwp hw' hw (Ne.symm hweq) q₁ hc hq₁m
                  have h1e := mem_wire_not_wireInterior_end hab hp₁m hp₁ni
                  have h2e := mem_wire_not_wireInterior_end hab hq₁m hq₁ni
                  have h1e' := mem_wire_not_wireInterior_end hab' hp₁m' hp₁ni'
                  have h2e' := mem_wire_not_wireInterior_end hab' hq₁m' hq₁ni'
                  have hne_pq : p₁ ≠ q₁ := by
                    rw [onSegBool_eq_true] at hseg₁
                    intro heq; rw [heq] at hseg₁; omega
                  have hv' : v = (compileToPlanar prob).ptId a' ∨
                      v = (compileToPlanar prob).ptId b' := by
                    rcases h1e with rfl | rfl <;> rcases h2e with rfl | rfl
                    · exact absurd rfl hne_pq
                    · rcases h1e' with h1' | h1' <;> rcases h2e' with h2' | h2'
                      · exact absurd (h1'.trans h2'.symm) hne_pq
                      · subst h1'; subst h2'; exact hv
                      · subst h1'; subst h2'; exact hv.symm
                      · exact absurd (h1'.trans h2'.symm) hne_pq
                    · rcases h1e' with h1' | h1' <;> rcases h2e' with h2' | h2'
                      · exact absurd (h1'.trans h2'.symm) hne_pq
                      · subst h1'; subst h2'; exact hv.symm
                      · subst h1'; subst h2'; exact hv
                      · exact absurd (h1'.trans h2'.symm) hne_pq
                    · exact absurd rfl hne_pq
                  refine ⟨v, Relation.ReflTransGen.refl, hout,
                    Or.inr ⟨w', hw', a', b', hab', ?_, hv'⟩⟩
                  dsimp [onWireBool]; simp only [List.any_eq_true, List.mem_range]
                  exact ⟨i₂, hi₂, by rw [h3, h4]; exact hseg₂⟩

/-! ### Segment Walk Helpers for Completeness -/

/-- Single step along the orthogonal 16-tile segment from `smmPtCoord a` to `smmPtCoord b`. -/
@[expose] def smmSegStepFn (a b : ℕ × ℕ) (d : ℕ) : ℕ × ℕ :=
  let k := d + 1
  if a.1 + 1 = b.1 then (smmScale * a.1 + 8 + k, smmScale * a.2 + 8)
  else if b.1 + 1 = a.1 then (smmScale * a.1 + 8 - k, smmScale * a.2 + 8)
  else if a.2 + 1 = b.2 then (smmScale * a.1 + 8, smmScale * a.2 + 8 + k)
  else (smmScale * a.1 + 8, smmScale * a.2 + 8 - k)

/-- Orthogonal 16-tile segment from `smmPtCoord a` (exclusive) to `smmPtCoord b` (inclusive). -/
@[expose] def smmSegPoints (a b : ℕ × ℕ) : List (ℕ × ℕ) :=
  (List.range smmScale).map (smmSegStepFn a b)

private theorem smmSegPoints_adj_aux {a b : ℕ × ℕ} (hadj : gridAdj a b = true)
    (prev : ℕ × ℕ) (n : ℕ) (hn : n ≤ smmScale)
    (hprev : prev =
      if n = 0 then smmPtCoord a
      else smmSegStepFn a b (n - 1)) :
    let seg := (List.range' n (smmScale - n)).map (smmSegStepFn a b)
    (∀ i < seg.length, smmAdj (if i = 0 then prev else seg[i - 1]!) seg[i]! = true) ∧
    (seg.getLastD prev = if n = smmScale then prev else smmPtCoord b) := by
  simp only [gridAdj_eq] at hadj; simp only [decide_eq_true_eq] at hadj
  dsimp [smmScale] at hn
  obtain ⟨m, hm⟩ : ∃ m, m = smmScale - n := ⟨_, rfl⟩
  induction m generalizing n prev with
  | zero =>
    have hns : n = smmScale := by dsimp [smmScale] at hm ⊢; omega
    subst hns
    simp [List.range'_zero]
  | succ k ih =>
    rcases prev with ⟨px, py⟩
    have hn_lt : n < smmScale := by dsimp [smmScale] at hm ⊢; omega
    have hsub : smmScale - n = k + 1 := by omega
    have hhead : (List.range' n (smmScale - n)).map (smmSegStepFn a b) =
        smmSegStepFn a b n ::
          (List.range' (n + 1) (smmScale - (n + 1))).map (smmSegStepFn a b) := by
      rw [hsub, List.range'_succ, List.map_cons, show smmScale - (n + 1) = k by omega]
    have hadj0 : smmAdj (px, py) (smmSegStepFn a b n) = true := by
      rw [smmAdj_eq_true]
      dsimp [smmSegStepFn, smmPtCoord, smmScale] at hprev hn_lt ⊢
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · split_ifs at hprev <;>
          simp only [h1, ↓reduceIte, Prod.mk.injEq] at hprev ⊢ <;> omega
      · split_ifs at hprev <;>
          simp only [show ¬(a.1 + 1 = b.1) by omega, h1, ↓reduceIte,
            Prod.mk.injEq] at hprev ⊢ <;> omega
      · split_ifs at hprev <;>
          simp only [show ¬(a.1 + 1 = b.1) by omega, show ¬(b.1 + 1 = a.1) by omega, h2,
            ↓reduceIte, Prod.mk.injEq] at hprev ⊢ <;> omega
      · split_ifs at hprev <;>
          simp only [show ¬(a.1 + 1 = b.1) by omega, show ¬(b.1 + 1 = a.1) by omega,
            show ¬(a.2 + 1 = b.2) by omega, ↓reduceIte, Prod.mk.injEq] at hprev ⊢ <;> omega
    have ih_res := ih (smmSegStepFn a b n) (n + 1) (by dsimp [smmScale] at hn_lt ⊢; omega)
      (by simp) (by omega)
    dsimp only
    rw [hhead]
    constructor
    · intro i hi
      cases i with
      | zero => exact hadj0
      | succ j =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          List.getElem!_cons_succ, List.length_cons, Nat.add_lt_add_iff_right] at hi ⊢
        have hstep := ih_res.1 j hi
        cases j with
        | zero => simpa using hstep
        | succ j' => simpa using hstep
    · have hlast : (smmSegStepFn a b n ::
          (List.range' (n + 1) (smmScale - (n + 1))).map (smmSegStepFn a b)).getLastD (px, py) =
          ((List.range' (n + 1) (smmScale - (n + 1))).map (smmSegStepFn a b)).getLastD
            (smmSegStepFn a b n) := by
        cases (List.range' (n + 1) (smmScale - (n + 1))).map (smmSegStepFn a b) <;> rfl
      rw [hlast, ih_res.2]
      by_cases h1 : n + 1 = smmScale
      · simp only [h1, ↓reduceIte, show n ≠ smmScale by omega]
        dsimp [smmSegStepFn, smmPtCoord, smmScale] at h1 ⊢
        rcases hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · simp only [ha, ↓reduceIte, Prod.mk.injEq]; constructor <;> omega
        · simp only [show ¬(a.1 + 1 = b.1) by omega, ha, ↓reduceIte, Prod.mk.injEq]
          constructor <;> omega
        · simp only [show ¬(a.1 + 1 = b.1) by omega, show ¬(b.1 + 1 = a.1) by omega, hb,
            ↓reduceIte, Prod.mk.injEq]
          constructor <;> omega
        · simp only [show ¬(a.1 + 1 = b.1) by omega, show ¬(b.1 + 1 = a.1) by omega,
            show ¬(a.2 + 1 = b.2) by omega, ↓reduceIte, Prod.mk.injEq]
          constructor <;> omega
      · simp [h1, show n ≠ smmScale by omega]

theorem smmSegPoints_spec {a b : ℕ × ℕ} (hadj : gridAdj a b = true) :
    let seg := smmSegPoints a b
    (∀ i < seg.length, smmAdj (if i = 0 then smmPtCoord a else seg[i - 1]!) seg[i]! = true) ∧
    (∀ pt ∈ seg, onSegBool a b pt = true) ∧
    seg.getLastD (smmPtCoord a) = smmPtCoord b := by
  have haux := smmSegPoints_adj_aux hadj (smmPtCoord a) 0 (by decide) (by simp)
  dsimp only at haux
  rw [Nat.sub_zero, ← List.range_eq_range'] at haux
  dsimp only [smmSegPoints]
  refine ⟨haux.1, ?_, by simpa [smmScale] using haux.2⟩
  intro pt hpt
  rw [List.mem_map] at hpt
  rcases hpt with ⟨d, hd, rfl⟩
  rw [List.mem_range] at hd
  rw [onSegBool_eq_true]
  simp only [gridAdj_eq] at hadj; rw [decide_eq_true_eq] at hadj
  dsimp [smmScale] at hd
  refine ⟨hadj, ?_⟩
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hpt_eq : smmSegStepFn a b d = (16 * a.1 + 8 + (d + 1), 16 * a.2 + 8) := by
      dsimp [smmSegStepFn, smmScale]; simp [h1]
    rw [hpt_eq]; right; exact ⟨by omega, rfl, by omega, by omega⟩
  · have hpt_eq : smmSegStepFn a b d = (16 * a.1 + 8 - (d + 1), 16 * a.2 + 8) := by
      dsimp [smmSegStepFn, smmScale]; simp [show ¬(a.1 + 1 = b.1) by omega, h1]
    rw [hpt_eq]; right; exact ⟨by omega, rfl, by omega, by omega⟩
  · have hpt_eq : smmSegStepFn a b d = (16 * a.1 + 8, 16 * a.2 + 8 + (d + 1)) := by
      dsimp [smmSegStepFn, smmScale]
      simp [show ¬(a.1 + 1 = b.1) by omega, show ¬(b.1 + 1 = a.1) by omega, h2]
    rw [hpt_eq]; left; exact ⟨by omega, rfl, by omega, by omega⟩
  · have hpt_eq : smmSegStepFn a b d = (16 * a.1 + 8, 16 * a.2 + 8 - (d + 1)) := by
      dsimp [smmSegStepFn, smmScale]
      simp [show ¬(a.1 + 1 = b.1) by omega, show ¬(b.1 + 1 = a.1) by omega,
        show ¬(a.2 + 1 = b.2) by omega]
    rw [hpt_eq]; left; exact ⟨by omega, rfl, by omega, by omega⟩

/-- Full orthogonal tile path along polyline `w` starting after `smmPtCoord w.head!`. -/
@[expose] def smmWirePath : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | [_] => []
  | a :: b :: rest => smmSegPoints a b ++ smmWirePath (b :: rest)

private theorem getLastD_eq_getLast' {α : Type*} (l : List α) (d : α) (hne : l ≠ []) :
    l.getLastD d = l.getLast hne := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t => simp [List.getLastD, List.getLast_eq_getElem]

private theorem getLastD_append_ne_nil' {α : Type*} (a b : List α) (d e : α) (hne : b ≠ []) :
    (a ++ b).getLastD d = b.getLastD e := by
  rw [getLastD_eq_getLast' _ _ (List.append_ne_nil_of_right_ne_nil _ hne),
    getLastD_eq_getLast' _ _ hne, List.getLast_append_of_ne_nil _ hne]

private theorem smmWirePath_ne_nil {l : List (ℕ × ℕ)} (h2 : 2 ≤ l.length) :
    smmWirePath l ≠ [] := by
  cases l with
  | nil => simp at h2
  | cons a tl =>
    cases tl with
    | nil => simp at h2
    | cons b rest =>
      simp only [smmWirePath]
      exact List.append_ne_nil_of_left_ne_nil (by simp [smmSegPoints, smmScale]) _

private theorem getElem!_of_lt {α : Type*} [Inhabited α] (l : List α) {i : ℕ} (hi : i < l.length) :
    l[i]! = l[i] := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem smmAdj_chain_append {hd : ℕ × ℕ} {a b : List (ℕ × ℕ)} (ha_ne : a ≠ [])
    (ha : ∀ i < a.length, smmAdj (if i = 0 then hd else a[i - 1]!) a[i]! = true)
    (hb : ∀ i < b.length, smmAdj (if i = 0 then a.getLastD hd else b[i - 1]!) b[i]! = true) :
    ∀ i < (a ++ b).length,
      smmAdj (if i = 0 then hd else (a ++ b)[i - 1]!) (a ++ b)[i]! = true := by
  intro i hi
  by_cases hlt : i < a.length
  · rw [getElem!_of_lt (a ++ b) hi, List.getElem_append_left hlt, ← getElem!_of_lt a hlt]
    cases i with
    | zero => simpa using ha 0 hlt
    | succ j =>
      have hlj : j < a.length := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [getElem!_of_lt (a ++ b) (by rw [List.length_append]; omega),
        List.getElem_append_left hlj, ← getElem!_of_lt a hlj]
      simpa using ha (j + 1) hlt
  · have hge : a.length ≤ i := by omega
    have hlt_b : i - a.length < b.length := by rw [List.length_append] at hi; omega
    have hpos_a : 0 < a.length := List.length_pos_of_ne_nil ha_ne
    have hne0 : i ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    rw [getElem!_of_lt (a ++ b) hi, List.getElem_append_right hge, ← getElem!_of_lt b hlt_b]
    by_cases heq : i = a.length
    · subst heq
      have hsub_lt : a.length - 1 < a.length := by omega
      rw [getElem!_of_lt (a ++ b) (by rw [List.length_append]; omega),
        List.getElem_append_left hsub_lt, ← List.getLast_eq_getElem ha_ne,
        ← getLastD_eq_getLast' a hd ha_ne]
      simpa using hb 0 (by omega)
    · have hge1 : a.length ≤ i - 1 := by omega
      have hlt_b1 : i - 1 - a.length < b.length := by omega
      rw [getElem!_of_lt (a ++ b) (by rw [List.length_append]; omega),
        List.getElem_append_right hge1, ← getElem!_of_lt b hlt_b1]
      have hj0 : i - a.length ≠ 0 := by omega
      have hb_step := hb (i - a.length) hlt_b
      simp only [hj0, ↓reduceIte, show i - a.length - 1 = i - 1 - a.length by omega] at hb_step
      exact hb_step

theorem smmWirePath_spec {boxes : List PlanarBox} {w : List (ℕ × ℕ)}
    (hw : validWire boxes w = true) {a b : ℕ × ℕ} (hab : wireEndsOf w = some (a, b)) :
    let path := smmWirePath w
    (∀ i < path.length, smmAdj (if i = 0 then smmPtCoord a else path[i - 1]!) path[i]! = true) ∧
    (∀ pt ∈ path, onWireBool w pt = true) ∧
    path.getLastD (smmPtCoord a) = smmPtCoord b := by
  suffices h : ∀ (l : List (ℕ × ℕ)) (h2 : 2 ≤ l.length)
      (hadj : ∀ i < l.length - 1, match l[i]?, l[i + 1]? with
        | some x, some y => gridAdj x y = true | _, _ => False),
      let path := smmWirePath l
      let hne : l ≠ [] := by cases l with | nil => simp at h2 | cons _ _ => simp
      let hd := l.head hne
      let lst := l.getLast hne
      (∀ i < path.length, smmAdj (if i = 0 then smmPtCoord hd else path[i - 1]!) path[i]! = true) ∧
      (∀ pt ∈ path, onWireBool l pt = true) ∧
      path.getLastD (smmPtCoord hd) = smmPtCoord lst by
    simp only [validWire_eq] at hw
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hw
    have hadjW : ∀ i < w.length - 1, match w[i]?, w[i + 1]? with
        | some x, some y => gridAdj x y = true | _, _ => False := by
      intro i hi
      have h0 := hw.1.2 i hi
      cases h1 : w[i]? <;> cases h2 : w[i + 1]? <;> rw [h1, h2] at h0 <;> simp_all
    have hs := h w hw.1.1 hadjW
    simp only [wireEndsOf_eq] at hab
    cases ha : w.head? with
    | none => rw [ha] at hab; cases hab
    | some x =>
      cases hb : w[w.length - 1]? with
      | none => rw [ha, hb] at hab; cases hab
      | some y =>
        rw [ha, hb] at hab
        simp only [Option.some.injEq, Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl⟩
        have hne : w ≠ [] := by cases w with | nil => simp at ha | cons _ _ => simp
        have hhd : w.head hne = x := by
          cases w with | nil => simp at ha | cons _ _ => exact Option.some.inj ha
        have hlst : w.getLast hne = y := by
          rw [List.getLast_eq_getElem]
          have hlt : w.length - 1 < w.length := List.length_pos_of_ne_nil hne |> Nat.sub_lt <| by
            decide
          rw [List.getElem?_eq_getElem hlt] at hb
          exact Option.some.inj hb
        simpa [hhd, hlst] using hs
  intro l h2 hadj
  cases l with
  | nil => simp at h2
  | cons p tl =>
    induction tl generalizing p with
    | nil => simp at h2
    | cons q rest ih =>
      cases rest with
      | nil =>
        have hsp := smmSegPoints_spec (hadj 0 (by simp))
        refine ⟨?_, ?_, ?_⟩
        · simpa [smmWirePath] using hsp.1
        · intro pt hpt
          simp only [smmWirePath, List.append_nil] at hpt
          dsimp [onWireBool]
          simp [hsp.2.1 pt hpt]
        · simpa [smmWirePath] using hsp.2.2
      | cons r rest' =>
        have h2' : 2 ≤ (q :: r :: rest').length := by simp
        have hadj' : ∀ i < (q :: r :: rest').length - 1,
            match (q :: r :: rest')[i]?, (q :: r :: rest')[i + 1]? with
            | some x, some y => gridAdj x y = true | _, _ => False :=
          fun i hi => hadj (i + 1) (by simp at hi ⊢; omega)
        have ih_res := ih q h2' hadj'
        have hsp := smmSegPoints_spec (hadj 0 (by simp))
        have hseg_ne : smmSegPoints p q ≠ [] := by simp [smmSegPoints, smmScale]
        change (∀ i < (smmSegPoints p q ++ smmWirePath (q :: r :: rest')).length,
            smmAdj (if i = 0 then smmPtCoord p
              else (smmSegPoints p q ++ smmWirePath (q :: r :: rest'))[i - 1]!)
              (smmSegPoints p q ++ smmWirePath (q :: r :: rest'))[i]! = true) ∧
          (∀ pt ∈ smmSegPoints p q ++ smmWirePath (q :: r :: rest'),
            onWireBool (p :: q :: r :: rest') pt = true) ∧
          (smmSegPoints p q ++ smmWirePath (q :: r :: rest')).getLastD (smmPtCoord p) =
            smmPtCoord ((p :: q :: r :: rest').getLast (by simp))
        refine ⟨smmAdj_chain_append hseg_ne hsp.1 (by rw [hsp.2.2]; exact ih_res.1), ?_, ?_⟩
        · intro pt hpt
          rw [List.mem_append] at hpt
          rcases hpt with h1 | h2p
          · dsimp [onWireBool]; simp only [List.any_eq_true, List.mem_range]
            exact ⟨0, by simp, hsp.2.1 pt h1⟩
          · have hon := ih_res.2.1 pt h2p
            dsimp [onWireBool] at hon ⊢
            simp only [List.any_eq_true, List.mem_range] at hon ⊢
            rcases hon with ⟨i, hi, hseg⟩
            exact ⟨i + 1, by simp at hi ⊢; omega, hseg⟩
        · rw [getLastD_append_ne_nil' _ _ _ (smmPtCoord q) (smmWirePath_ne_nil h2')]
          exact ih_res.2.2

theorem gridAdj_symm (a b : ℕ × ℕ) : gridAdj b a = gridAdj a b := by
  simp only [gridAdj_eq]; apply decide_eq_decide.2; omega

theorem onSegBool_symm (a b pt : ℕ × ℕ) : onSegBool b a pt = onSegBool a b pt := by
  dsimp [onSegBool]
  rw [gridAdj_symm]
  congr 1
  simp only [Nat.min_comm, Nat.max_comm]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor <;> rintro (h | h)
  · left; exact ⟨h.1.symm, h.2.1.trans h.1, h.2.2⟩
  · right; exact ⟨h.1.symm, h.2.1.trans h.1, h.2.2⟩
  · left; exact ⟨h.1.symm, h.2.1.trans h.1, h.2.2⟩
  · right; exact ⟨h.1.symm, h.2.1.trans h.1, h.2.2⟩

theorem wireEndsOf_reverse {w : List (ℕ × ℕ)} {a b : ℕ × ℕ}
    (hab : wireEndsOf w = some (a, b)) : wireEndsOf w.reverse = some (b, a) := by
  simp only [wireEndsOf_eq] at hab ⊢
  cases hne : w with
  | nil => simp [hne] at hab
  | cons hd tl =>
    subst hne
    have hhd : (hd :: tl).head? = some hd := rfl
    have hlst : (hd :: tl)[(hd :: tl).length - 1]? = some ((hd :: tl).getLast (by simp)) := by
      rw [List.getElem?_eq_getElem (by simp), List.getLast_eq_getElem]
    rw [hhd, hlst] at hab
    simp only [Option.some.injEq, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩
    rw [List.head?_reverse, List.length_reverse]
    have hrlst : (hd :: tl).reverse[(hd :: tl).length - 1]? =
        some ((hd :: tl).reverse.getLast (by simp)) := by
      rw [← List.length_reverse (as := hd :: tl)]
      rw [List.getElem?_eq_getElem (by simp), List.getLast_eq_getElem]
    rw [hrlst, List.getLast?_eq_some_getLast (by simp), List.getLast_reverse]
    simp

theorem validWire_reverse {boxes : List PlanarBox} {w : List (ℕ × ℕ)}
    (hw : validWire boxes w = true) : validWire boxes w.reverse = true := by
  simp only [validWire_eq] at hw ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.length_reverse, List.mem_reverse] at hw ⊢
  refine ⟨⟨hw.1.1, fun i hi => ?_⟩, hw.2⟩
  let j := w.length - 2 - i
  have hj : j < w.length - 1 := by omega
  have h0 := hw.1.2 j hj
  rw [List.getElem?_reverse (by omega), List.getElem?_reverse (by omega)]
  have hidx1 : w.length - 1 - i = j + 1 := by omega
  have hidx2 : w.length - 1 - (i + 1) = j := by omega
  rw [hidx1, hidx2]
  cases h1 : w[j]? with
  | none => rw [h1] at h0; cases h0
  | some p =>
    cases h2 : w[j + 1]? with
    | none => rw [h1, h2] at h0; cases h0
    | some q =>
      rw [h1, h2] at h0
      simpa [gridAdj_symm] using h0

theorem onWireBool_reverse {w : List (ℕ × ℕ)} {pt : ℕ × ℕ}
    (hon : onWireBool w.reverse pt = true) : onWireBool w pt = true := by
  dsimp [onWireBool] at hon ⊢
  simp only [List.any_eq_true, List.mem_range, List.length_reverse] at hon ⊢
  rcases hon with ⟨i, hi, hseg⟩
  let j := w.length - 2 - i
  have hj : j < w.length - 1 := by omega
  rw [List.getElem?_reverse (by omega), List.getElem?_reverse (by omega),
    show w.length - 1 - i = j + 1 by omega, show w.length - 1 - (i + 1) = j by omega] at hseg
  refine ⟨j, hj, ?_⟩
  cases h2 : w[j + 1]? <;> cases h1 : w[j]? <;> rw [h1, h2] at hseg
  · cases hseg
  · cases hseg
  · cases hseg
  · simpa [onSegBool_symm] using hseg

end SmmPlanar

end Papers.arxiv_2405_10546
