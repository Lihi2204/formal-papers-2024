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

public import Papers.arxiv_2405_10546.SMM3DWModel
import Papers.arxiv_2405_10546.SMM1Compiler

/-!
# Super Mario Maker 2 (3D World Style) Compiler and Tile Lookup Helpers (Section 4.3)

Compiles any `Inc-DecNZ-PZ` reachability problem into an `Smm3dwLevel` (`compileToSmm3dw`), proves
primitive recursiveness (`primrec_compileToSmm3dw`), and provides tile lookup, boundary, and nodup
lemmas for completeness and soundness.
-/

public section

namespace Papers.arxiv_2405_10546

section Smm3dwCompiler

/-- Counter platform position for Koopas on global-ground cloud block in box `b`. -/
@[expose] def smm3dwCtrPos (b : PlanarBox) : ℕ × ℕ :=
  (smmScale * b.x + 8 + 32, smmScale * b.y + 8 + 40)

/-- INC-band local tile offsets (`1 ≤ dx ≤ 30`) for SMM2 3D World style (`§4.3`). -/
@[expose] def smm3dwIncOffsets : List (ℕ × ℕ × Smm3dwTileKind) :=
  ((List.range 23).map fun k => (k + 1, 32, .air)) ++
  [(24, 32, .clearPipe .right), (25, 32, .onOffSwitch), (26, 32, .clearPipe .right),
   (27, 32, .conveyor), (28, 32, .onOffBlock false), (29, 32, .air),
   (30, 32, .air), (30, 33, .clearPipe .down)] ++
  ((List.range 31).map fun k => (30, k + 34, .air)) ++
  ((List.range 29).map fun k => (k + 1, 64, .air))

/-- PZ-band local tile offsets (`dx = 32`, `1 ≤ dy ≤ 79`) for SMM2 3D World style. -/
@[expose] def smm3dwPzOffsets : List (ℕ × ℕ × Smm3dwTileKind) :=
  ((List.range 38).map fun k => (32, k + 42, .air)) ++
  [(32, 41, .cloudBlock), (32, 40, .air), (32, 39, .clearPipe .up)] ++
  ((List.range 38).map fun k => (32, k + 1, .air))

/-- DecNZ-band local tile offsets (`44 ≤ dx ≤ 79`, `32 ≤ dy ≤ 64`) for SMM2 3D World style. -/
@[expose] def smm3dwDecOffsets : List (ℕ × ℕ × Smm3dwTileKind) :=
  ((List.range 36).map fun k => (k + 44, 64, .air)) ++
  ((List.range 14).map fun k => (44, k + 50, .air)) ++
  [(44, 49, .clearPipe .up), (44, 48, .pSwitchTrigger), (44, 47, .pBlock false),
   (45, 48, .clearPipe .right)] ++
  ((List.range 17).map fun k => (46, k + 32, .air)) ++
  [(47, 32, .air), (48, 32, .air), (48, 33, .air), (48, 34, .spikeEnemy),
   (49, 32, .air), (50, 32, .clearPipe .right)] ++
  ((List.range 29).map fun k => (k + 51, 32, .air))

/-- Combined interior tile offsets `(dx, dy, kind)` strictly inside `1 ≤ dx, dy ≤ 79`. -/
@[expose] def smm3dwBoxOffsets : List (ℕ × ℕ × Smm3dwTileKind) :=
  smm3dwIncOffsets ++ smm3dwDecOffsets ++ smm3dwPzOffsets

theorem smm3dwIncOffsets_mem {e : ℕ × ℕ × Smm3dwTileKind}
    (he : e ∈ smm3dwIncOffsets) :
    1 ≤ e.1 ∧ e.1 ≤ 30 ∧ 1 ≤ e.2.1 ∧ e.2.1 ≤ 64 := by
  simp only [smm3dwIncOffsets, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((⟨k, hk, rfl⟩ | hlit) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
  · dsimp only; omega
  · rcases hlit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  · dsimp only; omega
  · dsimp only; omega

theorem smm3dwDecOffsets_mem {e : ℕ × ℕ × Smm3dwTileKind}
    (he : e ∈ smm3dwDecOffsets) :
    44 ≤ e.1 ∧ e.1 ≤ 79 ∧ 32 ≤ e.2.1 ∧ e.2.1 ≤ 64 := by
  simp only [smm3dwDecOffsets, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | h1) | ⟨k, hk, rfl⟩) | h2) | ⟨k, hk, rfl⟩
  · dsimp only; omega
  · dsimp only; omega
  · rcases h1 with rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  · dsimp only; omega
  · rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  · dsimp only; omega

theorem smm3dwPzOffsets_mem {e : ℕ × ℕ × Smm3dwTileKind}
    (he : e ∈ smm3dwPzOffsets) :
    e.1 = 32 ∧ 1 ≤ e.2.1 ∧ e.2.1 ≤ 79 := by
  simp only [smm3dwPzOffsets, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((⟨k, hk, rfl⟩ | h1) | ⟨k, hk, rfl⟩)
  · dsimp only; omega
  · rcases h1 with rfl | rfl | rfl <;> (dsimp only; omega)
  · dsimp only; omega

theorem smm3dwBoxOffsets_bounds :
    smm3dwBoxOffsets.all
      (fun e => decide (1 ≤ e.1 ∧ e.1 ≤ 79 ∧ 1 ≤ e.2.1 ∧ e.2.1 ≤ 79)) = true := by
  rw [List.all_eq_true]
  intro e he
  rw [decide_eq_true_eq]
  simp only [smm3dwBoxOffsets, List.mem_append] at he
  rcases he with (h | h) | h
  · have := smm3dwIncOffsets_mem h; omega
  · have := smm3dwDecOffsets_mem h; omega
  · have := smm3dwPzOffsets_mem h; omega

private theorem nodup_range_map3 {α : Type*} (n : ℕ) (f : ℕ → α)
    (hinj : ∀ a < n, ∀ b < n, f a = f b → a = b) : ((List.range n).map f).Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i j hij hlt hget
  simp only [List.length_map, List.length_range] at hlt
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
    List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range] at hget
  exact absurd (hinj i (by omega) j hlt (Option.some.inj hget)) (Nat.ne_of_lt hij)

theorem smm3dwBoxOffsets_nodup :
    (smm3dwBoxOffsets.map fun e => (e.1, e.2.1)).Nodup := by
  let proj : ℕ × ℕ × Smm3dwTileKind → ℕ × ℕ := fun e => (e.1, e.2.1)
  have hdisj : ∀ (l₁ l₂ : List (ℕ × ℕ × Smm3dwTileKind)),
      (l₁.map proj).Nodup → (l₂.map proj).Nodup →
      (∀ e₁ ∈ l₁, ∀ e₂ ∈ l₂, proj e₁ ≠ proj e₂) →
      ((l₁ ++ l₂).map proj).Nodup := fun l₁ l₂ hn₁ hn₂ hd => by
    rw [List.map_append, List.nodup_append]
    exact ⟨hn₁, hn₂, fun p hp₁ q hp₂ hpq => by
      rcases List.mem_map.1 hp₁ with ⟨e₁, he₁, rfl⟩
      rcases List.mem_map.1 hp₂ with ⟨e₂, he₂, rfl⟩
      exact hd e₁ he₁ e₂ he₂ hpq⟩
  have hinc : (smm3dwIncOffsets.map proj).Nodup := by
    dsimp [smm3dwIncOffsets]
    refine hdisj _ _ (hdisj _ _ (hdisj _ _ ?_ (by decide) ?_) ?_ ?_) ?_ ?_
    · rw [List.map_map]
      exact nodup_range_map3 23 _ fun a _ b _ h => by
        dsimp [proj] at h; have := (Prod.mk.inj h).1; omega
    · simp only [List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ ⟨k, hk, rfl⟩ e₂ he₂ h
      rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp [proj] at h; have := Prod.mk.inj h; omega)
    · rw [List.map_map]
      exact nodup_range_map3 31 _ fun a _ b _ h => by
        dsimp [proj] at h; have := (Prod.mk.inj h).2; omega
    · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro e₁ (⟨k, hk, rfl⟩ | hlit) _ ⟨j, hj, rfl⟩ h
      · dsimp [proj] at h; have := Prod.mk.inj h; omega
      · rcases hlit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp [proj] at h; have := Prod.mk.inj h; omega)
    · rw [List.map_map]
      exact nodup_range_map3 29 _ fun a _ b _ h => by
        dsimp [proj] at h; have := (Prod.mk.inj h).1; omega
    · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro e₁ ((⟨k, hk, rfl⟩ | hlit) | ⟨k, hk, rfl⟩) _ ⟨j, hj, rfl⟩ h
      · dsimp [proj] at h; have := Prod.mk.inj h; omega
      · rcases hlit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp [proj] at h; have := Prod.mk.inj h; omega)
      · dsimp [proj] at h; have := Prod.mk.inj h; omega
  have hdec : (smm3dwDecOffsets.map proj).Nodup := by
    dsimp [smm3dwDecOffsets]
    refine hdisj _ _ (hdisj _ _ (hdisj _ _ (hdisj _ _ (hdisj _ _
      ?_ ?_ ?_) (by decide) ?_) ?_ ?_) (by decide) ?_) ?_ ?_
    · rw [List.map_map]
      exact nodup_range_map3 36 _ fun a _ b _ h => by
        dsimp [proj] at h; have := (Prod.mk.inj h).1; omega
    · rw [List.map_map]
      exact nodup_range_map3 14 _ fun a _ b _ h => by
        dsimp [proj] at h; have := (Prod.mk.inj h).2; omega
    · simp only [List.mem_map, List.mem_range]
      rintro _ ⟨k, hk, rfl⟩ _ ⟨j, hj, rfl⟩ h
      dsimp [proj] at h; have := Prod.mk.inj h; omega
    · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro e₁ (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) e₂ he₂ h
      · rcases he₂ with rfl | rfl | rfl | rfl <;> (dsimp [proj] at h; have := Prod.mk.inj h; omega)
      · rcases he₂ with rfl | rfl | rfl | rfl <;> (dsimp [proj] at h; have := Prod.mk.inj h; omega)
    · rw [List.map_map]
      exact nodup_range_map3 17 _ fun a _ b _ h => by
        dsimp [proj] at h; have := (Prod.mk.inj h).2; omega
    · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro e₁ ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | h1) _ ⟨j, hj, rfl⟩ h
      · dsimp [proj] at h; have := Prod.mk.inj h; omega
      · dsimp [proj] at h; have := Prod.mk.inj h; omega
      · rcases h1 with rfl | rfl | rfl | rfl <;> (dsimp [proj] at h; have := Prod.mk.inj h; omega)
    · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro e₁ (((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | h1) | ⟨k, hk, rfl⟩) e₂ he₂ h
      · rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp [proj] at h; have := Prod.mk.inj h; omega)
      · rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp [proj] at h; have := Prod.mk.inj h; omega)
      · rcases h1 with rfl | rfl | rfl | rfl <;>
          rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp [proj] at h; have := Prod.mk.inj h; omega)
      · rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp [proj] at h; have := Prod.mk.inj h; omega)
    · rw [List.map_map]
      exact nodup_range_map3 29 _ fun a _ b _ h => by
        dsimp [proj] at h; have := (Prod.mk.inj h).1; omega
    · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro e₁ ((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | h1) | ⟨k, hk, rfl⟩) | h2) _ ⟨j, hj, rfl⟩ h
      · dsimp [proj] at h; have := Prod.mk.inj h; omega
      · dsimp [proj] at h; have := Prod.mk.inj h; omega
      · rcases h1 with rfl | rfl | rfl | rfl <;> (dsimp [proj] at h; have := Prod.mk.inj h; omega)
      · dsimp [proj] at h; have := Prod.mk.inj h; omega
      · rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp [proj] at h; have := Prod.mk.inj h; omega)
  have hpz : (smm3dwPzOffsets.map proj).Nodup := by
    dsimp [smm3dwPzOffsets]
    refine hdisj _ _ (hdisj _ _ ?_ (by decide) ?_) ?_ ?_
    · rw [List.map_map]
      exact nodup_range_map3 38 _ fun a _ b _ h => by
        dsimp [proj] at h; have := (Prod.mk.inj h).2; omega
    · simp only [List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ ⟨k, hk, rfl⟩ e₂ he₂ h
      rcases he₂ with rfl | rfl | rfl <;> (dsimp [proj] at h; have := Prod.mk.inj h; omega)
    · rw [List.map_map]
      exact nodup_range_map3 38 _ fun a _ b _ h => by
        dsimp [proj] at h; have := (Prod.mk.inj h).2; omega
    · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro e₁ (⟨k, hk, rfl⟩ | h1) _ ⟨j, hj, rfl⟩ h
      · dsimp [proj] at h; have := Prod.mk.inj h; omega
      · rcases h1 with rfl | rfl | rfl <;> (dsimp [proj] at h; have := Prod.mk.inj h; omega)
  dsimp [smm3dwBoxOffsets]
  refine hdisj _ _ (hdisj _ _ hinc hdec fun e₁ h₁ e₂ h₂ hp => ?_) hpz fun e₁ h₁ e₂ h₂ hp => ?_
  · have m₁ := smm3dwIncOffsets_mem h₁; have m₂ := smm3dwDecOffsets_mem h₂
    dsimp [proj] at hp; have := (Prod.mk.inj hp).1; omega
  · simp only [List.mem_append] at h₁
    have m₂ := smm3dwPzOffsets_mem h₂
    rcases h₁ with h₁ | h₁
    · have m₁ := smm3dwIncOffsets_mem h₁; dsimp [proj] at hp
      have := (Prod.mk.inj hp).1; omega
    · have m₁ := smm3dwDecOffsets_mem h₁; dsimp [proj] at hp
      have := (Prod.mk.inj hp).1; omega

/-- Realized `Smm3dwTile` list for box `b`. -/
@[expose] def smm3dwBoxTiles (b : PlanarBox) : List Smm3dwTile :=
  let o := smmBoxOrigin b
  smm3dwBoxOffsets.map fun e => ⟨o.1 + e.1, o.2 + e.2.1, e.2.2⟩

/-- Full carved `.air` tile list along planar wire `w`. -/
@[expose] def smm3dwWireTiles (w : List (ℕ × ℕ)) : List Smm3dwTile :=
  match w.head? with
  | some hd => (smmPtCoord hd :: smmWirePath w).map fun p => ⟨p.1, p.2, .air⟩
  | none => []

/-- Port and terminal `.air` tiles for planar layout `L`. -/
@[expose] def smm3dwTerminalTiles (L : PlanarLayout) : List Smm3dwTile :=
  let st := smmPtCoord L.startPt
  let gl := smmPtCoord L.goalPt
  [⟨st.1, st.2, .air⟩, ⟨gl.1, gl.2, .air⟩] ++
    L.boxes.flatMap fun b =>
      [b.portPt .incIn, b.portPt .incOut, b.portPt .decNZIn,
       b.portPt .decNZOut, b.portPt .pzIn, b.portPt .pzOut].map fun q =>
        let p := smmPtCoord q
        ⟨p.1, p.2, .air⟩

/-- Compile any `Inc-DecNZ-PZ` reachability problem into an SMM2 (3D World style) level. -/
@[expose] def compileToSmm3dw (prob : ReachProblem ℕ IncDecNZPZLoc) : Smm3dwLevel :=
  let L := compileToPlanar prob
  let start := smmPtCoord L.startPt
  let goal := smmPtCoord L.goalPt
  let tiles := smm3dwTerminalTiles L ++ L.wires.flatMap smm3dwWireTiles ++
    L.boxes.flatMap smm3dwBoxTiles
  let width := tiles.foldl (fun m t => max m t.x) (max start.1 goal.1) + 10
  let height := tiles.foldl (fun m t => max m t.y) (max start.2 goal.2) + 10
  let incChambers := L.boxes.map fun b =>
    let o := smmBoxOrigin b
    ⟨o.1 + 25, o.2 + 36, o.1 + 32, o.2 + 40⟩
  let decChambers := L.boxes.map fun b =>
    let o := smmBoxOrigin b
    ⟨o.1 + 44, o.2 + 48, o.1 + 32, o.2 + 40, o.1 + 48, o.2 + 33⟩
  let initKoopas := L.boxes.flatMap fun b => List.replicate b.init (smm3dwCtrPos b)
  { width := width
    height := height
    tiles := tiles
    incChambers := incChambers
    decChambers := decChambers
    start := start
    goal := goal
    initKoopas := initKoopas }

/-- Unfolding equation for `smm3dwCtrPos`. -/
theorem smm3dwCtrPos_eq (b : PlanarBox) :
    smm3dwCtrPos b = (smmScale * b.x + 8 + 32, smmScale * b.y + 8 + 40) := rfl

/-- Unfolding equation for `smm3dwIncOffsets`. -/
theorem smm3dwIncOffsets_eq :
    smm3dwIncOffsets =
      ((List.range 23).map fun k => (k + 1, 32, Smm3dwTileKind.air)) ++
      [(24, 32, .clearPipe .right), (25, 32, .onOffSwitch), (26, 32, .clearPipe .right),
       (27, 32, .conveyor), (28, 32, .onOffBlock false), (29, 32, .air),
       (30, 32, .air), (30, 33, .clearPipe .down)] ++
      ((List.range 31).map fun k => (30, k + 34, .air)) ++
      ((List.range 29).map fun k => (k + 1, 64, .air)) := rfl

/-- Unfolding equation for `smm3dwPzOffsets`. -/
theorem smm3dwPzOffsets_eq :
    smm3dwPzOffsets =
      ((List.range 38).map fun k => (32, k + 42, Smm3dwTileKind.air)) ++
      [(32, 41, .cloudBlock), (32, 40, .air), (32, 39, .clearPipe .up)] ++
      ((List.range 38).map fun k => (32, k + 1, .air)) := rfl

/-- Unfolding equation for `smm3dwDecOffsets`. -/
theorem smm3dwDecOffsets_eq :
    smm3dwDecOffsets =
      ((List.range 36).map fun k => (k + 44, 64, Smm3dwTileKind.air)) ++
      ((List.range 14).map fun k => (44, k + 50, .air)) ++
      [(44, 49, .clearPipe .up), (44, 48, .pSwitchTrigger), (44, 47, .pBlock false),
       (45, 48, .clearPipe .right)] ++
      ((List.range 17).map fun k => (46, k + 32, .air)) ++
      [(47, 32, .air), (48, 32, .air), (48, 33, .air), (48, 34, .spikeEnemy),
       (49, 32, .air), (50, 32, .clearPipe .right)] ++
      ((List.range 29).map fun k => (k + 51, 32, .air)) := rfl

/-- Unfolding equation for `smm3dwBoxOffsets`. -/
theorem smm3dwBoxOffsets_eq :
    smm3dwBoxOffsets = smm3dwIncOffsets ++ smm3dwDecOffsets ++ smm3dwPzOffsets := rfl

/-- Unfolding equation for `smm3dwBoxTiles`. -/
theorem smm3dwBoxTiles_eq (b : PlanarBox) :
    smm3dwBoxTiles b =
      let o := smmBoxOrigin b
      smm3dwBoxOffsets.map fun e => ⟨o.1 + e.1, o.2 + e.2.1, e.2.2⟩ := rfl

/-- Unfolding equation for `smm3dwWireTiles`. -/
theorem smm3dwWireTiles_eq (w : List (ℕ × ℕ)) :
    smm3dwWireTiles w =
      match w.head? with
      | some hd => (smmPtCoord hd :: smmWirePath w).map fun p => ⟨p.1, p.2, .air⟩
      | none => [] := rfl

/-- Unfolding equation for `smm3dwTerminalTiles`. -/
theorem smm3dwTerminalTiles_eq (L : PlanarLayout) :
    smm3dwTerminalTiles L =
      let st := smmPtCoord L.startPt
      let gl := smmPtCoord L.goalPt
      [⟨st.1, st.2, Smm3dwTileKind.air⟩, ⟨gl.1, gl.2, .air⟩] ++
        L.boxes.flatMap fun b =>
          [b.portPt .incIn, b.portPt .incOut, b.portPt .decNZIn,
           b.portPt .decNZOut, b.portPt .pzIn, b.portPt .pzOut].map fun q =>
            let p := smmPtCoord q
            ⟨p.1, p.2, .air⟩ := rfl

/-- Unfolding equation for `compileToSmm3dw`. -/
theorem compileToSmm3dw_eq (prob : ReachProblem ℕ IncDecNZPZLoc) :
    compileToSmm3dw prob =
      let L := compileToPlanar prob
      let start := smmPtCoord L.startPt
      let goal := smmPtCoord L.goalPt
      let tiles := smm3dwTerminalTiles L ++ L.wires.flatMap smm3dwWireTiles ++
        L.boxes.flatMap smm3dwBoxTiles
      let width := tiles.foldl (fun m t => max m t.x) (max start.1 goal.1) + 10
      let height := tiles.foldl (fun m t => max m t.y) (max start.2 goal.2) + 10
      let incChambers := L.boxes.map fun b =>
        let o := smmBoxOrigin b
        ⟨o.1 + 25, o.2 + 36, o.1 + 32, o.2 + 40⟩
      let decChambers := L.boxes.map fun b =>
        let o := smmBoxOrigin b
        ⟨o.1 + 44, o.2 + 48, o.1 + 32, o.2 + 40, o.1 + 48, o.2 + 33⟩
      let initKoopas := L.boxes.flatMap fun b => List.replicate b.init (smm3dwCtrPos b)
      { width := width
        height := height
        tiles := tiles
        incChambers := incChambers
        decChambers := decChambers
        start := start
        goal := goal
        initKoopas := initKoopas } := rfl

private theorem primrec_smm3dwAirTile :
    Primrec fun p : ℕ × ℕ => (⟨p.1, p.2, Smm3dwTileKind.air⟩ : Smm3dwTile) :=
  (Primrec.of_equiv_symm (e := smm3dwTileEquiv)).comp
    (Primrec.pair Primrec.fst
      (Primrec.pair Primrec.snd (Primrec.const Smm3dwTileKind.air)))

private theorem primrec_smm3dwWireTiles : Primrec smm3dwWireTiles := by
  have hpts : Primrec fun z : List (ℕ × ℕ) × (ℕ × ℕ) =>
      smmPtCoord z.2 :: smmWirePath z.1 :=
    Primrec.list_cons.comp (primrec_smmPtCoord.comp Primrec.snd)
      (primrec_smmWirePath.comp Primrec.fst)
  have hsome : Primrec₂ fun (w : List (ℕ × ℕ)) (hd : ℕ × ℕ) =>
      (smmPtCoord hd :: smmWirePath w).map fun p => (⟨p.1, p.2, .air⟩ : Smm3dwTile) :=
    (Primrec.list_map hpts (primrec_smm3dwAirTile.comp Primrec.snd).to₂).to₂
  exact (Primrec.option_casesOn Primrec.list_head?
    (Primrec.const ([] : List Smm3dwTile)) hsome).of_eq fun w => by
      cases h : w.head? <;> simp [smm3dwWireTiles, h]

private theorem primrec_smm3dwBoxTiles : Primrec smm3dwBoxTiles :=
  (Primrec.list_map (Primrec.const smm3dwBoxOffsets)
    ((Primrec.of_equiv_symm (e := smm3dwTileEquiv)).comp
      (Primrec.pair
        (Primrec.nat_add.comp (Primrec.fst.comp (primrec_smmBoxOrigin.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd))
        (Primrec.pair
          (Primrec.nat_add.comp (Primrec.snd.comp (primrec_smmBoxOrigin.comp Primrec.fst))
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).to₂).of_eq fun _ => rfl

private theorem primrec_planarBox_ports3 :
    Primrec fun b : PlanarBox =>
      [b.portPt .incIn, b.portPt .incOut, b.portPt .decNZIn,
       b.portPt .decNZOut, b.portPt .pzIn, b.portPt .pzOut] := by
  have hbx : Primrec PlanarBox.x :=
    Primrec.fst.comp (Primrec.of_equiv (e := planarBoxEquiv))
  have hby : Primrec PlanarBox.y :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := planarBoxEquiv)))
  have p1 := Primrec.pair hbx (Primrec.nat_add.comp hby (Primrec.const 2))
  have p2 := Primrec.pair hbx (Primrec.nat_add.comp hby (Primrec.const 4))
  have p3 := Primrec.pair (Primrec.nat_add.comp hbx (Primrec.const 5))
    (Primrec.nat_add.comp hby (Primrec.const 4))
  have p4 := Primrec.pair (Primrec.nat_add.comp hbx (Primrec.const 5))
    (Primrec.nat_add.comp hby (Primrec.const 2))
  have p5 := Primrec.pair (Primrec.nat_add.comp hbx (Primrec.const 2))
    (Primrec.nat_add.comp hby (Primrec.const 5))
  have p6 := Primrec.pair (Primrec.nat_add.comp hbx (Primrec.const 2)) hby
  exact (Primrec.list_cons.comp p1 (Primrec.list_cons.comp p2 (Primrec.list_cons.comp p3
    (Primrec.list_cons.comp p4 (Primrec.list_cons.comp p5
      (Primrec.list_cons.comp p6 (Primrec.const []))))))).of_eq fun b => by
        simp [PlanarBox.portPt_eq]

private theorem primrec_smm3dwTerminalTiles : Primrec smm3dwTerminalTiles := by
  have hboxes : Primrec PlanarLayout.boxes :=
    Primrec.fst.comp (Primrec.of_equiv (e := planarLayoutEquiv))
  have hstartPt : Primrec PlanarLayout.startPt :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.of_equiv (e := planarLayoutEquiv))))
  have hgoalPt : Primrec PlanarLayout.goalPt :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.of_equiv (e := planarLayoutEquiv))))
  have hst := primrec_smm3dwAirTile.comp (primrec_smmPtCoord.comp hstartPt)
  have hgl := primrec_smm3dwAirTile.comp (primrec_smmPtCoord.comp hgoalPt)
  have hpair := Primrec.list_cons.comp hst (Primrec.list_cons.comp hgl (Primrec.const []))
  have hboxFlat := Primrec.list_flatMap hboxes
    (Primrec.list_map (primrec_planarBox_ports3.comp Primrec.snd)
      (primrec_smm3dwAirTile.comp (primrec_smmPtCoord.comp Primrec.snd)).to₂).to₂
  exact (Primrec.list_append.comp hpair hboxFlat).of_eq fun _ => rfl

theorem primrec_compileToSmm3dw : Primrec compileToSmm3dw := by
  have hL : Primrec compileToPlanar := primrec_compileToPlanar
  have hboxes : Primrec PlanarLayout.boxes :=
    Primrec.fst.comp (Primrec.of_equiv (e := planarLayoutEquiv))
  have hwires : Primrec PlanarLayout.wires :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := planarLayoutEquiv)))
  have hstartPt : Primrec PlanarLayout.startPt :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.of_equiv (e := planarLayoutEquiv))))
  have hgoalPt : Primrec PlanarLayout.goalPt :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.of_equiv (e := planarLayoutEquiv))))
  have hbinit : Primrec PlanarBox.init :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := planarBoxEquiv)))
  have htiles : Primrec fun p : ReachProblem ℕ IncDecNZPZLoc =>
      smm3dwTerminalTiles (compileToPlanar p) ++
      (compileToPlanar p).wires.flatMap smm3dwWireTiles ++
      (compileToPlanar p).boxes.flatMap smm3dwBoxTiles :=
    Primrec.list_append.comp
      (Primrec.list_append.comp (primrec_smm3dwTerminalTiles.comp hL)
        (Primrec.list_flatMap (hwires.comp hL)
          (primrec_smm3dwWireTiles.comp Primrec.snd).to₂))
      (Primrec.list_flatMap (hboxes.comp hL) (primrec_smm3dwBoxTiles.comp Primrec.snd).to₂)
  have hstart : Primrec fun p => smmPtCoord (compileToPlanar p).startPt :=
    primrec_smmPtCoord.comp (hstartPt.comp hL)
  have hgoal : Primrec fun p => smmPtCoord (compileToPlanar p).goalPt :=
    primrec_smmPtCoord.comp (hgoalPt.comp hL)
  have htx : Primrec Smm3dwTile.x :=
    Primrec.fst.comp (Primrec.of_equiv (e := smm3dwTileEquiv))
  have hty : Primrec Smm3dwTile.y :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := smm3dwTileEquiv)))
  have hwidth : Primrec fun p => (compileToSmm3dw p).width :=
    Primrec.nat_add.comp
      (Primrec.list_foldl htiles
        (Primrec.nat_max.comp (Primrec.fst.comp hstart) (Primrec.fst.comp hgoal))
        (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
          (htx.comp (Primrec.snd.comp Primrec.snd))).to₂)
      (Primrec.const 10)
  have hheight : Primrec fun p => (compileToSmm3dw p).height :=
    Primrec.nat_add.comp
      (Primrec.list_foldl htiles
        (Primrec.nat_max.comp (Primrec.snd.comp hstart) (Primrec.snd.comp hgoal))
        (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
          (hty.comp (Primrec.snd.comp Primrec.snd))).to₂)
      (Primrec.const 10)
  have hincC : Primrec fun p => (compileToSmm3dw p).incChambers :=
    Primrec.list_map (hboxes.comp hL)
      ((Primrec.of_equiv_symm (e := smm3dwIncChamberEquiv)).comp
        (Primrec.pair
          (Primrec.pair
            (Primrec.nat_add.comp
              (Primrec.fst.comp (primrec_smmBoxOrigin.comp Primrec.snd)) (Primrec.const 25))
            (Primrec.nat_add.comp
              (Primrec.snd.comp (primrec_smmBoxOrigin.comp Primrec.snd)) (Primrec.const 36)))
          (Primrec.pair
            (Primrec.nat_add.comp
              (Primrec.fst.comp (primrec_smmBoxOrigin.comp Primrec.snd)) (Primrec.const 32))
            (Primrec.nat_add.comp
              (Primrec.snd.comp (primrec_smmBoxOrigin.comp Primrec.snd)) (Primrec.const 40))))).to₂
  have hdecC : Primrec fun p => (compileToSmm3dw p).decChambers :=
    Primrec.list_map (hboxes.comp hL)
      ((Primrec.of_equiv_symm (e := smm3dwDecChamberEquiv)).comp
        (Primrec.pair
          (Primrec.pair
            (Primrec.nat_add.comp
              (Primrec.fst.comp (primrec_smmBoxOrigin.comp Primrec.snd)) (Primrec.const 44))
            (Primrec.nat_add.comp
              (Primrec.snd.comp (primrec_smmBoxOrigin.comp Primrec.snd)) (Primrec.const 48)))
          (Primrec.pair
            (Primrec.pair
              (Primrec.nat_add.comp
                (Primrec.fst.comp (primrec_smmBoxOrigin.comp Primrec.snd)) (Primrec.const 32))
              (Primrec.nat_add.comp
                (Primrec.snd.comp (primrec_smmBoxOrigin.comp Primrec.snd)) (Primrec.const 40)))
            (Primrec.pair
              (Primrec.nat_add.comp
                (Primrec.fst.comp (primrec_smmBoxOrigin.comp Primrec.snd)) (Primrec.const 48))
              (Primrec.nat_add.comp
                (Primrec.snd.comp (primrec_smmBoxOrigin.comp Primrec.snd))
                (Primrec.const 33)))))).to₂
  have hik : Primrec fun p => (compileToSmm3dw p).initKoopas := by
    refine Primrec.list_flatMap (hboxes.comp hL) ?_
    have hctr : Primrec fun b : PlanarBox => smm3dwCtrPos b :=
      (Primrec.pair
        (Primrec.nat_add.comp (Primrec.fst.comp primrec_smmBoxOrigin) (Primrec.const 32))
        (Primrec.nat_add.comp (Primrec.snd.comp primrec_smmBoxOrigin)
          (Primrec.const 40))).of_eq fun _ => rfl
    exact (Primrec.list_map (Primrec.list_range.comp (hbinit.comp Primrec.snd))
      (hctr.comp (Primrec.snd.comp Primrec.fst)).to₂).to₂.of_eq fun _ _ => by
        simp [List.map_const']
  exact ((Primrec.of_equiv_symm (e := smm3dwLevelEquiv)).comp
    (Primrec.pair (Primrec.pair hwidth hheight)
      (Primrec.pair (Primrec.pair htiles (Primrec.pair hincC hdecC))
        (Primrec.pair hstart (Primrec.pair hgoal hik))))).of_eq fun _ => rfl

end Smm3dwCompiler

section Smm3dwTileLookup

/-- Helper fold lookup on an arbitrary tile list. -/
@[expose] def smm3dwListTileLookup (l : List Smm3dwTile) (p : ℕ × ℕ)
    (init : Option Smm3dwTileKind) : Option Smm3dwTileKind :=
  l.foldl
    (fun acc t => if acc.isNone && t.x == p.1 && t.y == p.2 then some t.kind else acc) init

theorem smm3dwListTileLookup_some (l : List Smm3dwTile) (p : ℕ × ℕ)
    (k : Smm3dwTileKind) :
    smm3dwListTileLookup l p (some k) = some k := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simpa [smm3dwListTileLookup, List.foldl_cons] using ih

theorem smm3dwListTileLookup_append (l₁ l₂ : List Smm3dwTile) (p : ℕ × ℕ)
    (init : Option Smm3dwTileKind) :
    smm3dwListTileLookup (l₁ ++ l₂) p init =
      smm3dwListTileLookup l₂ p (smm3dwListTileLookup l₁ p init) := by
  simp [smm3dwListTileLookup, List.foldl_append]

theorem smm3dwListTileLookup_none_of_forall (l : List Smm3dwTile) (p : ℕ × ℕ)
    (h : ∀ t ∈ l, (t.x, t.y) ≠ p) :
    smm3dwListTileLookup l p none = none := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    simp only [smm3dwListTileLookup, List.foldl_cons, Option.isNone_none, Bool.true_and]
    have ht : (t.x == p.1 && t.y == p.2) = false := by
      cases hx : t.x == p.1 <;> cases hy : t.y == p.2 <;> try rfl
      exfalso; apply h t (by simp); ext <;> simp_all
    rw [ht]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ih fun t' ht' => h t' (by simp [ht'])

theorem smm3dwListTileLookup_eq_air_of_mem (l : List Smm3dwTile) (p : ℕ × ℕ)
    (hair : ∀ t ∈ l, t.kind = .air) (hmem : ∃ t ∈ l, t.x = p.1 ∧ t.y = p.2) :
    smm3dwListTileLookup l p none = some .air := by
  induction l with
  | nil => rcases hmem with ⟨_, hm, _⟩; cases hm
  | cons t ts ih =>
    simp only [smm3dwListTileLookup, List.foldl_cons, Option.isNone_none, Bool.true_and]
    by_cases hhit : t.x = p.1 ∧ t.y = p.2
    · have hcond : (t.x == p.1 && t.y == p.2) = true := by simp [hhit.1, hhit.2]
      rw [hcond]; simp only [↓reduceIte, hair t (by simp)]
      exact smm3dwListTileLookup_some ts p .air
    · have hcond : (t.x == p.1 && t.y == p.2) = false := by
        cases hx : t.x == p.1 <;> cases hy : t.y == p.2 <;> try rfl
        exfalso; exact hhit ⟨by simpa using hx, by simpa using hy⟩
      rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hmem with ⟨t', ht', ht'eq⟩
      simp only [List.mem_cons] at ht'
      rcases ht' with rfl | ht'
      · exact absurd ht'eq hhit
      · exact ih (fun x hx => hair x (by simp [hx])) ⟨t', ht', ht'eq⟩

theorem smm3dwListTileLookup_eq_of_nodup (l : List Smm3dwTile) (p : ℕ × ℕ)
    (hnod : (l.map fun t => (t.x, t.y)).Nodup)
    {t₀ : Smm3dwTile} (ht₀ : t₀ ∈ l) (hxy : (t₀.x, t₀.y) = p) :
    smm3dwListTileLookup l p none = some t₀.kind := by
  induction l with
  | nil => cases ht₀
  | cons t ts ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnod
    simp only [List.mem_cons] at ht₀
    simp only [smm3dwListTileLookup, List.foldl_cons, Option.isNone_none, Bool.true_and]
    rcases ht₀ with rfl | ht₀
    · have hcond : (t₀.x == p.1 && t₀.y == p.2) = true := by simp [← hxy]
      rw [hcond]; simp only [↓reduceIte]
      exact smm3dwListTileLookup_some ts p t₀.kind
    · have hne : (t.x, t.y) ≠ p := by
        intro heq; apply hnod.1
        exact ⟨t₀, ht₀, hxy.trans heq.symm⟩
      have hcond : (t.x == p.1 && t.y == p.2) = false := by
        cases hx : t.x == p.1 <;> cases hy : t.y == p.2 <;> try rfl
        exfalso; apply hne; ext <;> simp_all
      rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hnod.2 ht₀

theorem smm3dwListTileLookup_some_mem (l : List Smm3dwTile) (p : ℕ × ℕ)
    (k : Smm3dwTileKind) :
    ∀ init : Option Smm3dwTileKind,
      smm3dwListTileLookup l p init = some k →
      init = some k ∨ ∃ t ∈ l, t.x = p.1 ∧ t.y = p.2 ∧ t.kind = k := by
  induction l with
  | nil => intro init h; exact Or.inl h
  | cons t ts ih =>
    intro init h
    rw [smm3dwListTileLookup, List.foldl_cons] at h
    by_cases hcond : init.isNone = true ∧ t.x = p.1 ∧ t.y = p.2
    · have hc : (init.isNone && t.x == p.1 && t.y == p.2) = true := by
        simp [hcond.1, hcond.2.1, hcond.2.2]
      rw [hc] at h; simp only [↓reduceIte] at h
      have h2 := smm3dwListTileLookup_some ts p t.kind
      dsimp [smm3dwListTileLookup] at h2
      rw [h2] at h
      cases h
      exact Or.inr ⟨t, by simp, hcond.2.1, hcond.2.2, rfl⟩
    · have hc : (init.isNone && t.x == p.1 && t.y == p.2) = false := by
        cases hi : init.isNone <;> cases hx : t.x == p.1 <;> cases hy : t.y == p.2 <;> try rfl
        exfalso; exact hcond ⟨hi, by simpa using hx, by simpa using hy⟩
      rw [hc] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases ih init h with hi | ⟨t', ht', ht'eq⟩
      · exact Or.inl hi
      · exact Or.inr ⟨t', by simp [ht'], ht'eq⟩

theorem smm3dwBoxTiles_inOpen {b : PlanarBox} {t : Smm3dwTile}
    (ht : t ∈ smm3dwBoxTiles b) :
    inBoxOpenInterior b (t.x, t.y) = true := by
  dsimp [smm3dwBoxTiles] at ht
  rw [List.mem_map] at ht
  rcases ht with ⟨e, he, rfl⟩
  have hbd := List.all_eq_true.1 smm3dwBoxOffsets_bounds e he
  rw [decide_eq_true_eq] at hbd
  rw [inBoxOpenInterior_eq, decide_eq_true_eq]
  simp only [smmBoxOrigin_eq, smmScale_eq]
  omega

theorem smm3dwBoxTiles_nodup (b : PlanarBox) :
    ((smm3dwBoxTiles b).map fun t => (t.x, t.y)).Nodup := by
  dsimp [smm3dwBoxTiles]
  rw [List.map_map]
  rw [show ((fun t : Smm3dwTile => (t.x, t.y)) ∘
      fun e : ℕ × ℕ × Smm3dwTileKind =>
        ({ x := (smmBoxOrigin b).1 + e.1,
           y := (smmBoxOrigin b).2 + e.2.1, kind := e.2.2 } : Smm3dwTile)) =
      (fun p : ℕ × ℕ => ((smmBoxOrigin b).1 + p.1, (smmBoxOrigin b).2 + p.2)) ∘
        (fun x : ℕ × ℕ × Smm3dwTileKind => (x.1, x.2.1)) from rfl, ← List.map_map]
  refine List.Nodup.map ?_ smm3dwBoxOffsets_nodup
  intro p q hpq
  have h1 := (Prod.mk.inj hpq).1
  have h2 := (Prod.mk.inj hpq).2
  ext <;> omega

private theorem smm3_allBoxPairs_nodup :
    ∀ bs : List PlanarBox, allBoxPairs bs = true → bs.Nodup := by
  intro bs h
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [allBoxPairs_cons, Bool.and_eq_true, List.all_eq_true] at h
    refine List.nodup_cons.2 ⟨fun hb => ?_, ih h.2⟩
    have hd := h.1 b hb
    rw [PlanarBox.disjoint_eq, decide_eq_true_eq] at hd
    omega

private theorem wireHead_onWire3 {boxes : List PlanarBox} {w : List (ℕ × ℕ)} {hd : ℕ × ℕ}
    (hw : validWire boxes w = true) (hhd : w.head? = some hd) :
    onWireBool w (smmPtCoord hd) = true := by
  simp only [validWire_eq] at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hw
  cases w with
  | nil => simp at hhd
  | cons a tl =>
    cases tl with
    | nil => simp at hw
    | cons b rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      have hadj := hw.1.2 0 (by simp)
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at hadj
      simp only [onWireBool_eq]; simp only [List.any_eq_true, List.mem_range]
      refine ⟨0, by simp, ?_⟩
      simp only [Nat.zero_add, List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [onSegBool_eq_true]
      simp only [gridAdj_eq] at hadj; rw [decide_eq_true_eq] at hadj
      simp only [smmPtCoord_eq, smmScale_eq]
      refine ⟨hadj, ?_⟩
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; exact ⟨by omega, trivial, by omega, by omega⟩
      · right; exact ⟨by omega, trivial, by omega, by omega⟩
      · left; exact ⟨by omega, trivial, by omega, by omega⟩
      · left; exact ⟨by omega, trivial, by omega, by omega⟩

private theorem terminalTile_no_boxOpen3 {prob : ReachProblem ℕ IncDecNZPZLoc}
    {t : Smm3dwTile} (ht : t ∈ smm3dwTerminalTiles (compileToPlanar prob))
    {b : PlanarBox} (hb : b ∈ (compileToPlanar prob).boxes) :
    inBoxOpenInterior b (t.x, t.y) = false := by
  let L := compileToPlanar prob
  rw [inBoxOpenInterior_eq_false]
  intro hopen
  have hv := compileToPlanar_isValid prob
  simp only [PlanarLayout.isValid_eq] at hv; simp only [Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true'] at hv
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
      · have hd := hx.1 a ha; simp only [PlanarBox.disjoint_eq, decide_eq_true_eq] at hd ⊢; omega
      · exact ih hx.2 a ha c hc hac
  dsimp [smm3dwTerminalTiles] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_map] at ht
  rcases ht with rfl | rfl | ⟨b', hb', q, hq, htq⟩
  · have hnb := hv.1.2 b hb
    simp only [PlanarBox.containsBlocked_eq, PlanarBox.portPt_eq] at hnb
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not,
      decide_eq_true_eq, Prod.ext_iff] at hnb
    simp only [smmPtCoord_eq, smmScale_eq] at hopen
    rcases hnb with h | h <;> omega
  · have hnb := hv.2 b hb
    simp only [PlanarBox.containsBlocked_eq, PlanarBox.portPt_eq] at hnb
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not,
      decide_eq_true_eq, Prod.ext_iff] at hnb
    simp only [smmPtCoord_eq, smmScale_eq] at hopen
    rcases hnb with h | h <;> omega
  · subst htq
    have hqb : q = b'.portPt .incIn ∨ q = b'.portPt .incOut ∨ q = b'.portPt .decNZIn ∨
        q = b'.portPt .decNZOut ∨ q = b'.portPt .pzIn ∨ q = b'.portPt .pzOut := by
      simpa using hq
    by_cases heq : b = b'
    · subst heq
      simp only [smmPtCoord_eq, smmScale_eq] at hopen
      rcases hqb with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [PlanarBox.portPt_eq] at hopen <;> omega
    · have hd := hall _ hv.1.1.1.1 b hb b' hb' heq
      rw [PlanarBox.disjoint_eq, decide_eq_true_eq] at hd
      simp only [smmPtCoord_eq, smmScale_eq] at hopen
      rcases hqb with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [PlanarBox.portPt_eq] at hopen <;> omega

theorem smm3dwTileAt_box {prob : ReachProblem ℕ IncDecNZPZLoc}
    {b : PlanarBox} (hb : b ∈ (compileToPlanar prob).boxes)
    {e : ℕ × ℕ × Smm3dwTileKind} (he : e ∈ smm3dwBoxOffsets) :
    smm3dwTileAt (compileToSmm3dw prob)
      ((smmBoxOrigin b).1 + e.1, (smmBoxOrigin b).2 + e.2.1) = e.2.2 := by
  let L := compileToPlanar prob
  let p := ((smmBoxOrigin b).1 + e.1, (smmBoxOrigin b).2 + e.2.1)
  have ht_in : (⟨p.1, p.2, e.2.2⟩ : Smm3dwTile) ∈ smm3dwBoxTiles b := by
    dsimp [smm3dwBoxTiles]; exact List.mem_map.2 ⟨e, he, rfl⟩
  have hopen : inBoxOpenInterior b p = true := smm3dwBoxTiles_inOpen ht_in
  simp only [smm3dwTileAt_eq, compileToSmm3dw]
  change (smm3dwListTileLookup
    (smm3dwTerminalTiles L ++ L.wires.flatMap smm3dwWireTiles ++
      L.boxes.flatMap smm3dwBoxTiles) p none).getD .ground = e.2.2
  rw [smm3dwListTileLookup_append, smm3dwListTileLookup_append]
  have hterm : smm3dwListTileLookup (smm3dwTerminalTiles L) p none = none := by
    refine smm3dwListTileLookup_none_of_forall _ p fun t ht heq => ?_
    have hno := terminalTile_no_boxOpen3 ht hb
    rw [heq, hopen] at hno; cases hno
  have hwire : smm3dwListTileLookup (L.wires.flatMap smm3dwWireTiles) p none = none := by
    refine smm3dwListTileLookup_none_of_forall _ p fun t ht heq => ?_
    rw [List.mem_flatMap] at ht
    rcases ht with ⟨w, hw, htw⟩
    dsimp [smm3dwWireTiles] at htw
    cases hhd : w.head? with
    | none => rw [hhd] at htw; cases htw
    | some hd =>
      rw [hhd, List.mem_map] at htw
      rcases htw with ⟨q, hq, rfl⟩
      have hv := compileToPlanar_isValid prob
      simp only [PlanarLayout.isValid_eq] at hv; simp only [Bool.and_eq_true] at hv
      have hvw := List.all_eq_true.1 hv.1.1.1.2 w hw
      obtain ⟨wa, wb, hab⟩ := wireEndsOf_of_valid hvw
      have hspec := smmWirePath_spec hvw hab
      have hon : onWireBool w q = true := by
        rcases List.mem_cons.1 hq with rfl | hq
        · exact wireHead_onWire3 hvw hhd
        · exact hspec.2.1 q hq
      have hno := validWire_no_boxOpenInterior hw hon b hb
      have hqp : q = p := heq
      rw [hqp, hopen] at hno; cases hno
  rw [hterm, hwire]
  have hboxes_lookup : ∀ bs : List PlanarBox,
      (∀ b' ∈ bs, b' ≠ b → inBoxClosed b' p = false) →
      b ∈ bs → bs.Nodup →
      smm3dwListTileLookup (bs.flatMap smm3dwBoxTiles) p none = some e.2.2 := by
    intro bs hdis hmem hnod
    induction bs with
    | nil => cases hmem
    | cons b' bs' ih =>
      simp only [List.flatMap_cons, smm3dwListTileLookup_append]
      simp only [List.mem_cons] at hmem
      simp only [List.nodup_cons] at hnod
      by_cases heq : b' = b
      · subst heq
        rw [smm3dwListTileLookup_eq_of_nodup (smm3dwBoxTiles b') p
          (smm3dwBoxTiles_nodup b') ht_in rfl, smm3dwListTileLookup_some]
      · have hnone : smm3dwListTileLookup (smm3dwBoxTiles b') p none = none := by
          refine smm3dwListTileLookup_none_of_forall _ p fun t ht htp => ?_
          have hc := inBoxOpenInterior_implies_closed (htp ▸ smm3dwBoxTiles_inOpen ht)
          have hfa := hdis b' (by simp) heq
          rw [hc] at hfa; cases hfa
        rw [hnone]
        exact ih (fun x hx hxb => hdis x (by simp [hx]) hxb)
          (hmem.resolve_left (Ne.symm heq)) hnod.2
  have hno_dup : L.boxes.Nodup := by
    have hv := compileToPlanar_isValid prob
    simp only [PlanarLayout.isValid_eq] at hv; simp only [Bool.and_eq_true] at hv
    exact smm3_allBoxPairs_nodup _ hv.1.1.1.1
  have hdis_p : ∀ b' ∈ L.boxes, b' ≠ b → inBoxClosed b' p = false := by
    intro b' hb' hne
    cases hc : inBoxClosed b' p
    · rfl
    · exfalso; exact inBoxClosed_disjoint hb' hb hne hc (inBoxOpenInterior_implies_closed hopen)
  rw [hboxes_lookup L.boxes hdis_p hb hno_dup]
  rfl

theorem smm3dwTileAt_air_terminal
    {prob : ReachProblem ℕ IncDecNZPZLoc} {t : Smm3dwTile}
    (ht : t ∈ smm3dwTerminalTiles (compileToPlanar prob)) :
    smm3dwTileAt (compileToSmm3dw prob) (t.x, t.y) = .air := by
  let L := compileToPlanar prob
  simp only [smm3dwTileAt_eq, compileToSmm3dw]
  change (smm3dwListTileLookup
    (smm3dwTerminalTiles L ++ L.wires.flatMap smm3dwWireTiles ++
      L.boxes.flatMap smm3dwBoxTiles) (t.x, t.y) none).getD .ground = .air
  rw [smm3dwListTileLookup_append, smm3dwListTileLookup_append]
  have hair : ∀ t' ∈ smm3dwTerminalTiles L, t'.kind = .air := by
    intro t' ht'
    dsimp [smm3dwTerminalTiles] at ht'
    simp only [List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_map] at ht'
    rcases ht' with rfl | rfl | ⟨_, _, _, _, h⟩
    · rfl
    · rfl
    · rw [← h]
  rw [smm3dwListTileLookup_eq_air_of_mem _ _ hair ⟨t, ht, rfl, rfl⟩,
    smm3dwListTileLookup_some, smm3dwListTileLookup_some]
  rfl

theorem smm3dwTileAt_air_wirePt
    {prob : ReachProblem ℕ IncDecNZPZLoc} {w : List (ℕ × ℕ)}
    (hw : w ∈ (compileToPlanar prob).wires) {pt : ℕ × ℕ}
    (hpt : (⟨pt.1, pt.2, .air⟩ : Smm3dwTile) ∈ smm3dwWireTiles w) :
    smm3dwTileAt (compileToSmm3dw prob) pt = .air := by
  let L := compileToPlanar prob
  simp only [smm3dwTileAt_eq, compileToSmm3dw]
  change (smm3dwListTileLookup
    (smm3dwTerminalTiles L ++ L.wires.flatMap smm3dwWireTiles ++
      L.boxes.flatMap smm3dwBoxTiles) pt none).getD .ground = .air
  rw [smm3dwListTileLookup_append, smm3dwListTileLookup_append]
  cases h1 : smm3dwListTileLookup (smm3dwTerminalTiles L) pt none with
  | some k =>
    have hair : ∀ t' ∈ smm3dwTerminalTiles L, t'.kind = .air := by
      intro t' ht'
      dsimp [smm3dwTerminalTiles] at ht'
      simp only [List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_map] at ht'
      rcases ht' with rfl | rfl | ⟨_, _, _, _, h⟩
      · rfl
      · rfl
      · rw [← h]
    rcases smm3dwListTileLookup_some_mem (smm3dwTerminalTiles L) pt k none h1 with
      hnone | ⟨t', ht', _, _, htk⟩
    · cases hnone
    · rw [← htk, hair t' ht']
      simp [smm3dwListTileLookup_some]
  | none =>
    have hairW : ∀ t' ∈ L.wires.flatMap smm3dwWireTiles, t'.kind = .air := by
      intro t' ht'
      rw [List.mem_flatMap] at ht'
      rcases ht' with ⟨w', _, htw'⟩
      dsimp [smm3dwWireTiles] at htw'
      cases hhd : w'.head? with
      | none => rw [hhd] at htw'; cases htw'
      | some hd => rw [hhd, List.mem_map] at htw'; rcases htw' with ⟨_, _, rfl⟩; rfl
    have hmemW : ∃ t' ∈ L.wires.flatMap smm3dwWireTiles, t'.x = pt.1 ∧ t'.y = pt.2 :=
      ⟨⟨pt.1, pt.2, .air⟩, List.mem_flatMap.2 ⟨w, hw, hpt⟩, rfl, rfl⟩
    rw [smm3dwListTileLookup_eq_air_of_mem _ pt hairW hmemW, smm3dwListTileLookup_some]
    rfl

theorem smm3dwTileAt_not_ground_cases
    {prob : ReachProblem ℕ IncDecNZPZLoc} {pt : ℕ × ℕ}
    (hng : smm3dwTileAt (compileToSmm3dw prob) pt ≠ .ground) :
    (∃ b ∈ (compileToPlanar prob).boxes, ∃ e ∈ smm3dwBoxOffsets,
      pt = ((smmBoxOrigin b).1 + e.1, (smmBoxOrigin b).2 + e.2.1)) ∨
    (pt = smmPtCoord (compileToPlanar prob).startPt ∨
      pt = smmPtCoord (compileToPlanar prob).goalPt ∨
      (∃ b ∈ (compileToPlanar prob).boxes, ∃ loc, pt = smmPtCoord (b.portPt loc)) ∨
      (∃ w ∈ (compileToPlanar prob).wires, onWireBool w pt = true)) := by
  let L := compileToPlanar prob
  simp only [smm3dwTileAt_eq, compileToSmm3dw] at hng
  change (smm3dwListTileLookup
    (smm3dwTerminalTiles L ++ L.wires.flatMap smm3dwWireTiles ++
      L.boxes.flatMap smm3dwBoxTiles) pt none).getD .ground ≠ .ground at hng
  cases hlu : smm3dwListTileLookup
      (smm3dwTerminalTiles L ++ L.wires.flatMap smm3dwWireTiles ++
        L.boxes.flatMap smm3dwBoxTiles) pt none with
  | none => rw [hlu] at hng; exact absurd rfl hng
  | some k =>
    rcases smm3dwListTileLookup_some_mem _ pt k none hlu with hnone | ⟨t, ht, htx, hty, _⟩
    · cases hnone
    simp only [List.mem_append, List.mem_flatMap] at ht
    rcases ht with (ht_term | ⟨w, hw, htw⟩) | ⟨b, hb, htb⟩
    · right
      dsimp [smm3dwTerminalTiles] at ht_term
      simp only [List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_map] at ht_term
      rcases ht_term with rfl | rfl | ⟨b, hb, q, hq, htq⟩
      · left; exact Prod.ext htx.symm hty.symm
      · right; left; exact Prod.ext htx.symm hty.symm
      · right; right; left
        subst htq
        have hqb : q = b.portPt .incIn ∨ q = b.portPt .incOut ∨ q = b.portPt .decNZIn ∨
            q = b.portPt .decNZOut ∨ q = b.portPt .pzIn ∨ q = b.portPt .pzOut := by simpa using hq
        refine ⟨b, hb, ?_⟩
        rcases hqb with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨.incIn, Prod.ext htx.symm hty.symm⟩
        · exact ⟨.incOut, Prod.ext htx.symm hty.symm⟩
        · exact ⟨.decNZIn, Prod.ext htx.symm hty.symm⟩
        · exact ⟨.decNZOut, Prod.ext htx.symm hty.symm⟩
        · exact ⟨.pzIn, Prod.ext htx.symm hty.symm⟩
        · exact ⟨.pzOut, Prod.ext htx.symm hty.symm⟩
    · right; right; right; right
      dsimp [smm3dwWireTiles] at htw
      cases hhd : w.head? with
      | none => rw [hhd] at htw; cases htw
      | some hd =>
        rw [hhd, List.mem_map] at htw
        rcases htw with ⟨q, hq, rfl⟩
        have hptq : pt = q := Prod.ext htx.symm hty.symm
        subst hptq
        have hv := compileToPlanar_isValid prob
        simp only [PlanarLayout.isValid_eq] at hv; simp only [Bool.and_eq_true] at hv
        have hvw := List.all_eq_true.1 hv.1.1.1.2 w hw
        obtain ⟨wa, wb, hab⟩ := wireEndsOf_of_valid hvw
        rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨w, hw, wireHead_onWire3 hvw hhd⟩
        · exact ⟨w, hw, (smmWirePath_spec hvw hab).2.1 pt hq⟩
    · left
      dsimp [smm3dwBoxTiles] at htb
      rw [List.mem_map] at htb
      rcases htb with ⟨e, he, rfl⟩
      exact ⟨b, hb, e, he, Prod.ext htx.symm hty.symm⟩

private theorem foldl_max_x_le3 (l : List Smm3dwTile) (init : ℕ) :
    init ≤ l.foldl (fun m t => max m t.x) init ∧
      ∀ t ∈ l, t.x ≤ l.foldl (fun m t => max m t.x) init := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.mem_cons]
    have h := ih (max init a.x)
    refine ⟨le_trans (le_max_left _ _) h.1, fun x hx => ?_⟩
    rcases hx with rfl | hx
    · exact le_trans (le_max_right _ _) h.1
    · exact h.2 x hx

private theorem foldl_max_y_le3 (l : List Smm3dwTile) (init : ℕ) :
    init ≤ l.foldl (fun m t => max m t.y) init ∧
      ∀ t ∈ l, t.y ≤ l.foldl (fun m t => max m t.y) init := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.mem_cons]
    have h := ih (max init a.y)
    refine ⟨le_trans (le_max_left _ _) h.1, fun x hx => ?_⟩
    rcases hx with rfl | hx
    · exact le_trans (le_max_right _ _) h.1
    · exact h.2 x hx

theorem compileToSmm3dw_tile_lt_bounds
    {prob : ReachProblem ℕ IncDecNZPZLoc} {t : Smm3dwTile}
    (ht : t ∈ (compileToSmm3dw prob).tiles) :
    t.x < (compileToSmm3dw prob).width ∧
      t.y < (compileToSmm3dw prob).height := by
  dsimp [compileToSmm3dw] at ht ⊢
  have hx := (foldl_max_x_le3 _
    (max (smmPtCoord (compileToPlanar prob).startPt).1
      (smmPtCoord (compileToPlanar prob).goalPt).1)).2 t ht
  have hy := (foldl_max_y_le3 _
    (max (smmPtCoord (compileToPlanar prob).startPt).2
      (smmPtCoord (compileToPlanar prob).goalPt).2)).2 t ht
  omega

theorem compileToSmm3dw_tileAt_not_ground_bounds
    {prob : ReachProblem ℕ IncDecNZPZLoc} {pt : ℕ × ℕ}
    (hng : smm3dwTileAt (compileToSmm3dw prob) pt ≠ .ground) :
    pt.1 < (compileToSmm3dw prob).width ∧
      pt.2 < (compileToSmm3dw prob).height := by
  simp only [smm3dwTileAt_eq] at hng
  change (smm3dwListTileLookup (compileToSmm3dw prob).tiles pt none).getD
    .ground ≠ .ground at hng
  cases hlu : smm3dwListTileLookup (compileToSmm3dw prob).tiles pt none with
  | none => rw [hlu] at hng; exact absurd rfl hng
  | some k =>
    rcases smm3dwListTileLookup_some_mem _ pt k none hlu with hnone | ⟨t, ht, htx, hty, _⟩
    · cases hnone
    have hbd := compileToSmm3dw_tile_lt_bounds ht
    omega

end Smm3dwTileLookup

end Papers.arxiv_2405_10546
