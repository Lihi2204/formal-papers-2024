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

public import Papers.arxiv_2405_10546.SMM2NormalModel
import Papers.arxiv_2405_10546.SMM1Compiler

/-!
# Super Mario Maker 2 (Normal Styles) Compiler and Tile Lookup Helpers (Section 4.2)

Compiles any `Inc-DecNZ-PZ` reachability problem into an `Smm2NormalLevel`
(`compileToSmm2Normal`), proves primitive recursiveness (`primrec_compileToSmm2Normal`),
and provides tile lookup, boundary, and nodup lemmas for completeness and soundness.
-/

public section

namespace Papers.arxiv_2405_10546

section Smm2NormalCompiler

/-- Counter platform position for big Goombas on global ground track platform in box `b`. -/
@[expose] def smm2NormalCtrPos (b : PlanarBox) : ℕ × ℕ :=
  (smmScale * b.x + 8 + 32, smmScale * b.y + 8 + 40)

/-- INC-band local tile offsets (`1 ≤ dx ≤ 30`) for SMM2 Normal styles (`§4.2`). -/
@[expose] def smm2NormalIncOffsets : List (ℕ × ℕ × Smm2NormalTileKind) :=
  ((List.range 23).map fun k => (k + 1, 32, .air)) ++
  [(24, 32, .oneWay .right), (25, 32, .onOffSwitch), (26, 32, .oneWay .right),
   (27, 32, .donutBlock), (28, 32, .onOffBlock false), (29, 32, .air),
   (30, 32, .air), (30, 33, .oneWay .down)] ++
  ((List.range 31).map fun k => (30, k + 34, .air)) ++
  ((List.range 29).map fun k => (k + 1, 64, .air))

/-- PZ-band local tile offsets (`dx = 32`, `1 ≤ dy ≤ 79`) for SMM2 Normal styles. -/
@[expose] def smm2NormalPzOffsets : List (ℕ × ℕ × Smm2NormalTileKind) :=
  ((List.range 38).map fun k => (32, k + 42, .air)) ++
  [(32, 41, .trackPlatform), (32, 40, .air), (32, 39, .oneWay .up)] ++
  ((List.range 38).map fun k => (32, k + 1, .air))

/-- DecNZ-band local tile offsets (`44 ≤ dx ≤ 79`, `32 ≤ dy ≤ 64`) for SMM2 Normal styles. -/
@[expose] def smm2NormalDecOffsets : List (ℕ × ℕ × Smm2NormalTileKind) :=
  ((List.range 36).map fun k => (k + 44, 64, .air)) ++
  ((List.range 14).map fun k => (44, k + 50, .air)) ++
  [(44, 49, .oneWay .up), (44, 48, .pSwitchTrigger), (44, 47, .pBlock false),
   (45, 48, .oneWay .right)] ++
  ((List.range 17).map fun k => (46, k + 32, .air)) ++
  [(47, 32, .air), (48, 32, .air), (48, 33, .air), (48, 34, .spike),
   (49, 32, .air), (50, 32, .oneWay .right)] ++
  ((List.range 29).map fun k => (k + 51, 32, .air))

/-- Combined interior tile offsets `(dx, dy, kind)` strictly inside `1 ≤ dx, dy ≤ 79`. -/
@[expose] def smm2NormalBoxOffsets : List (ℕ × ℕ × Smm2NormalTileKind) :=
  smm2NormalIncOffsets ++ smm2NormalDecOffsets ++ smm2NormalPzOffsets

theorem smm2NormalIncOffsets_mem {e : ℕ × ℕ × Smm2NormalTileKind}
    (he : e ∈ smm2NormalIncOffsets) :
    1 ≤ e.1 ∧ e.1 ≤ 30 ∧ 1 ≤ e.2.1 ∧ e.2.1 ≤ 64 := by
  simp only [smm2NormalIncOffsets, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((⟨k, hk, rfl⟩ | hlit) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
  · dsimp only; omega
  · rcases hlit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  · dsimp only; omega
  · dsimp only; omega

theorem smm2NormalDecOffsets_mem {e : ℕ × ℕ × Smm2NormalTileKind}
    (he : e ∈ smm2NormalDecOffsets) :
    44 ≤ e.1 ∧ e.1 ≤ 79 ∧ 32 ≤ e.2.1 ∧ e.2.1 ≤ 64 := by
  simp only [smm2NormalDecOffsets, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | h1) | ⟨k, hk, rfl⟩) | h2) | ⟨k, hk, rfl⟩
  · dsimp only; omega
  · dsimp only; omega
  · rcases h1 with rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  · dsimp only; omega
  · rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  · dsimp only; omega

theorem smm2NormalPzOffsets_mem {e : ℕ × ℕ × Smm2NormalTileKind}
    (he : e ∈ smm2NormalPzOffsets) :
    e.1 = 32 ∧ 1 ≤ e.2.1 ∧ e.2.1 ≤ 79 := by
  simp only [smm2NormalPzOffsets, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((⟨k, hk, rfl⟩ | h1) | ⟨k, hk, rfl⟩)
  · dsimp only; omega
  · rcases h1 with rfl | rfl | rfl <;> (dsimp only; omega)
  · dsimp only; omega

theorem smm2NormalBoxOffsets_bounds :
    smm2NormalBoxOffsets.all
      (fun e => decide (1 ≤ e.1 ∧ e.1 ≤ 79 ∧ 1 ≤ e.2.1 ∧ e.2.1 ≤ 79)) = true := by
  rw [List.all_eq_true]
  intro e he
  rw [decide_eq_true_eq]
  simp only [smm2NormalBoxOffsets, List.mem_append] at he
  rcases he with (h | h) | h
  · have := smm2NormalIncOffsets_mem h; omega
  · have := smm2NormalDecOffsets_mem h; omega
  · have := smm2NormalPzOffsets_mem h; omega

private theorem nodup_range_map2 {α : Type*} (n : ℕ) (f : ℕ → α)
    (hinj : ∀ a < n, ∀ b < n, f a = f b → a = b) : ((List.range n).map f).Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i j hij hlt hget
  simp only [List.length_map, List.length_range] at hlt
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
    List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range] at hget
  exact absurd (hinj i (by omega) j hlt (Option.some.inj hget)) (Nat.ne_of_lt hij)

theorem smm2NormalBoxOffsets_nodup :
    (smm2NormalBoxOffsets.map fun e => (e.1, e.2.1)).Nodup := by
  let proj : ℕ × ℕ × Smm2NormalTileKind → ℕ × ℕ := fun e => (e.1, e.2.1)
  have hdisj : ∀ (l₁ l₂ : List (ℕ × ℕ × Smm2NormalTileKind)),
      (l₁.map proj).Nodup → (l₂.map proj).Nodup →
      (∀ e₁ ∈ l₁, ∀ e₂ ∈ l₂, proj e₁ ≠ proj e₂) →
      ((l₁ ++ l₂).map proj).Nodup := fun l₁ l₂ hn₁ hn₂ hd => by
    rw [List.map_append, List.nodup_append]
    exact ⟨hn₁, hn₂, fun p hp₁ q hp₂ hpq => by
      rcases List.mem_map.1 hp₁ with ⟨e₁, he₁, rfl⟩
      rcases List.mem_map.1 hp₂ with ⟨e₂, he₂, rfl⟩
      exact hd e₁ he₁ e₂ he₂ hpq⟩
  have hinc : (smm2NormalIncOffsets.map proj).Nodup := by
    dsimp [smm2NormalIncOffsets]
    refine hdisj _ _ (hdisj _ _ (hdisj _ _ ?_ (by decide) ?_) ?_ ?_) ?_ ?_
    · rw [List.map_map]
      exact nodup_range_map2 23 _ fun a _ b _ h => by
        dsimp [proj] at h; have := (Prod.mk.inj h).1; omega
    · simp only [List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ ⟨k, hk, rfl⟩ e₂ he₂ h
      rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp [proj] at h; have := Prod.mk.inj h; omega)
    · rw [List.map_map]
      exact nodup_range_map2 31 _ fun a _ b _ h => by
        dsimp [proj] at h; have := (Prod.mk.inj h).2; omega
    · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro e₁ (⟨k, hk, rfl⟩ | hlit) _ ⟨j, hj, rfl⟩ h
      · dsimp [proj] at h; have := Prod.mk.inj h; omega
      · rcases hlit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp [proj] at h; have := Prod.mk.inj h; omega)
    · rw [List.map_map]
      exact nodup_range_map2 29 _ fun a _ b _ h => by
        dsimp [proj] at h; have := (Prod.mk.inj h).1; omega
    · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro e₁ ((⟨k, hk, rfl⟩ | hlit) | ⟨k, hk, rfl⟩) _ ⟨j, hj, rfl⟩ h
      · dsimp [proj] at h; have := Prod.mk.inj h; omega
      · rcases hlit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp [proj] at h; have := Prod.mk.inj h; omega)
      · dsimp [proj] at h; have := Prod.mk.inj h; omega
  have hdec : (smm2NormalDecOffsets.map proj).Nodup := by
    dsimp [smm2NormalDecOffsets]
    refine hdisj _ _ (hdisj _ _ (hdisj _ _ (hdisj _ _ (hdisj _ _
      ?_ ?_ ?_) (by decide) ?_) ?_ ?_) (by decide) ?_) ?_ ?_
    · rw [List.map_map]
      exact nodup_range_map2 36 _ fun a _ b _ h => by
        dsimp [proj] at h; have := (Prod.mk.inj h).1; omega
    · rw [List.map_map]
      exact nodup_range_map2 14 _ fun a _ b _ h => by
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
      exact nodup_range_map2 17 _ fun a _ b _ h => by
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
      exact nodup_range_map2 29 _ fun a _ b _ h => by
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
  have hpz : (smm2NormalPzOffsets.map proj).Nodup := by
    dsimp [smm2NormalPzOffsets]
    refine hdisj _ _ (hdisj _ _ ?_ (by decide) ?_) ?_ ?_
    · rw [List.map_map]
      exact nodup_range_map2 38 _ fun a _ b _ h => by
        dsimp [proj] at h; have := (Prod.mk.inj h).2; omega
    · simp only [List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ ⟨k, hk, rfl⟩ e₂ he₂ h
      rcases he₂ with rfl | rfl | rfl <;> (dsimp [proj] at h; have := Prod.mk.inj h; omega)
    · rw [List.map_map]
      exact nodup_range_map2 38 _ fun a _ b _ h => by
        dsimp [proj] at h; have := (Prod.mk.inj h).2; omega
    · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro e₁ (⟨k, hk, rfl⟩ | h1) _ ⟨j, hj, rfl⟩ h
      · dsimp [proj] at h; have := Prod.mk.inj h; omega
      · rcases h1 with rfl | rfl | rfl <;> (dsimp [proj] at h; have := Prod.mk.inj h; omega)
  dsimp [smm2NormalBoxOffsets]
  refine hdisj _ _ (hdisj _ _ hinc hdec fun e₁ h₁ e₂ h₂ hp => ?_) hpz fun e₁ h₁ e₂ h₂ hp => ?_
  · have m₁ := smm2NormalIncOffsets_mem h₁; have m₂ := smm2NormalDecOffsets_mem h₂
    dsimp [proj] at hp; have := (Prod.mk.inj hp).1; omega
  · simp only [List.mem_append] at h₁
    have m₂ := smm2NormalPzOffsets_mem h₂
    rcases h₁ with h₁ | h₁
    · have m₁ := smm2NormalIncOffsets_mem h₁; dsimp [proj] at hp
      have := (Prod.mk.inj hp).1; omega
    · have m₁ := smm2NormalDecOffsets_mem h₁; dsimp [proj] at hp
      have := (Prod.mk.inj hp).1; omega

/-- Realized `Smm2NormalTile` list for box `b`. -/
@[expose] def smm2NormalBoxTiles (b : PlanarBox) : List Smm2NormalTile :=
  let o := smmBoxOrigin b
  smm2NormalBoxOffsets.map fun e => ⟨o.1 + e.1, o.2 + e.2.1, e.2.2⟩

/-- Full carved `.air` tile list along planar wire `w`. -/
@[expose] def smm2NormalWireTiles (w : List (ℕ × ℕ)) : List Smm2NormalTile :=
  match w.head? with
  | some hd => (smmPtCoord hd :: smmWirePath w).map fun p => ⟨p.1, p.2, .air⟩
  | none => []

/-- Port and terminal `.air` tiles for planar layout `L`. -/
@[expose] def smm2NormalTerminalTiles (L : PlanarLayout) : List Smm2NormalTile :=
  let st := smmPtCoord L.startPt
  let gl := smmPtCoord L.goalPt
  [⟨st.1, st.2, .air⟩, ⟨gl.1, gl.2, .air⟩] ++
    L.boxes.flatMap fun b =>
      [b.portPt .incIn, b.portPt .incOut, b.portPt .decNZIn,
       b.portPt .decNZOut, b.portPt .pzIn, b.portPt .pzOut].map fun q =>
        let p := smmPtCoord q
        ⟨p.1, p.2, .air⟩

/-- Compile any `Inc-DecNZ-PZ` reachability problem into an SMM2 normal-style level. -/
@[expose] def compileToSmm2Normal (style : SmmNormalStyle)
    (prob : ReachProblem ℕ IncDecNZPZLoc) : Smm2NormalLevel :=
  let L := compileToPlanar prob
  let start := smmPtCoord L.startPt
  let goal := smmPtCoord L.goalPt
  let tiles := smm2NormalTerminalTiles L ++ L.wires.flatMap smm2NormalWireTiles ++
    L.boxes.flatMap smm2NormalBoxTiles
  let width := tiles.foldl (fun m t => max m t.x) (max start.1 goal.1) + 10
  let height := tiles.foldl (fun m t => max m t.y) (max start.2 goal.2) + 10
  let incChambers := L.boxes.map fun b =>
    let o := smmBoxOrigin b
    ⟨o.1 + 25, o.2 + 36, o.1 + 32, o.2 + 40⟩
  let decChambers := L.boxes.map fun b =>
    let o := smmBoxOrigin b
    ⟨o.1 + 44, o.2 + 48, o.1 + 32, o.2 + 40, o.1 + 48, o.2 + 33⟩
  let initGoombas := L.boxes.flatMap fun b => List.replicate b.init (smm2NormalCtrPos b)
  { style := style
    width := width
    height := height
    tiles := tiles
    incChambers := incChambers
    decChambers := decChambers
    start := start
    goal := goal
    initGoombas := initGoombas }

/-- Unfolding equation for `smm2NormalCtrPos`. -/
theorem smm2NormalCtrPos_eq (b : PlanarBox) :
    smm2NormalCtrPos b = (smmScale * b.x + 8 + 32, smmScale * b.y + 8 + 40) := rfl

/-- Unfolding equation for `smm2NormalIncOffsets`. -/
theorem smm2NormalIncOffsets_eq :
    smm2NormalIncOffsets =
      ((List.range 23).map fun k => (k + 1, 32, Smm2NormalTileKind.air)) ++
      [(24, 32, .oneWay .right), (25, 32, .onOffSwitch), (26, 32, .oneWay .right),
       (27, 32, .donutBlock), (28, 32, .onOffBlock false), (29, 32, .air),
       (30, 32, .air), (30, 33, .oneWay .down)] ++
      ((List.range 31).map fun k => (30, k + 34, .air)) ++
      ((List.range 29).map fun k => (k + 1, 64, .air)) := rfl

/-- Unfolding equation for `smm2NormalPzOffsets`. -/
theorem smm2NormalPzOffsets_eq :
    smm2NormalPzOffsets =
      ((List.range 38).map fun k => (32, k + 42, Smm2NormalTileKind.air)) ++
      [(32, 41, .trackPlatform), (32, 40, .air), (32, 39, .oneWay .up)] ++
      ((List.range 38).map fun k => (32, k + 1, .air)) := rfl

/-- Unfolding equation for `smm2NormalDecOffsets`. -/
theorem smm2NormalDecOffsets_eq :
    smm2NormalDecOffsets =
      ((List.range 36).map fun k => (k + 44, 64, Smm2NormalTileKind.air)) ++
      ((List.range 14).map fun k => (44, k + 50, .air)) ++
      [(44, 49, .oneWay .up), (44, 48, .pSwitchTrigger), (44, 47, .pBlock false),
       (45, 48, .oneWay .right)] ++
      ((List.range 17).map fun k => (46, k + 32, .air)) ++
      [(47, 32, .air), (48, 32, .air), (48, 33, .air), (48, 34, .spike),
       (49, 32, .air), (50, 32, .oneWay .right)] ++
      ((List.range 29).map fun k => (k + 51, 32, .air)) := rfl

/-- Unfolding equation for `smm2NormalBoxOffsets`. -/
theorem smm2NormalBoxOffsets_eq :
    smm2NormalBoxOffsets =
      smm2NormalIncOffsets ++ smm2NormalDecOffsets ++ smm2NormalPzOffsets := rfl

/-- Unfolding equation for `smm2NormalBoxTiles`. -/
theorem smm2NormalBoxTiles_eq (b : PlanarBox) :
    smm2NormalBoxTiles b =
      let o := smmBoxOrigin b
      smm2NormalBoxOffsets.map fun e => ⟨o.1 + e.1, o.2 + e.2.1, e.2.2⟩ := rfl

/-- Unfolding equation for `smm2NormalWireTiles`. -/
theorem smm2NormalWireTiles_eq (w : List (ℕ × ℕ)) :
    smm2NormalWireTiles w =
      match w.head? with
      | some hd => (smmPtCoord hd :: smmWirePath w).map fun p => ⟨p.1, p.2, .air⟩
      | none => [] := rfl

/-- Unfolding equation for `smm2NormalTerminalTiles`. -/
theorem smm2NormalTerminalTiles_eq (L : PlanarLayout) :
    smm2NormalTerminalTiles L =
      let st := smmPtCoord L.startPt
      let gl := smmPtCoord L.goalPt
      [⟨st.1, st.2, Smm2NormalTileKind.air⟩, ⟨gl.1, gl.2, .air⟩] ++
        L.boxes.flatMap fun b =>
          [b.portPt .incIn, b.portPt .incOut, b.portPt .decNZIn,
           b.portPt .decNZOut, b.portPt .pzIn, b.portPt .pzOut].map fun q =>
            let p := smmPtCoord q
            ⟨p.1, p.2, .air⟩ := rfl

/-- Unfolding equation for `compileToSmm2Normal`. -/
theorem compileToSmm2Normal_eq (style : SmmNormalStyle)
    (prob : ReachProblem ℕ IncDecNZPZLoc) :
    compileToSmm2Normal style prob =
      let L := compileToPlanar prob
      let start := smmPtCoord L.startPt
      let goal := smmPtCoord L.goalPt
      let tiles := smm2NormalTerminalTiles L ++ L.wires.flatMap smm2NormalWireTiles ++
        L.boxes.flatMap smm2NormalBoxTiles
      let width := tiles.foldl (fun m t => max m t.x) (max start.1 goal.1) + 10
      let height := tiles.foldl (fun m t => max m t.y) (max start.2 goal.2) + 10
      let incChambers := L.boxes.map fun b =>
        let o := smmBoxOrigin b
        ⟨o.1 + 25, o.2 + 36, o.1 + 32, o.2 + 40⟩
      let decChambers := L.boxes.map fun b =>
        let o := smmBoxOrigin b
        ⟨o.1 + 44, o.2 + 48, o.1 + 32, o.2 + 40, o.1 + 48, o.2 + 33⟩
      let initGoombas := L.boxes.flatMap fun b => List.replicate b.init (smm2NormalCtrPos b)
      { style := style
        width := width
        height := height
        tiles := tiles
        incChambers := incChambers
        decChambers := decChambers
        start := start
        goal := goal
        initGoombas := initGoombas } := rfl

private theorem primrec_smm2NormalAirTile :
    Primrec fun p : ℕ × ℕ => (⟨p.1, p.2, Smm2NormalTileKind.air⟩ : Smm2NormalTile) :=
  (Primrec.of_equiv_symm (e := smm2NormalTileEquiv)).comp
    (Primrec.pair Primrec.fst
      (Primrec.pair Primrec.snd (Primrec.const Smm2NormalTileKind.air)))

private theorem primrec_smm2NormalWireTiles : Primrec smm2NormalWireTiles := by
  have hpts : Primrec fun z : List (ℕ × ℕ) × (ℕ × ℕ) =>
      smmPtCoord z.2 :: smmWirePath z.1 :=
    Primrec.list_cons.comp (primrec_smmPtCoord.comp Primrec.snd)
      (primrec_smmWirePath.comp Primrec.fst)
  have hsome : Primrec₂ fun (w : List (ℕ × ℕ)) (hd : ℕ × ℕ) =>
      (smmPtCoord hd :: smmWirePath w).map fun p => (⟨p.1, p.2, .air⟩ : Smm2NormalTile) :=
    (Primrec.list_map hpts (primrec_smm2NormalAirTile.comp Primrec.snd).to₂).to₂
  exact (Primrec.option_casesOn Primrec.list_head?
    (Primrec.const ([] : List Smm2NormalTile)) hsome).of_eq fun w => by
      cases h : w.head? <;> simp [smm2NormalWireTiles, h]

private theorem primrec_smm2NormalBoxTiles : Primrec smm2NormalBoxTiles :=
  (Primrec.list_map (Primrec.const smm2NormalBoxOffsets)
    ((Primrec.of_equiv_symm (e := smm2NormalTileEquiv)).comp
      (Primrec.pair
        (Primrec.nat_add.comp (Primrec.fst.comp (primrec_smmBoxOrigin.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd))
        (Primrec.pair
          (Primrec.nat_add.comp (Primrec.snd.comp (primrec_smmBoxOrigin.comp Primrec.fst))
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).to₂).of_eq fun _ => rfl

private theorem primrec_planarBox_ports2 :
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

private theorem primrec_smm2NormalTerminalTiles : Primrec smm2NormalTerminalTiles := by
  have hboxes : Primrec PlanarLayout.boxes :=
    Primrec.fst.comp (Primrec.of_equiv (e := planarLayoutEquiv))
  have hstartPt : Primrec PlanarLayout.startPt :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.of_equiv (e := planarLayoutEquiv))))
  have hgoalPt : Primrec PlanarLayout.goalPt :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.of_equiv (e := planarLayoutEquiv))))
  have hst := primrec_smm2NormalAirTile.comp (primrec_smmPtCoord.comp hstartPt)
  have hgl := primrec_smm2NormalAirTile.comp (primrec_smmPtCoord.comp hgoalPt)
  have hpair := Primrec.list_cons.comp hst (Primrec.list_cons.comp hgl (Primrec.const []))
  have hboxFlat := Primrec.list_flatMap hboxes
    (Primrec.list_map (primrec_planarBox_ports2.comp Primrec.snd)
      (primrec_smm2NormalAirTile.comp (primrec_smmPtCoord.comp Primrec.snd)).to₂).to₂
  exact (Primrec.list_append.comp hpair hboxFlat).of_eq fun _ => rfl

theorem primrec_compileToSmm2Normal (style : SmmNormalStyle) :
    Primrec (compileToSmm2Normal style) := by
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
      smm2NormalTerminalTiles (compileToPlanar p) ++
      (compileToPlanar p).wires.flatMap smm2NormalWireTiles ++
      (compileToPlanar p).boxes.flatMap smm2NormalBoxTiles :=
    Primrec.list_append.comp
      (Primrec.list_append.comp (primrec_smm2NormalTerminalTiles.comp hL)
        (Primrec.list_flatMap (hwires.comp hL)
          (primrec_smm2NormalWireTiles.comp Primrec.snd).to₂))
      (Primrec.list_flatMap (hboxes.comp hL) (primrec_smm2NormalBoxTiles.comp Primrec.snd).to₂)
  have hstart : Primrec fun p => smmPtCoord (compileToPlanar p).startPt :=
    primrec_smmPtCoord.comp (hstartPt.comp hL)
  have hgoal : Primrec fun p => smmPtCoord (compileToPlanar p).goalPt :=
    primrec_smmPtCoord.comp (hgoalPt.comp hL)
  have htx : Primrec Smm2NormalTile.x :=
    Primrec.fst.comp (Primrec.of_equiv (e := smm2NormalTileEquiv))
  have hty : Primrec Smm2NormalTile.y :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := smm2NormalTileEquiv)))
  have hwidth : Primrec fun p => (compileToSmm2Normal style p).width :=
    Primrec.nat_add.comp
      (Primrec.list_foldl htiles
        (Primrec.nat_max.comp (Primrec.fst.comp hstart) (Primrec.fst.comp hgoal))
        (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
          (htx.comp (Primrec.snd.comp Primrec.snd))).to₂)
      (Primrec.const 10)
  have hheight : Primrec fun p => (compileToSmm2Normal style p).height :=
    Primrec.nat_add.comp
      (Primrec.list_foldl htiles
        (Primrec.nat_max.comp (Primrec.snd.comp hstart) (Primrec.snd.comp hgoal))
        (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
          (hty.comp (Primrec.snd.comp Primrec.snd))).to₂)
      (Primrec.const 10)
  have hincC : Primrec fun p => (compileToSmm2Normal style p).incChambers :=
    Primrec.list_map (hboxes.comp hL)
      ((Primrec.of_equiv_symm (e := smm2NormalIncChamberEquiv)).comp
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
  have hdecC : Primrec fun p => (compileToSmm2Normal style p).decChambers :=
    Primrec.list_map (hboxes.comp hL)
      ((Primrec.of_equiv_symm (e := smm2NormalDecChamberEquiv)).comp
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
  have hig : Primrec fun p => (compileToSmm2Normal style p).initGoombas := by
    refine Primrec.list_flatMap (hboxes.comp hL) ?_
    have hctr : Primrec fun b : PlanarBox => smm2NormalCtrPos b :=
      (Primrec.pair
        (Primrec.nat_add.comp (Primrec.fst.comp primrec_smmBoxOrigin) (Primrec.const 32))
        (Primrec.nat_add.comp (Primrec.snd.comp primrec_smmBoxOrigin)
          (Primrec.const 40))).of_eq fun _ => rfl
    exact (Primrec.list_map (Primrec.list_range.comp (hbinit.comp Primrec.snd))
      (hctr.comp (Primrec.snd.comp Primrec.fst)).to₂).to₂.of_eq fun _ _ => by
        simp [List.map_const']
  exact ((Primrec.of_equiv_symm (e := smm2NormalLevelEquiv)).comp
    (Primrec.pair (Primrec.pair (Primrec.const style) (Primrec.pair hwidth hheight))
      (Primrec.pair (Primrec.pair htiles (Primrec.pair hincC hdecC))
        (Primrec.pair hstart (Primrec.pair hgoal hig))))).of_eq fun _ => rfl

end Smm2NormalCompiler

section Smm2NormalTileLookup

/-- Helper fold lookup on an arbitrary tile list. -/
@[expose] def smm2NormalListTileLookup (l : List Smm2NormalTile) (p : ℕ × ℕ)
    (init : Option Smm2NormalTileKind) : Option Smm2NormalTileKind :=
  l.foldl
    (fun acc t => if acc.isNone && t.x == p.1 && t.y == p.2 then some t.kind else acc) init

theorem smm2NormalListTileLookup_some (l : List Smm2NormalTile) (p : ℕ × ℕ)
    (k : Smm2NormalTileKind) :
    smm2NormalListTileLookup l p (some k) = some k := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simpa [smm2NormalListTileLookup, List.foldl_cons] using ih

theorem smm2NormalListTileLookup_append (l₁ l₂ : List Smm2NormalTile) (p : ℕ × ℕ)
    (init : Option Smm2NormalTileKind) :
    smm2NormalListTileLookup (l₁ ++ l₂) p init =
      smm2NormalListTileLookup l₂ p (smm2NormalListTileLookup l₁ p init) := by
  simp [smm2NormalListTileLookup, List.foldl_append]

theorem smm2NormalListTileLookup_none_of_forall (l : List Smm2NormalTile) (p : ℕ × ℕ)
    (h : ∀ t ∈ l, (t.x, t.y) ≠ p) :
    smm2NormalListTileLookup l p none = none := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    simp only [smm2NormalListTileLookup, List.foldl_cons, Option.isNone_none, Bool.true_and]
    have ht : (t.x == p.1 && t.y == p.2) = false := by
      cases hx : t.x == p.1 <;> cases hy : t.y == p.2 <;> try rfl
      exfalso; apply h t (by simp); ext <;> simp_all
    rw [ht]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ih fun t' ht' => h t' (by simp [ht'])

theorem smm2NormalListTileLookup_eq_air_of_mem (l : List Smm2NormalTile) (p : ℕ × ℕ)
    (hair : ∀ t ∈ l, t.kind = .air) (hmem : ∃ t ∈ l, t.x = p.1 ∧ t.y = p.2) :
    smm2NormalListTileLookup l p none = some .air := by
  induction l with
  | nil => rcases hmem with ⟨_, hm, _⟩; cases hm
  | cons t ts ih =>
    simp only [smm2NormalListTileLookup, List.foldl_cons, Option.isNone_none, Bool.true_and]
    by_cases hhit : t.x = p.1 ∧ t.y = p.2
    · have hcond : (t.x == p.1 && t.y == p.2) = true := by simp [hhit.1, hhit.2]
      rw [hcond]; simp only [↓reduceIte, hair t (by simp)]
      exact smm2NormalListTileLookup_some ts p .air
    · have hcond : (t.x == p.1 && t.y == p.2) = false := by
        cases hx : t.x == p.1 <;> cases hy : t.y == p.2 <;> try rfl
        exfalso; exact hhit ⟨by simpa using hx, by simpa using hy⟩
      rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hmem with ⟨t', ht', ht'eq⟩
      simp only [List.mem_cons] at ht'
      rcases ht' with rfl | ht'
      · exact absurd ht'eq hhit
      · exact ih (fun x hx => hair x (by simp [hx])) ⟨t', ht', ht'eq⟩

theorem smm2NormalListTileLookup_eq_of_nodup (l : List Smm2NormalTile) (p : ℕ × ℕ)
    (hnod : (l.map fun t => (t.x, t.y)).Nodup)
    {t₀ : Smm2NormalTile} (ht₀ : t₀ ∈ l) (hxy : (t₀.x, t₀.y) = p) :
    smm2NormalListTileLookup l p none = some t₀.kind := by
  induction l with
  | nil => cases ht₀
  | cons t ts ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnod
    simp only [List.mem_cons] at ht₀
    simp only [smm2NormalListTileLookup, List.foldl_cons, Option.isNone_none, Bool.true_and]
    rcases ht₀ with rfl | ht₀
    · have hcond : (t₀.x == p.1 && t₀.y == p.2) = true := by simp [← hxy]
      rw [hcond]; simp only [↓reduceIte]
      exact smm2NormalListTileLookup_some ts p t₀.kind
    · have hne : (t.x, t.y) ≠ p := by
        intro heq; apply hnod.1
        exact ⟨t₀, ht₀, hxy.trans heq.symm⟩
      have hcond : (t.x == p.1 && t.y == p.2) = false := by
        cases hx : t.x == p.1 <;> cases hy : t.y == p.2 <;> try rfl
        exfalso; apply hne; ext <;> simp_all
      rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hnod.2 ht₀

theorem smm2NormalListTileLookup_some_mem (l : List Smm2NormalTile) (p : ℕ × ℕ)
    (k : Smm2NormalTileKind) :
    ∀ init : Option Smm2NormalTileKind,
      smm2NormalListTileLookup l p init = some k →
      init = some k ∨ ∃ t ∈ l, t.x = p.1 ∧ t.y = p.2 ∧ t.kind = k := by
  induction l with
  | nil => intro init h; exact Or.inl h
  | cons t ts ih =>
    intro init h
    rw [smm2NormalListTileLookup, List.foldl_cons] at h
    by_cases hcond : init.isNone = true ∧ t.x = p.1 ∧ t.y = p.2
    · have hc : (init.isNone && t.x == p.1 && t.y == p.2) = true := by
        simp [hcond.1, hcond.2.1, hcond.2.2]
      rw [hc] at h; simp only [↓reduceIte] at h
      have h2 := smm2NormalListTileLookup_some ts p t.kind
      dsimp [smm2NormalListTileLookup] at h2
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

theorem smm2NormalBoxTiles_inOpen {b : PlanarBox} {t : Smm2NormalTile}
    (ht : t ∈ smm2NormalBoxTiles b) :
    inBoxOpenInterior b (t.x, t.y) = true := by
  dsimp [smm2NormalBoxTiles] at ht
  rw [List.mem_map] at ht
  rcases ht with ⟨e, he, rfl⟩
  have hbd := List.all_eq_true.1 smm2NormalBoxOffsets_bounds e he
  rw [decide_eq_true_eq] at hbd
  rw [inBoxOpenInterior_eq, decide_eq_true_eq]
  simp only [smmBoxOrigin_eq, smmScale_eq]
  omega

theorem smm2NormalBoxTiles_nodup (b : PlanarBox) :
    ((smm2NormalBoxTiles b).map fun t => (t.x, t.y)).Nodup := by
  dsimp [smm2NormalBoxTiles]
  rw [List.map_map]
  rw [show ((fun t : Smm2NormalTile => (t.x, t.y)) ∘
      fun e : ℕ × ℕ × Smm2NormalTileKind =>
        ({ x := (smmBoxOrigin b).1 + e.1,
           y := (smmBoxOrigin b).2 + e.2.1, kind := e.2.2 } : Smm2NormalTile)) =
      (fun p : ℕ × ℕ => ((smmBoxOrigin b).1 + p.1, (smmBoxOrigin b).2 + p.2)) ∘
        (fun x : ℕ × ℕ × Smm2NormalTileKind => (x.1, x.2.1)) from rfl, ← List.map_map]
  refine List.Nodup.map ?_ smm2NormalBoxOffsets_nodup
  intro p q hpq
  have h1 := (Prod.mk.inj hpq).1
  have h2 := (Prod.mk.inj hpq).2
  ext <;> omega

private theorem smm2_allBoxPairs_nodup :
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

private theorem smm2_box_disjoint {prob : ReachProblem ℕ IncDecNZPZLoc} {b₁ b₂ : PlanarBox}
    (hb₁ : b₁ ∈ (compileToPlanar prob).boxes) (hb₂ : b₂ ∈ (compileToPlanar prob).boxes)
    (hne : b₁ ≠ b₂) : b₁.disjoint b₂ = true := by
  have hv := compileToPlanar_isValid prob
  simp only [PlanarLayout.isValid_eq] at hv; simp only [Bool.and_eq_true] at hv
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
  exact hall _ hv.1.1.1.1 b₁ hb₁ b₂ hb₂ hne

private theorem wireHead_onWire2 {boxes : List PlanarBox} {w : List (ℕ × ℕ)} {hd : ℕ × ℕ}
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

private theorem terminalTile_no_boxOpen2 {prob : ReachProblem ℕ IncDecNZPZLoc}
    {t : Smm2NormalTile} (ht : t ∈ smm2NormalTerminalTiles (compileToPlanar prob))
    {b : PlanarBox} (hb : b ∈ (compileToPlanar prob).boxes) :
    inBoxOpenInterior b (t.x, t.y) = false := by
  let L := compileToPlanar prob
  rw [inBoxOpenInterior_eq_false]
  intro hopen
  have hv := compileToPlanar_isValid prob
  simp only [PlanarLayout.isValid_eq] at hv; simp only [Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true'] at hv
  dsimp [smm2NormalTerminalTiles] at ht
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
    · have hd := smm2_box_disjoint hb hb' heq
      rw [PlanarBox.disjoint_eq, decide_eq_true_eq] at hd
      simp only [smmPtCoord_eq, smmScale_eq] at hopen
      rcases hqb with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [PlanarBox.portPt_eq] at hopen <;> omega

theorem smm2NormalTileAt_box {style : SmmNormalStyle} {prob : ReachProblem ℕ IncDecNZPZLoc}
    {b : PlanarBox} (hb : b ∈ (compileToPlanar prob).boxes)
    {e : ℕ × ℕ × Smm2NormalTileKind} (he : e ∈ smm2NormalBoxOffsets) :
    smm2NormalTileAt (compileToSmm2Normal style prob)
      ((smmBoxOrigin b).1 + e.1, (smmBoxOrigin b).2 + e.2.1) = e.2.2 := by
  let L := compileToPlanar prob
  let p := ((smmBoxOrigin b).1 + e.1, (smmBoxOrigin b).2 + e.2.1)
  have ht_in : (⟨p.1, p.2, e.2.2⟩ : Smm2NormalTile) ∈ smm2NormalBoxTiles b := by
    dsimp [smm2NormalBoxTiles]; exact List.mem_map.2 ⟨e, he, rfl⟩
  have hopen : inBoxOpenInterior b p = true := smm2NormalBoxTiles_inOpen ht_in
  simp only [smm2NormalTileAt_eq, compileToSmm2Normal]
  change (smm2NormalListTileLookup
    (smm2NormalTerminalTiles L ++ L.wires.flatMap smm2NormalWireTiles ++
      L.boxes.flatMap smm2NormalBoxTiles) p none).getD .ground = e.2.2
  rw [smm2NormalListTileLookup_append, smm2NormalListTileLookup_append]
  have hterm : smm2NormalListTileLookup (smm2NormalTerminalTiles L) p none = none := by
    refine smm2NormalListTileLookup_none_of_forall _ p fun t ht heq => ?_
    have hno := terminalTile_no_boxOpen2 ht hb
    rw [heq, hopen] at hno; cases hno
  have hwire : smm2NormalListTileLookup (L.wires.flatMap smm2NormalWireTiles) p none = none := by
    refine smm2NormalListTileLookup_none_of_forall _ p fun t ht heq => ?_
    rw [List.mem_flatMap] at ht
    rcases ht with ⟨w, hw, htw⟩
    dsimp [smm2NormalWireTiles] at htw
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
        · exact wireHead_onWire2 hvw hhd
        · exact hspec.2.1 q hq
      have hno := validWire_no_boxOpenInterior hw hon b hb
      have hqp : q = p := heq
      rw [hqp, hopen] at hno; cases hno
  rw [hterm, hwire]
  have hboxes_lookup : ∀ bs : List PlanarBox,
      (∀ b' ∈ bs, b' ≠ b → inBoxClosed b' p = false) →
      b ∈ bs → bs.Nodup →
      smm2NormalListTileLookup (bs.flatMap smm2NormalBoxTiles) p none = some e.2.2 := by
    intro bs hdis hmem hnod
    induction bs with
    | nil => cases hmem
    | cons b' bs' ih =>
      simp only [List.flatMap_cons, smm2NormalListTileLookup_append]
      simp only [List.mem_cons] at hmem
      simp only [List.nodup_cons] at hnod
      by_cases heq : b' = b
      · subst heq
        rw [smm2NormalListTileLookup_eq_of_nodup (smm2NormalBoxTiles b') p
          (smm2NormalBoxTiles_nodup b') ht_in rfl, smm2NormalListTileLookup_some]
      · have hnone : smm2NormalListTileLookup (smm2NormalBoxTiles b') p none = none := by
          refine smm2NormalListTileLookup_none_of_forall _ p fun t ht htp => ?_
          have hc := inBoxOpenInterior_implies_closed (htp ▸ smm2NormalBoxTiles_inOpen ht)
          have hfa := hdis b' (by simp) heq
          rw [hc] at hfa; cases hfa
        rw [hnone]
        exact ih (fun x hx hxb => hdis x (by simp [hx]) hxb)
          (hmem.resolve_left (Ne.symm heq)) hnod.2
  have hno_dup : L.boxes.Nodup := by
    have hv := compileToPlanar_isValid prob
    simp only [PlanarLayout.isValid_eq] at hv; simp only [Bool.and_eq_true] at hv
    exact smm2_allBoxPairs_nodup _ hv.1.1.1.1
  have hdis_p : ∀ b' ∈ L.boxes, b' ≠ b → inBoxClosed b' p = false := by
    intro b' hb' hne
    cases hc : inBoxClosed b' p
    · rfl
    · exfalso; exact inBoxClosed_disjoint hb' hb hne hc (inBoxOpenInterior_implies_closed hopen)
  rw [hboxes_lookup L.boxes hdis_p hb hno_dup]
  rfl

theorem smm2NormalTileAt_air_terminal {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {t : Smm2NormalTile}
    (ht : t ∈ smm2NormalTerminalTiles (compileToPlanar prob)) :
    smm2NormalTileAt (compileToSmm2Normal style prob) (t.x, t.y) = .air := by
  let L := compileToPlanar prob
  simp only [smm2NormalTileAt_eq, compileToSmm2Normal]
  change (smm2NormalListTileLookup
    (smm2NormalTerminalTiles L ++ L.wires.flatMap smm2NormalWireTiles ++
      L.boxes.flatMap smm2NormalBoxTiles) (t.x, t.y) none).getD .ground = .air
  rw [smm2NormalListTileLookup_append, smm2NormalListTileLookup_append]
  have hair : ∀ t' ∈ smm2NormalTerminalTiles L, t'.kind = .air := by
    intro t' ht'
    dsimp [smm2NormalTerminalTiles] at ht'
    simp only [List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_map] at ht'
    rcases ht' with rfl | rfl | ⟨_, _, _, _, h⟩
    · rfl
    · rfl
    · rw [← h]
  rw [smm2NormalListTileLookup_eq_air_of_mem _ _ hair ⟨t, ht, rfl, rfl⟩,
    smm2NormalListTileLookup_some, smm2NormalListTileLookup_some]
  rfl

theorem smm2NormalTileAt_air_wirePt {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {w : List (ℕ × ℕ)}
    (hw : w ∈ (compileToPlanar prob).wires) {pt : ℕ × ℕ}
    (hpt : (⟨pt.1, pt.2, .air⟩ : Smm2NormalTile) ∈ smm2NormalWireTiles w) :
    smm2NormalTileAt (compileToSmm2Normal style prob) pt = .air := by
  let L := compileToPlanar prob
  simp only [smm2NormalTileAt_eq, compileToSmm2Normal]
  change (smm2NormalListTileLookup
    (smm2NormalTerminalTiles L ++ L.wires.flatMap smm2NormalWireTiles ++
      L.boxes.flatMap smm2NormalBoxTiles) pt none).getD .ground = .air
  rw [smm2NormalListTileLookup_append, smm2NormalListTileLookup_append]
  cases h1 : smm2NormalListTileLookup (smm2NormalTerminalTiles L) pt none with
  | some k =>
    have hair : ∀ t' ∈ smm2NormalTerminalTiles L, t'.kind = .air := by
      intro t' ht'
      dsimp [smm2NormalTerminalTiles] at ht'
      simp only [List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_map] at ht'
      rcases ht' with rfl | rfl | ⟨_, _, _, _, h⟩
      · rfl
      · rfl
      · rw [← h]
    rcases smm2NormalListTileLookup_some_mem (smm2NormalTerminalTiles L) pt k none h1 with
      hnone | ⟨t', ht', _, _, htk⟩
    · cases hnone
    · rw [← htk, hair t' ht']
      simp [smm2NormalListTileLookup_some]
  | none =>
    have hairW : ∀ t' ∈ L.wires.flatMap smm2NormalWireTiles, t'.kind = .air := by
      intro t' ht'
      rw [List.mem_flatMap] at ht'
      rcases ht' with ⟨w', _, htw'⟩
      dsimp [smm2NormalWireTiles] at htw'
      cases hhd : w'.head? with
      | none => rw [hhd] at htw'; cases htw'
      | some hd => rw [hhd, List.mem_map] at htw'; rcases htw' with ⟨_, _, rfl⟩; rfl
    have hmemW : ∃ t' ∈ L.wires.flatMap smm2NormalWireTiles, t'.x = pt.1 ∧ t'.y = pt.2 :=
      ⟨⟨pt.1, pt.2, .air⟩, List.mem_flatMap.2 ⟨w, hw, hpt⟩, rfl, rfl⟩
    rw [smm2NormalListTileLookup_eq_air_of_mem _ pt hairW hmemW, smm2NormalListTileLookup_some]
    rfl

theorem smm2NormalTileAt_not_ground_cases {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {pt : ℕ × ℕ}
    (hng : smm2NormalTileAt (compileToSmm2Normal style prob) pt ≠ .ground) :
    (∃ b ∈ (compileToPlanar prob).boxes, ∃ e ∈ smm2NormalBoxOffsets,
      pt = ((smmBoxOrigin b).1 + e.1, (smmBoxOrigin b).2 + e.2.1)) ∨
    (pt = smmPtCoord (compileToPlanar prob).startPt ∨
      pt = smmPtCoord (compileToPlanar prob).goalPt ∨
      (∃ b ∈ (compileToPlanar prob).boxes, ∃ loc, pt = smmPtCoord (b.portPt loc)) ∨
      (∃ w ∈ (compileToPlanar prob).wires, onWireBool w pt = true)) := by
  let L := compileToPlanar prob
  simp only [smm2NormalTileAt_eq, compileToSmm2Normal] at hng
  change (smm2NormalListTileLookup
    (smm2NormalTerminalTiles L ++ L.wires.flatMap smm2NormalWireTiles ++
      L.boxes.flatMap smm2NormalBoxTiles) pt none).getD .ground ≠ .ground at hng
  cases hlu : smm2NormalListTileLookup
      (smm2NormalTerminalTiles L ++ L.wires.flatMap smm2NormalWireTiles ++
        L.boxes.flatMap smm2NormalBoxTiles) pt none with
  | none => rw [hlu] at hng; exact absurd rfl hng
  | some k =>
    rcases smm2NormalListTileLookup_some_mem _ pt k none hlu with hnone | ⟨t, ht, htx, hty, _⟩
    · cases hnone
    simp only [List.mem_append, List.mem_flatMap] at ht
    rcases ht with (ht_term | ⟨w, hw, htw⟩) | ⟨b, hb, htb⟩
    · right
      dsimp [smm2NormalTerminalTiles] at ht_term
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
      dsimp [smm2NormalWireTiles] at htw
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
        · exact ⟨w, hw, wireHead_onWire2 hvw hhd⟩
        · exact ⟨w, hw, (smmWirePath_spec hvw hab).2.1 pt hq⟩
    · left
      dsimp [smm2NormalBoxTiles] at htb
      rw [List.mem_map] at htb
      rcases htb with ⟨e, he, rfl⟩
      exact ⟨b, hb, e, he, Prod.ext htx.symm hty.symm⟩

private theorem foldl_max_x_le2 (l : List Smm2NormalTile) (init : ℕ) :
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

private theorem foldl_max_y_le2 (l : List Smm2NormalTile) (init : ℕ) :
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

theorem compileToSmm2Normal_tile_lt_bounds {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {t : Smm2NormalTile}
    (ht : t ∈ (compileToSmm2Normal style prob).tiles) :
    t.x < (compileToSmm2Normal style prob).width ∧
      t.y < (compileToSmm2Normal style prob).height := by
  dsimp [compileToSmm2Normal] at ht ⊢
  have hx := (foldl_max_x_le2 _
    (max (smmPtCoord (compileToPlanar prob).startPt).1
      (smmPtCoord (compileToPlanar prob).goalPt).1)).2 t ht
  have hy := (foldl_max_y_le2 _
    (max (smmPtCoord (compileToPlanar prob).startPt).2
      (smmPtCoord (compileToPlanar prob).goalPt).2)).2 t ht
  omega

theorem compileToSmm2Normal_tileAt_not_ground_bounds {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {pt : ℕ × ℕ}
    (hng : smm2NormalTileAt (compileToSmm2Normal style prob) pt ≠ .ground) :
    pt.1 < (compileToSmm2Normal style prob).width ∧
      pt.2 < (compileToSmm2Normal style prob).height := by
  simp only [smm2NormalTileAt_eq] at hng
  change (smm2NormalListTileLookup (compileToSmm2Normal style prob).tiles pt none).getD
    .ground ≠ .ground at hng
  cases hlu : smm2NormalListTileLookup (compileToSmm2Normal style prob).tiles pt none with
  | none => rw [hlu] at hng; exact absurd rfl hng
  | some k =>
    rcases smm2NormalListTileLookup_some_mem _ pt k none hlu with hnone | ⟨t, ht, htx, hty, _⟩
    · cases hnone
    have hbd := compileToSmm2Normal_tile_lt_bounds ht
    omega

end Smm2NormalTileLookup

end Papers.arxiv_2405_10546
