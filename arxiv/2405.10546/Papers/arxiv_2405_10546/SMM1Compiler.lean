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

public import Papers.arxiv_2405_10546.SMM1Model

/-!
# Super Mario Maker 1 Compiler and Tile Lookup Helpers (Section 4.1, Theorem 4.1)

Compiles any `Inc-DecNZ-PZ` reachability problem into an `Smm1Level` (`compileToSmm1`), proves
primitive recursiveness (`primrec_compileToSmm1`), and establishes disjoint tile-lookup and
boundary characterizations for completeness and soundness.
-/

public section

namespace Papers.arxiv_2405_10546

section Smm1Compiler

/-- Counter platform position for big Goombas inside box `b` (on the vertical PZ path). -/
@[expose] def smm1CtrPos (b : PlanarBox) : ℕ × ℕ :=
  (smmScale * b.x + 8 + 32, smmScale * b.y + 8 + 40)

/-- INC-band local tile offsets (`1 ≤ dx ≤ 30`). -/
@[expose] def smm1IncOffsets : List (ℕ × ℕ × Smm1TileKind) :=
  ((List.range 23).map fun k => (k + 1, 32, .air)) ++
  [(24, 32, .oneWay .right), (25, 32, .pSwitchTrigger), (26, 32, .oneWay .right),
   (27, 32, .air), (27, 33, .coin), (27, 34, .spike),
   (28, 32, .air), (28, 33, .brick), (28, 34, .spike),
   (29, 32, .air), (30, 32, .air), (30, 33, .oneWay .down)] ++
  ((List.range 31).map fun k => (30, k + 34, .air)) ++
  ((List.range 29).map fun k => (k + 1, 64, .air))

/-- PZ-band local tile offsets (`dx = 32`, `1 ≤ dy ≤ 79`), connecting `pzIn (32,80)` to
`pzOut (32,0)` through the counter platform `(32,40)`. -/
@[expose] def smm1PzOffsets : List (ℕ × ℕ × Smm1TileKind) :=
  ((List.range 38).map fun k => (32, k + 42, .air)) ++
  [(32, 41, .trackPlatform), (32, 40, .air), (32, 39, .oneWay .up)] ++
  ((List.range 38).map fun k => (32, k + 1, .air))

/-- DecNZ-band local tile offsets (`44 ≤ dx ≤ 79`, `32 ≤ dy ≤ 64`), connecting `decNZIn (80,64)`
to `decNZOut (80,32)` via a DecChamber at `(44,48)` and bounced Goomba at `(48,33)`. -/
@[expose] def smm1DecOffsets : List (ℕ × ℕ × Smm1TileKind) :=
  ((List.range 36).map fun k => (k + 44, 64, .air)) ++
  ((List.range 14).map fun k => (44, k + 50, .air)) ++
  [(44, 49, .oneWay .up), (44, 48, .air), (44, 47, .brick), (45, 48, .oneWay .right)] ++
  ((List.range 17).map fun k => (46, k + 32, .air)) ++
  [(47, 32, .air), (48, 32, .air), (48, 33, .air), (48, 34, .spike),
   (49, 32, .air), (50, 32, .oneWay .right)] ++
  ((List.range 29).map fun k => (k + 51, 32, .air))

/-- Local tile offsets `(dx, dy, kind)` strictly inside `1 ≤ dx ≤ 79, 1 ≤ dy ≤ 79` for a
compiled SMM1 counter gadget box.
`incIn`/`incOut` use `dx ∈ [1..30]`, `pzIn`/`pzOut` use `dx = 32`, and
`decNZIn`/`decNZOut` use `dx ∈ [44..79]`, separated by solid ground at `dx = 31`
and `dx ∈ [33..43]`. -/
@[expose] def smm1BoxOffsets : List (ℕ × ℕ × Smm1TileKind) :=
  smm1IncOffsets ++ smm1DecOffsets ++ smm1PzOffsets

theorem smm1IncOffsets_mem {e : ℕ × ℕ × Smm1TileKind} (he : e ∈ smm1IncOffsets) :
    1 ≤ e.1 ∧ e.1 ≤ 30 ∧ 1 ≤ e.2.1 ∧ e.2.1 ≤ 64 := by
  simp only [smm1IncOffsets, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((⟨k, hk, rfl⟩ | hlit) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
  · dsimp only; omega
  · rcases hlit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only; omega)
  · dsimp only; omega
  · dsimp only; omega

theorem smm1DecOffsets_mem {e : ℕ × ℕ × Smm1TileKind} (he : e ∈ smm1DecOffsets) :
    44 ≤ e.1 ∧ e.1 ≤ 79 ∧ 32 ≤ e.2.1 ∧ e.2.1 ≤ 64 := by
  simp only [smm1DecOffsets, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | h1) | ⟨k, hk, rfl⟩) | h2) | ⟨k, hk, rfl⟩
  · dsimp only; omega
  · dsimp only; omega
  · rcases h1 with rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  · dsimp only; omega
  · rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  · dsimp only; omega

theorem smm1PzOffsets_mem {e : ℕ × ℕ × Smm1TileKind} (he : e ∈ smm1PzOffsets) :
    e.1 = 32 ∧ 1 ≤ e.2.1 ∧ e.2.1 ≤ 79 := by
  simp only [smm1PzOffsets, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((⟨k, hk, rfl⟩ | h1) | ⟨k, hk, rfl⟩)
  · dsimp only; omega
  · rcases h1 with rfl | rfl | rfl <;> (dsimp only; omega)
  · dsimp only; omega

theorem smm1BoxOffsets_bounds :
    smm1BoxOffsets.all (fun e => decide (1 ≤ e.1 ∧ e.1 ≤ 79 ∧ 1 ≤ e.2.1 ∧ e.2.1 ≤ 79)) = true := by
  rw [List.all_eq_true]
  intro e he
  rw [decide_eq_true_eq]
  simp only [smm1BoxOffsets, List.mem_append] at he
  rcases he with (h | h) | h
  · have := smm1IncOffsets_mem h; omega
  · have := smm1DecOffsets_mem h; omega
  · have := smm1PzOffsets_mem h; omega

private theorem nodup_range_map {α : Type*} (n : ℕ) (f : ℕ → α)
    (hinj : ∀ a < n, ∀ b < n, f a = f b → a = b) : ((List.range n).map f).Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i j hij hlt hget
  simp only [List.length_map, List.length_range] at hlt
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
    List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range] at hget
  exact absurd (hinj i (by omega) j hlt (Option.some.inj hget)) (Nat.ne_of_lt hij)

theorem smm1BoxOffsets_nodup :
    (smm1BoxOffsets.map fun e => (e.1, e.2.1)).Nodup := by
  let proj : ℕ × ℕ × Smm1TileKind → ℕ × ℕ := fun e => (e.1, e.2.1)
  have hdisj : ∀ (l₁ l₂ : List (ℕ × ℕ × Smm1TileKind)),
      (l₁.map proj).Nodup → (l₂.map proj).Nodup →
      (∀ e₁ ∈ l₁, ∀ e₂ ∈ l₂, proj e₁ ≠ proj e₂) →
      ((l₁ ++ l₂).map proj).Nodup := fun l₁ l₂ hn₁ hn₂ hd => by
    rw [List.map_append, List.nodup_append]
    exact ⟨hn₁, hn₂, fun p hp₁ q hp₂ hpq => by
      rcases List.mem_map.1 hp₁ with ⟨e₁, he₁, rfl⟩
      rcases List.mem_map.1 hp₂ with ⟨e₂, he₂, rfl⟩
      exact hd e₁ he₁ e₂ he₂ hpq⟩
  have hinc : (smm1IncOffsets.map proj).Nodup := by
    dsimp [smm1IncOffsets]
    refine hdisj _ _ (hdisj _ _ (hdisj _ _ ?_ (by decide) ?_) ?_ ?_) ?_ ?_
    · rw [List.map_map]
      exact nodup_range_map 23 _ fun a _ b _ h => by
        dsimp [proj] at h; have := (Prod.mk.inj h).1; omega
    · simp only [List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ ⟨k, hk, rfl⟩ e₂ he₂ h
      rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp [proj] at h; have := Prod.mk.inj h; omega)
    · rw [List.map_map]
      exact nodup_range_map 31 _ fun a _ b _ h => by
        dsimp [proj] at h; have := (Prod.mk.inj h).2; omega
    · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro e₁ (⟨k, hk, rfl⟩ | hlit) _ ⟨j, hj, rfl⟩ h
      · dsimp [proj] at h; have := Prod.mk.inj h; omega
      · rcases hlit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp [proj] at h; have := Prod.mk.inj h; omega)
    · rw [List.map_map]
      exact nodup_range_map 29 _ fun a _ b _ h => by
        dsimp [proj] at h; have := (Prod.mk.inj h).1; omega
    · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro e₁ ((⟨k, hk, rfl⟩ | hlit) | ⟨k, hk, rfl⟩) _ ⟨j, hj, rfl⟩ h
      · dsimp [proj] at h; have := Prod.mk.inj h; omega
      · rcases hlit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp [proj] at h; have := Prod.mk.inj h; omega)
      · dsimp [proj] at h; have := Prod.mk.inj h; omega
  have hdec : (smm1DecOffsets.map proj).Nodup := by
    dsimp [smm1DecOffsets]
    refine hdisj _ _ (hdisj _ _ (hdisj _ _ (hdisj _ _ (hdisj _ _
      ?_ ?_ ?_) (by decide) ?_) ?_ ?_) (by decide) ?_) ?_ ?_
    · rw [List.map_map]
      exact nodup_range_map 36 _ fun a _ b _ h => by
        dsimp [proj] at h; have := (Prod.mk.inj h).1; omega
    · rw [List.map_map]
      exact nodup_range_map 14 _ fun a _ b _ h => by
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
      exact nodup_range_map 17 _ fun a _ b _ h => by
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
      exact nodup_range_map 29 _ fun a _ b _ h => by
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
  have hpz : (smm1PzOffsets.map proj).Nodup := by
    dsimp [smm1PzOffsets]
    refine hdisj _ _ (hdisj _ _ ?_ (by decide) ?_) ?_ ?_
    · rw [List.map_map]
      exact nodup_range_map 38 _ fun a _ b _ h => by
        dsimp [proj] at h; have := (Prod.mk.inj h).2; omega
    · simp only [List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ ⟨k, hk, rfl⟩ e₂ he₂ h
      rcases he₂ with rfl | rfl | rfl <;> (dsimp [proj] at h; have := Prod.mk.inj h; omega)
    · rw [List.map_map]
      exact nodup_range_map 38 _ fun a _ b _ h => by
        dsimp [proj] at h; have := (Prod.mk.inj h).2; omega
    · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro e₁ (⟨k, hk, rfl⟩ | h1) _ ⟨j, hj, rfl⟩ h
      · dsimp [proj] at h; have := Prod.mk.inj h; omega
      · rcases h1 with rfl | rfl | rfl <;> (dsimp [proj] at h; have := Prod.mk.inj h; omega)
  dsimp [smm1BoxOffsets]
  refine hdisj _ _ (hdisj _ _ hinc hdec fun e₁ h₁ e₂ h₂ hp => ?_) hpz fun e₁ h₁ e₂ h₂ hp => ?_
  · have m₁ := smm1IncOffsets_mem h₁; have m₂ := smm1DecOffsets_mem h₂
    dsimp [proj] at hp; have := (Prod.mk.inj hp).1; omega
  · simp only [List.mem_append] at h₁
    have m₂ := smm1PzOffsets_mem h₂
    rcases h₁ with h₁ | h₁
    · have m₁ := smm1IncOffsets_mem h₁; dsimp [proj] at hp; have := (Prod.mk.inj hp).1; omega
    · have m₁ := smm1DecOffsets_mem h₁; dsimp [proj] at hp; have := (Prod.mk.inj hp).1; omega

/-- Realized `Smm1Tile` list for box `b` (`inBoxOpenInterior b`). -/
@[expose] def smm1BoxTiles (b : PlanarBox) : List Smm1Tile :=
  let o := smmBoxOrigin b
  smm1BoxOffsets.map fun e => ⟨o.1 + e.1, o.2 + e.2.1, e.2.2⟩

/-- Full carved `.air` tile list along planar wire `w`. -/
@[expose] def smm1WireTiles (w : List (ℕ × ℕ)) : List Smm1Tile :=
  match w.head? with
  | some hd => (smmPtCoord hd :: smmWirePath w).map fun p => ⟨p.1, p.2, .air⟩
  | none => []

/-- Port and terminal `.air` tiles for planar layout `L`. -/
@[expose] def smm1TerminalTiles (L : PlanarLayout) : List Smm1Tile :=
  let st := smmPtCoord L.startPt
  let gl := smmPtCoord L.goalPt
  [⟨st.1, st.2, .air⟩, ⟨gl.1, gl.2, .air⟩] ++
    L.boxes.flatMap fun b =>
      [b.portPt .incIn, b.portPt .incOut, b.portPt .decNZIn,
       b.portPt .decNZOut, b.portPt .pzIn, b.portPt .pzOut].map fun q =>
        let p := smmPtCoord q
        ⟨p.1, p.2, .air⟩

/-- Compile any `Inc-DecNZ-PZ` reachability problem into an SMM1 level of game style `style`. -/
@[expose] def compileToSmm1 (style : SmmNormalStyle)
    (prob : ReachProblem ℕ IncDecNZPZLoc) : Smm1Level :=
  let L := compileToPlanar prob
  let start := smmPtCoord L.startPt
  let goal := smmPtCoord L.goalPt
  let tiles := smm1TerminalTiles L ++ L.wires.flatMap smm1WireTiles ++
    L.boxes.flatMap smm1BoxTiles
  let width := tiles.foldl (fun m t => max m t.x) (max start.1 goal.1) + 10
  let height := tiles.foldl (fun m t => max m t.y) (max start.2 goal.2) + 10
  let incChambers := L.boxes.map fun b =>
    let o := smmBoxOrigin b
    ⟨o.1 + 25, o.2 + 36, o.1 + 32, o.2 + 40⟩
  let decChambers := L.boxes.map fun b =>
    let o := smmBoxOrigin b
    ⟨o.1 + 44, o.2 + 48, o.1 + 32, o.2 + 40, o.1 + 48, o.2 + 33⟩
  let initGoombas := L.boxes.flatMap fun b => List.replicate b.init (smm1CtrPos b)
  { style := style
    width := width
    height := height
    tiles := tiles
    incChambers := incChambers
    decChambers := decChambers
    start := start
    goal := goal
    initGoombas := initGoombas }

/-- Unfolding equation for `smm1CtrPos`. -/
theorem smm1CtrPos_eq (b : PlanarBox) :
    smm1CtrPos b = (smmScale * b.x + 8 + 32, smmScale * b.y + 8 + 40) := rfl

/-- Unfolding equation for `smm1IncOffsets`. -/
theorem smm1IncOffsets_eq :
    smm1IncOffsets =
      ((List.range 23).map fun k => (k + 1, 32, Smm1TileKind.air)) ++
      [(24, 32, .oneWay .right), (25, 32, .pSwitchTrigger), (26, 32, .oneWay .right),
       (27, 32, .air), (27, 33, .coin), (27, 34, .spike),
       (28, 32, .air), (28, 33, .brick), (28, 34, .spike),
       (29, 32, .air), (30, 32, .air), (30, 33, .oneWay .down)] ++
      ((List.range 31).map fun k => (30, k + 34, .air)) ++
      ((List.range 29).map fun k => (k + 1, 64, .air)) := rfl

/-- Unfolding equation for `smm1PzOffsets`. -/
theorem smm1PzOffsets_eq :
    smm1PzOffsets =
      ((List.range 38).map fun k => (32, k + 42, Smm1TileKind.air)) ++
      [(32, 41, .trackPlatform), (32, 40, .air), (32, 39, .oneWay .up)] ++
      ((List.range 38).map fun k => (32, k + 1, .air)) := rfl

/-- Unfolding equation for `smm1DecOffsets`. -/
theorem smm1DecOffsets_eq :
    smm1DecOffsets =
      ((List.range 36).map fun k => (k + 44, 64, Smm1TileKind.air)) ++
      ((List.range 14).map fun k => (44, k + 50, .air)) ++
      [(44, 49, .oneWay .up), (44, 48, .air), (44, 47, .brick), (45, 48, .oneWay .right)] ++
      ((List.range 17).map fun k => (46, k + 32, .air)) ++
      [(47, 32, .air), (48, 32, .air), (48, 33, .air), (48, 34, .spike),
       (49, 32, .air), (50, 32, .oneWay .right)] ++
      ((List.range 29).map fun k => (k + 51, 32, .air)) := rfl

/-- Unfolding equation for `smm1BoxOffsets`. -/
theorem smm1BoxOffsets_eq :
    smm1BoxOffsets = smm1IncOffsets ++ smm1DecOffsets ++ smm1PzOffsets := rfl

/-- Unfolding equation for `smm1BoxTiles`. -/
theorem smm1BoxTiles_eq (b : PlanarBox) :
    smm1BoxTiles b =
      let o := smmBoxOrigin b
      smm1BoxOffsets.map fun e => ⟨o.1 + e.1, o.2 + e.2.1, e.2.2⟩ := rfl

/-- Unfolding equation for `smm1WireTiles`. -/
theorem smm1WireTiles_eq (w : List (ℕ × ℕ)) :
    smm1WireTiles w =
      match w.head? with
      | some hd => (smmPtCoord hd :: smmWirePath w).map fun p => ⟨p.1, p.2, .air⟩
      | none => [] := rfl

/-- Unfolding equation for `smm1TerminalTiles`. -/
theorem smm1TerminalTiles_eq (L : PlanarLayout) :
    smm1TerminalTiles L =
      let st := smmPtCoord L.startPt
      let gl := smmPtCoord L.goalPt
      [⟨st.1, st.2, Smm1TileKind.air⟩, ⟨gl.1, gl.2, .air⟩] ++
        L.boxes.flatMap fun b =>
          [b.portPt .incIn, b.portPt .incOut, b.portPt .decNZIn,
           b.portPt .decNZOut, b.portPt .pzIn, b.portPt .pzOut].map fun q =>
            let p := smmPtCoord q
            ⟨p.1, p.2, .air⟩ := rfl

/-- Unfolding equation for `compileToSmm1`. -/
theorem compileToSmm1_eq (style : SmmNormalStyle)
    (prob : ReachProblem ℕ IncDecNZPZLoc) :
    compileToSmm1 style prob =
      let L := compileToPlanar prob
      let start := smmPtCoord L.startPt
      let goal := smmPtCoord L.goalPt
      let tiles := smm1TerminalTiles L ++ L.wires.flatMap smm1WireTiles ++
        L.boxes.flatMap smm1BoxTiles
      let width := tiles.foldl (fun m t => max m t.x) (max start.1 goal.1) + 10
      let height := tiles.foldl (fun m t => max m t.y) (max start.2 goal.2) + 10
      let incChambers := L.boxes.map fun b =>
        let o := smmBoxOrigin b
        ⟨o.1 + 25, o.2 + 36, o.1 + 32, o.2 + 40⟩
      let decChambers := L.boxes.map fun b =>
        let o := smmBoxOrigin b
        ⟨o.1 + 44, o.2 + 48, o.1 + 32, o.2 + 40, o.1 + 48, o.2 + 33⟩
      let initGoombas := L.boxes.flatMap fun b => List.replicate b.init (smm1CtrPos b)
      { style := style
        width := width
        height := height
        tiles := tiles
        incChambers := incChambers
        decChambers := decChambers
        start := start
        goal := goal
        initGoombas := initGoombas } := rfl

theorem primrec_smmPtCoord : Primrec smmPtCoord :=
  (Primrec.pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const smmScale) Primrec.fst)
      (Primrec.const 8))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const smmScale) Primrec.snd)
      (Primrec.const 8))).of_eq fun _ => rfl

theorem primrec_smmBoxOrigin : Primrec smmBoxOrigin :=
  (Primrec.pair
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const smmScale)
        (Primrec.fst.comp (Primrec.of_equiv (e := planarBoxEquiv))))
      (Primrec.const 8))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const smmScale)
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := planarBoxEquiv)))))
      (Primrec.const 8))).of_eq fun _ => rfl

theorem primrec_smmSegPoints : Primrec₂ smmSegPoints := by
  have hstep : Primrec fun z : (ℕ × ℕ) × (ℕ × ℕ) × ℕ => smmSegStepFn z.1 z.2.1 z.2.2 := by
    have ha : Primrec fun z : (ℕ × ℕ) × (ℕ × ℕ) × ℕ => z.1 := Primrec.fst
    have hb : Primrec fun z : (ℕ × ℕ) × (ℕ × ℕ) × ℕ => z.2.1 := Primrec.fst.comp Primrec.snd
    have hk : Primrec fun z : (ℕ × ℕ) × (ℕ × ℕ) × ℕ => z.2.2 + 1 :=
      Primrec.succ.comp (Primrec.snd.comp Primrec.snd)
    have xa := Primrec.fst.comp ha; have ya := Primrec.snd.comp ha
    have xb := Primrec.fst.comp hb; have yb := Primrec.snd.comp hb
    have sx := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const smmScale) xa)
      (Primrec.const 8)
    have sy := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const smmScale) ya)
      (Primrec.const 8)
    exact (Primrec.ite (Primrec.eq.comp (Primrec.succ.comp xa) xb)
        (Primrec.pair (Primrec.nat_add.comp sx hk) sy)
      (Primrec.ite (Primrec.eq.comp (Primrec.succ.comp xb) xa)
        (Primrec.pair (Primrec.nat_sub.comp sx hk) sy)
      (Primrec.ite (Primrec.eq.comp (Primrec.succ.comp ya) yb)
        (Primrec.pair sx (Primrec.nat_add.comp sy hk))
      (Primrec.pair sx (Primrec.nat_sub.comp sy hk))))).of_eq fun _ => rfl
  exact (Primrec.list_map (Primrec.const (List.range smmScale))
    (hstep.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂).to₂.of_eq fun _ _ => rfl

theorem primrec_smmWirePath : Primrec smmWirePath := by
  let Y := List (ℕ × ℕ) × (Option (ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ)
  have hstep : Primrec₂ fun (_ : List (ℕ × ℕ))
      (ac : (Option (ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ)) =>
      match ac.1.1 with
      | none => (some ac.2, ([] : List (ℕ × ℕ)))
      | some prev => (some ac.2, ac.1.2 ++ smmSegPoints prev ac.2) := by
    have hacc1 : Primrec fun y : Y => y.2.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hacc2 : Primrec fun y : Y => y.2.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have hp : Primrec fun y : Y => y.2.2 := Primrec.snd.comp Primrec.snd
    have hsome : Primrec₂ fun (y : Y) (prev : ℕ × ℕ) =>
        (some y.2.2, y.2.1.2 ++ smmSegPoints prev y.2.2) :=
      (Primrec.pair (Primrec.option_some.comp (hp.comp Primrec.fst))
        (Primrec.list_append.comp (hacc2.comp Primrec.fst)
          (primrec_smmSegPoints.comp Primrec.snd (hp.comp Primrec.fst)))).to₂
    exact (Primrec.option_casesOn hacc1
      (Primrec.pair (Primrec.option_some.comp hp) (Primrec.const []))
      hsome).to₂.of_eq fun _ ac => by cases ac.1.1 <;> rfl
  have haux : Primrec fun l : List (ℕ × ℕ) =>
      (l.foldl (fun (acc : Option (ℕ × ℕ) × List (ℕ × ℕ)) p =>
        match acc.1 with
        | none => (some p, [])
        | some prev => (some p, acc.2 ++ smmSegPoints prev p)) (none, [])).2 :=
    Primrec.snd.comp (Primrec.list_foldl Primrec.id (Primrec.const (none, [])) hstep)
  refine haux.of_eq fun l => ?_
  cases l with
  | nil => rfl
  | cons a t =>
    simp only [List.foldl_cons]
    suffices ∀ cur pref,
        (t.foldl (fun (acc : Option (ℕ × ℕ) × List (ℕ × ℕ)) p =>
          match acc.1 with
          | none => (some p, [])
          | some prev => (some p, acc.2 ++ smmSegPoints prev p))
          (some cur, pref)).2 =
        pref ++ smmWirePath (cur :: t) by
      simpa using this a []
    intro cur pref
    induction t generalizing cur pref with
    | nil => simp [smmWirePath_singleton]
    | cons b rest ih =>
      simp only [List.foldl_cons, smmWirePath_cons_cons]
      simpa [List.append_assoc] using ih b (pref ++ smmSegPoints cur b)

private theorem primrec_smm1AirTile :
    Primrec fun p : ℕ × ℕ => (⟨p.1, p.2, Smm1TileKind.air⟩ : Smm1Tile) :=
  (Primrec.of_equiv_symm (e := smm1TileEquiv)).comp
    (Primrec.pair Primrec.fst (Primrec.pair Primrec.snd (Primrec.const Smm1TileKind.air)))

private theorem primrec_smm1WireTiles : Primrec smm1WireTiles := by
  have hpts : Primrec fun z : List (ℕ × ℕ) × (ℕ × ℕ) =>
      smmPtCoord z.2 :: smmWirePath z.1 :=
    Primrec.list_cons.comp (primrec_smmPtCoord.comp Primrec.snd)
      (primrec_smmWirePath.comp Primrec.fst)
  have hsome : Primrec₂ fun (w : List (ℕ × ℕ)) (hd : ℕ × ℕ) =>
      (smmPtCoord hd :: smmWirePath w).map fun p => (⟨p.1, p.2, .air⟩ : Smm1Tile) :=
    (Primrec.list_map hpts (primrec_smm1AirTile.comp Primrec.snd).to₂).to₂
  exact (Primrec.option_casesOn Primrec.list_head?
    (Primrec.const ([] : List Smm1Tile)) hsome).of_eq fun w => by
      cases h : w.head? <;> simp [smm1WireTiles, h]

private theorem primrec_smm1BoxTiles : Primrec smm1BoxTiles :=
  (Primrec.list_map (Primrec.const smm1BoxOffsets)
    ((Primrec.of_equiv_symm (e := smm1TileEquiv)).comp
      (Primrec.pair
        (Primrec.nat_add.comp (Primrec.fst.comp (primrec_smmBoxOrigin.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd))
        (Primrec.pair
          (Primrec.nat_add.comp (Primrec.snd.comp (primrec_smmBoxOrigin.comp Primrec.fst))
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).to₂).of_eq fun _ => rfl

private theorem primrec_planarBox_ports :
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

private theorem primrec_smm1TerminalTiles : Primrec smm1TerminalTiles := by
  have hboxes : Primrec PlanarLayout.boxes :=
    Primrec.fst.comp (Primrec.of_equiv (e := planarLayoutEquiv))
  have hstartPt : Primrec PlanarLayout.startPt :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.of_equiv (e := planarLayoutEquiv))))
  have hgoalPt : Primrec PlanarLayout.goalPt :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.of_equiv (e := planarLayoutEquiv))))
  have hst := primrec_smm1AirTile.comp (primrec_smmPtCoord.comp hstartPt)
  have hgl := primrec_smm1AirTile.comp (primrec_smmPtCoord.comp hgoalPt)
  have hpair := Primrec.list_cons.comp hst (Primrec.list_cons.comp hgl (Primrec.const []))
  have hboxFlat := Primrec.list_flatMap hboxes
    (Primrec.list_map (primrec_planarBox_ports.comp Primrec.snd)
      (primrec_smm1AirTile.comp (primrec_smmPtCoord.comp Primrec.snd)).to₂).to₂
  exact (Primrec.list_append.comp hpair hboxFlat).of_eq fun _ => rfl

theorem primrec_compileToSmm1 (style : SmmNormalStyle) :
    Primrec (compileToSmm1 style) := by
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
      smm1TerminalTiles (compileToPlanar p) ++
      (compileToPlanar p).wires.flatMap smm1WireTiles ++
      (compileToPlanar p).boxes.flatMap smm1BoxTiles :=
    Primrec.list_append.comp
      (Primrec.list_append.comp (primrec_smm1TerminalTiles.comp hL)
        (Primrec.list_flatMap (hwires.comp hL) (primrec_smm1WireTiles.comp Primrec.snd).to₂))
      (Primrec.list_flatMap (hboxes.comp hL) (primrec_smm1BoxTiles.comp Primrec.snd).to₂)
  have hstart : Primrec fun p => smmPtCoord (compileToPlanar p).startPt :=
    primrec_smmPtCoord.comp (hstartPt.comp hL)
  have hgoal : Primrec fun p => smmPtCoord (compileToPlanar p).goalPt :=
    primrec_smmPtCoord.comp (hgoalPt.comp hL)
  have htx : Primrec Smm1Tile.x :=
    Primrec.fst.comp (Primrec.of_equiv (e := smm1TileEquiv))
  have hty : Primrec Smm1Tile.y :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := smm1TileEquiv)))
  have hwidth : Primrec fun p => (compileToSmm1 style p).width :=
    Primrec.nat_add.comp
      (Primrec.list_foldl htiles
        (Primrec.nat_max.comp (Primrec.fst.comp hstart) (Primrec.fst.comp hgoal))
        (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
          (htx.comp (Primrec.snd.comp Primrec.snd))).to₂)
      (Primrec.const 10)
  have hheight : Primrec fun p => (compileToSmm1 style p).height :=
    Primrec.nat_add.comp
      (Primrec.list_foldl htiles
        (Primrec.nat_max.comp (Primrec.snd.comp hstart) (Primrec.snd.comp hgoal))
        (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
          (hty.comp (Primrec.snd.comp Primrec.snd))).to₂)
      (Primrec.const 10)
  have hincC : Primrec fun p => (compileToSmm1 style p).incChambers :=
    Primrec.list_map (hboxes.comp hL)
      ((Primrec.of_equiv_symm (e := smm1IncChamberEquiv)).comp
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
  have hdecC : Primrec fun p => (compileToSmm1 style p).decChambers :=
    Primrec.list_map (hboxes.comp hL)
      ((Primrec.of_equiv_symm (e := smm1DecChamberEquiv)).comp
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
  have hig : Primrec fun p => (compileToSmm1 style p).initGoombas := by
    refine Primrec.list_flatMap (hboxes.comp hL) ?_
    have hctr : Primrec fun b : PlanarBox => smm1CtrPos b :=
      (Primrec.pair
        (Primrec.nat_add.comp (Primrec.fst.comp primrec_smmBoxOrigin) (Primrec.const 32))
        (Primrec.nat_add.comp (Primrec.snd.comp primrec_smmBoxOrigin)
          (Primrec.const 40))).of_eq fun _ => rfl
    exact (Primrec.list_map (Primrec.list_range.comp (hbinit.comp Primrec.snd))
      (hctr.comp (Primrec.snd.comp Primrec.fst)).to₂).to₂.of_eq fun _ _ => by
        simp [List.map_const']
  exact ((Primrec.of_equiv_symm (e := smm1LevelEquiv)).comp
    (Primrec.pair (Primrec.pair (Primrec.const style) (Primrec.pair hwidth hheight))
      (Primrec.pair (Primrec.pair htiles (Primrec.pair hincC hdecC))
        (Primrec.pair hstart (Primrec.pair hgoal hig))))).of_eq fun _ => rfl

end Smm1Compiler

section Smm1TileLookup

/-- Helper fold lookup on an arbitrary tile list. -/
@[expose] def smm1ListTileLookup (l : List Smm1Tile) (p : ℕ × ℕ) (init : Option Smm1TileKind) :
    Option Smm1TileKind :=
  l.foldl (fun acc t => if acc.isNone && t.x == p.1 && t.y == p.2 then some t.kind else acc) init

theorem smm1ListTileLookup_some (l : List Smm1Tile) (p : ℕ × ℕ) (k : Smm1TileKind) :
    smm1ListTileLookup l p (some k) = some k := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simpa [smm1ListTileLookup, List.foldl_cons] using ih

theorem smm1ListTileLookup_append (l₁ l₂ : List Smm1Tile) (p : ℕ × ℕ)
    (init : Option Smm1TileKind) :
    smm1ListTileLookup (l₁ ++ l₂) p init =
      smm1ListTileLookup l₂ p (smm1ListTileLookup l₁ p init) := by
  simp [smm1ListTileLookup, List.foldl_append]

theorem smm1ListTileLookup_none_of_forall (l : List Smm1Tile) (p : ℕ × ℕ)
    (h : ∀ t ∈ l, (t.x, t.y) ≠ p) :
    smm1ListTileLookup l p none = none := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    simp only [smm1ListTileLookup, List.foldl_cons, Option.isNone_none, Bool.true_and]
    have ht : (t.x == p.1 && t.y == p.2) = false := by
      cases hx : t.x == p.1 <;> cases hy : t.y == p.2 <;> try rfl
      exfalso; apply h t (by simp); ext <;> simp_all
    rw [ht]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ih fun t' ht' => h t' (by simp [ht'])

theorem smm1ListTileLookup_eq_air_of_mem (l : List Smm1Tile) (p : ℕ × ℕ)
    (hair : ∀ t ∈ l, t.kind = .air) (hmem : ∃ t ∈ l, t.x = p.1 ∧ t.y = p.2) :
    smm1ListTileLookup l p none = some .air := by
  induction l with
  | nil => rcases hmem with ⟨_, hm, _⟩; cases hm
  | cons t ts ih =>
    simp only [smm1ListTileLookup, List.foldl_cons, Option.isNone_none, Bool.true_and]
    by_cases hhit : t.x = p.1 ∧ t.y = p.2
    · have hcond : (t.x == p.1 && t.y == p.2) = true := by simp [hhit.1, hhit.2]
      rw [hcond]; simp only [↓reduceIte, hair t (by simp)]
      exact smm1ListTileLookup_some ts p .air
    · have hcond : (t.x == p.1 && t.y == p.2) = false := by
        cases hx : t.x == p.1 <;> cases hy : t.y == p.2 <;> try rfl
        exfalso; exact hhit ⟨by simpa using hx, by simpa using hy⟩
      rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hmem with ⟨t', ht', ht'eq⟩
      simp only [List.mem_cons] at ht'
      rcases ht' with rfl | ht'
      · exact absurd ht'eq hhit
      · exact ih (fun x hx => hair x (by simp [hx])) ⟨t', ht', ht'eq⟩

theorem smm1ListTileLookup_eq_of_nodup (l : List Smm1Tile) (p : ℕ × ℕ)
    (hnod : (l.map fun t => (t.x, t.y)).Nodup)
    {t₀ : Smm1Tile} (ht₀ : t₀ ∈ l) (hxy : (t₀.x, t₀.y) = p) :
    smm1ListTileLookup l p none = some t₀.kind := by
  induction l with
  | nil => cases ht₀
  | cons t ts ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnod
    simp only [List.mem_cons] at ht₀
    simp only [smm1ListTileLookup, List.foldl_cons, Option.isNone_none, Bool.true_and]
    rcases ht₀ with rfl | ht₀
    · have hcond : (t₀.x == p.1 && t₀.y == p.2) = true := by simp [← hxy]
      rw [hcond]; simp only [↓reduceIte]
      exact smm1ListTileLookup_some ts p t₀.kind
    · have hne : (t.x, t.y) ≠ p := by
        intro heq; apply hnod.1
        exact ⟨t₀, ht₀, hxy.trans heq.symm⟩
      have hcond : (t.x == p.1 && t.y == p.2) = false := by
        cases hx : t.x == p.1 <;> cases hy : t.y == p.2 <;> try rfl
        exfalso; apply hne; ext <;> simp_all
      rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hnod.2 ht₀

theorem smm1ListTileLookup_some_mem (l : List Smm1Tile) (p : ℕ × ℕ) (k : Smm1TileKind) :
    ∀ init : Option Smm1TileKind,
      smm1ListTileLookup l p init = some k →
      init = some k ∨ ∃ t ∈ l, t.x = p.1 ∧ t.y = p.2 ∧ t.kind = k := by
  induction l with
  | nil => intro init h; exact Or.inl h
  | cons t ts ih =>
    intro init h
    rw [smm1ListTileLookup, List.foldl_cons] at h
    by_cases hcond : init.isNone = true ∧ t.x = p.1 ∧ t.y = p.2
    · have hc : (init.isNone && t.x == p.1 && t.y == p.2) = true := by
        simp [hcond.1, hcond.2.1, hcond.2.2]
      rw [hc] at h; simp only [↓reduceIte] at h
      have h2 := smm1ListTileLookup_some ts p t.kind
      dsimp [smm1ListTileLookup] at h2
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

theorem smm1BoxTiles_inOpen {b : PlanarBox} {t : Smm1Tile} (ht : t ∈ smm1BoxTiles b) :
    inBoxOpenInterior b (t.x, t.y) = true := by
  dsimp [smm1BoxTiles] at ht
  rw [List.mem_map] at ht
  rcases ht with ⟨e, he, rfl⟩
  have hbd := List.all_eq_true.1 smm1BoxOffsets_bounds e he
  rw [decide_eq_true_eq] at hbd
  rw [inBoxOpenInterior_eq, decide_eq_true_eq]
  simp only [smmBoxOrigin_eq, smmScale_eq]
  omega

theorem smm1BoxTiles_nodup (b : PlanarBox) :
    ((smm1BoxTiles b).map fun t => (t.x, t.y)).Nodup := by
  dsimp [smm1BoxTiles]
  rw [List.map_map]
  rw [show ((fun t : Smm1Tile => (t.x, t.y)) ∘
      fun e : ℕ × ℕ × Smm1TileKind =>
        ({ x := (smmBoxOrigin b).1 + e.1,
           y := (smmBoxOrigin b).2 + e.2.1, kind := e.2.2 } : Smm1Tile)) =
      (fun p : ℕ × ℕ => ((smmBoxOrigin b).1 + p.1, (smmBoxOrigin b).2 + p.2)) ∘
        (fun x : ℕ × ℕ × Smm1TileKind => (x.1, x.2.1)) from rfl, ← List.map_map]
  refine List.Nodup.map ?_ smm1BoxOffsets_nodup
  intro p q hpq
  have h1 := (Prod.mk.inj hpq).1
  have h2 := (Prod.mk.inj hpq).2
  ext <;> omega

theorem inBoxOpenInterior_implies_closed {b : PlanarBox} {pt : ℕ × ℕ}
    (h : inBoxOpenInterior b pt = true) : inBoxClosed b pt = true := by
  rw [inBoxClosed_eq_true]
  rw [inBoxOpenInterior_eq, decide_eq_true_eq] at h
  simp only [smmScale_eq] at h
  omega

private theorem smm1_allBoxPairs_nodup :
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

private theorem smm1_box_disjoint {prob : ReachProblem ℕ IncDecNZPZLoc} {b₁ b₂ : PlanarBox}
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

private theorem wireHead_onWire {boxes : List PlanarBox} {w : List (ℕ × ℕ)} {hd : ℕ × ℕ}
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

private theorem terminalTile_no_boxOpen {prob : ReachProblem ℕ IncDecNZPZLoc}
    {t : Smm1Tile} (ht : t ∈ smm1TerminalTiles (compileToPlanar prob))
    {b : PlanarBox} (hb : b ∈ (compileToPlanar prob).boxes) :
    inBoxOpenInterior b (t.x, t.y) = false := by
  let L := compileToPlanar prob
  rw [inBoxOpenInterior_eq_false]
  intro hopen
  have hv := compileToPlanar_isValid prob
  simp only [PlanarLayout.isValid_eq] at hv; simp only [Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true'] at hv
  dsimp [smm1TerminalTiles] at ht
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
    · have hd := smm1_box_disjoint hb hb' heq
      rw [PlanarBox.disjoint_eq, decide_eq_true_eq] at hd
      simp only [smmPtCoord_eq, smmScale_eq] at hopen
      rcases hqb with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [PlanarBox.portPt_eq] at hopen <;> omega

theorem smm1TileAt_box {style : SmmNormalStyle} {prob : ReachProblem ℕ IncDecNZPZLoc}
    {b : PlanarBox} (hb : b ∈ (compileToPlanar prob).boxes)
    {e : ℕ × ℕ × Smm1TileKind} (he : e ∈ smm1BoxOffsets) :
    smm1TileAt (compileToSmm1 style prob) ((smmBoxOrigin b).1 + e.1, (smmBoxOrigin b).2 + e.2.1) =
      e.2.2 := by
  let L := compileToPlanar prob
  let p := ((smmBoxOrigin b).1 + e.1, (smmBoxOrigin b).2 + e.2.1)
  have ht_in : (⟨p.1, p.2, e.2.2⟩ : Smm1Tile) ∈ smm1BoxTiles b := by
    dsimp [smm1BoxTiles]; exact List.mem_map.2 ⟨e, he, rfl⟩
  have hopen : inBoxOpenInterior b p = true := smm1BoxTiles_inOpen ht_in
  simp only [smm1TileAt_eq, compileToSmm1]
  change (smm1ListTileLookup (smm1TerminalTiles L ++ L.wires.flatMap smm1WireTiles ++
    L.boxes.flatMap smm1BoxTiles) p none).getD .ground = e.2.2
  rw [smm1ListTileLookup_append, smm1ListTileLookup_append]
  have hterm : smm1ListTileLookup (smm1TerminalTiles L) p none = none := by
    refine smm1ListTileLookup_none_of_forall _ p fun t ht heq => ?_
    have hno := terminalTile_no_boxOpen ht hb
    rw [heq, hopen] at hno; cases hno
  have hwire : smm1ListTileLookup (L.wires.flatMap smm1WireTiles) p none = none := by
    refine smm1ListTileLookup_none_of_forall _ p fun t ht heq => ?_
    rw [List.mem_flatMap] at ht
    rcases ht with ⟨w, hw, htw⟩
    dsimp [smm1WireTiles] at htw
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
        · exact wireHead_onWire hvw hhd
        · exact hspec.2.1 q hq
      have hno := validWire_no_boxOpenInterior hw hon b hb
      have hqp : q = p := heq
      rw [hqp, hopen] at hno; cases hno
  rw [hterm, hwire]
  have hboxes_lookup : ∀ bs : List PlanarBox,
      (∀ b' ∈ bs, b' ≠ b → inBoxClosed b' p = false) →
      b ∈ bs → bs.Nodup →
      smm1ListTileLookup (bs.flatMap smm1BoxTiles) p none = some e.2.2 := by
    intro bs hdis hmem hnod
    induction bs with
    | nil => cases hmem
    | cons b' bs' ih =>
      simp only [List.flatMap_cons, smm1ListTileLookup_append]
      simp only [List.mem_cons] at hmem
      simp only [List.nodup_cons] at hnod
      by_cases heq : b' = b
      · subst heq
        rw [smm1ListTileLookup_eq_of_nodup (smm1BoxTiles b') p (smm1BoxTiles_nodup b') ht_in rfl,
          smm1ListTileLookup_some]
      · have hnone : smm1ListTileLookup (smm1BoxTiles b') p none = none := by
          refine smm1ListTileLookup_none_of_forall _ p fun t ht htp => ?_
          have hc := inBoxOpenInterior_implies_closed (htp ▸ smm1BoxTiles_inOpen ht)
          have hfa := hdis b' (by simp) heq
          rw [hc] at hfa; cases hfa
        rw [hnone]
        exact ih (fun x hx hxb => hdis x (by simp [hx]) hxb)
          (hmem.resolve_left (Ne.symm heq)) hnod.2
  have hno_dup : L.boxes.Nodup := by
    have hv := compileToPlanar_isValid prob
    simp only [PlanarLayout.isValid_eq] at hv; simp only [Bool.and_eq_true] at hv
    exact smm1_allBoxPairs_nodup _ hv.1.1.1.1
  have hdis_p : ∀ b' ∈ L.boxes, b' ≠ b → inBoxClosed b' p = false := by
    intro b' hb' hne
    cases hc : inBoxClosed b' p
    · rfl
    · exfalso; exact inBoxClosed_disjoint hb' hb hne hc (inBoxOpenInterior_implies_closed hopen)
  rw [hboxes_lookup L.boxes hdis_p hb hno_dup]
  rfl

theorem smm1TileAt_air_terminal {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {t : Smm1Tile}
    (ht : t ∈ smm1TerminalTiles (compileToPlanar prob)) :
    smm1TileAt (compileToSmm1 style prob) (t.x, t.y) = .air := by
  let L := compileToPlanar prob
  simp only [smm1TileAt_eq, compileToSmm1]
  change (smm1ListTileLookup (smm1TerminalTiles L ++ L.wires.flatMap smm1WireTiles ++
    L.boxes.flatMap smm1BoxTiles) (t.x, t.y) none).getD .ground = .air
  rw [smm1ListTileLookup_append, smm1ListTileLookup_append]
  have hair : ∀ t' ∈ smm1TerminalTiles L, t'.kind = .air := by
    intro t' ht'
    dsimp [smm1TerminalTiles] at ht'
    simp only [List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_map] at ht'
    rcases ht' with rfl | rfl | ⟨_, _, _, _, h⟩
    · rfl
    · rfl
    · rw [← h]
  rw [smm1ListTileLookup_eq_air_of_mem _ _ hair ⟨t, ht, rfl, rfl⟩,
    smm1ListTileLookup_some, smm1ListTileLookup_some]
  rfl

theorem smm1TileAt_air_wirePt {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {w : List (ℕ × ℕ)}
    (hw : w ∈ (compileToPlanar prob).wires) {pt : ℕ × ℕ}
    (hpt : (⟨pt.1, pt.2, .air⟩ : Smm1Tile) ∈ smm1WireTiles w) :
    smm1TileAt (compileToSmm1 style prob) pt = .air := by
  let L := compileToPlanar prob
  simp only [smm1TileAt_eq, compileToSmm1]
  change (smm1ListTileLookup (smm1TerminalTiles L ++ L.wires.flatMap smm1WireTiles ++
    L.boxes.flatMap smm1BoxTiles) pt none).getD .ground = .air
  rw [smm1ListTileLookup_append, smm1ListTileLookup_append]
  cases h1 : smm1ListTileLookup (smm1TerminalTiles L) pt none with
  | some k =>
    have hair : ∀ t' ∈ smm1TerminalTiles L, t'.kind = .air := by
      intro t' ht'
      dsimp [smm1TerminalTiles] at ht'
      simp only [List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_map] at ht'
      rcases ht' with rfl | rfl | ⟨_, _, _, _, h⟩
      · rfl
      · rfl
      · rw [← h]
    rcases smm1ListTileLookup_some_mem (smm1TerminalTiles L) pt k none h1 with
      hnone | ⟨t', ht', _, _, htk⟩
    · cases hnone
    · rw [← htk, hair t' ht']
      simp [smm1ListTileLookup_some]
  | none =>
    have hairW : ∀ t' ∈ L.wires.flatMap smm1WireTiles, t'.kind = .air := by
      intro t' ht'
      rw [List.mem_flatMap] at ht'
      rcases ht' with ⟨w', _, htw'⟩
      dsimp [smm1WireTiles] at htw'
      cases hhd : w'.head? with
      | none => rw [hhd] at htw'; cases htw'
      | some hd => rw [hhd, List.mem_map] at htw'; rcases htw' with ⟨_, _, rfl⟩; rfl
    have hmemW : ∃ t' ∈ L.wires.flatMap smm1WireTiles, t'.x = pt.1 ∧ t'.y = pt.2 :=
      ⟨⟨pt.1, pt.2, .air⟩, List.mem_flatMap.2 ⟨w, hw, hpt⟩, rfl, rfl⟩
    rw [smm1ListTileLookup_eq_air_of_mem _ pt hairW hmemW, smm1ListTileLookup_some]
    rfl

theorem smm1TileAt_not_ground_cases {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {pt : ℕ × ℕ}
    (hng : smm1TileAt (compileToSmm1 style prob) pt ≠ .ground) :
    (∃ b ∈ (compileToPlanar prob).boxes, ∃ e ∈ smm1BoxOffsets,
      pt = ((smmBoxOrigin b).1 + e.1, (smmBoxOrigin b).2 + e.2.1)) ∨
    (pt = smmPtCoord (compileToPlanar prob).startPt ∨
      pt = smmPtCoord (compileToPlanar prob).goalPt ∨
      (∃ b ∈ (compileToPlanar prob).boxes, ∃ loc, pt = smmPtCoord (b.portPt loc)) ∨
      (∃ w ∈ (compileToPlanar prob).wires, onWireBool w pt = true)) := by
  let L := compileToPlanar prob
  simp only [smm1TileAt_eq, compileToSmm1] at hng
  change (smm1ListTileLookup (smm1TerminalTiles L ++ L.wires.flatMap smm1WireTiles ++
    L.boxes.flatMap smm1BoxTiles) pt none).getD .ground ≠ .ground at hng
  cases hlu : smm1ListTileLookup (smm1TerminalTiles L ++ L.wires.flatMap smm1WireTiles ++
      L.boxes.flatMap smm1BoxTiles) pt none with
  | none => rw [hlu] at hng; exact absurd rfl hng
  | some k =>
    rcases smm1ListTileLookup_some_mem _ pt k none hlu with hnone | ⟨t, ht, htx, hty, _⟩
    · cases hnone
    simp only [List.mem_append, List.mem_flatMap] at ht
    rcases ht with (ht_term | ⟨w, hw, htw⟩) | ⟨b, hb, htb⟩
    · right
      dsimp [smm1TerminalTiles] at ht_term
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
      dsimp [smm1WireTiles] at htw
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
        · exact ⟨w, hw, wireHead_onWire hvw hhd⟩
        · exact ⟨w, hw, (smmWirePath_spec hvw hab).2.1 pt hq⟩
    · left
      dsimp [smm1BoxTiles] at htb
      rw [List.mem_map] at htb
      rcases htb with ⟨e, he, rfl⟩
      exact ⟨b, hb, e, he, Prod.ext htx.symm hty.symm⟩

private theorem foldl_max_x_le (l : List Smm1Tile) (init : ℕ) :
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

private theorem foldl_max_y_le (l : List Smm1Tile) (init : ℕ) :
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

theorem compileToSmm1_tile_lt_bounds {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {t : Smm1Tile}
    (ht : t ∈ (compileToSmm1 style prob).tiles) :
    t.x < (compileToSmm1 style prob).width ∧ t.y < (compileToSmm1 style prob).height := by
  dsimp [compileToSmm1] at ht ⊢
  have hx := (foldl_max_x_le _
    (max (smmPtCoord (compileToPlanar prob).startPt).1
      (smmPtCoord (compileToPlanar prob).goalPt).1)).2 t ht
  have hy := (foldl_max_y_le _
    (max (smmPtCoord (compileToPlanar prob).startPt).2
      (smmPtCoord (compileToPlanar prob).goalPt).2)).2 t ht
  omega

theorem compileToSmm1_tileAt_not_ground_bounds {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {pt : ℕ × ℕ}
    (hng : smm1TileAt (compileToSmm1 style prob) pt ≠ .ground) :
    pt.1 < (compileToSmm1 style prob).width ∧ pt.2 < (compileToSmm1 style prob).height := by
  simp only [smm1TileAt_eq] at hng
  change (smm1ListTileLookup (compileToSmm1 style prob).tiles pt none).getD .ground ≠ .ground
    at hng
  cases hlu : smm1ListTileLookup (compileToSmm1 style prob).tiles pt none with
  | none => rw [hlu] at hng; exact absurd rfl hng
  | some k =>
    rcases smm1ListTileLookup_some_mem _ pt k none hlu with hnone | ⟨t, ht, htx, hty, _⟩
    · cases hnone
    have hbd := compileToSmm1_tile_lt_bounds ht
    omega

end Smm1TileLookup

end Papers.arxiv_2405_10546
