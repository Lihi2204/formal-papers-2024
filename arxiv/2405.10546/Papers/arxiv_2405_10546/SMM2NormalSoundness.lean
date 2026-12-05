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

public import Papers.arxiv_2405_10546.SMM2NormalCompleteness
public import Papers.arxiv_2405_10546.PlanarSoundness

/-!
# Super Mario Maker 2 (Normal Styles) Soundness Invariant (Section 4.2)

Defines `Smm2NormalBoxState` and `Smm2NormalSoundInv`, unpacks `smm2NormalStepBool`, and proves
outside-box step preservation (`smm2NormalSound_outside_step`) for `compileToSmm2Normal`.
-/

public section

namespace Papers.arxiv_2405_10546

section Smm2NormalSoundness

/-- Local state of Mario inside the open interior of planar box `b` during SMM2 Normal execution. -/
@[expose] def Smm2NormalBoxState (prob : ReachProblem ℕ IncDecNZPZLoc) (v : ℕ)
    (s : Smm2NormalState) (b : PlanarBox) : Prop :=
  let L := compileToPlanar prob
  let o := smmBoxOrigin b
  let dx := s.px - o.1
  let dy := s.py - o.2
  (v = L.ptId (b.portPt .incIn) ∧ s.clownGoomba = none ∧
    ((dy = 32 ∧ 1 ≤ dx ∧ dx ≤ 24 ∧ s.onState = true ∧ s.shellTimer = 0 ∧ s.shellChamber = []) ∨
     (dx = 25 ∧ dy = 32 ∧ s.onState = false ∧ s.shellTimer = 2 ∧
       s.shellChamber = [(o.1 + 25, o.2 + 36)]) ∨
     (dx = 26 ∧ dy = 32 ∧ s.onState = false ∧ s.shellTimer = 1 ∧
       s.shellChamber = [(o.1 + 25, o.2 + 36)]))) ∨
  (v = L.ptId (b.portPt .incOut) ∧ s.onState = true ∧ s.shellTimer = 0 ∧
    s.shellChamber = [] ∧ s.clownGoomba = none ∧
    ((dy = 32 ∧ 27 ≤ dx ∧ dx ≤ 30) ∨ (dx = 30 ∧ 33 ≤ dy ∧ dy ≤ 64) ∨
      (dy = 64 ∧ 1 ≤ dx ∧ dx ≤ 29))) ∨
  (v = L.ptId (b.portPt .decNZIn) ∧ s.onState = true ∧ s.shellTimer = 0 ∧
    s.shellChamber = [] ∧ s.clownGoomba = none ∧
    ((dy = 64 ∧ 44 ≤ dx ∧ dx ≤ 79) ∨ (dx = 44 ∧ 49 ≤ dy ∧ dy ≤ 63))) ∨
  (v = L.ptId (b.portPt .decNZOut) ∧ s.onState = true ∧ s.shellTimer = 0 ∧
    s.shellChamber = [] ∧ s.clownGoomba = some (o.1 + 48, o.2 + 33) ∧
    ((dy = 48 ∧ 44 ≤ dx ∧ dx ≤ 46) ∨ (dx = 46 ∧ 32 ≤ dy ∧ dy ≤ 47) ∨
      (dx = 47 ∧ dy = 32))) ∨
  (v = L.ptId (b.portPt .decNZOut) ∧ s.onState = true ∧ s.shellTimer = 0 ∧
    s.shellChamber = [] ∧ s.clownGoomba = none ∧ dy = 32 ∧ 48 ≤ dx ∧ dx ≤ 79) ∨
  (s.onState = true ∧ s.shellTimer = 0 ∧ s.shellChamber = [] ∧ s.clownGoomba = none ∧
    ((dy = 48 ∧ 44 ≤ dx ∧ dx ≤ 46) ∨ (dx = 46 ∧ 32 ≤ dy ∧ dy ≤ 47) ∨
      (dx = 47 ∧ dy = 32))) ∨
  (v = L.ptId (b.portPt .pzIn) ∧ s.onState = true ∧ s.shellTimer = 0 ∧
    s.shellChamber = [] ∧ s.clownGoomba = none ∧
    dx = 32 ∧ 40 ≤ dy ∧ dy ≤ 79 ∧ (dy = 40 → smm2NormalCtrPos b ∉ s.goombas)) ∨
  (v = L.ptId (b.portPt .pzOut) ∧ s.onState = true ∧ s.shellTimer = 0 ∧
    s.shellChamber = [] ∧ s.clownGoomba = none ∧ dx = 32 ∧ 1 ≤ dy ∧ dy ≤ 39)

/-- Soundness simulation invariant for `compileToSmm2Normal style prob`. -/
@[expose] def Smm2NormalSoundInv (prob : ReachProblem ℕ IncDecNZPZLoc)
    (s : Smm2NormalState) : Prop :=
  let L := compileToPlanar prob
  ∃ (qs : List ℕ) (v : ℕ),
    qs.length = L.boxes.length ∧
    (∀ g ∈ s.goombas, ∃ b ∈ L.boxes, g = smm2NormalCtrPos b) ∧
    (∀ k, ∀ hk : k < L.boxes.length,
      s.goombas.count (smm2NormalCtrPos L.boxes[k]) = qs[k]?.getD 0) ∧
    SysReaches incDecNZPZ L.toReachProblem.system
      (L.toReachProblem.system.initConfig L.toReachProblem.start) ⟨qs, v⟩ ∧
    ((∀ b ∈ L.boxes, inBoxOpenInterior b (s.px, s.py) = false) ∧
      WireLocSound prob v (s.px, s.py) ∧
      s.onState = true ∧ s.shellTimer = 0 ∧ s.shellChamber = [] ∧ s.clownGoomba = none ∨
     ∃ b ∈ L.boxes, inBoxOpenInterior b (s.px, s.py) = true ∧
       Smm2NormalBoxState prob v s b)

theorem smm2NormalSoundInv_init (style : SmmNormalStyle)
    (prob : ReachProblem ℕ IncDecNZPZLoc) :
    Smm2NormalSoundInv prob (smm2NormalInitState (compileToSmm2Normal style prob)) := by
  let L := compileToPlanar prob
  refine ⟨L.boxes.map PlanarBox.init, L.toReachProblem.start, by dsimp [L]; simp, ?_, ?_, ?_,
    Or.inl ?_⟩
  · intro g hg
    simp only [smm2NormalInitState_eq, compileToSmm2Normal_eq] at hg
    rw [List.mem_flatMap] at hg
    rcases hg with ⟨b, hb, hrep⟩
    exact ⟨b, hb, List.eq_of_mem_replicate hrep⟩
  · intro k hk
    simp only [smm2NormalInitState_eq, compileToSmm2Normal_eq, List.getElem?_map]
    rw [List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
    exact count_flatMap_replicate_ctrPos L.boxes (compileToPlanar_boxes_nodup prob)
      (fun b₁ h₁ b₂ h₂ => smm2NormalCtrPos_eq_box h₁ h₂) k hk
  · have hinit : L.toReachProblem.system.initConfig L.toReachProblem.start =
        ⟨L.boxes.map PlanarBox.init, L.toReachProblem.start⟩ := by
      simp only [System.initConfig_eq, PlanarLayout.toReachProblem_eq]
      rw [List.map_map]; rfl
    rw [hinit]; exact Relation.ReflTransGen.refl
  · exact ⟨(wireLocSound_init prob).1, wireLocSound_init prob, rfl, rfl, rfl, rfl⟩

private theorem mem_smm2NormalBoxOffsets_of_ne_ground {dx dy : ℕ}
    (hne : smm2NormalBoxKindAt dx dy ≠ .ground) :
    (dx, dy, smm2NormalBoxKindAt dx dy) ∈ smm2NormalBoxOffsets := by
  simp only [smm2NormalBoxKindAt_eq] at hne ⊢
  cases hf : smm2NormalBoxOffsets.find? fun e => e.1 == dx && e.2.1 == dy with
  | none => rw [hf] at hne; exact absurd rfl hne
  | some e =>
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rcases e with ⟨ex, ey, etk⟩
    dsimp only at hp ⊢
    rcases hp with ⟨rfl, rfl⟩
    exact hm

theorem smm2NormalIncOffsets_of_le31 {dx dy : ℕ} (hle : dx ≤ 31)
    (hne : smm2NormalBoxKindAt dx dy ≠ .ground) :
    (dx, dy, smm2NormalBoxKindAt dx dy) ∈ smm2NormalIncOffsets := by
  have hm := mem_smm2NormalBoxOffsets_of_ne_ground hne
  simp only [smm2NormalBoxOffsets_eq, List.mem_append] at hm
  rcases hm with (h | h) | h
  · exact h
  · have := smm2NormalDecOffsets_mem h; omega
  · have := smm2NormalPzOffsets_mem h; omega

theorem smm2NormalPzOffsets_of_band {dx dy : ℕ} (h1 : 31 ≤ dx) (h2 : dx ≤ 33)
    (hne : smm2NormalBoxKindAt dx dy ≠ .ground) :
    (dx, dy, smm2NormalBoxKindAt dx dy) ∈ smm2NormalPzOffsets := by
  have hm := mem_smm2NormalBoxOffsets_of_ne_ground hne
  simp only [smm2NormalBoxOffsets_eq, List.mem_append] at hm
  rcases hm with (h | h) | h
  · have := smm2NormalIncOffsets_mem h; omega
  · have := smm2NormalDecOffsets_mem h; omega
  · exact h

theorem smm2NormalDecOffsets_of_ge43 {dx dy : ℕ} (hge : 43 ≤ dx)
    (hne : smm2NormalBoxKindAt dx dy ≠ .ground) :
    (dx, dy, smm2NormalBoxKindAt dx dy) ∈ smm2NormalDecOffsets := by
  have hm := mem_smm2NormalBoxOffsets_of_ne_ground hne
  simp only [smm2NormalBoxOffsets_eq, List.mem_append] at hm
  rcases hm with (h | h) | h
  · have := smm2NormalIncOffsets_mem h; omega
  · exact h
  · have := smm2NormalPzOffsets_mem h; omega

theorem mem_smm2NormalIncOffsets_cases {dx dy : ℕ} {tk : Smm2NormalTileKind}
    (h : (dx, dy, tk) ∈ smm2NormalIncOffsets) :
    (1 ≤ dx ∧ dx ≤ 23 ∧ dy = 32 ∧ tk = .air) ∨
    (dx = 24 ∧ dy = 32 ∧ tk = .oneWay .right) ∨
    (dx = 25 ∧ dy = 32 ∧ tk = .onOffSwitch) ∨
    (dx = 26 ∧ dy = 32 ∧ tk = .oneWay .right) ∨
    (dx = 27 ∧ dy = 32 ∧ tk = .donutBlock) ∨
    (dx = 28 ∧ dy = 32 ∧ tk = .onOffBlock false) ∨
    (dx = 29 ∧ dy = 32 ∧ tk = .air) ∨
    (dx = 30 ∧ dy = 32 ∧ tk = .air) ∨
    (dx = 30 ∧ dy = 33 ∧ tk = .oneWay .down) ∨
    (dx = 30 ∧ 34 ≤ dy ∧ dy ≤ 64 ∧ tk = .air) ∨
    (1 ≤ dx ∧ dx ≤ 29 ∧ dy = 64 ∧ tk = .air) := by
  simp only [smm2NormalIncOffsets_eq, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ((⟨k, hk, heq⟩ | hlit) | ⟨k, hk, heq⟩) | ⟨k, hk, heq⟩
  · rcases heq with ⟨rfl, rfl, rfl⟩; left; exact ⟨by omega, by omega, rfl, rfl⟩
  · rcases hlit with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · right; left; exact ⟨rfl, rfl, rfl⟩
    · right; right; left; exact ⟨rfl, rfl, rfl⟩
    · right; right; right; left; exact ⟨rfl, rfl, rfl⟩
    · right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩
    · right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩
    · right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩
    · right; right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩
    · right; right; right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩
  · rcases heq with ⟨rfl, rfl, rfl⟩; right; right; right; right; right; right; right; right;
      right; left; exact ⟨rfl, by omega, by omega, rfl⟩
  · rcases heq with ⟨rfl, rfl, rfl⟩; repeat' right
    exact ⟨by omega, by omega, rfl, rfl⟩

theorem mem_smm2NormalPzOffsets_cases {dx dy : ℕ} {tk : Smm2NormalTileKind}
    (h : (dx, dy, tk) ∈ smm2NormalPzOffsets) :
    (dx = 32 ∧ 42 ≤ dy ∧ dy ≤ 79 ∧ tk = .air) ∨
    (dx = 32 ∧ dy = 41 ∧ tk = .trackPlatform) ∨
    (dx = 32 ∧ dy = 40 ∧ tk = .air) ∨
    (dx = 32 ∧ dy = 39 ∧ tk = .oneWay .up) ∨
    (dx = 32 ∧ 1 ≤ dy ∧ dy ≤ 38 ∧ tk = .air) := by
  simp only [smm2NormalPzOffsets_eq, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (⟨k, hk, heq⟩ | hlit) | ⟨k, hk, heq⟩
  · rcases heq with ⟨rfl, rfl, rfl⟩; left; exact ⟨rfl, by omega, by omega, rfl⟩
  · rcases hlit with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · right; left; exact ⟨rfl, rfl, rfl⟩
    · right; right; left; exact ⟨rfl, rfl, rfl⟩
    · right; right; right; left; exact ⟨rfl, rfl, rfl⟩
  · rcases heq with ⟨rfl, rfl, rfl⟩; right; right; right; right
    exact ⟨rfl, by omega, by omega, rfl⟩

theorem mem_smm2NormalDecOffsets_cases {dx dy : ℕ} {tk : Smm2NormalTileKind}
    (h : (dx, dy, tk) ∈ smm2NormalDecOffsets) :
    (44 ≤ dx ∧ dx ≤ 79 ∧ dy = 64 ∧ tk = .air) ∨
    (dx = 44 ∧ 50 ≤ dy ∧ dy ≤ 63 ∧ tk = .air) ∨
    (dx = 44 ∧ dy = 49 ∧ tk = .oneWay .up) ∨
    (dx = 44 ∧ dy = 48 ∧ tk = .pSwitchTrigger) ∨
    (dx = 44 ∧ dy = 47 ∧ tk = .pBlock false) ∨
    (dx = 45 ∧ dy = 48 ∧ tk = .oneWay .right) ∨
    (dx = 46 ∧ 32 ≤ dy ∧ dy ≤ 48 ∧ tk = .air) ∨
    (dx = 47 ∧ dy = 32 ∧ tk = .air) ∨
    (dx = 48 ∧ dy = 32 ∧ tk = .air) ∨
    (dx = 48 ∧ dy = 33 ∧ tk = .air) ∨
    (dx = 48 ∧ dy = 34 ∧ tk = .spike) ∨
    (dx = 49 ∧ dy = 32 ∧ tk = .air) ∨
    (dx = 50 ∧ dy = 32 ∧ tk = .oneWay .right) ∨
    (51 ≤ dx ∧ dx ≤ 79 ∧ dy = 32 ∧ tk = .air) := by
  simp only [smm2NormalDecOffsets_eq, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ((((⟨k, hk, heq⟩ | ⟨k, hk, heq⟩) | h1) | ⟨k, hk, heq⟩) | h2) | ⟨k, hk, heq⟩
  · rcases heq with ⟨rfl, rfl, rfl⟩; left; exact ⟨by omega, by omega, rfl, rfl⟩
  · rcases heq with ⟨rfl, rfl, rfl⟩; right; left; exact ⟨rfl, by omega, by omega, rfl⟩
  · rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · right; right; left; exact ⟨rfl, rfl, rfl⟩
    · right; right; right; left; exact ⟨rfl, rfl, rfl⟩
    · right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩
    · right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩
  · rcases heq with ⟨rfl, rfl, rfl⟩; right; right; right; right; right; right; left
    exact ⟨rfl, by omega, by omega, rfl⟩
  · rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · right; right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩
    · right; right; right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩
    · right; right; right; right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩
    · right; right; right; right; right; right; right; right; right; right; left
      exact ⟨rfl, rfl, rfl⟩
    · right; right; right; right; right; right; right; right; right; right; right; left
      exact ⟨rfl, rfl, rfl⟩
    · right; right; right; right; right; right; right; right; right; right; right; right; left
      exact ⟨rfl, rfl, rfl⟩
  · rcases heq with ⟨rfl, rfl, rfl⟩; repeat' right
    exact ⟨by omega, by omega, rfl, rfl⟩

private theorem onSegBool_adj_endpoint_mem2 {a b pt q : ℕ × ℕ}
    (hs : onSegBool a b pt = true) (hadj : smmAdj pt (smmPtCoord q) = true) :
    onSegBool a b (smmPtCoord q) = true := by
  rw [smmAdj_eq_true] at hadj
  rw [onSegBool_eq_true] at hs ⊢
  simp only [smmPtCoord_eq, smmScale_eq] at hadj ⊢
  refine ⟨hs.1, ?_⟩
  rcases hs.2 with ⟨hx, hpx, hmin, hmax⟩ | ⟨hy, hpy, hmin, hmax⟩
  · have hq : (q.1 = a.1 ∧ q.2 = a.2) ∨ (q.1 = b.1 ∧ q.2 = b.2) := by
      rcases hadj with h | h | h | h <;> omega
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨hx, by omega, by omega, by omega⟩
    · left; exact ⟨hx, by omega, by omega, by omega⟩
  · have hq : (q.1 = a.1 ∧ q.2 = a.2) ∨ (q.1 = b.1 ∧ q.2 = b.2) := by
      rcases hadj with h | h | h | h <;> omega
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; exact ⟨hy, by omega, by omega, by omega⟩
    · right; exact ⟨hy, by omega, by omega, by omega⟩

private theorem wire_adj_ptCoord_onWire2 {w : List (ℕ × ℕ)} {pt q : ℕ × ℕ}
    (hon : onWireBool w pt = true) (hadj : smmAdj pt (smmPtCoord q) = true) :
    onWireBool w (smmPtCoord q) = true := by
  simp only [onWireBool_eq] at hon ⊢
  simp only [List.any_eq_true, List.mem_range] at hon ⊢
  rcases hon with ⟨i, hi, hseg⟩
  cases h1 : w[i]? with
  | none => rw [h1] at hseg; cases hseg
  | some a =>
    cases h2 : w[i + 1]? with
    | none => rw [h1, h2] at hseg; cases hseg
    | some b =>
      rw [h1, h2] at hseg
      exact ⟨i, hi, by rw [h1, h2]; exact onSegBool_adj_endpoint_mem2 hseg hadj⟩

private theorem wireLocSound_adj_outside_onWire2 {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {v : ℕ} {pt pt' : ℕ × ℕ}
    (hws : WireLocSound prob v pt) (hadj : smmAdj pt pt' = true)
    (hout : ∀ b ∈ (compileToPlanar prob).boxes, inBoxOpenInterior b pt' = false)
    (hng : smm2NormalTileAt (compileToSmm2Normal style prob) pt' ≠ .ground) :
    ∃ w ∈ (compileToPlanar prob).wires, onWireBool w pt' = true := by
  rcases smm2NormalTileAt_not_ground_cases (style := style) hng with
    ⟨b, hb, e, he, hpt'⟩ | hrest
  · exfalso
    have hopen := smm2NormalBoxTiles_inOpen (b := b)
      (t := ⟨(smmBoxOrigin b).1 + e.1, (smmBoxOrigin b).2 + e.2.1, e.2.2⟩)
      (by simp only [smm2NormalBoxTiles_eq]; exact List.mem_map.2 ⟨e, he, rfl⟩)
    rw [← (Prod.mk.inj hpt').1, ← (Prod.mk.inj hpt').2, hout b hb] at hopen
    cases hopen
  · have hq_case : ∀ q, pt' = smmPtCoord q →
        ∃ w ∈ (compileToPlanar prob).wires, onWireBool w pt' = true := fun q hq => by
      subst hq
      rcases hws.2 with ⟨p, _, rfl, _⟩ | ⟨w, hw, _, _, _, hon, _⟩
      · rw [smmAdj_eq_true] at hadj; simp only [smmPtCoord_eq, smmScale_eq] at hadj; omega
      · exact ⟨w, hw, wire_adj_ptCoord_onWire2 hon hadj⟩
    rcases hrest with rfl | rfl | ⟨b, _, _, rfl⟩ | hw
    · exact hq_case _ rfl
    · exact hq_case _ rfl
    · exact hq_case _ rfl
    · exact hw

private theorem smm2NormalBoxKindAt_border_cases {dx dy : ℕ}
    (h1 : 1 ≤ dx) (h2 : dx ≤ 79) (h3 : 1 ≤ dy) (h4 : dy ≤ 79)
    (hb : dx = 1 ∨ dx = 79 ∨ dy = 1 ∨ dy = 79)
    (hng : smm2NormalBoxKindAt dx dy ≠ .ground) :
    (dx = 1 ∧ dy = 32) ∨ (dx = 1 ∧ dy = 64) ∨ (dx = 79 ∧ dy = 64) ∨
    (dx = 79 ∧ dy = 32) ∨ (dx = 32 ∧ dy = 79) ∨ (dx = 32 ∧ dy = 1) := by
  have hm := mem_smm2NormalBoxOffsets_of_ne_ground hng
  simp only [smm2NormalBoxOffsets_eq, List.mem_append] at hm
  rcases hm with (h | h) | h
  · have := mem_smm2NormalIncOffsets_cases h
    rcases this with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
      rcases hb with rfl | rfl | rfl | rfl <;> omega
  · have := mem_smm2NormalDecOffsets_cases h
    rcases this with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
      rcases hb with rfl | rfl | rfl | rfl <;> omega
  · have := mem_smm2NormalPzOffsets_cases h
    rcases this with h' | h' | h' | h' | h' <;>
      rcases hb with rfl | rfl | rfl | rfl <;> omega

theorem smm2NormalStepDecFn_none_outside {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {gs : List (ℕ × ℕ)} {px py nx ny : ℕ}
    (hout : ∀ b ∈ (compileToPlanar prob).boxes, inBoxOpenInterior b (px, py) = false)
    (hadj : smmAdj (px, py) (nx, ny) = true) :
    smm2NormalStepDecFn (compileToSmm2Normal style prob).decChambers gs none py nx ny =
      (gs, none) := by
  simp only [smm2NormalStepDecFn_eq]
  have hf : ((compileToSmm2Normal style prob).decChambers.find? fun d =>
      d.hx == nx && d.hy == ny && py == ny + 1) = none := by
    rw [List.find?_eq_none]
    intro d hd hpred
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    simp only [compileToSmm2Normal_eq] at hd; rw [List.mem_map] at hd
    rcases hd with ⟨b, hb, rfl⟩
    have ho := hout b hb
    rw [inBoxOpenInterior_eq_false] at ho
    rw [smmAdj_eq_true] at hadj
    apply ho
    simp only [smmBoxOrigin_eq, smmScale_eq] at hpred
    rcases hadj with h | h | h | h <;> omega
  rw [hf]; simp

theorem smm2NormalStepDecFn_none_at {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {gs : List (ℕ × ℕ)} {py nx ny : ℕ}
    (hout' : ∀ b ∈ (compileToPlanar prob).boxes, inBoxOpenInterior b (nx, ny) = false) :
    smm2NormalStepDecFn (compileToSmm2Normal style prob).decChambers gs none py nx ny =
      (gs, none) := by
  simp only [smm2NormalStepDecFn_eq]
  have hf : ((compileToSmm2Normal style prob).decChambers.find? fun d =>
      d.hx == nx && d.hy == ny && py == ny + 1) = none := by
    rw [List.find?_eq_none]
    intro d hd hpred
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    simp only [compileToSmm2Normal_eq] at hd; rw [List.mem_map] at hd
    rcases hd with ⟨b, hb, rfl⟩
    have ho := hout' b hb
    rw [inBoxOpenInterior_eq_false] at ho
    apply ho
    simp only [smmBoxOrigin_eq, smmScale_eq] at hpred
    omega
  rw [hf]; simp

theorem smm2NormalStepBool_unpack {lvl : Smm2NormalLevel} {s s' : Smm2NormalState}
    (hst : smm2NormalStepBool lvl s s' = true) :
    smmAdj (s.px, s.py) (s'.px, s'.py) = true ∧
    s'.px < lvl.width ∧ s'.py < lvl.height ∧
    smm2NormalTileSolid s.onState (smm2NormalTileAt lvl (s'.px, s'.py)) = false ∧
    smm2NormalTileAt lvl (s'.px, s'.py) ≠ .spike ∧
    ((smm2NormalTileAt lvl (s'.px, s'.py) = .semisolid ∨
      smm2NormalTileAt lvl (s'.px, s'.py) = .trackPlatform) → s'.py ≠ s.py + 1) ∧
    smm2NormalOneWayOk (smm2NormalTileAt lvl (s.px, s.py)) s.px s.py s'.px s'.py = true ∧
    smm2NormalOneWayOk (smm2NormalTileAt lvl (s'.px, s'.py)) s.px s.py s'.px s'.py = true ∧
    (s'.px, s'.py) ∉ s.goombas ∧
    ((smm2NormalTileAt lvl (s'.px, s'.py + 1) = .spike ∨
      (smm2NormalTileAt lvl (s'.px, s'.py + 1) = .air ∧
        smm2NormalTileAt lvl (s'.px, s'.py + 2) = .spike)) →
      s.clownGoomba = some (s'.px, s'.py + 1)) ∧
    (let decRes := smm2NormalStepDecFn lvl.decChambers s.goombas s.clownGoomba s.py s'.px s'.py
     let incRes := smm2NormalStepIncFn lvl.incChambers (smm2NormalTileAt lvl (s'.px, s'.py))
       s.onState s.shellTimer s.shellChamber decRes.1 s'.px s'.py
     s'.goombas = incRes.2.2.2 ∧ s'.onState = incRes.1 ∧
     s'.shellTimer = incRes.2.1 ∧ s'.shellChamber = incRes.2.2.1 ∧
     s'.clownGoomba = decRes.2) := by
  rw [smm2NormalStepBool_eq] at hst
  rw [List.any_eq_true] at hst
  rcases hst with ⟨n, _, hcand⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, and_assoc] at hcand
  rcases hcand with ⟨hadj, hbd1, hbd2, hsol, hns, hsemi, how1, how2, hng, hspks,
    hpx, hpy, hgs, hon, hst', hsch, hcg⟩
  rw [← hpx] at hbd1
  rw [← hpy] at hbd2
  rw [← hpx, ← hpy] at hadj hsol hns hsemi how1 how2 hng hspks
  refine ⟨hadj, hbd1, hbd2, hsol, hns, ?_, how1, how2, hng, ?_, ?_⟩
  · intro h; rcases hsemi with hno | hne <;> [exact absurd h hno; exact hne]
  · intro h; rcases hspks with hno | hok <;> [exact absurd h hno; exact hok]
  · rw [hpx, hpy]; exact ⟨hgs, hon, hst', hsch, hcg⟩

theorem smm2NormalSound_outside_step {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ} {v : ℕ} {s s' : Smm2NormalState}
    (hqlen : qs.length = (compileToPlanar prob).boxes.length)
    (hcnt : ∀ k, ∀ hk : k < (compileToPlanar prob).boxes.length,
      s.goombas.count (smm2NormalCtrPos (compileToPlanar prob).boxes[k]) = qs[k]?.getD 0)
    (hg_boxes : ∀ g ∈ s.goombas, ∃ b ∈ (compileToPlanar prob).boxes, g = smm2NormalCtrPos b)
    (hreach : SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system
      ((compileToPlanar prob).toReachProblem.system.initConfig
        (compileToPlanar prob).toReachProblem.start) ⟨qs, v⟩)
    (hout : ∀ b ∈ (compileToPlanar prob).boxes, inBoxOpenInterior b (s.px, s.py) = false)
    (hws : WireLocSound prob v (s.px, s.py))
    (hon : s.onState = true) (hshT : s.shellTimer = 0)
    (hshCh : s.shellChamber = []) (hcg : s.clownGoomba = none)
    (hst : smm2NormalStepBool (compileToSmm2Normal style prob) s s' = true) :
    Smm2NormalSoundInv prob s' := by
  let L := compileToPlanar prob
  obtain ⟨hadj, _, _, hsol, _, _, _, _, _, _, hres⟩ := smm2NormalStepBool_unpack hst
  rw [hon, hshT, hshCh, hcg] at hres
  have hdec := smm2NormalStepDecFn_none_outside (style := style) (prob := prob)
    (gs := s.goombas) (nx := s'.px) (ny := s'.py) hout hadj
  rw [hdec] at hres
  dsimp only at hres
  have hng' : smm2NormalTileAt (compileToSmm2Normal style prob) (s'.px, s'.py) ≠ .ground :=
    fun heq => by rw [heq, smm2NormalTileSolid_eq] at hsol; cases hsol
  have hnsw : smm2NormalTileAt (compileToSmm2Normal style prob) (s'.px, s'.py) ≠ .onOffSwitch := by
    intro hp
    obtain ⟨b, hb, e, _, hpt', _, hcore⟩ := smm2NormalTileAt_nonAir_nonGround_core (style := style)
      (by rw [hp]; intro h; cases h) hng'
    have ho := hout b hb
    rw [inBoxOpenInterior_eq_false] at ho
    rw [smmAdj_eq_true] at hadj
    have hpt1 := (Prod.mk.inj hpt').1
    have hpt2 := (Prod.mk.inj hpt').2
    simp only [smmBoxOrigin_eq, smmScale_eq] at hpt1 hpt2
    apply ho; omega
  have hinc0 : smm2NormalStepIncFn (compileToSmm2Normal style prob).incChambers
      (smm2NormalTileAt (compileToSmm2Normal style prob) (s'.px, s'.py))
      true 0 [] s.goombas s'.px s'.py = (true, 0, [], s.goombas) := by
    simp only [smm2NormalStepIncFn_eq]
    have hnb : (smm2NormalTileAt (compileToSmm2Normal style prob) (s'.px, s'.py) ==
        .onOffSwitch) = false := by
      rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]; exact hnsw
    simp [hnb]
  rw [hinc0] at hres
  rcases hres with ⟨hgs', hon', hshT', hshCh', hcg'⟩
  have hgs_eq : s'.goombas = s.goombas := hgs'
  have hg_boxes' : ∀ g ∈ s'.goombas, ∃ b ∈ L.boxes, g = smm2NormalCtrPos b := hgs_eq ▸ hg_boxes
  have hcnt' : ∀ k, ∀ hk : k < L.boxes.length,
      s'.goombas.count (smm2NormalCtrPos L.boxes[k]) = qs[k]?.getD 0 := fun k hk => by
    rw [hgs_eq]; exact hcnt k hk
  by_cases hout' : ∀ b ∈ L.boxes, inBoxOpenInterior b (s'.px, s'.py) = false
  · obtain ⟨w, hw, hon_w⟩ := wireLocSound_adj_outside_onWire2 (style := style) hws hadj hout' hng'
    obtain ⟨v', hre', hws'⟩ := wireLocSound_step (qs := qs) hws hadj hout' ⟨w, hw, hon_w⟩
    exact ⟨qs, v', hqlen, hg_boxes', hcnt', Relation.ReflTransGen.trans hreach hre',
      Or.inl ⟨hout', hws', hon', hshT', hshCh', hcg'⟩⟩
  · by_cases hnone : ∃ b ∈ L.boxes, inBoxOpenInterior b (s'.px, s'.py) = true
    · rcases hnone with ⟨b, hb, hopen_b⟩
      have hopen_b_true : inBoxOpenInterior b (s'.px, s'.py) = true := hopen_b
      let o := smmBoxOrigin b
      have ho_s := hout b hb
      rw [inBoxOpenInterior_eq_false] at ho_s
      rw [inBoxOpenInterior_eq, decide_eq_true_eq] at hopen_b
      rw [smmAdj_eq_true] at hadj
      simp only [smmScale_eq] at ho_s hopen_b
      let dx := s'.px - o.1
      let dy := s'.py - o.2
      have hdx1 : 1 ≤ dx := by simp only [dx, o, smmBoxOrigin_eq, smmScale_eq]; omega
      have hdx2 : dx ≤ 79 := by simp only [dx, o, smmBoxOrigin_eq, smmScale_eq]; omega
      have hdy1 : 1 ≤ dy := by simp only [dy, o, smmBoxOrigin_eq, smmScale_eq]; omega
      have hdy2 : dy ≤ 79 := by simp only [dy, o, smmBoxOrigin_eq, smmScale_eq]; omega
      have hsx : s'.px = o.1 + dx := by simp only [dx, o, smmBoxOrigin_eq, smmScale_eq]; omega
      have hsy : s'.py = o.2 + dy := by simp only [dy, o, smmBoxOrigin_eq, smmScale_eq]; omega
      have hborder : dx = 1 ∨ dx = 79 ∨ dy = 1 ∨ dy = 79 := by
        simp only [dx, dy, o, smmBoxOrigin_eq, smmScale_eq]; omega
      have hkind_ng : smm2NormalBoxKindAt dx dy ≠ .ground := by
        rw [← smm2NormalTileAt_box_eq (style := style) hb hdx1 hdx2 hdy1 hdy2, ← hsx, ← hsy]
        exact hng'
      have hports := smm2NormalBoxKindAt_border_cases hdx1 hdx2 hdy1 hdy2 hborder hkind_ng
      have enter_case : ∀ loc : IncDecNZPZLoc, (s.px, s.py) = smmPtCoord (b.portPt loc) →
          Smm2NormalBoxState prob (L.ptId (b.portPt loc)) s' b → Smm2NormalSoundInv prob s' := by
        intro loc hport hbox_st
        have hws_p : WireLocSound prob v (smmPtCoord (b.portPt loc)) := hport ▸ hws
        have hre' := wireLocSound_enterPort (qs := qs) hb loc hws_p
        exact ⟨qs, L.ptId (b.portPt loc), hqlen, hg_boxes', hcnt',
          Relation.ReflTransGen.trans hreach hre', Or.inr ⟨b, hb, hopen_b_true, hbox_st⟩⟩
      simp only [dx, dy, o, smmBoxOrigin_eq, smmScale_eq] at hports hsx hsy
      rcases hports with ⟨hdxv, hdyv⟩ | ⟨hdxv, hdyv⟩ | ⟨hdxv, hdyv⟩ | ⟨hdxv, hdyv⟩ |
          ⟨hdxv, hdyv⟩ | ⟨hdxv, hdyv⟩
      · refine enter_case .incIn ?_ ?_
        · simp only [PlanarBox.portPt_eq, smmPtCoord_eq, smmScale_eq]; ext <;> omega
        · left; refine ⟨rfl, hcg', Or.inl ⟨?_, ?_, ?_, hon', hshT', hshCh'⟩⟩ <;>
            (simp only [smmBoxOrigin_eq, smmScale_eq]; omega)
      · refine enter_case .incOut ?_ ?_
        · simp only [PlanarBox.portPt_eq, smmPtCoord_eq, smmScale_eq]; ext <;> omega
        · right; left; refine ⟨rfl, hon', hshT', hshCh', hcg', Or.inr (Or.inr ⟨?_, ?_, ?_⟩)⟩ <;>
            (simp only [smmBoxOrigin_eq, smmScale_eq]; omega)
      · refine enter_case .decNZIn ?_ ?_
        · simp only [PlanarBox.portPt_eq, smmPtCoord_eq, smmScale_eq]; ext <;> omega
        · right; right; left; refine ⟨rfl, hon', hshT', hshCh', hcg', Or.inl ⟨?_, ?_, ?_⟩⟩ <;>
            (simp only [smmBoxOrigin_eq, smmScale_eq]; omega)
      · refine enter_case .decNZOut ?_ ?_
        · simp only [PlanarBox.portPt_eq, smmPtCoord_eq, smmScale_eq]; ext <;> omega
        · right; right; right; right; left
          refine ⟨rfl, hon', hshT', hshCh', hcg', ?_, ?_, ?_⟩ <;>
            (simp only [smmBoxOrigin_eq, smmScale_eq]; omega)
      · refine enter_case .pzIn ?_ ?_
        · simp only [PlanarBox.portPt_eq, smmPtCoord_eq, smmScale_eq]; ext <;> omega
        · right; right; right; right; right; right; left
          refine ⟨rfl, hon', hshT', hshCh', hcg', ?_, ?_, ?_, fun hbad => ?_⟩
          · simp only [smmBoxOrigin_eq, smmScale_eq]; omega
          · simp only [smmBoxOrigin_eq, smmScale_eq]; omega
          · simp only [smmBoxOrigin_eq, smmScale_eq]; omega
          · simp only [smmBoxOrigin_eq, smmScale_eq] at hbad; omega
      · refine enter_case .pzOut ?_ ?_
        · simp only [PlanarBox.portPt_eq, smmPtCoord_eq, smmScale_eq]; ext <;> omega
        · right; right; right; right; right; right; right
          refine ⟨rfl, hon', hshT', hshCh', hcg', ?_, ?_, ?_⟩ <;>
            (simp only [smmBoxOrigin_eq, smmScale_eq]; omega)
    · exfalso
      apply hout'
      intro b hb
      cases h : inBoxOpenInterior b (s'.px, s'.py)
      · rfl
      · exact absurd ⟨b, hb, h⟩ hnone

theorem smm2Normal_inside_zero_dec {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {b : PlanarBox}
    (hb : b ∈ (compileToPlanar prob).boxes) (gs : List (ℕ × ℕ)) (hx hy py' : ℕ)
    (hcond : hx ≠ 44 ∨ hy ≠ 48 ∨ py' ≠ (smmBoxOrigin b).2 + 49)
    (h1 : 1 ≤ hx) (h2 : hx ≤ 79) (h3 : 1 ≤ hy) (h4 : hy ≤ 79) :
    smm2NormalStepDecFn (compileToSmm2Normal style prob).decChambers gs none py'
      ((smmBoxOrigin b).1 + hx) ((smmBoxOrigin b).2 + hy) = (gs, none) := by
  simp only [smm2NormalStepDecFn_eq]
  have hcond' : hx ≠ 44 ∨ hy ≠ 48 ∨ py' ≠ (smmBoxOrigin b).2 + hy + 1 := by
    by_cases hx44 : hx = 44
    · by_cases hy48 : hy = 48
      · exact Or.inr (Or.inr (by subst hx44 hy48; rcases hcond with h | h | h <;> omega))
      · exact Or.inr (Or.inl hy48)
    · exact Or.inl hx44
  rw [smm2Normal_dec_none (style := style) hb hx hy py' hcond' h1 h2 h3 h4]; simp

theorem smm2Normal_inside_zero_inc (ics : List Smm2NormalIncChamber)
    (tk : Smm2NormalTileKind) (onSt : Bool) (gs0 : List (ℕ × ℕ)) (nx ny : ℕ)
    (hnt : tk ≠ .onOffSwitch) :
    smm2NormalStepIncFn ics tk onSt 0 [] gs0 nx ny = (onSt, 0, [], gs0) := by
  simp only [smm2NormalStepIncFn_eq]
  have hnb : (tk == .onOffSwitch) = false := by
    rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]; exact hnt
  simp [hnb]

theorem smm2Normal_inside_exit_case {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ} {v : ℕ} {s s' : Smm2NormalState}
    {b : PlanarBox} (hb : b ∈ (compileToPlanar prob).boxes)
    (hqlen : qs.length = (compileToPlanar prob).boxes.length)
    (hcnt : ∀ k, ∀ hk : k < (compileToPlanar prob).boxes.length,
      s.goombas.count (smm2NormalCtrPos (compileToPlanar prob).boxes[k]) = qs[k]?.getD 0)
    (hg_boxes : ∀ g ∈ s.goombas, ∃ b ∈ (compileToPlanar prob).boxes, g = smm2NormalCtrPos b)
    (hreach : SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system
      ((compileToPlanar prob).toReachProblem.system.initConfig
        (compileToPlanar prob).toReachProblem.start) ⟨qs, v⟩)
    (hst : smm2NormalStepBool (compileToSmm2Normal style prob) s s' = true)
    (loc : IncDecNZPZLoc) (hv : v = (compileToPlanar prob).ptId (b.portPt loc))
    (hpt' : (s'.px, s'.py) = smmPtCoord (b.portPt loc))
    (hon : s.onState = true) (hshT : s.shellTimer = 0)
    (hshCh : s.shellChamber = []) (hcg : s.clownGoomba = none) :
    Smm2NormalSoundInv prob s' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hres⟩ := smm2NormalStepBool_unpack hst
  have hpt1 : s'.px = (smmPtCoord (b.portPt loc)).1 := congrArg Prod.fst hpt'
  have hpt2 : s'.py = (smmPtCoord (b.portPt loc)).2 := congrArg Prod.snd hpt'
  dsimp only at hres
  rw [hpt1, hpt2, hon, hshT, hshCh, hcg] at hres
  have hdec := smm2NormalStepDecFn_none_at (style := style) (prob := prob)
    (gs := s.goombas) (py := s.py) (nx := (smmPtCoord (b.portPt loc)).1)
    (ny := (smmPtCoord (b.portPt loc)).2) (wireLocSound_of_port hb loc).1
  have hair_p := smm2NormalTileAt_air_port (style := style) hb loc
  rw [hdec, hair_p,
    smm2Normal_inside_zero_inc _ .air true s.goombas _ _ (by intro h; cases h)] at hres
  rcases hres with ⟨hgs', hon', hshT', hshCh', hcg'⟩
  have hws' : WireLocSound prob ((compileToPlanar prob).ptId (b.portPt loc)) (s'.px, s'.py) :=
    hpt' ▸ wireLocSound_of_port hb loc (prob := prob)
  refine ⟨qs, v, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
    hreach, Or.inl ⟨hws'.1, hv ▸ hws', hon', hshT', hshCh', hcg'⟩⟩

theorem smm2Normal_inside_plain {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {b : PlanarBox} {s s' : Smm2NormalState}
    (hb : b ∈ (compileToPlanar prob).boxes)
    (hst : smm2NormalStepBool (compileToSmm2Normal style prob) s s' = true)
    {dy : ℕ} (hsy : s.py = (smmBoxOrigin b).2 + dy) (dx' dy' : ℕ)
    (h1 : 1 ≤ dx') (h2 : dx' ≤ 79) (h3 : 1 ≤ dy') (h4 : dy' ≤ 79)
    (hpx' : s'.px = (smmBoxOrigin b).1 + dx') (hpy' : s'.py = (smmBoxOrigin b).2 + dy')
    (hnt : smm2NormalBoxKindAt dx' dy' ≠ .onOffSwitch)
    (hon : s.onState = true) (hshT : s.shellTimer = 0)
    (hshCh : s.shellChamber = []) (hcg : s.clownGoomba = none)
    (hcond : dx' ≠ 44 ∨ dy' ≠ 48 ∨ dy ≠ 49) :
    s'.goombas = s.goombas ∧ s'.onState = true ∧ s'.shellTimer = 0 ∧
      s'.shellChamber = [] ∧ s'.clownGoomba = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hres⟩ := smm2NormalStepBool_unpack hst
  dsimp only at hres
  rw [hpx', hpy', hon, hshT, hshCh, hcg] at hres
  rw [smm2NormalTileAt_box_eq hb h1 h2 h3 h4] at hres
  have hcond' : dx' ≠ 44 ∨ dy' ≠ 48 ∨ s.py ≠ (smmBoxOrigin b).2 + 49 := by
    rcases hcond with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by omega))
  rw [smm2Normal_inside_zero_dec (style := style) hb s.goombas dx' dy' s.py
    hcond' h1 h2 h3 h4] at hres
  rw [smm2Normal_inside_zero_inc _ (smm2NormalBoxKindAt dx' dy') true s.goombas
    ((smmBoxOrigin b).1 + dx') ((smmBoxOrigin b).2 + dy') hnt] at hres
  exact hres

theorem smm2NormalSound_inside_inc_pre_t0 {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ} {v : ℕ} {s s' : Smm2NormalState}
    {b : PlanarBox} (hb : b ∈ (compileToPlanar prob).boxes)
    (hin : inBoxOpenInterior b (s.px, s.py) = true)
    (hv : v = (compileToPlanar prob).ptId (b.portPt .incIn))
    (hcg : s.clownGoomba = none)
    (hdy_in : s.py - (smmBoxOrigin b).2 = 32)
    (hdx_l : 1 ≤ s.px - (smmBoxOrigin b).1)
    (hdx_r : s.px - (smmBoxOrigin b).1 ≤ 24)
    (hon : s.onState = true) (hshT : s.shellTimer = 0) (hshCh : s.shellChamber = [])
    (hqlen : qs.length = (compileToPlanar prob).boxes.length)
    (hcnt : ∀ k, ∀ hk : k < (compileToPlanar prob).boxes.length,
      s.goombas.count (smm2NormalCtrPos (compileToPlanar prob).boxes[k]) = qs[k]?.getD 0)
    (hg_boxes : ∀ g ∈ s.goombas, ∃ b ∈ (compileToPlanar prob).boxes, g = smm2NormalCtrPos b)
    (hreach : SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system
      ((compileToPlanar prob).toReachProblem.system.initConfig
        (compileToPlanar prob).toReachProblem.start) ⟨qs, v⟩)
    (hst : smm2NormalStepBool (compileToSmm2Normal style prob) s s' = true) :
    Smm2NormalSoundInv prob s' := by
  let L := compileToPlanar prob
  let lvl := compileToSmm2Normal style prob
  obtain ⟨hadj, _, _, hsol, hns, hsemi, how1, how2, hng, hspks, hres⟩ :=
    smm2NormalStepBool_unpack hst
  obtain ⟨dx, dy, hdx1, hdx2, hdy1, hdy2, hsx, hsy, hdx_eq, hdy_eq⟩ := inBoxOpenInterior_coords hin
  rw [hdy_eq] at hdy_in; rw [hdx_eq] at hdx_l hdx_r
  have hng_s' : smm2NormalTileAt lvl (s'.px, s'.py) ≠ .ground := fun h => by
    rw [h, smm2NormalTileSolid_eq] at hsol; cases hsol
  by_cases ho' : inBoxOpenInterior b (s'.px, s'.py) = true
  · obtain ⟨dx', dy', h1, h2, h3, h4, hpx', hpy', hdx'_eq, hdy'_eq⟩ := inBoxOpenInterior_coords ho'
    have hadj' : (dx + 1 = dx' ∧ dy = dy') ∨ (dx' + 1 = dx ∧ dy = dy') ∨
        (dx = dx' ∧ dy + 1 = dy') ∨ (dx = dx' ∧ dy' + 1 = dy) := by
      rw [smmAdj_eq_true, hsx, hsy, hpx', hpy'] at hadj; omega
    have hkng : smm2NormalBoxKindAt dx' dy' ≠ .ground := by
      rw [← smm2NormalTileAt_box_eq (style := style) hb h1 h2 h3 h4, ← hpx', ← hpy']; exact hng_s'
    have hle31 : dx' ≤ 31 := by rcases hadj' with ha | ha | ha | ha <;> omega
    have hm := mem_smm2NormalIncOffsets_cases (smm2NormalIncOffsets_of_le31 hle31 hkng)
    rcases hm with ⟨ha1, ha2, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ |
        h | h | h | h | h | h | h | h
    · by_cases hdx24 : dx = 24
      · subst hdx24
        have hk24 : smm2NormalBoxKindAt 24 32 = .oneWay .right :=
          smm2NormalBoxKindAt_of_mem (by simp [smm2NormalBoxOffsets_eq, smm2NormalIncOffsets_eq])
        have hcur : smm2NormalTileAt lvl (s.px, s.py) = .oneWay .right := by
          rw [hsx, hsy, hdy_in, smm2NormalTileAt_box_eq hb hdx1 hdx2 (by omega) (by omega), hk24]
        rw [hcur] at how1; simp only [smm2NormalOneWayOk_eq, oneWayAllows_eq] at how1
        rw [decide_eq_true_eq] at how1; omega
      · have hmem_air : (dx', 32, Smm2NormalTileKind.air) ∈ smm2NormalBoxOffsets := by
          simp only [smm2NormalBoxOffsets_eq, List.mem_append, smm2NormalIncOffsets_eq,
            List.mem_map,
            List.mem_range]
          left; left; left; left; left
          exact ⟨dx' - 1, by omega, by ext <;> simp; omega⟩
        obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm2Normal_inside_plain (style := style) hb
          hst hsy dx' 32 h1 h2 h3 h4 hpx' hpy'
          (by rw [smm2NormalBoxKindAt_air_of_mem hmem_air]; intro h; cases h)
          hon hshT hshCh hcg (by left; omega)
        refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
          hreach, Or.inr ⟨b, hb, ho', Or.inl ⟨hv, hcg', Or.inl ⟨hdy'_eq,
            by rw [hdx'_eq]; omega, by rw [hdx'_eq]; omega, hon', hshT', hshCh'⟩⟩⟩⟩
    · have hk24 : smm2NormalBoxKindAt 24 32 = .oneWay .right :=
        smm2NormalBoxKindAt_of_mem (by simp [smm2NormalBoxOffsets_eq, smm2NormalIncOffsets_eq])
      obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm2Normal_inside_plain (style := style) hb
        hst hsy 24 32 h1 h2 h3 h4 hpx' hpy' (by rw [hk24]; intro h; cases h)
        hon hshT hshCh hcg (by left; omega)
      refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
        hreach, Or.inr ⟨b, hb, ho', Or.inl ⟨hv, hcg', Or.inl ⟨hdy'_eq,
          by rw [hdx'_eq]; omega, by rw [hdx'_eq], hon', hshT', hshCh'⟩⟩⟩⟩
    · have hdx24 : dx = 24 := by rcases hadj' with ha | ha | ha | ha <;> omega
      dsimp only at hres
      rw [hpx', hpy', hon, hshT, hshCh, hcg] at hres
      have hk25 : smm2NormalBoxKindAt 25 32 = .onOffSwitch :=
        smm2NormalBoxKindAt_of_mem (by simp [smm2NormalBoxOffsets_eq, smm2NormalIncOffsets_eq])
      have htk25 : smm2NormalTileAt lvl ((smmBoxOrigin b).1 + 25, (smmBoxOrigin b).2 + 32) =
          .onOffSwitch := by
        rw [smm2NormalTileAt_box_eq hb h1 h2 h3 h4, hk25]
      rw [htk25, smm2Normal_inside_zero_dec (style := style) hb s.goombas 25 32 s.py
        (by left; omega) h1 h2 h3 h4] at hres
      have hfilter : ((compileToSmm2Normal style prob).incChambers.filter fun c =>
          smmInScreen ((smmBoxOrigin b).1 + 25) ((smmBoxOrigin b).2 + 32) c.cx c.cy) =
          [⟨(smmBoxOrigin b).1 + 25, (smmBoxOrigin b).2 + 36,
            (smmBoxOrigin b).1 + 32, (smmBoxOrigin b).2 + 40⟩] := by
        simp only [compileToSmm2Normal_eq]
        have hnod_ic : (L.boxes.map fun bx =>
            let ox := smmBoxOrigin bx
            Smm2NormalIncChamber.mk (ox.1 + 25) (ox.2 + 36) (ox.1 + 32) (ox.2 + 40)).Nodup := by
          rw [List.nodup_map_iff_inj_on (compileToPlanar_boxes_nodup prob)]
          intro b₁ hb₁ b₂ hb₂ heq
          exact smmBoxOrigin_eq_box hb₁ hb₂ (by
            have hcx := congrArg Smm2NormalIncChamber.cx heq
            have hcy := congrArg Smm2NormalIncChamber.cy heq
            simp only [smmBoxOrigin_eq, smmScale_eq] at hcx hcy ⊢; ext <;> omega)
        refine list_filter_eq_singleton _ _ _ hnod_ic (List.mem_map.2 ⟨b, hb, rfl⟩) ?_
        intro c hc; rw [List.mem_map] at hc; rcases hc with ⟨bx, hbx, rfl⟩
        constructor
        · intro hscr
          by_cases hbb : b = bx
          · subst hbb; rfl
          · exfalso
            have hc1 : inBoxCore b ((smmBoxOrigin b).1 + 25, (smmBoxOrigin b).2 + 32) = true := by
              rw [inBoxCore_eq_true]; simp only [smmBoxOrigin_eq, smmScale_eq]; omega
            have hc2 : inBoxCore bx ((smmBoxOrigin bx).1 + 25, (smmBoxOrigin bx).2 + 36) =
                true := by
              rw [inBoxCore_eq_true]; simp only [smmBoxOrigin_eq, smmScale_eq]; omega
            exact absurd hscr (Bool.eq_false_iff.1 (boxes_core_offscreen hb hbx hbb hc1 hc2))
        · intro heq
          have hcx := congrArg Smm2NormalIncChamber.cx heq
          have hcy := congrArg Smm2NormalIncChamber.cy heq
          have hbe := smmBoxOrigin_eq_box hbx hb (by
            simp only [smmBoxOrigin_eq, smmScale_eq] at hcx hcy ⊢; ext <;> omega)
          subst hbe; exact decide_eq_true (by simp only [smmScreenRadius_eq]; omega)
      simp only [smm2NormalStepIncFn_eq] at hres
      simp only [beq_self_eq_true, ↓reduceIte, hfilter, List.foldl_cons, List.foldl_nil,
        List.not_mem_nil] at hres
      rcases hres with ⟨hgs', hon', hshT', hshCh', hcg'⟩
      refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
        hreach, Or.inr ⟨b, hb, ho', Or.inl ⟨hv, hcg',
          Or.inr (Or.inl ⟨hdx'_eq, hdy'_eq, hon', hshT', hshCh'⟩)⟩⟩⟩
    all_goals (exfalso; rcases hadj' with ha | ha | ha | ha <;> omega)
  · have hbot : inBoxOpenInterior b (s'.px, s'.py) = false := by
      cases h : inBoxOpenInterior b (s'.px, s'.py) <;> [rfl; exact absurd h ho']
    rw [inBoxOpenInterior_eq_false] at hbot
    rw [smmAdj_eq_true, hsx, hsy] at hadj
    have hpt' : (s'.px, s'.py) = smmPtCoord (b.portPt .incIn) := by
      simp only [PlanarBox.portPt_eq, smmPtCoord_eq, smmBoxOrigin_eq, smmScale_eq] at hbot hadj ⊢
      ext <;> omega
    exact smm2Normal_inside_exit_case hb hqlen hcnt hg_boxes hreach hst .incIn hv hpt' hon hshT
      hshCh hcg

theorem smm2NormalSound_inside_inc_pre_pos {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ} {v : ℕ} {s s' : Smm2NormalState}
    {b : PlanarBox} (hb : b ∈ (compileToPlanar prob).boxes)
    (hin : inBoxOpenInterior b (s.px, s.py) = true)
    (hv : v = (compileToPlanar prob).ptId (b.portPt .incIn))
    (hcg : s.clownGoomba = none)
    (hpos :
      (s.px - (smmBoxOrigin b).1 = 25 ∧ s.py - (smmBoxOrigin b).2 = 32 ∧ s.onState = false ∧
        s.shellTimer = 2 ∧ s.shellChamber = [((smmBoxOrigin b).1 + 25, (smmBoxOrigin b).2 + 36)]) ∨
      (s.px - (smmBoxOrigin b).1 = 26 ∧ s.py - (smmBoxOrigin b).2 = 32 ∧ s.onState = false ∧
        s.shellTimer = 1 ∧ s.shellChamber = [((smmBoxOrigin b).1 + 25, (smmBoxOrigin b).2 + 36)]))
    (hqlen : qs.length = (compileToPlanar prob).boxes.length)
    (hcnt : ∀ k, ∀ hk : k < (compileToPlanar prob).boxes.length,
      s.goombas.count (smm2NormalCtrPos (compileToPlanar prob).boxes[k]) = qs[k]?.getD 0)
    (hg_boxes : ∀ g ∈ s.goombas, ∃ b ∈ (compileToPlanar prob).boxes, g = smm2NormalCtrPos b)
    (hreach : SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system
      ((compileToPlanar prob).toReachProblem.system.initConfig
        (compileToPlanar prob).toReachProblem.start) ⟨qs, v⟩)
    (hst : smm2NormalStepBool (compileToSmm2Normal style prob) s s' = true) :
    Smm2NormalSoundInv prob s' := by
  obtain ⟨dx, dy, hdx1, hdx2, hdy1, hdy2, hsx, hsy, hdx_eq, hdy_eq⟩ := inBoxOpenInterior_coords hin
  rw [hdx_eq, hdy_eq] at hpos
  let L := compileToPlanar prob
  let lvl := compileToSmm2Normal style prob
  obtain ⟨hadj, _, _, hsol, hns, hsemi, how1, how2, hng, hspks, hres⟩ :=
    smm2NormalStepBool_unpack hst
  have hdx_ge25 : 25 ≤ dx := by rcases hpos with h | h <;> omega
  have hdx_le26 : dx ≤ 26 := by rcases hpos with h | h <;> omega
  have hdy32' : dy = 32 := by rcases hpos with h | h <;> omega
  obtain ⟨dx', dy', h1, h2, h3, h4, hpx', hpy', hdx'_eq, hdy'_eq, hadj', hopen'⟩ :=
    inBoxOpenInterior_step_of_adj hsx hsy hadj hdx1 hdx2 hdy1 hdy2
      ⟨by omega, by omega, by omega, by omega⟩
  have hng_s' : smm2NormalTileAt lvl (s'.px, s'.py) ≠ .ground := fun h => by
    rw [h, smm2NormalTileSolid_eq] at hsol; cases hsol
  rcases hpos with ⟨hdx25, hdy32, hon, hshT, hshCh⟩ | ⟨hdx26, hdy32, hon, hshT, hshCh⟩
  · have hkng : smm2NormalBoxKindAt dx' dy' ≠ .ground := by
      rw [← smm2NormalTileAt_box_eq (style := style) hb h1 h2 h3 h4, ← hpx', ← hpy']; exact hng_s'
    have hle31 : dx' ≤ 31 := by rcases hadj' with ha | ha | ha | ha <;> omega
    have hm := mem_smm2NormalIncOffsets_cases (smm2NormalIncOffsets_of_le31 hle31 hkng)
    rcases hm with ⟨ha1, ha2, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ |
        h | h | h | h | h | h | h
    · exfalso; rcases hadj' with ha | ha | ha | ha <;> omega
    · exfalso
      rw [hpx', hpy', smm2NormalTileAt_box_eq hb h1 h2 h3 h4] at how2
      have hk24 : smm2NormalBoxKindAt 24 32 = .oneWay .right :=
        smm2NormalBoxKindAt_of_mem (by simp [smm2NormalBoxOffsets_eq, smm2NormalIncOffsets_eq])
      rw [hk24] at how2; simp only [smm2NormalOneWayOk_eq, oneWayAllows_eq] at how2
      rw [decide_eq_true_eq] at how2; omega
    · exfalso; rcases hadj' with ha | ha | ha | ha <;> omega
    · dsimp only at hres
      rw [hpx', hpy', hon, hshT, hshCh, hcg] at hres
      have hk26 : smm2NormalBoxKindAt 26 32 = .oneWay .right :=
        smm2NormalBoxKindAt_of_mem (by simp [smm2NormalBoxOffsets_eq, smm2NormalIncOffsets_eq])
      have htk26 : smm2NormalTileAt lvl ((smmBoxOrigin b).1 + 26, (smmBoxOrigin b).2 + 32) =
          .oneWay .right := by
        rw [smm2NormalTileAt_box_eq hb h1 h2 h3 h4, hk26]
      rw [htk26, smm2Normal_inside_zero_dec (style := style) hb s.goombas 26 32 s.py
        (by left; omega) h1 h2 h3 h4] at hres
      simp only [smm2NormalStepIncFn_eq] at hres
      have hnb : (Smm2NormalTileKind.oneWay .right == .onOffSwitch) = false := by
        rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]; intro h; cases h
      simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hres
      rcases hres with ⟨hgs', hon', hshT', hshCh', hcg'⟩
      refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
        hreach, Or.inr ⟨b, hb, hopen', Or.inl ⟨hv, hcg',
          Or.inr (Or.inr ⟨hdx'_eq, hdy'_eq, hon', hshT', hshCh'⟩)⟩⟩⟩
    all_goals (exfalso; rcases hadj' with ha | ha | ha | ha <;> omega)
  · have hk26 : smm2NormalBoxKindAt 26 32 = .oneWay .right :=
      smm2NormalBoxKindAt_of_mem (by simp [smm2NormalBoxOffsets_eq, smm2NormalIncOffsets_eq])
    have hcur26 : smm2NormalTileAt lvl (s.px, s.py) = .oneWay .right := by
      rw [hsx, hsy, hdx26, hdy32,
        smm2NormalTileAt_box_eq hb (by omega) (by omega) (by omega) (by omega), hk26]
    rw [hcur26] at how1; simp only [smm2NormalOneWayOk_eq, oneWayAllows_eq] at how1
    rw [decide_eq_true_eq] at how1
    have hdx27 : dx' = 27 := by rw [hsx, hpx', hdx26] at how1; omega
    have hdy32' : dy' = 32 := by rcases hadj' with ha | ha | ha | ha <;> omega
    subst hdx27 hdy32'
    dsimp only at hres
    rw [hpx', hpy', hon, hshT, hshCh, hcg] at hres
    have hk27 : smm2NormalBoxKindAt 27 32 = .donutBlock :=
      smm2NormalBoxKindAt_of_mem (by simp [smm2NormalBoxOffsets_eq, smm2NormalIncOffsets_eq])
    have htk27 : smm2NormalTileAt lvl ((smmBoxOrigin b).1 + 27, (smmBoxOrigin b).2 + 32) =
        .donutBlock := by
      rw [smm2NormalTileAt_box_eq hb h1 h2 h3 h4, hk27]
    rw [htk27, smm2Normal_inside_zero_dec (style := style) hb s.goombas 27 32 s.py
      (by left; omega) h1 h2 h3 h4] at hres
    have hfilter : ((compileToSmm2Normal style prob).incChambers.filter fun c =>
        decide ((c.cx, c.cy) ∈ [((smmBoxOrigin b).1 + 25, (smmBoxOrigin b).2 + 36)]) &&
        smmInScreen ((smmBoxOrigin b).1 + 27) ((smmBoxOrigin b).2 + 32) c.cx c.cy) =
        [⟨(smmBoxOrigin b).1 + 25, (smmBoxOrigin b).2 + 36,
          (smmBoxOrigin b).1 + 32, (smmBoxOrigin b).2 + 40⟩] := by
      simp only [compileToSmm2Normal_eq]
      have hnod_ic : (L.boxes.map fun bx =>
          let ox := smmBoxOrigin bx
          Smm2NormalIncChamber.mk (ox.1 + 25) (ox.2 + 36) (ox.1 + 32) (ox.2 + 40)).Nodup := by
        rw [List.nodup_map_iff_inj_on (compileToPlanar_boxes_nodup prob)]
        intro b₁ hb₁ b₂ hb₂ heq
        exact smmBoxOrigin_eq_box hb₁ hb₂ (by
          have hcx := congrArg Smm2NormalIncChamber.cx heq
          have hcy := congrArg Smm2NormalIncChamber.cy heq
          simp only [smmBoxOrigin_eq, smmScale_eq] at hcx hcy ⊢; ext <;> omega)
      refine list_filter_eq_singleton _ _ _ hnod_ic (List.mem_map.2 ⟨b, hb, rfl⟩) ?_
      intro c hc; rw [List.mem_map] at hc; rcases hc with ⟨bx, hbx, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_singleton]
      constructor
      · rintro ⟨hmc, _⟩
        have hbe := smmBoxOrigin_eq_box hbx hb (by
          have h1' := (Prod.mk.inj hmc).1; have h2' := (Prod.mk.inj hmc).2
          simp only [smmBoxOrigin_eq, smmScale_eq] at h1' h2' ⊢; ext <;> omega)
        subst hbe; rfl
      · intro heq
        have hcx := congrArg Smm2NormalIncChamber.cx heq
        have hcy := congrArg Smm2NormalIncChamber.cy heq
        have hbe := smmBoxOrigin_eq_box hbx hb (by
          simp only [smmBoxOrigin_eq, smmScale_eq] at hcx hcy ⊢; ext <;> omega)
        subst hbe; refine ⟨rfl, ?_⟩
        exact decide_eq_true (by simp only [smmScreenRadius_eq]; omega)
    simp only [smm2NormalStepIncFn_eq] at hres
    have hnb : (Smm2NormalTileKind.donutBlock == .onOffSwitch) = false := by
      rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]; intro h; cases h
    simp only [hnb, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hfilter, List.filter_cons,
      List.filter_nil, Bool.and_true, List.any_cons, List.any_nil, Bool.or_false, Bool.not_true,
      List.foldl_cons, List.foldl_nil, Bool.not_false] at hres
    rcases hres with ⟨hgs', hon', hshT', hshCh', hcg'⟩
    have hgs_eq : s'.goombas = smm2NormalCtrPos b :: s.goombas := by
      simpa [smmBoxOrigin_eq, smm2NormalCtrPos_eq] using hgs'
    obtain ⟨k, hk, hbk⟩ := List.mem_iff_getElem.1 hb
    have hkqs : k < qs.length := hqlen.symm ▸ hk
    let q := qs[k]?.getD 0
    let qs' := qs.set k (q + 1)
    have hqs_k : qs[k]? = some q := by simp [q, List.getElem?_eq_getElem hkqs]
    have hg_k : L.toReachProblem.system.gadgets[k]? =
        some ⟨b.init, fun loc => L.ptId (b.portPt loc)⟩ := by
      simp only [L, PlanarLayout.toReachProblem_eq]
      rw [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, hbk]
    have hstep_sys : SystemStep incDecNZPZ L.toReachProblem.system
        ⟨qs, L.ptId (b.portPt .incIn)⟩ ⟨qs', L.ptId (b.portPt .incOut)⟩ :=
      SystemStep.gadget hg_k hqs_k (incDecNZPZ.inc q)
    refine ⟨qs', L.ptId (b.portPt .incOut), by simp [qs', hqlen], ?_, ?_,
      Relation.ReflTransGen.tail hreach (hv ▸ hstep_sys), Or.inr ⟨b, hb, hopen', ?_⟩⟩
    · intro g hg; rw [hgs_eq] at hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact ⟨b, hb, rfl⟩
      · exact hg_boxes g hg
    · intro j hj; rw [hgs_eq]
      by_cases hjk : j = k
      · subst hjk
        simp only [qs', hbk, List.count_cons_self, List.getElem?_set_self hkqs, Option.getD_some]
        rw [← hbk, hcnt j hj]
      · have hne_pos : smm2NormalCtrPos L.boxes[j] ≠ smm2NormalCtrPos b := fun heq => by
          have hbe := smm2NormalCtrPos_eq_box (List.getElem_mem hj) (List.getElem_mem hk)
            (by rw [hbk]; exact heq)
          exact hjk ((List.Nodup.getElem_inj_iff (compileToPlanar_boxes_nodup prob)).1 hbe)
        simp only [qs', List.count_cons, beq_iff_eq]
        rw [ite_eq_right (fun h => absurd h (Ne.symm hne_pos)), Nat.add_zero,
          List.getElem?_set_ne (Ne.symm hjk)]
        exact hcnt j hj
    · right; left; exact ⟨rfl, hon', hshT', hshCh', hcg',
        Or.inl ⟨hdy'_eq, by rw [hdx'_eq], by rw [hdx'_eq]; omega⟩⟩

theorem smm2NormalSound_inside_inc_post {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ} {v : ℕ} {s s' : Smm2NormalState}
    {b : PlanarBox} (hb : b ∈ (compileToPlanar prob).boxes)
    (hin : inBoxOpenInterior b (s.px, s.py) = true)
    (hv : v = (compileToPlanar prob).ptId (b.portPt .incOut))
    (hon : s.onState = true) (hshT : s.shellTimer = 0)
    (hshCh : s.shellChamber = []) (hcg : s.clownGoomba = none)
    (hpos :
      (s.py - (smmBoxOrigin b).2 = 32 ∧ 27 ≤ s.px - (smmBoxOrigin b).1 ∧
        s.px - (smmBoxOrigin b).1 ≤ 30) ∨
      (s.px - (smmBoxOrigin b).1 = 30 ∧ 33 ≤ s.py - (smmBoxOrigin b).2 ∧
        s.py - (smmBoxOrigin b).2 ≤ 64) ∨
      (s.py - (smmBoxOrigin b).2 = 64 ∧ 1 ≤ s.px - (smmBoxOrigin b).1 ∧
        s.px - (smmBoxOrigin b).1 ≤ 29))
    (hqlen : qs.length = (compileToPlanar prob).boxes.length)
    (hcnt : ∀ k, ∀ hk : k < (compileToPlanar prob).boxes.length,
      s.goombas.count (smm2NormalCtrPos (compileToPlanar prob).boxes[k]) = qs[k]?.getD 0)
    (hg_boxes : ∀ g ∈ s.goombas, ∃ b ∈ (compileToPlanar prob).boxes, g = smm2NormalCtrPos b)
    (hreach : SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system
      ((compileToPlanar prob).toReachProblem.system.initConfig
        (compileToPlanar prob).toReachProblem.start) ⟨qs, v⟩)
    (hst : smm2NormalStepBool (compileToSmm2Normal style prob) s s' = true) :
    Smm2NormalSoundInv prob s' := by
  let lvl := compileToSmm2Normal style prob
  obtain ⟨hadj, _, _, hsol, hns, hsemi, how1, how2, hng, hspks, hres⟩ :=
    smm2NormalStepBool_unpack hst
  obtain ⟨dx, dy, hdx1, hdx2, hdy1, hdy2, hsx, hsy, hdx_eq, hdy_eq⟩ := inBoxOpenInterior_coords hin
  rw [hdx_eq, hdy_eq] at hpos
  have hdx_le30 : dx ≤ 30 := by rcases hpos with h | h | h <;> omega
  have hdy_ge32 : 32 ≤ dy := by rcases hpos with h | h | h <;> omega
  by_cases ho' : inBoxOpenInterior b (s'.px, s'.py) = true
  · obtain ⟨dx', dy', h1, h2, h3, h4, hpx', hpy', hdx'_eq, hdy'_eq, hadj'⟩ :=
      inBoxOpenInterior_coords_adj hsx hsy hadj ho'
    have hkng : smm2NormalBoxKindAt dx' dy' ≠ .ground := by
      rw [← smm2NormalTileAt_box_eq (style := style) hb h1 h2 h3 h4, ← hpx', ← hpy']
      intro h; rw [h, smm2NormalTileSolid_eq] at hsol; cases hsol
    have hle31 : dx' ≤ 31 := by rcases hadj' with ha | ha | ha | ha <;> omega
    have hdy'_ge31 : 31 ≤ dy' := by rcases hadj' with ha | ha | ha | ha <;> omega
    have hm := mem_smm2NormalIncOffsets_cases (smm2NormalIncOffsets_of_le31 hle31 hkng)
    rcases hm with h | h | h | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ |
        ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, ha1, ha2, _⟩ |
        ⟨ha1, ha2, rfl, _⟩
    · exfalso; rcases hadj' with ha | ha | ha | ha <;> omega
    · exfalso; rcases hadj' with ha | ha | ha | ha <;> omega
    · exfalso; rcases hadj' with ha | ha | ha | ha <;> omega
    · exfalso
      rw [hpx', hpy', smm2NormalTileAt_box_eq hb h1 h2 h3 h4] at how2
      have hk26 : smm2NormalBoxKindAt 26 32 = .oneWay .right :=
        smm2NormalBoxKindAt_of_mem (by simp [smm2NormalBoxOffsets_eq, smm2NormalIncOffsets_eq])
      rw [hk26] at how2; simp only [smm2NormalOneWayOk_eq, oneWayAllows_eq] at how2
      rw [decide_eq_true_eq] at how2; omega
    · have hk27 : smm2NormalBoxKindAt 27 32 = .donutBlock :=
        smm2NormalBoxKindAt_of_mem (by simp [smm2NormalBoxOffsets_eq, smm2NormalIncOffsets_eq])
      obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm2Normal_inside_plain (style := style) hb
        hst hsy 27 32 h1 h2 h3 h4 hpx' hpy' (by rw [hk27]; intro h; cases h)
        hon hshT hshCh hcg (by left; omega)
      refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
        hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inl ⟨hv, hon', hshT', hshCh', hcg',
          Or.inl ⟨hdy'_eq, by rw [hdx'_eq], by rw [hdx'_eq]; omega⟩⟩)⟩⟩
    · have hk28 : smm2NormalBoxKindAt 28 32 = .onOffBlock false :=
        smm2NormalBoxKindAt_of_mem (by simp [smm2NormalBoxOffsets_eq, smm2NormalIncOffsets_eq])
      obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm2Normal_inside_plain (style := style) hb
        hst hsy 28 32 h1 h2 h3 h4 hpx' hpy' (by rw [hk28]; intro h; cases h)
        hon hshT hshCh hcg (by left; omega)
      refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
        hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inl ⟨hv, hon', hshT', hshCh', hcg',
          Or.inl ⟨hdy'_eq, by rw [hdx'_eq]; omega, by rw [hdx'_eq]; omega⟩⟩)⟩⟩
    · have hk29 : smm2NormalBoxKindAt 29 32 = .air :=
        smm2NormalBoxKindAt_air_of_mem (by simp [smm2NormalBoxOffsets_eq, smm2NormalIncOffsets_eq])
      obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm2Normal_inside_plain (style := style) hb
        hst hsy 29 32 h1 h2 h3 h4 hpx' hpy' (by rw [hk29]; intro h; cases h)
        hon hshT hshCh hcg (by left; omega)
      refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
        hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inl ⟨hv, hon', hshT', hshCh', hcg',
          Or.inl ⟨hdy'_eq, by rw [hdx'_eq]; omega, by rw [hdx'_eq]; omega⟩⟩)⟩⟩
    · have hk30 : smm2NormalBoxKindAt 30 32 = .air :=
        smm2NormalBoxKindAt_air_of_mem (by simp [smm2NormalBoxOffsets_eq, smm2NormalIncOffsets_eq])
      obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm2Normal_inside_plain (style := style) hb
        hst hsy 30 32 h1 h2 h3 h4 hpx' hpy' (by rw [hk30]; intro h; cases h)
        hon hshT hshCh hcg (by left; omega)
      refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
        hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inl ⟨hv, hon', hshT', hshCh', hcg',
          Or.inl ⟨hdy'_eq, by rw [hdx'_eq]; omega, by rw [hdx'_eq]⟩⟩)⟩⟩
    · by_cases hdy34 : dy = 34
      · exfalso
        rw [hpx', hpy', smm2NormalTileAt_box_eq hb h1 h2 h3 h4] at how2
        have hk33 : smm2NormalBoxKindAt 30 33 = .oneWay .down :=
          smm2NormalBoxKindAt_of_mem (by simp [smm2NormalBoxOffsets_eq, smm2NormalIncOffsets_eq])
        rw [hk33] at how2; simp only [smm2NormalOneWayOk_eq, oneWayAllows_eq] at how2
        rw [decide_eq_true_eq] at how2; omega
      · have hk33 : smm2NormalBoxKindAt 30 33 = .oneWay .down :=
          smm2NormalBoxKindAt_of_mem (by simp [smm2NormalBoxOffsets_eq, smm2NormalIncOffsets_eq])
        obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm2Normal_inside_plain (style := style) hb
          hst hsy 30 33 h1 h2 h3 h4 hpx' hpy' (by rw [hk33]; intro h; cases h)
          hon hshT hshCh hcg (by left; omega)
        refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
          hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inl ⟨hv, hon', hshT', hshCh', hcg',
            Or.inr (Or.inl ⟨hdx'_eq, by rw [hdy'_eq], by rw [hdy'_eq]; omega⟩)⟩)⟩⟩
    · have hk_air : smm2NormalBoxKindAt 30 dy' = .air := smm2NormalBoxKindAt_air_of_mem (by
        simp only [smm2NormalBoxOffsets_eq, List.mem_append, smm2NormalIncOffsets_eq, List.mem_map,
          List.mem_range]
        left; left; left; right; exact ⟨dy' - 34, by omega, by ext <;> simp; omega⟩)
      obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm2Normal_inside_plain (style := style) hb
        hst hsy 30 dy' h1 h2 h3 h4 hpx' hpy' (by rw [hk_air]; intro h; cases h)
        hon hshT hshCh hcg (by left; omega)
      refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
        hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inl ⟨hv, hon', hshT', hshCh', hcg',
          Or.inr (Or.inl ⟨hdx'_eq, by rw [hdy'_eq]; omega, by rw [hdy'_eq]; omega⟩)⟩)⟩⟩
    · have hk_air : smm2NormalBoxKindAt dx' 64 = .air := smm2NormalBoxKindAt_air_of_mem (by
        simp only [smm2NormalBoxOffsets_eq, List.mem_append, smm2NormalIncOffsets_eq, List.mem_map,
          List.mem_range]
        left; left; right; exact ⟨dx' - 1, by omega, by ext <;> simp; omega⟩)
      obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm2Normal_inside_plain (style := style) hb
        hst hsy dx' 64 h1 h2 h3 h4 hpx' hpy' (by rw [hk_air]; intro h; cases h)
        hon hshT hshCh hcg (by left; omega)
      refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
        hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inl ⟨hv, hon', hshT', hshCh', hcg',
          Or.inr (Or.inr ⟨hdy'_eq, by rw [hdx'_eq]; omega, by rw [hdx'_eq]; omega⟩)⟩)⟩⟩
  · have hbot : inBoxOpenInterior b (s'.px, s'.py) = false := by
      cases h : inBoxOpenInterior b (s'.px, s'.py) <;> [rfl; exact absurd h ho']
    rw [inBoxOpenInterior_eq_false] at hbot
    rw [smmAdj_eq_true, hsx, hsy] at hadj
    have hpt' : (s'.px, s'.py) = smmPtCoord (b.portPt .incOut) := by
      rcases hpos with ⟨h1p, h2p, h3p⟩ | ⟨h1p, h2p, h3p⟩ | ⟨h1p, h2p, h3p⟩ <;>
      · simp only [PlanarBox.portPt_eq, smmPtCoord_eq, smmBoxOrigin_eq, smmScale_eq] at hbot hadj ⊢
        ext <;> omega
    exact smm2Normal_inside_exit_case hb hqlen hcnt hg_boxes hreach hst .incOut hv hpt' hon hshT
      hshCh hcg

theorem smm2NormalSound_inside_dec_pre {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ} {v : ℕ} {s s' : Smm2NormalState}
    {b : PlanarBox} (hb : b ∈ (compileToPlanar prob).boxes)
    (hin : inBoxOpenInterior b (s.px, s.py) = true)
    (hv : v = (compileToPlanar prob).ptId (b.portPt .decNZIn))
    (hon : s.onState = true) (hshT : s.shellTimer = 0)
    (hshCh : s.shellChamber = []) (hcg : s.clownGoomba = none)
    (hpos :
      (s.py - (smmBoxOrigin b).2 = 64 ∧ 44 ≤ s.px - (smmBoxOrigin b).1 ∧
        s.px - (smmBoxOrigin b).1 ≤ 79) ∨
      (s.px - (smmBoxOrigin b).1 = 44 ∧ 49 ≤ s.py - (smmBoxOrigin b).2 ∧
        s.py - (smmBoxOrigin b).2 ≤ 63))
    (hqlen : qs.length = (compileToPlanar prob).boxes.length)
    (hcnt : ∀ k, ∀ hk : k < (compileToPlanar prob).boxes.length,
      s.goombas.count (smm2NormalCtrPos (compileToPlanar prob).boxes[k]) = qs[k]?.getD 0)
    (hg_boxes : ∀ g ∈ s.goombas, ∃ b ∈ (compileToPlanar prob).boxes, g = smm2NormalCtrPos b)
    (hreach : SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system
      ((compileToPlanar prob).toReachProblem.system.initConfig
        (compileToPlanar prob).toReachProblem.start) ⟨qs, v⟩)
    (hst : smm2NormalStepBool (compileToSmm2Normal style prob) s s' = true) :
    Smm2NormalSoundInv prob s' := by
  let lvl := compileToSmm2Normal style prob
  let L := compileToPlanar prob
  obtain ⟨hadj, _, _, hsol, hns, hsemi, how1, how2, hng, hspks, hres⟩ :=
    smm2NormalStepBool_unpack hst
  obtain ⟨dx, dy, hdx1, hdx2, hdy1, hdy2, hsx, hsy, hdx_eq, hdy_eq⟩ := inBoxOpenInterior_coords hin
  rw [hdx_eq, hdy_eq] at hpos
  have hdx_ge44 : 44 ≤ dx := by rcases hpos with h | h <;> omega
  have hdy_ge49 : 49 ≤ dy := by rcases hpos with h | h <;> omega
  have hng_s' : smm2NormalTileAt lvl (s'.px, s'.py) ≠ .ground := fun h => by
    rw [h, smm2NormalTileSolid_eq] at hsol; cases hsol
  by_cases ho' : inBoxOpenInterior b (s'.px, s'.py) = true
  · obtain ⟨dx', dy', h1, h2, h3, h4, hpx', hpy', hdx'_eq, hdy'_eq⟩ := inBoxOpenInterior_coords ho'
    have hadj' : (dx + 1 = dx' ∧ dy = dy') ∨ (dx' + 1 = dx ∧ dy = dy') ∨
        (dx = dx' ∧ dy + 1 = dy') ∨ (dx = dx' ∧ dy' + 1 = dy) := by
      rw [smmAdj_eq_true, hsx, hsy, hpx', hpy'] at hadj; omega
    have hkng : smm2NormalBoxKindAt dx' dy' ≠ .ground := by
      rw [← smm2NormalTileAt_box_eq (style := style) hb h1 h2 h3 h4, ← hpx', ← hpy']; exact hng_s'
    have hge43 : 43 ≤ dx' := by rcases hadj' with ha | ha | ha | ha <;> omega
    have hdy'_ge48 : 48 ≤ dy' := by rcases hadj' with ha | ha | ha | ha <;> omega
    have hm := mem_smm2NormalDecOffsets_cases (smm2NormalDecOffsets_of_ge43 hge43 hkng)
    rcases hm with ⟨ha1, ha2, rfl, _⟩ | ⟨rfl, ha1, ha2, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ |
        h | h | h | h | h | h | h | h | h | h
    · have hk_air : smm2NormalBoxKindAt dx' 64 = .air := smm2NormalBoxKindAt_air_of_mem (by
        simp only [smm2NormalBoxOffsets_eq, List.mem_append, smm2NormalDecOffsets_eq, List.mem_map,
          List.mem_range]
        left; right; left; left; left; left; left
        exact ⟨dx' - 44, by omega, by ext <;> simp; omega⟩)
      obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm2Normal_inside_plain (style := style) hb
        hst hsy dx' 64 h1 h2 h3 h4 hpx' hpy' (by rw [hk_air]; intro h; cases h)
        hon hshT hshCh hcg (by right; left; omega)
      refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
        hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inr (Or.inl ⟨hv, hon', hshT', hshCh', hcg',
          Or.inl ⟨hdy'_eq, by rw [hdx'_eq]; omega, by rw [hdx'_eq]; omega⟩⟩))⟩⟩
    · by_cases hdy49 : dy = 49
      · exfalso
        have hk49 : smm2NormalBoxKindAt 44 49 = .oneWay .up :=
          smm2NormalBoxKindAt_of_mem (by simp [smm2NormalBoxOffsets_eq, smm2NormalDecOffsets_eq])
        have hcur : smm2NormalTileAt lvl (s.px, s.py) = .oneWay .up := by
          rw [hsx, hsy, smm2NormalTileAt_box_eq hb hdx1 hdx2 hdy1 hdy2]
          have h44 : dx = 44 := by rcases hadj' with ha | ha | ha | ha <;> omega
          rw [h44, hdy49, hk49]
        rw [hcur] at how1; simp only [smm2NormalOneWayOk_eq, oneWayAllows_eq] at how1
        rw [decide_eq_true_eq] at how1; omega
      · have hk_air : smm2NormalBoxKindAt 44 dy' = .air := smm2NormalBoxKindAt_air_of_mem (by
          simp only [smm2NormalBoxOffsets_eq, List.mem_append, smm2NormalDecOffsets_eq,
            List.mem_map,
            List.mem_range]
          left; right; left; left; left; left; right
          exact ⟨dy' - 50, by omega, by ext <;> simp; omega⟩)
        obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm2Normal_inside_plain (style := style) hb
          hst hsy 44 dy' h1 h2 h3 h4 hpx' hpy' (by rw [hk_air]; intro h; cases h)
          hon hshT hshCh hcg (by right; left; omega)
        refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
          hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inr (Or.inl ⟨hv, hon', hshT', hshCh', hcg',
            Or.inr ⟨hdx'_eq, by rw [hdy'_eq]; omega, by rw [hdy'_eq]; omega⟩⟩))⟩⟩
    · have hk49 : smm2NormalBoxKindAt 44 49 = .oneWay .up :=
        smm2NormalBoxKindAt_of_mem (by simp [smm2NormalBoxOffsets_eq, smm2NormalDecOffsets_eq])
      obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm2Normal_inside_plain (style := style) hb
        hst hsy 44 49 h1 h2 h3 h4 hpx' hpy' (by rw [hk49]; intro h; cases h)
        hon hshT hshCh hcg (by right; left; omega)
      refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
        hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inr (Or.inl ⟨hv, hon', hshT', hshCh', hcg',
          Or.inr ⟨hdx'_eq, by rw [hdy'_eq], by rw [hdy'_eq]; omega⟩⟩))⟩⟩
    · have h49 : dx = 44 ∧ dy = 49 := by
        rcases hpos with h1p | h1p <;> rcases hadj' with ha | ha | ha | ha <;> omega
      dsimp only at hres
      rw [hpx', hpy', hon, hshT, hshCh, hcg] at hres
      have hk48 : smm2NormalBoxKindAt 44 48 = .pSwitchTrigger :=
        smm2NormalBoxKindAt_of_mem (by simp [smm2NormalBoxOffsets_eq, smm2NormalDecOffsets_eq])
      have htk48 : smm2NormalTileAt lvl ((smmBoxOrigin b).1 + 44, (smmBoxOrigin b).2 + 48) =
          .pSwitchTrigger := by
        rw [smm2NormalTileAt_box_eq hb h1 h2 h3 h4, hk48]
      rw [htk48, smm2Normal_inside_zero_inc _ _ true _ _ _ (by intro h; cases h)] at hres
      have hf_dec : ((compileToSmm2Normal style prob).decChambers.find? fun d =>
          d.hx == (smmBoxOrigin b).1 + 44 && d.hy == (smmBoxOrigin b).2 + 48 &&
          s.py == (smmBoxOrigin b).2 + 48 + 1) =
          some ⟨(smmBoxOrigin b).1 + 44, (smmBoxOrigin b).2 + 48,
            (smmBoxOrigin b).1 + 32, (smmBoxOrigin b).2 + 40,
            (smmBoxOrigin b).1 + 48, (smmBoxOrigin b).2 + 33⟩ := by
        simp only [compileToSmm2Normal_eq]
        refine list_find_eq_some _ _ _ (List.mem_map.2 ⟨b, hb, rfl⟩) ?_
        intro d hd; rw [List.mem_map] at hd; rcases hd with ⟨bx, hbx, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨⟨h1', h2'⟩, _⟩
          have hbe := smmBoxOrigin_eq_box hbx hb (by
            simp only [smmBoxOrigin_eq, smmScale_eq] at h1' h2' ⊢; ext <;> omega)
          subst hbe; rfl
        · intro heq
          have h1' := congrArg Smm2NormalDecChamber.hx heq
          have h2' := congrArg Smm2NormalDecChamber.hy heq
          have hbe := smmBoxOrigin_eq_box hbx hb (by
            simp only [smmBoxOrigin_eq, smmScale_eq] at h1' h2' ⊢; ext <;> omega)
          subst hbe; refine ⟨⟨rfl, rfl⟩, ?_⟩
          rw [hsy, h49.2]
      simp only [smm2NormalStepDecFn_eq] at hres
      simp only [hf_dec, Option.none_beq_some, Bool.false_eq_true, ↓reduceIte] at hres
      have hctr_eq : ((smmBoxOrigin b).1 + 32, (smmBoxOrigin b).2 + 40) = smm2NormalCtrPos b := by
        simp only [smmBoxOrigin_eq, smm2NormalCtrPos_eq]
      rw [hctr_eq] at hres
      by_cases hctr : smm2NormalCtrPos b ∈ s.goombas
      · simp only [hctr, ↓reduceIte] at hres
        rcases hres with ⟨hgs', hon', hshT', hshCh', hcg'⟩
        obtain ⟨k, hk, hbk⟩ := List.mem_iff_getElem.1 hb
        have hkqs : k < qs.length := hqlen.symm ▸ hk
        have hpos_cnt : 0 < s.goombas.count (smm2NormalCtrPos b) := List.count_pos_iff.2 hctr
        rw [← hbk, hcnt k hk] at hpos_cnt
        obtain ⟨r, hr_eq⟩ : ∃ r, qs[k]?.getD 0 = r + 1 := ⟨qs[k]?.getD 0 - 1, by omega⟩
        let qs' := qs.set k r
        have hqs_k : qs[k]? = some (r + 1) := by
          rw [List.getElem?_eq_getElem hkqs] at hr_eq ⊢; simpa using hr_eq
        have hg_k : L.toReachProblem.system.gadgets[k]? =
            some ⟨b.init, fun loc => L.ptId (b.portPt loc)⟩ := by
          simp only [L, PlanarLayout.toReachProblem_eq]
          rw [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, hbk]
        have hstep_sys : SystemStep incDecNZPZ L.toReachProblem.system
            ⟨qs, L.ptId (b.portPt .decNZIn)⟩ ⟨qs', L.ptId (b.portPt .decNZOut)⟩ :=
          SystemStep.gadget hg_k hqs_k (incDecNZPZ.decNZ r)
        refine ⟨qs', L.ptId (b.portPt .decNZOut), by simp [qs', hqlen], ?_, ?_,
          Relation.ReflTransGen.tail hreach (hv ▸ hstep_sys), Or.inr ⟨b, hb, ho', ?_⟩⟩
        · intro g hg; rw [hgs'] at hg; exact hg_boxes g (List.mem_of_mem_erase hg)
        · intro j hj; rw [hgs']
          by_cases hjk : j = k
          · subst hjk
            rw [hbk, List.count_erase_self, List.getElem?_set_self hkqs, Option.getD_some,
              ← hbk, hcnt j hj, hr_eq]; omega
          · have hne_pos : smm2NormalCtrPos L.boxes[j] ≠ smm2NormalCtrPos b := fun heq =>
              hjk ((List.Nodup.getElem_inj_iff (compileToPlanar_boxes_nodup prob)).1
                (smm2NormalCtrPos_eq_box (List.getElem_mem hj) (List.getElem_mem hk)
                  (heq.trans (congrArg smm2NormalCtrPos hbk.symm))))
            rw [List.count_erase_of_ne hne_pos, List.getElem?_set_ne (Ne.symm hjk)]
            exact hcnt j hj
        · right; right; right; left
          exact ⟨rfl, hon', hshT', hshCh', hcg', Or.inl ⟨hdy'_eq, by rw [hdx'_eq],
            by rw [hdx'_eq]; omega⟩⟩
      · simp only [hctr, ↓reduceIte] at hres
        rcases hres with ⟨hgs', hon', hshT', hshCh', hcg'⟩
        refine ⟨qs, v, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
          hreach, Or.inr ⟨b, hb, ho', ?_⟩⟩
        right; right; right; right; right; left
        exact ⟨hon', hshT', hshCh', hcg', Or.inl ⟨hdy'_eq, by rw [hdx'_eq],
          by rw [hdx'_eq]; omega⟩⟩
    all_goals (exfalso; rcases hadj' with ha | ha | ha | ha <;> omega)
  · have hbot : inBoxOpenInterior b (s'.px, s'.py) = false := by
      cases h : inBoxOpenInterior b (s'.px, s'.py) <;> [rfl; exact absurd h ho']
    rw [inBoxOpenInterior_eq_false] at hbot
    rw [smmAdj_eq_true, hsx, hsy] at hadj
    have hpt' : (s'.px, s'.py) = smmPtCoord (b.portPt .decNZIn) := by
      rcases hpos with ⟨h1p, h2p, h3p⟩ | ⟨h1p, h2p, h3p⟩ <;>
      · simp only [PlanarBox.portPt_eq, smmPtCoord_eq, smmBoxOrigin_eq, smmScale_eq] at hbot hadj ⊢
        ext <;> omega
    exact smm2Normal_inside_exit_case hb hqlen hcnt hg_boxes hreach hst .decNZIn hv hpt' hon hshT
      hshCh hcg

end Smm2NormalSoundness

end Papers.arxiv_2405_10546
