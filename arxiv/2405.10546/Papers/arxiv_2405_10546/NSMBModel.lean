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
import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Tactic.FinCases

/-!
# New Super Mario Bros. Series Model and RE-Membership (Section 3, Theorem 3.1)

This module defines the finite 2D grid formalization of games in the *New Super Mario Bros.*
series (`NSMB`, `NSMB Wii`, `NSMB U`, `NSMB 2`), its decidable step checker (`nsmbStepBool`), and
RE-membership (`nsmbReachable_rePred`).
-/

public section

namespace Papers.arxiv_2405_10546

section NsmbGameModel

/-- The four games in the *New Super Mario Bros.* series covered by Theorem 3.1. -/
inductive NsmbGame where
  | ds
  | wii
  | u
  | two
  deriving DecidableEq, Repr

/-- Tile kinds in a New Super Mario Bros. level: air, solid block, or event-controlled block.
`eventBlock ev b` is solid iff `(ev ∈ activeEvents) == b`. -/
inductive NsmbTileKind where
  | air
  | solid
  | eventBlock (ev : ℕ) (activeWhen : Bool)
  deriving DecidableEq, Repr

/-- Event block open iff `ev` is active (`true`), i.e., solid when `ev` is inactive (`false`). -/
abbrev openWhenTrue (ev : ℕ) : NsmbTileKind := .eventBlock ev false

/-- Event block open iff `ev` is inactive (`false`), i.e., solid when `ev` is active (`true`). -/
abbrev openWhenFalse (ev : ℕ) : NsmbTileKind := .eventBlock ev true

/-- A placed tile in a 2D New Super Mario Bros. level grid. -/
structure NsmbTile where
  /-- Tile x-coordinate. -/
  x : ℕ
  /-- Tile y-coordinate. -/
  y : ℕ
  /-- Tile kind at `(x, y)`. -/
  kind : NsmbTileKind
  deriving DecidableEq, Repr

/-- A player-triggered or enemy-triggered location controller at coordinate `(x, y)`. -/
structure NsmbLocCtrl where
  /-- Controller x-coordinate. -/
  x : ℕ
  /-- Controller y-coordinate. -/
  y : ℕ
  /-- Target event ID updated when triggered. -/
  targetEv : ℕ
  /-- Boolean state assigned to `targetEv`. -/
  setTo : Bool
  /-- Whether the player triggers this controller. -/
  onPlayer : Bool
  /-- Whether an enemy triggers this controller and despawns. -/
  despawnEnemy : Bool
  deriving DecidableEq, Repr

/-- An edge-triggered event controller: when `triggerEv` transitions to `onState`, `targetEv` is
set to `setTo`. -/
structure NsmbEvCtrl where
  /-- Source event ID watched by this controller. -/
  triggerEv : ℕ
  /-- Source event state that fires this controller. -/
  onState : Bool
  /-- Target event ID updated when triggered. -/
  targetEv : ℕ
  /-- Boolean state assigned to `targetEv`. -/
  setTo : Bool
  deriving DecidableEq, Repr

/-- A zone sensor tracking whether any Goomba occupies one of the listed tiles. -/
structure NsmbZone where
  /-- Event ID controlled by Goomba presence in `tiles`. -/
  ev : ℕ
  /-- Monitored grid coordinates for this zone sensor. -/
  tiles : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- A finite 2D New Super Mario Bros. level. -/
structure NsmbLevel where
  /-- Target game in the New Super Mario Bros. series. -/
  game : NsmbGame
  /-- Level width in tiles. -/
  width : ℕ
  /-- Level height in tiles. -/
  height : ℕ
  /-- Explicit non-air tiles in the level. -/
  tiles : List NsmbTile
  /-- Location controllers in the level. -/
  locCtrls : List NsmbLocCtrl
  /-- Event controllers in the level. -/
  evCtrls : List NsmbEvCtrl
  /-- Goomba-presence zone sensors in the level. -/
  zones : List NsmbZone
  /-- Coordinates of Goomba-spawning pipes. -/
  spawners : List (ℕ × ℕ)
  /-- Player starting coordinate. -/
  start : ℕ × ℕ
  /-- Goal coordinate. -/
  goal : ℕ × ℕ
  /-- Initial Goomba multiset of coordinates. -/
  initGoombas : List (ℕ × ℕ)
  /-- Initial list of active event IDs. -/
  initEvents : List ℕ
  deriving DecidableEq, Repr

/-- Dynamic configuration of a New Super Mario Bros. level. -/
structure NsmbState where
  /-- Player x-coordinate. -/
  px : ℕ
  /-- Player y-coordinate. -/
  py : ℕ
  /-- Multiset of active Goomba coordinates. -/
  goombas : List (ℕ × ℕ)
  /-- Currently active event IDs. -/
  activeEvents : List ℕ
  deriving DecidableEq, Repr

/-- Remove the `i`-th element of a list (`l.take i ++ l.drop (i + 1)`). -/
@[expose] def removeAt {α : Type*} (l : List α) (i : ℕ) : List α :=
  l.take i ++ l.drop (i + 1)

private theorem split_take_getElem_drop {α : Type*} (l : List α) (i : ℕ) (hi : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rcases i with _ | j
    · simp
    · simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
      congr 1
      exact ih j hi

theorem count_removeAt {α : Type*} [DecidableEq α] (l : List α) (i : ℕ) (hi : i < l.length)
    (a : α) :
    (removeAt l i).count a = l.count a - (if l[i] = a then 1 else 0) := by
  have hspl := split_take_getElem_drop l i hi
  have hlen := congrArg (List.count a) hspl
  simp only [List.count_append, List.count_cons, removeAt] at hlen ⊢
  by_cases he : l[i] = a
  · have hb : (l[i] == a) = true := beq_iff_eq.2 he
    rw [hb] at hlen; simp only [ite_true] at hlen; simp only [he, ite_true]; omega
  · have hb : (l[i] == a) = false := beq_false_of_ne he
    rw [hb] at hlen; simp only [Bool.false_eq_true, ↓reduceIte] at hlen
    simp only [he, ↓reduceIte]; omega

theorem count_set {α : Type*} [DecidableEq α] (l : List α) (i : ℕ) (hi : i < l.length)
    (b a : α) :
    (l.set i b).count a =
      l.count a - (if l[i] = a then 1 else 0) + (if b = a then 1 else 0) := by
  have hset : l.set i b = l.take i ++ b :: l.drop (i + 1) := by
    simp [List.set_eq_take_append_cons_drop, hi]
  have hspl := split_take_getElem_drop l i hi
  have h1 := congrArg (List.count a) hset
  have h2 := congrArg (List.count a) hspl
  simp only [List.count_append, List.count_cons, beq_iff_eq] at h1 h2
  by_cases hba : b = a <;> by_cases hla : l[i] = a <;>
    simp [hba, hla] at h1 h2 <;> simp [hba, hla] <;> omega

/-- Set or clear Boolean event `ev` in the active-event list. -/
@[expose] def setEv (ev : ℕ) (b : Bool) (evs : List ℕ) : List ℕ :=
  if b then if ev ∈ evs then evs else ev :: evs else evs.filter (· != ev)

@[simp] theorem mem_setEv (ev' ev : ℕ) (b : Bool) (evs : List ℕ) :
    ev' ∈ setEv ev b evs ↔ (if ev' = ev then b = true else ev' ∈ evs) := by
  cases b <;> dsimp [setEv]
  · simp only [Bool.false_eq_true, List.mem_filter, bne_iff_ne, ne_eq]
    by_cases h : ev' = ev <;> simp [h]
  · by_cases hm : ev ∈ evs <;> by_cases h : ev' = ev <;> simp [hm, h]

/-- Apply matching location controllers at `(x, y)` to `evs`. -/
@[expose] def applyLocCtrls (locCtrls : List NsmbLocCtrl) (isPlayer : Bool) (x y : ℕ)
    (evs : List ℕ) : List ℕ :=
  locCtrls.foldl
    (fun acc c => if c.onPlayer == isPlayer && c.x == x && c.y == y
      then setEv c.targetEv c.setTo acc else acc)
    evs

/-- Apply edge-triggered event controllers for transition `evs -> evs1`. -/
@[expose] def applyEvCtrls (evCtrls : List NsmbEvCtrl) (evs evs1 : List ℕ) : List ℕ :=
  evCtrls.foldl
    (fun acc c =>
      let wasOn := decide (c.triggerEv ∈ evs)
      let nowOn := decide (c.triggerEv ∈ evs1)
      if wasOn != c.onState && nowOn == c.onState then setEv c.targetEv c.setTo acc else acc)
    evs1

/-- Apply location controllers at `(x, y)`, then fire edge-triggered event controllers. -/
@[expose] def applyCtrls (lvl : NsmbLevel) (isPlayer : Bool) (x y : ℕ)
    (evs : List ℕ) : List ℕ :=
  applyEvCtrls lvl.evCtrls evs (applyLocCtrls lvl.locCtrls isPlayer x y evs)

/-- Synchronize zone-occupancy events against current Goomba positions. -/
@[expose] def syncZones (zones : List NsmbZone) (gs : List (ℕ × ℕ)) (evs : List ℕ) : List ℕ :=
  zones.foldl
    (fun acc z => setEv z.ev (z.tiles.any fun p => decide (p ∈ gs)) acc)
    evs

/-- Whether a tile kind is solid given the active event list. -/
@[expose] def nsmbIsSolidTile (k : NsmbTileKind) (evs : List ℕ) : Bool :=
  match k with
  | .air => false
  | .solid => true
  | .eventBlock ev b => decide (ev ∈ evs) == b

/-- Whether coordinate `p` is blocked (out of bounds or occupied by a solid tile). -/
@[expose] def nsmbTileBlocking (lvl : NsmbLevel) (evs : List ℕ) (p : ℕ × ℕ) : Bool :=
  !(decide (p.1 < lvl.width) && decide (p.2 < lvl.height)) ||
    lvl.tiles.any fun t => t.x == p.1 && t.y == p.2 && nsmbIsSolidTile t.kind evs

/-- Adjacent orthogonal player moves from `(px, py)`. -/
@[expose] def playerAdj (px py : ℕ) : List (ℕ × ℕ) :=
  [(px + 1, py), (px, py + 1)] ++
    (if px > 0 then [(px - 1, py)] else []) ++
    (if py > 0 then [(px, py - 1)] else [])

/-- Allowed Goomba moves `(nx, ny, isVertical)` from `(gx, gy)`. -/
@[expose] def enemyAdj (gx gy : ℕ) : List (ℕ × ℕ × Bool) :=
  [(gx + 1, gy, false)] ++
    (if gx > 0 then [(gx - 1, gy, false)] else []) ++
    (if gy > 0 then [(gx, gy - 1, true)] else [])

/-- Whether location controllers at `(nx, ny)` despawn an arriving enemy. -/
@[expose] def enemyDespawnsAt (locCtrls : List NsmbLocCtrl) (nx ny : ℕ) : Bool :=
  locCtrls.any fun c => !c.onPlayer && c.x == nx && c.y == ny && c.despawnEnemy

/-- Single-step Boolean transition checker for `NsmbState`. -/
@[expose] def nsmbStepBool (lvl : NsmbLevel) (s s' : NsmbState) : Bool :=
  let playerStep :=
    (playerAdj s.px s.py).any fun p =>
      !nsmbTileBlocking lvl s.activeEvents p &&
      !decide (p ∈ s.goombas) &&
      decide (s'.px = p.1 ∧ s'.py = p.2 ∧ s'.goombas = s.goombas ∧
        s'.activeEvents =
          syncZones lvl.zones s.goombas (applyCtrls lvl true p.1 p.2 s.activeEvents))
  let spawnStep :=
    decide (s'.px = s.px ∧ s'.py = s.py) &&
      lvl.spawners.any fun p =>
        !decide (p ∈ s.goombas) &&
        !decide (p = (s.px, s.py)) &&
        !nsmbTileBlocking lvl s.activeEvents p &&
        decide (s'.goombas = p :: s.goombas ∧
          s'.activeEvents = syncZones lvl.zones (p :: s.goombas) s.activeEvents)
  let enemyStep :=
    decide (s'.px = s.px ∧ s'.py = s.py) &&
      (List.range s.goombas.length).any fun i =>
        let g := s.goombas[i]?.getD (0, 0)
        (enemyAdj g.1 g.2).any fun (nx, ny, isVert) =>
          !nsmbTileBlocking lvl s.activeEvents (nx, ny) &&
          !decide ((nx, ny) = (s.px, s.py)) &&
          !decide ((nx, ny) ∈ lvl.spawners) &&
          (isVert || !decide ((nx, ny) ∈ s.goombas)) &&
          let gs' := if enemyDespawnsAt lvl.locCtrls nx ny
            then removeAt s.goombas i else s.goombas.set i (nx, ny)
          decide (s'.goombas = gs' ∧
            s'.activeEvents =
              syncZones lvl.zones gs' (applyCtrls lvl false nx ny s.activeEvents))
  playerStep || spawnStep || enemyStep

/-- Initial dynamic state of an `NsmbLevel`. -/
@[expose] def nsmbInitState (lvl : NsmbLevel) : NsmbState :=
  { px := lvl.start.1
    py := lvl.start.2
    goombas := lvl.initGoombas
    activeEvents := syncZones lvl.zones lvl.initGoombas lvl.initEvents }

/-- Multi-step valid execution trace from `cur`. -/
@[expose] def validNsmbTrace (lvl : NsmbLevel) (cur : NsmbState) : List NsmbState → Bool
  | [] => true
  | s :: rest => nsmbStepBool lvl cur s && validNsmbTrace lvl s rest

/-- Unfolding equation for `removeAt`. -/
theorem removeAt_eq {α : Type*} (l : List α) (i : ℕ) :
    removeAt l i = l.take i ++ l.drop (i + 1) := rfl

/-- Unfolding equation for `applyLocCtrls`. -/
theorem applyLocCtrls_eq (locCtrls : List NsmbLocCtrl) (isPlayer : Bool) (x y : ℕ)
    (evs : List ℕ) :
    applyLocCtrls locCtrls isPlayer x y evs =
      locCtrls.foldl
        (fun acc c => if c.onPlayer == isPlayer && c.x == x && c.y == y
          then setEv c.targetEv c.setTo acc else acc)
        evs := rfl

/-- Unfolding equation for `applyEvCtrls`. -/
theorem applyEvCtrls_eq (evCtrls : List NsmbEvCtrl) (evs evs1 : List ℕ) :
    applyEvCtrls evCtrls evs evs1 =
      evCtrls.foldl
        (fun acc c =>
          let wasOn := decide (c.triggerEv ∈ evs)
          let nowOn := decide (c.triggerEv ∈ evs1)
          if wasOn != c.onState && nowOn == c.onState then setEv c.targetEv c.setTo acc else acc)
        evs1 := rfl

/-- Unfolding equation for `applyCtrls`. -/
theorem applyCtrls_eq (lvl : NsmbLevel) (isPlayer : Bool) (x y : ℕ) (evs : List ℕ) :
    applyCtrls lvl isPlayer x y evs =
      applyEvCtrls lvl.evCtrls evs (applyLocCtrls lvl.locCtrls isPlayer x y evs) := rfl

/-- Unfolding equation for `syncZones`. -/
theorem syncZones_eq (zones : List NsmbZone) (gs : List (ℕ × ℕ)) (evs : List ℕ) :
    syncZones zones gs evs =
      zones.foldl
        (fun acc z => setEv z.ev (z.tiles.any fun p => decide (p ∈ gs)) acc)
        evs := rfl

/-- Unfolding equation for `openWhenTrue`. -/
theorem openWhenTrue_eq (ev : ℕ) : openWhenTrue ev = NsmbTileKind.eventBlock ev false := rfl

/-- Unfolding equation for `openWhenFalse`. -/
theorem openWhenFalse_eq (ev : ℕ) : openWhenFalse ev = NsmbTileKind.eventBlock ev true := rfl

/-- Unfolding equation for `nsmbIsSolidTile`. -/
theorem nsmbIsSolidTile_eq (k : NsmbTileKind) (evs : List ℕ) :
    nsmbIsSolidTile k evs =
      match k with
      | .air => false
      | .solid => true
      | .eventBlock ev b => decide (ev ∈ evs) == b := rfl

/-- Unfolding equation for `nsmbTileBlocking`. -/
theorem nsmbTileBlocking_eq (lvl : NsmbLevel) (evs : List ℕ) (p : ℕ × ℕ) :
    nsmbTileBlocking lvl evs p =
      (!(decide (p.1 < lvl.width) && decide (p.2 < lvl.height)) ||
        lvl.tiles.any fun t => t.x == p.1 && t.y == p.2 && nsmbIsSolidTile t.kind evs) := rfl

/-- Unfolding equation for `playerAdj`. -/
theorem playerAdj_eq (px py : ℕ) :
    playerAdj px py =
      [(px + 1, py), (px, py + 1)] ++
        (if px > 0 then [(px - 1, py)] else []) ++
        (if py > 0 then [(px, py - 1)] else []) := rfl

/-- Unfolding equation for `enemyAdj`. -/
theorem enemyAdj_eq (gx gy : ℕ) :
    enemyAdj gx gy =
      [(gx + 1, gy, false)] ++
        (if gx > 0 then [(gx - 1, gy, false)] else []) ++
        (if gy > 0 then [(gx, gy - 1, true)] else []) := rfl

/-- Unfolding equation for `enemyDespawnsAt`. -/
theorem enemyDespawnsAt_eq (locCtrls : List NsmbLocCtrl) (nx ny : ℕ) :
    enemyDespawnsAt locCtrls nx ny =
      locCtrls.any fun c => !c.onPlayer && c.x == nx && c.y == ny && c.despawnEnemy := rfl

/-- Unfolding equation for `nsmbStepBool`. -/
theorem nsmbStepBool_eq (lvl : NsmbLevel) (s s' : NsmbState) :
    nsmbStepBool lvl s s' =
      (let playerStep :=
         (playerAdj s.px s.py).any fun p =>
           !nsmbTileBlocking lvl s.activeEvents p &&
           !decide (p ∈ s.goombas) &&
           decide (s'.px = p.1 ∧ s'.py = p.2 ∧ s'.goombas = s.goombas ∧
             s'.activeEvents =
               syncZones lvl.zones s.goombas (applyCtrls lvl true p.1 p.2 s.activeEvents))
       let spawnStep :=
         decide (s'.px = s.px ∧ s'.py = s.py) &&
           lvl.spawners.any fun p =>
             !decide (p ∈ s.goombas) &&
             !decide (p = (s.px, s.py)) &&
             !nsmbTileBlocking lvl s.activeEvents p &&
             decide (s'.goombas = p :: s.goombas ∧
               s'.activeEvents = syncZones lvl.zones (p :: s.goombas) s.activeEvents)
       let enemyStep :=
         decide (s'.px = s.px ∧ s'.py = s.py) &&
           (List.range s.goombas.length).any fun i =>
             let g := s.goombas[i]?.getD (0, 0)
             (enemyAdj g.1 g.2).any fun (nx, ny, isVert) =>
               !nsmbTileBlocking lvl s.activeEvents (nx, ny) &&
               !decide ((nx, ny) = (s.px, s.py)) &&
               !decide ((nx, ny) ∈ lvl.spawners) &&
               (isVert || !decide ((nx, ny) ∈ s.goombas)) &&
               let gs' := if enemyDespawnsAt lvl.locCtrls nx ny
                 then removeAt s.goombas i else s.goombas.set i (nx, ny)
               decide (s'.goombas = gs' ∧
                 s'.activeEvents =
                   syncZones lvl.zones gs' (applyCtrls lvl false nx ny s.activeEvents))
       playerStep || spawnStep || enemyStep) := rfl

/-- Unfolding equation for `nsmbInitState`. -/
theorem nsmbInitState_eq (lvl : NsmbLevel) :
    nsmbInitState lvl =
      { px := lvl.start.1
        py := lvl.start.2
        goombas := lvl.initGoombas
        activeEvents := syncZones lvl.zones lvl.initGoombas lvl.initEvents } := rfl

/-- Equation lemma for `validNsmbTrace` on the empty trace. -/
theorem validNsmbTrace_nil (lvl : NsmbLevel) (cur : NsmbState) :
    validNsmbTrace lvl cur [] = true := rfl

/-- Equation lemma for `validNsmbTrace` on a cons trace. -/
theorem validNsmbTrace_cons (lvl : NsmbLevel) (cur s : NsmbState) (rest : List NsmbState) :
    validNsmbTrace lvl cur (s :: rest) =
      (nsmbStepBool lvl cur s && validNsmbTrace lvl s rest) := rfl

/-- Goal reachability predicate for a game in the *New Super Mario Bros.* series. -/
@[expose] def NsmbReachable (game : NsmbGame) (lvl : NsmbLevel) : Prop :=
  lvl.game = game ∧
    ∃ tr : List NsmbState,
      validNsmbTrace lvl (nsmbInitState lvl) tr = true ∧
      let last := tr.getLastD (nsmbInitState lvl)
      last.px = lvl.goal.1 ∧ last.py = lvl.goal.2

end NsmbGameModel

section NsmbPrimcodable

/-- Encoding equivalence for `NsmbGame`. -/
@[expose] def nsmbGameEquiv : NsmbGame ≃ Fin 4 where
  toFun
    | .ds => 0
    | .wii => 1
    | .u => 2
    | .two => 3
  invFun i := match i.1 with
    | 0 => .ds
    | 1 => .wii
    | 2 => .u
    | _ => .two
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instPrimcodableNsmbGame : Primcodable NsmbGame :=
  Primcodable.ofEquiv _ nsmbGameEquiv

/-- Encoding equivalence for `NsmbTileKind`. -/
@[expose] def nsmbTileKindEquiv : NsmbTileKind ≃ Unit ⊕ Unit ⊕ (ℕ × Bool) where
  toFun
    | .air => Sum.inl ()
    | .solid => Sum.inr (Sum.inl ())
    | .eventBlock ev b => Sum.inr (Sum.inr (ev, b))
  invFun
    | Sum.inl () => .air
    | Sum.inr (Sum.inl ()) => .solid
    | Sum.inr (Sum.inr (ev, b)) => .eventBlock ev b
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with u | u | ⟨ev, b⟩ <;> rfl

instance instPrimcodableNsmbTileKind : Primcodable NsmbTileKind :=
  Primcodable.ofEquiv _ nsmbTileKindEquiv

/-- Encoding equivalence for `NsmbTile`. -/
@[expose] def nsmbTileEquiv : NsmbTile ≃ ℕ × ℕ × NsmbTileKind where
  toFun t := (t.x, t.y, t.kind)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableNsmbTile : Primcodable NsmbTile :=
  Primcodable.ofEquiv _ nsmbTileEquiv

/-- Encoding equivalence for `NsmbLocCtrl`. -/
@[expose] def nsmbLocCtrlEquiv : NsmbLocCtrl ≃ (ℕ × ℕ) × (ℕ × Bool × Bool × Bool) where
  toFun c := ((c.x, c.y), (c.targetEv, c.setTo, c.onPlayer, c.despawnEnemy))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableNsmbLocCtrl : Primcodable NsmbLocCtrl :=
  Primcodable.ofEquiv _ nsmbLocCtrlEquiv

/-- Encoding equivalence for `NsmbEvCtrl`. -/
@[expose] def nsmbEvCtrlEquiv : NsmbEvCtrl ≃ (ℕ × Bool) × (ℕ × Bool) where
  toFun c := ((c.triggerEv, c.onState), (c.targetEv, c.setTo))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableNsmbEvCtrl : Primcodable NsmbEvCtrl :=
  Primcodable.ofEquiv _ nsmbEvCtrlEquiv

/-- Encoding equivalence for `NsmbZone`. -/
@[expose] def nsmbZoneEquiv : NsmbZone ≃ ℕ × List (ℕ × ℕ) where
  toFun z := (z.ev, z.tiles)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableNsmbZone : Primcodable NsmbZone :=
  Primcodable.ofEquiv _ nsmbZoneEquiv

/-- Encoding equivalence for `NsmbLevel`. -/
@[expose] def nsmbLevelEquiv :
    NsmbLevel ≃ (NsmbGame × ℕ × ℕ) ×
      (List NsmbTile × List NsmbLocCtrl × List NsmbEvCtrl × List NsmbZone) ×
      (List (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ) × List ℕ) where
  toFun l := ((l.game, l.width, l.height),
    (l.tiles, l.locCtrls, l.evCtrls, l.zones),
    (l.spawners, l.start, l.goal, l.initGoombas, l.initEvents))
  invFun p :=
    ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1.1, p.2.1.2.1, p.2.1.2.2.1, p.2.1.2.2.2,
      p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableNsmbLevel : Primcodable NsmbLevel :=
  Primcodable.ofEquiv _ nsmbLevelEquiv

/-- Encoding equivalence for `NsmbState`. -/
@[expose] def nsmbStateEquiv : NsmbState ≃ ℕ × ℕ × List (ℕ × ℕ) × List ℕ where
  toFun s := (s.px, s.py, s.goombas, s.activeEvents)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableNsmbState : Primcodable NsmbState :=
  Primcodable.ofEquiv _ nsmbStateEquiv

end NsmbPrimcodable

section NsmbREPred

private theorem primrec_listMem {α : Type*} [Primcodable α] :
    PrimrecPred fun p : α × List α => p.1 ∈ p.2 := by
  classical
  have h : Primrec fun p : α × List α => p.2.any fun b => decide (p.1 = b) :=
    Primrec.list_any Primrec.snd
      ((Primrec.eq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).decide).to₂
  exact (Primrec.eq.comp h (Primrec.const true)).of_eq fun p => by simp

private theorem primrec_setEv :
    Primrec fun p : (ℕ × Bool) × List ℕ => setEv p.1.1 p.1.2 p.2 := by
  have hev : Primrec fun p : (ℕ × Bool) × List ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have hb : Primrec fun p : (ℕ × Bool) × List ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have hevs : Primrec fun p : (ℕ × Bool) × List ℕ => p.2 := Primrec.snd
  have hmem := primrec_listMem.comp (Primrec.pair hev hevs)
  have htrue := Primrec.ite hmem hevs (Primrec.list_cons.comp hev hevs)
  have hfalse : Primrec fun p : (ℕ × Bool) × List ℕ => p.2.filter (· != p.1.1) := by
    have hitem : Primrec₂ fun (p : (ℕ × Bool) × List ℕ) (x : ℕ) =>
        if x != p.1.1 then [x] else [] :=
      (Primrec.ite ((Primrec.eq.comp Primrec.snd (hev.comp Primrec.fst)).not)
        (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
        (Primrec.const [])).to₂.of_eq fun p a => by
          by_cases h : a = p.1.1 <;> simp [h, bne_iff_ne]
    have hfl := Primrec.list_flatMap hevs hitem
    refine hfl.of_eq fun p => ?_
    induction p.2 with
    | nil => rfl
    | cons a l ih =>
      simp only [List.flatMap_cons, List.filter_cons, ih]
      cases (a != p.1.1) <;> simp
  exact (Primrec.ite (Primrec.eq.comp hb (Primrec.const true)) htrue hfalse).of_eq fun p => by
    cases p.1.2 <;> simp [setEv]

private theorem primrec_lvlGame : Primrec NsmbLevel.game :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.of_equiv (e := nsmbLevelEquiv)))

private theorem primrec_lvlWidth : Primrec NsmbLevel.width :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.of_equiv (e := nsmbLevelEquiv))))

private theorem primrec_lvlHeight : Primrec NsmbLevel.height :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.of_equiv (e := nsmbLevelEquiv))))

private theorem primrec_lvlTiles : Primrec NsmbLevel.tiles :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := nsmbLevelEquiv))))

private theorem primrec_lvlLocCtrls : Primrec NsmbLevel.locCtrls :=
  Primrec.fst.comp (Primrec.snd.comp
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := nsmbLevelEquiv)))))

private theorem primrec_lvlEvCtrls : Primrec NsmbLevel.evCtrls :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := nsmbLevelEquiv))))))

private theorem primrec_lvlZones : Primrec NsmbLevel.zones :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := nsmbLevelEquiv))))))

private theorem primrec_lvlSpawners : Primrec NsmbLevel.spawners :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := nsmbLevelEquiv))))

private theorem primrec_lvlStart : Primrec NsmbLevel.start :=
  Primrec.fst.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := nsmbLevelEquiv)))))

private theorem primrec_lvlGoal : Primrec NsmbLevel.goal :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := nsmbLevelEquiv))))))

private theorem primrec_lvlInitGoombas : Primrec NsmbLevel.initGoombas :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := nsmbLevelEquiv)))))))

private theorem primrec_lvlInitEvents : Primrec NsmbLevel.initEvents :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := nsmbLevelEquiv)))))))

private theorem primrec_applyLocCtrls :
    Primrec fun t : (List NsmbLocCtrl × Bool × ℕ × ℕ) × List ℕ =>
      applyLocCtrls t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2 t.2 := by
  have hstep : Primrec₂ fun (t : (List NsmbLocCtrl × Bool × ℕ × ℕ) × List ℕ)
      (ac : List ℕ × NsmbLocCtrl) =>
      if ac.2.onPlayer == t.1.2.1 && ac.2.x == t.1.2.2.1 && ac.2.y == t.1.2.2.2
      then setEv ac.2.targetEv ac.2.setTo ac.1 else ac.1 := by
    have hac2 : Primrec fun z : ((List NsmbLocCtrl × Bool × ℕ × ℕ) × List ℕ) ×
        (List ℕ × NsmbLocCtrl) => z.2.2 := Primrec.snd.comp Primrec.snd
    have hc := Primrec.fst.comp ((Primrec.of_equiv (e := nsmbLocCtrlEquiv)).comp hac2)
    have hc2 := Primrec.snd.comp ((Primrec.of_equiv (e := nsmbLocCtrlEquiv)).comp hac2)
    have hcx := Primrec.fst.comp hc
    have hcy := Primrec.snd.comp hc
    have hct := Primrec.fst.comp hc2
    have hcs := Primrec.fst.comp (Primrec.snd.comp hc2)
    have hcp := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hc2))
    have hacc : Primrec fun z : ((List NsmbLocCtrl × Bool × ℕ × ℕ) × List ℕ) ×
        (List ℕ × NsmbLocCtrl) => z.2.1 := Primrec.fst.comp Primrec.snd
    have hp : Primrec fun z : ((List NsmbLocCtrl × Bool × ℕ × ℕ) × List ℕ) ×
        (List ℕ × NsmbLocCtrl) => z.1.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hx : Primrec fun z : ((List NsmbLocCtrl × Bool × ℕ × ℕ) × List ℕ) ×
        (List ℕ × NsmbLocCtrl) => z.1.1.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    have hy : Primrec fun z : ((List NsmbLocCtrl × Bool × ℕ × ℕ) × List ℕ) ×
        (List ℕ × NsmbLocCtrl) => z.1.1.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    have hcond : PrimrecPred fun z : ((List NsmbLocCtrl × Bool × ℕ × ℕ) × List ℕ) ×
        (List ℕ × NsmbLocCtrl) => z.2.2.onPlayer = z.1.1.2.1 ∧
          z.2.2.x = z.1.1.2.2.1 ∧ z.2.2.y = z.1.1.2.2.2 :=
      (Primrec.eq.comp hcp hp).and ((Primrec.eq.comp hcx hx).and (Primrec.eq.comp hcy hy))
    exact (Primrec.ite hcond (primrec_setEv.comp (Primrec.pair (Primrec.pair hct hcs) hacc))
      hacc).to₂.of_eq fun _ _ => by simp [nsmbLocCtrlEquiv, and_assoc]
  exact (Primrec.list_foldl (Primrec.fst.comp Primrec.fst) Primrec.snd hstep).of_eq fun _ => rfl

private theorem primrec_applyEvCtrls :
    Primrec fun t : (List NsmbEvCtrl × List ℕ) × List ℕ =>
      applyEvCtrls t.1.1 t.1.2 t.2 := by
  have hstep : Primrec₂ fun (t : (List NsmbEvCtrl × List ℕ) × List ℕ)
      (ac : List ℕ × NsmbEvCtrl) =>
      let wasOn := decide (ac.2.triggerEv ∈ t.1.2)
      let nowOn := decide (ac.2.triggerEv ∈ t.2)
      if wasOn != ac.2.onState && nowOn == ac.2.onState
      then setEv ac.2.targetEv ac.2.setTo ac.1 else ac.1 := by
    have hac2 : Primrec fun z : ((List NsmbEvCtrl × List ℕ) × List ℕ) ×
        (List ℕ × NsmbEvCtrl) => z.2.2 := Primrec.snd.comp Primrec.snd
    have hc := (Primrec.of_equiv (e := nsmbEvCtrlEquiv)).comp hac2
    have htrig := Primrec.fst.comp (Primrec.fst.comp hc)
    have hon := Primrec.snd.comp (Primrec.fst.comp hc)
    have htgt := Primrec.fst.comp (Primrec.snd.comp hc)
    have hset := Primrec.snd.comp (Primrec.snd.comp hc)
    have hacc : Primrec fun z : ((List NsmbEvCtrl × List ℕ) × List ℕ) ×
        (List ℕ × NsmbEvCtrl) => z.2.1 := Primrec.fst.comp Primrec.snd
    have hevs : Primrec fun z : ((List NsmbEvCtrl × List ℕ) × List ℕ) ×
        (List ℕ × NsmbEvCtrl) => z.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hevs1 : Primrec fun z : ((List NsmbEvCtrl × List ℕ) × List ℕ) ×
        (List ℕ × NsmbEvCtrl) => z.1.2 := Primrec.snd.comp Primrec.fst
    have hwas := (primrec_listMem.comp (Primrec.pair htrig hevs)).decide
    have hnow := (primrec_listMem.comp (Primrec.pair htrig hevs1)).decide
    have hcond := ((Primrec.eq.comp hwas hon).not).and (Primrec.eq.comp hnow hon)
    exact (Primrec.ite hcond (primrec_setEv.comp (Primrec.pair (Primrec.pair htgt hset) hacc))
      hacc).to₂.of_eq fun _ _ => by
        dsimp [nsmbEvCtrlEquiv]
        refine if_congr (iff_of_eq ?_) rfl rfl
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
        congr 2
  exact (Primrec.list_foldl (Primrec.fst.comp Primrec.fst) Primrec.snd hstep).of_eq fun _ => rfl

private theorem primrec_applyCtrls :
    Primrec fun t : (NsmbLevel × Bool × ℕ × ℕ) × List ℕ =>
      applyCtrls t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2 t.2 :=
  (primrec_applyEvCtrls.comp
    (Primrec.pair
      (Primrec.pair (primrec_lvlEvCtrls.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (primrec_applyLocCtrls.comp
        (Primrec.pair
          (Primrec.pair (primrec_lvlLocCtrls.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst))
          Primrec.snd)))).of_eq fun _ => rfl

private theorem primrec_syncZones :
    Primrec fun t : (List NsmbZone × List (ℕ × ℕ)) × List ℕ =>
      syncZones t.1.1 t.1.2 t.2 := by
  have hstep : Primrec₂ fun (t : (List NsmbZone × List (ℕ × ℕ)) × List ℕ)
      (ac : List ℕ × NsmbZone) =>
      setEv ac.2.ev (ac.2.tiles.any fun p => decide (p ∈ t.1.2)) ac.1 := by
    have hac2 : Primrec fun z : ((List NsmbZone × List (ℕ × ℕ)) × List ℕ) ×
        (List ℕ × NsmbZone) => z.2.2 := Primrec.snd.comp Primrec.snd
    have hz := (Primrec.of_equiv (e := nsmbZoneEquiv)).comp hac2
    have hev := Primrec.fst.comp hz
    have htiles := Primrec.snd.comp hz
    have hgs : Primrec fun z : ((List NsmbZone × List (ℕ × ℕ)) × List ℕ) ×
        (List ℕ × NsmbZone) => z.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hany : Primrec fun z : ((List NsmbZone × List (ℕ × ℕ)) × List ℕ) ×
        (List ℕ × NsmbZone) => z.2.2.tiles.any fun p => decide (p ∈ z.1.1.2) :=
      Primrec.list_any htiles
        (primrec_listMem.comp (Primrec.pair Primrec.snd (hgs.comp Primrec.fst))).decide.to₂
    exact (primrec_setEv.comp (Primrec.pair (Primrec.pair hev hany)
      (Primrec.fst.comp Primrec.snd))).to₂.of_eq fun _ _ => rfl
  exact (Primrec.list_foldl (Primrec.fst.comp Primrec.fst) Primrec.snd hstep).of_eq fun _ => rfl

private theorem primrec_nsmbIsSolidTile :
    Primrec fun z : NsmbTileKind × List ℕ => nsmbIsSolidTile z.1 z.2 := by
  have hk : Primrec fun z : NsmbTileKind × List ℕ => nsmbTileKindEquiv z.1 :=
    (Primrec.of_equiv (e := nsmbTileKindEquiv)).comp Primrec.fst
  have hbr2 : Primrec₂ fun (z : NsmbTileKind × List ℕ) (p : ℕ × Bool) =>
      decide (p.1 ∈ z.2) == p.2 :=
    (Primrec.eq.comp
      (primrec_listMem.comp (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.fst))).decide
      (Primrec.snd.comp Primrec.snd)).decide.to₂
  have hs := Primrec.sumCasesOn hk (Primrec.const false).to₂
    (Primrec.sumCasesOn Primrec.snd (Primrec.const true).to₂
      (hbr2.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂
  refine hs.of_eq fun z => ?_
  cases z.1 <;> rfl

private theorem primrec_nsmbTileBlocking :
    Primrec fun t : (NsmbLevel × List ℕ) × (ℕ × ℕ) => nsmbTileBlocking t.1.1 t.1.2 t.2 := by
  have hlvl : Primrec fun t : (NsmbLevel × List ℕ) × (ℕ × ℕ) => t.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hevs : Primrec fun t : (NsmbLevel × List ℕ) × (ℕ × ℕ) => t.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hp : Primrec fun t : (NsmbLevel × List ℕ) × (ℕ × ℕ) => t.2 := Primrec.snd
  have hoob : Primrec fun t : (NsmbLevel × List ℕ) × (ℕ × ℕ) =>
      !(decide (t.2.1 < t.1.1.width) && decide (t.2.2 < t.1.1.height)) :=
    (((Primrec.nat_lt.comp (Primrec.fst.comp hp) (primrec_lvlWidth.comp hlvl)).and
      (Primrec.nat_lt.comp (Primrec.snd.comp hp) (primrec_lvlHeight.comp hlvl))).not).decide.of_eq
      fun t => by
        by_cases h1 : t.2.1 < t.1.1.width <;> by_cases h2 : t.2.2 < t.1.1.height <;>
          simp [h1, h2]
  have hsolid : Primrec₂ fun (t : (NsmbLevel × List ℕ) × (ℕ × ℕ)) (tile : NsmbTile) =>
      tile.x == t.2.1 && tile.y == t.2.2 && nsmbIsSolidTile tile.kind t.1.2 := by
    have hsnd : Primrec fun z : ((NsmbLevel × List ℕ) × (ℕ × ℕ)) × NsmbTile => z.2 := Primrec.snd
    have ht := (Primrec.of_equiv (e := nsmbTileEquiv)).comp hsnd
    have htx := Primrec.fst.comp ht
    have hty := Primrec.fst.comp (Primrec.snd.comp ht)
    have htk := Primrec.snd.comp (Primrec.snd.comp ht)
    have hsk := primrec_nsmbIsSolidTile.comp (Primrec.pair htk (hevs.comp Primrec.fst))
    exact ((Primrec.eq.comp htx (Primrec.fst.comp (hp.comp Primrec.fst))).and
      ((Primrec.eq.comp hty (Primrec.snd.comp (hp.comp Primrec.fst))).and
        (Primrec.eq.comp hsk (Primrec.const true)))).decide.to₂.of_eq fun _ _ => by
          apply Bool.eq_iff_iff.2; simp only [nsmbTileEquiv, and_assoc, Bool.and_eq_true,
            beq_iff_eq]; exact decide_eq_true_iff
  have hany := Primrec.list_any (primrec_lvlTiles.comp hlvl) hsolid
  have hor : Primrec₂ fun (a b : Bool) => a || b :=
    (Primrec.cond Primrec.fst (Primrec.const true) Primrec.snd).to₂.of_eq fun a b => by
      cases a <;> rfl
  exact (hor.comp hoob hany).of_eq fun _ => rfl

private theorem primrec_spx : Primrec NsmbState.px :=
  Primrec.fst.comp (Primrec.of_equiv (e := nsmbStateEquiv))

private theorem primrec_spy : Primrec NsmbState.py :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := nsmbStateEquiv)))

private theorem primrec_sgoombas : Primrec NsmbState.goombas :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := nsmbStateEquiv))))

private theorem primrec_sactiveEvents : Primrec NsmbState.activeEvents :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := nsmbStateEquiv))))

private theorem primrec_playerAdj : Primrec₂ playerAdj := by
  have h0 : Primrec fun p : ℕ × ℕ => [(p.1 + 1, p.2), (p.1, p.2 + 1)] :=
    Primrec.list_cons.comp (Primrec.pair (Primrec.succ.comp Primrec.fst) Primrec.snd)
      (Primrec.list_cons.comp (Primrec.pair Primrec.fst (Primrec.succ.comp Primrec.snd))
        (Primrec.const []))
  have h1 : Primrec fun p : ℕ × ℕ => if p.1 > 0 then [(p.1 - 1, p.2)] else [] :=
    Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) Primrec.fst)
      (Primrec.list_cons.comp
        (Primrec.pair (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)) Primrec.snd)
        (Primrec.const []))
      (Primrec.const [])
  have h2 : Primrec fun p : ℕ × ℕ => if p.2 > 0 then [(p.1, p.2 - 1)] else [] :=
    Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd)
      (Primrec.list_cons.comp
        (Primrec.pair Primrec.fst (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))
        (Primrec.const []))
      (Primrec.const [])
  exact (Primrec.list_append.comp (Primrec.list_append.comp h0 h1) h2).to₂.of_eq fun _ _ => rfl

private theorem primrec_enemyAdj : Primrec₂ enemyAdj := by
  have h0 : Primrec fun p : ℕ × ℕ => [(p.1 + 1, p.2, false)] :=
    Primrec.list_cons.comp
      (Primrec.pair (Primrec.succ.comp Primrec.fst)
        (Primrec.pair Primrec.snd (Primrec.const false)))
      (Primrec.const [])
  have h1 : Primrec fun p : ℕ × ℕ => if p.1 > 0 then [(p.1 - 1, p.2, false)] else [] :=
    Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) Primrec.fst)
      (Primrec.list_cons.comp
        (Primrec.pair (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))
          (Primrec.pair Primrec.snd (Primrec.const false)))
        (Primrec.const []))
      (Primrec.const [])
  have h2 : Primrec fun p : ℕ × ℕ => if p.2 > 0 then [(p.1, p.2 - 1, true)] else [] :=
    Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd)
      (Primrec.list_cons.comp
        (Primrec.pair Primrec.fst
          (Primrec.pair (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)) (Primrec.const true)))
        (Primrec.const []))
      (Primrec.const [])
  exact (Primrec.list_append.comp (Primrec.list_append.comp h0 h1) h2).to₂.of_eq fun _ _ => rfl

private theorem primrec_enemyDespawnsAt :
    Primrec fun t : List NsmbLocCtrl × ℕ × ℕ => enemyDespawnsAt t.1 t.2.1 t.2.2 := by
  refine (Primrec.list_any Primrec.fst ?_).of_eq fun _ => rfl
  have hsnd : Primrec fun z : (List NsmbLocCtrl × ℕ × ℕ) × NsmbLocCtrl => z.2 := Primrec.snd
  have hc := (Primrec.of_equiv (e := nsmbLocCtrlEquiv)).comp hsnd
  have hcx := Primrec.fst.comp (Primrec.fst.comp hc)
  have hcy := Primrec.snd.comp (Primrec.fst.comp hc)
  have hcp := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc)))
  have hcd := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc)))
  have hnx : Primrec fun z : (List NsmbLocCtrl × ℕ × ℕ) × NsmbLocCtrl => z.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hny : Primrec fun z : (List NsmbLocCtrl × ℕ × ℕ) × NsmbLocCtrl => z.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact ((Primrec.eq.comp hcp (Primrec.const false)).and
    ((Primrec.eq.comp hcx hnx).and ((Primrec.eq.comp hcy hny).and
      (Primrec.eq.comp hcd (Primrec.const true))))).decide.to₂.of_eq fun _ _ => by
        apply Bool.eq_iff_iff.2; simp only [nsmbLocCtrlEquiv, and_assoc, Bool.and_eq_true,
          beq_iff_eq, Bool.not_eq_true']; exact decide_eq_true_iff

private theorem primrec_nsmbPlayerStep :
    Primrec fun q : NsmbLevel × NsmbState × NsmbState =>
      (playerAdj q.2.1.px q.2.1.py).any fun p =>
        !nsmbTileBlocking q.1 q.2.1.activeEvents p &&
        !decide (p ∈ q.2.1.goombas) &&
        decide (q.2.2.px = p.1 ∧ q.2.2.py = p.2 ∧ q.2.2.goombas = q.2.1.goombas ∧
          q.2.2.activeEvents = syncZones q.1.zones q.2.1.goombas
            (applyCtrls q.1 true p.1 p.2 q.2.1.activeEvents)) := by
  refine Primrec.list_any (primrec_playerAdj.comp (primrec_spx.comp (Primrec.fst.comp Primrec.snd))
    (primrec_spy.comp (Primrec.fst.comp Primrec.snd))) ?_
  have hlvl : Primrec fun z : (NsmbLevel × NsmbState × NsmbState) × (ℕ × ℕ) => z.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hs : Primrec fun z : (NsmbLevel × NsmbState × NsmbState) × (ℕ × ℕ) => z.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hs' : Primrec fun z : (NsmbLevel × NsmbState × NsmbState) × (ℕ × ℕ) => z.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hblk : Primrec fun z : (NsmbLevel × NsmbState × NsmbState) × (ℕ × ℕ) =>
      nsmbTileBlocking z.1.1 z.1.2.1.activeEvents z.2 :=
    (primrec_nsmbTileBlocking.comp
      (Primrec.pair (Primrec.pair hlvl (primrec_sactiveEvents.comp hs)) Primrec.snd)).of_eq
      fun _ => rfl
  have hocc : PrimrecPred fun z : (NsmbLevel × NsmbState × NsmbState) × (ℕ × ℕ) =>
      z.2 ∈ z.1.2.1.goombas :=
    (primrec_listMem.comp (Primrec.pair Primrec.snd (primrec_sgoombas.comp hs))).of_eq
      fun _ => Iff.rfl
  have hevs : Primrec fun z : (NsmbLevel × NsmbState × NsmbState) × (ℕ × ℕ) =>
      syncZones z.1.1.zones z.1.2.1.goombas
        (applyCtrls z.1.1 true z.2.1 z.2.2 z.1.2.1.activeEvents) :=
    (primrec_syncZones.comp (Primrec.pair
      (Primrec.pair (primrec_lvlZones.comp hlvl) (primrec_sgoombas.comp hs))
      (primrec_applyCtrls.comp (Primrec.pair
        (Primrec.pair hlvl (Primrec.pair (Primrec.const true) Primrec.snd))
        (primrec_sactiveEvents.comp hs))))).of_eq fun _ => rfl
  have hcond : PrimrecPred fun z : (NsmbLevel × NsmbState × NsmbState) × (ℕ × ℕ) =>
      nsmbTileBlocking z.1.1 z.1.2.1.activeEvents z.2 = false ∧
      ¬(z.2 ∈ z.1.2.1.goombas) ∧
      (z.1.2.2.px = z.2.1 ∧ z.1.2.2.py = z.2.2 ∧
        z.1.2.2.goombas = z.1.2.1.goombas ∧
        z.1.2.2.activeEvents = syncZones z.1.1.zones z.1.2.1.goombas
          (applyCtrls z.1.1 true z.2.1 z.2.2 z.1.2.1.activeEvents)) :=
    (Primrec.eq.comp hblk (Primrec.const false)).and (hocc.not.and
      ((Primrec.eq.comp (primrec_spx.comp hs') (Primrec.fst.comp Primrec.snd)).and
      ((Primrec.eq.comp (primrec_spy.comp hs') (Primrec.snd.comp Primrec.snd)).and
      ((Primrec.eq.comp (primrec_sgoombas.comp hs') (primrec_sgoombas.comp hs)).and
      (Primrec.eq.comp (primrec_sactiveEvents.comp hs') hevs)))))
  exact hcond.decide.to₂.of_eq fun z p => by
    cases nsmbTileBlocking z.1 z.2.1.activeEvents p <;> simp

private theorem primrec_nsmbSpawnStep :
    Primrec fun q : NsmbLevel × NsmbState × NsmbState =>
      decide (q.2.2.px = q.2.1.px ∧ q.2.2.py = q.2.1.py) &&
        q.1.spawners.any fun p =>
          !decide (p ∈ q.2.1.goombas) &&
          !decide (p = (q.2.1.px, q.2.1.py)) &&
          !nsmbTileBlocking q.1 q.2.1.activeEvents p &&
          decide (q.2.2.goombas = p :: q.2.1.goombas ∧
            q.2.2.activeEvents = syncZones q.1.zones (p :: q.2.1.goombas) q.2.1.activeEvents) := by
  have hlvl : Primrec fun q : NsmbLevel × NsmbState × NsmbState => q.1 := Primrec.fst
  have hs : Primrec fun q : NsmbLevel × NsmbState × NsmbState => q.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hs' : Primrec fun q : NsmbLevel × NsmbState × NsmbState => q.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hxy : PrimrecPred fun q : NsmbLevel × NsmbState × NsmbState =>
      q.2.2.px = q.2.1.px ∧ q.2.2.py = q.2.1.py :=
    (Primrec.eq.comp (primrec_spx.comp hs') (primrec_spx.comp hs)).and
      (Primrec.eq.comp (primrec_spy.comp hs') (primrec_spy.comp hs))
  have hany : Primrec fun q : NsmbLevel × NsmbState × NsmbState =>
      q.1.spawners.any fun p =>
        !decide (p ∈ q.2.1.goombas) &&
        !decide (p = (q.2.1.px, q.2.1.py)) &&
        !nsmbTileBlocking q.1 q.2.1.activeEvents p &&
        decide (q.2.2.goombas = p :: q.2.1.goombas ∧
          q.2.2.activeEvents = syncZones q.1.zones (p :: q.2.1.goombas) q.2.1.activeEvents) := by
    refine Primrec.list_any (primrec_lvlSpawners.comp hlvl) ?_
    have hl : Primrec fun z : (NsmbLevel × NsmbState × NsmbState) × (ℕ × ℕ) => z.1.1 :=
      hlvl.comp Primrec.fst
    have h0 : Primrec fun z : (NsmbLevel × NsmbState × NsmbState) × (ℕ × ℕ) => z.1.2.1 :=
      hs.comp Primrec.fst
    have h1 : Primrec fun z : (NsmbLevel × NsmbState × NsmbState) × (ℕ × ℕ) => z.1.2.2 :=
      hs'.comp Primrec.fst
    have hgs' : Primrec fun z : (NsmbLevel × NsmbState × NsmbState) × (ℕ × ℕ) =>
        z.2 :: z.1.2.1.goombas :=
      (Primrec.list_cons.comp Primrec.snd (primrec_sgoombas.comp h0)).of_eq fun _ => rfl
    have hocc : PrimrecPred fun z : (NsmbLevel × NsmbState × NsmbState) × (ℕ × ℕ) =>
        z.2 ∈ z.1.2.1.goombas :=
      (primrec_listMem.comp (Primrec.pair Primrec.snd (primrec_sgoombas.comp h0))).of_eq
        fun _ => Iff.rfl
    have hp0 : PrimrecPred fun z : (NsmbLevel × NsmbState × NsmbState) × (ℕ × ℕ) =>
        z.2 = (z.1.2.1.px, z.1.2.1.py) :=
      (Primrec.eq.comp Primrec.snd (Primrec.pair (primrec_spx.comp h0) (primrec_spy.comp h0))).of_eq
        fun _ => Iff.rfl
    have hblk : Primrec fun z : (NsmbLevel × NsmbState × NsmbState) × (ℕ × ℕ) =>
        nsmbTileBlocking z.1.1 z.1.2.1.activeEvents z.2 :=
      (primrec_nsmbTileBlocking.comp
        (Primrec.pair (Primrec.pair hl (primrec_sactiveEvents.comp h0)) Primrec.snd)).of_eq
        fun _ => rfl
    have hevs : Primrec fun z : (NsmbLevel × NsmbState × NsmbState) × (ℕ × ℕ) =>
        syncZones z.1.1.zones (z.2 :: z.1.2.1.goombas) z.1.2.1.activeEvents :=
      (primrec_syncZones.comp (Primrec.pair
        (Primrec.pair (primrec_lvlZones.comp hl) hgs') (primrec_sactiveEvents.comp h0))).of_eq
        fun _ => rfl
    have hcond := (hocc.not.and (hp0.not.and
      ((Primrec.eq.comp hblk (Primrec.const false)).and
      ((Primrec.eq.comp (primrec_sgoombas.comp h1) hgs').and
      (Primrec.eq.comp (primrec_sactiveEvents.comp h1) hevs)))))
    exact hcond.decide.to₂.of_eq fun q p => by
      cases nsmbTileBlocking q.1 q.2.1.activeEvents p <;> simp [Bool.and_assoc]
  exact (hxy.and (Primrec.eq.comp hany (Primrec.const true))).decide.of_eq fun _ => by simp

private theorem primrec_nsmbEnemyDir :
    Primrec fun z : ((NsmbLevel × NsmbState × NsmbState) × ℕ) × (ℕ × ℕ × Bool) =>
      !nsmbTileBlocking z.1.1.1 z.1.1.2.1.activeEvents (z.2.1, z.2.2.1) &&
      !decide ((z.2.1, z.2.2.1) = (z.1.1.2.1.px, z.1.1.2.1.py)) &&
      !decide ((z.2.1, z.2.2.1) ∈ z.1.1.1.spawners) &&
      (z.2.2.2 || !decide ((z.2.1, z.2.2.1) ∈ z.1.1.2.1.goombas)) &&
      let gs' := if enemyDespawnsAt z.1.1.1.locCtrls z.2.1 z.2.2.1
        then removeAt z.1.1.2.1.goombas z.1.2 else z.1.1.2.1.goombas.set z.1.2 (z.2.1, z.2.2.1)
      decide (z.1.1.2.2.goombas = gs' ∧
        z.1.1.2.2.activeEvents = syncZones z.1.1.1.zones gs'
          (applyCtrls z.1.1.1 false z.2.1 z.2.2.1 z.1.1.2.1.activeEvents)) := by
  have hl : Primrec fun z : ((NsmbLevel × NsmbState × NsmbState) × ℕ) × (ℕ × ℕ × Bool) =>
      z.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have h0 : Primrec fun z : ((NsmbLevel × NsmbState × NsmbState) × ℕ) × (ℕ × ℕ × Bool) =>
      z.1.1.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have h1 : Primrec fun z : ((NsmbLevel × NsmbState × NsmbState) × ℕ) × (ℕ × ℕ × Bool) =>
      z.1.1.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hi : Primrec fun z : ((NsmbLevel × NsmbState × NsmbState) × ℕ) × (ℕ × ℕ × Bool) =>
      z.1.2 := Primrec.snd.comp Primrec.fst
  have hnx : Primrec fun z : ((NsmbLevel × NsmbState × NsmbState) × ℕ) × (ℕ × ℕ × Bool) =>
      z.2.1 := Primrec.fst.comp Primrec.snd
  have hny : Primrec fun z : ((NsmbLevel × NsmbState × NsmbState) × ℕ) × (ℕ × ℕ × Bool) =>
      z.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hv : Primrec fun z : ((NsmbLevel × NsmbState × NsmbState) × ℕ) × (ℕ × ℕ × Bool) =>
      z.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hnxy := Primrec.pair hnx hny
  have hblk : Primrec fun z : ((NsmbLevel × NsmbState × NsmbState) × ℕ) × (ℕ × ℕ × Bool) =>
      nsmbTileBlocking z.1.1.1 z.1.1.2.1.activeEvents (z.2.1, z.2.2.1) :=
    (primrec_nsmbTileBlocking.comp
      (Primrec.pair (Primrec.pair hl (primrec_sactiveEvents.comp h0)) hnxy)).of_eq fun _ => rfl
  have hnp : PrimrecPred fun z : ((NsmbLevel × NsmbState × NsmbState) × ℕ) × (ℕ × ℕ × Bool) =>
      (z.2.1, z.2.2.1) = (z.1.1.2.1.px, z.1.1.2.1.py) :=
    (Primrec.eq.comp hnxy (Primrec.pair (primrec_spx.comp h0) (primrec_spy.comp h0))).of_eq
      fun _ => Iff.rfl
  have hnsp : PrimrecPred fun z : ((NsmbLevel × NsmbState × NsmbState) × ℕ) × (ℕ × ℕ × Bool) =>
      (z.2.1, z.2.2.1) ∈ z.1.1.1.spawners :=
    (primrec_listMem.comp (Primrec.pair hnxy (primrec_lvlSpawners.comp hl))).of_eq
      fun _ => Iff.rfl
  have hnocc : PrimrecPred fun z : ((NsmbLevel × NsmbState × NsmbState) × ℕ) × (ℕ × ℕ × Bool) =>
      (z.2.1, z.2.2.1) ∈ z.1.1.2.1.goombas :=
    (primrec_listMem.comp (Primrec.pair hnxy (primrec_sgoombas.comp h0))).of_eq
      fun _ => Iff.rfl
  have hdesp : Primrec fun z : ((NsmbLevel × NsmbState × NsmbState) × ℕ) × (ℕ × ℕ × Bool) =>
      enemyDespawnsAt z.1.1.1.locCtrls z.2.1 z.2.2.1 :=
    (primrec_enemyDespawnsAt.comp (Primrec.pair (primrec_lvlLocCtrls.comp hl) hnxy)).of_eq
      fun _ => rfl
  have hrem : Primrec fun z : ((NsmbLevel × NsmbState × NsmbState) × ℕ) × (ℕ × ℕ × Bool) =>
      removeAt z.1.1.2.1.goombas z.1.2 :=
    (Primrec.list_append.comp
      (Primrec.list_take.comp hi (primrec_sgoombas.comp h0))
      (Primrec.list_drop.comp (Primrec.succ.comp hi) (primrec_sgoombas.comp h0))).of_eq
      fun _ => rfl
  have hset : Primrec fun z : ((NsmbLevel × NsmbState × NsmbState) × ℕ) × (ℕ × ℕ × Bool) =>
      z.1.1.2.1.goombas.set z.1.2 (z.2.1, z.2.2.1) :=
    (Primrec.list_set.comp (primrec_sgoombas.comp h0) (Primrec.pair hi hnxy)).of_eq fun _ => rfl
  have hgs' : Primrec fun z : ((NsmbLevel × NsmbState × NsmbState) × ℕ) × (ℕ × ℕ × Bool) =>
      if enemyDespawnsAt z.1.1.1.locCtrls z.2.1 z.2.2.1
      then removeAt z.1.1.2.1.goombas z.1.2 else z.1.1.2.1.goombas.set z.1.2 (z.2.1, z.2.2.1) :=
    (Primrec.ite (Primrec.eq.comp hdesp (Primrec.const true)) hrem hset).of_eq fun z => by
      cases enemyDespawnsAt z.1.1.1.locCtrls z.2.1 z.2.2.1 <;> rfl
  have hevs' : Primrec fun z : ((NsmbLevel × NsmbState × NsmbState) × ℕ) × (ℕ × ℕ × Bool) =>
      syncZones z.1.1.1.zones
        (if enemyDespawnsAt z.1.1.1.locCtrls z.2.1 z.2.2.1
          then removeAt z.1.1.2.1.goombas z.1.2 else z.1.1.2.1.goombas.set z.1.2 (z.2.1, z.2.2.1))
        (applyCtrls z.1.1.1 false z.2.1 z.2.2.1 z.1.1.2.1.activeEvents) :=
    (primrec_syncZones.comp (Primrec.pair
      (Primrec.pair (primrec_lvlZones.comp hl) hgs')
      (primrec_applyCtrls.comp (Primrec.pair
        (Primrec.pair hl (Primrec.pair (Primrec.const false) hnxy))
        (primrec_sactiveEvents.comp h0))))).of_eq fun _ => rfl
  have hcond := (Primrec.eq.comp hblk (Primrec.const false)).and (hnp.not.and (hnsp.not.and
    (((Primrec.eq.comp hv (Primrec.const true)).or hnocc.not).and
      ((Primrec.eq.comp (primrec_sgoombas.comp h1) hgs').and
      (Primrec.eq.comp (primrec_sactiveEvents.comp h1) hevs')))))
  refine hcond.decide.of_eq fun z => ?_
  dsimp only
  cases nsmbTileBlocking z.1.1.1 z.1.1.2.1.activeEvents (z.2.1, z.2.2.1) <;>
    cases z.2.2.2 <;> simp [Bool.and_assoc]

private theorem primrec_nsmbEnemyStep :
    Primrec fun q : NsmbLevel × NsmbState × NsmbState =>
      decide (q.2.2.px = q.2.1.px ∧ q.2.2.py = q.2.1.py) &&
        (List.range q.2.1.goombas.length).any fun i =>
          let g := q.2.1.goombas[i]?.getD (0, 0)
          (enemyAdj g.1 g.2).any fun d =>
            !nsmbTileBlocking q.1 q.2.1.activeEvents (d.1, d.2.1) &&
            !decide ((d.1, d.2.1) = (q.2.1.px, q.2.1.py)) &&
            !decide ((d.1, d.2.1) ∈ q.1.spawners) &&
            (d.2.2 || !decide ((d.1, d.2.1) ∈ q.2.1.goombas)) &&
            let gs' := if enemyDespawnsAt q.1.locCtrls d.1 d.2.1
              then removeAt q.2.1.goombas i else q.2.1.goombas.set i (d.1, d.2.1)
            decide (q.2.2.goombas = gs' ∧
              q.2.2.activeEvents = syncZones q.1.zones gs'
                (applyCtrls q.1 false d.1 d.2.1 q.2.1.activeEvents)) := by
  have hs : Primrec fun q : NsmbLevel × NsmbState × NsmbState => q.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hs' : Primrec fun q : NsmbLevel × NsmbState × NsmbState => q.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hxy : PrimrecPred fun q : NsmbLevel × NsmbState × NsmbState =>
      q.2.2.px = q.2.1.px ∧ q.2.2.py = q.2.1.py :=
    (Primrec.eq.comp (primrec_spx.comp hs') (primrec_spx.comp hs)).and
      (Primrec.eq.comp (primrec_spy.comp hs') (primrec_spy.comp hs))
  have hg : Primrec fun qi : (NsmbLevel × NsmbState × NsmbState) × ℕ =>
      qi.1.2.1.goombas[qi.2]?.getD (0, 0) :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (primrec_sgoombas.comp (hs.comp Primrec.fst)) Primrec.snd)
      (Primrec.const (0, 0))
  have hanyI := Primrec.list_any
    (Primrec.list_range.comp (Primrec.list_length.comp (primrec_sgoombas.comp hs)))
    (Primrec.list_any (primrec_enemyAdj.comp (Primrec.fst.comp hg) (Primrec.snd.comp hg))
      primrec_nsmbEnemyDir.to₂).to₂
  exact (hxy.and (Primrec.eq.comp hanyI (Primrec.const true))).decide.of_eq fun _ => by simp

private theorem primrec_nsmbStepBool :
    Primrec fun q : NsmbLevel × NsmbState × NsmbState => nsmbStepBool q.1 q.2.1 q.2.2 := by
  have h1 : Primrec₂ fun (a b : Bool) => a || b :=
    (Primrec.cond Primrec.fst (Primrec.const true) Primrec.snd).to₂.of_eq fun a b => by
      cases a <;> rfl
  have or3 : Primrec fun x : Bool × Bool × Bool => x.1 || x.2.1 || x.2.2 :=
    (h1.comp (h1.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).of_eq fun _ => rfl
  exact (or3.comp (Primrec.pair primrec_nsmbPlayerStep
    (Primrec.pair primrec_nsmbSpawnStep primrec_nsmbEnemyStep))).of_eq fun _ => rfl

/-- Reachability in a New Super Mario Bros. game level is recursively enumerable (`REPred`). -/
theorem nsmbReachable_rePred (game : NsmbGame) : REPred (NsmbReachable game) := by
  have hinit : Primrec nsmbInitState := by
    have hmk : Primrec fun t : ℕ × ℕ × List (ℕ × ℕ) × List ℕ =>
        (⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩ : NsmbState) :=
      Primrec.of_equiv_symm (e := nsmbStateEquiv)
    exact (hmk.comp (Primrec.pair (Primrec.fst.comp primrec_lvlStart)
      (Primrec.pair (Primrec.snd.comp primrec_lvlStart)
      (Primrec.pair primrec_lvlInitGoombas
        (primrec_syncZones.comp (Primrec.pair
          (Primrec.pair primrec_lvlZones primrec_lvlInitGoombas)
          primrec_lvlInitEvents)))))).of_eq fun _ => rfl
  have hvalid : Primrec fun q : NsmbLevel × List NsmbState =>
      validNsmbTrace q.1 (nsmbInitState q.1) q.2 := by
    have hstep : Primrec₂ fun (q : NsmbLevel × List NsmbState)
        (ac : (Bool × NsmbState) × NsmbState) =>
        (ac.1.1 && nsmbStepBool q.1 ac.1.2 ac.2, ac.2) := by
      have hacc : Primrec fun z : (NsmbLevel × List NsmbState) ×
          ((Bool × NsmbState) × NsmbState) => z.2 := Primrec.snd
      have hst := primrec_nsmbStepBool.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp hacc)) (Primrec.snd.comp hacc)))
      have hb := ((Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp hacc))
        (Primrec.const true)).and (Primrec.eq.comp hst (Primrec.const true))).decide
      exact (Primrec.pair hb (Primrec.snd.comp hacc)).to₂.of_eq fun _ _ => by simp
    have hfold := Primrec.fst.comp (Primrec.list_foldl Primrec.snd
      (Primrec.pair (Primrec.const true) (hinit.comp Primrec.fst)) hstep)
    refine hfold.of_eq fun q => ?_
    suffices ∀ cur tr,
        (tr.foldl (fun (acc : Bool × NsmbState) s =>
          (acc.1 && nsmbStepBool q.1 acc.2 s, s)) (true, cur)).1 =
        validNsmbTrace q.1 cur tr from this (nsmbInitState q.1) q.2
    intro cur tr
    induction tr generalizing cur with
    | nil => rfl
    | cons a l ih =>
      simp only [List.foldl_cons, Bool.true_and, validNsmbTrace]
      cases h : nsmbStepBool q.1 cur a
      · have hfl : ∀ cur' (l' : List NsmbState),
            (l'.foldl (fun (acc : Bool × NsmbState) s =>
              (acc.1 && nsmbStepBool q.1 acc.2 s, s)) (false, cur')).1 = false := by
          intro cur' l'
          induction l' generalizing cur' with
          | nil => rfl
          | cons _ _ ih' => simpa [List.foldl_cons, Bool.false_and] using ih' _
        simpa using hfl a l
      · exact ih a
  have hlast : Primrec fun q : NsmbLevel × List NsmbState =>
      q.2.getLastD (nsmbInitState q.1) := by
    have hfl := Primrec.list_foldl Primrec.snd (hinit.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd).to₂
    refine hfl.of_eq fun q => ?_
    have hfold : ∀ (d : NsmbState) (l : List NsmbState),
        l.foldl (fun _ s => s) d = l.getLastD d := by
      intro d l
      induction l generalizing d with
      | nil => simp [List.getLastD]
      | cons a l ih =>
        simp only [List.foldl_cons, ih]
        cases l <;> simp [List.getLastD]
    exact hfold (nsmbInitState q.1) q.2
  have hcheck : Primrec fun q : NsmbLevel × List NsmbState =>
      decide (q.1.game = game ∧ validNsmbTrace q.1 (nsmbInitState q.1) q.2 = true ∧
        (q.2.getLastD (nsmbInitState q.1)).px = q.1.goal.1 ∧
        (q.2.getLastD (nsmbInitState q.1)).py = q.1.goal.2) :=
    ((Primrec.eq.comp (primrec_lvlGame.comp Primrec.fst) (Primrec.const game)).and
      ((Primrec.eq.comp hvalid (Primrec.const true)).and
      ((Primrec.eq.comp (primrec_spx.comp hlast)
        (Primrec.fst.comp (primrec_lvlGoal.comp Primrec.fst))).and
      (Primrec.eq.comp (primrec_spy.comp hlast)
        (Primrec.snd.comp (primrec_lvlGoal.comp Primrec.fst)))))).decide
  refine (ComputablePred.rePred_exists
    (p := fun lvl tr =>
      (decide (lvl.game = game ∧ validNsmbTrace lvl (nsmbInitState lvl) tr = true ∧
        (tr.getLastD (nsmbInitState lvl)).px = lvl.goal.1 ∧
        (tr.getLastD (nsmbInitState lvl)).py = lvl.goal.2)) = true)
    ?_).of_eq fun lvl => ?_
  · exact ComputablePred.computable_iff.2 ⟨_, hcheck.to_comp, rfl⟩
  · simp [NsmbReachable]

end NsmbREPred

end Papers.arxiv_2405_10546
