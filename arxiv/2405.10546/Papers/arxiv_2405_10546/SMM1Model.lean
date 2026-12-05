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

public import Papers.arxiv_2405_10546.SMMPlanar
public import Papers.arxiv_2405_10546.SMMPlanarEq
import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Tactic.FinCases

/-!
# Super Mario Maker 1 RE-Completeness (Section 4.1, Theorem 4.1)

Formalizes all four game styles (`SMB1`, `SMB3`, `SMW`, `NSMBU`) of *Super Mario Maker 1* (`§4.1`),
proves `Smm1Reachable style` is recursively enumerable (`smm1Reachable_rePred`), constructs a
primitive-recursive compiler `compileToSmm1` from planar `Inc-DecNZ-PZ` systems (`Theorem 2.4`),
and proves completeness, soundness, and **Theorem 4.1** (`smm1Reachable_reComplete`).
-/

public section

namespace Papers.arxiv_2405_10546

section SmmCommonTypes

/-- The four normal game styles shared by Super Mario Maker 1 and Super Mario Maker 2
(`§4.1–§4.2`). -/
inductive SmmNormalStyle where
  | smb1
  | smb3
  | smw
  | nsmbu
  deriving DecidableEq, Repr

/-- Cardinal directions for one-way walls in Super Mario Maker. -/
inductive CardinalDir where
  | right
  | left
  | up
  | down
  deriving DecidableEq, Repr

/-- Encoding equivalence for `SmmNormalStyle`. -/
@[expose] def smmNormalStyleEquiv : SmmNormalStyle ≃ Fin 4 where
  toFun
    | .smb1 => 0
    | .smb3 => 1
    | .smw => 2
    | .nsmbu => 3
  invFun i := match i.1 with
    | 0 => .smb1
    | 1 => .smb3
    | 2 => .smw
    | _ => .nsmbu
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instPrimcodableSmmNormalStyle : Primcodable SmmNormalStyle :=
  Primcodable.ofEquiv _ smmNormalStyleEquiv

/-- Encoding equivalence for `CardinalDir`. -/
@[expose] def cardinalDirEquiv : CardinalDir ≃ Fin 4 where
  toFun
    | .right => 0
    | .left => 1
    | .up => 2
    | .down => 3
  invFun i := match i.1 with
    | 0 => .right
    | 1 => .left
    | 2 => .up
    | _ => .down
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instPrimcodableCardinalDir : Primcodable CardinalDir :=
  Primcodable.ofEquiv _ cardinalDirEquiv

/-- Whether moving from `(px, py)` to `(nx, ny)` aligns with one-way wall `dir`. -/
@[expose] def oneWayAllows (dir : CardinalDir) (px py nx ny : ℕ) : Bool :=
  match dir with
  | .right => decide (nx = px + 1 ∧ ny = py)
  | .left => decide (px = nx + 1 ∧ ny = py)
  | .up => decide (nx = px ∧ py = ny + 1)
  | .down => decide (nx = px ∧ ny = py + 1)

/-- Unfolding equation for `oneWayAllows`. -/
theorem oneWayAllows_eq (dir : CardinalDir) (px py nx ny : ℕ) :
    oneWayAllows dir px py nx ny =
      match dir with
      | .right => decide (nx = px + 1 ∧ ny = py)
      | .left => decide (px = nx + 1 ∧ ny = py)
      | .up => decide (nx = px ∧ py = ny + 1)
      | .down => decide (nx = px ∧ ny = py + 1) := rfl

end SmmCommonTypes

section Smm1Model

/-- Tile kinds in a Super Mario Maker 1 course (`§4.1`). -/
inductive Smm1TileKind where
  | air
  | ground
  | semisolid
  | trackPlatform
  | brick
  | coin
  | spike
  | pSwitchTrigger
  | oneWay (dir : CardinalDir)
  deriving DecidableEq, Repr

/-- Placed non-default tile in an `Smm1Level`. -/
structure Smm1Tile where
  /-- Tile x-coordinate. -/
  x : ℕ
  /-- Tile y-coordinate. -/
  y : ℕ
  /-- Tile kind at `(x, y)`. -/
  kind : Smm1TileKind
  deriving DecidableEq, Repr

/-- Single-Goomba P-switch chamber fed by a Goomba pipe dropping onto a global-ground track. -/
structure Smm1IncChamber where
  /-- Single-Goomba chamber x-coordinate. -/
  cx : ℕ
  /-- Single-Goomba chamber y-coordinate. -/
  cy : ℕ
  /-- Global-ground track x-coordinate receiving the Goomba. -/
  tx : ℕ
  /-- Global-ground track y-coordinate receiving the Goomba. -/
  ty : ℕ
  deriving DecidableEq, Repr

/-- Trampoline-on-brick trigger at `(hx, hy)` bouncing a counter Goomba onto a spike pit. -/
structure Smm1DecChamber where
  /-- Hit brick-under-trampoline x-coordinate. -/
  hx : ℕ
  /-- Hit brick-under-trampoline y-coordinate. -/
  hy : ℕ
  /-- Global-ground track x-coordinate holding counter Goombas. -/
  tx : ℕ
  /-- Global-ground track y-coordinate holding counter Goombas. -/
  ty : ℕ
  /-- Spike pit x-coordinate receiving the bounced Goomba. -/
  sx : ℕ
  /-- Spike pit y-coordinate receiving the bounced Goomba. -/
  sy : ℕ
  deriving DecidableEq, Repr

/-- Finite 2D Super Mario Maker 1 course description. -/
structure Smm1Level where
  /-- Normal game style (`SMB1`, `SMB3`, `SMW`, `NSMBU`). -/
  style : SmmNormalStyle
  /-- Course width in tiles. -/
  width : ℕ
  /-- Course height in tiles. -/
  height : ℕ
  /-- Explicit non-ground tiles in the course. -/
  tiles : List Smm1Tile
  /-- P-switch increment chambers in the course. -/
  incChambers : List Smm1IncChamber
  /-- Trampoline-bounce decrement chambers in the course. -/
  decChambers : List Smm1DecChamber
  /-- Player starting coordinate. -/
  start : ℕ × ℕ
  /-- Goal coordinate. -/
  goal : ℕ × ℕ
  /-- Initial Goomba multiset of coordinates. -/
  initGoombas : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Dynamic configuration of an `Smm1Level`. -/
structure Smm1State where
  /-- Player x-coordinate. -/
  px : ℕ
  /-- Player y-coordinate. -/
  py : ℕ
  /-- Multiset of Goomba coordinates on global ground. -/
  goombas : List (ℕ × ℕ)
  /-- Remaining active P-switch timer steps. -/
  pTimer : ℕ
  /-- Goomba inside the P-switch increment chamber, if any. -/
  pChamber : List (ℕ × ℕ)
  /-- Bounced Goomba currently over the decrement spike pit, if any. -/
  bouncedGoomba : Option (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Lookup tile at `(x, y)` in `lvl.tiles`, defaulting to solid `.ground` outside carved rooms. -/
@[expose] def smm1TileAt (lvl : Smm1Level) (p : ℕ × ℕ) : Smm1TileKind :=
  (lvl.tiles.foldl
    (fun acc t => if acc.isNone && t.x == p.1 && t.y == p.2 then some t.kind else acc)
    none).getD .ground

/-- Whether tile `k` at coordinate `p` acts solid under `(px, py, pTimer)`. -/
@[expose] def smm1TileSolid (px py pTimer : ℕ) (p : ℕ × ℕ) (k : Smm1TileKind) : Bool :=
  let active := (0 < pTimer) && smmInScreen px py p.1 p.2
  match k with
  | .air => false
  | .ground => true
  | .semisolid => false
  | .trackPlatform => false
  | .oneWay _ => false
  | .brick => !active
  | .coin => active
  | .spike => false
  | .pSwitchTrigger => false

/-- Check one-way constraint for tile `k` between `(px, py)` and `(nx, ny)`. -/
@[expose] def smm1OneWayOk (k : Smm1TileKind) (px py nx ny : ℕ) : Bool :=
  match k with
  | .oneWay dir => oneWayAllows dir px py nx ny
  | _ => true

/-- Decrement-bounce helper for `smm1StepBool`. -/
@[expose] def smm1StepDecFn (dcs : List Smm1DecChamber) (gs : List (ℕ × ℕ))
    (bg : Option (ℕ × ℕ)) (py nx ny : ℕ) : List (ℕ × ℕ) × Option (ℕ × ℕ) :=
  if bg == some (nx, ny + 1) then (gs, none)
  else match dcs.find? fun d => d.hx == nx && d.hy == ny && py == ny + 1 with
  | some d =>
    if (d.tx, d.ty) ∈ gs then (gs.erase (d.tx, d.ty), some (d.sx, d.sy)) else (gs, none)
  | none => (gs, bg)

/-- Increment P-switch chamber helper for `smm1StepBool`. -/
@[expose] def smm1StepIncFn (ics : List Smm1IncChamber) (tk : Smm1TileKind)
    (pTimer : ℕ) (pChamber gs1 : List (ℕ × ℕ)) (nx ny : ℕ) :
    ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) :=
  if tk == .pSwitchTrigger then
    let loaded := ics.filter fun c => smmInScreen nx ny c.cx c.cy
    let newCh := loaded.foldl
      (fun acc c => if (c.cx, c.cy) ∈ acc then acc else (c.cx, c.cy) :: acc) pChamber
    (2, newCh, gs1)
  else if pTimer == 1 then
    let dropCh := ics.filter fun c =>
      decide ((c.cx, c.cy) ∈ pChamber) && smmInScreen nx ny c.cx c.cy
    let remCh := pChamber.filter fun pt =>
      !dropCh.any fun c => c.cx == pt.1 && c.cy == pt.2
    let gs2 := dropCh.foldl (fun acc c => (c.tx, c.ty) :: acc) gs1
    (0, remCh, gs2)
  else (pTimer - 1, pChamber, gs1)

/-- Single-step Boolean transition checker for Super Mario Maker 1. -/
@[expose] def smm1StepBool (lvl : Smm1Level) (s s' : Smm1State) : Bool :=
  let tkCur := smm1TileAt lvl (s.px, s.py)
  (List.any [(s.px + 1, s.py), (s.px, s.py + 1), (s.px - 1, s.py), (s.px, s.py - 1)]
    fun (nx, ny) =>
      smmAdj (s.px, s.py) (nx, ny) &&
      decide (nx < lvl.width ∧ ny < lvl.height) &&
      let tk := smm1TileAt lvl (nx, ny)
      let tkBelow := smm1TileAt lvl (nx, ny + 1)
      let tkBelow2 := smm1TileAt lvl (nx, ny + 2)
      !smm1TileSolid s.px s.py s.pTimer (nx, ny) tk &&
      decide (tk ≠ .spike) &&
      (!decide (tk = .semisolid ∨ tk = .trackPlatform) || decide (ny ≠ s.py + 1)) &&
      smm1OneWayOk tkCur s.px s.py nx ny &&
      smm1OneWayOk tk s.px s.py nx ny &&
      !decide ((nx, ny) ∈ s.goombas) &&
      (!decide (tkBelow = .coin ∨ tkBelow = .brick) ||
        smm1TileSolid s.px s.py s.pTimer (nx, ny + 1) tkBelow) &&
      (!decide (tkBelow = .spike ∨ (tkBelow = .air ∧ tkBelow2 = .spike)) ||
        decide (s.bouncedGoomba = some (nx, ny + 1))) &&
      let decRes := smm1StepDecFn lvl.decChambers s.goombas s.bouncedGoomba s.py nx ny
      let incRes := smm1StepIncFn lvl.incChambers tk s.pTimer s.pChamber decRes.1 nx ny
      decide (s'.px = nx ∧ s'.py = ny ∧ s'.goombas = incRes.2.2 ∧
        s'.pTimer = incRes.1 ∧ s'.pChamber = incRes.2.1 ∧ s'.bouncedGoomba = decRes.2))

/-- Initial state of an `Smm1Level`. -/
@[expose] def smm1InitState (lvl : Smm1Level) : Smm1State :=
  { px := lvl.start.1
    py := lvl.start.2
    goombas := lvl.initGoombas
    pTimer := 0
    pChamber := []
    bouncedGoomba := none }

/-- Multi-step valid execution trace in `Smm1Level`. -/
@[expose] def validSmm1Trace (lvl : Smm1Level) (cur : Smm1State) : List Smm1State → Bool
  | [] => true
  | s :: rest => smm1StepBool lvl cur s && validSmm1Trace lvl s rest

/-- Unfolding equation for `smm1TileAt`. -/
theorem smm1TileAt_eq (lvl : Smm1Level) (p : ℕ × ℕ) :
    smm1TileAt lvl p =
      (lvl.tiles.foldl
        (fun acc t => if acc.isNone && t.x == p.1 && t.y == p.2 then some t.kind else acc)
        none).getD .ground := rfl

/-- Unfolding equation for `smm1TileSolid`. -/
theorem smm1TileSolid_eq (px py pTimer : ℕ) (p : ℕ × ℕ) (k : Smm1TileKind) :
    smm1TileSolid px py pTimer p k =
      let active := (0 < pTimer) && smmInScreen px py p.1 p.2
      match k with
      | .air => false
      | .ground => true
      | .semisolid => false
      | .trackPlatform => false
      | .oneWay _ => false
      | .brick => !active
      | .coin => active
      | .spike => false
      | .pSwitchTrigger => false := rfl

/-- Unfolding equation for `smm1OneWayOk`. -/
theorem smm1OneWayOk_eq (k : Smm1TileKind) (px py nx ny : ℕ) :
    smm1OneWayOk k px py nx ny =
      match k with
      | .oneWay dir => oneWayAllows dir px py nx ny
      | _ => true := rfl

/-- Unfolding equation for `smm1StepDecFn`. -/
theorem smm1StepDecFn_eq (dcs : List Smm1DecChamber) (gs : List (ℕ × ℕ))
    (bg : Option (ℕ × ℕ)) (py nx ny : ℕ) :
    smm1StepDecFn dcs gs bg py nx ny =
      (if bg == some (nx, ny + 1) then (gs, none)
       else match dcs.find? fun d => d.hx == nx && d.hy == ny && py == ny + 1 with
       | some d =>
         if (d.tx, d.ty) ∈ gs then (gs.erase (d.tx, d.ty), some (d.sx, d.sy)) else (gs, none)
       | none => (gs, bg)) := rfl

/-- Unfolding equation for `smm1StepIncFn`. -/
theorem smm1StepIncFn_eq (ics : List Smm1IncChamber) (tk : Smm1TileKind)
    (pTimer : ℕ) (pChamber gs1 : List (ℕ × ℕ)) (nx ny : ℕ) :
    smm1StepIncFn ics tk pTimer pChamber gs1 nx ny =
      (if tk == .pSwitchTrigger then
         let loaded := ics.filter fun c => smmInScreen nx ny c.cx c.cy
         let newCh := loaded.foldl
           (fun acc c => if (c.cx, c.cy) ∈ acc then acc else (c.cx, c.cy) :: acc) pChamber
         (2, newCh, gs1)
       else if pTimer == 1 then
         let dropCh := ics.filter fun c =>
           decide ((c.cx, c.cy) ∈ pChamber) && smmInScreen nx ny c.cx c.cy
         let remCh := pChamber.filter fun pt =>
           !dropCh.any fun c => c.cx == pt.1 && c.cy == pt.2
         let gs2 := dropCh.foldl (fun acc c => (c.tx, c.ty) :: acc) gs1
         (0, remCh, gs2)
       else (pTimer - 1, pChamber, gs1)) := rfl

/-- Unfolding equation for `smm1StepBool`. -/
theorem smm1StepBool_eq (lvl : Smm1Level) (s s' : Smm1State) :
    smm1StepBool lvl s s' =
      (let tkCur := smm1TileAt lvl (s.px, s.py)
       List.any [(s.px + 1, s.py), (s.px, s.py + 1), (s.px - 1, s.py), (s.px, s.py - 1)]
         fun (nx, ny) =>
           smmAdj (s.px, s.py) (nx, ny) &&
           decide (nx < lvl.width ∧ ny < lvl.height) &&
           let tk := smm1TileAt lvl (nx, ny)
           let tkBelow := smm1TileAt lvl (nx, ny + 1)
           let tkBelow2 := smm1TileAt lvl (nx, ny + 2)
           !smm1TileSolid s.px s.py s.pTimer (nx, ny) tk &&
           decide (tk ≠ .spike) &&
           (!decide (tk = .semisolid ∨ tk = .trackPlatform) || decide (ny ≠ s.py + 1)) &&
           smm1OneWayOk tkCur s.px s.py nx ny &&
           smm1OneWayOk tk s.px s.py nx ny &&
           !decide ((nx, ny) ∈ s.goombas) &&
           (!decide (tkBelow = .coin ∨ tkBelow = .brick) ||
             smm1TileSolid s.px s.py s.pTimer (nx, ny + 1) tkBelow) &&
           (!decide (tkBelow = .spike ∨ (tkBelow = .air ∧ tkBelow2 = .spike)) ||
             decide (s.bouncedGoomba = some (nx, ny + 1))) &&
           let decRes := smm1StepDecFn lvl.decChambers s.goombas s.bouncedGoomba s.py nx ny
           let incRes := smm1StepIncFn lvl.incChambers tk s.pTimer s.pChamber decRes.1 nx ny
           decide (s'.px = nx ∧ s'.py = ny ∧ s'.goombas = incRes.2.2 ∧
             s'.pTimer = incRes.1 ∧ s'.pChamber = incRes.2.1 ∧
             s'.bouncedGoomba = decRes.2)) := rfl

/-- Unfolding equation for `smm1InitState`. -/
theorem smm1InitState_eq (lvl : Smm1Level) :
    smm1InitState lvl =
      { px := lvl.start.1
        py := lvl.start.2
        goombas := lvl.initGoombas
        pTimer := 0
        pChamber := []
        bouncedGoomba := none } := rfl

/-- Equation lemma for `validSmm1Trace` on the empty trace. -/
theorem validSmm1Trace_nil (lvl : Smm1Level) (cur : Smm1State) :
    validSmm1Trace lvl cur [] = true := rfl

/-- Equation lemma for `validSmm1Trace` on a cons trace. -/
theorem validSmm1Trace_cons (lvl : Smm1Level) (cur s : Smm1State)
    (rest : List Smm1State) :
    validSmm1Trace lvl cur (s :: rest) =
      (smm1StepBool lvl cur s && validSmm1Trace lvl s rest) := rfl

/-- Goal reachability decision problem for Super Mario Maker 1 (`style : SmmNormalStyle`). -/
@[expose] def Smm1Reachable (style : SmmNormalStyle) (lvl : Smm1Level) : Prop :=
  lvl.style = style ∧
    ∃ tr : List Smm1State,
      validSmm1Trace lvl (smm1InitState lvl) tr = true ∧
      let last := tr.getLastD (smm1InitState lvl)
      last.px = lvl.goal.1 ∧ last.py = lvl.goal.2

end Smm1Model

section Smm1Primcodable

/-- Encoding equivalence for `Smm1TileKind`. -/
@[expose] def smm1TileKindEquiv : Smm1TileKind ≃ Fin 8 ⊕ CardinalDir where
  toFun
    | .air => Sum.inl 0
    | .ground => Sum.inl 1
    | .semisolid => Sum.inl 2
    | .trackPlatform => Sum.inl 3
    | .brick => Sum.inl 4
    | .coin => Sum.inl 5
    | .spike => Sum.inl 6
    | .pSwitchTrigger => Sum.inl 7
    | .oneWay d => Sum.inr d
  invFun
    | Sum.inl i => match i.1 with
      | 0 => .air
      | 1 => .ground
      | 2 => .semisolid
      | 3 => .trackPlatform
      | 4 => .brick
      | 5 => .coin
      | 6 => .spike
      | _ => .pSwitchTrigger
    | Sum.inr d => .oneWay d
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | d
    · fin_cases i <;> rfl
    · rfl

instance instPrimcodableSmm1TileKind : Primcodable Smm1TileKind :=
  Primcodable.ofEquiv _ smm1TileKindEquiv

/-- Encoding equivalence for `Smm1Tile`. -/
@[expose] def smm1TileEquiv : Smm1Tile ≃ ℕ × ℕ × Smm1TileKind where
  toFun t := (t.x, t.y, t.kind)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableSmm1Tile : Primcodable Smm1Tile :=
  Primcodable.ofEquiv _ smm1TileEquiv

/-- Encoding equivalence for `Smm1IncChamber`. -/
@[expose] def smm1IncChamberEquiv : Smm1IncChamber ≃ (ℕ × ℕ) × (ℕ × ℕ) where
  toFun c := ((c.cx, c.cy), (c.tx, c.ty))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableSmm1IncChamber : Primcodable Smm1IncChamber :=
  Primcodable.ofEquiv _ smm1IncChamberEquiv

/-- Encoding equivalence for `Smm1DecChamber`. -/
@[expose] def smm1DecChamberEquiv :
    Smm1DecChamber ≃ (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) where
  toFun d := ((d.hx, d.hy), (d.tx, d.ty), (d.sx, d.sy))
  invFun p := ⟨p.1.1, p.1.2, p.2.1.1, p.2.1.2, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableSmm1DecChamber : Primcodable Smm1DecChamber :=
  Primcodable.ofEquiv _ smm1DecChamberEquiv

/-- Encoding equivalence for `Smm1Level`. -/
@[expose] def smm1LevelEquiv :
    Smm1Level ≃ (SmmNormalStyle × ℕ × ℕ) ×
      (List Smm1Tile × List Smm1IncChamber × List Smm1DecChamber) ×
      ((ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ)) where
  toFun l := ((l.style, l.width, l.height),
    (l.tiles, l.incChambers, l.decChambers),
    (l.start, l.goal, l.initGoombas))
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1.1, p.2.1.2.1, p.2.1.2.2,
    p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableSmm1Level : Primcodable Smm1Level :=
  Primcodable.ofEquiv _ smm1LevelEquiv

/-- Encoding equivalence for `Smm1State`. -/
@[expose] def smm1StateEquiv :
    Smm1State ≃ (ℕ × ℕ) × (List (ℕ × ℕ) × ℕ × List (ℕ × ℕ) × Option (ℕ × ℕ)) where
  toFun s := ((s.px, s.py), (s.goombas, s.pTimer, s.pChamber, s.bouncedGoomba))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableSmm1State : Primcodable Smm1State :=
  Primcodable.ofEquiv _ smm1StateEquiv

end Smm1Primcodable

section Smm1REPred

private theorem primrec_listMem {α : Type*} [Primcodable α] :
    PrimrecPred fun p : α × List α => p.1 ∈ p.2 := by
  classical
  have h : Primrec fun p : α × List α => p.2.any fun b => decide (p.1 = b) :=
    Primrec.list_any Primrec.snd
      ((Primrec.eq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).decide).to₂
  exact (Primrec.eq.comp h (Primrec.const true)).of_eq fun p => by simp

private theorem primrec_listFind {α : Type*} [Primcodable α] {σ : Type*} [Primcodable σ]
    (f : σ → α → Bool) (hf : Primrec₂ f) :
    Primrec₂ fun (s : σ) (l : List α) => l.find? (f s) := by
  have hstep : Primrec₂ fun (p : σ × List α) (ax : Option α × α) =>
      if ax.1.isNone && f p.1 ax.2 then some ax.2 else ax.1 := by
    have hacc : Primrec fun z : (σ × List α) × (Option α × α) => z.2.1 :=
      Primrec.fst.comp Primrec.snd
    have hx : Primrec fun z : (σ × List α) × (Option α × α) => z.2.2 :=
      Primrec.snd.comp Primrec.snd
    have hnone : Primrec fun z : (σ × List α) × (Option α × α) => z.2.1.isNone :=
      (Primrec.option_casesOn hacc (Primrec.const true) (Primrec.const false).to₂).of_eq
        fun z => by cases z.2.1 <;> rfl
    have hfc := hf.comp (Primrec.fst.comp Primrec.fst) hx
    have hcond : PrimrecPred fun z : (σ × List α) × (Option α × α) =>
        z.2.1.isNone = true ∧ f z.1.1 z.2.2 = true :=
      (Primrec.eq.comp hnone (Primrec.const true)).and (Primrec.eq.comp hfc (Primrec.const true))
    exact (Primrec.ite hcond (Primrec.option_some.comp hx) hacc).to₂.of_eq fun p ax => by
      cases ax.1 <;> cases f p.1 ax.2 <;> rfl
  have hfold := Primrec.list_foldl (Primrec.snd : Primrec fun p : σ × List α => p.2)
    (Primrec.const (none : Option α)) hstep
  refine hfold.to₂.of_eq fun s l => ?_
  suffices ∀ acc : Option α,
      l.foldl (fun a x => if a.isNone && f s x then some x else a) acc =
        match acc with | some v => some v | none => l.find? (f s) from
    this none
  intro acc
  induction l generalizing acc with
  | nil => cases acc <;> rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    cases acc with
    | some v => simpa using ih (some v)
    | none =>
      simp only [Option.isNone_none, Bool.true_and, List.find?_cons]
      cases f s a <;> simpa using ih _

private theorem primrec_listErase {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec₂ fun (l : List α) (a : α) => l.erase a := by
  have hf : Primrec₂ fun (p : List α × α) (ax : (Bool × List α) × α) =>
      if !ax.1.1 && decide (ax.2 = p.2) then (true, ax.1.2) else (ax.1.1, ax.1.2 ++ [ax.2]) := by
    have hb : Primrec fun z : (List α × α) × ((Bool × List α) × α) => z.2.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hl : Primrec fun z : (List α × α) × ((Bool × List α) × α) => z.2.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have hx : Primrec fun z : (List α × α) × ((Bool × List α) × α) => z.2.2 :=
      Primrec.snd.comp Primrec.snd
    have ha : Primrec fun z : (List α × α) × ((Bool × List α) × α) => z.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hc : PrimrecPred fun z : (List α × α) × ((Bool × List α) × α) =>
        z.2.1.1 = false ∧ z.2.2 = z.1.2 :=
      (Primrec.eq.comp hb (Primrec.const false)).and (Primrec.eq.comp hx ha)
    have hap := Primrec.list_append.comp hl (Primrec.list_cons.comp hx (Primrec.const []))
    exact (Primrec.ite hc (Primrec.pair (Primrec.const true) hl) (Primrec.pair hb hap)).to₂.of_eq
      fun z1 z2 => by
        rcases z2 with ⟨⟨b, acc⟩, x⟩
        cases b <;> by_cases hxeq : x = z1.2 <;> simp [hxeq]
  have h := Primrec.snd.comp
    (Primrec.list_foldl (Primrec.fst : Primrec fun p : List α × α => p.1)
      (Primrec.const (false, ([] : List α))) hf)
  refine h.to₂.of_eq fun l a => ?_
  suffices ∀ (flag : Bool) (pref : List α),
      (l.foldl (fun (acc : Bool × List α) x =>
        if !acc.1 && decide (x = a) then (true, acc.2)
        else (acc.1, acc.2 ++ [x])) (flag, pref)).2 =
      pref ++ (if flag then l else l.erase a) by
    simpa using this false []
  intro flag pref
  induction l generalizing flag pref with
  | nil => cases flag <;> simp [List.erase]
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases flag with
    | true => simpa using ih true (pref ++ [x])
    | false =>
      by_cases hx : x = a
      · subst hx
        simpa [List.erase_cons_head] using ih true pref
      · have hne : (x == a) = false := beq_false_of_ne hx
        simpa [hx, List.erase_cons_tail, hne] using ih false (pref ++ [x])

private theorem primrec_lvlStyle : Primrec Smm1Level.style :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.of_equiv (e := smm1LevelEquiv)))

private theorem primrec_lvlWidth : Primrec Smm1Level.width :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.of_equiv (e := smm1LevelEquiv))))

private theorem primrec_lvlHeight : Primrec Smm1Level.height :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.of_equiv (e := smm1LevelEquiv))))

private theorem primrec_lvlTiles : Primrec Smm1Level.tiles :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := smm1LevelEquiv))))

private theorem primrec_lvlIncChambers : Primrec Smm1Level.incChambers :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm1LevelEquiv)))))

private theorem primrec_lvlDecChambers : Primrec Smm1Level.decChambers :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm1LevelEquiv)))))

private theorem primrec_lvlStart : Primrec Smm1Level.start :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := smm1LevelEquiv))))

private theorem primrec_lvlGoal : Primrec Smm1Level.goal :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm1LevelEquiv)))))

private theorem primrec_lvlInitGoombas : Primrec Smm1Level.initGoombas :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm1LevelEquiv)))))

private theorem primrec_spx : Primrec Smm1State.px :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.of_equiv (e := smm1StateEquiv)))

private theorem primrec_spy : Primrec Smm1State.py :=
  Primrec.snd.comp (Primrec.fst.comp (Primrec.of_equiv (e := smm1StateEquiv)))

private theorem primrec_sgoombas : Primrec Smm1State.goombas :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := smm1StateEquiv)))

private theorem primrec_spTimer : Primrec Smm1State.pTimer :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := smm1StateEquiv))))

private theorem primrec_spChamber : Primrec Smm1State.pChamber :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm1StateEquiv)))))

private theorem primrec_sbounced : Primrec Smm1State.bouncedGoomba :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm1StateEquiv)))))

private theorem primrec_smm1TileAt :
    Primrec fun p : Smm1Level × (ℕ × ℕ) => smm1TileAt p.1 p.2 := by
  have hfind := primrec_listFind (α := Smm1Tile) (σ := ℕ × ℕ)
    (fun pt t => t.x == pt.1 && t.y == pt.2) ?_
  · have hk : Primrec fun p : Smm1Level × (ℕ × ℕ) =>
        ((p.1.tiles.find? fun t => t.x == p.2.1 && t.y == p.2.2).map (·.kind)).getD .ground :=
      Primrec.option_getD.comp
        (Primrec.option_map (hfind.comp Primrec.snd (primrec_lvlTiles.comp Primrec.fst))
          ((Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := smm1TileEquiv)))).comp
            Primrec.snd).to₂)
        (Primrec.const Smm1TileKind.ground)
    refine hk.of_eq fun ⟨lvl, pt⟩ => ?_
    dsimp [smm1TileAt]
    suffices ∀ acc : Option Smm1TileKind,
        lvl.tiles.foldl
          (fun a t => if a.isNone && t.x == pt.1 && t.y == pt.2 then some t.kind else a) acc =
        match acc with
        | some k => some k
        | none => (lvl.tiles.find? fun t => t.x == pt.1 && t.y == pt.2).map (·.kind) by
      rw [this none]
    intro acc
    induction lvl.tiles generalizing acc with
    | nil => cases acc <;> rfl
    | cons t ts ih =>
      simp only [List.foldl_cons]
      cases acc with
      | some k => simpa using ih (some k)
      | none =>
        simp only [Option.isNone_none, Bool.true_and, List.find?_cons]
        cases hcond : (t.x == pt.1 && t.y == pt.2) <;> simpa using ih _
  · have htx : Primrec fun z : (ℕ × ℕ) × Smm1Tile => z.2.x :=
      Primrec.fst.comp ((Primrec.of_equiv (e := smm1TileEquiv)).comp Primrec.snd)
    have hty : Primrec fun z : (ℕ × ℕ) × Smm1Tile => z.2.y :=
      Primrec.fst.comp (Primrec.snd.comp ((Primrec.of_equiv (e := smm1TileEquiv)).comp Primrec.snd))
    exact (((Primrec.eq.comp htx (Primrec.fst.comp Primrec.fst)).and
      (Primrec.eq.comp hty (Primrec.snd.comp Primrec.fst))).decide).to₂.of_eq fun _ _ => by
        apply Bool.eq_iff_iff.2
        simp [Bool.and_eq_true, beq_iff_eq]

private theorem filter_eq_flatMap {α : Type*} (l : List α) (p : α → Bool) :
    l.filter p = l.flatMap fun x => if p x then [x] else [] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, List.flatMap_cons, ih]
    cases p a <;> rfl

private theorem primrec_boolNot : Primrec Bool.not :=
  (Primrec.cond Primrec.id (Primrec.const false) (Primrec.const true)).of_eq fun b => by
    cases b <;> rfl

private theorem primrec_boolAnd : Primrec₂ Bool.and :=
  (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).to₂.of_eq fun a b => by
    cases a <;> rfl

private theorem primrec_boolOr : Primrec₂ Bool.or :=
  (Primrec.cond Primrec.fst (Primrec.const true) Primrec.snd).to₂.of_eq fun a b => by
    cases a <;> rfl

private theorem primrec_smmInScreen :
    Primrec fun u : (ℕ × ℕ) × (ℕ × ℕ) => smmInScreen u.1.1 u.1.2 u.2.1 u.2.2 := by
  have u11 : Primrec fun u : (ℕ × ℕ) × (ℕ × ℕ) => u.1.1 := Primrec.fst.comp Primrec.fst
  have u12 : Primrec fun u : (ℕ × ℕ) × (ℕ × ℕ) => u.1.2 := Primrec.snd.comp Primrec.fst
  have u21 : Primrec fun u : (ℕ × ℕ) × (ℕ × ℕ) => u.2.1 := Primrec.fst.comp Primrec.snd
  have u22 : Primrec fun u : (ℕ × ℕ) × (ℕ × ℕ) => u.2.2 := Primrec.snd.comp Primrec.snd
  exact (((Primrec.nat_le.comp u11 (Primrec.nat_add.comp u21 (Primrec.const 32))).and
    ((Primrec.nat_le.comp u21 (Primrec.nat_add.comp u11 (Primrec.const 32))).and
    ((Primrec.nat_le.comp u12 (Primrec.nat_add.comp u22 (Primrec.const 32))).and
    (Primrec.nat_le.comp u22 (Primrec.nat_add.comp u12 (Primrec.const 32)))))).decide).of_eq
    fun _ => rfl

private theorem primrec_smm1TileSolid :
    Primrec fun z : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) × Smm1TileKind =>
      smm1TileSolid z.1.1.1 z.1.1.2 z.1.2 z.2.1 z.2.2 := by
  let Z := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) × Smm1TileKind
  have hxy : Primrec fun z : Z => z.1.1 := Primrec.fst.comp Primrec.fst
  have hpt : Primrec fun z : Z => z.1.2 := Primrec.snd.comp Primrec.fst
  have hp : Primrec fun z : Z => z.2.1 := Primrec.fst.comp Primrec.snd
  have hk : Primrec fun z : Z => z.2.2 := Primrec.snd.comp Primrec.snd
  have hact : PrimrecPred fun z : Z =>
      0 < z.1.2 ∧ smmInScreen z.1.1.1 z.1.1.2 z.2.1.1 z.2.1.2 = true :=
    (Primrec.nat_lt.comp (Primrec.const 0) hpt).and
      (Primrec.eq.comp (primrec_smmInScreen.comp (Primrec.pair hxy hp)) (Primrec.const true))
  exact (Primrec.ite (Primrec.eq.comp hk (Primrec.const .ground)) (Primrec.const true)
    (Primrec.ite (Primrec.eq.comp hk (Primrec.const .brick))
      (Primrec.ite hact (Primrec.const false) (Primrec.const true))
    (Primrec.ite (Primrec.eq.comp hk (Primrec.const .coin))
      (Primrec.ite hact (Primrec.const true) (Primrec.const false))
    (Primrec.const false)))).of_eq fun z => by
      rcases z with ⟨⟨⟨px, py⟩, pt⟩, ⟨p, k⟩⟩
      cases k <;> simp only [smm1TileSolid] <;>
        cases smmInScreen px py p.1 p.2 <;> by_cases h0 : 0 < pt <;> simp [h0]

private theorem primrec_smm1OneWayOk :
    Primrec fun z : Smm1TileKind × (ℕ × ℕ) × (ℕ × ℕ) =>
      smm1OneWayOk z.1 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2 := by
  let Z := Smm1TileKind × (ℕ × ℕ) × (ℕ × ℕ)
  have hk : Primrec fun z : Z => z.1 := Primrec.fst
  have px : Primrec fun z : Z => z.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have py : Primrec fun z : Z => z.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have nx : Primrec fun z : Z => z.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ny : Primrec fun z : Z => z.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have cR : PrimrecPred fun z : Z => z.2.2.1 = z.2.1.1 + 1 ∧ z.2.2.2 = z.2.1.2 :=
    (Primrec.eq.comp nx (Primrec.succ.comp px)).and (Primrec.eq.comp ny py)
  have cL : PrimrecPred fun z : Z => z.2.1.1 = z.2.2.1 + 1 ∧ z.2.2.2 = z.2.1.2 :=
    (Primrec.eq.comp px (Primrec.succ.comp nx)).and (Primrec.eq.comp ny py)
  have cU : PrimrecPred fun z : Z => z.2.2.1 = z.2.1.1 ∧ z.2.1.2 = z.2.2.2 + 1 :=
    (Primrec.eq.comp nx px).and (Primrec.eq.comp py (Primrec.succ.comp ny))
  have cD : PrimrecPred fun z : Z => z.2.2.1 = z.2.1.1 ∧ z.2.2.2 = z.2.1.2 + 1 :=
    (Primrec.eq.comp nx px).and (Primrec.eq.comp ny (Primrec.succ.comp py))
  exact (Primrec.ite (Primrec.eq.comp hk (Primrec.const (.oneWay .right))) cR.decide
    (Primrec.ite (Primrec.eq.comp hk (Primrec.const (.oneWay .left))) cL.decide
    (Primrec.ite (Primrec.eq.comp hk (Primrec.const (.oneWay .up))) cU.decide
    (Primrec.ite (Primrec.eq.comp hk (Primrec.const (.oneWay .down))) cD.decide
    (Primrec.const true))))).of_eq fun z => by
      rcases z with ⟨k, ⟨x, y⟩, ⟨nx', ny'⟩⟩
      cases k with
      | oneWay dir => cases dir <;> simp [smm1OneWayOk, oneWayAllows]
      | _ => simp [smm1OneWayOk]

private theorem primrec_smm1StepDec :
    Primrec fun z :
        (List Smm1DecChamber × List (ℕ × ℕ) × Option (ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
      if z.1.2.2.1 == some (z.2.1, z.2.2 + 1) then (z.1.2.1, none)
      else match z.1.1.find? fun d =>
          d.hx == z.2.1 && d.hy == z.2.2 && z.1.2.2.2 == z.2.2 + 1 with
      | some d =>
        if (d.tx, d.ty) ∈ z.1.2.1 then
          (z.1.2.1.erase (d.tx, d.ty), some (d.sx, d.sy))
        else (z.1.2.1, none)
      | none => (z.1.2.1, z.1.2.2.1) := by
  let Z := (List Smm1DecChamber × List (ℕ × ℕ) × Option (ℕ × ℕ) × ℕ) × (ℕ × ℕ)
  have hdc : Primrec fun z : Z => z.1.1 := Primrec.fst.comp Primrec.fst
  have hgs : Primrec fun z : Z => z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hbg : Primrec fun z : Z => z.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hpy : Primrec fun z : Z => z.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hnx : Primrec fun z : Z => z.2.1 := Primrec.fst.comp Primrec.snd
  have hny : Primrec fun z : Z => z.2.2 := Primrec.snd.comp Primrec.snd
  have hfind := primrec_listFind (α := Smm1DecChamber) (σ := ℕ × ℕ × ℕ)
    (fun a d => d.hx == a.1 && d.hy == a.2.1 && a.2.2 == a.2.1 + 1) ?_
  · have hdecFind : Primrec fun z : Z =>
        z.1.1.find? fun d => d.hx == z.2.1 && d.hy == z.2.2 && z.1.2.2.2 == z.2.2 + 1 :=
      hfind.comp (Primrec.pair hnx (Primrec.pair hny hpy)) hdc
    have hcur : Primrec fun z : Z => (z.1.2.1, z.1.2.2.1) := Primrec.pair hgs hbg
    have hsome : Primrec₂ fun (z : Z) (d : Smm1DecChamber) =>
        if (d.tx, d.ty) ∈ z.1.2.1 then
          (z.1.2.1.erase (d.tx, d.ty), some (d.sx, d.sy))
        else (z.1.2.1, none) := by
      have hdeq : Primrec fun w : Z × Smm1DecChamber =>
          ((w.2.hx, w.2.hy), (w.2.tx, w.2.ty), (w.2.sx, w.2.sy)) :=
        (Primrec.of_equiv (e := smm1DecChamberEquiv)).comp Primrec.snd
      have htxy : Primrec fun w : Z × Smm1DecChamber => (w.2.tx, w.2.ty) :=
        Primrec.fst.comp (Primrec.snd.comp hdeq)
      have hsxy : Primrec fun w : Z × Smm1DecChamber => (w.2.sx, w.2.sy) :=
        Primrec.snd.comp (Primrec.snd.comp hdeq)
      have hgs_z := hgs.comp (Primrec.fst : Primrec fun w : Z × Smm1DecChamber => w.1)
      exact (Primrec.ite (primrec_listMem.comp (Primrec.pair htxy hgs_z))
        (Primrec.pair (primrec_listErase.comp hgs_z htxy) (Primrec.option_some.comp hsxy))
        (Primrec.pair hgs_z (Primrec.const (none : Option (ℕ × ℕ))))).to₂
    have hmatch : Primrec fun z : Z =>
        match z.1.1.find? fun d =>
            d.hx == z.2.1 && d.hy == z.2.2 && z.1.2.2.2 == z.2.2 + 1 with
        | some d =>
          if (d.tx, d.ty) ∈ z.1.2.1 then
            (z.1.2.1.erase (d.tx, d.ty), some (d.sx, d.sy))
          else (z.1.2.1, none)
        | none => (z.1.2.1, z.1.2.2.1) :=
      (Primrec.option_casesOn hdecFind hcur hsome).of_eq fun z => by
        cases h : z.1.1.find? fun d =>
            d.hx == z.2.1 && d.hy == z.2.2 && z.1.2.2.2 == z.2.2 + 1 <;> rfl
    have hbeqb : PrimrecPred fun z : Z => z.1.2.2.1 = some (z.2.1, z.2.2 + 1) :=
      Primrec.eq.comp hbg (Primrec.option_some.comp (Primrec.pair hnx (Primrec.succ.comp hny)))
    exact (Primrec.ite hbeqb
      (Primrec.pair hgs (Primrec.const (none : Option (ℕ × ℕ)))) hmatch).of_eq
      fun z => by by_cases h : z.1.2.2.1 = some (z.2.1, z.2.2 + 1) <;> simp [h]
  · have hd1 : Primrec fun z : (ℕ × ℕ × ℕ) × Smm1DecChamber => (z.2.hx, z.2.hy) :=
      Primrec.fst.comp ((Primrec.of_equiv (e := smm1DecChamberEquiv)).comp Primrec.snd)
    have a1 : Primrec fun z : (ℕ × ℕ × ℕ) × Smm1DecChamber => z.1.1 := Primrec.fst.comp Primrec.fst
    have a21 : Primrec fun z : (ℕ × ℕ × ℕ) × Smm1DecChamber => z.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have a22 : Primrec fun z : (ℕ × ℕ × ℕ) × Smm1DecChamber => z.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    exact (((Primrec.eq.comp (Primrec.fst.comp hd1) a1).and
      (Primrec.eq.comp (Primrec.snd.comp hd1) a21)).and
      (Primrec.eq.comp a22 (Primrec.succ.comp a21))).decide.to₂.of_eq fun _ _ => by
        apply Bool.eq_iff_iff.2
        simp [Bool.and_eq_true, beq_iff_eq]

private theorem primrec_smm1StepInc :
    Primrec fun z :
        (List Smm1IncChamber × Smm1TileKind × ℕ) ×
        (List (ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × ℕ)) =>
      let incC := z.1.1
      let tk := z.1.2.1
      let pTimer := z.1.2.2
      let pChamber := z.2.1
      let gs1 := z.2.2.1
      let n := z.2.2.2
      if tk == .pSwitchTrigger then
        let loaded := incC.filter fun c => smmInScreen n.1 n.2 c.cx c.cy
        let newCh := loaded.foldl
          (fun acc c => if (c.cx, c.cy) ∈ acc then acc else (c.cx, c.cy) :: acc) pChamber
        (2, newCh, gs1)
      else if pTimer == 1 then
        let dropCh := incC.filter fun c =>
          decide ((c.cx, c.cy) ∈ pChamber) && smmInScreen n.1 n.2 c.cx c.cy
        let remCh := pChamber.filter fun pt =>
          !dropCh.any fun c => c.cx == pt.1 && c.cy == pt.2
        let gs2 := dropCh.foldl (fun acc c => (c.tx, c.ty) :: acc) gs1
        (0, remCh, gs2)
      else
        (pTimer - 1, pChamber, gs1) := by
  let Z := (List Smm1IncChamber × Smm1TileKind × ℕ) × (List (ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × ℕ))
  have hic : Primrec fun z : Z => z.1.1 := Primrec.fst.comp Primrec.fst
  have htk : Primrec fun z : Z => z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hpt : Primrec fun z : Z => z.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hch : Primrec fun z : Z => z.2.1 := Primrec.fst.comp Primrec.snd
  have hgs1 : Primrec fun z : Z => z.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hn : Primrec fun z : Z => z.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hloaded : Primrec fun z : Z =>
      z.1.1.filter fun c => smmInScreen z.2.2.2.1 z.2.2.2.2 c.cx c.cy := by
    have hpred : Primrec₂ fun (z : Z) (c : Smm1IncChamber) =>
        if smmInScreen z.2.2.2.1 z.2.2.2.2 c.cx c.cy then [c] else ([] : List Smm1IncChamber) :=
      (Primrec.ite
        (Primrec.eq.comp (primrec_smmInScreen.comp (Primrec.pair (hn.comp Primrec.fst)
          (Primrec.fst.comp ((Primrec.of_equiv (e := smm1IncChamberEquiv)).comp Primrec.snd))))
          (Primrec.const true))
        (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List Smm1IncChamber)))
        (Primrec.const ([] : List Smm1IncChamber))).to₂
    exact (Primrec.list_flatMap hic hpred).of_eq fun z => (filter_eq_flatMap _ _).symm
  have hnewCh : Primrec fun z : Z =>
      (z.1.1.filter fun c => smmInScreen z.2.2.2.1 z.2.2.2.2 c.cx c.cy).foldl
        (fun acc c => if (c.cx, c.cy) ∈ acc then acc else (c.cx, c.cy) :: acc) z.2.1 := by
    have hstep : Primrec₂ fun (z : Z) (ac : List (ℕ × ℕ) × Smm1IncChamber) =>
        if (ac.2.cx, ac.2.cy) ∈ ac.1 then ac.1 else (ac.2.cx, ac.2.cy) :: ac.1 := by
      have hc : Primrec fun w : Z × List (ℕ × ℕ) × Smm1IncChamber => (w.2.2.cx, w.2.2.cy) :=
        Primrec.fst.comp ((Primrec.of_equiv (e := smm1IncChamberEquiv)).comp
          (Primrec.snd.comp Primrec.snd))
      have hacc : Primrec fun w : Z × List (ℕ × ℕ) × Smm1IncChamber => w.2.1 :=
        Primrec.fst.comp Primrec.snd
      exact (Primrec.ite (primrec_listMem.comp (Primrec.pair hc hacc))
        hacc (Primrec.list_cons.comp hc hacc)).to₂
    exact Primrec.list_foldl hloaded hch hstep
  have hdropCh : Primrec fun z : Z =>
      z.1.1.filter fun c =>
        decide ((c.cx, c.cy) ∈ z.2.1) && smmInScreen z.2.2.2.1 z.2.2.2.2 c.cx c.cy := by
    have hcxcy : Primrec fun w : Z × Smm1IncChamber => (w.2.cx, w.2.cy) :=
      Primrec.fst.comp ((Primrec.of_equiv (e := smm1IncChamberEquiv)).comp Primrec.snd)
    have hpred : Primrec₂ fun (z : Z) (c : Smm1IncChamber) =>
        if decide ((c.cx, c.cy) ∈ z.2.1) && smmInScreen z.2.2.2.1 z.2.2.2.2 c.cx c.cy then [c]
        else ([] : List Smm1IncChamber) :=
      (Primrec.ite
        ((primrec_listMem.comp (Primrec.pair hcxcy (hch.comp Primrec.fst))).and
          (Primrec.eq.comp (primrec_smmInScreen.comp (Primrec.pair (hn.comp Primrec.fst) hcxcy))
            (Primrec.const true)))
        (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List Smm1IncChamber)))
        (Primrec.const ([] : List Smm1IncChamber))).to₂.of_eq fun _ _ => by
          simp [Bool.and_eq_true]
    exact (Primrec.list_flatMap hic hpred).of_eq fun z => (filter_eq_flatMap _ _).symm
  have hremCh : Primrec fun z : Z =>
      z.2.1.filter fun pt =>
        !(z.1.1.filter fun c =>
          decide ((c.cx, c.cy) ∈ z.2.1) && smmInScreen z.2.2.2.1 z.2.2.2.2 c.cx c.cy).any
          fun c => c.cx == pt.1 && c.cy == pt.2 := by
    have hany : Primrec fun w : Z × (ℕ × ℕ) =>
        (w.1.1.1.filter fun c =>
          decide ((c.cx, c.cy) ∈ w.1.2.1) &&
            smmInScreen w.1.2.2.2.1 w.1.2.2.2.2 c.cx c.cy).any
          fun c => c.cx == w.2.1 && c.cy == w.2.2 :=
      (Primrec.list_any (hdropCh.comp Primrec.fst)
        ((Primrec.eq.comp
          (Primrec.fst.comp ((Primrec.of_equiv (e := smm1IncChamberEquiv)).comp Primrec.snd))
          (Primrec.snd.comp Primrec.fst)).decide).to₂).of_eq fun z => by
            congr 1
    have hpred : Primrec₂ fun (z : Z) (pt : ℕ × ℕ) =>
        if !(z.1.1.filter fun c =>
            decide ((c.cx, c.cy) ∈ z.2.1) &&
              smmInScreen z.2.2.2.1 z.2.2.2.2 c.cx c.cy).any
            (fun c => c.cx == pt.1 && c.cy == pt.2) then [pt]
        else ([] : List (ℕ × ℕ)) :=
      (Primrec.ite (Primrec.eq.comp hany (Primrec.const false))
        (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List (ℕ × ℕ))))
        (Primrec.const ([] : List (ℕ × ℕ)))).to₂.of_eq fun _ _ => by
          cases List.any _ _ <;> rfl
    exact (Primrec.list_flatMap hch hpred).of_eq fun z => (filter_eq_flatMap _ _).symm
  have hgs2 : Primrec fun z : Z =>
      (z.1.1.filter fun c =>
        decide ((c.cx, c.cy) ∈ z.2.1) && smmInScreen z.2.2.2.1 z.2.2.2.2 c.cx c.cy).foldl
        (fun acc c => (c.tx, c.ty) :: acc) z.2.2.1 := by
    have hstep : Primrec₂ fun (z : Z) (ac : List (ℕ × ℕ) × Smm1IncChamber) =>
        (ac.2.tx, ac.2.ty) :: ac.1 := by
      have htxty : Primrec fun w : Z × List (ℕ × ℕ) × Smm1IncChamber => (w.2.2.tx, w.2.2.ty) :=
        Primrec.snd.comp ((Primrec.of_equiv (e := smm1IncChamberEquiv)).comp
          (Primrec.snd.comp Primrec.snd))
      exact (Primrec.list_cons.comp htxty (Primrec.fst.comp Primrec.snd)).to₂
    exact Primrec.list_foldl hdropCh hgs1 hstep
  let bT := Primrec.pair (Primrec.const 2) (Primrec.pair hnewCh hgs1)
  let b1 := Primrec.pair (Primrec.const 0) (Primrec.pair hremCh hgs2)
  let bE := Primrec.pair (Primrec.pred.comp hpt) (Primrec.pair hch hgs1)
  exact (Primrec.ite (Primrec.eq.comp htk (Primrec.const Smm1TileKind.pSwitchTrigger)) bT
    (Primrec.ite (Primrec.eq.comp hpt (Primrec.const 1)) b1 bE)).of_eq fun z => by
      by_cases ht : z.1.2.1 = .pSwitchTrigger
      · simp [ht]
      · by_cases hp : z.1.2.2 = 1 <;> simp [ht, hp]

private theorem primrec_smm1StepDec_fn :
    Primrec fun z :
        (List Smm1DecChamber × List (ℕ × ℕ) × Option (ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
      smm1StepDecFn z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2.1 z.2.2 :=
  primrec_smm1StepDec.of_eq fun _ => rfl

private theorem primrec_smm1StepInc_fn :
    Primrec fun z :
        (List Smm1IncChamber × Smm1TileKind × ℕ) ×
        (List (ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × ℕ)) =>
      smm1StepIncFn z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 :=
  primrec_smm1StepInc.of_eq fun _ => rfl

private theorem primrec_smm1StepCandA :
    Primrec fun z : (Smm1Level × Smm1State × Smm1State) × (ℕ × ℕ) =>
      let q := z.1
      let n := z.2
      let tk := smm1TileAt q.1 n
      let tkCur := smm1TileAt q.1 (q.2.1.px, q.2.1.py)
      smmAdj (q.2.1.px, q.2.1.py) n &&
      decide (n.1 < q.1.width ∧ n.2 < q.1.height) &&
      !smm1TileSolid q.2.1.px q.2.1.py q.2.1.pTimer n tk &&
      decide (tk ≠ .spike) &&
      (!decide (tk = .semisolid ∨ tk = .trackPlatform) || decide (n.2 ≠ q.2.1.py + 1)) &&
      smm1OneWayOk tkCur q.2.1.px q.2.1.py n.1 n.2 &&
      smm1OneWayOk tk q.2.1.px q.2.1.py n.1 n.2 &&
      !decide (n ∈ q.2.1.goombas) := by
  let P := Smm1Level × Smm1State × Smm1State
  let Z := P × (ℕ × ℕ)
  have hl : Primrec fun z : Z => z.1.1 := Primrec.fst.comp Primrec.fst
  have hs0 : Primrec fun z : Z => z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hn : Primrec fun z : Z => z.2 := Primrec.snd
  have hnx : Primrec fun z : Z => z.2.1 := Primrec.fst.comp hn
  have hny : Primrec fun z : Z => z.2.2 := Primrec.snd.comp hn
  have hx := primrec_spx.comp hs0; have hy := primrec_spy.comp hs0
  have hxy := Primrec.pair hx hy
  have htk := primrec_smm1TileAt.comp (Primrec.pair hl hn)
  have htkCur := primrec_smm1TileAt.comp (Primrec.pair hl hxy)
  have hbAdj : Primrec fun z : Z => smmAdj (z.1.2.1.px, z.1.2.1.py) z.2 :=
    (((Primrec.eq.comp (Primrec.succ.comp hx) hnx).and (Primrec.eq.comp hy hny)).or
    (((Primrec.eq.comp (Primrec.succ.comp hnx) hx).and (Primrec.eq.comp hy hny)).or
    (((Primrec.eq.comp hx hnx).and (Primrec.eq.comp (Primrec.succ.comp hy) hny)).or
    ((Primrec.eq.comp hx hnx).and (Primrec.eq.comp (Primrec.succ.comp hny) hy))))).decide
  have hbBd : Primrec fun z : Z => decide (z.2.1 < z.1.1.width ∧ z.2.2 < z.1.1.height) :=
    ((Primrec.nat_lt.comp hnx (primrec_lvlWidth.comp hl)).and
      (Primrec.nat_lt.comp hny (primrec_lvlHeight.comp hl))).decide
  have hbNotSolid : Primrec fun z : Z =>
      !smm1TileSolid z.1.2.1.px z.1.2.1.py z.1.2.1.pTimer z.2 (smm1TileAt z.1.1 z.2) :=
    primrec_boolNot.comp (primrec_smm1TileSolid.comp
      (Primrec.pair (Primrec.pair hxy (primrec_spTimer.comp hs0)) (Primrec.pair hn htk)))
  have hbNotSpike : Primrec fun z : Z => decide (smm1TileAt z.1.1 z.2 ≠ .spike) :=
    (Primrec.eq.comp htk (Primrec.const Smm1TileKind.spike)).not.decide
  have hbSemi : Primrec fun z : Z =>
      !decide (smm1TileAt z.1.1 z.2 = .semisolid ∨ smm1TileAt z.1.1 z.2 = .trackPlatform) ||
        decide (z.2.2 ≠ z.1.2.1.py + 1) :=
    (((Primrec.eq.comp htk (Primrec.const Smm1TileKind.semisolid)).or
      (Primrec.eq.comp htk (Primrec.const Smm1TileKind.trackPlatform))).not.or
      (Primrec.eq.comp hny (Primrec.succ.comp hy)).not).decide.of_eq fun z => by
        apply Bool.eq_iff_iff.2; simp [Bool.or_eq_true, not_or]
  have hbOwCur : Primrec fun z : Z =>
      smm1OneWayOk (smm1TileAt z.1.1 (z.1.2.1.px, z.1.2.1.py))
        z.1.2.1.px z.1.2.1.py z.2.1 z.2.2 :=
    primrec_smm1OneWayOk.comp (Primrec.pair htkCur (Primrec.pair hxy hn))
  have hbOwN : Primrec fun z : Z =>
      smm1OneWayOk (smm1TileAt z.1.1 z.2) z.1.2.1.px z.1.2.1.py z.2.1 z.2.2 :=
    primrec_smm1OneWayOk.comp (Primrec.pair htk (Primrec.pair hxy hn))
  have hbNoG : Primrec fun z : Z => !decide (z.2 ∈ z.1.2.1.goombas) :=
    (primrec_listMem.comp (Primrec.pair hn (primrec_sgoombas.comp hs0))).not.decide.of_eq
      fun z => by apply Bool.eq_iff_iff.2; simp
  have b1 := primrec_boolAnd.comp hbOwN hbNoG
  have b2 := primrec_boolAnd.comp hbOwCur b1
  have b3 := primrec_boolAnd.comp hbSemi b2
  have b4 := primrec_boolAnd.comp hbNotSpike b3
  have b5 := primrec_boolAnd.comp hbNotSolid b4
  have b6 := primrec_boolAnd.comp hbBd b5
  exact (primrec_boolAnd.comp hbAdj b6).of_eq fun z => by simp [Bool.and_assoc]

private theorem primrec_smm1StepCandB :
    Primrec fun z : (Smm1Level × Smm1State × Smm1State) × (ℕ × ℕ) =>
      let q := z.1
      let n := z.2
      let tk := smm1TileAt q.1 n
      let tkB := smm1TileAt q.1 (n.1, n.2 + 1)
      let tkB2 := smm1TileAt q.1 (n.1, n.2 + 2)
      (!decide (tkB = .coin ∨ tkB = .brick) ||
        smm1TileSolid q.2.1.px q.2.1.py q.2.1.pTimer (n.1, n.2 + 1) tkB) &&
      (!decide (tkB = .spike ∨ (tkB = .air ∧ tkB2 = .spike)) ||
        decide (q.2.1.bouncedGoomba = some (n.1, n.2 + 1))) &&
      let decRes := smm1StepDecFn q.1.decChambers q.2.1.goombas q.2.1.bouncedGoomba
        q.2.1.py n.1 n.2
      let incRes :=
        smm1StepIncFn q.1.incChambers tk q.2.1.pTimer q.2.1.pChamber decRes.1 n.1 n.2
      decide (q.2.2.px = n.1 ∧ q.2.2.py = n.2 ∧ q.2.2.goombas = incRes.2.2 ∧
        q.2.2.pTimer = incRes.1 ∧ q.2.2.pChamber = incRes.2.1 ∧
        q.2.2.bouncedGoomba = decRes.2) := by
  let P := Smm1Level × Smm1State × Smm1State
  let Z := P × (ℕ × ℕ)
  have hl : Primrec fun z : Z => z.1.1 := Primrec.fst.comp Primrec.fst
  have hs0 : Primrec fun z : Z => z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hs1 : Primrec fun z : Z => z.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hn : Primrec fun z : Z => z.2 := Primrec.snd
  have hnx : Primrec fun z : Z => z.2.1 := Primrec.fst.comp hn
  have hny : Primrec fun z : Z => z.2.2 := Primrec.snd.comp hn
  have hx := primrec_spx.comp hs0; have hy := primrec_spy.comp hs0
  have hxy := Primrec.pair hx hy
  have hnb1 := Primrec.pair hnx (Primrec.succ.comp hny)
  have htk := primrec_smm1TileAt.comp (Primrec.pair hl hn)
  have htkB := primrec_smm1TileAt.comp (Primrec.pair hl hnb1)
  have htkB2 := primrec_smm1TileAt.comp (Primrec.pair hl
    (Primrec.pair hnx (Primrec.nat_add.comp hny (Primrec.const 2))))
  have hsolidB : Primrec fun z : Z =>
      smm1TileSolid z.1.2.1.px z.1.2.1.py z.1.2.1.pTimer (z.2.1, z.2.2 + 1)
        (smm1TileAt z.1.1 (z.2.1, z.2.2 + 1)) :=
    primrec_smm1TileSolid.comp
      (Primrec.pair (Primrec.pair hxy (primrec_spTimer.comp hs0)) (Primrec.pair hnb1 htkB))
  have hbCbs : Primrec fun z : Z =>
      !decide (smm1TileAt z.1.1 (z.2.1, z.2.2 + 1) = .coin ∨
          smm1TileAt z.1.1 (z.2.1, z.2.2 + 1) = .brick) ||
        smm1TileSolid z.1.2.1.px z.1.2.1.py z.1.2.1.pTimer (z.2.1, z.2.2 + 1)
          (smm1TileAt z.1.1 (z.2.1, z.2.2 + 1)) :=
    (((Primrec.eq.comp htkB (Primrec.const Smm1TileKind.coin)).or
      (Primrec.eq.comp htkB (Primrec.const Smm1TileKind.brick))).not.or
      (Primrec.eq.comp hsolidB (Primrec.const true))).decide.of_eq fun z => by
        apply Bool.eq_iff_iff.2; simp [Bool.or_eq_true, not_or]
  have hbSpks : Primrec fun z : Z =>
      !decide (smm1TileAt z.1.1 (z.2.1, z.2.2 + 1) = .spike ∨
          (smm1TileAt z.1.1 (z.2.1, z.2.2 + 1) = .air ∧
            smm1TileAt z.1.1 (z.2.1, z.2.2 + 2) = .spike)) ||
        decide (z.1.2.1.bouncedGoomba = some (z.2.1, z.2.2 + 1)) :=
    (((Primrec.eq.comp htkB (Primrec.const Smm1TileKind.spike)).or
      ((Primrec.eq.comp htkB (Primrec.const Smm1TileKind.air)).and
        (Primrec.eq.comp htkB2 (Primrec.const Smm1TileKind.spike)))).not.or
      (Primrec.eq.comp (primrec_sbounced.comp hs0) (Primrec.option_some.comp hnb1))).decide.of_eq
      fun z => by apply Bool.eq_iff_iff.2; simp [Bool.or_eq_true, not_or]
  have hdec := primrec_smm1StepDec_fn.comp
    (Primrec.pair
      (Primrec.pair (primrec_lvlDecChambers.comp hl)
        (Primrec.pair (primrec_sgoombas.comp hs0)
          (Primrec.pair (primrec_sbounced.comp hs0) hy)))
      hn)
  have hinc := primrec_smm1StepInc_fn.comp
    (Primrec.pair
      (Primrec.pair (primrec_lvlIncChambers.comp hl)
        (Primrec.pair htk (primrec_spTimer.comp hs0)))
      (Primrec.pair (primrec_spChamber.comp hs0)
        (Primrec.pair (Primrec.fst.comp hdec) hn)))
  have hbEq : Primrec fun z : Z =>
      let tk := smm1TileAt z.1.1 z.2
      let decRes := smm1StepDecFn z.1.1.decChambers z.1.2.1.goombas z.1.2.1.bouncedGoomba
        z.1.2.1.py z.2.1 z.2.2
      let incRes := smm1StepIncFn z.1.1.incChambers tk z.1.2.1.pTimer z.1.2.1.pChamber
        decRes.1 z.2.1 z.2.2
      decide (z.1.2.2.px = z.2.1 ∧ z.1.2.2.py = z.2.2 ∧
        z.1.2.2.goombas = incRes.2.2 ∧ z.1.2.2.pTimer = incRes.1 ∧
        z.1.2.2.pChamber = incRes.2.1 ∧ z.1.2.2.bouncedGoomba = decRes.2) :=
    ((Primrec.eq.comp (primrec_spx.comp hs1) hnx).and
    ((Primrec.eq.comp (primrec_spy.comp hs1) hny).and
    ((Primrec.eq.comp (primrec_sgoombas.comp hs1) (Primrec.snd.comp (Primrec.snd.comp hinc))).and
    ((Primrec.eq.comp (primrec_spTimer.comp hs1) (Primrec.fst.comp hinc)).and
    ((Primrec.eq.comp (primrec_spChamber.comp hs1) (Primrec.fst.comp (Primrec.snd.comp hinc))).and
    (Primrec.eq.comp (primrec_sbounced.comp hs1) (Primrec.snd.comp hdec))))))).decide
  exact (primrec_boolAnd.comp hbCbs (primrec_boolAnd.comp hbSpks hbEq)).of_eq fun z => by
    simp [Bool.and_assoc]

private theorem primrec_smm1StepCand :
    Primrec₂ fun (q : Smm1Level × Smm1State × Smm1State) (n : ℕ × ℕ) =>
      smmAdj (q.2.1.px, q.2.1.py) n &&
      decide (n.1 < q.1.width ∧ n.2 < q.1.height) &&
      let tk := smm1TileAt q.1 n
      let tkCur := smm1TileAt q.1 (q.2.1.px, q.2.1.py)
      let tkB := smm1TileAt q.1 (n.1, n.2 + 1)
      let tkB2 := smm1TileAt q.1 (n.1, n.2 + 2)
      !smm1TileSolid q.2.1.px q.2.1.py q.2.1.pTimer n tk &&
      decide (tk ≠ .spike) &&
      (!decide (tk = .semisolid ∨ tk = .trackPlatform) || decide (n.2 ≠ q.2.1.py + 1)) &&
      smm1OneWayOk tkCur q.2.1.px q.2.1.py n.1 n.2 &&
      smm1OneWayOk tk q.2.1.px q.2.1.py n.1 n.2 &&
      !decide (n ∈ q.2.1.goombas) &&
      (!decide (tkB = .coin ∨ tkB = .brick) ||
        smm1TileSolid q.2.1.px q.2.1.py q.2.1.pTimer (n.1, n.2 + 1) tkB) &&
      (!decide (tkB = .spike ∨ (tkB = .air ∧ tkB2 = .spike)) ||
        decide (q.2.1.bouncedGoomba = some (n.1, n.2 + 1))) &&
      let decRes := smm1StepDecFn q.1.decChambers q.2.1.goombas q.2.1.bouncedGoomba
        q.2.1.py n.1 n.2
      let incRes :=
        smm1StepIncFn q.1.incChambers tk q.2.1.pTimer q.2.1.pChamber decRes.1 n.1 n.2
      decide (q.2.2.px = n.1 ∧ q.2.2.py = n.2 ∧ q.2.2.goombas = incRes.2.2 ∧
        q.2.2.pTimer = incRes.1 ∧ q.2.2.pChamber = incRes.2.1 ∧
        q.2.2.bouncedGoomba = decRes.2) :=
  (primrec_boolAnd.comp primrec_smm1StepCandA primrec_smm1StepCandB).to₂.of_eq fun _ _ => by
    simp only [Bool.and_assoc]

private theorem primrec_smm1StepBool :
    Primrec fun q : Smm1Level × Smm1State × Smm1State => smm1StepBool q.1 q.2.1 q.2.2 := by
  let P := Smm1Level × Smm1State × Smm1State
  have hs : Primrec fun q : P => q.2.1 := Primrec.fst.comp Primrec.snd
  have hnbs : Primrec fun q : P =>
      [(q.2.1.px + 1, q.2.1.py), (q.2.1.px, q.2.1.py + 1),
       (q.2.1.px - 1, q.2.1.py), (q.2.1.px, q.2.1.py - 1)] := by
    have hx := primrec_spx.comp hs; have hy := primrec_spy.comp hs
    exact Primrec.list_cons.comp (Primrec.pair (Primrec.succ.comp hx) hy)
      (Primrec.list_cons.comp (Primrec.pair hx (Primrec.succ.comp hy))
      (Primrec.list_cons.comp (Primrec.pair (Primrec.pred.comp hx) hy)
      (Primrec.list_cons.comp (Primrec.pair hx (Primrec.pred.comp hy)) (Primrec.const []))))
  exact (Primrec.list_any hnbs primrec_smm1StepCand).of_eq fun q => rfl

/-- Reachability in a Super Mario Maker 1 level (`style`) is recursively enumerable (`REPred`). -/
theorem smm1Reachable_rePred (style : SmmNormalStyle) : REPred (Smm1Reachable style) := by
  have hinit : Primrec smm1InitState :=
    ((Primrec.of_equiv_symm (e := smm1StateEquiv)).comp
      (Primrec.pair primrec_lvlStart (Primrec.pair primrec_lvlInitGoombas
        (Primrec.pair (Primrec.const 0)
          (Primrec.pair (Primrec.const []) (Primrec.const none)))))).of_eq fun _ => rfl
  have hvalid : Primrec fun q : Smm1Level × List Smm1State =>
      validSmm1Trace q.1 (smm1InitState q.1) q.2 := by
    have hstep : Primrec₂ fun (q : Smm1Level × List Smm1State)
        (ac : (Bool × Smm1State) × Smm1State) =>
        (ac.1.1 && smm1StepBool q.1 ac.1.2 ac.2, ac.2) := by
      have hacc : Primrec fun z : (Smm1Level × List Smm1State) ×
          ((Bool × Smm1State) × Smm1State) => z.2 := Primrec.snd
      have hst := primrec_smm1StepBool.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp hacc)) (Primrec.snd.comp hacc)))
      have hb := ((Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp hacc))
        (Primrec.const true)).and (Primrec.eq.comp hst (Primrec.const true))).decide
      exact (Primrec.pair hb (Primrec.snd.comp hacc)).to₂.of_eq fun _ _ => by simp
    have hfold := Primrec.fst.comp (Primrec.list_foldl Primrec.snd
      (Primrec.pair (Primrec.const true) (hinit.comp Primrec.fst)) hstep)
    refine hfold.of_eq fun q => ?_
    suffices ∀ cur tr,
        (tr.foldl (fun (acc : Bool × Smm1State) s =>
          (acc.1 && smm1StepBool q.1 acc.2 s, s)) (true, cur)).1 =
        validSmm1Trace q.1 cur tr from this (smm1InitState q.1) q.2
    intro cur tr
    induction tr generalizing cur with
    | nil => rfl
    | cons a l ih =>
      simp only [List.foldl_cons, Bool.true_and, validSmm1Trace]
      cases h : smm1StepBool q.1 cur a
      · have hfl : ∀ cur' (l' : List Smm1State),
            (l'.foldl (fun (acc : Bool × Smm1State) s =>
              (acc.1 && smm1StepBool q.1 acc.2 s, s)) (false, cur')).1 = false := by
          intro cur' l'
          induction l' generalizing cur' with
          | nil => rfl
          | cons _ _ ih' => simpa [List.foldl_cons, Bool.false_and] using ih' _
        simpa using hfl a l
      · exact ih a
  have hlast : Primrec fun q : Smm1Level × List Smm1State =>
      q.2.getLastD (smm1InitState q.1) := by
    have hfl := Primrec.list_foldl Primrec.snd (hinit.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd).to₂
    refine hfl.of_eq fun q => ?_
    have hfold : ∀ (d : Smm1State) (l : List Smm1State),
        l.foldl (fun _ s => s) d = l.getLastD d := by
      intro d l
      induction l generalizing d with
      | nil => simp [List.getLastD]
      | cons a l ih => simp only [List.foldl_cons, ih]; cases l <;> simp [List.getLastD]
    exact hfold (smm1InitState q.1) q.2
  have hcheck : Primrec fun q : Smm1Level × List Smm1State =>
      decide (q.1.style = style ∧ validSmm1Trace q.1 (smm1InitState q.1) q.2 = true ∧
        (q.2.getLastD (smm1InitState q.1)).px = q.1.goal.1 ∧
        (q.2.getLastD (smm1InitState q.1)).py = q.1.goal.2) :=
    ((Primrec.eq.comp (primrec_lvlStyle.comp Primrec.fst) (Primrec.const style)).and
      ((Primrec.eq.comp hvalid (Primrec.const true)).and
      ((Primrec.eq.comp (primrec_spx.comp hlast)
          (Primrec.fst.comp (primrec_lvlGoal.comp Primrec.fst))).and
      (Primrec.eq.comp (primrec_spy.comp hlast)
          (Primrec.snd.comp (primrec_lvlGoal.comp Primrec.fst)))))).decide
  refine (ComputablePred.rePred_exists
    (p := fun lvl tr =>
      (decide (lvl.style = style ∧ validSmm1Trace lvl (smm1InitState lvl) tr = true ∧
        (tr.getLastD (smm1InitState lvl)).px = lvl.goal.1 ∧
        (tr.getLastD (smm1InitState lvl)).py = lvl.goal.2)) = true)
    ?_).of_eq fun lvl => ?_
  · exact ComputablePred.computable_iff.2 ⟨_, hcheck.to_comp, rfl⟩
  · simp [Smm1Reachable]

end Smm1REPred

end Papers.arxiv_2405_10546
