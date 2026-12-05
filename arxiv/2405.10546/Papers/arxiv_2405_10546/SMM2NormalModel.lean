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
import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Tactic.FinCases

/-!
# Super Mario Maker 2 (Normal Styles) Decision Model (Section 4.2, Theorem 4.2)

Formalizes the four normal styles (`SMB1`, `SMB3`, `SMW`, `NSMBU`) of *Super Mario Maker 2*
(`§4.2`), including global ground track platforms, Goomba counters, on/off switches and blocks,
donut blocks, note blocks, P-switches and P-blocks, one-way walls, clown cars over spikes,
and proves `Smm2NormalReachable style` is recursively enumerable (`smm2NormalReachable_rePred`).
-/

public section

namespace Papers.arxiv_2405_10546

section Smm2NormalModel

/-- Tile kinds in a Super Mario Maker 2 normal-style course (`§4.2`). -/
inductive Smm2NormalTileKind where
  | air
  | ground
  | semisolid
  | trackPlatform
  | donutBlock
  | noteBlock
  | pSwitchTrigger
  | pBlock (solidWhenActive : Bool)
  | onOffSwitch
  | onOffBlock (solidWhenOn : Bool)
  | spike
  | oneWay (dir : CardinalDir)
  deriving DecidableEq, Repr

/-- Placed non-default tile in an `Smm2NormalLevel`. -/
structure Smm2NormalTile where
  /-- Tile x-coordinate. -/
  x : ℕ
  /-- Tile y-coordinate. -/
  y : ℕ
  /-- Tile kind at `(x, y)`. -/
  kind : Smm2NormalTileKind
  deriving DecidableEq, Repr

/-- Blaster/conveyor-timed shell + Goomba pipe increment chamber (`§4.2`). -/
structure Smm2NormalIncChamber where
  /-- Shell-timed Goomba chamber x-coordinate. -/
  cx : ℕ
  /-- Shell-timed Goomba chamber y-coordinate. -/
  cy : ℕ
  /-- Global-ground track x-coordinate receiving the Goomba. -/
  tx : ℕ
  /-- Global-ground track y-coordinate receiving the Goomba. -/
  ty : ℕ
  deriving DecidableEq, Repr

/-- P-switch / Thwomp-seesaw / clown-car decrement chamber over spike pit (`§4.2`). -/
structure Smm2NormalDecChamber where
  /-- P-switch trigger x-coordinate. -/
  hx : ℕ
  /-- P-switch trigger y-coordinate. -/
  hy : ℕ
  /-- Global-ground track x-coordinate holding counter Goombas. -/
  tx : ℕ
  /-- Global-ground track y-coordinate holding counter Goombas. -/
  ty : ℕ
  /-- Spike column x-coordinate holding the panicked clown car. -/
  sx : ℕ
  /-- Spike column y-coordinate holding the panicked clown car. -/
  sy : ℕ
  deriving DecidableEq, Repr

/-- Finite 2D Super Mario Maker 2 normal-style course description. -/
structure Smm2NormalLevel where
  /-- Normal game style (`SMB1`, `SMB3`, `SMW`, `NSMBU`). -/
  style : SmmNormalStyle
  /-- Course width in tiles. -/
  width : ℕ
  /-- Course height in tiles. -/
  height : ℕ
  /-- Explicit non-ground tiles in the course. -/
  tiles : List Smm2NormalTile
  /-- Increment chambers in the course. -/
  incChambers : List Smm2NormalIncChamber
  /-- Decrement chambers in the course. -/
  decChambers : List Smm2NormalDecChamber
  /-- Player starting coordinate. -/
  start : ℕ × ℕ
  /-- Goal coordinate. -/
  goal : ℕ × ℕ
  /-- Initial Goomba multiset of coordinates. -/
  initGoombas : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Dynamic configuration of an `Smm2NormalLevel`. -/
structure Smm2NormalState where
  /-- Player x-coordinate. -/
  px : ℕ
  /-- Player y-coordinate. -/
  py : ℕ
  /-- Multiset of Goomba coordinates on global ground. -/
  goombas : List (ℕ × ℕ)
  /-- Global on/off switch state (`true` = On/Red, `false` = Off/Blue). -/
  onState : Bool
  /-- Remaining conveyor-timed shell countdown steps. -/
  shellTimer : ℕ
  /-- Goomba in the shell-timed increment chamber, if any. -/
  shellChamber : List (ℕ × ℕ)
  /-- Goomba carried by the panicked clown car in a decrement spike column, if any. -/
  clownGoomba : Option (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Lookup tile at `(x, y)` in `lvl.tiles`, defaulting to solid `.ground` outside carved rooms. -/
@[expose] def smm2NormalTileAt (lvl : Smm2NormalLevel) (p : ℕ × ℕ) : Smm2NormalTileKind :=
  (lvl.tiles.foldl
    (fun acc t => if acc.isNone && t.x == p.1 && t.y == p.2 then some t.kind else acc)
    none).getD .ground

/-- Whether tile `k` acts solid under global `onState` (true = red on, false = blue on). -/
@[expose] def smm2NormalTileSolid (onState : Bool) (k : Smm2NormalTileKind) : Bool :=
  match k with
  | .ground => true
  | .onOffBlock solidWhenOn => if onState then solidWhenOn else !solidWhenOn
  | .pBlock solidWhenActive => !solidWhenActive
  | _ => false

/-- Check one-way constraint for tile `k` between `(px, py)` and `(nx, ny)`. -/
@[expose] def smm2NormalOneWayOk (k : Smm2NormalTileKind) (px py nx ny : ℕ) : Bool :=
  match k with
  | .oneWay dir => oneWayAllows dir px py nx ny
  | _ => true

/-- Decrement clown-car helper for `smm2NormalStepBool` (`§4.2`). -/
@[expose] def smm2NormalStepDecFn (dcs : List Smm2NormalDecChamber) (gs : List (ℕ × ℕ))
    (cg : Option (ℕ × ℕ)) (py nx ny : ℕ) : List (ℕ × ℕ) × Option (ℕ × ℕ) :=
  if cg == some (nx, ny + 1) then (gs, none)
  else match dcs.find? fun d => d.hx == nx && d.hy == ny && py == ny + 1 with
  | some d =>
    if (d.tx, d.ty) ∈ gs then (gs.erase (d.tx, d.ty), some (d.sx, d.sy)) else (gs, none)
  | none => (gs, cg)

/-- Increment on/off-switch + timed shell/Goomba-pipe helper for `smm2NormalStepBool` (`§4.2`). -/
@[expose] def smm2NormalStepIncFn (ics : List Smm2NormalIncChamber) (tk : Smm2NormalTileKind)
    (onState : Bool) (shellTimer : ℕ) (shellChamber gs1 : List (ℕ × ℕ)) (nx ny : ℕ) :
    Bool × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) :=
  if tk == .onOffSwitch then
    let loaded := ics.filter fun c => smmInScreen nx ny c.cx c.cy
    let newCh := loaded.foldl
      (fun acc c => if (c.cx, c.cy) ∈ acc then acc else (c.cx, c.cy) :: acc) shellChamber
    (!onState, 2, newCh, gs1)
  else if shellTimer == 1 then
    let dropCh := ics.filter fun c =>
      decide ((c.cx, c.cy) ∈ shellChamber) && smmInScreen nx ny c.cx c.cy
    let remCh := shellChamber.filter fun pt =>
      !dropCh.any fun c => c.cx == pt.1 && c.cy == pt.2
    let gs2 := dropCh.foldl (fun acc c => (c.tx, c.ty) :: acc) gs1
    (!onState, 0, remCh, gs2)
  else (onState, shellTimer - 1, shellChamber, gs1)

/-- Single-step Boolean transition checker for Super Mario Maker 2 normal styles (`§4.2`). -/
@[expose] def smm2NormalStepBool (lvl : Smm2NormalLevel) (s s' : Smm2NormalState) : Bool :=
  let tkCur := smm2NormalTileAt lvl (s.px, s.py)
  (List.any [(s.px + 1, s.py), (s.px, s.py + 1), (s.px - 1, s.py), (s.px, s.py - 1)]
    fun (nx, ny) =>
      smmAdj (s.px, s.py) (nx, ny) &&
      decide (nx < lvl.width ∧ ny < lvl.height) &&
      let tk := smm2NormalTileAt lvl (nx, ny)
      let tkBelow := smm2NormalTileAt lvl (nx, ny + 1)
      let tkBelow2 := smm2NormalTileAt lvl (nx, ny + 2)
      !smm2NormalTileSolid s.onState tk &&
      decide (tk ≠ .spike) &&
      (!decide (tk = .semisolid ∨ tk = .trackPlatform) || decide (ny ≠ s.py + 1)) &&
      smm2NormalOneWayOk tkCur s.px s.py nx ny &&
      smm2NormalOneWayOk tk s.px s.py nx ny &&
      !decide ((nx, ny) ∈ s.goombas) &&
      (!decide (tkBelow = .spike ∨ (tkBelow = .air ∧ tkBelow2 = .spike)) ||
        decide (s.clownGoomba = some (nx, ny + 1))) &&
      let decRes := smm2NormalStepDecFn lvl.decChambers s.goombas s.clownGoomba s.py nx ny
      let incRes := smm2NormalStepIncFn lvl.incChambers tk s.onState s.shellTimer
        s.shellChamber decRes.1 nx ny
      decide (s'.px = nx ∧ s'.py = ny ∧ s'.goombas = incRes.2.2.2 ∧
        s'.onState = incRes.1 ∧ s'.shellTimer = incRes.2.1 ∧
        s'.shellChamber = incRes.2.2.1 ∧ s'.clownGoomba = decRes.2))

/-- Initial state of an `Smm2NormalLevel`. -/
@[expose] def smm2NormalInitState (lvl : Smm2NormalLevel) : Smm2NormalState :=
  { px := lvl.start.1
    py := lvl.start.2
    goombas := lvl.initGoombas
    onState := true
    shellTimer := 0
    shellChamber := []
    clownGoomba := none }

/-- Multi-step valid execution trace in `Smm2NormalLevel`. -/
@[expose] def validSmm2NormalTrace (lvl : Smm2NormalLevel)
    (cur : Smm2NormalState) : List Smm2NormalState → Bool
  | [] => true
  | s :: rest => smm2NormalStepBool lvl cur s && validSmm2NormalTrace lvl s rest

/-- Unfolding equation for `smm2NormalTileAt`. -/
theorem smm2NormalTileAt_eq (lvl : Smm2NormalLevel) (p : ℕ × ℕ) :
    smm2NormalTileAt lvl p =
      (lvl.tiles.foldl
        (fun acc t => if acc.isNone && t.x == p.1 && t.y == p.2 then some t.kind else acc)
        none).getD .ground := rfl

/-- Unfolding equation for `smm2NormalTileSolid`. -/
theorem smm2NormalTileSolid_eq (onState : Bool) (k : Smm2NormalTileKind) :
    smm2NormalTileSolid onState k =
      match k with
      | .ground => true
      | .onOffBlock solidWhenOn => if onState then solidWhenOn else !solidWhenOn
      | .pBlock solidWhenActive => !solidWhenActive
      | _ => false := rfl

/-- Unfolding equation for `smm2NormalOneWayOk`. -/
theorem smm2NormalOneWayOk_eq (k : Smm2NormalTileKind) (px py nx ny : ℕ) :
    smm2NormalOneWayOk k px py nx ny =
      match k with
      | .oneWay dir => oneWayAllows dir px py nx ny
      | _ => true := rfl

/-- Unfolding equation for `smm2NormalStepDecFn`. -/
theorem smm2NormalStepDecFn_eq (dcs : List Smm2NormalDecChamber) (gs : List (ℕ × ℕ))
    (cg : Option (ℕ × ℕ)) (py nx ny : ℕ) :
    smm2NormalStepDecFn dcs gs cg py nx ny =
      (if cg == some (nx, ny + 1) then (gs, none)
       else match dcs.find? fun d => d.hx == nx && d.hy == ny && py == ny + 1 with
       | some d =>
         if (d.tx, d.ty) ∈ gs then (gs.erase (d.tx, d.ty), some (d.sx, d.sy)) else (gs, none)
       | none => (gs, cg)) := rfl

/-- Unfolding equation for `smm2NormalStepIncFn`. -/
theorem smm2NormalStepIncFn_eq (ics : List Smm2NormalIncChamber) (tk : Smm2NormalTileKind)
    (onState : Bool) (shellTimer : ℕ) (shellChamber gs1 : List (ℕ × ℕ)) (nx ny : ℕ) :
    smm2NormalStepIncFn ics tk onState shellTimer shellChamber gs1 nx ny =
      (if tk == .onOffSwitch then
         let loaded := ics.filter fun c => smmInScreen nx ny c.cx c.cy
         let newCh := loaded.foldl
           (fun acc c => if (c.cx, c.cy) ∈ acc then acc else (c.cx, c.cy) :: acc) shellChamber
         (!onState, 2, newCh, gs1)
       else if shellTimer == 1 then
         let dropCh := ics.filter fun c =>
           decide ((c.cx, c.cy) ∈ shellChamber) && smmInScreen nx ny c.cx c.cy
         let remCh := shellChamber.filter fun pt =>
           !dropCh.any fun c => c.cx == pt.1 && c.cy == pt.2
         let gs2 := dropCh.foldl (fun acc c => (c.tx, c.ty) :: acc) gs1
         (!onState, 0, remCh, gs2)
       else (onState, shellTimer - 1, shellChamber, gs1)) := rfl

/-- Unfolding equation for `smm2NormalStepBool`. -/
theorem smm2NormalStepBool_eq (lvl : Smm2NormalLevel) (s s' : Smm2NormalState) :
    smm2NormalStepBool lvl s s' =
      (let tkCur := smm2NormalTileAt lvl (s.px, s.py)
       List.any [(s.px + 1, s.py), (s.px, s.py + 1), (s.px - 1, s.py), (s.px, s.py - 1)]
         fun (nx, ny) =>
           smmAdj (s.px, s.py) (nx, ny) &&
           decide (nx < lvl.width ∧ ny < lvl.height) &&
           let tk := smm2NormalTileAt lvl (nx, ny)
           let tkBelow := smm2NormalTileAt lvl (nx, ny + 1)
           let tkBelow2 := smm2NormalTileAt lvl (nx, ny + 2)
           !smm2NormalTileSolid s.onState tk &&
           decide (tk ≠ .spike) &&
           (!decide (tk = .semisolid ∨ tk = .trackPlatform) || decide (ny ≠ s.py + 1)) &&
           smm2NormalOneWayOk tkCur s.px s.py nx ny &&
           smm2NormalOneWayOk tk s.px s.py nx ny &&
           !decide ((nx, ny) ∈ s.goombas) &&
           (!decide (tkBelow = .spike ∨ (tkBelow = .air ∧ tkBelow2 = .spike)) ||
             decide (s.clownGoomba = some (nx, ny + 1))) &&
           let decRes := smm2NormalStepDecFn lvl.decChambers s.goombas s.clownGoomba s.py nx ny
           let incRes := smm2NormalStepIncFn lvl.incChambers tk s.onState s.shellTimer
             s.shellChamber decRes.1 nx ny
           decide (s'.px = nx ∧ s'.py = ny ∧ s'.goombas = incRes.2.2.2 ∧
             s'.onState = incRes.1 ∧ s'.shellTimer = incRes.2.1 ∧
             s'.shellChamber = incRes.2.2.1 ∧ s'.clownGoomba = decRes.2)) := rfl

/-- Unfolding equation for `smm2NormalInitState`. -/
theorem smm2NormalInitState_eq (lvl : Smm2NormalLevel) :
    smm2NormalInitState lvl =
      { px := lvl.start.1
        py := lvl.start.2
        goombas := lvl.initGoombas
        onState := true
        shellTimer := 0
        shellChamber := []
        clownGoomba := none } := rfl

/-- Equation lemma for `validSmm2NormalTrace` on the empty trace. -/
theorem validSmm2NormalTrace_nil (lvl : Smm2NormalLevel) (cur : Smm2NormalState) :
    validSmm2NormalTrace lvl cur [] = true := rfl

/-- Equation lemma for `validSmm2NormalTrace` on a cons trace. -/
theorem validSmm2NormalTrace_cons (lvl : Smm2NormalLevel) (cur s : Smm2NormalState)
    (rest : List Smm2NormalState) :
    validSmm2NormalTrace lvl cur (s :: rest) =
      (smm2NormalStepBool lvl cur s && validSmm2NormalTrace lvl s rest) := rfl

/-- Goal reachability decision problem for Super Mario Maker 2 normal styles (`§4.2`). -/
@[expose] def Smm2NormalReachable (style : SmmNormalStyle) (lvl : Smm2NormalLevel) : Prop :=
  lvl.style = style ∧
    ∃ tr : List Smm2NormalState,
      validSmm2NormalTrace lvl (smm2NormalInitState lvl) tr = true ∧
      let last := tr.getLastD (smm2NormalInitState lvl)
      last.px = lvl.goal.1 ∧ last.py = lvl.goal.2

end Smm2NormalModel

section Smm2NormalPrimcodable

/-- Encoding equivalence for `Smm2NormalTileKind`. -/
@[expose] def smm2NormalTileKindEquiv :
    Smm2NormalTileKind ≃ Fin 9 ⊕ Bool ⊕ Bool ⊕ CardinalDir where
  toFun
    | .air => Sum.inl 0
    | .ground => Sum.inl 1
    | .semisolid => Sum.inl 2
    | .trackPlatform => Sum.inl 3
    | .donutBlock => Sum.inl 4
    | .noteBlock => Sum.inl 5
    | .pSwitchTrigger => Sum.inl 6
    | .onOffSwitch => Sum.inl 7
    | .spike => Sum.inl 8
    | .pBlock b => Sum.inr (Sum.inl b)
    | .onOffBlock b => Sum.inr (Sum.inr (Sum.inl b))
    | .oneWay d => Sum.inr (Sum.inr (Sum.inr d))
  invFun
    | Sum.inl i => match i.1 with
      | 0 => .air
      | 1 => .ground
      | 2 => .semisolid
      | 3 => .trackPlatform
      | 4 => .donutBlock
      | 5 => .noteBlock
      | 6 => .pSwitchTrigger
      | 7 => .onOffSwitch
      | _ => .spike
    | Sum.inr (Sum.inl b) => .pBlock b
    | Sum.inr (Sum.inr (Sum.inl b)) => .onOffBlock b
    | Sum.inr (Sum.inr (Sum.inr d)) => .oneWay d
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | b | b | d
    · fin_cases i <;> rfl
    · rfl
    · rfl
    · rfl

instance instPrimcodableSmm2NormalTileKind : Primcodable Smm2NormalTileKind :=
  Primcodable.ofEquiv _ smm2NormalTileKindEquiv

/-- Encoding equivalence for `Smm2NormalTile`. -/
@[expose] def smm2NormalTileEquiv : Smm2NormalTile ≃ ℕ × ℕ × Smm2NormalTileKind where
  toFun t := (t.x, t.y, t.kind)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableSmm2NormalTile : Primcodable Smm2NormalTile :=
  Primcodable.ofEquiv _ smm2NormalTileEquiv

/-- Encoding equivalence for `Smm2NormalIncChamber`. -/
@[expose] def smm2NormalIncChamberEquiv :
    Smm2NormalIncChamber ≃ (ℕ × ℕ) × (ℕ × ℕ) where
  toFun c := ((c.cx, c.cy), (c.tx, c.ty))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableSmm2NormalIncChamber : Primcodable Smm2NormalIncChamber :=
  Primcodable.ofEquiv _ smm2NormalIncChamberEquiv

/-- Encoding equivalence for `Smm2NormalDecChamber`. -/
@[expose] def smm2NormalDecChamberEquiv :
    Smm2NormalDecChamber ≃ (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) where
  toFun d := ((d.hx, d.hy), (d.tx, d.ty), (d.sx, d.sy))
  invFun p := ⟨p.1.1, p.1.2, p.2.1.1, p.2.1.2, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableSmm2NormalDecChamber : Primcodable Smm2NormalDecChamber :=
  Primcodable.ofEquiv _ smm2NormalDecChamberEquiv

/-- Encoding equivalence for `Smm2NormalLevel`. -/
@[expose] def smm2NormalLevelEquiv :
    Smm2NormalLevel ≃ (SmmNormalStyle × ℕ × ℕ) ×
      (List Smm2NormalTile × List Smm2NormalIncChamber × List Smm2NormalDecChamber) ×
      ((ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ)) where
  toFun l := ((l.style, l.width, l.height),
    (l.tiles, l.incChambers, l.decChambers),
    (l.start, l.goal, l.initGoombas))
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1.1, p.2.1.2.1, p.2.1.2.2,
    p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableSmm2NormalLevel : Primcodable Smm2NormalLevel :=
  Primcodable.ofEquiv _ smm2NormalLevelEquiv

/-- Encoding equivalence for `Smm2NormalState`. -/
@[expose] def smm2NormalStateEquiv :
    Smm2NormalState ≃
      (ℕ × ℕ) × (List (ℕ × ℕ) × Bool × ℕ × List (ℕ × ℕ) × Option (ℕ × ℕ)) where
  toFun s := ((s.px, s.py), (s.goombas, s.onState, s.shellTimer, s.shellChamber, s.clownGoomba))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableSmm2NormalState : Primcodable Smm2NormalState :=
  Primcodable.ofEquiv _ smm2NormalStateEquiv

end Smm2NormalPrimcodable

section Smm2NormalREPred

private theorem primrec_listMem2 {α : Type*} [Primcodable α] :
    PrimrecPred fun p : α × List α => p.1 ∈ p.2 := by
  classical
  have h : Primrec fun p : α × List α => p.2.any fun b => decide (p.1 = b) :=
    Primrec.list_any Primrec.snd
      ((Primrec.eq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).decide).to₂
  exact (Primrec.eq.comp h (Primrec.const true)).of_eq fun p => by simp

private theorem primrec_listFind2 {α : Type*} [Primcodable α] {σ : Type*} [Primcodable σ]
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

private theorem primrec_listErase2 {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec₂ fun (l : List α) (a : α) => l.erase a := by
  have hf : Primrec₂ fun (p : List α × α) (ax : (Bool × List α) × α) =>
      if !ax.1.1 && decide (ax.2 = p.2) then (true, ax.1.2)
      else (ax.1.1, ax.1.2 ++ [ax.2]) := by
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
      · subst hx; simpa [List.erase_cons_head] using ih true pref
      · have hne : (x == a) = false := beq_false_of_ne hx
        simpa [hx, List.erase_cons_tail, hne] using ih false (pref ++ [x])

private theorem filter_eq_flatMap2 {α : Type*} (l : List α) (p : α → Bool) :
    l.filter p = l.flatMap fun x => if p x then [x] else [] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, List.flatMap_cons, ih]
    cases p a <;> rfl

private theorem primrec_boolNot2 : Primrec Bool.not :=
  (Primrec.cond Primrec.id (Primrec.const false) (Primrec.const true)).of_eq fun b => by
    cases b <;> rfl

private theorem primrec_boolAnd2 : Primrec₂ Bool.and :=
  (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).to₂.of_eq fun a b => by
    cases a <;> rfl

private theorem primrec_boolOr2 : Primrec₂ Bool.or :=
  (Primrec.cond Primrec.fst (Primrec.const true) Primrec.snd).to₂.of_eq fun a b => by
    cases a <;> rfl

private theorem primrec_smmInScreen2 :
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

private theorem primrec_lvlStyle2 : Primrec Smm2NormalLevel.style :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.of_equiv (e := smm2NormalLevelEquiv)))

private theorem primrec_lvlWidth2 : Primrec Smm2NormalLevel.width :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp
    (Primrec.of_equiv (e := smm2NormalLevelEquiv))))

private theorem primrec_lvlHeight2 : Primrec Smm2NormalLevel.height :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp
    (Primrec.of_equiv (e := smm2NormalLevelEquiv))))

private theorem primrec_lvlTiles2 : Primrec Smm2NormalLevel.tiles :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm2NormalLevelEquiv))))

private theorem primrec_lvlInc2 : Primrec Smm2NormalLevel.incChambers :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm2NormalLevelEquiv)))))

private theorem primrec_lvlDec2 : Primrec Smm2NormalLevel.decChambers :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm2NormalLevelEquiv)))))

private theorem primrec_lvlStart2 : Primrec Smm2NormalLevel.start :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm2NormalLevelEquiv))))

private theorem primrec_lvlGoal2 : Primrec Smm2NormalLevel.goal :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm2NormalLevelEquiv)))))

private theorem primrec_lvlInitG2 : Primrec Smm2NormalLevel.initGoombas :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm2NormalLevelEquiv)))))

private theorem primrec_spx2 : Primrec Smm2NormalState.px :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.of_equiv (e := smm2NormalStateEquiv)))

private theorem primrec_spy2 : Primrec Smm2NormalState.py :=
  Primrec.snd.comp (Primrec.fst.comp (Primrec.of_equiv (e := smm2NormalStateEquiv)))

private theorem primrec_sgoombas2 : Primrec Smm2NormalState.goombas :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := smm2NormalStateEquiv)))

private theorem primrec_sonState2 : Primrec Smm2NormalState.onState :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm2NormalStateEquiv))))

private theorem primrec_sshellTimer2 : Primrec Smm2NormalState.shellTimer :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm2NormalStateEquiv)))))

private theorem primrec_sshellChamber2 : Primrec Smm2NormalState.shellChamber :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm2NormalStateEquiv))))))

private theorem primrec_sclown2 : Primrec Smm2NormalState.clownGoomba :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm2NormalStateEquiv))))))

private theorem primrec_smm2NormalTileAt :
    Primrec fun p : Smm2NormalLevel × (ℕ × ℕ) => smm2NormalTileAt p.1 p.2 := by
  have hfind := primrec_listFind2 (α := Smm2NormalTile) (σ := ℕ × ℕ)
    (fun pt t => t.x == pt.1 && t.y == pt.2) ?_
  · have hk : Primrec fun p : Smm2NormalLevel × (ℕ × ℕ) =>
        ((p.1.tiles.find? fun t => t.x == p.2.1 && t.y == p.2.2).map (·.kind)).getD .ground :=
      Primrec.option_getD.comp
        (Primrec.option_map (hfind.comp Primrec.snd (primrec_lvlTiles2.comp Primrec.fst))
          ((Primrec.snd.comp (Primrec.snd.comp
            (Primrec.of_equiv (e := smm2NormalTileEquiv)))).comp Primrec.snd).to₂)
        (Primrec.const Smm2NormalTileKind.ground)
    refine hk.of_eq fun ⟨lvl, pt⟩ => ?_
    dsimp [smm2NormalTileAt]
    suffices ∀ acc : Option Smm2NormalTileKind,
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
  · have htx : Primrec fun z : (ℕ × ℕ) × Smm2NormalTile => z.2.x :=
      Primrec.fst.comp ((Primrec.of_equiv (e := smm2NormalTileEquiv)).comp Primrec.snd)
    have hty : Primrec fun z : (ℕ × ℕ) × Smm2NormalTile => z.2.y :=
      Primrec.fst.comp (Primrec.snd.comp
        ((Primrec.of_equiv (e := smm2NormalTileEquiv)).comp Primrec.snd))
    exact (((Primrec.eq.comp htx (Primrec.fst.comp Primrec.fst)).and
      (Primrec.eq.comp hty (Primrec.snd.comp Primrec.fst))).decide).to₂.of_eq fun _ _ => by
        apply Bool.eq_iff_iff.2; simp [Bool.and_eq_true, beq_iff_eq]

private theorem primrec_smm2NormalTileSolid :
    Primrec fun z : Bool × Smm2NormalTileKind => smm2NormalTileSolid z.1 z.2 := by
  let Z := Bool × Smm2NormalTileKind
  have hon : Primrec fun z : Z => z.1 := Primrec.fst
  have hk : Primrec fun z : Z => z.2 := Primrec.snd
  exact (Primrec.ite (Primrec.eq.comp hk (Primrec.const .ground)) (Primrec.const true)
    (Primrec.ite (Primrec.eq.comp hk (Primrec.const (.onOffBlock true))) hon
    (Primrec.ite (Primrec.eq.comp hk (Primrec.const (.onOffBlock false)))
      (primrec_boolNot2.comp hon)
    (Primrec.ite (Primrec.eq.comp hk (Primrec.const (.pBlock false))) (Primrec.const true)
    (Primrec.const false))))).of_eq fun z => by
      rcases z with ⟨onSt, k⟩
      cases k with
      | onOffBlock sw => cases sw <;> cases onSt <;> rfl
      | pBlock sa => cases sa <;> rfl
      | _ => rfl

private theorem primrec_smm2NormalOneWayOk :
    Primrec fun z : Smm2NormalTileKind × (ℕ × ℕ) × (ℕ × ℕ) =>
      smm2NormalOneWayOk z.1 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2 := by
  let Z := Smm2NormalTileKind × (ℕ × ℕ) × (ℕ × ℕ)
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
      | oneWay dir => cases dir <;> simp [smm2NormalOneWayOk, oneWayAllows_eq]
      | _ => simp [smm2NormalOneWayOk]

private theorem primrec_smm2NormalStepDec :
    Primrec fun z :
        (List Smm2NormalDecChamber × List (ℕ × ℕ) × Option (ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
      smm2NormalStepDecFn z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2.1 z.2.2 := by
  let Z := (List Smm2NormalDecChamber × List (ℕ × ℕ) × Option (ℕ × ℕ) × ℕ) × (ℕ × ℕ)
  have hdc : Primrec fun z : Z => z.1.1 := Primrec.fst.comp Primrec.fst
  have hgs : Primrec fun z : Z => z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hbg : Primrec fun z : Z => z.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hpy : Primrec fun z : Z => z.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hnx : Primrec fun z : Z => z.2.1 := Primrec.fst.comp Primrec.snd
  have hny : Primrec fun z : Z => z.2.2 := Primrec.snd.comp Primrec.snd
  have hfind := primrec_listFind2 (α := Smm2NormalDecChamber) (σ := ℕ × ℕ × ℕ)
    (fun a d => d.hx == a.1 && d.hy == a.2.1 && a.2.2 == a.2.1 + 1) ?_
  · have hdecFind : Primrec fun z : Z =>
        z.1.1.find? fun d => d.hx == z.2.1 && d.hy == z.2.2 && z.1.2.2.2 == z.2.2 + 1 :=
      hfind.comp (Primrec.pair hnx (Primrec.pair hny hpy)) hdc
    have hcur : Primrec fun z : Z => (z.1.2.1, z.1.2.2.1) := Primrec.pair hgs hbg
    have hsome : Primrec₂ fun (z : Z) (d : Smm2NormalDecChamber) =>
        if (d.tx, d.ty) ∈ z.1.2.1 then
          (z.1.2.1.erase (d.tx, d.ty), some (d.sx, d.sy))
        else (z.1.2.1, none) := by
      have hdeq : Primrec fun w : Z × Smm2NormalDecChamber =>
          ((w.2.hx, w.2.hy), (w.2.tx, w.2.ty), (w.2.sx, w.2.sy)) :=
        (Primrec.of_equiv (e := smm2NormalDecChamberEquiv)).comp Primrec.snd
      have htxy : Primrec fun w : Z × Smm2NormalDecChamber => (w.2.tx, w.2.ty) :=
        Primrec.fst.comp (Primrec.snd.comp hdeq)
      have hsxy : Primrec fun w : Z × Smm2NormalDecChamber => (w.2.sx, w.2.sy) :=
        Primrec.snd.comp (Primrec.snd.comp hdeq)
      have hgs_z := hgs.comp (Primrec.fst : Primrec fun w : Z × Smm2NormalDecChamber => w.1)
      exact (Primrec.ite (primrec_listMem2.comp (Primrec.pair htxy hgs_z))
        (Primrec.pair (primrec_listErase2.comp hgs_z htxy) (Primrec.option_some.comp hsxy))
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
      (Primrec.pair hgs (Primrec.const (none : Option (ℕ × ℕ)))) hmatch).of_eq fun z => by
        dsimp [smm2NormalStepDecFn]
        by_cases h : z.1.2.2.1 = some (z.2.1, z.2.2 + 1) <;> simp [h]
  · have hd1 : Primrec fun z : (ℕ × ℕ × ℕ) × Smm2NormalDecChamber => (z.2.hx, z.2.hy) :=
      Primrec.fst.comp ((Primrec.of_equiv (e := smm2NormalDecChamberEquiv)).comp Primrec.snd)
    have a1 : Primrec fun z : (ℕ × ℕ × ℕ) × Smm2NormalDecChamber => z.1.1 :=
      Primrec.fst.comp Primrec.fst
    have a21 : Primrec fun z : (ℕ × ℕ × ℕ) × Smm2NormalDecChamber => z.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have a22 : Primrec fun z : (ℕ × ℕ × ℕ) × Smm2NormalDecChamber => z.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    exact (((Primrec.eq.comp (Primrec.fst.comp hd1) a1).and
      (Primrec.eq.comp (Primrec.snd.comp hd1) a21)).and
      (Primrec.eq.comp a22 (Primrec.succ.comp a21))).decide.to₂.of_eq fun _ _ => by
        apply Bool.eq_iff_iff.2; simp [Bool.and_eq_true, beq_iff_eq]

private theorem primrec_smm2NormalStepInc :
    Primrec fun z :
        (List Smm2NormalIncChamber × Smm2NormalTileKind × Bool × ℕ) ×
        (List (ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × ℕ)) =>
      smm2NormalStepIncFn z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  let Z := (List Smm2NormalIncChamber × Smm2NormalTileKind × Bool × ℕ) ×
    (List (ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × ℕ))
  have hic : Primrec fun z : Z => z.1.1 := Primrec.fst.comp Primrec.fst
  have htk : Primrec fun z : Z => z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hon : Primrec fun z : Z => z.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hpt : Primrec fun z : Z => z.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hch : Primrec fun z : Z => z.2.1 := Primrec.fst.comp Primrec.snd
  have hgs1 : Primrec fun z : Z => z.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hn : Primrec fun z : Z => z.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hloaded : Primrec fun z : Z =>
      z.1.1.filter fun c => smmInScreen z.2.2.2.1 z.2.2.2.2 c.cx c.cy := by
    have hpred : Primrec₂ fun (z : Z) (c : Smm2NormalIncChamber) =>
        if smmInScreen z.2.2.2.1 z.2.2.2.2 c.cx c.cy then [c]
        else ([] : List Smm2NormalIncChamber) :=
      (Primrec.ite
        (Primrec.eq.comp (primrec_smmInScreen2.comp (Primrec.pair (hn.comp Primrec.fst)
          (Primrec.fst.comp ((Primrec.of_equiv (e := smm2NormalIncChamberEquiv)).comp
            Primrec.snd))))
          (Primrec.const true))
        (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List Smm2NormalIncChamber)))
        (Primrec.const ([] : List Smm2NormalIncChamber))).to₂
    exact (Primrec.list_flatMap hic hpred).of_eq fun z => (filter_eq_flatMap2 _ _).symm
  have hnewCh : Primrec fun z : Z =>
      (z.1.1.filter fun c => smmInScreen z.2.2.2.1 z.2.2.2.2 c.cx c.cy).foldl
        (fun acc c => if (c.cx, c.cy) ∈ acc then acc else (c.cx, c.cy) :: acc) z.2.1 := by
    have hstep : Primrec₂ fun (z : Z) (ac : List (ℕ × ℕ) × Smm2NormalIncChamber) =>
        if (ac.2.cx, ac.2.cy) ∈ ac.1 then ac.1 else (ac.2.cx, ac.2.cy) :: ac.1 := by
      have hc : Primrec fun w : Z × List (ℕ × ℕ) × Smm2NormalIncChamber =>
          (w.2.2.cx, w.2.2.cy) :=
        Primrec.fst.comp ((Primrec.of_equiv (e := smm2NormalIncChamberEquiv)).comp
          (Primrec.snd.comp Primrec.snd))
      have hacc : Primrec fun w : Z × List (ℕ × ℕ) × Smm2NormalIncChamber => w.2.1 :=
        Primrec.fst.comp Primrec.snd
      exact (Primrec.ite (primrec_listMem2.comp (Primrec.pair hc hacc))
        hacc (Primrec.list_cons.comp hc hacc)).to₂
    exact Primrec.list_foldl hloaded hch hstep
  have hdropCh : Primrec fun z : Z =>
      z.1.1.filter fun c =>
        decide ((c.cx, c.cy) ∈ z.2.1) && smmInScreen z.2.2.2.1 z.2.2.2.2 c.cx c.cy := by
    have hcxcy : Primrec fun w : Z × Smm2NormalIncChamber => (w.2.cx, w.2.cy) :=
      Primrec.fst.comp ((Primrec.of_equiv (e := smm2NormalIncChamberEquiv)).comp Primrec.snd)
    have hpred : Primrec₂ fun (z : Z) (c : Smm2NormalIncChamber) =>
        if decide ((c.cx, c.cy) ∈ z.2.1) && smmInScreen z.2.2.2.1 z.2.2.2.2 c.cx c.cy then [c]
        else ([] : List Smm2NormalIncChamber) :=
      (Primrec.ite
        ((primrec_listMem2.comp (Primrec.pair hcxcy (hch.comp Primrec.fst))).and
          (Primrec.eq.comp (primrec_smmInScreen2.comp (Primrec.pair (hn.comp Primrec.fst) hcxcy))
            (Primrec.const true)))
        (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List Smm2NormalIncChamber)))
        (Primrec.const ([] : List Smm2NormalIncChamber))).to₂.of_eq fun _ _ => by
          simp [Bool.and_eq_true]
    exact (Primrec.list_flatMap hic hpred).of_eq fun z => (filter_eq_flatMap2 _ _).symm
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
          (Primrec.fst.comp ((Primrec.of_equiv (e := smm2NormalIncChamberEquiv)).comp
            Primrec.snd))
          (Primrec.snd.comp Primrec.fst)).decide).to₂).of_eq fun _ => rfl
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
    exact (Primrec.list_flatMap hch hpred).of_eq fun z => (filter_eq_flatMap2 _ _).symm
  have hgs2 : Primrec fun z : Z =>
      (z.1.1.filter fun c =>
        decide ((c.cx, c.cy) ∈ z.2.1) && smmInScreen z.2.2.2.1 z.2.2.2.2 c.cx c.cy).foldl
        (fun acc c => (c.tx, c.ty) :: acc) z.2.2.1 := by
    have hstep : Primrec₂ fun (z : Z) (ac : List (ℕ × ℕ) × Smm2NormalIncChamber) =>
        (ac.2.tx, ac.2.ty) :: ac.1 := by
      have htxty : Primrec fun w : Z × List (ℕ × ℕ) × Smm2NormalIncChamber =>
          (w.2.2.tx, w.2.2.ty) :=
        Primrec.snd.comp ((Primrec.of_equiv (e := smm2NormalIncChamberEquiv)).comp
          (Primrec.snd.comp Primrec.snd))
      exact (Primrec.list_cons.comp htxty (Primrec.fst.comp Primrec.snd)).to₂
    exact Primrec.list_foldl hdropCh hgs1 hstep
  let bT := Primrec.pair (primrec_boolNot2.comp hon)
    (Primrec.pair (Primrec.const 2) (Primrec.pair hnewCh hgs1))
  let b1 := Primrec.pair (primrec_boolNot2.comp hon)
    (Primrec.pair (Primrec.const 0) (Primrec.pair hremCh hgs2))
  let bE := Primrec.pair hon (Primrec.pair (Primrec.pred.comp hpt) (Primrec.pair hch hgs1))
  exact (Primrec.ite (Primrec.eq.comp htk (Primrec.const Smm2NormalTileKind.onOffSwitch)) bT
    (Primrec.ite (Primrec.eq.comp hpt (Primrec.const 1)) b1 bE)).of_eq fun z => by
      dsimp [smm2NormalStepIncFn]
      by_cases ht : z.1.2.1 = .onOffSwitch
      · simp [ht]
      · by_cases hp : z.1.2.2.2 = 1 <;> simp [ht, hp]

private theorem primrec_smm2NormalStepCandA :
    Primrec fun z : (Smm2NormalLevel × Smm2NormalState × Smm2NormalState) × (ℕ × ℕ) =>
      let q := z.1
      let n := z.2
      let tk := smm2NormalTileAt q.1 n
      let tkCur := smm2NormalTileAt q.1 (q.2.1.px, q.2.1.py)
      smmAdj (q.2.1.px, q.2.1.py) n &&
      decide (n.1 < q.1.width ∧ n.2 < q.1.height) &&
      !smm2NormalTileSolid q.2.1.onState tk &&
      decide (tk ≠ .spike) &&
      (!decide (tk = .semisolid ∨ tk = .trackPlatform) || decide (n.2 ≠ q.2.1.py + 1)) &&
      smm2NormalOneWayOk tkCur q.2.1.px q.2.1.py n.1 n.2 &&
      smm2NormalOneWayOk tk q.2.1.px q.2.1.py n.1 n.2 &&
      !decide (n ∈ q.2.1.goombas) := by
  let P := Smm2NormalLevel × Smm2NormalState × Smm2NormalState
  let Z := P × (ℕ × ℕ)
  have hl : Primrec fun z : Z => z.1.1 := Primrec.fst.comp Primrec.fst
  have hs0 : Primrec fun z : Z => z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hn : Primrec fun z : Z => z.2 := Primrec.snd
  have hnx : Primrec fun z : Z => z.2.1 := Primrec.fst.comp hn
  have hny : Primrec fun z : Z => z.2.2 := Primrec.snd.comp hn
  have hx := primrec_spx2.comp hs0; have hy := primrec_spy2.comp hs0
  have hxy := Primrec.pair hx hy
  have htk := primrec_smm2NormalTileAt.comp (Primrec.pair hl hn)
  have htkCur := primrec_smm2NormalTileAt.comp (Primrec.pair hl hxy)
  have hbAdj : Primrec fun z : Z => smmAdj (z.1.2.1.px, z.1.2.1.py) z.2 :=
    (((Primrec.eq.comp (Primrec.succ.comp hx) hnx).and (Primrec.eq.comp hy hny)).or
    (((Primrec.eq.comp (Primrec.succ.comp hnx) hx).and (Primrec.eq.comp hy hny)).or
    (((Primrec.eq.comp hx hnx).and (Primrec.eq.comp (Primrec.succ.comp hy) hny)).or
    ((Primrec.eq.comp hx hnx).and (Primrec.eq.comp (Primrec.succ.comp hny) hy))))).decide
  have hbBd : Primrec fun z : Z => decide (z.2.1 < z.1.1.width ∧ z.2.2 < z.1.1.height) :=
    ((Primrec.nat_lt.comp hnx (primrec_lvlWidth2.comp hl)).and
      (Primrec.nat_lt.comp hny (primrec_lvlHeight2.comp hl))).decide
  have hbNotSolid : Primrec fun z : Z =>
      !smm2NormalTileSolid z.1.2.1.onState (smm2NormalTileAt z.1.1 z.2) :=
    primrec_boolNot2.comp (primrec_smm2NormalTileSolid.comp
      (Primrec.pair (primrec_sonState2.comp hs0) htk))
  have hbNotSpike : Primrec fun z : Z => decide (smm2NormalTileAt z.1.1 z.2 ≠ .spike) :=
    (Primrec.eq.comp htk (Primrec.const Smm2NormalTileKind.spike)).not.decide
  have hbSemi : Primrec fun z : Z =>
      !decide (smm2NormalTileAt z.1.1 z.2 = .semisolid ∨
          smm2NormalTileAt z.1.1 z.2 = .trackPlatform) ||
        decide (z.2.2 ≠ z.1.2.1.py + 1) :=
    (((Primrec.eq.comp htk (Primrec.const Smm2NormalTileKind.semisolid)).or
      (Primrec.eq.comp htk (Primrec.const Smm2NormalTileKind.trackPlatform))).not.or
      (Primrec.eq.comp hny (Primrec.succ.comp hy)).not).decide.of_eq fun z => by
        apply Bool.eq_iff_iff.2; simp [Bool.or_eq_true, not_or]
  have hbOwCur : Primrec fun z : Z =>
      smm2NormalOneWayOk (smm2NormalTileAt z.1.1 (z.1.2.1.px, z.1.2.1.py))
        z.1.2.1.px z.1.2.1.py z.2.1 z.2.2 :=
    primrec_smm2NormalOneWayOk.comp (Primrec.pair htkCur (Primrec.pair hxy hn))
  have hbOwN : Primrec fun z : Z =>
      smm2NormalOneWayOk (smm2NormalTileAt z.1.1 z.2) z.1.2.1.px z.1.2.1.py z.2.1 z.2.2 :=
    primrec_smm2NormalOneWayOk.comp (Primrec.pair htk (Primrec.pair hxy hn))
  have hbNoG : Primrec fun z : Z => !decide (z.2 ∈ z.1.2.1.goombas) :=
    (primrec_listMem2.comp (Primrec.pair hn (primrec_sgoombas2.comp hs0))).not.decide.of_eq
      fun z => by apply Bool.eq_iff_iff.2; simp
  have b1 := primrec_boolAnd2.comp hbOwN hbNoG
  have b2 := primrec_boolAnd2.comp hbOwCur b1
  have b3 := primrec_boolAnd2.comp hbSemi b2
  have b4 := primrec_boolAnd2.comp hbNotSpike b3
  have b5 := primrec_boolAnd2.comp hbNotSolid b4
  have b6 := primrec_boolAnd2.comp hbBd b5
  exact (primrec_boolAnd2.comp hbAdj b6).of_eq fun z => by simp [Bool.and_assoc]

private theorem primrec_smm2NormalStepCandB :
    Primrec fun z : (Smm2NormalLevel × Smm2NormalState × Smm2NormalState) × (ℕ × ℕ) =>
      let q := z.1
      let n := z.2
      let tk := smm2NormalTileAt q.1 n
      let tkB := smm2NormalTileAt q.1 (n.1, n.2 + 1)
      let tkB2 := smm2NormalTileAt q.1 (n.1, n.2 + 2)
      (!decide (tkB = .spike ∨ (tkB = .air ∧ tkB2 = .spike)) ||
        decide (q.2.1.clownGoomba = some (n.1, n.2 + 1))) &&
      let decRes := smm2NormalStepDecFn q.1.decChambers q.2.1.goombas q.2.1.clownGoomba
        q.2.1.py n.1 n.2
      let incRes := smm2NormalStepIncFn q.1.incChambers tk q.2.1.onState q.2.1.shellTimer
        q.2.1.shellChamber decRes.1 n.1 n.2
      decide (q.2.2.px = n.1 ∧ q.2.2.py = n.2 ∧ q.2.2.goombas = incRes.2.2.2 ∧
        q.2.2.onState = incRes.1 ∧ q.2.2.shellTimer = incRes.2.1 ∧
        q.2.2.shellChamber = incRes.2.2.1 ∧ q.2.2.clownGoomba = decRes.2) := by
  let P := Smm2NormalLevel × Smm2NormalState × Smm2NormalState
  let Z := P × (ℕ × ℕ)
  have hl : Primrec fun z : Z => z.1.1 := Primrec.fst.comp Primrec.fst
  have hs0 : Primrec fun z : Z => z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hs1 : Primrec fun z : Z => z.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hn : Primrec fun z : Z => z.2 := Primrec.snd
  have hnx : Primrec fun z : Z => z.2.1 := Primrec.fst.comp hn
  have hny : Primrec fun z : Z => z.2.2 := Primrec.snd.comp hn
  have hy := primrec_spy2.comp hs0
  have hnb1 := Primrec.pair hnx (Primrec.succ.comp hny)
  have htk := primrec_smm2NormalTileAt.comp (Primrec.pair hl hn)
  have htkB := primrec_smm2NormalTileAt.comp (Primrec.pair hl hnb1)
  have htkB2 := primrec_smm2NormalTileAt.comp (Primrec.pair hl
    (Primrec.pair hnx (Primrec.nat_add.comp hny (Primrec.const 2))))
  have hbSpks : Primrec fun z : Z =>
      !decide (smm2NormalTileAt z.1.1 (z.2.1, z.2.2 + 1) = .spike ∨
          (smm2NormalTileAt z.1.1 (z.2.1, z.2.2 + 1) = .air ∧
            smm2NormalTileAt z.1.1 (z.2.1, z.2.2 + 2) = .spike)) ||
        decide (z.1.2.1.clownGoomba = some (z.2.1, z.2.2 + 1)) :=
    (((Primrec.eq.comp htkB (Primrec.const Smm2NormalTileKind.spike)).or
      ((Primrec.eq.comp htkB (Primrec.const Smm2NormalTileKind.air)).and
        (Primrec.eq.comp htkB2 (Primrec.const Smm2NormalTileKind.spike)))).not.or
      (Primrec.eq.comp (primrec_sclown2.comp hs0) (Primrec.option_some.comp hnb1))).decide.of_eq
      fun z => by apply Bool.eq_iff_iff.2; simp [Bool.or_eq_true, not_or]
  have hdec := primrec_smm2NormalStepDec.comp
    (Primrec.pair
      (Primrec.pair (primrec_lvlDec2.comp hl)
        (Primrec.pair (primrec_sgoombas2.comp hs0)
          (Primrec.pair (primrec_sclown2.comp hs0) hy)))
      hn)
  have hinc := primrec_smm2NormalStepInc.comp
    (Primrec.pair
      (Primrec.pair (primrec_lvlInc2.comp hl)
        (Primrec.pair htk (Primrec.pair (primrec_sonState2.comp hs0)
          (primrec_sshellTimer2.comp hs0))))
      (Primrec.pair (primrec_sshellChamber2.comp hs0)
        (Primrec.pair (Primrec.fst.comp hdec) hn)))
  have hbEq : Primrec fun z : Z =>
      let tk := smm2NormalTileAt z.1.1 z.2
      let decRes := smm2NormalStepDecFn z.1.1.decChambers z.1.2.1.goombas z.1.2.1.clownGoomba
        z.1.2.1.py z.2.1 z.2.2
      let incRes := smm2NormalStepIncFn z.1.1.incChambers tk z.1.2.1.onState z.1.2.1.shellTimer
        z.1.2.1.shellChamber decRes.1 z.2.1 z.2.2
      decide (z.1.2.2.px = z.2.1 ∧ z.1.2.2.py = z.2.2 ∧
        z.1.2.2.goombas = incRes.2.2.2 ∧ z.1.2.2.onState = incRes.1 ∧
        z.1.2.2.shellTimer = incRes.2.1 ∧ z.1.2.2.shellChamber = incRes.2.2.1 ∧
        z.1.2.2.clownGoomba = decRes.2) :=
    ((Primrec.eq.comp (primrec_spx2.comp hs1) hnx).and
    ((Primrec.eq.comp (primrec_spy2.comp hs1) hny).and
    ((Primrec.eq.comp (primrec_sgoombas2.comp hs1)
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hinc)))).and
    ((Primrec.eq.comp (primrec_sonState2.comp hs1) (Primrec.fst.comp hinc)).and
    ((Primrec.eq.comp (primrec_sshellTimer2.comp hs1)
      (Primrec.fst.comp (Primrec.snd.comp hinc))).and
    ((Primrec.eq.comp (primrec_sshellChamber2.comp hs1)
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hinc)))).and
    (Primrec.eq.comp (primrec_sclown2.comp hs1) (Primrec.snd.comp hdec)))))))).decide
  exact primrec_boolAnd2.comp hbSpks hbEq

private theorem primrec_smm2NormalStepCand :
    Primrec₂ fun (q : Smm2NormalLevel × Smm2NormalState × Smm2NormalState) (n : ℕ × ℕ) =>
      smmAdj (q.2.1.px, q.2.1.py) n &&
      decide (n.1 < q.1.width ∧ n.2 < q.1.height) &&
      let tk := smm2NormalTileAt q.1 n
      let tkCur := smm2NormalTileAt q.1 (q.2.1.px, q.2.1.py)
      let tkB := smm2NormalTileAt q.1 (n.1, n.2 + 1)
      let tkB2 := smm2NormalTileAt q.1 (n.1, n.2 + 2)
      !smm2NormalTileSolid q.2.1.onState tk &&
      decide (tk ≠ .spike) &&
      (!decide (tk = .semisolid ∨ tk = .trackPlatform) || decide (n.2 ≠ q.2.1.py + 1)) &&
      smm2NormalOneWayOk tkCur q.2.1.px q.2.1.py n.1 n.2 &&
      smm2NormalOneWayOk tk q.2.1.px q.2.1.py n.1 n.2 &&
      !decide (n ∈ q.2.1.goombas) &&
      (!decide (tkB = .spike ∨ (tkB = .air ∧ tkB2 = .spike)) ||
        decide (q.2.1.clownGoomba = some (n.1, n.2 + 1))) &&
      let decRes := smm2NormalStepDecFn q.1.decChambers q.2.1.goombas q.2.1.clownGoomba
        q.2.1.py n.1 n.2
      let incRes := smm2NormalStepIncFn q.1.incChambers tk q.2.1.onState q.2.1.shellTimer
        q.2.1.shellChamber decRes.1 n.1 n.2
      decide (q.2.2.px = n.1 ∧ q.2.2.py = n.2 ∧ q.2.2.goombas = incRes.2.2.2 ∧
        q.2.2.onState = incRes.1 ∧ q.2.2.shellTimer = incRes.2.1 ∧
        q.2.2.shellChamber = incRes.2.2.1 ∧ q.2.2.clownGoomba = decRes.2) :=
  (primrec_boolAnd2.comp primrec_smm2NormalStepCandA primrec_smm2NormalStepCandB).to₂.of_eq
    fun _ _ => by simp only [Bool.and_assoc]

private theorem primrec_smm2NormalStepBool :
    Primrec fun q : Smm2NormalLevel × Smm2NormalState × Smm2NormalState =>
      smm2NormalStepBool q.1 q.2.1 q.2.2 := by
  let P := Smm2NormalLevel × Smm2NormalState × Smm2NormalState
  have hs : Primrec fun q : P => q.2.1 := Primrec.fst.comp Primrec.snd
  have hnbs : Primrec fun q : P =>
      [(q.2.1.px + 1, q.2.1.py), (q.2.1.px, q.2.1.py + 1),
       (q.2.1.px - 1, q.2.1.py), (q.2.1.px, q.2.1.py - 1)] := by
    have hx := primrec_spx2.comp hs; have hy := primrec_spy2.comp hs
    exact Primrec.list_cons.comp (Primrec.pair (Primrec.succ.comp hx) hy)
      (Primrec.list_cons.comp (Primrec.pair hx (Primrec.succ.comp hy))
      (Primrec.list_cons.comp (Primrec.pair (Primrec.pred.comp hx) hy)
      (Primrec.list_cons.comp (Primrec.pair hx (Primrec.pred.comp hy)) (Primrec.const []))))
  exact (Primrec.list_any hnbs primrec_smm2NormalStepCand).of_eq fun q => rfl

/-- Reachability in a Super Mario Maker 2 normal-style level (`style`) is recursively
enumerable (`REPred`). -/
theorem smm2NormalReachable_rePred (style : SmmNormalStyle) :
    REPred (Smm2NormalReachable style) := by
  have hinit : Primrec smm2NormalInitState :=
    ((Primrec.of_equiv_symm (e := smm2NormalStateEquiv)).comp
      (Primrec.pair primrec_lvlStart2 (Primrec.pair primrec_lvlInitG2
        (Primrec.pair (Primrec.const true) (Primrec.pair (Primrec.const 0)
          (Primrec.pair (Primrec.const []) (Primrec.const none))))))).of_eq fun _ => rfl
  have hvalid : Primrec fun q : Smm2NormalLevel × List Smm2NormalState =>
      validSmm2NormalTrace q.1 (smm2NormalInitState q.1) q.2 := by
    have hstep : Primrec₂ fun (q : Smm2NormalLevel × List Smm2NormalState)
        (ac : (Bool × Smm2NormalState) × Smm2NormalState) =>
        (ac.1.1 && smm2NormalStepBool q.1 ac.1.2 ac.2, ac.2) := by
      have hacc : Primrec fun z : (Smm2NormalLevel × List Smm2NormalState) ×
          ((Bool × Smm2NormalState) × Smm2NormalState) => z.2 := Primrec.snd
      have hst := primrec_smm2NormalStepBool.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp hacc)) (Primrec.snd.comp hacc)))
      have hb := ((Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp hacc))
        (Primrec.const true)).and (Primrec.eq.comp hst (Primrec.const true))).decide
      exact (Primrec.pair hb (Primrec.snd.comp hacc)).to₂.of_eq fun _ _ => by simp
    have hfold := Primrec.fst.comp (Primrec.list_foldl Primrec.snd
      (Primrec.pair (Primrec.const true) (hinit.comp Primrec.fst)) hstep)
    refine hfold.of_eq fun q => ?_
    suffices ∀ cur tr,
        (tr.foldl (fun (acc : Bool × Smm2NormalState) s =>
          (acc.1 && smm2NormalStepBool q.1 acc.2 s, s)) (true, cur)).1 =
        validSmm2NormalTrace q.1 cur tr from this (smm2NormalInitState q.1) q.2
    intro cur tr
    induction tr generalizing cur with
    | nil => rfl
    | cons a l ih =>
      simp only [List.foldl_cons, Bool.true_and, validSmm2NormalTrace]
      cases h : smm2NormalStepBool q.1 cur a
      · have hfl : ∀ cur' (l' : List Smm2NormalState),
            (l'.foldl (fun (acc : Bool × Smm2NormalState) s =>
              (acc.1 && smm2NormalStepBool q.1 acc.2 s, s)) (false, cur')).1 = false := by
          intro cur' l'
          induction l' generalizing cur' with
          | nil => rfl
          | cons _ _ ih' => simpa [List.foldl_cons, Bool.false_and] using ih' _
        simpa using hfl a l
      · exact ih a
  have hlast : Primrec fun q : Smm2NormalLevel × List Smm2NormalState =>
      q.2.getLastD (smm2NormalInitState q.1) := by
    have hfl := Primrec.list_foldl Primrec.snd (hinit.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd).to₂
    refine hfl.of_eq fun q => ?_
    have hfold : ∀ (d : Smm2NormalState) (l : List Smm2NormalState),
        l.foldl (fun _ s => s) d = l.getLastD d := by
      intro d l
      induction l generalizing d with
      | nil => simp [List.getLastD]
      | cons a l ih => simp only [List.foldl_cons, ih]; cases l <;> simp [List.getLastD]
    exact hfold (smm2NormalInitState q.1) q.2
  have hcheck : Primrec fun q : Smm2NormalLevel × List Smm2NormalState =>
      decide (q.1.style = style ∧
        validSmm2NormalTrace q.1 (smm2NormalInitState q.1) q.2 = true ∧
        (q.2.getLastD (smm2NormalInitState q.1)).px = q.1.goal.1 ∧
        (q.2.getLastD (smm2NormalInitState q.1)).py = q.1.goal.2) :=
    ((Primrec.eq.comp (primrec_lvlStyle2.comp Primrec.fst) (Primrec.const style)).and
      ((Primrec.eq.comp hvalid (Primrec.const true)).and
      ((Primrec.eq.comp (primrec_spx2.comp hlast)
          (Primrec.fst.comp (primrec_lvlGoal2.comp Primrec.fst))).and
      (Primrec.eq.comp (primrec_spy2.comp hlast)
          (Primrec.snd.comp (primrec_lvlGoal2.comp Primrec.fst)))))).decide
  refine (ComputablePred.rePred_exists
    (p := fun lvl tr =>
      (decide (lvl.style = style ∧
        validSmm2NormalTrace lvl (smm2NormalInitState lvl) tr = true ∧
        (tr.getLastD (smm2NormalInitState lvl)).px = lvl.goal.1 ∧
        (tr.getLastD (smm2NormalInitState lvl)).py = lvl.goal.2)) = true)
    ?_).of_eq fun lvl => ?_
  · exact ComputablePred.computable_iff.2 ⟨_, hcheck.to_comp, rfl⟩
  · simp [Smm2NormalReachable]

end Smm2NormalREPred

end Papers.arxiv_2405_10546
