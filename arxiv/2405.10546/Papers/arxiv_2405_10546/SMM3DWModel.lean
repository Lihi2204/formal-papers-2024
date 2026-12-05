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
# Super Mario Maker 2 (3D World Style) Decision Model (Section 4.3, Theorem 4.3)

Formalizes the *Super Mario 3D World* style of *Super Mario Maker 2* (`§4.3`), featuring cloud
blocks (global ground holding Koopa counters), donut blocks, P-switches and P-blocks, on/off
switches and blocks, red spike blocks, Spike enemies, conveyors, and clear pipes, and proves
`Smm3dwReachable` is recursively enumerable (`smm3dwReachable_rePred`).
-/

public section

namespace Papers.arxiv_2405_10546

section Smm3dwModel

/-- Tile kinds in a Super Mario Maker 2 (3D World style) course (`§4.3`). -/
inductive Smm3dwTileKind where
  | air
  | ground
  | cloudBlock
  | donutBlock
  | conveyor
  | pSwitchTrigger
  | pBlock (solidWhenActive : Bool)
  | onOffSwitch
  | onOffBlock (solidWhenOn : Bool)
  | redSpikeBlock (solidWhenOn : Bool)
  | spikeEnemy
  | clearPipe (dir : CardinalDir)
  deriving DecidableEq, Repr

/-- Placed non-default tile in an `Smm3dwLevel`. -/
structure Smm3dwTile where
  /-- Tile x-coordinate. -/
  x : ℕ
  /-- Tile y-coordinate. -/
  y : ℕ
  /-- Tile kind at `(x, y)`. -/
  kind : Smm3dwTileKind
  deriving DecidableEq, Repr

/-- Blue-pipe Koopa + snowball/conveyor-timed on/off increment chamber (`§4.3`). -/
structure Smm3dwIncChamber where
  /-- Koopa chamber x-coordinate. -/
  cx : ℕ
  /-- Koopa chamber y-coordinate. -/
  cy : ℕ
  /-- Global-ground cloud block x-coordinate receiving the Koopa. -/
  tx : ℕ
  /-- Global-ground cloud block y-coordinate receiving the Koopa. -/
  ty : ℕ
  deriving DecidableEq, Repr

/-- P-switch / Spike + clear-pipe snowball decrement chamber (`§4.3`). -/
structure Smm3dwDecChamber where
  /-- P-switch trigger x-coordinate. -/
  hx : ℕ
  /-- P-switch trigger y-coordinate. -/
  hy : ℕ
  /-- Global-ground cloud block x-coordinate holding counter Koopas. -/
  tx : ℕ
  /-- Global-ground cloud block y-coordinate holding counter Koopas. -/
  ty : ℕ
  /-- Clear-pipe exit spike coordinate `(sx, sy)` receiving the decremented snowball. -/
  sx : ℕ
  /-- Clear-pipe exit spike y-coordinate receiving the decremented snowball. -/
  sy : ℕ
  deriving DecidableEq, Repr

/-- Finite 2D Super Mario Maker 2 (3D World style) course description. -/
structure Smm3dwLevel where
  /-- Course width in tiles. -/
  width : ℕ
  /-- Course height in tiles. -/
  height : ℕ
  /-- Explicit non-ground tiles in the course. -/
  tiles : List Smm3dwTile
  /-- Increment chambers in the course. -/
  incChambers : List Smm3dwIncChamber
  /-- Decrement chambers in the course. -/
  decChambers : List Smm3dwDecChamber
  /-- Player starting coordinate. -/
  start : ℕ × ℕ
  /-- Goal coordinate. -/
  goal : ℕ × ℕ
  /-- Initial Koopa multiset of coordinates. -/
  initKoopas : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Dynamic configuration of an `Smm3dwLevel`. -/
structure Smm3dwState where
  /-- Player x-coordinate. -/
  px : ℕ
  /-- Player y-coordinate. -/
  py : ℕ
  /-- Multiset of Koopa coordinates on global-ground cloud blocks. -/
  koopas : List (ℕ × ℕ)
  /-- Global on/off switch state (`true` = On/Red, `false` = Off/Blue). -/
  onState : Bool
  /-- Remaining conveyor-timed snowball countdown steps. -/
  snowballTimer : ℕ
  /-- Koopa inside the blue-pipe increment chamber, if any. -/
  pipeChamber : List (ℕ × ℕ)
  /-- Decremented snowball at a clear-pipe exit, if any. -/
  clearSnowball : Option (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Lookup tile at `(x, y)` in `lvl.tiles`, defaulting to solid `.ground` outside carved rooms. -/
@[expose] def smm3dwTileAt (lvl : Smm3dwLevel) (p : ℕ × ℕ) : Smm3dwTileKind :=
  (lvl.tiles.foldl
    (fun acc t => if acc.isNone && t.x == p.1 && t.y == p.2 then some t.kind else acc)
    none).getD .ground

/-- Whether tile `k` acts solid under global `onState`. -/
@[expose] def smm3dwTileSolid (onState : Bool) (k : Smm3dwTileKind) : Bool :=
  match k with
  | .ground => true
  | .onOffBlock solidWhenOn => if onState then solidWhenOn else !solidWhenOn
  | .redSpikeBlock solidWhenOn => if onState then solidWhenOn else !solidWhenOn
  | .pBlock solidWhenActive => !solidWhenActive
  | _ => false

/-- Check directional constraint for clear pipe / donut drop tile `k` from `(px, py)` to
`(nx, ny)`. -/
@[expose] def smm3dwPipeOk (k : Smm3dwTileKind) (px py nx ny : ℕ) : Bool :=
  match k with
  | .clearPipe dir => oneWayAllows dir px py nx ny
  | _ => true

/-- Decrement Spike + clear-pipe snowball helper for `smm3dwStepBool` (`§4.3`). -/
@[expose] def smm3dwStepDecFn (dcs : List Smm3dwDecChamber) (ks : List (ℕ × ℕ))
    (cs : Option (ℕ × ℕ)) (py nx ny : ℕ) : List (ℕ × ℕ) × Option (ℕ × ℕ) :=
  if cs == some (nx, ny + 1) then (ks, none)
  else match dcs.find? fun d => d.hx == nx && d.hy == ny && py == ny + 1 with
  | some d =>
    if (d.tx, d.ty) ∈ ks then (ks.erase (d.tx, d.ty), some (d.sx, d.sy)) else (ks, none)
  | none => (ks, cs)

/-- Increment on/off-switch + conveyor-timed snowball/blue-pipe helper (`§4.3`). -/
@[expose] def smm3dwStepIncFn (ics : List Smm3dwIncChamber) (tk : Smm3dwTileKind)
    (onState : Bool) (snowballTimer : ℕ) (pipeChamber ks1 : List (ℕ × ℕ)) (nx ny : ℕ) :
    Bool × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) :=
  if tk == .onOffSwitch then
    let loaded := ics.filter fun c => smmInScreen nx ny c.cx c.cy
    let newCh := loaded.foldl
      (fun acc c => if (c.cx, c.cy) ∈ acc then acc else (c.cx, c.cy) :: acc) pipeChamber
    (!onState, 2, newCh, ks1)
  else if snowballTimer == 1 then
    let dropCh := ics.filter fun c =>
      decide ((c.cx, c.cy) ∈ pipeChamber) && smmInScreen nx ny c.cx c.cy
    let remCh := pipeChamber.filter fun pt =>
      !dropCh.any fun c => c.cx == pt.1 && c.cy == pt.2
    let ks2 := dropCh.foldl (fun acc c => (c.tx, c.ty) :: acc) ks1
    (!onState, 0, remCh, ks2)
  else (onState, snowballTimer - 1, pipeChamber, ks1)

/-- Single-step Boolean transition checker for Super Mario Maker 2 (3D World style) (`§4.3`). -/
@[expose] def smm3dwStepBool (lvl : Smm3dwLevel) (s s' : Smm3dwState) : Bool :=
  let tkCur := smm3dwTileAt lvl (s.px, s.py)
  (List.any [(s.px + 1, s.py), (s.px, s.py + 1), (s.px - 1, s.py), (s.px, s.py - 1)]
    fun (nx, ny) =>
      smmAdj (s.px, s.py) (nx, ny) &&
      decide (nx < lvl.width ∧ ny < lvl.height) &&
      let tk := smm3dwTileAt lvl (nx, ny)
      let tkBelow := smm3dwTileAt lvl (nx, ny + 1)
      let tkBelow2 := smm3dwTileAt lvl (nx, ny + 2)
      !smm3dwTileSolid s.onState tk &&
      decide (tk ≠ .spikeEnemy) &&
      (!decide (tk = .cloudBlock) || decide (ny ≠ s.py + 1)) &&
      smm3dwPipeOk tkCur s.px s.py nx ny &&
      smm3dwPipeOk tk s.px s.py nx ny &&
      !decide ((nx, ny) ∈ s.koopas) &&
      (!decide (tkBelow = .spikeEnemy ∨ (tkBelow = .air ∧ tkBelow2 = .spikeEnemy)) ||
        decide (s.clearSnowball = some (nx, ny + 1))) &&
      let decRes := smm3dwStepDecFn lvl.decChambers s.koopas s.clearSnowball s.py nx ny
      let incRes := smm3dwStepIncFn lvl.incChambers tk s.onState s.snowballTimer
        s.pipeChamber decRes.1 nx ny
      decide (s'.px = nx ∧ s'.py = ny ∧ s'.koopas = incRes.2.2.2 ∧
        s'.onState = incRes.1 ∧ s'.snowballTimer = incRes.2.1 ∧
        s'.pipeChamber = incRes.2.2.1 ∧ s'.clearSnowball = decRes.2))

/-- Initial state of an `Smm3dwLevel`. -/
@[expose] def smm3dwInitState (lvl : Smm3dwLevel) : Smm3dwState :=
  { px := lvl.start.1
    py := lvl.start.2
    koopas := lvl.initKoopas
    onState := true
    snowballTimer := 0
    pipeChamber := []
    clearSnowball := none }

/-- Multi-step valid execution trace in `Smm3dwLevel`. -/
@[expose] def validSmm3dwTrace (lvl : Smm3dwLevel)
    (cur : Smm3dwState) : List Smm3dwState → Bool
  | [] => true
  | s :: rest => smm3dwStepBool lvl cur s && validSmm3dwTrace lvl s rest

/-- Unfolding equation for `smm3dwTileAt`. -/
theorem smm3dwTileAt_eq (lvl : Smm3dwLevel) (p : ℕ × ℕ) :
    smm3dwTileAt lvl p =
      (lvl.tiles.foldl
        (fun acc t => if acc.isNone && t.x == p.1 && t.y == p.2 then some t.kind else acc)
        none).getD .ground := rfl

/-- Unfolding equation for `smm3dwTileSolid`. -/
theorem smm3dwTileSolid_eq (onState : Bool) (k : Smm3dwTileKind) :
    smm3dwTileSolid onState k =
      match k with
      | .ground => true
      | .onOffBlock solidWhenOn => if onState then solidWhenOn else !solidWhenOn
      | .redSpikeBlock solidWhenOn => if onState then solidWhenOn else !solidWhenOn
      | .pBlock solidWhenActive => !solidWhenActive
      | _ => false := rfl

/-- Unfolding equation for `smm3dwPipeOk`. -/
theorem smm3dwPipeOk_eq (k : Smm3dwTileKind) (px py nx ny : ℕ) :
    smm3dwPipeOk k px py nx ny =
      match k with
      | .clearPipe dir => oneWayAllows dir px py nx ny
      | _ => true := rfl

/-- Unfolding equation for `smm3dwStepDecFn`. -/
theorem smm3dwStepDecFn_eq (dcs : List Smm3dwDecChamber) (ks : List (ℕ × ℕ))
    (cs : Option (ℕ × ℕ)) (py nx ny : ℕ) :
    smm3dwStepDecFn dcs ks cs py nx ny =
      (if cs == some (nx, ny + 1) then (ks, none)
       else match dcs.find? fun d => d.hx == nx && d.hy == ny && py == ny + 1 with
       | some d =>
         if (d.tx, d.ty) ∈ ks then (ks.erase (d.tx, d.ty), some (d.sx, d.sy)) else (ks, none)
       | none => (ks, cs)) := rfl

/-- Unfolding equation for `smm3dwStepIncFn`. -/
theorem smm3dwStepIncFn_eq (ics : List Smm3dwIncChamber) (tk : Smm3dwTileKind)
    (onState : Bool) (snowballTimer : ℕ) (pipeChamber ks1 : List (ℕ × ℕ)) (nx ny : ℕ) :
    smm3dwStepIncFn ics tk onState snowballTimer pipeChamber ks1 nx ny =
      (if tk == .onOffSwitch then
         let loaded := ics.filter fun c => smmInScreen nx ny c.cx c.cy
         let newCh := loaded.foldl
           (fun acc c => if (c.cx, c.cy) ∈ acc then acc else (c.cx, c.cy) :: acc) pipeChamber
         (!onState, 2, newCh, ks1)
       else if snowballTimer == 1 then
         let dropCh := ics.filter fun c =>
           decide ((c.cx, c.cy) ∈ pipeChamber) && smmInScreen nx ny c.cx c.cy
         let remCh := pipeChamber.filter fun pt =>
           !dropCh.any fun c => c.cx == pt.1 && c.cy == pt.2
         let ks2 := dropCh.foldl (fun acc c => (c.tx, c.ty) :: acc) ks1
         (!onState, 0, remCh, ks2)
       else (onState, snowballTimer - 1, pipeChamber, ks1)) := rfl

/-- Unfolding equation for `smm3dwStepBool`. -/
theorem smm3dwStepBool_eq (lvl : Smm3dwLevel) (s s' : Smm3dwState) :
    smm3dwStepBool lvl s s' =
      (let tkCur := smm3dwTileAt lvl (s.px, s.py)
       List.any [(s.px + 1, s.py), (s.px, s.py + 1), (s.px - 1, s.py), (s.px, s.py - 1)]
         fun (nx, ny) =>
           smmAdj (s.px, s.py) (nx, ny) &&
           decide (nx < lvl.width ∧ ny < lvl.height) &&
           let tk := smm3dwTileAt lvl (nx, ny)
           let tkBelow := smm3dwTileAt lvl (nx, ny + 1)
           let tkBelow2 := smm3dwTileAt lvl (nx, ny + 2)
           !smm3dwTileSolid s.onState tk &&
           decide (tk ≠ .spikeEnemy) &&
           (!decide (tk = .cloudBlock) || decide (ny ≠ s.py + 1)) &&
           smm3dwPipeOk tkCur s.px s.py nx ny &&
           smm3dwPipeOk tk s.px s.py nx ny &&
           !decide ((nx, ny) ∈ s.koopas) &&
           (!decide (tkBelow = .spikeEnemy ∨ (tkBelow = .air ∧ tkBelow2 = .spikeEnemy)) ||
             decide (s.clearSnowball = some (nx, ny + 1))) &&
           let decRes := smm3dwStepDecFn lvl.decChambers s.koopas s.clearSnowball s.py nx ny
           let incRes := smm3dwStepIncFn lvl.incChambers tk s.onState s.snowballTimer
             s.pipeChamber decRes.1 nx ny
           decide (s'.px = nx ∧ s'.py = ny ∧ s'.koopas = incRes.2.2.2 ∧
             s'.onState = incRes.1 ∧ s'.snowballTimer = incRes.2.1 ∧
             s'.pipeChamber = incRes.2.2.1 ∧ s'.clearSnowball = decRes.2)) := rfl

/-- Unfolding equation for `smm3dwInitState`. -/
theorem smm3dwInitState_eq (lvl : Smm3dwLevel) :
    smm3dwInitState lvl =
      { px := lvl.start.1
        py := lvl.start.2
        koopas := lvl.initKoopas
        onState := true
        snowballTimer := 0
        pipeChamber := []
        clearSnowball := none } := rfl

/-- Equation lemma for `validSmm3dwTrace` on the empty trace. -/
theorem validSmm3dwTrace_nil (lvl : Smm3dwLevel) (cur : Smm3dwState) :
    validSmm3dwTrace lvl cur [] = true := rfl

/-- Equation lemma for `validSmm3dwTrace` on a cons trace. -/
theorem validSmm3dwTrace_cons (lvl : Smm3dwLevel) (cur s : Smm3dwState)
    (rest : List Smm3dwState) :
    validSmm3dwTrace lvl cur (s :: rest) =
      (smm3dwStepBool lvl cur s && validSmm3dwTrace lvl s rest) := rfl

/-- Goal reachability decision problem for Super Mario Maker 2 (3D World style) (`§4.3`). -/
@[expose] def Smm3dwReachable (lvl : Smm3dwLevel) : Prop :=
  ∃ tr : List Smm3dwState,
    validSmm3dwTrace lvl (smm3dwInitState lvl) tr = true ∧
    let last := tr.getLastD (smm3dwInitState lvl)
    last.px = lvl.goal.1 ∧ last.py = lvl.goal.2

end Smm3dwModel

section Smm3dwPrimcodable

/-- Encoding equivalence for `Smm3dwTileKind`. -/
@[expose] def smm3dwTileKindEquiv :
    Smm3dwTileKind ≃ Fin 8 ⊕ Bool ⊕ Bool ⊕ Bool ⊕ CardinalDir where
  toFun
    | .air => Sum.inl 0
    | .ground => Sum.inl 1
    | .cloudBlock => Sum.inl 2
    | .donutBlock => Sum.inl 3
    | .conveyor => Sum.inl 4
    | .pSwitchTrigger => Sum.inl 5
    | .onOffSwitch => Sum.inl 6
    | .spikeEnemy => Sum.inl 7
    | .pBlock b => Sum.inr (Sum.inl b)
    | .onOffBlock b => Sum.inr (Sum.inr (Sum.inl b))
    | .redSpikeBlock b => Sum.inr (Sum.inr (Sum.inr (Sum.inl b)))
    | .clearPipe d => Sum.inr (Sum.inr (Sum.inr (Sum.inr d)))
  invFun
    | Sum.inl i => match i.1 with
      | 0 => .air
      | 1 => .ground
      | 2 => .cloudBlock
      | 3 => .donutBlock
      | 4 => .conveyor
      | 5 => .pSwitchTrigger
      | 6 => .onOffSwitch
      | _ => .spikeEnemy
    | Sum.inr (Sum.inl b) => .pBlock b
    | Sum.inr (Sum.inr (Sum.inl b)) => .onOffBlock b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) => .redSpikeBlock b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr d))) => .clearPipe d
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | b | b | b | d
    · fin_cases i <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl

instance instPrimcodableSmm3dwTileKind : Primcodable Smm3dwTileKind :=
  Primcodable.ofEquiv _ smm3dwTileKindEquiv

/-- Encoding equivalence for `Smm3dwTile`. -/
@[expose] def smm3dwTileEquiv : Smm3dwTile ≃ ℕ × ℕ × Smm3dwTileKind where
  toFun t := (t.x, t.y, t.kind)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableSmm3dwTile : Primcodable Smm3dwTile :=
  Primcodable.ofEquiv _ smm3dwTileEquiv

/-- Encoding equivalence for `Smm3dwIncChamber`. -/
@[expose] def smm3dwIncChamberEquiv :
    Smm3dwIncChamber ≃ (ℕ × ℕ) × (ℕ × ℕ) where
  toFun c := ((c.cx, c.cy), (c.tx, c.ty))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableSmm3dwIncChamber : Primcodable Smm3dwIncChamber :=
  Primcodable.ofEquiv _ smm3dwIncChamberEquiv

/-- Encoding equivalence for `Smm3dwDecChamber`. -/
@[expose] def smm3dwDecChamberEquiv :
    Smm3dwDecChamber ≃ (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) where
  toFun d := ((d.hx, d.hy), (d.tx, d.ty), (d.sx, d.sy))
  invFun p := ⟨p.1.1, p.1.2, p.2.1.1, p.2.1.2, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableSmm3dwDecChamber : Primcodable Smm3dwDecChamber :=
  Primcodable.ofEquiv _ smm3dwDecChamberEquiv

/-- Encoding equivalence for `Smm3dwLevel`. -/
@[expose] def smm3dwLevelEquiv :
    Smm3dwLevel ≃ (ℕ × ℕ) ×
      (List Smm3dwTile × List Smm3dwIncChamber × List Smm3dwDecChamber) ×
      ((ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ)) where
  toFun l := ((l.width, l.height),
    (l.tiles, l.incChambers, l.decChambers),
    (l.start, l.goal, l.initKoopas))
  invFun p := ⟨p.1.1, p.1.2, p.2.1.1, p.2.1.2.1, p.2.1.2.2,
    p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableSmm3dwLevel : Primcodable Smm3dwLevel :=
  Primcodable.ofEquiv _ smm3dwLevelEquiv

/-- Encoding equivalence for `Smm3dwState`. -/
@[expose] def smm3dwStateEquiv :
    Smm3dwState ≃
      (ℕ × ℕ) × (List (ℕ × ℕ) × Bool × ℕ × List (ℕ × ℕ) × Option (ℕ × ℕ)) where
  toFun s := ((s.px, s.py),
    (s.koopas, s.onState, s.snowballTimer, s.pipeChamber, s.clearSnowball))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableSmm3dwState : Primcodable Smm3dwState :=
  Primcodable.ofEquiv _ smm3dwStateEquiv

end Smm3dwPrimcodable

section Smm3dwREPred

private theorem primrec_listMem3 {α : Type*} [Primcodable α] :
    PrimrecPred fun p : α × List α => p.1 ∈ p.2 := by
  classical
  have h : Primrec fun p : α × List α => p.2.any fun b => decide (p.1 = b) :=
    Primrec.list_any Primrec.snd
      ((Primrec.eq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).decide).to₂
  exact (Primrec.eq.comp h (Primrec.const true)).of_eq fun p => by simp

private theorem primrec_listFind3 {α : Type*} [Primcodable α] {σ : Type*} [Primcodable σ]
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

private theorem primrec_listErase3 {α : Type*} [Primcodable α] [DecidableEq α] :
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

private theorem filter_eq_flatMap3 {α : Type*} (l : List α) (p : α → Bool) :
    l.filter p = l.flatMap fun x => if p x then [x] else [] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, List.flatMap_cons, ih]
    cases p a <;> rfl

private theorem primrec_boolNot3 : Primrec Bool.not :=
  (Primrec.cond Primrec.id (Primrec.const false) (Primrec.const true)).of_eq fun b => by
    cases b <;> rfl

private theorem primrec_boolAnd3 : Primrec₂ Bool.and :=
  (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).to₂.of_eq fun a b => by
    cases a <;> rfl

private theorem primrec_boolOr3 : Primrec₂ Bool.or :=
  (Primrec.cond Primrec.fst (Primrec.const true) Primrec.snd).to₂.of_eq fun a b => by
    cases a <;> rfl

private theorem primrec_smmInScreen3 :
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

private theorem primrec_lvlWidth3 : Primrec Smm3dwLevel.width :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.of_equiv (e := smm3dwLevelEquiv)))

private theorem primrec_lvlHeight3 : Primrec Smm3dwLevel.height :=
  Primrec.snd.comp (Primrec.fst.comp (Primrec.of_equiv (e := smm3dwLevelEquiv)))

private theorem primrec_lvlTiles3 : Primrec Smm3dwLevel.tiles :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm3dwLevelEquiv))))

private theorem primrec_lvlInc3 : Primrec Smm3dwLevel.incChambers :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm3dwLevelEquiv)))))

private theorem primrec_lvlDec3 : Primrec Smm3dwLevel.decChambers :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm3dwLevelEquiv)))))

private theorem primrec_lvlStart3 : Primrec Smm3dwLevel.start :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm3dwLevelEquiv))))

private theorem primrec_lvlGoal3 : Primrec Smm3dwLevel.goal :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm3dwLevelEquiv)))))

private theorem primrec_lvlInitK3 : Primrec Smm3dwLevel.initKoopas :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm3dwLevelEquiv)))))

private theorem primrec_spx3 : Primrec Smm3dwState.px :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.of_equiv (e := smm3dwStateEquiv)))

private theorem primrec_spy3 : Primrec Smm3dwState.py :=
  Primrec.snd.comp (Primrec.fst.comp (Primrec.of_equiv (e := smm3dwStateEquiv)))

private theorem primrec_skoopas3 : Primrec Smm3dwState.koopas :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := smm3dwStateEquiv)))

private theorem primrec_sonState3 : Primrec Smm3dwState.onState :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm3dwStateEquiv))))

private theorem primrec_ssnowTimer3 : Primrec Smm3dwState.snowballTimer :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm3dwStateEquiv)))))

private theorem primrec_spipeChamber3 : Primrec Smm3dwState.pipeChamber :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm3dwStateEquiv))))))

private theorem primrec_sclear3 : Primrec Smm3dwState.clearSnowball :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.of_equiv (e := smm3dwStateEquiv))))))

private theorem primrec_smm3dwTileAt :
    Primrec fun p : Smm3dwLevel × (ℕ × ℕ) => smm3dwTileAt p.1 p.2 := by
  have hfind := primrec_listFind3 (α := Smm3dwTile) (σ := ℕ × ℕ)
    (fun pt t => t.x == pt.1 && t.y == pt.2) ?_
  · have hk : Primrec fun p : Smm3dwLevel × (ℕ × ℕ) =>
        ((p.1.tiles.find? fun t => t.x == p.2.1 && t.y == p.2.2).map (·.kind)).getD .ground :=
      Primrec.option_getD.comp
        (Primrec.option_map (hfind.comp Primrec.snd (primrec_lvlTiles3.comp Primrec.fst))
          ((Primrec.snd.comp (Primrec.snd.comp
            (Primrec.of_equiv (e := smm3dwTileEquiv)))).comp Primrec.snd).to₂)
        (Primrec.const Smm3dwTileKind.ground)
    refine hk.of_eq fun ⟨lvl, pt⟩ => ?_
    dsimp [smm3dwTileAt]
    suffices ∀ acc : Option Smm3dwTileKind,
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
  · have htx : Primrec fun z : (ℕ × ℕ) × Smm3dwTile => z.2.x :=
      Primrec.fst.comp ((Primrec.of_equiv (e := smm3dwTileEquiv)).comp Primrec.snd)
    have hty : Primrec fun z : (ℕ × ℕ) × Smm3dwTile => z.2.y :=
      Primrec.fst.comp (Primrec.snd.comp
        ((Primrec.of_equiv (e := smm3dwTileEquiv)).comp Primrec.snd))
    exact (((Primrec.eq.comp htx (Primrec.fst.comp Primrec.fst)).and
      (Primrec.eq.comp hty (Primrec.snd.comp Primrec.fst))).decide).to₂.of_eq fun _ _ => by
        apply Bool.eq_iff_iff.2; simp [Bool.and_eq_true, beq_iff_eq]

private theorem primrec_smm3dwTileSolid :
    Primrec fun z : Bool × Smm3dwTileKind => smm3dwTileSolid z.1 z.2 := by
  let Z := Bool × Smm3dwTileKind
  have hon : Primrec fun z : Z => z.1 := Primrec.fst
  have hk : Primrec fun z : Z => z.2 := Primrec.snd
  exact (Primrec.ite (Primrec.eq.comp hk (Primrec.const .ground)) (Primrec.const true)
    (Primrec.ite (Primrec.eq.comp hk (Primrec.const (.onOffBlock true))) hon
    (Primrec.ite (Primrec.eq.comp hk (Primrec.const (.onOffBlock false)))
      (primrec_boolNot3.comp hon)
    (Primrec.ite (Primrec.eq.comp hk (Primrec.const (.redSpikeBlock true))) hon
    (Primrec.ite (Primrec.eq.comp hk (Primrec.const (.redSpikeBlock false)))
      (primrec_boolNot3.comp hon)
    (Primrec.ite (Primrec.eq.comp hk (Primrec.const (.pBlock false))) (Primrec.const true)
    (Primrec.const false))))))).of_eq fun z => by
      rcases z with ⟨onSt, k⟩
      cases k with
      | onOffBlock sw => cases sw <;> cases onSt <;> rfl
      | redSpikeBlock sw => cases sw <;> cases onSt <;> rfl
      | pBlock sa => cases sa <;> rfl
      | _ => rfl

private theorem primrec_smm3dwPipeOk :
    Primrec fun z : Smm3dwTileKind × (ℕ × ℕ) × (ℕ × ℕ) =>
      smm3dwPipeOk z.1 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2 := by
  let Z := Smm3dwTileKind × (ℕ × ℕ) × (ℕ × ℕ)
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
  exact (Primrec.ite (Primrec.eq.comp hk (Primrec.const (.clearPipe .right))) cR.decide
    (Primrec.ite (Primrec.eq.comp hk (Primrec.const (.clearPipe .left))) cL.decide
    (Primrec.ite (Primrec.eq.comp hk (Primrec.const (.clearPipe .up))) cU.decide
    (Primrec.ite (Primrec.eq.comp hk (Primrec.const (.clearPipe .down))) cD.decide
    (Primrec.const true))))).of_eq fun z => by
      rcases z with ⟨k, ⟨x, y⟩, ⟨nx', ny'⟩⟩
      cases k with
      | clearPipe dir => cases dir <;> simp [smm3dwPipeOk, oneWayAllows_eq]
      | _ => simp [smm3dwPipeOk]

private theorem primrec_smm3dwStepDec :
    Primrec fun z :
        (List Smm3dwDecChamber × List (ℕ × ℕ) × Option (ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
      smm3dwStepDecFn z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2.1 z.2.2 := by
  let Z := (List Smm3dwDecChamber × List (ℕ × ℕ) × Option (ℕ × ℕ) × ℕ) × (ℕ × ℕ)
  have hdc : Primrec fun z : Z => z.1.1 := Primrec.fst.comp Primrec.fst
  have hks : Primrec fun z : Z => z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hcs : Primrec fun z : Z => z.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hpy : Primrec fun z : Z => z.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hnx : Primrec fun z : Z => z.2.1 := Primrec.fst.comp Primrec.snd
  have hny : Primrec fun z : Z => z.2.2 := Primrec.snd.comp Primrec.snd
  have hfind := primrec_listFind3 (α := Smm3dwDecChamber) (σ := ℕ × ℕ × ℕ)
    (fun a d => d.hx == a.1 && d.hy == a.2.1 && a.2.2 == a.2.1 + 1) ?_
  · have hdecFind : Primrec fun z : Z =>
        z.1.1.find? fun d => d.hx == z.2.1 && d.hy == z.2.2 && z.1.2.2.2 == z.2.2 + 1 :=
      hfind.comp (Primrec.pair hnx (Primrec.pair hny hpy)) hdc
    have hcur : Primrec fun z : Z => (z.1.2.1, z.1.2.2.1) := Primrec.pair hks hcs
    have hsome : Primrec₂ fun (z : Z) (d : Smm3dwDecChamber) =>
        if (d.tx, d.ty) ∈ z.1.2.1 then
          (z.1.2.1.erase (d.tx, d.ty), some (d.sx, d.sy))
        else (z.1.2.1, none) := by
      have hdeq : Primrec fun w : Z × Smm3dwDecChamber =>
          ((w.2.hx, w.2.hy), (w.2.tx, w.2.ty), (w.2.sx, w.2.sy)) :=
        (Primrec.of_equiv (e := smm3dwDecChamberEquiv)).comp Primrec.snd
      have htxy : Primrec fun w : Z × Smm3dwDecChamber => (w.2.tx, w.2.ty) :=
        Primrec.fst.comp (Primrec.snd.comp hdeq)
      have hsxy : Primrec fun w : Z × Smm3dwDecChamber => (w.2.sx, w.2.sy) :=
        Primrec.snd.comp (Primrec.snd.comp hdeq)
      have hks_z := hks.comp (Primrec.fst : Primrec fun w : Z × Smm3dwDecChamber => w.1)
      exact (Primrec.ite (primrec_listMem3.comp (Primrec.pair htxy hks_z))
        (Primrec.pair (primrec_listErase3.comp hks_z htxy) (Primrec.option_some.comp hsxy))
        (Primrec.pair hks_z (Primrec.const (none : Option (ℕ × ℕ))))).to₂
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
      Primrec.eq.comp hcs (Primrec.option_some.comp (Primrec.pair hnx (Primrec.succ.comp hny)))
    exact (Primrec.ite hbeqb
      (Primrec.pair hks (Primrec.const (none : Option (ℕ × ℕ)))) hmatch).of_eq fun z => by
        dsimp [smm3dwStepDecFn]
        by_cases h : z.1.2.2.1 = some (z.2.1, z.2.2 + 1) <;> simp [h]
  · have hd1 : Primrec fun z : (ℕ × ℕ × ℕ) × Smm3dwDecChamber => (z.2.hx, z.2.hy) :=
      Primrec.fst.comp ((Primrec.of_equiv (e := smm3dwDecChamberEquiv)).comp Primrec.snd)
    have a1 : Primrec fun z : (ℕ × ℕ × ℕ) × Smm3dwDecChamber => z.1.1 :=
      Primrec.fst.comp Primrec.fst
    have a21 : Primrec fun z : (ℕ × ℕ × ℕ) × Smm3dwDecChamber => z.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have a22 : Primrec fun z : (ℕ × ℕ × ℕ) × Smm3dwDecChamber => z.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    exact (((Primrec.eq.comp (Primrec.fst.comp hd1) a1).and
      (Primrec.eq.comp (Primrec.snd.comp hd1) a21)).and
      (Primrec.eq.comp a22 (Primrec.succ.comp a21))).decide.to₂.of_eq fun _ _ => by
        apply Bool.eq_iff_iff.2; simp [Bool.and_eq_true, beq_iff_eq]

private theorem primrec_smm3dwStepInc :
    Primrec fun z :
        (List Smm3dwIncChamber × Smm3dwTileKind × Bool × ℕ) ×
        (List (ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × ℕ)) =>
      smm3dwStepIncFn z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  let Z := (List Smm3dwIncChamber × Smm3dwTileKind × Bool × ℕ) ×
    (List (ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × ℕ))
  have hic : Primrec fun z : Z => z.1.1 := Primrec.fst.comp Primrec.fst
  have htk : Primrec fun z : Z => z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hon : Primrec fun z : Z => z.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hpt : Primrec fun z : Z => z.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hch : Primrec fun z : Z => z.2.1 := Primrec.fst.comp Primrec.snd
  have hks1 : Primrec fun z : Z => z.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hn : Primrec fun z : Z => z.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hloaded : Primrec fun z : Z =>
      z.1.1.filter fun c => smmInScreen z.2.2.2.1 z.2.2.2.2 c.cx c.cy := by
    have hpred : Primrec₂ fun (z : Z) (c : Smm3dwIncChamber) =>
        if smmInScreen z.2.2.2.1 z.2.2.2.2 c.cx c.cy then [c]
        else ([] : List Smm3dwIncChamber) :=
      (Primrec.ite
        (Primrec.eq.comp (primrec_smmInScreen3.comp (Primrec.pair (hn.comp Primrec.fst)
          (Primrec.fst.comp ((Primrec.of_equiv (e := smm3dwIncChamberEquiv)).comp
            Primrec.snd))))
          (Primrec.const true))
        (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List Smm3dwIncChamber)))
        (Primrec.const ([] : List Smm3dwIncChamber))).to₂
    exact (Primrec.list_flatMap hic hpred).of_eq fun z => (filter_eq_flatMap3 _ _).symm
  have hnewCh : Primrec fun z : Z =>
      (z.1.1.filter fun c => smmInScreen z.2.2.2.1 z.2.2.2.2 c.cx c.cy).foldl
        (fun acc c => if (c.cx, c.cy) ∈ acc then acc else (c.cx, c.cy) :: acc) z.2.1 := by
    have hstep : Primrec₂ fun (z : Z) (ac : List (ℕ × ℕ) × Smm3dwIncChamber) =>
        if (ac.2.cx, ac.2.cy) ∈ ac.1 then ac.1 else (ac.2.cx, ac.2.cy) :: ac.1 := by
      have hc : Primrec fun w : Z × List (ℕ × ℕ) × Smm3dwIncChamber =>
          (w.2.2.cx, w.2.2.cy) :=
        Primrec.fst.comp ((Primrec.of_equiv (e := smm3dwIncChamberEquiv)).comp
          (Primrec.snd.comp Primrec.snd))
      have hacc : Primrec fun w : Z × List (ℕ × ℕ) × Smm3dwIncChamber => w.2.1 :=
        Primrec.fst.comp Primrec.snd
      exact (Primrec.ite (primrec_listMem3.comp (Primrec.pair hc hacc))
        hacc (Primrec.list_cons.comp hc hacc)).to₂
    exact Primrec.list_foldl hloaded hch hstep
  have hdropCh : Primrec fun z : Z =>
      z.1.1.filter fun c =>
        decide ((c.cx, c.cy) ∈ z.2.1) && smmInScreen z.2.2.2.1 z.2.2.2.2 c.cx c.cy := by
    have hcxcy : Primrec fun w : Z × Smm3dwIncChamber => (w.2.cx, w.2.cy) :=
      Primrec.fst.comp ((Primrec.of_equiv (e := smm3dwIncChamberEquiv)).comp Primrec.snd)
    have hpred : Primrec₂ fun (z : Z) (c : Smm3dwIncChamber) =>
        if decide ((c.cx, c.cy) ∈ z.2.1) && smmInScreen z.2.2.2.1 z.2.2.2.2 c.cx c.cy then [c]
        else ([] : List Smm3dwIncChamber) :=
      (Primrec.ite
        ((primrec_listMem3.comp (Primrec.pair hcxcy (hch.comp Primrec.fst))).and
          (Primrec.eq.comp (primrec_smmInScreen3.comp (Primrec.pair (hn.comp Primrec.fst) hcxcy))
            (Primrec.const true)))
        (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List Smm3dwIncChamber)))
        (Primrec.const ([] : List Smm3dwIncChamber))).to₂.of_eq fun _ _ => by
          simp [Bool.and_eq_true]
    exact (Primrec.list_flatMap hic hpred).of_eq fun z => (filter_eq_flatMap3 _ _).symm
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
          (Primrec.fst.comp ((Primrec.of_equiv (e := smm3dwIncChamberEquiv)).comp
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
    exact (Primrec.list_flatMap hch hpred).of_eq fun z => (filter_eq_flatMap3 _ _).symm
  have hks2 : Primrec fun z : Z =>
      (z.1.1.filter fun c =>
        decide ((c.cx, c.cy) ∈ z.2.1) && smmInScreen z.2.2.2.1 z.2.2.2.2 c.cx c.cy).foldl
        (fun acc c => (c.tx, c.ty) :: acc) z.2.2.1 := by
    have hstep : Primrec₂ fun (z : Z) (ac : List (ℕ × ℕ) × Smm3dwIncChamber) =>
        (ac.2.tx, ac.2.ty) :: ac.1 := by
      have htxty : Primrec fun w : Z × List (ℕ × ℕ) × Smm3dwIncChamber =>
          (w.2.2.tx, w.2.2.ty) :=
        Primrec.snd.comp ((Primrec.of_equiv (e := smm3dwIncChamberEquiv)).comp
          (Primrec.snd.comp Primrec.snd))
      exact (Primrec.list_cons.comp htxty (Primrec.fst.comp Primrec.snd)).to₂
    exact Primrec.list_foldl hdropCh hks1 hstep
  let bT := Primrec.pair (primrec_boolNot3.comp hon)
    (Primrec.pair (Primrec.const 2) (Primrec.pair hnewCh hks1))
  let b1 := Primrec.pair (primrec_boolNot3.comp hon)
    (Primrec.pair (Primrec.const 0) (Primrec.pair hremCh hks2))
  let bE := Primrec.pair hon (Primrec.pair (Primrec.pred.comp hpt) (Primrec.pair hch hks1))
  exact (Primrec.ite (Primrec.eq.comp htk (Primrec.const Smm3dwTileKind.onOffSwitch)) bT
    (Primrec.ite (Primrec.eq.comp hpt (Primrec.const 1)) b1 bE)).of_eq fun z => by
      dsimp [smm3dwStepIncFn]
      by_cases ht : z.1.2.1 = .onOffSwitch
      · simp [ht]
      · by_cases hp : z.1.2.2.2 = 1 <;> simp [ht, hp]

private theorem primrec_smm3dwStepCandA1 :
    Primrec fun z : (Smm3dwLevel × Smm3dwState × Smm3dwState) × (ℕ × ℕ) =>
      let q := z.1
      let n := z.2
      let tk := smm3dwTileAt q.1 n
      smmAdj (q.2.1.px, q.2.1.py) n &&
      decide (n.1 < q.1.width ∧ n.2 < q.1.height) &&
      !smm3dwTileSolid q.2.1.onState tk &&
      decide (tk ≠ .spikeEnemy) := by
  let P := Smm3dwLevel × Smm3dwState × Smm3dwState
  let Z := P × (ℕ × ℕ)
  have hl : Primrec fun z : Z => z.1.1 := Primrec.fst.comp Primrec.fst
  have hs0 : Primrec fun z : Z => z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hn : Primrec fun z : Z => z.2 := Primrec.snd
  have hnx : Primrec fun z : Z => z.2.1 := Primrec.fst.comp hn
  have hny : Primrec fun z : Z => z.2.2 := Primrec.snd.comp hn
  have hx := primrec_spx3.comp hs0; have hy := primrec_spy3.comp hs0
  have htk := primrec_smm3dwTileAt.comp (Primrec.pair hl hn)
  have hbAdj : Primrec fun z : Z => smmAdj (z.1.2.1.px, z.1.2.1.py) z.2 :=
    (((Primrec.eq.comp (Primrec.succ.comp hx) hnx).and (Primrec.eq.comp hy hny)).or
    (((Primrec.eq.comp (Primrec.succ.comp hnx) hx).and (Primrec.eq.comp hy hny)).or
    (((Primrec.eq.comp hx hnx).and (Primrec.eq.comp (Primrec.succ.comp hy) hny)).or
    ((Primrec.eq.comp hx hnx).and (Primrec.eq.comp (Primrec.succ.comp hny) hy))))).decide
  have hbBd : Primrec fun z : Z => decide (z.2.1 < z.1.1.width ∧ z.2.2 < z.1.1.height) :=
    ((Primrec.nat_lt.comp hnx (primrec_lvlWidth3.comp hl)).and
      (Primrec.nat_lt.comp hny (primrec_lvlHeight3.comp hl))).decide
  have hbNotSolid : Primrec fun z : Z =>
      !smm3dwTileSolid z.1.2.1.onState (smm3dwTileAt z.1.1 z.2) :=
    primrec_boolNot3.comp (primrec_smm3dwTileSolid.comp
      (Primrec.pair (primrec_sonState3.comp hs0) htk))
  have hbNotSpike : Primrec fun z : Z => decide (smm3dwTileAt z.1.1 z.2 ≠ .spikeEnemy) :=
    (Primrec.eq.comp htk (Primrec.const Smm3dwTileKind.spikeEnemy)).not.decide
  have b1 := primrec_boolAnd3.comp hbAdj hbBd
  have b2 := primrec_boolAnd3.comp b1 hbNotSolid
  exact (primrec_boolAnd3.comp b2 hbNotSpike).of_eq fun _ => by simp only [Bool.and_assoc]

private theorem primrec_smm3dwCandA2_cloud :
    Primrec fun z : (Smm3dwLevel × Smm3dwState × Smm3dwState) × (ℕ × ℕ) =>
      !decide (smm3dwTileAt z.1.1 z.2 = .cloudBlock) || decide (z.2.2 ≠ z.1.2.1.py + 1) := by
  let P := Smm3dwLevel × Smm3dwState × Smm3dwState
  let Z := P × (ℕ × ℕ)
  have hl : Primrec fun z : Z => z.1.1 := Primrec.fst.comp Primrec.fst
  have hs0 : Primrec fun z : Z => z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hny : Primrec fun z : Z => z.2.2 := Primrec.snd.comp Primrec.snd
  have hy := primrec_spy3.comp hs0
  have htk := primrec_smm3dwTileAt.comp (Primrec.pair hl Primrec.snd)
  exact ((Primrec.eq.comp htk (Primrec.const Smm3dwTileKind.cloudBlock)).not.or
    (Primrec.eq.comp hny (Primrec.succ.comp hy)).not).decide.of_eq fun z => by
      apply Bool.eq_iff_iff.2; simp [Bool.or_eq_true]

private theorem primrec_smm3dwCandA2_owCur :
    Primrec fun z : (Smm3dwLevel × Smm3dwState × Smm3dwState) × (ℕ × ℕ) =>
      smm3dwPipeOk (smm3dwTileAt z.1.1 (z.1.2.1.px, z.1.2.1.py))
        z.1.2.1.px z.1.2.1.py z.2.1 z.2.2 := by
  let P := Smm3dwLevel × Smm3dwState × Smm3dwState
  let Z := P × (ℕ × ℕ)
  have hl : Primrec fun z : Z => z.1.1 := Primrec.fst.comp Primrec.fst
  have hs0 : Primrec fun z : Z => z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hxy := Primrec.pair (primrec_spx3.comp hs0) (primrec_spy3.comp hs0)
  have htkCur := primrec_smm3dwTileAt.comp (Primrec.pair hl hxy)
  exact primrec_smm3dwPipeOk.comp (Primrec.pair htkCur (Primrec.pair hxy Primrec.snd))

private theorem primrec_smm3dwCandA2_owN :
    Primrec fun z : (Smm3dwLevel × Smm3dwState × Smm3dwState) × (ℕ × ℕ) =>
      smm3dwPipeOk (smm3dwTileAt z.1.1 z.2) z.1.2.1.px z.1.2.1.py z.2.1 z.2.2 := by
  let P := Smm3dwLevel × Smm3dwState × Smm3dwState
  let Z := P × (ℕ × ℕ)
  have hl : Primrec fun z : Z => z.1.1 := Primrec.fst.comp Primrec.fst
  have hs0 : Primrec fun z : Z => z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hxy := Primrec.pair (primrec_spx3.comp hs0) (primrec_spy3.comp hs0)
  have htk := primrec_smm3dwTileAt.comp (Primrec.pair hl Primrec.snd)
  exact primrec_smm3dwPipeOk.comp (Primrec.pair htk (Primrec.pair hxy Primrec.snd))

private theorem primrec_smm3dwCandA2_noK :
    Primrec fun z : (Smm3dwLevel × Smm3dwState × Smm3dwState) × (ℕ × ℕ) =>
      !decide (z.2 ∈ z.1.2.1.koopas) := by
  let P := Smm3dwLevel × Smm3dwState × Smm3dwState
  let Z := P × (ℕ × ℕ)
  have hs0 : Primrec fun z : Z => z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  exact (primrec_listMem3.comp
    (Primrec.pair Primrec.snd (primrec_skoopas3.comp hs0))).not.decide.of_eq
    fun z => by apply Bool.eq_iff_iff.2; simp

private theorem primrec_smm3dwStepCandA2 :
    Primrec fun z : (Smm3dwLevel × Smm3dwState × Smm3dwState) × (ℕ × ℕ) =>
      let q := z.1
      let n := z.2
      let tk := smm3dwTileAt q.1 n
      let tkCur := smm3dwTileAt q.1 (q.2.1.px, q.2.1.py)
      (!decide (tk = .cloudBlock) || decide (n.2 ≠ q.2.1.py + 1)) &&
      smm3dwPipeOk tkCur q.2.1.px q.2.1.py n.1 n.2 &&
      smm3dwPipeOk tk q.2.1.px q.2.1.py n.1 n.2 &&
      !decide (n ∈ q.2.1.koopas) :=
  (primrec_boolAnd3.comp
    (primrec_boolAnd3.comp
      (primrec_boolAnd3.comp primrec_smm3dwCandA2_cloud primrec_smm3dwCandA2_owCur)
      primrec_smm3dwCandA2_owN)
    primrec_smm3dwCandA2_noK).of_eq fun _ => rfl

private theorem primrec_smm3dwStepCandA :
    Primrec fun z : (Smm3dwLevel × Smm3dwState × Smm3dwState) × (ℕ × ℕ) =>
      let q := z.1
      let n := z.2
      let tk := smm3dwTileAt q.1 n
      let tkCur := smm3dwTileAt q.1 (q.2.1.px, q.2.1.py)
      smmAdj (q.2.1.px, q.2.1.py) n &&
      decide (n.1 < q.1.width ∧ n.2 < q.1.height) &&
      !smm3dwTileSolid q.2.1.onState tk &&
      decide (tk ≠ .spikeEnemy) &&
      (!decide (tk = .cloudBlock) || decide (n.2 ≠ q.2.1.py + 1)) &&
      smm3dwPipeOk tkCur q.2.1.px q.2.1.py n.1 n.2 &&
      smm3dwPipeOk tk q.2.1.px q.2.1.py n.1 n.2 &&
      !decide (n ∈ q.2.1.koopas) :=
  (primrec_boolAnd3.comp primrec_smm3dwStepCandA1 primrec_smm3dwStepCandA2).of_eq fun _ => by
    dsimp only; simp only [Bool.and_assoc]

private theorem primrec_smm3dwStepCandB :
    Primrec fun z : (Smm3dwLevel × Smm3dwState × Smm3dwState) × (ℕ × ℕ) =>
      let q := z.1
      let n := z.2
      let tk := smm3dwTileAt q.1 n
      let tkB := smm3dwTileAt q.1 (n.1, n.2 + 1)
      let tkB2 := smm3dwTileAt q.1 (n.1, n.2 + 2)
      (!decide (tkB = .spikeEnemy ∨ (tkB = .air ∧ tkB2 = .spikeEnemy)) ||
        decide (q.2.1.clearSnowball = some (n.1, n.2 + 1))) &&
      let decRes := smm3dwStepDecFn q.1.decChambers q.2.1.koopas q.2.1.clearSnowball
        q.2.1.py n.1 n.2
      let incRes := smm3dwStepIncFn q.1.incChambers tk q.2.1.onState q.2.1.snowballTimer
        q.2.1.pipeChamber decRes.1 n.1 n.2
      decide (q.2.2.px = n.1 ∧ q.2.2.py = n.2 ∧ q.2.2.koopas = incRes.2.2.2 ∧
        q.2.2.onState = incRes.1 ∧ q.2.2.snowballTimer = incRes.2.1 ∧
        q.2.2.pipeChamber = incRes.2.2.1 ∧ q.2.2.clearSnowball = decRes.2) := by
  let P := Smm3dwLevel × Smm3dwState × Smm3dwState
  let Z := P × (ℕ × ℕ)
  have hl : Primrec fun z : Z => z.1.1 := Primrec.fst.comp Primrec.fst
  have hs0 : Primrec fun z : Z => z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hs1 : Primrec fun z : Z => z.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hn : Primrec fun z : Z => z.2 := Primrec.snd
  have hnx : Primrec fun z : Z => z.2.1 := Primrec.fst.comp hn
  have hny : Primrec fun z : Z => z.2.2 := Primrec.snd.comp hn
  have hy := primrec_spy3.comp hs0
  have hnb1 := Primrec.pair hnx (Primrec.succ.comp hny)
  have htk := primrec_smm3dwTileAt.comp (Primrec.pair hl hn)
  have htkB := primrec_smm3dwTileAt.comp (Primrec.pair hl hnb1)
  have htkB2 := primrec_smm3dwTileAt.comp (Primrec.pair hl
    (Primrec.pair hnx (Primrec.nat_add.comp hny (Primrec.const 2))))
  have hbSpks : Primrec fun z : Z =>
      !decide (smm3dwTileAt z.1.1 (z.2.1, z.2.2 + 1) = .spikeEnemy ∨
          (smm3dwTileAt z.1.1 (z.2.1, z.2.2 + 1) = .air ∧
            smm3dwTileAt z.1.1 (z.2.1, z.2.2 + 2) = .spikeEnemy)) ||
        decide (z.1.2.1.clearSnowball = some (z.2.1, z.2.2 + 1)) :=
    (((Primrec.eq.comp htkB (Primrec.const Smm3dwTileKind.spikeEnemy)).or
      ((Primrec.eq.comp htkB (Primrec.const Smm3dwTileKind.air)).and
        (Primrec.eq.comp htkB2 (Primrec.const Smm3dwTileKind.spikeEnemy)))).not.or
      (Primrec.eq.comp (primrec_sclear3.comp hs0) (Primrec.option_some.comp hnb1))).decide.of_eq
      fun z => by apply Bool.eq_iff_iff.2; simp [Bool.or_eq_true, not_or]
  have hdec := primrec_smm3dwStepDec.comp
    (Primrec.pair
      (Primrec.pair (primrec_lvlDec3.comp hl)
        (Primrec.pair (primrec_skoopas3.comp hs0)
          (Primrec.pair (primrec_sclear3.comp hs0) hy)))
      hn)
  have hinc := primrec_smm3dwStepInc.comp
    (Primrec.pair
      (Primrec.pair (primrec_lvlInc3.comp hl)
        (Primrec.pair htk (Primrec.pair (primrec_sonState3.comp hs0)
          (primrec_ssnowTimer3.comp hs0))))
      (Primrec.pair (primrec_spipeChamber3.comp hs0)
        (Primrec.pair (Primrec.fst.comp hdec) hn)))
  have hbEq : Primrec fun z : Z =>
      let tk := smm3dwTileAt z.1.1 z.2
      let decRes := smm3dwStepDecFn z.1.1.decChambers z.1.2.1.koopas z.1.2.1.clearSnowball
        z.1.2.1.py z.2.1 z.2.2
      let incRes := smm3dwStepIncFn z.1.1.incChambers tk z.1.2.1.onState z.1.2.1.snowballTimer
        z.1.2.1.pipeChamber decRes.1 z.2.1 z.2.2
      decide (z.1.2.2.px = z.2.1 ∧ z.1.2.2.py = z.2.2 ∧
        z.1.2.2.koopas = incRes.2.2.2 ∧ z.1.2.2.onState = incRes.1 ∧
        z.1.2.2.snowballTimer = incRes.2.1 ∧ z.1.2.2.pipeChamber = incRes.2.2.1 ∧
        z.1.2.2.clearSnowball = decRes.2) :=
    ((Primrec.eq.comp (primrec_spx3.comp hs1) hnx).and
    ((Primrec.eq.comp (primrec_spy3.comp hs1) hny).and
    ((Primrec.eq.comp (primrec_skoopas3.comp hs1)
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hinc)))).and
    ((Primrec.eq.comp (primrec_sonState3.comp hs1) (Primrec.fst.comp hinc)).and
    ((Primrec.eq.comp (primrec_ssnowTimer3.comp hs1)
      (Primrec.fst.comp (Primrec.snd.comp hinc))).and
    ((Primrec.eq.comp (primrec_spipeChamber3.comp hs1)
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hinc)))).and
    (Primrec.eq.comp (primrec_sclear3.comp hs1) (Primrec.snd.comp hdec)))))))).decide
  exact primrec_boolAnd3.comp hbSpks hbEq

private theorem primrec_smm3dwStepCand :
    Primrec₂ fun (q : Smm3dwLevel × Smm3dwState × Smm3dwState) (n : ℕ × ℕ) =>
      smmAdj (q.2.1.px, q.2.1.py) n &&
      decide (n.1 < q.1.width ∧ n.2 < q.1.height) &&
      let tk := smm3dwTileAt q.1 n
      let tkCur := smm3dwTileAt q.1 (q.2.1.px, q.2.1.py)
      let tkB := smm3dwTileAt q.1 (n.1, n.2 + 1)
      let tkB2 := smm3dwTileAt q.1 (n.1, n.2 + 2)
      !smm3dwTileSolid q.2.1.onState tk &&
      decide (tk ≠ .spikeEnemy) &&
      (!decide (tk = .cloudBlock) || decide (n.2 ≠ q.2.1.py + 1)) &&
      smm3dwPipeOk tkCur q.2.1.px q.2.1.py n.1 n.2 &&
      smm3dwPipeOk tk q.2.1.px q.2.1.py n.1 n.2 &&
      !decide (n ∈ q.2.1.koopas) &&
      (!decide (tkB = .spikeEnemy ∨ (tkB = .air ∧ tkB2 = .spikeEnemy)) ||
        decide (q.2.1.clearSnowball = some (n.1, n.2 + 1))) &&
      let decRes := smm3dwStepDecFn q.1.decChambers q.2.1.koopas q.2.1.clearSnowball
        q.2.1.py n.1 n.2
      let incRes := smm3dwStepIncFn q.1.incChambers tk q.2.1.onState q.2.1.snowballTimer
        q.2.1.pipeChamber decRes.1 n.1 n.2
      decide (q.2.2.px = n.1 ∧ q.2.2.py = n.2 ∧ q.2.2.koopas = incRes.2.2.2 ∧
        q.2.2.onState = incRes.1 ∧ q.2.2.snowballTimer = incRes.2.1 ∧
        q.2.2.pipeChamber = incRes.2.2.1 ∧ q.2.2.clearSnowball = decRes.2) :=
  (primrec_boolAnd3.comp primrec_smm3dwStepCandA primrec_smm3dwStepCandB).to₂.of_eq
    fun _ _ => by simp only [Bool.and_assoc]

private theorem primrec_smm3dwStepBool :
    Primrec fun q : Smm3dwLevel × Smm3dwState × Smm3dwState =>
      smm3dwStepBool q.1 q.2.1 q.2.2 := by
  let P := Smm3dwLevel × Smm3dwState × Smm3dwState
  have hs : Primrec fun q : P => q.2.1 := Primrec.fst.comp Primrec.snd
  have hnbs : Primrec fun q : P =>
      [(q.2.1.px + 1, q.2.1.py), (q.2.1.px, q.2.1.py + 1),
       (q.2.1.px - 1, q.2.1.py), (q.2.1.px, q.2.1.py - 1)] := by
    have hx := primrec_spx3.comp hs; have hy := primrec_spy3.comp hs
    exact Primrec.list_cons.comp (Primrec.pair (Primrec.succ.comp hx) hy)
      (Primrec.list_cons.comp (Primrec.pair hx (Primrec.succ.comp hy))
      (Primrec.list_cons.comp (Primrec.pair (Primrec.pred.comp hx) hy)
      (Primrec.list_cons.comp (Primrec.pair hx (Primrec.pred.comp hy)) (Primrec.const []))))
  exact (Primrec.list_any hnbs primrec_smm3dwStepCand).of_eq fun q => rfl

/-- Reachability in a Super Mario Maker 2 (3D World style) level is recursively enumerable
(`REPred`). -/
theorem smm3dwReachable_rePred : REPred Smm3dwReachable := by
  have hinit : Primrec smm3dwInitState :=
    ((Primrec.of_equiv_symm (e := smm3dwStateEquiv)).comp
      (Primrec.pair primrec_lvlStart3 (Primrec.pair primrec_lvlInitK3
        (Primrec.pair (Primrec.const true) (Primrec.pair (Primrec.const 0)
          (Primrec.pair (Primrec.const []) (Primrec.const none))))))).of_eq fun _ => rfl
  have hvalid : Primrec fun q : Smm3dwLevel × List Smm3dwState =>
      validSmm3dwTrace q.1 (smm3dwInitState q.1) q.2 := by
    have hstep : Primrec₂ fun (q : Smm3dwLevel × List Smm3dwState)
        (ac : (Bool × Smm3dwState) × Smm3dwState) =>
        (ac.1.1 && smm3dwStepBool q.1 ac.1.2 ac.2, ac.2) := by
      have hacc : Primrec fun z : (Smm3dwLevel × List Smm3dwState) ×
          ((Bool × Smm3dwState) × Smm3dwState) => z.2 := Primrec.snd
      have hst := primrec_smm3dwStepBool.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp hacc)) (Primrec.snd.comp hacc)))
      have hb := ((Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp hacc))
        (Primrec.const true)).and (Primrec.eq.comp hst (Primrec.const true))).decide
      exact (Primrec.pair hb (Primrec.snd.comp hacc)).to₂.of_eq fun _ _ => by simp
    have hfold := Primrec.fst.comp (Primrec.list_foldl Primrec.snd
      (Primrec.pair (Primrec.const true) (hinit.comp Primrec.fst)) hstep)
    refine hfold.of_eq fun q => ?_
    suffices ∀ cur tr,
        (tr.foldl (fun (acc : Bool × Smm3dwState) s =>
          (acc.1 && smm3dwStepBool q.1 acc.2 s, s)) (true, cur)).1 =
        validSmm3dwTrace q.1 cur tr from this (smm3dwInitState q.1) q.2
    intro cur tr
    induction tr generalizing cur with
    | nil => rfl
    | cons a l ih =>
      simp only [List.foldl_cons, Bool.true_and, validSmm3dwTrace]
      cases h : smm3dwStepBool q.1 cur a
      · have hfl : ∀ cur' (l' : List Smm3dwState),
            (l'.foldl (fun (acc : Bool × Smm3dwState) s =>
              (acc.1 && smm3dwStepBool q.1 acc.2 s, s)) (false, cur')).1 = false := by
          intro cur' l'
          induction l' generalizing cur' with
          | nil => rfl
          | cons _ _ ih' => simpa [List.foldl_cons, Bool.false_and] using ih' _
        simpa using hfl a l
      · exact ih a
  have hlast : Primrec fun q : Smm3dwLevel × List Smm3dwState =>
      q.2.getLastD (smm3dwInitState q.1) := by
    have hfl := Primrec.list_foldl Primrec.snd (hinit.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd).to₂
    refine hfl.of_eq fun q => ?_
    have hfold : ∀ (d : Smm3dwState) (l : List Smm3dwState),
        l.foldl (fun _ s => s) d = l.getLastD d := by
      intro d l
      induction l generalizing d with
      | nil => simp [List.getLastD]
      | cons a l ih => simp only [List.foldl_cons, ih]; cases l <;> simp [List.getLastD]
    exact hfold (smm3dwInitState q.1) q.2
  have hcheck : Primrec fun q : Smm3dwLevel × List Smm3dwState =>
      decide (validSmm3dwTrace q.1 (smm3dwInitState q.1) q.2 = true ∧
        (q.2.getLastD (smm3dwInitState q.1)).px = q.1.goal.1 ∧
        (q.2.getLastD (smm3dwInitState q.1)).py = q.1.goal.2) :=
    ((Primrec.eq.comp hvalid (Primrec.const true)).and
      ((Primrec.eq.comp (primrec_spx3.comp hlast)
          (Primrec.fst.comp (primrec_lvlGoal3.comp Primrec.fst))).and
      (Primrec.eq.comp (primrec_spy3.comp hlast)
          (Primrec.snd.comp (primrec_lvlGoal3.comp Primrec.fst))))).decide
  refine (ComputablePred.rePred_exists
    (p := fun lvl tr =>
      (decide (validSmm3dwTrace lvl (smm3dwInitState lvl) tr = true ∧
        (tr.getLastD (smm3dwInitState lvl)).px = lvl.goal.1 ∧
        (tr.getLastD (smm3dwInitState lvl)).py = lvl.goal.2)) = true)
    ?_).of_eq fun lvl => ?_
  · exact ComputablePred.computable_iff.2 ⟨_, hcheck.to_comp, rfl⟩
  · simp [Smm3dwReachable]

end Smm3dwREPred

end Papers.arxiv_2405_10546
