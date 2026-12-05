module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharat Adsul, Nehul Jain,
   "Non-deterministic asynchronous automata games and their undecidability", arXiv:2410.04420,
   https://arxiv.org/abs/2410.04420. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WangTile.Basic
public import Papers.arxiv_2410_04420.AsynReduction

/-!
# Six-Process Alternating-Relay Automaton and Trace Normal Form

This module defines the 6-process alternating-relay deterministic asynchronous automaton
`gridDAA m` over `GridProc = Fin 6 = {X₁, Y₁, X₂, Y₂, Rₓ, Rᵧ}` and establishes its canonical
Mazurkiewicz trace normal form `gridCanonTrace`, global state invariant `gridCanonState`, and
causal-view formulas `view_pX1_canonTrace_ready` and `view_pX2_canonTrace_ready`.

## Main definitions

* `GridProc`, `pX1`, `pY1`, `pX2`, `pY2`, `pRx`, `pRy`: the six processes `Fin 6`.
* `GridAct`, `gridAlpha`, `GridLocalState`, `gridDAA`, `gridInit`, `gridIsEnv`, `gridSafe`,
  `gridAsynGame`: the 6-process alternating-relay Wang-tiling asynchronous game.
* `GridPhase1`, `GridPhase2`, `gridCanonTrace`, `gridCanonState`, `gridView1`, `gridView2`:
  canonical normal form and causal views of reachable traces.

## Main results

* `view_pX1_canonTrace_ready`, `view_pX2_canonTrace_ready`: exact causal views of `X₁` and `X₂`.
* `canonTrace_mul_actC`, `canonTrace_mul_actA`, `canonTrace_mul_actD`, `canonTrace_mul_actB`,
  `canonTrace_mul_sync1`, `canonTrace_mul_sync2`, `canonTrace_mul_pick1`, `canonTrace_mul_pick2`:
  canonical normal-form step equations in `FinTrace (gridAlpha m)`.

## References

* Bharat Adsul, Nehul Jain, *Non-deterministic asynchronous automata games and their
  undecidability*, `arXiv:2410.04420` (2024), Section 2.
-/

namespace Papers.arxiv_2410_04420

public section

/-! ### Six-Process Alternating-Relay Game Definition -/

/-- The six processes of the grid game: `{X₁, Y₁, X₂, Y₂, Rₓ, Rᵧ} = Fin 6`. -/
abbrev GridProc : Type := Fin 6

/-- Process `X₁` (first x-counter and tile picker). -/
@[expose] def pX1 : GridProc := ⟨0, by omega⟩

/-- Process `Y₁` (first y-counter). -/
@[expose] def pY1 : GridProc := ⟨1, by omega⟩

/-- Process `X₂` (second x-counter and tile picker). -/
@[expose] def pX2 : GridProc := ⟨2, by omega⟩

/-- Process `Y₂` (second y-counter). -/
@[expose] def pY2 : GridProc := ⟨3, by omega⟩

/-- Process `Rₓ` (x-relay alternating `c` and `a`). -/
@[expose] def pRx : GridProc := ⟨4, by omega⟩

/-- Process `Rᵧ` (y-relay alternating `d` and `b`). -/
@[expose] def pRy : GridProc := ⟨5, by omega⟩

/-- Actions of the 6-process grid game for a palette of size `m`. -/
inductive GridAct (m : ℕ) : Type
  | actC
  | actA
  | actD
  | actB
  | sync1
  | sync2
  | pick1 (k : Fin m)
  | pick2 (k : Fin m)
  deriving DecidableEq

/-- Local state of process `X₁`. -/
inductive X1State (m : ℕ) : Type
  | count (movedX : Bool)
  | ready (isOrigin : Bool)
  | picked (isOrigin : Bool) (k : Fin m)
  deriving DecidableEq

/-- Local state of process `Y₁`. -/
inductive Y1State : Type
  | count (movedY : Bool)
  | done
  deriving DecidableEq

/-- Local state of process `X₂`. -/
inductive X2State (m : ℕ) : Type
  | count
  | ready
  | picked (k : Fin m)
  deriving DecidableEq

/-- Local state of process `Y₂`. -/
inductive Y2State : Type
  | count
  | done
  deriving DecidableEq

/-- Local state of each relay process `Rₓ`, `Rᵧ`. -/
inductive RelayState : Type
  | even
  | odd
  deriving DecidableEq

/-- Distributed alphabet of the 6-process grid game. -/
@[expose] def gridAlpha (m : ℕ) : DistAlphabet GridProc (GridAct m) where
  loc
    | .actC => {pX2, pRx}
    | .actA => {pX1, pRx}
    | .actD => {pY2, pRy}
    | .actB => {pY1, pRy}
    | .sync1 => {pX1, pY1}
    | .sync2 => {pX2, pY2}
    | .pick1 _ => {pX1}
    | .pick2 _ => {pX2}
  loc_nonempty
    | .actC => ⟨pX2, by simp⟩
    | .actA => ⟨pX1, by simp⟩
    | .actD => ⟨pY2, by simp⟩
    | .actB => ⟨pY1, by simp⟩
    | .sync1 => ⟨pX1, by simp⟩
    | .sync2 => ⟨pX2, by simp⟩
    | .pick1 _ => ⟨pX1, by simp⟩
    | .pick2 _ => ⟨pX2, by simp⟩

/-- Local state type of each process `p : Fin 6`. -/
@[expose] def GridLocalState (m : ℕ) : GridProc → Type
  | ⟨0, _⟩ => X1State m
  | ⟨1, _⟩ => Y1State
  | ⟨2, _⟩ => X2State m
  | ⟨3, _⟩ => Y2State
  | ⟨4, _⟩ => RelayState
  | ⟨5, _⟩ => RelayState

/-- Deterministic asynchronous automaton `gridDAA m` implementing the alternating relays. -/
@[expose] def gridDAA (m : ℕ) : DAA.{0, 0, 0} (gridAlpha m) where
  LocalState := GridLocalState m
  nonempty_local
    | ⟨0, _⟩ => ⟨.count false⟩
    | ⟨1, _⟩ => ⟨.count false⟩
    | ⟨2, _⟩ => ⟨.count⟩
    | ⟨3, _⟩ => ⟨.count⟩
    | ⟨4, _⟩ => ⟨.even⟩
    | ⟨5, _⟩ => ⟨.even⟩
  delta
    | .actC, sa =>
      match (sa ⟨pX2, Set.mem_insert _ _⟩ : X2State m),
            (sa ⟨pRx, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩ : RelayState) with
      | .count, .even => some fun
        | ⟨⟨2, _⟩, _⟩ => X2State.count
        | ⟨⟨4, _⟩, _⟩ => RelayState.odd
        | ⟨⟨0, _⟩, h⟩ | ⟨⟨1, _⟩, h⟩ | ⟨⟨3, _⟩, h⟩ | ⟨⟨5, _⟩, h⟩ =>
          False.elim (by simp [gridAlpha, pX2, pRx] at h)
      | _, _ => none
    | .actA, sa =>
      match (sa ⟨pX1, Set.mem_insert _ _⟩ : X1State m),
            (sa ⟨pRx, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩ : RelayState) with
      | .count _, .odd => some fun
        | ⟨⟨0, _⟩, _⟩ => X1State.count true
        | ⟨⟨4, _⟩, _⟩ => RelayState.even
        | ⟨⟨1, _⟩, h⟩ | ⟨⟨2, _⟩, h⟩ | ⟨⟨3, _⟩, h⟩ | ⟨⟨5, _⟩, h⟩ =>
          False.elim (by simp [gridAlpha, pX1, pRx] at h)
      | _, _ => none
    | .actD, sa =>
      match (sa ⟨pY2, Set.mem_insert _ _⟩ : Y2State),
            (sa ⟨pRy, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩ : RelayState) with
      | .count, .even => some fun
        | ⟨⟨3, _⟩, _⟩ => Y2State.count
        | ⟨⟨5, _⟩, _⟩ => RelayState.odd
        | ⟨⟨0, _⟩, h⟩ | ⟨⟨1, _⟩, h⟩ | ⟨⟨2, _⟩, h⟩ | ⟨⟨4, _⟩, h⟩ =>
          False.elim (by simp [gridAlpha, pY2, pRy] at h)
      | _, _ => none
    | .actB, sa =>
      match (sa ⟨pY1, Set.mem_insert _ _⟩ : Y1State),
            (sa ⟨pRy, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩ : RelayState) with
      | .count _, .odd => some fun
        | ⟨⟨1, _⟩, _⟩ => Y1State.count true
        | ⟨⟨5, _⟩, _⟩ => RelayState.even
        | ⟨⟨0, _⟩, h⟩ | ⟨⟨2, _⟩, h⟩ | ⟨⟨3, _⟩, h⟩ | ⟨⟨4, _⟩, h⟩ =>
          False.elim (by simp [gridAlpha, pY1, pRy] at h)
      | _, _ => none
    | .sync1, sa =>
      match (sa ⟨pX1, Set.mem_insert _ _⟩ : X1State m),
            (sa ⟨pY1, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩ : Y1State) with
      | .count mx, .count my => some fun
        | ⟨⟨0, _⟩, _⟩ => X1State.ready (!mx && !my)
        | ⟨⟨1, _⟩, _⟩ => Y1State.done
        | ⟨⟨2, _⟩, h⟩ | ⟨⟨3, _⟩, h⟩ | ⟨⟨4, _⟩, h⟩ | ⟨⟨5, _⟩, h⟩ =>
          False.elim (by simp [gridAlpha, pX1, pY1] at h)
      | _, _ => none
    | .sync2, sa =>
      match (sa ⟨pX2, Set.mem_insert _ _⟩ : X2State m),
            (sa ⟨pY2, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩ : Y2State) with
      | .count, .count => some fun
        | ⟨⟨2, _⟩, _⟩ => X2State.ready
        | ⟨⟨3, _⟩, _⟩ => Y2State.done
        | ⟨⟨0, _⟩, h⟩ | ⟨⟨1, _⟩, h⟩ | ⟨⟨4, _⟩, h⟩ | ⟨⟨5, _⟩, h⟩ =>
          False.elim (by simp [gridAlpha, pX2, pY2] at h)
      | _, _ => none
    | .pick1 k, sa =>
      match (sa ⟨pX1, Set.mem_singleton _⟩ : X1State m) with
      | .ready isOrig => some fun
        | ⟨⟨0, _⟩, _⟩ => X1State.picked isOrig k
        | ⟨⟨1, _⟩, h⟩ | ⟨⟨2, _⟩, h⟩ | ⟨⟨3, _⟩, h⟩ | ⟨⟨4, _⟩, h⟩ | ⟨⟨5, _⟩, h⟩ =>
          False.elim (by simp [gridAlpha, pX1] at h)
      | _ => none
    | .pick2 k, sa =>
      match (sa ⟨pX2, Set.mem_singleton _⟩ : X2State m) with
      | .ready => some fun
        | ⟨⟨2, _⟩, _⟩ => X2State.picked k
        | ⟨⟨0, _⟩, h⟩ | ⟨⟨1, _⟩, h⟩ | ⟨⟨3, _⟩, h⟩ | ⟨⟨4, _⟩, h⟩ | ⟨⟨5, _⟩, h⟩ =>
          False.elim (by simp [gridAlpha, pX2] at h)
      | _ => none

/-- Initial global state of `gridDAA m`. -/
def gridInit (m : ℕ) : (gridDAA m).GlobalState
  | ⟨0, _⟩ => X1State.count false
  | ⟨1, _⟩ => Y1State.count false
  | ⟨2, _⟩ => X2State.count
  | ⟨3, _⟩ => Y2State.count
  | ⟨4, _⟩ => RelayState.even
  | ⟨5, _⟩ => RelayState.even

/-- Environment actions are the six counting/sync actions; `pick1` and `pick2` are controllable. -/
def gridIsEnv {m : ℕ} : GridAct m → Prop
  | .pick1 _ => False
  | .pick2 _ => False
  | _ => True

/-- Safe global states of `gridAsynGame I`: enforce seed-in-palette, origin seed constraint,
and tile-consistency / adjacency matching according to `(Rₓ, Rᵧ)`. -/
def gridSafe (I : Cslib.WangTile.SeededInstance) : Set (gridDAA I.tiles.length).GlobalState :=
  {s |
    I.seed ∈ I.tiles ∧
    (∀ k₁ : Fin I.tiles.length, s pX1 = .picked true k₁ → I.tiles[k₁] = I.seed) ∧
    (∀ (o : Bool) (k₁ k₂ : Fin I.tiles.length),
      s pX1 = .picked o k₁ → s pX2 = .picked k₂ →
      match s pRx, s pRy with
      | .even, .even => I.tiles[k₁] = I.tiles[k₂]
      | .odd, .even => I.tiles[k₁].right = I.tiles[k₂].left
      | .even, .odd => I.tiles[k₁].top = I.tiles[k₂].bottom
      | .odd, .odd => True)}

/-- The 6-process deadlock-free global safety asynchronous game for `I`. -/
@[expose] def gridAsynGame (I : Cslib.WangTile.SeededInstance) :
    AsynGame.{0, 0, 0} (gridAlpha I.tiles.length) :=
  AsynGame.deadlockFreeSafety (gridDAA I.tiles.length) (gridInit I.tiles.length)
    gridIsEnv (gridSafe I)

/-! ### Canonical Trace Normal Form and State Invariant -/

/-- Phase of the first-copy processes `(X₁, Y₁)`. -/
inductive GridPhase1 (m : ℕ) : Type
  | counting
  | ready
  | picked (k : Fin m)
  deriving DecidableEq

/-- Phase of the second-copy processes `(X₂, Y₂)`. -/
inductive GridPhase2 (m : ℕ) : Type
  | counting
  | ready
  | picked (k : Fin m)
  deriving DecidableEq

/-- Even `x`-relay trace `(c · a)^x`. -/
def xPartEven {m : ℕ} : ℕ → FinTrace (gridAlpha m)
  | 0 => 1
  | x + 1 => xPartEven x * FinTrace.of .actC * FinTrace.of .actA

/-- `x`-relay trace `(c · a)^x` (for `bx = false`) or `(c · a)^x · c` (for `bx = true`). -/
def xPart {m : ℕ} (x : ℕ) (bx : Bool) : FinTrace (gridAlpha m) :=
  if bx then xPartEven x * FinTrace.of .actC else xPartEven x

/-- Even `y`-relay trace `(d · b)^y`. -/
def yPartEven {m : ℕ} : ℕ → FinTrace (gridAlpha m)
  | 0 => 1
  | y + 1 => yPartEven y * FinTrace.of .actD * FinTrace.of .actB

/-- `y`-relay trace `(d · b)^y` (for `by_ = false`) or `(d · b)^y · d` (for `by_ = true`). -/
def yPart {m : ℕ} (y : ℕ) (by_ : Bool) : FinTrace (gridAlpha m) :=
  if by_ then yPartEven y * FinTrace.of .actD else yPartEven y

/-- First-copy trace suffix (`1`, `sync1`, or `sync1 · pick1 k`). -/
def p1Part {m : ℕ} : GridPhase1 m → FinTrace (gridAlpha m)
  | .counting => 1
  | .ready => FinTrace.of .sync1
  | .picked k => FinTrace.of .sync1 * FinTrace.of (.pick1 k)

/-- Second-copy trace suffix (`1`, `sync2`, or `sync2 · pick2 k`). -/
def p2Part {m : ℕ} : GridPhase2 m → FinTrace (gridAlpha m)
  | .counting => 1
  | .ready => FinTrace.of .sync2
  | .picked k => FinTrace.of .sync2 * FinTrace.of (.pick2 k)

/-- Canonical Mazurkiewicz trace corresponding to `(x, bx, y, by_, p1, p2)`. -/
def gridCanonTrace {m : ℕ} (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool)
    (p1 : GridPhase1 m) (p2 : GridPhase2 m) : FinTrace (gridAlpha m) :=
  xPart x bx * yPart y by_ * p1Part p1 * p2Part p2

/-- Canonical global state of `gridDAA m` corresponding to `(x, bx, y, by_, p1, p2)`. -/
def gridCanonState {m : ℕ} (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool)
    (p1 : GridPhase1 m) (p2 : GridPhase2 m) : (gridDAA m).GlobalState
  | ⟨0, _⟩ =>
    match p1 with
    | .counting => .count (x != 0)
    | .ready => .ready (x == 0 && y == 0)
    | .picked k => .picked (x == 0 && y == 0) k
  | ⟨1, _⟩ =>
    match p1 with
    | .counting => .count (y != 0)
    | .ready | .picked _ => .done
  | ⟨2, _⟩ =>
    match p2 with
    | .counting => .count
    | .ready => .ready
    | .picked k => .picked k
  | ⟨3, _⟩ =>
    match p2 with
    | .counting => .count
    | .ready | .picked _ => .done
  | ⟨4, _⟩ => if bx then .odd else .even
  | ⟨5, _⟩ => if by_ then .odd else .even

/-- Second-copy `x`-prefix seen by `X₂` at count `x₂`: `1` for `0`, `(c · a)^{x'} · c`
for `x' + 1`. -/
def xTrace2 {m : ℕ} : ℕ → FinTrace (gridAlpha m)
  | 0 => 1
  | x + 1 => xPart x true

/-- Second-copy `y`-prefix seen by `Y₂` at count `y₂`: `1` for `0`, `(d · b)^{y'} · d`
for `y' + 1`. -/
def yTrace2 {m : ℕ} : ℕ → FinTrace (gridAlpha m)
  | 0 => 1
  | y + 1 => yPart y true

/-- Causal view of `X₁` when ready to choose a tile at grid coordinates `(x, y)`. -/
def gridView1 {m : ℕ} (x y : ℕ) : FinTrace (gridAlpha m) :=
  xPart x false * yPart y false * FinTrace.of .sync1

/-- Causal view of `X₂` when ready to choose a tile at grid coordinates `(x₂, y₂)`. -/
def gridView2 {m : ℕ} (x₂ y₂ : ℕ) : FinTrace (gridAlpha m) :=
  xTrace2 x₂ * yTrace2 y₂ * FinTrace.of .sync2

/-! ### Projection, Commutation, and Causal View Lemmas -/

section TraceAlgebra

variable {m : ℕ}

private theorem proj_of_mem_grid {p : GridProc} {a : GridAct m}
    (h : p ∈ (gridAlpha m).loc a := by simp [gridAlpha, pX1, pY1, pX2, pY2, pRx, pRy]) :
    FinTrace.proj p (FinTrace.of (L := gridAlpha m) a) = [a] :=
  FinTrace.proj_of_mem h

private theorem proj_of_not_mem_grid {p : GridProc} {a : GridAct m}
    (h : p ∉ (gridAlpha m).loc a := by simp [gridAlpha, pX1, pY1, pX2, pY2, pRx, pRy]) :
    FinTrace.proj p (FinTrace.of (L := gridAlpha m) a) = [] :=
  FinTrace.proj_of_not_mem h

private theorem trace_comm_of_disjoint {a b : FinTrace (gridAlpha m)}
    (h : ∀ p : GridProc, FinTrace.proj p a = [] ∨ FinTrace.proj p b = []) :
    a * b = b * a := by
  rw [FinTrace.eq_iff_proj]
  intro p
  rw [FinTrace.proj_mul, FinTrace.proj_mul]
  rcases h p with ha | hb
  · rw [ha, List.nil_append, List.append_nil]
  · rw [hb, List.append_nil, List.nil_append]

/-- Alternating pair list `[x, y, x, y, ...]` of `n` pairs. -/
def altPair {α : Type*} (x y : α) : ℕ → List α
  | 0 => []
  | n + 1 => altPair x y n ++ [x, y]

private theorem count_altPair_left {α : Type*} [DecidableEq α] {x y : α} (hne : x ≠ y) (n : ℕ) :
    (altPair x y n).count x = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [altPair, List.count_append, List.count_cons, List.count_nil, ih, beq_self_eq_true,
      beq_iff_eq.not.2 hne.symm, Bool.false_eq_true, ↓reduceIte]

private theorem count_altPair_right {α : Type*} [DecidableEq α] {x y : α} (hne : x ≠ y) (n : ℕ) :
    (altPair x y n).count y = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [altPair, List.count_append, List.count_cons, List.count_nil, ih, beq_self_eq_true,
      beq_iff_eq.not.2 hne, Bool.false_eq_true, ↓reduceIte]

private theorem list_prefix_eq_of_count_right_altPair {α : Type*} [DecidableEq α]
    {x y : α} (hne : x ≠ y) (n : ℕ) {l : List α}
    (hpref : l <+: altPair x y n) (hcnt : l.count y = n) :
    l = altPair x y n := by
  obtain ⟨r, hr⟩ := hpref
  cases r with
  | nil => rw [List.append_nil] at hr; exact hr
  | cons a r' =>
    have h1 := congrArg (List.count y) hr
    rw [List.count_append, hcnt, count_altPair_right hne n] at h1
    have hzero : (a :: r').count y = 0 := by omega
    have hlast : ∀ k : ℕ, k > 0 → (altPair x y k).getLast? = some y := by
      intro k hk
      cases k with
      | zero => omega
      | succ k' => simp [altPair]
    cases n with
    | zero =>
      simp only [altPair] at hr
      cases l <;> cases hr
    | succ n' =>
      have hmem : y ∈ a :: r' := by
        have hgl := congrArg List.getLast? hr
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a r'),
          hlast (n' + 1) (Nat.succ_pos n')] at hgl
        exact List.mem_of_getLast? hgl
      have hpos := List.count_pos_iff.2 hmem
      omega

private theorem list_prefix_eq_of_count_left_altPair_snoc {α : Type*} [DecidableEq α]
    {x y : α} (hne : x ≠ y) (n : ℕ) {l : List α}
    (hpref : l <+: altPair x y n ++ [x]) (hcnt : l.count x = n + 1) :
    l = altPair x y n ++ [x] := by
  obtain ⟨r, hr⟩ := hpref
  cases r with
  | nil => rw [List.append_nil] at hr; exact hr
  | cons a r' =>
    have h1 := congrArg (List.count x) hr
    rw [List.count_append, hcnt, List.count_append, count_altPair_left hne n,
      List.count_singleton_self] at h1
    have hzero : (a :: r').count x = 0 := by omega
    have hgl := congrArg List.getLast? hr
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a r'), List.getLast?_concat] at hgl
    have hpos := List.count_pos_iff.2 (List.mem_of_getLast? hgl)
    omega

private theorem list_prefix_eq_of_mem_snoc {α : Type*} {a : α} {l₁ l₂ : List α}
    (hnot : a ∉ l₁) (hpref : l₂ <+: l₁ ++ [a]) (hmem : a ∈ l₂) :
    l₂ = l₁ ++ [a] := by
  obtain ⟨r, hr⟩ := hpref
  cases r with
  | nil => rw [List.append_nil] at hr; exact hr
  | cons b r' =>
    exfalso
    have hlen : l₂.length ≤ l₁.length := by
      have hl := congrArg List.length hr
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      omega
    have htake := congrArg (List.take l₂.length) hr
    rw [List.take_left, List.take_append_of_le_length hlen] at htake
    have hsplit := List.take_append_drop l₂.length l₁
    rw [← htake] at hsplit
    have hpref1 : l₂ <+: l₁ := ⟨l₁.drop l₂.length, hsplit⟩
    exact hnot (List.IsPrefix.subset hpref1 hmem)

theorem xPart_false_eq (x : ℕ) : xPart (m := m) x false = xPartEven x := by
  rfl

theorem xPart_true_eq (x : ℕ) :
    xPart (m := m) x true = xPart x false * FinTrace.of .actC := by
  rfl

theorem yPart_false_eq (y : ℕ) : yPart (m := m) y false = yPartEven y := by
  rfl

theorem yPart_true_eq (y : ℕ) :
    yPart (m := m) y true = yPart y false * FinTrace.of .actD := by
  rfl

theorem proj_xPart_false (x : ℕ) :
    FinTrace.proj pX1 (xPart (m := m) x false) = List.replicate x .actA ∧
    FinTrace.proj pY1 (xPart (m := m) x false) = [] ∧
    FinTrace.proj pX2 (xPart (m := m) x false) = List.replicate x .actC ∧
    FinTrace.proj pY2 (xPart (m := m) x false) = [] ∧
    FinTrace.proj pRx (xPart (m := m) x false) = altPair .actC .actA x ∧
    FinTrace.proj pRy (xPart (m := m) x false) = [] := by
  simp only [xPart_false_eq]
  induction x with
  | zero =>
    simp only [xPartEven, FinTrace.proj_one, List.replicate_zero, altPair, and_self]
  | succ x ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [xPartEven, FinTrace.proj_mul, FinTrace.proj_mul, h0, proj_of_not_mem_grid,
        proj_of_mem_grid, List.append_nil, List.replicate_succ']
    · rw [xPartEven, FinTrace.proj_mul, FinTrace.proj_mul, h1, proj_of_not_mem_grid,
        proj_of_not_mem_grid, List.append_nil, List.append_nil]
    · rw [xPartEven, FinTrace.proj_mul, FinTrace.proj_mul, h2, proj_of_mem_grid,
        proj_of_not_mem_grid, List.append_nil, List.replicate_succ']
    · rw [xPartEven, FinTrace.proj_mul, FinTrace.proj_mul, h3, proj_of_not_mem_grid,
        proj_of_not_mem_grid, List.append_nil, List.append_nil]
    · rw [xPartEven, FinTrace.proj_mul, FinTrace.proj_mul, h4, proj_of_mem_grid,
        proj_of_mem_grid, altPair, List.append_assoc, List.singleton_append]
    · rw [xPartEven, FinTrace.proj_mul, FinTrace.proj_mul, h5, proj_of_not_mem_grid,
        proj_of_not_mem_grid, List.append_nil, List.append_nil]

theorem proj_yPart_false (y : ℕ) :
    FinTrace.proj pX1 (yPart (m := m) y false) = [] ∧
    FinTrace.proj pY1 (yPart (m := m) y false) = List.replicate y .actB ∧
    FinTrace.proj pX2 (yPart (m := m) y false) = [] ∧
    FinTrace.proj pY2 (yPart (m := m) y false) = List.replicate y .actD ∧
    FinTrace.proj pRx (yPart (m := m) y false) = [] ∧
    FinTrace.proj pRy (yPart (m := m) y false) = altPair .actD .actB y := by
  simp only [yPart_false_eq]
  induction y with
  | zero =>
    simp only [yPartEven, FinTrace.proj_one, List.replicate_zero, altPair, and_self]
  | succ y ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [yPartEven, FinTrace.proj_mul, FinTrace.proj_mul, h0, proj_of_not_mem_grid,
        proj_of_not_mem_grid, List.append_nil, List.append_nil]
    · rw [yPartEven, FinTrace.proj_mul, FinTrace.proj_mul, h1, proj_of_not_mem_grid,
        proj_of_mem_grid, List.append_nil, List.replicate_succ']
    · rw [yPartEven, FinTrace.proj_mul, FinTrace.proj_mul, h2, proj_of_not_mem_grid,
        proj_of_not_mem_grid, List.append_nil, List.append_nil]
    · rw [yPartEven, FinTrace.proj_mul, FinTrace.proj_mul, h3, proj_of_mem_grid,
        proj_of_not_mem_grid, List.append_nil, List.replicate_succ']
    · rw [yPartEven, FinTrace.proj_mul, FinTrace.proj_mul, h4, proj_of_not_mem_grid,
        proj_of_not_mem_grid, List.append_nil, List.append_nil]
    · rw [yPartEven, FinTrace.proj_mul, FinTrace.proj_mul, h5, proj_of_mem_grid,
        proj_of_mem_grid, altPair, List.append_assoc, List.singleton_append]

theorem proj_xPart_other (x : ℕ) (bx : Bool) :
    FinTrace.proj pY1 (xPart (m := m) x bx) = [] ∧
    FinTrace.proj pY2 (xPart (m := m) x bx) = [] ∧
    FinTrace.proj pRy (xPart (m := m) x bx) = [] := by
  cases bx with
  | false =>
    obtain ⟨_, h1, _, h3, _, h5⟩ := proj_xPart_false (m := m) x
    exact ⟨h1, h3, h5⟩
  | true =>
    rw [xPart_true_eq]
    obtain ⟨_, h1, _, h3, _, h5⟩ := proj_xPart_false (m := m) x
    refine ⟨?_, ?_, ?_⟩
    · rw [FinTrace.proj_mul, h1, proj_of_not_mem_grid]; rfl
    · rw [FinTrace.proj_mul, h3, proj_of_not_mem_grid]; rfl
    · rw [FinTrace.proj_mul, h5, proj_of_not_mem_grid]; rfl

theorem proj_yPart_other (y : ℕ) (by_ : Bool) :
    FinTrace.proj pX1 (yPart (m := m) y by_) = [] ∧
    FinTrace.proj pX2 (yPart (m := m) y by_) = [] ∧
    FinTrace.proj pRx (yPart (m := m) y by_) = [] := by
  cases by_ with
  | false =>
    obtain ⟨h0, _, h2, _, h4, _⟩ := proj_yPart_false (m := m) y
    exact ⟨h0, h2, h4⟩
  | true =>
    rw [yPart_true_eq]
    obtain ⟨h0, _, h2, _, h4, _⟩ := proj_yPart_false (m := m) y
    refine ⟨?_, ?_, ?_⟩
    · rw [FinTrace.proj_mul, h0, proj_of_not_mem_grid]; rfl
    · rw [FinTrace.proj_mul, h2, proj_of_not_mem_grid]; rfl
    · rw [FinTrace.proj_mul, h4, proj_of_not_mem_grid]; rfl

theorem proj_p1Part_other (p1 : GridPhase1 m) :
    FinTrace.proj pX2 (p1Part p1) = [] ∧
    FinTrace.proj pY2 (p1Part p1) = [] ∧
    FinTrace.proj pRx (p1Part p1) = [] ∧
    FinTrace.proj pRy (p1Part p1) = [] := by
  cases p1 with
  | counting => simp [p1Part]
  | ready =>
    exact ⟨proj_of_not_mem_grid, proj_of_not_mem_grid, proj_of_not_mem_grid, proj_of_not_mem_grid⟩
  | picked k =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      rw [p1Part, FinTrace.proj_mul, proj_of_not_mem_grid, proj_of_not_mem_grid] <;> rfl

theorem proj_p2Part_other (p2 : GridPhase2 m) :
    FinTrace.proj pX1 (p2Part p2) = [] ∧
    FinTrace.proj pY1 (p2Part p2) = [] ∧
    FinTrace.proj pRx (p2Part p2) = [] ∧
    FinTrace.proj pRy (p2Part p2) = [] := by
  cases p2 with
  | counting => simp [p2Part]
  | ready =>
    exact ⟨proj_of_not_mem_grid, proj_of_not_mem_grid, proj_of_not_mem_grid, proj_of_not_mem_grid⟩
  | picked k =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      rw [p2Part, FinTrace.proj_mul, proj_of_not_mem_grid, proj_of_not_mem_grid] <;> rfl

private theorem comm_yPart_of_act (y : ℕ) (by_ : Bool) (a : GridAct m)
    (h1 : pY1 ∉ (gridAlpha m).loc a) (h3 : pY2 ∉ (gridAlpha m).loc a)
    (h5 : pRy ∉ (gridAlpha m).loc a) :
    yPart (m := m) y by_ * FinTrace.of a = FinTrace.of a * yPart y by_ := by
  apply trace_comm_of_disjoint; intro ⟨p, hp⟩
  obtain ⟨h0, h2, h4⟩ := proj_yPart_other (m := m) y by_
  match p, hp with
  | 0, _ => exact Or.inl h0 | 1, _ => exact Or.inr (FinTrace.proj_of_not_mem h1)
  | 2, _ => exact Or.inl h2 | 3, _ => exact Or.inr (FinTrace.proj_of_not_mem h3)
  | 4, _ => exact Or.inl h4 | 5, _ => exact Or.inr (FinTrace.proj_of_not_mem h5)

private theorem comm_p1Part_of_act (p1 : GridPhase1 m) (a : GridAct m)
    (h0 : pX1 ∉ (gridAlpha m).loc a) (h1 : pY1 ∉ (gridAlpha m).loc a) :
    p1Part p1 * FinTrace.of a = FinTrace.of a * p1Part p1 := by
  apply trace_comm_of_disjoint; intro ⟨p, hp⟩
  obtain ⟨h2, h3, h4, h5⟩ := proj_p1Part_other p1
  match p, hp with
  | 0, _ => exact Or.inr (FinTrace.proj_of_not_mem h0)
  | 1, _ => exact Or.inr (FinTrace.proj_of_not_mem h1)
  | 2, _ => exact Or.inl h2 | 3, _ => exact Or.inl h3
  | 4, _ => exact Or.inl h4 | 5, _ => exact Or.inl h5

private theorem comm_p2Part_of_act (p2 : GridPhase2 m) (a : GridAct m)
    (h2 : pX2 ∉ (gridAlpha m).loc a) (h3 : pY2 ∉ (gridAlpha m).loc a) :
    p2Part p2 * FinTrace.of a = FinTrace.of a * p2Part p2 := by
  apply trace_comm_of_disjoint; intro ⟨p, hp⟩
  obtain ⟨h0, h1, h4, h5⟩ := proj_p2Part_other p2
  match p, hp with
  | 0, _ => exact Or.inl h0 | 1, _ => exact Or.inl h1
  | 2, _ => exact Or.inr (FinTrace.proj_of_not_mem h2)
  | 3, _ => exact Or.inr (FinTrace.proj_of_not_mem h3)
  | 4, _ => exact Or.inl h4 | 5, _ => exact Or.inl h5

private theorem comm_yPart_of_actC (y : ℕ) (by_ : Bool) :
    yPart (m := m) y by_ * FinTrace.of .actC = FinTrace.of .actC * yPart y by_ :=
  comm_yPart_of_act y by_ .actC (by simp [gridAlpha, pY1, pX2, pRx])
    (by simp [gridAlpha, pY2, pX2, pRx]) (by simp [gridAlpha, pRy, pX2, pRx])

private theorem comm_yPart_of_actA (y : ℕ) (by_ : Bool) :
    yPart (m := m) y by_ * FinTrace.of .actA = FinTrace.of .actA * yPart y by_ :=
  comm_yPart_of_act y by_ .actA (by simp [gridAlpha, pY1, pX1, pRx])
    (by simp [gridAlpha, pY2, pX1, pRx]) (by simp [gridAlpha, pRy, pX1, pRx])

private theorem comm_p1Part_of_actC (p1 : GridPhase1 m) :
    p1Part p1 * FinTrace.of .actC = FinTrace.of .actC * p1Part p1 :=
  comm_p1Part_of_act p1 .actC (by simp [gridAlpha, pX1, pX2, pRx])
    (by simp [gridAlpha, pY1, pX2, pRx])

private theorem comm_p1Part_of_actD (p1 : GridPhase1 m) :
    p1Part p1 * FinTrace.of .actD = FinTrace.of .actD * p1Part p1 :=
  comm_p1Part_of_act p1 .actD (by simp [gridAlpha, pX1, pY2, pRy])
    (by simp [gridAlpha, pY1, pY2, pRy])

private theorem comm_p2Part_of_actA (p2 : GridPhase2 m) :
    p2Part p2 * FinTrace.of .actA = FinTrace.of .actA * p2Part p2 :=
  comm_p2Part_of_act p2 .actA (by simp [gridAlpha, pX2, pX1, pRx])
    (by simp [gridAlpha, pY2, pX1, pRx])

private theorem comm_p2Part_of_actB (p2 : GridPhase2 m) :
    p2Part p2 * FinTrace.of .actB = FinTrace.of .actB * p2Part p2 :=
  comm_p2Part_of_act p2 .actB (by simp [gridAlpha, pX2, pY1, pRy])
    (by simp [gridAlpha, pY2, pY1, pRy])

private theorem comm_p2Part_of_sync1 (p2 : GridPhase2 m) :
    p2Part p2 * FinTrace.of .sync1 = FinTrace.of .sync1 * p2Part p2 :=
  comm_p2Part_of_act p2 .sync1 (by simp [gridAlpha, pX2, pX1, pY1])
    (by simp [gridAlpha, pY2, pX1, pY1])

private theorem comm_p2Part_of_pick1 (p2 : GridPhase2 m) (k : Fin m) :
    p2Part p2 * FinTrace.of (.pick1 k) = FinTrace.of (.pick1 k) * p2Part p2 :=
  comm_p2Part_of_act p2 (.pick1 k) (by simp [gridAlpha, pX2, pX1])
    (by simp [gridAlpha, pY2, pX1])

private theorem comm_p1Part_of_sync2 (p1 : GridPhase1 m) :
    p1Part p1 * FinTrace.of .sync2 = FinTrace.of .sync2 * p1Part p1 :=
  comm_p1Part_of_act p1 .sync2 (by simp [gridAlpha, pX1, pX2, pY2])
    (by simp [gridAlpha, pY1, pX2, pY2])

private theorem comm_of_actA_yTrace2 (y₂ : ℕ) :
    FinTrace.of (L := gridAlpha m) .actA * yTrace2 y₂ = yTrace2 y₂ * FinTrace.of .actA := by
  cases y₂ with
  | zero => rw [yTrace2, mul_one, one_mul]
  | succ y' => exact (comm_yPart_of_actA y' true).symm

private theorem comm_of_actA_of_sync2 :
    FinTrace.of (L := gridAlpha m) .actA * FinTrace.of .sync2 =
      FinTrace.of .sync2 * FinTrace.of .actA := by
  apply trace_comm_of_disjoint
  intro ⟨p, hp⟩
  match p, hp with
  | 0, _ => exact Or.inr proj_of_not_mem_grid
  | 1, _ => exact Or.inl proj_of_not_mem_grid
  | 2, _ => exact Or.inl proj_of_not_mem_grid
  | 3, _ => exact Or.inl proj_of_not_mem_grid
  | 4, _ => exact Or.inr proj_of_not_mem_grid
  | 5, _ => exact Or.inl proj_of_not_mem_grid

private theorem comm_of_actB_of_sync2 :
    FinTrace.of (L := gridAlpha m) .actB * FinTrace.of .sync2 =
      FinTrace.of .sync2 * FinTrace.of .actB := by
  apply trace_comm_of_disjoint
  intro ⟨p, hp⟩
  match p, hp with
  | 0, _ => exact Or.inl proj_of_not_mem_grid
  | 1, _ => exact Or.inr proj_of_not_mem_grid
  | 2, _ => exact Or.inl proj_of_not_mem_grid
  | 3, _ => exact Or.inl proj_of_not_mem_grid
  | 4, _ => exact Or.inl proj_of_not_mem_grid
  | 5, _ => exact Or.inr proj_of_not_mem_grid

private theorem prefix_replicate_eq_of_count {α : Type*} [DecidableEq α] {a : α} {n : ℕ}
    {l : List α} (hpref : l <+: List.replicate n a) (hcnt : l.count a = n) :
    l = List.replicate n a := by
  obtain ⟨s, hs⟩ := hpref
  have hlen : l.length ≥ n := hcnt ▸ List.count_le_length
  have hl := congrArg List.length hs
  rw [List.length_append, List.length_replicate] at hl
  have hs_nil : s = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hs_nil, List.append_nil] at hs
  exact hs

/-- Exact computation of `↓^{X₁}(gridCanonTrace x bx y by_ .ready p2) = gridView1 x y`. -/
theorem view_pX1_canonTrace_ready (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool) (p2 : GridPhase2 m) :
    (gridCanonTrace x bx y by_ .ready p2).view {pX1} = gridView1 x y := by
  have hcommC_s1 :
      FinTrace.of (L := gridAlpha m) .actC * FinTrace.of .sync1 =
        FinTrace.of .sync1 * FinTrace.of .actC := by
    have h := comm_p1Part_of_actC (m := m) .ready
    rw [p1Part] at h
    exact h.symm
  have hcommD_s1 :
      FinTrace.of (L := gridAlpha m) .actD * FinTrace.of .sync1 =
        FinTrace.of .sync1 * FinTrace.of .actD := by
    have h := comm_p1Part_of_actD (m := m) .ready
    rw [p1Part] at h
    exact h.symm
  have hfactor : gridCanonTrace x bx y by_ .ready p2 =
      gridView1 x y *
        ((if bx then FinTrace.of .actC else 1) *
         (if by_ then FinTrace.of .actD else 1) * p2Part p2) := by
    rw [gridCanonTrace, gridView1, p1Part]
    cases bx <;> cases by_
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul]
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, yPart_true_eq]
      calc
        xPart x false * (yPart y false * FinTrace.of .actD) * FinTrace.of .sync1 * p2Part p2
            = xPart x false * yPart y false * (FinTrace.of .actD * FinTrace.of .sync1) *
                p2Part p2 := by simp only [mul_assoc]
        _ = xPart x false * yPart y false * (FinTrace.of .sync1 * FinTrace.of .actD) *
              p2Part p2 := by rw [hcommD_s1]
        _ = xPart x false * yPart y false * FinTrace.of .sync1 *
              (FinTrace.of .actD * p2Part p2) := by simp only [mul_assoc]
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, xPart_true_eq]
      calc
        xPart x false * FinTrace.of .actC * yPart y false * FinTrace.of .sync1 * p2Part p2
            = xPart x false * (FinTrace.of .actC * yPart y false) * FinTrace.of .sync1 *
                p2Part p2 := by simp only [mul_assoc]
        _ = xPart x false * (yPart y false * FinTrace.of .actC) * FinTrace.of .sync1 *
              p2Part p2 := by rw [comm_yPart_of_actC]
        _ = xPart x false * yPart y false * (FinTrace.of .actC * FinTrace.of .sync1) *
              p2Part p2 := by simp only [mul_assoc]
        _ = xPart x false * yPart y false * (FinTrace.of .sync1 * FinTrace.of .actC) *
              p2Part p2 := by rw [hcommC_s1]
        _ = xPart x false * yPart y false * FinTrace.of .sync1 *
              (FinTrace.of .actC * p2Part p2) := by simp only [mul_assoc]
    · simp only [↓reduceIte, xPart_true_eq, yPart_true_eq]
      calc
        xPart x false * FinTrace.of .actC * (yPart y false * FinTrace.of .actD) *
              FinTrace.of .sync1 * p2Part p2
            = xPart x false * (FinTrace.of .actC * yPart y false) * FinTrace.of .actD *
                FinTrace.of .sync1 * p2Part p2 := by simp only [mul_assoc]
        _ = xPart x false * (yPart y false * FinTrace.of .actC) * FinTrace.of .actD *
              FinTrace.of .sync1 * p2Part p2 := by rw [comm_yPart_of_actC]
        _ = xPart x false * yPart y false * FinTrace.of .actC *
              (FinTrace.of .actD * FinTrace.of .sync1) * p2Part p2 := by simp only [mul_assoc]
        _ = xPart x false * yPart y false * FinTrace.of .actC *
              (FinTrace.of .sync1 * FinTrace.of .actD) * p2Part p2 := by rw [hcommD_s1]
        _ = xPart x false * yPart y false * (FinTrace.of .actC * FinTrace.of .sync1) *
              FinTrace.of .actD * p2Part p2 := by simp only [mul_assoc]
        _ = xPart x false * yPart y false * (FinTrace.of .sync1 * FinTrace.of .actC) *
              FinTrace.of .actD * p2Part p2 := by rw [hcommC_s1]
        _ = xPart x false * yPart y false * FinTrace.of .sync1 *
              (FinTrace.of .actC * FinTrace.of .actD * p2Part p2) := by simp only [mul_assoc]
  rw [hfactor, FinTrace.view_mul_of_disjoint]
  · obtain ⟨r, hr, hr_pX1⟩ := FinTrace.exists_mul_disjoint_of_view {pX1} (gridView1 (m := m) x y)
    have hrx1 : FinTrace.proj pX1 r = [] := hr_pX1 pX1 (Set.mem_singleton pX1)
    set v := (gridView1 (m := m) x y).view {pX1}
    have hpx_u : FinTrace.proj pX1 (gridView1 (m := m) x y) =
        List.replicate x .actA ++ [.sync1] := by
      rw [gridView1, FinTrace.proj_mul, FinTrace.proj_mul, (proj_xPart_false x).1,
        (proj_yPart_false y).1, List.append_nil, proj_of_mem_grid]
    have hpy_u : FinTrace.proj pY1 (gridView1 (m := m) x y) =
        List.replicate y .actB ++ [.sync1] := by
      rw [gridView1, FinTrace.proj_mul, FinTrace.proj_mul, (proj_xPart_false x).2.1,
        (proj_yPart_false y).2.1, List.nil_append, proj_of_mem_grid]
    have hpx2_u : FinTrace.proj pX2 (gridView1 (m := m) x y) = List.replicate x .actC := by
      rw [gridView1, FinTrace.proj_mul, FinTrace.proj_mul, (proj_xPart_false x).2.2.1,
        (proj_yPart_false y).2.2.1, List.append_nil, proj_of_not_mem_grid, List.append_nil]
    have hpy2_u : FinTrace.proj pY2 (gridView1 (m := m) x y) = List.replicate y .actD := by
      rw [gridView1, FinTrace.proj_mul, FinTrace.proj_mul, (proj_xPart_false x).2.2.2.1,
        (proj_yPart_false y).2.2.2.1, List.nil_append, proj_of_not_mem_grid, List.append_nil]
    have hprx_u : FinTrace.proj pRx (gridView1 (m := m) x y) = altPair .actC .actA x := by
      rw [gridView1, FinTrace.proj_mul, FinTrace.proj_mul, (proj_xPart_false x).2.2.2.2.1,
        (proj_yPart_false y).2.2.2.2.1, List.append_nil, proj_of_not_mem_grid, List.append_nil]
    have hpry_u : FinTrace.proj pRy (gridView1 (m := m) x y) = altPair .actD .actB y := by
      rw [gridView1, FinTrace.proj_mul, FinTrace.proj_mul, (proj_xPart_false x).2.2.2.2.2,
        (proj_yPart_false y).2.2.2.2.2, List.nil_append, proj_of_not_mem_grid, List.append_nil]
    have hv_pX1 : FinTrace.proj pX1 v = List.replicate x .actA ++ [.sync1] := by
      have h := congrArg (FinTrace.proj pX1) hr
      rw [FinTrace.proj_mul, hrx1, List.append_nil, hpx_u] at h
      exact h
    have hcnt_a : v.count .actA = x := by
      rw [← count_proj_eq_count (p := pX1) (by simp [gridAlpha]) v, hv_pX1, List.count_append,
        List.count_replicate_self]
      simp
    have hcnt_sync1 : v.count .sync1 = 1 := by
      rw [← count_proj_eq_count (p := pX1) (by simp [gridAlpha]) v, hv_pX1, List.count_append,
        List.count_singleton_self]
      have h0 : (List.replicate x (GridAct.actA (m := m))).count .sync1 = 0 :=
        List.count_eq_zero.2 fun h => by cases (List.mem_replicate.1 h).2
      omega
    have hv_pY1 : FinTrace.proj pY1 v = List.replicate y .actB ++ [.sync1] := by
      have hpref : FinTrace.proj pY1 v <+: List.replicate y .actB ++ [.sync1] :=
        ⟨FinTrace.proj pY1 r, by rw [← FinTrace.proj_mul, hr, hpy_u]⟩
      have hmem : GridAct.sync1 ∈ FinTrace.proj pY1 v := by
        rw [← List.count_pos_iff, count_proj_eq_count (p := pY1) (by simp [gridAlpha]) v,
          hcnt_sync1]
        omega
      have hnot : GridAct.sync1 ∉ List.replicate y (GridAct.actB (m := m)) := fun h => by
        cases (List.mem_replicate.1 h).2
      exact list_prefix_eq_of_mem_snoc hnot hpref hmem
    have hcnt_b : v.count .actB = y := by
      rw [← count_proj_eq_count (p := pY1) (by simp [gridAlpha]) v, hv_pY1, List.count_append,
        List.count_replicate_self]
      simp
    have hv_pRx : FinTrace.proj pRx v = altPair .actC .actA x := by
      have hpref : FinTrace.proj pRx v <+: altPair .actC .actA x :=
        ⟨FinTrace.proj pRx r, by rw [← FinTrace.proj_mul, hr, hprx_u]⟩
      have hcnt : (FinTrace.proj pRx v).count .actA = x := by
        rw [count_proj_eq_count (p := pRx) (by simp [gridAlpha]) v, hcnt_a]
      exact list_prefix_eq_of_count_right_altPair (by simp) x hpref hcnt
    have hcnt_c : v.count .actC = x := by
      rw [← count_proj_eq_count (p := pRx) (by simp [gridAlpha]) v, hv_pRx,
        count_altPair_left (by simp) x]
    have hv_pX2 : FinTrace.proj pX2 v = List.replicate x .actC :=
      prefix_replicate_eq_of_count ⟨FinTrace.proj pX2 r, by rw [← FinTrace.proj_mul, hr, hpx2_u]⟩
        (by rw [count_proj_eq_count (p := pX2) (by simp [gridAlpha]) v, hcnt_c])
    have hv_pRy : FinTrace.proj pRy v = altPair .actD .actB y := by
      have hpref : FinTrace.proj pRy v <+: altPair .actD .actB y :=
        ⟨FinTrace.proj pRy r, by rw [← FinTrace.proj_mul, hr, hpry_u]⟩
      have hcnt : (FinTrace.proj pRy v).count .actB = y := by
        rw [count_proj_eq_count (p := pRy) (by simp [gridAlpha]) v, hcnt_b]
      exact list_prefix_eq_of_count_right_altPair (by simp) y hpref hcnt
    have hcnt_d : v.count .actD = y := by
      rw [← count_proj_eq_count (p := pRy) (by simp [gridAlpha]) v, hv_pRy,
        count_altPair_left (by simp) y]
    have hv_pY2 : FinTrace.proj pY2 v = List.replicate y .actD :=
      prefix_replicate_eq_of_count ⟨FinTrace.proj pY2 r, by rw [← FinTrace.proj_mul, hr, hpy2_u]⟩
        (by rw [count_proj_eq_count (p := pY2) (by simp [gridAlpha]) v, hcnt_d])
    rw [FinTrace.eq_iff_proj]
    intro ⟨p, hp⟩
    match p, hp with
    | 0, _ => exact hv_pX1.trans hpx_u.symm
    | 1, _ => exact hv_pY1.trans hpy_u.symm
    | 2, _ => exact hv_pX2.trans hpx2_u.symm
    | 3, _ => exact hv_pY2.trans hpy2_u.symm
    | 4, _ => exact hv_pRx.trans hprx_u.symm
    | 5, _ => exact hv_pRy.trans hpry_u.symm
  · intro p hp
    rw [Set.mem_singleton_iff.1 hp, FinTrace.proj_mul, FinTrace.proj_mul, (proj_p2Part_other p2).1,
      List.append_nil]
    cases bx <;> cases by_
    · simp only [Bool.false_eq_true, ↓reduceIte, FinTrace.proj_one, List.append_nil]
    · simp only [Bool.false_eq_true, ↓reduceIte, FinTrace.proj_one, List.nil_append]
      exact proj_of_not_mem_grid
    · simp only [Bool.false_eq_true, ↓reduceIte, FinTrace.proj_one, List.append_nil]
      exact proj_of_not_mem_grid
    · simp only [↓reduceIte]
      rw [proj_of_not_mem_grid, proj_of_not_mem_grid]; rfl

private theorem xPart_eq_xTrace2_mul (x : ℕ) (bx : Bool) :
    xPart (m := m) x bx =
      xTrace2 (x + bx.toNat) * (if bx = false ∧ x ≠ 0 then FinTrace.of .actA else 1) := by
  cases bx with
  | true =>
    simp only [Bool.toNat_true, Bool.true_eq_false, false_and, ↓reduceIte, mul_one, xTrace2]
  | false =>
    cases x with
    | zero =>
      simp only [Bool.toNat_false, Nat.add_zero, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
        mul_one, xTrace2, xPart_false_eq, xPartEven]
    | succ x' =>
      simp only [Bool.toNat_false, Nat.add_zero, ne_eq, Nat.succ_ne_zero, not_false_eq_true,
        and_self, ↓reduceIte, xTrace2, xPart_true_eq, xPart_false_eq, xPartEven]

private theorem yPart_eq_yTrace2_mul (y : ℕ) (by_ : Bool) :
    yPart (m := m) y by_ =
      yTrace2 (y + by_.toNat) * (if by_ = false ∧ y ≠ 0 then FinTrace.of .actB else 1) := by
  cases by_ with
  | true =>
    simp only [Bool.toNat_true, Bool.true_eq_false, false_and, ↓reduceIte, mul_one, yTrace2]
  | false =>
    cases y with
    | zero =>
      simp only [Bool.toNat_false, Nat.add_zero, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
        mul_one, yTrace2, yPart_false_eq, yPartEven]
    | succ y' =>
      simp only [Bool.toNat_false, Nat.add_zero, ne_eq, Nat.succ_ne_zero, not_false_eq_true,
        and_self, ↓reduceIte, yTrace2, yPart_true_eq, yPart_false_eq, yPartEven]

/-- Exact computation of `↓^{X₂}(gridCanonTrace x bx y by_ p1 .ready)`. -/
theorem view_pX2_canonTrace_ready (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool) (p1 : GridPhase1 m) :
    (gridCanonTrace x bx y by_ p1 .ready).view {pX2} =
      gridView2 (x + bx.toNat) (y + by_.toNat) := by
  set x₂ := x + bx.toNat
  set y₂ := y + by_.toNat
  let tailA : FinTrace (gridAlpha m) := if bx = false ∧ x ≠ 0 then FinTrace.of .actA else 1
  let tailB : FinTrace (gridAlpha m) := if by_ = false ∧ y ≠ 0 then FinTrace.of .actB else 1
  have hcommA_y2 : tailA * yTrace2 y₂ = yTrace2 y₂ * tailA := by
    by_cases h : bx = false ∧ x ≠ 0
    · have hta : tailA = FinTrace.of .actA := by simp [tailA, h]
      rw [hta]; exact comm_of_actA_yTrace2 y₂
    · have hta : tailA = 1 := by simp [tailA, h]
      rw [hta, one_mul, mul_one]
  have hcommA_s2 : tailA * FinTrace.of .sync2 = FinTrace.of .sync2 * tailA := by
    by_cases h : bx = false ∧ x ≠ 0
    · have hta : tailA = FinTrace.of .actA := by simp [tailA, h]
      rw [hta]; exact comm_of_actA_of_sync2
    · have hta : tailA = 1 := by simp [tailA, h]
      rw [hta, one_mul, mul_one]
  have hcommB_s2 : tailB * FinTrace.of .sync2 = FinTrace.of .sync2 * tailB := by
    by_cases h : by_ = false ∧ y ≠ 0
    · have htb : tailB = FinTrace.of .actB := by simp [tailB, h]
      rw [htb]; exact comm_of_actB_of_sync2
    · have htb : tailB = 1 := by simp [tailB, h]
      rw [htb, one_mul, mul_one]
  have hfactor : gridCanonTrace x bx y by_ p1 .ready =
      gridView2 x₂ y₂ * (tailA * tailB * p1Part p1) := by
    rw [gridCanonTrace, gridView2, p2Part, xPart_eq_xTrace2_mul, yPart_eq_yTrace2_mul]
    calc
      xTrace2 x₂ * tailA * (yTrace2 y₂ * tailB) * p1Part p1 * FinTrace.of .sync2
          = xTrace2 x₂ * (tailA * yTrace2 y₂) * tailB * (p1Part p1 * FinTrace.of .sync2) := by
            simp only [mul_assoc]
      _ = xTrace2 x₂ * (yTrace2 y₂ * tailA) * tailB * (FinTrace.of .sync2 * p1Part p1) := by
            rw [hcommA_y2, comm_p1Part_of_sync2]
      _ = xTrace2 x₂ * yTrace2 y₂ * tailA * (tailB * FinTrace.of .sync2) * p1Part p1 := by
            simp only [mul_assoc]
      _ = xTrace2 x₂ * yTrace2 y₂ * tailA * (FinTrace.of .sync2 * tailB) * p1Part p1 := by
            rw [hcommB_s2]
      _ = xTrace2 x₂ * yTrace2 y₂ * (tailA * FinTrace.of .sync2) * tailB * p1Part p1 := by
            simp only [mul_assoc]
      _ = xTrace2 x₂ * yTrace2 y₂ * (FinTrace.of .sync2 * tailA) * tailB * p1Part p1 := by
            rw [hcommA_s2]
      _ = xTrace2 x₂ * yTrace2 y₂ * FinTrace.of .sync2 * (tailA * tailB * p1Part p1) := by
            simp only [mul_assoc]
  rw [hfactor, FinTrace.view_mul_of_disjoint]
  · obtain ⟨r, hr, hr_pX2⟩ := FinTrace.exists_mul_disjoint_of_view {pX2} (gridView2 (m := m) x₂ y₂)
    have hrx2 : FinTrace.proj pX2 r = [] := hr_pX2 pX2 (Set.mem_singleton pX2)
    set v := (gridView2 (m := m) x₂ y₂).view {pX2}
    have hxt2_proj : ∀ k : ℕ,
        FinTrace.proj pX2 (xTrace2 (m := m) k) = List.replicate k .actC ∧
        FinTrace.proj pY2 (xTrace2 (m := m) k) = [] ∧
        FinTrace.proj pY1 (xTrace2 (m := m) k) = [] ∧
        FinTrace.proj pRy (xTrace2 (m := m) k) = [] := by
      intro k
      cases k with
      | zero => simp [xTrace2]
      | succ k' =>
        rw [xTrace2, xPart_true_eq]
        obtain ⟨_, h1, h2, h3, _, h5⟩ := proj_xPart_false (m := m) k'
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [FinTrace.proj_mul, h2, proj_of_mem_grid, List.replicate_succ']
        · rw [FinTrace.proj_mul, h3, proj_of_not_mem_grid]; rfl
        · rw [FinTrace.proj_mul, h1, proj_of_not_mem_grid]; rfl
        · rw [FinTrace.proj_mul, h5, proj_of_not_mem_grid]; rfl
    have hyt2_proj : ∀ k : ℕ,
        FinTrace.proj pY2 (yTrace2 (m := m) k) = List.replicate k .actD ∧
        FinTrace.proj pX2 (yTrace2 (m := m) k) = [] ∧
        FinTrace.proj pX1 (yTrace2 (m := m) k) = [] ∧
        FinTrace.proj pRx (yTrace2 (m := m) k) = [] := by
      intro k
      cases k with
      | zero => simp [yTrace2]
      | succ k' =>
        rw [yTrace2, yPart_true_eq]
        obtain ⟨h0, _, h2, h3, h4, _⟩ := proj_yPart_false (m := m) k'
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [FinTrace.proj_mul, h3, proj_of_mem_grid, List.replicate_succ']
        · rw [FinTrace.proj_mul, h2, proj_of_not_mem_grid]; rfl
        · rw [FinTrace.proj_mul, h0, proj_of_not_mem_grid]; rfl
        · rw [FinTrace.proj_mul, h4, proj_of_not_mem_grid]; rfl
    have hpx2_u : FinTrace.proj pX2 (gridView2 (m := m) x₂ y₂) =
        List.replicate x₂ .actC ++ [.sync2] := by
      rw [gridView2, FinTrace.proj_mul, FinTrace.proj_mul, (hxt2_proj x₂).1, (hyt2_proj y₂).2.1,
        List.append_nil, proj_of_mem_grid]
    have hpy2_u : FinTrace.proj pY2 (gridView2 (m := m) x₂ y₂) =
        List.replicate y₂ .actD ++ [.sync2] := by
      rw [gridView2, FinTrace.proj_mul, FinTrace.proj_mul, (hxt2_proj x₂).2.1, (hyt2_proj y₂).1,
        List.nil_append, proj_of_mem_grid]
    have hv_pX2 : FinTrace.proj pX2 v = List.replicate x₂ .actC ++ [.sync2] := by
      have h := congrArg (FinTrace.proj pX2) hr
      rw [FinTrace.proj_mul, hrx2, List.append_nil, hpx2_u] at h
      exact h
    have hcnt_c : v.count .actC = x₂ := by
      rw [← count_proj_eq_count (p := pX2) (by simp [gridAlpha]) v, hv_pX2, List.count_append,
        List.count_replicate_self]
      simp
    have hcnt_sync2 : v.count .sync2 = 1 := by
      rw [← count_proj_eq_count (p := pX2) (by simp [gridAlpha]) v, hv_pX2, List.count_append,
        List.count_singleton_self]
      have h0 : (List.replicate x₂ (GridAct.actC (m := m))).count .sync2 = 0 :=
        List.count_eq_zero.2 fun h => by cases (List.mem_replicate.1 h).2
      omega
    have hv_pY2 : FinTrace.proj pY2 v = List.replicate y₂ .actD ++ [.sync2] := by
      have hpref : FinTrace.proj pY2 v <+: List.replicate y₂ .actD ++ [.sync2] :=
        ⟨FinTrace.proj pY2 r, by rw [← FinTrace.proj_mul, hr, hpy2_u]⟩
      have hmem : GridAct.sync2 ∈ FinTrace.proj pY2 v := by
        rw [← List.count_pos_iff, count_proj_eq_count (p := pY2) (by simp [gridAlpha]) v,
          hcnt_sync2]
        omega
      have hnot : GridAct.sync2 ∉ List.replicate y₂ (GridAct.actD (m := m)) := fun h => by
        cases (List.mem_replicate.1 h).2
      exact list_prefix_eq_of_mem_snoc hnot hpref hmem
    have hcnt_d : v.count .actD = y₂ := by
      rw [← count_proj_eq_count (p := pY2) (by simp [gridAlpha]) v, hv_pY2, List.count_append,
        List.count_replicate_self]
      simp
    have hv_pRx_pX1 :
        FinTrace.proj pRx v = FinTrace.proj pRx (gridView2 (m := m) x₂ y₂) ∧
        FinTrace.proj pX1 v = FinTrace.proj pX1 (gridView2 (m := m) x₂ y₂) := by
      cases hx2 : x₂ with
      | zero =>
        rw [hx2] at hr
        have hrx0 : FinTrace.proj pRx (gridView2 (m := m) 0 y₂) = [] := by
          rw [gridView2, xTrace2, one_mul, FinTrace.proj_mul, (hyt2_proj y₂).2.2.2,
            proj_of_not_mem_grid, List.append_nil]
        have hx10 : FinTrace.proj pX1 (gridView2 (m := m) 0 y₂) = [] := by
          rw [gridView2, xTrace2, one_mul, FinTrace.proj_mul, (hyt2_proj y₂).2.2.1,
            proj_of_not_mem_grid, List.append_nil]
        have h1 := congrArg (FinTrace.proj pRx) hr
        have h2 := congrArg (FinTrace.proj pX1) hr
        rw [FinTrace.proj_mul, hrx0] at h1
        rw [FinTrace.proj_mul, hx10] at h2
        exact ⟨(List.append_eq_nil_iff.1 h1).1.trans hrx0.symm,
          (List.append_eq_nil_iff.1 h2).1.trans hx10.symm⟩
      | succ x' =>
        rw [hx2] at hr hcnt_c
        have hprx_u : FinTrace.proj pRx (gridView2 (m := m) (x' + 1) y₂) =
            altPair .actC .actA x' ++ [.actC] := by
          rw [gridView2, xTrace2, xPart_true_eq, FinTrace.proj_mul, FinTrace.proj_mul,
            FinTrace.proj_mul, (proj_xPart_false x').2.2.2.2.1, proj_of_mem_grid,
            (hyt2_proj y₂).2.2.2, List.append_nil, proj_of_not_mem_grid, List.append_nil]
        have hpx1_u : FinTrace.proj pX1 (gridView2 (m := m) (x' + 1) y₂) =
            List.replicate x' .actA := by
          rw [gridView2, xTrace2, xPart_true_eq, FinTrace.proj_mul, FinTrace.proj_mul,
            FinTrace.proj_mul, (proj_xPart_false x').1, proj_of_not_mem_grid, List.append_nil,
            (hyt2_proj y₂).2.2.1, List.append_nil, proj_of_not_mem_grid, List.append_nil]
        have hv_rx : FinTrace.proj pRx v = altPair .actC .actA x' ++ [.actC] := by
          have hpref : FinTrace.proj pRx v <+: altPair .actC .actA x' ++ [.actC] :=
            ⟨FinTrace.proj pRx r, by rw [← FinTrace.proj_mul, hr, hprx_u]⟩
          have hc' : (FinTrace.proj pRx v).count .actC = x' + 1 := by
            rw [count_proj_eq_count (p := pRx) (by simp [gridAlpha]) v, hcnt_c]
          exact list_prefix_eq_of_count_left_altPair_snoc (by simp) x' hpref hc'
        have hcnt_a : v.count .actA = x' := by
          rw [← count_proj_eq_count (p := pRx) (by simp [gridAlpha]) v, hv_rx, List.count_append,
            count_altPair_right (by simp) x']
          simp
        have hv_x1 : FinTrace.proj pX1 v = List.replicate x' .actA :=
          prefix_replicate_eq_of_count
            ⟨FinTrace.proj pX1 r, by rw [← FinTrace.proj_mul, hr, hpx1_u]⟩
            (by rw [count_proj_eq_count (p := pX1) (by simp [gridAlpha]) v, hcnt_a])
        exact ⟨hv_rx.trans hprx_u.symm, hv_x1.trans hpx1_u.symm⟩
    have hv_pRy_pY1 :
        FinTrace.proj pRy v = FinTrace.proj pRy (gridView2 (m := m) x₂ y₂) ∧
        FinTrace.proj pY1 v = FinTrace.proj pY1 (gridView2 (m := m) x₂ y₂) := by
      cases hy2 : y₂ with
      | zero =>
        rw [hy2] at hr
        have hry0 : FinTrace.proj pRy (gridView2 (m := m) x₂ 0) = [] := by
          rw [gridView2, yTrace2, mul_one, FinTrace.proj_mul, (hxt2_proj x₂).2.2.2,
            proj_of_not_mem_grid, List.append_nil]
        have hy10 : FinTrace.proj pY1 (gridView2 (m := m) x₂ 0) = [] := by
          rw [gridView2, yTrace2, mul_one, FinTrace.proj_mul, (hxt2_proj x₂).2.2.1,
            proj_of_not_mem_grid, List.append_nil]
        have h1 := congrArg (FinTrace.proj pRy) hr
        have h2 := congrArg (FinTrace.proj pY1) hr
        rw [FinTrace.proj_mul, hry0] at h1
        rw [FinTrace.proj_mul, hy10] at h2
        exact ⟨(List.append_eq_nil_iff.1 h1).1.trans hry0.symm,
          (List.append_eq_nil_iff.1 h2).1.trans hy10.symm⟩
      | succ y' =>
        rw [hy2] at hr hcnt_d
        have hpry_u : FinTrace.proj pRy (gridView2 (m := m) x₂ (y' + 1)) =
            altPair .actD .actB y' ++ [.actD] := by
          rw [gridView2, yTrace2, yPart_true_eq, FinTrace.proj_mul, FinTrace.proj_mul,
            FinTrace.proj_mul, (hxt2_proj x₂).2.2.2, List.nil_append,
            (proj_yPart_false y').2.2.2.2.2, proj_of_mem_grid, proj_of_not_mem_grid,
            List.append_nil]
        have hpy1_u : FinTrace.proj pY1 (gridView2 (m := m) x₂ (y' + 1)) =
            List.replicate y' .actB := by
          rw [gridView2, yTrace2, yPart_true_eq, FinTrace.proj_mul, FinTrace.proj_mul,
            FinTrace.proj_mul, (hxt2_proj x₂).2.2.1, List.nil_append,
            (proj_yPart_false y').2.1, proj_of_not_mem_grid, List.append_nil,
            proj_of_not_mem_grid, List.append_nil]
        have hv_ry : FinTrace.proj pRy v = altPair .actD .actB y' ++ [.actD] := by
          have hpref : FinTrace.proj pRy v <+: altPair .actD .actB y' ++ [.actD] :=
            ⟨FinTrace.proj pRy r, by rw [← FinTrace.proj_mul, hr, hpry_u]⟩
          have hd' : (FinTrace.proj pRy v).count .actD = y' + 1 := by
            rw [count_proj_eq_count (p := pRy) (by simp [gridAlpha]) v, hcnt_d]
          exact list_prefix_eq_of_count_left_altPair_snoc (by simp) y' hpref hd'
        have hcnt_b : v.count .actB = y' := by
          rw [← count_proj_eq_count (p := pRy) (by simp [gridAlpha]) v, hv_ry, List.count_append,
            count_altPair_right (by simp) y']
          simp
        have hv_y1 : FinTrace.proj pY1 v = List.replicate y' .actB :=
          prefix_replicate_eq_of_count
            ⟨FinTrace.proj pY1 r, by rw [← FinTrace.proj_mul, hr, hpy1_u]⟩
            (by rw [count_proj_eq_count (p := pY1) (by simp [gridAlpha]) v, hcnt_b])
        exact ⟨hv_ry.trans hpry_u.symm, hv_y1.trans hpy1_u.symm⟩
    rw [FinTrace.eq_iff_proj]
    intro ⟨p, hp⟩
    match p, hp with
    | 0, _ => exact hv_pRx_pX1.2
    | 1, _ => exact hv_pRy_pY1.2
    | 2, _ => exact hv_pX2.trans hpx2_u.symm
    | 3, _ => exact hv_pY2.trans hpy2_u.symm
    | 4, _ => exact hv_pRx_pX1.1
    | 5, _ => exact hv_pRy_pY1.1
  · intro p hp
    rw [Set.mem_singleton_iff.1 hp, FinTrace.proj_mul, FinTrace.proj_mul, (proj_p1Part_other p1).1,
      List.append_nil]
    have hta : FinTrace.proj pX2 tailA = [] := by
      by_cases h : bx = false ∧ x ≠ 0
      · have heq : tailA = FinTrace.of .actA := by simp [tailA, h]
        rw [heq]; exact proj_of_not_mem_grid
      · have heq : tailA = 1 := by simp [tailA, h]
        rw [heq, FinTrace.proj_one]
    have htb : FinTrace.proj pX2 tailB = [] := by
      by_cases h : by_ = false ∧ y ≠ 0
      · have heq : tailB = FinTrace.of .actB := by simp [tailB, h]
        rw [heq]; exact proj_of_not_mem_grid
      · have heq : tailB = 1 := by simp [tailB, h]
        rw [heq, FinTrace.proj_one]
    rw [hta, htb, List.nil_append]

theorem count_actA_gridView1 (x y : ℕ) : (gridView1 (m := m) x y).count .actA = x := by
  rw [← count_proj_eq_count (p := pX1) (by simp [gridAlpha]), gridView1, FinTrace.proj_mul,
    FinTrace.proj_mul, (proj_xPart_false x).1, (proj_yPart_false y).1, List.append_nil,
    proj_of_mem_grid, List.count_append, List.count_replicate_self]
  simp

theorem count_actB_gridView1 (x y : ℕ) : (gridView1 (m := m) x y).count .actB = y := by
  rw [← count_proj_eq_count (p := pY1) (by simp [gridAlpha]), gridView1, FinTrace.proj_mul,
    FinTrace.proj_mul, (proj_xPart_false x).2.1, (proj_yPart_false y).2.1, List.nil_append,
    proj_of_mem_grid, List.count_append, List.count_replicate_self]
  simp

theorem count_actC_gridView2 (x₂ y₂ : ℕ) : (gridView2 (m := m) x₂ y₂).count .actC = x₂ := by
  have hx2 : FinTrace.proj pX2 (xTrace2 (m := m) x₂) = List.replicate x₂ .actC := by
    cases x₂ with
    | zero => simp [xTrace2]
    | succ x' =>
      rw [xTrace2, xPart_true_eq, FinTrace.proj_mul, (proj_xPart_false x').2.2.1,
        proj_of_mem_grid, List.replicate_succ']
  have hy2 : FinTrace.proj pX2 (yTrace2 (m := m) y₂) = [] := by
    cases y₂ with
    | zero => simp [yTrace2]
    | succ y' =>
      rw [yTrace2, yPart_true_eq, FinTrace.proj_mul, (proj_yPart_false y').2.2.1,
        proj_of_not_mem_grid, List.append_nil]
  rw [← count_proj_eq_count (p := pX2) (by simp [gridAlpha]), gridView2, FinTrace.proj_mul,
    FinTrace.proj_mul, hx2, hy2, List.append_nil, proj_of_mem_grid, List.count_append,
    List.count_replicate_self]
  simp

theorem count_actD_gridView2 (x₂ y₂ : ℕ) : (gridView2 (m := m) x₂ y₂).count .actD = y₂ := by
  have hx2 : FinTrace.proj pY2 (xTrace2 (m := m) x₂) = [] := by
    cases x₂ with
    | zero => simp [xTrace2]
    | succ x' =>
      rw [xTrace2, xPart_true_eq, FinTrace.proj_mul, (proj_xPart_false x').2.2.2.1,
        proj_of_not_mem_grid, List.append_nil]
  have hy2 : FinTrace.proj pY2 (yTrace2 (m := m) y₂) = List.replicate y₂ .actD := by
    cases y₂ with
    | zero => simp [yTrace2]
    | succ y' =>
      rw [yTrace2, yPart_true_eq, FinTrace.proj_mul, (proj_yPart_false y').2.2.2.1,
        proj_of_mem_grid, List.replicate_succ']
  rw [← count_proj_eq_count (p := pY2) (by simp [gridAlpha]), gridView2, FinTrace.proj_mul,
    FinTrace.proj_mul, hx2, hy2, List.nil_append, proj_of_mem_grid, List.count_append,
    List.count_replicate_self]
  simp

/-! ### Canonical Trace Multiplication Rules -/

theorem canonTrace_mul_actC (x : ℕ) (y : ℕ) (by_ : Bool) (p1 : GridPhase1 m) :
    gridCanonTrace x false y by_ p1 .counting * FinTrace.of .actC =
      gridCanonTrace x true y by_ p1 .counting := by
  rw [gridCanonTrace, gridCanonTrace, p2Part, mul_one, mul_one, xPart_true_eq]
  calc
    xPart x false * yPart y by_ * p1Part p1 * FinTrace.of .actC
        = xPart x false * yPart y by_ * (FinTrace.of .actC * p1Part p1) := by
          rw [mul_assoc, comm_p1Part_of_actC]
    _ = xPart x false * (yPart y by_ * FinTrace.of .actC) * p1Part p1 := by simp only [mul_assoc]
    _ = xPart x false * (FinTrace.of .actC * yPart y by_) * p1Part p1 := by rw [comm_yPart_of_actC]
    _ = xPart x false * FinTrace.of .actC * yPart y by_ * p1Part p1 := by simp only [mul_assoc]

theorem canonTrace_mul_actA (x : ℕ) (y : ℕ) (by_ : Bool) (p2 : GridPhase2 m) :
    gridCanonTrace x true y by_ .counting p2 * FinTrace.of .actA =
      gridCanonTrace (x + 1) false y by_ .counting p2 := by
  rw [gridCanonTrace, gridCanonTrace, p1Part, mul_one, mul_one]
  calc
    xPart x true * yPart y by_ * p2Part p2 * FinTrace.of .actA
        = xPart x true * yPart y by_ * (FinTrace.of .actA * p2Part p2) := by
          rw [mul_assoc, comm_p2Part_of_actA]
    _ = xPart x true * (yPart y by_ * FinTrace.of .actA) * p2Part p2 := by simp only [mul_assoc]
    _ = xPart x true * (FinTrace.of .actA * yPart y by_) * p2Part p2 := by rw [comm_yPart_of_actA]
    _ = xPart x true * FinTrace.of .actA * yPart y by_ * p2Part p2 := by simp only [mul_assoc]
    _ = xPart (x + 1) false * yPart y by_ * p2Part p2 := by
          rw [xPart_true_eq, xPart_false_eq, xPart_false_eq, xPartEven]

theorem canonTrace_mul_actD (x : ℕ) (bx : Bool) (y : ℕ) (p1 : GridPhase1 m) :
    gridCanonTrace x bx y false p1 .counting * FinTrace.of .actD =
      gridCanonTrace x bx y true p1 .counting := by
  rw [gridCanonTrace, gridCanonTrace, p2Part, mul_one, mul_one, yPart_true_eq]
  calc
    xPart x bx * yPart y false * p1Part p1 * FinTrace.of .actD
        = xPart x bx * yPart y false * (FinTrace.of .actD * p1Part p1) := by
          rw [mul_assoc, comm_p1Part_of_actD]
    _ = xPart x bx * (yPart y false * FinTrace.of .actD) * p1Part p1 := by simp only [mul_assoc]

theorem canonTrace_mul_actB (x : ℕ) (bx : Bool) (y : ℕ) (p2 : GridPhase2 m) :
    gridCanonTrace x bx y true .counting p2 * FinTrace.of .actB =
      gridCanonTrace x bx (y + 1) false .counting p2 := by
  rw [gridCanonTrace, gridCanonTrace, p1Part, mul_one, mul_one]
  calc
    xPart x bx * yPart y true * p2Part p2 * FinTrace.of .actB
        = xPart x bx * yPart y true * (FinTrace.of .actB * p2Part p2) := by
          rw [mul_assoc, comm_p2Part_of_actB]
    _ = xPart x bx * (yPart y true * FinTrace.of .actB) * p2Part p2 := by simp only [mul_assoc]
    _ = xPart x bx * yPart (y + 1) false * p2Part p2 := by
          rw [yPart_true_eq, yPart_false_eq, yPart_false_eq, yPartEven]

theorem canonTrace_mul_sync1 (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool) (p2 : GridPhase2 m) :
    gridCanonTrace x bx y by_ .counting p2 * FinTrace.of .sync1 =
      gridCanonTrace x bx y by_ .ready p2 := by
  rw [gridCanonTrace, gridCanonTrace, p1Part, p1Part, mul_one, mul_assoc, comm_p2Part_of_sync1,
    ← mul_assoc]

theorem canonTrace_mul_sync2 (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool) (p1 : GridPhase1 m) :
    gridCanonTrace x bx y by_ p1 .counting * FinTrace.of .sync2 =
      gridCanonTrace x bx y by_ p1 .ready := by
  rw [gridCanonTrace, gridCanonTrace, p2Part, p2Part, mul_one]

theorem canonTrace_mul_pick1 (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool)
    (p2 : GridPhase2 m) (k : Fin m) :
    gridCanonTrace x bx y by_ .ready p2 * FinTrace.of (.pick1 k) =
      gridCanonTrace x bx y by_ (.picked k) p2 := by
  rw [gridCanonTrace, gridCanonTrace, p1Part, p1Part, mul_assoc, comm_p2Part_of_pick1,
    ← mul_assoc, ← mul_assoc]

theorem canonTrace_mul_pick2 (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool)
    (p1 : GridPhase1 m) (k : Fin m) :
    gridCanonTrace x bx y by_ p1 .ready * FinTrace.of (.pick2 k) =
      gridCanonTrace x bx y by_ p1 (.picked k) := by
  rw [gridCanonTrace, gridCanonTrace, p2Part, p2Part, mul_assoc]

theorem gridCanonTrace_zero :
    gridCanonTrace (m := m) 0 false 0 false .counting .counting = 1 := by
  rw [gridCanonTrace, xPart_false_eq, yPart_false_eq, xPartEven, yPartEven, p1Part, p2Part,
    mul_one, mul_one, mul_one]

theorem gridCanonTrace_eq (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool)
    (p1 : GridPhase1 m) (p2 : GridPhase2 m) :
    gridCanonTrace x bx y by_ p1 p2 = xPart x bx * yPart y by_ * p1Part p1 * p2Part p2 := by
  rfl

theorem p1Part_counting : p1Part (m := m) .counting = 1 := by rfl
theorem p1Part_ready : p1Part (m := m) .ready = FinTrace.of .sync1 := by rfl
theorem p1Part_picked (k : Fin m) :
    p1Part (m := m) (.picked k) = FinTrace.of .sync1 * FinTrace.of (.pick1 k) := by rfl

theorem p2Part_counting : p2Part (m := m) .counting = 1 := by rfl
theorem p2Part_ready : p2Part (m := m) .ready = FinTrace.of .sync2 := by rfl
theorem p2Part_picked (k : Fin m) :
    p2Part (m := m) (.picked k) = FinTrace.of .sync2 * FinTrace.of (.pick2 k) := by rfl

theorem gridInit_eq_canonState :
    gridInit m = gridCanonState 0 false 0 false .counting .counting := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

theorem gridCanonState_pX1 (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool)
    (p1 : GridPhase1 m) (p2 : GridPhase2 m) :
    gridCanonState x bx y by_ p1 p2 pX1 =
      match p1 with
      | .counting => .count (x != 0)
      | .ready => .ready (x == 0 && y == 0)
      | .picked k => .picked (x == 0 && y == 0) k := by
  rfl

theorem gridCanonState_pY1 (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool)
    (p1 : GridPhase1 m) (p2 : GridPhase2 m) :
    gridCanonState x bx y by_ p1 p2 pY1 =
      match p1 with
      | .counting => .count (y != 0)
      | .ready | .picked _ => .done := by
  rfl

theorem gridCanonState_pX2 (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool)
    (p1 : GridPhase1 m) (p2 : GridPhase2 m) :
    gridCanonState x bx y by_ p1 p2 pX2 =
      match p2 with
      | .counting => .count
      | .ready => .ready
      | .picked k => .picked k := by
  rfl

theorem gridCanonState_pY2 (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool)
    (p1 : GridPhase1 m) (p2 : GridPhase2 m) :
    gridCanonState x bx y by_ p1 p2 pY2 =
      match p2 with
      | .counting => .count
      | .ready | .picked _ => .done := by
  rfl

theorem gridCanonState_pRx (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool)
    (p1 : GridPhase1 m) (p2 : GridPhase2 m) :
    gridCanonState x bx y by_ p1 p2 pRx = if bx then .odd else .even := by
  rfl

theorem gridCanonState_pRy (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool)
    (p1 : GridPhase1 m) (p2 : GridPhase2 m) :
    gridCanonState x bx y by_ p1 p2 pRy = if by_ then .odd else .even := by
  rfl

theorem gridIsEnv_iff (a : GridAct m) :
    gridIsEnv a ↔ (∀ k, a ≠ .pick1 k) ∧ (∀ k, a ≠ .pick2 k) := by
  cases a <;> simp [gridIsEnv]

theorem gridSafe_iff (I : Cslib.WangTile.SeededInstance)
    (s : (gridDAA I.tiles.length).GlobalState) :
    s ∈ gridSafe I ↔
      I.seed ∈ I.tiles ∧
      (∀ k₁ : Fin I.tiles.length, s pX1 = .picked true k₁ → I.tiles[k₁] = I.seed) ∧
      (∀ (o : Bool) (k₁ k₂ : Fin I.tiles.length),
        s pX1 = .picked o k₁ → s pX2 = .picked k₂ →
        match s pRx, s pRy with
        | .even, .even => I.tiles[k₁] = I.tiles[k₂]
        | .odd, .even => I.tiles[k₁].right = I.tiles[k₂].left
        | .even, .odd => I.tiles[k₁].top = I.tiles[k₂].bottom
        | .odd, .odd => True) :=
  Iff.rfl

end TraceAlgebra

/-! ### Public Projection & Transition API for `gridAlpha` and `gridDAA` -/

theorem pX1_eq : pX1 = ⟨0, by decide⟩ := rfl
theorem pY1_eq : pY1 = ⟨1, by decide⟩ := rfl
theorem pX2_eq : pX2 = ⟨2, by decide⟩ := rfl
theorem pY2_eq : pY2 = ⟨3, by decide⟩ := rfl
theorem pRx_eq : pRx = ⟨4, by decide⟩ := rfl
theorem pRy_eq : pRy = ⟨5, by decide⟩ := rfl

@[simp] theorem gridAlpha_loc_actC (m : ℕ) : (gridAlpha m).loc .actC = {pX2, pRx} := rfl
@[simp] theorem gridAlpha_loc_actA (m : ℕ) : (gridAlpha m).loc .actA = {pX1, pRx} := rfl
@[simp] theorem gridAlpha_loc_actD (m : ℕ) : (gridAlpha m).loc .actD = {pY2, pRy} := rfl
@[simp] theorem gridAlpha_loc_actB (m : ℕ) : (gridAlpha m).loc .actB = {pY1, pRy} := rfl
@[simp] theorem gridAlpha_loc_sync1 (m : ℕ) : (gridAlpha m).loc .sync1 = {pX1, pY1} := rfl
@[simp] theorem gridAlpha_loc_sync2 (m : ℕ) : (gridAlpha m).loc .sync2 = {pX2, pY2} := rfl
@[simp] theorem gridAlpha_loc_pick1 (m : ℕ) (k : Fin m) :
    (gridAlpha m).loc (.pick1 k) = {pX1} := rfl
@[simp] theorem gridAlpha_loc_pick2 (m : ℕ) (k : Fin m) :
    (gridAlpha m).loc (.pick2 k) = {pX2} := rfl

private theorem gridDAA_restrictAct_eq {m : ℕ} (a : GridAct m) (s : (gridDAA m).GlobalState) :
    (gridDAA m).restrictAct a s = fun (p : (gridAlpha m).loc a) => s p.1 := by
  funext p; exact DAA.restrictAct_apply ..

/-- Characterization of all transitions of `gridDAA m` via global steps. -/
theorem gridDAA_globalStep_iff {m : ℕ} (a : GridAct m) (s s' : (gridDAA m).GlobalState) :
    (gridDAA m).globalStep a s = some s' ↔
      (∀ p, p ∉ (gridAlpha m).loc a → s' p = s p) ∧
      match a with
      | .actC => s pX2 = .count ∧ s pRx = .even ∧ s' pX2 = .count ∧ s' pRx = .odd
      | .actA => (∃ b, s pX1 = .count b) ∧ s pRx = .odd ∧ s' pX1 = .count true ∧ s' pRx = .even
      | .actD => s pY2 = .count ∧ s pRy = .even ∧ s' pY2 = .count ∧ s' pRy = .odd
      | .actB => (∃ b, s pY1 = .count b) ∧ s pRy = .odd ∧ s' pY1 = .count true ∧ s' pRy = .even
      | .sync1 => ∃ bx by_, s pX1 = .count bx ∧ s pY1 = .count by_ ∧
          s' pX1 = .ready (!bx && !by_) ∧ s' pY1 = .done
      | .sync2 => s pX2 = .count ∧ s pY2 = .count ∧ s' pX2 = .ready ∧ s' pY2 = .done
      | .pick1 k => ∃ o, s pX1 = .ready o ∧ s' pX1 = .picked o k
      | .pick2 k => s pX2 = .ready ∧ s' pX2 = .picked k := by
  rw [DAA.globalStep_eq_some_iff, gridDAA_restrictAct_eq]
  cases a with
  | actC =>
    constructor
    · rintro ⟨sa', hδ, hloc, hother⟩; dsimp only [gridDAA] at hδ
      cases h2 : (s pX2 : X2State m) <;> cases h4 : (s pRx : RelayState) <;>
        rw [h2, h4] at hδ <;> cases hδ
      exact ⟨hother, rfl, rfl, hloc ⟨pX2, by simp⟩, hloc ⟨pRx, by simp⟩⟩
    · rintro ⟨hother, h2, h4, h2', h4'⟩
      refine ⟨fun (p : (gridAlpha m).loc _) => s' p.1, ?_, fun _ => rfl, hother⟩
      dsimp only [gridDAA]; rw [h2, h4]; dsimp only; congr 1
      funext ⟨⟨i, hi⟩, hm⟩; match i, hi with
      | 2, _ => exact h2'.symm | 4, _ => exact h4'.symm
      | 0, _ | 1, _ | 3, _ | 5, _ => simp [pX2_eq, pRx_eq] at hm
  | actA =>
    constructor
    · rintro ⟨sa', hδ, hloc, hother⟩; dsimp only [gridDAA] at hδ
      cases h0 : (s pX1 : X1State m) <;> cases h4 : (s pRx : RelayState) <;>
        rw [h0, h4] at hδ <;> cases hδ
      exact ⟨hother, ⟨_, rfl⟩, rfl, hloc ⟨pX1, by simp⟩, hloc ⟨pRx, by simp⟩⟩
    · rintro ⟨hother, ⟨b, h0⟩, h4, h0', h4'⟩
      refine ⟨fun (p : (gridAlpha m).loc _) => s' p.1, ?_, fun _ => rfl, hother⟩
      dsimp only [gridDAA]; rw [h0, h4]; dsimp only; congr 1
      funext ⟨⟨i, hi⟩, hm⟩; match i, hi with
      | 0, _ => exact h0'.symm | 4, _ => exact h4'.symm
      | 1, _ | 2, _ | 3, _ | 5, _ => simp [pX1_eq, pRx_eq] at hm
  | actD =>
    constructor
    · rintro ⟨sa', hδ, hloc, hother⟩; dsimp only [gridDAA] at hδ
      cases h3 : (s pY2 : Y2State) <;> cases h5 : (s pRy : RelayState) <;>
        rw [h3, h5] at hδ <;> cases hδ
      exact ⟨hother, rfl, rfl, hloc ⟨pY2, by simp⟩, hloc ⟨pRy, by simp⟩⟩
    · rintro ⟨hother, h3, h5, h3', h5'⟩
      refine ⟨fun (p : (gridAlpha m).loc _) => s' p.1, ?_, fun _ => rfl, hother⟩
      dsimp only [gridDAA]; rw [h3, h5]; dsimp only; congr 1
      funext ⟨⟨i, hi⟩, hm⟩; match i, hi with
      | 3, _ => exact h3'.symm | 5, _ => exact h5'.symm
      | 0, _ | 1, _ | 2, _ | 4, _ => simp [pY2_eq, pRy_eq] at hm
  | actB =>
    constructor
    · rintro ⟨sa', hδ, hloc, hother⟩; dsimp only [gridDAA] at hδ
      cases h1 : (s pY1 : Y1State) <;> cases h5 : (s pRy : RelayState) <;>
        rw [h1, h5] at hδ <;> cases hδ
      exact ⟨hother, ⟨_, rfl⟩, rfl, hloc ⟨pY1, by simp⟩, hloc ⟨pRy, by simp⟩⟩
    · rintro ⟨hother, ⟨b, h1⟩, h5, h1', h5'⟩
      refine ⟨fun (p : (gridAlpha m).loc _) => s' p.1, ?_, fun _ => rfl, hother⟩
      dsimp only [gridDAA]; rw [h1, h5]; dsimp only; congr 1
      funext ⟨⟨i, hi⟩, hm⟩; match i, hi with
      | 1, _ => exact h1'.symm | 5, _ => exact h5'.symm
      | 0, _ | 2, _ | 3, _ | 4, _ => simp [pY1_eq, pRy_eq] at hm
  | sync1 =>
    constructor
    · rintro ⟨sa', hδ, hloc, hother⟩; dsimp only [gridDAA] at hδ
      cases h0 : (s pX1 : X1State m) <;> cases h1 : (s pY1 : Y1State) <;>
        rw [h0, h1] at hδ <;> cases hδ
      exact ⟨hother, _, _, rfl, rfl, hloc ⟨pX1, by simp⟩, hloc ⟨pY1, by simp⟩⟩
    · rintro ⟨hother, bx, by_, h0, h1, h0', h1'⟩
      refine ⟨fun (p : (gridAlpha m).loc _) => s' p.1, ?_, fun _ => rfl, hother⟩
      dsimp only [gridDAA]; rw [h0, h1]; dsimp only; congr 1
      funext ⟨⟨i, hi⟩, hm⟩; match i, hi with
      | 0, _ => exact h0'.symm | 1, _ => exact h1'.symm
      | 2, _ | 3, _ | 4, _ | 5, _ => simp [pX1_eq, pY1_eq] at hm
  | sync2 =>
    constructor
    · rintro ⟨sa', hδ, hloc, hother⟩; dsimp only [gridDAA] at hδ
      cases h2 : (s pX2 : X2State m) <;> cases h3 : (s pY2 : Y2State) <;>
        rw [h2, h3] at hδ <;> cases hδ
      exact ⟨hother, rfl, rfl, hloc ⟨pX2, by simp⟩, hloc ⟨pY2, by simp⟩⟩
    · rintro ⟨hother, h2, h3, h2', h3'⟩
      refine ⟨fun (p : (gridAlpha m).loc _) => s' p.1, ?_, fun _ => rfl, hother⟩
      dsimp only [gridDAA]; rw [h2, h3]; dsimp only; congr 1
      funext ⟨⟨i, hi⟩, hm⟩; match i, hi with
      | 2, _ => exact h2'.symm | 3, _ => exact h3'.symm
      | 0, _ | 1, _ | 4, _ | 5, _ => simp [pX2_eq, pY2_eq] at hm
  | pick1 k =>
    constructor
    · rintro ⟨sa', hδ, hloc, hother⟩; dsimp only [gridDAA] at hδ
      cases h0 : (s pX1 : X1State m) <;> rw [h0] at hδ <;> cases hδ
      exact ⟨hother, _, rfl, hloc ⟨pX1, by simp⟩⟩
    · rintro ⟨hother, o, h0, h0'⟩
      refine ⟨fun (p : (gridAlpha m).loc _) => s' p.1, ?_, fun _ => rfl, hother⟩
      dsimp only [gridDAA]; rw [h0]; dsimp only; congr 1
      funext ⟨⟨i, hi⟩, hm⟩; match i, hi with
      | 0, _ => exact h0'.symm
      | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp [pX1_eq] at hm
  | pick2 k =>
    constructor
    · rintro ⟨sa', hδ, hloc, hother⟩; dsimp only [gridDAA] at hδ
      cases h2 : (s pX2 : X2State m) <;> rw [h2] at hδ <;> cases hδ
      exact ⟨hother, rfl, hloc ⟨pX2, by simp⟩⟩
    · rintro ⟨hother, h2, h2'⟩
      refine ⟨fun (p : (gridAlpha m).loc _) => s' p.1, ?_, fun _ => rfl, hother⟩
      dsimp only [gridDAA]; rw [h2]; dsimp only; congr 1
      funext ⟨⟨i, hi⟩, hm⟩; match i, hi with
      | 2, _ => exact h2'.symm
      | 0, _ | 1, _ | 3, _ | 4, _ | 5, _ => simp [pX2_eq] at hm

end

end Papers.arxiv_2410_04420
