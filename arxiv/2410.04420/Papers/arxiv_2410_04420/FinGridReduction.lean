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
public import Mathlib.Computability.Reduce
public import Papers.arxiv_2410_04420.FinGames
import CslibFrontier.Computability.WangTile.SeededUndecidable
import Papers.arxiv_2410_04420.GameIso
import Papers.arxiv_2410_04420.GridGame

/-!
# Computable Reduction from Seeded Wang Tiling to 6-Process Asynchronous Safety Games

This module encodes the 6-process grid-tiling deterministic asynchronous automaton game
`gridAsynGame I` from `GridTrace.lean`/`GridGame.lean` into the concrete `Primcodable` finite
game carrier `FinAsynSafetyGame 6`, proves the encoding is primitive recursive, establishes
isomorphism invariance with `gridAsynGame I`, and deduces the unconditional undecidability of
winning strategy existence for finite 6-process deadlock-free safety asynchronous games.

## Main definitions and results

* `finGridAsynGame`: concrete finite encoding of `gridAsynGame I` in `FinAsynSafetyGame 6`.
* `primrec_finGridAsynGame`: `Primrec finGridAsynGame`.
* `finGridAsynGame_hasWinningStrategy_iff`:
  `(finGridAsynGame I).HasWinningStrategy ↔ Cslib.WangTile.TilesQuadrant I`.
* `tilesQuadrant_manyOneReducible_fin6AsynSafety`:
  `Cslib.WangTile.TilesQuadrant ≤₀ (FinAsynSafetyGame.HasWinningStrategy (k := 6))`.
* `not_computablePred_fin6AsynSafetyGame`:
  `¬ ComputablePred (FinAsynSafetyGame.HasWinningStrategy (k := 6))`.
-/

namespace Papers.arxiv_2410_04420

public section

/-! ### Finite Encoding of the 6-Process Grid-Tiling Asynchronous Game -/

private def dummyTile : Cslib.WangTile := ⟨0, 0, 0, 0⟩

private def gridNumStates (m : ℕ) : List ℕ :=
  [4 + 2 * m, 3, 2 + m, 2, 2, 2]

private def gridLocMasks (m : ℕ) : List ℕ :=
  [20, 17, 40, 34, 3, 12] ++
    ((List.range m).map fun _ => 1) ++ ((List.range m).map fun _ => 4)

private def gridIsEnvList (m : ℕ) : List Bool :=
  [true, true, true, true, true, true] ++ ((List.range (2 * m)).map fun _ => false)

private def gridStaticTrans : List (ℕ × List ℕ × List ℕ) :=
  [ (0, [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0]),
    (1, [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]),
    (1, [1, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]),
    (2, [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1]),
    (3, [0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0]),
    (3, [0, 1, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0]),
    (4, [0, 0, 0, 0, 0, 0], [3, 2, 0, 0, 0, 0]),
    (4, [0, 1, 0, 0, 0, 0], [2, 2, 0, 0, 0, 0]),
    (4, [1, 0, 0, 0, 0, 0], [2, 2, 0, 0, 0, 0]),
    (4, [1, 1, 0, 0, 0, 0], [2, 2, 0, 0, 0, 0]),
    (5, [0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0]) ]

private def gridPick1Trans (m : ℕ) : List (ℕ × List ℕ × List ℕ) :=
  (List.range m).flatMap fun k =>
    [ (6 + k, [2, 0, 0, 0, 0, 0], [4 + k, 0, 0, 0, 0, 0]),
      (6 + k, [3, 0, 0, 0, 0, 0], [4 + m + k, 0, 0, 0, 0, 0]) ]

private def gridPick2Trans (m : ℕ) : List (ℕ × List ℕ × List ℕ) :=
  (List.range m).map fun k =>
    (6 + m + k, [0, 0, 1, 0, 0, 0], [0, 0, 2 + k, 0, 0, 0])

private def gridTrans (m : ℕ) : List (ℕ × List ℕ × List ℕ) :=
  gridStaticTrans ++ gridPick1Trans m ++ gridPick2Trans m

private def isGridSafeVec (I : Cslib.WangTile.SeededInstance) (v : List ℕ) : Bool :=
  let m := I.tiles.length
  let q0 := v.getD 0 0
  let q2 := v.getD 2 0
  let q4 := v.getD 4 0
  let q5 := v.getD 5 0
  decide (I.seed ∈ I.tiles) &&
  (decide (q0 < 4 + m) || (I.tiles.getD (q0 - (4 + m)) dummyTile == I.seed)) &&
  (decide (q0 < 4) || decide (q2 < 2) ||
    let k1 := if q0 < 4 + m then q0 - 4 else q0 - (4 + m)
    let t1 := I.tiles.getD k1 dummyTile
    let t2 := I.tiles.getD (q2 - 2) dummyTile
    bif q4 == 0 && q5 == 0 then t1 == t2
    else bif q4 == 1 && q5 == 0 then t1.right == t2.left
    else bif q4 == 0 && q5 == 1 then t1.top == t2.bottom
    else true)

private def gridSafeList (I : Cslib.WangTile.SeededInstance) : List (List ℕ) :=
  let m := I.tiles.length
  (listProd [List.range (4 + 2 * m), List.range 3, List.range (2 + m),
    List.range 2, List.range 2, List.range 2]).filter (isGridSafeVec I)

/-- Concrete `Primcodable` encoding of `gridAsynGame I` as a `FinAsynSafetyGame 6`. -/
def finGridAsynGame (I : Cslib.WangTile.SeededInstance) : FinAsynSafetyGame 6 where
  numStates := gridNumStates I.tiles.length
  numActs := 6 + 2 * I.tiles.length
  locMask := gridLocMasks I.tiles.length
  isEnv := gridIsEnvList I.tiles.length
  transitions := gridTrans I.tiles.length
  init := [0, 0, 0, 0, 0, 0]
  safe := gridSafeList I

/-! ### Primitive Recursiveness of `finGridAsynGame` -/

private theorem primrec_list6 {α β : Type*} [Primcodable α] [Primcodable β]
    {f0 f1 f2 f3 f4 f5 : α → β}
    (h0 : Primrec f0) (h1 : Primrec f1) (h2 : Primrec f2)
    (h3 : Primrec f3) (h4 : Primrec f4) (h5 : Primrec f5) :
    Primrec fun a => [f0 a, f1 a, f2 a, f3 a, f4 a, f5 a] :=
  Primrec.list_cons.comp h0 (Primrec.list_cons.comp h1 (Primrec.list_cons.comp h2
    (Primrec.list_cons.comp h3 (Primrec.list_cons.comp h4
      (Primrec.list_cons.comp h5 (Primrec.const ([] : List β)))))))

private theorem primrec_isGridSafeVec : Primrec₂ isGridSafeVec := by
  unfold isGridSafeVec
  have hI : Primrec fun p : Cslib.WangTile.SeededInstance × List ℕ => p.1 := Primrec.fst
  have hv : Primrec fun p : Cslib.WangTile.SeededInstance × List ℕ => p.2 := Primrec.snd
  have htiles := Cslib.WangTile.SeededInstance.primrec_tiles.comp hI
  have hseed := Cslib.WangTile.SeededInstance.primrec_seed.comp hI
  have hm := Primrec.list_length.comp htiles
  have h4m := Primrec.nat_add.comp (Primrec.const 4) hm
  have hq0 := (Primrec.list_getD 0).comp hv (Primrec.const 0)
  have hq2 := (Primrec.list_getD 0).comp hv (Primrec.const 2)
  have hq4 := (Primrec.list_getD 0).comp hv (Primrec.const 4)
  have hq5 := (Primrec.list_getD 0).comp hv (Primrec.const 5)
  have hc1 := primrec_list_mem hseed htiles
  have hc2 := Primrec.or.comp ((PrimrecRel.decide Primrec.nat_lt).comp hq0 h4m)
    (Primrec.beq.comp ((Primrec.list_getD dummyTile).comp htiles
      (Primrec.nat_sub.comp hq0 h4m)) hseed)
  have hk1 := Primrec.ite (PrimrecRel.comp Primrec.nat_lt hq0 h4m)
    (Primrec.nat_sub.comp hq0 (Primrec.const 4)) (Primrec.nat_sub.comp hq0 h4m)
  have ht1 := (Primrec.list_getD dummyTile).comp htiles hk1
  have ht2 := (Primrec.list_getD dummyTile).comp htiles (Primrec.nat_sub.comp hq2 (Primrec.const 2))
  have hbranch3 := Primrec.cond
    (Primrec.and.comp (Primrec.beq.comp hq4 (Primrec.const 0))
      (Primrec.beq.comp hq5 (Primrec.const 1)))
    (Primrec.beq.comp (Cslib.WangTile.primrec_top.comp ht1)
      (Cslib.WangTile.primrec_bottom.comp ht2))
    (Primrec.const true)
  have hbranch2 := Primrec.cond
    (Primrec.and.comp (Primrec.beq.comp hq4 (Primrec.const 1))
      (Primrec.beq.comp hq5 (Primrec.const 0)))
    (Primrec.beq.comp (Cslib.WangTile.primrec_right.comp ht1)
      (Cslib.WangTile.primrec_left.comp ht2))
    hbranch3
  have hbranch1 := Primrec.cond
    (Primrec.and.comp (Primrec.beq.comp hq4 (Primrec.const 0))
      (Primrec.beq.comp hq5 (Primrec.const 0)))
    (Primrec.beq.comp ht1 ht2) hbranch2
  have hc3 := Primrec.or.comp
    (Primrec.or.comp ((PrimrecRel.decide Primrec.nat_lt).comp hq0 (Primrec.const 4))
      ((PrimrecRel.decide Primrec.nat_lt).comp hq2 (Primrec.const 2)))
    hbranch1
  exact Primrec.and.comp (Primrec.and.comp hc1 hc2) hc3

/-- The reduction `finGridAsynGame` from seeded Wang tiling to finite 6-process safety
asynchronous games is primitive recursive. -/
theorem primrec_finGridAsynGame : Primrec finGridAsynGame := by
  unfold finGridAsynGame gridNumStates gridLocMasks gridIsEnvList gridTrans
    gridPick1Trans gridPick2Trans gridSafeList
  have hm : Primrec fun I : Cslib.WangTile.SeededInstance => I.tiles.length :=
    Primrec.list_length.comp Cslib.WangTile.SeededInstance.primrec_tiles
  have h2m := Primrec.nat_mul.comp (Primrec.const 2) hm
  have h42m := Primrec.nat_add.comp (Primrec.const 4) h2m
  have h2pm := Primrec.nat_add.comp (Primrec.const 2) hm
  have hNS := primrec_list6 h42m (Primrec.const 3) h2pm (Primrec.const 2) (Primrec.const 2)
    (Primrec.const 2)
  have hNA := Primrec.nat_add.comp (Primrec.const 6) h2m
  have hLM := Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.const [20, 17, 40, 34, 3, 12])
      (Primrec.list_map (Primrec.list_range.comp hm) (Primrec₂.const 1)))
    (Primrec.list_map (Primrec.list_range.comp hm) (Primrec₂.const 4))
  have hIE := Primrec.list_append.comp (Primrec.const [true, true, true, true, true, true])
    (Primrec.list_map (Primrec.list_range.comp h2m) (Primrec₂.const false))
  have hP1 : Primrec fun I : Cslib.WangTile.SeededInstance =>
      (List.range I.tiles.length).flatMap fun k =>
        [ (6 + k, [2, 0, 0, 0, 0, 0], [4 + k, 0, 0, 0, 0, 0]),
          (6 + k, [3, 0, 0, 0, 0, 0], [4 + I.tiles.length + k, 0, 0, 0, 0, 0]) ] := by
    refine Primrec.list_flatMap (Primrec.list_range.comp hm) ?_
    have h6k : Primrec fun p : Cslib.WangTile.SeededInstance × ℕ => 6 + p.2 :=
      Primrec.nat_add.comp (Primrec.const 6) Primrec.snd
    have h4k : Primrec fun p : Cslib.WangTile.SeededInstance × ℕ => 4 + p.2 :=
      Primrec.nat_add.comp (Primrec.const 4) Primrec.snd
    have h4mk := Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.const 4) (hm.comp Primrec.fst)) Primrec.snd
    have hd1 := primrec_list6 h4k (Primrec.const 0) (Primrec.const 0) (Primrec.const 0)
      (Primrec.const 0) (Primrec.const 0)
    have hd2 := primrec_list6 h4mk (Primrec.const 0) (Primrec.const 0) (Primrec.const 0)
      (Primrec.const 0) (Primrec.const 0)
    have e1 := h6k.pair ((Primrec.const [2, 0, 0, 0, 0, 0]).pair hd1)
    have e2 := h6k.pair ((Primrec.const [3, 0, 0, 0, 0, 0]).pair hd2)
    exact Primrec.list_cons.comp e1
      (Primrec.list_cons.comp e2 (Primrec.const ([] : List (ℕ × List ℕ × List ℕ))))
  have hP2 : Primrec fun I : Cslib.WangTile.SeededInstance =>
      (List.range I.tiles.length).map fun k =>
        (6 + I.tiles.length + k, [0, 0, 1, 0, 0, 0], [0, 0, 2 + k, 0, 0, 0]) := by
    refine Primrec.list_map (Primrec.list_range.comp hm) ?_
    have ha2 := Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.const 6) (hm.comp Primrec.fst)) Primrec.snd
    have h2k : Primrec fun p : Cslib.WangTile.SeededInstance × ℕ => 2 + p.2 :=
      Primrec.nat_add.comp (Primrec.const 2) Primrec.snd
    have hd := primrec_list6 (Primrec.const 0) (Primrec.const 0) h2k (Primrec.const 0)
      (Primrec.const 0) (Primrec.const 0)
    exact ha2.pair ((Primrec.const [0, 0, 1, 0, 0, 0]).pair hd)
  have hTr := Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.const gridStaticTrans) hP1) hP2
  have hAll := primrec_listProd.comp (primrec_list6 (Primrec.list_range.comp h42m)
    (Primrec.const (List.range 3)) (Primrec.list_range.comp h2pm)
    (Primrec.const (List.range 2)) (Primrec.const (List.range 2)) (Primrec.const (List.range 2)))
  have hSf := primrec_list_filter_param hAll primrec_isGridSafeVec
  exact FinAsynSafetyGame.primrec_mk hNS hNA hLM hIE hTr (Primrec.const [0, 0, 0, 0, 0, 0]) hSf

/-! ### Action and Local-State Bijections -/

private def gridActToFin (m : ℕ) : GridAct m → Fin (6 + 2 * m)
  | .actC => ⟨0, by omega⟩
  | .actA => ⟨1, by omega⟩
  | .actD => ⟨2, by omega⟩
  | .actB => ⟨3, by omega⟩
  | .sync1 => ⟨4, by omega⟩
  | .sync2 => ⟨5, by omega⟩
  | .pick1 k => ⟨k.val + 6, by omega⟩
  | .pick2 k => ⟨m + k.val + 6, by omega⟩

private def finToGridAct (m : ℕ) (a : Fin (6 + 2 * m)) : GridAct m :=
  match a.val, a.isLt with
  | 0, _ => .actC | 1, _ => .actA | 2, _ => .actD | 3, _ => .actB
  | 4, _ => .sync1 | 5, _ => .sync2
  | n + 6, hn => if h : n < m then .pick1 ⟨n, h⟩ else .pick2 ⟨n - m, by omega⟩

private def gridActEquiv (m : ℕ) : GridAct m ≃ Fin (6 + 2 * m) where
  toFun := gridActToFin m
  invFun := finToGridAct m
  left_inv a := by
    cases a with
    | actC | actA | actD | actB | sync1 | sync2 => rfl
    | pick1 k =>
      have hk : k.val < m := k.isLt
      simp [gridActToFin, finToGridAct, hk]
    | pick2 k =>
      have hk : ¬ (m + k.val < m) := by omega
      simp [gridActToFin, finToGridAct, hk]
  right_inv a := by
    rcases a with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
    | k + 6, hk =>
      apply Fin.ext
      by_cases h : k < m
      · simp [finToGridAct, gridActToFin, h]
      · simp [finToGridAct, gridActToFin, h]; omega

private theorem localSizeAt_gridNumStates (m : ℕ) :
    localSizeAt (gridNumStates m) 0 = 4 + 2 * m ∧
    localSizeAt (gridNumStates m) 1 = 3 ∧
    localSizeAt (gridNumStates m) 2 = 2 + m ∧
    localSizeAt (gridNumStates m) 3 = 2 ∧
    localSizeAt (gridNumStates m) 4 = 2 ∧
    localSizeAt (gridNumStates m) 5 = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [localSizeAt_eq]; simp only [gridNumStates, List.getD_cons_zero]; omega
  · rw [localSizeAt_eq]; rfl
  · rw [localSizeAt_eq]
    simp only [gridNumStates, List.getD_cons_succ, List.getD_cons_zero]; omega
  · rw [localSizeAt_eq]; rfl
  · rw [localSizeAt_eq]; rfl
  · rw [localSizeAt_eq]; rfl

private def x1Equiv (m : ℕ) : X1State m ≃ Fin (4 + 2 * m) where
  toFun
    | .count false => ⟨0, by omega⟩
    | .count true => ⟨1, by omega⟩
    | .ready false => ⟨2, by omega⟩
    | .ready true => ⟨3, by omega⟩
    | .picked false k => ⟨k.val + 4, by omega⟩
    | .picked true k => ⟨m + k.val + 4, by omega⟩
  invFun q :=
    match q.val, q.isLt with
    | 0, _ => .count false | 1, _ => .count true
    | 2, _ => .ready false | 3, _ => .ready true
    | n + 4, hn => if h : n < m then .picked false ⟨n, h⟩ else .picked true ⟨n - m, by omega⟩
  left_inv s := by
    cases s with
    | count b => cases b <;> rfl
    | ready b => cases b <;> rfl
    | picked b k =>
      cases b
      · simp [k.isLt]
      · have h : ¬ (m + k.val < m) := by omega
        simp [h]
  right_inv q := by
    rcases q with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    | k + 4, hk =>
      apply Fin.ext
      by_cases h : k < m
      · simp [h]
      · simp [h]; omega

private def y1Equiv : Y1State ≃ Fin 3 where
  toFun | .count false => ⟨0, by decide⟩ | .count true => ⟨1, by decide⟩ | .done => ⟨2, by decide⟩
  invFun | ⟨0, _⟩ => .count false | ⟨1, _⟩ => .count true | ⟨2, _⟩ => .done
  left_inv s := by cases s with | count b => cases b <;> rfl | done => rfl
  right_inv q := by rcases q with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ => rfl

private def x2Equiv (m : ℕ) : X2State m ≃ Fin (2 + m) where
  toFun | .count => ⟨0, by omega⟩ | .ready => ⟨1, by omega⟩ | .picked k => ⟨k.val + 2, by omega⟩
  invFun q :=
    match q.val, q.isLt with
    | 0, _ => .count | 1, _ => .ready | n + 2, hn => .picked ⟨n, by omega⟩
  left_inv s := by
    cases s with
    | count | ready => rfl
    | picked k => rfl
  right_inv q := by
    rcases q with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ => rfl
    | k + 2, _ => rfl

private def y2Equiv : Y2State ≃ Fin 2 where
  toFun | .count => ⟨0, by decide⟩ | .done => ⟨1, by decide⟩
  invFun | ⟨0, _⟩ => .count | ⟨1, _⟩ => .done
  left_inv s := by cases s <;> rfl
  right_inv q := by rcases q with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ => rfl

private def relayEquiv : RelayState ≃ Fin 2 where
  toFun | .even => ⟨0, by decide⟩ | .odd => ⟨1, by decide⟩
  invFun | ⟨0, _⟩ => .even | ⟨1, _⟩ => .odd
  left_inv s := by cases s <;> rfl
  right_inv q := by rcases q with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ => rfl

private def gridLocalEquiv (I : Cslib.WangTile.SeededInstance) :
    ∀ p : GridProc, (gridDAA I.tiles.length).LocalState p ≃ (finGridAsynGame I).toDAA.LocalState p
  | ⟨0, _⟩ => (x1Equiv I.tiles.length).trans
      (Fin.castOrderIso (localSizeAt_gridNumStates I.tiles.length).1.symm).toEquiv
  | ⟨1, _⟩ => y1Equiv.trans
      (Fin.castOrderIso (localSizeAt_gridNumStates I.tiles.length).2.1.symm).toEquiv
  | ⟨2, _⟩ => (x2Equiv I.tiles.length).trans
      (Fin.castOrderIso (localSizeAt_gridNumStates I.tiles.length).2.2.1.symm).toEquiv
  | ⟨3, _⟩ => y2Equiv.trans
      (Fin.castOrderIso (localSizeAt_gridNumStates I.tiles.length).2.2.2.1.symm).toEquiv
  | ⟨4, _⟩ => relayEquiv.trans
      (Fin.castOrderIso (localSizeAt_gridNumStates I.tiles.length).2.2.2.2.1.symm).toEquiv
  | ⟨5, _⟩ => relayEquiv.trans
      (Fin.castOrderIso (localSizeAt_gridNumStates I.tiles.length).2.2.2.2.2.symm).toEquiv

private theorem gridLocMasks_getD (m : ℕ) (a : GridAct m) :
    (gridLocMasks m).getD (gridActEquiv m a).val 1 =
      match a with
      | .actC => 20 | .actA => 17 | .actD => 40 | .actB => 34
      | .sync1 => 3 | .sync2 => 12 | .pick1 _ => 1 | .pick2 _ => 4 := by
  cases a with
  | actC | actA | actD | actB | sync1 | sync2 =>
    simp [gridLocMasks, gridActEquiv, gridActToFin]
  | pick1 k =>
    have hlt : k.val + 6 < (gridLocMasks m).length := by
      simp only [gridLocMasks, List.length_append, List.length_map, List.length_range,
        List.length_cons, List.length_nil]
      omega
    change (gridLocMasks m).getD (k.val + 6) 1 = 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    simp only [gridLocMasks, List.append_assoc]
    rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp [k.isLt])]
    simp
  | pick2 k =>
    have hlt : m + k.val + 6 < (gridLocMasks m).length := by
      simp only [gridLocMasks, List.length_append, List.length_map, List.length_range,
        List.length_cons, List.length_nil]
      omega
    change (gridLocMasks m).getD (m + k.val + 6) 1 = 4
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    simp only [gridLocMasks, List.append_assoc]
    rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp)]
    simp

private theorem finGridAsynGame_loc (I : Cslib.WangTile.SeededInstance)
    (a : GridAct I.tiles.length) :
    (finGridAsynGame I).toAlpha.loc (gridActEquiv I.tiles.length a) =
      (gridAlpha I.tiles.length).loc a := by
  ext ⟨p, hp⟩
  have hmem := (finGridAsynGame I).mem_toAlpha_loc_iff (gridActEquiv I.tiles.length a) ⟨p, hp⟩
  rw [hmem]
  change maskInLoc 6 (gridLocMasks I.tiles.length) (gridActEquiv I.tiles.length a).val p = true ↔ _
  cases a with
  | actC =>
    rw [maskInLoc_eq_testBit (q := 2) (by decide) (by rw [gridLocMasks_getD]; dsimp only; decide),
      gridLocMasks_getD]
    match p, hp with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
      simp only [gridAlpha_loc_actC, pX2_eq, pRx_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.mk.injEq]
      decide
  | actA =>
    rw [maskInLoc_eq_testBit (q := 0) (by decide) (by rw [gridLocMasks_getD]; dsimp only; decide),
      gridLocMasks_getD]
    match p, hp with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
      simp only [gridAlpha_loc_actA, pX1_eq, pRx_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.mk.injEq]
      decide
  | actD =>
    rw [maskInLoc_eq_testBit (q := 3) (by decide) (by rw [gridLocMasks_getD]; dsimp only; decide),
      gridLocMasks_getD]
    match p, hp with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
      simp only [gridAlpha_loc_actD, pY2_eq, pRy_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.mk.injEq]
      decide
  | actB =>
    rw [maskInLoc_eq_testBit (q := 1) (by decide) (by rw [gridLocMasks_getD]; dsimp only; decide),
      gridLocMasks_getD]
    match p, hp with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
      simp only [gridAlpha_loc_actB, pY1_eq, pRy_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.mk.injEq]
      decide
  | sync1 =>
    rw [maskInLoc_eq_testBit (q := 0) (by decide) (by rw [gridLocMasks_getD]; dsimp only; decide),
      gridLocMasks_getD]
    match p, hp with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
      simp only [gridAlpha_loc_sync1, pX1_eq, pY1_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.mk.injEq]
      decide
  | sync2 =>
    rw [maskInLoc_eq_testBit (q := 2) (by decide) (by rw [gridLocMasks_getD]; dsimp only; decide),
      gridLocMasks_getD]
    match p, hp with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
      simp only [gridAlpha_loc_sync2, pX2_eq, pY2_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.mk.injEq]
      decide
  | pick1 k =>
    rw [maskInLoc_eq_testBit (q := 0) (by decide) (by rw [gridLocMasks_getD]; dsimp only; decide),
      gridLocMasks_getD]
    match p, hp with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
      simp only [gridAlpha_loc_pick1, pX1_eq, Set.mem_singleton_iff, Fin.mk.injEq]
      decide
  | pick2 k =>
    rw [maskInLoc_eq_testBit (q := 2) (by decide) (by rw [gridLocMasks_getD]; dsimp only; decide),
      gridLocMasks_getD]
    match p, hp with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
      simp only [gridAlpha_loc_pick2, pX2_eq, Set.mem_singleton_iff, Fin.mk.injEq]
      decide

/-! ### Exact Step Correspondence for `finGridAsynGame` -/

private theorem find?_eq_some_of_unique {α : Type*} {l : List α} {p : α → Bool} {x : α}
    (hx : x ∈ l) (hpx : p x = true) (huniq : ∀ y ∈ l, p y = true → y = x) :
    l.find? p = some x := by
  have hsome : (l.find? p).isSome = true := List.find?_isSome.2 ⟨x, hx, hpx⟩
  cases h : l.find? p with
  | none => rw [h] at hsome; cases hsome
  | some y => exact congrArg some (huniq y (List.mem_of_find?_eq_some h) (List.find?_some h))

private theorem mem_gridTrans_of_fst {m : ℕ} {a : GridAct m} {t : ℕ × List ℕ × List ℕ}
    (ht : t ∈ gridTrans m) (hfst : t.1 = (gridActEquiv m a).val) :
    match a with
    | .actC => t = (0, [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0])
    | .actA => t = (1, [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]) ∨
        t = (1, [1, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0])
    | .actD => t = (2, [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1])
    | .actB => t = (3, [0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0]) ∨
        t = (3, [0, 1, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0])
    | .sync1 => t = (4, [0, 0, 0, 0, 0, 0], [3, 2, 0, 0, 0, 0]) ∨
        t = (4, [0, 1, 0, 0, 0, 0], [2, 2, 0, 0, 0, 0]) ∨
        t = (4, [1, 0, 0, 0, 0, 0], [2, 2, 0, 0, 0, 0]) ∨
        t = (4, [1, 1, 0, 0, 0, 0], [2, 2, 0, 0, 0, 0])
    | .sync2 => t = (5, [0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0])
    | .pick1 k => t = (6 + k.val, [2, 0, 0, 0, 0, 0], [4 + k.val, 0, 0, 0, 0, 0]) ∨
        t = (6 + k.val, [3, 0, 0, 0, 0, 0], [4 + m + k.val, 0, 0, 0, 0, 0])
    | .pick2 k => t = (6 + m + k.val, [0, 0, 1, 0, 0, 0], [0, 0, 2 + k.val, 0, 0, 0]) := by
  simp only [gridTrans, List.mem_append, gridStaticTrans, gridPick1Trans, gridPick2Trans,
    List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at ht
  cases a with
  | actC =>
    simp only [gridActEquiv, gridActToFin, Equiv.coe_fn_mk] at hfst
    rcases ht with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      ⟨k, _, rfl | rfl⟩) | ⟨k, _, rfl⟩ <;> first | rfl | (dsimp only at hfst; omega)
  | actA =>
    simp only [gridActEquiv, gridActToFin, Equiv.coe_fn_mk] at hfst
    rcases ht with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      ⟨k, _, rfl | rfl⟩) | ⟨k, _, rfl⟩ <;>
      first | exact Or.inl rfl | exact Or.inr rfl | (dsimp only at hfst; omega)
  | actD =>
    simp only [gridActEquiv, gridActToFin, Equiv.coe_fn_mk] at hfst
    rcases ht with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      ⟨k, _, rfl | rfl⟩) | ⟨k, _, rfl⟩ <;> first | rfl | (dsimp only at hfst; omega)
  | actB =>
    simp only [gridActEquiv, gridActToFin, Equiv.coe_fn_mk] at hfst
    rcases ht with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      ⟨k, _, rfl | rfl⟩) | ⟨k, _, rfl⟩ <;>
      first | exact Or.inl rfl | exact Or.inr rfl | (dsimp only at hfst; omega)
  | sync1 =>
    simp only [gridActEquiv, gridActToFin, Equiv.coe_fn_mk] at hfst
    rcases ht with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      ⟨k, _, rfl | rfl⟩) | ⟨k, _, rfl⟩ <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
            | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))
            | (dsimp only at hfst; omega)
  | sync2 =>
    simp only [gridActEquiv, gridActToFin, Equiv.coe_fn_mk] at hfst
    rcases ht with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      ⟨k, _, rfl | rfl⟩) | ⟨k, _, rfl⟩ <;> first | rfl | (dsimp only at hfst; omega)
  | pick1 k =>
    simp only [gridActEquiv, gridActToFin, Equiv.coe_fn_mk] at hfst
    rcases ht with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      ⟨k', hk', rfl | rfl⟩) | ⟨k', hk', rfl⟩ <;> dsimp only at hfst ⊢
    all_goals first
      | omega
      | (have hk_eq : k' = k.val := (by omega); subst hk_eq; exact Or.inl rfl)
      | (have hk_eq : k' = k.val := (by omega); subst hk_eq; exact Or.inr rfl)
  | pick2 k =>
    simp only [gridActEquiv, gridActToFin, Equiv.coe_fn_mk] at hfst
    rcases ht with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      ⟨k', hk', rfl | rfl⟩) | ⟨k', hk', rfl⟩ <;> dsimp only at hfst ⊢
    all_goals first
      | omega
      | (have hk_eq : k' = k.val := (by omega); subst hk_eq; rfl)

private theorem finGridAsynGame_step_iff (I : Cslib.WangTile.SeededInstance)
    (a : GridAct I.tiles.length) (s s' : (gridDAA I.tiles.length).GlobalState) :
    (gridDAA I.tiles.length).globalStep a s = some s' ↔
      (finGridAsynGame I).toDAA.globalStep (gridActEquiv I.tiles.length a)
        (fun p => gridLocalEquiv I p (s p)) =
        some (fun p => gridLocalEquiv I p (s' p)) := by
  let G := finGridAsynGame I
  let eG : (gridDAA I.tiles.length).GlobalState → G.toDAA.GlobalState :=
    fun q p => gridLocalEquiv I p (q p)
  have hloc_iff : ∀ p : GridProc,
      maskInLoc 6 G.locMask (gridActEquiv I.tiles.length a).val p.val = true ↔
        p ∈ (gridAlpha I.tiles.length).loc a := by
    intro p
    rw [← FinAsynSafetyGame.mem_toAlpha_loc_iff G (gridActEquiv I.tiles.length a) p]
    exact Set.ext_iff.1 (finGridAsynGame_loc I a) p
  have hsz := localSizeAt_gridNumStates I.tiles.length
  rw [gridDAA_globalStep_iff,
    G.toDAA_globalStep_eq_some_iff (gridActEquiv I.tiles.length a) (eG s) (eG s')]
  have hcheck : ∀ t, G.stepEntry (gridActEquiv I.tiles.length a).val (stateVec (eG s)) = some t →
      t ∈ gridTrans I.tiles.length ∧ t.1 = (gridActEquiv I.tiles.length a).val ∧
      ∀ p : GridProc, p ∈ (gridAlpha I.tiles.length).loc a →
        t.2.1.getD p.val 0 = (eG s p).val ∧
        t.2.2.getD p.val 0 < localSizeAt (gridNumStates I.tiles.length) p.val := by
    intro t hf
    rw [FinAsynSafetyGame.stepEntry_eq] at hf
    have hmem : t ∈ gridTrans I.tiles.length := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at hpred
    refine ⟨hmem, hpred.1, fun p hp => ?_⟩
    have hpm : maskInLoc 6 G.locMask (gridActEquiv I.tiles.length a).val p.val = true :=
      (hloc_iff p).2 hp
    rcases hpred.2 p.val p.isLt with hfalse | ⟨h1, h2⟩
    · exact absurd hpm (by rw [hfalse]; decide)
    · rw [stateVec_getD (eG s) p] at h1; exact ⟨h1, h2⟩
  have hmkFind : ∀ t ∈ gridTrans I.tiles.length,
      t.1 = (gridActEquiv I.tiles.length a).val →
      (∀ p : GridProc, p ∈ (gridAlpha I.tiles.length).loc a →
        t.2.1.getD p.val 0 = (eG s p).val ∧
        t.2.2.getD p.val 0 < localSizeAt (gridNumStates I.tiles.length) p.val) →
      (∀ t' ∈ gridTrans I.tiles.length, t'.1 = (gridActEquiv I.tiles.length a).val →
        (∀ p : GridProc, p ∈ (gridAlpha I.tiles.length).loc a →
          t'.2.1.getD p.val 0 = (eG s p).val) →
        t' = t) →
      G.stepEntry (gridActEquiv I.tiles.length a).val (stateVec (eG s)) = some t := by
    intro t htmem ht1 htloc huniq
    rw [FinAsynSafetyGame.stepEntry_eq]
    refine find?_eq_some_of_unique htmem ?_ ?_
    · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_true_eq]
      refine ⟨ht1, fun p hp => ?_⟩
      by_cases hpm : maskInLoc 6 G.locMask (gridActEquiv I.tiles.length a).val p = true
      · refine Or.inr ?_
        have hloc := htloc ⟨p, hp⟩ ((hloc_iff ⟨p, hp⟩).1 hpm)
        rw [stateVec_getD (eG s) ⟨p, hp⟩]; exact hloc
      · exact Or.inl (Bool.eq_false_iff.2 hpm)
    · intro t' ht'mem ht'pred
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_true_eq] at ht'pred
      refine huniq t' ht'mem ht'pred.1 fun p hp => ?_
      have hpm : maskInLoc 6 G.locMask (gridActEquiv I.tiles.length a).val p.val = true :=
        (hloc_iff p).2 hp
      rcases ht'pred.2 p.val p.isLt with hfalse | ⟨h1, _⟩
      · exact absurd hpm (by rw [hfalse]; decide)
      · rwa [stateVec_getD (eG s) p] at h1
  have hother_iff :
      (∀ p : GridProc, p ∉ (gridAlpha I.tiles.length).loc a → s' p = s p) ↔
      (∀ p : GridProc, maskInLoc 6 G.locMask (gridActEquiv I.tiles.length a).val p.val ≠ true →
        eG s' p = eG s p) := by
    constructor
    · intro h p hp; exact congrArg (gridLocalEquiv I p) (h p fun hmem => hp ((hloc_iff p).2 hmem))
    · intro h p hp; exact (gridLocalEquiv I p).injective (h p fun hmem => hp ((hloc_iff p).1 hmem))
  have hx1_eq : ∀ (v w : X1State I.tiles.length),
      (x1Equiv I.tiles.length v).val = (x1Equiv I.tiles.length w).val → v = w :=
    fun _ _ h => (x1Equiv I.tiles.length).injective (Fin.ext h)
  have hy1_eq : ∀ (v w : Y1State), (y1Equiv v).val = (y1Equiv w).val → v = w :=
    fun _ _ h => y1Equiv.injective (Fin.ext h)
  have hx2_eq : ∀ (v w : X2State I.tiles.length),
      (x2Equiv I.tiles.length v).val = (x2Equiv I.tiles.length w).val → v = w :=
    fun _ _ h => (x2Equiv I.tiles.length).injective (Fin.ext h)
  have hy2_eq : ∀ (v w : Y2State), (y2Equiv v).val = (y2Equiv w).val → v = w :=
    fun _ _ h => y2Equiv.injective (Fin.ext h)
  have hrl_eq : ∀ (v w : RelayState), (relayEquiv v).val = (relayEquiv w).val → v = w :=
    fun _ _ h => relayEquiv.injective (Fin.ext h)
  cases a with
  | actC =>
    constructor
    · rintro ⟨hother, hs2, hs4, hs2', hs4'⟩
      refine ⟨(0, [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0]), ?_, ?_, hother_iff.1 hother⟩
      · refine hmkFind _ (by simp [gridTrans, gridStaticTrans]) rfl ?_ ?_
        · intro ⟨i, hi⟩ hp; match i, hi with
          | 2, _ => exact ⟨by change 0 = (x2Equiv _ (s pX2)).val; rw [hs2]; rfl,
              by rw [hsz.2.2.1]; simp only [List.getD_cons_succ, List.getD_cons_zero]; omega⟩
          | 4, _ => exact ⟨by change 0 = (relayEquiv (s pRx)).val; rw [hs4]; rfl,
              by rw [hsz.2.2.2.2.1]; simp only [List.getD_cons_succ, List.getD_cons_zero]; omega⟩
          | 0, _ | 1, _ | 3, _ | 5, _ => simp [pX2_eq, pRx_eq] at hp
        · intro t' ht' ht1 _; exact mem_gridTrans_of_fst ht' ht1
      · intro ⟨i, hi⟩ hpm; have hp := (hloc_iff ⟨i, hi⟩).1 hpm; match i, hi with
        | 2, _ => change (x2Equiv _ (s' pX2)).val = 0; rw [hs2']; rfl
        | 4, _ => change (relayEquiv (s' pRx)).val = 1; rw [hs4']; rfl
        | 0, _ | 1, _ | 3, _ | 5, _ => simp [pX2_eq, pRx_eq] at hp
    · rintro ⟨t, hfind, hloc_eq, hother⟩
      obtain ⟨htmem, ht1, htloc⟩ := hcheck t hfind
      have ht_eq := mem_gridTrans_of_fst htmem ht1
      rw [ht_eq] at htloc hloc_eq
      exact ⟨hother_iff.2 hother,
        hx2_eq _ .count (htloc pX2 (by simp)).1.symm,
        hrl_eq _ .even (htloc pRx (by simp)).1.symm,
        hx2_eq _ .count (hloc_eq pX2 ((hloc_iff pX2).2 (by simp))),
        hrl_eq _ .odd (hloc_eq pRx ((hloc_iff pRx).2 (by simp)))⟩
  | actA =>
    constructor
    · rintro ⟨hother, ⟨b, hs0⟩, hs4, hs0', hs4'⟩
      refine ⟨(1, [b.toNat, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0]), ?_, ?_, hother_iff.1 hother⟩
      · refine hmkFind _ (by cases b <;> simp [gridTrans, gridStaticTrans]) rfl ?_ ?_
        · intro ⟨i, hi⟩ hp; match i, hi with
          | 0, _ => exact ⟨by change b.toNat = (x1Equiv _ (s pX1)).val; rw [hs0]; cases b <;> rfl,
              by rw [hsz.1]; simp only [List.getD_cons_zero]; omega⟩
          | 4, _ => exact ⟨by change 1 = (relayEquiv (s pRx)).val; rw [hs4]; rfl,
              by rw [hsz.2.2.2.2.1]; simp only [List.getD_cons_succ, List.getD_cons_zero]; omega⟩
          | 1, _ | 2, _ | 3, _ | 5, _ => simp [pX1_eq, pRx_eq] at hp
        · intro t' ht' ht1 htloc'
          have hq0 : t'.2.1.getD 0 0 = (x1Equiv I.tiles.length (.count b)).val := by
            rw [← hs0]; exact htloc' pX1 (by simp)
          rcases mem_gridTrans_of_fst ht' ht1 with rfl | rfl <;>
            (cases b <;> simp [x1Equiv] at hq0 ⊢)
      · intro ⟨i, hi⟩ hpm; have hp := (hloc_iff ⟨i, hi⟩).1 hpm; match i, hi with
        | 0, _ => change (x1Equiv _ (s' pX1)).val = 1; rw [hs0']; rfl
        | 4, _ => change (relayEquiv (s' pRx)).val = 0; rw [hs4']; rfl
        | 1, _ | 2, _ | 3, _ | 5, _ => simp [pX1_eq, pRx_eq] at hp
    · rintro ⟨t, hfind, hloc_eq, hother⟩
      obtain ⟨htmem, ht1, htloc⟩ := hcheck t hfind
      rcases mem_gridTrans_of_fst htmem ht1 with rfl | rfl
      · exact ⟨hother_iff.2 hother, ⟨false, hx1_eq _ (.count false)
          (htloc pX1 (by simp)).1.symm⟩,
          hrl_eq _ .odd (htloc pRx (by simp)).1.symm,
          hx1_eq _ (.count true) (hloc_eq pX1 ((hloc_iff pX1).2 (by simp))),
          hrl_eq _ .even (hloc_eq pRx ((hloc_iff pRx).2 (by simp)))⟩
      · exact ⟨hother_iff.2 hother, ⟨true, hx1_eq _ (.count true)
          (htloc pX1 (by simp)).1.symm⟩,
          hrl_eq _ .odd (htloc pRx (by simp)).1.symm,
          hx1_eq _ (.count true) (hloc_eq pX1 ((hloc_iff pX1).2 (by simp))),
          hrl_eq _ .even (hloc_eq pRx ((hloc_iff pRx).2 (by simp)))⟩
  | actD =>
    constructor
    · rintro ⟨hother, hs3, hs5, hs3', hs5'⟩
      refine ⟨(2, [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1]), ?_, ?_, hother_iff.1 hother⟩
      · refine hmkFind _ (by simp [gridTrans, gridStaticTrans]) rfl ?_ ?_
        · intro ⟨i, hi⟩ hp; match i, hi with
          | 3, _ => exact ⟨by change 0 = (y2Equiv (s pY2)).val; rw [hs3]; rfl,
              by rw [hsz.2.2.2.1]; simp only [List.getD_cons_succ, List.getD_cons_zero]; omega⟩
          | 5, _ => exact ⟨by change 0 = (relayEquiv (s pRy)).val; rw [hs5]; rfl,
              by rw [hsz.2.2.2.2.2]; simp only [List.getD_cons_succ, List.getD_cons_zero]; omega⟩
          | 0, _ | 1, _ | 2, _ | 4, _ => simp [pY2_eq, pRy_eq] at hp
        · intro t' ht' ht1 _; exact mem_gridTrans_of_fst ht' ht1
      · intro ⟨i, hi⟩ hpm; have hp := (hloc_iff ⟨i, hi⟩).1 hpm; match i, hi with
        | 3, _ => change (y2Equiv (s' pY2)).val = 0; rw [hs3']; rfl
        | 5, _ => change (relayEquiv (s' pRy)).val = 1; rw [hs5']; rfl
        | 0, _ | 1, _ | 2, _ | 4, _ => simp [pY2_eq, pRy_eq] at hp
    · rintro ⟨t, hfind, hloc_eq, hother⟩
      obtain ⟨htmem, ht1, htloc⟩ := hcheck t hfind
      have ht_eq := mem_gridTrans_of_fst htmem ht1
      rw [ht_eq] at htloc hloc_eq
      exact ⟨hother_iff.2 hother,
        hy2_eq _ .count (htloc pY2 (by simp)).1.symm,
        hrl_eq _ .even (htloc pRy (by simp)).1.symm,
        hy2_eq _ .count (hloc_eq pY2 ((hloc_iff pY2).2 (by simp))),
        hrl_eq _ .odd (hloc_eq pRy ((hloc_iff pRy).2 (by simp)))⟩
  | actB =>
    constructor
    · rintro ⟨hother, ⟨b, hs1⟩, hs5, hs1', hs5'⟩
      refine ⟨(3, [0, b.toNat, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0]), ?_, ?_, hother_iff.1 hother⟩
      · refine hmkFind _ (by cases b <;> simp [gridTrans, gridStaticTrans]) rfl ?_ ?_
        · intro ⟨i, hi⟩ hp; match i, hi with
          | 1, _ => exact ⟨by change b.toNat = (y1Equiv (s pY1)).val; rw [hs1]; cases b <;> rfl,
              by rw [hsz.2.1]; simp only [List.getD_cons_succ, List.getD_cons_zero]; omega⟩
          | 5, _ => exact ⟨by change 1 = (relayEquiv (s pRy)).val; rw [hs5]; rfl,
              by rw [hsz.2.2.2.2.2]; simp only [List.getD_cons_succ, List.getD_cons_zero]; omega⟩
          | 0, _ | 2, _ | 3, _ | 4, _ => simp [pY1_eq, pRy_eq] at hp
        · intro t' ht' ht1 htloc'
          have hq1 : t'.2.1.getD 1 0 = (y1Equiv (.count b)).val := by
            rw [← hs1]; exact htloc' pY1 (by simp)
          rcases mem_gridTrans_of_fst ht' ht1 with rfl | rfl <;>
            (cases b <;> simp [y1Equiv] at hq1 ⊢)
      · intro ⟨i, hi⟩ hpm; have hp := (hloc_iff ⟨i, hi⟩).1 hpm; match i, hi with
        | 1, _ => change (y1Equiv (s' pY1)).val = 1; rw [hs1']; rfl
        | 5, _ => change (relayEquiv (s' pRy)).val = 0; rw [hs5']; rfl
        | 0, _ | 2, _ | 3, _ | 4, _ => simp [pY1_eq, pRy_eq] at hp
    · rintro ⟨t, hfind, hloc_eq, hother⟩
      obtain ⟨htmem, ht1, htloc⟩ := hcheck t hfind
      rcases mem_gridTrans_of_fst htmem ht1 with rfl | rfl
      · exact ⟨hother_iff.2 hother, ⟨false, hy1_eq _ (.count false)
          (htloc pY1 (by simp)).1.symm⟩,
          hrl_eq _ .odd (htloc pRy (by simp)).1.symm,
          hy1_eq _ (.count true) (hloc_eq pY1 ((hloc_iff pY1).2 (by simp))),
          hrl_eq _ .even (hloc_eq pRy ((hloc_iff pRy).2 (by simp)))⟩
      · exact ⟨hother_iff.2 hother, ⟨true, hy1_eq _ (.count true)
          (htloc pY1 (by simp)).1.symm⟩,
          hrl_eq _ .odd (htloc pRy (by simp)).1.symm,
          hy1_eq _ (.count true) (hloc_eq pY1 ((hloc_iff pY1).2 (by simp))),
          hrl_eq _ .even (hloc_eq pRy ((hloc_iff pRy).2 (by simp)))⟩
  | sync1 =>
    constructor
    · rintro ⟨hother, bx, by_, hs0, hs1, hs0', hs1'⟩
      let d0 : ℕ := if !bx && !by_ then 3 else 2
      refine ⟨(4, [bx.toNat, by_.toNat, 0, 0, 0, 0], [d0, 2, 0, 0, 0, 0]),
        ?_, ?_, hother_iff.1 hother⟩
      · refine hmkFind _ (by cases bx <;> cases by_ <;> simp [d0, gridTrans, gridStaticTrans]) rfl
          ?_ ?_
        · intro ⟨i, hi⟩ hp; match i, hi with
          | 0, _ => exact ⟨by change bx.toNat = (x1Equiv _ (s pX1)).val; rw [hs0]; cases bx <;> rfl,
              by rw [hsz.1]; simp only [List.getD_cons_zero, d0]; split_ifs <;> omega⟩
          | 1, _ => exact ⟨by change by_.toNat = (y1Equiv (s pY1)).val; rw [hs1]; cases by_ <;> rfl,
              by rw [hsz.2.1]; simp only [List.getD_cons_succ, List.getD_cons_zero]; omega⟩
          | 2, _ | 3, _ | 4, _ | 5, _ => simp [pX1_eq, pY1_eq] at hp
        · intro t' ht' ht1 htloc'
          have hq0 : t'.2.1.getD 0 0 = (x1Equiv I.tiles.length (.count bx)).val := by
            rw [← hs0]; exact htloc' pX1 (by simp)
          have hq1 : t'.2.1.getD 1 0 = (y1Equiv (.count by_)).val := by
            rw [← hs1]; exact htloc' pY1 (by simp)
          rcases mem_gridTrans_of_fst ht' ht1 with rfl | rfl | rfl | rfl <;>
            (cases bx <;> cases by_ <;> simp [d0, x1Equiv, y1Equiv] at hq0 hq1 ⊢)
      · intro ⟨i, hi⟩ hpm; have hp := (hloc_iff ⟨i, hi⟩).1 hpm; match i, hi with
        | 0, _ => change (x1Equiv _ (s' pX1)).val = d0; rw [hs0']; cases bx <;> cases by_ <;> rfl
        | 1, _ => change (y1Equiv (s' pY1)).val = 2; rw [hs1']; rfl
        | 2, _ | 3, _ | 4, _ | 5, _ => simp [pX1_eq, pY1_eq] at hp
    · rintro ⟨t, hfind, hloc_eq, hother⟩
      obtain ⟨htmem, ht1, htloc⟩ := hcheck t hfind
      rcases mem_gridTrans_of_fst htmem ht1 with rfl | rfl | rfl | rfl
      · exact ⟨hother_iff.2 hother, false, false,
          hx1_eq _ (.count false) (htloc pX1 (by simp)).1.symm,
          hy1_eq _ (.count false) (htloc pY1 (by simp)).1.symm,
          hx1_eq _ (.ready true) (hloc_eq pX1 ((hloc_iff pX1).2 (by simp))),
          hy1_eq _ .done (hloc_eq pY1 ((hloc_iff pY1).2 (by simp)))⟩
      · exact ⟨hother_iff.2 hother, false, true,
          hx1_eq _ (.count false) (htloc pX1 (by simp)).1.symm,
          hy1_eq _ (.count true) (htloc pY1 (by simp)).1.symm,
          hx1_eq _ (.ready false) (hloc_eq pX1 ((hloc_iff pX1).2 (by simp))),
          hy1_eq _ .done (hloc_eq pY1 ((hloc_iff pY1).2 (by simp)))⟩
      · exact ⟨hother_iff.2 hother, true, false,
          hx1_eq _ (.count true) (htloc pX1 (by simp)).1.symm,
          hy1_eq _ (.count false) (htloc pY1 (by simp)).1.symm,
          hx1_eq _ (.ready false) (hloc_eq pX1 ((hloc_iff pX1).2 (by simp))),
          hy1_eq _ .done (hloc_eq pY1 ((hloc_iff pY1).2 (by simp)))⟩
      · exact ⟨hother_iff.2 hother, true, true,
          hx1_eq _ (.count true) (htloc pX1 (by simp)).1.symm,
          hy1_eq _ (.count true) (htloc pY1 (by simp)).1.symm,
          hx1_eq _ (.ready false) (hloc_eq pX1 ((hloc_iff pX1).2 (by simp))),
          hy1_eq _ .done (hloc_eq pY1 ((hloc_iff pY1).2 (by simp)))⟩
  | sync2 =>
    constructor
    · rintro ⟨hother, hs2, hs3, hs2', hs3'⟩
      refine ⟨(5, [0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0]), ?_, ?_, hother_iff.1 hother⟩
      · refine hmkFind _ (by simp [gridTrans, gridStaticTrans]) rfl ?_ ?_
        · intro ⟨i, hi⟩ hp; match i, hi with
          | 2, _ => exact ⟨by change 0 = (x2Equiv _ (s pX2)).val; rw [hs2]; rfl,
              by rw [hsz.2.2.1]; simp only [List.getD_cons_succ, List.getD_cons_zero]; omega⟩
          | 3, _ => exact ⟨by change 0 = (y2Equiv (s pY2)).val; rw [hs3]; rfl,
              by rw [hsz.2.2.2.1]; simp only [List.getD_cons_succ, List.getD_cons_zero]; omega⟩
          | 0, _ | 1, _ | 4, _ | 5, _ => simp [pX2_eq, pY2_eq] at hp
        · intro t' ht' ht1 _; exact mem_gridTrans_of_fst ht' ht1
      · intro ⟨i, hi⟩ hpm; have hp := (hloc_iff ⟨i, hi⟩).1 hpm; match i, hi with
        | 2, _ => change (x2Equiv _ (s' pX2)).val = 1; rw [hs2']; rfl
        | 3, _ => change (y2Equiv (s' pY2)).val = 1; rw [hs3']; rfl
        | 0, _ | 1, _ | 4, _ | 5, _ => simp [pX2_eq, pY2_eq] at hp
    · rintro ⟨t, hfind, hloc_eq, hother⟩
      obtain ⟨htmem, ht1, htloc⟩ := hcheck t hfind
      have ht_eq := mem_gridTrans_of_fst htmem ht1
      rw [ht_eq] at htloc hloc_eq
      exact ⟨hother_iff.2 hother,
        hx2_eq _ .count (htloc pX2 (by simp)).1.symm,
        hy2_eq _ .count (htloc pY2 (by simp)).1.symm,
        hx2_eq _ .ready (hloc_eq pX2 ((hloc_iff pX2).2 (by simp))),
        hy2_eq _ .done (hloc_eq pY2 ((hloc_iff pY2).2 (by simp)))⟩
  | pick1 k =>
    constructor
    · rintro ⟨hother, o, hs0, hs0'⟩
      let src0 : ℕ := if o then 3 else 2
      let dst0 : ℕ := if o then 4 + I.tiles.length + k.val else 4 + k.val
      refine ⟨(6 + k.val, [src0, 0, 0, 0, 0, 0], [dst0, 0, 0, 0, 0, 0]),
        ?_, ?_, hother_iff.1 hother⟩
      · have hmem : (6 + k.val, [src0, 0, 0, 0, 0, 0], [dst0, 0, 0, 0, 0, 0]) ∈
            gridTrans I.tiles.length := by
          simp only [gridTrans, gridPick1Trans, List.mem_append, List.mem_flatMap, List.mem_range,
            List.mem_cons, List.not_mem_nil, or_false]
          refine Or.inl (Or.inr ⟨k.val, k.isLt, ?_⟩)
          cases o <;> simp [src0, dst0]
        refine hmkFind _ hmem (by simp [gridActEquiv, gridActToFin]; omega) ?_ ?_
        · intro ⟨i, hi⟩ hp; match i, hi with
          | 0, _ => exact ⟨by change src0 = (x1Equiv _ (s pX1)).val; rw [hs0]; cases o <;> rfl,
              by rw [hsz.1]; simp only [List.getD_cons_zero, dst0]; split_ifs <;> omega⟩
          | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp [pX1_eq] at hp
        · intro t' ht' ht1 htloc'
          have hq0 : t'.2.1.getD 0 0 = (x1Equiv I.tiles.length (.ready o)).val := by
            rw [← hs0]; exact htloc' pX1 (by simp)
          rcases mem_gridTrans_of_fst ht' ht1 with rfl | rfl <;>
            (cases o <;> simp [src0, dst0, x1Equiv] at hq0 ⊢)
      · intro ⟨i, hi⟩ hpm; have hp := (hloc_iff ⟨i, hi⟩).1 hpm; match i, hi with
        | 0, _ =>
          change (x1Equiv _ (s' pX1)).val = dst0
          rw [hs0']; cases o <;> simp [dst0, x1Equiv] <;> omega
        | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp [pX1_eq] at hp
    · rintro ⟨t, hfind, hloc_eq, hother⟩
      obtain ⟨htmem, ht1, htloc⟩ := hcheck t hfind
      rcases mem_gridTrans_of_fst htmem ht1 with rfl | rfl
      · refine ⟨hother_iff.2 hother, false,
          hx1_eq _ (.ready false) (htloc pX1 (by simp)).1.symm,
          hx1_eq _ (.picked false k) ?_⟩
        have h := hloc_eq pX1 ((hloc_iff pX1).2 (by simp))
        change (x1Equiv _ (s' pX1)).val = 4 + k.val at h
        change (x1Equiv _ (s' pX1)).val = k.val + 4
        omega
      · refine ⟨hother_iff.2 hother, true,
          hx1_eq _ (.ready true) (htloc pX1 (by simp)).1.symm,
          hx1_eq _ (.picked true k) ?_⟩
        have h := hloc_eq pX1 ((hloc_iff pX1).2 (by simp))
        change (x1Equiv _ (s' pX1)).val = 4 + I.tiles.length + k.val at h
        change (x1Equiv _ (s' pX1)).val = I.tiles.length + k.val + 4
        omega
  | pick2 k =>
    constructor
    · rintro ⟨hother, hs2, hs2'⟩
      refine ⟨(6 + I.tiles.length + k.val, [0, 0, 1, 0, 0, 0], [0, 0, 2 + k.val, 0, 0, 0]),
        ?_, ?_, hother_iff.1 hother⟩
      · have hmem : (6 + I.tiles.length + k.val, [0, 0, 1, 0, 0, 0], [0, 0, 2 + k.val, 0, 0, 0]) ∈
            gridTrans I.tiles.length := by
          simp only [gridTrans, gridPick2Trans, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inr ⟨k.val, k.isLt, rfl⟩
        refine hmkFind _ hmem (by simp [gridActEquiv, gridActToFin]; omega) ?_ ?_
        · intro ⟨i, hi⟩ hp; match i, hi with
          | 2, _ => exact ⟨by change 1 = (x2Equiv _ (s pX2)).val; rw [hs2]; rfl,
              by rw [hsz.2.2.1]; simp only [List.getD_cons_succ, List.getD_cons_zero]; omega⟩
          | 0, _ | 1, _ | 3, _ | 4, _ | 5, _ => simp [pX2_eq] at hp
        · intro t' ht' ht1 _; exact mem_gridTrans_of_fst ht' ht1
      · intro ⟨i, hi⟩ hpm; have hp := (hloc_iff ⟨i, hi⟩).1 hpm; match i, hi with
        | 2, _ =>
          change (x2Equiv _ (s' pX2)).val = 2 + k.val
          rw [hs2']; simp [x2Equiv]; omega
        | 0, _ | 1, _ | 3, _ | 4, _ | 5, _ => simp [pX2_eq] at hp
    · rintro ⟨t, hfind, hloc_eq, hother⟩
      obtain ⟨htmem, ht1, htloc⟩ := hcheck t hfind
      have ht_eq := mem_gridTrans_of_fst htmem ht1
      rw [ht_eq] at htloc hloc_eq
      refine ⟨hother_iff.2 hother,
        hx2_eq _ .ready (htloc pX2 (by simp)).1.symm,
        hx2_eq _ (.picked k) ?_⟩
      have h := hloc_eq pX2 ((hloc_iff pX2).2 (by simp))
      change (x2Equiv _ (s' pX2)).val = 2 + k.val at h
      change (x2Equiv _ (s' pX2)).val = k.val + 2
      omega

/-! ### Safe-State Equivalence and Final Reduction -/

private theorem finGridAsynGame_safe_iff (I : Cslib.WangTile.SeededInstance)
    (s : (gridDAA I.tiles.length).GlobalState) :
    (fun p => gridLocalEquiv I p (s p)) ∈ (finGridAsynGame I).toSafe ↔ s ∈ gridSafe I := by
  let eG : (finGridAsynGame I).toDAA.GlobalState := fun p => gridLocalEquiv I p (s p)
  rw [FinAsynSafetyGame.mem_toSafe_iff]
  change stateVec eG ∈ gridSafeList I ↔ s ∈ gridSafe I
  rw [gridSafeList, List.mem_filter, mem_listProd_iff, gridSafe_iff]
  have hprod : stateVec eG ∈ listProd [List.range (4 + 2 * I.tiles.length), List.range 3,
      List.range (2 + I.tiles.length), List.range 2, List.range 2, List.range 2] := by
    rw [mem_listProd_iff]
    refine ⟨stateVec_length eG, fun i hi => ?_⟩
    have hget := stateVec_getD eG ⟨i, hi⟩
    match i, hi with
    | 0, _ => rw [hget]; exact List.mem_range.2 (x1Equiv I.tiles.length (s pX1)).isLt
    | 1, _ => rw [hget]; exact List.mem_range.2 (y1Equiv (s pY1)).isLt
    | 2, _ => rw [hget]; exact List.mem_range.2 (x2Equiv I.tiles.length (s pX2)).isLt
    | 3, _ => rw [hget]; exact List.mem_range.2 (y2Equiv (s pY2)).isLt
    | 4, _ => rw [hget]; exact List.mem_range.2 (relayEquiv (s pRx)).isLt
    | 5, _ => rw [hget]; exact List.mem_range.2 (relayEquiv (s pRy)).isLt
  rw [and_iff_right (mem_listProd_iff.1 hprod)]
  have hget0 : (stateVec eG).getD 0 0 = (x1Equiv I.tiles.length (s pX1)).val := stateVec_getD eG pX1
  have hget2 : (stateVec eG).getD 2 0 = (x2Equiv I.tiles.length (s pX2)).val := stateVec_getD eG pX2
  have hget4 : (stateVec eG).getD 4 0 = (relayEquiv (s pRx)).val := stateVec_getD eG pRx
  have hget5 : (stateVec eG).getD 5 0 = (relayEquiv (s pRy)).val := stateVec_getD eG pRy
  have htile_getD : ∀ k : Fin I.tiles.length, I.tiles.getD k.val dummyTile = I.tiles[k] :=
    fun k => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt, Option.getD_some]; rfl
  unfold isGridSafeVec
  rw [hget0, hget2, hget4, hget5]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨hseed, h1⟩, h2⟩
    refine ⟨hseed, ?_, ?_⟩
    · intro k₁ hk₁
      have hval : (x1Equiv I.tiles.length (s pX1)).val = I.tiles.length + k₁.val + 4 := by
        rw [hk₁]; rfl
      rw [hval] at h1
      rcases h1 with hlt | heq
      · omega
      · have hsub : I.tiles.length + k₁.val + 4 - (4 + I.tiles.length) = k₁.val := by omega
        rwa [hsub, htile_getD] at heq
    · intro o k₁ k₂ hp1 hp2
      have hv2 : (x2Equiv I.tiles.length (s pX2)).val = k₂.val + 2 := by rw [hp2]; rfl
      have hsub2 : k₂.val + 2 - 2 = k₂.val := by omega
      cases o with
      | false =>
        have hv1 : (x1Equiv I.tiles.length (s pX1)).val = k₁.val + 4 := by rw [hp1]; rfl
        have hk1_lt : k₁.val + 4 < 4 + I.tiles.length := by omega
        have hsub1 : k₁.val + 4 - 4 = k₁.val := by omega
        rw [hv1, hv2] at h2
        rcases h2 with (h | h) | h3
        · omega
        · omega
        · rw [ite_eq_left_iff.2 (fun hn => absurd hk1_lt hn), hsub1, hsub2, htile_getD,
            htile_getD] at h3
          cases hrx : s pRx <;> cases hry : s pRy
          · simpa [hrx, hry, relayEquiv] using h3
          · simpa [hrx, hry, relayEquiv] using h3
          · simpa [hrx, hry, relayEquiv] using h3
          · trivial
      | true =>
        have hv1 : (x1Equiv I.tiles.length (s pX1)).val = I.tiles.length + k₁.val + 4 := by
          rw [hp1]; rfl
        have hk1_nlt : ¬ (I.tiles.length + k₁.val + 4 < 4 + I.tiles.length) := by omega
        have hsub1 : I.tiles.length + k₁.val + 4 - (4 + I.tiles.length) = k₁.val := by omega
        rw [hv1, hv2] at h2
        rcases h2 with (h | h) | h3
        · omega
        · omega
        · rw [ite_eq_right_iff.2 (fun h => absurd h hk1_nlt), hsub1, hsub2, htile_getD,
            htile_getD] at h3
          cases hrx : s pRx <;> cases hry : s pRy
          · simpa [hrx, hry, relayEquiv] using h3
          · simpa [hrx, hry, relayEquiv] using h3
          · simpa [hrx, hry, relayEquiv] using h3
          · trivial
  · rintro ⟨hseed, h1, h2⟩
    refine ⟨⟨hseed, ?_⟩, ?_⟩
    · cases hq : s pX1 with
      | count b =>
        left
        cases b
        · simp [x1Equiv]
        · have : (x1Equiv I.tiles.length (.count true)).val = 1 := rfl
          omega
      | ready b =>
        left
        cases b
        · have : (x1Equiv I.tiles.length (.ready false)).val = 2 := rfl
          omega
        · have : (x1Equiv I.tiles.length (.ready true)).val = 3 := rfl
          omega
      | picked o k₁ =>
        cases o with
        | false =>
          left
          have hv1 : (x1Equiv I.tiles.length (.picked false k₁)).val = k₁.val + 4 := rfl
          rw [hv1]; omega
        | true =>
          right
          have hv1 : (x1Equiv I.tiles.length (.picked true k₁)).val =
              I.tiles.length + k₁.val + 4 := rfl
          have hsub : I.tiles.length + k₁.val + 4 - (4 + I.tiles.length) = k₁.val := by omega
          rw [hv1, hsub, htile_getD]; exact h1 k₁ hq
    · cases hq1 : s pX1 with
      | count b => cases b <;> left <;> left <;> simp [x1Equiv]
      | ready b => cases b <;> left <;> left <;> simp [x1Equiv]
      | picked o k₁ =>
        cases hq2 : s pX2 with
        | count => left; right; simp [x2Equiv]
        | ready => left; right; simp [x2Equiv]
        | picked k₂ =>
          right
          have hmatch := h2 o k₁ k₂ hq1 hq2
          have hv2 : (x2Equiv I.tiles.length (.picked k₂)).val = k₂.val + 2 := rfl
          have hsub2 : k₂.val + 2 - 2 = k₂.val := by omega
          cases o with
          | false =>
            have hv1 : (x1Equiv I.tiles.length (.picked false k₁)).val = k₁.val + 4 := rfl
            have hk1_lt : k₁.val + 4 < 4 + I.tiles.length := by omega
            have hsub1 : k₁.val + 4 - 4 = k₁.val := by omega
            rw [hv1, hv2, ite_eq_left_iff.2 (fun hn => absurd hk1_lt hn), hsub1, hsub2,
              htile_getD, htile_getD]
            cases hrx : s pRx <;> cases hry : s pRy
            · simpa [hrx, hry, relayEquiv] using hmatch
            · simpa [hrx, hry, relayEquiv] using hmatch
            · simpa [hrx, hry, relayEquiv] using hmatch
            · simp [relayEquiv]
          | true =>
            have hv1 : (x1Equiv I.tiles.length (.picked true k₁)).val =
                I.tiles.length + k₁.val + 4 := rfl
            have hk1_nlt : ¬ (I.tiles.length + k₁.val + 4 < 4 + I.tiles.length) := by omega
            have hsub1 : I.tiles.length + k₁.val + 4 - (4 + I.tiles.length) = k₁.val := by omega
            rw [hv1, hv2, ite_eq_right_iff.2 (fun h => absurd h hk1_nlt), hsub1, hsub2,
              htile_getD, htile_getD]
            cases hrx : s pRx <;> cases hry : s pRy
            · simpa [hrx, hry, relayEquiv] using hmatch
            · simpa [hrx, hry, relayEquiv] using hmatch
            · simpa [hrx, hry, relayEquiv] using hmatch
            · simp [relayEquiv]

/-- Exact semantic equivalence between the finite encoded 6-process asynchronous safety game
`finGridAsynGame I` and the seeded Wang-tiling problem `TilesQuadrant I`. -/
theorem finGridAsynGame_hasWinningStrategy_iff (I : Cslib.WangTile.SeededInstance) :
    (finGridAsynGame I).HasWinningStrategy ↔ Cslib.WangTile.TilesQuadrant I := by
  rw [← gridAsynGame_hasWinningStrategy_iff I, FinAsynSafetyGame.hasWinningStrategy_iff]
  symm
  refine AsynGame.hasWinningStrategy_deadlockFree_iff_of_equiv
    (gridActEquiv I.tiles.length) (finGridAsynGame_loc I) (gridLocalEquiv I)
    (finGridAsynGame_step_iff I) ?_ ?_ (finGridAsynGame_safe_iff I)
  · funext ⟨i, hi⟩
    apply Fin.ext
    rw [FinAsynSafetyGame.toInit_val]
    match i, hi with
    | 0, _ =>
      change 0 % localSizeAt (gridNumStates I.tiles.length) 0 =
        (x1Equiv I.tiles.length (gridInit I.tiles.length pX1)).val
      rw [gridInit_eq_canonState, gridCanonState_pX1]; simp [x1Equiv]
    | 1, _ =>
      change 0 % localSizeAt (gridNumStates I.tiles.length) 1 =
        (y1Equiv (gridInit I.tiles.length pY1)).val
      rw [gridInit_eq_canonState, gridCanonState_pY1]; simp [y1Equiv]
    | 2, _ =>
      change 0 % localSizeAt (gridNumStates I.tiles.length) 2 =
        (x2Equiv I.tiles.length (gridInit I.tiles.length pX2)).val
      rw [gridInit_eq_canonState, gridCanonState_pX2]; simp [x2Equiv]
    | 3, _ =>
      change 0 % localSizeAt (gridNumStates I.tiles.length) 3 =
        (y2Equiv (gridInit I.tiles.length pY2)).val
      rw [gridInit_eq_canonState, gridCanonState_pY2]; simp [y2Equiv]
    | 4, _ =>
      change 0 % localSizeAt (gridNumStates I.tiles.length) 4 =
        (relayEquiv (gridInit I.tiles.length pRx)).val
      rw [gridInit_eq_canonState, gridCanonState_pRx]; simp [relayEquiv]
    | 5, _ =>
      change 0 % localSizeAt (gridNumStates I.tiles.length) 5 =
        (relayEquiv (gridInit I.tiles.length pRy)).val
      rw [gridInit_eq_canonState, gridCanonState_pRy]; simp [relayEquiv]
  · intro a
    rw [FinAsynSafetyGame.toIsEnv_iff, gridIsEnv_iff]
    cases a with
    | actC | actA | actD | actB | sync1 | sync2 =>
      change (gridIsEnvList I.tiles.length).getD (gridActToFin I.tiles.length _).val false =
        true ↔ _
      simp [gridIsEnvList, gridActToFin]
    | pick1 k =>
      have hlt : k.val + 6 < (gridIsEnvList I.tiles.length).length := by
        simp only [gridIsEnvList, List.length_append, List.length_map, List.length_range,
          List.length_cons, List.length_nil]
        omega
      have hget : (gridIsEnvList I.tiles.length).getD (k.val + 6) false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        simp only [gridIsEnvList]
        rw [List.getElem_append_right (by simp)]
        simp
      change (gridIsEnvList I.tiles.length).getD (k.val + 6) false = true ↔ _
      rw [hget]; simp
    | pick2 k =>
      have hlt : I.tiles.length + k.val + 6 < (gridIsEnvList I.tiles.length).length := by
        simp only [gridIsEnvList, List.length_append, List.length_map, List.length_range,
          List.length_cons, List.length_nil]
        omega
      have hget : (gridIsEnvList I.tiles.length).getD (I.tiles.length + k.val + 6) false =
          false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        simp only [gridIsEnvList]
        rw [List.getElem_append_right (by simp)]
        simp
      change (gridIsEnvList I.tiles.length).getD (I.tiles.length + k.val + 6) false = true ↔ _
      rw [hget]; simp

/-! ### Many-One Reduction and Undecidability of 6-Process Asynchronous Safety Games -/

/-- Seeded Wang quadrant tiling many-one reduces to winning strategy existence in finite
6-process deadlock-free safety asynchronous games. -/
theorem tilesQuadrant_manyOneReducible_fin6AsynSafety :
    Cslib.WangTile.TilesQuadrant ≤₀ (FinAsynSafetyGame.HasWinningStrategy (k := 6)) :=
  ⟨finGridAsynGame, primrec_finGridAsynGame.to_comp,
    fun I => (finGridAsynGame_hasWinningStrategy_iff I).symm⟩

/-- **Undecidability of finite 6-process asynchronous safety games**: there is no computable
procedure deciding whether a finite 6-process deadlock-free global safety asynchronous game
admits a winning distributed strategy. -/
theorem not_computablePred_fin6AsynSafetyGame :
    ¬ ComputablePred (FinAsynSafetyGame.HasWinningStrategy (k := 6)) := fun h =>
  Cslib.WangTile.not_computablePred_tilesQuadrant
    (h.computable_of_manyOneReducible tilesQuadrant_manyOneReducible_fin6AsynSafety)

end

end Papers.arxiv_2410_04420
