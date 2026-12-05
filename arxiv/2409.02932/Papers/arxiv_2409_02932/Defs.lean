module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryohei Miyadera, Hikaru Manabe, Aoi
   Murakami, Shoma Morimoto, "A Problem of Knot", arXiv:2409.02932 (v1),
   https://arxiv.org/abs/2409.02932. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Enumerative.PerfectMatching
public import TauCeti.KnotTheory.PDCode.Basic

/-!
# Core Definitions for Tied Six-Blades (`arXiv:2409.02932v1`)

This module formalizes the 16 tangle ends (`A1`–`E2`), their strand-pairing matrices on six
blades, common-column detection (`HasCommonColumn`), their exact planar tangle diagrams
(`tangleRawFun`), and the gluing operation producing spherical `TauCeti.PDCode` diagrams
(`gluedPDCode`).

## Main declarations

* `EndType`, `EndType.crossingCount`, `endTypeEquivFin16`: the 16 six-blade tangle end types.
* `endMatching`, `endColumns`, `HasCommonColumn`: `2 × 3` matrix matchings on `Fin 6`.
* `tangleRawFun`, `tangleNat`, `leftTangleNat`, `gluedEdgeNat`, `gluedEdgePerm`,
  `gluedCrossinglessCount`, `gluedPDCode`: tangle matchings and planar six-blade gluing.

## Source correspondence

* `main.tex`: Section 2 definitions and Figures `\label{a1}`
  through `\label{e2}` (`A1`–`E2`), plus gluing construction.

## Formalization Notes

None.

All declarations stay strictly inside `namespace Papers.arxiv_2409_02932`, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2409_02932

open TauCeti Equiv Equiv.Perm

/-- The 16 tangle types of a right end (and by horizontal reflection, left end) of six blades. -/
inductive EndType : Type
  | A1 | A2 | B1 | B2 | B3 | C1 | C2 | C3 | C4 | C5 | C6 | D1 | D2 | D3 | E1 | E2
  deriving DecidableEq, Repr

/-- Number of crossings inside an `EndType` tangle (`0`, `1`, `2`, or `3`). -/
@[expose] def EndType.crossingCount : EndType → ℕ
  | .A1 | .A2 | .B1 | .B2 | .B3 => 0
  | .C1 | .C2 | .C3 | .C4 | .C5 | .C6 => 1
  | .D1 | .D2 | .D3 => 2
  | .E1 | .E2 => 3

/-- Enumeration equivalence `EndType ≃ Fin 16`. -/
@[expose] def endTypeEquivFin16 : EndType ≃ Fin 16 where
  toFun
    | .A1 => 0  | .A2 => 1  | .B1 => 2  | .B2 => 3
    | .B3 => 4  | .C1 => 5  | .C2 => 6  | .C3 => 7
    | .C4 => 8  | .C5 => 9  | .C6 => 10 | .D1 => 11
    | .D2 => 12 | .D3 => 13 | .E1 => 14 | .E2 => 15
  invFun
    | ⟨0, _⟩  => .A1 | ⟨1, _⟩  => .A2 | ⟨2, _⟩  => .B1 | ⟨3, _⟩  => .B2
    | ⟨4, _⟩  => .B3 | ⟨5, _⟩  => .C1 | ⟨6, _⟩  => .C2 | ⟨7, _⟩  => .C3
    | ⟨8, _⟩  => .C4 | ⟨9, _⟩  => .C5 | ⟨10, _⟩ => .C6 | ⟨11, _⟩ => .D1
    | ⟨12, _⟩ => .D2 | ⟨13, _⟩ => .D3 | ⟨14, _⟩ => .E1 | _       => .E2
  left_inv e := by cases e <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `EndType` is finite. -/
instance instFintypeEndType : Fintype EndType :=
  Fintype.ofEquiv (Fin 16) endTypeEquivFin16.symm

@[simp] theorem card_endType : Fintype.card EndType = 16 := by
  rw [Fintype.card_congr endTypeEquivFin16, Fintype.card_fin]

/-! ### Matrix matchings on `Fin 6` -/

/-- The blade-pairing map `Fin 6 → Fin 6` specified by the `2 × 3` matrix of each `EndType`
(with blades `1..6` indexed `0..5`). -/
@[expose] def endMatchingFun : EndType → Fin 6 → Fin 6
  | .A1, x => match x.1 with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | _ => 4
  | .A2, x => match x.1 with | 0 => 5 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | _ => 0
  | .B1, x => match x.1 with | 0 => 1 | 1 => 0 | 2 => 5 | 3 => 4 | 4 => 3 | _ => 2
  | .B2, x => match x.1 with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 5 | _ => 4
  | .B3, x => match x.1 with | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | _ => 0
  | .C1, x => match x.1 with | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 5 | 4 => 2 | _ => 3
  | .C2, x => match x.1 with | 0 => 4 | 1 => 2 | 2 => 1 | 3 => 5 | 4 => 0 | _ => 3
  | .C3, x => match x.1 with | 0 => 4 | 1 => 5 | 2 => 3 | 3 => 2 | 4 => 0 | _ => 1
  | .C4, x => match x.1 with | 0 => 2 | 1 => 5 | 2 => 0 | 3 => 4 | 4 => 3 | _ => 1
  | .C5, x => match x.1 with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | 4 => 5 | _ => 4
  | .C6, x => match x.1 with | 0 => 5 | 1 => 3 | 2 => 4 | 3 => 1 | 4 => 2 | _ => 0
  | .D1, x => match x.1 with | 0 => 3 | 1 => 5 | 2 => 4 | 3 => 0 | 4 => 2 | _ => 1
  | .D2, x => match x.1 with | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | _ => 3
  | .D3, x => match x.1 with | 0 => 4 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 0 | _ => 2
  | .E1, x => match x.1 with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | _ => 2
  | .E2, x => match x.1 with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | _ => 2

private theorem endMatchingFun_involutive (e : EndType) (x : Fin 6) :
    endMatchingFun e (endMatchingFun e x) = x := by
  cases e <;> revert x <;> decide

private theorem endMatchingFun_ne (e : EndType) (x : Fin 6) :
    endMatchingFun e x ≠ x := by
  cases e <;> revert x <;> decide

/-- The canonical perfect matching on `Fin 6` associated to each `EndType`. -/
def endMatching (e : EndType) : PerfectMatching (Fin 6) :=
  PerfectMatching.mk
    ⟨endMatchingFun e, endMatchingFun e, endMatchingFun_involutive e,
      endMatchingFun_involutive e⟩
    (fun x ↦ endMatchingFun_involutive e x)
    (endMatchingFun_ne e)

@[simp] theorem endMatching_val_apply (e : EndType) (x : Fin 6) :
    (endMatching e).val x = endMatchingFun e x := by
  simp [endMatching]

/-- Explicit three-column matrix `(top, bottom)` for each `EndType`, matching the paper's
`2 × 3` matrices (with blades `1..6` represented as `0..5`). -/
@[expose] def endColumns : EndType → Fin 3 → Fin 6 × Fin 6
  | .A1 => ![(0, 1), (2, 3), (4, 5)]
  | .A2 => ![(0, 5), (1, 2), (3, 4)]
  | .B1 => ![(0, 1), (2, 5), (3, 4)]
  | .B2 => ![(0, 3), (1, 2), (4, 5)]
  | .B3 => ![(0, 5), (1, 4), (2, 3)]
  | .C1 => ![(0, 1), (2, 4), (3, 5)]
  | .C2 => ![(0, 4), (1, 2), (3, 5)]
  | .C3 => ![(0, 4), (1, 5), (2, 3)]
  | .C4 => ![(0, 2), (1, 5), (3, 4)]
  | .C5 => ![(0, 2), (1, 3), (4, 5)]
  | .C6 => ![(0, 5), (1, 3), (2, 4)]
  | .D1 => ![(0, 3), (1, 5), (2, 4)]
  | .D2 => ![(0, 2), (1, 4), (3, 5)]
  | .D3 => ![(0, 4), (1, 3), (2, 5)]
  | .E1 => ![(0, 3), (1, 4), (2, 5)]
  | .E2 => ![(0, 3), (1, 4), (2, 5)]

/-- Two ends have a column in common if some column `(a, b)` of `L` equals a column of `R`. -/
@[expose] def HasCommonColumn (L R : EndType) : Prop :=
  ∃ i j : Fin 3, endColumns L i = endColumns R j

theorem hasCommonColumn_iff (L R : EndType) :
    HasCommonColumn L R ↔ ∃ i j : Fin 3, endColumns L i = endColumns R j :=
  Iff.rfl

instance instDecidableHasCommonColumn (L R : EndType) : Decidable (HasCommonColumn L R) :=
  inferInstanceAs (Decidable (∃ i j : Fin 3, endColumns L i = endColumns R j))

private theorem endColumns_ne (e : EndType) (i : Fin 3) :
    (endColumns e i).1 ≠ (endColumns e i).2 := by
  cases e <;> fin_cases i <;> decide

private theorem endMatchingFun_endColumns (e : EndType) (i : Fin 3) :
    endMatchingFun e (endColumns e i).1 = (endColumns e i).2 := by
  cases e <;> fin_cases i <;> decide

private theorem exists_col_of_endMatchingFun_lt (e : EndType) (a b : Fin 6)
    (hab : a < b) (h : endMatchingFun e a = b) :
    ∃ i : Fin 3, endColumns e i = (a, b) := by
  cases e <;> fin_cases a <;> fin_cases b <;> revert hab h <;> decide

theorem hasCommonColumn_iff_exists_fixed (L R : EndType) :
    HasCommonColumn L R ↔ ∃ a b : Fin 6, a ≠ b ∧
      endMatchingFun L a = b ∧ endMatchingFun R a = b := by
  constructor
  · rintro ⟨i, j, h⟩
    refine ⟨(endColumns L i).1, (endColumns L i).2, endColumns_ne L i,
      endMatchingFun_endColumns L i, ?_⟩
    rw [h]
    exact endMatchingFun_endColumns R j
  · rintro ⟨a, b, hab, hL, hR⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · obtain ⟨i, hi⟩ := exists_col_of_endMatchingFun_lt L a b hlt hL
      obtain ⟨j, hj⟩ := exists_col_of_endMatchingFun_lt R a b hlt hR
      exact ⟨i, j, hi.trans hj.symm⟩
    · have hL' : endMatchingFun L b = a := by rw [← hL, endMatchingFun_involutive]
      have hR' : endMatchingFun R b = a := by rw [← hR, endMatchingFun_involutive]
      obtain ⟨i, hi⟩ := exists_col_of_endMatchingFun_lt L b a hgt hL'
      obtain ⟨j, hj⟩ := exists_col_of_endMatchingFun_lt R b a hgt hR'
      exact ⟨i, j, hi.trans hj.symm⟩

/-! ### Exact tangle matchings and gluing into `TauCeti.PDCode` -/

/-- Exact planar tangle matching on `Fin (6 + 4 * e.crossingCount)`: indices `0..5` represent the
six blades on the boundary and index `6 + s + 4 * c` represents slot `s : Fin 4` (CCW around the
crossing in the right-end drawing) of crossing `c : Fin e.crossingCount`. -/
@[expose] def tangleRawFun : (e : EndType) → Fin (6 + 4 * e.crossingCount) → ℕ
  | .A1, x => match x.1 with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | _ => 4
  | .A2, x => match x.1 with | 0 => 5 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | _ => 0
  | .B1, x => match x.1 with | 0 => 1 | 1 => 0 | 2 => 5 | 3 => 4 | 4 => 3 | _ => 2
  | .B2, x => match x.1 with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 5 | _ => 4
  | .B3, x => match x.1 with | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | _ => 0
  | .C1, x => match x.1 with
    | 0 => 1 | 1 => 0 | 2 => 6 | 3 => 7 | 4 => 8 | 5 => 9
    | 6 => 2 | 7 => 3 | 8 => 4 | _ => 5
  | .C2, x => match x.1 with
    | 0 => 6 | 1 => 2 | 2 => 1 | 3 => 7 | 4 => 8 | 5 => 9
    | 6 => 0 | 7 => 3 | 8 => 4 | _ => 5
  | .C3, x => match x.1 with
    | 0 => 6 | 1 => 7 | 2 => 3 | 3 => 2 | 4 => 8 | 5 => 9
    | 6 => 0 | 7 => 1 | 8 => 4 | _ => 5
  | .C4, x => match x.1 with
    | 0 => 6 | 1 => 7 | 2 => 8 | 3 => 4 | 4 => 3 | 5 => 9
    | 6 => 0 | 7 => 1 | 8 => 2 | _ => 5
  | .C5, x => match x.1 with
    | 0 => 6 | 1 => 7 | 2 => 8 | 3 => 9 | 4 => 5 | 5 => 4
    | 6 => 0 | 7 => 1 | 8 => 2 | _ => 3
  | .C6, x => match x.1 with
    | 0 => 5 | 1 => 6 | 2 => 7 | 3 => 8 | 4 => 9 | 5 => 0
    | 6 => 1 | 7 => 2 | 8 => 3 | _ => 4
  | .D1, x => match x.1 with
    | 0 => 6  | 1 => 7  | 2 => 11 | 3 => 12 | 4 => 13 | 5 => 9  | 6 => 0
    | 7 => 1  | 8 => 10 | 9 => 5  | 10 => 8 | 11 => 2 | 12 => 3 | _ => 4
  | .D2, x => match x.1 with
    | 0 => 6  | 1 => 7  | 2 => 8  | 3 => 11 | 4 => 12 | 5 => 13 | 6 => 0
    | 7 => 1  | 8 => 2  | 9 => 10 | 10 => 9 | 11 => 3 | 12 => 4 | _ => 5
  | .D3, x => match x.1 with
    | 0 => 10 | 1 => 6  | 2 => 7  | 3 => 8  | 4 => 12 | 5 => 13 | 6 => 1
    | 7 => 2  | 8 => 3  | 9 => 11 | 10 => 0 | 11 => 9 | 12 => 4 | _ => 5
  | .E1, x => match x.1 with
    | 0 => 6  | 1 => 7  | 2 => 11 | 3 => 12 | 4 => 16 | 5 => 17
    | 6 => 0  | 7 => 1  | 8 => 10 | 9 => 14 | 10 => 8 | 11 => 2
    | 12 => 3 | 13 => 15 | 14 => 9 | 15 => 13 | 16 => 4 | _ => 5
  | .E2, x => match x.1 with
    | 0 => 6  | 1 => 14 | 2 => 15 | 3 => 12 | 4 => 13 | 5 => 9
    | 6 => 0  | 7 => 17 | 8 => 10 | 9 => 5  | 10 => 8 | 11 => 16
    | 12 => 3 | 13 => 4 | 14 => 1 | 15 => 2 | 16 => 11 | _ => 7

/-- Totalized right-end tangle matching on `ℕ`. -/
@[expose] def tangleNat (e : EndType) (pos : ℕ) : ℕ :=
  if h : pos < 6 + 4 * e.crossingCount then tangleRawFun e ⟨pos, h⟩ else pos

private theorem tangleRawFun_lt (e : EndType) (x : Fin (6 + 4 * e.crossingCount)) :
    tangleRawFun e x < 6 + 4 * e.crossingCount := by
  cases e <;> revert x <;> decide

private theorem tangleNat_lt (e : EndType) {pos : ℕ} (hp : pos < 6 + 4 * e.crossingCount) :
    tangleNat e pos < 6 + 4 * e.crossingCount := by
  simpa [tangleNat, hp] using tangleRawFun_lt e ⟨pos, hp⟩

/-- Reflection across `x = 0` reverses cyclic slot order `s ↦ -s` (`0 ↦ 0, 1 ↦ 3, 2 ↦ 2, 3 ↦ 1`)
on every left-end crossing while preserving the 6 boundary blades `0..5`. -/
@[expose] def reflectLeftNat (pos : ℕ) : ℕ :=
  if pos < 6 then pos
  else 6 + ((4 - (pos - 6) % 4) % 4) + 4 * ((pos - 6) / 4)

private theorem reflectLeftNat_lt {n pos : ℕ} (hp : pos < 6 + 4 * n) :
    reflectLeftNat pos < 6 + 4 * n := by
  dsimp only [reflectLeftNat]
  split_ifs <;> omega

/-- Horizontally reflected left-end tangle matching on `ℕ`. -/
@[expose] def leftTangleNat (e : EndType) (pos : ℕ) : ℕ :=
  reflectLeftNat (tangleNat e (reflectLeftNat pos))

private theorem leftTangleNat_lt (e : EndType) {pos : ℕ} (hp : pos < 6 + 4 * e.crossingCount) :
    leftTangleNat e pos < 6 + 4 * e.crossingCount :=
  reflectLeftNat_lt (tangleNat_lt e (reflectLeftNat_lt hp))

/-- Trace a half-edge across the boundary interface between reflected left end `L` and right end
`R` until reaching a crossing slot, falling back to `default` if fuel is exhausted. -/
@[expose] def followToSlotNat (L R : EndType) (default : ℕ) : ℕ → Bool → ℕ → ℕ
  | 0, _, _ => default
  | fuel + 1, false, pos =>
    let nxt := leftTangleNat L pos
    if nxt < 6 then
      followToSlotNat L R default fuel true nxt
    else
      nxt - 6
  | fuel + 1, true, pos =>
    let nxt := tangleNat R pos
    if nxt < 6 then
      followToSlotNat L R default fuel false nxt
    else
      (nxt - 6) + 4 * L.crossingCount

private theorem followToSlotNat_lt (L R : EndType) {default : ℕ}
    (hd : default < 4 * (L.crossingCount + R.crossingCount)) :
    ∀ (fuel : ℕ) (onRight : Bool) (pos : ℕ),
      pos < 6 + 4 * (cond onRight R L).crossingCount →
      followToSlotNat L R default fuel onRight pos < 4 * (L.crossingCount + R.crossingCount)
  | 0, _, _, _ => hd
  | fuel + 1, false, pos, hp => by
    dsimp only [followToSlotNat]
    have hlt := leftTangleNat_lt L hp
    split_ifs with hnxt
    · exact followToSlotNat_lt L R hd fuel true _ (by omega)
    · omega
  | fuel + 1, true, pos, hp => by
    dsimp only [followToSlotNat]
    have hlt := tangleNat_lt R hp
    split_ifs with hnxt
    · exact followToSlotNat_lt L R hd fuel false _ (by omega)
    · omega

/-- Pure `ℕ` arc-pairing function on crossing half-edges induced by gluing reflected left end `L`
to right end `R`. -/
@[expose] def gluedEdgeNat (L R : EndType) (x : ℕ) : ℕ :=
  if x < 4 * L.crossingCount then
    followToSlotNat L R x 8 false (6 + x)
  else if x < 4 * (L.crossingCount + R.crossingCount) then
    followToSlotNat L R x 8 true (6 + (x - 4 * L.crossingCount))
  else
    x

/-- The glued half-edge index map `gluedEdgeNat L R` preserves bounds
`< 4 * (L.crossingCount + R.crossingCount)`. -/
theorem gluedEdgeNat_lt (L R : EndType)
    (x : Fin (4 * (L.crossingCount + R.crossingCount))) :
    gluedEdgeNat L R x.1 < 4 * (L.crossingCount + R.crossingCount) := by
  dsimp only [gluedEdgeNat]
  split_ifs with h1 h2
  · exact followToSlotNat_lt L R x.isLt 8 false (6 + x.1)
      (by change 6 + x.1 < 6 + 4 * L.crossingCount; omega)
  · exact followToSlotNat_lt L R x.isLt 8 true (6 + (x.1 - 4 * L.crossingCount))
      (by change 6 + (x.1 - 4 * L.crossingCount) < 6 + 4 * R.crossingCount; omega)
  · exact x.isLt

/-- Arc-pairing function on crossing half-edges `Fin (4 * (L.crossingCount + R.crossingCount))`
induced by gluing reflected left end `L` to right end `R`. -/
@[expose] def gluedEdgeFun (L R : EndType)
    (x : Fin (4 * (L.crossingCount + R.crossingCount))) :
    Fin (4 * (L.crossingCount + R.crossingCount)) :=
  ⟨gluedEdgeNat L R x.1, gluedEdgeNat_lt L R x⟩

private theorem gluedEdgeFun_involutive (L R : EndType)
    (x : Fin (4 * (L.crossingCount + R.crossingCount))) :
    gluedEdgeFun L R (gluedEdgeFun L R x) = x := by
  apply Fin.ext
  change gluedEdgeNat L R (gluedEdgeNat L R x.1) = x.1
  cases L <;> cases R <;> revert x <;> decide

private theorem gluedEdgeFun_ne (L R : EndType)
    (x : Fin (4 * (L.crossingCount + R.crossingCount))) :
    gluedEdgeFun L R x ≠ x := by
  intro h
  have hv : gluedEdgeNat L R x.1 = x.1 := Fin.val_eq_of_eq h
  revert x hv
  cases L <;> cases R <;> decide

/-- Executable slot-pair permutation on `Fin (4 * (L.crossingCount + R.crossingCount))`. -/
def gluedEdgePerm (L R : EndType) :
    Perm (Fin (4 * (L.crossingCount + R.crossingCount))) :=
  ⟨gluedEdgeFun L R, gluedEdgeFun L R, gluedEdgeFun_involutive L R,
    gluedEdgeFun_involutive L R⟩

private theorem gluedEdgePerm_apply (L R : EndType)
    (x : Fin (4 * (L.crossingCount + R.crossingCount))) :
    gluedEdgePerm L R x = gluedEdgeFun L R x := rfl

private theorem gluedEdgePerm_involutive (L R : EndType)
    (x : Fin (4 * (L.crossingCount + R.crossingCount))) :
    gluedEdgePerm L R (gluedEdgePerm L R x) = x :=
  gluedEdgeFun_involutive L R x

private theorem gluedEdgePerm_ne (L R : EndType)
    (x : Fin (4 * (L.crossingCount + R.crossingCount))) :
    gluedEdgePerm L R x ≠ x :=
  gluedEdgeFun_ne L R x

/-- Advance along pure-boundary arcs from `(onRight, b)` if `nxt < 6`; returns `none` upon
entering an internal crossing (`6 ≤ nxt`). -/
@[expose] def boundaryStep (L R : EndType) : Bool × Fin 6 → Option (Bool × Fin 6)
  | (false, b) =>
    let nxt := leftTangleNat L b.1
    if h : nxt < 6 then some (true, ⟨nxt, h⟩) else none
  | (true, b) =>
    let nxt := tangleNat R b.1
    if h : nxt < 6 then some (false, ⟨nxt, h⟩) else none

/-- Minimum boundary label encountered along `fuel` pure-boundary steps starting at `(true, b)`,
or `none` if the component meets any internal crossing. -/
@[expose] def pureOrbitMinAux (L R : EndType) :
    ℕ → Bool × Fin 6 → Fin 6 → Option (Fin 6)
  | 0, _, best => some best
  | fuel + 1, st, best =>
    match boundaryStep L R st with
    | none => none
    | some st' => pureOrbitMinAux L R fuel st' (min best st'.2)

/-- Number of crossingless circles formed along the six glued boundary blades. -/
@[expose] def gluedCrossinglessCount (L R : EndType) : ℕ :=
  (List.finRange 6).countP fun b ↦ decide (pureOrbitMinAux L R 6 (true, b) b = some b)

/-- Explicit `(crossing, slot) ≃ half-edge` equivalence matching `TauCeti.PDCode.crossingSlotEquiv`
whose definition is exposed for `decide`. -/
@[expose] def slotFin (n : ℕ) : Fin n × Fin 4 ≃ Fin (4 * n) where
  toFun p := ⟨p.2.1 + 4 * p.1.1, by omega⟩
  invFun x := (⟨x.1 / 4, by omega⟩, ⟨x.1 % 4, by omega⟩)
  left_inv p := by rcases p with ⟨i, s⟩; have hs := s.isLt; ext <;> dsimp <;> omega
  right_inv x := by ext; simp; omega

@[simp] theorem slotFin_val (n : ℕ) (i : Fin n) (s : Fin 4) :
    (slotFin n (i, s)).1 = s.1 + 4 * i.1 := rfl

theorem slotFin_eq_crossingSlotEquiv (n : ℕ) :
    slotFin n = PDCode.crossingSlotEquiv n := by
  ext ⟨i, s⟩
  exact (PDCode.crossingSlotEquiv_apply_val i s).symm

/-- Glued spherical planar-diagram code obtained by tying reflected left end `L` to right end `R`
with crossing over/under choices `b`. -/
def gluedPDCode (L R : EndType) (b : Fin (L.crossingCount + R.crossingCount) → Bool) :
    PDCode (L.crossingCount + R.crossingCount) where
  halfEdge := 1
  edgePair := PerfectMatching.mk (gluedEdgePerm L R)
    (gluedEdgePerm_involutive L R) (gluedEdgePerm_ne L R)
  crossinglessComponentCount := gluedCrossinglessCount L R
  overPair := b

@[simp] theorem gluedPDCode_halfEdge (L R : EndType)
    (b : Fin (L.crossingCount + R.crossingCount) → Bool) :
    (gluedPDCode L R b).halfEdge = 1 := by rw [gluedPDCode]

@[simp] theorem gluedPDCode_overPair (L R : EndType)
    (b : Fin (L.crossingCount + R.crossingCount) → Bool)
    (i : Fin (L.crossingCount + R.crossingCount)) :
    (gluedPDCode L R b).overPair i = b i := by rw [gluedPDCode]

@[simp] theorem gluedPDCode_crossinglessComponentCount (L R : EndType)
    (b : Fin (L.crossingCount + R.crossingCount) → Bool) :
    (gluedPDCode L R b).crossinglessComponentCount = gluedCrossinglessCount L R := by
  rw [gluedPDCode]

@[simp] theorem gluedPDCode_edgePair_apply (L R : EndType)
    (b : Fin (L.crossingCount + R.crossingCount) → Bool)
    (x : Fin (4 * (L.crossingCount + R.crossingCount))) :
    (gluedPDCode L R b).edgePair.val x = gluedEdgeFun L R x := by
  dsimp only [gluedPDCode]; rw [PerfectMatching.val_mk, gluedEdgePerm_apply]

theorem gluedPDCode_crossing (L R : EndType)
    (b : Fin (L.crossingCount + R.crossingCount) → Bool)
    (i : Fin (L.crossingCount + R.crossingCount)) (s : Fin 4) :
    (gluedPDCode L R b).crossing i s = slotFin _ (i, s) := by
  rw [PDCode.crossing_apply, gluedPDCode_halfEdge, Perm.coe_one, id_eq,
    slotFin_eq_crossingSlotEquiv]

end Papers.arxiv_2409_02932
