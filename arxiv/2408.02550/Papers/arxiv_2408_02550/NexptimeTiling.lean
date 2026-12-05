module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.Defs

import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.CookLevin.MicroMachine
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

import all Papers.arxiv_2408_02550.Defs

/-!
# $\mathrm{NEXPTIME}$-Hardness of Binary Bounded Tiling

Constructs a direct polynomial-time many-one reduction from any language in `InNEXPTIME eb` over a
finite alphabet `βΓ` to `binaryBoundedTilingLang` (`Binary Bounded Tiling`) via uniform finite-stack
micro-machine compilation (`Computability.compileFinTM2`).

## Main declarations

- `Papers.arxiv_2408_02550.binaryBoundedTilingLang_isNEXPTIMEHard`: unconditional proof under
  standard Lean axioms that `binaryBoundedTilingLang` is $\mathrm{NEXPTIME}$-hard under
  `encodeBinaryBoundedTilingInst`.

## Source correspondence

- `ci-conexptime.tex`, Section 2 (`Problem statement`):
  $\mathrm{NEXPTIME}$-completeness of `Binary Bounded Tiling` (citing Lewis & Papadimitriou 1998,
  Exercise 7.2.2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02550

open Computability Turing StateTransition

/-! ### Section 1: Exponential Grid-Size Polynomial Bound -/

private noncomputable def gridExpPoly (p : Polynomial ℕ) (d : ℕ) : Polynomial ℕ :=
  p + Polynomial.X + Polynomial.C (d + 4)
private lemma gridExpPoly_bound (p : Polynomial ℕ) (d n : ℕ) :
    d * 2 ^ p.eval n + n + 4 ≤ 2 ^ (gridExpPoly p d).eval n := by
  have he : (gridExpPoly p d).eval n = p.eval n + n + d + 4 := by
    simp only [gridExpPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega
  have h1 : d * 2 ^ p.eval n ≤ 2 ^ (p.eval n + n + d + 2) :=
    (Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)).trans <|
      (Nat.pow_add 2 d (p.eval n)).symm ▸ Nat.pow_le_pow_right (by decide) (by omega)
  have h2 := Nat.le_of_lt (Nat.lt_two_pow_self (n := n)) |>.trans
    (Nat.pow_le_pow_right (by decide) (show n ≤ p.eval n + n + d + 2 by omega))
  have h3 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 2 ≤ p.eval n + n + d + 2 by omega)
  have hpow : 2 ^ (p.eval n + n + d + 4) = 4 * 2 ^ (p.eval n + n + d + 2) := by
    rw [show p.eval n + n + d + 4 = (p.eval n + n + d + 2) + 2 by omega, Nat.pow_add]; ring
  rw [he]; omega

/-! ### Section 2: Spacetime Tile Alphabet, Payload Codec, and Compatibility Rules -/

private structure TilePayload (nK nPC nσ C : ℕ) where
  (isInitRow active bit carryIn rowDone diag diagPrev colBound : Bool)
  opc : Option (Fin nPC)
  state : Fin nσ
  (heads cell leftCell rightCell : Fin nK → Option (Fin C))
  deriving DecidableEq
private def payloadCard (nK nPC nσ C : ℕ) : ℕ := 2 ^ 8 * (nPC + 1) * nσ * (C + 1) ^ (4 * nK)
private lemma payloadCard_pos (nK nPC nσ C : ℕ) (hnσ : 0 < nσ) : 0 < payloadCard nK nPC nσ C :=
  by dsimp only [payloadCard]; positivity
private def encodeBoolNat (b : Bool) : ℕ := if b then 1 else 0
private def decodeBoolNat (k : ℕ) : Bool := decide (k % 2 = 1)
private def encodeOptFin {n : ℕ} : Option (Fin n) → ℕ | none => 0 | some i => i.1 + 1
private lemma encodeOptFin_lt {n : ℕ} (o : Option (Fin n)) : encodeOptFin o < n + 1 := by
  cases o <;> simp [encodeOptFin]
private def decodeOptFin (n k : ℕ) : Option (Fin n) :=
  if h : 0 < k ∧ k ≤ n then some ⟨k - 1, by omega⟩ else none
private lemma mod_add_mul {a b c : ℕ} (ha : a < b) : (a + b * c) % b = a :=
  (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt ha)
private lemma div_add_mul {a b c : ℕ} (ha : a < b) (hb : 0 < b) : (a + b * c) / b = c := by
  rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt ha, zero_add]
private lemma decodeOptFin_encodeOptFin {n : ℕ} (o : Option (Fin n)) :
    decodeOptFin n (encodeOptFin o) = o := by cases o with
  | none => simp [encodeOptFin, decodeOptFin]
  | some i => have := i.2; simp [encodeOptFin, decodeOptFin, (by omega : 0 < i.1 + 1 ∧ i.1 + 1 ≤ n)]
private def encodeVec {C : ℕ} : ∀ {nK : ℕ}, (Fin nK → Option (Fin C)) → ℕ
  | 0, _ => 0 | _ + 1, v => encodeOptFin (v 0) + (C + 1) * encodeVec (fun i ↦ v i.succ)
private lemma add_mul_lt_mul {a B y Z : ℕ} (ha : a < B) (hy : y < Z) : a + B * y < B * Z :=
  (Nat.add_lt_add_right ha _).trans_le <| (by ring : B + B * y = B * (1 + y)) ▸
    Nat.mul_le_mul_left B (by omega)
private lemma encodeVec_lt {C : ℕ} : ∀ {nK : ℕ} (v : Fin nK → Option (Fin C)),
    encodeVec v < (C + 1) ^ nK
  | 0, _ => by simp [encodeVec]
  | _ + 1, v => (pow_succ' (C + 1) _).symm ▸
      add_mul_lt_mul (encodeOptFin_lt (v 0)) (encodeVec_lt fun i ↦ v i.succ)
private def decodeVec (C : ℕ) : ∀ (nK : ℕ), ℕ → (Fin nK → Option (Fin C))
  | 0, _ => Fin.elim0
  | nK + 1, k => Fin.cases (decodeOptFin C (k % (C + 1))) (fun i ↦ decodeVec C nK (k / (C + 1)) i)
private lemma decodeVec_encodeVec {C : ℕ} :
    ∀ {nK : ℕ} (v : Fin nK → Option (Fin C)), decodeVec C nK (encodeVec v) = v
  | 0, _ => funext fun x ↦ Fin.elim0 x
  | _ + 1, v => funext <| Fin.cases
    (by simp [decodeVec, encodeVec, mod_add_mul (encodeOptFin_lt (v 0)), decodeOptFin_encodeOptFin])
    (fun _ ↦ by simp [decodeVec, encodeVec, div_add_mul (encodeOptFin_lt (v 0)) (Nat.succ_pos C),
      decodeVec_encodeVec])
private def encodeBoolTuple (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Bool) : ℕ :=
  encodeBoolNat b₀ + 2 * (encodeBoolNat b₁ + 2 * (encodeBoolNat b₂ + 2 * (encodeBoolNat b₃ + 2 *
    (encodeBoolNat b₄ + 2 * (encodeBoolNat b₅ + 2 * (encodeBoolNat b₆ + 2 * encodeBoolNat b₇))))))
private lemma encodeBoolTuple_lt (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Bool) :
    encodeBoolTuple b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ < 2 ^ 8 := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
    cases b₄ <;> cases b₅ <;> cases b₆ <;> cases b₇ <;> decide
private def encodePayload {nK nPC nσ C : ℕ} (pay : TilePayload nK nPC nσ C) : ℕ :=
  let b := encodeBoolTuple pay.isInitRow pay.active pay.bit pay.carryIn
    pay.rowDone pay.diag pay.diagPrev pay.colBound
  let V := encodeVec pay.heads + (C + 1) ^ nK * (encodeVec pay.cell + (C + 1) ^ nK *
    (encodeVec pay.leftCell + (C + 1) ^ nK * encodeVec pay.rightCell))
  b + 2 ^ 8 * (encodeOptFin pay.opc + (nPC + 1) * (pay.state.1 + nσ * V))
private lemma encodePayload_lt {nK nPC nσ C : ℕ} (pay : TilePayload nK nPC nσ C) :
    encodePayload pay < payloadCard nK nPC nσ C := by
  dsimp only [encodePayload, payloadCard]; set P := (C + 1) ^ nK
  have hpow : (C + 1) ^ (4 * nK) = P * (P * (P * P)) := by
    dsimp only [P]; rw [show 4 * nK = nK + (nK + (nK + nK)) by omega]; simp only [Nat.pow_add]
  have hV : encodeVec pay.heads + P * (encodeVec pay.cell + P *
      (encodeVec pay.leftCell + P * encodeVec pay.rightCell)) < (C + 1) ^ (4 * nK) :=
    hpow ▸ add_mul_lt_mul (encodeVec_lt _) (add_mul_lt_mul (encodeVec_lt _)
      (add_mul_lt_mul (encodeVec_lt _) (encodeVec_lt _)))
  rw [Nat.mul_assoc, Nat.mul_assoc]
  exact add_mul_lt_mul (encodeBoolTuple_lt _ _ _ _ _ _ _ _)
    (add_mul_lt_mul (encodeOptFin_lt _) (add_mul_lt_mul pay.state.2 hV))
private def decodePayload (nK nPC nσ C : ℕ) (hnσ : 0 < nσ) (code : ℕ) :
    TilePayload nK nPC nσ C :=
  let b := code % 2 ^ 8; let r1 := code / 2 ^ 8; let r2 := r1 / (nPC + 1)
  let V := r2 / nσ; let P := (C + 1) ^ nK
  { isInitRow := decodeBoolNat b, active := decodeBoolNat (b / 2), bit := decodeBoolNat (b / 4)
    carryIn := decodeBoolNat (b / 8), rowDone := decodeBoolNat (b / 16)
    diag := decodeBoolNat (b / 32), diagPrev := decodeBoolNat (b / 64)
    colBound := decodeBoolNat (b / 128), opc := decodeOptFin nPC (r1 % (nPC + 1))
    state := ⟨r2 % nσ, Nat.mod_lt _ hnσ⟩, heads := decodeVec C nK (V % P)
    cell := decodeVec C nK ((V / P) % P), leftCell := decodeVec C nK (((V / P) / P) % P)
    rightCell := decodeVec C nK (((V / P) / P) / P) }
private lemma decodePayload_encodePayload {nK nPC nσ C : ℕ} (hnσ : 0 < nσ)
    (pay : TilePayload nK nPC nσ C) : decodePayload nK nPC nσ C hnσ (encodePayload pay) = pay := by
  have hb := encodeBoolTuple_lt pay.isInitRow pay.active pay.bit pay.carryIn
    pay.rowDone pay.diag pay.diagPrev pay.colBound
  have hopc := encodeOptFin_lt pay.opc; have hst := pay.state.2
  have hP : 0 < (C + 1) ^ nK := by positivity
  set P := (C + 1) ^ nK; have hv0 := encodeVec_lt pay.heads; have hv1 := encodeVec_lt pay.cell
  have hv2 := encodeVec_lt pay.leftCell
  set V := encodeVec pay.heads + P * (encodeVec pay.cell + P *
    (encodeVec pay.leftCell + P * encodeVec pay.rightCell))
  set r2 := pay.state.1 + nσ * V; set r1 := encodeOptFin pay.opc + (nPC + 1) * r2
  set b := encodeBoolTuple pay.isInitRow pay.active pay.bit pay.carryIn
    pay.rowDone pay.diag pay.diagPrev pay.colBound
  have hv0m : V % P = encodeVec pay.heads := mod_add_mul hv0
  have hv0d : V / P =
      encodeVec pay.cell + P * (encodeVec pay.leftCell + P * encodeVec pay.rightCell) :=
    div_add_mul hv0 hP
  have hv1m : (V / P) % P = encodeVec pay.cell := hv0d ▸ mod_add_mul hv1
  have hv1d : (V / P) / P = encodeVec pay.leftCell + P * encodeVec pay.rightCell :=
    hv0d ▸ div_add_mul hv1 hP
  have hv2m : ((V / P) / P) % P = encodeVec pay.leftCell := hv1d ▸ mod_add_mul hv2
  have hv2d : ((V / P) / P) / P = encodeVec pay.rightCell := hv1d ▸ div_add_mul hv2 hP
  have hb_bits : decodeBoolNat b = pay.isInitRow ∧ decodeBoolNat (b / 2) = pay.active ∧
      decodeBoolNat (b / 4) = pay.bit ∧ decodeBoolNat (b / 8) = pay.carryIn ∧
      decodeBoolNat (b / 16) = pay.rowDone ∧ decodeBoolNat (b / 32) = pay.diag ∧
      decodeBoolNat (b / 64) = pay.diagPrev ∧ decodeBoolNat (b / 128) = pay.colBound := by
    dsimp only [b, encodeBoolTuple, encodeBoolNat, decodeBoolNat]
    cases pay.isInitRow <;> cases pay.active <;> cases pay.bit <;> cases pay.carryIn <;>
      cases pay.rowDone <;> cases pay.diag <;> cases pay.diagPrev <;> cases pay.colBound <;> decide
  rcases pay with ⟨i0, i1, i2, i3, i4, i5, i6, i7, opc, ⟨stVal, hstVal⟩, hd, ce, lc, rc⟩
  dsimp only [decodePayload]; simp only [TilePayload.mk.injEq, Fin.mk.injEq]
  rw [show encodePayload _ = b + 2 ^ 8 * r1 from rfl, mod_add_mul hb, div_add_mul hb (by decide),
    show r1 = encodeOptFin opc + (nPC + 1) * r2 from rfl, mod_add_mul hopc,
    div_add_mul hopc (Nat.succ_pos nPC), show r2 = stVal + nσ * V from rfl,
    mod_add_mul hst, div_add_mul hst hnσ, hv0m, hv1m, hv2m, hv2d]
  exact ⟨hb_bits.1, hb_bits.2.1, hb_bits.2.2.1, hb_bits.2.2.2.1, hb_bits.2.2.2.2.1,
    hb_bits.2.2.2.2.2.1, hb_bits.2.2.2.2.2.2.1, hb_bits.2.2.2.2.2.2.2, decodeOptFin_encodeOptFin _,
    rfl, decodeVec_encodeVec _, decodeVec_encodeVec _, decodeVec_encodeVec _, decodeVec_encodeVec _⟩
private def readHeadPayload {tm : FinTM2} (M : MicroCompiled tm)
    (pay : TilePayload M.nK M.nPC M.nσ M.C) : Option (Fin M.C) :=
  match pay.opc with | none => none | some pc => match M.prog pc with
    | .peek k _ _ | .pop k _ _ => pay.heads k
    | .push _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => none
private def nextCellVal {tm : FinTM2} (M : MicroCompiled tm)
    (pay : TilePayload M.nK M.nPC M.nσ M.C) (pos : ℕ) (j : Fin M.nK) : Option (Fin M.C) :=
  match pay.opc with | none => pay.cell j | some pc => match M.prog pc with
    | .push k' g _ =>
      if k' = j then (if pos = 1 then some (g pay.state) else pay.leftCell j) else pay.cell j
    | .pop k' _ _ => if k' = j then pay.rightCell j else pay.cell j
    | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => pay.cell j
private def validTileCore {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (isAcceptSym : Fin M.C → Bool) (n m pos : ℕ) (pay : TilePayload M.nK M.nPC M.nσ M.C) : Bool :=
  let k₀Idx := M.eK tm.k₀; let k₁Idx := M.eK tm.k₁
  let hContig := (List.finRange M.nK).all fun j ↦ !(pay.cell j).isNone || (pay.rightCell j).isNone
  let hPos0 := if pos = 0 then ((List.finRange M.nK).all fun j ↦ pay.heads j == pay.cell j) &&
    ((List.finRange M.nK).all fun j ↦ (pay.cell j).isNone) &&
    ((List.finRange M.nK).all fun j ↦ (pay.leftCell j).isNone) &&
    ((List.finRange M.nK).all fun j ↦ (pay.rightCell j).isNone) &&
    (pay.carryIn == pay.active) && !pay.diagPrev else true
  let hPos1 := if pos = 1 then ((List.finRange M.nK).all fun j ↦ pay.heads j == pay.cell j) &&
    ((List.finRange M.nK).all fun j ↦ (pay.leftCell j).isNone) else true
  let hDone := if m = 0 then pay.rowDone == pay.active
    else if pos = m - 1 then pay.rowDone == (pay.bit && pay.carryIn) else true
  let hDiag := !(pay.diag && !pay.active) || pay.colBound
  let hAcc := if pos = 0 then true else match pay.opc with
    | some _ => true
    | none => match pay.heads k₁Idx with | some sym => isAcceptSym sym | none => false
  let hInit := if pay.isInitRow then pay.active && !pay.bit && (pay.diag == decide (pos = n + 1)) &&
    (!pay.colBound || (pay.cell k₀Idx).isNone) &&
    ((List.finRange M.nK).all fun j ↦ if j == k₀Idx then true else (pay.cell j).isNone) &&
    (if n + 1 ≤ pos then match pay.cell k₀Idx with
      | none => true | some c => [false, true].any fun b ↦ c == inR b else true) else true
  hContig && hPos0 && hPos1 && hDone && hDiag && hAcc && hInit
private def validTileCond {tm : FinTM2} {βΓ : Type} (M : MicroCompiled tm)
    (inL : βΓ → Fin M.C) (inR : Bool → Fin M.C) (isAcceptSym : Fin M.C → Bool)
    (xEnc : List βΓ) (m pos : ℕ) (pay : TilePayload M.nK M.nPC M.nσ M.C) : Bool :=
  validTileCore M inR isAcceptSym xEnc.length m pos pay &&
  (if h : pay.isInitRow ∧ 1 ≤ pos ∧ pos ≤ xEnc.length then
    pay.cell (M.eK tm.k₀) == some (inL (xEnc[pos - 1]'(by omega))) else true)
private def horizCompatCond {tm : FinTM2} (M : MicroCompiled tm) (m B pos₁ pos₂ : ℕ)
    (pay₁ pay₂ : TilePayload M.nK M.nPC M.nσ M.C) : Bool :=
  decide (pos₂ = min (B - 1) (pos₁ + 1)) && (pay₂.isInitRow == pay₁.isInitRow) &&
  (pay₂.active == pay₁.active) && (pay₂.carryIn == (pay₁.bit && pay₁.carryIn)) &&
  (!(decide (m = 0) || decide (m - 1 ≤ pos₁)) || (pay₂.rowDone == pay₁.rowDone)) &&
  (pay₂.diagPrev == pay₁.diag) && (pay₂.opc == pay₁.opc) && (pay₂.state == pay₁.state) &&
  (decide (pos₁ = 0) || ((List.finRange M.nK).all fun j ↦ pay₂.heads j == pay₁.heads j)) &&
  (decide (pos₁ = 0) || ((List.finRange M.nK).all fun j ↦ pay₂.cell j == pay₁.rightCell j)) &&
  (decide (pos₁ = 0) || ((List.finRange M.nK).all fun j ↦ pay₂.leftCell j == pay₁.cell j))
private def vertCompatCond {tm : FinTM2} (M : MicroCompiled tm) (m pos₁ pos₂ : ℕ)
    (pay₁ pay₂ : TilePayload M.nK M.nPC M.nσ M.C) : Bool :=
  decide (pos₂ = pos₁) && !pay₂.isInitRow && (pay₂.active == (pay₁.active && !pay₁.rowDone)) &&
  (pay₂.bit == (if pos₁ < m then xor pay₁.bit pay₁.carryIn else false)) &&
  (pay₂.diag == pay₁.diagPrev) && (pay₂.colBound == pay₁.colBound) &&
  (decide (pos₁ = 0) ||
    (pay₂.opc == (microStepCtrl M.prog pay₁.opc pay₁.state (readHeadPayload M pay₁)).1)) &&
  (decide (pos₁ = 0) ||
    (pay₂.state == (microStepCtrl M.prog pay₁.opc pay₁.state (readHeadPayload M pay₁)).2)) &&
  ((List.finRange M.nK).all fun j ↦ pay₂.cell j == nextCellVal M pay₁ pos₁ j)
private def startPayload {tm : FinTM2} (M : MicroCompiled tm) (m : ℕ) :
    TilePayload M.nK M.nPC M.nσ M.C where
  isInitRow := true; active := true; bit := false; carryIn := true; rowDone := decide (m = 0)
  diag := false; diagPrev := false; colBound := false; opc := some M.pcMain; state := M.vInit
  heads := fun _ ↦ none; cell := fun _ ↦ none; leftCell := fun _ ↦ none; rightCell := fun _ ↦ none
private def buildTilingInst {tm : FinTM2} {βΓ : Type} (M : MicroCompiled tm)
    (inL : βΓ → Fin M.C) (inR : Bool → Fin M.C) (isAcceptSym : Fin M.C → Bool)
    (m k : ℕ) (xEnc : List βΓ) : BinaryBoundedTilingInst :=
  let hnσ : 0 < M.nσ := Fin.pos M.vInit; let K := payloadCard M.nK M.nPC M.nσ M.C
  let B := max xEnc.length m + 3; let numT := B * K
  let decodeIdx (idx : ℕ) := (idx / K, decodePayload M.nK M.nPC M.nσ M.C hnσ (idx % K))
  let edge (compat : ℕ → ℕ → TilePayload M.nK M.nPC M.nσ M.C →
      TilePayload M.nK M.nPC M.nσ M.C → Bool) (a b : Fin numT) : Bool :=
    let t₁ := decodeIdx a.1; let t₂ := decodeIdx b.1
    validTileCond M inL inR isAcceptSym xEnc m t₁.1 t₁.2 &&
    validTileCond M inL inR isAcceptSym xEnc m t₂.1 t₂.2 && compat t₁.1 t₂.1 t₁.2 t₂.2
  { D := { numTiles := numT
           horiz := edge (horizCompatCond M m B), vert := edge (vertCompatCond M m) }
    startTile := ⟨encodePayload (startPayload M m), (encodePayload_lt (startPayload M m)).trans_le
      (by simpa [numT] using Nat.le_mul_of_pos_left K (by omega : 0 < B))⟩
    size := k }

/-! ### Section 3: Forward Simulation (Accepting Run to Valid Square Tiling) -/

private lemma testBit_succ_eq (r c : ℕ) :
    (r + 1).testBit c = xor (r.testBit c) (decide (∀ i < c, r.testBit i = true)) := by
  induction c generalizing r with
  | zero => rcases Nat.even_or_odd' r with ⟨q, rfl | rfl⟩ <;>
      simp [show 2 * q + 1 + 1 = 2 * (q + 1) by omega]
  | succ c ih =>
    rcases Nat.even_or_odd' r with ⟨q, rfl | rfl⟩
    · have hnot : ¬ (∀ i < c + 1, (2 * q).testBit i = true) :=
        fun h ↦ by have := h 0 (Nat.zero_lt_succ c); simp at this
      rw [Nat.testBit_succ, show (2 * q + 1) / 2 = q by omega, Nat.testBit_succ,
        show 2 * q / 2 = q by omega, decide_eq_false hnot]; cases q.testBit c <;> rfl
    · have hdiv2 : (2 * q + 1) / 2 = q := by omega
      have hsb (i : ℕ) : (2 * q + 1).testBit (i + 1) = q.testBit i := by
        rw [Nat.testBit_succ, hdiv2]
      rw [Nat.testBit_succ, show (2 * q + 1 + 1) / 2 = q + 1 by omega, Nat.testBit_succ, hdiv2,
        ih q]
      congr 1; simp only [decide_eq_decide]
      exact ⟨fun h i hi ↦ match i with | 0 => by simp | i' + 1 => hsb i' ▸ h i' (by omega),
        fun h i hi ↦ hsb i ▸ h (i + 1) (Nat.succ_lt_succ hi)⟩
private lemma testBit_eq_false_of_lt_two_pow {r m c : ℕ} (hr : r < 2 ^ m) (hc : m ≤ c) :
    r.testBit c = false := by
  induction c generalizing r m with
  | zero => obtain rfl : r = 0 := (by rw [Nat.le_zero.mp hc, pow_zero] at hr; omega); decide
  | succ c ih => cases m with
    | zero => obtain rfl : r = 0 := (by rw [pow_zero] at hr; omega); simp
    | succ m' =>
      rw [Nat.testBit_succ]; exact ih (m := m') (by rw [pow_succ'] at hr; omega) (by omega)
private lemma all_testBit_lt_iff_eq_sub_one {r m : ℕ} (hr : r < 2 ^ m) :
    (∀ i < m, r.testBit i = true) ↔ r = 2 ^ m - 1 := by
  induction m generalizing r with
  | zero => obtain rfl : r = 0 := (by rw [pow_zero] at hr; omega); simp
  | succ m ih =>
    rcases Nat.even_or_odd' r with ⟨q, rfl | rfl⟩
    · have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      exact ⟨fun h ↦ by have := h 0 (Nat.zero_lt_succ m); simp at this,
        fun heq ↦ by rw [pow_succ'] at heq; omega⟩
    · have hdiv : (2 * q + 1) / 2 = q := by omega
      have hiff := ih (by rw [pow_succ'] at hr; omega : q < 2 ^ m)
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      refine ⟨fun h ↦ ?_, fun heq i hi ↦ match i with | 0 => by simp | i' + 1 => ?_⟩
      · have hq := hiff.mp fun i hi ↦ by
          have := h (i + 1) (Nat.succ_lt_succ hi); rwa [Nat.testBit_succ, hdiv] at this
        rw [hq, pow_succ']; omega
      · rw [Nat.testBit_succ, hdiv]
        exact hiff.mpr (by rw [pow_succ'] at heq; omega) i' (Nat.lt_of_succ_lt_succ hi)
private lemma tiling_of_accepting_run {tm : FinTM2} {βΓ : Type} (M : MicroCompiled tm)
    (inL : βΓ → Fin M.C) (inR : Bool → Fin M.C) (isAcceptSym : Fin M.C → Bool) (m k : ℕ)
    (xEnc : List βΓ) (hk : (M.maxDepth + 1) * 2 ^ m + xEnc.length + 4 ≤ k)
    (w : List Bool) (hw : w.length ≤ 2 ^ m)
    (hrun : let initCfg : MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) := (some M.pcMain,
        M.vInit, fun j ↦ if j = M.eK tm.k₀ then xEnc.map inL ++ w.map inR else [])
      let res := (microStep M.prog)^[M.maxDepth * 2 ^ m] initCfg
      res.1 = none ∧ ∃ sym, (res.2.2 (M.eK tm.k₁)).head? = some sym ∧ isAcceptSym sym = true) :
    buildTilingInst M inL inR isAcceptSym m k xEnc ∈ binaryBoundedTilingLang := by
  let hnσ : 0 < M.nσ := Fin.pos M.vInit; let K := payloadCard M.nK M.nPC M.nσ M.C
  let B := max xEnc.length m + 3; let k₀Idx := M.eK tm.k₀; let k₁Idx := M.eK tm.k₁
  set T := 2 ^ m; set D := M.maxDepth * T; have hT_pos : 1 ≤ T := Nat.one_le_two_pow
  have hTD : T ≤ D := by dsimp only [D]; simpa using Nat.mul_le_mul_right T M.maxDepth_pos
  have hk' : D + T + xEnc.length + 4 ≤ k := by dsimp only [D]; rw [← Nat.add_one_mul]; exact hk
  let initCfg : MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
    (some M.pcMain, M.vInit, fun j ↦ if j = k₀Idx then xEnc.map inL ++ w.map inR else [])
  let cfg (r : ℕ) := (microStep M.prog)^[r] initCfg
  have hcfg_halted_any : ∀ r, (cfg r).1 = none → cfg r = cfg D := fun r hopc ↦ by
    have hit : ∀ a b, (cfg a).1 = none → cfg (a + b) = cfg a := fun a b ha ↦ by
      change (microStep M.prog)^[a + b] initCfg = (microStep M.prog)^[a] initCfg
      rw [Nat.add_comm, Function.iterate_add_apply]
      rcases hres : (microStep M.prog)^[a] initCfg with ⟨opc, v, S⟩
      change ((microStep M.prog)^[a] initCfg).1 = none at ha
      rw [hres] at ha; subst ha; exact iterate_microStep_none M.prog v S b
    by_cases hr : D ≤ r
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr; exact hit D d hrun.1
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show r ≤ D by omega)
      exact (hd ▸ hit r d hopc).symm
  let payAt (c r : ℕ) : TilePayload M.nK M.nPC M.nσ M.C :=
    { isInitRow := decide (r = 0), active := decide (r < T)
      bit := decide (c < m ∧ r < T ∧ r.testBit c = true)
      carryIn := decide (r < T ∧ ∀ i < c, r.testBit i = true)
      rowDone := decide (r < T ∧ ∀ i < m, r.testBit i = true)
      diag := decide (c = xEnc.length + 1 + r), diagPrev := decide (0 < c ∧ c = xEnc.length + 2 + r)
      colBound := decide (xEnc.length + 1 + T ≤ c), opc := (cfg r).1, state := (cfg r).2.1
      heads := if c = 0 then (fun _ ↦ none) else (fun j ↦ ((cfg r).2.2 j).head?)
      cell := if c = 0 then (fun _ ↦ none) else (fun j ↦ ((cfg r).2.2 j)[c - 1]?)
      leftCell := if c ≤ 1 then (fun _ ↦ none) else (fun j ↦ ((cfg r).2.2 j)[c - 2]?)
      rightCell := if c = 0 then (fun _ ↦ none) else (fun j ↦ ((cfg r).2.2 j)[c]?) }
  let posAt (c : ℕ) : ℕ := min (B - 1) c
  have hvalid : ∀ c r, validTileCond M inL inR isAcceptSym xEnc m (posAt c) (payAt c r) = true := by
    intro c r; simp only [validTileCond, validTileCore, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [List.all_eq_true]; intro j _; by_cases hc0 : c = 0; · simp [payAt, hc0]
      · simp only [payAt, hc0, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true',
          Option.isNone_iff_eq_none]
        rcases hget : ((cfg r).2.2 j)[c - 1]? with _ | _
        · right; exact List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp hget; omega)
        · left; rfl
    · split_ifs with hp0 <;> try rfl
      obtain rfl : c = 0 := (by dsimp only [posAt, B] at hp0; omega); simp [payAt]
    · split_ifs with hp1 <;> try rfl
      obtain rfl : c = 1 := (by dsimp only [posAt, B] at hp1; omega)
      simp [payAt, List.head?_eq_getElem?]
    · by_cases hm0 : m = 0; · subst hm0; simp [payAt]
      · rw [ite_eq_right hm0]; split_ifs with hpm <;> try rfl
        obtain rfl : c = m - 1 := (by dsimp only [posAt, B] at hpm; omega)
        dsimp only [payAt]; rw [beq_iff_eq]; apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun ⟨hr, h⟩ ↦ ⟨⟨by omega, hr, h (m - 1) (by omega)⟩,
            ⟨hr, fun i hi ↦ h i (by omega)⟩⟩,
          fun ⟨⟨_, _, h⟩, ⟨hr, hp⟩⟩ ↦ ⟨hr, fun i hi ↦
            if him : i = m - 1 then him ▸ h else hp i (by omega)⟩⟩
    · dsimp only [payAt]
      by_cases h1 : c = xEnc.length + 1 + r <;> by_cases h2 : r < T <;> simp [h1, h2]; omega
    · split_ifs with hp0 <;> try rfl
      have hc0 : c ≠ 0 := fun hc0 ↦ by subst hc0; simp [posAt] at hp0
      dsimp only [payAt]; rcases hopc : (cfg r).1 with _ | pc
      · simp only [hc0, ↓reduceIte, hcfg_halted_any r hopc]
        obtain ⟨_, sym, hhd, hacc⟩ := hrun; change ((cfg D).2.2 k₁Idx).head? = some sym at hhd
        rw [hhd]; exact hacc
      · rfl
    · by_cases hr0 : r = 0
      · subst hr0; dsimp only [payAt]; simp only [decide_true, ↓reduceIte, Nat.zero_testBit,
          Nat.add_zero, beq_iff_eq, decide_eq_decide, Bool.and_eq_true]
        refine ⟨⟨⟨⟨⟨decide_eq_true hT_pos, by simp⟩,
          ⟨fun hc ↦ by subst hc; dsimp only [posAt, B]; omega,
           fun hp ↦ by dsimp only [posAt, B] at hp; omega⟩⟩, ?_⟩, ?_⟩, ?_⟩
        · simp only [Bool.or_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none]
          by_cases hcb : xEnc.length + 1 + T ≤ c
          · right; simp only [show c ≠ 0 by omega, ↓reduceIte, cfg, Function.iterate_zero, id_eq]
            dsimp only [initCfg]; rw [ite_eq_left rfl]; exact List.getElem?_eq_none (by simp; omega)
          · left; exact decide_eq_false hcb
        · rw [List.all_eq_true]; intro j _; by_cases hjk : j = k₀Idx; · simp [hjk, k₀Idx]
          · by_cases hc0 : c = 0 <;> simp [hc0, hjk, k₀Idx, cfg, initCfg]
        · by_cases hle : xEnc.length + 1 ≤ posAt c
          · rw [ite_eq_left hle]; have hc0 : c ≠ 0 := by dsimp only [posAt, B] at hle; omega
            have hcge : xEnc.length + 1 ≤ c := by dsimp only [posAt, B] at hle; omega
            simp only [hc0, ↓reduceIte, cfg, Function.iterate_zero, id_eq]; dsimp only [initCfg]
            rw [ite_eq_left rfl]
            rcases hget : (xEnc.map inL ++ w.map inR)[c - 1]? with _ | sym; · rfl
            · obtain ⟨hlt, hsym⟩ := List.getElem?_eq_some_iff.mp hget
              rw [List.getElem_append_right (by simp; omega), List.getElem_map] at hsym
              cases hwb : w[c - 1 - (xEnc.map inL).length]'(by simp at hlt ⊢; omega) <;>
                (rw [← hsym, hwb]; simp)
          · rw [ite_eq_right hle]
      · simp [payAt, hr0]
    · by_cases hinit : r = 0 ∧ 1 ≤ posAt c ∧ posAt c ≤ xEnc.length
      · obtain ⟨rfl, hp1, hpn⟩ := hinit
        have hc_eq : c = posAt c := by dsimp only [posAt, B] at hpn ⊢; omega
        have hc0 : c ≠ 0 := by omega
        rw [dite_eq_left ⟨by simp [payAt], hp1, hpn⟩]; dsimp only [payAt]
        simp only [hc0, ↓reduceIte, beq_iff_eq, cfg, Function.iterate_zero, id_eq]
        dsimp only [initCfg]; rw [ite_eq_left rfl]
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_map]; simp only [← hc_eq]
      · exact dite_eq_right (by dsimp only [payAt]; simp only [decide_eq_true_eq]; exact hinit)
  have hhoriz : ∀ c r,
      horizCompatCond M m B (posAt c) (posAt (c + 1)) (payAt c r) (payAt (c + 1) r) = true := by
    intro c r; dsimp only [horizCompatCond, posAt, payAt]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, trivial⟩, trivial⟩, ?_⟩, ?_⟩, ?_⟩, trivial⟩, trivial⟩, ?_⟩, ?_⟩, ?_⟩
    · dsimp only [B]; omega
    · apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨fun ⟨hr, hall⟩ ↦ ?_, fun ⟨⟨_, _, hc⟩, ⟨hr, hall⟩⟩ ↦ ⟨hr, fun i hi ↦ ?_⟩⟩
      · have hcm : c < m := by
          by_contra hge
          have hf := testBit_eq_false_of_lt_two_pow (m := m) hr (Nat.not_lt.mp hge)
          rw [hall c (Nat.lt_succ_self c)] at hf; cases hf
        exact ⟨⟨hcm, hr, hall c (Nat.lt_succ_self c)⟩,
          ⟨hr, fun i hi ↦ hall i (Nat.lt_succ_of_lt hi)⟩⟩
      · exact if hic : i = c then hic ▸ hc else hall i (by omega)
    · by_cases hguard : m = 0 ∨ m - 1 ≤ min (B - 1) c; · right; trivial
      · left; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact not_or.mp hguard
    · simp only [decide_eq_decide]; constructor <;> intro <;> omega
    all_goals
      by_cases hc0 : c = 0
      · left; simp [hc0]
      · right; rw [List.all_eq_true]; intro j _; simp [hc0, show c + 1 - 2 = c - 1 by omega]
  have hvert : ∀ c r,
      vertCompatCond M m (posAt c) (posAt c) (payAt c r) (payAt c (r + 1)) = true := by
    intro c r
    have hstep : cfg (r + 1) = microStep M.prog (cfg r) := Function.iterate_succ_apply' _ _ _
    have hctrl_step : c ≠ 0 →
        (cfg (r + 1)).1 = (microStepCtrl M.prog (cfg r).1 (cfg r).2.1
          (readHeadPayload M (payAt c r))).1 ∧
        (cfg (r + 1)).2.1 = (microStepCtrl M.prog (cfg r).1 (cfg r).2.1
          (readHeadPayload M (payAt c r))).2 := fun hc0 ↦ by
      rw [hstep, microStep_def]; rcases hopc : (cfg r).1 with _ | pc
      · rw [microReadHead_def]; simp [payAt, readHeadPayload, hopc]
      · rw [microReadHead_def]; simp only [payAt, readHeadPayload, hopc, hc0, ↓reduceIte]
        cases M.prog pc <;> exact ⟨rfl, rfl⟩
    dsimp only [vertCompatCond, posAt, payAt]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_true', List.all_eq_true, List.mem_finRange, true_implies]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨trivial, by simp⟩, ?_⟩, ?_⟩, ?_⟩, trivial⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases hrlt : r < T
      · simp only [all_testBit_lt_iff_eq_sub_one hrlt, show (2 ^ m : ℕ) = T from rfl]
        apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, decide_eq_false_iff_not]; constructor <;> intro <;> omega
      · simp [hrlt, show ¬ (r + 1 < T) by omega]
    · by_cases hcm : c < m
      · have hpm : min (B - 1) c < m := by dsimp only [B]; omega
        by_cases hr1 : r + 1 < T
        · have hr0 : r < T := by omega
          by_cases hall : ∀ i < c, r.testBit i = true
          · cases hbc : r.testBit c <;>
              simp [hcm, hpm, hr1, hr0, testBit_succ_eq, hbc, decide_eq_true hall]
          · cases hbc : r.testBit c <;>
              simp [hcm, hpm, hr1, hr0, testBit_succ_eq, hbc, decide_eq_false hall]
        · by_cases hr0 : r < T
          · have hall := (all_testBit_lt_iff_eq_sub_one hr0).mpr (by omega)
            have hallc : ∀ i < c, r.testBit i = true := fun i hi ↦ hall i (by omega)
            simp [hcm, hpm, hr1, hr0, testBit_succ_eq, hall c hcm, decide_eq_true hallc]
          · simp [hcm, hpm, hr1, hr0]
      · have hpm : ¬ min (B - 1) c < m := (by dsimp only [B]; omega); simp [hcm, hpm]
    · simp only [decide_eq_decide]; constructor <;> intro <;> omega
    · by_cases hc0 : c = 0; · left; subst hc0; simp
      · right; exact (hctrl_step hc0).1
    · by_cases hc0 : c = 0; · left; subst hc0; simp
      · right; exact (hctrl_step hc0).2
    · intro j; rw [hstep, microStep_def]; rcases hopc : (cfg r).1 with _ | pc
      · simp only [microStepStk_def, nextCellVal]
      · simp only [microStepStk_def, nextCellVal]; by_cases hc0 : c = 0
        · subst hc0; simp only [↓reduceIte]; cases M.prog pc with
          | push k' _ _ | pop k' _ _ => by_cases hk' : k' = j <;> simp [hk']
          | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => rfl
        · simp only [hc0, ↓reduceIte]; cases M.prog pc with
          | push k' g next =>
            by_cases hk' : k' = j <;> simp only [hk', ↓reduceIte]
            · by_cases hc1 : c = 1
              · subst hc1; simp [show min (B - 1) 1 = 1 by dsimp only [B]; omega]
              · have hpne1 : min (B - 1) c ≠ 1 := by dsimp only [B]; omega
                simp only [hpne1, ↓reduceIte, show ¬ c ≤ 1 by omega]
                rw [show c - 1 = (c - 2) + 1 by omega, List.getElem?_cons_succ]
          | pop k' f next => by_cases hk' : k' = j <;> simp [hk', show c - 1 + 1 = c by omega]
          | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => rfl
  let inst := buildTilingInst M inL inR isAcceptSym m k xEnc
  let f : Fin inst.size → Fin inst.size → Fin inst.D.numTiles := fun c r ↦
    ⟨posAt c.1 * K + encodePayload (payAt c.1 r.1), by
      dsimp only [inst, buildTilingInst, K, B, posAt]
      have hpaylt := encodePayload_lt (payAt c.1 r.1)
      have hmul : (min (max xEnc.length m + 3 - 1) c.1 + 1) * payloadCard M.nK M.nPC M.nσ M.C ≤
          (max xEnc.length m + 3) * payloadCard M.nK M.nPC M.nσ M.C :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_one_mul] at hmul; omega⟩
  have hdecode_f : ∀ c r : Fin inst.size, ((f c r).1 / K,
      decodePayload M.nK M.nPC M.nσ M.C hnσ ((f c r).1 % K)) = (posAt c.1, payAt c.1 r.1) := by
    intro c r; have hK := payloadCard_pos M.nK M.nPC M.nσ M.C hnσ
    have hpaylt := encodePayload_lt (payAt c.1 r.1); dsimp only [f]
    rw [Nat.mul_comm (posAt c.1) K, Nat.add_comm, div_add_mul hpaylt hK, mod_add_mul hpaylt,
      decodePayload_encodePayload]
  refine (mem_binaryBoundedTilingLang_iff inst).mpr ⟨show 0 < k by omega, f, ?_, ?_⟩
  · rw [isValidTiling_def inst.D f]; refine ⟨fun c hc r ↦ ?_, fun c r hr ↦ ?_⟩
    · have hd1 := hdecode_f ⟨c, by omega⟩ r; have hd2 := hdecode_f ⟨c + 1, hc⟩ r
      rw [Prod.mk.injEq] at hd1 hd2; dsimp only [inst, buildTilingInst]
      rw [hd1.1, hd1.2, hd2.1, hd2.2, hvalid c r.1, hvalid (c + 1) r.1, hhoriz c r.1]; rfl
    · have hd1 := hdecode_f c ⟨r, by omega⟩; have hd2 := hdecode_f c ⟨r + 1, hr⟩
      rw [Prod.mk.injEq] at hd1 hd2; dsimp only [inst, buildTilingInst]
      rw [hd1.1, hd1.2, hd2.1, hd2.2, hvalid c.1 r, hvalid c.1 (r + 1), hvert c.1 r]; rfl
  · have hrd0 : decide (0 < T ∧ ∀ i < m, false = true) = decide (m = 0) := by
      cases m with
      | zero => exact decide_eq_true ⟨hT_pos, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
      | succ k' => exact decide_eq_false fun h ↦ Bool.false_ne_true (h.2 0 (Nat.zero_lt_succ k'))
    have hpay00 : payAt 0 0 = startPayload M m := by
      dsimp only [payAt, startPayload]
      simp only [Nat.zero_testBit, cfg, Function.iterate_zero, id_eq, TilePayload.mk.injEq]
      refine ⟨rfl, decide_eq_true (by omega), by simp, decide_eq_true ⟨by omega, fun _ hi ↦ ?_⟩,
        hrd0, decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega),
        rfl, rfl, rfl, rfl, by simp, rfl⟩; exact (Nat.not_lt_zero _ hi).elim
    apply Fin.ext; dsimp only [f, inst, buildTilingInst, posAt]
    rw [min_zero, zero_mul, zero_add, hpay00]

/-! ### Section 4: Backward Witness Extraction and Reduction Equivalence -/

private def extractOptBool {C : ℕ} (inR : Bool → Fin C) : Option (Fin C) → Option Bool
  | none => none | some c => if decide (c = inR true) then some true
    else if decide (c = inR false) then some false else none
private lemma extractOptBool_inR {C : ℕ} {inR : Bool → Fin C} (hinR : Function.Injective inR)
    (b : Bool) : extractOptBool inR (some (inR b)) = some b := by
  have hne : inR false ≠ inR true := hinR.ne (by decide); cases b <;> simp [extractOptBool, hne]
private lemma filterMap_extractOptBool_getElem {C : ℕ} {inR : Bool → Fin C}
    (hinR : Function.Injective inR) (L : List (Option (Fin C)))
    (hprop : ∀ idx, idx + 1 < L.length → L[idx]? = some none → L[idx + 1]? = some none)
    (hdom : ∀ idx, idx < L.length → L[idx]? = some none ∨ ∃ b : Bool, L[idx]? = some (some (inR b)))
    (idx : ℕ) (hidx : idx < L.length) :
    L[idx] = ((L.filterMap (extractOptBool inR)).map inR)[idx]? := by
  induction L generalizing idx with
  | nil => cases hidx
  | cons hd tl ih =>
    rcases hdom 0 (Nat.zero_lt_succ tl.length) with h0 | ⟨b, h0⟩
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at h0; subst h0
      have hall_none : ∀ j (hj : j < tl.length), tl[j] = none := fun j hj ↦ by
        induction j with
        | zero => simpa [List.getElem?_eq_getElem hj] using hprop 0 (Nat.succ_lt_succ hj) rfl
        | succ j ihj =>
          have hstep := hprop (j + 1) (Nat.succ_lt_succ hj)
          rw [List.getElem?_cons_succ, List.getElem?_eq_getElem (by omega), ihj (by omega),
            List.getElem?_cons_succ, List.getElem?_eq_getElem hj] at hstep
          exact Option.some.inj (hstep rfl)
      have hflt_nil : tl.filterMap (extractOptBool inR) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro o ho
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho; simp [hall_none j hj, extractOptBool]
      rw [List.filterMap_cons_none (by simp [extractOptBool]), hflt_nil]
      cases idx with | zero => simp | succ idx' => simp at hidx; simp [hall_none idx' hidx]
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at h0; subst h0
      cases idx with
      | zero => simp [extractOptBool_inR hinR]
      | succ idx' =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hidx
        simp only [List.getElem_cons_succ, List.filterMap_cons_some (extractOptBool_inR hinR b),
          List.map_cons, List.getElem?_cons_succ]
        exact ih (fun j hj h ↦ hprop (j + 1) (Nat.succ_lt_succ hj) h)
          (fun j hj ↦ hdom (j + 1) (Nat.succ_lt_succ hj)) idx' hidx
private lemma valid_tiling_grid_invariants {tm : FinTM2} {βΓ : Type} (M : MicroCompiled tm)
    (inL : βΓ → Fin M.C) (inR : Bool → Fin M.C) (isAcceptSym : Fin M.C → Bool) (m k : ℕ)
    (xEnc : List βΓ) (hk : M.maxDepth * 2 ^ m + xEnc.length + 4 ≤ k) (hk0 : 0 < k)
    (f : Fin k → Fin k → Fin ((max xEnc.length m + 3) * payloadCard M.nK M.nPC M.nσ M.C))
    (hvalid_til : IsValidTiling (buildTilingInst M inL inR isAcceptSym m k xEnc).D f)
    (hstart : (f ⟨0, hk0⟩ ⟨0, hk0⟩).1 = encodePayload (startPayload M m)) :
    let hnσ : 0 < M.nσ := Fin.pos M.vInit; let K := payloadCard M.nK M.nPC M.nσ M.C
    let B := max xEnc.length m + 3
    let posF (c r : ℕ) (hc : c < k) (hr : r < k) : ℕ := (f ⟨c, hc⟩ ⟨r, hr⟩).1 / K
    let payF (c r : ℕ) (hc : c < k) (hr : r < k) : TilePayload M.nK M.nPC M.nσ M.C :=
      decodePayload M.nK M.nPC M.nσ M.C hnσ ((f ⟨c, hc⟩ ⟨r, hr⟩).1 % K)
    (∀ c r (hc : c < k) (hr : r < k),
      validTileCond M inL inR isAcceptSym xEnc m (posF c r hc hr) (payF c r hc hr) = true) ∧
    (∀ c r (hc : c < k) (hr : r < k), posF c r hc hr = min (B - 1) c) ∧
    (∀ c r (hc : c < k) (hr : r < k), (payF c r hc hr).isInitRow = decide (r = 0)) ∧
    (∀ r (hr : r < k) c (hc : c < k), (payF c r hc hr).active = decide (r < 2 ^ m) ∧
      (payF c r hc hr).bit = decide (c < m ∧ r < 2 ^ m ∧ r.testBit c = true) ∧
      (payF c r hc hr).carryIn = decide (r < 2 ^ m ∧ ∀ i < c, r.testBit i = true) ∧
      (m = 0 ∨ m - 1 ≤ c →
        (payF c r hc hr).rowDone = decide (r < 2 ^ m ∧ ∀ i < m, r.testBit i = true))) ∧
    (∀ r (hr : r < k) c (hc : c < k), (payF c r hc hr).diag = decide (c = xEnc.length + 1 + r) ∧
      (payF c r hc hr).diagPrev = decide (0 < c ∧ c = xEnc.length + 2 + r)) ∧
    (∀ c r (hc : c < k) (hr : r < k), (payF c r hc hr).colBound = (payF c 0 hc hk0).colBound) ∧
    (∀ c r (hc : c + 1 < k) (hr : r < k),
      (payF (c + 1) r hc hr).opc = (payF c r (by omega) hr).opc ∧
      (payF (c + 1) r hc hr).state = (payF c r (by omega) hr).state ∧
      (posF c r (by omega) hr ≠ 0 →
        ∀ j, (payF (c + 1) r hc hr).heads j = (payF c r (by omega) hr).heads j) ∧
      (posF c r (by omega) hr ≠ 0 →
        ∀ j, (payF (c + 1) r hc hr).cell j = (payF c r (by omega) hr).rightCell j) ∧
      (posF c r (by omega) hr ≠ 0 →
        ∀ j, (payF (c + 1) r hc hr).leftCell j = (payF c r (by omega) hr).cell j)) ∧
    (∀ c r (hc : c < k) (hr : r + 1 < k),
      (posF c r hc (by omega) ≠ 0 → (payF c (r + 1) hc hr).opc = (microStepCtrl M.prog
        (payF c r hc (by omega)).opc (payF c r hc (by omega)).state
        (readHeadPayload M (payF c r hc (by omega)))).1) ∧
      (posF c r hc (by omega) ≠ 0 → (payF c (r + 1) hc hr).state = (microStepCtrl M.prog
        (payF c r hc (by omega)).opc (payF c r hc (by omega)).state
        (readHeadPayload M (payF c r hc (by omega)))).2) ∧
      ∀ j, (payF c (r + 1) hc hr).cell j =
        nextCellVal M (payF c r hc (by omega)) (posF c r hc (by omega)) j) := by
  let hnσ : 0 < M.nσ := Fin.pos M.vInit; let K := payloadCard M.nK M.nPC M.nσ M.C
  let B := max xEnc.length m + 3; obtain ⟨T, hT_def⟩ : ∃ T, T = 2 ^ m := ⟨2 ^ m, rfl⟩
  let posF (c r : ℕ) (hc : c < k) (hr : r < k) : ℕ := (f ⟨c, hc⟩ ⟨r, hr⟩).1 / K
  let payF (c r : ℕ) (hc : c < k) (hr : r < k) : TilePayload M.nK M.nPC M.nσ M.C :=
    decodePayload M.nK M.nPC M.nσ M.C hnσ ((f ⟨c, hc⟩ ⟨r, hr⟩).1 % K)
  let instD := (buildTilingInst M inL inR isAcceptSym m k xEnc).D
  have hTil := (isValidTiling_def instD (f : Fin k → Fin k → Fin instD.numTiles)).mp hvalid_til
  have hCellValid : ∀ c r (hc : c < k) (hr : r < k),
      validTileCond M inL inR isAcceptSym xEnc m (posF c r hc hr) (payF c r hc hr) = true := by
    intro c r hc hr; by_cases hc1 : c + 1 < k
    · have h1 := hTil.1 c hc1 ⟨r, hr⟩; dsimp only [instD, buildTilingInst] at h1
      simp only [Bool.and_eq_true] at h1; exact h1.1.1
    · have h1 := hTil.1 (c - 1) (by omega) ⟨r, hr⟩; dsimp only [instD, buildTilingInst] at h1
      simp only [Bool.and_eq_true] at h1; simpa [show c - 1 + 1 = c by omega] using h1.1.2
  have hHoriz : ∀ c r (hc : c + 1 < k) (hr : r < k),
      posF (c + 1) r hc hr = min (B - 1) (posF c r (by omega) hr + 1) ∧
      (payF (c + 1) r hc hr).isInitRow = (payF c r (by omega) hr).isInitRow ∧
      (payF (c + 1) r hc hr).active = (payF c r (by omega) hr).active ∧
      (payF (c + 1) r hc hr).carryIn =
        ((payF c r (by omega) hr).bit && (payF c r (by omega) hr).carryIn) ∧
      (m = 0 ∨ m - 1 ≤ posF c r (by omega) hr →
        (payF (c + 1) r hc hr).rowDone = (payF c r (by omega) hr).rowDone) ∧
      (payF (c + 1) r hc hr).diagPrev = (payF c r (by omega) hr).diag ∧
      ((payF (c + 1) r hc hr).opc = (payF c r (by omega) hr).opc ∧
       (payF (c + 1) r hc hr).state = (payF c r (by omega) hr).state ∧
       (posF c r (by omega) hr ≠ 0 →
         ∀ j, (payF (c + 1) r hc hr).heads j = (payF c r (by omega) hr).heads j) ∧
       (posF c r (by omega) hr ≠ 0 →
         ∀ j, (payF (c + 1) r hc hr).cell j = (payF c r (by omega) hr).rightCell j) ∧
       (posF c r (by omega) hr ≠ 0 →
         ∀ j, (payF (c + 1) r hc hr).leftCell j = (payF c r (by omega) hr).cell j)) := by
    intro c r hc hr; have h1 := hTil.1 c hc ⟨r, hr⟩
    dsimp only [instD, buildTilingInst, horizCompatCond] at h1
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_true', List.all_eq_true, List.mem_finRange, true_implies] at h1
    rcases h1.2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hi⟩, ha⟩, hci⟩, hrd⟩, hdp⟩, ho⟩, hs⟩, hh⟩, hce⟩, hle⟩
    exact ⟨hp, hi, ha, hci, fun hg ↦ hrd.resolve_left (by
        rcases hg with rfl | hle' <;> simp_all [posF, K]),
      hdp, ho, hs, fun h0 j ↦ hh.resolve_left h0 j, fun h0 j ↦ hce.resolve_left h0 j,
      fun h0 j ↦ hle.resolve_left h0 j⟩
  have hVert : ∀ c r (hc : c < k) (hr : r + 1 < k),
      posF c (r + 1) hc hr = posF c r hc (by omega) ∧ (payF c (r + 1) hc hr).isInitRow = false ∧
      (payF c (r + 1) hc hr).active =
        ((payF c r hc (by omega)).active && !(payF c r hc (by omega)).rowDone) ∧
      (payF c (r + 1) hc hr).bit = (if posF c r hc (by omega) < m then
          xor (payF c r hc (by omega)).bit (payF c r hc (by omega)).carryIn else false) ∧
      (payF c (r + 1) hc hr).diag = (payF c r hc (by omega)).diagPrev ∧
      (payF c (r + 1) hc hr).colBound = (payF c r hc (by omega)).colBound ∧
      ((posF c r hc (by omega) ≠ 0 → (payF c (r + 1) hc hr).opc = (microStepCtrl M.prog
        (payF c r hc (by omega)).opc (payF c r hc (by omega)).state
        (readHeadPayload M (payF c r hc (by omega)))).1) ∧
       (posF c r hc (by omega) ≠ 0 → (payF c (r + 1) hc hr).state = (microStepCtrl M.prog
        (payF c r hc (by omega)).opc (payF c r hc (by omega)).state
        (readHeadPayload M (payF c r hc (by omega)))).2) ∧
       ∀ j, (payF c (r + 1) hc hr).cell j =
        nextCellVal M (payF c r hc (by omega)) (posF c r hc (by omega)) j) := by
    intro c r hc hr; have hv := hTil.2 ⟨c, hc⟩ r hr
    dsimp only [instD, buildTilingInst, vertCompatCond] at hv
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_true', List.all_eq_true, List.mem_finRange, true_implies] at hv
    rcases hv.2 with ⟨⟨⟨⟨⟨⟨⟨⟨hp, hi⟩, ha⟩, hb⟩, hd⟩, hcb⟩, ho⟩, hs⟩, hce⟩
    exact ⟨hp, hi, ha, hb, hd, hcb, fun h0 ↦ ho.resolve_left h0, fun h0 ↦ hs.resolve_left h0, hce⟩
  have h00 : posF 0 0 hk0 hk0 = 0 ∧ payF 0 0 hk0 hk0 = startPayload M m := by
    have hlt := encodePayload_lt (startPayload M m)
    exact ⟨by dsimp only [posF]; rw [hstart]; exact Nat.div_eq_of_lt hlt, by
      dsimp only [payF]; rw [hstart, Nat.mod_eq_of_lt hlt]; exact decodePayload_encodePayload hnσ _⟩
  have hpos0 : ∀ r (hr : r < k), posF 0 r hk0 hr = 0 := fun r hr ↦ by
    induction r with
    | zero => exact h00.1 | succ r ih => exact (hVert 0 r hk0 hr).1.trans (ih (by omega))
  have hpos : ∀ c r (hc : c < k) (hr : r < k), posF c r hc hr = min (B - 1) c := by
    intro c; induction c with | zero => intro r _ hr; rw [hpos0 r hr]; simp | succ c ih =>
      intro r hc hr; rw [(hHoriz c r hc hr).1, ih r (by omega) hr]; dsimp only [B]; omega
  have hinitRow : ∀ c r (hc : c < k) (hr : r < k), (payF c r hc hr).isInitRow = decide (r = 0) :=
    fun c r hc hr ↦ by cases r with
    | zero => induction c with
      | zero => exact congrArg TilePayload.isInitRow h00.2
      | succ c ih => rw [(hHoriz c 0 hc hr).2.1, ih (by omega)]
    | succ r => simp [(hVert c r hc hr).2.1]
  have hTpos : 0 < T := hT_def ▸ Nat.pow_pos (by decide)
  have hdone_right : ∀ r (hr : r < k) (d : ℕ) (hd : m - 1 + d < k), 0 < m →
      (payF (m - 1 + d) r hd hr).rowDone = (payF (m - 1) r (by omega) hr).rowDone := by
    intro r hr d; induction d with | zero => exact fun _ _ ↦ rfl | succ d ihd =>
      intro hd hm; simp only [show m - 1 + (d + 1) = m - 1 + d + 1 by omega]
      have hpos' : m - 1 ≤ posF (m - 1 + d) r (by omega) hr := by rw [hpos]; dsimp only [B]; omega
      rw [(hHoriz (m - 1 + d) r (by omega) hr).2.2.2.2.1 (Or.inr hpos'), ihd (by omega) hm]
  have hcin_step : ∀ (r : ℕ) (hr : r < k) (act : (payF 0 r hk0 hr).active = decide (r < T))
      (hbit : ∀ c (hc : c < k), (payF c r hc hr).bit = decide (c < m ∧ r < T ∧ r.testBit c = true))
      c (hc : c < k), (payF c r hc hr).carryIn = decide (r < T ∧ ∀ i < c, r.testBit i = true) := by
    intro r hr act hbit c; induction c with
    | zero =>
      intro hc; have hv := hCellValid 0 r hc hr; dsimp only [validTileCond, validTileCore] at hv
      simp only [Bool.and_eq_true, hpos 0 r hc hr, min_zero, ↓reduceIte, beq_iff_eq] at hv
      rw [hv.1.1.1.1.1.1.2.1.2, show (payF 0 r hc hr).active = (payF 0 r hk0 hr).active from rfl,
        act]; congr 1; simp
    | succ c ihc =>
      intro hc; rw [(hHoriz c r hc hr).2.2.2.1, hbit c (by omega), ihc (by omega)]
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨fun ⟨⟨_, hrT, hcb⟩, ⟨_, hall⟩⟩ ↦
          ⟨hrT, fun i hi ↦ if h : i = c then h ▸ hcb else hall i (by omega)⟩,
        fun ⟨hrT, hall⟩ ↦ ⟨⟨?_, hrT, hall c (Nat.lt_succ_self c)⟩,
          ⟨hrT, fun i hi ↦ hall i (by omega)⟩⟩⟩
      · by_contra hge
        have hf := testBit_eq_false_of_lt_two_pow (m := m) (hT_def ▸ hrT) (Nat.not_lt.mp hge)
        rw [hall c (Nat.lt_succ_self c)] at hf; cases hf
  have hdone_of : ∀ (r : ℕ) (hr : r < k)
      (hact : ∀ c (hc : c < k), (payF c r hc hr).active = decide (r < T))
      (hbit : ∀ c (hc : c < k), (payF c r hc hr).bit = decide (c < m ∧ r < T ∧ r.testBit c = true))
      (hcin : ∀ c (hc : c < k),
        (payF c r hc hr).carryIn = decide (r < T ∧ ∀ i < c, r.testBit i = true))
      c (hc : c < k), m = 0 ∨ m - 1 ≤ c →
      (payF c r hc hr).rowDone = decide (r < T ∧ ∀ i < m, r.testBit i = true) := by
    intro r hr hact hbit hcin c hc _; by_cases hm0 : m = 0
    · subst hm0; have hv := hCellValid c r hc hr; dsimp only [validTileCond, validTileCore] at hv
      simp only [Bool.and_eq_true, ↓reduceIte, beq_iff_eq] at hv; rw [hv.1.1.1.1.2, hact c hc]; simp
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show m - 1 ≤ c by omega)
      rw [hdone_right r hr d hc (by omega)]
      have hv := hCellValid (m - 1) r (by omega) hr; dsimp only [validTileCond, validTileCore] at hv
      have hp : posF (m - 1) r (by omega) hr = m - 1 := by rw [hpos]; dsimp only [B]; omega
      simp only [Bool.and_eq_true, ite_eq_right hm0, hp] at hv
      have hrow := hv.1.1.1.1.2; simp only [↓reduceIte, beq_iff_eq] at hrow
      rw [hrow, hbit (m - 1) (by omega), hcin (m - 1) (by omega)]
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨⟨_, hrT, hl⟩, ⟨_, hp⟩⟩ ↦
          ⟨hrT, fun i hi ↦ if h : i = m - 1 then h ▸ hl else hp i (by omega)⟩,
        fun ⟨hrT, hall⟩ ↦ ⟨⟨by omega, hrT, hall (m - 1) (by omega)⟩,
          ⟨hrT, fun i hi ↦ hall i (by omega)⟩⟩⟩
  have hcounterT : ∀ r (hr : r < k) c (hc : c < k), (payF c r hc hr).active = decide (r < T) ∧
      (payF c r hc hr).bit = decide (c < m ∧ r < T ∧ r.testBit c = true) ∧
      (payF c r hc hr).carryIn = decide (r < T ∧ ∀ i < c, r.testBit i = true) ∧
      (m = 0 ∨ m - 1 ≤ c →
        (payF c r hc hr).rowDone = decide (r < T ∧ ∀ i < m, r.testBit i = true)) := by
    intro r; induction r with
    | zero =>
      intro hr0
      have hact0 : ∀ c (hc : c < k), (payF c 0 hc hr0).active = decide (0 < T) := fun c hc ↦ by
        have hv := hCellValid c 0 hc hr0; dsimp only [validTileCond, validTileCore] at hv
        simp only [Bool.and_eq_true, hinitRow c 0 hc hr0, decide_true, ↓reduceIte] at hv
        rw [hv.1.2.1.1.1.1.1, decide_eq_true hTpos]
      have hbit0 : ∀ c (hc : c < k),
          (payF c 0 hc hr0).bit = decide (c < m ∧ 0 < T ∧ (0 : ℕ).testBit c = true) := fun c hc ↦ by
        have hv := hCellValid c 0 hc hr0; dsimp only [validTileCond, validTileCore] at hv
        simp only [Bool.and_eq_true, hinitRow c 0 hc hr0, decide_true, ↓reduceIte,
          Bool.not_eq_true'] at hv; rw [hv.1.2.1.1.1.1.2]; simp
      have hcin0 := hcin_step 0 hr0 (hact0 0 hk0) hbit0
      exact fun c hc ↦ ⟨hact0 c hc, hbit0 c hc, hcin0 c hc, hdone_of 0 hr0 hact0 hbit0 hcin0 c hc⟩
    | succ r ihr =>
      intro hr1; have hr0 : r < k := by omega
      have hact1 : ∀ c (hc : c < k), (payF c (r + 1) hc hr1).active = decide (r + 1 < T) := by
        have : m ≤ M.maxDepth * 2 ^ m :=
          (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_mul_of_pos_left _ M.maxDepth_pos)
        have hidx : max xEnc.length m < k := by omega
        have hat : (payF (max xEnc.length m) (r + 1) hidx hr1).active = decide (r + 1 < T) := by
          rw [(hVert (max xEnc.length m) r hidx hr1).2.2.1, (ihr hr0 (max xEnc.length m) hidx).1,
            (ihr hr0 (max xEnc.length m) hidx).2.2.2 (by omega)]
          apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_true_eq, decide_eq_false_iff_not]
          by_cases hrlt : r < T
          · rw [all_testBit_lt_iff_eq_sub_one (hT_def ▸ hrlt), ← hT_def]; omega
          · omega
        have hconst : ∀ c (hc : c < k),
            (payF c (r + 1) hc hr1).active = (payF 0 (r + 1) hk0 hr1).active := fun c ↦ by
          induction c with
          | zero => exact fun _ ↦ rfl
          | succ c ihc => exact fun hc ↦ by rw [(hHoriz c (r + 1) hc hr1).2.2.1, ihc (by omega)]
        intro c hc; rw [hconst c hc, ← hconst (max xEnc.length m) hidx, hat]
      have hbit1 : ∀ c (hc : c < k),
          (payF c (r + 1) hc hr1).bit = decide (c < m ∧ r + 1 < T ∧ (r + 1).testBit c = true) := by
        intro c hc; rw [(hVert c r hc hr1).2.2.2.1, (ihr hr0 c hc).2.1, (ihr hr0 c hc).2.2.1,
          hpos c r hc hr0]; apply Bool.eq_iff_iff.mpr
        by_cases hcm : c < m
        · have hpm : min (B - 1) c < m := by dsimp only [B]; omega
          simp only [hpm, ↓reduceIte, hcm, true_and, testBit_succ_eq]
          by_cases hr1lt : r + 1 < T
          · have hr0lt : r < T := by omega
            cases r.testBit c <;> by_cases hall : ∀ i < c, r.testBit i = true <;>
              simp [hr1lt, hr0lt, hall]
          · by_cases hr0lt : r < T
            · have hall := (all_testBit_lt_iff_eq_sub_one (hT_def ▸ hr0lt)).mpr (by omega)
              simp [hr1lt, hr0lt, hall c hcm,
                decide_eq_true (fun i hi ↦ hall i (by omega) : ∀ i < c, r.testBit i = true)]
            · simp [hr1lt, hr0lt]
        · simp [show ¬ min (B - 1) c < m by dsimp only [B]; omega, hcm]
      have hcin1 := hcin_step (r + 1) hr1 (hact1 0 hk0) hbit1
      exact fun c hc ↦
        ⟨hact1 c hc, hbit1 c hc, hcin1 c hc, hdone_of (r + 1) hr1 hact1 hbit1 hcin1 c hc⟩
  have hdiag : ∀ r (hr : r < k) c (hc : c < k),
      (payF c r hc hr).diag = decide (c = xEnc.length + 1 + r) ∧
      (payF c r hc hr).diagPrev = decide (0 < c ∧ c = xEnc.length + 2 + r) := by
    have hdp_of : ∀ r (hr : r < k) (hd : ∀ c (hc : c < k),
        (payF c r hc hr).diag = decide (c = xEnc.length + 1 + r)) c (hc : c < k),
        (payF c r hc hr).diagPrev = decide (0 < c ∧ c = xEnc.length + 2 + r) := fun r hr hd c hc ↦
      match c with
      | 0 => by
        have hv := hCellValid 0 r hc hr; dsimp only [validTileCond, validTileCore] at hv
        simp only [Bool.and_eq_true, hpos 0 r hc hr, min_zero, ↓reduceIte, Bool.not_eq_true'] at hv
        rw [hv.1.1.1.1.1.1.2.2]; simp
      | c + 1 => by
        rw [(hHoriz c r hc hr).2.2.2.2.2.1, hd c (by omega)]; simp only [decide_eq_decide]; omega
    intro r; induction r with
    | zero =>
      intro hr0
      have hd : ∀ c (hc : c < k), (payF c 0 hc hr0).diag = decide (c = xEnc.length + 1) := by
        intro c hc; have hv := hCellValid c 0 hc hr0
        dsimp only [validTileCond, validTileCore] at hv
        simp only [Bool.and_eq_true, hinitRow c 0 hc hr0, decide_true, ↓reduceIte, beq_iff_eq,
          hpos c 0 hc hr0] at hv
        rw [hv.1.2.1.1.1.2]; simp only [decide_eq_decide]; dsimp only [B]; omega
      exact fun c hc ↦ ⟨hd c hc, hdp_of 0 hr0 hd c hc⟩
    | succ r ihr =>
      intro hr1; have hd : ∀ c (hc : c < k), (payF c (r + 1) hc hr1).diag =
          decide (c = xEnc.length + 1 + (r + 1)) := fun c hc ↦ by
        rw [(hVert c r hc hr1).2.2.2.2.1, (ihr (by omega) c hc).2]
        simp only [decide_eq_decide]; omega
      exact fun c hc ↦ ⟨hd c hc, hdp_of (r + 1) hr1 hd c hc⟩
  have hcolUp : ∀ c r (hc : c < k) (hr : r < k), (payF c r hc hr).colBound =
      (payF c 0 hc hk0).colBound := fun c r hc hr ↦ by
    induction r with
    | zero => rfl | succ r ihr => exact (hVert c r hc hr).2.2.2.2.2.1.trans (ihr (by omega))
  refine ⟨hCellValid, hpos, hinitRow, by simpa only [← hT_def] using hcounterT, hdiag, hcolUp,
    fun c r hc hr ↦ (hHoriz c r hc hr).2.2.2.2.2.2, fun c r hc hr ↦ (hVert c r hc hr).2.2.2.2.2.2⟩
private lemma accepting_run_of_tiling {tm : FinTM2} {βΓ : Type} (M : MicroCompiled tm)
    (inL : βΓ → Fin M.C) (inR : Bool → Fin M.C) (hinR : Function.Injective inR)
    (isAcceptSym : Fin M.C → Bool) (m k : ℕ) (xEnc : List βΓ)
    (hk : (M.maxDepth + 1) * 2 ^ m + xEnc.length + 4 ≤ k)
    (hhalt : ∀ w : List Bool, w.length ≤ 2 ^ m → ((microStep M.prog)^[M.maxDepth * 2 ^ m]
      (some M.pcMain, M.vInit, fun j ↦
        if j = M.eK tm.k₀ then xEnc.map inL ++ w.map inR else [])).1 = none)
    (htil : buildTilingInst M inL inR isAcceptSym m k xEnc ∈ binaryBoundedTilingLang) :
    ∃ w : List Bool, w.length ≤ 2 ^ m ∧
      let initCfg : MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) := (some M.pcMain, M.vInit,
        fun j ↦ if j = M.eK tm.k₀ then xEnc.map inL ++ w.map inR else [])
      let res := (microStep M.prog)^[M.maxDepth * 2 ^ m] initCfg
      res.1 = none ∧ ∃ sym, (res.2.2 (M.eK tm.k₁)).head? = some sym ∧ isAcceptSym sym = true := by
  let inst := buildTilingInst M inL inR isAcceptSym m k xEnc
  rcases (mem_binaryBoundedTilingLang_iff inst).mp htil with ⟨hk0_inst, f_inst, hvalid_til, hstart⟩
  let hnσ : 0 < M.nσ := Fin.pos M.vInit; let K := payloadCard M.nK M.nPC M.nσ M.C
  let B := max xEnc.length m + 3; let k₀Idx := M.eK tm.k₀; let k₁Idx := M.eK tm.k₁
  have hk0 : 0 < k := hk0_inst; let f : Fin k → Fin k → Fin ((max xEnc.length m + 3) * K) := f_inst
  obtain ⟨T, hT_def⟩ : ∃ T, T = 2 ^ m := ⟨2 ^ m, rfl⟩
  obtain ⟨D, hD_def⟩ : ∃ D, D = M.maxDepth * T := ⟨M.maxDepth * T, rfl⟩
  have hk0' : M.maxDepth * 2 ^ m + xEnc.length + 4 ≤ k :=
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.le_succ _)) _) _).trans hk
  have hk' : D + T + xEnc.length + 4 ≤ k := by
    rw [hD_def, hT_def, show M.maxDepth * 2 ^ m + 2 ^ m = (M.maxDepth + 1) * 2 ^ m by ring]
    exact hk
  have hTD : T ≤ D := by rw [hD_def]; simpa using Nat.mul_le_mul_right T M.maxDepth_pos
  have hstVal : (f ⟨0, hk0⟩ ⟨0, hk0⟩).1 = encodePayload (startPayload M m) := by
    have hst := congrArg Fin.val hstart; dsimp only [inst, buildTilingInst] at hst; exact hst
  obtain ⟨hCellValid, hpos, hinitRow, hcounter, hdiag, hcolUp, hH, hV⟩ :=
    valid_tiling_grid_invariants M inL inR isAcceptSym m k xEnc hk0' hk0 f hvalid_til hstVal
  dsimp only at hCellValid hpos hinitRow hcounter hdiag hcolUp hH hV
  let posF (c r : ℕ) (hc : c < k) (hr : r < k) : ℕ := (f ⟨c, hc⟩ ⟨r, hr⟩).1 / K
  let payF (c r : ℕ) (hc : c < k) (hr : r < k) : TilePayload M.nK M.nPC M.nσ M.C :=
    decodePayload M.nK M.nPC M.nσ M.C hnσ ((f ⟨c, hc⟩ ⟨r, hr⟩).1 % K)
  have hpos_gt0 : ∀ c r (hc1 : 1 ≤ c) (hc : c < k) (hr : r < k), posF c r hc hr ≠ 0 :=
    fun c r hc1 hc hr ↦ by dsimp only [posF, K]; rw [hpos c r hc hr]; omega
  have h00_pay : payF 0 0 hk0 hk0 = startPayload M m := by
    dsimp only [payF]; rw [hstVal, Nat.mod_eq_of_lt (encodePayload_lt (startPayload M m))]
    exact decodePayload_encodePayload hnσ _
  have hcolBound_at_limit : (payF (xEnc.length + 1 + T) 0 (by omega) hk0).colBound = true := by
    have hv := hCellValid (xEnc.length + 1 + T) T (by omega) (by omega)
    dsimp only [validTileCond, validTileCore] at hv
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      (hdiag T (by omega) (xEnc.length + 1 + T) (by omega)).1,
      (hcounter T (by omega) (xEnc.length + 1 + T) (by omega)).1, ← hT_def] at hv
    exact (hcolUp (xEnc.length + 1 + T) T (by omega) (by omega)).symm.trans
      (hv.1.1.1.2.resolve_left (by simp))
  have hnone_prop : ∀ c r (hc1 : 1 ≤ c) (hc : c + 1 < k) (hr : r < k) (j : Fin M.nK),
      (payF c r (by omega) hr).cell j = none → (payF (c + 1) r hc hr).cell j = none := by
    intro c r hc1 hc hr j hnone
    have hv := hCellValid c r (by omega) hr; dsimp only [validTileCond, validTileCore] at hv
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hv
    have hrnone := (hv.1.1.1.1.1.1.1 j).resolve_left
      (by dsimp only [payF, K] at hnone; simp [hnone])
    exact ((hH c r hc hr).2.2.2.1 (hpos_gt0 c r hc1 (by omega) hr) j).trans hrnone
  have hrow0_other : ∀ c (hc : c < k) (j : Fin M.nK),
      j ≠ k₀Idx → (payF c 0 hc hk0).cell j = none := by
    intro c hc j hjk; have hv := hCellValid c 0 hc hk0
    dsimp only [validTileCond, validTileCore] at hv
    simp only [Bool.and_eq_true, hinitRow c 0 hc hk0, decide_true, ↓reduceIte, List.all_eq_true,
      List.mem_finRange, true_implies] at hv
    have h1 := hv.1.2.1.2 j; rw [show M.eK tm.k₀ = k₀Idx from rfl, beq_false_of_ne hjk] at h1
    exact Option.isNone_iff_eq_none.mp h1
  have hrow0_prefix : ∀ c (hc1 : 1 ≤ c) (hcn : c ≤ xEnc.length) (hc : c < k),
      (payF c 0 hc hk0).cell k₀Idx = some (inL (xEnc[c - 1]'(by omega))) := by
    intro c hc1 hcn hc; have hv := hCellValid c 0 hc hk0; dsimp only [validTileCond] at hv
    have hp : (f ⟨c, hc⟩ ⟨0, hk0⟩).1 / payloadCard M.nK M.nPC M.nσ M.C = c := by
      have hp' := hpos c 0 hc hk0; omega
    simp only [Bool.and_eq_true] at hv; have h2 := hv.2
    rw [dite_eq_left (by rw [hinitRow c 0 hc hk0, hp]; exact ⟨rfl, hc1, hcn⟩)] at h2
    simpa [hp] using h2
  have hrow0_limit : (payF (xEnc.length + 1 + T) 0 (by omega) hk0).cell k₀Idx = none := by
    have hv := hCellValid (xEnc.length + 1 + T) 0 (by omega) hk0
    dsimp only [validTileCond, validTileCore] at hv
    simp only [Bool.and_eq_true, hinitRow (xEnc.length + 1 + T) 0 (by omega) hk0, decide_true,
      ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hv
    exact hv.1.2.1.1.2.resolve_left (by rw [hcolBound_at_limit]; decide)
  let rawCells : List (Option (Fin M.C)) :=
    (List.finRange T).map fun i ↦ (payF (xEnc.length + 1 + i.1) 0 (by omega) hk0).cell k₀Idx
  have hraw_len : rawCells.length = T := by simp [rawCells]
  have hraw_get : ∀ i (hi : i < T), rawCells[i]? =
      some ((payF (xEnc.length + 1 + i) 0 (by omega) hk0).cell k₀Idx) := fun i hi ↦ by
    rw [List.getElem?_eq_getElem (by rw [hraw_len]; exact hi)]; simp [rawCells]
  let w : List Bool := rawCells.filterMap (extractOptBool inR)
  have hw_len : w.length ≤ T := (List.length_filterMap_le _ _).trans (by rw [hraw_len])
  have hraw_w_get : ∀ i (hi : i < T),
      (payF (xEnc.length + 1 + i) 0 (by omega) hk0).cell k₀Idx = (w.map inR)[i]? := fun i hi ↦ by
    have hprop : ∀ j, j + 1 < rawCells.length →
        rawCells[j]? = some none → rawCells[j + 1]? = some none := fun j hj hnone ↦ by
      rw [hraw_get j (by omega), Option.some.injEq] at hnone
      rw [hraw_get (j + 1) (by omega), Option.some.injEq]
      exact hnone_prop (xEnc.length + 1 + j) 0 (by omega) (by omega) hk0 k₀Idx hnone
    have hdom : ∀ j, j < rawCells.length →
        rawCells[j]? = some none ∨ ∃ b : Bool, rawCells[j]? = some (some (inR b)) := fun j hj ↦ by
      have hjT : j < T := by rw [hraw_len] at hj; exact hj
      rw [hraw_get j hjT]; have hv := hCellValid (xEnc.length + 1 + j) 0 (by omega) hk0
      dsimp only [validTileCond, validTileCore] at hv
      have hp : xEnc.length + 1 ≤ (f ⟨xEnc.length + 1 + j, by omega⟩ ⟨0, hk0⟩).1 /
          payloadCard M.nK M.nPC M.nσ M.C := by
        have hp' := hpos (xEnc.length + 1 + j) 0 (by omega) hk0; omega
      simp only [Bool.and_eq_true, hinitRow (xEnc.length + 1 + j) 0 (by omega) hk0,
        decide_true, ↓reduceIte] at hv
      have h2 := hv.1.2.2; rw [ite_eq_left hp] at h2
      rcases hcell : (payF (xEnc.length + 1 + j) 0 (by omega) hk0).cell k₀Idx with _ | c
      · left; rfl
      · right; rw [hcell] at h2
        simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h2
        rcases h2 with rfl | rfl <;> exact ⟨_, rfl⟩
    have hlen_i : i < rawCells.length := by rw [hraw_len]; exact hi
    have h1 := filterMap_extractOptBool_getElem hinR rawCells hprop hdom i hlen_i
    have h2 : some (rawCells[i]'hlen_i) = rawCells[i]? := (List.getElem?_eq_getElem hlen_i).symm
    rw [hraw_get i hi, Option.some.injEq] at h2; exact h2.symm.trans h1
  let initCfg : MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
    (some M.pcMain, M.vInit, fun j ↦ if j = k₀Idx then xEnc.map inL ++ w.map inR else [])
  let cfg (r : ℕ) : MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
    (microStep M.prog)^[r] initCfg
  have hrow0_init : ∀ d (hd : d + 1 < k) (j : Fin M.nK),
      (payF (d + 1) 0 hd hk0).cell j = (initCfg.2.2 j)[d]? := fun d hd j ↦ by
    dsimp only [initCfg]; by_cases hjk : j = k₀Idx
    · subst hjk; simp only [↓reduceIte]; by_cases hdn : d < xEnc.length
      · rw [hrow0_prefix (d + 1) (by omega) (by omega) hd,
          List.getElem?_eq_getElem (by simp only [List.length_append, List.length_map]; omega),
          List.getElem_append_left (by simp; omega), List.getElem_map]; rfl
      · by_cases hdm : d - xEnc.length < T
        · have heq_c : xEnc.length + 1 + (d - xEnc.length) = d + 1 := by omega
          have h1 := hraw_w_get (d - xEnc.length) hdm; simp only [heq_c] at h1
          rw [h1, List.getElem?_append_right (by simp; omega)]; simp
        · obtain ⟨off, hoff⟩ := Nat.exists_eq_add_of_le (show xEnc.length + 1 + T ≤ d + 1 by omega)
          have hnone_all : ∀ s (hs : xEnc.length + 1 + T + s < k),
              (payF (xEnc.length + 1 + T + s) 0 hs hk0).cell k₀Idx = none := fun s hs ↦ by
            induction s with | zero => exact hrow0_limit | succ s ihs =>
              simpa [Nat.add_assoc] using hnone_prop (xEnc.length + 1 + T + s) 0 (by omega)
                (by omega : xEnc.length + 1 + T + s + 1 < k) hk0 k₀Idx (ihs (by omega))
          have h1 := hnone_all off (by omega); simp only [← hoff] at h1; rw [h1]; symm
          exact List.getElem?_eq_none (by simp only [List.length_append, List.length_map]; omega)
    · rw [hrow0_other (d + 1) hd j hjk, ite_eq_right hjk]; simp
  have hsim_rows : ∀ r (hr_le : r ≤ D) (hr : r < k),
      (∀ c (hc : c < k), (payF c r hc hr).opc = (cfg r).1 ∧ (payF c r hc hr).state = (cfg r).2.1) ∧
      (∀ d (hd : d + 1 < k) (j : Fin M.nK), (payF (d + 1) r hd hr).cell j = ((cfg r).2.2 j)[d]?) ∧
      (∀ c (hc1 : 1 ≤ c) (hc : c < k) (j : Fin M.nK),
        (payF c r hc hr).heads j = ((cfg r).2.2 j).head?) := by
    have hheads_of_cell : ∀ r (hr : r < k),
        (∀ d (hd : d + 1 < k) (j : Fin M.nK), (payF (d + 1) r hd hr).cell j = ((cfg r).2.2 j)[d]?) →
        (∀ c (hc1 : 1 ≤ c) (hc : c < k) (j : Fin M.nK),
          (payF c r hc hr).heads j = ((cfg r).2.2 j).head?) := by
      intro r hr hcell c hc1 hc j
      have hhd1 : (payF 1 r (by omega) hr).heads j = ((cfg r).2.2 j).head? := by
        have hv := hCellValid 1 r (by omega) hr; dsimp only [validTileCond, validTileCore] at hv
        have hp1 : (f ⟨1, by omega⟩ ⟨r, hr⟩).1 / payloadCard M.nK M.nPC M.nσ M.C = 1 := by
          have hp' := hpos 1 r (by omega) hr; omega
        simp only [Bool.and_eq_true] at hv; have hhd1' := hv.1.1.1.1.1.2
        rw [hp1, ite_eq_left rfl] at hhd1'
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
          beq_iff_eq] at hhd1'
        exact (hhd1'.1 j).trans ((hcell 0 (by omega) j).trans List.head?_eq_getElem?.symm)
      have hall_off : ∀ (off : ℕ) (hoff : 1 + off < k),
          (payF (1 + off) r hoff hr).heads j = ((cfg r).2.2 j).head? := fun off hoff ↦ by
        induction off with | zero => exact hhd1 | succ off ihoff =>
          exact ((hH (1 + off) r hoff hr).2.2.1
            (hpos_gt0 (1 + off) r (by omega) (by omega) hr) j).trans (ihoff (by omega))
      obtain ⟨off, rfl⟩ := Nat.exists_eq_add_of_le hc1; exact hall_off off hc
    intro r; induction r with
    | zero =>
      intro _ hr0
      have hctrl0 : ∀ c (hc : c < k),
          (payF c 0 hc hr0).opc = (cfg 0).1 ∧ (payF c 0 hc hr0).state = (cfg 0).2.1 := fun c hc ↦ by
        induction c with
        | zero => exact ⟨congrArg TilePayload.opc h00_pay, congrArg TilePayload.state h00_pay⟩
        | succ c ihc => exact ⟨((hH c 0 hc hr0).1).trans (ihc (by omega)).1,
            ((hH c 0 hc hr0).2.1).trans (ihc (by omega)).2⟩
      exact ⟨hctrl0, hrow0_init, hheads_of_cell 0 hr0 hrow0_init⟩
    | succ r ihr =>
      intro hr1_le hr1; have hr0 : r < k := by omega
      obtain ⟨hctrl0, hcell0, hheads0⟩ := ihr (by omega) hr0
      have hcfg_len_r : ∀ j : Fin M.nK, ((cfg r).2.2 j).length ≤ k - 3 := fun j ↦ by
        have hlen := length_iterate_microStep_le M.prog initCfg r j
        have hinit_len : (initCfg.2.2 j).length ≤ xEnc.length + T := by
          dsimp only [initCfg]; split_ifs <;> simp [hw_len]
        change ((cfg r).2.2 j).length ≤ (initCfg.2.2 j).length + r at hlen; omega
      have hstep : cfg (r + 1) = microStep M.prog (cfg r) := Function.iterate_succ_apply' _ _ _
      have hctrl1 : ∀ c (hc : c < k), (payF c (r + 1) hc hr1).opc = (cfg (r + 1)).1 ∧
          (payF c (r + 1) hc hr1).state = (cfg (r + 1)).2.1 := by
        have h1 : (payF 1 (r + 1) (by omega) hr1).opc = (cfg (r + 1)).1 ∧
            (payF 1 (r + 1) (by omega) hr1).state = (cfg (r + 1)).2.1 := by
          have hp1 := hpos_gt0 1 r (by omega) (by omega) hr0
          have hrh : readHeadPayload M (payF 1 r (by omega) hr0) =
              microReadHead M.prog (cfg r).1 (cfg r).2.2 := by
            have hopc1 := (hctrl0 1 (by omega)).1; rcases hopc : (cfg r).1 with _ | pc
            · simp only [readHeadPayload, microReadHead_def, hopc1, hopc]
            · cases hpr : M.prog pc <;>
                simp only [readHeadPayload, microReadHead_def, hopc1, hopc, hpr] <;>
                exact hheads0 1 le_rfl (by omega) _
          have hV1 := hV 1 r (by omega) hr1
          refine ⟨(hV1.1 hp1).trans ?_, (hV1.2.1 hp1).trans ?_⟩ <;>
            rw [hstep, microStep_def, (hctrl0 1 (by omega)).1, (hctrl0 1 (by omega)).2, hrh]
        intro c; induction c with
        | zero => exact fun _ ↦ ⟨((hH 0 (r + 1) (by omega) hr1).1).symm.trans h1.1,
            ((hH 0 (r + 1) (by omega) hr1).2.1).symm.trans h1.2⟩
        | succ c ihc => exact fun hc ↦ ⟨((hH c (r + 1) hc hr1).1).trans (ihc (by omega)).1,
            ((hH c (r + 1) hc hr1).2.1).trans (ihc (by omega)).2⟩
      have hcell1 : ∀ d (hd : d + 1 < k) (j : Fin M.nK),
          (payF (d + 1) (r + 1) hd hr1).cell j = ((cfg (r + 1)).2.2 j)[d]? := by
        intro d hd j; rw [(hV (d + 1) r hd hr1).2.2 j, hstep, microStep_def]
        have hopc_d := (hctrl0 (d + 1) hd).1; have hst_d := (hctrl0 (d + 1) hd).2
        rcases hopcr : (cfg r).1 with _ | pc
        · dsimp only [nextCellVal]; rw [microStepStk_def, hopc_d, hopcr]; exact hcell0 d hd j
        · dsimp only [nextCellVal]; rw [microStepStk_def, hopc_d, hopcr]
          cases hpr : M.prog pc with
          | push k' g n =>
            simp only [hpr]; by_cases hk' : k' = j
            · subst hk'; simp only [↓reduceIte]; cases d with
              | zero =>
                have hp1 : (f ⟨1, hd⟩ ⟨r, hr0⟩).1 / payloadCard M.nK M.nPC M.nσ M.C = 1 := by
                  have hp' := hpos 1 r hd hr0; omega
                rw [ite_eq_left hp1, hst_d]; rfl
              | succ d' =>
                have hpne1 : (f ⟨d' + 2, hd⟩ ⟨r, hr0⟩).1 /
                    payloadCard M.nK M.nPC M.nσ M.C ≠ 1 := by
                  have hp' := hpos (d' + 2) r hd hr0; omega
                rw [ite_eq_right hpne1]
                exact ((hH (d' + 1) r hd hr0).2.2.2.2 (hpos_gt0 (d' + 1) r (by omega)
                  (by omega) hr0) k').trans (hcell0 d' (by omega) k')
            · simp only [hk', ↓reduceIte]; exact hcell0 d hd j
          | pop k' f_p n =>
            simp only [hpr]; by_cases hk' : k' = j
            · subst hk'; simp only [↓reduceIte, List.getElem?_tail]
              by_cases hd_last : d + 2 < k
              · exact ((hH (d + 1) r hd_last hr0).2.2.2.1
                  (hpos_gt0 (d + 1) r (by omega) (by omega) hr0) k').symm.trans
                    (hcell0 (d + 1) hd_last k')
              · have hvc := hCellValid (d + 1) r hd hr0
                dsimp only [validTileCond, validTileCore] at hvc
                simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
                  Bool.or_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hvc
                have hnone_d : (payF (d + 1) r hd hr0).cell k' = none :=
                  (hcell0 d hd k').trans (List.getElem?_eq_none (by have := hcfg_len_r k'; omega))
                have hrc_none := (hvc.1.1.1.1.1.1.1 k').resolve_left (by
                  dsimp only [payF, K] at hnone_d; simp [hnone_d])
                exact hrc_none.trans (List.getElem?_eq_none (by have := hcfg_len_r k'; omega)).symm
            · simp only [hk', ↓reduceIte]; exact hcell0 d hd j
          | _ => simp only [hpr]; exact hcell0 d hd j
      exact ⟨hctrl1, hcell1, hheads_of_cell (r + 1) hr1 hcell1⟩
  obtain ⟨hctrlEnd, _, hheadsEnd⟩ := hsim_rows D le_rfl (by omega)
  have hvEnd := hCellValid 1 D (by omega) (by omega)
  dsimp only [validTileCond, validTileCore] at hvEnd
  have hp1 : (f ⟨1, by omega⟩ ⟨D, by omega⟩).1 / payloadCard M.nK M.nPC M.nσ M.C = 1 := by
    have hp' := hpos 1 D (by omega) (by omega); omega
  simp only [Bool.and_eq_true] at hvEnd; have haccEnd := hvEnd.1.1.2
  have hopc_none : (cfg D).1 = none := by simpa [hD_def, hT_def] using hhalt w (hT_def ▸ hw_len)
  rw [hp1, ite_eq_right (by omega : 1 ≠ 0), (hctrlEnd 1 (by omega)).1, hopc_none,
    hheadsEnd 1 le_rfl (by omega) k₁Idx] at haccEnd
  refine ⟨w, hT_def ▸ hw_len, ?_⟩; dsimp only; rw [← hT_def, ← hD_def]
  change (cfg D).1 = none ∧ ∃ sym, ((cfg D).2.2 k₁Idx).head? = some sym ∧ isAcceptSym sym = true
  rcases hhd : ((cfg D).2.2 k₁Idx).head? with _ | sym
  · rw [hhd] at haccEnd; cases haccEnd
  · rw [hhd] at haccEnd; exact ⟨hopc_none, sym, rfl, haccEnd⟩
private lemma buildTilingInst_mem_iff {tm : FinTM2} {βΓ : Type} (M : MicroCompiled tm)
    (inL : βΓ → Fin M.C) (inR : Bool → Fin M.C) (hinR : Function.Injective inR)
    (isAcceptSym : Fin M.C → Bool) (m k : ℕ) (xEnc : List βΓ)
    (hk : (M.maxDepth + 1) * 2 ^ m + xEnc.length + 4 ≤ k)
    (hhalt : ∀ w : List Bool, w.length ≤ 2 ^ m → ((microStep M.prog)^[M.maxDepth * 2 ^ m]
      (some M.pcMain, M.vInit, fun j ↦
        if j = M.eK tm.k₀ then xEnc.map inL ++ w.map inR else [])).1 = none) :
    buildTilingInst M inL inR isAcceptSym m k xEnc ∈ binaryBoundedTilingLang ↔
      ∃ w : List Bool, w.length ≤ 2 ^ m ∧
        let initCfg : MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) := (some M.pcMain,
          M.vInit, fun j ↦ if j = M.eK tm.k₀ then xEnc.map inL ++ w.map inR else [])
        let res := (microStep M.prog)^[M.maxDepth * 2 ^ m] initCfg
        res.1 = none ∧ ∃ sym, (res.2.2 (M.eK tm.k₁)).head? = some sym ∧ isAcceptSym sym = true :=
  ⟨accepting_run_of_tiling M inL inR hinR isAcceptSym m k xEnc hk hhalt,
   fun ⟨w, hw, hrun⟩ ↦ tiling_of_accepting_run M inL inR isAcceptSym m k xEnc hk w hw hrun⟩

/-! ### Section 5: Polynomial-Time Computability and $\mathrm{NEXPTIME}$-Hardness -/

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma pbin {α αΓ : Type} {ea : α → List αΓ} {op : ℕ → ℕ → ℕ} {f g : α → ℕ}
    (hop : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ op p.1 p.2))
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ op (f x) (g x)) := (hf.prodMk hg).comp hop
private lemma pcmp {α αΓ : Type} {ea : α → List αΓ} {R : ℕ → ℕ → Prop} [DecidableRel R]
    {f g : α → ℕ} (hop : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p ↦ decide (R p.1 p.2))) (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (R (f x) (g x))) := (hf.prodMk hg).comp hop
private lemma pite_prop {α β αΓ βΓ : Type} [Finite βΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    {P : α → Prop} [DecidablePred P] {f g : α → β}
    (hc : ComputableInPolyTime ea encodeBool (fun x ↦ decide (P x)))
    (hf : ComputableInPolyTime ea eb f) (hg : ComputableInPolyTime ea eb g) :
    ComputableInPolyTime ea eb (fun x ↦ if P x then f x else g x) :=
  (ComputableInPolyTime.ite hc hf hg).of_eq fun x ↦ by by_cases hx : P x <;> simp [hx]
private lemma pany_list {α αΓ γ : Type} [Finite αΓ] {ea : α → List αΓ} (L : List γ)
    (P : γ → α → Bool) (hP : ∀ c ∈ L, ComputableInPolyTime ea encodeBool (P c)) :
    ComputableInPolyTime ea encodeBool (fun x ↦ L.any (fun c ↦ P c x)) := by
  induction L with
  | nil => exact pconst false
  | cons c cs ih => exact ((hP c List.mem_cons_self).or
      (ih fun d hd ↦ hP d (List.mem_cons_of_mem c hd))).of_eq fun x ↦ by simp
private lemma papp {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma computableInPolyTime_encodeBinaryNat_unary :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) encodeBinaryNat := by
  let encBinPoly : ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool)
      encodeBinaryNat := (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  let natOfBitsPoly := computableInPolyTime_stripTrailingFalse.reencode (f := natOfBits)
    fun L ↦ (stripTrailingFalse_eq_encodeBinaryNat L).symm
  let step : (ℕ × ℕ) × List Bool → List Bool := fun q ↦ encodeBinaryNat (natOfBits q.2 + 1)
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit unaryUnit)
      (id : List Bool → List Bool)) (id : List Bool → List Bool) step :=
    ((((computableInPolyTime_snd _ _).comp natOfBitsPoly).prodMk (pconst 1)).comp
      computableInPolyTime_add_binary).comp encBinPoly
  have hinv : ∀ n k, iterUnary step (fun _ ↦ []) n k = encodeBinaryNat k := fun n k ↦ by
    induction k with
    | zero => simp | succ k ih => rw [iterUnary_succ, ih]; simp [step, natOfBits_encodeBinaryNat]
  have hlen : ∀ j, (encodeBinaryNat j).length ≤ j := fun j ↦ by
    induction j using Nat.strong_induction_on with | ind j ih =>
      rcases eq_or_ne j 0 with rfl | hj; · simp
      · have heq : encodeBinaryNat j = decide (j % 2 = 1) :: encodeBinaryNat (j / 2) := by
          rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
          · simp [encodeBinaryNat_def, Nat.bit0_bits q (by omega), show 2 * q / 2 = q by omega]
          · simp [encodeBinaryNat_def, show (2 * q + 1) / 2 = q by omega]
        rw [heq, List.length_cons]
        have := ih (j / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hj) (by decide)); omega
  exact ((computableInPolyTime_id unaryUnit).iterate_unary (pconst []) hstep Polynomial.X
    fun n j hj ↦ by
      rw [hinv n j, Polynomial.eval_X, length_unaryUnit]; exact (hlen j).trans hj).of_eq
    fun n ↦ hinv n n
private lemma computableInPolyTime_encodeBinaryNatSingleton_of_bits {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {f : α → ℕ}
    (hbin : ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeBinaryNat (f x))) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeBinaryNatList [f x]) := by
  have hlen := hbin.comp (computableInPolyTime_length (id : List Bool → List Bool))
  let hget := (((computableInPolyTime_fst _ _).comp hbin).prodMk
    (computableInPolyTime_snd _ _)).comp computableInPolyTime_list_getD
  let hchunk := ((pconst true).prodMk ((hget.prodMk (pconst ([] : List Bool))).comp
    computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons
  refine (papp (hlen.build_flatMap_bool hchunk) (pconst [false, false])).of_eq fun x ↦ ?_
  rw [encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_nil]; congr 1
  change (List.range (encodeBinaryNat (f x)).length).flatMap
      (fun i ↦ [true, (encodeBinaryNat (f x)).getD i false]) = _
  induction encodeBinaryNat (f x) with | nil => rfl | cons b bs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [ih]; rfl
private lemma encodeBinaryNat_two_pow (e : ℕ) :
    encodeBinaryNat (2 ^ e) = List.replicate e false ++ [true] := by
  induction e with | zero => rw [pow_zero, encodeBinaryNat_def, Nat.one_bits]; rfl | succ e ih =>
    rw [encodeBinaryNat_def, pow_succ', Nat.bit0_bits _ (by positivity), ← encodeBinaryNat_def, ih]
    rfl
private lemma finRange_flatMap_map_eq_range_map (N : ℕ) (g : ℕ → ℕ → Bool) :
    ((List.finRange N).flatMap fun a ↦ (List.finRange N).map fun b ↦ g a.1 b.1) =
      (List.range (N * N)).map fun idx ↦ g (idx / N) (idx % N) := by
  have hlenL : ∀ L : List (Fin N),
      (L.flatMap fun a ↦ (List.finRange N).map fun b ↦ g a.1 b.1).length = L.length * N :=
    fun L ↦ by induction L with | nil => simp | cons _ _ ih => simp [ih, Nat.add_one_mul]; omega
  refine List.ext_getElem (by simp [hlenL]) fun idx h1 h2 ↦ ?_
  simp only [List.length_map, List.length_range] at h2
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at h2
  have hchunk : ∀ (L : List (Fin N)) (i : ℕ) (hi : i < L.length * N),
      (L.flatMap fun a ↦ (List.finRange N).map fun b ↦ g a.1 b.1)[i]'(by rw [hlenL]; exact hi) =
        g (L[i / N]'(Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi))).1 (i % N) := by
    intro L; induction L with
    | nil => intro _ hi; simp at hi
    | cons a as ih =>
      intro i hi; simp only [List.flatMap_cons]; by_cases hil : i < N
      · simp [List.getElem_append_left, hil, Nat.div_eq_of_lt hil, Nat.mod_eq_of_lt hil]
      · have hi' : i - N < as.length * N := by
          simp only [List.length_cons, Nat.add_one_mul] at hi; omega
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_finRange, ih (i - N) hi']
        have hdiv : i / N = (i - N) / N + 1 := by
          simpa [show N + (i - N) = i by omega] using Nat.add_div_left (i - N) hN
        have hmod : i % N = (i - N) % N := by
          simpa [show N + (i - N) = i by omega] using Nat.add_mod_left N (i - N)
        congr 1 <;> [simp [hdiv]; exact hmod.symm]
  rw [hchunk (List.finRange N) idx (by simpa using h2)]; simp
private lemma computableInPolyTime_validTileCore_const {tm : FinTM2} {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (isAcceptSym : Fin M.C → Bool) (pay : TilePayload M.nK M.nPC M.nσ M.C)
    {fn fm fpos : α → ℕ} (hn : ComputableInPolyTime ea unaryUnit fn)
    (hm : ComputableInPolyTime ea unaryUnit fm) (hpos : ComputableInPolyTime ea unaryUnit fpos) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ validTileCore M inR isAcceptSym (fn x) (fm x) (fpos x) pay) := by
  let k₀Idx := M.eK tm.k₀; let k₁Idx := M.eK tm.k₁
  let cContig := (List.finRange M.nK).all fun j ↦ !(pay.cell j).isNone || (pay.rightCell j).isNone
  let cPos0 := ((List.finRange M.nK).all fun j ↦ pay.heads j == pay.cell j) &&
    ((List.finRange M.nK).all fun j ↦ (pay.cell j).isNone) &&
    ((List.finRange M.nK).all fun j ↦ (pay.leftCell j).isNone) &&
    ((List.finRange M.nK).all fun j ↦ (pay.rightCell j).isNone) &&
    (pay.carryIn == pay.active) && !pay.diagPrev
  let cPos1 := ((List.finRange M.nK).all fun j ↦ pay.heads j == pay.cell j) &&
    ((List.finRange M.nK).all fun j ↦ (pay.leftCell j).isNone)
  let cDiag := !(pay.diag && !pay.active) || pay.colBound
  let cAcc : Bool := match pay.opc with
    | some _ => true
    | none => match pay.heads k₁Idx with | some sym => isAcceptSym sym | none => false
  let cInitMid := (!pay.colBound || (pay.cell k₀Idx).isNone) &&
    ((List.finRange M.nK).all fun j ↦ if j == k₀Idx then true else (pay.cell j).isNone)
  let cInitTail : Bool := match pay.cell k₀Idx with
    | none => true | some c => [false, true].any fun b ↦ c == inR b
  have heq := computableInPolyTime_eq_unary; have hle := computableInPolyTime_le_unary
  have hDoneP := pite_prop (eb := encodeBool) (pcmp heq hm (pconst 0))
    (pconst (pay.rowDone == pay.active)) (pite_prop (eb := encodeBool)
      (pcmp heq hpos (pbin computableInPolyTime_sub_unary hm (pconst 1)))
      (pconst (pay.rowDone == (pay.bit && pay.carryIn))) (pconst true))
  have hInitP : ComputableInPolyTime ea encodeBool (fun x ↦ if pay.isInitRow then
        (pay.active && !pay.bit && (pay.diag == decide (fpos x = fn x + 1)) && cInitMid) &&
        (if fn x + 1 ≤ fpos x then cInitTail else true) else true) := by
    cases pay.isInitRow
    · exact (pconst true).of_eq fun _ ↦ rfl
    · have h1 := pbin computableInPolyTime_add_unary hn (pconst 1)
      exact ((((pconst (pay.active && !pay.bit)).and ((pcmp heq hpos h1).beq_bool
        (pconst pay.diag))).and (pconst cInitMid)).and (pite_prop (eb := encodeBool)
        (pcmp hle h1 hpos) (pconst cInitTail) (pconst true))).of_eq fun x ↦ by
          simp [Bool.beq_comm]
  refine (((((((pconst cContig).and
    (pite_prop (pcmp heq hpos (pconst 0)) (pconst cPos0) (pconst true))).and
    (pite_prop (pcmp heq hpos (pconst 1)) (pconst cPos1) (pconst true))).and hDoneP).and
    (pconst cDiag)).and (pite_prop (pcmp heq hpos (pconst 0)) (pconst true) (pconst cAcc))).and
    hInitP).of_eq fun x ↦ ?_
  dsimp only [validTileCore, cContig, cPos0, cPos1, cDiag, cAcc, cInitMid, cInitTail,
    k₀Idx, k₁Idx]; cases pay.isInitRow <;> simp [Bool.and_assoc]
private lemma computableInPolyTime_validTileCond_const {tm : FinTM2} {β βΓ : Type} [Finite βΓ]
    {eb : β → List βΓ} (M : MicroCompiled tm) (inL : βΓ → Fin M.C) (inR : Bool → Fin M.C)
    (isAcceptSym : Fin M.C → Bool) (pay : TilePayload M.nK M.nPC M.nσ M.C)
    {fm : β → ℕ} {fpos : β × ℕ → ℕ} (hm : ComputableInPolyTime eb unaryUnit fm)
    (hpos : ComputableInPolyTime (encodeProdList eb unaryUnit) unaryUnit fpos) :
    ComputableInPolyTime (encodeProdList eb unaryUnit) encodeBool
      (fun q : β × ℕ ↦ validTileCond M inL inR isAcceptSym (eb q.1) (fm q.1) (fpos q) pay) := by
  have pfst := computableInPolyTime_fst eb unaryUnit; let k₀Idx := M.eK tm.k₀
  have hlen1 := pfst.comp (computableInPolyTime_length eb)
  have hcore := computableInPolyTime_validTileCore_const M inR isAcceptSym pay hlen1
    (pfst.comp hm) hpos
  have hsym : ComputableInPolyTime (encodeProdList eb unaryUnit) encodeBool
      (fun q : β × ℕ ↦ if h : pay.isInitRow ∧ 1 ≤ fpos q ∧ fpos q ≤ (eb q.1).length then
        pay.cell k₀Idx == some (inL ((eb q.1)[fpos q - 1]'(by omega))) else true) := by
    by_cases hb : pay.isInitRow = true
    · have hguard := (pcmp computableInPolyTime_le_unary (pconst 1) hpos).and
        (pcmp computableInPolyTime_le_unary hpos hlen1)
      rcases hcell : pay.cell k₀Idx with _ | c₀
      · refine (ComputableInPolyTime.ite hguard (pconst false) (pconst true)).of_eq fun q ↦ ?_
        by_cases hq : 1 ≤ fpos q ∧ fpos q ≤ (eb q.1).length <;> simp [hb, hq]
      · have hmap0 : ComputableInPolyTime eb (id : List Bool → List Bool)
            (fun x ↦ (eb x).map fun s ↦ inL s == c₀) :=
          (computableInPolyTime_map (fun s : βΓ ↦ inL s == c₀)).reencode fun _ ↦ rfl
        have hget := ((pfst.comp hmap0).prodMk
          (pbin computableInPolyTime_sub_unary hpos (pconst 1))).comp computableInPolyTime_list_getD
        refine (ComputableInPolyTime.ite hguard hget (pconst true)).of_eq fun q ↦ ?_
        by_cases hq : 1 ≤ fpos q ∧ fpos q ≤ (eb q.1).length
        · simp [hb, hq, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : fpos q - 1 < (eb q.1).length), Bool.beq_comm]
        · simp [hb, hq]
    · exact (pconst true).of_eq fun q ↦ by simp [hb]
  exact (hcore.and hsym).of_eq fun _ ↦ rfl
private lemma computableInPolyTime_horizCompat_const {tm : FinTM2} {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} (M : MicroCompiled tm) (pay₁ pay₂ : TilePayload M.nK M.nPC M.nσ M.C)
    {fm fB fp₁ fp₂ : α → ℕ} (hm : ComputableInPolyTime ea unaryUnit fm)
    (hB : ComputableInPolyTime ea unaryUnit fB) (hp₁ : ComputableInPolyTime ea unaryUnit fp₁)
    (hp₂ : ComputableInPolyTime ea unaryUnit fp₂) : ComputableInPolyTime ea encodeBool
      (fun x ↦ horizCompatCond M (fm x) (fB x) (fp₁ x) (fp₂ x) pay₁ pay₂) := by
  let cFixed := (pay₂.isInitRow == pay₁.isInitRow) && (pay₂.active == pay₁.active) &&
    (pay₂.carryIn == (pay₁.bit && pay₁.carryIn)) && (pay₂.diagPrev == pay₁.diag) &&
    (pay₂.opc == pay₁.opc) && (pay₂.state == pay₁.state)
  let cVecs := ((List.finRange M.nK).all fun j ↦ pay₂.heads j == pay₁.heads j) &&
    ((List.finRange M.nK).all fun j ↦ pay₂.cell j == pay₁.rightCell j) &&
    ((List.finRange M.nK).all fun j ↦ pay₂.leftCell j == pay₁.cell j)
  have hsub := computableInPolyTime_sub_unary; have heq := computableInPolyTime_eq_unary
  have hB1 := pbin hsub hB (pconst 1)
  have hposEq := pcmp heq hp₂ ((pbin hsub hB1 (pbin hsub hB1
    (pbin computableInPolyTime_add_unary hp₁ (pconst 1)))).of_eq
    (g := fun x ↦ min (fB x - 1) (fp₁ x + 1)) fun _ ↦ by omega)
  have hdone := ((pcmp heq hm (pconst 0)).or
    (pcmp computableInPolyTime_le_unary (pbin hsub hm (pconst 1)) hp₁)).not.or
    (pconst (pay₂.rowDone == pay₁.rowDone))
  refine ((((hposEq.and hdone).and ((pcmp heq hp₁ (pconst 0)).or (pconst cVecs))).and
    (pconst cFixed)).of_eq fun x ↦ ?_)
  dsimp only [horizCompatCond, cFixed, cVecs]; by_cases h0 : fp₁ x = 0 <;> simp [h0] <;> ac_rfl
private lemma computableInPolyTime_vertCompat_const {tm : FinTM2} {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} (M : MicroCompiled tm) (pay₁ pay₂ : TilePayload M.nK M.nPC M.nσ M.C)
    {fm fp₁ fp₂ : α → ℕ} (hm : ComputableInPolyTime ea unaryUnit fm)
    (hp₁ : ComputableInPolyTime ea unaryUnit fp₁) (hp₂ : ComputableInPolyTime ea unaryUnit fp₂) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ vertCompatCond M (fm x) (fp₁ x) (fp₂ x) pay₁ pay₂) := by
  let cFixed := !pay₂.isInitRow && (pay₂.active == (pay₁.active && !pay₁.rowDone)) &&
    (pay₂.diag == pay₁.diagPrev) && (pay₂.colBound == pay₁.colBound)
  let cCtrl :=
    (pay₂.opc == (microStepCtrl M.prog pay₁.opc pay₁.state (readHeadPayload M pay₁)).1) &&
    (pay₂.state == (microStepCtrl M.prog pay₁.opc pay₁.state (readHeadPayload M pay₁)).2)
  have heq := computableInPolyTime_eq_unary
  have hbit := (pite_prop (eb := encodeBool) (pcmp computableInPolyTime_lt_unary hp₁ hm)
    (pconst (xor pay₁.bit pay₁.carryIn)) (pconst false)).beq_bool (pconst pay₂.bit)
  have hcells := pite_prop (eb := encodeBool) (pcmp heq hp₁ (pconst 1))
    (pconst ((List.finRange M.nK).all fun j ↦ pay₂.cell j == nextCellVal M pay₁ 1 j))
    (pconst ((List.finRange M.nK).all fun j ↦ pay₂.cell j == nextCellVal M pay₁ 0 j))
  refine (((((pcmp heq hp₂ hp₁).and hbit).and ((pcmp heq hp₁ (pconst 0)).or (pconst cCtrl))).and
    (hcells.and (pconst cFixed))).of_eq fun x ↦ ?_)
  have hcells_eq : ((List.finRange M.nK).all fun j ↦ pay₂.cell j == nextCellVal M pay₁ (fp₁ x) j) =
      if fp₁ x = 1 then (List.finRange M.nK).all fun j ↦ pay₂.cell j == nextCellVal M pay₁ 1 j
      else (List.finRange M.nK).all fun j ↦ pay₂.cell j == nextCellVal M pay₁ 0 j := by
    by_cases hp1 : fp₁ x = 1; · rw [hp1]; simp
    · simp only [hp1, ↓reduceIte]; congr 1; funext j; congr 1; dsimp only [nextCellVal]
      rcases pay₁.opc with _ | pc; · rfl
      · cases hprog : M.prog pc with
        | push k' g next => by_cases hk' : k' = j <;> simp [hprog, hk', hp1]
        | pop _ _ _ | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => simp [hprog]
  dsimp only [vertCompatCond, cFixed, cCtrl]; rw [hcells_eq, Bool.beq_comm (a := pay₂.bit)]
  by_cases h0 : fp₁ x = 0 <;> simp [h0] <;> ac_rfl
private lemma computableInPolyTime_buildTilingInst {tm : FinTM2} {β βΓ : Type} [Finite βΓ]
    (eb : β → List βΓ) (M : MicroCompiled tm) (inL : βΓ → Fin M.C) (inR : Bool → Fin M.C)
    (isAcceptSym : Fin M.C → Bool) (p q : Polynomial ℕ) :
    ComputableInPolyTime eb encodeBinaryBoundedTilingInst (fun x ↦ buildTilingInst M inL inR
      isAcceptSym (p.eval (eb x).length) (2 ^ (q.eval (eb x).length)) (eb x)) := by
  let hnσ : 0 < M.nσ := Fin.pos M.vInit; let K := payloadCard M.nK M.nPC M.nσ M.C
  have hK : 0 < K := payloadCard_pos M.nK M.nPC M.nσ M.C hnσ
  let fn : β → ℕ := fun x ↦ (eb x).length; let fm : β → ℕ := fun x ↦ p.eval (eb x).length
  let fB : β → ℕ := fun x ↦ max (fn x) (fm x) + 3; let fNumT : β → ℕ := fun x ↦ fB x * K
  have hn := computableInPolyTime_length eb; have hm := computableInPolyTime_evalPoly_unary eb p
  have hB : ComputableInPolyTime eb unaryUnit fB := (pbin computableInPolyTime_add_unary
    (pbin computableInPolyTime_add_unary hn (pbin computableInPolyTime_sub_unary hm hn))
    (pconst 3)).of_eq fun x ↦ by dsimp only [fB, fn, fm]; omega
  have hNumT : ComputableInPolyTime eb unaryUnit fNumT :=
    pbin computableInPolyTime_mul_unary hB (pconst K)
  let pairs : List (Fin K × Fin K) :=
    (List.finRange K).flatMap fun p₁ ↦ (List.finRange K).map fun p₂ ↦ (p₁, p₂)
  let encPair := encodeProdList eb unaryUnit; have pfst := computableInPolyTime_fst eb unaryUnit
  have psnd := computableInPolyTime_snd eb unaryUnit
  let fPos1 (r : β × ℕ) := (r.2 / fNumT r.1) / K; let fPay1 (r : β × ℕ) := (r.2 / fNumT r.1) % K
  let fPos2 (r : β × ℕ) := (r.2 % fNumT r.1) / K; let fPay2 (r : β × ℕ) := (r.2 % fNumT r.1) % K
  have haIdx := pbin computableInPolyTime_div_unary psnd (pfst.comp hNumT)
  have hbIdx := pbin computableInPolyTime_mod_unary psnd (pfst.comp hNumT)
  have hpos1 := pbin computableInPolyTime_div_unary haIdx (pconst K)
  have hpay1 := pbin computableInPolyTime_mod_unary haIdx (pconst K)
  have hpos2 := pbin computableInPolyTime_div_unary hbIdx (pconst K)
  have hpay2 := pbin computableInPolyTime_mod_unary hbIdx (pconst K)
  let edgeFn (compat : β → ℕ → ℕ → TilePayload M.nK M.nPC M.nσ M.C →
      TilePayload M.nK M.nPC M.nσ M.C → Bool) (x : β) (a b : ℕ) : Bool :=
    let pay₁ := decodePayload M.nK M.nPC M.nσ M.C hnσ (a % K)
    let pay₂ := decodePayload M.nK M.nPC M.nσ M.C hnσ (b % K)
    validTileCond M inL inR isAcceptSym (eb x) (fm x) (a / K) pay₁ &&
    validTileCond M inL inR isAcceptSym (eb x) (fm x) (b / K) pay₂ &&
    compat x (a / K) (b / K) pay₁ pay₂
  have mkEdgeFlat : ∀ (compat : β → ℕ → ℕ → TilePayload M.nK M.nPC M.nσ M.C →
        TilePayload M.nK M.nPC M.nσ M.C → Bool),
      (∀ pay₁ pay₂, ComputableInPolyTime encPair encodeBool
        (fun r : β × ℕ ↦ compat r.1 (fPos1 r) (fPos2 r) pay₁ pay₂)) →
      ComputableInPolyTime eb (id : List Bool → List Bool)
        (fun x ↦ (List.finRange (fNumT x)).flatMap fun a ↦
          (List.finRange (fNumT x)).map fun b ↦ edgeFn compat x a.1 b.1) := fun compat hcompat ↦ by
    let P (pp : Fin K × Fin K) (r : β × ℕ) : Bool :=
      decide (fPay1 r = pp.1.1) && decide (fPay2 r = pp.2.1) &&
      validTileCond M inL inR isAcceptSym (eb r.1) (fm r.1) (fPos1 r)
        (decodePayload M.nK M.nPC M.nσ M.C hnσ pp.1.1) &&
      validTileCond M inL inR isAcceptSym (eb r.1) (fm r.1) (fPos2 r)
        (decodePayload M.nK M.nPC M.nσ M.C hnσ pp.2.1) &&
      compat r.1 (fPos1 r) (fPos2 r) (decodePayload M.nK M.nPC M.nσ M.C hnσ pp.1.1)
        (decodePayload M.nK M.nPC M.nσ M.C hnσ pp.2.1)
    have hP : ∀ pp ∈ pairs, ComputableInPolyTime encPair encodeBool (P pp) := fun pp _ ↦
      ((((pcmp computableInPolyTime_eq_unary hpay1 (pconst pp.1.1)).and
        (pcmp computableInPolyTime_eq_unary hpay2 (pconst pp.2.1))).and
        (computableInPolyTime_validTileCond_const M inL inR isAcceptSym _ hm hpos1)).and
        (computableInPolyTime_validTileCond_const M inL inR isAcceptSym _ hm hpos2)).and
        (hcompat _ _)
    have hCell : ComputableInPolyTime encPair encodeBool
        (fun r : β × ℕ ↦ edgeFn compat r.1 (r.2 / fNumT r.1) (r.2 % fNumT r.1)) := by
      refine (pany_list pairs P hP).of_eq fun r ↦ ?_; dsimp only [P, pairs, edgeFn, fPay1, fPay2]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_flatMap, List.any_map, List.any_eq_true, List.mem_finRange, true_and,
        Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨_, _, ⟨⟨⟨⟨hp1, hp2⟩, h1⟩, h2⟩, h3⟩⟩ ↦ by rw [hp1, hp2]; exact ⟨⟨h1, h2⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦
          ⟨⟨_, Nat.mod_lt _ hK⟩, ⟨_, Nat.mod_lt _ hK⟩, ⟨⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩, h3⟩⟩⟩
    exact ((pbin computableInPolyTime_mul_unary hNumT hNumT).build_bool_list hCell).of_eq fun x ↦
      (finRange_flatMap_map_eq_range_map (fNumT x) (edgeFn compat x)).symm
  have hHorizFlat := mkEdgeFlat
    (fun x p₁ p₂ pay₁ pay₂ ↦ horizCompatCond M (fm x) (fB x) p₁ p₂ pay₁ pay₂)
    fun pay₁ pay₂ ↦ computableInPolyTime_horizCompat_const M pay₁ pay₂
      (pfst.comp hm) (pfst.comp hB) hpos1 hpos2
  have hVertFlat := mkEdgeFlat
    (fun x p₁ p₂ pay₁ pay₂ ↦ vertCompatCond M (fm x) p₁ p₂ pay₁ pay₂)
    fun pay₁ pay₂ ↦ computableInPolyTime_vertCompat_const M pay₁ pay₂ (pfst.comp hm) hpos1 hpos2
  have hStartEnc : ComputableInPolyTime eb (id : List Bool → List Bool)
      (fun x ↦ encodeBinaryNatList [encodePayload (startPayload M (fm x))]) :=
    (pite_prop (P := fun x ↦ fm x = 0) (pcmp computableInPolyTime_eq_unary hm (pconst 0))
      (pconst (encodeBinaryNatList [encodePayload (startPayload M 0)]))
      (pconst (encodeBinaryNatList [encodePayload (startPayload M 1)]))).of_eq fun x ↦ by
      by_cases hm0 : fm x = 0 <;> simp [hm0, fm, startPayload]
  have hSizeEnc := computableInPolyTime_encodeBinaryNatSingleton_of_bits
    ((papp (((computableInPolyTime_evalPoly_unary eb q).prodMk (pconst false)).comp
      computableInPolyTime_list_replicate) (pconst [true])).of_eq fun x ↦
      (encodeBinaryNat_two_pow _).symm)
  have hEncAll := papp (papp (papp (papp (computableInPolyTime_encodeBinaryNatSingleton_of_bits
      (hNumT.comp computableInPolyTime_encodeBinaryNat_unary))
    hHorizFlat) hVertFlat) hStartEnc) hSizeEnc
  rcases computableInPolyTime_iff.mp hEncAll with ⟨Menc⟩
  refine computableInPolyTime_iff.mpr ⟨{ Menc with outputsFun := fun x ↦ ?_ }⟩
  simpa only [encodeBinaryBoundedTilingInst_def, encodeTilingSystem_def, buildTilingInst, edgeFn,
    fNumT, fB, fm, fn, K, encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_nil,
    List.append_assoc, id_eq] using Menc.outputsFun x

/-- `Binary Bounded Tiling` is unconditionally $\mathrm{NEXPTIME}$-hard under its canonical
binary encoding `encodeBinaryBoundedTilingInst` (Lewis & Papadimitriou 1998, Exercise 7.2.2). -/
theorem binaryBoundedTilingLang_isNEXPTIMEHard :
    IsNEXPTIMEHard encodeBinaryBoundedTilingInst binaryBoundedTilingLang := by
  intro β βΓ _ eb L' hL'; rcases hL' with ⟨p, MV, V, hVTime, hVL⟩
  let M : MicroCompiled MV.tm := compileFinTM2 MV.tm
  let inL : βΓ → Fin M.C := fun a ↦ M.inSym (MV.inputAlphabet.symm (.inl a))
  let inR : Bool → Fin M.C := fun b ↦ M.inSym (MV.inputAlphabet.symm (.inr b))
  have hinR : Function.Injective inR :=
    M.inSym_injective.comp (MV.inputAlphabet.symm.injective.comp Sum.inr_injective)
  let isAcceptSym : Fin M.C → Bool := fun c ↦
    match M.ev MV.tm.k₁ c with | some s => MV.outputAlphabet s | none => false
  let q : Polynomial ℕ := gridExpPoly p (M.maxDepth + 1)
  have hmap (x : β) (w : List Bool) : ((encodeProdList eb id (x, w)).map
      MV.inputAlphabet.invFun).map M.inSym = (eb x).map inL ++ w.map inR := by
    simp [encodeProdList_apply, inL, inR, Function.comp_def]
  have hsim_of : ∀ (x : β) (w : List Bool) (hw : w.length ≤ 2 ^ p.eval (eb x).length),
      let res := (microStep M.prog)^[M.maxDepth * 2 ^ p.eval (eb x).length] (some M.pcMain,
        M.vInit, fun j ↦ if j = M.eK MV.tm.k₀ then (eb x).map inL ++ w.map inR else [])
      res.1 = none ∧ (res.2.2 (M.eK MV.tm.k₁)).head?.bind (M.ev MV.tm.k₁) =
        some (MV.outputAlphabet.invFun (V (x, w))) := fun x w hw ↦ by
    obtain ⟨hout_t⟩ := hVTime x w hw; have hsim := M.simulate_outputsInTime hout_t
    have hout_head : ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun).head? =
        some (MV.outputAlphabet.invFun (V (x, w))) := by simp [encodeBool]
    rw [hout_head] at hsim; simpa only [hmap x w] using hsim
  refine polyTimeManyOneReducible_iff.mpr ⟨fun x ↦ buildTilingInst M inL inR isAcceptSym
      (p.eval (eb x).length) (2 ^ (q.eval (eb x).length)) (eb x),
    computableInPolyTime_buildTilingInst eb M inL inR isAcceptSym p q, fun x ↦ ?_⟩
  rw [hVL x, buildTilingInst_mem_iff M inL inR hinR isAcceptSym _ _ (eb x)
    (gridExpPoly_bound p (M.maxDepth + 1) (eb x).length) fun w hw ↦ (hsim_of x w hw).1]
  refine exists_congr fun w ↦ and_congr_right fun hw ↦ ?_; obtain ⟨hres1, hres2⟩ := hsim_of x w hw
  rcases hhead : (((microStep M.prog)^[M.maxDepth * 2 ^ p.eval (eb x).length] (some M.pcMain,
      M.vInit, fun j ↦ if j = M.eK MV.tm.k₀ then (eb x).map inL ++ w.map inR else [])).2.2
      (M.eK MV.tm.k₁)).head? with _ | sym
  · rw [hhead] at hres2; cases hres2
  · rw [hhead, Option.bind_some] at hres2
    refine ⟨fun hV ↦ ⟨hres1, sym, hhead, by simp [isAcceptSym, hres2, hV]⟩, fun ⟨_, _, h, a⟩ ↦ ?_⟩
    obtain rfl := Option.some.inj (hhead.symm.trans h); simpa [isAcceptSym, hres2] using a

end Papers.arxiv_2408_02550
