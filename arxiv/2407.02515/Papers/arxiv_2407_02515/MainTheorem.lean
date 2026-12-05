module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Nechesov, "Functional variant of
   Polynomial Analogue of Gandy's Fixed Point Theorem", arXiv:2407.02515 (v1),
   https://arxiv.org/abs/2407.02515v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02515.Defs
public import Papers.arxiv_2407_02515.FixedPoint
public import Papers.arxiv_2407_02515.BottomUpBFS
public import Papers.arxiv_2407_02515.RankBounds
public import PaperLib.Computability.Complexity.PolynomialTime.Defs

import Papers.arxiv_2407_02515.BitDecoding
import Papers.arxiv_2407_02515.ClockedMachine
import PaperLib.Computability.Complexity.BitChunkList
import PaperLib.Computability.Complexity.HereditaryList
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

/-!
# Main Theorem: Polynomial-Time Computability of GNF Least Fixed Points

Proves the main theorem of Andrey Nechesov's *Functional variant of Polynomial Analogue of Gandy's
Fixed Point Theorem* (`arXiv:2407.02515v1`): every component `fStar S i` of the least fixed
point of a polynomial-time GNF-system `S : GNFSystem e falseAtom L₀ n` is deterministic
polynomial-time computable under `e`, via bottom-up dynamic programming along the BFS subnode
linearization `postSubnodesOfDepth w (e w).length` from `BottomUpBFS.lean` bounded by the
simultaneous rank-induction size bound `exists_rank_size_bound` from `RankBounds.lean`.

## Main declarations

- `fStar_computableInPolyTime`: polynomial-time computability `ComputableInPolyTime e e (fStar S i)`
  for each `i : Fin n`.
- `polyGNF_leastFixedPoint_computableInPolyTime`: combined main theorem asserting fixed point,
  least fixed point under `tupleExtends falseAtom`, and polynomial-time computability of every
  component `fStar S i`.

All results are proved under standard Lean axioms.

## Source correspondence

- `main.tex` lines 98--100:
  Theorem (Functional variant of Polynomial Analogue of Gandy's Fixed Point Theorem).

## Formalization Notes

- `main.tex` lines 50--58 omits strictness on `false` during term evaluation; `gammaStep` and
  `fStar` use `strictEvalTerm` from `Defs.lean` and `FixedPoint.lean`, and the bottom-up DP checks
  for any recursive call returning `.atom falseAtom`.
-/

public section

namespace Papers.arxiv_2407_02515

open Computability FirstOrder FirstOrder.Language Turing

/-! ### Section 1: Raw Bit Transfers, Chunk Access, Fin Dispatch, and Chunk Search -/

section RawBitHelpers

private abbrev BId : List Bool → List Bool := id

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma encBitChunksId : ComputableInPolyTime encodeBitChunks BId encodeBitChunks :=
  (computableInPolyTime_id BId).reencode fun _ ↦ rfl

private lemma exists_rawInBits_of_computableInPolyTime {α β αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List Bool} {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    ∃ fRaw : List Bool → List Bool, ComputableInPolyTime BId BId fRaw ∧
      ∀ a : α, fRaw (encodeListToBits (ea a)) = eb (f a) := by
  obtain ⟨fRawΓ, hfRawΓ, hEq⟩ := exists_rawBits_of_computableInPolyTime hf
  exact ⟨fun bs ↦ decodeListFromBits Bool (fRawΓ bs),
    hfRawΓ.comp (computableInPolyTime_decodeListFromBits Bool),
    fun a ↦ by dsimp only; rw [hEq, decodeListFromBits_encodeListToBits]⟩

private lemma exists_raw_to_unary {α : Type} {ea : α → List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ∃ fRaw : List Bool → ℕ, ComputableInPolyTime BId unaryUnit fRaw ∧
      ∀ a : α, fRaw (ea a) = f a := by
  obtain ⟨fRawU, hfRawU, hEq⟩ := exists_raw_of_computableInPolyTime hf
  exact ⟨fun bs ↦ (fRawU bs).length,
    hfRawU.comp (computableInPolyTime_length (id : List Unit → List Unit)),
    fun a ↦ by dsimp only; rw [hEq, length_unaryUnit]⟩

private lemma exists_rawInBits_to_unary {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ∃ fRaw : List Bool → ℕ, ComputableInPolyTime BId unaryUnit fRaw ∧
      ∀ a : α, fRaw (encodeListToBits (ea a)) = f a := by
  obtain ⟨fRawΓ, hfRawΓ, hEq⟩ := exists_rawBits_of_computableInPolyTime hf
  exact ⟨fun bs ↦ (decodeListFromBits Unit (fRawΓ bs)).length,
    (hfRawΓ.comp (computableInPolyTime_decodeListFromBits Unit)).comp
      (computableInPolyTime_length (id : List Unit → List Unit)),
    fun a ↦ by dsimp only; rw [hEq, decodeListFromBits_encodeListToBits, length_unaryUnit]⟩

private noncomputable def chunkGetD : List Bool → ℕ → List Bool :=
  let raw := Classical.choose
    (exists_raw_of_computableInPolyTime computableInPolyTime_bitChunks_getD)
  fun bs k ↦ raw (encodeProdList BId unaryUnit (bs, k))

private lemma computableInPolyTime_chunkGetD :
    ComputableInPolyTime (encodeProdList BId unaryUnit) BId (fun p ↦ chunkGetD p.1 p.2) :=
  (computableInPolyTime_encode_id (encodeProdList BId unaryUnit)).comp
    (Classical.choose_spec
      (exists_raw_of_computableInPolyTime computableInPolyTime_bitChunks_getD)).1

private lemma chunkGetD_encodeBitChunks (xss : List (List Bool)) (k : ℕ) :
    chunkGetD (encodeBitChunks xss) k = xss.getD k [] := by
  have hSpec := (Classical.choose_spec
    (exists_raw_of_computableInPolyTime computableInPolyTime_bitChunks_getD)).2 (xss, k)
  simpa only [chunkGetD, encodeProdList_def, BId, id_eq] using hSpec

private lemma computableInPolyTime_finDispatch {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (d : β) :
    ∀ {n : ℕ} (g : Fin n → α → β), (∀ j : Fin n, ComputableInPolyTime ea eb (g j)) →
      ComputableInPolyTime (encodeProdList ea unaryUnit) eb
        (fun p : α × ℕ ↦ if h : p.2 < n then g ⟨p.2, h⟩ p.1 else d)
  | 0, _, _ => by
    let _ := Fintype.ofFinite αΓ
    exact (pconst d).of_eq fun ⟨_, k⟩ ↦ by simp [show ¬ k < 0 by omega]
  | n + 1, g, hg => by
    let _ := Fintype.ofFinite αΓ
    have hInit := computableInPolyTime_finDispatch d
      (fun j a ↦ g ⟨j.1, Nat.lt_succ_of_lt j.2⟩ a) (fun j ↦ hg ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
    have hLast := (computableInPolyTime_fst ea unaryUnit).comp (hg ⟨n, Nat.lt_succ_self n⟩)
    have hEqN : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
        (fun p : α × ℕ ↦ decide (p.2 = n)) :=
      (psnd.prodMk (pconst n)).comp computableInPolyTime_eq_unary
    refine (ComputableInPolyTime.ite hEqN hLast hInit).of_eq fun ⟨a, k⟩ ↦ ?_
    dsimp only; by_cases hkn : k = n
    · subst hkn; simp
    · simp only [decide_eq_false hkn, Bool.false_eq_true, ↓reduceIte]
      by_cases h : k < n <;> simp [h, hkn, Nat.lt_succ_iff, le_iff_lt_or_eq]

private noncomputable def findChunkIdxStep
    (p : (((List Bool × ℕ) × List Bool) × ℕ) × List Bool) : List Bool :=
  if decide (p.2.length = p.1.1.1.2) && decide (chunkGetD p.1.1.1.1 p.1.2 = p.1.1.2) then
    List.replicate p.1.2 true
  else p.2

private noncomputable def findChunkIdx (nsBits : List Bool) (idx : ℕ)
    (target : List Bool) : ℕ :=
  (iterUnary findChunkIdxStep (fun x ↦ List.replicate x.1.2 true)
    ((nsBits, idx), target) idx).length

private lemma computableInPolyTime_findChunkIdx :
    ComputableInPolyTime (encodeProdList (encodeProdList BId unaryUnit) BId) unaryUnit
      (fun x ↦ findChunkIdx x.1.1 x.1.2 x.2) := by
  let ea := encodeProdList (encodeProdList BId unaryUnit) BId
  let init : (List Bool × ℕ) × List Bool → List Bool := fun x ↦ List.replicate x.1.2 true
  have hbound : ComputableInPolyTime ea unaryUnit (fun x : (List Bool × ℕ) × List Bool ↦ x.1.2) :=
    pfst.comp psnd
  have hinit : ComputableInPolyTime ea BId init :=
    (hbound.prodMk (pconst true)).comp computableInPolyTime_list_replicate
  let encStep := encodeProdList (encodeProdList ea unaryUnit) BId
  have hcurLen : ComputableInPolyTime encStep unaryUnit
      (fun p : (((List Bool × ℕ) × List Bool) × ℕ) × List Bool ↦ p.2.length) :=
    psnd.comp (computableInPolyTime_length BId)
  have hx : ComputableInPolyTime encStep ea
      (fun p : (((List Bool × ℕ) × List Bool) × ℕ) × List Bool ↦ p.1.1) :=
    (pfst (ea := encodeProdList ea unaryUnit) (eb := BId)).comp
      (pfst (ea := ea) (eb := unaryUnit))
  have hq : ComputableInPolyTime encStep unaryUnit
      (fun p : (((List Bool × ℕ) × List Bool) × ℕ) × List Bool ↦ p.1.2) :=
    (pfst (ea := encodeProdList ea unaryUnit) (eb := BId)).comp psnd
  have hget := (((hx.comp pfst).comp pfst).prodMk hq).comp computableInPolyTime_chunkGetD
  have hcond := ((hcurLen.prodMk ((hx.comp pfst).comp psnd)).comp computableInPolyTime_eq_unary).and
    ((hget.prodMk (hx.comp psnd)).comp computableInPolyTime_list_eq_bool)
  have hstep : ComputableInPolyTime encStep BId findChunkIdxStep :=
    ComputableInPolyTime.ite hcond ((hq.prodMk (pconst true)).comp
      computableInPolyTime_list_replicate) psnd
  have hlenBound : ∀ (x : (List Bool × ℕ) × List Bool) (j : ℕ), j ≤ x.1.2 →
      (iterUnary findChunkIdxStep init x j).length ≤ Polynomial.X.eval (ea x).length := by
    intro x j hj
    have hle : (iterUnary findChunkIdxStep init x j).length ≤ x.1.2 := by
      induction j with
      | zero => rw [iterUnary_zero]; simp [init]
      | succ j ih =>
        rw [iterUnary_succ]; dsimp only [findChunkIdxStep]; split_ifs
        · simp; omega
        · exact ih (by omega)
    refine hle.trans ?_
    simp only [Polynomial.eval_X, ea, length_encodeProdList, length_unaryUnit]; omega
  exact ((hbound.iterate_unary hinit hstep Polynomial.X hlenBound).comp
    (computableInPolyTime_length BId)).of_eq fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private lemma findChunkIdx_spec {xss : List (List Bool)} {idx : ℕ} {target : List Bool}
    (hex : ∃ q < idx, xss.getD q [] = target) :
    findChunkIdx (encodeBitChunks xss) idx target < idx ∧
      xss.getD (findChunkIdx (encodeBitChunks xss) idx target) [] = target := by
  let x := ((encodeBitChunks xss, idx), target)
  let init : (List Bool × ℕ) × List Bool → List Bool := fun y ↦ List.replicate y.1.2 true
  have hinv : ∀ k ≤ idx,
      (∃ q < k, xss.getD q [] = target) ∧ (iterUnary findChunkIdxStep init x k).length < k ∧
          xss.getD (iterUnary findChunkIdxStep init x k).length [] = target ∨
      (∀ q < k, xss.getD q [] ≠ target) ∧
          iterUnary findChunkIdxStep init x k = List.replicate idx true := by
    intro k hk; induction k with
    | zero => right; exact ⟨fun q hq ↦ by omega, by rw [iterUnary_zero]⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨⟨q, hqk, hqeq⟩, hlen, hget⟩ | ⟨hnone, hcur⟩
      · left; have hstepEq : findChunkIdxStep ((x, k), iterUnary findChunkIdxStep init x k) =
            iterUnary findChunkIdxStep init x k := by
          conv_lhs => dsimp only [findChunkIdxStep]
          split_ifs with hcond
          · simp only [Bool.and_eq_true, decide_eq_true_eq, x] at hcond
            dsimp only [x] at hlen; omega
          · rfl
        rw [iterUnary_succ, hstepEq]; exact ⟨⟨q, by omega, hqeq⟩, by omega, hget⟩
      · by_cases hk_eq : xss.getD k [] = target
        · left; refine ⟨⟨k, Nat.lt_succ_self k, hk_eq⟩, ?_⟩
          rw [iterUnary_succ, hcur]; dsimp only [findChunkIdxStep, x]; split_ifs with hcond
          · exact ⟨by simp, by simpa [List.getD_eq_getElem?_getD] using hk_eq⟩
          · simp only [List.length_replicate, decide_true, chunkGetD_encodeBitChunks,
              Bool.true_and, decide_eq_true_eq] at hcond
            exact (hcond hk_eq).elim
        · right; refine ⟨fun q hq ↦ ?_, ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | rfl
            · exact hnone q hlt
            · exact hk_eq
          · rw [iterUnary_succ, hcur]; dsimp only [findChunkIdxStep, x]; split_ifs with hcond
            · simp only [List.length_replicate, decide_true, chunkGetD_encodeBitChunks,
                Bool.true_and, decide_eq_true_eq] at hcond
              exact (hk_eq hcond).elim
            · rfl
  rcases hinv idx le_rfl with ⟨_, hlen, hget⟩ | ⟨hnone, _⟩
  · exact ⟨hlen, hget⟩
  · rcases hex with ⟨q, hq, hqeq⟩; exact (hnone q hq hqeq).elim

private lemma list_take_succ_getElem {α : Type*} (xs : List α) {d : ℕ} (hd : d < xs.length) :
    xs.take (d + 1) = xs.take d ++ [xs[d] ] := by
  induction xs generalizing d with
  | nil => simp at hd
  | cons x xs ih =>
    cases d with
    | zero => rfl
    | succ d =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hd
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append, ih hd]

private lemma list_getD_map {α β : Type*} (xs : List α) (f : α → β) (d : β) {k : ℕ}
    (hk : k < xs.length) : (xs.map f).getD k d = f xs[k] := by
  simp [List.getD_eq_getElem?_getD, hk]

private lemma sum_map_le_length_mul {α : Type*} (xs : List α) (f : α → ℕ) (B : ℕ)
    (hf : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
    have hx := hf x List.mem_cons_self
    have hxs := ih fun y hy ↦ hf y (List.mem_cons_of_mem x hy)
    omega

end RawBitHelpers

/-! ### Section 2: Bottom-Up DP Cell and Row Evaluation -/

section DPEval

private abbrev B3Id : List (Bool ⊕ (Bool ⊕ Bool)) → List (Bool ⊕ (Bool ⊕ Bool)) := id

private noncomputable def dpYElem (falseBits nsBits : List Bool) (idx : ℕ)
    (rowsBits callsBits chBits : List Bool) (rNat : ℕ) : List Bool :=
  let cEntry := chunkGetD callsBits rNat
  if !(cEntry.headD false) then falseBits
  else chunkGetD (chunkGetD rowsBits (findChunkIdx nsBits idx (chunkGetD chBits rNat)))
    cEntry.tail.length

private noncomputable def dpCellAt {n : ℕ} (falseBits : List Bool)
    (f0Raw γRaw : Fin n → List Bool → List Bool) (arityRaw : List Bool → ℕ)
    (childrenRaw : List Bool → List Bool) (termArityRaw : List Bool → ℕ)
    (recCallsRaw : List Bool → List Bool) (evalRawBits : List (Bool ⊕ (Bool ⊕ Bool)) → List Bool)
    (j : Fin n) (x : (ℕ × List Bool) × List Bool) : List Bool :=
  let uBits := chunkGetD x.1.2 x.1.1
  let f0Bits := f0Raw j uBits
  if !(decide (f0Bits = falseBits)) then f0Bits
  else
    let gBits := γRaw j uBits
    if !(gBits.headD false) then falseBits
    else
      let tBits := gBits.tail
      let uArity := arityRaw uBits
      if !(decide (uArity = termArityRaw tBits)) then falseBits
      else
        let callsBits := recCallsRaw tBits
        let chBits := childrenRaw uBits
        let ysBits := encodeBitChunks ((List.range uArity).map fun rNat ↦
          dpYElem falseBits x.1.2 x.1.1 x.2 callsBits chBits rNat)
        let hasFalseRec := (List.range uArity).any fun rNat ↦
          (chunkGetD callsBits rNat).headD false && decide (chunkGetD ysBits rNat = falseBits)
        if hasFalseRec then falseBits
        else evalRawBits (encodeProdList BId (encodeProdList BId BId) (tBits, (chBits, ysBits)))

private noncomputable def dpRow {n : ℕ} (falseBits : List Bool)
    (f0Raw γRaw : Fin n → List Bool → List Bool) (arityRaw : List Bool → ℕ)
    (childrenRaw : List Bool → List Bool) (termArityRaw : List Bool → ℕ)
    (recCallsRaw : List Bool → List Bool) (evalRawBits : List (Bool ⊕ (Bool ⊕ Bool)) → List Bool)
    (x : (ℕ × List Bool) × List Bool) : List Bool :=
  encodeBitChunks ((List.range n).map fun jNat ↦
    if hj : jNat < n then
      dpCellAt falseBits f0Raw γRaw arityRaw childrenRaw termArityRaw recCallsRaw
        evalRawBits ⟨jNat, hj⟩ x
    else [])

private noncomputable def dpStep {M : Type} {n : ℕ} (falseBits : List Bool)
    (f0Raw γRaw : Fin n → List Bool → List Bool) (arityRaw : List Bool → ℕ)
    (childrenRaw : List Bool → List Bool) (termArityRaw : List Bool → ℕ)
    (recCallsRaw : List Bool → List Bool) (evalRawBits : List (Bool ⊕ (Bool ⊕ Bool)) → List Bool)
    (p : (HWList M × ℕ) × List Bool) : List Bool :=
  let nsBits := chunkGetD p.2 0
  let rowsBits := chunkGetD p.2 1
  let rowNew := dpRow falseBits f0Raw γRaw arityRaw childrenRaw termArityRaw recCallsRaw
    evalRawBits ((p.1.2, nsBits), rowsBits)
  encodeBitChunks [nsBits, rowsBits ++ encodeBitChunks [rowNew] ]

private lemma computableInPolyTime_dpCellAt {n : ℕ} (falseBits : List Bool)
    {f0Raw γRaw : Fin n → List Bool → List Bool} {arityRaw : List Bool → ℕ}
    {childrenRaw : List Bool → List Bool} {termArityRaw : List Bool → ℕ}
    {recCallsRaw : List Bool → List Bool}
    {evalRawBits : List (Bool ⊕ (Bool ⊕ Bool)) → List Bool}
    (hf0 : ∀ j, ComputableInPolyTime BId BId (f0Raw j))
    (hγ : ∀ j, ComputableInPolyTime BId BId (γRaw j))
    (har : ComputableInPolyTime BId unaryUnit arityRaw)
    (hch : ComputableInPolyTime BId BId childrenRaw)
    (htar : ComputableInPolyTime BId unaryUnit termArityRaw)
    (hrc : ComputableInPolyTime BId BId recCallsRaw)
    (heval : ComputableInPolyTime B3Id BId evalRawBits) (j : Fin n) :
    ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit BId) BId) BId
      (dpCellAt falseBits f0Raw γRaw arityRaw childrenRaw termArityRaw recCallsRaw
        evalRawBits j) := by
  let encS := encodeProdList (encodeProdList unaryUnit BId) BId
  have huBits : ComputableInPolyTime encS BId
      (fun x : (ℕ × List Bool) × List Bool ↦ chunkGetD x.1.2 x.1.1) :=
    ((pfst.comp psnd).prodMk (pfst.comp pfst)).comp computableInPolyTime_chunkGetD
  have hf0Bits := huBits.comp (hf0 j)
  have hgBits := huBits.comp (hγ j)
  have htBits := hgBits.comp computableInPolyTime_list_tail
  have huArity := huBits.comp har
  have hcallsBits := htBits.comp hrc
  have hchBits := huBits.comp hch
  have hcEntry := ((pfst.comp hcallsBits).prodMk psnd).comp computableInPolyTime_chunkGetD
  have hnotRec := (hcEntry.comp computableInPolyTime_list_headD).not
  have hjNat := (hcEntry.comp computableInPolyTime_list_tail).comp (computableInPolyTime_length BId)
  have hchildBits := ((pfst.comp hchBits).prodMk psnd).comp computableInPolyTime_chunkGetD
  have hq := (((pfst.comp (pfst.comp psnd)).prodMk (pfst.comp (pfst.comp pfst))).prodMk
    hchildBits).comp computableInPolyTime_findChunkIdx
  have hrowQ := ((pfst.comp psnd).prodMk hq).comp computableInPolyTime_chunkGetD
  have hYElem := ComputableInPolyTime.ite hnotRec (pconst falseBits)
    ((hrowQ.prodMk hjNat).comp computableInPolyTime_chunkGetD)
  have hysBits := (huArity.build_bitChunks hYElem).comp encBitChunksId
  have hhasFalseRec := huArity.exists_lt ((hcEntry.comp computableInPolyTime_list_headD).and
    (((((pfst.comp hysBits).prodMk psnd).comp computableInPolyTime_chunkGetD).prodMk
      (pconst falseBits)).comp computableInPolyTime_list_eq_bool))
  have hevalRes := ((htBits.prodMk (hchBits.prodMk hysBits)).comp
    (computableInPolyTime_encode_id (encodeProdList BId (encodeProdList BId BId)))).comp heval
  have hc1 := ((hf0Bits.prodMk (pconst falseBits)).comp computableInPolyTime_list_eq_bool).not
  have hc2 := (hgBits.comp computableInPolyTime_list_headD).not
  have hc3 := ((huArity.prodMk (htBits.comp htar)).comp computableInPolyTime_eq_unary).not
  exact ComputableInPolyTime.ite hc1 hf0Bits
    (ComputableInPolyTime.ite hc2 (pconst falseBits)
      (ComputableInPolyTime.ite hc3 (pconst falseBits)
        (ComputableInPolyTime.ite hhasFalseRec (pconst falseBits) hevalRes)))

private lemma computableInPolyTime_dpRow {n : ℕ} (falseBits : List Bool)
    {f0Raw γRaw : Fin n → List Bool → List Bool} {arityRaw : List Bool → ℕ}
    {childrenRaw : List Bool → List Bool} {termArityRaw : List Bool → ℕ}
    {recCallsRaw : List Bool → List Bool}
    {evalRawBits : List (Bool ⊕ (Bool ⊕ Bool)) → List Bool}
    (hf0 : ∀ j, ComputableInPolyTime BId BId (f0Raw j))
    (hγ : ∀ j, ComputableInPolyTime BId BId (γRaw j))
    (har : ComputableInPolyTime BId unaryUnit arityRaw)
    (hch : ComputableInPolyTime BId BId childrenRaw)
    (htar : ComputableInPolyTime BId unaryUnit termArityRaw)
    (hrc : ComputableInPolyTime BId BId recCallsRaw)
    (heval : ComputableInPolyTime B3Id BId evalRawBits) :
    ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit BId) BId) BId
      (dpRow falseBits f0Raw γRaw arityRaw childrenRaw termArityRaw recCallsRaw evalRawBits) :=
  ((pconst n).build_bitChunks
    (computableInPolyTime_finDispatch ([] : List Bool)
      (dpCellAt falseBits f0Raw γRaw arityRaw childrenRaw termArityRaw recCallsRaw evalRawBits)
      fun j ↦ computableInPolyTime_dpCellAt falseBits hf0 hγ har hch htar hrc heval j)).comp
    encBitChunksId

private lemma computableInPolyTime_dpStep {M Γ : Type} [Finite Γ]
    (e : HWList M → List Γ) {n : ℕ} (falseBits : List Bool)
    {f0Raw γRaw : Fin n → List Bool → List Bool} {arityRaw : List Bool → ℕ}
    {childrenRaw : List Bool → List Bool} {termArityRaw : List Bool → ℕ}
    {recCallsRaw : List Bool → List Bool}
    {evalRawBits : List (Bool ⊕ (Bool ⊕ Bool)) → List Bool}
    (hf0 : ∀ j, ComputableInPolyTime BId BId (f0Raw j))
    (hγ : ∀ j, ComputableInPolyTime BId BId (γRaw j))
    (har : ComputableInPolyTime BId unaryUnit arityRaw)
    (hch : ComputableInPolyTime BId BId childrenRaw)
    (htar : ComputableInPolyTime BId unaryUnit termArityRaw)
    (hrc : ComputableInPolyTime BId BId recCallsRaw)
    (heval : ComputableInPolyTime B3Id BId evalRawBits) :
    ComputableInPolyTime (encodeProdList (encodeProdList e unaryUnit) BId) BId
      (dpStep falseBits f0Raw γRaw arityRaw childrenRaw termArityRaw recCallsRaw evalRawBits) := by
  let _ := Fintype.ofFinite Γ
  have hidx : ComputableInPolyTime (encodeProdList (encodeProdList e unaryUnit) BId) unaryUnit
      (fun p : (HWList M × ℕ) × List Bool ↦ p.1.2) :=
    (computableInPolyTime_fst (encodeProdList e unaryUnit) BId).comp
      (computableInPolyTime_snd e unaryUnit)
  have hns : ComputableInPolyTime (encodeProdList (encodeProdList e unaryUnit) BId) BId
      (fun p : (HWList M × ℕ) × List Bool ↦ chunkGetD p.2 0) :=
    (psnd.prodMk (pconst 0)).comp computableInPolyTime_chunkGetD
  have hrows : ComputableInPolyTime (encodeProdList (encodeProdList e unaryUnit) BId) BId
      (fun p : (HWList M × ℕ) × List Bool ↦ chunkGetD p.2 1) :=
    (psnd.prodMk (pconst 1)).comp computableInPolyTime_chunkGetD
  have hrow := ((hidx.prodMk hns).prodMk hrows).comp
    (computableInPolyTime_dpRow falseBits hf0 hγ har hch htar hrc heval)
  have hpack : ComputableInPolyTime BId BId (fun bs ↦ encodeBitChunks [bs]) :=
    (((computableInPolyTime_id BId).prodMk (pconst ([] : List (List Bool)))).comp
      computableInPolyTime_bitChunks_cons).comp encBitChunksId
  have hnextRows := (hrows.prodMk (hrow.comp hpack)).comp computableInPolyTime_list_append
  exact (((hns.prodMk ((hnextRows.prodMk (pconst ([] : List (List Bool)))).comp
    computableInPolyTime_bitChunks_cons)).comp computableInPolyTime_bitChunks_cons).comp
    encBitChunksId).of_eq fun _ ↦ rfl

private lemma dpRow_eq {M Γ : Type} [Finite Γ] {e : HWList M → List Γ} {falseAtom : M}
    {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) [hS : IsPolyGNFSystem S]
    {f0Raw γRaw : Fin n → List Bool → List Bool} {arityRaw : List Bool → ℕ}
    {childrenRaw : List Bool → List Bool} {termArityRaw : List Bool → ℕ}
    {recCallsRaw : List Bool → List Bool}
    {evalRawBits : List (Bool ⊕ (Bool ⊕ Bool)) → List Bool}
    (hf0 : ∀ j u, f0Raw j (encodeListToBits (e u)) = encodeListToBits (e (S.f₀ j u)))
    (hγ : ∀ j u, γRaw j (encodeListToBits (e u)) = encodeOptionBits S.eTerm (S.γ j u))
    (har : ∀ u, arityRaw (encodeListToBits (e u)) = u.arity)
    (hch : ∀ u, childrenRaw (encodeListToBits (e u)) = encodeHWList e u.children)
    (htar : ∀ kt, termArityRaw (S.eTerm kt) = kt.1)
    (hrc : ∀ kt, recCallsRaw (S.eTerm kt) = encodeRecCallList n (List.ofFn (recCallTarget kt.2)))
    (heval : ∀ p, evalRawBits (encodeProdList S.eTerm
        (encodeProdList (encodeHWList e) (encodeHWList e)) p) =
      encodeListToBits (e ((toXYTerm p.1.2).realize
        (Sum.elim (fun r ↦ p.2.1.getD r.1 (.atom falseAtom))
          (fun r ↦ p.2.2.getD r.1 (.atom falseAtom))))))
    (w : HWList M) {idx : ℕ} (hidx : idx < (postSubnodesOfDepth w (e w).length).length) :
    let ns := postSubnodesOfDepth w (e w).length
    let rowOf : HWList M → List Bool :=
      fun u ↦ encodeHWList e (List.ofFn fun j' : Fin n ↦ fStar S j' u)
    dpRow (encodeListToBits (e (.atom falseAtom))) f0Raw γRaw arityRaw childrenRaw
        termArityRaw recCallsRaw evalRawBits
        ((idx, encodeHWList e ns), encodeBitChunks ((ns.take idx).map rowOf)) =
      rowOf (ns[idx]) := by
  intro ns rowOf
  have hcell : ∀ j : Fin n,
      dpCellAt (encodeListToBits (e (.atom falseAtom))) f0Raw γRaw arityRaw childrenRaw
          termArityRaw recCallsRaw evalRawBits j
          ((idx, encodeHWList e ns), encodeBitChunks ((ns.take idx).map rowOf)) =
        encodeListToBits (e (fStar S j (ns[idx]))) := by
    intro j; set u := ns[idx]; set falseBits := encodeListToBits (e (.atom falseAtom))
    have hinj : Function.Injective (fun v : HWList M ↦ encodeListToBits (e v)) :=
      encodeListToBits_injective.comp hS.toIsPolyHWListEncoding.encode_injective
    have huBits : chunkGetD (encodeHWList e ns) idx = encodeListToBits (e u) := by
      rw [encodeHWList_def, chunkGetD_encodeBitChunks, list_getD_map _ _ _ hidx]
    dsimp only [dpCellAt]; rw [huBits, hf0 j u]
    by_cases hf : S.f₀ j u = .atom falseAtom
    · rw [ite_eq_right_iff.mpr (by simp [hf, falseBits]), hγ j u]
      cases hγu : S.γ j u with
      | none =>
        simp only [encodeOptionBits_none, List.headD_cons, Bool.not_false, ↓reduceIte]
        rw [fStar_of_γ_none S hf hγu]
      | some kt =>
        rcases kt with ⟨k, t⟩
        simp only [encodeOptionBits_some, List.headD_cons, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, List.tail_cons, har u, htar ⟨k, t⟩]
        by_cases hku : u.arity = k
        · simp only [hku, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrc ⟨k, t⟩,
            hch u]
          let ws : Fin k → HWList M := fun r ↦ u.children.getD r.1 (.atom falseAtom)
          let ysFn : Fin k → HWList M := fun r ↦ match recCallTarget t r with
            | some j' => fStar S j' (ws r) | none => .atom falseAtom
          set callsBits := encodeRecCallList n (List.ofFn (recCallTarget t))
          set ysBits := encodeHWList e (List.ofFn ysFn)
          have hcEntry : ∀ r : Fin k,
              chunkGetD callsBits r.1 = encodeOptionBits encodeFinBits (recCallTarget t r) :=
            fun r ↦ by
              dsimp only [callsBits]; rw [encodeRecCallList_def, chunkGetD_encodeBitChunks,
                list_getD_map _ _ _ (by simp [r.2]), List.getElem_ofFn]
          have hysGet : ∀ r : Fin k, chunkGetD ysBits r.1 = encodeListToBits (e (ysFn r)) :=
            fun r ↦ by
              dsimp only [ysBits]; rw [encodeHWList_def, chunkGetD_encodeBitChunks,
                list_getD_map _ _ _ (by simp [r.2]), List.getElem_ofFn]
          have hyElem : ∀ r : Fin k, dpYElem falseBits (encodeHWList e ns) idx
              (encodeBitChunks ((ns.take idx).map rowOf)) callsBits
              (encodeHWList e u.children) r.1 = encodeListToBits (e (ysFn r)) := fun r ↦ by
            dsimp only [dpYElem]; rw [hcEntry r]
            cases hrec : recCallTarget t r with
            | none =>
              simp only [encodeOptionBits_none, List.headD_cons, Bool.not_false, ↓reduceIte]
              simp [ysFn, hrec, falseBits]
            | some j' =>
              simp only [encodeOptionBits_some, List.headD_cons, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte, List.tail_cons, length_encodeFinBits]
              have hr_ch : r.1 < u.children.length := by
                rw [← HWList.arity_eq_children_length, hku]; exact r.2
              set child := u.children[r.1]'hr_ch
              have hchBits : chunkGetD (encodeHWList e u.children) r.1 =
                  encodeListToBits (e child) := by
                rw [encodeHWList_def, chunkGetD_encodeBitChunks, list_getD_map _ _ _ hr_ch]
              rw [hchBits]
              obtain ⟨q₀, hq₀, hnsq₀⟩ := postSubnodesOfDepth_children_earlier
                (rank_le_length_of_polyGNF S w) hidx (List.getElem_mem hr_ch)
              have hfind := findChunkIdx_spec (xss := ns.map fun v ↦ encodeListToBits (e v))
                (idx := idx) (target := encodeListToBits (e child))
                ⟨q₀, hq₀, by rw [list_getD_map _ _ _ (hq₀.trans hidx), hnsq₀]⟩
              rw [← encodeHWList_def] at hfind
              set q := findChunkIdx (encodeHWList e ns) idx (encodeListToBits (e child))
              have hq_eq : ns[q]'(hfind.1.trans hidx) = child := by
                have hget := hfind.2; rw [list_getD_map _ _ _ (hfind.1.trans hidx)] at hget
                exact hinj hget
              have hq_take : q < (ns.take idx).length := by
                rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hidx)]; exact hfind.1
              have hrowQ : chunkGetD (encodeBitChunks ((ns.take idx).map rowOf)) q =
                  rowOf child := by
                rw [chunkGetD_encodeBitChunks, list_getD_map _ _ _ hq_take, List.getElem_take,
                  hq_eq]
              rw [hrowQ]; dsimp only [rowOf]; rw [encodeHWList_def, chunkGetD_encodeBitChunks,
                list_getD_map _ _ _ (by simp [j'.2]), List.getElem_ofFn]
              simp only [child, ysFn, hrec, ws, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hr_ch, Option.getD_some]
          have hysList : ((List.range k).map fun rNat ↦ dpYElem falseBits (encodeHWList e ns) idx
                (encodeBitChunks ((ns.take idx).map rowOf)) callsBits
                (encodeHWList e u.children) rNat) =
              (List.ofFn ysFn).map fun v ↦ encodeListToBits (e v) := by
            refine List.ext_getElem (by simp) fun rNat hrNat _ ↦ ?_
            have hrk : rNat < k := by
              simp only [List.length_map, List.length_range] at hrNat; exact hrNat
            simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
            exact hyElem ⟨rNat, hrk⟩
          rw [hysList, ← encodeHWList_def]
          set hasFalseRec := (List.range k).any fun rNat ↦
            (chunkGetD callsBits rNat).headD false && decide (chunkGetD ysBits rNat = falseBits)
          have hstrictIff : hasFalseRec = true ↔ ∃ r : Fin k, ∃ j' : Fin n,
              recCallTarget t r = some j' ∧ fStar S j' (ws r) = .atom falseAtom := by
            dsimp only [hasFalseRec]; rw [List.any_eq_true]; constructor
            · rintro ⟨rNat, hrMem, hrCond⟩
              let r : Fin k := ⟨rNat, List.mem_range.mp hrMem⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hrCond
              rw [hcEntry r, hysGet r] at hrCond
              cases hrc_r : recCallTarget t r with
              | none => simp [hrc_r] at hrCond
              | some j' =>
                have hyAtom : ysFn r = .atom falseAtom := hinj hrCond.2
                simp only [ysFn, hrc_r] at hyAtom; exact ⟨r, j', hrc_r, hyAtom⟩
            · rintro ⟨r, j', hrc_r, hjAtom⟩
              refine ⟨r.1, List.mem_range.mpr r.2, ?_⟩
              rw [hcEntry r, hysGet r, hrc_r]; simp [ysFn, hrc_r, hjAtom, falseBits]
          rw [fStar_of_γ_some S hf hγu hku, strictEvalTerm_def]
          by_cases hhas : hasFalseRec = true
          · have hex := hstrictIff.mp hhas; dsimp only [ws] at hex
            simp only [hhas, hex, ↓reduceIte]; rfl
          · have hnex : ¬ ∃ r : Fin k, ∃ j' : Fin n,
                recCallTarget t r = some j' ∧ fStar S j' (ws r) = .atom falseAtom :=
              fun h ↦ hhas (hstrictIff.mpr h)
            dsimp only [ws] at hnex
            simp only [hhas, hnex, Bool.false_eq_true, ↓reduceIte]
            have hevalEq := heval (⟨k, t⟩, (u.children, List.ofFn ysFn))
            have hprodEq : encodeProdList BId (encodeProdList BId BId)
                  (S.eTerm ⟨k, t⟩, (encodeHWList e u.children, ysBits)) =
                encodeProdList S.eTerm (encodeProdList (encodeHWList e) (encodeHWList e))
                  (⟨k, t⟩, (u.children, List.ofFn ysFn)) := by simp [encodeProdList_def, ysBits]
            rw [hprodEq, hevalEq]; congr 2
            refine congrArg (Term.realize · _) rfl |>.trans ?_
            congr 1; funext v; cases v with
            | inl _ => rfl
            | inr r => simp [ysFn, ws, List.getD_eq_getElem?_getD]; rfl
        · simp only [hku, decide_false, Bool.not_false, ↓reduceIte]
          rw [fStar_of_arity_ne S hf hγu hku]
    · rw [ite_eq_left_iff.mpr (by simp [hf, hinj.eq_iff, falseBits]), fStar_of_f₀_ne S hf]
  dsimp only [dpRow, rowOf]; conv_rhs => rw [encodeHWList_def]
  congr 1; refine List.ext_getElem (by simp) fun jNat hj _ ↦ ?_
  have hjn : jNat < n := by simp only [List.length_map, List.length_range] at hj; exact hj
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  split_ifs; exact hcell ⟨jNat, hjn⟩

end DPEval

/-! ### Section 3: Outer BFS Dynamic Program and Main Theorem -/

/-- Main theorem (component form): for any polynomial-time GNF-system
`S : GNFSystem e falseAtom L₀ n`, every component `fStar S i` of its least fixed point is
computable in deterministic polynomial time under `e`. -/
theorem fStar_computableInPolyTime {M Γ : Type} [Finite Γ] {e : HWList M → List Γ}
    {falseAtom : M} {L₀ : FirstOrder.Language.{0, 0}} [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) [hS : IsPolyGNFSystem S] (i : Fin n) :
    ComputableInPolyTime e e (fStar S i) := by
  let _ := Fintype.ofFinite Γ
  have hf0Raw := fun j : Fin n ↦ exists_rawBits_of_computableInPolyTime (hS.computable_f₀ j)
  have hγRaw := fun j : Fin n ↦ exists_rawInBits_of_computableInPolyTime (hS.computable_γ j)
  let f0Raw (j : Fin n) := Classical.choose (hf0Raw j)
  let γRaw (j : Fin n) := Classical.choose (hγRaw j)
  obtain ⟨arityRaw, harPoly, harEq⟩ := exists_rawInBits_to_unary
    (computableInPolyTime_arity e falseAtom hS.tail_length_le)
  obtain ⟨childrenRaw, hchPoly, hchEq⟩ := exists_rawInBits_of_computableInPolyTime
    (computableInPolyTime_children e falseAtom hS.tail_length_le)
  obtain ⟨termArityRaw, htarPoly, htarEq⟩ := exists_raw_to_unary hS.computable_termArity
  obtain ⟨recCallsRaw, hrcPoly, hrcEq⟩ := exists_raw_of_computableInPolyTime hS.computable_recCalls
  obtain ⟨evalRawBits, hevalPoly, hevalEq⟩ := exists_raw_of_computableInPolyTime
    (hS.computable_evalTerm.comp
      ((computableInPolyTime_encode_id e).comp computableInPolyTime_encodeListToBits))
  let falseBits := encodeListToBits (e (.atom falseAtom))
  let ns : HWList M → List (HWList M) := fun w ↦ postSubnodesOfDepth w (e w).length
  let N : HWList M → ℕ := fun w ↦ (ns w).length
  let rowOf : HWList M → List Bool :=
    fun u ↦ encodeHWList e (List.ofFn fun j : Fin n ↦ fStar S j u)
  let dpInit : HWList M → List Bool := fun w ↦ encodeBitChunks [encodeHWList e (ns w), [] ]
  let step : (HWList M × ℕ) × List Bool → List Bool :=
    dpStep falseBits f0Raw γRaw arityRaw childrenRaw termArityRaw recCallsRaw evalRawBits
  have hnsPoly : ComputableInPolyTime e (encodeHWList e) ns :=
    computableInPolyTime_postSubnodes e falseAtom hS.one_add_sum_children_length_le
      hS.tail_length_le
  have hNPoly : ComputableInPolyTime e unaryUnit N := by
    have hlen : ComputableInPolyTime (encodeHWList e) unaryUnit List.length := by
      rcases computableInPolyTime_iff.mp (computableInPolyTime_id encodeBitChunks) with ⟨Mid⟩
      have hid : ComputableInPolyTime (encodeHWList e) encodeBitChunks
          (fun ws : List (HWList M) ↦ ws.map fun v ↦ encodeListToBits (e v)) :=
        computableInPolyTime_iff.mpr
          ⟨{ Mid with
               outputsFun := fun ws ↦ by
                 simpa [encodeHWList_def] using
                   Mid.outputsFun (ws.map fun v ↦ encodeListToBits (e v)) }⟩
      exact (hid.comp computableInPolyTime_bitChunks_length).of_eq fun ws ↦ by simp
    exact hnsPoly.comp hlen
  have hdpInitPoly : ComputableInPolyTime e BId dpInit :=
    (((hnsPoly.comp (computableInPolyTime_encode_id (encodeHWList e))).prodMk
      (pconst ([([])] : List (List Bool)))).comp computableInPolyTime_bitChunks_cons).comp
      encBitChunksId
  have hdpStepPoly : ComputableInPolyTime (encodeProdList (encodeProdList e unaryUnit) BId) BId
      step :=
    computableInPolyTime_dpStep e falseBits (fun j ↦ (Classical.choose_spec (hf0Raw j)).1)
      (fun j ↦ (Classical.choose_spec (hγRaw j)).1) harPoly hchPoly htarPoly hrcPoly hevalPoly
  have hdpInv : ∀ (w : HWList M) (d : ℕ), d ≤ N w →
      iterUnary step dpInit w d =
        encodeBitChunks [encodeHWList e (ns w), encodeBitChunks (((ns w).take d).map rowOf)] := by
    intro w d hd
    induction d with
    | zero => rw [iterUnary_zero]; simp [dpInit]
    | succ d ih =>
      have hd_lt : d < N w := hd
      rw [iterUnary_succ, ih (Nat.le_of_lt hd_lt)]
      dsimp only [step, dpStep]
      rw [chunkGetD_encodeBitChunks, chunkGetD_encodeBitChunks,
        List.getD_cons_zero, List.getD_cons_succ, List.getD_cons_zero]
      rw [dpRow_eq S (fun j ↦ (Classical.choose_spec (hf0Raw j)).2)
        (fun j ↦ (Classical.choose_spec (hγRaw j)).2) harEq hchEq htarEq hrcEq hevalEq w hd_lt]
      rw [list_take_succ_getElem (ns w) hd_lt, List.map_append, List.map_cons, List.map_nil,
        encodeBitChunks_append]
  obtain ⟨C, _, p, hp, hSize⟩ := exists_rank_size_bound S
  let B := finiteSymbolBitWidth Γ
  let R := 2 * n * C * B + 2 * n
  let K := 4 * B + 4 * R + 12
  let Sdp : Polynomial ℕ := Polynomial.C K * Polynomial.X ^ (p + 1)
  have hdpSize : ∀ (w : HWList M) (d : ℕ), d ≤ N w →
      (iterUnary step dpInit w d).length ≤ Sdp.eval (e w).length := by
    intro w d hd
    rw [hdpInv w d hd, length_encodeBitChunks]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil]
    set L := (e w).length
    have hL_pos : 1 ≤ L := hS.toIsPolyHWListEncoding.one_le_length w
    have hL_sq : L ≤ L ^ 2 := by simpa using Nat.pow_le_pow_right hL_pos (by decide : 1 ≤ 2)
    have hL2_pow : L ^ 2 ≤ L ^ (p + 1) := Nat.pow_le_pow_right hL_pos (Nat.succ_le_succ hp)
    have hns_len : (ns w).length ≤ L :=
      (length_postSubnodesOfDepth_le_subnodeCount w L).trans
        (subnodeCount_le_length_of_polyGNF S w)
    have hns_bits : (encodeHWList e (ns w)).length ≤ (2 * B + 2) * L ^ (p + 1) := by
      have hsum := (sum_map_le_length_mul (ns w) (fun u ↦ (e u).length * B) (L * B) fun u hu ↦
        Nat.mul_le_mul_right B (mem_postSubnodesOfDepth_length_le e falseAtom hu)).trans
        (Nat.mul_le_mul_right (L * B) hns_len)
      have hns2 : (encodeHWList e (ns w)).length ≤ (2 * B + 2) * L ^ 2 := by
        rw [length_encodeHWList]; nlinarith
      exact hns2.trans (Nat.mul_le_mul_left _ hL2_pow)
    have htake_len : ((ns w).take d).length ≤ L := by
      rw [List.length_take]; exact (Nat.min_le_right _ _).trans hns_len
    have hrows_bits :
        (encodeBitChunks (((ns w).take d).map rowOf)).length ≤ (2 * R + 2) * L ^ (p + 1) := by
      rw [length_encodeBitChunks, List.length_map]
      have hrow_le : ∀ u ∈ ns w, (rowOf u).length ≤ R * L ^ p := fun u hu ↦ by
        dsimp only [rowOf]; rw [length_encodeHWList, List.length_ofFn]
        have huL : (e u).length ≤ L := mem_postSubnodesOfDepth_length_le e falseAtom hu
        have hsum := sum_map_le_length_mul (List.ofFn fun j : Fin n ↦ fStar S j u)
          (fun v ↦ (e v).length * B) (C * L ^ p * B) fun v hv ↦ by
          rw [List.mem_ofFn] at hv; rcases hv with ⟨j, rfl⟩
          exact Nat.mul_le_mul_right B
            ((hSize j u).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left huL p)))
        rw [List.length_ofFn] at hsum
        have hpowp : 1 ≤ L ^ p := Nat.pow_pos hL_pos
        dsimp only [R]; nlinarith
      have hsum := sum_map_le_length_mul (((ns w).take d).map rowOf) List.length (R * L ^ p)
        fun r hr ↦ by
          rw [List.mem_map] at hr; rcases hr with ⟨u, hu, rfl⟩
          exact hrow_le u (List.mem_of_mem_take hu)
      rw [List.length_map] at hsum
      have hL_pow : L ≤ L ^ (p + 1) := hL_sq.trans hL2_pow
      have hpow_succ : L * (R * L ^ p) = R * L ^ (p + 1) := by rw [pow_succ]; ring
      have hsum2 : ((((ns w).take d).map rowOf).map List.length).sum ≤ R * L ^ (p + 1) :=
        hsum.trans ((Nat.mul_le_mul_right _ htake_len).trans_eq hpow_succ)
      nlinarith
    have h1_pow : 1 ≤ L ^ (p + 1) := Nat.pow_pos hL_pos
    simp only [Sdp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    dsimp only [K]; nlinarith
  have hdpFinal := hNPoly.iterate_unary hdpInitPoly hdpStepPoly Sdp hdpSize
  have hrowsFinal := (hdpFinal.prodMk (pconst 1)).comp computableInPolyTime_chunkGetD
  have hlastIdx := (hNPoly.prodMk (pconst 1)).comp computableInPolyTime_sub_unary
  have hrowLast := (hrowsFinal.prodMk hlastIdx).comp computableInPolyTime_chunkGetD
  have houtBits := (hrowLast.prodMk (pconst i.1)).comp computableInPolyTime_chunkGetD
  refine computableInPolyTime_of_encodeListToBits (houtBits.of_eq fun w ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [hdpInv w (N w) le_rfl, chunkGetD_encodeBitChunks, List.getD_cons_succ, List.getD_cons_zero,
    List.take_length, chunkGetD_encodeBitChunks]
  have hne : ns w ≠ [] := postSubnodesOfDepth_ne_nil w (e w).length
  have hlt : N w - 1 < (ns w).length := Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
  have hlast : (ns w)[N w - 1]'hlt = w := by
    rw [← List.getLast_eq_getElem hne]; exact postSubnodesOfDepth_getLast_eq w (e w).length
  rw [list_getD_map _ _ _ hlt, hlast]; dsimp only [rowOf]
  rw [encodeHWList_def, chunkGetD_encodeBitChunks,
    list_getD_map _ _ _ (by simp [i.2]), List.getElem_ofFn]

/-- Main theorem (complete statement corresponding to `main.tex` lines 98--100):
for any polynomial-time GNF-system `S : GNFSystem e falseAtom L₀ n`, `fStar S` is a fixed point
of `gammaStep S`, is the least fixed point under `tupleExtends falseAtom`, and each component
`fStar S i` is computable in polynomial time under `e`. -/
theorem polyGNF_leastFixedPoint_computableInPolyTime {M Γ : Type} [Finite Γ]
    {e : HWList M → List Γ} {falseAtom : M} {L₀ : FirstOrder.Language.{0, 0}}
    [L₀.Structure (HWList M)] {n : ℕ}
    (S : GNFSystem e falseAtom L₀ n) [hS : IsPolyGNFSystem S] :
    gammaStep S (fStar S) = fStar S ∧
    (∀ h : Fin n → HWList M → HWList M, gammaStep S h = h → tupleExtends falseAtom (fStar S) h) ∧
    (∀ i : Fin n, ComputableInPolyTime e e (fStar S i)) :=
  ⟨gammaStep_fStar S, fun _ hh ↦ fStar_least_fixedPoint S hh,
    fun i ↦ fStar_computableInPolyTime S i⟩

end Papers.arxiv_2407_02515
