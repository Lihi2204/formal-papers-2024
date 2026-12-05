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
public import PaperLib.Computability.Complexity.BinaryNat

import PaperLib.Computability.Complexity.BitChunkList
import PaperLib.Computability.Complexity.HereditaryList
import PaperLib.Computability.Complexity.PolynomialTime.Defs
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import Papers.arxiv_2407_02515.BitDecoding
import Papers.arxiv_2407_02515.ClockedMachine
import Papers.arxiv_2407_02515.BottomUpBFS
import Papers.arxiv_2407_02515.MainTheorem
import Mathlib.Tactic.FinCases

/-!
# Concrete Mutually Recursive Witness System for Polynomial Gandy Fixed Points

Constructs a genuine `n = 2` mutually recursive polynomial-time GNF-system `witnessSystem` over
`HWList ℕ` (`falseAtom = 0`, encoding `encodeHWBits encodeBinaryNat`), proves
`IsPolyGNFSystem witnessSystem` via a postorder stack-machine evaluator over
`withUnaryFuns witnessLang 2`, and evaluates `fStar witnessSystem` on depth-`≥ 2` inputs and a
strictness-propagation witness under standard Lean axioms.

## Source correspondence

- `main.tex`: concrete realization of GNF-system Conditions 1--5
  with mutual recursion and strict `false`-atom propagation.
-/

public section

namespace Papers.arxiv_2407_02515

open Computability FirstOrder FirstOrder.Language Turing

/-! ### Section 1: Base Language `witnessLang` and Merge Operation `hwMerge` -/

/-- Base first-order language for the concrete `n = 2` witness system: one `0`-ary symbol
(`Unit`) and one `2`-ary symbol (`Unit`), with no relations. -/
abbrev witnessLang : FirstOrder.Language.{0, 0} where
  Functions := fun | 0 => Unit | 2 => Unit | _ => Empty
  Relations := fun _ ↦ Empty

/-- List-concatenating merge on `HWList ℕ`: concatenates children of two list nodes, preserves a
list node paired with an atom, and returns the first argument on two atoms. -/
def hwMerge : HWList ℕ → HWList ℕ → HWList ℕ
  | .list as, .list bs => .list (as ++ bs)
  | .list as, .atom _ => .list as
  | .atom _, .list bs => .list bs
  | .atom a, .atom _ => .atom a

/-- Definitional unfolding of `hwMerge`. -/
lemma hwMerge_def (a b : HWList ℕ) :
    hwMerge a b = match a, b with
      | .list as, .list bs => .list (as ++ bs) | .list as, .atom _ => .list as
      | .atom _, .list bs => .list bs | .atom m, .atom _ => .atom m := by
  cases a <;> cases b <;> rfl

@[simp, grind =] lemma hwMerge_list_list (as bs : List (HWList ℕ)) :
    hwMerge (.list as) (.list bs) = .list (as ++ bs) := by rfl
@[simp, grind =] lemma hwMerge_list_atom (as : List (HWList ℕ)) (m : ℕ) :
    hwMerge (.list as) (.atom m) = .list as := by rfl
@[simp, grind =] lemma hwMerge_atom_list (m : ℕ) (bs : List (HWList ℕ)) :
    hwMerge (.atom m) (.list bs) = .list bs := by rfl
@[simp, grind =] lemma hwMerge_atom_atom (m k : ℕ) :
    hwMerge (.atom m) (.atom k) = .atom m := by rfl

/-- Canonical `witnessLang`-structure on `HWList ℕ`: the `0`-ary symbol evaluates to `.atom 1`,
and the `2`-ary symbol evaluates to `hwMerge`. -/
instance instWitnessLangStructure : witnessLang.Structure (HWList ℕ) where
  funMap {l} f xs := match l, f with
    | 0, () => .atom 1 | 2, () => hwMerge (xs 0) (xs 1)
    | 1, e => Empty.elim e | _ + 3, e => Empty.elim e
  RelMap {_} r _ := Empty.elim r

/-- Evaluation of the `0`-ary symbol of `witnessLang` under `instWitnessLangStructure`. -/
@[simp] lemma witnessLang_funMap_zero (f : witnessLang.Functions 0) (xs : Fin 0 → HWList ℕ) :
    @Structure.funMap witnessLang (HWList ℕ) instWitnessLangStructure 0 f xs = .atom 1 := by
  cases f; rfl

/-- Evaluation of the `2`-ary symbol of `witnessLang` under `instWitnessLangStructure`. -/
@[simp] lemma witnessLang_funMap_two (f : witnessLang.Functions 2) (xs : Fin 2 → HWList ℕ) :
    @Structure.funMap witnessLang (HWList ℕ) instWitnessLangStructure 2 f xs =
      hwMerge (xs 0) (xs 1) := by cases f; rfl

/-- Unconditional additive encoding-length bound for `hwMerge`. -/
theorem length_encodeHWBits_hwMerge_le (a b : HWList ℕ) :
    (encodeHWBits encodeBinaryNat (hwMerge a b)).length ≤
      (encodeHWBits encodeBinaryNat a).length + (encodeHWBits encodeBinaryNat b).length := by
  cases a with
  | atom _ => cases b <;> simp
  | list as => cases b with
    | atom _ => simp
    | list bs =>
      simp only [hwMerge_list_list, length_encodeHWBits_list, List.map_append, List.sum_append]
      omega

section PolyHelpers

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private def rawHwMergeBits (L₁ L₂ : List Bool) : List Bool :=
  if !(L₁.headD true) && !(L₂.headD true) then L₁.reverse.tail.tail.reverse ++ L₂.tail.tail
  else if !(L₂.headD true) then L₂ else L₁

private lemma rawHwMergeBits_encodeHWBits (a b : HWList ℕ) :
    rawHwMergeBits (encodeHWBits encodeBinaryNat a) (encodeHWBits encodeBinaryNat b) =
      encodeHWBits encodeBinaryNat (hwMerge a b) := by
  cases a <;> cases b <;>
    simp [rawHwMergeBits, encodeAtomBits_def, encodeHWBits_list, List.flatMap_append,
      List.append_assoc]

private lemma computableInPolyTime_rawHwMergeBits :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ rawHwMergeBits p.1 p.2) := by
  let idB : List Bool → List Bool := id
  have hnot : ComputableInPolyTime idB encodeBool (fun L ↦ !(L.headD true)) :=
    ((computableInPolyTime_map Bool.not).comp computableInPolyTime_list_headD).of_eq fun L ↦ by
      cases L <;> simp
  have hL1 : ComputableInPolyTime (encodeProdList idB idB) idB
      (fun p : List Bool × List Bool ↦ p.1.reverse.tail.tail.reverse) :=
    (((pfst.comp computableInPolyTime_list_reverse).comp computableInPolyTime_list_tail).comp
      computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse
  have hL2 : ComputableInPolyTime (encodeProdList idB idB) idB
      (fun p : List Bool × List Bool ↦ p.2.tail.tail) :=
    (psnd.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_tail
  exact ComputableInPolyTime.ite ((pfst.comp hnot).and (psnd.comp hnot))
    ((hL1.prodMk hL2).comp computableInPolyTime_list_append)
    (ComputableInPolyTime.ite (psnd.comp hnot) psnd pfst)

end PolyHelpers

/-- Binary merge `(a, b) ↦ hwMerge a b` is computable in polynomial time under
`encodeHWBits encodeBinaryNat`. -/
theorem computableInPolyTime_hwMerge :
    ComputableInPolyTime
      (encodeProdList (encodeHWBits encodeBinaryNat) (encodeHWBits encodeBinaryNat))
      (encodeHWBits encodeBinaryNat) (fun p ↦ hwMerge p.1 p.2) := by
  let e := encodeHWBits encodeBinaryNat; have heId := computableInPolyTime_encode_id e
  exact computableInPolyTime_reencode_id
    ((((pfst.comp heId).prodMk (psnd.comp heId)).comp computableInPolyTime_rawHwMergeBits).of_eq
      fun ⟨a, b⟩ ↦ rawHwMergeBits_encodeHWBits a b)

/-! ### Section 2: Postorder Term Compilation and Polynomial-Time Evaluator -/

section TermEvalHelpers

private def postorderOps {k : ℕ} : witnessLang.Term (Fin k ⊕ Fin k) → List (ℕ × Bool × ℕ)
  | .var (.inl i) => [(1, false, i.1)]
  | .var (.inr i) => [(2, true, i.1)]
  | @Term.func _ _ 0 _ _ => [(0, false, 0)]
  | @Term.func _ _ 2 _ ts => postorderOps (ts 0) ++ postorderOps (ts 1) ++ [(3, false, 0)]
  | @Term.func _ _ 1 e _ => Empty.elim e
  | @Term.func _ _ (_ + 3) e _ => Empty.elim e

private def encodeOp (op : ℕ × Bool × ℕ) : List Bool :=
  encodeBitChunks [List.replicate op.1 true, [op.2.1], List.replicate op.2.2 true]

private def witnessTermChunks (kt : Σ k, (withUnaryFuns witnessLang 2).Term (Fin k)) :
    List (List Bool) :=
  [ List.replicate kt.1 true, encodeRecCallList 2 (List.ofFn (recCallTarget kt.2)),
    encodeBitChunks ((postorderOps (toXYTerm kt.2)).map encodeOp) ]

private def execOp (wx vy : List (HWList ℕ)) (op : ℕ × Bool × ℕ) (stk : List (HWList ℕ)) :
    List (HWList ℕ) :=
  match op.1 with
  | 0 => .atom 1 :: stk
  | 1 => wx.getD op.2.2 (.atom 0) :: stk
  | 2 => vy.getD op.2.2 (.atom 0) :: stk
  | _ => hwMerge (stk.getD 1 (.atom 0)) (stk.getD 0 (.atom 0)) :: stk.drop 2

private def execOps (wx vy : List (HWList ℕ)) (ops : List (ℕ × Bool × ℕ))
    (stk : List (HWList ℕ)) : List (HWList ℕ) :=
  ops.foldl (fun st op ↦ execOp wx vy op st) stk

private lemma execOps_postorderOps {k : ℕ} (s : witnessLang.Term (Fin k ⊕ Fin k))
    (wx vy stk : List (HWList ℕ)) :
    execOps wx vy (postorderOps s) stk =
      s.realize (Sum.elim (fun r : Fin k ↦ wx.getD r.1 (.atom 0))
        (fun r : Fin k ↦ vy.getD r.1 (.atom 0))) :: stk := by
  induction s generalizing stk with
  | var v => cases v <;> rfl
  | @func l f ts ih =>
    rcases l with _ | _ | _ | _
    · cases f; rfl
    · exact Empty.elim f
    · cases f; simp only [postorderOps, execOps, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change execOp wx vy (3, false, 0)
        (execOps wx vy (postorderOps (ts 1)) (execOps wx vy (postorderOps (ts 0)) stk)) = _
      rw [ih 0 stk, ih 1 _]; simp [execOp, Term.realize_func, witnessLang_funMap_two]
    · exact Empty.elim f

private lemma length_encodeHWBits_atom_one :
    (encodeHWBits encodeBinaryNat (.atom 1)).length = 6 := by
  have h1 : encodeBinaryNat 1 = [true] := by
    have h := (stripTrailingFalse_eq_encodeBinaryNat [true]).symm
    rw [show natOfBits [true] = 1 by rfl] at h; exact h.trans (by decide)
  simp [encodeHWBits_atom, h1]

private lemma length_encodeHWBits_getD_le (xs : List (HWList ℕ)) (idx : ℕ) :
    (encodeHWBits encodeBinaryNat (xs.getD idx (.atom 0))).length ≤
      (encodeHWList (encodeHWBits encodeBinaryNat) xs).length + 4 := by
  let e := encodeHWBits encodeBinaryNat
  induction xs generalizing idx with
  | nil => simp [encodeHWBits_atom, encodeBinaryNat_zero]
  | cons x xs ih => cases idx with
    | zero =>
      rw [List.getD_cons_zero, length_encodeHWList]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := Nat.le_mul_of_pos_right (e x).length (pos_finiteSymbolBitWidth Bool)
      dsimp only [e] at this ⊢; omega
    | succ idx' =>
      rw [List.getD_cons_succ]; have := ih idx'
      have : (encodeHWList e xs).length ≤ (encodeHWList e (x :: xs)).length := by
        rw [length_encodeHWList, length_encodeHWList]; simp only [List.map_cons, List.sum_cons,
          List.length_cons]; omega
      dsimp only [e] at this; omega

private lemma execOp_bounds (wx vy : List (HWList ℕ)) (op : ℕ × Bool × ℕ)
    (stk : List (HWList ℕ)) :
    let e := encodeHWBits encodeBinaryNat
    (execOp wx vy op stk).length ≤ stk.length + 1 ∧
    ((execOp wx vy op stk).map fun u ↦ (e u).length).sum ≤
      (stk.map fun u ↦ (e u).length).sum +
      (encodeHWList e wx).length + (encodeHWList e vy).length + 8 := by
  intro e; dsimp only [execOp]
  rcases op.1 with _ | _ | _ | _
  · have := length_encodeHWBits_atom_one; simp only [List.length_cons, List.map_cons, List.sum_cons]
    dsimp only [e]; omega
  · have := length_encodeHWBits_getD_le wx op.2.2; simp only [List.length_cons, List.map_cons,
      List.sum_cons]; dsimp only [e] at this ⊢; omega
  · have := length_encodeHWBits_getD_le vy op.2.2; simp only [List.length_cons, List.map_cons,
      List.sum_cons]; dsimp only [e] at this ⊢; omega
  · have hm := length_encodeHWBits_hwMerge_le (stk.getD 1 (.atom 0)) (stk.getD 0 (.atom 0))
    have ha0 : (encodeHWBits encodeBinaryNat (.atom 0)).length = 4 := by
      simp [encodeHWBits_atom, encodeBinaryNat_zero]
    rcases stk with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp only [List.drop_nil, List.drop_succ_cons,
      List.drop_zero, List.getD_nil, List.getD_cons_zero, List.getD_cons_succ, List.length_cons,
      List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hm ⊢ <;>
      dsimp only [e] at hm ⊢ <;> omega

private lemma execOps_bounds (wx vy : List (HWList ℕ)) (ops : List (ℕ × Bool × ℕ)) :
    let e := encodeHWBits encodeBinaryNat
    (execOps wx vy ops []).length ≤ ops.length ∧
    ((execOps wx vy ops []).map fun u ↦ (e u).length).sum ≤
      ops.length * ((encodeHWList e wx).length + (encodeHWList e vy).length + 8) := by
  intro e; induction ops using List.reverseRecOn with
  | nil => simp [execOps]
  | append_singleton ops op ih =>
    simp only [execOps, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_cons, List.length_nil]
    have hb := execOp_bounds wx vy op (execOps wx vy ops [])
    dsimp only [e, execOps] at hb ih ⊢; rw [Nat.add_one_mul]; omega

end TermEvalHelpers

/-! ### Section 3: Concrete `n = 2` GNF-System `witnessSystem` and `IsPolyGNFSystem` -/

private def mkPairTerm (j₀ j₁ : Fin 2) : (withUnaryFuns witnessLang 2).Term (Fin 2) :=
  .func (baseSym (L₀ := witnessLang) (n := 2) (l := 2) ())
    ![.func (recSym j₀) ![.var 0], .func (recSym j₁) ![.var 1] ]

/-- First mutually recursive GNF term `hwMerge (recSym 0 (var 0)) (recSym 1 (var 1))`. -/
def witnessTerm0 : (withUnaryFuns witnessLang 2).Term (Fin 2) := mkPairTerm 0 1

/-- Definitional unfolding of `witnessTerm0`. -/
lemma witnessTerm0_def :
    witnessTerm0 = .func (baseSym (L₀ := witnessLang) (n := 2) (l := 2) ())
      ![.func (recSym 0) ![.var 0], .func (recSym 1) ![.var 1] ] := by rfl

/-- Second mutually recursive GNF term `hwMerge (recSym 1 (var 0)) (recSym 0 (var 1))`. -/
def witnessTerm1 : (withUnaryFuns witnessLang 2).Term (Fin 2) := mkPairTerm 1 0

/-- Definitional unfolding of `witnessTerm1`. -/
lemma witnessTerm1_def :
    witnessTerm1 = .func (baseSym (L₀ := witnessLang) (n := 2) (l := 2) ())
      ![.func (recSym 1) ![.var 0], .func (recSym 0) ![.var 1] ] := by rfl

/-- Concrete `n = 2` mutually recursive GNF-system over `HWList ℕ` with `falseAtom = 0`:
`f₀ 0` recognizes `.atom 1`, `f₀ 1` recognizes `.atom 2`, and `γ 0, γ 1` dispatch binary list
nodes to `witnessTerm0` and `witnessTerm1` respectively. -/
def witnessSystem : GNFSystem (encodeHWBits encodeBinaryNat) 0 witnessLang 2 where
  f₀ i w := if i = 0 then (if w = .atom 1 then .list [.atom 1] else .atom 0)
    else (if w = .atom 2 then .list [.atom 2] else .atom 0)
  T i := if i = 0 then { ⟨2, witnessTerm0⟩ } else { ⟨2, witnessTerm1⟩ }
  γ i w := if w.arity = 2 then some ⟨2, if i = 0 then witnessTerm0 else witnessTerm1⟩ else none
  eTerm kt := encodeBitChunks (witnessTermChunks kt)
  γ_mem i w kt h := by fin_cases i <;> split_ifs at h <;> simp_all

/-- Evaluation of `witnessSystem.f₀ 0`. -/
@[simp] lemma witnessSystem_f₀_zero (w : HWList ℕ) :
    witnessSystem.f₀ 0 w = if w = .atom 1 then .list [.atom 1] else .atom 0 := by rfl

/-- Evaluation of `witnessSystem.f₀ 1`. -/
@[simp] lemma witnessSystem_f₀_one (w : HWList ℕ) :
    witnessSystem.f₀ 1 w = if w = .atom 2 then .list [.atom 2] else .atom 0 := by rfl

/-- Definitional unfolding of `witnessSystem.γ`. -/
lemma witnessSystem_γ_apply (i : Fin 2) (w : HWList ℕ) :
    witnessSystem.γ i w =
      if w.arity = 2 then some ⟨2, if i = 0 then witnessTerm0 else witnessTerm1⟩ else none := by
  rfl

/-- Definitional unfolding of `witnessSystem.T`. -/
lemma witnessSystem_T_apply (i : Fin 2) :
    witnessSystem.T i = if i = 0 then { ⟨2, witnessTerm0⟩ } else { ⟨2, witnessTerm1⟩ } := by rfl

section PolyWitnessProofs

private lemma witness_tail_length_le (w : HWList ℕ) :
    (encodeHWBits encodeBinaryNat w.tail).length ≤ (encodeHWBits encodeBinaryNat w).length := by
  cases w with
  | atom a =>
    rw [HWList.tail_atom, length_encodeHWBits_list]
    exact four_le_length_encodeHWBits encodeBinaryNat (.atom a)
  | list ws => cases ws with
    | nil => simp
    | cons x xs =>
      rw [HWList.tail_list_cons, length_encodeHWBits_list, length_encodeHWBits_list]
      simp only [List.map_cons, List.sum_cons]; omega

private lemma witness_computable_chunks :
    ComputableInPolyTime witnessSystem.eTerm encodeBitChunks witnessTermChunks :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma witness_computable_chunk (idx : ℕ) :
    ComputableInPolyTime witnessSystem.eTerm (id : List Bool → List Bool)
      (fun kt ↦ (witnessTermChunks kt).getD idx []) :=
  (witness_computable_chunks.prodMk (pconst idx)).comp computableInPolyTime_bitChunks_getD

private lemma witness_computable_evalTerm :
    let e := encodeHWBits encodeBinaryNat
    ComputableInPolyTime
      (encodeProdList witnessSystem.eTerm (encodeProdList (encodeHWList e) (encodeHWList e))) e
      (fun p ↦ (toXYTerm p.1.2).realize
        (Sum.elim (fun r ↦ p.2.1.getD r.1 (.atom 0))
          (fun r ↦ p.2.2.getD r.1 (.atom 0)))) := by
  intro e; let idB : List Bool → List Bool := id
  let P := (Σ k, (withUnaryFuns witnessLang 2).Term (Fin k)) × (List (HWList ℕ) × List (HWList ℕ))
  let enc := encodeProdList witnessSystem.eTerm (encodeProdList (encodeHWList e) (encodeHWList e))
  let encStep := encodeProdList (encodeProdList enc unaryUnit) idB
  obtain ⟨rawLenSym, hrawLenSym, hrawLenSymEq⟩ :=
    exists_raw_of_computableInPolyTime computableInPolyTime_bitChunks_length
  let rawLen : List Bool → ℕ := fun L ↦ (rawLenSym L).length
  have hrawLen : ComputableInPolyTime idB unaryUnit rawLen :=
    hrawLenSym.comp (computableInPolyTime_length id)
  have hrawLenEq : ∀ xss, rawLen (encodeBitChunks xss) = xss.length := fun xss ↦ by
    dsimp only [rawLen]; rw [hrawLenSymEq xss]; simp
  obtain ⟨rawGetDSym, hrawGetDSym, hrawGetDSymEq⟩ :=
    exists_raw_of_computableInPolyTime computableInPolyTime_bitChunks_getD
  let rawGetD : List Bool × ℕ → List Bool := fun p ↦ rawGetDSym (encodeProdList idB unaryUnit p)
  have hrawGetD : ComputableInPolyTime (encodeProdList idB unaryUnit) idB rawGetD :=
    hrawGetDSym.reencode fun _ ↦ rfl
  have hrawGetDEq : ∀ xss i, rawGetD (encodeBitChunks xss, i) = xss.getD i [] := fun xss i ↦ by
    simpa [rawGetD, encodeProdList_def, idB] using hrawGetDSymEq (xss, i)
  have hpack : ComputableInPolyTime idB idB (fun bs : List Bool ↦ encodeBitChunks [bs]) :=
    (((computableInPolyTime_id idB).prodMk (pconst (eb := encodeBitChunks) [])).comp
      computableInPolyTime_bitChunks_cons).comp (computableInPolyTime_encode_id encodeBitChunks)
  have hopsChunks : ComputableInPolyTime witnessSystem.eTerm encodeBitChunks
      (fun kt ↦ (postorderOps (toXYTerm kt.2)).map encodeOp) :=
    computableInPolyTime_reencode_id ((witness_computable_chunk 2).of_eq fun _ ↦ rfl)
  have hbound : ComputableInPolyTime enc unaryUnit
      (fun p : P ↦ (postorderOps (toXYTerm p.1.2)).length) :=
    (pfst.comp (hopsChunks.comp computableInPolyTime_bitChunks_length)).of_eq fun p ↦ by simp
  let getOpBits (q : (P × ℕ) × List Bool) : List Bool :=
    ((postorderOps (toXYTerm q.1.1.1.2)).map encodeOp).getD q.1.2 []
  have hopRaw : ComputableInPolyTime encStep idB getOpBits :=
    ((((pfst.comp pfst).comp pfst).comp hopsChunks).prodMk (pfst.comp psnd)).comp
      computableInPolyTime_bitChunks_getD
  have hopField (k : ℕ) : ComputableInPolyTime encStep unaryUnit
      (fun q : (P × ℕ) × List Bool ↦ (rawGetD (getOpBits q, k)).length) :=
    ((hopRaw.prodMk (pconst k)).comp hrawGetD).comp (computableInPolyTime_length id)
  have hvar (sel : List (HWList ℕ) × List (HWList ℕ) → List (HWList ℕ))
      (hsel : ComputableInPolyTime (encodeProdList (encodeHWList e) (encodeHWList e))
        (encodeHWList e) sel) :
      ComputableInPolyTime encStep idB (fun q : (P × ℕ) × List Bool ↦
          e ((sel q.1.1.2).getD (rawGetD (getOpBits q, 2)).length (.atom 0))) :=
    ((((pfst.comp pfst).comp psnd).comp hsel).prodMk (hopField 2)).comp
      (computableInPolyTime_encodeHWList_getD e 0) |>.comp (computableInPolyTime_encode_id e)
  have hlenStk : ComputableInPolyTime encStep unaryUnit
      (fun q : (P × ℕ) × List Bool ↦ rawLen q.2) := psnd.comp hrawLen
  have htop (k : ℕ) : ComputableInPolyTime encStep idB (fun q : (P × ℕ) × List Bool ↦
        if decide (k < rawLen q.2) then rawGetD (q.2, k) else e (.atom 0)) :=
    ComputableInPolyTime.ite (((pconst k).prodMk hlenStk).comp computableInPolyTime_lt_unary)
      ((psnd.prodMk (pconst k)).comp hrawGetD) (pconst (e (.atom 0)))
  have hmerged : ComputableInPolyTime encStep idB (fun q : (P × ℕ) × List Bool ↦
        rawHwMergeBits (if decide (1 < rawLen q.2) then rawGetD (q.2, 1) else e (.atom 0))
          (if decide (0 < rawLen q.2) then rawGetD (q.2, 0) else e (.atom 0))) :=
    ((htop 1).prodMk (htop 0)).comp computableInPolyTime_rawHwMergeBits
  have hdrop2 : ComputableInPolyTime encStep idB (fun q : (P × ℕ) × List Bool ↦
        encodeBitChunks ((List.range (rawLen q.2 - 2)).map fun i ↦ rawGetD (q.2, i + 2))) :=
    (((hlenStk.prodMk (pconst 2)).comp computableInPolyTime_sub_unary).build_bitChunks
      (((pfst.comp psnd).prodMk
        ((psnd.prodMk (pconst 2)).comp computableInPolyTime_add_unary)).comp hrawGetD)).comp
      (computableInPolyTime_encode_id encodeBitChunks)
  let pushOn {v r} (hv : ComputableInPolyTime encStep idB v)
      (hr : ComputableInPolyTime encStep idB r) :=
    ((hv.comp hpack).prodMk hr).comp computableInPolyTime_list_append
  let step : (P × ℕ) × List Bool → List Bool := fun q ↦
    let opc := (rawGetD (getOpBits q, 0)).length; let idx := (rawGetD (getOpBits q, 2)).length
    if decide (opc = 0) then encodeBitChunks [e (.atom 1)] ++ q.2
    else if decide (opc = 1) then encodeBitChunks [e (q.1.1.2.1.getD idx (.atom 0))] ++ q.2
    else if decide (opc = 2) then encodeBitChunks [e (q.1.1.2.2.getD idx (.atom 0))] ++ q.2
    else encodeBitChunks [rawHwMergeBits
        (if decide (1 < rawLen q.2) then rawGetD (q.2, 1) else e (.atom 0))
        (if decide (0 < rawLen q.2) then rawGetD (q.2, 0) else e (.atom 0))] ++
      encodeBitChunks ((List.range (rawLen q.2 - 2)).map fun i ↦ rawGetD (q.2, i + 2))
  let eqOp (c : ℕ) := ((hopField 0).prodMk (pconst c)).comp computableInPolyTime_eq_unary
  have hstep : ComputableInPolyTime encStep idB step :=
    ComputableInPolyTime.ite (eqOp 0) (pushOn (pconst (e (.atom 1))) psnd)
      (ComputableInPolyTime.ite (eqOp 1) (pushOn (hvar _ pfst) psnd)
        (ComputableInPolyTime.ite (eqOp 2) (pushOn (hvar _ psnd) psnd) (pushOn hmerged hdrop2)))
  have hstep_enc : ∀ (p : P) (j : ℕ) (stk : List (HWList ℕ)),
      j < (postorderOps (toXYTerm p.1.2)).length →
      step ((p, j), encodeBitChunks (stk.map e)) = encodeBitChunks
        ((execOp p.2.1 p.2.2 ((postorderOps (toXYTerm p.1.2)).getD j (0, false, 0))
          stk).map e) := by
    intro p j stk hj; let op := (postorderOps (toXYTerm p.1.2)).getD j (0, false, 0)
    have hop_eq : ((postorderOps (toXYTerm p.1.2)).map encodeOp).getD j [] = encodeOp op := by
      dsimp only [op]; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
    have hopc : (rawGetD (encodeOp op, 0)).length = op.1 := by rw [encodeOp, hrawGetDEq]; simp
    have hidxv : (rawGetD (encodeOp op, 2)).length = op.2.2 := by rw [encodeOp, hrawGetDEq]; simp
    have htop_eq (k : ℕ) : (if decide (k < rawLen (encodeBitChunks (stk.map e))) then
          rawGetD (encodeBitChunks (stk.map e), k) else e (.atom 0)) =
        e (stk.getD k (.atom 0)) := by
      rw [hrawLenEq, hrawGetDEq, List.length_map]; split_ifs with hk
      · simp [List.getD_eq_getElem?_getD, decide_eq_true_eq.mp hk]
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp (by simpa using hk))]
    have hdrop : (List.range (rawLen (encodeBitChunks (stk.map e)) - 2)).map
        (fun i ↦ rawGetD (encodeBitChunks (stk.map e), i + 2)) = (stk.drop 2).map e := by
      rw [hrawLenEq, List.length_map]; refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [List.length_map, List.length_range] at hi
      rw [List.getElem_map, List.getElem_range, hrawGetDEq]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i + 2 < stk.length by omega),
        Nat.add_comm]
    dsimp only [step, getOpBits]; rw [hop_eq, hopc, hidxv]; dsimp only [execOp]
    rcases hc : op.1 with _ | _ | _ | n
    · simp only [decide_true, ↓reduceIte, List.map_cons, ← encodeBitChunks_append]; rfl
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, decide_true, List.map_cons, ← encodeBitChunks_append]; rfl
    · simp only [show ¬(0 + 1 + 1 = 0) by omega, show ¬(0 + 1 + 1 = 1) by omega, decide_false,
        Bool.false_eq_true, ↓reduceIte, decide_true, List.map_cons, ← encodeBitChunks_append]; rfl
    · simp only [show ¬(n + 1 + 1 + 1 = 0) by omega, show ¬(n + 1 + 1 + 1 = 1) by omega,
        show ¬(n + 1 + 1 + 1 = 2) by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
        htop_eq 1, htop_eq 0, hdrop]
      rw [rawHwMergeBits_encodeHWBits, ← encodeBitChunks_append]; rfl
  have hinv : ∀ (p : P) (j : ℕ), j ≤ (postorderOps (toXYTerm p.1.2)).length →
      iterUnary step (fun _ ↦ []) p j = encodeBitChunks
        ((execOps p.2.1 p.2.2 ((postorderOps (toXYTerm p.1.2)).take j) []).map e) := by
    intro p j hj; induction j with
    | zero => simp [execOps]
    | succ j ih =>
      have hlt : j < (postorderOps (toXYTerm p.1.2)).length := by omega
      rw [iterUnary_succ, ih (by omega), hstep_enc p j _ hlt, List.take_add_one,
        List.getElem?_eq_getElem hlt, Option.toList_some]
      simp only [execOps, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  let S : Polynomial ℕ := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 18 * Polynomial.X
  have hiter := hbound.iterate_unary (pconst []) hstep S fun p j hj ↦ by
    rw [hinv p j hj, length_encodeBitChunks, List.length_map, List.map_map]
    have h1 := length_le_length_encodeBitChunks ((postorderOps (toXYTerm p.1.2)).map encodeOp)
    have h2 := sum_length_le_length_encodeBitChunks (witnessTermChunks p.1)
    have h3 : (witnessSystem.eTerm p.1).length ≤ (enc p).length := by
      simp [enc, length_encodeProdList]
    simp only [witnessTermChunks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, List.length_map] at h1 h2
    change _ + (_ + (encodeBitChunks _).length) ≤ (witnessSystem.eTerm p.1).length at h2
    have htake : ((postorderOps (toXYTerm p.1.2)).take j).length ≤ (enc p).length :=
      (List.length_take_le _ _).trans (by omega)
    have hwx_vy : (encodeHWList e p.2.1).length + (encodeHWList e p.2.2).length ≤
        (enc p).length := by simp [enc, length_encodeProdList]
    have hb := execOps_bounds p.2.1 p.2.2 ((postorderOps (toXYTerm p.1.2)).take j)
    have hmul : ((postorderOps (toXYTerm p.1.2)).take j).length *
          ((encodeHWList e p.2.1).length + (encodeHWList e p.2.2).length + 8) ≤
        (enc p).length * ((enc p).length + 8) := Nat.mul_le_mul htake (by omega)
    simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]; dsimp only [Function.comp_def, e] at hb ⊢; nlinarith
  have hfinal : ComputableInPolyTime enc idB (fun p : P ↦
        let st := iterUnary step (fun _ ↦ []) p (postorderOps (toXYTerm p.1.2)).length
        if decide (0 < rawLen st) then rawGetD (st, 0) else e (.atom 0)) :=
    ComputableInPolyTime.ite
      (((pconst 0).prodMk (hiter.comp hrawLen)).comp computableInPolyTime_lt_unary)
      ((hiter.prodMk (pconst 0)).comp hrawGetD) (pconst (e (.atom 0)))
  refine computableInPolyTime_reencode_id (hfinal.of_eq fun ⟨kt, wx, vy⟩ ↦ ?_)
  dsimp only
  rw [hinv ⟨kt, wx, vy⟩ _ le_rfl, List.take_length, execOps_postorderOps, hrawLenEq, hrawGetDEq]
  simp [e]

private lemma mkPairTerm_gnf (j₀ j₁ : Fin 2) : IsGNFTerm (mkPairTerm j₀ j₁) := by
  rw [isGNFTerm_def]
  refine ⟨?_, ?_, ?_⟩
  · simp only [mkPairTerm, hasShallowRecCalls_base]; intro r; fin_cases r <;> simp
  · intro r jₐ j_b h₁ h₂
    fin_cases r <;> simp [mkPairTerm, Fin.ext_iff] at h₁ h₂ <;>
      exact Fin.ext (h₁.trans h₂.symm)
  · intro r j _; simp [mkPairTerm]

private lemma mkPairTerm_size_bound (j₀ j₁ : Fin 2) (v : Fin 2 ⊕ Fin 2 → HWList ℕ) :
    (encodeHWBits encodeBinaryNat ((toXYTerm (mkPairTerm j₀ j₁)).realize v)).length ≤
      (∑ r ∈ xVarIndices (mkPairTerm j₀ j₁), (encodeHWBits encodeBinaryNat (v (.inl r))).length) +
      (∑ r ∈ yVarIndices (mkPairTerm j₀ j₁),
        (encodeHWBits encodeBinaryNat (v (.inr r))).length) := by
  have hy : yVarIndices (mkPairTerm j₀ j₁) = Finset.univ := by
    ext r; fin_cases r <;> simp [mkPairTerm, Term.varFinset]
  have hreal : (toXYTerm (mkPairTerm j₀ j₁)).realize v = hwMerge (v (.inr 0)) (v (.inr 1)) := by
    simp [mkPairTerm, Term.realize_func]
  rw [hreal, hy, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.lt_succ_self]
  exact (length_encodeHWBits_hwMerge_le (v (.inr 0)) (v (.inr 1))).trans (Nat.le_add_left _ _)

private lemma witnessSystem_T_mem {i : Fin 2}
    {kt : Σ k, (withUnaryFuns witnessLang 2).Term (Fin k)} (hkt : kt ∈ witnessSystem.T i) :
    (i = 0 ∧ kt = ⟨2, witnessTerm0⟩) ∨ (i = 1 ∧ kt = ⟨2, witnessTerm1⟩) := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, witnessSystem_T_apply, ↓reduceIte,
      Set.mem_singleton_iff] at hkt; exact Or.inl ⟨rfl, hkt⟩
  · simp only [Fin.mk_one, Fin.isValue, witnessSystem_T_apply, Fin.one_eq_zero_iff, zero_add,
      OfNat.ofNat_ne_one, ↓reduceIte, Set.mem_singleton_iff] at hkt; exact Or.inr ⟨rfl, hkt⟩

end PolyWitnessProofs

/-- `witnessSystem` satisfies every condition of `IsPolyGNFSystem` under standard Lean axioms. -/
instance instIsPolyGNFSystemWitnessSystem : IsPolyGNFSystem witnessSystem where
  toIsPolyHWListEncoding :=
    isPolyHWListEncoding_encodeHWBits encodeBinaryNat encodeBinaryNat_injective 0
  one_add_sum_children_length_le ws := by rw [length_encodeHWBits_list]; omega
  tail_length_le := witness_tail_length_le
  computable_f₀ i := by
    let e := encodeHWBits encodeBinaryNat
    have heq (n : ℕ) :
        ComputableInPolyTime e encodeBool (fun w : HWList ℕ ↦ decide (w = .atom n)) :=
      ((computableInPolyTime_id e).prodMk (pconst (eb := e) (.atom n))).comp
        (computableInPolyTime_eq_of_injective (encodeHWBits_injective encodeBinaryNat_injective))
    fin_cases i
    · exact (ComputableInPolyTime.ite (heq 1) (pconst (.list [.atom 1]))
        (pconst (.atom 0))).of_eq fun w ↦ by simp [witnessSystem_f₀_zero]
    · exact (ComputableInPolyTime.ite (heq 2) (pconst (.list [.atom 2]))
        (pconst (.atom 0))).of_eq fun w ↦ by simp [witnessSystem_f₀_one]
  computable_γ i := by
    let e := encodeHWBits encodeBinaryNat
    let _ : IsPolyHWListEncoding e 0 :=
      isPolyHWListEncoding_encodeHWBits encodeBinaryNat encodeBinaryNat_injective 0
    have har2 : ComputableInPolyTime e encodeBool (fun w : HWList ℕ ↦ decide (w.arity = 2)) :=
      ((computableInPolyTime_arity e 0 witness_tail_length_le).prodMk (pconst 2)).comp
        computableInPolyTime_eq_unary
    fin_cases i
    · exact (ComputableInPolyTime.ite har2 (pconst (some ⟨2, witnessTerm0⟩))
        (pconst none)).of_eq fun w ↦ by simp [witnessSystem_γ_apply]
    · exact (ComputableInPolyTime.ite har2 (pconst (some ⟨2, witnessTerm1⟩))
        (pconst none)).of_eq fun w ↦ by simp [witnessSystem_γ_apply]
  gnf_terms i kt hkt := by
    rcases witnessSystem_T_mem hkt with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact mkPairTerm_gnf 0 1
    · exact mkPairTerm_gnf 1 0
  computable_termArity :=
    ((witness_computable_chunk 0).comp
      (computableInPolyTime_length (id : List Bool → List Bool))).of_eq fun kt ↦ by
        simp [witnessTermChunks]
  computable_recCalls :=
    computableInPolyTime_reencode_id ((witness_computable_chunk 1).of_eq fun _ ↦ rfl)
  computable_evalTerm := witness_computable_evalTerm
  size_bound_of_nonempty_y i kt hkt _ v := by
    rcases witnessSystem_T_mem hkt with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact mkPairTerm_size_bound 0 1 v
    · exact mkPairTerm_size_bound 1 0 v

/-! ### Section 4: Depth-`≥ 2` Fixed-Point Evaluation and Strictness Witness -/

/-- Depth-2 binary tree input `.list [ .list [.atom 1, .atom 2], .list [.atom 2, .atom 1] ]`
accepted by `fStar witnessSystem 0`. -/
def witnessDepth2Input : HWList ℕ := .list [ .list [.atom 1, .atom 2], .list [.atom 2, .atom 1] ]

/-- Definitional unfolding of `witnessDepth2Input`. -/
lemma witnessDepth2Input_def :
    witnessDepth2Input = .list [ .list [.atom 1, .atom 2], .list [.atom 2, .atom 1] ] := by rfl

/-- Symmetric depth-2 tree input `.list [ .list [.atom 2, .atom 1], .list [.atom 1, .atom 2] ]`
accepted by `fStar witnessSystem 1`. -/
def witnessDepth2Input1 : HWList ℕ := .list [ .list [.atom 2, .atom 1], .list [.atom 1, .atom 2] ]

/-- Definitional unfolding of `witnessDepth2Input1`. -/
lemma witnessDepth2Input1_def :
    witnessDepth2Input1 = .list [ .list [.atom 2, .atom 1], .list [.atom 1, .atom 2] ] := by rfl

/-- Depth-2 input whose left child evaluates non-falsely under `fStar witnessSystem 0` while its
right child evaluates to `.atom 0` under `fStar witnessSystem 1`, triggering strictness. -/
def witnessStrictFailInput : HWList ℕ :=
  .list [ .list [.atom 1, .atom 2], .list [.atom 2, .atom 2] ]

/-- Definitional unfolding of `witnessStrictFailInput`. -/
lemma witnessStrictFailInput_def :
    witnessStrictFailInput = .list [ .list [.atom 1, .atom 2], .list [.atom 2, .atom 2] ] := by rfl

private lemma fStar_witness_pair (i : Fin 2) (a b : HWList ℕ) :
    let j₀ : Fin 2 := if i = 0 then 0 else 1; let j₁ : Fin 2 := if i = 0 then 1 else 0
    fStar witnessSystem i (.list [a, b]) =
      if fStar witnessSystem j₀ a = .atom 0 ∨ fStar witnessSystem j₁ b = .atom 0 then .atom 0
      else hwMerge (fStar witnessSystem j₀ a) (fStar witnessSystem j₁ b) := by
  intro j₀ j₁; let t : (withUnaryFuns witnessLang 2).Term (Fin 2) := mkPairTerm j₀ j₁
  have hf : witnessSystem.f₀ i (.list [a, b]) = .atom 0 := by fin_cases i <;> simp
  have hγ : witnessSystem.γ i (.list [a, b]) = some ⟨2, t⟩ := by
    fin_cases i <;> simp [witnessSystem_γ_apply, t, j₀, j₁, witnessTerm0, witnessTerm1]
  rw [fStar_of_γ_some witnessSystem hf hγ (by simp), strictEvalTerm_def, HWList.children_list]
  have hgnf : IsGNFTerm t := mkPairTerm_gnf j₀ j₁
  have hrc0 : recCallTarget t 0 = some j₀ := (recCallTarget_eq_some_iff hgnf).mpr
    (by rw [show t = mkPairTerm j₀ j₁ from rfl, mkPairTerm, recPairs_base]
        exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, by simp⟩)
  have hrc1 : recCallTarget t 1 = some j₁ := (recCallTarget_eq_some_iff hgnf).mpr
    (by rw [show t = mkPairTerm j₀ j₁ from rfl, mkPairTerm, recPairs_base]
        exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ 1, by simp⟩)
  have hex : (∃ r : Fin 2, ∃ j : Fin 2, recCallTarget t r = some j ∧
        fStar witnessSystem j (([a, b] : List (HWList ℕ)).getD r.1 (.atom 0)) = .atom 0) ↔
      (fStar witnessSystem j₀ a = .atom 0 ∨ fStar witnessSystem j₁ b = .atom 0) := by
    refine ⟨fun ⟨r, j, hrc, hj⟩ ↦ ?_, fun h ↦ h.elim (⟨0, j₀, hrc0, ·⟩) (⟨1, j₁, hrc1, ·⟩)⟩
    fin_cases r
    · change recCallTarget t 0 = some j at hrc; rw [hrc0] at hrc
      obtain rfl := Option.some.inj hrc; exact Or.inl hj
    · change recCallTarget t 1 = some j at hrc; rw [hrc1] at hrc
      obtain rfl := Option.some.inj hrc; exact Or.inr hj
  have hto : toXYTerm t = .func () ![.var (.inr 0), .var (.inr 1)] := by
    simp only [t, mkPairTerm, toXYTerm_base]; congr 1; funext r; fin_cases r <;> simp
  by_cases h2 : fStar witnessSystem j₀ a = .atom 0 ∨ fStar witnessSystem j₁ b = .atom 0
  · simp only [hex.mpr h2, ↓reduceIte, h2]
  · simp only [mt hex.mp h2, ↓reduceIte, h2]; rw [hto]; simp [hrc0, hrc1]

/-- Concrete depth-`≥ 2` mutual-recursion evaluation and strictness-propagation theorem for
`fStar witnessSystem`: verifies both base cases, genuine depth-2 mutually recursive evaluation for
both components `0` and `1`, and strict propagation of `.atom 0`. -/
theorem witnessSystem_fStar_depth2 :
    fStar witnessSystem 0 (.atom 1) = .list [.atom 1] ∧
    fStar witnessSystem 1 (.atom 2) = .list [.atom 2] ∧
    fStar witnessSystem 0 witnessDepth2Input = .list [.atom 1, .atom 2, .atom 2, .atom 1] ∧
    fStar witnessSystem 1 witnessDepth2Input1 = .list [.atom 2, .atom 1, .atom 1, .atom 2] ∧
    fStar witnessSystem 1 witnessDepth2Input = .atom 0 ∧
    fStar witnessSystem 0 witnessStrictFailInput = .atom 0 := by
  have h01 : fStar witnessSystem 0 (.atom 1) = .list [.atom 1] := by
    rw [fStar_of_f₀_ne witnessSystem (by simp)]; simp
  have h12 : fStar witnessSystem 1 (.atom 2) = .list [.atom 2] := by
    rw [fStar_of_f₀_ne witnessSystem (by simp)]; simp
  have h02 : fStar witnessSystem 0 (.atom 2) = .atom 0 :=
    fStar_of_γ_none witnessSystem (by simp) (by simp [witnessSystem_γ_apply])
  have h11 : fStar witnessSystem 1 (.atom 1) = .atom 0 :=
    fStar_of_γ_none witnessSystem (by simp) (by simp [witnessSystem_γ_apply])
  have hp0 (a b : HWList ℕ) : fStar witnessSystem 0 (.list [a, b]) =
      if fStar witnessSystem 0 a = .atom 0 ∨ fStar witnessSystem 1 b = .atom 0 then .atom 0
      else hwMerge (fStar witnessSystem 0 a) (fStar witnessSystem 1 b) := by
    simpa using fStar_witness_pair 0 a b
  have hp1 (a b : HWList ℕ) : fStar witnessSystem 1 (.list [a, b]) =
      if fStar witnessSystem 1 a = .atom 0 ∨ fStar witnessSystem 0 b = .atom 0 then .atom 0
      else hwMerge (fStar witnessSystem 1 a) (fStar witnessSystem 0 b) := by
    simpa [one_ne_zero] using fStar_witness_pair 1 a b
  have hu12 : fStar witnessSystem 0 (.list [.atom 1, .atom 2]) = .list [.atom 1, .atom 2] := by
    rw [hp0, h01, h12]; simp
  have hu21 : fStar witnessSystem 1 (.list [.atom 2, .atom 1]) = .list [.atom 2, .atom 1] := by
    rw [hp1, h12, h01]; simp
  refine ⟨h01, h12, ?_, ?_, ?_, ?_⟩
  · rw [witnessDepth2Input_def, hp0, hu12, hu21]; simp
  · rw [witnessDepth2Input1_def, hp1, hu21, hu12]; simp
  · rw [witnessDepth2Input_def, hp1, show fStar witnessSystem 1 (.list [.atom 1, .atom 2]) =
      .atom 0 by rw [hp1, h11]; simp]; simp
  · rw [witnessStrictFailInput_def, hp0, show fStar witnessSystem 1 (.list [.atom 2, .atom 2]) =
      .atom 0 by rw [hp1, h02]; simp]; simp

/-- Joint witness instantiation of `polyGNF_leastFixedPoint_computableInPolyTime` on
`witnessSystem`: `fStar witnessSystem` is a polynomial-time computable least fixed point of
`gammaStep witnessSystem`. -/
theorem witnessSystem_leastFixedPoint_computableInPolyTime :
    gammaStep witnessSystem (fStar witnessSystem) = fStar witnessSystem ∧
    (∀ h : Fin 2 → HWList ℕ → HWList ℕ, gammaStep witnessSystem h = h →
      tupleExtends 0 (fStar witnessSystem) h) ∧
    (∀ i : Fin 2,
      ComputableInPolyTime (encodeHWBits encodeBinaryNat) (encodeHWBits encodeBinaryNat)
        (fStar witnessSystem i)) :=
  polyGNF_leastFixedPoint_computableInPolyTime witnessSystem

end Papers.arxiv_2407_02515
