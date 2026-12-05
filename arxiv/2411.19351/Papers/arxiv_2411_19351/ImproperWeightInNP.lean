module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksey Bolotnikov, Anwar Irmatov, "On the
   matching arrangement of a graph, improper weight function problem and its application",
   arXiv:2411.19351, https://arxiv.org/abs/2411.19351. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19351.Defs

import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.GraphMetric
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NP Membership of the Improper Weight Function Problem (`§3`)

Proves `improperWeightLanguage_inNP : InNP encodeImproperWeight improperWeightLanguage` by
constructing a deterministic polynomial-time `ArrayMachine` verifier taking a `1 + n * n` Boolean
witness encoding a cycle flag and one-hot vertex matrix of a nonempty simple path or even simple
cycle of length `≤ n` (`bolotnikov_irmatov.tex`, `§3`, Theorem 1 part 1, lines 616--640).

## Main declarations

- `improperWeightLanguage_inNP`

## Source correspondence

`bolotnikov_irmatov.tex` (`arXiv:2411.19351`, `§3`, Theorem 1,
lines 616--640).
-/

public section

namespace Papers.arxiv_2411_19351

open Computability SimpleGraph

/-! ### 1. Local Polynomial-Time Combinator Helpers -/

section PolyHelpers

private abbrev ImproperWeightTuple : Type := SimpleGraph.FinGraph × (ℕ × (ℕ × List ℕ))

private def toIWTuple (I : ImproperWeightInstance) : ImproperWeightTuple :=
  (I.1.finGraph, (I.1.prime, (I.1.dim, I.1.weightsList)))

private noncomputable def encIWTuple :
    ImproperWeightTuple → List (Bool ⊕ (Bool ⊕ (Unit ⊕ Bool))) :=
  encodeProdList SimpleGraph.encodeFinGraph
    (encodeProdList encodeBinaryNat (encodeProdList unaryUnit encodeBinaryNatList))

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end PolyHelpers

/-! ### 2. Walk Prefix Constructor and Alternating-Sum Helpers -/

section WalkAndAltHelpers

private def walkPrefix {V : Type*} (G : SimpleGraph V) (m : ℕ) (v : Fin m → V)
    (hadj : ∀ i (hi : i + 1 < m), G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)) :
    ∀ (r : ℕ) (hr : r < m), G.Walk (v ⟨0, by omega⟩) (v ⟨r, hr⟩)
  | 0, _ => .nil
  | r + 1, hr => (walkPrefix G m v hadj r (by omega)).concat (hadj r hr)

private lemma length_walkPrefix {V : Type*} (G : SimpleGraph V) (m : ℕ) (v : Fin m → V)
    (hadj : ∀ i (hi : i + 1 < m), G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)) :
    ∀ (r : ℕ) (hr : r < m), (walkPrefix G m v hadj r hr).length = r
  | 0, _ => rfl
  | r + 1, hr => by simp [walkPrefix, length_walkPrefix G m v hadj r (by omega)]

private lemma support_walkPrefix {V : Type*} (G : SimpleGraph V) (m : ℕ) (v : Fin m → V)
    (hadj : ∀ i (hi : i + 1 < m), G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)) :
    ∀ (r : ℕ) (hr : r < m), (walkPrefix G m v hadj r hr).support =
      (List.range (r + 1)).map fun t ↦ if h : t < m then v ⟨t, h⟩ else v ⟨0, by omega⟩
  | 0, hr => by simp [walkPrefix, List.range_succ, hr]
  | r + 1, hr => by
    rw [walkPrefix, Walk.support_concat, support_walkPrefix G m v hadj r (by omega)]
    conv_rhs => rw [List.range_succ]
    simp [hr]

private lemma edges_walkPrefix {V : Type*} (G : SimpleGraph V) (m : ℕ) (v : Fin m → V)
    (hadj : ∀ i (hi : i + 1 < m), G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)) :
    ∀ (r : ℕ) (hr : r < m), (walkPrefix G m v hadj r hr).edges =
      (List.range r).map fun t ↦
        if h : t + 1 < m then s(v ⟨t, by omega⟩, v ⟨t + 1, h⟩)
        else s(v ⟨0, by omega⟩, v ⟨0, by omega⟩)
  | 0, _ => rfl
  | r + 1, hr => by
    rw [walkPrefix, Walk.edges_concat, edges_walkPrefix G m v hadj r (by omega)]
    conv_rhs => rw [List.range_succ]
    simp [hr]

private lemma walk_edges_getElem {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (t : ℕ) (ht : t < w.length),
      w.edges[t]'(by simpa [Walk.length_edges] using ht) = s(w.getVert t, w.getVert (t + 1))
  | _, _, .nil, _, ht => by cases ht
  | _, _, .cons _ _, 0, _ => by simp
  | _, _, .cons _ q, t + 1, ht => by
    simpa [Walk.edges_cons, Walk.getVert_cons_succ] using
      walk_edges_getElem q t (Nat.lt_of_succ_lt_succ ht)

private lemma nodup_length_le_fin {n : ℕ} (L : List (Fin n)) (h : L.Nodup) : L.length ≤ n := by
  have h1 : L.toFinset.card = L.length := List.toFinset_card_of_nodup h
  have h2 : L.toFinset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
  simp only [Fintype.card_fin] at h2
  omega

private lemma altEdgeSum_apply_coord {V A : Type*} [AddCommGroup A] {G : SimpleGraph V}
    {k : ℕ} (W : G.edgeSet → (Fin k → A)) (es : List G.edgeSet) (c : Fin k) :
    altEdgeSum W es c = altEdgeSum (fun e ↦ W e c) es := by
  induction es with
  | nil => simp
  | cons e es ih => simp only [altEdgeSum_cons, Pi.sub_apply, ih]

private def altEvenSum {V : Type*} {G : SimpleGraph V} {p : ℕ}
    (W : G.edgeSet → ZMod p) (es : List G.edgeSet) : ℕ :=
  ((List.range es.length).map fun t ↦
    es[t]?.elim 0 fun e ↦ if t % 2 = 0 then (W e).val else 0).sum

private def altOddSum {V : Type*} {G : SimpleGraph V} {p : ℕ}
    (W : G.edgeSet → ZMod p) (es : List G.edgeSet) : ℕ :=
  ((List.range es.length).map fun t ↦
    es[t]?.elim 0 fun e ↦ if t % 2 = 1 then (W e).val else 0).sum

private lemma range_succ_eq_cons (n : ℕ) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc List.range (n + 2) = List.range (n + 1) ++ [n + 1] := List.range_succ
      _ = 0 :: (List.range n).map (· + 1) ++ [n + 1] := by rw [ih]
      _ = 0 :: (List.range n ++ [n]).map (· + 1) := by simp
      _ = 0 :: (List.range (n + 1)).map (· + 1) := by rw [← List.range_succ]

private lemma altEvenSum_cons {V : Type*} {G : SimpleGraph V} {p : ℕ}
    (W : G.edgeSet → ZMod p) (e : G.edgeSet) (es : List G.edgeSet) :
    altEvenSum W (e :: es) = (W e).val + altOddSum W es := by
  simp only [altEvenSum, altOddSum, List.length_cons, range_succ_eq_cons, List.map_cons,
    List.getElem?_cons_zero, Option.elim_some, Nat.zero_mod, ↓reduceIte, List.sum_cons,
    List.map_map]
  congr 2
  refine List.map_congr_left fun t _ ↦ ?_
  simp only [Function.comp_def, List.getElem?_cons_succ]
  cases es[t]? with
  | none => rfl
  | some e' =>
    by_cases hp : (t + 1) % 2 = 0
    · have ho : t % 2 = 1 := by omega
      simp [hp, ho]
    · have hn1 : t % 2 ≠ 1 := by omega
      simp [hp, hn1]

private lemma altOddSum_cons {V : Type*} {G : SimpleGraph V} {p : ℕ}
    (W : G.edgeSet → ZMod p) (e : G.edgeSet) (es : List G.edgeSet) :
    altOddSum W (e :: es) = altEvenSum W es := by
  simp only [altEvenSum, altOddSum, List.length_cons, range_succ_eq_cons, List.map_cons,
    List.getElem?_cons_zero, Option.elim_some, Nat.zero_mod, List.sum_cons, List.map_map]
  simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, zero_add]
  refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
  simp only [Function.comp_def, List.getElem?_cons_succ]
  cases es[t]? with
  | none => rfl
  | some e' =>
    by_cases hp : (t + 1) % 2 = 1
    · have he : t % 2 = 0 := by omega
      simp [hp, he]
    · have hn0 : t % 2 ≠ 0 := by omega
      simp [hp, hn0]

private lemma altEdgeSum_zmod_eq_sub {V : Type*} {G : SimpleGraph V} {p : ℕ} [NeZero p]
    (W : G.edgeSet → ZMod p) (es : List G.edgeSet) :
    altEdgeSum W es = (altEvenSum W es : ZMod p) - (altOddSum W es : ZMod p) := by
  induction es with
  | nil => simp [altEvenSum, altOddSum]
  | cons e es ih =>
    rw [altEdgeSum_cons, altEvenSum_cons, altOddSum_cons, ih, Nat.cast_add, ZMod.natCast_zmod_val]
    ring

private lemma altEvenSum_le {V : Type*} {G : SimpleGraph V} {p : ℕ} [NeZero p]
    (W : G.edgeSet → ZMod p) (es : List G.edgeSet) :
    altEvenSum W es ≤ es.length * (p - 1) := by
  induction es with
  | nil => simp [altEvenSum]
  | cons e es ih =>
    rw [altEvenSum_cons, List.length_cons, Nat.add_one_mul]
    have hval : (W e).val ≤ p - 1 := by have := ZMod.val_lt (W e); omega
    have hodd : altOddSum W es ≤ es.length * (p - 1) := by
      clear ih hval
      simp only [altOddSum]
      have hsub : ∀ l : List ℕ, (l.map fun t ↦
          es[t]?.elim 0 fun e ↦ if t % 2 = 1 then (W e).val else 0).sum ≤
          l.length * (p - 1) := fun l ↦ by
        induction l with
        | nil => simp
        | cons t ts iht =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
          have h1 : (es[t]?.elim 0 fun e ↦ if t % 2 = 1 then (W e).val else 0) ≤ p - 1 := by
            cases es[t]? with
            | none => simp
            | some e' =>
              by_cases h1 : t % 2 = 1
              · have := ZMod.val_lt (W e'); simp [h1]; omega
              · simp [h1]
          omega
      simpa using hsub (List.range es.length)
    omega

private lemma altOddSum_le {V : Type*} {G : SimpleGraph V} {p : ℕ} [NeZero p]
    (W : G.edgeSet → ZMod p) (es : List G.edgeSet) :
    altOddSum W es ≤ es.length * (p - 1) := by
  cases es with
  | nil => simp [altOddSum]
  | cons e es =>
    rw [altOddSum_cons, List.length_cons, Nat.add_one_mul]
    exact (altEvenSum_le W es).trans (Nat.le_add_right _ _)

end WalkAndAltHelpers

/-! ### 3. NP Membership (`§3`, Theorem 1 Part 1) -/

section InNPSection

private def iwBit (x : ImproperWeightTuple × List Bool) (t j : ℕ) : Bool :=
  x.2.getD (1 + t * x.1.1.1 + j) false

private def iwRowSum (x : ImproperWeightTuple × List Bool) (t : ℕ) : ℕ :=
  ((List.range x.1.1.1).filter fun j ↦ iwBit x t j).length

private def iwSeqLen (x : ImproperWeightTuple × List Bool) : ℕ :=
  ((List.range x.1.1.1).filter fun t ↦ decide (iwRowSum x t = 1)).length

private def iwVertIdx (x : ImproperWeightTuple × List Bool) (t : ℕ) : ℕ :=
  ((List.range x.1.1.1).filter fun j ↦ (List.range (j + 1)).all fun u ↦ !(iwBit x t u)).length

private def iwNumEdges (x : ImproperWeightTuple × List Bool) : ℕ :=
  if x.2.getD 0 false then iwSeqLen x else iwSeqLen x - 1

private def iwSndIdx (x : ImproperWeightTuple × List Bool) (t : ℕ) : ℕ :=
  if x.2.getD 0 false && decide (t + 1 = iwSeqLen x) then 0 else t + 1

private lemma iwNumEdges_of_true {x : ImproperWeightTuple × List Bool}
    (h : x.2.getD 0 false = true) : iwNumEdges x = iwSeqLen x := by
  dsimp only [iwNumEdges]; rw [h]; rfl

private lemma iwNumEdges_of_false {x : ImproperWeightTuple × List Bool}
    (h : x.2.getD 0 false = false) : iwNumEdges x = iwSeqLen x - 1 := by
  dsimp only [iwNumEdges]; rw [h]; rfl

private lemma iwSndIdx_of_false {x : ImproperWeightTuple × List Bool}
    (h : x.2.getD 0 false = false) (t : ℕ) : iwSndIdx x t = t + 1 := by
  dsimp only [iwSndIdx]; rw [h]; rfl

private lemma iwSndIdx_of_true_ne {x : ImproperWeightTuple × List Bool}
    (h : x.2.getD 0 false = true) {t : ℕ} (ht : t + 1 ≠ iwSeqLen x) : iwSndIdx x t = t + 1 := by
  dsimp only [iwSndIdx]; rw [h]; simp [ht]

private lemma iwSndIdx_of_true_eq {x : ImproperWeightTuple × List Bool}
    (h : x.2.getD 0 false = true) {t : ℕ} (ht : t + 1 = iwSeqLen x) : iwSndIdx x t = 0 := by
  dsimp only [iwSndIdx]; rw [h]; simp [ht]

private def iwPosList (x : ImproperWeightTuple × List Bool) (c : ℕ) : List ℕ :=
  (List.range (iwNumEdges x)).map fun t ↦
    if t % 2 = 0 then
      x.1.2.2.2.getD ((iwVertIdx x t * x.1.1.1 + iwVertIdx x (iwSndIdx x t)) * x.1.2.2.1 + c) 0
    else 0

private def iwNegList (x : ImproperWeightTuple × List Bool) (c : ℕ) : List ℕ :=
  (List.range (iwNumEdges x)).map fun t ↦
    if t % 2 = 1 then
      x.1.2.2.2.getD ((iwVertIdx x t * x.1.1.1 + iwVertIdx x (iwSndIdx x t)) * x.1.2.2.1 + c) 0
    else 0

private def iwAbsDiff (x : ImproperWeightTuple × List Bool) (c : ℕ) : ℕ :=
  let ps := (iwPosList x c).sum
  let ns := (iwNegList x c).sum
  if ps ≤ ns then ns - ps else ps - ns

private noncomputable def iwVerifyBool (x : ImproperWeightTuple × List Bool) : Bool :=
  let n := x.1.1.1
  let p := x.1.2.1
  let k := x.1.2.2.1
  let m := iwSeqLen x
  let isCyc := x.2.getD 0 false
  let rowsOK := (List.range n).all fun t ↦
    decide (iwRowSum x t ≤ 1) && (decide (iwRowSum x t = 1) == decide (t < m))
  let colsOK := (List.range n).all fun j ↦
    decide (((List.range m).filter fun t ↦ iwBit x t j).length ≤ 1)
  let lenOK := if isCyc then decide (4 ≤ m) && decide (m % 2 = 0) else decide (2 ≤ m)
  let adjOK := (List.range (iwNumEdges x)).all fun t ↦
    finGraphAdjBool x.1.1 (iwVertIdx x t) (iwVertIdx x (iwSndIdx x t))
  let sumOK := (List.range k).all fun c ↦
    (List.range (n + 1)).any fun q ↦
      decide (((List.range q).map fun _ ↦ p).sum = iwAbsDiff x c)
  rowsOK && colsOK && lenOK && adjOK && sumOK

private lemma computableInPolyTime_iwVerifyBool :
    ComputableInPolyTime (encodeProdList encIWTuple (id : List Bool → List Bool))
      encodeBool iwVerifyBool := by
  let enc := encodeProdList encIWTuple (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hG : ComputableInPolyTime enc SimpleGraph.encodeFinGraph (fun x ↦ x.1.1) :=
    pfst.comp pfst
  have hn : ComputableInPolyTime enc unaryUnit (fun x ↦ x.1.1.1) :=
    hG.comp computableInPolyTime_numVertices_finGraph
  have hp : ComputableInPolyTime enc encodeBinaryNat (fun x ↦ x.1.2.1) :=
    pfst.comp (psnd.comp pfst)
  have hk : ComputableInPolyTime enc unaryUnit (fun x ↦ x.1.2.2.1) :=
    pfst.comp (psnd.comp (psnd.comp pfst))
  have hwl : ComputableInPolyTime enc encodeBinaryNatList (fun x ↦ x.1.2.2.2) :=
    pfst.comp (psnd.comp (psnd.comp psnd))
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) (fun x ↦ x.2) := psnd
  have hisCyc : ComputableInPolyTime enc encodeBool (fun x ↦ x.2.getD 0 false) :=
    pgetD hw (pconst 0)
  have hbit : ComputableInPolyTime enc2 encodeBool
      (fun r : ((ImproperWeightTuple × List Bool) × ℕ) × ℕ ↦ iwBit r.1.1 r.1.2 r.2) :=
    pgetD ((pfst.comp pfst).comp hw)
      (padd (padd (pconst 1) (pmul (pfst.comp psnd) ((pfst.comp pfst).comp hn))) psnd)
  have hrowSum : ComputableInPolyTime enc1 unaryUnit (fun q ↦ iwRowSum q.1 q.2) :=
    (pfst.comp hn).count_lt hbit
  have hseqLen : ComputableInPolyTime enc unaryUnit iwSeqLen :=
    hn.count_lt (peq hrowSum (pconst 1))
  have hRowsOK : ComputableInPolyTime enc encodeBool (fun x ↦
      (List.range x.1.1.1).all fun t ↦
        decide (iwRowSum x t ≤ 1) && (decide (iwRowSum x t = 1) == decide (t < iwSeqLen x))) :=
    hn.forall_lt ((ple hrowSum (pconst 1)).and
      ((peq hrowSum (pconst 1)).beq_bool (plt psnd (pfst.comp hseqLen))))
  have hbitCol : ComputableInPolyTime enc2 encodeBool
      (fun r : ((ImproperWeightTuple × List Bool) × ℕ) × ℕ ↦ iwBit r.1.1 r.2 r.1.2) :=
    pgetD ((pfst.comp pfst).comp hw)
      (padd (padd (pconst 1) (pmul psnd ((pfst.comp pfst).comp hn))) (pfst.comp psnd))
  have hcolCnt : ComputableInPolyTime enc1 unaryUnit (fun q ↦
      ((List.range (iwSeqLen q.1)).filter fun t ↦ iwBit q.1 t q.2).length) :=
    (pfst.comp hseqLen).count_lt hbitCol
  have hColsOK : ComputableInPolyTime enc encodeBool (fun x ↦
      (List.range x.1.1.1).all fun j ↦
        decide (((List.range (iwSeqLen x)).filter fun t ↦ iwBit x t j).length ≤ 1)) :=
    hn.forall_lt (ple hcolCnt (pconst 1))
  have hLenOK : ComputableInPolyTime enc encodeBool (fun x ↦
      if x.2.getD 0 false then decide (4 ≤ iwSeqLen x) && decide (iwSeqLen x % 2 = 0)
      else decide (2 ≤ iwSeqLen x)) :=
    ComputableInPolyTime.ite hisCyc
      ((ple (pconst 4) hseqLen).and (peq (pmod hseqLen (pconst 2)) (pconst 0)))
      (ple (pconst 2) hseqLen)
  have hnotBitU : ComputableInPolyTime (encodeProdList enc2 unaryUnit) encodeBool
      (fun s ↦ !(iwBit s.1.1.1 s.1.1.2 s.2)) :=
    (pgetD (((pfst.comp pfst).comp pfst).comp hw)
      (padd (padd (pconst 1) (pmul ((pfst.comp pfst).comp psnd)
        (((pfst.comp pfst).comp pfst).comp hn))) psnd)).not
  have hvertIdx : ComputableInPolyTime enc1 unaryUnit (fun q ↦ iwVertIdx q.1 q.2) :=
    (pfst.comp hn).count_lt ((padd psnd (pconst 1)).forall_lt hnotBitU)
  have hnumEdges : ComputableInPolyTime enc unaryUnit iwNumEdges :=
    ComputableInPolyTime.ite hisCyc hseqLen (psub hseqLen (pconst 1))
  have hsndIdx : ComputableInPolyTime enc1 unaryUnit (fun q ↦ iwSndIdx q.1 q.2) :=
    ComputableInPolyTime.ite
      ((pfst.comp hisCyc).and (peq (padd psnd (pconst 1)) (pfst.comp hseqLen)))
      (pconst 0) (padd psnd (pconst 1))
  have hAdjOK : ComputableInPolyTime enc encodeBool (fun x ↦
      (List.range (iwNumEdges x)).all fun t ↦
        finGraphAdjBool x.1.1 (iwVertIdx x t) (iwVertIdx x (iwSndIdx x t))) :=
    hnumEdges.forall_lt (((pfst.comp hG).prodMk
      (hvertIdx.prodMk ((pfst.prodMk hsndIdx).comp hvertIdx))).comp
        computableInPolyTime_adj_finGraph)
  let encC := encodeProdList enc unaryUnit
  let encCT := encodeProdList encC unaryUnit
  have hxCT : ComputableInPolyTime encCT enc (fun s ↦ s.1.1) := pfst.comp pfst
  have hcCT : ComputableInPolyTime encCT unaryUnit (fun s ↦ s.1.2) := pfst.comp psnd
  have htCT : ComputableInPolyTime encCT unaryUnit (fun s ↦ s.2) := psnd
  have huCT : ComputableInPolyTime encCT unaryUnit (fun s ↦ iwVertIdx s.1.1 s.2) :=
    (hxCT.prodMk htCT).comp hvertIdx
  have hvCT : ComputableInPolyTime encCT unaryUnit
      (fun s ↦ iwVertIdx s.1.1 (iwSndIdx s.1.1 s.2)) :=
    (hxCT.prodMk ((hxCT.prodMk htCT).comp hsndIdx)).comp hvertIdx
  have hwlEntry : ComputableInPolyTime encCT encodeBinaryNat (fun s ↦
      s.1.1.1.2.2.2.getD
        ((iwVertIdx s.1.1 s.2 * s.1.1.1.1.1 + iwVertIdx s.1.1 (iwSndIdx s.1.1 s.2)) *
          s.1.1.1.2.2.1 + s.1.2) 0) :=
    ((hxCT.comp hwl).prodMk
      (padd (pmul (padd (pmul huCT (hxCT.comp hn)) hvCT) (hxCT.comp hk)) hcCT)).comp
        computableInPolyTime_getD_binaryNatList
  have hposList : ComputableInPolyTime encC encodeBinaryNatList (fun q ↦ iwPosList q.1 q.2) :=
    ((pfst.comp hnumEdges).build_binaryNatList
      (ComputableInPolyTime.ite (peq (pmod htCT (pconst 2)) (pconst 0)) hwlEntry (pconst 0))).of_eq
      fun _ ↦ by simp [iwPosList]
  have hnegList : ComputableInPolyTime encC encodeBinaryNatList (fun q ↦ iwNegList q.1 q.2) :=
    ((pfst.comp hnumEdges).build_binaryNatList
      (ComputableInPolyTime.ite (peq (pmod htCT (pconst 2)) (pconst 1)) hwlEntry (pconst 0))).of_eq
      fun _ ↦ by simp [iwNegList]
  have hposSum : ComputableInPolyTime encC encodeBinaryNat (fun q ↦ (iwPosList q.1 q.2).sum) :=
    hposList.comp computableInPolyTime_sum_binaryNatList
  have hnegSum : ComputableInPolyTime encC encodeBinaryNat (fun q ↦ (iwNegList q.1 q.2).sum) :=
    hnegList.comp computableInPolyTime_sum_binaryNatList
  have habsDiff : ComputableInPolyTime encC encodeBinaryNat (fun q ↦ iwAbsDiff q.1 q.2) :=
    (ComputableInPolyTime.ite
      ((hposSum.prodMk hnegSum).comp computableInPolyTime_le_binary)
      ((hnegSum.prodMk hposSum).comp computableInPolyTime_sub_binary)
      ((hposSum.prodMk hnegSum).comp computableInPolyTime_sub_binary)).of_eq fun q ↦ by
      simp [iwAbsDiff]
  let encCQ := encodeProdList encC unaryUnit
  have hqpSum : ComputableInPolyTime encCQ encodeBinaryNat
      (fun s : ((ImproperWeightTuple × List Bool) × ℕ) × ℕ ↦
        ((List.range s.2).map fun _ ↦ s.1.1.1.2.1).sum) :=
    ((psnd.build_binaryNatList (pfst.comp ((pfst.comp pfst).comp hp))).comp
      computableInPolyTime_sum_binaryNatList).of_eq fun _ ↦ rfl
  have hSumOK : ComputableInPolyTime enc encodeBool (fun x ↦
      (List.range x.1.2.2.1).all fun c ↦
        (List.range (x.1.1.1 + 1)).any fun q ↦
          decide (((List.range q).map fun _ ↦ x.1.2.1).sum = iwAbsDiff x c)) :=
    hk.forall_lt ((pfst.comp (padd hn (pconst 1))).exists_lt
      ((hqpSum.prodMk (pfst.comp habsDiff)).comp computableInPolyTime_eq_binary))
  exact ((((hRowsOK.and hColsOK).and hLenOK).and hAdjOK).and hSumOK).of_eq fun x ↦ by
    simp only [iwVerifyBool, Bool.and_assoc]

private lemma sum_map_range_const (q p : ℕ) : ((List.range q).map fun _ ↦ p).sum = q * p := by
  induction q with
  | zero => simp
  | succ q ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, ih, Nat.add_one_mul]

private lemma unique_true_filter_lt {n : ℕ} {f : ℕ → Bool}
    (hlen : ((List.range n).filter f).length = 1) :
    ∃ j₀ < n, f j₀ = true ∧ (∀ j < n, f j = true → j = j₀) ∧
      ((List.range n).filter fun j ↦ (List.range (j + 1)).all fun u ↦ !(f u)).length = j₀ := by
  obtain ⟨j₀, hj₀⟩ := List.length_eq_one_iff.mp hlen
  have hmem : j₀ ∈ (List.range n).filter f := by rw [hj₀]; simp
  obtain ⟨hj₀_range, hj₀_true⟩ := List.mem_filter.mp hmem
  have hj₀_lt : j₀ < n := List.mem_range.mp hj₀_range
  have huniq : ∀ j < n, f j = true → j = j₀ := fun j hj hf ↦ by
    have hj_mem : j ∈ (List.range n).filter f := List.mem_filter.mpr ⟨List.mem_range.mpr hj, hf⟩
    rw [hj₀, List.mem_singleton] at hj_mem
    exact hj_mem
  have hpred : (List.range n).filter (fun j ↦ (List.range (j + 1)).all fun u ↦ !(f u)) =
      (List.range n).filter (fun j ↦ decide (j < j₀)) := by
    refine List.filter_congr fun j hj ↦ ?_
    have hjn : j < n := List.mem_range.mp hj
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · intro hall
      by_contra hge
      have hj₀_le : j₀ < j + 1 := by omega
      have hf0 := hall j₀ hj₀_le
      rw [hj₀_true] at hf0
      cases hf0
    · intro hjj₀ u hu
      have hun : u < n := by omega
      have hune : u ≠ j₀ := by omega
      by_contra htrue
      exact hune (huniq u hun (Bool.eq_true_of_not_eq_false htrue))
  have hcount : ((List.range n).filter fun j ↦ decide (j < j₀)).length = j₀ := by
    have hsplit : List.range n = List.range j₀ ++ (List.range (n - j₀)).map (j₀ + ·) := by
      have hn : j₀ + (n - j₀) = n := by omega
      conv_lhs => rw [← hn]
      clear hj₀ hmem hj₀_range hj₀_true huniq hpred
      induction (n - j₀) with
      | zero => simp
      | succ d ih =>
        rw [show j₀ + (d + 1) = (j₀ + d) + 1 by omega, List.range_succ, ih, List.range_succ,
          List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    rw [hsplit, List.filter_append, List.length_append]
    have h1 : ((List.range j₀).filter fun j ↦ decide (j < j₀)).length = j₀ := by
      rw [List.filter_eq_self.mpr fun j hj ↦ decide_eq_true (List.mem_range.mp hj),
        List.length_range]
    have h2 : (((List.range (n - j₀)).map (j₀ + ·)).filter fun j ↦ decide (j < j₀)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      simp
    omega
  exact ⟨j₀, hj₀_lt, hj₀_true, huniq, by rw [hpred, hcount]⟩

private lemma nodup_of_filter_length_le_one {n m : ℕ} {f : ℕ → ℕ → Bool}
    (v : Fin m → Fin n) (hbit : ∀ t : Fin m, f t.1 (v t).1 = true)
    (hcol : ∀ j < n, ((List.range m).filter fun t ↦ f t j).length ≤ 1) :
    Function.Injective v := by
  intro t₁ t₂ heq
  by_contra hne
  have hv12 : (v t₁).1 = (v t₂).1 := congrArg Fin.val heq
  let L := (List.range m).filter fun t ↦ f t (v t₁).1
  have h1 : t₁.1 ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr t₁.2, hbit t₁⟩
  have h2 : t₂.1 ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr t₂.2, hv12 ▸ hbit t₂⟩
  have hlen1 : L.length ≤ 1 := hcol (v t₁).1 (v t₁).2
  have hpos : 0 < L.length := List.length_pos_of_mem h1
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (by omega : L.length = 1)
  rw [hx, List.mem_singleton] at h1 h2
  exact hne (Fin.ext (h1.trans h2.symm))

private lemma iwPosSum_eq_altEvenSum (I : ImproperWeightInstance) (w : List Bool)
    (es : List I.1.finGraph.2.edgeSet) (m : ℕ) (v : Fin m → Fin I.1.finGraph.1)
    (hnum : iwNumEdges (toIWTuple I, w) = es.length)
    (hes_le : es.length ≤ m)
    (hsnd_lt : ∀ t < es.length, iwSndIdx (toIWTuple I, w) t < m)
    (hvert : ∀ t (ht : t < es.length),
      iwVertIdx (toIWTuple I, w) t = (v ⟨t, lt_of_lt_of_le ht hes_le⟩).1)
    (hsnd : ∀ t (ht : t < es.length),
      iwVertIdx (toIWTuple I, w) (iwSndIdx (toIWTuple I, w) t) =
        (v ⟨iwSndIdx (toIWTuple I, w) t, hsnd_lt t ht⟩).1)
    (hedge : ∀ t (ht : t < es.length),
      (es[t]'ht).1 = s(v ⟨t, lt_of_lt_of_le ht hes_le⟩,
        v ⟨iwSndIdx (toIWTuple I, w) t, hsnd_lt t ht⟩))
    (c : Fin I.1.dim) :
    (iwPosList (toIWTuple I, w) c.1).sum = altEvenSum (fun e ↦ I.edgeWeight e c) es ∧
      (iwNegList (toIWTuple I, w) c.1).sum = altOddSum (fun e ↦ I.edgeWeight e c) es := by
  have hterm : ∀ (rem : ℕ) (t : ℕ), t ∈ List.range es.length →
      (if t % 2 = rem then
          I.1.weightsList.getD ((iwVertIdx (toIWTuple I, w) t * I.1.finGraph.1 +
            iwVertIdx (toIWTuple I, w) (iwSndIdx (toIWTuple I, w) t)) * I.1.dim + c.1) 0
        else 0) =
        es[t]?.elim 0 fun e ↦ if t % 2 = rem then (I.edgeWeight e c).val else 0 := by
    intro rem t ht
    have htl : t < es.length := List.mem_range.mp ht
    rw [List.getElem?_eq_getElem htl, Option.elim_some]
    rw [hvert t htl, hsnd t htl, RawImproperWeightInstance.getD_weightsList]
    have hadj : I.1.finGraph.2.Adj (v ⟨t, lt_of_lt_of_le htl hes_le⟩)
        (v ⟨iwSndIdx (toIWTuple I, w) t, hsnd_lt t htl⟩) := by
      have hmem := (es[t]'htl).2
      rwa [hedge t htl, SimpleGraph.mem_edgeSet] at hmem
    have hew : I.edgeWeight (es[t]'htl) c =
        I.1.weights (v ⟨t, lt_of_lt_of_le htl hes_le⟩)
          (v ⟨iwSndIdx (toIWTuple I, w) t, hsnd_lt t htl⟩) c := by
      have heq_sub : (es[t]'htl) = ⟨s(v ⟨t, lt_of_lt_of_le htl hes_le⟩,
          v ⟨iwSndIdx (toIWTuple I, w) t, hsnd_lt t htl⟩), hadj⟩ := Subtype.ext (hedge t htl)
      rw [heq_sub, ImproperWeightInstance.edgeWeight_mk]
    rw [hew]
  constructor
  · change ((List.range (iwNumEdges (toIWTuple I, w))).map fun t ↦
        if t % 2 = 0 then
          I.1.weightsList.getD ((iwVertIdx (toIWTuple I, w) t * I.1.finGraph.1 +
            iwVertIdx (toIWTuple I, w) (iwSndIdx (toIWTuple I, w) t)) * I.1.dim + c.1) 0
        else 0).sum = altEvenSum (fun e ↦ I.edgeWeight e c) es
    rw [hnum]
    dsimp only [altEvenSum]
    congr 1
    exact List.map_congr_left (fun t ht ↦ hterm 0 t ht)
  · change ((List.range (iwNumEdges (toIWTuple I, w))).map fun t ↦
        if t % 2 = 1 then
          I.1.weightsList.getD ((iwVertIdx (toIWTuple I, w) t * I.1.finGraph.1 +
            iwVertIdx (toIWTuple I, w) (iwSndIdx (toIWTuple I, w) t)) * I.1.dim + c.1) 0
        else 0).sum = altOddSum (fun e ↦ I.edgeWeight e c) es
    rw [hnum]
    dsimp only [altOddSum]
    congr 1
    exact List.map_congr_left (fun t ht ↦ hterm 1 t ht)

private lemma witness_sound_of_iwVerifyBool (I : ImproperWeightInstance) (w : List Bool)
    (hv : iwVerifyBool (toIWTuple I, w) = true) : I ∈ improperWeightLanguage := by
  let x := (toIWTuple I, w)
  let n := I.1.finGraph.1
  let m := iwSeqLen x
  have hm_le : m ≤ n := by
    have h := List.length_filter_le (fun t ↦ decide (iwRowSum x t = 1)) (List.range n)
    simpa [m, iwSeqLen, x, toIWTuple, n] using h
  simp only [iwVerifyBool, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    beq_iff_eq, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨hRows, hCols⟩, hLen⟩, hAdj⟩, hSum⟩ := hv
  have hisCycCases : x.2.getD 0 false = false ∨ x.2.getD 0 false = true := by
    cases x.2.getD 0 false <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hm2 : 2 ≤ m := by
    rcases hisCycCases with hcyc | hcyc
    · change (if x.2.getD 0 false = true then decide (4 ≤ m) && decide (m % 2 = 0)
        else decide (2 ≤ m)) = true at hLen
      rw [hcyc] at hLen
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hLen
      exact hLen
    · change (if x.2.getD 0 false = true then decide (4 ≤ m) && decide (m % 2 = 0)
        else decide (2 ≤ m)) = true at hLen
      rw [hcyc] at hLen
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hLen
      omega
  have hrow_ex : ∀ t (ht : t < m), ∃ j₀ < n, iwBit x t j₀ = true ∧
      (∀ j < n, iwBit x t j = true → j = j₀) ∧ iwVertIdx x t = j₀ := by
    intro t ht
    have hr := (hRows t (lt_of_lt_of_le ht hm_le)).2
    have h1 : decide (t < m) = true := decide_eq_true ht
    rw [h1] at hr
    exact unique_true_filter_lt (of_decide_eq_true hr)
  let v : Fin m → Fin n := fun t ↦
    ⟨iwVertIdx x t.1, by obtain ⟨j₀, hj₀, _, _, heq⟩ := hrow_ex t.1 t.2; omega⟩
  have hv_bit : ∀ t : Fin m, iwBit x t.1 (v t).1 = true := fun t ↦ by
    obtain ⟨j₀, _, hbt, _, heq⟩ := hrow_ex t.1 t.2
    simpa [v, heq] using hbt
  have hv_inj : Function.Injective v :=
    nodup_of_filter_length_le_one v hv_bit hCols
  have hsnd_lt_m : ∀ t, t < iwNumEdges x → iwSndIdx x t < m := by
    intro t ht
    rcases hisCycCases with hcyc | hcyc
    · rw [iwNumEdges_of_false hcyc] at ht
      rw [iwSndIdx_of_false hcyc]
      omega
    · rw [iwNumEdges_of_true hcyc] at ht
      by_cases hlast : t + 1 = m
      · rw [iwSndIdx_of_true_eq hcyc hlast]; omega
      · rw [iwSndIdx_of_true_ne hcyc hlast]; omega
  have hadj_step : ∀ t (ht : t < iwNumEdges x),
      I.1.finGraph.2.Adj (v ⟨t, by
        rcases hisCycCases with hcyc | hcyc
        · rw [iwNumEdges_of_false hcyc] at ht; omega
        · rw [iwNumEdges_of_true hcyc] at ht; omega⟩)
        (v ⟨iwSndIdx x t, hsnd_lt_m t ht⟩) := by
    intro t ht
    have ha := hAdj t ht
    rw [finGraphAdjBool_eq_true_iff] at ha
    obtain ⟨hu, hv', hadj⟩ := ha
    have hlt_m : t < m := by
      rcases hisCycCases with hcyc | hcyc
      · rw [iwNumEdges_of_false hcyc] at ht; omega
      · rw [iwNumEdges_of_true hcyc] at ht; omega
    have hveq1 : v ⟨t, hlt_m⟩ = ⟨iwVertIdx x t, hu⟩ := Fin.ext rfl
    have hveq2 : v ⟨iwSndIdx x t, hsnd_lt_m t ht⟩ = ⟨iwVertIdx x (iwSndIdx x t), hv'⟩ :=
      Fin.ext rfl
    rw [hveq1, hveq2]
    exact hadj
  have hadj_pre : ∀ i (hi : i + 1 < m),
      I.1.finGraph.2.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩) := by
    intro i hi
    have hlt_num : i < iwNumEdges x := by
      rcases hisCycCases with hcyc | hcyc
      · rw [iwNumEdges_of_false hcyc]; change i < m - 1; omega
      · rw [iwNumEdges_of_true hcyc]; change i < m; omega
    have hs := hadj_step i hlt_num
    have hsi : iwSndIdx x i = i + 1 := by
      rcases hisCycCases with hcyc | hcyc
      · exact iwSndIdx_of_false hcyc i
      · exact iwSndIdx_of_true_ne hcyc (by change i + 1 ≠ m; omega)
    simpa [hsi] using hs
  let P := walkPrefix I.1.finGraph.2 m v hadj_pre (m - 1) (by omega)
  have hP_len : P.length = m - 1 := length_walkPrefix _ _ _ _ (m - 1) (by omega)
  have hP_supp : P.support = (List.range m).map
      fun t ↦ if h : t < m then v ⟨t, h⟩ else v ⟨0, by omega⟩ := by
    simpa [show m - 1 + 1 = m by omega] using
      support_walkPrefix I.1.finGraph.2 m v hadj_pre (m - 1) (by omega)
  have hP_path : P.IsPath := by
    rw [Walk.isPath_def, hP_supp]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro a ha b hb hab
    have ham : a < m := List.mem_range.mp ha
    have hbm : b < m := List.mem_range.mp hb
    simp only [ham, hbm, ↓reduceDIte] at hab
    exact Fin.mk.inj (hv_inj hab)
  have hwalk : ∃ es : List I.1.finGraph.2.edgeSet, I.1.finGraph.2.IsMatchingSequence es ∧
      es.length = iwNumEdges x ∧ es.length ≤ m ∧
      (∀ t < es.length, iwSndIdx x t < m) ∧
      ∀ t (ht : t < es.length) (htm : t < m) (hsnd : iwSndIdx x t < m),
        (es[t]'ht).1 = s(v ⟨t, htm⟩, v ⟨iwSndIdx x t, hsnd⟩) := by
    rcases hisCycCases with hcyc | hcyc
    · have hnum : iwNumEdges x = m - 1 := iwNumEdges_of_false hcyc
      have hP_not_nil : ¬ P.Nil := by rw [Walk.not_nil_iff_lt_length, hP_len]; omega
      refine ⟨P.edgeSeq, IsMatchingSequence.of_isPath hP_path hP_not_nil,
        by simp [P, hP_len, hnum], by simp [P, hP_len], fun t ht ↦ ?_,
        fun t ht htm hsnd ↦ ?_⟩
      · rw [iwSndIdx_of_false hcyc]
        rw [Walk.length_edgeSeq, hP_len] at ht
        omega
      · rw [Walk.length_edgeSeq] at ht
        have hget : (P.edgeSeq[t]'(by simpa)).1 = P.edges[t]'(by simpa using ht) := by
          have h1 : (P.edgeSeq.map Subtype.val)[t]'(by simp; omega) =
              (P.edgeSeq[t]'(by simpa)).1 := List.getElem_map Subtype.val
          simpa [P.map_val_edgeSeq] using h1.symm
        rw [hget]
        have hlt_P : t < m - 1 := by rwa [hP_len] at ht
        simp only [P, edges_walkPrefix, List.getElem_map, List.getElem_range]
        simp only [iwSndIdx_of_false hcyc, show t + 1 < m by omega, ↓reduceDIte]
        rfl
    · have hlen_cyc : 4 ≤ m ∧ m % 2 = 0 := by
        change (if x.2.getD 0 false = true then _ else _) = true at hLen
        rw [hcyc] at hLen
        simpa using hLen
      obtain ⟨hm4, hm_even⟩ := hlen_cyc
      have hnum : iwNumEdges x = m := iwNumEdges_of_true hcyc
      have hs_close : iwSndIdx x (m - 1) = 0 :=
        iwSndIdx_of_true_eq hcyc (by change m - 1 + 1 = m; omega)
      have hadj_close : I.1.finGraph.2.Adj (v ⟨m - 1, by omega⟩) (v ⟨0, by omega⟩) := by
        have hs := hadj_step (m - 1) (by rw [hnum]; omega)
        simpa [hs_close] using hs
      let C := P.concat hadj_close
      have hC_len : C.length = m := by simp [C, hP_len]; omega
      have hC_cyc : C.IsCycle := by
        rw [Walk.isCycle_def]
        refine ⟨?_, ?_, ?_⟩
        · rw [Walk.isTrail_concat]
          refine ⟨hP_path.isTrail, ?_⟩
          intro hmem
          rw [edges_walkPrefix] at hmem
          obtain ⟨t, ht_r, hteq⟩ := List.mem_map.mp hmem
          have htm : t < m - 1 := List.mem_range.mp ht_r
          simp only [show t + 1 < m by omega, ↓reduceDIte] at hteq
          rcases Sym2.eq_iff.mp hteq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have : t = m - 1 := Fin.mk.inj (hv_inj h1); omega
          · have : t = 0 := Fin.mk.inj (hv_inj h1)
            have : t + 1 = m - 1 := Fin.mk.inj (hv_inj h2)
            omega
        · intro hnil
          rw [hnil] at hC_len
          simp at hC_len
          omega
        · rw [Walk.support_concat, hP_supp]
          have htail : ((List.range m).map
                (fun t ↦ if h : t < m then v ⟨t, h⟩ else v ⟨0, by omega⟩) ++
                [v ⟨0, by omega⟩]).tail =
              ((List.range (m - 1)).map
                  (fun t ↦ if h : t + 1 < m then v ⟨t + 1, h⟩ else v ⟨0, by omega⟩) ++
                [v ⟨0, by omega⟩]) := by
            have hrm : List.range m = 0 :: (List.range (m - 1)).map (· + 1) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega, range_succ_eq_cons]
            rw [hrm, List.map_cons, List.cons_append, List.tail_cons, List.map_map]
            exact congrArg (· ++ [v ⟨0, by omega⟩]) (List.map_congr_left fun t ht ↦ by
              have := List.mem_range.mp ht
              simp [show t + 1 < m by omega])
          rw [htail, List.nodup_append]
          refine ⟨List.Nodup.map_on (fun a ha b hb hab ↦ by
              have ha1 : a + 1 < m := by have := List.mem_range.mp ha; omega
              have hb1 : b + 1 < m := by have := List.mem_range.mp hb; omega
              simp only [ha1, hb1, ↓reduceDIte] at hab
              have := Fin.mk.inj (hv_inj hab); omega) List.nodup_range,
            List.nodup_singleton _, ?_⟩
          intro y₁ hy₁ y₂ hy₂ heq
          rw [List.mem_singleton] at hy₂; subst hy₂
          obtain ⟨t, ht_r, rfl⟩ := List.mem_map.mp hy₁
          have ht1 : t + 1 < m := by have := List.mem_range.mp ht_r; omega
          simp only [ht1, ↓reduceDIte] at heq
          have := Fin.mk.inj (hv_inj heq)
          omega
      have hC_even : Even C.length := by rw [hC_len]; exact Nat.even_iff.mpr hm_even
      refine ⟨C.edgeSeq, IsMatchingSequence.of_isCycle hC_cyc hC_even,
        by rw [Walk.length_edgeSeq, hC_len, hnum], by rw [Walk.length_edgeSeq, hC_len],
        fun t ht ↦ hsnd_lt_m t (by rw [hnum]; simpa [hC_len] using ht),
        fun t ht htm hsnd ↦ ?_⟩
      rw [Walk.length_edgeSeq] at ht
      have hget : (C.edgeSeq[t]'(by simpa)).1 = C.edges[t]'(by simpa using ht) := by
        have h1 : (C.edgeSeq.map Subtype.val)[t]'(by simp; omega) =
            (C.edgeSeq[t]'(by simpa)).1 := List.getElem_map Subtype.val
        simpa [C.map_val_edgeSeq] using h1.symm
      rw [hget]
      simp only [C, Walk.edges_concat, List.concat_eq_append]
      by_cases htm1 : t < m - 1
      · have hlen_edges : P.edges.length = m - 1 := by simp [hP_len]
        simp only [List.getElem_append_left (by omega : t < P.edges.length)]
        simp only [P, edges_walkPrefix, List.getElem_map, List.getElem_range,
          iwSndIdx_of_true_ne hcyc (by change t + 1 ≠ m; omega),
          show t + 1 < m by omega, ↓reduceDIte]
        rfl
      · have hteq : t = m - 1 := by omega
        subst hteq
        have hlen_edges : P.edges.length = m - 1 := by simp [hP_len]
        simp only [List.getElem_append_right (by omega : P.edges.length ≤ m - 1), hlen_edges,
          Nat.sub_self, List.getElem_singleton, hs_close]
        rfl
  obtain ⟨es, hes, hnum_eq, hes_le, hsnd_lt, hedge_eq⟩ := hwalk
  rw [mem_improperWeightLanguage_iff, isImproperWeightFn_iff]
  refine ⟨es, hes, funext fun c ↦ ?_⟩
  let _ : NeZero I.1.prime := ⟨I.prime_prime.ne_zero⟩
  have hsums := iwPosSum_eq_altEvenSum I w es m v hnum_eq.symm hes_le hsnd_lt
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun t ht ↦ hedge_eq t ht (lt_of_lt_of_le ht hes_le) (hsnd_lt t ht))
    c
  rw [altEdgeSum_apply_coord, altEdgeSum_zmod_eq_sub, ← hsums.1, ← hsums.2, Pi.zero_apply]
  obtain ⟨q, _, hqeq⟩ := hSum c.1 c.2
  rw [sum_map_range_const] at hqeq
  have hdvd : (I.1.prime : ℤ) ∣ (((iwPosList x c.1).sum : ℤ) - ((iwNegList x c.1).sum : ℤ)) := by
    dsimp only [iwAbsDiff] at hqeq
    by_cases hle : (iwPosList x c.1).sum ≤ (iwNegList x c.1).sum
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hle).elim)] at hqeq
      refine ⟨-(q : ℤ), ?_⟩
      have hq_nat : (iwNegList x c.1).sum - (iwPosList x c.1).sum = q * I.1.prime := hqeq.symm
      have hq_int : ((iwNegList x c.1).sum : ℤ) - ((iwPosList x c.1).sum : ℤ) =
          (q : ℤ) * (I.1.prime : ℤ) := by
        rw [← Int.ofNat_sub hle, hq_nat, Nat.cast_mul]
      linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hle h).elim)] at hqeq
      refine ⟨(q : ℤ), ?_⟩
      have hle' : (iwNegList x c.1).sum ≤ (iwPosList x c.1).sum := by omega
      have hq_nat : (iwPosList x c.1).sum - (iwNegList x c.1).sum = q * I.1.prime := hqeq.symm
      have hq_int : ((iwPosList x c.1).sum : ℤ) - ((iwNegList x c.1).sum : ℤ) =
          (q : ℤ) * (I.1.prime : ℤ) := by
        rw [← Int.ofNat_sub hle', hq_nat, Nat.cast_mul]
      linarith
  have hz : ((((iwPosList x c.1).sum : ℤ) - ((iwNegList x c.1).sum : ℤ) : ℤ) :
      ZMod I.1.prime) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  simpa only [Int.cast_sub, Int.cast_natCast] using hz

private lemma iwVerifyBool_of_mem (I : ImproperWeightInstance) (hmem : I ∈ improperWeightLanguage) :
    ∃ w : List Bool,
      w.length ≤ (Polynomial.X + Polynomial.C 1).eval (encodeImproperWeight I).length ∧
      iwVerifyBool (toIWTuple I, w) = true := by
  rw [mem_improperWeightLanguage_iff, isImproperWeightFn_iff] at hmem
  obtain ⟨es, hes, halt0⟩ := hmem
  let n := I.1.finGraph.1
  let _ : NeZero I.1.prime := ⟨I.prime_prime.ne_zero⟩
  have hwalk_data : ∃ (isCyc : Bool) (vs : List (Fin n)),
      vs.Nodup ∧
      (if isCyc then 4 ≤ vs.length ∧ vs.length % 2 = 0 else 2 ≤ vs.length) ∧
      (if isCyc then vs.length else vs.length - 1) = es.length ∧
      ∀ t (ht : t < es.length),
        let t2 := if isCyc && decide (t + 1 = vs.length) then 0 else t + 1
        ∃ (ht1 : t < vs.length) (ht2 : t2 < vs.length),
          (es[t]'ht).1 = s(vs[t]'ht1, vs[t2]'ht2) := by
    rcases (isMatchingSequence_iff _ _).mp hes with
        ⟨u, v, P, hP_path, hP_nil, hPe⟩ | ⟨u, C, hC_cyc, hC_even, hCe⟩
    · have hlen_pos : 0 < P.length := Walk.not_nil_iff_lt_length.mp hP_nil
      have heq_es : es = P.edgeSeq :=
        List.map_injective_iff.mpr Subtype.val_injective (hPe.trans P.map_val_edgeSeq.symm)
      refine ⟨false, P.support, hP_path.support_nodup, ?_, ?_, fun t ht ↦ ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Walk.length_support]; omega
      · simp only [Bool.false_eq_true, ↓reduceIte, Walk.length_support, heq_es,
          Walk.length_edgeSeq]; omega
      · have htP : t < P.length := by rwa [heq_es, Walk.length_edgeSeq] at ht
        have ht1 : t < P.support.length := by rw [Walk.length_support]; omega
        have ht2 : (if false && decide (t + 1 = P.support.length) then 0 else t + 1) <
            P.support.length := by
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Walk.length_support]; omega
        refine ⟨ht1, ht2, ?_⟩
        have hget : (es[t]'ht).1 = P.edges[t]'(by simpa [heq_es] using ht) := by
          have h1 := congrArg (fun l : List (Sym2 (Fin n)) ↦ l[t]?) hPe
          simp only [List.getElem?_map, List.getElem?_eq_getElem ht,
            List.getElem?_eq_getElem (show t < P.edges.length by simpa [heq_es] using ht),
            Option.map_some] at h1
          exact Option.some.inj h1
        rw [hget, walk_edges_getElem P t htP, P.getVert_eq_support_getElem htP.le,
          P.getVert_eq_support_getElem htP]
        simp
    · have hlen3 : 3 ≤ C.length := hC_cyc.three_le_length
      have hlen_even := Nat.even_iff.mp hC_even
      have hlen4 : 4 ≤ C.length := by omega
      have heq_es : es = C.edgeSeq :=
        List.map_injective_iff.mpr Subtype.val_injective (hCe.trans C.map_val_edgeSeq.symm)
      let vs := C.support.dropLast
      have hvs_len : vs.length = C.length := by simp [vs, Walk.length_support]
      have hvs_get : ∀ i (hi : i < C.length), vs[i]'(by omega) = C.getVert i := fun i hi ↦ by
        simp only [vs, List.getElem_dropLast, C.getVert_eq_support_getElem hi.le]
      have hvs_nodup : vs.Nodup := by
        rw [List.nodup_iff_getElem?_ne_getElem?]
        intro i j hij hji
        have hjC : j < C.length := by rw [hvs_len] at hji; exact hji
        have hiC : i < C.length := hij.trans hjC
        simp only [List.getElem?_eq_getElem (by omega : i < vs.length),
          List.getElem?_eq_getElem (by omega : j < vs.length)]
        intro heq
        have heq' : C.getVert i = C.getVert j := by
          rw [← hvs_get i hiC, ← hvs_get j hjC]
          exact Option.some.inj heq
        exact absurd (hC_cyc.getVert_injOn' (by simp; omega) (by simp; omega) heq') hij.ne
      refine ⟨true, vs, hvs_nodup, ⟨by omega, by omega⟩,
        by simp [hvs_len, heq_es, Walk.length_edgeSeq], fun t ht ↦ ?_⟩
      have htC : t < C.length := by rwa [heq_es, Walk.length_edgeSeq] at ht
      have ht1 : t < vs.length := by omega
      have hget : (es[t]'ht).1 = C.edges[t]'(by simpa [heq_es] using ht) := by
        have h1 := congrArg (fun l : List (Sym2 (Fin n)) ↦ l[t]?) hCe
        simp only [List.getElem?_map, List.getElem?_eq_getElem ht,
          List.getElem?_eq_getElem (show t < C.edges.length by simpa [heq_es] using ht),
          Option.map_some] at h1
        exact Option.some.inj h1
      by_cases hlast : t + 1 = C.length
      · have ht2 : (if true && decide (t + 1 = vs.length) then 0 else t + 1) < vs.length := by
          simp [hvs_len, hlast]; omega
        refine ⟨ht1, ht2, ?_⟩
        rw [hget, walk_edges_getElem C t htC, hvs_get t htC]
        have hgv0 : vs[0]'(by omega) = C.getVert (t + 1) := by
          rw [hvs_get 0 (by omega), hlast, C.getVert_zero, C.getVert_length]
        simp [hvs_len, hlast, hgv0]
      · have ht2 : (if true && decide (t + 1 = vs.length) then 0 else t + 1) < vs.length := by
          simp [hvs_len, hlast]; omega
        refine ⟨ht1, ht2, ?_⟩
        rw [hget, walk_edges_getElem C t htC, hvs_get t htC]
        have hgv : vs[t + 1]'(by omega) = C.getVert (t + 1) := hvs_get (t + 1) (by omega)
        simp [hvs_len, hlast, hgv]
  obtain ⟨isCyc, vs, hvs_nodup, hvs_len_ok, hvs_edges, hvs_edge⟩ := hwalk_data
  let m := vs.length
  have hm_le : m ≤ n := nodup_length_le_fin vs hvs_nodup
  let w : List Bool := isCyc :: (List.range (n * n)).map fun idx ↦
    let t := idx / n
    let j := idx % n
    if h : t < m then decide ((vs[t]'h).1 = j) else false
  have hw_len :
      w.length ≤ (Polynomial.X + Polynomial.C 1).eval (encodeImproperWeight I).length := by
    have hnn : n * n ≤ (encodeImproperWeight I).length := by
      have h1 :
          (SimpleGraph.encodeFinGraph I.1.finGraph).length ≤ (encodeImproperWeight I).length := by
        simp [encodeImproperWeight_def, encodeProdList_apply]
      rwa [SimpleGraph.length_encodeFinGraph] at h1
    simp only [w, List.length_cons, List.length_map, List.length_range, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    omega
  have hw0 : w.getD 0 false = isCyc := rfl
  have hw_bit : ∀ t j, t < n → j < n →
      iwBit (toIWTuple I, w) t j = if h : t < m then decide ((vs[t]'h).1 = j) else false := by
    intro t j ht hj
    have hn_pos : 0 < n := by omega
    have hidx : t * n + j < n * n := by nlinarith
    have hdiv : (t * n + j) / n = t := by
      rw [mul_comm t n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hj, add_zero]
    have hmod : (t * n + j) % n = j := by
      rw [mul_comm t n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    change w.getD (1 + t * n + j) false = _
    rw [show 1 + t * n + j = (t * n + j) + 1 by omega, List.getD_eq_getElem?_getD]
    dsimp only [w]
    rw [List.getElem?_cons_succ, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [List.length_range]; exact hidx),
      Option.map_some, Option.getD_some, List.getElem_range, hdiv, hmod]
  have hrow_sum : ∀ t < n, iwRowSum (toIWTuple I, w) t = if t < m then 1 else 0 := by
    intro t ht
    change ((List.range n).filter fun j ↦ iwBit (toIWTuple I, w) t j).length =
      if t < m then 1 else 0
    by_cases htm : t < m
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h htm).elim)]
      have hfilt : (List.range n).filter (fun j ↦ iwBit (toIWTuple I, w) t j) =
          (List.range n).filter (fun j ↦ decide (j = (vs[t]'htm).1)) := by
        refine List.filter_congr fun j hj ↦ ?_
        rw [hw_bit t j ht (List.mem_range.mp hj)]
        simp only [htm, ↓reduceDIte, eq_comm]
      have huniq : (List.range n).filter (fun j ↦ decide (j = (vs[t]'htm).1)) =
          [(vs[t]'htm).1] := by
        clear hfilt
        have hlt : (vs[t]'htm).1 < n := (vs[t]'htm).2
        have hn_split : List.range n =
            List.range (vs[t]'htm).1 ++ (vs[t]'htm).1 ::
              (List.range (n - (vs[t]'htm).1 - 1)).map ((vs[t]'htm).1 + 1 + ·) := by
          have hn1 : (vs[t]'htm).1 + 1 + (n - (vs[t]'htm).1 - 1) = n := by omega
          conv_lhs => rw [← hn1]
          have hadd : ∀ a b, List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
            intro a b; induction b with
            | zero => simp
            | succ b ih =>
              rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
                List.map_append, List.map_cons, List.map_nil, List.append_assoc]
          rw [hadd ((vs[t]'htm).1 + 1), List.range_succ, List.append_assoc]
          simp
        rw [hn_split, List.filter_append, List.filter_cons]
        have h1 : (List.range (vs[t]'htm).1).filter (fun j ↦ decide (j = (vs[t]'htm).1)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          have := List.mem_range.mp hx
          simp [show x ≠ (vs[t]'htm).1 by omega]
        have h2 : ((List.range (n - (vs[t]'htm).1 - 1)).map ((vs[t]'htm).1 + 1 + ·)).filter
            (fun j ↦ decide (j = (vs[t]'htm).1)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
          simp; omega
        simp [h1, h2]
      rw [hfilt, huniq, List.length_singleton]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (htm h).elim), List.length_eq_zero_iff,
        List.filter_eq_nil_iff]
      intro j hj
      rw [hw_bit t j ht (List.mem_range.mp hj)]
      simp [htm]
  have hseq_len : iwSeqLen (toIWTuple I, w) = m := by
    change ((List.range n).filter fun t ↦ decide (iwRowSum (toIWTuple I, w) t = 1)).length = m
    have hfilt : (List.range n).filter (fun t ↦ decide (iwRowSum (toIWTuple I, w) t = 1)) =
        List.range m := by
      have hcongr : (List.range n).filter (fun t ↦ decide (iwRowSum (toIWTuple I, w) t = 1)) =
          (List.range n).filter (fun t ↦ decide (t < m)) := by
        refine List.filter_congr fun t ht ↦ ?_
        rw [hrow_sum t (List.mem_range.mp ht)]
        by_cases htm : t < m <;> simp [htm]
      rw [hcongr]
      have hsplit : List.range n = List.range m ++ (List.range (n - m)).map (m + ·) := by
        have hn : m + (n - m) = n := by omega
        conv_lhs => rw [← hn]
        clear hcongr hrow_sum
        induction (n - m) with
        | zero => simp
        | succ d ih =>
          rw [show m + (d + 1) = (m + d) + 1 by omega, List.range_succ, ih, List.range_succ,
            List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      rw [hsplit, List.filter_append]
      have h1 : (List.range m).filter (fun t ↦ decide (t < m)) = List.range m :=
        List.filter_eq_self.mpr fun t ht ↦ decide_eq_true (List.mem_range.mp ht)
      have h2 : ((List.range (n - m)).map (m + ·)).filter (fun t ↦ decide (t < m)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
        simp
      rw [h1, h2, List.append_nil]
    rw [hfilt, List.length_range]
  have hvert_eq : ∀ t (ht : t < m), iwVertIdx (toIWTuple I, w) t = (vs[t]'ht).1 := by
    intro t ht
    have hlt_n : t < n := lt_of_lt_of_le ht hm_le
    have hr1 : iwRowSum (toIWTuple I, w) t = 1 := by
      rw [hrow_sum t hlt_n, ite_eq_left_iff.mpr (fun h ↦ (h ht).elim)]
    obtain ⟨j₀, hj₀, hbt, _, heq⟩ := unique_true_filter_lt hr1
    rw [hw_bit t j₀ hlt_n hj₀] at hbt
    simp only [ht, ↓reduceDIte, decide_eq_true_eq] at hbt
    exact heq.trans hbt.symm
  refine ⟨w, hw_len, ?_⟩
  simp only [iwVerifyBool, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro t ht
    rw [hrow_sum t ht, hseq_len]
    by_cases htm : t < m <;> simp [htm]
  · intro j hj
    rw [hseq_len]
    have hnodup : ((List.range m).filter fun t ↦ iwBit (toIWTuple I, w) t j).Nodup :=
      List.nodup_range.filter _
    by_contra hgt
    have hge2 : 2 ≤ ((List.range m).filter fun t ↦ iwBit (toIWTuple I, w) t j).length := by omega
    obtain ⟨t₁, t₂, ht₁, ht₂, hne⟩ : ∃ t₁ t₂,
        t₁ ∈ (List.range m).filter (fun t ↦ iwBit (toIWTuple I, w) t j) ∧
        t₂ ∈ (List.range m).filter (fun t ↦ iwBit (toIWTuple I, w) t j) ∧
        t₁ ≠ t₂ := by
      rcases hL : (List.range m).filter (fun t ↦ iwBit (toIWTuple I, w) t j) with
        _ | ⟨a, _ | ⟨b, tl⟩⟩ <;> simp [hL] at hge2
      have hnd := hnodup
      rw [hL] at hnd
      exact ⟨a, b, by simp, by simp, (List.nodup_cons.mp hnd).1 ∘ (by simp [·])⟩
    obtain ⟨ht₁m, hb₁⟩ := List.mem_filter.mp ht₁
    obtain ⟨ht₂m, hb₂⟩ := List.mem_filter.mp ht₂
    have ht₁m' := List.mem_range.mp ht₁m
    have ht₂m' := List.mem_range.mp ht₂m
    rw [hw_bit t₁ j (lt_of_lt_of_le ht₁m' hm_le) hj] at hb₁
    simp only [ht₁m', ↓reduceDIte, decide_eq_true_eq] at hb₁
    rw [hw_bit t₂ j (lt_of_lt_of_le ht₂m' hm_le) hj] at hb₂
    simp only [ht₂m', ↓reduceDIte, decide_eq_true_eq] at hb₂
    have heqv : vs[t₁]'ht₁m' = vs[t₂]'ht₂m' := Fin.ext (hb₁.trans hb₂.symm)
    exact hne ((List.Nodup.getElem_inj_iff hvs_nodup).mp heqv)
  · change (if w.getD 0 false = true then decide (4 ≤ iwSeqLen (toIWTuple I, w)) &&
        decide (iwSeqLen (toIWTuple I, w) % 2 = 0)
      else decide (2 ≤ iwSeqLen (toIWTuple I, w))) = true
    rw [hw0, hseq_len]
    cases isCyc <;> simpa [m] using hvs_len_ok
  · intro t ht
    have hnum_eq : iwNumEdges (toIWTuple I, w) = es.length := by
      change (if w.getD 0 false then iwSeqLen (toIWTuple I, w) else iwSeqLen (toIWTuple I, w) - 1) =
        es.length
      rw [hw0, hseq_len]
      exact hvs_edges
    rw [hnum_eq] at ht
    obtain ⟨ht1, ht2, he_eq⟩ := hvs_edge t ht
    have hsnd_eq : iwSndIdx (toIWTuple I, w) t =
        if isCyc && decide (t + 1 = vs.length) then 0 else t + 1 := by
      change (if w.getD 0 false && decide (t + 1 = iwSeqLen (toIWTuple I, w)) then 0 else t + 1) = _
      rw [hw0, hseq_len]
    rw [hsnd_eq, hvert_eq t ht1, hvert_eq _ ht2, finGraphAdjBool_eq_true_iff]
    refine ⟨(vs[t]'ht1).2, (vs[if isCyc && decide (t + 1 = vs.length) then 0 else t + 1]'ht2).2,
      ?_⟩
    have hmem := (es[t]'ht).2
    rwa [he_eq, SimpleGraph.mem_edgeSet] at hmem
  · intro c hc
    let cF : Fin I.1.dim := ⟨c, hc⟩
    let vFun : Fin m → Fin I.1.finGraph.1 := fun i ↦ vs[i.1]'i.2
    have hnum_eq : iwNumEdges (toIWTuple I, w) = es.length := by
      change (if w.getD 0 false then iwSeqLen (toIWTuple I, w) else iwSeqLen (toIWTuple I, w) - 1) =
        es.length
      rw [hw0, hseq_len]
      exact hvs_edges
    have hes_le : es.length ≤ m := by
      rw [← hvs_edges]; cases isCyc <;> simp <;> omega
    have hsnd_lt : ∀ t < es.length, iwSndIdx (toIWTuple I, w) t < m := fun t ht ↦ by
      change (if w.getD 0 false && decide (t + 1 = iwSeqLen (toIWTuple I, w)) then 0 else t + 1) < m
      rw [hw0, hseq_len]
      exact (hvs_edge t ht).2.choose
    have hsums := iwPosSum_eq_altEvenSum I w es m vFun hnum_eq hes_le hsnd_lt
      (fun t ht ↦ hvert_eq t (lt_of_lt_of_le ht hes_le))
      (fun t ht ↦ hvert_eq _ (hsnd_lt t ht))
      (fun t ht ↦ by
        obtain ⟨_, _, he_eq⟩ := hvs_edge t ht
        have hsnd_eq : iwSndIdx (toIWTuple I, w) t =
            if isCyc && decide (t + 1 = vs.length) then 0 else t + 1 := by
          change (if w.getD 0 false && decide (t + 1 = iwSeqLen (toIWTuple I, w)) then 0 else
            t + 1) = _
          rw [hw0, hseq_len]
        rw [he_eq]
        simp [vFun, hsnd_eq])
      cF
    have h0c := congrFun halt0 cF
    rw [altEdgeSum_apply_coord, altEdgeSum_zmod_eq_sub, ← hsums.1, ← hsums.2,
      Pi.zero_apply] at h0c
    have hZ : ((((iwPosList (toIWTuple I, w) c).sum : ℤ) -
        ((iwNegList (toIWTuple I, w) c).sum : ℤ) : ℤ) : ZMod I.1.prime) = 0 := by
      simpa only [Int.cast_sub, Int.cast_natCast] using h0c
    have hdvd : (I.1.prime : ℤ) ∣ (((iwPosList (toIWTuple I, w) c).sum : ℤ) -
        ((iwNegList (toIWTuple I, w) c).sum : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hZ
    have hnat_dvd : I.1.prime ∣ iwAbsDiff (toIWTuple I, w) c := by
      dsimp only [iwAbsDiff]
      rcases hdvd with ⟨z, hz⟩
      by_cases hle : (iwPosList (toIWTuple I, w) c).sum ≤ (iwNegList (toIWTuple I, w) c).sum
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hle).elim)]
        have hneg : ((iwNegList (toIWTuple I, w) c).sum : ℤ) -
            ((iwPosList (toIWTuple I, w) c).sum : ℤ) = (I.1.prime : ℤ) * (-z) := by linarith
        rw [← Int.ofNat_sub hle] at hneg
        exact Int.ofNat_dvd.mp ⟨-z, hneg⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hle h).elim)]
        have hle' : (iwNegList (toIWTuple I, w) c).sum ≤ (iwPosList (toIWTuple I, w) c).sum := by
          omega
        have hpos : ((iwPosList (toIWTuple I, w) c).sum : ℤ) -
            ((iwNegList (toIWTuple I, w) c).sum : ℤ) = (I.1.prime : ℤ) * z := by linarith
        rw [← Int.ofNat_sub hle'] at hpos
        exact Int.ofNat_dvd.mp ⟨z, hpos⟩
    obtain ⟨q, hq_eq⟩ := hnat_dvd
    have hp2 : 2 ≤ I.1.prime := I.prime_prime.two_le
    have hes_le_n : es.length ≤ n := hes_le.trans hm_le
    have hps_le : (iwPosList (toIWTuple I, w) c).sum ≤ n * (I.1.prime - 1) := by
      rw [hsums.1]
      exact (altEvenSum_le _ _).trans (Nat.mul_le_mul_right _ hes_le_n)
    have hns_le : (iwNegList (toIWTuple I, w) c).sum ≤ n * (I.1.prime - 1) := by
      rw [hsums.2]
      exact (altOddSum_le _ _).trans (Nat.mul_le_mul_right _ hes_le_n)
    have hdiff_le : iwAbsDiff (toIWTuple I, w) c ≤ n * (I.1.prime - 1) := by
      dsimp only [iwAbsDiff]; split_ifs <;> omega
    have hq_lt : q < n + 1 := by
      by_contra hge
      have h1 : n + 1 ≤ q := Nat.le_of_not_lt hge
      have h2 : I.1.prime * (n + 1) ≤ I.1.prime * q := Nat.mul_le_mul_left I.1.prime h1
      have hnp : n * (I.1.prime - 1) ≤ n * I.1.prime := Nat.mul_le_mul_left n (Nat.sub_le _ 1)
      have h3 : n * (I.1.prime - 1) < I.1.prime * (n + 1) := by nlinarith
      omega
    refine ⟨q, hq_lt, ?_⟩
    change ((List.range q).map fun _ ↦ I.1.prime).sum = iwAbsDiff (toIWTuple I, w) c
    rw [sum_map_range_const, mul_comm q I.1.prime, ← hq_eq]

/-- **NP membership (`§3`, Theorem 1 part 1)**: `improperWeightLanguage` belongs to
`InNP encodeImproperWeight`. -/
theorem improperWeightLanguage_inNP : InNP encodeImproperWeight improperWeightLanguage := by
  have htoTuple :
      ComputableInPolyTime encodeImproperWeight encIWTuple toIWTuple :=
    (computableInPolyTime_id (id : List (Bool ⊕ (Bool ⊕ (Unit ⊕ Bool))) →
      List (Bool ⊕ (Bool ⊕ (Unit ⊕ Bool))))).reencode fun I ↦ (encodeImproperWeight_def I).symm
  let V : ImproperWeightInstance × List Bool → Bool := fun q ↦ iwVerifyBool (toIWTuple q.1, q.2)
  have hVP : ComputableInPolyTime (encodeProdList encodeImproperWeight id) encodeBool V :=
    ((pfst.comp htoTuple).prodMk psnd).comp computableInPolyTime_iwVerifyBool
  refine inNP_iff.mpr ⟨Polynomial.X + Polynomial.C 1, V, hVP, fun I ↦ ?_⟩
  constructor
  · exact iwVerifyBool_of_mem I
  · rintro ⟨w, _, hw⟩
    exact witness_sound_of_iwVerifyBool I w hw

end InNPSection

end Papers.arxiv_2411_19351
