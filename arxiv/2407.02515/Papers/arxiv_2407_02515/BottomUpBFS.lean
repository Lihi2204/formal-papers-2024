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
public import PaperLib.Computability.Complexity.BitChunkList
public import PaperLib.Computability.Complexity.HereditaryList
public import PaperLib.Computability.Complexity.PolynomialTime.Defs

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import Papers.arxiv_2407_02515.BitDecoding
import Papers.arxiv_2407_02515.ClockedMachine

/-!
# Polynomial-Time `HWList` Structural Operations and Bottom-Up BFS Linearization

Builds the polynomial-time structural combinators and breadth-first tree linearization needed for
bottom-up dynamic programming on hereditary finite lists (`HWList M`):

- `tailIter` (`computableInPolyTime_tailIter`), `HWList.arity` (`computableInPolyTime_arity`),
  `HWList.children` (`computableInPolyTime_children`), and `List.flatMap HWList.children`
  (`computableInPolyTime_flatMap_children`).
- `bfsLayerState` and `postSubnodesOfDepth`, with parent-after-child ordering
  (`postSubnodesOfDepth_children_earlier`), subnode conservation
  (`length_postSubnodesOfDepth_le_subnodeCount`), frontier/node encoding length bounds, and
  `computableInPolyTime_postSubnodes`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_02515

open Computability Turing

section InternalHelpers

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma reencodeTarget {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ} (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

private lemma encBitChunksId :
    ComputableInPolyTime encodeBitChunks (id : List Bool → List Bool) encodeBitChunks :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma hwListToBitChunks {M Γ : Type} [Finite Γ] (e : HWList M → List Γ) :
    ComputableInPolyTime (encodeHWList e) encodeBitChunks
      (fun ws : List (HWList M) ↦ ws.map fun w ↦ encodeListToBits (e w)) := by
  rcases computableInPolyTime_iff.mp (computableInPolyTime_id encodeBitChunks) with ⟨Mid⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ Mid with
         outputsFun := fun ws ↦ by
           simpa [encodeHWList_def] using
             Mid.outputsFun (ws.map fun w ↦ encodeListToBits (e w)) }⟩

end InternalHelpers

/-! ### Section 1: `HWList` Structural Operations in `ComputableInPolyTime` -/

/-- Iterated tail of a hereditary list: `tailIter w k` applies `HWList.tail` `k` times. -/
def tailIter {α : Type*} (w : HWList α) : ℕ → HWList α
  | 0 => w
  | k + 1 => (tailIter w k).tail

/-- Definitional unfolding of `tailIter`. -/
lemma tailIter_def {α : Type*} (w : HWList α) (k : ℕ) :
    tailIter w k = match k with | 0 => w | k' + 1 => (tailIter w k').tail := by cases k <;> rfl

@[simp, grind =] lemma tailIter_zero {α : Type*} (w : HWList α) : tailIter w 0 = w := by rfl

@[simp, grind =] lemma tailIter_succ {α : Type*} (w : HWList α) (k : ℕ) :
    tailIter w (k + 1) = (tailIter w k).tail := by rfl

private lemma list_drop_tail {α : Type*} (ws : List α) (k : ℕ) :
    (ws.drop k).tail = ws.drop (k + 1) := by
  induction k generalizing ws with
  | zero => cases ws <;> rfl
  | succ _ ih => cases ws with | nil => rfl | cons _ xs => exact ih xs

/-- Iterating `tail` `k` times on `.list ws` yields `.list (ws.drop k)`. -/
@[simp, grind =]
theorem tailIter_list {α : Type*} (ws : List (HWList α)) (k : ℕ) :
    tailIter (.list ws) k = .list (ws.drop k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [tailIter_succ, ih, ← list_drop_tail]; cases ws.drop k <;> simp

/-- Extracting `HWList.headD d` after `j` iterated tails of `.list ws` coincides with
`ws.getD j d`. -/
lemma headD_tailIter_list {α : Type*} (d : HWList α) (ws : List (HWList α)) (j : ℕ) :
    HWList.headD d (tailIter (.list ws) j) = ws.getD j d := by
  rw [tailIter_list]
  induction ws generalizing j with
  | nil => cases j <;> simp
  | cons _ _ ih => cases j with | zero => simp | succ k => simpa using ih k

/-- Computing `p ↦ tailIter p.1 p.2` is in polynomial time under non-expanding tail length. -/
theorem computableInPolyTime_tailIter {M Γ : Type} [Finite Γ]
    (e : HWList M → List Γ) (falseAtom : M) [hEnc : IsPolyHWListEncoding e falseAtom]
    (htail : ∀ u : HWList M, (e u.tail).length ≤ (e u).length) :
    ComputableInPolyTime (encodeProdList e unaryUnit) e (fun p ↦ tailIter p.1 p.2) := by
  let _ := Fintype.ofFinite Γ
  obtain ⟨tailRaw, htailRaw, htailEq⟩ := exists_rawBits_of_computableInPolyTime hEnc.computable_tail
  let init : HWList M × ℕ → List Bool := fun p ↦ encodeListToBits (e p.1)
  let step : ((HWList M × ℕ) × ℕ) × List Bool → List Bool := tailRaw ∘ Prod.snd
  have hinv : ∀ (p : HWList M × ℕ) (j : ℕ),
      iterUnary step init p j = encodeListToBits (e (tailIter p.1 j)) := fun p j ↦ by
    induction j with
    | zero => rw [iterUnary_zero, tailIter_zero]
    | succ j ih =>
      rw [iterUnary_succ]; dsimp only [step, Function.comp_apply]; rw [ih, htailEq, tailIter_succ]
  have hlen_tail : ∀ (w : HWList M) (j : ℕ), (e (tailIter w j)).length ≤ (e w).length :=
    fun w j ↦ by
      induction j with | zero => simp | succ _ ih => rw [tailIter_succ]; exact (htail _).trans ih
  have hinit : ComputableInPolyTime (encodeProdList e unaryUnit) (id : List Bool → List Bool)
      init :=
    ((pfst.comp (computableInPolyTime_encode_id e)).comp
      computableInPolyTime_encodeListToBits).of_eq fun _ ↦ rfl
  have hiter := psnd.iterate_unary hinit (psnd.comp htailRaw)
    (Polynomial.C (finiteSymbolBitWidth Γ) * Polynomial.X) fun ⟨w, k⟩ j _ ↦ by
      rw [hinv (w, k) j, length_encodeListToBits, Nat.mul_comm]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, length_encodeProdList,
        length_unaryUnit]
      exact Nat.mul_le_mul_left _ ((hlen_tail w j).trans (Nat.le_add_right _ _))
  exact computableInPolyTime_of_encodeListToBits (hiter.of_eq fun ⟨w, k⟩ ↦ hinv (w, k) k)

private lemma filter_range_lt_eq (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter (fun i ↦ decide (i < k))).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < k) = false by simp; omega]; simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]

/-- Computing `HWList.arity` in unary is in polynomial time under non-expanding tail length. -/
theorem computableInPolyTime_arity {M Γ : Type} [Finite Γ]
    (e : HWList M → List Γ) (falseAtom : M) [hEnc : IsPolyHWListEncoding e falseAtom]
    (htail : ∀ u : HWList M, (e u.tail).length ≤ (e u).length) :
    ComputableInPolyTime e unaryUnit HWList.arity := by
  let _ := Fintype.ofFinite Γ
  have hP : ComputableInPolyTime (encodeProdList e unaryUnit) encodeBool
      (fun p : HWList M × ℕ ↦ p.1.isList && !(tailIter p.1 p.2).isNil) :=
    (pfst.comp hEnc.computable_isList).and
      ((computableInPolyTime_tailIter e falseAtom htail).comp hEnc.computable_isNil).not
  refine ((computableInPolyTime_length e).count_lt hP).of_eq fun w ↦ ?_
  cases w with
  | atom _ => simp
  | list ws =>
    have hle : ws.length ≤ (e (.list ws)).length := by
      simpa [HWList.arity_list] using arity_le_length_of_polyHW e falseAtom (.list ws)
    have hpred : (fun i ↦ (.list ws : HWList M).isList && !(tailIter (.list ws) i).isNil) =
        (fun i ↦ decide (i < ws.length)) := funext fun i ↦ by
      simp only [HWList.isList_list, Bool.true_and, tailIter_list, HWList.isNil_list]
      cases h : (ws.drop i).isEmpty <;> simp_all [List.isEmpty_iff, List.drop_eq_nil_iff]
    rw [hpred, HWList.arity_list]; exact filter_range_lt_eq _ _ hle

/-- Computing `HWList.children` under `encodeHWList e` is in polynomial time. -/
theorem computableInPolyTime_children {M Γ : Type} [Finite Γ]
    (e : HWList M → List Γ) (falseAtom : M) [hEnc : IsPolyHWListEncoding e falseAtom]
    (htail : ∀ u : HWList M, (e u.tail).length ≤ (e u).length) :
    ComputableInPolyTime e (encodeHWList e) HWList.children := by
  have hbound := computableInPolyTime_arity e falseAtom htail
  have helem : ComputableInPolyTime (encodeProdList e unaryUnit) (id : List Bool → List Bool)
      (fun p : HWList M × ℕ ↦
        encodeListToBits (e (HWList.headD (.atom falseAtom) (tailIter p.1 p.2)))) :=
    (((computableInPolyTime_tailIter e falseAtom htail).comp hEnc.computable_headD).comp
      (computableInPolyTime_encode_id e)).comp computableInPolyTime_encodeListToBits
  refine reencodeTarget ((hbound.build_bitChunks helem).comp encBitChunksId) fun w ↦ ?_
  dsimp only [Function.comp_apply]; rw [encodeHWList_def]; congr 1
  cases w with
  | atom _ => simp
  | list ws =>
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [HWList.children_list, List.length_map] at hi
    simp only [HWList.children_list, List.getElem_map, List.getElem_range]
    rw [headD_tailIter_list, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private lemma list_range_succ_eq (n : ℕ) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [List.range_succ, ih]
    rw [List.range_succ, List.map_append]; simp

/-- Mapping `List.flatMap HWList.children` under `encodeHWList e` is in polynomial time. -/
theorem computableInPolyTime_flatMap_children {M Γ : Type} [Finite Γ]
    (e : HWList M → List Γ) (falseAtom : M) [hEnc : IsPolyHWListEncoding e falseAtom]
    (htail : ∀ u : HWList M, (e u.tail).length ≤ (e u).length) :
    ComputableInPolyTime (encodeHWList e) (encodeHWList e)
      (fun ws ↦ ws.flatMap HWList.children) := by
  have hbound : ComputableInPolyTime (encodeHWList e) unaryUnit (fun ws : List (HWList M) ↦
      ws.length) :=
    ((hwListToBitChunks e).comp computableInPolyTime_bitChunks_length).of_eq fun ws ↦ by simp
  have helem : ComputableInPolyTime (encodeProdList (encodeHWList e) unaryUnit) encodeBitChunks
      (fun p : List (HWList M) × ℕ ↦
        (p.1.getD p.2 (.atom falseAtom)).children.map fun c ↦ encodeListToBits (e c)) := by
    rcases computableInPolyTime_iff.mp ((computableInPolyTime_encodeHWList_getD e falseAtom).comp
      (computableInPolyTime_children e falseAtom htail)) with ⟨Mc⟩
    exact computableInPolyTime_iff.mpr
      ⟨{ Mc with outputsFun := fun p ↦ by simpa [encodeHWList_def] using Mc.outputsFun p }⟩
  refine reencodeTarget ((hbound.build_flatMap_bitChunks helem).comp encBitChunksId) fun ws ↦ ?_
  dsimp only [Function.comp_apply]; rw [encodeHWList_def]; congr 1
  have hmap : (ws.flatMap HWList.children).map (fun c ↦ encodeListToBits (e c)) =
      ws.flatMap (fun u ↦ u.children.map fun c ↦ encodeListToBits (e c)) := by
    induction ws with | nil => rfl | cons _ _ ih => simp [ih]
  rw [hmap]; clear hmap
  induction ws with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.length_cons, list_range_succ_eq, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_map]
    simp only [List.getD_cons_zero, List.getD_cons_succ]; congr 1

/-! ### Section 2: Bottom-Up BFS Tree Linearization `postSubnodesOfDepth` -/

/-- Breadth-first traversal state `(front, acc)` of `w` at depth `d`. -/
def bfsLayerState {α : Type*} (w : HWList α) : ℕ → List (HWList α) × List (HWList α)
  | 0 => ([w], [w])
  | d + 1 =>
    let (front, acc) := bfsLayerState w d
    let front' := front.flatMap HWList.children
    (front', acc ++ front')

/-- Definitional unfolding of `bfsLayerState`. -/
lemma bfsLayerState_def {α : Type*} (w : HWList α) (d : ℕ) :
    bfsLayerState w d = match d with
      | 0 => ([w], [w])
      | d' + 1 => let (front, acc) := bfsLayerState w d'; (front.flatMap HWList.children,
          acc ++ front.flatMap HWList.children) := by cases d <;> rfl

@[simp, grind =] lemma bfsLayerState_zero {α : Type*} (w : HWList α) :
    bfsLayerState w 0 = ([w], [w]) := by rfl

@[simp, grind =] lemma bfsLayerState_succ {α : Type*} (w : HWList α) (d : ℕ) :
    bfsLayerState w (d + 1) =
      let (front, acc) := bfsLayerState w d
      let front' := front.flatMap HWList.children
      (front', acc ++ front') := by rfl

/-- Bottom-up BFS linearization of `w` up to depth `D`. -/
def postSubnodesOfDepth {α : Type*} (w : HWList α) (D : ℕ) : List (HWList α) :=
  (bfsLayerState w D).2.reverse

/-- Definitional unfolding of `postSubnodesOfDepth`. -/
lemma postSubnodesOfDepth_def {α : Type*} (w : HWList α) (D : ℕ) :
    postSubnodesOfDepth w D = (bfsLayerState w D).2.reverse := by rfl

@[simp, grind =] lemma postSubnodesOfDepth_zero {α : Type*} (w : HWList α) :
    postSubnodesOfDepth w 0 = [w] := by rfl

/-- Every node `u` in the depth-`d` frontier satisfies `u.rank + d ≤ w.rank`. -/
theorem rank_add_depth_le_of_mem_front {α : Type*} {w u : HWList α} {d : ℕ}
    (hu : u ∈ (bfsLayerState w d).1) : u.rank + d ≤ w.rank := by
  induction d generalizing u with
  | zero => simp only [bfsLayerState_zero, List.mem_singleton] at hu; subst hu; simp
  | succ d ih =>
    rw [bfsLayerState_succ] at hu; dsimp only at hu
    rcases List.mem_flatMap.mp hu with ⟨p, hp, hup⟩; have hp_rank := ih hp
    cases p with
    | atom _ => simp at hup
    | list ws => rw [HWList.children_list] at hup; have := HWList.rank_add_one_le_of_mem hup; omega

/-- Beyond depth `w.rank`, the BFS frontier is empty. -/
theorem front_eq_nil_of_rank_lt {α : Type*} (w : HWList α) {d : ℕ} (hd : w.rank < d) :
    (bfsLayerState w d).1 = [] := by
  rw [List.eq_nil_iff_forall_not_mem]; intro u hu
  have := rank_add_depth_le_of_mem_front hu; omega

/-- Every node in the depth-`w.rank` frontier has no children. -/
theorem children_eq_nil_of_mem_front_rank {α : Type*} {w u : HWList α}
    (hu : u ∈ (bfsLayerState w w.rank).1) : u.children = [] := by
  have hnil : (bfsLayerState w (w.rank + 1)).1 = [] :=
    front_eq_nil_of_rank_lt w (Nat.lt_succ_self _)
  rw [bfsLayerState_succ] at hnil; dsimp only at hnil
  exact (List.flatMap_eq_nil_iff.mp hnil) u hu

private lemma acc_head_eq {α : Type*} (w : HWList α) (d : ℕ) :
    ∃ xs, (bfsLayerState w d).2 = w :: xs := by
  induction d with
  | zero => exact ⟨[], rfl⟩
  | succ d ih =>
    rcases ih with ⟨xs, hxs⟩; rw [bfsLayerState_succ]; dsimp only; rw [hxs]
    exact ⟨xs ++ (bfsLayerState w d).1.flatMap HWList.children, rfl⟩

/-- `postSubnodesOfDepth w D` is always non-empty. -/
theorem postSubnodesOfDepth_ne_nil {α : Type*} (w : HWList α) (D : ℕ) :
    postSubnodesOfDepth w D ≠ [] := by
  rcases acc_head_eq w D with ⟨xs, hxs⟩
  rw [postSubnodesOfDepth_def, hxs, List.reverse_cons]
  exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)

/-- The last element of `postSubnodesOfDepth w D` is always `w`. -/
theorem postSubnodesOfDepth_getLast_eq {α : Type*} (w : HWList α) (D : ℕ) :
    (postSubnodesOfDepth w D).getLast (postSubnodesOfDepth_ne_nil w D) = w := by
  rcases acc_head_eq w D with ⟨xs, hxs⟩
  simp only [postSubnodesOfDepth_def, hxs, List.reverse_cons, List.getLast_append_singleton]

private lemma bfsLayerState_children_later {α : Type*} (w : HWList α) (d : ℕ) :
    (∃ prev, (bfsLayerState w d).2 = prev ++ (bfsLayerState w d).1) ∧
    (∀ p, (hp : p < (bfsLayerState w d).2.length) →
      p < (bfsLayerState w d).2.length - (bfsLayerState w d).1.length →
      ∀ c ∈ ((bfsLayerState w d).2)[p].children,
        ∃ q, ∃ (hq : q < (bfsLayerState w d).2.length),
          p < q ∧ ((bfsLayerState w d).2)[q] = c) := by
  induction d with
  | zero => exact ⟨⟨[], rfl⟩, fun p _ hp _ _ ↦ by simp at hp⟩
  | succ d ih =>
    rcases ih with ⟨⟨prev, hprev⟩, hlat⟩; rw [bfsLayerState_succ]; dsimp only
    set front := (bfsLayerState w d).1; set acc := (bfsLayerState w d).2
    set front' := front.flatMap HWList.children
    refine ⟨⟨acc, rfl⟩, fun p hp hlt c hc ↦ ?_⟩
    rw [List.length_append] at hlt
    have hlt' : p < acc.length := by omega
    rw [List.getElem_append_left hlt'] at hc
    by_cases hp_prev : p < acc.length - front.length
    · rcases hlat p hlt' hp_prev c hc with ⟨q, hq, hpq, hqc⟩
      exact ⟨q, by rw [List.length_append]; omega, hpq,
        by rw [List.getElem_append_left hq]; exact hqc⟩
    · have hlen_acc : acc.length = prev.length + front.length := by
        have := congrArg List.length hprev; rwa [List.length_append] at this
      have hlt_sub : p - prev.length < front.length := by omega
      have heq : acc[p]'hlt' = front[p - prev.length]'hlt_sub := by
        simp only [hprev]; rw [List.getElem_append_right (by omega)]
      have hc_front' : c ∈ front' :=
        List.mem_flatMap.mpr ⟨acc[p]'hlt', heq ▸ List.getElem_mem hlt_sub, hc⟩
      obtain ⟨r, hr, hrc⟩ := List.mem_iff_getElem.mp hc_front'
      have hq_len : acc.length + r < (acc ++ front').length := by rw [List.length_append]; omega
      refine ⟨acc.length + r, hq_len, by omega, ?_⟩
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left, hrc]

/-- Whenever `w.rank ≤ D`, every child `c` of any node at index `idx` in `postSubnodesOfDepth w D`
appears strictly earlier (`j < idx`) in `postSubnodesOfDepth w D`. -/
theorem postSubnodesOfDepth_children_earlier {α : Type*} {w : HWList α} {D : ℕ}
    (hD : w.rank ≤ D) {idx : ℕ} (hidx : idx < (postSubnodesOfDepth w D).length)
    {c : HWList α} (hc : c ∈ (postSubnodesOfDepth w D)[idx].children) :
    ∃ (j : ℕ) (hj : j < idx), (postSubnodesOfDepth w D)[j]'(hj.trans hidx) = c := by
  have hnil : (bfsLayerState w (D + 1)).1 = [] := front_eq_nil_of_rank_lt w (by omega)
  have hacc_eq : (bfsLayerState w (D + 1)).2 = (bfsLayerState w D).2 := by
    rw [bfsLayerState_succ]; dsimp only
    change (bfsLayerState w D).2 ++ (bfsLayerState w (D + 1)).1 = _; rw [hnil, List.append_nil]
  have hinv := (bfsLayerState_children_later w (D + 1)).2
  rw [hnil, hacc_eq, List.length_nil, Nat.sub_zero] at hinv
  set L := (bfsLayerState w D).2
  have hL_len : L.length = (postSubnodesOfDepth w D).length := by simp [postSubnodesOfDepth_def, L]
  let p := L.length - 1 - idx
  have hp : p < L.length := by omega
  have hrev_idx : (postSubnodesOfDepth w D)[idx] = L[p] := by
    simp only [postSubnodesOfDepth_def, List.getElem_reverse, L, p]
  rw [hrev_idx] at hc
  rcases hinv p hp hp c hc with ⟨q, hq, hpq, hqc⟩
  let j := L.length - 1 - q
  have hj_lt : j < idx := by dsimp only [p, j] at *; omega
  refine ⟨j, hj_lt, ?_⟩
  simp only [postSubnodesOfDepth_def, List.getElem_reverse]
  have hq_eq : L.length - 1 - j = q := by dsimp only [j]; omega
  simpa [L, hq_eq] using hqc

private lemma subnodeCount_conservation {α : Type*} (w : HWList α) (d : ℕ) :
    (bfsLayerState w d).2.length +
      ((bfsLayerState w d).1.map fun u ↦ u.subnodeCount - 1).sum = w.subnodeCount := by
  have hstep : ∀ fs : List (HWList α), (fs.flatMap HWList.children).length +
      ((fs.flatMap HWList.children).map fun c ↦ c.subnodeCount - 1).sum =
      (fs.map fun u ↦ u.subnodeCount - 1).sum := fun fs ↦ by
    induction fs with
    | nil => simp
    | cons u us ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons]
      have hu : u.children.length + (u.children.map fun c ↦ c.subnodeCount - 1).sum =
          u.subnodeCount - 1 := by
        cases u with
        | atom _ => simp
        | list ws =>
          rw [HWList.children_list, HWList.subnodeCount_list, Nat.add_sub_cancel_left]
          clear ih; induction ws with
          | nil => simp
          | cons c cs ihc =>
            have := HWList.one_le_subnodeCount c
            simp only [List.length_cons, List.map_cons, List.sum_cons] at ihc ⊢; omega
      omega
  induction d with
  | zero => have := HWList.one_le_subnodeCount w; simp; omega
  | succ d ih =>
    rw [bfsLayerState_succ]; dsimp only; rw [List.length_append]
    have := hstep (bfsLayerState w d).1; omega

/-- The length of `postSubnodesOfDepth w D` never exceeds `w.subnodeCount`. -/
theorem length_postSubnodesOfDepth_le_subnodeCount {α : Type*} (w : HWList α) (D : ℕ) :
    (postSubnodesOfDepth w D).length ≤ w.subnodeCount := by
  rw [postSubnodesOfDepth_def, List.length_reverse]
  have := subnodeCount_conservation w D; omega

/-- Under constructor overhead `1 + ∑ |e u| ≤ |e (.list ws)|`, `w.subnodeCount ≤ (e w).length`. -/
theorem subnodeCount_le_length_of_polyHW {M Γ : Type} [Finite Γ]
    (e : HWList M → List Γ) (falseAtom : M) [hEnc : IsPolyHWListEncoding e falseAtom]
    (hsum : ∀ ws : List (HWList M), 1 + (ws.map fun u ↦ (e u).length).sum ≤ (e (.list ws)).length)
    (w : HWList M) : w.subnodeCount ≤ (e w).length := by
  induction w using HWList.listInduction with
  | atom a => rw [HWList.subnodeCount_atom]; exact hEnc.one_le_length (.atom a)
  | list ws ih =>
    rw [HWList.subnodeCount_list]
    have h1 : (ws.map HWList.subnodeCount).sum ≤ (ws.map fun u ↦ (e u).length).sum := by
      induction ws with
      | nil => simp
      | cons u us ihus =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (ih u List.mem_cons_self)
          (ihus fun v hv ↦ ih v (List.mem_cons_of_mem u hv))
    exact (Nat.add_le_add_left h1 1).trans (hsum ws)

/-- The total encoding length of all nodes in the depth-`d` frontier is at most `(e w).length`. -/
theorem sum_front_length_le_of_polyHW {M Γ : Type} [Finite Γ]
    (e : HWList M → List Γ) (falseAtom : M) [hEnc : IsPolyHWListEncoding e falseAtom]
    (w : HWList M) (d : ℕ) :
    ((bfsLayerState w d).1.map fun u ↦ (e u).length).sum ≤ (e w).length := by
  have hstep : ∀ fs : List (HWList M), ((fs.flatMap HWList.children).map fun c ↦ (e c).length).sum ≤
      (fs.map fun u ↦ (e u).length).sum := fun fs ↦ by
    induction fs with
    | nil => simp
    | cons u us ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      have hu : (u.children.map fun c ↦ (e c).length).sum ≤ (e u).length := by
        cases u with
        | atom _ => simp
        | list ws => rw [HWList.children_list]; exact hEnc.sum_children_length_le ws
      exact Nat.add_le_add hu ih
  induction d with
  | zero => simp
  | succ d ih => rw [bfsLayerState_succ]; dsimp only; exact (hstep _).trans ih

/-- Every node in the depth-`d` frontier has encoding length at most `(e w).length`. -/
theorem mem_front_length_le_of_polyHW {M Γ : Type} [Finite Γ]
    (e : HWList M → List Γ) (falseAtom : M) [hEnc : IsPolyHWListEncoding e falseAtom]
    {w u : HWList M} {d : ℕ} (hu : u ∈ (bfsLayerState w d).1) :
    (e u).length ≤ (e w).length := by
  have hsum := sum_front_length_le_of_polyHW e falseAtom w d
  generalize (bfsLayerState w d).1 = xs at hu hsum
  induction xs with
  | nil => cases hu
  | cons v vs ih =>
    rcases List.mem_cons.mp hu with rfl | hmem
    · simp at hsum; omega
    · simp only [List.map_cons, List.sum_cons] at hsum; exact ih hmem (by omega)

/-- Every node in `(bfsLayerState w d).2` has encoding length at most `(e w).length`. -/
theorem mem_acc_length_le_of_polyHW {M Γ : Type} [Finite Γ]
    (e : HWList M → List Γ) (falseAtom : M) [hEnc : IsPolyHWListEncoding e falseAtom]
    {w u : HWList M} {d : ℕ} (hu : u ∈ (bfsLayerState w d).2) :
    (e u).length ≤ (e w).length := by
  induction d with
  | zero => simp only [bfsLayerState_zero, List.mem_singleton] at hu; subst hu; exact le_rfl
  | succ d ih =>
    rw [bfsLayerState_succ] at hu; dsimp only at hu
    rcases List.mem_append.mp hu with hacc | hfront
    · exact ih hacc
    · exact mem_front_length_le_of_polyHW e falseAtom (d := d + 1)
        (by rw [bfsLayerState_succ]; exact hfront)

/-- Every node in `postSubnodesOfDepth w D` has encoding length at most `(e w).length`. -/
theorem mem_postSubnodesOfDepth_length_le {M Γ : Type} [Finite Γ]
    (e : HWList M → List Γ) (falseAtom : M) [hEnc : IsPolyHWListEncoding e falseAtom]
    {w u : HWList M} {D : ℕ} (hu : u ∈ postSubnodesOfDepth w D) :
    (e u).length ≤ (e w).length :=
  mem_acc_length_le_of_polyHW e falseAtom (List.mem_reverse.mp hu)

/-- Bottom-up BFS tree linearization `w ↦ postSubnodesOfDepth w (e w).length` is computable in
polynomial time. -/
theorem computableInPolyTime_postSubnodes {M Γ : Type} [Finite Γ]
    (e : HWList M → List Γ) (falseAtom : M) [hEnc : IsPolyHWListEncoding e falseAtom]
    (hsum : ∀ ws : List (HWList M), 1 + (ws.map fun u ↦ (e u).length).sum ≤ (e (.list ws)).length)
    (htail : ∀ u : HWList M, (e u.tail).length ≤ (e u).length) :
    ComputableInPolyTime e (encodeHWList e) (fun w ↦ postSubnodesOfDepth w (e w).length) := by
  let _ := Fintype.ofFinite Γ
  obtain ⟨flatRaw, hflatRaw, hflatEq⟩ := exists_raw_of_computableInPolyTime
    (computableInPolyTime_flatMap_children e falseAtom htail)
  obtain ⟨revRaw, hrevRaw, hrevEq⟩ := exists_raw_of_computableInPolyTime
    computableInPolyTime_bitChunks_reverse
  let stepChunks : List (List Bool) → List (List Bool) := fun xs ↦
    let front' := flatRaw (xs.getD 0 []); [front', xs.getD 1 [] ++ front']
  have hstepChunks : ComputableInPolyTime encodeBitChunks encodeBitChunks stepChunks := by
    have hg0 : ComputableInPolyTime encodeBitChunks (id : List Bool → List Bool)
        (fun xs : List (List Bool) ↦ xs.getD 0 []) :=
      ((computableInPolyTime_id encodeBitChunks).prodMk (pconst 0)).comp
        computableInPolyTime_bitChunks_getD
    have hg1 : ComputableInPolyTime encodeBitChunks (id : List Bool → List Bool)
        (fun xs : List (List Bool) ↦ xs.getD 1 []) :=
      ((computableInPolyTime_id encodeBitChunks).prodMk (pconst 1)).comp
        computableInPolyTime_bitChunks_getD
    have hf' := hg0.comp hflatRaw
    exact (hf'.prodMk ((((hg1.prodMk hf').comp computableInPolyTime_list_append).prodMk
      (pconst [])).comp computableInPolyTime_bitChunks_cons)).comp
        computableInPolyTime_bitChunks_cons
  obtain ⟨stepRaw, hstepRaw, hstepEq⟩ := exists_raw_of_computableInPolyTime hstepChunks
  obtain ⟨get1Raw, hget1Raw, hget1Eq⟩ := exists_raw_of_computableInPolyTime
    (((computableInPolyTime_id encodeBitChunks).prodMk (pconst 1)).comp
      computableInPolyTime_bitChunks_getD)
  let init : HWList M → List Bool :=
    fun w ↦ encodeBitChunks [encodeHWList e [w], encodeHWList e [w]]
  have hinit : ComputableInPolyTime e (id : List Bool → List Bool) init := by
    have hsing : ComputableInPolyTime e (id : List Bool → List Bool)
        (fun w : HWList M ↦ encodeHWList e [w]) :=
      ((((((computableInPolyTime_encode_id e).comp computableInPolyTime_encodeListToBits).prodMk
        (pconst [])).comp computableInPolyTime_bitChunks_cons).comp encBitChunksId).of_eq fun w ↦ by
        dsimp only [Function.comp_apply]; rw [encodeHWList_def, List.map_cons, List.map_nil])
    exact (((hsing.prodMk ((hsing.prodMk (pconst [])).comp
      computableInPolyTime_bitChunks_cons)).comp computableInPolyTime_bitChunks_cons).comp
      encBitChunksId).of_eq fun _ ↦ rfl
  let step : (HWList M × ℕ) × List Bool → List Bool := stepRaw ∘ Prod.snd
  have hinv : ∀ (w : HWList M) (d : ℕ), iterUnary step init w d =
      encodeBitChunks
        [encodeHWList e (bfsLayerState w d).1, encodeHWList e (bfsLayerState w d).2] :=
    fun w d ↦ by
      induction d with
      | zero => rw [iterUnary_zero, bfsLayerState_zero]
      | succ d ih =>
        rw [iterUnary_succ]; dsimp only [step, Function.comp_apply]; rw [ih, hstepEq]
        dsimp only [stepChunks]; simp only [List.getD_cons_zero, List.getD_cons_succ, hflatEq,
          bfsLayerState_succ]
        congr 2; congr 1
        rw [encodeHWList_def, encodeHWList_def, encodeHWList_def, List.map_append,
          encodeBitChunks_append]
  have hlen_sum_le : ∀ ws : List (HWList M), ws.length ≤ (ws.map fun u ↦ (e u).length).sum :=
    fun ws ↦ by induction ws with | nil => simp | cons u _ ih =>
      have := hEnc.one_le_length u
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have hsum_mul : ∀ (ws : List (HWList M)) (k : ℕ),
      (ws.map fun u ↦ (e u).length * k).sum = (ws.map fun u ↦ (e u).length).sum * k := fun ws k ↦ by
    induction ws with | nil => simp | cons _ _ ih => simp [ih, Nat.add_mul]
  let wBit := finiteSymbolBitWidth Γ
  let S : Polynomial ℕ :=
    Polynomial.C (4 * wBit) * Polynomial.X ^ 2 + Polynomial.C (4 * wBit + 8) * Polynomial.X +
      Polynomial.C 4
  have hboundS : ∀ (w : HWList M) (j : ℕ), j ≤ (e w).length →
      (iterUnary step init w j).length ≤ S.eval (e w).length := fun w j _ ↦ by
    rw [hinv w j, length_encodeBitChunks]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil]
    have hfront_sum := sum_front_length_le_of_polyHW e falseAtom w j
    have hfront_len : (bfsLayerState w j).1.length ≤ (e w).length :=
      (hlen_sum_le _).trans hfront_sum
    have hfront_bits : (encodeHWList e (bfsLayerState w j).1).length ≤
        2 * (e w).length * wBit + 2 * (e w).length := by
      rw [length_encodeHWList, hsum_mul]
      have : ((bfsLayerState w j).1.map fun u ↦ (e u).length).sum * wBit ≤ (e w).length * wBit :=
        Nat.mul_le_mul_right wBit hfront_sum
      nlinarith
    have hacc_len : (bfsLayerState w j).2.length ≤ (e w).length := by
      have h1 := length_postSubnodesOfDepth_le_subnodeCount w j
      rw [postSubnodesOfDepth_def, List.length_reverse] at h1
      exact h1.trans (subnodeCount_le_length_of_polyHW e falseAtom hsum w)
    have hacc_sum : ((bfsLayerState w j).2.map fun u ↦ (e u).length).sum ≤
        (bfsLayerState w j).2.length * (e w).length := by
      have hmem : ∀ u ∈ (bfsLayerState w j).2, (e u).length ≤ (e w).length :=
        fun _ hu ↦ mem_acc_length_le_of_polyHW e falseAtom hu
      generalize (bfsLayerState w j).2 = xs at hmem
      induction xs with | nil => simp | cons u _ ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
        rw [Nat.add_comm]
        exact Nat.add_le_add (ih fun v hv ↦ hmem v (List.mem_cons_of_mem u hv))
          (hmem u List.mem_cons_self)
    have hacc_bits : (encodeHWList e (bfsLayerState w j).2).length ≤
        2 * ((e w).length * (e w).length) * wBit + 2 * (e w).length := by
      rw [length_encodeHWList, hsum_mul]
      have h1 : ((bfsLayerState w j).2.map fun u ↦ (e u).length).sum ≤
          (e w).length * (e w).length := hacc_sum.trans (Nat.mul_le_mul_right _ hacc_len)
      have h2 : ((bfsLayerState w j).2.map fun u ↦ (e u).length).sum * wBit ≤
          (e w).length * (e w).length * wBit := Nat.mul_le_mul_right wBit h1
      nlinarith
    simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]; nlinarith
  have hiter := (computableInPolyTime_length e).iterate_unary hinit (psnd.comp hstepRaw) S hboundS
  refine reencodeTarget ((hiter.comp hget1Raw).comp hrevRaw) fun w ↦ ?_
  dsimp only [Function.comp_apply]; rw [hinv w (e w).length, hget1Eq]
  dsimp only [Function.comp_apply, id_eq]; rw [List.getD_cons_succ, List.getD_cons_zero]
  rw [encodeHWList_def, encodeHWList_def, hrevEq, ← List.map_reverse, postSubnodesOfDepth_def]

end Papers.arxiv_2407_02515
