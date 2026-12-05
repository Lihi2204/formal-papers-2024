module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2404_13486.MPCReplicate

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Constant-Round MPC Offline Rank Searching

This module implements deterministic constant-round MPC offline rank searching
(`\label{lem:tools_search}`, `main.tex:342-350`): given an array `A : Fin nA → K` and queries
`Q : Fin nQ → K` over any `[LinearOrder K]`, `mpcSearchProto` computes for every query `j` the
exact count `rankLt A (Q j) = |{i : Fin nA | A i < Q j}|` in `colSortRounds cs.length + 2 * L + 8`
rounds and `(L + 1) * B + 1 + 2 * b_sort` space per machine, while preserving the bounded-word
invariant `SearchMsgGood B L b_sort`.

## Main definitions

- `SearchKey`: lexicographic tie-breaking key `K ×ₗ (Bool ×ₗ Fin N)`.
- `rankLt`: exact count of strictly smaller entries in `A : Fin nA → K`.
- `SearchMsg`, `SearchMsgGood`, `mpcSearchProto`: deterministic offline rank-searching protocol.

## Main results

- `rankLt_eq_card_filter`: Finset cardinality characterization of `rankLt`.
- `searchKey_arr_lt_qry_iff`: tie-breaking equivalence placing equal-key queries before array items.
- `mpcSearchProto_correct_and_space`: exactness, space bound, and bounded-word invariant for
  offline rank searching (`\label{lem:tools_search}`).
-/

public section

namespace Papers.arxiv_2404_13486

section OfflineRankSearching

/-- Lexicographic key used for offline rank searching (`\label{lem:tools_search}`):
`(value, isArr, globalIndex)`, with `isArr = false` for queries and `isArr = true` for array
elements so equal values place queries strictly before array items. -/
abbrev SearchKey (K : Type*) (N : ℕ) := K ×ₗ (Bool ×ₗ Fin N)

/-- Offline rank query answer (`main.tex:342`): number of indices `i : Fin nA` with `A i < q`. -/
def rankLt {K : Type*} [LinearOrder K] {nA : ℕ} (A : Fin nA → K) (q : K) : ℕ :=
  ((List.finRange nA).filter fun i ↦ decide (A i < q)).length

/-- Finset cardinality characterization of `rankLt`. -/
theorem rankLt_eq_card_filter {K : Type*} [LinearOrder K] {nA : ℕ} (A : Fin nA → K) (q : K) :
    rankLt A q = (Finset.univ.filter fun i : Fin nA ↦ A i < q).card := by
  unfold rankLt
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange nA).filter _)]
  congr 1; ext i; simp

/-- Key tie-breaking property: an array key `(a, true, i)` precedes a query key `(q, false, j)`
iff `a < q` strictly. -/
theorem searchKey_arr_lt_qry_iff {K : Type*} [LinearOrder K] {N : ℕ} (a q : K) (i j : Fin N) :
    (toLex (a, toLex (true, i)) : SearchKey K N) < toLex (q, toLex (false, j)) ↔ a < q := by
  rw [Prod.Lex.lt_iff]
  constructor
  · rintro (h | ⟨_, h2⟩)
    · exact h
    · rw [Prod.Lex.lt_iff] at h2
      rcases h2 with h2 | ⟨h2, _⟩
      · exact False.elim (not_lt_of_ge (by decide : false ≤ true) h2)
      · exact Bool.noConfusion h2
  · exact Or.inl

/-- Message type for `mpcSearchProto` (`\label{lem:tools_search}`), parametrized by index bound
`NIdx = cs.prod * b` and modulus `M = cs.prod * b_sort + 1`. -/
inductive SearchMsg (K : Type*) (NIdx M : ℕ) where
  /-- Input array element `A i`. -/
  | inArr (a : K)
  /-- Input query element `Q j`. -/
  | inQry (q : K)
  /-- ColumnSort channel message `(offset, WithTop (SearchKey K NIdx))`. -/
  | sort (p : ℕ × WithTop (SearchKey K NIdx))
  /-- Prefix-sum scan channel message over `Fin M`. -/
  | scan (m : TreeMsg (Fin M) ⊕ Fin M × Fin M)
  /-- Item metadata `(isArr, globalIndex)` retained across the prefix-sum scan. -/
  | tag (isArr : Bool) (idx : Fin NIdx)
  /-- Routed query answer `(localOffset, rank)` sent back to query owner machine. -/
  | routed (off : ℕ) (rank : Fin M)
  /-- Final output rank `rankLt A (Q j)`. -/
  | outRank (rank : Fin M)

/-- Bounded-integer message predicate on `SearchMsg K NIdx M`. -/
def SearchMsgGood {K : Type*} (B L b_sort : ℕ) {NIdx M : ℕ} : SearchMsg K NIdx M → Prop
  | SearchMsg.inArr _ => True
  | SearchMsg.inQry _ => True
  | SearchMsg.sort p => p.1 < b_sort
  | SearchMsg.scan (Sum.inl t) => TreeMsgGood B L t
  | SearchMsg.scan (Sum.inr _) => True
  | SearchMsg.tag _ _ => True
  | SearchMsg.routed off _ => off < b_sort
  | SearchMsg.outRank _ => True

/-- Characterization of `SearchMsgGood` on `sort` messages. -/
theorem searchMsgGood_sort {K : Type*} {B L b_sort NIdx M : ℕ}
    (p : ℕ × WithTop (SearchKey K NIdx)) :
    SearchMsgGood B L b_sort (SearchMsg.sort (M := M) p) ↔ p.1 < b_sort := by rfl

/-- Characterization of `SearchMsgGood` on tree-scan channel messages. -/
theorem searchMsgGood_scan_inl {K : Type*} {B L b_sort NIdx M : ℕ} (t : TreeMsg (Fin M)) :
    SearchMsgGood B L b_sort (SearchMsg.scan (K := K) (NIdx := NIdx) (Sum.inl t)) ↔
      TreeMsgGood B L t := by rfl

/-- Characterization of `SearchMsgGood` on routed answer messages. -/
theorem searchMsgGood_routed {K : Type*} {B L b_sort NIdx M : ℕ} (off : ℕ) (r : Fin M) :
    SearchMsgGood B L b_sort (SearchMsg.routed (K := K) (NIdx := NIdx) off r) ↔
      off < b_sort := by rfl

/-- `SearchMsgGood` always holds on `outRank` output messages. -/
theorem searchMsgGood_outRank {K : Type*} {B L b_sort NIdx M : ℕ} (r : Fin M) :
    SearchMsgGood B L b_sort (SearchMsg.outRank (K := K) (NIdx := NIdx) r) := by trivial

private def searchSortPi {K : Type*} {NIdx M : ℕ} :
    SearchMsg K NIdx M → Option (ℕ × WithTop (SearchKey K NIdx))
  | SearchMsg.sort p => some p
  | _ => none

private def searchScanIota {K : Type*} {NIdx M : ℕ} :
    ((TreeMsg (Fin M) ⊕ Fin M × Fin M) ⊕ (Bool × Fin NIdx)) → SearchMsg K NIdx M
  | Sum.inl m => SearchMsg.scan m
  | Sum.inr p => SearchMsg.tag p.1 p.2

private def searchScanPi {K : Type*} {NIdx M : ℕ} :
    SearchMsg K NIdx M → Option ((TreeMsg (Fin M) ⊕ Fin M × Fin M) ⊕ (Bool × Fin NIdx))
  | SearchMsg.scan m => some (Sum.inl m)
  | SearchMsg.tag b i => some (Sum.inr (b, i))
  | _ => none

private lemma list_prod_pos_search (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) : 0 < cs.prod := by
  induction cs with
  | nil => simp
  | cons c t ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hcs1 c List.mem_cons_self) (ih fun x hx ↦ hcs1 x (List.mem_cons_of_mem c hx))

private def clampSearchMachine (m : ℕ) (hm : 0 < m) (idx : ℕ) : Fin m :=
  ⟨min idx (m - 1), by omega⟩

private def getSearchArr {K : Type*} {NIdx M : ℕ} : SearchMsg K NIdx M → Option K
  | SearchMsg.inArr a => some a
  | _ => none

private def getSearchQry {K : Type*} {NIdx M : ℕ} : SearchMsg K NIdx M → Option K
  | SearchMsg.inQry q => some q
  | _ => none

private def getSearchSort {K : Type*} {NIdx M : ℕ} : SearchMsg K NIdx M → Option (SearchKey K NIdx)
  | SearchMsg.sort (_, some k) => some k
  | _ => none

private def getSearchRank {K : Type*} {NIdx M : ℕ} : SearchMsg K NIdx M → Option (Fin M)
  | SearchMsg.scan (Sum.inr (_, r)) => some r
  | _ => none

private def getSearchTag {K : Type*} {NIdx M : ℕ} : SearchMsg K NIdx M → Option (Bool × Fin NIdx)
  | SearchMsg.tag isArr idx => some (isArr, idx)
  | _ => none

private def getSearchRouted {K : Type*} {NIdx M : ℕ} : SearchMsg K NIdx M → Option (ℕ × Fin M)
  | SearchMsg.routed off r => some (off, r)
  | _ => none

private def searchStage1 (K : Type*) (cs : List ℕ) (b b_sort : ℕ) :
    MPCProtocol cs.prod (SearchMsg K (cs.prod * b) (cs.prod * b_sort + 1)) :=
  let NIdx := cs.prod * b
  MPCProtocol.localStep fun u mem ↦
    let arrs : List K := mem.filterMap getSearchArr
    let qrys : List K := mem.filterMap getSearchQry
    (arrs.zipIdx.filterMap fun p ↦
      if hlt : u.val * b + p.2 < NIdx then
        some (SearchMsg.sort (0, WithTop.some (toLex (p.1, toLex (true, ⟨u.val * b + p.2, hlt⟩)))))
      else none) ++
    (qrys.zipIdx.filterMap fun p ↦
      if hlt : u.val * b + p.2 < NIdx then
        some (SearchMsg.sort (0, WithTop.some (toLex (p.1, toLex (false, ⟨u.val * b + p.2, hlt⟩)))))
      else none)

private def searchStage3 (K : Type*) (cs : List ℕ) (b b_sort : ℕ) :
    MPCProtocol cs.prod (SearchMsg K (cs.prod * b) (cs.prod * b_sort + 1)) :=
  let M := cs.prod * b_sort + 1
  let hM : 0 < M := Nat.succ_pos _
  let zeroM : Fin M := ⟨0, hM⟩
  let oneM : Fin M := ⟨1 % M, Nat.mod_lt _ hM⟩
  MPCProtocol.localStep fun _ mem ↦
    let items : List (SearchKey K (cs.prod * b)) := mem.filterMap getSearchSort
    (items.map fun k ↦
      SearchMsg.scan (Sum.inr (if (ofLex (ofLex k).2).1 then oneM else zeroM, zeroM))) ++
    (items.map fun k ↦ SearchMsg.tag (ofLex (ofLex k).2).1 (ofLex (ofLex k).2).2)

private def searchRouteFn (K : Type*) (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) (b b_sort : ℕ) :
    Fin cs.prod → List (SearchMsg K (cs.prod * b) (cs.prod * b_sort + 1)) →
      List (Fin cs.prod × SearchMsg K (cs.prod * b) (cs.prod * b_sort + 1)) :=
  have hm_pos : 0 < cs.prod := list_prod_pos_search cs hcs1
  fun _ mem ↦
    let ranks := mem.filterMap getSearchRank
    let tags := mem.filterMap getSearchTag
    (tags.zip ranks).filterMap fun q ↦
      if q.1.1 = false then
        some (clampSearchMachine cs.prod hm_pos (q.1.2.val / b),
          SearchMsg.routed (q.1.2.val % b) q.2)
      else none

private def searchStage6 (K : Type*) (cs : List ℕ) (b b_sort : ℕ) :
    MPCProtocol cs.prod (SearchMsg K (cs.prod * b) (cs.prod * b_sort + 1)) :=
  MPCProtocol.localStep fun _ mem ↦
    (sortByKey (mem.filterMap getSearchRouted)).map fun p ↦ SearchMsg.outRank p.2

/-- Deterministic constant-round MPC protocol for offline rank searching
(`\label{lem:tools_search}`, `main.tex:344-350`): given `distArray b A` (`inArr`) and
`distArray b Q` (`inQry`) across `m = cs.prod` machines (`2 * b ≤ b_sort`), outputs
`distArray b (fun j ↦ rankLt A (Q j))` (`outRank`) in `colSortRounds cs.length + 2 * L + 8` rounds
and `(L + 1) * B + 1 + 2 * b_sort` space per machine. -/
def mpcSearchProto {K : Type*} [LinearOrder K] (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c)
    (B L b b_sort : ℕ) :
    MPCProtocol cs.prod (SearchMsg K (cs.prod * b) (cs.prod * b_sort + 1)) :=
  let NIdx := cs.prod * b
  let M := cs.prod * b_sort + 1
  let hM : 0 < M := Nat.succ_pos _
  let zeroM : Fin M := ⟨0, hM⟩
  (searchStage1 K cs b b_sort).seq 1 <|
  ((mpcSortArrayProto (α := SearchKey K NIdx) b_sort cs hcs1).embed
    SearchMsg.sort searchSortPi).seq (colSortRounds cs.length + 2) <|
  (searchStage3 K cs b b_sort).seq 1 <|
  (((mpcPrefixScanExclProto cs.prod B L (addMod M hM) zeroM).liftLeft
      (B := Bool × Fin NIdx)).embed
    searchScanIota searchScanPi).seq (2 * L + 2) <|
  (MPCProtocol.route (searchRouteFn K cs hcs1 b b_sort)).seq 1 <|
  searchStage6 K cs b b_sort

private lemma filterMap_searchScanIota_ranks {K : Type*} {NIdx M : ℕ}
    (l : List ((TreeMsg (Fin M) ⊕ Fin M × Fin M) ⊕ (Bool × Fin NIdx))) :
    ((l.map (searchScanIota (K := K))).filterMap getSearchRank) =
    (leftItems l).filterMap fun s ↦
      match s with | Sum.inr (_, r) => some r | Sum.inl _ => none := by
  induction l with
  | nil => simp
  | cons x t ih =>
    cases x with
    | inl a =>
      cases a with
      | inl _ =>
        simp only [List.map_cons, searchScanIota, List.filterMap_cons, getSearchRank,
          leftItems_cons_inl]
        exact ih
      | inr p =>
        simp only [List.map_cons, searchScanIota, List.filterMap_cons, getSearchRank,
          leftItems_cons_inl, ih]
    | inr p =>
      simp only [List.map_cons, searchScanIota, List.filterMap_cons, getSearchRank,
        leftItems_cons_inr]
      exact ih

private lemma filterMap_searchScanIota_tags {K : Type*} {NIdx M : ℕ}
    (l : List ((TreeMsg (Fin M) ⊕ Fin M × Fin M) ⊕ (Bool × Fin NIdx))) :
    ((l.map (searchScanIota (K := K))).filterMap getSearchTag) =
        rightItems l := by
  induction l with
  | nil => simp
  | cons x t ih =>
    cases x with
    | inl a =>
      simp only [List.map_cons, searchScanIota, List.filterMap_cons, getSearchTag,
        rightItems_cons_inl]
      exact ih
    | inr p =>
      simp only [List.map_cons, searchScanIota, List.filterMap_cons, getSearchTag,
        rightItems_cons_inr, ih]

private lemma perm_of_map_inj {α β : Type*}
    {f : α → β} (hf : Function.Injective f) {l₁ l₂ : List α}
    (h : (l₁.map f).Perm (l₂.map f)) : l₁.Perm l₂ := by
  classical
  rw [List.perm_iff_count] at h ⊢
  intro a
  have h1 := List.count_map_of_injective l₁ f hf a
  have h2 := List.count_map_of_injective l₂ f hf a
  have := h (f a)
  omega

private lemma sum_ite_one_zero_eq_filter_length {α : Type*} (p : α → Bool) (l : List α) :
    (l.map fun x ↦ if p x then 1 else 0).sum = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases p x <;> simp [ih]; omega

private lemma sorted_rank_of_perm {K : Type*} [LinearOrder K] {nA nQ NIdx : ℕ}
    (hnA : nA ≤ NIdx) (hnQ : nQ ≤ NIdx)
    (A : Fin nA → K) (Q : Fin nQ → K) (sorted : List (SearchKey K NIdx))
    (hperm : sorted.Perm
      (((List.finRange nA).map fun i ↦
          (toLex (A i, toLex (true, ⟨i.val, lt_of_lt_of_le i.isLt hnA⟩)) : SearchKey K NIdx)) ++
       ((List.finRange nQ).map fun j ↦
          (toLex (Q j, toLex (false, ⟨j.val, lt_of_lt_of_le j.isLt hnQ⟩)) : SearchKey K NIdx))))
    (hpw_le : sorted.Pairwise (· ≤ ·))
    (p : ℕ) (hp : p < sorted.length) (j : Fin nQ)
    (hget : sorted[p] =
      (toLex (Q j, toLex (false, ⟨j.val, lt_of_lt_of_le j.isLt hnQ⟩)) : SearchKey K NIdx)) :
    ((sorted.take p).map fun k ↦ if (ofLex (ofLex k).2).1 then 1 else 0).sum = rankLt A (Q j) := by
  let arrKeys := (List.finRange nA).map fun i ↦
    (toLex (A i, toLex (true, ⟨i.val, lt_of_lt_of_le i.isLt hnA⟩)) : SearchKey K NIdx)
  let qryKeys := (List.finRange nQ).map fun j' ↦
    (toLex (Q j', toLex (false, ⟨j'.val, lt_of_lt_of_le j'.isLt hnQ⟩)) : SearchKey K NIdx)
  have hnd_all : (arrKeys ++ qryKeys).Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact (List.nodup_finRange nA).map fun i₁ i₂ h ↦ by
        have := congrArg (fun k : SearchKey K NIdx ↦ (ofLex (ofLex k).2).2.val) h
        exact Fin.ext this
    · exact (List.nodup_finRange nQ).map fun j₁ j₂ h ↦ by
        have := congrArg (fun k : SearchKey K NIdx ↦ (ofLex (ofLex k).2).2.val) h
        exact Fin.ext this
    · intro x hx y hy hEq
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨j', _, rfl⟩
      have := congrArg (fun k : SearchKey K NIdx ↦ (ofLex (ofLex k).2).1) hEq
      exact Bool.noConfusion this
  have hnd_sorted : sorted.Nodup := hperm.nodup_iff.mpr hnd_all
  have hpw_lt : sorted.Pairwise (· < ·) :=
    List.Pairwise.imp₂ (fun _ _ hle hne ↦ lt_of_le_of_ne hle hne) hpw_le hnd_sorted
  rw [sum_ite_one_zero_eq_filter_length]
  have htake_filt : (sorted.take p).filter (fun k ↦ (ofLex (ofLex k).2).1) =
      sorted.filter (fun k ↦ (ofLex (ofLex k).2).1 && decide (k < sorted[p])) := by
    have hsplit : sorted.filter (fun k ↦ (ofLex (ofLex k).2).1 && decide (k < sorted[p])) =
        (sorted.take p).filter (fun k ↦ (ofLex (ofLex k).2).1 && decide (k < sorted[p])) ++
        (sorted.drop p).filter (fun k ↦ (ofLex (ofLex k).2).1 && decide (k < sorted[p])) := by
      rw [← List.filter_append, List.take_append_drop]
    rw [hsplit]
    have h1 : (sorted.take p).filter (fun k ↦ (ofLex (ofLex k).2).1 && decide (k < sorted[p])) =
        (sorted.take p).filter (fun k ↦ (ofLex (ofLex k).2).1) := by
      refine List.filter_congr fun x hx ↦ ?_
      rw [List.mem_iff_getElem] at hx; rcases hx with ⟨idx, hidx, hEq⟩
      simp only [List.length_take] at hidx; simp only [List.getElem_take] at hEq; subst hEq
      have hlt : sorted[idx] < sorted[p] :=
        List.pairwise_iff_getElem.mp hpw_lt idx p (by omega) hp (by omega)
      simp [hlt]
    have h2 : (sorted.drop p).filter (fun k ↦ (ofLex (ofLex k).2).1 && decide (k < sorted[p])) =
        [] := by
      rw [List.filter_eq_nil_iff]; intro x hx
      rw [List.mem_iff_getElem] at hx; rcases hx with ⟨idx, hidx, hEq⟩
      simp only [List.length_drop] at hidx; simp only [List.getElem_drop] at hEq; subst hEq
      have hle : sorted[p] ≤ sorted[p + idx] := by
        cases idx with
        | zero => simp
        | succ k =>
          exact le_of_lt (List.pairwise_iff_getElem.mp hpw_lt p (p + (k + 1)) hp (by omega)
            (by omega))
      simp [not_lt_of_ge hle]
    rw [h1, h2, List.append_nil]
  rw [htake_filt, (hperm.filter _).length_eq, hget, List.filter_append, List.length_append]
  have hqry_nil : qryKeys.filter
      (fun k ↦ (ofLex (ofLex k).2).1 &&
        decide (k < toLex (Q j, toLex (false, ⟨j.val, lt_of_lt_of_le j.isLt hnQ⟩)))) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx; rcases List.mem_map.mp hx with ⟨j', _, rfl⟩; simp
  rw [hqry_nil, List.length_nil, add_zero]
  dsimp only [arrKeys, rankLt]
  rw [List.filter_map, List.length_map]
  congr 1; refine List.filter_congr fun i _ ↦ ?_
  simp only [Function.comp_apply, ofLex_toLex, Bool.true_and, decide_eq_decide]
  exact searchKey_arr_lt_qry_iff (A i) (Q j) ⟨i.val, lt_of_lt_of_le i.isLt hnA⟩
    ⟨j.val, lt_of_lt_of_le j.isLt hnQ⟩

/-- **Correctness, space bound, and bounded-word invariant of `mpcSearchProto`**
(`\label{lem:tools_search}`, `main.tex:344-350`): given `A : Fin nA → K` and `Q : Fin nQ → K`
distributed across `cs.prod` machines with block size `b` (`nA, nQ ≤ cs.prod * b`,
`2 * b ≤ b_sort`), `mpcSearchProto` computes `distArray b (fun j ↦ rankLt A (Q j))` in
`colSortRounds cs.length + 2 * L + 8` rounds, space `(L + 1) * B + 1 + 2 * b_sort`, and preserves
`SearchMsgGood B L b_sort`. -/
theorem mpcSearchProto_correct_and_space {K : Type*} [LinearOrder K]
    {cs : List ℕ} {B L b b_sort nA nQ : ℕ}
    (hB : 0 < B) (hL : 1 ≤ L) (hb : 0 < b) (h2b_le : 2 * b ≤ b_sort) (h2bs : 2 ∣ b_sort)
    (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ b_sort) (hmL : cs.prod ≤ B ^ L)
    (hnA : nA ≤ cs.prod * b) (hnQ : nQ ≤ cs.prod * b)
    (A : Fin nA → K) (Q : Fin nQ → K) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let NIdx := cs.prod * b
    let M := cs.prod * b_sort + 1
    let init : Fin cs.prod → List (SearchMsg K NIdx M) := fun u ↦
      (distArray b A u).map SearchMsg.inArr ++ (distArray b Q u).map SearchMsg.inQry
    let R := colSortRounds cs.length + 2 * L + 8
    (∀ u : Fin cs.prod,
      (mpcSearchProto cs hcs1 B L b b_sort).run init R u =
        (distArray b (fun j : Fin nQ ↦
          (⟨rankLt A (Q j), by
            have hle : rankLt A (Q j) ≤ nA := by
              unfold rankLt; exact le_trans (List.length_filter_le _ _) (by simp)
            have hmul : cs.prod * b ≤ cs.prod * b_sort := Nat.mul_le_mul_left cs.prod (by omega)
            omega⟩ : Fin M)) u).map SearchMsg.outRank) ∧
    (mpcSearchProto cs hcs1 B L b b_sort).RespectsSpace init R ((L + 1) * B + 1 + 2 * b_sort) ∧
    (mpcSearchProto cs hcs1 B L b b_sort).PreservesGood init R (SearchMsgGood B L b_sort) := by
  intro hcs1 NIdx M init R
  have hm_pos : 0 < cs.prod := list_prod_pos_search cs hcs1
  have hbs_pos : 0 < b_sort := by omega
  have hM : 0 < M := Nat.succ_pos _
  let zeroM : Fin M := ⟨0, hM⟩
  let oneM : Fin M := ⟨1 % M, Nat.mod_lt _ hM⟩
  have hpi_sort : ∀ p : ℕ × WithTop (SearchKey K NIdx),
      searchSortPi (K := K) (M := M) (SearchMsg.sort p) = some p := fun _ ↦ rfl
  have hpi_scan : ∀ z : (TreeMsg (Fin M) ⊕ Fin M × Fin M) ⊕ (Bool × Fin NIdx),
      searchScanPi (K := K) (searchScanIota (K := K) z) = some z := fun z ↦ by cases z <;> rfl
  -- Stage 1 output
  let xs1 : Fin cs.prod → List (SearchKey K NIdx) := fun u ↦
    ((distArray b A u).zipIdx.filterMap fun p ↦
      if hlt : u.val * b + p.2 < NIdx then
        some (toLex (p.1, toLex (true, ⟨u.val * b + p.2, hlt⟩)))
      else none) ++
    ((distArray b Q u).zipIdx.filterMap fun p ↦
      if hlt : u.val * b + p.2 < NIdx then
        some (toLex (p.1, toLex (false, ⟨u.val * b + p.2, hlt⟩)))
      else none)
  have hxs1_len : ∀ u, (xs1 u).length ≤ b_sort := fun u ↦ by
    dsimp only [xs1]; rw [List.length_append]
    have h1 : ((distArray (m := cs.prod) b A u).zipIdx.filterMap fun p ↦
        if hlt : u.val * b + p.2 < NIdx then
          some (toLex (p.1, toLex (true, (⟨u.val * b + p.2, hlt⟩ : Fin NIdx))) : SearchKey K NIdx)
        else none).length ≤ b :=
      le_trans (List.length_filterMap_le _ _)
        (by rw [List.length_zipIdx]; exact distArray_length_le (m := cs.prod) hb A u)
    have h2 : ((distArray (m := cs.prod) b Q u).zipIdx.filterMap fun p ↦
        if hlt : u.val * b + p.2 < NIdx then
          some (toLex (p.1, toLex (false, (⟨u.val * b + p.2, hlt⟩ : Fin NIdx))) : SearchKey K NIdx)
        else none).length ≤ b :=
      le_trans (List.length_filterMap_le _ _)
        (by rw [List.length_zipIdx]; exact distArray_length_le (m := cs.prod) hb Q u)
    omega
  have hfm_inArr : ∀ u : Fin cs.prod, (init u).filterMap getSearchArr = distArray b A u := by
    intro u; dsimp only [init]; rw [List.filterMap_append]
    have h1 : ((distArray (m := cs.prod) b A u).map
        (SearchMsg.inArr (NIdx := NIdx) (M := M))).filterMap getSearchArr = distArray b A u := by
      generalize distArray (m := cs.prod) b A u = L
      induction L with
      | nil => rfl
      | cons a t ih => simp only [List.map_cons, List.filterMap_cons, getSearchArr, ih]
    have h2 : ((distArray (m := cs.prod) b Q u).map
        (SearchMsg.inQry (NIdx := NIdx) (M := M))).filterMap getSearchArr = [] := by
      generalize distArray (m := cs.prod) b Q u = L
      induction L with
      | nil => rfl
      | cons a t ih => simp only [List.map_cons, List.filterMap_cons, getSearchArr]; exact ih
    rw [h1, h2, List.append_nil]
  have hfm_inQry : ∀ u : Fin cs.prod, (init u).filterMap getSearchQry = distArray b Q u := by
    intro u; dsimp only [init]; rw [List.filterMap_append]
    have h1 : ((distArray (m := cs.prod) b A u).map
        (SearchMsg.inArr (NIdx := NIdx) (M := M))).filterMap getSearchQry = [] := by
      generalize distArray (m := cs.prod) b A u = L
      induction L with
      | nil => rfl
      | cons a t ih => simp only [List.map_cons, List.filterMap_cons, getSearchQry]; exact ih
    have h2 : ((distArray (m := cs.prod) b Q u).map
        (SearchMsg.inQry (NIdx := NIdx) (M := M))).filterMap getSearchQry = distArray b Q u := by
      generalize distArray (m := cs.prod) b Q u = L
      induction L with
      | nil => rfl
      | cons a t ih => simp only [List.map_cons, List.filterMap_cons, getSearchQry, ih]
    rw [h1, h2, List.nil_append]
  have hS1_run : (searchStage1 K cs b b_sort).run init 1 =
      fun u ↦ ((xs1 u).map fun k ↦ (0, WithTop.some k)).map SearchMsg.sort := by
    funext u; rw [searchStage1, MPCProtocol.run_localStep]; dsimp only
    rw [hfm_inArr u, hfm_inQry u]
    simp only [xs1, List.map_append, List.map_filterMap]
    congr 1
    · refine List.filterMap_congr fun p _ ↦ ?_
      dsimp only [NIdx]; by_cases h : u.val * b + p.2 < cs.prod * b <;> simp [h]
    · refine List.filterMap_congr fun p _ ↦ ?_
      dsimp only [NIdx]; by_cases h : u.val * b + p.2 < cs.prod * b <;> simp [h]
  have hS1_sp :
      (searchStage1 K cs b b_sort).RespectsSpace init 1 ((L + 1) * B + 1 + 2 * b_sort) := by
    refine MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [init]; simp only [List.length_append, List.length_map]
        have h1 := distArray_length_le (m := cs.prod) hb A u
        have h2 := distArray_length_le (m := cs.prod) hb Q u; omega)
      (fun u ↦ by
        dsimp only; rw [hfm_inArr u, hfm_inQry u, List.length_append]
        have h1 : ((distArray (m := cs.prod) b A u).zipIdx.filterMap fun p ↦
            if hlt : u.val * b + p.2 < cs.prod * b then
              some (SearchMsg.sort (M := M) (0, WithTop.some
                (toLex (p.1, toLex (true, ⟨u.val * b + p.2, hlt⟩)))))
            else none).length ≤ b :=
          le_trans (List.length_filterMap_le _ _)
            (by rw [List.length_zipIdx]; exact distArray_length_le (m := cs.prod) hb A u)
        have h2 : ((distArray (m := cs.prod) b Q u).zipIdx.filterMap fun p ↦
            if hlt : u.val * b + p.2 < cs.prod * b then
              some (SearchMsg.sort (M := M) (0, WithTop.some
                (toLex (p.1, toLex (false, ⟨u.val * b + p.2, hlt⟩)))))
            else none).length ≤ b :=
          le_trans (List.length_filterMap_le _ _)
            (by rw [List.length_zipIdx]; exact distArray_length_le (m := cs.prod) hb Q u)
        omega)
  have hS1_pg : (searchStage1 K cs b b_sort).PreservesGood init 1 (SearchMsgGood B L b_sort) := by
    refine MPCProtocol.preservesGood_localStep _ _ _
      (fun u x hx ↦ by
        simp only [init, List.mem_append, List.mem_map] at hx
        rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
      (fun u x hx ↦ by
        dsimp only at hx; rw [List.mem_append] at hx
        rcases hx with h1 | h2
        · rcases List.mem_filterMap.mp h1 with ⟨p, _, hp⟩
          split_ifs at hp; simp only [Option.some.injEq] at hp; subst hp; exact hbs_pos
        · rcases List.mem_filterMap.mp h2 with ⟨p, _, hp⟩
          split_ifs at hp; simp only [Option.some.injEq] at hp; subst hp; exact hbs_pos)
  -- Stage 2: ColumnSort
  let flat := (List.finRange cs.prod).flatMap xs1
  let sorted := flat.mergeSort (fun x y ↦ decide (x ≤ y))
  let S2 := (mpcSortArrayProto (α := SearchKey K NIdx) b_sort cs hcs1).embed
    (SearchMsg.sort (M := M)) searchSortPi
  have hsort_cs := mpcSortArrayProto_correct_and_space hbs_pos h2bs cs hcs xs1 hxs1_len
  have hS2_run : S2.run (fun u ↦ ((xs1 u).map fun k ↦ (0, WithTop.some k)).map SearchMsg.sort)
      (colSortRounds cs.length + 2) =
      fun u ↦ ((distArray b_sort (fun i : Fin sorted.length ↦ sorted[i.val]) u).map
        fun k ↦ (0, WithTop.some k)).map SearchMsg.sort := by
    rw [MPCProtocol.run_embed SearchMsg.sort searchSortPi hpi_sort]
    funext u; rw [hsort_cs.1 u]
  have hS2_sp : S2.RespectsSpace
      (fun u ↦ ((xs1 u).map fun k ↦ (0, WithTop.some k)).map SearchMsg.sort)
      (colSortRounds cs.length + 2) ((L + 1) * B + 1 + 2 * b_sort) :=
    MPCProtocol.respectsSpace_mono
      (MPCProtocol.respectsSpace_embed SearchMsg.sort searchSortPi hpi_sort hsort_cs.2)
      (by omega)
  have hS2_pg : S2.PreservesGood
      (fun u ↦ ((xs1 u).map fun k ↦ (0, WithTop.some k)).map SearchMsg.sort)
      (colSortRounds cs.length + 2) (SearchMsgGood B L b_sort) :=
    MPCProtocol.preservesGood_embed SearchMsg.sort searchSortPi hpi_sort
      (mpcSortArrayProto_preservesGood hbs_pos h2bs cs hcs xs1 hxs1_len) (fun _ h ↦ h)
  -- Stage 3: prepare indicator + tags
  let sliceS : Fin cs.prod → List (SearchKey K NIdx) := fun u ↦
    distArray b_sort (fun i : Fin sorted.length ↦ sorted[i.val]) u
  let indNat : Fin cs.prod → List ℕ := fun u ↦
    (sliceS u).map fun k ↦ if (ofLex (ofLex k).2).1 then 1 else 0
  let indFin : Fin cs.prod → List (Fin M) := fun u ↦
    (indNat u).map fun x ↦ ⟨x % M, Nat.mod_lt _ hM⟩
  let tagU : Fin cs.prod → List (Bool × Fin NIdx) := fun u ↦
    (sliceS u).map fun k ↦ ((ofLex (ofLex k).2).1, (ofLex (ofLex k).2).2)
  let s3_pair : Fin cs.prod → List ((TreeMsg (Fin M) ⊕ Fin M × Fin M) ⊕ (Bool × Fin NIdx)) :=
    fun u ↦ ((indFin u).map fun x ↦ Sum.inl (Sum.inr (x, zeroM))) ++ ((tagU u).map Sum.inr)
  have hfm_sort : ∀ l : List (SearchKey K NIdx),
      ((l.map fun k ↦ (0, WithTop.some k)).map (SearchMsg.sort (M := M))).filterMap getSearchSort =
        l := fun l ↦ by
    induction l with
    | nil => rfl
    | cons k t ih => simp only [List.map_cons, List.filterMap_cons, getSearchSort, ih]
  have hS3_run : (searchStage3 K cs b b_sort).run
      (fun u ↦ ((sliceS u).map fun k ↦ (0, WithTop.some k)).map SearchMsg.sort) 1 =
      fun u ↦ (s3_pair u).map (searchScanIota (K := K)) := by
    funext u; rw [searchStage3, MPCProtocol.run_localStep]; dsimp only
    rw [hfm_sort]
    simp only [s3_pair, indFin, indNat, tagU, List.map_append, List.map_map]
    congr 1; refine List.map_congr_left fun k _ ↦ ?_
    simp only [Function.comp_apply, searchScanIota]
    cases (ofLex (ofLex k).2).1
    · simp [zeroM]
    · simp only [↓reduceIte]; rfl
  have hS3_sp : (searchStage3 K cs b b_sort).RespectsSpace
      (fun u ↦ ((sliceS u).map fun k ↦ (0, WithTop.some k)).map SearchMsg.sort) 1
      ((L + 1) * B + 1 + 2 * b_sort) := by
    refine MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        simp only [List.length_map, sliceS]
        have := distArray_length_le (m := cs.prod) hbs_pos
          (fun i : Fin sorted.length ↦ sorted[i.val]) u
        omega)
      (fun u ↦ by
        dsimp only; rw [hfm_sort]
        simp only [List.length_append, List.length_map, sliceS]
        have := distArray_length_le (m := cs.prod) hbs_pos
          (fun i : Fin sorted.length ↦ sorted[i.val]) u
        omega)
  have hS3_pg : (searchStage3 K cs b b_sort).PreservesGood
      (fun u ↦ ((sliceS u).map fun k ↦ (0, WithTop.some k)).map SearchMsg.sort) 1
      (SearchMsgGood B L b_sort) := by
    refine MPCProtocol.preservesGood_localStep _ _ _
      (fun u x hx ↦ by
        simp only [List.mem_map] at hx
        rcases hx with ⟨p, ⟨_, _, rfl⟩, rfl⟩; exact hbs_pos)
      (fun u x hx ↦ by
        dsimp only at hx; simp only [List.mem_append, List.mem_map] at hx
        rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
  -- Stage 4: modular exclusive prefix sum of indicators
  have hS4_left : (fun u ↦ leftItems (s3_pair u)) =
      fun u ↦ (indFin u).map fun x ↦ Sum.inr (x, zeroM) := by
    funext u; simp only [s3_pair, leftItems_append, leftItems_map_inr, List.append_nil]
    have haux : ∀ l : List (Fin M),
        leftItems (B := Bool × Fin NIdx) (l.map fun x ↦ Sum.inl (Sum.inr (x, zeroM))) =
          l.map fun x ↦ (Sum.inr (x, zeroM) : TreeMsg (Fin M) ⊕ Fin M × Fin M) := fun l ↦ by
      induction l with | nil => simp | cons x t ih => simp [ih]
    exact haux _
  have hS4_right : (fun u ↦ rightItems (s3_pair u)) = tagU := by
    funext u; simp only [s3_pair, rightItems_append, rightItems_map_inr]
    have haux : ∀ l : List (Fin M),
        rightItems (A := TreeMsg (Fin M) ⊕ Fin M × Fin M) (B := Bool × Fin NIdx)
          (l.map fun x ↦ Sum.inl (Sum.inr (x, zeroM))) = [] :=
      fun l ↦ by induction l with | nil => simp | cons x t ih => simpa using ih
    simp [haux]
  let S4_inner := (mpcPrefixScanExclProto cs.prod B L (addMod M hM) zeroM).liftLeft
    (B := Bool × Fin NIdx)
  let S4 := S4_inner.embed (searchScanIota (K := K)) (searchScanPi (K := K))
  let state4 := S4_inner.run s3_pair (2 * L + 2)
  have hS4_run : S4.run (fun u ↦ (s3_pair u).map (searchScanIota (K := K))) (2 * L + 2) =
      fun u ↦ (state4 u).map (searchScanIota (K := K)) :=
    MPCProtocol.run_embed (searchScanIota (K := K)) (searchScanPi (K := K)) hpi_scan
      S4_inner s3_pair (2 * L + 2)
  have hS4_sp : S4.RespectsSpace (fun u ↦ (s3_pair u).map (searchScanIota (K := K))) (2 * L + 2)
      ((L + 1) * B + 1 + 2 * b_sort) := by
    refine MPCProtocol.respectsSpace_embed (searchScanIota (K := K)) (searchScanPi (K := K))
      hpi_scan ?_
    have hsp := MPCProtocol.respectsSpace_liftLeft
      (P := mpcPrefixScanExclProto cs.prod B L (addMod M hM) zeroM)
      (init := s3_pair) (R := 2 * L + 2) (sA := (L + 1) * B + 1 + b_sort) (sB := b_sort)
      (by rw [hS4_left]; exact mpcPrefixScanExclProto_respectsSpace (addMod M hM) zeroM
            (addMod_assoc M hM) (addMod_zero_left M hM) (addMod_zero_right M hM) hB hmL indFin
            fun u ↦ by
              dsimp only [indFin, indNat]; simp only [List.length_map]
              exact distArray_length_le hbs_pos _ u)
      (by intro u; rw [congrFun hS4_right u]; dsimp only [tagU]; rw [List.length_map]
          exact distArray_length_le hbs_pos _ u)
    exact MPCProtocol.respectsSpace_mono hsp (by omega)
  have hS4_pg : S4.PreservesGood (fun u ↦ (s3_pair u).map (searchScanIota (K := K))) (2 * L + 2)
      (SearchMsgGood B L b_sort) :=
    MPCProtocol.preservesGood_embed (searchScanIota (K := K)) (searchScanPi (K := K)) hpi_scan
      (MPCProtocol.preservesGood_liftLeft
        (by
          rw [hS4_left]
          exact mpcPrefixScanExclProto_preservesGood (addMod M hM) zeroM hB indFin)
        (fun _ _ _ ↦ trivial))
      (fun z hz ↦ by
        cases z with
        | inl a => cases a with | inl t => exact hz | inr _ => trivial
        | inr _ => trivial)
  -- Relate flat to arrKeys ++ qryKeys
  let arrKeys := (List.finRange nA).map fun i ↦
    (toLex (A i, toLex (true, ⟨i.val, lt_of_lt_of_le i.isLt hnA⟩)) : SearchKey K NIdx)
  let qryKeys := (List.finRange nQ).map fun j ↦
    (toLex (Q j, toLex (false, ⟨j.val, lt_of_lt_of_le j.isLt hnQ⟩)) : SearchKey K NIdx)
  have hflat_perm : flat.Perm (arrKeys ++ qryKeys) := by
    have hsplit : flat.Perm
        (((List.finRange cs.prod).flatMap fun u ↦
            (distArray b A u).zipIdx.filterMap fun p ↦
              if hlt : u.val * b + p.2 < NIdx then
                some (toLex (p.1, toLex (true, ⟨u.val * b + p.2, hlt⟩)))
              else none) ++
         ((List.finRange cs.prod).flatMap fun u ↦
            (distArray b Q u).zipIdx.filterMap fun p ↦
              if hlt : u.val * b + p.2 < NIdx then
                some (toLex (p.1, toLex (false, ⟨u.val * b + p.2, hlt⟩)))
              else none)) := by
      dsimp only [flat, xs1]; generalize List.finRange cs.prod = L
      induction L with
      | nil => simp
      | cons u t ih =>
        simp only [List.flatMap_cons, List.append_assoc]
        refine List.Perm.append_left _ ?_
        refine (List.Perm.append_left _ ih).trans ?_
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
    have hA_eq : ((List.finRange cs.prod).flatMap fun u ↦
        (distArray b A u).zipIdx.filterMap fun p ↦
          if hlt : u.val * b + p.2 < NIdx then
            some (toLex (p.1, toLex (true, ⟨u.val * b + p.2, hlt⟩)))
          else none) = arrKeys := by
      have h1 : ∀ u : Fin cs.prod,
          ((distArray b A u).zipIdx.filterMap fun p ↦
            if hlt : u.val * b + p.2 < NIdx then
              some (toLex (p.1, toLex (true, ⟨u.val * b + p.2, hlt⟩)))
            else none) =
          distArray b (fun i : Fin nA ↦
            (toLex (A i, toLex (true, ⟨i.val,
              lt_of_lt_of_le i.isLt hnA⟩)) : SearchKey K NIdx)) u := by
        intro u; rw [distArray_zipIdx hb, distArray_eq_filterMap, List.filterMap_filterMap]
        refine List.filterMap_congr fun i _ ↦ ?_
        by_cases hdiv : i.val / b = u.val
        · have hdm : u.val * b + i.val % b = i.val := by rw [← hdiv]; exact Nat.div_add_mod' i.val b
          have hlt : u.val * b + i.val % b < NIdx := hdm.symm ▸ lt_of_lt_of_le i.isLt hnA
          simp only [hdiv, ↓reduceIte, Option.bind_some, hlt, ↓reduceDIte, Option.some.injEq]
          exact congrArg toLex (Prod.ext rfl (congrArg toLex (Prod.ext rfl (Fin.ext hdm))))
        · simp [hdiv]
      simp_rw [h1]; rw [distArray_flatMap_eq hb hnA, List.ofFn_eq_map]
    have hQ_eq : ((List.finRange cs.prod).flatMap fun u ↦
        (distArray b Q u).zipIdx.filterMap fun p ↦
          if hlt : u.val * b + p.2 < NIdx then
            some (toLex (p.1, toLex (false, ⟨u.val * b + p.2, hlt⟩)))
          else none) = qryKeys := by
      have h1 : ∀ u : Fin cs.prod,
          ((distArray b Q u).zipIdx.filterMap fun p ↦
            if hlt : u.val * b + p.2 < NIdx then
              some (toLex (p.1, toLex (false, ⟨u.val * b + p.2, hlt⟩)))
            else none) =
          distArray b (fun j : Fin nQ ↦
            (toLex (Q j, toLex (false, ⟨j.val,
              lt_of_lt_of_le j.isLt hnQ⟩)) : SearchKey K NIdx)) u := by
        intro u; rw [distArray_zipIdx hb, distArray_eq_filterMap, List.filterMap_filterMap]
        refine List.filterMap_congr fun j _ ↦ ?_
        by_cases hdiv : j.val / b = u.val
        · have hdm : u.val * b + j.val % b = j.val := by rw [← hdiv]; exact Nat.div_add_mod' j.val b
          have hlt : u.val * b + j.val % b < NIdx := hdm.symm ▸ lt_of_lt_of_le j.isLt hnQ
          simp only [hdiv, ↓reduceIte, Option.bind_some, hlt, ↓reduceDIte, Option.some.injEq]
          exact congrArg toLex (Prod.ext rfl (congrArg toLex (Prod.ext rfl (Fin.ext hdm))))
        · simp [hdiv]
      simp_rw [h1]; rw [distArray_flatMap_eq hb hnQ, List.ofFn_eq_map]
    rw [hA_eq, hQ_eq] at hsplit; exact hsplit
  have hsorted_perm : sorted.Perm (arrKeys ++ qryKeys) :=
    (List.mergeSort_perm flat _).trans hflat_perm
  have hsorted_pw : sorted.Pairwise (· ≤ ·) := by
    have hs : sorted.Pairwise (fun x y ↦ decide (x ≤ y) = true) :=
      List.pairwise_mergeSort (fun _ _ _ hab hbc ↦ by
        simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
        (fun a b' ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b') flat
    exact List.Pairwise.imp (fun h ↦ of_decide_eq_true h) hs
  have hsorted_len_le : sorted.length ≤ cs.prod * b_sort := by
    rw [hsorted_perm.length_eq, List.length_append]
    simp only [arrKeys, qryKeys, List.length_map, List.length_finRange]
    have hmul : 2 * (cs.prod * b) ≤ cs.prod * b_sort := by
      calc 2 * (cs.prod * b) = cs.prod * (2 * b) := by ring
        _ ≤ cs.prod * b_sort := Nat.mul_le_mul_left cs.prod h2b_le
    omega
  have hsliceS_flat : (List.finRange cs.prod).flatMap sliceS = sorted := by
    dsimp only [sliceS]; rw [distArray_flatMap_eq hbs_pos hsorted_len_le]
    apply List.ext_getElem <;> simp
  -- Modular scan equals exact ℕ scan because total indicators = nA ≤ cs.prod * b_sort < M
  let prevU : Fin cs.prod → ℕ := fun u ↦
    ((((List.finRange cs.prod).take u.val).flatMap indNat)).sum
  have hind_total_lt : (((List.finRange cs.prod).flatMap indNat)).sum < M := by
    have hsum_le : ((List.finRange cs.prod).flatMap indNat).sum ≤ sorted.length := by
      have h1 : (List.finRange cs.prod).flatMap indNat =
          sorted.map fun k ↦ if (ofLex (ofLex k).2).1 then 1 else 0 := by
        rw [← hsliceS_flat, List.map_flatMap]
      rw [h1, sum_ite_one_zero_eq_filter_length]; exact List.length_filter_le _ _
    omega
  have hprevU_add_lt : ∀ u : Fin cs.prod, prevU u + (indNat u).sum < M := by
    intro u
    have htake : (List.finRange cs.prod).take (u.val + 1) =
      (List.finRange cs.prod).take u.val ++ [u] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp)]; simp
    have hle : prevU u + (indNat u).sum ≤ ((List.finRange cs.prod).flatMap indNat).sum := by
      have h2 : List.finRange cs.prod =
          (List.finRange cs.prod).take (u.val + 1) ++ (List.finRange cs.prod).drop (u.val + 1) :=
        (List.take_append_drop _ _).symm
      dsimp only [prevU]; conv_rhs => rw [h2]
      rw [List.flatMap_append, List.sum_append, htake, List.flatMap_append, List.flatMap_singleton,
        List.sum_append]; omega
    omega
  have hrange_fin : ∀ u : Fin cs.prod,
      rangeProd (addMod M hM) zeroM (fun w ↦ (indFin w).foldl (addMod M hM) zeroM) 0 u.val =
        ⟨prevU u, by have := hprevU_add_lt u; omega⟩ := by
    intro u
    rw [rangeProd_eq_foldl_take (addMod M hM) zeroM (addMod_assoc M hM) (addMod_zero_left M hM)
      (addMod_zero_right M hM) indFin u.val (le_of_lt u.isLt)]
    apply Fin.ext
    have hflat_map : (((List.finRange cs.prod).take u.val).flatMap indFin) =
        (((List.finRange cs.prod).take u.val).flatMap indNat).map
          fun k ↦ (⟨k % M, Nat.mod_lt _ hM⟩ : Fin M) := by rw [List.map_flatMap]
    rw [hflat_map, foldl_addMod_val M hM 0 _ hM, zero_add,
      Nat.mod_eq_of_lt (by have := hprevU_add_lt u; dsimp only [prevU] at this; omega)]
  have hranks_u_val : ∀ u : Fin cs.prod,
      (((state4 u).map (searchScanIota (K := K))).filterMap getSearchRank).map Fin.val =
      (scanListExcl (· + ·) (prevU u) (indNat u)).map Prod.snd := by
    intro u
    rw [filterMap_searchScanIota_ranks,
      (MPCProtocol.run_liftLeft (mpcPrefixScanExclProto cs.prod B L (addMod M hM) zeroM) s3_pair
        (2 * L + 2) u).1, hS4_left,
      mpcPrefixScanExclProto_correct (addMod M hM) zeroM (addMod_assoc M hM) (addMod_zero_left M hM)
        (addMod_zero_right M hM) hB hL hmL indFin u, hrange_fin u]
    have hfm : ∀ l : List (Fin M × Fin M),
        ((l.map (Sum.inr (α := TreeMsg (Fin M)))).filterMap fun s ↦
          match s with | Sum.inr (_, r) => some r | Sum.inl _ => none) = l.map Prod.snd :=
            fun l ↦ by
      induction l with | nil => rfl | cons p t ih => simp [ih]
    rw [hfm, List.map_map]
    exact scanListExcl_addMod_map_snd M hM (prevU u) (indNat u) (hprevU_add_lt u)
  have htags_u : ∀ u : Fin cs.prod,
      ((state4 u).map (searchScanIota (K := K))).filterMap getSearchTag = tagU u :=
    fun u ↦ by
      rw [filterMap_searchScanIota_tags,
        (MPCProtocol.run_liftLeft (mpcPrefixScanExclProto cs.prod B L (addMod M hM) zeroM) s3_pair
          (2 * L + 2) u).2, congrFun hS4_right u]
  -- Stage 5: route query answers back to owner machines
  have hzip_flat :
      (List.finRange cs.prod).flatMap (fun u ↦
        (tagU u).zip ((scanListExcl (· + ·) (prevU u) (indNat u)).map Prod.snd)) =
      (sorted.map fun k ↦ ((ofLex (ofLex k).2).1, (ofLex (ofLex k).2).2)).zip
        ((scanListExcl (· + ·) 0 (sorted.map fun k ↦ if (ofLex (ofLex k).2).1 then 1 else 0)).map
          Prod.snd) := by
    have haux : ∀ k ≤ cs.prod,
        ((List.finRange cs.prod).take k).flatMap (fun u ↦
          (tagU u).zip ((scanListExcl (· + ·) (prevU u) (indNat u)).map Prod.snd)) =
        ((((List.finRange cs.prod).take k).flatMap sliceS).map
            fun key ↦ ((ofLex (ofLex key).2).1, (ofLex (ofLex key).2).2)).zip
          ((scanListExcl (· + ·) 0
            ((((List.finRange cs.prod).take k).flatMap sliceS).map
              fun key ↦ if (ofLex (ofLex key).2).1 then 1 else 0)).map Prod.snd) := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        have htake : (List.finRange cs.prod).take (k + 1) =
            (List.finRange cs.prod).take k ++ [⟨k, hk⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]; simp
        rw [htake, List.flatMap_append, List.flatMap_singleton, List.flatMap_append,
          List.flatMap_singleton, List.map_append, List.map_append, scanListExcl_append,
          List.map_append, List.zip_append (by simp [scanListExcl_length]), ih (by omega),
          foldl_add_eq_add_sum, zero_add]
        congr 1; dsimp only [prevU, indNat]; rw [← List.map_flatMap]
    have htake_all : (List.finRange cs.prod).take cs.prod = List.finRange cs.prod :=
      List.take_of_length_le (by simp)
    simpa only [htake_all, hsliceS_flat] using haux cs.prod le_rfl
  let state5 := (MPCProtocol.route (searchRouteFn K cs hcs1 b b_sort)).run
    (fun u ↦ (state4 u).map (searchScanIota (K := K))) 1
  let rankFin : Fin nQ → Fin M := fun j ↦ ⟨rankLt A (Q j), by
    have hle : rankLt A (Q j) ≤ nA := by
      unfold rankLt; exact le_trans (List.length_filter_le _ _) (by simp)
    have hmul : cs.prod * b ≤ cs.prod * b_sort := Nat.mul_le_mul_left cs.prod (by omega)
    omega⟩
  have hstate5_perm : ∀ v : Fin cs.prod,
      ((state5 v).filterMap getSearchRouted).Perm
        ((List.finRange nQ).filterMap fun j : Fin nQ ↦
          if j.val / b = v.val then some (j.val % b, rankFin j) else none) ∧
      (state5 v).length = ((state5 v).filterMap getSearchRouted).length := by
    intro v
    have hlen_eq : (state5 v).length = ((state5 v).filterMap getSearchRouted).length := by
      have hmem : ∀ x ∈ state5 v, ∃ off r, x = SearchMsg.routed off r := by
        intro x hx; dsimp only [state5] at hx
        rw [MPCProtocol.run_route, mem_deliver_iff] at hx
        rcases hx with ⟨u, hu⟩; dsimp only [searchRouteFn] at hu
        rcases List.mem_filterMap.mp hu with ⟨q, _, hq⟩
        split_ifs at hq; simp only [Option.some.injEq] at hq
        exact ⟨_, _, congrArg Prod.snd hq.symm⟩
      generalize state5 v = L at hmem ⊢
      induction L with
      | nil => rfl
      | cons x t ih =>
        rcases hmem x List.mem_cons_self with ⟨off, r, rfl⟩
        simp [getSearchRouted, ih fun y hy ↦ hmem y (List.mem_cons_of_mem _ hy)]
    refine ⟨?_, hlen_eq⟩
    let lhsList : List (ℕ × Fin M) := (state5 v).filterMap getSearchRouted
    let rhsList : List (ℕ × Fin M) :=
      (List.finRange nQ).filterMap fun j : Fin nQ ↦
        if j.val / b = v.val then some (j.val % b, rankFin j) else none
    have hval_perm : (lhsList.map fun p ↦ (p.1, p.2.val)).Perm
        (rhsList.map fun p ↦ (p.1, p.2.val)) := by
      have hlhs_val : lhsList.map (fun p ↦ (p.1, p.2.val)) =
          ((sorted.map fun k ↦ ((ofLex (ofLex k).2).1, (ofLex (ofLex k).2).2)).zip
            ((scanListExcl (· + ·) 0
              (sorted.map fun k ↦ if (ofLex (ofLex k).2).1 then 1 else 0)).map Prod.snd)).filterMap
            fun q ↦
              if q.1.1 = false ∧ min (q.1.2.val / b) (cs.prod - 1) = v.val then
                some (q.1.2.val % b, q.2)
              else none := by
        dsimp only [lhsList, state5]
        rw [MPCProtocol.run_route, deliver_eq_flatMap, List.filterMap_flatMap, List.map_flatMap]
        have hstep : ∀ u : Fin cs.prod,
            ((((searchRouteFn K cs hcs1 b b_sort u
                ((state4 u).map (searchScanIota (K := K)))).filterMap
                fun p ↦ if p.1 = v then some p.2 else none).filterMap getSearchRouted).map
                fun p ↦ (p.1, p.2.val)) =
            ((tagU u).zip ((scanListExcl (· + ·) (prevU u) (indNat u)).map Prod.snd)).filterMap
              fun q ↦
                if q.1.1 = false ∧ min (q.1.2.val / b) (cs.prod - 1) = v.val then
                  some (q.1.2.val % b, q.2)
                else none := by
          intro u; dsimp only [searchRouteFn]
          rw [htags_u, ← hranks_u_val u]
          generalize ((state4 u).map (searchScanIota (K := K))).filterMap getSearchRank = rs
          generalize tagU u = ts
          induction ts generalizing rs with
          | nil => simp
          | cons t tt ih =>
            cases rs with
            | nil => simp
            | cons r rt =>
              simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons]
              by_cases h1 : t.1 = false
              · simp only [h1, ↓reduceIte, true_and, List.filterMap_cons]
                by_cases h2 : min (t.2.val / b) (cs.prod - 1) = v.val
                · have hfin : clampSearchMachine cs.prod hm_pos (t.2.val / b) = v :=
                    Fin.ext h2
                  simp only [hfin, h2, ↓reduceIte, List.filterMap_cons, getSearchRouted,
                    List.map_cons, ih rt]
                · have hfin : clampSearchMachine cs.prod hm_pos (t.2.val / b) ≠ v :=
                    fun h ↦ h2 (congrArg Fin.val h)
                  simp only [hfin, h2, ↓reduceIte, ih rt]
              · have ht1 : t.1 = true := Bool.eq_true_of_not_eq_false h1
                simp only [ht1, Bool.true_eq_false, false_and, ↓reduceIte, ih rt]
        rw [List.flatMap_congr fun u _ ↦ hstep u, ← List.filterMap_flatMap, hzip_flat]
      rw [hlhs_val]
      have hlhs2 : ((sorted.map fun k ↦ ((ofLex (ofLex k).2).1, (ofLex (ofLex k).2).2)).zip
            ((scanListExcl (· + ·) 0
              (sorted.map fun k ↦ if (ofLex (ofLex k).2).1 then 1 else 0)).map Prod.snd)).filterMap
            (fun q ↦ if q.1.1 = false ∧ min (q.1.2.val / b) (cs.prod - 1) = v.val then
              some (q.1.2.val % b, q.2) else none) =
          sorted.filterMap fun k ↦
            if (ofLex (ofLex k).2).1 = false ∧
                min ((ofLex (ofLex k).2).2.val / b) (cs.prod - 1) = v.val then
              some ((ofLex (ofLex k).2).2.val % b, rankLt A (ofLex k).1)
            else none := by
        have hzip_fr :
            ((sorted.map fun k ↦ ((ofLex (ofLex k).2).1, (ofLex (ofLex k).2).2)).zip
              ((scanListExcl (· + ·) 0
                (sorted.map fun k ↦ if (ofLex (ofLex k).2).1 then 1 else 0)).map Prod.snd)) =
            (List.finRange sorted.length).map fun p : Fin sorted.length ↦
              (((ofLex (ofLex sorted[p.val]).2).1, (ofLex (ofLex sorted[p.val]).2).2),
               ((sorted.take p.val).map fun k ↦ if (ofLex (ofLex k).2).1 then 1 else 0).sum) := by
          apply List.ext_getElem
          · simp [scanListExcl_length]
          · intro idx _ h2
            simp only [List.length_map, List.length_finRange] at h2
            simp only [List.getElem_zip, List.getElem_map, List.getElem_finRange, Fin.val_cast]
            refine Prod.ext rfl ?_
            rw [scanListExcl_add_getElem 0 _ idx (by simp [h2]), zero_add, ← List.map_take]
        have hsr_fr : sorted = (List.finRange sorted.length).map fun p : Fin sorted.length ↦
            sorted[p.val] := by apply List.ext_getElem <;> simp
        rw [hzip_fr, List.filterMap_map]
        conv_rhs => rw [hsr_fr]
        rw [List.filterMap_map]
        refine List.filterMap_congr fun p _ ↦ ?_
        simp only [Function.comp_apply]
        by_cases hc : (ofLex (ofLex sorted[p.val]).2).1 = false ∧
            min ((ofLex (ofLex sorted[p.val]).2).2.val / b) (cs.prod - 1) = v.val
        · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
          have hmem : sorted[p.val] ∈ arrKeys ++ qryKeys :=
            hsorted_perm.subset (List.getElem_mem p.isLt)
          rcases List.mem_append.mp hmem with hA | hQ
          · rcases List.mem_map.mp hA with ⟨i, _, hi⟩
            have := congrArg (fun k : SearchKey K NIdx ↦ (ofLex (ofLex k).2).1) hi
            simp [hc.1] at this
          · rcases List.mem_map.mp hQ with ⟨j, _, hj⟩
            have hget : sorted[p.val] =
                toLex (Q j, toLex (false, ⟨j.val, lt_of_lt_of_le j.isLt hnQ⟩)) := hj.symm
            have hkey : (ofLex sorted[p.val]).1 = Q j := by rw [hget]; rfl
            rw [hkey]
            exact sorted_rank_of_perm hnA hnQ A Q sorted hsorted_perm hsorted_pw p.val p.isLt j hget
        · simp [hc]
      rw [hlhs2]
      refine (hsorted_perm.filterMap _).trans ?_
      rw [List.filterMap_append]
      have hA_nil : (arrKeys.filterMap fun k ↦
          if (ofLex (ofLex k).2).1 = false ∧
              min ((ofLex (ofLex k).2).2.val / b) (cs.prod - 1) = v.val then
            some ((ofLex (ofLex k).2).2.val % b, rankLt A (ofLex k).1)
          else none) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro x hx; rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; simp
      rw [hA_nil, List.nil_append]
      dsimp only [qryKeys, rhsList]; rw [List.filterMap_map, List.map_filterMap]
      refine List.Perm.of_eq (List.filterMap_congr fun j _ ↦ ?_)
      have hdiv_lt : j.val / b < cs.prod :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_le j.isLt (mul_comm cs.prod b ▸ hnQ))
      have hmin : min (j.val / b) (cs.prod - 1) = j.val / b := Nat.min_eq_left (by omega)
      simp only [Function.comp_apply, ofLex_toLex, true_and, hmin]
      by_cases hdiv : j.val / b = v.val <;> simp [hdiv, rankFin]
    exact perm_of_map_inj (f := fun p : ℕ × Fin M ↦ (p.1, p.2.val))
      (fun a c h ↦ by
        have h' := Prod.mk.inj h
        exact Prod.ext h'.1 (Fin.ext h'.2)) hval_perm
  have hS5_sp : (MPCProtocol.route (searchRouteFn K cs hcs1 b b_sort)).RespectsSpace
      (fun u ↦ (state4 u).map (searchScanIota (K := K))) 1 ((L + 1) * B + 1 + 2 * b_sort) := by
    refine MPCProtocol.respectsSpace_route _ _ _
      (fun u ↦ by
        have := ((MPCProtocol.respectsSpace_iff ..).mp hS4_sp).2.2 (2 * L + 2) le_rfl u
        rwa [hS4_run] at this)
      (fun u ↦ by
        dsimp only [searchRouteFn]; rw [htags_u]
        refine le_trans (List.length_filterMap_le _ _) ?_
        simp only [List.length_zip, tagU, List.length_map, sliceS]
        have := distArray_length_le (m := cs.prod) hbs_pos
          (fun i : Fin sorted.length ↦ sorted[i.val]) u
        omega)
      (fun v ↦ by
        rw [← MPCProtocol.run_route]
        have hlen5 : (state5 v).length = ((List.finRange nQ).filterMap fun j : Fin nQ ↦
            if j.val / b = v.val then some (j.val % b, rankFin j) else none).length := by
          rw [(hstate5_perm v).2, (hstate5_perm v).1.length_eq]
        change (state5 v).length ≤ _
        rw [hlen5]
        have hlen := distArray_length_le (m := cs.prod) hb rankFin v
        have hle : ((List.finRange nQ).filterMap fun j : Fin nQ ↦
            if j.val / b = v.val then some (j.val % b, rankFin j) else none).length =
            (distArray (m := cs.prod) b rankFin v).length := by
          rw [distArray_eq_filterMap]; generalize List.finRange nQ = L
          induction L with
          | nil => rfl
          | cons j t ih => simp only [List.filterMap_cons]; split_ifs <;> simp [ih]
        rw [hle]; omega)
  have hS5_pg : (MPCProtocol.route (searchRouteFn K cs hcs1 b b_sort)).PreservesGood
      (fun u ↦ (state4 u).map (searchScanIota (K := K))) 1 (SearchMsgGood B L b_sort) :=
    MPCProtocol.preservesGood_route _ _ _
      (fun u x hx ↦ MPCProtocol.preservesGood_run_mem hS4_pg le_rfl u (hS4_run.symm ▸ hx))
      (fun _ p hp ↦ by
        dsimp only [searchRouteFn] at hp; rcases List.mem_filterMap.mp hp with ⟨q, _, hq⟩
        split_ifs at hq; simp only [Option.some.injEq] at hq; subst hq
        exact lt_of_lt_of_le (Nat.mod_lt _ hb) (by omega))
  -- Assemble all 6 stages
  have hR_split : R = 1 + ((colSortRounds cs.length + 2) + (1 + ((2 * L + 2) + (1 + 1)))) := by
    dsimp only [R]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro u
    rw [hR_split, mpcSearchProto, MPCProtocol.run_seq, hS1_run, MPCProtocol.run_seq, hS2_run,
      MPCProtocol.run_seq, hS3_run, MPCProtocol.run_seq, hS4_run, MPCProtocol.run_seq,
      searchStage6, MPCProtocol.run_localStep]
    let tgt : List (ℕ × Fin M) := (List.finRange nQ).filterMap fun j : Fin nQ ↦
      if j.val / b = u.val then some (j.val % b, rankFin j) else none
    have hpw_tgt : tgt.Pairwise (fun a c ↦ a.1 < c.1) := by
      have haux : ∀ l : List (Fin nQ), l.Pairwise (· < ·) →
          (l.filterMap fun j : Fin nQ ↦
            if j.val / b = u.val then some (j.val % b, rankFin j) else none).Pairwise
            (fun a c ↦ a.1 < c.1) := by
        intro l hp; induction l with
        | nil => simp
        | cons j t iht =>
          rw [List.pairwise_cons] at hp; simp only [List.filterMap_cons]
          by_cases hdiv : j.val / b = u.val
          · simp only [hdiv, ↓reduceIte, List.pairwise_cons]
            refine ⟨fun y hy ↦ ?_, iht hp.2⟩
            rcases List.mem_filterMap.mp hy with ⟨j', hj', hEq⟩
            split_ifs at hEq with hdiv'; simp only [Option.some.injEq] at hEq; subst hEq
            have hlt : j.val < j'.val := hp.1 j' hj'
            have hdm1 := Nat.div_add_mod' j.val b; have hdm2 := Nat.div_add_mod' j'.val b
            rw [hdiv] at hdm1; rw [hdiv'] at hdm2; dsimp only; omega
          · simp only [hdiv, ↓reduceIte]; exact iht hp.2
      exact haux _ (List.pairwise_iff_getElem.mpr fun a c _ _ hac ↦ by
        simp only [List.getElem_finRange]; exact hac)
    have hsort : sortByKey ((state5 u).filterMap getSearchRouted) = tgt :=
      sortByKey_eq_of_perm_pairwise (hstate5_perm u).1 hpw_tgt
    change (sortByKey ((state5 u).filterMap getSearchRouted)).map
        (fun p ↦ SearchMsg.outRank p.2) = _
    rw [hsort]
    dsimp only [tgt]
    rw [distArray_eq_filterMap, List.map_filterMap, List.map_filterMap]
    refine List.filterMap_congr fun j _ ↦ ?_
    by_cases hdiv : j.val / b = u.val <;> simp [hdiv, rankFin]
  · rw [hR_split, mpcSearchProto]
    refine MPCProtocol.respectsSpace_seq hS1_sp ?_; rw [hS1_run]
    refine MPCProtocol.respectsSpace_seq hS2_sp ?_; rw [hS2_run]
    refine MPCProtocol.respectsSpace_seq hS3_sp ?_; rw [hS3_run]
    refine MPCProtocol.respectsSpace_seq hS4_sp ?_; rw [hS4_run]
    refine MPCProtocol.respectsSpace_seq hS5_sp ?_
    refine MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ ((MPCProtocol.respectsSpace_iff ..).mp hS5_sp).2.2 1 le_rfl u)
      (fun u ↦ by
        simp only [List.length_map, sortByKey_length]
        exact le_trans (List.length_filterMap_le _ _)
          (((MPCProtocol.respectsSpace_iff ..).mp hS5_sp).2.2 1 le_rfl u))
  · rw [hR_split, mpcSearchProto]
    refine MPCProtocol.preservesGood_seq hS1_pg ?_; rw [hS1_run]
    refine MPCProtocol.preservesGood_seq hS2_pg ?_; rw [hS2_run]
    refine MPCProtocol.preservesGood_seq hS3_pg ?_; rw [hS3_run]
    refine MPCProtocol.preservesGood_seq hS4_pg ?_; rw [hS4_run]
    refine MPCProtocol.preservesGood_seq hS5_pg ?_
    refine MPCProtocol.preservesGood_localStep _ _ _
      (fun u x hx ↦ MPCProtocol.preservesGood_run_mem hS5_pg le_rfl u hx)
      (fun _ x hx ↦ by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; trivial)

end OfflineRankSearching

end Papers.arxiv_2404_13486
