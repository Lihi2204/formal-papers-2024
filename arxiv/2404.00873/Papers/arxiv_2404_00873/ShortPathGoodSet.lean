module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Zhao, Xiao-Dong Zhang, "Localized
   version of hypergraph Erdős-Gallai Theorem", arXiv:2404.00873,
   https://arxiv.org/abs/2404.00873v1, DOI: https://doi.org/10.1016/j.disc.2024.114293. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00873.CycleAndTerminalLemmas
public import Papers.arxiv_2404_00873.TerminalEdgeLemmas

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence of Good Vertex Subsets for Short Longest Berge Paths

This module formalizes the existence and four-branch structural classification of good vertex
subsets in finite $r$-uniform connected hypergraphs whose longest Berge path has length $k$
satisfying $1 < k \le r$ ($r \ge 3$), from Kai Zhao and Xiao-Dong Zhang, *Localized version of
hypergraph Erdős-Gallai Theorem* (`arXiv:2404.00873`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_00873.ShortPathGoodSetCase`: the four structural configurations `(i)`–`(iv)`
  bounding `S.ncard` and `(incEdgesSet H S).ncard` when `1 < k ≤ r`.
- `Papers.arxiv_2404_00873.isGoodSet_of_shortPathGoodSetCase`: any nonempty `S ⊆ V(H)` whose
  incident hyperedges all have localized Berge-path weight `k` and which satisfies
  `ShortPathGoodSetCase r k H S` belongs to `goodSets r H`.
- `Papers.arxiv_2404_00873.exists_shortPath_goodSet_cases`,
  `Papers.arxiv_2404_00873.nonempty_goodSets_of_le`: every finite $r$-uniform connected
  hypergraph with $3 \le r$ and $1 < \mathrm{maxBergePathLength}(\mathcal{H}) \le r$ admits a good
  vertex subset $S \in \mathcal{S}_r(\mathcal{H})$ satisfying one of the four structural cases, so
  $\mathcal{S}_r(\mathcal{H}) \neq \emptyset$.

## Source correspondence

- `main.tex`, Section 3, Theorem 3.7 (`\label{thx}`, conditions
  `\label{x0}`–`\label{x3}`, L334–458): `ShortPathGoodSetCase`,
  `isGoodSet_of_shortPathGoodSetCase`, `exists_shortPath_goodSet_cases`, `nonempty_goodSets_of_le`.

## Formalization Notes

In `arXiv:2404.00873v1` Section 3, the proof of Theorem 3.7 (`main.tex` L375–378) invokes
Corollary 3.5 when $e_{i_j} \setminus W = \emptyset$; here we first deduce $k = r$
from $r = |e_{i_j}| \le |W| = k \le r$ and then apply the sharp repaired dichotomy
`isCompleteUniform_or_edgeSet_eq_of_bergeCycle_ge`, in both branches of which $S = V(\mathcal{H})$
satisfies configuration `(ii)`.
-/

public section

namespace Papers.arxiv_2404_00873

open Finset Hypergraph

/-! ### Four-branch structural configuration and good-set verification -/

section GoodSetCases

variable {V : Type*}

/-- The four structural configurations for a candidate good vertex subset `S ⊆ V(H)` in a finite
`r`-uniform connected hypergraph with longest Berge path length `k` (`1 < k ≤ r`). -/
def ShortPathGoodSetCase (r k : ℕ) (H : Hypergraph V) (S : Set V) : Prop :=
  (k = r ∧ S.ncard = r ∧ (incEdgesSet H S).ncard ≤ r) ∨
  (k = r ∧ r + 1 ≤ S.ncard ∧ (incEdgesSet H S).ncard ≤ r + 1) ∨
  (1 < k ∧ k < r ∧ r + 1 ≤ S.ncard ∧ (incEdgesSet H S).ncard ≤ k) ∨
  (S.ncard = r - 1 ∧ (incEdgesSet H S).ncard = 1)

lemma shortPathGoodSetCase_def (r k : ℕ) (H : Hypergraph V) (S : Set V) :
    ShortPathGoodSetCase r k H S ↔
      (k = r ∧ S.ncard = r ∧ (incEdgesSet H S).ncard ≤ r) ∨
      (k = r ∧ r + 1 ≤ S.ncard ∧ (incEdgesSet H S).ncard ≤ r + 1) ∨
      (1 < k ∧ k < r ∧ r + 1 ≤ S.ncard ∧ (incEdgesSet H S).ncard ≤ k) ∨
      (S.ncard = r - 1 ∧ (incEdgesSet H S).ncard = 1) := by rfl

@[simp, grind =]
theorem shortPathGoodSetCase_iff {r k : ℕ} {H : Hypergraph V} {S : Set V} :
    ShortPathGoodSetCase r k H S ↔
      (k = r ∧ S.ncard = r ∧ (incEdgesSet H S).ncard ≤ r) ∨
      (k = r ∧ r + 1 ≤ S.ncard ∧ (incEdgesSet H S).ncard ≤ r + 1) ∨
      (1 < k ∧ k < r ∧ r + 1 ≤ S.ncard ∧ (incEdgesSet H S).ncard ≤ k) ∨
      (S.ncard = r - 1 ∧ (incEdgesSet H S).ncard = 1) := by rfl

/-- Any nonempty vertex subset `S ⊆ V(H)` whose incident hyperedges all attain localized
Berge-path weight `k = maxBergePathLength H` (`3 ≤ r`, `1 < k ≤ r`) and which satisfies one of the
four configurations in `ShortPathGoodSetCase r k H S` is a good vertex subset of `H`. -/
theorem isGoodSet_of_shortPathGoodSetCase {r k : ℕ} {H : Hypergraph V} {S : Set V}
    (hr : 3 ≤ r) (hk : maxBergePathLength H = k) (hk1 : 1 < k) (hkr : k ≤ r)
    (hSV : S ⊆ V(H)) (hSne : S.Nonempty)
    (hw : ∀ e ∈ incEdgesSet H S, edgeBergePathWeight H e = k)
    (hcase : ShortPathGoodSetCase r k H S) :
    IsGoodSet r H S := by
  rw [isGoodSet_iff]
  refine ⟨hSV, hSne, fun e he ↦ (hw e he).trans hk.symm, ?_⟩
  rw [hk]
  rcases hcase with ⟨rfl, hS, hN⟩ | ⟨rfl, hS, hN⟩ | ⟨_, hlt, hS, hN⟩ | ⟨hS, hN⟩
  · rw [edgeWeightFn_self (by omega), hS, one_mul]; exact_mod_cast hN
  · rw [edgeWeightFn_self (by omega), one_mul]; exact_mod_cast hN.trans hS
  · rw [edgeWeightFn_of_lt hk1 hlt]
    have hS' : ((r : ℝ) + 1) ≤ (S.ncard : ℝ) := by exact_mod_cast hS
    have hN' : ((incEdgesSet H S).ncard : ℝ) ≤ (k : ℝ) := by exact_mod_cast hN
    calc ((incEdgesSet H S).ncard : ℝ) ≤ (k : ℝ) := hN'
      _ = ((k : ℝ) / ((r : ℝ) + 1)) * ((r : ℝ) + 1) := by rw [div_mul_cancel₀ _ (by positivity)]
      _ ≤ ((k : ℝ) / ((r : ℝ) + 1)) * (S.ncard : ℝ) :=
          mul_le_mul_of_nonneg_left hS' (by positivity)
  · rw [hS, hN]
    rcases eq_or_lt_of_le hkr with rfl | hlt
    · rw [edgeWeightFn_self (by omega), one_mul]; exact_mod_cast (by omega : 1 ≤ k - 1)
    · rw [edgeWeightFn_of_lt hk1 hlt, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have hmul : r + 1 ≤ k * (r - 1) :=
        (by omega : r + 1 ≤ 2 * (r - 1)).trans (Nat.mul_le_mul_right (r - 1) (by omega))
      have hmul' : ((r + 1 : ℕ) : ℝ) ≤ ((k * (r - 1) : ℕ) : ℝ) := by exact_mod_cast hmul
      push_cast at hmul' ⊢; linarith

end GoodSetCases

/-! ### Private walk, cardinality, sorted-index, and recursive set-sequence helpers -/

section PrivateHelpers

variable {V : Type*}

private lemma list_getElem_congr {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (i : ℕ)
    (hi₁ : i < l₁.length) : l₁[i]'hi₁ = l₂[i]'(h ▸ hi₁) := by subst h; rfl

private lemma list_getD_eq_getElem {α : Type*} :
    ∀ (xs : List α) (n : ℕ) (d : α) (hn : n < xs.length), xs.getD n d = xs[n]
  | [], _, _, hn => by simp at hn
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, n + 1, d, hn => list_getD_eq_getElem xs n d (Nat.lt_of_succ_lt_succ hn)

private lemma list_eq_zero_cons_drop_one {α : Type*} :
    ∀ (xs : List α) (h : 0 < xs.length), xs = xs[0] :: xs.drop 1
  | [], h => by simp at h
  | _ :: _, _ => rfl

private lemma list_split_one {α : Type*} :
    ∀ (xs : List α) (m : ℕ) (hm : m < xs.length), xs = xs.take m ++ xs[m] :: xs.drop (m + 1)
  | [], _, hm => by simp at hm
  | _ :: _, 0, _ => rfl
  | a :: xs, m + 1, hm => by
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
    exact congrArg (a :: ·) (list_split_one xs m (Nat.lt_of_succ_lt_succ hm))

private lemma list_split_two {α : Type*} (xs : List α) {m : ℕ} (hm : 1 ≤ m)
    (hlt : m < xs.length) :
    xs = xs[0]'(by omega) :: (xs.take m).drop 1 ++ xs[m] :: xs.drop (m + 1) := by
  have h1 := list_eq_zero_cons_drop_one (xs.take m) (by rw [List.length_take]; omega)
  rw [List.getElem_take] at h1
  have h2 := list_split_one xs m hlt; rw [h1] at h2; simpa using h2

private lemma walk_vertices_append_eq {H : Hypergraph V} {u v w : V}
    (w₁ : H.Walk u v) (w₂ : H.Walk v w) :
    (w₁.append w₂).vertices = w₁.vertices ++ w₂.vertices.tail := by
  rw [Walk.vertices_append, ← List.cons_append, ← w₁.vertices_eq_cons_tail]

private lemma walk_tail_getElem_eq_getVert :
    ∀ {H : Hypergraph V} {u v : V} (w : H.Walk u v) (m : ℕ)
      (_hm : m < w.vertices.tail.length), w.vertices.tail[m] = w.getVert (m + 1)
  | _, _, _, Walk.nil _, _, hm => by simp at hm
  | _, _, _, Walk.cons _ _ _ _ _ p, m, hm => by
    simp only [Walk.vertices_cons, List.tail_cons, Walk.getVert_cons_succ] at hm ⊢
    exact walk_vertices_getElem_eq_getVert p m hm

private lemma isPath_getVert_ne {H : Hypergraph V} {u v : V} {w : H.Walk u v}
    (hw : w.IsPath) {a b : ℕ} (ha : a ≤ w.length) (hb : b ≤ w.length) (hab : a ≠ b) :
    w.getVert a ≠ w.getVert b := by
  have ha' : a < w.vertices.length := by rw [w.length_vertices]; omega
  have hb' : b < w.vertices.length := by rw [w.length_vertices]; omega
  rw [← walk_vertices_getElem_eq_getVert w a ha', ← walk_vertices_getElem_eq_getVert w b hb']
  exact fun h ↦ hab ((List.Nodup.getElem_inj_iff hw.1).mp h)

private lemma isPath_getVert_inj {H : Hypergraph V} {u v : V} {w : H.Walk u v}
    (hw : w.IsPath) {a b : ℕ} (ha : a ≤ w.length) (hb : b ≤ w.length)
    (hEq : w.getVert a = w.getVert b) : a = b := by
  by_contra hne; exact isPath_getVert_ne hw ha hb hne hEq

private lemma getVert_ne_end_of_lt {H : Hypergraph V} {u v : V} {P : H.Walk u v}
    (hP : P.IsPath) {m : ℕ} (hm : m < P.length) : P.getVert m ≠ v := by
  have h := isPath_getVert_ne hP hm.le le_rfl (Nat.ne_of_lt hm)
  rwa [walk_getVert_length] at h

private lemma walkSubsegment_pos_vertices_eq {H : Hypergraph V} {u v : V} (P : H.Walk u v)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ P.length) :
    (walkSubsegment P a b hab hb).vertices = (P.vertices.tail.take b).drop (a - 1) := by
  rw [vertices_walkSubsegment]; conv_lhs => rw [P.vertices_eq_cons_tail]
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩; simp

private lemma walkDrop_pos_vertices_eq {H : Hypergraph V} {u v : V} (P : H.Walk u v)
    (a : ℕ) (ha : 1 ≤ a) (hal : a ≤ P.length) :
    (walkDrop P a hal).vertices = P.vertices.tail.drop (a - 1) := by
  rw [vertices_walkDrop]; conv_lhs => rw [P.vertices_eq_cons_tail]
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩; simp

private lemma mem_sdiff_start_iff_mem_tail {H : Hypergraph V} {u v : V} {P : H.Walk u v}
    (hP : P.IsPath) {x : V} :
    x ∈ ({y : V | y ∈ P.vertices} \ {u}) ↔ x ∈ P.vertices.tail := by
  have hnd := hP.1; rw [P.vertices_eq_cons_tail, List.nodup_cons] at hnd
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  conv_lhs => rw [P.vertices_eq_cons_tail]
  exact ⟨fun ⟨hx, hne⟩ ↦ (List.mem_cons.mp hx).resolve_left hne,
    fun hx ↦ ⟨List.mem_cons_of_mem _ hx, fun hEq ↦ hnd.1 (hEq ▸ hx)⟩⟩

private lemma getVert_mem_sdiff_start {H : Hypergraph V} {u v : V} {P : H.Walk u v}
    (hP : P.IsPath) {m : ℕ} (hm1 : 1 ≤ m) (hml : m ≤ P.length) :
    P.getVert m ∈ {x : V | x ∈ P.vertices} \ {u} := by
  rw [mem_sdiff_start_iff_mem_tail hP]
  have hlt : m - 1 < P.vertices.tail.length := by rw [List.length_tail, P.length_vertices]; omega
  have hget := walk_tail_getElem_eq_getVert P (m - 1) hlt
  rw [show m - 1 + 1 = m by omega] at hget
  exact List.mem_iff_getElem.mpr ⟨m - 1, hlt, hget⟩

private lemma end_mem_sdiff_start {H : Hypergraph V} {u v : V} {P : H.Walk u v}
    (hP : P.IsPath) (hlen : 1 ≤ P.length) : v ∈ {x : V | x ∈ P.vertices} \ {u} := by
  have h := getVert_mem_sdiff_start hP hlen le_rfl
  rwa [walk_getVert_length] at h

private lemma exists_getVert_of_mem_sdiff_start {H : Hypergraph V} {u v : V} {P : H.Walk u v}
    {k : ℕ} (hPlen : P.length = k) {x : V} (hx : x ∈ {y : V | y ∈ P.vertices} \ {u}) :
    ∃ m ∈ Finset.Icc 1 k, P.getVert m = x := by
  obtain ⟨hxP, hxu⟩ := hx; obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hxP
  rw [walk_vertices_getElem_eq_getVert P m hm] at hxu ⊢
  rw [P.length_vertices, hPlen] at hm
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
  · exact absurd (Walk.getVert_zero P) hxu
  · exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, by omega⟩, rfl⟩

private lemma isPath_vertices_finite_and_ncard {H : Hypergraph V} {u v : V} {P : H.Walk u v}
    (hP : P.IsPath) :
    {x : V | x ∈ P.vertices}.Finite ∧ {x : V | x ∈ P.vertices}.ncard = P.length + 1 := by
  classical
  have hset : {x : V | x ∈ P.vertices} = (P.vertices.toFinset : Set V) := by ext x; simp
  rw [hset]; exact ⟨Finset.finite_toSet _,
    by rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hP.1, P.length_vertices]⟩

private lemma sdiff_start_finite_and_ncard {H : Hypergraph V} {u v : V} {P : H.Walk u v}
    (hP : P.IsPath) :
    ({x : V | x ∈ P.vertices} \ {u}).Finite ∧
      ({x : V | x ∈ P.vertices} \ {u}).ncard = P.length := by
  obtain ⟨hf, hc⟩ := isPath_vertices_finite_and_ncard hP
  exact ⟨hf.sdiff, by rw [Set.ncard_sdiff_singleton_of_mem P.start_mem_vertices, hc]; omega⟩

private lemma isPath_edges_finite_and_ncard {H : Hypergraph V} {u v : V} {P : H.Walk u v}
    (hP : P.IsPath) :
    {e : Set V | e ∈ P.edges}.Finite ∧ {e : Set V | e ∈ P.edges}.ncard = P.length := by
  classical
  have hset : {e : Set V | e ∈ P.edges} = (P.edges.toFinset : Set (Set V)) := by ext e; simp
  rw [hset]; exact ⟨Finset.finite_toSet _,
    by rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hP.2, P.length_edges]⟩

private lemma incEdgesSet_insert (H : Hypergraph V) (x : V) (T : Set V) :
    incEdgesSet H (insert x T) = H.incEdges x ∪ incEdgesSet H T := by
  rw [Set.insert_eq, incEdgesSet_union, incEdgesSet_singleton]

private lemma incEdges_end_subset_of_hterm {H : Hypergraph V} {k : ℕ}
    (hterm : ∀ ⦃a b : V⦄ (q : H.Walk a b),
      q.IsPath → q.length = k → H.incEdges a ⊆ {e : Set V | e ∈ q.edges})
    {u v : V} {P : H.Walk u v} (hP : P.IsPath) (hPlen : P.length = k) :
    H.incEdges v ⊆ {e : Set V | e ∈ P.edges} := fun _ hf ↦ by
  simpa [Walk.edges_reverse] using
    hterm P.reverse hP.reverse (by rw [P.length_reverse, hPlen]) hf

private abbrev HasShortPathCase (r k : ℕ) (H : Hypergraph V) : Prop :=
  ∃ S : Set V, S ⊆ V(H) ∧ S.Nonempty ∧
    (∀ e ∈ incEdgesSet H S, edgeBergePathWeight H e = k) ∧ ShortPathGoodSetCase r k H S

private lemma shortPath_of_subset_path_edges_of_ge_succ {H : Hypergraph V} (hV : V(H).Finite)
    {r k : ℕ} (hk : maxBergePathLength H = k) (hk1 : 1 < k) (hkr : k ≤ r)
    {u v : V} {P : H.Walk u v} (hP : P.IsPath) (hPlen : P.length = k)
    {S : Set V} (hSV : S ⊆ V(H)) (hS_ge : r + 1 ≤ S.ncard)
    (hinc : incEdgesSet H S ⊆ {e : Set V | e ∈ P.edges}) : HasShortPathCase r k H := by
  obtain ⟨hEfin, hEcard⟩ := isPath_edges_finite_and_ncard hP
  have hN_le : (incEdgesSet H S).ncard ≤ k :=
    (Set.ncard_le_ncard hinc hEfin).trans (hEcard.trans hPlen).le
  refine ⟨S, hSV, Set.nonempty_of_ncard_ne_zero (by omega), fun e he ↦
    (edgeBergePathWeight_eq_maxBergePathLength_of_mem_longest hV hP
      (hPlen.trans hk.symm) (hinc he)).trans hk, ?_⟩
  rw [shortPathGoodSetCase_iff]
  rcases eq_or_lt_of_le hkr with rfl | hlt
  · exact Or.inr (Or.inl ⟨rfl, hS_ge, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hk1, hlt, hS_ge, hN_le⟩))

private lemma shortPath_insert_end {H : Hypergraph V} (hV : V(H).Finite) {r k : ℕ}
    (hk : maxBergePathLength H = k) (hk1 : 1 < k) (hkr : k ≤ r)
    (hterm : ∀ ⦃a b : V⦄ (q : H.Walk a b),
      q.IsPath → q.length = k → H.incEdges a ⊆ {e : Set V | e ∈ q.edges})
    {u v : V} {P : H.Walk u v} (hP : P.IsPath) (hPlen : P.length = k)
    {T : Set V} (hTV : T ⊆ V(H)) (hTfin : T.Finite) (hTcard : r ≤ T.ncard) (hvT : v ∉ T)
    (hincT : incEdgesSet H T ⊆ {e : Set V | e ∈ P.edges}) : HasShortPathCase r k H := by
  refine shortPath_of_subset_path_edges_of_ge_succ hV hk hk1 hkr hP hPlen
    (Set.insert_subset P.end_mem hTV) ?_ ?_
  · rw [Set.ncard_insert_of_notMem hvT hTfin]; omega
  · rw [incEdgesSet_insert]
    exact Set.union_subset (incEdges_end_subset_of_hterm hterm hP hPlen) hincT

private lemma shortPath_insert_two_end {H : Hypergraph V} (hV : V(H).Finite) {r k : ℕ}
    (hk : maxBergePathLength H = k) (hk1 : 1 < k) (hkr : k ≤ r)
    (hterm : ∀ ⦃a b : V⦄ (q : H.Walk a b),
      q.IsPath → q.length = k → H.incEdges a ⊆ {e : Set V | e ∈ q.edges})
    {u v : V} {P : H.Walk u v} (hP : P.IsPath) (hPlen : P.length = k)
    {z : V} (hzV : z ∈ V(H)) (hzv : z ≠ v)
    (hinc_z : H.incEdges z ⊆ {e : Set V | e ∈ P.edges})
    {T : Set V} (hTV : T ⊆ V(H)) (hTfin : T.Finite) (hTcard : r - 1 ≤ T.ncard)
    (hzT : z ∉ T) (hvT : v ∉ T)
    (hincT : incEdgesSet H T ⊆ {e : Set V | e ∈ P.edges}) : HasShortPathCase r k H := by
  refine shortPath_of_subset_path_edges_of_ge_succ hV hk hk1 hkr hP hPlen
    (Set.insert_subset hzV (Set.insert_subset P.end_mem hTV)) ?_ ?_
  · rw [Set.ncard_insert_of_notMem (by simp [hzv, hzT]) (hTfin.insert v),
      Set.ncard_insert_of_notMem hvT hTfin]
    omega
  · rw [incEdgesSet_insert, incEdgesSet_insert]
    exact Set.union_subset hinc_z
      (Set.union_subset (incEdges_end_subset_of_hterm hterm hP hPlen) hincT)

private def sortedIdx (F : Finset ℕ) (j : ℕ) : ℕ :=
  if hj : j < F.card then F.orderEmbOfFin rfl ⟨j, hj⟩ else 0

private lemma sortedIdx_mem {F : Finset ℕ} {j : ℕ} (hj : j < F.card) : sortedIdx F j ∈ F := by
  simp only [sortedIdx, hj, ↓reduceDIte]; exact Finset.orderEmbOfFin_mem F rfl ⟨j, hj⟩

private lemma sortedIdx_lt_iff {F : Finset ℕ} {j₁ j₂ : ℕ} (hj₁ : j₁ < F.card)
    (hj₂ : j₂ < F.card) : sortedIdx F j₁ < sortedIdx F j₂ ↔ j₁ < j₂ := by
  simp only [sortedIdx, hj₁, hj₂, ↓reduceDIte, OrderEmbedding.lt_iff_lt, Fin.mk_lt_mk]

private lemma sortedIdx_le_iff {F : Finset ℕ} {j₁ j₂ : ℕ} (hj₁ : j₁ < F.card)
    (hj₂ : j₂ < F.card) : sortedIdx F j₁ ≤ sortedIdx F j₂ ↔ j₁ ≤ j₂ := by
  simp only [sortedIdx, hj₁, hj₂, ↓reduceDIte, OrderEmbedding.le_iff_le, Fin.mk_le_mk]

private lemma exists_sortedIdx_eq {F : Finset ℕ} {m : ℕ} (hm : m ∈ F) :
    ∃ j < F.card, sortedIdx F j = m := by
  have hm' : m ∈ Set.range (F.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin F rfl]; exact Finset.mem_coe.mpr hm
  obtain ⟨⟨j, hj⟩, rfl⟩ := hm'; exact ⟨j, hj, by simp [sortedIdx, hj]⟩

private lemma sortedIdx_zero_eq_one {F : Finset ℕ} (h1 : 1 ∈ F) (hle : ∀ m ∈ F, 1 ≤ m) :
    sortedIdx F 0 = 1 := by
  have hpos : 0 < F.card := Finset.card_pos.mpr ⟨1, h1⟩
  simp only [sortedIdx, hpos, ↓reduceDIte, Finset.orderEmbOfFin_zero rfl hpos]
  exact le_antisymm (Finset.min'_le F 1 h1) (Finset.le_min' F _ _ hle)

-- Unified recursive set sequence for the disjoint-union / predecessor-insertion process.
private noncomputable def mkStepSeq {H : Hypergraph V} {u v : V} (P : H.Walk u v) (W : Set V)
    (F : Finset ℕ) (keepSdiff : Bool) : ℕ → Set V
  | 0 => P.edges.getD (sortedIdx F 0 - 1) ∅ \ W
  | j + 1 => by
    classical
    let prev := mkStepSeq P W F keepSdiff j
    let sdiff := P.edges.getD (sortedIdx F (j + 1) - 1) ∅ \ W
    exact if Disjoint prev sdiff then prev ∪ sdiff
      else insert (P.getVert (sortedIdx F (j + 1) - 1)) (if keepSdiff then prev ∪ sdiff else prev)

private lemma mkStepSeq_zero {H : Hypergraph V} {u v : V} (P : H.Walk u v) (W : Set V)
    (F : Finset ℕ) (keepSdiff : Bool) :
    mkStepSeq P W F keepSdiff 0 = P.edges.getD (sortedIdx F 0 - 1) ∅ \ W := rfl

private lemma mkStepSeq_succ_of_disjoint {H : Hypergraph V} {u v : V} (P : H.Walk u v)
    (W : Set V) (F : Finset ℕ) (keepSdiff : Bool) (j : ℕ)
    (h : Disjoint (mkStepSeq P W F keepSdiff j)
      (P.edges.getD (sortedIdx F (j + 1) - 1) ∅ \ W)) :
    mkStepSeq P W F keepSdiff (j + 1) =
      mkStepSeq P W F keepSdiff j ∪ (P.edges.getD (sortedIdx F (j + 1) - 1) ∅ \ W) := by
  classical
  dsimp only [mkStepSeq]
  exact ite_eq_left_iff.mpr fun hc ↦ absurd h hc

private lemma mkStepSeq_succ_of_not_disjoint {H : Hypergraph V} {u v : V} (P : H.Walk u v)
    (W : Set V) (F : Finset ℕ) (keepSdiff : Bool) (j : ℕ)
    (h : ¬ Disjoint (mkStepSeq P W F keepSdiff j)
      (P.edges.getD (sortedIdx F (j + 1) - 1) ∅ \ W)) :
    mkStepSeq P W F keepSdiff (j + 1) =
      insert (P.getVert (sortedIdx F (j + 1) - 1))
        (if keepSdiff then
          mkStepSeq P W F keepSdiff j ∪ (P.edges.getD (sortedIdx F (j + 1) - 1) ∅ \ W)
        else mkStepSeq P W F keepSdiff j) := by
  classical
  dsimp only [mkStepSeq]
  exact ite_eq_right_iff.mpr fun hd ↦ absurd hd h

private lemma mkStepSeq_claims {H : Hypergraph V} (hV : V(H).Finite) {r k n : ℕ}
    (hu : H.IsUniform r) {u v : V} {P : H.Walk u v} (hP : P.IsPath) (hPlen : P.length = k)
    {W : Set V} (hW : W = {x : V | x ∈ P.vertices} \ {u})
    {F : Finset ℕ} (hcard : F.card = n + 1) (h1F : 1 ∈ F) (hbounds : ∀ m ∈ F, 1 ≤ m ∧ m ≤ k)
    (hsdiff_ne : ∀ m ∈ F, (P.edges.getD (m - 1) ∅ \ W).Nonempty)
    (hsdiff_inc : ∀ m ∈ F, incEdgesSet H (P.edges.getD (m - 1) ∅ \ W) ⊆ {e : Set V | e ∈ P.edges})
    (hoverlap_inc : ∀ m₁ ∈ F, ∀ m₂ ∈ F, m₁ < m₂ →
      ((P.edges.getD (m₁ - 1) ∅ ∩ P.edges.getD (m₂ - 1) ∅) \ W).Nonempty →
      H.incEdges (P.getVert (m₂ - 1)) ⊆ {e : Set V | e ∈ P.edges})
    (keepSdiff : Bool) :
    ∀ j ≤ n,
      mkStepSeq P W F keepSdiff j ⊆ V(H) ∧
      (mkStepSeq P W F keepSdiff j).Finite ∧
      (∀ y ∈ mkStepSeq P W F keepSdiff j ∩ W,
        ∃ m : ℕ, 1 ≤ m ∧ m ≤ j ∧ y = P.getVert (sortedIdx F m - 1)) ∧
      (∀ y ∈ mkStepSeq P W F keepSdiff j \ W,
        ∃ m ≤ j, y ∈ P.edges.getD (sortedIdx F m - 1) ∅ \ W) ∧
      incEdgesSet H (mkStepSeq P W F keepSdiff j) ⊆ {e : Set V | e ∈ P.edges} ∧
      (∀ m < j,
        (mkStepSeq P W F keepSdiff m).ncard + 1 ≤
          (mkStepSeq P W F keepSdiff (m + 1)).ncard) := by
  intro j hj
  have hidx0 : sortedIdx F 0 = 1 := sortedIdx_zero_eq_one h1F (fun m hm ↦ (hbounds m hm).1)
  induction j with
  | zero =>
    have h0_mem : sortedIdx F 0 ∈ F := sortedIdx_mem (by omega)
    have hget0 : P.edges.getD (sortedIdx F 0 - 1) ∅ =
        P.edges[0]'(by rw [P.length_edges, hPlen]; have := (hbounds 1 h1F).2; omega) := by
      rw [hidx0, Nat.sub_self]; exact list_getD_eq_getElem _ _ _ _
    have he0_mem : P.edges.getD (sortedIdx F 0 - 1) ∅ ∈ E(H) := by
      rw [hget0]; exact P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
    have hsub0 : mkStepSeq P W F keepSdiff 0 ⊆ V(H) :=
      fun y hy ↦ H.mem_vertexSet_of_mem_edgeSet he0_mem hy.1
    exact ⟨hsub0, hV.subset hsub0, fun y hy ↦ absurd hy.2 hy.1.2,
      fun y hy ↦ ⟨0, le_rfl, hy.1⟩, hsdiff_inc _ h0_mem, fun _ hm ↦ by simp at hm⟩
  | succ j ih =>
    obtain ⟨hsubV, hfinS, hinterW, hsdiffW, hincS, hstepS⟩ := ih (by omega)
    have hj1_mem : sortedIdx F (j + 1) ∈ F := sortedIdx_mem (by omega)
    obtain ⟨hb1, hbk⟩ := hbounds _ hj1_mem
    have h1_lt : 1 < sortedIdx F (j + 1) := by
      rw [← hidx0]; exact (sortedIdx_lt_iff (F := F) (by omega) (by omega)).mpr (by omega)
    have hget_j1 : P.edges.getD (sortedIdx F (j + 1) - 1) ∅ =
        P.edges[sortedIdx F (j + 1) - 1]'(by rw [P.length_edges, hPlen]; omega) :=
      list_getD_eq_getElem _ _ _ _
    have hej1_mem : P.edges.getD (sortedIdx F (j + 1) - 1) ∅ ∈ E(H) := by
      rw [hget_j1]; exact P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
    have hvj1_W : P.getVert (sortedIdx F (j + 1) - 1) ∈ W :=
      hW ▸ getVert_mem_sdiff_start hP (by omega) (by rw [hPlen]; omega)
    have hvj1_V : P.getVert (sortedIdx F (j + 1) - 1) ∈ V(H) :=
      P.mem_vertexSet_of_mem_vertices (hW ▸ hvj1_W).1
    have hnotMem_prev :
        P.getVert (sortedIdx F (j + 1) - 1) ∉ mkStepSeq P W F keepSdiff j := fun hmem ↦ by
      obtain ⟨m', hm'1, hm'j, hEq⟩ := hinterW _ ⟨hmem, hvj1_W⟩
      have hm'_b := hbounds _ (sortedIdx_mem (F := F) (j := m') (by omega))
      have hlt' : sortedIdx F m' < sortedIdx F (j + 1) :=
        (sortedIdx_lt_iff (F := F) (by omega) (by omega)).mpr (by omega)
      have hinj := isPath_getVert_inj hP (by rw [hPlen]; omega) (by rw [hPlen]; omega) hEq
      omega
    let sdiff := P.edges.getD (sortedIdx F (j + 1) - 1) ∅ \ W
    have hsdiff_subV : sdiff ⊆ V(H) := fun y hy ↦ H.mem_vertexSet_of_mem_edgeSet hej1_mem hy.1
    have hsdiff_fin : sdiff.Finite := (hu.finite_of_mem hej1_mem).sdiff
    by_cases hdisj : Disjoint (mkStepSeq P W F keepSdiff j) sdiff
    · have hseq_eq := mkStepSeq_succ_of_disjoint P W F keepSdiff j hdisj
      have hsub' : mkStepSeq P W F keepSdiff (j + 1) ⊆ V(H) :=
        hseq_eq ▸ Set.union_subset hsubV hsdiff_subV
      have hstep_new : (mkStepSeq P W F keepSdiff j).ncard + 1 ≤
          (mkStepSeq P W F keepSdiff (j + 1)).ncard := by
        rw [hseq_eq, Set.ncard_union_eq hdisj hfinS hsdiff_fin]
        have := Set.Nonempty.ncard_pos hsdiff_fin (hsdiff_ne _ hj1_mem); omega
      refine ⟨hsub', hV.subset hsub', ?_, ?_, ?_, fun m hm ↦ ?_⟩
      · intro y hy; rw [hseq_eq] at hy; rcases hy with ⟨hy | hy, hyW⟩
        · obtain ⟨m, hm1, hmj, rfl⟩ := hinterW y ⟨hy, hyW⟩; exact ⟨m, hm1, by omega, rfl⟩
        · exact absurd hyW hy.2
      · intro y hy; rw [hseq_eq] at hy; rcases hy with ⟨hy | hy, hy_notW⟩
        · obtain ⟨m, hmj, hm_in⟩ := hsdiffW y ⟨hy, hy_notW⟩; exact ⟨m, by omega, hm_in⟩
        · exact ⟨j + 1, le_rfl, hy⟩
      · rw [hseq_eq, incEdgesSet_union]; exact Set.union_subset hincS (hsdiff_inc _ hj1_mem)
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hlt
        · exact hstep_new
        · exact hstepS m hlt
    · obtain ⟨z, hz_prev, hz_sdiff⟩ := Set.not_disjoint_iff.mp hdisj
      obtain ⟨m, hmj, hz_em⟩ := hsdiffW z ⟨hz_prev, hz_sdiff.2⟩
      have hm_mem : sortedIdx F m ∈ F := sortedIdx_mem (by omega)
      have hm_lt : sortedIdx F m < sortedIdx F (j + 1) :=
        (sortedIdx_lt_iff (F := F) (by omega) (by omega)).mpr (by omega)
      have hinc_pred :=
        hoverlap_inc _ hm_mem _ hj1_mem hm_lt ⟨z, ⟨hz_em.1, hz_sdiff.1⟩, hz_sdiff.2⟩
      let base : Set V :=
        if keepSdiff then mkStepSeq P W F keepSdiff j ∪ sdiff else mkStepSeq P W F keepSdiff j
      have hseq_eq : mkStepSeq P W F keepSdiff (j + 1) =
          insert (P.getVert (sortedIdx F (j + 1) - 1)) base :=
        mkStepSeq_succ_of_not_disjoint P W F keepSdiff j hdisj
      have hbase_sub : base ⊆ mkStepSeq P W F keepSdiff j ∪ sdiff := by
        cases keepSdiff <;> simp [base]
      have hprev_sub : mkStepSeq P W F keepSdiff j ⊆ base := by
        cases keepSdiff <;> simp [base]
      have hsub' : mkStepSeq P W F keepSdiff (j + 1) ⊆ V(H) :=
        hseq_eq ▸ Set.insert_subset hvj1_V (hbase_sub.trans (Set.union_subset hsubV hsdiff_subV))
      have hstep_new : (mkStepSeq P W F keepSdiff j).ncard + 1 ≤
          (mkStepSeq P W F keepSdiff (j + 1)).ncard := by
        have hins_sub : insert (P.getVert (sortedIdx F (j + 1) - 1))
            (mkStepSeq P W F keepSdiff j) ⊆ mkStepSeq P W F keepSdiff (j + 1) :=
          hseq_eq ▸ Set.insert_subset_insert hprev_sub
        calc (mkStepSeq P W F keepSdiff j).ncard + 1 =
              (insert (P.getVert (sortedIdx F (j + 1) - 1))
                (mkStepSeq P W F keepSdiff j)).ncard :=
              (Set.ncard_insert_of_notMem hnotMem_prev hfinS).symm
          _ ≤ (mkStepSeq P W F keepSdiff (j + 1)).ncard :=
              Set.ncard_le_ncard hins_sub (hV.subset hsub')
      refine ⟨hsub', hV.subset hsub', ?_, ?_, ?_, fun m' hm' ↦ ?_⟩
      · intro y hy; rw [hseq_eq] at hy; rcases hy with ⟨rfl | hyb, hyW⟩
        · exact ⟨j + 1, by omega, le_rfl, rfl⟩
        · rcases hbase_sub hyb with hy | hy
          · obtain ⟨m', hm'1, hm'j, rfl⟩ := hinterW y ⟨hy, hyW⟩; exact ⟨m', hm'1, by omega, rfl⟩
          · exact absurd hyW hy.2
      · intro y hy; rw [hseq_eq] at hy; rcases hy with ⟨rfl | hyb, hy_notW⟩
        · exact absurd hvj1_W hy_notW
        · rcases hbase_sub hyb with hy | hy
          · obtain ⟨m', hm'j, hm'_in⟩ := hsdiffW y ⟨hy, hy_notW⟩; exact ⟨m', by omega, hm'_in⟩
          · exact ⟨j + 1, le_rfl, hy⟩
      · rw [hseq_eq, incEdgesSet_insert]
        exact Set.union_subset hinc_pred ((incEdgesSet_mono hbase_sub).trans
          (by rw [incEdgesSet_union]; exact Set.union_subset hincS (hsdiff_inc _ hj1_mem)))
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm') with rfl | hlt
        · exact hstep_new
        · exact hstepS m' hlt

end PrivateHelpers

/-! ### Complete `(r + 1)`-vertex hypergraphs and Berge-cycle dichotomy (`S = V(H)`) -/

section CompleteAndCycleGoodSet

variable {V : Type*}

private lemma shortPath_of_complete_succ {H : Hypergraph V} (hV : V(H).Finite) {r k : ℕ}
    (hr : 3 ≤ r) (hu : H.IsUniform r) (hconn : H.IsConnected) (hk : maxBergePathLength H = k)
    (hkr_eq : k = r) (hc : IsCompleteUniform H r) (horder : H.order = r + 1) :
    HasShortPathCase r k H := by
  cases hkr_eq
  obtain ⟨u, v, P, hP, hPlen⟩ :=
    exists_isPath_length_eq_maxBergePathLength hV ((isConnected_def H).mp hconn).1
  have huv : u ≠ v := by
    have h0 := getVert_ne_end_of_lt hP (m := 0) (by omega)
    rwa [Walk.getVert_zero] at h0
  have hw_all : ∀ e ∈ E(H), edgeBergePathWeight H e = r := fun e he ↦ by
    have h2 : 2 ≤ e.ncard := by rw [hu.ncard_eq he]; omega
    by_cases hue : u ∈ e
    · exact (edgeBergePathWeight_eq_max_of_mem_incEdges_start hV hP hPlen ⟨he, hue⟩ h2).trans hk
    · by_cases hve : v ∈ e
      · exact (edgeBergePathWeight_eq_max_of_mem_incEdges_end hV hP hPlen ⟨he, hve⟩ h2).trans hk
      · exfalso
        have hsub : insert u (insert v e) ⊆ V(H) := Set.insert_subset P.start_mem
          (Set.insert_subset P.end_mem (H.subset_vertexSet_of_mem_edgeSet he))
        have hle := Set.ncard_le_ncard hsub hV
        rw [Set.ncard_insert_of_notMem (by simp [huv, hue]) ((hu.finite_of_mem he).insert v),
          Set.ncard_insert_of_notMem hve (hu.finite_of_mem he), hu.ncard_eq he, ← order_def,
          horder] at hle
        omega
  have hinc_eq : incEdgesSet H V(H) = E(H) :=
    incEdgesSet_vertexSet (hu.hasNonemptyEdges (by omega))
  have hsize : H.size = r + 1 := by
    rw [(isCompleteUniform_iff_size_eq_choose hV hu).mp hc, horder, Nat.choose_succ_self_right]
  refine ⟨V(H), Set.Subset.rfl, ((isConnected_def H).mp hconn).1,
    fun e he ↦ hw_all e (incEdgesSet_subset_edgeSet H V(H) he), ?_⟩
  rw [shortPathGoodSetCase_iff]
  exact Or.inr (Or.inl ⟨rfl, by rw [← order_def, horder], by rw [hinc_eq, ← size_def, hsize]⟩)

private lemma shortPath_of_bergeCycle_ge {H : Hypergraph V} (hV : V(H).Finite) {r k : ℕ}
    (hr : 3 ≤ r) (hu : H.IsUniform r) (hconn : H.IsConnected) (hk : maxBergePathLength H = k)
    (hkr_eq : k = r) {v₀ : V} {c : H.Walk v₀ v₀} (hc : c.IsCycle) (hclen : r ≤ c.length) :
    HasShortPathCase r k H := by
  cases hkr_eq
  rcases isCompleteUniform_or_edgeSet_eq_of_bergeCycle_ge hV hu hconn hk hc hclen with
    ⟨hcomp, horder⟩ | ⟨_, _, hsize, horder_ge, hw_all⟩
  · exact shortPath_of_complete_succ hV hr hu hconn hk rfl hcomp horder
  · have hinc_eq : incEdgesSet H V(H) = E(H) :=
      incEdgesSet_vertexSet (hu.hasNonemptyEdges (by omega))
    refine ⟨V(H), Set.Subset.rfl, ((isConnected_def H).mp hconn).1,
      fun e he ↦ hw_all e (incEdgesSet_subset_edgeSet H V(H) he), ?_⟩
    rw [shortPathGoodSetCase_iff]
    exact Or.inr (Or.inl ⟨rfl, by rwa [← order_def], by rw [hinc_eq, ← size_def, hsize]; omega⟩)

end CompleteAndCycleGoodSet

/-! ### Endpoint-incident, single-intersection, and multi-intersection analyses -/

section CaseAnalyses

variable {V : Type*}

-- Some longest Berge path `P : H.Walk u v` of length `k` has an incident hyperedge at `u`
-- outside `P.edges`.
private lemma shortPath_case1 {H : Hypergraph V} (hV : V(H).Finite) {r k : ℕ}
    (hr : 3 ≤ r) (hu : H.IsUniform r) (hconn : H.IsConnected) (hk : maxBergePathLength H = k)
    (hk1 : 1 < k) (hkr : k ≤ r) {u v : V} {P : H.Walk u v} (hP : P.IsPath)
    (hPlen : P.length = k) (hinc : (H.incEdges u \ {f : Set V | f ∈ P.edges}).Nonempty) :
    HasShortPathCase r k H := by
  obtain ⟨e, he_inc, he_not⟩ := hinc
  have he_sub := subset_vertices_of_mem_incEdges_start_longest hV hP (hPlen.trans hk.symm)
    he_inc he_not
  obtain ⟨hVP_fin, hVP_card⟩ := isPath_vertices_finite_and_ncard hP
  have hr_le : r ≤ k + 1 := by
    calc r = e.ncard := (hu.ncard_eq he_inc.1).symm
      _ ≤ {x : V | x ∈ P.vertices}.ncard := Set.ncard_le_ncard he_sub hVP_fin
      _ = k + 1 := by rw [hVP_card, hPlen]
  have hk_eq_r : k = r := by
    rcases eq_or_lt_of_le hkr with hEq | hlt
    · exact hEq
    · exfalso
      have hkr1 : r = k + 1 := by omega
      have he_eq : e = {x : V | x ∈ P.vertices} := Set.eq_of_subset_of_ncard_le he_sub
        (by rw [hVP_card, hPlen, hu.ncard_eq he_inc.1, hkr1]) hVP_fin
      let ek := P.edges[k - 1]'(by rw [P.length_edges, hPlen]; omega)
      have hek_mem : ek ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
      have hek_ne : ek ≠ e := fun hEq ↦ he_not (hEq ▸ List.getElem_mem _)
      have hnot_sub : ¬ (ek ⊆ {x : V | x ∈ P.vertices}) := fun hsub ↦ hek_ne
        ((Set.eq_of_subset_of_ncard_le hsub
          (by rw [hVP_card, hPlen, hu.ncard_eq hek_mem, hkr1]) hVP_fin).trans he_eq.symm)
      obtain ⟨z, hzek, hz_notP⟩ := Set.not_subset.mp hnot_sub
      have hv_ek : v ∈ ek := by
        have hadj := (walk_getVert_adj_getEdge P ⟨k - 1, by omega⟩).2.1
        rwa [show k - 1 + 1 = P.length by omega, walk_getVert_length] at hadj
      have hzv : z ≠ v := fun hEq ↦ hz_notP (hEq ▸ P.end_mem_vertices)
      have hv_e : v ∈ e := he_eq ▸ P.end_mem_vertices
      have hvu : v ≠ u := by
        have hne0 := getVert_ne_end_of_lt hP (m := 0) (by omega)
        rwa [Walk.getVert_zero, ne_comm] at hne0
      let pre := P.take (k - 1) (by omega)
      have hv_not_pre : v ∉ pre.vertices := by
        rw [Walk.vertices_take]; intro hm
        obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_iff_getElem.mp hm
        rw [List.getElem_take] at hm_eq
        have hklt : k < P.vertices.length := by rw [P.length_vertices, hPlen]; omega
        have hlast : P.vertices[k]'hklt = v := by
          rw [walk_vertices_getElem_eq_getVert P k hklt, ← hPlen, walk_getVert_length]
        have hinj := (List.Nodup.getElem_inj_iff hP.1).mp (hm_eq.trans hlast.symm)
        rw [List.length_take] at hm_lt; omega
      have hek_not_pre : ek ∉ pre.edges := by
        rw [Walk.edges_take]; intro hm
        obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_iff_getElem.mp hm
        rw [List.getElem_take] at hm_eq
        have hinj := (List.Nodup.getElem_inj_iff hP.2).mp hm_eq
        rw [List.length_take] at hm_lt; omega
      let Q : H.Walk z (P.getVert (k - 1)) :=
        Walk.cons ek hek_mem hzek hv_ek hzv (Walk.cons e he_inc.1 hv_e he_inc.2 hvu pre)
      have hQ : Q.IsPath := by
        rw [Walk.isPath_iff, Walk.vertices_cons, Walk.vertices_cons, Walk.edges_cons,
          Walk.edges_cons]
        have hpre := hP.take (k - 1) (by omega)
        refine ⟨List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hv_not_pre, hpre.1⟩⟩,
          List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hpre.2⟩⟩⟩
        · simp only [List.mem_cons, not_or]
          exact ⟨hzv, fun hm ↦ hz_notP (List.mem_of_mem_take (Walk.vertices_take _ _ _ ▸ hm))⟩
        · simp only [List.mem_cons, not_or]; exact ⟨hek_ne, hek_not_pre⟩
        · exact fun hm ↦ he_not (List.mem_of_mem_take (Walk.edges_take _ _ _ ▸ hm))
      have hle := Walk.IsPath.length_le_maxBergePathLength hQ hV
      simp only [Q, pre, Walk.length_cons, Walk.length_take, hk] at hle; omega
  obtain ⟨hcomp, horder⟩ := isCompleteUniform_of_incEdges_start_sdiff_nonempty hV hu hconn
    (hk.trans hk_eq_r) hP (hPlen.trans hk_eq_r) ⟨e, he_inc, he_not⟩
  exact shortPath_of_complete_succ hV hr hu hconn hk hk_eq_r hcomp horder

-- Single internal intersection: `(e₁ ∩ W).ncard = 1`.
private lemma shortPath_case2_one {H : Hypergraph V} (hV : V(H).Finite) {r k : ℕ}
    (hu : H.IsUniform r) (hk : maxBergePathLength H = k) (hk1 : 1 < k) (hkr : k ≤ r)
    (hterm : ∀ ⦃a b : V⦄ (q : H.Walk a b),
      q.IsPath → q.length = k → H.incEdges a ⊆ {e : Set V | e ∈ q.edges})
    {u v : V} {P : H.Walk u v} (hP : P.IsPath) (hPlen : P.length = k)
    (hcard1 : (P.edges[0]'(by rw [P.length_edges, hPlen]; omega) ∩
      ({x : V | x ∈ P.vertices} \ {u})).ncard = 1) : HasShortPathCase r k H := by
  let W : Set V := {x : V | x ∈ P.vertices} \ {u}
  let e₁ := P.edges[0]'(by rw [P.length_edges, hPlen]; omega)
  have he₁_mem : e₁ ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  have he₁_fin : e₁.Finite := hu.finite_of_mem he₁_mem
  have hu_sdiff : u ∈ e₁ \ W :=
    ⟨by simpa [e₁, Walk.getVert_zero] using (walk_getVert_adj_getEdge P ⟨0, by omega⟩).1,
      fun h ↦ h.2 rfl⟩
  have hv1_inter : P.getVert 1 ∈ e₁ ∩ W :=
    ⟨(walk_getVert_adj_getEdge P ⟨0, by omega⟩).2.1, getVert_mem_sdiff_start hP le_rfl (by omega)⟩
  have hsdiff_card : (e₁ \ W).ncard = r - 1 := by
    have hsum := Set.ncard_inter_add_ncard_sdiff_eq_ncard e₁ W he₁_fin
    dsimp only [e₁, W] at hsum ⊢; rw [hcard1, hu.ncard_eq he₁_mem] at hsum; omega
  have hinc_sdiff : incEdgesSet H (e₁ \ W) ⊆ {e : Set V | e ∈ P.edges} :=
    (incEdgesSet_sdiff_subset_of_mem_firstEdge hterm hP hPlen le_rfl (by omega)
      hv1_inter ⟨u, hu_sdiff⟩).2
  by_cases hex : ∃ j : ℕ, 2 ≤ j ∧ j ≤ k ∧ ((e₁ ∩ P.edges.getD (j - 1) ∅) \ W).Nonempty
  · obtain ⟨j, hj2, hjk, hj_ne⟩ := hex
    rw [list_getD_eq_getElem P.edges (j - 1) ∅ (by rw [P.length_edges, hPlen]; omega)] at hj_ne
    have hvj_W : P.getVert (j - 1) ∈ W :=
      getVert_mem_sdiff_start hP (by omega) (by rw [hPlen]; omega)
    exact shortPath_insert_two_end hV hk hk1 hkr hterm hP hPlen
      (P.mem_vertexSet_of_mem_vertices hvj_W.1) (getVert_ne_end_of_lt hP (by rw [hPlen]; omega))
      (incEdges_pred_subset_of_mem_firstEdge_inter hterm hP hPlen le_rfl (by omega) hjk
        hv1_inter hj_ne)
      (fun x (hx : x ∈ e₁ \ W) ↦ H.mem_vertexSet_of_mem_edgeSet he₁_mem hx.1)
      he₁_fin.sdiff hsdiff_card.ge (fun h ↦ h.2 hvj_W)
      (fun h ↦ h.2 (end_mem_sdiff_start hP (by omega))) hinc_sdiff
  · have hinc_eq : incEdgesSet H (e₁ \ W) = {e₁} := by
      refine Set.Subset.antisymm (fun f hf ↦ ?_) ?_
      · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp (hinc_sdiff hf)
        rw [P.length_edges, hPlen] at hm
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hpos
        · exact Set.mem_singleton e₁
        · exfalso
          obtain ⟨_, z, hzf, hzS⟩ := mem_incEdgesSet_iff.mp hf
          have hget : P.edges.getD ((m + 1) - 1) ∅ = P.edges[m]'(by rw [P.length_edges]; omega) :=
            list_getD_eq_getElem _ _ _ _
          exact hex ⟨m + 1, by omega, by omega, ⟨z, ⟨hzS.1, hget.symm ▸ hzf⟩, hzS.2⟩⟩
      · rw [Set.singleton_subset_iff, mem_incEdgesSet_iff]
        exact ⟨he₁_mem, u, hu_sdiff.1, hu_sdiff⟩
    refine ⟨e₁ \ W, fun x hx ↦ H.mem_vertexSet_of_mem_edgeSet he₁_mem hx.1, ⟨u, hu_sdiff⟩,
      fun f hf ↦ ?_, ?_⟩
    · rw [hinc_eq, Set.mem_singleton_iff] at hf; subst hf
      exact (edgeBergePathWeight_eq_maxBergePathLength_of_mem_longest hV hP
        (hPlen.trans hk.symm) (List.getElem_mem _)).trans hk
    · rw [shortPathGoodSetCase_iff]
      exact Or.inr (Or.inr (Or.inr ⟨hsdiff_card, by rw [hinc_eq, Set.ncard_singleton]⟩))

-- Rerouting helper when consecutive indexed edges overlap outside `W` at index `m ≥ 2`.
private lemma incEdges_pred_subset_of_adj_overlap_gt_one {H : Hypergraph V} {k : ℕ}
    (hterm : ∀ ⦃a b : V⦄ (q : H.Walk a b),
      q.IsPath → q.length = k → H.incEdges a ⊆ {e : Set V | e ∈ q.edges})
    {u v : V} {P : H.Walk u v} (hP : P.IsPath) (hPlen : P.length = k)
    {m : ℕ} (hm2 : 2 ≤ m) (hmk : m + 1 ≤ k)
    (hvm : P.getVert m ∈ P.edges[0]'(by rw [P.length_edges, hPlen]; omega))
    (hinter : ((P.edges[m - 1]'(by rw [P.length_edges, hPlen]; omega) ∩
      P.edges[m]'(by rw [P.length_edges, hPlen]; omega)) \
      ({x : V | x ∈ P.vertices} \ {u})).Nonempty) :
    H.incEdges (P.getVert (m - 1)) ⊆ {e : Set V | e ∈ P.edges} := by
  classical
  obtain ⟨x, ⟨hx1, hx2⟩, hx_notW⟩ := hinter
  have hx_not_tail : x ∉ P.vertices.tail :=
    fun ht ↦ hx_notW ((mem_sdiff_start_iff_mem_tail hP).mpr ht)
  let e₁ := P.edges[0]'(by rw [P.length_edges, hPlen]; omega)
  let em := P.edges[m - 1]'(by rw [P.length_edges, hPlen]; omega)
  let em1 := P.edges[m]'(by rw [P.length_edges, hPlen]; omega)
  have he₁_mem : e₁ ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  have hem_mem : em ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  have hem1_mem : em1 ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  have hv1_e₁ : P.getVert 1 ∈ e₁ := (walk_getVert_adj_getEdge P ⟨0, by omega⟩).2.1
  have hvm_em : P.getVert m ∈ em := by
    simpa [show m - 1 + 1 = m by omega] using (walk_getVert_adj_getEdge P ⟨m - 1, by omega⟩).2.1
  have hvm_x : P.getVert m ≠ x :=
    fun hEq ↦ hx_notW (hEq ▸ getVert_mem_sdiff_start hP (by omega) (by rw [hPlen]; omega))
  have hx_vm1 : x ≠ P.getVert (m + 1) :=
    fun hEq ↦ hx_notW (hEq.symm ▸ getVert_mem_sdiff_start hP (by omega) (by rw [hPlen]; omega))
  let q₁ := (walkSubsegment P 1 (m - 1) (by omega) (by omega)).reverse
  let q₂ : H.Walk (P.getVert 1) v :=
    Walk.cons e₁ he₁_mem hv1_e₁ hvm (isPath_getVert_ne hP (by omega) (by omega) (by omega))
      (Walk.cons em hem_mem hvm_em hx1 hvm_x
        (Walk.cons em1 hem1_mem hx2 ((walk_getVert_adj_getEdge P ⟨m, by omega⟩).2.1) hx_vm1
          (walkDrop P (m + 1) (by omega))))
  let Q := q₁.append q₂
  have hQv : Q.vertices.Perm (x :: P.vertices.tail) := by
    have hsp_v := list_split_one P.vertices.tail (m - 1)
      (by rw [List.length_tail, P.length_vertices, hPlen]; omega)
    have htail_m : P.vertices.tail[m - 1]'(by
        rw [List.length_tail, P.length_vertices, hPlen]; omega) = P.getVert m := by
      rw [walk_tail_getElem_eq_getVert]; congr 1; omega
    rw [htail_m, show m - 1 + 1 = m by omega] at hsp_v
    rw [walk_vertices_append_eq]
    simp only [q₁, q₂, Walk.vertices_reverse,
      walkSubsegment_pos_vertices_eq P 1 (m - 1) le_rfl (by omega) (by omega), Walk.vertices_cons,
      List.tail_cons, walkDrop_pos_vertices_eq P (m + 1) (by omega) (by omega), Nat.sub_self,
      List.drop_zero, Nat.add_sub_cancel]
    conv_rhs => rw [hsp_v]
    rw [List.perm_iff_count]
    intro a; simp only [List.count_append, List.count_cons, List.count_reverse]; omega
  have hQe : Q.edges.Perm P.edges := by
    have hsp1 := list_split_two P.edges (m := m - 1) (by omega) (by rw [P.length_edges]; omega)
    rw [show m - 1 + 1 = m by omega] at hsp1
    have hmlt : 0 < (P.edges.drop m).length := by
      rw [List.length_drop, P.length_edges, hPlen]; omega
    have hdrop_eq := list_eq_zero_cons_drop_one (P.edges.drop m) hmlt
    have hget_m : (P.edges.drop m)[0]'hmlt = em1 := by simp [em1]
    rw [hget_m, List.drop_drop] at hdrop_eq; rw [hdrop_eq] at hsp1
    simp only [Q, q₁, q₂, Walk.edges_append, Walk.edges_reverse,
      edges_walkSubsegment, Walk.edges_cons, edges_walkDrop]
    conv_rhs => rw [hsp1]
    dsimp only [e₁, em, em1]
    rw [List.perm_iff_count]
    intro f; simp only [List.count_append, List.count_cons, List.count_reverse]; omega
  have hQ : Q.IsPath :=
    ⟨hQv.nodup_iff.mpr (List.nodup_cons.mpr ⟨hx_not_tail, hP.1.tail⟩), hQe.nodup_iff.mpr hP.2⟩
  have hQlen : Q.length = k := by rw [← Q.length_edges, hQe.length_eq, P.length_edges, hPlen]
  exact fun f hf ↦ hQe.mem_iff.mp (hterm Q hQ hQlen hf)

-- Pairwise disjoint step sets with `(A s).ncard = r - 1`.
private lemma shortPath_case2_allDisjoint {H : Hypergraph V} (hV : V(H).Finite) {r k s : ℕ}
    (hr : 3 ≤ r) (hu : H.IsUniform r) (hk : maxBergePathLength H = k) (hk1 : 1 < k)
    (hkr : k ≤ r)
    (hterm : ∀ ⦃a b : V⦄ (q : H.Walk a b),
      q.IsPath → q.length = k → H.incEdges a ⊆ {e : Set V | e ∈ q.edges})
    {u v : V} {P : H.Walk u v} (hP : P.IsPath) (hPlen : P.length = k)
    {idxFinset : Finset ℕ} (hs1 : 1 ≤ s) (hidx_card : idxFinset.card = s + 1)
    (hidx_iff : ∀ m, m ∈ idxFinset ↔
      (1 ≤ m ∧ m ≤ k) ∧ P.getVert m ∈ P.edges[0]'(by rw [P.length_edges, hPlen]; omega))
    (hmin_sdiff : ∀ j ≤ s,
      (P.edges[0]'(by rw [P.length_edges, hPlen]; omega) \
        ({x : V | x ∈ P.vertices} \ {u})).ncard ≤
      (P.edges.getD (sortedIdx idxFinset j - 1) ∅ \
        ({x : V | x ∈ P.vertices} \ {u})).ncard)
    {A : ℕ → Set V}
    (hA_disj_union : ∀ j < s, A (j + 1) =
      A j ∪ (P.edges.getD (sortedIdx idxFinset (j + 1) - 1) ∅ \
        ({x : V | x ∈ P.vertices} \ {u})))
    (hdisj_all : ∀ j < s, Disjoint (A j)
      (P.edges.getD (sortedIdx idxFinset (j + 1) - 1) ∅ \
        ({x : V | x ∈ P.vertices} \ {u})))
    (hA_subV : A s ⊆ V(H)) (hA_fin : ∀ j ≤ s, (A j).Finite)
    (hA_disjW : Disjoint (A s) ({x : V | x ∈ P.vertices} \ {u}))
    (hA_inc : incEdgesSet H (A s) ⊆ {e : Set V | e ∈ P.edges})
    (hA_step_eq : ∀ j < s, (A (j + 1)).ncard = (A j).ncard + 1)
    (hAs_card : (A s).ncard = r - 1) : HasShortPathCase r k H := by
  let W : Set V := {x : V | x ∈ P.vertices} \ {u}
  let e₁ := P.edges[0]'(by rw [P.length_edges, hPlen]; omega)
  have he₁_mem : e₁ ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  obtain ⟨hW_fin, hW_card₀⟩ := sdiff_start_finite_and_ncard hP
  have hW_card : W.ncard = k := hW_card₀.trans hPlen
  have hinc_v := incEdges_end_subset_of_hterm hterm hP hPlen
  have hsdiff_one_succ : ∀ j < s,
      (P.edges.getD (sortedIdx idxFinset (j + 1) - 1) ∅ \ W).ncard = 1 := fun j hj ↦ by
    have hidx_mem := (hidx_iff _).mp (sortedIdx_mem (F := idxFinset) (j := j + 1) (by omega))
    have hgetD : P.edges.getD (sortedIdx idxFinset (j + 1) - 1) ∅ =
        P.edges[sortedIdx idxFinset (j + 1) - 1]'(by rw [P.length_edges, hPlen]; omega) :=
      list_getD_eq_getElem _ _ _ _
    have hfin_e : (P.edges.getD (sortedIdx idxFinset (j + 1) - 1) ∅ \ W).Finite := by
      rw [hgetD]; exact (hu.finite_of_mem (P.mem_edgeSet_of_mem_edges (List.getElem_mem _))).sdiff
    have hcard_u := Set.ncard_union_eq (hdisj_all j hj) (hA_fin j (by omega)) hfin_e
    dsimp only [W] at hcard_u ⊢
    rw [← hA_disj_union j hj, hA_step_eq j hj] at hcard_u; omega
  have he₁_sdiff_one : (e₁ \ W).ncard = 1 := by
    have hle := hmin_sdiff 1 hs1
    have h1 := hsdiff_one_succ 0 (by omega)
    rw [Nat.zero_add] at h1
    have hu_in : u ∈ e₁ \ W :=
      ⟨by simpa [e₁, Walk.getVert_zero] using (walk_getVert_adj_getEdge P ⟨0, by omega⟩).1,
        fun h ↦ h.2 rfl⟩
    have hpos := Set.Nonempty.ncard_pos (hu.finite_of_mem he₁_mem).sdiff ⟨u, hu_in⟩
    dsimp only [e₁, W] at hle h1 hpos ⊢; omega
  have hsdiff_one_all : ∀ j ≤ s,
      (P.edges.getD (sortedIdx idxFinset j - 1) ∅ \ W).ncard = 1 := fun j hj ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hpos
    · have h1_mem : 1 ∈ idxFinset := (hidx_iff 1).mpr
        ⟨⟨le_rfl, by omega⟩, (walk_getVert_adj_getEdge P ⟨0, by omega⟩).2.1⟩
      have h0 : sortedIdx idxFinset 0 = 1 := sortedIdx_zero_eq_one h1_mem
        fun m hm ↦ ((hidx_iff m).mp hm).1.1
      rw [h0, Nat.sub_self, list_getD_eq_getElem _ _ _ (by rw [P.length_edges, hPlen]; omega)]
      exact he₁_sdiff_one
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact hsdiff_one_succ j' (by omega)
  have he₁_inter_card : (e₁ ∩ W).ncard = r - 1 := by
    have hsum := Set.ncard_inter_add_ncard_sdiff_eq_ncard e₁ W (hu.finite_of_mem he₁_mem)
    rw [he₁_sdiff_one, hu.ncard_eq he₁_mem] at hsum; omega
  have hr_m1_le_k : r - 1 ≤ k := by
    calc r - 1 = (e₁ ∩ W).ncard := he₁_inter_card.symm
      _ ≤ W.ncard := Set.ncard_le_ncard Set.inter_subset_right hW_fin
      _ = k := hW_card
  rcases eq_or_lt_of_le hkr with rfl | hk_lt_r
  · let S : Set V := insert v (A s)
    have hv_not_As : v ∉ A s :=
      fun hvA ↦ Set.disjoint_left.mp hA_disjW hvA (end_mem_sdiff_start hP (by omega))
    have hScard : S.ncard = k := by
      rw [Set.ncard_insert_of_notMem hv_not_As (hA_fin s le_rfl), hAs_card]; omega
    have hincS : incEdgesSet H S ⊆ {e : Set V | e ∈ P.edges} := by
      simp only [S, incEdgesSet_insert]; exact Set.union_subset hinc_v hA_inc
    obtain ⟨hEf, hEc⟩ := isPath_edges_finite_and_ncard hP
    refine ⟨S, Set.insert_subset P.end_mem hA_subV, Set.insert_nonempty v (A s), fun e he ↦
      (edgeBergePathWeight_eq_maxBergePathLength_of_mem_longest hV hP
        (hPlen.trans hk.symm) (hincS he)).trans hk, ?_⟩
    rw [shortPathGoodSetCase_iff]
    exact Or.inl ⟨rfl, hScard, (Set.ncard_le_ncard hincS hEf).trans (hEc.trans hPlen).le⟩
  · have hk_eq : k = r - 1 := by omega
    have he₁W_eq : e₁ ∩ W = W := Set.eq_of_subset_of_ncard_le Set.inter_subset_right
      (by rw [hW_card, he₁_inter_card, hk_eq]) hW_fin
    have hW_sub_e₁ : W ⊆ e₁ := fun x hx ↦ (he₁W_eq ▸ hx).1
    have hall_sdiff_ne : ∀ m (hm1 : 1 ≤ m) (hmk : m ≤ k),
        (P.edges[m - 1]'(by rw [P.length_edges, hPlen]; omega) \ W).Nonempty :=
      fun m hm1 hmk ↦ by
        have hm_idx : m ∈ idxFinset := (hidx_iff m).mpr
          ⟨⟨hm1, hmk⟩, hW_sub_e₁ (getVert_mem_sdiff_start hP hm1 (by rw [hPlen]; exact hmk))⟩
        obtain ⟨j, hj_lt, hj_eq⟩ := exists_sortedIdx_eq hm_idx
        have h1 := hsdiff_one_all j (by omega)
        rw [hj_eq, list_getD_eq_getElem _ _ _ (by rw [P.length_edges, hPlen]; omega)] at h1
        exact Set.nonempty_of_ncard_ne_zero (by omega)
    have hinc_W : incEdgesSet H W ⊆ {e : Set V | e ∈ P.edges} := by
      intro f hf
      obtain ⟨hfE, x, hxf, hxW⟩ := mem_incEdgesSet_iff.mp hf
      obtain ⟨m, hmI, rfl⟩ := exists_getVert_of_mem_sdiff_start hPlen hxW
      rw [Finset.mem_Icc] at hmI
      rcases eq_or_lt_of_le hmI.2 with rfl | hm_lt_k
      · have hvk : P.getVert m = v := by rw [← hPlen, walk_getVert_length]
        rw [hvk] at hxf; exact hinc_v ⟨hfE, hxf⟩
      · obtain ⟨um, hum_em, hum_notW⟩ := hall_sdiff_ne (m + 1) (by omega) (by omega)
        have hum_not_tail : um ∉ P.vertices.tail :=
          fun ht ↦ hum_notW ((mem_sdiff_start_iff_mem_tail hP).mpr ht)
        let em := P.edges[m]'(by rw [P.length_edges, hPlen]; omega)
        have hem_mem : em ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
        have hum_ne : um ≠ P.getVert (m + 1) :=
          fun hEq ↦ hum_notW (hEq ▸ getVert_mem_sdiff_start hP (by omega) (by rw [hPlen]; omega))
        let q₁ : H.Walk um v := Walk.cons em hem_mem hum_em
          ((walk_getVert_adj_getEdge P ⟨m, by rw [hPlen]; omega⟩).2.1) hum_ne
          (walkDrop P (m + 1) (by rw [hPlen]; omega))
        have hv1_e₁ : P.getVert 1 ∈ e₁ := (walk_getVert_adj_getEdge P ⟨0, by omega⟩).2.1
        let q₂ : H.Walk v (P.getVert m) := Walk.cons e₁ he₁_mem
          (hW_sub_e₁ (end_mem_sdiff_start hP (by omega))) hv1_e₁
          (getVert_ne_end_of_lt hP (m := 1) (by omega)).symm
          (walkSubsegment P 1 m hmI.1 (by rw [hPlen]; omega))
        let Q := q₁.append q₂
        have hQv : Q.vertices.Perm (um :: P.vertices.tail) := by
          rw [walk_vertices_append_eq]
          simp only [q₁, q₂, Walk.vertices_cons, List.cons_append, List.tail_cons,
            walkDrop_pos_vertices_eq P (m + 1) (by omega) (by rw [hPlen]; omega),
            walkSubsegment_pos_vertices_eq P 1 m le_rfl hmI.1 (by rw [hPlen]; omega),
            Nat.add_sub_cancel, Nat.sub_self, List.drop_zero]
          exact List.Perm.cons um (List.perm_append_comm.trans (by rw [List.take_append_drop]))
        have hQe : Q.edges.Perm P.edges := by
          have hsp := list_split_two P.edges hmI.1 (by rw [P.length_edges]; omega)
          simp only [Q, q₁, q₂, em, e₁, Walk.edges_append, Walk.edges_cons, edges_walkDrop,
            edges_walkSubsegment]
          conv_rhs => rw [hsp]
          exact List.perm_append_comm
        have hQ : Q.IsPath :=
          ⟨hQv.nodup_iff.mpr (List.nodup_cons.mpr ⟨hum_not_tail, hP.1.tail⟩),
            hQe.nodup_iff.mpr hP.2⟩
        have hQlen : Q.length = k := by
          rw [← Q.length_edges, hQe.length_eq, P.length_edges, hPlen]
        exact hQe.mem_iff.mp (incEdges_end_subset_of_hterm hterm hQ hQlen ⟨hfE, hxf⟩)
    refine shortPath_of_subset_path_edges_of_ge_succ hV hk hk1 hkr hP hPlen
      (Set.union_subset (fun x (hx : x ∈ W) ↦ P.mem_vertexSet_of_mem_vertices hx.1) hA_subV) ?_ ?_
    · rw [Set.ncard_union_eq hA_disjW.symm hW_fin (hA_fin s le_rfl), hW_card, hAs_card, hk_eq]
      omega
    · rw [incEdgesSet_union]; exact Set.union_subset hinc_W hA_inc

-- Overlap at the first two edges (`e₂ \ W = e₁ \ W`): swaps `e₁, e₂` into `P'` and runs the
-- augmented `(s + 2)`-step sequence.
private lemma shortPath_case2_firstTwoOverlap {H : Hypergraph V} (hV : V(H).Finite)
    {r k s : ℕ} (hr : 3 ≤ r) (hu : H.IsUniform r) (hconn : H.IsConnected)
    (hk : maxBergePathLength H = k) (hk1 : 1 < k) (hkr : k ≤ r)
    (hterm : ∀ ⦃a b : V⦄ (q : H.Walk a b),
      q.IsPath → q.length = k → H.incEdges a ⊆ {e : Set V | e ∈ q.edges})
    {u v : V} {P : H.Walk u v} (hP : P.IsPath) (hPlen : P.length = k)
    {idxFinset : Finset ℕ} (hidx_card : idxFinset.card = s + 1)
    (hidx_iff : ∀ m, m ∈ idxFinset ↔
      (1 ≤ m ∧ m ≤ k) ∧ P.getVert m ∈ P.edges[0]'(by rw [P.length_edges, hPlen]; omega))
    (he₁_inter_card : (P.edges[0]'(by rw [P.length_edges, hPlen]; omega) ∩
      ({x : V | x ∈ P.vertices} \ {u})).ncard = s + 1)
    (hsdiff_ne : ∀ m ∈ idxFinset,
      (P.edges.getD (m - 1) ∅ \ ({x : V | x ∈ P.vertices} \ {u})).Nonempty)
    (hsdiff_inc : ∀ m ∈ idxFinset,
      incEdgesSet H (P.edges.getD (m - 1) ∅ \ ({x : V | x ∈ P.vertices} \ {u})) ⊆
        {e : Set V | e ∈ P.edges})
    (hv2_e₁ : P.getVert 2 ∈ P.edges[0]'(by rw [P.length_edges, hPlen]; omega))
    (he₂_sdiff_eq : P.edges[1]'(by rw [P.length_edges, hPlen]; omega) \
      ({x : V | x ∈ P.vertices} \ {u}) =
      P.edges[0]'(by rw [P.length_edges, hPlen]; omega) \
      ({x : V | x ∈ P.vertices} \ {u})) : HasShortPathCase r k H := by
  let W : Set V := {x : V | x ∈ P.vertices} \ {u}
  let e₁ := P.edges[0]'(by rw [P.length_edges, hPlen]; omega)
  let e₂ := P.edges[1]'(by rw [P.length_edges, hPlen]; omega)
  have he₁_mem : e₁ ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  have he₂_mem : e₂ ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  have he₂_ne_e₁ : e₂ ≠ e₁ := fun hEq ↦ by
    have := (List.Nodup.getElem_inj_iff hP.2).mp hEq; omega
  have hex_vt : ∃ z ∈ e₂ ∩ W, z ∉ e₁ := by
    by_contra hsub; push Not at hsub
    have he₂_sub : e₂ ⊆ e₁ := fun z hz ↦ by
      by_cases hzW : z ∈ W
      · exact hsub z ⟨hz, hzW⟩
      · have hz_sdiff : z ∈ e₂ \ W := ⟨hz, hzW⟩; rw [he₂_sdiff_eq] at hz_sdiff; exact hz_sdiff.1
    exact he₂_ne_e₁ (Set.eq_of_subset_of_ncard_le he₂_sub
      (by rw [hu.ncard_eq he₁_mem, hu.ncard_eq he₂_mem]) (hu.finite_of_mem he₁_mem))
  obtain ⟨zt, ⟨hzt_e₂, hzt_W⟩, hzt_not_e₁⟩ := hex_vt
  obtain ⟨t, htI, rfl⟩ := exists_getVert_of_mem_sdiff_start hPlen hzt_W
  rw [Finset.mem_Icc] at htI
  have hv1_e₁ : P.getVert 1 ∈ e₁ := (walk_getVert_adj_getEdge P ⟨0, by omega⟩).2.1
  have ht3 : 3 ≤ t := by
    have ht_ne1 : t ≠ 1 := fun hEq ↦ hzt_not_e₁ (hEq ▸ hv1_e₁)
    have ht_ne2 : t ≠ 2 := fun hEq ↦ hzt_not_e₁ (hEq ▸ hv2_e₁)
    omega
  have hu_e₂W : u ∈ e₂ \ W := by
    rw [he₂_sdiff_eq]
    exact ⟨by simpa [e₁, Walk.getVert_zero] using (walk_getVert_adj_getEdge P ⟨0, by omega⟩).1,
      fun h ↦ h.2 rfl⟩
  have hv1_e₂ : P.getVert 1 ∈ e₂ := (walk_getVert_adj_getEdge P ⟨1, by omega⟩).1
  let P' : H.Walk u v :=
    Walk.cons e₂ he₂_mem hu_e₂W.1 hv1_e₂
      (fun hEq ↦ hu_e₂W.2 (hEq ▸ getVert_mem_sdiff_start hP le_rfl (by omega)))
      (Walk.cons e₁ he₁_mem hv1_e₁ hv2_e₁
        (isPath_getVert_ne hP (a := 1) (b := 2) (by omega) (by omega) (by decide))
        (walkDrop P 2 (by omega)))
  have hP'_v : P'.vertices = P.vertices := by
    simp only [P', Walk.vertices_cons, walkDrop_pos_vertices_eq P 2 (by omega) (by omega)]
    conv_rhs => rw [P.vertices_eq_cons_tail]
    congr 1
    have h0 : 0 < P.vertices.tail.length := by
      rw [List.length_tail, P.length_vertices, hPlen]; omega
    simpa [walk_tail_getElem_eq_getVert P 0 h0] using
      (list_eq_zero_cons_drop_one P.vertices.tail h0).symm
  have hP'_e_eq : P'.edges = e₂ :: e₁ :: P.edges.drop 2 := by
    simp [P', Walk.edges_cons, edges_walkDrop]
  have hP_e_eq : P.edges = e₁ :: e₂ :: P.edges.drop 2 := by
    have h1 := list_eq_zero_cons_drop_one P.edges (by rw [P.length_edges, hPlen]; omega)
    have h1lt : 0 < (P.edges.drop 1).length := by
      rw [List.length_drop, P.length_edges, hPlen]; omega
    have h2 := list_eq_zero_cons_drop_one (P.edges.drop 1) h1lt
    have hget1 : (P.edges.drop 1)[0]'h1lt = e₂ := by simp [e₂]
    rw [hget1, List.drop_drop] at h2
    exact h1.trans (congrArg (e₁ :: ·) h2)
  have hP'_e_perm : P'.edges.Perm P.edges := by
    rw [hP'_e_eq, hP_e_eq]; exact List.Perm.swap e₁ e₂ (P.edges.drop 2)
  have hP' : P'.IsPath := ⟨hP'_v ▸ hP.1, hP'_e_perm.nodup_iff.mpr hP.2⟩
  have hP'len : P'.length = k := by
    rw [← P'.length_edges, hP'_e_perm.length_eq, P.length_edges, hPlen]
  have hW'_eq : {y : V | y ∈ P'.vertices} \ {u} = W := by simp [W, hP'_v]
  have hP'_getVert : ∀ m ≤ k, P'.getVert m = P.getVert m := fun m hmk ↦ by
    have hm_lt' : m < P'.vertices.length := by rw [P'.length_vertices, hP'len]; omega
    rw [← walk_vertices_getElem_eq_getVert P' m hm_lt',
      list_getElem_congr hP'_v m hm_lt', walk_vertices_getElem_eq_getVert P m (hP'_v ▸ hm_lt')]
  have hP'_edge_ge3 : ∀ m (hm3 : 3 ≤ m) (hmk : m ≤ k),
      P'.edges[m - 1]'(by rw [P'.length_edges, hP'len]; omega) =
        P.edges[m - 1]'(by rw [P.length_edges, hPlen]; omega) := fun m hm3 hmk ↦ by
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 3 := ⟨m - 3, by omega⟩
    have hd : d < (P.edges.drop 2).length := by
      rw [List.length_drop, P.length_edges, hPlen]; omega
    have hlt' : d + 2 < P'.edges.length := by rw [P'.length_edges, hP'len]; omega
    have h1 : P'.edges[d + 2]'hlt' = (P.edges.drop 2)[d]'hd := by
      rw [list_getElem_congr hP'_e_eq (d + 2) hlt']
      simp only [List.getElem_cons_succ]
    have h2 : (P.edges.drop 2)[d]'hd =
        P.edges[d + 2]'(by rw [P.length_edges, hPlen]; omega) := by
      simp [Nat.add_comm 2 d]
    exact h1.trans h2
  have hvt_P' : P'.getVert t ∈ P'.edges[0]'(by rw [P'.length_edges, hP'len]; omega) ∩
      ({y : V | y ∈ P'.vertices} \ {u}) := by
    rw [hP'_getVert t htI.2, hW'_eq]
    have he0 : P'.edges[0]'(by rw [P'.length_edges, hP'len]; omega) = e₂ := by simp [P']
    rw [he0]; exact ⟨hzt_e₂, hzt_W⟩
  let et := P.edges[t - 1]'(by rw [P.length_edges, hPlen]; omega)
  by_cases het_empty : et \ W = ∅
  · obtain ⟨hW_fin, hW_card⟩ := sdiff_start_finite_and_ncard hP
    have het_mem : et ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
    have hr_le_k : r ≤ k := by
      calc r = et.ncard := (hu.ncard_eq het_mem).symm
        _ ≤ W.ncard := Set.ncard_le_ncard (Set.sdiff_eq_empty.mp het_empty) hW_fin
        _ = k := hW_card.trans hPlen
    have het'_empty : P'.edges[t - 1]'(by rw [P'.length_edges, hP'len]; omega) \
        ({y : V | y ∈ P'.vertices} \ {u}) = ∅ := by rwa [hP'_edge_ge3 t ht3 htI.2, hW'_eq]
    obtain ⟨z₀, c, hc_cyc, hclen⟩ :=
      exists_bergeCycle_ge_of_mem_firstEdge_subset hu hP' hP'len (by omega) htI.2 hvt_P' het'_empty
    exact shortPath_of_bergeCycle_ge hV hr hu hconn hk (by omega) hc_cyc hclen
  · have het_ne : (et \ W).Nonempty := Set.nonempty_iff_ne_empty.mpr het_empty
    have het'_ne : (P'.edges[t - 1]'(by rw [P'.length_edges, hP'len]; omega) \
        ({y : V | y ∈ P'.vertices} \ {u})).Nonempty := by rwa [hP'_edge_ge3 t ht3 htI.2, hW'_eq]
    have het_inc : incEdgesSet H (et \ W) ⊆ {e : Set V | e ∈ P.edges} := by
      have hinc' := (incEdgesSet_sdiff_subset_of_mem_firstEdge hterm hP' hP'len
        (by omega) htI.2 hvt_P' het'_ne).2
      rw [hP'_edge_ge3 t ht3 htI.2, hW'_eq] at hinc'
      exact fun f hf ↦ hP'_e_perm.mem_iff.mp (hinc' hf)
    let idxB : Finset ℕ := insert t idxFinset
    have ht_not_idx : t ∉ idxFinset := fun hm ↦ hzt_not_e₁ ((hidx_iff t).mp hm).2
    have hidxB_card : idxB.card = (s + 1) + 1 := by
      rw [Finset.card_insert_of_notMem ht_not_idx, hidx_card]
    have h1_idxB : 1 ∈ idxB :=
      Finset.mem_insert_of_mem ((hidx_iff 1).mpr ⟨⟨le_rfl, by omega⟩, hv1_e₁⟩)
    have hidxB_bounds : ∀ m ∈ idxB, 1 ≤ m ∧ m ≤ k := fun m hm ↦ by
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact ⟨by omega, htI.2⟩
      · exact ((hidx_iff m).mp hm').1
    have hget_t : P.edges.getD (t - 1) ∅ = et :=
      list_getD_eq_getElem _ _ _ (by rw [P.length_edges, hPlen]; omega)
    have hB_claims := mkStepSeq_claims hV hu hP hPlen (W := W) rfl hidxB_card h1_idxB hidxB_bounds
      (fun m hm ↦ by
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · rwa [hget_t]
        · exact hsdiff_ne m hm')
      (fun m hm ↦ by
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · rwa [hget_t]
        · exact hsdiff_inc m hm')
      (fun m₁ hm₁ m₂ hm₂ hlt hinter ↦ by
        obtain ⟨hb₁1, hb₁k⟩ := hidxB_bounds m₁ hm₁
        obtain ⟨hb₂1, hb₂k⟩ := hidxB_bounds m₂ hm₂
        rw [list_getD_eq_getElem _ _ _ (by rw [P.length_edges, hPlen]; omega),
          list_getD_eq_getElem _ _ _ (by rw [P.length_edges, hPlen]; omega)] at hinter
        rcases Finset.mem_insert.mp hm₁ with rfl | hm₁_idx
        · have hinter' :
              ((P'.edges[m₁ - 1]'(by rw [P'.length_edges, hP'len]; omega) ∩
                P'.edges[m₂ - 1]'(by rw [P'.length_edges, hP'len]; omega)) \
                ({y : V | y ∈ P'.vertices} \ {u})).Nonempty := by
            rwa [hP'_edge_ge3 m₁ ht3 hb₁k, hP'_edge_ge3 m₂ (by omega) hb₂k, hW'_eq]
          have hinc' := incEdges_pred_subset_of_mem_firstEdge_inter hterm hP' hP'len
            hb₁1 hlt hb₂k hvt_P' hinter'
          rw [hP'_getVert (m₂ - 1) (by omega)] at hinc'
          exact fun f hf ↦ hP'_e_perm.mem_iff.mp (hinc' hf)
        · exact incEdges_pred_subset_of_mem_firstEdge_inter hterm hP hPlen hb₁1 hlt hb₂k
            ⟨((hidx_iff m₁).mp hm₁_idx).2,
              getVert_mem_sdiff_start hP hb₁1 (by rw [hPlen]; exact hb₁k)⟩ hinter)
      false
    obtain ⟨hBs_subV, hBs_fin, hBs_interW, -, hBs_inc, hBs_steps⟩ := hB_claims (s + 1) le_rfl
    have hB_lb : ∀ l ≤ s + 1,
        (mkStepSeq P W idxB false 0).ncard + l ≤ (mkStepSeq P W idxB false l).ncard := by
      intro l hl; induction l with
      | zero => omega
      | succ l ih => have := ih (by omega); have := hBs_steps l (by omega); omega
    have hB0_eq : mkStepSeq P W idxB false 0 = e₁ \ W := by
      have hjb0 : sortedIdx idxB 0 = 1 :=
        sortedIdx_zero_eq_one h1_idxB (fun m hm ↦ (hidxB_bounds m hm).1)
      rw [mkStepSeq_zero, hjb0, Nat.sub_self,
        list_getD_eq_getElem _ _ _ (by rw [P.length_edges, hPlen]; omega)]
    have hBs_ge_r : r ≤ (mkStepSeq P W idxB false (s + 1)).ncard := by
      have hlb := hB_lb (s + 1) le_rfl
      have hsum := Set.ncard_inter_add_ncard_sdiff_eq_ncard e₁ W (hu.finite_of_mem he₁_mem)
      dsimp only [e₁, W] at hsum hB0_eq
      rw [hB0_eq] at hlb; rw [he₁_inter_card, hu.ncard_eq he₁_mem] at hsum; omega
    have hv_not_Bs : v ∉ mkStepSeq P W idxB false (s + 1) := fun hvB ↦ by
      obtain ⟨m, _, hms1, hEq⟩ := hBs_interW v ⟨hvB, end_mem_sdiff_start hP (by omega)⟩
      obtain ⟨hmb1, hmbk⟩ := hidxB_bounds _ (sortedIdx_mem (F := idxB) (j := m) (by omega))
      exact getVert_ne_end_of_lt hP (m := sortedIdx idxB m - 1) (by rw [hPlen]; omega) hEq.symm
    exact shortPath_insert_end hV hk hk1 hkr hterm hP hPlen hBs_subV hBs_fin hBs_ge_r hv_not_Bs
      hBs_inc

-- Multi-intersection regime: `2 ≤ (e₁ ∩ W).ncard`.
private lemma shortPath_case2_many {H : Hypergraph V} (hV : V(H).Finite) {r k : ℕ}
    (hr : 3 ≤ r) (hu : H.IsUniform r) (hconn : H.IsConnected) (hk : maxBergePathLength H = k)
    (hk1 : 1 < k) (hkr : k ≤ r)
    (hterm : ∀ ⦃a b : V⦄ (q : H.Walk a b),
      q.IsPath → q.length = k → H.incEdges a ⊆ {e : Set V | e ∈ q.edges})
    {u v : V} {P : H.Walk u v} (hP : P.IsPath) (hPlen : P.length = k)
    (hmin : ∀ ⦃a b : V⦄ (Q : H.Walk a b) (_hQ : Q.IsPath) (hQlen : Q.length = k),
      (P.edges[0]'(by rw [P.length_edges, hPlen]; omega) \
        ({x : V | x ∈ P.vertices} \ {u})).ncard ≤
      (Q.edges[0]'(by rw [Q.length_edges, hQlen]; omega) \
        ({x : V | x ∈ Q.vertices} \ {a})).ncard)
    (hcard_ge2 : 2 ≤ (P.edges[0]'(by rw [P.length_edges, hPlen]; omega) ∩
      ({x : V | x ∈ P.vertices} \ {u})).ncard) : HasShortPathCase r k H := by
  classical
  let W : Set V := {x : V | x ∈ P.vertices} \ {u}
  let e₁ := P.edges[0]'(by rw [P.length_edges, hPlen]; omega)
  have he₁_mem : e₁ ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
  let idxFinset : Finset ℕ := (Finset.Icc 1 k).filter (fun m ↦ P.getVert m ∈ e₁)
  have hidx_iff : ∀ m, m ∈ idxFinset ↔ (1 ≤ m ∧ m ≤ k) ∧ P.getVert m ∈ e₁ := fun m ↦ by
    simp [idxFinset, Finset.mem_Icc]
  have hidx_img : ((idxFinset.image (fun m ↦ P.getVert m) : Finset V) : Set V) = e₁ ∩ W := by
    ext x
    rw [Finset.coe_image, Set.mem_image]
    constructor
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨⟨hm1, hmk⟩, hme₁⟩ := (hidx_iff m).mp (Finset.mem_coe.mp hm)
      exact ⟨hme₁, getVert_mem_sdiff_start hP hm1 (by rw [hPlen]; exact hmk)⟩
    · rintro ⟨hxe₁, hxW⟩
      obtain ⟨m, hmI, rfl⟩ := exists_getVert_of_mem_sdiff_start hPlen hxW
      exact ⟨m, Finset.mem_coe.mpr ((hidx_iff m).mpr ⟨Finset.mem_Icc.mp hmI, hxe₁⟩), rfl⟩
  have hidx_card_eq : idxFinset.card = (e₁ ∩ W).ncard := by
    rw [← hidx_img, Set.ncard_coe_finset, Finset.card_image_of_injOn]
    intro a ha b hb hEq
    have ha' := (hidx_iff a).mp (Finset.mem_coe.mp ha)
    have hb' := (hidx_iff b).mp (Finset.mem_coe.mp hb)
    exact isPath_getVert_inj hP (by rw [hPlen]; omega) (by rw [hPlen]; omega) hEq
  let s : ℕ := idxFinset.card - 1
  have hs1 : 1 ≤ s := by
    have : 2 ≤ idxFinset.card := by dsimp only [e₁, W] at hidx_card_eq; omega
    omega
  have hidx_card : idxFinset.card = s + 1 := by omega
  let i : ℕ → ℕ := sortedIdx idxFinset
  let edgeAt (m : ℕ) : Set V := P.edges.getD (m - 1) ∅
  have hi_bounds : ∀ j ≤ s, 1 ≤ i j ∧ i j ≤ k ∧ P.getVert (i j) ∈ e₁ ∩ W := fun j hj ↦ by
    obtain ⟨⟨hb1, hbk⟩, hve⟩ :=
      (hidx_iff _).mp (sortedIdx_mem (F := idxFinset) (j := j) (by omega))
    exact ⟨hb1, hbk, hve, getVert_mem_sdiff_start hP hb1 (by rw [hPlen]; exact hbk)⟩
  have h1_idx : 1 ∈ idxFinset :=
    (hidx_iff 1).mpr ⟨⟨le_rfl, by omega⟩, (walk_getVert_adj_getEdge P ⟨0, by omega⟩).2.1⟩
  have hi0 : i 0 = 1 := sortedIdx_zero_eq_one h1_idx (fun m hm ↦ ((hidx_iff m).mp hm).1.1)
  by_cases hex_empty : ∃ m ∈ idxFinset, edgeAt m \ W = ∅
  · obtain ⟨m, hm_idx, hm_empty⟩ := hex_empty
    obtain ⟨⟨hm1, hmk⟩, hm_e₁⟩ := (hidx_iff m).mp hm_idx
    dsimp only [edgeAt] at hm_empty
    rw [list_getD_eq_getElem _ _ _ (by rw [P.length_edges, hPlen]; omega)] at hm_empty
    have hem_mem : P.edges[m - 1]'(by rw [P.length_edges, hPlen]; omega) ∈ E(H) :=
      P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
    obtain ⟨hW_fin, hW_card⟩ := sdiff_start_finite_and_ncard hP
    have hr_le_k : r ≤ k := by
      calc r = (P.edges[m - 1]'(by rw [P.length_edges, hPlen]; omega)).ncard :=
            (hu.ncard_eq hem_mem).symm
        _ ≤ W.ncard := Set.ncard_le_ncard (Set.sdiff_eq_empty.mp hm_empty) hW_fin
        _ = k := hW_card.trans hPlen
    obtain ⟨z₀, c, hc_cyc, hclen⟩ := exists_bergeCycle_ge_of_mem_firstEdge_subset hu hP hPlen
      hm1 hmk ⟨hm_e₁, getVert_mem_sdiff_start hP hm1 (by rw [hPlen]; exact hmk)⟩ hm_empty
    exact shortPath_of_bergeCycle_ge hV hr hu hconn hk (by omega) hc_cyc hclen
  · have hsdiff_ne : ∀ m ∈ idxFinset, (edgeAt m \ W).Nonempty := fun m hm ↦
      Set.nonempty_iff_ne_empty.mpr fun h0 ↦ hex_empty ⟨m, hm, h0⟩
    have hsdiff_reroute : ∀ m ∈ idxFinset,
        (e₁ \ W).ncard ≤ (edgeAt m \ W).ncard ∧
        incEdgesSet H (edgeAt m \ W) ⊆ {e : Set V | e ∈ P.edges} := fun m hm ↦ by
      obtain ⟨⟨hm1, hmk⟩, hm_e₁⟩ := (hidx_iff m).mp hm
      have hgetD : edgeAt m = P.edges[m - 1]'(by rw [P.length_edges, hPlen]; omega) :=
        list_getD_eq_getElem _ _ _ _
      obtain ⟨⟨a, b, Q, hQ, hQlen, hQfirst, -, hQW⟩, hinc_m⟩ :=
        incEdgesSet_sdiff_subset_of_mem_firstEdge hterm hP hPlen hm1 hmk
          ⟨hm_e₁, getVert_mem_sdiff_start hP hm1 (by rw [hPlen]; exact hmk)⟩
          (hgetD ▸ hsdiff_ne m hm)
      have hQ0_lt : 0 < Q.edges.length := by rw [Q.length_edges, hQlen]; omega
      rw [List.getElem?_eq_getElem hQ0_lt, Option.some.injEq] at hQfirst
      have hle := hmin Q hQ hQlen
      dsimp only [e₁, W] at hQfirst hQW hgetD ⊢
      rw [hQfirst, hQW, ← hgetD] at hle
      exact ⟨hle, hgetD ▸ hinc_m⟩
    have hA0_eq : mkStepSeq P W idxFinset true 0 = e₁ \ W := by
      rw [mkStepSeq_zero, show sortedIdx idxFinset 0 = 1 from hi0, Nat.sub_self,
        list_getD_eq_getElem _ _ _ (by rw [P.length_edges, hPlen]; omega)]
    have hA_claims := mkStepSeq_claims hV hu hP hPlen (W := W) rfl hidx_card h1_idx
      (fun m hm ↦ ((hidx_iff m).mp hm).1) hsdiff_ne (fun m hm ↦ (hsdiff_reroute m hm).2)
      (fun m₁ hm₁ m₂ hm₂ hlt hinter ↦ by
        obtain ⟨⟨hb₁1, hb₁k⟩, hm₁_e₁⟩ := (hidx_iff m₁).mp hm₁
        obtain ⟨⟨hb₂1, hb₂k⟩, -⟩ := (hidx_iff m₂).mp hm₂
        rw [list_getD_eq_getElem _ _ _ (by rw [P.length_edges, hPlen]; omega),
          list_getD_eq_getElem _ _ _ (by rw [P.length_edges, hPlen]; omega)] at hinter
        exact incEdges_pred_subset_of_mem_firstEdge_inter hterm hP hPlen hb₁1 hlt hb₂k
          ⟨hm₁_e₁, getVert_mem_sdiff_start hP hb₁1 (by rw [hPlen]; exact hb₁k)⟩ hinter)
      true
    obtain ⟨hAs_subV, hAs_fin, hAs_interW, -, hAs_inc, hA_steps⟩ := hA_claims s le_rfl
    have hA_card_lb : ∀ j ≤ s,
        (mkStepSeq P W idxFinset true 0).ncard + j ≤
          (mkStepSeq P W idxFinset true j).ncard := by
      intro j hj; induction j with
      | zero => omega
      | succ j ih => have := ih (by omega); have := hA_steps j (by omega); omega
    have hA0_add_s : (mkStepSeq P W idxFinset true 0).ncard + s = r - 1 := by
      rw [hA0_eq]
      have hsum := Set.ncard_inter_add_ncard_sdiff_eq_ncard e₁ W (hu.finite_of_mem he₁_mem)
      rw [← hidx_card_eq, hidx_card, hu.ncard_eq he₁_mem] at hsum; omega
    have hAs_ge : r - 1 ≤ (mkStepSeq P W idxFinset true s).ncard := by
      have := hA_card_lb s le_rfl; omega
    have hv_not_As : v ∉ mkStepSeq P W idxFinset true s := fun hvA ↦ by
      obtain ⟨m, _, hms, hEq⟩ := hAs_interW v ⟨hvA, end_mem_sdiff_start hP (by omega)⟩
      obtain ⟨hmb1, hmbk, -⟩ := hi_bounds m hms
      exact getVert_ne_end_of_lt hP (m := i m - 1) (by rw [hPlen]; omega) hEq.symm
    rcases lt_or_eq_of_le hAs_ge with hAs_gt | hAs_eq_rm1
    · exact shortPath_insert_end hV hk hk1 hkr hterm hP hPlen hAs_subV hAs_fin
        (by omega) hv_not_As hAs_inc
    · have hAs_card : (mkStepSeq P W idxFinset true s).ncard = r - 1 := hAs_eq_rm1.symm
      have hA_step_eq : ∀ j < s,
          (mkStepSeq P W idxFinset true (j + 1)).ncard =
            (mkStepSeq P W idxFinset true j).ncard + 1 := fun j₀ hj₀ ↦ by
        by_contra hne
        have hgt : (mkStepSeq P W idxFinset true j₀).ncard + 2 ≤
            (mkStepSeq P W idxFinset true (j₀ + 1)).ncard := by
          have := hA_steps j₀ hj₀; omega
        have hub : ∀ j ≤ s, j₀ + 1 ≤ j →
            (mkStepSeq P W idxFinset true 0).ncard + j + 1 ≤
              (mkStepSeq P W idxFinset true j).ncard := by
          intro j hj hle; induction j, hle using Nat.le_induction with
          | base => have := hA_card_lb j₀ (by omega); omega
          | succ m _ ihm => have := ihm (by omega); have := hA_steps m (by omega); omega
        have := hub s le_rfl (by omega); omega
      by_cases hall_disj : ∀ j < s,
          Disjoint (mkStepSeq P W idxFinset true j) (edgeAt (i (j + 1)) \ W)
      · have hA_disjW : ∀ j ≤ s, Disjoint (mkStepSeq P W idxFinset true j) W := by
          intro j hj; induction j with
          | zero => rw [hA0_eq]; exact Set.disjoint_sdiff_left
          | succ j ih =>
            rw [mkStepSeq_succ_of_disjoint P W idxFinset true j (hall_disj j (by omega))]
            exact Disjoint.union_left (ih (by omega)) Set.disjoint_sdiff_left
        exact shortPath_case2_allDisjoint hV hr hu hk hk1 hkr hterm hP hPlen hs1 hidx_card
          hidx_iff (fun j hj ↦ (hsdiff_reroute (i j) (sortedIdx_mem (by omega))).1)
          (fun j hj ↦ mkStepSeq_succ_of_disjoint P W idxFinset true j (hall_disj j hj))
          hall_disj hAs_subV (fun j hj ↦ (hA_claims j hj).2.1) (hA_disjW s le_rfl)
          hAs_inc hA_step_eq hAs_card
      · push Not at hall_disj
        let bad : Finset ℕ := (Finset.range s).filter
          (fun j ↦ ¬ Disjoint (mkStepSeq P W idxFinset true j) (edgeAt (i (j + 1)) \ W))
        have hbad_ne : bad.Nonempty :=
          let ⟨j, hj, hnd⟩ := hall_disj
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hnd⟩⟩
        let p₀ : ℕ := bad.min' hbad_ne
        have hp₀_mem : p₀ ∈ bad := Finset.min'_mem bad hbad_ne
        have hp₀_lt_s : p₀ < s := Finset.mem_range.mp (Finset.mem_filter.mp hp₀_mem).1
        have hp₀_nd : ¬ Disjoint (mkStepSeq P W idxFinset true p₀) (edgeAt (i (p₀ + 1)) \ W) :=
          (Finset.mem_filter.mp hp₀_mem).2
        have hp₀_first : ∀ j < p₀,
            Disjoint (mkStepSeq P W idxFinset true j) (edgeAt (i (j + 1)) \ W) := by
          intro j hj
          by_contra hnd
          exact absurd (Finset.min'_le bad j (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (hj.trans hp₀_lt_s), hnd⟩)) (by omega)
        let p : ℕ := p₀ + 1
        have hinterW_ge_p : ∀ j ≤ s, ∀ y ∈ mkStepSeq P W idxFinset true j ∩ W,
            ∃ m : ℕ, p ≤ m ∧ m ≤ j ∧ y = P.getVert (i m - 1) := by
          intro j hj; induction j with
          | zero => intro y hy; rw [hA0_eq] at hy; exact absurd hy.2 hy.1.2
          | succ j ih =>
            by_cases hd : Disjoint (mkStepSeq P W idxFinset true j) (edgeAt (i (j + 1)) \ W)
            · have hstep := mkStepSeq_succ_of_disjoint P W idxFinset true j hd
              intro y hy; rw [hstep] at hy; rcases hy with ⟨hy | hy, hyW⟩
              · obtain ⟨m, hpm, hmj, rfl⟩ := ih (by omega) y ⟨hy, hyW⟩
                exact ⟨m, hpm, by omega, rfl⟩
              · exact absurd hyW hy.2
            · have hp_le : p ≤ j + 1 := by
                by_contra hlt; exact hd (hp₀_first j (by omega))
              have hstep := mkStepSeq_succ_of_not_disjoint P W idxFinset true j hd
              simp only [↓reduceIte] at hstep
              intro y hy; rw [hstep] at hy; rcases hy with ⟨rfl | (hy | hy), hyW⟩
              · exact ⟨j + 1, hp_le, le_rfl, rfl⟩
              · obtain ⟨m, hpm, hmj, rfl⟩ := ih (by omega) y ⟨hy, hyW⟩
                exact ⟨m, hpm, by omega, rfl⟩
              · exact absurd hyW hy.2
        obtain ⟨z, hzAp₀, hz_ep⟩ := Set.not_disjoint_iff.mp hp₀_nd
        obtain ⟨q, hqp₀, hz_eq⟩ := (hA_claims p₀ (by omega)).2.2.2.1 z ⟨hzAp₀, hz_ep.2⟩
        obtain ⟨hqb1, hqbk, hvi_q⟩ := hi_bounds q (by omega)
        obtain ⟨hpb1, hpbk, hvi_p⟩ := hi_bounds p (by omega)
        have hiq_lt_ip : i q < i p :=
          (sortedIdx_lt_iff (F := idxFinset) (by omega) (by omega)).mpr (by omega)
        have hgetD_q : edgeAt (i q) = P.edges[i q - 1]'(by rw [P.length_edges, hPlen]; omega) :=
          list_getD_eq_getElem _ _ _ _
        have hgetD_p : edgeAt (i p) = P.edges[i p - 1]'(by rw [P.length_edges, hPlen]; omega) :=
          list_getD_eq_getElem _ _ _ _
        have hinter_qp : ((P.edges[i q - 1]'(by rw [P.length_edges, hPlen]; omega) ∩
            P.edges[i p - 1]'(by rw [P.length_edges, hPlen]; omega)) \ W).Nonempty :=
          ⟨z, ⟨hgetD_q ▸ hz_eq.1, hgetD_p ▸ hz_ep.1⟩, hz_ep.2⟩
        rcases lt_or_eq_of_le (by omega : i q ≤ i p - 1) with hiq_lt_pred | hiq_eq_pred
        · have hviq_not_As : P.getVert (i q) ∉ mkStepSeq P W idxFinset true s := fun hmem ↦ by
            obtain ⟨m, hpm, hms, hEq⟩ := hinterW_ge_p s le_rfl _ ⟨hmem, hvi_q.2⟩
            obtain ⟨hmb1, hmbk, -⟩ := hi_bounds m hms
            have hip_le_im : i p ≤ i m :=
              (sortedIdx_le_iff (F := idxFinset) (by omega) (by omega)).mpr hpm
            have hinj := isPath_getVert_inj hP (by rw [hPlen]; omega) (by rw [hPlen]; omega) hEq
            omega
          exact shortPath_insert_two_end hV hk hk1 hkr hterm hP hPlen
            (P.mem_vertexSet_of_mem_vertices hvi_q.2.1)
            (getVert_ne_end_of_lt hP (by rw [hPlen]; omega))
            (incEdges_subset_of_mem_firstEdge_inter hterm hP hPlen hqb1 hiq_lt_ip hpbk hvi_p
              hinter_qp)
            hAs_subV hAs_fin hAs_card.ge hviq_not_As hv_not_As hAs_inc
        · rcases eq_or_lt_of_le hqb1 with hiq_eq_1 | hiq_gt_1
          · have hip_eq_2 : i p = 2 := by omega
            have hp_eq_1 : p = 1 := by
              by_contra hne
              have h01 : i 0 < i 1 :=
                (sortedIdx_lt_iff (F := idxFinset) (by omega) (by omega)).mpr (by omega)
              have h1p : i 1 < i p :=
                (sortedIdx_lt_iff (F := idxFinset) (by omega) (by omega)).mpr (by omega)
              omega
            have hp₀_eq_0 : p₀ = 0 := by omega
            have hi1_eq_2 : sortedIdx idxFinset 1 = 2 := by
              change i 1 = 2; rw [← hp_eq_1, hip_eq_2]
            have hv2_e₁ : P.getVert 2 ∈ e₁ := by have hvp := hvi_p.1; rwa [hip_eq_2] at hvp
            let e₂ := P.edges[1]'(by rw [P.length_edges, hPlen]; omega)
            have he₂_mem : e₂ ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
            have hnd0 : ¬ Disjoint (mkStepSeq P W idxFinset true 0)
                (P.edges.getD (sortedIdx idxFinset 1 - 1) ∅ \ W) := by
              have h := hp₀_nd; rwa [hp₀_eq_0] at h
            have hg2 : P.edges.getD (2 - 1) ∅ = e₂ := list_getD_eq_getElem _ _ _ _
            have hA1_eq : mkStepSeq P W idxFinset true 1 =
                insert (P.getVert 1) ((e₁ \ W) ∪ (e₂ \ W)) := by
              have hs1_step := mkStepSeq_succ_of_not_disjoint P W idxFinset true 0 hnd0
              simp only [Nat.zero_add, ↓reduceIte] at hs1_step
              rw [hs1_step, hi1_eq_2, hA0_eq, hg2]
            have hv1_not_u : P.getVert 1 ∉ (e₁ \ W) ∪ (e₂ \ W) := by
              have hv1W := getVert_mem_sdiff_start hP le_rfl (by omega)
              rintro (h1 | h2)
              · exact h1.2 hv1W
              · exact h2.2 hv1W
            have hu_fin : ((e₁ \ W) ∪ (e₂ \ W)).Finite :=
              (hu.finite_of_mem he₁_mem).sdiff.union (hu.finite_of_mem he₂_mem).sdiff
            have hu_card_eq : ((e₁ \ W) ∪ (e₂ \ W)).ncard = (e₁ \ W).ncard := by
              have hstep0 := hA_step_eq 0 (by omega)
              rw [hA1_eq, Set.ncard_insert_of_notMem hv1_not_u hu_fin, hA0_eq] at hstep0; omega
            have hu_eq : (e₁ \ W) ∪ (e₂ \ W) = e₁ \ W :=
              (Set.eq_of_subset_of_ncard_le Set.subset_union_left (by omega) hu_fin).symm
            have he₂_sub_e₁ : e₂ \ W ⊆ e₁ \ W := fun y hy ↦ hu_eq ▸ Or.inr hy
            have he₂_ge_e₁ : (e₁ \ W).ncard ≤ (e₂ \ W).ncard := by
              have h2_mem : 2 ∈ idxFinset := hi1_eq_2 ▸ sortedIdx_mem (j := 1) (by omega)
              have hrer := (hsdiff_reroute 2 h2_mem).1
              dsimp only [edgeAt] at hrer; rwa [hg2] at hrer
            have he₂_sdiff_eq : e₂ \ W = e₁ \ W :=
              Set.eq_of_subset_of_ncard_le he₂_sub_e₁ he₂_ge_e₁ (hu.finite_of_mem he₁_mem).sdiff
            exact shortPath_case2_firstTwoOverlap hV hr hu hconn hk hk1 hkr hterm hP hPlen
              hidx_card hidx_iff (hidx_card_eq.symm.trans hidx_card) hsdiff_ne
              (fun m hm ↦ (hsdiff_reroute m hm).2) hv2_e₁ he₂_sdiff_eq
          · have hinc_pred : H.incEdges (P.getVert (i q - 1)) ⊆ {e : Set V | e ∈ P.edges} := by
              refine incEdges_pred_subset_of_adj_overlap_gt_one hterm hP hPlen hiq_gt_1
                (by omega) hvi_q.1 ?_
              simpa only [show i p - 1 = i q by omega] using hinter_qp
            have hviq1_W : P.getVert (i q - 1) ∈ W :=
              getVert_mem_sdiff_start hP (by omega) (by rw [hPlen]; omega)
            have hviq1_not_As :
                P.getVert (i q - 1) ∉ mkStepSeq P W idxFinset true s := fun hmem ↦ by
              obtain ⟨m, hpm, hms, hEq⟩ := hinterW_ge_p s le_rfl _ ⟨hmem, hviq1_W⟩
              obtain ⟨hmb1, hmbk, -⟩ := hi_bounds m hms
              have hip_le_im : i p ≤ i m :=
                (sortedIdx_le_iff (F := idxFinset) (by omega) (by omega)).mpr hpm
              have hinj := isPath_getVert_inj hP (by rw [hPlen]; omega) (by rw [hPlen]; omega) hEq
              omega
            exact shortPath_insert_two_end hV hk hk1 hkr hterm hP hPlen
              (P.mem_vertexSet_of_mem_vertices hviq1_W.1)
              (getVert_ne_end_of_lt hP (by rw [hPlen]; omega)) hinc_pred
              hAs_subV hAs_fin hAs_card.ge hviq1_not_As hv_not_As hAs_inc

end CaseAnalyses

/-! ### Main existence theorem for good vertex subsets when `1 < k ≤ r` -/

section MainTheorem

variable {V : Type*}

/-- In a finite `r`-uniform connected hypergraph `H` (`3 ≤ r`) whose longest Berge path has length
`k` satisfying `1 < k ≤ r`, there exists a nonempty good vertex subset `S ⊆ V(H)` such that every
`e ∈ incEdgesSet H S` has `edgeBergePathWeight H e = k` and `S` satisfies one of the four
configurations in `ShortPathGoodSetCase r k H S`. -/
theorem exists_shortPath_goodSet_cases {H : Hypergraph V} (hV : V(H).Finite) {r k : ℕ}
    (hr : 3 ≤ r) (hu : H.IsUniform r) (hconn : H.IsConnected)
    (hk : maxBergePathLength H = k) (hk1 : 1 < k) (hkr : k ≤ r) :
    ∃ S : Set V, S ⊆ V(H) ∧ S.Nonempty ∧
      (∀ e ∈ incEdgesSet H S, edgeBergePathWeight H e = k) ∧
      IsGoodSet r H S ∧ ShortPathGoodSetCase r k H S := by
  have hcore : HasShortPathCase r k H := by
    by_cases hcase1 : ∃ (u v : V) (P : H.Walk u v),
        P.IsPath ∧ P.length = k ∧ (H.incEdges u \ {f : Set V | f ∈ P.edges}).Nonempty
    · obtain ⟨u, v, P, hP, hPlen, hinc⟩ := hcase1
      exact shortPath_case1 hV hr hu hconn hk hk1 hkr hP hPlen hinc
    · have hterm : ∀ ⦃a b : V⦄ (q : H.Walk a b),
          q.IsPath → q.length = k → H.incEdges a ⊆ {e : Set V | e ∈ q.edges} :=
        fun a b q hq hqlen e he ↦ by
          by_contra he_not; exact hcase1 ⟨a, b, q, hq, hqlen, ⟨e, he, he_not⟩⟩
      let M : Set ℕ := {m : ℕ | ∃ (u v : V) (P : H.Walk u v) (_hP : P.IsPath)
        (hPlen : P.length = k),
        (P.edges[0]'(by rw [P.length_edges, hPlen]; omega) \
          ({x : V | x ∈ P.vertices} \ {u})).ncard = m}
      obtain ⟨u₀, v₀, P₀, hP₀, hP₀len⟩ :=
        exists_isPath_length_eq_maxBergePathLength hV ((isConnected_def H).mp hconn).1
      obtain ⟨u, v, P, hP, hPlen, hP_min⟩ :=
        Nat.sInf_mem (⟨_, u₀, v₀, P₀, hP₀, hP₀len.trans hk, rfl⟩ : M.Nonempty)
      have hmin : ∀ ⦃a b : V⦄ (Q : H.Walk a b) (_hQ : Q.IsPath) (hQlen : Q.length = k),
          (P.edges[0]'(by rw [P.length_edges, hPlen]; omega) \
            ({x : V | x ∈ P.vertices} \ {u})).ncard ≤
          (Q.edges[0]'(by rw [Q.length_edges, hQlen]; omega) \
            ({x : V | x ∈ Q.vertices} \ {a})).ncard :=
        fun a b Q hQ hQlen ↦ hP_min ▸ Nat.sInf_le ⟨a, b, Q, hQ, hQlen, rfl⟩
      let W : Set V := {x : V | x ∈ P.vertices} \ {u}
      let e₁ := P.edges[0]'(by rw [P.length_edges, hPlen]; omega)
      have he₁_mem : e₁ ∈ E(H) := P.mem_edgeSet_of_mem_edges (List.getElem_mem _)
      have hv1_inter : P.getVert 1 ∈ e₁ ∩ W :=
        ⟨(walk_getVert_adj_getEdge P ⟨0, by omega⟩).2.1,
          getVert_mem_sdiff_start hP le_rfl (by omega)⟩
      have h1_le : 1 ≤ (e₁ ∩ W).ncard :=
        Set.Nonempty.ncard_pos ((hu.finite_of_mem he₁_mem).inter_of_left W) ⟨_, hv1_inter⟩
      rcases eq_or_lt_of_le h1_le with hcard1 | hcard_ge2
      · exact shortPath_case2_one hV hu hk hk1 hkr hterm hP hPlen hcard1.symm
      · exact shortPath_case2_many hV hr hu hconn hk hk1 hkr hterm hP hPlen hmin hcard_ge2
  obtain ⟨S, hSV, hSne, hw, hcase⟩ := hcore
  exact ⟨S, hSV, hSne, hw, isGoodSet_of_shortPathGoodSetCase hr hk hk1 hkr hSV hSne hw hcase,
    hcase⟩

/-- In any finite `r`-uniform connected hypergraph `H` (`3 ≤ r`) satisfying
`1 < maxBergePathLength H ≤ r`, the family `goodSets r H` of good vertex subsets is nonempty. -/
theorem nonempty_goodSets_of_le {H : Hypergraph V} (hV : V(H).Finite) {r : ℕ}
    (hr : 3 ≤ r) (hu : H.IsUniform r) (hconn : H.IsConnected)
    (hk1 : 1 < maxBergePathLength H) (hkr : maxBergePathLength H ≤ r) :
    (goodSets r H).Nonempty := by
  obtain ⟨S, -, -, -, hgood, -⟩ :=
    exists_shortPath_goodSet_cases hV hr hu hconn rfl hk1 hkr
  exact ⟨S, mem_goodSets_iff.mpr hgood⟩

end MainTheorem

end Papers.arxiv_2404_00873
