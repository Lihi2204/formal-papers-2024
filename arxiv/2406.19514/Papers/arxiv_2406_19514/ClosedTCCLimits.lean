module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Casteigts, Nils Morawietz, Petra
   Wolf, "Distance to Transitivity: New Parameters for Taming Reachability in Temporal Graphs",
   arXiv:2406.19514, https://arxiv.org/abs/2406.19514. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
public import Papers.arxiv_2406_19514.ClosedTCCDirReductions

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Intractability of `Closed-TCC` at Unit Distance to Transitivity (`arXiv:2406.19514`, §5)

Under standard Lean axioms, this module completes the 3-epoch proper undirected reduction
(`redUndirNonStrictClosed`) and proves the concluding intractability theorem of Section 5
(`Main-Transitivity.tex:1575–1579`) of Casteigts, Morawietz, and Wolf (`arXiv:2406.19514`),
together with a joint non-vacuity witness:

* **All four versions of `Closed-TCC`** (`ClosedTCC true`, `ClosedTCC false`,
  `DirClosedTCC true`, `DirClosedTCC false`) are **`NP`-hard** even on instances whose reachability
  digraph `G_R` is missing only a single arc to be a complete bidirectional clique (and hence
  satisfy `δ_vd = δ_am = 1` unconditionally across all reduced instances).
* **Excluding the undirected non-strict version**, all three remaining versions (`ClosedTCC true`,
  `DirClosedTCC true`, `DirClosedTCC false`) are **`W[1]`-hard** parameterized by `k` (and by the
  combined parameter `δ_vd + δ_am + k`) under these single-missing-arc (`δ_vd = δ_am = 1`)
  restrictions.
* `nonvacuity_sec5_closedTCC`: concrete `k = 5` yes-instance witnesses simultaneously inhabiting all
  restrictions (`4 < k`, `IsMissingSingleArc`, `δ_vd = 1`, `δ_am = 1`, and `ClosedTCC` /
  `DirClosedTCC` membership).
-/

public section

namespace Papers.arxiv_2406_19514

open PaperLib
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped List

/-! ### Reduction 4: 3-Epoch Proper Undirected Gadget for Non-Strict `ClosedTCC false` -/

private def zOrderedPairs (N Z : ℕ) : List (ℕ × ℕ) :=
  (rangeBin Z).flatMap fun a ↦
    ((rangeBin Z).filter fun b ↦ decide (a < b)).map fun b ↦ (N + a, N + b)

private theorem mem_zOrderedPairs {N Z : ℕ} {uv : ℕ × ℕ} :
    uv ∈ zOrderedPairs N Z ↔ N ≤ uv.1 ∧ uv.1 < uv.2 ∧ uv.2 < N + Z := by
  rcases uv with ⟨u, v⟩
  simp only [zOrderedPairs, rangeBin_eq, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, _, b, ⟨hb, hab⟩, rfl, rfl⟩; omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨u - N, by omega, v - N, ⟨by omega, by omega⟩, by omega, by omega⟩

/-- 3-epoch proper undirected extension of `cliqueToUndirGraph N H`. -/
def undirProperExtGraph (N : ℕ) (H : List (ℕ × ℕ)) : TemporalGraphData :=
  let Zs := (zOrderedPairs N (2 * H.length)).map fun p ↦ [p]
  ⟨rangeBin (N + 2 * H.length), Zs ++ (cliqueToUndirGraph N H).snapshots ++ Zs⟩

/-- Base proper undirected `Closed-TCC` instance with `k = X.m + 5 + 2 * |H| > 4`. -/
def baseUndirProperClosed (X : CliqueInstance) : TCCInstance :=
  let n := X.graph.distinctVertices.length
  let H := halfEdges (padEdges5 n (normEdges X.graph))
  ⟨undirProperExtGraph (n + 5) H, X.m + 5 + 2 * H.length⟩

/-- Single-missing-arc (`tvd = tae = 1`) polynomial-time reduction for non-strict (and strict)
undirected `Closed-TCC`. -/
def redUndirNonStrictClosed (X : CliqueInstance) : TCCInstance :=
  undirClosedSelfRed (baseUndirProperClosed X)

private theorem computableInPolyTime_baseUndirProperClosed :
    ComputableInPolyTime baseUndirProperClosed encCliqueInstance encTCCInstance := by
  unfold baseUndirProperClosed undirProperExtGraph
  have hG := encCliqueInstance_graph_polyTime id'
  have hm := encCliqueInstance_m_polyTime id'
  have hn_un := (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hN_un := unary_add.comp (hn_un.prod (const 5))
  have hN_bin := unary_to_binary.comp hN_un
  have hH : ComputableInPolyTime
      (fun X : CliqueInstance ↦ halfEdges (padEdges5 X.graph.distinctVertices.length
        (normEdges X.graph)))
      encCliqueInstance (encList (encPair encNat encNat)) :=
    computableInPolyTime_halfEdges.comp computableInPolyTime_padEdges5
  have hLH_un := (length_list (encPair encNat encNat)).comp hH
  have hZ_un := unary_mul.comp ((const 2).prod hLH_un)
  have hZ_bin := unary_to_binary.comp hZ_un
  have hZs : ComputableInPolyTime
      (fun X : CliqueInstance ↦
        (zOrderedPairs (X.graph.distinctVertices.length + 5)
          (2 * (halfEdges (padEdges5 X.graph.distinctVertices.length
            (normEdges X.graph))).length)).map fun p ↦ [p])
      encCliqueInstance (encList (encList (encPair encNat encNat))) := by
    have hpairs : ComputableInPolyTime
        (fun X : CliqueInstance ↦
          zOrderedPairs (X.graph.distinctVertices.length + 5)
            (2 * (halfEdges (padEdges5 X.graph.distinctVertices.length
              (normEdges X.graph))).length))
        encCliqueInstance (encList (encPair encNat encNat)) := by
      unfold zOrderedPairs
      apply flatMapWithInput (computableInPolyTime_rangeBin.comp hZ_un)
      let enc1 := encPair encCliqueInstance encNat
      have hX1 := fst encCliqueInstance encNat
      have ha1 := snd encCliqueInstance encNat
      apply mapWithInput
      · apply filterWithInput (computableInPolyTime_rangeBin.comp (hZ_un.comp hX1))
        exact binary_lt' (ha1.comp (fst enc1 encNat)) (snd enc1 encNat)
      · have hp := fst enc1 encNat
        have hb := snd enc1 encNat
        have hN2 := hN_bin.comp (hX1.comp hp)
        exact (binary_add' hN2 (ha1.comp hp)).prod (binary_add' hN2 hb)
    exact mapWithInput hpairs (cons' (snd encCliqueInstance (encPair encNat encNat)) (const []))
  have hmidSnaps : ComputableInPolyTime
      (fun X : CliqueInstance ↦
        (cliqueToUndirGraph (X.graph.distinctVertices.length + 5)
          (halfEdges (padEdges5 X.graph.distinctVertices.length (normEdges X.graph)))).snapshots)
      encCliqueInstance (encList (encList (encPair encNat encNat))) :=
    computableInPolyTime_cliqueToUndirGraph_snapshots.comp (hN_bin.prod hH)
  have hverts := computableInPolyTime_rangeBin.comp (unary_add.comp (hN_un.prod hZ_un))
  have hsnaps := listAppend' (listAppend' hZs hmidSnaps) hZs
  have hk := binary_add' (binary_add' hm (const 5)) hZ_bin
  exact encTCCInstance_mk_polyTime (encTemporalGraphData_mk_polyTime hverts hsnaps) hk

private theorem computableInPolyTime_redUndirNonStrictClosed :
    ComputableInPolyTime redUndirNonStrictClosed encCliqueInstance encTCCInstance :=
  computableInPolyTime_undirClosedSelfRed.comp computableInPolyTime_baseUndirProperClosed

private theorem undirProperExtGraph_lifetime (N : ℕ) (H : List (ℕ × ℕ)) :
    (undirProperExtGraph N H).snapshots.length =
      2 * (zOrderedPairs N (2 * H.length)).length + (2 * H.length + 1) := by
  simp only [undirProperExtGraph, List.length_append, List.length_map, cliqueToUndirGraph_lifetime]
  omega

private theorem undirProperExtGraph_getElem {N : ℕ} {H P : List (ℕ × ℕ)}
    (hP : P = zOrderedPairs N (2 * H.length)) :
    (∀ (i : ℕ) (hi : i < P.length) (ht : i < (undirProperExtGraph N H).snapshots.length),
      (undirProperExtGraph N H).snapshots[i]'ht = [P[i]'hi]) ∧
    (∀ (j : ℕ) (_ : j < 2 * H.length + 1)
        (ht : P.length + j < (undirProperExtGraph N H).snapshots.length)
        (hm : j < (cliqueToUndirGraph N H).snapshots.length),
      (undirProperExtGraph N H).snapshots[P.length + j]'ht =
        (cliqueToUndirGraph N H).snapshots[j]'hm) ∧
    (∀ (k : ℕ) (_ : P.length + (2 * H.length + 1) ≤ k)
        (hi : k - (P.length + (2 * H.length + 1)) < P.length)
        (ht : k < (undirProperExtGraph N H).snapshots.length),
      (undirProperExtGraph N H).snapshots[k]'ht =
        [P[k - (P.length + (2 * H.length + 1))]'hi]) := by
  subst hP
  refine ⟨fun i hi ht ↦ ?_, fun j _ ht hm ↦ ?_, fun k hge hi ht ↦ ?_⟩
  · simp only [undirProperExtGraph]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_map]; omega),
      List.getElem_append_left (by simp only [List.length_map]; exact hi), List.getElem_map]
  · simp only [undirProperExtGraph]
    rw [List.getElem_append_left (by
          simp only [List.length_append, List.length_map, cliqueToUndirGraph_lifetime]; omega),
      List.getElem_append_right (by simp only [List.length_map]; omega)]
    congr 1; simp only [List.length_map]; omega
  · simp only [undirProperExtGraph]
    rw [List.getElem_append_right (by
          simp only [List.length_append, List.length_map, cliqueToUndirGraph_lifetime]; omega),
      List.getElem_map]
    congr 2
    simp only [List.length_append, List.length_map, cliqueToUndirGraph_lifetime]

private theorem undirProperExtGraph_isProper {N : ℕ} {H : List (ℕ × ℕ)}
    (hH : ∀ st ∈ H, st.1 < N ∧ st.2 < N ∧ st.1 ≠ st.2) :
    (undirProperExtGraph N H).toTemporalGraph.IsProper := by
  rw [TemporalGraph.isProper_iff]
  have hmid_prop := (TemporalGraph.isProper_iff _).mp (cliqueToUndirGraph_isProper hH)
  set P := zOrderedPairs N (2 * H.length) with hP_def
  obtain ⟨hget1, hget2, hget3⟩ := undirProperExtGraph_getElem hP_def
  have hlife : (undirProperExtGraph N H).snapshots.length =
      2 * P.length + (2 * H.length + 1) := by
    rw [undirProperExtGraph_lifetime, ← hP_def]
  intro t u v w huv huw
  have ht' : t.1 < (undirProperExtGraph N H).snapshots.length := t.2
  by_cases hlt1 : t.1 < P.length
  · change u.1 ≠ v.1 ∧ ((u.1, v.1) ∈ (undirProperExtGraph N H).snapshots[t.1]'ht' ∨
      (v.1, u.1) ∈ (undirProperExtGraph N H).snapshots[t.1]'ht') at huv
    change u.1 ≠ w.1 ∧ ((u.1, w.1) ∈ (undirProperExtGraph N H).snapshots[t.1]'ht' ∨
      (w.1, u.1) ∈ (undirProperExtGraph N H).snapshots[t.1]'ht') at huw
    rw [hget1 t.1 hlt1 ht'] at huv huw
    simp only [List.mem_singleton] at huv huw
    rcases huv.2 with h1 | h1 <;> rcases huw.2 with h2 | h2
    all_goals
      have := Prod.mk.inj h1; have := Prod.mk.inj h2
      exact Subtype.ext (by omega)
  · by_cases hlt2 : t.1 < P.length + (2 * H.length + 1)
    · have htm' : t.1 - P.length < (cliqueToUndirGraph N H).snapshots.length := by
        rw [cliqueToUndirGraph_lifetime]; omega
      let tm : Fin (cliqueToUndirGraph N H).toTemporalGraph.lifetime := ⟨t.1 - P.length, htm'⟩
      have hadj_eq : ∀ a b : {x // x ∈ (undirProperExtGraph N H).vertices},
          ((undirProperExtGraph N H).toTemporalGraph.snapshot t).Adj a b ↔
            ((cliqueToUndirGraph N H).toTemporalGraph.snapshot tm).Adj a b := by
        intro a b
        change (a.1 ≠ b.1 ∧ ((a.1, b.1) ∈ (undirProperExtGraph N H).snapshots[t.1]'ht' ∨
          (b.1, a.1) ∈ (undirProperExtGraph N H).snapshots[t.1]'ht')) ↔
          (a.1 ≠ b.1 ∧ ((a.1, b.1) ∈ (cliqueToUndirGraph N H).snapshots[tm.1]'htm' ∨
            (b.1, a.1) ∈ (cliqueToUndirGraph N H).snapshots[tm.1]'htm'))
        have hidx : t.1 = P.length + (t.1 - P.length) := by omega
        have ht_rw : (undirProperExtGraph N H).snapshots[t.1]'ht' =
            (cliqueToUndirGraph N H).snapshots[tm.1]'htm' := by
          conv_lhs => enter [2]; rw [hidx]
          exact hget2 (t.1 - P.length) (by omega) (by rw [← hidx]; exact ht') htm'
        rw [ht_rw]
      exact hmid_prop tm ((hadj_eq u v).mp huv) ((hadj_eq u w).mp huw)
    · have hk3 : t.1 - (P.length + (2 * H.length + 1)) < P.length := by omega
      change u.1 ≠ v.1 ∧ ((u.1, v.1) ∈ (undirProperExtGraph N H).snapshots[t.1]'ht' ∨
        (v.1, u.1) ∈ (undirProperExtGraph N H).snapshots[t.1]'ht') at huv
      change u.1 ≠ w.1 ∧ ((u.1, w.1) ∈ (undirProperExtGraph N H).snapshots[t.1]'ht' ∨
        (w.1, u.1) ∈ (undirProperExtGraph N H).snapshots[t.1]'ht') at huw
      rw [hget3 t.1 (by omega) hk3 ht'] at huv huw
      simp only [List.mem_singleton] at huv huw
      rcases huv.2 with h1 | h1 <;> rcases huw.2 with h2 | h2
      all_goals
        have := Prod.mk.inj h1; have := Prod.mk.inj h2
        exact Subtype.ext (by omega)

private theorem baseUndirProperClosed_mem_iff (strict : Bool) (X : CliqueInstance) :
    baseUndirProperClosed X ∈ ClosedTCC strict ↔ X ∈ Clique := by
  classical
  set n := X.graph.distinctVertices.length
  set N := n + 5
  set E := padEdges5 n (normEdges X.graph)
  set H := halfEdges E
  set P := zOrderedPairs N (2 * H.length) with hP_def
  obtain ⟨hget1, hget2, hget3⟩ := undirProperExtGraph_getElem hP_def
  have hlife : (undirProperExtGraph N H).snapshots.length =
      2 * P.length + (2 * H.length + 1) := by
    rw [undirProperExtGraph_lifetime, ← hP_def]
  have hbase_eq : baseUndirProperClosed X =
      ⟨undirProperExtGraph N H, X.m + 5 + 2 * H.length⟩ := rfl
  rw [hbase_eq]
  have hE_val : ∀ uv ∈ E, uv.1 < uv.2 ∧ uv.2 < N :=
    padEdges5_valid fun uv h ↦ ⟨(mem_normEdges.mp h).1, (mem_normEdges.mp h).2.1⟩
  have hH_val : ∀ st ∈ H, st.1 < N ∧ st.2 < N ∧ st.1 ≠ st.2 := by
    intro st hst
    rcases mem_halfEdges.mp hst with h1 | h2
    · obtain ⟨h_lt, h_hi⟩ := hE_val st h1; exact ⟨h_lt.trans h_hi, h_hi, ne_of_lt h_lt⟩
    · obtain ⟨h_lt, h_hi⟩ := hE_val _ h2; exact ⟨h_hi, h_lt.trans h_hi, (ne_of_lt h_lt).symm⟩
  have hprop := undirProperExtGraph_isProper hH_val
  have hiff_s : (⟨undirProperExtGraph N H, X.m + 5 + 2 * H.length⟩ : TCCInstance) ∈
      ClosedTCC strict ↔
      (⟨undirProperExtGraph N H, X.m + 5 + 2 * H.length⟩ : TCCInstance) ∈ ClosedTCC true := by
    cases strict
    · simp only [mem_ClosedTCC_iff,
        TemporalGraph.isClosedTCC_false_iff_true_of_isProper hprop]
    · rfl
  rw [hiff_s, mem_Clique_iff_padEdges5]
  change (⟨undirProperExtGraph N H, X.m + 5 + 2 * H.length⟩ : TCCInstance) ∈ ClosedTCC true ↔
    ∃ C : Finset ℕ, C.card = X.m + 5 ∧ (∀ u ∈ C, u < N) ∧
      ∀ u ∈ C, ∀ v ∈ C, u < v → (u, v) ∈ E
  have hmid_adj : ∀ (j : ℕ) (hj : j < 2 * H.length + 1)
      (a b : {v // v ∈ (undirProperExtGraph N H).vertices}),
      let t : Fin (undirProperExtGraph N H).toTemporalGraph.toDirected.lifetime :=
        ⟨P.length + j, by change P.length + j < (undirProperExtGraph N H).snapshots.length; omega⟩
      let tm : Fin (cliqueToUndirGraph N H).toTemporalGraph.toDirected.lifetime :=
        ⟨j, by
          change j < (cliqueToUndirGraph N H).snapshots.length
          rw [cliqueToUndirGraph_lifetime]; exact hj⟩
      ((undirProperExtGraph N H).toTemporalGraph.toDirected.snapshot t).Adj a b ↔
        ((cliqueToUndirGraph N H).toTemporalGraph.snapshot tm).Adj a b := by
    intro j hj a b
    have ht' : P.length + j < (undirProperExtGraph N H).snapshots.length := by omega
    have htm' : j < (cliqueToUndirGraph N H).snapshots.length := by
      rw [cliqueToUndirGraph_lifetime]; exact hj
    change (a.1 ≠ b.1 ∧ ((a.1, b.1) ∈ (undirProperExtGraph N H).snapshots[P.length + j]'ht' ∨
      (b.1, a.1) ∈ (undirProperExtGraph N H).snapshots[P.length + j]'ht')) ↔
      (a.1 ≠ b.1 ∧ ((a.1, b.1) ∈ (cliqueToUndirGraph N H).snapshots[j]'htm' ∨
        (b.1, a.1) ∈ (cliqueToUndirGraph N H).snapshots[j]'htm'))
    rw [hget2 j hj ht' htm']
  have hZ_no_orig : ∀ (t : Fin (undirProperExtGraph N H).toTemporalGraph.toDirected.lifetime),
      (t.1 < P.length ∨ P.length + (2 * H.length + 1) ≤ t.1) →
      ∀ a b : {v // v ∈ (undirProperExtGraph N H).vertices},
      ((undirProperExtGraph N H).toTemporalGraph.toDirected.snapshot t).Adj a b →
      N ≤ a.1 ∧ N ≤ b.1 := by
    intro t ht_ep a b hadj
    have ht' : t.1 < (undirProperExtGraph N H).snapshots.length := t.2
    change a.1 ≠ b.1 ∧ ((a.1, b.1) ∈ (undirProperExtGraph N H).snapshots[t.1]'ht' ∨
      (b.1, a.1) ∈ (undirProperExtGraph N H).snapshots[t.1]'ht') at hadj
    rcases ht_ep with hlt1 | hge3
    · rw [hget1 t.1 hlt1 ht'] at hadj
      simp only [List.mem_singleton] at hadj
      rcases hadj.2 with h1 | h1
      · have hm : (a.1, b.1) ∈ zOrderedPairs N (2 * H.length) := by
          rw [← hP_def, h1]; exact List.getElem_mem hlt1
        have := mem_zOrderedPairs.mp hm; omega
      · have hm : (b.1, a.1) ∈ zOrderedPairs N (2 * H.length) := by
          rw [← hP_def, h1]; exact List.getElem_mem hlt1
        have := mem_zOrderedPairs.mp hm; omega
    · have hk3 : t.1 - (P.length + (2 * H.length + 1)) < P.length := by omega
      rw [hget3 t.1 hge3 hk3 ht'] at hadj
      simp only [List.mem_singleton] at hadj
      rcases hadj.2 with h1 | h1
      · have hm : (a.1, b.1) ∈ zOrderedPairs N (2 * H.length) := by
          rw [← hP_def, h1]; exact List.getElem_mem hk3
        have := mem_zOrderedPairs.mp hm; omega
      · have hm : (b.1, a.1) ∈ zOrderedPairs N (2 * H.length) := by
          rw [← hP_def, h1]; exact List.getElem_mem hk3
        have := mem_zOrderedPairs.mp hm; omega
  constructor
  · -- Backward (`ClosedTCC true → padEdges5 clique`)
    rintro ⟨S, hkS, hcl⟩
    dsimp only at S hkS hcl
    simp_rw [undir_isClosedTCC_iff, DirectedTemporalGraph.isClosedTCC_iff,
      DirectedTemporalGraph.reachesIn_iff] at hcl
    let S_V := S.filter fun x ↦ x.1 < N
    let S_Z := S.filter fun x ↦ N ≤ x.1
    have hunion : S_V ∪ S_Z = S := by
      ext x; simp only [S_V, S_Z, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hx ↦ if h : x.1 < N then Or.inl ⟨hx, h⟩ else Or.inr ⟨hx, by omega⟩⟩
    have hdisj : Disjoint S_V S_Z := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hZ_le : S_Z.card ≤ 2 * H.length := by
      have hinj : Set.InjOn Subtype.val (S_Z : Set {v // v ∈ (undirProperExtGraph N H).vertices}) :=
        fun _ _ _ _ h ↦ Subtype.ext h
      have hsub : S_Z.image Subtype.val ⊆
          (Finset.range (2 * H.length)).image (fun d ↦ N + d) := by
        intro v hv
        obtain ⟨x, hxZ, rfl⟩ := Finset.mem_image.mp hv
        have hx_ge := (Finset.mem_filter.mp hxZ).2
        have hx_hi : x.1 < N + 2 * H.length := by
          simpa [undirProperExtGraph, rangeBin_eq] using x.2
        exact Finset.mem_image.mpr ⟨x.1 - N, Finset.mem_range.mpr (by omega), by omega⟩
      calc S_Z.card
          = (S_Z.image Subtype.val).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.range (2 * H.length)).image (fun d ↦ N + d)).card := Finset.card_le_card hsub
        _ ≤ (Finset.range (2 * H.length)).card := Finset.card_image_le
        _ = 2 * H.length := Finset.card_range _
    have hsplit : S.card = S_V.card + S_Z.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hSV_ge : X.m + 5 ≤ S_V.card := by omega
    obtain ⟨D, hDSV, hDcard⟩ := Finset.exists_subset_card_eq hSV_ge
    have hinjD : Set.InjOn Subtype.val (D : Set {v // v ∈ (undirProperExtGraph N H).vertices}) :=
      fun _ _ _ _ h ↦ Subtype.ext h
    refine ⟨D.image Subtype.val, by rw [Finset.card_image_of_injOn hinjD, hDcard],
      fun u hu ↦ ?_, fun u hu v hv huv ↦ ?_⟩
    · obtain ⟨x, hxD, rfl⟩ := Finset.mem_image.mp hu
      exact (Finset.mem_filter.mp (hDSV hxD)).2
    · obtain ⟨x, hxD, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hyD, rfl⟩ := Finset.mem_image.mp hv
      have hxSV := Finset.mem_filter.mp (hDSV hxD)
      have hySV := Finset.mem_filter.mp (hDSV hyD)
      have hxy : x ≠ y := fun h ↦ (ne_of_lt huv) (congrArg Subtype.val h)
      obtain ⟨p, _⟩ := hcl hxSV.1 hySV.1
      obtain ⟨hpos, hv0, hvr⟩ := path_pos_and_endpoints hxy p
      have hpv := p.length_verts
      have ht0_ge : P.length ≤ (p.times[0]'hpos).1 := by
        by_contra hlt0
        have hadj0 := p.adj_step 0 hpos
        rw [hv0] at hadj0
        have := (hZ_no_orig _ (Or.inl (Nat.lt_of_not_le hlt0)) _ _ hadj0).1
        omega
      let r := p.times.length
      have htr_lt : (p.times[r - 1]'(by omega)).1 < P.length + (2 * H.length + 1) := by
        by_contra hge
        have hadjr := p.adj_step (r - 1) (by omega)
        have hlast : p.verts[r - 1 + 1]'(by omega) = y := by
          simpa [r, Nat.sub_add_cancel hpos] using hvr
        rw [hlast] at hadjr
        have := (hZ_no_orig _ (Or.inr (Nat.le_of_not_lt hge)) _ _ hadjr).2
        omega
      have hall_mid : ∀ i (hi : i < r),
          P.length ≤ (p.times[i]'hi).1 ∧ (p.times[i]'hi).1 < P.length + (2 * H.length + 1) :=
        fun i hi ↦ ⟨ht0_ge.trans (p.time_le_of_le (Nat.zero_le i) hi),
          lt_of_le_of_lt (p.time_le_of_le (by omega) (by omega)) htr_lt⟩
      let p_mid : (cliqueToUndirGraph N H).toTemporalGraph.toDirected.TemporalPath true x y :=
        { verts := p.verts
          verts_ne_nil := p.verts_ne_nil
          head_eq := p.head_eq
          getLast_eq := p.getLast_eq
          times := List.ofFn fun i : Fin r ↦
            ⟨(p.times[i.1]'i.2).1 - P.length, by
              change _ < (cliqueToUndirGraph N H).snapshots.length
              rw [cliqueToUndirGraph_lifetime]
              have := hall_mid i.1 i.2; omega⟩
          length_verts := by rw [List.length_ofFn]; exact hpv
          adj_step i hi := by
            simp only [List.length_ofFn] at hi
            have hm_b := hall_mid i hi
            have hj_lt : (p.times[i]'hi).1 - P.length < 2 * H.length + 1 := by omega
            have hadj := p.adj_step i hi
            have ht_eq : p.times[i]'hi =
                ⟨P.length + ((p.times[i]'hi).1 - P.length), by
                  change _ < (undirProperExtGraph N H).snapshots.length; omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [ht_eq] at hadj
            simp only [List.getElem_ofFn]
            exact (hmid_adj ((p.times[i]'hi).1 - P.length) hj_lt _ _).mp hadj
          time_chain := by
            rw [List.isChain_iff_getElem]
            intro i hi
            simp only [List.length_ofFn] at hi
            have hlt_step := List.isChain_iff_getElem.mp p.time_chain i hi
            simp only [timeRel_true, Fin.lt_def,
              List.getElem_ofFn] at hlt_step ⊢
            have := (hall_mid i (by omega)).1
            have := (hall_mid (i + 1) hi).1
            omega }
      have hreach : (cliqueToUndirGraph N H).toTemporalGraph.Reaches true x y :=
        (DirectedTemporalGraph.reaches_iff _ _ _ _).mpr ⟨p_mid⟩
      have hmemH := (undirGadget_orig_reaches_iff hH_val hxSV.2 hySV.2 hxy).mp hreach
      rcases mem_halfEdges.mp hmemH with h1 | h2
      · exact h1
      · have := (hE_val _ h2).1; omega
  · -- Forward (`padEdges5 clique → ClosedTCC true`)
    rintro ⟨C, hCcard, hClt, hCedge⟩
    let S : Finset {v // v ∈ (undirProperExtGraph N H).vertices} :=
      Finset.univ.filter fun x ↦ x.1 ∈ C ∨ N ≤ x.1
    have hScard : X.m + 5 + 2 * H.length ≤ S.card := by
      let fC : ℕ → {v // v ∈ (undirProperExtGraph N H).vertices} := fun u ↦
        if hu : u < N + 2 * H.length then
          ⟨u, by simp [undirProperExtGraph, rangeBin_eq, hu]⟩
        else ⟨0, by simp [undirProperExtGraph, rangeBin_eq]; omega⟩
      let Zset : Finset ℕ := (Finset.range (2 * H.length)).image (fun d ↦ N + d)
      have hinjZ : Set.InjOn (fun d : ℕ ↦ N + d) (Finset.range (2 * H.length) : Set ℕ) :=
        fun a _ b _ h ↦ by dsimp at h; omega
      have hZcard : Zset.card = 2 * H.length := by
        rw [Finset.card_image_of_injOn hinjZ, Finset.card_range]
      have hCZ_disj : Disjoint C Zset := Finset.disjoint_left.mpr fun u huC huZ ↦ by
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp huZ
        have := hClt _ huC; omega
      have hinj_fC : Set.InjOn fC ((C ∪ Zset : Finset ℕ) : Set ℕ) := by
        intro a ha b hb hab
        have ha_lt : a < N + 2 * H.length := by
          rcases Finset.mem_union.mp ha with h1 | h2
          · have := hClt a h1; omega
          · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h2
            rw [Finset.mem_range] at hd; omega
        have hb_lt : b < N + 2 * H.length := by
          rcases Finset.mem_union.mp hb with h1 | h2
          · have := hClt b h1; omega
          · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h2
            rw [Finset.mem_range] at hd; omega
        have ha' : (fC a).1 = a := by simp [fC, ha_lt]
        have hb' : (fC b).1 = b := by simp [fC, hb_lt]
        rw [← ha', ← hb', hab]
      have hsub : (C ∪ Zset).image fC ⊆ S := by
        intro x hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Finset.mem_union.mp hu with huC | huZ
        · have hu_lt : u < N + 2 * H.length := by have := hClt u huC; omega
          simp [fC, hu_lt, huC]
        · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp huZ
          rw [Finset.mem_range] at hd
          have hu_lt : N + d < N + 2 * H.length := by omega
          simp [fC, hu_lt]
      calc X.m + 5 + 2 * H.length
          = (C ∪ Zset).card := by rw [Finset.card_union_of_disjoint hCZ_disj, hCcard, hZcard]
        _ = ((C ∪ Zset).image fC).card := (Finset.card_image_of_injOn hinj_fC).symm
        _ ≤ S.card := Finset.card_le_card hsub
    refine ⟨S, hScard, ?_⟩
    rw [undir_isClosedTCC_iff, DirectedTemporalGraph.isClosedTCC_iff]
    obtain ⟨hpre, hmid, hpost⟩ := cliqueToUndirGraph_snap_adj hH_val
    have hex_Z_pair : ∀ a b : {v // v ∈ (undirProperExtGraph N H).vertices},
        N ≤ a.1 → N ≤ b.1 → a ≠ b →
        ∃ (idx : ℕ) (hidx : idx < P.length),
          ((undirProperExtGraph N H).toTemporalGraph.toDirected.snapshot
            ⟨idx, by change idx < (undirProperExtGraph N H).snapshots.length; omega⟩).Adj a b ∧
          ((undirProperExtGraph N H).toTemporalGraph.toDirected.snapshot
            ⟨P.length + (2 * H.length + 1) + idx, by
              change _ < (undirProperExtGraph N H).snapshots.length; omega⟩).Adj a b := by
      intro a b haN hbN hab
      have ha_hi : a.1 < N + 2 * H.length := by simpa [undirProperExtGraph, rangeBin_eq] using a.2
      have hb_hi : b.1 < N + 2 * H.length := by simpa [undirProperExtGraph, rangeBin_eq] using b.2
      have hne_val : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      have hp_mem : (min a.1 b.1, max a.1 b.1) ∈ P := by
        rw [hP_def]
        exact mem_zOrderedPairs.mpr ⟨by omega, by omega, by omega⟩
      obtain ⟨idx, hidx, hp_eq⟩ := List.mem_iff_getElem.mp hp_mem
      refine ⟨idx, hidx, ?_, ?_⟩
      · have ht1' : idx < (undirProperExtGraph N H).snapshots.length := by omega
        change a.1 ≠ b.1 ∧ ((a.1, b.1) ∈ (undirProperExtGraph N H).snapshots[idx]'ht1' ∨
          (b.1, a.1) ∈ (undirProperExtGraph N H).snapshots[idx]'ht1')
        rw [hget1 idx hidx ht1', hp_eq]
        simp only [List.mem_singleton, Prod.mk.injEq]
        refine ⟨hne_val, ?_⟩
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · exact Or.inl ⟨(min_eq_left hlt.le).symm, (max_eq_right hlt.le).symm⟩
        · exact Or.inr ⟨(min_eq_right hgt.le).symm, (max_eq_left hgt.le).symm⟩
      · set t3 := P.length + (2 * H.length + 1) + idx
        have ht3' : t3 < (undirProperExtGraph N H).snapshots.length := by omega
        change a.1 ≠ b.1 ∧ ((a.1, b.1) ∈ (undirProperExtGraph N H).snapshots[t3]'ht3' ∨
          (b.1, a.1) ∈ (undirProperExtGraph N H).snapshots[t3]'ht3')
        have hk_idx : t3 - (P.length + (2 * H.length + 1)) < P.length := by omega
        have hP_eq : P[t3 - (P.length + (2 * H.length + 1))]'hk_idx = P[idx]'hidx := by
          congr 1; omega
        rw [hget3 t3 (by omega) hk_idx ht3', hP_eq, hp_eq]
        simp only [List.mem_singleton, Prod.mk.injEq]
        refine ⟨hne_val, ?_⟩
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · exact Or.inl ⟨(min_eq_left hlt.le).symm, (max_eq_right hlt.le).symm⟩
        · exact Or.inr ⟨(min_eq_right hgt.le).symm, (max_eq_left hgt.le).symm⟩
    have mem_H_of_C : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → (u, v) ∈ H := fun u hu v hv huv ↦ by
      rw [mem_halfEdges]
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact Or.inl (hCedge u hu v hv hlt)
      · exact Or.inr (hCedge v hv u hu hgt)
    have z_mem_S : ∀ z : {v // v ∈ (undirProperExtGraph N H).vertices}, N ≤ z.1 → z ∈ S :=
      fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hz⟩
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; exact DirectedTemporalGraph.reachesIn_refl hx
    · rw [DirectedTemporalGraph.reachesIn_iff]
      have hx_or := (Finset.mem_filter.mp hx).2
      have hy_or := (Finset.mem_filter.mp hy).2
      by_cases hxN : N ≤ x.1 <;> by_cases hyN : N ≤ y.1
      · -- `Z → Z` in 1 step
        obtain ⟨_, _, hadj1, _⟩ := hex_Z_pair x y hxN hyN hxy
        refine ⟨DirectedTemporalGraph.TemporalPath.single true _ hadj1, fun z hz ↦ ?_⟩
        simp only [DirectedTemporalGraph.TemporalPath.single_verts, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> assumption
      · -- `Z → C`
        have hyC : y.1 ∈ C := hy_or.resolve_right hyN
        obtain ⟨u₁, hu₁C, u₂, hu₂C, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
        obtain ⟨u, huC, huy⟩ : ∃ u ∈ C, u ≠ y.1 :=
          if hy1 : y.1 = u₁ then ⟨u₂, hu₂C, hy1 ▸ hu12.symm⟩ else ⟨u₁, hu₁C, Ne.symm hy1⟩
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp (mem_H_of_C u huC y.1 hyC huy)
        let b_j : {v // v ∈ (undirProperExtGraph N H).vertices} :=
          ⟨N + 2 * j + 1, by simp [undirProperExtGraph, rangeBin_eq]; omega⟩
        have hbS : b_j ∈ S := z_mem_S b_j (by dsimp [b_j]; omega)
        have hs_b_y : ((undirProperExtGraph N H).toTemporalGraph.toDirected.snapshot
            ⟨P.length + (H.length + 1 + j), by
              change _ < (undirProperExtGraph N H).snapshots.length; omega⟩).Adj b_j y := by
          refine (hmid_adj (H.length + 1 + j) (by omega) b_j y).mpr ?_
          refine (hpost
            ⟨H.length + 1 + j, by
              change _ < (cliqueToUndirGraph N H).snapshots.length
              rw [cliqueToUndirGraph_lifetime]; omega⟩
            (by dsimp; omega) b_j y).mpr ?_
          have hsub : H.length + 1 + j - (H.length + 1) = j := by omega
          exact ⟨by dsimp; omega, Or.inl ⟨by dsimp [b_j]; omega, by dsimp; simp [hsub, hj_eq]⟩⟩
        by_cases hxb : x = b_j
        · rw [hxb]
          refine ⟨DirectedTemporalGraph.TemporalPath.single true _ hs_b_y, fun z hz ↦ ?_⟩
          simp only [DirectedTemporalGraph.TemporalPath.single_verts, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> assumption
        · obtain ⟨idx, hidx, hadj1, _⟩ := hex_Z_pair x b_j hxN (by dsimp [b_j]; omega) hxb
          refine ⟨path2Strict (by dsimp; omega) hadj1 hs_b_y, fun z hz ↦ ?_⟩
          simp only [path2Strict_verts, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
      · -- `C → Z`
        have hxC : x.1 ∈ C := hx_or.resolve_right hxN
        obtain ⟨v₁, hv₁C, v₂, hv₂C, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
        obtain ⟨v, hvC, hxv⟩ : ∃ v ∈ C, x.1 ≠ v :=
          if hx1 : x.1 = v₁ then ⟨v₂, hv₂C, hx1 ▸ hv12⟩ else ⟨v₁, hv₁C, hx1⟩
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp (mem_H_of_C x.1 hxC v hvC hxv)
        let a_j : {v // v ∈ (undirProperExtGraph N H).vertices} :=
          ⟨N + 2 * j, by simp [undirProperExtGraph, rangeBin_eq]; omega⟩
        have haS : a_j ∈ S := z_mem_S a_j (by dsimp [a_j]; omega)
        have hs_x_a : ((undirProperExtGraph N H).toTemporalGraph.toDirected.snapshot
            ⟨P.length + j, by
              change _ < (undirProperExtGraph N H).snapshots.length; omega⟩).Adj x a_j := by
          refine (hmid_adj j (by omega) x a_j).mpr ?_
          exact (hpre ⟨j, by
            change _ < (cliqueToUndirGraph N H).snapshots.length
            rw [cliqueToUndirGraph_lifetime]; omega⟩ hj x a_j).mpr
            (Or.inl ⟨by dsimp; rw [hj_eq], rfl⟩)
        by_cases hay : a_j = y
        · rw [← hay]
          refine ⟨DirectedTemporalGraph.TemporalPath.single true _ hs_x_a, fun z hz ↦ ?_⟩
          simp only [DirectedTemporalGraph.TemporalPath.single_verts, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> assumption
        · obtain ⟨idx, hidx, _, hadj3⟩ := hex_Z_pair a_j y (by dsimp [a_j]; omega) hyN hay
          refine ⟨path2Strict (by dsimp; omega) hs_x_a hadj3, fun z hz ↦ ?_⟩
          simp only [path2Strict_verts, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
      · -- `C → C`
        have hxC : x.1 ∈ C := hx_or.resolve_right hxN
        have hyC : y.1 ∈ C := hy_or.resolve_right hyN
        have hne_val : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp (mem_H_of_C x.1 hxC y.1 hyC hne_val)
        let a_j : {v // v ∈ (undirProperExtGraph N H).vertices} :=
          ⟨N + 2 * j, by simp [undirProperExtGraph, rangeBin_eq]; omega⟩
        let b_j : {v // v ∈ (undirProperExtGraph N H).vertices} :=
          ⟨N + 2 * j + 1, by simp [undirProperExtGraph, rangeBin_eq]; omega⟩
        have haS : a_j ∈ S := z_mem_S a_j (by dsimp [a_j]; omega)
        have hbS : b_j ∈ S := z_mem_S b_j (by dsimp [b_j]; omega)
        have hs0 : ((undirProperExtGraph N H).toTemporalGraph.toDirected.snapshot
            ⟨P.length + j, by
              change _ < (undirProperExtGraph N H).snapshots.length; omega⟩).Adj x a_j :=
          (hmid_adj j (by omega) x a_j).mpr
            ((hpre ⟨j, by
              change _ < (cliqueToUndirGraph N H).snapshots.length
              rw [cliqueToUndirGraph_lifetime]; omega⟩ hj x a_j).mpr
              (Or.inl ⟨by dsimp; rw [hj_eq], rfl⟩))
        have hs1 : ((undirProperExtGraph N H).toTemporalGraph.toDirected.snapshot
            ⟨P.length + H.length, by
              change _ < (undirProperExtGraph N H).snapshots.length; omega⟩).Adj a_j b_j :=
          (hmid_adj H.length (by omega) a_j b_j).mpr
            ((hmid ⟨H.length, by
              change _ < (cliqueToUndirGraph N H).snapshots.length
              rw [cliqueToUndirGraph_lifetime]; omega⟩
              rfl a_j b_j).mpr ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩)
        have hs2 : ((undirProperExtGraph N H).toTemporalGraph.toDirected.snapshot
            ⟨P.length + (H.length + 1 + j), by
              change _ < (undirProperExtGraph N H).snapshots.length; omega⟩).Adj b_j y := by
          refine (hmid_adj (H.length + 1 + j) (by omega) b_j y).mpr ?_
          refine (hpost
            ⟨H.length + 1 + j, by
              change _ < (cliqueToUndirGraph N H).snapshots.length
              rw [cliqueToUndirGraph_lifetime]; omega⟩
            (by dsimp; omega) b_j y).mpr ?_
          have hsub : H.length + 1 + j - (H.length + 1) = j := by omega
          exact ⟨by dsimp; omega, Or.inl ⟨by dsimp [b_j]; omega, by dsimp; simp [hsub, hj_eq]⟩⟩
        refine ⟨path3Strict (by dsimp; omega) (by dsimp; omega) hs0 hs1 hs2, fun z hz ↦ ?_⟩
        simp only [path3Strict_verts, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption

private theorem redUndirNonStrictClosed_spec (strict : Bool) (X : CliqueInstance) :
    (redUndirNonStrictClosed X ∈ ClosedTCC strict ↔ X ∈ Clique) ∧
      HasUnitTransitivityDistUndir strict (redUndirNonStrictClosed X) := by
  have hk_gt4 : 4 < (baseUndirProperClosed X).k := by
    dsimp [baseUndirProperClosed]; omega
  have hself := (ctcc_self_reduction_undir strict).2 (baseUndirProperClosed X) hk_gt4
  exact ⟨hself.2.1.trans (baseUndirProperClosed_mem_iff strict X),
    ⟨hself.2.2.1, hself.2.2.2.1, hself.2.2.2.2⟩⟩

/-! ### Main Intractability Theorems (`Main-Transitivity.tex:1575–1579`) and Non-Vacuity -/

/-- Image-restricted polynomial-time reduction from `Clique` to undirected `ClosedTCC strict`
(`strict = true` and `strict = false`) producing single-missing-arc (`tvd = tae = 1`) instances on
every input. -/
theorem polyTimeReducible_Clique_SingleMissingArcClosedTCC (strict : Bool) :
    PolyTimeReducible encCliqueInstance encTCCInstance Clique
      (SingleMissingArcClosedTCC strict) :=
  ⟨redUndirNonStrictClosed, computableInPolyTime_redUndirNonStrictClosed, fun X ↦ by
    have h := redUndirNonStrictClosed_spec strict X
    exact ⟨fun hX ↦ ⟨h.1.mpr hX, h.2⟩, fun ⟨hI, _⟩ ↦ h.1.mp hI⟩⟩

/-- Image-restricted polynomial-time reduction from `Clique` to directed `DirClosedTCC strict`
(`strict = true` and `strict = false`) producing single-missing-arc (`dirTvd = dirTae = 1`)
instances on every input. -/
theorem polyTimeReducible_Clique_SingleMissingArcDirClosedTCC (strict : Bool) :
    PolyTimeReducible encCliqueInstance encTCCInstance Clique
      (SingleMissingArcDirClosedTCC strict) :=
  ⟨redDirNonStrictClosed, computableInPolyTime_redDirNonStrictClosed, fun X ↦ by
    have h := redDirNonStrictClosed_spec strict X
    exact ⟨fun hX ↦ ⟨h.1.mpr hX, h.2.1⟩, fun ⟨hI, _⟩ ↦ h.1.mp hI⟩⟩

/-- **`NP`-hardness of undirected `Closed-TCC`** (both `strict = true` and `strict = false`) on
single-missing-arc (`tvd = tae = 1`) instances (`Main-Transitivity.tex:1575–1577`). -/
theorem npHard_SingleMissingArcClosedTCC (strict : Bool) :
    NPHard encTCCInstance (SingleMissingArcClosedTCC strict) :=
  Clique_npHard.trans (polyTimeReducible_Clique_SingleMissingArcClosedTCC strict)

/-- **`NP`-hardness of undirected `Closed-TCC`** (both `strict = true` and `strict = false`),
together with universal image-restricted reductions whose entire output range satisfies
`IsMissingSingleArc` and `tvd = tae = 1`. -/
theorem npHard_ClosedTCC (strict : Bool) :
    NPHard encTCCInstance (ClosedTCC strict) ∧
      ∀ {α : Type} (encA : α ↪ List Bool) (A : Set α), A ∈ NP encA →
        ∃ f : α → TCCInstance, ComputableInPolyTime f encA encTCCInstance ∧
          (∀ a, a ∈ A ↔ f a ∈ ClosedTCC strict) ∧
          ∀ a, HasUnitTransitivityDistUndir strict (f a) := by
  have hRed : PolyTimeReducible encCliqueInstance encTCCInstance Clique (ClosedTCC strict) :=
    ⟨redUndirNonStrictClosed, computableInPolyTime_redUndirNonStrictClosed,
      fun X ↦ (redUndirNonStrictClosed_spec strict X).1.symm⟩
  refine ⟨Clique_npHard.trans hRed, fun encA A hA ↦ ?_⟩
  obtain ⟨g, hg_poly, hg_iff⟩ := Clique_npHard encA A hA
  refine ⟨redUndirNonStrictClosed ∘ g, computableInPolyTime_redUndirNonStrictClosed.comp hg_poly,
    fun a ↦ (hg_iff a).trans (redUndirNonStrictClosed_spec strict (g a)).1.symm,
    fun a ↦ (redUndirNonStrictClosed_spec strict (g a)).2⟩

/-- **`NP`-hardness of directed `Closed-TCC`** (both `strict = true` and `strict = false`) on
single-missing-arc (`dirTvd = dirTae = 1`) instances (`Main-Transitivity.tex:1575–1577`). -/
theorem npHard_SingleMissingArcDirClosedTCC (strict : Bool) :
    NPHard encTCCInstance (SingleMissingArcDirClosedTCC strict) :=
  Clique_npHard.trans (polyTimeReducible_Clique_SingleMissingArcDirClosedTCC strict)

/-- **`NP`-hardness of directed `Closed-TCC`** (both `strict = true` and `strict = false`),
together with universal image-restricted reductions whose entire output range satisfies
`IsMissingSingleArc` and `dirTvd = dirTae = 1`. -/
theorem npHard_DirClosedTCC (strict : Bool) :
    NPHard encTCCInstance (DirClosedTCC strict) ∧
      ∀ {α : Type} (encA : α ↪ List Bool) (A : Set α), A ∈ NP encA →
        ∃ f : α → TCCInstance, ComputableInPolyTime f encA encTCCInstance ∧
          (∀ a, a ∈ A ↔ f a ∈ DirClosedTCC strict) ∧
          ∀ a, HasUnitTransitivityDistDir strict (f a) := by
  have hRed : PolyTimeReducible encCliqueInstance encTCCInstance Clique (DirClosedTCC strict) :=
    ⟨redDirNonStrictClosed, computableInPolyTime_redDirNonStrictClosed,
      fun X ↦ (redDirNonStrictClosed_spec strict X).1.symm⟩
  refine ⟨Clique_npHard.trans hRed, fun encA A hA ↦ ?_⟩
  obtain ⟨g, hg_poly, hg_iff⟩ := Clique_npHard encA A hA
  refine ⟨redDirNonStrictClosed ∘ g, computableInPolyTime_redDirNonStrictClosed.comp hg_poly,
    fun a ↦ (hg_iff a).trans (redDirNonStrictClosed_spec strict (g a)).1.symm,
    fun a ↦ (redDirNonStrictClosed_spec strict (g a)).2.1⟩

/-- **`W[1]`-hardness of strict undirected `Closed-TCC`** parameterized by `k` (and by
`tvd + tae + k`) on single-missing-arc (`tvd = tae = 1`) instances
(`Main-Transitivity.tex:1578`). -/
theorem wHard_SingleMissingArcClosedTCC_strict :
    WHard 1 encTCCInstance (·.k) (SingleMissingArcClosedTCC true) ∧
      WHard 1 encTCCInstance (fun I ↦ I.tgraph.tvd true + I.tgraph.tae true + I.k)
        (SingleMissingArcClosedTCC true) ∧
      WHard 1 encTCCInstance (·.k) (ClosedTCC true) ∧
      WHard 1 encTCCInstance (fun I ↦ I.tgraph.tvd true + I.tgraph.tae true + I.k)
        (ClosedTCC true) := by
  have hfpt_sub_k : FPTReducible encCliqueInstance encTCCInstance (·.m) (·.k) Clique
      (SingleMissingArcClosedTCC true) :=
    FPTReducible.of_computableInPolyTime computableInPolyTime_redUndirStrictClosed
      (h := fun m ↦ m + 5) (fun X ↦ (redUndirStrictClosed_spec X).2.2.le)
      (fun X ↦ by
        have hs := redUndirStrictClosed_spec X
        exact ⟨fun h ↦ ⟨hs.1.mpr h, hs.2.1⟩, fun h ↦ hs.1.mp h.1⟩)
  have hfpt_sub_sum : FPTReducible encCliqueInstance encTCCInstance (·.m)
      (fun I ↦ I.tgraph.tvd true + I.tgraph.tae true + I.k) Clique
      (SingleMissingArcClosedTCC true) :=
    FPTReducible.of_computableInPolyTime computableInPolyTime_redUndirStrictClosed
      (h := fun m ↦ m + 7)
      (fun X ↦ by
        obtain ⟨_, ⟨_, h1, h2⟩, hk⟩ := redUndirStrictClosed_spec X
        omega)
      (fun X ↦ by
        have hs := redUndirStrictClosed_spec X
        exact ⟨fun h ↦ ⟨hs.1.mpr h, hs.2.1⟩, fun h ↦ hs.1.mp h.1⟩)
  have hfpt_full_k : FPTReducible encCliqueInstance encTCCInstance (·.m) (·.k) Clique
      (ClosedTCC true) :=
    FPTReducible.of_computableInPolyTime computableInPolyTime_redUndirStrictClosed
      (h := fun m ↦ m + 5) (fun X ↦ (redUndirStrictClosed_spec X).2.2.le)
      (fun X ↦ (redUndirStrictClosed_spec X).1.symm)
  have hfpt_full_sum : FPTReducible encCliqueInstance encTCCInstance (·.m)
      (fun I ↦ I.tgraph.tvd true + I.tgraph.tae true + I.k) Clique (ClosedTCC true) :=
    FPTReducible.of_computableInPolyTime computableInPolyTime_redUndirStrictClosed
      (h := fun m ↦ m + 7)
      (fun X ↦ by
        obtain ⟨_, ⟨_, h1, h2⟩, hk⟩ := redUndirStrictClosed_spec X
        omega)
      (fun X ↦ (redUndirStrictClosed_spec X).1.symm)
  exact ⟨wHard_iff.mpr fun d ↦ (wHard_iff.mp Clique_wHard d).trans hfpt_sub_k,
    wHard_iff.mpr fun d ↦ (wHard_iff.mp Clique_wHard d).trans hfpt_sub_sum,
    wHard_iff.mpr fun d ↦ (wHard_iff.mp Clique_wHard d).trans hfpt_full_k,
    wHard_iff.mpr fun d ↦ (wHard_iff.mp Clique_wHard d).trans hfpt_full_sum⟩

/-- **`W[1]`-hardness of directed `Closed-TCC`** (both `strict = true` and `strict = false`)
parameterized by `k` (and by `dirTvd + dirTae + k`) on single-missing-arc (`dirTvd = dirTae = 1`)
instances (`Main-Transitivity.tex:1578`). -/
theorem wHard_SingleMissingArcDirClosedTCC (strict : Bool) :
    WHard 1 encTCCInstance (·.k) (SingleMissingArcDirClosedTCC strict) ∧
      WHard 1 encTCCInstance (fun I ↦ I.tgraph.dirTvd strict + I.tgraph.dirTae strict + I.k)
        (SingleMissingArcDirClosedTCC strict) ∧
      WHard 1 encTCCInstance (·.k) (DirClosedTCC strict) ∧
      WHard 1 encTCCInstance (fun I ↦ I.tgraph.dirTvd strict + I.tgraph.dirTae strict + I.k)
        (DirClosedTCC strict) := by
  have hfpt_sub_k : FPTReducible encCliqueInstance encTCCInstance (·.m) (·.k) Clique
      (SingleMissingArcDirClosedTCC strict) :=
    FPTReducible.of_computableInPolyTime computableInPolyTime_redDirNonStrictClosed
      (h := fun m ↦ (m + 5) * (m + 5)) (fun X ↦ (redDirNonStrictClosed_spec strict X).2.2)
      (fun X ↦ by
        have hs := redDirNonStrictClosed_spec strict X
        exact ⟨fun h ↦ ⟨hs.1.mpr h, hs.2.1⟩, fun h ↦ hs.1.mp h.1⟩)
  have hfpt_sub_sum : FPTReducible encCliqueInstance encTCCInstance (·.m)
      (fun I ↦ I.tgraph.dirTvd strict + I.tgraph.dirTae strict + I.k) Clique
      (SingleMissingArcDirClosedTCC strict) :=
    FPTReducible.of_computableInPolyTime computableInPolyTime_redDirNonStrictClosed
      (h := fun m ↦ (m + 5) * (m + 5) + 2)
      (fun X ↦ by
        obtain ⟨_, ⟨_, h1, h2⟩, hk⟩ := redDirNonStrictClosed_spec strict X
        omega)
      (fun X ↦ by
        have hs := redDirNonStrictClosed_spec strict X
        exact ⟨fun h ↦ ⟨hs.1.mpr h, hs.2.1⟩, fun h ↦ hs.1.mp h.1⟩)
  have hfpt_full_k : FPTReducible encCliqueInstance encTCCInstance (·.m) (·.k) Clique
      (DirClosedTCC strict) :=
    FPTReducible.of_computableInPolyTime computableInPolyTime_redDirNonStrictClosed
      (h := fun m ↦ (m + 5) * (m + 5)) (fun X ↦ (redDirNonStrictClosed_spec strict X).2.2)
      (fun X ↦ (redDirNonStrictClosed_spec strict X).1.symm)
  have hfpt_full_sum : FPTReducible encCliqueInstance encTCCInstance (·.m)
      (fun I ↦ I.tgraph.dirTvd strict + I.tgraph.dirTae strict + I.k) Clique
      (DirClosedTCC strict) :=
    FPTReducible.of_computableInPolyTime computableInPolyTime_redDirNonStrictClosed
      (h := fun m ↦ (m + 5) * (m + 5) + 2)
      (fun X ↦ by
        obtain ⟨_, ⟨_, h1, h2⟩, hk⟩ := redDirNonStrictClosed_spec strict X
        omega)
      (fun X ↦ (redDirNonStrictClosed_spec strict X).1.symm)
  exact ⟨wHard_iff.mpr fun d ↦ (wHard_iff.mp Clique_wHard d).trans hfpt_sub_k,
    wHard_iff.mpr fun d ↦ (wHard_iff.mp Clique_wHard d).trans hfpt_sub_sum,
    wHard_iff.mpr fun d ↦ (wHard_iff.mp Clique_wHard d).trans hfpt_full_k,
    wHard_iff.mpr fun d ↦ (wHard_iff.mp Clique_wHard d).trans hfpt_full_sum⟩

/-- **Theorem (`Main-Transitivity.tex:1575–1579`)**:
1. All four versions of `Closed-TCC` (`ClosedTCC true`, `ClosedTCC false`, `DirClosedTCC true`,
   `DirClosedTCC false`) are `NP`-hard even on instances whose reachability digraph is missing only
   a single arc to be a complete bidirectional clique (`δ_vd = δ_am = 1`).
2. Excluding the undirected non-strict version, all three remaining versions (`ClosedTCC true`,
   `DirClosedTCC true`, `DirClosedTCC false`) are `W[1]`-hard parameterized by `k` (and by
   `δ_vd + δ_am + k`) under these single-missing-arc (`δ_vd = δ_am = 1`) restrictions. -/
theorem closedTCC_limits_of_parametrizations :
    (∀ strict : Bool, NPHard encTCCInstance (SingleMissingArcClosedTCC strict) ∧
      NPHard encTCCInstance (ClosedTCC strict)) ∧
    (∀ strict : Bool, NPHard encTCCInstance (SingleMissingArcDirClosedTCC strict) ∧
      NPHard encTCCInstance (DirClosedTCC strict)) ∧
    WHard 1 encTCCInstance (·.k) (SingleMissingArcClosedTCC true) ∧
    (∀ strict : Bool, WHard 1 encTCCInstance (·.k) (SingleMissingArcDirClosedTCC strict)) :=
  ⟨fun s ↦ ⟨npHard_SingleMissingArcClosedTCC s, (npHard_ClosedTCC s).1⟩,
    fun s ↦ ⟨npHard_SingleMissingArcDirClosedTCC s, (npHard_DirClosedTCC s).1⟩,
    wHard_SingleMissingArcClosedTCC_strict.1,
    fun s ↦ (wHard_SingleMissingArcDirClosedTCC s).1⟩

/-- **Section 5 Joint Non-Vacuity Witness**:
concrete temporal-graph instances mapped under `undirClosedSelfRed` and `dirClosedSelfRed`
simultaneously inhabiting `4 < k`, `SingleMissingArcClosedTCC strict`, and
`SingleMissingArcDirClosedTCC strict` for both `strict = true` and `strict = false`. -/
theorem nonvacuity_sec5_closedTCC :
    ∃ (I_undir I_dir : TCCInstance),
      4 < I_undir.k ∧ 4 < I_dir.k ∧
      (∀ strict : Bool, I_undir ∈ SingleMissingArcClosedTCC strict) ∧
      (∀ strict : Bool, I_dir ∈ SingleMissingArcDirClosedTCC strict) := by
  let X₀ : CliqueInstance := ⟨⟨[], []⟩, 0⟩
  have hX₀ : X₀ ∈ Clique := mem_Clique_zero ⟨[], []⟩
  let B_u := baseUndirProperClosed X₀
  have hk_Bu : 4 < B_u.k := by dsimp [B_u, baseUndirProperClosed]; omega
  let B_d : TCCInstance := ⟨B_u.tgraph.symmetrizeSnapshots, B_u.k⟩
  have hk_Bd : 4 < B_d.k := hk_Bu
  let I_u := undirClosedSelfRed B_u
  let I_d := dirClosedSelfRed B_d
  have hku : 4 < I_u.k := by
    rw [((ctcc_self_reduction_undir true).2 B_u hk_Bu).1]; exact hk_Bu
  have hkd : 4 < I_d.k := by
    rw [((ctcc_self_reduction_dir true).2 B_d hk_Bd).1]; exact hk_Bd
  refine ⟨I_u, I_d, hku, hkd, fun strict ↦ ?_, fun strict ↦ ?_⟩
  · have hself := (ctcc_self_reduction_undir strict).2 B_u hk_Bu
    have hBu_mem : B_u ∈ ClosedTCC strict := (baseUndirProperClosed_mem_iff strict X₀).mpr hX₀
    exact ⟨hself.2.1.mpr hBu_mem, hself.2.2.1, hself.2.2.2.1, hself.2.2.2.2⟩
  · have hself := (ctcc_self_reduction_dir strict).2 B_d hk_Bd
    have hBu_mem : B_u ∈ ClosedTCC strict := (baseUndirProperClosed_mem_iff strict X₀).mpr hX₀
    have hBd_mem : B_d ∈ DirClosedTCC strict :=
      (mem_ClosedTCC_iff_symmetrizeSnapshots (strict := strict) (I := B_u)).mp hBu_mem
    exact ⟨hself.2.1.mpr hBd_mem, hself.2.2.1, hself.2.2.2.1, hself.2.2.2.2⟩

end Papers.arxiv_2406_19514
