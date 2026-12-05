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

public import Papers.arxiv_2406_19514.CliqueCrossComp
public import Papers.arxiv_2406_19514.Defs
public import Papers.arxiv_2406_19514.ModulatorSearch

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD

/-!
# Self-Reduction Gadget and Nearly-Complete Reachability for `Closed-TCC` (`arXiv:2406.19514`, §5)

Under standard Lean axioms, this module constructs the polynomial-time self-reduction gadgets
`undirClosedSelfRed` and `dirClosedSelfRed` of Section 5 (`\label{sec:limits}`) of Casteigts,
Morawietz, and Wolf (`arXiv:2406.19514`), proves their polynomial-time computability, and
establishes Claim `\ref{nearly complete}` (`Main-Transitivity.tex:1509`) together with
`δ_vd = δ_am = 1` on every output instance:

* `undirClosedSelfRed` and `dirClosedSelfRed`: polynomial-time self-reductions mapping `(𝒢, k)`
  to `(𝒢', k)` by relabeling the `n` distinct vertices of `𝒢` to `1..n`, adding `n` primed
  vertices `n+1..2n` together with `x_1 = 2n+1`, `x_2 = 2n+2`, `x_3 = 2n+3`, and appending
  `2n + 4` snapshots (`Main-Transitivity.tex:1430–1438`).
* `claim_nearly_complete_dir` and `claim_nearly_complete_undir` (Claim `\ref{nearly complete}`,
  `Main-Transitivity.tex:1509`): `(x_3, x_1)` is the unique missing arc in the reachability
  digraph `G_R'`.
* `tvd_tae_eq_one_of_dirSelfRed` and `tvd_tae_eq_one_of_undirSelfRed`: every output graph has
  `δ_vd = 1` and `δ_am = 1`.
-/

public section

namespace Papers.arxiv_2406_19514

open PaperLib
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped List

/-! ### Construction and Polynomial-Time Computability of `𝒢'` -/

/-- Binary-encoded list `[1, 2, ..., n]` computed from unary `n`. -/
@[expose]
def rangePlus1 (n : ℕ) : List ℕ :=
  (rangeBin n).map fun i ↦ i + 1

private theorem computableInPolyTime_rangePlus1 :
    ComputableInPolyTime rangePlus1 encUnary (encList encNat) := by
  have heq : rangePlus1 = fun n : ℕ ↦ (rangeBin n).map fun i ↦ n - n + i + 1 := by
    funext n; simp [rangePlus1]
  rw [heq]
  apply mapWithInput computableInPolyTime_rangeBin
  have hn1 := unary_to_binary.comp (fst encUnary encNat)
  have hi := snd encUnary encNat
  exact binary_add' (binary_add' (binary_sub' hn1 hn1) hi) (const 1)

/-- Relabel a single snapshot edge list from `V₀` (`n = V₀.length`) to `1 .. n`, retaining
irreflexive declared edges. -/
def relabelSnap (V₀ : List ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (es.filter fun e ↦ decide (e.1 ∈ V₀) && decide (e.2 ∈ V₀) && decide (e.1 ≠ e.2)).map fun e ↦
    (V₀.idxOf e.1 + 1, V₀.idxOf e.2 + 1)

/-- Relabel all snapshots of `𝒢` from `V₀` to `1 .. n`. -/
def relabelSnaps (V₀ : List ℕ) (snaps : List (List (ℕ × ℕ))) : List (List (ℕ × ℕ)) :=
  snaps.map (relabelSnap V₀)

/-- Symmetrize a single snapshot edge list (`es ++ es.map swap`). -/
def symSnapEdges (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es ++ es.map fun e ↦ (e.2, e.1)

/-- The `2n + 4` undirected gadget snapshots appended in the proof of Theorem `\ref{ctcc is hard}`
(`Main-Transitivity.tex:1435–1438`):
* offset `0` (`L + 1` in 1-indexed TeX): `{(v, n + v) | 1 ≤ v ≤ n}`
* offsets `1 .. n` (`L + 1 + v`): `[(n + v, 2n + 1)]`
* offset `n + 1` (`L + n + 2`): `[(2n + 1, 2n + 2)]`
* offset `n + 2` (`L + n + 3`): `[(2n + 2, 2n + 3)]`
* offsets `n + 3 .. 2n + 2` (`L + n + 3 + v`): `[(n + v, 2n + 3)]`
* offset `2n + 3` (`L + 2n + 4`): `{(v, n + v) | 1 ≤ v ≤ n}`. -/
def sec5GadgetUndirSnaps (n : ℕ) : List (List (ℕ × ℕ)) :=
  let V₁ := rangePlus1 n
  let matchVV := V₁.map fun v ↦ (v, n + v)
  [matchVV] ++
    (V₁.map fun v ↦ [(n + v, 2 * n + 1)]) ++
    [[(2 * n + 1, 2 * n + 2)], [(2 * n + 2, 2 * n + 3)]] ++
    (V₁.map fun v ↦ [(n + v, 2 * n + 3)]) ++
    [matchVV]

/-- Extended temporal graph `𝒢'` for undirected `Closed-TCC` (`2n + 3` vertices `1 .. 2n + 3`,
`L + 2n + 4` snapshots). -/
@[expose]
def undirSelfRedGraph (𝒢 : TemporalGraphData) : TemporalGraphData :=
  let V₀ := 𝒢.distinctVerts
  let n := V₀.length
  { vertices := rangePlus1 (2 * n + 3)
    snapshots := relabelSnaps V₀ 𝒢.snapshots ++ sec5GadgetUndirSnaps n }

/-- Extended temporal graph `𝒢'` for directed `Closed-TCC` (`2n + 3` vertices `1 .. 2n + 3`,
`L + 2n + 4` snapshots with bidirectional gadget edges). -/
@[expose]
def dirSelfRedGraph (𝒢 : TemporalGraphData) : TemporalGraphData :=
  let V₀ := 𝒢.distinctVerts
  let n := V₀.length
  { vertices := rangePlus1 (2 * n + 3)
    snapshots := relabelSnaps V₀ 𝒢.snapshots ++ (sec5GadgetUndirSnaps n).map symSnapEdges }

/-- Polynomial-time self-reduction for undirected `Closed-TCC` (Theorem `\ref{ctcc is hard}`). -/
@[expose]
def undirClosedSelfRed (I : TCCInstance) : TCCInstance :=
  ⟨undirSelfRedGraph I.tgraph, I.k⟩

@[simp]
theorem undirClosedSelfRed_tgraph (I : TCCInstance) :
    (undirClosedSelfRed I).tgraph = undirSelfRedGraph I.tgraph :=
  rfl

@[simp]
theorem undirClosedSelfRed_k (I : TCCInstance) :
    (undirClosedSelfRed I).k = I.k :=
  rfl

/-- Polynomial-time self-reduction for directed `Closed-TCC` (Theorem `\ref{ctcc is hard}`). -/
@[expose]
def dirClosedSelfRed (I : TCCInstance) : TCCInstance :=
  ⟨dirSelfRedGraph I.tgraph, I.k⟩

@[simp]
theorem dirClosedSelfRed_tgraph (I : TCCInstance) :
    (dirClosedSelfRed I).tgraph = dirSelfRedGraph I.tgraph :=
  rfl

@[simp]
theorem dirClosedSelfRed_k (I : TCCInstance) :
    (dirClosedSelfRed I).k = I.k :=
  rfl

/-- Predicate that a digraph `D` is missing **only a single arc** `(u, v)` (`u ≠ v`) to be a
complete bidirectional clique (`Main-Transitivity.tex:1332, 1577`). -/
@[expose]
def IsMissingSingleArc {V : Type*} (D : Digraph V) : Prop :=
  ∃ p : V × V, p.1 ≠ p.2 ∧ ¬D.Adj p.1 p.2 ∧
    ∀ u v : V, u ≠ v → (u, v) ≠ p → D.Adj u v

private theorem idxOf_le_of_getElem {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    L.idxOf L[i] ≤ i := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a s ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.getElem_cons_succ, List.idxOf_cons]
      split_ifs
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (ih (Nat.lt_of_succ_lt_succ hi))

private theorem idxOf_eq_length_of_notMem {L : List ℕ} {x : ℕ} (hx : x ∉ L) :
    L.idxOf x = L.length := by
  induction L with
  | nil => rfl
  | cons a s ih =>
    have hne : (a == x) = false :=
      beq_false_of_ne fun h ↦ hx (List.mem_cons.mpr (Or.inl h.symm))
    simp [List.idxOf_cons, hne, ih fun hs ↦ hx (List.mem_cons_of_mem _ hs)]

private theorem computableInPolyTime_idxOfNat :
    ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.1.idxOf p.2)
      (encPair (encList encNat) encNat) encNat := by
  have heq : (fun p : List ℕ × ℕ ↦ p.1.idxOf p.2) = fun p ↦
      if decide (p.2 ∈ p.1) then
        ((rangeBin p.1.length).filter fun i ↦
          decide (p.1.getD i 0 = p.2)).headD 0
      else p.1.length := by
    funext ⟨L, x⟩
    by_cases hx : x ∈ L
    · simp only [hx, decide_true, ↓reduceIte]
      have hidx_lt : L.idxOf x < L.length := List.idxOf_lt_length_of_mem hx
      have hflt : ((rangeBin L.length).filter fun i ↦ decide (L.getD i 0 = x)) ≠ [] := by
        refine List.ne_nil_of_mem (a := L.idxOf x) ?_
        rw [List.mem_filter, rangeBin_eq, List.mem_range, decide_eq_true_eq,
          List.getD_eq_getElem _ _ hidx_lt]
        exact ⟨hidx_lt, List.getElem_idxOf hidx_lt⟩
      set flt := (rangeBin L.length).filter fun i ↦ decide (L.getD i 0 = x)
      have hmem_idx : L.idxOf x ∈ flt := by
        simp only [flt, rangeBin_eq, List.mem_filter, List.mem_range, decide_eq_true_eq,
          List.getD_eq_getElem _ _ hidx_lt]
        exact ⟨hidx_lt, List.getElem_idxOf hidx_lt⟩
      have hsorted : flt.Pairwise (· < ·) := by
        dsimp only [flt]; rw [rangeBin_eq]
        exact List.pairwise_lt_range.sublist List.filter_sublist
      cases hflt_eq : flt with
      | nil => exact absurd hflt_eq hflt
      | cons a rest =>
        have ha_mem : a ∈ flt := by rw [hflt_eq]; exact List.mem_cons_self
        obtain ⟨h_lt, h_eq⟩ := List.mem_filter.mp ha_mem
        rw [rangeBin_eq, List.mem_range] at h_lt
        rw [decide_eq_true_eq, List.getD_eq_getElem _ _ h_lt] at h_eq
        have hle1 : L.idxOf x ≤ a := by
          rw [← h_eq]; exact idxOf_le_of_getElem h_lt
        change L.idxOf x = a
        rw [hflt_eq] at hmem_idx hsorted
        rcases List.mem_cons.mp hmem_idx with rfl | hrest
        · rfl
        · have hlt := (List.pairwise_cons.mp hsorted).1 _ hrest
          omega
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact idxOf_eq_length_of_notMem hx
  rw [heq]
  have hL := fst (encList encNat) encNat
  have hx := snd (encList encNat) encNat
  have hlen_un := (length_list encNat).comp hL
  have hlen_bin := unary_to_binary.comp hlen_un
  have hflt : ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦ (rangeBin p.1.length).filter fun i ↦ decide (p.1.getD i 0 = p.2))
      (encPair (encList encNat) encNat) (encList encNat) := by
    apply filterWithInput (computableInPolyTime_rangeBin.comp hlen_un)
    let enc1 := encPair (encList encNat) encNat
    have hp := fst enc1 encNat
    have hi := snd enc1 encNat
    exact decide_eq' (listGetD_binary (encA := encNat) 0 (hL.comp hp) hi) (hx.comp hp)
  have hhead : ComputableInPolyTime (fun l : List ℕ ↦ l.headD 0) (encList encNat) encNat :=
    listGetD_binary (encA := encNat) 0 id' (const 0) |>.of_enc_eq fun l ↦ by cases l <;> rfl
  exact (decide_mem hL hx).ite (hhead.comp hflt) hlen_bin

private theorem computableInPolyTime_relabelSnaps :
    ComputableInPolyTime
      (fun p : List ℕ × List (List (ℕ × ℕ)) ↦ relabelSnaps p.1 p.2)
      (encPair (encList encNat) (encList (encList (encPair encNat encNat))))
      (encList (encList (encPair encNat encNat))) := by
  let encE := encPair encNat encNat
  let encEL := encList encE
  let encIn := encPair (encList encNat) (encList encEL)
  unfold relabelSnaps
  apply mapWithInput (snd (encList encNat) (encList encEL))
  let encOuter := encPair encIn encEL
  unfold relabelSnap
  have hV_out := (fst (encList encNat) (encList encEL)).comp (fst encIn encEL)
  have hes_out := snd encIn encEL
  have hflt : ComputableInPolyTime
      (fun q : (List ℕ × List (List (ℕ × ℕ))) × List (ℕ × ℕ) ↦
        q.2.filter fun e ↦ decide (e.1 ∈ q.1.1) && decide (e.2 ∈ q.1.1) && decide (e.1 ≠ e.2))
      encOuter encEL := by
    apply filterWithInput hes_out
    have hV_in := hV_out.comp (fst encOuter encE)
    have he := snd encOuter encE
    have he1 := (fst encNat encNat).comp he
    have he2 := (snd encNat encNat).comp he
    exact bool_and'
      (bool_and' (decide_mem hV_in he1) (decide_mem hV_in he2))
      (bool_not.comp (decide_eq' he1 he2))
  apply mapWithInput hflt
  have hV_in := hV_out.comp (fst encOuter encE)
  have he := snd encOuter encE
  have he1 := (fst encNat encNat).comp he
  have he2 := (snd encNat encNat).comp he
  exact (binary_add' (computableInPolyTime_idxOfNat.comp (hV_in.prod he1)) (const 1)).prod
    (binary_add' (computableInPolyTime_idxOfNat.comp (hV_in.prod he2)) (const 1))

private theorem computableInPolyTime_sec5GadgetUndirSnaps :
    ComputableInPolyTime sec5GadgetUndirSnaps encUnary
      (encList (encList (encPair encNat encNat))) := by
  unfold sec5GadgetUndirSnaps
  have hn_bin := unary_to_binary
  have hV1 := computableInPolyTime_rangePlus1
  have hmatch : ComputableInPolyTime
      (fun n : ℕ ↦ (rangePlus1 n).map fun v ↦ (v, n + v))
      encUnary (encList (encPair encNat encNat)) := by
    apply mapWithInput hV1
    have hn1 := hn_bin.comp (fst encUnary encNat)
    have hv := snd encUnary encNat
    exact hv.prod (binary_add' hn1 hv)
  have hx1_list : ComputableInPolyTime
      (fun n : ℕ ↦ (rangePlus1 n).map fun v ↦ [(n + v, 2 * n + 1)])
      encUnary (encList (encList (encPair encNat encNat))) := by
    apply mapWithInput hV1
    have hn1 := hn_bin.comp (fst encUnary encNat)
    have hv := snd encUnary encNat
    have hx1 := binary_add' (binary_mul' (const 2) hn1) (const 1)
    exact cons' ((binary_add' hn1 hv).prod hx1) (const [])
  have hx3_list : ComputableInPolyTime
      (fun n : ℕ ↦ (rangePlus1 n).map fun v ↦ [(n + v, 2 * n + 3)])
      encUnary (encList (encList (encPair encNat encNat))) := by
    apply mapWithInput hV1
    have hn1 := hn_bin.comp (fst encUnary encNat)
    have hv := snd encUnary encNat
    have hx3 := binary_add' (binary_mul' (const 2) hn1) (const 3)
    exact cons' ((binary_add' hn1 hv).prod hx3) (const [])
  have hx1 := binary_add' (binary_mul' (const 2) hn_bin) (const 1)
  have hx2 := binary_add' (binary_mul' (const 2) hn_bin) (const 2)
  have hx3 := binary_add' (binary_mul' (const 2) hn_bin) (const 3)
  have hmid := cons' (cons' (hx1.prod hx2) (const []))
    (cons' (cons' (hx2.prod hx3) (const [])) (const []))
  exact listAppend'
    (listAppend'
      (listAppend' (listAppend' (cons' hmatch (const [])) hx1_list) hmid)
      hx3_list)
    (cons' hmatch (const []))

@[scoped fun_prop]
theorem computableInPolyTime_undirClosedSelfRed :
    ComputableInPolyTime undirClosedSelfRed encTCCInstance encTCCInstance := by
  unfold undirClosedSelfRed undirSelfRedGraph
  have htg := encTCCInstance_tgraph_polyTime id'
  have hk := encTCCInstance_k_polyTime id'
  have hV0 := TemporalGraphData.computableInPolyTime_distinctVerts.comp htg
  have hsnaps := (encTemporalGraphData_snapshots_polyTime id').comp htg
  have hn_un := (length_list encNat).comp hV0
  have h2n3_un := unary_add.comp ((unary_mul.comp ((const 2).prod hn_un)).prod (const 3))
  have hverts := computableInPolyTime_rangePlus1.comp h2n3_un
  have hrel := computableInPolyTime_relabelSnaps.comp (hV0.prod hsnaps)
  have hgad := computableInPolyTime_sec5GadgetUndirSnaps.comp hn_un
  exact encTCCInstance_mk_polyTime
    (encTemporalGraphData_mk_polyTime hverts (listAppend' hrel hgad)) hk

@[scoped fun_prop]
theorem computableInPolyTime_dirClosedSelfRed :
    ComputableInPolyTime dirClosedSelfRed encTCCInstance encTCCInstance := by
  unfold dirClosedSelfRed dirSelfRedGraph
  have htg := encTCCInstance_tgraph_polyTime id'
  have hk := encTCCInstance_k_polyTime id'
  have hV0 := TemporalGraphData.computableInPolyTime_distinctVerts.comp htg
  have hsnaps := (encTemporalGraphData_snapshots_polyTime id').comp htg
  have hn_un := (length_list encNat).comp hV0
  have h2n3_un := unary_add.comp ((unary_mul.comp ((const 2).prod hn_un)).prod (const 3))
  have hverts := computableInPolyTime_rangePlus1.comp h2n3_un
  have hrel := computableInPolyTime_relabelSnaps.comp (hV0.prod hsnaps)
  have hgad := computableInPolyTime_sec5GadgetUndirSnaps.comp hn_un
  have hsym_gad : ComputableInPolyTime
      (fun I : TCCInstance ↦
        (sec5GadgetUndirSnaps I.tgraph.distinctVerts.length).map symSnapEdges)
      encTCCInstance (encList (encList (encPair encNat encNat))) := by
    unfold symSnapEdges
    apply mapWithInput hgad
    have hes := snd encTCCInstance (encList (encPair encNat encNat))
    refine listAppend' hes (mapWithInput hes ?_)
    have he := snd (encPair encTCCInstance (encList (encPair encNat encNat)))
      (encPair encNat encNat)
    exact ((snd encNat encNat).comp he).prod ((fst encNat encNat).comp he)
  exact encTCCInstance_mk_polyTime
    (encTemporalGraphData_mk_polyTime hverts (listAppend' hrel hsym_gad)) hk

/-! ### Snapshot Structure and Undirected-to-Directed Reduction Identity -/

theorem mem_selfRed_vertices_iff (𝒢 : TemporalGraphData) (v : ℕ) :
    v ∈ (dirSelfRedGraph 𝒢).vertices ↔ 1 ≤ v ∧ v ≤ 2 * 𝒢.distinctVerts.length + 3 := by
  simp only [dirSelfRedGraph, rangePlus1, rangeBin_eq, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨v - 1, by omega, by omega⟩

theorem mem_undirSelfRed_vertices_iff (𝒢 : TemporalGraphData) (v : ℕ) :
    v ∈ (undirSelfRedGraph 𝒢).vertices ↔ 1 ≤ v ∧ v ≤ 2 * 𝒢.distinctVerts.length + 3 :=
  mem_selfRed_vertices_iff 𝒢 v

private theorem sec5GadgetUndirSnaps_length (n : ℕ) :
    (sec5GadgetUndirSnaps n).length = 2 * n + 4 := by
  simp only [sec5GadgetUndirSnaps, rangePlus1, rangeBin_eq, List.length_append, List.length_cons,
    List.length_nil, List.length_map, List.length_range]
  omega

private theorem sec5GadgetUndirSnaps_getElem (n k : ℕ) (hk : k < 2 * n + 4) :
    let V₁ := rangePlus1 n
    let matchVV := V₁.map fun v ↦ (v, n + v)
    (sec5GadgetUndirSnaps n)[k]'(by rw [sec5GadgetUndirSnaps_length]; exact hk) =
      if k = 0 then matchVV
      else if k ≤ n then [(n + k, 2 * n + 1)]
      else if k = n + 1 then [(2 * n + 1, 2 * n + 2)]
      else if k = n + 2 then [(2 * n + 2, 2 * n + 3)]
      else if k ≤ 2 * n + 2 then [(n + (k - (n + 2)), 2 * n + 3)]
      else matchVV := by
  dsimp only
  set V₁ := rangePlus1 n
  set matchVV := V₁.map fun v ↦ (v, n + v)
  have hV₁_len : V₁.length = n := by simp [V₁, rangePlus1, rangeBin_eq]
  have hV₁_get : ∀ i (hi : i < V₁.length), V₁[i]'hi = i + 1 := by
    intro i hi; simp [V₁, rangePlus1, rangeBin_eq]
  have hk_def : k < ([matchVV] ++ (V₁.map fun v ↦ [(n + v, 2 * n + 1)]) ++
      [[(2 * n + 1, 2 * n + 2)], [(2 * n + 2, 2 * n + 3)]] ++
      (V₁.map fun v ↦ [(n + v, 2 * n + 3)]) ++ [matchVV]).length := by
    simp [hV₁_len]; omega
  change ([matchVV] ++ (V₁.map fun v ↦ [(n + v, 2 * n + 1)]) ++
      [[(2 * n + 1, 2 * n + 2)], [(2 * n + 2, 2 * n + 3)]] ++
      (V₁.map fun v ↦ [(n + v, 2 * n + 3)]) ++ [matchVV])[k]'hk_def = _
  split_ifs with h0 h1 h2 h3 h4
  · subst h0
    rw [List.getElem_append_left (by simp [hV₁_len]),
      List.getElem_append_left (by simp [hV₁_len]),
      List.getElem_append_left (by simp [hV₁_len]),
      List.getElem_append_left (by simp)]
    rfl
  · rw [List.getElem_append_left (by simp [hV₁_len]; omega),
      List.getElem_append_left (by simp [hV₁_len]; omega),
      List.getElem_append_left (by simp [hV₁_len]; omega),
      List.getElem_append_right (by simp; omega)]
    simp only [List.length_singleton, List.getElem_map]
    rw [hV₁_get (k - 1) (by omega)]
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq]
  · subst h2
    rw [List.getElem_append_left (by simp [hV₁_len]),
      List.getElem_append_left (by simp [hV₁_len]),
      List.getElem_append_right (by simp [hV₁_len])]
    simp [hV₁_len]
  · subst h3
    rw [List.getElem_append_left (by simp [hV₁_len]),
      List.getElem_append_left (by simp [hV₁_len]),
      List.getElem_append_right (by simp [hV₁_len])]
    simp [hV₁_len]
  · rw [List.getElem_append_left (by simp [hV₁_len]; omega),
      List.getElem_append_right (by simp [hV₁_len]; omega)]
    have hlen_pre : ([matchVV] ++ List.map (fun v ↦ [(n + v, 2 * n + 1)]) V₁ ++
        [[(2 * n + 1, 2 * n + 2)], [(2 * n + 2, 2 * n + 3)]]).length = n + 3 := by
      simp [hV₁_len]
    simp only [hlen_pre, List.getElem_map]
    rw [hV₁_get (k - (n + 3)) (by omega)]
    have hk_eq : k - (n + 3) + 1 = k - (n + 2) := by omega
    rw [hk_eq]
  · have hk_last : k = 2 * n + 3 := by omega
    subst hk_last
    rw [List.getElem_append_right (by simp [hV₁_len]; omega)]
    simp [hV₁_len]

theorem dirSelfRedGraph_lifetime (𝒢 : TemporalGraphData) :
    (dirSelfRedGraph 𝒢).toDirTemporalGraph.lifetime =
      𝒢.snapshots.length + (2 * 𝒢.distinctVerts.length + 4) := by
  simp [dirSelfRedGraph, relabelSnaps, sec5GadgetUndirSnaps_length]

private theorem mem_relabelSnap_iff (V₀ : List ℕ) (es : List (ℕ × ℕ)) (u v : ℕ) :
    (u, v) ∈ relabelSnap V₀ es ↔
      ∃ a b, a ∈ V₀ ∧ b ∈ V₀ ∧ a ≠ b ∧ (a, b) ∈ es ∧
        u = V₀.idxOf a + 1 ∧ v = V₀.idxOf b + 1 := by
  simp only [relabelSnap, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, ⟨hes, ⟨ha, hb⟩, hab⟩, hu, hv⟩
    exact ⟨a, b, ha, hb, hab, hes, hu.symm, hv.symm⟩
  · rintro ⟨a, b, ha, hb, hab, hes, rfl, rfl⟩
    exact ⟨a, b, ⟨hes, ⟨ha, hb⟩, hab⟩, rfl, rfl⟩

theorem dirSelfRedGraph_snap_lt (𝒢 : TemporalGraphData)
    {t : Fin (dirSelfRedGraph 𝒢).toDirTemporalGraph.lifetime}
    (ht : t.1 < 𝒢.snapshots.length) (u v : {x // x ∈ (dirSelfRedGraph 𝒢).vertices}) :
    ((dirSelfRedGraph 𝒢).toDirTemporalGraph.snapshot t).Adj u v ↔
      u.1 ≤ 𝒢.distinctVerts.length ∧ v.1 ≤ 𝒢.distinctVerts.length ∧ u.1 ≠ v.1 ∧
        (𝒢.distinctVerts.getD (u.1 - 1) 0, 𝒢.distinctVerts.getD (v.1 - 1) 0) ∈
          𝒢.snapshots[t.1] := by
  set V₀ := 𝒢.distinctVerts
  have hnd : V₀.Nodup := 𝒢.nodup_distinctVerts
  have hu_ge : 1 ≤ u.1 := ((mem_selfRed_vertices_iff 𝒢 u.1).mp u.2).1
  have hv_ge : 1 ≤ v.1 := ((mem_selfRed_vertices_iff 𝒢 v.1).mp v.2).1
  have ht' : t.1 < (dirSelfRedGraph 𝒢).snapshots.length := t.2
  change (u.1 ≠ v.1 ∧ (u.1, v.1) ∈ (dirSelfRedGraph 𝒢).snapshots[t.1]'ht') ↔ _
  have hget : (dirSelfRedGraph 𝒢).snapshots[t.1]'ht' = relabelSnap V₀ (𝒢.snapshots[t.1]'ht) := by
    simp only [dirSelfRedGraph]
    rw [List.getElem_append_left (by simp [relabelSnaps, ht])]
    simp [relabelSnaps, V₀]
  rw [hget, mem_relabelSnap_iff V₀]
  constructor
  · rintro ⟨hne, a, b, ha, hb, _, hes, hu_eq, hv_eq⟩
    have ha_lt := List.idxOf_lt_length_of_mem ha
    have hb_lt := List.idxOf_lt_length_of_mem hb
    refine ⟨by omega, by omega, hne, ?_⟩
    have hu1 : u.1 - 1 = V₀.idxOf a := by omega
    have hv1 : v.1 - 1 = V₀.idxOf b := by omega
    rw [hu1, hv1, List.getD_eq_getElem _ _ ha_lt, List.getD_eq_getElem _ _ hb_lt,
      List.getElem_idxOf ha_lt, List.getElem_idxOf hb_lt]
    exact hes
  · rintro ⟨hu_le, hv_le, hne, hes⟩
    have hu_lt : u.1 - 1 < V₀.length := by omega
    have hv_lt : v.1 - 1 < V₀.length := by omega
    rw [List.getD_eq_getElem _ _ hu_lt, List.getD_eq_getElem _ _ hv_lt] at hes
    refine ⟨hne, V₀[u.1 - 1], V₀[v.1 - 1], List.getElem_mem hu_lt, List.getElem_mem hv_lt,
      fun heq ↦ hne (by have := (hnd.getElem_inj_iff (hi := hu_lt) (hj := hv_lt)).mp heq; omega),
      hes, ?_, ?_⟩
    · rw [hnd.idxOf_getElem (u.1 - 1) hu_lt]; omega
    · rw [hnd.idxOf_getElem (v.1 - 1) hv_lt]; omega

/-- Symmetric unordered pair predicate on vertex labels. -/
@[expose]
def symEdgePair (p : ℕ × ℕ) (x y : ℕ) : Prop :=
  (x = p.1 ∧ y = p.2) ∨ (x = p.2 ∧ y = p.1)

private theorem mem_symSnapEdges_singleton (a b u v : ℕ) (hab : a ≠ b) :
    u ≠ v ∧ (u, v) ∈ symSnapEdges [(a, b)] ↔ symEdgePair (a, b) u v := by
  simp only [symSnapEdges, symEdgePair, List.map_cons, List.map_nil, List.singleton_append,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega, h⟩⟩

private theorem mem_symSnapEdges_matchVV (n u v : ℕ) :
    u ≠ v ∧ (u, v) ∈ symSnapEdges ((rangePlus1 n).map fun x ↦ (x, n + x)) ↔
      ∃ x, 1 ≤ x ∧ x ≤ n ∧ symEdgePair (x, n + x) u v := by
  simp only [symSnapEdges, symEdgePair, rangePlus1, rangeBin_eq, List.mem_append, List.mem_map,
    List.mem_range]
  constructor
  · rintro ⟨_, ⟨w, ⟨i, hi, rfl⟩, heq⟩ | ⟨p, ⟨w, ⟨i, hi, rfl⟩, hp⟩, hswap⟩⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨i + 1, by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩
    · subst hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hswap
      exact ⟨i + 1, by omega, by omega, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨x, hx1, hx2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨by omega, Or.inl ⟨u, ⟨u - 1, by omega, by omega⟩, rfl⟩⟩
    · exact ⟨by omega, Or.inr ⟨(v, n + v), ⟨v, ⟨v - 1, by omega, by omega⟩, rfl⟩, rfl⟩⟩

theorem dirSelfRedGraph_snap_ge (𝒢 : TemporalGraphData)
    {t : Fin (dirSelfRedGraph 𝒢).toDirTemporalGraph.lifetime}
    (ht : 𝒢.snapshots.length ≤ t.1) (u v : {x // x ∈ (dirSelfRedGraph 𝒢).vertices}) :
    let n := 𝒢.distinctVerts.length
    let k := t.1 - 𝒢.snapshots.length
    ((dirSelfRedGraph 𝒢).toDirTemporalGraph.snapshot t).Adj u v ↔
      if k = 0 then ∃ x, 1 ≤ x ∧ x ≤ n ∧ symEdgePair (x, n + x) u.1 v.1
      else if k ≤ n then symEdgePair (n + k, 2 * n + 1) u.1 v.1
      else if k = n + 1 then symEdgePair (2 * n + 1, 2 * n + 2) u.1 v.1
      else if k = n + 2 then symEdgePair (2 * n + 2, 2 * n + 3) u.1 v.1
      else if k ≤ 2 * n + 2 then symEdgePair (n + (k - (n + 2)), 2 * n + 3) u.1 v.1
      else ∃ x, 1 ≤ x ∧ x ≤ n ∧ symEdgePair (x, n + x) u.1 v.1 := by
  set n := 𝒢.distinctVerts.length
  set L := 𝒢.snapshots.length
  have hlife := dirSelfRedGraph_lifetime 𝒢
  have hk_lt : t.1 - L < 2 * n + 4 := by omega
  have ht' : t.1 < (dirSelfRedGraph 𝒢).snapshots.length := t.2
  change (u.1 ≠ v.1 ∧ (u.1, v.1) ∈ (dirSelfRedGraph 𝒢).snapshots[t.1]'ht') ↔ _
  have hget : (dirSelfRedGraph 𝒢).snapshots[t.1]'ht' =
      symSnapEdges ((sec5GadgetUndirSnaps n)[t.1 - L]'(by
        rw [sec5GadgetUndirSnaps_length]; exact hk_lt)) := by
    simp only [dirSelfRedGraph]
    rw [List.getElem_append_right (by simp [relabelSnaps, L, ht])]
    simp [relabelSnaps, n, L]
  rw [hget, sec5GadgetUndirSnaps_getElem n (t.1 - L) hk_lt]
  split_ifs with h0 h1 h2 h3 h4
  · exact mem_symSnapEdges_matchVV n u.1 v.1
  · exact mem_symSnapEdges_singleton _ _ u.1 v.1 (by omega)
  · exact mem_symSnapEdges_singleton _ _ u.1 v.1 (by omega)
  · exact mem_symSnapEdges_singleton _ _ u.1 v.1 (by omega)
  · exact mem_symSnapEdges_singleton _ _ u.1 v.1 (by omega)
  · exact mem_symSnapEdges_matchVV n u.1 v.1

private theorem symmetrizeSnapshots_distinctVerts (𝒢 : TemporalGraphData) :
    𝒢.symmetrizeSnapshots.distinctVerts = 𝒢.distinctVerts :=
  rfl

private theorem heq_fin_fun_sec5 {L₁ L₂ : ℕ} {α : Type*} {f : Fin L₁ → α} {g : Fin L₂ → α}
    (hL : L₁ = L₂) (h : ∀ (i : ℕ) (h₁ : i < L₁) (h₂ : i < L₂), f ⟨i, h₁⟩ = g ⟨i, h₂⟩) :
    HEq f g := by
  subst hL
  exact heq_of_eq (funext fun ⟨i, hi⟩ ↦ h i hi hi)

/-- Canonical identification `(undirSelfRedGraph 𝒢).toTemporalGraph.toDirected =
(dirSelfRedGraph 𝒢.symmetrizeSnapshots).toDirTemporalGraph` (on the shared vertex subtype). -/
theorem undirSelfRedGraph_toDirected_eq (𝒢 : TemporalGraphData) :
    (undirSelfRedGraph 𝒢).toTemporalGraph.toDirected =
      (dirSelfRedGraph 𝒢.symmetrizeSnapshots).toDirTemporalGraph := by
  have hL : (undirSelfRedGraph 𝒢).toTemporalGraph.toDirected.lifetime =
      (dirSelfRedGraph 𝒢.symmetrizeSnapshots).toDirTemporalGraph.lifetime := by
    change (undirSelfRedGraph 𝒢).snapshots.length =
      (dirSelfRedGraph 𝒢.symmetrizeSnapshots).snapshots.length
    simp only [undirSelfRedGraph, dirSelfRedGraph, symmetrizeSnapshots_distinctVerts,
      relabelSnaps, List.length_append, List.length_map]
    simp [TemporalGraphData.symmetrizeSnapshots_snapshots]
  refine DirectedTemporalGraph.ext hL (heq_fin_fun_sec5 hL fun i h₁ h₂ ↦ ?_)
  ext u v
  have h₁' : i < (undirSelfRedGraph 𝒢).snapshots.length := h₁
  have h₂' : i < (dirSelfRedGraph 𝒢.symmetrizeSnapshots).snapshots.length := h₂
  change (Graph.mk (undirSelfRedGraph 𝒢).vertices
      ((undirSelfRedGraph 𝒢).snapshots[i]'h₁')).toSimpleGraph.Adj u.1 v.1 ↔
    u.1 ≠ v.1 ∧ (u.1, v.1) ∈ (dirSelfRedGraph 𝒢.symmetrizeSnapshots).snapshots[i]'h₂'
  rw [Graph.toSimpleGraph_adj]
  set V₀ := 𝒢.distinctVerts
  by_cases hi_lt : i < 𝒢.snapshots.length
  · have hget1 : (undirSelfRedGraph 𝒢).snapshots[i]'h₁' =
        relabelSnap V₀ (𝒢.snapshots[i]'hi_lt) := by
      simp only [undirSelfRedGraph]
      rw [List.getElem_append_left (by simp [relabelSnaps, hi_lt])]
      simp [relabelSnaps, V₀]
    have hget2 : (dirSelfRedGraph 𝒢.symmetrizeSnapshots).snapshots[i]'h₂' =
        relabelSnap V₀ (symSnapEdges (𝒢.snapshots[i]'hi_lt)) := by
      simp only [dirSelfRedGraph, symmetrizeSnapshots_distinctVerts]
      rw [List.getElem_append_left (by simp [relabelSnaps,
        TemporalGraphData.symmetrizeSnapshots_snapshots, hi_lt])]
      simp [relabelSnaps, TemporalGraphData.symmetrizeSnapshots_snapshots, symSnapEdges, V₀]
    rw [hget1, hget2, mem_relabelSnap_iff V₀, mem_relabelSnap_iff V₀, mem_relabelSnap_iff V₀]
    simp only [symSnapEdges, List.mem_append, List.mem_map, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, ⟨a, b, ha, hb, hab, hes, hu_eq, hv_eq⟩ | ⟨a, b, ha, hb, hab, hes, hv_eq, hu_eq⟩⟩
      · exact ⟨hne, a, b, ha, hb, hab, Or.inl hes, hu_eq, hv_eq⟩
      · exact ⟨hne, b, a, hb, ha, hab.symm, Or.inr ⟨a, b, hes, rfl, rfl⟩, hu_eq, hv_eq⟩
    · rintro ⟨hne, a, b, ha, hb, hab, hes | ⟨c, d, hcd, rfl, rfl⟩, hu_eq, hv_eq⟩
      · exact ⟨hne, Or.inl ⟨a, b, ha, hb, hab, hes, hu_eq, hv_eq⟩⟩
      · exact ⟨hne, Or.inr ⟨c, d, hb, ha, hab.symm, hcd, hv_eq, hu_eq⟩⟩
  · push Not at hi_lt
    have hk_lt : i - 𝒢.snapshots.length < 2 * V₀.length + 4 := by
      have : (undirSelfRedGraph 𝒢).snapshots.length = 𝒢.snapshots.length + (2 * V₀.length + 4) := by
        simp [undirSelfRedGraph, relabelSnaps, sec5GadgetUndirSnaps_length, V₀]
      omega
    have hget1 : (undirSelfRedGraph 𝒢).snapshots[i]'h₁' =
        (sec5GadgetUndirSnaps V₀.length)[i - 𝒢.snapshots.length]'(by
          rw [sec5GadgetUndirSnaps_length]; exact hk_lt) := by
      simp only [undirSelfRedGraph]
      rw [List.getElem_append_right (by simp [relabelSnaps, hi_lt])]
      simp [relabelSnaps, V₀]
    have hget2 : (dirSelfRedGraph 𝒢.symmetrizeSnapshots).snapshots[i]'h₂' =
        symSnapEdges ((sec5GadgetUndirSnaps V₀.length)[i - 𝒢.snapshots.length]'(by
          rw [sec5GadgetUndirSnaps_length]; exact hk_lt)) := by
      simp only [dirSelfRedGraph, symmetrizeSnapshots_distinctVerts]
      rw [List.getElem_append_right (by simp [relabelSnaps,
        TemporalGraphData.symmetrizeSnapshots_snapshots, hi_lt])]
      simp [relabelSnaps, TemporalGraphData.symmetrizeSnapshots_snapshots, V₀]
    rw [hget1, hget2]
    simp only [symSnapEdges, List.mem_append, List.mem_map, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact ⟨hne, Or.inl h⟩
      · exact ⟨hne, Or.inr ⟨v.1, u.1, h, rfl, rfl⟩⟩
    · rintro ⟨hne, h | ⟨a, b, hab, rfl, rfl⟩⟩
      · exact ⟨hne, Or.inl h⟩
      · exact ⟨hne, Or.inr hab⟩

/-! ### Explicit 2-Step and 3-Step Strict Temporal Paths and Claim `\ref{nearly complete}` -/

/-- Two-step strict temporal path `a →[t₁] b →[t₂] c` with `t₁ < t₂`. -/
@[expose]
def path2Strict {V : Type*} {ℋ : DirectedTemporalGraph V} {a b c : V}
    {t₁ t₂ : Fin ℋ.lifetime} (ht12 : t₁.1 < t₂.1)
    (h1 : (ℋ.snapshot t₁).Adj a b) (h2 : (ℋ.snapshot t₂).Adj b c) :
    ℋ.TemporalPath true a c where
  verts := [a, b, c]
  verts_ne_nil := List.cons_ne_nil _ _
  head_eq := rfl
  getLast_eq := rfl
  times := [t₁, t₂]
  length_verts := rfl
  adj_step i hi := by
    rcases (by simp at hi; omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact h1
    · exact h2
  time_chain := by
    simp [timeRel_true, Fin.lt_def, ht12]

@[simp]
theorem path2Strict_verts {V : Type*} {ℋ : DirectedTemporalGraph V} {a b c : V}
    {t₁ t₂ : Fin ℋ.lifetime} (ht12 : t₁.1 < t₂.1)
    (h1 : (ℋ.snapshot t₁).Adj a b) (h2 : (ℋ.snapshot t₂).Adj b c) :
    (path2Strict ht12 h1 h2).verts = [a, b, c] :=
  rfl

@[simp]
theorem path2Strict_times {V : Type*} {ℋ : DirectedTemporalGraph V} {a b c : V}
    {t₁ t₂ : Fin ℋ.lifetime} (ht12 : t₁.1 < t₂.1)
    (h1 : (ℋ.snapshot t₁).Adj a b) (h2 : (ℋ.snapshot t₂).Adj b c) :
    (path2Strict ht12 h1 h2).times = [t₁, t₂] :=
  rfl

/-- Three-step strict temporal path `a →[t₁] b →[t₂] c →[t₃] d` with `t₁ < t₂ < t₃`. -/
@[expose]
def path3Strict {V : Type*} {ℋ : DirectedTemporalGraph V} {a b c d : V}
    {t₁ t₂ t₃ : Fin ℋ.lifetime} (ht12 : t₁.1 < t₂.1) (ht23 : t₂.1 < t₃.1)
    (h1 : (ℋ.snapshot t₁).Adj a b) (h2 : (ℋ.snapshot t₂).Adj b c)
    (h3 : (ℋ.snapshot t₃).Adj c d) :
    ℋ.TemporalPath true a d where
  verts := [a, b, c, d]
  verts_ne_nil := List.cons_ne_nil _ _
  head_eq := rfl
  getLast_eq := rfl
  times := [t₁, t₂, t₃]
  length_verts := rfl
  adj_step i hi := by
    rcases (by simp at hi; omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  time_chain := by
    simp [timeRel_true, Fin.lt_def, ht12, ht23]

@[simp]
theorem path3Strict_verts {V : Type*} {ℋ : DirectedTemporalGraph V} {a b c d : V}
    {t₁ t₂ t₃ : Fin ℋ.lifetime} (ht12 : t₁.1 < t₂.1) (ht23 : t₂.1 < t₃.1)
    (h1 : (ℋ.snapshot t₁).Adj a b) (h2 : (ℋ.snapshot t₂).Adj b c)
    (h3 : (ℋ.snapshot t₃).Adj c d) :
    (path3Strict ht12 ht23 h1 h2 h3).verts = [a, b, c, d] :=
  rfl

@[simp]
theorem path3Strict_times {V : Type*} {ℋ : DirectedTemporalGraph V} {a b c d : V}
    {t₁ t₂ t₃ : Fin ℋ.lifetime} (ht12 : t₁.1 < t₂.1) (ht23 : t₂.1 < t₃.1)
    (h1 : (ℋ.snapshot t₁).Adj a b) (h2 : (ℋ.snapshot t₂).Adj b c)
    (h3 : (ℋ.snapshot t₃).Adj c d) :
    (path3Strict ht12 ht23 h1 h2 h3).times = [t₁, t₂, t₃] :=
  rfl

/-- Vertex `x_1 = 2n + 1` in `dirSelfRedGraph 𝒢`. -/
@[expose]
def sec5X1 (𝒢 : TemporalGraphData) : {v // v ∈ (dirSelfRedGraph 𝒢).vertices} :=
  ⟨2 * 𝒢.distinctVerts.length + 1, (mem_selfRed_vertices_iff 𝒢 _).mpr ⟨by omega, by omega⟩⟩

@[simp]
theorem sec5X1_val (𝒢 : TemporalGraphData) :
    (sec5X1 𝒢).1 = 2 * 𝒢.distinctVerts.length + 1 :=
  rfl

/-- Vertex `x_2 = 2n + 2` in `dirSelfRedGraph 𝒢`. -/
@[expose]
def sec5X2 (𝒢 : TemporalGraphData) : {v // v ∈ (dirSelfRedGraph 𝒢).vertices} :=
  ⟨2 * 𝒢.distinctVerts.length + 2, (mem_selfRed_vertices_iff 𝒢 _).mpr ⟨by omega, by omega⟩⟩

@[simp]
theorem sec5X2_val (𝒢 : TemporalGraphData) :
    (sec5X2 𝒢).1 = 2 * 𝒢.distinctVerts.length + 2 :=
  rfl

/-- Vertex `x_3 = 2n + 3` in `dirSelfRedGraph 𝒢`. -/
@[expose]
def sec5X3 (𝒢 : TemporalGraphData) : {v // v ∈ (dirSelfRedGraph 𝒢).vertices} :=
  ⟨2 * 𝒢.distinctVerts.length + 3, (mem_selfRed_vertices_iff 𝒢 _).mpr ⟨by omega, by omega⟩⟩

@[simp]
theorem sec5X3_val (𝒢 : TemporalGraphData) :
    (sec5X3 𝒢).1 = 2 * 𝒢.distinctVerts.length + 3 :=
  rfl

private def sec5Fin (𝒢 : TemporalGraphData) (k : ℕ)
    (hk : k < 2 * 𝒢.distinctVerts.length + 4) :
    Fin (dirSelfRedGraph 𝒢).toDirTemporalGraph.lifetime :=
  ⟨𝒢.snapshots.length + k, by rw [dirSelfRedGraph_lifetime]; omega⟩

@[simp]
private theorem sec5Fin_val (𝒢 : TemporalGraphData) (k : ℕ)
    (hk : k < 2 * 𝒢.distinctVerts.length + 4) :
    (sec5Fin 𝒢 k hk).1 = 𝒢.snapshots.length + k :=
  rfl

private theorem gad_adj_match0 (𝒢 : TemporalGraphData)
    {u v : {x // x ∈ (dirSelfRedGraph 𝒢).vertices}}
    {x : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ 𝒢.distinctVerts.length)
    (hp : symEdgePair (x, 𝒢.distinctVerts.length + x) u.1 v.1) :
    ((dirSelfRedGraph 𝒢).toDirTemporalGraph.snapshot (sec5Fin 𝒢 0 (by omega))).Adj u v := by
  refine (dirSelfRedGraph_snap_ge 𝒢 (Nat.le_add_right _ 0) u v).mpr ?_
  simp only [sec5Fin_val, Nat.add_sub_cancel_left, ↓reduceIte]
  exact ⟨x, hx1, hxn, hp⟩

private theorem gad_adj_x1 (𝒢 : TemporalGraphData)
    {u v : {x // x ∈ (dirSelfRedGraph 𝒢).vertices}}
    {x : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ 𝒢.distinctVerts.length)
    (hp : symEdgePair (𝒢.distinctVerts.length + x, 2 * 𝒢.distinctVerts.length + 1) u.1 v.1) :
    ((dirSelfRedGraph 𝒢).toDirTemporalGraph.snapshot (sec5Fin 𝒢 x (by omega))).Adj u v := by
  refine (dirSelfRedGraph_snap_ge 𝒢 (Nat.le_add_right _ x) u v).mpr ?_
  simp only [sec5Fin_val, Nat.add_sub_cancel_left]
  rw [ite_eq_right (by omega), ite_eq_left hxn]
  exact hp

private theorem gad_adj_12 (𝒢 : TemporalGraphData)
    {u v : {x // x ∈ (dirSelfRedGraph 𝒢).vertices}}
    (hp : symEdgePair (2 * 𝒢.distinctVerts.length + 1, 2 * 𝒢.distinctVerts.length + 2) u.1 v.1) :
    ((dirSelfRedGraph 𝒢).toDirTemporalGraph.snapshot
      (sec5Fin 𝒢 (𝒢.distinctVerts.length + 1) (by omega))).Adj u v := by
  refine (dirSelfRedGraph_snap_ge 𝒢 (Nat.le_add_right _ _) u v).mpr ?_
  simp only [sec5Fin_val, Nat.add_sub_cancel_left, ↓reduceIte]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact hp

private theorem gad_adj_23 (𝒢 : TemporalGraphData)
    {u v : {x // x ∈ (dirSelfRedGraph 𝒢).vertices}}
    (hp : symEdgePair (2 * 𝒢.distinctVerts.length + 2, 2 * 𝒢.distinctVerts.length + 3) u.1 v.1) :
    ((dirSelfRedGraph 𝒢).toDirTemporalGraph.snapshot
      (sec5Fin 𝒢 (𝒢.distinctVerts.length + 2) (by omega))).Adj u v := by
  refine (dirSelfRedGraph_snap_ge 𝒢 (Nat.le_add_right _ _) u v).mpr ?_
  simp only [sec5Fin_val, Nat.add_sub_cancel_left, ↓reduceIte]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  exact hp

private theorem gad_adj_x3 (𝒢 : TemporalGraphData)
    {u v : {x // x ∈ (dirSelfRedGraph 𝒢).vertices}}
    {x : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ 𝒢.distinctVerts.length)
    (hp : symEdgePair (𝒢.distinctVerts.length + x, 2 * 𝒢.distinctVerts.length + 3) u.1 v.1) :
    ((dirSelfRedGraph 𝒢).toDirTemporalGraph.snapshot
      (sec5Fin 𝒢 (𝒢.distinctVerts.length + 2 + x) (by omega))).Adj u v := by
  refine (dirSelfRedGraph_snap_ge 𝒢 (Nat.le_add_right _ _) u v).mpr ?_
  simp only [sec5Fin_val, Nat.add_sub_cancel_left]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]
  exact hp

private theorem gad_adj_match_end (𝒢 : TemporalGraphData)
    {u v : {x // x ∈ (dirSelfRedGraph 𝒢).vertices}}
    {x : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ 𝒢.distinctVerts.length)
    (hp : symEdgePair (x, 𝒢.distinctVerts.length + x) u.1 v.1) :
    ((dirSelfRedGraph 𝒢).toDirTemporalGraph.snapshot
      (sec5Fin 𝒢 (2 * 𝒢.distinctVerts.length + 3) (by omega))).Adj u v := by
  refine (dirSelfRedGraph_snap_ge 𝒢 (Nat.le_add_right _ _) u v).mpr ?_
  simp only [sec5Fin_val, Nat.add_sub_cancel_left]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]
  exact ⟨x, hx1, hxn, hp⟩

/-- **Claim (`\label{nearly complete}`, directed, `Main-Transitivity.tex:1509`)**:
in `dirSelfRedGraph 𝒢`, `(x_3, x_1)` is the unique missing arc of the reachability digraph
`G_R'`. -/
theorem claim_nearly_complete_dir (strict : Bool) (𝒢 : TemporalGraphData) :
    let G_R := (dirSelfRedGraph 𝒢).toDirTemporalGraph.reachabilityDigraph strict
    ¬G_R.Adj (sec5X3 𝒢) (sec5X1 𝒢) ∧
      (∀ u v, u ≠ v → (u, v) ≠ (sec5X3 𝒢, sec5X1 𝒢) → G_R.Adj u v) ∧
      IsMissingSingleArc G_R := by
  set n := 𝒢.distinctVerts.length
  set L := 𝒢.snapshots.length
  have hnot31 : ¬(dirSelfRedGraph 𝒢).toDirTemporalGraph.Reaches strict (sec5X3 𝒢) (sec5X1 𝒢) := by
    refine DirectedTemporalGraph.not_reaches_of_out_gt_in
      (fun h ↦ by have := congrArg Subtype.val h; dsimp [sec5X3, sec5X1] at this; omega)
      (L + n + 1) (fun t w hadj ↦ ?_) (fun t w hadj ↦ ?_)
    · by_cases ht : t.1 < L
      · obtain ⟨hu_le, _, _, _⟩ := (dirSelfRedGraph_snap_lt 𝒢 ht (sec5X3 𝒢) w).mp hadj
        dsimp [sec5X3, n] at hu_le; omega
      · have hg := (dirSelfRedGraph_snap_ge 𝒢 (Nat.le_of_not_lt ht) (sec5X3 𝒢) w).mp hadj
        split_ifs at hg with h0 h1 h2 h3 h4
        · obtain ⟨x, _, hx, hs⟩ := hg
          rcases hs with ⟨h, _⟩ | ⟨h, _⟩ <;> (dsimp [sec5X3] at h; omega)
        · rcases hg with ⟨h, _⟩ | ⟨h, _⟩ <;> (dsimp [sec5X3] at h; omega)
        · rcases hg with ⟨h, _⟩ | ⟨h, _⟩ <;> (dsimp [sec5X3] at h; omega)
        · omega
        · omega
        · obtain ⟨x, _, hx, hs⟩ := hg
          rcases hs with ⟨h, _⟩ | ⟨h, _⟩ <;> (dsimp [sec5X3] at h; omega)
    · by_cases ht : t.1 < L
      · obtain ⟨_, hv_le, _, _⟩ := (dirSelfRedGraph_snap_lt 𝒢 ht w (sec5X1 𝒢)).mp hadj
        dsimp [sec5X1, n] at hv_le; omega
      · have hg := (dirSelfRedGraph_snap_ge 𝒢 (Nat.le_of_not_lt ht) w (sec5X1 𝒢)).mp hadj
        split_ifs at hg with h0 h1 h2 h3 h4
        · obtain ⟨x, _, hx, hs⟩ := hg
          rcases hs with ⟨_, h⟩ | ⟨_, h⟩ <;> (dsimp [sec5X1] at h; omega)
        · omega
        · omega
        · rcases hg with ⟨_, h⟩ | ⟨_, h⟩ <;> (dsimp [sec5X1] at h; omega)
        · rcases hg with ⟨_, h⟩ | ⟨_, h⟩ <;> (dsimp [sec5X1] at h; omega)
        · obtain ⟨x, _, hx, hs⟩ := hg
          rcases hs with ⟨_, h⟩ | ⟨_, h⟩ <;> (dsimp [sec5X1] at h; omega)
  have hadj_12 := gad_adj_12 𝒢 (u := sec5X1 𝒢) (v := sec5X2 𝒢) (Or.inl ⟨rfl, rfl⟩)
  have hadj_21 := gad_adj_12 𝒢 (u := sec5X2 𝒢) (v := sec5X1 𝒢) (Or.inr ⟨rfl, rfl⟩)
  have hadj_23 := gad_adj_23 𝒢 (u := sec5X2 𝒢) (v := sec5X3 𝒢) (Or.inl ⟨rfl, rfl⟩)
  have hadj_32 := gad_adj_23 𝒢 (u := sec5X3 𝒢) (v := sec5X2 𝒢) (Or.inr ⟨rfl, rfl⟩)
  have hall_other : ∀ u v : {x // x ∈ (dirSelfRedGraph 𝒢).vertices},
      u ≠ v → (u, v) ≠ (sec5X3 𝒢, sec5X1 𝒢) →
      (dirSelfRedGraph 𝒢).toDirTemporalGraph.Reaches true u v := by
    intro u v huv hne_pair
    rw [DirectedTemporalGraph.reaches_iff]
    have h_to_x2 : ∀ a : {x // x ∈ (dirSelfRedGraph 𝒢).vertices}, a ≠ sec5X3 𝒢 →
        ∃ p : (dirSelfRedGraph 𝒢).toDirTemporalGraph.TemporalPath true a (sec5X2 𝒢),
          ∀ t ∈ p.times, t.1 ≤ L + n + 1 := by
      intro a ha3
      obtain ⟨ha1, ha_hi⟩ := (mem_selfRed_vertices_iff 𝒢 a.1).mp a.2
      by_cases ha_orig : a.1 ≤ n
      · let a' : {x // x ∈ (dirSelfRedGraph 𝒢).vertices} :=
          ⟨n + a.1, (mem_selfRed_vertices_iff 𝒢 _).mpr ⟨by omega, by omega⟩⟩
        have hs0 := gad_adj_match0 𝒢 (u := a) (v := a') ha1 ha_orig (Or.inl ⟨rfl, rfl⟩)
        have hs1 := gad_adj_x1 𝒢 (u := a') (v := sec5X1 𝒢) ha1 ha_orig (Or.inl ⟨rfl, rfl⟩)
        refine ⟨path3Strict (by simp; omega) (by simp; omega) hs0 hs1 hadj_12,
          fun t ht ↦ ?_⟩
        simp only [path3Strict_times, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> (simp [n, L]; omega)
      · by_cases ha_aux : a.1 ≤ 2 * n
        · let x := a.1 - n
          have hx1 : 1 ≤ x := by omega
          have hxn : x ≤ n := by omega
          have hs1 := gad_adj_x1 𝒢 (u := a) (v := sec5X1 𝒢) hx1 hxn (Or.inl ⟨by omega, rfl⟩)
          refine ⟨path2Strict (by simp; omega) hs1 hadj_12, fun t ht ↦ ?_⟩
          simp only [path2Strict_times, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;> (simp [n, L]; omega)
        · by_cases ha_x1 : a.1 = 2 * n + 1
          · have ha_eq : a = sec5X1 𝒢 := Subtype.ext ha_x1
            rw [ha_eq]
            refine ⟨DirectedTemporalGraph.TemporalPath.single true _ hadj_12, fun t ht ↦ ?_⟩
            simp only [DirectedTemporalGraph.TemporalPath.single_times, List.mem_singleton] at ht
            subst ht; simp [n, L]; omega
          · have ha_x2 : a.1 = 2 * n + 2 := by
              have hne3 : a.1 ≠ 2 * n + 3 := fun h ↦ ha3 (Subtype.ext h)
              omega
            rw [show a = sec5X2 𝒢 from Subtype.ext ha_x2]
            exact ⟨DirectedTemporalGraph.TemporalPath.refl _ true _, by simp⟩
    have h_from_x2 : ∀ b : {x // x ∈ (dirSelfRedGraph 𝒢).vertices}, b ≠ sec5X1 𝒢 →
        ∃ q : (dirSelfRedGraph 𝒢).toDirTemporalGraph.TemporalPath true (sec5X2 𝒢) b,
          ∀ t ∈ q.times, L + n + 2 ≤ t.1 := by
      intro b hb1
      obtain ⟨hb_lo, hb_hi⟩ := (mem_selfRed_vertices_iff 𝒢 b.1).mp b.2
      by_cases hb_orig : b.1 ≤ n
      · let b' : {x // x ∈ (dirSelfRedGraph 𝒢).vertices} :=
          ⟨n + b.1, (mem_selfRed_vertices_iff 𝒢 _).mpr ⟨by omega, by omega⟩⟩
        have hs1 := gad_adj_x3 𝒢 (u := sec5X3 𝒢) (v := b') hb_lo hb_orig (Or.inr ⟨rfl, rfl⟩)
        have hs2 := gad_adj_match_end 𝒢 (u := b') (v := b) hb_lo hb_orig (Or.inr ⟨rfl, rfl⟩)
        refine ⟨path3Strict (by simp; omega) (by simp; omega) hadj_23 hs1 hs2,
          fun t ht ↦ ?_⟩
        simp only [path3Strict_times, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> (simp [n, L]; omega)
      · by_cases hb_aux : b.1 ≤ 2 * n
        · let y := b.1 - n
          have hy1 : 1 ≤ y := by omega
          have hyn : y ≤ n := by omega
          have hs1 := gad_adj_x3 𝒢 (u := sec5X3 𝒢) (v := b) hy1 hyn (Or.inr ⟨rfl, by omega⟩)
          refine ⟨path2Strict (by simp; omega) hadj_23 hs1, fun t ht ↦ ?_⟩
          simp only [path2Strict_times, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;> (simp [n, L]; omega)
        · by_cases hb_x2 : b.1 = 2 * n + 2
          · rw [show b = sec5X2 𝒢 from Subtype.ext hb_x2]
            exact ⟨DirectedTemporalGraph.TemporalPath.refl _ true _, by simp⟩
          · have hb_x3 : b.1 = 2 * n + 3 := by
              have hne1 : b.1 ≠ 2 * n + 1 := fun h ↦ hb1 (Subtype.ext h)
              omega
            rw [show b = sec5X3 𝒢 from Subtype.ext hb_x3]
            refine ⟨DirectedTemporalGraph.TemporalPath.single true _ hadj_23, fun t ht ↦ ?_⟩
            simp only [DirectedTemporalGraph.TemporalPath.single_times, List.mem_singleton] at ht
            subst ht; simp [n, L]; omega
    by_cases hu3 : u = sec5X3 𝒢
    · subst hu3
      have hv1 : v ≠ sec5X1 𝒢 := fun hv1 ↦ hne_pair (congrArg (Prod.mk (sec5X3 𝒢)) hv1)
      by_cases hv2 : v = sec5X2 𝒢
      · subst hv2
        exact ⟨DirectedTemporalGraph.TemporalPath.single true _ hadj_32⟩
      · obtain ⟨hv_lo, hv_hi⟩ := (mem_selfRed_vertices_iff 𝒢 v.1).mp v.2
        have hv_le_2n : v.1 ≤ 2 * n := by
          have h1 : v.1 ≠ 2 * n + 1 := fun h ↦ hv1 (Subtype.ext h)
          have h2 : v.1 ≠ 2 * n + 2 := fun h ↦ hv2 (Subtype.ext h)
          have h3 : v.1 ≠ 2 * n + 3 := fun h ↦ huv (Subtype.ext h).symm
          omega
        by_cases hv_orig : v.1 ≤ n
        · let v' : {x // x ∈ (dirSelfRedGraph 𝒢).vertices} :=
            ⟨n + v.1, (mem_selfRed_vertices_iff 𝒢 _).mpr ⟨by omega, by omega⟩⟩
          have hs1 := gad_adj_x3 𝒢 (u := sec5X3 𝒢) (v := v') hv_lo hv_orig (Or.inr ⟨rfl, rfl⟩)
          have hs2 := gad_adj_match_end 𝒢 (u := v') (v := v) hv_lo hv_orig (Or.inr ⟨rfl, rfl⟩)
          exact ⟨path2Strict (by simp; omega) hs1 hs2⟩
        · let y := v.1 - n
          have hy1 : 1 ≤ y := by omega
          have hyn : y ≤ n := by omega
          have hs1 := gad_adj_x3 𝒢 (u := sec5X3 𝒢) (v := v) hy1 hyn (Or.inr ⟨rfl, by omega⟩)
          exact ⟨DirectedTemporalGraph.TemporalPath.single true _ hs1⟩
    · by_cases hv1 : v = sec5X1 𝒢
      · subst hv1
        by_cases hu2 : u = sec5X2 𝒢
        · subst hu2
          exact ⟨DirectedTemporalGraph.TemporalPath.single true _ hadj_21⟩
        · obtain ⟨hu_lo, hu_hi⟩ := (mem_selfRed_vertices_iff 𝒢 u.1).mp u.2
          have hu_le_2n : u.1 ≤ 2 * n := by
            have h1 : u.1 ≠ 2 * n + 1 := fun h ↦ huv (Subtype.ext h)
            have h2 : u.1 ≠ 2 * n + 2 := fun h ↦ hu2 (Subtype.ext h)
            have h3 : u.1 ≠ 2 * n + 3 := fun h ↦ hu3 (Subtype.ext h)
            omega
          by_cases hu_orig : u.1 ≤ n
          · let u' : {x // x ∈ (dirSelfRedGraph 𝒢).vertices} :=
              ⟨n + u.1, (mem_selfRed_vertices_iff 𝒢 _).mpr ⟨by omega, by omega⟩⟩
            have hs0 := gad_adj_match0 𝒢 (u := u) (v := u') hu_lo hu_orig (Or.inl ⟨rfl, rfl⟩)
            have hs1 := gad_adj_x1 𝒢 (u := u') (v := sec5X1 𝒢) hu_lo hu_orig (Or.inl ⟨rfl, rfl⟩)
            exact ⟨path2Strict (by simp; omega) hs0 hs1⟩
          · let x := u.1 - n
            have hx1 : 1 ≤ x := by omega
            have hxn : x ≤ n := by omega
            have hs1 := gad_adj_x1 𝒢 (u := u) (v := sec5X1 𝒢) hx1 hxn (Or.inl ⟨by omega, rfl⟩)
            exact ⟨DirectedTemporalGraph.TemporalPath.single true _ hs1⟩
      · obtain ⟨p, hp⟩ := h_to_x2 u hu3
        obtain ⟨q, hq⟩ := h_from_x2 v hv1
        exact ⟨p.append q fun htp htq ↦ by
          simp only [timeRel_true, Fin.lt_def]
          have h1 := hp _ (List.getLast_mem htp)
          have h2 := hq _ (List.head_mem htq)
          omega⟩
  have hall_strict : ∀ u v, u ≠ v → (u, v) ≠ (sec5X3 𝒢, sec5X1 𝒢) →
      ((dirSelfRedGraph 𝒢).toDirTemporalGraph.reachabilityDigraph strict).Adj u v := by
    intro u v huv hne
    rw [DirectedTemporalGraph.reachabilityDigraph_adj]
    exact (hall_other u v huv hne).of_strict strict
  have hx31_ne : sec5X3 𝒢 ≠ sec5X1 𝒢 := fun h ↦ by
    have := congrArg Subtype.val h; dsimp [sec5X3, sec5X1] at this; omega
  refine ⟨by rwa [DirectedTemporalGraph.reachabilityDigraph_adj], hall_strict,
    ⟨(sec5X3 𝒢, sec5X1 𝒢), hx31_ne,
      by rwa [DirectedTemporalGraph.reachabilityDigraph_adj], hall_strict⟩⟩

/-- **Claim (`\label{nearly complete}`, undirected, `Main-Transitivity.tex:1509`)**:
in `undirSelfRedGraph 𝒢`, `(x_3, x_1)` is the unique missing arc of the reachability digraph
`G_R'`. -/
theorem claim_nearly_complete_undir (strict : Bool) (𝒢 : TemporalGraphData) :
    IsMissingSingleArc ((undirSelfRedGraph 𝒢).toTemporalGraph.reachabilityDigraph strict) := by
  change IsMissingSingleArc
    ((undirSelfRedGraph 𝒢).toTemporalGraph.toDirected.reachabilityDigraph strict)
  rw [undirSelfRedGraph_toDirected_eq]
  exact (claim_nearly_complete_dir strict 𝒢.symmetrizeSnapshots).2.2

/-- Every output `dirSelfRedGraph 𝒢` has `δ_vd(D) = 1` and `δ_am(D) = 1`. -/
theorem tvd_tae_eq_one_of_dirSelfRed (strict : Bool) (𝒢 : TemporalGraphData) :
    (dirSelfRedGraph 𝒢).dirTvd strict = 1 ∧ (dirSelfRedGraph 𝒢).dirTae strict = 1 := by
  classical
  set D := (dirSelfRedGraph 𝒢).toDirTemporalGraph.reachabilityDigraph strict
  obtain ⟨hnot31, hall, _⟩ := claim_nearly_complete_dir strict 𝒢
  have h12_ne : sec5X1 𝒢 ≠ sec5X2 𝒢 := fun h ↦ by
    have := congrArg Subtype.val h; dsimp [sec5X1, sec5X2] at this; omega
  have h23_ne : sec5X2 𝒢 ≠ sec5X3 𝒢 := fun h ↦ by
    have := congrArg Subtype.val h; dsimp [sec5X2, sec5X3] at this; omega
  have h31_ne : sec5X3 𝒢 ≠ sec5X1 𝒢 := fun h ↦ by
    have := congrArg Subtype.val h; dsimp [sec5X3, sec5X1] at this; omega
  have hadj32 : D.Adj (sec5X3 𝒢) (sec5X2 𝒢) :=
    hall _ _ h23_ne.symm (fun h ↦ h12_ne (Prod.mk.inj h).2.symm)
  have hadj21 : D.Adj (sec5X2 𝒢) (sec5X1 𝒢) :=
    hall _ _ h12_ne.symm (fun h ↦ h23_ne (Prod.mk.inj h).1)
  have hnot_tr : ¬Digraph.IsTransitive D :=
    fun htr ↦ hnot31 ((Digraph.isTransitive_iff D).mp htr hadj32 hadj21)
  have htvd_pos : 1 ≤ (dirSelfRedGraph 𝒢).dirTvd strict :=
    Nat.pos_of_ne_zero fun h0 ↦
      hnot_tr ((Digraph.transitivityVertexDeletionDist_eq_zero_iff D).mp h0)
  have htae_pos : 1 ≤ (dirSelfRedGraph 𝒢).dirTae strict :=
    Nat.pos_of_ne_zero fun h0 ↦ hnot_tr ((Digraph.transitivityArcModDist_eq_zero_iff D).mp h0)
  have hmod_v : Digraph.IsTransitivityModulator D ({sec5X1 𝒢} : Finset _) := by
    rw [Digraph.isTransitivityModulator_iff]
    intro a b c ha _ hc _ _
    by_cases hac : a = c
    · subst hac
      rw [DirectedTemporalGraph.reachabilityDigraph_adj]
      exact DirectedTemporalGraph.reaches_refl _ strict a
    · refine hall a c hac fun hpair ↦ ?_
      have hc1 : c = sec5X1 𝒢 := (Prod.mk.inj hpair).2
      exact hc (by simp [hc1])
  have htvd_le : (dirSelfRedGraph 𝒢).dirTvd strict ≤ 1 :=
    (Digraph.transitivityVertexDeletionDist_le_card hmod_v).trans (Finset.card_singleton _).le
  have hmod_a : Digraph.IsArcModificationSet D ({(sec5X3 𝒢, sec5X1 𝒢)} : Finset _) := by
    rw [Digraph.isArcModificationSet_iff, Digraph.isTransitive_iff]
    intro a b c _ _
    rw [Digraph.modifyArcs_adj]
    by_cases hac : a = c
    · subst hac
      refine Or.inl ⟨?_, fun h ↦ h31_ne ((Prod.mk.inj (Finset.mem_singleton.mp h)).1.symm.trans
        (Prod.mk.inj (Finset.mem_singleton.mp h)).2)⟩
      rw [DirectedTemporalGraph.reachabilityDigraph_adj]
      exact DirectedTemporalGraph.reaches_refl _ strict a
    · by_cases hp : (a, c) = (sec5X3 𝒢, sec5X1 𝒢)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        exact Or.inr ⟨hnot31, Finset.mem_singleton_self _⟩
      · exact Or.inl ⟨hall a c hac hp, fun hm ↦ hp (Finset.mem_singleton.mp hm)⟩
  have htae_le : (dirSelfRedGraph 𝒢).dirTae strict ≤ 1 :=
    (Digraph.transitivityArcModDist_le_card hmod_a).trans (Finset.card_singleton _).le
  exact ⟨le_antisymm htvd_le htvd_pos, le_antisymm htae_le htae_pos⟩

theorem tvd_tae_eq_one_of_undirSelfRed (strict : Bool) (𝒢 : TemporalGraphData) :
    (undirSelfRedGraph 𝒢).tvd strict = 1 ∧ (undirSelfRedGraph 𝒢).tae strict = 1 := by
  have h := tvd_tae_eq_one_of_dirSelfRed strict 𝒢.symmetrizeSnapshots
  have heq := undirSelfRedGraph_toDirected_eq 𝒢
  refine ⟨?_, ?_⟩
  · rw [TemporalGraphData.tvd_eq, undir_reachabilityDigraph_eq, heq]
    exact h.1
  · rw [TemporalGraphData.tae_eq, undir_reachabilityDigraph_eq, heq]
    exact h.2

end Papers.arxiv_2406_19514
