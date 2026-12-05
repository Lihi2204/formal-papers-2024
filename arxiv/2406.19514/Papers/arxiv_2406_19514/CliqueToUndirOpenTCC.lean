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

public import Papers.arxiv_2406_19514.CliqueToOpenTCC

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Linear-Size Matching-Proper Undirected Back-Reduction `Clique → Open-TCC` (`arXiv:2406.19514`, §4)

Under standard Lean axioms, this module formalizes the `(4m + 1)`-snapshot matching-proper
back-reduction `cliqueToUndirOpenTCC` (`Main-Transitivity.tex:1233–1236, 1288`) from `Clique`
(`n` distinct vertices, `m` undirected edges) to `OpenTCC strict` (simultaneously valid for
`strict = true` and `strict = false`) of total combinatorial size `O(n + m)`.
-/

public section

namespace Papers.arxiv_2406_19514

open PaperLib
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped List

/-- Directed half-edges `[(u, v), (v, u)]` for each `(u, v) ∈ E`. -/
def halfEdges (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E.flatMap fun uv ↦ [(uv.1, uv.2), (uv.2, uv.1)]

@[simp]
theorem length_halfEdges (E : List (ℕ × ℕ)) : (halfEdges E).length = 2 * E.length := by
  induction E with
  | nil => simp [halfEdges]
  | cons _ s ih =>
    simp only [halfEdges, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

theorem mem_halfEdges {E : List (ℕ × ℕ)} {ab : ℕ × ℕ} :
    ab ∈ halfEdges E ↔ ab ∈ E ∨ (ab.2, ab.1) ∈ E := by
  rcases ab with ⟨a, b⟩
  simp only [halfEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u, v⟩, huv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl huv
    · exact Or.inr huv
  · rintro (hab | hba)
    · exact ⟨(a, b), hab, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(b, a), hba, Or.inr ⟨rfl, rfl⟩⟩

@[scoped fun_prop]
theorem computableInPolyTime_halfEdges :
    ComputableInPolyTime halfEdges (encList (encPair encNat encNat))
      (encList (encPair encNat encNat)) := by
  unfold halfEdges
  apply flatMapWithInput id'
  have huv := snd (encList (encPair encNat encNat)) (encPair encNat encNat)
  have hu := (fst encNat encNat).comp huv
  have hv := (snd encNat encNat).comp huv
  exact cons' (hu.prod hv) (cons' (hv.prod hu) (const []))

/-- `(2L + 1)`-snapshot matching-proper undirected temporal graph for half-edge list `H`
(`L = |H|`):
* `0 ≤ j < L`: 1-edge snapshot `[(s_j, n + 2j)]`
* `t = L`: matching `(n + 2j, n + 2j + 1)` for `0 ≤ j < L`
* `0 ≤ j < L`: 1-edge snapshot `[(n + 2j + 1, t_j)]` at `L + 1 + j`. -/
@[expose]
def cliqueToUndirGraph (n : ℕ) (H : List (ℕ × ℕ)) : TemporalGraphData :=
  let L := H.length
  let pre := (rangeBin L).map fun j ↦ [((H.getD j (0, 0)).1, n + 2 * j)]
  let mid := (rangeBin L).map fun j ↦ (n + 2 * j, n + 2 * j + 1)
  let post := (rangeBin L).map fun j ↦ [(n + 2 * j + 1, (H.getD j (0, 0)).2)]
  ⟨rangeBin (n + 2 * L), (pre ++ [mid]) ++ post⟩

theorem computableInPolyTime_cliqueToUndirGraph_snapshots :
    ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) ↦ (cliqueToUndirGraph p.1 p.2).snapshots)
      (encPair encNat (encList (encPair encNat encNat)))
      (encList (encList (encPair encNat encNat))) := by
  unfold cliqueToUndirGraph
  let encH := encList (encPair encNat encNat)
  let encIn := encPair encNat encH
  have hn_bin := fst encNat encH
  have hH := snd encNat encH
  have hL_un := (length_list (encPair encNat encNat)).comp hH
  have hpre : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) ↦
        (rangeBin p.2.length).map fun j ↦ [((p.2.getD j (0, 0)).1, p.1 + 2 * j)])
      encIn (encList encH) := by
    apply mapWithInput (computableInPolyTime_rangeBin.comp hL_un)
    have hp := fst encIn encNat
    have hj := snd encIn encNat
    have hst := listGetD_binary (encA := encPair encNat encNat) (0, 0) (hH.comp hp) hj
    exact cons' (((fst encNat encNat).comp hst).prod
      (binary_add' (hn_bin.comp hp) (binary_mul' (const 2) hj))) (const [])
  have hmid : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) ↦
        (rangeBin p.2.length).map fun j ↦ (p.1 + 2 * j, p.1 + 2 * j + 1))
      encIn encH := by
    apply mapWithInput (computableInPolyTime_rangeBin.comp hL_un)
    have ha := binary_add' (hn_bin.comp (fst encIn encNat))
      (binary_mul' (const 2) (snd encIn encNat))
    exact ha.prod (binary_add' ha (const 1))
  have hpost : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) ↦
        (rangeBin p.2.length).map fun j ↦ [(p.1 + 2 * j + 1, (p.2.getD j (0, 0)).2)])
      encIn (encList encH) := by
    apply mapWithInput (computableInPolyTime_rangeBin.comp hL_un)
    have hp := fst encIn encNat
    have hj := snd encIn encNat
    have hst := listGetD_binary (encA := encPair encNat encNat) (0, 0) (hH.comp hp) hj
    have hb := binary_add' (binary_add' (hn_bin.comp hp) (binary_mul' (const 2) hj)) (const 1)
    exact cons' (hb.prod ((snd encNat encNat).comp hst)) (const [])
  exact listAppend' (listAppend' hpre (cons' hmid (const []))) hpost

/-- Polynomial-time reduction from `Clique` to matching-proper linear-size `OpenTCC strict`. -/
def cliqueToUndirOpenTCC (X : CliqueInstance) : TCCInstance :=
  let n := X.graph.distinctVertices.length
  let E := normEdges X.graph
  if decide (X.m = 0) then trivialYesTCC
  else if decide (X.m = 1) then
    if decide (1 ≤ n) then trivialYesTCC else openNoTCC
  else if decide (X.m = 2) then
    if decide (1 ≤ E.length) then trivialYesTCC else openNoTCC
  else if decide (n < X.m) then openNoTCC
  else ⟨cliqueToUndirGraph n (halfEdges E), X.m⟩

@[scoped fun_prop]
theorem computableInPolyTime_cliqueToUndirOpenTCC :
    ComputableInPolyTime cliqueToUndirOpenTCC encCliqueInstance encTCCInstance := by
  unfold cliqueToUndirOpenTCC
  have hG := encCliqueInstance_graph_polyTime id'
  have hm_k := encCliqueInstance_m_polyTime id'
  have hV := Graph.computableInPolyTime_distinctVertices.comp hG
  have hn_un := (length_list encNat).comp hV
  have hn_bin := unary_to_binary.comp hn_un
  have hE := computableInPolyTime_normEdges.comp hG
  have hmE_un := (length_list (encPair encNat encNat)).comp hE
  have hmE_bin := unary_to_binary.comp hmE_un
  have hH := computableInPolyTime_halfEdges.comp hE
  have hL_un := (length_list (encPair encNat encNat)).comp hH
  have hcore : ComputableInPolyTime
      (fun X : CliqueInstance ↦
        (⟨cliqueToUndirGraph X.graph.distinctVertices.length (halfEdges (normEdges X.graph)),
          X.m⟩ : TCCInstance))
      encCliqueInstance encTCCInstance := by
    have hverts := computableInPolyTime_rangeBin.comp
      (unary_add.comp (hn_un.prod (unary_mul.comp ((const 2).prod hL_un))))
    have hsnaps := computableInPolyTime_cliqueToUndirGraph_snapshots.comp (hn_bin.prod hH)
    exact encTCCInstance_mk_polyTime (encTemporalGraphData_mk_polyTime hverts hsnaps) hm_k
  exact (decide_eq' hm_k (const 0)).ite (const trivialYesTCC)
    ((decide_eq' hm_k (const 1)).ite
      ((binary_le' (const 1) hn_bin).ite (const trivialYesTCC) (const openNoTCC))
      ((decide_eq' hm_k (const 2)).ite
        ((binary_le' (const 1) hmE_bin).ite (const trivialYesTCC) (const openNoTCC))
        ((binary_lt' hn_bin hm_k).ite (const openNoTCC) hcore)))

theorem cliqueToUndirGraph_lifetime (n : ℕ) (H : List (ℕ × ℕ)) :
    (cliqueToUndirGraph n H).snapshots.length = 2 * H.length + 1 := by
  simp only [cliqueToUndirGraph, rangeBin_eq, List.length_append, List.length_map,
    List.length_range, List.length_singleton]
  omega

theorem cliqueToUndirGraph_snap_adj {n : ℕ} {H : List (ℕ × ℕ)}
    (hH : ∀ st ∈ H, st.1 < n ∧ st.2 < n ∧ st.1 ≠ st.2) :
    let 𝒢 := (cliqueToUndirGraph n H).toTemporalGraph
    let L := H.length
    (∀ (t : Fin 𝒢.lifetime) (ht : t.1 < L) u v,
      (𝒢.snapshot t).Adj u v ↔
        (u.1 = H[t.1].1 ∧ v.1 = n + 2 * t.1) ∨ (u.1 = n + 2 * t.1 ∧ v.1 = H[t.1].1)) ∧
    (∀ (t : Fin 𝒢.lifetime), t.1 = L → ∀ u v,
      (𝒢.snapshot t).Adj u v ↔
        ∃ j < L, (u.1 = n + 2 * j ∧ v.1 = n + 2 * j + 1) ∨
          (u.1 = n + 2 * j + 1 ∧ v.1 = n + 2 * j)) ∧
    (∀ (t : Fin 𝒢.lifetime) (ht : L < t.1) u v,
      (𝒢.snapshot t).Adj u v ↔
        let j := t.1 - (L + 1)
        ∃ hj : j < L, (u.1 = n + 2 * j + 1 ∧ v.1 = H[j].2) ∨
          (u.1 = H[j].2 ∧ v.1 = n + 2 * j + 1)) := by
  have hlife := cliqueToUndirGraph_lifetime n H
  have hsnaps : (cliqueToUndirGraph n H).snapshots =
      ((List.range H.length).map fun j ↦ [((H.getD j (0, 0)).1, n + 2 * j)]) ++
        [(List.range H.length).map fun j ↦ (n + 2 * j, n + 2 * j + 1)] ++
        (List.range H.length).map fun j ↦ [(n + 2 * j + 1, (H.getD j (0, 0)).2)] := by
    unfold cliqueToUndirGraph
    simp only [rangeBin_eq]
  refine ⟨fun t ht u v ↦ ?_, fun t ht u v ↦ ?_, fun t ht u v ↦ ?_⟩
  · set i := t.1 with hi_def
    have hi_lt : i < (cliqueToUndirGraph n H).snapshots.length := t.2
    change (u.1 ≠ v.1 ∧
      ((u.1, v.1) ∈ (cliqueToUndirGraph n H).snapshots[i]'hi_lt ∨
        (v.1, u.1) ∈ (cliqueToUndirGraph n H).snapshots[i]'hi_lt)) ↔ _
    have hget : (cliqueToUndirGraph n H).snapshots[i]'hi_lt =
        [((H[i]'ht).1, n + 2 * i)] := by
      simp only [hsnaps] at hi_lt ⊢
      rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ ht]
    rw [hget]
    simp only [← hi_def, List.mem_singleton, Prod.mk.injEq]
    have hs_lt := (hH H[i] (List.getElem_mem ht)).1
    exact ⟨fun ⟨_, h⟩ ↦ h.elim Or.inl fun h2 ↦ Or.inr ⟨h2.2, h2.1⟩,
      fun h ↦ ⟨by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega,
        h.elim Or.inl fun h2 ↦ Or.inr ⟨h2.2, h2.1⟩⟩⟩
  · set i := t.1
    have hi_lt : i < (cliqueToUndirGraph n H).snapshots.length := t.2
    change (u.1 ≠ v.1 ∧
      ((u.1, v.1) ∈ (cliqueToUndirGraph n H).snapshots[i]'hi_lt ∨
        (v.1, u.1) ∈ (cliqueToUndirGraph n H).snapshots[i]'hi_lt)) ↔ _
    have hget : (cliqueToUndirGraph n H).snapshots[i]'hi_lt =
        (List.range H.length).map fun j ↦ (n + 2 * j, n + 2 * j + 1) := by
      simp only [hsnaps] at hi_lt ⊢
      rw [List.getElem_append_left (by simp [ht]),
        List.getElem_append_right (by simp [ht])]
      simp [ht]
    rw [hget]
    simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨_, ⟨j, hj, h1, h2⟩ | ⟨j, hj, h1, h2⟩⟩
      · exact ⟨j, hj, Or.inl ⟨h1.symm, h2.symm⟩⟩
      · exact ⟨j, hj, Or.inr ⟨h2.symm, h1.symm⟩⟩
    · rintro ⟨j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨by omega, Or.inl ⟨j, hj, h1.symm, h2.symm⟩⟩
      · exact ⟨by omega, Or.inr ⟨j, hj, h2.symm, h1.symm⟩⟩
  · set i := t.1
    have hi_lt : i < (cliqueToUndirGraph n H).snapshots.length := t.2
    change (u.1 ≠ v.1 ∧
      ((u.1, v.1) ∈ (cliqueToUndirGraph n H).snapshots[i]'hi_lt ∨
        (v.1, u.1) ∈ (cliqueToUndirGraph n H).snapshots[i]'hi_lt)) ↔ _
    have ht_lt : i < 2 * H.length + 1 := hlife ▸ hi_lt
    have hj_lt : i - (H.length + 1) < H.length := by omega
    have hget : (cliqueToUndirGraph n H).snapshots[i]'hi_lt =
        [(n + 2 * (i - (H.length + 1)) + 1, (H[i - (H.length + 1)]'hj_lt).2)] := by
      simp only [hsnaps] at hi_lt ⊢
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_map, List.length_range,
        List.length_singleton, List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ hj_lt]
    rw [hget]
    simp only [List.mem_singleton, Prod.mk.injEq]
    have hd_lt := (hH H[i - (H.length + 1)] (List.getElem_mem hj_lt)).2.1
    constructor
    · rintro ⟨_, h1 | h2⟩
      · exact ⟨hj_lt, Or.inl h1⟩
      · exact ⟨hj_lt, Or.inr ⟨h2.2, h2.1⟩⟩
    · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨by omega, Or.inl ⟨h1, h2⟩⟩
      · exact ⟨by omega, Or.inr ⟨h2, h1⟩⟩

theorem cliqueToUndirGraph_isProper {n : ℕ} {H : List (ℕ × ℕ)}
    (hH : ∀ st ∈ H, st.1 < n ∧ st.2 < n ∧ st.1 ≠ st.2) :
    (cliqueToUndirGraph n H).toTemporalGraph.IsProper := by
  rw [TemporalGraph.isProper_iff]
  obtain ⟨hpre, hmid, hpost⟩ := cliqueToUndirGraph_snap_adj hH
  intro t u v w huv huw
  rcases lt_trichotomy t.1 H.length with hlt | heq | hgt
  · have h1 := (hpre t hlt u v).mp huv
    have h2 := (hpre t hlt u w).mp huw
    have hs_lt := (hH H[t.1] (List.getElem_mem hlt)).1
    apply Subtype.ext
    rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · obtain ⟨j₁, _, h1⟩ := (hmid t heq u v).mp huv
    obtain ⟨j₂, _, h2⟩ := (hmid t heq u w).mp huw
    apply Subtype.ext
    rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · obtain ⟨hj, h1⟩ := (hpost t hgt u v).mp huv
    obtain ⟨_, h2⟩ := (hpost t hgt u w).mp huw
    have hd_lt := (hH H[t.1 - (H.length + 1)] (List.getElem_mem hj)).2.1
    apply Subtype.ext
    rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private theorem undirGadget_aux_even_only_times {n : ℕ} {H : List (ℕ × ℕ)}
    (hH : ∀ st ∈ H, st.1 < n ∧ st.2 < n ∧ st.1 ≠ st.2) {j : ℕ} (hj : j < H.length)
    {u v : {v // v ∈ (cliqueToUndirGraph n H).vertices}} (hu : u.1 = n + 2 * j)
    {t : Fin (cliqueToUndirGraph n H).toTemporalGraph.lifetime}
    (hadj : ((cliqueToUndirGraph n H).toTemporalGraph.snapshot t).Adj u v) :
    (t.1 = j ∧ v.1 = H[j].1) ∨ (t.1 = H.length ∧ v.1 = n + 2 * j + 1) := by
  obtain ⟨hpre, hmid, hpost⟩ := cliqueToUndirGraph_snap_adj hH
  rcases lt_trichotomy t.1 H.length with hlt | heq | hgt
  · have hs_lt := (hH H[t.1] (List.getElem_mem hlt)).1
    rcases (hpre t hlt u v).mp hadj with ⟨h1, _⟩ | ⟨h1, h2⟩
    · omega
    · have ht_j : t.1 = j := by omega
      subst ht_j; exact Or.inl ⟨rfl, h2⟩
  · obtain ⟨j', _, ⟨h1, h2⟩ | ⟨h1, _⟩⟩ := (hmid t heq u v).mp hadj
    · have : j' = j := by omega
      subst this; exact Or.inr ⟨heq, h2⟩
    · omega
  · obtain ⟨hj', ⟨h1, _⟩ | ⟨h1, _⟩⟩ := (hpost t hgt u v).mp hadj
    · omega
    · have hd_lt := (hH _ (List.getElem_mem hj')).2.1; omega

private theorem undirGadget_aux_odd_only_times {n : ℕ} {H : List (ℕ × ℕ)}
    (hH : ∀ st ∈ H, st.1 < n ∧ st.2 < n ∧ st.1 ≠ st.2) {j : ℕ} (hj : j < H.length)
    {u v : {v // v ∈ (cliqueToUndirGraph n H).vertices}} (hu : u.1 = n + 2 * j + 1)
    {t : Fin (cliqueToUndirGraph n H).toTemporalGraph.lifetime}
    (hadj : ((cliqueToUndirGraph n H).toTemporalGraph.snapshot t).Adj u v) :
    (t.1 = H.length ∧ v.1 = n + 2 * j) ∨ (t.1 = H.length + 1 + j ∧ v.1 = H[j].2) := by
  obtain ⟨hpre, hmid, hpost⟩ := cliqueToUndirGraph_snap_adj hH
  rcases lt_trichotomy t.1 H.length with hlt | heq | hgt
  · have hs_lt := (hH H[t.1] (List.getElem_mem hlt)).1
    rcases (hpre t hlt u v).mp hadj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  · obtain ⟨j', _, ⟨h1, _⟩ | ⟨h1, h2⟩⟩ := (hmid t heq u v).mp hadj
    · omega
    · have : j' = j := by omega
      subst this; exact Or.inl ⟨heq, h2⟩
  · obtain ⟨hj', ⟨h1, h2⟩ | ⟨h1, _⟩⟩ := (hpost t hgt u v).mp hadj
    · have hsub : t.1 - (H.length + 1) = j := by omega
      have ht_eq : t.1 = H.length + 1 + j := by omega
      exact Or.inr ⟨ht_eq, by simpa [hsub] using h2⟩
    · have hd_lt := (hH _ (List.getElem_mem hj')).2.1; omega

private theorem undirGadget_odd_reaches_targets {n : ℕ} {H : List (ℕ × ℕ)}
    (hH : ∀ st ∈ H, st.1 < n ∧ st.2 < n ∧ st.1 ≠ st.2) {j : ℕ} (hj : j < H.length)
    {b y : {v // v ∈ (cliqueToUndirGraph n H).vertices}} (hb : b.1 = n + 2 * j + 1) (hby : b ≠ y)
    (hr : (cliqueToUndirGraph n H).toTemporalGraph.Reaches true b y) :
    y.1 = n + 2 * j ∨ y.1 = H[j].2 ∨
      ∃ j' < H.length, j < j' ∧ y.1 = n + 2 * j' + 1 := by
  obtain ⟨_, _, hpost⟩ := cliqueToUndirGraph_snap_adj hH
  obtain ⟨p⟩ := (DirectedTemporalGraph.reaches_iff _ _ _ _).mp hr
  obtain ⟨hpos, hv0, hvr⟩ := path_pos_and_endpoints hby p
  have hpv := p.length_verts
  have hadj0 := p.adj_step 0 hpos
  rw [hv0] at hadj0
  rcases undirGadget_aux_odd_only_times hH hj hb hadj0 with ⟨ht0, hz⟩ | ⟨ht0, hz⟩
  · by_cases hlen1 : p.times.length = 1
    · left; have : p.verts[1]'(by omega) = y := by simpa [hlen1] using hvr
      rw [← this]; exact hz
    · exfalso
      have hgt1 : 1 < p.times.length := by omega
      have hlt := p.timeRel_of_lt (i := 0) (j := 1) (by omega) hgt1
      simp only [timeRel_true, Fin.lt_def, ht0] at hlt
      have hadj1 := p.adj_step 1 hgt1
      rcases undirGadget_aux_even_only_times hH hj hz hadj1 with ⟨ht1, _⟩ | ⟨ht1, _⟩ <;> omega
  · by_cases hlen1 : p.times.length = 1
    · right; left; have : p.verts[1]'(by omega) = y := by simpa [hlen1] using hvr
      rw [← this]; exact hz
    · right; right
      have hgt1 : 1 < p.times.length := by omega
      have hlt01 := p.timeRel_of_lt (i := 0) (j := 1) (by omega) hgt1
      simp only [timeRel_true, Fin.lt_def, ht0] at hlt01
      have hadj1 := p.adj_step 1 hgt1
      have ht1_gt : H.length < (p.times[1]'hgt1).1 := by omega
      obtain ⟨hj', ⟨hz1, _⟩ | ⟨_, hz2⟩⟩ := (hpost (p.times[1]'hgt1) ht1_gt _ _).mp hadj1
      · have hd_lt := (hH H[j] (List.getElem_mem hj)).2.1
        rw [hz] at hz1; omega
      · set j' := (p.times[1]'hgt1).1 - (H.length + 1) with hj'_def
        have hj'_gt : j < j' := by omega
        have hlen2 : p.times.length = 2 := by
          by_contra hgt2
          have hlt12 := p.timeRel_of_lt (i := 1) (j := 2) (by omega) (by omega)
          simp only [timeRel_true, Fin.lt_def] at hlt12
          have hadj2 := p.adj_step 2 (by omega)
          rcases undirGadget_aux_odd_only_times hH hj' hz2 hadj2 with ⟨ht2, _⟩ | ⟨ht2, _⟩ <;> omega
        have hv2 : p.verts[2]'(by omega) = y := by simpa [hlen2] using hvr
        exact ⟨j', hj', hj'_gt, hv2 ▸ hz2⟩

private theorem undirGadget_even_reached_sources {n : ℕ} {H : List (ℕ × ℕ)}
    (hH : ∀ st ∈ H, st.1 < n ∧ st.2 < n ∧ st.1 ≠ st.2) {j : ℕ} (hj : j < H.length)
    {x a : {v // v ∈ (cliqueToUndirGraph n H).vertices}} (ha : a.1 = n + 2 * j) (hxa : x ≠ a)
    (hr : (cliqueToUndirGraph n H).toTemporalGraph.Reaches true x a) :
    x.1 = H[j].1 ∨ x.1 = n + 2 * j + 1 ∨
      ∃ j' < j, x.1 = n + 2 * j' := by
  obtain ⟨hpre, _, _⟩ := cliqueToUndirGraph_snap_adj hH
  obtain ⟨p⟩ := (DirectedTemporalGraph.reaches_iff _ _ _ _).mp hr
  obtain ⟨hpos, hv0, hvr⟩ := path_pos_and_endpoints hxa p
  have hpv := p.length_verts
  let r := p.times.length - 1
  have hadjr := p.adj_step r (by omega)
  have hvr' : p.verts[r + 1]'(by omega) = a := by simpa [r, Nat.sub_add_cancel hpos] using hvr
  rw [hvr'] at hadjr
  rcases undirGadget_aux_even_only_times hH hj ha hadjr.symm with ⟨htr, hprev⟩ | ⟨htr, hprev⟩
  · by_cases hlen1 : p.times.length = 1
    · left; have hr0 : r = 0 := by omega
      rw [← hv0]; simpa [hr0] using hprev
    · right; right
      have hr_pos : 0 < r := by omega
      have hlt_prev := p.timeRel_of_lt (i := r - 1) (j := r) (by omega) (by omega)
      simp only [timeRel_true, Fin.lt_def, htr] at hlt_prev
      have hadj_prev := p.adj_step (r - 1) (by omega)
      have hv_r_eq : p.verts[(r - 1) + 1]'(by omega) = p.verts[r]'(by omega) := by
        congr 1; omega
      rw [hv_r_eq] at hadj_prev
      have ht_prev_lt : (p.times[r - 1]'(by omega)).1 < H.length := by omega
      set j' := (p.times[r - 1]'(by omega)).1
      rcases (hpre (p.times[r - 1]'(by omega)) ht_prev_lt _ _).mp hadj_prev with
        ⟨_, hprev2⟩ | ⟨hu_prev, _⟩
      · have hs_lt := (hH H[j] (List.getElem_mem hj)).1; omega
      · have hr1_zero : r - 1 = 0 := by
          by_contra hnz
          have hlt0 := p.timeRel_of_lt (i := 0) (j := r - 1) (by omega) (by omega)
          simp only [timeRel_true, Fin.lt_def] at hlt0
          have hadj_pre2 := p.adj_step (r - 2) (by omega)
          have hlt_r2 := p.timeRel_of_lt (i := r - 2) (j := r - 1) (by omega) (by omega)
          simp only [timeRel_true, Fin.lt_def] at hlt_r2
          have hv_eq2 : p.verts[(r - 2) + 1]'(by omega) = p.verts[r - 1]'(by omega) := by
            congr 1; omega
          rw [hv_eq2] at hadj_pre2
          rcases undirGadget_aux_even_only_times hH ht_prev_lt hu_prev hadj_pre2.symm with
            ⟨ht2, _⟩ | ⟨ht2, _⟩ <;> omega
        exact ⟨j', hlt_prev, by
          have hv_idx : p.verts[0]'(by omega) = p.verts[r - 1]'(by omega) := by congr 1; omega
          rw [← hv0, hv_idx]; exact hu_prev⟩
  · right; left
    have hr0 : r = 0 := by
      by_contra hnz
      have hlt_prev := p.timeRel_of_lt (i := r - 1) (j := r) (by omega) (by omega)
      simp only [timeRel_true, Fin.lt_def, htr] at hlt_prev
      have hadj_prev := p.adj_step (r - 1) (by omega)
      have hv_r_eq : p.verts[(r - 1) + 1]'(by omega) = p.verts[r]'(by omega) := by congr 1; omega
      rw [hv_r_eq] at hadj_prev
      rcases undirGadget_aux_odd_only_times hH hj hprev hadj_prev.symm with
        ⟨ht2, _⟩ | ⟨ht2, _⟩ <;> omega
    rw [← hv0]; simpa [hr0] using hprev

private theorem undirGadget_no_aux_in_3clique {n : ℕ} {H : List (ℕ × ℕ)}
    (hH : ∀ st ∈ H, st.1 < n ∧ st.2 < n ∧ st.1 ≠ st.2)
    {K : Finset {v // v ∈ (cliqueToUndirGraph n H).vertices}} (hk3 : 3 ≤ K.card)
    (hopen : ∀ u ∈ K, ∀ v ∈ K, u ≠ v →
      (cliqueToUndirGraph n H).toTemporalGraph.Reaches true u v ∧
        (cliqueToUndirGraph n H).toTemporalGraph.Reaches true v u)
    {z : {v // v ∈ (cliqueToUndirGraph n H).vertices}} (hzK : z ∈ K) (hz_ge : n ≤ z.1) :
    False := by
  have hz_lt : z.1 < n + 2 * H.length := by
    have hm := z.2
    simp only [cliqueToUndirGraph, rangeBin_eq, List.mem_range] at hm
    exact hm
  set j := (z.1 - n) / 2 with hj_def
  have hj : j < H.length := by omega
  obtain ⟨hs_lt, hd_lt, hsd_ne⟩ := hH H[j] (List.getElem_mem hj)
  by_cases hpar : (z.1 - n) % 2 = 0
  · have hz_eq : z.1 = n + 2 * j := by omega
    have hmem_s : H[j].1 ∈ (cliqueToUndirGraph n H).vertices := by
      simp only [cliqueToUndirGraph, rangeBin_eq, List.mem_range]; omega
    have hmem_b : n + 2 * j + 1 ∈ (cliqueToUndirGraph n H).vertices := by
      simp only [cliqueToUndirGraph, rangeBin_eq, List.mem_range]; omega
    let vs : {v // v ∈ (cliqueToUndirGraph n H).vertices} := ⟨H[j].1, hmem_s⟩
    let vb : {v // v ∈ (cliqueToUndirGraph n H).vertices} := ⟨n + 2 * j + 1, hmem_b⟩
    have hsub : K ⊆ {z, vs, vb} := by
      intro x hxK
      by_cases hxz : x = z
      · simp [hxz]
      · have hbi := hopen x hxK z hzK hxz
        rcases undirGadget_even_reached_sources hH hj hz_eq hxz hbi.1 with
          hxs | hxb | ⟨j', hj'_lt, hxj'⟩
        · simp [show x = vs from Subtype.ext hxs]
        · simp [show x = vb from Subtype.ext hxb]
        · exfalso
          rcases undirGadget_even_reached_sources hH (hj'_lt.trans hj) hxj' (Ne.symm hxz) hbi.2 with
            hzs | hzb | ⟨j'', _, hzj''⟩
          · have := (hH H[j'] (List.getElem_mem (hj'_lt.trans hj))).1; omega
          · omega
          · omega
    have hcard3 : ({z, vs, vb} : Finset _).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])) 1)
    have hK_eq : K = {z, vs, vb} :=
      Finset.eq_of_subset_of_card_le hsub (hcard3.trans hk3)
    have hvsK : vs ∈ K := by rw [hK_eq]; simp
    have hvbK : vb ∈ K := by rw [hK_eq]; simp
    have hbs_ne : vb ≠ vs := fun h ↦ by
      have := congrArg Subtype.val h; dsimp [vb, vs] at this; omega
    have hr_bs := (hopen vb hvbK vs hvsK hbs_ne).1
    rcases undirGadget_odd_reaches_targets hH hj (rfl : vb.1 = n + 2 * j + 1) hbs_ne hr_bs with
      h1 | h2 | ⟨_, _, _, h3⟩
    · dsimp [vs] at h1; omega
    · dsimp [vs] at h2; exact hsd_ne h2
    · dsimp [vs] at h3; omega
  · have hz_eq : z.1 = n + 2 * j + 1 := by omega
    have hmem_a : n + 2 * j ∈ (cliqueToUndirGraph n H).vertices := by
      simp only [cliqueToUndirGraph, rangeBin_eq, List.mem_range]; omega
    have hmem_d : H[j].2 ∈ (cliqueToUndirGraph n H).vertices := by
      simp only [cliqueToUndirGraph, rangeBin_eq, List.mem_range]; omega
    let va : {v // v ∈ (cliqueToUndirGraph n H).vertices} := ⟨n + 2 * j, hmem_a⟩
    let vd : {v // v ∈ (cliqueToUndirGraph n H).vertices} := ⟨H[j].2, hmem_d⟩
    have hsub : K ⊆ {z, va, vd} := by
      intro y hyK
      by_cases hzy : z = y
      · simp [hzy.symm]
      · have hbi := hopen z hzK y hyK hzy
        rcases undirGadget_odd_reaches_targets hH hj hz_eq hzy hbi.1 with
          hya | hyd | ⟨j', hj', hj_lt, hyj'⟩
        · simp [show y = va from Subtype.ext hya]
        · simp [show y = vd from Subtype.ext hyd]
        · exfalso
          rcases undirGadget_odd_reaches_targets hH hj' hyj' (Ne.symm hzy) hbi.2 with
            hza | hzd | ⟨j'', _, _, hzj''⟩
          · omega
          · have := (hH H[j'] (List.getElem_mem hj')).2.1; omega
          · omega
    have hcard3 : ({z, va, vd} : Finset _).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])) 1)
    have hK_eq : K = {z, va, vd} :=
      Finset.eq_of_subset_of_card_le hsub (hcard3.trans hk3)
    have hvaK : va ∈ K := by rw [hK_eq]; simp
    have hvdK : vd ∈ K := by rw [hK_eq]; simp
    have hda_ne : vd ≠ va := fun h ↦ by
      have := congrArg Subtype.val h; dsimp [vd, va] at this; omega
    have hr_da := (hopen vd hvdK va hvaK hda_ne).1
    rcases undirGadget_even_reached_sources hH hj (rfl : va.1 = n + 2 * j) hda_ne hr_da with
      h1 | h2 | ⟨_, _, h3⟩
    · dsimp [vd] at h1; exact hsd_ne h1.symm
    · dsimp [vd] at h2; omega
    · dsimp [vd] at h3; omega

theorem undirGadget_orig_reaches_iff {n : ℕ} {H : List (ℕ × ℕ)}
    (hH : ∀ st ∈ H, st.1 < n ∧ st.2 < n ∧ st.1 ≠ st.2)
    {x y : {v // v ∈ (cliqueToUndirGraph n H).vertices}}
    (hx : x.1 < n) (hy : y.1 < n) (hxy : x ≠ y) :
    (cliqueToUndirGraph n H).toTemporalGraph.Reaches true x y ↔ (x.1, y.1) ∈ H := by
  have hlife := cliqueToUndirGraph_lifetime n H
  obtain ⟨hpre, hmid, hpost⟩ := cliqueToUndirGraph_snap_adj hH
  rw [undir_reaches_iff, DirectedTemporalGraph.reaches_iff]
  constructor
  · rintro ⟨p⟩
    obtain ⟨hpos, hv0, hvr⟩ := path_pos_and_endpoints hxy p
    have hpv := p.length_verts
    have hadj0 := p.adj_step 0 hpos
    rw [hv0] at hadj0
    set t0 := p.times[0]'hpos
    have ht0_lt : t0.1 < H.length := by
      rcases lt_trichotomy t0.1 H.length with hlt | heq | hgt
      · exact hlt
      · obtain ⟨j, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ := (hmid t0 heq _ _).mp hadj0 <;> omega
      · exfalso
        obtain ⟨hj', ⟨h1, _⟩ | ⟨hx_eq, hz_odd⟩⟩ := (hpost t0 hgt _ _).mp hadj0
        · omega
        · by_cases hlen1 : p.times.length = 1
          · have : p.verts[1]'(by omega) = y := by simpa [hlen1] using hvr
            rw [this] at hz_odd; omega
          · have hgt1 : 1 < p.times.length := by omega
            have hlt01 := p.timeRel_of_lt (i := 0) (j := 1) (by omega) hgt1
            simp only [timeRel_true, Fin.lt_def] at hlt01
            have hadj1 := p.adj_step 1 hgt1
            rcases undirGadget_aux_odd_only_times hH hj' hz_odd hadj1 with
              ⟨ht1, _⟩ | ⟨ht1, _⟩ <;> omega
    set j := t0.1
    have hz1_even : (p.verts[1]'(by omega)).1 = n + 2 * j ∧ x.1 = H[j].1 := by
      rcases (hpre t0 ht0_lt _ _).mp hadj0 with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact ⟨h2, h1⟩
      · omega
    have hgt1 : 1 < p.times.length := by
      by_contra hle1
      have hlen1 : p.times.length = 1 := by omega
      have : p.verts[1]'(by omega) = y := by simpa [hlen1] using hvr
      rw [this] at hz1_even; omega
    have hlt01 := p.timeRel_of_lt (i := 0) (j := 1) (by omega) hgt1
    simp only [timeRel_true, Fin.lt_def] at hlt01
    have hadj1 := p.adj_step 1 hgt1
    have hz2_odd : (p.times[1]'hgt1).1 = H.length ∧ (p.verts[2]'(by omega)).1 = n + 2 * j + 1 := by
      rcases undirGadget_aux_even_only_times hH ht0_lt hz1_even.1 hadj1 with ⟨ht1, _⟩ | h2
      · omega
      · exact h2
    have hgt2 : 2 < p.times.length := by
      by_contra hle2
      have hlen2 : p.times.length = 2 := by omega
      have : p.verts[2]'(by omega) = y := by simpa [hlen2] using hvr
      rw [this] at hz2_odd; omega
    have hlt12 := p.timeRel_of_lt (i := 1) (j := 2) (by omega) hgt2
    simp only [timeRel_true, Fin.lt_def, hz2_odd.1] at hlt12
    have hadj2 := p.adj_step 2 hgt2
    have hz3_dst : (p.times[2]'hgt2).1 = H.length + 1 + j ∧ (p.verts[3]'(by omega)).1 = H[j].2 := by
      rcases undirGadget_aux_odd_only_times hH ht0_lt hz2_odd.2 hadj2 with ⟨ht2, _⟩ | h2
      · omega
      · exact h2
    have hlen3 : p.times.length = 3 := by
      by_contra hne3
      have hgt3 : 3 < p.times.length := by omega
      have hlt23 := p.timeRel_of_lt (i := 2) (j := 3) (by omega) hgt3
      simp only [timeRel_true, Fin.lt_def, hz3_dst.1] at hlt23
      have hadj3 := p.adj_step 3 hgt3
      have ht3_gt : H.length < (p.times[3]'hgt3).1 := by omega
      obtain ⟨hj3, ⟨h1, _⟩ | ⟨_, hz4⟩⟩ := (hpost (p.times[3]'hgt3) ht3_gt _ _).mp hadj3
      · have hd_lt := (hH H[j] (List.getElem_mem ht0_lt)).2.1; omega
      · by_cases hlen4 : p.times.length = 4
        · have : p.verts[4]'(by omega) = y := by simpa [hlen4] using hvr
          rw [this] at hz4; omega
        · have hgt4 : 4 < p.times.length := by omega
          have hlt34 := p.timeRel_of_lt (i := 3) (j := 4) (by omega) hgt4
          simp only [timeRel_true, Fin.lt_def] at hlt34
          have hadj4 := p.adj_step 4 hgt4
          rcases undirGadget_aux_odd_only_times hH hj3 hz4 hadj4 with ⟨ht4, _⟩ | ⟨ht4, _⟩ <;> omega
    have hv3 : p.verts[3]'(by omega) = y := by simpa [hlen3] using hvr
    rw [hv3] at hz3_dst
    rw [hz1_even.2, hz3_dst.2]
    simpa only [Prod.mk.eta] using List.getElem_mem ht0_lt
  · intro hmem
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
    have ha_mem : n + 2 * j ∈ (cliqueToUndirGraph n H).vertices := by
      simp only [cliqueToUndirGraph, rangeBin_eq, List.mem_range]; omega
    have hb_mem : n + 2 * j + 1 ∈ (cliqueToUndirGraph n H).vertices := by
      simp only [cliqueToUndirGraph, rangeBin_eq, List.mem_range]; omega
    let va : {v // v ∈ (cliqueToUndirGraph n H).vertices} := ⟨n + 2 * j, ha_mem⟩
    let vb : {v // v ∈ (cliqueToUndirGraph n H).vertices} := ⟨n + 2 * j + 1, hb_mem⟩
    let t0 : Fin (cliqueToUndirGraph n H).toTemporalGraph.toDirected.lifetime :=
      ⟨j, by change j < (cliqueToUndirGraph n H).snapshots.length; rw [hlife]; omega⟩
    let t1 : Fin (cliqueToUndirGraph n H).toTemporalGraph.toDirected.lifetime :=
      ⟨H.length, by change H.length < (cliqueToUndirGraph n H).snapshots.length; rw [hlife]; omega⟩
    let t2 : Fin (cliqueToUndirGraph n H).toTemporalGraph.toDirected.lifetime :=
      ⟨H.length + 1 + j,
        by change H.length + 1 + j < (cliqueToUndirGraph n H).snapshots.length; rw [hlife]; omega⟩
    have hs0 : ((cliqueToUndirGraph n H).toTemporalGraph.snapshot t0).Adj x va :=
      (hpre t0 hj x va).mpr (Or.inl ⟨by dsimp [t0]; rw [heq], rfl⟩)
    have hs1 : ((cliqueToUndirGraph n H).toTemporalGraph.snapshot t1).Adj va vb :=
      (hmid t1 rfl va vb).mpr ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩
    have hs2 : ((cliqueToUndirGraph n H).toTemporalGraph.snapshot t2).Adj vb y :=
      (hpost t2 (by dsimp [t2]; omega) vb y).mpr
        ⟨by dsimp [t2]; omega, Or.inl ⟨by dsimp [vb, t2]; omega, by
          have hsub : H.length + 1 + j - (H.length + 1) = j := by omega
          dsimp [t2]; simp only [hsub, heq]⟩⟩
    exact ⟨{
      verts := [x, va, vb, y]
      verts_ne_nil := List.cons_ne_nil _ _
      head_eq := rfl
      getLast_eq := rfl
      times := [t0, t1, t2]
      length_verts := rfl
      adj_step i hi := by
        rcases (by simp at hi; omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · exact hs0
        · exact hs1
        · exact hs2
      time_chain := by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, timeRel_true,
          Fin.lt_def, t0, t1, t2]
        omega
    }⟩

/-- Full specification of `cliqueToUndirOpenTCC`: preserves membership for both `strict = true` and
`strict = false`, outputs a matching-proper undirected temporal graph, and has `O(n + m)` vertices
and edges (with `k ≤ n + 2`). -/
theorem cliqueToUndirOpenTCC_spec (strict : Bool) (X : CliqueInstance) :
    (cliqueToUndirOpenTCC X ∈ OpenTCC strict ↔ X ∈ Clique) ∧
      (cliqueToUndirOpenTCC X).tgraph.toTemporalGraph.IsProper ∧
      totalGraphSize (cliqueToUndirOpenTCC X).tgraph ≤
        X.graph.distinctVertices.length + 10 * (normEdges X.graph).length + 1 ∧
      (cliqueToUndirOpenTCC X).k ≤ X.graph.distinctVertices.length + 2 ∧
      (∀ v ∈ (cliqueToUndirOpenTCC X).tgraph.vertices,
        v < X.graph.distinctVertices.length + 4 * (normEdges X.graph).length + 1) ∧
      (cliqueToUndirOpenTCC X).tgraph.snapshots.length ≤
        4 * (normEdges X.graph).length + 1 := by
  classical
  set n := X.graph.distinctVertices.length
  set E := normEdges X.graph
  set H := halfEdges E
  have hH_valid : ∀ st ∈ H, st.1 < n ∧ st.2 < n ∧ st.1 ≠ st.2 := by
    intro st hst
    rcases mem_halfEdges.mp hst with h1 | h2
    · obtain ⟨hlt, hv, _⟩ := mem_normEdges.mp h1
      exact ⟨hlt.trans hv, hv, ne_of_lt hlt⟩
    · obtain ⟨hlt, hv, _⟩ := mem_normEdges.mp h2
      exact ⟨hv, hlt.trans hv, (ne_of_lt hlt).symm⟩
  have hIf_eq : cliqueToUndirOpenTCC X =
      if decide (X.m = 0) then trivialYesTCC
      else if decide (X.m = 1) then
        if decide (1 ≤ n) then trivialYesTCC else openNoTCC
      else if decide (X.m = 2) then
        if decide (1 ≤ E.length) then trivialYesTCC else openNoTCC
      else if decide (n < X.m) then openNoTCC
      else ⟨cliqueToUndirGraph n H, X.m⟩ := rfl
  rw [hIf_eq]
  by_cases hm0 : X.m = 0
  · rw [ite_eq_left (by simp [hm0])]
    have hXm : X ∈ Clique := by
      rcases X with ⟨G, m⟩; dsimp at hm0; subst hm0; exact mem_Clique_zero G
    refine ⟨iff_of_true (trivialYesTCC_mem_OpenTCC strict) hXm,
      trivialYesTCC_isProper_undir, by simp, by simp, by simp, by simp⟩
  · rw [ite_eq_right (by simp [hm0])]
    by_cases hm1 : X.m = 1
    · rw [ite_eq_left (by simp [hm1])]
      have hXm : X ∈ Clique ↔ 1 ≤ n := by
        rcases X with ⟨G, m⟩; dsimp [n] at hm1 ⊢; subst hm1; exact mem_Clique_one_iff G
      by_cases hn1 : 1 ≤ n
      · rw [ite_eq_left (by simp [hn1])]
        refine ⟨iff_of_true (trivialYesTCC_mem_OpenTCC strict) (hXm.mpr hn1),
          trivialYesTCC_isProper_undir, by simp, by simp, by simp, by simp⟩
      · rw [ite_eq_right (by simp [hn1])]
        refine ⟨iff_of_false (openNoTCC_notMem_OpenTCC strict) (fun h ↦ hn1 (hXm.mp h)),
          openNoTCC_isProper_undir, by simp, by simp, by simp, by simp⟩
    · rw [ite_eq_right (by simp [hm1])]
      by_cases hm2 : X.m = 2
      · rw [ite_eq_left (by simp [hm2])]
        have hXm : X ∈ Clique ↔ 1 ≤ E.length := by
          rcases X with ⟨G, m⟩; dsimp [E] at hm2 ⊢; subst hm2; exact mem_Clique_two_iff G
        by_cases he1 : 1 ≤ E.length
        · rw [ite_eq_left (by simp [he1])]
          refine ⟨iff_of_true (trivialYesTCC_mem_OpenTCC strict) (hXm.mpr he1),
            trivialYesTCC_isProper_undir, by simp, by simp, by simp, by simp⟩
        · rw [ite_eq_right (by simp [he1])]
          refine ⟨iff_of_false (openNoTCC_notMem_OpenTCC strict) (fun h ↦ he1 (hXm.mp h)),
            openNoTCC_isProper_undir, by simp, by simp, by simp, by simp⟩
      · rw [ite_eq_right (by simp [hm2])]
        by_cases hlt_n : n < X.m
        · rw [ite_eq_left (by simp [hlt_n])]
          refine ⟨iff_of_false (openNoTCC_notMem_OpenTCC strict) (notMem_Clique_of_lt hlt_n),
            openNoTCC_isProper_undir, by simp, by simp, by simp, by simp⟩
        · rw [ite_eq_right (by simp [hlt_n])]
          have hm3 : 3 ≤ X.m := by omega
          have hprop := cliqueToUndirGraph_isProper hH_valid
          refine ⟨?_, hprop, ?_, by dsimp; omega, ?_, ?_⟩
          · have hiff_s : (⟨cliqueToUndirGraph n H, X.m⟩ : TCCInstance) ∈ OpenTCC strict ↔
                (⟨cliqueToUndirGraph n H, X.m⟩ : TCCInstance) ∈ OpenTCC true := by
              cases strict
              · simp only [mem_OpenTCC_iff,
                  TemporalGraph.isOpenTCC_false_iff_true_of_isProper hprop]
              · rfl
            rw [hiff_s, mem_Clique_iff_normEdges]
            constructor
            · rintro ⟨K, hkK, hopen⟩
              rw [TemporalGraph.isOpenTCC_iff_isBidirectionalClique,
                Digraph.isBidirectionalClique_iff] at hopen
              simp_rw [TemporalGraph.reachabilityDigraph_adj] at hopen
              have hopen' : ∀ u ∈ K, ∀ v ∈ K, u ≠ v →
                  (cliqueToUndirGraph n H).toTemporalGraph.Reaches true u v ∧
                    (cliqueToUndirGraph n H).toTemporalGraph.Reaches true v u :=
                fun _ hu _ hv huv ↦ hopen hu hv huv
              have hall_lt : ∀ u ∈ K, u.1 < n := by
                intro u huK
                by_contra hge
                have hkK' : X.m ≤ K.card := hkK
                exact undirGadget_no_aux_in_3clique hH_valid (hm3.trans hkK') hopen' huK
                  (Nat.le_of_not_lt hge)
              obtain ⟨D, hDK, hDcard⟩ := Finset.exists_subset_card_eq hkK
              have hinjD : Set.InjOn Subtype.val
                  (D : Set {v // v ∈ (cliqueToUndirGraph n H).vertices}) :=
                fun _ _ _ _ h ↦ Subtype.ext h
              refine ⟨D.image Subtype.val, by rw [Finset.card_image_of_injOn hinjD, hDcard],
                fun a ha ↦ ?_, fun a ha b hb hab ↦ ?_⟩
              · obtain ⟨u, huD, rfl⟩ := Finset.mem_image.mp ha
                exact hall_lt u (hDK huD)
              · obtain ⟨u, huD, rfl⟩ := Finset.mem_image.mp ha
                obtain ⟨v, hvD, rfl⟩ := Finset.mem_image.mp hb
                have huv : u ≠ v := fun h ↦ (ne_of_lt hab) (congrArg Subtype.val h)
                have hmemH := (undirGadget_orig_reaches_iff hH_valid
                  (hall_lt u (hDK huD)) (hall_lt v (hDK hvD)) huv).mp
                  (hopen (hDK huD) (hDK hvD) huv).1
                rcases mem_halfEdges.mp hmemH with h1 | h2
                · exact h1
                · have := (mem_normEdges.mp h2).1; omega
            · rintro ⟨C, hCcard, hClt, hCedge⟩
              have hmemV : ∀ i ∈ C, i ∈ (cliqueToUndirGraph n H).vertices := by
                intro i hi
                simp only [cliqueToUndirGraph, rangeBin_eq, List.mem_range]
                have := hClt i hi; omega
              let fC : ℕ → {v // v ∈ (cliqueToUndirGraph n H).vertices} :=
                fun i ↦ if hi : i ∈ C then ⟨i, hmemV i hi⟩ else ⟨0, by
                  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
                  simp only [cliqueToUndirGraph, rangeBin_eq, List.mem_range]
                  have := hClt x hx; omega⟩
              have hinjC : Set.InjOn fC (C : Set ℕ) := by
                intro a ha b hb hab
                have ha' : (fC a).1 = a := by simp [fC, Finset.mem_coe.mp ha]
                have hb' : (fC b).1 = b := by simp [fC, Finset.mem_coe.mp hb]
                rw [← ha', ← hb', hab]
              let K := C.image fC
              have hKcard : K.card = X.m := by rw [Finset.card_image_of_injOn hinjC, hCcard]
              refine ⟨K, hKcard.symm.le, ?_⟩
              rw [TemporalGraph.isOpenTCC_iff_isBidirectionalClique,
                Digraph.isBidirectionalClique_iff]
              simp_rw [TemporalGraph.reachabilityDigraph_adj]
              intro u hu v hv huv
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
              have hui : (fC i).1 = i := by simp [fC, hi]
              have hvj : (fC j).1 = j := by simp [fC, hj]
              have hij_ne : i ≠ j := fun h ↦ huv (by subst h; rfl)
              have hmemH : ((fC i).1, (fC j).1) ∈ H ∧ ((fC j).1, (fC i).1) ∈ H := by
                rw [hui, hvj]
                rcases lt_or_gt_of_ne hij_ne with hlt | hgt
                · exact ⟨mem_halfEdges.mpr (Or.inl (hCedge i hi j hj hlt)),
                    mem_halfEdges.mpr (Or.inr (hCedge i hi j hj hlt))⟩
                · exact ⟨mem_halfEdges.mpr (Or.inr (hCedge j hj i hi hgt)),
                    mem_halfEdges.mpr (Or.inl (hCedge j hj i hi hgt))⟩
              exact ⟨(undirGadget_orig_reaches_iff hH_valid
                  (by rw [hui]; exact hClt i hi) (by rw [hvj]; exact hClt j hj) huv).mpr hmemH.1,
                (undirGadget_orig_reaches_iff hH_valid
                  (by rw [hvj]; exact hClt j hj) (by rw [hui]; exact hClt i hi) huv.symm).mpr
                  hmemH.2⟩
          · rw [totalGraphSize_eq]
            unfold cliqueToUndirGraph
            simp only [rangeBin_eq, List.length_range, List.map_append, List.sum_append,
              List.map_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Function.comp_def, List.length_singleton, List.length_map]
            have hsum1 : ((List.range H.length).map (fun _ ↦ 1)).sum = H.length := by simp
            rw [hsum1]
            have hL2 : H.length = 2 * E.length := length_halfEdges E
            omega
          · intro v hv
            simp only [cliqueToUndirGraph, rangeBin_eq, List.mem_range] at hv
            have hL2 : H.length = 2 * E.length := length_halfEdges E
            omega
          · rw [cliqueToUndirGraph_lifetime, length_halfEdges]
            omega

private theorem undir_enc_poly_helper {Lt lv ls lk N : ℕ}
    (htot : Lt ≤ 8 * (lv + ls + lk + 4))
    (hv : lv ≤ N * (2 * N + 2))
    (hs : ls ≤ N * (2 * (N * (6 * N + 6)) + 2))
    (hk : lk ≤ N) :
    Lt ≤ 256 * (N + 1) ^ 3 := by
  nlinarith

private theorem undir_mul_le_helper_es {a N : ℕ} (ha : a ≤ N) :
    a * (2 * (3 * N + 2) + 2) ≤ N * (6 * N + 6) := by
  nlinarith

theorem encTCCInstance_cliqueToUndirOpenTCC_length_le (X : CliqueInstance) :
    let N := X.graph.distinctVertices.length + 10 * (normEdges X.graph).length + 2
    (encTCCInstance (cliqueToUndirOpenTCC X)).length ≤ 256 * (N + 1) ^ 3 := by
  intro N
  have hspec := cliqueToUndirOpenTCC_spec true X
  set I := cliqueToUndirOpenTCC X
  have hV_len : I.tgraph.vertices.length ≤ N := by
    have h1 := hspec.2.2.1
    change _ ≤ X.graph.distinctVertices.length + 10 * (normEdges X.graph).length + 2
    have hle := vertices_length_le_totalGraphSize I.tgraph
    omega
  have hV_elem : ∀ v ∈ I.tgraph.vertices, (encNat v).length ≤ N := fun v hv ↦
    (encNat_length_le_val v).trans (by
      have := hspec.2.2.2.2.1 v hv
      change _ ≤ X.graph.distinctVertices.length + 10 * (normEdges X.graph).length + 2
      omega)
  have hencV : (encList encNat I.tgraph.vertices).length ≤ N * (2 * N + 2) :=
    (encList_length_le_of_elem_le encNat hV_elem).trans (Nat.mul_le_mul_right _ hV_len)
  have hS_elem : ∀ es ∈ I.tgraph.snapshots,
      (encList (encPair encNat encNat) es).length ≤ N * (6 * N + 6) := by
    intro es hes
    have hes_len : es.length ≤ N := by
      have htot := hspec.2.2.1
      have hle_sum : es.length ≤ totalGraphSize I.tgraph :=
        snapshot_length_le_totalGraphSize hes
      change _ ≤ X.graph.distinctVertices.length + 10 * (normEdges X.graph).length + 2
      omega
    have hp_bound : ∀ p ∈ es, (encPair encNat encNat p).length ≤ 3 * N + 2 := by
      rintro ⟨pa, pb⟩ hp
      have hp_lt : pa ≤ X.graph.distinctVertices.length + 10 * (normEdges X.graph).length + 2 ∧
          pb ≤ X.graph.distinctVertices.length + 10 * (normEdges X.graph).length + 2 := by
        dsimp only [I, cliqueToUndirOpenTCC] at hes
        split_ifs at hes
        all_goals try (exfalso; simp at hes; done)
        simp only [cliqueToUndirGraph, rangeBin_eq, List.mem_append, List.mem_map, List.mem_range,
          List.mem_singleton] at hes
        have hH_lt : ∀ st ∈ halfEdges (normEdges X.graph),
            st.1 < X.graph.distinctVertices.length ∧ st.2 < X.graph.distinctVertices.length := by
          intro st hst
          rcases mem_halfEdges.mp hst with h1 | h2
          · obtain ⟨hlt, hv, _⟩ := mem_normEdges.mp h1; exact ⟨hlt.trans hv, hv⟩
          · obtain ⟨hlt, hv, _⟩ := mem_normEdges.mp h2; exact ⟨hv, hlt.trans hv⟩
        have hL_eq := length_halfEdges (normEdges X.graph)
        rcases hes with (⟨j, hj, rfl⟩ | rfl) | ⟨j, hj, rfl⟩
        · simp only [List.mem_singleton, Prod.mk.injEq] at hp
          rw [List.getD_eq_getElem _ _ hj] at hp
          have hh := hH_lt _ (List.getElem_mem hj)
          rcases hp with ⟨rfl, rfl⟩; omega
        · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hp
          obtain ⟨j, hj, rfl, rfl⟩ := hp; omega
        · simp only [List.mem_singleton, Prod.mk.injEq] at hp
          rw [List.getD_eq_getElem _ _ hj] at hp
          have hh := hH_lt _ (List.getElem_mem hj)
          rcases hp with ⟨rfl, rfl⟩; omega
      have h1 : (encNat pa).length ≤ N := (encNat_length_le_val pa).trans hp_lt.1
      have h2 : (encNat pb).length ≤ N := (encNat_length_le_val pb).trans hp_lt.2
      enc_len
    exact (encList_length_le_of_elem_le (encPair encNat encNat) hp_bound).trans
      (undir_mul_le_helper_es hes_len)
  have hS_len : I.tgraph.snapshots.length ≤ N := hspec.2.2.2.2.2.trans (by
    change _ ≤ X.graph.distinctVertices.length + 10 * (normEdges X.graph).length + 2
    omega)
  have hencS : (encList (encList (encPair encNat encNat)) I.tgraph.snapshots).length ≤
      N * (2 * (N * (6 * N + 6)) + 2) :=
    (encList_length_le_of_elem_le _ hS_elem).trans (Nat.mul_le_mul_right _ hS_len)
  have hencK : (encNat I.k).length ≤ N :=
    (encNat_length_le_val I.k).trans (by
      have := hspec.2.2.2.1
      change _ ≤ X.graph.distinctVertices.length + 10 * (normEdges X.graph).length + 2
      omega)
  exact undir_enc_poly_helper (encTCCInstance_length_le I) hencV hencS hencK

end Papers.arxiv_2406_19514
