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

public import CslibFrontier.Computability.Complexity.Problems.Clique
public import Papers.arxiv_2406_19514.CliqueCrossComp
public import Papers.arxiv_2406_19514.Defs
public import Papers.arxiv_2406_19514.VertexDeletionKernels

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Linear-Size Proper Directed Back-Reduction from `Clique` to `Open-TCC` (`arXiv:2406.19514`, §4)

Under standard Lean axioms, this module formalizes deduplicated graph edge lists (`normEdges`),
encoded bit-length and arc-addition parameter bounds, and the 2-snapshot proper semaphore
reduction `cliqueToDirOpenTCC` (`Main-Transitivity.tex:1233–1236, 1288`) from an instance `(G, m)`
of `Clique` (`n` distinct vertices, `|E|` undirected edges) to an equivalent proper instance of
`DirOpenTCC strict` (simultaneously valid for `strict = true` and `strict = false`) of total
combinatorial size `O(n + |E|)`.
-/

public section

namespace Papers.arxiv_2406_19514

open PaperLib
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped List

theorem path_pos_and_endpoints {V : Type*} {𝒢 : DirectedTemporalGraph V}
    {strict : Bool} {u v : V} (hne : u ≠ v) (p : 𝒢.TemporalPath strict u v) :
    0 < p.times.length ∧
      p.verts[0]'(by have := p.length_verts; omega) = u ∧
      p.verts[p.times.length]'(by have := p.length_verts; omega) = v := by
  have hpv := p.length_verts
  have hv0 : p.verts[0]'(by omega) = u := by
    rw [← List.head_eq_getElem_zero p.verts_ne_nil, p.head_eq]
  have hvr : p.verts[p.times.length]'(by omega) = v := by
    have hl := List.getLast_eq_getElem p.verts_ne_nil
    rw [p.getLast_eq] at hl
    have heq : p.verts[p.verts.length - 1]'(by omega) = p.verts[p.times.length]'(by omega) := by
      congr 1; omega
    exact heq.symm.trans hl.symm
  refine ⟨?_, hv0, hvr⟩
  by_contra h0
  have hlen0 : p.times.length = 0 := by omega
  have heq0 : p.verts[p.times.length]'(by omega) = p.verts[0]'(by omega) := by congr 1
  exact hne (hv0.symm.trans (heq0.symm.trans hvr))

/-! ### Combinatorial Size, Trivial Yes-Instance, and Deduplicated Edge Lists -/

/-- Total number of snapshot edge/arc entries in `𝒢`. -/
def totalSnapshotEdges (𝒢 : TemporalGraphData) : ℕ :=
  (𝒢.snapshots.map List.length).sum

/-- Total combinatorial size `|V(𝒢)| + ∑_t |E_t(𝒢)|` of a temporal graph `𝒢`. -/
def totalGraphSize (𝒢 : TemporalGraphData) : ℕ :=
  𝒢.vertices.length + totalSnapshotEdges 𝒢

theorem totalSnapshotEdges_eq (𝒢 : TemporalGraphData) :
    totalSnapshotEdges 𝒢 = (𝒢.snapshots.map List.length).sum := by
  rfl

theorem totalGraphSize_eq (𝒢 : TemporalGraphData) :
    totalGraphSize 𝒢 = 𝒢.vertices.length + (𝒢.snapshots.map List.length).sum := by
  rfl

theorem vertices_length_le_totalGraphSize (𝒢 : TemporalGraphData) :
    𝒢.vertices.length ≤ totalGraphSize 𝒢 :=
  Nat.le_add_right _ _

theorem snapshot_length_le_totalGraphSize {𝒢 : TemporalGraphData} {es : List (ℕ × ℕ)}
    (hes : es ∈ 𝒢.snapshots) :
    es.length ≤ totalGraphSize 𝒢 :=
  (List.le_sum_of_mem (List.mem_map.mpr ⟨es, hes, rfl⟩)).trans (Nat.le_add_left _ _)

/-- Constant 1-vertex yes-instance of `Open-TCC` and `DirOpenTCC` (`k = 1`, `0` snapshots). -/
@[expose] def trivialYesTCC : TCCInstance where
  tgraph := ⟨[0], []⟩
  k := 1

/-- Constant 1-vertex no-instance of `Open-TCC` and `DirOpenTCC` (`k = 2`, `0` snapshots). -/
@[expose] def openNoTCC : TCCInstance where
  tgraph := ⟨[0], []⟩
  k := 2

@[simp]
theorem trivialYesTCC_tgraph_vertices : trivialYesTCC.tgraph.vertices = [0] := rfl

@[simp]
theorem trivialYesTCC_tgraph_snapshots : trivialYesTCC.tgraph.snapshots = [] := rfl

@[simp]
theorem trivialYesTCC_k : trivialYesTCC.k = 1 := rfl

@[simp]
theorem totalGraphSize_trivialYesTCC : totalGraphSize trivialYesTCC.tgraph = 1 := by
  rfl

@[simp]
theorem openNoTCC_tgraph_vertices : openNoTCC.tgraph.vertices = [0] := rfl

@[simp]
theorem openNoTCC_tgraph_snapshots : openNoTCC.tgraph.snapshots = [] := rfl

@[simp]
theorem openNoTCC_k : openNoTCC.k = 2 := rfl

@[simp]
theorem totalGraphSize_openNoTCC : totalGraphSize openNoTCC.tgraph = 1 := by
  rfl

theorem openNoTCC_notMem_DirOpenTCC (strict : Bool) :
    openNoTCC ∉ DirOpenTCC strict := by
  rintro ⟨C, hk, _⟩
  have hcard : C.card ≤ 1 := by
    have : Fintype.card {v // v ∈ openNoTCC.tgraph.vertices} = 1 := by decide
    exact (Finset.card_le_univ C).trans_eq this
  have hk' : 2 ≤ C.card := hk
  omega

theorem openNoTCC_notMem_OpenTCC (strict : Bool) :
    openNoTCC ∉ OpenTCC strict := by
  rw [mem_OpenTCC_iff_symmetrizeSnapshots]
  exact openNoTCC_notMem_DirOpenTCC strict

theorem trivialYesTCC_mem_DirOpenTCC (strict : Bool) :
    trivialYesTCC ∈ DirOpenTCC strict := by
  have hv0 : (0 : ℕ) ∈ trivialYesTCC.tgraph.vertices := by decide
  refine ⟨{⟨0, hv0⟩}, (Finset.card_singleton _).ge, ?_⟩
  rw [DirectedTemporalGraph.isOpenTCC_iff]
  intro u hu v hv
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
  subst hu; subst hv
  exact DirectedTemporalGraph.reaches_refl _ strict _

theorem trivialYesTCC_mem_OpenTCC (strict : Bool) :
    trivialYesTCC ∈ OpenTCC strict := by
  rw [mem_OpenTCC_iff_symmetrizeSnapshots]
  exact trivialYesTCC_mem_DirOpenTCC strict

theorem trivialYesTCC_isProper_dir :
    trivialYesTCC.tgraph.toDirTemporalGraph.IsProper := by
  rw [DirectedTemporalGraph.isProper_iff]
  intro t
  exact Fin.elim0 t

theorem openNoTCC_isProper_dir :
    openNoTCC.tgraph.toDirTemporalGraph.IsProper := by
  rw [DirectedTemporalGraph.isProper_iff]
  intro t
  exact Fin.elim0 t

theorem trivialYesTCC_isProper_undir :
    trivialYesTCC.tgraph.toTemporalGraph.IsProper := by
  rw [TemporalGraph.isProper_iff]
  intro t
  exact Fin.elim0 t

theorem openNoTCC_isProper_undir :
    openNoTCC.tgraph.toTemporalGraph.IsProper := by
  rw [TemporalGraph.isProper_iff]
  intro t
  exact Fin.elim0 t

/-- Canonical deduplicated list of undirected edges `(u, v)` (`u < v < n`) of `G` indexed over
`G.distinctVertices`. -/
def normEdges (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  let n := V.length
  (rangeBin n).flatMap fun u ↦
    ((rangeBin n).filter fun v ↦
      decide (u < v) && G.adjBool (V.getD u 0) (V.getD v 0)).map fun v ↦ (u, v)

theorem mem_normEdges {G : Graph} {uv : ℕ × ℕ} :
    uv ∈ normEdges G ↔
      uv.1 < uv.2 ∧ uv.2 < G.distinctVertices.length ∧
        G.adjBool (G.distinctVertices.getD uv.1 0) (G.distinctVertices.getD uv.2 0) = true := by
  rcases uv with ⟨u, v⟩
  simp only [normEdges, rangeBin_eq, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨u', _, v', ⟨hv, huv, hadj⟩, h1, h2⟩
    subst h1; subst h2
    exact ⟨huv, hv, hadj⟩
  · rintro ⟨huv, hv, hadj⟩
    exact ⟨u, huv.trans hv, v, ⟨hv, huv, hadj⟩, rfl, rfl⟩

theorem nodup_normEdges (G : Graph) : (normEdges G).Nodup := by
  unfold normEdges
  dsimp only
  rw [rangeBin_eq]
  refine List.nodup_flatMap.mpr ⟨fun u _ ↦ ?_, ?_⟩
  · exact (List.nodup_range.sublist List.filter_sublist).map fun _ _ h ↦ (Prod.mk.inj h).2
  · refine List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab x hx1 hx2 ↦ ?_
    simp only [List.mem_map] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1
    obtain ⟨_, _, heq⟩ := hx2
    exact hab (Prod.mk.inj heq).1.symm

@[scoped fun_prop]
theorem computableInPolyTime_normEdges :
    ComputableInPolyTime normEdges encGraph (encList (encPair encNat encNat)) := by
  unfold normEdges
  have hV := Graph.computableInPolyTime_distinctVertices
  have hn := (length_list encNat).comp hV
  apply flatMapWithInput (computableInPolyTime_rangeBin.comp hn)
  let enc1 := encPair encGraph encNat
  apply mapWithInput
  · apply filterWithInput (computableInPolyTime_rangeBin.comp (hn.comp (fst encGraph encNat)))
    have hG2 := (fst encGraph encNat).comp (fst enc1 encNat)
    have hu2 := (snd encGraph encNat).comp (fst enc1 encNat)
    have hv2 := snd enc1 encNat
    have hGu := listGetD_binary (encA := encNat) 0 (hV.comp hG2) hu2
    have hGv := listGetD_binary (encA := encNat) 0 (hV.comp hG2) hv2
    exact bool_and' (binary_lt' hu2 hv2) (Graph.computableInPolyTime_adjBool_comp hG2 hGu hGv)
  · exact ((snd encGraph encNat).comp (fst enc1 encNat)).prod (snd enc1 encNat)

private theorem list_sum_le_length_mul {l : List ℕ} {D : ℕ} (h : ∀ x ∈ l, x ≤ D) :
    l.sum ≤ l.length * D := by
  induction l with
  | nil => simp
  | cons a s ih =>
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := h a List.mem_cons_self
    have hs := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    omega

theorem length_normEdges_le_of_deg_bound {G : Graph} {D : ℕ}
    (hdeg : ∀ u < G.distinctVertices.length,
      ((List.range G.distinctVertices.length).filter fun v ↦
        G.adjBool (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0)).length ≤ D) :
    (normEdges G).length ≤ G.distinctVertices.length * D := by
  unfold normEdges
  dsimp only
  set n := G.distinctVertices.length
  rw [rangeBin_eq, List.length_flatMap]
  refine (list_sum_le_length_mul (D := D) fun x hx ↦ ?_).trans (by simp)
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range] at hu
  rw [List.length_map]
  let L1 := (List.range n).filter fun v ↦
    decide (u < v) && G.adjBool (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0)
  let L2 := (List.range n).filter fun v ↦
    G.adjBool (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0)
  have hnd1 : L1.Nodup := List.nodup_range.sublist List.filter_sublist
  have hnd2 : L2.Nodup := List.nodup_range.sublist List.filter_sublist
  have hsub : L1.toFinset ⊆ L2.toFinset := by
    intro v hv
    simp only [L1, L2, List.mem_toFinset, List.mem_filter, Bool.and_eq_true] at hv ⊢
    exact ⟨hv.1, hv.2.2⟩
  calc L1.length
      = L1.toFinset.card := (List.toFinset_card_of_nodup hnd1).symm
    _ ≤ L2.toFinset.card := Finset.card_le_card hsub
    _ = L2.length := List.toFinset_card_of_nodup hnd2
    _ ≤ D := hdeg u hu

theorem length_normEdges_le_sq (G : Graph) :
    (normEdges G).length ≤ G.distinctVertices.length * G.distinctVertices.length :=
  length_normEdges_le_of_deg_bound fun _ _ ↦
    (List.length_filter_le _ _).trans (by simp)

theorem mem_Clique_iff_normEdges (X : CliqueInstance) :
    X ∈ Clique ↔
      ∃ C : Finset ℕ, C.card = X.m ∧ (∀ u ∈ C, u < X.graph.distinctVertices.length) ∧
        ∀ u ∈ C, ∀ v ∈ C, u < v → (u, v) ∈ normEdges X.graph := by
  classical
  set V := X.graph.distinctVertices
  have hnd : V.Nodup := X.graph.nodup_distinctVertices
  constructor
  · intro hcl
    rw [mem_Clique_iff] at hcl
    obtain ⟨S, hSV, hScl⟩ := hcl
    rw [SimpleGraph.isNClique_iff] at hScl
    rcases hScl with ⟨hSadj, hScard⟩
    have hinj : Set.InjOn V.idxOf (S : Set ℕ) := fun a ha b hb hab ↦
      (List.idxOf_inj (Graph.mem_distinctVertices.mpr (hSV a ha))).mp hab
    refine ⟨S.image V.idxOf, by rw [Finset.card_image_of_injOn hinj, hScard], fun i hi ↦ ?_,
      fun i hi j hj hij ↦ ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      exact List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr (hSV a ha))
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
      have haV := Graph.mem_distinctVertices.mpr (hSV a ha)
      have hbV := Graph.mem_distinctVertices.mpr (hSV b hb)
      have ha_lt := List.idxOf_lt_length_of_mem haV
      have hb_lt := List.idxOf_lt_length_of_mem hbV
      rw [mem_normEdges]
      refine ⟨hij, hb_lt, ?_⟩
      rw [List.getD_eq_getElem _ _ ha_lt, List.getD_eq_getElem _ _ hb_lt,
        List.getElem_idxOf ha_lt, List.getElem_idxOf hb_lt, Graph.adjBool_eq_true_iff]
      exact hSadj ha hb fun h ↦ (ne_of_lt hij) (h ▸ rfl)
  · rintro ⟨C, hCcard, hClt, hCedge⟩
    let f : ℕ → ℕ := fun i ↦ V.getD i 0
    have hinj : Set.InjOn f (C : Set ℕ) := by
      intro i hi j hj hij
      have hiN := hClt i hi
      have hjN := hClt j hj
      dsimp only [f] at hij
      rw [List.getD_eq_getElem _ _ hiN, List.getD_eq_getElem _ _ hjN] at hij
      exact (hnd.getElem_inj_iff (hi := hiN) (hj := hjN)).mp hij
    rw [mem_Clique_iff]
    refine ⟨C.image f, fun a ha ↦ ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      dsimp only [f]
      rw [List.getD_eq_getElem _ _ (hClt i hi)]
      exact Graph.mem_distinctVertices.mp (List.getElem_mem (hClt i hi))
    · rw [SimpleGraph.isNClique_iff]
      refine ⟨fun a ha b hb hab ↦ ?_, by rw [Finset.card_image_of_injOn hinj, hCcard]⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      have hij_ne : i ≠ j := fun h ↦ hab (h ▸ rfl)
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · exact (Graph.adjBool_eq_true_iff _ _ _).mp (mem_normEdges.mp (hCedge i hi j hj hlt)).2.2
      · exact ((Graph.adjBool_eq_true_iff _ _ _).mp
          (mem_normEdges.mp (hCedge j hj i hi hgt)).2.2).symm

theorem mem_Clique_zero (G : Graph) : (⟨G, 0⟩ : CliqueInstance) ∈ Clique := by
  rw [mem_Clique_iff_normEdges]
  exact ⟨∅, rfl, by simp, by simp⟩

theorem mem_Clique_one_iff (G : Graph) :
    (⟨G, 1⟩ : CliqueInstance) ∈ Clique ↔ 1 ≤ G.distinctVertices.length := by
  rw [mem_Clique_iff_normEdges]
  dsimp only
  constructor
  · rintro ⟨C, hcard, hlt, _⟩
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    have := hlt u hu
    omega
  · intro h1
    exact ⟨{0}, Finset.card_singleton 0,
      fun u hu ↦ by simp only [Finset.mem_singleton] at hu; omega,
      fun u hu v hv huv ↦ by simp only [Finset.mem_singleton] at hu hv; omega⟩

theorem mem_Clique_two_iff (G : Graph) :
    (⟨G, 2⟩ : CliqueInstance) ∈ Clique ↔ 1 ≤ (normEdges G).length := by
  rw [mem_Clique_iff_normEdges]
  dsimp only
  constructor
  · rintro ⟨C, hcard, _, hedge⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact List.length_pos_of_mem (hedge u hu v hv hlt)
    · exact List.length_pos_of_mem (hedge v hv u hu hgt)
  · intro h1
    have hpos : 0 < (normEdges G).length := h1
    let uv := (normEdges G)[0]'hpos
    have huv_mem : uv ∈ normEdges G := List.getElem_mem hpos
    obtain ⟨hlt, hv_lt, _⟩ := mem_normEdges.mp huv_mem
    refine ⟨{uv.1, uv.2}, Finset.card_pair (ne_of_lt hlt), ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> omega
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · omega
      · simpa only [Prod.mk.eta] using huv_mem
      · omega
      · omega

theorem notMem_Clique_of_lt {X : CliqueInstance}
    (hlt : X.graph.distinctVertices.length < X.m) : X ∉ Clique := by
  rw [mem_Clique_iff_normEdges]
  rintro ⟨C, hcard, hsub, _⟩
  have hle : C.card ≤ X.graph.distinctVertices.length := by
    have hr : C ⊆ Finset.range X.graph.distinctVertices.length :=
      fun u hu ↦ Finset.mem_range.mpr (hsub u hu)
    exact (Finset.card_le_card hr).trans (Finset.card_range _).le
  omega

/-! ### 2-Snapshot Proper Semaphore Reduction `Clique → DirOpenTCC` -/

/-- 2-snapshot proper directed semaphore gadget on `n + 2m` vertices and `4m` arcs. -/
def cliqueToDirGraph (n : ℕ) (E : List (ℕ × ℕ)) : TemporalGraphData :=
  let m := E.length
  let snap0 := (rangeBin m).flatMap fun r ↦
    let uv := E.getD r (0, 0)
    [(uv.1, n + 2 * r), (uv.2, n + 2 * r + 1)]
  let snap1 := (rangeBin m).flatMap fun r ↦
    let uv := E.getD r (0, 0)
    [(n + 2 * r, uv.2), (n + 2 * r + 1, uv.1)]
  ⟨rangeBin (n + 2 * m), [snap0, snap1]⟩

/-- Polynomial-time reduction from `Clique` to proper linear-size `DirOpenTCC strict`. -/
def cliqueToDirOpenTCC (X : CliqueInstance) : TCCInstance :=
  let n := X.graph.distinctVertices.length
  let E := normEdges X.graph
  if decide (X.m = 0) then trivialYesTCC
  else if decide (X.m = 1) then
    if decide (1 ≤ n) then trivialYesTCC else openNoTCC
  else if decide (X.m = 2) then
    if decide (1 ≤ E.length) then trivialYesTCC else openNoTCC
  else if decide (n < X.m) then openNoTCC
  else ⟨cliqueToDirGraph n E, X.m⟩

@[scoped fun_prop]
theorem computableInPolyTime_cliqueToDirOpenTCC :
    ComputableInPolyTime cliqueToDirOpenTCC encCliqueInstance encTCCInstance := by
  unfold cliqueToDirOpenTCC
  have hG := encCliqueInstance_graph_polyTime id'
  have hm_k := encCliqueInstance_m_polyTime id'
  have hV := Graph.computableInPolyTime_distinctVertices.comp hG
  have hn_un := (length_list encNat).comp hV
  have hn_bin := unary_to_binary.comp hn_un
  have hE := computableInPolyTime_normEdges.comp hG
  have hmE_un := (length_list (encPair encNat encNat)).comp hE
  have hmE_bin := unary_to_binary.comp hmE_un
  have hcore : ComputableInPolyTime
      (fun X : CliqueInstance ↦
        (⟨cliqueToDirGraph X.graph.distinctVertices.length (normEdges X.graph),
          X.m⟩ : TCCInstance))
      encCliqueInstance encTCCInstance := by
    unfold cliqueToDirGraph
    have hverts := computableInPolyTime_rangeBin.comp
      (unary_add.comp (hn_un.prod (unary_mul.comp ((const 2).prod hmE_un))))
    have hsnap0 : ComputableInPolyTime
        (fun X : CliqueInstance ↦
          let n := X.graph.distinctVertices.length
          let E := normEdges X.graph
          (rangeBin E.length).flatMap fun r ↦
            let uv := E.getD r (0, 0)
            [(uv.1, n + 2 * r), (uv.2, n + 2 * r + 1)])
        encCliqueInstance (encList (encPair encNat encNat)) := by
      apply flatMapWithInput (computableInPolyTime_rangeBin.comp hmE_un)
      have hX1 := fst encCliqueInstance encNat
      have hr1 := snd encCliqueInstance encNat
      have huv := listGetD_binary (encA := encPair encNat encNat) (0, 0) (hE.comp hX1) hr1
      have hu := (fst encNat encNat).comp huv
      have hv := (snd encNat encNat).comp huv
      have ha := binary_add' (hn_bin.comp hX1) (binary_mul' (const 2) hr1)
      have hb := binary_add' ha (const 1)
      exact cons' (hu.prod ha) (cons' (hv.prod hb) (const []))
    have hsnap1 : ComputableInPolyTime
        (fun X : CliqueInstance ↦
          let n := X.graph.distinctVertices.length
          let E := normEdges X.graph
          (rangeBin E.length).flatMap fun r ↦
            let uv := E.getD r (0, 0)
            [(n + 2 * r, uv.2), (n + 2 * r + 1, uv.1)])
        encCliqueInstance (encList (encPair encNat encNat)) := by
      apply flatMapWithInput (computableInPolyTime_rangeBin.comp hmE_un)
      have hX1 := fst encCliqueInstance encNat
      have hr1 := snd encCliqueInstance encNat
      have huv := listGetD_binary (encA := encPair encNat encNat) (0, 0) (hE.comp hX1) hr1
      have hu := (fst encNat encNat).comp huv
      have hv := (snd encNat encNat).comp huv
      have ha := binary_add' (hn_bin.comp hX1) (binary_mul' (const 2) hr1)
      have hb := binary_add' ha (const 1)
      exact cons' (ha.prod hv) (cons' (hb.prod hu) (const []))
    have htg := encTemporalGraphData_mk_polyTime hverts (cons' hsnap0 (cons' hsnap1 (const [])))
    exact encTCCInstance_mk_polyTime htg hm_k
  exact (decide_eq' hm_k (const 0)).ite (const trivialYesTCC)
    ((decide_eq' hm_k (const 1)).ite
      ((binary_le' (const 1) hn_bin).ite (const trivialYesTCC) (const openNoTCC))
      ((decide_eq' hm_k (const 2)).ite
        ((binary_le' (const 1) hmE_bin).ite (const trivialYesTCC) (const openNoTCC))
        ((binary_lt' hn_bin hm_k).ite (const openNoTCC) hcore)))

private def dirGFin (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) (hk : k < 2) :
    Fin (cliqueToDirGraph n E).toDirTemporalGraph.lifetime :=
  ⟨k, hk⟩

private theorem cliqueToDirGraph_snap_adj {n : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ uv ∈ E, uv.1 < uv.2 ∧ uv.2 < n) :
    (∀ (t : Fin (cliqueToDirGraph n E).toDirTemporalGraph.lifetime), t.1 = 0 → ∀ u v,
      ((cliqueToDirGraph n E).toDirTemporalGraph.snapshot t).Adj u v ↔
        ∃ (r : ℕ) (hr : r < E.length),
          (u.1 = E[r].1 ∧ v.1 = n + 2 * r) ∨ (u.1 = E[r].2 ∧ v.1 = n + 2 * r + 1)) ∧
    (∀ (t : Fin (cliqueToDirGraph n E).toDirTemporalGraph.lifetime), t.1 = 1 → ∀ u v,
      ((cliqueToDirGraph n E).toDirTemporalGraph.snapshot t).Adj u v ↔
        ∃ (r : ℕ) (hr : r < E.length),
          (u.1 = n + 2 * r ∧ v.1 = E[r].2) ∨ (u.1 = n + 2 * r + 1 ∧ v.1 = E[r].1)) := by
  refine ⟨fun t ht u v ↦ ?_, fun t ht u v ↦ ?_⟩
  · change (u.1 ≠ v.1 ∧ (u.1, v.1) ∈ (cliqueToDirGraph n E).snapshots[t.1]) ↔ _
    simp only [ht, cliqueToDirGraph, rangeBin_eq, List.getElem_cons_zero, List.mem_flatMap,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro ⟨_, r, hr, h⟩
      rw [List.getD_eq_getElem _ _ hr] at h
      exact ⟨r, hr, h⟩
    · rintro ⟨r, hr, h⟩
      obtain ⟨h1, h2⟩ := hE E[r] (List.getElem_mem hr)
      refine ⟨?_, r, hr, ?_⟩
      · rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> omega
      · rwa [List.getD_eq_getElem _ _ hr]
  · change (u.1 ≠ v.1 ∧ (u.1, v.1) ∈ (cliqueToDirGraph n E).snapshots[t.1]) ↔ _
    simp only [ht, cliqueToDirGraph, rangeBin_eq, List.getElem_cons_succ,
      List.getElem_cons_zero, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq]
    constructor
    · rintro ⟨_, r, hr, h⟩
      rw [List.getD_eq_getElem _ _ hr] at h
      exact ⟨r, hr, h⟩
    · rintro ⟨r, hr, h⟩
      obtain ⟨h1, h2⟩ := hE E[r] (List.getElem_mem hr)
      refine ⟨?_, r, hr, ?_⟩
      · rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> omega
      · rwa [List.getD_eq_getElem _ _ hr]

theorem cliqueToDirGraph_isProper {n : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ uv ∈ E, uv.1 < uv.2 ∧ uv.2 < n) :
    (cliqueToDirGraph n E).toDirTemporalGraph.IsProper := by
  rw [DirectedTemporalGraph.isProper_iff]
  obtain ⟨h0, h1⟩ := cliqueToDirGraph_snap_adj hE
  intro t x
  have ht : t.1 < 2 := t.2
  interval_cases h_t : t.1
  · by_cases hx : x.1 < n
    · right; intro u hu
      obtain ⟨r, hr, ⟨_, hxv⟩ | ⟨_, hxv⟩⟩ := (h0 t h_t u x).mp hu <;> omega
    · left; intro w hw
      obtain ⟨r, hr, ⟨hxu, _⟩ | ⟨hxu, _⟩⟩ := (h0 t h_t x w).mp hw
      · obtain ⟨_, _⟩ := hE E[r] (List.getElem_mem hr); omega
      · obtain ⟨_, _⟩ := hE E[r] (List.getElem_mem hr); omega
  · by_cases hx : x.1 < n
    · left; intro w hw
      obtain ⟨r, hr, ⟨hxu, _⟩ | ⟨hxu, _⟩⟩ := (h1 t h_t x w).mp hw <;> omega
    · right; intro u hu
      obtain ⟨r, hr, ⟨_, hxv⟩ | ⟨_, hxv⟩⟩ := (h1 t h_t u x).mp hu
      · obtain ⟨_, _⟩ := hE E[r] (List.getElem_mem hr); omega
      · obtain ⟨_, _⟩ := hE E[r] (List.getElem_mem hr); omega

private theorem cliqueToDirGraph_not_bidir_aux {n : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ uv ∈ E, uv.1 < uv.2 ∧ uv.2 < n)
    {z w : {v // v ∈ (cliqueToDirGraph n E).vertices}} (hz : n ≤ z.1) (hne : z ≠ w)
    (hzw : (cliqueToDirGraph n E).toDirTemporalGraph.Reaches true z w)
    (hwz : (cliqueToDirGraph n E).toDirTemporalGraph.Reaches true w z) : False := by
  obtain ⟨h0, h1⟩ := cliqueToDirGraph_snap_adj hE
  obtain ⟨p⟩ := (DirectedTemporalGraph.reaches_iff _ _ _ _).mp hzw
  obtain ⟨q⟩ := (DirectedTemporalGraph.reaches_iff _ _ _ _).mp hwz
  obtain ⟨hp_pos, hp0, hpr⟩ := path_pos_and_endpoints hne p
  obtain ⟨hq_pos, hq0, hqr⟩ := path_pos_and_endpoints hne.symm q
  have hadj_p := p.adj_step 0 hp_pos
  rw [hp0] at hadj_p
  have htp_lt : (p.times[0]'hp_pos).1 < 2 := (p.times[0]'hp_pos).2
  have htp1 : (p.times[0]'hp_pos).1 = 1 := by
    by_contra hnot1
    have htp0 : (p.times[0]'hp_pos).1 = 0 := by omega
    obtain ⟨r, hr, ⟨hzu, _⟩ | ⟨hzu, _⟩⟩ := (h0 _ htp0 z _).mp hadj_p
    · obtain ⟨_, _⟩ := hE E[r] (List.getElem_mem hr); omega
    · obtain ⟨_, _⟩ := hE E[r] (List.getElem_mem hr); omega
  have hp_len1 : p.times.length = 1 := by
    by_contra hgt
    have hlt := p.timeRel_of_lt (i := 0) (j := 1) (by omega) (by omega)
    simp only [timeRel_true, Fin.lt_def, htp1] at hlt
    have : (p.times[1]'(by omega)).1 < 2 := (p.times[1]'(by omega)).2
    omega
  have hp_w : p.verts[1]'(by have := p.length_verts; omega) = w := by simpa [hp_len1] using hpr
  rw [hp_w] at hadj_p
  let last_q := q.times.length - 1
  have hadj_q := q.adj_step last_q (by omega)
  have hq_end : q.verts[last_q + 1]'(by have := q.length_verts; omega) = z := by
    simpa [last_q, Nat.sub_add_cancel hq_pos] using hqr
  rw [hq_end] at hadj_q
  have htq_lt : (q.times[last_q]'(by omega)).1 < 2 := (q.times[last_q]'(by omega)).2
  have htq0 : (q.times[last_q]'(by omega)).1 = 0 := by
    by_contra hnot0
    have htq1 : (q.times[last_q]'(by omega)).1 = 1 := by omega
    obtain ⟨r, hr, ⟨_, hzv⟩ | ⟨_, hzv⟩⟩ := (h1 _ htq1 _ z).mp hadj_q
    · obtain ⟨_, _⟩ := hE E[r] (List.getElem_mem hr); omega
    · obtain ⟨_, _⟩ := hE E[r] (List.getElem_mem hr); omega
  have hq_len1 : q.times.length = 1 := by
    by_contra hgt
    have hlt := q.timeRel_of_lt (i := 0) (j := last_q) (by omega) (by omega)
    simp only [timeRel_true, Fin.lt_def, htq0] at hlt
    omega
  have hlast0 : last_q = 0 := by omega
  have hq_start : q.verts[last_q]'(by have := q.length_verts; omega) = w := by
    simpa [hlast0] using hq0
  rw [hq_start] at hadj_q
  obtain ⟨r₁, hr₁, hp_cases⟩ := (h1 _ htp1 z w).mp hadj_p
  obtain ⟨r₂, hr₂, hq_cases⟩ := (h0 _ htq0 w z).mp hadj_q
  have hr_eq : r₁ = r₂ := by
    rcases hp_cases with ⟨hz1, _⟩ | ⟨hz1, _⟩ <;> rcases hq_cases with ⟨_, hz2⟩ | ⟨_, hz2⟩ <;> omega
  subst hr_eq
  obtain ⟨he_lt, _⟩ := hE E[r₁] (List.getElem_mem hr₁)
  rcases hp_cases with ⟨hz1, hw1⟩ | ⟨hz1, hw1⟩ <;>
    rcases hq_cases with ⟨hw2, hz2⟩ | ⟨hw2, hz2⟩ <;> omega

private theorem cliqueToDirGraph_orig_reaches_iff {n : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ uv ∈ E, uv.1 < uv.2 ∧ uv.2 < n)
    {x y : {v // v ∈ (cliqueToDirGraph n E).vertices}}
    (hx : x.1 < n) (hy : y.1 < n) (hxy : x ≠ y) :
    (cliqueToDirGraph n E).toDirTemporalGraph.Reaches true x y ↔
      (x.1, y.1) ∈ E ∨ (y.1, x.1) ∈ E := by
  obtain ⟨h0, h1⟩ := cliqueToDirGraph_snap_adj hE
  rw [DirectedTemporalGraph.reaches_iff]
  constructor
  · rintro ⟨p⟩
    obtain ⟨hpos, hv0, hvr⟩ := path_pos_and_endpoints hxy p
    have hpv := p.length_verts
    have hlen_le2 : p.times.length ≤ 2 := by
      by_contra hgt2
      have h01 := p.timeRel_of_lt (i := 0) (j := 1) (by omega) (by omega)
      have h12 := p.timeRel_of_lt (i := 1) (j := 2) (by omega) (by omega)
      simp only [timeRel_true, Fin.lt_def] at h01 h12
      have : (p.times[2]'(by omega)).1 < 2 := (p.times[2]'(by omega)).2
      omega
    have hlen2 : p.times.length = 2 := by
      by_contra hne2
      have hlen1 : p.times.length = 1 := by omega
      have hv1 : p.verts[1]'(by omega) = y := by simpa [hlen1] using hvr
      have hadj := p.adj_step 0 hpos
      rw [hv0, hv1] at hadj
      have ht_lt : (p.times[0]'hpos).1 < 2 := (p.times[0]'hpos).2
      interval_cases h_t : (p.times[0]'hpos).1
      · obtain ⟨_, _, ⟨_, hy_eq⟩ | ⟨_, hy_eq⟩⟩ := (h0 _ h_t x y).mp hadj <;> omega
      · obtain ⟨_, _, ⟨hx_eq, _⟩ | ⟨hx_eq, _⟩⟩ := (h1 _ h_t x y).mp hadj <;> omega
    have ht0_lt : (p.times[0]'(by omega)).1 < (p.times[1]'(by omega)).1 :=
      p.timeRel_of_lt (i := 0) (j := 1) (by omega) (by omega)
    have ht1_lt : (p.times[1]'(by omega)).1 < 2 := (p.times[1]'(by omega)).2
    have ht0_val : (p.times[0]'(by omega)).1 = 0 := by omega
    have ht1_val : (p.times[1]'(by omega)).1 = 1 := by omega
    let z := p.verts[1]'(by omega)
    have hv2 : p.verts[2]'(by omega) = y := by simpa [hlen2] using hvr
    have hadj0 := p.adj_step 0 (by omega)
    have hadj1 := p.adj_step 1 (by omega)
    rw [hv0] at hadj0
    rw [hv2] at hadj1
    obtain ⟨r₁, hr₁, h0_c⟩ := (h0 _ ht0_val x z).mp hadj0
    obtain ⟨r₂, hr₂, h1_c⟩ := (h1 _ ht1_val z y).mp hadj1
    have hr_eq : r₁ = r₂ := by
      rcases h0_c with ⟨_, hz1⟩ | ⟨_, hz1⟩ <;> rcases h1_c with ⟨hz2, _⟩ | ⟨hz2, _⟩ <;> omega
    subst hr_eq
    have hmem : E[r₁] ∈ E := List.getElem_mem hr₁
    rcases h0_c with ⟨hx_e, hz1⟩ | ⟨hx_e, hz1⟩ <;>
      rcases h1_c with ⟨hz2, hy_e⟩ | ⟨hz2, hy_e⟩
    · left; rw [hx_e, hy_e]; simpa only [Prod.mk.eta] using hmem
    · omega
    · omega
    · right; rw [hx_e, hy_e]; simpa only [Prod.mk.eta] using hmem
  · intro hedge
    let t0 := dirGFin n E 0 (by omega)
    let t1 := dirGFin n E 1 (by omega)
    rcases hedge with hxy_mem | hyx_mem
    · obtain ⟨r, hr, heq⟩ := List.mem_iff_getElem.mp hxy_mem
      have hz_mem : n + 2 * r ∈ (cliqueToDirGraph n E).vertices := by
        simp only [cliqueToDirGraph, rangeBin_eq, List.mem_range]; omega
      let z : {v // v ∈ (cliqueToDirGraph n E).vertices} := ⟨n + 2 * r, hz_mem⟩
      have hs0 : ((cliqueToDirGraph n E).toDirTemporalGraph.snapshot t0).Adj x z :=
        (h0 t0 rfl x z).mpr ⟨r, hr, Or.inl ⟨by rw [heq], rfl⟩⟩
      have hs1 : ((cliqueToDirGraph n E).toDirTemporalGraph.snapshot t1).Adj z y :=
        (h1 t1 rfl z y).mpr ⟨r, hr, Or.inl ⟨rfl, by rw [heq]⟩⟩
      exact ⟨(DirectedTemporalGraph.TemporalPath.single true t0 hs0).append
        (DirectedTemporalGraph.TemporalPath.single true t1 hs1)
        (fun _ _ ↦ by simp [timeRel_true, Fin.lt_def, t0, t1, dirGFin])⟩
    · obtain ⟨r, hr, heq⟩ := List.mem_iff_getElem.mp hyx_mem
      have hz_mem : n + 2 * r + 1 ∈ (cliqueToDirGraph n E).vertices := by
        simp only [cliqueToDirGraph, rangeBin_eq, List.mem_range]; omega
      let z : {v // v ∈ (cliqueToDirGraph n E).vertices} := ⟨n + 2 * r + 1, hz_mem⟩
      have hs0 : ((cliqueToDirGraph n E).toDirTemporalGraph.snapshot t0).Adj x z :=
        (h0 t0 rfl x z).mpr ⟨r, hr, Or.inr ⟨by rw [heq], rfl⟩⟩
      have hs1 : ((cliqueToDirGraph n E).toDirTemporalGraph.snapshot t1).Adj z y :=
        (h1 t1 rfl z y).mpr ⟨r, hr, Or.inr ⟨rfl, by rw [heq]⟩⟩
      exact ⟨(DirectedTemporalGraph.TemporalPath.single true t0 hs0).append
        (DirectedTemporalGraph.TemporalPath.single true t1 hs1)
        (fun _ _ ↦ by simp [timeRel_true, Fin.lt_def, t0, t1, dirGFin])⟩

/-- Full specification of `cliqueToDirOpenTCC`: preserves membership for both `strict = true` and
`strict = false`, outputs a proper directed temporal graph, and has `O(n + m)` vertices and arcs
(with `k ≤ n + 2`). -/
theorem cliqueToDirOpenTCC_spec (strict : Bool) (X : CliqueInstance) :
    (cliqueToDirOpenTCC X ∈ DirOpenTCC strict ↔ X ∈ Clique) ∧
      (cliqueToDirOpenTCC X).tgraph.toDirTemporalGraph.IsProper ∧
      totalGraphSize (cliqueToDirOpenTCC X).tgraph ≤
        X.graph.distinctVertices.length + 6 * (normEdges X.graph).length + 1 ∧
      (cliqueToDirOpenTCC X).k ≤ X.graph.distinctVertices.length + 2 ∧
      (∀ v ∈ (cliqueToDirOpenTCC X).tgraph.vertices,
        v < X.graph.distinctVertices.length + 2 * (normEdges X.graph).length + 1) ∧
      (cliqueToDirOpenTCC X).tgraph.snapshots.length ≤ 2 := by
  classical
  set n := X.graph.distinctVertices.length
  set E := normEdges X.graph
  have hE_valid : ∀ uv ∈ E, uv.1 < uv.2 ∧ uv.2 < n :=
    fun _ huv ↦ ⟨(mem_normEdges.mp huv).1, (mem_normEdges.mp huv).2.1⟩
  have hIf_eq : cliqueToDirOpenTCC X =
      if decide (X.m = 0) then trivialYesTCC
      else if decide (X.m = 1) then
        if decide (1 ≤ n) then trivialYesTCC else openNoTCC
      else if decide (X.m = 2) then
        if decide (1 ≤ E.length) then trivialYesTCC else openNoTCC
      else if decide (n < X.m) then openNoTCC
      else ⟨cliqueToDirGraph n E, X.m⟩ := rfl
  rw [hIf_eq]
  by_cases hm0 : X.m = 0
  · rw [ite_eq_left (by simp [hm0])]
    have hXm : X ∈ Clique := by
      rcases X with ⟨G, m⟩; dsimp at hm0; subst hm0; exact mem_Clique_zero G
    refine ⟨iff_of_true (trivialYesTCC_mem_DirOpenTCC strict) hXm,
      trivialYesTCC_isProper_dir, ?_, by simp [trivialYesTCC], by simp [trivialYesTCC],
      by simp [trivialYesTCC]⟩
    simp [totalGraphSize, totalSnapshotEdges, trivialYesTCC]
  · rw [ite_eq_right (by simp [hm0])]
    by_cases hm1 : X.m = 1
    · rw [ite_eq_left (by simp [hm1])]
      have hXm : X ∈ Clique ↔ 1 ≤ n := by
        rcases X with ⟨G, m⟩; dsimp [n] at hm1 ⊢; subst hm1; exact mem_Clique_one_iff G
      by_cases hn1 : 1 ≤ n
      · rw [ite_eq_left (by simp [hn1])]
        refine ⟨iff_of_true (trivialYesTCC_mem_DirOpenTCC strict) (hXm.mpr hn1),
          trivialYesTCC_isProper_dir, ?_, by simp [trivialYesTCC], by simp [trivialYesTCC],
          by simp [trivialYesTCC]⟩
        simp [totalGraphSize, totalSnapshotEdges, trivialYesTCC]
      · rw [ite_eq_right (by simp [hn1])]
        refine ⟨iff_of_false (openNoTCC_notMem_DirOpenTCC strict) (fun h ↦ hn1 (hXm.mp h)),
          openNoTCC_isProper_dir, ?_, by simp [openNoTCC], by simp [openNoTCC],
          by simp [openNoTCC]⟩
        simp [totalGraphSize, totalSnapshotEdges, openNoTCC]
    · rw [ite_eq_right (by simp [hm1])]
      by_cases hm2 : X.m = 2
      · rw [ite_eq_left (by simp [hm2])]
        have hXm : X ∈ Clique ↔ 1 ≤ E.length := by
          rcases X with ⟨G, m⟩; dsimp [E] at hm2 ⊢; subst hm2; exact mem_Clique_two_iff G
        by_cases he1 : 1 ≤ E.length
        · rw [ite_eq_left (by simp [he1])]
          refine ⟨iff_of_true (trivialYesTCC_mem_DirOpenTCC strict) (hXm.mpr he1),
            trivialYesTCC_isProper_dir, ?_, by simp [trivialYesTCC], by simp [trivialYesTCC],
            by simp [trivialYesTCC]⟩
          simp [totalGraphSize, totalSnapshotEdges, trivialYesTCC]
        · rw [ite_eq_right (by simp [he1])]
          refine ⟨iff_of_false (openNoTCC_notMem_DirOpenTCC strict) (fun h ↦ he1 (hXm.mp h)),
            openNoTCC_isProper_dir, ?_, by simp [openNoTCC], by simp [openNoTCC],
            by simp [openNoTCC]⟩
          simp [totalGraphSize, totalSnapshotEdges, openNoTCC]
      · rw [ite_eq_right (by simp [hm2])]
        by_cases hlt_n : n < X.m
        · rw [ite_eq_left (by simp [hlt_n])]
          refine ⟨iff_of_false (openNoTCC_notMem_DirOpenTCC strict) (notMem_Clique_of_lt hlt_n),
            openNoTCC_isProper_dir, ?_, by simp [openNoTCC], by simp [openNoTCC],
            by simp [openNoTCC]⟩
          simp [totalGraphSize, totalSnapshotEdges, openNoTCC]
        · rw [ite_eq_right (by simp [hlt_n])]
          have hm3 : 3 ≤ X.m := by omega
          have hprop := cliqueToDirGraph_isProper hE_valid
          refine ⟨?_, hprop, ?_, by dsimp; omega, ?_, by simp [cliqueToDirGraph]⟩
          · have hiff_s : (⟨cliqueToDirGraph n E, X.m⟩ : TCCInstance) ∈ DirOpenTCC strict ↔
                (⟨cliqueToDirGraph n E, X.m⟩ : TCCInstance) ∈ DirOpenTCC true := by
              cases strict
              · simp only [mem_DirOpenTCC_iff,
                  DirectedTemporalGraph.isOpenTCC_false_iff_true_of_isProper hprop]
              · rfl
            rw [hiff_s, mem_Clique_iff_normEdges]
            constructor
            · rintro ⟨K, hkK, hopen⟩
              rw [DirectedTemporalGraph.isOpenTCC_iff_isBidirectionalClique,
                Digraph.isBidirectionalClique_iff] at hopen
              simp_rw [DirectedTemporalGraph.reachabilityDigraph_adj] at hopen
              have hall_lt : ∀ u ∈ K, u.1 < n := by
                intro u huK
                by_contra hge
                have hkK' : X.m ≤ K.card := hkK
                obtain ⟨x, hxK, y, hyK, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
                obtain ⟨v, hvK, huv⟩ : ∃ v ∈ K, u ≠ v :=
                  if hux : u = x then ⟨y, hyK, hux ▸ hxy⟩ else ⟨x, hxK, hux⟩
                have hbi := hopen huK hvK huv
                exact cliqueToDirGraph_not_bidir_aux hE_valid (Nat.le_of_not_lt hge) huv
                  hbi.1 hbi.2
              obtain ⟨D, hDK, hDcard⟩ := Finset.exists_subset_card_eq hkK
              have hinjD : Set.InjOn Subtype.val
                  (D : Set {v // v ∈ (cliqueToDirGraph n E).vertices}) :=
                fun _ _ _ _ h ↦ Subtype.ext h
              refine ⟨D.image Subtype.val, by rw [Finset.card_image_of_injOn hinjD, hDcard],
                fun a ha ↦ ?_, fun a ha b hb hab ↦ ?_⟩
              · obtain ⟨u, huD, rfl⟩ := Finset.mem_image.mp ha
                exact hall_lt u (hDK huD)
              · obtain ⟨u, huD, rfl⟩ := Finset.mem_image.mp ha
                obtain ⟨v, hvD, rfl⟩ := Finset.mem_image.mp hb
                have huv : u ≠ v := fun h ↦ (ne_of_lt hab) (congrArg Subtype.val h)
                have hr := (hopen (hDK huD) (hDK hvD) huv).1
                rcases (cliqueToDirGraph_orig_reaches_iff hE_valid
                  (hall_lt u (hDK huD)) (hall_lt v (hDK hvD)) huv).mp hr with h1 | h2
                · exact h1
                · have := (hE_valid _ h2).1; omega
            · rintro ⟨C, hCcard, hClt, hCedge⟩
              have hmemV : ∀ i ∈ C, i ∈ (cliqueToDirGraph n E).vertices := by
                intro i hi
                simp only [cliqueToDirGraph, rangeBin_eq, List.mem_range]
                have := hClt i hi; omega
              let fC : ℕ → {v // v ∈ (cliqueToDirGraph n E).vertices} :=
                fun i ↦ if hi : i ∈ C then ⟨i, hmemV i hi⟩ else ⟨0, by
                  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
                  simp only [cliqueToDirGraph, rangeBin_eq, List.mem_range]
                  have := hClt x hx; omega⟩
              have hinjC : Set.InjOn fC (C : Set ℕ) := by
                intro a ha b hb hab
                have ha' : (fC a).1 = a := by simp [fC, Finset.mem_coe.mp ha]
                have hb' : (fC b).1 = b := by simp [fC, Finset.mem_coe.mp hb]
                rw [← ha', ← hb', hab]
              let K := C.image fC
              have hKcard : K.card = X.m := by rw [Finset.card_image_of_injOn hinjC, hCcard]
              refine ⟨K, hKcard.symm.le, ?_⟩
              rw [DirectedTemporalGraph.isOpenTCC_iff_isBidirectionalClique,
                Digraph.isBidirectionalClique_iff]
              simp_rw [DirectedTemporalGraph.reachabilityDigraph_adj]
              intro u hu v hv huv
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
              have hui : (fC i).1 = i := by simp [fC, hi]
              have hvj : (fC j).1 = j := by simp [fC, hj]
              have hij_ne : i ≠ j := fun h ↦ huv (by subst h; rfl)
              have hor : ((fC i).1, (fC j).1) ∈ E ∨ ((fC j).1, (fC i).1) ∈ E := by
                rw [hui, hvj]
                rcases lt_or_gt_of_ne hij_ne with hlt | hgt
                · exact Or.inl (hCedge i hi j hj hlt)
                · exact Or.inr (hCedge j hj i hi hgt)
              exact ⟨(cliqueToDirGraph_orig_reaches_iff hE_valid
                  (by rw [hui]; exact hClt i hi) (by rw [hvj]; exact hClt j hj) huv).mpr hor,
                (cliqueToDirGraph_orig_reaches_iff hE_valid
                  (by rw [hvj]; exact hClt j hj) (by rw [hui]; exact hClt i hi) huv.symm).mpr
                  hor.symm⟩
          · unfold totalGraphSize totalSnapshotEdges cliqueToDirGraph
            simp only [rangeBin_eq, List.length_range, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, add_zero, List.length_flatMap]
            have h2m : ∀ f : ℕ → List (ℕ × ℕ), (∀ r, (f r).length = 2) →
                ((List.range E.length).map (fun r ↦ (f r).length)).sum = 2 * E.length := by
              intro f hf
              simp [hf, mul_comm]
            rw [h2m _ (fun _ ↦ rfl), h2m _ (fun _ ↦ rfl)]
            omega
          · intro v hv
            simp only [cliqueToDirGraph, rangeBin_eq, List.mem_range] at hv
            omega

/-! ### Bit-Length and Arc-Addition Parameter Bounds on Output Instances -/

theorem dirTaa_le_sq_vertices (strict : Bool) (𝒢 : TemporalGraphData) :
    𝒢.dirTaa strict ≤ 𝒢.vertices.length * 𝒢.vertices.length := by
  classical
  let G := 𝒢.toDirTemporalGraph.reachabilityDigraph strict
  let M₀ : Finset ({v // v ∈ 𝒢.vertices} × {v // v ∈ 𝒢.vertices}) :=
    Finset.univ.filter fun p ↦ ¬G.Adj p.1 p.2
  have hM₀_set : (M₀ : Set _) =
      {p : {v // v ∈ 𝒢.vertices} × {v // v ∈ 𝒢.vertices} | ¬G.Adj p.1 p.2} := by
    ext p; simp [M₀]
  have hle := Digraph.transitivityArcAddDist_le_card (hM₀_set ▸ Digraph.isArcAdditionSet_compl G)
  have hcardV : Fintype.card {v // v ∈ 𝒢.vertices} ≤ 𝒢.vertices.length :=
    (Fintype.card_of_subtype 𝒢.vertices.toFinset (fun _ ↦ List.mem_toFinset)).trans_le
      𝒢.vertices.toFinset_card_le
  calc 𝒢.dirTaa strict
      ≤ M₀.card := hle
    _ ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = Fintype.card {v // v ∈ 𝒢.vertices} * Fintype.card {v // v ∈ 𝒢.vertices} := by
        rw [Finset.card_univ, Fintype.card_prod]
    _ ≤ 𝒢.vertices.length * 𝒢.vertices.length := Nat.mul_le_mul hcardV hcardV

theorem taa_le_sq_vertices (strict : Bool) (𝒢 : TemporalGraphData) :
    𝒢.taa strict ≤ 𝒢.vertices.length * 𝒢.vertices.length := by
  rw [TemporalGraphData.taa_eq_dirTaa_symmetrizeSnapshots]
  exact dirTaa_le_sq_vertices strict 𝒢.symmetrizeSnapshots

theorem encList_length_le_of_elem_le {α : Type} (enc : α ↪ List Bool) {l : List α}
    {B : ℕ} (h : ∀ x ∈ l, (enc x).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 2) := by
  induction l with
  | nil => simp
  | cons a s ih =>
    have ha := h a List.mem_cons_self
    have hs := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    rw [List.length_cons, Nat.succ_mul]
    have hcons : (encList enc (a :: s)).length ≤ 2 * (enc a).length + 2 + (encList enc s).length :=
      by enc_len
    omega

theorem encNat_length_le_val (n : ℕ) : (encNat n).length ≤ n := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr n.lt_two_pow_self

theorem encTCCInstance_length_le (I : TCCInstance) :
    (encTCCInstance I).length ≤
      8 * ((encList encNat I.tgraph.vertices).length +
        (encList (encList (encPair encNat encNat)) I.tgraph.snapshots).length +
        (encNat I.k).length + 4) := by
  rcases I with ⟨⟨V, S⟩, k⟩
  rw [encTCCInstance_apply]
  dsimp only [encTCCInstanceFields]
  have htg : (encTemporalGraphData ⟨V, S⟩).length ≤
      2 * (encList encNat V).length +
        2 * (encList (encList (encPair encNat encNat)) S).length + 2 := by
    rw [encTemporalGraphData_apply]
    dsimp only [encTemporalGraphDataFields]
    enc_len
  have hpair : (encPair encTemporalGraphData encNat (⟨V, S⟩, k)).length ≤
      2 * (encTemporalGraphData ⟨V, S⟩).length + 2 * (encNat k).length + 2 := by
    enc_len
  omega

private theorem dir_enc_poly_helper {Lt lv ls lk N : ℕ}
    (htot : Lt ≤ 8 * (lv + ls + lk + 4))
    (hv : lv ≤ N * (2 * N + 2))
    (hs : ls ≤ 2 * (2 * (N * (6 * N + 6)) + 2))
    (hk : lk ≤ N) :
    Lt ≤ 256 * (N + 1) ^ 2 := by
  nlinarith

private theorem mul_le_helper_es {a N : ℕ} (ha : a ≤ N) :
    a * (2 * (3 * N + 2) + 2) ≤ N * (6 * N + 6) := by
  nlinarith

theorem encTCCInstance_cliqueToDirOpenTCC_length_le (X : CliqueInstance) :
    let N := X.graph.distinctVertices.length + 6 * (normEdges X.graph).length + 2
    (encTCCInstance (cliqueToDirOpenTCC X)).length ≤ 256 * (N + 1) ^ 2 := by
  intro N
  have hspec := cliqueToDirOpenTCC_spec true X
  set I := cliqueToDirOpenTCC X
  have hV_len : I.tgraph.vertices.length ≤ N := by
    have h1 := hspec.2.2.1; unfold totalGraphSize at h1
    change _ ≤ X.graph.distinctVertices.length + 6 * (normEdges X.graph).length + 2
    omega
  have hV_elem : ∀ v ∈ I.tgraph.vertices, (encNat v).length ≤ N := fun v hv ↦
    (encNat_length_le_val v).trans (by
      have := hspec.2.2.2.2.1 v hv
      change _ ≤ X.graph.distinctVertices.length + 6 * (normEdges X.graph).length + 2
      omega)
  have hencV : (encList encNat I.tgraph.vertices).length ≤ N * (2 * N + 2) :=
    (encList_length_le_of_elem_le encNat hV_elem).trans (Nat.mul_le_mul_right _ hV_len)
  have hS_elem : ∀ es ∈ I.tgraph.snapshots,
      (encList (encPair encNat encNat) es).length ≤ N * (6 * N + 6) := by
    intro es hes
    have hes_len : es.length ≤ N := by
      have htot := hspec.2.2.1
      unfold totalGraphSize totalSnapshotEdges at htot
      have hle_sum : es.length ≤ (I.tgraph.snapshots.map List.length).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨es, hes, rfl⟩)
      change _ ≤ X.graph.distinctVertices.length + 6 * (normEdges X.graph).length + 2
      omega
    have hp_bound : ∀ p ∈ es, (encPair encNat encNat p).length ≤ 3 * N + 2 := by
      rintro ⟨pa, pb⟩ hp
      have hp_lt : pa ≤ X.graph.distinctVertices.length + 6 * (normEdges X.graph).length + 2 ∧
          pb ≤ X.graph.distinctVertices.length + 6 * (normEdges X.graph).length + 2 := by
        dsimp only [I, cliqueToDirOpenTCC] at hes
        split_ifs at hes
        all_goals try (exfalso; simp [trivialYesTCC, openNoTCC] at hes; done)
        simp only [cliqueToDirGraph, rangeBin_eq, List.mem_cons, List.not_mem_nil, or_false] at hes
        rcases hes with rfl | rfl <;>
        · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
            or_false, Prod.mk.injEq] at hp
          obtain ⟨r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hp <;>
          · rw [List.getD_eq_getElem _ _ hr]
            have hmemE := mem_normEdges.mp (List.getElem_mem hr)
            omega
      have h1 : (encNat pa).length ≤ N := (encNat_length_le_val pa).trans hp_lt.1
      have h2 : (encNat pb).length ≤ N := (encNat_length_le_val pb).trans hp_lt.2
      enc_len
    exact (encList_length_le_of_elem_le (encPair encNat encNat) hp_bound).trans
      (mul_le_helper_es hes_len)
  have hencS : (encList (encList (encPair encNat encNat)) I.tgraph.snapshots).length ≤
      2 * (2 * (N * (6 * N + 6)) + 2) :=
    (encList_length_le_of_elem_le _ hS_elem).trans (Nat.mul_le_mul_right _ hspec.2.2.2.2.2)
  have hencK : (encNat I.k).length ≤ N :=
    (encNat_length_le_val I.k).trans (by
      have := hspec.2.2.2.1
      change _ ≤ X.graph.distinctVertices.length + 6 * (normEdges X.graph).length + 2
      omega)
  exact dir_enc_poly_helper (encTCCInstance_length_le I) hencV hencS hencK

end Papers.arxiv_2406_19514
