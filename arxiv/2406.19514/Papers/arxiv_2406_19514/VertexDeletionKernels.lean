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

public import CslibFrontier.Computability.Complexity.Parameterized.CrossComposition
public import CslibFrontier.Computability.Complexity.Problems.Clique
public import Papers.arxiv_2406_19514.CliqueCrossComp
public import Papers.arxiv_2406_19514.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Data.List.GetD
import Papers.arxiv_2406_19514.ModulatorSearch

/-!
# Kernelization Lower Bounds for `Open-TCC` (`arXiv:2406.19514`, §3.2)

Under standard Lean axioms, this module formalizes Section 3.2 of `arXiv:2406.19514`:
1. **Theorem (`Main-Transitivity.tex:697`)**: strict undirected `Open-TCC` parameterized by
   `vc + tvd true + k` admits no polynomial kernel/compression unless `NP ⊆ coNP/poly`.
2. **Claim (`\label{connectivity stuff}`, `Main-Transitivity.tex:862`)**: items (a)–(e) and
   properness/simplicity of the 5-snapshot gadget `dirGadgetGraph`.
3. **Theorem (`\label{no kernel directed}`, `Main-Transitivity.tex:728`)**: strict and non-strict
   directed `Open-TCC` parameterized by `vc + dirTvd strict + k` admit no polynomial
   kernel/compression unless `NP ⊆ coNP/poly`.
-/

public section

namespace Papers.arxiv_2406_19514

open PaperLib
open Cslib
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

private theorem temporalPath_pos_and_endpoints {V : Type*} {𝒢 : DirectedTemporalGraph V}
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
  have heq0 : p.verts[p.times.length]'(by omega) = p.verts[0]'(by omega) := by
    congr 1
  exact hne (hv0.symm.trans (heq0.symm.trans hvr))

/-! ### Helper Bound on `TemporalGraphData.vc` and Trivial No-Instance -/

theorem vc_le_of_vertexCover_list (𝒢 : TemporalGraphData) (C : List ℕ)
    (hCV : ∀ x ∈ C, x ∈ 𝒢.vertices)
    (hcov : ∀ u ∈ 𝒢.vertices, ∀ v ∈ 𝒢.vertices,
      𝒢.underlyingGraphObj.toSimpleGraph.Adj u v → u ∈ C ∨ v ∈ C) :
    𝒢.vc ≤ C.length := by
  have hmem : (⟨𝒢.underlyingGraphObj, C.toFinset.card⟩ : VertexCoverInstance) ∈ VertexCover := by
    rw [mem_VertexCover_iff]
    refine ⟨C.toFinset, fun v hv ↦ hCV v (List.mem_toFinset.mp hv),
      fun u hu v hv hadj ↦ ?_, rfl⟩
    simpa only [List.mem_toFinset] using hcov u hu v hv hadj
  exact (Graph.vertexCoverNum_le_of_mem_VertexCover hmem).trans C.toFinset_card_le

/-- Trivial constant no-instance of `Open-TCC` and `DirOpenTCC` (`1` vertex, target `k = 2`). -/
def trivialNoTCC : TCCInstance where
  tgraph := ⟨[0], []⟩
  k := 2

theorem trivialNoTCC_notMem_OpenTCC (strict : Bool) :
    trivialNoTCC ∉ OpenTCC strict := by
  rintro ⟨C, hk, _⟩
  have hcard : C.card ≤ 1 := by
    have : Fintype.card {v // v ∈ trivialNoTCC.tgraph.vertices} = 1 := by decide
    exact (Finset.card_le_univ C).trans_eq this
  have hk' : 2 ≤ C.card := hk
  omega

theorem trivialNoTCC_notMem_DirOpenTCC (strict : Bool) :
    trivialNoTCC ∉ DirOpenTCC strict := by
  rintro ⟨C, hk, _⟩
  have hcard : C.card ≤ 1 := by
    have : Fintype.card {v // v ∈ trivialNoTCC.tgraph.vertices} = 1 := by decide
    exact (Finset.card_le_univ C).trans_eq this
  have hk' : 2 ≤ C.card := hk
  omega

private theorem trivialNoTCC_params_le (strict : Bool) :
    trivialNoTCC.tgraph.vc + trivialNoTCC.tgraph.tvd strict + trivialNoTCC.k ≤ 4 ∧
      trivialNoTCC.tgraph.vc + trivialNoTCC.tgraph.dirTvd strict + trivialNoTCC.k ≤ 4 := by
  have hvc : trivialNoTCC.tgraph.vc ≤ 1 := by
    refine vc_le_of_vertexCover_list trivialNoTCC.tgraph [0] (by decide) ?_
    intro u _ v _ hadj
    rw [Graph.toSimpleGraph_adj] at hadj
    simp [trivialNoTCC] at hadj
  have hdir : trivialNoTCC.tgraph.dirTvd strict ≤ 1 :=
    (dirTvd_le_length_distinctVerts strict trivialNoTCC.tgraph).trans (by decide)
  have hundir : trivialNoTCC.tgraph.tvd strict ≤ 1 := by
    rw [TemporalGraphData.tvd_eq_dirTvd_symmetrizeSnapshots]
    exact (dirTvd_le_length_distinctVerts strict trivialNoTCC.tgraph.symmetrizeSnapshots).trans
      (by decide)
  have hk_eq : trivialNoTCC.k = 2 := rfl
  omega

/-! ### Theorem (`Main-Transitivity.tex:697`): Strict Undirected Kernelization Lower Bound -/

/-- Polynomial parameter transformation from `PartiteVCClique` to strict undirected `OpenTCC true`
(`Main-Transitivity.tex:708`). -/
def undirKernelRed (J : PartiteVCCliqueInstance) : TCCInstance :=
  if isValidPartiteVC J then ⟨⟨J.graph.vertices, [J.graph.edges]⟩, J.k⟩
  else trivialNoTCC

private theorem computableInPolyTime_undirKernelRed :
    ComputableInPolyTime undirKernelRed encPartiteVCCliqueInstance encTCCInstance := by
  unfold undirKernelRed
  have hbranch : ComputableInPolyTime
      (fun J : PartiteVCCliqueInstance ↦
        (⟨⟨J.graph.vertices, [J.graph.edges]⟩, J.k⟩ : TCCInstance))
      encPartiteVCCliqueInstance encTCCInstance := by
    have hV : ComputableInPolyTime (fun J : PartiteVCCliqueInstance ↦ J.graph.vertices)
        encPartiteVCCliqueInstance (encList encNat) := by fun_prop
    have hE : ComputableInPolyTime (fun J : PartiteVCCliqueInstance ↦ J.graph.edges)
        encPartiteVCCliqueInstance (encList (encPair encNat encNat)) := by fun_prop
    have hsnaps := cons' hE (const [])
    have htg := encTemporalGraphData_mk_polyTime hV hsnaps
    exact encTCCInstance_mk_polyTime htg (encPartiteVCCliqueInstance_k_polyTime id')
  exact computableInPolyTime_isValidPartiteVC.ite hbranch (const trivialNoTCC)

theorem oneSnap_reach_iff_adj (G : Graph) (u v : {v // v ∈ G.vertices}) (hne : u ≠ v) :
    ((⟨G.vertices, [G.edges]⟩ : TemporalGraphData).toTemporalGraph.reachabilityDigraph true).Adj
      u v ↔ G.induced.Adj u v := by
  rw [TemporalGraph.reachabilityDigraph_adj, undir_reaches_iff,
    DirectedTemporalGraph.reaches_iff]
  constructor
  · rintro ⟨p⟩
    obtain ⟨hpos, hv0, hvr⟩ := temporalPath_pos_and_endpoints hne p
    have hlen1 : p.times.length = 1 := by
      by_contra hgt1
      have h2 : 1 < p.times.length := by omega
      have hlt := p.timeRel_of_lt (i := 0) (j := 1) (by omega) h2
      simp only [timeRel_true, Fin.lt_def] at hlt
      have ht0 : (p.times[0]'(by omega)).1 < 1 := (p.times[0]'(by omega)).2
      have ht1 : (p.times[1]'h2).1 < 1 := (p.times[1]'h2).2
      omega
    have hv1 : p.verts[1]'(by have := p.length_verts; omega) = v := by simpa [hlen1] using hvr
    have hadj := p.adj_step 0 hpos
    rw [hv0, hv1] at hadj
    have ht0_eq : p.times[0]'hpos = ⟨0, by simp⟩ :=
      Fin.ext (by have : (p.times[0]'hpos).1 < 1 := (p.times[0]'hpos).2; dsimp; omega)
    rw [ht0_eq] at hadj
    exact hadj
  · intro hadj
    let t0 : Fin (⟨G.vertices,
      [G.edges]⟩ : TemporalGraphData).toTemporalGraph.toDirected.lifetime :=
      ⟨0, by simp⟩
    exact ⟨DirectedTemporalGraph.TemporalPath.single true t0 hadj⟩

theorem undirKernelRed_mem_iff (J : PartiteVCCliqueInstance) :
    J ∈ PartiteVCClique ↔ undirKernelRed J ∈ OpenTCC true := by
  unfold undirKernelRed
  by_cases hval : isValidPartiteVC J = true
  · simp only [hval, ↓reduceIte, mem_PartiteVCClique_iff, true_and]
    constructor
    · rintro ⟨C, hcl⟩
      rw [SimpleGraph.isNClique_iff] at hcl
      refine ⟨C, hcl.2.symm.le, ?_⟩
      rw [TemporalGraph.isOpenTCC_iff_isBidirectionalClique, Digraph.isBidirectionalClique_iff]
      intro u hu v hv huv
      exact ⟨(oneSnap_reach_iff_adj J.graph u v huv).mpr (hcl.1 hu hv huv),
        (oneSnap_reach_iff_adj J.graph v u huv.symm).mpr (hcl.1 hv hu huv.symm)⟩
    · rintro ⟨C, hkC, hopen⟩
      rw [TemporalGraph.isOpenTCC_iff_isBidirectionalClique,
        Digraph.isBidirectionalClique_iff] at hopen
      obtain ⟨D, hDC, hDcard⟩ := Finset.exists_subset_card_eq hkC
      refine ⟨D, ?_⟩
      rw [SimpleGraph.isNClique_iff]
      refine ⟨fun u hu v hv huv ↦ ?_, hDcard⟩
      exact (oneSnap_reach_iff_adj J.graph u v huv).mp (hopen (hDC hu) (hDC hv) huv).1
  · simp only [hval, Bool.false_eq_true, ↓reduceIte]
    have hnotJ : J ∉ PartiteVCClique := fun h ↦ hval h.1
    exact iff_of_false hnotJ (trivialNoTCC_notMem_OpenTCC true)

/-- Polynomial parameter reducibility of `PartiteVCClique` to strict undirected `OpenTCC true`
parameterized by `vc + tvd true + k`. -/
theorem polyParamReducible_PartiteVCClique_OpenTCC_strict :
    PolyParamReducible encPartiteVCCliqueInstance encTCCInstance partiteVCParam
      (fun I ↦ I.tgraph.vc + I.tgraph.tvd true + I.k) PartiteVCClique (OpenTCC true) := by
  refine ⟨undirKernelRed, fun m ↦ 2 * m + 4, by fun_prop,
    ⟨computableInPolyTime_undirKernelRed, undirKernelRed_mem_iff, fun J ↦ ?_⟩⟩
  unfold undirKernelRed
  by_cases hval : isValidPartiteVC J = true
  · simp only [hval, ↓reduceIte]
    set 𝒢 : TemporalGraphData := ⟨J.graph.vertices, [J.graph.edges]⟩
    have hcovJ : VertexCover.isCover J.graph (coverVerts J) = true :=
      (isValidPartiteVC_props hval).2
    have hcov_prop :=
      (VertexCover.isCover_eq_true_iff (G := J.graph) (C := coverVerts J)).mp hcovJ
    have hCV : ∀ x ∈ coverVerts J, x ∈ J.graph.vertices := fun x hx ↦
      Graph.mem_distinctVertices.mp ((coverVerts_sublist J).subset hx)
    have hvc_le : 𝒢.vc ≤ (coverVerts J).length := by
      refine vc_le_of_vertexCover_list 𝒢 (coverVerts J) hCV fun u hu v hv hadj ↦ ?_
      have hadjJ : J.graph.toSimpleGraph.Adj u v := by
        rw [Graph.toSimpleGraph_adj] at hadj ⊢
        simpa [𝒢] using hadj
      exact hcov_prop u hu v hv hadjJ
    have htvd_le : 𝒢.tvd true ≤ (coverVerts J).length := by
      let F : Finset {v // v ∈ 𝒢.vertices} :=
        (coverVerts J).toFinset.subtype (· ∈ 𝒢.vertices)
      have hmod : Digraph.IsTransitivityModulator (𝒢.toTemporalGraph.reachabilityDigraph true)
          (F : Set {v // v ∈ 𝒢.vertices}) := by
        rw [Digraph.isTransitivityModulator_iff]
        intro u v w hu hv _ huv hvw
        by_cases heq : u = v
        · subst heq; exact hvw
        · exfalso
          have hadj := (oneSnap_reach_iff_adj J.graph u v heq).mp huv
          rw [Graph.induced_adj] at hadj
          rcases hcov_prop u.1 u.2 v.1 v.2 hadj with huC | hvC
          · exact hu (by simp [F, huC])
          · exact hv (by simp [F, hvC])
      have hmap : F.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ (coverVerts J).toFinset := by
        intro x hx
        simp only [F, Finset.mem_map, Finset.mem_subtype] at hx
        obtain ⟨u, hu, rfl⟩ := hx; exact hu
      calc 𝒢.tvd true
          ≤ F.card := Digraph.transitivityVertexDeletionDist_le_card hmod
        _ = (F.map ⟨Subtype.val, Subtype.val_injective⟩).card := (Finset.card_map _).symm
        _ ≤ (coverVerts J).toFinset.card := Finset.card_le_card hmap
        _ ≤ (coverVerts J).length := (coverVerts J).toFinset_card_le
    rw [partiteVCParam_eq]
    omega
  · simp only [hval, Bool.false_eq_true, ↓reduceIte]
    have htriv := (trivialNoTCC_params_le true).1
    omega

/-- OR-cross-composition of `Clique` into strict undirected `OpenTCC true` parameterized by
`vc + tvd true + k`. -/
theorem orCrossComposes_Clique_OpenTCC_strict :
    ORCrossComposes encCliqueInstance Clique encTCCInstance
      (fun I ↦ I.tgraph.vc + I.tgraph.tvd true + I.k) (OpenTCC true) :=
  orCrossComposes_trans_polyParamReducible orCrossComposes_Clique_PartiteVCClique
    polyParamReducible_PartiteVCClique_OpenTCC_strict

/-- **Theorem (`Main-Transitivity.tex:697`, compression form)**:
strict undirected `Open-TCC` parameterized by `vc + tvd true + k` does not admit a polynomial
compression unless `NP ⊆ coNP/poly`. -/
theorem not_hasPolyCompression_openTCC_strict_vc_tvd_k {δ : Type} {encC : δ ↪ List Bool}
    (hNP : ¬ NP encC ⊆ coNPPoly encC) :
    ¬ HasPolyCompression encTCCInstance
      (fun I ↦ I.tgraph.vc + I.tgraph.tvd true + I.k) (OpenTCC true) :=
  fun hcomp ↦ hNP (NP_subset_coNPPoly_of_orCrossComposes Clique_npHard
    orCrossComposes_Clique_OpenTCC_strict hcomp encC)

/-- **Theorem (`Main-Transitivity.tex:697`)**:
strict undirected `Open-TCC` parameterized by `vc + tvd true + k` does not admit a polynomial
kernel unless `NP ⊆ coNP/poly`. -/
theorem not_hasPolyKernel_openTCC_strict_vc_tvd_k {δ : Type} {encC : δ ↪ List Bool}
    (hNP : ¬ NP encC ⊆ coNPPoly encC) :
    ¬ HasPolyKernel encTCCInstance
      (fun I ↦ I.tgraph.vc + I.tgraph.tvd true + I.k) (OpenTCC true) :=
  fun hkern ↦ not_hasPolyCompression_openTCC_strict_vc_tvd_k hNP hkern.hasPolyCompression

/-- Corollary under `PH ≠ Σ₃` (by Yap's theorem) for strict undirected `Open-TCC`. -/
theorem not_hasPolyKernel_openTCC_strict_vc_tvd_k_of_PH_ne_SigmaP_three {δ : Type}
    {encC : δ ↪ List Bool} (hPH : PH encC ≠ SigmaP 3 encC) :
    ¬ HasPolyKernel encTCCInstance
      (fun I ↦ I.tgraph.vc + I.tgraph.tvd true + I.k) (OpenTCC true) :=
  not_hasPolyKernel_of_orCrossComposes_of_PH_ne_SigmaP_three Clique_npHard
    orCrossComposes_Clique_OpenTCC_strict hPH

/-! ### Claim `\label{connectivity stuff}` & Theorem `\label{no kernel directed}`: Directed
`Open-TCC` Lower Bounds -/

private def dirSIdx (J : PartiteVCCliqueInstance) : List ℕ :=
  let V₀ := J.graph.distinctVertices
  (rangeBin V₀.length).filter fun i ↦ decide (V₀.getD i 0 ∈ coverVerts J)

private def dirWIdx (J : PartiteVCCliqueInstance) : List ℕ :=
  let V₀ := J.graph.distinctVertices
  (rangeBin V₀.length).filter fun i ↦ !decide (V₀.getD i 0 ∈ coverVerts J)

private def dirSemPairs (J : PartiteVCCliqueInstance) : List (ℕ × ℕ) :=
  let V₀ := J.graph.distinctVertices
  let S := dirSIdx J
  S.flatMap fun u ↦
    (S.filter fun v ↦ decide (u ≠ v) && J.graph.adjBool (V₀.getD u 0) (V₀.getD v 0)).map
      fun v ↦ (u, v)

/-- The 5-snapshot proper and simple directed temporal graph $\mathcal{G}'$ constructed in the proof
of Theorem `\label{no kernel directed}` (`Main-Transitivity.tex:789–813`):
* residue `0 mod 4`: original vertices `4 * i` (`i ∈ dirSIdx J` in `S`, `i ∈ dirWIdx J` in `V \ S`),
* residue `1 mod 4`: auxiliary vertices `in_v = 4 * v + 1` (`v ∈ dirSIdx J`),
* residue `2 mod 4`: Bhadra–Ferreira semaphore vertices `e_{u,v} = 4 * (u * n + v) + 2`
  (`(u, v) ∈ dirSemPairs J`). -/
def dirGadgetGraph (J : PartiteVCCliqueInstance) : TemporalGraphData :=
  let V₀ := J.graph.distinctVertices
  let n := V₀.length
  let S := dirSIdx J
  let W := dirWIdx J
  let sem := dirSemPairs J
  let origV := (rangeBin n).map (4 * ·)
  let inV := S.map fun v ↦ 4 * v + 1
  let semV := sem.map fun uv ↦ 4 * (uv.1 * n + uv.2) + 2
  let snap0 := S.flatMap fun v ↦
    (W.filter fun w ↦ J.graph.adjBool (V₀.getD v 0) (V₀.getD w 0)).map
      fun w ↦ (4 * w, 4 * v + 1)
  let snap1 := S.flatMap fun v ↦
    (W.filter fun w ↦ J.graph.adjBool (V₀.getD v 0) (V₀.getD w 0)).map
      fun w ↦ (4 * v, 4 * w)
  let snap2 := S.map fun v ↦ (4 * v + 1, 4 * v)
  let snap3 := sem.map fun uv ↦ (4 * uv.1, 4 * (uv.1 * n + uv.2) + 2)
  let snap4 := sem.map fun uv ↦ (4 * (uv.1 * n + uv.2) + 2, 4 * uv.2)
  ⟨(origV ++ inV) ++ semV, [snap0, snap1, snap2, snap3, snap4]⟩

/-- Predicate identifying vertices `v ∈ S` inside `dirGadgetGraph J`. -/
def IsGadgetSVert (J : PartiteVCCliqueInstance) (x : ℕ) : Prop :=
  x % 4 = 0 ∧ x / 4 ∈ dirSIdx J

/-- Predicate identifying vertices `w ∈ V \ S` inside `dirGadgetGraph J`. -/
def IsGadgetWVert (J : PartiteVCCliqueInstance) (x : ℕ) : Prop :=
  x % 4 = 0 ∧ x / 4 ∈ dirWIdx J

/-- Predicate identifying auxiliary vertices `in_v` (`v ∈ S`) inside `dirGadgetGraph J`. -/
def IsGadgetInVert (J : PartiteVCCliqueInstance) (x : ℕ) : Prop :=
  x % 4 = 1 ∧ x / 4 ∈ dirSIdx J

/-- Predicate identifying semaphore vertices `e_{u, v} ∈ V(\widetilde{G}) \ S` inside
`dirGadgetGraph J`. -/
def IsGadgetSemVert (J : PartiteVCCliqueInstance) (x : ℕ) : Prop :=
  x % 4 = 2 ∧ ∃ uv ∈ dirSemPairs J, x = 4 * (uv.1 * J.graph.distinctVertices.length + uv.2) + 2

private theorem mem_dirSIdx {J : PartiteVCCliqueInstance} {i : ℕ} :
    i ∈ dirSIdx J ↔ i < J.graph.distinctVertices.length ∧
      J.graph.distinctVertices.getD i 0 ∈ coverVerts J := by
  simp [dirSIdx, rangeBin_eq]

private theorem mem_dirWIdx {J : PartiteVCCliqueInstance} {i : ℕ} :
    i ∈ dirWIdx J ↔ i < J.graph.distinctVertices.length ∧
      J.graph.distinctVertices.getD i 0 ∉ coverVerts J := by
  simp [dirWIdx, rangeBin_eq]

private theorem dirSIdx_disjoint_dirWIdx (J : PartiteVCCliqueInstance) {i : ℕ}
    (hS : i ∈ dirSIdx J) (hW : i ∈ dirWIdx J) : False :=
  (mem_dirWIdx.mp hW).2 (mem_dirSIdx.mp hS).2

private theorem mem_dirSemPairs {J : PartiteVCCliqueInstance} {uv : ℕ × ℕ} :
    uv ∈ dirSemPairs J ↔
      uv.1 ∈ dirSIdx J ∧ uv.2 ∈ dirSIdx J ∧ uv.1 ≠ uv.2 ∧
        J.graph.adjBool (J.graph.distinctVertices.getD uv.1 0)
          (J.graph.distinctVertices.getD uv.2 0) = true := by
  rcases uv with ⟨u, v⟩
  simp only [dirSemPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨u', hu, v', ⟨hv, hne, hadj⟩, h1, h2⟩
    subst h1; subst h2
    exact ⟨hu, hv, hne, hadj⟩
  · rintro ⟨hu, hv, hne, hadj⟩
    exact ⟨u, hu, v, ⟨hv, hne, hadj⟩, rfl, rfl⟩

private theorem mem_dirGadgetGraph_vertices_iff (J : PartiteVCCliqueInstance) {x : ℕ} :
    x ∈ (dirGadgetGraph J).vertices ↔
      IsGadgetSVert J x ∨ IsGadgetWVert J x ∨ IsGadgetInVert J x ∨ IsGadgetSemVert J x := by
  unfold dirGadgetGraph IsGadgetSVert IsGadgetWVert IsGadgetInVert IsGadgetSemVert
  dsimp only
  simp only [List.mem_append, List.mem_map, rangeBin_eq, List.mem_range]
  constructor
  · rintro ((⟨i, hi, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨uv, huv, rfl⟩)
    · by_cases hcov : J.graph.distinctVertices.getD i 0 ∈ coverVerts J
      · exact Or.inl ⟨by omega,
          by rw [show (4 * i) / 4 = i by omega]; exact mem_dirSIdx.mpr ⟨hi, hcov⟩⟩
      · exact Or.inr (Or.inl ⟨by omega,
          by rw [show (4 * i) / 4 = i by omega]; exact mem_dirWIdx.mpr ⟨hi, hcov⟩⟩)
    · exact Or.inr (Or.inr (Or.inl
        ⟨by omega, by rw [show (4 * v + 1) / 4 = v by omega]; exact hv⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, uv, huv, rfl⟩))
  · rintro (⟨hm, hS⟩ | ⟨hm, hW⟩ | ⟨hm, hIn⟩ | ⟨_, uv, huv, rfl⟩)
    · exact Or.inl (Or.inl ⟨x / 4, (mem_dirSIdx.mp hS).1, by omega⟩)
    · exact Or.inl (Or.inl ⟨x / 4, (mem_dirWIdx.mp hW).1, by omega⟩)
    · exact Or.inl (Or.inr ⟨x / 4, hIn, by omega⟩)
    · exact Or.inr ⟨uv, huv, rfl⟩

private theorem isGadgetInVert_of_mod_one (J : PartiteVCCliqueInstance)
    (u : {v // v ∈ (dirGadgetGraph J).vertices}) (hm : u.1 % 4 = 1) :
    IsGadgetInVert J u.1 := by
  rcases (mem_dirGadgetGraph_vertices_iff J).mp u.2 with h | h | h | h
  · have := h.1; omega
  · have := h.1; omega
  · exact h
  · have := h.1; omega

private theorem dirGadget_lifetime (J : PartiteVCCliqueInstance) :
    (dirGadgetGraph J).toDirTemporalGraph.lifetime = 5 :=
  rfl

private def gFin (J : PartiteVCCliqueInstance) (k : ℕ) (hk : k < 5) :
    Fin (dirGadgetGraph J).toDirTemporalGraph.lifetime :=
  ⟨k, (dirGadget_lifetime J).symm ▸ hk⟩

private theorem dirGadget_snap_adj (J : PartiteVCCliqueInstance) :
    let V₀ := J.graph.distinctVertices
    let n := V₀.length
    (∀ (t : Fin (dirGadgetGraph J).toDirTemporalGraph.lifetime), t.1 = 0 → ∀ u v,
      ((dirGadgetGraph J).toDirTemporalGraph.snapshot t).Adj u v ↔
        ∃ vp ∈ dirSIdx J, ∃ wp ∈ dirWIdx J,
          J.graph.adjBool (V₀.getD vp 0) (V₀.getD wp 0) = true ∧
            u.1 = 4 * wp ∧ v.1 = 4 * vp + 1) ∧
    (∀ (t : Fin (dirGadgetGraph J).toDirTemporalGraph.lifetime), t.1 = 1 → ∀ u v,
      ((dirGadgetGraph J).toDirTemporalGraph.snapshot t).Adj u v ↔
        ∃ vp ∈ dirSIdx J, ∃ wp ∈ dirWIdx J,
          J.graph.adjBool (V₀.getD vp 0) (V₀.getD wp 0) = true ∧
            u.1 = 4 * vp ∧ v.1 = 4 * wp) ∧
    (∀ (t : Fin (dirGadgetGraph J).toDirTemporalGraph.lifetime), t.1 = 2 → ∀ u v,
      ((dirGadgetGraph J).toDirTemporalGraph.snapshot t).Adj u v ↔
        ∃ vp ∈ dirSIdx J, u.1 = 4 * vp + 1 ∧ v.1 = 4 * vp) ∧
    (∀ (t : Fin (dirGadgetGraph J).toDirTemporalGraph.lifetime), t.1 = 3 → ∀ u v,
      ((dirGadgetGraph J).toDirTemporalGraph.snapshot t).Adj u v ↔
        ∃ uv ∈ dirSemPairs J, u.1 = 4 * uv.1 ∧ v.1 = 4 * (uv.1 * n + uv.2) + 2) ∧
    (∀ (t : Fin (dirGadgetGraph J).toDirTemporalGraph.lifetime), t.1 = 4 → ∀ u v,
      ((dirGadgetGraph J).toDirTemporalGraph.snapshot t).Adj u v ↔
        ∃ uv ∈ dirSemPairs J, u.1 = 4 * (uv.1 * n + uv.2) + 2 ∧ v.1 = 4 * uv.2) := by
  refine ⟨fun t ht u v ↦ ?_, fun t ht u v ↦ ?_, fun t ht u v ↦ ?_, fun t ht u v ↦ ?_,
    fun t ht u v ↦ ?_⟩
  · change (u.1 ≠ v.1 ∧ (u.1, v.1) ∈ (dirGadgetGraph J).snapshots[t.1]) ↔ _
    simp only [ht, dirGadgetGraph, List.getElem_cons_zero, List.mem_flatMap, List.mem_map,
      List.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨_, vp, hvp, wp, ⟨hwp, hadj⟩, h1, h2⟩
      exact ⟨vp, hvp, wp, hwp, hadj, h1.symm, h2.symm⟩
    · rintro ⟨vp, hvp, wp, hwp, hadj, h1, h2⟩
      exact ⟨by omega, vp, hvp, wp, ⟨hwp, hadj⟩, h1.symm, h2.symm⟩
  · change (u.1 ≠ v.1 ∧ (u.1, v.1) ∈ (dirGadgetGraph J).snapshots[t.1]) ↔ _
    simp only [ht, dirGadgetGraph, List.getElem_cons_succ, List.getElem_cons_zero,
      List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨_, vp, hvp, wp, ⟨hwp, hadj⟩, h1, h2⟩
      exact ⟨vp, hvp, wp, hwp, hadj, h1.symm, h2.symm⟩
    · rintro ⟨vp, hvp, wp, hwp, hadj, h1, h2⟩
      have hne_vw : vp ≠ wp := fun h ↦ dirSIdx_disjoint_dirWIdx J hvp (h ▸ hwp)
      exact ⟨by omega, vp, hvp, wp, ⟨hwp, hadj⟩, h1.symm, h2.symm⟩
  · change (u.1 ≠ v.1 ∧ (u.1, v.1) ∈ (dirGadgetGraph J).snapshots[t.1]) ↔ _
    simp only [ht, dirGadgetGraph, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_map,
      Prod.mk.injEq]
    exact ⟨fun ⟨_, vp, hvp, h1, h2⟩ ↦ ⟨vp, hvp, h1.symm, h2.symm⟩,
      fun ⟨vp, hvp, h1, h2⟩ ↦ ⟨by omega, vp, hvp, h1.symm, h2.symm⟩⟩
  · change (u.1 ≠ v.1 ∧ (u.1, v.1) ∈ (dirGadgetGraph J).snapshots[t.1]) ↔ _
    simp only [ht, dirGadgetGraph, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_map,
      Prod.mk.injEq]
    exact ⟨fun ⟨_, uv, huv, h1, h2⟩ ↦ ⟨uv, huv, h1.symm, h2.symm⟩,
      fun ⟨uv, huv, h1, h2⟩ ↦ ⟨by omega, uv, huv, h1.symm, h2.symm⟩⟩
  · change (u.1 ≠ v.1 ∧ (u.1, v.1) ∈ (dirGadgetGraph J).snapshots[t.1]) ↔ _
    simp only [ht, dirGadgetGraph, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_map,
      Prod.mk.injEq]
    exact ⟨fun ⟨_, uv, huv, h1, h2⟩ ↦ ⟨uv, huv, h1.symm, h2.symm⟩,
      fun ⟨uv, huv, h1, h2⟩ ↦ ⟨by omega, uv, huv, h1.symm, h2.symm⟩⟩

/-- `(dirGadgetGraph J).toDirTemporalGraph` is proper (`Main-Transitivity.tex:798`). -/
theorem dirGadget_isProper (J : PartiteVCCliqueInstance) :
    (dirGadgetGraph J).toDirTemporalGraph.IsProper := by
  rw [DirectedTemporalGraph.isProper_iff]
  obtain ⟨h0, h1, h2, h3, h4⟩ := dirGadget_snap_adj J
  intro t x
  have ht : t.1 < 5 := t.2
  interval_cases h_t : t.1
  · by_cases hm : x.1 % 4 = 1
    · left; intro w hw; obtain ⟨_, _, _, _, _, hx, _⟩ := (h0 t h_t x w).mp hw; omega
    · right; intro u hu; obtain ⟨_, _, _, _, _, _, hx⟩ := (h0 t h_t u x).mp hu; omega
  · by_cases hS : x.1 / 4 ∈ dirSIdx J
    · right; intro u hu
      obtain ⟨_, _, wp, hwp, _, _, hx⟩ := (h1 t h_t u x).mp hu
      have hdiv : x.1 / 4 = wp := by omega
      exact dirSIdx_disjoint_dirWIdx J hS (hdiv ▸ hwp)
    · left; intro w hw
      obtain ⟨vp, hvp, _, _, _, hx, _⟩ := (h1 t h_t x w).mp hw
      have hdiv : x.1 / 4 = vp := by omega
      exact hS (hdiv ▸ hvp)
  · by_cases hm : x.1 % 4 = 0
    · left; intro w hw; obtain ⟨_, _, hx, _⟩ := (h2 t h_t x w).mp hw; omega
    · right; intro u hu; obtain ⟨_, _, _, hx⟩ := (h2 t h_t u x).mp hu; omega
  · by_cases hm : x.1 % 4 = 2
    · left; intro w hw; obtain ⟨_, _, hx, _⟩ := (h3 t h_t x w).mp hw; omega
    · right; intro u hu; obtain ⟨_, _, _, hx⟩ := (h3 t h_t u x).mp hu; omega
  · by_cases hm : x.1 % 4 = 0
    · left; intro w hw; obtain ⟨_, _, hx, _⟩ := (h4 t h_t x w).mp hw; omega
    · right; intro u hu; obtain ⟨_, _, _, hx⟩ := (h4 t h_t u x).mp hu; omega

/-- `(dirGadgetGraph J).toDirTemporalGraph` is simple: every arc appears in at most one snapshot
(`Main-Transitivity.tex:798`). -/
theorem dirGadget_isSimple (J : PartiteVCCliqueInstance) :
    (dirGadgetGraph J).toDirTemporalGraph.IsSimple := by
  rw [DirectedTemporalGraph.isSimple_iff]
  obtain ⟨h0, h1, h2, h3, h4⟩ := dirGadget_snap_adj J
  have mod_pair : ∀ (t : Fin (dirGadgetGraph J).toDirTemporalGraph.lifetime)
      {u v : {v // v ∈ (dirGadgetGraph J).vertices}},
      ((dirGadgetGraph J).toDirTemporalGraph.snapshot t).Adj u v →
      (u.1 % 4, v.1 % 4) =
        if t.1 = 0 then (0, 1)
        else if t.1 = 1 then (0, 0)
        else if t.1 = 2 then (1, 0)
        else if t.1 = 3 then (0, 2)
        else (2, 0) := by
    intro t u v hadj
    have ht : t.1 < 5 := t.2
    interval_cases h_t : t.1
    · obtain ⟨_, _, _, _, _, hu, hv⟩ := (h0 t h_t u v).mp hadj; ext <;> dsimp <;> omega
    · obtain ⟨_, _, _, _, _, hu, hv⟩ := (h1 t h_t u v).mp hadj; ext <;> dsimp <;> omega
    · obtain ⟨_, _, hu, hv⟩ := (h2 t h_t u v).mp hadj; ext <;> dsimp <;> omega
    · obtain ⟨_, _, hu, hv⟩ := (h3 t h_t u v).mp hadj; ext <;> dsimp <;> omega
    · obtain ⟨_, _, hu, hv⟩ := (h4 t h_t u v).mp hadj; ext <;> dsimp <;> omega
  intro t₁ t₂ u v ha₁ ha₂
  have heq := (mod_pair t₁ ha₁).symm.trans (mod_pair t₂ ha₂)
  clear ha₁ ha₂ h0 h1 h2 h3 h4 mod_pair
  have ht₁ : t₁.1 < 5 := t₁.2
  have ht₂ : t₂.1 < 5 := t₂.2
  apply Fin.ext
  interval_cases h_1 : t₁.1 <;> interval_cases h_2 : t₂.1 <;> simp_all

private theorem out_in_bounds_dirGadget (J : PartiteVCCliqueInstance) :
    let 𝒢 := (dirGadgetGraph J).toDirTemporalGraph
    (∀ (u : {v // v ∈ (dirGadgetGraph J).vertices}), IsGadgetSemVert J u.1 →
      ∀ t w, (𝒢.snapshot t).Adj u w → 3 < t.1) ∧
    (∀ (u : {v // v ∈ (dirGadgetGraph J).vertices}), IsGadgetInVert J u.1 →
      ∀ t w, (𝒢.snapshot t).Adj u w → 1 < t.1) ∧
    (∀ (u : {v // v ∈ (dirGadgetGraph J).vertices}), IsGadgetSVert J u.1 →
      ∀ t w, (𝒢.snapshot t).Adj u w → 0 < t.1) ∧
    (∀ (v : {v // v ∈ (dirGadgetGraph J).vertices}), IsGadgetInVert J v.1 →
      ∀ t u, (𝒢.snapshot t).Adj u v → t.1 ≤ 0) ∧
    (∀ (v : {v // v ∈ (dirGadgetGraph J).vertices}), IsGadgetWVert J v.1 →
      ∀ t u, (𝒢.snapshot t).Adj u v → t.1 ≤ 1) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := dirGadget_snap_adj J
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u hu t w hadj
    have hm := hu.1
    have ht : t.1 < 5 := t.2
    interval_cases h_t : t.1
    · obtain ⟨_, _, _, _, _, hx, _⟩ := (h0 t h_t u w).mp hadj; omega
    · obtain ⟨_, _, _, _, _, hx, _⟩ := (h1 t h_t u w).mp hadj; omega
    · obtain ⟨_, _, hx, _⟩ := (h2 t h_t u w).mp hadj; omega
    · obtain ⟨_, _, hx, _⟩ := (h3 t h_t u w).mp hadj; omega
    · omega
  · intro u hu t w hadj
    have hm := hu.1
    have ht : t.1 < 5 := t.2
    interval_cases h_t : t.1
    · obtain ⟨_, _, _, _, _, hx, _⟩ := (h0 t h_t u w).mp hadj; omega
    · obtain ⟨_, _, _, _, _, hx, _⟩ := (h1 t h_t u w).mp hadj; omega
    all_goals omega
  · intro u hu t w hadj
    have ht : t.1 < 5 := t.2
    interval_cases h_t : t.1
    · obtain ⟨_, _, wp, hwp, _, hx, _⟩ := (h0 t h_t u w).mp hadj
      have hdiv : u.1 / 4 = wp := by omega
      exact absurd (hdiv ▸ hwp) (fun hW ↦ dirSIdx_disjoint_dirWIdx J hu.2 hW)
    all_goals omega
  · intro v hv t u hadj
    have hm := hv.1
    have ht : t.1 < 5 := t.2
    interval_cases h_t : t.1
    · omega
    · obtain ⟨_, _, _, _, _, _, hx⟩ := (h1 t h_t u v).mp hadj; omega
    · obtain ⟨_, _, _, hx⟩ := (h2 t h_t u v).mp hadj; omega
    · obtain ⟨_, _, _, hx⟩ := (h3 t h_t u v).mp hadj; omega
    · obtain ⟨_, _, _, hx⟩ := (h4 t h_t u v).mp hadj; omega
  · intro v hv t u hadj
    have hm := hv.1
    have ht : t.1 < 5 := t.2
    interval_cases h_t : t.1
    · omega
    · omega
    · obtain ⟨vp, hvp, _, hx⟩ := (h2 t h_t u v).mp hadj
      have hdiv : v.1 / 4 = vp := by omega
      exact absurd (hdiv ▸ hvp) (fun hS ↦ dirSIdx_disjoint_dirWIdx J hS hv.2)
    · obtain ⟨_, _, _, hx⟩ := (h3 t h_t u v).mp hadj; omega
    · obtain ⟨uv, huv, _, hx⟩ := (h4 t h_t u v).mp hadj
      have hdiv : v.1 / 4 = uv.2 := by omega
      exact absurd (hdiv ▸ (mem_dirSemPairs.mp huv).2.1)
        (fun hS ↦ dirSIdx_disjoint_dirWIdx J hS hv.2)

/-- **Claim (`\label{connectivity stuff}` item (a), `Main-Transitivity.tex:864`)**:
no vertex of $V(\widetilde{\mathcal{G}}) \setminus S$ can reach any vertex of
$V' = (V \setminus S) \cup \{v_{\mathrm{in}} \mid v \in S\}$ in $\mathcal{G}'$. -/
theorem claim_connectivity_a (J : PartiteVCCliqueInstance) (strict : Bool)
    {u v : {v // v ∈ (dirGadgetGraph J).vertices}}
    (hu : IsGadgetSemVert J u.1) (hv : IsGadgetWVert J v.1 ∨ IsGadgetInVert J v.1) :
    ¬(dirGadgetGraph J).toDirTemporalGraph.Reaches strict u v := by
  obtain ⟨hout_sem, _, _, hin_in, hin_W⟩ := out_in_bounds_dirGadget J
  have hne : u ≠ v := by
    intro heq
    have hm1 := hu.1
    rcases hv with hW | hI
    · have hm2 := hW.1; rw [heq] at hm1; omega
    · have hm2 := hI.1; rw [heq] at hm1; omega
  refine DirectedTemporalGraph.not_reaches_of_out_gt_in hne 1
    (fun t w hw ↦ Nat.lt_trans (by omega : 1 < 3) (hout_sem u hu t w hw)) ?_
  intro t x hx
  rcases hv with hW | hI
  · exact hin_W v hW t x hx
  · exact (hin_in v hI t x hx).trans (Nat.zero_le 1)

/-- **Claim (`\label{connectivity stuff}` item (b), `Main-Transitivity.tex:865`)**:
no vertex of $\{v_{\mathrm{in}} \mid v \in S\}$ can reach any other vertex of
$\{v_{\mathrm{in}} \mid v \in S\}$ in $\mathcal{G}'$. -/
theorem claim_connectivity_b (J : PartiteVCCliqueInstance) (strict : Bool)
    {u v : {v // v ∈ (dirGadgetGraph J).vertices}}
    (hu : IsGadgetInVert J u.1) (hv : IsGadgetInVert J v.1) (hne : u ≠ v) :
    ¬(dirGadgetGraph J).toDirTemporalGraph.Reaches strict u v := by
  obtain ⟨_, hout_in, _, hin_in, _⟩ := out_in_bounds_dirGadget J
  exact DirectedTemporalGraph.not_reaches_of_out_gt_in hne 0
    (fun t w hw ↦ Nat.lt_trans Nat.zero_lt_one (hout_in u hu t w hw))
    (fun t x hx ↦ hin_in v hv t x hx)

/-- **Claim (`\label{connectivity stuff}` item (c), `Main-Transitivity.tex:866`)**:
no vertex of $\{v_{\mathrm{in}} \mid v \in S\}$ can reach any vertex of $V \setminus S$ in
$\mathcal{G}'$. -/
theorem claim_connectivity_c (J : PartiteVCCliqueInstance) (strict : Bool)
    {u v : {v // v ∈ (dirGadgetGraph J).vertices}}
    (hu : IsGadgetInVert J u.1) (hv : IsGadgetWVert J v.1) :
    ¬(dirGadgetGraph J).toDirTemporalGraph.Reaches strict u v := by
  obtain ⟨_, hout_in, _, _, hin_W⟩ := out_in_bounds_dirGadget J
  have hne : u ≠ v := fun h ↦ by have h1 := hu.1; have h2 := hv.1; rw [h] at h1; omega
  exact DirectedTemporalGraph.not_reaches_of_out_gt_in hne 1
    (fun t w hw ↦ hout_in u hu t w hw) (fun t x hx ↦ hin_W v hv t x hx)

/-- **Claim (`\label{connectivity stuff}` item (d), `Main-Transitivity.tex:867`)**:
no vertex of $S$ can reach any vertex of $\{v_{\mathrm{in}} \mid v \in S\}$ in $\mathcal{G}'$. -/
theorem claim_connectivity_d (J : PartiteVCCliqueInstance) (strict : Bool)
    {u v : {v // v ∈ (dirGadgetGraph J).vertices}}
    (hu : IsGadgetSVert J u.1) (hv : IsGadgetInVert J v.1) :
    ¬(dirGadgetGraph J).toDirTemporalGraph.Reaches strict u v := by
  obtain ⟨_, _, hout_S, hin_in, _⟩ := out_in_bounds_dirGadget J
  have hne : u ≠ v := fun h ↦ by have h1 := hu.1; have h2 := hv.1; rw [h] at h1; omega
  exact DirectedTemporalGraph.not_reaches_of_out_gt_in hne 0
    (fun t w hw ↦ hout_S u hu t w hw) (fun t x hx ↦ hin_in v hv t x hx)

/-- **Claim (`\label{connectivity stuff}` item (e), `Main-Transitivity.tex:867`)**:
no vertex of $V \setminus S$ can reach any other vertex of $V \setminus S$ in $\mathcal{G}'$. -/
theorem claim_connectivity_e (J : PartiteVCCliqueInstance) (strict : Bool)
    {u v : {v // v ∈ (dirGadgetGraph J).vertices}}
    (hu : IsGadgetWVert J u.1) (hv : IsGadgetWVert J v.1) (hne : u ≠ v) :
    ¬(dirGadgetGraph J).toDirTemporalGraph.Reaches strict u v := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := dirGadget_snap_adj J
  rw [DirectedTemporalGraph.reaches_iff]
  rintro ⟨p⟩
  obtain ⟨hpos, hv0, _⟩ := temporalPath_pos_and_endpoints hne p
  have hpv := p.length_verts
  let z := p.verts[1]'(by omega)
  have hadj0 := p.adj_step 0 hpos
  rw [hv0] at hadj0
  set t0 := p.times[0]'hpos
  have hz_in : IsGadgetInVert J z.1 := by
    have ht0 : t0.1 < 5 := t0.2
    interval_cases h_t : t0.1
    · obtain ⟨vp, hvp, _, _, _, _, hz⟩ := (h0 t0 h_t u z).mp hadj0
      exact ⟨by omega, by simpa [hz, show (4 * vp + 1) / 4 = vp by omega] using hvp⟩
    · obtain ⟨vp, hvp, _, _, _, hx, _⟩ := (h1 t0 h_t u z).mp hadj0
      have hdiv : u.1 / 4 = vp := by omega
      exact absurd (hdiv ▸ hvp) (fun hS ↦ dirSIdx_disjoint_dirWIdx J hS hu.2)
    · obtain ⟨_, _, hx, _⟩ := (h2 t0 h_t u z).mp hadj0
      have := hu.1; omega
    · obtain ⟨uv, huv, hx, _⟩ := (h3 t0 h_t u z).mp hadj0
      have hdiv : u.1 / 4 = uv.1 := by omega
      exact absurd (hdiv ▸ (mem_dirSemPairs.mp huv).1)
        (fun hS ↦ dirSIdx_disjoint_dirWIdx J hS hu.2)
    · obtain ⟨_, _, hx, _⟩ := (h4 t0 h_t u z).mp hadj0
      have := hu.1; omega
  have hne_d : p.verts.drop 1 ≠ [] := by
    intro hnil
    have hle : p.verts.length ≤ 1 := List.drop_eq_nil_iff.mp hnil
    omega
  let q : (dirGadgetGraph J).toDirTemporalGraph.TemporalPath strict z v :=
    { verts := p.verts.drop 1
      verts_ne_nil := hne_d
      head_eq := by
        rw [List.head_eq_getElem_zero hne_d, List.getElem_drop]
      getLast_eq := by
        rw [List.getLast_eq_getElem hne_d, List.getElem_drop]
        have hl := (List.getLast_eq_getElem p.verts_ne_nil).symm.trans p.getLast_eq
        refine Eq.trans ?_ hl
        congr 1; simp; omega
      times := p.times.drop 1
      length_verts := by simp; omega
      adj_step i hi := by
        have hi' : i < p.times.length - 1 := by simpa only [List.length_drop] using hi
        have ht_eq : (p.times.drop 1)[i]'hi = p.times[1 + i]'(by omega) := List.getElem_drop
        have hv1_eq : (p.verts.drop 1)[i]'(by simp; omega) =
            p.verts[1 + i]'(by have := p.length_verts; omega) := List.getElem_drop
        have hv2_eq : (p.verts.drop 1)[i + 1]'(by simp; omega) =
            p.verts[1 + i + 1]'(by have := p.length_verts; omega) := by
          rw [List.getElem_drop]; congr 1
        rw [ht_eq, hv1_eq, hv2_eq]
        exact p.adj_step (1 + i) (by omega)
      time_chain := p.time_chain.drop 1 }
  exact claim_connectivity_c J strict hz_in hv
    ((DirectedTemporalGraph.reaches_iff _ _ _ _).mpr ⟨q⟩)

private theorem semVert_reaches_at_most_target (J : PartiteVCCliqueInstance)
    {u y : {v // v ∈ (dirGadgetGraph J).vertices}}
    (hu : IsGadgetSemVert J u.1) (hy_ne : u ≠ y)
    (hr : (dirGadgetGraph J).toDirTemporalGraph.Reaches true u y) :
    ∃ uv ∈ dirSemPairs J,
      u.1 = 4 * (uv.1 * J.graph.distinctVertices.length + uv.2) + 2 ∧ y.1 = 4 * uv.2 := by
  obtain ⟨_, _, _, _, h4⟩ := dirGadget_snap_adj J
  obtain ⟨hout_sem, _, _, _, _⟩ := out_in_bounds_dirGadget J
  rw [DirectedTemporalGraph.reaches_iff] at hr
  obtain ⟨p⟩ := hr
  obtain ⟨hpos, hv0, hvr⟩ := temporalPath_pos_and_endpoints hy_ne p
  have hadj0 := p.adj_step 0 hpos
  rw [hv0] at hadj0
  have ht0_gt := hout_sem u hu (p.times[0]'hpos) _ hadj0
  have ht0_lt : (p.times[0]'hpos).1 < 5 := p.times[0].2
  have ht0_val4 : (p.times[0]'hpos).1 = 4 := by omega
  have hlen1 : p.times.length = 1 := by
    by_contra hgt1
    have hlt := p.timeRel_of_lt (i := 0) (j := 1) (by omega) (by omega)
    simp only [timeRel_true, Fin.lt_def, ht0_val4] at hlt
    have ht1_lt : (p.times[1]'(by omega)).1 < 5 := (p.times[1]'(by omega)).2
    omega
  have hv1 : p.verts[1]'(by have := p.length_verts; omega) = y := by simpa [hlen1] using hvr
  rw [hv1] at hadj0
  exact (h4 _ ht0_val4 u y).mp hadj0

private theorem sVert_reaches_sVert_adj (J : PartiteVCCliqueInstance)
    {u v : {v // v ∈ (dirGadgetGraph J).vertices}}
    (hu : IsGadgetSVert J u.1) (hv : IsGadgetSVert J v.1) (hne : u ≠ v)
    (hr : (dirGadgetGraph J).toDirTemporalGraph.Reaches true u v) :
    J.graph.adjBool (J.graph.distinctVertices.getD (u.1 / 4) 0)
      (J.graph.distinctVertices.getD (v.1 / 4) 0) = true := by
  obtain ⟨_, h1, h2, h3, h4⟩ := dirGadget_snap_adj J
  obtain ⟨_, _, hout_S, _, _⟩ := out_in_bounds_dirGadget J
  rw [DirectedTemporalGraph.reaches_iff] at hr
  obtain ⟨p⟩ := hr
  obtain ⟨hpos, hv0, hvr⟩ := temporalPath_pos_and_endpoints hne p
  have hpv := p.length_verts
  have hadj0 := p.adj_step 0 hpos
  rw [hv0] at hadj0
  have ht0_pos := hout_S u hu (p.times[0]'hpos) _ hadj0
  have ht0_lt : (p.times[0]'hpos).1 < 5 := (p.times[0]'hpos).2
  set z := p.verts[1]'(by omega)
  interval_cases ht0_val : (p.times[0]'hpos).1
  · obtain ⟨_, _, wp, hwp, _, _, hz_eq⟩ := (h1 _ ht0_val u z).mp hadj0
    by_cases hlen1 : p.times.length = 1
    · have hzv : z = v := by simpa [hlen1] using hvr
      rw [hzv] at hz_eq
      have hdiv : v.1 / 4 = wp := by omega
      exact absurd (hdiv ▸ hwp) (fun hW ↦ dirSIdx_disjoint_dirWIdx J hv.2 hW)
    · exfalso
      have hgt1 : 1 < p.times.length := by omega
      have hlt_t1 := p.timeRel_of_lt (i := 0) (j := 1) (by omega) hgt1
      simp only [timeRel_true, Fin.lt_def, ht0_val] at hlt_t1
      have hadj1 := p.adj_step 1 hgt1
      set t1 := p.times[1]'hgt1
      have ht1_lt : t1.1 < 5 := t1.2
      interval_cases ht1_val : t1.1
      · obtain ⟨_, _, hz1, _⟩ := (h2 t1 ht1_val z _).mp hadj1; omega
      · obtain ⟨uv, huv, hz1, _⟩ := (h3 t1 ht1_val z _).mp hadj1
        have hdiv : wp = uv.1 := by omega
        exact dirSIdx_disjoint_dirWIdx J (hdiv ▸ (mem_dirSemPairs.mp huv).1) hwp
      · obtain ⟨_, _, hz1, _⟩ := (h4 t1 ht1_val z _).mp hadj1; omega
  · obtain ⟨_, _, hu_eq, _⟩ := (h2 _ ht0_val u z).mp hadj0
    have := hu.1; omega
  · obtain ⟨uv, huv, hu_eq, hz_eq⟩ := (h3 _ ht0_val u z).mp hadj0
    by_cases hlen1 : p.times.length = 1
    · have hzv : z = v := by simpa [hlen1] using hvr
      rw [hzv] at hz_eq
      have := hv.1; omega
    · have hgt1 : 1 < p.times.length := by omega
      have hlt_t1 := p.timeRel_of_lt (i := 0) (j := 1) (by omega) hgt1
      simp only [timeRel_true, Fin.lt_def, ht0_val] at hlt_t1
      have ht1_lt : (p.times[1]'hgt1).1 < 5 := (p.times[1]'hgt1).2
      have ht1_val4 : (p.times[1]'hgt1).1 = 4 := by omega
      have hlen2 : p.times.length = 2 := by
        by_contra hgt2
        have hlt_t2 := p.timeRel_of_lt (i := 1) (j := 2) (by omega) (by omega)
        simp only [timeRel_true, Fin.lt_def, ht1_val4] at hlt_t2
        have ht2_lt : (p.times[2]'(by omega)).1 < 5 := (p.times[2]'(by omega)).2
        omega
      have hadj1 := p.adj_step 1 hgt1
      have hv2 : p.verts[2]'(by omega) = v := by simpa [hlen2] using hvr
      rw [hv2] at hadj1
      obtain ⟨uv', huv', hz_eq', hv_eq⟩ := (h4 _ ht1_val4 z v).mp hadj1
      set n := J.graph.distinctVertices.length
      have huv_prod : uv.1 * n + uv.2 = uv'.1 * n + uv'.2 := by omega
      have hv_lt : uv.2 < n := (mem_dirSIdx.mp (mem_dirSemPairs.mp huv).2.1).1
      have hv'_lt : uv'.2 < n := (mem_dirSIdx.mp (mem_dirSemPairs.mp huv').2.1).1
      have huv2_eq : uv.2 = uv'.2 := by
        have hm1 : (uv.1 * n + uv.2) % n = uv.2 := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv_lt]
        have hm2 : (uv'.1 * n + uv'.2) % n = uv'.2 := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv'_lt]
        rw [← hm1, huv_prod, hm2]
      have hu_div : u.1 / 4 = uv.1 := by omega
      have hv_div : v.1 / 4 = uv.2 := by omega
      rw [hu_div, hv_div]
      exact (mem_dirSemPairs.mp huv).2.2.2
  · obtain ⟨_, _, hu_eq, _⟩ := (h4 _ ht0_val u z).mp hadj0
    have := hu.1; omega

private theorem sVert_reaches_wVert_adj (J : PartiteVCCliqueInstance)
    {u w : {v // v ∈ (dirGadgetGraph J).vertices}}
    (hu : IsGadgetSVert J u.1) (hw : IsGadgetWVert J w.1)
    (hr : (dirGadgetGraph J).toDirTemporalGraph.Reaches true u w) :
    J.graph.adjBool (J.graph.distinctVertices.getD (u.1 / 4) 0)
      (J.graph.distinctVertices.getD (w.1 / 4) 0) = true := by
  obtain ⟨_, h1, _, _, _⟩ := dirGadget_snap_adj J
  obtain ⟨_, _, hout_S, _, hin_W⟩ := out_in_bounds_dirGadget J
  have hne : u ≠ w := fun h ↦ dirSIdx_disjoint_dirWIdx J hu.2 (h ▸ hw.2)
  rw [DirectedTemporalGraph.reaches_iff] at hr
  obtain ⟨p⟩ := hr
  obtain ⟨hpos, hv0, hvr⟩ := temporalPath_pos_and_endpoints hne p
  have hpv := p.length_verts
  have hadj0 := p.adj_step 0 hpos
  rw [hv0] at hadj0
  have ht0_pos := hout_S u hu (p.times[0]'hpos) _ hadj0
  let r := p.times.length - 1
  have hadjr := p.adj_step r (by omega)
  have hvr' : p.verts[r + 1]'(by omega) = w := by simpa [r, Nat.sub_add_cancel hpos] using hvr
  rw [hvr'] at hadjr
  have htr_le := hin_W w hw (p.times[r]'(by omega)) _ hadjr
  have hlen1 : p.times.length = 1 := by
    by_contra hgt1
    have hlt := p.timeRel_of_lt (i := 0) (j := r) (by omega) (by omega)
    simp only [timeRel_true, Fin.lt_def] at hlt
    omega
  have hr0_eq : p.times[0]'hpos = p.times[r]'(by omega) := by congr 1; omega
  have ht0_val1 : (p.times[0]'hpos).1 = 1 := by
    rw [hr0_eq] at ht0_pos; omega
  have hv1 : p.verts[1]'(by omega) = w := by simpa [hlen1] using hvr
  rw [hv1] at hadj0
  obtain ⟨vp, _, wp, _, hadj_G, hu_eq, hw_eq⟩ := (h1 _ ht0_val1 u w).mp hadj0
  have hu_div : u.1 / 4 = vp := by omega
  have hw_div : w.1 / 4 = wp := by omega
  rwa [hu_div, hw_div]

/-- Polynomial parameter transformation from `PartiteVCClique` to directed `DirOpenTCC` (for both
`strict = true` and `strict = false`). -/
def dirKernelRed (J : PartiteVCCliqueInstance) : TCCInstance :=
  if isValidPartiteVC J then ⟨dirGadgetGraph J, J.k⟩
  else trivialNoTCC

private theorem computableInPolyTime_dirGadgetGraph :
    ComputableInPolyTime dirGadgetGraph encPartiteVCCliqueInstance encTemporalGraphData := by
  have hG := encPartiteVCCliqueInstance_graph_polyTime id'
  have hV0 := Graph.computableInPolyTime_distinctVertices.comp hG
  have hn_un := (length_list encNat).comp hV0
  have hn_bin := unary_to_binary.comp hn_un
  have hcov := computableInPolyTime_coverVerts
  have hS : ComputableInPolyTime dirSIdx encPartiteVCCliqueInstance (encList encNat) := by
    unfold dirSIdx
    apply filterWithInput (computableInPolyTime_rangeBin.comp hn_un)
    have hJ1 := fst encPartiteVCCliqueInstance encNat
    have hi1 := snd encPartiteVCCliqueInstance encNat
    have hget := listGetD_binary (encA := encNat) 0 (hV0.comp hJ1) hi1
    exact decide_mem (hcov.comp hJ1) hget
  have hW : ComputableInPolyTime dirWIdx encPartiteVCCliqueInstance (encList encNat) := by
    unfold dirWIdx
    apply filterWithInput (computableInPolyTime_rangeBin.comp hn_un)
    have hJ1 := fst encPartiteVCCliqueInstance encNat
    have hi1 := snd encPartiteVCCliqueInstance encNat
    have hget := listGetD_binary (encA := encNat) 0 (hV0.comp hJ1) hi1
    exact bool_not.comp (decide_mem (hcov.comp hJ1) hget)
  have hsem : ComputableInPolyTime dirSemPairs encPartiteVCCliqueInstance
      (encList (encPair encNat encNat)) := by
    unfold dirSemPairs
    apply flatMapWithInput hS
    let enc1 := encPair encPartiteVCCliqueInstance encNat
    apply mapWithInput
    · apply filterWithInput (hS.comp (fst encPartiteVCCliqueInstance encNat))
      have hJ2 := (fst encPartiteVCCliqueInstance encNat).comp (fst enc1 encNat)
      have hu2 := (snd encPartiteVCCliqueInstance encNat).comp (fst enc1 encNat)
      have hv2 := snd enc1 encNat
      have hGu := listGetD_binary (encA := encNat) 0 (hV0.comp hJ2) hu2
      have hGv := listGetD_binary (encA := encNat) 0 (hV0.comp hJ2) hv2
      exact bool_and' (bool_not.comp (decide_eq' hu2 hv2))
        (Graph.computableInPolyTime_adjBool_comp (hG.comp hJ2) hGu hGv)
    · exact ((snd encPartiteVCCliqueInstance encNat).comp (fst enc1 encNat)).prod (snd enc1 encNat)
  have horigV : ComputableInPolyTime
      (fun J : PartiteVCCliqueInstance ↦ (rangeBin J.graph.distinctVertices.length).map (4 * ·))
      encPartiteVCCliqueInstance (encList encNat) :=
    mapWithInput (computableInPolyTime_rangeBin.comp hn_un)
      (binary_mul' (const 4) (snd encPartiteVCCliqueInstance encNat))
  have hinV : ComputableInPolyTime
      (fun J : PartiteVCCliqueInstance ↦ (dirSIdx J).map fun v ↦ 4 * v + 1)
      encPartiteVCCliqueInstance (encList encNat) :=
    mapWithInput hS
      (binary_add' (binary_mul' (const 4) (snd encPartiteVCCliqueInstance encNat)) (const 1))
  have hsemV : ComputableInPolyTime
      (fun J : PartiteVCCliqueInstance ↦
        (dirSemPairs J).map fun uv ↦ 4 * (uv.1 * J.graph.distinctVertices.length + uv.2) + 2)
      encPartiteVCCliqueInstance (encList encNat) := by
    apply mapWithInput hsem
    have hJP := fst encPartiteVCCliqueInstance (encPair encNat encNat)
    have huvP := snd encPartiteVCCliqueInstance (encPair encNat encNat)
    have hu := (fst encNat encNat).comp huvP
    have hv := (snd encNat encNat).comp huvP
    exact binary_add'
      (binary_mul' (const 4) (binary_add' (binary_mul' hu (hn_bin.comp hJP)) hv)) (const 2)
  have hverts := listAppend' (listAppend' horigV hinV) hsemV
  have hsnap0 : ComputableInPolyTime
      (fun J : PartiteVCCliqueInstance ↦
        (dirSIdx J).flatMap fun v ↦
          ((dirWIdx J).filter fun w ↦
              J.graph.adjBool (J.graph.distinctVertices.getD v 0)
                (J.graph.distinctVertices.getD w 0)).map
            fun w ↦ (4 * w, 4 * v + 1))
      encPartiteVCCliqueInstance (encList (encPair encNat encNat)) := by
    apply flatMapWithInput hS
    let enc1 := encPair encPartiteVCCliqueInstance encNat
    apply mapWithInput
    · apply filterWithInput (hW.comp (fst encPartiteVCCliqueInstance encNat))
      have hJ2 := (fst encPartiteVCCliqueInstance encNat).comp (fst enc1 encNat)
      have hv2 := (snd encPartiteVCCliqueInstance encNat).comp (fst enc1 encNat)
      have hw2 := snd enc1 encNat
      have hGv := listGetD_binary (encA := encNat) 0 (hV0.comp hJ2) hv2
      have hGw := listGetD_binary (encA := encNat) 0 (hV0.comp hJ2) hw2
      exact Graph.computableInPolyTime_adjBool_comp (hG.comp hJ2) hGv hGw
    · have hv2 := (snd encPartiteVCCliqueInstance encNat).comp (fst enc1 encNat)
      have hw2 := snd enc1 encNat
      exact (binary_mul' (const 4) hw2).prod (binary_add' (binary_mul' (const 4) hv2) (const 1))
  have hsnap1 : ComputableInPolyTime
      (fun J : PartiteVCCliqueInstance ↦
        (dirSIdx J).flatMap fun v ↦
          ((dirWIdx J).filter fun w ↦
              J.graph.adjBool (J.graph.distinctVertices.getD v 0)
                (J.graph.distinctVertices.getD w 0)).map
            fun w ↦ (4 * v, 4 * w))
      encPartiteVCCliqueInstance (encList (encPair encNat encNat)) := by
    apply flatMapWithInput hS
    let enc1 := encPair encPartiteVCCliqueInstance encNat
    apply mapWithInput
    · apply filterWithInput (hW.comp (fst encPartiteVCCliqueInstance encNat))
      have hJ2 := (fst encPartiteVCCliqueInstance encNat).comp (fst enc1 encNat)
      have hv2 := (snd encPartiteVCCliqueInstance encNat).comp (fst enc1 encNat)
      have hw2 := snd enc1 encNat
      have hGv := listGetD_binary (encA := encNat) 0 (hV0.comp hJ2) hv2
      have hGw := listGetD_binary (encA := encNat) 0 (hV0.comp hJ2) hw2
      exact Graph.computableInPolyTime_adjBool_comp (hG.comp hJ2) hGv hGw
    · have hv2 := (snd encPartiteVCCliqueInstance encNat).comp (fst enc1 encNat)
      have hw2 := snd enc1 encNat
      exact (binary_mul' (const 4) hv2).prod (binary_mul' (const 4) hw2)
  have hsnap2 : ComputableInPolyTime
      (fun J : PartiteVCCliqueInstance ↦ (dirSIdx J).map fun v ↦ (4 * v + 1, 4 * v))
      encPartiteVCCliqueInstance (encList (encPair encNat encNat)) := by
    apply mapWithInput hS
    have hv := snd encPartiteVCCliqueInstance encNat
    exact (binary_add' (binary_mul' (const 4) hv) (const 1)).prod (binary_mul' (const 4) hv)
  have hsnap3 : ComputableInPolyTime
      (fun J : PartiteVCCliqueInstance ↦
        (dirSemPairs J).map fun uv ↦
          (4 * uv.1, 4 * (uv.1 * J.graph.distinctVertices.length + uv.2) + 2))
      encPartiteVCCliqueInstance (encList (encPair encNat encNat)) := by
    apply mapWithInput hsem
    have hJP := fst encPartiteVCCliqueInstance (encPair encNat encNat)
    have huvP := snd encPartiteVCCliqueInstance (encPair encNat encNat)
    have hu := (fst encNat encNat).comp huvP
    have hv := (snd encNat encNat).comp huvP
    exact (binary_mul' (const 4) hu).prod
      (binary_add' (binary_mul' (const 4) (binary_add' (binary_mul' hu (hn_bin.comp hJP)) hv))
        (const 2))
  have hsnap4 : ComputableInPolyTime
      (fun J : PartiteVCCliqueInstance ↦
        (dirSemPairs J).map fun uv ↦
          (4 * (uv.1 * J.graph.distinctVertices.length + uv.2) + 2, 4 * uv.2))
      encPartiteVCCliqueInstance (encList (encPair encNat encNat)) := by
    apply mapWithInput hsem
    have hJP := fst encPartiteVCCliqueInstance (encPair encNat encNat)
    have huvP := snd encPartiteVCCliqueInstance (encPair encNat encNat)
    have hu := (fst encNat encNat).comp huvP
    have hv := (snd encNat encNat).comp huvP
    exact (binary_add' (binary_mul' (const 4) (binary_add' (binary_mul' hu (hn_bin.comp hJP)) hv))
        (const 2)).prod
      (binary_mul' (const 4) hv)
  have hsnaps := cons' hsnap0 (cons' hsnap1 (cons' hsnap2 (cons' hsnap3 (cons' hsnap4 (const [])))))
  convert encTemporalGraphData_mk_polyTime hverts hsnaps using 1
  funext _
  rfl

private theorem computableInPolyTime_dirKernelRed :
    ComputableInPolyTime dirKernelRed encPartiteVCCliqueInstance encTCCInstance := by
  unfold dirKernelRed
  have hbranch : ComputableInPolyTime
      (fun J : PartiteVCCliqueInstance ↦ (⟨dirGadgetGraph J, J.k⟩ : TCCInstance))
      encPartiteVCCliqueInstance encTCCInstance :=
    encTCCInstance_mk_polyTime computableInPolyTime_dirGadgetGraph
      (encPartiteVCCliqueInstance_k_polyTime id')
  exact computableInPolyTime_isValidPartiteVC.ite hbranch (const trivialNoTCC)

private theorem dirGadget_mem_DirOpenTCC_iff {J : PartiteVCCliqueInstance}
    (hval : isValidPartiteVC J = true) (strict : Bool) :
    (⟨dirGadgetGraph J, J.k⟩ : TCCInstance) ∈ DirOpenTCC strict ↔
      (⟨J.graph, J.k⟩ : CliqueInstance) ∈ Clique := by
  classical
  have hprop := dirGadget_isProper J
  have hiff_strict : (⟨dirGadgetGraph J, J.k⟩ : TCCInstance) ∈ DirOpenTCC strict ↔
      (⟨dirGadgetGraph J, J.k⟩ : TCCInstance) ∈ DirOpenTCC true := by
    cases strict
    · simp only [mem_DirOpenTCC_iff,
        DirectedTemporalGraph.isOpenTCC_false_iff_true_of_isProper hprop]
    · rfl
  rw [hiff_strict]
  obtain ⟨hk6, hcov_bool⟩ := isValidPartiteVC_props hval
  have hcov := (VertexCover.isCover_eq_true_iff (G := J.graph) (C := coverVerts J)).mp hcov_bool
  set V₀ := J.graph.distinctVertices
  set n := V₀.length
  have hndV₀ : V₀.Nodup := J.graph.nodup_distinctVertices
  obtain ⟨h0, h1, h2, h3, h4⟩ := dirGadget_snap_adj J
  constructor
  · rintro ⟨X, hkX, hopenX⟩
    dsimp only at hkX hopenX
    rw [DirectedTemporalGraph.isOpenTCC_iff_isBidirectionalClique,
      Digraph.isBidirectionalClique_iff] at hopenX
    simp_rw [DirectedTemporalGraph.reachabilityDigraph_adj] at hopenX
    have hno_sem : ∀ u ∈ X, ¬IsGadgetSemVert J u.1 := by
      intro u huX hsem
      have hX_le2 : X.card ≤ 2 := by
        obtain ⟨uv, huv, hu_eq⟩ := hsem.2
        have hv_mem : 4 * uv.2 ∈ (dirGadgetGraph J).vertices :=
          (mem_dirGadgetGraph_vertices_iff J).mpr
            (Or.inl ⟨by omega,
              by simpa [show (4 * uv.2) / 4 = uv.2 by omega] using (mem_dirSemPairs.mp huv).2.1⟩)
        let v_targ : {v // v ∈ (dirGadgetGraph J).vertices} := ⟨4 * uv.2, hv_mem⟩
        have hsub : X ⊆ {u, v_targ} := by
          intro y hyX
          by_cases huy : u = y
          · subst huy; simp
          · obtain ⟨uv', huv', hu_eq', hy_eq⟩ :=
              semVert_reaches_at_most_target J hsem huy (hopenX huX hyX huy).1
            have huv_prod : uv.1 * n + uv.2 = uv'.1 * n + uv'.2 := by
              dsimp only [V₀, n] at hu_eq hu_eq' ⊢; omega
            have hv_lt : uv.2 < n := (mem_dirSIdx.mp (mem_dirSemPairs.mp huv).2.1).1
            have hv'_lt : uv'.2 < n := (mem_dirSIdx.mp (mem_dirSemPairs.mp huv').2.1).1
            have hm1 : (uv.1 * n + uv.2) % n = uv.2 := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv_lt]
            have hm2 : (uv'.1 * n + uv'.2) % n = uv'.2 := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv'_lt]
            have huv2 : uv.2 = uv'.2 := by rw [← hm1, huv_prod, hm2]
            have hy_vtarg : y = v_targ := Subtype.ext (by dsimp [v_targ]; omega)
            simp [hy_vtarg]
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      omega
    let X_in := X.filter fun u ↦ IsGadgetInVert J u.1
    let X_W := X.filter fun u ↦ IsGadgetWVert J u.1
    let X_S := X.filter fun u ↦ IsGadgetSVert J u.1
    have hX_in_le : X_in.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      by_contra hne
      exact claim_connectivity_b J true (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        hne (hopenX (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hne).1
    have hX_W_le : X_W.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      by_contra hne
      exact claim_connectivity_e J true (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        hne (hopenX (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hne).1
    have hX_sub : X ⊆ (X_S ∪ X_W) ∪ X_in := by
      intro u hu
      rcases (mem_dirGadgetGraph_vertices_iff J).mp u.2 with hS | hW | hI | hSem
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hS⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hW⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hI⟩)
      · exact absurd hSem (hno_sem u hu)
    have hX_card_le : X.card ≤ X_S.card + X_W.card + X_in.card :=
      (Finset.card_le_card hX_sub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (by omega : 0 < X_S.card)
    have hs₀_S : IsGadgetSVert J s₀.1 := (Finset.mem_filter.mp hs₀).2
    have hX_in_empty : X_in = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      have hzI : IsGadgetInVert J z.1 := (Finset.mem_filter.mp hz).2
      have hne_sz : s₀ ≠ z := fun h ↦ by have h1 := hs₀_S.1; have h2 := hzI.1; rw [h] at h1; omega
      exact claim_connectivity_d J true hs₀_S hzI
        (hopenX (Finset.mem_filter.mp hs₀).1 (Finset.mem_filter.mp hz).1 hne_sz).1
    have hX_orig : ∀ u ∈ X, IsGadgetSVert J u.1 ∨ IsGadgetWVert J u.1 := by
      intro u hu
      rcases Finset.mem_union.mp (hX_sub hu) with hSW | hI
      · rcases Finset.mem_union.mp hSW with hS | hW
        · exact Or.inl (Finset.mem_filter.mp hS).2
        · exact Or.inr (Finset.mem_filter.mp hW).2
      · rw [hX_in_empty] at hI; exact absurd hI (Finset.notMem_empty u)
    obtain ⟨Y, hYX, hYcard⟩ := Finset.exists_subset_card_eq hkX
    let f_orig : {v // v ∈ (dirGadgetGraph J).vertices} → ℕ := fun u ↦ V₀.getD (u.1 / 4) 0
    have hinj_orig : Set.InjOn f_orig (Y : Set _) := by
      intro a ha b hb heq
      have haO := hX_orig a (hYX ha)
      have hbO := hX_orig b (hYX hb)
      have ha_lt : a.1 / 4 < n :=
        haO.elim (fun h ↦ (mem_dirSIdx.mp h.2).1) (fun h ↦ (mem_dirWIdx.mp h.2).1)
      have hb_lt : b.1 / 4 < n :=
        hbO.elim (fun h ↦ (mem_dirSIdx.mp h.2).1) (fun h ↦ (mem_dirWIdx.mp h.2).1)
      have ha_m : a.1 % 4 = 0 := haO.elim And.left And.left
      have hb_m : b.1 % 4 = 0 := hbO.elim And.left And.left
      dsimp only [f_orig] at heq
      rw [List.getD_eq_getElem _ _ ha_lt, List.getD_eq_getElem _ _ hb_lt] at heq
      have hdiv_eq := (hndV₀.getElem_inj_iff (hi := ha_lt) (hj := hb_lt)).mp heq
      exact Subtype.ext (by omega)
    rw [mem_Clique_iff]
    refine ⟨Y.image f_orig, fun z hz ↦ ?_, ?_⟩
    · obtain ⟨u, huY, rfl⟩ := Finset.mem_image.mp hz
      have huO := hX_orig u (hYX huY)
      have hu_lt : u.1 / 4 < n :=
        huO.elim (fun h ↦ (mem_dirSIdx.mp h.2).1) (fun h ↦ (mem_dirWIdx.mp h.2).1)
      dsimp only [f_orig]
      rw [List.getD_eq_getElem _ _ hu_lt]
      exact Graph.mem_distinctVertices.mp (List.getElem_mem hu_lt)
    · rw [SimpleGraph.isNClique_iff]
      refine ⟨fun x hx y hy hxy ↦ ?_, by rw [Finset.card_image_of_injOn hinj_orig, hYcard]⟩
      obtain ⟨u, huY, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hvY, rfl⟩ := Finset.mem_image.mp hy
      have huv : u ≠ v := fun h ↦ hxy (h ▸ rfl)
      have hreach := hopenX (hYX huY) (hYX hvY) huv
      rw [← Graph.adjBool_eq_true_iff]
      rcases hX_orig u (hYX huY) with huS | huW <;>
        rcases hX_orig v (hYX hvY) with hvS | hvW
      · exact sVert_reaches_sVert_adj J huS hvS huv hreach.1
      · exact sVert_reaches_wVert_adj J huS hvW hreach.1
      · rw [Graph.adjBool_eq_true_iff, J.graph.toSimpleGraph.adj_comm, ← Graph.adjBool_eq_true_iff]
        exact sVert_reaches_wVert_adj J hvS huW hreach.2
      · exact absurd hreach.1 (claim_connectivity_e J true huW hvW huv)
  · intro hcl
    rw [mem_Clique_iff] at hcl
    obtain ⟨C, hCV, hCcl⟩ := hcl
    rw [SimpleGraph.isNClique_iff] at hCcl
    rcases hCcl with ⟨hCadj, hCcard⟩
    let C_idx : Finset ℕ := C.image V₀.idxOf
    have hinjC : Set.InjOn V₀.idxOf (C : Set ℕ) := by
      intro a ha b hb hab
      exact (List.idxOf_inj (Graph.mem_distinctVertices.mpr (hCV a ha))).mp hab
    have hC_idx_lt : ∀ i ∈ C_idx, i < n := by
      intro i hi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      exact List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.mpr (hCV a ha))
    have hC_idx_adj : ∀ i ∈ C_idx, ∀ j ∈ C_idx, i ≠ j →
        J.graph.adjBool (V₀.getD i 0) (V₀.getD j 0) = true := by
      intro i hi j hj hij
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
      have haV := Graph.mem_distinctVertices.mpr (hCV a ha)
      have hbV := Graph.mem_distinctVertices.mpr (hCV b hb)
      have ha_lt := List.idxOf_lt_length_of_mem haV
      have hb_lt := List.idxOf_lt_length_of_mem hbV
      rw [List.getD_eq_getElem _ _ ha_lt, List.getD_eq_getElem _ _ hb_lt,
        List.getElem_idxOf ha_lt, List.getElem_idxOf hb_lt, Graph.adjBool_eq_true_iff]
      exact hCadj ha hb fun h ↦ hij (h ▸ rfl)
    have hg_mem : ∀ i ∈ C_idx, 4 * i ∈ (dirGadgetGraph J).vertices := by
      intro i hi
      rw [mem_dirGadgetGraph_vertices_iff]
      by_cases hcov_i : V₀.getD i 0 ∈ coverVerts J
      · exact Or.inl ⟨by omega,
          by rw [show (4 * i) / 4 = i by omega]; exact mem_dirSIdx.mpr ⟨hC_idx_lt i hi, hcov_i⟩⟩
      · exact Or.inr (Or.inl ⟨by omega,
          by rw [show (4 * i) / 4 = i by omega]; exact mem_dirWIdx.mpr ⟨hC_idx_lt i hi, hcov_i⟩⟩)
    dsimp only at hCcard
    let fK : ℕ → {v // v ∈ (dirGadgetGraph J).vertices} := fun i ↦
      if hi : i ∈ C_idx then ⟨4 * i, hg_mem i hi⟩
      else ⟨4 * 0, by
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp
          (by rw [Finset.card_image_of_injOn hinjC, hCcard]; omega : 0 < C_idx.card)
        have h0_lt : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (hC_idx_lt i₀ hi₀)
        rw [mem_dirGadgetGraph_vertices_iff]
        by_cases hc0 : V₀.getD 0 0 ∈ coverVerts J
        · exact Or.inl ⟨rfl, mem_dirSIdx.mpr ⟨h0_lt, hc0⟩⟩
        · exact Or.inr (Or.inl ⟨rfl, mem_dirWIdx.mpr ⟨h0_lt, hc0⟩⟩)⟩
    have hinjK : Set.InjOn fK (C_idx : Set ℕ) := by
      intro a ha b hb hab
      have ha' : (fK a).1 = 4 * a := by simp [fK, Finset.mem_coe.mp ha]
      have hb' : (fK b).1 = 4 * b := by simp [fK, Finset.mem_coe.mp hb]
      have h4 : 4 * a = 4 * b := ha' ▸ hb' ▸ congrArg Subtype.val hab
      omega
    let K : Finset {v // v ∈ (dirGadgetGraph J).vertices} := C_idx.image fK
    have hK_card : K.card = J.k := by
      rw [Finset.card_image_of_injOn hinjK, Finset.card_image_of_injOn hinjC, hCcard]
    refine ⟨K, hK_card.symm.le, ?_⟩
    rw [DirectedTemporalGraph.isOpenTCC_iff_isBidirectionalClique,
      Digraph.isBidirectionalClique_iff]
    simp_rw [DirectedTemporalGraph.reachabilityDigraph_adj]
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hfi : fK i = ⟨4 * i, hg_mem i hi⟩ := by simp [fK, hi]
    have hfj : fK j = ⟨4 * j, hg_mem j hj⟩ := by simp [fK, hj]
    rw [hfi, hfj] at hxy ⊢
    have hij : i ≠ j := fun h ↦ hxy (Subtype.ext (by dsimp; omega))
    have hadj_ij := hC_idx_adj i hi j hj hij
    have hadj_ji := hC_idx_adj j hj i hi hij.symm
    have hnot_both_W : ¬(i ∈ dirWIdx J ∧ j ∈ dirWIdx J) := by
      rintro ⟨hiW, hjW⟩
      have hi_lt := (mem_dirWIdx.mp hiW).1
      have hj_lt := (mem_dirWIdx.mp hjW).1
      have huV : V₀.getD i 0 ∈ J.graph.vertices := by
        rw [List.getD_eq_getElem _ _ hi_lt]
        exact Graph.mem_distinctVertices.mp (List.getElem_mem hi_lt)
      have hvV : V₀.getD j 0 ∈ J.graph.vertices := by
        rw [List.getD_eq_getElem _ _ hj_lt]
        exact Graph.mem_distinctVertices.mp (List.getElem_mem hj_lt)
      rcases hcov _ huV _ hvV ((Graph.adjBool_eq_true_iff _ _ _).mp hadj_ij) with h1 | h1
      · exact (mem_dirWIdx.mp hiW).2 h1
      · exact (mem_dirWIdx.mp hjW).2 h1
    have reach_pair : ∀ (a b : ℕ) (ha : a ∈ C_idx) (hb : b ∈ C_idx), a ≠ b →
        J.graph.adjBool (V₀.getD a 0) (V₀.getD b 0) = true →
        J.graph.adjBool (V₀.getD b 0) (V₀.getD a 0) = true →
        ¬(a ∈ dirWIdx J ∧ b ∈ dirWIdx J) →
        (dirGadgetGraph J).toDirTemporalGraph.Reaches true ⟨4 * a, hg_mem a ha⟩
          ⟨4 * b, hg_mem b hb⟩ := by
      intro a b ha hb hab hadj_ab hadj_ba hnotW
      rw [DirectedTemporalGraph.reaches_iff]
      by_cases haS : V₀.getD a 0 ∈ coverVerts J
      · have ha_idx : a ∈ dirSIdx J := mem_dirSIdx.mpr ⟨hC_idx_lt a ha, haS⟩
        by_cases hbS : V₀.getD b 0 ∈ coverVerts J
        · have hb_idx : b ∈ dirSIdx J := mem_dirSIdx.mpr ⟨hC_idx_lt b hb, hbS⟩
          have hsem_ab : (a, b) ∈ dirSemPairs J :=
            mem_dirSemPairs.mpr ⟨ha_idx, hb_idx, hab, hadj_ab⟩
          let e_val := 4 * (a * n + b) + 2
          have he_mem : e_val ∈ (dirGadgetGraph J).vertices :=
            (mem_dirGadgetGraph_vertices_iff J).mpr (Or.inr (Or.inr (Or.inr ⟨by omega,
              (a, b), hsem_ab, rfl⟩)))
          let ze : {v // v ∈ (dirGadgetGraph J).vertices} := ⟨e_val, he_mem⟩
          let t3 := gFin J 3 (by omega)
          let t4 := gFin J 4 (by omega)
          have hs3 : ((dirGadgetGraph J).toDirTemporalGraph.snapshot t3).Adj
              ⟨4 * a, hg_mem a ha⟩ ze :=
            (h3 t3 rfl _ _).mpr ⟨(a, b), hsem_ab, rfl, rfl⟩
          have hs4 : ((dirGadgetGraph J).toDirTemporalGraph.snapshot t4).Adj
              ze ⟨4 * b, hg_mem b hb⟩ :=
            (h4 t4 rfl _ _).mpr ⟨(a, b), hsem_ab, rfl, rfl⟩
          exact ⟨(DirectedTemporalGraph.TemporalPath.single true t3 hs3).append
            (DirectedTemporalGraph.TemporalPath.single true t4 hs4)
            (fun _ _ ↦ by simp [timeRel_true, t3, t4, gFin])⟩
        · have hb_idx : b ∈ dirWIdx J := mem_dirWIdx.mpr ⟨hC_idx_lt b hb, hbS⟩
          let t1 := gFin J 1 (by omega)
          have hs1 : ((dirGadgetGraph J).toDirTemporalGraph.snapshot t1).Adj
              ⟨4 * a, hg_mem a ha⟩ ⟨4 * b, hg_mem b hb⟩ :=
            (h1 t1 rfl _ _).mpr ⟨a, ha_idx, b, hb_idx, hadj_ab, rfl, rfl⟩
          exact ⟨DirectedTemporalGraph.TemporalPath.single true t1 hs1⟩
      · have ha_idx : a ∈ dirWIdx J := mem_dirWIdx.mpr ⟨hC_idx_lt a ha, haS⟩
        have hbS : V₀.getD b 0 ∈ coverVerts J := by
          by_contra hbW
          exact hnotW ⟨ha_idx, mem_dirWIdx.mpr ⟨hC_idx_lt b hb, hbW⟩⟩
        have hb_idx : b ∈ dirSIdx J := mem_dirSIdx.mpr ⟨hC_idx_lt b hb, hbS⟩
        have hin_mem : 4 * b + 1 ∈ (dirGadgetGraph J).vertices :=
          (mem_dirGadgetGraph_vertices_iff J).mpr
            (Or.inr (Or.inr (Or.inl ⟨by omega,
              by simpa [show (4 * b + 1) / 4 = b by omega] using hb_idx⟩)))
        let zin : {v // v ∈ (dirGadgetGraph J).vertices} := ⟨4 * b + 1, hin_mem⟩
        let t0 := gFin J 0 (by omega)
        let t2 := gFin J 2 (by omega)
        have hs0 : ((dirGadgetGraph J).toDirTemporalGraph.snapshot t0).Adj
            ⟨4 * a, hg_mem a ha⟩ zin :=
          (h0 t0 rfl _ _).mpr ⟨b, hb_idx, a, ha_idx, hadj_ba, rfl, rfl⟩
        have hs2 : ((dirGadgetGraph J).toDirTemporalGraph.snapshot t2).Adj
            zin ⟨4 * b, hg_mem b hb⟩ :=
          (h2 t2 rfl _ _).mpr ⟨b, hb_idx, rfl, rfl⟩
        exact ⟨(DirectedTemporalGraph.TemporalPath.single true t0 hs0).append
          (DirectedTemporalGraph.TemporalPath.single true t2 hs2)
          (fun _ _ ↦ by simp [timeRel_true, t0, t2, gFin])⟩
    exact ⟨reach_pair i j hi hj hij hadj_ij hadj_ji hnot_both_W,
      reach_pair j i hj hi hij.symm hadj_ji hadj_ij (fun ⟨h1, h2⟩ ↦ hnot_both_W ⟨h2, h1⟩)⟩

theorem dirKernelRed_mem_iff (strict : Bool) (J : PartiteVCCliqueInstance) :
    J ∈ PartiteVCClique ↔ dirKernelRed J ∈ DirOpenTCC strict := by
  unfold dirKernelRed
  by_cases hval : isValidPartiteVC J = true
  · simp only [hval, ↓reduceIte, mem_PartiteVCClique_iff, true_and]
    exact (dirGadget_mem_DirOpenTCC_iff hval strict).symm
  · simp only [hval, Bool.false_eq_true, ↓reduceIte]
    exact iff_of_false (fun h ↦ hval h.1) (trivialNoTCC_notMem_DirOpenTCC strict)

/-- Polynomial parameter reducibility of `PartiteVCClique` to directed `DirOpenTCC strict`
parameterized by `vc + dirTvd strict + k` (for both `strict = true` and `strict = false`). -/
theorem polyParamReducible_PartiteVCClique_DirOpenTCC (strict : Bool) :
    PolyParamReducible encPartiteVCCliqueInstance encTCCInstance partiteVCParam
      (fun I ↦ I.tgraph.vc + I.tgraph.dirTvd strict + I.k) PartiteVCClique (DirOpenTCC strict) := by
  refine ⟨dirKernelRed, fun m ↦ 4 * (m + 1) ^ 2 + m + 4, by fun_prop,
    ⟨computableInPolyTime_dirKernelRed, dirKernelRed_mem_iff strict, fun J ↦ ?_⟩⟩
  unfold dirKernelRed
  by_cases hval : isValidPartiteVC J = true
  · simp only [hval, ↓reduceIte]
    set V₀ := J.graph.distinctVertices
    set n := V₀.length
    have hndV₀ : V₀.Nodup := J.graph.nodup_distinctVertices
    set S := dirSIdx J
    set sem := dirSemPairs J
    let M_star : List ℕ :=
      (S.map (4 * ·) ++ S.map fun v ↦ 4 * v + 1) ++
        sem.map fun uv ↦ 4 * (uv.1 * n + uv.2) + 2
    have hM_verts : ∀ x ∈ M_star, x ∈ (dirGadgetGraph J).vertices := by
      intro x hx
      rw [mem_dirGadgetGraph_vertices_iff]
      simp only [M_star, List.mem_append, List.mem_map] at hx
      rcases hx with (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨uv, huv, rfl⟩
      · exact Or.inl ⟨by omega, by simpa [show (4 * v) / 4 = v by omega] using hv⟩
      · exact Or.inr (Or.inr (Or.inl
          ⟨by omega, by simpa [show (4 * v + 1) / 4 = v by omega] using hv⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, uv, huv, rfl⟩))
    have hnot_M_isW : ∀ (u : {v // v ∈ (dirGadgetGraph J).vertices}),
        u.1 ∉ M_star → IsGadgetWVert J u.1 := by
      intro u huM
      rcases (mem_dirGadgetGraph_vertices_iff J).mp u.2 with hS | hW | hI | hSem
      · exfalso; apply huM
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨u.1 / 4, hS.2, by have := hS.1; omega⟩))
      · exact hW
      · exfalso; apply huM
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨u.1 / 4, hI.2, by have := hI.1; omega⟩))
      · exfalso; apply huM
        obtain ⟨_, uv, huv, heq⟩ := hSem
        exact List.mem_append_right _ (List.mem_map.mpr ⟨uv, huv, heq.symm⟩)
    have not_dir_adj_both_W : ∀ (t : Fin (dirGadgetGraph J).toDirTemporalGraph.lifetime)
        (u v : {v // v ∈ (dirGadgetGraph J).vertices}),
        IsGadgetWVert J u.1 → IsGadgetWVert J v.1 →
        ¬((dirGadgetGraph J).toDirTemporalGraph.snapshot t).Adj u v := by
      obtain ⟨h0, h1, h2, h3, h4⟩ := dirGadget_snap_adj J
      intro t u v huW hvW hd
      have ht_lt : t.1 < 5 := t.2
      interval_cases h_t : t.1
      · obtain ⟨_, _, _, _, _, _, hv_eq⟩ := (h0 t h_t u v).mp hd; have := hvW.1; omega
      · obtain ⟨vp, hvp, _, _, _, hu_eq, _⟩ := (h1 t h_t u v).mp hd
        have hdiv : u.1 / 4 = vp := by omega
        exact dirSIdx_disjoint_dirWIdx J (hdiv ▸ hvp) huW.2
      · obtain ⟨_, _, hu_eq, _⟩ := (h2 t h_t u v).mp hd; have := huW.1; omega
      · obtain ⟨_, _, _, hv_eq⟩ := (h3 t h_t u v).mp hd; have := hvW.1; omega
      · obtain ⟨_, _, hu_eq, _⟩ := (h4 t h_t u v).mp hd; have := huW.1; omega
    have hvc_le : (dirGadgetGraph J).vc ≤ M_star.length := by
      refine vc_le_of_vertexCover_list (dirGadgetGraph J) M_star hM_verts fun a ha b hb hadj ↦ ?_
      by_contra hnone
      push Not at hnone
      have haW := hnot_M_isW ⟨a, ha⟩ hnone.1
      have hbW := hnot_M_isW ⟨b, hb⟩ hnone.2
      rw [Graph.toSimpleGraph_adj, TemporalGraphData.underlyingGraphObj_edges] at hadj
      simp only [List.mem_flatten] at hadj
      rcases hadj with ⟨hne, ⟨es, hes, hab⟩ | ⟨es, hes, hba⟩⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hes
        exact not_dir_adj_both_W ⟨i, hi⟩ ⟨a, ha⟩ ⟨b, hb⟩ haW hbW ⟨hne, hab⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hes
        exact not_dir_adj_both_W ⟨i, hi⟩ ⟨b, hb⟩ ⟨a, ha⟩ hbW haW ⟨hne.symm, hba⟩
    have htvd_le : (dirGadgetGraph J).dirTvd strict ≤ M_star.length := by
      let F : Finset {v // v ∈ (dirGadgetGraph J).vertices} :=
        M_star.toFinset.subtype (· ∈ (dirGadgetGraph J).vertices)
      have hmod : Digraph.IsTransitivityModulator
          ((dirGadgetGraph J).toDirTemporalGraph.reachabilityDigraph strict)
          (F : Set {v // v ∈ (dirGadgetGraph J).vertices}) := by
        rw [Digraph.isTransitivityModulator_iff]
        intro u v w hu hv _ huv hvw
        by_cases heq : u = v
        · subst heq; exact hvw
        · exfalso
          have huW := hnot_M_isW u (fun h ↦ hu (by simp [F, h]))
          have hvW := hnot_M_isW v (fun h ↦ hv (by simp [F, h]))
          exact claim_connectivity_e J strict huW hvW heq
            ((DirectedTemporalGraph.reachabilityDigraph_adj _ _ _ _).mp huv)
      have hmap : F.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ M_star.toFinset := by
        intro x hx
        simp only [F, Finset.mem_map, Finset.mem_subtype] at hx
        obtain ⟨u, hu, rfl⟩ := hx; exact hu
      calc (dirGadgetGraph J).dirTvd strict
          ≤ F.card := Digraph.transitivityVertexDeletionDist_le_card hmod
        _ = (F.map ⟨Subtype.val, Subtype.val_injective⟩).card := (Finset.card_map _).symm
        _ ≤ M_star.toFinset.card := Finset.card_le_card hmap
        _ ≤ M_star.length := M_star.toFinset_card_le
    have hS_nd : S.Nodup :=
      (by rw [rangeBin_eq]; exact List.nodup_range : (rangeBin n).Nodup).sublist
        List.filter_sublist
    have hS_len : S.length ≤ (coverVerts J).length := by
      have hcov_nd : (coverVerts J).Nodup := nodup_coverVerts J
      rw [← List.toFinset_card_of_nodup hS_nd, ← List.toFinset_card_of_nodup hcov_nd]
      have hinj : Set.InjOn (fun i ↦ V₀.getD i 0) (S.toFinset : Set ℕ) := by
        intro i hi j hj hij
        have hi_lt := (mem_dirSIdx.mp (List.mem_toFinset.mp hi)).1
        have hj_lt := (mem_dirSIdx.mp (List.mem_toFinset.mp hj)).1
        dsimp only at hij
        rw [List.getD_eq_getElem _ _ hi_lt, List.getD_eq_getElem _ _ hj_lt] at hij
        exact hndV₀.getElem_inj_iff.mp hij
      have hsub_cov : S.toFinset.image (fun i ↦ V₀.getD i 0) ⊆ (coverVerts J).toFinset := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact List.mem_toFinset.mpr (mem_dirSIdx.mp (List.mem_toFinset.mp hi)).2
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub_cov
    have hsem_len : sem.length ≤ S.length * S.length := by
      have hsem_nd : sem.Nodup := by
        unfold sem dirSemPairs
        refine List.nodup_flatMap.mpr ⟨fun u _ ↦ ?_, ?_⟩
        · exact (hS_nd.sublist List.filter_sublist).map fun x y h ↦ (Prod.mk.inj h).2
        · refine hS_nd.pairwise_of_forall_ne fun a _ b _ hab x hx1 hx2 ↦ ?_
          simp only [List.mem_map] at hx1 hx2
          obtain ⟨_, _, rfl⟩ := hx1
          obtain ⟨_, _, heq⟩ := hx2
          exact hab (Prod.mk.inj heq).1.symm
      rw [← List.toFinset_card_of_nodup hsem_nd]
      have hsub : sem.toFinset ⊆ S.toFinset ×ˢ S.toFinset := by
        intro uv huv
        obtain ⟨h1, h2, _⟩ := mem_dirSemPairs.mp (List.mem_toFinset.mp huv)
        exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr h1, List.mem_toFinset.mpr h2⟩
      calc sem.toFinset.card
          ≤ (S.toFinset ×ˢ S.toFinset).card := Finset.card_le_card hsub
        _ = S.toFinset.card * S.toFinset.card := Finset.card_product _ _
        _ ≤ S.length * S.length := Nat.mul_le_mul S.toFinset_card_le S.toFinset_card_le
    have hM_len : M_star.length ≤ 2 * (coverVerts J).length +
        (coverVerts J).length * (coverVerts J).length := by
      simp only [M_star, List.length_append, List.length_map]
      have := Nat.mul_le_mul hS_len hS_len
      omega
    rw [partiteVCParam_eq]
    nlinarith [hvc_le, htvd_le, hM_len]
  · simp only [hval, Bool.false_eq_true, ↓reduceIte]
    have htriv := (trivialNoTCC_params_le strict).2
    omega

/-- OR-cross-composition of `Clique` into directed `DirOpenTCC strict` parameterized by
`vc + dirTvd strict + k` (for both `strict = true` and `strict = false`). -/
theorem orCrossComposes_Clique_DirOpenTCC (strict : Bool) :
    ORCrossComposes encCliqueInstance Clique encTCCInstance
      (fun I ↦ I.tgraph.vc + I.tgraph.dirTvd strict + I.k) (DirOpenTCC strict) :=
  orCrossComposes_trans_polyParamReducible orCrossComposes_Clique_PartiteVCClique
    (polyParamReducible_PartiteVCClique_DirOpenTCC strict)

/-- **Theorem (`\label{no kernel directed}`, compression form, `Main-Transitivity.tex:728`)**:
both strict and non-strict directed `Open-TCC` parameterized by `vc + dirTvd strict + k` do not
admit a polynomial compression unless `NP ⊆ coNP/poly`. -/
theorem not_hasPolyCompression_dirOpenTCC_vc_tvd_k (strict : Bool) {δ : Type}
    {encC : δ ↪ List Bool} (hNP : ¬ NP encC ⊆ coNPPoly encC) :
    ¬ HasPolyCompression encTCCInstance
      (fun I ↦ I.tgraph.vc + I.tgraph.dirTvd strict + I.k) (DirOpenTCC strict) :=
  fun hcomp ↦ hNP (NP_subset_coNPPoly_of_orCrossComposes Clique_npHard
    (orCrossComposes_Clique_DirOpenTCC strict) hcomp encC)

/-- **Theorem (`\label{no kernel directed}`, `Main-Transitivity.tex:728`)**:
both strict (`strict = true`) and non-strict (`strict = false`) directed `Open-TCC` parameterized
by `vc + dirTvd strict + k` do not admit a polynomial kernel unless `NP ⊆ coNP/poly`. -/
theorem not_hasPolyKernel_dirOpenTCC_vc_tvd_k (strict : Bool) {δ : Type}
    {encC : δ ↪ List Bool} (hNP : ¬ NP encC ⊆ coNPPoly encC) :
    ¬ HasPolyKernel encTCCInstance
      (fun I ↦ I.tgraph.vc + I.tgraph.dirTvd strict + I.k) (DirOpenTCC strict) :=
  fun hkern ↦ not_hasPolyCompression_dirOpenTCC_vc_tvd_k strict hNP hkern.hasPolyCompression

/-- Corollary under `PH ≠ Σ₃` (by Yap's theorem) for both directed versions of `Open-TCC`. -/
theorem not_hasPolyKernel_dirOpenTCC_vc_tvd_k_of_PH_ne_SigmaP_three (strict : Bool) {δ : Type}
    {encC : δ ↪ List Bool} (hPH : PH encC ≠ SigmaP 3 encC) :
    ¬ HasPolyKernel encTCCInstance
      (fun I ↦ I.tgraph.vc + I.tgraph.dirTvd strict + I.k) (DirOpenTCC strict) :=
  not_hasPolyKernel_of_orCrossComposes_of_PH_ne_SigmaP_three Clique_npHard
    (orCrossComposes_Clique_DirOpenTCC strict) hPH

/-! ### Unconditional Non-Degenerate Non-Vacuity Witness for Section 3.2 -/

/-- Unconditional non-vacuity witness for the Section 3.2 reductions and Claim
`\ref{connectivity stuff}`: `fixedYesPartiteVC` (`k = 7` on `K_7` with `6` cover parts) belongs to
`PartiteVCClique`, maps to a valid yes-instance of `OpenTCC true`, and maps via `dirGadgetGraph`
to a proper simple 5-snapshot directed yes-instance of `DirOpenTCC strict` for both `strict = true`
and `strict = false`. -/
theorem nonvacuity_sec3_kernels :
    fixedYesPartiteVC ∈ PartiteVCClique ∧
      6 < fixedYesPartiteVC.k ∧
      undirKernelRed fixedYesPartiteVC ∈ OpenTCC true ∧
      (dirGadgetGraph fixedYesPartiteVC).toDirTemporalGraph.IsProper ∧
      (dirGadgetGraph fixedYesPartiteVC).toDirTemporalGraph.IsSimple ∧
      dirKernelRed fixedYesPartiteVC ∈ DirOpenTCC true ∧
      dirKernelRed fixedYesPartiteVC ∈ DirOpenTCC false := by
  have hmem := fixedYesPartiteVC_mem
  exact ⟨hmem, by rw [fixedYesPartiteVC_k]; omega,
    (undirKernelRed_mem_iff fixedYesPartiteVC).mp hmem,
    dirGadget_isProper fixedYesPartiteVC,
    dirGadget_isSimple fixedYesPartiteVC,
    (dirKernelRed_mem_iff true fixedYesPartiteVC).mp hmem,
    (dirKernelRed_mem_iff false fixedYesPartiteVC).mp hmem⟩

end Papers.arxiv_2406_19514
