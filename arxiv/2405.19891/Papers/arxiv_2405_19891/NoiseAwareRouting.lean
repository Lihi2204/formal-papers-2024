module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dohun Kim, Minyoung Kim, Sarah Meng Li,
   Michele Mosca, "Improving the Fidelity of CNOT Circuits on NISQ Hardware", arXiv:2405.19891
   (v1), https://arxiv.org/abs/2405.19891. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19891.NoiseAwareTraversal

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Noise-Aware Pivot Selection, `NAPermRowCol` Synthesis, and Backend Guarantees

Formalization of pivot row/column selection, minimum-weight active-subgraph Steiner trees
(`minWeightSteinerTreeInActive`), explicit data-level `NAPermRowCol` synthesis steps
(`NAPermRowColStep`, `naPermRowColStep`, `naPermRowColStep_spec`), the recursive synthesis loop
(`naPermRowColLoop`), backend guarantees (IBM fake Nairobi, Guadalupe, Cairo), the concrete noisy
4-cycle detour benchmark, and weight-sensitivity / separation theorems
(`naPermRowColOps_weight_sensitive`, `exists_naPermRowColOps_ne_permRowColOps`) from Section 4
(`NAPermRowCol`) of Dohun Kim, Minyoung Kim, Sarah Meng Li, and Michele Mosca, "Improving the
Fidelity of CNOT Circuits on NISQ Hardware" (`arXiv:2405.19891v1`), under standard Lean axioms.
Corresponds to `scripts/4-newalgo.tex` and `scripts/5-bchk.tex`.
Errata: none.
-/

open scoped Matrix

namespace Papers.arxiv_2405_19891

open SimpleGraph Finset

public section

/-! ### 4. Noise-Aware Pivot Row and Pivot Column Selection -/

section NoiseAwarePivotSelection
variable {V W : Type*}

/-- Average incident coupling weight of vertex `u` in `G` under edge weight `w : V → V → ℝ`. -/
noncomputable def avgIncidentWeight [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (u : V) : ℝ :=
  by classical exact (∑ v ∈ G.neighborFinset u, w u v) / (G.degree u : ℝ)

lemma avgIncidentWeight_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (u : V) :
    avgIncidentWeight G w u = (∑ v ∈ G.neighborFinset u, w u v) / (G.degree u : ℝ) := by
  dsimp only [avgIncidentWeight]; congr 1
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext v; simp [SimpleGraph.mem_neighborFinset]
  · congr 1; simp only [SimpleGraph.degree]
    exact congrArg Finset.card (by ext v; simp [SimpleGraph.mem_neighborFinset])

/-- Noise-aware pivot row set (`proc: select pivot row`). -/
noncomputable def naPivotRows [Fintype V] [Fintype W] (G : SimpleGraph V) (w : V → V → ℝ)
    (M : Matrix V W (ZMod 2)) : Finset V :=
  (minWeightPivotRows G M).filter fun r ↦
    ∀ r' ∈ minWeightPivotRows G M, avgIncidentWeight G w r ≤ avgIncidentWeight G w r'

lemma mem_naPivotRows_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {w : V → V → ℝ}
    {M : Matrix V W (ZMod 2)} {r : V} : r ∈ naPivotRows G w M ↔ r ∈ minWeightPivotRows G M ∧
      ∀ r' ∈ minWeightPivotRows G M, avgIncidentWeight G w r ≤ avgIncidentWeight G w r' := by
  simp [naPivotRows]

lemma naPivotRows_subset [Fintype V] [Fintype W] (G : SimpleGraph V) (w : V → V → ℝ)
    (M : Matrix V W (ZMod 2)) : naPivotRows G w M ⊆ minWeightPivotRows G M :=
  Finset.filter_subset _ _

/-- On any finite connected graph with at least two vertices, `naPivotRows G w M` is nonempty. -/
theorem naPivotRows_nonempty [Fintype V] [Fintype W] {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (w : V → V → ℝ) (M : Matrix V W (ZMod 2)) :
    (naPivotRows G w M).Nonempty :=
  let ⟨r, hr, hmin⟩ := (minWeightPivotRows G M).exists_min_image (avgIncidentWeight G w)
    (minWeightPivotRows_nonempty hG hcard M)
  ⟨r, Finset.mem_filter.mpr ⟨hr, hmin⟩⟩

/-- Noise-aware column-reduction cost assigned to candidate column `c`
(`proc: select pivot column`). -/
noncomputable def naColSelectionCost [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (width : ℕ) (M : Matrix V W (ZMod 2)) (c : W) : ℝ := by
  classical
  let S₀ : Finset V := Finset.univ.filter fun u ↦ M u c ≠ 0
  exact if hG : G.Connected then
    let hT := SimpleGraph.exists_isSteinerTree_attains_sInf hG (S₀ : Set V) (sym2Weight w)
    rowOpsCost w width (naColumnWalkPass1 w width S₀ hT.choose
      (isSteinerTreeSolution_iff.mpr hT.choose_spec.1).isTree)
  else 0

/-- Noise-aware pivot column set (`proc: select pivot column`) for pivot row `r`. -/
noncomputable def naPivotCols [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (width : ℕ) [Fintype W] (M : Matrix V W (ZMod 2)) (r : V) : Finset W :=
  let C₀ := candidatePivotCols M r; let Cunit := C₀.filter fun c ↦ colHammingWeight M c = 1
  if Cunit.Nonempty then Cunit else C₀.filter fun c ↦
    ∀ c' ∈ C₀, naColSelectionCost G w width M c ≤ naColSelectionCost G w width M c'

lemma naPivotCols_subset [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (width : ℕ) [Fintype W] (M : Matrix V W (ZMod 2)) (r : V) :
    naPivotCols G w width M r ⊆ candidatePivotCols M r := by
  dsimp only [naPivotCols]; split_ifs <;> exact Finset.filter_subset _ _

lemma naPivotCols_nonempty_of_exists [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (width : ℕ) [Fintype W] {M : Matrix V W (ZMod 2)} {r : V}
    (h : ∃ c, M r c ≠ 0) : (naPivotCols G w width M r).Nonempty := by
  dsimp only [naPivotCols]; split_ifs with hunit
  · exact hunit
  · obtain ⟨c, hc, hmin⟩ := (candidatePivotCols M r).exists_min_image
      (naColSelectionCost G w width M) (candidatePivotCols_nonempty_of_exists h)
    exact ⟨c, Finset.mem_filter.mpr ⟨hc, hmin⟩⟩

/-- Whenever `M : Matrix V V (ZMod 2)` is invertible, `naPivotCols G w width M r` is nonempty. -/
theorem naPivotCols_nonempty_of_isUnit [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V → V → ℝ) (width : ℕ) {M : Matrix V V (ZMod 2)} (hM : IsUnit M) (r : V) :
    (naPivotCols G w width M r).Nonempty :=
  let ⟨c, hc⟩ := candidatePivotCols_nonempty_of_isUnit hM r
  naPivotCols_nonempty_of_exists G w width ⟨c, mem_candidatePivotCols_iff.mp hc⟩

end NoiseAwarePivotSelection

/-! ### 5. Recursive `NAPermRowCol` Synthesis and Backend Instantiations -/

section NAPermRowColSynthesis

private lemma zmod2_one_iff {x : ZMod 2} : x = 1 ↔ x ≠ 0 := by
  rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x with rfl | rfl <;> decide

private def naLiftSubgraph {V : Type*} (G : SimpleGraph V) (s : Set V)
    (T : (G.induce s).Subgraph) : G.Subgraph where
  verts := Subtype.val '' T.verts
  Adj u v := ∃ hu : u ∈ s, ∃ hv : v ∈ s, T.Adj ⟨u, hu⟩ ⟨v, hv⟩
  adj_sub := fun ⟨_, _, h⟩ ↦ T.adj_sub h
  edge_vert := fun ⟨hu, _, h⟩ ↦ ⟨⟨_, hu⟩, T.edge_vert h, rfl⟩
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, T.adj_symm h⟩⟩

private noncomputable def naLiftSubgraphIso {V : Type*} (G : SimpleGraph V) (s : Set V)
    (T : (G.induce s).Subgraph) : T.coe ≃g (naLiftSubgraph G s T).coe where
  toFun x := ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨y.2.choose, y.2.choose_spec.1⟩
  left_inv x := Subtype.ext (Subtype.ext (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ :
    (naLiftSubgraph G s T).verts).2.choose_spec.2)
  right_inv y := Subtype.ext y.2.choose_spec.2
  map_rel_iff' {a b} := ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨a.1.2, b.1.2, h⟩⟩

private def naRestrictSubgraph {V : Type*} (G : SimpleGraph V) (s : Set V)
    (T : G.Subgraph) : (G.induce s).Subgraph where
  verts := Subtype.val ⁻¹' T.verts; Adj x y := T.Adj x.1 y.1
  adj_sub h := T.adj_sub h; edge_vert h := T.edge_vert h; symm := ⟨fun _ _ h ↦ T.adj_symm h⟩

private def naRestrictSubgraphIso {V : Type*} (G : SimpleGraph V) (s : Set V)
    (T : G.Subgraph) (hsub : T.verts ⊆ s) : (naRestrictSubgraph G s T).coe ≃g T.coe where
  toFun x := ⟨x.1.1, x.2⟩; invFun y := ⟨⟨y.1, hsub y.2⟩, y.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

private lemma weightedSteinerCost_of_edgeImg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (active : Finset V) (T : G.Subgraph)
    (Tsub : (G.induce (active : Set V)).Subgraph)
    (himg : ∀ e : Sym2 V, e ∈ T.edgeSet ↔
      ∃ e' ∈ Tsub.edgeSet, Sym2.map (Subtype.val : ↥(active : Set V) → V) e' = e) :
    weightedSteinerCost w T =
      weightedSteinerCost (fun x y : ↥(active : Set V) ↦ w x.1 y.1) Tsub := by
  classical
  have hinj := Sym2.map.injective (f := (Subtype.val : ↥(active : Set V) → V)) Subtype.val_injective
  have heq : T.edgeFinset' =
      Tsub.edgeFinset'.image (Sym2.map (Subtype.val : ↥(active : Set V) → V)) := by
    ext e; simp only [Subgraph.mem_edgeFinset', Finset.mem_image]; exact himg e
  rw [weightedSteinerCost_apply, weightedSteinerCost_apply, heq,
    Finset.sum_image fun _ _ _ _ h ↦ hinj h]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ x y =>
  change sym2Weight w s(x.1, y.1) = sym2Weight (fun a b : ↥(active : Set V) ↦ w a.1 b.1) s(x, y)
  simp

private lemma weightedSteinerCost_naLiftSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (active : Finset V) (T : (G.induce (active : Set V)).Subgraph) :
    weightedSteinerCost w (naLiftSubgraph G (active : Set V) T) =
      weightedSteinerCost (fun x y : ↥(active : Set V) ↦ w x.1 y.1) T :=
  weightedSteinerCost_of_edgeImg G w active _ T fun e ↦ by
    induction e using Sym2.ind with | _ u v =>
    refine ⟨fun ⟨hu, hv, hadj⟩ ↦ ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj, rfl⟩, fun ⟨e', he', hfe⟩ ↦ ?_⟩
    induction e' using Sym2.ind with | _ x y =>
    rw [Subgraph.mem_edgeSet] at he'; change s(x.1, y.1) = s(u, v) at hfe
    rcases Sym2.eq_iff.mp hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨x.2, y.2, he'⟩, ⟨y.2, x.2, T.adj_symm he'⟩]

private lemma weightedSteinerCost_naRestrictSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (active : Finset V) (T : G.Subgraph) (hsub : T.verts ⊆ (active : Set V)) :
    weightedSteinerCost (fun x y : ↥(active : Set V) ↦ w x.1 y.1)
        (naRestrictSubgraph G (active : Set V) T) = weightedSteinerCost w T :=
  (weightedSteinerCost_of_edgeImg G w active T _ fun e ↦ by
    induction e using Sym2.ind with | _ u v =>
    refine ⟨fun hadj ↦ ⟨s(⟨u, hsub (T.edge_vert hadj)⟩,
        ⟨v, hsub (T.edge_vert (T.adj_symm hadj))⟩), hadj, rfl⟩, fun ⟨e', he', hfe⟩ ↦ ?_⟩
    induction e' using Sym2.ind with | _ x y =>
    rw [Subgraph.mem_edgeSet] at he'; change s(x.1, y.1) = s(u, v) at hfe
    rcases Sym2.eq_iff.mp hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [he', T.adj_symm he']).symm

/-- Minimum-weight Steiner tree spanning terminal set `S` inside the induced active subgraph of `G`
under edge weights `w`. Returns `⊥` if the induced active subgraph is disconnected. -/
noncomputable def minWeightSteinerTreeInActive {V : Type*} (G : SimpleGraph V)
    (w : V → V → ℝ) (active S : Finset V) : G.Subgraph := by
  classical
  exact if hconn : (G.induce (active : Set V)).Connected then
    naLiftSubgraph G (active : Set V) (SimpleGraph.exists_isSteinerTree_attains_sInf hconn
      (Subtype.val ⁻¹' (S : Set V)) (sym2Weight (fun x y : ↥(active : Set V) ↦ w x.1 y.1))).choose
  else ⊥

/-- Optimality and containment specification for `minWeightSteinerTreeInActive`. -/
theorem minWeightSteinerTreeInActive_spec {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) {active S : Finset V} (hconn : (G.induce (active : Set V)).Connected)
    (hS : (S : Set V) ⊆ (active : Set V)) :
    let T := minWeightSteinerTreeInActive G w active S
    IsSteinerTreeSolution G (S : Set V) T ∧ T.verts ⊆ (active : Set V) ∧
      ∀ T' : G.Subgraph, T'.verts ⊆ (active : Set V) → IsSteinerTreeSolution G (S : Set V) T' →
        weightedSteinerCost w T ≤ weightedSteinerCost w T' := by
  classical
  dsimp only [minWeightSteinerTreeInActive]; rw [dite_eq_left hconn]
  set wSub : ↥(active : Set V) → ↥(active : Set V) → ℝ := fun x y ↦ w x.1 y.1
  set hT := SimpleGraph.exists_isSteinerTree_attains_sInf hconn
    (Subtype.val ⁻¹' (S : Set V)) (sym2Weight wSub)
  obtain ⟨hT_st, hT_inf⟩ := hT.choose_spec
  refine ⟨(isSteinerTreeSolution_iff.trans isSteinerTree_iff).mpr
      ⟨(naLiftSubgraphIso G (active : Set V) hT.choose).isTree_iff.mp hT_st.isTree,
        fun u hu ↦ ⟨⟨u, hS hu⟩, hT_st.subset_verts hu, rfl⟩⟩,
    fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2, fun T' hT'_sub hT'_st ↦ ?_⟩
  have hT'sub_st : (G.induce (active : Set V)).IsSteinerTree (Subtype.val ⁻¹' (S : Set V))
      (naRestrictSubgraph G (active : Set V) T') := isSteinerTree_iff.mpr
    ⟨(naRestrictSubgraphIso G (active : Set V) T' hT'_sub).isTree_iff.mpr
      (isSteinerTreeSolution_iff.mp hT'_st).isTree,
      fun _ hx ↦ (isSteinerTreeSolution_iff.mp hT'_st).subset_verts hx⟩
  have hfin : {z : ℝ | ∃ T'' : (G.induce (active : Set V)).Subgraph,
      (G.induce (active : Set V)).IsSteinerTree (Subtype.val ⁻¹' (S : Set V)) T'' ∧
        z = (G.induce (active : Set V)).steinerEdgeCost (sym2Weight wSub) T''}.Finite :=
    ((SimpleGraph.IsSteinerTree.finite_setOf (G.induce (active : Set V))
      (Subtype.val ⁻¹' (S : Set V))).image
      ((G.induce (active : Set V)).steinerEdgeCost (sym2Weight wSub))).subset
      fun _ ⟨T'', h1, h2⟩ ↦ ⟨T'', h1, h2.symm⟩
  rw [weightedSteinerCost_naLiftSubgraph, ← weightedSteinerCost_naRestrictSubgraph G w active T'
    hT'_sub, weightedSteinerCost_def, weightedSteinerCost_def, hT_inf]
  exact csInf_le hfin.bddBelow ⟨naRestrictSubgraph G (active : Set V) T', hT'sub_st, rfl⟩

private def induceEraseIso {V : Type*} [DecidableEq V] (G : SimpleGraph V) (active : Finset V)
    (r : (active : Set V)) :
    (G.induce (active : Set V)).induce {u | u ≠ r} ≃g G.induce (active.erase r.1 : Set V) where
  toFun u := ⟨u.1.1, Finset.mem_coe.mpr
    (Finset.mem_erase.mpr ⟨fun h ↦ u.2 (Subtype.ext h), Finset.mem_coe.mp u.1.2⟩)⟩
  invFun x := ⟨⟨x.1, Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp x.2))⟩,
    fun h ↦ (Finset.mem_erase.mp (Finset.mem_coe.mp x.2)).1 (congrArg Subtype.val h)⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_rel_iff' := Iff.rfl

private lemma applyRowOpList_inact {V : Type*} [Fintype V] [DecidableEq V]
    {ops : List (V × V)} {active activeCols : Finset V}
    (hend : ∀ p ∈ ops, p.1 ∈ (active : Set V) ∧ p.2 ∈ (active : Set V))
    (M : Matrix V V (ZMod 2)) (hzero : ∀ u ∈ active, ∀ j ∉ activeCols, M u j = 0) :
    (∀ u ∉ active, ∀ j, applyRowOpList ops M u j = M u j) ∧
      (∀ j ∉ activeCols, ∀ u, applyRowOpList ops M u j = M u j) :=
  ⟨fun u hu j ↦ applyRowOpList_row_eq_of_forall_snd_ne ops M
      (fun p hp hpu ↦ hu (by rw [← hpu]; exact Finset.mem_coe.mp (hend p hp).2)) j,
   fun j hj u ↦ applyRowOpList_col_eq_of_zero_on ops M (active : Set V) hend
      (fun x hx ↦ hzero x (Finset.mem_coe.mp hx) j hj) u⟩

private lemma isPartiallyReduced_step_of_ops {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {active activeCols : Finset V} {M : Matrix V V (ZMod 2)} {r col : V}
    (hr_act : r ∈ active) (hcol_mem : col ∈ activeCols)
    (hred : IsPartiallyReduced active activeCols M) {colOps rowOps : List (V × V)}
    (hcol_allow : IsAllowedRowOps G colOps) (hrow_allow : IsAllowedRowOps G rowOps)
    (hcol_end : ∀ p ∈ colOps, p.1 ∈ (active : Set V) ∧ p.2 ∈ (active : Set V))
    (hrow_end : ∀ p ∈ rowOps, p.1 ∈ (active : Set V) ∧ p.2 ∈ (active : Set V))
    (hM₂_row : ∀ j : V, applyRowOpList rowOps (applyRowOpList colOps M) r j =
      if j = col then 1 else 0)
    (hM₂_col : ∀ u : V, applyRowOpList rowOps (applyRowOpList colOps M) u col =
      if u = r then 1 else 0) :
    IsPartiallyReduced (active.erase r) (activeCols.erase col)
      (applyRowOpList (colOps ++ rowOps) M) := by
  have hred' := isPartiallyReduced_iff.mp hred
  obtain ⟨hM₁_row, hM₁_col⟩ := applyRowOpList_inact hcol_end M hred'.2.2.1
  obtain ⟨hM₂_row', hM₂_col'⟩ := applyRowOpList_inact hrow_end
    (applyRowOpList colOps M) fun u hu j hj ↦ (hM₁_col j hj u).trans (hred'.2.2.1 u hu j hj)
  have hM₂_ir : ∀ u ∉ active, ∀ j, applyRowOpList rowOps (applyRowOpList colOps M) u j = M u j :=
    fun u hu j ↦ (hM₂_row' u hu j).trans (hM₁_row u hu j)
  have hM₂_ic : ∀ j ∉ activeCols, ∀ u, applyRowOpList rowOps (applyRowOpList colOps M) u j =
      M u j := fun j hj u ↦ (hM₂_col' j hj u).trans (hM₁_col j hj u)
  rw [applyRowOpList_append, isPartiallyReduced_iff]
  refine ⟨isUnit_applyRowOpList rowOps _ hrow_allow.ne
      (isUnit_applyRowOpList colOps M hcol_allow.ne hred'.1),
    by rw [Finset.card_erase_of_mem hcol_mem, Finset.card_erase_of_mem hr_act, hred'.2.1],
    fun u hu j hj ↦ ?_, fun u hu j hj ↦ ?_, fun u hu ↦ ?_⟩
  · rcases Finset.mem_erase.mp hu with ⟨hur, hu_act⟩; by_cases hjc : j = col
    · subst hjc; simp [hM₂_col u, hur]
    · have hj_out : j ∉ activeCols := fun hjm ↦ hj (Finset.mem_erase.mpr ⟨hjc, hjm⟩)
      rw [hM₂_ic j hj_out u]; exact hred'.2.2.1 u hu_act j hj_out
  · rcases Finset.mem_erase.mp hj with ⟨hjc, hj_act⟩; by_cases hur : u = r
    · subst hur; simp [hM₂_row j, hjc]
    · have hu_out : u ∉ active := fun hum ↦ hu (Finset.mem_erase.mpr ⟨hur, hum⟩)
      rw [hM₂_ir u hu_out j]; exact hred'.2.2.2.1 u hu_out j hj_act
  · by_cases hur : u = r
    · subst hur; refine ⟨col, ⟨Finset.notMem_erase col activeCols, by simp [hM₂_row col]⟩,
        fun j hj ↦ by have h1 := hj.2; rw [hM₂_row j] at h1; by_contra hjc; simp [hjc] at h1⟩
    · have hu_out : u ∉ active := fun hum ↦ hu (Finset.mem_erase.mpr ⟨hur, hum⟩)
      rcases hred'.2.2.2.2 u hu_out with ⟨j₀, ⟨hj₀_out, hj₀1⟩, huniq⟩
      refine ⟨j₀, ⟨fun h ↦ hj₀_out (Finset.mem_of_mem_erase h),
        by rw [hM₂_ir u hu_out j₀]; exact hj₀1⟩, fun j' ⟨_, hj'1⟩ ↦ ?_⟩
      rw [hM₂_ir u hu_out j'] at hj'1
      exact huniq j' ⟨fun hjm ↦ one_ne_zero (hj'1.symm.trans (hred'.2.2.2.1 u hu_out j' hjm)), hj'1⟩

/-- One explicit data-level iteration of `NAPermRowCol`: chosen pivot row and column,
minimum-weight active Steiner trees for column and row reduction, and the corresponding noise-aware
traversal operation lists. -/
structure NAPermRowColStep (V : Type*) (G : HardwareGraph V) where
  /-- Selected noise-aware pivot row vertex (`naPivotRows`). -/
  pivotRow : V
  /-- Selected noise-aware pivot column index (`naPivotCols`). -/
  pivotCol : V
  /-- Minimum-weight active Steiner tree used for column reduction. -/
  colTree : G.graph.Subgraph
  /-- Minimum-weight active Steiner tree used for row reduction. -/
  rowTree : G.graph.Subgraph
  /-- Noise-aware column-reduction row operations (`naColumnWalkOps`). -/
  colOps : List (V × V)
  /-- Noise-aware row-reduction row operations (`naRowWalkOps`). -/
  rowOps : List (V × V)

/-- Combined column- and row-reduction operations emitted by a single `NAPermRowColStep`. -/
def NAPermRowColStep.ops {V : Type*} {G : HardwareGraph V} (s : NAPermRowColStep V G) :
    List (V × V) := s.colOps ++ s.rowOps

lemma NAPermRowColStep.ops_def {V : Type*} {G : HardwareGraph V} (s : NAPermRowColStep V G) :
    s.ops = s.colOps ++ s.rowOps := by rfl

private lemma naStep_exists_col {V : Type*} [Fintype V] [DecidableEq V]
    {active activeCols : Finset V} {M : Matrix V V (ZMod 2)}
    (hred : IsPartiallyReduced active activeCols M) (rSub : ↥(active : Set V)) :
    ∃ c : V, (M.submatrix Subtype.val id) rSub c ≠ 0 :=
  let ⟨c, hc⟩ := candidatePivotCols_nonempty_of_isUnit (isPartiallyReduced_iff.mp hred).1 rSub.1
  ⟨c, by simpa using mem_candidatePivotCols_iff.mp hc⟩

private noncomputable def naStepRow {V : Type*} [Fintype V] (G : HardwareGraph V)
    {active : Finset V} (M : Matrix V V (ZMod 2))
    (hconn : (G.graph.induce (active : Set V)).Connected) (hcard : 2 ≤ active.card) :
    ↥(active : Set V) :=
  (naPivotRows_nonempty hconn (by simpa using hcard)
    (fun x y : ↥(active : Set V) ↦ G.weight x.1 y.1) (M.submatrix Subtype.val id)).choose

private noncomputable def naStepCol {V : Type*} [Fintype V] [DecidableEq V] (G : HardwareGraph V)
    {active activeCols : Finset V} {M : Matrix V V (ZMod 2)}
    (hconn : (G.graph.induce (active : Set V)).Connected) (hcard : 2 ≤ active.card)
    (hred : IsPartiallyReduced active activeCols M) : V :=
  (naPivotCols_nonempty_of_exists (G.graph.induce (active : Set V))
    (fun x y : ↥(active : Set V) ↦ G.weight x.1 y.1) (Fintype.card V)
    (naStep_exists_col hred (naStepRow G M hconn hcard))).choose

private lemma naStep_col_props {V : Type*} [Fintype V] [DecidableEq V] (G : HardwareGraph V)
    {active activeCols : Finset V} {M : Matrix V V (ZMod 2)}
    (hconn : (G.graph.induce (active : Set V)).Connected) (hcard : 2 ≤ active.card)
    (hred : IsPartiallyReduced active activeCols M) :
    let rSub := naStepRow G M hconn hcard; let col := naStepCol G hconn hcard hred
    M rSub.1 col ≠ 0 ∧ col ∈ activeCols ∧
      ((Finset.univ.filter fun u ↦ M u col ≠ 0 : Finset V) : Set V) ⊆ (active : Set V) ∧
      col ∈ naPivotCols (G.graph.induce (active : Set V))
        (fun x y : ↥(active : Set V) ↦ G.weight x.1 y.1) (Fintype.card V)
        (M.submatrix Subtype.val id) rSub := by
  set rSub := naStepRow G M hconn hcard; set col := naStepCol G hconn hcard hred
  let Ga := G.graph.induce (active : Set V)
  let wSub : ↥(active : Set V) → ↥(active : Set V) → ℝ := fun x y ↦ G.weight x.1 y.1
  have hcol_min := (naPivotCols_nonempty_of_exists Ga wSub (Fintype.card V)
    (naStep_exists_col hred rSub)).choose_spec
  have hcol_nz : M rSub.1 col ≠ 0 := @mem_candidatePivotCols_iff active V _
    (M.submatrix Subtype.val id) rSub col |>.mp (naPivotCols_subset Ga wSub (Fintype.card V)
      (M.submatrix Subtype.val id) rSub hcol_min)
  have hred' := isPartiallyReduced_iff.mp hred
  have hcol_mem : col ∈ activeCols := by
    by_contra hnc; exact hcol_nz (hred'.2.2.1 rSub.1 (Finset.mem_coe.mp rSub.2) col hnc)
  exact ⟨hcol_nz, hcol_mem, fun u hu ↦ by
    by_contra hna; exact (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      (hred'.2.2.2.1 u hna col hcol_mem), hcol_min⟩

private noncomputable def naStepColOps {V : Type*} [Fintype V] [DecidableEq V] (G : HardwareGraph V)
    {active activeCols : Finset V} {M : Matrix V V (ZMod 2)}
    (hconn : (G.graph.induce (active : Set V)).Connected) (hcard : 2 ≤ active.card)
    (hred : IsPartiallyReduced active activeCols M) : List (V × V) :=
  let rSub := naStepRow G M hconn hcard; let col := naStepCol G hconn hcard hred
  let S₀ : Finset V := Finset.univ.filter fun u ↦ M u col ≠ 0
  let T₀ := minWeightSteinerTreeInActive G.graph G.weight active S₀
  have hT₀ := (minWeightSteinerTreeInActive_spec G.graph G.weight hconn
    (naStep_col_props G hconn hcard hred).2.2.1).1
  naColumnWalkOps G.weight (Fintype.card V) S₀ T₀ hT₀.isTree
    ⟨rSub.1, hT₀.subset_verts (Finset.mem_filter.mpr
      ⟨Finset.mem_univ rSub.1, (naStep_col_props G hconn hcard hred).1⟩)⟩

private lemma naStep_row_term_props {V : Type*} [Fintype V] [DecidableEq V] (G : HardwareGraph V)
    (hw : ∀ x y, G.graph.Adj x y →
      0 < G.weight x y ∧ G.weight x y < 1 / alphaFactor (Fintype.card V))
    {active activeCols : Finset V} {M : Matrix V V (ZMod 2)}
    (hconn : (G.graph.induce (active : Set V)).Connected) (hcard : 2 ≤ active.card)
    (hred : IsPartiallyReduced active activeCols M) :
    let rSub := naStepRow G M hconn hcard; let col := naStepCol G hconn hcard hred
    let colOps := naStepColOps G hconn hcard hred
    let M₁ := applyRowOpList colOps M; let S₁ := rowReductionTerminals M₁ active col
    IsAllowedRowOps G.graph colOps ∧
      (∀ p ∈ colOps, p.1 ∈ (active : Set V) ∧ p.2 ∈ (active : Set V)) ∧
      (∀ u : V, M₁ u col = if u = rSub.1 then 1 else 0) ∧
      (S₁ ⊆ active ∧ rSub.1 ∈ S₁ ∧ ∀ j : V, ∑ k ∈ S₁, M₁ k j = if j = col then 1 else 0) := by
  dsimp only [naStepColOps]
  set rSub := naStepRow G M hconn hcard; set col := naStepCol G hconn hcard hred
  obtain ⟨hcol_nz, hcol_mem, hS₀, _⟩ := naStep_col_props G hconn hcard hred
  set S₀ : Finset V := Finset.univ.filter fun u ↦ M u col ≠ 0
  set T₀ := minWeightSteinerTreeInActive G.graph G.weight active S₀
  have hT₀_spec := minWeightSteinerTreeInActive_spec G.graph G.weight hconn hS₀
  have hr_S₀ : rSub.1 ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ rSub.1, hcol_nz⟩
  have hr₀ : rSub.1 ∈ T₀.verts := hT₀_spec.1.subset_verts hr_S₀
  set colOps := naColumnWalkOps G.weight (Fintype.card V) S₀ T₀ hT₀_spec.1.isTree ⟨rSub.1, hr₀⟩
  have hcol_allow := naColumnWalkOps_allowed G.weight (Fintype.card V) hT₀_spec.1.isTree
    ⟨rSub.1, hr₀⟩ hr_S₀ hT₀_spec.1.subset_verts
  have hcol_end : ∀ p ∈ colOps, p.1 ∈ (active : Set V) ∧ p.2 ∈ (active : Set V) := fun p hp ↦
    let he := naColumnWalkOps_endpoints_mem G.weight (Fintype.card V) S₀ T₀ hT₀_spec.1.isTree
      ⟨rSub.1, hr₀⟩ p hp
    ⟨hT₀_spec.2.1 he.1, hT₀_spec.2.1 he.2⟩
  have hM₁_col : ∀ u : V, applyRowOpList colOps M u col = if u = rSub.1 then 1 else 0 :=
    naColumnWalkOps_correct hT₀_spec.1.isTree ⟨rSub.1, hr₀⟩ hr_S₀ hT₀_spec.1.subset_verts
      (fun x y hxy ↦ hw x y (T₀.adj_sub hxy)) M col fun u ↦ by
        by_cases h : M u col ≠ 0
        · simp [S₀, zmod2_one_iff.mpr h]
        · push Not at h; simp [S₀, h]
  have hred' := isPartiallyReduced_iff.mp hred
  obtain ⟨hM₁_row, hM₁_ci⟩ := applyRowOpList_inact hcol_end M hred'.2.2.1
  exact ⟨hcol_allow, hcol_end, hM₁_col, (existsUnique_rowReductionTerminals
    (isUnit_applyRowOpList colOps M hcol_allow.ne hred'.1) hcol_mem hM₁_col
    (fun u hu j hj ↦ (hM₁_ci j hj u).trans (hred'.2.2.1 u hu j hj))
    fun u hu j hj ↦ (hM₁_row u hu j).trans (hred'.2.2.2.1 u hu j hj)).1⟩

/-- Explicit single step of `NAPermRowCol` on an active connected subgraph: selects pivot row from
`naPivotRows`, pivot column from `naPivotCols`, minimum-weight active Steiner trees via
`minWeightSteinerTreeInActive`, and noise-aware traversals `naColumnWalkOps` and `naRowWalkOps`. -/
noncomputable def naPermRowColStep {V : Type*} [Fintype V] [DecidableEq V] (G : HardwareGraph V)
    (hw : ∀ x y, G.graph.Adj x y →
      0 < G.weight x y ∧ G.weight x y < 1 / alphaFactor (Fintype.card V))
    {active activeCols : Finset V} {M : Matrix V V (ZMod 2)}
    (hconn : (G.graph.induce (active : Set V)).Connected) (hcard : 2 ≤ active.card)
    (hred : IsPartiallyReduced active activeCols M) : NAPermRowColStep V G :=
  let rSub := naStepRow G M hconn hcard; let col := naStepCol G hconn hcard hred
  let T₀ := minWeightSteinerTreeInActive G.graph G.weight active
    (Finset.univ.filter fun u ↦ M u col ≠ 0)
  let colOps := naStepColOps G hconn hcard hred
  let S₁ := rowReductionTerminals (applyRowOpList colOps M) active col
  have hS₁_spec := (naStep_row_term_props G hw hconn hcard hred).2.2.2
  let T₁ := minWeightSteinerTreeInActive G.graph G.weight active S₁
  have hT₁_spec := minWeightSteinerTreeInActive_spec G.graph G.weight hconn
    fun _ hu ↦ Finset.mem_coe.mpr (hS₁_spec.1 (Finset.mem_coe.mp hu))
  ⟨rSub.1, col, T₀, T₁, colOps, naRowWalkOps G.weight (Fintype.card V) S₁ T₁ hT₁_spec.1.isTree
    ⟨rSub.1, hT₁_spec.1.subset_verts hS₁_spec.2.1⟩⟩

/-- Algorithm-faithfulness and invariant specification for `naPermRowColStep`. -/
theorem naPermRowColStep_spec {V : Type*} [Fintype V] [DecidableEq V] {G : HardwareGraph V}
    (hsymm : ∀ x y, G.weight x y = G.weight y x)
    (hw : ∀ x y, G.graph.Adj x y →
      0 < G.weight x y ∧ G.weight x y < 1 / alphaFactor (Fintype.card V))
    {active activeCols : Finset V} {M : Matrix V V (ZMod 2)}
    (hconn : (G.graph.induce (active : Set V)).Connected) (hcard : 2 ≤ active.card)
    (hred : IsPartiallyReduced active activeCols M) :
    let step := naPermRowColStep G hw hconn hcard hred
    ∃ hr_act : step.pivotRow ∈ active,
      (⟨step.pivotRow, Finset.mem_coe.mpr hr_act⟩ : ↥(active : Set V)) ∈
        naPivotRows (G.graph.induce (active : Set V))
          (fun x y : ↥(active : Set V) ↦ G.weight x.1 y.1) (M.submatrix Subtype.val id) ∧
      step.pivotCol ∈ activeCols ∧
      step.pivotCol ∈ naPivotCols (G.graph.induce (active : Set V))
        (fun x y : ↥(active : Set V) ↦ G.weight x.1 y.1) (Fintype.card V)
        (M.submatrix Subtype.val id) ⟨step.pivotRow, Finset.mem_coe.mpr hr_act⟩ ∧
      step.colTree = minWeightSteinerTreeInActive G.graph G.weight active
        (Finset.univ.filter fun u ↦ M u step.pivotCol ≠ 0) ∧
      (∃ (hT₀ : step.colTree.coe.IsTree) (hr₀ : step.pivotRow ∈ step.colTree.verts),
        step.colOps = naColumnWalkOps G.weight (Fintype.card V)
          (Finset.univ.filter fun u ↦ M u step.pivotCol ≠ 0) step.colTree hT₀
          ⟨step.pivotRow, hr₀⟩) ∧
      (let M₁ := applyRowOpList step.colOps M
       let S₁ := rowReductionTerminals M₁ active step.pivotCol
       step.rowTree = minWeightSteinerTreeInActive G.graph G.weight active S₁ ∧
         ∃ (hT₁ : step.rowTree.coe.IsTree) (hr₁ : step.pivotRow ∈ step.rowTree.verts),
           step.rowOps = naRowWalkOps G.weight (Fintype.card V) S₁ step.rowTree hT₁
             ⟨step.pivotRow, hr₁⟩) ∧
      IsAllowedRowOps G.graph step.ops ∧
      (G.graph.induce (active.erase step.pivotRow : Set V)).Connected ∧
      IsPartiallyReduced (active.erase step.pivotRow) (activeCols.erase step.pivotCol)
        (applyRowOpList step.ops M) := by
  dsimp only [naPermRowColStep, NAPermRowColStep.ops]
  set rSub := naStepRow G M hconn hcard; set col := naStepCol G hconn hcard hred
  have hr_mem : rSub ∈ naPivotRows (G.graph.induce (active : Set V))
      (fun x y : ↥(active : Set V) ↦ G.weight x.1 y.1) (M.submatrix Subtype.val id) :=
    (naPivotRows_nonempty hconn (by simpa using hcard)
      (fun x y : ↥(active : Set V) ↦ G.weight x.1 y.1) (M.submatrix Subtype.val id)).choose_spec
  obtain ⟨hcol_nz, hcol_mem, hS₀, hcol_min⟩ := naStep_col_props G hconn hcard hred
  have hT₀ := (minWeightSteinerTreeInActive_spec G.graph G.weight hconn hS₀).1
  obtain ⟨hcol_allow, hcol_end, hM₁_col, hS₁_spec⟩ := naStep_row_term_props G hw hconn hcard hred
  set M₁ := applyRowOpList (naStepColOps G hconn hcard hred) M
  set S₁ := rowReductionTerminals M₁ active col
  set T₁ := minWeightSteinerTreeInActive G.graph G.weight active S₁
  have hT₁ := minWeightSteinerTreeInActive_spec G.graph G.weight hconn
    fun _ hu ↦ Finset.mem_coe.mpr (hS₁_spec.1 (Finset.mem_coe.mp hu))
  have hr₁ : rSub.1 ∈ T₁.verts := hT₁.1.subset_verts hS₁_spec.2.1
  have hrow_allow := naRowWalkOps_allowed G.weight (Fintype.card V) hT₁.1.isTree ⟨rSub.1, hr₁⟩
    hS₁_spec.2.1 hT₁.1.subset_verts
  refine ⟨Finset.mem_coe.mp rSub.2, hr_mem, hcol_mem, hcol_min, rfl,
    ⟨hT₀.isTree, hT₀.subset_verts (Finset.mem_filter.mpr ⟨Finset.mem_univ rSub.1, hcol_nz⟩), rfl⟩,
    ⟨rfl, hT₁.1.isTree, hr₁, rfl⟩, isAllowedRowOps_append.mpr ⟨hcol_allow, hrow_allow⟩,
    (induceEraseIso G.graph active rSub).connected_iff.mp
      (isNonCutVertex_iff.mp (mem_minWeightPivotRows_iff.mp (naPivotRows_subset _ _ _ hr_mem)).1),
    isPartiallyReduced_step_of_ops (Finset.mem_coe.mp rSub.2) hcol_mem hred hcol_allow hrow_allow
      hcol_end (fun p hp ↦ by
        have he := naRowWalkOps_endpoints_mem G.weight (Fintype.card V) S₁ T₁ hT₁.1.isTree
          ⟨rSub.1, hr₁⟩ hS₁_spec.2.1 p hp; exact ⟨hT₁.2.1 he.1, hT₁.2.1 he.2.1⟩)
      (naRowWalkOps_cancellation hsymm S₁ T₁ hT₁.1.isTree ⟨rSub.1, hr₁⟩ hS₁_spec.2.1
        hT₁.1.subset_verts (fun x y hxy ↦ hw x y (T₁.adj_sub hxy)) M₁ col hS₁_spec.2.2)
      (naRowWalkOps_preserves_col G.weight (Fintype.card V) S₁ T₁ hT₁.1.isTree ⟨rSub.1, hr₁⟩
        hS₁_spec.2.1 M₁ col hM₁_col)⟩

/-- Recursive `NAPermRowCol` synthesis loop calling `naPermRowColStep` at each active step. -/
noncomputable def naPermRowColLoop {V : Type*} [Fintype V] [DecidableEq V]
    (G : HardwareGraph V) : ℕ → Finset V → Finset V → Matrix V V (ZMod 2) → List (V × V)
  | 0, _, _, _ => []
  | k + 1, active, activeCols, M => by
    classical
    exact if h : (∀ x y, G.weight x y = G.weight y x) ∧
        (∀ x y, G.graph.Adj x y →
          0 < G.weight x y ∧ G.weight x y < 1 / alphaFactor (Fintype.card V)) ∧
        (G.graph.induce (active : Set V)).Connected ∧ 2 ≤ active.card ∧
        IsPartiallyReduced active activeCols M then
      let step := naPermRowColStep G h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
      step.ops ++ naPermRowColLoop G k (active.erase step.pivotRow)
        (activeCols.erase step.pivotCol) (applyRowOpList step.ops M)
    else []

@[simp] lemma naPermRowColLoop_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : HardwareGraph V) (active activeCols : Finset V) (M : Matrix V V (ZMod 2)) :
    naPermRowColLoop G 0 active activeCols M = [] := by rfl

lemma naPermRowColLoop_succ {V : Type*} [Fintype V] [DecidableEq V] (G : HardwareGraph V)
    (k : ℕ) (active activeCols : Finset V) (M : Matrix V V (ZMod 2))
    (hsymm : ∀ x y, G.weight x y = G.weight y x)
    (hw : ∀ x y, G.graph.Adj x y →
      0 < G.weight x y ∧ G.weight x y < 1 / alphaFactor (Fintype.card V))
    (hconn : (G.graph.induce (active : Set V)).Connected) (hcard : 2 ≤ active.card)
    (hred : IsPartiallyReduced active activeCols M) :
    let step := naPermRowColStep G hw hconn hcard hred
    naPermRowColLoop G (k + 1) active activeCols M =
      step.ops ++ naPermRowColLoop G k (active.erase step.pivotRow)
        (activeCols.erase step.pivotCol) (applyRowOpList step.ops M) := by
  classical
  dsimp only; rw [naPermRowColLoop]; split_ifs with hcond
  · rfl
  · exact absurd ⟨hsymm, hw, hconn, hcard, hred⟩ hcond

private lemma naPermRowColLoop_spec {V : Type*} [Fintype V] [DecidableEq V] (G : HardwareGraph V)
    (hsymm : ∀ x y, G.weight x y = G.weight y x) (hw : ∀ x y, G.graph.Adj x y →
      0 < G.weight x y ∧ G.weight x y < 1 / alphaFactor (Fintype.card V))
    (k : ℕ) (active activeCols : Finset V) (M : Matrix V V (ZMod 2)) (hk : active.card ≤ k + 1)
    (hconn : (G.graph.induce (active : Set V)).Connected)
    (hred : IsPartiallyReduced active activeCols M) :
    let ops := naPermRowColLoop G k active activeCols M
    IsAllowedRowOps G.graph ops ∧
      ∃ σ : Equiv.Perm V, ∀ u j : V, applyRowOpList ops M u j = if σ u = j then 1 else 0 := by
  induction k generalizing active activeCols M with
  | zero => simpa [naPermRowColLoop] using exists_perm_of_isPartiallyReduced_le_one (by omega) hred
  | succ k ih =>
    dsimp only; rw [naPermRowColLoop]; split_ifs with hcond
    · set step := naPermRowColStep G hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2
      obtain ⟨hr_act, _, _, _, _, _, _, hstep_allow, hconn', hred'⟩ :=
        naPermRowColStep_spec hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2
      obtain ⟨hrest_allow, σ, hσ⟩ := ih (active.erase step.pivotRow)
        (activeCols.erase step.pivotCol) (applyRowOpList step.ops M)
        (by rw [Finset.card_erase_of_mem hr_act]; omega) hconn' hred'
      exact ⟨isAllowedRowOps_append.mpr ⟨hstep_allow, hrest_allow⟩, σ, fun u j ↦ by
        rw [applyRowOpList_append]; exact hσ u j⟩
    · simpa using exists_perm_of_isPartiallyReduced_le_one (active := active)
        (by by_contra hc; exact hcond ⟨hsymm, hw, hconn, by omega, hred⟩) hred

/-- Full `NAPermRowCol` row-operation list on `G : HardwareGraph (Fin m)` for logical parity
matrix `A` under initial qubit map `Φ : QubitMap n (Fin m)`. -/
noncomputable def naPermRowColMappedOps {n m : ℕ} (G : HardwareGraph (Fin m))
    (Φ : QubitMap n (Fin m)) (A : Matrix (Fin n) (Fin n) (ZMod 2)) : List (Fin m × Fin m) :=
  naPermRowColLoop G (Finset.univ.map Φ).card (Finset.univ.map Φ) (Finset.univ.map Φ)
    (mappedParityMatrix Φ A)

/-- Physical qubit permutation `σ : Equiv.Perm (Fin m)` produced by `naPermRowColMappedOps`. -/
noncomputable def naPermRowColMappedPerm {n m : ℕ} (G : HardwareGraph (Fin m))
    (Φ : QubitMap n (Fin m)) (A : Matrix (Fin n) (Fin n) (ZMod 2)) : Equiv.Perm (Fin m) := by
  classical exact if h : ∃ σ : Equiv.Perm (Fin m),
      applyRowOps m (naPermRowColMappedOps G Φ A) (mappedParityMatrix Φ A) = permMatrix m σ then
    h.choose else 1

/-- Full `NAPermRowCol` row-operation list reducing `A` on `G : HardwareGraph (Fin n)`. -/
noncomputable def naPermRowColOps {n : ℕ} (G : HardwareGraph (Fin n))
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) : List (Fin n × Fin n) :=
  naPermRowColLoop G n Finset.univ Finset.univ A

/-- Qubit permutation `σ : Equiv.Perm (Fin n)` produced by `naPermRowColOps G A`. -/
noncomputable def naPermRowColPerm {n : ℕ} (G : HardwareGraph (Fin n))
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) : Equiv.Perm (Fin n) := by
  classical exact if h : ∃ σ : Equiv.Perm (Fin n),
      applyRowOps n (naPermRowColOps G A) A = permMatrix n σ then h.choose else 1

private lemma naPermRowCol_of_loop {m : ℕ} {G : HardwareGraph (Fin m)}
    (hsymm : ∀ x y, G.weight x y = G.weight y x)
    (hw : ∀ x y, G.graph.Adj x y → 0 < G.weight x y ∧ G.weight x y < 1 / alphaFactor m)
    {k : ℕ} {active : Finset (Fin m)} {M : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hk : active.card ≤ k + 1) (hconn : (G.graph.induce (active : Set (Fin m))).Connected)
    (hred : IsPartiallyReduced active active M) {ops : List (Fin m × Fin m)}
    (hops : ops = naPermRowColLoop G k active active M) :
    let σ := if h : ∃ p : Equiv.Perm (Fin m), applyRowOps m ops M = permMatrix m p then
      h.choose else 1
    IsAllowedRowOps G.graph ops ∧ IsAllowedCNOTCircuit G.graph (synthesizeFromRowOps m ops) ∧
      applyRowOps m ops M = permMatrix m σ ∧
      ∃ S : SWAPCircuit m, SWAPCircuit.IsValid S ∧
        parityMatrix m (swapCircuit m S) = permMatrix m σ ∧
        parityMatrix m (synthesizeFromRowOps m ops ++ swapCircuit m S) = M ∧
        ∀ C : CNOTCircuit m, parityMatrix m C = M →
          evalCNOTCircuit m (synthesizeFromRowOps m ops ++ swapCircuit m S) =
              evalCNOTCircuit m C ∧
            cnotCircuitMatrix m (synthesizeFromRowOps m ops ++ swapCircuit m S) =
              cnotCircuitMatrix m C := by
  classical
  have hw_card : ∀ x y, G.graph.Adj x y →
      0 < G.weight x y ∧ G.weight x y < 1 / alphaFactor (Fintype.card (Fin m)) := by
    simpa only [Fintype.card_fin] using hw
  obtain ⟨hallow, σ₀, hσ₀⟩ := naPermRowColLoop_spec G hsymm hw_card k active active M hk hconn hred
  rw [← hops] at hallow hσ₀
  have hex : ∃ p : Equiv.Perm (Fin m), applyRowOps m ops M = permMatrix m p :=
    ⟨σ₀, by ext u j; rw [← applyRowOpList_fin_eq, hσ₀ u j, permMatrix_apply]⟩
  dsimp only; rw [dite_eq_left hex]
  obtain ⟨S, hS_val, hS_par⟩ := exists_swapCircuit_parityMatrix_eq_permMatrix m hex.choose
  obtain ⟨_, hpar, hsem⟩ := reverse_engineering_cnot_synthesis_up_to_perm ops M S hS_val
    (hex.choose_spec.trans hS_par.symm)
  exact ⟨hallow, (isAllowedRowOps_iff_isAllowedCNOTCircuit G.graph _).mp hallow, hex.choose_spec,
    S, hS_val, hS_par, hpar, hsem⟩

/-- End-to-end correctness of `NAPermRowCol` under an arbitrary connected-subregion qubit mapping
`Φ : QubitMap n (Fin m)`. -/
theorem naPermRowCol_mapped_correct {n m : ℕ} {G : HardwareGraph (Fin m)}
    (hsymm : ∀ x y, G.weight x y = G.weight y x)
    (hw : ∀ x y, G.graph.Adj x y → 0 < G.weight x y ∧ G.weight x y < 1 / alphaFactor m)
    {Φ : QubitMap n (Fin m)} (hΦ : Φ.IsConnectedSubregion G.graph)
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hA : IsUnit A) :
    IsAllowedRowOps G.graph (naPermRowColMappedOps G Φ A) ∧
      IsAllowedCNOTCircuit G.graph (synthesizeFromRowOps m (naPermRowColMappedOps G Φ A)) ∧
      applyRowOps m (naPermRowColMappedOps G Φ A) (mappedParityMatrix Φ A) =
        permMatrix m (naPermRowColMappedPerm G Φ A) ∧
      ∃ S : SWAPCircuit m, SWAPCircuit.IsValid S ∧
        parityMatrix m (swapCircuit m S) = permMatrix m (naPermRowColMappedPerm G Φ A) ∧
        parityMatrix m
          (synthesizeFromRowOps m (naPermRowColMappedOps G Φ A) ++ swapCircuit m S) =
            mappedParityMatrix Φ A ∧
        ∀ C : CNOTCircuit n, CNOTCircuit.IsValid C → parityMatrix n C = A →
          evalCNOTCircuit m
            (synthesizeFromRowOps m (naPermRowColMappedOps G Φ A) ++ swapCircuit m S) =
              evalCNOTCircuit m (mapCNOTCircuit Φ C) ∧
          cnotCircuitMatrix m
            (synthesizeFromRowOps m (naPermRowColMappedOps G Φ A) ++ swapCircuit m S) =
              cnotCircuitMatrix m (mapCNOTCircuit Φ C) := by
  have hcoe : ((Finset.univ.map Φ : Finset (Fin m)) : Set (Fin m)) = Set.range Φ := by ext; simp
  have hconn : (G.graph.induce (Finset.univ.map Φ : Set (Fin m))).Connected := by
    rw [hcoe]; exact QubitMap.isConnectedSubregion_iff.mp hΦ
  have hred : IsPartiallyReduced (Finset.univ.map Φ) (Finset.univ.map Φ)
      (mappedParityMatrix Φ A) := by
    rw [isPartiallyReduced_iff]
    refine ⟨(isUnit_mappedParityMatrix_iff Φ A).mpr hA, rfl, ?_, ?_, ?_⟩
    · intro u hu j hj
      have hju : j ∉ Set.range Φ := fun h ↦ hj (by simpa using h)
      have hu' : u ∈ Set.range Φ := by simpa using hu
      rw [mappedParityMatrix_apply_notMem_right Φ A hju]
      simp [show u ≠ j from fun e ↦ hju (e ▸ hu')]
    · intro u hu j hj
      have hu' : u ∉ Set.range Φ := fun h ↦ hu (by simpa using h)
      rw [mappedParityMatrix_apply_notMem_left Φ A hu']
      simp [show u ≠ j from fun e ↦ hu' (e.symm ▸ (by simpa using hj))]
    · intro u hu
      have hu' : u ∉ Set.range Φ := fun h ↦ hu (by simpa using h)
      refine ⟨u, ⟨hu, by simp [mappedParityMatrix_apply_notMem_left Φ A hu']⟩, fun j hj ↦ ?_⟩
      have h1 := hj.2; rw [mappedParityMatrix_apply_notMem_left Φ A hu'] at h1
      by_contra hju; simp [Ne.symm hju] at h1
  rcases naPermRowCol_of_loop hsymm hw (Nat.le_succ _) hconn hred
      (rfl : naPermRowColMappedOps G Φ A = _) with ⟨h1, h2, h3, S, hS1, hS2, hS3, hsem⟩
  exact ⟨h1, h2, h3, S, hS1, hS2, hS3, fun C hC_val hCA ↦
    hsem (mapCNOTCircuit Φ C) ((parityMatrix_mapCNOTCircuit Φ hC_val).trans (hCA ▸ rfl))⟩

private def induceUnivIso {V : Type*} (G : SimpleGraph V) : G ≃g G.induce Set.univ where
  toFun u := ⟨u, trivial⟩
  invFun u := u.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- End-to-end correctness of `NAPermRowCol` (`sec:algorithm`). -/
theorem naPermRowCol_correct {n : ℕ} {G : HardwareGraph (Fin n)} (hG : G.graph.Connected)
    (hsymm : ∀ x y, G.weight x y = G.weight y x)
    (hw : ∀ x y, G.graph.Adj x y → 0 < G.weight x y ∧ G.weight x y < 1 / alphaFactor n)
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hA : IsUnit A) :
    IsAllowedRowOps G.graph (naPermRowColOps G A) ∧
      IsAllowedCNOTCircuit G.graph (synthesizeFromRowOps n (naPermRowColOps G A)) ∧
      applyRowOps n (naPermRowColOps G A) A = permMatrix n (naPermRowColPerm G A) ∧
      ∃ S : SWAPCircuit n, SWAPCircuit.IsValid S ∧
        parityMatrix n (swapCircuit n S) = permMatrix n (naPermRowColPerm G A) ∧
        parityMatrix n (synthesizeFromRowOps n (naPermRowColOps G A) ++ swapCircuit n S) = A ∧
        ∀ C : CNOTCircuit n, parityMatrix n C = A →
          evalCNOTCircuit n (synthesizeFromRowOps n (naPermRowColOps G A) ++ swapCircuit n S) =
              evalCNOTCircuit n C ∧
          cnotCircuitMatrix n (synthesizeFromRowOps n (naPermRowColOps G A) ++ swapCircuit n S) =
              cnotCircuitMatrix n C :=
  naPermRowCol_of_loop hsymm hw (by simp)
    (by rw [Finset.coe_univ]; exact (induceUnivIso G.graph).connected_iff.mp hG)
    (by rw [isPartiallyReduced_iff]; exact ⟨hA, rfl, by simp, by simp, by simp⟩)
    (rfl : naPermRowColOps G A = _)

private lemma weight_lt_inv_alpha {n : ℕ} {G : HardwareGraph (Fin n)} {B : ℝ}
    (hbdd : G.HasBoundedPositiveWeights B) (hB : B < 4 / 5) :
    ∀ x y, G.graph.Adj x y → 0 < G.weight x y ∧ G.weight x y < 1 / alphaFactor n := fun _ _ hadj ↦
  ⟨hbdd.pos hadj, (lt_div_iff₀' (alphaFactor_pos n)).mpr
    (alphaFactor_mul_lt_one n _ (hbdd.pos hadj) ((hbdd.le hadj).trans_lt hB)).2⟩

/-- Corollary of `naPermRowCol_correct` under positive edge weights bounded by `B < 4 / 5`. -/
theorem naPermRowCol_correct_of_bounded {n : ℕ} {G : HardwareGraph (Fin n)} (hG : G.IsValid)
    {B : ℝ} (hbdd : G.HasBoundedPositiveWeights B) (hB : B < 4 / 5)
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hA : IsUnit A) :
    IsAllowedRowOps G.graph (naPermRowColOps G A) ∧
      IsAllowedCNOTCircuit G.graph (synthesizeFromRowOps n (naPermRowColOps G A)) ∧
      applyRowOps n (naPermRowColOps G A) A = permMatrix n (naPermRowColPerm G A) ∧
      ∃ S : SWAPCircuit n, SWAPCircuit.IsValid S ∧
        parityMatrix n (swapCircuit n S) = permMatrix n (naPermRowColPerm G A) ∧
        parityMatrix n (synthesizeFromRowOps n (naPermRowColOps G A) ++ swapCircuit n S) = A :=
  let ⟨h1, h2, h3, S, hS1, hS2, hS3, _⟩ := naPermRowCol_correct hG.connected hG.weight_symm
    (weight_lt_inv_alpha hbdd hB) hA
  ⟨h1, h2, h3, S, hS1, hS2, hS3⟩

/-- Corollary of `naPermRowCol_mapped_correct` under edge weights bounded by `B < 4 / 5`. -/
theorem naPermRowCol_mapped_correct_of_bounded {n m : ℕ} {G : HardwareGraph (Fin m)}
    (hG : G.IsValid) {B : ℝ} (hbdd : G.HasBoundedPositiveWeights B) (hB : B < 4 / 5)
    {Φ : QubitMap n (Fin m)} (hΦ : Φ.IsConnectedSubregion G.graph)
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hA : IsUnit A) :
    IsAllowedRowOps G.graph (naPermRowColMappedOps G Φ A) ∧
      IsAllowedCNOTCircuit G.graph (synthesizeFromRowOps m (naPermRowColMappedOps G Φ A)) ∧
      applyRowOps m (naPermRowColMappedOps G Φ A) (mappedParityMatrix Φ A) =
        permMatrix m (naPermRowColMappedPerm G Φ A) :=
  let ⟨h1, h2, h3, _⟩ := naPermRowCol_mapped_correct hG.weight_symm
    (weight_lt_inv_alpha hbdd hB) hΦ hA
  ⟨h1, h2, h3⟩

/-- Unconditional `NAPermRowCol` CNOT synthesis on IBM's fake Nairobi 7-qubit backend. -/
theorem naPermRowCol_ibmNairobi_correct {A : Matrix (Fin 7) (Fin 7) (ZMod 2)} (hA : IsUnit A) :
    IsAllowedRowOps ibmNairobi.graph (naPermRowColOps ibmNairobi A) ∧
      IsAllowedCNOTCircuit ibmNairobi.graph
        (synthesizeFromRowOps 7 (naPermRowColOps ibmNairobi A)) ∧
      applyRowOps 7 (naPermRowColOps ibmNairobi A) A =
        permMatrix 7 (naPermRowColPerm ibmNairobi A) ∧
      ∃ S : SWAPCircuit 7, SWAPCircuit.IsValid S ∧
        parityMatrix 7 (swapCircuit 7 S) = permMatrix 7 (naPermRowColPerm ibmNairobi A) ∧
        parityMatrix 7
          (synthesizeFromRowOps 7 (naPermRowColOps ibmNairobi A) ++ swapCircuit 7 S) = A :=
  naPermRowCol_correct_of_bounded ibmNairobi_isValid ibmNairobi_weights_bounded (by norm_num) hA

/-- Unconditional `NAPermRowCol` mapped CNOT synthesis on `{0, 1, 2, 3, 5}` of `ibmNairobi`. -/
theorem naPermRowCol_ibmNairobi_5qubit_correct {A : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    (hA : IsUnit A) :
    IsAllowedRowOps ibmNairobi.graph
        (naPermRowColMappedOps ibmNairobi nairobiConnected5QubitSubgraphMap A) ∧
      IsAllowedCNOTCircuit ibmNairobi.graph
        (synthesizeFromRowOps 7
          (naPermRowColMappedOps ibmNairobi nairobiConnected5QubitSubgraphMap A)) ∧
      applyRowOps 7 (naPermRowColMappedOps ibmNairobi nairobiConnected5QubitSubgraphMap A)
          (mappedParityMatrix nairobiConnected5QubitSubgraphMap A) =
        permMatrix 7 (naPermRowColMappedPerm ibmNairobi nairobiConnected5QubitSubgraphMap A) := by
  have hΦ : QubitMap.IsConnectedSubregion ibmNairobi.graph nairobiConnected5QubitSubgraphMap := by
    rw [QubitMap.isConnectedSubregion_iff]
    have h1 : (nairobiConnected5QubitSubgraphMap : Fin 5 → Fin 7) =
        inducedSubgraphMap ibmNairobi nairobiConnected5QubitSet ∘
          (finCongr card_nairobiConnected5QubitSet.symm) := rfl
    rw [h1, Set.range_comp, Equiv.range_eq_univ, Set.image_univ, inducedSubgraphMap_range]
    exact connected_ibmNairobi_induce_01235
  exact naPermRowCol_mapped_correct_of_bounded ibmNairobi_isValid ibmNairobi_weights_bounded
    (by norm_num) hΦ hA

/-- Unconditional `NAPermRowCol` CNOT synthesis on IBM's fake Guadalupe 16-qubit backend. -/
theorem naPermRowCol_ibmGuadalupe_correct {A : Matrix (Fin 16) (Fin 16) (ZMod 2)}
    (hA : IsUnit A) :
    IsAllowedRowOps ibmGuadalupe.graph (naPermRowColOps ibmGuadalupe A) ∧
      IsAllowedCNOTCircuit ibmGuadalupe.graph
        (synthesizeFromRowOps 16 (naPermRowColOps ibmGuadalupe A)) ∧
      applyRowOps 16 (naPermRowColOps ibmGuadalupe A) A =
        permMatrix 16 (naPermRowColPerm ibmGuadalupe A) ∧
      ∃ S : SWAPCircuit 16, SWAPCircuit.IsValid S ∧
        parityMatrix 16 (swapCircuit 16 S) = permMatrix 16 (naPermRowColPerm ibmGuadalupe A) ∧
        parityMatrix 16
          (synthesizeFromRowOps 16 (naPermRowColOps ibmGuadalupe A) ++ swapCircuit 16 S) = A :=
  naPermRowCol_correct_of_bounded ibmGuadalupe_isValid ibmGuadalupe_weights_bounded
    (by norm_num) hA

/-- Unconditional `NAPermRowCol` CNOT synthesis on IBM's fake Cairo 27-qubit backend. -/
theorem naPermRowCol_ibmCairo_correct {A : Matrix (Fin 27) (Fin 27) (ZMod 2)} (hA : IsUnit A) :
    IsAllowedRowOps ibmCairo.graph (naPermRowColOps ibmCairo A) ∧
      IsAllowedCNOTCircuit ibmCairo.graph
        (synthesizeFromRowOps 27 (naPermRowColOps ibmCairo A)) ∧
      applyRowOps 27 (naPermRowColOps ibmCairo A) A =
        permMatrix 27 (naPermRowColPerm ibmCairo A) ∧
      ∃ S : SWAPCircuit 27, SWAPCircuit.IsValid S ∧
        parityMatrix 27 (swapCircuit 27 S) = permMatrix 27 (naPermRowColPerm ibmCairo A) ∧
        parityMatrix 27
          (synthesizeFromRowOps 27 (naPermRowColOps ibmCairo A) ++ swapCircuit 27 S) = A :=
  naPermRowCol_correct_of_bounded ibmCairo_isValid ibmCairo_weights_bounded (by norm_num) hA

private def cycle4Edges : List (Fin 4 × Fin 4) := [(0, 1), (1, 2), (2, 3), (3, 0)]
private def cycle4ScaledEdges : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 5), (1, 2, 5), (2, 3, 50), (3, 0, 50)]

/-- Concrete 4-qubit cycle hardware graph `0 - 1 - 2 - 3 - 0` (`0.005` on `0-1-2`,
`0.05` on `0-3-2`). -/
noncomputable def cycle4DetourGraph : HardwareGraph (Fin 4) where
  graph := graphOfEdges cycle4Edges rfl
  weight := weightOfScaledEdges 1000 cycle4ScaledEdges

private def cycle4DetourTreeEdges : List (Fin 4 × Fin 4) := [(0, 1), (1, 2), (2, 3)]
private def cycle4DetourTreeVerts : List (Fin 4) := [0, 1, 2, 3]

/-- Spanning path subgraph `0 - 1 - 2 - 3` in `cycle4DetourGraph`. -/
noncomputable def cycle4DetourTree : cycle4DetourGraph.graph.Subgraph :=
  subgraphOfEdges cycle4DetourTreeVerts cycle4DetourTreeEdges
    (fun e he ↦ List.all_eq_true.mp
      (rfl : (cycle4DetourTreeEdges.all fun p ↦ adjOfEdges cycle4Edges p.1 p.2) = true) e he) rfl

/-- `cycle4DetourTree` is a tree subgraph of `cycle4DetourGraph`. -/
theorem cycle4DetourTree_isTree : cycle4DetourTree.coe.IsTree := by
  have hm : ∀ i : Fin 4, i ∈ cycle4DetourTree.verts := fun i ↦ by
    change i ∈ cycle4DetourTreeVerts; fin_cases i <;> decide
  have ha : ∀ u v : Fin 4, adjOfEdges cycle4DetourTreeEdges u v = true →
      cycle4DetourTree.coe.Adj ⟨u, hm u⟩ ⟨v, hm v⟩ := fun _ _ h ↦ h
  have hconn : cycle4DetourTree.coe.Connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨⟨0, hm 0⟩, fun ⟨v, _⟩ ↦ ?_⟩; fin_cases v
    exacts [⟨.nil⟩, ⟨Walk.cons (ha 0 1 rfl) .nil⟩,
      ⟨Walk.cons (ha 0 1 rfl) (Walk.cons (ha 1 2 rfl) .nil)⟩,
      ⟨Walk.cons (ha 0 1 rfl) (Walk.cons (ha 1 2 rfl) (Walk.cons (ha 2 3 rfl) .nil))⟩]
  rw [isTree_iff_connected_and_card]; refine ⟨hconn, ?_⟩
  have hvcard : Nat.card cycle4DetourTree.verts = 4 := by
    rw [Set.eq_univ_iff_forall.mpr hm, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
  have heset : cycle4DetourTree.edgeSet =
      (({s(0, 1), s(1, 2), s(2, 3)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4))) := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Subgraph.mem_edgeSet, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    change adjOfEdges cycle4DetourTreeEdges u v = true ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3)
    fin_cases u <;> fin_cases v <;> decide
  have hinj : Function.Injective (Sym2.map (Subtype.val : cycle4DetourTree.verts → Fin 4)) := by
    intro e₁ e₂ h; induction e₁ using Sym2.ind with | _ _ _ =>
    induction e₂ using Sym2.ind with | _ _ _ => simpa [Sym2.eq, Subtype.ext_iff] using h
  have hecard : Nat.card cycle4DetourTree.coe.edgeSet = 3 := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ hinj,
      cycle4DetourTree.image_coe_edgeSet_coe, heset, Set.ncard_coe_finset]; decide
  omega

/-- Noise-aware detour witness on `cycle4DetourGraph`: for `S₀ = {0, 3}` on `cycle4DetourTree`,
`naColumnWalkPass1` routes parity to Steiner node `2` via `0 → 1 → 2` at strictly lower
`rowOpsCost` than the noisy direct hop `3 → 2`. -/
theorem cycle4Detour_noise_aware_advantage :
    cycle4DetourGraph.IsValid ∧
      IsSteinerTreeSolution cycle4DetourGraph.graph (({0, 3} : Finset (Fin 4)) : Set (Fin 4))
        cycle4DetourTree ∧
      rowOpsCost cycle4DetourGraph.weight 4 ([(0, 1), (1, 2)] : List (Fin 4 × Fin 4)) <
        rowOpsCost cycle4DetourGraph.weight 4 ([(3, 2)] : List (Fin 4 × Fin 4)) ∧
      (1, 2) ∈ naColumnWalkPass1 cycle4DetourGraph.weight 4 {0, 3} cycle4DetourTree
        cycle4DetourTree_isTree ∧
      (3, 2) ∉ naColumnWalkPass1 cycle4DetourGraph.weight 4 {0, 3} cycle4DetourTree
        cycle4DetourTree_isTree := by
  have hsymm : ∀ u v : Fin 4, cycle4DetourGraph.weight u v = cycle4DetourGraph.weight v u :=
    fun u v ↦ by
      change (lookupScaledWeight cycle4ScaledEdges u.val v.val : ℝ) / 1000 =
        (lookupScaledWeight cycle4ScaledEdges v.val u.val : ℝ) / 1000
      rw [(by decide : ∀ x y : Fin 4, lookupScaledWeight cycle4ScaledEdges x.val y.val =
        lookupScaledWeight cycle4ScaledEdges y.val x.val) u v]
  have hbdd : cycle4DetourGraph.HasBoundedPositiveWeights (1 / 10) := fun u v hadj ↦ by
    obtain ⟨h1, h2⟩ := (by decide : ∀ x y : Fin 4, adjOfEdges cycle4Edges x y = true →
      0 < lookupScaledWeight cycle4ScaledEdges x.val y.val ∧
        lookupScaledWeight cycle4ScaledEdges x.val y.val ≤ 100) u v hadj
    change 0 < (lookupScaledWeight cycle4ScaledEdges u.val v.val : ℝ) / 1000 ∧
      (lookupScaledWeight cycle4ScaledEdges u.val v.val : ℝ) / 1000 ≤ 1 / 10
    have h2r : (lookupScaledWeight cycle4ScaledEdges u.val v.val : ℝ) ≤ 100 := by exact_mod_cast h2
    exact ⟨div_pos (Nat.cast_pos.mpr h1) (by norm_num),
      (div_le_iff₀ (by norm_num)).mpr (by linarith)⟩
  have hga : ∀ a b : Fin 4, adjOfEdges cycle4Edges a b = true → cycle4DetourGraph.graph.Adj a b :=
    fun _ _ h ↦ h
  have hconn : cycle4DetourGraph.graph.Connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨0, fun v ↦ ?_⟩; fin_cases v
    exacts [⟨.nil⟩, ⟨Walk.cons (hga 0 1 rfl) .nil⟩,
      ⟨Walk.cons (hga 0 1 rfl) (Walk.cons (hga 1 2 rfl) .nil)⟩,
      ⟨Walk.cons (hga 0 1 rfl) (Walk.cons (hga 1 2 rfl) (Walk.cons (hga 2 3 rfl) .nil))⟩]
  have hm : ∀ i : Fin 4, i ∈ cycle4DetourTree.verts := fun i ↦ by
    change i ∈ cycle4DetourTreeVerts; fin_cases i <;> decide
  have hst : IsSteinerTreeSolution cycle4DetourGraph.graph
      (({0, 3} : Finset (Fin 4)) : Set (Fin 4)) cycle4DetourTree := by
    rw [isSteinerTreeSolution_iff, isSteinerTree_iff]
    exact ⟨cycle4DetourTree_isTree, fun v _ ↦ hm v⟩
  have hwt : ∀ (u v : Fin 4) (k : ℕ), lookupScaledWeight cycle4ScaledEdges u.val v.val = k →
      cycle4DetourGraph.weight u v = (k : ℝ) / 1000 := fun u v k hk ↦ by
    change (lookupScaledWeight cycle4ScaledEdges u.val v.val : ℝ) / 1000 = _; rw [hk]
  have hw01 := hwt 0 1 5 rfl; have hw12 := hwt 1 2 5 rfl; have hw32 := hwt 3 2 50 rfl
  have halpha : alphaFactor 4 = 20 / 17 := by rw [alphaFactor_eq_div]; norm_num
  have hcost_lt :
      rowOpsCost cycle4DetourGraph.weight 4 ([(0, 1), (1, 2)] : List (Fin 4 × Fin 4)) <
        rowOpsCost cycle4DetourGraph.weight 4 ([(3, 2)] : List (Fin 4 × Fin 4)) := by
    rw [rowOpsCost_def, rowOpsCost_def]
    simp only [List.map_cons, List.map_nil, circuitCost_cons, circuitCost_nil, sub_zero, mul_one,
      hw01, hw12, hw32, halpha]; norm_num
  have hsub := hst.subset_verts
  have hwtT : ∀ x y, cycle4DetourTree.Adj x y →
      0 < cycle4DetourGraph.weight x y ∧ cycle4DetourGraph.weight x y < 1 / alphaFactor 4 :=
    fun x y hxy ↦ weight_lt_inv_alpha hbdd (by norm_num) x y (cycle4DetourTree.adj_sub hxy)
  have ha : ∀ u v : Fin 4, adjOfEdges cycle4DetourTreeEdges u v = true →
      cycle4DetourTree.coe.Adj ⟨u, hm u⟩ ⟨v, hm v⟩ := fun _ _ h ↦ h
  have hup : ∀ {u v : cycle4DetourTree.verts} (W : cycle4DetourTree.coe.Walk u v),
      W.IsPath → hst.isTree.uniquePath u v = W :=
    fun _ hW ↦ (hst.isTree.uniquePath_eq_of_isPath hW).symm
  have hp01 := hup (Walk.cons (ha 0 1 rfl) .nil) (by rw [Walk.isPath_def]; simp [Subtype.ext_iff])
  have hp02 := hup (Walk.cons (ha 0 1 rfl) (Walk.cons (ha 1 2 rfl) .nil))
    (by rw [Walk.isPath_def]; simp [Subtype.ext_iff])
  have hp32 := hup (Walk.cons (ha 3 2 rfl) .nil) (by rw [Walk.isPath_def]; simp [Subtype.ext_iff])
  have hp31 := hup (Walk.cons (ha 3 2 rfl) (Walk.cons (ha 1 2 rfl).symm .nil))
    (by rw [Walk.isPath_def]; simp [Subtype.ext_iff])
  have hopt0 : ∀ v : cycle4DetourTree.verts, v = ⟨1, hm 1⟩ ∨ v = ⟨2, hm 2⟩ →
      optColTerminal cycle4DetourGraph.weight 4 {0, 3} cycle4DetourTree
        cycle4DetourTree_isTree v = ⟨0, hm 0⟩ := fun v hv ↦ by
    have hspec := isCheapestColPath_iff.mp (optColTerminal_isCheapestColPath
      cycle4DetourGraph.weight 4 cycle4DetourTree_isTree (by simp) hsub v)
    rcases (by simpa using hspec.1 :
      (optColTerminal cycle4DetourGraph.weight 4 {0, 3} cycle4DetourTree
        cycle4DetourTree_isTree v).1 = 0 ∨
      (optColTerminal cycle4DetourGraph.weight 4 {0, 3} cycle4DetourTree
        cycle4DetourTree_isTree v).1 = 3) with h0 | h3
    · exact Subtype.ext h0
    · exfalso; have hle := hspec.2 ⟨0, hm 0⟩ (by simp)
      rw [show optColTerminal cycle4DetourGraph.weight 4 {0, 3} cycle4DetourTree
          cycle4DetourTree_isTree v = ⟨3, hm 3⟩ from Subtype.ext h3] at hle
      rcases hv with rfl | rfl
      · rw [treePathOps_def, treePathOps_def, hp01, hp31] at hle
        simp only [walkRowOps_cons, walkRowOps_nil, rowOpsCost_def, List.map_cons, List.map_nil,
          circuitCost_cons, circuitCost_nil, sub_zero, mul_one, hw01,
          (hsymm 1 2).symm.trans hw12, hw32, halpha] at hle; norm_num at hle
      · rw [treePathOps_def, treePathOps_def, hp02, hp32] at hle
        simp only [walkRowOps_cons, walkRowOps_nil] at hle; linarith [hcost_lt]
  refine ⟨HardwareGraph.isValid_of_hasBoundedPositiveWeights hconn hsymm hbdd (by norm_num),
    hst, hcost_lt, ?_, ?_⟩
  · rw [mem_naColumnWalkPass1_iff_exists_steiner_path cycle4DetourTree_isTree (by simp) hsub hwtT]
    refine ⟨⟨2, hm 2⟩, by simp, ?_⟩; rw [hopt0 ⟨2, hm 2⟩ (Or.inr rfl), treePathOps_def, hp02]; simp
  · rw [mem_naColumnWalkPass1_iff_exists_steiner_path cycle4DetourTree_isTree (by simp) hsub hwtT]
    rintro ⟨⟨vv, hvv⟩, hvS, he⟩
    have hv12 : (⟨vv, hvv⟩ : cycle4DetourTree.verts) = ⟨1, hm 1⟩ ∨
        (⟨vv, hvv⟩ : cycle4DetourTree.verts) = ⟨2, hm 2⟩ := by
      fin_cases vv <;> simp [Subtype.ext_iff] at hvS ⊢
    rw [hopt0 ⟨vv, hvv⟩ hv12] at he; rcases hv12 with h1 | h2
    · rw [h1, treePathOps_def, hp01] at he; simp at he
    · rw [h2, treePathOps_def, hp02] at he; simp at he

private def path3Edges : List (Fin 3 × Fin 3) := [(0, 1), (1, 2)]
private def path3G : SimpleGraph (Fin 3) := graphOfEdges path3Edges rfl
private def path3Matrix : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 1, 0; 0, 1, 0; 0, 1, 1]
private abbrev path3U : Set (Fin 3) := (Finset.univ : Finset (Fin 3))
private abbrev path3Ind : SimpleGraph ↥path3U := path3G.induce path3U
private def path3HW (w01 w12 : ℝ) : HardwareGraph (Fin 3) where
  graph := path3G
  weight u v := if s(u, v) = s(0, 1) then w01 else if s(u, v) = s(1, 2) then w12 else 0

private lemma path3G_adj_iff (u v : Fin 3) :
    path3G.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
  change adjOfEdges path3Edges u v = true ↔ _; fin_cases u <;> fin_cases v <;> decide

private lemma path3G_connected : path3G.Connected := by
  rw [connected_iff_exists_forall_reachable]; refine ⟨0, fun v ↦ ?_⟩; fin_cases v
  exacts [⟨.nil⟩, ⟨Walk.cons ((path3G_adj_iff 0 1).mpr (by decide)) .nil⟩,
    ⟨Walk.cons ((path3G_adj_iff 0 1).mpr (by decide))
      (Walk.cons ((path3G_adj_iff 1 2).mpr (by decide)) .nil)⟩]

private lemma path3G_induce_univ_noncut (x : ↥path3U) :
    IsNonCutVertex path3Ind x ↔ x.1 = 0 ∨ x.1 = 2 := by
  rcases x with ⟨v, hv⟩; fin_cases v
  · refine iff_of_true ((isNonCutVertex_iff.trans (connected_iff_exists_forall_reachable _)).mpr
      ⟨⟨⟨1, by simp⟩, by simp⟩, fun ⟨⟨y, _⟩, hne⟩ ↦ ?_⟩) (Or.inl rfl)
    fin_cases y
    · exact absurd (Subtype.ext rfl) hne
    · exact ⟨.nil⟩
    · refine ⟨Walk.cons ?_ .nil⟩; exact (path3G_adj_iff 1 2).mpr (by decide)
  · refine iff_of_false (fun hconn ↦ ?_) (by simp)
    rcases (isNonCutVertex_iff.mp hconn) ⟨⟨0, by simp⟩, by simp⟩ ⟨⟨2, by simp⟩, by simp⟩ with ⟨W⟩
    have h0 : ∀ {a b : ↥{u : ↥path3U | u ≠ ⟨1, hv⟩}},
        (path3Ind.induce {u | u ≠ ⟨1, hv⟩}).Walk a b → a.1.1 = 0 → b.1.1 = 0 := by
      intro a b p; induction p with
      | nil => exact id
      | @cons u v _ hadj _ _ =>
        intro hu0; exfalso; have h := (path3G_adj_iff u.1.1 v.1.1).mp hadj; rw [hu0] at h
        rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        exacts [v.2 (Subtype.ext h), (by decide : (0 : Fin 3) ≠ 1) h,
          (by decide : (0 : Fin 3) ≠ 1) h, (by decide : (0 : Fin 3) ≠ 2) h]
    exact (by decide : (2 : Fin 3) ≠ 0) (h0 W rfl)
  · refine iff_of_true ((isNonCutVertex_iff.trans (connected_iff_exists_forall_reachable _)).mpr
      ⟨⟨⟨0, by simp⟩, by simp⟩, fun ⟨⟨y, _⟩, hne⟩ ↦ ?_⟩) (Or.inr rfl)
    fin_cases y
    · exact ⟨.nil⟩
    · refine ⟨Walk.cons ?_ .nil⟩; exact (path3G_adj_iff 0 1).mpr (by decide)
    · exact absurd (Subtype.ext rfl) hne

private lemma path3_mem_minWeightPivotRows (x : ↥path3U) :
    x ∈ minWeightPivotRows path3Ind (path3Matrix.submatrix Subtype.val id) ↔
      x.1 = 0 ∨ x.1 = 2 := by
  have hw2 : ∀ u : ↥path3U, u.1 = 0 ∨ u.1 = 2 →
      rowHammingWeight (path3Matrix.submatrix Subtype.val id) u = 2 := by
    rintro ⟨u, _⟩ hu; rw [rowHammingWeight_apply]; simp only [Matrix.submatrix_apply, id_eq]
    rcases hu with rfl | rfl
    exacts [(by decide : (Finset.univ.filter fun j : Fin 3 ↦ path3Matrix 0 j ≠ 0).card = 2),
      (by decide : (Finset.univ.filter fun j : Fin 3 ↦ path3Matrix 2 j ≠ 0).card = 2)]
  rw [mem_minWeightPivotRows_iff, path3G_induce_univ_noncut]
  exact ⟨And.left, fun hx ↦ ⟨hx, fun r' hr' ↦ by
    rw [hw2 x hx, hw2 r' ((path3G_induce_univ_noncut r').mp hr')]⟩⟩

private lemma path3_avgIncidentWeight (w : Fin 3 → Fin 3 → ℝ) (u : ↥path3U)
    (hu : u.1 = 0 ∨ u.1 = 2) : avgIncidentWeight path3Ind (fun x y ↦ w x.1 y.1) u = w u.1 1 := by
  classical
  rw [avgIncidentWeight_def]
  have hnb : path3Ind.neighborFinset u = {⟨1, by simp⟩} := by
    ext ⟨v, _⟩; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Subtype.ext_iff]
    change path3G.Adj u.1 v ↔ v = 1; rw [path3G_adj_iff]
    rcases hu with h0 | h2 <;> [rw [h0]; rw [h2]] <;> fin_cases v <;> decide
  simp [SimpleGraph.degree, hnb]

private lemma path3_minWeightTree_verts {w : Fin 3 → Fin 3 → ℝ} (hsymm : ∀ x y, w x y = w y x)
    (hw01 : 0 < w 0 1) (hw12 : 0 < w 1 2) {r : Fin 3} (hr : r = 0 ∨ r = 2) :
    (minWeightSteinerTreeInActive path3G w Finset.univ {r, 1}).verts = {r, 1} := by
  classical
  have hconn : path3Ind.Connected := by
    rw [path3Ind, path3U, Finset.coe_univ]
    exact (induceUnivIso path3G).connected_iff.mp path3G_connected
  set T := minWeightSteinerTreeInActive path3G w Finset.univ {r, 1}
  obtain ⟨hT_st, _, hT_min⟩ := minWeightSteinerTreeInActive_spec path3G w hconn (by simp)
  have hr1_ne : r ≠ 1 := by rcases hr with rfl | rfl <;> decide
  let Tcand : path3G.Subgraph :=
    { verts := {r, 1}, Adj := fun u v ↦ (u = r ∧ v = 1) ∨ (u = 1 ∧ v = r)
      adj_sub := fun h ↦ (path3G_adj_iff _ _).mpr
        (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr with rfl | rfl <;> decide)
      edge_vert := fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      symm := ⟨fun _ _ h ↦ h.elim (fun ⟨a, b⟩ ↦ .inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ .inl ⟨b, a⟩)⟩ }
  have hTcand_ef : Tcand.edgeFinset' = {s(r, 1)} := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Subgraph.mem_edgeFinset', Subgraph.mem_edgeSet, Finset.mem_singleton, Sym2.eq_iff]
    rfl
  have hTcand_st :
      IsSteinerTreeSolution path3G (({r, 1} : Finset (Fin 3)) : Set (Fin 3)) Tcand := by
    rw [isSteinerTreeSolution_iff, isSteinerTree_iff]; refine ⟨?_, by simp [Tcand]⟩
    rw [isTree_iff_connected_and_card]; refine ⟨?_, ?_⟩
    · rw [connected_iff_exists_forall_reachable]; refine ⟨⟨r, by simp [Tcand]⟩, fun ⟨_, hv⟩ ↦ ?_⟩
      rcases hv with rfl | rfl; exacts [⟨.nil⟩, ⟨Walk.cons (Or.inl ⟨rfl, rfl⟩) .nil⟩]
    · have hvc : Nat.card Tcand.verts = 2 := (Nat.card_coe_set_eq _).trans (Set.ncard_pair hr1_ne)
      have hec : Nat.card Tcand.coe.edgeSet = 1 := by
        rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _
          (Sym2.map.injective (f := (Subtype.val : Tcand.verts → Fin 3)) Subtype.val_injective),
          Tcand.image_coe_edgeSet_coe, ← Tcand.coe_edgeFinset', hTcand_ef, Finset.coe_singleton,
          Set.ncard_singleton]
      omega
  have hle : weightedSteinerCost w T ≤ w r 1 :=
    (by rw [weightedSteinerCost_apply, hTcand_ef, Finset.sum_singleton,
      sym2Weight_mk_of_symm hsymm] : weightedSteinerCost w Tcand = w r 1) ▸
      hT_min Tcand (by simp) hTcand_st
  let o : Fin 3 := if r = 0 then 2 else 0
  have ho_not : o ∉ T.verts := fun ho_mem ↦ by
    have hadj_leaf : ∀ x : Fin 3, (x = 0 ∨ x = 2) → x ∈ T.verts → s(x, 1) ∈ T.edgeFinset' := by
      intro x hx hx_mem
      rcases hT_st.isTree.connected ⟨x, hx_mem⟩ ⟨1, hT_st.subset_verts (by simp)⟩ with ⟨W⟩
      cases W with
      | nil => exact absurd hx (by decide)
      | @cons _ y _ hadj _ =>
        have hy1 : y.1 = 1 := by
          have h := (path3G_adj_iff x y.1).mp (T.adj_sub hadj)
          rcases hx with rfl | rfl <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          all_goals first | exact h2 | exact absurd h1 (by decide)
        rw [Subgraph.mem_edgeFinset', Subgraph.mem_edgeSet]; exact hy1 ▸ hadj
    have hsub_e : ({s(r, 1), s(o, 1)} : Finset (Sym2 (Fin 3))) ⊆ T.edgeFinset' := fun e he ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      exact he.elim (· ▸ hadj_leaf r hr (hT_st.subset_verts (by simp)))
        (· ▸ hadj_leaf o (by rcases hr with rfl | rfl <;> simp [o]) ho_mem)
    have hnn : ∀ e ∈ T.edgeFinset', 0 ≤ sym2Weight w e := fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
      rw [sym2Weight_mk_of_symm hsymm]
      rcases (path3G_adj_iff u v).mp (T.adj_sub (Subgraph.mem_edgeFinset'.mp he)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hw01.le, by rw [hsymm]; exact hw01.le, hw12.le, by rw [hsymm]; exact hw12.le]
    have hsum_le : w r 1 + w o 1 ≤ weightedSteinerCost w T := by
      rw [← sym2Weight_mk_of_symm hsymm r 1, ← sym2Weight_mk_of_symm hsymm o 1,
        weightedSteinerCost_apply, ← Finset.sum_pair (by rcases hr with rfl | rfl <;> decide)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_e fun e he _ ↦ hnn e he
    have ho_pos : 0 < w o 1 := by
      rcases hr with rfl | rfl
      exacts [by simpa [o, hsymm 2 1] using hw12, by simpa [o] using hw01]
    linarith
  ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun hv ↦ by rcases hv with rfl | rfl <;> exact hT_st.subset_verts (by simp)⟩
  rcases hr with rfl | rfl <;> fin_cases v <;> first | exact Or.inl rfl | exact Or.inr rfl |
    exact absurd hv ho_not

private lemma head?_naRowWalkOps_of_two_verts {G : SimpleGraph (Fin 3)} {w : Fin 3 → Fin 3 → ℝ}
    {S₁ : Finset (Fin 3)} {T : G.Subgraph} (hT : T.coe.IsTree) {r a : Fin 3} (hra : r ≠ a)
    (hS₁ : S₁ = {r, a}) (hverts : T.verts = {r, a}) (hr : r ∈ T.verts) :
    (naRowWalkOps w 3 S₁ T hT ⟨r, hr⟩).head? = some (a, r) := by
  classical
  rw [naRowWalkOps_def, ite_eq_right_iff.mpr fun h ↦ by rw [hS₁, Finset.card_pair hra] at h; omega]
  have hpass1 : naRowWalkPass1 w 3 S₁ T hT = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp ↦ by
    obtain ⟨hp1, _, hnotS⟩ := naRowWalkPass1_endpoints_mem w 3 S₁ T hT p hp
    rw [hverts] at hp1; rw [hS₁] at hnotS; exact hnotS (by simpa using hp1)
  rw [hpass1, List.nil_append]
  have hne : rowWalkPass2 T hT ⟨r, hr⟩ ≠ [] := fun hnil ↦ by
    let N : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun u _ ↦ if u = a then 1 else 0
    have hroot := applyRowOpList_rowWalkPass2_root T hT ⟨r, hr⟩ N 0
    rw [hnil, applyRowOpList_nil, show Finset.univ.filter (· ∈ T.verts) = {r, a} by
      ext u; simp [hverts], Finset.sum_pair hra] at hroot; simp [N, hra] at hroot
  cases hlist : rowWalkPass2 T hT ⟨r, hr⟩ with
  | nil => exact absurd hlist hne
  | cons p rest =>
    have hp_mem : p ∈ rowWalkPass2 T hT ⟨r, hr⟩ := hlist ▸ List.mem_cons_self
    obtain ⟨hp1_v, hp2_v, hp1_ne⟩ := rowWalkPass2_endpoints_mem T hT ⟨r, hr⟩ p hp_mem
    have hadj : G.Adj p.1 p.2 :=
      (isAllowedRowOps_iff.mp (rowWalkPass2_allowed T hT ⟨r, hr⟩)) p hp_mem
    rw [hverts] at hp1_v hp2_v
    have hp1 : p.1 = a := hp1_v.elim (fun h ↦ absurd h hp1_ne) id
    exact congrArg some (Prod.ext hp1 (hp2_v.elim id fun h ↦ absurd (hp1.trans h.symm) hadj.ne))

private lemma path3_naPermRowColOps_head? {G : HardwareGraph (Fin 3)} (hgr : G.graph = path3G)
    (hsymm : ∀ x y, G.weight x y = G.weight y x) (hbdd : G.HasBoundedPositiveWeights (1 / 10))
    {r : Fin 3} (hr : r = 0 ∨ r = 2)
    (hwlt : G.weight r 1 < G.weight (if r = 0 then 2 else 0) 1) :
    (naPermRowColOps G path3Matrix).head? = some (1, r) := by
  have hA : IsUnit path3Matrix := ⟨⟨path3Matrix, path3Matrix, by decide, by decide⟩, rfl⟩
  have hw_card : ∀ x y, G.graph.Adj x y →
      0 < G.weight x y ∧ G.weight x y < 1 / alphaFactor (Fintype.card (Fin 3)) := by
    simpa only [Fintype.card_fin] using weight_lt_inv_alpha hbdd (by norm_num)
  have hconn : (G.graph.induce path3U).Connected := by
    rw [path3U, Finset.coe_univ, hgr]
    exact (induceUnivIso path3G).connected_iff.mp path3G_connected
  have hred : IsPartiallyReduced Finset.univ Finset.univ path3Matrix := by
    rw [isPartiallyReduced_iff]; exact ⟨hA, rfl, by simp, by simp, by simp⟩
  have hloop := naPermRowColLoop_succ G 2 Finset.univ Finset.univ path3Matrix hsymm hw_card
    hconn (by simp) hred
  dsimp only at hloop; rw [naPermRowColOps, hloop]
  set step := naPermRowColStep G hw_card hconn (by simp) hred
  obtain ⟨hr_act, hr_mem, _, hcol_mem, _, ⟨_, _, hcolOps⟩, ⟨hrowTree, hT₁, hr₁, hrowOps⟩,
    _, _, _⟩ := naPermRowColStep_spec hsymm hw_card hconn (by simp) hred
  have hr_eq : step.pivotRow = r := by
    rw [mem_naPivotRows_iff] at hr_mem
    have hmw : step.pivotRow = 0 ∨ step.pivotRow = 2 := by
      have := hr_mem.1; rw [hgr] at this
      exact (path3_mem_minWeightPivotRows ⟨step.pivotRow, Finset.mem_coe.mpr hr_act⟩).mp this
    by_contra hne
    have hother : step.pivotRow = if r = 0 then 2 else 0 := by
      rcases hr with rfl | rfl <;> rcases hmw with h | h <;> simp_all
    have hle := hr_mem.2 ⟨r, by simp⟩
      (by rw [hgr]; exact (path3_mem_minWeightPivotRows ⟨r, by simp⟩).mpr hr)
    rw [hgr, path3_avgIncidentWeight G.weight ⟨step.pivotRow, Finset.mem_coe.mpr hr_act⟩ hmw,
      path3_avgIncidentWeight G.weight ⟨r, by simp⟩ hr] at hle
    dsimp only at hle; rw [hother] at hle; linarith
  have hcol_eq : step.pivotCol = r := by
    let Msub := path3Matrix.submatrix (Subtype.val : ↥path3U → Fin 3) id
    have hunit_ne : ((candidatePivotCols Msub ⟨step.pivotRow, Finset.mem_coe.mpr hr_act⟩).filter
        fun c ↦ colHammingWeight Msub c = 1).Nonempty := by
      refine ⟨r, Finset.mem_filter.mpr ⟨mem_candidatePivotCols_iff.mpr ?_, ?_⟩⟩
      · simp only [Msub, Matrix.submatrix_apply, id_eq, hr_eq]; rcases hr with rfl | rfl <;> decide
      · rw [colHammingWeight_apply, Finset.card_eq_one]; refine ⟨⟨r, by simp⟩, ?_⟩
        ext ⟨u, _⟩; rw [Finset.mem_filter, Finset.mem_singleton, Subtype.ext_iff]
        simp only [Finset.mem_univ, true_and, Msub, Matrix.submatrix_apply, id_eq]
        rcases hr with rfl | rfl <;> fin_cases u <;> decide
    dsimp only [naPivotCols] at hcol_mem
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hunit_ne h] at hcol_mem
    rcases Finset.mem_filter.mp hcol_mem with ⟨hc0, hc1⟩
    have hc0' := mem_candidatePivotCols_iff.mp hc0
    dsimp only [Matrix.submatrix_apply, id_eq] at hc0'; rw [hr_eq] at hc0'
    have hc1_ne1 : step.pivotCol ≠ 1 := fun h1 ↦ by
      rw [h1, colHammingWeight_apply] at hc1
      exact (by decide : (0 : Fin 3) ≠ 1) (congrArg Subtype.val (Finset.card_le_one.mp hc1.le
        ⟨0, by simp⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
        ⟨1, by simp⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)))
    generalize step.pivotCol = c at hc0' hc1_ne1 ⊢
    rcases hr with rfl | rfl <;> fin_cases c
    exacts [rfl, absurd rfl hc1_ne1, absurd hc0' (by decide),
      absurd hc0' (by decide), absurd rfl hc1_ne1, rfl]
  have hS₀_eq : (Finset.univ.filter fun u ↦ path3Matrix u step.pivotCol ≠ 0) = {r} := by
    rw [hcol_eq]; rcases hr with rfl | rfl <;> decide
  have hcolOps_nil : step.colOps = [] := by rw [hcolOps, naColumnWalkOps_def, hS₀_eq]; simp
  have hS₁_eq : rowReductionTerminals (applyRowOpList step.colOps path3Matrix) Finset.univ
      step.pivotCol = {r, 1} := by
    rw [hcolOps_nil, applyRowOpList_nil, hcol_eq]
    exact ((existsUnique_rowReductionTerminals (active := Finset.univ) (activeCols := Finset.univ)
      (r := r) (col := r) hA (Finset.mem_univ r)
      (fun u ↦ by rcases hr with rfl | rfl <;> fin_cases u <;> decide) (by simp) (by simp)).2 {r, 1}
      (fun j ↦ by rcases hr with rfl | rfl <;> fin_cases j <;> decide)).symm
  have hverts : step.rowTree.verts = {r, 1} := by
    rw [hrowTree, hS₁_eq, hgr]
    exact path3_minWeightTree_verts hsymm
      (hbdd 0 1 (hgr ▸ (path3G_adj_iff 0 1).mpr (by decide))).1
      (hbdd 1 2 (hgr ▸ (path3G_adj_iff 1 2).mpr (by decide))).1 hr
  have hrow_head : step.rowOps.head? = some (1, r) := by
    rw [hrowOps, (Subtype.ext hr_eq : (⟨step.pivotRow, hr₁⟩ : step.rowTree.verts) =
      ⟨r, hr_eq ▸ hr₁⟩)]
    exact head?_naRowWalkOps_of_two_verts (w := G.weight) hT₁
      (by rcases hr with rfl | rfl <;> decide) hS₁_eq hverts (hr_eq ▸ hr₁)
  rw [NAPermRowColStep.ops_def, hcolOps_nil, List.nil_append]
  cases hro : step.rowOps with | nil => simp [hro] at hrow_head | cons hd tl => simp_all

/-- Weight-sensitivity of `NAPermRowCol`: on the 3-qubit path `P₃` with flipped edge weights
`(0.01, 0.05)` vs. `(0.05, 0.01)` and the same invertible parity matrix, `naPermRowColOps` emits
distinct CNOT sequences. -/
theorem naPermRowColOps_weight_sensitive :
    ∃ (G₁ G₂ : HardwareGraph (Fin 3)) (A : Matrix (Fin 3) (Fin 3) (ZMod 2)),
      G₁.IsValid ∧ G₂.IsValid ∧ G₁.graph = G₂.graph ∧ IsUnit A ∧
        naPermRowColOps G₁ A ≠ naPermRowColOps G₂ A := by
  let G₁ := path3HW (1 / 100) (5 / 100); let G₂ := path3HW (5 / 100) (1 / 100)
  have hsymm : ∀ a b x y, (path3HW a b).weight x y = (path3HW a b).weight y x := fun _ _ _ _ ↦ by
    simp only [path3HW, Sym2.eq_swap]
  have hbdd : ∀ {a b : ℝ}, 0 < a → a ≤ 1 / 10 → 0 < b → b ≤ 1 / 10 →
      (path3HW a b).HasBoundedPositiveWeights (1 / 10) := fun ha0 ha1 hb0 hb1 u v hadj ↦ by
    rcases (path3G_adj_iff u v).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [path3HW, Sym2.eq_swap, ↓reduceIte,
        show s((1 : Fin 3), (2 : Fin 3)) ≠ s(0, 1) by decide] <;>
      first | exact ⟨ha0, ha1⟩ | exact ⟨hb0, hb1⟩
  have hb1 : G₁.HasBoundedPositiveWeights (1 / 10) :=
    hbdd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb2 : G₂.HasBoundedPositiveWeights (1 / 10) :=
    hbdd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hh1 := path3_naPermRowColOps_head? (G := G₁) rfl (hsymm _ _) hb1
    (Or.inl rfl) (by simp [G₁, path3HW]; norm_num)
  have hh2 := path3_naPermRowColOps_head? (G := G₂) rfl (hsymm _ _) hb2
    (Or.inr rfl) (by simp [G₂, path3HW]; norm_num)
  have hv := fun {G : HardwareGraph (Fin 3)} (hg : G.graph = path3G)
      (hs : ∀ x y, G.weight x y = G.weight y x) (hb : G.HasBoundedPositiveWeights (1 / 10)) ↦
    HardwareGraph.isValid_of_hasBoundedPositiveWeights (hg ▸ path3G_connected) hs hb (by norm_num)
  refine ⟨G₁, G₂, path3Matrix, hv rfl (hsymm _ _) hb1, hv rfl (hsymm _ _) hb2,
    rfl, ⟨⟨path3Matrix, path3Matrix, by decide, by decide⟩, rfl⟩, fun heq ↦ ?_⟩
  have := congrArg List.head? heq; rw [hh1, hh2] at this
  exact (by decide : some ((1 : Fin 3), (0 : Fin 3)) ≠ some (1, 2)) this

/-- Separation between noise-aware `NAPermRowCol` and unweighted `PermRowCol`: there exists a valid
hardware graph and invertible parity matrix on which `naPermRowColOps` differs from `permRowColOps`.
-/
theorem exists_naPermRowColOps_ne_permRowColOps :
    ∃ (G : HardwareGraph (Fin 3)) (A : Matrix (Fin 3) (Fin 3) (ZMod 2)),
      G.IsValid ∧ IsUnit A ∧ naPermRowColOps G A ≠ permRowColOps G.graph A := by
  obtain ⟨G₁, G₂, A, hG₁, hG₂, hgr, hA, hne⟩ := naPermRowColOps_weight_sensitive
  by_cases h : naPermRowColOps G₁ A = permRowColOps G₁.graph A
  · exact ⟨G₂, A, hG₂, hA, fun h2 ↦ hne (h.trans (hgr ▸ h2.symm))⟩
  · exact ⟨G₁, A, hG₁, hA, h⟩

end NAPermRowColSynthesis
end
end Papers.arxiv_2405_19891
