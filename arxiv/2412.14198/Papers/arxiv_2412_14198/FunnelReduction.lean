module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernestine Großmann, Kenneth Langedal,
   Christian Schulz, "Accelerating Reductions Using Graph Neural Networks and a New Concurrent
   Local Search for the Maximum Weight Independent Set Problem", arXiv:2412.14198 (v1),
   https://arxiv.org/abs/2412.14198v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14198.Defs
public import PaperLib.Combinatorics.SimpleGraph.SimplicialTransfer

/-!
# Weighted Funnel Data Reduction for MWIS (`arXiv:2412.14198v1`)

Formalization of the **Weighted Funnel** reduction (`red:wFunnel`) and its extended weighted
struction derivation (`lem:struction`) from Section 4.1 of Großmann, Langedal, and Schulz
(`arXiv:2412.14198v1`), proved on canonical `SimpleGraph` carriers under standard Lean axioms.

## Main declarations

- **Funnel pattern & struction derivation**: `IsUVFunnel`, `funnelActiveNeighbors`,
  `coe_funnelActiveNeighbors_subset`, `isClique_funnelActiveNeighbors`, `lem_struction`,
  `lem_struction_reconstruct`, `exists_isMaxWeightIndepSet_mem_or_mem_of_isUVFunnel`,
  `mem_structionNodes_iff_of_isUVFunnel`.
- **Weighted Funnel Case 1 (`ω u ≤ ω v`)**: `FunnelGeVertex`, `weightedFunnelGeGraph`,
  `weightedFunnelGeGraph_adj_of_mem_funnelActiveNeighbors`, `weightedFunnelGeWeight`,
  `weightedFunnelGeReconstruct`, `extendedStructionGraphFunnelGeIso`,
  `weightedFunnelGeWeight_comp_iso`, `maxIndepWeight_eq_weightedFunnelGeGraph_add`,
  `isMaxWeightIndepSet_weightedFunnelGeReconstruct`.
- **Weighted Funnel Case 2 (`ω v < ω u`) & Figure 2 (`tikz/wFunnel.tex`)**: `FunnelLtVertex`,
  `funnelLtVertexU`, `weightedFunnelLtGraph`, `weightedFunnelLtGraph_domination`,
  `weightedFunnelLtWeight`, `weightedFunnelLtReconstruct`,
  `maxIndepWeight_eq_weightedFunnelLtGraph_add`, `isMaxWeightIndepSet_weightedFunnelLtReconstruct`,
  `fig2FunnelGraph`, `fig2FunnelWeightGe`, `fig2FunnelWeightLt`, `fig2Funnel_verification`.

## Source correspondence

- `tex_subfiles/41_reduction_rules.tex`: `$u$-$v$-funnel`
  (line 124), Reduction `red:wFunnel` (lines 128–134, 152–165; `weightedFunnelLtReconstruct`
  handles both `I' ∩ N(v) = ∅` and complementary `I' ∩ N(v) ≠ ∅` Case 2 branches), Lemma
  `lem:struction` (lines 145–150), and `tikz/wFunnel.tex`.
-/

public section
namespace Papers.arxiv_2412_14198
open SimpleGraph
variable {V : Type*}

/-! ### 1. Funnel Pattern, Active Neighbors, and Struction Node Classification -/

/-- Vertices `u, v` form a **$u$-$v$-funnel** (`41_reduction_rules.tex`, line 124). -/
def IsUVFunnel (G : SimpleGraph V) (u v : V) : Prop :=
  G.Adj v u ∧ G.IsClique (G.neighborSet v \ {u})
lemma isUVFunnel_def (G : SimpleGraph V) (u v : V) :
    IsUVFunnel G u v = (G.Adj v u ∧ G.IsClique (G.neighborSet v \ {u})) := by rfl
@[simp, grind =] lemma isUVFunnel_iff (G : SimpleGraph V) (u v : V) :
    IsUVFunnel G u v ↔ G.Adj v u ∧ G.IsClique (G.neighborSet v \ {u}) := by rfl
/-- Active funnel neighborhood $N'(v)$ (`41_reduction_rules.tex`, line 129). -/
noncomputable def funnelActiveNeighbors [Fintype V] (G : SimpleGraph V) (ω : V → ℝ)
    (u v : V) : Finset V :=
  @Finset.filter V (fun x ↦ x ∈ G.neighborSet v \ G.closedNeighborSet u ∧ ω v < ω x + ω u)
    (Classical.decPred _) Finset.univ
lemma funnelActiveNeighbors_def [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u v : V) :
    funnelActiveNeighbors G ω u v = @Finset.filter V
      (fun x ↦ x ∈ G.neighborSet v \ G.closedNeighborSet u ∧ ω v < ω x + ω u)
      (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] lemma mem_funnelActiveNeighbors [Fintype V] (G : SimpleGraph V) (ω : V → ℝ)
    (u v x : V) : x ∈ funnelActiveNeighbors G ω u v ↔
      (G.Adj v x ∧ x ≠ u ∧ ¬ G.Adj u x) ∧ ω v < ω x + ω u := by
  simp [funnelActiveNeighbors_def, mem_closedNeighborSet, not_or]
/-- Every active neighbor lies in `G.neighborSet v \ G.closedNeighborSet u`. -/
theorem coe_funnelActiveNeighbors_subset [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u v : V) :
    (funnelActiveNeighbors G ω u v : Set V) ⊆ G.neighborSet v \ G.closedNeighborSet u := by
  intro x hx; obtain ⟨⟨hadjvx, hxu, hnadj⟩, _⟩ := (mem_funnelActiveNeighbors G ω u v x).mp hx
  exact ⟨hadjvx, by simp [mem_closedNeighborSet, hxu, hnadj]⟩
/-- For a $u$-$v$-funnel, `funnelActiveNeighbors G ω u v` forms a clique in `G`. -/
theorem isClique_funnelActiveNeighbors [Fintype V] {G : SimpleGraph V} (ω : V → ℝ) {u v : V}
    (hfun : IsUVFunnel G u v) : G.IsClique (funnelActiveNeighbors G ω u v : Set V) :=
  fun a ha b hb ↦ hfun.2 ⟨((mem_funnelActiveNeighbors G ω u v a).mp ha).1.1,
    ((mem_funnelActiveNeighbors G ω u v a).mp ha).1.2.1⟩
    ⟨((mem_funnelActiveNeighbors G ω u v b).mp hb).1.1,
      ((mem_funnelActiveNeighbors G ω u v b).mp hb).1.2.1⟩
/-- **Lemma `lem:struction`** (`41_reduction_rules.tex`, lines 145–150, Gellner et al.). -/
theorem lem_struction [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (v : V) : G.maxIndepWeight ω =
    (G.extendedStructionGraph ω v).maxIndepWeight (extendedStructionWeight ω v) + ω v :=
  G.maxIndepWeight_eq_extendedStructionGraph_add ω v
/-- Exact MWIS solution reconstruction accompanying Lemma `lem:struction`. -/
theorem lem_struction_reconstruct [Finite V] {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    {I' : Finset (StructionVertex G ω v)}
    (hI' : (G.extendedStructionGraph ω v).IsMaxWeightIndepSet (extendedStructionWeight ω v) I') :
    G.IsMaxWeightIndepSet ω (structionReconstruct I') ∧
      vertexSetWeight ω (structionReconstruct I') =
      vertexSetWeight (extendedStructionWeight ω v) I' + ω v :=
  G.isMaxWeightIndepSet_structionReconstruct hI'
/-- **Funnel MWIS dichotomy** (`41_reduction_rules.tex`, line 153). -/
theorem exists_isMaxWeightIndepSet_mem_or_mem_of_isUVFunnel [Finite V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V} (hfun : IsUVFunnel G u v) (hωv : 0 ≤ ω v)
    (hle : ∀ x ∈ G.neighborSet v \ {u}, ω x ≤ ω v) :
    ∃ I : Finset V, G.IsMaxWeightIndepSet ω I ∧ (u ∈ I ∨ v ∈ I) := by
  classical
  have : Fintype V := Fintype.ofFinite V; obtain ⟨I₀, hI₀, _⟩ := G.exists_isMaxWeightIndepSet ω
  by_cases hu : u ∈ I₀; · exact ⟨I₀, hI₀, Or.inl hu⟩
  let v' : {y : V // y ≠ u} := ⟨v, G.ne_of_adj hfun.1⟩
  have : Fintype {y : V // y ≠ u} := Fintype.ofFinite _
  have : Fintype {x : {y : V // y ≠ u} // x ∉ (G.deleteVertex u).closedNeighborSet v'} :=
    Fintype.ofFinite _
  have hv'_simp : (G.deleteVertex u).IsSimplicial v' := isSimplicial_iff.mpr
    fun a ha b hb hab ↦ hfun.2 ⟨ha, a.2⟩ ⟨hb, b.2⟩ (fun h ↦ hab (Subtype.ext h))
  obtain ⟨J, hJ, hJmax⟩ := ((G.deleteVertex u).deleteClosedNeighborhood
    v').exists_isMaxWeightIndepSet ((ω ∘ Subtype.val) ∘ Subtype.val)
  exact ⟨liftDeleteVertex (reconstructIncludeVertex v' J),
    isMaxWeightIndepSet_liftDeleteVertex_of_exists_notMem ⟨I₀, hI₀, hu⟩ <|
      ((G.deleteVertex u).isMaxWeightIndepSet_iff_isIndepSet_and_vertexSetWeight_eq _ _).mpr
        ⟨isIndepSet_reconstructIncludeVertex hJ.isIndepSet, by
          rw [vertexWeight_reconstructIncludeVertex, hJmax]
          exact (maxIndepWeight_eq_deleteClosedNeighborhood_add_of_isSimplicial
            (ω := ω ∘ Subtype.val) hv'_simp hωv fun y hy ↦ hle y.1 ⟨hy, y.2⟩).symm⟩,
    Or.inr (mem_liftDeleteVertex.mpr ⟨v', mem_reconstructIncludeVertex.mpr (Or.inl rfl), rfl⟩)⟩

/-- **Funnel struction node classification** (`41_reduction_rules.tex`, lines 154–161): every
`c ∈ G.structionNodes ω v` is `{u}` (iff `ω v < ω u`) or `{u, x}` for a unique `x ∈ N'(v)`. -/
theorem mem_structionNodes_iff_of_isUVFunnel [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V} (hfun : IsUVFunnel G u v) (hωv : 0 ≤ ω v)
    (hle : ∀ x ∈ G.neighborSet v \ {u}, ω x ≤ ω v) (c : Finset V) :
    c ∈ G.structionNodes ω v ↔
      (c = {u} ∧ ω v < ω u) ∨ ∃! x, x ∈ funnelActiveNeighbors G ω u v ∧ c = {u, x} := by
  rw [G.mem_structionNodes]; refine ⟨fun ⟨hcsub, hcind, hclt⟩ ↦ ?_, ?_⟩
  · have hcu_sub : (c.erase u : Set V) ⊆ G.neighborSet v \ {u} := fun x hx ↦ by
      rw [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at hx; exact ⟨hcsub hx.1, hx.2⟩
    have hcu_le1 : (c.erase u).card ≤ 1 := Finset.card_le_one_iff.mpr fun {a b} ha hb ↦ by
      by_contra hab; exact hcind (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab
        (hfun.2 (hcu_sub ha) (hcu_sub hb) hab)
    have hu_mem : u ∈ c := by
      by_contra hunot; rcases c.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · rw [vertexSetWeight_empty] at hclt; linarith
      · have hceq : c = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦
          Finset.card_le_one_iff.mp hcu_le1 (Finset.mem_erase.mpr ⟨fun e ↦ hunot (e ▸ hy), hy⟩)
            (Finset.mem_erase.mpr ⟨fun e ↦ hunot (e ▸ hx), hx⟩)⟩
        rw [hceq, vertexSetWeight_singleton] at hclt
        linarith [hle x ⟨hcsub hx, fun hxu ↦ hunot (hxu ▸ hx)⟩]
    by_cases her_ne : (c.erase u).Nonempty
    · obtain ⟨x, hx⟩ := her_ne
      have hceq : c = {u, x} := by
        rw [← Finset.insert_erase hu_mem, Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hx, fun y hy ↦ Finset.card_le_one_iff.mp hcu_le1 hy hx⟩]
      have hx_diff := hcu_sub hx; have hxu : x ≠ u := hx_diff.2
      rw [hceq, vertexSetWeight_insert ω (Finset.notMem_singleton.mpr hxu.symm),
        vertexSetWeight_singleton, add_comm] at hclt
      refine Or.inr ⟨x, ⟨(mem_funnelActiveNeighbors G ω u v x).mpr
        ⟨⟨hx_diff.1, hxu, hcind hu_mem (Finset.mem_of_mem_erase hx) hxu.symm⟩, hclt⟩, hceq⟩,
        fun y ⟨hy_act, hcy⟩ ↦ ?_⟩
      have hy_mem : y ∈ ({u, x} : Finset V) := by rw [← hceq, hcy]; simp
      simpa [((mem_funnelActiveNeighbors G ω u v y).mp hy_act).1.2.1] using hy_mem
    · have hceq : c = {u} := by
        rw [← Finset.insert_erase hu_mem, Finset.not_nonempty_iff_eq_empty.mp her_ne]; rfl
      rw [hceq, vertexSetWeight_singleton] at hclt; exact Or.inl ⟨hceq, hclt⟩
  · rintro (⟨rfl, hlt⟩ | ⟨x, ⟨hx, rfl⟩, _⟩)
    · exact ⟨by simp [hfun.1], by simp [IsIndepSet], by simpa using hlt⟩
    · obtain ⟨⟨hadjvx, hxu, hnadj_ux⟩, hlt⟩ := (mem_funnelActiveNeighbors G ω u v x).mp hx
      refine ⟨fun z hz ↦ (Finset.mem_insert.mp (Finset.mem_coe.mp hz)).elim
        (fun e ↦ e ▸ hfun.1) (fun e ↦ Finset.mem_singleton.mp e ▸ hadjvx),
        fun a ha b hb hab hadj ↦ ?_, by
          rw [vertexSetWeight_insert ω (Finset.notMem_singleton.mpr hxu.symm),
            vertexSetWeight_singleton, add_comm]; exact hlt⟩
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact hab rfl | exact hnadj_ux hadj | exact hnadj_ux hadj.symm

/-! ### 2. Weighted Funnel Case 1 (`ω u ≤ ω v`) -/

/-- Vertex carrier $V \setminus (N_G[v] \setminus N'(v))$ for Case 1 (`ω u ≤ ω v`). -/
abbrev FunnelGeVertex [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u v : V) : Type _ :=
  {z : V // z ∉ G.closedNeighborSet v \ (funnelActiveNeighbors G ω u v : Set V)}

private def funnelSubtypeGraph [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u v : V)
    (P : V → Prop) : SimpleGraph {z : V // P z} where
  Adj a b := G.Adj a.1 b.1 ∨ (a.1 ∈ funnelActiveNeighbors G ω u v ∧ G.Adj u b.1) ∨
    (b.1 ∈ funnelActiveNeighbors G ω u v ∧ G.Adj u a.1)
  symm.symm _ _ h := h.elim (Or.inl ∘ Adj.symm)
    (fun h' ↦ h'.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl))
  loopless.irrefl a h := h.elim (G.loopless.irrefl a.1) fun h' ↦ h'.elim
    (fun ⟨ha, hu⟩ ↦ ((mem_funnelActiveNeighbors G ω u v a.1).mp ha).1.2.2 hu)
    (fun ⟨ha, hu⟩ ↦ ((mem_funnelActiveNeighbors G ω u v a.1).mp ha).1.2.2 hu)
private lemma residual_notMem_funnelActiveNeighbors [Fintype V] {G : SimpleGraph V} {ω : V → ℝ}
    {u v : V} (x : {z : V // z ∉ G.closedNeighborSet v}) :
    x.1 ∉ funnelActiveNeighbors G ω u v := fun hx ↦ x.2 ((G.mem_closedNeighborSet v x.1).mpr
      (Or.inr ((mem_funnelActiveNeighbors G ω u v x.1).mp hx).1.1))
private lemma vertexWeight_congr_on {α : Type*} {w₁ w₂ : α → ℝ} {S : Finset α}
    (h : ∀ x ∈ S, w₁ x = w₂ x) : vertexSetWeight w₁ S = vertexSetWeight w₂ S :=
      Finset.sum_congr rfl h
private lemma vertexWeight_map_val_add_erase {P : V → Prop} [DecidableEq {z : V // P z}]
    (ω : V → ℝ) {I' : Finset {z : V // P z}} {x₀ : {z : V // P z}} (hx₀ : x₀ ∈ I') :
    vertexSetWeight ω (I'.map ⟨Subtype.val, Subtype.val_injective⟩) =
      ω x₀.1 + vertexSetWeight (ω ∘ Subtype.val) (I'.erase x₀) := by
  rw [vertexSetWeight_map, show (ω ∘ ⇑(⟨Subtype.val, Subtype.val_injective⟩ : {z : V // P z} ↪ V)) =
    ω ∘ Subtype.val from rfl, ← add_vertexSetWeight_erase (ω ∘ Subtype.val) hx₀]; rfl
private lemma subtypeMap_isIndepSet_and_insert_free [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {u v : V} {P : V → Prop} {w' : {z : V // P z} → ℝ}
    {I' : Finset {z : V // P z}} (hI' : (funnelSubtypeGraph G ω u v P).IsIndepSet (I' : Set _)) :
    G.IsIndepSet ((I'.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) ∧
      ((∀ y ∈ I', y.1 ∉ G.closedNeighborSet v) → (∀ y ∈ I', w' y = ω y.1) →
        G.IsIndepSet ((insert v (I'.map ⟨Subtype.val, Subtype.val_injective⟩) : Finset V) :
          Set V) ∧ vertexSetWeight ω (insert v (I'.map ⟨Subtype.val, Subtype.val_injective⟩)) =
            vertexSetWeight w' I' + ω v) := by
  let L : Finset V := I'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hLind : G.IsIndepSet (L : Set V) := by
    rw [Finset.coe_map]; rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
    exact hI' ha hb (fun h ↦ hab (congrArg Subtype.val h)) (Or.inl hadj)
  refine ⟨hLind, fun hno_cl hw' ↦ ?_⟩
  have hvnot : v ∉ L := fun hvL ↦ by
    obtain ⟨y, hy, hyv⟩ := Finset.mem_map.mp hvL
    exact hno_cl y hy (by rw [show y.1 = v from hyv]; exact G.self_mem_closedNeighborSet v)
  refine ⟨by rw [Finset.coe_insert]; refine ((G.isFreeVertex_iff_not_mem_and_not_adj hLind v).mpr
              ⟨hvnot, fun z hz hadj ↦ ?_⟩).2
             obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz)
             exact hno_cl y hy ((G.mem_closedNeighborSet v y.1).mpr (Or.inr hadj)), ?_⟩
  rw [vertexSetWeight_insert ω hvnot, add_comm, show L = I'.map _ from rfl, vertexSetWeight_map]
  exact congrArg (· + ω v) (vertexWeight_congr_on fun y hy ↦ (hw' y hy).symm)

/-- Reduced graph for **Weighted Funnel — Case 1** (`41_reduction_rules.tex`, line 132). -/
def weightedFunnelGeGraph [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u v : V) :
    SimpleGraph (FunnelGeVertex G ω u v) := funnelSubtypeGraph G ω u v _
@[simp] lemma weightedFunnelGeGraph_adj [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u v : V)
    (a b : FunnelGeVertex G ω u v) : (weightedFunnelGeGraph G ω u v).Adj a b ↔
      G.Adj a.1 b.1 ∨ (a.1 ∈ funnelActiveNeighbors G ω u v ∧ G.Adj u b.1) ∨
        (b.1 ∈ funnelActiveNeighbors G ω u v ∧ G.Adj u a.1) := by rfl
/-- For `x ∈ N'(v)`, its neighborhood in `weightedFunnelGeGraph` is `(N_G(x) ∪ N_G(u)) ∩ V'`. -/
theorem weightedFunnelGeGraph_adj_of_mem_funnelActiveNeighbors [Fintype V] (G : SimpleGraph V)
    (ω : V → ℝ) (u v : V) {x : FunnelGeVertex G ω u v}
    (hx : x.1 ∈ funnelActiveNeighbors G ω u v) (b : FunnelGeVertex G ω u v) :
    (weightedFunnelGeGraph G ω u v).Adj x b ↔ G.Adj x.1 b.1 ∨ G.Adj u b.1 := by
  simp [hx, ((mem_funnelActiveNeighbors G ω u v x.1).mp hx).1.2.2]
/-- Reduced vertex weights on `weightedFunnelGeGraph G ω u v` (`41_reduction_rules.tex`, 132). -/
noncomputable def weightedFunnelGeWeight [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u v : V)
    (z : FunnelGeVertex G ω u v) : ℝ :=
  @ite ℝ (z.1 ∈ funnelActiveNeighbors G ω u v) (Classical.propDecidable _)
    (ω z.1 + ω u - ω v) (ω z.1)
lemma weightedFunnelGeWeight_def [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u v : V)
    (z : FunnelGeVertex G ω u v) : weightedFunnelGeWeight G ω u v z = @ite ℝ
      (z.1 ∈ funnelActiveNeighbors G ω u v) (Classical.propDecidable _) (ω z.1 + ω u - ω v)
      (ω z.1) := by rfl
@[simp] lemma weightedFunnelGeWeight_of_mem [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u v : V)
    {z : FunnelGeVertex G ω u v} (hz : z.1 ∈ funnelActiveNeighbors G ω u v) :
    weightedFunnelGeWeight G ω u v z = ω z.1 + ω u - ω v := by
  simp [weightedFunnelGeWeight_def, hz]
@[simp] lemma weightedFunnelGeWeight_of_notMem [Fintype V] (G : SimpleGraph V) (ω : V → ℝ)
    (u v : V) {z : FunnelGeVertex G ω u v} (hz : z.1 ∉ funnelActiveNeighbors G ω u v) :
    weightedFunnelGeWeight G ω u v z = ω z.1 := by simp [weightedFunnelGeWeight_def, hz]
/-- Reconstruction map for **Weighted Funnel — Case 1** (`41_reduction_rules.tex`, line 132). -/
noncomputable def weightedFunnelGeReconstruct [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ω : V → ℝ) (u v : V) (I' : Finset (FunnelGeVertex G ω u v)) : Finset V :=
  let L := I'.map ⟨Subtype.val, Subtype.val_injective⟩
  if Disjoint L (G.externalNeighborFinset {v}) then insert v L else insert u L
lemma weightedFunnelGeReconstruct_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ω : V → ℝ)
    (u v : V) (I' : Finset (FunnelGeVertex G ω u v)) : weightedFunnelGeReconstruct G ω u v I' =
      (let L := I'.map ⟨Subtype.val, Subtype.val_injective⟩
       if Disjoint L (G.externalNeighborFinset {v}) then insert v L else insert u L) := by rfl
private lemma structionNode_funnelGe_unique [Fintype V] {G : SimpleGraph V} {ω : V → ℝ} {u v : V}
    (hfun : IsUVFunnel G u v) (hωv : 0 ≤ ω v) (hle : ∀ x ∈ G.neighborSet v \ {u}, ω x ≤ ω v)
    (huv_le : ω u ≤ ω v) (c : {c : Finset V // (c : Set V) ⊆ G.neighborSet v ∧
      G.IsIndepSet (c : Set V) ∧ ω v < vertexSetWeight ω c}) :
    ∃ x : V, x ∈ funnelActiveNeighbors G ω u v ∧ ∀ z : V, z ∈ c.1 ↔ z = u ∨ z = x := by
  classical
  rcases (mem_structionNodes_iff_of_isUVFunnel hfun hωv hle c.1).mp
    ((G.mem_structionNodes ω v c.1).mpr c.2) with ⟨_, hlt⟩ | ⟨x, ⟨hx, hceq⟩, _⟩
  · linarith
  · exact ⟨x, hx, fun z ↦ by rw [hceq, Finset.mem_insert, Finset.mem_singleton]⟩

/-- Graph isomorphism `(G.extendedStructionGraph ω v) ≃g weightedFunnelGeGraph G ω u v` in Case 1
(`ω u ≤ ω v`), sending `.residual z` to `z` and `.node {u, x}` to the active neighbor `x`. -/
noncomputable def extendedStructionGraphFunnelGeIso [Fintype V] {G : SimpleGraph V} {ω : V → ℝ}
    {u v : V} (hfun : IsUVFunnel G u v) (hωv : 0 ≤ ω v)
    (hle : ∀ x ∈ G.neighborSet v \ {u}, ω x ≤ ω v) (huv_le : ω u ≤ ω v) :
    G.extendedStructionGraph ω v ≃g weightedFunnelGeGraph G ω u v := by
  classical
  let pick (c : {c : Finset V // (c : Set V) ⊆ G.neighborSet v ∧ G.IsIndepSet (c : Set V) ∧
      ω v < vertexSetWeight ω c}) : FunnelGeVertex G ω u v :=
    let h := structionNode_funnelGe_unique hfun hωv hle huv_le c
    ⟨h.choose, fun hdiff ↦ hdiff.2 h.choose_spec.1⟩
  have hpick (c) : (pick c).1 ∈ funnelActiveNeighbors G ω u v ∧ c.1 = {u, (pick c).1} := by
    obtain ⟨hx, hiff⟩ := (structionNode_funnelGe_unique hfun hωv hle huv_le c).choose_spec
    exact ⟨hx, Finset.ext fun z ↦ by simp [pick, hiff z]⟩
  let mkNode (y : FunnelGeVertex G ω u v) (hy : y.1 ∈ funnelActiveNeighbors G ω u v) :
      {c : Finset V // (c : Set V) ⊆ G.neighborSet v ∧ G.IsIndepSet (c : Set V) ∧
        ω v < vertexSetWeight ω c} :=
    ⟨{u, y.1}, (G.mem_structionNodes ω v {u, y.1}).mp <|
      (mem_structionNodes_iff_of_isUVFunnel hfun hωv hle {u, y.1}).mpr <| Or.inr ⟨y.1, ⟨hy, rfl⟩,
        fun w ⟨hw, hwy⟩ ↦ by
          have hmem : w ∈ ({u, y.1} : Finset V) := by rw [hwy]; simp
          simpa [((mem_funnelActiveNeighbors G ω u v w).mp hw).1.2.1] using hmem⟩⟩
  let toF : StructionVertex G ω v → FunnelGeVertex G ω u v
    | .residual x => ⟨x.1, fun h ↦ x.2 h.1⟩ | .node c => pick c
  let invF (y : FunnelGeVertex G ω u v) : StructionVertex G ω v :=
    if hy : y.1 ∈ funnelActiveNeighbors G ω u v then .node (mkNode y hy)
    else .residual ⟨y.1, fun hcl ↦ y.2 ⟨hcl, hy⟩⟩
  have hadj_nr (c) (y : {z : V // z ∉ G.closedNeighborSet v}) :
      (weightedFunnelGeGraph G ω u v).Adj (toF (.node c)) (toF (.residual y)) ↔
        (G.extendedStructionGraph ω v).Adj (.node c) (.residual y) := by
    obtain ⟨hp, hc⟩ := hpick c
    simp only [toF, weightedFunnelGeGraph_adj, hp, true_and,
      residual_notMem_funnelActiveNeighbors y, false_and, or_false,
      extendedStructionGraph_adj_node_residual, hc, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left]
    exact ⟨fun h ↦ h.elim (Or.inr ∘ Adj.symm) (Or.inl ∘ Adj.symm),
      fun h ↦ h.elim (Or.inr ∘ Adj.symm) (Or.inl ∘ Adj.symm)⟩
  refine ⟨⟨toF, invF, fun
    | .residual x => by
      simp only [toF, invF, residual_notMem_funnelActiveNeighbors x, ↓reduceDIte]
    | .node c => by
      obtain ⟨hx, hceq⟩ := hpick c; simp only [toF, invF, hx, ↓reduceDIte]
      exact congrArg StructionVertex.node (Subtype.ext hceq.symm), fun y ↦ by
      by_cases hy : y.1 ∈ funnelActiveNeighbors G ω u v
      · simp only [toF, invF, hy, ↓reduceDIte]; apply Subtype.ext; symm
        have hmem : y.1 ∈ ({u, (pick (mkNode y hy)).1} : Finset V) := by
          rw [← (hpick (mkNode y hy)).2]; simp [mkNode]
        simpa [((mem_funnelActiveNeighbors G ω u v y.1).mp hy).1.2.1] using hmem
      · simp only [toF, invF, hy, ↓reduceDIte]⟩, fun {a b} ↦ by
      rcases a with x | c₁ <;> rcases b with y | c₂
      · simp [toF, residual_notMem_funnelActiveNeighbors x,
          residual_notMem_funnelActiveNeighbors y]
      · dsimp only [Equiv.coe_fn_mk]
        rw [SimpleGraph.adj_comm, hadj_nr c₂ x, SimpleGraph.adj_comm]
      · exact hadj_nr c₁ y
      · obtain ⟨hp₁, hc₁⟩ := hpick c₁; obtain ⟨hp₂, hc₂⟩ := hpick c₂
        simp only [Equiv.coe_fn_mk, toF, weightedFunnelGeGraph_adj, hp₁, hp₂,
          ((mem_funnelActiveNeighbors G ω u v _).mp hp₁).1.2.2,
          ((mem_funnelActiveNeighbors G ω u v _).mp hp₂).1.2.2, and_false, or_false,
          extendedStructionGraph_adj_node_node]
        exact ⟨fun hadj heq ↦ G.loopless.irrefl _ (heq ▸ hadj), fun hne ↦
          isClique_funnelActiveNeighbors ω hfun hp₁ hp₂ fun hv ↦
            hne (Subtype.ext (by rw [hc₁, hc₂, hv]))⟩⟩

/-- Pulling back `weightedFunnelGeWeight` along `extendedStructionGraphFunnelGeIso` yields
`extendedStructionWeight ω v`. -/
theorem weightedFunnelGeWeight_comp_iso [Fintype V] {G : SimpleGraph V} {ω : V → ℝ} {u v : V}
    (hfun : IsUVFunnel G u v) (hωv : 0 ≤ ω v)
    (hle : ∀ x ∈ G.neighborSet v \ {u}, ω x ≤ ω v) (huv_le : ω u ≤ ω v) :
    weightedFunnelGeWeight G ω u v ∘ extendedStructionGraphFunnelGeIso hfun hωv hle huv_le =
      extendedStructionWeight ω v := by
  classical
  let e := extendedStructionGraphFunnelGeIso hfun hωv hle huv_le
  ext a; dsimp only [Function.comp_apply]; cases a with
  | residual x =>
    have heval : (e (.residual x)).1 = x.1 := rfl
    rw [weightedFunnelGeWeight_of_notMem G ω u v
      (heval ▸ residual_notMem_funnelActiveNeighbors x), heval, extendedStructionWeight_residual]
  | node c =>
    obtain ⟨hx, hiff⟩ := (structionNode_funnelGe_unique hfun hωv hle huv_le c).choose_spec
    have heval : (e (.node c)).1 =
        (structionNode_funnelGe_unique hfun hωv hle huv_le c).choose := rfl
    have hceq : c.1 = {u, (e (.node c)).1} := Finset.ext fun z ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton, heval]; exact hiff z
    have hxu := ((mem_funnelActiveNeighbors G ω u v _).mp (heval ▸ hx)).1.2.1
    rw [weightedFunnelGeWeight_of_mem G ω u v (heval ▸ hx), extendedStructionWeight_node, hceq,
      vertexSetWeight_insert ω (Finset.notMem_singleton.mpr hxu.symm),
        vertexSetWeight_singleton]; ring
/-- **Weighted Funnel — Case 1 offset** (`red:wFunnel`, `41_reduction_rules.tex`, 131–132). -/
theorem maxIndepWeight_eq_weightedFunnelGeGraph_add [Fintype V] {G : SimpleGraph V} {ω : V → ℝ}
    {u v : V} [Fintype (FunnelGeVertex G ω u v)] (hfun : IsUVFunnel G u v) (hωv : 0 ≤ ω v)
    (hle : ∀ x ∈ G.neighborSet v \ {u}, ω x ≤ ω v) (huv_le : ω u ≤ ω v) :
    G.maxIndepWeight ω =
      (weightedFunnelGeGraph G ω u v).maxIndepWeight (weightedFunnelGeWeight G ω u v) + ω v := by
  rw [lem_struction G ω v,
    (extendedStructionGraphFunnelGeIso hfun hωv hle huv_le).maxIndepWeight_eq
      (weightedFunnelGeWeight G ω u v),
    weightedFunnelGeWeight_comp_iso hfun hωv hle huv_le]

/-- **Weighted Funnel — Case 1 reconstruction** (`red:wFunnel`, `41_reduction_rules.tex`, 132). -/
theorem isMaxWeightIndepSet_weightedFunnelGeReconstruct [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {u v : V} (hfun : IsUVFunnel G u v) (hωv : 0 ≤ ω v)
    (hle : ∀ x ∈ G.neighborSet v \ {u}, ω x ≤ ω v) (huv_le : ω u ≤ ω v)
    {I' : Finset (FunnelGeVertex G ω u v)}
    (hI' : (weightedFunnelGeGraph G ω u v).IsMaxWeightIndepSet
      (weightedFunnelGeWeight G ω u v) I') :
    G.IsMaxWeightIndepSet ω (weightedFunnelGeReconstruct G ω u v I') := by
  classical
  let L : Finset V := I'.map ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨hLind, hfree_v⟩ := subtypeMap_isIndepSet_and_insert_free
    (w' := weightedFunnelGeWeight G ω u v) hI'.isIndepSet
  have hmem_act_iff (y : FunnelGeVertex G ω u v) :
      y.1 ∈ G.externalNeighborFinset {v} ↔ y.1 ∈ funnelActiveNeighbors G ω u v := by
    simp only [mem_externalNeighborFinset_iff, Finset.mem_singleton, exists_eq_left]
    exact ⟨fun ⟨_, hadj⟩ ↦ by
      by_contra hnot; exact y.2 ⟨(G.mem_closedNeighborSet v y.1).mpr (Or.inr hadj), hnot⟩,
      fun hact ↦ let hadj := ((mem_funnelActiveNeighbors G ω u v y.1).mp hact).1.1
        ⟨(G.ne_of_adj hadj).symm, hadj⟩⟩
  rw [G.isMaxWeightIndepSet_iff_isIndepSet_and_vertexSetWeight_eq,
    maxIndepWeight_eq_weightedFunnelGeGraph_add hfun hωv hle huv_le,
    ← hI'.vertexSetWeight_eq_maxIndepWeight, weightedFunnelGeReconstruct_def]
  dsimp only; split_ifs with hdisj
  · have hno_act : ∀ y ∈ I', y.1 ∉ funnelActiveNeighbors G ω u v := fun y hy hact ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_map_of_mem _ hy) ((hmem_act_iff y).mpr hact)
    exact hfree_v (fun y hy hcl ↦ y.2 ⟨hcl, hno_act y hy⟩)
      (fun y hy ↦ weightedFunnelGeWeight_of_notMem G ω u v (hno_act y hy))
  · obtain ⟨_, hxL, hxN⟩ := Finset.not_disjoint_iff.mp hdisj
    obtain ⟨x, hxI', rfl⟩ := Finset.mem_map.mp hxL
    have hx_act : x.1 ∈ funnelActiveNeighbors G ω u v := (hmem_act_iff x).mp hxN
    have hunotL : u ∉ L := fun huL ↦ by
      obtain ⟨y, _, hyu⟩ := Finset.mem_map.mp huL; change y.1 = u at hyu
      refine y.2 ⟨by rw [hyu]; exact (G.mem_closedNeighborSet v u).mpr (Or.inr hfun.1),
        fun ha ↦ ?_⟩
      have ha' : y.1 ∈ funnelActiveNeighbors G ω u v := ha; rw [hyu] at ha'
      exact ((mem_funnelActiveNeighbors G ω u v u).mp ha').1.2.1 rfl
    refine ⟨by
      rw [Finset.coe_insert]
      refine ((G.isFreeVertex_iff_not_mem_and_not_adj hLind u).mpr ⟨hunotL, fun z hz hadj ↦ ?_⟩).2
      obtain ⟨y, hyI', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz)
      by_cases hyx : y = x
      · exact ((mem_funnelActiveNeighbors G ω u v x.1).mp hx_act).1.2.2 (hyx ▸ hadj)
      · exact hI'.isIndepSet hxI' hyI' (Ne.symm hyx) (Or.inr (Or.inl ⟨hx_act, hadj⟩)), ?_⟩
    have hrest := vertexWeight_congr_on (S := I'.erase x) (w₂ := ω ∘ Subtype.val) fun y hy ↦
      weightedFunnelGeWeight_of_notMem G ω u v fun hya ↦
        hI'.isIndepSet (Finset.mem_of_mem_erase hy) hxI' (Finset.ne_of_mem_erase hy) (Or.inl <|
          isClique_funnelActiveNeighbors ω hfun hya hx_act
            (Subtype.ext_iff.not.mp (Finset.ne_of_mem_erase hy)))
    rw [vertexSetWeight_insert ω hunotL, vertexWeight_map_val_add_erase ω hxI',
      ← add_vertexSetWeight_erase (weightedFunnelGeWeight G ω u v) hxI',
      weightedFunnelGeWeight_of_mem G ω u v hx_act, hrest]; ring

/-! ### 3. Weighted Funnel Case 2 (`ω v < ω u`) -/

/-- Vertex carrier for Case 2 (`ω v < ω u`), omitting `N_G[v] \ (N'(v) ∪ {u})`. -/
abbrev FunnelLtVertex [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u v : V) : Type _ :=
  {z : V // z ∉ G.closedNeighborSet v \ insert u (funnelActiveNeighbors G ω u v : Set V)}
/-- Embedded copy of `u` inside `FunnelLtVertex G ω u v`. -/
def funnelLtVertexU [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u v : V) :
    FunnelLtVertex G ω u v := ⟨u, fun h ↦ h.2 (Set.mem_insert u _)⟩
lemma funnelLtVertexU_val [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u v : V) :
    (funnelLtVertexU G ω u v).1 = u := by rfl
/-- Reduced graph for **Weighted Funnel — Case 2** (`41_reduction_rules.tex`, lines 134, 163). -/
def weightedFunnelLtGraph [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u v : V) :
    SimpleGraph (FunnelLtVertex G ω u v) := funnelSubtypeGraph G ω u v _
@[simp] lemma weightedFunnelLtGraph_adj [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u v : V)
    (a b : FunnelLtVertex G ω u v) : (weightedFunnelLtGraph G ω u v).Adj a b ↔
      G.Adj a.1 b.1 ∨ (a.1 ∈ funnelActiveNeighbors G ω u v ∧ G.Adj u b.1) ∨
        (b.1 ∈ funnelActiveNeighbors G ω u v ∧ G.Adj u a.1) := by rfl
/-- In `weightedFunnelLtGraph`, `u` is non-adjacent to `x ∈ N'(v)` and `N_{G'}(u) ⊆ N_{G'}(x)`. -/
theorem weightedFunnelLtGraph_domination [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u v : V)
    {x : FunnelLtVertex G ω u v} (hx : x.1 ∈ funnelActiveNeighbors G ω u v) :
    ¬ (weightedFunnelLtGraph G ω u v).Adj (funnelLtVertexU G ω u v) x ∧
      ∀ z : FunnelLtVertex G ω u v,
        (weightedFunnelLtGraph G ω u v).Adj (funnelLtVertexU G ω u v) z →
        (weightedFunnelLtGraph G ω u v).Adj x z := by
  have hunot : u ∉ funnelActiveNeighbors G ω u v := fun hu ↦
    ((mem_funnelActiveNeighbors G ω u v u).mp hu).1.2.1 rfl
  refine ⟨by simp [funnelLtVertexU_val, hunot,
    ((mem_funnelActiveNeighbors G ω u v x.1).mp hx).1.2.2], fun z hz ↦ ?_⟩
  simp only [weightedFunnelLtGraph_adj, funnelLtVertexU_val, hunot, false_and,
    G.loopless.irrefl u, and_false, or_false] at hz
  exact Or.inr (Or.inl ⟨hx, hz⟩)
/-- Reduced vertex weights on `weightedFunnelLtGraph G ω u v` (`41_reduction_rules.tex`, 134). -/
noncomputable def weightedFunnelLtWeight [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u v : V)
    (z : FunnelLtVertex G ω u v) : ℝ :=
  @ite ℝ (z.1 = u) (Classical.propDecidable _) (ω u - ω v) (ω z.1)
lemma weightedFunnelLtWeight_def [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u v : V)
    (z : FunnelLtVertex G ω u v) : weightedFunnelLtWeight G ω u v z =
      @ite ℝ (z.1 = u) (Classical.propDecidable _) (ω u - ω v) (ω z.1) := by rfl
@[simp] lemma weightedFunnelLtWeight_of_eq [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u v : V)
    {z : FunnelLtVertex G ω u v} (hz : z.1 = u) :
    weightedFunnelLtWeight G ω u v z = ω u - ω v := by simp [weightedFunnelLtWeight_def, hz]
@[simp] lemma weightedFunnelLtWeight_of_ne [Fintype V] (G : SimpleGraph V) (ω : V → ℝ) (u v : V)
    {z : FunnelLtVertex G ω u v} (hz : z.1 ≠ u) :
    weightedFunnelLtWeight G ω u v z = ω z.1 := by simp [weightedFunnelLtWeight_def, hz]
/-- Reconstruction map for **Weighted Funnel — Case 2** (`41_reduction_rules.tex`, line 134). -/
noncomputable def weightedFunnelLtReconstruct [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (ω : V → ℝ) (u v : V) (I' : Finset (FunnelLtVertex G ω u v)) : Finset V :=
  let L := I'.map ⟨Subtype.val, Subtype.val_injective⟩
  if Disjoint L (G.externalNeighborFinset {v}) then insert v L else L
lemma weightedFunnelLtReconstruct_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (ω : V → ℝ)
    (u v : V) (I' : Finset (FunnelLtVertex G ω u v)) : weightedFunnelLtReconstruct G ω u v I' =
      (let L := I'.map ⟨Subtype.val, Subtype.val_injective⟩
       if Disjoint L (G.externalNeighborFinset {v}) then insert v L else L) := by rfl

private lemma mem_u_of_mem_active_of_isMaxWeightIndepSet [Fintype V] {G : SimpleGraph V}
    {ω : V → ℝ} {u v : V} (hlt : ω v < ω u) {I' : Finset (FunnelLtVertex G ω u v)}
    (hI' : (weightedFunnelLtGraph G ω u v).IsMaxWeightIndepSet
      (weightedFunnelLtWeight G ω u v) I')
    {x : FunnelLtVertex G ω u v} (hxI' : x ∈ I') (hx_act : x.1 ∈ funnelActiveNeighbors G ω u v) :
    funnelLtVertexU G ω u v ∈ I' := by
  classical
  let u₀ := funnelLtVertexU G ω u v; by_contra hunot
  obtain ⟨hnadj_ux, hdom⟩ := weightedFunnelLtGraph_domination G ω u v hx_act
  have hins : (weightedFunnelLtGraph G ω u v).IsIndepSet ((insert u₀ I' : Finset _) : Set _) := by
    rw [Finset.coe_insert]
    exact (((weightedFunnelLtGraph G ω u v).isFreeVertex_iff_not_mem_and_not_adj
      hI'.isIndepSet u₀).mpr ⟨hunot, fun z hz hadj ↦ by
        by_cases hzx : z = x; · exact hnadj_ux (hzx ▸ hadj)
        · exact hI'.isIndepSet hxI' hz (Ne.symm hzx) (hdom z hadj)⟩).2
  have hle_wt := hI'.maximum (insert u₀ I') hins
  rw [vertexSetWeight_insert _ hunot, weightedFunnelLtWeight_of_eq G ω u v rfl] at hle_wt; linarith
private lemma reconstruct_lt_isIndepSet_and_weight [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {u v : V} (hfun : IsUVFunnel G u v) (hlt : ω v < ω u)
    {I' : Finset (FunnelLtVertex G ω u v)}
    (hI' : (weightedFunnelLtGraph G ω u v).IsMaxWeightIndepSet
      (weightedFunnelLtWeight G ω u v) I') :
    G.IsIndepSet (weightedFunnelLtReconstruct G ω u v I' : Set V) ∧
      vertexSetWeight ω (weightedFunnelLtReconstruct G ω u v I') =
        vertexSetWeight (weightedFunnelLtWeight G ω u v) I' + ω v := by
  classical
  obtain ⟨hLind, hfree_v⟩ := subtypeMap_isIndepSet_and_insert_free
    (w' := weightedFunnelLtWeight G ω u v) hI'.isIndepSet
  rw [weightedFunnelLtReconstruct_def]; dsimp only; split_ifs with hdisj
  · have hno_cl : ∀ y ∈ I', y.1 ∉ G.closedNeighborSet v := fun y hy hcl ↦ y.2 ⟨hcl, fun h ↦ by
      have hadj : G.Adj v y.1 := (Set.mem_insert_iff.mp h).elim
        (fun hyu ↦ by rw [hyu]; exact hfun.1)
        fun hy_act ↦ ((mem_funnelActiveNeighbors G ω u v y.1).mp hy_act).1.1
      exact Finset.disjoint_left.mp hdisj (Finset.mem_map_of_mem _ hy)
        (G.mem_externalNeighborFinset_iff.mpr
          ⟨by simp [(G.ne_of_adj hadj).symm], v, Finset.mem_singleton_self v, hadj⟩)⟩
    exact hfree_v hno_cl fun y hy ↦ weightedFunnelLtWeight_of_ne G ω u v fun hyu ↦
      hno_cl y hy (by rw [hyu]; exact (G.mem_closedNeighborSet v u).mpr (Or.inr hfun.1))
  · obtain ⟨_, hyL, hyN⟩ := Finset.not_disjoint_iff.mp hdisj
    obtain ⟨y, hyI', rfl⟩ := Finset.mem_map.mp hyL
    obtain ⟨_, w, hw, hadjwy⟩ := G.mem_externalNeighborFinset_iff.mp hyN
    have hadjvy : G.Adj v y.1 := Finset.mem_singleton.mp hw ▸ hadjwy
    let u₀ := funnelLtVertexU G ω u v
    have hu_mem : u₀ ∈ I' := by
      by_cases hyu : y.1 = u; · exact (show y = u₀ from Subtype.ext hyu) ▸ hyI'
      · refine mem_u_of_mem_active_of_isMaxWeightIndepSet hlt hI' hyI' ?_
        by_contra hnot; exact y.2 ⟨(G.mem_closedNeighborSet v y.1).mpr (Or.inr hadjvy),
          fun h ↦ (Set.mem_insert_iff.mp h).elim hyu hnot⟩
    have hrest := vertexWeight_congr_on (S := I'.erase u₀) (w₂ := ω ∘ Subtype.val) fun z hz ↦
      weightedFunnelLtWeight_of_ne G ω u v fun hzu ↦ Finset.ne_of_mem_erase hz (Subtype.ext hzu)
    refine ⟨hLind, ?_⟩; rw [vertexWeight_map_val_add_erase ω hu_mem, funnelLtVertexU_val,
      ← add_vertexSetWeight_erase (weightedFunnelLtWeight G ω u v) hu_mem,
      weightedFunnelLtWeight_of_eq G ω u v rfl, hrest]; ring

/-- **Weighted Funnel — Case 2 offset** (`red:wFunnel`, `41_reduction_rules.tex`, 133–135). -/
theorem maxIndepWeight_eq_weightedFunnelLtGraph_add [Fintype V] {G : SimpleGraph V} {ω : V → ℝ}
    {u v : V} [Fintype (FunnelLtVertex G ω u v)] (hfun : IsUVFunnel G u v) (hωv : 0 ≤ ω v)
    (hle : ∀ x ∈ G.neighborSet v \ {u}, ω x ≤ ω v) (hlt : ω v < ω u) :
    G.maxIndepWeight ω =
      (weightedFunnelLtGraph G ω u v).maxIndepWeight (weightedFunnelLtWeight G ω u v) + ω v := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI, huvI⟩ := exists_isMaxWeightIndepSet_mem_or_mem_of_isUVFunnel hfun hωv hle
    rw [← hI.vertexSetWeight_eq_maxIndepWeight]
    let liftS (S : Finset V) : Finset (FunnelLtVertex G ω u v) :=
      Finset.univ.filter fun z ↦ z.1 ∈ S
    have hmap_lift (S : Finset V) (hin : ∀ z ∈ S,
        z ∉ G.closedNeighborSet v \ insert u (funnelActiveNeighbors G ω u v : Set V)) :
        (liftS S).map ⟨Subtype.val, Subtype.val_injective⟩ = S := Finset.ext fun z ↦ by
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, liftS]
      exact ⟨fun ⟨a, ha, e⟩ ↦ e ▸ ha, fun hz ↦ ⟨⟨z, hin z hz⟩, hz, rfl⟩⟩
    have hlift_out (S : Finset V) (hSI : S ⊆ I) (hno : ∀ z ∈ S, z ∉ G.closedNeighborSet v) :
        vertexSetWeight ω S ≤
          (weightedFunnelLtGraph G ω u v).maxIndepWeight (weightedFunnelLtWeight G ω u v) := by
      have hS'ind : (weightedFunnelLtGraph G ω u v).IsIndepSet (liftS S : Set _) := by
        intro a ha b hb hab hadj
        have haS := (Finset.mem_filter.mp ha).2; have hbS := (Finset.mem_filter.mp hb).2
        have nact (z : V) (hz : z ∈ S) : z ∉ funnelActiveNeighbors G ω u v := fun h ↦ hno z hz
          ((G.mem_closedNeighborSet v z).mpr
            (Or.inr ((mem_funnelActiveNeighbors G ω u v z).mp h).1.1))
        simp only [weightedFunnelLtGraph_adj, nact a.1 haS, nact b.1 hbS, false_and,
          or_false] at hadj
        exact hI.isIndepSet (hSI haS) (hSI hbS) (fun e ↦ hab (Subtype.ext e)) hadj
      nth_rw 1 [← hmap_lift S (fun z hz h ↦ hno z hz h.1)]; rw [vertexSetWeight_map]
      exact (vertexWeight_congr_on fun z hz ↦ (weightedFunnelLtWeight_of_ne G ω u v fun hzu ↦
        hno z.1 (Finset.mem_filter.mp hz).2
          (by rw [hzu]; exact (G.mem_closedNeighborSet v u).mpr (Or.inr hfun.1))).symm).trans_le
        (vertexSetWeight_le_maxIndepWeight hS'ind)
    by_cases hvI : v ∈ I
    · have hb := hlift_out (I.erase v) (Finset.erase_subset v I) fun z hz ↦ by
        rw [G.mem_closedNeighborSet, not_or]; exact ⟨Finset.ne_of_mem_erase hz,
          hI.isIndepSet hvI (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz).symm⟩
      rw [← add_vertexSetWeight_erase ω hvI]; linarith
    · have huI : u ∈ I := huvI.resolve_right hvI
      by_cases hex : ∃ y ∈ I,
          y ∈ G.closedNeighborSet v \ insert u (funnelActiveNeighbors G ω u v : Set V)
      · obtain ⟨y, hyI, hycl, hynot⟩ := hex
        have hyu : y ≠ u := fun e ↦ hynot (by rw [e]; exact Set.mem_insert u _)
        have hadjvy : G.Adj v y := ((G.mem_closedNeighborSet v y).mp hycl).resolve_left fun e ↦
          hvI (e ▸ hyI)
        have hle_yu : ω y + ω u ≤ ω v := le_of_not_gt fun hgt ↦ hynot (Set.mem_insert_of_mem u <|
          (mem_funnelActiveNeighbors G ω u v y).mpr
            ⟨⟨hadjvy, hyu, hI.isIndepSet huI hyI hyu.symm⟩, hgt⟩)
        have hb := hlift_out ((I.erase u).erase y)
          ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) fun z hz ↦ by
            have hzy := Finset.ne_of_mem_erase hz; have hz1 := Finset.mem_of_mem_erase hz
            have hzI := Finset.mem_of_mem_erase hz1; rw [G.mem_closedNeighborSet, not_or]
            exact ⟨fun e ↦ hvI (e ▸ hzI), fun hadjvz ↦ hI.isIndepSet hzI hyI hzy
              (hfun.2 ⟨hadjvz, Finset.ne_of_mem_erase hz1⟩ ⟨hadjvy, hyu⟩ hzy)⟩
        rw [← add_vertexSetWeight_erase ω huI,
          ← add_vertexSetWeight_erase ω (Finset.mem_erase.mpr ⟨hyu, hyI⟩)]; linarith
      · push Not at hex
        have hnadj_u (z : V) (hz : z ∈ I) : ¬ G.Adj u z := fun hadj ↦
          if hzu : z = u then G.loopless.irrefl u (hzu ▸ hadj)
          else hI.isIndepSet huI hz (Ne.symm hzu) hadj
        have hI'ind : (weightedFunnelLtGraph G ω u v).IsIndepSet (liftS I : Set _) := by
          intro a ha b hb hab hadj
          have haI := (Finset.mem_filter.mp ha).2; have hbI := (Finset.mem_filter.mp hb).2
          simp only [weightedFunnelLtGraph_adj, hnadj_u a.1 haI, hnadj_u b.1 hbI, and_false,
            or_false] at hadj
          exact hI.isIndepSet haI hbI (fun e ↦ hab (Subtype.ext e)) hadj
        let u₀ := funnelLtVertexU G ω u v
        have hu₀ : u₀ ∈ liftS I := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, huI⟩
        have hrest := vertexWeight_congr_on (S := (liftS I).erase u₀) (w₂ := ω ∘ Subtype.val)
          fun z hz ↦ weightedFunnelLtWeight_of_ne G ω u v fun hzu ↦
            Finset.ne_of_mem_erase hz (Subtype.ext hzu)
        have hle' := vertexSetWeight_le_maxIndepWeight hI'ind (ω := weightedFunnelLtWeight G ω u v)
        rw [← add_vertexSetWeight_erase _ hu₀, weightedFunnelLtWeight_of_eq G ω u v rfl,
          hrest] at hle'
        rw [← hmap_lift I hex, vertexWeight_map_val_add_erase ω hu₀, funnelLtVertexU_val]
        linarith
  · obtain ⟨I', hI', hI'max⟩ := (weightedFunnelLtGraph G ω u v).exists_isMaxWeightIndepSet
      (weightedFunnelLtWeight G ω u v)
    obtain ⟨hrec_ind, hrec_wt⟩ := reconstruct_lt_isIndepSet_and_weight hfun hlt hI'
    rw [← hI'max, ← hrec_wt]; exact vertexSetWeight_le_maxIndepWeight hrec_ind

/-- **Weighted Funnel — Case 2 reconstruction** (`red:wFunnel`, `41_reduction_rules.tex`, 134). -/
theorem isMaxWeightIndepSet_weightedFunnelLtReconstruct [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {u v : V} (hfun : IsUVFunnel G u v) (hωv : 0 ≤ ω v)
    (hle : ∀ x ∈ G.neighborSet v \ {u}, ω x ≤ ω v) (hlt : ω v < ω u)
    {I' : Finset (FunnelLtVertex G ω u v)}
    (hI' : (weightedFunnelLtGraph G ω u v).IsMaxWeightIndepSet
      (weightedFunnelLtWeight G ω u v) I') :
    G.IsMaxWeightIndepSet ω (weightedFunnelLtReconstruct G ω u v I') := by
  have : Fintype (FunnelLtVertex G ω u v) := Fintype.ofFinite _
  obtain ⟨hrec_ind, hrec_wt⟩ := reconstruct_lt_isIndepSet_and_weight hfun hlt hI'
  exact (G.isMaxWeightIndepSet_iff_isIndepSet_and_vertexSetWeight_eq _ _).mpr ⟨hrec_ind, by
    rw [hrec_wt, hI'.vertexSetWeight_eq_maxIndepWeight,
      ← maxIndepWeight_eq_weightedFunnelLtGraph_add hfun hωv hle hlt]⟩

/-! ### 4. Concrete Figure 2 Witnesses (`tikz/wFunnel.tex`) -/

/-- Five-vertex Figure 2 funnel graph on `Fin 5` (`0 = u, 1 = v, 2 = w, 3 = x, 4 = z`). -/
def fig2FunnelGraph : SimpleGraph (Fin 5) where
  Adj a b := s(a, b) ∈
    ({s(0, 1), s(0, 2), s(1, 2), s(1, 3), s(2, 3), s(0, 4)} : Finset (Sym2 (Fin 5)))
  symm.symm _ _ h := by simpa [Sym2.eq_swap] using h
  loopless.irrefl a h := by fin_cases a <;> simp at h
private instance instDecidableRelFig2FunnelGraphAdj : DecidableRel fig2FunnelGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (s(a, b) ∈ _))
/-- Figure 2 Case 1 weights `(u = 20, v = 21, w = 2, x = 4, z = 10)` (`tikz/wFunnel.tex`). -/
def fig2FunnelWeightGe : Fin 5 → ℝ := ![20, 21, 2, 4, 10]
lemma fig2FunnelWeightGe_def : fig2FunnelWeightGe = (![20, 21, 2, 4, 10] : Fin 5 → ℝ) := by rfl
/-- Figure 2 Case 2 weights `(u = 22, v = 21, w = 2, x = 4, z = 10)` (`tikz/wFunnel.tex`). -/
def fig2FunnelWeightLt : Fin 5 → ℝ := ![22, 21, 2, 4, 10]
lemma fig2FunnelWeightLt_def : fig2FunnelWeightLt = (![22, 21, 2, 4, 10] : Fin 5 → ℝ) := by rfl
private lemma fig2FunnelGraph_maxIndepWeight {ω : Fin 5 → ℝ} (hpos : HasPositiveWeights ω)
    (h14 : ω 1 + ω 4 = 31) (h03 : ω 0 + ω 3 ≤ 31) (h24 : ω 2 + ω 4 ≤ 31) (h34 : ω 3 + ω 4 ≤ 31) :
    fig2FunnelGraph.maxIndepWeight ω = 31 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI, hImax⟩ := fig2FunnelGraph.exists_isMaxWeightIndepSet ω; rw [← hImax]
    have hadj {a b : Fin 5} (ha : a ∈ I) (hb : b ∈ I) (h : fig2FunnelGraph.Adj a b) : False :=
      hI.isIndepSet ha hb (fig2FunnelGraph.ne_of_adj h) h
    have hcov : I ⊆ {0, 3} ∨ I ⊆ {1, 4} ∨ I ⊆ {2, 4} ∨ I ⊆ {3, 4} := by
      by_cases h0 : (0 : Fin 5) ∈ I
      · exact Or.inl fun a ha ↦ by
          fin_cases a <;> dsimp at ha ⊢ <;> first | decide | exact (hadj h0 ha (by decide)).elim
      by_cases h1 : (1 : Fin 5) ∈ I
      · exact Or.inr <| Or.inl fun a ha ↦ by
          fin_cases a <;> dsimp at ha ⊢ <;>
            first | decide | exact (h0 ha).elim | exact (hadj h1 ha (by decide)).elim
      by_cases h2 : (2 : Fin 5) ∈ I
      · exact Or.inr <| Or.inr <| Or.inl fun a ha ↦ by
          fin_cases a <;> dsimp at ha ⊢ <;>
            first | decide | exact (h0 ha).elim | exact (h1 ha).elim |
              exact (hadj h2 ha (by decide)).elim
      · exact Or.inr <| Or.inr <| Or.inr fun a ha ↦ by
          fin_cases a <;> dsimp at ha ⊢ <;>
            first | decide | exact (h0 ha).elim | exact (h1 ha).elim | exact (h2 ha).elim
    rcases hcov with hS | hS | hS | hS <;> exact (vertexSetWeight_mono hpos.nonneg hS).trans
      (by rw [vertexSetWeight_insert ω (by decide), vertexSetWeight_singleton]; linarith)
  · have hle := vertexSetWeight_le_maxIndepWeight (G := fig2FunnelGraph) (ω := ω) (J := {1, 4})
      fun a ha b hb _ hadj ↦ by fin_cases a <;> fin_cases b <;> simp_all [fig2FunnelGraph]
    rw [vertexSetWeight_insert ω (by decide), vertexSetWeight_singleton, h14] at hle; exact hle
/-- Joint verification of Figure 2 (`tikz/wFunnel.tex`): `(0, 1)` is a $u$-$v$-funnel with
positive weights, `ω x ≤ ω v` on `N(v) \ {u}`, `funnelActiveNeighbors = {3}`, positive reduced
weights, `G'.maxIndepWeight = 10`, and `G.maxIndepWeight = 31` in both cases. -/
theorem fig2Funnel_verification :
    IsUVFunnel fig2FunnelGraph 0 1 ∧ HasPositiveWeights fig2FunnelWeightGe ∧
      HasPositiveWeights fig2FunnelWeightLt ∧
      (∀ z ∈ fig2FunnelGraph.neighborSet 1 \ {0}, fig2FunnelWeightGe z ≤ fig2FunnelWeightGe 1) ∧
      (∀ z ∈ fig2FunnelGraph.neighborSet 1 \ {0}, fig2FunnelWeightLt z ≤ fig2FunnelWeightLt 1) ∧
      funnelActiveNeighbors fig2FunnelGraph fig2FunnelWeightGe 0 1 = {3} ∧
      funnelActiveNeighbors fig2FunnelGraph fig2FunnelWeightLt 0 1 = {3} ∧
      HasPositiveWeights (weightedFunnelGeWeight fig2FunnelGraph fig2FunnelWeightGe 0 1) ∧
      HasPositiveWeights (weightedFunnelLtWeight fig2FunnelGraph fig2FunnelWeightLt 0 1) ∧
      fig2FunnelGraph.maxIndepWeight fig2FunnelWeightGe = 31 ∧
      fig2FunnelGraph.maxIndepWeight fig2FunnelWeightLt = 31 ∧
      (∀ [Fintype (FunnelGeVertex fig2FunnelGraph fig2FunnelWeightGe 0 1)],
        (weightedFunnelGeGraph fig2FunnelGraph fig2FunnelWeightGe 0 1).maxIndepWeight
          (weightedFunnelGeWeight fig2FunnelGraph fig2FunnelWeightGe 0 1) = 10) ∧
      (∀ [Fintype (FunnelLtVertex fig2FunnelGraph fig2FunnelWeightLt 0 1)],
        (weightedFunnelLtGraph fig2FunnelGraph fig2FunnelWeightLt 0 1).maxIndepWeight
          (weightedFunnelLtWeight fig2FunnelGraph fig2FunnelWeightLt 0 1) = 10) := by
  have hfun : IsUVFunnel fig2FunnelGraph 0 1 := ⟨by decide, fun a ha b hb _ ↦ by
    simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff] at ha hb
    fin_cases a <;> fin_cases b <;> simp_all [fig2FunnelGraph]⟩
  have hpos1 : HasPositiveWeights fig2FunnelWeightGe := (hasPositiveWeights_iff _).mpr fun a ↦ by
    fin_cases a <;> norm_num [fig2FunnelWeightGe_def]
  have hpos2 : HasPositiveWeights fig2FunnelWeightLt := (hasPositiveWeights_iff _).mpr fun a ↦ by
    fin_cases a <;> norm_num [fig2FunnelWeightLt_def]
  have hmax1 : ∀ z ∈ fig2FunnelGraph.neighborSet 1 \ {0},
      fig2FunnelWeightGe z ≤ fig2FunnelWeightGe 1 := by
    intro z hz; simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff] at hz
    fin_cases z <;> first | exact absurd hz (by decide) | norm_num [fig2FunnelWeightGe_def]
  have hmax2 : ∀ z ∈ fig2FunnelGraph.neighborSet 1 \ {0},
      fig2FunnelWeightLt z ≤ fig2FunnelWeightLt 1 := by
    intro z hz; simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff] at hz
    fin_cases z <;> first | exact absurd hz (by decide) | norm_num [fig2FunnelWeightLt_def]
  have hact1 : funnelActiveNeighbors fig2FunnelGraph fig2FunnelWeightGe 0 1 = {3} := by
    ext a; rw [mem_funnelActiveNeighbors, Finset.mem_singleton]
    fin_cases a <;> simp [fig2FunnelGraph, fig2FunnelWeightGe_def]; norm_num
  have hact2 : funnelActiveNeighbors fig2FunnelGraph fig2FunnelWeightLt 0 1 = {3} := by
    ext a; rw [mem_funnelActiveNeighbors, Finset.mem_singleton]
    fin_cases a <;> simp [fig2FunnelGraph, fig2FunnelWeightLt_def]; norm_num
  have hpos_ge : HasPositiveWeights
      (weightedFunnelGeWeight fig2FunnelGraph fig2FunnelWeightGe 0 1) :=
    (hasPositiveWeights_iff _).mpr fun ⟨z, _⟩ ↦ by
      by_cases hz : z ∈ funnelActiveNeighbors fig2FunnelGraph fig2FunnelWeightGe 0 1
      · rw [weightedFunnelGeWeight_of_mem _ _ _ _ hz]
        rw [hact1, Finset.mem_singleton] at hz; subst hz; norm_num [fig2FunnelWeightGe_def]
      · rw [weightedFunnelGeWeight_of_notMem _ _ _ _ hz]
        exact (hasPositiveWeights_iff _).mp hpos1 z
  have hpos_lt : HasPositiveWeights
      (weightedFunnelLtWeight fig2FunnelGraph fig2FunnelWeightLt 0 1) :=
    (hasPositiveWeights_iff _).mpr fun ⟨z, _⟩ ↦ by
      by_cases hz : z = 0
      · rw [weightedFunnelLtWeight_of_eq _ _ _ _ hz]; norm_num [fig2FunnelWeightLt_def]
      · rw [weightedFunnelLtWeight_of_ne _ _ _ _ hz]
        exact (hasPositiveWeights_iff _).mp hpos2 z
  have hmwis1 : fig2FunnelGraph.maxIndepWeight fig2FunnelWeightGe = 31 :=
    fig2FunnelGraph_maxIndepWeight hpos1 (by norm_num [fig2FunnelWeightGe_def])
      (by norm_num [fig2FunnelWeightGe_def]) (by norm_num [fig2FunnelWeightGe_def])
      (by norm_num [fig2FunnelWeightGe_def])
  have hmwis2 : fig2FunnelGraph.maxIndepWeight fig2FunnelWeightLt = 31 :=
    fig2FunnelGraph_maxIndepWeight hpos2 (by norm_num [fig2FunnelWeightLt_def])
      (by norm_num [fig2FunnelWeightLt_def]) (by norm_num [fig2FunnelWeightLt_def])
      (by norm_num [fig2FunnelWeightLt_def])
  refine ⟨hfun, hpos1, hpos2, hmax1, hmax2, hact1, hact2, hpos_ge, hpos_lt, hmwis1, hmwis2,
    fun [_] ↦ ?_, fun [_] ↦ ?_⟩
  · have hred := maxIndepWeight_eq_weightedFunnelGeGraph_add hfun (hpos1.nonneg 1) hmax1
      (by norm_num [fig2FunnelWeightGe_def])
    rw [hmwis1] at hred; norm_num [fig2FunnelWeightGe_def] at hred; linarith
  · have hred := maxIndepWeight_eq_weightedFunnelLtGraph_add hfun (hpos2.nonneg 1) hmax2
      (by norm_num [fig2FunnelWeightLt_def])
    rw [hmwis2] at hred; norm_num [fig2FunnelWeightLt_def] at hred; linarith
end Papers.arxiv_2412_14198
