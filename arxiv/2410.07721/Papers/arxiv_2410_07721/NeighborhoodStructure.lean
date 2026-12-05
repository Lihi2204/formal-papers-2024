module
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Papers.arxiv_2410_07721.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Neighborhood Structure Around an Extremal Vertex in $\theta_{1,3,3}$-Free Graphs

Defines the neighborhood decomposition around an extremal vertex `uStar` in a `theta133`-free
graph `G` (`U = N_G(uStar)`, `W = V \ N_G[uStar]`, `U₀`, `U₊`, nontrivial components `ℋ`, `W_H`,
`η(H)`), proves `P₅`/`C_{≥5}`-freeness of `G[U]`, external-neighbor disjointness for `4`-cycles,
the edge-count partition and inequality `(1)` with equality iff, and the classification of `C₄`-free
components into trees and unicyclic `K_{1, r} + e` graphs.

## Main declarations

- `Papers.arxiv_2410_07721.induceU`, `Papers.arxiv_2410_07721.compInduce`,
  `Papers.arxiv_2410_07721.extVerts`, `Papers.arxiv_2410_07721.isolatedNbrs`,
  `Papers.arxiv_2410_07721.nonIsolatedNbrs`, `Papers.arxiv_2410_07721.nontrivialComps`,
  `Papers.arxiv_2410_07721.compExtNbrs`, `Papers.arxiv_2410_07721.eta`,
  `Papers.arxiv_2410_07721.HasCycleFour`, `Papers.arxiv_2410_07721.nontrivialTreeComps`.
- `Papers.arxiv_2410_07721.no_path_five_in_neighborSet`,
  `Papers.arxiv_2410_07721.pro_of_cycle_four`,
  `Papers.arxiv_2410_07721.not_adj_outside_comp_of_mem_compExtNbrs_of_hasCycleFour`,
  `Papers.arxiv_2410_07721.disjoint_compExtNbrs_of_hasCycleFour`.
- `Papers.arxiv_2410_07721.card_edgeFinset_eq_partition`,
  `Papers.arxiv_2410_07721.inequality_one`, `Papers.arxiv_2410_07721.inequality_one_div`,
  `Papers.arxiv_2410_07721.inequality_one_eq_iff`.
- `Papers.arxiv_2410_07721.card_supp_eq_four_of_hasCycleFour`,
  `Papers.arxiv_2410_07721.card_edgeFinset_and_degree_bounds_of_hasCycleFour`,
  `Papers.arxiv_2410_07721.unicyclic_star_plus_edge_of_not_isTree`,
  `Papers.arxiv_2410_07721.sum_eta_le_of_forall_not_hasCycleFour`.

## Source correspondence

Formalizes Section 3 (`\label{pro of cycle four}`, inequality `(1)`, and component classification;
lines 127--160, 166--169, 274--286) of `main.tex`.

## Formalization Notes

None.
-/
namespace Papers.arxiv_2410_07721
public section
open SimpleGraph
open scoped Matrix
/-! ### 1. Neighborhood Decomposition and Basic API -/
section NeighborhoodDefs
/-- Induced subgraph `G[U]` on `U = G.neighborSet uStar`. -/
abbrev induceU {V : Type*} (G : SimpleGraph V) (uStar : V) := G.induce (G.neighborSet uStar)
theorem induceU_adj {V : Type*} (G : SimpleGraph V) (uStar : V) (u v : G.neighborSet uStar) :
    (induceU G uStar).Adj u v ↔ G.Adj u.1 v.1 := Iff.rfl
/-- Induced subgraph of `G[U]` on a connected component `H` of `G[U]`. -/
abbrev compInduce {V : Type*} (G : SimpleGraph V) (uStar : V)
    (H : (induceU G uStar).ConnectedComponent) : SimpleGraph H.supp :=
  (induceU G uStar).induce H.supp
/-- Adjacency in `compInduce G uStar H` reduces to adjacency in `G`. -/
theorem compInduce_adj {V : Type*} (G : SimpleGraph V) (uStar : V)
    (H : (induceU G uStar).ConnectedComponent) (u v : H.supp) :
    (compInduce G uStar H).Adj u v ↔ G.Adj u.1.1 v.1.1 := Iff.rfl
/-- Each connected component `H` of `G[U]` induces a connected graph `compInduce G uStar H`. -/
theorem compInduce_connected {V : Type*} (G : SimpleGraph V) (uStar : V)
    (H : (induceU G uStar).ConnectedComponent) : (compInduce G uStar H).Connected :=
  H.connected_toSimpleGraph
section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (uStar : V)
/-- The degree of `u` inside its component `compInduce G uStar H` equals its degree in
`induceU G uStar`. -/
theorem compInduce_degree_eq (H : (induceU G uStar).ConnectedComponent) (u : H.supp)
    [Fintype ((compInduce G uStar H).neighborSet u)] :
    (compInduce G uStar H).degree u = (induceU G uStar).degree u.1 := by
  classical convert (induceU G uStar).degree_induce_of_neighborSet_subset (v := u) fun _ hv ↦
    H.mem_supp_of_adj_mem_supp u.2 hv
/-- External vertices `W = V \ (insert uStar U)`. -/
noncomputable def extVerts : Finset V :=
  by classical exact Finset.univ.filter fun w ↦ w ≠ uStar ∧ ¬ G.Adj uStar w
theorem extVerts_def [DecidablePred fun w ↦ w ≠ uStar ∧ ¬ G.Adj uStar w] :
    extVerts G uStar = Finset.univ.filter fun w ↦ w ≠ uStar ∧ ¬ G.Adj uStar w := by
  classical ext w; simp [extVerts]
@[simp] theorem mem_extVerts_iff (w : V) :
    w ∈ extVerts G uStar ↔ w ≠ uStar ∧ ¬ G.Adj uStar w := by classical simp [extVerts]
/-- Isolated vertices `U₀` of `G[U]`. -/
def isolatedNbrs : Finset V :=
  (G.neighborFinset uStar).filter fun u ↦ ∀ v ∈ G.neighborFinset uStar, ¬ G.Adj u v
theorem isolatedNbrs_def : isolatedNbrs G uStar = (G.neighborFinset uStar).filter
    fun u ↦ ∀ v ∈ G.neighborFinset uStar, ¬ G.Adj u v := by ext u; simp [isolatedNbrs]
@[simp] theorem mem_isolatedNbrs_iff (u : V) : u ∈ isolatedNbrs G uStar ↔
    G.Adj uStar u ∧ ∀ v : V, G.Adj uStar v → ¬ G.Adj u v := by
  simp [isolatedNbrs, mem_neighborFinset]
/-- `isolatedNbrs G uStar` is a subset of `G.neighborFinset uStar`. -/
theorem isolatedNbrs_subset_neighborFinset : isolatedNbrs G uStar ⊆ G.neighborFinset uStar :=
  Finset.filter_subset _ _
theorem mem_isolatedNbrs_iff_degree_eq_zero (u : G.neighborSet uStar) :
    u.1 ∈ isolatedNbrs G uStar ↔ (induceU G uStar).degree u = 0 := by
  rw [mem_isolatedNbrs_iff, ← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero,
    degree_pos_iff_exists_adj]; simp [show G.Adj uStar u.1 from u.2, Subtype.exists]
/-- Non-isolated vertices `U₊` of `G[U]`. -/
def nonIsolatedNbrs : Finset V :=
  (G.neighborFinset uStar).filter fun u ↦ ∃ v ∈ G.neighborFinset uStar, G.Adj u v
theorem nonIsolatedNbrs_def : nonIsolatedNbrs G uStar = (G.neighborFinset uStar).filter
    fun u ↦ ∃ v ∈ G.neighborFinset uStar, G.Adj u v := by ext u; simp [nonIsolatedNbrs]
@[simp] theorem mem_nonIsolatedNbrs_iff (u : V) : u ∈ nonIsolatedNbrs G uStar ↔
    G.Adj uStar u ∧ ∃ v : V, G.Adj uStar v ∧ G.Adj u v := by
  simp [nonIsolatedNbrs, mem_neighborFinset]
/-- `nonIsolatedNbrs G uStar` is a subset of `G.neighborFinset uStar`. -/
theorem nonIsolatedNbrs_subset_neighborFinset :
    nonIsolatedNbrs G uStar ⊆ G.neighborFinset uStar := Finset.filter_subset _ _
theorem mem_nonIsolatedNbrs_iff_degree_pos (u : G.neighborSet uStar) :
    u.1 ∈ nonIsolatedNbrs G uStar ↔ 0 < (induceU G uStar).degree u := by
  rw [mem_nonIsolatedNbrs_iff, degree_pos_iff_exists_adj]
  simp [show G.Adj uStar u.1 from u.2, Subtype.exists]
/-- The isolated and non-isolated neighbor sets `U₀` and `U₊` are disjoint. -/
theorem isolatedNbrs_disjoint_nonIsolatedNbrs :
    Disjoint (isolatedNbrs G uStar) (nonIsolatedNbrs G uStar) :=
  Finset.disjoint_left.mpr fun _ h0 h1 ↦ let ⟨_, v, hv, huv⟩ :=
    (mem_nonIsolatedNbrs_iff G uStar _).mp h1; ((mem_isolatedNbrs_iff G uStar _).mp h0).2 v hv huv
end
/-- The closed neighborhood `insert uStar (G.neighborFinset uStar)` is disjoint from
`extVerts G uStar`. -/
theorem isDisjoint_insert_neighborFinset_extVerts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (uStar : V) :
    Disjoint (insert uStar (G.neighborFinset uStar)) (extVerts G uStar) :=
  Finset.disjoint_left.mpr fun _ hv hw ↦ by simp at hv hw; tauto
/-- The closed neighborhood `insert uStar U` and external set `W` partition `Finset.univ`. -/
theorem insert_neighborFinset_union_extVerts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (uStar : V) :
    insert uStar (G.neighborFinset uStar) ∪ extVerts G uStar = Finset.univ := by
  ext v; simp; tauto
/-- `U₀ ∪ U₊ = U` partitions the neighbor set of `uStar`. -/
theorem isolatedNbrs_union_nonIsolatedNbrs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (uStar : V) :
    isolatedNbrs G uStar ∪ nonIsolatedNbrs G uStar = G.neighborFinset uStar := by
  ext u; simp only [Finset.mem_union, mem_isolatedNbrs_iff, mem_nonIsolatedNbrs_iff,
    mem_neighborFinset]; exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun hu ↦
    if h : ∃ v, G.Adj uStar v ∧ G.Adj u v then .inr ⟨hu, h⟩ else .inl ⟨hu, by simpa using h⟩⟩
/-- Component `H` of `G[U]` is nontrivial (`|V(H)| ≥ 2`). -/
@[expose] def IsNontrivialComp {V : Type*} (G : SimpleGraph V) (uStar : V)
    (H : (induceU G uStar).ConnectedComponent) : Prop := Nontrivial H.supp
theorem isNontrivialComp_def {V : Type*} (G : SimpleGraph V) (uStar : V)
    (H : (induceU G uStar).ConnectedComponent) : IsNontrivialComp G uStar H = Nontrivial H.supp :=
  rfl
@[simp] theorem isNontrivialComp_iff {V : Type*} (G : SimpleGraph V) (uStar : V)
    (H : (induceU G uStar).ConnectedComponent) : IsNontrivialComp G uStar H ↔ Nontrivial H.supp :=
  Iff.rfl
theorem isNontrivialComp_iff_two_le_card {V : Type*} {G : SimpleGraph V} {uStar : V}
    (H : (induceU G uStar).ConnectedComponent) [Fintype H.supp] :
    IsNontrivialComp G uStar H ↔ 2 ≤ Fintype.card H.supp := by
  rw [isNontrivialComp_iff, ← Fintype.one_lt_card_iff_nontrivial]; omega
theorem isNontrivialComp_iff_forall_degree_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (uStar : V) (H : (induceU G uStar).ConnectedComponent) :
    IsNontrivialComp G uStar H ↔
      ∀ u : G.neighborSet uStar, u ∈ H.supp → 0 < (induceU G uStar).degree u := by
  classical
  refine ⟨fun (hnt : Nontrivial H.supp) u hu ↦ (compInduce_degree_eq G uStar H ⟨u, hu⟩).symm ▸
    (compInduce_connected G uStar H).preconnected.degree_pos_of_nontrivial ⟨u, hu⟩, fun hdeg ↦
    let ⟨u, hu⟩ := H.nonempty_supp
    let ⟨v, huv⟩ := (degree_pos_iff_exists_adj _ _).mp (hdeg u hu)
    ⟨⟨⟨u, hu⟩, ⟨v, H.mem_supp_of_adj_mem_supp hu huv⟩, fun h ↦ huv.ne (congrArg (·.1) h)⟩⟩⟩
theorem isNontrivialComp_iff_one_le_card_edgeFinset {V : Type*} {G : SimpleGraph V} {uStar : V}
    (H : (induceU G uStar).ConnectedComponent) [Fintype (compInduce G uStar H).edgeSet] :
    IsNontrivialComp G uStar H ↔ 1 ≤ (compInduce G uStar H).edgeFinset.card := by
  refine ⟨fun ⟨a, b, hab⟩ ↦ match (compInduce_connected G uStar H a b).some with
    | .nil => absurd rfl hab
    | .cons h _ => Finset.card_pos.mpr ⟨s(a, _), mem_edgeFinset.mpr h⟩, fun hc ↦
    let ⟨e, he⟩ := Finset.card_pos.mp hc
    e.ind (fun _ _ he ↦ ⟨⟨_, _, (compInduce G uStar H).ne_of_adj (mem_edgeFinset.mp he)⟩⟩) he⟩
section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (uStar : V)
/-- Finset `ℋ` of nontrivial connected components of `G[U]`. -/
noncomputable def nontrivialComps : Finset (induceU G uStar).ConnectedComponent :=
  by classical exact Finset.univ.filter fun H ↦ IsNontrivialComp G uStar H
theorem nontrivialComps_def [Fintype (induceU G uStar).ConnectedComponent]
    [DecidablePred (IsNontrivialComp G uStar)] : nontrivialComps G uStar =
      Finset.univ.filter fun H ↦ IsNontrivialComp G uStar H := by
  classical ext H; simp [nontrivialComps]
@[simp] theorem mem_nontrivialComps_iff (H : (induceU G uStar).ConnectedComponent) :
    H ∈ nontrivialComps G uStar ↔ IsNontrivialComp G uStar H := by
  classical simp [nontrivialComps]
/-- External neighbors `W_H = N_W(V(H))` in `W` of a component `H` of `G[U]`. -/
noncomputable def compExtNbrs (H : (induceU G uStar).ConnectedComponent) : Finset V :=
  by classical exact Finset.univ.filter fun w ↦
    w ≠ uStar ∧ ¬ G.Adj uStar w ∧ ∃ u : G.neighborSet uStar, u ∈ H.supp ∧ G.Adj u.1 w
@[simp] theorem mem_compExtNbrs_iff (H : (induceU G uStar).ConnectedComponent) (w : V) :
    w ∈ compExtNbrs G uStar H ↔ w ≠ uStar ∧ ¬ G.Adj uStar w ∧
      ∃ u : G.neighborSet uStar, u ∈ H.supp ∧ G.Adj u.1 w := by classical simp [compExtNbrs]
/-- External neighbors `W_H` of any component `H` are contained in `extVerts G uStar`. -/
theorem compExtNbrs_subset_extVerts (H : (induceU G uStar).ConnectedComponent) :
    compExtNbrs G uStar H ⊆ extVerts G uStar := fun _ hw ↦ by
  simp only [mem_compExtNbrs_iff] at hw; simp [hw.1, hw.2.1]
/-- Component weight `η(H) := ∑ u ∈ V(H), (d_H(u) - 1) x_u`. -/
noncomputable def eta (x : V → ℝ) (H : (induceU G uStar).ConnectedComponent) : ℝ :=
  by classical exact ∑ u : H.supp, (((induceU G uStar).degree u.1 : ℝ) - 1) * x u.1.1
theorem eta_def (x : V → ℝ) (H : (induceU G uStar).ConnectedComponent) [Fintype H.supp] :
    eta G uStar x H = ∑ u : H.supp, (((induceU G uStar).degree u.1 : ℝ) - 1) * x u.1.1 := by
  classical simp only [eta]; exact Finset.sum_congr (by ext y; simp) fun _ _ ↦ rfl
/-- Expresses `η(H)` using degrees inside the component subgraph `compInduce G uStar H`. -/
theorem eta_eq_sum_compInduce (x : V → ℝ) (H : (induceU G uStar).ConnectedComponent)
    [Fintype H.supp] [∀ u : H.supp, Fintype ((compInduce G uStar H).neighborSet u)] :
    eta G uStar x H = ∑ u : H.supp, (((compInduce G uStar H).degree u : ℝ) - 1) * x u.1.1 := by
  rw [eta_def]; exact Finset.sum_congr rfl fun u _ ↦ by rw [compInduce_degree_eq]
end
/-- Predicate stating that `G` contains a `4`-cycle. -/
@[expose] def HasCycleFour {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V, [a, b, c, d].Nodup ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
theorem hasCycleFour_def {V : Type*} (G : SimpleGraph V) : HasCycleFour G =
    (∃ a b c d : V, [a, b, c, d].Nodup ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) := rfl
@[simp] theorem hasCycleFour_iff {V : Type*} (G : SimpleGraph V) : HasCycleFour G ↔
    ∃ a b c d : V, [a, b, c, d].Nodup ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := Iff.rfl
private lemma nodup_rot4 {α : Type*} {a b c d : α} (h : [a, b, c, d].Nodup) :
    [b, c, d, a].Nodup := by simp at h ⊢; tauto
private lemma nodup_range_map {α : Type*} (f : ℕ → α) (n : ℕ) (h : ∀ i j, i < n → j < n → i ≠ j →
    f i ≠ f j) : ((List.range n).map f).Nodup := List.nodup_range.map_on fun i hi j hj ↦
  not_imp_not.mp fun hij ↦ h i j (List.mem_range.mp hi) (List.mem_range.mp hj) hij
private lemma nodup_getVert_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) (hij : i ≠ j) :
    p.getVert i ≠ p.getVert j := fun heq ↦ hij (hp.support_nodup.getElem_inj_iff.mp
  (Option.some.inj (by rw [← Walk.getVert_eq_support_getElem p hi,
    ← Walk.getVert_eq_support_getElem p hj, heq])))
private lemma isCycle_getVert_inj {V : Type*} {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) {k : ℕ} (hk : c.length = k + 1) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k)
    (hij : i ≠ j) : c.getVert i ≠ c.getVert j := by
  rw [← Walk.getVert_dropLast (p := c) (by omega), ← Walk.getVert_dropLast (p := c) (by omega)]
  have hl : c.dropLast.length = k := by rw [Walk.length_dropLast, hk]; omega
  exact nodup_getVert_of_isPath hc.isPath_dropLast (hl ▸ hi) (hl ▸ hj) hij
theorem hasCycleFour_iff_exists_isCycle {V : Type*} (G : SimpleGraph V) :
    HasCycleFour G ↔ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4 := by
  refine ⟨fun ⟨a, b, c, d, hnd, hab, hbc, hcd, hda⟩ ↦ ⟨a, .cons hab (.cons hbc (.cons hcd
    (.cons hda .nil))), ?_, rfl⟩, fun ⟨v, c, hc, hlen⟩ ↦ ⟨c.getVert 0, c.getVert 1,
    c.getVert 2, c.getVert 3, nodup_range_map (c.getVert ·) 4 (fun _ _ _ _ hij ↦
      isCycle_getVert_inj hc hlen (by omega) (by omega) hij),
    c.adj_getVert_succ (by omega), c.adj_getVert_succ (by omega),
    c.adj_getVert_succ (by omega), (by rw [← hlen, c.getVert_length, c.getVert_zero] :
      c.getVert 4 = c.getVert 0) ▸ c.adj_getVert_succ (by omega)⟩⟩
  rw [Walk.isCycle_def]
  exact ⟨by simp [Walk.isTrail_def] at hnd ⊢; tauto, by simp, by simpa using nodup_rot4 hnd⟩
theorem hasCycleFour_iff_not_free {V : Type*} (G : SimpleGraph V) :
    HasCycleFour G ↔ ¬ (cycleGraph 4).Free G := by
  rw [hasCycleFour_iff_exists_isCycle, ← cycleGraph_isContained_iff (by decide)]
  simp [IsContained, Free]
end NeighborhoodDefs
/-! ### 2. Forbidden Paths, Long Cycles, and External Neighbors of $C_4$ in $G[U]$ -/
section ForbiddenSubgraphs
private lemma nodup4_elim {α : Type*} {a b c d : α} (h : [a, b, c, d].Nodup) :
    (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d) ∧ c ≠ d := by simp at h; tauto
private lemma nodup6 {α : Type*} {a b c d e f : α} (ha : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f)
    (hb : b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f) (hc : c ≠ d ∧ c ≠ e ∧ c ≠ f) (hd : d ≠ e ∧ d ≠ f)
    (he : e ≠ f) : [a, b, c, d, e, f].Nodup := by simp [ha, hb, hc, hd, he]
private lemma mem_set4_rot {α : Type*} {a b c d x : α} (h : x ∈ ({b, c, d, a} : Set α)) :
    x ∈ ({a, b, c, d} : Set α) := by rcases h with rfl | rfl | rfl | rfl <;> simp
/-- `G[U]` contains no path on `5` vertices (`P₅`, length `4`) when `G` is `theta133`-free. -/
theorem no_path_five_in_neighborSet {V : Type*} {G : SimpleGraph V} (hfree : theta133.Free G)
    {uStar v₀ v₁ v₂ v₃ v₄ : V} (hv₀ : G.Adj uStar v₀) (hv₁ : G.Adj uStar v₁)
    (hv₂ : G.Adj uStar v₂) (hv₃ : G.Adj uStar v₃) (hv₄ : G.Adj uStar v₄)
    (hnodup : [v₀, v₁, v₂, v₃, v₄].Nodup) (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂)
    (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄) : False :=
  not_theta133_free_of_paths uStar v₂ v₀ v₁ v₄ v₃
    (by simp [hv₂.ne, hv₀.ne, hv₁.ne, hv₄.ne, hv₃.ne] at hnodup ⊢; tauto)
    hv₂ hv₀ h01 h12 hv₄ h34.symm h23.symm hfree
/-- Every path in `induceU G uStar` has length at most `3` when `G` is `theta133`-free. -/
theorem length_le_three_of_isPath_induceU {V : Type*} {G : SimpleGraph V}
    (hfree : theta133.Free G) {uStar : V} {u v : G.neighborSet uStar}
    {p : (induceU G uStar).Walk u v} (hp : p.IsPath) : p.length ≤ 3 :=
  by_contra fun hgt ↦ have h4 : 4 ≤ p.length := by omega
  no_path_five_in_neighborSet hfree (p.getVert 0).2 (p.getVert 1).2 (p.getVert 2).2
    (p.getVert 3).2 (p.getVert 4).2 (nodup_range_map (fun i ↦ (p.getVert i).1) 5 fun _ _ hi hj
      hij h ↦ nodup_getVert_of_isPath hp (by omega) (by omega) hij (Subtype.ext h))
    (p.adj_getVert_succ (by omega)) (p.adj_getVert_succ (by omega))
    (p.adj_getVert_succ (by omega)) (p.adj_getVert_succ (by omega))
/-- Every cycle in `induceU G uStar` has length at most `4` when `G` is `theta133`-free. -/
theorem no_cycle_five_le_in_neighborSet {V : Type*} {G : SimpleGraph V} (hfree : theta133.Free G)
    {uStar : V} {u : G.neighborSet uStar} {c : (induceU G uStar).Walk u u} (hc : c.IsCycle) :
    c.length ≤ 4 := by
  have h := length_le_three_of_isPath_induceU hfree hc.isPath_dropLast
  rw [Walk.length_dropLast] at h; omega

/-- Every cycle in `induceU G uStar` has length `3` or `4` when `G` is `theta133`-free. -/
theorem cycle_length_eq_three_or_four_of_induceU {V : Type*} {G : SimpleGraph V}
    (hfree : theta133.Free G) {uStar : V} {u : G.neighborSet uStar}
    {c : (induceU G uStar).Walk u u} (hc : c.IsCycle) : c.length = 3 ∨ c.length = 4 := by
  have hle := no_cycle_five_le_in_neighborSet hfree hc; have hge := hc.three_le_length; omega

/-- No connected component `H` of `G[U]` contains a path on `5` vertices (`P₅`) when `G` is
`theta133`-free. -/
theorem no_path_five_in_compInduce {V : Type*} {G : SimpleGraph V} (hfree : theta133.Free G)
    {uStar : V} {H : (induceU G uStar).ConnectedComponent} {v₀ v₁ v₂ v₃ v₄ : H.supp}
    (hnodup : [v₀, v₁, v₂, v₃, v₄].Nodup) (h01 : (compInduce G uStar H).Adj v₀ v₁)
    (h12 : (compInduce G uStar H).Adj v₁ v₂) (h23 : (compInduce G uStar H).Adj v₂ v₃)
    (h34 : (compInduce G uStar H).Adj v₃ v₄) : False :=
  no_path_five_in_neighborSet hfree v₀.1.2 v₁.1.2 v₂.1.2 v₃.1.2 v₄.1.2
    (hnodup.map fun _ _ h ↦ Subtype.ext (Subtype.ext h)) h01 h12 h23 h34

/-- Every cycle in a component `H` of `G[U]` has length `3` or `4` when `G` is `theta133`-free. -/
theorem cycle_length_eq_three_or_four_of_compInduce {V : Type*} {G : SimpleGraph V}
    (hfree : theta133.Free G) {uStar : V} {H : (induceU G uStar).ConnectedComponent}
    {u : H.supp} {c : (compInduce G uStar H).Walk u u} (hc : c.IsCycle) :
    c.length = 3 ∨ c.length = 4 := by
  simpa only [Walk.length_map] using cycle_length_eq_three_or_four_of_induceU hfree
    (hc.map (f := (Embedding.induce (G := _) H.supp).toHom) Subtype.val_injective)
private lemma c4_unique_nbr {V : Type*} {G : SimpleGraph V} (hfree : theta133.Free G)
    {uStar u₁ u₂ u₃ u₄ w a v : V} (hu₁ : G.Adj uStar u₁) (hu₂ : G.Adj uStar u₂)
    (hu₃ : G.Adj uStar u₃) (hu₄ : G.Adj uStar u₄) (hnodup : [u₁, u₂, u₃, u₄].Nodup)
    (h12 : G.Adj u₁ u₂) (h23 : G.Adj u₂ u₃) (h34 : G.Adj u₃ u₄) (h41 : G.Adj u₄ u₁)
    (hw_ne : w ≠ uStar) (hw_na : ¬ G.Adj uStar w) (ha : a ∈ ({u₁, u₂, u₃, u₄} : Set V))
    (haw : G.Adj a w) (hv : G.Adj uStar v) (hvw : G.Adj v w) : v = a := by
  have base {p₁ p₂ p₃ p₄ : V} (hp1 : G.Adj uStar p₁) (hp2 : G.Adj uStar p₂)
      (hp3 : G.Adj uStar p₃) (hp4 : G.Adj uStar p₄) (hpnd : [p₁, p₂, p₃, p₄].Nodup)
      (h12' : G.Adj p₁ p₂) (h23' : G.Adj p₂ p₃) (h34' : G.Adj p₃ p₄) (h41' : G.Adj p₄ p₁)
      (hp1w : G.Adj p₁ w) : v = p₁ := by_contra fun hv1 ↦ by
    have hne : ∀ {z}, G.Adj uStar z → z ≠ w := fun hz h ↦ hw_na (h ▸ hz)
    have ⟨⟨h12n, h13n, h14n⟩, ⟨h23n, h24n⟩, h34n⟩ := nodup4_elim hpnd
    rcases eq_or_ne v p₃ with rfl | hv3
    · exact not_theta133_free_of_paths p₁ p₂ p₄ uStar w v (nodup6 ⟨h12n, h14n, hp1.ne.symm,
        hne hp1, h13n⟩ ⟨h24n, hp2.ne.symm, hne hp2, h23n⟩ ⟨hp4.ne.symm, hne hp4, h34n.symm⟩
        ⟨hw_ne.symm, hv.ne⟩ (hne hv).symm) h12' h41'.symm hp4.symm hp2 hp1w hvw.symm h23'.symm
        hfree
    · have tri {q} (hq : G.Adj uStar q) (h3q : G.Adj p₃ q) (hq1 : G.Adj q p₁) (hqn1 : p₁ ≠ q)
          (hqn3 : p₃ ≠ q) (hqv : q ≠ v) : False := not_theta133_free_of_paths uStar p₁ p₃ q v w
        (nodup6 ⟨hp1.ne, hp3.ne, hq.ne, hv.ne, hw_ne.symm⟩ ⟨h13n, hqn1, Ne.symm hv1, hne hp1⟩
          ⟨hqn3, Ne.symm hv3, hne hp3⟩ ⟨hqv, hne hq⟩ (hne hv)) hp1 hp3 h3q hq1 hv hvw hp1w.symm
        hfree
      exact (eq_or_ne v p₄).elim (fun h ↦ tri hp2 h23'.symm h12'.symm h12n h23n.symm (h ▸ h24n))
        (fun hv4 ↦ tri hp4 h34' h41' h14n h34n hv4.symm)
  rcases ha with rfl | rfl | rfl | rfl
  · exact base hu₁ hu₂ hu₃ hu₄ hnodup h12 h23 h34 h41 haw
  · exact base hu₂ hu₃ hu₄ hu₁ (nodup_rot4 hnodup) h23 h34 h41 h12 haw
  · exact base hu₃ hu₄ hu₁ hu₂ (nodup_rot4 (nodup_rot4 hnodup)) h34 h41 h12 h23 haw
  · exact base hu₄ hu₁ hu₂ hu₃ (nodup_rot4 (nodup_rot4 (nodup_rot4 hnodup))) h41 h12 h23 h34 haw
/-- External-neighbor disjointness for `4`-cycles: if `u₁ - u₂ - u₃ - u₄ - u₁` is a `4`-cycle
in `G[U]`, then no vertex `w ∈ W` has two distinct neighbors among `{u₁, u₂, u₃, u₄}`. -/
theorem pro_of_cycle_four {V : Type*} {G : SimpleGraph V} (hfree : theta133.Free G)
    {uStar u₁ u₂ u₃ u₄ w : V} (hu₁ : G.Adj uStar u₁) (hu₂ : G.Adj uStar u₂)
    (hu₃ : G.Adj uStar u₃) (hu₄ : G.Adj uStar u₄) (hnodup : [u₁, u₂, u₃, u₄].Nodup)
    (h12 : G.Adj u₁ u₂) (h23 : G.Adj u₂ u₃) (h34 : G.Adj u₃ u₄) (h41 : G.Adj u₄ u₁)
    (hw_ne : w ≠ uStar) (hw_not_adj : ¬ G.Adj uStar w) {a b : V}
    (ha : a ∈ ({u₁, u₂, u₃, u₄} : Set V)) (hb : b ∈ ({u₁, u₂, u₃, u₄} : Set V))
    (hab : a ≠ b) (haw : G.Adj a w) : ¬ G.Adj b w := fun hbw ↦ hab (c4_unique_nbr hfree hu₁ hu₂
  hu₃ hu₄ hnodup h12 h23 h34 h41 hw_ne hw_not_adj ha haw
  (by rcases hb with rfl | rfl | rfl | rfl <;> assumption) hbw).symm
/-- If `w ∈ W` is adjacent to a vertex on a `4`-cycle `{u₁, u₂, u₃, u₄}` in `G[U]`, then
`w` cannot be adjacent to any vertex `v ∈ U` outside `{u₁, u₂, u₃, u₄}`. -/
theorem not_adj_outside_of_mem_cycle_four {V : Type*} {G : SimpleGraph V}
    (hfree : theta133.Free G) {uStar u₁ u₂ u₃ u₄ w v : V} (hu₁ : G.Adj uStar u₁)
    (hu₂ : G.Adj uStar u₂) (hu₃ : G.Adj uStar u₃) (hu₄ : G.Adj uStar u₄)
    (hnodup : [u₁, u₂, u₃, u₄].Nodup) (h12 : G.Adj u₁ u₂) (h23 : G.Adj u₂ u₃)
    (h34 : G.Adj u₃ u₄) (h41 : G.Adj u₄ u₁) (hw_ne : w ≠ uStar) (hw_not_adj : ¬ G.Adj uStar w)
    {a : V} (ha : a ∈ ({u₁, u₂, u₃, u₄} : Set V)) (haw : G.Adj a w)
    (hv : G.Adj uStar v) (hv_out : v ∉ ({u₁, u₂, u₃, u₄} : Set V)) : ¬ G.Adj v w := fun hvw ↦
  hv_out (c4_unique_nbr hfree hu₁ hu₂ hu₃ hu₄ hnodup h12 h23 h34 h41
    hw_ne hw_not_adj ha haw hv hvw ▸ ha)
/-- If `H` contains a `4`-cycle `{a, b, c, d}`, then every vertex of `H` is in `{a, b, c, d}`. -/
theorem mem_cycle_four_of_hasCycleFour {V : Type*} {G : SimpleGraph V} (hfree : theta133.Free G)
    {uStar : V} {H : (induceU G uStar).ConnectedComponent} {a b c d : H.supp}
    (hnodup : [a, b, c, d].Nodup) (hab : (compInduce G uStar H).Adj a b)
    (hbc : (compInduce G uStar H).Adj b c) (hcd : (compInduce G uStar H).Adj c d)
    (hda : (compInduce G uStar H).Adj d a) (u : H.supp) : u ∈ ({a, b, c, d} : Set H.supp) := by
  refine IsCompClosed.reachable_mem ?_ (by simp) (compInduce_connected G uStar H a u)
  intro x y hx hxy; by_contra hy
  have go {p q r s : H.supp} (hp : [p, q, r, s].Nodup) (hpq : (compInduce G uStar H).Adj p q)
      (hqr : (compInduce G uStar H).Adj q r) (hrs : (compInduce G uStar H).Adj r s)
      (hyn : y ∉ ({p, q, r, s} : Set H.supp)) (hyp : (compInduce G uStar H).Adj y p) :=
    no_path_five_in_compInduce hfree (List.nodup_cons.mpr ⟨fun h ↦ hyn (by simpa using h), hp⟩)
      hyp hpq hqr hrs
  let m1 := hy ∘ mem_set4_rot
  rcases hx with rfl | rfl | rfl | rfl <;> [exact go hnodup hab hbc hcd hy hxy.symm;
    exact go (nodup_rot4 hnodup) hbc hcd hda m1 hxy.symm;
    exact go (nodup_rot4 (nodup_rot4 hnodup)) hcd hda hab (m1 ∘ mem_set4_rot) hxy.symm;
    exact go (nodup_rot4 (nodup_rot4 (nodup_rot4 hnodup))) hda hab hbc
      (m1 ∘ mem_set4_rot ∘ mem_set4_rot) hxy.symm]
private lemma c4_comp_unique_nbr {V : Type*} {G : SimpleGraph V} (hfree : theta133.Free G)
    {uStar w : V} {H : (induceU G uStar).ConnectedComponent} (hC4 : HasCycleFour (compInduce G
      uStar H)) (hw_ne : w ≠ uStar) (hw_nadj : ¬ G.Adj uStar w) {u v : G.neighborSet uStar}
    (hu : u ∈ H.supp) (huw : G.Adj u.1 w) (hvw : G.Adj v.1 w) : v = u := by
  obtain ⟨a, b, c, d, hnd, hab, hbc, hcd, hda⟩ := hC4
  have hu_mem : u.1 ∈ ({a.1.1, b.1.1, c.1.1, d.1.1} : Set V) := by
    simpa [Subtype.ext_iff] using mem_cycle_four_of_hasCycleFour hfree hnd hab hbc hcd hda ⟨u, hu⟩
  exact Subtype.ext (c4_unique_nbr hfree a.1.2 b.1.2 c.1.2 d.1.2
    (hnd.map fun _ _ h ↦ Subtype.ext (Subtype.ext h)) hab hbc hcd hda hw_ne hw_nadj hu_mem huw
    v.2 hvw)
/-- If `H` contains a `4`-cycle and `w ∈ W_H`, then `w` has no neighbor in `U \ V(H)`. -/
theorem not_adj_outside_comp_of_mem_compExtNbrs_of_hasCycleFour {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : theta133.Free G) {uStar : V}
    {H : (induceU G uStar).ConnectedComponent} (hC4 : HasCycleFour (compInduce G uStar H))
    {w : V} (hw : w ∈ compExtNbrs G uStar H) {v : G.neighborSet uStar} (hv : v ∉ H.supp) :
    ¬ G.Adj v.1 w := fun hvw ↦ by
  obtain ⟨hw_ne, hw_nadj, u, hu_supp, huw⟩ := (mem_compExtNbrs_iff G uStar H w).mp hw
  exact hv (c4_comp_unique_nbr hfree hC4 hw_ne hw_nadj hu_supp huw hvw ▸ hu_supp)
/-- If `H₁` contains a `4`-cycle and `H₁ ≠ H₂`, then `W_{H₁}` and `W_{H₂}` are disjoint. -/
theorem disjoint_compExtNbrs_of_hasCycleFour {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hfree : theta133.Free G) {uStar : V}
    {H₁ H₂ : (induceU G uStar).ConnectedComponent}
    (hC4 : HasCycleFour (compInduce G uStar H₁)) (hne : H₁ ≠ H₂) :
    Disjoint (compExtNbrs G uStar H₁) (compExtNbrs G uStar H₂) :=
  Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
    obtain ⟨_, _, v, hv2, hvw⟩ := (mem_compExtNbrs_iff G uStar H₂ w).mp hw2
    exact not_adj_outside_comp_of_mem_compExtNbrs_of_hasCycleFour hfree hC4 hw1
      (fun h ↦ hne (H₁.eq_of_common_vertex h hv2)) hvw
/-- If `H` contains a `4`-cycle and `w ∈ W_H`, then `w` has a unique neighbor in `U`. -/
theorem card_neighborFinset_filter_adj_eq_one_of_mem_compExtNbrs_of_hasCycleFour
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : theta133.Free G) {uStar : V} {H : (induceU G uStar).ConnectedComponent}
    (hC4 : HasCycleFour (compInduce G uStar H)) {w : V} (hw : w ∈ compExtNbrs G uStar H) :
    ((G.neighborFinset uStar).filter fun u ↦ G.Adj u w).card = 1 := by
  obtain ⟨hw_ne, hw_nadj, u, hu_supp, huw⟩ := (mem_compExtNbrs_iff G uStar H w).mp hw
  refine Finset.card_eq_one.mpr ⟨u.1, Finset.eq_singleton_iff_unique_mem.mpr ⟨by
    simp [mem_neighborFinset, show G.Adj uStar u.1 from u.2, huw], fun v hv ↦ congrArg (·.1)
    (c4_comp_unique_nbr (v := ⟨v, (mem_neighborFinset _ _ _).mp (Finset.mem_filter.mp hv).1⟩)
      hfree hC4 hw_ne hw_nadj hu_supp huw (Finset.mem_filter.mp hv).2)⟩⟩
end ForbiddenSubgraphs
/-! ### 3. Edge-Count Decomposition and Inequality (1) -/
section InequalityOne
private lemma degree_eq_zero_of_not_isNontrivialComp {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {uStar : V}
    {H : (induceU G uStar).ConnectedComponent} (h : ¬ IsNontrivialComp G uStar H)
    {u : G.neighborSet uStar} (hu : u ∈ H.supp) : (induceU G uStar).degree u = 0 :=
  by_contra fun hne ↦ let ⟨v, huv⟩ := (degree_pos_iff_exists_adj _ _).mp (Nat.pos_of_ne_zero hne)
  h ⟨⟨⟨u, hu⟩, ⟨v, H.mem_supp_of_adj_mem_supp hu huv⟩, fun e ↦ huv.ne (congrArg (·.1) e)⟩⟩
/-- Rewrites `(compInduce G uStar H).edgeSet.ncard` as `(compInduce G uStar H).edgeFinset.card`. -/
theorem compInduce_edgeSet_ncard {V : Type*} {G : SimpleGraph V} {uStar : V}
    (H : (induceU G uStar).ConnectedComponent) [Fintype (compInduce G uStar H).edgeSet] :
    (compInduce G uStar H).edgeSet.ncard = (compInduce G uStar H).edgeFinset.card := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
private lemma interedges_card_eq_right {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : Finset V) : (G.interedges s t).card = ∑ w ∈ t, (s.filter fun u ↦ G.Adj u w).card := by
  rw [interedges_def]; simp only [Finset.card_filter, Finset.sum_product]; exact Finset.sum_comm
private lemma card_filter_adj_eq_deg {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) (F : Finset V) (hF : ∀ v, v ∈ F ↔ v ∈ S) (u : S)
    [Fintype ((G.induce S).neighborSet u)] :
    (F.filter (G.Adj u.1)).card = (G.induce S).degree u := by
  rw [← card_neighborFinset_eq_degree]
  exact Finset.card_bij (fun v hv ↦ ⟨v, (hF v).mp (Finset.mem_filter.mp hv).1⟩) (fun _ hv ↦
    (mem_neighborFinset (G.induce S) _ _).mpr (Finset.mem_filter.mp hv).2) (fun _ _ _ _ h ↦
    congrArg (·.1) h) fun b hb ↦ ⟨b.1, Finset.mem_filter.mpr ⟨(hF _).mpr b.2,
    (mem_neighborFinset (G.induce S) _ _).mp hb⟩, rfl⟩
private def suppEquiv {V : Type*} {G : SimpleGraph V} {uStar : V}
    (H : (induceU G uStar).ConnectedComponent) :
    {u // (induceU G uStar).connectedComponentMk u = H} ≃ H.supp :=
  Equiv.subtypeEquivRight fun u ↦ (ConnectedComponent.mem_supp_iff H u).symm
section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (uStar : V)
/-- Sum of `eta` over all nontrivial components of `G[U]` equals the sum of
`(d_U(u) - 1) * x_u` over non-isolated vertices `u ∈ U₊`. -/
theorem sum_nontrivialComps_eta_eq (x : V → ℝ) :
    ∑ H ∈ nontrivialComps G uStar, eta G uStar x H = ∑ u : G.neighborSet uStar,
      if 0 < (induceU G uStar).degree u then (((induceU G uStar).degree u : ℝ) - 1) * x u.1
      else 0 := by classical
  let f : G.neighborSet uStar → ℝ := fun u ↦ if 0 < (induceU G uStar).degree u then
    (((induceU G uStar).degree u : ℝ) - 1) * x u.1 else 0
  rw [(Fintype.sum_fiberwise (induceU G uStar).connectedComponentMk f).symm,
    ← Finset.sum_subset (Finset.subset_univ _)]
  · refine Finset.sum_congr rfl fun H hH ↦ ?_
    rw [Fintype.sum_equiv (suppEquiv H) (fun u ↦ f u.1) (fun u : H.supp ↦ f u.1) fun _ ↦ rfl, eta]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [f, (isNontrivialComp_iff_forall_degree_pos
      G uStar H).mp ((mem_nontrivialComps_iff G uStar H).mp hH) u.1 u.2]
  · exact fun H _ hH ↦ Finset.sum_eq_zero fun u _ ↦ by simp [f,
      degree_eq_zero_of_not_isNontrivialComp ((mem_nontrivialComps_iff G uStar H).not.mp hH) u.2]

/-- Total edge count `e(U₊)` of `G[U]` equals the sum of edge counts across nontrivial
components. -/
theorem card_edgeFinset_induceU_eq_sum_nontrivialComps : (induceU G uStar).edgeFinset.card =
    ∑ H ∈ nontrivialComps G uStar, (compInduce G uStar H).edgeSet.ncard := by
  classical
  have hcomp (H) : ∑ u : {u // (induceU G uStar).connectedComponentMk u = H},
      (induceU G uStar).degree u.1 = 2 * (compInduce G uStar H).edgeSet.ncard := by
    rw [Fintype.sum_equiv (suppEquiv H) (fun u ↦ (induceU G uStar).degree u.1)
      (fun u : H.supp ↦ (induceU G uStar).degree u.1) fun _ ↦ rfl,
      Finset.sum_congr rfl fun u _ ↦ (compInduce_degree_eq G uStar H u).symm,
      sum_degrees_eq_twice_card_edges, compInduce_edgeSet_ncard]
  have h2 := (induceU G uStar).sum_degrees_eq_twice_card_edges
  rw [← Fintype.sum_fiberwise (induceU G uStar).connectedComponentMk] at h2
  simp_rw [hcomp, ← Finset.mul_sum] at h2
  rw [← Finset.sum_subset (Finset.subset_univ (nontrivialComps G uStar)) fun H _ hH ↦ by
    have := hcomp H; rw [Finset.sum_eq_zero fun u _ ↦ degree_eq_zero_of_not_isNontrivialComp
      ((mem_nontrivialComps_iff G uStar H).not.mp hH) u.2] at this; omega] at h2; omega
private lemma sum_univ_eq_partition {M : Type*} [AddCommMonoid M] (f : V → M) : ∑ v : V, f v =
    f uStar + ∑ u ∈ G.neighborFinset uStar, f u + ∑ w ∈ extVerts G uStar, f w := by
  classical rw [← insert_neighborFinset_union_extVerts G uStar, Finset.sum_union
    (isDisjoint_insert_neighborFinset_extVerts G uStar), Finset.sum_insert (by simp), add_assoc]
private lemma sum_neighborFinset_eq_neighborSet {M : Type*} [AddCommMonoid M] (f : V → M) :
    ∑ u ∈ G.neighborFinset uStar, f u = ∑ u : G.neighborSet uStar, f u.1 :=
  (Finset.sum_coe_sort _ _).symm.trans (Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦
    mem_neighborFinset G uStar _) _ _ fun _ ↦ rfl)
private lemma card_filter_neighborFinset_adj_eq_degree (u : G.neighborSet uStar) :
    ((G.neighborFinset uStar).filter fun u' ↦ G.Adj u' u.1).card = (induceU G uStar).degree u :=
  by simpa [G.adj_comm] using
    card_filter_adj_eq_deg G _ _ (fun _ ↦ mem_neighborFinset G uStar _) u
/-- Edge-count decomposition: `G.edgeFinset.card = #U + e(U₊) + e(U, W) + e(W)`. -/
theorem card_edgeFinset_eq_partition : G.edgeFinset.card =
    (G.neighborFinset uStar).card + (induceU G uStar).edgeFinset.card +
      (G.interedges (G.neighborFinset uStar) (extVerts G uStar)).card +
      (G.induce (extVerts G uStar : Set V)).edgeFinset.card := by classical
  let U := G.neighborFinset uStar; let W := extVerts G uStar
  have hdeg (v : V) : G.degree v = (if G.Adj v uStar then 1 else 0) +
      (U.filter fun u ↦ G.Adj u v).card + (W.filter (G.Adj v)).card := by
    simp_rw [← card_neighborFinset_eq_degree, show G.neighborFinset v = Finset.univ.filter
      (G.Adj v) from by ext; simp, Finset.card_filter, sum_univ_eq_partition G uStar]
    simp only [U, W, G.adj_comm]
  have hU_sum : ∑ u ∈ U, G.degree u =
      U.card + 2 * (induceU G uStar).edgeFinset.card + (G.interedges U W).card := by
    simp_rw [hdeg, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun u hu ↦ ite_eq_left_iff.mpr fun h ↦ absurd
      ((mem_neighborFinset _ _ _).mp hu).symm h, Finset.sum_const, smul_eq_mul, mul_one,
      sum_neighborFinset_eq_neighborSet, Finset.sum_congr rfl fun u _ ↦
        card_filter_neighborFinset_adj_eq_degree G uStar u,
      (induceU G uStar).sum_degrees_eq_twice_card_edges, interedges_def]
    simp only [U, W, Finset.card_filter, Finset.sum_product]
  have hW_sum : ∑ w ∈ W, G.degree w =
      (G.interedges U W).card + 2 * (G.induce (W : Set V)).edgeFinset.card := by
    simp_rw [hdeg, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun w hw ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm
      ((mem_extVerts_iff G uStar w).mp hw).2, Finset.sum_const_zero, zero_add,
      show ∑ w ∈ W, (W.filter (G.Adj w)).card = 2 * (G.induce (W : Set V)).edgeFinset.card from
        (Finset.sum_coe_sort W _).symm.trans ((Fintype.sum_equiv (Equiv.refl _) _ _ fun w ↦
          card_filter_adj_eq_deg G _ W (fun _ ↦ Iff.rfl) w).trans
          (G.induce (W : Set V)).sum_degrees_eq_twice_card_edges), interedges_card_eq_right]
  have hG := G.sum_degrees_eq_twice_card_edges; rw [sum_univ_eq_partition G uStar,
    ← card_neighborFinset_eq_degree] at hG; dsimp only [U, W] at hU_sum hW_sum; omega
end
private lemma sq_sub_mul_uStar_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (uStar : V) {x : V → ℝ} (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) :
    (G.adjSpectralRadius ^ 2 - G.adjSpectralRadius) * x uStar =
      ((G.neighborFinset uStar).card : ℝ) * x uStar + ∑ H ∈ nontrivialComps G uStar,
        eta G uStar x H + ∑ w ∈ extVerts G uStar, (((G.neighborFinset uStar).filter fun u ↦
        G.Adj u w).card : ℝ) * x w - ∑ u ∈ isolatedNbrs G uStar, x u := by classical
  let U := G.neighborFinset uStar
  have heig (v : V) : ∑ z : V, (if G.Adj v z then x z else 0) = G.adjSpectralRadius * x v := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hx_eig v
  have h1 : G.adjSpectralRadius * x uStar = ∑ u ∈ U, x u := by
    rw [← heig uStar, ← Finset.sum_filter]; congr 1; ext u; simp [U, mem_neighborFinset]
  have h2 : G.adjSpectralRadius ^ 2 * x uStar =
      ∑ v : V, ((U.filter fun u ↦ G.Adj u v).card : ℝ) * x v := by
    rw [sq, mul_assoc, h1, Finset.mul_sum, Finset.sum_congr rfl fun u _ ↦ (heig u).symm,
      Finset.sum_comm]; simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  dsimp only [U] at h1 h2; rw [sum_univ_eq_partition G uStar, Finset.filter_true_of_mem fun u hu ↦
    ((mem_neighborFinset _ _ _).mp hu).symm, sum_neighborFinset_eq_neighborSet] at h2
  simp_rw [card_filter_neighborFinset_adj_eq_degree] at h2
  have hcomb : ∑ H ∈ nontrivialComps G uStar, eta G uStar x H = (∑ u : G.neighborSet uStar,
      ((induceU G uStar).degree u : ℝ) * x u.1) - (∑ u ∈ G.neighborFinset uStar, x u -
      ∑ u ∈ isolatedNbrs G uStar, x u) := by
    rw [sum_nontrivialComps_eta_eq, ← Finset.inter_eq_right.mpr
      (isolatedNbrs_subset_neighborFinset G uStar), ← Finset.filter_mem_eq_inter,
      Finset.sum_filter]; simp_rw [sum_neighborFinset_eq_neighborSet, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; simp only [mem_isolatedNbrs_iff_degree_eq_zero]
    rcases Nat.eq_zero_or_pos ((induceU G uStar).degree u) with hz | hp <;>
      [simp [hz]; simp [hp, Nat.ne_of_gt hp, sub_mul]]
  rw [sub_mul, h2, h1]; linarith
private lemma sum_ext_mul_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (uStar : V) {x : V → ℝ} (hu : ∀ v : V, x v ≤ x uStar) : ∑ w ∈ extVerts G uStar,
      (((G.neighborFinset uStar).filter fun u ↦ G.Adj u w).card : ℝ) * x w ≤
      ((G.interedges (G.neighborFinset uStar) (extVerts G uStar)).card : ℝ) * x uStar := by
  rw [interedges_card_eq_right, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hu w) (Nat.cast_nonneg _)
private lemma m_sub_one_mul_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (uStar : V) {m : ℕ} (hG_card : G.edgeFinset.card = m) (x : V → ℝ) : ((m : ℝ) - 1) * x uStar =
      ((G.neighborFinset uStar).card : ℝ) * x uStar + ((induceU G uStar).edgeFinset.card : ℝ) *
      x uStar + ((G.interedges (G.neighborFinset uStar) (extVerts G uStar)).card : ℝ) * x uStar +
      ((G.induce (extVerts G uStar : Set V)).edgeFinset.card : ℝ) * x uStar - x uStar := by
  rw [← hG_card, card_edgeFinset_eq_partition G uStar]; push_cast; ring
/-- Fundamental lower bound on `∑ H ∈ ℋ, η(H)` in terms of `e(U₊)`, `e(W)`, and the
isolated-neighbor weights `x u` when `(1 + √(4m - 3)) / 2 ≤ G.adjSpectralRadius`. -/
theorem inequality_one {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {uStar : V} {m : ℕ} (hG_card : G.edgeFinset.card = m) (hm : 1 ≤ m)
    {x : V → ℝ} (hx_pos : ∀ v : V, 0 < x v)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (hu : ∀ v : V, x v ≤ x uStar)
    (hbound : (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 ≤ G.adjSpectralRadius) :
    (((induceU G uStar).edgeFinset.card : ℝ) +
        ((G.induce (extVerts G uStar : Set V)).edgeFinset.card : ℝ) - 1) * x uStar +
      ∑ u ∈ isolatedNbrs G uStar, x u ≤ ∑ H ∈ nontrivialComps G uStar, eta G uStar x H := by
  linarith [mul_le_mul_of_nonneg_right (sub_one_le_sq_sub_of_extremal_bound_le hm hbound)
    (hx_pos uStar).le, sq_sub_mul_uStar_eq uStar hx_eig, sum_ext_mul_le G uStar hu,
    m_sub_one_mul_eq uStar hG_card x]

/-- Divided form of `inequality_one`, factoring out `x uStar > 0` across isolated-neighbor
weights. -/
theorem inequality_one_div {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {uStar : V} {m : ℕ} (hG_card : G.edgeFinset.card = m) (hm : 1 ≤ m)
    {x : V → ℝ} (hx_pos : ∀ v : V, 0 < x v)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (hu : ∀ v : V, x v ≤ x uStar)
    (hbound : (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 ≤ G.adjSpectralRadius) :
    (((induceU G uStar).edgeFinset.card : ℝ) +
        ((G.induce (extVerts G uStar : Set V)).edgeFinset.card : ℝ) +
        (∑ u ∈ isolatedNbrs G uStar, x u / x uStar) - 1) * x uStar ≤
      ∑ H ∈ nontrivialComps G uStar, eta G uStar x H := by
  linarith [inequality_one hG_card hm hx_pos hx_eig hu hbound, show (∑ u ∈ isolatedNbrs G uStar,
    x u / x uStar) * x uStar = ∑ u ∈ isolatedNbrs G uStar, x u by
      simp only [Finset.sum_mul, div_mul_cancel₀ _ (hx_pos uStar).ne']]
/-- Equality characterization for `inequality_one`. -/
theorem inequality_one_eq_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {uStar : V} {m : ℕ} (hG_card : G.edgeFinset.card = m) (hm : 1 ≤ m)
    {x : V → ℝ} (hx_pos : ∀ v : V, 0 < x v)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (hu : ∀ v : V, x v ≤ x uStar)
    (hbound : (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 ≤ G.adjSpectralRadius) :
    ∑ H ∈ nontrivialComps G uStar, eta G uStar x H = (((induceU G uStar).edgeFinset.card : ℝ) +
        ((G.induce (extVerts G uStar : Set V)).edgeFinset.card : ℝ) - 1) * x uStar +
        ∑ u ∈ isolatedNbrs G uStar, x u ↔
      G.adjSpectralRadius ^ 2 - G.adjSpectralRadius = (m : ℝ) - 1 ∧ ∀ w ∈ extVerts G uStar,
        1 ≤ ((G.neighborFinset uStar).filter fun u ↦ G.Adj u w).card → x w = x uStar := by
  let d (w : V) : ℝ := ((G.neighborFinset uStar).filter fun u ↦ G.Adj u w).card
  let E : ℝ := (G.interedges (G.neighborFinset uStar) (extVerts G uStar)).card
  have hE : ∑ w ∈ extVerts G uStar, d w = E := by simp [d, E, interedges_card_eq_right]
  have h1 := mul_le_mul_of_nonneg_right (sub_one_le_sq_sub_of_extremal_bound_le hm hbound)
    (hx_pos uStar).le
  have hid := sq_sub_mul_uStar_eq uStar hx_eig; have hmm := m_sub_one_mul_eq uStar hG_card x
  have hle := sum_ext_mul_le G uStar hu
  refine ⟨fun heq ↦ ⟨mul_right_cancel₀ (hx_pos uStar).ne' (by linarith), fun w hw hd ↦ ?_⟩,
    fun ⟨hlam, hxw⟩ ↦ ?_⟩
  · have heq2 : ∑ w ∈ extVerts G uStar, d w * x w = E * x uStar := by
      dsimp [d, E] at *; linarith
    rw [← hE, Finset.sum_mul, Finset.sum_eq_sum_iff_of_le fun w _ ↦
      mul_le_mul_of_nonneg_left (hu w) (Nat.cast_nonneg _)] at heq2
    exact mul_left_cancel₀ (by exact_mod_cast hd : (0 : ℝ) < _).ne' (heq2 w hw)
  · rw [hlam] at hid; suffices heq2 : ∑ w ∈ extVerts G uStar, d w * x w = E * x uStar by
      dsimp [d, E] at heq2; linarith
    rw [← hE, Finset.sum_mul]; exact Finset.sum_congr rfl fun w hw ↦
      if h0 : ((G.neighborFinset uStar).filter fun u ↦ G.Adj u w).card = 0 then by simp [d, h0]
      else by simp [d, hxw w hw (Nat.pos_of_ne_zero h0)]
end InequalityOne
/-! ### 4. Classification of Nontrivial Components of $G[U]$ -/
section ComponentClassification
section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (uStar : V)
/-- Finset of nontrivial tree components of `G[U]`. -/
noncomputable def nontrivialTreeComps : Finset (induceU G uStar).ConnectedComponent :=
  by classical exact (nontrivialComps G uStar).filter fun H ↦ (compInduce G uStar H).IsTree
theorem nontrivialTreeComps_def [DecidablePred fun H ↦ (compInduce G uStar H).IsTree] :
    nontrivialTreeComps G uStar = (nontrivialComps G uStar).filter fun H ↦
      (compInduce G uStar H).IsTree := by
  classical ext H; simp only [nontrivialTreeComps, Finset.mem_filter]
@[simp] theorem mem_nontrivialTreeComps_iff (H : (induceU G uStar).ConnectedComponent) :
    H ∈ nontrivialTreeComps G uStar ↔ IsNontrivialComp G uStar H ∧
      (compInduce G uStar H).IsTree := by
  classical simp only [nontrivialTreeComps, Finset.mem_filter, mem_nontrivialComps_iff]
end
/-- Any component `H` of `G[U]` containing a `4`-cycle has order `4`. -/
theorem card_supp_eq_four_of_hasCycleFour {V : Type*} {G : SimpleGraph V}
    (hfree : theta133.Free G) {uStar : V} {H : (induceU G uStar).ConnectedComponent}
    [Fintype H.supp] (hC4 : HasCycleFour (compInduce G uStar H)) : Fintype.card H.supp = 4 := by
  classical
  obtain ⟨a, b, c, d, hnd, hab, hbc, hcd, hda⟩ := hC4
  have ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := nodup4_elim hnd
  rw [← Finset.card_univ, show (Finset.univ : Finset H.supp) = {a, b, c, d} from by
    ext u; simpa using mem_cycle_four_of_hasCycleFour hfree hnd hab hbc hcd hda u]
  simp [Finset.card_insert_of_notMem, Finset.card_pair h34, h12, h13, h14, h23, h24]
/-- Any component `H` containing `C₄` has `4 ≤ e(H) ≤ 6` and vertex degrees in `{2, 3}`. -/
theorem card_edgeFinset_and_degree_bounds_of_hasCycleFour {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hfree : theta133.Free G) {uStar : V}
    {H : (induceU G uStar).ConnectedComponent} [Fintype H.supp]
    (hC4 : HasCycleFour (compInduce G uStar H)) :
    4 ≤ (compInduce G uStar H).edgeFinset.card ∧ (compInduce G uStar H).edgeFinset.card ≤ 6 ∧
      ∀ u : H.supp, 2 ≤ (compInduce G uStar H).degree u ∧
        (compInduce G uStar H).degree u ≤ 3 := by
  classical
  let K := compInduce G uStar H; have hcard4 := card_supp_eq_four_of_hasCycleFour hfree hC4
  obtain ⟨a, b, c, d, hnd, hab, hbc, hcd, hda⟩ := hC4
  have ⟨⟨_, h13, _⟩, ⟨_, h24⟩, _⟩ := nodup4_elim hnd
  have two {p x y : H.supp} (hxy : x ≠ y) (hx : K.Adj p x) (hy : K.Adj p y) :
      2 ≤ K.degree p := K.card_neighborFinset_eq_degree p ▸ Finset.one_lt_card.mpr
    ⟨_, (mem_neighborFinset _ _ _).mpr hx, _, (mem_neighborFinset _ _ _).mpr hy, hxy⟩
  have hdeg (u : H.supp) : 2 ≤ K.degree u ∧ K.degree u ≤ 3 :=
    ⟨by rcases mem_cycle_four_of_hasCycleFour hfree hnd hab hbc hcd hda u with rfl | rfl | rfl |
        rfl <;> [exact two h24 hab hda.symm; exact two h13 hab.symm hbc;
        exact two h24 hbc.symm hcd; exact two h13.symm hcd.symm hda],
      by have := K.degree_lt_card_verts u; omega⟩
  have hhs : ∑ u : H.supp, K.degree u = 2 * (compInduce G uStar H).edgeFinset.card := by
    convert K.sum_degrees_eq_twice_card_edges
  have ⟨hlo, hhi⟩ : 8 ≤ ∑ u : H.supp, K.degree u ∧ ∑ u : H.supp, K.degree u ≤ 12 := ⟨by
    simpa [hcard4] using Finset.sum_le_sum (s := Finset.univ) fun u _ ↦ (hdeg u).1, by
    simpa [hcard4] using Finset.sum_le_sum (s := Finset.univ) fun u _ ↦ (hdeg u).2⟩
  exact ⟨by omega, by omega, hdeg⟩
private lemma nodup3_perm {α : Type*} {a b c : α} (h : [a, b, c].Nodup) :
    [b, c, a].Nodup ∧ [b, a, c].Nodup := by simp at h ⊢; tauto
private lemma nodup5_of_tri {α : Type*} {p q r a b : α} (h : [p, q, r].Nodup)
    (ha : a ∉ ({p, q, r} : Set α)) (hb : b ∉ ({p, q, r} : Set α)) (hab : a ≠ b) :
    [a, b, p, q, r].Nodup ∧ [a, p, q, r, b].Nodup := by simp at h ha hb ⊢; tauto
private lemma unicyclic_of_tri_nbrs {α : Type*} [Fintype α] (K : SimpleGraph α)
    [DecidableRel K.Adj] (hconn : K.Connected) {u₁ u₂ u₃ : α} (hu123 : [u₁, u₂, u₃].Nodup)
    (h12 : K.Adj u₁ u₂) (h23 : K.Adj u₂ u₃) (h31 : K.Adj u₃ u₁) (hnbr : ∀ v : α,
      v ∉ ({u₁, u₂, u₃} : Set α) → K.neighborFinset v = {u₃}) : K.IsUnicyclic ∧ 3 ≤ Fintype.card α
    ∧ ∃ p₁ p₂ p₃ : α, [p₁, p₂, p₃].Nodup ∧ K.Adj p₁ p₂ ∧ K.Adj p₂ p₃ ∧ K.Adj p₃ p₁ ∧
      K.degree p₁ = 2 ∧ K.degree p₂ = 2 ∧ K.degree p₃ = Fintype.card α - 1 ∧
      ∀ v : α, v ∉ ({p₁, p₂, p₃} : Set α) → K.neighborFinset v = {p₃} := by
  classical
  have ⟨h12n, h13n, h23n⟩ : u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by simp at hu123; tauto
  have hdl {x y : α} (hxu : x ≠ u₃) (hyu : y ≠ u₃) (hA : K.Adj x y) (hB : K.Adj x u₃)
      (hs : ({x, y, u₃} : Set α) = {u₁, u₂, u₃}) : K.degree x = 2 := by
    rw [← card_neighborFinset_eq_degree, show K.neighborFinset x = {y, u₃} from by
      ext v; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hv ↦ by_contra fun h ↦ hxu (Finset.mem_singleton.mp (hnbr v (hs ▸ by
        simp [hv.ne.symm, h]) ▸ (mem_neighborFinset K v x).mpr hv.symm)),
        by rintro (rfl | rfl) <;> [exact hA; exact hB]⟩, Finset.card_pair hyu]
  have hd1 : K.degree u₁ = 2 := hdl h13n h23n h12 h31.symm rfl
  have hd2 : K.degree u₂ = 2 := hdl h23n h13n h12.symm h23 (Set.insert_comm u₂ u₁ {u₃})
  have hd3 : K.degree u₃ = Fintype.card α - 1 := by
    rw [← card_neighborFinset_eq_degree, show K.neighborFinset u₃ = Finset.univ.erase u₃ from by
      ext v; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
      exact ⟨fun hv ↦ hv.ne.symm, fun hne ↦ if hvs : v ∈ ({u₁, u₂, u₃} : Set α) then
        by rcases hvs with rfl | rfl | rfl <;> [exact h31; exact h23.symm; exact absurd rfl hne]
        else ((mem_neighborFinset K v u₃).mp (hnbr v hvs ▸ Finset.mem_singleton_self _)).symm⟩,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  let T : Finset α := {u₁, u₂, u₃}; have hTc : T.card = 3 := by simp [T, h12n, h13n, h23n]
  refine ⟨isUnicyclic_iff.mpr ⟨hconn, ?_⟩, hTc ▸ Finset.card_le_univ T, u₁, u₂, u₃, hu123,
    h12, h23, h31, hd1, hd2, hd3, hnbr⟩
  have hT : ∑ v ∈ T, K.degree v = 2 + 2 + (Fintype.card α - 1) := by
    simp [T, h12n, h13n, h23n, hd1, hd2, hd3]; omega
  have hC : ∑ v ∈ Tᶜ, K.degree v = Fintype.card α - 3 := by
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [← card_neighborFinset_eq_degree,
      hnbr v (by simpa [T] using hv), Finset.card_singleton]]; simp [Finset.card_compl, hTc]
  have hS : ∑ v ∈ T, K.degree v + ∑ v ∈ Tᶜ, K.degree v = 2 * K.edgeFinset.card := by
    rw [Finset.sum_add_sum_compl]; convert K.sum_degrees_eq_twice_card_edges
  rw [hT, hC] at hS; have := hTc ▸ Finset.card_le_univ T; omega
/-- Any `C₄`-free non-tree component of `G[U]` is unicyclic of the exact form `K_{1, r} + e`
with `r = |H| - 1 ≥ 2`. -/
theorem unicyclic_star_plus_edge_of_not_isTree {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hfree : theta133.Free G) {uStar : V}
    {H : (induceU G uStar).ConnectedComponent} [Fintype H.supp]
    (hnoC4 : ¬ HasCycleFour (compInduce G uStar H))
    (hnotTree : ¬ (compInduce G uStar H).IsTree) :
    (compInduce G uStar H).IsUnicyclic ∧ 3 ≤ Fintype.card H.supp ∧
      ∃ u₁ u₂ u₃ : H.supp, [u₁, u₂, u₃].Nodup ∧
        (compInduce G uStar H).Adj u₁ u₂ ∧ (compInduce G uStar H).Adj u₂ u₃ ∧
        (compInduce G uStar H).Adj u₃ u₁ ∧
        (compInduce G uStar H).degree u₁ = 2 ∧ (compInduce G uStar H).degree u₂ = 2 ∧
        (compInduce G uStar H).degree u₃ = Fintype.card H.supp - 1 ∧
        ∀ v : H.supp, v ∉ ({u₁, u₂, u₃} : Set H.supp) →
          (compInduce G uStar H).neighborFinset v = {u₃} := by classical
  let K := compInduce G uStar H; have hconn := compInduce_connected G uStar H
  obtain ⟨v₀, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp fun h ↦ hnotTree ⟨hconn, h⟩
  have hlen3 : c.length = 3 :=
    (cycle_length_eq_three_or_four_of_compInduce hfree hc).resolve_right
      (fun h4 ↦ hnoC4 ((hasCycleFour_iff_exists_isCycle K).mpr ⟨v₀, c, hc, h4⟩))
  let a := c.getVert 0; let b := c.getVert 1; let d := c.getVert 2
  let T : Set H.supp := {a, b, d}; have hnd : [a, b, d].Nodup := nodup_range_map (c.getVert ·)
    3 fun _ _ _ _ hij ↦ isCycle_getVert_inj hc hlen3 (by omega) (by omega) hij
  have hab : K.Adj a b := c.adj_getVert_succ (by omega)
  have hbd : K.Adj b d := c.adj_getVert_succ (by omega)
  have hda : K.Adj d a := (by rw [← hlen3, c.getVert_length]; exact c.getVert_zero.symm :
    c.getVert 3 = a) ▸ c.adj_getVert_succ (by omega)
  have rot (u : H.supp) (hu : u ∈ T) : ∃ p q r : H.supp, [p, q, r].Nodup ∧ K.Adj p q ∧
      K.Adj q r ∧ K.Adj r p ∧ ({p, q, r} : Set H.supp) = T ∧ r = u := by
    rcases hu with rfl | rfl | rfl <;> [exact ⟨b, d, a, (nodup3_perm hnd).1, hbd, hda, hab,
      by ext z; simp [T]; tauto, rfl⟩; exact ⟨d, a, b, (nodup3_perm (nodup3_perm hnd).1).1,
      hda, hab, hbd, by ext z; simp [T]; tauto, rfl⟩;
      exact ⟨a, b, d, hnd, hab, hbd, hda, rfl, rfl⟩]
  have no_ext {c' x y : H.supp} (hc' : c' ∈ T) (hx : x ∉ T) (hy : y ∉ T)
      (hcx : K.Adj c' x) (hxy : K.Adj x y) : False :=
    let ⟨p, q, r, hpqr, hpq, _, hrp, hs, hrc⟩ := rot c' hc'
    have hm {z} (hz : z ∉ T) : z ∉ ({r, p, q} : Set H.supp) := fun h ↦ hz <| hs ▸ by
      simp at h ⊢; tauto
    no_path_five_in_compInduce hfree (nodup5_of_tri (nodup3_perm (nodup3_perm hpqr).1).1
      (hm hy) (hm hx) (K.ne_of_adj hxy).symm).1 hxy.symm (hrc ▸ hcx).symm hrp hpq
  have adj_tri {v : H.supp} (hv : v ∉ T) : ∃ c ∈ T, K.Adj c v :=
    (IsCompClosed.reachable_mem (S := T ∪ {x | ∃ c ∈ T, K.Adj c x}) (by
      rintro x y (hx0 | ⟨c', hc', hcx⟩) hxy <;> by_contra hy
      · exact hy (Or.inr ⟨x, hx0, hxy⟩)
      · exact no_ext hc' (fun h ↦ hy <| Or.inr ⟨x, h, hxy⟩) (fun h ↦ hy <| .inl h) hcx hxy)
      (Or.inl (by simp [T])) (hconn a v)).resolve_left hv
  by_cases hex : ∃ v₀ : H.supp, v₀ ∉ T
  · obtain ⟨v₀, hv₀⟩ := hex; obtain ⟨p₀, hp₀, hp₀v⟩ := adj_tri hv₀
    obtain ⟨p, q, r, hpqr, hpq, hqr, hrp, hs, rfl⟩ := rot p₀ hp₀
    have hrv : K.Adj r v₀ := hp₀v
    refine unicyclic_of_tri_nbrs K hconn hpqr hpq hqr hrp fun v hv ↦ ?_
    have hvT : v ∉ T := hs ▸ hv
    have hnl {x y : H.supp} (hxyr : [x, y, r].Nodup) (hxy : K.Adj x y) (hyr : K.Adj y r)
        (hs' : ({x, y, r} : Set H.supp) = T) (hxv : K.Adj x v) : False := if hvv0 : v = v₀
      then hnoC4 ⟨v, x, y, r, List.nodup_cons.mpr ⟨by simpa [← hs'] using hvT, hxyr⟩, hxv.symm,
        hxy, hyr, hvv0 ▸ hrv⟩ else no_path_five_in_compInduce hfree (nodup5_of_tri hxyr
        (hs' ▸ hvT) (hs' ▸ hv₀) hvv0).2 hxv.symm hxy hyr hrv
    have hvpq : ¬ K.Adj p v ∧ ¬ K.Adj q v := ⟨hnl hpqr hpq hqr hs,
      hnl (nodup3_perm hpqr).2 hpq.symm hrp.symm (Set.insert_comm q p {r} ▸ hs)⟩
    have hrv' : K.Adj r v := let ⟨c', hc', hcv⟩ := adj_tri hvT; (hs ▸ hc').elim
      (fun h ↦ absurd (h ▸ hcv) hvpq.1) (·.elim (fun h ↦ absurd (h ▸ hcv) hvpq.2) (· ▸ hcv))
    ext w; simp only [mem_neighborFinset, Finset.mem_singleton]
    refine ⟨fun hvw ↦ by_contra fun hwr ↦ if hw : w ∈ ({p, q, r} : Set H.supp) then by rcases
      hw with rfl | rfl | rfl <;> first | exact hvpq.1 hvw.symm | exact hvpq.2 hvw.symm |
      exact hwr rfl else no_ext (by simp [← hs]) hvT (hs ▸ hw) hrv' hvw,
      fun h ↦ h.symm ▸ hrv'.symm⟩
  · exact unicyclic_of_tri_nbrs K hconn hnd hab hbd hda fun v hv ↦
      absurd (not_not.mp fun h ↦ hex ⟨v, h⟩) hv
/-- Every `C₄`-free component of `G[U]` is either a tree or a unicyclic graph. -/
theorem isTree_or_isUnicyclic_of_not_hasCycleFour {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hfree : theta133.Free G) {uStar : V}
    (H : (induceU G uStar).ConnectedComponent) [Fintype H.supp]
    (hnoC4 : ¬ HasCycleFour (compInduce G uStar H)) :
    (compInduce G uStar H).IsTree ∨ (compInduce G uStar H).IsUnicyclic :=
  by_cases (fun h : (compInduce G uStar H).IsTree ↦ Or.inl h)
    fun h ↦ Or.inr (unicyclic_star_plus_edge_of_not_isTree hfree hnoC4 h).1
/-- For any nontrivial component `H`, `η(H) ≤ (2e(H) - |H|) x_{u^\ast}`. -/
theorem eta_le_two_mul_edges_sub_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {uStar : V} {x : V → ℝ} (hu : ∀ v : V, x v ≤ x uStar)
    (H : (induceU G uStar).ConnectedComponent) [Fintype H.supp]
    (hnt : IsNontrivialComp G uStar H) :
    eta G uStar x H ≤ (2 * ((compInduce G uStar H).edgeFinset.card : ℝ) -
      (Fintype.card H.supp : ℝ)) * x uStar := by classical
  let K := compInduce G uStar H; rw [eta_eq_sum_compInduce]
  refine le_trans (Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hu u.1.1)
    (sub_nonneg.mpr (by exact_mod_cast (compInduce_degree_eq G uStar H u).symm ▸
      (isNontrivialComp_iff_forall_degree_pos G uStar H).mp hnt u.1 u.2))) ?_
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, show ∑ u : H.supp, (K.degree u : ℝ) = 2 * (compInduce G uStar H).edgeFinset.card
      from by exact_mod_cast (by convert K.sum_degrees_eq_twice_card_edges)]
/-- For a nontrivial tree component `H`, `η(H) ≤ (e(H) - 1) x_{u^\ast}`. -/
theorem eta_le_sub_one_of_isTree {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {uStar : V} {x : V → ℝ} (hu : ∀ v : V, x v ≤ x uStar)
    (H : (induceU G uStar).ConnectedComponent) [Fintype H.supp]
    (hnt : IsNontrivialComp G uStar H) (htree : (compInduce G uStar H).IsTree) :
    eta G uStar x H ≤ (((compInduce G uStar H).edgeFinset.card : ℝ) - 1) * x uStar := by
  convert eta_le_two_mul_edges_sub_card hu H hnt using 2
  rw [← htree.card_edgeFinset]; push_cast; ring
/-- For a unicyclic component `H`, `η(H) ≤ e(H) x_{u^\ast}`. -/
theorem eta_le_of_isUnicyclic {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {uStar : V} {x : V → ℝ} (hu : ∀ v : V, x v ≤ x uStar)
    (H : (induceU G uStar).ConnectedComponent) [Fintype H.supp]
    (hnt : IsNontrivialComp G uStar H) (huni : (compInduce G uStar H).IsUnicyclic) :
    eta G uStar x H ≤ ((compInduce G uStar H).edgeFinset.card : ℝ) * x uStar := by
  convert eta_le_two_mul_edges_sub_card hu H hnt using 2
  rw [← (isUnicyclic_iff.mp huni).2]; ring
/-- For a `C₄`-free nontrivial component `H`, `η(H) ≤ e(H) x_{u^\ast}`. -/
theorem eta_le_of_not_hasC4 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : theta133.Free G) {uStar : V} {x : V → ℝ} (hx_nonneg : ∀ v : V, 0 ≤ x v)
    (hu : ∀ v : V, x v ≤ x uStar) (H : (induceU G uStar).ConnectedComponent) [Fintype H.supp]
    (hnt : IsNontrivialComp G uStar H) (hnoC4 : ¬ HasCycleFour (compInduce G uStar H)) :
    eta G uStar x H ≤ ((compInduce G uStar H).edgeFinset.card : ℝ) * x uStar := by
  rcases isTree_or_isUnicyclic_of_not_hasCycleFour hfree H hnoC4 with htree | huni
  · nlinarith [hx_nonneg uStar, eta_le_sub_one_of_isTree hu H hnt htree]
  · exact eta_le_of_isUnicyclic hu H hnt huni
/-- Total bound when every component of `G[U]` is `C₄`-free:
`∑ H ∈ ℋ, η(H) ≤ (e(U₊) - c) x_{u^\ast}`, where `c` is the number of nontrivial trees. -/
theorem sum_eta_le_of_forall_not_hasCycleFour {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hfree : theta133.Free G) {uStar : V} {x : V → ℝ}
    (hu : ∀ v : V, x v ≤ x uStar)
    (hnoC4 : ∀ H ∈ nontrivialComps G uStar, ¬ HasCycleFour (compInduce G uStar H)) :
    ∑ H ∈ nontrivialComps G uStar, eta G uStar x H ≤
      (((induceU G uStar).edgeFinset.card : ℝ) -
        ((nontrivialTreeComps G uStar).card : ℝ)) * x uStar := by classical
  refine le_trans (Finset.sum_le_sum fun H hH ↦ show eta G uStar x H ≤ (((compInduce G uStar
      H).edgeSet.ncard : ℝ) - if H ∈ nontrivialTreeComps G uStar then 1 else 0) * x uStar from by
    have hnt := (mem_nontrivialComps_iff G uStar H).mp hH; rw [compInduce_edgeSet_ncard]
    by_cases ht : H ∈ nontrivialTreeComps G uStar
    · simpa [ht] using eta_le_sub_one_of_isTree hu H hnt
        ((mem_nontrivialTreeComps_iff G uStar H).mp ht).2
    · simpa [ht] using eta_le_of_isUnicyclic hu H hnt
        (unicyclic_star_plus_edge_of_not_isTree hfree (hnoC4 H hH) fun h ↦
          ht ((mem_nontrivialTreeComps_iff G uStar H).mpr ⟨hnt, h⟩)).1) ?_
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Nat.cast_sum,
    ← card_edgeFinset_induceU_eq_sum_nontrivialComps, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr fun H hH ↦ (mem_nontrivialComps_iff G uStar H).mpr
      ((mem_nontrivialTreeComps_iff G uStar H).mp hH).1,
    Finset.sum_const, nsmul_eq_mul, mul_one]
end ComponentClassification
end
end Papers.arxiv_2410_07721
