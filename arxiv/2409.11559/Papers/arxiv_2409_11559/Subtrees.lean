module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierrette Cassou-Noguès, Daniel Daigle,
   "Decorated trees", arXiv:2409.11559v1, https://arxiv.org/abs/2409.11559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11559.Basic
public import Papers.arxiv_2409_11559.Defs
public import Papers.arxiv_2409_11559.Isos
public import Papers.arxiv_2409_11559.RootedTrees
public import Papers.arxiv_2409_11559.Simplifications

import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
# Decorated Trees: Pseudo-Rooted Subtrees $\mathcal{T}_X'$ and $\mathcal{T}_X$

This module formalizes the subtree constructions $\mathcal{T}_X'$ and $\mathcal{T}_X$ associated to
a decorated pseudo-rooted tree $\mathcal{T} \in \mathbf{DT}_{\mathrm{pr}}$ and a nonempty subset
$X \subseteq \mathcal{A} \setminus \mathcal{A}_0$, together with preservation of complementary path
decorations $Q(\gamma, u)$, $Q^*(\gamma)$, path weights $x_{u, \alpha}$, and cell multiplicities
$N_v$ under standard Lean axioms, following Cassou-Noguès and Daigle (`arXiv:2409.11559v3`).

## Main declarations

* `Papers.arxiv_2409_11559.PseudoRootedTree.SubTreeVert`, `subTreePrime`, `subTreeCoeff`,
  `subTree`, `arrowSubTree`: vertex subtype $\mathcal{V}(\mathcal{T}_X')$, subtree
  $\mathcal{T}_X' \in \mathbf{DT}$, off-subtree decoration product $b_v$, and pseudo-rooted
  subtree $\mathcal{T}_X \in \mathbf{DT}_{\mathrm{pr}}$ (with specialization $\mathcal{T}_\alpha$).
* `Papers.arxiv_2409_11559.PseudoRootedTree.pathBigQ_subTree`,
  `Papers.arxiv_2409_11559.PseudoRootedTree.pathQStar_subTree`,
  `Papers.arxiv_2409_11559.PseudoRootedTree.xVal_subTree`,
  `Papers.arxiv_2409_11559.PseudoRootedTree.mult_subTree_nonZeroArrows_inl`: preservation of
  $Q(\gamma, u)$, $Q^*(\gamma)$, $x_{u, \alpha}$, and $N_v$ in $\mathcal{T}_X$.

## Source correspondence

* Subtrees $\mathcal{T}_X'$ and $\mathcal{T}_X$ (`092198c45w6evXgb4r8rhfShbg48`) —
  `PseudoRootedTree.SubTreeVert`, `subTreePrime`, `subTreeCoeff`, `subTree`, `arrowSubTree`,
  `pathBigQ_subTree`, `pathQStar_subTree`, `xVal_subTree`, `mult_subTree_nonZeroArrows_inl`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11559

universe u

/-! ### General walk and leaf helpers -/

section Helpers

private theorem sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro a b h
  induction a with | h a₁ a₂ =>
  induction b with | h b₁ b₂ =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [hf h1, hf h2]; rw [hf h1, hf h2, Sym2.eq_swap]]

private theorem walk_map_injective {X Y : Type*} {G : SimpleGraph X} {H : SimpleGraph Y}
    (φ : G →g H) (hφ : Function.Injective φ) {x y : X} :
    Function.Injective (SimpleGraph.Walk.map φ : G.Walk x y → H.Walk (φ x) (φ y)) := by
  intro p q hpq; induction p with
  | nil => cases q <;> [rfl; simp at hpq]
  | @cons a b c hp p' ih =>
    cases q with
    | nil => simp at hpq
    | @cons _ b' _ hq q' =>
      obtain ⟨hb, hpq'⟩ := SimpleGraph.Walk.cons.inj hpq; cases hφ hb
      exact congrArg (SimpleGraph.Walk.cons hp) (ih (eq_of_heq hpq'))

variable {V A : Type u} [Fintype V] [Fintype A]

private theorem valency_eq_one_iff_existsUnique_adj (T : DecoratedTree V A) {x : V ⊕ A} :
    T.valency x = 1 ↔ ∃! y : V ⊕ A, T.graph.Adj x y := by
  rw [T.valency_eq_ncard_neighborSet, Set.ncard_eq_one]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, ?_, fun z hz ↦ ?_⟩,
    fun ⟨y, hy, huniq⟩ ↦ ⟨y, Set.ext fun z ↦ by
      simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
      exact ⟨huniq z, fun h ↦ h ▸ hy⟩⟩⟩
  · have hmem : y ∈ ({y} : Set (V ⊕ A)) := Set.mem_singleton y
    rwa [← hy, SimpleGraph.mem_neighborSet] at hmem
  · have hmem : z ∈ T.graph.neighborSet x := hz
    rwa [hy, Set.mem_singleton_iff] at hmem

private theorem unique_neighbor_of_valency_one (T : DecoratedTree V A) {x y z : V ⊕ A}
    (hx : T.valency x = 1) (hy : T.graph.Adj x y) (hz : T.graph.Adj x z) : y = z := by
  obtain ⟨w, _, huniq⟩ := (valency_eq_one_iff_existsUnique_adj T).mp hx
  exact (huniq y hy).trans (huniq z hz).symm

/-- In any decorated tree possessing a vertex `v₀` distinct from a leaf `w`, the unique neighbor of
`w` is necessarily a vertex in `V`. -/
theorem DecoratedTree.exists_inl_adj_of_valency_eq_one_of_ne_inl (T : DecoratedTree V A)
    {w : V ⊕ A} (hw : T.valency w = 1) {v₀ : V} (hne : w ≠ .inl v₀) :
    ∃ v : V, T.graph.Adj (.inl v) w := by
  obtain ⟨z, hadj, _⟩ := (valency_eq_one_iff_existsUnique_adj T).mp hw
  rcases z with v | γ
  · exact ⟨v, hadj.symm⟩
  · exfalso
    have hp : (T.uniquePath w (.inl v₀)).IsPath := T.uniquePath_isPath w (.inl v₀)
    have hnil : ¬(T.uniquePath w (.inl v₀)).Nil := SimpleGraph.Walk.not_nil_of_ne hne
    rcases hwalk : T.uniquePath w (.inl v₀) with _ | ⟨h₁, q⟩
    · exact hnil (hwalk ▸ .nil)
    · rename_i u; rw [hwalk] at hp
      cases unique_neighbor_of_valency_one T hw h₁ hadj
      obtain ⟨_, hw_not⟩ := (SimpleGraph.Walk.cons_isPath_iff h₁ q).mp hp
      cases q with | @cons _ u₂ _ h₂ r =>
      have hu₂ : u₂ = w := (T.adj_inr_iff.mp h₂).trans (T.adj_inr_iff.mp h₁.symm).symm
      rw [SimpleGraph.Walk.support_cons] at hw_not
      exact hw_not (hu₂ ▸ List.mem_cons_of_mem _ r.start_mem_support)

end Helpers

/-! ### Subtrees $\mathcal{T}_X'$ and $\mathcal{T}_X$ of a pseudo-rooted tree -/

namespace PseudoRootedTree

section SubTreePrime

variable {V A : Type u} [Fintype V] [Fintype A]

/-- The vertex type $\mathcal{V}(\mathcal{T}_X')$ of vertices of `T` lying on $\gamma_{v_0, \alpha}$
for at least one arrow $\alpha \in X$. -/
@[expose] def SubTreeVert (T : PseudoRootedTree V A) (X : Finset A) : Type u :=
  { v : V // ∃ α ∈ X, Sum.inl v ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).support }

/-- Finite type instance on `T.SubTreeVert X`. -/
noncomputable instance instFintypeSubTreeVert (T : PseudoRootedTree V A) (X : Finset A) :
    Fintype (T.SubTreeVert X) := by classical exact Subtype.fintype _

/-- The designated pseudo-root $v_0$ viewed as a vertex in `T.SubTreeVert X` when $X \neq
\varnothing$. -/
def subTreeRoot (T : PseudoRootedTree V A) {X : Finset A} (hX_ne : X.Nonempty) :
    T.SubTreeVert X :=
  ⟨T.root, let ⟨α, hα⟩ := hX_ne
    ⟨α, hα, (T.tree.uniquePath (.inl T.root) (.inr α)).start_mem_support⟩⟩

@[simp] theorem coe_subTreeRoot (T : PseudoRootedTree V A) {X : Finset A} (hX_ne : X.Nonempty) :
    (T.subTreeRoot hX_ne).1 = T.root := by rfl

/-- Inclusion of `0`-cells of $\mathcal{T}_X'$ into `V ⊕ A`. -/
def subTreePrimeIncl (T : PseudoRootedTree V A) (X : Finset A) :
    T.SubTreeVert X ⊕ { α : A // α ∈ X } → V ⊕ A :=
  Sum.map Subtype.val Subtype.val

@[simp] theorem subTreePrimeIncl_inl (T : PseudoRootedTree V A) (X : Finset A)
    (v : T.SubTreeVert X) : T.subTreePrimeIncl X (.inl v) = .inl v.1 := by rfl

@[simp] theorem subTreePrimeIncl_inr (T : PseudoRootedTree V A) (X : Finset A)
    (α : { α : A // α ∈ X }) : T.subTreePrimeIncl X (.inr α) = .inr α.1 := by rfl

theorem subTreePrimeIncl_injective (T : PseudoRootedTree V A) (X : Finset A) :
    Function.Injective (T.subTreePrimeIncl X) :=
  Subtype.val_injective.sumMap Subtype.val_injective

/-- Every `0`-cell in the image of `subTreePrimeIncl` lies on $\gamma_{v_0, \alpha}$ for some
$\alpha \in X$. -/
theorem exists_mem_uniquePath_of_subTreePrimeIncl (T : PseudoRootedTree V A) (X : Finset A)
    (x : T.SubTreeVert X ⊕ { α : A // α ∈ X }) :
    ∃ α ∈ X, T.subTreePrimeIncl X x ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).support := by
  rcases x with v | α
  · exact v.2
  · exact ⟨α.1, α.2, (T.tree.uniquePath (.inl T.root) (.inr α.1)).end_mem_support⟩

/-- A `0`-cell $z \in \mathcal{V} \cup \mathcal{A}$ lies on $\gamma_{v_0, \alpha}$ for some
$\alpha \in X$ if and only if $z$ belongs to the range of `T.subTreePrimeIncl X`. -/
theorem mem_range_subTreePrimeIncl_iff (T : PseudoRootedTree V A) (X : Finset A) (z : V ⊕ A) :
    z ∈ Set.range (T.subTreePrimeIncl X) ↔
      ∃ α ∈ X, z ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).support := by
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ T.exists_mem_uniquePath_of_subTreePrimeIncl X x, ?_⟩
  rintro ⟨α, hα, hz⟩
  rcases z with v | β
  · exact ⟨.inl ⟨v, α, hα, hz⟩, rfl⟩
  · rcases T.tree.eq_endpoints_of_inr_mem_support
      (T.tree.uniquePath_isPath (.inl T.root) (.inr α)) hz with h1 | h2
    · exact (Sum.inl_ne_inr h1.symm).elim
    · exact ⟨.inr ⟨β, (Sum.inr.inj h2) ▸ hα⟩, rfl⟩

private theorem mem_subTreeSupport_of_prefix (T : PseudoRootedTree V A) (X : Finset A)
    {z w : V ⊕ A} (hz : ∃ α ∈ X, z ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).support)
    (hw : w ∈ (T.tree.uniquePath (.inl T.root) z).support) :
    ∃ α ∈ X, w ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).support := by
  obtain ⟨α, hα, hzα⟩ := hz
  refine ⟨α, hα, ?_⟩
  rw [← T.tree.uniquePath_append_of_mem_support hzα, SimpleGraph.Walk.mem_support_append_iff]
  exact Or.inl hw

private theorem mem_subTreeEdges_of_prefix (T : PseudoRootedTree V A) (X : Finset A)
    {z : V ⊕ A} {e : Sym2 (V ⊕ A)}
    (hz : ∃ α ∈ X, z ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).support)
    (he : e ∈ (T.tree.uniquePath (.inl T.root) z).edges) :
    ∃ α ∈ X, e ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).edges := by
  obtain ⟨α, hα, hzα⟩ := hz
  refine ⟨α, hα, ?_⟩
  rw [← T.tree.uniquePath_append_of_mem_support hzα, SimpleGraph.Walk.edges_append]
  exact List.mem_append_left _ he

private theorem subTreeSupport_connected (T : PseudoRootedTree V A) (X : Finset A)
    {x y w : V ⊕ A}
    (hx : ∃ α ∈ X, x ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).support)
    (hy : ∃ α ∈ X, y ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).support)
    (hw : w ∈ (T.tree.uniquePath x y).support) :
    ∃ α ∈ X, w ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).support := by
  rcases T.tree.mem_support_uniquePath_left_or_right hw (.inl T.root) with h1 | h2
  · rw [← T.tree.uniquePath_reverse (.inl T.root) x, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at h1
    exact mem_subTreeSupport_of_prefix T X hx h1
  · rw [← T.tree.uniquePath_reverse (.inl T.root) y, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at h2
    exact mem_subTreeSupport_of_prefix T X hy h2

/-- Two `0`-cells of $\mathcal{T}_X'$ are adjacent in `T.tree` if and only if the edge joining them
belongs to $\gamma_{v_0, \alpha}$ for some $\alpha \in X$. -/
theorem adj_subTreePrimeIncl_iff_exists_mem_edges (T : PseudoRootedTree V A) (X : Finset A)
    (x y : T.SubTreeVert X ⊕ { α : A // α ∈ X }) :
    T.tree.graph.Adj (T.subTreePrimeIncl X x) (T.subTreePrimeIncl X y) ↔
      ∃ α ∈ X, s(T.subTreePrimeIncl X x, T.subTreePrimeIncl X y) ∈
        (T.tree.uniquePath (.inl T.root) (.inr α)).edges := by
  refine ⟨fun hadj ↦ ?_, fun ⟨α, _, hm⟩ ↦ T.tree.graph.mem_edgeSet.mp
    ((T.tree.uniquePath (.inl T.root) (.inr α)).edges_subset_edgeSet hm)⟩
  rcases T.tree.adj_uniquePath_dichotomy hadj (.inl T.root) with
    ⟨_, _, hmem, _⟩ | ⟨_, _, _, hmem⟩
  · rw [← T.tree.uniquePath_reverse (.inl T.root) (T.subTreePrimeIncl X x),
      SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hmem
    exact mem_subTreeEdges_of_prefix T X (T.exists_mem_uniquePath_of_subTreePrimeIncl X x) hmem
  · rw [← T.tree.uniquePath_reverse (.inl T.root) (T.subTreePrimeIncl X y),
      SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hmem
    exact mem_subTreeEdges_of_prefix T X (T.exists_mem_uniquePath_of_subTreePrimeIncl X y) hmem

/-- An edge $e$ of `T` belongs to $\gamma_{v_0, \alpha}$ for some $\alpha \in X$ if and only if $e$
is the image under `subTreePrimeIncl` of an edge in `T.tree.graph.comap (T.subTreePrimeIncl X)`. -/
theorem exists_mem_edges_iff_mem_image_comap (T : PseudoRootedTree V A) (X : Finset A)
    (e : Sym2 (V ⊕ A)) :
    (∃ α ∈ X, e ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).edges) ↔
      ∃ e' ∈ (T.tree.graph.comap (T.subTreePrimeIncl X)).edgeSet,
        Sym2.map (T.subTreePrimeIncl X) e' = e := by
  constructor
  · rintro ⟨α, hα, he⟩; induction e with | h a b =>
    obtain ⟨x, rfl⟩ := (T.mem_range_subTreePrimeIncl_iff X a).mpr
      ⟨α, hα, (T.tree.uniquePath (.inl T.root) (.inr α)).fst_mem_support_of_mem_edges he⟩
    obtain ⟨y, rfl⟩ := (T.mem_range_subTreePrimeIncl_iff X b).mpr
      ⟨α, hα, (T.tree.uniquePath (.inl T.root) (.inr α)).snd_mem_support_of_mem_edges he⟩
    exact ⟨s(x, y), (T.tree.graph.comap (T.subTreePrimeIncl X)).mem_edgeSet.mpr
      (T.tree.graph.mem_edgeSet.mp
        ((T.tree.uniquePath (.inl T.root) (.inr α)).edges_subset_edgeSet he)), rfl⟩
  · rintro ⟨e', he', rfl⟩; induction e' with | h x y =>
    exact (T.adj_subTreePrimeIncl_iff_exists_mem_edges X x y).mp
      ((T.tree.graph.comap (T.subTreePrimeIncl X)).mem_edgeSet.mp he')

private theorem subTreePrime_is_tree (T : PseudoRootedTree V A) (X : Finset A) :
    ∀ x y : T.SubTreeVert X ⊕ { α : A // α ∈ X },
      ∃! p : (T.tree.graph.comap (T.subTreePrimeIncl X)).Walk x y, p.IsPath := by
  classical
  let ι := T.subTreePrimeIncl X
  have hι : Function.Injective ι := T.subTreePrimeIncl_injective X
  intro x y
  have hsupp : ∀ w ∈ (T.tree.uniquePath (ι x) (ι y)).support, w ∈ Set.range ι := fun w hw ↦
    (T.mem_range_subTreePrimeIncl_iff X w).mpr (subTreeSupport_connected T X
      (T.exists_mem_uniquePath_of_subTreePrimeIncl X x)
      (T.exists_mem_uniquePath_of_subTreePrimeIncl X y) hw)
  have hlift : ∀ (a b : V ⊕ A) (q : T.tree.graph.Walk a b), (∀ w ∈ q.support, w ∈ Set.range ι) →
      ∀ a' b', ι a' = a → ι b' = b → Nonempty ((T.tree.graph.comap ι).Walk a' b') := by
    intro a b q; induction q with
    | nil => intro _ a' b' ha hb; exact hι (ha.trans hb.symm) ▸ ⟨.nil⟩
    | @cons u w z hadj q ih =>
      intro hq a' b' ha hb; subst ha hb; rw [SimpleGraph.Walk.support_cons] at hq
      obtain ⟨w', hw'⟩ := hq w (List.mem_cons_of_mem _ q.start_mem_support)
      obtain ⟨q'⟩ := ih (fun t ht ↦ hq t (List.mem_cons_of_mem _ ht)) w' b' hw' rfl
      exact ⟨.cons (by change T.tree.graph.Adj (ι a') (ι w'); rwa [hw']) q'⟩
  obtain ⟨w'⟩ := hlift (ι x) (ι y) (T.tree.uniquePath (ι x) (ι y)) hsupp x y rfl rfl
  refine ⟨w'.toPath.1, w'.toPath.2, fun q hq ↦ ?_⟩
  let emb := SimpleGraph.Embedding.comap ⟨ι, hι⟩ T.tree.graph
  exact walk_map_injective emb.toHom hι
    ((T.tree.uniquePath_eq_of_isPath (hq.map (f := emb.toHom) hι)).symm.trans
      (T.tree.uniquePath_eq_of_isPath (w'.toPath.2.map (f := emb.toHom) hι)))

private theorem subTreePrime_arrow_valency_one (T : PseudoRootedTree V A) (X : Finset A)
    (α : { α : A // α ∈ X }) :
    Set.ncard ((T.tree.graph.comap (T.subTreePrimeIncl X)).incidenceSet (.inr α)) = 1 := by
  let ι := T.subTreePrimeIncl X
  have hι : Function.Injective ι := T.subTreePrimeIncl_injective X
  let p := T.tree.uniquePath (.inl T.root) (.inr α.1)
  have hnil : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne Sum.inl_ne_inr
  obtain ⟨y', hy'⟩ := (T.mem_range_subTreePrimeIncl_iff X p.penultimate).mpr
    ⟨α.1, α.2, p.getVert_mem_support (p.length - 1)⟩
  have hadj_pen : T.tree.graph.Adj (.inr α.1) p.penultimate := (p.adj_penultimate hnil).symm
  rw [Set.ncard_eq_one]
  refine ⟨s(.inr α, y'), Set.ext fun e ↦ ?_⟩
  simp only [Set.mem_singleton_iff]
  refine ⟨fun ⟨he, hα⟩ ↦ ?_, fun h ↦ h ▸ ⟨(T.tree.graph.comap ι).mem_edgeSet.mpr
    (show T.tree.graph.Adj (.inr α.1) (T.subTreePrimeIncl X y') by rwa [hy']),
    Sym2.mem_mk_left _ _⟩⟩
  have hadj_comap : (T.tree.graph.comap ι).Adj (.inr α) (Sym2.Mem.other hα) :=
    (T.tree.graph.comap ι).mem_edgeSet.mp ((Sym2.other_spec hα).symm ▸ he)
  have hadjT : T.tree.graph.Adj (.inr α.1) (ι (Sym2.Mem.other hα)) := hadj_comap
  have heq : ι (Sym2.Mem.other hα) = p.penultimate :=
    (T.tree.adj_inr_iff.mp hadjT).trans (T.tree.adj_inr_iff.mp hadj_pen).symm
  rw [← Sym2.other_spec hα, hι (heq.trans hy'.symm)]

/-- The subtree $\mathcal{T}_X' \in \mathbf{DT}$ consisting of the arrows in $X$ and the vertices
and edges of `T` lying on $\gamma_{v_0, \alpha}$ for at least one $\alpha \in X$. -/
noncomputable def subTreePrime (T : PseudoRootedTree V A) (X : Finset A)
    (_hX_sub : X ⊆ T.tree.nonZeroArrows) (_hX_ne : X.Nonempty) :
    DecoratedTree (T.SubTreeVert X) { α : A // α ∈ X } :=
  DecoratedTree.ofAdjDec (T.tree.graph.comap (T.subTreePrimeIncl X))
    (subTreePrime_is_tree T X) (subTreePrime_arrow_valency_one T X)
    (fun α ↦ T.tree.f α.1) (fun _ _ h ↦ T.tree.adjDec h) (fun _ _ h ↦ T.tree.adjDec_inr h)
    (fun _ _ _ hy hz hyz ↦ T.tree.gcd_adjDec_eq_one hy hz
      (fun h ↦ hyz (T.subTreePrimeIncl_injective X h)))

@[simp, grind =] theorem subTreePrime_adj_iff (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    (x y : T.SubTreeVert X ⊕ { α : A // α ∈ X }) :
    (T.subTreePrime X hX_sub hX_ne).graph.Adj x y ↔
      T.tree.graph.Adj (T.subTreePrimeIncl X x) (T.subTreePrimeIncl X y) := by rfl

@[simp, grind =] theorem subTreePrime_f_apply (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty) (α : { α : A // α ∈ X }) :
    (T.subTreePrime X hX_sub hX_ne).f α = T.tree.f α.1 := by rfl

@[simp, grind =] theorem subTreePrime_adjDec (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    {x y : T.SubTreeVert X ⊕ { α : A // α ∈ X }}
    (h : (T.subTreePrime X hX_sub hX_ne).graph.Adj x y) :
    (T.subTreePrime X hX_sub hX_ne).adjDec h =
      T.tree.adjDec ((T.subTreePrime_adj_iff X hX_sub hX_ne x y).mp h) :=
  DecoratedTree.ofAdjDec_adjDec _ _ _ _ _ _ _ h

/-- Off-subtree product $b_v = \prod_{e \in E_v^X} q(e, v)$ at a vertex $v$ of $\mathcal{T}_X'$,
where $E_v^X$ is the set of edges of `T` incident to $v$ that do not belong to $\mathcal{T}_X'$. -/
noncomputable def subTreeCoeff (T : PseudoRootedTree V A) (X : Finset A)
    (v : T.SubTreeVert X) : ℤ :=
  ∏ e ∈ (Set.toFinite { e : { e : Sym2 (V ⊕ A) //
      e ∈ T.tree.graph.edgeSet ∧ Sum.inl v.1 ∈ e } |
      ¬∃ α ∈ X, e.1 ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).edges }).toFinset,
    T.tree.incDec e.2.1 e.2.2

theorem subTreeCoeff_def (T : PseudoRootedTree V A) (X : Finset A) (v : T.SubTreeVert X) :
    T.subTreeCoeff X v =
      ∏ e ∈ (Set.toFinite { e : { e : Sym2 (V ⊕ A) //
          e ∈ T.tree.graph.edgeSet ∧ Sum.inl v.1 ∈ e } |
          ¬∃ α ∈ X, e.1 ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).edges }).toFinset,
        T.tree.incDec e.2.1 e.2.2 := by rfl

/-- Neighbor-indexed expression for $b_v = \prod_{z} q(\{v, z\}, v)$ over neighbors $z$ of $v$ in
`T` that do not belong to $\mathcal{T}_X'$. -/
theorem subTreeCoeff_eq_prod_neighbors (T : PseudoRootedTree V A) (X : Finset A)
    (v : T.SubTreeVert X) :
    T.subTreeCoeff X v =
      ∏ z ∈ (Set.toFinite { z : { z : V ⊕ A // T.tree.graph.Adj (.inl v.1) z } |
          ¬∃ α ∈ X, z.1 ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).support }).toFinset,
        T.tree.adjDec z.2 := by
  rw [T.subTreeCoeff_def]
  have hedge_iff : ∀ {z : V ⊕ A} (hz : T.tree.graph.Adj (.inl v.1) z),
      (∃ α ∈ X, s(Sum.inl v.1, z) ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).edges) ↔
        ∃ α ∈ X, z ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).support := fun {z} hz ↦
    ⟨fun ⟨α, hα, hm⟩ ↦
      ⟨α, hα, (T.tree.uniquePath (.inl T.root) (.inr α)).snd_mem_support_of_mem_edges hm⟩,
    fun hz_mem ↦ by
      obtain ⟨y, rfl⟩ := (T.mem_range_subTreePrimeIncl_iff X z).mpr hz_mem
      exact (T.adj_subTreePrimeIncl_iff_exists_mem_edges X (.inl v) y).mp hz⟩
  refine Finset.prod_bij
    (fun e _ ↦ ⟨Sym2.Mem.other e.2.2,
      T.tree.graph.mem_edgeSet.mp ((Sym2.other_spec e.2.2).symm ▸ e.2.1)⟩)
    (fun e he ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he ⊢
      rw [← hedge_iff (T.tree.graph.mem_edgeSet.mp ((Sym2.other_spec e.2.2).symm ▸ e.2.1))]
      rwa [Sym2.other_spec e.2.2])
    (fun e₁ _ e₂ _ heq ↦ Subtype.ext <| by
      have hv' : (Sym2.Mem.other e₁.2.2 : V ⊕ A) = Sym2.Mem.other e₂.2.2 :=
        congrArg Subtype.val heq
      exact (Sym2.other_spec e₁.2.2).symm.trans (hv' ▸ Sym2.other_spec e₂.2.2))
    (fun z hz ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
      refine ⟨⟨s(.inl v.1, z.1), T.tree.graph.mem_edgeSet.mpr z.2, Sym2.mem_mk_left _ _⟩,
        by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact mt (hedge_iff z.2).mp hz,
        Subtype.ext ?_⟩
      rcases Sym2.eq_iff.mp (Sym2.other_spec (Sym2.mem_mk_left (Sum.inl v.1) z.1)) with
        ⟨_, h2⟩ | ⟨h1, h2⟩ <;> [exact h2; exact h2.trans h1])
    (fun e _ ↦ T.tree.incDec_eq_adjDec_other e.2.1 e.2.2)

/-- At the pseudo-root $v_0$, the off-subtree decoration product $b_{v_0}$ equals $1$. -/
@[simp] theorem subTreeCoeff_root (T : PseudoRootedTree V A) {X : Finset A} (hX_ne : X.Nonempty) :
    T.subTreeCoeff X (T.subTreeRoot hX_ne) = 1 := by
  rw [T.subTreeCoeff_def]; exact Finset.prod_eq_one fun e _ ↦ T.is_pseudoRoot.1 e.1 e.2.1 e.2.2

/-- For a singleton $X = \{\alpha\}$, $b_v$ coincides with $Q(\gamma_{v_0, \alpha}, v)$. -/
theorem subTreeCoeff_singleton (T : PseudoRootedTree V A) (α : A) (v : T.SubTreeVert {α}) :
    T.subTreeCoeff {α} v =
      T.tree.pathBigQ (T.tree.uniquePath (.inl T.root) (.inr α)) (.inl v.1) := by
  rw [T.subTreeCoeff_def, T.tree.pathBigQ_def]
  exact Finset.prod_congr (by ext e; simp) fun _ _ ↦ rfl

end SubTreePrime

section SubTreeConstruction

variable {V A : Type u} [Fintype V] [Fintype A]

private abbrev SubTreeNewArrow (T : PseudoRootedTree V A) (X : Finset A) : Type u :=
  { α : A // α ∈ X } ⊕ { v : T.SubTreeVert X // T.subTreeCoeff X v ≠ 1 }

private abbrev SubTreeCell (T : PseudoRootedTree V A) (X : Finset A) : Type u :=
  T.SubTreeVert X ⊕ SubTreeNewArrow T X

/-- Embedding of `0`-cells of $\mathcal{T}_X'$ into `0`-cells of $\mathcal{T}_X$. -/
@[expose] def subTreeOldIncl (T : PseudoRootedTree V A) (X : Finset A) :
    T.SubTreeVert X ⊕ { α : A // α ∈ X } →
      T.SubTreeVert X ⊕ ({ α : A // α ∈ X } ⊕ { v : T.SubTreeVert X // T.subTreeCoeff X v ≠ 1 }) :=
  Sum.map id Sum.inl

@[simp] theorem subTreeOldIncl_inl (T : PseudoRootedTree V A) (X : Finset A)
    (v : T.SubTreeVert X) : T.subTreeOldIncl X (.inl v) = .inl v := rfl

@[simp] theorem subTreeOldIncl_inr (T : PseudoRootedTree V A) (X : Finset A)
    (α : { α : A // α ∈ X }) : T.subTreeOldIncl X (.inr α) = .inr (.inl α) := rfl

theorem subTreeOldIncl_injective (T : PseudoRootedTree V A) (X : Finset A) :
    Function.Injective (T.subTreeOldIncl X) :=
  Function.injective_id.sumMap Sum.inl_injective

private theorem subTreeCell_old_or_added (T : PseudoRootedTree V A) (X : Finset A)
    (z : SubTreeCell T X) : (∃ y₀, z = T.subTreeOldIncl X y₀) ∨ ∃ w, z = .inr (.inr w) := by
  rcases z with u | (α | w) <;> [exact Or.inl ⟨.inl u, rfl⟩; exact Or.inl ⟨.inr α, rfl⟩;
    exact Or.inr ⟨w, rfl⟩]

private def subTreeAdj (T : PseudoRootedTree V A) (X : Finset A) :
    SubTreeCell T X → SubTreeCell T X → Prop
  | .inl u, .inl w => T.tree.graph.Adj (.inl u.1) (.inl w.1)
  | .inl u, .inr (.inl α) => T.tree.graph.Adj (.inl u.1) (.inr α.1)
  | .inr (.inl α), .inl u => T.tree.graph.Adj (.inr α.1) (.inl u.1)
  | .inr (.inl α), .inr (.inl β) => T.tree.graph.Adj (.inr α.1) (.inr β.1)
  | .inl u, .inr (.inr w) | .inr (.inr w), .inl u => u = w.1
  | .inr (.inl _), .inr (.inr _) | .inr (.inr _), .inr (.inl _)
  | .inr (.inr _), .inr (.inr _) => False

private def subTreeGraph (T : PseudoRootedTree V A) (X : Finset A) :
    SimpleGraph (SubTreeCell T X) where
  Adj := subTreeAdj T X
  symm := ⟨fun x y h ↦ by
    rcases x with u | (α | w) <;> rcases y with u' | (β | w') <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun x h ↦ by rcases x with u | (α | w) <;> first | exact h.ne rfl | exact h⟩

private theorem subTreeGraph_adj_old_iff (T : PseudoRootedTree V A) (X : Finset A)
    (x y : T.SubTreeVert X ⊕ { α : A // α ∈ X }) :
    (subTreeGraph T X).Adj (T.subTreeOldIncl X x) (T.subTreeOldIncl X y) ↔
      T.tree.graph.Adj (T.subTreePrimeIncl X x) (T.subTreePrimeIncl X y) := by
  rcases x with u | α <;> rcases y with w | β <;> rfl

private theorem subTreeGraph_adj_added_iff (T : PseudoRootedTree V A) (X : Finset A)
    (w : { v : T.SubTreeVert X // T.subTreeCoeff X v ≠ 1 }) (y : SubTreeCell T X) :
    (subTreeGraph T X).Adj (.inr (.inr w)) y ↔ y = .inl w.1 := by
  rcases y with u | (α | w')
  · exact ⟨fun h ↦ congrArg Sum.inl h, fun h ↦ Sum.inl.inj h⟩
  · simp [subTreeGraph, subTreeAdj]
  · simp [subTreeGraph, subTreeAdj]

private noncomputable def subTreeDec (T : PseudoRootedTree V A) (X : Finset A) :
    ∀ x y : SubTreeCell T X, (subTreeGraph T X).Adj x y → ℤ
  | .inl _, .inl _, h | .inl _, .inr (.inl _), h => T.tree.adjDec h
  | .inl u, .inr (.inr _), _ => T.subTreeCoeff X u
  | .inr (.inl _), .inl _, _ | .inr (.inl _), .inr (.inl _), _ | .inr (.inr _), .inl _, _ => 1
  | .inr (.inl _), .inr (.inr _), h | .inr (.inr _), .inr (.inl _), h
  | .inr (.inr _), .inr (.inr _), h => h.elim

private theorem subTreeDec_old (T : PseudoRootedTree V A) (X : Finset A)
    (x y : T.SubTreeVert X ⊕ { α : A // α ∈ X })
    (h : (subTreeGraph T X).Adj (T.subTreeOldIncl X x) (T.subTreeOldIncl X y)) :
    subTreeDec T X _ _ h = T.tree.adjDec ((subTreeGraph_adj_old_iff T X x y).mp h) := by
  rcases x with u | α <;> rcases y with w | β <;> first | rfl | exact (T.tree.adjDec_inr _).symm

private theorem subTreeDec_inl_old (T : PseudoRootedTree V A) (X : Finset A)
    (v : T.SubTreeVert X) (y₀ : T.SubTreeVert X ⊕ { α : A // α ∈ X })
    (h : (subTreeGraph T X).Adj (.inl v) (T.subTreeOldIncl X y₀)) :
    subTreeDec T X (.inl v) (T.subTreeOldIncl X y₀) h =
      T.tree.adjDec ((subTreeGraph_adj_old_iff T X (.inl v) y₀).mp h) :=
  subTreeDec_old T X (.inl v) y₀ h

private theorem subTreeGraph_lift_old_walk (T : PseudoRootedTree V A) (X : Finset A)
    {a b : SubTreeCell T X} (p : (subTreeGraph T X).Walk a b)
    (hnot : ∀ w, Sum.inr (Sum.inr w) ∉ p.support) :
    ∀ x₀ y₀, T.subTreeOldIncl X x₀ = a → T.subTreeOldIncl X y₀ = b →
      ∃ p₀ : (T.tree.graph.comap (T.subTreePrimeIncl X)).Walk x₀ y₀,
        HEq p (p₀.map ⟨T.subTreeOldIncl X,
          fun {u v} h ↦ (subTreeGraph_adj_old_iff T X u v).mpr h⟩) := by
  induction p with
  | nil =>
    intro x₀ y₀ hx hy
    cases T.subTreeOldIncl_injective X (hx.trans hy.symm); cases hx; exact ⟨.nil, HEq.rfl⟩
  | @cons _ z _ hadj q ih =>
    intro x₀ y₀ hx hy; subst hx hy
    rcases subTreeCell_old_or_added T X z with ⟨z₀, rfl⟩ | ⟨w, rfl⟩
    · obtain ⟨q₀, hq₀⟩ := ih (fun w hm ↦ hnot w
        (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hm)) z₀ y₀ rfl rfl
      refine ⟨.cons ((subTreeGraph_adj_old_iff T X x₀ z₀).mp hadj) q₀, ?_⟩
      rw [eq_of_heq hq₀]; rfl
    · exact (hnot w (by
        rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ q.start_mem_support)).elim

private theorem subTreeGraph_added_not_mem_old_path (T : PseudoRootedTree V A) (X : Finset A)
    {x₀ y₀ : T.SubTreeVert X ⊕ { α : A // α ∈ X }}
    {p : (subTreeGraph T X).Walk (T.subTreeOldIncl X x₀) (T.subTreeOldIncl X y₀)}
    (hp : p.IsPath) (w : { v : T.SubTreeVert X // T.subTreeCoeff X v ≠ 1 }) :
    Sum.inr (Sum.inr w) ∉ p.support := by
  intro hm
  have hne₁ : Sum.inr (Sum.inr w) ≠ T.subTreeOldIncl X x₀ := by cases x₀ <;> simp
  have hne₂ : Sum.inr (Sum.inr w) ≠ T.subTreeOldIncl X y₀ := by cases y₀ <;> simp
  obtain ⟨p₁, p₂, _, _, rfl⟩ := hp.mem_support_iff_exists_append.mp hm
  have hnil₁ : ¬p₁.Nil := SimpleGraph.Walk.not_nil_of_ne hne₁.symm
  have hnil₂ : ¬p₂.Nil := SimpleGraph.Walk.not_nil_of_ne hne₂
  have heq : p₁.penultimate = p₂.snd :=
    ((subTreeGraph_adj_added_iff T X w _).mp (p₁.adj_penultimate hnil₁).symm).trans
      ((subTreeGraph_adj_added_iff T X w _).mp (p₂.adj_snd hnil₂)).symm
  have hmem₂ : p₁.penultimate ∈ p₂.support.tail := heq ▸ p₂.snd_mem_tail_support hnil₂
  have hnd : (p₁.support ++ p₂.support.tail).Nodup := by
    rw [← SimpleGraph.Walk.support_append]; exact hp.support_nodup
  exact (List.disjoint_of_nodup_append hnd) (p₁.getVert_mem_support (p₁.length - 1)) hmem₂

private theorem subTreeGraph_is_tree (T : PseudoRootedTree V A) (X : Finset A) :
    ∀ x y : SubTreeCell T X, ∃! p : (subTreeGraph T X).Walk x y, p.IsPath := by
  classical
  let φ : (T.tree.graph.comap (T.subTreePrimeIncl X)) →g subTreeGraph T X :=
    ⟨T.subTreeOldIncl X, fun {u v} h ↦ (subTreeGraph_adj_old_iff T X u v).mpr h⟩
  have hold_uniq : ∀ (x₀ y₀ : T.SubTreeVert X ⊕ { α : A // α ∈ X })
      (p q : (subTreeGraph T X).Walk (T.subTreeOldIncl X x₀) (T.subTreeOldIncl X y₀)),
      p.IsPath → q.IsPath → p = q := by
    intro x₀ y₀ p q hp hq
    obtain ⟨p₀, hp₀_eq⟩ := subTreeGraph_lift_old_walk T X p
      (subTreeGraph_added_not_mem_old_path T X hp) x₀ y₀ rfl rfl
    obtain ⟨q₀, hq₀_eq⟩ := subTreeGraph_lift_old_walk T X q
      (subTreeGraph_added_not_mem_old_path T X hq) x₀ y₀ rfl rfl
    rw [eq_of_heq hp₀_eq] at hp ⊢; rw [eq_of_heq hq₀_eq] at hq ⊢
    have hp₀ : p₀.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]; exact (List.nodup_map_iff (T.subTreeOldIncl_injective X)).mp
        (SimpleGraph.Walk.support_map φ p₀ ▸ hp.support_nodup)
    have hq₀ : q₀.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]; exact (List.nodup_map_iff (T.subTreeOldIncl_injective X)).mp
        (SimpleGraph.Walk.support_map φ q₀ ▸ hq.support_nodup)
    rw [(subTreePrime_is_tree T X x₀ y₀).unique hp₀ hq₀]
  have hright_uniq : ∀ (x₀ : T.SubTreeVert X ⊕ { α : A // α ∈ X }) (y : SubTreeCell T X)
      (p q : (subTreeGraph T X).Walk (T.subTreeOldIncl X x₀) y),
      p.IsPath → q.IsPath → p = q := by
    intro x₀ y p q hp hq
    rcases subTreeCell_old_or_added T X y with ⟨y₀, rfl⟩ | ⟨w, hy⟩
    · exact hold_uniq x₀ y₀ p q hp hq
    · apply SimpleGraph.Walk.reverse_injective
      obtain ⟨pr, hpr_eq⟩ : ∃ pr, p.reverse = pr := ⟨_, rfl⟩
      obtain ⟨qr, hqr_eq⟩ : ∃ qr, q.reverse = qr := ⟨_, rfl⟩
      have hp' : pr.IsPath := hpr_eq ▸ hp.reverse; have hq' : qr.IsPath := hqr_eq ▸ hq.reverse
      rw [hpr_eq, hqr_eq]
      cases pr with
      | nil => cases x₀ <;> simp at hy
      | @cons _ u₁ _ h₁ r₁ =>
        cases qr with
        | nil => cases x₀ <;> simp at hy
        | @cons _ u₂ _ h₂ r₂ =>
          cases (subTreeGraph_adj_added_iff T X w u₁).mp (hy ▸ h₁)
          cases (subTreeGraph_adj_added_iff T X w u₂).mp (hy ▸ h₂)
          exact congrArg (SimpleGraph.Walk.cons h₁)
            (hold_uniq (.inl w.1) x₀ r₁ r₂ hp'.of_cons hq'.of_cons)
  have hreach_old : ∀ x : SubTreeCell T X,
      ∃ x₀, (subTreeGraph T X).Reachable x (T.subTreeOldIncl X x₀) := fun x ↦ by
    rcases subTreeCell_old_or_added T X x with ⟨x₀, rfl⟩ | ⟨w, rfl⟩
    · exact ⟨x₀, SimpleGraph.Reachable.refl _⟩
    · exact ⟨.inl w.1, ((subTreeGraph_adj_added_iff T X w (.inl w.1)).mpr rfl).reachable⟩
  intro x y
  obtain ⟨x₀, ⟨wx⟩⟩ := hreach_old x; obtain ⟨y₀, ⟨wy⟩⟩ := hreach_old y
  obtain ⟨w₀, _⟩ := subTreePrime_is_tree T X x₀ y₀
  let wtot := (wx.append (w₀.map φ)).append wy.reverse
  refine ⟨wtot.toPath.1, wtot.toPath.2, fun p hp ↦ ?_⟩
  obtain ⟨q, hq_eq⟩ : ∃ q, wtot.toPath.1 = q := ⟨_, rfl⟩
  have hq : q.IsPath := hq_eq ▸ wtot.toPath.2; rw [hq_eq]
  rcases subTreeCell_old_or_added T X x with ⟨x₁, rfl⟩ | ⟨w, rfl⟩
  · exact hright_uniq x₁ y p q hp hq
  · rcases eq_or_ne y (.inr (.inr w)) with rfl | hne
    · have hnil_of : ∀ r : (subTreeGraph T X).Walk (.inr (.inr w)) (.inr (.inr w)),
          r.IsPath → r = .nil := by
        rintro (_ | ⟨h₁, r⟩) hr <;> [rfl;
          exact (((SimpleGraph.Walk.cons_isPath_iff h₁ r).mp hr).2 r.end_mem_support).elim]
      exact (hnil_of p hp).trans (hnil_of q hq).symm
    · cases p with
      | nil => exact (hne rfl).elim
      | @cons _ u₁ _ h₁ r₁ =>
        cases q with
        | nil => exact (hne rfl).elim
        | @cons _ u₂ _ h₂ r₂ =>
          cases (subTreeGraph_adj_added_iff T X w u₁).mp h₁
          cases (subTreeGraph_adj_added_iff T X w u₂).mp h₂
          exact congrArg (SimpleGraph.Walk.cons h₁)
            (hright_uniq (.inl w.1) y r₁ r₂ hp.of_cons hq.of_cons)

private theorem subTreeGraph_arrow_valency_one (T : PseudoRootedTree V A) (X : Finset A)
    (a : SubTreeNewArrow T X) : Set.ncard ((subTreeGraph T X).incidenceSet (.inr a)) = 1 := by
  classical
  rw [Set.ncard_congr' ((subTreeGraph T X).incidenceSetEquivNeighborSet (.inr a))]
  rcases a with α | w
  · have hcard := subTreePrime_arrow_valency_one T X α
    rw [Set.ncard_congr'
      ((T.tree.graph.comap (T.subTreePrimeIncl X)).incidenceSetEquivNeighborSet (.inr α))] at hcard
    have heq : (subTreeGraph T X).neighborSet (.inr (.inl α)) =
        T.subTreeOldIncl X ''
          ((T.tree.graph.comap (T.subTreePrimeIncl X)).neighborSet (.inr α)) := by
      ext y; simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
      refine ⟨fun hy ↦ ?_,
        fun ⟨y₀, hy₀, hy⟩ ↦ hy ▸ (subTreeGraph_adj_old_iff T X (.inr α) y₀).mpr hy₀⟩
      rcases y with v | (β | u) <;> [exact ⟨.inl v, hy, rfl⟩; exact ⟨.inr β, hy, rfl⟩;
        exact hy.elim]
    rw [heq, Set.ncard_image_of_injective _ (T.subTreeOldIncl_injective X), hcard]
  · rw [Set.ncard_eq_one]
    exact ⟨.inl w.1, Set.ext fun y ↦ subTreeGraph_adj_added_iff T X w y⟩

private theorem subTreeDec_coprime (T : PseudoRootedTree V A) (X : Finset A)
    (v : T.SubTreeVert X) (y z : SubTreeCell T X)
    (hy : (subTreeGraph T X).Adj (.inl v) y) (hz : (subTreeGraph T X).Adj (.inl v) z)
    (hne : y ≠ z) :
    Int.gcd (subTreeDec T X (.inl v) y hy) (subTreeDec T X (.inl v) z hz) = 1 := by
  have hcop : ∀ (y₀ : T.SubTreeVert X ⊕ { α : A // α ∈ X })
      (hadj : T.tree.graph.Adj (.inl v.1) (T.subTreePrimeIncl X y₀)),
      Int.gcd (T.tree.adjDec hadj) (T.subTreeCoeff X v) = 1 := fun y₀ hadj ↦ by
    rw [← Int.isCoprime_iff_gcd_eq_one, T.subTreeCoeff_eq_prod_neighbors]
    refine IsCoprime.prod_right fun z' hz' ↦ Int.isCoprime_iff_gcd_eq_one.mpr ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz'
    exact T.tree.gcd_adjDec_eq_one hadj z'.2 fun heq ↦
      hz' (heq ▸ T.exists_mem_uniquePath_of_subTreePrimeIncl X y₀)
  rcases subTreeCell_old_or_added T X y with ⟨y₀, rfl⟩ | ⟨w₁, rfl⟩ <;>
    rcases subTreeCell_old_or_added T X z with ⟨z₀, rfl⟩ | ⟨w₂, rfl⟩
  · rw [subTreeDec_inl_old T X v y₀ hy, subTreeDec_inl_old T X v z₀ hz]
    exact T.tree.gcd_adjDec_eq_one _ _ fun h ↦
      hne (congrArg (T.subTreeOldIncl X) (T.subTreePrimeIncl_injective X h))
  · rw [subTreeDec_inl_old T X v y₀ hy]
    exact hcop y₀ ((subTreeGraph_adj_old_iff T X (.inl v) y₀).mp hy)
  · rw [subTreeDec_inl_old T X v z₀ hz, Int.gcd_comm]
    exact hcop z₀ ((subTreeGraph_adj_old_iff T X (.inl v) z₀).mp hz)
  · have hw₁ : v = w₁.1 := hy; have hw₂ : v = w₂.1 := hz
    exact (hne (congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (hw₁.symm.trans hw₂)))).elim

/-- Underlying decorated tree of $\mathcal{T}_X$, obtained from $\mathcal{T}_X'$ by attaching at
each vertex $v$ with $b_v \neq 1$ a $0$-decorated arrow $\alpha_v$ with edge decoration $b_v$ near
$v$ and $1$ near $\alpha_v$. -/
noncomputable def subTreeDecorated (T : PseudoRootedTree V A) (X : Finset A)
    (_hX_sub : X ⊆ T.tree.nonZeroArrows) (_hX_ne : X.Nonempty) :
    DecoratedTree (T.SubTreeVert X)
      ({ α : A // α ∈ X } ⊕ { v : T.SubTreeVert X // T.subTreeCoeff X v ≠ 1 }) :=
  DecoratedTree.ofAdjDec (subTreeGraph T X) (subTreeGraph_is_tree T X)
    (subTreeGraph_arrow_valency_one T X) (Sum.elim (fun α ↦ T.tree.f α.1) (fun _ ↦ 0))
    (subTreeDec T X)
    (fun a y h ↦ by
      rcases a with _ | _ <;> rcases y with _ | (_ | _) <;> first | rfl | exact h.elim)
    (subTreeDec_coprime T X)

private theorem subTreeDecorated_uniquePath_old (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    (x y : T.SubTreeVert X ⊕ { α : A // α ∈ X }) :
    let φ : (T.subTreePrime X hX_sub hX_ne).graph →g
        (T.subTreeDecorated X hX_sub hX_ne).graph :=
      ⟨T.subTreeOldIncl X, fun {u v} h ↦
        (subTreeGraph_adj_old_iff T X u v).mpr ((T.subTreePrime_adj_iff X hX_sub hX_ne u v).mp h)⟩
    (T.subTreeDecorated X hX_sub hX_ne).uniquePath (T.subTreeOldIncl X x) (T.subTreeOldIncl X y) =
      ((T.subTreePrime X hX_sub hX_ne).uniquePath x y).map φ := by
  intro φ; apply (T.subTreeDecorated X hX_sub hX_ne).uniquePath_eq_of_isPath
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
  exact (List.nodup_map_iff (T.subTreeOldIncl_injective X)).mpr
    ((T.subTreePrime X hX_sub hX_ne).uniquePath_isPath x y).support_nodup

private theorem subTreePrime_uniquePath_map (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    (x y : T.SubTreeVert X ⊕ { α : A // α ∈ X }) :
    let emb : (T.subTreePrime X hX_sub hX_ne).graph →g T.tree.graph :=
      ⟨T.subTreePrimeIncl X, fun {u v} h ↦ (T.subTreePrime_adj_iff X hX_sub hX_ne u v).mp h⟩
    T.tree.uniquePath (T.subTreePrimeIncl X x) (T.subTreePrimeIncl X y) =
      ((T.subTreePrime X hX_sub hX_ne).uniquePath x y).map emb := by
  intro emb; apply T.tree.uniquePath_eq_of_isPath
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
  exact (List.nodup_map_iff (T.subTreePrimeIncl_injective X)).mpr
    ((T.subTreePrime X hX_sub hX_ne).uniquePath_isPath x y).support_nodup

private theorem support_subTreeDecorated_uniquePath_old (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    (x y : T.SubTreeVert X ⊕ { α : A // α ∈ X }) :
    ((T.subTreeDecorated X hX_sub hX_ne).uniquePath
      (T.subTreeOldIncl X x) (T.subTreeOldIncl X y)).support =
      ((T.subTreePrime X hX_sub hX_ne).uniquePath x y).support.map (T.subTreeOldIncl X) :=
  (congrArg SimpleGraph.Walk.support
    (subTreeDecorated_uniquePath_old T X hX_sub hX_ne x y)).trans (SimpleGraph.Walk.support_map _ _)

private theorem support_subTreePrime_uniquePath (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    (x y : T.SubTreeVert X ⊕ { α : A // α ∈ X }) :
    (T.tree.uniquePath (T.subTreePrimeIncl X x) (T.subTreePrimeIncl X y)).support =
      ((T.subTreePrime X hX_sub hX_ne).uniquePath x y).support.map (T.subTreePrimeIncl X) :=
  (congrArg SimpleGraph.Walk.support
    (subTreePrime_uniquePath_map T X hX_sub hX_ne x y)).trans (SimpleGraph.Walk.support_map _ _)

private theorem edge_mem_subTreeDecorated_uniquePath_old_iff (T : PseudoRootedTree V A)
    (X : Finset A) (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    (x y a b : T.SubTreeVert X ⊕ { α : A // α ∈ X }) :
    s(T.subTreeOldIncl X a, T.subTreeOldIncl X b) ∈
        ((T.subTreeDecorated X hX_sub hX_ne).uniquePath
          (T.subTreeOldIncl X x) (T.subTreeOldIncl X y)).edges ↔
      s(T.subTreePrimeIncl X a, T.subTreePrimeIncl X b) ∈
        (T.tree.uniquePath (T.subTreePrimeIncl X x) (T.subTreePrimeIncl X y)).edges := by
  have hS : ((T.subTreeDecorated X hX_sub hX_ne).uniquePath
      (T.subTreeOldIncl X x) (T.subTreeOldIncl X y)).edges =
      ((T.subTreePrime X hX_sub hX_ne).uniquePath x y).edges.map (Sym2.map (T.subTreeOldIncl X)) :=
    (congrArg SimpleGraph.Walk.edges
      (subTreeDecorated_uniquePath_old T X hX_sub hX_ne x y)).trans (SimpleGraph.Walk.edges_map _ _)
  have hT : (T.tree.uniquePath (T.subTreePrimeIncl X x) (T.subTreePrimeIncl X y)).edges =
      ((T.subTreePrime X hX_sub hX_ne).uniquePath x y).edges.map
        (Sym2.map (T.subTreePrimeIncl X)) :=
    (congrArg SimpleGraph.Walk.edges
      (subTreePrime_uniquePath_map T X hX_sub hX_ne x y)).trans (SimpleGraph.Walk.edges_map _ _)
  rw [hS, hT, List.mem_map, List.mem_map]
  exact ⟨fun ⟨d, hd, heq⟩ ↦
      ⟨d, hd, (sym2_map_injective (T.subTreeOldIncl_injective X)
        (show Sym2.map (T.subTreeOldIncl X) d =
          Sym2.map (T.subTreeOldIncl X) s(a, b) from heq)) ▸ rfl⟩,
    fun ⟨d, hd, heq⟩ ↦
      ⟨d, hd, (sym2_map_injective (T.subTreePrimeIncl_injective X)
        (show Sym2.map (T.subTreePrimeIncl X) d =
          Sym2.map (T.subTreePrimeIncl X) s(a, b) from heq)) ▸ rfl⟩⟩

private theorem subTreeDecorated_isPseudoRoot (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty) :
    (T.subTreeDecorated X hX_sub hX_ne).IsPseudoRoot (T.subTreeRoot hX_ne) := by
  let S := T.subTreeDecorated X hX_sub hX_ne; let v₀' := T.subTreeRoot hX_ne
  rw [S.isPseudoRoot_iff]
  refine ⟨fun e he hv₀ ↦ ?_, fun v hv e₁ e₂ he₁ he₂ hv₁ hv₂ hnot₁ hnot₂ hq₁ hq₂ ↦ ?_⟩
  · rw [S.incDec_eq_adjDec_other he hv₀]
    obtain ⟨z₀, hz₀⟩ : ∃ z₀, Sym2.Mem.other hv₀ = z₀ := ⟨_, rfl⟩
    have hadj : (subTreeGraph T X).Adj (.inl v₀') z₀ :=
      hz₀ ▸ S.graph.mem_edgeSet.mp ((Sym2.other_spec hv₀).symm ▸ he)
    rw [DecoratedTree.adjDec_congr S rfl hz₀ _ hadj]
    change (DecoratedTree.ofAdjDec _ _ _ _ (subTreeDec T X) _ _).adjDec hadj = 1
    rw [DecoratedTree.ofAdjDec_adjDec]
    rcases subTreeCell_old_or_added T X z₀ with ⟨y₀, rfl⟩ | ⟨w, rfl⟩
    · rw [subTreeDec_inl_old T X v₀' y₀ hadj]
      have hadjT := (subTreeGraph_adj_old_iff T X (.inl v₀') y₀).mp hadj
      exact (T.tree.incDec_mk hadjT).symm.trans
        (T.is_pseudoRoot.1 _ (T.tree.graph.mem_edgeSet.mpr hadjT) (Sym2.mem_mk_left _ _))
    · have hw : v₀' = w.1 := hadj; exact (w.2 (hw ▸ T.subTreeCoeff_root hX_ne)).elim
  · have hv_root : v.1 ≠ T.root := fun h ↦ hv (Subtype.ext h)
    have hnot_T_of : ∀ c₀ : T.SubTreeVert X ⊕ { α : A // α ∈ X },
        s(.inl v, T.subTreeOldIncl X c₀) ∉ (S.uniquePath (.inl v₀') (.inl v)).edges →
        s(Sum.inl v.1, T.subTreePrimeIncl X c₀) ∉
          (T.tree.uniquePath (.inl T.root) (.inl v.1)).edges := fun c₀ ↦
      mt (edge_mem_subTreeDecorated_uniquePath_old_iff T X hX_sub hX_ne
        (.inl v₀') (.inl v) (.inl v) c₀).mpr
    have hcoeff_one_of_old : ∀ (y₀ : T.SubTreeVert X ⊕ { α : A // α ∈ X })
        (hadj : T.tree.graph.Adj (.inl v.1) (T.subTreePrimeIncl X y₀)),
        s(.inl v, T.subTreeOldIncl X y₀) ∉ (S.uniquePath (.inl v₀') (.inl v)).edges →
        T.tree.adjDec hadj ≠ 1 → T.subTreeCoeff X v = 1 := by
      intro y₀ hadj hnot_e hq_ne; by_contra hcoeff
      rw [T.subTreeCoeff_eq_prod_neighbors] at hcoeff
      let U := (Set.toFinite { z : { z : V ⊕ A // T.tree.graph.Adj (.inl v.1) z } |
        ¬∃ α ∈ X, z.1 ∈ (T.tree.uniquePath (.inl T.root) (.inr α)).support }).toFinset
      change (∏ z ∈ U, T.tree.adjDec z.2) ≠ 1 at hcoeff
      obtain ⟨z, hz_mem, hz_ne⟩ : ∃ z ∈ U, T.tree.adjDec z.2 ≠ 1 := by
        by_contra! hall; exact hcoeff (Finset.prod_eq_one hall)
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz_mem
      have hnot_T_z : s(Sum.inl v.1, z.1) ∉
          (T.tree.uniquePath (.inl T.root) (.inl v.1)).edges := fun hm ↦
        hz_mem (mem_subTreeSupport_of_prefix T X v.2
          ((T.tree.uniquePath (.inl T.root) (.inl v.1)).snd_mem_support_of_mem_edges hm))
      have heq_edge := T.is_pseudoRoot.2 v.1 hv_root _ _
        (T.tree.graph.mem_edgeSet.mpr hadj) (T.tree.graph.mem_edgeSet.mpr z.2)
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) (hnot_T_of y₀ hnot_e) hnot_T_z
        (by rwa [T.tree.incDec_mk]) (by rwa [T.tree.incDec_mk])
      have hyz : T.subTreePrimeIncl X y₀ = z.1 :=
        (Sym2.eq_iff.mp heq_edge).elim (fun h ↦ h.2) (fun h ↦ (z.2.ne h.1).elim)
      exact hz_mem (hyz ▸ T.exists_mem_uniquePath_of_subTreePrimeIncl X y₀)
    obtain ⟨y₁, hy₁⟩ : ∃ y₁, Sym2.Mem.other hv₁ = y₁ := ⟨_, rfl⟩
    obtain ⟨y₂, hy₂⟩ : ∃ y₂, Sym2.Mem.other hv₂ = y₂ := ⟨_, rfl⟩
    have hy₁_spec : s(.inl v, y₁) = e₁ := hy₁ ▸ Sym2.other_spec hv₁
    have hy₂_spec : s(.inl v, y₂) = e₂ := hy₂ ▸ Sym2.other_spec hv₂
    have hadj₁ : (subTreeGraph T X).Adj (.inl v) y₁ := S.graph.mem_edgeSet.mp (hy₁_spec.symm ▸ he₁)
    have hadj₂ : (subTreeGraph T X).Adj (.inl v) y₂ := S.graph.mem_edgeSet.mp (hy₂_spec.symm ▸ he₂)
    rw [S.incDec_eq_adjDec_other he₁ hv₁, DecoratedTree.adjDec_congr S rfl hy₁ _ hadj₁] at hq₁
    rw [S.incDec_eq_adjDec_other he₂ hv₂, DecoratedTree.adjDec_congr S rfl hy₂ _ hadj₂] at hq₂
    change (DecoratedTree.ofAdjDec _ _ _ _ (subTreeDec T X) _ _).adjDec hadj₁ ≠ 1 at hq₁
    change (DecoratedTree.ofAdjDec _ _ _ _ (subTreeDec T X) _ _).adjDec hadj₂ ≠ 1 at hq₂
    rw [DecoratedTree.ofAdjDec_adjDec] at hq₁ hq₂
    rw [← hy₁_spec, ← hy₂_spec]; congr 1
    rcases subTreeCell_old_or_added T X y₁ with ⟨a₀, rfl⟩ | ⟨w₁, rfl⟩ <;>
      rcases subTreeCell_old_or_added T X y₂ with ⟨b₀, rfl⟩ | ⟨w₂, rfl⟩
    · rw [subTreeDec_inl_old T X v a₀ hadj₁] at hq₁; rw [subTreeDec_inl_old T X v b₀ hadj₂] at hq₂
      have ha' : T.tree.graph.Adj (.inl v.1) (T.subTreePrimeIncl X a₀) :=
        (subTreeGraph_adj_old_iff T X (.inl v) a₀).mp hadj₁
      have hb' : T.tree.graph.Adj (.inl v.1) (T.subTreePrimeIncl X b₀) :=
        (subTreeGraph_adj_old_iff T X (.inl v) b₀).mp hadj₂
      have heq_e := T.is_pseudoRoot.2 v.1 hv_root _ _
        (T.tree.graph.mem_edgeSet.mpr ha') (T.tree.graph.mem_edgeSet.mpr hb')
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        (hnot_T_of a₀ (hy₁_spec.symm ▸ hnot₁)) (hnot_T_of b₀ (hy₂_spec.symm ▸ hnot₂))
        (by rwa [T.tree.incDec_mk]) (by rwa [T.tree.incDec_mk])
      have hab : T.subTreePrimeIncl X a₀ = T.subTreePrimeIncl X b₀ :=
        (Sym2.eq_iff.mp heq_e).elim (fun h ↦ h.2) (fun h ↦ (hb'.ne h.1).elim)
      exact congrArg (T.subTreeOldIncl X) (T.subTreePrimeIncl_injective X hab)
    · rw [subTreeDec_inl_old T X v a₀ hadj₁] at hq₁; have hw₂ : v = w₂.1 := hadj₂
      exact (w₂.2 (hw₂ ▸ hcoeff_one_of_old a₀ ((subTreeGraph_adj_old_iff T X (.inl v) a₀).mp hadj₁)
        (hy₁_spec.symm ▸ hnot₁) hq₁)).elim
    · rw [subTreeDec_inl_old T X v b₀ hadj₂] at hq₂; have hw₁ : v = w₁.1 := hadj₁
      exact (w₁.2 (hw₁ ▸ hcoeff_one_of_old b₀ ((subTreeGraph_adj_old_iff T X (.inl v) b₀).mp hadj₂)
        (hy₂_spec.symm ▸ hnot₂) hq₂)).elim
    · have hw₁ : v = w₁.1 := hadj₁; have hw₂ : v = w₂.1 := hadj₂
      exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (hw₁.symm.trans hw₂))

/-- The pseudo-rooted subtree $\mathcal{T}_X \in \mathbf{DT}_{\mathrm{pr}}$ associated to a
pseudo-rooted decorated tree `T` and a nonempty subset $X \subseteq \mathcal{A} \setminus
\mathcal{A}_0$, with designated pseudo-root $v_0$. -/
noncomputable def subTree (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty) :
    PseudoRootedTree (T.SubTreeVert X)
      ({ α : A // α ∈ X } ⊕ { v : T.SubTreeVert X // T.subTreeCoeff X v ≠ 1 }) where
  tree := T.subTreeDecorated X hX_sub hX_ne
  root := T.subTreeRoot hX_ne
  is_pseudoRoot := subTreeDecorated_isPseudoRoot T X hX_sub hX_ne

@[simp] theorem subTree_root (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty) :
    (T.subTree X hX_sub hX_ne).root = T.subTreeRoot hX_ne := by rfl

@[simp, grind =] theorem subTree_f_inl (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty) (α : { α : A // α ∈ X }) :
    (T.subTree X hX_sub hX_ne).tree.f (.inl α) = T.tree.f α.1 := by rfl

@[simp, grind =] theorem subTree_f_inr (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    (w : { v : T.SubTreeVert X // T.subTreeCoeff X v ≠ 1 }) :
    (T.subTree X hX_sub hX_ne).tree.f (.inr w) = 0 := by rfl

@[simp] theorem subTree_adj_old_iff (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    (x y : T.SubTreeVert X ⊕ { α : A // α ∈ X }) :
    (T.subTree X hX_sub hX_ne).tree.graph.Adj (T.subTreeOldIncl X x) (T.subTreeOldIncl X y) ↔
      T.tree.graph.Adj (T.subTreePrimeIncl X x) (T.subTreePrimeIncl X y) :=
  subTreeGraph_adj_old_iff T X x y

@[simp] theorem subTree_adj_added_iff (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    (w : { v : T.SubTreeVert X // T.subTreeCoeff X v ≠ 1 })
    (y : T.SubTreeVert X ⊕
      ({ α : A // α ∈ X } ⊕ { v : T.SubTreeVert X // T.subTreeCoeff X v ≠ 1 })) :
    (T.subTree X hX_sub hX_ne).tree.graph.Adj (.inr (.inr w)) y ↔ y = .inl w.1 :=
  subTreeGraph_adj_added_iff T X w y

theorem subTree_adjDec_old (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    {x y : T.SubTreeVert X ⊕ { α : A // α ∈ X }}
    (h : (T.subTree X hX_sub hX_ne).tree.graph.Adj (T.subTreeOldIncl X x) (T.subTreeOldIncl X y)) :
    (T.subTree X hX_sub hX_ne).tree.adjDec h =
      T.tree.adjDec ((T.subTree_adj_old_iff X hX_sub hX_ne x y).mp h) := by
  dsimp only [subTree, subTreeDecorated] at h ⊢
  exact (DecoratedTree.ofAdjDec_adjDec _ _ _ _ _ _ _ h).trans (subTreeDec_old T X x y h)

theorem subTree_adjDec_added (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    (w : { v : T.SubTreeVert X // T.subTreeCoeff X v ≠ 1 })
    (h : (T.subTree X hX_sub hX_ne).tree.graph.Adj (.inl w.1) (.inr (.inr w))) :
    (T.subTree X hX_sub hX_ne).tree.adjDec h = T.subTreeCoeff X w.1 := by
  dsimp only [subTree, subTreeDecorated] at h ⊢
  exact DecoratedTree.ofAdjDec_adjDec _ _ _ _ _ _ _ h

/-- Single-arrow pseudo-rooted subtree $\mathcal{T}_\alpha = \mathcal{T}_{\{\alpha\}}$ for
$\alpha \in \mathcal{A} \setminus \mathcal{A}_0$. -/
noncomputable def arrowSubTree (T : PseudoRootedTree V A) {α : A}
    (hα : α ∈ T.tree.nonZeroArrows) :
    PseudoRootedTree (T.SubTreeVert {α})
      ({ β : A // β ∈ ({α} : Finset A) } ⊕
        { v : T.SubTreeVert {α} // T.subTreeCoeff {α} v ≠ 1 }) :=
  T.subTree {α} (Finset.singleton_subset_iff.mpr hα) (Finset.singleton_nonempty α)

theorem arrowSubTree_def (T : PseudoRootedTree V A) {α : A} (hα : α ∈ T.tree.nonZeroArrows) :
    T.arrowSubTree hα =
      T.subTree {α} (Finset.singleton_subset_iff.mpr hα) (Finset.singleton_nonempty α) := by rfl

/-- An arrow of $\mathcal{T}_X$ has nonzero decoration if and only if it comes from $X$. -/
theorem mem_nonZeroArrows_subTree_iff (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    (a : { α : A // α ∈ X } ⊕ { v : T.SubTreeVert X // T.subTreeCoeff X v ≠ 1 }) :
    a ∈ (T.subTree X hX_sub hX_ne).tree.nonZeroArrows ↔ ∃ α : { α : A // α ∈ X }, a = .inl α := by
  rw [DecoratedTree.mem_nonZeroArrows]
  rcases a with α | w <;> [simp [T.tree.mem_nonZeroArrows.mp (hX_sub α.2)]; simp]

theorem inl_mem_nonZeroArrows_subTree (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty) (α : { α : A // α ∈ X }) :
    Sum.inl α ∈ (T.subTree X hX_sub hX_ne).tree.nonZeroArrows :=
  (T.mem_nonZeroArrows_subTree_iff X hX_sub hX_ne (.inl α)).mpr ⟨α, rfl⟩

/-- The number of nonzero arrows of $\mathcal{T}_X$ equals $|X|$. -/
theorem card_nonZeroArrows_subTree (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty) :
    (T.subTree X hX_sub hX_ne).tree.nonZeroArrows.card = X.card := by
  rw [← Finset.card_attach (s := X)]; symm
  refine Finset.card_bij (fun α _ ↦ (Sum.inl α : SubTreeNewArrow T X))
    (fun α _ ↦ T.inl_mem_nonZeroArrows_subTree X hX_sub hX_ne α) (fun _ _ _ _ h ↦ Sum.inl.inj h)
    (fun a ha ↦ let ⟨α, hα⟩ := (T.mem_nonZeroArrows_subTree_iff X hX_sub hX_ne a).mp ha
      ⟨α, Finset.mem_attach _ _, hα.symm⟩)

/-- Complementary path decoration $Q(\gamma, u)$ is preserved when passing from `T` to
$\mathcal{T}_X$ for paths and `0`-cells in $\mathcal{T}_X'$. -/
theorem pathBigQ_subTree (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    (x y u : T.SubTreeVert X ⊕ { α : A // α ∈ X }) :
    (T.subTree X hX_sub hX_ne).tree.pathBigQ
        ((T.subTree X hX_sub hX_ne).tree.uniquePath (T.subTreeOldIncl X x) (T.subTreeOldIncl X y))
        (T.subTreeOldIncl X u) =
      T.tree.pathBigQ
        (T.tree.uniquePath (T.subTreePrimeIncl X x) (T.subTreePrimeIncl X y))
        (T.subTreePrimeIncl X u) := by
  classical
  rcases u with v | α
  · let S := (T.subTree X hX_sub hX_ne).tree
    let pS := S.uniquePath (T.subTreeOldIncl X x) (T.subTreeOldIncl X y)
    let pT := T.tree.uniquePath (T.subTreePrimeIncl X x) (T.subTreePrimeIncl X y)
    rw [S.pathBigQ_eq_prod_neighbors, T.tree.pathBigQ_eq_prod_neighbors]
    let US := (Set.toFinite { z : { z // S.graph.Adj (.inl v) z } |
      s(.inl v, z.1) ∉ pS.edges }).toFinset
    let UT := (Set.toFinite { z : { z : V ⊕ A // T.tree.graph.Adj (.inl v.1) z } |
      s(.inl v.1, z.1) ∉ pT.edges }).toFinset
    let isOldS : { z // S.graph.Adj (.inl v) z } → Prop := fun z ↦ ∃ y₀, T.subTreeOldIncl X y₀ = z.1
    let isOldT : { z : V ⊕ A // T.tree.graph.Adj (.inl v.1) z } → Prop :=
      fun z ↦ z.1 ∈ Set.range (T.subTreePrimeIncl X)
    change (∏ z ∈ US, S.adjDec z.2) = ∏ z ∈ UT, T.tree.adjDec z.2
    rw [← Finset.prod_filter_mul_prod_filter_not US isOldS (fun z ↦ S.adjDec z.2),
      ← Finset.prod_filter_mul_prod_filter_not UT isOldT (fun z ↦ T.tree.adjDec z.2)]
    congr 1
    · refine Finset.prod_bij
        (fun z hz ↦ let hold := (Finset.mem_filter.mp hz).2
          ⟨T.subTreePrimeIncl X hold.choose,
            (T.subTree_adj_old_iff X hX_sub hX_ne (.inl v) hold.choose).mp
              (hold.choose_spec.symm ▸ z.2)⟩)
        (fun z hz ↦ by
          obtain ⟨hz_US, hold⟩ := Finset.mem_filter.mp hz
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz_US
          rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact ⟨mt (edge_mem_subTreeDecorated_uniquePath_old_iff T X hX_sub hX_ne x y
            (.inl v) hold.choose).mpr (hold.choose_spec.symm ▸ hz_US), ⟨hold.choose, rfl⟩⟩)
        (fun z₁ hz₁ z₂ hz₂ heq ↦ Subtype.ext <| by
          rw [← (Finset.mem_filter.mp hz₁).2.choose_spec,
            ← (Finset.mem_filter.mp hz₂).2.choose_spec,
            T.subTreePrimeIncl_injective X (congrArg Subtype.val heq)])
        (fun z hz ↦ by
          obtain ⟨hz_UT, ⟨y₀, hy₀⟩⟩ := Finset.mem_filter.mp hz
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz_UT
          have hadj_S : S.graph.Adj (.inl v) (T.subTreeOldIncl X y₀) :=
            (T.subTree_adj_old_iff X hX_sub hX_ne (.inl v) y₀).mpr (hy₀ ▸ z.2)
          refine ⟨⟨T.subTreeOldIncl X y₀, hadj_S⟩, Finset.mem_filter.mpr ⟨?_, ⟨y₀, rfl⟩⟩,
            Subtype.ext ?_⟩
          · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
            exact mt (edge_mem_subTreeDecorated_uniquePath_old_iff T X hX_sub hX_ne x y
              (.inl v) y₀).mp (hy₀ ▸ hz_UT)
          · dsimp only
            rw [T.subTreeOldIncl_injective X
              (⟨y₀, rfl⟩ : ∃ y₁, T.subTreeOldIncl X y₁ = T.subTreeOldIncl X y₀).choose_spec, hy₀])
        (fun z hz ↦ by
          have hold := (Finset.mem_filter.mp hz).2
          have hadj_S : (T.subTree X hX_sub hX_ne).tree.graph.Adj
              (T.subTreeOldIncl X (.inl v)) (T.subTreeOldIncl X hold.choose) :=
            hold.choose_spec.symm ▸ z.2
          exact (DecoratedTree.adjDec_congr S rfl hold.choose_spec.symm z.2 hadj_S).trans
            (T.subTree_adjDec_old X hX_sub hX_ne hadj_S))
    · have hRHS : (∏ z ∈ UT.filter (fun z ↦ ¬isOldT z), T.tree.adjDec z.2) =
          T.subTreeCoeff X v := by
        rw [T.subTreeCoeff_eq_prod_neighbors]
        refine Finset.prod_congr (Finset.ext fun z ↦ ?_) (fun _ _ ↦ rfl)
        simp only [UT, isOldT, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
          T.mem_range_subTreePrimeIncl_iff]
        exact ⟨fun h ↦ h.2, fun hnot ↦ ⟨fun hm ↦ hnot (subTreeSupport_connected T X
          (T.exists_mem_uniquePath_of_subTreePrimeIncl X x)
          (T.exists_mem_uniquePath_of_subTreePrimeIncl X y)
          (pT.snd_mem_support_of_mem_edges hm)), hnot⟩⟩
      rw [hRHS]
      by_cases hv : T.subTreeCoeff X v = 1
      · rw [hv]; refine Finset.prod_eq_one fun z hz ↦ ?_
        obtain ⟨_, hnot_old⟩ := Finset.mem_filter.mp hz
        rcases subTreeCell_old_or_added T X z.1 with ⟨y₀, hy⟩ | ⟨w, hw⟩
        · exact (hnot_old ⟨y₀, hy.symm⟩).elim
        · have hw_eq : v = w.1 := Sum.inl.inj
            ((T.subTree_adj_added_iff X hX_sub hX_ne w (.inl v)).mp (hw ▸ z.2).symm)
          exact (w.2 (hw_eq ▸ hv)).elim
      · let w₀ : { u : T.SubTreeVert X // T.subTreeCoeff X u ≠ 1 } := ⟨v, hv⟩
        have hadj_w₀ : S.graph.Adj (.inl v) (.inr (.inr w₀)) :=
          ((T.subTree_adj_added_iff X hX_sub hX_ne w₀ (.inl v)).mpr rfl).symm
        have hsingleton : US.filter (fun z ↦ ¬isOldS z) = {⟨.inr (.inr w₀), hadj_w₀⟩} := by
          ext z
          simp only [US, isOldS, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
            Finset.mem_singleton]
          refine ⟨fun ⟨_, hnot_old⟩ ↦ ?_, ?_⟩
          · rcases subTreeCell_old_or_added T X z.1 with ⟨y₀, hy⟩ | ⟨w, hw⟩
            · exact (hnot_old ⟨y₀, hy.symm⟩).elim
            · have hw_eq : v = w.1 := Sum.inl.inj
                ((T.subTree_adj_added_iff X hX_sub hX_ne w (.inl v)).mp (hw ▸ z.2).symm)
              exact Subtype.ext (hw.trans (congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext hw_eq.symm)))
          · rintro rfl
            exact ⟨fun hm ↦ subTreeGraph_added_not_mem_old_path T X
              (S.uniquePath_isPath (T.subTreeOldIncl X x) (T.subTreeOldIncl X y)) w₀
              (pS.snd_mem_support_of_mem_edges hm), fun ⟨y₀, hy₀⟩ ↦ by cases y₀ <;> simp at hy₀⟩
        rw [hsingleton, Finset.prod_singleton]
        exact T.subTree_adjDec_added X hX_sub hX_ne w₀ hadj_w₀
  · rw [DecoratedTree.pathBigQ_def, DecoratedTree.pathBigQ_def]
    exact (Finset.prod_eq_one fun ε _ ↦
      (T.subTree X hX_sub hX_ne).tree.incDec_inr (.inl α) ε.2.1 ε.2.2).trans
      (Finset.prod_eq_one fun ε _ ↦ T.tree.incDec_inr α.1 ε.2.1 ε.2.2).symm

/-- Interior complementary product $Q^*(\gamma)$ is preserved when passing from `T` to
$\mathcal{T}_X$ for paths between `0`-cells of $\mathcal{T}_X'$. -/
theorem pathQStar_subTree (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    (x y : T.SubTreeVert X ⊕ { α : A // α ∈ X }) :
    (T.subTree X hX_sub hX_ne).tree.pathQStar
        ((T.subTree X hX_sub hX_ne).tree.uniquePath (T.subTreeOldIncl X x) (T.subTreeOldIncl X y)) =
      T.tree.pathQStar
        (T.tree.uniquePath (T.subTreePrimeIncl X x) (T.subTreePrimeIncl X y)) := by
  have hS := subTreeDecorated_uniquePath_old T X hX_sub hX_ne x y
  have hT := subTreePrime_uniquePath_map T X hX_sub hX_ne x y
  have hlenS : ((T.subTree X hX_sub hX_ne).tree.uniquePath
      (T.subTreeOldIncl X x) (T.subTreeOldIncl X y)).length =
      ((T.subTreePrime X hX_sub hX_ne).uniquePath x y).length :=
    (congrArg SimpleGraph.Walk.length hS).trans (SimpleGraph.Walk.length_map _ _)
  have hlenT : (T.tree.uniquePath (T.subTreePrimeIncl X x) (T.subTreePrimeIncl X y)).length =
      ((T.subTreePrime X hX_sub hX_ne).uniquePath x y).length :=
    (congrArg SimpleGraph.Walk.length hT).trans (SimpleGraph.Walk.length_map _ _)
  rw [DecoratedTree.pathQStar_def, DecoratedTree.pathQStar_def, hlenS, hlenT]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hvS : ((T.subTree X hX_sub hX_ne).tree.uniquePath
      (T.subTreeOldIncl X x) (T.subTreeOldIncl X y)).getVert i =
      T.subTreeOldIncl X (((T.subTreePrime X hX_sub hX_ne).uniquePath x y).getVert i) :=
    (congrArg (fun w ↦ SimpleGraph.Walk.getVert w i) hS).trans (SimpleGraph.Walk.getVert_map _ _ i)
  have hvT : (T.tree.uniquePath (T.subTreePrimeIncl X x) (T.subTreePrimeIncl X y)).getVert i =
      T.subTreePrimeIncl X (((T.subTreePrime X hX_sub hX_ne).uniquePath x y).getVert i) :=
    (congrArg (fun w ↦ SimpleGraph.Walk.getVert w i) hT).trans (SimpleGraph.Walk.getVert_map _ _ i)
  rw [hvS, hvT]; exact T.pathBigQ_subTree X hX_sub hX_ne x y _

/-- Arrow-to-arrow specialization $Q^*_{\mathcal{T}_X}(\gamma_{\alpha, \beta}) =
Q^*_{\mathcal{T}}(\gamma_{\alpha, \beta})$ for $\alpha, \beta \in X$. -/
theorem pathQStar_subTree_inr (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty) (α β : { α : A // α ∈ X }) :
    (T.subTree X hX_sub hX_ne).tree.pathQStar
        ((T.subTree X hX_sub hX_ne).tree.uniquePath (.inr (.inl α)) (.inr (.inl β))) =
      T.tree.pathQStar (T.tree.uniquePath (.inr α.1) (.inr β.1)) :=
  T.pathQStar_subTree X hX_sub hX_ne (.inr α) (.inr β)

/-- Path-multiplicity weights $x_{u, \alpha}$ to arrows $\alpha \in X$ are preserved in
$\mathcal{T}_X$ for all `0`-cells $u$ of $\mathcal{T}_X'$. -/
theorem xVal_subTree (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    (x : T.SubTreeVert X ⊕ { α : A // α ∈ X }) (α : { α : A // α ∈ X })
    (hx' : T.subTreeOldIncl X x ≠ .inr (.inl α)) (hx : T.subTreePrimeIncl X x ≠ .inr α.1) :
    (T.subTree X hX_sub hX_ne).tree.xVal (T.subTreeOldIncl X x) (.inl α) hx' =
      T.tree.xVal (T.subTreePrimeIncl X x) α.1 hx := by
  classical
  rw [DecoratedTree.xVal_eq_f_mul_prod_support, DecoratedTree.xVal_eq_f_mul_prod_support,
    T.subTree_f_inl]; congr 1
  let UP := (Set.toFinite { u : T.SubTreeVert X ⊕ { α : A // α ∈ X } |
    u ∈ ((T.subTreePrime X hX_sub hX_ne).uniquePath x (.inr α)).support }).toFinset
  have hS_supp : (Set.toFinite { u | u ∈ ((T.subTree X hX_sub hX_ne).tree.uniquePath
      (T.subTreeOldIncl X x) (.inr (.inl α))).support }).toFinset =
      UP.image (T.subTreeOldIncl X) := by
    ext u; simp only [UP, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image]
    exact (congrArg (u ∈ ·)
      (support_subTreeDecorated_uniquePath_old T X hX_sub hX_ne x (.inr α))).to_iff.trans
      List.mem_map
  have hT_supp : (Set.toFinite { u | u ∈ (T.tree.uniquePath
      (T.subTreePrimeIncl X x) (.inr α.1)).support }).toFinset =
      UP.image (T.subTreePrimeIncl X) := by
    ext u; simp only [UP, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image]
    exact (congrArg (u ∈ ·)
      (support_subTreePrime_uniquePath T X hX_sub hX_ne x (.inr α))).to_iff.trans List.mem_map
  rw [hS_supp, hT_supp, Finset.prod_image (fun _ _ _ _ h ↦ T.subTreeOldIncl_injective X h),
    Finset.prod_image (fun _ _ _ _ h ↦ T.subTreePrimeIncl_injective X h)]
  exact Finset.prod_congr rfl fun u _ ↦ T.pathBigQ_subTree X hX_sub hX_ne x (.inr α) u

/-- When $X = \mathcal{A} \setminus \mathcal{A}_0$, every vertex $v$ of $\mathcal{T}_X'$ has the
same cell multiplicity $N_v$ in $\mathcal{T}_X$ as in `T`. -/
theorem mult_subTree_nonZeroArrows_inl (T : PseudoRootedTree V A)
    (h_ne : T.tree.nonZeroArrows.Nonempty) (v : T.SubTreeVert T.tree.nonZeroArrows) :
    (T.subTree T.tree.nonZeroArrows (Finset.Subset.refl _) h_ne).tree.mult (.inl v) =
      T.tree.mult (.inl v.1) := by
  let S := (T.subTree T.tree.nonZeroArrows (Finset.Subset.refl _) h_ne).tree
  rw [S.mult_eq_sum_nonZeroArrows (S.isZeroCell_inl v),
    T.tree.mult_eq_sum_nonZeroArrows (T.tree.isZeroCell_inl v.1)]; symm
  refine Finset.sum_bij
    (fun α _ ↦ ⟨.inl α, T.inl_mem_nonZeroArrows_subTree _ (Finset.Subset.refl _) h_ne α⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ heq ↦ Sum.inl.inj (congrArg Subtype.val heq))
    (fun a _ ↦ let ⟨α, hα⟩ :=
      (T.mem_nonZeroArrows_subTree_iff _ (Finset.Subset.refl _) h_ne a.1).mp a.2
      ⟨α, Finset.mem_attach _ _, Subtype.ext hα.symm⟩)
    (fun α _ ↦ (T.xVal_subTree _ (Finset.Subset.refl _) h_ne (.inl v) α
      Sum.inl_ne_inr Sum.inl_ne_inr).symm)

/-- Every `0`-cell of $\mathcal{T}_X$ either comes from $\mathcal{T}_X'$ via `subTreeOldIncl` or is
an added $0$-decorated arrow `.inr (.inr w)` at a vertex $w$ with $b_w \neq 1$. -/
theorem subTree_cell_old_or_added (T : PseudoRootedTree V A) (X : Finset A)
    (x : T.SubTreeVert X ⊕
      ({ α : A // α ∈ X } ⊕ { v : T.SubTreeVert X // T.subTreeCoeff X v ≠ 1 })) :
    (∃ y : T.SubTreeVert X ⊕ { α : A // α ∈ X }, T.subTreeOldIncl X y = x) ∨
      ∃ w : { v : T.SubTreeVert X // T.subTreeCoeff X v ≠ 1 }, x = .inr (.inr w) :=
  (subTreeCell_old_or_added T X x).imp_left (Exists.imp fun _ h ↦ h.symm)

@[simp] theorem subTree_adj_added_right_iff (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    (x : T.SubTreeVert X ⊕
      ({ α : A // α ∈ X } ⊕ { v : T.SubTreeVert X // T.subTreeCoeff X v ≠ 1 }))
    (w : { v : T.SubTreeVert X // T.subTreeCoeff X v ≠ 1 }) :
    (T.subTree X hX_sub hX_ne).tree.graph.Adj x (.inr (.inr w)) ↔ x = .inl w.1 :=
  (SimpleGraph.adj_comm _ _ _).trans (T.subTree_adj_added_iff X hX_sub hX_ne w x)

/-- Support of the unique path in $\mathcal{T}_X$ between `0`-cells coming from $\mathcal{T}_X'$. -/
theorem support_subTree_uniquePath_old (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    (x y : T.SubTreeVert X ⊕ { α : A // α ∈ X }) :
    ((T.subTree X hX_sub hX_ne).tree.uniquePath
      (T.subTreeOldIncl X x) (T.subTreeOldIncl X y)).support =
      ((T.subTreePrime X hX_sub hX_ne).uniquePath x y).support.map (T.subTreeOldIncl X) :=
  support_subTreeDecorated_uniquePath_old T X hX_sub hX_ne x y

/-- Support of the unique path in `T` between `0`-cells of $\mathcal{T}_X'$. -/
theorem support_subTreePrimeIncl_uniquePath (T : PseudoRootedTree V A) (X : Finset A)
    (hX_sub : X ⊆ T.tree.nonZeroArrows) (hX_ne : X.Nonempty)
    (x y : T.SubTreeVert X ⊕ { α : A // α ∈ X }) :
    (T.tree.uniquePath (T.subTreePrimeIncl X x) (T.subTreePrimeIncl X y)).support =
      ((T.subTreePrime X hX_sub hX_ne).uniquePath x y).support.map (T.subTreePrimeIncl X) :=
  support_subTreePrime_uniquePath T X hX_sub hX_ne x y

end SubTreeConstruction

end PseudoRootedTree

end Papers.arxiv_2409_11559
