module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "On the treewidth of
   generalized q-Kneser graphs", arXiv:2405.11584 (v1), https://arxiv.org/abs/2405.11584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import TauCeti.Combinatorics.SimpleGraph.BranchComponents

/-!
# Tree-Decomposition Branch Properties

Formalizes the structural properties of tree-decomposition branches outside a bag $B_t$ and the
bag-propagation lemmas from Klaus Metsch, "On the treewidth of generalized $q$-Kneser graphs"
(`arXiv:2405.11584v1`), Section 4, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.11584».existsUnique_connectedComponent_compl_bag`: for any vertex
  $v \notin B_t$, $T \setminus \{t\}$ has a unique connected component containing a tree node
  whose bag contains $v$.
* `Papers.«arxiv-2405.11584».treeBranchSet`, `treeBranchSet_def`, `mem_treeBranchSet_iff`,
  `notMem_treeBranchSet_self`: the vertex set $T_t(v)$ of that unique component in
  $T \setminus \{t\}$.
* `Papers.«arxiv-2405.11584».graphBranchSet`, `graphBranchSet_def`, `mem_graphBranchSet_iff`:
  the union $\Gamma_t(v) = \bigcup_{s \in T_t(v)} B_s$ of bags over $T_t(v)$.
* `Papers.«arxiv-2405.11584».adj_mem_graphBranchSet`: if $v \notin B_t$ and $v \sim w$, then
  $w \in \Gamma_t(v)$.
* `Papers.«arxiv-2405.11584».treeBranchSet_eq_of_adj`, `graphBranchSet_eq_of_adj`: if
  $v, w \notin B_t$ and $v \sim w$, then $T_t(v) = T_t(w)$ and $\Gamma_t(v) = \Gamma_t(w)$.
* `Papers.«arxiv-2405.11584».treeBranchSet_eq_of_reachable_compl`,
  `mem_graphBranchSet_of_reachable_compl`, `adj_mem_graphBranchSet_of_reachable_compl`:
  component-level invariance and neighborhood inclusion in $\Gamma_t(v)$ for vertices reachable
  from $v$ in $\Gamma \setminus B_t$.
* `Papers.«arxiv-2405.11584».exists_adj_subset_bag_of_subset_graphBranchSet`,
  `mem_bag_of_adj_of_mem_treeBranchSet`, `mem_treeBranchSet_of_mem_bag_of_notMem_adj`:
  bag-propagation lemmas into the unique neighbor of $t$ in $T_t(v)$.

## Source correspondence

* Section 4 (The treewidth of $K_q(4, 2, 1)$): `existsUnique_connectedComponent_compl_bag`,
  `treeBranchSet`, `graphBranchSet`, `adj_mem_graphBranchSet`, `treeBranchSet_eq_of_adj`,
  `graphBranchSet_eq_of_adj`, `treeBranchSet_eq_of_reachable_compl`,
  `mem_graphBranchSet_of_reachable_compl`, `adj_mem_graphBranchSet_of_reachable_compl`,
  `exists_adj_subset_bag_of_subset_graphBranchSet`, `mem_bag_of_adj_of_mem_treeBranchSet`,
  `mem_treeBranchSet_of_mem_bag_of_notMem_adj`.
-/

public section

namespace Papers.arxiv_2405_11584

section TreeProperties

variable {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I} {B : I → Set V}

private lemma reachable_compl_of_mem_bag
    (hTD : G.IsTreeDecomposition T B) {t : I} {v : V} (hv : v ∉ B t)
    {u₁ u₂ : I} (hu₁ : u₁ ≠ t) (hu₂ : u₂ ≠ t) (hv₁ : v ∈ B u₁) (hv₂ : v ∈ B u₂) :
    (T.induce ({t}ᶜ : Set I)).Reachable ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ := by
  have hsub : {i : I | v ∈ B i} ⊆ ({t}ᶜ : Set I) := fun i hiB hit ↦ hv (hit ▸ hiB)
  obtain ⟨p⟩ := hTD.preconnected_fiber v ⟨u₁, hv₁⟩ ⟨u₂, hv₂⟩
  exact SimpleGraph.Reachable.map (T.induceHomOfLE hsub).toHom ⟨p⟩

/-- For any tree decomposition `(T, B)` of `G`, any tree node `t`, and any vertex `v ∉ B t`, the
graph `T \ {t}` has a unique connected component containing a tree node whose bag contains `v`. -/
theorem existsUnique_connectedComponent_compl_bag
    (hTD : G.IsTreeDecomposition T B) {t : I} {v : V} (hv : v ∉ B t) :
    ∃! C : (T.induce ({t}ᶜ : Set I)).ConnectedComponent,
      ∃ s : ↥({t}ᶜ : Set I), s ∈ C.supp ∧ v ∈ B s.1 := by
  obtain ⟨u, huB⟩ := hTD.exists_mem_of_vertex v
  have hut : u ≠ t := fun h ↦ hv (h ▸ huB)
  let u' : ↥({t}ᶜ : Set I) := ⟨u, hut⟩
  refine ⟨(T.induce ({t}ᶜ : Set I)).connectedComponentMk u', ⟨u', rfl, huB⟩, ?_⟩
  rintro C ⟨⟨s, hst⟩, hsC, hsB⟩
  rw [← hsC, SimpleGraph.ConnectedComponent.eq]
  exact reachable_compl_of_mem_bag hTD hv hst hut hsB huB

/-- The vertex set $T_t(v)$ of the unique connected component of `T \ {t}` containing a tree node
whose bag contains `v`. -/
@[expose] def treeBranchSet (T : SimpleGraph I) (B : I → Set V) (t : I) (v : V) : Set I :=
  {s : I | ∃ hs : s ≠ t, ∃ u : I, ∃ hu : u ≠ t,
    v ∈ B u ∧ (T.induce ({t}ᶜ : Set I)).Reachable ⟨u, hu⟩ ⟨s, hs⟩}

/-- Definitional expansion of `treeBranchSet`. -/
theorem treeBranchSet_def (T : SimpleGraph I) (B : I → Set V) (t : I) (v : V) :
    treeBranchSet T B t v = {s : I | ∃ hs : s ≠ t, ∃ u : I, ∃ hu : u ≠ t,
      v ∈ B u ∧ (T.induce ({t}ᶜ : Set I)).Reachable ⟨u, hu⟩ ⟨s, hs⟩} :=
  rfl

/-- Membership characterization for `treeBranchSet`. -/
@[simp, grind =]
theorem mem_treeBranchSet_iff (T : SimpleGraph I) (B : I → Set V) (t s : I) (v : V) :
    s ∈ treeBranchSet T B t v ↔
      ∃ hs : s ≠ t, ∃ u : I, ∃ hu : u ≠ t,
        v ∈ B u ∧ (T.induce ({t}ᶜ : Set I)).Reachable ⟨u, hu⟩ ⟨s, hs⟩ :=
  Iff.rfl

/-- The deleted tree node `t` never belongs to `treeBranchSet T B t v`. -/
theorem notMem_treeBranchSet_self (T : SimpleGraph I) (B : I → Set V) (t : I) (v : V) :
    t ∉ treeBranchSet T B t v := by
  rintro ⟨ht, _⟩
  exact ht rfl

private lemma reachable_compl_of_mem_bag_mem_treeBranchSet
    (hTD : G.IsTreeDecomposition T B) {t u s : I} {v : V}
    (hv : v ∉ B t) (hvu : v ∈ B u) (hs : s ∈ treeBranchSet T B t v) :
    ∃ (hu : u ≠ t) (hs_ne : s ≠ t),
      (T.induce ({t}ᶜ : Set I)).Reachable ⟨u, hu⟩ ⟨s, hs_ne⟩ := by
  have hu : u ≠ t := fun h ↦ hv (h ▸ hvu)
  obtain ⟨hs_ne, u₀, hu₀, hvu₀, hreach⟩ := hs
  exact ⟨hu, hs_ne, (reachable_compl_of_mem_bag hTD hv hu hu₀ hvu hvu₀).trans hreach⟩

private lemma reachable_compl_of_mem_treeBranchSet
    (hTD : G.IsTreeDecomposition T B) {t s₁ s₂ : I} {v : V}
    (hv : v ∉ B t) (hs₁ : s₁ ∈ treeBranchSet T B t v) (hs₂ : s₂ ∈ treeBranchSet T B t v) :
    ∃ (h₁ : s₁ ≠ t) (h₂ : s₂ ≠ t),
      (T.induce ({t}ᶜ : Set I)).Reachable ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ := by
  obtain ⟨h₁, u₁, hu₁, hvu₁, hr₁⟩ := hs₁
  obtain ⟨h₂, u₂, hu₂, hvu₂, hr₂⟩ := hs₂
  exact ⟨h₁, h₂, hr₁.symm.trans ((reachable_compl_of_mem_bag hTD hv hu₁ hu₂ hvu₁ hvu₂).trans hr₂)⟩

/-- The union $\Gamma_t(v) = \bigcup_{s \in T_t(v)} B_s$ of bags over the unique component
$T_t(v)$ of `T \ {t}` associated with `v ∉ B t`. -/
@[expose] def graphBranchSet (T : SimpleGraph I) (B : I → Set V) (t : I) (v : V) : Set V :=
  ⋃ s ∈ treeBranchSet T B t v, B s

/-- Definitional expansion of `graphBranchSet`. -/
theorem graphBranchSet_def (T : SimpleGraph I) (B : I → Set V) (t : I) (v : V) :
    graphBranchSet T B t v = ⋃ s ∈ treeBranchSet T B t v, B s :=
  rfl

/-- Membership characterization for `graphBranchSet`. -/
@[simp, grind =]
theorem mem_graphBranchSet_iff (T : SimpleGraph I) (B : I → Set V) (t : I) (v x : V) :
    x ∈ graphBranchSet T B t v ↔ ∃ s ∈ treeBranchSet T B t v, x ∈ B s := by
  rw [graphBranchSet_def, Set.mem_iUnion₂]
  exact exists_congr fun _ ↦ exists_prop

/-- If `v ∉ B t` and `G.Adj v w`, then `w ∈ graphBranchSet T B t v`. -/
theorem adj_mem_graphBranchSet
    (hTD : G.IsTreeDecomposition T B) {t : I} {v w : V}
    (hv : v ∉ B t) (hadj : G.Adj v w) :
    w ∈ graphBranchSet T B t v := by
  obtain ⟨s, hvs, hws⟩ := hTD.exists_bag_of_adj hadj
  have hst : s ≠ t := fun h ↦ hv (h ▸ hvs)
  exact (mem_graphBranchSet_iff T B t v w).mpr
    ⟨s, (mem_treeBranchSet_iff T B t s v).mpr ⟨hst, s, hst, hvs, .refl _⟩, hws⟩

/-- If `v, w ∉ B t` and `G.Adj v w`, then `treeBranchSet T B t v = treeBranchSet T B t w`. -/
theorem treeBranchSet_eq_of_adj
    (hTD : G.IsTreeDecomposition T B) {t : I} {v w : V}
    (hv : v ∉ B t) (hw : w ∉ B t) (hadj : G.Adj v w) :
    treeBranchSet T B t v = treeBranchSet T B t w := by
  obtain ⟨u, hvu, hwu⟩ := hTD.exists_bag_of_adj hadj
  ext s
  constructor
  · intro hs
    obtain ⟨hu, hs_ne, hreach⟩ := reachable_compl_of_mem_bag_mem_treeBranchSet hTD hv hvu hs
    exact (mem_treeBranchSet_iff T B t s w).mpr ⟨hs_ne, u, hu, hwu, hreach⟩
  · intro hs
    obtain ⟨hu, hs_ne, hreach⟩ := reachable_compl_of_mem_bag_mem_treeBranchSet hTD hw hwu hs
    exact (mem_treeBranchSet_iff T B t s v).mpr ⟨hs_ne, u, hu, hvu, hreach⟩

/-- If `v, w ∉ B t` and `G.Adj v w`, then `graphBranchSet T B t v = graphBranchSet T B t w`. -/
theorem graphBranchSet_eq_of_adj
    (hTD : G.IsTreeDecomposition T B) {t : I} {v w : V}
    (hv : v ∉ B t) (hw : w ∉ B t) (hadj : G.Adj v w) :
    graphBranchSet T B t v = graphBranchSet T B t w := by
  simp only [graphBranchSet_def, treeBranchSet_eq_of_adj hTD hv hw hadj]

/-- If `x` is reachable from `v` in `G.induce (B t)ᶜ`, then
`treeBranchSet T B t v = treeBranchSet T B t x`. -/
theorem treeBranchSet_eq_of_reachable_compl
    (hTD : G.IsTreeDecomposition T B) {t : I} {v x : V}
    (hv : v ∉ B t) (hx : x ∉ B t)
    (hreach : (G.induce (B t)ᶜ).Reachable ⟨v, hv⟩ ⟨x, hx⟩) :
    treeBranchSet T B t v = treeBranchSet T B t x := by
  obtain ⟨p⟩ := hreach
  have hwalk : ∀ {a b : ↥(B t)ᶜ},
      (G.induce (B t)ᶜ).Walk a b → treeBranchSet T B t a.1 = treeBranchSet T B t b.1 := by
    intro a b q
    induction q with
    | nil => rfl
    | @cons a₁ a₂ _ hadj _ ih =>
      exact (treeBranchSet_eq_of_adj hTD a₁.2 a₂.2 hadj).trans ih
  exact hwalk p

/-- Every vertex `x` in the same connected component of `G.induce (B t)ᶜ` as `v` belongs to
`graphBranchSet T B t v`. -/
theorem mem_graphBranchSet_of_reachable_compl
    (hTD : G.IsTreeDecomposition T B) {t : I} {v x : V}
    (hv : v ∉ B t) (hx : x ∉ B t)
    (hreach : (G.induce (B t)ᶜ).Reachable ⟨v, hv⟩ ⟨x, hx⟩) :
    x ∈ graphBranchSet T B t v := by
  obtain ⟨s, hxs⟩ := hTD.exists_mem_of_vertex x
  have hst : s ≠ t := fun h ↦ hx (h ▸ hxs)
  have hsx : s ∈ treeBranchSet T B t x :=
    (mem_treeBranchSet_iff T B t s x).mpr ⟨hst, s, hst, hxs, .refl _⟩
  rw [← treeBranchSet_eq_of_reachable_compl hTD hv hx hreach] at hsx
  exact (mem_graphBranchSet_iff T B t v x).mpr ⟨s, hsx, hxs⟩

/-- Every neighbor `y` in `G` of a vertex `x` reachable from `v` in `G.induce (B t)ᶜ` belongs to
`graphBranchSet T B t v`. -/
theorem adj_mem_graphBranchSet_of_reachable_compl
    (hTD : G.IsTreeDecomposition T B) {t : I} {v x y : V}
    (hv : v ∉ B t) (hx : x ∉ B t)
    (hreach : (G.induce (B t)ᶜ).Reachable ⟨v, hv⟩ ⟨x, hx⟩) (hadj : G.Adj x y) :
    y ∈ graphBranchSet T B t v := by
  have hy := adj_mem_graphBranchSet hTD hx hadj
  rwa [graphBranchSet_def, ← treeBranchSet_eq_of_reachable_compl hTD hv hx hreach] at hy

private lemma mem_bag_of_adj_of_reachable_compl
    (hTD : G.IsTreeDecomposition T B) {t s i : I} (hadj : T.Adj t s) (hi : i ≠ t)
    (hreach : (T.induce ({t}ᶜ : Set I)).Reachable ⟨s, hadj.ne.symm⟩ ⟨i, hi⟩)
    {u : V} (hut : u ∈ B t) (hui : u ∈ B i) :
    u ∈ B s := by
  obtain ⟨p, hp, _⟩ := hTD.isTree.existsUnique_path t i
  cases p with
  | nil => exact absurd rfl hi
  | @cons _ s₁ _ hadj₁ p₁ =>
    have hnodup : (t :: p₁.support).Nodup := hp.support_nodup
    have ht_notMem : t ∉ p₁.support := (List.nodup_cons.mp hnodup).1
    have hs₁ : s₁ ≠ t := fun h ↦ ht_notMem (h ▸ p₁.start_mem_support)
    let p₁' : (T.induce ({t}ᶜ : Set I)).Walk ⟨s₁, hs₁⟩ ⟨i, hi⟩ :=
      p₁.induce ({t}ᶜ : Set I) fun z hz hzt ↦ ht_notMem (hzt ▸ hz)
    have hreach_s₁s : (T.induce ({t}ᶜ : Set I)).Reachable ⟨s₁, hs₁⟩ ⟨s, hadj.ne.symm⟩ :=
      SimpleGraph.Reachable.trans ⟨p₁'⟩ hreach.symm
    have hcomp_eq :
        TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hTD.isTree t ⟨s₁, hadj₁⟩ =
          TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hTD.isTree t ⟨s, hadj⟩ := by
      simp only [TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply,
        SimpleGraph.ConnectedComponent.eq]
      exact hreach_s₁s
    have hs₁s : s₁ = s :=
      congrArg Subtype.val
        ((TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hTD.isTree t).injective hcomp_eq)
    have hs_supp : s ∈ (SimpleGraph.Walk.cons hadj₁ p₁).support :=
      List.mem_cons_of_mem t (hs₁s ▸ p₁.start_mem_support)
    exact (hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp
      (hTD.preconnected_fiber u) hut hui hp) hs_supp

/-- Bag-propagation lemma: if `v ∉ B t` and `E ⊆ B t` is contained in `graphBranchSet T B t v`,
then the unique neighbor `s` of `t` in `treeBranchSet T B t v` satisfies `E ⊆ B s`. -/
theorem exists_adj_subset_bag_of_subset_graphBranchSet
    (hTD : G.IsTreeDecomposition T B) {t : I} {v : V} (hv : v ∉ B t)
    {E : Set V} (hEt : E ⊆ B t) (hEbranch : E ⊆ graphBranchSet T B t v) :
    ∃ s : I, T.Adj t s ∧ s ∈ treeBranchSet T B t v ∧ E ⊆ B s := by
  classical
  obtain ⟨u₀, hu₀B⟩ := hTD.exists_mem_of_vertex v
  have hu₀ : u₀ ≠ t := fun h ↦ hv (h ▸ hu₀B)
  let K : (T.induce ({t}ᶜ : Set I)).ConnectedComponent :=
    (T.induce ({t}ᶜ : Set I)).connectedComponentMk ⟨u₀, hu₀⟩
  let nbr := (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hTD.isTree t).symm K
  let s : I := nbr.1
  have hadj : T.Adj t s := nbr.2
  have hst : s ≠ t := hadj.ne.symm
  have hcomp_eq :
      (T.induce ({t}ᶜ : Set I)).connectedComponentMk ⟨s, hst⟩ = K := by
    have happ := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hTD.isTree t nbr
    rw [Equiv.apply_symm_apply] at happ
    exact happ.symm
  have hreach_u₀s : (T.induce ({t}ᶜ : Set I)).Reachable ⟨u₀, hu₀⟩ ⟨s, hst⟩ :=
    (SimpleGraph.ConnectedComponent.eq.mp hcomp_eq).symm
  have hs_mem : s ∈ treeBranchSet T B t v :=
    (mem_treeBranchSet_iff T B t s v).mpr ⟨hst, u₀, hu₀, hu₀B, hreach_u₀s⟩
  refine ⟨s, hadj, hs_mem, fun e heE ↦ ?_⟩
  obtain ⟨i, hi_mem, hei⟩ := (mem_graphBranchSet_iff T B t v e).mp (hEbranch heE)
  obtain ⟨hst', hi_ne, hreach_si⟩ :=
    reachable_compl_of_mem_treeBranchSet hTD hv hs_mem hi_mem
  exact mem_bag_of_adj_of_reachable_compl hTD hadj hi_ne hreach_si (hEt heE) hei

/-- If `T.Adj t s` with `s ∈ treeBranchSet T B t v` and `v ∉ B t`, then every tree node `i` whose
bag contains `v` shares all elements of `B t ∩ B i` with `B s`. -/
theorem mem_bag_of_adj_of_mem_treeBranchSet
    (hTD : G.IsTreeDecomposition T B) {t s : I} (hadj : T.Adj t s)
    {v : V} (hv : v ∉ B t) (hs_mem : s ∈ treeBranchSet T B t v)
    {i : I} (hvi : v ∈ B i) :
    ∀ u : V, u ∈ B t → u ∈ B i → u ∈ B s := by
  have hi_ne : i ≠ t := fun h ↦ hv (h ▸ hvi)
  have hi_mem : i ∈ treeBranchSet T B t v :=
    (mem_treeBranchSet_iff T B t i v).mpr ⟨hi_ne, i, hi_ne, hvi, .refl _⟩
  obtain ⟨_, hi_ne', hreach_si⟩ :=
    reachable_compl_of_mem_treeBranchSet hTD hv hs_mem hi_mem
  exact fun u hut hui ↦ mem_bag_of_adj_of_reachable_compl hTD hadj hi_ne' hreach_si hut hui

/-- If `T.Adj t s` with `s ∈ treeBranchSet T B t v`, `v ∉ B t`, and `v ∉ B s`, then any tree node
`i` whose bag contains `v` satisfies `i ≠ s` and `∀ u : V, u ∈ B t → u ∈ B i → u ∈ B s`. -/
theorem mem_treeBranchSet_of_mem_bag_of_notMem_adj
    (hTD : G.IsTreeDecomposition T B) {t s : I} (hadj : T.Adj t s)
    {v : V} (hv : v ∉ B t) (hs_mem : s ∈ treeBranchSet T B t v)
    (hvs : v ∉ B s) {i : I} (hvi : v ∈ B i) :
    i ≠ s ∧ ∀ u : V, u ∈ B t → u ∈ B i → u ∈ B s :=
  ⟨fun h ↦ hvs (h ▸ hvi), mem_bag_of_adj_of_mem_treeBranchSet hTD hadj hv hs_mem hvi⟩

end TreeProperties

end Papers.arxiv_2405_11584
