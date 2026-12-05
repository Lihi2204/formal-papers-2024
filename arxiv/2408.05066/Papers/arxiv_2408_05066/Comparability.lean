module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "A note on
   semi-transitivity of Mycielski graphs", arXiv:2408.05066, https://arxiv.org/abs/2408.05066.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05066.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Colorability, Comparability Graphs, and Semi-Transitivity

Develops the relationship between proper graph colorings, comparability graphs, bipartiteness,
triangle-freeness, and semi-transitivity on arbitrary (possibly empty or infinite) vertex types:

1. **Coloring orientations (`coloringToDigraph`)**: directing edges strictly upward along a proper
   `Fin n`-coloring produces an acyclic orientation in which every directed path has length
   strictly less than `n`. Consequently, every `2`-colorable (bipartite) graph admits a transitive
   orientation (`IsComparability`) and every `3`-colorable graph is semi-transitive.
2. **Comparability graphs (`IsComparability`)**: simple graphs admitting a transitive digraph
   orientation, characterized equivalently by strict partial orders (`IsStrictOrder`) and partial
   orders (`IsPartialOrder`) on `V`, closed under induced embeddings, induced subgraphs, and
   graph isomorphisms, and always semi-transitive.
3. **Triangle-free comparability dichotomy (`IsComparability.isBipartite_iff_cliqueFree_three`)**:
   every bipartite simple graph is triangle-free, and conversely every triangle-free comparability
   graph is bipartite via sink vs. non-sink coloring of a transitive orientation.

## Main declarations

- `coloringToDigraph`, `isBipartite_colorable_three`, `isBipartite_isSemiTransitive`,
  `colorable_isSemiTransitive_of_le_three`, `colorable_isSemiTransitive_three`
- `IsComparability`, `isComparability_tfae`, `IsComparability.isSemiTransitive`,
  `IsComparability.of_embedding`, `IsComparability.induce`, `iso_isComparability_iff`
- `isBipartite_isComparability`, `isBipartite_cliqueFree_three`,
  `IsComparability.isBipartite_of_cliqueFree_three`,
  `IsComparability.isBipartite_iff_cliqueFree_three`

## Source correspondence

- `main.tex` (`arXiv:2408.05066`):
  - Section 1, line 65 (`3`-colorable graphs and comparability graphs are semi-transitive):
    `colorable_isSemiTransitive_three`, `colorable_isSemiTransitive_of_le_three`,
    `IsComparability`, `IsComparability.isSemiTransitive`.
  - Section 1.1, line 187 (comparability graphs and bipartiteness under Mycielskians):
    `isComparability_iff_exists_isStrictOrder`, `isComparability_iff_exists_isPartialOrder`,
    `isComparability_tfae`, `isBipartite_isComparability`, `isBipartite_cliqueFree_three`,
    `IsComparability.isBipartite_of_cliqueFree_three`,
    `IsComparability.isBipartite_iff_cliqueFree_three`.
  - Section 2, line 235 (bipartite graphs admit transitive orientations with longest directed
    path of length at most `1`): `coloringToDigraph`,
    `isBipartite_exists_isOrientationOf_isTransitive`, `isBipartite_isSemiTransitive`.
-/

public section

namespace Papers.arxiv_2408_05066

open Function

section ColoringOrientations

variable {V : Type*}

/-- The digraph orientation of `G` induced by a proper `n`-coloring `c`, directing each edge
from smaller color to larger color. -/
def coloringToDigraph {G : SimpleGraph V} {n : ℕ} (c : G.Coloring (Fin n)) : Digraph V where
  Adj u v := G.Adj u v ∧ c u < c v

/-- Definitional unfolding of `coloringToDigraph`. -/
lemma coloringToDigraph_def {G : SimpleGraph V} {n : ℕ} (c : G.Coloring (Fin n)) :
    coloringToDigraph c = ⟨fun u v ↦ G.Adj u v ∧ c u < c v⟩ := by rfl

/-- Adjacency characterization for `coloringToDigraph`. -/
@[simp, grind =] theorem coloringToDigraph_adj {G : SimpleGraph V} {n : ℕ}
    (c : G.Coloring (Fin n)) (u v : V) :
    (coloringToDigraph c).Adj u v ↔ G.Adj u v ∧ c u < c v := .rfl

/-- `coloringToDigraph c` is an orientation of `G`. -/
theorem coloringToDigraph_isOrientationOf {G : SimpleGraph V} {n : ℕ}
    (c : G.Coloring (Fin n)) : (coloringToDigraph c).IsOrientationOf G := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext u v
    simp only [Digraph.inf_adj, Digraph.reverse_adj, coloringToDigraph_adj, Digraph.bot_adj,
      iff_false]
    rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    exact lt_asymm h1 h2
  · ext u v
    simp only [Digraph.sup_adj, Digraph.reverse_adj, coloringToDigraph_adj]
    refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1.symm), fun huv ↦ ?_⟩
    rcases lt_or_gt_of_ne (c.valid huv) with hlt | hgt
    · exact .inl ⟨huv, hlt⟩
    · exact .inr ⟨huv.symm, hgt⟩

/-- `coloringToDigraph c` is always acyclic. -/
theorem coloringToDigraph_isAcyclic {G : SimpleGraph V} {n : ℕ}
    (c : G.Coloring (Fin n)) : (coloringToDigraph c).IsAcyclic := by
  have hlt : ∀ {u v : V}, Relation.TransGen (coloringToDigraph c).Adj u v → c u < c v := by
    intro u v huv
    induction huv with
    | single hadj => exact ((coloringToDigraph_adj c _ _).mp hadj).2
    | tail _ hadj ih => exact ih.trans ((coloringToDigraph_adj c _ _).mp hadj).2
  exact Digraph.isAcyclic_iff.mpr fun v hv ↦ lt_irrefl (c v) (hlt hv)

/-- Along any directed walk in `coloringToDigraph c`, the color value increases by at least the
walk index. -/
theorem coloringToDigraph_path_val_ge {G : SimpleGraph V} {n : ℕ} (c : G.Coloring (Fin n))
    {k : ℕ} {v : Fin (k + 1) → V}
    (hstep : ∀ i : Fin k, (coloringToDigraph c).Adj (v i.castSucc) (v i.succ))
    (i : Fin (k + 1)) :
    (c (v 0)).val + i.val ≤ (c (v i)).val := by
  suffices h : ∀ m : ℕ, ∀ hm : m < k + 1, (c (v 0)).val + m ≤ (c (v ⟨m, hm⟩)).val from
    h i.val i.isLt
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have hm' : m < k := Nat.lt_of_succ_lt_succ hm
    have ih' := ih (Nat.lt_trans hm' (Nat.lt_succ_self k))
    have hadj := (coloringToDigraph_adj c _ _).mp (hstep ⟨m, hm'⟩)
    have hlt : (c (v ⟨m, hm'.trans (Nat.lt_succ_self k)⟩)).val < (c (v ⟨m + 1, hm⟩)).val :=
      hadj.2
    omega

/-- In `coloringToDigraph c` for a `Fin n`-coloring, every directed walk has length strictly
less than `n`. -/
theorem coloringToDigraph_path_length_lt {G : SimpleGraph V} {n : ℕ} (c : G.Coloring (Fin n))
    {k : ℕ} {v : Fin (k + 1) → V}
    (hstep : ∀ i : Fin k, (coloringToDigraph c).Adj (v i.castSucc) (v i.succ)) : k < n := by
  have hle := coloringToDigraph_path_val_ge c hstep (Fin.last k)
  have hlt := (c (v (Fin.last k))).isLt
  simp only [Fin.val_last] at hle
  omega

/-- For a proper `n`-coloring with `n ≤ 2`, `coloringToDigraph c` is transitive. -/
theorem coloringToDigraph_isTransitiveDigraph_of_le_two {G : SimpleGraph V} {n : ℕ} (hn : n ≤ 2)
    (c : G.Coloring (Fin n)) : IsTransitiveDigraph (coloringToDigraph c) := by
  rw [isTransitiveDigraph_iff]
  intro u v w huv hvw
  have h1 := ((coloringToDigraph_adj c _ _).mp huv).2
  have h2 := ((coloringToDigraph_adj c _ _).mp hvw).2
  have h3 := (c w).isLt
  omega

/-- For a proper `n`-coloring with `n ≤ 3`, `coloringToDigraph c` is semi-transitive. -/
theorem coloringToDigraph_isSemiTransitiveDigraph_of_le_three {G : SimpleGraph V} {n : ℕ}
    (hn : n ≤ 3) (c : G.Coloring (Fin n)) :
    IsSemiTransitiveDigraph (coloringToDigraph c) := by
  refine isSemiTransitiveDigraph_of_forall_path_length_le_two
    (coloringToDigraph_isAcyclic c) fun k v _ hstep ↦ ?_
  have hlt := coloringToDigraph_path_length_lt c hstep
  omega

/-- Every bipartite (`2`-colorable) graph is `3`-colorable. -/
theorem isBipartite_colorable_three {G : SimpleGraph V} (h : G.IsBipartite) : G.Colorable 3 :=
  h.mono (by decide)

/-- Every bipartite graph admits a transitive orientation in which every directed walk has length
at most `1`. -/
theorem isBipartite_exists_isOrientationOf_isTransitive {G : SimpleGraph V}
    (h : G.IsBipartite) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧ IsTransitiveDigraph D ∧
      IsSemiTransitiveDigraph D ∧
      ∀ (k : ℕ) (v : Fin (k + 1) → V),
        (∀ i : Fin k, D.Adj (v i.castSucc) (v i.succ)) → k ≤ 1 := by
  obtain ⟨c⟩ := h
  refine ⟨coloringToDigraph c, coloringToDigraph_isOrientationOf c,
    coloringToDigraph_isTransitiveDigraph_of_le_two le_rfl c,
    coloringToDigraph_isSemiTransitiveDigraph_of_le_three (by decide) c, fun k v hstep ↦ ?_⟩
  have hlt := coloringToDigraph_path_length_lt c hstep
  omega

/-- Every `n`-colorable simple graph with `n ≤ 3` admits a semi-transitive orientation in which
every directed walk has length at most `2`. -/
theorem colorable_exists_isSemiTransitive_of_le_three {G : SimpleGraph V} {n : ℕ} (hn : n ≤ 3)
    (h : G.Colorable n) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧ IsSemiTransitiveDigraph D ∧
      ∀ (k : ℕ) (v : Fin (k + 1) → V),
        (∀ i : Fin k, D.Adj (v i.castSucc) (v i.succ)) → k ≤ 2 := by
  obtain ⟨c⟩ := h
  refine ⟨coloringToDigraph c, coloringToDigraph_isOrientationOf c,
    coloringToDigraph_isSemiTransitiveDigraph_of_le_three hn c, fun k v hstep ↦ ?_⟩
  have hlt := coloringToDigraph_path_length_lt c hstep
  omega

/-- Every `n`-colorable simple graph with `n ≤ 3` is semi-transitive. -/
theorem colorable_isSemiTransitive_of_le_three {G : SimpleGraph V} {n : ℕ} (hn : n ≤ 3)
    (h : G.Colorable n) : IsSemiTransitive G := by
  obtain ⟨D, hDG, hDst, -⟩ := colorable_exists_isSemiTransitive_of_le_three hn h
  exact isSemiTransitive_iff.mpr ⟨D, hDG, hDst⟩

/-- Every `3`-colorable simple graph is semi-transitive. -/
theorem colorable_isSemiTransitive_three {G : SimpleGraph V} (h : G.Colorable 3) :
    IsSemiTransitive G :=
  colorable_isSemiTransitive_of_le_three le_rfl h

/-- Every bipartite (`2`-colorable) simple graph is semi-transitive. -/
theorem isBipartite_isSemiTransitive {G : SimpleGraph V} (h : G.IsBipartite) :
    IsSemiTransitive G :=
  colorable_isSemiTransitive_three (isBipartite_colorable_three h)

end ColoringOrientations

section Comparability

variable {V W : Type*}

/-- A simple graph `G` is a comparability graph if it admits a transitive digraph orientation. -/
def IsComparability (G : SimpleGraph V) : Prop :=
  ∃ D : Digraph V, D.IsOrientationOf G ∧ IsTransitiveDigraph D

/-- Definitional unfolding of `IsComparability`. -/
lemma isComparability_def (G : SimpleGraph V) :
    IsComparability G = ∃ D : Digraph V, D.IsOrientationOf G ∧ IsTransitiveDigraph D := by rfl

/-- Characterization of `IsComparability`. -/
@[grind =] theorem isComparability_iff {G : SimpleGraph V} :
    IsComparability G ↔ ∃ D : Digraph V, D.IsOrientationOf G ∧ IsTransitiveDigraph D := .rfl

/-- Every comparability graph is semi-transitive. -/
theorem IsComparability.isSemiTransitive {G : SimpleGraph V} (h : IsComparability G) :
    IsSemiTransitive G := by
  obtain ⟨D, hDG, hDt⟩ := h
  exact isSemiTransitive_iff.mpr
    ⟨D, hDG, hDt.isSemiTransitiveDigraph_of_isOriented hDG.isOriented⟩

/-- Every bipartite simple graph is a comparability graph. -/
theorem isBipartite_isComparability {G : SimpleGraph V} (h : G.IsBipartite) :
    IsComparability G := by
  obtain ⟨D, hDG, hDt, -⟩ := isBipartite_exists_isOrientationOf_isTransitive h
  exact ⟨D, hDG, hDt⟩

/-- The empty simple graph `⊥` is a comparability graph. -/
@[simp] theorem isComparability_bot : IsComparability (⊥ : SimpleGraph V) :=
  isBipartite_isComparability (SimpleGraph.IsBipartite.bot V)

/-- Every simple graph on a subsingleton vertex type is a comparability graph. -/
theorem isComparability_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    IsComparability G := by
  have hbot : G = ⊥ := by
    ext u v
    exact ⟨fun h ↦ (h.ne (Subsingleton.elim u v)).elim, False.elim⟩
  subst hbot
  exact isComparability_bot

/-- Pulling back along an induced simple-graph embedding preserves comparability. -/
theorem IsComparability.of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsComparability H) (f : G ↪g H) : IsComparability G := by
  obtain ⟨D, hDH, hDt⟩ := h
  exact ⟨digraphComap D f, digraphComap_isOrientationOf hDH f,
    hDt.of_embedding (digraphComapEmbedding D f.injective)⟩

/-- Every induced subgraph of a comparability graph is a comparability graph. -/
theorem IsComparability.induce {G : SimpleGraph V} (h : IsComparability G) (S : Set V) :
    IsComparability (G.induce S) :=
  h.of_embedding (SimpleGraph.Embedding.induce S)

/-- Graph isomorphisms preserve and reflect comparability. -/
theorem iso_isComparability_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsComparability G ↔ IsComparability H :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- A simple graph is a comparability graph if and only if it is the comparability graph of a
strict partial order (`IsStrictOrder`). -/
theorem isComparability_iff_exists_isStrictOrder {G : SimpleGraph V} :
    IsComparability G ↔
      ∃ lt : V → V → Prop, IsStrictOrder V lt ∧ ∀ u v : V, G.Adj u v ↔ lt u v ∨ lt v u := by
  constructor
  · rintro ⟨D, hDG, hDt⟩
    refine ⟨D.Adj, { irrefl := hDG.isLoopless, trans := fun _ _ _ huv hvw ↦ hDt.adj huv hvw },
      fun u v ↦ ?_⟩
    rw [← hDG.toSimpleGraphInclusive_eq]
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim hDG.isLoopless.ne_of_adj fun hvu ↦
      (hDG.isLoopless.ne_of_adj hvu).symm, h⟩⟩
  · rintro ⟨lt, hso, hadj⟩
    let D : Digraph V := ⟨lt⟩
    refine ⟨D, Digraph.isOrientationOf_iff.mpr ⟨Digraph.isOriented_iff.mpr
        fun u v huv hvu ↦ hso.irrefl u (hso.trans _ _ _ huv hvu), ?_⟩,
      isTransitiveDigraph_iff.mpr fun _ _ _ huv hvw ↦ hso.trans _ _ _ huv hvw⟩
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, hadj, D]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (fun h1 heq ↦ hso.irrefl u (heq ▸ h1))
      (fun h1 heq ↦ hso.irrefl v (heq ▸ h1)), h⟩⟩

/-- A simple graph is a comparability graph if and only if it is the comparability graph of a
partial order (`IsPartialOrder`). -/
theorem isComparability_iff_exists_isPartialOrder {G : SimpleGraph V} :
    IsComparability G ↔
      ∃ le : V → V → Prop, IsPartialOrder V le ∧
        ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ (le u v ∨ le v u) := by
  rw [isComparability_iff_exists_isStrictOrder]
  constructor
  · rintro ⟨lt, hso, hadj⟩
    let le : V → V → Prop := fun u v ↦ lt u v ∨ u = v
    refine ⟨le, ?_, fun u v ↦ ?_⟩
    · refine { refl := fun _ ↦ .inr rfl, trans := fun a b c hab hbc ↦ ?_, antisymm := ?_ }
      · rcases hab with hab | rfl
        · rcases hbc with hbc | rfl
          · exact .inl (hso.trans _ _ _ hab hbc)
          · exact .inl hab
        · exact hbc
      · intro a b hab hba
        rcases hab with hab | rfl
        · rcases hba with hba | rfl
          · exact (hso.irrefl a (hso.trans _ _ _ hab hba)).elim
          · rfl
        · rfl
    · rw [hadj u v]
      constructor
      · intro h
        exact ⟨h.elim (fun h1 heq ↦ hso.irrefl u (heq ▸ h1))
          (fun h1 heq ↦ hso.irrefl v (heq ▸ h1)),
          h.elim (fun h1 ↦ .inl (.inl h1)) (fun h1 ↦ .inr (.inl h1))⟩
      · rintro ⟨hne, (h | rfl) | (h | rfl)⟩
        · exact .inl h
        · exact (hne rfl).elim
        · exact .inr h
        · exact (hne rfl).elim
  · rintro ⟨le, hpo, hadj⟩
    let lt : V → V → Prop := fun u v ↦ le u v ∧ u ≠ v
    refine ⟨lt, { irrefl := fun _ h ↦ h.2 rfl, trans := fun a b c ⟨hab, hne1⟩ ⟨hbc, hne2⟩ ↦ ?_ },
      fun u v ↦ ?_⟩
    · refine ⟨hpo.trans _ _ _ hab hbc, fun hac ↦ ?_⟩
      subst hac
      exact hne1 (hpo.antisymm _ _ hab hbc)
    · rw [hadj u v]
      exact ⟨fun ⟨hne, h⟩ ↦ h.elim (fun h1 ↦ .inl ⟨h1, hne⟩) (fun h1 ↦ .inr ⟨h1, hne.symm⟩),
        fun h ↦ h.elim (fun ⟨h1, hne⟩ ↦ ⟨hne, .inl h1⟩) (fun ⟨h1, hne⟩ ↦ ⟨hne.symm, .inr h1⟩)⟩

/-- Three-way characterization of comparability graphs: transitive orientation, strict partial
order, and partial order. -/
theorem isComparability_tfae (G : SimpleGraph V) :
    List.TFAE
      [IsComparability G,
       ∃ lt : V → V → Prop, IsStrictOrder V lt ∧ ∀ u v : V, G.Adj u v ↔ lt u v ∨ lt v u,
       ∃ le : V → V → Prop, IsPartialOrder V le ∧
         ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ (le u v ∨ le v u)] := by
  tfae_have 1 ↔ 2 := isComparability_iff_exists_isStrictOrder
  tfae_have 1 ↔ 3 := isComparability_iff_exists_isPartialOrder
  tfae_finish

/-- Every bipartite simple graph is triangle-free (`G.CliqueFree 3`). -/
theorem isBipartite_cliqueFree_three {G : SimpleGraph V} (h : G.IsBipartite) :
    G.CliqueFree 3 := by
  classical
  obtain ⟨c⟩ := h
  intro s hs
  obtain ⟨a, b, d, hab, had, hbd, hs_eq⟩ := Finset.card_eq_three.mp hs.2
  have ha : a ∈ s := hs_eq ▸ by simp
  have hb : b ∈ s := hs_eq ▸ by simp
  have hd : d ∈ s := hs_eq ▸ by simp
  have h1 := c.valid (hs.1 ha hb hab)
  have h2 := c.valid (hs.1 ha hd had)
  have h3 := c.valid (hs.1 hb hd hbd)
  have hca := (c a).isLt
  have hcb := (c b).isLt
  have hcd := (c d).isLt
  omega

/-- Every triangle-free comparability graph is bipartite. -/
theorem IsComparability.isBipartite_of_cliqueFree_three {G : SimpleGraph V}
    (hc : IsComparability G) (htf : G.CliqueFree 3) : G.IsBipartite := by
  classical
  obtain ⟨D, hDG, hDt⟩ := hc
  let col : V → Fin 2 := fun v ↦ if ∃ w : V, D.Adj v w then 0 else 1
  refine ⟨SimpleGraph.Coloring.mk col fun {x y} hxy ↦ ?_⟩
  have step : ∀ a b : V, D.Adj a b → col a ≠ col b := by
    intro a b hab
    have hca : col a = 0 := by
      dsimp only [col]
      split_ifs with h
      · rfl
      · exact (h ⟨b, hab⟩).elim
    have hcb : col b = 1 := by
      dsimp only [col]
      split_ifs with h
      · rcases h with ⟨z, hbz⟩
        have haz : D.Adj a z := hDt.adj hab hbz
        have h1 : G.Adj a b := hDG.adj_of_adj hab
        have h2 : G.Adj b z := hDG.adj_of_adj hbz
        have h3 : G.Adj a z := hDG.adj_of_adj haz
        have hne1 : a ≠ b := h1.ne
        have hne2 : b ≠ z := h2.ne
        have hne3 : a ≠ z := h3.ne
        exfalso
        refine htf {a, b, z} ⟨?_, ?_⟩
        · intro p hp q hq hpq
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
          · exact (hpq rfl).elim
          · exact h1
          · exact h3
          · exact h1.symm
          · exact (hpq rfl).elim
          · exact h2
          · exact h3.symm
          · exact h2.symm
          · exact (hpq rfl).elim
        · rw [Finset.card_insert_of_notMem (by simp [hne1, hne3]), Finset.card_pair hne2]
      · rfl
    rw [hca, hcb]
    decide
  rcases hDG.adj_or_adj_of_adj hxy with hxyD | hyxD
  · exact step x y hxyD
  · exact (step y x hyxD).symm

/-- A comparability graph is bipartite if and only if it is triangle-free. -/
theorem IsComparability.isBipartite_iff_cliqueFree_three {G : SimpleGraph V}
    (hc : IsComparability G) : G.IsBipartite ↔ G.CliqueFree 3 :=
  ⟨isBipartite_cliqueFree_three, hc.isBipartite_of_cliqueFree_three⟩

end Comparability

end Papers.arxiv_2408_05066
