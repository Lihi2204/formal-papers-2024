module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wushuang Zhai, Yan Yang, "Counterexamples
   to Two Conjectures on Mean Color Numbers of Graphs", arXiv:2405.01890,
   https://arxiv.org/abs/2405.01890, DOI: https://doi.org/10.1002/jgt.70050. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MeanColorNumber

import Mathlib.Tactic.Ring

/-!
# Section 1 Definitions, Conjectures, and Construction 2.3 (`arXiv:2405.01890`)

This module formalizes Section 1 and Construction 2.3 from Wushuang Zhai and Yan Yang,
*Counterexamples to two conjectures on mean color numbers of graphs* (`arXiv:2405.01890`,
published in *Journal of Graph Theory*, DOI `10.1002/jgt.70050`), strictly inside
`namespace Papers.arxiv_2405_01890`:

1. **Section 1 expansions and conjectures**:
   - `coloringCount_eq_sum_Icc_one` and `meanColorNumber_eq_sum_Icc_one`: positive-index
     forms of equations (1) and (2) on nonempty finite simple graphs.
   - `DongIsolationConjectureAt` and `DongIsolationConjecture`: Dong's vertex-isolation
     conjecture $\mu(G) \ge \mu((G - w) \cup K_1)$, together with the degree-`0` equality case
     `dongIsolationConjectureAt_of_neighborSet_empty`.
   - `DongPendantReductionConjectureAt` and `DongPendantReductionConjecture`: Dong's
     all-but-one-edge-deletion conjecture $\mu(G) \ge \mu(H)$ for $d_G(w) \ge 1$, together with
     the degree-`1` equality case `dongPendantReductionConjectureAt_of_ncard_eq_one`.
2. **Construction 2.3 (`IsCliqueTwoExtension`, `cliqueTwoExtension`)**:
   - Predicate `IsCliqueTwoExtension` modeling graphs $G_1$ obtained from $G_0$ (containing
     $K_k$ with $k \ge 2$ and $|V(G_0)| = k + s - 2$, $s \ge 2$) by attaching adjacent vertices
     $u, v$ joined to $i + t$ and $j$ vertices of $K_k$ respectively with
     $|N(u) \cup N(v)| = k + 2$ and $|N(u) \cap N(v)| = t$.
   - Constructive builder `cliqueTwoExtension` and universal inhabitation witness
     `exists_isCliqueTwoExtension`.

## Main declarations

* `Papers.arxiv_2405_01890.coloringCount_eq_sum_Icc_one`,
  `Papers.arxiv_2405_01890.meanColorNumber_eq_sum_Icc_one`.
* `Papers.arxiv_2405_01890.DongIsolationConjectureAt`,
  `Papers.arxiv_2405_01890.dongIsolationConjectureAt_def`,
  `Papers.arxiv_2405_01890.dongIsolationConjectureAt_iff`,
  `Papers.arxiv_2405_01890.DongIsolationConjecture`,
  `Papers.arxiv_2405_01890.dongIsolationConjecture_def`,
  `Papers.arxiv_2405_01890.dongIsolationConjectureAt_of_neighborSet_empty`.
* `Papers.arxiv_2405_01890.DongPendantReductionConjectureAt`,
  `Papers.arxiv_2405_01890.dongPendantReductionConjectureAt_def`,
  `Papers.arxiv_2405_01890.dongPendantReductionConjectureAt_iff`,
  `Papers.arxiv_2405_01890.DongPendantReductionConjecture`,
  `Papers.arxiv_2405_01890.dongPendantReductionConjecture_def`,
  `Papers.arxiv_2405_01890.dongPendantReductionConjectureAt_of_ncard_eq_one`.
* `Papers.arxiv_2405_01890.IsCliqueTwoExtension`,
  `Papers.arxiv_2405_01890.isCliqueTwoExtension_def`,
  `Papers.arxiv_2405_01890.isCliqueTwoExtension_iff`,
  `Papers.arxiv_2405_01890.IsCliqueTwoExtension.union_eq`,
  `Papers.arxiv_2405_01890.IsCliqueTwoExtension.union_sdiff_eq`,
  `Papers.arxiv_2405_01890.IsCliqueTwoExtension.add_eq`,
  `Papers.arxiv_2405_01890.IsCliqueTwoExtension.t_le_j`,
  `Papers.arxiv_2405_01890.IsCliqueTwoExtension.two_le_ncard_neighborSet_v`,
  `Papers.arxiv_2405_01890.cliqueTwoExtension`,
  `Papers.arxiv_2405_01890.cliqueTwoExtension_def`,
  `Papers.arxiv_2405_01890.cliqueTwoExtension_isCliqueTwoExtension`,
  `Papers.arxiv_2405_01890.exists_isCliqueTwoExtension`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.01890`):

* Equations (1)–(2) (lines 121, 124):
  `Papers.arxiv_2405_01890.coloringCount_eq_sum_Icc_one`,
  `Papers.arxiv_2405_01890.meanColorNumber_eq_sum_Icc_one`.
* `\label{c2}` (lines 140–141, 147):
  `Papers.arxiv_2405_01890.DongIsolationConjectureAt`,
  `Papers.arxiv_2405_01890.DongIsolationConjecture`,
  `Papers.arxiv_2405_01890.dongIsolationConjectureAt_of_neighborSet_empty`.
* `\label{c1}` (lines 143–144, 148):
  `Papers.arxiv_2405_01890.DongPendantReductionConjectureAt`,
  `Papers.arxiv_2405_01890.DongPendantReductionConjecture`,
  `Papers.arxiv_2405_01890.dongPendantReductionConjectureAt_of_ncard_eq_one`.
* `\label{51}` (lines 169–170):
  `Papers.arxiv_2405_01890.IsCliqueTwoExtension`,
  `Papers.arxiv_2405_01890.cliqueTwoExtension`,
  `Papers.arxiv_2405_01890.cliqueTwoExtension_isCliqueTwoExtension`,
  `Papers.arxiv_2405_01890.exists_isCliqueTwoExtension`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_01890

open SimpleGraph

section SectionOne

variable {V : Type*}

private lemma indepPartitionCount_zero_of_nonempty [Fintype V] (G : SimpleGraph V)
    (hn : 1 ≤ Fintype.card V) : G.indepPartitionCount 0 = 0 := by
  rw [indepPartitionCount_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨P, hP, hcard⟩ ↦ ?_⟩
  have hP_empty : P = ∅ := (Set.ncard_eq_zero (Set.toFinite P)).mp hcard
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  obtain ⟨B, ⟨hBP, _⟩, _⟩ := hP.1.2 (Classical.arbitrary V)
  rw [hP_empty] at hBP
  exact hBP

/-- Positive-index falling-factorial expansion of proper coloring counts on nonempty finite simple
graphs: $P(G, \lambda) = \sum_{k=1}^{|V|} \alpha(G, k) (\lambda)_k$. -/
theorem coloringCount_eq_sum_Icc_one [Fintype V] (G : SimpleGraph V)
    (hn : 1 ≤ Fintype.card V) (lam : ℕ) :
    G.coloringCount lam =
      ∑ k ∈ Finset.Icc 1 (Fintype.card V), G.indepPartitionCount k * lam.descFactorial k := by
  rw [G.coloringCount_eq_sum_indepPartitionCount lam, Nat.card_eq_fintype_card]
  have hsplit : Finset.range (Fintype.card V + 1) = insert 0 (Finset.Icc 1 (Fintype.card V)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), indepPartitionCount_zero_of_nonempty G hn, zero_mul,
    zero_add]

/-- Positive-index formula for the mean color number on nonempty finite simple graphs:
$\mu(G) = \frac{\sum_{k=1}^{|V|} k \alpha(G, k) (|V|)_k}{\sum_{k=1}^{|V|} \alpha(G, k) (|V|)_k}$.
-/
theorem meanColorNumber_eq_sum_Icc_one [Fintype V] (G : SimpleGraph V)
    (hn : 1 ≤ Fintype.card V) :
    G.meanColorNumber =
      (∑ k ∈ Finset.Icc 1 (Fintype.card V),
        (k : ℚ) * (G.indepPartitionCount k : ℚ) * ((Fintype.card V).descFactorial k : ℚ)) /
      (∑ k ∈ Finset.Icc 1 (Fintype.card V),
        (G.indepPartitionCount k : ℚ) * ((Fintype.card V).descFactorial k : ℚ)) := by
  rw [G.meanColorNumber_eq_sum_indepPartitionCount]
  have hsplit : Finset.range (Fintype.card V + 1) = insert 0 (Finset.Icc 1 (Fintype.card V)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    indepPartitionCount_zero_of_nonempty G hn]
  simp

/-- Dong's vertex-isolation inequality at a graph `G` and vertex `w`:
$\mu((G - w) \cup K_1) \le \mu(G)$. -/
@[expose] def DongIsolationConjectureAt [Fintype V] (G : SimpleGraph V) (w : V)
    [Fintype ({w}ᶜ : Set V)] : Prop :=
  ((G.induce ({w}ᶜ : Set V)) ⊕g (⊥ : SimpleGraph Unit)).meanColorNumber ≤ G.meanColorNumber

/-- Definitional expansion of `DongIsolationConjectureAt`. -/
lemma dongIsolationConjectureAt_def [Fintype V] (G : SimpleGraph V) (w : V)
    [Fintype ({w}ᶜ : Set V)] :
    DongIsolationConjectureAt G w =
      (((G.induce ({w}ᶜ : Set V)) ⊕g (⊥ : SimpleGraph Unit)).meanColorNumber ≤
        G.meanColorNumber) := rfl

/-- Logical characterization of `DongIsolationConjectureAt`. -/
@[simp, grind =]
lemma dongIsolationConjectureAt_iff [Fintype V] {G : SimpleGraph V} {w : V}
    [Fintype ({w}ᶜ : Set V)] :
    DongIsolationConjectureAt G w ↔
      ((G.induce ({w}ᶜ : Set V)) ⊕g (⊥ : SimpleGraph Unit)).meanColorNumber ≤
        G.meanColorNumber := Iff.rfl

/-- **Dong's vertex-isolation conjecture**: for every finite simple graph `G` and vertex `w`,
$\mu(G) \ge \mu((G - w) \cup K_1)$. -/
@[expose] def DongIsolationConjecture : Prop :=
  ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V) (w : V) [Fintype ({w}ᶜ : Set V)],
    DongIsolationConjectureAt G w

/-- Definitional expansion of `DongIsolationConjecture`. -/
lemma dongIsolationConjecture_def :
    DongIsolationConjecture =
      ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V) (w : V) [Fintype ({w}ᶜ : Set V)],
        DongIsolationConjectureAt G w := rfl

/-- When `w` is an isolated vertex of `G` (`G.neighborSet w = ∅`), `(G - w) ∪ K₁` is isomorphic
to `G`, so Dong's vertex-isolation inequality holds with equality. -/
theorem dongIsolationConjectureAt_of_neighborSet_empty [Fintype V] (G : SimpleGraph V) (w : V)
    [Fintype ({w}ᶜ : Set V)] (h : G.neighborSet w = ∅) :
    Nonempty (((G.induce ({w}ᶜ : Set V)) ⊕g (⊥ : SimpleGraph Unit)) ≃g G) ∧
      ((G.induce ({w}ᶜ : Set V)) ⊕g (⊥ : SimpleGraph Unit)).meanColorNumber = G.meanColorNumber ∧
      DongIsolationConjectureAt G w := by
  have hno : ∀ v : V, ¬G.Adj w v := fun v hadj ↦ by
    have hmem : v ∈ G.neighborSet w := hadj
    rw [h] at hmem
    exact hmem
  let e : ((G.induce ({w}ᶜ : Set V)) ⊕g (⊥ : SimpleGraph Unit)) ≃g G :=
    { toFun := fun
        | .inl v => v.1
        | .inr () => w
      invFun := fun v ↦ by
        classical
        exact if hv : v = w then .inr () else .inl ⟨v, hv⟩
      left_inv := by
        rintro (⟨v, hv⟩ | ⟨⟩)
        · have hne : v ≠ w := hv
          simp [hne]
        · simp
      right_inv := fun v ↦ by
        dsimp
        by_cases hv : v = w <;> simp [hv]
      map_rel_iff' := by
        rintro (⟨a, ha⟩ | ⟨⟩) (⟨b, hb⟩ | ⟨⟩)
        · simp [sum_adj]
        · simp only [sum_adj, iff_false]
          exact fun haw ↦ hno a (G.adj_symm haw)
        · simp only [sum_adj, iff_false]
          exact hno b
        · simp }
  have hmu : ((G.induce ({w}ᶜ : Set V)) ⊕g (⊥ : SimpleGraph Unit)).meanColorNumber =
      G.meanColorNumber := e.meanColorNumber_eq
  exact ⟨⟨e⟩, hmu, le_of_eq hmu⟩

/-- Dong's all-but-one-edge-deletion inequality at `(G, w, u)` for an edge `u ∈ G.neighborSet w`:
deleting all edges incident to `w` except `s(w, u)` does not increase the mean color number. -/
@[expose] def DongPendantReductionConjectureAt [Fintype V] (G : SimpleGraph V) (w u : V) : Prop :=
  (G.deleteEdges (G.incidenceSet w \ {s(w, u)})).meanColorNumber ≤ G.meanColorNumber

/-- Definitional expansion of `DongPendantReductionConjectureAt`. -/
lemma dongPendantReductionConjectureAt_def [Fintype V] (G : SimpleGraph V) (w u : V) :
    DongPendantReductionConjectureAt G w u =
      ((G.deleteEdges (G.incidenceSet w \ {s(w, u)})).meanColorNumber ≤
        G.meanColorNumber) := rfl

/-- Logical characterization of `DongPendantReductionConjectureAt`. -/
@[simp, grind =]
lemma dongPendantReductionConjectureAt_iff [Fintype V] {G : SimpleGraph V} {w u : V} :
    DongPendantReductionConjectureAt G w u ↔
      (G.deleteEdges (G.incidenceSet w \ {s(w, u)})).meanColorNumber ≤
        G.meanColorNumber := Iff.rfl

/-- **Dong's all-but-one-edge-deletion conjecture**: for every finite simple graph `G` and vertex
`w` with $d_G(w) \ge 1$, deleting all but one edge incident to `w` does not increase $\mu$. -/
@[expose] def DongPendantReductionConjecture : Prop :=
  ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V) (w : V),
    1 ≤ (G.neighborSet w).ncard → ∀ u ∈ G.neighborSet w,
      DongPendantReductionConjectureAt G w u

/-- Definitional expansion of `DongPendantReductionConjecture`. -/
lemma dongPendantReductionConjecture_def :
    DongPendantReductionConjecture =
      ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V) (w : V),
        1 ≤ (G.neighborSet w).ncard → ∀ u ∈ G.neighborSet w,
          DongPendantReductionConjectureAt G w u := rfl

/-- When `w` has degree `1` (`(G.neighborSet w).ncard = 1`) with unique neighbor `u`, deleting
all edges incident to `w` except `s(w, u)` leaves `G` unchanged, so Dong's pendant-reduction
inequality holds with equality. -/
theorem dongPendantReductionConjectureAt_of_ncard_eq_one [Fintype V] (G : SimpleGraph V)
    (w u : V) (hcard : (G.neighborSet w).ncard = 1) (hu : u ∈ G.neighborSet w) :
    G.deleteEdges (G.incidenceSet w \ {s(w, u)}) = G ∧
      DongPendantReductionConjectureAt G w u := by
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hcard
  have hux : u = x := by
    rw [hx, Set.mem_singleton_iff] at hu
    exact hu
  subst hux
  have hinc : G.incidenceSet w \ {s(w, u)} = ∅ := by
    ext e
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro ⟨he, hwe⟩ hne
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet] at he
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · have hb : b ∈ G.neighborSet w := he
        rw [hx, Set.mem_singleton_iff] at hb
        subst hb
        exact hne rfl
      · have ha : a ∈ G.neighborSet w := G.adj_symm he
        rw [hx, Set.mem_singleton_iff] at ha
        subst ha
        exact hne Sym2.eq_swap
  have hdel : G.deleteEdges (G.incidenceSet w \ {s(w, u)}) = G := by
    rw [hinc, deleteEdges_empty]
  refine ⟨hdel, ?_⟩
  rw [dongPendantReductionConjectureAt_def, hdel]

end SectionOne

section Construction23

variable {V₀ V₁ : Type*}

/-- Predicate expressing that a finite simple graph `G₁` on `V₁` is a two-vertex clique extension
with distinguished adjacent vertices `u, v : V₁`, base clique `K : Set V₁` of size `k`, and
parameters `(k, s, i, j, t)`:
* `u ≠ v` and `G₁.Adj u v`;
* `2 ≤ k`, `2 ≤ s`, `1 ≤ i`, `1 ≤ j`, and `Fintype.card V₁ = k + s`;
* `K` is a clique in `G₁` of cardinality `k` disjoint from `{u, v}`;
* `G₁.neighborSet u \ {v} ⊆ K` has cardinality `i + t`, and
  `G₁.neighborSet v \ {u} ⊆ K` has cardinality `j`;
* `|N_{G₁}(u) ∪ N_{G₁}(v)| = k + 2` and `|N_{G₁}(u) ∩ N_{G₁}(v)| = t`. -/
@[expose] def IsCliqueTwoExtension [Fintype V₁] (G₁ : SimpleGraph V₁) (u v : V₁) (K : Set V₁)
    (k s i j t : ℕ) : Prop :=
  u ≠ v ∧ G₁.Adj u v ∧ 2 ≤ k ∧ 2 ≤ s ∧ 1 ≤ i ∧ 1 ≤ j ∧
    Fintype.card V₁ = k + s ∧
    Disjoint K {u, v} ∧ G₁.IsClique K ∧ K.ncard = k ∧
    G₁.neighborSet u \ {v} ⊆ K ∧ (G₁.neighborSet u \ {v}).ncard = i + t ∧
    G₁.neighborSet v \ {u} ⊆ K ∧ (G₁.neighborSet v \ {u}).ncard = j ∧
    (G₁.neighborSet u ∪ G₁.neighborSet v).ncard = k + 2 ∧
    (G₁.neighborSet u ∩ G₁.neighborSet v).ncard = t

/-- Definitional expansion of `IsCliqueTwoExtension`. -/
lemma isCliqueTwoExtension_def [Fintype V₁] (G₁ : SimpleGraph V₁) (u v : V₁) (K : Set V₁)
    (k s i j t : ℕ) :
    IsCliqueTwoExtension G₁ u v K k s i j t =
      (u ≠ v ∧ G₁.Adj u v ∧ 2 ≤ k ∧ 2 ≤ s ∧ 1 ≤ i ∧ 1 ≤ j ∧
        Fintype.card V₁ = k + s ∧
        Disjoint K {u, v} ∧ G₁.IsClique K ∧ K.ncard = k ∧
        G₁.neighborSet u \ {v} ⊆ K ∧ (G₁.neighborSet u \ {v}).ncard = i + t ∧
        G₁.neighborSet v \ {u} ⊆ K ∧ (G₁.neighborSet v \ {u}).ncard = j ∧
        (G₁.neighborSet u ∪ G₁.neighborSet v).ncard = k + 2 ∧
        (G₁.neighborSet u ∩ G₁.neighborSet v).ncard = t) := rfl

/-- Logical characterization of `IsCliqueTwoExtension`. -/
@[simp, grind =]
lemma isCliqueTwoExtension_iff [Fintype V₁] {G₁ : SimpleGraph V₁} {u v : V₁} {K : Set V₁}
    {k s i j t : ℕ} :
    IsCliqueTwoExtension G₁ u v K k s i j t ↔
      u ≠ v ∧ G₁.Adj u v ∧ 2 ≤ k ∧ 2 ≤ s ∧ 1 ≤ i ∧ 1 ≤ j ∧
        Fintype.card V₁ = k + s ∧
        Disjoint K {u, v} ∧ G₁.IsClique K ∧ K.ncard = k ∧
        G₁.neighborSet u \ {v} ⊆ K ∧ (G₁.neighborSet u \ {v}).ncard = i + t ∧
        G₁.neighborSet v \ {u} ⊆ K ∧ (G₁.neighborSet v \ {u}).ncard = j ∧
        (G₁.neighborSet u ∪ G₁.neighborSet v).ncard = k + 2 ∧
        (G₁.neighborSet u ∩ G₁.neighborSet v).ncard = t := Iff.rfl

namespace IsCliqueTwoExtension

variable [Fintype V₁] {G₁ : SimpleGraph V₁} {u v : V₁} {K : Set V₁} {k s i j t : ℕ}

/-- In a two-vertex clique extension, `N_{G₁}(u) ∪ N_{G₁}(v) = K ∪ {u, v}`. -/
theorem union_eq (h : IsCliqueTwoExtension G₁ u v K k s i j t) :
    G₁.neighborSet u ∪ G₁.neighborSet v = K ∪ {u, v} := by
  rcases h with ⟨huv, hadj, _, _, _, _, _, hdisj, _, hKcard, huK, _, hvK, _, hucard, _⟩
  have hsub : G₁.neighborSet u ∪ G₁.neighborSet v ⊆ K ∪ {u, v} := by
    intro x hx
    rcases hx with hxu | hxv
    · by_cases hxv_eq : x = v
      · subst hxv_eq; exact Or.inr (Or.inr rfl)
      · exact Or.inl (huK ⟨hxu, hxv_eq⟩)
    · by_cases hxu_eq : x = u
      · subst hxu_eq; exact Or.inr (Or.inl rfl)
      · exact Or.inl (hvK ⟨hxv, hxu_eq⟩)
  have hcard_rhs : (K ∪ {u, v}).ncard = k + 2 := by
    rw [Set.ncard_union_eq hdisj (Set.toFinite K) (Set.toFinite {u, v}), hKcard,
      Set.ncard_pair huv]
  exact Set.eq_of_subset_of_ncard_le hsub (by rw [hucard, hcard_rhs]) (Set.toFinite _)

/-- In a two-vertex clique extension, `(G₁.neighborSet u \ {v}) ∪ (G₁.neighborSet v \ {u}) = K`.
-/
theorem union_sdiff_eq (h : IsCliqueTwoExtension G₁ u v K k s i j t) :
    (G₁.neighborSet u \ {v}) ∪ (G₁.neighborSet v \ {u}) = K := by
  have hunion := h.union_eq
  rcases h with ⟨_, _, _, _, _, _, _, hdisj, _, _, huK, _, hvK, _, _, _⟩
  ext x
  constructor
  · rintro (hx | hx)
    · exact huK hx
    · exact hvK hx
  · intro hxK
    have hxnot : x ∉ ({u, v} : Set V₁) := Set.disjoint_left.mp hdisj hxK
    have hxu : x ≠ u := fun h ↦ hxnot (Or.inl h)
    have hxv : x ≠ v := fun h ↦ hxnot (Or.inr h)
    have hx_in : x ∈ G₁.neighborSet u ∪ G₁.neighborSet v := hunion ▸ Or.inl hxK
    rcases hx_in with h1 | h2
    · exact Or.inl ⟨h1, hxv⟩
    · exact Or.inr ⟨h2, hxu⟩

/-- In a two-vertex clique extension, `i + j = k`. -/
theorem add_eq (h : IsCliqueTwoExtension G₁ u v K k s i j t) : i + j = k := by
  have hinter : (G₁.neighborSet u \ {v}) ∩ (G₁.neighborSet v \ {u}) =
      G₁.neighborSet u ∩ G₁.neighborSet v := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, mem_neighborSet]
    constructor
    · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, (G₁.ne_of_adj h2).symm⟩, ⟨h2, (G₁.ne_of_adj h1).symm⟩⟩
  have hsum := Set.ncard_union_add_ncard_inter
    (G₁.neighborSet u \ {v}) (G₁.neighborSet v \ {u})
    (Set.toFinite _) (Set.toFinite _)
  rw [h.union_sdiff_eq, hinter] at hsum
  rcases h with ⟨_, _, _, _, _, _, _, _, _, hKcard, _, hucard, _, hvcard, _, htcard⟩
  omega

/-- In a two-vertex clique extension, `t ≤ j`. -/
theorem t_le_j (h : IsCliqueTwoExtension G₁ u v K k s i j t) : t ≤ j := by
  have hsub : G₁.neighborSet u ∩ G₁.neighborSet v ⊆ G₁.neighborSet v \ {u} := by
    intro x ⟨h1, h2⟩
    exact ⟨h2, (G₁.ne_of_adj h1).symm⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hvcard, _, htcard⟩
  omega

/-- In a two-vertex clique extension, the vertex `v` has degree at least `2` in `G₁`. -/
theorem two_le_ncard_neighborSet_v (h : IsCliqueTwoExtension G₁ u v K k s i j t) :
    2 ≤ (G₁.neighborSet v).ncard := by
  rcases h with ⟨_, hadj, _, _, _, hj, _, _, _, _, _, _, _, hvcard, _, _⟩
  have hu_mem : u ∈ G₁.neighborSet v := G₁.adj_symm hadj
  have hdiff := Set.ncard_sdiff_add_ncard_of_subset
    (Set.singleton_subset_iff.mpr hu_mem) (Set.toFinite _)
  rw [Set.ncard_singleton, hvcard] at hdiff
  omega

end IsCliqueTwoExtension

/-- Constructive two-vertex clique extension on `V₀ ⊕ Fin 2`, where `u = Sum.inr 0` and
`v = Sum.inr 1` are joined to `A ⊆ V₀` and `B ⊆ V₀` respectively and to each other. -/
@[expose] def cliqueTwoExtension (G₀ : SimpleGraph V₀) (A B : Set V₀) :
    SimpleGraph (V₀ ⊕ Fin 2) where
  Adj x y := match x, y with
    | .inl a, .inl b => G₀.Adj a b
    | .inl a, .inr i => if i = 0 then a ∈ A else a ∈ B
    | .inr i, .inl a => if i = 0 then a ∈ A else a ∈ B
    | .inr i, .inr j => i ≠ j
  symm.symm
    | .inl _, .inl _ => G₀.adj_symm
    | .inl _, .inr _ | .inr _, .inl _ => id
    | .inr _, .inr _ => Ne.symm
  loopless.irrefl
    | .inl a => G₀.loopless.irrefl a
    | .inr _ => fun h ↦ h rfl

/-- Definitional expansion of adjacency in `cliqueTwoExtension`. -/
lemma cliqueTwoExtension_def (G₀ : SimpleGraph V₀) (A B : Set V₀) :
    (cliqueTwoExtension G₀ A B).Adj = fun x y ↦ match x, y with
      | .inl a, .inl b => G₀.Adj a b
      | .inl a, .inr i => if i = 0 then a ∈ A else a ∈ B
      | .inr i, .inl a => if i = 0 then a ∈ A else a ∈ B
      | .inr i, .inr j => i ≠ j := rfl

@[simp, grind =]
lemma cliqueTwoExtension_adj_inl_inl {G₀ : SimpleGraph V₀} {A B : Set V₀} {a b : V₀} :
    (cliqueTwoExtension G₀ A B).Adj (.inl a) (.inl b) ↔ G₀.Adj a b := Iff.rfl

@[simp, grind =]
lemma cliqueTwoExtension_adj_inl_inr_zero {G₀ : SimpleGraph V₀} {A B : Set V₀} {a : V₀} :
    (cliqueTwoExtension G₀ A B).Adj (.inl a) (.inr 0) ↔ a ∈ A := by
  simp [cliqueTwoExtension]

@[simp, grind =]
lemma cliqueTwoExtension_adj_inr_zero_inl {G₀ : SimpleGraph V₀} {A B : Set V₀} {a : V₀} :
    (cliqueTwoExtension G₀ A B).Adj (.inr 0) (.inl a) ↔ a ∈ A := by
  simp [cliqueTwoExtension]

@[simp, grind =]
lemma cliqueTwoExtension_adj_inl_inr_one {G₀ : SimpleGraph V₀} {A B : Set V₀} {a : V₀} :
    (cliqueTwoExtension G₀ A B).Adj (.inl a) (.inr 1) ↔ a ∈ B := by
  simp [cliqueTwoExtension]

@[simp, grind =]
lemma cliqueTwoExtension_adj_inr_one_inl {G₀ : SimpleGraph V₀} {A B : Set V₀} {a : V₀} :
    (cliqueTwoExtension G₀ A B).Adj (.inr 1) (.inl a) ↔ a ∈ B := by
  simp [cliqueTwoExtension]

@[simp, grind =]
lemma cliqueTwoExtension_adj_inr_inr {G₀ : SimpleGraph V₀} {A B : Set V₀} {i j : Fin 2} :
    (cliqueTwoExtension G₀ A B).Adj (.inr i) (.inr j) ↔ i ≠ j := by
  simp [cliqueTwoExtension]

/-- `cliqueTwoExtension G₀ A B` satisfies `IsCliqueTwoExtension` whenever
`G₀` contains a clique `K₀` of size `k ≥ 2`, `|V₀| = k + s - 2` (`s ≥ 2`), and `A, B ⊆ K₀`
cover `K₀` with `|A| = i + t`, `|B| = j`, and `|A ∩ B| = t`. -/
theorem cliqueTwoExtension_isCliqueTwoExtension [Fintype V₀] (G₀ : SimpleGraph V₀)
    {K₀ A B : Set V₀} {k s i j t : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hV₀ : Fintype.card V₀ = k + s - 2) (hK₀ : G₀.IsClique K₀) (hK₀card : K₀.ncard = k)
    (hAK : A ⊆ K₀) (hBK : B ⊆ K₀) (hAcard : A.ncard = i + t) (hBcard : B.ncard = j)
    (hAB_union : A ∪ B = K₀) (hAB_inter : (A ∩ B).ncard = t) :
    IsCliqueTwoExtension (cliqueTwoExtension G₀ A B)
      (.inr 0) (.inr 1) (Sum.inl '' K₀) k s i j t := by
  classical
  let G₁ := cliqueTwoExtension G₀ A B
  have hnb_u : G₁.neighborSet (.inr 0) \ {.inr 1} = Sum.inl '' A := by
    ext x
    rcases x with a | r
    · simp [G₁]
    · fin_cases r <;> simp [G₁]
  have hnb_v : G₁.neighborSet (.inr 1) \ {.inr 0} = Sum.inl '' B := by
    ext x
    rcases x with a | r
    · simp [G₁]
    · fin_cases r <;> simp [G₁]
  have hunion : G₁.neighborSet (.inr 0) ∪ G₁.neighborSet (.inr 1) =
      (Sum.inl '' K₀) ∪ {.inr 0, .inr 1} := by
    ext x
    rcases x with a | r
    · simp only [Set.mem_union, mem_neighborSet, Set.mem_image, Set.mem_insert_iff,
        Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq, or_false]
      constructor
      · intro h
        refine ⟨a, hAB_union ▸ ?_, rfl⟩
        rcases h with ha | ha <;> [exact Or.inl ha; exact Or.inr ha]
      · rintro ⟨a', ha', rfl⟩
        rcases hAB_union ▸ ha' with ha | ha <;> [exact Or.inl ha; exact Or.inr ha]
    · fin_cases r <;> simp [G₁]
  have hinter : G₁.neighborSet (.inr 0) ∩ G₁.neighborSet (.inr 1) = Sum.inl '' (A ∩ B) := by
    ext x
    rcases x with a | r
    · simp [G₁]
    · fin_cases r <;> simp
  have hdisj : Disjoint (Sum.inl '' K₀) ({.inr 0, .inr 1} : Set (V₀ ⊕ Fin 2)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, _, rfl⟩ (h | h) <;> cases h
  refine ⟨by simp, by simp, hk, hs, hi, hj, ?_, hdisj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_fin, hV₀]
    omega
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact hK₀ ha hb (fun h ↦ hab (congrArg Sum.inl h))
  · rw [Set.ncard_image_of_injective _ Sum.inl_injective, hK₀card]
  · rw [hnb_u]
    exact Set.image_mono hAK
  · rw [hnb_u, Set.ncard_image_of_injective _ Sum.inl_injective, hAcard]
  · rw [hnb_v]
    exact Set.image_mono hBK
  · rw [hnb_v, Set.ncard_image_of_injective _ Sum.inl_injective, hBcard]
  · rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Sum.inl_injective, hK₀card,
      Set.ncard_pair (by simp)]
  · rw [hinter, Set.ncard_image_of_injective _ Sum.inl_injective, hAB_inter]

/-- Concrete inhabitation of `IsCliqueTwoExtension` for every admissible parameter tuple
`(k, s, i, j, t)` with `2 ≤ s`, `1 ≤ i`, `1 ≤ j`, `i + j = k`, and `t ≤ j`. -/
theorem exists_isCliqueTwoExtension {k s i j t : ℕ} (hs : 2 ≤ s) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hik : i + j = k) (htj : t ≤ j) :
    ∃ (G₁ : SimpleGraph ((Fin k ⊕ Fin (s - 2)) ⊕ Fin 2))
      (u v : (Fin k ⊕ Fin (s - 2)) ⊕ Fin 2)
      (K : Set ((Fin k ⊕ Fin (s - 2)) ⊕ Fin 2)),
      IsCliqueTwoExtension G₁ u v K k s i j t := by
  let V₀ := Fin k ⊕ Fin (s - 2)
  let G₀ : SimpleGraph V₀ := (⊤ : SimpleGraph (Fin k)) ⊕g (⊥ : SimpleGraph (Fin (s - 2)))
  let K₀ : Set V₀ := Set.range Sum.inl
  let A : Set V₀ := (fun a : Fin (i + t) ↦ Sum.inl ⟨a.1, by omega⟩) '' Set.univ
  let B : Set V₀ := (fun b : Fin j ↦ Sum.inl ⟨i + b.1, by omega⟩) '' Set.univ
  have hk : 2 ≤ k := by omega
  have hV₀ : Fintype.card V₀ = k + s - 2 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have hK₀ : G₀.IsClique K₀ := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    exact show a ≠ b from fun h ↦ hab (congrArg Sum.inl h)
  have hK₀card : K₀.ncard = k := by
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
  have hAK : A ⊆ K₀ := by
    rintro _ ⟨a, _, rfl⟩
    exact ⟨_, rfl⟩
  have hBK : B ⊆ K₀ := by
    rintro _ ⟨b, _, rfl⟩
    exact ⟨_, rfl⟩
  have hAinj : Function.Injective (fun a : Fin (i + t) ↦ (Sum.inl ⟨a.1, by omega⟩ : V₀)) :=
    fun a₁ a₂ h ↦ by
      have hv := congrArg Fin.val (Sum.inl.inj h)
      exact Fin.ext hv
  have hBinj : Function.Injective (fun b : Fin j ↦ (Sum.inl ⟨i + b.1, by omega⟩ : V₀)) :=
    fun b₁ b₂ h ↦ by
      have hv := congrArg Fin.val (Sum.inl.inj h)
      dsimp at hv
      exact Fin.ext (by omega)
  have hAcard : A.ncard = i + t := by
    rw [Set.ncard_image_of_injective _ hAinj, Set.ncard_univ, Nat.card_fin]
  have hBcard : B.ncard = j := by
    rw [Set.ncard_image_of_injective _ hBinj, Set.ncard_univ, Nat.card_fin]
  have hAB_union : A ∪ B = K₀ := by
    ext x
    constructor
    · rintro (hx | hx) <;> [exact hAK hx; exact hBK hx]
    · rintro ⟨a, rfl⟩
      by_cases ha : a.val < i
      · refine Or.inl ⟨⟨a.1, by omega⟩, Set.mem_univ _, ?_⟩
        congr 1
      · refine Or.inr ⟨⟨a.1 - i, by omega⟩, Set.mem_univ _, ?_⟩
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
  have hAB_inter : (A ∩ B).ncard = t := by
    let f : Fin t → V₀ := fun c ↦ Sum.inl ⟨i + c.1, by omega⟩
    have hfinj : Function.Injective f := fun c₁ c₂ h ↦ by
      have hv := congrArg Fin.val (Sum.inl.inj h)
      dsimp at hv
      exact Fin.ext (by omega)
    have himg : A ∩ B = f '' Set.univ := by
      ext x
      constructor
      · rintro ⟨⟨a, _, rfl⟩, ⟨b, _, hb⟩⟩
        have hv := congrArg Fin.val (Sum.inl.inj hb)
        dsimp at hv
        refine ⟨⟨b.1, by omega⟩, Set.mem_univ _, ?_⟩
        dsimp [f]
        congr 1
      · rintro ⟨c, _, rfl⟩
        refine ⟨⟨⟨i + c.1, by omega⟩, Set.mem_univ _, ?_⟩,
          ⟨⟨c.1, by omega⟩, Set.mem_univ _, ?_⟩⟩ <;> rfl
    rw [himg, Set.ncard_image_of_injective _ hfinj, Set.ncard_univ, Nat.card_fin]
  exact ⟨cliqueTwoExtension G₀ A B, .inr 0, .inr 1, Sum.inl '' K₀,
    cliqueTwoExtension_isCliqueTwoExtension G₀ hk hs hi hj hV₀ hK₀ hK₀card hAK hBK
      hAcard hBcard hAB_union hAB_inter⟩

end Construction23

end Papers.arxiv_2405_01890
