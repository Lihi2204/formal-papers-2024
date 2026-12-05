module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therese Biedl, Prashant Gokhale, "Finding
   maximum matchings in RDV graphs efficiently", arXiv:2406.03632,
   https://arxiv.org/abs/2406.03632. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Core definitions for maximum matchings in RDV graphs

This module formalizes the foundational definitions and basic structural equivalences from
Sections 1, 2, and 4 of Biedl and Gokhale, "Finding maximum matchings in RDV graphs efficiently"
(`arXiv:2406.03632`):

## Main definitions

* `subgraphOfPairs`, `IsMatchingPairs`: matching subgraphs constructed from disjoint adjacent
  vertex pairs.
* `firstAdj`, `greedyFoldStep`, `greedyFold`, `greedyPairsOn`, `greedyMatching`: Algorithm 1
  (`alg:greedy_basic`, `main.tex:66-82`), the greedy matching algorithm with respect to a vertex
  ordering `σ : Fin n ≃ V`.
* `delayedGreedyStep`, `delayedGreedyFold`, `delayedGreedyPairsOn`, `delayedGreedyMatching`:
  Algorithm 2 (`alg:greedy_delay`, `main.tex:99-116`), the delayed-greedy matching algorithm
  maintaining the set `F` of free vertices.
* `CliqueTreeRep`: Definition 1 (`main.tex:205-206`), representation of `G` as a
  vertex-intersection graph of subtrees of a host tree `T`.
* `RootedCliqueTreeRep`, `RootedCliqueTreeRep.top`, `RootedCliqueTreeRep.IsBottomUpOrder`:
  Definition 2 (`main.tex:212-215`), rooted clique-trees, topmost subtree nodes `t(v)`, and
  bottom-up enumerations.
* `downwardPath`, `RDVRep`, `IsRDVGraph`: Definition 3 (`main.tex:239-241`), rooted directed path
  (RDV) representations and RDV graphs.
* `RootedCliqueTreeRep.IsSubtreeLeaf`, `BoundedLeafCliqueTreeRep`: Section 4 rooted clique-trees
  where every subtree has at most `Δ` leaves.

## Main results

* `greedyMatching_isMatching`, `delayedGreedyMatching_isMatching`: both algorithms return valid
  matchings of `G`.
* `greedyPairsOn_cons_none`, `greedyPairsOn_cons_some`, `delayedGreedyPairsOn_cons_none`,
  `delayedGreedyPairsOn_cons_some`: exact recursive characterizations along strictly increasing
  vertex lists.
* `delayedGreedyPairsOn_eq_greedyPairsOn`, `delayedGreedyMatching_eq_greedyMatching`:
  Algorithm 1 and Algorithm 2 produce the exact same matching for every finite graph `G` and every
  vertex ordering `σ`.
* `greedyPairsOn_fst_lt_snd`: every pair `(i, j)` added by Algorithm 1 satisfies `i < j`
  (`main.tex:77`).
* `RootedCliqueTreeRep.existsUnique_top`: every nonempty subtree in a rooted tree has a unique
  topmost node, which is an ancestor of every node in the subtree.
* `RootedCliqueTreeRep.toBoundedLeaf`: a finite rooted clique-tree whose subtrees each have at
  most `Δ` leaves decomposes each subtree into at most `Δ` downward paths from `t(v)`.
-/

public section

namespace Papers.arxiv_2406_03632

open SimpleGraph

/-! ## Subgraph construction from disjoint edge pairs -/

section SubgraphOfPairs

variable {V : Type*} {G : SimpleGraph V}

/-- Build a subgraph of `G` from a finite set of ordered adjacent pairs `P`, with vertex set
consisting strictly of endpoints of pairs in `P`. -/
def subgraphOfPairs (G : SimpleGraph V) (P : Finset (V × V))
    (hadj : ∀ p ∈ P, G.Adj p.1 p.2) : G.Subgraph where
  verts := {v | ∃ p ∈ P, v = p.1 ∨ v = p.2}
  Adj u v := (u, v) ∈ P ∨ (v, u) ∈ P
  adj_sub h := by
    rcases h with h | h
    · exact hadj _ h
    · exact (hadj _ h).symm
  edge_vert h := by
    rcases h with h | h
    · exact ⟨(_, _), h, Or.inl rfl⟩
    · exact ⟨(_, _), h, Or.inr rfl⟩
  symm := ⟨fun _ _ h ↦ h.symm⟩

@[simp]
theorem mem_verts_subgraphOfPairs {P : Finset (V × V)} {hadj : ∀ p ∈ P, G.Adj p.1 p.2} {v : V} :
    v ∈ (subgraphOfPairs G P hadj).verts ↔ ∃ p ∈ P, v = p.1 ∨ v = p.2 := Iff.rfl

@[simp]
theorem adj_subgraphOfPairs {P : Finset (V × V)} {hadj : ∀ p ∈ P, G.Adj p.1 p.2} {u v : V} :
    (subgraphOfPairs G P hadj).Adj u v ↔ (u, v) ∈ P ∨ (v, u) ∈ P := Iff.rfl

/-- A set of ordered pairs `P` is a valid matching pair set if every pair is an edge of `G` and
distinct pairs share no endpoints. -/
structure IsMatchingPairs (G : SimpleGraph V) (P : Finset (V × V)) : Prop where
  /-- Every ordered pair in `P` is an edge of `G`. -/
  adj : ∀ p ∈ P, G.Adj p.1 p.2
  /-- Distinct pairs in `P` are vertex-disjoint. -/
  disjoint : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

theorem isMatchingPairs_empty (G : SimpleGraph V) : IsMatchingPairs G ∅ :=
  ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩

/-- The subgraph induced by a `IsMatchingPairs` set is a `SimpleGraph.Subgraph.IsMatching`. -/
theorem IsMatchingPairs.isMatching {P : Finset (V × V)} (hP : IsMatchingPairs G P) :
    (subgraphOfPairs G P hP.adj).IsMatching := by
  intro v hv
  obtain ⟨p, hp, rfl | rfl⟩ := hv
  · refine ⟨p.2, Or.inl hp, ?_⟩
    rintro w (hw | hw)
    · by_cases hpeq : (p.1, w) = p
      · exact congrArg Prod.snd hpeq
      · exact ((hP.disjoint _ hw _ hp hpeq).1 rfl).elim
    · by_cases hpeq : (w, p.1) = p
      · exact ((hP.adj p hp).ne (congrArg Prod.snd hpeq)).elim
      · exact ((hP.disjoint _ hw _ hp hpeq).2.2.1 rfl).elim
  · refine ⟨p.1, Or.inr hp, ?_⟩
    rintro w (hw | hw)
    · by_cases hpeq : (p.2, w) = p
      · exact ((hP.adj p hp).ne (congrArg Prod.fst hpeq).symm).elim
      · exact ((hP.disjoint _ hw _ hp hpeq).2.1 rfl).elim
    · by_cases hpeq : (w, p.2) = p
      · exact congrArg Prod.fst hpeq
      · exact ((hP.disjoint _ hw _ hp hpeq).2.2.2 rfl).elim

/-- The edge set of `subgraphOfPairs G P` has cardinality equal to `P.card` whenever `P` is a
valid matching pair set. -/
theorem IsMatchingPairs.ncard_edgeSet {P : Finset (V × V)} (hP : IsMatchingPairs G P) :
    (subgraphOfPairs G P hP.adj).edgeSet.ncard = P.card := by
  classical
  let f : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
  have hImg : (subgraphOfPairs G P hP.adj).edgeSet = (P.image f : Set (Sym2 V)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Subgraph.mem_edgeSet, adj_subgraphOfPairs, Finset.coe_image, Set.mem_image,
        Finset.mem_coe, f, Sym2.eq_iff]
      constructor
      · rintro (h | h)
        · exact ⟨(u, v), h, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨(v, u), h, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨⟨a, b⟩, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl hab
        · exact Or.inr hab
  have hinj : Set.InjOn f (P : Set (V × V)) := by
    intro p hp q hq heq
    by_contra hne
    have hdisj := hP.disjoint p hp q hq hne
    simp only [f, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hdisj.1 h1
    · exact hdisj.2.1 h1
  rw [hImg, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]

/-- Function embedding `Prod.map e e` induced by a bijection `e`. -/
def prodMapEmbedding {W : Type*} (e : W ≃ V) : (W × W) ↪ (V × V) where
  toFun := Prod.map e e
  inj' _ _ h := Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))

/-- Transport a matching pair set across a bijection `e : W ≃ V`. -/
theorem IsMatchingPairs.map_equiv {W : Type*} {H : SimpleGraph W} (e : W ≃ V)
    (he : ∀ u v, H.Adj u v ↔ G.Adj (e u) (e v)) {P : Finset (W × W)}
    (hP : IsMatchingPairs H P) :
    IsMatchingPairs G (P.map (prodMapEmbedding e)) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases Finset.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact (he q.1 q.2).mp (hP.adj q hq)
  · intro p hp q hq hne
    rcases Finset.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
    rcases Finset.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
    have hne₀ : p₀ ≠ q₀ := fun h ↦ hne (by subst h; rfl)
    have h := hP.disjoint p₀ hp₀ q₀ hq₀ hne₀
    exact ⟨fun hc ↦ h.1 (e.injective hc), fun hc ↦ h.2.1 (e.injective hc),
      fun hc ↦ h.2.2.1 (e.injective hc), fun hc ↦ h.2.2.2 (e.injective hc)⟩

end SubgraphOfPairs

/-! ## Algorithm 1 (Greedy) and Algorithm 2 (Delayed-Greedy) -/

section GreedyAlgorithms

variable {n : ℕ}

/-- The first neighbor of `a` in a vertex list `L`, if one exists. -/
noncomputable def firstAdj (G : SimpleGraph (Fin n)) (a : Fin n) (L : List (Fin n)) :
    Option (Fin n) := by
  classical
  exact L.find? (fun j ↦ decide (G.Adj a j))

theorem firstAdj_eq_none_iff {G : SimpleGraph (Fin n)} {a : Fin n} {L : List (Fin n)} :
    firstAdj G a L = none ↔ ∀ x ∈ L, ¬ G.Adj a x := by
  classical
  simp [firstAdj, List.find?_eq_none]

theorem firstAdj_eq_some_iff {G : SimpleGraph (Fin n)} {a b : Fin n} {L : List (Fin n)} :
    firstAdj G a L = some b ↔
      ∃ K₁ K₂ : List (Fin n), L = K₁ ++ b :: K₂ ∧ (∀ x ∈ K₁, ¬ G.Adj a x) ∧ G.Adj a b := by
  classical
  unfold firstAdj
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.find?_cons]
    by_cases hax : G.Adj a x
    · simp only [hax, decide_true, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨[], xs, rfl, fun _ h ↦ (List.not_mem_nil h).elim, hax⟩
      · rintro ⟨K₁, K₂, heq, hK₁, _⟩
        cases K₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          exact heq.1
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at heq
          exact (hK₁ y List.mem_cons_self (heq.1 ▸ hax)).elim
    · simp only [hax, decide_false, ih]
      constructor
      · rintro ⟨K₁, K₂, rfl, hK₁, hab⟩
        refine ⟨x :: K₁, K₂, rfl, ?_, hab⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hax
        · exact hK₁ y hy'
      · rintro ⟨K₁, K₂, heq, hK₁, hab⟩
        cases K₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          exact (hax (heq.1 ▸ hab)).elim
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at heq
          exact ⟨ys, K₂, heq.2, fun z hz ↦ hK₁ z (List.mem_cons_of_mem y hz), hab⟩

theorem mem_of_firstAdj_eq_some {G : SimpleGraph (Fin n)} {a b : Fin n} {L : List (Fin n)}
    (h : firstAdj G a L = some b) : b ∈ L := by
  obtain ⟨K₁, K₂, rfl, -, -⟩ := firstAdj_eq_some_iff.mp h
  exact List.mem_append_right K₁ List.mem_cons_self

theorem adj_of_firstAdj_eq_some {G : SimpleGraph (Fin n)} {a b : Fin n} {L : List (Fin n)}
    (h : firstAdj G a L = some b) : G.Adj a b :=
  (firstAdj_eq_some_iff.mp h).choose_spec.choose_spec.2.2

/-- One iteration of Algorithm 1 (`alg:greedy_basic`, `main.tex:66-82`) on a graph over `Fin n`
and a vertex list `L`. Given the current matching pair set `st.1` and matched vertex set `st.2`,
if `i ∉ st.2` and `i` has an unmatched neighbor in `L`, match `i` with the first such neighbor
in `L`. -/
noncomputable def greedyFoldStep (G : SimpleGraph (Fin n)) (L : List (Fin n))
    (st : Finset (Fin n × Fin n) × Finset (Fin n)) (i : Fin n) :
    Finset (Fin n × Fin n) × Finset (Fin n) := by
  classical
  exact
    if i ∈ st.2 then st
    else
      match firstAdj G i (L.filter (fun x ↦ decide (x ∉ st.2))) with
      | none => st
      | some j => (insert (i, j) st.1, insert i (insert j st.2))

/-- Run Algorithm 1 over a list `K` of vertices using candidate pool `L`, starting from `(M, S)`. -/
noncomputable def greedyFold (G : SimpleGraph (Fin n)) (L : List (Fin n))
    (st : Finset (Fin n × Fin n) × Finset (Fin n)) :
    List (Fin n) → Finset (Fin n × Fin n) × Finset (Fin n)
  | [] => st
  | i :: rest => greedyFold G L (greedyFoldStep G L st i) rest

/-- The ordered matching pairs produced by Algorithm 1 (`alg:greedy_basic`) on the vertex list
`L`. -/
noncomputable def greedyPairsOn (G : SimpleGraph (Fin n)) (L : List (Fin n)) :
    Finset (Fin n × Fin n) :=
  (greedyFold G L (∅, ∅) L).1

/-- One iteration of Algorithm 2 (`alg:greedy_delay`, `main.tex:99-116`). Given the current
matching pair set `st.1` and free vertex set `st.2`, when visiting `j`, if `j` has neighbors in
`st.2`, match `j` with the minimum-index neighbor `i ∈ st.2` and remove `i` from `st.2`; otherwise
insert `j` into `st.2`. -/
noncomputable def delayedGreedyStep (G : SimpleGraph (Fin n))
    (st : Finset (Fin n × Fin n) × Finset (Fin n)) (j : Fin n) :
    Finset (Fin n × Fin n) × Finset (Fin n) := by
  classical
  let nbrs : Finset (Fin n) := st.2.filter (fun i ↦ G.Adj i j)
  exact
    if h : nbrs.Nonempty then
      let i := nbrs.min' h
      (insert (i, j) st.1, st.2.erase i)
    else
      (st.1, insert j st.2)

/-- Run Algorithm 2 over a list of vertices, starting from `(M, F)`. -/
noncomputable def delayedGreedyFold (G : SimpleGraph (Fin n))
    (st : Finset (Fin n × Fin n) × Finset (Fin n)) :
    List (Fin n) → Finset (Fin n × Fin n) × Finset (Fin n)
  | [] => st
  | j :: rest => delayedGreedyFold G (delayedGreedyStep G st j) rest

/-- The ordered matching pairs produced by Algorithm 2 (`alg:greedy_delay`) on the vertex list
`L`. -/
noncomputable def delayedGreedyPairsOn (G : SimpleGraph (Fin n)) (L : List (Fin n)) :
    Finset (Fin n × Fin n) :=
  (delayedGreedyFold G (∅, ∅) L).1

theorem delayedGreedyFold_nil (G : SimpleGraph (Fin n))
    (st : Finset (Fin n × Fin n) × Finset (Fin n)) :
    delayedGreedyFold G st [] = st := by rfl

theorem delayedGreedyFold_cons (G : SimpleGraph (Fin n))
    (st : Finset (Fin n × Fin n) × Finset (Fin n)) (j : Fin n) (rest : List (Fin n)) :
    delayedGreedyFold G st (j :: rest) =
      delayedGreedyFold G (delayedGreedyStep G st j) rest := by rfl

theorem delayedGreedyFold_append (G : SimpleGraph (Fin n))
    (st : Finset (Fin n × Fin n) × Finset (Fin n)) (L₁ L₂ : List (Fin n)) :
    delayedGreedyFold G st (L₁ ++ L₂) = delayedGreedyFold G (delayedGreedyFold G st L₁) L₂ := by
  induction L₁ generalizing st with
  | nil => rfl
  | cons a as ih => exact ih (delayedGreedyStep G st a)

theorem delayedGreedyPairsOn_eq_fold_fst (G : SimpleGraph (Fin n)) (L : List (Fin n)) :
    delayedGreedyPairsOn G L = (delayedGreedyFold G (∅, ∅) L).1 := by rfl

theorem delayedGreedyStep_of_nonempty {G : SimpleGraph (Fin n)}
    {st : Finset (Fin n × Fin n) × Finset (Fin n)} {j : Fin n}
    {S : Finset (Fin n)} (hS : ∀ i, i ∈ S ↔ i ∈ st.2 ∧ G.Adj i j) (hne : S.Nonempty) :
    delayedGreedyStep G st j = (insert (S.min' hne, j) st.1, st.2.erase (S.min' hne)) := by
  classical
  unfold delayedGreedyStep
  dsimp only
  have heq : st.2.filter (fun i ↦ G.Adj i j) = S := by
    ext i; simp [hS]
  have hne' : (st.2.filter (fun i ↦ G.Adj i j)).Nonempty := heq ▸ hne
  rw [dite_eq_left hne']
  have hmin : (st.2.filter (fun i ↦ G.Adj i j)).min' hne' = S.min' hne := by
    congr 1
  rw [hmin]

theorem delayedGreedyStep_of_empty {G : SimpleGraph (Fin n)}
    {st : Finset (Fin n × Fin n) × Finset (Fin n)} {j : Fin n}
    (hnone : ∀ i ∈ st.2, ¬G.Adj i j) :
    delayedGreedyStep G st j = (st.1, insert j st.2) := by
  classical
  unfold delayedGreedyStep
  dsimp only
  have hne' : ¬(st.2.filter (fun i ↦ G.Adj i j)).Nonempty := by
    rintro ⟨i, hi⟩
    obtain ⟨hiF, hiA⟩ := Finset.mem_filter.mp hi
    exact hnone i hiF hiA
  rw [dite_eq_right hne']

theorem delayedGreedyFold_pair_snd_mem (G : SimpleGraph (Fin n))
    (st : Finset (Fin n × Fin n) × Finset (Fin n)) (L : List (Fin n))
    {p : Fin n × Fin n} (hp : p ∈ (delayedGreedyFold G st L).1) :
    p ∈ st.1 ∨ p.2 ∈ L := by
  induction L generalizing st with
  | nil => exact Or.inl hp
  | cons a as ih =>
    rcases ih (delayedGreedyStep G st a) hp with h1 | h2
    · classical
      by_cases hne : (st.2.filter (fun i ↦ G.Adj i a)).Nonempty
      · rw [delayedGreedyStep_of_nonempty (fun i ↦ Finset.mem_filter) hne] at h1
        rcases Finset.mem_insert.mp h1 with rfl | hst
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hst
      · rw [delayedGreedyStep_of_empty (fun i hi ha ↦
          hne ⟨i, Finset.mem_filter.mpr ⟨hi, ha⟩⟩)] at h1
        exact Or.inl h1
    · exact Or.inr (List.mem_cons_of_mem a h2)

private theorem filter_notMem_insert {α : Type*} [DecidableEq α] (L : List α) (a : α)
    (S : Finset α) :
    L.filter (fun x ↦ decide (x ∉ insert a S)) =
      (L.filter (fun x ↦ decide (x ∉ S))).filter (fun x ↦ decide (x ≠ a)) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  simp [Finset.mem_insert, not_or]

private theorem greedyFold_fst_union (G : SimpleGraph (Fin n)) (L : List (Fin n)) :
    ∀ (K : List (Fin n)) (M : Finset (Fin n × Fin n)) (S : Finset (Fin n)),
      (greedyFold G L (M, S) K).1 = M ∪ (greedyFold G L (∅, S) K).1 := by
  classical
  intro K
  induction K with
  | nil => intro M S; simp [greedyFold]
  | cons a rest ih =>
    intro M S
    simp only [greedyFold, greedyFoldStep]
    by_cases haS : a ∈ S
    · simp only [haS, ↓reduceIte]
      exact ih M S
    · simp only [haS, ↓reduceIte]
      cases hres : firstAdj G a (L.filter (fun x ↦ decide (x ∉ S))) with
      | none => exact ih M S
      | some b =>
        rw [ih (insert (a, b) M) (insert a (insert b S)),
          ih (insert (a, b) ∅) (insert a (insert b S))]
        ext p
        simp [or_left_comm]

private theorem greedyFold_cons_isolated (G : SimpleGraph (Fin n)) (a : Fin n) (L : List (Fin n)) :
    ∀ (K : List (Fin n)) (M : Finset (Fin n × Fin n)) (S : Finset (Fin n)),
      (∀ x ∈ K, ¬ G.Adj a x) →
      (greedyFold G (a :: L) (M, S) K).1 = (greedyFold G L (M, S) K).1 := by
  classical
  intro K
  induction K with
  | nil => intro _ _ _; rfl
  | cons x rest ih =>
    intro M S hnone
    have hax : ¬ G.Adj x a := fun h ↦ hnone x List.mem_cons_self h.symm
    have hrest : ∀ y ∈ rest, ¬ G.Adj a y := fun y hy ↦ hnone y (List.mem_cons_of_mem x hy)
    simp only [greedyFold, greedyFoldStep]
    by_cases hxS : x ∈ S
    · simp only [hxS, ↓reduceIte]
      exact ih M S hrest
    · simp only [hxS, ↓reduceIte]
      have hfa :
          firstAdj G x ((a :: L).filter (fun y ↦ decide (y ∉ S))) =
            firstAdj G x (L.filter (fun y ↦ decide (y ∉ S))) := by
        simp only [List.filter_cons, decide_eq_true_eq]
        by_cases haS : a ∈ S
        · simp [haS]
        · simp only [haS, not_false_eq_true, ↓reduceIte, firstAdj, List.find?_cons, hax,
            decide_false]
      rw [hfa]
      cases firstAdj G x (L.filter (fun y ↦ decide (y ∉ S))) with
      | none => exact ih M S hrest
      | some b => exact ih (insert (x, b) M) (insert x (insert b S)) hrest

private theorem greedyFold_eq_of_filter_eq (G : SimpleGraph (Fin n)) :
    ∀ (m : ℕ) (L₁ L₂ K₁ K₂ : List (Fin n)) (S₁ S₂ : Finset (Fin n)),
      K₁.length + K₂.length ≤ m →
      L₁.filter (fun x ↦ decide (x ∉ S₁)) = L₂.filter (fun x ↦ decide (x ∉ S₂)) →
      K₁.filter (fun x ↦ decide (x ∉ S₁)) = K₂.filter (fun x ↦ decide (x ∉ S₂)) →
      (greedyFold G L₁ (∅, S₁) K₁).1 = (greedyFold G L₂ (∅, S₂) K₂).1 := by
  classical
  intro m
  induction m with
  | zero =>
    intro L₁ L₂ K₁ K₂ S₁ S₂ hlen _ _
    cases K₁ <;> cases K₂ <;> simp at hlen ⊢
    rfl
  | succ m ih =>
    intro L₁ L₂ K₁ K₂ S₁ S₂ hlen hL hK
    cases K₁ with
    | nil =>
      cases K₂ with
      | nil => rfl
      | cons b r₂ =>
        by_cases hb : b ∈ S₂
        · simp only [greedyFold, greedyFoldStep, hb, ↓reduceIte]
          have hK' : [].filter (fun x ↦ decide (x ∉ S₁)) =
              r₂.filter (fun x ↦ decide (x ∉ S₂)) := by
            simpa [hb] using hK
          have hlen' : ([] : List (Fin n)).length + r₂.length ≤ m := by
            simp only [List.length_nil, List.length_cons] at hlen ⊢; omega
          exact ih L₁ L₂ [] r₂ S₁ S₂ hlen' hL hK'
        · simp [hb] at hK
    | cons a r₁ =>
      by_cases ha : a ∈ S₁
      · simp only [greedyFold, greedyFoldStep, ha, ↓reduceIte]
        have hK' : r₁.filter (fun x ↦ decide (x ∉ S₁)) =
            K₂.filter (fun x ↦ decide (x ∉ S₂)) := by
          simpa [ha] using hK
        exact ih L₁ L₂ r₁ K₂ S₁ S₂ (by simp only [List.length_cons] at hlen ⊢; omega) hL hK'
      · cases K₂ with
        | nil => simp [ha] at hK
        | cons b r₂ =>
          by_cases hb : b ∈ S₂
          · simp only [greedyFold, greedyFoldStep, hb, ↓reduceIte]
            have hK' : (a :: r₁).filter (fun x ↦ decide (x ∉ S₁)) =
                r₂.filter (fun x ↦ decide (x ∉ S₂)) := by
              have hrhs : (b :: r₂).filter (fun x ↦ decide (x ∉ S₂)) =
                  r₂.filter (fun x ↦ decide (x ∉ S₂)) := by simp [hb]
              exact hK.trans hrhs
            exact ih L₁ L₂ (a :: r₁) r₂ S₁ S₂
              (by simp only [List.length_cons] at hlen ⊢; omega) hL hK'
          · simp only [List.filter_cons, decide_eq_true_eq, ha, hb, not_false_eq_true,
              ↓reduceIte, List.cons.injEq] at hK
            rcases hK with ⟨rfl, hr⟩
            simp only [greedyFold, greedyFoldStep, ha, hb, ↓reduceIte, hL]
            cases hres : firstAdj G a (L₂.filter (fun x ↦ decide (x ∉ S₂))) with
            | none =>
              exact ih L₁ L₂ r₁ r₂ S₁ S₂ (by simp only [List.length_cons] at hlen ⊢; omega) hL hr
            | some c =>
              dsimp only
              conv_lhs => rw [greedyFold_fst_union]
              conv_rhs => rw [greedyFold_fst_union]
              congr 1
              apply ih L₁ L₂ r₁ r₂ (insert a (insert c S₁)) (insert a (insert c S₂))
                (by simp only [List.length_cons] at hlen ⊢; omega)
              · rw [filter_notMem_insert, filter_notMem_insert, filter_notMem_insert,
                  filter_notMem_insert, hL]
              · rw [filter_notMem_insert, filter_notMem_insert, filter_notMem_insert,
                  filter_notMem_insert, hr]

/-- On `a :: rest`, if `a` has no neighbor in `rest`, Algorithm 1 skips `a` and recurses on
`rest`. -/
theorem greedyPairsOn_cons_none (G : SimpleGraph (Fin n)) (a : Fin n) (rest : List (Fin n))
    (hnone : ∀ x ∈ rest, ¬ G.Adj a x) :
    greedyPairsOn G (a :: rest) = greedyPairsOn G rest := by
  classical
  unfold greedyPairsOn
  have hfilt : (a :: rest).filter (fun x ↦ decide (x ∉ (∅ : Finset (Fin n)))) = a :: rest :=
    List.filter_eq_self.mpr (fun _ _ ↦ by simp)
  have hfa : firstAdj G a ((a :: rest).filter (fun x ↦ decide (x ∉ (∅ : Finset (Fin n))))) =
      none := by
    rw [hfilt, firstAdj_eq_none_iff]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact G.loopless.irrefl x
    · exact hnone x hx'
  have hstep : greedyFoldStep G (a :: rest) (∅, ∅) a = (∅, ∅) := by
    unfold greedyFoldStep
    rw [ite_eq_right_iff.mpr (fun h ↦ (Finset.notMem_empty a h).elim), hfa]
  rw [greedyFold, hstep]
  exact greedyFold_cons_isolated G a rest rest ∅ ∅ hnone

/-- On `a :: rest` (with `a ∉ rest` and `rest.Nodup`), if `b` is the first neighbor of `a` in
`rest`, Algorithm 1 adds `(a, b)` and recurses on `rest.erase b`. -/
theorem greedyPairsOn_cons_some (G : SimpleGraph (Fin n)) (a b : Fin n) (rest : List (Fin n))
    (ha : a ∉ rest) (hnodup : rest.Nodup) (hfind : firstAdj G a rest = some b) :
    greedyPairsOn G (a :: rest) = insert (a, b) (greedyPairsOn G (rest.erase b)) := by
  classical
  unfold greedyPairsOn
  have hfilt : (a :: rest).filter (fun x ↦ decide (x ∉ (∅ : Finset (Fin n)))) = a :: rest :=
    List.filter_eq_self.mpr (fun _ _ ↦ by simp)
  have hfa : firstAdj G a ((a :: rest).filter (fun x ↦ decide (x ∉ (∅ : Finset (Fin n))))) =
      some b := by
    rw [hfilt]
    simpa [firstAdj, G.loopless.irrefl a] using hfind
  have hstep : greedyFoldStep G (a :: rest) (∅, ∅) a =
      (insert (a, b) ∅, insert a (insert b ∅)) := by
    unfold greedyFoldStep
    rw [ite_eq_right_iff.mpr (fun h ↦ (Finset.notMem_empty a h).elim), hfa]
  rw [greedyFold, hstep, greedyFold_fst_union, Finset.insert_union, Finset.empty_union]
  congr 1
  have hfilter_rest :
      rest.filter (fun x ↦ decide (x ∉ ({a, b} : Finset (Fin n)))) = rest.erase b := by
    have h1 : rest.filter (fun x ↦ decide (x ∉ ({a, b} : Finset (Fin n)))) =
        rest.filter (fun x ↦ decide (x ≠ b)) := by
      apply List.filter_congr
      intro x hx
      have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
      simp [hxa]
    rw [h1]
    exact (List.Nodup.erase_eq_filter hnodup b).symm
  apply greedyFold_eq_of_filter_eq G (rest.length + (rest.erase b).length)
    (a :: rest) (rest.erase b) rest (rest.erase b) {a, b} ∅ (by omega)
  · rw [List.filter_cons, decide_eq_false (by simp : ¬ a ∉ ({a, b} : Finset (Fin n))),
      hfilter_rest, List.filter_eq_self.mpr (fun _ _ ↦ by simp)]
    rfl
  · rw [hfilter_rest, List.filter_eq_self.mpr (fun _ _ ↦ by simp)]

private theorem delayedGreedyFold_union (G : SimpleGraph (Fin n)) :
    ∀ (K : List (Fin n)) (M : Finset (Fin n × Fin n)) (F : Finset (Fin n)),
      (delayedGreedyFold G (M, F) K).1 = M ∪ (delayedGreedyFold G (∅, F) K).1 ∧
      (delayedGreedyFold G (M, F) K).2 = (delayedGreedyFold G (∅, F) K).2 := by
  classical
  intro K
  induction K with
  | nil => intro M F; simp [delayedGreedyFold]
  | cons j rest ih =>
    intro M F
    simp only [delayedGreedyFold, delayedGreedyStep]
    by_cases h : (F.filter (fun i ↦ G.Adj i j)).Nonempty
    · simp only [h, ↓reduceDIte]
      obtain ⟨h1, h2⟩ := ih (insert ((F.filter (fun i ↦ G.Adj i j)).min' h, j) M)
        (F.erase ((F.filter (fun i ↦ G.Adj i j)).min' h))
      obtain ⟨h1', h2'⟩ := ih (insert ((F.filter (fun i ↦ G.Adj i j)).min' h, j) ∅)
        (F.erase ((F.filter (fun i ↦ G.Adj i j)).min' h))
      refine ⟨?_, h2.trans h2'.symm⟩
      rw [h1, h1']
      ext p; simp [or_left_comm]
    · simp only [h, ↓reduceDIte]
      exact ih M (insert j F)

private theorem delayedGreedyFold_snd_subset (G : SimpleGraph (Fin n)) :
    ∀ (K : List (Fin n)) (M : Finset (Fin n × Fin n)) (F : Finset (Fin n)) (x : Fin n),
      x ∈ (delayedGreedyFold G (M, F) K).2 → x ∈ F ∨ x ∈ K := by
  classical
  intro K
  induction K with
  | nil => intro M F x hx; exact Or.inl hx
  | cons j rest ih =>
    intro M F x hx
    simp only [delayedGreedyFold, delayedGreedyStep] at hx
    split_ifs at hx with h
    · rcases ih _ _ x hx with hx' | hx'
      · exact Or.inl (Finset.mem_of_mem_erase hx')
      · exact Or.inr (List.mem_cons_of_mem j hx')
    · rcases ih _ _ x hx with hx' | hx'
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hx''
      · exact Or.inr (List.mem_cons_of_mem j hx')

private theorem delayedGreedyFold_insert_of_no_adj (G : SimpleGraph (Fin n)) (a : Fin n) :
    ∀ (K : List (Fin n)) (M : Finset (Fin n × Fin n)) (F : Finset (Fin n)),
      (∀ x ∈ F, a < x) → (∀ x ∈ K, a < x) → (∀ x ∈ K, ¬ G.Adj a x) →
      delayedGreedyFold G (M, insert a F) K =
        ((delayedGreedyFold G (M, F) K).1, insert a (delayedGreedyFold G (M, F) K).2) := by
  classical
  intro K
  induction K with
  | nil => intro M F _ _ _; rfl
  | cons j rest ih =>
    intro M F hF hK hnadj
    have haj : ¬ G.Adj a j := hnadj j List.mem_cons_self
    have hfilt : (insert a F).filter (fun i ↦ G.Adj i j) = F.filter (fun i ↦ G.Adj i j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hi, hadj⟩
        · exact (haj hadj).elim
        · exact ⟨hi, hadj⟩
      · rintro ⟨hi, hadj⟩
        exact ⟨Or.inr hi, hadj⟩
    simp only [delayedGreedyFold, delayedGreedyStep, hfilt]
    split_ifs with h
    · let i := (F.filter (fun x ↦ G.Adj x j)).min' h
      have hiF : i ∈ F := (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
      have hia : i ≠ a := ne_of_gt (hF i hiF)
      have herase : (insert a F).erase i = insert a (F.erase i) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxi, rfl | hxF⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxi, hxF⟩
        · rintro (rfl | ⟨hxi, hxF⟩)
          · exact ⟨hia.symm, Or.inl rfl⟩
          · exact ⟨hxi, Or.inr hxF⟩
      rw [herase]
      exact ih (insert (i, j) M) (F.erase i) (fun x hx ↦ hF x (Finset.mem_of_mem_erase hx))
        (fun x hx ↦ hK x (List.mem_cons_of_mem j hx))
        (fun x hx ↦ hnadj x (List.mem_cons_of_mem j hx))
    · rw [Finset.insert_comm]
      exact ih M (insert j F)
        (fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hK x List.mem_cons_self
          · exact hF x hx')
        (fun x hx ↦ hK x (List.mem_cons_of_mem j hx))
        (fun x hx ↦ hnadj x (List.mem_cons_of_mem j hx))

/-- On `a :: rest` (with `∀ x ∈ rest, a < x`), if `a` has no neighbor in `rest`, Algorithm 2
produces the exact same matching pairs as on `rest`. -/
theorem delayedGreedyPairsOn_cons_none (G : SimpleGraph (Fin n)) (a : Fin n) (rest : List (Fin n))
    (hlt : ∀ x ∈ rest, a < x) (hnone : ∀ x ∈ rest, ¬ G.Adj a x) :
    delayedGreedyPairsOn G (a :: rest) = delayedGreedyPairsOn G rest := by
  classical
  unfold delayedGreedyPairsOn
  have hstep : delayedGreedyStep G (∅, ∅) a = (∅, insert a ∅) := by
    simp [delayedGreedyStep]
  simp only [delayedGreedyFold, hstep]
  have h := delayedGreedyFold_insert_of_no_adj G a rest ∅ ∅
    (fun x hx ↦ (Finset.notMem_empty x hx).elim) hlt hnone
  simpa using congrArg Prod.fst h

/-- On `a :: rest` (with `∀ x ∈ rest, a < x`), if `b` is the first neighbor of `a` in `rest`,
Algorithm 2 adds `(a, b)` and produces the exact same remaining pairs as on `rest.erase b`. -/
theorem delayedGreedyPairsOn_cons_some (G : SimpleGraph (Fin n)) (a b : Fin n)
    (rest : List (Fin n)) (hlt : ∀ x ∈ rest, a < x) (hfind : firstAdj G a rest = some b) :
    delayedGreedyPairsOn G (a :: rest) = insert (a, b) (delayedGreedyPairsOn G (rest.erase b)) := by
  classical
  obtain ⟨K₁, K₂, rfl, hK₁_nadj, hab⟩ := firstAdj_eq_some_iff.mp hfind
  have hlt₁ : ∀ x ∈ K₁, a < x := fun x hx ↦ hlt x (List.mem_append_left _ hx)
  have hb_notMem_K₁ : b ∉ K₁ := fun hbK₁ ↦ hK₁_nadj b hbK₁ hab
  have herase : (K₁ ++ b :: K₂).erase b = K₁ ++ K₂ := by
    rw [List.erase_append_right _ hb_notMem_K₁, List.erase_cons_head]
  rw [herase]
  unfold delayedGreedyPairsOn
  have hstep₀ : delayedGreedyStep G (∅, ∅) a = (∅, insert a ∅) := by
    simp [delayedGreedyStep]
  simp only [delayedGreedyFold, hstep₀, delayedGreedyFold_append]
  have h1 := delayedGreedyFold_insert_of_no_adj G a K₁ ∅ ∅
    (fun x hx ↦ (Finset.notMem_empty x hx).elim) hlt₁ hK₁_nadj
  rw [h1]
  set M₁ := (delayedGreedyFold G (∅, ∅) K₁).1
  set F₁ := (delayedGreedyFold G (∅, ∅) K₁).2
  have hF₁_gt : ∀ x ∈ F₁, a < x := by
    intro x hx
    rcases delayedGreedyFold_snd_subset G K₁ ∅ ∅ x hx with hx0 | hxK₁
    · exact (Finset.notMem_empty x hx0).elim
    · exact hlt₁ x hxK₁
  have ha_notMem_F₁ : a ∉ F₁ := fun h ↦ lt_irrefl a (hF₁_gt a h)
  have hstep_b : delayedGreedyStep G (M₁, insert a F₁) b = (insert (a, b) M₁, F₁) := by
    simp only [delayedGreedyStep]
    have hne : ((insert a F₁).filter (fun i ↦ G.Adj i b)).Nonempty :=
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_insert_self a F₁, hab⟩⟩
    have hmin : ((insert a F₁).filter (fun i ↦ G.Adj i b)).min' hne = a := by
      apply le_antisymm
      · exact Finset.min'_le _ a (Finset.mem_filter.mpr ⟨Finset.mem_insert_self a F₁, hab⟩)
      · apply Finset.le_min'
        intro x hx
        rcases Finset.mem_insert.mp (Finset.mem_filter.mp hx).1 with rfl | hxF₁
        · exact le_rfl
        · exact le_of_lt (hF₁_gt x hxF₁)
    simp only [hne, ↓reduceDIte, hmin, Finset.erase_insert ha_notMem_F₁]
  rw [hstep_b, (delayedGreedyFold_union G K₂ (insert (a, b) M₁) F₁).1,
    (delayedGreedyFold_union G K₂ M₁ F₁).1]
  ext p
  simp

/-- **Equivalence of Algorithm 1 and Algorithm 2 (`main.tex:91, 275`)**: for every graph `G` on
`Fin n` and every strictly increasing vertex list `L`, the greedy algorithm and the
delayed-greedy algorithm return the exact same set of matching pairs. -/
theorem delayedGreedyPairsOn_eq_greedyPairsOn (G : SimpleGraph (Fin n)) :
    ∀ L : List (Fin n), L.Pairwise (· < ·) →
      delayedGreedyPairsOn G L = greedyPairsOn G L := by
  classical
  intro L hL
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | ind k ih =>
    cases L with
    | nil => rfl
    | cons a rest =>
      have ha_lt : ∀ x ∈ rest, a < x := (List.pairwise_cons.mp hL).1
      have hrest_pw : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hL).2
      have ha_notMem : a ∉ rest := fun h ↦ lt_irrefl a (ha_lt a h)
      have hrest_nodup : rest.Nodup := hrest_pw.imp (fun h ↦ ne_of_lt h)
      cases hfind : firstAdj G a rest with
      | none =>
        have hnone : ∀ x ∈ rest, ¬ G.Adj a x := firstAdj_eq_none_iff.mp hfind
        rw [delayedGreedyPairsOn_cons_none G a rest ha_lt hnone,
          greedyPairsOn_cons_none G a rest hnone]
        exact ih rest.length (by simp at hlen; omega) rest hrest_pw rfl
      | some b =>
        rw [delayedGreedyPairsOn_cons_some G a b rest ha_lt hfind,
          greedyPairsOn_cons_some G a b rest ha_notMem hrest_nodup hfind]
        congr 1
        have hb_mem : b ∈ rest := mem_of_firstAdj_eq_some hfind
        have herase_len : (rest.erase b).length < k := by
          rw [List.length_erase_of_mem hb_mem]
          simp only [List.length_cons] at hlen
          omega
        exact ih (rest.erase b).length herase_len (rest.erase b)
          (hrest_pw.sublist List.erase_sublist) rfl

/-- Every pair `(i, j)` produced by `greedyPairsOn G L` on a strictly increasing list `L` has
endpoints in `L`, satisfies `i < j` (`main.tex:77`), and forms a valid matching pair set. -/
theorem greedyPairsOn_spec (G : SimpleGraph (Fin n)) :
    ∀ L : List (Fin n), L.Pairwise (· < ·) →
      IsMatchingPairs G (greedyPairsOn G L) ∧
      (∀ p ∈ greedyPairsOn G L, p.1 ∈ L ∧ p.2 ∈ L ∧ p.1 < p.2) := by
  classical
  intro L hL
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | ind k ih =>
    cases L with
    | nil =>
      exact ⟨isMatchingPairs_empty G, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | cons a rest =>
      have ha_lt : ∀ x ∈ rest, a < x := (List.pairwise_cons.mp hL).1
      have hrest_pw : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hL).2
      have ha_notMem : a ∉ rest := fun h ↦ lt_irrefl a (ha_lt a h)
      have hrest_nodup : rest.Nodup := hrest_pw.imp (fun h ↦ ne_of_lt h)
      cases hfind : firstAdj G a rest with
      | none =>
        have hnone : ∀ x ∈ rest, ¬ G.Adj a x := firstAdj_eq_none_iff.mp hfind
        rw [greedyPairsOn_cons_none G a rest hnone]
        obtain ⟨hm, hmem⟩ := ih rest.length (by simp at hlen; omega) rest hrest_pw rfl
        exact ⟨hm, fun p hp ↦
          let ⟨h1, h2, hlt⟩ := hmem p hp
          ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2, hlt⟩⟩
      | some b =>
        rw [greedyPairsOn_cons_some G a b rest ha_notMem hrest_nodup hfind]
        have hb_mem : b ∈ rest := mem_of_firstAdj_eq_some hfind
        have hab : G.Adj a b := adj_of_firstAdj_eq_some hfind
        have herase_len : (rest.erase b).length < k := by
          rw [List.length_erase_of_mem hb_mem]
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨hm, hmem⟩ := ih (rest.erase b).length herase_len (rest.erase b)
          (hrest_pw.sublist List.erase_sublist) rfl
        have hb_notMem_erase : b ∉ rest.erase b := fun h ↦
          (hrest_nodup.mem_erase_iff.mp h).1 rfl
        have ha_notMem_erase : a ∉ rest.erase b := fun h ↦ ha_notMem (List.mem_of_mem_erase h)
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact hab
          · exact hm.adj p hp'
        · intro p hp q hq hne
          rcases Finset.mem_insert.mp hp with rfl | hp' <;>
            rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact (hne rfl).elim
          · obtain ⟨hq1, hq2, _⟩ := hmem q hq'
            exact ⟨fun h ↦ ha_notMem_erase ((show a = q.1 from h) ▸ hq1),
              fun h ↦ ha_notMem_erase ((show a = q.2 from h) ▸ hq2),
              fun h ↦ hb_notMem_erase ((show b = q.1 from h) ▸ hq1),
              fun h ↦ hb_notMem_erase ((show b = q.2 from h) ▸ hq2)⟩
          · obtain ⟨hp1, hp2, _⟩ := hmem p hp'
            exact ⟨fun h ↦ ha_notMem_erase ((show a = p.1 from h.symm) ▸ hp1),
              fun h ↦ hb_notMem_erase ((show b = p.1 from h.symm) ▸ hp1),
              fun h ↦ ha_notMem_erase ((show a = p.2 from h.symm) ▸ hp2),
              fun h ↦ hb_notMem_erase ((show b = p.2 from h.symm) ▸ hp2)⟩
          · exact hm.disjoint p hp' q hq' hne
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact ⟨List.mem_cons_self, List.mem_cons_of_mem a hb_mem, ha_lt b hb_mem⟩
          · obtain ⟨h1, h2, hlt⟩ := hmem p hp'
            exact ⟨List.mem_cons_of_mem a (List.mem_of_mem_erase h1),
              List.mem_cons_of_mem a (List.mem_of_mem_erase h2), hlt⟩

/-- Algorithm 1 (`alg:greedy_basic`) on a general graph `G : SimpleGraph V` with vertex ordering
`σ : Fin n ≃ V`, returning a matching subgraph of `G`. -/
noncomputable def greedyMatching {V : Type*} (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) :
    G.Subgraph :=
  let G' : SimpleGraph (Fin n) := G.comap σ
  let P : Finset (Fin n × Fin n) := greedyPairsOn G' (List.finRange n)
  let hP : IsMatchingPairs G' P := (greedyPairsOn_spec G' (List.finRange n)
    (List.pairwise_lt_finRange n)).1
  let hP' : IsMatchingPairs G (P.map (prodMapEmbedding σ)) :=
    hP.map_equiv σ (fun _ _ ↦ Iff.rfl)
  subgraphOfPairs G _ hP'.adj

/-- Algorithm 2 (`alg:greedy_delay`) on a general graph `G : SimpleGraph V` with vertex ordering
`σ : Fin n ≃ V`, returning a matching subgraph of `G`. -/
noncomputable def delayedGreedyMatching {V : Type*} (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) :
    G.Subgraph :=
  let G' : SimpleGraph (Fin n) := G.comap σ
  let P : Finset (Fin n × Fin n) := delayedGreedyPairsOn G' (List.finRange n)
  let heq : P = greedyPairsOn G' (List.finRange n) :=
    delayedGreedyPairsOn_eq_greedyPairsOn G' (List.finRange n) (List.pairwise_lt_finRange n)
  let hP : IsMatchingPairs G' P :=
    heq ▸ (greedyPairsOn_spec G' (List.finRange n) (List.pairwise_lt_finRange n)).1
  let hP' : IsMatchingPairs G (P.map (prodMapEmbedding σ)) :=
    hP.map_equiv σ (fun _ _ ↦ Iff.rfl)
  subgraphOfPairs G _ hP'.adj

/-- Algorithm 1 (`greedyMatching`) always returns a valid matching of `G`. -/
theorem greedyMatching_isMatching {V : Type*} (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) :
    (greedyMatching G σ).IsMatching := by
  unfold greedyMatching
  exact ((greedyPairsOn_spec (G.comap σ) (List.finRange n)
    (List.pairwise_lt_finRange n)).1.map_equiv σ (fun _ _ ↦ Iff.rfl)).isMatching

/-- Algorithm 2 (`delayedGreedyMatching`) always returns a valid matching of `G`. -/
theorem delayedGreedyMatching_isMatching {V : Type*} (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) :
    (delayedGreedyMatching G σ).IsMatching := by
  unfold delayedGreedyMatching
  have heq := delayedGreedyPairsOn_eq_greedyPairsOn (G.comap σ) (List.finRange n)
    (List.pairwise_lt_finRange n)
  exact ((heq ▸ (greedyPairsOn_spec (G.comap σ) (List.finRange n)
    (List.pairwise_lt_finRange n)).1).map_equiv σ (fun _ _ ↦ Iff.rfl)).isMatching

/-- Algorithm 1 and Algorithm 2 return the exact same matching subgraph of `G` for every vertex
ordering `σ : Fin n ≃ V` (`main.tex:91, 275`). -/
theorem delayedGreedyMatching_eq_greedyMatching {V : Type*} (G : SimpleGraph V) {n : ℕ}
    (σ : Fin n ≃ V) :
    delayedGreedyMatching G σ = greedyMatching G σ := by
  unfold delayedGreedyMatching greedyMatching
  have heq : delayedGreedyPairsOn (G.comap σ) (List.finRange n) =
      greedyPairsOn (G.comap σ) (List.finRange n) :=
    delayedGreedyPairsOn_eq_greedyPairsOn (G.comap σ) (List.finRange n)
      (List.pairwise_lt_finRange n)
  ext v
  · simp [heq]
  · simp [heq]

/-- Cardinality of the edge set of `greedyMatching G σ` equals the number of greedy pairs. -/
theorem ncard_edgeSet_greedyMatching {V : Type*} (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) :
    (greedyMatching G σ).edgeSet.ncard = (greedyPairsOn (G.comap σ) (List.finRange n)).card := by
  unfold greedyMatching
  have hP := ((greedyPairsOn_spec (G.comap σ) (List.finRange n)
    (List.pairwise_lt_finRange n)).1.map_equiv σ (fun _ _ ↦ Iff.rfl))
  rw [hP.ncard_edgeSet, Finset.card_map]

/-- Every edge `(i, j)` added by Algorithm 1 on `List.finRange n` satisfies `i < j`
(`main.tex:77`). -/
theorem greedyPairsOn_fst_lt_snd (G : SimpleGraph (Fin n)) {p : Fin n × Fin n}
    (hp : p ∈ greedyPairsOn G (List.finRange n)) : p.1 < p.2 :=
  ((greedyPairsOn_spec G (List.finRange n) (List.pairwise_lt_finRange n)).2 p hp).2.2

theorem adj_delayedGreedyMatching {V : Type*} (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V)
    {u v : V} :
    (delayedGreedyMatching G σ).Adj u v ↔
      ∃ p ∈ delayedGreedyPairsOn (G.comap σ) (List.finRange n),
        (σ p.1 = u ∧ σ p.2 = v) ∨ (σ p.1 = v ∧ σ p.2 = u) := by
  unfold delayedGreedyMatching
  rw [adj_subgraphOfPairs]
  simp only [Finset.mem_map]
  constructor
  · rintro (⟨p, hp, hEq⟩ | ⟨p, hp, hEq⟩)
    · exact ⟨p, hp, Or.inl (Prod.mk.inj hEq)⟩
    · exact ⟨p, hp, Or.inr (Prod.mk.inj hEq)⟩
  · rintro ⟨p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl ⟨p, hp, Prod.ext h1 h2⟩
    · exact Or.inr ⟨p, hp, Prod.ext h1 h2⟩

theorem adj_greedyMatching {V : Type*} (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V)
    {u v : V} :
    (greedyMatching G σ).Adj u v ↔
      ∃ p ∈ greedyPairsOn (G.comap σ) (List.finRange n),
        (σ p.1 = u ∧ σ p.2 = v) ∨ (σ p.1 = v ∧ σ p.2 = u) := by
  rw [← delayedGreedyMatching_eq_greedyMatching, adj_delayedGreedyMatching,
    delayedGreedyPairsOn_eq_greedyPairsOn _ _ (List.pairwise_lt_finRange n)]

end GreedyAlgorithms

/-! ## Tree ancestor helpers and Definitions 1–3 (Clique-trees and RDV graphs) -/

section TreeRepresentations

variable {V U : Type*}

/-- The downward path from `t` to `b` in a rooted tree `(T, root)`: all nodes `u` that are
descendants of `t` and ancestors of `b`. -/
def downwardPath {T : SimpleGraph U} (hT : T.IsTree) (root t b : U) : Set U :=
  {u : U | hT.IsAncestor root t u ∧ hT.IsAncestor root u b}

theorem mem_downwardPath_iff {T : SimpleGraph U} (hT : T.IsTree) {root t b u : U} :
    u ∈ downwardPath hT root t b ↔ hT.IsAncestor root t u ∧ hT.IsAncestor root u b := Iff.rfl

/-- Ancestors of a fixed node `b` in a rooted tree are totally ordered by the ancestor relation. -/
theorem isAncestor_total_of_common_descendant {T : SimpleGraph U} (hT : T.IsTree) {root u v b : U}
    (hu : hT.IsAncestor root u b) (hv : hT.IsAncestor root v b) :
    hT.IsAncestor root u v ∨ hT.IsAncestor root v u := by
  have h1 : hT.uniquePath root b = (hT.uniquePath root u).append (hT.uniquePath u b) :=
    (hT.uniquePath_append_of_mem_support hu).symm
  have hv_mem : v ∈ ((hT.uniquePath root u).append (hT.uniquePath u b)).support := by
    rw [← h1]; exact hv
  rw [Walk.support_append] at hv_mem
  rcases List.mem_append.mp hv_mem with hv1 | hv2
  · exact Or.inr hv1
  · have hv2' : v ∈ (hT.uniquePath u b).support := List.mem_of_mem_tail hv2
    have h2 : hT.uniquePath u b = (hT.uniquePath u v).append (hT.uniquePath v b) :=
      (hT.uniquePath_append_of_mem_support hv2').symm
    have hp : ((hT.uniquePath root u).append (hT.uniquePath u v)).IsPath := by
      have hpath : (((hT.uniquePath root u).append (hT.uniquePath u v)).append
          (hT.uniquePath v b)).IsPath := by
        rw [← Walk.append_assoc, ← h2, ← h1]
        exact hT.uniquePath_isPath root b
      exact hpath.of_append_left
    have heq : hT.uniquePath root v = (hT.uniquePath root u).append (hT.uniquePath u v) :=
      (hT.uniquePath_eq_of_isPath hp).symm
    refine Or.inl ?_
    rw [IsTree.isAncestor_def, heq, Walk.support_append]
    exact List.mem_append_left _ (Walk.end_mem_support _)

/-- Among two ancestors `u, v` of a common node `b`, `u` is an ancestor of `v` if and only if
`T.dist root u ≤ T.dist root v`. -/
theorem isAncestor_iff_dist_le_of_common_descendant {T : SimpleGraph U} (hT : T.IsTree)
    {root u v b : U} (hu : hT.IsAncestor root u b) (hv : hT.IsAncestor root v b) :
    hT.IsAncestor root u v ↔ T.dist root u ≤ T.dist root v := by
  constructor
  · intro huv
    exact hT.vertexLength_le_of_isAncestor huv
  · intro hle
    rcases isAncestor_total_of_common_descendant hT hu hv with huv | hvu
    · exact huv
    · by_cases heq : u = v
      · subst heq; exact hT.isAncestor_refl root u
      · have hlt := hT.vertexLength_lt_of_isAncestor_ne hvu (Ne.symm heq)
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlt
        omega

/-- Two ancestors of a common node `b` at the same distance from the root must be equal. -/
theorem eq_of_isAncestor_of_dist_eq {T : SimpleGraph U} (hT : T.IsTree) {root u v b : U}
    (hu : hT.IsAncestor root u b) (hv : hT.IsAncestor root v b)
    (hdist : T.dist root u = T.dist root v) : u = v := by
  have h1 := (isAncestor_iff_dist_le_of_common_descendant hT hu hv).mpr (le_of_eq hdist)
  have h2 := (isAncestor_iff_dist_le_of_common_descendant hT hv hu).mpr (le_of_eq hdist.symm)
  exact hT.isAncestor_antisymm h1 h2

/-- Pointwise characterization of the support of `hT.uniquePath t b` when `t` is an ancestor of
`b`. -/
theorem mem_uniquePath_support_iff_downwardPath {T : SimpleGraph U} (hT : T.IsTree)
    {root t b u : U} (htb : hT.IsAncestor root t b) :
    u ∈ (hT.uniquePath t b).support ↔ hT.IsAncestor root t u ∧ hT.IsAncestor root u b := by
  constructor
  · intro hu
    have h1 : hT.uniquePath root b = (hT.uniquePath root t).append (hT.uniquePath t b) :=
      (hT.uniquePath_append_of_mem_support htb).symm
    have h2 : hT.uniquePath t b = (hT.uniquePath t u).append (hT.uniquePath u b) :=
      (hT.uniquePath_append_of_mem_support hu).symm
    have hub : hT.IsAncestor root u b := by
      rw [IsTree.isAncestor_def, h1, Walk.support_append]
      by_cases hut : u = t
      · subst hut; exact List.mem_append_left _ (Walk.end_mem_support _)
      · refine List.mem_append_right _ ?_
        cases hp : hT.uniquePath t b with
        | nil =>
          simp only [hp, Walk.support_nil, List.mem_singleton] at hu
          exact (hut hu).elim
        | cons hadj rest =>
          simp only [hp, Walk.support_cons, List.mem_cons] at hu
          rcases hu with rfl | hrest
          · exact (hut rfl).elim
          · exact hrest
    have htu : hT.IsAncestor root t u := by
      have hp : ((hT.uniquePath root t).append (hT.uniquePath t u)).IsPath := by
        have hpath : (((hT.uniquePath root t).append (hT.uniquePath t u)).append
            (hT.uniquePath u b)).IsPath := by
          rw [← Walk.append_assoc, ← h2, ← h1]
          exact hT.uniquePath_isPath root b
        exact hpath.of_append_left
      have heq : hT.uniquePath root u = (hT.uniquePath root t).append (hT.uniquePath t u) :=
        (hT.uniquePath_eq_of_isPath hp).symm
      rw [IsTree.isAncestor_def, heq, Walk.support_append]
      exact List.mem_append_left _ (Walk.end_mem_support _)
    exact ⟨htu, hub⟩
  · rintro ⟨htu, hub⟩
    have h1 : hT.uniquePath root b = (hT.uniquePath root t).append (hT.uniquePath t b) :=
      (hT.uniquePath_append_of_mem_support htb).symm
    have hu_mem : u ∈ ((hT.uniquePath root t).append (hT.uniquePath t b)).support := by
      rw [← h1]; exact hub
    rw [Walk.support_append] at hu_mem
    rcases List.mem_append.mp hu_mem with hu1 | hu2
    · have hut : hT.IsAncestor root u t := hu1
      have rfl_ut : u = t := hT.isAncestor_antisymm hut htu
      subst rfl_ut
      exact Walk.start_mem_support _
    · exact List.mem_of_mem_tail hu2

/-- The downward path from `t` to `b` coincides with the support of `hT.uniquePath t b` whenever
`t` is an ancestor of `b`. -/
theorem downwardPath_eq_uniquePath_support {T : SimpleGraph U} (hT : T.IsTree) {root t b : U}
    (htb : hT.IsAncestor root t b) :
    downwardPath hT root t b = {u : U | u ∈ (hT.uniquePath t b).support} := by
  ext u
  rw [mem_downwardPath_iff, Set.mem_ofPred_eq, mem_uniquePath_support_iff_downwardPath hT htb]

/-- Every downward path from `t` to `b` (with `t` an ancestor of `b`) induces a connected
subtree of `T`. -/
theorem downwardPath_connected {T : SimpleGraph U} (hT : T.IsTree) {root t b : U}
    (htb : hT.IsAncestor root t b) :
    (T.induce (downwardPath hT root t b)).Connected := by
  have ht_mem : t ∈ downwardPath hT root t b := ⟨hT.isAncestor_refl root t, htb⟩
  have : Nonempty (downwardPath hT root t b) := ⟨⟨t, ht_mem⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  have hreach_t : ∀ z : downwardPath hT root t b,
      (T.induce (downwardPath hT root t b)).Reachable ⟨t, ht_mem⟩ z := by
    rintro ⟨z, htz, hzb⟩
    have hsub : ∀ w ∈ (hT.uniquePath t z).support, w ∈ downwardPath hT root t b := by
      intro w hw
      rw [mem_uniquePath_support_iff_downwardPath hT htz] at hw
      exact ⟨hw.1, hT.isAncestor_trans hw.2 hzb⟩
    exact ⟨(hT.uniquePath t z).induce (downwardPath hT root t b) hsub⟩
  exact (hreach_t x).symm.trans (hreach_t y)

/-- In a tree `T`, a connected induced vertex set `S` is path-convex: for any `x, y ∈ S`, every
node on `hT.uniquePath x y` lies in `S`. -/
theorem mem_of_mem_uniquePath_support_of_connected {T : SimpleGraph U} (hT : T.IsTree)
    {S : Set U} (hS : (T.induce S).Connected) {x y z : U} (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ (hT.uniquePath x y).support) : z ∈ S := by
  classical
  obtain ⟨w⟩ := hS ⟨x, hx⟩ ⟨y, hy⟩
  let p := (w.map (Embedding.induce S).toHom).toPath
  have hp_eq : p.1 = hT.uniquePath x y := hT.uniquePath_eq_of_isPath p.2
  have hz' : z ∈ (w.map (Embedding.induce S).toHom).support := by
    rw [← hp_eq] at hz
    exact Walk.support_toPath_subset_support _ hz
  rw [Walk.support_map, List.mem_map] at hz'
  obtain ⟨⟨u, hu⟩, _, rfl⟩ := hz'
  exact hu

/-- In a rooted tree `(T, root)`, any two nodes `x, y` have a common ancestor `a` lying on
`hT.uniquePath x y`. -/
theorem exists_common_ancestor_mem_uniquePath {T : SimpleGraph U} (hT : T.IsTree)
    (root x y : U) :
    ∃ a ∈ (hT.uniquePath x y).support, hT.IsAncestor root a x ∧ hT.IsAncestor root a y := by
  classical
  let C : Finset U := hT.ancestorFinset root x ∩ hT.ancestorFinset root y
  have hC : C.Nonempty := ⟨root, Finset.mem_inter.mpr
    ⟨(hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root root x),
     (hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root root y)⟩⟩
  obtain ⟨a, haC, hmax⟩ := C.exists_max_image (fun u ↦ T.dist root u) hC
  have hax : hT.IsAncestor root a x := (hT.mem_ancestorFinset_iff).mp (Finset.mem_inter.mp haC).1
  have hay : hT.IsAncestor root a y := (hT.mem_ancestorFinset_iff).mp (Finset.mem_inter.mp haC).2
  have hdisj : ∀ z ∈ (hT.uniquePath x a).support, z ∈ (hT.uniquePath a y).support → z = a := by
    intro z hzx hzy
    rw [← hT.uniquePath_reverse a x, Walk.support_reverse, List.mem_reverse,
      mem_uniquePath_support_iff_downwardPath hT hax] at hzx
    rw [mem_uniquePath_support_iff_downwardPath hT hay] at hzy
    have hzC : z ∈ C := Finset.mem_inter.mpr
      ⟨(hT.mem_ancestorFinset_iff).mpr hzx.2, (hT.mem_ancestorFinset_iff).mpr hzy.2⟩
    have hle := hmax z hzC
    have hge : T.dist root a ≤ T.dist root z := hT.vertexLength_le_of_isAncestor hzx.1
    exact eq_of_isAncestor_of_dist_eq hT hzx.2 hax (le_antisymm hle hge)
  have hpath : ((hT.uniquePath x a).append (hT.uniquePath a y)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨(hT.uniquePath_isPath x a).support_nodup,
      (hT.uniquePath_isPath a y).support_nodup.sublist (List.tail_sublist _), ?_⟩
    intro z hzx w hw_tail hzw
    subst hzw
    have hzy : z ∈ (hT.uniquePath a y).support := List.mem_of_mem_tail hw_tail
    have hza : z = a := hdisj z hzx hzy
    subst hza
    have hnodup := (hT.uniquePath_isPath z y).support_nodup
    cases hp : hT.uniquePath z y with
    | nil => simp at hw_tail
    | cons hadj rest =>
      simp only [hp, Walk.support_cons, List.nodup_cons] at hnodup
      simp only [hp, Walk.support_cons, List.tail_cons] at hw_tail
      exact hnodup.1 hw_tail
  have heq : (hT.uniquePath x a).append (hT.uniquePath a y) = hT.uniquePath x y :=
    hT.uniquePath_eq_of_isPath hpath
  refine ⟨a, ?_, hax, hay⟩
  rw [← heq, Walk.support_append]
  exact List.mem_append_left _ (Walk.end_mem_support _)

/-- **Definition 1 (`main.tex:205-206`)**: A representation of a graph `G` as a vertex-intersection
graph of subtrees of a host tree `T` (a *clique-tree*). -/
structure CliqueTreeRep (G : SimpleGraph V) (T : SimpleGraph U) where
  /-- The host graph `T` is a tree. -/
  isTree : T.IsTree
  /-- The subtree `T(v)` of `T` assigned to each vertex `v` of `G`. -/
  subtree : V → Set U
  /-- Each `T(v)` is a nonempty connected subtree of `T`. -/
  subtree_connected : ∀ v : V, (T.induce (subtree v)).Connected
  /-- Two distinct vertices are adjacent in `G` iff their subtrees share at least one node. -/
  adj_iff : ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ (subtree u ∩ subtree v).Nonempty

/-- **Definition 2 (`main.tex:212-215`)**: A rooted clique-tree representation of `G` with host
tree `T` rooted at `root`. -/
structure RootedCliqueTreeRep (G : SimpleGraph V) (T : SimpleGraph U) (root : U)
    extends CliqueTreeRep G T where

namespace RootedCliqueTreeRep

variable {G : SimpleGraph V} {T : SimpleGraph U} {root : U}

/-- Every vertex subtree `T(v)` in a rooted clique-tree has a unique topmost node `t(v)` that is
an ancestor of every node in `T(v)`. -/
theorem existsUnique_top (R : RootedCliqueTreeRep G T root) (v : V) :
    ∃! t ∈ R.subtree v, ∀ u ∈ R.subtree v, R.isTree.IsAncestor root t u := by
  classical
  obtain ⟨u₀, hu₀⟩ := (R.subtree_connected v).nonempty
  have hD : ∃ d : ℕ, ∃ u ∈ R.subtree v, T.dist root u = d := ⟨T.dist root u₀, u₀, hu₀, rfl⟩
  obtain ⟨t, ht_mem, ht_dist⟩ := Nat.find_spec hD
  have ht_min : ∀ u ∈ R.subtree v, T.dist root t ≤ T.dist root u := by
    intro u hu
    rw [ht_dist]
    exact Nat.find_min' hD ⟨u, hu, rfl⟩
  have ht_anc : ∀ u ∈ R.subtree v, R.isTree.IsAncestor root t u := by
    intro u hu
    obtain ⟨a, ha_path, hat, hau⟩ := exists_common_ancestor_mem_uniquePath R.isTree root t u
    have ha_mem : a ∈ R.subtree v :=
      mem_of_mem_uniquePath_support_of_connected R.isTree (R.subtree_connected v) ht_mem hu ha_path
    have hle : T.dist root a ≤ T.dist root t := R.isTree.vertexLength_le_of_isAncestor hat
    have hge : T.dist root t ≤ T.dist root a := ht_min a ha_mem
    have hta : t = a := eq_of_isAncestor_of_dist_eq R.isTree (R.isTree.isAncestor_refl root t) hat
      (le_antisymm hge hle)
    exact hta ▸ hau
  refine ⟨t, ⟨ht_mem, ht_anc⟩, ?_⟩
  rintro t' ⟨ht'_mem, ht'_anc⟩
  exact R.isTree.isAncestor_antisymm (ht'_anc t ht_mem) (ht_anc t' ht'_mem)

/-- The topmost (closest to the root) node `t(v)` in the subtree `T(v)` (`main.tex:213`). -/
noncomputable def top (R : RootedCliqueTreeRep G T root) (v : V) : U :=
  Classical.choose (R.existsUnique_top v)

theorem top_mem (R : RootedCliqueTreeRep G T root) (v : V) : R.top v ∈ R.subtree v :=
  (Classical.choose_spec (R.existsUnique_top v)).1.1

theorem top_isAncestor (R : RootedCliqueTreeRep G T root) (v : V) {u : U} (hu : u ∈ R.subtree v) :
    R.isTree.IsAncestor root (R.top v) u :=
  (Classical.choose_spec (R.existsUnique_top v)).1.2 u hu

theorem dist_top_le (R : RootedCliqueTreeRep G T root) (v : V) {u : U} (hu : u ∈ R.subtree v) :
    T.dist root (R.top v) ≤ T.dist root u :=
  R.isTree.vertexLength_le_of_isAncestor (R.top_isAncestor v hu)

theorem eq_top_of_mem_of_isAncestor (R : RootedCliqueTreeRep G T root) (v : V) {t : U}
    (ht : t ∈ R.subtree v) (hanc : ∀ u ∈ R.subtree v, R.isTree.IsAncestor root t u) :
    t = R.top v :=
  (Classical.choose_spec (R.existsUnique_top v)).2 t ⟨ht, hanc⟩

theorem eq_top_of_mem_of_dist_le (R : RootedCliqueTreeRep G T root) (v : V) {t : U}
    (ht : t ∈ R.subtree v) (hdist : T.dist root t ≤ T.dist root (R.top v)) :
    t = R.top v :=
  eq_of_isAncestor_of_dist_eq R.isTree (R.isTree.isAncestor_refl root t) (R.top_isAncestor v ht)
    (le_antisymm hdist (R.dist_top_le v ht))

/-- If two subtrees `T(u)` and `T(v)` intersect and `y(t(v)) ≤ y(t(u))`, then `t(u) ∈ T(v)`. -/
theorem top_mem_of_inter_of_dist_le (R : RootedCliqueTreeRep G T root) {u v : V}
    (hinter : (R.subtree u ∩ R.subtree v).Nonempty)
    (hdist : T.dist root (R.top v) ≤ T.dist root (R.top u)) :
    R.top u ∈ R.subtree v := by
  obtain ⟨w, hwu, hwv⟩ := hinter
  have htu_w : R.isTree.IsAncestor root (R.top u) w := R.top_isAncestor u hwu
  have htv_w : R.isTree.IsAncestor root (R.top v) w := R.top_isAncestor v hwv
  have htv_tu : R.isTree.IsAncestor root (R.top v) (R.top u) :=
    (isAncestor_iff_dist_le_of_common_descendant R.isTree htv_w htu_w).mpr hdist
  have hmem_path : R.top u ∈ (R.isTree.uniquePath (R.top v) w).support :=
    (mem_uniquePath_support_iff_downwardPath R.isTree htv_w).mpr ⟨htv_tu, htu_w⟩
  exact mem_of_mem_uniquePath_support_of_connected R.isTree (R.subtree_connected v)
    (R.top_mem v) hwv hmem_path

/-- **Definition 2 (`main.tex:214-215`)**: A *bottom-up enumeration* of `G` with respect to a
rooted clique-tree `R` is a vertex order `σ : Fin n ≃ V` sorted by decreasing distance of `t(v)`
to the root (ties broken arbitrarily). -/
def IsBottomUpOrder (R : RootedCliqueTreeRep G T root) {n : ℕ} (σ : Fin n ≃ V) : Prop :=
  ∀ ⦃i j : Fin n⦄, i ≤ j → T.dist root (R.top (σ j)) ≤ T.dist root (R.top (σ i))

theorem IsBottomUpOrder.dist_le {R : RootedCliqueTreeRep G T root} {n : ℕ} {σ : Fin n ≃ V}
    (hbu : R.IsBottomUpOrder σ) {i j : Fin n} (hij : i ≤ j) :
    T.dist root (R.top (σ j)) ≤ T.dist root (R.top (σ i)) :=
  hbu hij

theorem isBottomUpOrder_iff {R : RootedCliqueTreeRep G T root} {n : ℕ} {σ : Fin n ≃ V} :
    R.IsBottomUpOrder σ ↔
      ∀ ⦃i j : Fin n⦄, i ≤ j → T.dist root (R.top (σ j)) ≤ T.dist root (R.top (σ i)) :=
  Iff.rfl

/-- Every finite graph with a rooted clique-tree admits a bottom-up enumeration. -/
theorem exists_isBottomUpOrder [Fintype V] (R : RootedCliqueTreeRep G T root) :
    ∃ σ : Fin (Fintype.card V) ≃ V, R.IsBottomUpOrder σ := by
  classical
  let le : V → V → Bool := fun u v ↦ decide (T.dist root (R.top v) ≤ T.dist root (R.top u))
  let L : List V := (Finset.univ : Finset V).toList.mergeSort le
  have hperm : L.Perm (Finset.univ : Finset V).toList := List.mergeSort_perm _ _
  have hlen : L.length = Fintype.card V := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hmem : ∀ v : V, v ∈ L := fun v ↦
    hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ v))
  let e : Fin (Fintype.card V) ≃ V :=
    Equiv.ofBijective (fun i : Fin (Fintype.card V) ↦ L[i.val]'(by omega))
      ⟨fun i j hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij),
       fun v ↦ by
         obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hmem v)
         exact ⟨⟨k, by omega⟩, rfl⟩⟩
  refine ⟨e, fun i j hij ↦ ?_⟩
  have hsort : L.Pairwise (fun u v ↦ le u v = true) :=
    List.pairwise_mergeSort (le := le)
      (fun a b c hab hbc ↦ by
        simp only [le, decide_eq_true_eq] at hab hbc ⊢
        omega)
      (fun a b ↦ by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]
        omega) _
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hle := (List.pairwise_iff_getElem.mp hsort) i.val j.val (by rw [hlen]; exact i.isLt)
      (by rw [hlen]; exact j.isLt) hlt
    simp only [le, decide_eq_true_eq] at hle
    simp only [e]
    exact hle

/-- A node `u ∈ T(v)` is a *leaf of the rooted subtree* `T(v)` if no child of `u` in `T` lies
in `T(v)`. -/
def IsSubtreeLeaf (R : RootedCliqueTreeRep G T root) (v : V) (u : U) : Prop :=
  u ∈ R.subtree v ∧ ∀ c : U, R.isTree.IsChild root u c → c ∉ R.subtree v

/-- Every node in a finite rooted subtree `T(v)` is an ancestor of some leaf of `T(v)`. -/
theorem exists_isSubtreeLeaf_of_mem [Finite U] (R : RootedCliqueTreeRep G T root) (v : V)
    {u : U} (hu : u ∈ R.subtree v) :
    ∃ b : U, R.IsSubtreeLeaf v b ∧ R.isTree.IsAncestor root u b := by
  classical
  have : Fintype U := Fintype.ofFinite U
  let D : Finset U := Finset.univ.filter (fun w ↦ w ∈ R.subtree v ∧ R.isTree.IsAncestor root u w)
  have hD : D.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu,
    R.isTree.isAncestor_refl root u⟩⟩
  obtain ⟨b, hbD, hmax⟩ := D.exists_max_image (fun w ↦ T.dist root w) hD
  obtain ⟨_, hb_mem, hub⟩ := Finset.mem_filter.mp hbD
  refine ⟨b, ⟨hb_mem, fun c hbc hc_mem ↦ ?_⟩, hub⟩
  have hcD : c ∈ D := Finset.mem_filter.mpr
    ⟨Finset.mem_univ c, hc_mem, R.isTree.isAncestor_trans hub hbc.isAncestor⟩
  have hle := hmax c hcD
  have hdist : T.dist root c = T.dist root b + 1 := (R.isTree.isChild_iff_adj_and_dist_eq.mp hbc).2
  omega

end RootedCliqueTreeRep

/-- **Definition 3 (`main.tex:239-241`)**: An *RDV representation* of a graph `G` is a rooted
clique-tree `(T, root)` in which every vertex subtree `T(v)` is a downward path from `topNode v`
to `botNode v`. -/
structure RDVRep (G : SimpleGraph V) (T : SimpleGraph U) (root : U)
    extends RootedCliqueTreeRep G T root where
  /-- The top (closest to root) endpoint `t(v)` of the downward path `P(v)`. -/
  topNode : V → U
  /-- The bottom (farthest from root) endpoint `b(v)` of the downward path `P(v)`. -/
  botNode : V → U
  /-- `t(v)` is an ancestor of `b(v)` in `(T, root)`. -/
  top_isAncestor_bot : ∀ v : V, isTree.IsAncestor root (topNode v) (botNode v)
  /-- Each subtree `T(v)` is precisely the downward path from `t(v)` to `b(v)`. -/
  subtree_eq_downwardPath : ∀ v : V, subtree v = downwardPath isTree root (topNode v) (botNode v)

namespace RDVRep

variable {G : SimpleGraph V} {T : SimpleGraph U} {root : U}

/-- Construct an `RDVRep` directly from a rooted tree `(T, root)`, top/bottom endpoints `t, b`
with `t(v)` an ancestor of `b(v)`, and the intersection adjacency equivalence. -/
def ofTopBot (hT : T.IsTree) (root : U) (topNode botNode : V → U)
    (hanc : ∀ v : V, hT.IsAncestor root (topNode v) (botNode v))
    (hadj : ∀ u v : V, G.Adj u v ↔ u ≠ v ∧
      (downwardPath hT root (topNode u) (botNode u) ∩
        downwardPath hT root (topNode v) (botNode v)).Nonempty) :
    RDVRep G T root where
  isTree := hT
  subtree v := downwardPath hT root (topNode v) (botNode v)
  subtree_connected v := downwardPath_connected hT (hanc v)
  adj_iff := hadj
  topNode := topNode
  botNode := botNode
  top_isAncestor_bot := hanc
  subtree_eq_downwardPath _ := rfl

@[simp]
theorem ofTopBot_topNode (hT : T.IsTree) (root : U) (topNode botNode : V → U)
    (hanc : ∀ v : V, hT.IsAncestor root (topNode v) (botNode v))
    (hadj : ∀ u v : V, G.Adj u v ↔ u ≠ v ∧
      (downwardPath hT root (topNode u) (botNode u) ∩
        downwardPath hT root (topNode v) (botNode v)).Nonempty) (v : V) :
    (ofTopBot hT root topNode botNode hanc hadj).topNode v = topNode v := by rfl

@[simp]
theorem ofTopBot_botNode (hT : T.IsTree) (root : U) (topNode botNode : V → U)
    (hanc : ∀ v : V, hT.IsAncestor root (topNode v) (botNode v))
    (hadj : ∀ u v : V, G.Adj u v ↔ u ≠ v ∧
      (downwardPath hT root (topNode u) (botNode u) ∩
        downwardPath hT root (topNode v) (botNode v)).Nonempty) (v : V) :
    (ofTopBot hT root topNode botNode hanc hadj).botNode v = botNode v := by rfl

@[simp]
theorem top_eq_topNode (R : RDVRep G T root) (v : V) : R.top v = R.topNode v := by
  symm
  apply R.eq_top_of_mem_of_isAncestor v
  · rw [R.subtree_eq_downwardPath v]
    exact ⟨R.isTree.isAncestor_refl root _, R.top_isAncestor_bot v⟩
  · intro u hu
    rw [R.subtree_eq_downwardPath v] at hu
    exact hu.1

theorem botNode_mem (R : RDVRep G T root) (v : V) : R.botNode v ∈ R.subtree v := by
  rw [R.subtree_eq_downwardPath v]
  exact ⟨R.top_isAncestor_bot v, R.isTree.isAncestor_refl root _⟩

theorem mem_subtree_iff (R : RDVRep G T root) (v : V) {u : U} :
    u ∈ R.subtree v ↔ R.isTree.IsAncestor root (R.topNode v) u ∧
      R.isTree.IsAncestor root u (R.botNode v) := by
  rw [R.subtree_eq_downwardPath v]
  rfl

/-- Restrict an `RDVRep` of `G` to any induced subgraph `G.induce S`. -/
def induce (R : RDVRep G T root) (S : Set V) : RDVRep (G.induce S) T root :=
  RDVRep.ofTopBot R.isTree root (fun v ↦ R.topNode v.1) (fun v ↦ R.botNode v.1)
    (fun v ↦ R.top_isAncestor_bot v.1)
    (fun u v ↦ by
      simp only [SimpleGraph.induce_adj, ← R.subtree_eq_downwardPath]
      rw [R.adj_iff u.1 v.1, Subtype.coe_ne_coe])

@[simp]
theorem induce_topNode (R : RDVRep G T root) (S : Set V) (v : S) :
    (R.induce S).topNode v = R.topNode v.1 := by rfl

@[simp]
theorem induce_botNode (R : RDVRep G T root) (S : Set V) (v : S) :
    (R.induce S).botNode v = R.botNode v.1 := by rfl

end RDVRep

/-- **Definition 3 (`main.tex:239-241`)**: A graph `G` is a *rooted directed path graph*
(*RDV graph*) if it admits an RDV representation on some host tree. -/
def IsRDVGraph.{u} {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (U : Type u) (T : SimpleGraph U) (root : U), Nonempty (RDVRep G T root)

theorem isRDVGraph_iff.{u} {V : Type u} {G : SimpleGraph V} :
    IsRDVGraph G ↔ ∃ (U : Type u) (T : SimpleGraph U) (root : U), Nonempty (RDVRep G T root) :=
  Iff.rfl

/-- **Section 4 (`main.tex:517-525`)**: A rooted clique-tree representation of `G` in which every
vertex subtree `T(v)` is covered by at most `Δ` downward paths from `t(v)` to leaves of `T(v)`. -/
structure BoundedLeafCliqueTreeRep (G : SimpleGraph V) (T : SimpleGraph U) (root : U)
    (Δ : ℕ) extends RootedCliqueTreeRep G T root where
  /-- The leaf endpoints covering each subtree `T(v)`. -/
  leaves : V → Finset U
  /-- Each subtree has at least one leaf endpoint. -/
  leaves_nonempty : ∀ v : V, (leaves v).Nonempty
  /-- Each subtree has at most `Δ` leaf endpoints. -/
  leaves_card_le : ∀ v : V, (leaves v).card ≤ Δ
  /-- Every leaf endpoint of `T(v)` lies in `T(v)`. -/
  leaves_subset : ∀ v : V, (leaves v : Set U) ⊆ subtree v
  /-- Each subtree `T(v)` is the union of the downward paths from `t(v)` to its leaf endpoints. -/
  subtree_eq_biUnion_paths : ∀ v : V,
    subtree v = ⋃ b ∈ leaves v, downwardPath isTree root (toRootedCliqueTreeRep.top v) b

/-- Every finite rooted clique-tree whose subtrees each have at most `Δ` subtree-leaves
(`IsSubtreeLeaf`) induces a `BoundedLeafCliqueTreeRep G T root Δ` (`main.tex:522`). -/
noncomputable def RootedCliqueTreeRep.toBoundedLeaf [Finite U] {G : SimpleGraph V}
    {T : SimpleGraph U} {root : U} {Δ : ℕ} (R : RootedCliqueTreeRep G T root)
    (hΔ : ∀ v : V, {u : U | R.IsSubtreeLeaf v u}.ncard ≤ Δ) :
    BoundedLeafCliqueTreeRep G T root Δ := by
  classical
  have : Fintype U := Fintype.ofFinite U
  refine
    { toRootedCliqueTreeRep := R
      leaves := fun v ↦ Finset.univ.filter (fun u ↦ R.IsSubtreeLeaf v u)
      leaves_nonempty := fun v ↦ ?_
      leaves_card_le := fun v ↦ ?_
      leaves_subset := fun v u hu ↦ (Finset.mem_filter.mp hu).2.1
      subtree_eq_biUnion_paths := fun v ↦ ?_ }
  · obtain ⟨b, hb, _⟩ := R.exists_isSubtreeLeaf_of_mem v (R.top_mem v)
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
  · have hcoe : ((Finset.univ.filter (fun u ↦ R.IsSubtreeLeaf v u) : Finset U) : Set U) =
        {u : U | R.IsSubtreeLeaf v u} := by
      ext u; simp
    have hcard : (Finset.univ.filter (fun u ↦ R.IsSubtreeLeaf v u)).card =
        {u : U | R.IsSubtreeLeaf v u}.ncard := by
      rw [← hcoe, Set.ncard_coe_finset]
    rw [hcard]
    exact hΔ v
  · ext u
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hu
      obtain ⟨b, hb, hub⟩ := R.exists_isSubtreeLeaf_of_mem v hu
      exact ⟨b, hb, R.top_isAncestor v hu, hub⟩
    · rintro ⟨b, hb, htu, hub⟩
      have htb : R.isTree.IsAncestor root (R.top v) b := R.top_isAncestor v hb.1
      have hu_path : u ∈ (R.isTree.uniquePath (R.top v) b).support :=
        (mem_uniquePath_support_iff_downwardPath R.isTree htb).mpr ⟨htu, hub⟩
      exact mem_of_mem_uniquePath_support_of_connected R.isTree (R.subtree_connected v)
        (R.top_mem v) hb.1 hu_path

/-- Every RDV representation is a `BoundedLeafCliqueTreeRep` with `Δ = 1`. -/
def RDVRep.toBoundedLeaf {G : SimpleGraph V} {T : SimpleGraph U} {root : U}
    (R : RDVRep G T root) : BoundedLeafCliqueTreeRep G T root 1 where
  toRootedCliqueTreeRep := R.toRootedCliqueTreeRep
  leaves v := {R.botNode v}
  leaves_nonempty v := Finset.singleton_nonempty _
  leaves_card_le _ := le_rfl
  leaves_subset v u hu := by
    rw [Finset.mem_coe, Finset.mem_singleton] at hu
    subst hu
    exact R.botNode_mem v
  subtree_eq_biUnion_paths v := by
    simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
    rw [R.top_eq_topNode v]
    exact R.subtree_eq_downwardPath v

@[simp]
theorem RDVRep.toBoundedLeaf_toRootedCliqueTreeRep {G : SimpleGraph V} {T : SimpleGraph U}
    {root : U} (R : RDVRep G T root) :
    R.toBoundedLeaf.toRootedCliqueTreeRep = R.toRootedCliqueTreeRep := by rfl

@[simp]
theorem RDVRep.toBoundedLeaf_leaves {G : SimpleGraph V} {T : SimpleGraph U} {root : U}
    (R : RDVRep G T root) (v : V) :
    R.toBoundedLeaf.leaves v = {R.botNode v} := by rfl

end TreeRepresentations

end Papers.arxiv_2406_03632

end
