module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Diamantidis, Takis
   Konstantopoulos, Linglong Yuan, "A combinatorial approach to phase transitions in random
   graph isomorphism problems", arXiv:2410.00214, https://arxiv.org/abs/2410.00214. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2410_00214.MeasureHelpers
public import Papers.arxiv_2410_00214.Params

import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Bipartite Degree-{1,2} Edge Graphs and Component Classification

General theory of finite bipartite simple graphs `G : SimpleGraph (L ⊕ R)` whose vertex degrees
lie in `{1, 2}`, shared between the embedding and common-subgraph second-moment analyses of
Diamantidis–Konstantopoulos–Yuan (`arXiv:2410.00214`):

1. Bipartiteness `IsBipartiteSum`, degree bound `HasDegOneOrTwo`, and component vertex sets and
   degree-stratified counts `leftVerts`, `rightVerts`, `leftCount`, `rightCount`,
   `leftDegOneCount`, `leftDegTwoCount`, `rightDegOneCount`, `rightDegTwoCount`, `isAllDegTwo`.
2. Double counting, degree-1 parity and upper bound `≤ 2` (`card_degOne_in_component_le_two`),
   four-case component classification (`component_degOne_and_counts_cases`), and component-class
   count identities and inequalities.
3. Exact product formula `bipartiteEdgeGraph_prob_all_eq` for edge agreement across components.

## Main declarations

- `IsBipartiteSum`, `HasDegOneOrTwo`, `leftVerts`, `rightVerts`, `leftCount`, `rightCount`,
  `leftDegOneCount`, `leftDegTwoCount`, `rightDegOneCount`, `rightDegTwoCount`, `isAllDegTwo`.
- `leftCount_pos_and_rightCount_pos`, `leftDegOne_add_two_mul_leftDegTwo_eq_right`,
  `even_degOne_in_component`, `card_degOne_in_component_le_two`,
  `component_degOne_and_counts_cases`.
- `card_degOne_left_eq_sum_cases`, `card_degOne_right_eq_sum_cases`,
  `card_left_add_rightExtra_eq_card_right_add_leftExtra`,
  `sum_degTwo_classes_eq_card_right_sub_degOne`,
  `two_mul_card_allDegTwo_le_card_right_sub_degOne`,
  `card_right_sub_degOne_le_two_mul_sum_leftCount_sub_one`.
- `bipartiteEdgeGraph_prob_all_eq`.

## Source correspondence

- `isomphasetr_arxivV2.tex` `\label{taujkuno}`, `\label{propN2tris}`:
  `bipartiteEdgeGraph_prob_all_eq`.
- `isomphasetr_arxivV2.tex` `\label{classlem}`, `\label{ccut}`:
  `card_degOne_in_component_le_two`, `component_degOne_and_counts_cases`.
- `isomphasetr_arxivV2.tex` `\label{sigmaident}`, `\label{por1}`–`\label{por4}`:
  component-class count identities and inequalities.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_00214

open SimpleGraph
open scoped Finset

/-- Scoped finite-type instance on connected components of a finite simple graph. -/
noncomputable scoped instance instFintypeConnectedComponent {V : Type*} (G : SimpleGraph V)
    [Finite V] : Fintype G.ConnectedComponent :=
  Fintype.ofFinite G.ConnectedComponent

/-! ### 1. Bipartite sum graphs, degree-{1,2} bounds, and component counts -/

section Definitions

/-- Predicate asserting that `G : SimpleGraph (L ⊕ R)` has only edges between `L` and `R`. -/
def IsBipartiteSum {L R : Type*} (G : SimpleGraph (L ⊕ R)) : Prop :=
  ∀ u v : L ⊕ R, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)

/-- Characterization of `IsBipartiteSum`. -/
theorem isBipartiteSum_iff {L R : Type*} (G : SimpleGraph (L ⊕ R)) :
    IsBipartiteSum G ↔
      ∀ u v : L ⊕ R, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) :=
  Iff.rfl

/-- Bridge between `IsBipartiteSum G` and Mathlib's `SimpleGraph.IsBipartiteWith`. -/
theorem isBipartiteSum_iff_isBipartiteWith {L R : Type*} (G : SimpleGraph (L ⊕ R)) :
    IsBipartiteSum G ↔ G.IsBipartiteWith {u : L ⊕ R | u.isLeft} {u : L ⊕ R | u.isRight} :=
  ⟨fun h ↦ ⟨Set.disjoint_left.mpr fun u huL huR ↦ by cases u <;> simp at huL huR,
    fun u v hadj ↦ (isBipartiteSum_iff G).mp h u v hadj⟩,
   fun h ↦ (isBipartiteSum_iff G).mpr fun u v hadj ↦ h.mem_of_adj hadj⟩

/-- Extract `SimpleGraph.IsBipartiteWith` from `IsBipartiteSum`. -/
theorem IsBipartiteSum.isBipartiteWith {L R : Type*} {G : SimpleGraph (L ⊕ R)}
    (h : IsBipartiteSum G) :
    G.IsBipartiteWith {u : L ⊕ R | u.isLeft} {u : L ⊕ R | u.isRight} :=
  (isBipartiteSum_iff_isBipartiteWith G).mp h

/-- Any neighbor of a left vertex in a bipartite sum graph lies on the right. -/
theorem IsBipartiteSum.exists_inr_of_adj_inl {L R : Type*} {G : SimpleGraph (L ⊕ R)}
    (h : IsBipartiteSum G) {a : L} {v : L ⊕ R} (hadj : G.Adj (.inl a) v) :
    ∃ b : R, v = .inr b := by
  cases v with
  | inl a' =>
    rcases (isBipartiteSum_iff G).mp h _ _ hadj with ⟨_, hr⟩ | ⟨hr, _⟩ <;> simp at hr
  | inr b => exact ⟨b, rfl⟩

/-- Any neighbor of a right vertex in a bipartite sum graph lies on the left. -/
theorem IsBipartiteSum.exists_inl_of_adj_inr {L R : Type*} {G : SimpleGraph (L ⊕ R)}
    (h : IsBipartiteSum G) {b : R} {v : L ⊕ R} (hadj : G.Adj (.inr b) v) :
    ∃ a : L, v = .inl a := by
  cases v with
  | inl a => exact ⟨a, rfl⟩
  | inr b' =>
    rcases (isBipartiteSum_iff G).mp h _ _ hadj with ⟨hl, _⟩ | ⟨_, hl⟩ <;> simp at hl

/-- Predicate asserting that every vertex of `G : SimpleGraph (L ⊕ R)` has degree `1` or `2`. -/
def HasDegOneOrTwo {L R : Type*} [Fintype L] [Fintype R] (G : SimpleGraph (L ⊕ R))
    [DecidableRel G.Adj] : Prop :=
  ∀ v : L ⊕ R, G.degree v = 1 ∨ G.degree v = 2

/-- Characterization of `HasDegOneOrTwo`. -/
theorem hasDegOneOrTwo_iff {L R : Type*} [Fintype L] [Fintype R] (G : SimpleGraph (L ⊕ R))
    [DecidableRel G.Adj] :
    HasDegOneOrTwo G ↔ ∀ v : L ⊕ R, G.degree v = 1 ∨ G.degree v = 2 :=
  Iff.rfl

/-- Every vertex has degree at least `1` under `HasDegOneOrTwo`. -/
theorem HasDegOneOrTwo.one_le_degree {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (h : HasDegOneOrTwo G) (v : L ⊕ R) :
    1 ≤ G.degree v := by
  rcases (hasDegOneOrTwo_iff G).mp h v with h1 | h2 <;> omega

/-- Every vertex has degree at most `2` under `HasDegOneOrTwo`. -/
theorem HasDegOneOrTwo.degree_le_two {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (h : HasDegOneOrTwo G) (v : L ⊕ R) :
    G.degree v ≤ 2 := by
  rcases (hasDegOneOrTwo_iff G).mp h v with h1 | h2 <;> omega

/-- Left vertices belonging to connected component `C`. -/
noncomputable def leftVerts {L R : Type*} [Fintype L] (G : SimpleGraph (L ⊕ R))
    (C : G.ConnectedComponent) : Finset L := by
  classical exact Finset.univ.filter fun a : L ↦ G.connectedComponentMk (.inl a) = C

/-- Membership criterion for `leftVerts`. -/
@[simp]
theorem mem_leftVerts_iff {L R : Type*} [Fintype L] (G : SimpleGraph (L ⊕ R))
    (C : G.ConnectedComponent) (a : L) :
    a ∈ leftVerts G C ↔ G.connectedComponentMk (.inl a) = C := by
  classical rw [leftVerts, Finset.mem_filter]; simp

/-- Right vertices belonging to connected component `C`. -/
noncomputable def rightVerts {L R : Type*} [Fintype R] (G : SimpleGraph (L ⊕ R))
    (C : G.ConnectedComponent) : Finset R := by
  classical exact Finset.univ.filter fun b : R ↦ G.connectedComponentMk (.inr b) = C

/-- Membership criterion for `rightVerts`. -/
@[simp]
theorem mem_rightVerts_iff {L R : Type*} [Fintype R] (G : SimpleGraph (L ⊕ R))
    (C : G.ConnectedComponent) (b : R) :
    b ∈ rightVerts G C ↔ G.connectedComponentMk (.inr b) = C := by
  classical rw [rightVerts, Finset.mem_filter]; simp

/-- Number of left vertices in connected component `C`. -/
noncomputable def leftCount {L R : Type*} [Fintype L] (G : SimpleGraph (L ⊕ R))
    (C : G.ConnectedComponent) : ℕ :=
  (leftVerts G C).card

/-- Unfolding lemma for `leftCount`. -/
theorem leftCount_def {L R : Type*} [Fintype L] (G : SimpleGraph (L ⊕ R))
    (C : G.ConnectedComponent) : leftCount G C = (leftVerts G C).card := by
  rw [leftCount]

/-- Number of right vertices in connected component `C`. -/
noncomputable def rightCount {L R : Type*} [Fintype R] (G : SimpleGraph (L ⊕ R))
    (C : G.ConnectedComponent) : ℕ :=
  (rightVerts G C).card

/-- Unfolding lemma for `rightCount`. -/
theorem rightCount_def {L R : Type*} [Fintype R] (G : SimpleGraph (L ⊕ R))
    (C : G.ConnectedComponent) : rightCount G C = (rightVerts G C).card := by
  rw [rightCount]

/-- Number of degree-`1` left vertices in connected component `C`. -/
noncomputable def leftDegOneCount {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj] (C : G.ConnectedComponent) : ℕ :=
  ((leftVerts G C).filter fun a ↦ G.degree (.inl a) = 1).card

/-- Unfolding lemma for `leftDegOneCount`. -/
theorem leftDegOneCount_def {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj] (C : G.ConnectedComponent) :
    leftDegOneCount G C = ((leftVerts G C).filter fun a ↦ G.degree (.inl a) = 1).card := by
  rw [leftDegOneCount]

/-- Number of degree-`2` left vertices in connected component `C`. -/
noncomputable def leftDegTwoCount {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj] (C : G.ConnectedComponent) : ℕ :=
  ((leftVerts G C).filter fun a ↦ G.degree (.inl a) = 2).card

/-- Unfolding lemma for `leftDegTwoCount`. -/
theorem leftDegTwoCount_def {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj] (C : G.ConnectedComponent) :
    leftDegTwoCount G C = ((leftVerts G C).filter fun a ↦ G.degree (.inl a) = 2).card := by
  rw [leftDegTwoCount]

/-- Number of degree-`1` right vertices in connected component `C`. -/
noncomputable def rightDegOneCount {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj] (C : G.ConnectedComponent) : ℕ :=
  ((rightVerts G C).filter fun b ↦ G.degree (.inr b) = 1).card

/-- Unfolding lemma for `rightDegOneCount`. -/
theorem rightDegOneCount_def {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj] (C : G.ConnectedComponent) :
    rightDegOneCount G C = ((rightVerts G C).filter fun b ↦ G.degree (.inr b) = 1).card := by
  rw [rightDegOneCount]

/-- Number of degree-`2` right vertices in connected component `C`. -/
noncomputable def rightDegTwoCount {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj] (C : G.ConnectedComponent) : ℕ :=
  ((rightVerts G C).filter fun b ↦ G.degree (.inr b) = 2).card

/-- Unfolding lemma for `rightDegTwoCount`. -/
theorem rightDegTwoCount_def {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj] (C : G.ConnectedComponent) :
    rightDegTwoCount G C = ((rightVerts G C).filter fun b ↦ G.degree (.inr b) = 2).card := by
  rw [rightDegTwoCount]

/-- Predicate asserting that every vertex in component `C` has degree `2`. -/
def isAllDegTwo {L R : Type*} [Fintype L] [Fintype R] (G : SimpleGraph (L ⊕ R))
    [DecidableRel G.Adj] (C : G.ConnectedComponent) : Prop :=
  ∀ v : L ⊕ R, G.connectedComponentMk v = C → G.degree v = 2

/-- Classical decidability instance for `isAllDegTwo G C`. -/
noncomputable scoped instance instDecidableIsAllDegTwo {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj] (C : G.ConnectedComponent) :
    Decidable (isAllDegTwo G C) :=
  Classical.propDecidable _

/-- Characterization of `isAllDegTwo`. -/
theorem isAllDegTwo_iff {L R : Type*} [Fintype L] [Fintype R] (G : SimpleGraph (L ⊕ R))
    [DecidableRel G.Adj] (C : G.ConnectedComponent) :
    isAllDegTwo G C ↔ ∀ v : L ⊕ R, G.connectedComponentMk v = C → G.degree v = 2 :=
  Iff.rfl

private lemma filter_not_degOne_eq_degTwo {α : Type*} (s : Finset α) (d : α → ℕ)
    (hd : ∀ x, d x = 1 ∨ d x = 2) :
    s.filter (fun x ↦ ¬ d x = 1) = s.filter (fun x ↦ d x = 2) := by
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hx, hne⟩ ↦ ⟨hx, (hd x).resolve_left hne⟩, fun ⟨hx, h2⟩ ↦ ⟨hx, by omega⟩⟩

/-- Partition of `leftCount` into degree-`1` and degree-`2` vertices under `HasDegOneOrTwo`. -/
theorem leftDegOneCount_add_leftDegTwoCount {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hDeg : HasDegOneOrTwo G)
    (C : G.ConnectedComponent) :
    leftDegOneCount G C + leftDegTwoCount G C = leftCount G C := by
  rw [leftDegOneCount_def, leftDegTwoCount_def, leftCount_def,
    ← filter_not_degOne_eq_degTwo _ _ fun a ↦ (hasDegOneOrTwo_iff G).mp hDeg (.inl a)]
  exact (leftVerts G C).card_filter_add_card_filter_not _

/-- Partition of `rightCount` into degree-`1` and degree-`2` vertices under `HasDegOneOrTwo`. -/
theorem rightDegOneCount_add_rightDegTwoCount {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hDeg : HasDegOneOrTwo G)
    (C : G.ConnectedComponent) :
    rightDegOneCount G C + rightDegTwoCount G C = rightCount G C := by
  rw [rightDegOneCount_def, rightDegTwoCount_def, rightCount_def,
    ← filter_not_degOne_eq_degTwo _ _ fun b ↦ (hasDegOneOrTwo_iff G).mp hDeg (.inr b)]
  exact (rightVerts G C).card_filter_add_card_filter_not _

/-- Under `HasDegOneOrTwo`, `isAllDegTwo G C` holds iff there are no degree-`1` vertices in `C`. -/
theorem isAllDegTwo_iff_degOne_eq_zero {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hDeg : HasDegOneOrTwo G)
    (C : G.ConnectedComponent) :
    isAllDegTwo G C ↔ leftDegOneCount G C = 0 ∧ rightDegOneCount G C = 0 := by
  rw [isAllDegTwo_iff, leftDegOneCount_def, rightDegOneCount_def, Finset.card_eq_zero,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.filter_eq_empty_iff]
  refine ⟨fun h ↦ ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, fun ⟨hL, hR⟩ v hv ↦ ?_⟩
  · have := h (.inl a) ((mem_leftVerts_iff G C a).mp ha); omega
  · have := h (.inr b) ((mem_rightVerts_iff G C b).mp hb); omega
  · cases v with
    | inl a =>
      exact ((hasDegOneOrTwo_iff G).mp hDeg (.inl a)).resolve_left
        (hL ((mem_leftVerts_iff G C a).mpr hv))
    | inr b =>
      exact ((hasDegOneOrTwo_iff G).mp hDeg (.inr b)).resolve_left
        (hR ((mem_rightVerts_iff G C b).mpr hv))

end Definitions

/-! ### 2. Double counting and component degree-1 classification -/

section ComponentClassification

private lemma sum_fiberwise_filter_univ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (p : α → Prop) [DecidablePred p] :
    (∑ b : β, #{a ∈ Finset.univ.filter (fun a ↦ f a = b) | p a}) =
      #{a : α | p a} := by
  have h := Finset.card_eq_sum_card_fiberwise
    (f := f) (s := Finset.univ.filter p) (t := (Finset.univ : Finset β))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1; ext a; simp [and_comm]

/-- Sum of `leftCount G C` over all components equals `Fintype.card L`. -/
theorem sum_leftCount_eq_card {L R : Type*} [Fintype L] (G : SimpleGraph (L ⊕ R))
    [Fintype G.ConnectedComponent] :
    ∑ C : G.ConnectedComponent, leftCount G C = Fintype.card L := by
  classical
  have h := sum_fiberwise_filter_univ (fun a : L ↦ G.connectedComponentMk (.inl a)) (fun _ ↦ True)
  simpa [leftCount_def, leftVerts] using h

/-- Sum of `rightCount G C` over all components equals `Fintype.card R`. -/
theorem sum_rightCount_eq_card {L R : Type*} [Fintype R] (G : SimpleGraph (L ⊕ R))
    [Fintype G.ConnectedComponent] :
    ∑ C : G.ConnectedComponent, rightCount G C = Fintype.card R := by
  classical
  have h := sum_fiberwise_filter_univ (fun b : R ↦ G.connectedComponentMk (.inr b)) (fun _ ↦ True)
  simpa [rightCount_def, rightVerts] using h

/-- Sum of `leftDegOneCount G C` over components equals total degree-`1` left vertices. -/
theorem sum_leftDegOneCount_eq {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj] [Fintype G.ConnectedComponent] :
    ∑ C : G.ConnectedComponent, leftDegOneCount G C =
      (Finset.univ.filter fun a : L ↦ G.degree (.inl a) = 1).card := by
  classical
  simpa [leftDegOneCount_def, leftVerts] using
    sum_fiberwise_filter_univ (fun a : L ↦ G.connectedComponentMk (.inl a))
      (fun a ↦ G.degree (.inl a) = 1)

/-- Sum of `rightDegOneCount G C` over components equals total degree-`1` right vertices. -/
theorem sum_rightDegOneCount_eq {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj] [Fintype G.ConnectedComponent] :
    ∑ C : G.ConnectedComponent, rightDegOneCount G C =
      (Finset.univ.filter fun b : R ↦ G.degree (.inr b) = 1).card := by
  classical
  simpa [rightDegOneCount_def, rightVerts] using
    sum_fiberwise_filter_univ (fun b : R ↦ G.connectedComponentMk (.inr b))
      (fun b ↦ G.degree (.inr b) = 1)

/-- Sum of `rightDegTwoCount G C` over components equals total degree-`2` right vertices. -/
theorem sum_rightDegTwoCount_eq {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj] [Fintype G.ConnectedComponent] :
    ∑ C : G.ConnectedComponent, rightDegTwoCount G C =
      (Finset.univ.filter fun b : R ↦ G.degree (.inr b) = 2).card := by
  classical
  simpa [rightDegTwoCount_def, rightVerts] using
    sum_fiberwise_filter_univ (fun b : R ↦ G.connectedComponentMk (.inr b))
      (fun b ↦ G.degree (.inr b) = 2)

/-- Under `HasDegOneOrTwo`, right vertices partition into degree-`1` and degree-`2` sets. -/
theorem card_rightDegOne_add_rightDegTwo {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hDeg : HasDegOneOrTwo G) :
    (Finset.univ.filter fun b : R ↦ G.degree (.inr b) = 1).card +
      (Finset.univ.filter fun b : R ↦ G.degree (.inr b) = 2).card = Fintype.card R := by
  rw [← filter_not_degOne_eq_degTwo _ _ fun b ↦ (hasDegOneOrTwo_iff G).mp hDeg (.inr b),
    ← Finset.card_univ]
  exact (Finset.univ : Finset R).card_filter_add_card_filter_not _

/-- If every vertex in a bipartite sum graph has degree at least `1`, every connected component
contains at least one left vertex and at least one right vertex. -/
theorem leftCount_pos_and_rightCount_pos_of_one_le_degree {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hBip : IsBipartiteSum G)
    (hPos : ∀ v : L ⊕ R, 1 ≤ G.degree v) (C : G.ConnectedComponent) :
    1 ≤ leftCount G C ∧ 1 ≤ rightCount G C := by
  rcases C.nonempty_supp with ⟨v, hv⟩
  rw [ConnectedComponent.mem_supp_iff] at hv
  obtain ⟨w, hadj⟩ := (G.degree_pos_iff_exists_adj v).mp (hPos v)
  have hw : G.connectedComponentMk w = C := by
    rw [← hv]; exact (ConnectedComponent.sound hadj.reachable).symm
  cases v with
  | inl a =>
    obtain ⟨b, rfl⟩ := hBip.exists_inr_of_adj_inl hadj
    exact ⟨Finset.card_pos.mpr ⟨a, (mem_leftVerts_iff G C a).mpr hv⟩,
      Finset.card_pos.mpr ⟨b, (mem_rightVerts_iff G C b).mpr hw⟩⟩
  | inr b =>
    obtain ⟨a, rfl⟩ := hBip.exists_inl_of_adj_inr hadj
    exact ⟨Finset.card_pos.mpr ⟨a, (mem_leftVerts_iff G C a).mpr hw⟩,
      Finset.card_pos.mpr ⟨b, (mem_rightVerts_iff G C b).mpr hv⟩⟩

/-- Under `IsBipartiteSum` and `HasDegOneOrTwo`, every connected component has at least one left
vertex and at least one right vertex. -/
theorem leftCount_pos_and_rightCount_pos {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hBip : IsBipartiteSum G)
    (hDeg : HasDegOneOrTwo G) (C : G.ConnectedComponent) :
    1 ≤ leftCount G C ∧ 1 ≤ rightCount G C :=
  leftCount_pos_and_rightCount_pos_of_one_le_degree hBip hDeg.one_le_degree C

private noncomputable def compLeftSet {L R : Type*} [Fintype L] (G : SimpleGraph (L ⊕ R))
    (C : G.ConnectedComponent) : Finset (L ⊕ R) :=
  (leftVerts G C).map ⟨.inl, Sum.inl_injective⟩

private noncomputable def compRightSet {L R : Type*} [Fintype R] (G : SimpleGraph (L ⊕ R))
    (C : G.ConnectedComponent) : Finset (L ⊕ R) :=
  (rightVerts G C).map ⟨.inr, Sum.inr_injective⟩

private lemma compLeftSet_disjoint_compRightSet {L R : Type*} [Fintype L] [Fintype R]
    (G : SimpleGraph (L ⊕ R)) (C : G.ConnectedComponent) :
    Disjoint (compLeftSet G C : Set (L ⊕ R)) (compRightSet G C : Set (L ⊕ R)) := by
  rw [Set.disjoint_left]
  intro v hvL hvR
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hvL) with ⟨a, _, ha⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hvR) with ⟨b, _, hb⟩
  cases ha.trans hb.symm

private lemma between_adj_iff_left {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} (hBip : IsBipartiteSum G) (C : G.ConnectedComponent)
    {a : L} (ha : a ∈ leftVerts G C) (w : L ⊕ R) :
    (G.between (compLeftSet G C : Set (L ⊕ R)) (compRightSet G C : Set (L ⊕ R))).Adj
      (.inl a) w ↔ G.Adj (.inl a) w := by
  rw [SimpleGraph.between_adj]
  refine ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, Or.inl ⟨?_, ?_⟩⟩⟩
  · exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
  · obtain ⟨b, rfl⟩ := hBip.exists_inr_of_adj_inl hadj
    have hb : b ∈ rightVerts G C := by
      rw [mem_rightVerts_iff, ← (mem_leftVerts_iff G C a).mp ha]
      exact (ConnectedComponent.sound hadj.reachable).symm
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨b, hb, rfl⟩)

private lemma between_adj_iff_right {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} (hBip : IsBipartiteSum G) (C : G.ConnectedComponent)
    {b : R} (hb : b ∈ rightVerts G C) (w : L ⊕ R) :
    (G.between (compLeftSet G C : Set (L ⊕ R)) (compRightSet G C : Set (L ⊕ R))).Adj
      (.inr b) w ↔ G.Adj (.inr b) w := by
  rw [SimpleGraph.between_adj]
  refine ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, Or.inr ⟨?_, ?_⟩⟩⟩
  · exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨b, hb, rfl⟩)
  · obtain ⟨a, rfl⟩ := hBip.exists_inl_of_adj_inr hadj
    have ha : a ∈ leftVerts G C := by
      rw [mem_leftVerts_iff, ← (mem_rightVerts_iff G C b).mp hb]
      exact (ConnectedComponent.sound hadj.reachable).symm
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a, ha, rfl⟩)

/-- Sum of degrees of left vertices in `C` equals sum of degrees of right vertices in `C`. -/
theorem sum_degree_leftVerts_eq_sum_degree_rightVerts {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hBip : IsBipartiteSum G)
    (C : G.ConnectedComponent) :
    ∑ a ∈ leftVerts G C, G.degree (.inl a) = ∑ b ∈ rightVerts G C, G.degree (.inr b) := by
  classical
  let H := G.between (compLeftSet G C : Set (L ⊕ R)) (compRightSet G C : Set (L ⊕ R))
  have hsum := SimpleGraph.isBipartiteWith_sum_degrees_eq (G := H)
    (SimpleGraph.between_isBipartiteWith (compLeftSet_disjoint_compRightSet G C))
  have hL : ∑ v ∈ compLeftSet G C, H.degree v = ∑ a ∈ leftVerts G C, G.degree (.inl a) := by
    change ∑ v ∈ (leftVerts G C).map ⟨.inl, Sum.inl_injective⟩, H.degree v = _
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w
    simpa [SimpleGraph.mem_neighborFinset] using between_adj_iff_left hBip C ha w
  have hR : ∑ w ∈ compRightSet G C, H.degree w = ∑ b ∈ rightVerts G C, G.degree (.inr b) := by
    change ∑ w ∈ (rightVerts G C).map ⟨.inr, Sum.inr_injective⟩, H.degree w = _
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w
    simpa [SimpleGraph.mem_neighborFinset] using between_adj_iff_right hBip C hb w
  simpa only [hL, hR] using hsum

private lemma sum_deg_eq_degOne_add_two_mul_degTwo {α : Type*} (s : Finset α) (d : α → ℕ)
    (hd : ∀ x, d x = 1 ∨ d x = 2) :
    ∑ x ∈ s, d x = (s.filter fun x ↦ d x = 1).card + 2 * (s.filter fun x ↦ d x = 2).card := by
  have hterm : ∀ x ∈ s,
      d x = (if d x = 1 then 1 else 0) + 2 * (if d x = 2 then 1 else 0) := by
    intro x _
    rcases hd x with h1 | h2
    · simp [h1]
    · simp [h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.card_filter, ← Finset.card_filter]

/-- Double counting of edges inside component `C` of a bipartite degree-`{1,2}` graph. -/
theorem leftDegOne_add_two_mul_leftDegTwo_eq_right {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hBip : IsBipartiteSum G)
    (hDeg : HasDegOneOrTwo G) (C : G.ConnectedComponent) :
    leftDegOneCount G C + 2 * leftDegTwoCount G C =
      rightDegOneCount G C + 2 * rightDegTwoCount G C := by
  have hL := sum_deg_eq_degOne_add_two_mul_degTwo (leftVerts G C) (fun a ↦ G.degree (.inl a))
    (fun a ↦ (hasDegOneOrTwo_iff G).mp hDeg (.inl a))
  have hR := sum_deg_eq_degOne_add_two_mul_degTwo (rightVerts G C) (fun b ↦ G.degree (.inr b))
    (fun b ↦ (hasDegOneOrTwo_iff G).mp hDeg (.inr b))
  rw [← leftDegOneCount_def, ← leftDegTwoCount_def] at hL
  rw [← rightDegOneCount_def, ← rightDegTwoCount_def] at hR
  rw [← hL, ← hR]
  exact sum_degree_leftVerts_eq_sum_degree_rightVerts hBip C

/-- Parity of the number of degree-`1` vertices in any component `C`. -/
theorem even_degOne_in_component {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hBip : IsBipartiteSum G)
    (hDeg : HasDegOneOrTwo G) (C : G.ConnectedComponent) :
    Even (leftDegOneCount G C + rightDegOneCount G C) := by
  have h := leftDegOne_add_two_mul_leftDegTwo_eq_right hBip hDeg C
  rw [Nat.even_iff]
  omega

private lemma exists_adj_notMem_mem_of_walk {V : Type*} {G : SimpleGraph V}
    {s : List V} {u v : V} (q : G.Walk u v) (hu : u ∉ s) (hv : v ∈ s) :
    ∃ u' w : V, u' ∉ s ∧ w ∈ s ∧ G.Adj u' w := by
  induction q with
  | nil => exact absurd hv hu
  | @cons u x v h q' ih =>
    by_cases hx : x ∈ s
    · exact ⟨u, x, hu, hx, h⟩
    · exact ih hx hv

private lemma two_le_degree_of_internal_mem_path {V : Type*} {G : SimpleGraph V}
    {x y w : V} {p : G.Walk x y} (hp : p.IsPath)
    (hw : w ∈ p.support) (hwx : w ≠ x) (hwy : w ≠ y) :
    ∃ a b : V, a ∈ p.support ∧ b ∈ p.support ∧ a ≠ b ∧ G.Adj w a ∧ G.Adj w b := by
  rcases hp.mem_support_iff_exists_append.mp hw with ⟨p₁, p₂, hp₁, hp₂, rfl⟩
  have hnil₁ : ¬ p₁.Nil := hp₁.nil_iff_eq.not.mpr hwx.symm
  have hnil₂ : ¬ p₂.Nil := hp₂.nil_iff_eq.not.mpr hwy
  have ha₁ : p₁.penultimate ∈ p₁.support :=
    List.dropLast_subset _ (p₁.penultimate_mem_dropLast_support hnil₁)
  have hb₂ : p₂.snd ∈ p₂.support.tail := p₂.snd_mem_tail_support hnil₂
  have hdisj : p₁.support.Disjoint p₂.support.tail := ((Walk.isPath_append p₁ p₂).mp hp).2.2
  have hne : p₁.penultimate ≠ p₂.snd :=
    fun heq ↦ List.disjoint_left.mp hdisj ha₁ (heq ▸ hb₂)
  exact ⟨p₁.penultimate, p₂.snd, Walk.support_subset_support_append_left p₁ p₂ ha₁,
    Walk.support_subset_support_append_right p₁ p₂ (List.mem_of_mem_tail hb₂),
    hne, (p₁.adj_penultimate hnil₁).symm, p₂.adj_snd hnil₂⟩

private lemma two_le_degree_of_pair_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w a b : V} (hab : a ≠ b)
    (hwa : G.Adj w a) (hwb : G.Adj w b) : 2 ≤ G.degree w := by
  classical
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset w := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact (G.mem_neighborFinset _ _).mpr hwa
    · rw [Finset.mem_singleton.mp hv']; exact (G.mem_neighborFinset _ _).mpr hwb
  rw [← G.card_neighborFinset_eq_degree, ← Finset.card_pair hab]
  exact Finset.card_le_card hsub

/-- Every connected component of a graph with maximum degree at most `2` contains at most `2`
vertices of degree `1`. -/
theorem card_degOne_in_component_le_two_of_deg_le_two {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj]
    (hDeg : ∀ v : L ⊕ R, G.degree v ≤ 2) (C : G.ConnectedComponent) :
    leftDegOneCount G C + rightDegOneCount G C ≤ 2 := by
  classical
  let sL : Finset (L ⊕ R) :=
    ((leftVerts G C).filter fun a ↦ G.degree (.inl a) = 1).map ⟨.inl, Sum.inl_injective⟩
  let sR : Finset (L ⊕ R) :=
    ((rightVerts G C).filter fun b ↦ G.degree (.inr b) = 1).map ⟨.inr, Sum.inr_injective⟩
  let S : Finset (L ⊕ R) := sL ∪ sR
  have hdisj : Disjoint sL sR := Finset.disjoint_left.mpr fun v hvL hvR ↦ by
    rcases Finset.mem_map.mp hvL with ⟨a, _, ha⟩
    rcases Finset.mem_map.mp hvR with ⟨b, _, hb⟩
    cases ha.trans hb.symm
  have hcard : S.card = leftDegOneCount G C + rightDegOneCount G C := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      leftDegOneCount_def, rightDegOneCount_def]
  rw [← hcard]
  by_contra hgt
  have h3 : 3 ≤ S.card := by omega
  rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨x, hx⟩
  rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega :
    0 < (S.erase x).card) with ⟨y, hy'⟩
  have hyx : y ≠ x := (Finset.mem_erase.mp hy').1
  have hy : y ∈ S := (Finset.mem_erase.mp hy').2
  rcases Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx]; omega :
    0 < ((S.erase x).erase y).card) with ⟨z, hz'⟩
  have hzy : z ≠ y := (Finset.mem_erase.mp hz').1
  have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz').2).1
  have hz : z ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hz').2).2
  have hmem : ∀ v ∈ S, G.connectedComponentMk v = C ∧ G.degree v = 1 := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvL | hvR
    · rcases Finset.mem_map.mp hvL with ⟨a, ha, rfl⟩
      simpa [Finset.mem_filter, mem_leftVerts_iff] using ha
    · rcases Finset.mem_map.mp hvR with ⟨b, hb, rfl⟩
      simpa [Finset.mem_filter, mem_rightVerts_iff] using hb
  obtain ⟨hxC, hxdeg⟩ := hmem x hx
  obtain ⟨hyC, hydeg⟩ := hmem y hy
  obtain ⟨hzC, hzdeg⟩ := hmem z hz
  rcases (ConnectedComponent.exact (hxC.trans hyC.symm)).exists_isPath with ⟨p, hp⟩
  have hz_not : z ∉ p.support := fun hzs ↦ by
    obtain ⟨a, b, _, _, hab, hza, hzb⟩ :=
      two_le_degree_of_internal_mem_path hp hzs hzx hzy
    have := two_le_degree_of_pair_adj hab hza hzb
    omega
  rcases (ConnectedComponent.exact (hzC.trans hxC.symm)).elim
      (fun q ↦ exists_adj_notMem_mem_of_walk q hz_not p.start_mem_support) with
    ⟨u', w, hu'_not, hw_supp, hadj⟩
  have hnil : ¬ p.Nil := hp.nil_iff_eq.not.mpr hyx.symm
  by_cases hwx : w = x
  · subst hwx
    have hsnd := List.mem_of_mem_tail (p.snd_mem_tail_support hnil)
    have := two_le_degree_of_pair_adj (fun h : u' = p.snd ↦ hu'_not (h ▸ hsnd))
      hadj.symm (p.adj_snd hnil)
    omega
  · by_cases hwy : w = y
    · subst hwy
      have hpen := List.dropLast_subset _ (p.penultimate_mem_dropLast_support hnil)
      have := two_le_degree_of_pair_adj (fun h : u' = p.penultimate ↦ hu'_not (h ▸ hpen))
        hadj.symm (p.adj_penultimate hnil).symm
      omega
    · obtain ⟨a, b, ha_supp, hb_supp, hab, hwa, hwb⟩ :=
        two_le_degree_of_internal_mem_path hp hw_supp hwx hwy
      have hsub : insert u' ({a, b} : Finset (L ⊕ R)) ⊆ G.neighborFinset w := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact (G.mem_neighborFinset _ _).mpr hadj.symm
        · rcases Finset.mem_insert.mp hv' with rfl | hv''
          · exact (G.mem_neighborFinset _ _).mpr hwa
          · rw [Finset.mem_singleton.mp hv'']; exact (G.mem_neighborFinset _ _).mpr hwb
      have hu_not : u' ∉ ({a, b} : Finset (L ⊕ R)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hu'_not (h ▸ ha_supp), fun h ↦ hu'_not (h ▸ hb_supp)⟩
      have hle : 3 ≤ G.degree w := by
        rw [← G.card_neighborFinset_eq_degree,
          ← (by rw [Finset.card_insert_of_notMem hu_not, Finset.card_pair hab] :
            (insert u' ({a, b} : Finset (L ⊕ R))).card = 3)]
        exact Finset.card_le_card hsub
      have := hDeg w
      omega

/-- Every connected component of a bipartite degree-`{1,2}` graph contains at most `2`
vertices of degree `1`. -/
theorem card_degOne_in_component_le_two {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hDeg : HasDegOneOrTwo G)
    (C : G.ConnectedComponent) :
    leftDegOneCount G C + rightDegOneCount G C ≤ 2 :=
  card_degOne_in_component_le_two_of_deg_le_two hDeg.degree_le_two C

/-- Four-way classification of connected components of a bipartite degree-`{1,2}` graph. -/
theorem component_degOne_and_counts_cases {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hBip : IsBipartiteSum G)
    (hDeg : HasDegOneOrTwo G) (C : G.ConnectedComponent) :
    (leftDegOneCount G C = 0 ∧ rightDegOneCount G C = 0 ∧
        leftCount G C = rightCount G C ∧ 2 ≤ leftCount G C ∧ isAllDegTwo G C) ∨
      (leftDegOneCount G C = 1 ∧ rightDegOneCount G C = 1 ∧
        leftCount G C = rightCount G C ∧ ¬ isAllDegTwo G C) ∨
      (leftDegOneCount G C = 2 ∧ rightDegOneCount G C = 0 ∧
        leftCount G C = rightCount G C + 1 ∧ ¬ isAllDegTwo G C) ∨
      (leftDegOneCount G C = 0 ∧ rightDegOneCount G C = 2 ∧
        rightCount G C = leftCount G C + 1 ∧ ¬ isAllDegTwo G C) := by
  classical
  have hpos := leftCount_pos_and_rightCount_pos hBip hDeg C
  have hL := leftDegOneCount_add_leftDegTwoCount hDeg C
  have hR := rightDegOneCount_add_rightDegTwoCount hDeg C
  have hbal := leftDegOne_add_two_mul_leftDegTwo_eq_right hBip hDeg C
  have hle2 := card_degOne_in_component_le_two hDeg C
  have heven := even_degOne_in_component hBip hDeg C
  rw [Nat.even_iff] at heven
  have hall := isAllDegTwo_iff_degOne_eq_zero hDeg C
  have hcases : (leftDegOneCount G C = 0 ∧ rightDegOneCount G C = 0) ∨
      (leftDegOneCount G C = 1 ∧ rightDegOneCount G C = 1) ∨
      (leftDegOneCount G C = 2 ∧ rightDegOneCount G C = 0) ∨
      (leftDegOneCount G C = 0 ∧ rightDegOneCount G C = 2) := by omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨h1, h2, by omega, ?_, hall.mpr ⟨h1, h2⟩⟩
    have hLpos : 0 < (leftVerts G C).card := by simpa [leftCount_def] using hpos.1
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hLpos
    have hdeg2 : G.degree (.inl a) = 2 :=
      (hall.mpr ⟨h1, h2⟩) (.inl a) ((mem_leftVerts_iff G C a).mp ha)
    have hsub : G.neighborFinset (.inl a) ⊆ compRightSet G C := by
      intro w hw
      have hadj := (G.mem_neighborFinset _ _).mp hw
      obtain ⟨b, rfl⟩ := hBip.exists_inr_of_adj_inl hadj
      have hb : b ∈ rightVerts G C := by
        rw [mem_rightVerts_iff, ← (mem_leftVerts_iff G C a).mp ha]
        exact (ConnectedComponent.sound hadj.reachable).symm
      exact Finset.mem_map.mpr ⟨b, hb, rfl⟩
    have hcard := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hdeg2, compRightSet, Finset.card_map, ← rightCount_def]
      at hcard
    omega
  · exact Or.inr (Or.inl ⟨h1, h2, by omega, fun hc ↦ by have := (hall.mp hc).1; omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, by omega, fun hc ↦ by have := (hall.mp hc).1; omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, by omega, fun hc ↦ by have := (hall.mp hc).2; omega⟩))

/-- Component-class decomposition of the number of degree-`1` left vertices. -/
theorem card_degOne_left_eq_sum_cases {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    (hBip : IsBipartiteSum G) (hDeg : HasDegOneOrTwo G) :
    (Finset.univ.filter fun a : L ↦ G.degree (.inl a) = 1).card =
      (Finset.univ.filter fun C : G.ConnectedComponent ↦
          leftCount G C = rightCount G C ∧ ¬ isAllDegTwo G C).card +
        2 * (Finset.univ.filter fun C : G.ConnectedComponent ↦
          leftCount G C = rightCount G C + 1).card := by
  rw [← sum_leftDegOneCount_eq]
  have hterm : ∀ C : G.ConnectedComponent,
      leftDegOneCount G C =
        (if leftCount G C = rightCount G C ∧ ¬ isAllDegTwo G C then 1 else 0) +
          2 * (if leftCount G C = rightCount G C + 1 then 1 else 0) := by
    intro C
    rcases component_degOne_and_counts_cases hBip hDeg C with
      ⟨h1, _, hlr, _, hall⟩ | ⟨h1, _, hlr, hall⟩ | ⟨h1, _, hlr, hall⟩ | ⟨h1, _, hrl, hall⟩ <;>
      simp only [hall, not_true_eq_false, not_false_eq_true, and_false, and_true, ite_false] <;>
      split_ifs <;> omega
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter]

/-- Component-class decomposition of the number of degree-`1` right vertices. -/
theorem card_degOne_right_eq_sum_cases {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    (hBip : IsBipartiteSum G) (hDeg : HasDegOneOrTwo G) :
    (Finset.univ.filter fun b : R ↦ G.degree (.inr b) = 1).card =
      (Finset.univ.filter fun C : G.ConnectedComponent ↦
          leftCount G C = rightCount G C ∧ ¬ isAllDegTwo G C).card +
        2 * (Finset.univ.filter fun C : G.ConnectedComponent ↦
          rightCount G C = leftCount G C + 1).card := by
  rw [← sum_rightDegOneCount_eq]
  have hterm : ∀ C : G.ConnectedComponent,
      rightDegOneCount G C =
        (if leftCount G C = rightCount G C ∧ ¬ isAllDegTwo G C then 1 else 0) +
          2 * (if rightCount G C = leftCount G C + 1 then 1 else 0) := by
    intro C
    rcases component_degOne_and_counts_cases hBip hDeg C with
      ⟨_, h2, hlr, _, hall⟩ | ⟨_, h2, hlr, hall⟩ | ⟨_, h2, hlr, hall⟩ | ⟨_, h2, hrl, hall⟩ <;>
      simp only [hall, not_true_eq_false, not_false_eq_true, and_false, and_true, ite_false] <;>
      split_ifs <;> omega
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter]

/-- Balance identity between `leftCount` / `rightCount` sums and extra-right / extra-left
components. -/
theorem card_left_add_rightExtra_eq_card_right_add_leftExtra {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    (hBip : IsBipartiteSum G) (hDeg : HasDegOneOrTwo G) :
    Fintype.card L +
        (Finset.univ.filter fun C : G.ConnectedComponent ↦
          rightCount G C = leftCount G C + 1).card =
      Fintype.card R +
        (Finset.univ.filter fun C : G.ConnectedComponent ↦
          leftCount G C = rightCount G C + 1).card := by
  rw [← sum_leftCount_eq_card G, ← sum_rightCount_eq_card G, Finset.card_filter,
    Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rcases component_degOne_and_counts_cases hBip hDeg C with
    ⟨_, _, hlr, _, _⟩ | ⟨_, _, hlr, _⟩ | ⟨_, _, hlr, _⟩ | ⟨_, _, hrl, _⟩ <;>
    split_ifs <;> omega

/-- Integer signed balance identity for extra-right minus extra-left components. -/
theorem card_rightExtra_sub_card_leftExtra_eq_int {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    (hBip : IsBipartiteSum G) (hDeg : HasDegOneOrTwo G) :
    ((Finset.univ.filter fun C : G.ConnectedComponent ↦
        rightCount G C = leftCount G C + 1).card : ℤ) -
      ((Finset.univ.filter fun C : G.ConnectedComponent ↦
        leftCount G C = rightCount G C + 1).card : ℤ) =
      (Fintype.card R : ℤ) - (Fintype.card L : ℤ) := by
  have hnat := card_left_add_rightExtra_eq_card_right_add_leftExtra hBip hDeg
  omega

/-- Formula for `rightDegTwoCount G C` in terms of `leftCount G C` and `isAllDegTwo G C`. -/
theorem rightDegTwoCount_eq_ite {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hBip : IsBipartiteSum G)
    (hDeg : HasDegOneOrTwo G) (C : G.ConnectedComponent) :
    rightDegTwoCount G C =
      if isAllDegTwo G C then leftCount G C else leftCount G C - 1 := by
  have hpos := (leftCount_pos_and_rightCount_pos hBip hDeg C).1
  have hR := rightDegOneCount_add_rightDegTwoCount hDeg C
  rcases component_degOne_and_counts_cases hBip hDeg C with
    ⟨_, h2, hlr, _, hall⟩ | ⟨_, h2, hlr, hall⟩ | ⟨_, h2, hlr, hall⟩ | ⟨_, h2, hrl, hall⟩ <;>
    simp only [hall, ite_true, ite_false] <;> omega

/-- Total number of degree-`2` right vertices equals `Fintype.card R` minus degree-`1` right
vertices. -/
theorem sum_rightDegTwoCount_eq_card_right_sub_degOne {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    (hDeg : HasDegOneOrTwo G) :
    ∑ C : G.ConnectedComponent, rightDegTwoCount G C =
      Fintype.card R - (Finset.univ.filter fun b : R ↦ G.degree (.inr b) = 1).card := by
  rw [sum_rightDegTwoCount_eq]
  have hpart := card_rightDegOne_add_rightDegTwo hDeg
  omega

/-- Four-class decomposition of `Fintype.card R - #{b : R | deg(b) = 1}`. -/
theorem sum_degTwo_classes_eq_card_right_sub_degOne {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    (hBip : IsBipartiteSum G) (hDeg : HasDegOneOrTwo G) :
    (∑ C ∈ Finset.univ.filter (fun C : G.ConnectedComponent ↦
          leftCount G C = rightCount G C ∧ ¬ isAllDegTwo G C), (leftCount G C - 1)) +
        (∑ C ∈ Finset.univ.filter (fun C : G.ConnectedComponent ↦ isAllDegTwo G C),
          leftCount G C) +
        (∑ C ∈ Finset.univ.filter (fun C : G.ConnectedComponent ↦
          rightCount G C = leftCount G C + 1), (leftCount G C - 1)) +
        (∑ C ∈ Finset.univ.filter (fun C : G.ConnectedComponent ↦
          leftCount G C = rightCount G C + 1), rightCount G C) =
      Fintype.card R - (Finset.univ.filter fun b : R ↦ G.degree (.inr b) = 1).card := by
  rw [← sum_rightDegTwoCount_eq_card_right_sub_degOne hDeg]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  have hpos := (leftCount_pos_and_rightCount_pos hBip hDeg C).1
  have hR := rightDegOneCount_add_rightDegTwoCount hDeg C
  rcases component_degOne_and_counts_cases hBip hDeg C with
    ⟨_, h2, hlr, _, hall⟩ | ⟨_, h2, hlr, hall⟩ | ⟨_, h2, hlr, hall⟩ | ⟨_, h2, hrl, hall⟩ <;>
    simp only [hall, not_true_eq_false, not_false_eq_true, and_false, and_true,
      ite_true, ite_false] <;>
    split_ifs <;> omega

/-- Twice the number of all-degree-`2` components is at most
`Fintype.card R - #{b : R | deg(b) = 1}`. -/
theorem two_mul_card_allDegTwo_le_card_right_sub_degOne {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    (hBip : IsBipartiteSum G) (hDeg : HasDegOneOrTwo G) :
    2 * (Finset.univ.filter fun C : G.ConnectedComponent ↦ isAllDegTwo G C).card ≤
      Fintype.card R - (Finset.univ.filter fun b : R ↦ G.degree (.inr b) = 1).card := by
  rw [← sum_rightDegTwoCount_eq_card_right_sub_degOne hDeg, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun C _ ↦ ?_
  rw [rightDegTwoCount_eq_ite hBip hDeg C]
  rcases component_degOne_and_counts_cases hBip hDeg C with
    ⟨_, _, _, h2le, hall⟩ | ⟨_, _, _, hall⟩ | ⟨_, _, _, hall⟩ | ⟨_, _, _, hall⟩ <;>
    simp only [hall, ite_true, ite_false] <;> omega

/-- Real half bound: the number of all-degree-`2` components is at most half of
`Fintype.card R - #{b : R | deg(b) = 1}`. -/
theorem card_allDegTwo_le_half_card_right_sub_degOne {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    (hBip : IsBipartiteSum G) (hDeg : HasDegOneOrTwo G) :
    ((Finset.univ.filter fun C : G.ConnectedComponent ↦ isAllDegTwo G C).card : ℝ) ≤
      ((Fintype.card R -
        (Finset.univ.filter fun b : R ↦ G.degree (.inr b) = 1).card : ℕ) : ℝ) / 2 := by
  have hreal : (2 : ℝ) *
      ((Finset.univ.filter fun C : G.ConnectedComponent ↦ isAllDegTwo G C).card : ℝ) ≤
      ((Fintype.card R -
        (Finset.univ.filter fun b : R ↦ G.degree (.inr b) = 1).card : ℕ) : ℝ) := by
    exact_mod_cast two_mul_card_allDegTwo_le_card_right_sub_degOne hBip hDeg
  linarith

/-- Lower bound comparing `Fintype.card R - #{b : R | deg(b) = 1}` with
`2 * ∑ C, (leftCount - 1)`. -/
theorem card_right_sub_degOne_le_two_mul_sum_leftCount_sub_one {L R : Type*} [Fintype L]
    [Fintype R] {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    (hBip : IsBipartiteSum G) (hDeg : HasDegOneOrTwo G) :
    Fintype.card R - (Finset.univ.filter fun b : R ↦ G.degree (.inr b) = 1).card ≤
      2 * ∑ C : G.ConnectedComponent, (leftCount G C - 1) := by
  rw [← sum_rightDegTwoCount_eq_card_right_sub_degOne hDeg, Finset.mul_sum]
  refine Finset.sum_le_sum fun C _ ↦ ?_
  rw [rightDegTwoCount_eq_ite hBip hDeg C]
  rcases component_degOne_and_counts_cases hBip hDeg C with
    ⟨_, _, _, h2le, hall⟩ | ⟨_, _, _, hall⟩ | ⟨_, _, _, hall⟩ | ⟨_, _, _, hall⟩ <;>
    simp only [hall, ite_true, ite_false] <;> omega

/-- Real half lower bound on `∑ C, (leftCount G C - 1)`. -/
theorem half_card_right_sub_degOne_le_sum_leftCount_sub_one {L R : Type*} [Fintype L]
    [Fintype R] {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    (hBip : IsBipartiteSum G) (hDeg : HasDegOneOrTwo G) :
    ((Fintype.card R -
        (Finset.univ.filter fun b : R ↦ G.degree (.inr b) = 1).card : ℕ) : ℝ) / 2 ≤
      ((∑ C : G.ConnectedComponent, (leftCount G C - 1) : ℕ) : ℝ) := by
  have hreal : ((Fintype.card R -
      (Finset.univ.filter fun b : R ↦ G.degree (.inr b) = 1).card : ℕ) : ℝ) ≤
      2 * ((∑ C : G.ConnectedComponent, (leftCount G C - 1) : ℕ) : ℝ) := by
    exact_mod_cast card_right_sub_degOne_le_two_mul_sum_leftCount_sub_one hBip hDeg
  linarith

/-- Decomposition of `∑ C, (leftCount G C - 1)` into equal-size, right-extra, and left-extra
components. -/
theorem sum_leftCount_sub_one_eq_sum_classes {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    (hBip : IsBipartiteSum G) (hDeg : HasDegOneOrTwo G) :
    ∑ C : G.ConnectedComponent, (leftCount G C - 1) =
      (∑ C ∈ Finset.univ.filter (fun C : G.ConnectedComponent ↦
           leftCount G C = rightCount G C), (leftCount G C - 1)) +
        (∑ C ∈ Finset.univ.filter (fun C : G.ConnectedComponent ↦
          rightCount G C = leftCount G C + 1), (leftCount G C - 1)) +
        (∑ C ∈ Finset.univ.filter (fun C : G.ConnectedComponent ↦
          leftCount G C = rightCount G C + 1), rightCount G C) := by
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rcases component_degOne_and_counts_cases hBip hDeg C with
    ⟨_, _, hlr, _, _⟩ | ⟨_, _, hlr, _⟩ | ⟨_, _, hlr, _⟩ | ⟨_, _, hrl, _⟩ <;>
    split_ifs <;> omega

/-- Identity `∑ C, (leftCount G C - 1) = Fintype.card L - Fintype.card G.ConnectedComponent`. -/
theorem sum_leftCount_sub_one_eq {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    (hBip : IsBipartiteSum G) (hDeg : HasDegOneOrTwo G) :
    ∑ C : G.ConnectedComponent, (leftCount G C - 1) =
      Fintype.card L - Fintype.card G.ConnectedComponent := by
  have hadd : ∑ C : G.ConnectedComponent, (leftCount G C - 1) +
      Fintype.card G.ConnectedComponent = Fintype.card L := by
    calc
      ∑ C : G.ConnectedComponent, (leftCount G C - 1) + Fintype.card G.ConnectedComponent
          = ∑ C : G.ConnectedComponent, ((leftCount G C - 1) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      _ = ∑ C : G.ConnectedComponent, leftCount G C :=
            Finset.sum_congr rfl fun C _ ↦
              Nat.sub_add_cancel (leftCount_pos_and_rightCount_pos hBip hDeg C).1
      _ = Fintype.card L := sum_leftCount_eq_card G
  omega

end ComponentClassification

/-! ### 3. Edge-agreement product probability -/

section Probability

private noncomputable def compCylinder {L R U V : Type*} [Fintype L] [Fintype R]
    (ιL : L ↪ EdgePair U) (ιR : R ↪ EdgePair V) (G : SimpleGraph (L ⊕ R))
    (T : Finset G.ConnectedComponent) : Set (SimpleGraph U × SimpleGraph V) := by
  classical
  let A₁ := (Finset.univ.filter fun a : L ↦ G.connectedComponentMk (.inl a) ∈ T).map ιL
  let B₁ := (Finset.univ.filter fun a : L ↦ G.connectedComponentMk (.inl a) ∉ T).map ιL
  let A₂ := (Finset.univ.filter fun b : R ↦ G.connectedComponentMk (.inr b) ∈ T).map ιR
  let B₂ := (Finset.univ.filter fun b : R ↦ G.connectedComponentMk (.inr b) ∉ T).map ιR
  exact {z : SimpleGraph U × SimpleGraph V |
    ((∀ e ∈ A₁, e.1 ∈ z.1.edgeSet) ∧ (∀ e ∈ B₁, e.1 ∉ z.1.edgeSet)) ∧
    ((∀ e ∈ A₂, e.1 ∈ z.2.edgeSet) ∧ (∀ e ∈ B₂, e.1 ∉ z.2.edgeSet))}

private lemma mem_compCylinder_iff {L R U V : Type*} [Fintype L] [Fintype R]
    (ιL : L ↪ EdgePair U) (ιR : R ↪ EdgePair V) (G : SimpleGraph (L ⊕ R))
    (T : Finset G.ConnectedComponent) (z : SimpleGraph U × SimpleGraph V) :
    z ∈ compCylinder ιL ιR G T ↔
      ((∀ a : L, G.connectedComponentMk (.inl a) ∈ T → (ιL a).1 ∈ z.1.edgeSet) ∧
       (∀ a : L, G.connectedComponentMk (.inl a) ∉ T → (ιL a).1 ∉ z.1.edgeSet)) ∧
      ((∀ b : R, G.connectedComponentMk (.inr b) ∈ T → (ιR b).1 ∈ z.2.edgeSet) ∧
       (∀ b : R, G.connectedComponentMk (.inr b) ∉ T → (ιR b).1 ∉ z.2.edgeSet)) := by
  classical simp [compCylinder]

private lemma card_map_filter_mem {A B C : Type*} [Fintype A] [DecidableEq C]
    (ι : A ↪ B) (f : A → C) (S : Finset C) :
    ((Finset.univ.filter fun a ↦ f a ∈ S).map ι).card =
      ∑ c ∈ S, (Finset.univ.filter fun a ↦ f a = c).card := by
  rw [Finset.card_map]
  have h := Finset.card_eq_sum_card_fiberwise (f := f)
    (s := Finset.univ.filter fun a ↦ f a ∈ S) (t := S)
    (fun a ha ↦ (Finset.mem_filter.mp ha).2)
  rw [h]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hc, h⟩⟩

/-- Edge-agreement probability across all edges of a finite bipartite graph on `L ⊕ R` under
`pairGraphMeasure U V p q`. -/
theorem bipartiteEdgeGraph_prob_all_eq {L R U V : Type*} [Fintype L] [Fintype R]
    [Finite U] [Finite V] (ιL : L ↪ EdgePair U) (ιR : R ↪ EdgePair V)
    (G : SimpleGraph (L ⊕ R)) [Fintype G.ConnectedComponent]
    (hBip : IsBipartiteSum G) (p q : unitInterval) :
    (pairGraphMeasure U V p q).real
        {z : SimpleGraph U × SimpleGraph V |
          ∀ (a : L) (b : R), G.Adj (.inl a) (.inr b) →
            ((ιL a).1 ∈ z.1.edgeSet ↔ (ιR b).1 ∈ z.2.edgeSet)} =
      ∏ C : G.ConnectedComponent,
        taujk (p : ℝ) (q : ℝ) (leftCount G C) (rightCount G C) := by
  classical
  let E : Set (SimpleGraph U × SimpleGraph V) :=
    {z : SimpleGraph U × SimpleGraph V |
      ∀ (a : L) (b : R), G.Adj (.inl a) (.inr b) →
        ((ιL a).1 ∈ z.1.edgeSet ↔ (ιR b).1 ∈ z.2.edgeSet)}
  have hunion : E = ⋃ T ∈ (Finset.univ : Finset (Finset G.ConnectedComponent)),
      compCylinder ιL ιR G T := by
    ext z
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, mem_compCylinder_iff]
    constructor
    · intro hz
      let P : L ⊕ R → Prop
        | .inl a => (ιL a).1 ∈ z.1.edgeSet
        | .inr b => (ιR b).1 ∈ z.2.edgeSet
      have hP_adj : ∀ {u v : L ⊕ R}, G.Adj u v → (P u ↔ P v) := by
        intro u v hadj
        rcases (isBipartiteSum_iff G).mp hBip u v hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
          cases u <;> cases v <;> simp at hu hv
        · exact hz _ _ hadj
        · exact (hz _ _ hadj.symm).symm
      have hP_walk : ∀ {u v : L ⊕ R}, G.Walk u v → (P u ↔ P v) := fun w ↦ by
        induction w with
        | nil => exact Iff.rfl
        | cons h _ ih => exact (hP_adj h).trans ih
      let f : L ⊕ R → Bool := fun v ↦ decide (P v)
      let g : G.ConnectedComponent → Bool :=
        ConnectedComponent.lift f fun u v w _ ↦ by simp [f, hP_walk w]
      refine ⟨Finset.univ.filter fun C : G.ConnectedComponent ↦ g C = true,
        ⟨⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩, ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩⟩⟩
      · simpa [g, f, P] using (Finset.mem_filter.mp ha).2
      · have hg : g (G.connectedComponentMk (.inl a)) ≠ true :=
          fun h ↦ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simpa [g, f, P] using hg
      · simpa [g, f, P] using (Finset.mem_filter.mp hb).2
      · have hg : g (G.connectedComponentMk (.inr b)) ≠ true :=
          fun h ↦ hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simpa [g, f, P] using hg
    · rintro ⟨T, ⟨hL1, hL0⟩, ⟨hR1, hR0⟩⟩ a b hadj
      have hC := ConnectedComponent.sound hadj.reachable
      by_cases hmem : G.connectedComponentMk (.inl a) ∈ T
      · exact iff_of_true (hL1 a hmem) (hR1 b (hC ▸ hmem))
      · exact iff_of_false (hL0 a hmem) (hR0 b (hC ▸ hmem))
  have hdisj :
      (↑(Finset.univ : Finset (Finset G.ConnectedComponent)) :
        Set (Finset G.ConnectedComponent)).PairwiseDisjoint (compCylinder ιL ιR G) := by
    intro T₁ _ T₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    rw [mem_compCylinder_iff] at hz₁ hz₂
    have hdiff : ∃ C : G.ConnectedComponent, (C ∈ T₁ ∧ C ∉ T₂) ∨ (C ∈ T₂ ∧ C ∉ T₁) := by
      by_contra hno
      apply hne; ext C; push Not at hno
      exact ⟨(hno C).1, (hno C).2⟩
    rcases hdiff with ⟨C, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩
    · rcases C.nonempty_supp with ⟨v, hv⟩
      rw [ConnectedComponent.mem_supp_iff] at hv
      cases v with
      | inl a => exact hz₂.1.2 a (hv ▸ h2) (hz₁.1.1 a (hv ▸ h1))
      | inr b => exact hz₂.2.2 b (hv ▸ h2) (hz₁.2.1 b (hv ▸ h1))
    · rcases C.nonempty_supp with ⟨v, hv⟩
      rw [ConnectedComponent.mem_supp_iff] at hv
      cases v with
      | inl a => exact hz₁.1.2 a (hv ▸ h1) (hz₂.1.1 a (hv ▸ h2))
      | inr b => exact hz₁.2.2 b (hv ▸ h1) (hz₂.2.1 b (hv ▸ h2))
  have hprob : ∀ T : Finset G.ConnectedComponent,
      (pairGraphMeasure U V p q).real (compCylinder ιL ιR G T) =
        (∏ C ∈ T, (p : ℝ) ^ leftCount G C * (q : ℝ) ^ rightCount G C) *
          (∏ C ∈ Tᶜ, (1 - (p : ℝ)) ^ leftCount G C * (1 - (q : ℝ)) ^ rightCount G C) := by
    intro T
    let A₁ := (Finset.univ.filter fun a : L ↦ G.connectedComponentMk (.inl a) ∈ T).map ιL
    let B₁ := (Finset.univ.filter fun a : L ↦ G.connectedComponentMk (.inl a) ∉ T).map ιL
    let A₂ := (Finset.univ.filter fun b : R ↦ G.connectedComponentMk (.inr b) ∈ T).map ιR
    let B₂ := (Finset.univ.filter fun b : R ↦ G.connectedComponentMk (.inr b) ∉ T).map ιR
    have hd₁ : Disjoint A₁ B₁ := Finset.disjoint_left.mpr fun e heA heB ↦ by
      rcases Finset.mem_map.mp heA with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_map.mp heB with ⟨a₂, ha₂, haeq⟩
      obtain rfl := ιL.injective haeq
      exact (Finset.mem_filter.mp ha₂).2 (Finset.mem_filter.mp ha₁).2
    have hd₂ : Disjoint A₂ B₂ := Finset.disjoint_left.mpr fun e heA heB ↦ by
      rcases Finset.mem_map.mp heA with ⟨b₁, hb₁, rfl⟩
      rcases Finset.mem_map.mp heB with ⟨b₂, hb₂, hbeq⟩
      obtain rfl := ιR.injective hbeq
      exact (Finset.mem_filter.mp hb₂).2 (Finset.mem_filter.mp hb₁).2
    have hcyl : compCylinder ιL ιR G T =
        {z : SimpleGraph U × SimpleGraph V |
          ((∀ e ∈ A₁, e.1 ∈ z.1.edgeSet) ∧ (∀ e ∈ B₁, e.1 ∉ z.1.edgeSet)) ∧
          ((∀ e ∈ A₂, e.1 ∈ z.2.edgeSet) ∧ (∀ e ∈ B₂, e.1 ∉ z.2.edgeSet))} := by
      ext z; simp [compCylinder, A₁, B₁, A₂, B₂]
    have hA₁ : A₁.card = ∑ C ∈ T, leftCount G C := by
      simpa [A₁, leftCount_def, leftVerts] using
        card_map_filter_mem ιL (fun a : L ↦ G.connectedComponentMk (.inl a)) T
    have hB₁ : B₁.card = ∑ C ∈ Tᶜ, leftCount G C := by
      simpa [B₁, leftCount_def, leftVerts, Finset.mem_compl] using
        card_map_filter_mem ιL (fun a : L ↦ G.connectedComponentMk (.inl a)) Tᶜ
    have hA₂ : A₂.card = ∑ C ∈ T, rightCount G C := by
      simpa [A₂, rightCount_def, rightVerts] using
        card_map_filter_mem ιR (fun b : R ↦ G.connectedComponentMk (.inr b)) T
    have hB₂ : B₂.card = ∑ C ∈ Tᶜ, rightCount G C := by
      simpa [B₂, rightCount_def, rightVerts, Finset.mem_compl] using
        card_map_filter_mem ιR (fun b : R ↦ G.connectedComponentMk (.inr b)) Tᶜ
    rw [hcyl, pairGraphMeasure_real_cylinder p q hd₁ hd₂, hA₁, hB₁, hA₂, hB₂]
    simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  change (pairGraphMeasure U V p q).real E = _
  rw [hunion,
    MeasureTheory.measureReal_biUnion_finset hdisj (fun T _ ↦ (Set.toFinite _).measurableSet)]
  simp_rw [hprob]
  rw [← Fintype.prod_add
    (fun C : G.ConnectedComponent ↦ (p : ℝ) ^ leftCount G C * (q : ℝ) ^ rightCount G C)
    (fun C : G.ConnectedComponent ↦
      (1 - (p : ℝ)) ^ leftCount G C * (1 - (q : ℝ)) ^ rightCount G C)]
  exact Finset.prod_congr rfl fun C _ ↦ (taujk_def _ _ _ _).symm

end Probability

end Papers.arxiv_2410_00214
