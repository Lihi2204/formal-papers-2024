module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Chukhin, Alexander S. Kulikov, Ivan
   Mihajlin, "Toward Better Depth Lower Bounds: Strong Composition of XOR and a Random
   Function", arXiv:2410.10189, https://arxiv.org/abs/2410.10189. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Boolean.FormalComplexityMeasure
public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Computability.Circuit.Boolean.NegationNormalForm
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Strong Composition of XOR and a Random Function

Shared definitions for the formalization of Chukhin, Kulikov, and Mihajlin,
*Toward Better Depth Lower Bounds: Strong Composition of XOR and a Random Function*
(`arXiv:2410.10189`), built directly on canonical `Cslib`, `CslibFrontier`, and `Mathlib`
carriers:

* `BipartiteGraph`, `avgDegLeft`, `avgDegRight`, and Khrapchenko's bipartite graph measure
  `graphMeasure` ($\psi(G)$, Section 2.1, eqs. `\eqref{df:avgdeg}`, `\eqref{eq:graphmeasure}`).
* Matrix row application `rowApply`, block composition `blockCompose` ($f \diamond g$),
  row projections `rowProj` (`\eqref{df:projection}`), `IsAlphaBounded`, `IsSparseProj`,
  `IsDenseProj`, and `IsAlphaBalanced` (Sections 2.2–2.3).
* Constant-free NNF De Morgan formula size `deMorganFormulaSize`, rectangle separation
  `FormulaSeparates`, rectangle formula size `rectFormulaSize`, approximate formula size
  `approxFormulaSize` ($\L_{3/4}(f)$), and real-valued `RealFormalComplexityMeasure`
  (Sections 2.3–2.5).
* Strong composition relation `StrongCompRel`, `StronglySeparates`, and `SolvesStrongKW`
  for $\mathsf{KW}_f \circledast \mathsf{KW}_g$ (Section 2.4).
-/

public section

namespace Papers.arxiv_2410_10189

open Cslib Cslib.Circuits Cslib.Communication Finset

/-! ### Bipartite graphs and Khrapchenko's graph measure -/

/-- A finite bipartite graph with vertex parts `left ⊆ α`, `right ⊆ β`, and edge set
`edges ⊆ left ×ˢ right`. -/
@[ext]
structure BipartiteGraph (α β : Type*) where
  /-- Left vertex part. -/
  left : Finset α
  /-- Right vertex part. -/
  right : Finset β
  /-- Bipartite edges between `left` and `right`. -/
  edges : Finset (α × β)
  /-- Every edge starts in `left`. -/
  mem_left_of_mem_edges : ∀ {e}, e ∈ edges → e.1 ∈ left
  /-- Every edge ends in `right`. -/
  mem_right_of_mem_edges : ∀ {e}, e ∈ edges → e.2 ∈ right

namespace BipartiteGraph

variable {α β : Type*}

/-- The empty bipartite graph. -/
def empty : BipartiteGraph α β where
  left := ∅
  right := ∅
  edges := ∅
  mem_left_of_mem_edges h := by simp at h
  mem_right_of_mem_edges h := by simp at h

@[simp] theorem left_empty : (empty : BipartiteGraph α β).left = ∅ := by simp only [empty]
@[simp] theorem right_empty : (empty : BipartiteGraph α β).right = ∅ := by simp only [empty]
@[simp] theorem edges_empty : (empty : BipartiteGraph α β).edges = ∅ := by simp only [empty]

/-- Degree of a vertex `a` in the left part. -/
noncomputable def degLeft (G : BipartiteGraph α β) (a : α) : ℕ := by
  classical
  exact (G.edges.filter fun e => e.1 = a).card

/-- Degree of a vertex `b` in the right part. -/
noncomputable def degRight (G : BipartiteGraph α β) (b : β) : ℕ := by
  classical
  exact (G.edges.filter fun e => e.2 = b).card

theorem degLeft_eq_card_filter [DecidableEq α] (G : BipartiteGraph α β) (a : α) :
    G.degLeft a = (G.edges.filter fun e => e.1 = a).card := by
  classical
  simp only [degLeft]
  congr 1
  ext e
  simp

theorem degRight_eq_card_filter [DecidableEq β] (G : BipartiteGraph α β) (b : β) :
    G.degRight b = (G.edges.filter fun e => e.2 = b).card := by
  classical
  simp only [degRight]
  congr 1
  ext e
  simp

/-- Average degree of the left part (`\eqref{df:avgdeg}`): `|E| / |A|`. -/
noncomputable def avgDegLeft (G : BipartiteGraph α β) : ℝ :=
  (G.edges.card : ℝ) / G.left.card

/-- Average degree of the right part (`\eqref{df:avgdeg}`): `|E| / |B|`. -/
noncomputable def avgDegRight (G : BipartiteGraph α β) : ℝ :=
  (G.edges.card : ℝ) / G.right.card

theorem avgDegLeft_eq_div (G : BipartiteGraph α β) :
    G.avgDegLeft = (G.edges.card : ℝ) / G.left.card := by
  simp only [avgDegLeft]

theorem avgDegRight_eq_div (G : BipartiteGraph α β) :
    G.avgDegRight = (G.edges.card : ℝ) / G.right.card := by
  simp only [avgDegRight]

/-- Khrapchenko's bipartite graph measure (`\eqref{eq:graphmeasure}`):
`ψ(G) = avgdeg(G, A) * avgdeg(G, B)`. -/
noncomputable def graphMeasure (G : BipartiteGraph α β) : ℝ :=
  G.avgDegLeft * G.avgDegRight

theorem graphMeasure_eq_mul (G : BipartiteGraph α β) :
    G.graphMeasure = G.avgDegLeft * G.avgDegRight := by
  simp only [graphMeasure]

/-- Swap the two parts of a bipartite graph. -/
noncomputable def swap (G : BipartiteGraph α β) : BipartiteGraph β α := by
  classical
  exact
    { left := G.right
      right := G.left
      edges := G.edges.image Prod.swap
      mem_left_of_mem_edges := by
        intro e he
        rcases mem_image.1 he with ⟨p, hp, rfl⟩
        exact G.mem_right_of_mem_edges hp
      mem_right_of_mem_edges := by
        intro e he
        rcases mem_image.1 he with ⟨p, hp, rfl⟩
        exact G.mem_left_of_mem_edges hp }

@[simp] theorem swap_left (G : BipartiteGraph α β) : G.swap.left = G.right := by simp only [swap]
@[simp] theorem swap_right (G : BipartiteGraph α β) : G.swap.right = G.left := by simp only [swap]

theorem mem_swap_edges {G : BipartiteGraph α β} {e : β × α} :
    e ∈ G.swap.edges ↔ e.swap ∈ G.edges := by
  classical
  simp only [swap, mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa using hp
  · intro h
    exact ⟨e.swap, h, Prod.swap_swap e⟩

theorem swap_swap (G : BipartiteGraph α β) : G.swap.swap = G := by
  refine BipartiteGraph.ext rfl rfl ?_
  ext e
  simp only [mem_swap_edges, Prod.swap_swap]

theorem swap_edges_card (G : BipartiteGraph α β) : G.swap.edges.card = G.edges.card := by
  classical
  change (G.edges.image Prod.swap).card = G.edges.card
  exact card_image_of_injective G.edges Prod.swap_injective

theorem swap_degLeft (G : BipartiteGraph α β) (b : β) :
    G.swap.degLeft b = G.degRight b := by
  classical
  simp only [degLeft, degRight, swap]
  refine card_bij (fun e _ => e.swap) (fun e he => ?_) (fun _ _ _ _ h => Prod.swap_injective h)
    (fun p hp => ?_)
  · rcases mem_filter.1 he with ⟨he', h1⟩
    rcases mem_image.1 he' with ⟨p, hp, rfl⟩
    exact mem_filter.2 ⟨hp, h1⟩
  · rcases mem_filter.1 hp with ⟨hp', h2⟩
    exact ⟨p.swap, mem_filter.2 ⟨mem_image.2 ⟨p, hp', rfl⟩, h2⟩, Prod.swap_swap p⟩

theorem swap_degRight (G : BipartiteGraph α β) (a : α) :
    G.swap.degRight a = G.degLeft a := by
  classical
  simp only [degLeft, degRight, swap]
  refine card_bij (fun e _ => e.swap) (fun e he => ?_) (fun _ _ _ _ h => Prod.swap_injective h)
    (fun p hp => ?_)
  · rcases mem_filter.1 he with ⟨he', h2⟩
    rcases mem_image.1 he' with ⟨p, hp, rfl⟩
    exact mem_filter.2 ⟨hp, h2⟩
  · rcases mem_filter.1 hp with ⟨hp', h1⟩
    exact ⟨p.swap, mem_filter.2 ⟨mem_image.2 ⟨p, hp', rfl⟩, h1⟩, Prod.swap_swap p⟩

@[simp] theorem swap_avgDegLeft (G : BipartiteGraph α β) :
    G.swap.avgDegLeft = G.avgDegRight := by
  simp only [avgDegLeft, avgDegRight, swap_left, swap_edges_card]

@[simp] theorem swap_avgDegRight (G : BipartiteGraph α β) :
    G.swap.avgDegRight = G.avgDegLeft := by
  simp only [avgDegLeft, avgDegRight, swap_right, swap_edges_card]

@[simp] theorem swap_graphMeasure (G : BipartiteGraph α β) :
    G.swap.graphMeasure = G.graphMeasure := by
  simp only [graphMeasure, swap_avgDegLeft, swap_avgDegRight, mul_comm]

/-- The sum of left degrees equals the total number of edges. -/
theorem sum_degLeft_eq_card_edges (G : BipartiteGraph α β) :
    ∑ a ∈ G.left, G.degLeft a = G.edges.card := by
  classical
  simp only [degLeft]
  rw [← card_biUnion]
  · congr 1
    ext e
    simp only [mem_biUnion, mem_filter]
    exact ⟨fun ⟨_, _, he, _⟩ => he, fun he => ⟨e.1, G.mem_left_of_mem_edges he, he, rfl⟩⟩
  · intro a₁ _ a₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    exact hne ((mem_filter.1 h₁).2.symm.trans (mem_filter.1 h₂).2)

/-- The sum of right degrees equals the total number of edges. -/
theorem sum_degRight_eq_card_edges (G : BipartiteGraph α β) :
    ∑ b ∈ G.right, G.degRight b = G.edges.card := by
  have h := G.swap.sum_degLeft_eq_card_edges
  rw [swap_edges_card, swap_left] at h
  simpa only [swap_degLeft] using h

/-- `avgDegLeft` agrees with the average of left vertex degrees (`\eqref{df:avgdeg}`). -/
theorem avgDegLeft_eq_sum_degLeft (G : BipartiteGraph α β) :
    G.avgDegLeft = (∑ a ∈ G.left, (G.degLeft a : ℝ)) / G.left.card := by
  rw [avgDegLeft, ← Nat.cast_sum, sum_degLeft_eq_card_edges]

/-- `avgDegRight` agrees with the average of right vertex degrees (`\eqref{df:avgdeg}`). -/
theorem avgDegRight_eq_sum_degRight (G : BipartiteGraph α β) :
    G.avgDegRight = (∑ b ∈ G.right, (G.degRight b : ℝ)) / G.right.card := by
  rw [avgDegRight, ← Nat.cast_sum, sum_degRight_eq_card_edges]

/-- Explicit closed form `ψ(G) = |E|² / (|A| * |B|)`. -/
theorem graphMeasure_eq_sq_div (G : BipartiteGraph α β) :
    G.graphMeasure = (G.edges.card : ℝ) ^ 2 / ((G.left.card : ℝ) * G.right.card) := by
  rw [graphMeasure, avgDegLeft, avgDegRight, div_mul_div_comm, sq]

theorem avgDegLeft_nonneg (G : BipartiteGraph α β) : 0 ≤ G.avgDegLeft := by
  rw [avgDegLeft]; positivity

theorem avgDegRight_nonneg (G : BipartiteGraph α β) : 0 ≤ G.avgDegRight := by
  rw [avgDegRight]; positivity

theorem graphMeasure_nonneg (G : BipartiteGraph α β) : 0 ≤ G.graphMeasure :=
  mul_nonneg G.avgDegLeft_nonneg G.avgDegRight_nonneg

@[simp] theorem avgDegLeft_empty : (empty : BipartiteGraph α β).avgDegLeft = 0 := by
  simp [avgDegLeft]

@[simp] theorem avgDegRight_empty : (empty : BipartiteGraph α β).avgDegRight = 0 := by
  simp [avgDegRight]

@[simp] theorem graphMeasure_empty : (empty : BipartiteGraph α β).graphMeasure = 0 := by
  simp [graphMeasure]

/-- Induced bipartite subgraph on subsets `A' ⊆ G.left` and `B' ⊆ G.right`. -/
noncomputable def induce (G : BipartiteGraph α β) (A' : Finset α) (B' : Finset β) :
    BipartiteGraph α β := by
  classical
  exact
    { left := G.left ∩ A'
      right := G.right ∩ B'
      edges := G.edges.filter fun e => e.1 ∈ A' ∧ e.2 ∈ B'
      mem_left_of_mem_edges := fun h =>
        mem_inter.2 ⟨G.mem_left_of_mem_edges (mem_filter.1 h).1, (mem_filter.1 h).2.1⟩
      mem_right_of_mem_edges := fun h =>
        mem_inter.2 ⟨G.mem_right_of_mem_edges (mem_filter.1 h).1, (mem_filter.1 h).2.2⟩ }

/-- Subgraph obtained by keeping only edges satisfying predicate `P`. -/
noncomputable def filterEdges (G : BipartiteGraph α β) (P : α × β → Prop) :
    BipartiteGraph α β := by
  classical
  exact
    { left := G.left
      right := G.right
      edges := G.edges.filter P
      mem_left_of_mem_edges := fun h => G.mem_left_of_mem_edges (mem_filter.1 h).1
      mem_right_of_mem_edges := fun h => G.mem_right_of_mem_edges (mem_filter.1 h).1 }

/-- Subgraph relation on bipartite graphs. -/
@[expose] def IsSubgraph (H G : BipartiteGraph α β) : Prop :=
  H.left ⊆ G.left ∧ H.right ⊆ G.right ∧ H.edges ⊆ G.edges

theorem IsSubgraph.refl (G : BipartiteGraph α β) : G.IsSubgraph G :=
  ⟨Subset.refl _, Subset.refl _, Subset.refl _⟩

theorem IsSubgraph.trans {G₁ G₂ G₃ : BipartiteGraph α β}
    (h₁₂ : G₁.IsSubgraph G₂) (h₂₃ : G₂.IsSubgraph G₃) : G₁.IsSubgraph G₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, h₁₂.2.2.trans h₂₃.2.2⟩

theorem IsSubgraph.swap {H G : BipartiteGraph α β} (h : H.IsSubgraph G) :
    H.swap.IsSubgraph G.swap :=
  ⟨h.2.1, h.1, fun _ he => mem_swap_edges.2 (h.2.2 (mem_swap_edges.1 he))⟩

@[simp] theorem left_induce [DecidableEq α] (G : BipartiteGraph α β) (A' : Finset α)
    (B' : Finset β) : (G.induce A' B').left = G.left ∩ A' := by
  classical
  ext a
  simp only [induce, mem_inter]

@[simp] theorem right_induce [DecidableEq β] (G : BipartiteGraph α β) (A' : Finset α)
    (B' : Finset β) : (G.induce A' B').right = G.right ∩ B' := by
  classical
  ext b
  simp only [induce, mem_inter]

theorem mem_edges_induce {G : BipartiteGraph α β} {A' : Finset α} {B' : Finset β}
    {e : α × β} : e ∈ (G.induce A' B').edges ↔ e ∈ G.edges ∧ e.1 ∈ A' ∧ e.2 ∈ B' := by
  classical
  simp only [induce, mem_filter]

@[simp] theorem left_filterEdges (G : BipartiteGraph α β) (P : α × β → Prop) :
    (G.filterEdges P).left = G.left := by
  simp only [filterEdges]

@[simp] theorem right_filterEdges (G : BipartiteGraph α β) (P : α × β → Prop) :
    (G.filterEdges P).right = G.right := by
  simp only [filterEdges]

theorem mem_edges_filterEdges {G : BipartiteGraph α β} {P : α × β → Prop} {e : α × β} :
    e ∈ (G.filterEdges P).edges ↔ e ∈ G.edges ∧ P e := by
  classical
  simp only [filterEdges, mem_filter]

theorem swap_induce (G : BipartiteGraph α β) (A' : Finset α) (B' : Finset β) :
    (G.induce A' B').swap = G.swap.induce B' A' := by
  classical
  refine BipartiteGraph.ext rfl rfl ?_
  ext e
  simp only [mem_swap_edges, mem_edges_induce]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩

theorem swap_filterEdges (G : BipartiteGraph α β) (P : α × β → Prop) :
    (G.filterEdges P).swap = G.swap.filterEdges fun e => P e.swap := by
  classical
  refine BipartiteGraph.ext rfl rfl ?_
  ext e
  simp only [mem_swap_edges, mem_edges_filterEdges]

theorem induce_isSubgraph (G : BipartiteGraph α β) (A' : Finset α) (B' : Finset β) :
    (G.induce A' B').IsSubgraph G := by
  classical
  exact ⟨inter_subset_left, inter_subset_left, filter_subset _ _⟩

theorem filterEdges_isSubgraph (G : BipartiteGraph α β) (P : α × β → Prop) :
    (G.filterEdges P).IsSubgraph G := by
  classical
  exact ⟨Subset.refl _, Subset.refl _, filter_subset _ _⟩

theorem empty_isSubgraph (G : BipartiteGraph α β) : empty.IsSubgraph G :=
  ⟨empty_subset _, empty_subset _, empty_subset _⟩

theorem induce_left_eq {G : BipartiteGraph α β} {A' : Finset α} (hA : A' ⊆ G.left)
    (B' : Finset β) : (G.induce A' B').left = A' := by
  classical
  exact inter_eq_right.2 hA

theorem induce_right_eq {G : BipartiteGraph α β} (A' : Finset α) {B' : Finset β}
    (hB : B' ⊆ G.right) : (G.induce A' B').right = B' := by
  classical
  exact inter_eq_right.2 hB

theorem induce_edges_left_eq [DecidableEq α] {G : BipartiteGraph α β} {A' : Finset α} :
    (G.induce A' G.right).edges = G.edges.filter fun e => e.1 ∈ A' := by
  classical
  ext e
  simp only [induce, mem_filter]
  exact ⟨fun ⟨he, h1, _⟩ => ⟨he, h1⟩, fun ⟨he, h1⟩ => ⟨he, h1, G.mem_right_of_mem_edges he⟩⟩

theorem degLeft_induce_left {G : BipartiteGraph α β} {A' : Finset α} {a : α} (ha : a ∈ A') :
    (G.induce A' G.right).degLeft a = G.degLeft a := by
  classical
  simp only [degLeft, induce, filter_filter]
  congr 1
  ext e
  simp only [mem_filter]
  refine ⟨fun ⟨he, _, h1⟩ => ⟨he, h1⟩, fun ⟨he, h1⟩ => ⟨he, ⟨?_, G.mem_right_of_mem_edges he⟩, h1⟩⟩
  rwa [h1]

theorem degLeft_erase_left [DecidableEq α] {G : BipartiteGraph α β} (a : α) :
    (G.induce (G.left.erase a) G.right).edges.card + G.degLeft a = G.edges.card := by
  rw [induce_edges_left_eq, degLeft_eq_card_filter]
  classical
  have hdisj : Disjoint (G.edges.filter fun e => e.1 ∈ G.left.erase a)
      (G.edges.filter fun e => e.1 = a) := by
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    exact (mem_erase.1 (mem_filter.1 h₁).2).1 (mem_filter.1 h₂).2
  rw [← card_union_of_disjoint hdisj]
  congr 1
  ext e
  simp only [mem_union, mem_filter, mem_erase]
  constructor
  · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  · intro he
    by_cases h : e.1 = a
    · exact Or.inr ⟨he, h⟩
    · exact Or.inl ⟨he, h, G.mem_left_of_mem_edges he⟩

end BipartiteGraph

/-! ### Boolean matrices, projections, balance, and composition -/

/-- Apply a Boolean function `g` to each row of an `m × r` Boolean matrix `X`. -/
def rowApply {m r : ℕ} (g : BooleanFunction r) (X : Fin m → BitString r) : BitString m :=
  fun i => g (X i)

@[simp] theorem rowApply_apply {m r : ℕ} (g : BooleanFunction r) (X : Fin m → BitString r)
    (i : Fin m) : rowApply g X i = g (X i) := by
  simp only [rowApply]

/-- Block composition `f ⋄ g` of Boolean functions `f ∈ B_m` and `g ∈ B_r`. -/
def blockCompose {m r : ℕ} (f : BooleanFunction m) (g : BooleanFunction r)
    (X : Fin m → BitString r) : Bool :=
  f (rowApply g X)

@[simp] theorem blockCompose_apply {m r : ℕ} (f : BooleanFunction m) (g : BooleanFunction r)
    (X : Fin m → BitString r) : blockCompose f g X = f (rowApply g X) := by
  simp only [blockCompose]

/-- The `i`-th row projection `proj_i X = {X_i : X ∈ S}` (`\eqref{df:projection}`). -/
noncomputable def rowProj {m : ℕ} {β : Type*} (i : Fin m) (S : Finset (Fin m → β)) :
    Finset β := by
  classical
  exact S.image fun X => X i

@[simp] theorem rowProj_empty {m : ℕ} {β : Type*} (i : Fin m) :
    rowProj i (∅ : Finset (Fin m → β)) = ∅ := by
  classical
  simp [rowProj]

theorem mem_rowProj {m : ℕ} {β : Type*} {i : Fin m} {S : Finset (Fin m → β)} {t : β} :
    t ∈ rowProj i S ↔ ∃ X ∈ S, X i = t := by
  classical
  simp [rowProj]

theorem rowProj_mono {m : ℕ} {β : Type*} (i : Fin m) {S T : Finset (Fin m → β)} (h : S ⊆ T) :
    rowProj i S ⊆ rowProj i T := by
  classical
  exact image_subset_image h

theorem rowProj_union {m : ℕ} {β : Type*} [DecidableEq β] (i : Fin m)
    (S T : Finset (Fin m → β)) [DecidableEq (Fin m → β)] :
    rowProj i (S ∪ T) = rowProj i S ∪ rowProj i T := by
  classical
  ext t
  simp only [mem_rowProj, mem_union]
  constructor
  · rintro ⟨X, hX | hX, rfl⟩
    · exact Or.inl ⟨X, hX, rfl⟩
    · exact Or.inr ⟨X, hX, rfl⟩
  · rintro (⟨X, hX, rfl⟩ | ⟨X, hX, rfl⟩)
    · exact ⟨X, Or.inl hX, rfl⟩
    · exact ⟨X, Or.inr hX, rfl⟩

/-- A set `S` of `m`-row matrices is `α`-bounded if `|proj_i S| ≤ α * m` for all `i`. -/
@[expose] def IsAlphaBounded {m : ℕ} {β : Type*} (α : ℝ) (S : Finset (Fin m → β)) : Prop :=
  ∀ i : Fin m, ((rowProj i S).card : ℝ) ≤ α * m

/-- The `i`-th projection of `S` is sparse if `|proj_i S| < (3 / 8) * m`. -/
@[expose] def IsSparseProj {m : ℕ} {β : Type*} (S : Finset (Fin m → β)) (i : Fin m) : Prop :=
  ((rowProj i S).card : ℝ) < (3 / 8 : ℝ) * m

/-- The `i`-th projection of `S` is dense if `|proj_i S| ≥ (3 / 8) * m`. -/
@[expose] def IsDenseProj {m : ℕ} {β : Type*} (S : Finset (Fin m → β)) (i : Fin m) : Prop :=
  (3 / 8 : ℝ) * m ≤ ((rowProj i S).card : ℝ)

theorem isDenseProj_iff {m : ℕ} {β : Type*} {S : Finset (Fin m → β)} {i : Fin m} :
    IsDenseProj S i ↔ (3 / 8 : ℝ) * m ≤ ((rowProj i S).card : ℝ) :=
  Iff.rfl

/-- Number of sparse row projections of a matrix family `S`. -/
noncomputable def sparseProjCount {m : ℕ} {β : Type*} (S : Finset (Fin m → β)) : ℕ := by
  classical
  exact (univ.filter fun i : Fin m => IsSparseProj S i).card

theorem sparseProjCount_eq_card {m : ℕ} {β : Type*} (S : Finset (Fin m → β))
    [DecidablePred fun i : Fin m => IsSparseProj S i] :
    sparseProjCount S = (univ.filter fun i : Fin m => IsSparseProj S i).card := by
  classical
  simp only [sparseProjCount]
  congr 1
  ext i
  simp

theorem not_isSparseProj_iff {m : ℕ} {β : Type*} {S : Finset (Fin m → β)} {i : Fin m} :
    ¬IsSparseProj S i ↔ IsDenseProj S i :=
  not_lt

/-- A Boolean function `f : BitString r → Bool` is `α`-balanced if both preimages have
cardinality at least `α * 2^r` (equivalently, both lie in `[α * 2^r, (1 - α) * 2^r]`). -/
@[expose] def IsAlphaBalanced {r : ℕ} (α : ℝ) (f : BooleanFunction r) : Prop :=
  α * (2 ^ r : ℝ) ≤ ((univ.filter fun x => f x = false).card : ℝ) ∧
    α * (2 ^ r : ℝ) ≤ ((univ.filter fun x => f x = true).card : ℝ)

theorem isAlphaBalanced_iff {r : ℕ} {α : ℝ} {f : BooleanFunction r} :
    IsAlphaBalanced α f ↔
      α * (2 ^ r : ℝ) ≤ ((univ.filter fun x => f x = false).card : ℝ) ∧
        α * (2 ^ r : ℝ) ≤ ((univ.filter fun x => f x = true).card : ℝ) :=
  Iff.rfl

theorem isAlphaBalanced_iff_abs_sub {r : ℕ} {α : ℝ} {f : BooleanFunction r} :
    IsAlphaBalanced α f ↔
      |((univ.filter fun x => f x = false).card : ℝ) -
        ((univ.filter fun x => f x = true).card : ℝ)| ≤ (1 - 2 * α) * (2 ^ r : ℝ) := by
  have htot :
      ((univ.filter fun x => f x = false).card : ℝ) +
        ((univ.filter fun x => f x = true).card : ℝ) = (2 ^ r : ℝ) := by
    have hnat :
        (univ.filter fun x => f x = false).card +
          (univ.filter fun x => f x = true).card = 2 ^ r := by
      have hpart := card_filter_add_card_filter_not (s := (univ : Finset (BitString r)))
        fun x => f x = false
      simp only [Bool.not_eq_false, card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool] at hpart
      exact hpart
    exact_mod_cast hnat
  rw [IsAlphaBalanced, abs_le]
  constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem isAlphaBalanced_upper {r : ℕ} {α : ℝ} {f : BooleanFunction r}
    (hf : IsAlphaBalanced α f) :
    ((univ.filter fun x => f x = false).card : ℝ) ≤ (1 - α) * (2 ^ r : ℝ) ∧
      ((univ.filter fun x => f x = true).card : ℝ) ≤ (1 - α) * (2 ^ r : ℝ) := by
  have htot :
      ((univ.filter fun x => f x = false).card : ℝ) +
        ((univ.filter fun x => f x = true).card : ℝ) = (2 ^ r : ℝ) := by
    have hnat :
        (univ.filter fun x => f x = false).card +
          (univ.filter fun x => f x = true).card = 2 ^ r := by
      have hpart := card_filter_add_card_filter_not (s := (univ : Finset (BitString r)))
        fun x => f x = false
      simp only [Bool.not_eq_false, card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool] at hpart
      exact hpart
    exact_mod_cast hnat
  exact ⟨by linarith [hf.2], by linarith [hf.1]⟩

/-! ### Formulas, separation, approximation, formal complexity measures, and strong composition -/

/-- A De Morgan formula `F` separates the combinatorial rectangle `A × B` if `F(a) = true`
for all `a ∈ A` and `F(b) = false` for all `b ∈ B`. -/
@[expose] def FormulaSeparates {r : ℕ} (F : Formula Boolean.signature r)
    (A B : Set (BitString r)) : Prop :=
  (∀ a ∈ A, F.eval Boolean.interpretation a = true) ∧
    (∀ b ∈ B, F.eval Boolean.interpretation b = false)

/-- Minimum leaf size of a De Morgan formula separating `A × B` (equals `0` if `A = ∅` or
`B = ∅`, and equals the minimum leaf count of a KW protocol separating `A × B` when both
are nonempty). -/
noncomputable def rectFormulaSize {r : ℕ} (A B : Set (BitString r)) : ℕ :=
  sInf {L | ∃ F : Formula Boolean.signature r, FormulaSeparates F A B ∧ F.leafSize = L}

theorem rectFormulaSize_eq_sInf {r : ℕ} (A B : Set (BitString r)) :
    rectFormulaSize A B =
      sInf {L | ∃ F : Formula Boolean.signature r, FormulaSeparates F A B ∧ F.leafSize = L} := by
  simp only [rectFormulaSize]

/-- A De Morgan formula `F` `q`-approximates `f` if it agrees with `f` on at least a
`q` fraction of inputs. -/
@[expose] def Approximates {r : ℕ} (q : ℝ) (F : Formula Boolean.signature r)
    (f : BooleanFunction r) : Prop :=
  q * (2 ^ r : ℝ) ≤ ((univ.filter fun x => F.eval Boolean.interpretation x = f x).card : ℝ)

theorem approximates_iff {r : ℕ} {q : ℝ} {F : Formula Boolean.signature r}
    {f : BooleanFunction r} :
    Approximates q F f ↔
      q * (2 ^ r : ℝ) ≤ ((univ.filter fun x => F.eval Boolean.interpretation x = f x).card : ℝ) :=
  Iff.rfl

/-- Smallest leaf size of a De Morgan formula `q`-approximating `f` (`L_{3/4}(f)` for
`q = 3 / 4`). -/
noncomputable def approxFormulaSize {r : ℕ} (q : ℝ) (f : BooleanFunction r) : ℕ :=
  sInf {L | ∃ F : Formula Boolean.signature r, Approximates q F f ∧ F.leafSize = L}

theorem approxFormulaSize_eq_sInf {r : ℕ} (q : ℝ) (f : BooleanFunction r) :
    approxFormulaSize q f =
      sInf {L | ∃ F : Formula Boolean.signature r, Approximates q F f ∧ F.leafSize = L} := by
  simp only [approxFormulaSize]

/-- Smallest leaf size of a constant-free NNF De Morgan formula computing `f` (matching
the paper's model where leaves are literals and internal gates are binary `∧`/`∨`). -/
noncomputable def deMorganFormulaSize {r : ℕ} (f : BooleanFunction r) : ℕ :=
  sInf {L | ∃ F : Formula Boolean.signature r,
    F.IsConstantFree ∧ F.IsNNF ∧ F.Computes Boolean.interpretation f ∧ F.leafSize = L}

theorem deMorganFormulaSize_eq_sInf {r : ℕ} (f : BooleanFunction r) :
    deMorganFormulaSize f =
      sInf {L | ∃ F : Formula Boolean.signature r,
        F.IsConstantFree ∧ F.IsNNF ∧ F.Computes Boolean.interpretation f ∧ F.leafSize = L} := by
  simp only [deMorganFormulaSize]

/-- Real-valued formal complexity measure on `n`-variable Boolean functions (Section 2.5,
Paterson / Wegener Lemma 8.1). -/
@[ext]
structure RealFormalComplexityMeasure (n : ℕ) where
  /-- Measure value on each `n`-bit Boolean function. -/
  measure : BooleanFunction n → ℝ
  /-- Positive literals have measure at most `1`. -/
  input_le (i : Fin n) : measure (fun x => x i) ≤ 1
  /-- Negative literals have measure at most `1`. -/
  not_input_le (i : Fin n) : measure (fun x => !(x i)) ≤ 1
  /-- Subadditivity under conjunction. -/
  and_le (f g : BooleanFunction n) :
    measure (fun x => f x && g x) ≤ measure f + measure g
  /-- Subadditivity under disjunction. -/
  or_le (f g : BooleanFunction n) :
    measure (fun x => f x || g x) ≤ measure f + measure g

/-- The strong composition search relation for `KW_f ⊛ KW_g` (Section 2.4): given matrices
`X, Y ∈ {0,1}^{m × r}`, a valid answer `(i, j)` satisfies `X_{i,j} ≠ Y_{i,j}` and
`g(X_i) ≠ g(Y_i)`. -/
@[expose] def StrongCompRel {m r : ℕ} (g : BooleanFunction r)
    (X Y : Fin m → BitString r) (ij : Fin m × Fin r) : Prop :=
  X ij.1 ij.2 ≠ Y ij.1 ij.2 ∧ g (X ij.1) ≠ g (Y ij.1)

theorem strongCompRel_iff {m r : ℕ} {g : BooleanFunction r}
    {X Y : Fin m → BitString r} {ij : Fin m × Fin r} :
    StrongCompRel g X Y ij ↔ X ij.1 ij.2 ≠ Y ij.1 ij.2 ∧ g (X ij.1) ≠ g (Y ij.1) :=
  Iff.rfl

/-- A deterministic protocol strongly separates `X × Y` for inner function `g` if it solves
`StrongCompRel g` on `X × Y`. -/
@[expose] def StronglySeparates {m r : ℕ} (g : BooleanFunction r)
    (p : Protocol (Fin m → BitString r) (Fin m → BitString r) (Fin m × Fin r))
    (X Y : Set (Fin m → BitString r)) : Prop :=
  p.Solves (StrongCompRel g) X Y

/-- A deterministic protocol solves the strong composition `KW_f ⊛ KW_g` if it strongly
separates `(f ⋄ g)⁻¹(1) × (f ⋄ g)⁻¹(0)`. -/
@[expose] def SolvesStrongKW {m r : ℕ} (f : BooleanFunction m) (g : BooleanFunction r)
    (p : Protocol (Fin m → BitString r) (Fin m → BitString r) (Fin m × Fin r)) : Prop :=
  StronglySeparates g p {X | blockCompose f g X = true} {Y | blockCompose f g Y = false}

/-- Swapping Alice and Bob preserves `StrongCompRel`. -/
theorem stronglySeparates_swap {m r : ℕ} {g : BooleanFunction r}
    {p : Protocol (Fin m → BitString r) (Fin m → BitString r) (Fin m × Fin r)}
    {X Y : Set (Fin m → BitString r)} (hp : StronglySeparates g p X Y) :
    StronglySeparates g p.swap Y X := by
  intro y hy x hx
  have h := hp x hx y hy
  rw [Protocol.run_swap]
  exact ⟨h.1.symm, h.2.symm⟩

/-- Swapping Alice and Bob preserves `leafCount`. -/
@[simp] theorem protocol_leafCount_swap {X Y Z : Type*} (p : Protocol X Y Z) :
    p.swap.leafCount = p.leafCount := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ =>
    simp only [Protocol.swap, Protocol.leafCount_alice, Protocol.leafCount_bob, ih₀, ih₁]

end Papers.arxiv_2410_10189
