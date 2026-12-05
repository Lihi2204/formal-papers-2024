module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurício Collares, Sahar Diskin, Joshua
   Erde, Michael Krivelevich, "Long Cycles in Percolated Expanders", arXiv:2407.11495,
   https://arxiv.org/abs/2407.11495, DOI: https://doi.org/10.37236/13219. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GraphTransport
public import PaperLib.Combinatorics.SimpleGraph.Jumbled
public import PaperLib.Probability.Percolation.GraphPercolation
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Core Definitions, Expander Properties, and Binomial Concentration

This module introduces the paper's core graph-theoretic and probabilistic definitions for
*Long Cycles in Percolated Expanders* (`arXiv:2407.11495`), establishes elementary structural,
measurability, and monotonicity properties of bond percolation events, and proves the paper's
two-sided binomial Chernoff tail inequality.

## Main declarations

- `Papers.arxiv_2407_11495.edgeCountBetween_eq_card_interedges`,
  `Papers.arxiv_2407_11495.edgeCountBetween_biUnion_left`,
  `Papers.arxiv_2407_11495.card_inter_externalNeighborFinset_le_edgeCountBetween`:
  bridge lemmas for `SimpleGraph.edgeCountBetween` ($e_H(A, B)$).
- `Papers.arxiv_2407_11495.IsVertexExpander`, `Papers.arxiv_2407_11495.IsKDExpander`:
  $(I, d)$-vertex-expander and $(k, d)$-vertex-expander predicates using
  `SimpleGraph.externalNeighborFinset`.
- `Papers.arxiv_2407_11495.HasPathOfLength`, `Papers.arxiv_2407_11495.HasCycleOfLength`:
  existence of a simple path or simple cycle of length at least $L$.
- `Papers.arxiv_2407_11495.bondHasPathEvent`, `Papers.arxiv_2407_11495.bondHasCycleEvent`:
  percolation events on `G.edgeSet → Bool` for the presence of a long path or cycle in
  `G.bondOpenGraph ω`, together with upper-set, measurability, and subgraph/probability monotonicity
  lemmas.
- `Papers.arxiv_2407_11495.card_ge_of_isKDExpander`,
  `Papers.arxiv_2407_11495.card_edgeFinset_ge_of_isKDExpander`: vertex and edge count lower
  bounds for $(k, d)$-expanders ($|V(G)| \ge k(d + 1)$ and $2|E(G)| \ge kd^2$).
- `Papers.arxiv_2407_11495.binomial_abs_sub_gt_lt_two_mul_exp`: two-sided binomial Chernoff
  tail bound.
- `Papers.arxiv_2407_11495.LongCycleExpanderConjecture`: open conjecture on long cycles in
  percolated $(k, d)$-expanders.

## Source correspondence

Corresponds to `Long_cyles_in_expanders.tex` (`arXiv:2407.11495`):
- Section 2.1: `SimpleGraph.edgeCountBetween`, `IsVertexExpander`,
  `IsKDExpander`.
- Section 2.3, Lemma `\label{l:Chernoff}`:
  `binomial_abs_sub_gt_lt_two_mul_exp`.
- Section 3, edge count bound $|E(G)| \ge kd^2/2$:
  `card_edgeFinset_ge_of_isKDExpander`.
- Section 5, Conjecture `\label{conjecture}`:
  `LongCycleExpanderConjecture`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_11495

open SimpleGraph MeasureTheory ProbabilityTheory unitInterval
open scoped Finset ProbabilityTheory

section GraphDefs

variable {V : Type*}

/-- Relates `SimpleGraph.edgeCountBetween` to the cardinality of `H.interedges`. -/
theorem edgeCountBetween_eq_card_interedges (H : SimpleGraph V) (A B : Finset V)
    [DecidableRel H.Adj] :
    H.edgeCountBetween A B = (H.interedges A B).card := by
  rw [SimpleGraph.edgeCountBetween_eq_card_filter]
  rfl

/-- Additivity of `SimpleGraph.edgeCountBetween` over a disjoint union on the left. -/
theorem edgeCountBetween_biUnion_left {ι : Type*} [DecidableEq V] (H : SimpleGraph V)
    (s : Finset ι) (f : ι → Finset V)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (B : Finset V) :
    H.edgeCountBetween (s.biUnion f) B = ∑ i ∈ s, H.edgeCountBetween (f i) B := by
  classical
  simp only [edgeCountBetween_eq_card_interedges]
  have hEq : H.interedges (s.biUnion f) B = s.biUnion fun i ↦ H.interedges (f i) B := by
    ext ⟨u, v⟩
    simp only [SimpleGraph.mem_interedges_iff, Finset.mem_biUnion]
    exact ⟨fun ⟨⟨i, hi, hu⟩, hv, hadj⟩ ↦ ⟨i, hi, hu, hv, hadj⟩,
      fun ⟨i, hi, hu, hv, hadj⟩ ↦ ⟨⟨i, hi, hu⟩, hv, hadj⟩⟩
  rw [hEq, Finset.card_biUnion]
  intro i hi j hj hij
  change Disjoint (H.interedges (f i) B) (H.interedges (f j) B)
  rw [Finset.disjoint_left]
  intro ⟨u, v⟩ h1 h2
  rw [SimpleGraph.mem_interedges_iff] at h1 h2
  exact Finset.disjoint_left.mp (hdisj hi hj hij) h1.1 h2.1

/-- For any vertex subsets `A` and `B`, the number of edges between `A` and `B` is at least the
number of external neighbors of `A` lying in `B`. -/
theorem card_inter_externalNeighborFinset_le_edgeCountBetween [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (A B : Finset V) :
    (H.externalNeighborFinset A ∩ B).card ≤ H.edgeCountBetween A B := by
  classical
  rw [edgeCountBetween_eq_card_interedges]
  have hex : ∀ v ∈ H.externalNeighborFinset A ∩ B, ∃ u ∈ A, H.Adj u v := by
    intro v hv
    rw [Finset.mem_inter, SimpleGraph.mem_externalNeighborFinset_iff] at hv
    exact hv.1.2
  choose f hfA hfAdj using hex
  refine Finset.card_le_card_of_injOn (fun v ↦ if hv : v ∈ H.externalNeighborFinset A ∩ B
      then (f v hv, v) else (v, v)) ?_ ?_
  · intro v hv
    simp only [Finset.mem_coe] at hv
    simp only [Finset.mem_coe, SimpleGraph.mem_interedges_iff, dite_eq_left hv]
    exact ⟨hfA v hv, (Finset.mem_inter.mp hv).2, hfAdj v hv⟩
  · intro v₁ hv₁ v₂ hv₂ hEq
    simp only [Finset.mem_coe] at hv₁ hv₂
    simp only [dite_eq_left hv₁, dite_eq_left hv₂, Prod.mk.injEq] at hEq
    exact hEq.2

/-- A finite graph `G` is an `(S, d)`-vertex-expander if every subset `X ⊆ V(G)` with `|X| ∈ S`
satisfies `|N_G(X)| ≥ d * |X|`. -/
def IsVertexExpander [Fintype V] (G : SimpleGraph V) (S : Set ℕ) (d : ℕ) : Prop :=
  ∀ X : Finset V, X.card ∈ S → d * X.card ≤ (G.externalNeighborFinset X).card

/-- Definitional unfolding of `IsVertexExpander`. -/
theorem isVertexExpander_def [Fintype V] (G : SimpleGraph V) (S : Set ℕ) (d : ℕ) :
    IsVertexExpander G S d =
      (∀ X : Finset V, X.card ∈ S → d * X.card ≤ (G.externalNeighborFinset X).card) := by
  rfl

/-- Characterization of `IsVertexExpander`. -/
@[simp]
theorem isVertexExpander_iff [Fintype V] (G : SimpleGraph V) (S : Set ℕ) (d : ℕ) :
    IsVertexExpander G S d ↔
      ∀ X : Finset V, X.card ∈ S → d * X.card ≤ (G.externalNeighborFinset X).card := by
  rfl

/-- A finite graph `G` is a `(k, d)`-vertex-expander if it is a `({k}, d)`-vertex-expander, i.e.,
every `k`-element vertex subset `S` satisfies `|N_G(S)| ≥ k * d`. -/
def IsKDExpander [Fintype V] (G : SimpleGraph V) (k d : ℕ) : Prop :=
  IsVertexExpander G {k} d

/-- Definitional unfolding of `IsKDExpander`. -/
theorem isKDExpander_def [Fintype V] (G : SimpleGraph V) (k d : ℕ) :
    IsKDExpander G k d = IsVertexExpander G {k} d := by
  rfl

/-- Characterization of `IsKDExpander`. -/
@[simp]
theorem isKDExpander_iff [Fintype V] (G : SimpleGraph V) (k d : ℕ) :
    IsKDExpander G k d ↔
      ∀ S : Finset V, S.card = k → k * d ≤ (G.externalNeighborFinset S).card := by
  simp only [isKDExpander_def, isVertexExpander_iff, Set.mem_singleton_iff]
  constructor
  · intro h S hS
    simpa [hS, Nat.mul_comm] using h S hS
  · intro h S hS
    simpa [hS, Nat.mul_comm] using h S hS

/-- A `(k, d)`-expander on at least `k` vertices has at least `k * (d + 1)` vertices. -/
theorem card_ge_of_isKDExpander [Fintype V] {G : SimpleGraph V} {k d : ℕ}
    (hV : k ≤ Fintype.card V) (hexp : IsKDExpander G k d) :
    k * (d + 1) ≤ Fintype.card V := by
  classical
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa using hV)
  have hN : k * d ≤ (G.externalNeighborFinset S).card := (isKDExpander_iff G k d).mp hexp S hScard
  have hU : (S ∪ G.externalNeighborFinset S).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [SimpleGraph.card_union_externalNeighborFinset, hScard] at hU
  calc
    k * (d + 1) = k + k * d := by ring
    _ ≤ k + (G.externalNeighborFinset S).card := Nat.add_le_add_left hN k
    _ ≤ Fintype.card V := hU

/-- Every `(k, d)`-expander on at least `k` vertices satisfies `k * d ^ 2 ≤ 2 * |E(G)|`. -/
theorem card_edgeFinset_ge_of_isKDExpander [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k d : ℕ} (hV : k ≤ Fintype.card V) (hexp : IsKDExpander G k d) :
    k * d ^ 2 ≤ 2 * G.edgeFinset.card := by
  classical
  have hcard : k * (d + 1) ≤ Fintype.card V := card_ge_of_isKDExpander hV hexp
  have hkd : d * k ≤ Fintype.card V := by
    calc
      d * k = k * d := Nat.mul_comm d k
      _ ≤ k * (d + 1) := Nat.mul_le_mul_left k (Nat.le_succ d)
      _ ≤ Fintype.card V := hcard
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let f : Fin d → Finset V := fun i ↦
    (Finset.univ : Finset (Fin k)).image fun j ↦
      e ⟨i.1 * k + j.1, lt_of_lt_of_le (by
        have hi : (i.1 + 1) * k ≤ d * k := Nat.mul_le_mul_right k i.2
        linarith [j.2]) hkd⟩
  have hf_card : ∀ i : Fin d, (f i).card = k := fun i ↦ by
    rw [Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ hEq
      have hval := congrArg Fin.val (e.injective hEq)
      exact Fin.ext (Nat.add_left_cancel hval)
  have hf_disj : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint f := by
    intro i₁ _ i₂ _ hne
    change Disjoint (f i₁) (f i₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨j₂, _, hEq⟩
    have hval : i₁.1 * k + j₁.1 = i₂.1 * k + j₂.1 := (congrArg Fin.val (e.injective hEq)).symm
    have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) j₁.2
    have hdiv : (i₁.1 * k + j₁.1) / k = (i₂.1 * k + j₂.1) / k := congrArg (· / k) hval
    rw [Nat.mul_comm i₁.1 k, Nat.mul_comm i₂.1 k, Nat.mul_add_div hkpos, Nat.mul_add_div hkpos,
      Nat.div_eq_of_lt j₁.2, Nat.div_eq_of_lt j₂.2, Nat.add_zero, Nat.add_zero] at hdiv
    exact hne (Fin.ext hdiv)
  have hdeg_ge : ∀ i : Fin d, k * d ≤ ∑ v ∈ f i, G.degree v := fun i ↦ by
    have hN : k * d ≤ (G.externalNeighborFinset (f i)).card :=
      (isKDExpander_iff G k d).mp hexp (f i) (hf_card i)
    have hstep : (G.externalNeighborFinset (f i)).card ≤ G.edgeCountBetween (f i) Finset.univ := by
      simpa using card_inter_externalNeighborFinset_le_edgeCountBetween G (f i) Finset.univ
    have hedge_le : G.edgeCountBetween (f i) Finset.univ ≤ ∑ v ∈ f i, G.degree v := by
      rw [edgeCountBetween_eq_card_interedges]
      have hbi : G.interedges (f i) Finset.univ =
          (f i).biUnion fun u ↦ (G.neighborFinset u).image fun w ↦ (u, w) := by
        ext ⟨u, w⟩
        simp [SimpleGraph.mem_interedges_iff, SimpleGraph.mem_neighborFinset]
      rw [hbi]
      calc
        ((f i).biUnion fun u ↦ (G.neighborFinset u).image fun w ↦ (u, w)).card
            ≤ ∑ u ∈ f i, ((G.neighborFinset u).image fun w ↦ (u, w)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ u ∈ f i, (G.neighborFinset u).card :=
          Finset.sum_le_sum fun u _ ↦ Finset.card_image_le
        _ = ∑ u ∈ f i, G.degree u := by simp [SimpleGraph.card_neighborFinset_eq_degree]
    exact hN.trans (hstep.trans hedge_le)
  have hsum_le : ∑ i : Fin d, ∑ v ∈ f i, G.degree v ≤ ∑ v : V, G.degree v := by
    rw [← Finset.sum_biUnion (fun i hi j hj hij ↦ hf_disj hi hj hij)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hhand : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  calc
    k * d ^ 2 = ∑ _i : Fin d, k * d := by simp [pow_two]; ring
    _ ≤ ∑ i : Fin d, ∑ v ∈ f i, G.degree v := Finset.sum_le_sum fun i _ ↦ hdeg_ge i
    _ ≤ ∑ v : V, G.degree v := hsum_le
    _ = 2 * G.edgeFinset.card := hhand

/-- Existence of a simple path of length at least `L` in `H`. -/
def HasPathOfLength (H : SimpleGraph V) (L : ℕ) : Prop :=
  ∃ (u v : V) (p : H.Walk u v), p.IsPath ∧ L ≤ p.length

/-- Definitional unfolding of `HasPathOfLength`. -/
theorem hasPathOfLength_def (H : SimpleGraph V) (L : ℕ) :
    HasPathOfLength H L = ∃ (u v : V) (p : H.Walk u v), p.IsPath ∧ L ≤ p.length := by
  rfl

/-- Characterization of `HasPathOfLength`. -/
@[simp]
theorem hasPathOfLength_iff (H : SimpleGraph V) (L : ℕ) :
    HasPathOfLength H L ↔ ∃ (u v : V) (p : H.Walk u v), p.IsPath ∧ L ≤ p.length := by
  rfl

/-- `HasPathOfLength` is monotone in the graph. -/
theorem HasPathOfLength.mono {H₁ H₂ : SimpleGraph V} {L : ℕ} (h : H₁ ≤ H₂)
    (hp : HasPathOfLength H₁ L) : HasPathOfLength H₂ L := by
  rcases hp with ⟨u, v, p, hp, hlen⟩
  refine ⟨u, v, p.map (SimpleGraph.Hom.ofLE h), ?_, ?_⟩
  · exact hp.map Function.injective_id
  · simpa using hlen

/-- Existence of a simple cycle of length (equivalently, order) at least `L` in `H`. -/
def HasCycleOfLength (H : SimpleGraph V) (L : ℕ) : Prop :=
  ∃ (u : V) (c : H.Walk u u), c.IsCycle ∧ L ≤ c.length

/-- Definitional unfolding of `HasCycleOfLength`. -/
theorem hasCycleOfLength_def (H : SimpleGraph V) (L : ℕ) :
    HasCycleOfLength H L = ∃ (u : V) (c : H.Walk u u), c.IsCycle ∧ L ≤ c.length := by
  rfl

/-- Characterization of `HasCycleOfLength`. -/
@[simp]
theorem hasCycleOfLength_iff (H : SimpleGraph V) (L : ℕ) :
    HasCycleOfLength H L ↔ ∃ (u : V) (c : H.Walk u u), c.IsCycle ∧ L ≤ c.length := by
  rfl

/-- `HasCycleOfLength` is monotone in the graph. -/
theorem HasCycleOfLength.mono {H₁ H₂ : SimpleGraph V} {L : ℕ} (h : H₁ ≤ H₂)
    (hc : HasCycleOfLength H₁ L) : HasCycleOfLength H₂ L := by
  rcases hc with ⟨u, c, hc, hlen⟩
  refine ⟨u, c.map (SimpleGraph.Hom.ofLE h), ?_, ?_⟩
  · exact hc.map Function.injective_id
  · simpa using hlen

/-- Bond percolation event that the open subgraph `G.bondOpenGraph ω` contains a simple path of
length at least `L`. -/
def bondHasPathEvent (G : SimpleGraph V) (L : ℕ) : Set (G.edgeSet → Bool) :=
  {ω | HasPathOfLength (G.bondOpenGraph ω) L}

/-- Definitional unfolding of `bondHasPathEvent`. -/
theorem bondHasPathEvent_def (G : SimpleGraph V) (L : ℕ) :
    bondHasPathEvent G L = {ω | HasPathOfLength (G.bondOpenGraph ω) L} := by
  rfl

/-- Membership in `bondHasPathEvent`. -/
@[simp]
theorem mem_bondHasPathEvent_iff (G : SimpleGraph V) (L : ℕ) (ω : G.edgeSet → Bool) :
    ω ∈ bondHasPathEvent G L ↔ HasPathOfLength (G.bondOpenGraph ω) L := by
  rfl

/-- Bond percolation event that the open subgraph `G.bondOpenGraph ω` contains a simple cycle of
length (order) at least `L`. -/
def bondHasCycleEvent (G : SimpleGraph V) (L : ℕ) : Set (G.edgeSet → Bool) :=
  {ω | HasCycleOfLength (G.bondOpenGraph ω) L}

/-- Definitional unfolding of `bondHasCycleEvent`. -/
theorem bondHasCycleEvent_def (G : SimpleGraph V) (L : ℕ) :
    bondHasCycleEvent G L = {ω | HasCycleOfLength (G.bondOpenGraph ω) L} := by
  rfl

/-- Membership in `bondHasCycleEvent`. -/
@[simp]
theorem mem_bondHasCycleEvent_iff (G : SimpleGraph V) (L : ℕ) (ω : G.edgeSet → Bool) :
    ω ∈ bondHasCycleEvent G L ↔ HasCycleOfLength (G.bondOpenGraph ω) L := by
  rfl

/-- `bondHasPathEvent G L` is an upper set in `G.edgeSet → Bool`. -/
theorem isUpperSet_bondHasPathEvent (G : SimpleGraph V) (L : ℕ) :
    IsUpperSet (bondHasPathEvent G L) :=
  fun _ _ hle hω ↦ hω.mono (G.bondOpenGraph_mono hle)

/-- `bondHasCycleEvent G L` is an upper set in `G.edgeSet → Bool`. -/
theorem isUpperSet_bondHasCycleEvent (G : SimpleGraph V) (L : ℕ) :
    IsUpperSet (bondHasCycleEvent G L) :=
  fun _ _ hle hω ↦ hω.mono (G.bondOpenGraph_mono hle)

/-- On a finite vertex set, every set of bond configurations is measurable. -/
theorem measurableSet_bondEvent_of_finite [Finite V] (G : SimpleGraph V)
    (A : Set (G.edgeSet → Bool)) : MeasurableSet A := by
  have : Finite G.edgeSet := Subtype.finite
  rw [ProbabilityTheory.measurableSpace_pi_bool_eq_top]
  trivial

/-- Monotonicity of `bondHasPathEvent` probability in the percolation parameter `p`. -/
theorem bondHasPathEvent_mono_prob [Finite V] (G : SimpleGraph V) (L : ℕ)
    {p q : unitInterval} (hpq : p ≤ q) :
    (G.bondMeasure p).real (bondHasPathEvent G L) ≤
      (G.bondMeasure q).real (bondHasPathEvent G L) := by
  rw [SimpleGraph.bondMeasure_def, SimpleGraph.bondMeasure_def]
  exact bernoulliHomMeasure_real_mono_of_isUpperSet hpq (isUpperSet_bondHasPathEvent G L)
    (measurableSet_bondEvent_of_finite G _)

/-- Monotonicity of `bondHasCycleEvent` probability in the percolation parameter `p`. -/
theorem bondHasCycleEvent_mono_prob [Finite V] (G : SimpleGraph V) (L : ℕ)
    {p q : unitInterval} (hpq : p ≤ q) :
    (G.bondMeasure p).real (bondHasCycleEvent G L) ≤
      (G.bondMeasure q).real (bondHasCycleEvent G L) := by
  rw [SimpleGraph.bondMeasure_def, SimpleGraph.bondMeasure_def]
  exact bernoulliHomMeasure_real_mono_of_isUpperSet hpq (isUpperSet_bondHasCycleEvent G L)
    (measurableSet_bondEvent_of_finite G _)

/-- Monotonicity of `bondHasCycleEvent` probability under graph embeddings `f : G₀ ↪g G` (in
particular, passing from a subgraph `G₀` on a subset of vertices to `G`). -/
theorem bondHasCycleEvent_mono_embedding {V₀ V : Type*} [Finite V₀]
    {G₀ : SimpleGraph V₀} {G : SimpleGraph V} (f : G₀ ↪g G) (L : ℕ) (p : unitInterval) :
    (G₀.bondMeasure p).real (bondHasCycleEvent G₀ L) ≤
      (G.bondMeasure p).real (bondHasCycleEvent G L) := by
  let g : G₀.edgeSet → G.edgeSet := fun e ↦
    ⟨Sym2.map f e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        simpa [SimpleGraph.mem_edgeSet] using (f.map_rel_iff).mpr he⟩
  have hg : Function.Injective g := by
    intro e₁ e₂ hEq
    apply Subtype.ext
    have hmap : Sym2.map f e₁.1 = Sym2.map f e₂.1 := congrArg Subtype.val hEq
    exact Sym2.map.injective f.injective hmap
  rw [SimpleGraph.bondMeasure_def, SimpleGraph.bondMeasure_def]
  refine SimpleGraph.precomp_bernoulliHomMeasure_real_le hg p
    (measurableSet_bondEvent_of_finite G₀ _) ?_
  intro η hη
  rcases hη with ⟨u, c, hc, hlen⟩
  let φ : G₀.bondOpenGraph (fun e ↦ η (g e)) →g G.bondOpenGraph η :=
    { toFun := f
      map_rel' := by
        intro a b hab
        rw [SimpleGraph.bondOpenGraph_adj] at hab ⊢
        rcases hab with ⟨hab₀, hηe⟩
        refine ⟨f.map_rel_iff.mpr hab₀, ?_⟩
        simpa [g] using hηe }
  refine ⟨f u, c.map φ, hc.map f.injective, ?_⟩
  simpa using hlen

/-- Open conjecture on long cycles in percolated `(k, d)`-vertex-expanders: for every `k, d ∈ ℕ`
with `0 < d` and every `(k, d)`-expander `G` on at least `k` vertices, with `ε > 0` sufficiently
small and `p = (1 + ε) / d`, the percolated graph `G_p` contains a cycle of length `Ω_ε(kd)` with
probability tending to `1` as `k → ∞`. -/
def LongCycleExpanderConjecture.{u} : Prop :=
  ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ C > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ k₀ : ℕ,
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (k d : ℕ) (p : unitInterval),
        0 < d → k₀ ≤ k → k ≤ Fintype.card V → IsKDExpander G k d →
        (p : ℝ) = (1 + ε) / (d : ℝ) →
        1 - δ ≤ (G.bondMeasure p).real (bondHasCycleEvent G ⌈C * (k : ℝ) * (d : ℝ)⌉₊)

/-- Definitional unfolding of `LongCycleExpanderConjecture`. -/
theorem longCycleExpanderConjecture_def.{u} :
    LongCycleExpanderConjecture.{u} =
      (∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ C > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ k₀ : ℕ,
          ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (k d : ℕ) (p : unitInterval),
            0 < d → k₀ ≤ k → k ≤ Fintype.card V → IsKDExpander G k d →
            (p : ℝ) = (1 + ε) / (d : ℝ) →
            1 - δ ≤ (G.bondMeasure p).real (bondHasCycleEvent G ⌈C * (k : ℝ) * (d : ℝ)⌉₊)) := by
  rfl

end GraphDefs

section Chernoff

/-- Two-sided Chernoff tail bound for a binomial random variable `X ~ Bin(n, p)`: for every
`0 ≤ t ≤ n * p / 2`, `P[|X - n * p| > t] < 2 * exp(-t ^ 2 / (3 * n * p))`. -/
theorem binomial_abs_sub_gt_lt_two_mul_exp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(n, p) P) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ (n : ℝ) * (p : ℝ) / 2) :
    P.real {ω | t < |(X ω : ℝ) - (n : ℝ) * (p : ℝ)|} <
      2 * Real.exp (-t ^ 2 / (3 * ((n : ℝ) * (p : ℝ)))) := by
  set μ : ℝ := (n : ℝ) * (p : ℝ)
  have hμ0 : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg n) p.2.1
  by_cases ht_eq : t = 0
  · subst ht_eq
    have hle1 : P.real {ω | (0 : ℝ) < |(X ω : ℝ) - μ|} ≤ 1 := by
      calc
        P.real {ω | (0 : ℝ) < |(X ω : ℝ) - μ|} ≤ P.real Set.univ :=
          measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp
    simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
    linarith
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
  have hμ_pos : 0 < μ := by linarith
  set δ : ℝ := t / μ
  have hδ_pos : 0 < δ := div_pos ht_pos hμ_pos
  have hδ_le_half : δ ≤ 1 / 2 := by
    rw [div_le_iff₀ hμ_pos]
    linarith
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt hδ_le_half (by norm_num)
  have hδ_le_one : δ ≤ 1 := le_of_lt hδ_lt_one
  have hμ_eq : (p : ℝ) * (n : ℝ) = μ := mul_comm _ _
  have ht_eq_mul : δ * μ = t := div_mul_cancel₀ t (ne_of_gt hμ_pos)
  have hsub : {ω | t < |(X ω : ℝ) - μ|} ⊆
      {ω | (1 + δ) * ((p : ℝ) * (n : ℝ)) ≤ (X ω : ℝ)} ∪
        {ω | (X ω : ℝ) ≤ (1 - δ) * ((p : ℝ) * (n : ℝ))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rw [hμ_eq]
    rcases lt_abs.mp hω with h1 | h2
    · left; linarith
    · right; linarith
  have hunion : P.real {ω | t < |(X ω : ℝ) - μ|} ≤
      P.real {ω | (1 + δ) * ((p : ℝ) * (n : ℝ)) ≤ (X ω : ℝ)} +
        P.real {ω | (X ω : ℝ) ≤ (1 - δ) * ((p : ℝ) * (n : ℝ))} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hup_le := measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial hX (le_of_lt hδ_pos)
  have hup_lt : Real.exp (-((p : ℝ) * (n : ℝ)) * δ ^ 2 / (2 + 2 * δ / 3)) <
      Real.exp (-((p : ℝ) * (n : ℝ)) * δ ^ 2 / 3) :=
    exp_neg_mul_div_lt_exp_neg_mul_div_three (hμ_eq.symm ▸ hμ_pos) hδ_pos hδ_le_one
  have hlo_le := measureReal_le_one_sub_mul_le_exp_bennettRate_of_hasLaw_binomial hX
    (le_of_lt hδ_pos) hδ_lt_one
  have hlo_lt : Real.exp (-((p : ℝ) * (n : ℝ)) * bennettRate (-δ)) <
      Real.exp (-((p : ℝ) * (n : ℝ)) * δ ^ 2 / 2) :=
    exp_neg_mul_bennettRate_neg_lt_exp_neg_mul_sq_div_two (hμ_eq.symm ▸ hμ_pos) hδ_pos hδ_lt_one
  have hlo_exp : Real.exp (-((p : ℝ) * (n : ℝ)) * δ ^ 2 / 2) ≤
      Real.exp (-((p : ℝ) * (n : ℝ)) * δ ^ 2 / 3) := by
    apply Real.exp_le_exp.mpr
    have hnn : 0 ≤ ((p : ℝ) * (n : ℝ)) * δ ^ 2 := mul_nonneg (hμ_eq.symm ▸ hμ0) (sq_nonneg δ)
    linarith
  have hexp_eq : -((p : ℝ) * (n : ℝ)) * δ ^ 2 / 3 = -t ^ 2 / (3 * μ) := by
    rw [hμ_eq]
    have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
    field_simp [δ, hμ_ne]
    nlinarith [ht_eq_mul]
  have hup : P.real {ω | (1 + δ) * ((p : ℝ) * (n : ℝ)) ≤ (X ω : ℝ)} <
      Real.exp (-t ^ 2 / (3 * μ)) := by
    rw [← hexp_eq]; exact lt_of_le_of_lt hup_le hup_lt
  have hlo : P.real {ω | (X ω : ℝ) ≤ (1 - δ) * ((p : ℝ) * (n : ℝ))} <
      Real.exp (-t ^ 2 / (3 * μ)) := by
    rw [← hexp_eq]; exact lt_of_le_of_lt hlo_le (lt_of_lt_of_le hlo_lt hlo_exp)
  linarith

end Chernoff

end Papers.arxiv_2407_11495
