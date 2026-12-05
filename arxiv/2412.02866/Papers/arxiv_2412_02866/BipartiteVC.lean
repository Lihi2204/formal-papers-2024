module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Suk, Ethan Patrick White, "A note on
   the no-$(d+2)$-on-a-sphere problem", arXiv:2412.02866 (v1), https://arxiv.org/abs/2412.02866v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.Trace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Bipartite VC-Dimension Theory and the Semi-Algebraic Zarankiewicz Bound

This module formalizes the VC-dimension preliminaries and the Fox–Pach–Sheffer–Suk–Zahl bipartite
Zarankiewicz bound for set systems of polynomial primal shatter growth from
`arXiv:2412.02866v1` under standard Lean axioms:

1. **Bipartite neighborhood systems and incidence graphs**: for a bipartite graph
   `G : SimpleGraph (P ⊕ Q)` with `G ≤ completeBipartiteGraph P Q`, we define `leftNeighborSet G q`,
   the associated set family `bipartiteSetSystem G` on `P`, and the `Finset`-indexed incidence
   graph `bipartiteIncidenceGraph P Q R` with edge-counting and $K_{t, t}$-freeness criteria.
2. **Primal shatter function and Sauer–Shelah bounds**: we define `primalShatter P 𝒜 z`, establish
   its monotonicity and trace bounds, prove the Sauer–Shelah inequality
   `primalShatter P 𝒜 z ≤ ∑ i ∈ Finset.Iic 𝒜.vcDim, z.choose i`, and deduce the polynomial bound
   `primalShatter P 𝒜 z ≤ (d₀ + 1) * z ^ d₀` for `1 ≤ z` when `𝒜.vcDim ≤ d₀`.
3. **Bipartite VC Zarankiewicz theorem**: using elementary finite-sum Bernoulli sampling moments,
   Chebyshev and Markov tail bounds, $K_{t, t}$-free fiber counting, and Mean Value Theorem
   telescoping, we prove for `2 ≤ d₀` that every $K_{t, t}$-free bipartite graph `G` whose
   left-neighborhood family obeys `primalShatter Finset.univ (bipartiteSetSystem G) z ≤ c * z ^ d₀`
   for all `1 ≤ z` satisfies
   `(#G.edgeFinset : ℝ) ≤ 10 * c * t ^ (2 * d₀ + 1) * (d₀ * log₂ d₀) ^ d₀ *`
   `(m * n ^ (1 - 1 / d₀) + n)`.
4. **Boundary sharpness at `d₀ = 1`**: we construct the matching bipartite graph on
   `Fin N ⊕ Fin N` (`2 ≤ N`) to show that the explicit constant vanishes at `d₀ = 1` because
   `log₂ 1 = 0`.

## Main declarations

* `Papers.arxiv_2412_02866.leftNeighborSet`, `Papers.arxiv_2412_02866.bipartiteSetSystem`
* `Papers.arxiv_2412_02866.bipartiteIncidenceGraph`,
  `Papers.arxiv_2412_02866.card_edgeFinset_bipartiteIncidenceGraph`,
  `Papers.arxiv_2412_02866.card_edgeFinset_bipartiteIncidenceGraph_eq_sum_filter`,
  `Papers.arxiv_2412_02866.free_completeBipartiteGraph_bipartiteIncidenceGraph_of_filter_lt`
* `Papers.arxiv_2412_02866.primalShatter`,
  `Papers.arxiv_2412_02866.primalShatter_le_sum_vcDim`,
  `Papers.arxiv_2412_02866.primalShatter_le_mul_pow_of_vcDim_le`
* `Papers.arxiv_2412_02866.bipVC_explicit`,
  `Papers.arxiv_2412_02866.exists_bipVC_const`,
  `Papers.arxiv_2412_02866.bipVC_of_vcDim_le`,
  `Papers.arxiv_2412_02866.card_edgeFinset_bipartiteIncidenceGraph_le_of_vcDim_le`
* `Papers.arxiv_2412_02866.matchingBipartiteGraph`,
  `Papers.arxiv_2412_02866.not_bipVC_explicit_at_d0_eq_one`

## Source correspondence

From `main.tex` (`arXiv:2412.02866v1`), Section `\label{secvc}`:

* Lines 95–99 (bipartite neighborhood set system and primal shatter function):
  `leftNeighborSet`, `bipartiteSetSystem`, `bipartiteIncidenceGraph`, `primalShatter`.
* Equation `\label{sauer}` (line 102, Sauer–Shelah lemma):
  `primalShatter_le_sum_vcDim`, `primalShatter_le_sum_of_vcDim_le`,
  `primalShatter_le_mul_pow_of_vcDim_le`.
* Theorem `\label{bipVC}` (lines 108–116, Fox–Pach–Sheffer–Suk–Zahl bipartite VC bound):
  `bipVC_explicit`, `exists_bipVC_const`, `bipVC_of_vcDim_le`,
  `card_edgeFinset_bipartiteIncidenceGraph_le_of_vcDim_le`.

## Formalization Notes

In `arXiv:2412.02866v1`, Theorem `\label{bipVC}` (lines 108–116, citing Fox, Pach, Sheffer, Suk,
and Zahl, *J. Eur. Math. Soc.* **19** (2017), Theorem 2.1, where `d₀ > 1` is assumed) omits the
hypothesis `2 ≤ d₀` (and tacitly restricts `π_ℱ(z) ≤ c z^{d₀}` to `1 ≤ z`, since `π_ℱ(0) = 1`
whenever `Q` is nonempty). At `d₀ = 1`, `log₂ 1 = 0`, so the stated explicit constant
`10 * c * t ^ (2 * d₀ + 1) * (d₀ * log₂ d₀) ^ d₀` evaluates to `0`, whereas the $K_{2, 2}$-free
perfect matching on `Fin N ⊕ Fin N` (`2 ≤ N`) has `N` edges and left-neighborhood VC-dimension `1`
with `π_ℱ(z) ≤ 2 * z ^ 1` for all `1 ≤ z` (`not_bipVC_explicit_at_d0_eq_one`). Adding `2 ≤ d₀`
restores the theorem unconditionally (`bipVC_explicit`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2412_02866

/-! ### 1. Bipartite Neighborhood Systems and Finset Incidence Graphs -/

section BipartiteNeighborhoods

/-- The neighborhood of a right vertex `q : Q` inside the left part `P` of `G`. -/
def leftNeighborSet {P Q : Type*} [Fintype P]
    (G : SimpleGraph (P ⊕ Q)) [DecidableRel G.Adj] (q : Q) : Finset P :=
  Finset.univ.filter fun p ↦ G.Adj (Sum.inl p) (Sum.inr q)

/-- Definitional unfolding of `leftNeighborSet`. -/
theorem leftNeighborSet_def {P Q : Type*} [Fintype P]
    (G : SimpleGraph (P ⊕ Q)) [DecidableRel G.Adj] (q : Q) :
    leftNeighborSet G q = Finset.univ.filter fun p ↦ G.Adj (Sum.inl p) (Sum.inr q) := by
  rfl

/-- Membership characterization for `leftNeighborSet`. -/
@[simp, grind =]
theorem mem_leftNeighborSet {P Q : Type*} [Fintype P]
    {G : SimpleGraph (P ⊕ Q)} [DecidableRel G.Adj] {q : Q} {p : P} :
    p ∈ leftNeighborSet G q ↔ G.Adj (Sum.inl p) (Sum.inr q) := by
  simp [leftNeighborSet]

/-- Every left-neighborhood in `P` has cardinality at most `Fintype.card P`. -/
theorem card_leftNeighborSet_le {P Q : Type*} [Fintype P]
    (G : SimpleGraph (P ⊕ Q)) [DecidableRel G.Adj] (q : Q) :
    #(leftNeighborSet G q) ≤ Fintype.card P :=
  Finset.card_filter_le _ _

/-- For `G ≤ completeBipartiteGraph P Q`, `G.degree (Sum.inr q) = #(leftNeighborSet G q)`. -/
theorem degree_inr_eq_card_leftNeighborSet {P Q : Type*} [Fintype P] [Fintype Q]
    {G : SimpleGraph (P ⊕ Q)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph P Q) (q : Q) :
    G.degree (Sum.inr q) = #(leftNeighborSet G q) := by
  rw [← G.card_neighborFinset_eq_degree]
  have hnb : G.neighborFinset (Sum.inr q) =
      (leftNeighborSet G q).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x
    cases x with
    | inl p => simp [leftNeighborSet, SimpleGraph.adj_comm]
    | inr q' =>
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, mem_leftNeighborSet,
        Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false]
      intro hadj
      have hcomp := hG hadj
      simp at hcomp
  rw [hnb, Finset.card_map]

/-- Handshaking on the right part: summing `#(leftNeighborSet G q)` over `q : Q` equals
`#G.edgeFinset` when `G ≤ completeBipartiteGraph P Q`. -/
theorem sum_card_leftNeighborSet_eq_card_edgeFinset {P Q : Type*} [Fintype P] [Fintype Q]
    {G : SimpleGraph (P ⊕ Q)} [DecidableRel G.Adj] (hG : G ≤ completeBipartiteGraph P Q) :
    ∑ q : Q, #(leftNeighborSet G q) = #G.edgeFinset := by
  let s : Finset (P ⊕ Q) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let t : Finset (P ⊕ Q) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hb : G.IsBipartiteWith (s : Set (P ⊕ Q)) (t : Set (P ⊕ Q)) := by
    refine ⟨?_, fun u v huv ↦ ?_⟩
    · rw [Set.disjoint_left]
      rintro _ hp hq
      simp only [s, t, Finset.coe_map, Function.Embedding.coeFn_mk, Finset.coe_univ,
        Set.image_univ, Set.mem_range] at hp hq
      rcases hp with ⟨_, rfl⟩
      rcases hq with ⟨_, h⟩
      exact Sum.inl_ne_inr h.symm
    · simpa [s, t] using
        (SimpleGraph.IsBipartiteWith.completeBipartiteGraph P Q).mem_of_adj (hG huv)
  have hsum : ∑ q : Q, G.degree (Sum.inr q) = #G.edgeFinset := by
    simpa [t] using SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' hb
  simp_rw [← degree_inr_eq_card_leftNeighborSet hG]
  exact hsum

/-- The set family `{leftNeighborSet G q | q : Q}` of left-neighborhoods on ground type `P`. -/
def bipartiteSetSystem {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    (G : SimpleGraph (P ⊕ Q)) [DecidableRel G.Adj] : Finset (Finset P) :=
  Finset.univ.image (leftNeighborSet G)

/-- Definitional unfolding of `bipartiteSetSystem`. -/
theorem bipartiteSetSystem_def {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    (G : SimpleGraph (P ⊕ Q)) [DecidableRel G.Adj] :
    bipartiteSetSystem G = Finset.univ.image (leftNeighborSet G) := by
  rfl

/-- Membership characterization for `bipartiteSetSystem`. -/
@[simp, grind =]
theorem mem_bipartiteSetSystem {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    {G : SimpleGraph (P ⊕ Q)} [DecidableRel G.Adj] {A : Finset P} :
    A ∈ bipartiteSetSystem G ↔ ∃ q : Q, leftNeighborSet G q = A := by
  simp [bipartiteSetSystem]

/-- Every `leftNeighborSet G q` belongs to `bipartiteSetSystem G`. -/
theorem leftNeighborSet_mem_bipartiteSetSystem {P Q : Type*} [Fintype P] [Fintype Q]
    [DecidableEq P] (G : SimpleGraph (P ⊕ Q)) [DecidableRel G.Adj] (q : Q) :
    leftNeighborSet G q ∈ bipartiteSetSystem G :=
  mem_bipartiteSetSystem.2 ⟨q, rfl⟩

/-- When `Q` is nonempty, `bipartiteSetSystem G` is nonempty. -/
theorem bipartiteSetSystem_nonempty {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    [Nonempty Q] (G : SimpleGraph (P ⊕ Q)) [DecidableRel G.Adj] :
    (bipartiteSetSystem G).Nonempty :=
  let ⟨q⟩ := ‹Nonempty Q›
  ⟨leftNeighborSet G q, leftNeighborSet_mem_bipartiteSetSystem G q⟩

/-- The canonical `Finset`-indexed bipartite incidence graph on `↥P ⊕ ↥Q` for `R : α → β → Prop`. -/
def bipartiteIncidenceGraph {α β : Type*} (P : Finset α) (Q : Finset β)
    (R : α → β → Prop) : SimpleGraph (↥P ⊕ ↥Q) where
  Adj x y :=
    match x, y with
    | .inl p, .inr q => R p.1 q.1
    | .inr q, .inl p => R p.1 q.1
    | _, _ => False
  symm := ⟨by rintro (p | q) (p' | q') h <;> exact h⟩
  loopless := ⟨by rintro (p | q) h <;> exact h⟩

/-- Definitional unfolding of `bipartiteIncidenceGraph`. -/
theorem bipartiteIncidenceGraph_def {α β : Type*} (P : Finset α) (Q : Finset β)
    (R : α → β → Prop) :
    bipartiteIncidenceGraph P Q R = {
      Adj x y :=
        match x, y with
        | .inl p, .inr q => R p.1 q.1
        | .inr q, .inl p => R p.1 q.1
        | _, _ => False
      symm := ⟨by rintro (p | q) (p' | q') h <;> exact h⟩
      loopless := ⟨by rintro (p | q) h <;> exact h⟩
    } := by
  rfl

/-- Left-to-right adjacency in `bipartiteIncidenceGraph`. -/
@[simp, grind =]
theorem bipartiteIncidenceGraph_adj_inl_inr {α β : Type*} (P : Finset α) (Q : Finset β)
    (R : α → β → Prop) (p : ↥P) (q : ↥Q) :
    (bipartiteIncidenceGraph P Q R).Adj (Sum.inl p) (Sum.inr q) ↔ R p.1 q.1 := by
  rfl

/-- Right-to-left adjacency in `bipartiteIncidenceGraph`. -/
@[simp, grind =]
theorem bipartiteIncidenceGraph_adj_inr_inl {α β : Type*} (P : Finset α) (Q : Finset β)
    (R : α → β → Prop) (q : ↥Q) (p : ↥P) :
    (bipartiteIncidenceGraph P Q R).Adj (Sum.inr q) (Sum.inl p) ↔ R p.1 q.1 := by
  rfl

/-- Left vertices are independent in `bipartiteIncidenceGraph`. -/
@[simp]
theorem bipartiteIncidenceGraph_adj_inl_inl {α β : Type*} (P : Finset α) (Q : Finset β)
    (R : α → β → Prop) (p₁ p₂ : ↥P) :
    ¬ (bipartiteIncidenceGraph P Q R).Adj (Sum.inl p₁) (Sum.inl p₂) := by
  simp [bipartiteIncidenceGraph]

/-- Right vertices are independent in `bipartiteIncidenceGraph`. -/
@[simp]
theorem bipartiteIncidenceGraph_adj_inr_inr {α β : Type*} (P : Finset α) (Q : Finset β)
    (R : α → β → Prop) (q₁ q₂ : ↥Q) :
    ¬ (bipartiteIncidenceGraph P Q R).Adj (Sum.inr q₁) (Sum.inr q₂) := by
  simp [bipartiteIncidenceGraph]

/-- Decidability of adjacency in `bipartiteIncidenceGraph P Q R` from `[DecidableRel R]`. -/
instance instDecidableRelBipartiteIncidenceGraphAdj {α β : Type*}
    (P : Finset α) (Q : Finset β) (R : α → β → Prop) [DecidableRel R] :
    DecidableRel (bipartiteIncidenceGraph P Q R).Adj
  | .inl p, .inr q => decidable_of_iff (R p.1 q.1)
      (bipartiteIncidenceGraph_adj_inl_inr P Q R p q).symm
  | .inr q, .inl p => decidable_of_iff (R p.1 q.1)
      (bipartiteIncidenceGraph_adj_inr_inl P Q R q p).symm
  | .inl p₁, .inl p₂ => isFalse (bipartiteIncidenceGraph_adj_inl_inl P Q R p₁ p₂)
  | .inr q₁, .inr q₂ => isFalse (bipartiteIncidenceGraph_adj_inr_inr P Q R q₁ q₂)

/-- Every `bipartiteIncidenceGraph P Q R` is a subgraph of `completeBipartiteGraph ↥P ↥Q`. -/
theorem bipartiteIncidenceGraph_le_completeBipartiteGraph {α β : Type*}
    (P : Finset α) (Q : Finset β) (R : α → β → Prop) :
    bipartiteIncidenceGraph P Q R ≤ completeBipartiteGraph (↥P) (↥Q) := by
  rintro (p | q) (p' | q') h <;> simp at h ⊢

/-- Left-neighborhood of `q : ↥Q` in `bipartiteIncidenceGraph P Q R`. -/
theorem leftNeighborSet_bipartiteIncidenceGraph {α β : Type*}
    (P : Finset α) (Q : Finset β) (R : α → β → Prop) [DecidableRel R] (q : ↥Q) :
    leftNeighborSet (bipartiteIncidenceGraph P Q R) q =
      Finset.univ.filter fun p : ↥P ↦ R p.1 q.1 := by
  ext p
  simp

/-- Mapping `leftNeighborSet (bipartiteIncidenceGraph P Q R) q` along `Subtype.val` recovers
`P.filter (R · q.1)`. -/
theorem map_val_leftNeighborSet_bipartiteIncidenceGraph {α β : Type*}
    (P : Finset α) (Q : Finset β) (R : α → β → Prop) [DecidableRel R] (q : ↥Q) :
    (leftNeighborSet (bipartiteIncidenceGraph P Q R) q).map
        ⟨Subtype.val, Subtype.val_injective⟩ =
      P.filter fun p ↦ R p q.1 := by
  ext a
  simp only [Finset.mem_map, mem_leftNeighborSet, bipartiteIncidenceGraph_adj_inl_inr,
    Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_filter]
  exact ⟨fun ⟨b, hb, hr, hba⟩ ↦ ⟨hba ▸ hb, hba ▸ hr⟩, fun ⟨ha, hr⟩ ↦ ⟨a, ha, hr, rfl⟩⟩

/-- Cardinality of `leftNeighborSet (bipartiteIncidenceGraph P Q R) q` via `P.filter`. -/
theorem card_leftNeighborSet_bipartiteIncidenceGraph {α β : Type*}
    (P : Finset α) (Q : Finset β) (R : α → β → Prop) [DecidableRel R] (q : ↥Q) :
    #(leftNeighborSet (bipartiteIncidenceGraph P Q R) q) = #(P.filter fun p ↦ R p q.1) := by
  rw [← map_val_leftNeighborSet_bipartiteIncidenceGraph, Finset.card_map]

/-- Edge-count formula for `bipartiteIncidenceGraph P Q R` over `q : ↥Q`. -/
theorem card_edgeFinset_bipartiteIncidenceGraph {α β : Type*}
    (P : Finset α) (Q : Finset β) (R : α → β → Prop) [DecidableRel R] :
    #(bipartiteIncidenceGraph P Q R).edgeFinset =
      ∑ q : ↥Q, #(leftNeighborSet (bipartiteIncidenceGraph P Q R) q) :=
  (sum_card_leftNeighborSet_eq_card_edgeFinset
    (bipartiteIncidenceGraph_le_completeBipartiteGraph P Q R)).symm

/-- Edge-count formula for `bipartiteIncidenceGraph P Q R` as a `Finset` sum over `q ∈ Q`. -/
theorem card_edgeFinset_bipartiteIncidenceGraph_eq_sum_filter {α β : Type*}
    (P : Finset α) (Q : Finset β) (R : α → β → Prop) [DecidableRel R] :
    #(bipartiteIncidenceGraph P Q R).edgeFinset =
      ∑ q ∈ Q, #(P.filter fun p ↦ R p q) := by
  rw [card_edgeFinset_bipartiteIncidenceGraph]
  simp_rw [card_leftNeighborSet_bipartiteIncidenceGraph]
  exact Finset.sum_coe_sort Q fun q ↦ #(P.filter fun p ↦ R p q)

private lemma exists_parts_of_isCompleteBetween {P Q : Type*} {G : SimpleGraph (P ⊕ Q)}
    (hG : G ≤ completeBipartiteGraph P Q) {L R : Finset (P ⊕ Q)}
    (hL : L.Nonempty) (hR : R.Nonempty) (hcomp : G.IsCompleteBetween L R) :
    (∀ x ∈ L, ∃ p : P, x = Sum.inl p) ∧ (∀ y ∈ R, ∃ q : Q, y = Sum.inr q) ∨
      (∀ x ∈ L, ∃ q : Q, x = Sum.inr q) ∧ (∀ y ∈ R, ∃ p : P, y = Sum.inl p) := by
  obtain ⟨x₀, hx₀⟩ := hL
  obtain ⟨y₀, hy₀⟩ := hR
  cases hx₀' : x₀ with
  | inl p₀ =>
    left
    have hR_inr : ∀ y ∈ R, ∃ q : Q, y = Sum.inr q := fun y hy ↦ by
      have hadj := hG (hcomp hx₀ hy)
      rw [hx₀'] at hadj
      cases y with
      | inl _ => simp at hadj
      | inr q => exact ⟨q, rfl⟩
    obtain ⟨q₀, hq₀⟩ := hR_inr y₀ hy₀
    refine ⟨fun x hx ↦ ?_, hR_inr⟩
    have hadj := hG (hcomp hx hy₀)
    rw [hq₀] at hadj
    cases x with
    | inl p => exact ⟨p, rfl⟩
    | inr _ => simp at hadj
  | inr q₀ =>
    right
    have hR_inl : ∀ y ∈ R, ∃ p : P, y = Sum.inl p := fun y hy ↦ by
      have hadj := hG (hcomp hx₀ hy)
      rw [hx₀'] at hadj
      cases y with
      | inl p => exact ⟨p, rfl⟩
      | inr _ => simp at hadj
    obtain ⟨p₀, hp₀⟩ := hR_inl y₀ hy₀
    refine ⟨fun x hx ↦ ?_, hR_inl⟩
    have hadj := hG (hcomp hx hy₀)
    rw [hp₀] at hadj
    cases x with
    | inl _ => simp at hadj
    | inr q => exact ⟨q, rfl⟩

/-- Pairwise neighborhood-intersection criterion for $K_{t, t}$-freeness (`2 ≤ t`): if any two
distinct right vertices share fewer than `t` left neighbors, then `G` is $K_{t, t}$-free. -/
theorem free_completeBipartiteGraph_of_card_inter_lt {P Q : Type*} [Fintype P] [DecidableEq P]
    {G : SimpleGraph (P ⊕ Q)} [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t)
    (hG : G ≤ completeBipartiteGraph P Q)
    (hinter : ∀ q₁ q₂ : Q, q₁ ≠ q₂ → #(leftNeighborSet G q₁ ∩ leftNeighborSet G q₂) < t) :
    (completeBipartiteGraph (Fin t) (Fin t)).Free G := by
  classical
  intro hcont
  rw [SimpleGraph.completeBipartiteGraph_isContained_iff] at hcont
  rcases hcont with ⟨L, R, hLcard, hRcard, hcomp⟩
  simp only [Fintype.card_fin] at hLcard hRcard
  have extract (U V : Finset (P ⊕ Q)) (hUcard : #U = t) (hVcard : #V = t)
      (hUV : ∀ x ∈ U, ∀ y ∈ V, G.Adj x y)
      (hU : ∀ x ∈ U, ∃ p : P, x = Sum.inl p) (hV : ∀ y ∈ V, ∃ q : Q, y = Sum.inr q) : False := by
    obtain ⟨y₁, hy₁, y₂, hy₂, hyne⟩ := Finset.one_lt_card.mp (by omega : 1 < #V)
    obtain ⟨q₁, rfl⟩ := hV y₁ hy₁
    obtain ⟨q₂, rfl⟩ := hV y₂ hy₂
    have hqne : q₁ ≠ q₂ := fun h ↦ hyne (congrArg Sum.inr h)
    let U' : Finset P := Finset.univ.filter fun p : P ↦ Sum.inl p ∈ U
    have hU'map : U'.map ⟨Sum.inl, Sum.inl_injective⟩ = U := by
      ext x
      cases x with
      | inl p => simp [U']
      | inr q =>
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
          exists_false, false_iff]
        exact fun hx ↦ let ⟨_, hp⟩ := hU (Sum.inr q) hx; Sum.inl_ne_inr hp.symm
    have hU'card : #U' = t := by
      rw [← Finset.card_map ⟨Sum.inl, Sum.inl_injective⟩, hU'map, hUcard]
    have hsub : U' ⊆ leftNeighborSet G q₁ ∩ leftNeighborSet G q₂ := fun p hp ↦
      let hpU := (Finset.mem_filter.mp hp).2
      Finset.mem_inter.mpr
        ⟨mem_leftNeighborSet.mpr (hUV _ hpU _ hy₁), mem_leftNeighborSet.mpr (hUV _ hpU _ hy₂)⟩
    exact (hinter q₁ q₂ hqne).not_ge (hU'card ▸ Finset.card_le_card hsub)
  rcases exists_parts_of_isCompleteBetween hG (Finset.card_pos.mp (by omega))
      (Finset.card_pos.mp (by omega)) hcomp with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · exact extract L R hLcard hRcard (fun _ hx _ hy ↦ hcomp hx hy) hL hR
  · exact extract R L hRcard hLcard (fun _ hx _ hy ↦ (hcomp hy hx).symm) hR hL

/-- Pairwise incidence-intersection criterion for $K_{t, t}$-freeness (`2 ≤ t`) of
`bipartiteIncidenceGraph P Q R`. -/
theorem free_completeBipartiteGraph_bipartiteIncidenceGraph_of_filter_lt {α β : Type*}
    (P : Finset α) (Q : Finset β) (R : α → β → Prop) [DecidableRel R] {t : ℕ} (ht : 2 ≤ t)
    (hinter : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → #(P.filter fun p ↦ R p q₁ ∧ R p q₂) < t) :
    (completeBipartiteGraph (Fin t) (Fin t)).Free (bipartiteIncidenceGraph P Q R) := by
  classical
  refine free_completeBipartiteGraph_of_card_inter_lt ht
    (bipartiteIncidenceGraph_le_completeBipartiteGraph P Q R) fun q₁ q₂ hqne ↦ ?_
  have hmap :
      (leftNeighborSet (bipartiteIncidenceGraph P Q R) q₁ ∩
          leftNeighborSet (bipartiteIncidenceGraph P Q R) q₂).map
        ⟨Subtype.val, Subtype.val_injective⟩ =
      P.filter fun p ↦ R p q₁.1 ∧ R p q₂.1 := by
    ext a
    simp only [Finset.mem_map, Finset.mem_inter, mem_leftNeighborSet,
      bipartiteIncidenceGraph_adj_inl_inr, Function.Embedding.coeFn_mk, Subtype.exists,
      Finset.mem_filter]
    exact ⟨fun ⟨b, hb, ⟨h1, h2⟩, hba⟩ ↦ ⟨hba ▸ hb, hba ▸ h1, hba ▸ h2⟩,
      fun ⟨ha, h1, h2⟩ ↦ ⟨a, ha, ⟨h1, h2⟩, rfl⟩⟩
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap]
  exact hinter q₁.1 q₁.2 q₂.1 q₂.2 (Subtype.coe_ne_coe.mpr hqne)

end BipartiteNeighborhoods

/-! ### 2. Primal Shatter Function and Sauer–Shelah Bounds -/

section PrimalShatter

/-- The primal shatter function `π_𝒜(z)` of `𝒜` over ground set `P`: the maximum of
`#(𝒜.trace P')` over all subsets `P' ⊆ P` with `#P' = z`. -/
def primalShatter {α : Type*} [DecidableEq α]
    (P : Finset α) (𝒜 : Finset (Finset α)) (z : ℕ) : ℕ :=
  (P.powersetCard z).sup fun P' ↦ #(𝒜.trace P')

/-- Definitional unfolding of `primalShatter`. -/
theorem primalShatter_def {α : Type*} [DecidableEq α]
    (P : Finset α) (𝒜 : Finset (Finset α)) (z : ℕ) :
    primalShatter P 𝒜 z = (P.powersetCard z).sup fun P' ↦ #(𝒜.trace P') := by
  rfl

/-- Every subset `P' ⊆ P` has trace cardinality bounded by `primalShatter P 𝒜 #P'`. -/
theorem card_trace_le_primalShatter {α : Type*} [DecidableEq α]
    {P P' : Finset α} {𝒜 : Finset (Finset α)} (hP' : P' ⊆ P) :
    #(𝒜.trace P') ≤ primalShatter P 𝒜 #P' :=
  Finset.le_sup (f := fun S ↦ #(𝒜.trace S)) (Finset.mem_powersetCard.mpr ⟨hP', rfl⟩)

/-- Monotonicity of `primalShatter` with respect to set-family inclusion. -/
theorem primalShatter_mono_family {α : Type*} [DecidableEq α]
    (P : Finset α) {𝒜 ℬ : Finset (Finset α)} (h : 𝒜 ⊆ ℬ) (z : ℕ) :
    primalShatter P 𝒜 z ≤ primalShatter P ℬ z :=
  Finset.sup_mono_fun fun P' _ ↦ Finset.card_le_card (Finset.trace_mono_left h P')

/-- Monotonicity of `primalShatter` with respect to ground-set inclusion. -/
theorem primalShatter_mono_ground {α : Type*} [DecidableEq α]
    {P₁ P₂ : Finset α} (h : P₁ ⊆ P₂) (𝒜 : Finset (Finset α)) (z : ℕ) :
    primalShatter P₁ 𝒜 z ≤ primalShatter P₂ 𝒜 z :=
  Finset.sup_mono (Finset.powersetCard_mono h)

/-- When `𝒜` is nonempty and `z ≤ #P`, `1 ≤ primalShatter P 𝒜 z`. -/
theorem one_le_primalShatter {α : Type*} [DecidableEq α]
    {P : Finset α} {𝒜 : Finset (Finset α)} {z : ℕ} (h𝒜 : 𝒜.Nonempty) (hz : z ≤ #P) :
    1 ≤ primalShatter P 𝒜 z := by
  obtain ⟨P', hP'sub, hP'card⟩ := Finset.exists_subset_card_eq hz
  have h1 : 1 ≤ #(𝒜.trace P') :=
    Nat.succ_le_of_lt (Finset.card_pos.mpr (Finset.trace_nonempty_iff.mpr h𝒜))
  exact h1.trans (hP'card ▸ card_trace_le_primalShatter hP'sub)

/-- Relating `primalShatter` of `bipartiteSetSystem (bipartiteIncidenceGraph P Q R)` on `↥P`
directly to the ambient set family `Q.image (fun q ↦ P.filter (R · q))` on `P`. -/
theorem primalShatter_bipartiteIncidenceGraph_eq {α β : Type*} [DecidableEq α]
    (P : Finset α) (Q : Finset β) (R : α → β → Prop) [DecidableRel R] (z : ℕ) :
    primalShatter Finset.univ (bipartiteSetSystem (bipartiteIncidenceGraph P Q R)) z =
      primalShatter P (Q.image fun q ↦ P.filter fun p ↦ R p q) z := by
  let emb : ↥P ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  let 𝒜₀ : Finset (Finset ↥P) := bipartiteSetSystem (bipartiteIncidenceGraph P Q R)
  let 𝒜₁ : Finset (Finset α) := Q.image fun q ↦ P.filter fun p ↦ R p q
  have htrace_card : ∀ P' : Finset ↥P, #(𝒜₀.trace P') = #(𝒜₁.trace (P'.map emb)) := fun P' ↦ by
    have himg : (𝒜₀.trace P').image (Finset.map emb) = 𝒜₁.trace (P'.map emb) := by
      ext T
      simp only [Finset.mem_image, Finset.mem_trace, 𝒜₀, 𝒜₁, mem_bipartiteSetSystem]
      constructor
      · rintro ⟨_, ⟨_, ⟨q, rfl⟩, rfl⟩, rfl⟩
        refine ⟨P.filter fun p ↦ R p q.1, ⟨q.1, q.2, rfl⟩, ?_⟩
        ext a
        simp only [emb, Finset.mem_map, Finset.mem_inter, mem_leftNeighborSet,
          bipartiteIncidenceGraph_adj_inl_inr, Function.Embedding.coeFn_mk, Subtype.exists,
          Finset.mem_filter]
        grind
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        refine ⟨P' ∩ leftNeighborSet (bipartiteIncidenceGraph P Q R) ⟨q, hq⟩,
          ⟨leftNeighborSet (bipartiteIncidenceGraph P Q R) ⟨q, hq⟩, ⟨⟨q, hq⟩, rfl⟩, rfl⟩, ?_⟩
        ext a
        simp only [emb, Finset.mem_map, Finset.mem_inter, mem_leftNeighborSet,
          bipartiteIncidenceGraph_adj_inl_inr, Function.Embedding.coeFn_mk, Subtype.exists,
          Finset.mem_filter]
        grind
    rw [← himg, Finset.card_image_of_injective _ (Finset.map_injective emb)]
  apply le_antisymm
  · refine Finset.sup_le fun P' hP' ↦ ?_
    have hsub : P'.map emb ⊆ P := fun a ha ↦ by
      rcases Finset.mem_map.mp ha with ⟨p, _, rfl⟩
      exact p.2
    rw [htrace_card P']
    simpa [(Finset.mem_powersetCard.mp hP').2] using card_trace_le_primalShatter hsub
  · refine Finset.sup_le fun X hX ↦ ?_
    rcases Finset.mem_powersetCard.mp hX with ⟨hXP, hXcard⟩
    let P' : Finset ↥P := Finset.univ.filter fun p : ↥P ↦ p.1 ∈ X
    have hmap : P'.map emb = X := by
      ext a
      simp only [P', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
        Function.Embedding.coeFn_mk, Subtype.exists]
      exact ⟨fun ⟨_, _, h1, h2⟩ ↦ h2 ▸ h1, fun ha ↦ ⟨a, hXP ha, ha, rfl⟩⟩
    have hP'card : #P' = z := by rw [← Finset.card_map emb, hmap, hXcard]
    rw [← hmap, ← htrace_card P']
    exact hP'card ▸ card_trace_le_primalShatter (Finset.subset_univ P')

/-- **Sauer–Shelah lemma for the primal shatter function**:
`primalShatter P 𝒜 z ≤ ∑ i ∈ Finset.Iic 𝒜.vcDim, z.choose i`. -/
theorem primalShatter_le_sum_vcDim {α : Type*} [DecidableEq α]
    (P : Finset α) (𝒜 : Finset (Finset α)) (z : ℕ) :
    primalShatter P 𝒜 z ≤ ∑ i ∈ Finset.Iic 𝒜.vcDim, z.choose i :=
  Finset.sup_le fun P' hP' ↦
    (Finset.mem_powersetCard.mp hP').2 ▸ Finset.card_trace_le_sum_vcDim 𝒜 P'

/-- Sauer–Shelah bound for `primalShatter` under `𝒜.vcDim ≤ d₀`. -/
theorem primalShatter_le_sum_of_vcDim_le {α : Type*} [DecidableEq α]
    (P : Finset α) (𝒜 : Finset (Finset α)) {d₀ : ℕ} (hd₀ : 𝒜.vcDim ≤ d₀) (z : ℕ) :
    primalShatter P 𝒜 z ≤ ∑ i ∈ Finset.Iic d₀, z.choose i :=
  Finset.sup_le fun P' hP' ↦
    (Finset.mem_powersetCard.mp hP').2 ▸ Finset.card_trace_le_sum_of_vcDim_le hd₀ P'

/-- Polynomial consequence of Sauer–Shelah: if `𝒜.vcDim ≤ d₀` and `1 ≤ z`, then
`primalShatter P 𝒜 z ≤ (d₀ + 1) * z ^ d₀`. -/
theorem primalShatter_le_mul_pow_of_vcDim_le {α : Type*} [DecidableEq α]
    (P : Finset α) (𝒜 : Finset (Finset α)) {d₀ z : ℕ} (hd₀ : 𝒜.vcDim ≤ d₀) (hz : 1 ≤ z) :
    primalShatter P 𝒜 z ≤ (d₀ + 1) * z ^ d₀ := by
  have hterm : ∀ i ∈ Finset.Iic d₀, z.choose i ≤ z ^ d₀ := fun i hi ↦
    calc
      z.choose i ≤ i.factorial * z.choose i := Nat.le_mul_of_pos_left _ (Nat.factorial_pos i)
      _ = z.descFactorial i := (Nat.descFactorial_eq_factorial_mul_choose z i).symm
      _ ≤ z ^ i := Nat.descFactorial_le_pow z i
      _ ≤ z ^ d₀ := Nat.pow_le_pow_right hz (Finset.mem_Iic.mp hi)
  calc
    primalShatter P 𝒜 z ≤ ∑ i ∈ Finset.Iic d₀, z.choose i :=
      primalShatter_le_sum_of_vcDim_le P 𝒜 hd₀ z
    _ ≤ ∑ _i ∈ Finset.Iic d₀, z ^ d₀ := Finset.sum_le_sum hterm
    _ = (d₀ + 1) * z ^ d₀ := by rw [Finset.sum_const, Nat.card_Iic, smul_eq_mul]

end PrimalShatter

/-! ### 3. Elementary Finite-Sum Bernoulli Sampling Moments and Tail Bounds -/

section BernoulliSampling

private def bernoulliWeight {α : Type*} (ρ : ℝ) (U P' : Finset α) : ℝ :=
  ρ ^ #P' * (1 - ρ) ^ (#U - #P')

private lemma bernoulliWeight_nonneg {α : Type*} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (U P' : Finset α) : 0 ≤ bernoulliWeight ρ U P' := by
  have : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  unfold bernoulliWeight
  positivity

private lemma sum_powerset_insert_eq {α : Type*} [DecidableEq α] {U : Finset α} {x : α}
    (hx : x ∉ U) (f : Finset α → ℝ) :
    ∑ P' ∈ (insert x U).powerset, f P' =
      (∑ P' ∈ U.powerset, f P') + ∑ P' ∈ U.powerset, f (insert x P') := by
  have hdisj : Disjoint U.powerset (U.powerset.image (insert x)) :=
    Finset.disjoint_left.mpr fun P' hP' hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨Q', _, rfl⟩
      exact Finset.notMem_of_mem_powerset_of_notMem hP' hx (Finset.mem_insert_self x Q')
  have hinj : Set.InjOn (insert x) (U.powerset : Set (Finset α)) := fun P₁ hP₁ P₂ hP₂ h ↦ by
    have hx₁ : x ∉ P₁ := Finset.notMem_of_mem_powerset_of_notMem hP₁ hx
    have hx₂ : x ∉ P₂ := Finset.notMem_of_mem_powerset_of_notMem hP₂ hx
    simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using congrArg (Finset.erase · x) h
  rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]

private lemma bernoulliWeight_insert_of_notMem {α : Type*} [DecidableEq α] (ρ : ℝ)
    {U P' : Finset α} {x : α} (hx : x ∉ U) (hP' : P' ∈ U.powerset) :
    bernoulliWeight ρ (insert x U) P' = (1 - ρ) * bernoulliWeight ρ U P' ∧
      bernoulliWeight ρ (insert x U) (insert x P') = ρ * bernoulliWeight ρ U P' := by
  have hsub : P' ⊆ U := Finset.mem_powerset.mp hP'
  have hxP' : x ∉ P' := fun h ↦ hx (hsub h)
  have hle : #P' ≤ #U := Finset.card_le_card hsub
  have hsub1 : #(insert x U) - #P' = (#U - #P') + 1 := by
    rw [Finset.card_insert_of_notMem hx]; omega
  have hsub2 : #(insert x U) - #(insert x P') = #U - #P' := by
    rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hxP']; omega
  exact ⟨by unfold bernoulliWeight; rw [hsub1, pow_succ]; ring,
    by unfold bernoulliWeight; rw [hsub2, Finset.card_insert_of_notMem hxP', pow_succ]; ring⟩

private lemma sum_bernoulliWeight_eq_one {α : Type*} (ρ : ℝ) (U : Finset α) :
    ∑ P' ∈ U.powerset, bernoulliWeight ρ U P' = 1 := by
  classical
  induction U using Finset.induction with
  | empty => simp [bernoulliWeight]
  | insert x V hx ih =>
    rw [sum_powerset_insert_eq hx]
    have h1 : ∑ P' ∈ V.powerset, bernoulliWeight ρ (insert x V) P' =
        (1 - ρ) * ∑ P' ∈ V.powerset, bernoulliWeight ρ V P' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P' hP' ↦ (bernoulliWeight_insert_of_notMem ρ hx hP').1
    have h2 : ∑ P' ∈ V.powerset, bernoulliWeight ρ (insert x V) (insert x P') =
        ρ * ∑ P' ∈ V.powerset, bernoulliWeight ρ V P' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P' hP' ↦ (bernoulliWeight_insert_of_notMem ρ hx hP').2
    rw [h1, h2, ih]
    ring

private def bernoulliDelta {α : Type*} [DecidableEq α] (ρ : ℝ) (x : α) (P' : Finset α) : ℝ :=
  (if x ∈ P' then (1 : ℝ) else 0) - ρ

private lemma card_inter_sub_eq_sum_bernoulliDelta {α : Type*} [DecidableEq α] (ρ : ℝ)
    (S P' : Finset α) :
    (#(S ∩ P') : ℝ) - ρ * (#S : ℝ) = ∑ x ∈ S, bernoulliDelta ρ x P' := by
  have hcard : (#(S ∩ P') : ℝ) = ∑ x ∈ S, (if x ∈ P' then (1 : ℝ) else 0) := by
    have hfilt : S ∩ P' = S.filter (· ∈ P') := by ext x; simp
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  rw [hcard]
  simp only [bernoulliDelta, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma sum_bernoulliWeight_mul_delta {α : Type*} [DecidableEq α] (ρ : ℝ)
    {U : Finset α} {x : α} (hxU : x ∈ U) :
    ∑ P' ∈ U.powerset, bernoulliWeight ρ U P' * bernoulliDelta ρ x P' = 0 := by
  let V := U.erase x
  have hxV : x ∉ V := Finset.notMem_erase x U
  rw [← Finset.insert_erase hxU, sum_powerset_insert_eq hxV, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun P' hP' ↦ ?_
  have hxP' : x ∉ P' := Finset.notMem_of_mem_powerset_of_notMem hP' hxV
  obtain ⟨hw1, hw2⟩ := bernoulliWeight_insert_of_notMem ρ hxV hP'
  rw [hw1, hw2]
  simp only [bernoulliDelta, hxP', ↓reduceIte, Finset.mem_insert_self]
  ring

private lemma sum_bernoulliWeight_mul_card_inter {α : Type*} [DecidableEq α] (ρ : ℝ)
    {U S : Finset α} (hSU : S ⊆ U) :
    ∑ P' ∈ U.powerset, bernoulliWeight ρ U P' * (#(S ∩ P') : ℝ) = ρ * (#S : ℝ) := by
  have hdiff : ∑ P' ∈ U.powerset,
      bernoulliWeight ρ U P' * ((#(S ∩ P') : ℝ) - ρ * (#S : ℝ)) = 0 := by
    simp_rw [card_inter_sub_eq_sum_bernoulliDelta, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun x hxS ↦ sum_bernoulliWeight_mul_delta ρ (hSU hxS)
  have hexpand : ∑ P' ∈ U.powerset,
      bernoulliWeight ρ U P' * ((#(S ∩ P') : ℝ) - ρ * (#S : ℝ)) =
      (∑ P' ∈ U.powerset, bernoulliWeight ρ U P' * (#(S ∩ P') : ℝ)) -
        ρ * (#S : ℝ) * ∑ P' ∈ U.powerset, bernoulliWeight ρ U P' := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  rwa [hexpand, sum_bernoulliWeight_eq_one, mul_one, sub_eq_zero] at hdiff

private lemma sum_bernoulliWeight_mul_delta_sq {α : Type*} [DecidableEq α] (ρ : ℝ)
    {U : Finset α} {x : α} (hxU : x ∈ U) :
    ∑ P' ∈ U.powerset, bernoulliWeight ρ U P' * (bernoulliDelta ρ x P') ^ 2 = ρ * (1 - ρ) := by
  let V := U.erase x
  have hxV : x ∉ V := Finset.notMem_erase x U
  rw [← Finset.insert_erase hxU, sum_powerset_insert_eq hxV, ← Finset.sum_add_distrib]
  have hcongr : ∀ P' ∈ V.powerset,
      bernoulliWeight ρ (insert x V) P' * (bernoulliDelta ρ x P') ^ 2 +
        bernoulliWeight ρ (insert x V) (insert x P') * (bernoulliDelta ρ x (insert x P')) ^ 2 =
      ρ * (1 - ρ) * bernoulliWeight ρ V P' := fun P' hP' ↦ by
    have hxP' : x ∉ P' := Finset.notMem_of_mem_powerset_of_notMem hP' hxV
    obtain ⟨hw1, hw2⟩ := bernoulliWeight_insert_of_notMem ρ hxV hP'
    rw [hw1, hw2]
    simp only [bernoulliDelta, hxP', ↓reduceIte, Finset.mem_insert_self]
    ring
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, sum_bernoulliWeight_eq_one, mul_one]

private lemma sum_bernoulliWeight_mul_delta_mul_of_ne {α : Type*} [DecidableEq α] (ρ : ℝ)
    {U : Finset α} {x y : α} (hxU : x ∈ U) (hxy : x ≠ y) :
    ∑ P' ∈ U.powerset,
      bernoulliWeight ρ U P' * (bernoulliDelta ρ x P' * bernoulliDelta ρ y P') = 0 := by
  let V := U.erase x
  have hxV : x ∉ V := Finset.notMem_erase x U
  rw [← Finset.insert_erase hxU, sum_powerset_insert_eq hxV, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun P' hP' ↦ ?_
  have hxP' : x ∉ P' := Finset.notMem_of_mem_powerset_of_notMem hP' hxV
  have hy_ins : bernoulliDelta ρ y (insert x P') = bernoulliDelta ρ y P' := by
    simp [bernoulliDelta, hxy.symm]
  obtain ⟨hw1, hw2⟩ := bernoulliWeight_insert_of_notMem ρ hxV hP'
  rw [hw1, hw2, hy_ins]
  simp only [bernoulliDelta, hxP', ↓reduceIte, Finset.mem_insert_self]
  ring

private lemma sum_bernoulliWeight_mul_sq_sub {α : Type*} [DecidableEq α] (ρ : ℝ)
    {U S : Finset α} (hSU : S ⊆ U) :
    ∑ P' ∈ U.powerset, bernoulliWeight ρ U P' * ((#(S ∩ P') : ℝ) - ρ * (#S : ℝ)) ^ 2 =
      ρ * (1 - ρ) * (#S : ℝ) := by
  have hsq : ∀ P' : Finset α,
      ((#(S ∩ P') : ℝ) - ρ * (#S : ℝ)) ^ 2 =
        ∑ x ∈ S, ∑ y ∈ S, bernoulliDelta ρ x P' * bernoulliDelta ρ y P' := fun P' ↦ by
    rw [card_inter_sub_eq_sum_bernoulliDelta, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
  simp_rw [hsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ x ∈ S,
      ∑ P' ∈ U.powerset, ∑ y ∈ S,
          bernoulliWeight ρ U P' * (bernoulliDelta ρ x P' * bernoulliDelta ρ y P') =
        ρ * (1 - ρ) := fun x hxS ↦ by
    rw [Finset.sum_comm]
    have hyterm : ∀ y ∈ S,
        ∑ P' ∈ U.powerset,
            bernoulliWeight ρ U P' * (bernoulliDelta ρ x P' * bernoulliDelta ρ y P') =
          if y = x then ρ * (1 - ρ) else 0 := fun y _ ↦ by
      split_ifs with hyx
      · subst hyx
        simp_rw [← sq]
        simpa using sum_bernoulliWeight_mul_delta_sq ρ (hSU hxS)
      · exact sum_bernoulliWeight_mul_delta_mul_of_ne ρ (hSU hxS) (Ne.symm hyx)
    rw [Finset.sum_congr rfl hyterm]
    simp [hxS]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma bernoulli_chebyshev_lower {α : Type*} [DecidableEq α] {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {U S : Finset α} (hSU : S ⊆ U) {t : ℕ} (ht : 1 ≤ t)
    (hmean : 4 * (t : ℝ) ≤ ρ * (#S : ℝ)) :
    (5 / 9 : ℝ) ≤
      ∑ P' ∈ U.powerset.filter (fun P' ↦ t ≤ #(S ∩ P')), bernoulliWeight ρ U P' := by
  set μ : ℝ := ρ * (#S : ℝ)
  have ht_pos : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have hμ4 : 4 ≤ μ := by linarith
  let bad := U.powerset.filter fun P' ↦ ¬ t ≤ #(S ∩ P')
  let good := U.powerset.filter fun P' ↦ t ≤ #(S ∩ P')
  have hbad_pt : ∀ P' ∈ bad,
      (9 / 16 : ℝ) * μ ^ 2 * bernoulliWeight ρ U P' ≤
        bernoulliWeight ρ U P' * ((#(S ∩ P') : ℝ) - μ) ^ 2 := fun P' hP' ↦ by
    have hle_t : (#(S ∩ P') : ℝ) ≤ (t : ℝ) :=
      Nat.cast_le.mpr (not_le.mp (Finset.mem_filter.mp hP').2).le
    have hsq : (9 / 16 : ℝ) * μ ^ 2 ≤ ((#(S ∩ P') : ℝ) - μ) ^ 2 := by nlinarith
    have hw := bernoulliWeight_nonneg hρ0.le hρ1 U P'
    nlinarith
  have hbad_sum : (9 / 16 : ℝ) * μ ^ 2 * (∑ P' ∈ bad, bernoulliWeight ρ U P') ≤ μ :=
    calc
      (9 / 16 : ℝ) * μ ^ 2 * (∑ P' ∈ bad, bernoulliWeight ρ U P')
        = ∑ P' ∈ bad, (9 / 16 : ℝ) * μ ^ 2 * bernoulliWeight ρ U P' := Finset.mul_sum ..
      _ ≤ ∑ P' ∈ bad, bernoulliWeight ρ U P' * ((#(S ∩ P') : ℝ) - μ) ^ 2 :=
          Finset.sum_le_sum hbad_pt
      _ ≤ ∑ P' ∈ U.powerset, bernoulliWeight ρ U P' * ((#(S ∩ P') : ℝ) - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P' _ _ ↦
            mul_nonneg (bernoulliWeight_nonneg hρ0.le hρ1 U P') (sq_nonneg _)
      _ = ρ * (1 - ρ) * (#S : ℝ) := sum_bernoulliWeight_mul_sq_sub ρ hSU
      _ = μ * (1 - ρ) := by ring
      _ ≤ μ := by nlinarith
  have hbad_nonneg : 0 ≤ ∑ P' ∈ bad, bernoulliWeight ρ U P' :=
    Finset.sum_nonneg fun P' _ ↦ bernoulliWeight_nonneg hρ0.le hρ1 U P'
  have h1 : (9 / 16 : ℝ) * μ * (∑ P' ∈ bad, bernoulliWeight ρ U P') ≤ 1 := by nlinarith
  have h2 : (9 / 4 : ℝ) * (∑ P' ∈ bad, bernoulliWeight ρ U P') ≤
      (9 / 16 : ℝ) * μ * (∑ P' ∈ bad, bernoulliWeight ρ U P') := by nlinarith
  have hpart : (∑ P' ∈ good, bernoulliWeight ρ U P') +
      (∑ P' ∈ bad, bernoulliWeight ρ U P') = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, sum_bernoulliWeight_eq_one]
  linarith

private lemma bernoulli_markov_upper {α : Type*} {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {U : Finset α} (hU : U.Nonempty) :
    ∑ P' ∈ U.powerset.filter (fun P' ↦ ¬ (#P' : ℝ) ≤ 4 * ρ * (#U : ℝ)),
      bernoulliWeight ρ U P' ≤ 1 / 4 := by
  classical
  let big := U.powerset.filter fun P' ↦ ¬ (#P' : ℝ) ≤ 4 * ρ * (#U : ℝ)
  have hρU : 0 < ρ * (#U : ℝ) := mul_pos hρ0 (Nat.cast_pos.mpr (Finset.card_pos.mpr hU))
  have hbig_sum : 4 * (ρ * (#U : ℝ)) * (∑ P' ∈ big, bernoulliWeight ρ U P') ≤ ρ * (#U : ℝ) :=
    calc
      4 * (ρ * (#U : ℝ)) * (∑ P' ∈ big, bernoulliWeight ρ U P')
        = ∑ P' ∈ big, 4 * ρ * (#U : ℝ) * bernoulliWeight ρ U P' := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ P' ∈ big, bernoulliWeight ρ U P' * (#P' : ℝ) :=
          Finset.sum_le_sum fun P' hP' ↦ by
            have hgt := not_le.mp (Finset.mem_filter.mp hP').2
            have hw := bernoulliWeight_nonneg hρ0.le hρ1 U P'
            nlinarith
      _ ≤ ∑ P' ∈ U.powerset, bernoulliWeight ρ U P' * (#P' : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P' _ _ ↦
            mul_nonneg (bernoulliWeight_nonneg hρ0.le hρ1 U P') (Nat.cast_nonneg _)
      _ = ∑ P' ∈ U.powerset, bernoulliWeight ρ U P' * (#(U ∩ P') : ℝ) :=
          Finset.sum_congr rfl fun P' hP' ↦ by
            rw [Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hP')]
      _ = ρ * (#U : ℝ) := sum_bernoulliWeight_mul_card_inter ρ Finset.Subset.rfl
  nlinarith

private lemma exists_subset_bernoulli_good {P : Type*} [Fintype P] [DecidableEq P]
    (hP : 1 ≤ Fintype.card P) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {t : ℕ} (ht : 1 ≤ t) {I₀ : Finset ℕ} (hI₀ : I₀.Nonempty) (S : ℕ → Finset P)
    (hmean : ∀ i ∈ I₀, 4 * (t : ℝ) ≤ ρ * (#(S i) : ℝ)) :
    ∃ P' : Finset P,
      (#P' : ℝ) ≤ 4 * ρ * (Fintype.card P : ℝ) ∧
      (#I₀ : ℝ) / 4 < (#(I₀.filter fun i ↦ t ≤ #(S i ∩ P')) : ℝ) := by
  let U : Finset P := Finset.univ
  have hUcard : #U = Fintype.card P := Finset.card_univ
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  let Y : Finset P → ℕ := fun P' ↦ #(I₀.filter fun i ↦ t ≤ #(S i ∩ P'))
  let small := U.powerset.filter fun P' ↦ (#P' : ℝ) ≤ 4 * ρ * (#U : ℝ)
  let big := U.powerset.filter fun P' ↦ ¬ (#P' : ℝ) ≤ 4 * ρ * (#U : ℝ)
  have hY_eq : ∀ P' : Finset P,
      (Y P' : ℝ) = ∑ i ∈ I₀, (if t ≤ #(S i ∩ P') then (1 : ℝ) else 0) := fun P' ↦ by
    dsimp [Y]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    split_ifs <;> simp
  have htotal : (5 / 9 : ℝ) * (#I₀ : ℝ) ≤
      ∑ P' ∈ U.powerset, bernoulliWeight ρ U P' * (Y P' : ℝ) := by
    simp_rw [hY_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hi_bound : ∀ i ∈ I₀, (5 / 9 : ℝ) ≤
        ∑ P' ∈ U.powerset,
          bernoulliWeight ρ U P' * (if t ≤ #(S i ∩ P') then (1 : ℝ) else 0) := fun i hi ↦ by
      have hrew : ∑ P' ∈ U.powerset,
          bernoulliWeight ρ U P' * (if t ≤ #(S i ∩ P') then (1 : ℝ) else 0) =
        ∑ P' ∈ U.powerset.filter (fun P' ↦ t ≤ #(S i ∩ P')), bernoulliWeight ρ U P' := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        split_ifs <;> ring
      rw [hrew]
      exact bernoulli_chebyshev_lower hρ0 hρ1 (Finset.subset_univ (S i)) ht (hmean i hi)
    calc
      (5 / 9 : ℝ) * (#I₀ : ℝ) = ∑ _i ∈ I₀, (5 / 9 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum hi_bound
  have hbig : ∑ P' ∈ big, bernoulliWeight ρ U P' * (Y P' : ℝ) ≤ (1 / 4 : ℝ) * (#I₀ : ℝ) :=
    calc
      ∑ P' ∈ big, bernoulliWeight ρ U P' * (Y P' : ℝ)
        ≤ ∑ P' ∈ big, bernoulliWeight ρ U P' * (#I₀ : ℝ) :=
          Finset.sum_le_sum fun P' _ ↦ mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (bernoulliWeight_nonneg hρ0.le hρ1 U P')
      _ = (∑ P' ∈ big, bernoulliWeight ρ U P') * (#I₀ : ℝ) := (Finset.sum_mul ..).symm
      _ ≤ (1 / 4 : ℝ) * (#I₀ : ℝ) :=
          mul_le_mul_of_nonneg_right (bernoulli_markov_upper hρ0 hρ1 hUne) (Nat.cast_nonneg _)
  have hpart := Finset.sum_filter_add_sum_filter_not U.powerset
    (fun P' ↦ (#P' : ℝ) ≤ 4 * ρ * (#U : ℝ)) (fun P' ↦ bernoulliWeight ρ U P' * (Y P' : ℝ))
  by_contra hnone
  push Not at hnone
  have hsmall_upper :
      ∑ P' ∈ small, bernoulliWeight ρ U P' * (Y P' : ℝ) ≤ (1 / 4 : ℝ) * (#I₀ : ℝ) :=
    calc
      ∑ P' ∈ small, bernoulliWeight ρ U P' * (Y P' : ℝ)
        ≤ ∑ P' ∈ small, bernoulliWeight ρ U P' * ((#I₀ : ℝ) / 4) :=
          Finset.sum_le_sum fun P' hP' ↦ mul_le_mul_of_nonneg_left
            (hnone P' (by simpa [hUcard] using (Finset.mem_filter.mp hP').2))
            (bernoulliWeight_nonneg hρ0.le hρ1 U P')
      _ ≤ ∑ P' ∈ U.powerset, bernoulliWeight ρ U P' * ((#I₀ : ℝ) / 4) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P' _ _ ↦
            mul_nonneg (bernoulliWeight_nonneg hρ0.le hρ1 U P') (by positivity)
      _ = (∑ P' ∈ U.powerset, bernoulliWeight ρ U P') * ((#I₀ : ℝ) / 4) := (Finset.sum_mul ..).symm
      _ = (1 / 4 : ℝ) * (#I₀ : ℝ) := by rw [sum_bernoulliWeight_eq_one]; ring
  have hI₀_pos : (0 : ℝ) < (#I₀ : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hI₀)
  linarith

end BernoulliSampling

/-! ### 4. The Bipartite VC Zarankiewicz Bound -/

section BipartiteVCBound

private lemma card_goodIdx_le_mul_trace {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    {G : SimpleGraph (P ⊕ Q)} [DecidableRel G.Adj] {t : ℕ}
    (hfree : (completeBipartiteGraph (Fin t) (Fin t)).Free G)
    {n : ℕ} (q : Fin n ≃ Q) (P' : Finset P) (I : Finset (Fin n))
    (hI : ∀ i ∈ I, t ≤ #(leftNeighborSet G (q i) ∩ P')) :
    #I ≤ (t - 1) * #((bipartiteSetSystem G).trace P') := by
  classical
  let f : Fin n → Finset P := fun i ↦ P' ∩ leftNeighborSet G (q i)
  have himg_sub : I.image f ⊆ (bipartiteSetSystem G).trace P' := fun B hB ↦ by
    rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩
    exact Finset.mem_trace.mpr ⟨leftNeighborSet G (q i),
      leftNeighborSet_mem_bipartiteSetSystem G (q i), rfl⟩
  have hfiber : ∀ B ∈ I.image f, #(I.filter fun i ↦ f i = B) ≤ t - 1 := fun B hB ↦ by
    rcases Finset.mem_image.mp hB with ⟨i₀, hi₀, rfl⟩
    have hBcard : t ≤ #(f i₀) := by dsimp [f]; rw [Finset.inter_comm]; exact hI i₀ hi₀
    by_contra hgt
    have hge : t ≤ #(I.filter fun i ↦ f i = f i₀) := by omega
    obtain ⟨A_P, hA_P_sub, hA_P_card⟩ := Finset.exists_subset_card_eq hBcard
    obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq hge
    apply hfree
    rw [SimpleGraph.completeBipartiteGraph_isContained_iff]
    refine ⟨A_P.map ⟨Sum.inl, Sum.inl_injective⟩,
      (J.map q.toEmbedding).map ⟨Sum.inr, Sum.inr_injective⟩,
      by simp [hA_P_card], by simp [hJ_card], fun x hx y hy ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    rcases hx with ⟨p, hp, rfl⟩
    rcases hy with ⟨q', hq', rfl⟩
    rcases Finset.mem_map.mp hq' with ⟨j, hj, rfl⟩
    have hfj : f j = f i₀ := (Finset.mem_filter.mp (hJ_sub hj)).2
    have hpB : p ∈ P' ∩ leftNeighborSet G (q j) := by
      change p ∈ f j
      rw [hfj]
      exact hA_P_sub hp
    exact mem_leftNeighborSet.mp (Finset.mem_inter.mp hpB).2
  calc
    #I = ∑ B ∈ I.image f, #(I.filter fun i ↦ f i = B) := Finset.card_eq_sum_card_image f I
    _ ≤ ∑ _B ∈ I.image f, (t - 1) := Finset.sum_le_sum hfiber
    _ = (t - 1) * #(I.image f) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ (t - 1) * #((bipartiteSetSystem G).trace P') :=
        Nat.mul_le_mul_left _ (Finset.card_le_card himg_sub)

private lemma rpow_neg_inv_le_two_mul_sub {d₀ : ℕ} (hd₀ : 2 ≤ d₀) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) ^ (-(1 / (d₀ : ℝ))) ≤
      2 * (((k + 1 : ℕ) : ℝ) ^ (1 - 1 / (d₀ : ℝ)) - (k : ℝ) ^ (1 - 1 / (d₀ : ℝ))) := by
  set α : ℝ := 1 - 1 / (d₀ : ℝ)
  have hd₀_cast : (2 : ℝ) ≤ (d₀ : ℝ) := Nat.ofNat_le_cast.mpr hd₀
  have hinv_le : 1 / (d₀ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd₀_cast
  have hα_half : (1 / 2 : ℝ) ≤ α := by dsimp [α]; linarith
  have hα_ne : α ≠ 0 := by linarith
  have hα_sub : α - 1 = -(1 / (d₀ : ℝ)) := by dsimp [α]; ring
  cases k with
  | zero =>
    simp only [zero_add, Nat.cast_one, Nat.cast_zero, Real.one_rpow, Real.zero_rpow hα_ne]
    norm_num
  | succ k' =>
    set a : ℝ := ((k' + 1 : ℕ) : ℝ)
    set b : ℝ := ((k' + 1 + 1 : ℕ) : ℝ)
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hab_eq : b - a = 1 := by dsimp [a, b]; push_cast; ring
    have hab : a < b := by linarith
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ α) (Set.Icc a b) := fun x hx ↦
      (Real.hasStrictDerivAt_rpow_const_of_ne (by linarith [hx.1]) α).hasDerivAt
        |>.continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun x : ℝ ↦ x ^ α) (α * x ^ (α - 1)) x :=
      fun x hx ↦ (Real.hasStrictDerivAt_rpow_const_of_ne (by linarith [hx.1]) α).hasDerivAt
    obtain ⟨ξ, hξ, hslope⟩ :=
      exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ α) (fun x : ℝ ↦ α * x ^ (α - 1))
        hab hcont hderiv
    rw [hab_eq, div_one] at hslope
    have hexp_nonpos : α - 1 ≤ 0 := by
      rw [hα_sub]
      exact neg_nonpos.mpr (by positivity)
    have hrpow_le : b ^ (α - 1) ≤ ξ ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos (ha_pos.trans hξ.1) hξ.2.le hexp_nonpos
    have hb_rpow_nonneg : 0 ≤ b ^ (α - 1) := Real.rpow_nonneg (by linarith) _
    rw [← hα_sub]
    calc
      b ^ (α - 1) ≤ (2 * α) * b ^ (α - 1) := by nlinarith
      _ ≤ (2 * α) * ξ ^ (α - 1) := by nlinarith
      _ = 2 * (b ^ α - a ^ α) := by linarith

private lemma sum_range_rpow_neg_inv_le {d₀ : ℕ} (hd₀ : 2 ≤ d₀) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-(1 / (d₀ : ℝ))) ≤
      2 * (n : ℝ) ^ (1 - 1 / (d₀ : ℝ)) := by
  set α : ℝ := 1 - 1 / (d₀ : ℝ)
  have hinv_le : 1 / (d₀ : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (Nat.ofNat_le_cast.mpr hd₀)
  have hα_ne : α ≠ 0 := by dsimp [α]; linarith
  calc
    ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-(1 / (d₀ : ℝ)))
      ≤ ∑ k ∈ Finset.range n, 2 * (((k + 1 : ℕ) : ℝ) ^ α - (k : ℝ) ^ α) :=
        Finset.sum_le_sum fun k _ ↦ rpow_neg_inv_le_two_mul_sub hd₀ k
    _ = 2 * ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) ^ α - (k : ℝ) ^ α) :=
        (Finset.mul_sum ..).symm
    _ = 2 * (n : ℝ) ^ α := by
        rw [Finset.sum_range_sub fun k : ℕ ↦ (k : ℝ) ^ α, Nat.cast_zero,
          Real.zero_rpow hα_ne, sub_zero]

private lemma sorted_degree_bound {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    {G : SimpleGraph (P ⊕ Q)} [DecidableRel G.Adj] {m n d₀ t : ℕ} {c : ℝ}
    (hd₀ : 2 ≤ d₀) (ht : 2 ≤ t) (hm_pos : 1 ≤ m) (hc_pos : 0 ≤ c) (hm : Fintype.card P = m)
    (hπ : ∀ z : ℕ, 1 ≤ z →
      (primalShatter Finset.univ (bipartiteSetSystem G) z : ℝ) ≤ c * (z : ℝ) ^ d₀)
    (hfree : (completeBipartiteGraph (Fin t) (Fin t)).Free G)
    (q : Fin n ≃ Q) (hanti : Antitone fun i : Fin n ↦ #(leftNeighborSet G (q i))) (k : Fin n) :
    (#(leftNeighborSet G (q k)) : ℝ) ≤
      4 * (t : ℝ) +
        16 * (t : ℝ) * (4 * c * (t : ℝ)) ^ (1 / (d₀ : ℝ)) * (m : ℝ) *
          ((k.1 + 1 : ℕ) : ℝ) ^ (-(1 / (d₀ : ℝ))) := by
  set D : ℕ := #(leftNeighborSet G (q k))
  set K : ℕ := k.1 + 1
  have hterm2_nonneg : 0 ≤ 16 * (t : ℝ) * (4 * c * (t : ℝ)) ^ (1 / (d₀ : ℝ)) * (m : ℝ) *
      (K : ℝ) ^ (-(1 / (d₀ : ℝ))) := by positivity
  by_cases hDlt : D < 4 * t
  · have hDle : (D : ℝ) ≤ 4 * (t : ℝ) := by exact_mod_cast hDlt.le
    linarith
  · have hDge : 4 * t ≤ D := not_lt.mp hDlt
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    set ρ : ℝ := 4 * (t : ℝ) / (D : ℝ)
    have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
    have hρ1 : ρ ≤ 1 := by dsimp [ρ]; rw [div_le_one hD_pos]; exact_mod_cast hDge
    let I₀ : Finset ℕ := Finset.range K
    let S : ℕ → Finset P := fun i ↦ if hi : i < n then leftNeighborSet G (q ⟨i, hi⟩) else ∅
    have hmean : ∀ i ∈ I₀, 4 * (t : ℝ) ≤ ρ * (#(S i) : ℝ) := fun i hi ↦ by
      have hik : i ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hin : i < n := lt_of_le_of_lt hik k.2
      have hdeg : (D : ℝ) ≤ (#(S i) : ℝ) := by
        simp only [S, hin, ↓reduceDIte]
        exact Nat.cast_le.mpr (hanti (Fin.mk_le_mk.mpr hik))
      calc
        4 * (t : ℝ) = ρ * (D : ℝ) := by dsimp [ρ]; field_simp
        _ ≤ ρ * (#(S i) : ℝ) := mul_le_mul_of_nonneg_left hdeg hρ0.le
    obtain ⟨P', hP'size, hP'good⟩ :=
      exists_subset_bernoulli_good (by omega) hρ0 hρ1 (by omega)
        ⟨0, Finset.mem_range.mpr (by omega)⟩ S hmean
    rw [hm] at hP'size
    rw [Finset.card_range] at hP'good
    let I : Finset (Fin n) :=
      (Finset.Iic k).filter fun j ↦ t ≤ #(leftNeighborSet G (q j) ∩ P')
    have hI_card_eq : #(I₀.filter fun i ↦ t ≤ #(S i ∩ P')) = #I := by
      refine Finset.card_bij (fun i hi ↦ ⟨i, lt_of_le_of_lt
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)) k.2⟩)
        (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun j hj ↦ ?_)
      · rcases Finset.mem_filter.mp hi with ⟨hiK, hit⟩
        have hik : i ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hiK)
        have hin : i < n := lt_of_le_of_lt hik k.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr hik),
          by simpa [S, hin] using hit⟩
      · rcases Finset.mem_filter.mp hj with ⟨hjk, hjt⟩
        have hjk' : j.1 ≤ k.1 := Fin.le_def.mp (Finset.mem_Iic.mp hjk)
        exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjk'),
          by simpa [S, j.2] using hjt⟩, Fin.ext rfl⟩
    rw [hI_card_eq] at hP'good
    have hI_pos : 0 < #I := Nat.cast_pos.mp ((by positivity : (0 : ℝ) < (K : ℝ) / 4).trans hP'good)
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hI_pos
    have hP'_ge_t : t ≤ #P' :=
      ((Finset.mem_filter.mp hj₀).2).trans (Finset.card_le_card Finset.inter_subset_right)
    have hI_le_nat : #I ≤ t * primalShatter Finset.univ (bipartiteSetSystem G) #P' :=
      (card_goodIdx_le_mul_trace hfree q P' I fun _ hj ↦ (Finset.mem_filter.mp hj).2).trans
        (Nat.mul_le_mul (Nat.sub_le t 1) (card_trace_le_primalShatter (Finset.subset_univ P')))
    have hP'_bound : (#P' : ℝ) ≤ 16 * (t : ℝ) * (m : ℝ) / (D : ℝ) := by
      calc (#P' : ℝ) ≤ 4 * ρ * (m : ℝ) := hP'size
        _ = 16 * (t : ℝ) * (m : ℝ) / (D : ℝ) := by dsimp [ρ]; ring
    have hK_le : (K : ℝ) / 4 ≤ c * (t : ℝ) * (16 * (t : ℝ) * (m : ℝ) / (D : ℝ)) ^ d₀ := by
      calc
        (K : ℝ) / 4 ≤ (#I : ℝ) := hP'good.le
        _ ≤ (t : ℝ) * (primalShatter Finset.univ (bipartiteSetSystem G) #P' : ℝ) := by
            exact_mod_cast hI_le_nat
        _ ≤ (t : ℝ) * (c * (#P' : ℝ) ^ d₀) :=
            mul_le_mul_of_nonneg_left (hπ #P' (by omega)) (Nat.cast_nonneg t)
        _ = c * (t : ℝ) * (#P' : ℝ) ^ d₀ := by ring
        _ ≤ c * (t : ℝ) * (16 * (t : ℝ) * (m : ℝ) / (D : ℝ)) ^ d₀ :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hP'_bound d₀)
              (by positivity)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hDd₀ :
        (D : ℝ) ^ d₀ ≤ (4 * c * (t : ℝ)) * (16 * (t : ℝ) * (m : ℝ)) ^ d₀ * (K : ℝ)⁻¹ := by
      rw [div_pow] at hK_le
      have hmul := mul_le_mul_of_nonneg_right hK_le (by positivity : 0 ≤ 4 * (D : ℝ) ^ d₀)
      have hcancel : c * (t : ℝ) * ((16 * (t : ℝ) * (m : ℝ)) ^ d₀ / (D : ℝ) ^ d₀) *
          (4 * (D : ℝ) ^ d₀) = 4 * c * (t : ℝ) * (16 * (t : ℝ) * (m : ℝ)) ^ d₀ := by field_simp
      have h1 : (K : ℝ) * (D : ℝ) ^ d₀ ≤ 4 * c * (t : ℝ) * (16 * (t : ℝ) * (m : ℝ)) ^ d₀ := by
        linarith
      calc
        (D : ℝ) ^ d₀ = (K : ℝ)⁻¹ * ((K : ℝ) * (D : ℝ) ^ d₀) := by field_simp
        _ ≤ (K : ℝ)⁻¹ * (4 * c * (t : ℝ) * (16 * (t : ℝ) * (m : ℝ)) ^ d₀) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hK_pos.le)
        _ = (4 * c * (t : ℝ)) * (16 * (t : ℝ) * (m : ℝ)) ^ d₀ * (K : ℝ)⁻¹ := by ring
    have hroot := Real.rpow_le_rpow (by positivity) hDd₀ (by positivity : 0 ≤ 1 / (d₀ : ℝ))
    have hlhs : ((D : ℝ) ^ d₀) ^ (1 / (d₀ : ℝ)) = (D : ℝ) := by
      rw [← Real.rpow_natCast (D : ℝ) d₀, ← Real.rpow_mul hD_pos.le,
        mul_one_div_cancel hd₀_pos.ne', Real.rpow_one]
    have hrhs :
        ((4 * c * (t : ℝ)) * (16 * (t : ℝ) * (m : ℝ)) ^ d₀ * (K : ℝ)⁻¹) ^ (1 / (d₀ : ℝ)) =
          16 * (t : ℝ) * (4 * c * (t : ℝ)) ^ (1 / (d₀ : ℝ)) * (m : ℝ) *
            (K : ℝ) ^ (-(1 / (d₀ : ℝ))) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (16 * (t : ℝ) * (m : ℝ)) d₀,
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hd₀_pos.ne', Real.rpow_one,
        Real.inv_rpow hK_pos.le, ← Real.rpow_neg hK_pos.le]
      ring
    rw [hlhs, hrhs] at hroot
    have : (0 : ℝ) ≤ 4 * (t : ℝ) := by positivity
    linarith

private lemma bipVC_numerical_dominance {d₀ t : ℕ} {c : ℝ}
    (hd₀ : 2 ≤ d₀) (ht : 2 ≤ t) (hc : 1 ≤ c) :
    4 * (t : ℝ) ≤
        10 * c * (t : ℝ) ^ (2 * d₀ + 1) * ((d₀ : ℝ) * Real.logb 2 (d₀ : ℝ)) ^ d₀ ∧
      32 * (t : ℝ) * (4 * c * (t : ℝ)) ^ (1 / (d₀ : ℝ)) ≤
        10 * c * (t : ℝ) ^ (2 * d₀ + 1) * ((d₀ : ℝ) * Real.logb 2 (d₀ : ℝ)) ^ d₀ := by
  have hd₀_cast : (2 : ℝ) ≤ (d₀ : ℝ) := Nat.ofNat_le_cast.mpr hd₀
  have ht_cast : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have hlog : 1 ≤ Real.logb 2 (d₀ : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hd₀_cast
  have hdlog_pow : 4 ≤ ((d₀ : ℝ) * Real.logb 2 (d₀ : ℝ)) ^ d₀ :=
    calc
      (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ d₀ := pow_le_pow_right₀ (by norm_num) hd₀
      _ ≤ ((d₀ : ℝ) * Real.logb 2 (d₀ : ℝ)) ^ d₀ :=
          pow_le_pow_left₀ (by norm_num) (by nlinarith) d₀
  have ht_pow : 8 * (t : ℝ) ^ 2 ≤ (t : ℝ) ^ (2 * d₀ + 1) :=
    calc
      8 * (t : ℝ) ^ 2 = (2 : ℝ) ^ 3 * (t : ℝ) ^ 2 := by norm_num
      _ ≤ (t : ℝ) ^ 3 * (t : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ht_cast 3) (by positivity)
      _ = (t : ℝ) ^ 5 := by ring
      _ ≤ (t : ℝ) ^ (2 * d₀ + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hC1_ge : 320 * c * (t : ℝ) ^ 2 ≤
      10 * c * (t : ℝ) ^ (2 * d₀ + 1) * ((d₀ : ℝ) * Real.logb 2 (d₀ : ℝ)) ^ d₀ :=
    calc
      320 * c * (t : ℝ) ^ 2 = 10 * c * (8 * (t : ℝ) ^ 2) * 4 := by ring
      _ ≤ 10 * c * (t : ℝ) ^ (2 * d₀ + 1) * ((d₀ : ℝ) * Real.logb 2 (d₀ : ℝ)) ^ d₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht_pow (by positivity)) hdlog_pow
            (by positivity) (by positivity)
  have hrpow_le : (4 * c * (t : ℝ)) ^ (1 / (d₀ : ℝ)) ≤ 4 * c * (t : ℝ) := by
    have hexp : 1 / (d₀ : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by nlinarith) hexp
  have h32_le : 32 * (t : ℝ) * (4 * c * (t : ℝ)) ^ (1 / (d₀ : ℝ)) ≤ 128 * c * (t : ℝ) ^ 2 :=
    calc
      32 * (t : ℝ) * (4 * c * (t : ℝ)) ^ (1 / (d₀ : ℝ))
        ≤ 32 * (t : ℝ) * (4 * c * (t : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ = 128 * c * (t : ℝ) ^ 2 := by ring
  exact ⟨(by nlinarith : 4 * (t : ℝ) ≤ 320 * c * (t : ℝ) ^ 2).trans hC1_ge,
    h32_le.trans ((by nlinarith : 128 * c * (t : ℝ) ^ 2 ≤ 320 * c * (t : ℝ) ^ 2).trans hC1_ge)⟩

/-- **Fox–Pach–Sheffer–Suk–Zahl bipartite VC Zarankiewicz bound** with explicit constant:
for `2 ≤ d₀`, any $K_{t, t}$-free bipartite graph `G ≤ completeBipartiteGraph P Q` with
`Fintype.card P = m` and `Fintype.card Q = n` whose left-neighborhood family satisfies
`(primalShatter Finset.univ (bipartiteSetSystem G) z : ℝ) ≤ c * z ^ d₀` for all `1 ≤ z` has at
most `10 * c * t ^ (2 * d₀ + 1) * (d₀ * log₂ d₀) ^ d₀ * (m * n ^ (1 - 1 / d₀) + n)` edges. -/
theorem bipVC_explicit {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    (G : SimpleGraph (P ⊕ Q)) [DecidableRel G.Adj] {m n d₀ t : ℕ} {c : ℝ}
    (hd₀ : 2 ≤ d₀) (hG : G ≤ completeBipartiteGraph P Q)
    (hm : Fintype.card P = m) (hn : Fintype.card Q = n)
    (hπ : ∀ z : ℕ, 1 ≤ z →
      (primalShatter Finset.univ (bipartiteSetSystem G) z : ℝ) ≤ c * (z : ℝ) ^ d₀)
    (hfree : (completeBipartiteGraph (Fin t) (Fin t)).Free G) :
    (#G.edgeFinset : ℝ) ≤
      10 * c * (t : ℝ) ^ (2 * d₀ + 1) * ((d₀ : ℝ) * Real.logb 2 (d₀ : ℝ)) ^ d₀ *
        ((m : ℝ) * (n : ℝ) ^ (1 - 1 / (d₀ : ℝ)) + (n : ℝ)) := by
  have hc_nonneg : 0 ≤ c := by
    have h1 := hπ 1 le_rfl
    simp only [Nat.cast_one, one_pow, mul_one] at h1
    exact (Nat.cast_nonneg _).trans h1
  have hd₀_cast : (2 : ℝ) ≤ (d₀ : ℝ) := Nat.ofNat_le_cast.mpr hd₀
  have hlog_nonneg : 0 ≤ Real.logb 2 (d₀ : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
  rcases eq_or_ne t 0 with rfl | ht0
  · exfalso
    apply hfree
    rw [SimpleGraph.completeBipartiteGraph_isContained_iff]
    exact ⟨∅, ∅, by simp, by simp, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩
  rcases eq_or_ne t 1 with rfl | ht1
  · have hedge0 : #G.edgeFinset = 0 := by
      rw [← sum_card_leftNeighborSet_eq_card_edgeFinset hG]
      refine Finset.sum_eq_zero fun q _ ↦ Finset.card_eq_zero.mpr ?_
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      apply hfree
      rw [SimpleGraph.completeBipartiteGraph_isContained_iff]
      refine ⟨{Sum.inl p}, {Sum.inr q}, by simp, by simp, fun x hx y hy ↦ ?_⟩
      rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
      subst hx hy
      exact mem_leftNeighborSet.mp hp
    rw [hedge0, Nat.cast_zero]; positivity
  rcases eq_or_ne m 0 with rfl | hm0
  · have hedge0 : #G.edgeFinset = 0 := by
      rw [← sum_card_leftNeighborSet_eq_card_edgeFinset hG]
      exact Finset.sum_eq_zero fun q _ ↦
        Nat.eq_zero_of_le_zero ((card_leftNeighborSet_le G q).trans hm.le)
    rw [hedge0, Nat.cast_zero]; positivity
  rcases eq_or_ne n 0 with rfl | hn0
  · have : IsEmpty Q := Fintype.card_eq_zero_iff.mp hn
    have hedge0 : #G.edgeFinset = 0 := by
      rw [← sum_card_leftNeighborSet_eq_card_edgeFinset hG]; simp
    rw [hedge0, Nat.cast_zero]; positivity
  · have ht2 : 2 ≤ t := by omega
    have hm1 : 1 ≤ m := by omega
    have hc1 : 1 ≤ c := by
      have : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
      have h1nat : 1 ≤ primalShatter (Finset.univ : Finset P) (bipartiteSetSystem G) 1 :=
        one_le_primalShatter (bipartiteSetSystem_nonempty G) (by simp [hm, hm1])
      have h1 := hπ 1 le_rfl
      simp only [Nat.cast_one, one_pow, mul_one] at h1
      exact (Nat.one_le_cast.mpr h1nat).trans h1
    let e₀ : Fin n ≃ Q := (Fintype.equivFinOfCardEq hn).symm
    let q : Fin n ≃ Q := (Tuple.sortDesc fun i : Fin n ↦ #(leftNeighborSet G (e₀ i))).trans e₀
    have hanti : Antitone fun i : Fin n ↦ #(leftNeighborSet G (q i)) :=
      Tuple.antitone_sortDesc fun i : Fin n ↦ #(leftNeighborSet G (e₀ i))
    have hsum_edges : (#G.edgeFinset : ℝ) = ∑ k : Fin n, (#(leftNeighborSet G (q k)) : ℝ) := by
      have hnat : #G.edgeFinset = ∑ k : Fin n, #(leftNeighborSet G (q k)) := by
        rw [← sum_card_leftNeighborSet_eq_card_edgeFinset hG]
        exact (Equiv.sum_comp q fun y ↦ #(leftNeighborSet G y)).symm
      exact_mod_cast hnat
    set A : ℝ := 16 * (t : ℝ) * (4 * c * (t : ℝ)) ^ (1 / (d₀ : ℝ)) * (m : ℝ)
    have hA_nonneg : 0 ≤ A := by positivity
    have hinterm : (#G.edgeFinset : ℝ) ≤
        4 * (t : ℝ) * (n : ℝ) +
          32 * (t : ℝ) * (4 * c * (t : ℝ)) ^ (1 / (d₀ : ℝ)) *
            (m : ℝ) * (n : ℝ) ^ (1 - 1 / (d₀ : ℝ)) := by
      rw [hsum_edges]
      calc
        ∑ k : Fin n, (#(leftNeighborSet G (q k)) : ℝ)
          ≤ ∑ k : Fin n, (4 * (t : ℝ) + A * ((k.1 + 1 : ℕ) : ℝ) ^ (-(1 / (d₀ : ℝ)))) :=
            Finset.sum_le_sum fun k _ ↦
              sorted_degree_bound hd₀ ht2 hm1 hc_nonneg hm hπ hfree q hanti k
        _ = 4 * (t : ℝ) * (n : ℝ) +
              A * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-(1 / (d₀ : ℝ))) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Fin.sum_univ_eq_sum_range
                (fun k ↦ A * ((k + 1 : ℕ) : ℝ) ^ (-(1 / (d₀ : ℝ)))), ← Finset.mul_sum]
            ring
        _ ≤ 4 * (t : ℝ) * (n : ℝ) + A * (2 * (n : ℝ) ^ (1 - 1 / (d₀ : ℝ))) :=
            add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (sum_range_rpow_neg_inv_le hd₀ n) hA_nonneg)
        _ = _ := by dsimp [A]; ring
    obtain ⟨hdom1, hdom2⟩ := bipVC_numerical_dominance hd₀ ht2 hc1
    set C₁ : ℝ := 10 * c * (t : ℝ) ^ (2 * d₀ + 1) * ((d₀ : ℝ) * Real.logb 2 (d₀ : ℝ)) ^ d₀
    calc
      (#G.edgeFinset : ℝ)
        ≤ 4 * (t : ℝ) * (n : ℝ) +
            32 * (t : ℝ) * (4 * c * (t : ℝ)) ^ (1 / (d₀ : ℝ)) *
              ((m : ℝ) * (n : ℝ) ^ (1 - 1 / (d₀ : ℝ))) := by linarith
      _ ≤ C₁ * (n : ℝ) + C₁ * ((m : ℝ) * (n : ℝ) ^ (1 - 1 / (d₀ : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_right hdom1 (Nat.cast_nonneg n))
            (mul_le_mul_of_nonneg_right hdom2 (by positivity))
      _ = C₁ * ((m : ℝ) * (n : ℝ) ^ (1 - 1 / (d₀ : ℝ)) + (n : ℝ)) := by ring

/-- Existential constant formulation of the bipartite VC Zarankiewicz theorem: for `0 < c`,
`2 ≤ d₀`, and `1 ≤ t`, there exists `c₁ > 0` with
`c₁ ≤ 10 * c * t ^ (2 * d₀ + 1) * (d₀ * log₂ d₀) ^ d₀` bounding `#G.edgeFinset` uniformly across
all $K_{t, t}$-free bipartite graphs whose primal shatter function is bounded by `c * z ^ d₀`. -/
theorem exists_bipVC_const {d₀ t : ℕ} {c : ℝ}
    (hc : 0 < c) (hd₀ : 2 ≤ d₀) (ht : 1 ≤ t) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      c₁ ≤ 10 * c * (t : ℝ) ^ (2 * d₀ + 1) * ((d₀ : ℝ) * Real.logb 2 (d₀ : ℝ)) ^ d₀ ∧
      ∀ {P Q : Type*} {m n : ℕ} [Fintype P] [Fintype Q] [DecidableEq P]
        (G : SimpleGraph (P ⊕ Q)) [DecidableRel G.Adj],
        G ≤ completeBipartiteGraph P Q →
        Fintype.card P = m →
        Fintype.card Q = n →
        (∀ z : ℕ, 1 ≤ z →
          (primalShatter Finset.univ (bipartiteSetSystem G) z : ℝ) ≤ c * (z : ℝ) ^ d₀) →
        (completeBipartiteGraph (Fin t) (Fin t)).Free G →
        (#G.edgeFinset : ℝ) ≤ c₁ * ((m : ℝ) * (n : ℝ) ^ (1 - 1 / (d₀ : ℝ)) + (n : ℝ)) := by
  let c₁ : ℝ := 10 * c * (t : ℝ) ^ (2 * d₀ + 1) * ((d₀ : ℝ) * Real.logb 2 (d₀ : ℝ)) ^ d₀
  have hd₀_gt1 : (1 : ℝ) < (d₀ : ℝ) := by
    have : (2 : ℝ) ≤ (d₀ : ℝ) := Nat.ofNat_le_cast.mpr hd₀; linarith
  have hlog_pos : 0 < Real.logb 2 (d₀ : ℝ) := Real.logb_pos (by norm_num) hd₀_gt1
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  refine ⟨c₁, by dsimp [c₁]; positivity, le_rfl, ?_⟩
  intro P Q m n _ _ _ G _ hG hm hn hπ hfree
  exact bipVC_explicit G hd₀ hG hm hn hπ hfree

/-- Direct VC-dimension specialization of the bipartite Zarankiewicz bound via Sauer–Shelah:
if `(bipartiteSetSystem G).vcDim ≤ d₀` with `2 ≤ d₀` and `G` is $K_{t, t}$-free, then
`#G.edgeFinset` is bounded with `c = d₀ + 1`. -/
theorem bipVC_of_vcDim_le {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
    (G : SimpleGraph (P ⊕ Q)) [DecidableRel G.Adj] {m n d₀ t : ℕ}
    (hd₀ : 2 ≤ d₀) (hG : G ≤ completeBipartiteGraph P Q)
    (hm : Fintype.card P = m) (hn : Fintype.card Q = n)
    (hvc : (bipartiteSetSystem G).vcDim ≤ d₀)
    (hfree : (completeBipartiteGraph (Fin t) (Fin t)).Free G) :
    (#G.edgeFinset : ℝ) ≤
      10 * ((d₀ : ℝ) + 1) * (t : ℝ) ^ (2 * d₀ + 1) * ((d₀ : ℝ) * Real.logb 2 (d₀ : ℝ)) ^ d₀ *
        ((m : ℝ) * (n : ℝ) ^ (1 - 1 / (d₀ : ℝ)) + (n : ℝ)) :=
  bipVC_explicit G hd₀ hG hm hn
    (fun _ hz ↦ by exact_mod_cast primalShatter_le_mul_pow_of_vcDim_le _ _ hvc hz) hfree

/-- Incidence-graph specialization on `bipartiteIncidenceGraph P Q R`: if the ambient fiber
family `Q.image (fun q ↦ P.filter (R · q))` has VC-dimension at most `d₀` (`2 ≤ d₀`) and
`bipartiteIncidenceGraph P Q R` is $K_{t, t}$-free, then its edge count obeys the explicit
`c = d₀ + 1` bound. -/
theorem card_edgeFinset_bipartiteIncidenceGraph_le_of_vcDim_le {α β : Type*} [DecidableEq α]
    (P : Finset α) (Q : Finset β) (R : α → β → Prop) [DecidableRel R] {d₀ t : ℕ}
    (hd₀ : 2 ≤ d₀) (hvc : (Q.image fun q ↦ P.filter fun p ↦ R p q).vcDim ≤ d₀)
    (hfree : (completeBipartiteGraph (Fin t) (Fin t)).Free (bipartiteIncidenceGraph P Q R)) :
    (#(bipartiteIncidenceGraph P Q R).edgeFinset : ℝ) ≤
      10 * ((d₀ : ℝ) + 1) * (t : ℝ) ^ (2 * d₀ + 1) * ((d₀ : ℝ) * Real.logb 2 (d₀ : ℝ)) ^ d₀ *
        ((#P : ℝ) * (#Q : ℝ) ^ (1 - 1 / (d₀ : ℝ)) + (#Q : ℝ)) := by
  refine bipVC_explicit (bipartiteIncidenceGraph P Q R) hd₀
    (bipartiteIncidenceGraph_le_completeBipartiteGraph P Q R)
    (Fintype.card_coe P) (Fintype.card_coe Q) (fun z hz ↦ ?_) hfree
  rw [primalShatter_bipartiteIncidenceGraph_eq]
  exact_mod_cast primalShatter_le_mul_pow_of_vcDim_le P
    (Q.image fun q ↦ P.filter fun p ↦ R p q) hvc hz

end BipartiteVCBound

/-! ### 5. Sharp Boundary Counterexample at `d₀ = 1` -/

section CounterexampleAtOne

/-- The perfect-matching bipartite graph on `Fin N ⊕ Fin N` (`Adj (inl i) (inr j) ↔ i = j`). -/
def matchingBipartiteGraph (N : ℕ) : SimpleGraph (Fin N ⊕ Fin N) where
  Adj x y :=
    match x, y with
    | .inl i, .inr j => i = j
    | .inr j, .inl i => i = j
    | _, _ => False
  symm := ⟨by rintro (i | j) (i' | j') h <;> exact h⟩
  loopless := ⟨by rintro (i | j) h <;> exact h⟩

/-- Definitional unfolding of `matchingBipartiteGraph`. -/
theorem matchingBipartiteGraph_def (N : ℕ) :
    matchingBipartiteGraph N = {
      Adj x y :=
        match x, y with
        | .inl i, .inr j => i = j
        | .inr j, .inl i => i = j
        | _, _ => False
      symm := ⟨by rintro (i | j) (i' | j') h <;> exact h⟩
      loopless := ⟨by rintro (i | j) h <;> exact h⟩
    } := by
  rfl

/-- Left-to-right adjacency in `matchingBipartiteGraph N`. -/
@[simp, grind =]
theorem matchingBipartiteGraph_adj_inl_inr {N : ℕ} (i j : Fin N) :
    (matchingBipartiteGraph N).Adj (Sum.inl i) (Sum.inr j) ↔ i = j := by
  rfl

/-- Right-to-left adjacency in `matchingBipartiteGraph N`. -/
@[simp, grind =]
theorem matchingBipartiteGraph_adj_inr_inl {N : ℕ} (j i : Fin N) :
    (matchingBipartiteGraph N).Adj (Sum.inr j) (Sum.inl i) ↔ i = j := by
  rfl

/-- Left vertices are independent in `matchingBipartiteGraph N`. -/
@[simp]
theorem matchingBipartiteGraph_adj_inl_inl {N : ℕ} (i₁ i₂ : Fin N) :
    ¬ (matchingBipartiteGraph N).Adj (Sum.inl i₁) (Sum.inl i₂) := by
  simp [matchingBipartiteGraph]

/-- Right vertices are independent in `matchingBipartiteGraph N`. -/
@[simp]
theorem matchingBipartiteGraph_adj_inr_inr {N : ℕ} (j₁ j₂ : Fin N) :
    ¬ (matchingBipartiteGraph N).Adj (Sum.inr j₁) (Sum.inr j₂) := by
  simp [matchingBipartiteGraph]

/-- Decidable adjacency instance on `matchingBipartiteGraph N`. -/
instance instDecidableRelMatchingBipartiteGraphAdj (N : ℕ) :
    DecidableRel (matchingBipartiteGraph N).Adj
  | .inl i, .inr j => decidable_of_iff (i = j) (matchingBipartiteGraph_adj_inl_inr i j).symm
  | .inr j, .inl i => decidable_of_iff (i = j) (matchingBipartiteGraph_adj_inr_inl j i).symm
  | .inl i₁, .inl i₂ => isFalse (matchingBipartiteGraph_adj_inl_inl i₁ i₂)
  | .inr j₁, .inr j₂ => isFalse (matchingBipartiteGraph_adj_inr_inr j₁ j₂)

/-- Every `matchingBipartiteGraph N` is a subgraph of `completeBipartiteGraph (Fin N) (Fin N)`. -/
theorem matchingBipartiteGraph_le_completeBipartiteGraph (N : ℕ) :
    matchingBipartiteGraph N ≤ completeBipartiteGraph (Fin N) (Fin N) := by
  rintro (i | j) (i' | j') h <;> simp at h ⊢

/-- Each right vertex `j : Fin N` in `matchingBipartiteGraph N` has left-neighborhood `{j}`. -/
@[simp]
theorem leftNeighborSet_matchingBipartiteGraph {N : ℕ} (j : Fin N) :
    leftNeighborSet (matchingBipartiteGraph N) j = {j} := by
  ext i
  simp

/-- The matching bipartite graph on `Fin N ⊕ Fin N` has `N` edges. -/
@[simp]
theorem card_edgeFinset_matchingBipartiteGraph (N : ℕ) :
    #(matchingBipartiteGraph N).edgeFinset = N := by
  rw [← sum_card_leftNeighborSet_eq_card_edgeFinset
    (matchingBipartiteGraph_le_completeBipartiteGraph N)]
  simp

/-- Every `matchingBipartiteGraph N` is $K_{2, 2}$-free. -/
theorem free_completeBipartiteGraph_two_two_matchingBipartiteGraph (N : ℕ) :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Free (matchingBipartiteGraph N) := by
  refine free_completeBipartiteGraph_of_card_inter_lt (by norm_num : 2 ≤ 2)
    (matchingBipartiteGraph_le_completeBipartiteGraph N) fun j₁ j₂ hjne ↦ ?_
  rw [leftNeighborSet_matchingBipartiteGraph, leftNeighborSet_matchingBipartiteGraph]
  have hdisj : ({j₁} : Finset (Fin N)) ∩ {j₂} = ∅ := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, rfl⟩
    exact hjne rfl
  rw [hdisj, Finset.card_empty]
  omega

/-- For `2 ≤ N`, `(bipartiteSetSystem (matchingBipartiteGraph N)).vcDim = 1`. -/
theorem vcDim_bipartiteSetSystem_matchingBipartiteGraph {N : ℕ} (hN : 2 ≤ N) :
    (bipartiteSetSystem (matchingBipartiteGraph N)).vcDim = 1 := by
  apply le_antisymm
  · rw [Finset.vcDim]
    refine Finset.sup_le fun S hS ↦ ?_
    obtain ⟨A, hA, hSA⟩ := (Finset.mem_shatterer.mp hS).exists_superset
    rcases mem_bipartiteSetSystem.mp hA with ⟨j, rfl⟩
    rw [leftNeighborSet_matchingBipartiteGraph] at hSA
    exact (Finset.card_le_card hSA).trans (by simp)
  · let i₀ : Fin N := ⟨0, by omega⟩
    let i₁ : Fin N := ⟨1, by omega⟩
    have hi_ne : i₀ ≠ i₁ := fun h ↦ by simp [i₀, i₁] at h
    have hshat : (bipartiteSetSystem (matchingBipartiteGraph N)).Shatters {i₀} := fun T hT ↦ by
      by_cases hmem : i₀ ∈ T
      · refine ⟨{i₀}, ?_, ?_⟩
        · rw [← leftNeighborSet_matchingBipartiteGraph i₀]
          exact leftNeighborSet_mem_bipartiteSetSystem (matchingBipartiteGraph N) i₀
        · ext x
          simp only [Finset.mem_inter, Finset.mem_singleton]
          exact ⟨fun ⟨hx, _⟩ ↦ hx ▸ hmem, fun hx ↦
            let hx0 := Finset.mem_singleton.mp (hT hx); ⟨hx0, hx0⟩⟩
      · refine ⟨{i₁}, ?_, ?_⟩
        · rw [← leftNeighborSet_matchingBipartiteGraph i₁]
          exact leftNeighborSet_mem_bipartiteSetSystem (matchingBipartiteGraph N) i₁
        · ext x
          simp only [Finset.mem_inter, Finset.mem_singleton]
          exact ⟨fun ⟨hx0, hx1⟩ ↦ (hi_ne (hx0.symm.trans hx1)).elim, fun hx ↦
            (hmem (Finset.mem_singleton.mp (hT hx) ▸ hx)).elim⟩
    have hcard : #({i₀} : Finset (Fin N)) = 1 := Finset.card_singleton i₀
    exact hcard ▸ hshat.card_le_vcDim

/-- For `1 ≤ z`, `primalShatter` of `matchingBipartiteGraph N` is at most `2 * z ^ 1`. -/
theorem primalShatter_matchingBipartiteGraph_le (N : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    (primalShatter Finset.univ (bipartiteSetSystem (matchingBipartiteGraph N)) z : ℝ) ≤
      2 * (z : ℝ) ^ (1 : ℕ) := by
  have hvc : (bipartiteSetSystem (matchingBipartiteGraph N)).vcDim ≤ 1 := by
    rw [Finset.vcDim]
    refine Finset.sup_le fun S hS ↦ ?_
    obtain ⟨A, hA, hSA⟩ := (Finset.mem_shatterer.mp hS).exists_superset
    rcases mem_bipartiteSetSystem.mp hA with ⟨j, rfl⟩
    rw [leftNeighborSet_matchingBipartiteGraph] at hSA
    exact (Finset.card_le_card hSA).trans (by simp)
  exact_mod_cast primalShatter_le_mul_pow_of_vcDim_le Finset.univ
    (bipartiteSetSystem (matchingBipartiteGraph N)) hvc hz

/-- **Counterexample to the unguarded `d₀ = 1` explicit formula**: for every `N ≥ 2`, the matching
bipartite graph `matchingBipartiteGraph N` on `Fin N ⊕ Fin N` is $K_{2, 2}$-free, has exact
left-neighborhood VC-dimension `1`, satisfies `π_ℱ(z) ≤ 2 * z ^ 1` for all `1 ≤ z`, and has `N`
edges, whereas at `d₀ = 1` the explicit expression
`10 * c * t ^ (2 * d₀ + 1) * (d₀ * log₂ d₀) ^ d₀ * (m * n ^ (1 - 1 / d₀) + n)` evaluates to
`0 < N` because `Real.logb 2 1 = 0`. -/
theorem not_bipVC_explicit_at_d0_eq_one {N : ℕ} (hN : 2 ≤ N) :
    matchingBipartiteGraph N ≤ completeBipartiteGraph (Fin N) (Fin N) ∧
      Fintype.card (Fin N) = N ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).Free (matchingBipartiteGraph N) ∧
      (bipartiteSetSystem (matchingBipartiteGraph N)).vcDim = 1 ∧
      (∀ z : ℕ, 1 ≤ z →
        (primalShatter Finset.univ (bipartiteSetSystem (matchingBipartiteGraph N)) z : ℝ) ≤
          2 * (z : ℝ) ^ (1 : ℕ)) ∧
      ¬ ((#(matchingBipartiteGraph N).edgeFinset : ℝ) ≤
          10 * (2 : ℝ) * ((2 : ℕ) : ℝ) ^ (2 * 1 + 1) *
            (((1 : ℕ) : ℝ) * Real.logb 2 ((1 : ℕ) : ℝ)) ^ (1 : ℕ) *
            ((N : ℝ) * (N : ℝ) ^ (1 - 1 / ((1 : ℕ) : ℝ)) + (N : ℝ))) := by
  refine ⟨matchingBipartiteGraph_le_completeBipartiteGraph N,
    Fintype.card_fin N,
    free_completeBipartiteGraph_two_two_matchingBipartiteGraph N,
    vcDim_bipartiteSetSystem_matchingBipartiteGraph hN,
    fun _ hz ↦ primalShatter_matchingBipartiteGraph_le N hz,
    ?_⟩
  rw [card_edgeFinset_matchingBipartiteGraph, Nat.cast_one, Real.logb_one]
  have hN_pos : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  linarith

end CounterexampleAtOne

end Papers.arxiv_2412_02866
