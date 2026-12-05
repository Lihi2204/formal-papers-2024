module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Diogo Kendy Matsumoto,
"Travel groupoids on complete multipartite graphs", arXiv:2412.05510v1,
https://arxiv.org/abs/2412.05510v1 (published in Bull. Iran. Math. Soc. 51 (2025)).
Original paper copyright (c) 2024 Diogo Kendy Matsumoto, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.TravelGroupoid.SpanningTree
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2412_05510.CompleteMultipartite

/-!
# Enumeration of Travel Groupoids on Complete Multipartite Graphs

This module formalizes Section 5 of Diogo Kendy Matsumoto, *"Travel groupoids on complete
multipartite graphs"* (`arXiv:2412.05510v1`), enumerating all travel groupoids and all simple
travel groupoids on the finite complete multipartite graph $K_{n_1, \dots, n_l}$:

1. **Cross-part vertex finset and multinomial sum identity**:
   `SimpleGraph.otherPartsFinset` collects the vertices outside part `p` in
   `Σ q : Fin l, Fin (n q)` with cardinality `∑ q ∈ Finset.univ.erase p, n q`, and
   `SimpleGraph.sum_piAntidiag_multinomial_otherPartsFinset` evaluates the `m`-sum of multinomial
   coefficients over `otherPartsFinset n p` via the multinomial theorem.
2. **Vertex-incident spanning trees on $K_{n_1, \dots, n_l}$**:
   `SimpleGraph.incidentSpanningTreeCompleteMultipartiteEquiv` establishes an explicit bijection
   between `x`-incident spanning trees of `completeMultipartiteGraphFin n` (for `x.1 = p`) and
   parent assignments `{ y // y.1 = p ∧ y ≠ x } → otherPartsFinset n p`, yielding both the
   multinomial-sum count `SimpleGraph.card_incidentSpanningTree_completeMultipartiteGraphFin` and
   the closed-form power formula
   `SimpleGraph.card_incidentSpanningTree_completeMultipartiteGraphFin_eq_pow`.
3. **Non-confusing equivalences and general product formula**:
   `SimpleGraph.travelGroupoidOnEquivNonConfusingOfIsCompleteMultipartite` and
   `SimpleGraph.simpleTravelGroupoidOnEquivSimpleNonConfusingOfIsCompleteMultipartite` identify all
   (and all simple) travel groupoids on a complete multipartite graph with their non-confusing
   counterparts, giving `SimpleGraph.card_travelGroupoidOn_of_isCompleteMultipartite`.
4. **Enumeration of all travel groupoids on $K_{n_1, \dots, n_l}$**:
   `SimpleGraph.card_travelGroupoidOn_completeMultipartiteGraphFin` proves the multinomial
   product-power formula, accompanied by the closed-form corollary
   `SimpleGraph.card_travelGroupoidOn_completeMultipartiteGraphFin_eq_pow`.
5. **Enumeration of simple travel groupoids on $K_{n_1, \dots, n_l}$**:
   characterizes `SimpleGraph.IsSimpleIncidentTreeSystem` on `completeMultipartiteGraphFin n` by
   within-part shared-path reachability and `firstStep` symmetry, constructs the bijection
   `SimpleGraph.simpleIncidentTreeSystemCompleteMultipartiteEquiv` with upper-triangular cross-part
   choices, and establishes both the multinomial double-product formula
   `SimpleGraph.card_simpleTravelGroupoidOn_completeMultipartiteGraphFin` and the binomial-exponent
   closed form `SimpleGraph.card_simpleTravelGroupoidOn_completeMultipartiteGraphFin_eq_pow`.
6. **Concrete numerical benchmarks**:
   evaluates exact counts of travel groupoids and simple travel groupoids on $K_{2,2}$ (`16` and
   `4`), $K_{2,3}$ (`576` and `24`), $K_{1,2,2}$ (`81` and `9`), edgeless $\overline{K_2}$ (`0` and
   `0`), and complete $K_3$ (`1` and `1`).

## Main declarations

- `SimpleGraph.otherPartsFinset`, `SimpleGraph.mem_otherPartsFinset`,
  `SimpleGraph.card_otherPartsFinset`,
  `SimpleGraph.sum_piAntidiag_multinomial_otherPartsFinset`.
- `SimpleGraph.incidentSpanningTreeCompleteMultipartiteEquiv`,
  `SimpleGraph.card_incidentSpanningTree_completeMultipartiteGraphFin`,
  `SimpleGraph.card_incidentSpanningTree_completeMultipartiteGraphFin_eq_pow`.
- `SimpleGraph.travelGroupoidOnEquivNonConfusingOfIsCompleteMultipartite`,
  `SimpleGraph.simpleTravelGroupoidOnEquivSimpleNonConfusingOfIsCompleteMultipartite`,
  `SimpleGraph.card_travelGroupoidOn_of_isCompleteMultipartite`,
  `SimpleGraph.card_simpleTravelGroupoidOn_of_isCompleteMultipartite`.
- `SimpleGraph.card_travelGroupoidOn_completeMultipartiteGraphFin`,
  `SimpleGraph.card_travelGroupoidOn_completeMultipartiteGraphFin_eq_pow`.
- `SimpleGraph.isSimpleIncidentTreeSystem_completeMultipartiteGraphFin_iff_reachable`,
  `SimpleGraph.isSimpleIncidentTreeSystem_completeMultipartiteGraphFin_iff_firstStep`,
  `SimpleGraph.TravelGroupoidOn.isSimple_completeMultipartiteGraphFin_iff`,
  `SimpleGraph.simpleIncidentTreeSystemCompleteMultipartiteEquiv`,
  `SimpleGraph.simpleTravelGroupoidOnCompleteMultipartiteEquiv`,
  `SimpleGraph.card_simpleTravelGroupoidOn_completeMultipartiteGraphFin`,
  `SimpleGraph.card_simpleTravelGroupoidOn_completeMultipartiteGraphFin_eq_pow`.
- `SimpleGraph.card_travelGroupoidOn_k22`, `SimpleGraph.card_simpleTravelGroupoidOn_k22`,
  `SimpleGraph.card_travelGroupoidOn_k23`, `SimpleGraph.card_simpleTravelGroupoidOn_k23`,
  `SimpleGraph.card_travelGroupoidOn_k122`, `SimpleGraph.card_simpleTravelGroupoidOn_k122`,
  `SimpleGraph.card_travelGroupoidOn_edgeless_two`,
  `SimpleGraph.card_simpleTravelGroupoidOn_edgeless_two`,
  `SimpleGraph.card_travelGroupoidOn_k3`, `SimpleGraph.card_simpleTravelGroupoidOn_k3`.

## Source correspondence

Corresponds to Section 5 (lines 773–899) of `main.tex`
(`arXiv:2412.05510v1`):
- Multinomial notation and cross-part index set (lines 778–792):
  `SimpleGraph.otherPartsFinset`, `SimpleGraph.card_otherPartsFinset`,
  `SimpleGraph.sum_piAntidiag_multinomial_otherPartsFinset`.
- Non-confusing reduction and product decomposition (lines 793–799):
  `SimpleGraph.travelGroupoidOnEquivNonConfusingOfIsCompleteMultipartite`,
  `SimpleGraph.simpleTravelGroupoidOnEquivSimpleNonConfusingOfIsCompleteMultipartite`,
  `SimpleGraph.card_travelGroupoidOn_of_isCompleteMultipartite`.
- Lemma 5.1 (`v`-spanning tree count on $K_{n_1, \dots, n_l}$, lines 801–838):
  `SimpleGraph.incidentSpanningTreeCompleteMultipartiteEquiv`,
  `SimpleGraph.card_incidentSpanningTree_completeMultipartiteGraphFin`,
  `SimpleGraph.card_incidentSpanningTree_completeMultipartiteGraphFin_eq_pow`.
- Theorem 5.2 (total travel-groupoid count on $K_{n_1, \dots, n_l}$, lines 841–860):
  `SimpleGraph.card_travelGroupoidOn_completeMultipartiteGraphFin`,
  `SimpleGraph.card_travelGroupoidOn_completeMultipartiteGraphFin_eq_pow`.
- Theorem 5.3 (simple travel-groupoid count on $K_{n_1, \dots, n_l}$, lines 864–898):
  `SimpleGraph.isSimpleIncidentTreeSystem_completeMultipartiteGraphFin_iff_reachable`,
  `SimpleGraph.isSimpleIncidentTreeSystem_completeMultipartiteGraphFin_iff_firstStep`,
  `SimpleGraph.TravelGroupoidOn.isSimple_completeMultipartiteGraphFin_iff`,
  `SimpleGraph.simpleIncidentTreeSystemCompleteMultipartiteEquiv`,
  `SimpleGraph.simpleTravelGroupoidOnCompleteMultipartiteEquiv`,
  `SimpleGraph.card_simpleTravelGroupoidOn_completeMultipartiteGraphFin`,
  `SimpleGraph.card_simpleTravelGroupoidOn_completeMultipartiteGraphFin_eq_pow`.

-/

public section

namespace Papers.arxiv_2412_05510

open _root_.SimpleGraph
open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Cross-Part Vertex Finset and Multinomial Sum Identity -/

section OtherPartsFinset

/-- The finset of vertices of `completeMultipartiteGraphFin n` lying outside part `p : Fin l`,
i.e. `{ y : Σ q : Fin l, Fin (n q) | y.1 ≠ p }`. -/
@[expose]
def otherPartsFinset {l : ℕ} (n : Fin l → ℕ) (p : Fin l) : Finset (Σ q : Fin l, Fin (n q)) :=
  Finset.univ.filter (fun y ↦ y.1 ≠ p)

/-- Definitional expansion of `SimpleGraph.otherPartsFinset`. -/
theorem otherPartsFinset_def {l : ℕ} (n : Fin l → ℕ) (p : Fin l) :
    otherPartsFinset n p = Finset.univ.filter (fun y ↦ y.1 ≠ p) := rfl

@[simp, grind =]
theorem mem_otherPartsFinset {l : ℕ} {n : Fin l → ℕ} {p : Fin l}
    {y : Σ q : Fin l, Fin (n q)} :
    y ∈ otherPartsFinset n p ↔ y.1 ≠ p := by
  rw [otherPartsFinset_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ y)

/-- Sigma-finset decomposition of `SimpleGraph.otherPartsFinset` over `Finset.univ.erase p`. -/
theorem otherPartsFinset_eq_sigma {l : ℕ} (n : Fin l → ℕ) (p : Fin l) :
    otherPartsFinset n p = (Finset.univ.erase p).sigma (fun _ ↦ Finset.univ) := by
  ext y
  simp [mem_otherPartsFinset]

/-- For a vertex `x` in part `p` (`x.1 = p`), `otherPartsFinset n p` coincides with the neighbor
finset of `x` in `completeMultipartiteGraphFin n`. -/
theorem otherPartsFinset_eq_neighborFinset {l : ℕ} {n : Fin l → ℕ} {p : Fin l}
    {x : Σ q : Fin l, Fin (n q)} (hx : x.1 = p) :
    otherPartsFinset n p = (completeMultipartiteGraphFin n).neighborFinset x := by
  rw [otherPartsFinset_eq_sigma, neighborFinset_completeMultipartiteGraphFin, hx]

/-- The cardinality of `otherPartsFinset n p` equals the sum of the sizes of all parts other than
`p`. -/
theorem card_otherPartsFinset {l : ℕ} (n : Fin l → ℕ) (p : Fin l) :
    (otherPartsFinset n p).card = ∑ q ∈ Finset.univ.erase p, n q := by
  rw [otherPartsFinset_eq_sigma, Finset.card_sigma]
  simp

/-- Summing the multinomial coefficients `Nat.multinomial (otherPartsFinset n p) c` over all weak
compositions `c ∈ Finset.piAntidiag (otherPartsFinset n p) m` yields
`(∑ q ∈ Finset.univ.erase p, n q) ^ m`. -/
theorem sum_piAntidiag_multinomial_otherPartsFinset {l : ℕ} (n : Fin l → ℕ) (p : Fin l)
    (m : ℕ) :
    ∑ c ∈ Finset.piAntidiag (otherPartsFinset n p) m,
      Nat.multinomial (otherPartsFinset n p) c =
      (∑ q ∈ Finset.univ.erase p, n q) ^ m := by
  have hpow := Finset.sum_pow_eq_sum_piAntidiag (otherPartsFinset n p) (fun _ ↦ (1 : ℕ)) m
  simp only [Finset.sum_const, smul_eq_mul, mul_one, one_pow, Finset.prod_const_one,
    card_otherPartsFinset] at hpow
  exact hpow.symm

end OtherPartsFinset

/-! ### 2. Vertex-Incident Spanning Trees on Complete Multipartite Graphs -/

section IncidentSpanningTreeEnumeration

/-- In any `x`-incident spanning tree `T` of `completeMultipartiteGraphFin n` with `x.1 = p`, `x`
is adjacent in `T` to every vertex `z ∈ otherPartsFinset n p`. -/
theorem IncidentSpanningTree.adj_of_mem_otherPartsFinset {l : ℕ} {n : Fin l → ℕ} {p : Fin l}
    {x : Σ q : Fin l, Fin (n q)} (hx : x.1 = p)
    (T : (completeMultipartiteGraphFin n).IncidentSpanningTree x)
    {z : Σ q : Fin l, Fin (n q)} (hz : z ∈ otherPartsFinset n p) :
    T.toSimpleGraph.Adj x z :=
  T.adj_of_adj (completeMultipartiteGraphFin_adj.mpr (hx ▸ (mem_otherPartsFinset.mp hz).symm))

/-- In any `x`-incident spanning tree `T` of `completeMultipartiteGraphFin n`, for every vertex
`y ≠ x` in part `p` (`y.1 = p`), the first step `T.isTree.firstStep y x` from `y` toward `x` lies
in `otherPartsFinset n p`. -/
theorem IncidentSpanningTree.firstStep_mem_otherPartsFinset {l : ℕ} {n : Fin l → ℕ} {p : Fin l}
    {x y : Σ q : Fin l, Fin (n q)} (hy : y.1 = p) (hyx : y ≠ x)
    (T : (completeMultipartiteGraphFin n).IncidentSpanningTree x) :
    T.isTree.firstStep y x ∈ otherPartsFinset n p := by
  have hadj : (completeMultipartiteGraphFin n).Adj y (T.isTree.firstStep y x) :=
    T.le (T.isTree.adj_firstStep hyx)
  rw [completeMultipartiteGraphFin_adj, hy] at hadj
  exact mem_otherPartsFinset.mpr hadj.symm

private def incidentTreeParent {l : ℕ} {n : Fin l → ℕ} {p : Fin l}
    {x : Σ q : Fin l, Fin (n q)}
    (φ : { y : Σ q : Fin l, Fin (n q) // y.1 = p ∧ y ≠ x } → otherPartsFinset n p)
    (u : Σ q : Fin l, Fin (n q)) : Σ q : Fin l, Fin (n q) :=
  if hu : u.1 = p ∧ u ≠ x then (φ ⟨u, hu⟩).1 else x

private lemma incidentTreeParent_of_samePart {l : ℕ} {n : Fin l → ℕ} {p : Fin l}
    {x u : Σ q : Fin l, Fin (n q)}
    (φ : { y : Σ q : Fin l, Fin (n q) // y.1 = p ∧ y ≠ x } → otherPartsFinset n p)
    (hu : u.1 = p ∧ u ≠ x) :
    incidentTreeParent φ u = (φ ⟨u, hu⟩).1 := by
  simp [incidentTreeParent, hu]

private lemma incidentTreeParent_of_fst_ne {l : ℕ} {n : Fin l → ℕ} {p : Fin l}
    {x u : Σ q : Fin l, Fin (n q)}
    (φ : { y : Σ q : Fin l, Fin (n q) // y.1 = p ∧ y ≠ x } → otherPartsFinset n p)
    (hu : u.1 ≠ p) :
    incidentTreeParent φ u = x := by
  simp [incidentTreeParent, hu]

private lemma incidentTreeParent_adj {l : ℕ} {n : Fin l → ℕ} {p : Fin l}
    {x u : Σ q : Fin l, Fin (n q)} (hx : x.1 = p)
    (φ : { y : Σ q : Fin l, Fin (n q) // y.1 = p ∧ y ≠ x } → otherPartsFinset n p)
    (hu : u ≠ x) :
    (completeMultipartiteGraphFin n).Adj u (incidentTreeParent φ u) := by
  by_cases hup : u.1 = p
  · rw [incidentTreeParent_of_samePart φ ⟨hup, hu⟩, completeMultipartiteGraphFin_adj]
    intro heq
    exact mem_otherPartsFinset.mp (φ ⟨u, hup, hu⟩).2 (heq.symm.trans hup)
  · rw [incidentTreeParent_of_fst_ne φ hup, completeMultipartiteGraphFin_adj, hx]
    exact hup

private lemma incidentTreeParent_fst_ne_of_ne_root {l : ℕ} {n : Fin l → ℕ} {p : Fin l}
    {x u : Σ q : Fin l, Fin (n q)}
    (φ : { y : Σ q : Fin l, Fin (n q) // y.1 = p ∧ y ≠ x } → otherPartsFinset n p)
    (hfu : incidentTreeParent φ u ≠ x) :
    (incidentTreeParent φ u).1 ≠ p := by
  by_cases hu : u.1 = p ∧ u ≠ x
  · rw [incidentTreeParent_of_samePart φ hu]
    exact mem_otherPartsFinset.mp (φ ⟨u, hu⟩).2
  · have hfx : incidentTreeParent φ u = x := by simp [incidentTreeParent, hu]
    exact (hfu hfx).elim

private lemma incidentTreeParent_iter_two {l : ℕ} {n : Fin l → ℕ} {p : Fin l}
    {x u : Σ q : Fin l, Fin (n q)}
    (φ : { y : Σ q : Fin l, Fin (n q) // y.1 = p ∧ y ≠ x } → otherPartsFinset n p)
    (hfu : incidentTreeParent φ u ≠ x) :
    incidentTreeParent φ (incidentTreeParent φ u) = x :=
  incidentTreeParent_of_fst_ne φ (incidentTreeParent_fst_ne_of_ne_root φ hfu)

private def incidentTreeGraph {l : ℕ} {n : Fin l → ℕ} {p : Fin l}
    {x : Σ q : Fin l, Fin (n q)}
    (φ : { y : Σ q : Fin l, Fin (n q) // y.1 = p ∧ y ≠ x } → otherPartsFinset n p) :
    SimpleGraph (Σ q : Fin l, Fin (n q)) :=
  SimpleGraph.fromRel (fun a b ↦ a ≠ x ∧ incidentTreeParent φ a = b)

private lemma incidentTreeGraph_adj {l : ℕ} {n : Fin l → ℕ} {p : Fin l}
    {x a b : Σ q : Fin l, Fin (n q)} (hx : x.1 = p)
    (φ : { y : Σ q : Fin l, Fin (n q) // y.1 = p ∧ y ≠ x } → otherPartsFinset n p) :
    (incidentTreeGraph φ).Adj a b ↔
      (a ≠ x ∧ incidentTreeParent φ a = b) ∨ (b ≠ x ∧ incidentTreeParent φ b = a) := by
  rw [incidentTreeGraph, fromRel_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases h with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
  · exact (incidentTreeParent_adj hx φ ha).ne
  · exact (incidentTreeParent_adj hx φ hb).ne.symm

private lemma adj_incidentTreeGraph_parent {l : ℕ} {n : Fin l → ℕ} {p : Fin l}
    {x u : Σ q : Fin l, Fin (n q)} (hx : x.1 = p)
    (φ : { y : Σ q : Fin l, Fin (n q) // y.1 = p ∧ y ≠ x } → otherPartsFinset n p)
    (hu : u ≠ x) :
    (incidentTreeGraph φ).Adj u (incidentTreeParent φ u) :=
  (incidentTreeGraph_adj hx φ).mpr (Or.inl ⟨hu, rfl⟩)

private lemma incidentTreeGraph_le {l : ℕ} {n : Fin l → ℕ} {p : Fin l}
    {x : Σ q : Fin l, Fin (n q)} (hx : x.1 = p)
    (φ : { y : Σ q : Fin l, Fin (n q) // y.1 = p ∧ y ≠ x } → otherPartsFinset n p) :
    incidentTreeGraph φ ≤ completeMultipartiteGraphFin n := by
  intro a b hadj
  rcases (incidentTreeGraph_adj hx φ).mp hadj with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
  · exact incidentTreeParent_adj hx φ ha
  · exact (incidentTreeParent_adj hx φ hb).symm

private lemma incidentTreeGraph_adj_of_adj {l : ℕ} {n : Fin l → ℕ} {p : Fin l}
    {x u : Σ q : Fin l, Fin (n q)} (hx : x.1 = p)
    (φ : { y : Σ q : Fin l, Fin (n q) // y.1 = p ∧ y ≠ x } → otherPartsFinset n p)
    (hadj : (completeMultipartiteGraphFin n).Adj x u) :
    (incidentTreeGraph φ).Adj x u := by
  have hup : u.1 ≠ p := by
    rw [completeMultipartiteGraphFin_adj, hx] at hadj
    exact hadj.symm
  exact (incidentTreeGraph_adj hx φ).mpr
    (Or.inr ⟨hadj.ne.symm, incidentTreeParent_of_fst_ne φ hup⟩)

private lemma connected_incidentTreeGraph {l : ℕ} {n : Fin l → ℕ} {p : Fin l}
    {x : Σ q : Fin l, Fin (n q)} (hx : x.1 = p)
    (φ : { y : Σ q : Fin l, Fin (n q) // y.1 = p ∧ y ≠ x } → otherPartsFinset n p) :
    (incidentTreeGraph φ).Connected := by
  have : Nonempty (Σ q : Fin l, Fin (n q)) := ⟨x⟩
  have hreach : ∀ u, (incidentTreeGraph φ).Reachable u x := fun u ↦ by
    obtain rfl | hux := eq_or_ne u x
    · exact Reachable.rfl
    · have hadj₁ := adj_incidentTreeGraph_parent hx φ hux
      by_cases hfu : incidentTreeParent φ u = x
      · rw [hfu] at hadj₁
        exact hadj₁.reachable
      · have hadj₂ : (incidentTreeGraph φ).Adj (incidentTreeParent φ u) x := by
          have h := adj_incidentTreeGraph_parent hx φ hfu
          rwa [incidentTreeParent_iter_two φ hfu] at h
        exact hadj₁.reachable.trans hadj₂.reachable
  exact Connected.mk fun u v ↦ (hreach u).trans (hreach v).symm

private noncomputable def incidentTreeGraphEdgeEquiv {l : ℕ} {n : Fin l → ℕ} {p : Fin l}
    {x : Σ q : Fin l, Fin (n q)} (hx : x.1 = p)
    (φ : { y : Σ q : Fin l, Fin (n q) // y.1 = p ∧ y ≠ x } → otherPartsFinset n p) :
    { u : Σ q : Fin l, Fin (n q) // u ≠ x } ≃ (incidentTreeGraph φ).edgeSet := by
  refine Equiv.ofBijective
    (fun u ↦ ⟨s(u.1, incidentTreeParent φ u.1),
      (incidentTreeGraph φ).mem_edgeSet.mpr (adj_incidentTreeGraph_parent hx φ u.2)⟩)
    ⟨?_, ?_⟩
  · rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
    apply Subtype.ext
    rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp heq) with ⟨h, _⟩ | ⟨rfl, h2⟩
    · exact h
    · exact (hu₂ (h2.symm.trans (incidentTreeParent_iter_two φ hu₁))).elim
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      rcases ((incidentTreeGraph φ).mem_edgeSet.trans (incidentTreeGraph_adj hx φ)).mp he with
        ⟨ha, rfl⟩ | ⟨hb, rfl⟩
      · exact ⟨⟨a, ha⟩, rfl⟩
      · exact ⟨⟨b, hb⟩, Subtype.ext Sym2.eq_swap⟩

private lemma isTree_incidentTreeGraph {l : ℕ} {n : Fin l → ℕ} {p : Fin l}
    {x : Σ q : Fin l, Fin (n q)} (hx : x.1 = p)
    (φ : { y : Σ q : Fin l, Fin (n q) // y.1 = p ∧ y ≠ x } → otherPartsFinset n p) :
    (incidentTreeGraph φ).IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨connected_incidentTreeGraph hx φ, ?_⟩
  rw [Nat.card_congr (incidentTreeGraphEdgeEquiv hx φ).symm, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨x⟩)]

private lemma eq_of_isTree_of_le {V : Type*} {H₁ H₂ : SimpleGraph V}
    (h₁ : H₁.IsTree) (h₂ : H₂.IsTree) (hle : H₁ ≤ H₂) : H₁ = H₂ := by
  refine le_antisymm hle fun u v hadj ↦ ?_
  let q := h₁.uniquePath u v
  have hq : (q.mapLe hle).IsPath := (h₁.uniquePath_isPath u v).mapLe hle
  have heq : q.mapLe hle = Walk.cons hadj Walk.nil :=
    (h₂.uniquePath_eq_of_isPath hq).trans
      (h₂.uniquePath_eq_of_isPath (Walk.IsPath.of_adj hadj)).symm
  have hlen : q.length = 1 := by
    simpa using congrArg Walk.length heq
  exact q.adj_of_length_eq_one hlen

/-- Explicit bijection between `x`-incident spanning trees of `completeMultipartiteGraphFin n` (for
`x` in part `p`, i.e. `x.1 = p`) and parent assignments from the remaining vertices
`{ y // y.1 = p ∧ y ≠ x }` of part `p` to `otherPartsFinset n p`. -/
noncomputable def incidentSpanningTreeCompleteMultipartiteEquiv {l : ℕ} {n : Fin l → ℕ}
    {p : Fin l} {x : Σ q : Fin l, Fin (n q)} (hx : x.1 = p) :
    (completeMultipartiteGraphFin n).IncidentSpanningTree x ≃
      ({ y : Σ q : Fin l, Fin (n q) // y.1 = p ∧ y ≠ x } → otherPartsFinset n p) where
  toFun T y :=
    ⟨T.isTree.firstStep y.1 x, IncidentSpanningTree.firstStep_mem_otherPartsFinset y.2.1 y.2.2 T⟩
  invFun φ := ⟨⟨incidentTreeGraph φ, incidentTreeGraph_le hx φ, isTree_incidentTreeGraph hx φ⟩,
    incidentTreeGraph_adj_of_adj hx φ⟩
  left_inv T := by
    apply IncidentSpanningTree.ext
    refine eq_of_isTree_of_le (isTree_incidentTreeGraph hx _) T.isTree fun a b hadj ↦ ?_
    suffices hstep : ∀ u : Σ q : Fin l, Fin (n q), u ≠ x →
        T.toSimpleGraph.Adj u
          (incidentTreeParent (fun y ↦ ⟨T.isTree.firstStep y.1 x,
            IncidentSpanningTree.firstStep_mem_otherPartsFinset y.2.1 y.2.2 T⟩) u) by
      rcases (incidentTreeGraph_adj hx _).mp hadj with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
      · exact hstep a ha
      · exact (hstep b hb).symm
    intro u hux
    by_cases hup : u.1 = p
    · rw [incidentTreeParent_of_samePart _ ⟨hup, hux⟩]
      exact T.isTree.adj_firstStep hux
    · rw [incidentTreeParent_of_fst_ne _ hup]
      exact (IncidentSpanningTree.adj_of_mem_otherPartsFinset hx T
        (mem_otherPartsFinset.mpr hup)).symm
  right_inv φ := by
    funext y
    apply Subtype.ext
    dsimp only
    let z := (φ y).1
    have hz : z.1 ≠ p := mem_otherPartsFinset.mp (φ y).2
    have hzx : z ≠ x := fun h ↦ hz (h ▸ hx)
    have hadj₁ : (incidentTreeGraph φ).Adj y.1 z := by
      have h := adj_incidentTreeGraph_parent hx φ y.2.2
      rwa [incidentTreeParent_of_samePart φ y.2] at h
    have hadj₂ : (incidentTreeGraph φ).Adj z x := by
      have h := adj_incidentTreeGraph_parent hx φ hzx
      rwa [incidentTreeParent_of_fst_ne φ hz] at h
    let q : (incidentTreeGraph φ).Walk y.1 x := Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil)
    have hq : q.IsPath := by
      rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
      simp [hzx, hadj₁.ne, y.2.2]
    simpa [q] using (isTree_incidentTreeGraph hx φ).firstStep_eq_getVert_of_isPath hq

@[simp, grind =]
theorem incidentSpanningTreeCompleteMultipartiteEquiv_apply_coe {l : ℕ} {n : Fin l → ℕ}
    {p : Fin l} {x : Σ q : Fin l, Fin (n q)} (hx : x.1 = p)
    (T : (completeMultipartiteGraphFin n).IncidentSpanningTree x)
    (y : { y : Σ q : Fin l, Fin (n q) // y.1 = p ∧ y ≠ x }) :
    ((incidentSpanningTreeCompleteMultipartiteEquiv hx T) y).1 = T.isTree.firstStep y.1 x := by
  rfl

/-- Equivalence between `{ j : Fin (n p) // j ≠ i }` and the vertices of
`Σ q : Fin l, Fin (n q)` in part `p` distinct from `⟨p, i⟩`. -/
@[expose]
def samePartNeEquiv {l : ℕ} (n : Fin l → ℕ) (p : Fin l) (i : Fin (n p)) :
    { j : Fin (n p) // j ≠ i } ≃
      { y : Σ q : Fin l, Fin (n q) // y.1 = p ∧ y ≠ ⟨p, i⟩ } where
  toFun j := ⟨⟨p, j.1⟩, rfl, fun h ↦ j.2 (heq_iff_eq.mp (Sigma.mk.inj_iff.mp h).2)⟩
  invFun
    | ⟨⟨_, j⟩, rfl, hne⟩ => ⟨j, fun hj ↦ hne (congrArg (Sigma.mk p) hj)⟩
  left_inv _ := rfl
  right_inv
    | ⟨⟨_, _⟩, rfl, _⟩ => rfl

@[simp, grind =]
theorem samePartNeEquiv_apply_coe {l : ℕ} (n : Fin l → ℕ) (p : Fin l) (i : Fin (n p))
    (j : { j : Fin (n p) // j ≠ i }) :
    ((samePartNeEquiv n p i) j).1 = ⟨p, j.1⟩ := rfl

private lemma card_samePartNe {l : ℕ} {n : Fin l → ℕ} {p : Fin l}
    {x : Σ q : Fin l, Fin (n q)} (hx : x.1 = p) :
    Fintype.card { y : Σ q : Fin l, Fin (n q) // y.1 = p ∧ y ≠ x } = n p - 1 := by
  rcases x with ⟨q, i⟩
  dsimp only at hx
  subst hx
  rw [Fintype.card_congr (samePartNeEquiv n q i).symm, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Fintype.card_fin]

/-- Closed-form count of `x`-incident spanning trees on $K_{n_1, \dots, n_l}$ for `x` in part `p`
(`x.1 = p`): `|S_G(x)| = (∑ q ∈ Finset.univ.erase p, n q) ^ (n p - 1)`. -/
theorem card_incidentSpanningTree_completeMultipartiteGraphFin_eq_pow {l : ℕ} {n : Fin l → ℕ}
    {p : Fin l} {x : Σ q : Fin l, Fin (n q)} (hx : x.1 = p) :
    Fintype.card ((completeMultipartiteGraphFin n).IncidentSpanningTree x) =
      (∑ q ∈ Finset.univ.erase p, n q) ^ (n p - 1) := by
  rw [Fintype.card_congr (incidentSpanningTreeCompleteMultipartiteEquiv hx), Fintype.card_fun,
    Fintype.card_coe, card_otherPartsFinset, card_samePartNe hx]

/-- Multinomial-sum count of `x`-incident spanning trees on $K_{n_1, \dots, n_l}$ for `x` in part
`p` (`x.1 = p`). -/
theorem card_incidentSpanningTree_completeMultipartiteGraphFin {l : ℕ} {n : Fin l → ℕ}
    {p : Fin l} {x : Σ q : Fin l, Fin (n q)} (hx : x.1 = p) :
    Fintype.card ((completeMultipartiteGraphFin n).IncidentSpanningTree x) =
      ∑ m ∈ Finset.piAntidiag (otherPartsFinset n p) (n p - 1),
        Nat.multinomial (otherPartsFinset n p) m := by
  rw [card_incidentSpanningTree_completeMultipartiteGraphFin_eq_pow hx,
    ← sum_piAntidiag_multinomial_otherPartsFinset]

end IncidentSpanningTreeEnumeration

/-! ### 3. Non-Confusing Equivalences on Complete Multipartite Graphs -/

section NonConfusingEquiv

/-- On any complete multipartite graph `G`, every bundled travel groupoid is non-confusing, giving
a canonical equivalence `G.TravelGroupoidOn ≃ G.NonConfusingTravelGroupoidOn`. -/
@[expose]
def travelGroupoidOnEquivNonConfusingOfIsCompleteMultipartite {V : Type*} {G : SimpleGraph V}
    (hG : G.IsCompleteMultipartite) :
    G.TravelGroupoidOn ≃ G.NonConfusingTravelGroupoidOn where
  toFun T := ⟨T, TravelGroupoidOn.isNonConfusing_of_isCompleteMultipartite hG T⟩
  invFun T := T.1
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem travelGroupoidOnEquivNonConfusingOfIsCompleteMultipartite_apply_coe {V : Type*}
    {G : SimpleGraph V} (hG : G.IsCompleteMultipartite) (T : G.TravelGroupoidOn) :
    (travelGroupoidOnEquivNonConfusingOfIsCompleteMultipartite hG T).1 = T := rfl

@[simp, grind =]
theorem travelGroupoidOnEquivNonConfusingOfIsCompleteMultipartite_symm_apply {V : Type*}
    {G : SimpleGraph V} (hG : G.IsCompleteMultipartite) (T : G.NonConfusingTravelGroupoidOn) :
    (travelGroupoidOnEquivNonConfusingOfIsCompleteMultipartite hG).symm T = T.1 := rfl

/-- On any complete multipartite graph `G`, every simple travel groupoid is automatically
non-confusing, giving `G.SimpleTravelGroupoidOn ≃ G.SimpleNonConfusingTravelGroupoidOn`. -/
@[expose]
def simpleTravelGroupoidOnEquivSimpleNonConfusingOfIsCompleteMultipartite {V : Type*}
    {G : SimpleGraph V} (hG : G.IsCompleteMultipartite) :
    G.SimpleTravelGroupoidOn ≃ G.SimpleNonConfusingTravelGroupoidOn where
  toFun T := ⟨T.1, T.2, TravelGroupoidOn.isNonConfusing_of_isCompleteMultipartite hG T.1⟩
  invFun T := ⟨T.1, T.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem simpleTravelGroupoidOnEquivSimpleNonConfusing_apply_coe {V : Type*}
    {G : SimpleGraph V} (hG : G.IsCompleteMultipartite) (T : G.SimpleTravelGroupoidOn) :
    (simpleTravelGroupoidOnEquivSimpleNonConfusingOfIsCompleteMultipartite hG T).1 = T.1 := rfl

@[simp, grind =]
theorem simpleTravelGroupoidOnEquivSimpleNonConfusing_symm_apply_coe {V : Type*}
    {G : SimpleGraph V} (hG : G.IsCompleteMultipartite)
    (T : G.SimpleNonConfusingTravelGroupoidOn) :
    ((simpleTravelGroupoidOnEquivSimpleNonConfusingOfIsCompleteMultipartite hG).symm T).1 = T.1 :=
  rfl

/-- On a finite complete multipartite graph `G`, the number of travel groupoids on `G` equals the
product over all vertices `x : V` of the number of `x`-incident spanning trees of `G`. -/
theorem card_travelGroupoidOn_of_isCompleteMultipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsCompleteMultipartite) :
    Fintype.card G.TravelGroupoidOn = ∏ x : V, Fintype.card (G.IncidentSpanningTree x) := by
  rw [Fintype.card_congr (travelGroupoidOnEquivNonConfusingOfIsCompleteMultipartite hG),
    card_nonConfusingTravelGroupoidOn]

/-- On a finite complete multipartite graph `G`, the number of simple travel groupoids on `G`
equals the number of simple incident spanning-tree systems `G.SimpleIncidentTreeSystem`. -/
theorem card_simpleTravelGroupoidOn_of_isCompleteMultipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsCompleteMultipartite) :
    Fintype.card G.SimpleTravelGroupoidOn = Fintype.card G.SimpleIncidentTreeSystem := by
  rw [Fintype.card_congr
      (simpleTravelGroupoidOnEquivSimpleNonConfusingOfIsCompleteMultipartite hG),
    card_simpleNonConfusingTravelGroupoidOn]

end NonConfusingEquiv

/-! ### 4. Total Number of Travel Groupoids on $K_{n_1, \dots, n_l}$ -/

section TotalEnumeration

/-- Multinomial product-power formula for the number of travel groupoids on the complete
multipartite graph $K_{n_1, \dots, n_l}$ (`completeMultipartiteGraphFin n`). -/
theorem card_travelGroupoidOn_completeMultipartiteGraphFin {l : ℕ} (n : Fin l → ℕ) :
    Fintype.card (completeMultipartiteGraphFin n).TravelGroupoidOn =
      ∏ p : Fin l,
        (∑ m ∈ Finset.piAntidiag (otherPartsFinset n p) (n p - 1),
          Nat.multinomial (otherPartsFinset n p) m) ^ n p := by
  rw [card_travelGroupoidOn_of_isCompleteMultipartite
      (completeMultipartiteGraph.isCompleteMultipartite _),
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hconst : ∀ i : Fin (n p),
      Fintype.card ((completeMultipartiteGraphFin n).IncidentSpanningTree ⟨p, i⟩) =
        ∑ m ∈ Finset.piAntidiag (otherPartsFinset n p) (n p - 1),
          Nat.multinomial (otherPartsFinset n p) m :=
    fun i ↦ card_incidentSpanningTree_completeMultipartiteGraphFin (x := ⟨p, i⟩) rfl
  simp [hconst]

/-- Closed-form power formula for the number of travel groupoids on $K_{n_1, \dots, n_l}$:
`∏ p : Fin l, ((∑ q ∈ Finset.univ.erase p, n q) ^ (n p - 1)) ^ n p`. -/
theorem card_travelGroupoidOn_completeMultipartiteGraphFin_eq_pow {l : ℕ} (n : Fin l → ℕ) :
    Fintype.card (completeMultipartiteGraphFin n).TravelGroupoidOn =
      ∏ p : Fin l, ((∑ q ∈ Finset.univ.erase p, n q) ^ (n p - 1)) ^ n p := by
  rw [card_travelGroupoidOn_completeMultipartiteGraphFin]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [sum_piAntidiag_multinomial_otherPartsFinset]

end TotalEnumeration

/-! ### 5. Number of Simple Travel Groupoids on $K_{n_1, \dots, n_l}$ -/

section SimpleEnumeration

/-- For any family `S` of vertex-incident spanning trees of `completeMultipartiteGraphFin n`, two
vertices `u` and `v` in distinct parts (`u.1 ≠ v.1`) share the common edge `s(u, v)` in
`(S u).toSimpleGraph ⊓ (S v).toSimpleGraph`. -/
theorem adj_inf_incidentSpanningTree_of_fst_ne {l : ℕ} {n : Fin l → ℕ}
    (S : ∀ v : Σ q : Fin l, Fin (n q), (completeMultipartiteGraphFin n).IncidentSpanningTree v)
    {u v : Σ q : Fin l, Fin (n q)} (huv : u.1 ≠ v.1) :
    ((S u).toSimpleGraph ⊓ (S v).toSimpleGraph).Adj u v := by
  have hadj : (completeMultipartiteGraphFin n).Adj u v := completeMultipartiteGraphFin_adj.mpr huv
  exact ⟨(S u).adj_of_adj hadj, ((S v).adj_of_adj hadj.symm).symm⟩

/-- On `completeMultipartiteGraphFin n`, an incident spanning-tree family `S` forms a simple tree
system (`IsSimpleIncidentTreeSystem S`) if and only if for every part `p : Fin l` and all
`i, j : Fin (n p)`, `⟨p, i⟩` and `⟨p, j⟩` are reachable in
`(S ⟨p, i⟩).toSimpleGraph ⊓ (S ⟨p, j⟩).toSimpleGraph`. -/
theorem isSimpleIncidentTreeSystem_completeMultipartiteGraphFin_iff_reachable {l : ℕ}
    {n : Fin l → ℕ}
    {S : ∀ v : Σ q : Fin l, Fin (n q), (completeMultipartiteGraphFin n).IncidentSpanningTree v} :
    IsSimpleIncidentTreeSystem S ↔
      ∀ (p : Fin l) (i j : Fin (n p)),
        ((S ⟨p, i⟩).toSimpleGraph ⊓ (S ⟨p, j⟩).toSimpleGraph).Reachable ⟨p, i⟩ ⟨p, j⟩ := by
  rw [isSimpleIncidentTreeSystem_iff_reachable]
  refine ⟨fun h p i j ↦ h ⟨p, i⟩ ⟨p, j⟩, fun h ⟨p, i⟩ ⟨q, j⟩ ↦ ?_⟩
  by_cases hpq : p = q
  · subst hpq
    exact h p i j
  · exact (adj_inf_incidentSpanningTree_of_fst_ne S hpq).reachable

private lemma twoStepPath_samePart {l : ℕ} {n : Fin l → ℕ} {p : Fin l} {i j : Fin (n p)}
    (hij : i ≠ j)
    (T : (completeMultipartiteGraphFin n).IncidentSpanningTree ⟨p, i⟩) :
    ∃ (hadj₁ : T.toSimpleGraph.Adj ⟨p, i⟩ (T.isTree.firstStep ⟨p, j⟩ ⟨p, i⟩))
      (hadj₂ : T.toSimpleGraph.Adj (T.isTree.firstStep ⟨p, j⟩ ⟨p, i⟩) ⟨p, j⟩),
      (Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil)).IsPath := by
  have huv : (⟨p, i⟩ : Σ q : Fin l, Fin (n q)) ≠ ⟨p, j⟩ := fun h ↦
    hij (heq_iff_eq.mp (Sigma.mk.inj_iff.mp h).2)
  have hz_mem : T.isTree.firstStep ⟨p, j⟩ ⟨p, i⟩ ∈ otherPartsFinset n p :=
    IncidentSpanningTree.firstStep_mem_otherPartsFinset rfl huv.symm T
  have hadj₁ : T.toSimpleGraph.Adj ⟨p, i⟩ (T.isTree.firstStep ⟨p, j⟩ ⟨p, i⟩) :=
    IncidentSpanningTree.adj_of_mem_otherPartsFinset rfl T hz_mem
  have hadj₂ : T.toSimpleGraph.Adj (T.isTree.firstStep ⟨p, j⟩ ⟨p, i⟩) ⟨p, j⟩ :=
    (T.isTree.adj_firstStep huv.symm).symm
  refine ⟨hadj₁, hadj₂, ?_⟩
  rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
  simp [hadj₂.ne, hadj₁.ne, huv]

/-- Within a single part `p`, two distinct vertices `⟨p, i⟩` and `⟨p, j⟩` (`i ≠ j`) are connected
by a path in `(S ⟨p, i⟩).toSimpleGraph ⊓ (S ⟨p, j⟩).toSimpleGraph` if and only if
`(S ⟨p, i⟩).isTree.firstStep ⟨p, j⟩ ⟨p, i⟩ = (S ⟨p, j⟩).isTree.firstStep ⟨p, i⟩ ⟨p, j⟩`. -/
theorem reachable_inf_samePart_iff_firstStep_eq {l : ℕ} {n : Fin l → ℕ}
    (S : ∀ v : Σ q : Fin l, Fin (n q), (completeMultipartiteGraphFin n).IncidentSpanningTree v)
    {p : Fin l} {i j : Fin (n p)} (hij : i ≠ j) :
    ((S ⟨p, i⟩).toSimpleGraph ⊓ (S ⟨p, j⟩).toSimpleGraph).Reachable ⟨p, i⟩ ⟨p, j⟩ ↔
      (S ⟨p, i⟩).isTree.firstStep ⟨p, j⟩ ⟨p, i⟩ =
        (S ⟨p, j⟩).isTree.firstStep ⟨p, i⟩ ⟨p, j⟩ := by
  obtain ⟨hadj₁, hadj₂, hp_i⟩ := twoStepPath_samePart hij (S ⟨p, i⟩)
  obtain ⟨hadj₁', hadj₂', _⟩ := twoStepPath_samePart hij.symm (S ⟨p, j⟩)
  refine ⟨fun hreach ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨q, hq⟩ := hreach.exists_isPath
    have hqi : q.mapLe inf_le_left = Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil) :=
      ((S ⟨p, i⟩).isTree.uniquePath_eq_of_isPath (hq.mapLe inf_le_left)).trans
        ((S ⟨p, i⟩).isTree.uniquePath_eq_of_isPath hp_i).symm
    have hget_i : q.getVert 1 = (S ⟨p, i⟩).isTree.firstStep ⟨p, j⟩ ⟨p, i⟩ := by
      simpa using congrArg (fun w ↦ w.getVert 1) hqi
    have hget_j : (S ⟨p, j⟩).isTree.firstStep ⟨p, i⟩ ⟨p, j⟩ = q.getVert 1 := by
      simpa using (S ⟨p, j⟩).isTree.firstStep_eq_getVert_of_isPath (hq.mapLe inf_le_right)
    exact hget_i.symm.trans hget_j.symm
  · have hadj_inf₁ :
        ((S ⟨p, i⟩).toSimpleGraph ⊓ (S ⟨p, j⟩).toSimpleGraph).Adj ⟨p, i⟩
          ((S ⟨p, i⟩).isTree.firstStep ⟨p, j⟩ ⟨p, i⟩) :=
      ⟨hadj₁, heq.symm ▸ hadj₂'.symm⟩
    have hadj_inf₂ :
        ((S ⟨p, i⟩).toSimpleGraph ⊓ (S ⟨p, j⟩).toSimpleGraph).Adj
          ((S ⟨p, i⟩).isTree.firstStep ⟨p, j⟩ ⟨p, i⟩) ⟨p, j⟩ :=
      ⟨hadj₂, heq.symm ▸ hadj₁'.symm⟩
    exact hadj_inf₁.reachable.trans hadj_inf₂.reachable

/-- First-step symmetry characterization of `IsSimpleIncidentTreeSystem` on
`completeMultipartiteGraphFin n`. -/
theorem isSimpleIncidentTreeSystem_completeMultipartiteGraphFin_iff_firstStep {l : ℕ}
    {n : Fin l → ℕ}
    {S : ∀ v : Σ q : Fin l, Fin (n q), (completeMultipartiteGraphFin n).IncidentSpanningTree v} :
    IsSimpleIncidentTreeSystem S ↔
      ∀ (p : Fin l) (i j : Fin (n p)), i ≠ j →
        (S ⟨p, i⟩).isTree.firstStep ⟨p, j⟩ ⟨p, i⟩ =
          (S ⟨p, j⟩).isTree.firstStep ⟨p, i⟩ ⟨p, j⟩ := by
  rw [isSimpleIncidentTreeSystem_completeMultipartiteGraphFin_iff_reachable]
  refine ⟨fun h p i j hij ↦ (reachable_inf_samePart_iff_firstStep_eq S hij).mp (h p i j),
    fun h p i j ↦ ?_⟩
  obtain rfl | hij := eq_or_ne i j
  · exact Reachable.rfl
  · exact (reachable_inf_samePart_iff_firstStep_eq S hij).mpr (h p i j hij)

/-- A travel groupoid `T` on `completeMultipartiteGraphFin n` is simple if and only if it is
symmetric on distinct vertices within every part: `T ⟨p, i⟩ ⟨p, j⟩ = T ⟨p, j⟩ ⟨p, i⟩` whenever
`i ≠ j`. -/
theorem TravelGroupoidOn.isSimple_completeMultipartiteGraphFin_iff {l : ℕ} {n : Fin l → ℕ}
    (T : (completeMultipartiteGraphFin n).TravelGroupoidOn) :
    T.IsSimple ↔
      ∀ (p : Fin l) (i j : Fin (n p)), i ≠ j → T ⟨p, i⟩ ⟨p, j⟩ = T ⟨p, j⟩ ⟨p, i⟩ := by
  have hnc : T.IsNonConfusing :=
    TravelGroupoidOn.isNonConfusing_of_isCompleteMultipartite
      (completeMultipartiteGraph.isCompleteMultipartite _) T
  have hfs : ∀ a b : Σ q : Fin l, Fin (n q),
      (nonConfusingTravelGroupoidOnEquiv (completeMultipartiteGraphFin n) ⟨T, hnc⟩
        b).isTree.firstStep a b = T a b :=
    fun a b ↦ T.firstStep_treeGraph hnc a b
  rw [isSimple_iff_isSimpleIncidentTreeSystem ⟨T, hnc⟩,
    isSimpleIncidentTreeSystem_completeMultipartiteGraphFin_iff_firstStep]
  simp only [hfs]
  exact ⟨fun h p i j hij ↦ (h p i j hij).symm, fun h p i j hij ↦ (h p i j hij).symm⟩

private noncomputable def allIncidentTreesEquiv {l : ℕ} (n : Fin l → ℕ) :
    (∀ v : Σ q : Fin l, Fin (n q), (completeMultipartiteGraphFin n).IncidentSpanningTree v) ≃
      (∀ (p : Fin l) (j : Fin (n p)),
        { i : Fin (n p) // i ≠ j } → otherPartsFinset n p) :=
  (Equiv.piCurry fun p j ↦ (completeMultipartiteGraphFin n).IncidentSpanningTree ⟨p, j⟩).trans
    (Equiv.piCongrRight fun p ↦ Equiv.piCongrRight fun j ↦
      (incidentSpanningTreeCompleteMultipartiteEquiv (x := ⟨p, j⟩) rfl).trans
        (Equiv.arrowCongr (samePartNeEquiv n p j).symm (Equiv.refl (otherPartsFinset n p))))

private lemma allIncidentTreesEquiv_apply_coe {l : ℕ} {n : Fin l → ℕ}
    (S : ∀ v : Σ q : Fin l, Fin (n q), (completeMultipartiteGraphFin n).IncidentSpanningTree v)
    (p : Fin l) (j : Fin (n p)) (i : { i : Fin (n p) // i ≠ j }) :
    (allIncidentTreesEquiv n S p j i).1 =
      (S ⟨p, j⟩).isTree.firstStep ⟨p, i.1⟩ ⟨p, j⟩ :=
  rfl

private def symmetricOffDiagEquivUpperTriangular {l : ℕ} (n : Fin l → ℕ) :
    { ψ : ∀ (p : Fin l) (j : Fin (n p)), { i : Fin (n p) // i ≠ j } → otherPartsFinset n p //
        ∀ (p : Fin l) (i j : Fin (n p)) (hij : i ≠ j),
          ψ p i ⟨j, hij.symm⟩ = ψ p j ⟨i, hij⟩ } ≃
      (∀ (p : Fin l) (i : Fin (n p)), { j : Fin (n p) // i < j } → otherPartsFinset n p) where
  toFun ψ p i j := ψ.1 p j.1 ⟨i, ne_of_lt j.2⟩
  invFun ω :=
    ⟨fun p j i ↦
      if hlt : i.1 < j then ω p i.1 ⟨j, hlt⟩
      else ω p j ⟨i.1, lt_of_le_of_ne (not_lt.mp hlt) i.2.symm⟩,
     fun p i j hij ↦ by
      by_cases hlt : i < j
      · have hnot : ¬ j < i := lt_asymm hlt
        simp [hlt, hnot]
      · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) hij.symm
        simp [hlt, hgt]⟩
  left_inv ψ := by
    apply Subtype.ext
    funext p j i
    dsimp only
    split_ifs with hlt
    · rfl
    · exact ψ.2 p i.1 j i.2
  right_inv ω := by
    funext p i j
    simp [j.2]

/-- Explicit bijection between simple incident spanning-tree systems on
`completeMultipartiteGraphFin n` and upper-triangular cross-part vertex choices
`∀ (p : Fin l) (i : Fin (n p)), { j : Fin (n p) // i < j } → otherPartsFinset n p`. -/
noncomputable def simpleIncidentTreeSystemCompleteMultipartiteEquiv {l : ℕ} (n : Fin l → ℕ) :
    (completeMultipartiteGraphFin n).SimpleIncidentTreeSystem ≃
      (∀ (p : Fin l) (i : Fin (n p)),
        { j : Fin (n p) // i < j } → otherPartsFinset n p) := by
  refine (Equiv.subtypeEquiv (allIncidentTreesEquiv n) ?_).trans
    (symmetricOffDiagEquivUpperTriangular n)
  intro S
  rw [isSimpleIncidentTreeSystem_completeMultipartiteGraphFin_iff_firstStep]
  refine ⟨fun h p i j hij ↦ Subtype.ext (by
      rw [allIncidentTreesEquiv_apply_coe, allIncidentTreesEquiv_apply_coe]
      exact h p i j hij),
    fun h p i j hij ↦ by
      simpa only [allIncidentTreesEquiv_apply_coe] using congrArg Subtype.val (h p i j hij)⟩

/-- Explicit bijection between simple travel groupoids on `completeMultipartiteGraphFin n` and
upper-triangular cross-part vertex choices
`∀ (p : Fin l) (i : Fin (n p)), { j : Fin (n p) // i < j } → otherPartsFinset n p`. -/
noncomputable def simpleTravelGroupoidOnCompleteMultipartiteEquiv {l : ℕ} (n : Fin l → ℕ) :
    (completeMultipartiteGraphFin n).SimpleTravelGroupoidOn ≃
      (∀ (p : Fin l) (i : Fin (n p)),
        { j : Fin (n p) // i < j } → otherPartsFinset n p) :=
  (simpleTravelGroupoidOnEquivSimpleNonConfusingOfIsCompleteMultipartite
      (completeMultipartiteGraph.isCompleteMultipartite _)).trans <|
    (simpleNonConfusingTravelGroupoidOnEquiv (completeMultipartiteGraphFin n)).trans
      (simpleIncidentTreeSystemCompleteMultipartiteEquiv n)

private def finUpperEquiv {m : ℕ} (i : Fin m) :
    { j : Fin m // i < j } ≃ Fin (m - (i.val + 1)) where
  toFun j := ⟨j.1.val - (i.val + 1), by omega⟩
  invFun t := ⟨⟨i.val + 1 + t.val, by omega⟩, by simp only [Fin.lt_def]; omega⟩
  left_inv j := by
    ext
    dsimp only
    have hj : i.val < j.1.val := j.2
    omega
  right_inv t := by
    ext
    dsimp only
    omega

private lemma prod_fin_eq_prod_Icc (m : ℕ) (f : ℕ → ℕ) :
    (∏ i : Fin m, f (m - (i.val + 1))) = ∏ k ∈ Finset.Icc 1 m, f (m - k) := by
  refine Finset.prod_bij (fun (i : Fin m) _ ↦ i.val + 1) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i₁ _ i₂ _ heq
    exact Fin.ext (by omega)
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
    exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by simp only; omega⟩
  · intro _ _
    rfl

private lemma sum_fin_sub_succ_eq_choose_two :
    ∀ m : ℕ, (∑ i : Fin m, (m - (i.val + 1))) = m.choose 2
  | 0 => rfl
  | m + 1 => by
    rw [Fin.sum_univ_succ, Nat.choose_succ_succ, Nat.choose_one_right,
      ← sum_fin_sub_succ_eq_choose_two m]
    simp only [Fin.val_zero, Fin.val_succ, zero_add]
    have hcongr : (∑ x : Fin m, (m + 1 - (x.val + 1 + 1))) = ∑ x : Fin m, (m - (x.val + 1)) :=
      Finset.sum_congr rfl fun x _ ↦ by omega
    rw [hcongr]
    omega

/-- Multinomial double-product formula for the number of simple travel groupoids on the complete
multipartite graph $K_{n_1, \dots, n_l}$ (`completeMultipartiteGraphFin n`). -/
theorem card_simpleTravelGroupoidOn_completeMultipartiteGraphFin {l : ℕ} (n : Fin l → ℕ) :
    Fintype.card (completeMultipartiteGraphFin n).SimpleTravelGroupoidOn =
      ∏ p : Fin l, ∏ k ∈ Finset.Icc 1 (n p),
        ∑ m ∈ Finset.piAntidiag (otherPartsFinset n p) (n p - k),
          Nat.multinomial (otherPartsFinset n p) m := by
  rw [Fintype.card_congr (simpleTravelGroupoidOnCompleteMultipartiteEquiv n), Fintype.card_pi]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Fintype.card_pi]
  have hstep :
      (∏ i : Fin (n p),
        Fintype.card ({ j : Fin (n p) // i < j } → otherPartsFinset n p)) =
      ∏ i : Fin (n p),
        ∑ m ∈ Finset.piAntidiag (otherPartsFinset n p) (n p - (i.val + 1)),
          Nat.multinomial (otherPartsFinset n p) m := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.card_fun, Fintype.card_coe, card_otherPartsFinset,
      Fintype.card_congr (finUpperEquiv i), Fintype.card_fin,
      ← sum_piAntidiag_multinomial_otherPartsFinset]
  rw [hstep,
    prod_fin_eq_prod_Icc (n p) (fun d ↦
      ∑ m ∈ Finset.piAntidiag (otherPartsFinset n p) d,
        Nat.multinomial (otherPartsFinset n p) m)]

/-- Closed-form binomial-exponent formula for the number of simple travel groupoids on
$K_{n_1, \dots, n_l}$: `∏ p : Fin l, (∑ q ∈ Finset.univ.erase p, n q) ^ (n p).choose 2`. -/
theorem card_simpleTravelGroupoidOn_completeMultipartiteGraphFin_eq_pow {l : ℕ}
    (n : Fin l → ℕ) :
    Fintype.card (completeMultipartiteGraphFin n).SimpleTravelGroupoidOn =
      ∏ p : Fin l, (∑ q ∈ Finset.univ.erase p, n q) ^ (n p).choose 2 := by
  rw [card_simpleTravelGroupoidOn_completeMultipartiteGraphFin]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hpow :
      (∏ k ∈ Finset.Icc 1 (n p),
        ∑ m ∈ Finset.piAntidiag (otherPartsFinset n p) (n p - k),
          Nat.multinomial (otherPartsFinset n p) m) =
      ∏ k ∈ Finset.Icc 1 (n p), (∑ q ∈ Finset.univ.erase p, n q) ^ (n p - k) :=
    Finset.prod_congr rfl fun k _ ↦ sum_piAntidiag_multinomial_otherPartsFinset n p (n p - k)
  rw [hpow, ← prod_fin_eq_prod_Icc (n p) (fun d ↦ (∑ q ∈ Finset.univ.erase p, n q) ^ d),
    Finset.prod_pow_eq_pow_sum, sum_fin_sub_succ_eq_choose_two]

end SimpleEnumeration

/-! ### 6. Concrete Non-Vacuity Witnesses and Numerical Evaluations -/

section NumericalBenchmarks

/-- The complete bipartite graph $K_{2,2}$ (`completeMultipartiteGraphFin ![2, 2]`) admits exactly
`16` travel groupoids. -/
theorem card_travelGroupoidOn_k22 :
    Fintype.card (completeMultipartiteGraphFin ![2, 2]).TravelGroupoidOn = 16 := by
  rw [card_travelGroupoidOn_completeMultipartiteGraphFin_eq_pow]
  decide

/-- The complete bipartite graph $K_{2,2}$ (`completeMultipartiteGraphFin ![2, 2]`) admits exactly
`4` simple travel groupoids. -/
theorem card_simpleTravelGroupoidOn_k22 :
    Fintype.card (completeMultipartiteGraphFin ![2, 2]).SimpleTravelGroupoidOn = 4 := by
  rw [card_simpleTravelGroupoidOn_completeMultipartiteGraphFin_eq_pow]
  decide

/-- The complete bipartite graph $K_{2,3}$ (`completeMultipartiteGraphFin ![2, 3]`) admits exactly
`576` travel groupoids. -/
theorem card_travelGroupoidOn_k23 :
    Fintype.card (completeMultipartiteGraphFin ![2, 3]).TravelGroupoidOn = 576 := by
  rw [card_travelGroupoidOn_completeMultipartiteGraphFin_eq_pow]
  decide

/-- The complete bipartite graph $K_{2,3}$ (`completeMultipartiteGraphFin ![2, 3]`) admits exactly
`24` simple travel groupoids. -/
theorem card_simpleTravelGroupoidOn_k23 :
    Fintype.card (completeMultipartiteGraphFin ![2, 3]).SimpleTravelGroupoidOn = 24 := by
  rw [card_simpleTravelGroupoidOn_completeMultipartiteGraphFin_eq_pow]
  decide

/-- The complete tripartite graph $K_{1,2,2}$ (`completeMultipartiteGraphFin ![1, 2, 2]`) admits
exactly `81` travel groupoids. -/
theorem card_travelGroupoidOn_k122 :
    Fintype.card (completeMultipartiteGraphFin ![1, 2, 2]).TravelGroupoidOn = 81 := by
  rw [card_travelGroupoidOn_completeMultipartiteGraphFin_eq_pow]
  decide

/-- The complete tripartite graph $K_{1,2,2}$ (`completeMultipartiteGraphFin ![1, 2, 2]`) admits
exactly `9` simple travel groupoids. -/
theorem card_simpleTravelGroupoidOn_k122 :
    Fintype.card (completeMultipartiteGraphFin ![1, 2, 2]).SimpleTravelGroupoidOn = 9 := by
  rw [card_simpleTravelGroupoidOn_completeMultipartiteGraphFin_eq_pow]
  decide

/-- The edgeless two-vertex graph $\overline{K_2}$ (`completeMultipartiteGraphFin ![2]`) admits `0`
travel groupoids. -/
theorem card_travelGroupoidOn_edgeless_two :
    Fintype.card (completeMultipartiteGraphFin ![2]).TravelGroupoidOn = 0 := by
  rw [card_travelGroupoidOn_completeMultipartiteGraphFin_eq_pow]
  decide

/-- The edgeless two-vertex graph $\overline{K_2}$ (`completeMultipartiteGraphFin ![2]`) admits `0`
simple travel groupoids. -/
theorem card_simpleTravelGroupoidOn_edgeless_two :
    Fintype.card (completeMultipartiteGraphFin ![2]).SimpleTravelGroupoidOn = 0 := by
  rw [card_simpleTravelGroupoidOn_completeMultipartiteGraphFin_eq_pow]
  decide

/-- The complete graph $K_3$ (`completeMultipartiteGraphFin ![1, 1, 1]`) admits a unique travel
groupoid (`card = 1`). -/
theorem card_travelGroupoidOn_k3 :
    Fintype.card (completeMultipartiteGraphFin ![1, 1, 1]).TravelGroupoidOn = 1 := by
  rw [card_travelGroupoidOn_completeMultipartiteGraphFin_eq_pow]
  decide

/-- The complete graph $K_3$ (`completeMultipartiteGraphFin ![1, 1, 1]`) admits a unique simple
travel groupoid (`card = 1`). -/
theorem card_simpleTravelGroupoidOn_k3 :
    Fintype.card (completeMultipartiteGraphFin ![1, 1, 1]).SimpleTravelGroupoidOn = 1 := by
  rw [card_simpleTravelGroupoidOn_completeMultipartiteGraphFin_eq_pow]
  decide

end NumericalBenchmarks

end SimpleGraph

end Papers.arxiv_2412_05510
