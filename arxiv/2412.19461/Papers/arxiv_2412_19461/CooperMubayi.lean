module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxi Nie, "On Tight Tree‐Complete
   Hypergraph Ramsey Numbers", arXiv:2412.19461, https://arxiv.org/abs/2412.19461, DOI:
   https://doi.org/10.1002/jgt.70054. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19461.Defs

/-!
# Tight Tree–Complete Hypergraph Ramsey Numbers: The Cooper–Mubayi 3-Uniform Construction

This module formalizes the Cooper–Mubayi `3`-uniform hypergraph construction `H_3` on
`Fin n × Fin n` and the resulting quadratic Ramsey lower bound for non-trivial tight `3`-trees from
Jiaxi Nie, *On tight tree-complete hypergraph Ramsey numbers* (`arXiv:2412.19461`, Section 3):

1. **Cooper–Mubayi L-shape `3`-graph (`cooperMubayiGraph`)**: ordered L-shape triples
   `IsCooperMubayiConfig P₀ P₁ P₂` (`P₀.1 = P₁.1`, `P₀.2 < P₁.2`, `P₀.2 = P₂.2`, `P₀.1 < P₂.1`),
   pairwise distinctness and cardinality `3`, `IsCooperMubayiEdge`, decidability instances, and the
   `3`-uniform hypergraph `cooperMubayiGraph n` on `Fin n × Fin n`.
2. **Unique center extraction and grid witness (`cooperMubayiCenter`)**: full triple uniqueness
   `isCooperMubayiConfig_unique` and center uniqueness `isCooperMubayiConfig_center_unique`,
   extraction of `cooperMubayiCenter e he` with coordinate minimality, and the `6 × 6` grid witness
   `{(1, 1), (1, 4), (3, 1)}`.
3. **Edge containment in `2n`-element grid subsets and independence number**: every subset
   `X ⊆ Fin n × Fin n` (`1 ≤ n`) of size at least `2 * n` contains a hyperedge of
   `cooperMubayiGraph n` (`exists_edge_subset_cooperMubayiGraph_of_card_ge`,
   `exists_edge_subset_cooperMubayiGraph`), yielding `indepNumber (cooperMubayiGraph n) < 2 * n`
   together with the sharp evaluation `indepNumber (cooperMubayiGraph n) = 2 * n - 1`.
4. **Equal-center property on `2`-intersecting edges**: any two hyperedges `e, e'` of
   `cooperMubayiGraph n` satisfying `#(e ∩ e') = 2` have equal centers
   (`cooperMubayiCenter_eq_of_card_inter_eq_two`).
5. **Freeness for non-trivial tight `3`-trees**: every tight `3`-tree subhypergraph of
   `cooperMubayiGraph n` has all hyperedges sharing a common center and is therefore trivial
   (`not_isNontrivial_of_edges_subset_cooperMubayiGraph`), so `cooperMubayiGraph n` is `T`-free for
   every non-trivial tight `3`-tree `T` (`isFreeOf_cooperMubayiGraph`), together with a `2`-edge
   witness showing that `IsNontrivial T` cannot be omitted.
6. **Quadratic Ramsey lower bound for non-trivial tight `3`-trees**: discrete lower bound
   `(n / 2) ^ 2 + 1 ≤ ramseyNumber T n`, explicit uniform lower bound
   `(1 / 5 : ℝ) * n ^ 2 ≤ ramseyNumber T n` (`one_fifth_mul_sq_le_ramseyNumber_three`), existential
   lower bound `exists_ramseyNumber_lower_bound_three`, and concrete instantiation on
   `tightPath 3 6`.

## Main declarations

- `Papers.arxiv_2412_19461.IsCooperMubayiConfig`, `IsCooperMubayiEdge`, `cooperMubayiGraph`,
  `mem_cooperMubayiGraph_edges_iff`
- `Papers.arxiv_2412_19461.isCooperMubayiConfig_unique`,
  `isCooperMubayiConfig_center_unique`, `cooperMubayiCenter`, `cooperMubayiCenter_spec`,
  `cooperMubayiCenter_triple`, `cooperMubayiCenter_mem`
- `Papers.arxiv_2412_19461.cooperMubayiGridExampleEdge`,
  `cooperMubayiGridExampleEdge_mem_edges`, `cooperMubayiCenter_gridExampleEdge`
- `Papers.arxiv_2412_19461.exists_edge_subset_cooperMubayiGraph_of_card_ge`,
  `exists_edge_subset_cooperMubayiGraph`, `indepNumber_cooperMubayiGraph_lt`,
  `indepNumber_cooperMubayiGraph_eq`
- `Papers.arxiv_2412_19461.cooperMubayiCenter_eq_of_card_inter_eq_two`
- `Papers.arxiv_2412_19461.not_isNontrivial_of_edges_subset_cooperMubayiGraph`,
  `isFreeOf_cooperMubayiGraph`
- `Papers.arxiv_2412_19461.div_two_sq_add_one_le_ramseyNumber_three`,
  `one_fifth_mul_sq_le_ramseyNumber_three`, `exists_ramseyNumber_lower_bound_three`

## Source correspondence

All references below refer to `main.tex`, Section 3
(`\label{section:lower_3}`, lines 150–219):

- Section 3, line 153: `IsCooperMubayiConfig`, `IsCooperMubayiEdge`, `cooperMubayiGraph`,
  `cooperMubayiCenter`.
- Section 3, Figure 1 (`\label{fig:L}`, lines 156–182): `cooperMubayiGridExampleEdge`,
  `cooperMubayiGridExampleEdge_mem_edges`, `cooperMubayiCenter_gridExampleEdge` (0-indexed points
  `(1, 1)`, `(1, 4)`, `(3, 1)` on `Fin 6 × Fin 6` corresponding to `(2, 2)`, `(2, 5)`, `(4, 2)` on
  `{1, ..., 6}²`).
- Section 3, Proposition 3.1 (`\label{prop:independence_3}`, lines 188–194):
  `exists_edge_subset_cooperMubayiGraph_of_card_ge`, `exists_edge_subset_cooperMubayiGraph`,
  `indepNumber_cooperMubayiGraph_lt`, `indepNumber_cooperMubayiGraph_eq`.
- Section 3, Proposition 3.2 (`\label{prop:center_3}`, lines 196–206):
  `cooperMubayiCenter_eq_of_card_inter_eq_two`.
- Section 3, Proposition 3.3 (`\label{prop:forbiden_3}`, lines 208–215):
  `not_isNontrivial_of_edges_subset_cooperMubayiGraph`, `isFreeOf_cooperMubayiGraph`.
- Section 3, line 218 & Section 1, Theorem 1.1 (`\label{thm:main}`, lines 93–98, `r = 3` lower
  bound): `div_two_sq_add_one_le_ramseyNumber_three`, `one_fifth_mul_sq_le_ramseyNumber_three`,
  `exists_ramseyNumber_lower_bound_three`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2412_19461

/-! ### 1. The Cooper–Mubayi `3`-uniform hypergraph `H_3` on `Fin n × Fin n` -/

section Construction

/-- Three grid points `P₀, P₁, P₂ ∈ Fin n × Fin n` form an **ordered Cooper–Mubayi L-shape
configuration** with center `P₀` if `P₁` lies strictly above `P₀` in the same first-coordinate
column (`P₀.1 = P₁.1` and `P₀.2 < P₁.2`) and `P₂` lies strictly to the right of `P₀` in the same
second-coordinate row (`P₀.2 = P₂.2` and `P₀.1 < P₂.1`). -/
def IsCooperMubayiConfig {n : ℕ} (P₀ P₁ P₂ : Fin n × Fin n) : Prop :=
  P₀.1 = P₁.1 ∧ P₀.2 < P₁.2 ∧ P₀.2 = P₂.2 ∧ P₀.1 < P₂.1

/-- Definitional unfolding of `IsCooperMubayiConfig P₀ P₁ P₂`. -/
lemma isCooperMubayiConfig_def {n : ℕ} (P₀ P₁ P₂ : Fin n × Fin n) :
    IsCooperMubayiConfig P₀ P₁ P₂ =
      (P₀.1 = P₁.1 ∧ P₀.2 < P₁.2 ∧ P₀.2 = P₂.2 ∧ P₀.1 < P₂.1) := by rfl

/-- Logical characterization of `IsCooperMubayiConfig P₀ P₁ P₂`. -/
@[grind =] lemma isCooperMubayiConfig_iff {n : ℕ} {P₀ P₁ P₂ : Fin n × Fin n} :
    IsCooperMubayiConfig P₀ P₁ P₂ ↔
      P₀.1 = P₁.1 ∧ P₀.2 < P₁.2 ∧ P₀.2 = P₂.2 ∧ P₀.1 < P₂.1 := by rfl

/-- Decidability of `IsCooperMubayiConfig P₀ P₁ P₂`. -/
instance instDecidableIsCooperMubayiConfig {n : ℕ} (P₀ P₁ P₂ : Fin n × Fin n) :
    Decidable (IsCooperMubayiConfig P₀ P₁ P₂) := by
  rw [isCooperMubayiConfig_def]
  infer_instance

/-- The three vertices of any Cooper–Mubayi configuration are pairwise distinct. -/
theorem pairwise_ne_of_isCooperMubayiConfig {n : ℕ} {P₀ P₁ P₂ : Fin n × Fin n}
    (h : IsCooperMubayiConfig P₀ P₁ P₂) :
    P₀ ≠ P₁ ∧ P₀ ≠ P₂ ∧ P₁ ≠ P₂ := by
  rcases isCooperMubayiConfig_iff.mp h with ⟨hx01, hy01, _, hx02⟩
  exact ⟨fun hEq ↦ hy01.ne (congrArg Prod.snd hEq),
    fun hEq ↦ hx02.ne (congrArg Prod.fst hEq),
    fun hEq ↦ (hx01.symm.trans_lt hx02).ne (congrArg Prod.fst hEq)⟩

/-- Any Cooper–Mubayi configuration spans a `3`-element vertex subset `{P₀, P₁, P₂}`. -/
theorem card_triple_of_isCooperMubayiConfig {n : ℕ} {P₀ P₁ P₂ : Fin n × Fin n}
    (h : IsCooperMubayiConfig P₀ P₁ P₂) :
    #({P₀, P₁, P₂} : Finset (Fin n × Fin n)) = 3 := by
  rcases pairwise_ne_of_isCooperMubayiConfig h with ⟨h01, h02, h12⟩
  rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · exact notMem_singleton.mpr h12
  · simp [h01, h02]

/-- Any Cooper–Mubayi configuration on `Fin n × Fin n` requires `2 ≤ n`. -/
theorem two_le_of_isCooperMubayiConfig {n : ℕ} {P₀ P₁ P₂ : Fin n × Fin n}
    (h : IsCooperMubayiConfig P₀ P₁ P₂) : 2 ≤ n := by
  rcases isCooperMubayiConfig_iff.mp h with ⟨_, _, _, hx02⟩
  have hlt : P₀.1.1 < P₂.1.1 := hx02
  have hbound : P₂.1.1 < n := P₂.1.2
  omega

/-- In any Cooper–Mubayi configuration `{P₀, P₁, P₂}`, the center `P₀` is coordinatewise minimal
among the three vertices of `{P₀, P₁, P₂}`. -/
theorem le_of_mem_triple_of_isCooperMubayiConfig {n : ℕ} {P₀ P₁ P₂ q : Fin n × Fin n}
    (h : IsCooperMubayiConfig P₀ P₁ P₂)
    (hq : q ∈ ({P₀, P₁, P₂} : Finset (Fin n × Fin n))) :
    P₀.1 ≤ q.1 ∧ P₀.2 ≤ q.2 := by
  rcases isCooperMubayiConfig_iff.mp h with ⟨hx01, hy01, hy02, hx02⟩
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨le_rfl, le_rfl⟩
  · exact ⟨hx01.le, hy01.le⟩
  · exact ⟨hx02.le, hy02.le⟩

/-- A finite subset `e ⊆ Fin n × Fin n` is a **Cooper–Mubayi hyperedge** if `e = {P₀, P₁, P₂}` for
some ordered L-shape configuration `IsCooperMubayiConfig P₀ P₁ P₂`. -/
def IsCooperMubayiEdge {n : ℕ} (e : Finset (Fin n × Fin n)) : Prop :=
  ∃ P₀ P₁ P₂ : Fin n × Fin n, IsCooperMubayiConfig P₀ P₁ P₂ ∧ e = {P₀, P₁, P₂}

/-- Definitional unfolding of `IsCooperMubayiEdge e`. -/
lemma isCooperMubayiEdge_def {n : ℕ} (e : Finset (Fin n × Fin n)) :
    IsCooperMubayiEdge e =
      (∃ P₀ P₁ P₂ : Fin n × Fin n, IsCooperMubayiConfig P₀ P₁ P₂ ∧ e = {P₀, P₁, P₂}) := by rfl

/-- Logical characterization of `IsCooperMubayiEdge e`. -/
@[grind =] lemma isCooperMubayiEdge_iff {n : ℕ} {e : Finset (Fin n × Fin n)} :
    IsCooperMubayiEdge e ↔
      ∃ P₀ P₁ P₂ : Fin n × Fin n, IsCooperMubayiConfig P₀ P₁ P₂ ∧ e = {P₀, P₁, P₂} := by rfl

/-- Decidability of `IsCooperMubayiEdge`. -/
instance instDecidablePredIsCooperMubayiEdge {n : ℕ} :
    DecidablePred (@IsCooperMubayiEdge n) := fun e ↦ by
  rw [isCooperMubayiEdge_def]
  infer_instance

/-- Every Cooper–Mubayi hyperedge has cardinality `3`. -/
theorem IsCooperMubayiEdge.card_eq {n : ℕ} {e : Finset (Fin n × Fin n)}
    (he : IsCooperMubayiEdge e) : #e = 3 := by
  rcases isCooperMubayiEdge_iff.mp he with ⟨P₀, P₁, P₂, hcfg, rfl⟩
  exact card_triple_of_isCooperMubayiConfig hcfg

/-- The **Cooper–Mubayi `3`-uniform hypergraph** `H_3` on `Fin n × Fin n`, whose hyperedges are all
L-shape triples `{P₀, P₁, P₂}` satisfying `IsCooperMubayiConfig P₀ P₁ P₂`. -/
def cooperMubayiGraph (n : ℕ) : TauCeti.UniformHypergraph 3 (Fin n × Fin n) where
  edges := ((univ : Finset (Fin n × Fin n)).powersetCard 3).filter IsCooperMubayiEdge
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `cooperMubayiGraph n`. -/
lemma cooperMubayiGraph_def (n : ℕ) :
    cooperMubayiGraph n =
      { edges := ((univ : Finset (Fin n × Fin n)).powersetCard 3).filter IsCooperMubayiEdge
        edge_card := fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2 } := by rfl

/-- Membership characterization for hyperedges of `cooperMubayiGraph n`. -/
@[simp, grind =] theorem mem_cooperMubayiGraph_edges_iff {n : ℕ}
    {e : Finset (Fin n × Fin n)} :
    e ∈ (cooperMubayiGraph n).edges ↔ IsCooperMubayiEdge e := by
  rw [cooperMubayiGraph_def]
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and, and_iff_right_iff_imp]
  exact IsCooperMubayiEdge.card_eq

/-- The edge set of `cooperMubayiGraph n` is nonempty if and only if `2 ≤ n`. -/
theorem cooperMubayiGraph_edges_nonempty_iff {n : ℕ} :
    (cooperMubayiGraph n).edges.Nonempty ↔ 2 ≤ n := by
  constructor
  · rintro ⟨e, he⟩
    rcases isCooperMubayiEdge_iff.mp (mem_cooperMubayiGraph_edges_iff.mp he) with
      ⟨P₀, P₁, P₂, hcfg, -⟩
    exact two_le_of_isCooperMubayiConfig hcfg
  · intro hn
    let P₀ : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let P₁ : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
    let P₂ : Fin n × Fin n := (⟨1, by omega⟩, ⟨0, by omega⟩)
    have hcfg : IsCooperMubayiConfig P₀ P₁ P₂ := by
      simp [isCooperMubayiConfig_iff, P₀, P₁, P₂]
    exact ⟨{P₀, P₁, P₂},
      mem_cooperMubayiGraph_edges_iff.mpr (isCooperMubayiEdge_iff.mpr ⟨P₀, P₁, P₂, hcfg, rfl⟩)⟩

end Construction

/-! ### 2. Unique center extraction and `6 × 6` grid witness -/

section Center

/-- An unordered `3`-element set `{P₀, P₁, P₂}` determines the ordered Cooper–Mubayi triple
`(P₀, P₁, P₂)` uniquely. -/
theorem isCooperMubayiConfig_unique {n : ℕ} {P₀ P₁ P₂ P₀' P₁' P₂' : Fin n × Fin n}
    (h : IsCooperMubayiConfig P₀ P₁ P₂) (h' : IsCooperMubayiConfig P₀' P₁' P₂')
    (hEq : ({P₀, P₁, P₂} : Finset (Fin n × Fin n)) = {P₀', P₁', P₂'}) :
    P₀ = P₀' ∧ P₁ = P₁' ∧ P₂ = P₂' := by
  have hle₁ := le_of_mem_triple_of_isCooperMubayiConfig h
    (hEq ▸ mem_insert_self P₀' {P₁', P₂'})
  have hle₂ := le_of_mem_triple_of_isCooperMubayiConfig h'
    (hEq.symm ▸ mem_insert_self P₀ {P₁, P₂})
  have h0 : P₀ = P₀' := Prod.ext (le_antisymm hle₁.1 hle₂.1) (le_antisymm hle₁.2 hle₂.2)
  subst h0
  rcases isCooperMubayiConfig_iff.mp h with ⟨hx01, _, hy02, _⟩
  rcases isCooperMubayiConfig_iff.mp h' with ⟨_, hy01', _, hx02'⟩
  have hmem₁ : P₁' ∈ ({P₀, P₁, P₂} : Finset (Fin n × Fin n)) :=
    hEq.symm ▸ mem_insert_of_mem (mem_insert_self P₁' {P₂'})
  have hmem₂ : P₂' ∈ ({P₀, P₁, P₂} : Finset (Fin n × Fin n)) :=
    hEq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self P₂'))
  simp only [mem_insert, mem_singleton] at hmem₁ hmem₂
  refine ⟨rfl, ?_, ?_⟩
  · rcases hmem₁ with h10 | h11 | h12
    · exact absurd (h10 ▸ hy01') (lt_irrefl _)
    · exact h11.symm
    · rw [h12, ← hy02] at hy01'; exact absurd hy01' (lt_irrefl _)
  · rcases hmem₂ with h20 | h21 | h22
    · exact absurd (h20 ▸ hx02') (lt_irrefl _)
    · rw [h21, ← hx01] at hx02'; exact absurd hx02' (lt_irrefl _)
    · exact h22.symm

/-- The center `P₀` of a Cooper–Mubayi hyperedge `{P₀, P₁, P₂}` is uniquely determined by the
unordered vertex set `{P₀, P₁, P₂}`. -/
theorem isCooperMubayiConfig_center_unique {n : ℕ} {P₀ P₁ P₂ P₀' P₁' P₂' : Fin n × Fin n}
    (h : IsCooperMubayiConfig P₀ P₁ P₂) (h' : IsCooperMubayiConfig P₀' P₁' P₂')
    (hEq : ({P₀, P₁, P₂} : Finset (Fin n × Fin n)) = {P₀', P₁', P₂'}) :
    P₀ = P₀' :=
  (isCooperMubayiConfig_unique h h' hEq).1

/-- The unique **center** `P₀` of a hyperedge `e` of `cooperMubayiGraph n`. -/
noncomputable def cooperMubayiCenter {n : ℕ} (e : Finset (Fin n × Fin n))
    (he : e ∈ (cooperMubayiGraph n).edges) : Fin n × Fin n :=
  (isCooperMubayiEdge_iff.mp (mem_cooperMubayiGraph_edges_iff.mp he)).choose

/-- Definitional unfolding of `cooperMubayiCenter e he`. -/
lemma cooperMubayiCenter_def {n : ℕ} (e : Finset (Fin n × Fin n))
    (he : e ∈ (cooperMubayiGraph n).edges) :
    cooperMubayiCenter e he =
      (isCooperMubayiEdge_iff.mp (mem_cooperMubayiGraph_edges_iff.mp he)).choose := by rfl

/-- `cooperMubayiCenter e he` extends to an ordered Cooper–Mubayi configuration spanning `e`. -/
theorem cooperMubayiCenter_spec {n : ℕ} (e : Finset (Fin n × Fin n))
    (he : e ∈ (cooperMubayiGraph n).edges) :
    ∃ P₁ P₂ : Fin n × Fin n,
      IsCooperMubayiConfig (cooperMubayiCenter e he) P₁ P₂ ∧
        e = {cooperMubayiCenter e he, P₁, P₂} := by
  rw [cooperMubayiCenter_def]
  exact (isCooperMubayiEdge_iff.mp (mem_cooperMubayiGraph_edges_iff.mp he)).choose_spec

/-- Evaluating `cooperMubayiCenter` on `{P₀, P₁, P₂}` returns `P₀` whenever
`IsCooperMubayiConfig P₀ P₁ P₂`. -/
@[simp, grind =] theorem cooperMubayiCenter_triple {n : ℕ} {P₀ P₁ P₂ : Fin n × Fin n}
    (h : IsCooperMubayiConfig P₀ P₁ P₂)
    (he : ({P₀, P₁, P₂} : Finset (Fin n × Fin n)) ∈ (cooperMubayiGraph n).edges) :
    cooperMubayiCenter {P₀, P₁, P₂} he = P₀ := by
  obtain ⟨P₁', P₂', h', hEq⟩ := cooperMubayiCenter_spec {P₀, P₁, P₂} he
  exact isCooperMubayiConfig_center_unique h' h hEq.symm

/-- The center `cooperMubayiCenter e he` belongs to `e`. -/
theorem cooperMubayiCenter_mem {n : ℕ} (e : Finset (Fin n × Fin n))
    (he : e ∈ (cooperMubayiGraph n).edges) :
    cooperMubayiCenter e he ∈ e := by
  obtain ⟨P₁, P₂, -, hEq⟩ := cooperMubayiCenter_spec e he
  have hmem : cooperMubayiCenter e he ∈
      ({cooperMubayiCenter e he, P₁, P₂} : Finset (Fin n × Fin n)) :=
    mem_insert_self _ _
  rwa [← hEq] at hmem

/-- Every vertex of a hyperedge `e ∈ (cooperMubayiGraph n).edges` dominates
`cooperMubayiCenter e he` in both coordinates. -/
theorem cooperMubayiCenter_le_of_mem {n : ℕ} {e : Finset (Fin n × Fin n)}
    (he : e ∈ (cooperMubayiGraph n).edges) {q : Fin n × Fin n} (hq : q ∈ e) :
    (cooperMubayiCenter e he).1 ≤ q.1 ∧ (cooperMubayiCenter e he).2 ≤ q.2 := by
  obtain ⟨P₁, P₂, hcfg, hEq⟩ := cooperMubayiCenter_spec e he
  have hq' : q ∈ ({cooperMubayiCenter e he, P₁, P₂} : Finset (Fin n × Fin n)) := by
    rwa [← hEq]
  exact le_of_mem_triple_of_isCooperMubayiConfig hcfg hq'

/-- Concrete L-shape hyperedge `{(1, 1), (1, 4), (3, 1)}` on the `6 × 6` grid `Fin 6 × Fin 6`. -/
def cooperMubayiGridExampleEdge : Finset (Fin 6 × Fin 6) :=
  {((1 : Fin 6), (1 : Fin 6)), (1, 4), (3, 1)}

/-- Definitional unfolding of `cooperMubayiGridExampleEdge`. -/
lemma cooperMubayiGridExampleEdge_def :
    cooperMubayiGridExampleEdge =
      ({((1 : Fin 6), (1 : Fin 6)), (1, 4), (3, 1)} : Finset (Fin 6 × Fin 6)) := by rfl

/-- The points `(1, 1)`, `(1, 4)`, `(3, 1)` on `Fin 6 × Fin 6` form an ordered Cooper–Mubayi
configuration with center `(1, 1)`. -/
theorem isCooperMubayiConfig_gridExample :
    IsCooperMubayiConfig ((1 : Fin 6), (1 : Fin 6)) (1, 4) (3, 1) := by
  simp [isCooperMubayiConfig_iff]

/-- `cooperMubayiGridExampleEdge` belongs to `(cooperMubayiGraph 6).edges`. -/
theorem cooperMubayiGridExampleEdge_mem_edges :
    cooperMubayiGridExampleEdge ∈ (cooperMubayiGraph 6).edges := by
  rw [cooperMubayiGridExampleEdge_def]
  exact mem_cooperMubayiGraph_edges_iff.mpr
    (isCooperMubayiEdge_iff.mpr ⟨(1, 1), (1, 4), (3, 1), isCooperMubayiConfig_gridExample, rfl⟩)

/-- The center of `cooperMubayiGridExampleEdge` in `cooperMubayiGraph 6` is `(1, 1)`. -/
theorem cooperMubayiCenter_gridExampleEdge :
    cooperMubayiCenter cooperMubayiGridExampleEdge cooperMubayiGridExampleEdge_mem_edges =
      ((1 : Fin 6), (1 : Fin 6)) := by
  have he : ({((1 : Fin 6), (1 : Fin 6)), (1, 4), (3, 1)} : Finset (Fin 6 × Fin 6)) ∈
      (cooperMubayiGraph 6).edges := by
    simpa only [cooperMubayiGridExampleEdge_def] using cooperMubayiGridExampleEdge_mem_edges
  simpa only [cooperMubayiGridExampleEdge_def] using
    cooperMubayiCenter_triple isCooperMubayiConfig_gridExample he

end Center

/-! ### 3. Edge containment in `2n`-element subsets and independence number -/

section Independence

/-- Every subset `X ⊆ Fin n × Fin n` (`1 ≤ n`) of cardinality at least `2 * n` contains a hyperedge
of `cooperMubayiGraph n`. -/
theorem exists_edge_subset_cooperMubayiGraph_of_card_ge {n : ℕ} (hn : 1 ≤ n)
    {X : Finset (Fin n × Fin n)} (hX : 2 * n ≤ #X) :
    ∃ e ∈ (cooperMubayiGraph n).edges, e ⊆ X := by
  by_contra hno
  push Not at hno
  have hXne : X.Nonempty := card_pos.mp (by omega)
  let Vmax : Finset (Fin n × Fin n) := X.filter fun p ↦ ∀ q ∈ X, q.1 = p.1 → q.2 ≤ p.2
  let Hmax : Finset (Fin n × Fin n) := X.filter fun p ↦ ∀ q ∈ X, q.2 = p.2 → q.1 ≤ p.1
  have hVcard : #Vmax ≤ n := by
    have hinj : Set.InjOn Prod.fst (Vmax : Set (Fin n × Fin n)) := fun p hp q hq hpq ↦ by
      rcases mem_filter.mp hp with ⟨hpX, hpmax⟩
      rcases mem_filter.mp hq with ⟨hqX, hqmax⟩
      exact Prod.ext hpq (le_antisymm (hqmax p hpX hpq) (hpmax q hqX hpq.symm))
    calc #Vmax
        = #(Vmax.image Prod.fst) := (card_image_of_injOn hinj).symm
      _ ≤ #(univ : Finset (Fin n)) := card_le_univ _
      _ = n := by simp
  have hHcard : #Hmax ≤ n := by
    have hinj : Set.InjOn Prod.snd (Hmax : Set (Fin n × Fin n)) := fun p hp q hq hpq ↦ by
      rcases mem_filter.mp hp with ⟨hpX, hpmax⟩
      rcases mem_filter.mp hq with ⟨hqX, hqmax⟩
      exact Prod.ext (le_antisymm (hqmax p hpX hpq) (hpmax q hqX hpq.symm)) hpq
    calc #Hmax
        = #(Hmax.image Prod.snd) := (card_image_of_injOn hinj).symm
      _ ≤ #(univ : Finset (Fin n)) := card_le_univ _
      _ = n := by simp
  have hXsub : X ⊆ Vmax ∪ Hmax := fun p hpX ↦ by
    by_contra hpnot
    rw [mem_union, not_or] at hpnot
    have hpV : ¬ ∀ q ∈ X, q.1 = p.1 → q.2 ≤ p.2 := fun hall ↦
      hpnot.1 (mem_filter.mpr ⟨hpX, hall⟩)
    have hpH : ¬ ∀ q ∈ X, q.2 = p.2 → q.1 ≤ p.1 := fun hall ↦
      hpnot.2 (mem_filter.mpr ⟨hpX, hall⟩)
    push Not at hpV hpH
    rcases hpV with ⟨q₁, hq₁X, hq₁x, hq₁y⟩
    rcases hpH with ⟨q₂, hq₂X, hq₂y, hq₂x⟩
    have hcfg : IsCooperMubayiConfig p q₁ q₂ :=
      isCooperMubayiConfig_iff.mpr ⟨hq₁x.symm, hq₁y, hq₂y.symm, hq₂x⟩
    have he : ({p, q₁, q₂} : Finset (Fin n × Fin n)) ∈ (cooperMubayiGraph n).edges :=
      mem_cooperMubayiGraph_edges_iff.mpr
        (isCooperMubayiEdge_iff.mpr ⟨p, q₁, q₂, hcfg, rfl⟩)
    have hsub : ({p, q₁, q₂} : Finset (Fin n × Fin n)) ⊆ X :=
      insert_subset hpX (insert_subset hq₁X (singleton_subset_iff.mpr hq₂X))
    exact hno {p, q₁, q₂} he hsub
  obtain ⟨pstar, hpstarX, hpstar_max⟩ :=
    exists_max_image X (fun p : Fin n × Fin n ↦ p.1.1 + p.2.1) hXne
  have hpstar_inter : pstar ∈ Vmax ∩ Hmax := by
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨hpstarX, fun q hqX hqx ↦ ?_⟩,
      mem_filter.mpr ⟨hpstarX, fun q hqX hqy ↦ ?_⟩⟩
    · have hsum := hpstar_max q hqX
      have hxval : q.1.1 = pstar.1.1 := congrArg Fin.val hqx
      exact Fin.le_def.mpr (by omega)
    · have hsum := hpstar_max q hqX
      have hyval : q.2.1 = pstar.2.1 := congrArg Fin.val hqy
      exact Fin.le_def.mpr (by omega)
  have hinter_pos : 1 ≤ #(Vmax ∩ Hmax) := card_pos.mpr ⟨pstar, hpstar_inter⟩
  have hunion_ge : #X ≤ #(Vmax ∪ Hmax) := card_le_card hXsub
  have hmod := card_union_add_card_inter Vmax Hmax
  omega

/-- Every `2 * n`-element subset `X ⊆ Fin n × Fin n` (`1 ≤ n`) contains a hyperedge of
`cooperMubayiGraph n`. -/
theorem exists_edge_subset_cooperMubayiGraph {n : ℕ} (hn : 1 ≤ n)
    {X : Finset (Fin n × Fin n)} (hX : #X = 2 * n) :
    ∃ e ∈ (cooperMubayiGraph n).edges, e ⊆ X :=
  exists_edge_subset_cooperMubayiGraph_of_card_ge hn hX.symm.le

/-- For every `1 ≤ n`, the independence number of `cooperMubayiGraph n` is strictly less than
`2 * n`. -/
theorem indepNumber_cooperMubayiGraph_lt {n : ℕ} (hn : 1 ≤ n) :
    indepNumber (cooperMubayiGraph n) < 2 * n := by
  rw [indepNumber_lt_iff (by decide : 1 ≤ 3)]
  intro I hI
  by_contra! hle
  obtain ⟨e, he, heI⟩ := exists_edge_subset_cooperMubayiGraph_of_card_ge hn hle
  exact TauCeti.UniformHypergraph.isStrongIndep_iff.mp hI e he heI

/-- Exact independence number of `cooperMubayiGraph n`: for every `n : ℕ`,
`indepNumber (cooperMubayiGraph n) = 2 * n - 1`, attained by the union of the last column and top
row of `Fin n × Fin n` when `1 ≤ n`. -/
@[simp, grind =] theorem indepNumber_cooperMubayiGraph_eq (n : ℕ) :
    indepNumber (cooperMubayiGraph n) = 2 * n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.eq_zero_of_le_zero ((indepNumber_le_card _).trans (by simp))
  · refine le_antisymm ?_ ?_
    · have hlt := indepNumber_cooperMubayiGraph_lt hn
      omega
    · let m : Fin n := ⟨n - 1, by omega⟩
      let R : Finset (Fin n × Fin n) := univ.image fun j : Fin n ↦ (m, j)
      let C : Finset (Fin n × Fin n) := univ.image fun i : Fin n ↦ (i, m)
      have hRcard : #R = n := by
        rw [card_image_of_injective _ fun _ _ hEq ↦ congrArg Prod.snd hEq, card_univ,
          Fintype.card_fin]
      have hCcard : #C = n := by
        rw [card_image_of_injective _ fun _ _ hEq ↦ congrArg Prod.fst hEq, card_univ,
          Fintype.card_fin]
      have hRCinter : R ∩ C = {(m, m)} := by
        ext ⟨i, j⟩
        simp only [R, C, mem_inter, mem_image, mem_univ, true_and, Prod.mk.injEq, mem_singleton]
        constructor
        · rintro ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩; exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨⟨m, rfl, rfl⟩, ⟨m, rfl, rfl⟩⟩
      have hIcard : #(R ∪ C) = 2 * n - 1 := by
        have hmod := card_union_add_card_inter R C
        rw [hRcard, hCcard, hRCinter, card_singleton] at hmod
        omega
      refine (le_indepNumber_iff_exists_card_eq (by decide : 1 ≤ 3)).mpr ⟨R ∪ C, ?_, hIcard⟩
      refine TauCeti.UniformHypergraph.isStrongIndep_iff.mpr fun e he hesub ↦ ?_
      rcases isCooperMubayiEdge_iff.mp (mem_cooperMubayiGraph_edges_iff.mp he) with
        ⟨P₀, P₁, P₂, hcfg, rfl⟩
      rcases isCooperMubayiConfig_iff.mp hcfg with ⟨_, hy01, _, hx02⟩
      have hP₀mem : P₀ ∈ R ∪ C := hesub (mem_insert_self P₀ {P₁, P₂})
      rcases mem_union.mp hP₀mem with hR | hC
      · rcases mem_image.mp hR with ⟨j, -, hEq⟩
        have hx : P₀.1.1 = n - 1 := by
          simpa [m] using congrArg (fun p : Fin n × Fin n ↦ p.1.1) hEq.symm
        have hlt : P₀.1.1 < P₂.1.1 := hx02
        have hbound : P₂.1.1 < n := P₂.1.2
        omega
      · rcases mem_image.mp hC with ⟨i, -, hEq⟩
        have hy : P₀.2.1 = n - 1 := by
          simpa [m] using congrArg (fun p : Fin n × Fin n ↦ p.2.1) hEq.symm
        have hlt : P₀.2.1 < P₁.2.1 := hy01
        have hbound : P₁.2.1 < n := P₁.2.2
        omega

end Independence

/-! ### 4. Equal-center property for `2`-intersecting hyperedges -/

section CenterIntersection

private lemma notMem_of_isCooperMubayiConfig_of_card_inter_eq_two {n : ℕ}
    {P₀ P₁ P₂ P₀' P₁' P₂' : Fin n × Fin n}
    (h : IsCooperMubayiConfig P₀ P₁ P₂) (h' : IsCooperMubayiConfig P₀' P₁' P₂')
    (hne : P₀ ≠ P₀')
    (hinter : #(({P₀, P₁, P₂} : Finset (Fin n × Fin n)) ∩ {P₀', P₁', P₂'}) = 2) :
    P₀ ∉ ({P₀', P₁', P₂'} : Finset (Fin n × Fin n)) := by
  intro hmem
  rcases isCooperMubayiConfig_iff.mp h' with ⟨hx01', hy01', hy02', hx02'⟩
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with h00 | h01 | h02
  · exact hne h00
  · have hsub : ({P₀, P₁, P₂} : Finset (Fin n × Fin n)) ∩ {P₀', P₁', P₂'} ⊆ {P₁'} := by
      intro q hq
      rcases mem_inter.mp hq with ⟨hq1, hq2⟩
      have hle := (le_of_mem_triple_of_isCooperMubayiConfig h hq1).2
      have hgt : P₀'.2 < q.2 := by
        calc P₀'.2 < P₁'.2 := hy01'
          _ = P₀.2 := h01.symm ▸ rfl
          _ ≤ q.2 := hle
      simp only [mem_insert, mem_singleton] at hq2 ⊢
      rcases hq2 with rfl | rfl | rfl
      · exact absurd hgt (lt_irrefl _)
      · rfl
      · rw [hy02'] at hgt; exact absurd hgt (lt_irrefl _)
    have hcard_le : #(({P₀, P₁, P₂} : Finset (Fin n × Fin n)) ∩ {P₀', P₁', P₂'}) ≤ 1 :=
      (card_le_card hsub).trans_eq (card_singleton P₁')
    omega
  · have hsub : ({P₀, P₁, P₂} : Finset (Fin n × Fin n)) ∩ {P₀', P₁', P₂'} ⊆ {P₂'} := by
      intro q hq
      rcases mem_inter.mp hq with ⟨hq1, hq2⟩
      have hle := (le_of_mem_triple_of_isCooperMubayiConfig h hq1).1
      have hgt : P₀'.1 < q.1 := by
        calc P₀'.1 < P₂'.1 := hx02'
          _ = P₀.1 := h02.symm ▸ rfl
          _ ≤ q.1 := hle
      simp only [mem_insert, mem_singleton] at hq2 ⊢
      rcases hq2 with rfl | rfl | rfl
      · exact absurd hgt (lt_irrefl _)
      · rw [hx01'] at hgt; exact absurd hgt (lt_irrefl _)
      · rfl
    have hcard_le : #(({P₀, P₁, P₂} : Finset (Fin n × Fin n)) ∩ {P₀', P₁', P₂'}) ≤ 1 :=
      (card_le_card hsub).trans_eq (card_singleton P₂')
    omega

/-- Any two hyperedges `e, e'` of `cooperMubayiGraph n` intersecting in `2` vertices have the same
center. -/
theorem cooperMubayiCenter_eq_of_card_inter_eq_two {n : ℕ} {e e' : Finset (Fin n × Fin n)}
    (he : e ∈ (cooperMubayiGraph n).edges) (he' : e' ∈ (cooperMubayiGraph n).edges)
    (hinter : #(e ∩ e') = 2) :
    cooperMubayiCenter e he = cooperMubayiCenter e' he' := by
  set P₀ := cooperMubayiCenter e he
  set P₀' := cooperMubayiCenter e' he'
  obtain ⟨P₁, P₂, h, heEq⟩ := cooperMubayiCenter_spec e he
  obtain ⟨P₁', P₂', h', he'Eq⟩ := cooperMubayiCenter_spec e' he'
  rw [heEq, he'Eq] at hinter
  by_contra hne
  have hnot0 : P₀ ∉ ({P₀', P₁', P₂'} : Finset (Fin n × Fin n)) :=
    notMem_of_isCooperMubayiConfig_of_card_inter_eq_two h h' hne hinter
  have hinter' : #(({P₀', P₁', P₂'} : Finset (Fin n × Fin n)) ∩ {P₀, P₁, P₂}) = 2 := by
    rwa [inter_comm]
  have hnot0' : P₀' ∉ ({P₀, P₁, P₂} : Finset (Fin n × Fin n)) :=
    notMem_of_isCooperMubayiConfig_of_card_inter_eq_two h' h (Ne.symm hne) hinter'
  have hsub₁ : ({P₀, P₁, P₂} : Finset (Fin n × Fin n)) ∩ {P₀', P₁', P₂'} ⊆ {P₁, P₂} := by
    intro q hq
    rcases mem_inter.mp hq with ⟨hq1, hq2⟩
    rcases mem_insert.mp hq1 with rfl | hq12
    · exact absurd hq2 hnot0
    · exact hq12
  have hsub₂ : ({P₀, P₁, P₂} : Finset (Fin n × Fin n)) ∩ {P₀', P₁', P₂'} ⊆ {P₁', P₂'} := by
    intro q hq
    rcases mem_inter.mp hq with ⟨hq1, hq2⟩
    rcases mem_insert.mp hq2 with rfl | hq12'
    · exact absurd hq1 hnot0'
    · exact hq12'
  have hEq₁ : ({P₀, P₁, P₂} : Finset (Fin n × Fin n)) ∩ {P₀', P₁', P₂'} = {P₁, P₂} :=
    eq_of_subset_of_card_le hsub₁ (by
      calc #({P₁, P₂} : Finset (Fin n × Fin n))
          ≤ #{P₂} + 1 := card_insert_le P₁ {P₂}
        _ = 2 := by simp
        _ = #(({P₀, P₁, P₂} : Finset (Fin n × Fin n)) ∩ {P₀', P₁', P₂'}) := hinter.symm)
  have hEq₂ : ({P₀, P₁, P₂} : Finset (Fin n × Fin n)) ∩ {P₀', P₁', P₂'} = {P₁', P₂'} :=
    eq_of_subset_of_card_le hsub₂ (by
      calc #({P₁', P₂'} : Finset (Fin n × Fin n))
          ≤ #{P₂'} + 1 := card_insert_le P₁' {P₂'}
        _ = 2 := by simp
        _ = #(({P₀, P₁, P₂} : Finset (Fin n × Fin n)) ∩ {P₀', P₁', P₂'}) := hinter.symm)
  have hpair : ({P₁, P₂} : Finset (Fin n × Fin n)) = {P₁', P₂'} := hEq₁.symm.trans hEq₂
  rcases isCooperMubayiConfig_iff.mp h with ⟨hx01, _, hy02, hx02⟩
  rcases isCooperMubayiConfig_iff.mp h' with ⟨hx01', _, hy02', hx02'⟩
  have hx12 : P₁.1 < P₂.1 := hx01.symm.trans_lt hx02
  have hx12' : P₁'.1 < P₂'.1 := hx01'.symm.trans_lt hx02'
  have hP₁mem : P₁ ∈ ({P₁', P₂'} : Finset (Fin n × Fin n)) :=
    hpair ▸ mem_insert_self P₁ {P₂}
  have hP₂mem : P₂ ∈ ({P₁', P₂'} : Finset (Fin n × Fin n)) :=
    hpair ▸ mem_insert_of_mem (mem_singleton_self P₂)
  simp only [mem_insert, mem_singleton] at hP₁mem hP₂mem
  have h11 : P₁ = P₁' := by
    rcases hP₁mem with h11 | h12
    · exact h11
    · rcases hP₂mem with h21 | h22
      · exact absurd ((h12 ▸ hx12).trans (h21 ▸ hx12')) (lt_irrefl _)
      · exact absurd (h12.trans h22.symm) fun hEq ↦ hx12.ne (congrArg Prod.fst hEq)
  have h22 : P₂ = P₂' := by
    rcases hP₂mem with h21 | h22
    · exact absurd (h11.trans h21.symm) fun hEq ↦ hx12.ne (congrArg Prod.fst hEq)
    · exact h22
  apply hne
  refine Prod.ext ?_ ?_
  · rw [hx01, h11, ← hx01']
  · rw [hy02, h22, ← hy02']

end CenterIntersection

/-! ### 5. Freeness for non-trivial tight `3`-trees -/

section TightTreeFreeness

/-- Every tight `3`-tree subhypergraph `T` of `cooperMubayiGraph n` has all of its hyperedges
sharing a common center and is therefore trivial (`¬ IsNontrivial T`). -/
theorem not_isNontrivial_of_edges_subset_cooperMubayiGraph {n : ℕ}
    {T : TauCeti.UniformHypergraph 3 (Fin n × Fin n)}
    (hsub : T.edges ⊆ (cooperMubayiGraph n).edges) (hT : T.IsTightTree) :
    ¬ IsNontrivial T := by
  rw [isNontrivial_iff_of_isTightTree hT]
  push Not
  rcases TauCeti.UniformHypergraph.isTightTree_iff.mp hT with ⟨t, e, hord⟩
  rcases TauCeti.UniformHypergraph.isTightTreeOrdering_iff.mp hord with ⟨ht, himg, hstep⟩
  have he_cm : ∀ i : Fin t, e i ∈ (cooperMubayiGraph n).edges := fun i ↦
    hsub (hord.mem_edges i)
  let i₀ : Fin t := ⟨0, ht⟩
  have hsame : ∀ k : ℕ, (hk : k < t) →
      cooperMubayiCenter (e ⟨k, hk⟩) (he_cm ⟨k, hk⟩) = cooperMubayiCenter (e i₀) (he_cm i₀) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rfl
      · let i : Fin t := ⟨k, hk⟩
        obtain ⟨z, p, hpi, hzi, hfresh, herase_sub⟩ := hstep i hkpos
        have hinter_eq : e i ∩ e p = (e i).erase z := by
          apply Subset.antisymm
          · intro u hu
            rcases mem_inter.mp hu with ⟨hui, hup⟩
            exact mem_erase.mpr ⟨fun huz ↦ hfresh p hpi (huz ▸ hup), hui⟩
          · exact subset_inter (erase_subset z (e i)) herase_sub
        have hinter_card : #(e i ∩ e p) = 2 := by
          rw [hinter_eq]
          have hcard : #(e i) = 3 := T.edge_card (e i) (hord.mem_edges i)
          have hadd := card_erase_add_one hzi
          omega
        exact (cooperMubayiCenter_eq_of_card_inter_eq_two (he_cm i) (he_cm p) hinter_card).trans
          (ih p.1 hpi p.2)
  refine ⟨cooperMubayiCenter (e i₀) (he_cm i₀), fun f hf ↦ ?_⟩
  rcases mem_image.mp (himg ▸ hf) with ⟨i, -, rfl⟩
  rw [← hsame i.1 i.2]
  exact cooperMubayiCenter_mem (e i) (he_cm i)

/-- The Cooper–Mubayi `3`-graph `cooperMubayiGraph n` is `T`-free for every non-trivial tight
`3`-tree `T`. -/
theorem isFreeOf_cooperMubayiGraph {U : Type*} [DecidableEq U]
    {T : TauCeti.UniformHypergraph 3 U} (hT : T.IsTightTree) (hnt : IsNontrivial T)
    (n : ℕ) : IsFreeOf T (cooperMubayiGraph n) := by
  rw [isFreeOf_iff]
  intro hc
  obtain ⟨T', hsub, -, hT', hnt'⟩ := exists_subhypergraph_of_containsCopy hc
  exact not_isNontrivial_of_edges_subset_cooperMubayiGraph hsub (hT'.mp hT) (hnt'.mp hnt)

/-- Sharpness and non-vacuity witness on `Fin 6 × Fin 6`: `cooperMubayiGraph 6` contains two
distinct L-shape hyperedges intersecting in `2` vertices (with common center `(1, 1)`), forming a
trivial `2`-edge tight `3`-tree inside `cooperMubayiGraph 6`. -/
theorem exists_trivial_two_edge_tightTree_subset_cooperMubayiGraph_six :
    ∃ T : TauCeti.UniformHypergraph 3 (Fin 6 × Fin 6),
      T.edges ⊆ (cooperMubayiGraph 6).edges ∧ #T.edges = 2 ∧
        T.IsTightTree ∧ ¬ IsNontrivial T := by
  let e₀ : Finset (Fin 6 × Fin 6) := cooperMubayiGridExampleEdge
  let e₁ : Finset (Fin 6 × Fin 6) := {((1 : Fin 6), (1 : Fin 6)), (1, 4), (4, 1)}
  have hcfg₁ : IsCooperMubayiConfig ((1 : Fin 6), (1 : Fin 6)) (1, 4) (4, 1) := by
    simp [isCooperMubayiConfig_iff]
  have he₀ : e₀ ∈ (cooperMubayiGraph 6).edges := cooperMubayiGridExampleEdge_mem_edges
  have he₁ : e₁ ∈ (cooperMubayiGraph 6).edges :=
    mem_cooperMubayiGraph_edges_iff.mpr
      (isCooperMubayiEdge_iff.mpr ⟨(1, 1), (1, 4), (4, 1), hcfg₁, rfl⟩)
  have hne : e₀ ≠ e₁ := by
    intro hEq
    have hmem : ((4 : Fin 6), (1 : Fin 6)) ∈ e₀ :=
      hEq.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    simp [e₀, cooperMubayiGridExampleEdge_def] at hmem
  let T : TauCeti.UniformHypergraph 3 (Fin 6 × Fin 6) :=
    { edges := {e₀, e₁}
      edge_card := fun e he ↦ by
        rcases mem_insert.mp he with rfl | he'
        · exact (cooperMubayiGraph 6).edge_card e₀ he₀
        · rw [mem_singleton.mp he']; exact (cooperMubayiGraph 6).edge_card e₁ he₁ }
  have hsub : T.edges ⊆ (cooperMubayiGraph 6).edges :=
    insert_subset he₀ (singleton_subset_iff.mpr he₁)
  have hcard : #T.edges = 2 := card_pair hne
  have hT : T.IsTightTree := by
    refine TauCeti.UniformHypergraph.isTightTree_iff.mpr
      ⟨2, ![e₀, e₁], TauCeti.UniformHypergraph.isTightTreeOrdering_iff.mpr ⟨by omega, ?_, ?_⟩⟩
    · ext f
      simp only [T, mem_image, mem_univ, true_and, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_insert, mem_singleton, eq_comm]
    · intro i hi
      have hi1 : i = 1 := by ext; omega
      subst hi1
      refine ⟨(4, 1), 0, by decide, by simp [e₁], fun h hh ↦ ?_, fun q hq ↦ ?_⟩
      · have hh0 : h = 0 := by ext; omega
        subst hh0
        simp [e₀, cooperMubayiGridExampleEdge_def]
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
          mem_erase, e₁, e₀, cooperMubayiGridExampleEdge_def, mem_insert, mem_singleton] at hq ⊢
        rcases hq with ⟨hne4, rfl | rfl | hEq⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd hEq hne4
  exact ⟨T, hsub, hcard, hT, not_isNontrivial_of_edges_subset_cooperMubayiGraph hsub hT⟩

end TightTreeFreeness

/-! ### 6. Quadratic Ramsey lower bound for non-trivial tight `3`-trees -/

section RamseyLowerBound

/-- Discrete Cooper–Mubayi Ramsey lower bound: for every non-trivial tight `3`-tree `T` and every
`1 ≤ n`, `(n / 2) ^ 2 + 1 ≤ ramseyNumber T n`. -/
theorem div_two_sq_add_one_le_ramseyNumber_three {U : Type*} [DecidableEq U]
    {T : TauCeti.UniformHypergraph 3 U} (hT : T.IsTightTree) (hnt : IsNontrivial T)
    {n : ℕ} (hn : 1 ≤ n) :
    (n / 2) ^ 2 + 1 ≤ ramseyNumber T n := by
  by_cases hn2 : 2 ≤ n
  · let m : ℕ := n / 2
    have hm : 1 ≤ m := by omega
    have hfree : IsFreeOf T (cooperMubayiGraph m) := isFreeOf_cooperMubayiGraph hT hnt m
    have hind : indepNumber (cooperMubayiGraph m) < n :=
      (indepNumber_cooperMubayiGraph_lt hm).trans_le (by omega)
    have hle :=
      card_add_one_le_ramseyNumber_of_isFreeOf_of_indepNumber_lt (by decide : 1 ≤ 3) hfree hind
    have hcard : Fintype.card (Fin m × Fin m) = m ^ 2 := by simp [sq]
    rwa [hcard] at hle
  · have hn1 : n = 1 := by omega
    subst hn1
    simpa using le_ramseyNumber_of_edges_nonempty (by decide : 1 ≤ 3) hT.edges_nonempty

/-- Explicit quadratic Ramsey lower bound for non-trivial tight `3`-trees: for every non-trivial
tight `3`-tree `T` and every `1 ≤ n`, `(1 / 5 : ℝ) * n ^ 2 ≤ ramseyNumber T n`. -/
theorem one_fifth_mul_sq_le_ramseyNumber_three {U : Type*} [DecidableEq U]
    {T : TauCeti.UniformHypergraph 3 U} (hT : T.IsTightTree) (hnt : IsNontrivial T)
    {n : ℕ} (hn : 1 ≤ n) :
    (1 / 5 : ℝ) * (n : ℝ) ^ 2 ≤ (ramseyNumber T n : ℝ) := by
  let m : ℕ := n / 2
  have hram : m ^ 2 + 1 ≤ ramseyNumber T n :=
    div_two_sq_add_one_le_ramseyNumber_three hT hnt hn
  have hram_real : (m : ℝ) ^ 2 + 1 ≤ (ramseyNumber T n : ℝ) := by exact_mod_cast hram
  have hn_le : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast (show n ≤ 2 * m + 1 by omega)
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith [sq_nonneg ((m : ℝ) - 2)]

/-- Existential quadratic Ramsey lower bound for non-trivial tight `3`-trees: there exists a
positive constant `c₁ > 0` such that `c₁ * n ^ 2 ≤ ramseyNumber T n` for every `1 ≤ n`. -/
theorem exists_ramseyNumber_lower_bound_three {U : Type*} [DecidableEq U]
    {T : TauCeti.UniformHypergraph 3 U} (hT : T.IsTightTree) (hnt : IsNontrivial T) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ n : ℕ, 1 ≤ n → c₁ * (n : ℝ) ^ 2 ≤ (ramseyNumber T n : ℝ) :=
  ⟨1 / 5, by norm_num, fun _ hn ↦ one_fifth_mul_sq_le_ramseyNumber_three hT hnt hn⟩

/-- Non-vacuity specialization of `one_fifth_mul_sq_le_ramseyNumber_three` to the `4`-edge
`3`-uniform tight path `tightPath 3 6` on `Fin 6`. -/
theorem one_fifth_mul_sq_le_ramseyNumber_tightPath_three_six {n : ℕ} (hn : 1 ≤ n) :
    (1 / 5 : ℝ) * (n : ℝ) ^ 2 ≤
      (ramseyNumber (TauCeti.UniformHypergraph.tightPath 3 6) n : ℝ) := by
  obtain ⟨hT, hnt, -⟩ := isTightTree_and_isNontrivial_tightPath_two_mul (by decide : 1 ≤ 3)
  exact one_fifth_mul_sq_le_ramseyNumber_three hT hnt hn

end RamseyLowerBound

end Papers.arxiv_2412_19461
