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

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2412_19461.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The `4`-Uniform Construction and Tight `4`-Tree Ramsey Lower Bounds

This module formalizes the `4`-uniform grid construction $H_4$ on $[n]^3$ (`Fin 3 → Fin n`), its
independence-number and tight-tree-freeness properties, the $\Omega(n^3)$ lower bound for tight
`4`-tree Ramsey numbers, and the cyclically symmetric counterexample demonstrating the necessity of
asymmetry, from Jiaxi Nie, *On tight tree-complete hypergraph Ramsey numbers* (`arXiv:2412.19461`):

1. **Signed-lexicographic digraphs (`digraphT1`, `digraphT2`, `digraphT3`, `digraphT`)**:
   axis-plane tournament digraphs on `Fin 3 → Fin n`, irreflexivity, asymmetry, transitivity,
   fiberwise tournament trichotomy (`digraphT_trichotomous_of_eq`), exact out-degree formulas, and
   `7 × 7` slice out-neighborhood witnesses (`24` vertices from `![3, 3, 3]` in `Fin 3 → Fin 7`).
2. **Pairwise distinctness (`pairwise_ne_of_digraphT_adj`, `card_four_of_digraphT_adj`)** and the
   `4`-uniform hypergraph **`fourUniformGraph`** (`IsFourUniformConfig`, `IsFourUniformEdge`).
3. **Independence number bound (`exists_edge_subset_fourUniformGraph_of_card_ge`,
   `indepNumber_fourUniformGraph_lt`)**: `indepNumber (fourUniformGraph n) < 10 * n` for `1 ≤ n`.
4. **Ranking functions and center agreement (`rankF21`, `rankF2m1m3`, `rankF2m3`, `rankF13`,
   `fourUniformCenter`, `fourUniformCenter_eq_of_card_inter_eq_three`)**: every hyperedge has a
   unique center, shared across any pair of hyperedges intersecting in at least `3` vertices.
5. **Tight `4`-tree freeness and Ramsey lower bounds (`isFreeOf_fourUniformGraph`,
   `one_div_8000_mul_cube_le_ramseyNumber_four`, `exists_ramseyNumber_lower_bound_four`)**.
6. **Necessity of asymmetry (`symDigraphT1`, `symDigraphT2`, `symDigraphT3`,
   `symFourUniformGraph`, `symmetric_construction_counterexample`)**.

## Main declarations

- `Papers.arxiv_2412_19461.digraphT1`, `digraphT2`, `digraphT3`, `digraphT`,
  `digraphT_trichotomous_of_eq`, `card_outNeighbors_digraphT_seven_center`
- `Papers.arxiv_2412_19461.pairwise_ne_of_digraphT_adj`, `card_four_of_digraphT_adj`,
  `IsFourUniformConfig`, `IsFourUniformEdge`, `fourUniformGraph`, `mem_fourUniformGraph_edges_iff`
- `Papers.arxiv_2412_19461.exists_edge_subset_fourUniformGraph_of_card_ge`,
  `exists_edge_subset_fourUniformGraph`, `indepNumber_fourUniformGraph_lt`
- `Papers.arxiv_2412_19461.rankF21`, `rankF2m1m3`, `rankF2m3`, `rankF13`,
  `isFourUniformConfig_center_eq_of_three_le_card_inter`, `fourUniformCenter`,
  `fourUniformCenter_eq_of_card_inter_eq_three`
- `Papers.arxiv_2412_19461.not_isNontrivial_of_edges_subset_fourUniformGraph`,
  `isFreeOf_fourUniformGraph`, `div_ten_cube_add_one_le_ramseyNumber_four`,
  `one_div_8000_mul_cube_le_ramseyNumber_four`, `exists_ramseyNumber_lower_bound_four`
- `Papers.arxiv_2412_19461.symDigraphT1`, `symDigraphT2`, `symDigraphT3`,
  `IsSymFourUniformConfig`, `IsSymFourUniformEdge`, `symFourUniformGraph`,
  `symmetric_construction_counterexample`

## Source correspondence

All references below refer to `main.tex`:

- Section 4, lines 225–356: `digraphT1`, `digraphT2`, `digraphT3`, `digraphT`,
  `digraphT_trichotomous_of_eq`, `card_outNeighbors_digraphT_seven_center`.
- Section 4, Proposition 4.1 (`\label{prop:disjoint}`, lines 359–361) & line 364:
  `pairwise_ne_of_digraphT_adj`, `card_four_of_digraphT_adj`, `IsFourUniformConfig`,
  `IsFourUniformEdge`, `fourUniformGraph`.
- Section 4, Proposition 4.2 (`\label{prop:independence_4}`, lines 366–378):
  `exists_edge_subset_fourUniformGraph_of_card_ge`, `exists_edge_subset_fourUniformGraph`,
  `indepNumber_fourUniformGraph_lt`.
- Section 4, Proposition 4.3 (`\label{prop:center_4}`, lines 380–468): `rankF21`, `rankF2m1m3`,
  `rankF2m3`,
  `rankF13`, `isFourUniformConfig_center_eq_of_three_le_card_inter`, `fourUniformCenter`,
  `fourUniformCenter_eq_of_card_inter_eq_three`.
- Section 4, Proposition 4.4 (`\label{prop:forbiden_4}`, lines 470–476) & Theorem 1.1
  (`\label{thm:main}`, line 478): `not_isNontrivial_of_edges_subset_fourUniformGraph`,
  `isFreeOf_fourUniformGraph`, `div_ten_cube_add_one_le_ramseyNumber_four`,
  `one_div_8000_mul_cube_le_ramseyNumber_four`, `exists_ramseyNumber_lower_bound_four`.
- Section 5, Concluding Remark 2 (lines 484–518): `symDigraphT1`, `symDigraphT2`, `symDigraphT3`,
  `IsSymFourUniformConfig`, `IsSymFourUniformEdge`, `symFourUniformGraph`,
  `symmetric_construction_counterexample`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2412_19461

/-! ### 1. Signed-lexicographic digraphs `T_1`, `T_2`, `T_3` on `Fin 3 → Fin n` -/

section Digraphs

/-- First signed-lexicographic digraph on `Fin 3 → Fin n`: `P → Q` holds iff `P 0 = Q 0` and either
`P 1 < Q 1`, or `P 1 = Q 1` and `Q 2 < P 2`. -/
def digraphT1 (n : ℕ) : Digraph (Fin 3 → Fin n) where
  Adj P Q := P 0 = Q 0 ∧ (P 1 < Q 1 ∨ (P 1 = Q 1 ∧ Q 2 < P 2))

/-- Definitional unfolding of `digraphT1 n`. -/
lemma digraphT1_def (n : ℕ) :
    digraphT1 n = ⟨fun P Q ↦ P 0 = Q 0 ∧ (P 1 < Q 1 ∨ (P 1 = Q 1 ∧ Q 2 < P 2))⟩ := by rfl

/-- Adjacency characterization in `digraphT1 n`. -/
@[simp, grind =] theorem digraphT1_adj {n : ℕ} {P Q : Fin 3 → Fin n} :
    (digraphT1 n).Adj P Q ↔ P 0 = Q 0 ∧ (P 1 < Q 1 ∨ (P 1 = Q 1 ∧ Q 2 < P 2)) := Iff.rfl

/-- Decidability of adjacency in `digraphT1 n`. -/
instance instDecidableRelDigraphT1Adj (n : ℕ) : DecidableRel (digraphT1 n).Adj :=
  fun P Q ↦ inferInstanceAs (Decidable (P 0 = Q 0 ∧ (P 1 < Q 1 ∨ (P 1 = Q 1 ∧ Q 2 < P 2))))

/-- Second signed-lexicographic digraph on `Fin 3 → Fin n`: `P → Q` holds iff `P 1 = Q 1` and
either `P 0 < Q 0`, or `P 0 = Q 0` and `P 2 < Q 2`. -/
def digraphT2 (n : ℕ) : Digraph (Fin 3 → Fin n) where
  Adj P Q := P 1 = Q 1 ∧ (P 0 < Q 0 ∨ (P 0 = Q 0 ∧ P 2 < Q 2))

/-- Definitional unfolding of `digraphT2 n`. -/
lemma digraphT2_def (n : ℕ) :
    digraphT2 n = ⟨fun P Q ↦ P 1 = Q 1 ∧ (P 0 < Q 0 ∨ (P 0 = Q 0 ∧ P 2 < Q 2))⟩ := by rfl

/-- Adjacency characterization in `digraphT2 n`. -/
@[simp, grind =] theorem digraphT2_adj {n : ℕ} {P Q : Fin 3 → Fin n} :
    (digraphT2 n).Adj P Q ↔ P 1 = Q 1 ∧ (P 0 < Q 0 ∨ (P 0 = Q 0 ∧ P 2 < Q 2)) := Iff.rfl

/-- Decidability of adjacency in `digraphT2 n`. -/
instance instDecidableRelDigraphT2Adj (n : ℕ) : DecidableRel (digraphT2 n).Adj :=
  fun P Q ↦ inferInstanceAs (Decidable (P 1 = Q 1 ∧ (P 0 < Q 0 ∨ (P 0 = Q 0 ∧ P 2 < Q 2))))

/-- Third signed-lexicographic digraph on `Fin 3 → Fin n`: `P → Q` holds iff `P 2 = Q 2` and either
`Q 1 < P 1`, or `P 1 = Q 1` and `Q 0 < P 0`. -/
def digraphT3 (n : ℕ) : Digraph (Fin 3 → Fin n) where
  Adj P Q := P 2 = Q 2 ∧ (Q 1 < P 1 ∨ (P 1 = Q 1 ∧ Q 0 < P 0))

/-- Definitional unfolding of `digraphT3 n`. -/
lemma digraphT3_def (n : ℕ) :
    digraphT3 n = ⟨fun P Q ↦ P 2 = Q 2 ∧ (Q 1 < P 1 ∨ (P 1 = Q 1 ∧ Q 0 < P 0))⟩ := by rfl

/-- Adjacency characterization in `digraphT3 n`. -/
@[simp, grind =] theorem digraphT3_adj {n : ℕ} {P Q : Fin 3 → Fin n} :
    (digraphT3 n).Adj P Q ↔ P 2 = Q 2 ∧ (Q 1 < P 1 ∨ (P 1 = Q 1 ∧ Q 0 < P 0)) := Iff.rfl

/-- Decidability of adjacency in `digraphT3 n`. -/
instance instDecidableRelDigraphT3Adj (n : ℕ) : DecidableRel (digraphT3 n).Adj :=
  fun P Q ↦ inferInstanceAs (Decidable (P 2 = Q 2 ∧ (Q 1 < P 1 ∨ (P 1 = Q 1 ∧ Q 0 < P 0))))

/-- Indexed family of the three signed-lexicographic digraphs on `Fin 3 → Fin n`. -/
def digraphT (n : ℕ) : Fin 3 → Digraph (Fin 3 → Fin n)
  | 0 => digraphT1 n
  | 1 => digraphT2 n
  | 2 => digraphT3 n

/-- Definitional unfolding of `digraphT n`. -/
lemma digraphT_def (n : ℕ) (i : Fin 3) :
    digraphT n i = match i with | 0 => digraphT1 n | 1 => digraphT2 n | 2 => digraphT3 n := by rfl

/-- Evaluation of `digraphT n` at index `0`. -/
@[simp, grind =] lemma digraphT_zero (n : ℕ) : digraphT n 0 = digraphT1 n := by rfl

/-- Evaluation of `digraphT n` at index `1`. -/
@[simp, grind =] lemma digraphT_one (n : ℕ) : digraphT n 1 = digraphT2 n := by rfl

/-- Evaluation of `digraphT n` at index `2`. -/
@[simp, grind =] lemma digraphT_two (n : ℕ) : digraphT n 2 = digraphT3 n := by rfl

/-- Decidability of adjacency in `digraphT n i`. -/
instance instDecidableRelDigraphTAdj (n : ℕ) (i : Fin 3) : DecidableRel (digraphT n i).Adj :=
  match i with
  | ⟨0, _⟩ => by
    rw [show (⟨0, _⟩ : Fin 3) = 0 from rfl, digraphT_zero]; exact instDecidableRelDigraphT1Adj n
  | ⟨1, _⟩ => by
    rw [show (⟨1, _⟩ : Fin 3) = 1 from rfl, digraphT_one]; exact instDecidableRelDigraphT2Adj n
  | ⟨2, _⟩ => by
    rw [show (⟨2, _⟩ : Fin 3) = 2 from rfl, digraphT_two]; exact instDecidableRelDigraphT3Adj n

/-- Every edge in `digraphT n i` preserves the `i`-th coordinate. -/
theorem eq_coord_of_digraphT_adj {n : ℕ} {i : Fin 3} {P Q : Fin 3 → Fin n}
    (h : (digraphT n i).Adj P Q) : P i = Q i := by fin_cases i <;> exact h.1

/-- Each digraph `digraphT n i` is irreflexive. -/
theorem digraphT_irrefl {n : ℕ} (i : Fin 3) (P : Fin 3 → Fin n) : ¬ (digraphT n i).Adj P P := by
  fin_cases i <;> simp

/-- Adjacent vertices in `digraphT n i` are distinct. -/
theorem ne_of_digraphT_adj {n : ℕ} {i : Fin 3} {P Q : Fin 3 → Fin n}
    (h : (digraphT n i).Adj P Q) : P ≠ Q := fun hEq ↦ digraphT_irrefl i P (hEq ▸ h)

/-- Adjacent vertices in `digraphT1 n` are distinct. -/
theorem ne_of_digraphT1_adj {n : ℕ} {P Q : Fin 3 → Fin n} (h : (digraphT1 n).Adj P Q) : P ≠ Q :=
  ne_of_digraphT_adj (i := 0) h

/-- Adjacent vertices in `digraphT2 n` are distinct. -/
theorem ne_of_digraphT2_adj {n : ℕ} {P Q : Fin 3 → Fin n} (h : (digraphT2 n).Adj P Q) : P ≠ Q :=
  ne_of_digraphT_adj (i := 1) h

/-- Adjacent vertices in `digraphT3 n` are distinct. -/
theorem ne_of_digraphT3_adj {n : ℕ} {P Q : Fin 3 → Fin n} (h : (digraphT3 n).Adj P Q) : P ≠ Q :=
  ne_of_digraphT_adj (i := 2) h

/-- Each digraph `digraphT n i` is asymmetric. -/
theorem digraphT_asymm {n : ℕ} (i : Fin 3) {P Q : Fin 3 → Fin n}
    (h : (digraphT n i).Adj P Q) : ¬ (digraphT n i).Adj Q P := by
  fin_cases i
  · simp only [Fin.zero_eta, digraphT_zero, digraphT1_adj, Fin.lt_def] at h ⊢; omega
  · simp only [Fin.mk_one, digraphT_one, digraphT2_adj, Fin.lt_def] at h ⊢; omega
  · simp only [Fin.reduceFinMk, digraphT_two, digraphT3_adj, Fin.lt_def] at h ⊢; omega

/-- Each digraph `digraphT n i` is transitive. -/
theorem digraphT_trans {n : ℕ} (i : Fin 3) {P Q R : Fin 3 → Fin n}
    (hPQ : (digraphT n i).Adj P Q) (hQR : (digraphT n i).Adj Q R) :
    (digraphT n i).Adj P R := by
  fin_cases i
  · simp only [Fin.zero_eta, digraphT_zero, digraphT1_adj, Fin.lt_def, Fin.ext_iff] at hPQ hQR ⊢
    omega
  · simp only [Fin.mk_one, digraphT_one, digraphT2_adj, Fin.lt_def, Fin.ext_iff] at hPQ hQR ⊢
    omega
  · simp only [Fin.reduceFinMk, digraphT_two, digraphT3_adj, Fin.lt_def, Fin.ext_iff] at hPQ hQR ⊢
    omega

/-- Fiberwise tournament trichotomy: for any `i : Fin 3` and distinct points `P ≠ Q` sharing their
`i`-th coordinate (`P i = Q i`), either `(digraphT n i).Adj P Q` or `(digraphT n i).Adj Q P`. -/
theorem digraphT_trichotomous_of_eq {n : ℕ} (i : Fin 3) {P Q : Fin 3 → Fin n}
    (hne : P ≠ Q) (heq : P i = Q i) :
    (digraphT n i).Adj P Q ∨ (digraphT n i).Adj Q P := by
  have hcoord : ¬ (P 0 = Q 0 ∧ P 1 = Q 1 ∧ P 2 = Q 2) := fun ⟨h0, h1, h2⟩ ↦
    hne (funext fun k ↦ by fin_cases k <;> assumption)
  fin_cases i
  · simp only [Fin.zero_eta, digraphT_zero, digraphT1_adj, Fin.ext_iff, Fin.lt_def] at hcoord heq ⊢
    omega
  · simp only [Fin.mk_one, digraphT_one, digraphT2_adj, Fin.ext_iff, Fin.lt_def] at hcoord heq ⊢
    omega
  · simp only [Fin.reduceFinMk, digraphT_two, digraphT3_adj, Fin.ext_iff, Fin.lt_def]
      at hcoord heq ⊢
    omega

/-! #### Exact out-degree formulas and `7 × 7` grid slice witnesses -/

private def sliceEmb0 {n : ℕ} (x : Fin n) : Fin n × Fin n ↪ (Fin 3 → Fin n) :=
  ⟨fun bc ↦ ![x, bc.1, bc.2], fun _ _ h ↦ Prod.ext (congrFun h 1) (congrFun h 2)⟩

private def sliceEmb1 {n : ℕ} (y : Fin n) : Fin n × Fin n ↪ (Fin 3 → Fin n) :=
  ⟨fun ac ↦ ![ac.1, y, ac.2], fun _ _ h ↦ Prod.ext (congrFun h 0) (congrFun h 2)⟩

private def sliceEmb2 {n : ℕ} (z : Fin n) : Fin n × Fin n ↪ (Fin 3 → Fin n) :=
  ⟨fun ab ↦ ![ab.1, ab.2, z], fun _ _ h ↦ Prod.ext (congrFun h 0) (congrFun h 1)⟩

@[simp] private lemma sliceEmb0_apply {n : ℕ} (x : Fin n) (bc : Fin n × Fin n) :
    sliceEmb0 x bc = ![x, bc.1, bc.2] := rfl
@[simp] private lemma sliceEmb1_apply {n : ℕ} (y : Fin n) (ac : Fin n × Fin n) :
    sliceEmb1 y ac = ![ac.1, y, ac.2] := rfl
@[simp] private lemma sliceEmb2_apply {n : ℕ} (z : Fin n) (ab : Fin n × Fin n) :
    sliceEmb2 z ab = ![ab.1, ab.2, z] := rfl

/-- Exact out-degree of any vertex `P` in `digraphT1 n`. -/
theorem card_outNeighbors_digraphT1 {n : ℕ} (P : Fin 3 → Fin n) :
    #(univ.filter fun Q : Fin 3 → Fin n ↦ (digraphT1 n).Adj P Q) =
      (n - 1 - (P 1 : ℕ)) * n + (P 2 : ℕ) := by
  let S₁ : Finset (Fin n × Fin n) := Ioi (P 1) ×ˢ univ
  let S₂ : Finset (Fin n × Fin n) := {P 1} ×ˢ Iio (P 2)
  have hdisj : Disjoint S₁ S₂ := disjoint_left.mpr fun _ h₁ h₂ ↦ by
    simp only [S₁, S₂, mem_product, mem_Ioi, mem_singleton] at h₁ h₂; exact (ne_of_gt h₁.1) h₂.1
  have heq : univ.filter (fun Q : Fin 3 → Fin n ↦ (digraphT1 n).Adj P Q) =
      (S₁ ∪ S₂).map (sliceEmb0 (P 0)) := by
    ext Q
    simp only [mem_filter, mem_univ, true_and, digraphT1_adj, mem_map, mem_union, S₁, S₂,
      mem_product, mem_Ioi, mem_Iio, mem_singleton, and_true]
    refine ⟨fun ⟨h0, h12⟩ ↦ ⟨(Q 1, Q 2), h12.elim Or.inl fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2⟩,
      by ext k; fin_cases k <;> simp [h0]⟩, ?_⟩
    rintro ⟨⟨b, c⟩, hbc, rfl⟩
    simp only [sliceEmb0_apply, Matrix.cons_val_zero, Matrix.cons_val_one, true_and]
    exact hbc.elim Or.inl fun ⟨hb, hc⟩ ↦ Or.inr ⟨hb.symm, hc⟩
  rw [heq, card_map, card_union_of_disjoint hdisj]; simp [S₁, S₂, Fin.card_Ioi, Fin.card_Iio]

/-- Exact out-degree of any vertex `P` in `digraphT2 n`. -/
theorem card_outNeighbors_digraphT2 {n : ℕ} (P : Fin 3 → Fin n) :
    #(univ.filter fun Q : Fin 3 → Fin n ↦ (digraphT2 n).Adj P Q) =
      (n - 1 - (P 0 : ℕ)) * n + (n - 1 - (P 2 : ℕ)) := by
  let S₁ : Finset (Fin n × Fin n) := Ioi (P 0) ×ˢ univ
  let S₂ : Finset (Fin n × Fin n) := {P 0} ×ˢ Ioi (P 2)
  have hdisj : Disjoint S₁ S₂ := disjoint_left.mpr fun _ h₁ h₂ ↦ by
    simp only [S₁, S₂, mem_product, mem_Ioi, mem_singleton] at h₁ h₂; exact (ne_of_gt h₁.1) h₂.1
  have heq : univ.filter (fun Q : Fin 3 → Fin n ↦ (digraphT2 n).Adj P Q) =
      (S₁ ∪ S₂).map (sliceEmb1 (P 1)) := by
    ext Q
    simp only [mem_filter, mem_univ, true_and, digraphT2_adj, mem_map, mem_union, S₁, S₂,
      mem_product, mem_Ioi, mem_singleton, and_true]
    refine ⟨fun ⟨h1, h02⟩ ↦ ⟨(Q 0, Q 2), h02.elim Or.inl fun ⟨h0, h2⟩ ↦ Or.inr ⟨h0.symm, h2⟩,
      by ext k; fin_cases k <;> simp [h1]⟩, ?_⟩
    rintro ⟨⟨a, c⟩, hac, rfl⟩
    simp only [sliceEmb1_apply, Matrix.cons_val_zero, Matrix.cons_val_one, true_and]
    exact hac.elim Or.inl fun ⟨ha, hc⟩ ↦ Or.inr ⟨ha.symm, hc⟩
  rw [heq, card_map, card_union_of_disjoint hdisj]; simp [S₁, S₂, Fin.card_Ioi]

/-- Exact out-degree of any vertex `P` in `digraphT3 n`. -/
theorem card_outNeighbors_digraphT3 {n : ℕ} (P : Fin 3 → Fin n) :
    #(univ.filter fun Q : Fin 3 → Fin n ↦ (digraphT3 n).Adj P Q) =
      (P 1 : ℕ) * n + (P 0 : ℕ) := by
  let S₁ : Finset (Fin n × Fin n) := univ ×ˢ Iio (P 1)
  let S₂ : Finset (Fin n × Fin n) := Iio (P 0) ×ˢ {P 1}
  have hdisj : Disjoint S₁ S₂ := disjoint_left.mpr fun _ h₁ h₂ ↦ by
    simp only [S₁, S₂, mem_product, mem_Iio, mem_singleton] at h₁ h₂; exact (ne_of_lt h₁.2) h₂.2
  have heq : univ.filter (fun Q : Fin 3 → Fin n ↦ (digraphT3 n).Adj P Q) =
      (S₁ ∪ S₂).map (sliceEmb2 (P 2)) := by
    ext Q
    simp only [mem_filter, mem_univ, true_and, digraphT3_adj, mem_map, mem_union, S₁, S₂,
      mem_product, mem_Iio, mem_singleton]
    refine ⟨fun ⟨h2, h10⟩ ↦ ⟨(Q 0, Q 1), h10.elim Or.inl fun ⟨h1, h0⟩ ↦ Or.inr ⟨h0, h1.symm⟩,
      by ext k; fin_cases k <;> simp [h2]⟩, ?_⟩
    rintro ⟨⟨a, b⟩, hab, rfl⟩
    simp only [sliceEmb2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, true_and]
    exact hab.elim Or.inl fun ⟨ha, hb⟩ ↦ Or.inr ⟨hb.symm, ha⟩
  rw [heq, card_map, card_union_of_disjoint hdisj]; simp [S₁, S₂, Fin.card_Iio, Nat.mul_comm]

/-- For every `i : Fin 3`, `![3, 3, 3] : Fin 3 → Fin 7` has `24` (`3 * 7 + 3`) out-neighbors in
`digraphT 7 i`. -/
theorem card_outNeighbors_digraphT_seven_center (i : Fin 3) :
    #(univ.filter fun Q : Fin 3 → Fin 7 ↦ (digraphT 7 i).Adj ![3, 3, 3] Q) = 24 := by
  fin_cases i
  · simpa [Fin.zero_eta, digraphT_zero] using
      card_outNeighbors_digraphT1 (![3, 3, 3] : Fin 3 → Fin 7)
  · simpa [Fin.mk_one, digraphT_one] using
      card_outNeighbors_digraphT2 (![3, 3, 3] : Fin 3 → Fin 7)
  · simpa [Fin.reduceFinMk, digraphT_two] using
      card_outNeighbors_digraphT3 (![3, 3, 3] : Fin 3 → Fin 7)

end Digraphs

/-! ### 2. Pairwise distinctness of out-neighbors across `T_1`, `T_2`, `T_3` -/

section DisjointOutNeighbors

/-- If `P → P₁` in `digraphT1 n`, `P → P₂` in `digraphT2 n`, and `P → P₃` in `digraphT3 n`, then
`P₁`, `P₂`, and `P₃` are pairwise distinct. -/
theorem pairwise_ne_of_digraphT_adj {n : ℕ} {P P₁ P₂ P₃ : Fin 3 → Fin n}
    (h₁ : (digraphT1 n).Adj P P₁) (h₂ : (digraphT2 n).Adj P P₂) (h₃ : (digraphT3 n).Adj P P₃) :
    P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₂ ≠ P₃ := by
  rw [digraphT1_adj] at h₁; rw [digraphT2_adj] at h₂; rw [digraphT3_adj] at h₃
  refine ⟨fun h12 ↦ ?_, fun h13 ↦ ?_, fun h23 ↦ ?_⟩
  · subst h12; simp only [Fin.lt_def, Fin.ext_iff] at h₁ h₂; omega
  · subst h13; simp only [Fin.lt_def, Fin.ext_iff] at h₁ h₃; omega
  · subst h23; simp only [Fin.lt_def, Fin.ext_iff] at h₂ h₃; omega

/-- If `P → P₁` in `digraphT1 n`, `P → P₂` in `digraphT2 n`, and `P → P₃` in `digraphT3 n`, then
`{P, P₁, P₂, P₃}` has cardinality `4`. -/
theorem card_four_of_digraphT_adj {n : ℕ} {P P₁ P₂ P₃ : Fin 3 → Fin n}
    (h₁ : (digraphT1 n).Adj P P₁) (h₂ : (digraphT2 n).Adj P P₂) (h₃ : (digraphT3 n).Adj P P₃) :
    #({P, P₁, P₂, P₃} : Finset (Fin 3 → Fin n)) = 4 := by
  obtain ⟨h12, h13, h23⟩ := pairwise_ne_of_digraphT_adj h₁ h₂ h₃
  rw [card_insert_of_notMem
      (by simp [ne_of_digraphT1_adj h₁, ne_of_digraphT2_adj h₂, ne_of_digraphT3_adj h₃]),
    card_insert_of_notMem (by simp [h12, h13]), card_insert_of_notMem (by simp [h23]),
    card_singleton]

end DisjointOutNeighbors

/-! ### 3. The `4`-uniform hypergraph `fourUniformGraph` on `Fin 3 → Fin n` -/

section FourUniformGraph

/-- An ordered quadruple `(P₀, P₁, P₂, P₃)` in `Fin 3 → Fin n` is a valid `4`-uniform edge
configuration centered at `P₀` if `P₀ → P₁` in `digraphT1 n`, `P₀ → P₂` in `digraphT2 n`, and
`P₀ → P₃` in `digraphT3 n`. -/
def IsFourUniformConfig {n : ℕ} (P₀ P₁ P₂ P₃ : Fin 3 → Fin n) : Prop :=
  (digraphT1 n).Adj P₀ P₁ ∧ (digraphT2 n).Adj P₀ P₂ ∧ (digraphT3 n).Adj P₀ P₃

/-- Definitional unfolding of `IsFourUniformConfig`. -/
lemma isFourUniformConfig_def {n : ℕ} (P₀ P₁ P₂ P₃ : Fin 3 → Fin n) :
    IsFourUniformConfig P₀ P₁ P₂ P₃ =
      ((digraphT1 n).Adj P₀ P₁ ∧ (digraphT2 n).Adj P₀ P₂ ∧ (digraphT3 n).Adj P₀ P₃) := by rfl

/-- Logical characterization of `IsFourUniformConfig`. -/
@[grind =] lemma isFourUniformConfig_iff {n : ℕ} {P₀ P₁ P₂ P₃ : Fin 3 → Fin n} :
    IsFourUniformConfig P₀ P₁ P₂ P₃ ↔
      (digraphT1 n).Adj P₀ P₁ ∧ (digraphT2 n).Adj P₀ P₂ ∧ (digraphT3 n).Adj P₀ P₃ := Iff.rfl

/-- Equivalence of `IsFourUniformConfig` with indexed adjacency `∀ i : Fin 3`. -/
theorem isFourUniformConfig_iff_forall {n : ℕ} {P₀ P₁ P₂ P₃ : Fin 3 → Fin n} :
    IsFourUniformConfig P₀ P₁ P₂ P₃ ↔
      ∀ i : Fin 3, (digraphT n i).Adj P₀ (![P₁, P₂, P₃] i) := by
  rw [isFourUniformConfig_iff]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1, h 2⟩⟩

/-- Every `IsFourUniformConfig` spans `4` distinct vertices. -/
theorem IsFourUniformConfig.card_eq_four {n : ℕ} {P₀ P₁ P₂ P₃ : Fin 3 → Fin n}
    (h : IsFourUniformConfig P₀ P₁ P₂ P₃) : #({P₀, P₁, P₂, P₃} : Finset (Fin 3 → Fin n)) = 4 :=
  card_four_of_digraphT_adj h.1 h.2.1 h.2.2

/-- Edge predicate for the `4`-uniform construction on `Fin 3 → Fin n`. -/
def IsFourUniformEdge {n : ℕ} (e : Finset (Fin 3 → Fin n)) : Prop :=
  ∃ P₀ P₁ P₂ P₃ : Fin 3 → Fin n, IsFourUniformConfig P₀ P₁ P₂ P₃ ∧ e = {P₀, P₁, P₂, P₃}

/-- Definitional unfolding of `IsFourUniformEdge`. -/
lemma isFourUniformEdge_def {n : ℕ} (e : Finset (Fin 3 → Fin n)) :
    IsFourUniformEdge e = ∃ P₀ P₁ P₂ P₃ : Fin 3 → Fin n,
      IsFourUniformConfig P₀ P₁ P₂ P₃ ∧ e = {P₀, P₁, P₂, P₃} := by rfl

/-- Logical characterization of `IsFourUniformEdge`. -/
@[grind =] lemma isFourUniformEdge_iff {n : ℕ} {e : Finset (Fin 3 → Fin n)} :
    IsFourUniformEdge e ↔ ∃ P₀ P₁ P₂ P₃ : Fin 3 → Fin n,
      IsFourUniformConfig P₀ P₁ P₂ P₃ ∧ e = {P₀, P₁, P₂, P₃} := Iff.rfl

/-- Every `IsFourUniformEdge` has cardinality `4`. -/
theorem IsFourUniformEdge.card_eq_four {n : ℕ} {e : Finset (Fin 3 → Fin n)}
    (he : IsFourUniformEdge e) : #e = 4 := by
  rcases he with ⟨_, _, _, _, hc, rfl⟩; exact hc.card_eq_four

/-- The `4`-uniform hypergraph on `Fin 3 → Fin n` determined by `IsFourUniformEdge`. -/
noncomputable def fourUniformGraph (n : ℕ) : TauCeti.UniformHypergraph 4 (Fin 3 → Fin n) := by
  classical
  exact { edges := univ.filter IsFourUniformEdge
          edge_card := fun _ he ↦ (mem_filter.mp he).2.card_eq_four }

/-- Definitional unfolding of `fourUniformGraph n`. -/
lemma fourUniformGraph_def (n : ℕ) :
    fourUniformGraph n = (by
      classical
      exact { edges := univ.filter IsFourUniformEdge
              edge_card := fun _ he ↦ (mem_filter.mp he).2.card_eq_four }) := by rfl

/-- Edge-membership characterization for `fourUniformGraph n`. -/
@[simp, grind =] theorem mem_fourUniformGraph_edges_iff {n : ℕ} {e : Finset (Fin 3 → Fin n)} :
    e ∈ (fourUniformGraph n).edges ↔ IsFourUniformEdge e := by
  classical simp [fourUniformGraph_def]

/-- Any `IsFourUniformConfig P₀ P₁ P₂ P₃` determines a hyperedge `{P₀, P₁, P₂, P₃}` of
`fourUniformGraph n`. -/
theorem quad_mem_fourUniformGraph_edges {n : ℕ} {P₀ P₁ P₂ P₃ : Fin 3 → Fin n}
    (hc : IsFourUniformConfig P₀ P₁ P₂ P₃) :
    ({P₀, P₁, P₂, P₃} : Finset (Fin 3 → Fin n)) ∈ (fourUniformGraph n).edges :=
  mem_fourUniformGraph_edges_iff.mpr ⟨P₀, P₁, P₂, P₃, hc, rfl⟩

/-- For `2 ≤ n`, `fourUniformGraph n` has at least one hyperedge. -/
theorem edges_fourUniformGraph_nonempty {n : ℕ} (hn : 2 ≤ n) :
    (fourUniformGraph n).edges.Nonempty := by
  let a₀ : Fin n := ⟨0, by omega⟩; let a₁ : Fin n := ⟨1, by omega⟩
  have hlt : a₀ < a₁ := by simp [a₀, a₁]
  exact ⟨_, quad_mem_fourUniformGraph_edges (P₀ := ![a₁, a₀, a₀]) (P₁ := ![a₁, a₁, a₀])
    (P₂ := ![a₁, a₀, a₁]) (P₃ := ![a₀, a₀, a₀])
    ⟨⟨rfl, Or.inl hlt⟩, ⟨rfl, Or.inr ⟨rfl, hlt⟩⟩, ⟨rfl, Or.inr ⟨rfl, hlt⟩⟩⟩⟩

end FourUniformGraph

/-! ### 4. Independence number upper bound on `fourUniformGraph` -/

section IndependenceNumber

private def axisSlice {n : ℕ} (Y : Finset (Fin 3 → Fin n)) (i : Fin 3) (j : Fin n) :
    Finset (Fin 3 → Fin n) := Y.filter fun P ↦ P i = j

private def activePlanes {n : ℕ} (Y : Finset (Fin 3 → Fin n)) : Finset (Fin 3 × Fin n) :=
  univ.filter fun ij ↦ (axisSlice Y ij.1 ij.2).Nonempty

private lemma mem_activePlanes_iff {n : ℕ} {Y : Finset (Fin 3 → Fin n)} {ij : Fin 3 × Fin n} :
    ij ∈ activePlanes Y ↔ (axisSlice Y ij.1 ij.2).Nonempty := by
  rw [activePlanes, mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩

private lemma activePlanes_mono {n : ℕ} {Y₁ Y₂ : Finset (Fin 3 → Fin n)} (h : Y₁ ⊆ Y₂) :
    activePlanes Y₁ ⊆ activePlanes Y₂ := fun _ hij ↦
  mem_activePlanes_iff.mpr ((mem_activePlanes_iff.mp hij).mono (filter_subset_filter _ h))

private lemma exists_peeled_subset {n : ℕ} (Y : Finset (Fin 3 → Fin n)) :
    ∃ X' ⊆ Y, #Y ≤ #X' + 3 * #(activePlanes Y) ∧
      ∀ (i : Fin 3) (j : Fin n), axisSlice X' i j = ∅ ∨ 4 ≤ #(axisSlice X' i j) := by
  classical
  have hmain : ∀ k : ℕ, ∀ Z : Finset (Fin 3 → Fin n), #(activePlanes Z) = k →
      ∃ X' ⊆ Z, #Z ≤ #X' + 3 * k ∧
        ∀ (i : Fin 3) (j : Fin n), axisSlice X' i j = ∅ ∨ 4 ≤ #(axisSlice X' i j) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro Z hk
      by_cases hgood : ∀ (i : Fin 3) (j : Fin n), axisSlice Z i j = ∅ ∨ 4 ≤ #(axisSlice Z i j)
      · exact ⟨Z, Subset.rfl, by omega, hgood⟩
      · push Not at hgood
        rcases hgood with ⟨i, j, hnonempty, hlt⟩
        let Z' : Finset (Fin 3 → Fin n) := Z.filter fun P ↦ P i ≠ j
        have hZ'sub : Z' ⊆ Z := filter_subset _ Z
        have hcard_split : #(axisSlice Z i j) + #Z' = #Z :=
          card_filter_add_card_filter_not (fun P : Fin 3 → Fin n ↦ P i = j)
        have hij_notMem : (i, j) ∉ activePlanes Z' := by
          rw [mem_activePlanes_iff]; rintro ⟨P, hP⟩
          rw [axisSlice, mem_filter, mem_filter] at hP; exact hP.1.2 hP.2
        have hssub : activePlanes Z' ⊂ activePlanes Z :=
          (ssubset_iff_of_subset (activePlanes_mono hZ'sub)).mpr
            ⟨(i, j), mem_activePlanes_iff.mpr hnonempty, hij_notMem⟩
        have hk' : #(activePlanes Z') < k := hk ▸ card_lt_card hssub
        obtain ⟨X', hX'Z', hcardX', hgoodX'⟩ := ih #(activePlanes Z') hk' Z' rfl
        exact ⟨X', hX'Z'.trans hZ'sub, by omega, hgoodX'⟩
  exact hmain #(activePlanes Y) Y rfl

private lemma card_axisSlice_eq_sum {n : ℕ} (Z : Finset (Fin 3 → Fin n)) (i : Fin 3) :
    ∑ j : Fin n, #(axisSlice Z i j) = #Z :=
  (card_eq_sum_card_fiberwise (f := fun P : Fin 3 → Fin n ↦ P i) (t := univ)
    (fun _ _ ↦ mem_univ _)).symm

private lemma four_mul_card_zeroOutdeg_le {n : ℕ} (X' : Finset (Fin 3 → Fin n))
    (hgood : ∀ (i : Fin 3) (j : Fin n), axisSlice X' i j = ∅ ∨ 4 ≤ #(axisSlice X' i j))
    (i : Fin 3) :
    4 * #(X'.filter fun P ↦ ∀ Q ∈ X', ¬ (digraphT n i).Adj P Q) ≤ #X' := by
  let B : Finset (Fin 3 → Fin n) := X'.filter fun P ↦ ∀ Q ∈ X', ¬ (digraphT n i).Adj P Q
  have hfiber : ∀ j : Fin n, 4 * #(axisSlice B i j) ≤ #(axisSlice X' i j) := fun j ↦ by
    rcases hgood i j with hemp | hge4
    · have hsub : axisSlice B i j ⊆ axisSlice X' i j := filter_subset_filter _ (filter_subset _ X')
      rw [hemp, subset_empty] at hsub; simp [hsub, hemp]
    · have hle1 : #(axisSlice B i j) ≤ 1 := card_le_one.mpr fun P hP Q hQ ↦ by
        rw [axisSlice, mem_filter, mem_filter] at hP hQ; by_contra hne
        rcases digraphT_trichotomous_of_eq i hne (hP.2.trans hQ.2.symm) with hadj | hadj
        · exact hP.1.2 Q hQ.1.1 hadj
        · exact hQ.1.2 P hP.1.1 hadj
      omega
  calc 4 * #B = ∑ j : Fin n, 4 * #(axisSlice B i j) := by
        rw [← mul_sum, card_axisSlice_eq_sum B i]
    _ ≤ ∑ j : Fin n, #(axisSlice X' i j) := sum_le_sum fun j _ ↦ hfiber j
    _ = #X' := card_axisSlice_eq_sum X' i

/-- Every subset `X ⊆ Fin 3 → Fin n` (`1 ≤ n`) of cardinality `10 * n ≤ #X` contains a hyperedge of
`fourUniformGraph n`. -/
theorem exists_edge_subset_fourUniformGraph_of_card_ge {n : ℕ} (hn : 1 ≤ n)
    {X : Finset (Fin 3 → Fin n)} (hX : 10 * n ≤ #X) :
    ∃ e ∈ (fourUniformGraph n).edges, e ⊆ X := by
  obtain ⟨X', hX'sub, hcard, hgood⟩ := exists_peeled_subset X
  have hplanes : #(activePlanes X) ≤ 3 * n := (card_le_univ _).trans_eq (by simp)
  have hX'_pos : 1 ≤ #X' := by omega
  let B : Fin 3 → Finset (Fin 3 → Fin n) :=
    fun i ↦ X'.filter fun P ↦ ∀ Q ∈ X', ¬ (digraphT n i).Adj P Q
  have hB0 : 4 * #(B 0) ≤ #X' := four_mul_card_zeroOutdeg_le X' hgood 0
  have hB1 : 4 * #(B 1) ≤ #X' := four_mul_card_zeroOutdeg_le X' hgood 1
  have hB2 : 4 * #(B 2) ≤ #X' := four_mul_card_zeroOutdeg_le X' hgood 2
  have hunion : #(B 0 ∪ B 1 ∪ B 2) ≤ #(B 0) + #(B 1) + #(B 2) :=
    (card_union_le (B 0 ∪ B 1) (B 2)).trans (Nat.add_le_add_right (card_union_le (B 0) (B 1)) _)
  have hlt : #(B 0 ∪ B 1 ∪ B 2) < #X' := by omega
  obtain ⟨P₀, hP₀⟩ :=
    sdiff_nonempty.mpr fun hsub ↦ (not_le_of_gt hlt) (card_le_card hsub)
  rw [mem_sdiff, mem_union, mem_union] at hP₀
  rcases hP₀ with ⟨hP₀X', hnotB⟩; push Not at hnotB
  rcases hnotB with ⟨⟨hnotB0, hnotB1⟩, hnotB2⟩
  have hex : ∀ i : Fin 3, P₀ ∉ B i → ∃ Q ∈ X', (digraphT n i).Adj P₀ Q := fun i hi ↦ by
    rw [mem_filter] at hi; push Not at hi; exact hi hP₀X'
  obtain ⟨P₁, hP₁X', h₁⟩ := hex 0 hnotB0
  obtain ⟨P₂, hP₂X', h₂⟩ := hex 1 hnotB1
  obtain ⟨P₃, hP₃X', h₃⟩ := hex 2 hnotB2
  refine ⟨{P₀, P₁, P₂, P₃}, quad_mem_fourUniformGraph_edges ⟨h₁, h₂, h₃⟩, Subset.trans ?_ hX'sub⟩
  intro Q hQ; simp only [mem_insert, mem_singleton] at hQ
  rcases hQ with rfl | rfl | rfl | rfl <;> assumption

/-- Every `10 * n`-element subset of `Fin 3 → Fin n` (`1 ≤ n`) contains a hyperedge of
`fourUniformGraph n`. -/
theorem exists_edge_subset_fourUniformGraph {n : ℕ} (hn : 1 ≤ n)
    {X : Finset (Fin 3 → Fin n)} (hX : #X = 10 * n) :
    ∃ e ∈ (fourUniformGraph n).edges, e ⊆ X :=
  exists_edge_subset_fourUniformGraph_of_card_ge hn hX.symm.le

/-- For `1 ≤ n`, the independence number of `fourUniformGraph n` is strictly less than `10 * n`. -/
theorem indepNumber_fourUniformGraph_lt {n : ℕ} (hn : 1 ≤ n) :
    indepNumber (fourUniformGraph n) < 10 * n := by
  rw [indepNumber_lt_iff (by norm_num : 1 ≤ 4)]
  intro I hI; by_contra! hge
  obtain ⟨e, he, heI⟩ := exists_edge_subset_fourUniformGraph_of_card_ge hn hge
  exact TauCeti.UniformHypergraph.isStrongIndep_iff.mp hI e he heI

end IndependenceNumber

/-! ### 5. Ranking functions, center uniqueness, and intersection-`3` center agreement -/

section CenterAgreement

/-- Linear ranking function `(P 1 : ℤ) * (n + 1) + (P 0 : ℤ)` on `Fin 3 → Fin n`. -/
def rankF21 {n : ℕ} (P : Fin 3 → Fin n) : ℤ := (P 1 : ℤ) * ((n : ℤ) + 1) + (P 0 : ℤ)

/-- Definitional unfolding of `rankF21`. -/
lemma rankF21_def {n : ℕ} (P : Fin 3 → Fin n) :
    rankF21 P = (P 1 : ℤ) * ((n : ℤ) + 1) + (P 0 : ℤ) := by rfl

/-- Linear ranking function `(P 1 : ℤ) * (n + 1) ^ 2 - (P 0 : ℤ) * (n + 1) - (P 2 : ℤ)`. -/
def rankF2m1m3 {n : ℕ} (P : Fin 3 → Fin n) : ℤ :=
  (P 1 : ℤ) * ((n : ℤ) + 1) ^ 2 - (P 0 : ℤ) * ((n : ℤ) + 1) - (P 2 : ℤ)

/-- Definitional unfolding of `rankF2m1m3`. -/
lemma rankF2m1m3_def {n : ℕ} (P : Fin 3 → Fin n) :
    rankF2m1m3 P = (P 1 : ℤ) * ((n : ℤ) + 1) ^ 2 - (P 0 : ℤ) * ((n : ℤ) + 1) - (P 2 : ℤ) := by rfl

/-- Linear ranking function `(P 1 : ℤ) * (n + 1) - (P 2 : ℤ)` on `Fin 3 → Fin n`. -/
def rankF2m3 {n : ℕ} (P : Fin 3 → Fin n) : ℤ := (P 1 : ℤ) * ((n : ℤ) + 1) - (P 2 : ℤ)

/-- Definitional unfolding of `rankF2m3`. -/
lemma rankF2m3_def {n : ℕ} (P : Fin 3 → Fin n) :
    rankF2m3 P = (P 1 : ℤ) * ((n : ℤ) + 1) - (P 2 : ℤ) := by rfl

/-- Linear ranking function `(P 0 : ℤ) * (n + 1) + (P 2 : ℤ)` on `Fin 3 → Fin n`. -/
def rankF13 {n : ℕ} (P : Fin 3 → Fin n) : ℤ := (P 0 : ℤ) * ((n : ℤ) + 1) + (P 2 : ℤ)

/-- Definitional unfolding of `rankF13`. -/
lemma rankF13_def {n : ℕ} (P : Fin 3 → Fin n) :
    rankF13 P = (P 0 : ℤ) * ((n : ℤ) + 1) + (P 2 : ℤ) := by rfl

/-- `rankF21` is non-decreasing along `digraphT1 n`. -/
theorem rankF21_le_of_digraphT1_adj {n : ℕ} {P Q : Fin 3 → Fin n}
    (h : (digraphT1 n).Adj P Q) : rankF21 P ≤ rankF21 Q := by
  rw [digraphT1_adj] at h; rw [rankF21_def, rankF21_def, h.1]
  rcases h.2 with h1 | ⟨h1, _⟩
  · have : (P 1 : ℤ) < (Q 1 : ℤ) := by exact_mod_cast h1
    nlinarith
  · simp [h1]

/-- `rankF21` is non-decreasing along `digraphT2 n`. -/
theorem rankF21_le_of_digraphT2_adj {n : ℕ} {P Q : Fin 3 → Fin n}
    (h : (digraphT2 n).Adj P Q) : rankF21 P ≤ rankF21 Q := by
  rw [digraphT2_adj] at h; rw [rankF21_def, rankF21_def, h.1]
  rcases h.2 with h0 | ⟨h0, _⟩
  · have : (P 0 : ℤ) < (Q 0 : ℤ) := by exact_mod_cast h0
    omega
  · simp [h0]

/-- `rankF21` strictly decreases along `digraphT3 n`. -/
theorem rankF21_lt_of_digraphT3_adj {n : ℕ} {P Q : Fin 3 → Fin n}
    (h : (digraphT3 n).Adj P Q) : rankF21 Q < rankF21 P := by
  rw [digraphT3_adj] at h; rw [rankF21_def, rankF21_def]
  rcases h.2 with h1 | ⟨h1, h0⟩
  · have : (Q 1 : ℤ) + 1 ≤ (P 1 : ℤ) := by have : (Q 1 : ℕ) < (P 1 : ℕ) := h1; omega
    have : 0 ≤ (P 0 : ℤ) := Nat.cast_nonneg _
    have : (Q 0 : ℤ) < (n : ℤ) := by exact_mod_cast (Q 0).2
    nlinarith
  · rw [h1]; have : (Q 0 : ℤ) < (P 0 : ℤ) := by exact_mod_cast h0
    omega

/-- `rankF2m1m3` strictly increases along `digraphT1 n`. -/
theorem rankF2m1m3_lt_of_digraphT1_adj {n : ℕ} {P Q : Fin 3 → Fin n}
    (h : (digraphT1 n).Adj P Q) : rankF2m1m3 P < rankF2m1m3 Q := by
  rw [digraphT1_adj] at h; rw [rankF2m1m3_def, rankF2m1m3_def, h.1]
  rcases h.2 with h1 | ⟨h1, h2⟩
  · have : (P 1 : ℤ) + 1 ≤ (Q 1 : ℤ) := by have : (P 1 : ℕ) < (Q 1 : ℕ) := h1; omega
    have : 0 ≤ (P 2 : ℤ) := Nat.cast_nonneg _; have : 0 ≤ (n : ℤ) := Nat.cast_nonneg _
    have : (Q 2 : ℤ) < (n : ℤ) := by exact_mod_cast (Q 2).2
    nlinarith
  · rw [h1]; have : (Q 2 : ℤ) < (P 2 : ℤ) := by exact_mod_cast h2
    omega

/-- `rankF2m1m3` strictly decreases along `digraphT2 n`. -/
theorem rankF2m1m3_gt_of_digraphT2_adj {n : ℕ} {P Q : Fin 3 → Fin n}
    (h : (digraphT2 n).Adj P Q) : rankF2m1m3 Q < rankF2m1m3 P := by
  rw [digraphT2_adj] at h; rw [rankF2m1m3_def, rankF2m1m3_def, h.1]
  rcases h.2 with h0 | ⟨h0, h2⟩
  · have : (P 0 : ℤ) + 1 ≤ (Q 0 : ℤ) := by have : (P 0 : ℕ) < (Q 0 : ℕ) := h0; omega
    have : 0 ≤ (Q 2 : ℤ) := Nat.cast_nonneg _
    have : (P 2 : ℤ) < (n : ℤ) := by exact_mod_cast (P 2).2
    nlinarith
  · rw [h0]; have : (P 2 : ℤ) < (Q 2 : ℤ) := by exact_mod_cast h2
    omega

/-- `rankF2m3` strictly increases along `digraphT1 n`. -/
theorem rankF2m3_lt_of_digraphT1_adj {n : ℕ} {P Q : Fin 3 → Fin n}
    (h : (digraphT1 n).Adj P Q) : rankF2m3 P < rankF2m3 Q := by
  rw [digraphT1_adj] at h; rw [rankF2m3_def, rankF2m3_def]
  rcases h.2 with h1 | ⟨h1, h2⟩
  · have : (P 1 : ℤ) + 1 ≤ (Q 1 : ℤ) := by have : (P 1 : ℕ) < (Q 1 : ℕ) := h1; omega
    have : 0 ≤ (P 2 : ℤ) := Nat.cast_nonneg _
    have : (Q 2 : ℤ) < (n : ℤ) := by exact_mod_cast (Q 2).2
    nlinarith
  · rw [h1]; have : (Q 2 : ℤ) < (P 2 : ℤ) := by exact_mod_cast h2
    omega

/-- `rankF13` strictly increases along `digraphT2 n`. -/
theorem rankF13_lt_of_digraphT2_adj {n : ℕ} {P Q : Fin 3 → Fin n}
    (h : (digraphT2 n).Adj P Q) : rankF13 P < rankF13 Q := by
  rw [digraphT2_adj] at h; rw [rankF13_def, rankF13_def]
  rcases h.2 with h0 | ⟨h0, h2⟩
  · have : (P 0 : ℤ) + 1 ≤ (Q 0 : ℤ) := by have : (P 0 : ℕ) < (Q 0 : ℕ) := h0; omega
    have : 0 ≤ (Q 2 : ℤ) := Nat.cast_nonneg _
    have : (P 2 : ℤ) < (n : ℤ) := by exact_mod_cast (P 2).2
    nlinarith
  · rw [h0]; have : (P 2 : ℤ) < (Q 2 : ℤ) := by exact_mod_cast h2
    omega

private lemma false_of_two_notMem_of_three_le_inter {α : Type*} [DecidableEq α]
    {e e' : Finset α} (he' : #e' = 4) (hinter : 3 ≤ #(e ∩ e'))
    {u v : α} (hu : u ∈ e') (hv : v ∈ e') (huv : u ≠ v) (hue : u ∉ e) (hve : v ∉ e) :
    False := by
  have hsub : e ∩ e' ⊆ (e'.erase u).erase v := fun x hx ↦ by
    rw [mem_inter] at hx
    exact mem_erase.mpr ⟨fun h ↦ hve (h ▸ hx.1), mem_erase.mpr ⟨fun h ↦ hue (h ▸ hx.1), hx.2⟩⟩
  have hcard1 : #(e'.erase u) + 1 = 4 := (card_erase_add_one hu).trans he'
  have hcard2 : #((e'.erase u).erase v) + 1 = #(e'.erase u) :=
    card_erase_add_one (mem_erase.mpr ⟨huv.symm, hv⟩)
  have hle : #(e ∩ e') ≤ #((e'.erase u).erase v) := card_le_card hsub
  omega

private lemma notMem_quad_of_ne {α : Type*} [DecidableEq α] {x a b c d : α}
    (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) (hd : x ≠ d) :
    x ∉ ({a, b, c, d} : Finset α) := by simp [ha, hb, hc, hd]

private lemma false_of_center_eq_first {n : ℕ} {P₀ P₁ P₂ P₃ P₀' P₁' P₂' P₃' : Fin 3 → Fin n}
    (hc : IsFourUniformConfig P₀ P₁ P₂ P₃) (hc' : IsFourUniformConfig P₀' P₁' P₂' P₃')
    (hinter : 3 ≤ #(({P₀, P₁, P₂, P₃} : Finset _) ∩ {P₀', P₁', P₂', P₃'}))
    (hEq : P₀' = P₁) : False := by
  rcases hc with ⟨h₁, h₂, h₃⟩; rcases hc' with ⟨h₁', h₂', h₃'⟩
  obtain ⟨h12', h13', _⟩ := pairwise_ne_of_digraphT_adj h₁' h₂' h₃'
  have he'_card := card_four_of_digraphT_adj h₁' h₂' h₃'
  have hP1'_notMem : P₁' ∉ ({P₀, P₁, P₂, P₃} : Finset _) := by
    refine notMem_quad_of_ne (fun h ↦ ?_) (fun h ↦ ne_of_digraphT1_adj h₁' (hEq.trans h.symm))
      (fun h ↦ ?_) (fun h ↦ ?_)
    · have := rankF2m3_lt_of_digraphT1_adj h₁; have := rankF2m3_lt_of_digraphT1_adj h₁'
      rw [hEq, h] at *; omega
    · have := rankF2m1m3_lt_of_digraphT1_adj h₁; have := rankF2m1m3_gt_of_digraphT2_adj h₂
      have := rankF2m1m3_lt_of_digraphT1_adj h₁'; rw [hEq, h] at *; omega
    · have := rankF21_le_of_digraphT1_adj h₁; have := rankF21_lt_of_digraphT3_adj h₃
      have := rankF21_le_of_digraphT1_adj h₁'; rw [hEq, h] at *; omega
  have h1_def := digraphT1_adj.mp h₁; have h2_def := digraphT2_adj.mp h₂
  have h3_def := digraphT3_adj.mp h₃; have h2'_def := digraphT2_adj.mp h₂'
  have h3'_def := digraphT3_adj.mp h₃'
  rcases h1_def.2 with hlt1 | ⟨heq1, hlt2⟩
  · have hP2'_notMem : P₂' ∉ ({P₀, P₁, P₂, P₃} : Finset _) := by
      refine notMem_quad_of_ne
        (fun h ↦ (ne_of_gt hlt1) (by have := congrFun h 1; rwa [← h2'_def.1, hEq] at this))
        (fun h ↦ ne_of_digraphT2_adj h₂' (hEq.trans h.symm))
        (fun h ↦ (ne_of_gt hlt1)
          (by have := congrFun h 1; rwa [← h2'_def.1, hEq, ← h2_def.1] at this))
        (fun h ↦ ?_)
      have hEq2 : P₂' 1 = P₃ 1 := congrFun h 1; rw [← h2'_def.1, hEq] at hEq2
      simp only [Fin.lt_def, Fin.ext_iff] at hlt1 hEq2 h3_def; omega
    exact false_of_two_notMem_of_three_le_inter he'_card hinter
      (by simp) (by simp) h12' hP1'_notMem hP2'_notMem
  · have hP3'_notMem : P₃' ∉ ({P₀, P₁, P₂, P₃} : Finset _) := by
      refine notMem_quad_of_ne
        (fun h ↦ (ne_of_lt hlt2) (by have := congrFun h 2; rwa [← h3'_def.1, hEq] at this))
        (fun h ↦ ne_of_digraphT3_adj h₃' (hEq.trans h.symm)) (fun h ↦ ?_)
        (fun h ↦ (ne_of_lt hlt2)
          (by have := congrFun h 2; rwa [← h3'_def.1, hEq, ← h3_def.1] at this))
      have hF0 : rankF21 P₀' = rankF21 P₀ := by
        rw [rankF21_def, rankF21_def, hEq, ← h1_def.1, ← heq1]
      have := rankF21_lt_of_digraphT3_adj h₃'; have := rankF21_le_of_digraphT2_adj h₂
      rw [hF0, h] at *; omega
    exact false_of_two_notMem_of_three_le_inter he'_card hinter
      (by simp) (by simp) h13' hP1'_notMem hP3'_notMem

private lemma false_of_center_eq_second {n : ℕ} {P₀ P₁ P₂ P₃ P₀' P₁' P₂' P₃' : Fin 3 → Fin n}
    (hc : IsFourUniformConfig P₀ P₁ P₂ P₃) (hc' : IsFourUniformConfig P₀' P₁' P₂' P₃')
    (hinter : 3 ≤ #(({P₀, P₁, P₂, P₃} : Finset _) ∩ {P₀', P₁', P₂', P₃'}))
    (hEq : P₀' = P₂) : False := by
  rcases hc with ⟨h₁, h₂, h₃⟩; rcases hc' with ⟨h₁', h₂', h₃'⟩
  obtain ⟨h12', _, h23'⟩ := pairwise_ne_of_digraphT_adj h₁' h₂' h₃'
  have he'_card := card_four_of_digraphT_adj h₁' h₂' h₃'
  have hP2'_notMem : P₂' ∉ ({P₀, P₁, P₂, P₃} : Finset _) := by
    refine notMem_quad_of_ne (fun h ↦ ?_) (fun h ↦ ?_)
      (fun h ↦ ne_of_digraphT2_adj h₂' (hEq.trans h.symm)) (fun h ↦ ?_)
    · have := rankF13_lt_of_digraphT2_adj h₂; have := rankF13_lt_of_digraphT2_adj h₂'
      rw [hEq, h] at *; omega
    · have := rankF2m1m3_lt_of_digraphT1_adj h₁; have := rankF2m1m3_gt_of_digraphT2_adj h₂
      have := rankF2m1m3_gt_of_digraphT2_adj h₂'; rw [hEq, h] at *; omega
    · have := rankF21_le_of_digraphT2_adj h₂; have := rankF21_lt_of_digraphT3_adj h₃
      have := rankF21_le_of_digraphT2_adj h₂'; rw [hEq, h] at *; omega
  have h1_def := digraphT1_adj.mp h₁; have h2_def := digraphT2_adj.mp h₂
  have h3_def := digraphT3_adj.mp h₃; have h1'_def := digraphT1_adj.mp h₁'
  have h3'_def := digraphT3_adj.mp h₃'
  rcases h2_def.2 with hlt0 | ⟨heq0, hlt2⟩
  · have hP1'_notMem : P₁' ∉ ({P₀, P₁, P₂, P₃} : Finset _) := by
      refine notMem_quad_of_ne
        (fun h ↦ (ne_of_gt hlt0) (by have := congrFun h 0; rwa [← h1'_def.1, hEq] at this))
        (fun h ↦ (ne_of_gt hlt0)
          (by have := congrFun h 0; rwa [← h1'_def.1, hEq, ← h1_def.1] at this))
        (fun h ↦ ne_of_digraphT1_adj h₁' (hEq.trans h.symm)) (fun h ↦ ?_)
      have := rankF21_le_of_digraphT2_adj h₂; have := rankF21_lt_of_digraphT3_adj h₃
      have := rankF21_le_of_digraphT1_adj h₁'; rw [hEq, h] at *; omega
    exact false_of_two_notMem_of_three_le_inter he'_card hinter
      (by simp) (by simp) h12'.symm hP2'_notMem hP1'_notMem
  · have hP3'_notMem : P₃' ∉ ({P₀, P₁, P₂, P₃} : Finset _) := by
      refine notMem_quad_of_ne
        (fun h ↦ (ne_of_gt hlt2) (by have := congrFun h 2; rwa [← h3'_def.1, hEq] at this))
        (fun h ↦ ?_) (fun h ↦ ne_of_digraphT3_adj h₃' (hEq.trans h.symm))
        (fun h ↦ (ne_of_gt hlt2)
          (by have := congrFun h 2; rwa [← h3'_def.1, hEq, ← h3_def.1] at this))
      have hF0 : rankF21 P₀' = rankF21 P₀ := by
        rw [rankF21_def, rankF21_def, hEq, ← h2_def.1, ← heq0]
      have := rankF21_lt_of_digraphT3_adj h₃'; have := rankF21_le_of_digraphT1_adj h₁
      rw [hF0, h] at *; omega
    exact false_of_two_notMem_of_three_le_inter he'_card hinter
      (by simp) (by simp) h23' hP2'_notMem hP3'_notMem

private lemma false_of_center_eq_third {n : ℕ} {P₀ P₁ P₂ P₃ P₀' P₁' P₂' P₃' : Fin 3 → Fin n}
    (hc : IsFourUniformConfig P₀ P₁ P₂ P₃) (hc' : IsFourUniformConfig P₀' P₁' P₂' P₃')
    (hinter : 3 ≤ #(({P₀, P₁, P₂, P₃} : Finset _) ∩ {P₀', P₁', P₂', P₃'}))
    (hEq : P₀' = P₃) : False := by
  rcases hc with ⟨h₁, h₂, h₃⟩; rcases hc' with ⟨h₁', h₂', h₃'⟩
  obtain ⟨_, h13', h23'⟩ := pairwise_ne_of_digraphT_adj h₁' h₂' h₃'
  have he'_card := card_four_of_digraphT_adj h₁' h₂' h₃'
  have hF3' : rankF21 P₃' < rankF21 P₃ := by rw [← hEq]; exact rankF21_lt_of_digraphT3_adj h₃'
  have hF30 := rankF21_lt_of_digraphT3_adj h₃
  have hF01 := rankF21_le_of_digraphT1_adj h₁; have hF02 := rankF21_le_of_digraphT2_adj h₂
  have hP3'_notMem : P₃' ∉ ({P₀, P₁, P₂, P₃} : Finset _) := by
    refine notMem_quad_of_ne ?_ ?_ ?_ ?_ <;> intro h <;> rw [h] at hF3' <;> omega
  have h1_def := digraphT1_adj.mp h₁; have h2_def := digraphT2_adj.mp h₂
  have h3_def := digraphT3_adj.mp h₃; have h1'_def := digraphT1_adj.mp h₁'
  have h2'_def := digraphT2_adj.mp h₂'
  rcases h3_def.2 with hlt1 | ⟨heq1, hlt0⟩
  · have hP2'_notMem : P₂' ∉ ({P₀, P₁, P₂, P₃} : Finset _) := by
      refine notMem_quad_of_ne
        (fun h ↦ (ne_of_lt hlt1) (by have := congrFun h 1; rwa [← h2'_def.1, hEq] at this))
        (fun h ↦ ?_)
        (fun h ↦ (ne_of_lt hlt1)
          (by have := congrFun h 1; rwa [← h2'_def.1, hEq, ← h2_def.1] at this))
        (fun h ↦ ne_of_digraphT2_adj h₂' (hEq.trans h.symm))
      have hEq2 : P₂' 1 = P₁ 1 := congrFun h 1; rw [← h2'_def.1, hEq] at hEq2
      simp only [Fin.lt_def, Fin.ext_iff] at hlt1 hEq2 h1_def; omega
    exact false_of_two_notMem_of_three_le_inter he'_card hinter
      (by simp) (by simp) h23'.symm hP3'_notMem hP2'_notMem
  · have hP1'_notMem : P₁' ∉ ({P₀, P₁, P₂, P₃} : Finset _) := by
      refine notMem_quad_of_ne
        (fun h ↦ (ne_of_lt hlt0) (by have := congrFun h 0; rwa [← h1'_def.1, hEq] at this))
        (fun h ↦ (ne_of_lt hlt0)
          (by have := congrFun h 0; rwa [← h1'_def.1, hEq, ← h1_def.1] at this))
        (fun h ↦ ?_) (fun h ↦ ne_of_digraphT1_adj h₁' (hEq.trans h.symm))
      have hEq1 : P₁' 0 = P₂ 0 := congrFun h 0; rw [← h1'_def.1, hEq] at hEq1
      simp only [Fin.lt_def, Fin.ext_iff] at hlt0 hEq1 h2_def; omega
    exact false_of_two_notMem_of_three_le_inter he'_card hinter
      (by simp) (by simp) h13'.symm hP3'_notMem hP1'_notMem

private lemma center_notMem_other_of_center_ne {n : ℕ}
    {P₀ P₁ P₂ P₃ P₀' P₁' P₂' P₃' : Fin 3 → Fin n}
    (hc : IsFourUniformConfig P₀ P₁ P₂ P₃) (hc' : IsFourUniformConfig P₀' P₁' P₂' P₃')
    (hinter : 3 ≤ #(({P₀, P₁, P₂, P₃} : Finset _) ∩ {P₀', P₁', P₂', P₃'}))
    (hne : P₀ ≠ P₀') : P₀' ∉ ({P₀, P₁, P₂, P₃} : Finset _) := by
  intro hmem; simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with rfl | h1 | h2 | h3
  · exact hne rfl
  · exact false_of_center_eq_first hc hc' hinter h1
  · exact false_of_center_eq_second hc hc' hinter h2
  · exact false_of_center_eq_third hc hc' hinter h3

private lemma leaves_eq_of_triple_eq {n : ℕ} {P₀ P₁ P₂ P₃ P₀' P₁' P₂' P₃' : Fin 3 → Fin n}
    (hc : IsFourUniformConfig P₀ P₁ P₂ P₃) (hc' : IsFourUniformConfig P₀' P₁' P₂' P₃')
    (htriple : ({P₁, P₂, P₃} : Finset _) = {P₁', P₂', P₃'}) :
    P₁ = P₁' ∧ P₂ = P₂' ∧ P₃ = P₃' := by
  rcases hc with ⟨h₁, h₂, h₃⟩; rcases hc' with ⟨h₁', h₂', h₃'⟩
  obtain ⟨h12, h13, h23⟩ := pairwise_ne_of_digraphT_adj h₁ h₂ h₃
  obtain ⟨_, _, h23'⟩ := pairwise_ne_of_digraphT_adj h₁' h₂' h₃'
  have hF31 := (rankF21_lt_of_digraphT3_adj h₃).trans_le (rankF21_le_of_digraphT1_adj h₁)
  have hF32 := (rankF21_lt_of_digraphT3_adj h₃).trans_le (rankF21_le_of_digraphT2_adj h₂)
  have hF31' := (rankF21_lt_of_digraphT3_adj h₃').trans_le (rankF21_le_of_digraphT1_adj h₁')
  have hF32' := (rankF21_lt_of_digraphT3_adj h₃').trans_le (rankF21_le_of_digraphT2_adj h₂')
  have h3_mem : P₃ ∈ ({P₁', P₂', P₃'} : Finset _) := htriple ▸ by simp
  have h3'_mem : P₃' ∈ ({P₁, P₂, P₃} : Finset _) := htriple.symm ▸ by simp
  have hP3 : P₃ = P₃' := by
    simp only [mem_insert, mem_singleton] at h3_mem h3'_mem
    rcases h3_mem with rfl | rfl | rfl <;>
      first | rfl | (rcases h3'_mem with rfl | rfl | rfl <;> omega)
  have hF21_s := (rankF2m1m3_gt_of_digraphT2_adj h₂).trans (rankF2m1m3_lt_of_digraphT1_adj h₁)
  have hF21_s' := (rankF2m1m3_gt_of_digraphT2_adj h₂').trans (rankF2m1m3_lt_of_digraphT1_adj h₁')
  have h2_mem : P₂ ∈ ({P₁', P₂', P₃'} : Finset _) := htriple ▸ by simp
  have h2'_mem : P₂' ∈ ({P₁, P₂, P₃} : Finset _) := htriple.symm ▸ by simp
  have hP2 : P₂ = P₂' := by
    simp only [mem_insert, mem_singleton] at h2_mem h2'_mem
    rcases h2_mem with rfl | rfl | hEq
    · rcases h2'_mem with rfl | rfl | hEq' <;> first | omega | exact absurd (hEq'.trans hP3) h23'
    · rfl
    · exact absurd (hEq.trans hP3.symm) h23
  have h1_mem : P₁ ∈ ({P₁', P₂', P₃'} : Finset _) := htriple ▸ by simp
  simp only [mem_insert, mem_singleton] at h1_mem
  refine ⟨?_, hP2, hP3⟩
  rcases h1_mem with rfl | hEq | hEq
  · rfl
  · exact absurd (hEq.trans hP2.symm) h12
  · exact absurd (hEq.trans hP3.symm) h13

private lemma IsFourUniformConfig.card_leaves_eq_three {n : ℕ} {P₀ P₁ P₂ P₃ : Fin 3 → Fin n}
    (hc : IsFourUniformConfig P₀ P₁ P₂ P₃) : #({P₁, P₂, P₃} : Finset _) = 3 := by
  obtain ⟨h12, h13, h23⟩ := pairwise_ne_of_digraphT_adj hc.1 hc.2.1 hc.2.2
  rw [card_insert_of_notMem (by simp [h12, h13]), card_insert_of_notMem (by simp [h23]),
    card_singleton]

/-- If two `4`-uniform configurations share at least `3` vertices, their centers agree. -/
theorem isFourUniformConfig_center_eq_of_three_le_card_inter {n : ℕ}
    {P₀ P₁ P₂ P₃ P₀' P₁' P₂' P₃' : Fin 3 → Fin n}
    (hc : IsFourUniformConfig P₀ P₁ P₂ P₃) (hc' : IsFourUniformConfig P₀' P₁' P₂' P₃')
    (hinter : 3 ≤ #(({P₀, P₁, P₂, P₃} : Finset _) ∩ {P₀', P₁', P₂', P₃'})) : P₀ = P₀' := by
  by_contra hne
  have hP0'_notMem := center_notMem_other_of_center_ne hc hc' hinter hne
  have hP0_notMem := center_notMem_other_of_center_ne hc' hc (by rwa [inter_comm]) (Ne.symm hne)
  have hsubS : ({P₀, P₁, P₂, P₃} : Finset _) ∩ {P₀', P₁', P₂', P₃'} ⊆ {P₁, P₂, P₃} := fun x hx ↦ by
    rw [mem_inter] at hx; simpa [show x ≠ P₀ from fun h ↦ hP0_notMem (h ▸ hx.2)] using hx.1
  have hsubS' : ({P₀, P₁, P₂, P₃} : Finset _) ∩ {P₀', P₁', P₂', P₃'} ⊆ {P₁', P₂', P₃'} :=
    fun x hx ↦ by
      rw [mem_inter] at hx; simpa [show x ≠ P₀' from fun h ↦ hP0'_notMem (h ▸ hx.1)] using hx.2
  have hEqS := eq_of_subset_of_card_le hsubS (hc.card_leaves_eq_three.trans_le hinter)
  have hEqS' := eq_of_subset_of_card_le hsubS' (hc'.card_leaves_eq_three.trans_le hinter)
  rcases leaves_eq_of_triple_eq hc hc' (hEqS.symm.trans hEqS') with ⟨rfl, rfl, rfl⟩
  have h0 : P₀ 0 = P₀' 0 := hc.1.1.trans hc'.1.1.symm
  have h1 : P₀ 1 = P₀' 1 := hc.2.1.1.trans hc'.2.1.1.symm
  have h2 : P₀ 2 = P₀' 2 := hc.2.2.1.trans hc'.2.2.1.symm
  exact hne (funext fun k ↦ by fin_cases k <;> assumption)

/-- Center uniqueness for a hyperedge of `fourUniformGraph n`. -/
theorem isFourUniformConfig_center_unique {n : ℕ} {P₀ P₁ P₂ P₃ P₀' P₁' P₂' P₃' : Fin 3 → Fin n}
    (hc : IsFourUniformConfig P₀ P₁ P₂ P₃) (hc' : IsFourUniformConfig P₀' P₁' P₂' P₃')
    (heq : ({P₀, P₁, P₂, P₃} : Finset _) = {P₀', P₁', P₂', P₃'}) : P₀ = P₀' :=
  isFourUniformConfig_center_eq_of_three_le_card_inter hc hc' (by
    rw [← heq, inter_self, hc.card_eq_four]; omega)

/-- The unique **center** vertex of a hyperedge `e ∈ (fourUniformGraph n).edges`. -/
noncomputable def fourUniformCenter {n : ℕ} (e : Finset (Fin 3 → Fin n))
    (he : e ∈ (fourUniformGraph n).edges) : Fin 3 → Fin n :=
  (isFourUniformEdge_iff.mp (mem_fourUniformGraph_edges_iff.mp he)).choose

/-- Definitional unfolding of `fourUniformCenter`. -/
lemma fourUniformCenter_def {n : ℕ} (e : Finset (Fin 3 → Fin n))
    (he : e ∈ (fourUniformGraph n).edges) :
    fourUniformCenter e he =
      (isFourUniformEdge_iff.mp (mem_fourUniformGraph_edges_iff.mp he)).choose := by rfl

/-- Defining specification of `fourUniformCenter e he`. -/
theorem fourUniformCenter_spec {n : ℕ} (e : Finset (Fin 3 → Fin n))
    (he : e ∈ (fourUniformGraph n).edges) :
    ∃ P₁ P₂ P₃ : Fin 3 → Fin n, IsFourUniformConfig (fourUniformCenter e he) P₁ P₂ P₃ ∧
      e = {fourUniformCenter e he, P₁, P₂, P₃} :=
  (isFourUniformEdge_iff.mp (mem_fourUniformGraph_edges_iff.mp he)).choose_spec

/-- The center of `e ∈ (fourUniformGraph n).edges` belongs to `e`. -/
theorem fourUniformCenter_mem {n : ℕ} (e : Finset (Fin 3 → Fin n))
    (he : e ∈ (fourUniformGraph n).edges) : fourUniformCenter e he ∈ e := by
  obtain ⟨P₁, P₂, P₃, -, heq⟩ := fourUniformCenter_spec e he
  have hmem : fourUniformCenter e he ∈ ({fourUniformCenter e he, P₁, P₂, P₃} : Finset _) :=
    mem_insert_self _ _
  rwa [← heq] at hmem

/-- Uniqueness characterization of `fourUniformCenter` on `{P₀, P₁, P₂, P₃}`. -/
theorem fourUniformCenter_eq_of_isFourUniformConfig {n : ℕ} {e : Finset (Fin 3 → Fin n)}
    (he : e ∈ (fourUniformGraph n).edges) {P₀ P₁ P₂ P₃ : Fin 3 → Fin n}
    (hc : IsFourUniformConfig P₀ P₁ P₂ P₃) (heq : e = {P₀, P₁, P₂, P₃}) :
    fourUniformCenter e he = P₀ := by
  obtain ⟨Q₁, Q₂, Q₃, hcQ, heqQ⟩ := fourUniformCenter_spec e he
  exact isFourUniformConfig_center_unique hcQ hc (heqQ.symm.trans heq)

/-- Simplification of `fourUniformCenter` on an explicit quadruple `{P₀, P₁, P₂, P₃}`. -/
@[simp, grind =] theorem fourUniformCenter_quad {n : ℕ} {P₀ P₁ P₂ P₃ : Fin 3 → Fin n}
    (hc : IsFourUniformConfig P₀ P₁ P₂ P₃)
    (he : ({P₀, P₁, P₂, P₃} : Finset _) ∈ (fourUniformGraph n).edges :=
      quad_mem_fourUniformGraph_edges hc) : fourUniformCenter {P₀, P₁, P₂, P₃} he = P₀ :=
  fourUniformCenter_eq_of_isFourUniformConfig he hc rfl

/-- Any two hyperedges `e, e' ∈ (fourUniformGraph n).edges` with `3 ≤ #(e ∩ e')` share a center. -/
theorem fourUniformCenter_eq_of_three_le_card_inter {n : ℕ} {e e' : Finset (Fin 3 → Fin n)}
    (he : e ∈ (fourUniformGraph n).edges) (he' : e' ∈ (fourUniformGraph n).edges)
    (hinter : 3 ≤ #(e ∩ e')) : fourUniformCenter e he = fourUniformCenter e' he' := by
  obtain ⟨P₁, P₂, P₃, hc, heq⟩ := fourUniformCenter_spec e he
  obtain ⟨P₁', P₂', P₃', hc', heq'⟩ := fourUniformCenter_spec e' he'
  rw [heq, heq'] at hinter; exact isFourUniformConfig_center_eq_of_three_le_card_inter hc hc' hinter

/-- Any two hyperedges `e, e' ∈ (fourUniformGraph n).edges` with `#(e ∩ e') = 3` share a center. -/
theorem fourUniformCenter_eq_of_card_inter_eq_three {n : ℕ} {e e' : Finset (Fin 3 → Fin n)}
    (he : e ∈ (fourUniformGraph n).edges) (he' : e' ∈ (fourUniformGraph n).edges)
    (hinter : #(e ∩ e') = 3) : fourUniformCenter e he = fourUniformCenter e' he' :=
  fourUniformCenter_eq_of_three_le_card_inter he he' hinter.symm.le

end CenterAgreement

/-! ### 6. Tight `4`-tree freeness and `4`-uniform Ramsey lower bounds -/

section RamseyLowerBound

/-- Every tight `4`-tree subhypergraph `T` of `fourUniformGraph n` is trivial. -/
theorem not_isNontrivial_of_edges_subset_fourUniformGraph {n : ℕ}
    {T : TauCeti.UniformHypergraph 4 (Fin 3 → Fin n)}
    (hsub : T.edges ⊆ (fourUniformGraph n).edges) (hT : T.IsTightTree) : ¬ IsNontrivial T := by
  rw [isNontrivial_iff_of_isTightTree hT]; push Not
  rcases TauCeti.UniformHypergraph.isTightTree_iff.mp hT with ⟨t, e, hord⟩
  rcases TauCeti.UniformHypergraph.isTightTreeOrdering_iff.mp hord with ⟨ht, himg, hstep⟩
  have he_mem : ∀ i : Fin t, e i ∈ (fourUniformGraph n).edges := fun i ↦ hsub (hord.mem_edges i)
  have hsame : ∀ k : ℕ, (hk : k < t) →
      fourUniformCenter (e ⟨k, hk⟩) (he_mem ⟨k, hk⟩) =
        fourUniformCenter (e ⟨0, ht⟩) (he_mem ⟨0, ht⟩) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk; rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rfl
      · obtain ⟨z, p, hpi, hzi, hfresh, herase_sub⟩ := hstep ⟨k, hk⟩ hkpos
        have hinter_eq : e ⟨k, hk⟩ ∩ e p = (e ⟨k, hk⟩).erase z := by
          ext u; simp only [mem_inter, mem_erase]
          exact ⟨fun ⟨hu, hup⟩ ↦ ⟨fun hEq ↦ hfresh p hpi (hEq ▸ hup), hu⟩,
            fun ⟨hne, hu⟩ ↦ ⟨hu, herase_sub (mem_erase.mpr ⟨hne, hu⟩)⟩⟩
        have hcard_inter : #(e ⟨k, hk⟩ ∩ e p) = 3 := by
          rw [hinter_eq]
          have := (card_erase_add_one hzi).trans (T.edge_card _ (hord.mem_edges ⟨k, hk⟩)); omega
        exact (fourUniformCenter_eq_of_card_inter_eq_three
          (he_mem ⟨k, hk⟩) (he_mem p) hcard_inter).trans (ih p.1 hpi p.2)
  refine ⟨fourUniformCenter (e ⟨0, ht⟩) (he_mem ⟨0, ht⟩), fun g hg ↦ ?_⟩
  rcases mem_image.mp (himg ▸ hg) with ⟨i, -, rfl⟩
  rw [← hsame i.1 i.2]; exact fourUniformCenter_mem (e i) (he_mem i)

/-- For every non-trivial tight `4`-tree `T` and `n : ℕ`, `fourUniformGraph n` is `$T$-free`. -/
theorem isFreeOf_fourUniformGraph {U : Type*} [DecidableEq U]
    {T : TauCeti.UniformHypergraph 4 U} (hT : T.IsTightTree) (hnt : IsNontrivial T) (n : ℕ) :
    IsFreeOf T (fourUniformGraph n) := by
  rw [isFreeOf_iff]; intro hc
  obtain ⟨T', hsub, -, hT', hnt'⟩ := exists_subhypergraph_of_containsCopy hc
  exact not_isNontrivial_of_edges_subset_fourUniformGraph hsub (hT'.mp hT) (hnt'.mp hnt)

/-- Discrete `4`-uniform Ramsey lower bound `(n / 10) ^ 3 + 1 ≤ ramseyNumber T n` (`1 ≤ n`). -/
theorem div_ten_cube_add_one_le_ramseyNumber_four {U : Type*} [DecidableEq U]
    {T : TauCeti.UniformHypergraph 4 U} (hT : T.IsTightTree) (hnt : IsNontrivial T)
    {n : ℕ} (hn : 1 ≤ n) : (n / 10) ^ 3 + 1 ≤ ramseyNumber T n := by
  by_cases h10 : 10 ≤ n
  · have hind : indepNumber (fourUniformGraph (n / 10)) < n :=
      (indepNumber_fourUniformGraph_lt (by omega)).trans_le (by omega)
    simpa using card_add_one_le_ramseyNumber_of_isFreeOf_of_indepNumber_lt
      (by norm_num : 1 ≤ 4) (isFreeOf_fourUniformGraph hT hnt (n / 10)) hind
  · have hdiv : n / 10 = 0 := by omega
    have := le_ramseyNumber_of_edges_nonempty (by norm_num : 1 ≤ 4) hT.edges_nonempty (n := n)
    rw [hdiv]; omega

/-- Explicit real `4`-uniform Ramsey lower bound `(1 / 8000 : ℝ) * n ^ 3 ≤ ramseyNumber T n`. -/
theorem one_div_8000_mul_cube_le_ramseyNumber_four {U : Type*} [DecidableEq U]
    {T : TauCeti.UniformHypergraph 4 U} (hT : T.IsTightTree) (hnt : IsNontrivial T)
    {n : ℕ} (hn : 1 ≤ n) : (1 / 8000 : ℝ) * (n : ℝ) ^ 3 ≤ (ramseyNumber T n : ℝ) := by
  have hnat : n ^ 3 ≤ 8000 * ramseyNumber T n := by
    by_cases h10 : 10 ≤ n
    · have hpow : n ^ 3 ≤ 8000 * (n / 10) ^ 3 :=
        (Nat.pow_le_pow_left (show n ≤ 20 * (n / 10) by omega) 3).trans_eq (by ring)
      have hram := div_ten_cube_add_one_le_ramseyNumber_four hT hnt hn; omega
    · have hpow : n ^ 3 ≤ 729 := (Nat.pow_le_pow_left (show n ≤ 9 by omega) 3).trans (by norm_num)
      have hram := hn.trans (le_ramseyNumber_of_edges_nonempty (by norm_num : 1 ≤ 4)
        hT.edges_nonempty); omega
  have hreal : (n : ℝ) ^ 3 ≤ 8000 * (ramseyNumber T n : ℝ) := by exact_mod_cast hnat
  linarith

/-- Existential `4`-uniform Ramsey lower bound for non-trivial tight `4`-trees. -/
theorem exists_ramseyNumber_lower_bound_four {U : Type*} [DecidableEq U]
    {T : TauCeti.UniformHypergraph 4 U} (hT : T.IsTightTree) (hnt : IsNontrivial T) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ n : ℕ, 1 ≤ n → c₁ * (n : ℝ) ^ 3 ≤ (ramseyNumber T n : ℝ) :=
  ⟨1 / 8000, by norm_num, fun _ hn ↦ one_div_8000_mul_cube_le_ramseyNumber_four hT hnt hn⟩

/-- Non-vacuity witness on the `5`-edge non-trivial tight `4`-path `tightPath 4 8`. -/
theorem tightPath_four_eight_ramseyNumber_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    IsFreeOf (TauCeti.UniformHypergraph.tightPath 4 8) (fourUniformGraph n) ∧
      (1 / 8000 : ℝ) * (n : ℝ) ^ 3 ≤
        (ramseyNumber (TauCeti.UniformHypergraph.tightPath 4 8) n : ℝ) := by
  obtain ⟨hT, hnt, -⟩ := isTightTree_and_isNontrivial_tightPath_two_mul (by norm_num : 1 ≤ 4)
  exact ⟨isFreeOf_fourUniformGraph hT hnt n,
    one_div_8000_mul_cube_le_ramseyNumber_four hT hnt hn⟩

end RamseyLowerBound

/-! ### 7. Necessity of asymmetry: cyclically symmetric `4`-uniform counterexample -/

section SymmetricCounterexample

/-- First cyclically symmetric signed-lexicographic digraph on `Fin 3 → Fin n`. -/
def symDigraphT1 (n : ℕ) : Digraph (Fin 3 → Fin n) where
  Adj P Q := P 0 = Q 0 ∧ (P 1 < Q 1 ∨ (P 1 = Q 1 ∧ Q 2 < P 2))

/-- Definitional unfolding of `symDigraphT1 n`. -/
lemma symDigraphT1_def (n : ℕ) :
    symDigraphT1 n = ⟨fun P Q ↦ P 0 = Q 0 ∧ (P 1 < Q 1 ∨ (P 1 = Q 1 ∧ Q 2 < P 2))⟩ := by rfl

/-- Adjacency characterization in `symDigraphT1 n`. -/
@[simp, grind =] theorem symDigraphT1_adj {n : ℕ} {P Q : Fin 3 → Fin n} :
    (symDigraphT1 n).Adj P Q ↔ P 0 = Q 0 ∧ (P 1 < Q 1 ∨ (P 1 = Q 1 ∧ Q 2 < P 2)) := Iff.rfl

/-- Second cyclically symmetric signed-lexicographic digraph on `Fin 3 → Fin n`. -/
def symDigraphT2 (n : ℕ) : Digraph (Fin 3 → Fin n) where
  Adj P Q := P 1 = Q 1 ∧ (P 2 < Q 2 ∨ (P 2 = Q 2 ∧ Q 0 < P 0))

/-- Definitional unfolding of `symDigraphT2 n`. -/
lemma symDigraphT2_def (n : ℕ) :
    symDigraphT2 n = ⟨fun P Q ↦ P 1 = Q 1 ∧ (P 2 < Q 2 ∨ (P 2 = Q 2 ∧ Q 0 < P 0))⟩ := by rfl

/-- Adjacency characterization in `symDigraphT2 n`. -/
@[simp, grind =] theorem symDigraphT2_adj {n : ℕ} {P Q : Fin 3 → Fin n} :
    (symDigraphT2 n).Adj P Q ↔ P 1 = Q 1 ∧ (P 2 < Q 2 ∨ (P 2 = Q 2 ∧ Q 0 < P 0)) := Iff.rfl

/-- Third cyclically symmetric signed-lexicographic digraph on `Fin 3 → Fin n`. -/
def symDigraphT3 (n : ℕ) : Digraph (Fin 3 → Fin n) where
  Adj P Q := P 2 = Q 2 ∧ (P 0 < Q 0 ∨ (P 0 = Q 0 ∧ Q 1 < P 1))

/-- Definitional unfolding of `symDigraphT3 n`. -/
lemma symDigraphT3_def (n : ℕ) :
    symDigraphT3 n = ⟨fun P Q ↦ P 2 = Q 2 ∧ (P 0 < Q 0 ∨ (P 0 = Q 0 ∧ Q 1 < P 1))⟩ := by rfl

/-- Adjacency characterization in `symDigraphT3 n`. -/
@[simp, grind =] theorem symDigraphT3_adj {n : ℕ} {P Q : Fin 3 → Fin n} :
    (symDigraphT3 n).Adj P Q ↔ P 2 = Q 2 ∧ (P 0 < Q 0 ∨ (P 0 = Q 0 ∧ Q 1 < P 1)) := Iff.rfl

/-- Ordered quadruple configuration for the cyclically symmetric `4`-uniform construction. -/
def IsSymFourUniformConfig {n : ℕ} (P₀ P₁ P₂ P₃ : Fin 3 → Fin n) : Prop :=
  (symDigraphT1 n).Adj P₀ P₁ ∧ (symDigraphT2 n).Adj P₀ P₂ ∧ (symDigraphT3 n).Adj P₀ P₃

/-- Definitional unfolding of `IsSymFourUniformConfig`. -/
lemma isSymFourUniformConfig_def {n : ℕ} (P₀ P₁ P₂ P₃ : Fin 3 → Fin n) :
    IsSymFourUniformConfig P₀ P₁ P₂ P₃ = ((symDigraphT1 n).Adj P₀ P₁ ∧
      (symDigraphT2 n).Adj P₀ P₂ ∧ (symDigraphT3 n).Adj P₀ P₃) := by rfl

/-- Logical characterization of `IsSymFourUniformConfig`. -/
@[grind =] lemma isSymFourUniformConfig_iff {n : ℕ} {P₀ P₁ P₂ P₃ : Fin 3 → Fin n} :
    IsSymFourUniformConfig P₀ P₁ P₂ P₃ ↔ (symDigraphT1 n).Adj P₀ P₁ ∧
      (symDigraphT2 n).Adj P₀ P₂ ∧ (symDigraphT3 n).Adj P₀ P₃ := Iff.rfl

/-- Every `IsSymFourUniformConfig` spans `4` pairwise distinct vertices. -/
theorem IsSymFourUniformConfig.card_eq_four {n : ℕ} {P₀ P₁ P₂ P₃ : Fin 3 → Fin n}
    (hc : IsSymFourUniformConfig P₀ P₁ P₂ P₃) :
    #({P₀, P₁, P₂, P₃} : Finset (Fin 3 → Fin n)) = 4 := by
  rcases hc with ⟨h₁, h₂, h₃⟩
  rw [symDigraphT1_adj] at h₁; rw [symDigraphT2_adj] at h₂; rw [symDigraphT3_adj] at h₃
  have h01 : P₀ ≠ P₁ := fun h ↦ by subst h; simp at h₁
  have h02 : P₀ ≠ P₂ := fun h ↦ by subst h; simp at h₂
  have h03 : P₀ ≠ P₃ := fun h ↦ by subst h; simp at h₃
  have h12 : P₁ ≠ P₂ := fun h ↦ by subst h; simp only [Fin.lt_def, Fin.ext_iff] at h₁ h₂; omega
  have h13 : P₁ ≠ P₃ := fun h ↦ by subst h; simp only [Fin.lt_def, Fin.ext_iff] at h₁ h₃; omega
  have h23 : P₂ ≠ P₃ := fun h ↦ by subst h; simp only [Fin.lt_def, Fin.ext_iff] at h₂ h₃; omega
  rw [card_insert_of_notMem (by simp [h01, h02, h03]),
    card_insert_of_notMem (by simp [h12, h13]), card_insert_of_notMem (by simp [h23]),
    card_singleton]

/-- Edge predicate for the cyclically symmetric `4`-uniform construction on `Fin 3 → Fin n`. -/
def IsSymFourUniformEdge {n : ℕ} (e : Finset (Fin 3 → Fin n)) : Prop :=
  ∃ P₀ P₁ P₂ P₃ : Fin 3 → Fin n, IsSymFourUniformConfig P₀ P₁ P₂ P₃ ∧ e = {P₀, P₁, P₂, P₃}

/-- Definitional unfolding of `IsSymFourUniformEdge`. -/
lemma isSymFourUniformEdge_def {n : ℕ} (e : Finset (Fin 3 → Fin n)) :
    IsSymFourUniformEdge e = ∃ P₀ P₁ P₂ P₃ : Fin 3 → Fin n,
      IsSymFourUniformConfig P₀ P₁ P₂ P₃ ∧ e = {P₀, P₁, P₂, P₃} := by rfl

/-- Logical characterization of `IsSymFourUniformEdge`. -/
@[grind =] lemma isSymFourUniformEdge_iff {n : ℕ} {e : Finset (Fin 3 → Fin n)} :
    IsSymFourUniformEdge e ↔ ∃ P₀ P₁ P₂ P₃ : Fin 3 → Fin n,
      IsSymFourUniformConfig P₀ P₁ P₂ P₃ ∧ e = {P₀, P₁, P₂, P₃} := Iff.rfl

/-- Every `IsSymFourUniformEdge` has cardinality `4`. -/
theorem IsSymFourUniformEdge.card_eq_four {n : ℕ} {e : Finset (Fin 3 → Fin n)}
    (he : IsSymFourUniformEdge e) : #e = 4 := by
  rcases he with ⟨_, _, _, _, hc, rfl⟩; exact hc.card_eq_four

/-- The cyclically symmetric `4`-uniform hypergraph on `Fin 3 → Fin n`. -/
noncomputable def symFourUniformGraph (n : ℕ) : TauCeti.UniformHypergraph 4 (Fin 3 → Fin n) := by
  classical
  exact { edges := univ.filter IsSymFourUniformEdge
          edge_card := fun _ he ↦ (mem_filter.mp he).2.card_eq_four }

/-- Definitional unfolding of `symFourUniformGraph n`. -/
lemma symFourUniformGraph_def (n : ℕ) :
    symFourUniformGraph n = (by
      classical
      exact { edges := univ.filter IsSymFourUniformEdge
              edge_card := fun _ he ↦ (mem_filter.mp he).2.card_eq_four }) := by rfl

/-- Edge-membership characterization for `symFourUniformGraph n`. -/
@[simp, grind =] theorem mem_symFourUniformGraph_edges_iff {n : ℕ}
    {e : Finset (Fin 3 → Fin n)} :
    e ∈ (symFourUniformGraph n).edges ↔ IsSymFourUniformEdge e := by
  classical simp [symFourUniformGraph_def]

/-- Counterexample to intersection-`3` center agreement for the cyclically symmetric construction
on `Fin 3 → Fin 3`: `{![0, 0, 0], ![0, 1, 2], ![2, 0, 1], ![1, 2, 0]}` (centered at `![0, 0, 0]`)
and `{![1, 1, 1], ![0, 1, 2], ![2, 0, 1], ![1, 2, 0]}` (centered at `![1, 1, 1]`) are both edges
of `symFourUniformGraph 3`, intersect in `3` vertices, and have `![0, 0, 0] ≠ ![1, 1, 1]`. -/
theorem symmetric_construction_counterexample :
    let P₀ : Fin 3 → Fin 3 := ![0, 0, 0]; let P₁ : Fin 3 → Fin 3 := ![0, 1, 2]
    let P₂ : Fin 3 → Fin 3 := ![2, 0, 1]; let P₃ : Fin 3 → Fin 3 := ![1, 2, 0]
    let P₀' : Fin 3 → Fin 3 := ![1, 1, 1]
    IsSymFourUniformConfig P₀ P₁ P₂ P₃ ∧ IsSymFourUniformConfig P₀' P₃ P₁ P₂ ∧
      ({P₀, P₁, P₂, P₃} : Finset (Fin 3 → Fin 3)) ∈ (symFourUniformGraph 3).edges ∧
      ({P₀', P₁, P₂, P₃} : Finset (Fin 3 → Fin 3)) ∈ (symFourUniformGraph 3).edges ∧
      #(({P₀, P₁, P₂, P₃} : Finset (Fin 3 → Fin 3)) ∩ {P₀', P₁, P₂, P₃}) = 3 ∧ P₀ ≠ P₀' := by
  dsimp only
  let P₀ : Fin 3 → Fin 3 := ![0, 0, 0]; let P₁ : Fin 3 → Fin 3 := ![0, 1, 2]
  let P₂ : Fin 3 → Fin 3 := ![2, 0, 1]; let P₃ : Fin 3 → Fin 3 := ![1, 2, 0]
  let P₀' : Fin 3 → Fin 3 := ![1, 1, 1]
  have hc : IsSymFourUniformConfig P₀ P₁ P₂ P₃ := by
    rw [isSymFourUniformConfig_iff]; simp [P₀, P₁, P₂, P₃]
  have hc' : IsSymFourUniformConfig P₀' P₃ P₁ P₂ := by
    rw [isSymFourUniformConfig_iff]; simp [P₀', P₁, P₂, P₃]
  have he : ({P₀, P₁, P₂, P₃} : Finset _) ∈ (symFourUniformGraph 3).edges :=
    mem_symFourUniformGraph_edges_iff.mpr ⟨P₀, P₁, P₂, P₃, hc, rfl⟩
  have he' : ({P₀', P₁, P₂, P₃} : Finset _) ∈ (symFourUniformGraph 3).edges := by
    refine mem_symFourUniformGraph_edges_iff.mpr ⟨P₀', P₃, P₁, P₂, hc', ?_⟩
    ext x; simp only [mem_insert, mem_singleton]; tauto
  exact ⟨hc, hc', he, he', by decide, by decide⟩

end SymmetricCounterexample

end Papers.arxiv_2412_19461
