module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dandan Fan, Xiaofeng Gu, Huiqiu Lin,
   "Spectral expansion properties of pseudorandom bipartite graphs", arXiv:2404.06685 (v1),
   https://arxiv.org/abs/2404.06685. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06685.Defs
public import PaperLib.Combinatorics.SpectralGraph.PseudorandomGraph

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Expander Mixing and Bipartite Expander Mixing for `arXiv:2404.06685v1`

This module formalizes the Section 1 spectral mixing theorems and biregularity bridges from
Fan--Gu--Lin (`arXiv:2404.06685v1`,
*Spectral expansion properties of pseudorandom bipartite graphs*):
the Alon--Chung expander mixing lemma for `(n, d, λ)`-graphs, the biregular expander mixing lemma
for `(X, Y, a, b)`-graphs (in both absolute-value, squared, and ratio forms), the equivalence
between `SimpleGraph.IsBiregularWith` and `IsBipartite ∧ IsBiregularOfDegrees`, and concrete
`[Nontrivial]` witnesses.

## Main declarations

- **Ordered edge counts and regular expander mixing**:
  `Papers.arxiv_2404_06685.card_toDigraph_interedges_eq_bipartiteEdgeCount`,
  `Papers.arxiv_2404_06685.bipartiteEdgeCount_self_eq_two_mul_card_edgeFinset_induce`,
  `Papers.arxiv_2404_06685.expander_mixing_lemma`.
- **Biregular expander mixing and spectral properties**:
  `Papers.arxiv_2404_06685.bipartite_expander_mixing_lemma`,
  `Papers.arxiv_2404_06685.bipartite_expander_mixing_lemma_sq`,
  `Papers.arxiv_2404_06685.biregular_density_eq_div_left`,
  `Papers.arxiv_2404_06685.biregular_density_eq_div_right`,
  `Papers.arxiv_2404_06685.bipartite_expander_mixing_lemma_ratio`,
  `Papers.arxiv_2404_06685.bipartite_expander_mixing_lemma_ratio_of_pos`,
  `Papers.arxiv_2404_06685.biregular_extreme_eigenvalues`.
- **Bipartite degree-biregular bridge**:
  `Papers.arxiv_2404_06685.exists_isBiregularWith_of_isBipartite_isRegularOfDegree`,
  `Papers.arxiv_2404_06685.exists_isBiregularWith_of_isBiregularOfDegrees_ne`,
  `Papers.arxiv_2404_06685.exists_isBiregularWith_of_isBipartite_isBiregularOfDegrees`,
  `Papers.arxiv_2404_06685.isBipartite_isBiregularOfDegrees_iff_exists_isBiregularWith`.
- **Concrete `[Nontrivial]` witnesses**:
  `Papers.arxiv_2404_06685.expander_mixing_lemma_witness`,
  `Papers.arxiv_2404_06685.bipartite_expander_mixing_lemma_witness`.

## Source correspondence

Corresponds to Section 1 of `main.tex` (lines 60--101):
- Theorem 1.1 (Expander mixing lemma, `main.tex:74-81`): `expander_mixing_lemma`,
  `card_toDigraph_interedges_eq_bipartiteEdgeCount`,
  `bipartiteEdgeCount_self_eq_two_mul_card_edgeFinset_induce`.
- Theorem 1.2 (Bipartite expander mixing lemma, `main.tex:92-98`):
  `bipartite_expander_mixing_lemma`, `bipartite_expander_mixing_lemma_sq`.
- Edge-density ratio identity and extreme eigenvalues (`main.tex:86, 100`):
  `biregular_density_eq_div_left`, `biregular_density_eq_div_right`,
  `bipartite_expander_mixing_lemma_ratio`, `bipartite_expander_mixing_lemma_ratio_of_pos`,
  `biregular_extreme_eigenvalues`.
- `(X, Y, a, b)`-biregular graph characterization (`main.tex:85, 90`):
  `exists_isBiregularWith_of_isBipartite_isRegularOfDegree`,
  `exists_isBiregularWith_of_isBiregularOfDegrees_ne`,
  `exists_isBiregularWith_of_isBipartite_isBiregularOfDegrees`,
  `isBipartite_isBiregularOfDegrees_iff_exists_isBiregularWith`.
-/

public section

namespace Papers.arxiv_2404_06685

open SimpleGraph Finset

section ExpanderMixingRegular

/-- The number of directed arcs from `A` to `B` in `G.toDigraph` equals `G.bipartiteEdgeCount A B`
(counting edges with both endpoints in `A ∩ B` twice). -/
theorem card_toDigraph_interedges_eq_bipartiteEdgeCount {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    #(G.toDigraph.interedges A B) = G.bipartiteEdgeCount A B := by
  rw [bipartiteEdgeCount_def]
  congr 1
  ext ⟨u, v⟩
  simp [Digraph.mem_interedges_iff, and_assoc]

/-- Within a vertex subset `U`, `G.bipartiteEdgeCount U U` equals twice the number of edges of the
induced subgraph `G[U]`. -/
theorem bipartiteEdgeCount_self_eq_two_mul_card_edgeFinset_induce {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    G.bipartiteEdgeCount U U = 2 * #(G.induce (U : Set V)).edgeFinset := by
  rw [← card_toDigraph_interedges_eq_bipartiteEdgeCount,
    G.card_interedges_self_eq_two_mul_card_edgeFinset_induce]

/-- **Expander mixing lemma** for `(n, d, λ)`-graphs: for all vertex subsets `A, B : Finset V`,
`|e(A, B) - (d / n) * |A| * |B|| ≤ λ * √(|A| * |B| * (1 - |A| / n) * (1 - |B| / n))`. -/
theorem expander_mixing_lemma {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n d : ℕ} {lam : ℝ}
    (h : PaperLib.SimpleGraph.IsNDLambdaGraph G n d lam) (A B : Finset V) :
    |(G.bipartiteEdgeCount A B : ℝ) - (d : ℝ) / (n : ℝ) * (A.card : ℝ) * (B.card : ℝ)| ≤
      lam * Real.sqrt ((A.card : ℝ) * (B.card : ℝ) *
        (1 - (A.card : ℝ) / (n : ℝ)) * (1 - (B.card : ℝ) / (n : ℝ))) := by
  have hmix := h.abs_card_interedges_sub_le_density A B
  rw [card_toDigraph_interedges_eq_bipartiteEdgeCount] at hmix
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h.pos
  have hA_le : (A.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_univ A).trans_eq h.card_eq
  have h1A_nn : 0 ≤ 1 - (A.card : ℝ) / (n : ℝ) :=
    sub_nonneg.mpr ((div_le_one hn_pos).mpr hA_le)
  have hAnn : 0 ≤ (A.card : ℝ) * (1 - (A.card : ℝ) / (n : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) h1A_nn
  have hlhs : (G.bipartiteEdgeCount A B : ℝ) - (A.card : ℝ) * (B.card : ℝ) * (d : ℝ) / (n : ℝ) =
      (G.bipartiteEdgeCount A B : ℝ) - (d : ℝ) / (n : ℝ) * (A.card : ℝ) * (B.card : ℝ) := by
    ring
  have hrhs : lam * Real.sqrt ((A.card : ℝ) * (1 - (A.card : ℝ) / (n : ℝ))) *
        Real.sqrt ((B.card : ℝ) * (1 - (B.card : ℝ) / (n : ℝ))) =
      lam * Real.sqrt ((A.card : ℝ) * (B.card : ℝ) *
        (1 - (A.card : ℝ) / (n : ℝ)) * (1 - (B.card : ℝ) / (n : ℝ))) := by
    rw [mul_assoc, ← Real.sqrt_mul hAnn]
    congr 2
    ring
  rwa [hlhs, hrhs] at hmix

end ExpanderMixingRegular

section BipartiteExpanderMixing

/-- **Bipartite expander mixing lemma**: for an `(a, b)`-biregular bipartite graph `G` with
bipartition `(X, Y)` on at least `3` vertices, every pair of subsets `A ⊆ X` and `B ⊆ Y` satisfies
`|e(A, B) - √(ab) / √(|X| |Y|) * |A| * |B|| ≤ λ₂ * √(|A| |B| (1 - |A| / |X|) (1 - |B| / |Y|))`.
-/
theorem bipartite_expander_mixing_lemma {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y A B : Finset V} {a b : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 3 ≤ Fintype.card V) (hA : A ⊆ X) (hB : B ⊆ Y) :
    |(G.bipartiteEdgeCount A B : ℝ) -
        Real.sqrt ((a : ℝ) * (b : ℝ)) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
          (A.card : ℝ) * (B.card : ℝ)| ≤
      G.adjEigenvalues ⟨1, by omega⟩ *
        Real.sqrt ((A.card : ℝ) * (B.card : ℝ) *
          (1 - (A.card : ℝ) / (X.card : ℝ)) * (1 - (B.card : ℝ) / (Y.card : ℝ))) :=
  h.bipartite_expander_mixing hcard hA hB

/-- **Bipartite expander mixing lemma (squared form)**: for an `(a, b)`-biregular bipartite graph
`G` with bipartition `(X, Y)` on at least `2` vertices, every pair `A ⊆ X` and `B ⊆ Y` satisfies
`(e(A, B) - √(ab) / √(|X| |Y|) * |A| * |B|) ^ 2 ≤ λ₂ ^ 2 * |A| |B| (1 - |A|/|X|) (1 - |B|/|Y|)`.
-/
theorem bipartite_expander_mixing_lemma_sq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y A B : Finset V} {a b : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 1 < Fintype.card V) (hA : A ⊆ X) (hB : B ⊆ Y) :
    ((G.bipartiteEdgeCount A B : ℝ) -
        Real.sqrt ((a : ℝ) * (b : ℝ)) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
          (A.card : ℝ) * (B.card : ℝ)) ^ 2 ≤
      (G.adjEigenvalues ⟨1, hcard⟩) ^ 2 * (A.card : ℝ) * (B.card : ℝ) *
        (1 - (A.card : ℝ) / (X.card : ℝ)) * (1 - (B.card : ℝ) / (Y.card : ℝ)) :=
  h.bipartite_expander_mixing_sq hcard hA hB

/-- When both parts `X` and `Y` of an `(a, b)`-biregular graph are nonempty, the bipartite edge
density satisfies `√(a * b) / √(|X| * |Y|) = b / |X|`. -/
theorem biregular_density_eq_div_left {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b : ℕ}
    (h : G.IsBiregularWith X Y a b) (hX : 0 < X.card) (hY : 0 < Y.card) :
    Real.sqrt ((a : ℝ) * (b : ℝ)) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) =
      (b : ℝ) / (X.card : ℝ) := by
  have hXpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hX
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY
  have hmul : (a : ℝ) * (X.card : ℝ) = (b : ℝ) * (Y.card : ℝ) := by
    exact_mod_cast h.mul_card_eq_mul_card
  have hsq : ((a : ℝ) * (b : ℝ)) / ((X.card : ℝ) * (Y.card : ℝ)) =
      ((b : ℝ) / (X.card : ℝ)) ^ 2 := by
    field_simp [hXpos.ne', hYpos.ne']
    nlinarith [hmul]
  rw [← Real.sqrt_div (by positivity), hsq, Real.sqrt_sq (by positivity)]

/-- When both parts `X` and `Y` of an `(a, b)`-biregular graph are nonempty, the bipartite edge
density satisfies `√(a * b) / √(|X| * |Y|) = a / |Y|`. -/
theorem biregular_density_eq_div_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b : ℕ}
    (h : G.IsBiregularWith X Y a b) (hX : 0 < X.card) (hY : 0 < Y.card) :
    Real.sqrt ((a : ℝ) * (b : ℝ)) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) =
      (a : ℝ) / (Y.card : ℝ) := by
  rw [mul_comm (a : ℝ) (b : ℝ), mul_comm (X.card : ℝ) (Y.card : ℝ)]
  exact biregular_density_eq_div_left h.symm hY hX

/-- **Bipartite expander mixing lemma (ratio form)**: when `X` and `Y` are both nonempty and
`3 ≤ Fintype.card V`, substituting `√(ab) / √(|X| |Y|) = b / |X| = a / |Y|` gives the ratio
bounds for `|e(A, B) - (b / |X|) |A| |B||` and `|e(A, B) - (a / |Y|) |A| |B||`. -/
theorem bipartite_expander_mixing_lemma_ratio {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y A B : Finset V} {a b : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 3 ≤ Fintype.card V)
    (hX : 0 < X.card) (hY : 0 < Y.card) (hA : A ⊆ X) (hB : B ⊆ Y) :
    |(G.bipartiteEdgeCount A B : ℝ) - (b : ℝ) / (X.card : ℝ) * (A.card : ℝ) * (B.card : ℝ)| ≤
        G.adjEigenvalues ⟨1, by omega⟩ *
          Real.sqrt ((A.card : ℝ) * (B.card : ℝ) *
            (1 - (A.card : ℝ) / (X.card : ℝ)) * (1 - (B.card : ℝ) / (Y.card : ℝ))) ∧
      |(G.bipartiteEdgeCount A B : ℝ) - (a : ℝ) / (Y.card : ℝ) * (A.card : ℝ) * (B.card : ℝ)| ≤
        G.adjEigenvalues ⟨1, by omega⟩ *
          Real.sqrt ((A.card : ℝ) * (B.card : ℝ) *
            (1 - (A.card : ℝ) / (X.card : ℝ)) * (1 - (B.card : ℝ) / (Y.card : ℝ))) := by
  have hbase := bipartite_expander_mixing_lemma h hcard hA hB
  refine ⟨?_, ?_⟩
  · rwa [biregular_density_eq_div_left h hX hY] at hbase
  · rwa [biregular_density_eq_div_right h hX hY] at hbase

/-- **Bipartite expander mixing lemma (positive-degree ratio form)**: when `0 < a`, `0 < b`, and
`3 ≤ Fintype.card V`, both parts `X` and `Y` are automatically nonempty, yielding both ratio forms
`b / |X|` and `a / |Y|`. -/
theorem bipartite_expander_mixing_lemma_ratio_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y A B : Finset V} {a b : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 3 ≤ Fintype.card V) (ha : 0 < a) (hb : 0 < b)
    (hA : A ⊆ X) (hB : B ⊆ Y) :
    |(G.bipartiteEdgeCount A B : ℝ) - (b : ℝ) / (X.card : ℝ) * (A.card : ℝ) * (B.card : ℝ)| ≤
        G.adjEigenvalues ⟨1, by omega⟩ *
          Real.sqrt ((A.card : ℝ) * (B.card : ℝ) *
            (1 - (A.card : ℝ) / (X.card : ℝ)) * (1 - (B.card : ℝ) / (Y.card : ℝ))) ∧
      |(G.bipartiteEdgeCount A B : ℝ) - (a : ℝ) / (Y.card : ℝ) * (A.card : ℝ) * (B.card : ℝ)| ≤
        G.adjEigenvalues ⟨1, by omega⟩ *
          Real.sqrt ((A.card : ℝ) * (B.card : ℝ) *
            (1 - (A.card : ℝ) / (X.card : ℝ)) * (1 - (B.card : ℝ) / (Y.card : ℝ))) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hX, hY⟩ := h.nonempty_parts ha hb
  exact bipartite_expander_mixing_lemma_ratio h hcard hX.card_pos hY.card_pos hA hB

/-- Extreme eigenvalues and spectral symmetry of an `(a, b)`-biregular graph on at least `3`
vertices: `λ₀ = √(ab)`, `λₙ₋₁ = -√(ab)`, and `0 ≤ λ₁`. -/
theorem biregular_extreme_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {a b : ℕ}
    (h : G.IsBiregularWith X Y a b) (hcard : 3 ≤ Fintype.card V) :
    G.adjEigenvalues ⟨0, by omega⟩ = Real.sqrt ((a : ℝ) * (b : ℝ)) ∧
      G.adjEigenvalues ⟨Fintype.card V - 1, by omega⟩ = -Real.sqrt ((a : ℝ) * (b : ℝ)) ∧
      0 ≤ G.adjEigenvalues ⟨1, by omega⟩ := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h0 : G.adjEigenvalues ⟨0, by omega⟩ = Real.sqrt ((a : ℝ) * (b : ℝ)) :=
    h.adjEigenvalues_zero_eq_sqrt_mul
  have hlast : G.adjEigenvalues ⟨Fintype.card V - 1, by omega⟩ =
      -Real.sqrt ((a : ℝ) * (b : ℝ)) := by
    have hrev := h.isBipartite.adjEigenvalues_rev ⟨0, by omega⟩
    have hidx : Fin.rev (⟨0, by omega⟩ : Fin (Fintype.card V)) =
        ⟨Fintype.card V - 1, by omega⟩ := by
      ext
      simp [Fin.val_rev]
    rw [hidx] at hrev
    rw [hrev, h0]
  exact ⟨h0, hlast, h.isBipartite.adjEigenvalues_one_nonneg (by omega)⟩

end BipartiteExpanderMixing

section BipartiteVsBiregular

/-- Any `d`-regular bipartite finite simple graph admits an `(X, Y)`-bipartition witnessing
`SimpleGraph.IsBiregularWith X Y d d`. -/
theorem exists_isBiregularWith_of_isBipartite_isRegularOfDegree {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hbip : G.IsBipartite) (hreg : G.IsRegularOfDegree d) :
    ∃ X Y : Finset V, G.IsBiregularWith X Y d d := by
  obtain ⟨c⟩ := hbip
  let X : Finset V := Finset.univ.filter fun v ↦ c v = 0
  let Y : Finset V := Finset.univ.filter fun v ↦ c v = 1
  refine ⟨X, Y, hreg.isBiregularWith ?_ ?_ ?_ ?_⟩
  · rw [Finset.disjoint_left]
    intro v hvX hvY
    simp only [X, Y, Finset.mem_filter, Finset.mem_univ, true_and] at hvX hvY
    omega
  · ext v
    simp only [X, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  · intro u hu v hv hadj
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact c.valid hadj (hu.trans hv.symm)
  · intro u hu v hv hadj
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact c.valid hadj (hu.trans hv.symm)

/-- Any finite `(a, b)`-biregular graph (in the degree sense `SimpleGraph.IsBiregularOfDegrees`)
with `a ≠ b` admits a canonical `(a, b)`-biregular bipartition `(X, Y)` determined by the
vertex degrees. -/
theorem exists_isBiregularWith_of_isBiregularOfDegrees_ne {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
    (hab : a ≠ b) (hreg : G.IsBiregularOfDegrees a b) :
    ∃ X Y : Finset V, G.IsBiregularWith X Y a b := by
  let X : Finset V := Finset.univ.filter fun v ↦ G.degree v = a
  let Y : Finset V := Finset.univ.filter fun v ↦ G.degree v = b
  refine ⟨X, Y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hvX hvY
    simp only [X, Y, Finset.mem_filter, Finset.mem_univ, true_and] at hvX hvY
    exact hab (hvX.symm.trans hvY)
  · ext v
    simp only [X, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hreg.1 v
  · intro u hu v hv hadj
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rcases hreg.2 hadj with ⟨_, hvb⟩ | ⟨hub, _⟩
    · exact hab (hv.symm.trans hvb)
    · exact hab (hu.symm.trans hub)
  · intro u hu v hv hadj
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rcases hreg.2 hadj with ⟨hua, _⟩ | ⟨_, hva⟩
    · exact hab (hua.symm.trans hu)
    · exact hab (hva.symm.trans hv)
  · intro u hu
    exact (Finset.mem_filter.mp hu).2
  · intro v hv
    exact (Finset.mem_filter.mp hv).2

/-- Every finite bipartite `(a, b)`-biregular graph (`G.IsBipartite` and
`G.IsBiregularOfDegrees a b`) admits an explicit `(a, b)`-biregular bipartition `(X, Y)`
satisfying `SimpleGraph.IsBiregularWith X Y a b`. -/
theorem exists_isBiregularWith_of_isBipartite_isBiregularOfDegrees {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
    (hbip : G.IsBipartite) (hreg : G.IsBiregularOfDegrees a b) :
    ∃ X Y : Finset V, G.IsBiregularWith X Y a b := by
  by_cases hab : a = b
  · subst hab
    exact exists_isBiregularWith_of_isBipartite_isRegularOfDegree hbip
      ((isBiregularOfDegrees_self_iff G a).mp hreg)
  · exact exists_isBiregularWith_of_isBiregularOfDegrees_ne hab hreg

/-- Equivalence between being bipartite and `(a, b)`-biregular in vertex degrees and admitting an
`(a, b)`-biregular bipartition `(X, Y)`. -/
theorem isBipartite_isBiregularOfDegrees_iff_exists_isBiregularWith {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : ℕ) :
    (G.IsBipartite ∧ G.IsBiregularOfDegrees a b) ↔ ∃ X Y : Finset V, G.IsBiregularWith X Y a b :=
  ⟨fun ⟨hbip, hreg⟩ ↦ exists_isBiregularWith_of_isBipartite_isBiregularOfDegrees hbip hreg,
   fun ⟨_, _, h⟩ ↦ ⟨h.isBipartite, h.isBiregularOfDegrees⟩⟩

end BipartiteVsBiregular

section Witnesses

/-- Concrete `[Nontrivial]` witness for `expander_mixing_lemma`: on `K_{2, 2, 2}`
(`completeEquipartiteGraph 3 2`), which is a `(6, 4, 2)`-graph, the expander mixing lemma holds
for disjoint `2`-vertex parts `A, B` with `e(A, B) = 4`, `(4/6) * 2 * 2 = 8/3`, and
`|4 - 8/3| = 4/3 ≤ 2 * √(2 * 2 * (1 - 2/6) * (1 - 2/6)) = 8/3`. -/
theorem expander_mixing_lemma_witness :
    let G := completeEquipartiteGraph 3 2
    let A : Finset (Fin 3 × Fin 2) := Finset.univ.filter fun p ↦ p.1 = 0
    let B : Finset (Fin 3 × Fin 2) := Finset.univ.filter fun p ↦ p.1 = 1
    PaperLib.SimpleGraph.IsNDLambdaGraph G 6 4 2 ∧
      |(G.bipartiteEdgeCount A B : ℝ) - (4 : ℝ) / (6 : ℝ) * (A.card : ℝ) * (B.card : ℝ)| ≤
        2 * Real.sqrt ((A.card : ℝ) * (B.card : ℝ) *
          (1 - (A.card : ℝ) / (6 : ℝ)) * (1 - (B.card : ℝ) / (6 : ℝ))) ∧
      G.bipartiteEdgeCount A B = 4 := by
  intro G A B
  have hG : PaperLib.SimpleGraph.IsNDLambdaGraph G 6 4 2 := by
    simpa using PaperLib.SimpleGraph.isNDLambdaGraph_completeEquipartiteGraph
      (r := 3) (m := 2) (by decide) (by decide)
  exact ⟨hG, expander_mixing_lemma hG A B, by decide⟩

/-- Concrete `[Nontrivial]` witness for `bipartite_expander_mixing_lemma`,
`bipartite_expander_mixing_lemma_ratio_of_pos`, and
`exists_isBiregularWith_of_isBipartite_isBiregularOfDegrees`: on `K_{2, 3}` (non-regular
`(3, 2)`-biregular on `5` vertices) and `K₂ ⊔ K₂` (`(1, 1)`-biregular on `4` vertices with
`λ₂ = 1`), all hypotheses hold jointly with nontrivial edge-mixing bounds and sharp equality
`1 / 2 = 1 / 2`. -/
theorem bipartite_expander_mixing_lemma_witness :
    (let G23 := (⊤ : SimpleGraph Bool).comap (Sum.isLeft : Fin 2 ⊕ Fin 3 → Bool)
     ∃ X Y : Finset (Fin 2 ⊕ Fin 3), G23.IsBiregularWith X Y 3 2) ∧
      (let G := bipartiteMatchingGraph (Fin 2)
       let X : Finset (Fin 2 ⊕ Fin 2) := Finset.univ.map Function.Embedding.inl
       let Y : Finset (Fin 2 ⊕ Fin 2) := Finset.univ.map Function.Embedding.inr
       let A : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 0}
       let B : Finset (Fin 2 ⊕ Fin 2) := {Sum.inr 0}
       G.IsBiregularWith X Y 1 1 ∧
         |(G.bipartiteEdgeCount A B : ℝ) - (1 : ℝ) / (X.card : ℝ) * (A.card : ℝ) * (B.card : ℝ)| ≤
           G.adjEigenvalues ⟨1, by decide⟩ *
             Real.sqrt ((A.card : ℝ) * (B.card : ℝ) *
               (1 - (A.card : ℝ) / (X.card : ℝ)) * (1 - (B.card : ℝ) / (Y.card : ℝ))) ∧
         |(G.bipartiteEdgeCount A B : ℝ) - (1 : ℝ) / (X.card : ℝ) * (A.card : ℝ) * (B.card : ℝ)| =
           1 / 2 ∧
         G.adjEigenvalues ⟨1, by decide⟩ *
           Real.sqrt ((A.card : ℝ) * (B.card : ℝ) *
             (1 - (A.card : ℝ) / (X.card : ℝ)) * (1 - (B.card : ℝ) / (Y.card : ℝ))) = 1 / 2) := by
  constructor
  · intro G23
    obtain ⟨h23, _, _⟩ :=
      bipartite_expander_mixing_completeBipartiteGraph_eq Finset.univ Finset.univ
    exact exists_isBiregularWith_of_isBipartite_isBiregularOfDegrees
      h23.isBipartite h23.isBiregularOfDegrees
  · intro G X Y A B
    obtain ⟨hreg, hA, hB, _, _⟩ := bipartite_expander_mixing_bipartiteMatchingGraph_biregular
    have hmix := (bipartite_expander_mixing_lemma_ratio_of_pos hreg (by decide)
      (by decide) (by decide) hA hB).1
    have hlam : G.adjEigenvalues ⟨1, by decide⟩ = 1 :=
      adjEigenvalues_one_bipartiteMatchingGraph_fin_two
    have hX : X.card = 2 := by simp [X]
    have hY : Y.card = 2 := by simp [Y]
    have hAc : A.card = 1 := by simp [A]
    have hBc : B.card = 1 := by simp [B]
    have hcnt : G.bipartiteEdgeCount A B = 1 := by decide
    have hlhs : |(G.bipartiteEdgeCount A B : ℝ) -
        (1 : ℝ) / (X.card : ℝ) * (A.card : ℝ) * (B.card : ℝ)| = 1 / 2 := by
      rw [hcnt, hX, hAc, hBc]
      norm_num
    have hrhs : G.adjEigenvalues ⟨1, by decide⟩ *
        Real.sqrt ((A.card : ℝ) * (B.card : ℝ) *
          (1 - (A.card : ℝ) / (X.card : ℝ)) * (1 - (B.card : ℝ) / (Y.card : ℝ))) = 1 / 2 := by
      rw [hlam, hX, hY, hAc, hBc]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    exact ⟨hreg, by simpa only [Nat.cast_one] using hmix, hlhs, hrhs⟩

end Witnesses

end Papers.arxiv_2404_06685
