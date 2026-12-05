module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel L. Freed, "Combinatorial
   Nullstellensatz Techniques", arXiv:2408.03443 (v1), https://arxiv.org/abs/2408.03443v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2408_03443.BooleanParity

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.FieldTheory.Finite.Basic

/-!
# Graph Applications of Boolean-Cube Parity and Exclusion Polynomials

This module formalizes the graph-theoretic section ("2. Expressions in $F_p$", lines 189–224) of
Daniel L. Freed's preprint *Combinatorial Nullstellensatz Techniques* (`arXiv:2408.03443v1`) in
standard Lean axioms.

Applying the Boolean-cube subset-parity corollary of Theorem 6 (`theorem6_corollary_subsets`)
over `ZMod p` to indicator polynomials built from incidence matrices, vertex neighborhoods, and
inclusion-exclusion over `d`-cliques, we establish:
1. Theorem 9 on the equality modulo `p` of even and odd edge subsets `K ⊆ E(G)` in which every
   vertex has degree `k (mod p)` (both via `subgraphEdgeDegree` and via `SimpleGraph.fromEdgeSet`).
2. The vertex-subset degree parity theorem for subsets `S ⊆ V(G)` containing `U` in which every
   `u ∈ U` has `|N_G(u) ∩ S| ≡ k (mod p)` when `k ≠ 0` and `2(p - 1)|U| < |V|`, together with a
   sharpness counterexample on `Fin 4` showing that the parenthetical equality question
   (`|V| = 2(p - 1)|U|` with `|V| > 2` or `p > 2`) fails for `p = 2, |V| > 2`.
3. Alon's Proposition 6.2 and its generalized parity extension for the number of `d`-cliques
   intersecting `U ⊆ V`, the extra-subset count bounds for `p > 2` and `p > 3` (with a `p = 2`
   counterexample), and a counterexample on `Fin 4` (`p = 3`, `d = 2`, `G = K_2 ⊔ K_2`) refuting
   Footnote 7's equality-case condition.

## Main declarations

- `Papers.arxiv_2408_03443.subgraphEdgeDegree`,
  `Papers.arxiv_2408_03443.subgraphEdgeDegree_def`,
  `Papers.arxiv_2408_03443.subgraphEdgeDegree_eq_degree_fromEdgeSet`: degree of a vertex in an
  edge subset `K : Finset G.edgeSet` and its equality with `SimpleGraph.fromEdgeSet` degree.
- `Papers.arxiv_2408_03443.edgeDegreePoly`,
  `Papers.arxiv_2408_03443.edgeDegreePoly_def`,
  `Papers.arxiv_2408_03443.eval_edgeDegreePoly`,
  `Papers.arxiv_2408_03443.totalDegree_edgeDegreePoly_le`: linear edge-incidence polynomial
  `∑_{e ∋ v} x_e - k` over `ZMod p`, its indicator evaluation, and total degree bound `≤ 1`.
- `Papers.arxiv_2408_03443.theorem9_graph_edge_degree_parity`,
  `Papers.arxiv_2408_03443.theorem9_graph_edge_degree_parity_fromEdgeSet`: Theorem 9 on parity
  modulo `p` of even and odd edge subsets with prescribed vertex degrees modulo `p`.
- `Papers.arxiv_2408_03443.vertexSubsetDegreePoly`,
  `Papers.arxiv_2408_03443.vertexSubsetDegreePoly_def`,
  `Papers.arxiv_2408_03443.eval_vertexSubsetDegreePoly`,
  `Papers.arxiv_2408_03443.totalDegree_vertexSubsetDegreePoly_le`: quadratic vertex-neighborhood
  polynomial `x_u ∑_{v ∈ N(u)} x_v - k` over `ZMod p`, its indicator evaluation, and degree `≤ 2`.
- `Papers.arxiv_2408_03443.vertex_subset_degree_parity`,
  `Papers.arxiv_2408_03443.vertex_subset_equality_sharpness_zmod_two`: vertex-subset degree parity
  theorem for `2(p - 1)|U| < |V|` and `k ≠ 0`, and sharpness witness at `p = 2, |V| = 4`.
- `Papers.arxiv_2408_03443.commonCliqueCount`,
  `Papers.arxiv_2408_03443.commonCliqueCount_def`,
  `Papers.arxiv_2408_03443.intersectingCliqueCount`,
  `Papers.arxiv_2408_03443.intersectingCliqueCount_def`,
  `Papers.arxiv_2408_03443.intersectingCliqueCount_empty`: counts of `d`-cliques containing `I`
  and intersecting `U`.
- `Papers.arxiv_2408_03443.cliqueInclusionExclusionPoly`,
  `Papers.arxiv_2408_03443.cliqueInclusionExclusionPoly_def`,
  `Papers.arxiv_2408_03443.eval_cliqueInclusionExclusionPoly`,
  `Papers.arxiv_2408_03443.totalDegree_cliqueInclusionExclusionPoly_le`: inclusion-exclusion
  polynomial for intersecting `d`-cliques, its evaluation on indicator vectors, and degree `≤ d`.
- `Papers.arxiv_2408_03443.proposition_6_2_generalized`,
  `Papers.arxiv_2408_03443.proposition_6_2`,
  `Papers.arxiv_2408_03443.proposition_6_2_extra_subsets`,
  `Papers.arxiv_2408_03443.prop62_extra_subsets_p_two_counterexample`,
  `Papers.arxiv_2408_03443.erratum_prop62_footnote_counterexample`: Alon's Proposition 6.2, its
  modulo-`p` parity generalization, extra-subset lower bounds and `p = 2` boundary case, and the
  Footnote 7 equality-case counterexample.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.03443v1`), Section
"2. Expressions in $F_p$" (lines 189–224):
- Theorem 9 (lines 195–205): `subgraphEdgeDegree`, `subgraphEdgeDegree_eq_degree_fromEdgeSet`,
  `edgeDegreePoly`, `theorem9_graph_edge_degree_parity`, and
  `theorem9_graph_edge_degree_parity_fromEdgeSet`.
- Vertex-subset degree construction and equality-case question (lines 207–216):
  `vertexSubsetDegreePoly`, `vertex_subset_degree_parity`, and
  `vertex_subset_equality_sharpness_zmod_two`.
- Proposition 6.2 from [1], Footnote 7, and Minor Generalization (lines 220–224):
  `commonCliqueCount`, `intersectingCliqueCount`, `cliqueInclusionExclusionPoly`,
  `proposition_6_2_generalized`, `proposition_6_2`, `proposition_6_2_extra_subsets`,
  `prop62_extra_subsets_p_two_counterexample`, and `erratum_prop62_footnote_counterexample`.

## Formalization Notes

- **Footnote 7 to Proposition 6.2 (`main.tex`, line 220,
  `arXiv:2408.03443v1`)**: Footnote 7 asserts that in Proposition 6.2 (`|V| > d(p - 1)`),
  equality `|V| = d(p - 1)` is permitted "provided `|V| ≠ d` or `V` is not complete". While
  that condition characterizes the equality case for `p = 2` (where `d(p - 1) = d`), it fails
  for `p > 2`. For `p = 3`, `d = 2`, `V = Fin 4`, and `G = K_2 ⊔ K_2` with edges `{0, 1}` and
  `{2, 3}`, we have `|V| = 4 = 2 * (3 - 1)`, `|V| ≠ 2`, and `G ≠ ⊤`, yet every nonempty
  subset `U ⊆ Fin 4` intersects either `1` or `2` edges of `G`, so no nonempty subset has
  intersecting `2`-clique count divisible by `3` (`erratum_prop62_footnote_counterexample`).
- **Extra-subset count in the `k = 0` parity comment (`main.tex`,
  line 224, `arXiv:2408.03443v1`)**: Line 224 states that for `k = 0`, given a nonempty even
  subset `U₀ ⊆ V` whose intersecting `d`-clique count is `0` modulo `p`, excluding `∅` and
  `U₀` yields "at least two more subsets satisfying it". Because the parity congruence only
  equates even and odd counts modulo `p`, having `≥ 2` even subsets guarantees at least `2`
  additional subsets when `p > 3` (`≥ 4` total), at least `1` additional subset when `p = 3`
  (`≥ 3` total), and no additional subsets when `p = 2` (as shown on `V = Fin 2`, `d = 1`,
  `G = ⊥` with `U₀ = Fin 2`, where only `2` subsets satisfy the condition; see
  `proposition_6_2_extra_subsets` and `prop62_extra_subsets_p_two_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2408_03443

/-! ### Shared polynomial degree and parity helpers -/

private lemma totalDegree_X_le_one {σ R : Type*} [CommSemiring R] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  exact le_trans (MvPolynomial.totalDegree_monomial_le _ _) (by simp)

private lemma totalDegree_sub_C_le {σ R : Type*} [CommRing R] (f : MvPolynomial σ R) (c : R) :
    (f - MvPolynomial.C c).totalDegree ≤ f.totalDegree := by
  rw [sub_eq_add_neg]
  refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
  rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]
  exact max_le le_rfl (Nat.zero_le _)

private lemma parity_eq_of_finset_totalDegree_lt {p : ℕ} [Fact p.Prime] {A ι : Type*}
    [Fintype A] [DecidableEq A] [Fintype ι] (f : ι → MvPolynomial A (ZMod p))
    (hdeg : (p - 1) * ∑ i : ι, (f i).totalDegree < Fintype.card A) :
    ((Finset.univ.filter fun S : Finset A ↦
        Even S.card ∧ ∀ i : ι, MvPolynomial.eval (indicatorVec (ZMod p) S) (f i) = 0).card :
      ZMod p) =
    ((Finset.univ.filter fun S : Finset A ↦
        Odd S.card ∧ ∀ i : ι, MvPolynomial.eval (indicatorVec (ZMod p) S) (f i) = 0).card :
      ZMod p) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hdeg' : (p - 1) * ∑ j : Fin (Fintype.card ι), (f (e j)).totalDegree < Fintype.card A := by
    rwa [Fintype.sum_equiv e (fun j ↦ (f (e j)).totalDegree) (fun i ↦ (f i).totalDegree)
      (fun _ ↦ rfl)]
  have hcor := theorem6_corollary_subsets (fun j ↦ f (e j)) hdeg'
  have hcongr : ∀ P_par : ℕ → Prop, [DecidablePred P_par] →
      (Finset.univ.filter fun S : Finset A ↦
        P_par S.card ∧ ∀ i : ι, MvPolynomial.eval (indicatorVec (ZMod p) S) (f i) = 0) =
      (Finset.univ.filter fun S : Finset A ↦
        P_par S.card ∧ ∀ j : Fin (Fintype.card ι),
          MvPolynomial.eval (indicatorVec (ZMod p) S) (f (e j)) = 0) := by
    intro P_par _
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
    intro _
    exact ⟨fun h j ↦ h (e j), fun h i ↦ by simpa using h (e.symm i)⟩
  rw [hcongr Even, hcongr Odd]
  exact hcor

/-! ### Theorem 9: Vertex degrees with respect to edge subsets -/

/-- Degree of vertex `v` in the spanning subgraph determined by `K : Finset G.edgeSet`,
defined as the number of edges in `K` incident to `v`. -/
def subgraphEdgeDegree {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (K : Finset G.edgeSet) (v : V) : ℕ :=
  (K.filter fun e : G.edgeSet ↦ v ∈ e.1).card

/-- Definitional unfolding of `subgraphEdgeDegree`. -/
lemma subgraphEdgeDegree_def {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (K : Finset G.edgeSet) (v : V) :
    subgraphEdgeDegree G K v = (K.filter fun e : G.edgeSet ↦ v ∈ e.1).card :=
  rfl

/-- `subgraphEdgeDegree G K v` equals the graph degree of `v` in `SimpleGraph.fromEdgeSet`
applied to the edge image of `K`. -/
lemma subgraphEdgeDegree_eq_degree_fromEdgeSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (K : Finset G.edgeSet) (v : V) :
    subgraphEdgeDegree G K v = (SimpleGraph.fromEdgeSet (K.image Subtype.val)).degree v := by
  rw [subgraphEdgeDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun (e : G.edgeSet) (he : e ∈ K.filter fun e : G.edgeSet ↦ v ∈ e.1) ↦
      Sym2.Mem.other (Finset.mem_filter.mp he).2) ?_ ?_ ?_
  · intro e he
    have heK : e ∈ K := (Finset.mem_filter.mp he).1
    have hve : v ∈ e.1 := (Finset.mem_filter.mp he).2
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.fromEdgeSet_adj]
    refine ⟨?_, (G.edge_other_ne e.2 hve).symm⟩
    rw [Sym2.other_spec hve]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val heK)
  · intro e₁ he₁ e₂ he₂ h
    apply Subtype.ext
    rw [← Sym2.other_spec (Finset.mem_filter.mp he₁).2,
      ← Sym2.other_spec (Finset.mem_filter.mp he₂).2, h]
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.fromEdgeSet_adj] at hw
    rcases hw with ⟨hw_mem, hvw⟩
    rw [Finset.mem_coe, Finset.mem_image] at hw_mem
    obtain ⟨e, heK, he_eq⟩ := hw_mem
    have hve : v ∈ e.1 := he_eq.symm ▸ Sym2.mem_mk_left v w
    refine ⟨e, Finset.mem_filter.mpr ⟨heK, hve⟩, ?_⟩
    have hspec : s(v, Sym2.Mem.other hve) = s(v, w) := (Sym2.other_spec hve).trans he_eq
    rcases Sym2.eq_iff.mp hspec with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact (hvw h).elim

/-- The linear polynomial `∑_{e ∋ v} x_e - k` over `ZMod p` whose vanishing on the indicator
vector of `K ⊆ E(G)` expresses `subgraphEdgeDegree G K v ≡ k (mod p)`. -/
noncomputable def edgeDegreePoly {p : ℕ} {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (k : ZMod p) (v : V) : MvPolynomial G.edgeSet (ZMod p) :=
  (∑ e : G.edgeSet, if v ∈ e.1 then MvPolynomial.X e else 0) - MvPolynomial.C k

/-- Definitional unfolding of `edgeDegreePoly`. -/
lemma edgeDegreePoly_def {p : ℕ} {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (k : ZMod p) (v : V) :
    edgeDegreePoly G k v =
      (∑ e : G.edgeSet, if v ∈ e.1 then MvPolynomial.X e else 0) - MvPolynomial.C k :=
  rfl

/-- Evaluating `edgeDegreePoly G k v` on the indicator vector of `K : Finset G.edgeSet` gives
`(subgraphEdgeDegree G K v : ZMod p) - k`. -/
@[simp]
lemma eval_edgeDegreePoly {p : ℕ} {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableEq G.edgeSet] (K : Finset G.edgeSet) (k : ZMod p) (v : V) :
    MvPolynomial.eval (indicatorVec (ZMod p) K) (edgeDegreePoly G k v) =
      (subgraphEdgeDegree G K v : ZMod p) - k := by
  rw [edgeDegreePoly_def, map_sub, map_sum, MvPolynomial.eval_C, subgraphEdgeDegree_def]
  congr 1
  have hsum : (∑ e : G.edgeSet,
      MvPolynomial.eval (indicatorVec (ZMod p) K)
        (if v ∈ e.1 then (MvPolynomial.X e : MvPolynomial G.edgeSet (ZMod p)) else 0)) =
      ∑ e : G.edgeSet, if v ∈ e.1 ∧ e ∈ K then (1 : ZMod p) else 0 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hv : v ∈ e.1 <;> by_cases heK : e ∈ K <;>
      simp [hv, heK, indicatorVec_apply]
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]

/-- `edgeDegreePoly G k v` has total degree at most `1`. -/
lemma totalDegree_edgeDegreePoly_le {p : ℕ} {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (k : ZMod p) (v : V) :
    (edgeDegreePoly G k v).totalDegree ≤ 1 := by
  rw [edgeDegreePoly_def]
  refine le_trans (totalDegree_sub_C_le _ k) ?_
  refine MvPolynomial.totalDegree_finsetSum_le fun e _ ↦ ?_
  split_ifs
  · exact totalDegree_X_le_one e
  · simp

/-- **Edge-Subset Degree Parity**: for a finite graph `G = (V, E)` and a prime `p` with
`|V| * (p - 1) < |E|`, and for every `k : ZMod p`, the number of even edge subsets `K ⊆ E` in
which every vertex `v ∈ V` has degree `k (mod p)` equals the number of odd such edge subsets
modulo `p`. -/
theorem theorem9_graph_edge_degree_parity {p : ℕ} [Fact p.Prime] {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (hdeg : Fintype.card V * (p - 1) < Fintype.card G.edgeSet) (k : ZMod p) :
    ((Finset.univ.filter fun K : Finset G.edgeSet ↦
        Even K.card ∧ ∀ v : V, (subgraphEdgeDegree G K v : ZMod p) = k).card : ZMod p) =
    ((Finset.univ.filter fun K : Finset G.edgeSet ↦
        Odd K.card ∧ ∀ v : V, (subgraphEdgeDegree G K v : ZMod p) = k).card : ZMod p) := by
  classical
  have hdeg' : (p - 1) * ∑ v : V, (edgeDegreePoly G k v).totalDegree < Fintype.card G.edgeSet := by
    calc
      (p - 1) * ∑ v : V, (edgeDegreePoly G k v).totalDegree
        ≤ (p - 1) * ∑ _v : V, 1 :=
          Nat.mul_le_mul_left (p - 1)
            (Finset.sum_le_sum fun v _ ↦ totalDegree_edgeDegreePoly_le G k v)
      _ = Fintype.card V * (p - 1) := by
          simp [Nat.mul_comm]
      _ < Fintype.card G.edgeSet := hdeg
  have hpar := parity_eq_of_finset_totalDegree_lt (edgeDegreePoly G k) hdeg'
  have hcongr : ∀ P_par : ℕ → Prop, [DecidablePred P_par] →
      (Finset.univ.filter fun K : Finset G.edgeSet ↦
        P_par K.card ∧ ∀ v : V, (subgraphEdgeDegree G K v : ZMod p) = k) =
      (Finset.univ.filter fun K : Finset G.edgeSet ↦
        P_par K.card ∧ ∀ v : V,
          MvPolynomial.eval (indicatorVec (ZMod p) K) (edgeDegreePoly G k v) = 0) := by
    intro P_par _
    ext K
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_edgeDegreePoly, sub_eq_zero]
  rw [hcongr Even, hcongr Odd]
  exact hpar

/-- Variant of `theorem9_graph_edge_degree_parity` expressed directly in terms of the vertex
degrees of `SimpleGraph.fromEdgeSet (K.image Subtype.val)`. -/
theorem theorem9_graph_edge_degree_parity_fromEdgeSet {p : ℕ} [Fact p.Prime] {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (hdeg : Fintype.card V * (p - 1) < Fintype.card G.edgeSet) (k : ZMod p) :
    ((Finset.univ.filter fun K : Finset G.edgeSet ↦
        Even K.card ∧
          ∀ v : V, ((SimpleGraph.fromEdgeSet (K.image Subtype.val)).degree v : ZMod p) = k).card :
      ZMod p) =
    ((Finset.univ.filter fun K : Finset G.edgeSet ↦
        Odd K.card ∧
          ∀ v : V, ((SimpleGraph.fromEdgeSet (K.image Subtype.val)).degree v : ZMod p) = k).card :
      ZMod p) := by
  have hcongr : ∀ P_par : ℕ → Prop, [DecidablePred P_par] →
      (Finset.univ.filter fun K : Finset G.edgeSet ↦
        P_par K.card ∧
          ∀ v : V, ((SimpleGraph.fromEdgeSet (K.image Subtype.val)).degree v : ZMod p) = k) =
      (Finset.univ.filter fun K : Finset G.edgeSet ↦
        P_par K.card ∧ ∀ v : V, (subgraphEdgeDegree G K v : ZMod p) = k) := by
    intro P_par _
    ext K
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      subgraphEdgeDegree_eq_degree_fromEdgeSet]
  rw [hcongr Even, hcongr Odd]
  exact theorem9_graph_edge_degree_parity G hdeg k

/-! ### Vertex-subset degree parity and equality-case sharpness -/

/-- The quadratic polynomial `x_u ∑_{v ∈ N_G(u)} x_v - k` over `ZMod p` whose common roots on
indicator vectors of `S ⊆ V` (when `k ≠ 0`) characterize `u ∈ S` and `|N_G(u) ∩ S| ≡ k (mod p)`. -/
noncomputable def vertexSubsetDegreePoly {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ} (k : ZMod p) (u : V) :
    MvPolynomial V (ZMod p) :=
  MvPolynomial.X u * (∑ v ∈ G.neighborFinset u, MvPolynomial.X v) - MvPolynomial.C k

/-- Definitional unfolding of `vertexSubsetDegreePoly`. -/
lemma vertexSubsetDegreePoly_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ} (k : ZMod p) (u : V) :
    vertexSubsetDegreePoly G k u =
      MvPolynomial.X u * (∑ v ∈ G.neighborFinset u, MvPolynomial.X v) - MvPolynomial.C k :=
  rfl

/-- Evaluating `vertexSubsetDegreePoly G k u` on the indicator vector of `S : Finset V`. -/
@[simp]
lemma eval_vertexSubsetDegreePoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ} (S : Finset V) (k : ZMod p) (u : V) :
    MvPolynomial.eval (indicatorVec (ZMod p) S) (vertexSubsetDegreePoly G k u) =
      (if u ∈ S then ((G.neighborFinset u ∩ S).card : ZMod p) else 0) - k := by
  rw [vertexSubsetDegreePoly_def, map_sub, map_mul, MvPolynomial.eval_X, map_sum,
    MvPolynomial.eval_C, indicatorVec_apply]
  congr 1
  have hsum : (∑ v ∈ G.neighborFinset u,
      MvPolynomial.eval (indicatorVec (ZMod p) S) (MvPolynomial.X v : MvPolynomial V (ZMod p))) =
      ((G.neighborFinset u ∩ S).card : ZMod p) := by
    have h1 : (∑ v ∈ G.neighborFinset u,
        MvPolynomial.eval (indicatorVec (ZMod p) S) (MvPolynomial.X v : MvPolynomial V (ZMod p))) =
        ∑ v ∈ G.neighborFinset u, if v ∈ S then (1 : ZMod p) else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [indicatorVec_apply]
    rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  rw [hsum]
  split_ifs <;> ring

/-- `vertexSubsetDegreePoly G k u` has total degree at most `2`. -/
lemma totalDegree_vertexSubsetDegreePoly_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ} (k : ZMod p) (u : V) :
    (vertexSubsetDegreePoly G k u).totalDegree ≤ 2 := by
  rw [vertexSubsetDegreePoly_def]
  refine le_trans (totalDegree_sub_C_le _ k) ?_
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  have h1 : (MvPolynomial.X u : MvPolynomial V (ZMod p)).totalDegree ≤ 1 := totalDegree_X_le_one u
  have h2 : (∑ v ∈ G.neighborFinset u, (MvPolynomial.X v : MvPolynomial V (ZMod p))).totalDegree ≤
      1 := MvPolynomial.totalDegree_finsetSum_le fun v _ ↦ totalDegree_X_le_one v
  omega

/-- **Vertex-Subset Degree Parity**: given a finite graph `G = (V, E)`, a prime `p`, a subset
`U ⊆ V`, and `k : ZMod p` with `k ≠ 0` and `2(p - 1)|U| < |V|`, the number of even subsets
`S ⊆ V` containing `U` such that `|N_G(u) ∩ S| ≡ k (mod p)` for all `u ∈ U` equals the number
of odd such subsets modulo `p`. -/
theorem vertex_subset_degree_parity {p : ℕ} [Fact p.Prime] {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : ZMod p)
    (hk : k ≠ 0) (hdeg : 2 * (p - 1) * U.card < Fintype.card V) :
    ((Finset.univ.filter fun S : Finset V ↦
        Even S.card ∧ U ⊆ S ∧ ∀ u ∈ U, ((G.neighborFinset u ∩ S).card : ZMod p) = k).card :
      ZMod p) =
    ((Finset.univ.filter fun S : Finset V ↦
        Odd S.card ∧ U ⊆ S ∧ ∀ u ∈ U, ((G.neighborFinset u ∩ S).card : ZMod p) = k).card :
      ZMod p) := by
  let f : U → MvPolynomial V (ZMod p) := fun u ↦ vertexSubsetDegreePoly G k u.1
  have hdeg' : (p - 1) * ∑ u : U, (f u).totalDegree < Fintype.card V := by
    calc
      (p - 1) * ∑ u : U, (f u).totalDegree
        ≤ (p - 1) * ∑ _u : U, 2 :=
          Nat.mul_le_mul_left (p - 1)
            (Finset.sum_le_sum fun u _ ↦ totalDegree_vertexSubsetDegreePoly_le G k u.1)
      _ = 2 * (p - 1) * U.card := by
          have hcardU : Fintype.card U = U.card := Fintype.card_coe U
          rw [Finset.sum_const, Finset.card_univ, hcardU, smul_eq_mul,
            Nat.mul_comm U.card 2, ← Nat.mul_assoc, Nat.mul_comm (p - 1) 2]
      _ < Fintype.card V := hdeg
  have hpar := parity_eq_of_finset_totalDegree_lt f hdeg'
  have hcongr : ∀ P_par : ℕ → Prop, [DecidablePred P_par] →
      (Finset.univ.filter fun S : Finset V ↦
        P_par S.card ∧ U ⊆ S ∧ ∀ u ∈ U, ((G.neighborFinset u ∩ S).card : ZMod p) = k) =
      (Finset.univ.filter fun S : Finset V ↦
        P_par S.card ∧ ∀ u : U, MvPolynomial.eval (indicatorVec (ZMod p) S) (f u) = 0) := by
    intro P_par _
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff, Subtype.forall,
      f, eval_vertexSubsetDegreePoly]
    intro _
    constructor
    · rintro ⟨hUS, hdeg_u⟩ u hu
      rw [ite_eq_left (hUS hu), sub_eq_zero]
      exact hdeg_u u hu
    · intro hall
      refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
      · by_contra huS
        have h0 := hall u hu
        rw [ite_eq_right huS, zero_sub, neg_eq_zero] at h0
        exact hk h0
      · have h0 := hall u hu
        rwa [ite_eq_left (by
          by_contra huS
          have h0' := hall u hu
          rw [ite_eq_right huS, zero_sub, neg_eq_zero] at h0'
          exact hk h0'), sub_eq_zero] at h0
  rw [hcongr Even, hcongr Odd]
  exact hpar

/-- Sharpness witness for the vertex-subset equality case at `p = 2, |V| > 2`: on `V = Fin 4`
with `U = {0, 1}`, `k = (1 : ZMod 2)`, and `G = K_2 ⊔ K_2` (edges `0 ~ 2` and `1 ~ 3`), we have
`|V| = 2(p - 1)|U|` and `|V| > 2`, yet `S = Finset.univ` is the unique valid subset (size `4`,
even), so the even count is `1` and the odd count is `0` (`1 ≠ 0` in `ZMod 2`). -/
theorem vertex_subset_equality_sharpness_zmod_two :
    let U : Finset (Fin 4) := {0, 1}
    let G : SimpleGraph (Fin 4) :=
      { Adj := fun u v ↦ u.1 % 2 = v.1 % 2 ∧ u ≠ v
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.2 rfl⟩ }
    let evenCount := (Finset.univ.filter fun S : Finset (Fin 4) ↦
      Even S.card ∧ U ⊆ S ∧ ∀ u ∈ U, ((G.neighborFinset u ∩ S).card : ZMod 2) = 1).card
    let oddCount := (Finset.univ.filter fun S : Finset (Fin 4) ↦
      Odd S.card ∧ U ⊆ S ∧ ∀ u ∈ U, ((G.neighborFinset u ∩ S).card : ZMod 2) = 1).card
    Fintype.card (Fin 4) = 2 * (2 - 1) * U.card ∧
      2 < Fintype.card (Fin 4) ∧
      evenCount = 1 ∧
      oddCount = 0 ∧
      (evenCount : ZMod 2) ≠ (oddCount : ZMod 2) := by
  dsimp only
  let U : Finset (Fin 4) := {0, 1}
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦ u.1 % 2 = v.1 % 2 ∧ u ≠ v
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.2 rfl⟩ }
  have hU_card : U.card = 2 := by
    rw [Finset.card_pair]
    decide
  have hN0 : G.neighborFinset 0 = {2} := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    fin_cases x <;> decide
  have hN1 : G.neighborFinset 1 = {3} := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    fin_cases x <;> decide
  have hchar : ∀ S : Finset (Fin 4),
      (U ⊆ S ∧ ∀ u ∈ U, ((G.neighborFinset u ∩ S).card : ZMod 2) = 1) ↔ S = Finset.univ := by
    intro S
    constructor
    · rintro ⟨hUS, hdeg⟩
      have h0 : (0 : Fin 4) ∈ S := hUS (by simp [U])
      have h1 : (1 : Fin 4) ∈ S := hUS (by simp [U])
      have h2 : (2 : Fin 4) ∈ S := by
        by_contra h2
        have h := hdeg 0 (by simp [U])
        have hinter : G.neighborFinset 0 ∩ S = ∅ := by
          rw [hN0]
          ext x
          simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
            not_and]
          rintro rfl
          exact h2
        rw [hinter] at h
        simp at h
      have h3 : (3 : Fin 4) ∈ S := by
        by_contra h3
        have h := hdeg 1 (by simp [U])
        have hinter : G.neighborFinset 1 ∩ S = ∅ := by
          rw [hN1]
          ext x
          simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
            not_and]
          rintro rfl
          exact h3
        rw [hinter] at h
        simp at h
      ext x
      simp only [Finset.mem_univ, iff_true]
      fin_cases x <;> assumption
    · rintro rfl
      refine ⟨Finset.subset_univ U, fun u hu ↦ ?_⟩
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · rw [hN0, Finset.inter_univ, Finset.card_singleton]
        rfl
      · rw [hN1, Finset.inter_univ, Finset.card_singleton]
        rfl
  have hev_filt : (Finset.univ.filter fun S : Finset (Fin 4) ↦
      Even S.card ∧ U ⊆ S ∧ ∀ u ∈ U, ((G.neighborFinset u ∩ S).card : ZMod 2) = 1) =
      {Finset.univ} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hchar, Finset.mem_singleton]
    constructor
    · exact fun h ↦ h.2
    · rintro rfl
      exact ⟨by decide, rfl⟩
  have hodd_filt : (Finset.univ.filter fun S : Finset (Fin 4) ↦
      Odd S.card ∧ U ⊆ S ∧ ∀ u ∈ U, ((G.neighborFinset u ∩ S).card : ZMod 2) = 1) = ∅ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hchar, Finset.notMem_empty,
      iff_false, not_and]
    rintro hodd rfl
    revert hodd
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin, hU_card]
  · simp
  · rw [hev_filt, Finset.card_singleton]
  · rw [hodd_filt, Finset.card_empty]
  · rw [hev_filt, hodd_filt, Finset.card_singleton, Finset.card_empty]
    simp

/-! ### Proposition 6.2, minor generalization, extra subsets, and Footnote 7 counterexample -/

/-- Number of `d`-cliques in `G` that contain `I`. -/
def commonCliqueCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (I : Finset V) : ℕ :=
  ((G.cliqueFinset d).filter fun C ↦ I ⊆ C).card

/-- Definitional unfolding of `commonCliqueCount`. -/
lemma commonCliqueCount_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (I : Finset V) :
    commonCliqueCount G d I = ((G.cliqueFinset d).filter fun C ↦ I ⊆ C).card :=
  rfl

/-- Number of `d`-cliques in `G` that have nonempty intersection with `U`. -/
def intersectingCliqueCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (U : Finset V) : ℕ :=
  ((G.cliqueFinset d).filter fun C ↦ (C ∩ U).Nonempty).card

/-- Definitional unfolding of `intersectingCliqueCount`. -/
lemma intersectingCliqueCount_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (U : Finset V) :
    intersectingCliqueCount G d U = ((G.cliqueFinset d).filter fun C ↦ (C ∩ U).Nonempty).card :=
  rfl

/-- No `d`-clique intersects the empty vertex subset `∅`. -/
@[simp]
lemma intersectingCliqueCount_empty {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    intersectingCliqueCount G d ∅ = 0 := by
  simp [intersectingCliqueCount_def]

/-- Inclusion-exclusion polynomial
`∑_{∅ ≠ I ⊆ V} (-1)^{|I|+1} K(I) ∏_{i ∈ I} x_i` over `ZMod p` counting `d`-cliques of `G`
intersecting a subset `U ⊆ V`. -/
noncomputable def cliqueInclusionExclusionPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d p : ℕ) : MvPolynomial V (ZMod p) :=
  ∑ I ∈ Finset.univ.filter (fun I : Finset V ↦ I.Nonempty),
    MvPolynomial.C ((-1 : ZMod p) ^ (I.card + 1) * (commonCliqueCount G d I : ZMod p)) *
      ∏ i ∈ I, MvPolynomial.X i

/-- Definitional unfolding of `cliqueInclusionExclusionPoly`. -/
lemma cliqueInclusionExclusionPoly_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d p : ℕ) :
    cliqueInclusionExclusionPoly G d p =
      ∑ I ∈ Finset.univ.filter (fun I : Finset V ↦ I.Nonempty),
        MvPolynomial.C ((-1 : ZMod p) ^ (I.card + 1) * (commonCliqueCount G d I : ZMod p)) *
          ∏ i ∈ I, MvPolynomial.X i :=
  rfl

private lemma eval_prod_X_indicatorVec {V : Type*} [DecidableEq V] (R : Type*) [CommRing R]
    (U I : Finset V) :
    MvPolynomial.eval (indicatorVec R U) (∏ i ∈ I, (MvPolynomial.X i : MvPolynomial V R)) =
      if I ⊆ U then 1 else 0 := by
  rw [map_prod]
  split_ifs with hIU
  · refine Finset.prod_eq_one fun i hi ↦ ?_
    simp [indicatorVec_apply, hIU hi]
  · rw [Finset.not_subset] at hIU
    obtain ⟨i, hiI, hiU⟩ := hIU
    refine Finset.prod_eq_zero hiI ?_
    simp [indicatorVec_apply, hiU]

private lemma sum_powerset_nonempty_neg_one_pow {α R : Type*} [CommRing R] (s : Finset α) :
    (∑ t ∈ s.powerset.filter Finset.Nonempty, (-1 : R) ^ (t.card + 1)) =
      if s.Nonempty then 1 else 0 := by
  classical
  split_ifs with hs
  · have hprod : (∑ t ∈ s.powerset, (-1 : R) ^ t.card) = 0 := by
      have h := Finset.prod_sub (fun _ : α ↦ (1 : R)) (fun _ : α ↦ (1 : R)) s
      simp only [Finset.prod_const_one, mul_one] at h
      obtain ⟨a, ha⟩ := hs
      rw [Finset.prod_eq_zero ha (sub_self (1 : R))] at h
      exact h.symm
    have hsplit := Finset.sum_filter_add_sum_filter_not s.powerset Finset.Nonempty
      (fun t : Finset α ↦ (-1 : R) ^ t.card)
    have hemp : s.powerset.filter (fun t : Finset α ↦ ¬ t.Nonempty) = {∅} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨Finset.empty_subset s, rfl⟩⟩
    rw [hemp, Finset.sum_singleton, Finset.card_empty, pow_zero, hprod] at hsplit
    have hneg : (∑ t ∈ s.powerset.filter Finset.Nonempty, (-1 : R) ^ t.card) = -1 :=
      eq_neg_of_add_eq_zero_left hsplit
    have hpow : (∑ t ∈ s.powerset.filter Finset.Nonempty, (-1 : R) ^ (t.card + 1)) =
        -(∑ t ∈ s.powerset.filter Finset.Nonempty, (-1 : R) ^ t.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [pow_succ]
      ring
    rw [hpow, hneg, neg_neg]
  · have hemp : s.powerset.filter Finset.Nonempty = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false, not_and]
      intro hts ht
      exact hs (ht.mono hts)
    rw [hemp, Finset.sum_empty]

/-- By Inclusion-Exclusion, evaluating `cliqueInclusionExclusionPoly G d p` on the indicator
vector of `U : Finset V` gives `(intersectingCliqueCount G d U : ZMod p)`. -/
@[simp]
lemma eval_cliqueInclusionExclusionPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d p : ℕ) (U : Finset V) :
    MvPolynomial.eval (indicatorVec (ZMod p) U) (cliqueInclusionExclusionPoly G d p) =
      (intersectingCliqueCount G d U : ZMod p) := by
  rw [cliqueInclusionExclusionPoly_def, map_sum, intersectingCliqueCount_def]
  have h1 :
      (∑ I ∈ Finset.univ.filter (fun I : Finset V ↦ I.Nonempty),
        MvPolynomial.eval (indicatorVec (ZMod p) U)
          (MvPolynomial.C ((-1 : ZMod p) ^ (I.card + 1) * (commonCliqueCount G d I : ZMod p)) *
            ∏ i ∈ I, MvPolynomial.X i)) =
      ∑ I ∈ Finset.univ.filter (fun I : Finset V ↦ I.Nonempty),
        if I ⊆ U then (-1 : ZMod p) ^ (I.card + 1) * (commonCliqueCount G d I : ZMod p) else 0 := by
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    simp only [map_mul, MvPolynomial.eval_C, eval_prod_X_indicatorVec]
    split_ifs <;> ring
  rw [h1, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter (fun I : Finset V ↦ I.Nonempty)).filter (fun I ↦ I ⊆ U) =
      U.powerset.filter Finset.Nonempty := by
    ext I
    simp [and_comm]
  rw [hfilt]
  have h2 :
      (∑ I ∈ U.powerset.filter Finset.Nonempty,
        (-1 : ZMod p) ^ (I.card + 1) * (commonCliqueCount G d I : ZMod p)) =
      ∑ I ∈ U.powerset.filter Finset.Nonempty,
        ∑ C ∈ G.cliqueFinset d, if I ⊆ C then (-1 : ZMod p) ^ (I.card + 1) else 0 := by
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [commonCliqueCount_def]
    have hcard : (((G.cliqueFinset d).filter fun C ↦ I ⊆ C).card : ZMod p) =
        ∑ C ∈ G.cliqueFinset d, if I ⊆ C then (1 : ZMod p) else 0 := by
      rw [← Finset.sum_filter]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hcard, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    split_ifs <;> ring
  rw [h2, Finset.sum_comm]
  have h3 :
      (∑ C ∈ G.cliqueFinset d,
        ∑ I ∈ U.powerset.filter Finset.Nonempty,
          if I ⊆ C then (-1 : ZMod p) ^ (I.card + 1) else 0) =
      ∑ C ∈ G.cliqueFinset d, if (C ∩ U).Nonempty then (1 : ZMod p) else 0 := by
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [← Finset.sum_filter]
    have hfiltC : (U.powerset.filter Finset.Nonempty).filter (fun I ↦ I ⊆ C) =
        (C ∩ U).powerset.filter Finset.Nonempty := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
      tauto
    rw [hfiltC, sum_powerset_nonempty_neg_one_pow]
  rw [h3, ← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Every term in `cliqueInclusionExclusionPoly G d p` with `|I| > d` has coefficient `0`
(`commonCliqueCount G d I = 0`), so the polynomial has total degree at most `d`. -/
lemma totalDegree_cliqueInclusionExclusionPoly_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d p : ℕ) :
    (cliqueInclusionExclusionPoly G d p).totalDegree ≤ d := by
  rw [cliqueInclusionExclusionPoly_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun I _ ↦ ?_
  by_cases hI : I.card ≤ d
  · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine le_trans (MvPolynomial.totalDegree_finsetProd I _) ?_
    calc
      ∑ i ∈ I, (MvPolynomial.X i : MvPolynomial V (ZMod p)).totalDegree
        ≤ ∑ _i ∈ I, 1 := Finset.sum_le_sum fun i _ ↦ totalDegree_X_le_one i
      _ = I.card := by simp
      _ ≤ d := hI
  · have hzero : commonCliqueCount G d I = 0 := by
      rw [commonCliqueCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro C hC hIC
      have hCd : C.card = d := (SimpleGraph.mem_cliqueFinset_iff.mp hC).2
      have hle : I.card ≤ C.card := Finset.card_le_card hIC
      omega
    simp [hzero]

/-- **Generalized Proposition 6.2**: for a prime `p`, a finite graph `G = (V, E)`, and `d : ℕ`
with `d * (p - 1) < |V|`, and for every `k : ZMod p`, the number of even subsets `U ⊆ V` whose
intersecting `d`-clique count is `k (mod p)` equals the number of odd such subsets modulo `p`. -/
theorem proposition_6_2_generalized {p : ℕ} [Fact p.Prime] {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hdeg : d * (p - 1) < Fintype.card V) (k : ZMod p) :
    ((Finset.univ.filter fun U : Finset V ↦
        Even U.card ∧ (intersectingCliqueCount G d U : ZMod p) = k).card : ZMod p) =
      ((Finset.univ.filter fun U : Finset V ↦
        Odd U.card ∧ (intersectingCliqueCount G d U : ZMod p) = k).card : ZMod p) := by
  let f : Unit → MvPolynomial V (ZMod p) :=
    fun _ ↦ cliqueInclusionExclusionPoly G d p - MvPolynomial.C k
  have hdeg' : (p - 1) * ∑ i : Unit, (f i).totalDegree < Fintype.card V := by
    calc
      (p - 1) * ∑ i : Unit, (f i).totalDegree
        = (p - 1) * (cliqueInclusionExclusionPoly G d p - MvPolynomial.C k).totalDegree := by
          simp [f]
      _ ≤ (p - 1) * (cliqueInclusionExclusionPoly G d p).totalDegree :=
          Nat.mul_le_mul_left (p - 1) (totalDegree_sub_C_le _ k)
      _ ≤ (p - 1) * d :=
          Nat.mul_le_mul_left (p - 1) (totalDegree_cliqueInclusionExclusionPoly_le G d p)
      _ = d * (p - 1) := Nat.mul_comm _ _
      _ < Fintype.card V := hdeg
  have hpar := parity_eq_of_finset_totalDegree_lt f hdeg'
  have hcongr : ∀ P_par : ℕ → Prop, [DecidablePred P_par] →
      (Finset.univ.filter fun U : Finset V ↦
        P_par U.card ∧ (intersectingCliqueCount G d U : ZMod p) = k) =
      (Finset.univ.filter fun U : Finset V ↦
        P_par U.card ∧ ∀ i : Unit, MvPolynomial.eval (indicatorVec (ZMod p) U) (f i) = 0) := by
    intro P_par _
    ext U
    simp [f, sub_eq_zero]
  rw [hcongr Even, hcongr Odd]
  exact hpar

/-- **Proposition 6.2 (Alon)**: for a prime `p`, a finite graph `G = (V, E)`, and `d : ℕ` with
`d * (p - 1) < |V|`, there exists a nonempty subset `U ⊆ V` such that `p` divides the number of
`d`-cliques of `G` intersecting `U`. -/
theorem proposition_6_2 {p : ℕ} [Fact p.Prime] {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hdeg : d * (p - 1) < Fintype.card V) :
    ∃ U : Finset V, U.Nonempty ∧ p ∣ intersectingCliqueCount G d U := by
  by_contra hnone
  push Not at hnone
  have hpar := proposition_6_2_generalized G d hdeg 0
  have hev : (Finset.univ.filter fun U : Finset V ↦
      Even U.card ∧ (intersectingCliqueCount G d U : ZMod p) = 0) = {∅} := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.natCast_eq_zero_iff,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, hdvd⟩
      by_contra hU
      exact hnone U (Finset.nonempty_iff_ne_empty.mpr hU) hdvd
    · rintro rfl
      exact ⟨by simp, by simp⟩
  have hodd : (Finset.univ.filter fun U : Finset V ↦
      Odd U.card ∧ (intersectingCliqueCount G d U : ZMod p) = 0) = ∅ := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.natCast_eq_zero_iff,
      Finset.notMem_empty, iff_false, not_and]
    rintro hU_odd hdvd
    have hne : U.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hU_odd
    exact hnone U hne hdvd
  rw [hev, hodd, Finset.card_singleton, Finset.card_empty] at hpar
  simp at hpar

/-- Extra-subset lower bounds for `k = 0`: given a nonempty even subset `U₀ ⊆ V` whose
intersecting `d`-clique count is divisible by `p` (with `d * (p - 1) < |V|`), there are at
least `3` subsets (at least `1` more beyond `∅` and `U₀`) whenever `2 < p`, and at least `4`
subsets (at least `2` more beyond `∅` and `U₀`) whenever `3 < p`. -/
theorem proposition_6_2_extra_subsets {p : ℕ} [Fact p.Prime] {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hp : 2 < p)
    (hdeg : d * (p - 1) < Fintype.card V) (U₀ : Finset V) (hU₀_ne : U₀.Nonempty)
    (hU₀_even : Even U₀.card) (hU₀_dvd : p ∣ intersectingCliqueCount G d U₀) :
    3 ≤ (Finset.univ.filter fun U : Finset V ↦ p ∣ intersectingCliqueCount G d U).card ∧
      (3 < p →
        4 ≤ (Finset.univ.filter fun U : Finset V ↦ p ∣ intersectingCliqueCount G d U).card) := by
  let S : Finset (Finset V) :=
    Finset.univ.filter fun U : Finset V ↦ p ∣ intersectingCliqueCount G d U
  change 3 ≤ S.card ∧ (3 < p → 4 ≤ S.card)
  let E : Finset (Finset V) := S.filter fun U ↦ Even U.card
  let O : Finset (Finset V) := S.filter fun U ↦ ¬ Even U.card
  have hScard : S.card = E.card + O.card := by
    have hsum := Finset.sum_filter_add_sum_filter_not S (fun U ↦ Even U.card) (fun _ ↦ 1)
    simpa [E, O] using hsum.symm
  have hE_ge : 2 ≤ E.card := by
    have hsub : ({∅, U₀} : Finset (Finset V)) ⊆ E := by
      intro U hU
      simp only [Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl
      · simp [E, S]
      · simp [E, S, hU₀_even, hU₀_dvd]
    have hpair : ({∅, U₀} : Finset (Finset V)).card = 2 :=
      Finset.card_pair (Finset.nonempty_iff_ne_empty.mp hU₀_ne).symm
    exact hpair ▸ Finset.card_le_card hsub
  have hE_eq : E = Finset.univ.filter fun U : Finset V ↦
      Even U.card ∧ (intersectingCliqueCount G d U : ZMod p) = 0 := by
    ext U
    simp only [E, S, Finset.mem_filter, Finset.mem_univ, true_and, ZMod.natCast_eq_zero_iff]
    tauto
  have hO_eq : O = Finset.univ.filter fun U : Finset V ↦
      Odd U.card ∧ (intersectingCliqueCount G d U : ZMod p) = 0 := by
    ext U
    simp only [O, S, Finset.mem_filter, Finset.mem_univ, true_and, ZMod.natCast_eq_zero_iff,
      Nat.not_even_iff_odd]
    tauto
  have hpar : (E.card : ZMod p) = (O.card : ZMod p) := by
    rw [hE_eq, hO_eq]
    exact proposition_6_2_generalized G d hdeg 0
  have hfour : 4 ≤ S.card → 3 ≤ S.card ∧ (3 < p → 4 ≤ S.card) :=
    fun h ↦ ⟨by omega, fun _ ↦ h⟩
  rcases Nat.lt_trichotomy O.card 1 with hO0 | hO1 | hO2
  · have hO_zero : O.card = 0 := by omega
    rw [hO_zero, Nat.cast_zero, ZMod.natCast_eq_zero_iff] at hpar
    have hp_le : p ≤ E.card := Nat.le_of_dvd (by omega) hpar
    refine ⟨?_, fun hp3 ↦ ?_⟩ <;> omega
  · rw [hO1, Nat.cast_one] at hpar
    have hsub_cast : ((E.card - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one, hpar, sub_self]
    have hp_dvd : p ∣ E.card - 1 := (ZMod.natCast_eq_zero_iff _ _).mp hsub_cast
    have hp_le : p ≤ E.card - 1 := Nat.le_of_dvd (by omega) hp_dvd
    exact hfour (by omega)
  · exact hfour (by omega)

/-- Boundary counterexample at `p = 2` for the extra-subset remark: for `p = 2`, `d = 1`,
`V = Fin 2`, and `G = ⊥`, `U₀ = Finset.univ` is nonempty and even with
`2 ∣ intersectingCliqueCount G 1 U₀`, yet only `2` subsets (`∅` and `Finset.univ`) satisfy
the divisibility condition. -/
theorem prop62_extra_subsets_p_two_counterexample :
    let U₀ : Finset (Fin 2) := Finset.univ
    1 * (2 - 1) < Fintype.card (Fin 2) ∧
      U₀.Nonempty ∧
      Even U₀.card ∧
      2 ∣ intersectingCliqueCount (⊥ : SimpleGraph (Fin 2)) 1 U₀ ∧
      (Finset.univ.filter fun U : Finset (Fin 2) ↦
        2 ∣ intersectingCliqueCount (⊥ : SimpleGraph (Fin 2)) 1 U).card = 2 := by
  dsimp only
  have hcount : ∀ U : Finset (Fin 2),
      intersectingCliqueCount (⊥ : SimpleGraph (Fin 2)) 1 U = U.card := by
    intro U
    rw [intersectingCliqueCount_def]
    refine Finset.card_bij
      (fun (C : Finset (Fin 2))
        (hC : C ∈ ((⊥ : SimpleGraph (Fin 2)).cliqueFinset 1).filter fun C ↦ (C ∩ U).Nonempty) ↦
        (Finset.mem_filter.mp hC).2.choose) ?_ ?_ ?_
    · intro C hC
      exact (Finset.mem_inter.mp (Finset.mem_filter.mp hC).2.choose_spec).2
    · intro C₁ hC₁ C₂ hC₂ h
      have h1_card : C₁.card = 1 :=
        (SimpleGraph.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp hC₁).1).2
      have h2_card : C₂.card = 1 :=
        (SimpleGraph.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp hC₂).1).2
      obtain ⟨x₁, rfl⟩ := Finset.card_eq_one.mp h1_card
      obtain ⟨x₂, rfl⟩ := Finset.card_eq_one.mp h2_card
      have hx₁ : (Finset.mem_filter.mp hC₁).2.choose = x₁ :=
        Finset.mem_singleton.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hC₁).2.choose_spec).1
      have hx₂ : (Finset.mem_filter.mp hC₂).2.choose = x₂ :=
        Finset.mem_singleton.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hC₂).2.choose_spec).1
      rw [← hx₁, ← hx₂, h]
    · intro u hu
      have hmem : ({u} : Finset (Fin 2)) ∈ (⊥ : SimpleGraph (Fin 2)).cliqueFinset 1 := by
        rw [SimpleGraph.mem_cliqueFinset_iff]
        exact SimpleGraph.isNClique_singleton.mpr rfl
      have hinter : (({u} : Finset (Fin 2)) ∩ U).Nonempty :=
        ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self u, hu⟩⟩
      refine ⟨{u}, Finset.mem_filter.mpr ⟨hmem, hinter⟩, ?_⟩
      exact Finset.mem_singleton.mp (Finset.mem_inter.mp hinter.choose_spec).1
  have hfilt : (Finset.univ.filter fun U : Finset (Fin 2) ↦
      2 ∣ intersectingCliqueCount (⊥ : SimpleGraph (Fin 2)) 1 U) = {∅, Finset.univ} := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcount, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hdvd
      have hle : U.card ≤ 2 := by
        simpa using Finset.card_le_univ U
      rcases hdvd with ⟨k, hk⟩
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl
      · left
        exact Finset.card_eq_zero.mp hk
      · right
        exact Finset.eq_univ_of_card U (by simpa using hk)
    · rintro (rfl | rfl)
      · simp
      · decide
  refine ⟨by simp, Finset.univ_nonempty, by decide, ?_, ?_⟩
  · rw [hcount]
    decide
  · rw [hfilt, Finset.card_pair]
    decide

/-- **Erratum counterexample to Footnote 7 of Proposition 6.2**: on `V = Fin 4` with `p = 3`,
`d = 2`, and `G = K_2 ⊔ K_2` (disjoint edges `{0, 1}` and `{2, 3}`), we have
`|V| = 4 = 2 * (3 - 1) = d(p - 1)`, `|V| ≠ 2`, and `G ≠ ⊤`, yet every nonempty subset
`U ⊆ Fin 4` intersects either `1` or `2` edges of `G`, so
`¬ (3 ∣ intersectingCliqueCount G 2 U)`. -/
theorem erratum_prop62_footnote_counterexample :
    let G : SimpleGraph (Fin 4) :=
      { Adj := fun u v ↦ u.1 / 2 = v.1 / 2 ∧ u ≠ v
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.2 rfl⟩ }
    Fintype.card (Fin 4) = 2 * (3 - 1) ∧
      Fintype.card (Fin 4) ≠ 2 ∧
      G ≠ ⊤ ∧
      ∀ U : Finset (Fin 4), U.Nonempty → ¬ (3 ∣ intersectingCliqueCount G 2 U) := by
  dsimp only
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦ u.1 / 2 = v.1 / 2 ∧ u ≠ v
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.2 rfl⟩ }
  have hcliques : G.cliqueFinset 2 = {{0, 1}, {2, 3}} := by
    ext C
    simp only [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hclq, hcard⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      have hadj : G.Adj a b := hclq (by simp) (by simp) hab
      fin_cases a <;> fin_cases b
      all_goals
        try (exfalso; revert hadj; decide)
      · exact Or.inl rfl
      · left
        exact Finset.pair_comm 1 0
      · exact Or.inr rfl
      · right
        exact Finset.pair_comm 3 2
    · have hpair_clq : ∀ a b : Fin 4, G.Adj a b →
          G.IsClique ({a, b} : Finset (Fin 4)) ∧ ({a, b} : Finset (Fin 4)).card = 2 := by
        intro a b hab
        refine ⟨?_, Finset.card_pair hab.ne⟩
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hab
        · exact hab.symm
        · exact (hxy rfl).elim
      rintro (rfl | rfl)
      · exact hpair_clq 0 1 (by decide)
      · exact hpair_clq 2 3 (by decide)
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro htop
    have hadj : (⊤ : SimpleGraph (Fin 4)).Adj 0 2 := by decide
    rw [← htop] at hadj
    revert hadj
    decide
  · intro U hU hdvd
    rw [intersectingCliqueCount_def, hcliques] at hdvd
    let F := ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))).filter fun C ↦ (C ∩ U).Nonempty
    have hF_le : F.card ≤ 2 := by
      calc
        F.card ≤ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))).card :=
          Finset.card_filter_le _ _
        _ ≤ 2 := Finset.card_insert_le _ _
    obtain ⟨u, hu⟩ := hU
    have hF_pos : 1 ≤ F.card := by
      fin_cases u
      · have hmem : ({0, 1} : Finset (Fin 4)) ∈ F :=
          Finset.mem_filter.mpr ⟨by simp, ⟨0, Finset.mem_inter.mpr ⟨by simp, hu⟩⟩⟩
        exact Finset.card_pos.mpr ⟨_, hmem⟩
      · have hmem : ({0, 1} : Finset (Fin 4)) ∈ F :=
          Finset.mem_filter.mpr ⟨by simp, ⟨1, Finset.mem_inter.mpr ⟨by simp, hu⟩⟩⟩
        exact Finset.card_pos.mpr ⟨_, hmem⟩
      · have hmem : ({2, 3} : Finset (Fin 4)) ∈ F :=
          Finset.mem_filter.mpr ⟨by simp, ⟨2, Finset.mem_inter.mpr ⟨by simp, hu⟩⟩⟩
        exact Finset.card_pos.mpr ⟨_, hmem⟩
      · have hmem : ({2, 3} : Finset (Fin 4)) ∈ F :=
          Finset.mem_filter.mpr ⟨by simp, ⟨3, Finset.mem_inter.mpr ⟨by simp, hu⟩⟩⟩
        exact Finset.card_pos.mpr ⟨_, hmem⟩
    have h3_le : 3 ≤ F.card := Nat.le_of_dvd (by omega) hdvd
    omega

end Papers.arxiv_2408_03443
