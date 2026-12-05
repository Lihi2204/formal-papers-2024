module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sahar Diskin and Michael Krivelevich, "Components, large and small, are as they should be II:
supercritical percolation on regular graphs of constant degree", arXiv:2408.04599,
https://arxiv.org/abs/2408.04599 (IMRN, 2025, https://doi.org/10.1093/imrn/rnaf167). Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_04599/README.md. -/

public import PaperLib.Probability.Percolation.GraphPercolation
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Concentration.BoundedDifferences
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Probability.Percolation.ThinningSprinkling
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Supercritical Percolation on Constant-Degree Regular Graphs: Definitions and Auxiliary Lemmas

Foundational definitions, Galton--Watson branching parameters, and concentration inequalities for
supercritical bond percolation on constant-degree regular expander graphs with local edge sparsity.

## Main declarations

- **Graph edge counts, expansion, sparsity, and percolation clusters**:
  - `Papers.arxiv_2408_04599.inducedEdgeCount`, `cutEdgeCount`: induced and cut edge
    counts on finite vertex subsets.
  - `Papers.arxiv_2408_04599.HasGlobalEdgeExpansion`, `HasLocalEdgeSparsity`: global
    edge expansion `(P1)` and local edge sparsity `(P2)`.
  - `Papers.arxiv_2408_04599.bondClusterFinset`, `bondClusterCard`,
    `largeComponentVertices`: finite open bond cluster finsets, cardinalities, and large clusters.
- **Galton--Watson extinction and regular-tree survival probabilities**:
  - `Papers.arxiv_2408_04599.gwExtinctionIter`, `gwExtinctionProbReg`: extinction
    iterates and fixed point `q(d, p)`.
  - `Papers.arxiv_2408_04599.treeSurvivalIter`, `treeSurvivalProb`: root survival
    approximations and asymptotic probability `y(d, p)`.
- **Concentration inequalities**:
  - `Papers.arxiv_2408_04599.chernoff_binomial_abs_sub_le`: two-sided binomial
    Chernoff bound.
  - `Papers.arxiv_2408_04599.chernoff_bernoulliHom_card_le_exp`,
    `chernoff_bernoulliHom_fin_le_exp`: sharp one-sided Bernoulli lower-tail Chernoff bounds.
  - `Papers.arxiv_2408_04599.azuma_hoeffding_bernoulli`,
    `azuma_hoeffding_bondMeasure`: bounded-differences concentration on Boolean hypercubes and
    bond percolation spaces.

## Source correspondence

- `arXiv:2408.04599`, Equations `\label{eq: extinction}` and `\label{eq: survival}`:
  `gwExtinctionIter`, `gwExtinctionProbReg`, `existsUnique_gwExtinction_Ioo`,
  `gwExtinctionProbReg_eq_pow`, `treeSurvivalProb`, `treeSurvivalProb_eq_sum_choose`,
  `treeSurvivalProb_eq_quadratic`.
- `arXiv:2408.04599`, Theorem `\label{th: main}` assumptions `\label{p: global}`, and
  preliminaries: `inducedEdgeCount`, `cutEdgeCount`,
  `HasGlobalEdgeExpansion`, `HasLocalEdgeSparsity`, `bondClusterFinset`, `bondClusterCard`,
  `largeComponentVertices`.
- `arXiv:2408.04599`, Lemmas `\label{l:  chernoff}` and `\label{l: azuma}`:
  `chernoff_binomial_abs_sub_le`, `chernoff_bernoulliHom_card_le_exp`,
  `azuma_hoeffding_bernoulli`, `azuma_hoeffding_bondMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04599

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-! ### 1. Graph Edge Counts, Expansion/Sparsity, and Bond Cluster Finsets -/

section GraphEdgeCounts

variable {V : Type*} [Fintype V]

/-- Number of edges of `G` with both endpoints in `U`. -/
noncomputable def inducedEdgeCount (G : SimpleGraph V) (U : Finset V) : ℕ := by
  classical
  exact (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ U).card

/-- Definitional expansion of `inducedEdgeCount`. -/
theorem inducedEdgeCount_def (G : SimpleGraph V) [Fintype G.edgeSet] (U : Finset V)
    [DecidablePred fun e : Sym2 V ↦ ∀ x ∈ e, x ∈ U] :
    inducedEdgeCount G U = (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ U).card := by
  classical dsimp only [inducedEdgeCount]; congr 1; ext e; simp

/-- Characterization of `inducedEdgeCount` via set cardinality `Set.ncard`. -/
theorem inducedEdgeCount_eq_ncard (G : SimpleGraph V) (U : Finset V) :
    inducedEdgeCount G U = {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ U}.ncard := by
  classical rw [inducedEdgeCount_def, Set.ncard_eq_toFinset_card]; congr 1; ext e; simp

/-- The empty vertex set induces zero edges. -/
@[simp]
theorem inducedEdgeCount_empty (G : SimpleGraph V) : inducedEdgeCount G ∅ = 0 := by
  classical
  rw [inducedEdgeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ h
  induction e using Sym2.ind with
  | _ u v => exact Finset.notMem_empty u (h u (Sym2.mem_mk_left u v))

/-- `inducedEdgeCount` is monotone with respect to subset inclusion. -/
theorem inducedEdgeCount_mono (G : SimpleGraph V) {U W : Finset V} (hUW : U ⊆ W) :
    inducedEdgeCount G U ≤ inducedEdgeCount G W := by
  classical
  rw [inducedEdgeCount_def, inducedEdgeCount_def]
  exact Finset.card_le_card fun e he ↦ by
    simp only [Finset.mem_filter] at he ⊢
    exact ⟨he.1, fun x hx ↦ hUW (he.2 x hx)⟩

/-- The number of edges induced on `U` is at most the total number of edges of `G`. -/
theorem inducedEdgeCount_le_edgeFinset_card (G : SimpleGraph V) [Fintype G.edgeSet]
    (U : Finset V) :
    inducedEdgeCount G U ≤ G.edgeFinset.card := by
  classical rw [inducedEdgeCount_def]; exact Finset.card_filter_le _ _

/-- Number of cut edges of `G` with one endpoint in `U` and the other outside `U`. -/
noncomputable def cutEdgeCount (G : SimpleGraph V) (U : Finset V) : ℕ := by
  classical
  exact (G.edgeFinset.filter fun e ↦ (∃ x ∈ e, x ∈ U) ∧ (∃ y ∈ e, y ∉ U)).card

/-- Definitional expansion of `cutEdgeCount`. -/
theorem cutEdgeCount_def (G : SimpleGraph V) [Fintype G.edgeSet] (U : Finset V)
    [DecidablePred fun e : Sym2 V ↦ (∃ x ∈ e, x ∈ U) ∧ (∃ y ∈ e, y ∉ U)] :
    cutEdgeCount G U =
      (G.edgeFinset.filter fun e ↦ (∃ x ∈ e, x ∈ U) ∧ (∃ y ∈ e, y ∉ U)).card := by
  classical dsimp only [cutEdgeCount]; congr 1; ext e; simp

/-- Characterization of `cutEdgeCount` via set cardinality `Set.ncard`. -/
theorem cutEdgeCount_eq_ncard (G : SimpleGraph V) (U : Finset V) :
    cutEdgeCount G U = {e ∈ G.edgeSet | (∃ x ∈ e, x ∈ U) ∧ (∃ y ∈ e, y ∉ U)}.ncard := by
  classical rw [cutEdgeCount_def, Set.ncard_eq_toFinset_card]; congr 1; ext e; simp; tauto

/-- The empty vertex set has zero cut edges. -/
@[simp]
theorem cutEdgeCount_empty (G : SimpleGraph V) : cutEdgeCount G ∅ = 0 := by
  classical
  rw [cutEdgeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro e _ ⟨⟨x, _, hx⟩, _⟩; exact Finset.notMem_empty x hx

/-- The full vertex set `Finset.univ` has zero cut edges. -/
@[simp]
theorem cutEdgeCount_univ (G : SimpleGraph V) : cutEdgeCount G Finset.univ = 0 := by
  classical
  rw [cutEdgeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro e _ ⟨_, ⟨y, _, hy⟩⟩; exact hy (Finset.mem_univ y)

/-- Taking the complement of `U` preserves the cut edge count. -/
@[simp]
theorem cutEdgeCount_compl [DecidableEq V] (G : SimpleGraph V) (U : Finset V) :
    cutEdgeCount G Uᶜ = cutEdgeCount G U := by
  classical rw [cutEdgeCount_def, cutEdgeCount_def]; congr 1; ext e; simp [and_comm]

private lemma sym2_eq_mk_of_mem_of_ne {α : Type*} {e : Sym2 α} {x y : α} (hx : x ∈ e)
    (hy : y ∈ e) (hxy : x ≠ y) : s(x, y) = e := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
    · exact absurd rfl hxy
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hxy

private lemma ncard_adj_self_eq_two_mul_induced (G : SimpleGraph V) (U : Finset V) :
    {p : V × V | p.1 ∈ U ∧ p.2 ∈ U ∧ G.Adj p.1 p.2}.ncard = 2 * inducedEdgeCount G U := by
  classical
  let A : Finset (V × V) := (U ×ˢ U).filter fun p ↦ G.Adj p.1 p.2
  let E : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ U
  have hmaps : ∀ p ∈ A, s(p.1, p.2) ∈ E := by
    intro p hp
    simp only [A, Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hp.2, fun x hx ↦
      by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> tauto⟩
  have hcard2 : ∀ e ∈ E, (A.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
    intro e he
    obtain ⟨heG, heU⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp heG
      have hpair : (A.filter fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          Sym2.eq_iff, A, Finset.mem_product]
        refine ⟨fun ⟨_, h⟩ ↦ h, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨heU _ (Sym2.mem_mk_left _ _), heU _ (Sym2.mem_mk_right _ _)⟩, huv⟩,
            Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨⟨heU _ (Sym2.mem_mk_right _ _), heU _ (Sym2.mem_mk_left _ _)⟩, huv.symm⟩,
            Or.inr ⟨rfl, rfl⟩⟩
      rw [hpair, Finset.card_pair]
      exact fun heq ↦ G.ne_of_adj huv (congrArg Prod.fst heq)
  have hA : ({p : V × V | p.1 ∈ U ∧ p.2 ∈ U ∧ G.Adj p.1 p.2} : Set (V × V)) = ↑A := by
    ext ⟨a, b⟩; simp [A, and_assoc]
  rw [hA, Set.ncard_coe_finset, inducedEdgeCount_def,
    Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hcard2,
    Finset.sum_const, smul_eq_mul, mul_comm]

private lemma ncard_adj_compl_eq_cut (G : SimpleGraph V) (U : Finset V) :
    {p : V × V | p.1 ∈ U ∧ p.2 ∉ U ∧ G.Adj p.1 p.2}.ncard = cutEdgeCount G U := by
  classical
  let A : Finset (V × V) := (U ×ˢ Uᶜ).filter fun p ↦ G.Adj p.1 p.2
  have hA : ({p : V × V | p.1 ∈ U ∧ p.2 ∉ U ∧ G.Adj p.1 p.2} : Set (V × V)) = ↑A := by
    ext ⟨a, b⟩; simp [A, and_assoc]
  rw [hA, Set.ncard_coe_finset, cutEdgeCount_def]
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
    exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hp.2,
      ⟨p.1, Sym2.mem_mk_left _ _, hp.1.1⟩, ⟨p.2, Sym2.mem_mk_right _ _, hp.1.2⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact False.elim (hp₂.1.2 (h1 ▸ hp₁.1.1))
  · intro e he
    obtain ⟨heG, ⟨x, hxe, hxU⟩, ⟨y, hye, hyU⟩⟩ := Finset.mem_filter.mp he
    have he_eq : s(x, y) = e := sym2_eq_mk_of_mem_of_ne hxe hye (fun h ↦ hyU (h ▸ hxU))
    refine ⟨(x, y), ?_, he_eq⟩
    simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
    exact ⟨⟨hxU, hyU⟩, G.mem_edgeFinset.mp (he_eq.symm ▸ heG)⟩

/-- Sum of vertex degrees over `U` equals twice the induced edge count plus the cut edge count. -/
theorem sum_degrees_eq_two_mul_inducedEdgeCount_add_cutEdgeCount (G : SimpleGraph V)
    [G.LocallyFinite] (U : Finset V) :
    ∑ u ∈ U, G.degree u = 2 * inducedEdgeCount G U + cutEdgeCount G U := by
  classical
  have hdeg : ∀ u ∈ U, G.degree u =
      (U.filter fun v ↦ G.Adj u v).card + (Uᶜ.filter fun v ↦ G.Adj u v).card := by
    intro u _
    have hs1 : ({v : V | v ∈ U ∧ G.Adj u v} : Set V) = ↑(U.filter fun v ↦ G.Adj u v) := by
      ext v; simp
    have hs2 : ({v : V | v ∉ U ∧ G.Adj u v} : Set V) = ↑(Uᶜ.filter fun v ↦ G.Adj u v) := by
      ext v; simp
    have hunion : {v : V | v ∈ U ∧ G.Adj u v} ∪ {v : V | v ∉ U ∧ G.Adj u v} = G.neighborSet u := by
      ext v; simp [SimpleGraph.mem_neighborSet]; tauto
    have hdisj : Disjoint {v : V | v ∈ U ∧ G.Adj u v} {v : V | v ∉ U ∧ G.Adj u v} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1
    rw [← G.ncard_neighborSet, ← hunion,
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hs1, hs2,
      Set.ncard_coe_finset, Set.ncard_coe_finset]
  rw [Finset.sum_congr rfl hdeg, Finset.sum_add_distrib]
  have h1 : (∑ u ∈ U, (U.filter fun v ↦ G.Adj u v).card) =
      {p : V × V | p.1 ∈ U ∧ p.2 ∈ U ∧ G.Adj p.1 p.2}.ncard := by
    rw [show ({p : V × V | p.1 ∈ U ∧ p.2 ∈ U ∧ G.Adj p.1 p.2} : Set (V × V)) =
      ↑((U ×ˢ U).filter fun p ↦ G.Adj p.1 p.2) from by ext ⟨a, b⟩; simp [and_assoc],
      Set.ncard_coe_finset]
    simp_rw [Finset.card_filter, Finset.sum_product]
  have h2 : (∑ u ∈ U, (Uᶜ.filter fun v ↦ G.Adj u v).card) =
      {p : V × V | p.1 ∈ U ∧ p.2 ∉ U ∧ G.Adj p.1 p.2}.ncard := by
    rw [show ({p : V × V | p.1 ∈ U ∧ p.2 ∉ U ∧ G.Adj p.1 p.2} : Set (V × V)) =
      ↑((U ×ˢ Uᶜ).filter fun p ↦ G.Adj p.1 p.2) from by ext ⟨a, b⟩; simp [and_assoc],
      Set.ncard_coe_finset]
    simp_rw [Finset.card_filter, Finset.sum_product]
  rw [h1, h2, ncard_adj_self_eq_two_mul_induced, ncard_adj_compl_eq_cut]

/-- In a `d`-regular graph, `2 * inducedEdgeCount G U + cutEdgeCount G U = d * U.card`. -/
theorem two_mul_inducedEdgeCount_add_cutEdgeCount_eq_of_isRegularOfDegree {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hd : G.IsRegularOfDegree d) (U : Finset V) :
    2 * inducedEdgeCount G U + cutEdgeCount G U = d * U.card := by
  rw [← sum_degrees_eq_two_mul_inducedEdgeCount_add_cutEdgeCount]
  calc ∑ u ∈ U, G.degree u = ∑ _u ∈ U, d := Finset.sum_congr rfl fun u _ ↦ hd u
    _ = d * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- In a `d`-regular graph, `2 * Fintype.card G.edgeSet = d * Fintype.card V`. -/
theorem two_mul_card_edgeSet_eq_of_isRegularOfDegree {G : SimpleGraph V} [G.LocallyFinite]
    [Fintype G.edgeSet] {d : ℕ} (hd : G.IsRegularOfDegree d) :
    2 * Fintype.card G.edgeSet = d * Fintype.card V := by
  classical
  have h := two_mul_inducedEdgeCount_add_cutEdgeCount_eq_of_isRegularOfDegree hd Finset.univ
  rw [cutEdgeCount_univ, add_zero, Finset.card_univ, inducedEdgeCount_def] at h
  have hfilt : (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ (Finset.univ : Finset V)) =
      G.edgeFinset := Finset.filter_true_of_mem fun _ _ _ _ ↦ Finset.mem_univ _
  rwa [hfilt, G.edgeFinset_card] at h

/-- If `U ⊆ W` and every neighbor of `U` lies in `W`, then in a `d`-regular graph
`d * U.card ≤ inducedEdgeCount G U + inducedEdgeCount G W`. -/
theorem inducedEdgeCount_union_ge_of_isRegularOfDegree {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hd : G.IsRegularOfDegree d) {U W : Finset V} (hUW : U ⊆ W)
    (hN : ∀ u ∈ U, ∀ w, G.Adj u w → w ∈ W) :
    d * U.card ≤ inducedEdgeCount G U + inducedEdgeCount G W := by
  classical
  have hreg := two_mul_inducedEdgeCount_add_cutEdgeCount_eq_of_isRegularOfDegree hd U
  let E_in := G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ U
  let E_cut := G.edgeFinset.filter fun e ↦ (∃ x ∈ e, x ∈ U) ∧ (∃ y ∈ e, y ∉ U)
  let E_W := G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ W
  have hdisj : Disjoint E_in E_cut :=
    Finset.disjoint_filter.mpr fun _ _ hin ⟨_, ⟨y, hy, hyU⟩⟩ ↦ hyU (hin y hy)
  have hsub : E_in ∪ E_cut ⊆ E_W := by
    intro e he
    rcases Finset.mem_union.mp he with hin | hcut
    · exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hin).1, fun x hx ↦ hUW ((Finset.mem_filter.mp hin).2 x hx)⟩
    · obtain ⟨heG, ⟨u, hu, huU⟩, ⟨v, hv, hvU⟩⟩ := Finset.mem_filter.mp hcut
      have he_eq : s(u, v) = e := sym2_eq_mk_of_mem_of_ne hu hv (fun h ↦ hvU (h ▸ huU))
      have hvW : v ∈ W := hN u huU v (G.mem_edgeFinset.mp (he_eq.symm ▸ heG))
      refine Finset.mem_filter.mpr ⟨heG, fun x hx ↦ ?_⟩
      rw [← he_eq] at hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hUW huU
      · exact hvW
  have hcard : inducedEdgeCount G U + cutEdgeCount G U ≤ inducedEdgeCount G W := by
    rw [inducedEdgeCount_def, cutEdgeCount_def, inducedEdgeCount_def]
    change E_in.card + E_cut.card ≤ E_W.card
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  omega

end GraphEdgeCounts

section ExpansionSparsityAndClusters

variable {V : Type*} [Fintype V]

/-- Global edge expansion condition `(P1)`: every subset `U` with `|U| ≤ |V| / 2` has at least
`b * |U|` cut edges leaving `U`. -/
def HasGlobalEdgeExpansion (G : SimpleGraph V) (b : ℝ) : Prop :=
  ∀ U : Finset V, (U.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 → b * U.card ≤ cutEdgeCount G U

/-- Unfolding characterization of `HasGlobalEdgeExpansion`. -/
@[simp, grind =]
theorem hasGlobalEdgeExpansion_iff (G : SimpleGraph V) (b : ℝ) :
    HasGlobalEdgeExpansion G b ↔
      ∀ U : Finset V, (U.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 →
        b * U.card ≤ cutEdgeCount G U :=
  Iff.rfl

/-- Global edge expansion lower-bounds `cutEdgeCount G U` by `b * min |U| (|V| - |U|)` for all
subsets `U`. -/
theorem cutEdgeCount_ge_min_of_hasGlobalEdgeExpansion {G : SimpleGraph V} {b : ℝ}
    (hG : HasGlobalEdgeExpansion G b) (U : Finset V) :
    b * min (U.card : ℝ) ((Fintype.card V : ℝ) - U.card) ≤ cutEdgeCount G U := by
  classical
  have hsum : (U.card : ℝ) + (Uᶜ.card : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast Finset.card_add_card_compl U
  by_cases hU : (U.card : ℝ) ≤ (Fintype.card V : ℝ) / 2
  · rw [min_eq_left (by linarith)]; exact hG U hU
  · have hUc : (Uᶜ.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by linarith
    have hmin : min (U.card : ℝ) ((Fintype.card V : ℝ) - U.card) = Uᶜ.card := by
      rw [show (Fintype.card V : ℝ) - U.card = Uᶜ.card by linarith]
      exact min_eq_right (by linarith)
    rw [hmin, ← cutEdgeCount_compl]; exact hG Uᶜ hUc

/-- Local edge sparsity condition `(P2)`: every subset `U` with `|U| ≤ (log |V|) ^ C` induces at
most `(1 + c) * |U|` edges in `G`. -/
def HasLocalEdgeSparsity (G : SimpleGraph V) (c C : ℝ) : Prop :=
  ∀ U : Finset V, (U.card : ℝ) ≤ (Real.log (Fintype.card V : ℝ)) ^ C →
    (inducedEdgeCount G U : ℝ) ≤ (1 + c) * U.card

/-- Unfolding characterization of `HasLocalEdgeSparsity`. -/
@[simp, grind =]
theorem hasLocalEdgeSparsity_iff (G : SimpleGraph V) (c C : ℝ) :
    HasLocalEdgeSparsity G c C ↔
      ∀ U : Finset V, (U.card : ℝ) ≤ (Real.log (Fintype.card V : ℝ)) ^ C →
        (inducedEdgeCount G U : ℝ) ≤ (1 + c) * U.card :=
  Iff.rfl

/-- Under `d`-regularity and local edge sparsity `(c, C)`, any subset `U` with
`|U| ≤ (log |V|) ^ C` has at least `(d - 2 - 2 * c) * |U|` cut edges. -/
theorem cutEdgeCount_ge_of_hasLocalEdgeSparsity {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hd : G.IsRegularOfDegree d) {c C : ℝ} (hG : HasLocalEdgeSparsity G c C)
    {U : Finset V} (hU : (U.card : ℝ) ≤ (Real.log (Fintype.card V : ℝ)) ^ C) :
    ((d : ℝ) - 2 - 2 * c) * U.card ≤ cutEdgeCount G U := by
  have hreg : 2 * (inducedEdgeCount G U : ℝ) + (cutEdgeCount G U : ℝ) = (d : ℝ) * U.card := by
    exact_mod_cast two_mul_inducedEdgeCount_add_cutEdgeCount_eq_of_isRegularOfDegree hd U
  linarith [hG U hU]

/-- Finite vertex set of the open bond cluster of `v` in percolation configuration `ω`. -/
noncomputable def bondClusterFinset (G : SimpleGraph V) (ω : G.edgeSet → Bool) (v : V) :
    Finset V :=
  (G.bondCluster ω v).toFinite.toFinset

/-- Definitional expansion of `bondClusterFinset`. -/
theorem bondClusterFinset_def (G : SimpleGraph V) (ω : G.edgeSet → Bool) (v : V) :
    bondClusterFinset G ω v = (G.bondCluster ω v).toFinite.toFinset := rfl

/-- Membership characterization of `bondClusterFinset`. -/
@[simp, grind =]
theorem mem_bondClusterFinset (G : SimpleGraph V) (ω : G.edgeSet → Bool) (v u : V) :
    u ∈ bondClusterFinset G ω v ↔ (G.bondOpenGraph ω).Reachable v u := by
  simp [bondClusterFinset_def]

/-- Every vertex belongs to its own open bond cluster finset. -/
theorem self_mem_bondClusterFinset (G : SimpleGraph V) (ω : G.edgeSet → Bool) (v : V) :
    v ∈ bondClusterFinset G ω v := by simp

/-- Two vertices in the same open bond cluster determine equal cluster finsets. -/
theorem bondClusterFinset_eq_of_mem {G : SimpleGraph V} {ω : G.edgeSet → Bool} {u v : V}
    (hu : u ∈ bondClusterFinset G ω v) :
    bondClusterFinset G ω u = bondClusterFinset G ω v := by
  ext w; simp only [mem_bondClusterFinset] at hu ⊢
  exact ⟨fun hwu ↦ hu.trans hwu, fun hwv ↦ hu.symm.trans hwv⟩

/-- Every open bond cluster finset has positive cardinality. -/
theorem card_bondClusterFinset_pos (G : SimpleGraph V) (ω : G.edgeSet → Bool) (v : V) :
    0 < (bondClusterFinset G ω v).card :=
  Finset.card_pos.mpr ⟨v, self_mem_bondClusterFinset G ω v⟩

/-- Cardinality of the open bond cluster of `v` in percolation configuration `ω`. -/
noncomputable def bondClusterCard (G : SimpleGraph V) (ω : G.edgeSet → Bool) (v : V) : ℕ :=
  (bondClusterFinset G ω v).card

/-- Definitional expansion of `bondClusterCard`. -/
theorem bondClusterCard_def (G : SimpleGraph V) (ω : G.edgeSet → Bool) (v : V) :
    bondClusterCard G ω v = (bondClusterFinset G ω v).card := rfl

/-- `bondClusterCard` agrees with `Set.ncard (G.bondCluster ω v)`. -/
theorem bondClusterCard_eq_ncard (G : SimpleGraph V) (ω : G.edgeSet → Bool) (v : V) :
    bondClusterCard G ω v = (G.bondCluster ω v).ncard := by
  rw [bondClusterCard_def, bondClusterFinset_def, Set.ncard_eq_toFinset_card]

/-- Every vertex has positive open bond cluster cardinality. -/
theorem bondClusterCard_pos (G : SimpleGraph V) (ω : G.edgeSet → Bool) (v : V) :
    0 < bondClusterCard G ω v := card_bondClusterFinset_pos G ω v

/-- Reachable vertices in `G.bondOpenGraph ω` have equal open bond cluster cardinalities. -/
theorem bondClusterCard_eq_of_reachable {G : SimpleGraph V} {ω : G.edgeSet → Bool} {u v : V}
    (h : (G.bondOpenGraph ω).Reachable v u) :
    bondClusterCard G ω u = bondClusterCard G ω v := by
  rw [bondClusterCard_def, bondClusterCard_def,
    bondClusterFinset_eq_of_mem ((mem_bondClusterFinset G ω v u).mpr h)]

/-- Finset of vertices whose open bond cluster in `ω` has cardinality at least `thresh`. -/
noncomputable def largeComponentVertices (G : SimpleGraph V) (ω : G.edgeSet → Bool)
    (thresh : ℝ) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ thresh ≤ (bondClusterCard G ω v : ℝ)

/-- Definitional expansion of `largeComponentVertices`. -/
theorem largeComponentVertices_def (G : SimpleGraph V) (ω : G.edgeSet → Bool) (thresh : ℝ) :
    largeComponentVertices G ω thresh =
      let _ := Classical.propDecidable
      Finset.univ.filter fun v ↦ thresh ≤ (bondClusterCard G ω v : ℝ) := rfl

/-- Membership characterization of `largeComponentVertices`. -/
@[simp, grind =]
theorem mem_largeComponentVertices (G : SimpleGraph V) (ω : G.edgeSet → Bool) (thresh : ℝ)
    (v : V) :
    v ∈ largeComponentVertices G ω thresh ↔ thresh ≤ (bondClusterCard G ω v : ℝ) := by
  classical simp [largeComponentVertices]

end ExpansionSparsityAndClusters

/-! ### 2. Galton--Watson Extinction and Regular-Tree Survival Probabilities -/

section GaltonWatsonParameters

/-- Depth-`r` extinction probability iterate `q_r` for a Galton--Watson process with
`Bin(d - 1, p)` offspring, given by `q_0 = 0` and `q_{r + 1} = (1 - p + p * q_r) ^ (d - 1)`. -/
def gwExtinctionIter (d : ℕ) (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => (1 - p + p * gwExtinctionIter d p r) ^ (d - 1)

/-- At depth `0`, `gwExtinctionIter d p 0 = 0`. -/
@[simp, grind =]
theorem gwExtinctionIter_zero (d : ℕ) (p : ℝ) : gwExtinctionIter d p 0 = 0 := rfl

/-- Recursive step of `gwExtinctionIter`. -/
@[simp, grind =]
theorem gwExtinctionIter_succ (d : ℕ) (p : ℝ) (r : ℕ) :
    gwExtinctionIter d p (r + 1) = (1 - p + p * gwExtinctionIter d p r) ^ (d - 1) := rfl

/-- Extinction probability `q(d, p)` of a Galton--Watson branching process with offspring
distribution `Bin(d - 1, p)`. -/
noncomputable def gwExtinctionProbReg (d : ℕ) (p : ℝ) : ℝ :=
  ⨆ r : ℕ, gwExtinctionIter d p r

/-- Definitional expansion of `gwExtinctionProbReg`. -/
theorem gwExtinctionProbReg_def (d : ℕ) (p : ℝ) :
    gwExtinctionProbReg d p = ⨆ r : ℕ, gwExtinctionIter d p r := rfl

/-- Depth-`r` survival probability approximation `1 - (1 - p + p * q_r) ^ d` for the root of an
infinite `d`-regular tree. -/
def treeSurvivalIter (d : ℕ) (p : ℝ) (r : ℕ) : ℝ :=
  1 - (1 - p + p * gwExtinctionIter d p r) ^ d

/-- Definitional expansion of `treeSurvivalIter`. -/
theorem treeSurvivalIter_def (d : ℕ) (p : ℝ) (r : ℕ) :
    treeSurvivalIter d p r = 1 - (1 - p + p * gwExtinctionIter d p r) ^ d := rfl

/-- Root survival probability `y(d, p) = 1 - (1 - p + p * q(d, p)) ^ d` in $p$-bond-percolation
on the infinite `d`-regular tree. -/
noncomputable def treeSurvivalProb (d : ℕ) (p : ℝ) : ℝ :=
  1 - (1 - p + p * gwExtinctionProbReg d p) ^ d

/-- Definitional expansion of `treeSurvivalProb`. -/
theorem treeSurvivalProb_def (d : ℕ) (p : ℝ) :
    treeSurvivalProb d p = 1 - (1 - p + p * gwExtinctionProbReg d p) ^ d := rfl

private lemma strict_convex_pow_one {a t : ℝ} {m : ℕ} (hm : 2 ≤ m) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ((1 - t) * a + t) ^ m < (1 - t) * a ^ m + t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  induction m, hm using Nat.le_induction with
  | base =>
    have hdiff : ((1 - t) * a ^ 2 + t) - ((1 - t) * a + t) ^ 2 =
        t * (1 - t) * (1 - a) ^ 2 := by ring
    linarith [show 0 < t * (1 - t) * (1 - a) ^ 2 by positivity]
  | succ k hk ih =>
    set c : ℝ := (1 - t) * a + t
    have hmul : c ^ (k + 1) < c * ((1 - t) * a ^ k + t) := by
      rw [pow_succ']; exact mul_lt_mul_of_pos_left ih (by positivity)
    have hdiff : ((1 - t) * a ^ (k + 1) + t) - c * ((1 - t) * a ^ k + t) =
        t * (1 - t) * (1 - a) * (1 - a ^ k) := by dsimp only [c]; ring
    have h1ak : 0 < 1 - a ^ k := sub_pos.mpr (pow_lt_one₀ ha0 ha1 (by omega))
    linarith [show 0 < t * (1 - t) * (1 - a) * (1 - a ^ k) by positivity]

private lemma supercritical_p_pos {d : ℕ} {p : ℝ} (hd : 3 ≤ d)
    (hp_gt : 1 / ((d : ℝ) - 1) < p) : 0 < p :=
  (one_div_pos.mpr (sub_pos.mpr (by exact_mod_cast (by omega : 1 < d)))).trans hp_gt

/-- For `3 ≤ d` and `1 / (d - 1) < p < 1`, every iterate `gwExtinctionIter d p r` lies in
`[0, 1)`. -/
theorem gwExtinctionIter_mem_Ico {d : ℕ} {p : ℝ} (hd : 3 ≤ d) (hp_gt : 1 / ((d : ℝ) - 1) < p)
    (hp_lt : p < 1) (r : ℕ) :
    gwExtinctionIter d p r ∈ Set.Ico (0 : ℝ) 1 := by
  have hp0 : 0 < p := supercritical_p_pos hd hp_gt
  induction r with
  | zero => simp
  | succ r ih =>
    rw [gwExtinctionIter_succ]
    have h1 : 0 ≤ 1 - p + p * gwExtinctionIter d p r := by nlinarith [sub_pos.mpr hp_lt, ih.1]
    exact ⟨pow_nonneg h1 _, pow_lt_one₀ h1 (by nlinarith [ih.2]) (by omega)⟩

/-- For `3 ≤ d` and `1 / (d - 1) < p < 1`, the extinction iterates `gwExtinctionIter d p` are
monotone increasing. -/
theorem monotone_gwExtinctionIter {d : ℕ} {p : ℝ} (hd : 3 ≤ d)
    (hp_gt : 1 / ((d : ℝ) - 1) < p) (hp_lt : p < 1) :
    Monotone (gwExtinctionIter d p) := by
  have hp0 : 0 < p := supercritical_p_pos hd hp_gt
  refine monotone_nat_of_le_succ fun r ↦ ?_
  induction r with
  | zero => simp [sub_nonneg.mpr hp_lt.le]
  | succ r ih =>
    rw [gwExtinctionIter_succ, gwExtinctionIter_succ]
    have hnn : 0 ≤ 1 - p + p * gwExtinctionIter d p r := by
      nlinarith [sub_nonneg.mpr hp_lt.le, (gwExtinctionIter_mem_Ico hd hp_gt hp_lt r).1]
    exact pow_le_pow_left₀ hnn (by nlinarith) (d - 1)

/-- For `3 ≤ d` and `1 / (d - 1) < p < 1`, there is a unique `q ∈ (0, 1)` satisfying
`q = (1 - p + p * q) ^ (d - 1)`. -/
theorem existsUnique_gwExtinction_Ioo {d : ℕ} {p : ℝ} (hd : 3 ≤ d)
    (hp_gt : 1 / ((d : ℝ) - 1) < p) (hp_lt : p < 1) :
    ∃! q ∈ Set.Ioo (0 : ℝ) 1, q = (1 - p + p * q) ^ (d - 1) := by
  have hp0 : 0 < p := supercritical_p_pos hd hp_gt
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < d))
  have hdp_gt : 1 < ((d : ℝ) - 1) * p := (div_lt_iff₀' hd1_pos).mp hp_gt
  let g : ℝ → ℝ := fun x ↦ (1 - p + p * x) ^ (d - 1) - x
  have hg0 : 0 < g 0 := by simpa [g] using pow_pos (sub_pos.mpr hp_lt) (d - 1)
  have hg1 : g 1 = 0 := by simp [g]
  have hderiv : HasDerivAt g (((d : ℝ) - 1) * p - 1) 1 := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 - p + p * x) p 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_mul p).const_add (1 - p)
    have hpow := hlin.pow (d - 1)
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [show ((d - 1 : ℕ) : ℝ) * (1 - p + p * 1) ^ (d - 1 - 1) * p = ((d : ℝ) - 1) * p by
      rw [hcast]; simp] at hpow
    exact (hpow.sub (hasDerivAt_id (1 : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hslope : Filter.Tendsto (fun n : ℕ ↦ slope g 1 (1 - 1 / ((n : ℝ) + 2)))
      Filter.atTop (nhds (((d : ℝ) - 1) * p - 1)) := by
    refine hderiv.tendsto_slope.comp (tendsto_nhdsWithin_iff.mpr ⟨?_,
      Filter.Eventually.of_forall fun n ↦ ?_⟩)
    · have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (Filter.tendsto_add_atTop_nat 1)
      have hcomp : (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) ∘ (· + 1) =
          fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2) := by
        funext n; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      rw [hcomp] at ht
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, sub_eq_self, one_div, inv_eq_zero]
      positivity
  obtain ⟨N, hN⟩ := (hslope.eventually (lt_mem_nhds (sub_pos.mpr hdp_gt))).exists
  set x₀ : ℝ := 1 - 1 / ((N : ℝ) + 2)
  have hlt1 : 1 / ((N : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hx₀_pos : 0 < x₀ := by linarith
  have hx₀_lt : x₀ < 1 := by linarith [show 0 < 1 / ((N : ℝ) + 2) by positivity]
  have hgx₀ : g x₀ < 0 := by
    rw [slope_def_field, hg1, sub_zero] at hN
    by_contra hge; push Not at hge
    linarith [div_nonpos_of_nonneg_of_nonpos hge (sub_nonpos.mpr hx₀_lt.le)]
  obtain ⟨q, hq_icc, hqg⟩ :=
    intermediate_value_Icc' hx₀_pos.le (by fun_prop : Continuous g).continuousOn ⟨hgx₀.le, hg0.le⟩
  have hq0 : 0 < q := lt_of_le_of_ne hq_icc.1 (fun h ↦ hg0.ne' (h ▸ hqg))
  have hq1 : q < 1 := (lt_of_le_of_ne hq_icc.2 (fun h ↦ hgx₀.ne (h ▸ hqg))).trans hx₀_lt
  have hq_eq : q = (1 - p + p * q) ^ (d - 1) := by dsimp only [g] at hqg; linarith
  refine ⟨q, ⟨⟨hq0, hq1⟩, hq_eq⟩, fun q' ⟨hq'_ioo, hq'_eq⟩ ↦ ?_⟩
  by_contra hne
  have huniq : ∀ {u v : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → v ∈ Set.Ioo (0 : ℝ) 1 → u < v →
      u = (1 - p + p * u) ^ (d - 1) → v = (1 - p + p * v) ^ (d - 1) → False := by
    intro u v hu hv huv hu_eq hv_eq
    set t : ℝ := (v - u) / (1 - u)
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    set a : ℝ := 1 - p + p * u
    have hconv_u : (1 - t) * u + t = v := by dsimp only [t]; field_simp [h1u.ne']; ring
    have hconv_a : (1 - t) * a + t = 1 - p + p * v := by rw [← hconv_u]; dsimp only [a]; ring
    have hstrict := strict_convex_pow_one (a := a) (t := t) (m := d - 1) (by omega)
      (by linarith [hp_lt.le, mul_nonneg hp0.le hu.1.le]) (by nlinarith [hu.2])
      (div_pos (sub_pos.mpr huv) h1u) ((div_lt_one h1u).mpr (by linarith [hv.2]))
    rw [hconv_a, ← hv_eq, ← hu_eq, hconv_u] at hstrict
    exact lt_irrefl v hstrict
  rcases lt_trichotomy q' q with hlt | heq | hgt
  · exact huniq hq'_ioo ⟨hq0, hq1⟩ hlt hq'_eq hq_eq
  · exact hne heq
  · exact huniq ⟨hq0, hq1⟩ hq'_ioo hgt hq_eq hq'_eq

private lemma gwExtinctionIter_le_fixedPoint {d : ℕ} {p q : ℝ} (hd : 3 ≤ d)
    (hp_gt : 1 / ((d : ℝ) - 1) < p) (hp_lt : p < 1) (hq0 : 0 ≤ q)
    (hq_eq : q = (1 - p + p * q) ^ (d - 1)) (r : ℕ) :
    gwExtinctionIter d p r ≤ q := by
  have hp0 : 0 < p := supercritical_p_pos hd hp_gt
  induction r with
  | zero => simpa using hq0
  | succ r ih =>
    rw [gwExtinctionIter_succ, hq_eq]
    have hnn : 0 ≤ 1 - p + p * gwExtinctionIter d p r := by
      nlinarith [(gwExtinctionIter_mem_Ico hd hp_gt hp_lt r).1, hp_lt.le]
    exact pow_le_pow_left₀ hnn (by nlinarith) (d - 1)

private lemma bddAbove_gwExtinctionIter {d : ℕ} {p : ℝ} (hd : 3 ≤ d)
    (hp_gt : 1 / ((d : ℝ) - 1) < p) (hp_lt : p < 1) :
    BddAbove (Set.range (gwExtinctionIter d p)) :=
  ⟨1, by rintro _ ⟨r, rfl⟩; exact (gwExtinctionIter_mem_Ico hd hp_gt hp_lt r).2.le⟩

/-- For `3 ≤ d` and `1 / (d - 1) < p < 1`, the extinction iterates converge to
`gwExtinctionProbReg d p`. -/
theorem tendsto_gwExtinctionIter {d : ℕ} {p : ℝ} (hd : 3 ≤ d)
    (hp_gt : 1 / ((d : ℝ) - 1) < p) (hp_lt : p < 1) :
    Filter.Tendsto (gwExtinctionIter d p) Filter.atTop (nhds (gwExtinctionProbReg d p)) :=
  tendsto_atTop_ciSup (monotone_gwExtinctionIter hd hp_gt hp_lt)
    (bddAbove_gwExtinctionIter hd hp_gt hp_lt)

/-- Every iterate `gwExtinctionIter d p r` is bounded above by `gwExtinctionProbReg d p`. -/
theorem gwExtinctionIter_le {d : ℕ} {p : ℝ} (hd : 3 ≤ d) (hp_gt : 1 / ((d : ℝ) - 1) < p)
    (hp_lt : p < 1) (r : ℕ) :
    gwExtinctionIter d p r ≤ gwExtinctionProbReg d p :=
  le_ciSup (bddAbove_gwExtinctionIter hd hp_gt hp_lt) r

/-- For `3 ≤ d` and `1 / (d - 1) < p < 1`, `gwExtinctionProbReg d p ∈ (0, 1)`. -/
theorem gwExtinctionProbReg_mem_Ioo {d : ℕ} {p : ℝ} (hd : 3 ≤ d)
    (hp_gt : 1 / ((d : ℝ) - 1) < p) (hp_lt : p < 1) :
    gwExtinctionProbReg d p ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨q, ⟨hq_ioo, hq_eq⟩, _⟩ := existsUnique_gwExtinction_Ioo hd hp_gt hp_lt
  have h1_pos : 0 < gwExtinctionIter d p 1 := by
    rw [gwExtinctionIter_succ, gwExtinctionIter_zero, mul_zero, add_zero]
    exact pow_pos (sub_pos.mpr hp_lt) (d - 1)
  have hhi : gwExtinctionProbReg d p ≤ q :=
    ciSup_le fun r ↦ gwExtinctionIter_le_fixedPoint hd hp_gt hp_lt hq_ioo.1.le hq_eq r
  exact ⟨h1_pos.trans_le (gwExtinctionIter_le hd hp_gt hp_lt 1), hhi.trans_lt hq_ioo.2⟩

/-- `gwExtinctionProbReg d p` satisfies the fixed-point equation
`q = (1 - p + p * q) ^ (d - 1)`. -/
theorem gwExtinctionProbReg_eq_pow {d : ℕ} {p : ℝ} (hd : 3 ≤ d)
    (hp_gt : 1 / ((d : ℝ) - 1) < p) (hp_lt : p < 1) :
    gwExtinctionProbReg d p = (1 - p + p * gwExtinctionProbReg d p) ^ (d - 1) := by
  have ht := tendsto_gwExtinctionIter hd hp_gt hp_lt
  have ht_rhs : Filter.Tendsto (fun r ↦ (1 - p + p * gwExtinctionIter d p r) ^ (d - 1))
      Filter.atTop (nhds ((1 - p + p * gwExtinctionProbReg d p) ^ (d - 1))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul ht)).pow (d - 1)
  simp_rw [← gwExtinctionIter_succ] at ht_rhs
  exact tendsto_nhds_unique (ht.comp (Filter.tendsto_add_atTop_nat 1)) ht_rhs

/-- Any `q ∈ (0, 1)` solving `q = (1 - p + p * q) ^ (d - 1)` equals `gwExtinctionProbReg d p`. -/
theorem gwExtinctionProbReg_unique {d : ℕ} {p q : ℝ} (hd : 3 ≤ d)
    (hp_gt : 1 / ((d : ℝ) - 1) < p) (hp_lt : p < 1) (hq_ioo : q ∈ Set.Ioo (0 : ℝ) 1)
    (hq_eq : q = (1 - p + p * q) ^ (d - 1)) :
    q = gwExtinctionProbReg d p := by
  obtain ⟨_, _, huniq⟩ := existsUnique_gwExtinction_Ioo hd hp_gt hp_lt
  exact (huniq q ⟨hq_ioo, hq_eq⟩).trans
    (huniq (gwExtinctionProbReg d p)
      ⟨gwExtinctionProbReg_mem_Ioo hd hp_gt hp_lt,
        gwExtinctionProbReg_eq_pow hd hp_gt hp_lt⟩).symm

/-- For `3 ≤ d` and `1 / (d - 1) < p < 1`, the tree survival probability `treeSurvivalProb d p`
is strictly positive. -/
theorem treeSurvivalProb_pos {d : ℕ} {p : ℝ} (hd : 3 ≤ d) (hp_gt : 1 / ((d : ℝ) - 1) < p)
    (hp_lt : p < 1) :
    0 < treeSurvivalProb d p := by
  have hp0 : 0 < p := supercritical_p_pos hd hp_gt
  have hq := gwExtinctionProbReg_mem_Ioo hd hp_gt hp_lt
  have h1 : 0 ≤ 1 - p + p * gwExtinctionProbReg d p := by
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp_lt.le
    nlinarith [hq.1]
  rw [treeSurvivalProb_def, sub_pos]
  exact pow_lt_one₀ h1 (by nlinarith [hq.2]) (by omega)

/-- For `3 ≤ d` and `1 / (d - 1) < p < 1`, the tree survival probability `treeSurvivalProb d p`
is strictly less than `1`. -/
theorem treeSurvivalProb_lt_one {d : ℕ} {p : ℝ} (hd : 3 ≤ d) (hp_gt : 1 / ((d : ℝ) - 1) < p)
    (hp_lt : p < 1) :
    treeSurvivalProb d p < 1 := by
  have hp0 : 0 < p := supercritical_p_pos hd hp_gt
  have hq := gwExtinctionProbReg_mem_Ioo hd hp_gt hp_lt
  have hpos : 0 < 1 - p + p * gwExtinctionProbReg d p := by
    have h1p : 0 < 1 - p := sub_pos.mpr hp_lt
    nlinarith [hq.1]
  rw [treeSurvivalProb_def, sub_lt_self_iff]
  exact pow_pos hpos d

/-- Binomial expansion of the tree survival probability `y(d, p)`. -/
theorem treeSurvivalProb_eq_sum_choose (d : ℕ) (p : ℝ) :
    treeSurvivalProb d p =
      ∑ i ∈ Finset.Icc 1 d,
        (d.choose i : ℝ) * p ^ i * (1 - p) ^ (d - i) * (1 - (gwExtinctionProbReg d p) ^ i) := by
  set q : ℝ := gwExtinctionProbReg d p
  have hsplit : ∑ i ∈ Finset.Icc 1 d,
      (d.choose i : ℝ) * p ^ i * (1 - p) ^ (d - i) * (1 - q ^ i) =
      ∑ i ∈ Finset.range (d + 1),
        (d.choose i : ℝ) * p ^ i * (1 - p) ^ (d - i) * (1 - q ^ i) := by
    refine Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr (by
      rw [Finset.mem_Icc] at hi; omega)) fun i hi hni ↦ ?_
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc, not_and_or] at hni
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  rw [hsplit]
  have hterm : (fun i : ℕ ↦ (d.choose i : ℝ) * p ^ i * (1 - p) ^ (d - i) * (1 - q ^ i)) =
      fun i : ℕ ↦ (p ^ i * (1 - p) ^ (d - i) * (d.choose i : ℝ)) -
        ((p * q) ^ i * (1 - p) ^ (d - i) * (d.choose i : ℝ)) := by
    funext i; rw [mul_pow]; ring
  rw [hterm, Finset.sum_sub_distrib, ← add_pow p (1 - p) d, ← add_pow (p * q) (1 - p) d,
    treeSurvivalProb_def, show p + (1 - p) = 1 by ring, one_pow,
    show p * q + (1 - p) = 1 - p + p * q by ring]

/-- Quadratic expression `1 - q * (1 - p) - p * q ^ 2` for the tree survival probability
`y(d, p)`. -/
theorem treeSurvivalProb_eq_quadratic {d : ℕ} {p : ℝ} (hd : 3 ≤ d)
    (hp_gt : 1 / ((d : ℝ) - 1) < p) (hp_lt : p < 1) :
    treeSurvivalProb d p =
      1 - gwExtinctionProbReg d p * (1 - p) - p * (gwExtinctionProbReg d p) ^ 2 := by
  have hpow := gwExtinctionProbReg_eq_pow hd hp_gt hp_lt
  have hmul : (1 - p + p * gwExtinctionProbReg d p) ^ d =
      (1 - p + p * gwExtinctionProbReg d p) ^ (d - 1) *
        (1 - p + p * gwExtinctionProbReg d p) := by
    nth_rw 2 [show d = (d - 1) + 1 by omega]
    rw [pow_succ]
  rw [treeSurvivalProb_def, hmul, ← hpow]
  ring

/-- The depth-`r` tree survival approximations `treeSurvivalIter d p` are antitone. -/
theorem antitone_treeSurvivalIter {d : ℕ} {p : ℝ} (hd : 3 ≤ d) (hp_gt : 1 / ((d : ℝ) - 1) < p)
    (hp_lt : p < 1) :
    Antitone (treeSurvivalIter d p) := by
  have hp0 : 0 < p := supercritical_p_pos hd hp_gt
  intro r₁ r₂ hr
  rw [treeSurvivalIter_def, treeSurvivalIter_def]
  have hq : gwExtinctionIter d p r₁ ≤ gwExtinctionIter d p r₂ :=
    monotone_gwExtinctionIter hd hp_gt hp_lt hr
  have hnn : 0 ≤ 1 - p + p * gwExtinctionIter d p r₁ := by
    nlinarith [(gwExtinctionIter_mem_Ico hd hp_gt hp_lt r₁).1, hp_lt.le]
  have hpow : (1 - p + p * gwExtinctionIter d p r₁) ^ d ≤
      (1 - p + p * gwExtinctionIter d p r₂) ^ d := pow_le_pow_left₀ hnn (by nlinarith) d
  linarith

/-- The asymptotic tree survival probability `treeSurvivalProb d p` is at most every finite-depth
approximation `treeSurvivalIter d p r`. -/
theorem treeSurvivalProb_le_iter {d : ℕ} {p : ℝ} (hd : 3 ≤ d) (hp_gt : 1 / ((d : ℝ) - 1) < p)
    (hp_lt : p < 1) (r : ℕ) :
    treeSurvivalProb d p ≤ treeSurvivalIter d p r := by
  have hp0 : 0 < p := supercritical_p_pos hd hp_gt
  rw [treeSurvivalProb_def, treeSurvivalIter_def]
  have hq : gwExtinctionIter d p r ≤ gwExtinctionProbReg d p :=
    gwExtinctionIter_le hd hp_gt hp_lt r
  have hnn : 0 ≤ 1 - p + p * gwExtinctionIter d p r := by
    nlinarith [(gwExtinctionIter_mem_Ico hd hp_gt hp_lt r).1, hp_lt.le]
  have hpow : (1 - p + p * gwExtinctionIter d p r) ^ d ≤
      (1 - p + p * gwExtinctionProbReg d p) ^ d := pow_le_pow_left₀ hnn (by nlinarith) d
  linarith

/-- The finite-depth approximations `treeSurvivalIter d p r` converge to `treeSurvivalProb d p`. -/
theorem tendsto_treeSurvivalIter {d : ℕ} {p : ℝ} (hd : 3 ≤ d)
    (hp_gt : 1 / ((d : ℝ) - 1) < p) (hp_lt : p < 1) :
    Filter.Tendsto (treeSurvivalIter d p) Filter.atTop (nhds (treeSurvivalProb d p)) := by
  have ht := tendsto_gwExtinctionIter hd hp_gt hp_lt
  have hfun : treeSurvivalIter d p = fun r ↦ 1 - (1 - p + p * gwExtinctionIter d p r) ^ d := rfl
  rw [hfun, treeSurvivalProb_def]
  exact tendsto_const_nhds.sub ((tendsto_const_nhds.add (tendsto_const_nhds.mul ht)).pow d)

end GaltonWatsonParameters

/-! ### 3. Auxiliary Concentration Inequalities -/

section AuxiliaryProbability

/-- Two-sided Chernoff tail bound for binomial random variables: for `X ~ Bin(n, p)` and
`0 < t ≤ n * p / 2`, `P.real {ω | t ≤ |X ω - n * p|} ≤ 2 * exp (-(t ^ 2 / (3 * n * p)))`. -/
theorem chernoff_binomial_abs_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} {p : unitInterval} {t : ℝ}
    (hX : HasLaw X (ProbabilityTheory.binomial n p) P) (ht0 : 0 < t)
    (ht : t ≤ (n : ℝ) * (p : ℝ) / 2) :
    P.real {ω | t ≤ |(X ω : ℝ) - (n : ℝ) * (p : ℝ)|} ≤
      2 * Real.exp (-(t ^ 2 / (3 * (n : ℝ) * (p : ℝ)))) := by
  set μ : ℝ := (n : ℝ) * (p : ℝ)
  have hμ : 0 < μ := by linarith
  have hn_ne : (n : ℝ) ≠ 0 := left_ne_zero_of_mul hμ.ne'
  have hp_ne : (p : ℝ) ≠ 0 := right_ne_zero_of_mul hμ.ne'
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  set δ : ℝ := t / μ
  have hδ0 : 0 ≤ δ := div_nonneg ht0.le hμ.le
  have hδ1 : δ ≤ 1 := (div_le_one hμ).mpr (by linarith)
  have hup_set : {ω | (1 + δ) * ((p : ℝ) * n) ≤ (X ω : ℝ)} = {ω | t ≤ (X ω : ℝ) - μ} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    have halg : (1 + δ) * ((p : ℝ) * n) = μ + t := by
      dsimp only [δ, μ]; field_simp [hn_ne, hp_ne]
    rw [halg]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hlow_set : {ω | (X ω : ℝ) ≤ (1 - δ) * ((p : ℝ) * n)} = {ω | t ≤ -((X ω : ℝ) - μ)} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    have halg : (1 - δ) * ((p : ℝ) * n) = μ - t := by
      dsimp only [δ, μ]; field_simp [hn_ne, hp_ne]
    rw [halg]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hup := measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial hX hδ0 hδ1
  have hlow := measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hX hδ0
  rw [hup_set] at hup; rw [hlow_set] at hlow
  have hexp_up : -((p : ℝ) * n) * δ ^ 2 / 3 = -(t ^ 2 / (3 * (n : ℝ) * (p : ℝ))) := by
    dsimp only [δ, μ]; field_simp [hn_ne, hp_ne]
  have hexp_low : -((p : ℝ) * n) * δ ^ 2 / 2 ≤ -(t ^ 2 / (3 * (n : ℝ) * (p : ℝ))) := by
    rw [← hexp_up]; linarith [show 0 ≤ ((p : ℝ) * n) * δ ^ 2 by positivity]
  calc P.real {ω | t ≤ |(X ω : ℝ) - μ|}
      ≤ P.real {ω | t ≤ (X ω : ℝ) - μ} + P.real {ω | t ≤ -((X ω : ℝ) - μ)} :=
        TauCeti.measureReal_le_abs_le_add
    _ ≤ Real.exp (-((p : ℝ) * n) * δ ^ 2 / 3) + Real.exp (-((p : ℝ) * n) * δ ^ 2 / 2) :=
        add_le_add hup hlow
    _ ≤ Real.exp (-(t ^ 2 / (3 * (n : ℝ) * (p : ℝ)))) +
          Real.exp (-(t ^ 2 / (3 * (n : ℝ) * (p : ℝ)))) := by gcongr; exact hexp_up.le
    _ = 2 * Real.exp (-(t ^ 2 / (3 * (n : ℝ) * (p : ℝ)))) := by ring

/-- Sharp one-sided lower-tail Chernoff bound for the number of open coordinates in a finite
subset `s` under `bernoulliHomMeasure ι p`. -/
theorem chernoff_bernoulliHom_card_le_exp {ι : Type*} (p : unitInterval)
    (s : Finset ι) (k : ℝ) (hμ : 0 < (s.card : ℝ) * (p : ℝ))
    (hk : k ≤ (s.card : ℝ) * (p : ℝ)) :
    (bernoulliHomMeasure ι p).real
        {ω | ((s.filter (fun i ↦ ω i = true)).card : ℝ) ≤ k} ≤
      Real.exp (-(((s.card : ℝ) * (p : ℝ) - k) ^ 2 / (2 * (s.card : ℝ) * (p : ℝ)))) := by
  have hs_ne : (s.card : ℝ) ≠ 0 := left_ne_zero_of_mul hμ.ne'
  have hp_ne : (p : ℝ) ≠ 0 := right_ne_zero_of_mul hμ.ne'
  set μ : ℝ := (s.card : ℝ) * (p : ℝ)
  set δ : ℝ := (μ - k) / μ
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hk) hμ.le
  have hk_eq : (1 - δ) * μ = k := by dsimp only [δ, μ]; field_simp [hs_ne, hp_ne]; ring
  have hexp_eq : -μ * δ ^ 2 / 2 = -((μ - k) ^ 2 / (2 * (s.card : ℝ) * (p : ℝ))) := by
    dsimp only [δ, μ]; field_simp [hs_ne, hp_ne]
  have htail := bernoulliHomMeasure_real_card_true_le_exp p s hδ
  rwa [hk_eq, hexp_eq] at htail

/-- Specialization of `chernoff_bernoulliHom_card_le_exp` to `Fin N` and `Finset.univ`. -/
theorem chernoff_bernoulliHom_fin_le_exp (N : ℕ) (p : unitInterval) (k : ℝ)
    (hμ : 0 < (N : ℝ) * (p : ℝ)) (hk : k ≤ (N : ℝ) * (p : ℝ)) :
    (bernoulliHomMeasure (Fin N) p).real
        {ω | ((Finset.univ.filter (fun i ↦ ω i = true)).card : ℝ) ≤ k} ≤
      Real.exp (-(((N : ℝ) * (p : ℝ) - k) ^ 2 / (2 * (N : ℝ) * (p : ℝ)))) := by
  simpa [Fintype.card_fin] using chernoff_bernoulliHom_card_le_exp p (Finset.univ : Finset (Fin N))
    k (by simpa [Fintype.card_fin] using hμ) (by simpa [Fintype.card_fin] using hk)

/-- Azuma--Hoeffding bounded-differences inequality on `Fin m → Bool` under the homogeneous
Bernoulli product measure `bernoulliHomMeasure (Fin m) p`. -/
theorem azuma_hoeffding_bernoulli (m : ℕ) (p : unitInterval) (f : (Fin m → Bool) → ℝ) (C : ℝ)
    (hf : ∀ (i : Fin m) (x x' : Fin m → Bool),
      (∀ j, j ≠ i → x j = x' j) → |f x - f x'| ≤ C)
    {t : ℝ} (ht : 0 ≤ t) :
    (bernoulliHomMeasure (Fin m) p).real
        {ω | t ≤ |f ω - ∫ x, f x ∂(bernoulliHomMeasure (Fin m) p)|} ≤
      2 * Real.exp (-(t ^ 2 / (2 * C ^ 2 * (m : ℝ)))) := by
  have hmeas : Measurable f := by rw [measurableSpace_pi_bool_eq_top]; exact measurable_from_top
  have hpi : bernoulliHomMeasure (Fin m) p =
      Measure.pi (fun _ : Fin m ↦ bernoulliMeasure true false p) := by
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_eq_pi]
  have hmcd := (hasBoundedDifferences_iff.mpr hf).measureReal_abs_sub_integral_ge_le
    (fun _ : Fin m ↦ bernoulliMeasure true false p) hmeas ht
  rw [← hpi] at hmcd
  refine hmcd.trans ?_
  gcongr
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  by_cases hm : (m : ℝ) = 0
  · simp [hm]
  · by_cases hC : C = 0
    · simp [hC]
    · have hm_pos : 0 < (m : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg m) (Ne.symm hm)
      have hC2_pos : 0 < C ^ 2 := sq_pos_of_ne_zero hC
      have hden1 : 0 < (m : ℝ) * C ^ 2 := mul_pos hm_pos hC2_pos
      have hden2 : 0 < 2 * C ^ 2 * (m : ℝ) := by positivity
      rw [show -2 * t ^ 2 / ((m : ℝ) * C ^ 2) = -(2 * t ^ 2 / ((m : ℝ) * C ^ 2)) by ring,
        neg_le_neg_iff, div_le_div_iff₀ hden2 hden1]
      linarith [show 0 ≤ t ^ 2 * C ^ 2 * (m : ℝ) by positivity]

/-- Azuma--Hoeffding bounded-differences inequality on bond percolation configurations
`G.edgeSet → Bool` under `G.bondMeasure p`, with `m = Fintype.card G.edgeSet`. -/
theorem azuma_hoeffding_bondMeasure {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (p : unitInterval) (f : (G.edgeSet → Bool) → ℝ) (C : ℝ)
    (hf : ∀ (i : G.edgeSet) (x x' : G.edgeSet → Bool),
      (∀ j, j ≠ i → x j = x' j) → |f x - f x'| ≤ C)
    {t : ℝ} (ht : 0 ≤ t) :
    (G.bondMeasure p).real
        {ω | t ≤ |f ω - ∫ x, f x ∂(G.bondMeasure p)|} ≤
      2 * Real.exp (-(t ^ 2 / (2 * C ^ 2 * (Fintype.card G.edgeSet : ℝ)))) := by
  let e : Fin (Fintype.card G.edgeSet) ≃ G.edgeSet := (Fintype.equivFin G.edgeSet).symm
  let φ : (Fin (Fintype.card G.edgeSet) → Bool) ≃ᵐ (G.edgeSet → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e
  have hmap : (bernoulliHomMeasure (Fin (Fintype.card G.edgeSet)) p).map φ = G.bondMeasure p := by
    rw [G.bondMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def]
    exact map_piCongrLeft_bernoulliProdMeasure (fun _ : G.edgeSet ↦ p) e
  have hmp : MeasurePreserving φ (bernoulliHomMeasure (Fin (Fintype.card G.edgeSet)) p)
      (G.bondMeasure p) := ⟨φ.measurable, hmap⟩
  set I : ℝ := ∫ x, f x ∂(G.bondMeasure p)
  have hint : I = ∫ y, f (φ y) ∂(bernoulliHomMeasure (Fin (Fintype.card G.edgeSet)) p) :=
    (hmp.integral_comp' f).symm
  have hmeas_f : Measurable f := by rw [measurableSpace_pi_bool_eq_top]; exact measurable_from_top
  have hmeas_set : MeasurableSet {ω : G.edgeSet → Bool | t ≤ |f ω - I|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hmeas_f.sub_const I))
  have hreal : (G.bondMeasure p).real {ω | t ≤ |f ω - I|} =
      (bernoulliHomMeasure (Fin (Fintype.card G.edgeSet)) p).real
        {y | t ≤ |f (φ y) -
          ∫ x, f (φ x) ∂(bernoulliHomMeasure (Fin (Fintype.card G.edgeSet)) p)|} := by
    rw [← hmap, map_measureReal_apply φ.measurable hmeas_set, hint]; rfl
  have hbd_fin : ∀ (k : Fin (Fintype.card G.edgeSet))
      (y y' : Fin (Fintype.card G.edgeSet) → Bool),
      (∀ l, l ≠ k → y l = y' l) → |f (φ y) - f (φ y')| ≤ C := by
    intro k y y' hyy'
    refine hf (e k) (φ y) (φ y') fun j hj ↦ ?_
    obtain ⟨l, rfl⟩ := e.surjective j
    simpa only [φ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply] using
      hyy' l (fun h ↦ hj (congrArg e h))
  rw [hreal]
  exact azuma_hoeffding_bernoulli (Fintype.card G.edgeSet) p (fun y ↦ f (φ y)) C hbd_fin ht

/-- Azuma--Hoeffding bounded-differences inequality on bond percolation configurations
`G.edgeSet → Bool` under `G.bondMeasure p`, written in terms of `G.edgeFinset.card`. -/
theorem azuma_hoeffding_bondMeasure_edgeFinset {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (p : unitInterval) (f : (G.edgeSet → Bool) → ℝ) (C : ℝ)
    (hf : ∀ (i : G.edgeSet) (x x' : G.edgeSet → Bool),
      (∀ j, j ≠ i → x j = x' j) → |f x - f x'| ≤ C)
    {t : ℝ} (ht : 0 ≤ t) :
    (G.bondMeasure p).real
        {ω | t ≤ |f ω - ∫ x, f x ∂(G.bondMeasure p)|} ≤
      2 * Real.exp (-(t ^ 2 / (2 * C ^ 2 * (G.edgeFinset.card : ℝ)))) := by
  rw [G.edgeFinset_card]
  exact azuma_hoeffding_bondMeasure G p f C hf ht

end AuxiliaryProbability

end Papers.arxiv_2408_04599
