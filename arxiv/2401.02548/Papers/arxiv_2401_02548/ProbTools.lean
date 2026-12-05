module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dhruv Mubayi, Jacques Verstraete, "On the order of Erdős-Rogers functions", arXiv:2401.02548
(2024-01-04), https://arxiv.org/abs/2401.02548. Original paper copyright (c) 2024 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.BlockDesign.GroupDivisible
public import PaperLib.Probability.Combinatorics.SetBernoulli.Janson
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Combinatorics.LovaszLocalLemma
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Probability Tools for Erdős–Rogers Functions

This module formalizes the probabilistic tools and Janson-inequality estimates used in the
upper bound for Erdős–Rogers functions:

1. **Chernoff bounds for binomial and set-Bernoulli counts**: upper- and lower-tail multiplicative
   Chernoff bounds `Papers.arxiv_2401_02548.binomial_chernoff_gt_le`,
   `Papers.arxiv_2401_02548.binomial_chernoff_ge_le`,
   `Papers.arxiv_2401_02548.binomial_chernoff_lt_le`, and
   `Papers.arxiv_2401_02548.binomial_chernoff_le_le`, together with the binomial law
   `Papers.arxiv_2401_02548.hasLaw_card_filter_setBernoulli` and Chernoff corollaries for
   subset-filter counts under `setBer(u, p)`.
2. **Lovász local lemma**: asymmetric avoidance positivity
   `Papers.arxiv_2401_02548.lovasz_local_lemma_avoid_pos` and sample existence
   `Papers.arxiv_2401_02548.exists_forall_notMem_of_lovasz_local_lemma`.
3. **Random multipartite graphs and Janson's inequality**: `randomMultipartiteGraph` over
   `SimpleGraph.completeMultipartite`, `cliqueEdges`, clique-freeness characterization and
   measurability, the Janson expectation and correlation sums `jansonMu` and `jansonTriangle`
   matching `jansonMean` and `jansonDelta`, the appendix estimates `rho_mem_unitInterval`,
   `two_pow_two_mul_sub_three_mul_lt_jansonMu`, and `jansonTriangle_lt_jansonMu`, and the
   clique-free upper bound `randomMultipartiteGraph_cliqueFree_prob_le`.

## Main declarations

- `Papers.arxiv_2401_02548.binomial_chernoff_gt_le`,
  `Papers.arxiv_2401_02548.binomial_chernoff_ge_le`,
  `Papers.arxiv_2401_02548.binomial_chernoff_lt_le`,
  `Papers.arxiv_2401_02548.binomial_chernoff_le_le`,
  `Papers.arxiv_2401_02548.hasLaw_card_filter_setBernoulli_of_subset`,
  `Papers.arxiv_2401_02548.hasLaw_card_filter_setBernoulli`,
  `Papers.arxiv_2401_02548.setBernoulli_card_filter_gt_le`,
  `Papers.arxiv_2401_02548.setBernoulli_card_filter_ge_le`,
  `Papers.arxiv_2401_02548.setBernoulli_card_filter_lt_le`,
  `Papers.arxiv_2401_02548.setBernoulli_card_filter_le_le`: Chernoff bounds and set-Bernoulli
  subset counts.
- `Papers.arxiv_2401_02548.lovasz_local_lemma_avoid_pos`,
  `Papers.arxiv_2401_02548.exists_forall_notMem_of_lovasz_local_lemma`: Lovász local lemma.
- `Papers.arxiv_2401_02548.randomMultipartiteGraph`, `Papers.arxiv_2401_02548.cliqueEdges`,
  `Papers.arxiv_2401_02548.randomMultipartiteGraph_cliqueFree_iff`,
  `Papers.arxiv_2401_02548.setOf_cliqueFree_randomMultipartiteGraph_eq`,
  `Papers.arxiv_2401_02548.measurableSet_cliqueFree_randomMultipartiteGraph`: random `s`-partite
  graph and clique-edge encoding.
- `Papers.arxiv_2401_02548.jansonMu`, `Papers.arxiv_2401_02548.jansonTriangle`,
  `Papers.arxiv_2401_02548.jansonMu_eq_jansonMean_of_subset`,
  `Papers.arxiv_2401_02548.jansonMu_eq_jansonMean`,
  `Papers.arxiv_2401_02548.jansonTriangle_eq_jansonDelta_of_subset`,
  `Papers.arxiv_2401_02548.jansonTriangle_eq_jansonDelta`,
  `Papers.arxiv_2401_02548.rho_mem_unitInterval`,
  `Papers.arxiv_2401_02548.two_pow_two_mul_sub_three_mul_lt_jansonMu`,
  `Papers.arxiv_2401_02548.jansonTriangle_lt_jansonMu`,
  `Papers.arxiv_2401_02548.randomMultipartiteGraph_cliqueFree_prob_le_of_subset`,
  `Papers.arxiv_2401_02548.randomMultipartiteGraph_cliqueFree_prob_le`: Janson parameters,
  appendix bounds, and clique-freeness tail probability.

## Source correspondence

- `ErdosRogers-revised.tex` (`arXiv:2401.02548`):
  - Proposition `\label{chernoff}`:
    `binomial_chernoff_gt_le`, `binomial_chernoff_ge_le`, `binomial_chernoff_lt_le`,
    `binomial_chernoff_le_le`.
  - Proposition `\label{local}`:
    `lovasz_local_lemma_avoid_pos`, `exists_forall_notMem_of_lovasz_local_lemma`.
  - Proposition `\label{janson}` and Section 6 Appendix:
    `randomMultipartiteGraph`, `cliqueEdges`, `jansonMu`, `jansonTriangle`,
    `rho_mem_unitInterval`, `two_pow_two_mul_sub_three_mul_lt_jansonMu`,
    `jansonTriangle_lt_jansonMu`, `randomMultipartiteGraph_cliqueFree_prob_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_02548

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Chernoff bounds for binomial random variables and set-Bernoulli counts -/

section Chernoff

/-- **Upper-tail Chernoff bound (non-strict threshold)**: for `Z ~ Bin(n, p)` and `ε ∈ [0, 1]`,
`P((1 + ε) * (p * n) ≤ Z) ≤ exp (-(ε ^ 2 * (p * n)) / 4)`. -/
theorem binomial_chernoff_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hZ : HasLaw Z Bin(n, p) P) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    P.real {ω | (1 + ε) * ((p : ℝ) * n) ≤ (Z ω : ℝ)} ≤
      Real.exp (-(ε ^ 2 * ((p : ℝ) * n)) / 4) := by
  refine (measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial hZ hε0 hε1).trans ?_
  refine Real.exp_le_exp.mpr ?_
  have hnonneg : 0 ≤ ε ^ 2 * ((p : ℝ) * n) := by
    have hp : 0 ≤ (p : ℝ) := unitInterval.nonneg p
    positivity
  linarith

/-- **Upper-tail Chernoff bound (strict threshold)**: for `Z ~ Bin(n, p)` and `ε ∈ [0, 1]`,
`P(Z > (1 + ε) * (p * n)) ≤ exp (-(ε ^ 2 * (p * n)) / 4)`. -/
theorem binomial_chernoff_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hZ : HasLaw Z Bin(n, p) P) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    P.real {ω | (1 + ε) * ((p : ℝ) * n) < (Z ω : ℝ)} ≤
      Real.exp (-(ε ^ 2 * ((p : ℝ) * n)) / 4) := by
  have hsub : {ω | (1 + ε) * ((p : ℝ) * n) < (Z ω : ℝ)} ⊆
      {ω | (1 + ε) * ((p : ℝ) * n) ≤ (Z ω : ℝ)} := by
    simp only [Set.subset_def, Set.mem_ofPred_eq]
    exact fun _ h ↦ h.le
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (binomial_chernoff_ge_le hZ hε0 hε1)

/-- **Lower-tail Chernoff bound (non-strict threshold)**: for `Z ~ Bin(n, p)` and `ε ∈ [0, 1]`,
`P(Z ≤ (1 - ε) * (p * n)) ≤ exp (-(ε ^ 2 * (p * n)) / 2)`. -/
theorem binomial_chernoff_le_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hZ : HasLaw Z Bin(n, p) P) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    P.real {ω | (Z ω : ℝ) ≤ (1 - ε) * ((p : ℝ) * n)} ≤
      Real.exp (-(ε ^ 2 * ((p : ℝ) * n)) / 2) := by
  have halg : -((p : ℝ) * n) * ε ^ 2 / 2 = -(ε ^ 2 * ((p : ℝ) * n)) / 2 := by ring
  rcases lt_or_eq_of_le hε1 with hlt | rfl
  · have h := measureReal_le_one_sub_mul_le_exp_bennettRate_of_hasLaw_binomial hZ hε0 hlt
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have hrate := mul_le_mul_of_nonneg_left (sq_div_two_le_bennettRate_neg hε0 hlt)
      (mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n))
    linarith
  · have h := measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hZ hε0
    rwa [halg] at h

/-- **Lower-tail Chernoff bound (strict threshold)**: for `Z ~ Bin(n, p)` and `ε ∈ [0, 1]`,
`P(Z < (1 - ε) * (p * n)) ≤ exp (-(ε ^ 2 * (p * n)) / 2)`. -/
theorem binomial_chernoff_lt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hZ : HasLaw Z Bin(n, p) P) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    P.real {ω | (Z ω : ℝ) < (1 - ε) * ((p : ℝ) * n)} ≤
      Real.exp (-(ε ^ 2 * ((p : ℝ) * n)) / 2) := by
  have hsub : {ω | (Z ω : ℝ) < (1 - ε) * ((p : ℝ) * n)} ⊆
      {ω | (Z ω : ℝ) ≤ (1 - ε) * ((p : ℝ) * n)} := by
    simp only [Set.subset_def, Set.mem_ofPred_eq]
    exact fun _ h ↦ h.le
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (binomial_chernoff_le_le hZ hε0 hε1)

/-- Under `setBer(u, p)` with `(U : Set α) ⊆ u`, the count `#(U.filter (· ∈ S))` has binomial
distribution `Bin(#U, p)`. -/
theorem hasLaw_card_filter_setBernoulli_of_subset {α : Type*} {u : Set α} (U : Finset α)
    (hUu : (U : Set α) ⊆ u) (p : unitInterval) :
    HasLaw (fun S : Set α ↦ by classical exact #(U.filter (· ∈ S))) Bin(#U, p) setBer(u, p) := by
  classical
  let g : Set α → ℕ := fun S ↦ #(U.filter (· ∈ S))
  have hg_sum : g = fun S ↦ ∑ x ∈ U, if x ∈ S then 1 else 0 := by
    ext S
    simp only [g, Finset.card_eq_sum_ones, Finset.sum_filter]
  have hm_g : Measurable g := by
    rw [hg_sum]
    exact Finset.measurable_sum U fun x _ ↦
      Measurable.ite (measurableSet_mem x) measurable_const measurable_const
  have hg_ncard : g = fun S : Set α ↦ Set.ncard ((Subtype.val : U → α) ⁻¹' S) := by
    ext S
    have hbij : (U.filter (· ∈ S)).card =
        (U.attach.filter (fun x : U ↦ (x : α) ∈ S)).card := by
      refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).1⟩)
        (fun x hx ↦ ?_) (fun x _ y _ hxy ↦ ?_) (fun x hx ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_attach, true_and]
        exact (Finset.mem_filter.mp hx).2
      · exact congrArg Subtype.val hxy
      · simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hx
        exact ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx⟩, rfl⟩
    rw [show g S = (U.filter (· ∈ S)).card from rfl, hbij, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  have hmap_pre : setBer(u, p).map (Set.preimage (Subtype.val : U → α)) =
      setBer((Set.univ : Set U), p) := by
    rw [map_preimage_setBernoulli_of_injective Subtype.val_injective u p]
    congr 1
    ext x
    exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ hUu x.2⟩
  refine ⟨hm_g.aemeasurable, ?_⟩
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  have hg_comp : g = Set.ncard ∘ Set.preimage (Subtype.val : U → α) := hg_ncard
  have hcomp_eq : (setBer(u, p)).map g = (setBer((Set.univ : Set U), p)).map Set.ncard := by
    rw [hg_comp, ← Measure.map_map measurable_ncard
      (measurable_preimage_set (Subtype.val : U → α)), hmap_pre]
  rw [hcomp_eq, map_ncard_setBernoulli_real_singleton (Set.toFinite Set.univ) p k,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe, binomial_real_singleton]

/-- Under `setBer(Set.univ, p)`, the count `#(U.filter (· ∈ S))` has binomial distribution
`Bin(#U, p)`. -/
theorem hasLaw_card_filter_setBernoulli {α : Type*} (U : Finset α) (p : unitInterval) :
    HasLaw (fun S : Set α ↦ by classical exact #(U.filter (· ∈ S)))
      Bin(#U, p) setBer(Set.univ, p) :=
  hasLaw_card_filter_setBernoulli_of_subset U (Set.subset_univ _) p

/-- Upper-tail Chernoff bound (non-strict) for `#(U.filter (· ∈ S))` under `setBer(u, p)`. -/
theorem setBernoulli_card_filter_ge_le {α : Type*} {u : Set α} (U : Finset α)
    (hUu : (U : Set α) ⊆ u) (p : unitInterval) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (setBer(u, p)).real
        {S : Set α | (1 + ε) * ((p : ℝ) * #U) ≤
          ((by classical exact #(U.filter (· ∈ S)) : ℕ) : ℝ)} ≤
      Real.exp (-(ε ^ 2 * ((p : ℝ) * #U)) / 4) :=
  binomial_chernoff_ge_le (hasLaw_card_filter_setBernoulli_of_subset U hUu p) hε0 hε1

/-- Upper-tail Chernoff bound (strict) for `#(U.filter (· ∈ S))` under `setBer(u, p)`. -/
theorem setBernoulli_card_filter_gt_le {α : Type*} {u : Set α} (U : Finset α)
    (hUu : (U : Set α) ⊆ u) (p : unitInterval) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (setBer(u, p)).real
        {S : Set α | (1 + ε) * ((p : ℝ) * #U) <
          ((by classical exact #(U.filter (· ∈ S)) : ℕ) : ℝ)} ≤
      Real.exp (-(ε ^ 2 * ((p : ℝ) * #U)) / 4) :=
  binomial_chernoff_gt_le (hasLaw_card_filter_setBernoulli_of_subset U hUu p) hε0 hε1

/-- Lower-tail Chernoff bound (non-strict) for `#(U.filter (· ∈ S))` under `setBer(u, p)`. -/
theorem setBernoulli_card_filter_le_le {α : Type*} {u : Set α} (U : Finset α)
    (hUu : (U : Set α) ⊆ u) (p : unitInterval) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (setBer(u, p)).real
        {S : Set α | ((by classical exact #(U.filter (· ∈ S)) : ℕ) : ℝ) ≤
          (1 - ε) * ((p : ℝ) * #U)} ≤
      Real.exp (-(ε ^ 2 * ((p : ℝ) * #U)) / 2) :=
  binomial_chernoff_le_le (hasLaw_card_filter_setBernoulli_of_subset U hUu p) hε0 hε1

/-- Lower-tail Chernoff bound (strict) for `#(U.filter (· ∈ S))` under `setBer(u, p)`. -/
theorem setBernoulli_card_filter_lt_le {α : Type*} {u : Set α} (U : Finset α)
    (hUu : (U : Set α) ⊆ u) (p : unitInterval) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (setBer(u, p)).real
        {S : Set α | ((by classical exact #(U.filter (· ∈ S)) : ℕ) : ℝ) <
          (1 - ε) * ((p : ℝ) * #U)} ≤
      Real.exp (-(ε ^ 2 * ((p : ℝ) * #U)) / 2) :=
  binomial_chernoff_lt_le (hasLaw_card_filter_setBernoulli_of_subset U hUu p) hε0 hε1

end Chernoff

/-! ### 2. Lovász Local Lemma -/

section LovaszLocalLemma

/-- **Lovász local lemma (avoidance positivity)**: if each `A i` is independent of
`{A j | j ≠ i ∧ j ∉ J i}` and `P.real (A i) ≤ γ i * ∏ j ∈ J i, (1 - γ j)` with
`γ i ∈ [0, 1)`, then `0 < P.real (⋂ i : ι, (A i)ᶜ)`. -/
theorem lovasz_local_lemma_avoid_pos {Ω ι : Type*} [Finite ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (J : ι → Finset ι)
    (hind : ∀ i, Indep (MeasurableSpace.generateFrom {A i})
      (MeasurableSpace.generateFrom (A '' {j | j ≠ i ∧ j ∉ J i})) P)
    {γ : ι → ℝ} (hγ : ∀ i, 0 ≤ γ i ∧ γ i < 1)
    (hbound : ∀ i, P.real (A i) ≤ γ i * ∏ j ∈ J i, (1 - γ j)) :
    0 < P.real (⋂ i : ι, (A i)ᶜ) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let D : Digraph ι := ⟨fun i j ↦ j ∈ J i⟩
  have hD : IsEventDependencyDigraph D A P := ⟨hA, hind⟩
  have hA' : ∀ i ∈ (Finset.univ : Finset ι),
      P.real (A i) ≤ γ i * ∏ j ∈ D.outNeighborFinsetIn Finset.univ i, (1 - γ j) := by
    intro i _
    refine (hbound i).trans (mul_le_mul_of_nonneg_left ?_ (hγ i).1)
    exact Finset.prod_le_prod_of_subset_of_le_one₀
      (fun j hj ↦ (Digraph.mem_outNeighborFinsetIn.mp hj).2.2)
      (fun j _ ↦ sub_nonneg.mpr (hγ j).2.le)
      (fun j _ _ ↦ sub_le_self 1 (hγ j).1)
  have hpos := asymmetric_lovasz_local_lemma_pos hD (J := Finset.univ) (fun i _ ↦ hγ i) hA'
  simpa only [Finset.mem_univ, Set.iInter_true] using hpos

/-- **Lovász local lemma (sample existence)**: under the local lemma hypotheses, there exists
`ω : Ω` avoiding every `A i`. -/
theorem exists_forall_notMem_of_lovasz_local_lemma {Ω ι : Type*} [Finite ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (J : ι → Finset ι)
    (hind : ∀ i, Indep (MeasurableSpace.generateFrom {A i})
      (MeasurableSpace.generateFrom (A '' {j | j ≠ i ∧ j ∉ J i})) P)
    {γ : ι → ℝ} (hγ : ∀ i, 0 ≤ γ i ∧ γ i < 1)
    (hbound : ∀ i, P.real (A i) ≤ γ i * ∏ j ∈ J i, (1 - γ j)) :
    ∃ ω : Ω, ∀ i : ι, ω ∉ A i := by
  have hpos := lovasz_local_lemma_avoid_pos hA J hind hγ hbound
  by_contra hne
  push Not at hne
  have hempty : (⋂ i : ι, (A i)ᶜ) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_forall,
      not_not]
    exact hne ω
  rw [hempty, measureReal_empty] at hpos
  exact lt_irrefl 0 hpos

end LovaszLocalLemma

/-! ### 3. Random multipartite graphs and transversal `K_s` edge sets -/

section RandomMultipartite

/-- The subgraph of `completeMultipartite χ` formed by retaining the edges in `S : Set (Sym2 V)`.
Its adjacency is `s(u, v) ∈ S ∧ χ u ≠ χ v`. -/
def randomMultipartiteGraph {V : Type*} {s : ℕ} (χ : V → Fin s) (S : Set (Sym2 V)) :
    SimpleGraph V :=
  SimpleGraph.fromEdgeSet (S ∩ (completeMultipartite χ).edgeSet)

/-- Definitional unfolding of `randomMultipartiteGraph`. -/
theorem randomMultipartiteGraph_def {V : Type*} {s : ℕ} (χ : V → Fin s) (S : Set (Sym2 V)) :
    randomMultipartiteGraph χ S = SimpleGraph.fromEdgeSet (S ∩ (completeMultipartite χ).edgeSet) :=
  rfl

/-- Two vertices are adjacent in `randomMultipartiteGraph χ S` iff `s(u, v) ∈ S` and
`χ u ≠ χ v`. -/
@[simp, grind =]
theorem randomMultipartiteGraph_adj {V : Type*} {s : ℕ} (χ : V → Fin s) (S : Set (Sym2 V))
    (u v : V) :
    (randomMultipartiteGraph χ S).Adj u v ↔ s(u, v) ∈ S ∧ χ u ≠ χ v := by
  rw [randomMultipartiteGraph_def, fromEdgeSet_adj, Set.mem_inter_iff, mem_edgeSet,
    completeMultipartite_adj]
  exact ⟨fun ⟨⟨hS, hχ⟩, _⟩ ↦ ⟨hS, hχ⟩, fun ⟨hS, hχ⟩ ↦ ⟨⟨hS, hχ⟩, fun h ↦ hχ (congrArg χ h)⟩⟩

/-- `randomMultipartiteGraph χ S` is a spanning subgraph of `completeMultipartite χ`. -/
theorem randomMultipartiteGraph_le {V : Type*} {s : ℕ} (χ : V → Fin s) (S : Set (Sym2 V)) :
    randomMultipartiteGraph χ S ≤ completeMultipartite χ := fun _ _ h ↦
  (randomMultipartiteGraph_adj χ S _ _).mp h |>.2

/-- The edge set of `randomMultipartiteGraph χ S` is `S ∩ (completeMultipartite χ).edgeSet`. -/
@[simp]
theorem edgeSet_randomMultipartiteGraph {V : Type*} {s : ℕ} (χ : V → Fin s) (S : Set (Sym2 V)) :
    (randomMultipartiteGraph χ S).edgeSet = S ∩ (completeMultipartite χ).edgeSet :=
  edgeSet_fromEdgeSet_of_subset Set.inter_subset_right

/-- Selecting one vertex per color class of `χ : V → Fin s` gives an injective map `Fin s → V`.
-/
theorem fiberSection_injective {V : Type*} {s : ℕ} {χ : V → Fin s}
    (f : ∀ i : Fin s, {v : V // χ v = i}) :
    Function.Injective (fun i : Fin s ↦ (f i).1) := fun i j hij ↦ by
  have hi : χ (f i).1 = i := (f i).2
  have hj : χ (f j).1 = j := (f j).2
  dsimp only at hij
  rw [hij] at hi
  exact hi.symm.trans hj

/-- The finset of `s.choose 2` edges in the transversal `K_s` selected by `f`, one vertex per
color class of `χ : V → Fin s`. -/
def cliqueEdges {V : Type*} {s : ℕ} (χ : V → Fin s) (f : ∀ i : Fin s, {v : V // χ v = i}) :
    Finset (Sym2 V) :=
  ((Finset.univ : Finset (Sym2 (Fin s))).filter (¬ ·.IsDiag)).map
    ⟨Sym2.map (fun i ↦ (f i).1), Sym2.map.injective (fiberSection_injective f)⟩

/-- Definitional unfolding of `SimpleGraph.cliqueEdges`. -/
theorem cliqueEdges_def {V : Type*} {s : ℕ} (χ : V → Fin s)
    (f : ∀ i : Fin s, {v : V // χ v = i}) :
    cliqueEdges χ f = ((Finset.univ : Finset (Sym2 (Fin s))).filter (¬ ·.IsDiag)).map
      ⟨Sym2.map (fun i ↦ (f i).1), Sym2.map.injective (fiberSection_injective f)⟩ := rfl

/-- Membership in `cliqueEdges χ f` holds iff `e` joins two distinct color classes under `f`. -/
@[simp, grind =]
theorem mem_cliqueEdges_iff {V : Type*} {s : ℕ} {χ : V → Fin s}
    {f : ∀ i : Fin s, {v : V // χ v = i}} {e : Sym2 V} :
    e ∈ cliqueEdges χ f ↔ ∃ i j : Fin s, i ≠ j ∧ e = s((f i).1, (f j).1) := by
  rw [cliqueEdges_def, Finset.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    induction p using Sym2.inductionOn with
    | _ i j =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at hp
      exact ⟨i, j, hp, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    refine ⟨s(i, j), ?_, rfl⟩
    simp [Sym2.mk_isDiag_iff, hij]

/-- Every transversal clique edge set `cliqueEdges χ f` has `s.choose 2` edges. -/
@[simp]
theorem card_cliqueEdges {V : Type*} {s : ℕ} (χ : V → Fin s)
    (f : ∀ i : Fin s, {v : V // χ v = i}) :
    #(cliqueEdges χ f) = s.choose 2 := by
  rw [cliqueEdges_def, Finset.card_map,
    ← Fintype.card_of_subtype ((Finset.univ : Finset (Sym2 (Fin s))).filter (¬ ·.IsDiag))
      (p := fun x ↦ ¬ x.IsDiag) (fun _ ↦ by simp),
    Sym2.card_subtype_not_diag, Fintype.card_fin]

/-- Every edge of `cliqueEdges χ f` lies in `(completeMultipartite χ).edgeSet`. -/
theorem cliqueEdges_coe_subset_edgeSet {V : Type*} {s : ℕ} (χ : V → Fin s)
    (f : ∀ i : Fin s, {v : V // χ v = i}) :
    (cliqueEdges χ f : Set (Sym2 V)) ⊆ (completeMultipartite χ).edgeSet := by
  intro e he
  rcases mem_cliqueEdges_iff.mp (Finset.mem_coe.mp he) with ⟨i, j, hij, rfl⟩
  rw [mem_edgeSet, completeMultipartite_adj, (f i).2, (f j).2]
  exact hij

/-- An edge lies in both `cliqueEdges χ f` and `cliqueEdges χ g` iff it joins two distinct colors
`i ≠ j` on which `f` and `g` agree. -/
theorem mem_cliqueEdges_inter_iff {V : Type*} {s : ℕ} {χ : V → Fin s}
    {f g : ∀ i : Fin s, {v : V // χ v = i}} {e : Sym2 V} :
    e ∈ cliqueEdges χ f ∧ e ∈ cliqueEdges χ g ↔
      ∃ i j : Fin s, i ≠ j ∧ f i = g i ∧ f j = g j ∧ e = s((f i).1, (f j).1) := by
  constructor
  · rintro ⟨hf, hg⟩
    rcases mem_cliqueEdges_iff.mp hf with ⟨i₁, i₂, hi, rfl⟩
    rcases mem_cliqueEdges_iff.mp hg with ⟨j₁, j₂, _, h_eq⟩
    rw [Sym2.eq_iff] at h_eq
    rcases h_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hij1 : i₁ = j₁ := by
        have ha := (f i₁).2; have hb := (g j₁).2; rw [h1] at ha; exact ha.symm.trans hb
      have hij2 : i₂ = j₂ := by
        have ha := (f i₂).2; have hb := (g j₂).2; rw [h2] at ha; exact ha.symm.trans hb
      subst hij1 hij2
      exact ⟨i₁, i₂, hi, Subtype.ext h1, Subtype.ext h2, rfl⟩
    · have hij1 : i₁ = j₂ := by
        have ha := (f i₁).2; have hb := (g j₂).2; rw [h1] at ha; exact ha.symm.trans hb
      have hij2 : i₂ = j₁ := by
        have ha := (f i₂).2; have hb := (g j₁).2; rw [h2] at ha; exact ha.symm.trans hb
      subst hij1 hij2
      exact ⟨i₁, i₂, hi, Subtype.ext h1, Subtype.ext h2, rfl⟩
  · rintro ⟨i, j, hij, hfi, hfj, rfl⟩
    refine ⟨mem_cliqueEdges_iff.mpr ⟨i, j, hij, rfl⟩,
      mem_cliqueEdges_iff.mpr ⟨i, j, hij, ?_⟩⟩
    rw [hfi, hfj]

/-- Two transversal cliques share an edge iff `f` and `g` agree on at least two color classes. -/
theorem disjoint_cliqueEdges_iff {V : Type*} {s : ℕ} {χ : V → Fin s}
    {f g : ∀ i : Fin s, {v : V // χ v = i}} :
    Disjoint (cliqueEdges χ f) (cliqueEdges χ g) ↔
      (by classical exact #(Finset.univ.filter (fun i ↦ f i = g i))) ≤ 1 := by
  classical
  let S : Finset (Fin s) := Finset.univ.filter (fun i ↦ f i = g i)
  change Disjoint (cliqueEdges χ f) (cliqueEdges χ g) ↔ #S ≤ 1
  rw [Finset.disjoint_left, ← not_lt, Finset.one_lt_card_iff]
  constructor
  · rintro h ⟨i, j, hi, hj, hij⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hmem : s((f i).1, (f j).1) ∈ cliqueEdges χ f ∧
        s((f i).1, (f j).1) ∈ cliqueEdges χ g :=
      mem_cliqueEdges_inter_iff.mpr ⟨i, j, hij, hi, hj, rfl⟩
    exact h hmem.1 hmem.2
  · intro h e hef heg
    rcases mem_cliqueEdges_inter_iff.mp ⟨hef, heg⟩ with ⟨i, j, hij, hfi, hfj, _⟩
    exact h ⟨i, j, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfi⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfj⟩, hij⟩

/-- The intersection of `cliqueEdges χ f` and `cliqueEdges χ g` has size `(#S).choose 2`, where
`S = {i | f i = g i}`. -/
theorem card_cliqueEdges_inter {V : Type*} {s : ℕ} {χ : V → Fin s}
    (f g : ∀ i : Fin s, {v : V // χ v = i}) :
    (by classical exact #(cliqueEdges χ f ∩ cliqueEdges χ g)) =
      Nat.choose (by classical exact #(Finset.univ.filter (fun i ↦ f i = g i))) 2 := by
  classical
  let S : Finset (Fin s) := Finset.univ.filter (fun i ↦ f i = g i)
  have heq : cliqueEdges χ f ∩ cliqueEdges χ g =
      (S.offDiag.image Sym2.mk.uncurry).map
        ⟨Sym2.map (fun i ↦ (f i).1), Sym2.map.injective (fiberSection_injective f)⟩ := by
    ext e
    simp only [Finset.mem_inter, mem_cliqueEdges_inter_iff, Finset.mem_map, Finset.mem_image,
      Finset.mem_offDiag, Function.Embedding.coeFn_mk, Prod.exists]
    constructor
    · rintro ⟨i, j, hij, hfi, hfj, rfl⟩
      exact ⟨s(i, j), ⟨i, j, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfi⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfj⟩, hij⟩, rfl⟩, rfl⟩
    · rintro ⟨p, ⟨i, j, ⟨hi, hj, hij⟩, rfl⟩, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact ⟨i, j, hij, hi, hj, rfl⟩
  change #(cliqueEdges χ f ∩ cliqueEdges χ g) = (#S).choose 2
  rw [heq, Finset.card_map, Sym2.card_image_offDiag]

/-- The union of `cliqueEdges χ f` and `cliqueEdges χ g` has size `2 * s.choose 2 - (#S).choose 2`,
where `S = {i | f i = g i}`. -/
theorem card_cliqueEdges_union {V : Type*} {s : ℕ} {χ : V → Fin s}
    (f g : ∀ i : Fin s, {v : V // χ v = i}) :
    (by classical exact #(cliqueEdges χ f ∪ cliqueEdges χ g)) =
      2 * s.choose 2 -
        Nat.choose (by classical exact #(Finset.univ.filter (fun i ↦ f i = g i))) 2 := by
  classical
  have hsum := Finset.card_union_add_card_inter (cliqueEdges χ f) (cliqueEdges χ g)
  have hinter : #(cliqueEdges χ f ∩ cliqueEdges χ g) =
      (#(Finset.univ.filter (fun i ↦ f i = g i))).choose 2 := card_cliqueEdges_inter f g
  rw [card_cliqueEdges, card_cliqueEdges, hinter] at hsum
  change #(cliqueEdges χ f ∪ cliqueEdges χ g) =
    2 * s.choose 2 - (#(Finset.univ.filter (fun i ↦ f i = g i))).choose 2
  omega

/-- `randomMultipartiteGraph χ S` is `K_s`-free iff no transversal clique edge set
`cliqueEdges χ f` is contained in `S`. -/
theorem randomMultipartiteGraph_cliqueFree_iff {V : Type*} {s : ℕ} (χ : V → Fin s)
    (S : Set (Sym2 V)) :
    (randomMultipartiteGraph χ S).CliqueFree s ↔
      ∀ f : (∀ i : Fin s, {v : V // χ v = i}), ¬ ((cliqueEdges χ f : Set (Sym2 V)) ⊆ S) := by
  constructor
  · intro hfree f hf
    let emb : Fin s ↪ V := ⟨fun i ↦ (f i).1, fiberSection_injective f⟩
    let t : Finset V := Finset.univ.map emb
    have ht_card : #t = s := by simp [t]
    have ht_clique : (randomMultipartiteGraph χ S).IsClique (t : Set V) := by
      intro u hu v hv huv
      simp only [t, Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range,
        Function.Embedding.coeFn_mk, emb] at hu hv
      rcases hu with ⟨i, rfl⟩
      rcases hv with ⟨j, rfl⟩
      have hij : i ≠ j := fun h ↦ huv (by rw [h])
      rw [randomMultipartiteGraph_adj, (f i).2, (f j).2]
      refine ⟨hf ?_, hij⟩
      exact Finset.mem_coe.mpr (mem_cliqueEdges_iff.mpr ⟨i, j, hij, rfl⟩)
    exact hfree t ⟨ht_clique, ht_card⟩
  · intro hno t ht
    have hinj : Function.Injective (fun x : t ↦ χ x.1) := by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
      by_contra hne
      have hadj : (randomMultipartiteGraph χ S).Adj u v :=
        ht.isClique hu hv (fun h ↦ hne (Subtype.ext h))
      exact ((randomMultipartiteGraph_adj χ S u v).mp hadj).2 huv
    have hcard : Fintype.card t = Fintype.card (Fin s) := by
      rw [Fintype.card_coe, ht.card_eq, Fintype.card_fin]
    have hbij : Function.Bijective (fun x : t ↦ χ x.1) :=
      (Fintype.bijective_iff_injective_and_card (fun x : t ↦ χ x.1)).mpr ⟨hinj, hcard⟩
    let e : t ≃ Fin s := Equiv.ofBijective (fun x : t ↦ χ x.1) hbij
    let f : ∀ i : Fin s, {v : V // χ v = i} := fun i ↦ ⟨(e.symm i).1, e.apply_symm_apply i⟩
    refine hno f ?_
    intro edge hedge
    rcases mem_cliqueEdges_iff.mp (Finset.mem_coe.mp hedge) with ⟨i, j, hij, rfl⟩
    have hne_vert : (f i).1 ≠ (f j).1 := (fiberSection_injective f).ne hij
    have hadj : (randomMultipartiteGraph χ S).Adj (f i).1 (f j).1 :=
      ht.isClique (e.symm i).2 (e.symm j).2 hne_vert
    exact ((randomMultipartiteGraph_adj χ S _ _).mp hadj).1

/-- Representation of the `CliqueFree s` event as the intersection of complements of transversal
clique-inclusion cylinders. -/
theorem setOf_cliqueFree_randomMultipartiteGraph_eq {V : Type*} {s : ℕ} (χ : V → Fin s) :
    {S : Set (Sym2 V) | (randomMultipartiteGraph χ S).CliqueFree s} =
      ⋂ f : (∀ i : Fin s, {v : V // χ v = i}),
        {S : Set (Sym2 V) | (cliqueEdges χ f : Set (Sym2 V)) ⊆ S}ᶜ := by
  ext S
  simp [randomMultipartiteGraph_cliqueFree_iff]

/-- On a countable vertex type, `{S | (randomMultipartiteGraph χ S).CliqueFree s}` is
measurable in `Set (Sym2 V)`. -/
theorem measurableSet_cliqueFree_randomMultipartiteGraph {V : Type*} [Countable V] {s : ℕ}
    (χ : V → Fin s) :
    MeasurableSet {S : Set (Sym2 V) | (randomMultipartiteGraph χ S).CliqueFree s} := by
  rw [setOf_cliqueFree_randomMultipartiteGraph_eq]
  exact MeasurableSet.iInter fun f ↦ (measurableSet_subset_finset (cliqueEdges χ f)).compl

end RandomMultipartite

/-! ### 4. Janson parameters, appendix bounds, and Proposition 2 -/

section JansonParameters

/-- Expected number of transversal `s`-cliques `μ(χ) = ρ ^ choose s 2 * ∏ i, |Y_i|` in
`randomMultipartiteGraph χ S`. -/
noncomputable def jansonMu {V : Type*} [Fintype V] {s : ℕ} (χ : V → Fin s) (ρ : ℝ) : ℝ :=
  ρ ^ s.choose 2 * ∏ i : Fin s, (Fintype.card {v : V // χ v = i} : ℝ)

/-- Definitional unfolding of `jansonMu`. -/
theorem jansonMu_def {V : Type*} [Fintype V] {s : ℕ} (χ : V → Fin s) (ρ : ℝ) :
    jansonMu χ ρ = ρ ^ s.choose 2 * ∏ i : Fin s, (Fintype.card {v : V // χ v = i} : ℝ) := rfl

/-- `jansonMu χ ρ` is nonnegative whenever `0 ≤ ρ`. -/
theorem jansonMu_nonneg {V : Type*} [Fintype V] {s : ℕ} (χ : V → Fin s) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    0 ≤ jansonMu χ ρ :=
  mul_nonneg (pow_nonneg hρ _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Pairwise correlation parameter `Δ(χ)` for overlapping transversal `s`-cliques in
`randomMultipartiteGraph χ S`. -/
noncomputable def jansonTriangle {V : Type*} [Fintype V] {s : ℕ}
    (χ : V → Fin s) (ρ : ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin s))).filter (fun S ↦ 2 ≤ #S ∧ #S ≤ s - 1),
    ρ ^ (2 * s.choose 2 - (#S).choose 2) *
      (∏ i ∈ S, (Fintype.card {v : V // χ v = i} : ℝ)) *
      (∏ j ∈ Sᶜ, (Fintype.card {v : V // χ v = j} : ℝ) *
        ((Fintype.card {v : V // χ v = j} : ℝ) - 1))

/-- Definitional unfolding of `jansonTriangle`. -/
theorem jansonTriangle_def {V : Type*} [Fintype V] {s : ℕ} (χ : V → Fin s) (ρ : ℝ) :
    jansonTriangle χ ρ =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin s))).filter (fun S ↦ 2 ≤ #S ∧ #S ≤ s - 1),
        ρ ^ (2 * s.choose 2 - (#S).choose 2) *
          (∏ i ∈ S, (Fintype.card {v : V // χ v = i} : ℝ)) *
          (∏ j ∈ Sᶜ, (Fintype.card {v : V // χ v = j} : ℝ) *
            ((Fintype.card {v : V // χ v = j} : ℝ) - 1)) := rfl

private lemma natCast_mul_natCast_sub_one_nonneg (m : ℕ) :
    0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
  rcases m with _ | m
  · simp
  · have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hm)

/-- `jansonTriangle χ ρ` is nonnegative whenever `0 ≤ ρ`. -/
theorem jansonTriangle_nonneg {V : Type*} [Fintype V] {s : ℕ} (χ : V → Fin s) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    0 ≤ jansonTriangle χ ρ := by
  rw [jansonTriangle_def]
  refine Finset.sum_nonneg fun S _ ↦ ?_
  exact mul_nonneg (mul_nonneg (pow_nonneg hρ _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))
    (Finset.prod_nonneg fun j _ ↦ natCast_mul_natCast_sub_one_nonneg _)

/-- Equivalent factored form of `jansonTriangle` pulling out `∏ i : Fin s, |Y_i|`. -/
theorem jansonTriangle_eq_prod_univ {V : Type*} [Fintype V] {s : ℕ} (χ : V → Fin s) (ρ : ℝ) :
    jansonTriangle χ ρ =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin s))).filter (fun S ↦ 2 ≤ #S ∧ #S ≤ s - 1),
        ρ ^ (2 * s.choose 2 - (#S).choose 2) *
          (∏ i : Fin s, (Fintype.card {v : V // χ v = i} : ℝ)) *
          (∏ j ∈ Sᶜ, ((Fintype.card {v : V // χ v = j} : ℝ) - 1)) := by
  rw [jansonTriangle_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsplit : (∏ i : Fin s, (Fintype.card {v : V // χ v = i} : ℝ)) =
      (∏ i ∈ S, (Fintype.card {v : V // χ v = i} : ℝ)) *
        (∏ j ∈ Sᶜ, (Fintype.card {v : V // χ v = j} : ℝ)) := by
    rw [mul_comm, Finset.prod_compl_mul_prod S]
  rw [hsplit, Finset.prod_mul_distrib]
  ring

/-- `jansonMu χ (ρ : ℝ)` equals `jansonMean u ρ Finset.univ (cliqueEdges χ)` whenever
`(SimpleGraph.completeMultipartite χ).edgeSet ⊆ u`. -/
theorem jansonMu_eq_jansonMean_of_subset {V : Type*} [Fintype V] {s : ℕ} (χ : V → Fin s)
    {u : Set (Sym2 V)} (hu : (SimpleGraph.completeMultipartite χ).edgeSet ⊆ u)
    (ρ : unitInterval) :
    jansonMu χ (ρ : ℝ) = jansonMean u ρ Finset.univ (cliqueEdges χ) := by
  rw [jansonMean_eq_sum_pow ρ (fun f _ ↦ (cliqueEdges_coe_subset_edgeSet χ f).trans hu)]
  simp only [card_cliqueEdges, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_pi, Nat.cast_prod, jansonMu_def]
  ring

/-- `jansonMu χ (ρ : ℝ)` equals `jansonMean` on `(SimpleGraph.completeMultipartite χ).edgeSet`. -/
theorem jansonMu_eq_jansonMean {V : Type*} [Fintype V] {s : ℕ} (χ : V → Fin s)
    (ρ : unitInterval) :
    jansonMu χ (ρ : ℝ) =
      jansonMean (SimpleGraph.completeMultipartite χ).edgeSet ρ Finset.univ (cliqueEdges χ) :=
  jansonMu_eq_jansonMean_of_subset χ Set.Subset.rfl ρ

private def fiberAgreementEquiv {V : Type*} {s : ℕ} (χ : V → Fin s) (S : Finset (Fin s)) :
    {p : (∀ i : Fin s, {v : V // χ v = i}) × (∀ i : Fin s, {v : V // χ v = i}) //
      (by classical exact Finset.univ.filter (fun i ↦ p.1 i = p.2 i)) = S} ≃
    (∀ i : ↥S, {v : V // χ v = i.1}) ×
      (∀ j : ↥(Sᶜ), {q : {v : V // χ v = j.1} × {v : V // χ v = j.1} // q.1 ≠ q.2}) where
  toFun p :=
    (fun i ↦ p.1.1 i.1, fun j ↦ ⟨(p.1.1 j.1, p.1.2 j.1), fun heq ↦ by
      let jv : Fin s := j.1
      have hj_not : jv ∉ S := Finset.mem_compl.mp j.2
      rw [← p.2] at hj_not
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj_not
      exact hj_not heq⟩)
  invFun q :=
    ⟨(fun i ↦ if hi : i ∈ S then q.1 ⟨i, hi⟩ else (q.2 ⟨i, Finset.mem_compl.mpr hi⟩).1.1,
      fun i ↦ if hi : i ∈ S then q.1 ⟨i, hi⟩ else (q.2 ⟨i, Finset.mem_compl.mpr hi⟩).1.2), by
      classical
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, (q.2 ⟨i, Finset.mem_compl.mpr hi⟩).2]⟩
  left_inv p := by
    rcases p with ⟨⟨f, g⟩, hS⟩
    refine Subtype.ext (Prod.ext ?_ ?_) <;> ext i
    · by_cases hi : i ∈ S <;> simp [hi]
    · by_cases hi : i ∈ S
      · have hmem := hi
        rw [← hS] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        simp [hi, hmem]
      · simp [hi]
  right_inv q := by
    rcases q with ⟨q₁, q₂⟩
    refine Prod.ext ?_ ?_
    · ext ⟨i, hi⟩; simp [hi]
    · ext ⟨j, hj⟩
      · have hnot : j ∉ S := Finset.mem_compl.mp hj
        simp [hnot]
      · have hnot : j ∉ S := Finset.mem_compl.mp hj
        simp [hnot]

private lemma card_ne_pair_subtype {α : Type*} [Fintype α] [DecidableEq α] :
    ((Fintype.card {q : α × α // q.1 ≠ q.2} : ℕ) : ℝ) =
      (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) := by
  have hadd := Fintype.card_subtype_compl (fun q : α × α ↦ q.1 = q.2)
  have hdiag : Fintype.card {q : α × α // q.1 = q.2} = Fintype.card α :=
    Fintype.card_congr
      { toFun := fun q ↦ q.1.1
        invFun := fun a ↦ ⟨(a, a), rfl⟩
        left_inv := fun q ↦ Subtype.ext (Prod.ext rfl q.2)
        right_inv := fun _ ↦ rfl }
  rw [Fintype.card_prod, hdiag] at hadd
  have hle : Fintype.card α ≤ Fintype.card α * Fintype.card α := Nat.le_mul_self _
  have hsub : Fintype.card {q : α × α // q.1 ≠ q.2} =
      Fintype.card α * Fintype.card α - Fintype.card α := by omega
  rw [hsub, Nat.cast_sub hle, Nat.cast_mul]
  ring

/-- `jansonTriangle χ (ρ : ℝ)` equals `jansonDelta u ρ Finset.univ (cliqueEdges χ)` whenever
`(SimpleGraph.completeMultipartite χ).edgeSet ⊆ u`. -/
theorem jansonTriangle_eq_jansonDelta_of_subset {V : Type*} [Fintype V] {s : ℕ} (χ : V → Fin s)
    {u : Set (Sym2 V)} (hu : (SimpleGraph.completeMultipartite χ).edgeSet ⊆ u)
    (ρ : unitInterval) :
    jansonTriangle χ (ρ : ℝ) = jansonDelta u ρ Finset.univ (cliqueEdges χ) := by
  classical
  have hsub : ∀ f ∈ (Finset.univ : Finset (∀ i : Fin s, {v : V // χ v = i})),
      (cliqueEdges χ f : Set (Sym2 V)) ⊆ u := fun f _ ↦
    (cliqueEdges_coe_subset_edgeSet χ f).trans hu
  rw [jansonDelta_eq_sum_pow ρ hsub]
  let eqSet : (∀ i : Fin s, {v : V // χ v = i}) → (∀ i : Fin s, {v : V // χ v = i}) →
      Finset (Fin s) := fun f g ↦ Finset.univ.filter (fun i ↦ f i = g i)
  have hterm : ∀ f g : (∀ i : Fin s, {v : V // χ v = i}),
      (if g ≠ f ∧ ¬ Disjoint (cliqueEdges χ f) (cliqueEdges χ g)
        then (ρ : ℝ) ^ #(cliqueEdges χ f ∪ cliqueEdges χ g) else 0) =
      if 2 ≤ #(eqSet f g) ∧ #(eqSet f g) ≤ s - 1
        then (ρ : ℝ) ^ (2 * s.choose 2 - (#(eqSet f g)).choose 2) else 0 := by
    intro f g
    have hdisj : ¬ Disjoint (cliqueEdges χ f) (cliqueEdges χ g) ↔
        2 ≤ #(eqSet f g) := by
      rw [disjoint_cliqueEdges_iff, not_le]
      exact Nat.succ_le_iff
    have hle_s : #(eqSet f g) ≤ s := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (eqSet f g)
    have h_eq_s : #(eqSet f g) = s ↔ g = f := by
      have h1 : #(eqSet f g) = #(Finset.univ : Finset (Fin s)) ↔
          ∀ i ∈ (Finset.univ : Finset (Fin s)), f i = g i := Finset.card_filter_eq_iff
      rw [Finset.card_univ, Fintype.card_fin] at h1
      rw [h1]
      exact ⟨fun h ↦ funext fun i ↦ (h i (Finset.mem_univ i)).symm,
        fun h i _ ↦ (congrFun h i).symm⟩
    have hcond : (g ≠ f ∧ ¬ Disjoint (cliqueEdges χ f) (cliqueEdges χ g)) ↔
        (2 ≤ #(eqSet f g) ∧ #(eqSet f g) ≤ s - 1) := by
      rw [hdisj]
      constructor
      · rintro ⟨hgf, h2⟩
        have hlt : #(eqSet f g) < s := lt_of_le_of_ne hle_s (mt h_eq_s.mp hgf)
        exact ⟨h2, by omega⟩
      · rintro ⟨h2, hle⟩
        have hne_s : #(eqSet f g) ≠ s := by omega
        exact ⟨mt h_eq_s.mpr hne_s, h2⟩
    have hunion : #(cliqueEdges χ f ∪ cliqueEdges χ g) =
        2 * s.choose 2 - (#(eqSet f g)).choose 2 := card_cliqueEdges_union f g
    exact ite_congr (propext hcond) (fun _ ↦ by rw [hunion]) (fun _ ↦ rfl)
  let Sfam : Finset (Finset (Fin s)) :=
    (Finset.univ : Finset (Finset (Fin s))).filter (fun S ↦ 2 ≤ #S ∧ #S ≤ s - 1)
  have hsplit : (∑ p : (∀ i : Fin s, {v : V // χ v = i}) × (∀ i : Fin s, {v : V // χ v = i}),
      if 2 ≤ #(eqSet p.1 p.2) ∧ #(eqSet p.1 p.2) ≤ s - 1
        then (ρ : ℝ) ^ (2 * s.choose 2 - (#(eqSet p.1 p.2)).choose 2) else 0) =
      ∑ S ∈ Sfam, ∑ p ∈ (Finset.univ :
          Finset ((∀ i : Fin s, {v : V // χ v = i}) × (∀ i : Fin s, {v : V // χ v = i}))).filter
            (fun p ↦ eqSet p.1 p.2 = S),
        (ρ : ℝ) ^ (2 * s.choose 2 - (#S).choose 2) := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset ((∀ i : Fin s, {v : V // χ v = i}) × _))
      (fun p ↦ eqSet p.1 p.2)]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hS : 2 ≤ #S ∧ #S ≤ s - 1
    · simp only [hS, and_self, ↓reduceIte]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
      simp only [hS, and_self, ↓reduceIte]
    · simp only [hS, ↓reduceIte]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
      simp only [hS, ↓reduceIte]
  have htri : jansonTriangle χ (ρ : ℝ) =
      ∑ p : (∀ i : Fin s, {v : V // χ v = i}) × (∀ i : Fin s, {v : V // χ v = i}),
        if 2 ≤ #(eqSet p.1 p.2) ∧ #(eqSet p.1 p.2) ≤ s - 1
          then (ρ : ℝ) ^ (2 * s.choose 2 - (#(eqSet p.1 p.2)).choose 2) else 0 := by
    rw [hsplit, jansonTriangle_def]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul,
      ← Fintype.card_of_subtype ((Finset.univ :
          Finset ((∀ i : Fin s, {v : V // χ v = i}) ×
            (∀ i : Fin s, {v : V // χ v = i}))).filter
        (fun p ↦ eqSet p.1 p.2 = S)) (p := fun p ↦ eqSet p.1 p.2 = S) (fun _ ↦ by simp)]
    have hcard_eq : ((Fintype.card {p : (∀ i : Fin s, {v : V // χ v = i}) ×
          (∀ i : Fin s, {v : V // χ v = i}) // eqSet p.1 p.2 = S} : ℕ) : ℝ) =
        (∏ i ∈ S, (Fintype.card {v : V // χ v = i} : ℝ)) *
          (∏ j ∈ Sᶜ, (Fintype.card {v : V // χ v = j} : ℝ) *
            ((Fintype.card {v : V // χ v = j} : ℝ) - 1)) := by
      rw [Fintype.card_congr (fiberAgreementEquiv χ S), Fintype.card_prod, Nat.cast_mul,
        Fintype.card_pi, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod]
      congr 1
      · exact Finset.prod_coe_sort S (fun i ↦ (Fintype.card {v : V // χ v = i} : ℝ))
      · rw [Finset.prod_coe_sort Sᶜ
          (fun j ↦ (Fintype.card {q : {v : V // χ v = j} × {v : V // χ v = j} // q.1 ≠ q.2} : ℝ))]
        exact Finset.prod_congr rfl fun j _ ↦ card_ne_pair_subtype
    rw [hcard_eq]
    ring
  rw [htri, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
  convert (hterm f g).symm

/-- `jansonTriangle χ (ρ : ℝ)` equals `jansonDelta` on
`(SimpleGraph.completeMultipartite χ).edgeSet`. -/
theorem jansonTriangle_eq_jansonDelta {V : Type*} [Fintype V] {s : ℕ} (χ : V → Fin s)
    (ρ : unitInterval) :
    jansonTriangle χ (ρ : ℝ) =
      jansonDelta (SimpleGraph.completeMultipartite χ).edgeSet ρ Finset.univ (cliqueEdges χ) :=
  jansonTriangle_eq_jansonDelta_of_subset χ Set.Subset.rfl ρ

end JansonParameters

/-! ### 5. Section 6 Appendix estimates and Proposition 2 -/

section AppendixAndProposition2

private lemma eight_mul_lt_two_pow_four_mul {s : ℕ} (hs : 3 ≤ s) : 8 * s < 2 ^ (4 * s) := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 8 ≤ 2 ^ (4 * k) := le_of_lt (lt_of_le_of_lt (by omega) ih)
    calc
      8 * (k + 1) = 8 * k + 8 := by ring
      _ < 2 ^ (4 * k) + 2 ^ (4 * k) := by omega
      _ ≤ 2 ^ 4 * 2 ^ (4 * k) := by omega
      _ = 2 ^ (4 * (k + 1)) := by rw [← pow_add]; congr 1; omega

private lemma eight_mul_lt_two_pow_40_mul {s : ℕ} (hs : 3 ≤ s) : 8 * s < 2 ^ (40 * s) :=
  (eight_mul_lt_two_pow_four_mul hs).trans_le
    (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- For `s ≥ 3` and `n ≥ 2 ^ (40 * s)`, the edge probability `(8 * s / n) ^ (2 / s)` belongs to
`[0, 1]`. -/
theorem rho_mem_unitInterval {s n : ℕ} (hs : 3 ≤ s) (hn : 2 ^ (40 * s) ≤ n) :
    (8 * (s : ℝ) / n) ^ ((2 : ℝ) / s) ∈ Set.Icc (0 : ℝ) 1 := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have h8s_lt_n : (8 * s : ℕ) < n := (eight_mul_lt_two_pow_40_mul hs).trans_le hn
  have h8s_lt_nr : 8 * (s : ℝ) < n := by exact_mod_cast h8s_lt_n
  have hn_pos : (0 : ℝ) < n := by linarith
  have hbase_nonneg : 0 ≤ 8 * (s : ℝ) / n := by positivity
  have hbase_le : 8 * (s : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr h8s_lt_nr.le
  refine ⟨Real.rpow_nonneg hbase_nonneg _, ?_⟩
  exact Real.rpow_le_one hbase_nonneg hbase_le (by positivity)

private lemma prod_add_ge_pow_mul_add {ι : Type*} (t : Finset ι) (ht : t.Nonempty)
    {a : ℝ} (ha : 0 ≤ a) (x : ι → ℝ) (hx : ∀ i ∈ t, 0 ≤ x i) :
    a ^ (#t - 1) * (a + ∑ i ∈ t, x i) ≤ ∏ i ∈ t, (a + x i) := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons j t hj htne ih =>
    have hjx : 0 ≤ x j := hx j (Finset.mem_cons_self j t)
    have htx : ∀ i ∈ t, 0 ≤ x i := fun i hi ↦ hx i (Finset.mem_cons_of_mem hi)
    have ih' := ih htx
    have hcard_pos : 1 ≤ #t := Finset.one_le_card.mpr htne
    have hsum_nonneg : 0 ≤ ∑ i ∈ t, x i := Finset.sum_nonneg htx
    rw [Finset.card_cons, Nat.add_sub_cancel, Finset.sum_cons, Finset.prod_cons]
    have hmul : (a + x j) * (a ^ (#t - 1) * (a + ∑ i ∈ t, x i)) ≤
        (a + x j) * ∏ i ∈ t, (a + x i) :=
      mul_le_mul_of_nonneg_left ih' (add_nonneg ha hjx)
    refine le_trans ?_ hmul
    have hpow : a ^ #t = a ^ (#t - 1) * a := by
      conv_lhs => rw [← Nat.sub_add_cancel hcard_pos, pow_succ]
    rw [hpow]
    have hnonneg_extra : 0 ≤ x j * a ^ (#t - 1) * ∑ i ∈ t, x i := by positivity
    linarith

private lemma sum_colorClassCard {V : Type*} [Fintype V] {s : ℕ} (χ : V → Fin s) :
    ∑ i : Fin s, (Fintype.card {v : V // χ v = i} : ℝ) = Fintype.card V := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv χ)
  rw [Fintype.card_sigma] at h
  exact_mod_cast h

/-- **Lower bound on `jansonMu`**: for `s ≥ 3`, `n ≥ 2 ^ (40 * s)`,
`ρ = (8 * s / n) ^ (2 / s)`, and every color class of size `≥ n / (2 * s)`, we have
`jansonMu χ ρ > 2 ^ (2 * s - 3) * n`. -/
theorem two_pow_two_mul_sub_three_mul_lt_jansonMu {V : Type*} [Fintype V] {s : ℕ}
    (χ : V → Fin s) (hs : 3 ≤ s) (hn : 2 ^ (40 * s) ≤ Fintype.card V)
    (hclass : ∀ i : Fin s, (Fintype.card V : ℝ) / (2 * s) ≤ Fintype.card {v : V // χ v = i})
    {ρ : ℝ} (hρ : ρ = (8 * (s : ℝ) / Fintype.card V) ^ ((2 : ℝ) / s)) :
    (2 : ℝ) ^ (2 * s - 3) * Fintype.card V < jansonMu χ ρ := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hn_pos : 0 < n := by
    have h1 : 0 < Fintype.card V := lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hn
    exact Nat.cast_pos.mpr h1
  have h8sn_pos : 0 < 8 * (s : ℝ) / n := by positivity
  have hρ_pow : ρ ^ s.choose 2 = (8 * (s : ℝ) / n) ^ (s - 1) := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul h8sn_pos.le, Nat.cast_choose_two]
    have hexp : (2 : ℝ) / s * ((s : ℝ) * ((s : ℝ) - 1) / 2) = ((s - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      field_simp [hs_pos.ne']
    rw [hexp, Real.rpow_natCast]
  let a : ℝ := n / (2 * s)
  let x : Fin s → ℝ := fun i ↦ (Fintype.card {v : V // χ v = i} : ℝ) - a
  have ha_pos : 0 < a := by positivity
  have hx_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin s)), 0 ≤ x i := fun i _ ↦
    sub_nonneg.mpr (hclass i)
  have hsum_x : ∑ i ∈ (Finset.univ : Finset (Fin s)), x i = n / 2 := by
    simp only [x, Finset.sum_sub_distrib, sum_colorClassCard, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp only [a]
    field_simp [hs_pos.ne']
    ring
  have hne_fin : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hprod_ge : a ^ (s - 1) * (a + n / 2) ≤
      ∏ i : Fin s, (Fintype.card {v : V // χ v = i} : ℝ) := by
    have h := prod_add_ge_pow_mul_add Finset.univ hne_fin ha_pos.le x hx_nonneg
    simp only [Finset.card_univ, Fintype.card_fin, hsum_x] at h
    refine h.trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
    dsimp only [x]; ring
  have hprod_gt : a ^ (s - 1) * (n / 2) <
      ∏ i : Fin s, (Fintype.card {v : V // χ v = i} : ℝ) := by
    have hstrict : a ^ (s - 1) * (n / 2) < a ^ (s - 1) * (a + n / 2) :=
      mul_lt_mul_of_pos_left (by linarith) (pow_pos ha_pos _)
    exact hstrict.trans_le hprod_ge
  rw [jansonMu_def, hρ_pow]
  have hmul_gt := mul_lt_mul_of_pos_left hprod_gt (pow_pos h8sn_pos (s - 1))
  refine lt_of_eq_of_lt ?_ hmul_gt
  have halg : (8 * (s : ℝ) / n) ^ (s - 1) * (a ^ (s - 1) * (n / 2)) =
      (2 : ℝ) ^ (2 * s - 3) * n := by
    rw [← mul_assoc, ← mul_pow]
    have hbase : 8 * (s : ℝ) / n * a = (4 : ℝ) := by
      dsimp only [a]
      field_simp [hs_pos.ne', hn_pos.ne']
      ring
    rw [hbase, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    have h2 : (2 : ℝ) ^ (2 * (s - 1)) = (2 : ℝ) ^ (2 * s - 3) * 2 := by
      rw [← pow_succ, show 2 * s - 3 + 1 = 2 * (s - 1) by omega]
    rw [h2]
    ring
  exact halg.symm

private lemma two_lt_log_eight_mul {s : ℕ} (hs : 3 ≤ s) : 2 < Real.log (8 * (s : ℝ)) := by
  have h9 : Real.exp 2 < (8 * (s : ℝ)) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hexp2 : (Real.exp 1) ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
    have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  rw [← Real.log_exp 2]
  exact Real.log_lt_log (Real.exp_pos 2) h9

private lemma poly_le_twenty_log_two_mul {s : ℕ} (hs : 3 ≤ s) :
    (3 * Real.log 2 + Real.log (s : ℝ)) * (7 * Real.log 2 + 3 * Real.log (s : ℝ)) ≤
      20 * Real.log 2 * (s : ℝ) := by
  set u : ℝ := Real.log (s : ℝ)
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have hu_nonneg : 0 ≤ u := Real.log_nonneg hs1
  have hlog2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog2_gt : 0.69 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hexp_s : 1 + u + u ^ 2 / 2 ≤ (s : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg hu_nonneg 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, Nat.factorial_one, pow_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    rwa [Real.exp_log (by linarith)] at hsum
  have h1 : (3 * Real.log 2 + u) * (7 * Real.log 2 + 3 * u) ≤
      (2.1 + u) * (4.9 + 3 * u) := by
    gcongr <;> linarith
  have h2 : (2.1 + u) * (4.9 + 3 * u) ≤ 13.8 * (1 + u + u ^ 2 / 2) := by
    nlinarith [sq_nonneg u]
  have h3 : 13.8 * (1 + u + u ^ 2 / 2) ≤ 20 * Real.log 2 * (s : ℝ) := by
    have hpos : 0 ≤ 1 + u + u ^ 2 / 2 := by positivity
    have hcoef : (13.8 : ℝ) ≤ 20 * Real.log 2 := by linarith
    exact mul_le_mul hcoef hexp_s hpos (by positivity)
  exact h1.trans (h2.trans h3)

private lemma two_rpow_twenty_div_log_ge {s : ℕ} (hs : 3 ≤ s) :
    128 * (s : ℝ) ^ 3 ≤ (2 : ℝ) ^ (20 * (s : ℝ) / Real.log (8 * (s : ℝ))) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hlog8s_pos : 0 < Real.log (8 * (s : ℝ)) := lt_trans zero_lt_two (two_lt_log_eight_mul hs)
  have hrhs_eq : (2 : ℝ) ^ (20 * (s : ℝ) / Real.log (8 * (s : ℝ))) =
      Real.exp (Real.log 2 * (20 * (s : ℝ) / Real.log (8 * (s : ℝ)))) :=
    Real.rpow_def_of_pos zero_lt_two _
  have hlhs_eq : 128 * (s : ℝ) ^ 3 =
      Real.exp (7 * Real.log 2 + 3 * Real.log (s : ℝ)) := by
    rw [Real.exp_add, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← Real.log_pow 2 7, ← Real.log_pow (s : ℝ) 3,
      Real.exp_log (by positivity), Real.exp_log (by positivity)]
    norm_num
  rw [hlhs_eq, hrhs_eq, Real.exp_le_exp, mul_div_assoc', le_div_iff₀ hlog8s_pos]
  have hlog8s : Real.log (8 * (s : ℝ)) = 3 * Real.log 2 + Real.log (s : ℝ) := by
    rw [Real.log_mul (by norm_num) hs_pos.ne', show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  rw [hlog8s, mul_comm (7 * Real.log 2 + 3 * Real.log (s : ℝ))]
  calc
    (3 * Real.log 2 + Real.log (s : ℝ)) * (7 * Real.log 2 + 3 * Real.log (s : ℝ))
      ≤ 20 * Real.log 2 * (s : ℝ) := poly_le_twenty_log_two_mul hs
    _ = Real.log 2 * (20 * (s : ℝ)) := by ring

private lemma prod_le_pow_card_div_card {ι : Type*} (t : Finset ι) (ht : t.Nonempty)
    (f : ι → ℝ) (hf : ∀ i ∈ t, 0 ≤ f i) :
    ∏ i ∈ t, f i ≤ ((∑ i ∈ t, f i) / #t) ^ #t := by
  have hcard_pos : (0 : ℝ) < #t := Nat.cast_pos.mpr (Finset.card_pos.mpr ht)
  have hw : ∀ i ∈ t, (0 : ℝ) ≤ 1 / #t := fun _ _ ↦ by positivity
  have hsum_w : ∑ _i ∈ t, (1 / (#t : ℝ)) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hcard_pos.ne']
  have ham := Real.geom_mean_le_arith_mean_weighted t (fun _ ↦ 1 / (#t : ℝ)) f hw hsum_w hf
  have hlhs : ∏ i ∈ t, f i ^ (1 / (#t : ℝ)) = (∏ i ∈ t, f i) ^ (1 / (#t : ℝ)) := by
    rw [Real.finsetProd_rpow _ _ hf]
  have hrhs : ∑ i ∈ t, (1 / (#t : ℝ)) * f i = (∑ i ∈ t, f i) / #t := by
    rw [← Finset.mul_sum]; ring
  rw [hlhs, hrhs] at ham
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.prod_nonneg hf) _) ham
    (Nat.cast_nonneg #t)
  rwa [← Real.rpow_mul (Finset.prod_nonneg hf), one_div_mul_cancel hcard_pos.ne',
    Real.rpow_one, Real.rpow_natCast] at hpow

private lemma eight_mul_sub_two_le_two_pow {s : ℕ} (hs : 3 ≤ s) : 8 * (s - 2) ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk8 : 8 ≤ 2 ^ k := le_trans (by omega) (Nat.pow_le_pow_right (by norm_num) hk)
    rw [pow_succ']
    omega

private noncomputable def appendixTerm (s n i : ℕ) : ℝ :=
  ((8 * (s : ℝ)) ^ (((s + i - 1 : ℕ) : ℝ) / s) /
      ((s - i : ℝ) * (n : ℝ) ^ (((i - 1 : ℕ) : ℝ) / s))) ^ (s - i) *
    (s.choose i : ℝ)

private lemma appendix_term_bound_small {s n i : ℕ} (hs : 3 ≤ s) (hn : 2 ^ (40 * s) ≤ n)
    (hi2 : 2 ≤ i) (hiK : i ≤ Nat.floor ((s : ℝ) / Real.log (8 * (s : ℝ)))) :
    appendixTerm s n i ≤ (2 : ℝ) ^ (-(s : ℝ)) := by
  have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < s := by linarith
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by norm_num)) hn
  have hlog2 : 2 < Real.log (8 * (s : ℝ)) := two_lt_log_eight_mul hs
  have hi_le_div : (i : ℝ) ≤ (s : ℝ) / Real.log (8 * (s : ℝ)) :=
    (Nat.le_floor_iff (by positivity)).mp hiK
  have hi_le_half : (i : ℝ) ≤ (s : ℝ) / 2 :=
    hi_le_div.trans (div_le_div_of_nonneg_left hs_pos.le zero_lt_two hlog2.le)
  have hsi_ge_half : (s : ℝ) / 2 ≤ (s : ℝ) - i := by linarith
  have hi_lt_s : i < s := by exact_mod_cast (hi_le_half.trans_lt (by linarith) : (i : ℝ) < s)
  have hsi_pos : 0 < (s : ℝ) - i := by linarith
  have hn_rpow : (1024 : ℝ) ≤ (n : ℝ) ^ (((i - 1 : ℕ) : ℝ) / s) := by
    have hn_ge_10 : (2 : ℝ) ^ (10 * (s : ℝ)) ≤ n := by
      have hle : 2 ^ (10 * s) ≤ 2 ^ (40 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hle' : ((2 : ℝ) ^ (10 * s : ℕ)) ≤ n := by exact_mod_cast hle.trans hn
      simpa [← Real.rpow_natCast] using hle'
    have h1 := Real.rpow_le_rpow (by positivity) hn_ge_10 (show (0 : ℝ) ≤ 1 / s by positivity)
    have h2 : (n : ℝ) ^ (1 / (s : ℝ)) ≤ (n : ℝ) ^ (((i - 1 : ℕ) : ℝ) / s) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
        (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ i - 1)) hs_pos.le)
    refine le_trans ?_ (h1.trans h2)
    rw [← Real.rpow_mul (by positivity), show 10 * (s : ℝ) * (1 / s) = ((10 : ℕ) : ℝ) by
      field_simp [hs_pos.ne']; norm_num, Real.rpow_natCast]
    norm_num
  have hden : 512 * (s : ℝ) ≤ (s - i : ℝ) * (n : ℝ) ^ (((i - 1 : ℕ) : ℝ) / s) := by
    calc 512 * (s : ℝ) = ((s : ℝ) / 2) * 1024 := by ring
      _ ≤ (s - i : ℝ) * (n : ℝ) ^ (((i - 1 : ℕ) : ℝ) / s) :=
          mul_le_mul hsi_ge_half hn_rpow (by positivity) hsi_pos.le
  have hnum : (8 * (s : ℝ)) ^ (((s + i - 1 : ℕ) : ℝ) / s) ≤ 8 * Real.exp 1 * s := by
    have hexp_le : ((s + i - 1 : ℕ) : ℝ) / s ≤ 1 + 1 / Real.log (8 * (s : ℝ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ s + i), Nat.cast_add, Nat.cast_one]
      have hsub1 : ((s : ℝ) + i - 1) / s ≤ (s + i : ℝ) / s :=
        div_le_div_of_nonneg_right (by linarith) hs_pos.le
      have hdiv_le : (i : ℝ) / s ≤ 1 / Real.log (8 * (s : ℝ)) := by
        rw [div_le_div_iff₀ hs_pos (lt_trans zero_lt_two hlog2), one_mul]
        exact (le_div_iff₀ (lt_trans zero_lt_two hlog2)).mp hi_le_div
      rw [add_div, div_self hs_pos.ne'] at hsub1
      linarith
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le).trans_eq ?_
    rw [Real.rpow_add (by positivity), Real.rpow_one, Real.rpow_def_of_pos (by positivity),
      mul_one_div_cancel (lt_trans zero_lt_two hlog2).ne']
    ring
  have hfrac_le : (8 * (s : ℝ)) ^ (((s + i - 1 : ℕ) : ℝ) / s) /
      ((s - i : ℝ) * (n : ℝ) ^ (((i - 1 : ℕ) : ℝ) / s)) ≤ 1 / 16 := by
    refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_
    rw [show 8 * Real.exp 1 * (s : ℝ) / (512 * s) = Real.exp 1 / 64 by
      field_simp [hs_pos.ne']; norm_num]
    linarith [Real.exp_one_lt_three]
  have hpow_le : ((8 * (s : ℝ)) ^ (((s + i - 1 : ℕ) : ℝ) / s) /
      ((s - i : ℝ) * (n : ℝ) ^ (((i - 1 : ℕ) : ℝ) / s))) ^ (s - i) ≤ (1 / 16 : ℝ) ^ (s - i) :=
    pow_le_pow_left₀ (div_nonneg (by positivity) (mul_pos hsi_pos
      (Real.rpow_pos_of_pos (by exact_mod_cast hn1) _)).le) hfrac_le _
  have h16_le : (1 / 16 : ℝ) ^ (s - i) ≤ (2 : ℝ) ^ (-(2 * (s : ℝ))) := by
    rw [← Real.rpow_natCast]
    have hbase : (1 / 16 : ℝ) ^ ((s - i : ℕ) : ℝ) ≤ (1 / 16 : ℝ) ^ ((s : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (by rw [Nat.cast_sub hi_lt_s.le]; exact hsi_ge_half)
    refine hbase.trans_eq ?_
    rw [show (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    congr 1; ring
  have hchoose_le : (s.choose i : ℝ) ≤ (2 : ℝ) ^ (s : ℝ) := by
    rw [Real.rpow_natCast]
    have hsum : s.choose i ≤ 2 ^ s := by
      rw [← Nat.sum_range_choose s]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi_lt_s.le))
    exact_mod_cast hsum
  calc
    appendixTerm s n i ≤ (2 : ℝ) ^ (-(2 * (s : ℝ))) * (2 : ℝ) ^ (s : ℝ) :=
      mul_le_mul (hpow_le.trans h16_le) hchoose_le (Nat.cast_nonneg _)
        (Real.rpow_nonneg zero_le_two _)
    _ = (2 : ℝ) ^ (-(s : ℝ)) := by rw [← Real.rpow_add zero_lt_two]; congr 1; ring

private lemma appendix_term_bound_large {s n i : ℕ} (hs : 3 ≤ s) (hn : 2 ^ (40 * s) ≤ n)
    (hi2 : 2 ≤ i) (hi_lt : i < s)
    (hiK : Nat.floor ((s : ℝ) / Real.log (8 * (s : ℝ))) < i) :
    appendixTerm s n i ≤ (1 / (2 * (s : ℝ))) ^ (s - i) * (s.choose i : ℝ) := by
  have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < s := by linarith
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by norm_num)) hn
  have hlog8s_pos : 0 < Real.log (8 * (s : ℝ)) := lt_trans zero_lt_two (two_lt_log_eight_mul hs)
  have hsi_ge1 : (1 : ℝ) ≤ s - i := by
    rw [← Nat.cast_sub hi_lt.le, ← Nat.cast_one, Nat.cast_le]; omega
  have hi_gt_div : (s : ℝ) / Real.log (8 * (s : ℝ)) < i := (Nat.lt_of_floor_lt hiK : _)
  have hexp_ge : 1 / (2 * Real.log (8 * (s : ℝ))) ≤ ((i - 1 : ℕ) : ℝ) / s := by
    have hi_real : (2 : ℝ) ≤ i := by exact_mod_cast hi2
    have hi_sub : (i : ℝ) / 2 ≤ ((i - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]; linarith
    have hdiv : (s : ℝ) / (2 * Real.log (8 * (s : ℝ))) ≤ (i : ℝ) / 2 := by
      rw [mul_comm 2 (Real.log _), ← div_div]
      exact div_le_div_of_nonneg_right hi_gt_div.le zero_le_two
    rw [le_div_iff₀ hs_pos]
    calc 1 / (2 * Real.log (8 * (s : ℝ))) * s = (s : ℝ) / (2 * Real.log (8 * (s : ℝ))) := by ring
      _ ≤ ((i - 1 : ℕ) : ℝ) := hdiv.trans hi_sub
  have hn_rpow : 128 * (s : ℝ) ^ 3 ≤ (n : ℝ) ^ (((i - 1 : ℕ) : ℝ) / s) := by
    have hn_ge_40 : (2 : ℝ) ^ (40 * (s : ℝ)) ≤ n := by
      have hcast : ((2 : ℝ) ^ (40 * s : ℕ)) ≤ n := by exact_mod_cast hn
      simpa [← Real.rpow_natCast] using hcast
    have h1 := Real.rpow_le_rpow (by positivity) hn_ge_40
      (show (0 : ℝ) ≤ 1 / (2 * Real.log (8 * (s : ℝ))) by positivity)
    have h2 := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1 : (1 : ℝ) ≤ n) hexp_ge
    refine (two_rpow_twenty_div_log_ge hs).trans ((le_trans ?_ h1).trans h2)
    refine le_of_eq ?_
    rw [← Real.rpow_mul (by positivity)]
    congr 1; field_simp [hlog8s_pos.ne']; ring
  have hden : 128 * (s : ℝ) ^ 3 ≤ (s - i : ℝ) * (n : ℝ) ^ (((i - 1 : ℕ) : ℝ) / s) := by
    calc 128 * (s : ℝ) ^ 3 = 1 * (128 * (s : ℝ) ^ 3) := (one_mul _).symm
      _ ≤ (s - i : ℝ) * (n : ℝ) ^ (((i - 1 : ℕ) : ℝ) / s) :=
          mul_le_mul hsi_ge1 hn_rpow (by positivity) (by positivity)
  have hnum : (8 * (s : ℝ)) ^ (((s + i - 1 : ℕ) : ℝ) / s) ≤ (8 * (s : ℝ)) ^ (2 : ℕ) := by
    have hexp_le : ((s + i - 1 : ℕ) : ℝ) / s ≤ 2 := by
      rw [div_le_iff₀ hs_pos]
      exact_mod_cast (by omega : s + i - 1 ≤ 2 * s)
    simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
  have hfrac_le : (8 * (s : ℝ)) ^ (((s + i - 1 : ℕ) : ℝ) / s) /
      ((s - i : ℝ) * (n : ℝ) ^ (((i - 1 : ℕ) : ℝ) / s)) ≤ 1 / (2 * (s : ℝ)) := by
    refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq ?_
    field_simp [hs_pos.ne']; ring
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hfrac_le _) (Nat.cast_nonneg _)

private lemma appendix_sum_binom_le {s : ℕ} (hs : 3 ≤ s) :
    ∑ i ∈ Finset.Ico 2 s, (1 / (2 * (s : ℝ))) ^ (s - i) * (s.choose i : ℝ) ≤
      Real.exp (1 / 2) - 1 := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have h3 : ∑ i ∈ Finset.Ico 2 s, (1 / (2 * (s : ℝ))) ^ (s - i) * (s.choose i : ℝ) =
      ∑ j ∈ Finset.Ico 1 (s - 1), (s.choose j : ℝ) * (1 / (2 * (s : ℝ))) ^ j := by
    refine Finset.sum_bij (fun i _ ↦ s - i)
      (fun i hi ↦ by
        rcases Finset.mem_Ico.mp hi with ⟨hi2, his⟩
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        rcases Finset.mem_Ico.mp hi₁ with ⟨_, h1⟩
        rcases Finset.mem_Ico.mp hi₂ with ⟨_, h2⟩
        omega)
      (fun j hj ↦ by
        rcases Finset.mem_Ico.mp hj with ⟨hj1, hjs⟩
        exact ⟨s - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun i hi ↦ by rw [Nat.choose_symm (Finset.mem_Ico.mp hi).2.le, mul_comm])
  have h4 : ∑ j ∈ Finset.Ico 1 (s - 1), (s.choose j : ℝ) * (1 / (2 * (s : ℝ))) ^ j ≤
      ∑ j ∈ Finset.Ico 1 (s + 1), (s.choose j : ℝ) * (1 / (2 * (s : ℝ))) ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico_right (by omega)) (fun _ _ _ ↦ by positivity)
  have h5 : ∑ j ∈ Finset.Ico 1 (s + 1), (s.choose j : ℝ) * (1 / (2 * (s : ℝ))) ^ j =
      (1 + 1 / (2 * (s : ℝ))) ^ s - 1 := by
    have hbin := add_pow (1 / (2 * (s : ℝ))) (1 : ℝ) s
    simp only [one_pow, mul_one] at hbin
    have hsplit0 := Finset.sum_range_succ'
      (fun j ↦ (1 / (2 * (s : ℝ))) ^ j * (s.choose j : ℝ)) s
    simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.cast_one] at hsplit0
    have hIco : Finset.Ico 1 (s + 1) = (Finset.range s).map ⟨(· + 1), Nat.succ_injective⟩ := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨k, hk, h⟩ ↦ ⟨by omega, by omega⟩⟩
    have hsum_eq : ∑ j ∈ Finset.Ico 1 (s + 1), (s.choose j : ℝ) * (1 / (2 * (s : ℝ))) ^ j =
        ∑ x ∈ Finset.range s, (1 / (2 * (s : ℝ))) ^ (x + 1) * (s.choose (x + 1) : ℝ) := by
      rw [hIco, Finset.sum_map]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
    rw [← hbin, add_comm (1 / (2 * (s : ℝ))) 1] at hsplit0
    linarith
  have h6 : (1 + 1 / (2 * (s : ℝ))) ^ s - 1 ≤ Real.exp (1 / 2) - 1 := by
    have hexp := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1 / (2 * (s : ℝ)))) s
    rw [← Real.exp_nat_mul] at hexp
    have harg : (s : ℝ) * (1 / (2 * s)) = 1 / 2 := by field_simp [hs_pos.ne']
    rw [harg, add_comm] at hexp
    linarith
  exact (le_trans (by rw [h3]; exact h4) h5.le).trans h6

private lemma appendix_div_le_sum_term {V : Type*} [Fintype V] {s : ℕ} (χ : V → Fin s)
    (hs : 3 ≤ s) (hn : 2 ^ (40 * s) ≤ Fintype.card V)
    (hclass : ∀ i : Fin s, (Fintype.card V : ℝ) / (2 * s) ≤ Fintype.card {v : V // χ v = i})
    {ρ : ℝ} (hρ : ρ = (8 * (s : ℝ) / Fintype.card V) ^ ((2 : ℝ) / s)) :
    jansonTriangle χ ρ / jansonMu χ ρ ≤
      ∑ i ∈ Finset.Ico 2 s, appendixTerm s (Fintype.card V) i := by
  set n : ℕ := Fintype.card V
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have h8s_lt_n : 8 * s < n := (eight_mul_lt_two_pow_40_mul hs).trans_le hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hρ_pos : 0 < ρ := by rw [hρ]; exact Real.rpow_pos_of_pos (by positivity) _
  have hclass_pos : ∀ i : Fin s, (1 : ℝ) ≤ Fintype.card {v : V // χ v = i} := fun i ↦ by
    have h1 : (1 : ℝ) ≤ (n : ℝ) / (2 * s) := by
      rw [one_le_div (by positivity)]; exact_mod_cast (by omega : 2 * s ≤ n)
    exact h1.trans (hclass i)
  have hprod_pos : 0 < ∏ i : Fin s, (Fintype.card {v : V // χ v = i} : ℝ) :=
    Finset.prod_pos fun i _ ↦ lt_of_lt_of_le zero_lt_one (hclass_pos i)
  let Sfam : Finset (Finset (Fin s)) :=
    (Finset.univ : Finset (Finset (Fin s))).filter (fun S ↦ 2 ≤ #S ∧ #S ≤ s - 1)
  have hdiv_eq : jansonTriangle χ ρ / jansonMu χ ρ =
      ∑ S ∈ Sfam, ρ ^ (s.choose 2 - (#S).choose 2) *
        ∏ j ∈ Sᶜ, ((Fintype.card {v : V // χ v = j} : ℝ) - 1) := by
    rw [jansonTriangle_eq_prod_univ, Finset.sum_div]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hS' := (Finset.mem_filter.mp hS).2
    have hexp : 2 * s.choose 2 - (#S).choose 2 = s.choose 2 + (s.choose 2 - (#S).choose 2) := by
      have hch_le : (#S).choose 2 ≤ s.choose 2 := Nat.choose_le_choose 2 (by omega)
      omega
    rw [hexp, pow_add, jansonMu_def]
    field_simp [hρ_pos.ne', hprod_pos.ne']
  have hS_bound : ∀ S ∈ Sfam,
      ρ ^ (s.choose 2 - (#S).choose 2) *
          (∏ j ∈ Sᶜ, ((Fintype.card {v : V // χ v = j} : ℝ) - 1)) ≤
        ρ ^ (s.choose 2 - (#S).choose 2) * ((n : ℝ) / (s - #S)) ^ (s - #S) := by
    intro S hS
    have hS' := (Finset.mem_filter.mp hS).2
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ_pos.le _)
    have hcard_compl : #Sᶜ = s - #S := by simp [Finset.card_compl]
    have hcompl_ne : Sᶜ.Nonempty := by rw [← Finset.card_pos, hcard_compl]; omega
    have h1 : ∏ j ∈ Sᶜ, ((Fintype.card {v : V // χ v = j} : ℝ) - 1) ≤
        ∏ j ∈ Sᶜ, (Fintype.card {v : V // χ v = j} : ℝ) :=
      Finset.prod_le_prod₀ (fun j _ ↦ sub_nonneg.mpr (hclass_pos j)) (fun _ _ ↦ by linarith)
    have h2 := prod_le_pow_card_div_card Sᶜ hcompl_ne
      (fun j ↦ (Fintype.card {v : V // χ v = j} : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
    rw [hcard_compl, Nat.cast_sub (by omega : #S ≤ s)] at h2
    have hsum_le : ∑ j ∈ Sᶜ, (Fintype.card {v : V // χ v = j} : ℝ) ≤ (n : ℝ) := by
      rw [← sum_colorClassCard χ]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
    have hsi_nonneg : (0 : ℝ) ≤ (s : ℝ) - #S := by
      rw [← Nat.cast_sub (by omega : #S ≤ s)]; exact Nat.cast_nonneg _
    exact h1.trans (h2.trans (pow_le_pow_left₀
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hsi_nonneg)
      (div_le_div_of_nonneg_right hsum_le hsi_nonneg) _))
  have hsum_S_le : jansonTriangle χ ρ / jansonMu χ ρ ≤
      ∑ i ∈ Finset.Ico 2 s,
        ρ ^ (s.choose 2 - i.choose 2) * ((n : ℝ) / (s - i)) ^ (s - i) * (s.choose i : ℝ) := by
    rw [hdiv_eq]
    refine (Finset.sum_le_sum hS_bound).trans_eq ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Ico 2 s)
      (fun S hS ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hS).2.1, by
        have := (Finset.mem_filter.mp hS).2.2; omega⟩)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_Ico.mp hi
    have hfib : (Sfam.filter (fun S ↦ #S = i)).card = s.choose i := by
      have heq : Sfam.filter (fun S ↦ #S = i) =
          (Finset.univ : Finset (Fin s)).powersetCard i := by
        ext S
        simp only [Sfam, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_univ]
        exact ⟨fun ⟨_, hcard⟩ ↦ hcard, fun hcard ↦ ⟨⟨hcard ▸ hi'.1, by omega⟩, hcard⟩⟩
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hcongr : ∑ S ∈ Sfam.filter (fun S ↦ #S = i),
        ρ ^ (s.choose 2 - (#S).choose 2) * ((n : ℝ) / (s - #S)) ^ (s - #S) =
        ∑ _S ∈ Sfam.filter (fun S ↦ #S = i),
          ρ ^ (s.choose 2 - i.choose 2) * ((n : ℝ) / (s - i)) ^ (s - i) :=
      Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
    rw [hcongr, Finset.sum_const, hfib, nsmul_eq_mul, mul_comm]
  refine hsum_S_le.trans_eq (Finset.sum_congr rfl fun i hi ↦ ?_)
  rcases Finset.mem_Ico.mp hi with ⟨hi2, his⟩
  dsimp only [appendixTerm]
  congr 1
  rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have hch_sub : ((2 : ℝ) / s) * ((s.choose 2 - i.choose 2 : ℕ) : ℝ) =
      ((s - i : ℕ) : ℝ) * (((s + i - 1 : ℕ) : ℝ) / s) := by
    rw [Nat.cast_sub (Nat.choose_le_choose 2 his.le), Nat.cast_choose_two, Nat.cast_choose_two,
      Nat.cast_sub his.le, Nat.cast_sub (by omega : 1 ≤ s + i), Nat.cast_add, Nat.cast_one]
    field_simp [hs_pos.ne']; ring
  rw [hch_sub, mul_comm ((s - i : ℕ) : ℝ), Real.rpow_mul (by positivity),
    Real.rpow_natCast, ← mul_pow]
  congr 1
  rw [Real.div_rpow (by positivity) (by positivity)]
  have hn_split : (n : ℝ) = (n : ℝ) ^ (((s + i - 1 : ℕ) : ℝ) / s) /
      (n : ℝ) ^ (((i - 1 : ℕ) : ℝ) / s) := by
    have hexp : 1 + ((i - 1 : ℕ) : ℝ) / s = ((s + i - 1 : ℕ) : ℝ) / s := by
      rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_sub (by omega : 1 ≤ s + i),
        Nat.cast_add, Nat.cast_one]
      field_simp [hs_pos.ne']; ring
    rw [eq_div_iff (Real.rpow_pos_of_pos hn_pos _).ne']
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos, hexp]
  conv_lhs => rhs; rw [hn_split]
  have hpos1 : (n : ℝ) ^ (((s + i - 1 : ℕ) : ℝ) / s) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hpos2 : (n : ℝ) ^ (((i - 1 : ℕ) : ℝ) / s) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hsi_ne : (s : ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast his.ne')
  field_simp [hpos1, hpos2, hsi_ne]

/-- **Correlation bound for balanced colorings**: for `s ≥ 3`, `n ≥ 2 ^ (40 * s)`,
`ρ = (8 * s / n) ^ (2 / s)`, and color classes of size `≥ n / (2 * s)`, `Δ(χ) < μ(χ)`. -/
theorem jansonTriangle_lt_jansonMu {V : Type*} [Fintype V] {s : ℕ} (χ : V → Fin s)
    (hs : 3 ≤ s) (hn : 2 ^ (40 * s) ≤ Fintype.card V)
    (hclass : ∀ i : Fin s, (Fintype.card V : ℝ) / (2 * s) ≤ Fintype.card {v : V // χ v = i})
    {ρ : ℝ} (hρ : ρ = (8 * (s : ℝ) / Fintype.card V) ^ ((2 : ℝ) / s)) :
    jansonTriangle χ ρ < jansonMu χ ρ := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < n :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hn)
  have hμ_pos : 0 < jansonMu χ ρ :=
    lt_trans (mul_pos (by positivity) hn_pos)
      (two_pow_two_mul_sub_three_mul_lt_jansonMu χ hs hn hclass hρ)
  rw [← div_lt_one hμ_pos]
  let K : ℕ := Nat.floor ((s : ℝ) / Real.log (8 * (s : ℝ)))
  let F₁ : Finset ℕ := (Finset.Ico 2 s).filter (· ≤ K)
  let F₂ : Finset ℕ := (Finset.Ico 2 s).filter (K < ·)
  have hpart : ∑ i ∈ Finset.Ico 2 s, appendixTerm s n i =
      ∑ i ∈ F₁, appendixTerm s n i + ∑ i ∈ F₂, appendixTerm s n i := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 2 s) (· ≤ K)]
    simp only [F₁, F₂, not_le]
  have hF₁_le : ∑ i ∈ F₁, appendixTerm s n i ≤ ((s - 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(s : ℝ)) := by
    have h1 : ∀ i ∈ F₁, appendixTerm s n i ≤ (2 : ℝ) ^ (-(s : ℝ)) := fun i hi ↦
      appendix_term_bound_small hs hn (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
        (Finset.mem_filter.mp hi).2
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : F₁.card ≤ s - 2 := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico])
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
  have hF₂_le : ∑ i ∈ F₂, appendixTerm s n i ≤ Real.exp (1 / 2) - 1 := by
    have h1 : ∀ i ∈ F₂, appendixTerm s n i ≤ (1 / (2 * (s : ℝ))) ^ (s - i) * (s.choose i : ℝ) :=
      fun i hi ↦
        appendix_term_bound_large hs hn (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
          (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2 (Finset.mem_filter.mp hi).2
    have h2 : ∑ i ∈ F₂, (1 / (2 * (s : ℝ))) ^ (s - i) * (s.choose i : ℝ) ≤
        ∑ i ∈ Finset.Ico 2 s, (1 / (2 * (s : ℝ))) ^ (s - i) * (s.choose i : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
    exact ((Finset.sum_le_sum h1).trans h2).trans (appendix_sum_binom_le hs)
  have hsmall_le : ((s - 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(s : ℝ)) ≤ 1 / 8 := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, mul_inv_le_iff₀ (by positivity)]
    have hpow : (8 : ℝ) * ((s - 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ s := by
      exact_mod_cast eight_mul_sub_two_le_two_pow hs
    linarith
  have hexp_lt : Real.exp (1 / 2) < 15 / 8 := by
    have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have hlt : (Real.exp (1 / 2)) ^ 2 < (15 / 8 : ℝ) ^ 2 := by
      rw [hsq]; exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith [Real.exp_pos (1 / 2)]
  calc
    jansonTriangle χ ρ / jansonMu χ ρ
      ≤ ((s - 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(s : ℝ)) + (Real.exp (1 / 2) - 1) := by
        refine (appendix_div_le_sum_term χ hs hn hclass hρ).trans ?_
        rw [hpart]
        exact add_le_add hF₁_le hF₂_le
    _ ≤ 1 / 8 + (Real.exp (1 / 2) - 1) := add_le_add_left hsmall_le _
    _ < 1 := by linarith

/-- **Janson lower-tail bound (generalized to any `u` containing
`(completeMultipartite χ).edgeSet`)**: for `s ≥ 3`, `n ≥ 2 ^ (40 * s)`, `ρ = (8 * s / n) ^ (2 / s)`,
and every color class of size `≥ n / (2 * s)`, the probability under `setBer(u, ρ)` that
`randomMultipartiteGraph χ S` is `K_s`-free is at most `exp (- 2 ^ (2 * s - 4) * n)`. -/
theorem randomMultipartiteGraph_cliqueFree_prob_le_of_subset {V : Type*} [Fintype V] {s : ℕ}
    (χ : V → Fin s) {u : Set (Sym2 V)} (hu : (SimpleGraph.completeMultipartite χ).edgeSet ⊆ u)
    (hs : 3 ≤ s) (hn : 2 ^ (40 * s) ≤ Fintype.card V)
    (hclass : ∀ i : Fin s, (Fintype.card V : ℝ) / (2 * s) ≤ Fintype.card {v : V // χ v = i})
    {ρ : unitInterval} (hρ : (ρ : ℝ) = (8 * (s : ℝ) / Fintype.card V) ^ ((2 : ℝ) / s)) :
    (setBer(u, ρ)).real
        {S : Set (Sym2 V) | (randomMultipartiteGraph χ S).CliqueFree s} ≤
      Real.exp (-((2 : ℝ) ^ (2 * s - 4) * Fintype.card V)) := by
  rw [setOf_cliqueFree_randomMultipartiteGraph_eq]
  have hjan := janson_exp_sub_half_delta_le u ρ Finset.univ (cliqueEdges χ)
  simp only [Finset.mem_univ, Set.iInter_true] at hjan
  rw [← jansonMu_eq_jansonMean_of_subset χ hu ρ,
    ← jansonTriangle_eq_jansonDelta_of_subset χ hu ρ] at hjan
  refine hjan.trans (Real.exp_le_exp.mpr ?_)
  have htri := jansonTriangle_lt_jansonMu χ hs hn hclass hρ
  have hmu := two_pow_two_mul_sub_three_mul_lt_jansonMu χ hs hn hclass hρ
  have hpow : (2 : ℝ) ^ (2 * s - 3) = 2 * (2 : ℝ) ^ (2 * s - 4) := by
    rw [← pow_succ', show 2 * s - 4 + 1 = 2 * s - 3 by omega]
  rw [hpow] at hmu
  linarith

/-- **Janson lower-tail bound for random multipartite graphs**: for `s ≥ 3`, `n ≥ 2 ^ (40 * s)`,
`ρ = (8 * s / n) ^ (2 / s)`, and an `s`-coloring `χ` of an `n`-element set whose color classes
each have size at least `n / (2 * s)`, the random `s`-partite graph
`randomMultipartiteGraph χ S` under `setBer((completeMultipartite χ).edgeSet, ρ)`
is `K_s`-free with probability at most `exp (- 2 ^ (2 * s - 4) * n)`. -/
theorem randomMultipartiteGraph_cliqueFree_prob_le {V : Type*} [Fintype V] {s : ℕ}
    (χ : V → Fin s) (hs : 3 ≤ s) (hn : 2 ^ (40 * s) ≤ Fintype.card V)
    (hclass : ∀ i : Fin s, (Fintype.card V : ℝ) / (2 * s) ≤ Fintype.card {v : V // χ v = i})
    {ρ : unitInterval} (hρ : (ρ : ℝ) = (8 * (s : ℝ) / Fintype.card V) ^ ((2 : ℝ) / s)) :
    (setBer((SimpleGraph.completeMultipartite χ).edgeSet, ρ)).real
        {S : Set (Sym2 V) | (randomMultipartiteGraph χ S).CliqueFree s} ≤
      Real.exp (-((2 : ℝ) ^ (2 * s - 4) * Fintype.card V)) :=
  randomMultipartiteGraph_cliqueFree_prob_le_of_subset χ Set.Subset.rfl hs hn hclass hρ

end AppendixAndProposition2

end Papers.arxiv_2401_02548
