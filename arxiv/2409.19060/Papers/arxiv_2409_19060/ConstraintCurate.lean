module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payel Bhattacharjee, Ravi Tandon, "CURATE:
   Scaling-up Differentially Private Causal Graph Discovery", arXiv:2409.19060 (v1),
   https://arxiv.org/abs/2409.19060. Original paper copyright (c) 2024 Payel Bhattacharjee,
   Ravi Tandon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19060.AdvancedComposition
public import TauCeti.Probability.Distributions.Laplace.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace Papers.arxiv_2409_19060

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability
open scoped ENNReal NNReal

public section

/-!
# Adaptive Privacy Budget Allocation for Constraint-Based CURATE: Core Bounds and DP-CI Test

Formalizes Section 3.1 (CI test count bounds, per-order Advanced Composition
budget update, the three-region randomized Laplace DP-CI test, and Lemma 1) and Appendix A
(Proof of Lemma 1) of Bhattacharjee and Tandon (2024),
*CURATE: Scaling-up Differentially Private Causal Graph Discovery* (`arXiv:2409.19060v1`).
-/

section TestCountBounds

/-- Data-agnostic upper bound `C(d, 2) * C(d - 2, i)` on the number of order-`i` conditional
independence tests on a `d`-vertex graph (Section 3.1, main.tex:227). -/
def agnosticTestBound (d i : ℕ) : ℕ :=
  Nat.choose d 2 * Nat.choose (d - 2) i

lemma agnosticTestBound_def (d i : ℕ) :
    agnosticTestBound d i = Nat.choose d 2 * Nat.choose (d - 2) i := by rfl

/-- Edge-aware upper bound `e * C(d - 2, i)` on the number of order-`i` conditional independence
tests given `e` surviving edges from order `i - 1` (Section 3.1, main.tex:227). -/
def edgeAwareTestBound (e d i : ℕ) : ℕ :=
  e * Nat.choose (d - 2) i

lemma edgeAwareTestBound_def (e d i : ℕ) :
    edgeAwareTestBound e d i = e * Nat.choose (d - 2) i := by rfl

/-- At initialization `e₀ = C(d, 2)`, the edge-aware test bound coincides with the data-agnostic
upper bound (Section 3.1, main.tex:273, 291). -/
theorem edgeAwareTestBound_completeGraph (d i : ℕ) :
    edgeAwareTestBound (Nat.choose d 2) d i = agnosticTestBound d i := by rfl

/-- Monotonicity of `edgeAwareTestBound` in the surviving edge count `e`. -/
theorem edgeAwareTestBound_mono {e₁ e₂ d i : ℕ} (he : e₁ ≤ e₂) :
    edgeAwareTestBound e₁ d i ≤ edgeAwareTestBound e₂ d i := by
  rw [edgeAwareTestBound_def, edgeAwareTestBound_def]
  exact Nat.mul_le_mul_right _ he

/-- Whenever the surviving edge count satisfies `e ≤ C(d, 2)`, the edge-aware test count bound
improves on the data-agnostic upper bound (Section 3.1, main.tex:227). -/
theorem edgeAwareTestBound_le_agnostic {e d i : ℕ} (he : e ≤ Nat.choose d 2) :
    edgeAwareTestBound e d i ≤ agnosticTestBound d i := by
  rw [edgeAwareTestBound_def, agnosticTestBound_def]
  exact Nat.mul_le_mul_right _ he

/-- Finite set of all order-`i` conditional independence test pairs `(e, S)` on a simple graph `G`
over `Fin d`, where `e ∈ G.edgeFinset` is a surviving edge and `S` is an `i`-element subset of
vertices not incident to `e` (Section 3.1, main.tex:227). -/
def orderCondTests {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (i : ℕ) :
    Finset (Sym2 (Fin d) × Finset (Fin d)) :=
  G.edgeFinset.biUnion fun e ↦
    ((Finset.univ.filter (fun v : Fin d ↦ v ∉ e)).powersetCard i).map
      ⟨Prod.mk e, Prod.mk_right_injective e⟩

lemma orderCondTests_def {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (i : ℕ) :
    orderCondTests G i =
      G.edgeFinset.biUnion fun e ↦
        ((Finset.univ.filter (fun v : Fin d ↦ v ∉ e)).powersetCard i).map
          ⟨Prod.mk e, Prod.mk_right_injective e⟩ := by rfl

lemma mem_orderCondTests {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (i : ℕ)
    (p : Sym2 (Fin d) × Finset (Fin d)) :
    p ∈ orderCondTests G i ↔
      p.1 ∈ G.edgeFinset ∧ p.2.card = i ∧ ∀ v ∈ p.2, v ∉ p.1 := by
  rw [orderCondTests_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨e, he, hp⟩
    rcases Finset.mem_map.mp hp with ⟨S, hS, hEq⟩
    rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩
    subst hEq
    exact ⟨he, hcard, fun v hv ↦ (Finset.mem_filter.mp (hsub hv)).2⟩
  · rintro ⟨he, hcard, hnot⟩
    refine ⟨p.1, he, Finset.mem_map.mpr ⟨p.2, Finset.mem_powersetCard.mpr ⟨?_, hcard⟩, ?_⟩⟩
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnot v hv⟩
    · cases p; rfl

private lemma card_filter_not_mem_edge {d : ℕ} (G : SimpleGraph (Fin d))
    {e : Sym2 (Fin d)} (he : e ∈ G.edgeSet) :
    (Finset.univ.filter (fun v : Fin d ↦ v ∉ e)).card = d - 2 := by
  have hdiag : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet he
  induction e using Sym2.ind with
  | _ u w =>
    have huw : u ≠ w := by rintro rfl; simp at hdiag
    have hset :
        Finset.univ.filter (fun v : Fin d ↦ v ∉ s(u, w)) =
          Finset.univ \ ({u, w} : Finset (Fin d)) := by ext v; simp
    rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair huw]

/-- Exact cardinality of the order-`i` conditional independence tests on `G`:
`|(orderCondTests G i)| = |E(G)| * C(d - 2, i) = edgeAwareTestBound |E(G)| d i`. -/
theorem card_orderCondTests_eq {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (i : ℕ) :
    (orderCondTests G i).card = edgeAwareTestBound G.edgeFinset.card d i := by
  unfold orderCondTests
  rw [Finset.card_biUnion]
  · have hterm :
        ∀ e ∈ G.edgeFinset,
          (((Finset.univ.filter (fun v : Fin d ↦ v ∉ e)).powersetCard i).map
            ⟨Prod.mk e, Prod.mk_right_injective e⟩).card = Nat.choose (d - 2) i := by
      intro e he
      rw [Finset.card_map, Finset.card_powersetCard,
        card_filter_not_mem_edge G (SimpleGraph.mem_edgeFinset.mp he)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, edgeAwareTestBound_def]
  · intro e₁ _ e₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_map.mp hp₁ with ⟨S₁, _, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨S₂, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

/-- The number of order-`i` conditional independence tests on `G` is bounded above by the
data-agnostic bound `agnosticTestBound d i = C(d, 2) * C(d - 2, i)`. -/
theorem card_orderCondTests_le_agnostic {d : ℕ} (G : SimpleGraph (Fin d))
    [DecidableRel G.Adj] (i : ℕ) :
    (orderCondTests G i).card ≤ agnosticTestBound d i := by
  rw [card_orderCondTests_eq]
  have hedge : G.edgeFinset.card ≤ Nat.choose d 2 := by
    calc
      G.edgeFinset.card ≤ (⊤ : SimpleGraph (Fin d)).edgeFinset.card :=
        Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)
      _ = Nat.choose d 2 := by
        rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  exact edgeAwareTestBound_le_agnostic hedge

/-- When `0 < e` and `i ≤ d - 2`, the edge-aware test count bound `e * C(d - 2, i)` is
strictly positive. -/
theorem edgeAwareTestBound_pos {e d i : ℕ} (he : 0 < e) (hi : i ≤ d - 2) :
    0 < edgeAwareTestBound e d i := by
  rw [edgeAwareTestBound_def]
  exact Nat.mul_pos he (Nat.choose_pos hi)

/-- PC-algorithm order-`i` conditional independence tests on `G` (`main.tex:206, 297`):
pairs `(e, S) ∈ orderCondTests G i` whose conditioning set `S` is contained in
`Adj(G, a) \ {b}` for at least one endpoint `a` of `e = s(a, b)`. -/
def pcOrderTests {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (i : ℕ) :
    Finset (Sym2 (Fin d) × Finset (Fin d)) :=
  (orderCondTests G i).filter fun p ↦
    ∃ a b : Fin d, p.1 = s(a, b) ∧ p.2 ⊆ (G.neighborFinset a).erase b

lemma pcOrderTests_def {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (i : ℕ) :
    pcOrderTests G i =
      (orderCondTests G i).filter fun p ↦
        ∃ a b : Fin d, p.1 = s(a, b) ∧ p.2 ⊆ (G.neighborFinset a).erase b := by rfl

@[simp]
lemma mem_pcOrderTests {d : ℕ} (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (i : ℕ)
    (p : Sym2 (Fin d) × Finset (Fin d)) :
    p ∈ pcOrderTests G i ↔
      p ∈ orderCondTests G i ∧
        ∃ a b : Fin d, p.1 = s(a, b) ∧ p.2 ⊆ (G.neighborFinset a).erase b := by
  rw [pcOrderTests_def, Finset.mem_filter]

/-- Every PC-algorithm order-`i` test belongs to `orderCondTests G i`. -/
theorem pcOrderTests_subset_orderCondTests {d : ℕ} (G : SimpleGraph (Fin d))
    [DecidableRel G.Adj] (i : ℕ) :
    pcOrderTests G i ⊆ orderCondTests G i := by
  rw [pcOrderTests_def]
  exact Finset.filter_subset _ _

/-- The number of PC-algorithm order-`i` tests on `G` is bounded above by the edge-aware
bound `edgeAwareTestBound G.edgeFinset.card d i` (Section 3.1, main.tex:227, 297). -/
theorem card_pcOrderTests_le_edgeAwareTestBound {d : ℕ} (G : SimpleGraph (Fin d))
    [DecidableRel G.Adj] (i : ℕ) :
    (pcOrderTests G i).card ≤ edgeAwareTestBound G.edgeFinset.card d i :=
  (Finset.card_le_card (pcOrderTests_subset_orderCondTests G i)).trans_eq
    (card_orderCondTests_eq G i)

/-- The number of PC-algorithm order-`i` tests on `G` is bounded above by the data-agnostic
bound `agnosticTestBound d i`. -/
theorem card_pcOrderTests_le_agnostic {d : ℕ} (G : SimpleGraph (Fin d))
    [DecidableRel G.Adj] (i : ℕ) :
    (pcOrderTests G i).card ≤ agnosticTestBound d i :=
  (Finset.card_le_card (pcOrderTests_subset_orderCondTests G i)).trans
    (card_orderCondTests_le_agnostic G i)

/-- On the complete graph `K_d = (⊤ : SimpleGraph (Fin d))`, every vertex not incident to `e`
is adjacent to both endpoints of `e`, so `pcOrderTests ⊤ i = orderCondTests ⊤ i`. -/
theorem pcOrderTests_top_eq_orderCondTests (d i : ℕ) :
    pcOrderTests (⊤ : SimpleGraph (Fin d)) i = orderCondTests (⊤ : SimpleGraph (Fin d)) i := by
  refine Finset.Subset.antisymm (pcOrderTests_subset_orderCondTests ⊤ i) ?_
  intro p hp
  rw [mem_pcOrderTests]
  refine ⟨hp, ?_⟩
  rcases p with ⟨e, S⟩
  unfold orderCondTests at hp
  rcases Finset.mem_biUnion.mp hp with ⟨e', he', hp'⟩
  rcases Finset.mem_map.mp hp' with ⟨S', hS', hEq⟩
  rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  have hdiag : ¬ e'.IsDiag := (⊤ : SimpleGraph (Fin d)).not_isDiag_of_mem_edgeSet
    (SimpleGraph.mem_edgeFinset.mp he')
  induction e' using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by rintro rfl; simp at hdiag
    refine ⟨a, b, rfl, ?_⟩
    intro v hv
    have hv_not : v ∉ s(a, b) :=
      (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hS').1 hv)).2
    have hva : v ≠ a := fun h ↦ hv_not (h ▸ Sym2.mem_mk_left a b)
    have hvb : v ≠ b := fun h ↦ hv_not (h ▸ Sym2.mem_mk_right a b)
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨hvb, hva.symm⟩

/-- Non-vacuity witness on the `Fin 3` path graph `0 - 1 - 2` at order `1`:
`(s(0, 1), {2}) ∈ pcOrderTests (SimpleGraph.pathGraph 3) 1`. -/
theorem card_pcOrderTests_pathGraph3_pos [DecidableRel (SimpleGraph.pathGraph 3).Adj] :
    0 < (pcOrderTests (SimpleGraph.pathGraph 3) 1).card := by
  refine Finset.card_pos.mpr ⟨(s(0, 1), {2}), (mem_pcOrderTests _ _ _).mpr ⟨?_, ?_⟩⟩
  · unfold orderCondTests
    refine Finset.mem_biUnion.mpr ⟨s(0, 1), SimpleGraph.mem_edgeFinset.mpr ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]; decide
    · refine Finset.mem_map.mpr ⟨{2}, Finset.mem_powersetCard.mpr ⟨?_, by simp⟩, rfl⟩
      intro v hv
      simp only [Finset.mem_singleton] at hv
      subst hv
      simp
  · refine ⟨1, 0, Sym2.eq_swap, ?_⟩
    intro v hv
    simp only [Finset.mem_singleton] at hv
    subst hv
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
    exact ⟨by decide, by decide⟩

/-- Separation witness on `Fin 3`: a single-edge subgraph `0 - 1` has `1` edge and `1`
order-`1` pair in `orderCondTests`, but `0` tests in `pcOrderTests`. -/
theorem exists_pcOrderTests_card_lt_orderCondTests_fin3 :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj),
      0 < G.edgeFinset.card ∧ (pcOrderTests G 1).card < (orderCondTests G 1).card := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
      symm := ⟨by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
      loopless := ⟨fun u h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩ }
  classical
  have hdec : DecidableRel G.Adj := Classical.decRel G.Adj
  refine ⟨G, hdec, ?_, ?_⟩
  · exact Finset.card_pos.mpr ⟨s(0, 1), SimpleGraph.mem_edgeFinset.mpr (Or.inl ⟨rfl, rfl⟩)⟩
  · refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨pcOrderTests_subset_orderCondTests G 1, ?_⟩)
    have hmem : (s(0, 1), ({2} : Finset (Fin 3))) ∈ orderCondTests G 1 := by
      unfold orderCondTests
      refine Finset.mem_biUnion.mpr ⟨s(0, 1), SimpleGraph.mem_edgeFinset.mpr (Or.inl ⟨rfl, rfl⟩),
        ?_⟩
      refine Finset.mem_map.mpr ⟨{2}, Finset.mem_powersetCard.mpr ⟨?_, by simp⟩, rfl⟩
      intro v hv
      simp only [Finset.mem_singleton] at hv
      subst hv
      simp
    have hnot : (s(0, 1), ({2} : Finset (Fin 3))) ∉ pcOrderTests G 1 := by
      rw [mem_pcOrderTests]
      rintro ⟨_, a, b, _, hsub⟩
      have h2 := hsub (Finset.mem_singleton_self 2)
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at h2
      rcases h2.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
    intro heq
    exact hnot (heq ▸ hmem)

/-- Strict separation witness on the connected `Fin 4` path graph `0 - 1 - 2 - 3` at order `1`:
`pcOrderTests` is nonempty and strictly smaller than `orderCondTests`. -/
theorem card_pcOrderTests_pathGraph4_lt [DecidableRel (SimpleGraph.pathGraph 4).Adj] :
    0 < (pcOrderTests (SimpleGraph.pathGraph 4) 1).card ∧
      (pcOrderTests (SimpleGraph.pathGraph 4) 1).card <
        (orderCondTests (SimpleGraph.pathGraph 4) 1).card := by
  refine ⟨Finset.card_pos.mpr ⟨(s(0, 1), {2}), (mem_pcOrderTests _ _ _).mpr ⟨?_, ?_⟩⟩, ?_⟩
  · unfold orderCondTests
    refine Finset.mem_biUnion.mpr ⟨s(0, 1), SimpleGraph.mem_edgeFinset.mpr ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]; decide
    · refine Finset.mem_map.mpr ⟨{2}, Finset.mem_powersetCard.mpr ⟨?_, by simp⟩, rfl⟩
      intro v hv
      simp only [Finset.mem_singleton] at hv
      subst hv
      simp
  · refine ⟨1, 0, Sym2.eq_swap, ?_⟩
    intro v hv
    simp only [Finset.mem_singleton] at hv
    subst hv
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
    exact ⟨by decide, by decide⟩
  · refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨pcOrderTests_subset_orderCondTests _ 1, ?_⟩)
    have hmem : (s(0, 1), ({3} : Finset (Fin 4))) ∈ orderCondTests (SimpleGraph.pathGraph 4) 1 := by
      unfold orderCondTests
      refine Finset.mem_biUnion.mpr ⟨s(0, 1), SimpleGraph.mem_edgeFinset.mpr ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]; decide
      · refine Finset.mem_map.mpr ⟨{3}, Finset.mem_powersetCard.mpr ⟨?_, by simp⟩, rfl⟩
        intro v hv
        simp only [Finset.mem_singleton] at hv
        subst hv
        simp
    have hnot : (s(0, 1), ({3} : Finset (Fin 4))) ∉ pcOrderTests (SimpleGraph.pathGraph 4) 1 := by
      rw [mem_pcOrderTests]
      rintro ⟨_, a, b, heq, hsub⟩
      have h3 := hsub (Finset.mem_singleton_self 3)
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at h3
      fin_cases a <;> fin_cases b <;> revert heq h3 <;> decide
    intro heq
    exact hnot (heq ▸ hmem)

end TestCountBounds

section OrderComposition

/-- Remaining privacy budget `ε_Total^{(i+1)} = ε_Total^{(i)} - ε_curate^{(i)}` passed to the
next order `i + 1` (Section 3.1, main.tex:271, 305). -/
noncomputable def remainingBudgetNext (εTot t ε δ' : ℝ) : ℝ :=
  εTot - orderCurateEps t ε δ'

lemma remainingBudgetNext_def (εTot t ε δ' : ℝ) :
    remainingBudgetNext εTot t ε δ' = εTot - orderCurateEps t ε δ' := by rfl

/-- If the cumulative leakage across orders `i .. d - 2` is bounded by `εTot` and `0 ≤ t j`,
then each individual order `k ∈ [i, d - 2]` has leakage at most `εTot` (Section 3.1,
main.tex:229). -/
theorem sum_orderCurateEps_le_of_budget {i d k : ℕ} {t ε : ℕ → ℝ} {δ' εTot : ℝ}
    (ht : ∀ j ∈ Finset.Icc i (d - 2), 0 ≤ t j)
    (hsum : ∑ j ∈ Finset.Icc i (d - 2), orderCurateEps (t j) (ε j) δ' ≤ εTot)
    (hk : k ∈ Finset.Icc i (d - 2)) :
    orderCurateEps (t k) (ε k) δ' ≤ εTot := by
  have hsingle :
      orderCurateEps (t k) (ε k) δ' ≤
        ∑ j ∈ Finset.Icc i (d - 2), orderCurateEps (t j) (ε j) δ' :=
    Finset.single_le_sum (fun j hj ↦ orderCurateEps_nonneg (ht j hj)) hk
  exact hsingle.trans hsum

/-- Consequently, when `i ≤ d - 2` and the tail budget constraint holds, the remaining budget
`remainingBudgetNext εTot (t i) (ε i) δ'` for order `i + 1` is nonnegative. -/
theorem remainingBudgetNext_nonneg_of_budget {i d : ℕ} {t ε : ℕ → ℝ} {δ' εTot : ℝ}
    (hd : 2 ≤ d) (hi : i ≤ d - 2)
    (ht : ∀ j ∈ Finset.Icc i (d - 2), 0 ≤ t j)
    (hsum : ∑ j ∈ Finset.Icc i (d - 2), orderCurateEps (t j) (ε j) δ' ≤ εTot) :
    0 ≤ remainingBudgetNext εTot (t i) (ε i) δ' := by
  have hi2 : i + 2 ≤ d := Nat.add_le_of_le_sub hd hi
  rw [remainingBudgetNext_def, sub_nonneg]
  exact sum_orderCurateEps_le_of_budget ht hsum
    (Finset.left_mem_Icc.mpr (Nat.le_sub_of_add_le hi2))

end OrderComposition

section RandomizedDPCITest

/-- Probability that the three-region randomized Laplace DP-CI test keeps the edge `(v_a, v_b)`
at unperturbed statistic `f`, threshold `T`, margins `(β₁, β₂)`, `ℓ₁`-sensitivity `Δ₁`, and
privacy budget `ε` (Section 3.1, main.tex:231–236; Appendix A, main.tex:438–443). -/
noncomputable def ciTestKeepProb (f T β₁ β₂ Δ₁ ε : ℝ) : ℝ :=
  (laplaceMeasure 0 (Δ₁ / ε)).real {z | f + z < T * (1 - β₁)} +
    (1 / 2) * (laplaceMeasure 0 (Δ₁ / ε)).real
      {z | f + z ∈ Set.Icc (T * (1 - β₁)) (T * (1 + β₂))}

lemma ciTestKeepProb_def (f T β₁ β₂ Δ₁ ε : ℝ) :
    ciTestKeepProb f T β₁ β₂ Δ₁ ε =
      (laplaceMeasure 0 (Δ₁ / ε)).real {z | f + z < T * (1 - β₁)} +
        (1 / 2) * (laplaceMeasure 0 (Δ₁ / ε)).real
          {z | f + z ∈ Set.Icc (T * (1 - β₁)) (T * (1 + β₂))} := by rfl

/-- Probability that the three-region randomized Laplace DP-CI test deletes the edge `(v_a, v_b)`
at unperturbed statistic `f`, threshold `T`, margins `(β₁, β₂)`, `ℓ₁`-sensitivity `Δ₁`, and
privacy budget `ε` (Section 3.1, main.tex:231–236; Appendix A, main.tex:438–443). -/
noncomputable def ciTestDelProb (f T β₁ β₂ Δ₁ ε : ℝ) : ℝ :=
  (laplaceMeasure 0 (Δ₁ / ε)).real {z | T * (1 + β₂) < f + z} +
    (1 / 2) * (laplaceMeasure 0 (Δ₁ / ε)).real
      {z | f + z ∈ Set.Icc (T * (1 - β₁)) (T * (1 + β₂))}

lemma ciTestDelProb_def (f T β₁ β₂ Δ₁ ε : ℝ) :
    ciTestDelProb f T β₁ β₂ Δ₁ ε =
      (laplaceMeasure 0 (Δ₁ / ε)).real {z | T * (1 + β₂) < f + z} +
        (1 / 2) * (laplaceMeasure 0 (Δ₁ / ε)).real
          {z | f + z ∈ Set.Icc (T * (1 - β₁)) (T * (1 + β₂))} := by rfl

/-- For `Δ₁ > 0`, `ε > 0`, `T ≥ 0`, and `β₁, β₂ ≥ 0`, the three decision regions partition `ℝ`
and `ciTestKeepProb + ciTestDelProb = 1`. -/
theorem ciTestKeepProb_add_delProb {f T β₁ β₂ Δ₁ ε : ℝ}
    (hΔ : 0 < Δ₁) (hε : 0 < ε) (hT : 0 ≤ T) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    ciTestKeepProb f T β₁ β₂ Δ₁ ε + ciTestDelProb f T β₁ β₂ Δ₁ ε = 1 := by
  let μ : Measure ℝ := laplaceMeasure 0 (Δ₁ / ε)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_laplaceMeasure (div_pos hΔ hε) 0
  let a : ℝ := T * (1 - β₁) - f
  let b : ℝ := T * (1 + β₂) - f
  have hab : a ≤ b := by
    dsimp [a, b]
    nlinarith
  have hset₁ : {z : ℝ | f + z < T * (1 - β₁)} = Set.Iio a := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Iio, a]
    constructor <;> intro h <;> linarith
  have hset₂ : {z : ℝ | f + z ∈ Set.Icc (T * (1 - β₁)) (T * (1 + β₂))} = Set.Icc a b := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, a, b]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hset₃ : {z : ℝ | T * (1 + β₂) < f + z} = Set.Ioi b := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, b]
    constructor <;> intro h <;> linarith
  have hdisj₁ : Disjoint (Set.Iio a) (Set.Icc a b) :=
    Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_lt_of_ge hz2.1 hz1
  have hdisj₂ : Disjoint (Set.Iic b) (Set.Ioi b) :=
    Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_lt_of_ge hz1 hz2
  have hu₁ : μ.real (Set.Iio a) + μ.real (Set.Icc a b) = μ.real (Set.Iic b) := by
    rw [← measureReal_union hdisj₁ measurableSet_Icc, Set.Iio_union_Icc_eq_Iic hab]
  have hu₂ : μ.real (Set.Iic b) + μ.real (Set.Ioi b) = 1 := by
    rw [← measureReal_union hdisj₂ measurableSet_Ioi, Set.Iic_union_Ioi, probReal_univ]
  rw [ciTestKeepProb_def, ciTestDelProb_def]
  change μ.real {z | f + z < T * (1 - β₁)} +
      (1 / 2) * μ.real {z | f + z ∈ Set.Icc (T * (1 - β₁)) (T * (1 + β₂))} +
      (μ.real {z | T * (1 + β₂) < f + z} +
        (1 / 2) * μ.real {z | f + z ∈ Set.Icc (T * (1 - β₁)) (T * (1 + β₂))}) = 1
  rw [hset₁, hset₂, hset₃]
  linarith

/-- Output distribution on `Bool` (`true` = keep edge, `false` = delete edge) of the
three-region randomized Laplace DP-CI test (Section 3.1, main.tex:231–236). -/
noncomputable def dpCITestMeasure (f T β₁ β₂ Δ₁ ε : ℝ) : Measure Bool :=
  (laplaceMeasure 0 (Δ₁ / ε)).bind fun z ↦
    if f + z < T * (1 - β₁) then Measure.dirac true
    else if T * (1 + β₂) < f + z then Measure.dirac false
    else (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

lemma dpCITestMeasure_def (f T β₁ β₂ Δ₁ ε : ℝ) :
    dpCITestMeasure f T β₁ β₂ Δ₁ ε =
      (laplaceMeasure 0 (Δ₁ / ε)).bind fun z ↦
        if f + z < T * (1 - β₁) then Measure.dirac true
        else if T * (1 + β₂) < f + z then Measure.dirac false
        else (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by rfl

private noncomputable def dpCITestKernel (T β₁ β₂ w : ℝ) : Measure Bool :=
  if w < T * (1 - β₁) then Measure.dirac true
  else if T * (1 + β₂) < w then Measure.dirac false
  else (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma measurable_dpCITestKernel (T β₁ β₂ : ℝ) :
    Measurable (dpCITestKernel T β₁ β₂) := by
  unfold dpCITestKernel
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

private lemma dpCITestKernel_univ (T β₁ β₂ w : ℝ) :
    dpCITestKernel T β₁ β₂ w Set.univ = 1 := by
  unfold dpCITestKernel
  split_ifs <;> simp [ENNReal.inv_two_add_inv_two]

/-- For `Δ₁ > 0` and `ε > 0`, `dpCITestMeasure` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_dpCITestMeasure {f T β₁ β₂ Δ₁ ε : ℝ}
    (hΔ : 0 < Δ₁) (hε : 0 < ε) :
    IsProbabilityMeasure (dpCITestMeasure f T β₁ β₂ Δ₁ ε) := by
  have _ : IsProbabilityMeasure (laplaceMeasure 0 (Δ₁ / ε)) :=
    isProbabilityMeasure_laplaceMeasure (div_pos hΔ hε) 0
  have hm : Measurable (fun z : ℝ ↦ dpCITestKernel T β₁ β₂ (f + z)) :=
    (measurable_dpCITestKernel T β₁ β₂).comp (measurable_const.add measurable_id)
  refine ⟨?_⟩
  rw [dpCITestMeasure_def]
  change ((laplaceMeasure 0 (Δ₁ / ε)).bind fun z ↦ dpCITestKernel T β₁ β₂ (f + z)) Set.univ = 1
  rw [Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
  have huniv : ∀ z : ℝ, dpCITestKernel T β₁ β₂ (f + z) Set.univ = 1 :=
    fun z ↦ dpCITestKernel_univ T β₁ β₂ (f + z)
  simp_rw [huniv]
  simp

/-- The real probability of keeping the edge under `dpCITestMeasure` equals `ciTestKeepProb`. -/
theorem dpCITestMeasure_real_true {f T β₁ β₂ Δ₁ ε : ℝ}
    (hΔ : 0 < Δ₁) (hε : 0 < ε) :
    (dpCITestMeasure f T β₁ β₂ Δ₁ ε).real {true} = ciTestKeepProb f T β₁ β₂ Δ₁ ε := by
  let μ : Measure ℝ := laplaceMeasure 0 (Δ₁ / ε)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_laplaceMeasure (div_pos hΔ hε) 0
  have hm : Measurable (fun z : ℝ ↦ dpCITestKernel T β₁ β₂ (f + z)) :=
    (measurable_dpCITestKernel T β₁ β₂).comp (measurable_const.add measurable_id)
  let s₁ : Set ℝ := {z | f + z < T * (1 - β₁)}
  let s₂ : Set ℝ := {z | f + z ∈ Set.Icc (T * (1 - β₁)) (T * (1 + β₂))}
  have hs₁ : MeasurableSet s₁ :=
    measurableSet_lt (measurable_const.add measurable_id) measurable_const
  have hs₂ : MeasurableSet s₂ :=
    measurableSet_Icc.preimage (measurable_const.add measurable_id)
  have hpt :
      ∀ z : ℝ,
        dpCITestKernel T β₁ β₂ (f + z) {true} =
          s₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) z + s₂.indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) z := by
    intro z
    unfold dpCITestKernel
    by_cases h1 : f + z < T * (1 - β₁)
    · have hmem1 : z ∈ s₁ := h1
      have hnot2 : z ∉ s₂ := fun hz ↦ not_lt_of_ge hz.1 h1
      simp only [h1, ↓reduceIte, Measure.dirac_apply' _ (measurableSet_singleton true),
        Set.indicator_of_mem (Set.mem_singleton true), Pi.one_apply, Set.indicator_of_mem hmem1,
        Set.indicator_of_notMem hnot2, add_zero]
    · by_cases h2 : T * (1 + β₂) < f + z
      · have hnot1 : z ∉ s₁ := h1
        have hnot2 : z ∉ s₂ := fun hz ↦ not_lt_of_ge hz.2 h2
        simp only [h1, ↓reduceIte, h2, Measure.dirac_apply' _ (measurableSet_singleton true),
          Set.mem_singleton_iff, Bool.false_eq_true, Set.indicator_of_notMem, not_false_eq_true,
          Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2, add_zero]
      · have hnot1 : z ∉ s₁ := h1
        have hmem2 : z ∈ s₂ := ⟨le_of_not_gt h1, le_of_not_gt h2⟩
        simp only [h1, ↓reduceIte, h2, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton true),
          Set.indicator_of_mem (Set.mem_singleton true), Pi.one_apply, Set.mem_singleton_iff,
          Bool.false_eq_true, not_false_eq_true, Set.indicator_of_notMem, mul_one, mul_zero,
          add_zero, Set.indicator_of_notMem hnot1, Set.indicator_of_mem hmem2, zero_add]
  have hmeas_eq :
      dpCITestMeasure f T β₁ β₂ Δ₁ ε {true} = μ s₁ + (1 / 2 : ℝ≥0∞) * μ s₂ := by
    rw [dpCITestMeasure_def]
    change (μ.bind fun z ↦ dpCITestKernel T β₁ β₂ (f + z)) {true} = _
    rw [Measure.bind_apply (measurableSet_singleton true) hm.aemeasurable]
    simp_rw [hpt]
    rw [lintegral_add_left (measurable_const.indicator hs₁)
        (fun z ↦ s₂.indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) z),
      lintegral_indicator hs₁, lintegral_indicator hs₂]
    simp
  rw [Measure.real, hmeas_eq,
    ENNReal.toReal_add (measure_ne_top μ s₁)
      (ENNReal.mul_ne_top (by simp) (measure_ne_top μ s₂)),
    ENNReal.toReal_mul]
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hhalf, ciTestKeepProb_def]
  rfl

/-- The real probability of deleting the edge under `dpCITestMeasure` equals `ciTestDelProb`. -/
theorem dpCITestMeasure_real_false {f T β₁ β₂ Δ₁ ε : ℝ}
    (hΔ : 0 < Δ₁) (hε : 0 < ε) (hT : 0 ≤ T) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    (dpCITestMeasure f T β₁ β₂ Δ₁ ε).real {false} = ciTestDelProb f T β₁ β₂ Δ₁ ε := by
  have _ : IsProbabilityMeasure (dpCITestMeasure f T β₁ β₂ Δ₁ ε) :=
    isProbabilityMeasure_dpCITestMeasure hΔ hε
  have hdisj : Disjoint ({true} : Set Bool) {false} := by simp
  have huniv : ({true} : Set Bool) ∪ {false} = Set.univ := by ext b; cases b <;> simp
  have hsum :
      (dpCITestMeasure f T β₁ β₂ Δ₁ ε).real {true} +
        (dpCITestMeasure f T β₁ β₂ Δ₁ ε).real {false} = 1 := by
    rw [← measureReal_union hdisj (measurableSet_singleton false), huniv, probReal_univ]
  have htrue := dpCITestMeasure_real_true (f := f) (T := T) (β₁ := β₁) (β₂ := β₂) hΔ hε
  have hprob := ciTestKeepProb_add_delProb (f := f) hΔ hε hT hβ₁ hβ₂
  linarith

/-- **Pure `ε`-DP of the Laplace Mechanism** (Section 3.1, main.tex:228, 237; Appendix A,
main.tex:438): perturbing a query `q : (Fin n → Z) → ℝ` of scalar `ℓ₁`-sensitivity `Δ₁ > 0`
with `Lap(Δ₁ / ε)` satisfies pure `ε`-differential privacy (`IsPureDPMechanism`). -/
theorem laplaceMechanism_isPureDP {Z : Type*} {n : ℕ}
    {q : (Fin n → Z) → ℝ} {Δ₁ ε : ℝ}
    (hΔ : 0 < Δ₁) (hε : 0 < ε) (hq : HasScalarL1Sensitivity q Δ₁) :
    IsPureDPMechanism
      (fun D ↦ (laplaceMeasure 0 (Δ₁ / ε)).map (fun z ↦ q D + z)) ε := by
  have hmap :
      (fun D ↦ (laplaceMeasure 0 (Δ₁ / ε)).map (fun z ↦ q D + z)) =
        fun D ↦ laplaceMeasure (q D) (Δ₁ / ε) := by
    funext D
    have hfun : (fun z : ℝ ↦ q D + z) = (· + q D) := funext fun z ↦ add_comm (q D) z
    rw [hfun, laplaceMeasure_map_add_const, zero_add]
  rw [isPureDPMechanism_iff, hmap]
  exact isDifferentiallyPrivate_laplaceScalar hΔ hε ((hasScalarL1Sensitivity_iff q Δ₁).mp hq)

private noncomputable def fairCoinBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma fairCoinBool_fiber_eq (T β₁ β₂ : ℝ) (E : Set Bool) (w : ℝ) :
    fairCoinBool {b : Bool |
      (if w < T * (1 - β₁) then true else if T * (1 + β₂) < w then false else b) ∈ E} =
      dpCITestKernel T β₁ β₂ w E := by
  classical
  unfold fairCoinBool dpCITestKernel
  by_cases h1 : w < T * (1 - β₁)
  · by_cases ht : true ∈ E <;> simp [h1, ht, ENNReal.inv_two_add_inv_two]
  · by_cases h2 : T * (1 + β₂) < w
    · by_cases hf : false ∈ E <;> simp [h1, h2, hf, ENNReal.inv_two_add_inv_two]
    · simp [h1, h2]

/-- **Pure `ε`-DP of the Randomized DP-CI Test** (Section 3.1, main.tex:228, 237):
applying the three-region randomized thresholding rule to a Laplace-perturbed query of
`ℓ₁`-sensitivity `Δ₁ > 0` preserves pure `ε`-differential privacy via post-processing. -/
theorem dpCITestMeasure_isPureDP {Z : Type*} {n : ℕ}
    {q : (Fin n → Z) → ℝ} {T β₁ β₂ Δ₁ ε : ℝ}
    (hΔ : 0 < Δ₁) (hε : 0 < ε) (hq : HasScalarL1Sensitivity q Δ₁) :
    IsPureDPMechanism (fun D ↦ dpCITestMeasure (q D) T β₁ β₂ Δ₁ ε) ε := by
  have _ : IsProbabilityMeasure fairCoinBool := by
    refine ⟨?_⟩
    simp [fairCoinBool, ENNReal.inv_two_add_inv_two]
  have hlap :
      IsDifferentiallyPrivate
        (fun D ↦ (laplaceMeasure 0 (Δ₁ / ε)).map (fun z ↦ q D + z)) ε 0 :=
    (isPureDPMechanism_iff _ _).mp (laplaceMechanism_isPureDP hΔ hε hq)
  have hprod :
      IsApproxDPMechanism
        (fun D ↦ ((laplaceMeasure 0 (Δ₁ / ε)).map (fun z ↦ q D + z)).prod fairCoinBool) ε 0 := by
    rw [isApproxDPMechanism_iff]
    simpa using hlap.prod (isDifferentiallyPrivate_const (n := n) (Z := Z) fairCoinBool)
  let g : ℝ × Bool → Bool := fun p ↦
    if p.1 < T * (1 - β₁) then true
    else if T * (1 + β₂) < p.1 then false
    else p.2
  have hg : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
        measurable_snd)
  have hpost := hprod.postProcess hg
  have heq :
      (fun D ↦ (((laplaceMeasure 0 (Δ₁ / ε)).map (fun z ↦ q D + z)).prod fairCoinBool).map g) =
        fun D ↦ dpCITestMeasure (q D) T β₁ β₂ Δ₁ ε := by
    funext D
    ext E hE
    rw [Measure.map_apply hg hE, Measure.prod_apply (hg hE)]
    have hm_fib : Measurable (fun w : ℝ ↦ fairCoinBool (Prod.mk w ⁻¹' g ⁻¹' E)) := by
      have hset :
          ∀ w : ℝ, fairCoinBool (Prod.mk w ⁻¹' g ⁻¹' E) = dpCITestKernel T β₁ β₂ w E :=
        fun w ↦ fairCoinBool_fiber_eq T β₁ β₂ E w
      simp_rw [hset]
      exact (Measure.measurable_coe hE).comp (measurable_dpCITestKernel T β₁ β₂)
    rw [lintegral_map hm_fib (measurable_const_add (q D))]
    have hm_k : Measurable (fun z : ℝ ↦ dpCITestKernel T β₁ β₂ (q D + z)) :=
      (measurable_dpCITestKernel T β₁ β₂).comp (measurable_const.add measurable_id)
    rw [dpCITestMeasure_def]
    change ∫⁻ z, fairCoinBool (Prod.mk (q D + z) ⁻¹' g ⁻¹' E) ∂laplaceMeasure 0 (Δ₁ / ε) =
      ((laplaceMeasure 0 (Δ₁ / ε)).bind fun z ↦ dpCITestKernel T β₁ β₂ (q D + z)) E
    rw [Measure.bind_apply hE hm_k.aemeasurable]
    congr 1
    funext z
    exact fairCoinBool_fiber_eq T β₁ β₂ E (q D + z)
  rw [isPureDPMechanism_iff, ← isApproxDPMechanism_iff, ← heq]
  exact hpost

end RandomizedDPCITest

section Lemma1ErrorBounds

/-- Margin-region probability `ℙ(f + Z ∈ [T(1 - β₁), T(1 + β₂)])` under `Z ~ Lap(Δ₁ / ε)`
appearing in the definitions of `c₁` and `c₂` in Appendix A (main.tex:457, 480). -/
noncomputable def typeIMarginProb (f T β₁ β₂ Δ₁ ε : ℝ) : ℝ :=
  (laplaceMeasure 0 (Δ₁ / ε)).real {z | f + z ∈ Set.Icc (T * (1 - β₁)) (T * (1 + β₂))}

lemma typeIMarginProb_def (f T β₁ β₂ Δ₁ ε : ℝ) :
    typeIMarginProb f T β₁ β₂ Δ₁ ε =
      (laplaceMeasure 0 (Δ₁ / ε)).real
        {z | f + z ∈ Set.Icc (T * (1 - β₁)) (T * (1 + β₂))} := by rfl

/-- The margin-region probability lies in `[0, 1]` for `Δ₁ > 0` and `ε > 0`. -/
theorem typeIMarginProb_mem_Icc {f T β₁ β₂ Δ₁ ε : ℝ} (hΔ : 0 < Δ₁) (hε : 0 < ε) :
    typeIMarginProb f T β₁ β₂ Δ₁ ε ∈ Set.Icc 0 1 := by
  have _ : IsProbabilityMeasure (laplaceMeasure 0 (Δ₁ / ε)) :=
    isProbabilityMeasure_laplaceMeasure (div_pos hΔ hε) 0
  rw [typeIMarginProb_def]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Per-order Type-I surrogate error bound `q_i^{(1)} = c₁ / 2 + (1 / 2) * exp(-T * β₁ * ε / Δ₁)`
(Lemma 1, main.tex:241). -/
noncomputable def qBoundTypeI (c₁ T β₁ Δ₁ ε : ℝ) : ℝ :=
  c₁ / 2 + (1 / 2) * Real.exp (-T * β₁ * ε / Δ₁)

lemma qBoundTypeI_def (c₁ T β₁ Δ₁ ε : ℝ) :
    qBoundTypeI c₁ T β₁ Δ₁ ε = c₁ / 2 + (1 / 2) * Real.exp (-T * β₁ * ε / Δ₁) := by rfl

/-- Per-order Type-II surrogate error bound `q_i^{(2)} = c₂ / 2 + (1 / 2) * exp(-T * β₂ * ε / Δ₁)`
(Lemma 1, main.tex:243). -/
noncomputable def qBoundTypeII (c₂ T β₂ Δ₁ ε : ℝ) : ℝ :=
  c₂ / 2 + (1 / 2) * Real.exp (-T * β₂ * ε / Δ₁)

lemma qBoundTypeII_def (c₂ T β₂ Δ₁ ε : ℝ) :
    qBoundTypeII c₂ T β₂ Δ₁ ε = c₂ / 2 + (1 / 2) * Real.exp (-T * β₂ * ε / Δ₁) := by rfl

/-- When `c₁ ∈ [0, 1]`, `T ≥ 0`, `β₁ ≥ 0`, `Δ₁ > 0`, and `ε ≥ 0`, `qBoundTypeI` lies in `[0, 1]`. -/
theorem qBoundTypeI_mem_Icc {c₁ T β₁ Δ₁ ε : ℝ}
    (hc₁ : c₁ ∈ Set.Icc 0 1) (hT : 0 ≤ T) (hβ₁ : 0 ≤ β₁) (hΔ : 0 < Δ₁) (hε : 0 ≤ ε) :
    qBoundTypeI c₁ T β₁ Δ₁ ε ∈ Set.Icc 0 1 := by
  rw [qBoundTypeI_def]
  have hnonpos : -T * β₁ * ε / Δ₁ ≤ 0 := by
    have hnum : 0 ≤ T * β₁ * ε := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le
  have hexp0 : 0 ≤ Real.exp (-T * β₁ * ε / Δ₁) := (Real.exp_pos _).le
  have hexp1 : Real.exp (-T * β₁ * ε / Δ₁) ≤ 1 := Real.exp_le_one_iff.mpr hnonpos
  exact ⟨by linarith [hc₁.1], by linarith [hc₁.2]⟩

/-- When `c₂ ∈ [0, 1]`, `T ≥ 0`, `β₂ ≥ 0`, `Δ₁ > 0`, and `ε ≥ 0`,
`qBoundTypeII` lies in `[0, 1]`. -/
theorem qBoundTypeII_mem_Icc {c₂ T β₂ Δ₁ ε : ℝ}
    (hc₂ : c₂ ∈ Set.Icc 0 1) (hT : 0 ≤ T) (hβ₂ : 0 ≤ β₂) (hΔ : 0 < Δ₁) (hε : 0 ≤ ε) :
    qBoundTypeII c₂ T β₂ Δ₁ ε ∈ Set.Icc 0 1 := by
  rw [qBoundTypeII_def]
  have hnonpos : -T * β₂ * ε / Δ₁ ≤ 0 := by
    have hnum : 0 ≤ T * β₂ * ε := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le
  have hexp0 : 0 ≤ Real.exp (-T * β₂ * ε / Δ₁) := (Real.exp_pos _).le
  have hexp1 : Real.exp (-T * β₂ * ε / Δ₁) ≤ 1 := Real.exp_le_one_iff.mpr hnonpos
  exact ⟨by linarith [hc₂.1], by linarith [hc₂.2]⟩

/-- **Laplace Lower-Tail Bound for Type-I Error** (Appendix A, main.tex:460–465):
when `f > T ≥ 0`, `β₁ ≥ 0`, `Δ₁ > 0`, and `ε > 0`,
`ℙ(f + Z < T(1 - β₁)) ≤ (1 / 2) * exp(-T * β₁ * ε / Δ₁)`. -/
private theorem laplace_typeI_tail_le {f T β₁ Δ₁ ε : ℝ}
    (hΔ : 0 < Δ₁) (hε : 0 < ε) (hT : 0 ≤ T) (hβ₁ : 0 ≤ β₁) (hf : T < f) :
    (laplaceMeasure 0 (Δ₁ / ε)).real {z | f + z < T * (1 - β₁)} ≤
      (1 / 2) * Real.exp (-T * β₁ * ε / Δ₁) := by
  have hb : 0 < Δ₁ / ε := div_pos hΔ hε
  have _ : IsProbabilityMeasure (laplaceMeasure 0 (Δ₁ / ε)) :=
    isProbabilityMeasure_laplaceMeasure hb 0
  let x : ℝ := T * (1 - β₁) - f
  have hx0 : x ≤ 0 := by
    dsimp [x]
    nlinarith
  have hsub : {z : ℝ | f + z < T * (1 - β₁)} ⊆ Set.Iic x := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    simp only [Set.mem_Iic, x]
    linarith
  have hmono :
      (laplaceMeasure 0 (Δ₁ / ε)).real {z | f + z < T * (1 - β₁)} ≤
        (laplaceMeasure 0 (Δ₁ / ε)).real (Set.Iic x) :=
    measureReal_mono hsub
  rw [measureReal_Iic_laplaceMeasure_of_le hb hx0] at hmono
  have hx_bound : (x - 0) / (Δ₁ / ε) ≤ -T * β₁ * ε / Δ₁ := by
    have hnum : x - 0 ≤ -T * β₁ := by
      dsimp [x]
      nlinarith
    have hdiv : (x - 0) / (Δ₁ / ε) ≤ (-T * β₁) / (Δ₁ / ε) :=
      div_le_div_of_nonneg_right hnum hb.le
    have hsimpl : (-T * β₁) / (Δ₁ / ε) = -T * β₁ * ε / Δ₁ := by
      field_simp [hΔ.ne', hε.ne']
    exact hdiv.trans_eq hsimpl
  calc
    (laplaceMeasure 0 (Δ₁ / ε)).real {z | f + z < T * (1 - β₁)}
      ≤ Real.exp ((x - 0) / (Δ₁ / ε)) / 2 := hmono
    _ ≤ Real.exp (-T * β₁ * ε / Δ₁) / 2 :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hx_bound) (by norm_num)
    _ = (1 / 2) * Real.exp (-T * β₁ * ε / Δ₁) := by ring

/-- **Laplace Upper-Tail Bound for Type-II Error** (Appendix A, main.tex:486–493):
when `f < T`, `T ≥ 0`, `β₂ ≥ 0`, `Δ₁ > 0`, and `ε > 0`,
`ℙ(f + Z > T(1 + β₂)) ≤ (1 / 2) * exp(-T * β₂ * ε / Δ₁)`. -/
private theorem laplace_typeII_tail_le {f T β₂ Δ₁ ε : ℝ}
    (hΔ : 0 < Δ₁) (hε : 0 < ε) (hT : 0 ≤ T) (hβ₂ : 0 ≤ β₂) (hf : f < T) :
    (laplaceMeasure 0 (Δ₁ / ε)).real {z | T * (1 + β₂) < f + z} ≤
      (1 / 2) * Real.exp (-T * β₂ * ε / Δ₁) := by
  have hb : 0 < Δ₁ / ε := div_pos hΔ hε
  let x : ℝ := T * (1 + β₂) - f
  have hx0 : 0 ≤ x := by
    dsimp [x]
    nlinarith
  have heq : {z : ℝ | T * (1 + β₂) < f + z} = Set.Ioi x := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, x]
    constructor <;> intro h <;> linarith
  rw [heq, measureReal_Ioi_laplaceMeasure hb hx0]
  have hx_bound : -(x - 0) / (Δ₁ / ε) ≤ -T * β₂ * ε / Δ₁ := by
    have hnum : -(x - 0) ≤ -T * β₂ := by
      dsimp [x]
      nlinarith
    have hdiv : -(x - 0) / (Δ₁ / ε) ≤ (-T * β₂) / (Δ₁ / ε) :=
      div_le_div_of_nonneg_right hnum hb.le
    have hsimpl : (-T * β₂) / (Δ₁ / ε) = -T * β₂ * ε / Δ₁ := by
      field_simp [hΔ.ne', hε.ne']
    exact hdiv.trans_eq hsimpl
  calc
    Real.exp (-(x - 0) / (Δ₁ / ε)) / 2
      ≤ Real.exp (-T * β₂ * ε / Δ₁) / 2 :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hx_bound) (by norm_num)
    _ = (1 / 2) * Real.exp (-T * β₂ * ε / Δ₁) := by ring

/-- **Lemma 1 (Type-I Surrogate Error Bound, main.tex:241, 449–455)**:
when `f > T ≥ 0`, `β₁ ≥ 0`, `Δ₁ > 0`, `ε > 0`, and `typeIMarginProb f T β₁ β₂ Δ₁ ε ≤ c₁`,
`ciTestKeepProb f T β₁ β₂ Δ₁ ε ≤ qBoundTypeI c₁ T β₁ Δ₁ ε`. -/
theorem cb_curate_lemma1_typeI {f T β₁ β₂ Δ₁ ε c₁ : ℝ}
    (hΔ : 0 < Δ₁) (hε : 0 < ε) (hT : 0 ≤ T) (hβ₁ : 0 ≤ β₁) (hf : T < f)
    (hc₁ : typeIMarginProb f T β₁ β₂ Δ₁ ε ≤ c₁) :
    ciTestKeepProb f T β₁ β₂ Δ₁ ε ≤ qBoundTypeI c₁ T β₁ Δ₁ ε := by
  rw [ciTestKeepProb_def, qBoundTypeI_def, ← typeIMarginProb_def]
  have htail := laplace_typeI_tail_le hΔ hε hT hβ₁ hf
  linarith

/-- **Lemma 1 (Type-II Surrogate Error Bound, main.tex:243, 472–478)**:
when `f < T`, `T ≥ 0`, `β₂ ≥ 0`, `Δ₁ > 0`, `ε > 0`, and `typeIMarginProb f T β₁ β₂ Δ₁ ε ≤ c₂`,
`ciTestDelProb f T β₁ β₂ Δ₁ ε ≤ qBoundTypeII c₂ T β₂ Δ₁ ε`. -/
theorem cb_curate_lemma1_typeII {f T β₁ β₂ Δ₁ ε c₂ : ℝ}
    (hΔ : 0 < Δ₁) (hε : 0 < ε) (hT : 0 ≤ T) (hβ₂ : 0 ≤ β₂) (hf : f < T)
    (hc₂ : typeIMarginProb f T β₁ β₂ Δ₁ ε ≤ c₂) :
    ciTestDelProb f T β₁ β₂ Δ₁ ε ≤ qBoundTypeII c₂ T β₂ Δ₁ ε := by
  rw [ciTestDelProb_def, qBoundTypeII_def, ← typeIMarginProb_def]
  have htail := laplace_typeII_tail_le hΔ hε hT hβ₂ hf
  linarith

/-- **Lemma 1 (`main.tex:238–246` & Appendix A, `main.tex:436–494`)**:
simultaneous relative Type-I and Type-II error probability upper bounds for the three-region
Laplace DP-CI test at order `i` with privacy budget `ε` and `ℓ₁`-sensitivity `Δ₁`. -/
theorem cb_curate_lemma1 {f T β₁ β₂ Δ₁ ε c₁ c₂ : ℝ}
    (hΔ : 0 < Δ₁) (hε : 0 < ε) (hT : 0 ≤ T) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hc₁ : typeIMarginProb f T β₁ β₂ Δ₁ ε ≤ c₁)
    (hc₂ : typeIMarginProb f T β₁ β₂ Δ₁ ε ≤ c₂) :
    (T < f → ciTestKeepProb f T β₁ β₂ Δ₁ ε ≤ qBoundTypeI c₁ T β₁ Δ₁ ε) ∧
      (f < T → ciTestDelProb f T β₁ β₂ Δ₁ ε ≤ qBoundTypeII c₂ T β₂ Δ₁ ε) :=
  ⟨fun hf ↦ cb_curate_lemma1_typeI hΔ hε hT hβ₁ hf hc₁,
    fun hf ↦ cb_curate_lemma1_typeII hΔ hε hT hβ₂ hf hc₂⟩

end Lemma1ErrorBounds

end

end Papers.arxiv_2409_19060
