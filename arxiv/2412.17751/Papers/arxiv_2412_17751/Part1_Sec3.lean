module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hesam Nikpey, Saswati Sarkar, Shirin Saeedi
   Bidokhti, "Group Testing with General Correlation Using Hypergraphs", arXiv:2412.17751 (v2),
   https://arxiv.org/abs/2412.17751. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17751.Defs
public import Papers.arxiv_2412_17751.Prelims
public import PaperLib.Probability.GroupTesting.GreedyAdaptive

import PaperLib.Probability.GroupTesting.GreedyAdaptiveBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section 3: Adaptive Testing — Definitions, Examples, and Algorithm 1

Formalizes Section 3 (`main.tex:274-506`) of Hesam Nikpey, Saswati Sarkar, and Shirin Saeedi
Bidokhti, *"Group Testing with General Correlation Using Hypergraphs"* (`arXiv:2412.17751v2`):

1. **Section 3.1 (Challenges, `main.tex:275-298`, `fig:graphn`)**: the $(k - 1)$-uniform hypergraph
   challenge (`challenge_uniform_large_test_always_pos`, `challenge_uniform_worst_case_tests`) and
   the test-complement characterization of Figure 4 (`fig:E(S)`, `main.tex:362-367`).
2. **Section 3.2 (Definitions & Figure 1, `main.tex:300-358`)**: subset weight reduction
   (`subsetMass_sub_erase`), edge removal and re-normalization (`def:update`,
   `removeEdgesFromPrior`, `removeEdgesFromPrior_scaling_factor`), and all Figure 1 numerical
   calculations (`fig1_nodeProbs`, `fig1_subsetMass_example`, `fig1_posterior_after_pos_test`).
3. **Section 3.2 (Example `ex:islands`, `main.tex:344-355`, `fig:island`)**: the $k$-island
   perfectly-correlated prior `islandsPrior`, all-or-none support characterization, marginals,
   higher probability of a proper subset edge (`islandsPrior_proper_subset_higher_prob`), gap
   between subset weight and marginal sum (`islandsPrior_subsetMass_lt_sum_nodeProb`), and
   weight of a partial island (`islandsPrior_subsetMass_zero_of_partial_island`, proved both for
   the product prior giving $w(S) = p(\emptyset) = (1 - \varepsilon)\gamma / 4$ and for the
   $2^4 - 1 = 15$ nonempty-edge restriction of Figure 3 giving $w(S) = 0$).
4. **Section 3.4 (Algorithm 1, `mainalg`, `main.tex:420-501`)**: recall of `algorithm1` and
   `algorithm1_zero_error`, full Figure 1 execution trace (`algorithm1_fig1_trace`,
   `fig1_example_expected_tests`), Remark `nofurthertest` (`remark_nofurthertest_prob_zero`,
   `remark_nofurthertest_prob_one`), and Algorithm 1 on `ex:islands`
   (`islandsPrior_single_test_determines_island`, `islandsPrior_first_removebig_iff`).

## Formalization Note (Figure 1 Trace, `main.tex:457`)

In the Figure 1 trace (`main.tex:457`, `arXiv:2412.17751v2`), after $v_1$ tests positive the
surviving edges are $e_1 = \{v_1, v_2, v_3\}$ (containing $v_2$) and $e_2 = \{v_1, v_5\}$ (not
containing $v_2$). Thus an individual positive test on $v_2$ eliminates $e_2$ and retains $e_1$,
whereas a negative test on $v_2$ eliminates $e_1$ and retains $e_2$—the reverse of the prose
sentence at `main.tex:457`, while all probabilities ($q_{e_1} = 0.6$, $q_{e_2} = 0.4$,
$w(V \setminus \{v_2\}) = 0.4$) and the expected test count $1.5$ remain exact.

All proofs use only standard Lean axioms.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2412_17751

open ProbabilityTheory QueryComplexity

/-! ### Section 3.1: Challenges (`fig:graphn`, `main.tex:283-292`) and `fig:E(S)` -/

/-- On the $(k - 1)$-uniform hypergraph over `Fin k` (`fig:graphn`, `main.tex:283-292`), any group
test `T` of size at least `2` returns positive (`true`) for every edge `V \ {i}`. -/
theorem challenge_uniform_large_test_always_pos {k : ℕ} (i : Fin k)
    {T : Finset (Fin k)} (hT : 2 ≤ T.card) :
    testOutcome (Finset.univ.erase i) T = true := by
  rw [groupOracle_edgeIndicator_eq_true_iff]
  have hne : (T.erase i).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.pred_card_le_card_erase (s := T) (a := i)
    omega
  obtain ⟨v, hv⟩ := hne
  rw [Finset.mem_erase] at hv
  exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hv.1, Finset.mem_univ v⟩, hv.2⟩⟩

private lemma challenge_cost_ge_card_sub_one {k : ℕ} :
    ∀ (T : AdaptiveAlgorithm (Fin k)) (S : Finset (Fin k)),
      S.Nonempty →
      (∀ i ∈ S, ∀ j ∈ S,
        adaptiveEstimate T (Finset.univ.erase i) = adaptiveEstimate T (Finset.univ.erase j) →
        i = j) →
      ∃ i ∈ S, S.card - 1 ≤ adaptiveTests T (Finset.univ.erase i)
  | .leaf _, S, hS, hinj => by
      obtain ⟨i, hi⟩ := hS
      have hcard : S.card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
        exact hab (hinj a ha b hb (by
          change hypergraphEval (.leaf _) _ = hypergraphEval (.leaf _) _
          rw [hypergraphEval_leaf, hypergraphEval_leaf]))
      exact ⟨i, hi, by omega⟩
  | .node Q cont, S, hS, hinj => by
      by_cases h1 : Q.card = 1
      · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
        by_cases hle : S.card ≤ 1
        · obtain ⟨i, hi⟩ := hS; exact ⟨i, hi, by omega⟩
        · have hpred := Finset.pred_card_le_card_erase (s := S) (a := j)
          have hS' : (S.erase j).Nonempty := Finset.card_pos.mp (by omega)
          have htrue : ∀ i ∈ S.erase j,
              groupOracle (edgeIndicator (Finset.univ.erase i)) {j} = true := fun i hi ↦ by
            rw [groupOracle_edgeIndicator_eq_true_iff]
            exact ⟨j, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hi).1.symm, Finset.mem_univ j⟩, Finset.mem_singleton_self j⟩⟩
          obtain ⟨i, hi, hcost⟩ := challenge_cost_ge_card_sub_one (cont true) (S.erase j) hS'
            (fun a ha b hb heq ↦ hinj a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
              (by simpa only [hypergraphEval_node, htrue a ha, htrue b hb] using heq))
          refine ⟨i, Finset.mem_of_mem_erase hi, ?_⟩
          change (S.erase j).card - 1 ≤ hypergraphCost (cont true) (Finset.univ.erase i) at hcost
          change S.card - 1 ≤ hypergraphCost (.node {j} cont) (Finset.univ.erase i)
          rw [hypergraphCost_node, htrue i hi]
          have hpos := Finset.card_pos.mpr hS'
          omega
      · have hconst : ∃ b : Bool, ∀ i : Fin k,
            groupOracle (edgeIndicator (Finset.univ.erase i)) Q = b := by
          by_cases h0 : Q.card = 0
          · exact ⟨false, fun i ↦ by
              rw [Finset.card_eq_zero.mp h0, groupOracle_edgeIndicator_eq_false_iff]
              exact Finset.disjoint_empty_right _⟩
          · exact ⟨true, fun i ↦ challenge_uniform_large_test_always_pos i (by omega)⟩
        obtain ⟨b, hb⟩ := hconst
        obtain ⟨i, hi, hcost⟩ := challenge_cost_ge_card_sub_one (cont b) S hS
          (fun a ha c hc heq ↦ hinj a ha c hc
            (by simpa only [hypergraphEval_node, hb a, hb c] using heq))
        refine ⟨i, hi, ?_⟩
        change S.card - 1 ≤ hypergraphCost (cont b) (Finset.univ.erase i) at hcost
        change S.card - 1 ≤ hypergraphCost (.node Q cont) (Finset.univ.erase i)
        rw [hypergraphCost_node, hb i]
        omega

/-- Any deterministic adaptive algorithm distinguishing all $k$ edges of size $k - 1$ in the
$(k - 1)$-uniform challenge hypergraph (`fig:graphn`, `main.tex:283-284`) performs at least
$k - 1$ tests on at least one edge. -/
theorem challenge_uniform_worst_case_tests {k : ℕ} (hk : 1 ≤ k)
    (T : AdaptiveAlgorithm (Fin k))
    (hinj : ∀ i j : Fin k,
      adaptiveEstimate T (Finset.univ.erase i) = adaptiveEstimate T (Finset.univ.erase j) →
      i = j) :
    ∃ i : Fin k, k - 1 ≤ adaptiveTests T (Finset.univ.erase i) := by
  obtain ⟨i, _, hi⟩ := challenge_cost_ge_card_sub_one T Finset.univ
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun a _ b _ h ↦ hinj a b h)
  rw [Finset.card_univ, Fintype.card_fin] at hi
  exact ⟨i, hi⟩

/-- Test-complement positive characterization (`fig:E(S)`, `main.tex:365, 384`): testing
$V \setminus S$ returns positive iff $e \notin E(S)$. -/
theorem testOutcome_compl_eq_true_iff {V : Type*} [Fintype V] [DecidableEq V]
    (e S : Finset V) :
    testOutcome e (Finset.univ \ S) = true ↔ ¬ e ⊆ S :=
  ProbabilityTheory.groupOracle_compl_eq_true_iff e S

/-- Test-complement negative characterization (`fig:E(S)`, `main.tex:365, 384`): testing
$V \setminus S$ returns negative iff $e \in E(S)$. -/
theorem testOutcome_compl_eq_false_iff {V : Type*} [Fintype V] [DecidableEq V]
    (e S : Finset V) :
    testOutcome e (Finset.univ \ S) = false ↔ e ⊆ S :=
  ProbabilityTheory.groupOracle_compl_eq_false_iff e S

/-! ### Section 3.2: Definitions `eq:w` and `def:update` (`main.tex:311-332, 357`) -/

/-- Exact weight drop upon removing a single vertex `v` from `S` (`main.tex:357`):
$w(S) - w(S \setminus \{v\}) = \sum_{e \subseteq S,\, v \in e} \mathcal{D}(e)$. -/
theorem subsetMass_sub_erase {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (S : Finset V) (v : V) :
    subsetMass 𝒟 S - subsetMass 𝒟 (S.erase v) =
      ∑ e : Finset V, if e ⊆ S ∧ v ∈ e then (𝒟 e).toReal else 0 :=
  ProbabilityTheory.subsetWeight_sub_erase 𝒟 S v

/-- Removing a subfamily `R` of hyperedges from prior `𝒟` and re-normalizing the remaining
probabilities to sum to `1` (Definition `def:update`, `main.tex:330-332`). -/
noncomputable abbrev removeEdgesFromPrior {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (R : Finset (Finset V))
    (hR : 0 < ∑ e ∈ Finset.univ \ R, (𝒟 e).toReal) : HypergraphPrior V :=
  ProbabilityTheory.removeEdges 𝒟 R hR

/-- Real-valued probability of a retained edge `e ∉ R` under `removeEdgesFromPrior`. -/
lemma removeEdgesFromPrior_toReal_of_notMem {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (R : Finset (Finset V))
    (hR : 0 < ∑ e ∈ Finset.univ \ R, (𝒟 e).toReal) {e : Finset V} (he : e ∉ R) :
    (removeEdgesFromPrior 𝒟 R hR e).toReal =
      (𝒟 e).toReal / ∑ f ∈ Finset.univ \ R, (𝒟 f).toReal :=
  ProbabilityTheory.removeEdges_toReal_of_notMem 𝒟 R hR he

/-- Real-valued probability of a removed edge `e ∈ R` under `removeEdgesFromPrior` is `0`. -/
lemma removeEdgesFromPrior_toReal_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (R : Finset (Finset V))
    (hR : 0 < ∑ e ∈ Finset.univ \ R, (𝒟 e).toReal) {e : Finset V} (he : e ∈ R) :
    (removeEdgesFromPrior 𝒟 R hR e).toReal = 0 :=
  ProbabilityTheory.removeEdges_toReal_of_mem 𝒟 R hR he

/-- The updated distribution `removeEdgesFromPrior 𝒟 R hR` sums to `1` (`def:update`). -/
theorem removeEdgesFromPrior_sum_toReal {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (R : Finset (Finset V))
    (hR : 0 < ∑ e ∈ Finset.univ \ R, (𝒟 e).toReal) :
    ∑ e : Finset V, (removeEdgesFromPrior 𝒟 R hR e).toReal = 1 :=
  (removeEdgesFromPrior 𝒟 R hR).sum_toReal_eq_one

/-- Verification of the scaling factor $c = 1 / (1 - \sum_{e \in R} \mathcal{D}(e)) > 1$ in
Definition `def:update` (`main.tex:330-332`): whenever the removed mass lies strictly in $(0, 1)$,
the re-normalizing factor strictly exceeds $1$ and scales every surviving edge uniformly. -/
theorem removeEdgesFromPrior_scaling_factor {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (R : Finset (Finset V))
    (hR : 0 < ∑ e ∈ Finset.univ \ R, (𝒟 e).toReal)
    (hpos : 0 < ∑ e ∈ R, (𝒟 e).toReal) (hlt : ∑ e ∈ R, (𝒟 e).toReal < 1) :
    let c := 1 / (1 - ∑ e ∈ R, (𝒟 e).toReal)
    1 < c ∧
      ∀ e : Finset V, e ∉ R → (removeEdgesFromPrior 𝒟 R hR e).toReal = c * (𝒟 e).toReal := by
  have hsplit : ∑ e ∈ Finset.univ \ R, (𝒟 e).toReal + ∑ e ∈ R, (𝒟 e).toReal = 1 := by
    rw [Finset.sum_sdiff (Finset.subset_univ R), 𝒟.sum_toReal_eq_one]
  have hcomp : ∑ e ∈ Finset.univ \ R, (𝒟 e).toReal = 1 - ∑ e ∈ R, (𝒟 e).toReal := by linarith
  refine ⟨(one_lt_div (by linarith)).mpr (by linarith), fun e he ↦ ?_⟩
  rw [removeEdgesFromPrior_toReal_of_notMem 𝒟 R hR he, hcomp, one_div, div_eq_inv_mul]

/-! ### Section 3.2: Figure 1 numerical calculations (`main.tex:336-337`) -/

private lemma sum_fig1_support (f : Finset (Fin 5) → ℝ)
    (hf : ∀ e, e ∉ fig1Edges → f e = 0) :
    ∑ e : Finset (Fin 5), f e = f fig1Edge1 + f fig1Edge2 + f fig1Edge3 := by
  have h12 : fig1Edge1 ≠ fig1Edge2 := by decide
  have h13 : fig1Edge1 ≠ fig1Edge3 := by decide
  have h23 : fig1Edge2 ≠ fig1Edge3 := by decide
  rw [← Finset.sum_subset (Finset.subset_univ fig1Edges) (fun e _ h ↦ hf e h),
    fig1Edges_def, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton, add_assoc]

private lemma fig1Prior_toReal_eq_zero_of_notMem {e : Finset (Fin 5)} (he : e ∉ fig1Edges) :
    (fig1Prior e).toReal = 0 := by
  simp only [fig1Edges_def, Finset.mem_insert, Finset.mem_singleton, not_or] at he
  simp [fig1Prior_toReal, he.1, he.2.1, he.2.2]

private lemma fig1_subsetMass_024 : subsetWeight fig1Prior ({0, 2, 4} : Finset (Fin 5)) =
    1 / 5 := by
  rw [subsetWeight_def,
    sum_fig1_support _ (fun e he ↦ by simp [fig1Prior_toReal_eq_zero_of_notMem he])]
  have s1 : ¬ fig1Edge1 ⊆ ({0, 2, 4} : Finset (Fin 5)) := by decide
  have s2 : fig1Edge2 ⊆ ({0, 2, 4} : Finset (Fin 5)) := by decide
  have s3 : ¬ fig1Edge3 ⊆ ({0, 2, 4} : Finset (Fin 5)) := by decide
  have h12 : fig1Edge1 ≠ fig1Edge2 := by decide
  simp only [s1, s2, s3, ↓reduceIte, fig1Prior_toReal, h12.symm]
  norm_num

/-- Marginal infection probabilities and expected number of infections in Figure 1
(`fig:hypgraph`, `main.tex:336-337`): $p_{v_1} = 0.5$, $p_{v_2} = p_{v_3} = 0.3$,
$p_{v_4} = 0.5$, $p_{v_5} = 0.7$, and $\mu = 2.3$. -/
theorem fig1_nodeProbs :
    nodeProb fig1Prior 0 = 1 / 2 ∧
    nodeProb fig1Prior 1 = 3 / 10 ∧
    nodeProb fig1Prior 2 = 3 / 10 ∧
    nodeProb fig1Prior 3 = 1 / 2 ∧
    nodeProb fig1Prior 4 = 7 / 10 ∧
    expectedInfected fig1Prior = 23 / 10 := by
  have h := fig1_correlation_properties
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- Subset edge set and weight example for Figure 1 (`main.tex:336`):
for $S = \{v_1, v_2, v_3, v_5\}$, $E(S) = \{e_1, e_2\}$ and $w(S) = 0.5$. -/
theorem fig1_subsetMass_example :
    edgeSetIn fig1Edges ({0, 1, 2, 4} : Finset (Fin 5)) = {fig1Edge1, fig1Edge2} ∧
    subsetMass fig1Prior ({0, 1, 2, 4} : Finset (Fin 5)) = 1 / 2 := by
  refine ⟨?_, fig1_correlation_properties.2.2.2.2.2.2.2.2⟩
  ext e
  change e ∈ subsetEdgeSet fig1Edges ({0, 1, 2, 4} : Finset (Fin 5)) ↔ _
  simp only [mem_subsetEdgeSet, fig1Edges_def, Finset.mem_insert, Finset.mem_singleton]
  have s1 : fig1Edge1 ⊆ ({0, 1, 2, 4} : Finset (Fin 5)) := by decide
  have s2 : fig1Edge2 ⊆ ({0, 1, 2, 4} : Finset (Fin 5)) := by decide
  have s3 : ¬ fig1Edge3 ⊆ ({0, 1, 2, 4} : Finset (Fin 5)) := by decide
  constructor
  · rintro ⟨rfl | rfl | rfl, hs⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (s3 hs).elim
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, s1⟩
    · exact ⟨Or.inr (Or.inl rfl), s2⟩

/-- Positive-test mass for testing $\{v_2, v_4\} = V \setminus \{v_1, v_3, v_5\}$ on Figure 1 is
$0.8 > 0$ (`main.tex:337`). -/
lemma fig1_posTest_mass_pos :
    0 < ∑ e ∈ Finset.univ.filter (fun e : Finset (Fin 5) ↦ ¬ e ⊆ {0, 2, 4}),
      (fig1Prior e).toReal := by
  rw [sum_filter_not_subset_toReal, fig1_subsetMass_024]; norm_num

/-- Posterior edge and vertex probabilities after the test $\{v_2, v_4\} = V \setminus
\{v_1, v_3, v_5\}$ returns positive in Figure 1 (`main.tex:337`):
$q_{e_2} = 0$, $q_{e_1} = 0.375$, $q_{e_3} = 0.625$,
$q_{v_1} = q_{v_2} = q_{v_3} = 0.375$, $q_{v_4} = q_{v_5} = 0.625$. -/
theorem fig1_posterior_after_pos_test :
    let 𝒟₁ := posPosterior fig1Prior ({0, 2, 4} : Finset (Fin 5)) fig1_posTest_mass_pos
    (𝒟₁ fig1Edge2).toReal = 0 ∧
    (𝒟₁ fig1Edge1).toReal = 3 / 8 ∧
    (𝒟₁ fig1Edge3).toReal = 5 / 8 ∧
    nodeProb 𝒟₁ 0 = 3 / 8 ∧
    nodeProb 𝒟₁ 1 = 3 / 8 ∧
    nodeProb 𝒟₁ 2 = 3 / 8 ∧
    nodeProb 𝒟₁ 3 = 5 / 8 ∧
    nodeProb 𝒟₁ 4 = 5 / 8 := by
  intro 𝒟₁
  have h13 : fig1Edge1 ≠ fig1Edge3 := by decide
  have h23 : fig1Edge2 ≠ fig1Edge3 := by decide
  have s1 : ¬ fig1Edge1 ⊆ ({0, 2, 4} : Finset (Fin 5)) := by decide
  have s2 : fig1Edge2 ⊆ ({0, 2, 4} : Finset (Fin 5)) := by decide
  have s3 : ¬ fig1Edge3 ⊆ ({0, 2, 4} : Finset (Fin 5)) := by decide
  have he2 : (𝒟₁ fig1Edge2).toReal = 0 := by
    simp only [𝒟₁, posPosterior_toReal, s2, not_true_eq_false, ↓reduceIte]
  have he1 : (𝒟₁ fig1Edge1).toReal = 3 / 8 := by
    simp only [𝒟₁, posPosterior_toReal, s1, not_false_eq_true, ↓reduceIte, fig1Prior_toReal,
      fig1_subsetMass_024]; norm_num
  have he3 : (𝒟₁ fig1Edge3).toReal = 5 / 8 := by
    simp only [𝒟₁, posPosterior_toReal, s3, not_false_eq_true, ↓reduceIte, fig1Prior_toReal,
      h13.symm, h23.symm, fig1_subsetMass_024]; norm_num
  have hnode : ∀ v : Fin 5, nodeProb 𝒟₁ v =
      (if v ∈ fig1Edge1 then (3 / 8 : ℝ) else 0) +
      (if v ∈ fig1Edge3 then (5 / 8 : ℝ) else 0) := fun v ↦ by
    rw [nodeProb_def, sum_fig1_support _ (fun e he ↦ by
      simp [𝒟₁, posPosterior_toReal, fig1Prior_toReal_eq_zero_of_notMem he]), he1, he2, he3]
    simp only [ite_self, add_zero]
  refine ⟨he2, he1, he3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnode 0]
    have m1 : (0 : Fin 5) ∈ fig1Edge1 := by decide
    have m3 : (0 : Fin 5) ∉ fig1Edge3 := by decide
    simp only [m1, m3, ↓reduceIte, add_zero]
  · rw [hnode 1]
    have m1 : (1 : Fin 5) ∈ fig1Edge1 := by decide
    have m3 : (1 : Fin 5) ∉ fig1Edge3 := by decide
    simp only [m1, m3, ↓reduceIte, add_zero]
  · rw [hnode 2]
    have m1 : (2 : Fin 5) ∈ fig1Edge1 := by decide
    have m3 : (2 : Fin 5) ∉ fig1Edge3 := by decide
    simp only [m1, m3, ↓reduceIte, add_zero]
  · rw [hnode 3]
    have m1 : (3 : Fin 5) ∉ fig1Edge1 := by decide
    have m3 : (3 : Fin 5) ∈ fig1Edge3 := by decide
    simp only [m1, m3, ↓reduceIte, zero_add]
  · rw [hnode 4]
    have m1 : (4 : Fin 5) ∉ fig1Edge1 := by decide
    have m3 : (4 : Fin 5) ∈ fig1Edge3 := by decide
    simp only [m1, m3, ↓reduceIte, zero_add]

/-! ### Section 3.2: Example `ex:islands` (`main.tex:344-355`, `fig:island`) -/

/-- Vertex block $\{j\} \times \mathrm{Fin}\, m$ of island `j` in the $k$-island network
(`ex:islands`, `main.tex:344-350`). -/
def islandBlock (k m : ℕ) (j : Fin k) : Finset (Fin k × Fin m) :=
  Finset.univ.filter fun x ↦ x.1 = j

/-- Definitional unfolding of `islandBlock`. -/
lemma islandBlock_def (k m : ℕ) (j : Fin k) :
    islandBlock k m j = Finset.univ.filter fun x ↦ x.1 = j := by rfl

@[simp] lemma mem_islandBlock {k m : ℕ} {j : Fin k} {x : Fin k × Fin m} :
    x ∈ islandBlock k m j ↔ x.1 = j := by
  simp [islandBlock_def]

lemma card_islandBlock (k m : ℕ) (j : Fin k) : (islandBlock k m j).card = m := by
  rw [islandBlock_def]
  have heq : (Finset.univ.filter fun x : Fin k × Fin m ↦ x.1 = j) =
      Finset.univ.map ⟨fun r : Fin m ↦ (j, r), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨i, r⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro h; subst h; exact ⟨r, rfl⟩
    · rintro ⟨_, h⟩; exact (Prod.mk.inj h).1.symm
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The $k$-island perfectly-correlated prior (`ex:islands`, `main.tex:344-350`): each island
$j \in \mathrm{Fin}\, k$ of $m$ vertices is independently infected with probability $p_j$, and
within an infected island all $m$ vertices are infected with probability $1$. -/
noncomputable def islandsPrior (k m : ℕ) (p : Fin k → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) : HypergraphPrior (Fin k × Fin m) :=
  familyPrior Prod.fst p (fun _ ↦ 1) hp (fun _ ↦ ⟨by norm_num, le_rfl⟩)

/-- Definitional unfolding of `islandsPrior`. -/
lemma islandsPrior_def (k m : ℕ) (p : Fin k → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    islandsPrior k m p hp =
      familyPrior Prod.fst p (fun _ ↦ 1) hp (fun _ ↦ ⟨by norm_num, le_rfl⟩) := by rfl

/-- Exact closed-form probability mass of `islandsPrior` when each island is nonempty ($m > 0$):
an edge has positive probability only if it contains all or none of each island, in which case its
probability is $\prod_j p_j^{\mathbf{1}[B_j \subseteq e]} (1 - p_j)^{\mathbf{1}[B_j \not\subseteq
e]}$. -/
theorem islandsPrior_toReal {k m : ℕ} (hm : 0 < m) (p : Fin k → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (e : Finset (Fin k × Fin m)) :
    (islandsPrior k m p hp e).toReal =
      if ∀ j : Fin k, islandBlock k m j ⊆ e ∨ Disjoint e (islandBlock k m j) then
        ∏ j : Fin k, if islandBlock k m j ⊆ e then p j else 1 - p j
      else 0 := by
  rw [islandsPrior_def, familyPrior_pmf_formula]
  have hfactor : ∀ j : Fin k,
      (let F := Finset.univ.filter (fun x : Fin k × Fin m ↦ x.1 = j)
       if (e ∩ F).Nonempty then
         p j * (1 : ℝ) ^ (e ∩ F).card * (1 - 1) ^ (F.card - (e ∩ F).card)
       else 1 - p j + p j * (1 - 1) ^ F.card) =
      if islandBlock k m j ⊆ e then p j
      else if Disjoint e (islandBlock k m j) then 1 - p j
      else 0 := fun j ↦ by
    change (if (e ∩ islandBlock k m j).Nonempty then
        p j * (1 : ℝ) ^ (e ∩ islandBlock k m j).card *
          (1 - 1) ^ ((islandBlock k m j).card - (e ∩ islandBlock k m j).card)
      else 1 - p j + p j * (1 - 1) ^ (islandBlock k m j).card) = _
    have hcard : (islandBlock k m j).card = m := card_islandBlock k m j
    have hBne : (islandBlock k m j).Nonempty := ⟨(j, ⟨0, hm⟩), by simp⟩
    by_cases hsub : islandBlock k m j ⊆ e
    · simp [hsub, hBne]
    · by_cases hdisj : Disjoint e (islandBlock k m j)
      · simp [hsub, hdisj, Finset.disjoint_iff_inter_eq_empty.mp hdisj, hcard, hm.ne']
      · have hne : (e ∩ islandBlock k m j).Nonempty := by
          rwa [Finset.nonempty_iff_ne_empty, ne_eq, ← Finset.disjoint_iff_inter_eq_empty]
        have hlt : (e ∩ islandBlock k m j).card < (islandBlock k m j).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.inter_subset_right, fun heq ↦ hsub (heq ▸ Finset.inter_subset_left)⟩)
        have hdiff : (islandBlock k m j).card - (e ∩ islandBlock k m j).card ≠ 0 := by omega
        simp [hsub, hdisj, hne, hdiff]
  simp_rw [hfactor]
  split_ifs with hall
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hsub : islandBlock k m j ⊆ e
    · simp [hsub]
    · simp [hsub, (hall j).resolve_left hsub]
  · push Not at hall; obtain ⟨j, hns, hnd⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hns, hnd])

private lemma islandsPrior_toReal_biUnion {k m : ℕ} (hm : 0 < m) (p : Fin k → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (A : Finset (Fin k)) :
    (islandsPrior k m p hp (A.biUnion (islandBlock k m))).toReal =
      ∏ j : Fin k, if j ∈ A then p j else 1 - p j := by
  have hsub_iff : ∀ j : Fin k, islandBlock k m j ⊆ A.biUnion (islandBlock k m) ↔ j ∈ A := by
    intro j; constructor
    · intro h
      have hmem := h (show (j, ⟨0, hm⟩) ∈ islandBlock k m j by simp)
      simp only [Finset.mem_biUnion, mem_islandBlock] at hmem
      obtain ⟨i, hi, hij⟩ := hmem; exact hij ▸ hi
    · exact fun hj ↦ Finset.subset_biUnion_of_mem _ hj
  have hall : ∀ j : Fin k, islandBlock k m j ⊆ A.biUnion (islandBlock k m) ∨
      Disjoint (A.biUnion (islandBlock k m)) (islandBlock k m j) := fun j ↦ by
    by_cases hj : j ∈ A
    · exact Or.inl ((hsub_iff j).mpr hj)
    · right; rw [Finset.disjoint_left]; intro x hx hx'
      simp only [Finset.mem_biUnion, mem_islandBlock] at hx hx'
      obtain ⟨i, hi, rfl⟩ := hx; exact hj (hx' ▸ hi)
  rw [islandsPrior_toReal hm p hp, ite_eq_left_iff.mpr (absurd hall)]
  refine Finset.prod_congr rfl fun j _ ↦ by simp only [hsub_iff j]

/-- Every edge in the support of `islandsPrior` contains either all or none of each island
(`ex:islands`, `main.tex:345`). -/
theorem islandsPrior_support_all_or_none (k m : ℕ) (p : Fin k → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) {e : Finset (Fin k × Fin m)}
    (he : e ∈ (islandsPrior k m p hp).support) :
    ∀ j : Fin k, islandBlock k m j ⊆ e ∨ Disjoint e (islandBlock k m j) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact fun _ ↦ Or.inl fun ⟨_, r⟩ ↦ r.elim0
  · by_contra hnot
    have hzero : (islandsPrior k m p hp e).toReal = 0 := by
      rw [islandsPrior_toReal hm p hp e, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
    rcases (ENNReal.toReal_eq_zero_iff _).mp hzero with h0 | htop
    · exact he h0
    · exact (islandsPrior k m p hp).apply_ne_top e htop

/-- Equivalent vertex-level formulation: in every supported edge of `islandsPrior`, any two nodes
on the same island have the same infection state (`ex:islands`, `main.tex:345`). -/
theorem islandsPrior_support_same_state (k m : ℕ) (p : Fin k → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) {e : Finset (Fin k × Fin m)}
    (he : e ∈ (islandsPrior k m p hp).support) (j : Fin k) (r₁ r₂ : Fin m) :
    (j, r₁) ∈ e ↔ (j, r₂) ∈ e := by
  rcases islandsPrior_support_all_or_none k m p hp he j with hsub | hdisj
  · exact ⟨fun _ ↦ hsub (by simp), fun _ ↦ hsub (by simp)⟩
  · exact ⟨fun h ↦ (Finset.disjoint_left.mp hdisj h (by simp)).elim,
      fun h ↦ (Finset.disjoint_left.mp hdisj h (by simp)).elim⟩

/-- Marginal infection probability of node `(j, r)` in `islandsPrior` equals `p j`
(`ex:islands`, `main.tex:345`). -/
theorem islandsPrior_nodeProb (k m : ℕ) (p : Fin k → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (j : Fin k) (r : Fin m) :
    nodeProb (islandsPrior k m p hp) (j, r) = p j := by
  rw [islandsPrior_def, familyPrior_nodeProb]; simp

/-- Proper-subset counterintuitive probability comparison (`ex:islands`, `main.tex:347`):
for $k = 4$, $m = 3$, and $p = (\varepsilon, 1/2, 1/2, 1 - \gamma)$ with $0 < \varepsilon < 1/2$
and $0 < \gamma < 1$, the single-island edge $e_4$ (island 4) is a proper subset of $e_{1,4}$
(islands 1 and 4), yet has strictly higher probability $(1-\gamma)(1-\varepsilon)/4 >
(1-\gamma)\varepsilon/4$. -/
theorem islandsPrior_proper_subset_higher_prob {ε γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let p : Fin 4 → ℝ := ![ε, 1 / 2, 1 / 2, 1 - γ]
    have hp : ∀ j : Fin 4, 0 ≤ p j ∧ p j ≤ 1 := fun j ↦ by
      fin_cases j <;> constructor <;> simp [p] <;> linarith
    let 𝒟 := islandsPrior 4 3 p hp
    let e₄ := islandBlock 4 3 3
    let e₁₄ := islandBlock 4 3 0 ∪ islandBlock 4 3 3
    e₄ ⊂ e₁₄ ∧
      (𝒟 e₄).toReal = (1 - γ) * (1 - ε) / 4 ∧
      (𝒟 e₁₄).toReal = (1 - γ) * ε / 4 ∧
      (𝒟 e₁₄).toReal < (𝒟 e₄).toReal := by
  intro p hp 𝒟 e₄ e₁₄
  have hss : e₄ ⊂ e₁₄ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, fun heq ↦ by
    have hmem : ((0 : Fin 4), (0 : Fin 3)) ∈ e₁₄ := Finset.mem_union_left _ (by simp)
    rw [← heq] at hmem; simp [e₄] at hmem⟩
  have he₄_eq : e₄ = ({3} : Finset (Fin 4)).biUnion (islandBlock 4 3) := by simp [e₄]
  have he₁₄_eq : e₁₄ = ({0, 3} : Finset (Fin 4)).biUnion (islandBlock 4 3) := by simp [e₁₄]
  have hp₄ : (𝒟 e₄).toReal = (1 - γ) * (1 - ε) / 4 := by
    rw [he₄_eq, islandsPrior_toReal_biUnion (by decide : 0 < 3), Fin.prod_univ_four]
    simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, p, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hp₁₄ : (𝒟 e₁₄).toReal = (1 - γ) * ε / 4 := by
    rw [he₁₄_eq, islandsPrior_toReal_biUnion (by decide : 0 < 3), Fin.prod_univ_four]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_false, or_true,
      ↓reduceIte, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  exact ⟨hss, hp₄, hp₁₄, by rw [hp₄, hp₁₄]; nlinarith⟩

/-- Gap between subset weight and sum of marginal probabilities (`ex:islands`, `main.tex:349`):
for $S = V$ in the $4 \times 3$ island network, $w(V) = 1$ whereas
$\sum_{v \in V} p_v = 3 (2 + \varepsilon - \gamma) > 3$. -/
theorem islandsPrior_subsetMass_lt_sum_nodeProb {ε γ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let p : Fin 4 → ℝ := ![ε, 1 / 2, 1 / 2, 1 - γ]
    have hp : ∀ j : Fin 4, 0 ≤ p j ∧ p j ≤ 1 := fun j ↦ by
      fin_cases j <;> constructor <;> simp [p] <;> linarith
    let 𝒟 := islandsPrior 4 3 p hp
    subsetMass 𝒟 Finset.univ = 1 ∧
      (∑ v : Fin 4 × Fin 3, nodeProb 𝒟 v) = 3 * (2 + ε - γ) ∧
      3 < ∑ v : Fin 4 × Fin 3, nodeProb 𝒟 v ∧
      subsetMass 𝒟 Finset.univ < ∑ v : Fin 4 × Fin 3, nodeProb 𝒟 v := by
  intro p hp 𝒟
  have hsum : ∑ v : Fin 4 × Fin 3, nodeProb 𝒟 v = 3 * (2 + ε - γ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [𝒟, islandsPrior_nodeProb]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      Fin.sum_univ_four, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have h1 : subsetMass 𝒟 Finset.univ = 1 := subsetWeight_univ 𝒟
  exact ⟨h1, hsum, by linarith, by linarith⟩

/-- Partial-island subset weight (`ex:islands`, `main.tex:349, 355`, `fig:island`):
for $S = \{(3, 0), (3, 1)\}$ (2 of the 3 nodes in high island 4), every supported edge of
`islandsPrior` contained in $S$ must be $\emptyset$. Consequently:
1. Under the full product prior `islandsPrior 4 3 p hp`,
   $w(S) = p(\emptyset) = (1 - \varepsilon)\gamma / 4$ (which equals $0$ when $\gamma = 0$).
2. Under the $2^4 - 1 = 15$ nonempty-edge restriction `removeEdgesFromPrior _ {∅} _` (matching
   Figure 3 `fig:island`), $w(S) = 0$ for all $\varepsilon \in [0, 1]$ and $\gamma \in [0, 1)$. -/
theorem islandsPrior_subsetMass_zero_of_partial_island {ε γ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let p : Fin 4 → ℝ := ![ε, 1 / 2, 1 / 2, 1 - γ]
    have hp : ∀ j : Fin 4, 0 ≤ p j ∧ p j ≤ 1 := fun j ↦ by
      fin_cases j <;> constructor <;> simp [p] <;> linarith
    let 𝒟 := islandsPrior 4 3 p hp
    let S : Finset (Fin 4 × Fin 3) := {((3 : Fin 4), (0 : Fin 3)), ((3 : Fin 4), (1 : Fin 3))}
    subsetMass 𝒟 S = (1 - ε) * γ / 4 ∧
      (∀ (hne : 0 < ∑ e ∈ Finset.univ \ ({∅} : Finset (Finset (Fin 4 × Fin 3))), (𝒟 e).toReal),
        subsetMass (removeEdgesFromPrior 𝒟 {∅} hne) S = 0) := by
  intro p hp 𝒟 S
  have hempty_only : ∀ e : Finset (Fin 4 × Fin 3), e ∈ 𝒟.support → e ⊆ S → e = ∅ := by
    intro e he heS
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ⟨j, r⟩ hmem
    have h1 : (j, r) ∈ S := heS hmem
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1
    have hj : j = 3 := by rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
    subst hj
    have h3 : ((3 : Fin 4), (2 : Fin 3)) ∈ S :=
      heS ((islandsPrior_support_same_state 4 3 p hp he 3 r 2).mp hmem)
    simp [S] at h3
  have hp0 : (𝒟 ∅).toReal = (1 - ε) * γ / 4 := by
    have h0 : (∅ : Finset (Fin 4 × Fin 3)) = (∅ : Finset (Fin 4)).biUnion (islandBlock 4 3) := by
      simp
    rw [h0, islandsPrior_toReal_biUnion (by decide : 0 < 3), Fin.prod_univ_four]
    simp only [Finset.notMem_empty, ↓reduceIte, p, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  constructor
  · rw [subsetMass_def, Finset.sum_eq_single (∅ : Finset (Fin 4 × Fin 3))]
    · simp [hp0]
    · intro e _ he0; split_ifs with heS
      · by_cases hsupp : e ∈ 𝒟.support
        · exact (he0 (hempty_only e hsupp heS)).elim
        · rw [PMF.mem_support_iff, not_not] at hsupp; simp [hsupp]
      · rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro hne
    rw [subsetMass_def]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    split_ifs with heS
    · by_cases he0 : e = ∅
      · exact he0 ▸ removeEdgesFromPrior_toReal_of_mem 𝒟 {∅} hne (Finset.mem_singleton_self ∅)
      · rw [removeEdgesFromPrior_toReal_of_notMem 𝒟 {∅} hne (by simpa using he0)]
        have hnot : e ∉ 𝒟.support := fun hs ↦ he0 (hempty_only e hs heS)
        rw [PMF.mem_support_iff, not_not] at hnot; simp [hnot]
    · rfl

/-! ### Section 3.4: Algorithm 1 (`mainalg`, `main.tex:420-501`) -/

/-- Algorithm 1 (`mainalg`, `main.tex:420-438`): greedy constant-fraction adaptive group testing
algorithm. -/
noncomputable abbrev algorithm1 {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (c : ℝ) : AdaptiveAlgorithm V :=
  ProbabilityTheory.greedyAdaptiveTree 𝒟 c

/-- Zero-error recovery guarantee of Algorithm 1 (`mainalg`) for every $c \in (0, 1/2)$. -/
theorem algorithm1_zero_error {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    adaptiveErrorProb 𝒟 (algorithm1 𝒟 c) = 0 :=
  ProbabilityTheory.hypergraphErrorProb_greedyAdaptiveTree_eq_zero 𝒟 hc0 hc1

/-- Explicit 2-step adaptive decision tree traced by Algorithm 1 on Figure 1 with $c = 0.1$
(`main.tex:456-458`): test $\{v_1\}$; if negative output $e_3$, and if positive test $\{v_2\}$,
outputting $e_1$ on positive and $e_2$ on negative. -/
def fig1TraceTree : AdaptiveAlgorithm (Fin 5) :=
  .node {0} fun b₁ ↦
    if b₁ then
      .node {1} fun b₂ ↦ if b₂ then .leaf fig1Edge1 else .leaf fig1Edge2
    else
      .leaf fig1Edge3

/-- Definitional unfolding of `fig1TraceTree`. -/
lemma fig1TraceTree_def :
    fig1TraceTree =
      .node {0} fun b₁ ↦
        if b₁ then
          .node {1} fun b₂ ↦ if b₂ then .leaf fig1Edge1 else .leaf fig1Edge2
        else
          .leaf fig1Edge3 := by rfl

/-- Negative-test mass for testing $\{v_1\} = V \setminus (V \setminus \{v_1\})$ on Figure 1 is
$0.5 > 0$ (`main.tex:456`). -/
lemma fig1_v1_neg_mass_pos :
    0 < ∑ e ∈ Finset.univ.filter (fun e : Finset (Fin 5) ↦ e ⊆ Finset.univ.erase 0),
      (fig1Prior e).toReal := by
  have h0 : nodeInfectionProb fig1Prior 0 = 1 / 2 := fig1_nodeProbs.1
  rw [sum_filter_subset_toReal, subsetWeight_erase_univ, h0]; norm_num

/-- Positive-test mass for testing $\{v_1\} = V \setminus (V \setminus \{v_1\})$ on Figure 1 is
$0.5 > 0$ (`main.tex:456`). -/
lemma fig1_v1_pos_mass_pos :
    0 < ∑ e ∈ Finset.univ.filter (fun e : Finset (Fin 5) ↦ ¬ e ⊆ Finset.univ.erase 0),
      (fig1Prior e).toReal := by
  have h0 : nodeInfectionProb fig1Prior 0 = 1 / 2 := fig1_nodeProbs.1
  rw [sum_filter_not_subset_toReal, subsetWeight_erase_univ, h0]; norm_num

/-- Step-by-step execution trace of Algorithm 1 on Figure 1 with $c = 0.1$ (`main.tex:456-458`):
1. $w(V \setminus \{v_1\}) = 0.5 \in [0.1, 0.9]$.
2. If $v_1$ tests negative, the posterior puts mass $1$ on $e_3 = \{v_4, v_5\}$.
3. If $v_1$ tests positive, the posterior $\mathcal{D}_1$ satisfies $q_{e_1} = 0.6$,
   $q_{e_2} = 0.4$, $q_{e_3} = 0$, and $w_{\mathcal{D}_1}(V \setminus \{v_2\}) = 0.4 \in [0.1,
   0.9]$.
4. On $\mathcal{D}_1$, testing $v_2$ positive uniquely leaves $e_1$ (eliminating $e_2$) and testing
   $v_2$ negative uniquely leaves $e_2$ (eliminating $e_1$). -/
theorem algorithm1_fig1_trace :
    let c : ℝ := 1 / 10
    let 𝒟_neg1 := negPosterior fig1Prior (Finset.univ.erase 0) fig1_v1_neg_mass_pos
    let 𝒟_pos1 := posPosterior fig1Prior (Finset.univ.erase 0) fig1_v1_pos_mass_pos
    (subsetMass fig1Prior (Finset.univ.erase 0) = 1 / 2 ∧
      c ≤ subsetMass fig1Prior (Finset.univ.erase 0) ∧
      subsetMass fig1Prior (Finset.univ.erase 0) ≤ 1 - c) ∧
    ((𝒟_neg1 fig1Edge3).toReal = 1 ∧
      (𝒟_neg1 fig1Edge1).toReal = 0 ∧
      (𝒟_neg1 fig1Edge2).toReal = 0) ∧
    ((𝒟_pos1 fig1Edge1).toReal = 3 / 5 ∧
      (𝒟_pos1 fig1Edge2).toReal = 2 / 5 ∧
      (𝒟_pos1 fig1Edge3).toReal = 0 ∧
      subsetMass 𝒟_pos1 (Finset.univ.erase 1) = 2 / 5 ∧
      c ≤ subsetMass 𝒟_pos1 (Finset.univ.erase 1) ∧
      subsetMass 𝒟_pos1 (Finset.univ.erase 1) ≤ 1 - c) ∧
    (∀ hpos2 : 0 < ∑ e ∈ Finset.univ.filter (fun e : Finset (Fin 5) ↦ ¬ e ⊆ Finset.univ.erase 1),
        (𝒟_pos1 e).toReal,
      (posPosterior 𝒟_pos1 (Finset.univ.erase 1) hpos2 fig1Edge1).toReal = 1 ∧
      (posPosterior 𝒟_pos1 (Finset.univ.erase 1) hpos2 fig1Edge2).toReal = 0) ∧
    (∀ hneg2 : 0 < ∑ e ∈ Finset.univ.filter (fun e : Finset (Fin 5) ↦ e ⊆ Finset.univ.erase 1),
        (𝒟_pos1 e).toReal,
      (negPosterior 𝒟_pos1 (Finset.univ.erase 1) hneg2 fig1Edge2).toReal = 1 ∧
      (negPosterior 𝒟_pos1 (Finset.univ.erase 1) hneg2 fig1Edge1).toReal = 0) := by
  intro c 𝒟_neg1 𝒟_pos1
  have h0 : nodeInfectionProb fig1Prior 0 = 1 / 2 := fig1_nodeProbs.1
  have hw0 : subsetWeight fig1Prior (Finset.univ.erase (0 : Fin 5)) = 1 / 2 := by
    rw [subsetWeight_erase_univ, h0]; norm_num
  have h12 : fig1Edge1 ≠ fig1Edge2 := by decide
  have h13 : fig1Edge1 ≠ fig1Edge3 := by decide
  have h23 : fig1Edge2 ≠ fig1Edge3 := by decide
  have s10 : ¬ fig1Edge1 ⊆ Finset.univ.erase (0 : Fin 5) := by decide
  have s20 : ¬ fig1Edge2 ⊆ Finset.univ.erase (0 : Fin 5) := by decide
  have s30 : fig1Edge3 ⊆ Finset.univ.erase (0 : Fin 5) := by decide
  have s11 : ¬ fig1Edge1 ⊆ Finset.univ.erase (1 : Fin 5) := by decide
  have s21 : fig1Edge2 ⊆ Finset.univ.erase (1 : Fin 5) := by decide
  have hpos1_e1 : (𝒟_pos1 fig1Edge1).toReal = 3 / 5 := by
    simp only [𝒟_pos1, posPosterior_toReal, s10, not_false_eq_true, ↓reduceIte, fig1Prior_toReal,
      hw0]; norm_num
  have hpos1_e2 : (𝒟_pos1 fig1Edge2).toReal = 2 / 5 := by
    simp only [𝒟_pos1, posPosterior_toReal, s20, not_false_eq_true, ↓reduceIte, fig1Prior_toReal,
      h12.symm, hw0]; norm_num
  have hpos1_e3 : (𝒟_pos1 fig1Edge3).toReal = 0 := by
    simp only [𝒟_pos1, posPosterior_toReal, s30, not_true_eq_false, ↓reduceIte]
  have hw1 : subsetWeight 𝒟_pos1 (Finset.univ.erase (1 : Fin 5)) = 2 / 5 := by
    rw [subsetWeight_def, sum_fig1_support _ (fun e he ↦ by
      simp [𝒟_pos1, posPosterior_toReal, fig1Prior_toReal_eq_zero_of_notMem he])]
    simp only [s11, s21, ↓reduceIte, hpos1_e2, hpos1_e3, ite_self, zero_add, add_zero]
  refine ⟨⟨hw0, by norm_num [c, hw0], by norm_num [c, hw0]⟩,
    ⟨by
        simp only [𝒟_neg1, negPosterior_toReal, s30, ↓reduceIte, fig1Prior_toReal, h13.symm,
          h23.symm, hw0]
        norm_num,
      by simp only [𝒟_neg1, negPosterior_toReal, s10, ↓reduceIte],
      by simp only [𝒟_neg1, negPosterior_toReal, s20, ↓reduceIte]⟩,
    ⟨hpos1_e1, hpos1_e2, hpos1_e3, hw1, by norm_num [c, hw1], by norm_num [c, hw1]⟩,
    fun hpos2 ↦ ⟨by
        simp only [posPosterior_toReal, s11, not_false_eq_true, ↓reduceIte, hpos1_e1, hw1]
        norm_num,
      by simp only [posPosterior_toReal, s21, not_true_eq_false, ↓reduceIte]⟩,
    fun hneg2 ↦ ⟨by
        simp only [negPosterior_toReal, s21, ↓reduceIte, hpos1_e2, hw1]
        norm_num,
      by simp only [negPosterior_toReal, s11, ↓reduceIte]⟩⟩

/-- Expected test count of the Figure 1 trace (`main.tex:457-458`): `fig1TraceTree` achieves zero
error with expected cost `3 / 2 = 1.5`, and `algorithm1 fig1Prior (1 / 10)` also achieves zero
error. -/
theorem fig1_example_expected_tests :
    adaptiveErrorProb fig1Prior fig1TraceTree = 0 ∧
    adaptiveExpectedTests fig1Prior fig1TraceTree = 3 / 2 ∧
    adaptiveErrorProb fig1Prior (algorithm1 fig1Prior (1 / 10)) = 0 := by
  have g10 : groupOracle (edgeIndicator fig1Edge1) {0} = true :=
    (groupOracle_edgeIndicator_eq_true_iff _ _).mpr ⟨0, by decide⟩
  have g11 : groupOracle (edgeIndicator fig1Edge1) {1} = true :=
    (groupOracle_edgeIndicator_eq_true_iff _ _).mpr ⟨1, by decide⟩
  have g20 : groupOracle (edgeIndicator fig1Edge2) {0} = true :=
    (groupOracle_edgeIndicator_eq_true_iff _ _).mpr ⟨0, by decide⟩
  have g21 : groupOracle (edgeIndicator fig1Edge2) {1} = false :=
    (groupOracle_edgeIndicator_eq_false_iff _ _).mpr (by decide)
  have g30 : groupOracle (edgeIndicator fig1Edge3) {0} = false :=
    (groupOracle_edgeIndicator_eq_false_iff _ _).mpr (by decide)
  have heval1 : hypergraphEval fig1TraceTree fig1Edge1 = fig1Edge1 := by
    rw [fig1TraceTree_def, hypergraphEval_node, g10]
    simp only [↓reduceIte, hypergraphEval_node, g11, hypergraphEval_leaf]
  have heval2 : hypergraphEval fig1TraceTree fig1Edge2 = fig1Edge2 := by
    rw [fig1TraceTree_def, hypergraphEval_node, g20]
    simp only [↓reduceIte, hypergraphEval_node, g21, Bool.false_eq_true, hypergraphEval_leaf]
  have heval3 : hypergraphEval fig1TraceTree fig1Edge3 = fig1Edge3 := by
    rw [fig1TraceTree_def, hypergraphEval_node, g30]
    simp only [Bool.false_eq_true, ↓reduceIte, hypergraphEval_leaf]
  have hcost1 : hypergraphCost fig1TraceTree fig1Edge1 = 2 := by
    rw [fig1TraceTree_def, hypergraphCost_node, g10]
    simp only [↓reduceIte, hypergraphCost_node, g11, hypergraphCost_leaf]
  have hcost2 : hypergraphCost fig1TraceTree fig1Edge2 = 2 := by
    rw [fig1TraceTree_def, hypergraphCost_node, g20]
    simp only [↓reduceIte, hypergraphCost_node, g21, Bool.false_eq_true, hypergraphCost_leaf]
  have hcost3 : hypergraphCost fig1TraceTree fig1Edge3 = 1 := by
    rw [fig1TraceTree_def, hypergraphCost_node, g30]
    simp only [Bool.false_eq_true, ↓reduceIte, hypergraphCost_leaf]
  have h12 : fig1Edge1 ≠ fig1Edge2 := by decide
  have h13 : fig1Edge1 ≠ fig1Edge3 := by decide
  have h23 : fig1Edge2 ≠ fig1Edge3 := by decide
  refine ⟨?_, ?_, algorithm1_zero_error fig1Prior (by norm_num) (by norm_num)⟩
  · rw [hypergraphErrorProb_eq_zero_iff]
    intro e he
    have hmem : e ∈ fig1Prior.support := he
    rw [fig1Prior_support, Finset.mem_coe, fig1Edges_def, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> assumption
  · change hypergraphExpectedCost fig1Prior fig1TraceTree = 3 / 2
    rw [hypergraphExpectedCost_def,
      sum_fig1_support _ (fun e he ↦ by simp [fig1Prior_toReal_eq_zero_of_notMem he])]
    simp only [fig1Prior_toReal, ↓reduceIte, h12.symm, h13.symm, h23.symm, hcost1, hcost2, hcost3]
    norm_num

private lemma allQueriesSatisfy_mono {V : Type*} {P Q : Finset V → Prop}
    (h : ∀ S, P S → Q S) : ∀ T : AdaptiveAlgorithm V,
    AllQueriesSatisfy P T → AllQueriesSatisfy Q T
  | .leaf _, _ => allQueriesSatisfy_leaf _ _
  | .node S k, hT => by
      rw [allQueriesSatisfy_node] at hT ⊢
      exact ⟨h S hT.1, fun b ↦ allQueriesSatisfy_mono h (k b) (hT.2 b)⟩

/-- Remark `nofurthertest` (`main.tex:462-475`), probability-zero part: any vertex with posterior
infection probability `0` is excluded from `activeVertices 𝒟` (moved to $W$), excluded from
`greedySplitSet 𝒟 c (activeVertices 𝒟)`, and never queried anywhere in `algorithm1 𝒟 c` for
$c \in (0, 1/2)$. -/
theorem remark_nofurthertest_prob_zero {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    {v : V} (hv : nodeProb 𝒟 v = 0) :
    v ∉ activeVertices 𝒟 ∧
      v ∉ greedySplitSet 𝒟 c (activeVertices 𝒟) ∧
      AllQueriesSatisfy (fun Q ↦ v ∉ Q) (algorithm1 𝒟 c) := by
  have hna : v ∉ activeVertices 𝒟 :=
    ProbabilityTheory.notMem_activeVertices_of_nodeInfectionProb_eq_zero 𝒟 hv
  refine ⟨hna, fun hmem ↦ hna (ProbabilityTheory.greedySplitSet_subset 𝒟 c _ hmem), ?_⟩
  exact allQueriesSatisfy_mono (fun Q hQ hvQ ↦ by
    have hpos : 0 < nodeProb 𝒟 v := (hQ v hvQ).1
    linarith) _
    (ProbabilityTheory.greedyAdaptiveTree_never_queries_certain_or_zero 𝒟 hc0 hc1)

/-- Remark `nofurthertest` (`main.tex:462-475`), probability-one part: any vertex with posterior
infection probability `1` satisfies $w(S \setminus \{v\}) = 0$ for every $S$, remains inside
`greedySplitSet 𝒟 c S` whenever $v \in S$ and $c \in (0, 1/2)$, is never placed in the Stage-1
test set `activeVertices 𝒟 \ greedySplitSet 𝒟 c (activeVertices 𝒟)`, is never tested in
Stage 2 (`individualTestTree`), and is never queried anywhere in `algorithm1 𝒟 c`. -/
theorem remark_nofurthertest_prob_one {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    {v : V} (hv : nodeProb 𝒟 v = 1) :
    (∀ S : Finset V, subsetMass 𝒟 (S.erase v) = 0) ∧
    (∀ S : Finset V, v ∈ S → v ∈ greedySplitSet 𝒟 c S) ∧
    v ∉ activeVertices 𝒟 \ greedySplitSet 𝒟 c (activeVertices 𝒟) ∧
    AllQueriesSatisfy (fun Q ↦ v ∉ Q) (individualTestTree 𝒟 (activeVertices 𝒟)) ∧
    AllQueriesSatisfy (fun Q ↦ v ∉ Q) (algorithm1 𝒟 c) := by
  have hva : v ∈ activeVertices 𝒟 := by
    rw [ProbabilityTheory.mem_activeVertices]
    change 0 < nodeProb 𝒟 v
    rw [hv]; norm_num
  have hmem : ∀ S : Finset V, v ∈ S → v ∈ greedySplitSet 𝒟 c S := fun S hvS ↦
    ProbabilityTheory.mem_greedySplitSet_of_nodeInfectionProb_eq_one 𝒟 hc0 hc1 S hvS hv
  refine ⟨fun S ↦ ProbabilityTheory.subsetWeight_erase_eq_zero_of_nodeInfectionProb_eq_one 𝒟 S hv,
    hmem, fun hdiff ↦ (Finset.mem_sdiff.mp hdiff).2 (hmem (activeVertices 𝒟) hva),
    allQueriesSatisfy_mono (fun Q hQ hvu ↦ by
      rcases hQ with ⟨u, _, rfl, _, hu1⟩
      rw [Finset.mem_singleton] at hvu; subst hvu; linarith) _
      (ProbabilityTheory.individualTestTree_queries_singleton 𝒟 (activeVertices 𝒟)),
    allQueriesSatisfy_mono (fun Q hQ hvQ ↦ by
      have hlt : nodeProb 𝒟 v < 1 := (hQ v hvQ).2
      linarith) _
      (ProbabilityTheory.greedyAdaptiveTree_never_queries_certain_or_zero 𝒟 hc0 hc1)⟩

/-! ### Section 3.4: Algorithm 1 on `ex:islands` (`main.tex:476-498`) -/

private lemma islandsPrior_posPosterior_eq {k m : ℕ} (hm : 0 < m) (p : Fin k → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (j : Fin k) (r : Fin m)
    (hpos : 0 < ∑ e ∈ Finset.univ.filter
      (fun e : Finset (Fin k × Fin m) ↦ ¬ e ⊆ Finset.univ.erase (j, r)),
      (islandsPrior k m p hp e).toReal) :
    posPosterior (islandsPrior k m p hp) (Finset.univ.erase (j, r)) hpos =
      islandsPrior k m (Function.update p j 1)
        (fun i ↦ by by_cases hij : i = j <;> simp [hij, hp i]) := by
  have hnp : nodeInfectionProb (islandsPrior k m p hp) (j, r) = p j :=
    islandsPrior_nodeProb k m p hp j r
  have hpj_pos : 0 < p j := by
    rw [sum_filter_not_subset_toReal, subsetWeight_erase_univ, hnp] at hpos
    linarith
  have hw : 1 - subsetWeight (islandsPrior k m p hp) (Finset.univ.erase (j, r)) = p j := by
    rw [subsetWeight_erase_univ, hnp]; ring
  ext e
  rw [← ENNReal.toReal_eq_toReal_iff' ((posPosterior _ _ _).apply_ne_top e)
    ((islandsPrior _ _ _ _).apply_ne_top e), posPosterior_toReal, hw,
    islandsPrior_toReal hm p hp e, islandsPrior_toReal hm (Function.update p j 1) _ e]
  by_cases hall : ∀ i : Fin k, islandBlock k m i ⊆ e ∨ Disjoint e (islandBlock k m i)
  · simp_rw [ite_eq_left_iff.mpr (absurd hall)]
    by_cases hsub : islandBlock k m j ⊆ e
    · have hnot : ¬ e ⊆ Finset.univ.erase (j, r) := fun h ↦
        (Finset.mem_erase.mp (h (hsub (by simp)))).1 rfl
      rw [ite_eq_left_iff.mpr (absurd hnot), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ite_eq_left_iff.mpr (absurd hsub), mul_div_cancel_left₀ _ hpj_pos.ne',
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ite_eq_left_iff.mpr (absurd hsub), Function.update_self, one_mul]
      exact Finset.prod_congr rfl fun i hi ↦ by
        simp [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    · have hmem : (j, r) ∉ e := fun h ↦
        Finset.disjoint_left.mp ((hall j).resolve_left hsub) h (by simp)
      have hesub : e ⊆ Finset.univ.erase (j, r) := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxj ↦ hmem (hxj ▸ hx), Finset.mem_univ x⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ (h hesub).elim)]
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hsub])).symm
  · simp only [ite_eq_right_iff.mpr (fun h ↦ (hall h).elim), zero_div, ite_self]

private lemma islandsPrior_negPosterior_eq {k m : ℕ} (hm : 0 < m) (p : Fin k → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (j : Fin k) (r : Fin m)
    (hneg : 0 < ∑ e ∈ Finset.univ.filter
      (fun e : Finset (Fin k × Fin m) ↦ e ⊆ Finset.univ.erase (j, r)),
      (islandsPrior k m p hp e).toReal) :
    negPosterior (islandsPrior k m p hp) (Finset.univ.erase (j, r)) hneg =
      islandsPrior k m (Function.update p j 0)
        (fun i ↦ by by_cases hij : i = j <;> simp [hij, hp i]) := by
  have hnp : nodeInfectionProb (islandsPrior k m p hp) (j, r) = p j :=
    islandsPrior_nodeProb k m p hp j r
  have h1pj_pos : 0 < 1 - p j := by
    rwa [sum_filter_subset_toReal, subsetWeight_erase_univ, hnp] at hneg
  have hw : subsetWeight (islandsPrior k m p hp) (Finset.univ.erase (j, r)) = 1 - p j := by
    rw [subsetWeight_erase_univ, hnp]
  ext e
  rw [← ENNReal.toReal_eq_toReal_iff' ((negPosterior _ _ _).apply_ne_top e)
    ((islandsPrior _ _ _ _).apply_ne_top e), negPosterior_toReal, hw,
    islandsPrior_toReal hm p hp e, islandsPrior_toReal hm (Function.update p j 0) _ e]
  by_cases hall : ∀ i : Fin k, islandBlock k m i ⊆ e ∨ Disjoint e (islandBlock k m i)
  · simp_rw [ite_eq_left_iff.mpr (absurd hall)]
    by_cases hsub : islandBlock k m j ⊆ e
    · have hnot : ¬ e ⊆ Finset.univ.erase (j, r) := fun h ↦
        (Finset.mem_erase.mp (h (hsub (by simp)))).1 rfl
      rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hsub])).symm
    · have hmem : (j, r) ∉ e := fun h ↦
        Finset.disjoint_left.mp ((hall j).resolve_left hsub) h (by simp)
      have hesub : e ⊆ Finset.univ.erase (j, r) := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxj ↦ hmem (hxj ▸ hx), Finset.mem_univ x⟩
      rw [ite_eq_left_iff.mpr (absurd hesub), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ite_eq_right_iff.mpr (fun h ↦ (hsub h).elim), mul_div_cancel_left₀ _ h1pj_pos.ne',
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ite_eq_right_iff.mpr (fun h ↦ (hsub h).elim), Function.update_self, sub_zero, one_mul]
      exact Finset.prod_congr rfl fun i hi ↦ by
        simp [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  · simp only [ite_eq_right_iff.mpr (fun h ↦ (hall h).elim), zero_div, ite_self]

/-- Testing any single node `(j, r)` in `islandsPrior` completely determines the posterior
infection probability of every node `(j, r')` on island `j` (all `1` if positive, all `0` if
negative), while leaving the marginal infection probability of every node on any other island
`j' ≠ j` unchanged (`main.tex:477, 484`). -/
theorem islandsPrior_single_test_determines_island {k m : ℕ} (hm : 0 < m)
    (p : Fin k → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (j : Fin k) (r : Fin m) :
    (∀ hpos : 0 < ∑ e ∈ Finset.univ.filter
        (fun e : Finset (Fin k × Fin m) ↦ ¬ e ⊆ Finset.univ.erase (j, r)),
        (islandsPrior k m p hp e).toReal,
      let 𝒟_pos := posPosterior (islandsPrior k m p hp) (Finset.univ.erase (j, r)) hpos
      (∀ r' : Fin m, nodeProb 𝒟_pos (j, r') = 1) ∧
      (∀ j' : Fin k, j' ≠ j → ∀ r' : Fin m, nodeProb 𝒟_pos (j', r') = p j')) ∧
    (∀ hneg : 0 < ∑ e ∈ Finset.univ.filter
        (fun e : Finset (Fin k × Fin m) ↦ e ⊆ Finset.univ.erase (j, r)),
        (islandsPrior k m p hp e).toReal,
      let 𝒟_neg := negPosterior (islandsPrior k m p hp) (Finset.univ.erase (j, r)) hneg
      (∀ r' : Fin m, nodeProb 𝒟_neg (j, r') = 0) ∧
      (∀ j' : Fin k, j' ≠ j → ∀ r' : Fin m, nodeProb 𝒟_neg (j', r') = p j')) := by
  constructor
  · intro hpos; dsimp only; rw [islandsPrior_posPosterior_eq hm p hp j r hpos]
    exact ⟨fun r' ↦ by rw [islandsPrior_nodeProb, Function.update_self],
      fun j' hj' r' ↦ by rw [islandsPrior_nodeProb, Function.update_of_ne hj']⟩
  · intro hneg; dsimp only; rw [islandsPrior_negPosterior_eq hm p hp j r hneg]
    exact ⟨fun r' ↦ by rw [islandsPrior_nodeProb, Function.update_self],
      fun j' hj' r' ↦ by rw [islandsPrior_nodeProb, Function.update_of_ne hj']⟩

/-- First visit to line 9 (`alg:removebig`) of Algorithm 1 on the $4 \times 3$ islands example
(`main.tex:479-484`): for $p = (\varepsilon, 1/2, 1/2, 1 - \gamma)$ with
$0 < \varepsilon < c < 1/2$ and $0 < \gamma < c$, removing a single vertex $v$ leaves weight
$1 - \varepsilon > 1 - c$ (low island $0$), $1/2 \in [c, 1 - c]$ (moderate islands $1, 2$), or
$\gamma < c$ (high island $3$); hence $c \le w(V \setminus \{v\}) \le 1 - c$ holds iff $v$ lies
in a moderate island. -/
theorem islandsPrior_first_removebig_iff {ε γ c : ℝ}
    (hε0 : 0 < ε) (hεc : ε < c) (hγ0 : 0 < γ) (hγc : γ < c) (hc : c < 1 / 2) :
    let p : Fin 4 → ℝ := ![ε, 1 / 2, 1 / 2, 1 - γ]
    have hp : ∀ j : Fin 4, 0 ≤ p j ∧ p j ≤ 1 := fun j ↦ by
      fin_cases j <;> constructor <;> simp [p] <;> linarith
    let 𝒟 := islandsPrior 4 3 p hp
    (∀ r : Fin 3, subsetMass 𝒟 (Finset.univ.erase (0, r)) = 1 - ε ∧
      1 - c < subsetMass 𝒟 (Finset.univ.erase (0, r))) ∧
    (∀ r : Fin 3, subsetMass 𝒟 (Finset.univ.erase (1, r)) = 1 / 2) ∧
    (∀ r : Fin 3, subsetMass 𝒟 (Finset.univ.erase (2, r)) = 1 / 2) ∧
    (∀ r : Fin 3, subsetMass 𝒟 (Finset.univ.erase (3, r)) = γ ∧
      subsetMass 𝒟 (Finset.univ.erase (3, r)) < c) ∧
    (∀ v : Fin 4 × Fin 3,
      (c ≤ subsetMass 𝒟 (Finset.univ.erase v) ∧ subsetMass 𝒟 (Finset.univ.erase v) ≤ 1 - c) ↔
        v.1 = 1 ∨ v.1 = 2) := by
  intro p hp 𝒟
  have hw0 : ∀ r : Fin 3, subsetMass 𝒟 (Finset.univ.erase (0, r)) = 1 - ε := fun r ↦ by
    rw [subsetMass_erase_single, islandsPrior_nodeProb]; simp [p]
  have hw1 : ∀ r : Fin 3, subsetMass 𝒟 (Finset.univ.erase (1, r)) = 1 / 2 := fun r ↦ by
    rw [subsetMass_erase_single, islandsPrior_nodeProb]; norm_num [p]
  have hw2 : ∀ r : Fin 3, subsetMass 𝒟 (Finset.univ.erase (2, r)) = 1 / 2 := fun r ↦ by
    rw [subsetMass_erase_single, islandsPrior_nodeProb]; norm_num [p]
  have hw3 : ∀ r : Fin 3, subsetMass 𝒟 (Finset.univ.erase (3, r)) = γ := fun r ↦ by
    rw [subsetMass_erase_single, islandsPrior_nodeProb]; simp only [p, Matrix.cons_val]; ring
  refine ⟨fun r ↦ ⟨hw0 r, by rw [hw0 r]; linarith⟩, hw1, hw2,
    fun r ↦ ⟨hw3 r, by rw [hw3 r]; linarith⟩, fun ⟨j, r⟩ ↦ ?_⟩
  fin_cases j
  · change (c ≤ subsetMass 𝒟 (Finset.univ.erase (0, r)) ∧
      subsetMass 𝒟 (Finset.univ.erase (0, r)) ≤ 1 - c) ↔ ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 2)
    rw [hw0 r]; simp only [Fin.reduceEq, or_self, iff_false, not_and, not_le]; intro _; linarith
  · change (c ≤ subsetMass 𝒟 (Finset.univ.erase (1, r)) ∧
      subsetMass 𝒟 (Finset.univ.erase (1, r)) ≤ 1 - c) ↔ ((1 : Fin 4) = 1 ∨ (1 : Fin 4) = 2)
    rw [hw1 r]; simp only [true_or, iff_true]; constructor <;> linarith
  · change (c ≤ subsetMass 𝒟 (Finset.univ.erase (2, r)) ∧
      subsetMass 𝒟 (Finset.univ.erase (2, r)) ≤ 1 - c) ↔ ((2 : Fin 4) = 1 ∨ (2 : Fin 4) = 2)
    rw [hw2 r]; simp only [or_true, iff_true]; constructor <;> linarith
  · change (c ≤ subsetMass 𝒟 (Finset.univ.erase (3, r)) ∧
      subsetMass 𝒟 (Finset.univ.erase (3, r)) ≤ 1 - c) ↔ ((3 : Fin 4) = 1 ∨ (3 : Fin 4) = 2)
    rw [hw3 r]; simp only [Fin.reduceEq, or_self, iff_false, not_and, not_le]; intro h; linarith

/-! ### Non-vacuity witness -/

/-- Unconditional non-vacuity witness instantiating the Section 3 constructions on genuine
non-degenerate correlated hypergraph priors (`fig1Prior` at $c = 1/10$ and the $4 \times 3$
`islandsPrior` at $\varepsilon = 1/20$, $\gamma = 1/20$, $c = 1/10$). -/
theorem part1_sec3_nonvacuity_witness :
    ∃ (c ε γ : ℝ) (hε0 : 0 < ε) (hεc : ε < c) (hγ0 : 0 < γ) (hγc : γ < c) (hc : c < 1 / 2),
      adaptiveErrorProb fig1Prior (algorithm1 fig1Prior c) = 0 ∧
      adaptiveExpectedTests fig1Prior fig1TraceTree = 3 / 2 ∧
      let p : Fin 4 → ℝ := ![ε, 1 / 2, 1 / 2, 1 - γ]
      have hp : ∀ j : Fin 4, 0 ≤ p j ∧ p j ≤ 1 := fun j ↦ by
        fin_cases j <;> constructor <;> simp [p] <;> linarith
      let 𝒟 := islandsPrior 4 3 p hp
      adaptiveErrorProb 𝒟 (algorithm1 𝒟 c) = 0 ∧
      (𝒟 (islandBlock 4 3 0 ∪ islandBlock 4 3 3)).toReal <
        (𝒟 (islandBlock 4 3 3)).toReal ∧
      (c ≤ subsetMass 𝒟 (Finset.univ.erase (1, 0)) ∧
        subsetMass 𝒟 (Finset.univ.erase (1, 0)) ≤ 1 - c) := by
  refine ⟨1 / 10, 1 / 20, 1 / 20, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  have h1 := islandsPrior_proper_subset_higher_prob (ε := 1 / 20) (γ := 1 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := islandsPrior_first_removebig_iff (ε := 1 / 20) (γ := 1 / 20) (c := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨algorithm1_zero_error fig1Prior (by norm_num) (by norm_num),
    fig1_example_expected_tests.2.1, algorithm1_zero_error _ (by norm_num) (by norm_num),
    h1.2.2.2, (h2.2.2.2.2 (1, 0)).mpr (Or.inl rfl)⟩

end Papers.arxiv_2412_17751
