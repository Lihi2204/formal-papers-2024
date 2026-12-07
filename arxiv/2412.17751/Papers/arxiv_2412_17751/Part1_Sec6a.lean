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
public import PaperLib.Probability.GroupTesting.GreedyAdaptiveBounds
public import PaperLib.Probability.GroupTesting.InstanceLowerBounds

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section 6 (Part A, §§6.1–6.3): Lower Bounds and Separations for Entropy and $\mu$

Formalizes Sections 6.1–6.3 (`main.tex:748-900`) of Hesam Nikpey, Saswati Sarkar, and Shirin
Saeedi Bidokhti, *"Group Testing with General Correlation Using Hypergraphs"*
(`arXiv:2412.17751v2`):

1. **Section 6.1 (`sec:looseent`, `main.tex:758-843`)**:
   - Example `app:examplehighprob` (`highProbEdges`, `highProbPrior`) and Claim `AppendixB`
     (`claim_AppendixB`, `claim_AppendixB_randomized`): $H(X) = \log_2 n$, $\mu = n - 1$, yet
     constant success probability requires $\Omega(n)$ tests, and Algorithm 1 immediately enters
     Stage 2 (`highProbPrior_greedySplitSet`).
   - Example `ex:62` and Claim `app:ex62` (`claim_ex62`, `claim_ex62_randomized`), together with
     Algorithm 1's Stage-1 reduction on a uniform $(d + 1)$-clique (`ex62_clique_greedySplitSet`).
   - Example `graphentropy:2` (`example_graphentropy2_size_entropy_mu`,
     `example_graphentropy2_lower_bound`, `example_graphentropy2_lower_bound_randomized`, and
     the iterative stopping bound `example_graphentropy2_iterative_bound`, $m \le |E| \le m + d$).
2. **Section 6.2 (`sec:loosemu`, `main.tex:845-880`, `fig:linegraph`, `fig:graphnbig`)**:
   - Example `ex:nested` (`nestedEdges`, `nestedPrior`, `example_nested_mu`,
     `example_nested_entropy`, `example_nested_binary_search`).
   - Example `ex:biggraph` (`bigGraphCommunity`, `bigGraphSmallEdge`, `bigGraphLargeEdge`,
     `bigGraphPrior`, `bigGraphPrior_expectedInfected`, `bigGraphPrior_entropy`,
     `bigGraphPrior_lower_bound`, `bigGraphTree`, `bigGraphPrior_upper_bound`), showing
     $\mu = (n^2 - 1)/2 = \Theta(n^2)$ and $H(X) = 1 + \frac{3}{2}\log_2 n = O(\log n)$, while
     the optimal adaptive complexity is $\Theta(n)$.
3. **Section 6.3 (`sec:tightmu`, `main.tex:883-900`)**:
   - Example `ex:muopt` and Claim (`claim_ex_muopt`, `claim_ex_muopt_downward_closed`, and
     randomized counterparts): zero-error recovery requires at least $\mu$ expected tests under full
     (or downward-closed) support.

## Minor Source Notes (`main.tex:814`)

In the footnote at `main.tex:814` (`arXiv:2412.17751v2`), for the uniform distribution over the
$d + 1$ edges of size $d$ inside a $(d + 1)$-set $S$, the text writes $w(V \setminus \{v\}) = 1/d$
and $1/d < c < 0.5$. Since there are $d + 1$ edges in $S$ and $v$ is omitted from exactly one of
them, the exact weight is $w(V \setminus \{v\}) = 1/(d + 1)$, giving the sharp threshold condition
$1/(d + 1) < c < 1/2$ under which Stage 1 removes $V \setminus S$ and Stage 2 tests all $d + 1$
nodes of $S$ individually ($d + 2$ tests total).

All proofs use only standard Lean axioms.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2412_17751

open ProbabilityTheory InformationTheory QueryComplexity

/-! ### Section 6.1: When Entropy is a Loose Lower Bound (`main.tex:758-843`) -/

section Sec61

/-- Edge set $E = \{V \setminus \{i\} \mid i \in V\}$ of Example `app:examplehighprob`
(`main.tex:763-767`). -/
def highProbEdges (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.image (fun i : Fin n ↦ Finset.univ.erase i)

/-- Definitional unfolding of `highProbEdges`. -/
lemma highProbEdges_def (n : ℕ) :
    highProbEdges n = Finset.univ.image (fun i : Fin n ↦ Finset.univ.erase i) := by
  rfl

private lemma erase_univ_injective (n : ℕ) :
    Function.Injective (fun i : Fin n ↦ (Finset.univ : Finset (Fin n)).erase i) := by
  intro i j hij
  dsimp only at hij
  by_contra hne
  have hi : i ∈ (Finset.univ : Finset (Fin n)).erase j :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
  rw [← hij] at hi
  exact (Finset.mem_erase.mp hi).1 rfl

lemma highProbEdges_nonempty {n : ℕ} (hn : 1 ≤ n) : (highProbEdges n).Nonempty :=
  ⟨Finset.univ.erase ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

@[simp] lemma highProbEdges_card (n : ℕ) : (highProbEdges n).card = n := by
  rw [highProbEdges_def, Finset.card_image_of_injective Finset.univ (erase_univ_injective n),
    Finset.card_univ, Fintype.card_fin]

/-- Uniform prior over `highProbEdges n` (`Example app:examplehighprob`, `main.tex:763-767`). -/
noncomputable def highProbPrior (n : ℕ) (hn : 1 ≤ n) : HypergraphPrior (Fin n) :=
  uniformEdgesPMF (highProbEdges n) (highProbEdges_nonempty hn)

/-- Definitional unfolding of `highProbPrior`. -/
lemma highProbPrior_def (n : ℕ) (hn : 1 ≤ n) :
    highProbPrior n hn = uniformEdgesPMF (highProbEdges n) (highProbEdges_nonempty hn) := by
  rfl

@[simp] lemma highProbPrior_toReal (n : ℕ) (hn : 1 ≤ n) (e : Finset (Fin n)) :
    (highProbPrior n hn e).toReal = if e ∈ highProbEdges n then (n : ℝ)⁻¹ else 0 := by
  rw [highProbPrior_def, uniformEdgesPMF_toReal, highProbEdges_card]

/-- Entropy of `highProbPrior n hn` equals $\log_2 n$ (`main.tex:769`). -/
theorem highProbPrior_entropy (n : ℕ) (hn : 1 ≤ n) :
    priorEntropy (highProbPrior n hn) = Real.logb 2 (n : ℝ) := by
  change InformationTheory.pmfEntropyBase 2 (highProbPrior n hn) = Real.logb 2 (n : ℝ)
  rw [highProbPrior_def, pmfEntropyBase_uniformEdgesPMF, highProbEdges_card]

/-- Expected number of infected vertices under `highProbPrior n hn` equals $n - 1$. -/
theorem highProbPrior_expectedInfected (n : ℕ) (hn : 1 ≤ n) :
    expectedInfected (highProbPrior n hn) = (n : ℝ) - 1 := by
  rw [eq_mu_double_counting,
    ← Finset.sum_subset (Finset.subset_univ (highProbEdges n)) fun e _ he ↦ by
      simp [highProbPrior_toReal, he]]
  have hcongr : ∑ e ∈ highProbEdges n, (highProbPrior n hn e).toReal * (e.card : ℝ) =
      ∑ _e ∈ highProbEdges n, (n : ℝ)⁻¹ * ((n - 1 : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he' := he
    rw [highProbEdges_def] at he'
    rcases Finset.mem_image.mp he' with ⟨i, _, rfl⟩
    simp only [highProbPrior_toReal, he, ↓reduceIte,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, highProbEdges_card]
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hsub]
  field_simp [hn_pos]

/-- **Claim `AppendixB`** (`main.tex:771-782`, deterministic adaptive): any adaptive algorithm
achieving success probability $p_s$ on `highProbPrior n hn` requires at least
$(n p_s - 1) / 2 = \Omega(n)$ expected tests. -/
theorem claim_AppendixB (n : ℕ) (hn : 1 ≤ n) (T : AdaptiveAlgorithm (Fin n)) :
    ((n : ℝ) * adaptiveSuccessProb (highProbPrior n hn) T - 1) / 2 ≤
      adaptiveExpectedTests (highProbPrior n hn) T := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let B : Fin n → Finset (Fin n) := fun i ↦ {i}
  have hB_ne : ∀ i : Fin n, (B i).Nonempty := fun i ↦ Finset.singleton_nonempty i
  have hB_sub : ∀ i : Fin n, B i ⊆ Finset.univ := fun _ ↦ Finset.subset_univ _
  have hB_disj : ∀ i j : Fin n, i ≠ j → Disjoint (B i) (B j) := fun i j hij ↦
    Finset.disjoint_singleton.mpr hij
  have hmb := missingBlock_uniform_adaptive_lower_bound Finset.univ B hB_ne hB_sub hB_disj T
  dsimp only at hmb
  have hE_eq : Finset.univ.image (fun i : Fin n ↦ Finset.univ \ B i) = highProbEdges n := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, highProbEdges_def, B,
      ← Finset.erase_eq]
  have hpmf_eq : uniformEdgesPMF (Finset.univ.image (fun i : Fin n ↦ Finset.univ \ B i))
      ⟨Finset.univ \ B (Classical.arbitrary (Fin n)),
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ = highProbPrior n hn := by
    ext e
    simp only [uniformEdgesPMF_apply, hE_eq, highProbPrior_def]
  rw [hpmf_eq, Fintype.card_fin] at hmb
  exact hmb

/-- **Claim `AppendixB`** (`main.tex:771-782`, randomized adaptive): any randomized algorithm
achieving success probability $p_s$ on `highProbPrior n hn` requires at least
$(n p_s - 1) / 2 = \Omega(n)$ expected tests. -/
theorem claim_AppendixB_randomized {R : Type*} [Fintype R] (n : ℕ) (hn : 1 ≤ n)
    (A : RandomizedAlgorithm (Fin n) R) :
    ((n : ℝ) * A.successProb (highProbPrior n hn) - 1) / 2 ≤
      A.expectedCost (highProbPrior n hn) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let B : Fin n → Finset (Fin n) := fun i ↦ {i}
  have hB_ne : ∀ i : Fin n, (B i).Nonempty := fun i ↦ Finset.singleton_nonempty i
  have hB_sub : ∀ i : Fin n, B i ⊆ Finset.univ := fun _ ↦ Finset.subset_univ _
  have hB_disj : ∀ i j : Fin n, i ≠ j → Disjoint (B i) (B j) := fun i j hij ↦
    Finset.disjoint_singleton.mpr hij
  have hmb := missingBlock_uniform_randomized_lower_bound Finset.univ B hB_ne hB_sub hB_disj A
  dsimp only at hmb
  have hE_eq : Finset.univ.image (fun i : Fin n ↦ Finset.univ \ B i) = highProbEdges n := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, highProbEdges_def, B,
      ← Finset.erase_eq]
  have hpmf_eq : uniformEdgesPMF (Finset.univ.image (fun i : Fin n ↦ Finset.univ \ B i))
      ⟨Finset.univ \ B (Classical.arbitrary (Fin n)),
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ = highProbPrior n hn := by
    ext e
    simp only [uniformEdgesPMF_apply, hE_eq, highProbPrior_def]
  rw [hpmf_eq, Fintype.card_fin] at hmb
  exact hmb

private lemma highProbPrior_nodeProb {n : ℕ} (hn : 1 ≤ n) (v : Fin n) :
    nodeProb (highProbPrior n hn) v = ((n : ℝ) - 1) / (n : ℝ) := by
  rw [nodeProb_def,
    ← Finset.sum_subset (Finset.subset_univ (highProbEdges n)) fun e _ he ↦ by
      simp [highProbPrior_toReal, he]]
  rw [highProbEdges_def, Finset.sum_image fun _ _ _ _ h ↦ erase_univ_injective n h]
  have hterm : ∀ i : Fin n,
      (if v ∈ Finset.univ.erase i then (highProbPrior n hn (Finset.univ.erase i)).toReal else 0) =
        if i = v then 0 else (n : ℝ)⁻¹ := fun i ↦ by
    have hiE : Finset.univ.erase i ∈ highProbEdges n := by
      rw [highProbEdges_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    by_cases hiv : i = v
    · subst hiv; simp
    · have hvmem : v ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hiv, Finset.mem_univ v⟩
      simp [hvmem, hiv, hiE]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.add_sum_erase Finset.univ
    (fun i : Fin n ↦ if i = v then (0 : ℝ) else (n : ℝ)⁻¹) (Finset.mem_univ v)]
  simp only [↓reduceIte, zero_add]
  have hsum : ∑ i ∈ Finset.univ.erase v, (if i = v then (0 : ℝ) else (n : ℝ)⁻¹) =
      ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ := by
    rw [Finset.sum_congr rfl fun i hi ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hi).1,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsum, Nat.cast_sub hn, Nat.cast_one]
  ring

private lemma highProbPrior_activeVertices {n : ℕ} (hn : 2 ≤ n) :
    activeVertices (highProbPrior n (by omega)) = Finset.univ := by
  ext v
  simp only [mem_activeVertices, Finset.mem_univ, iff_true]
  change 0 < nodeProb (highProbPrior n (by omega)) v
  rw [highProbPrior_nodeProb]
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  exact div_pos (by linarith) hn_pos

/-- Algorithm 1 on Example `app:examplehighprob` (`main.tex:814` footnote): when
$1/n < c < 1/2$ and $n \ge 2$, `greedySplitSet` terminates immediately at $V = \mathrm{Finset.univ}$
so Stage 1 tests $\emptyset$ once and Stage 2 tests all $n$ nodes individually ($n + 1$ tests). -/
theorem highProbPrior_greedySplitSet {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc1 : 1 / (n : ℝ) < c)
    (hc2 : c < 1 / 2) :
    greedySplitSet (highProbPrior n (by omega)) c
      (activeVertices (highProbPrior n (by omega))) = Finset.univ := by
  classical
  have hn1 : 1 ≤ n := by omega
  rw [highProbPrior_activeVertices hn, greedySplitSet_def]
  have hw : ∀ v : Fin n, subsetMass (highProbPrior n hn1) (Finset.univ.erase v) =
      1 / (n : ℝ) := fun v ↦ by
    rw [subsetMass_erase_single, highProbPrior_nodeProb hn1 v]
    have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_pos]; ring
  have h1 : ¬ ∃ v ∈ (Finset.univ : Finset (Fin n)),
      c ≤ subsetWeight (highProbPrior n hn1) (Finset.univ.erase v) ∧
        subsetWeight (highProbPrior n hn1) (Finset.univ.erase v) ≤ 1 - c := by
    rintro ⟨v, _, hcv, _⟩
    have hv := hw v
    change subsetWeight (highProbPrior n hn1) (Finset.univ.erase v) = 1 / (n : ℝ) at hv
    linarith
  have h2 : ¬ ∃ v ∈ (Finset.univ : Finset (Fin n)),
      1 - c < subsetWeight (highProbPrior n hn1) (Finset.univ.erase v) := by
    rintro ⟨v, _, hgt⟩
    have hv := hw v
    change subsetWeight (highProbPrior n hn1) (Finset.univ.erase v) = 1 / (n : ℝ) at hv
    linarith
  rw [dite_eq_right h1, dite_eq_right h2]

/-- Algorithm 1 performs $n + 1$ tests (1 empty-set test in Stage 1 plus $n$ individual tests in
Stage 2) for every edge of `highProbPrior n hn` when $1/n < c < 1/2$ and $n \ge 2$ (`main.tex:814`
footnote). -/
theorem highProbPrior_greedyAdaptiveTree_cost {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc1 : 1 / (n : ℝ) < c) (hc2 : c < 1 / 2) (e : Finset (Fin n)) :
    adaptiveTests (greedyAdaptiveTree (highProbPrior n (by omega)) c) e = n + 1 := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hc0 : 0 < c := lt_trans (one_div_pos.mpr hn_pos) hc1
  have hc : 0 < c ∧ c < 1 / 2 := ⟨hc0, hc2⟩
  have hnot1 : ¬ ∃ e₀ : Finset (Fin n), (highProbPrior n hn1 e₀).toReal = 1 := by
    rintro ⟨e₀, he₀⟩
    rw [highProbPrior_toReal] at he₀
    split_ifs at he₀ with hm
    · have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hinv : (n : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hn_ge
      linarith
    · norm_num at he₀
  have hsplit := highProbPrior_greedySplitSet hn hc1 hc2
  have hnbal : ¬ (c ≤ subsetWeight (highProbPrior n hn1)
      (greedySplitSet (highProbPrior n hn1) c (activeVertices (highProbPrior n hn1))) ∧
      subsetWeight (highProbPrior n hn1)
        (greedySplitSet (highProbPrior n hn1) c (activeVertices (highProbPrior n hn1))) ≤
        1 - c) := by
    rw [hsplit, subsetWeight_def]
    have hall : ∑ f : Finset (Fin n),
        (if f ⊆ Finset.univ then (highProbPrior n hn1 f).toReal else 0) = 1 := by
      simp only [Finset.subset_univ, ↓reduceIte, (highProbPrior n hn1).sum_toReal_eq_one]
    rw [hall]
    rintro ⟨_, hle⟩
    linarith
  rw [greedyAdaptiveTree_def, greedyAdaptiveTreeWith_def, greedyStep_of_unbal hc hnot1 hnbal]
  dsimp only
  have hpool : activeVertices (highProbPrior n hn1) \
      greedySplitSet (highProbPrior n hn1) c (activeVertices (highProbPrior n hn1)) = ∅ := by
    rw [hsplit, highProbPrior_activeVertices hn, Finset.sdiff_self]
  rw [hpool]
  change ProbabilityTheory.hypergraphCost _ e = _
  rw [hypergraphCost_node,
    (groupOracle_edgeIndicator_eq_false_iff e ∅).mpr (Finset.disjoint_empty_right e)]
  simp only [Bool.false_eq_true, ↓reduceIte, hypergraphCost_individualTestTree]
  set S' := greedySplitSet (highProbPrior n hn1) c (activeVertices (highProbPrior n hn1))
  have hS'_eq : S' = Finset.univ := hsplit
  have hpost : negPosterior (highProbPrior n hn1) S' (greedy_hneg (highProbPrior n hn1) hc0 hc2) =
      highProbPrior n hn1 := by
    ext f
    rw [← ENNReal.toReal_eq_toReal_iff' ((negPosterior ..).apply_ne_top f)
      ((highProbPrior n hn1).apply_ne_top f)]
    rw [negPosterior_toReal]
    have hf_sub : f ⊆ S' := by rw [hS'_eq]; exact Finset.subset_univ f
    have hsw : subsetWeight (highProbPrior n hn1) S' = 1 := by
      rw [hS'_eq, subsetWeight_def]
      simp only [Finset.subset_univ, ↓reduceIte, (highProbPrior n hn1).sum_toReal_eq_one]
    simp [hf_sub, hsw]
  have hS'_raw : greedySplitSet (highProbPrior n hn1) c (activeVertices (highProbPrior n hn1)) =
      Finset.univ := hsplit
  rw [hpost, hS'_raw]
  have hunc : (Finset.univ.filter fun v : Fin n ↦
      0 < nodeInfectionProb (highProbPrior n hn1) v ∧
        nodeInfectionProb (highProbPrior n hn1) v < 1) = Finset.univ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hnv : nodeInfectionProb (highProbPrior n hn1) v = ((n : ℝ) - 1) / (n : ℝ) :=
      highProbPrior_nodeProb hn1 v
    rw [hnv]
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact ⟨div_pos (by linarith) hn_pos, (div_lt_one hn_pos).mpr (by linarith)⟩
  rw [hunc, Finset.card_univ, Fintype.card_fin]
  omega

/-- **Claim `app:ex62`** (`main.tex:793-807`, deterministic adaptive): for any $d$-uniform edge
family $E$ covering at least an $r$-fraction of all $\binom{n}{d}$ subsets ($d < n$, $0 < r$),
there exists a $(d+1)$-set $S$ whose uniform sub-edge prior has entropy $\le \log_2(d + 1)$ and
requires $\ge (r(d + 1) p_s - 1) / 2 = \Omega(d)$ expected tests for success probability $p_s$. -/
theorem claim_ex62 {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} {r : ℝ}
    (hd : d < Fintype.card V) (hr : 0 < r) (E : Finset (Finset V))
    (hE : E ⊆ Finset.powersetCard d Finset.univ)
    (hcard : r * (Nat.choose (Fintype.card V) d : ℝ) ≤ (E.card : ℝ)) :
    ∃ (S : Finset V) (hES_ne : (edgeSetIn E S).Nonempty),
      S.card = d + 1 ∧
      let 𝒟 := uniformEdgesPMF (edgeSetIn E S) hES_ne
      priorEntropy 𝒟 ≤ Real.logb 2 ((d + 1 : ℕ) : ℝ) ∧
        ∀ T : AdaptiveAlgorithm V,
          (r * ((d + 1 : ℕ) : ℝ) * adaptiveSuccessProb 𝒟 T - 1) / 2 ≤
            adaptiveExpectedTests 𝒟 T :=
  exists_dense_clique_adaptive_lower_bound hd hr E hE hcard

/-- **Claim `app:ex62`** (`main.tex:793-807`, randomized adaptive counterpart). -/
theorem claim_ex62_randomized {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R]
    {d : ℕ} {r : ℝ} (hd : d < Fintype.card V) (hr : 0 < r) (E : Finset (Finset V))
    (hE : E ⊆ Finset.powersetCard d Finset.univ)
    (hcard : r * (Nat.choose (Fintype.card V) d : ℝ) ≤ (E.card : ℝ)) :
    ∃ (S : Finset V) (hES_ne : (edgeSetIn E S).Nonempty),
      S.card = d + 1 ∧
      let 𝒟 := uniformEdgesPMF (edgeSetIn E S) hES_ne
      priorEntropy 𝒟 ≤ Real.logb 2 ((d + 1 : ℕ) : ℝ) ∧
        ∀ A : RandomizedAlgorithm V R,
          (r * ((d + 1 : ℕ) : ℝ) * A.successProb 𝒟 - 1) / 2 ≤
            A.expectedCost 𝒟 := by
  obtain ⟨S, hS, hES⟩ := exists_dense_clique_subset hd E hE hcard
  obtain ⟨hES_ne, hent, hrand⟩ := dense_clique_uniform_randomized_lower_bound (R :=
    R) hr E hE hS hES
  exact ⟨S, hES_ne, hS, hent, hrand⟩

/-- Footnote at `main.tex:814` for Example `ex:62`: on the uniform distribution over all $d$-subsets
of a $(d + 1)$-clique $S$, when $1/(d + 1) < c < 1/2$, `greedySplitSet` starting from
`Finset.univ` strips $V \setminus S$ and terminates at $S$, so Stage 1 tests $V \setminus S$ once
and Stage 2 tests all $d + 1$ vertices of $S$ individually. -/
theorem ex62_clique_greedySplitSet {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {S : Finset V} (hS : S.card = d + 1)
    (hne : (Finset.powersetCard d S).Nonempty)
    {c : ℝ} (hc1 : 1 / ((d + 1 : ℕ) : ℝ) < c) (hc2 : c < 1 / 2) :
    let 𝒟 := uniformEdgesPMF (Finset.powersetCard d S) hne
    ∀ T : Finset V, S ⊆ T → greedySplitSet 𝒟 c T = S := by
  classical
  intro 𝒟 T hST
  have hEcard : (Finset.powersetCard d S).card = d + 1 := by
    rw [Finset.card_powersetCard, hS]
    have hch := Nat.choose_succ_right_eq (d + 1) d
    rw [Nat.choose_self, one_mul, show d + 1 - d = 1 by omega, mul_one] at hch
    exact hch.symm
  have hw_sub : ∀ U : Finset V, S ⊆ U → subsetWeight 𝒟 U = 1 := fun U hSU ↦ by
    rw [subsetWeight_def, ← 𝒟.sum_toReal_eq_one]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : e ∈ Finset.powersetCard d S
    · have heS : e ⊆ S := (Finset.mem_powersetCard.mp he).1
      simp [heS.trans hSU]
    · simp [𝒟, he]
  have hw_erase_in : ∀ v ∈ S, subsetWeight 𝒟 (S.erase v) = 1 / ((d + 1 : ℕ) : ℝ) := fun v hv ↦ by
    rw [subsetWeight_def]
    have hcongr : ∑ e : Finset V, (if e ⊆ S.erase v then (𝒟 e).toReal else 0) =
        ∑ e ∈ Finset.powersetCard d S, if e ⊆ S.erase v then ((d + 1 : ℕ) : ℝ)⁻¹ else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.powersetCard d S)) fun e _ he ↦ by
        split_ifs <;> simp [𝒟, he]]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [uniformEdgesPMF_toReal, ite_eq_left_iff.mpr (fun h ↦ absurd he h), hEcard]
    rw [hcongr]
    have huniq : (Finset.powersetCard d S).filter (· ⊆ S.erase v) = {S.erase v} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, he_card⟩, he_sub⟩
        exact Finset.eq_of_subset_of_card_le he_sub
          (by rw [Finset.card_erase_of_mem hv, hS, he_card]; omega)
      · rintro rfl
        exact ⟨⟨Finset.erase_subset v S, by rw [Finset.card_erase_of_mem hv, hS]; omega⟩, le_rfl⟩
    rw [← Finset.sum_filter, huniq, Finset.sum_singleton, one_div]
  suffices ∀ k : ℕ, ∀ U : Finset V, S ⊆ U → (U \ S).card = k → greedySplitSet 𝒟 c U = S from
    this (T \ S).card T hST rfl
  intro k
  induction k with
  | zero =>
      intro U hSU hU
      have hUS : U = S := Finset.Subset.antisymm
        (fun x hx ↦ by
          by_contra hxS
          have hmem : x ∈ U \ S := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
          rw [Finset.card_eq_zero.mp hU] at hmem
          exact Finset.notMem_empty x hmem)
        hSU
      rw [hUS, greedySplitSet_def]
      have h1 : ¬ ∃ v ∈ S, c ≤ subsetWeight 𝒟 (S.erase v) ∧ subsetWeight 𝒟 (S.erase v) ≤ 1 - c := by
        rintro ⟨v, hv, hcv, _⟩
        rw [hw_erase_in v hv] at hcv
        linarith
      have h2 : ¬ ∃ v ∈ S, 1 - c < subsetWeight 𝒟 (S.erase v) := by
        rintro ⟨v, hv, hgt⟩
        rw [hw_erase_in v hv] at hgt
        linarith
      rw [dite_eq_right h1, dite_eq_right h2]
  | succ k ih =>
      intro U hSU hU
      rw [greedySplitSet_def]
      have hw_erase_eq : ∀ v ∈ U, subsetWeight 𝒟 (U.erase v) =
          if v ∈ S then 1 / ((d + 1 : ℕ) : ℝ) else 1 := fun v hv ↦ by
        by_cases hvS : v ∈ S
        · simp only [hvS, ↓reduceIte]
          rw [← hw_erase_in v hvS, subsetWeight_def, subsetWeight_def]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          by_cases he : e ∈ Finset.powersetCard d S
          · have heS : e ⊆ S := (Finset.mem_powersetCard.mp he).1
            have he_iff : e ⊆ U.erase v ↔ e ⊆ S.erase v :=
              ⟨fun h x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (h hx)).1, heS hx⟩,
               fun h x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (h hx)).1, hSU (heS hx)⟩⟩
            simp [he_iff]
          · simp [𝒟, he]
        · simp only [hvS, ↓reduceIte]
          exact hw_sub (U.erase v) (Finset.subset_erase.mpr ⟨hSU, hvS⟩)
      have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
      have hc0 : 0 < c := lt_trans (one_div_pos.mpr hd1_pos) hc1
      have h1 : ¬ ∃ v ∈ U, c ≤ subsetWeight 𝒟 (U.erase v) ∧ subsetWeight 𝒟 (U.erase v) ≤ 1 - c := by
        rintro ⟨v, hv, hlo, hhi⟩
        rw [hw_erase_eq v hv] at hlo hhi
        split_ifs at hlo hhi <;> linarith
      have hex2 : ∃ v ∈ U, 1 - c < subsetWeight 𝒟 (U.erase v) := by
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (U \ S).card)
        obtain ⟨hvU, hvS⟩ := Finset.mem_sdiff.mp hv
        refine ⟨v, hvU, ?_⟩
        rw [hw_erase_eq v hvU, ite_eq_right_iff.mpr fun h ↦ absurd h hvS]
        linarith
      rw [dite_eq_right h1, dite_eq_left hex2]
      set v := Classical.choose hex2
      have hv := Classical.choose_spec hex2
      have hvS : v ∉ S := by
        intro hv_in
        have hgt := hv.2
        rw [hw_erase_eq v hv.1, ite_eq_left_iff.mpr fun h ↦ absurd hv_in h] at hgt
        linarith
      have hSU' : S ⊆ U.erase v := Finset.subset_erase.mpr ⟨hSU, hvS⟩
      have hcard' : (U.erase v \ S).card = k := by
        rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hv.1, hvS⟩),
          hU]
        omega
      exact ih (U.erase v) hSU' hcard'

/-- **Example `graphentropy:2`** (`main.tex:821-842`, size, entropy, and expected infections):
the uniform distribution over `|ι|` pairwise edge-disjoint `(d + 1)`-cliques satisfies
$|E| = |\iota|(d + 1)$, $\mu = d$, and $H(X) =
  \log_2 |E|$ (so $H(X) < \mu$ whenever $|E| < 2^d$). -/
theorem example_graphentropy2_size_entropy_mu {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [Nonempty ι] {d : ℕ} (S : ι → Finset V) (hS_card : ∀ i, (S i).card = d + 1)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Finset.powersetCard d (S i)) (Finset.powersetCard d (S j))) :
    let E : Finset (Finset V) := Finset.univ.biUnion (fun i ↦ Finset.powersetCard d (S i))
    ∃ hE : E.Nonempty,
      E.card = Fintype.card ι * (d + 1) ∧
      (∀ e ∈ E, e.card = d) ∧
      expectedInfected (uniformEdgesPMF E hE) = (d : ℝ) ∧
      priorEntropy (uniformEdgesPMF E hE) = Real.logb 2 (E.card : ℝ) ∧
      (((E.card : ℝ) < (2 : ℝ) ^ d) →
        priorEntropy (uniformEdgesPMF E hE) < expectedInfected (uniformEdgesPMF E hE)) := by
  intro E
  obtain ⟨hE, hcard, he, hmu, hent, _⟩ :=
    disjointCliques_uniform_adaptive_lower_bound S hS_card hdisj
  refine ⟨hE, hcard, he, hmu, hent, fun hlt ↦ ?_⟩
  change InformationTheory.pmfEntropyBase 2 (uniformEdgesPMF E hE) <
    ProbabilityTheory.expectedInfections (uniformEdgesPMF E hE)
  rw [hent, hmu]
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hE.card_pos
  have hlog : Real.logb 2 (E.card : ℝ) < Real.logb 2 ((2 : ℝ) ^ d) :=
    (Real.logb_lt_logb_iff (by norm_num) hE_pos (by positivity)).mpr hlt
  have hpow : Real.logb 2 ((2 : ℝ) ^ d) = (d : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  linarith

/-- **Example `graphentropy:2`** (`main.tex:821-842`, deterministic adaptive lower bound): any
adaptive algorithm with success probability $p_s$ requires at least $((d + 1) p_s - 1)/2 =
\Omega(d)$
expected tests. -/
theorem example_graphentropy2_lower_bound {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [Nonempty ι] {d : ℕ} (S : ι → Finset V) (hS_card : ∀ i, (S i).card = d + 1)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Finset.powersetCard d (S i)) (Finset.powersetCard d (S j))) :
    let E : Finset (Finset V) := Finset.univ.biUnion (fun i ↦ Finset.powersetCard d (S i))
    ∃ hE : E.Nonempty, ∀ T : AdaptiveAlgorithm V,
      (((d + 1 : ℕ) : ℝ) * adaptiveSuccessProb (uniformEdgesPMF E hE) T - 1) / 2 ≤
        adaptiveExpectedTests (uniformEdgesPMF E hE) T := by
  intro E
  obtain ⟨hE, _, _, _, _, hdet⟩ := disjointCliques_uniform_adaptive_lower_bound S hS_card hdisj
  exact ⟨hE, hdet⟩

/-- **Example `graphentropy:2`** (`main.tex:821-842`, randomized adaptive lower bound). -/
theorem example_graphentropy2_lower_bound_randomized {V ι R : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [Nonempty ι] [Fintype R] {d : ℕ} (S : ι → Finset V)
    (hS_card : ∀ i, (S i).card = d + 1)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Finset.powersetCard d (S i)) (Finset.powersetCard d (S j))) :
    let E : Finset (Finset V) := Finset.univ.biUnion (fun i ↦ Finset.powersetCard d (S i))
    ∃ hE : E.Nonempty, ∀ A : RandomizedAlgorithm V R,
      (((d + 1 : ℕ) : ℝ) * A.successProb (uniformEdgesPMF E hE) - 1) / 2 ≤
        A.expectedCost (uniformEdgesPMF E hE) := by
  intro E
  obtain ⟨hE, _, _, _, _, hrand⟩ :=
    disjointCliques_uniform_randomized_lower_bound (R := R) S hS_card hdisj
  exact ⟨hE, hrand⟩

/-- Iterative stopping bound in Example `graphentropy:2` (`main.tex:839`): the first step where
adding the $d$-subsets of a $(d + 1)$-set $S$ makes $|E|$ reach or exceed $m$ satisfies
$m \le |E| \le m + d$. -/
theorem example_graphentropy2_iterative_bound {V : Type*} [DecidableEq V] {d m : ℕ}
    (E₀ : Finset (Finset V)) (S : Finset V) (hS : S.card = d + 1)
    (hbefore : E₀.card < m) (hafter : m ≤ (E₀ ∪ Finset.powersetCard d S).card) :
    m ≤ (E₀ ∪ Finset.powersetCard d S).card ∧
      (E₀ ∪ Finset.powersetCard d S).card ≤ m + d := by
  have hadd : (Finset.powersetCard d S).card = d + 1 := by
    rw [Finset.card_powersetCard, hS]
    have hch := Nat.choose_succ_right_eq (d + 1) d
    rw [Nat.choose_self, one_mul, show d + 1 - d = 1 by omega, mul_one] at hch
    exact hch.symm
  have hle : (E₀ ∪ Finset.powersetCard d S).card ≤ E₀.card + (d + 1) :=
    (Finset.card_union_le E₀ (Finset.powersetCard d S)).trans (by rw [hadd])
  omega

end Sec61

/-! ### Section 6.2: When $\mu$ is Not a Lower Bound (`main.tex:845-880`) -/

section Sec62

/-- Edge set $\{ \{v_1, \dots, v_i\} \mid 1 \le i \le n \}$ of Example `ex:nested`
(`main.tex:848-851`, `fig:linegraph`). -/
abbrev nestedEdges (n : ℕ) : Finset (Finset (Fin n)) :=
  nestedPrefixEdges n

/-- Definitional unfolding of `nestedEdges`. -/
lemma nestedEdges_def (n : ℕ) : nestedEdges n = nestedPrefixEdges n := by rfl

/-- Uniform prior on `nestedEdges n` (`Example ex:nested`, `main.tex:848-851`). -/
noncomputable def nestedPrior (n : ℕ) (hn : 1 ≤ n) : HypergraphPrior (Fin n) :=
  uniformEdgesPMF (nestedEdges n) (nestedPrefixEdges_nonempty hn)

/-- Definitional unfolding of `nestedPrior`. -/
lemma nestedPrior_def (n : ℕ) (hn : 1 ≤ n) :
    nestedPrior n hn = uniformEdgesPMF (nestedEdges n) (nestedPrefixEdges_nonempty hn) := by
  rfl

/-- Expected number of infected vertices under `nestedPrior n hn` equals $(n + 1)/2$
(`main.tex:860`). -/
theorem example_nested_mu (n : ℕ) (hn : 1 ≤ n) :
    expectedInfected (nestedPrior n hn) = ((n : ℝ) + 1) / 2 :=
  expectedInfections_nestedPrefixEdges hn

/-- Entropy of `nestedPrior n hn` equals $\log_2 n$ (`main.tex:860-863`). -/
theorem example_nested_entropy (n : ℕ) (hn : 1 ≤ n) :
    priorEntropy (nestedPrior n hn) = Real.logb 2 (n : ℝ) :=
  pmfEntropyBase_nestedPrefixEdges hn

/-- Binary search achieves zero error in at most $\lceil \log_2 n \rceil$ tests on `nestedPrior`
(`main.tex:860`). -/
theorem example_nested_binary_search (n : ℕ) (hn : 1 ≤ n) :
    adaptiveErrorProb (nestedPrior n hn) (binarySearchPrefixTree n hn) = 0 ∧
      adaptiveExpectedTests (nestedPrior n hn) (binarySearchPrefixTree n hn) ≤
        (Nat.clog 2 n : ℝ) :=
  ⟨hypergraphErrorProb_binarySearchPrefixTree hn,
   hypergraphExpectedCost_binarySearchPrefixTree_le hn⟩

/-! #### Example `ex:biggraph` (`main.tex:865-880`, `fig:graphnbig`) -/

/-- Community $V_i = \{ (i, k) \mid k \in \mathrm{Fin}\, n \}$ in Example `ex:biggraph`
(`main.tex:865-867`). -/
def bigGraphCommunity (n : ℕ) (i : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (·.1 = i)

/-- Definitional unfolding of `bigGraphCommunity`. -/
lemma bigGraphCommunity_def (n : ℕ) (i : Fin n) :
    bigGraphCommunity n i = Finset.univ.filter (·.1 = i) := by rfl

@[simp] lemma mem_bigGraphCommunity {n : ℕ} (i : Fin n) (p : Fin n × Fin n) :
    p ∈ bigGraphCommunity n i ↔ p.1 = i := by
  simp [bigGraphCommunity_def]

@[simp] lemma card_bigGraphCommunity (n : ℕ) (i : Fin n) :
    (bigGraphCommunity n i).card = n := by
  have hbij : (bigGraphCommunity n i).card = (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h
      exact Prod.ext (((mem_bigGraphCommunity i p₁).mp hp₁).trans
        ((mem_bigGraphCommunity i p₂).mp hp₂).symm) h
    · intro k _; exact ⟨(i, k), (mem_bigGraphCommunity i (i, k)).mpr rfl, rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Small edge $V_j \setminus \{V_{j, k}\}$ in Example `ex:biggraph`. -/
def bigGraphSmallEdge (n : ℕ) (j k : Fin n) : Finset (Fin n × Fin n) :=
  (bigGraphCommunity n j).erase (j, k)

/-- Definitional unfolding of `bigGraphSmallEdge`. -/
lemma bigGraphSmallEdge_def (n : ℕ) (j k : Fin n) :
    bigGraphSmallEdge n j k = (bigGraphCommunity n j).erase (j, k) := by rfl

@[simp] lemma card_bigGraphSmallEdge (n : ℕ) (j k : Fin n) :
    (bigGraphSmallEdge n j k).card = n - 1 := by
  rw [bigGraphSmallEdge_def,
    Finset.card_erase_of_mem ((mem_bigGraphCommunity j (j, k)).mpr rfl),
    card_bigGraphCommunity]

/-- Large edge $V \setminus V_i$ in Example `ex:biggraph`. -/
def bigGraphLargeEdge (n : ℕ) (i : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ \ bigGraphCommunity n i

/-- Definitional unfolding of `bigGraphLargeEdge`. -/
lemma bigGraphLargeEdge_def (n : ℕ) (i : Fin n) :
    bigGraphLargeEdge n i = Finset.univ \ bigGraphCommunity n i := by rfl

@[simp] lemma card_bigGraphLargeEdge (n : ℕ) (i : Fin n) :
    (bigGraphLargeEdge n i).card = n * n - n := by
  rw [bigGraphLargeEdge_def, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, card_bigGraphCommunity]

/-- Family $E_1$ of the $n^2$ small edges in Example `ex:biggraph`. -/
def bigGraphSmallEdges (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  Finset.univ.image (fun p : Fin n × Fin n ↦ bigGraphSmallEdge n p.1 p.2)

/-- Definitional unfolding of `bigGraphSmallEdges`. -/
lemma bigGraphSmallEdges_def (n : ℕ) :
    bigGraphSmallEdges n =
      Finset.univ.image (fun p : Fin n × Fin n ↦ bigGraphSmallEdge n p.1 p.2) := by rfl

/-- Family $E_2$ of the $n$ large edges in Example `ex:biggraph`. -/
def bigGraphLargeEdges (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  Finset.univ.image (fun i : Fin n ↦ bigGraphLargeEdge n i)

/-- Definitional unfolding of `bigGraphLargeEdges`. -/
lemma bigGraphLargeEdges_def (n : ℕ) :
    bigGraphLargeEdges n = Finset.univ.image (fun i : Fin n ↦ bigGraphLargeEdge n i) := by rfl

private lemma bigGraphSmallEdge_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (fun p : Fin n × Fin n ↦ bigGraphSmallEdge n p.1 p.2) := by
  intro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ hij
  dsimp only at hij
  have hne1 : (bigGraphSmallEdge n j₁ k₁).Nonempty :=
    Finset.card_pos.mp (by rw [card_bigGraphSmallEdge]; omega)
  obtain ⟨p, hp⟩ := hne1
  have hp1 : p ∈ bigGraphSmallEdge n j₁ k₁ := hp
  have hp2 : p ∈ bigGraphSmallEdge n j₂ k₂ := hij ▸ hp
  rw [bigGraphSmallEdge_def, Finset.mem_erase, mem_bigGraphCommunity] at hp1 hp2
  have hj : j₁ = j₂ := hp1.2.symm.trans hp2.2
  subst hj
  have hk : k₁ = k₂ := by
    by_contra hne
    have hmem : (j₁, k₁) ∈ bigGraphSmallEdge n j₁ k₂ := by
      rw [bigGraphSmallEdge_def, Finset.mem_erase, mem_bigGraphCommunity]
      exact ⟨fun h ↦ hne (Prod.ext_iff.mp h).2, rfl⟩
    rw [← hij, bigGraphSmallEdge_def, Finset.mem_erase] at hmem
    exact hmem.1 rfl
  exact Prod.ext rfl hk

private lemma bigGraphLargeEdge_injective (n : ℕ) :
    Function.Injective (bigGraphLargeEdge n) := by
  intro i j hij
  by_contra hne
  have hi : (i, i) ∈ bigGraphLargeEdge n j := by
    rw [bigGraphLargeEdge_def, Finset.mem_sdiff, mem_bigGraphCommunity]
    exact ⟨Finset.mem_univ _, hne⟩
  rw [← hij, bigGraphLargeEdge_def, Finset.mem_sdiff, mem_bigGraphCommunity] at hi
  exact hi.2 rfl

private lemma disjoint_bigGraphSmallEdges_bigGraphLargeEdges {n : ℕ} (hn : 2 ≤ n) :
    Disjoint (bigGraphSmallEdges n) (bigGraphLargeEdges n) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rw [bigGraphSmallEdges_def] at he1
  rw [bigGraphLargeEdges_def] at he2
  rcases Finset.mem_image.mp he1 with ⟨⟨j, k⟩, _, rfl⟩
  rcases Finset.mem_image.mp he2 with ⟨i, _, hi⟩
  have hcard := congrArg Finset.card hi
  rw [card_bigGraphSmallEdge, card_bigGraphLargeEdge] at hcard
  have hmul : n * n - n = n * (n - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
  have hge : 2 * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right (n - 1) hn
  omega

@[simp] lemma card_bigGraphSmallEdges {n : ℕ} (hn : 2 ≤ n) :
    (bigGraphSmallEdges n).card = n * n := by
  rw [bigGraphSmallEdges_def,
    Finset.card_image_of_injective Finset.univ (bigGraphSmallEdge_injective hn),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

@[simp] lemma card_bigGraphLargeEdges (n : ℕ) :
    (bigGraphLargeEdges n).card = n := by
  rw [bigGraphLargeEdges_def,
    Finset.card_image_of_injective Finset.univ (bigGraphLargeEdge_injective n),
    Finset.card_univ, Fintype.card_fin]

private noncomputable def bigGraphWeight (n : ℕ) (e : Finset (Fin n × Fin n)) : ℝ :=
  if e ∈ bigGraphSmallEdges n then 1 / (2 * (n : ℝ) ^ 2)
  else if e ∈ bigGraphLargeEdges n then 1 / (2 * (n : ℝ))
  else 0

private lemma bigGraphWeight_nonneg (n : ℕ) (e : Finset (Fin n × Fin n)) :
    0 ≤ bigGraphWeight n e := by
  unfold bigGraphWeight
  split_ifs <;> positivity

private lemma sum_bigGraphWeight_eq_one {n : ℕ} (hn : 2 ≤ n) :
    ∑ e : Finset (Fin n × Fin n), bigGraphWeight n e = 1 := by
  have hdisj := disjoint_bigGraphSmallEdges_bigGraphLargeEdges hn
  rw [← Finset.sum_subset (Finset.subset_univ (bigGraphSmallEdges n ∪ bigGraphLargeEdges n))
    fun e _ he ↦ by
      simp only [Finset.mem_union, not_or] at he
      simp [bigGraphWeight, he.1, he.2]]
  rw [Finset.sum_union hdisj]
  have h1 : ∑ e ∈ bigGraphSmallEdges n, bigGraphWeight n e = 1 / 2 := by
    have hcongr : ∑ e ∈ bigGraphSmallEdges n, bigGraphWeight n e =
        ∑ _e ∈ bigGraphSmallEdges n, 1 / (2 * (n : ℝ) ^ 2) :=
      Finset.sum_congr rfl fun e he ↦ by simp [bigGraphWeight, he]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_bigGraphSmallEdges hn]
    have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hn_pos]
  have h2 : ∑ e ∈ bigGraphLargeEdges n, bigGraphWeight n e = 1 / 2 := by
    have hcongr : ∑ e ∈ bigGraphLargeEdges n, bigGraphWeight n e =
        ∑ _e ∈ bigGraphLargeEdges n, 1 / (2 * (n : ℝ)) :=
      Finset.sum_congr rfl fun e he ↦ by
        have hnot1 : e ∉ bigGraphSmallEdges n := Finset.disjoint_right.mp hdisj he
        simp [bigGraphWeight, he, hnot1]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_bigGraphLargeEdges n]
    have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_pos]
  linarith

/-- Hypergraph prior $\mathcal{D}$ of Example `ex:biggraph` (`main.tex:865-867`) on
`Fin n × Fin n` (`2 ≤ n`), assigning mass $1/(2n^2)$ to each of the $n^2$ small edges and
$1/(2n)$ to each of the $n$ large edges. -/
noncomputable def bigGraphPrior (n : ℕ) (hn : 2 ≤ n) : HypergraphPrior (Fin n × Fin n) :=
  PMF.ofFintype (fun e ↦ ENNReal.ofReal (bigGraphWeight n e)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ bigGraphWeight_nonneg n e,
      sum_bigGraphWeight_eq_one hn, ENNReal.ofReal_one])

/-- Real-valued probability mass formula for `bigGraphPrior`. -/
@[simp] lemma bigGraphPrior_toReal (n : ℕ) (hn : 2 ≤ n) (e : Finset (Fin n × Fin n)) :
    (bigGraphPrior n hn e).toReal =
      if e ∈ bigGraphSmallEdges n then 1 / (2 * (n : ℝ) ^ 2)
      else if e ∈ bigGraphLargeEdges n then 1 / (2 * (n : ℝ))
      else 0 := by
  rw [bigGraphPrior, PMF.ofFintype_apply, ENNReal.toReal_ofReal (bigGraphWeight_nonneg n e)]
  rfl

/-- Exact support of `bigGraphPrior n hn` equals `bigGraphSmallEdges n ∪ bigGraphLargeEdges n`. -/
lemma bigGraphPrior_support (n : ℕ) (hn : 2 ≤ n) :
    (bigGraphPrior n hn).support =
      ((bigGraphSmallEdges n ∪ bigGraphLargeEdges n : Finset _) : Set (Finset (Fin n × Fin n)))
        := by
  ext e
  simp only [PMF.mem_support_iff, Finset.mem_coe, Finset.mem_union]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  constructor
  · intro hne
    by_contra hnot
    push Not at hnot
    apply hne
    have hzero : (bigGraphPrior n hn e).toReal = 0 := by
      rw [bigGraphPrior_toReal, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot.1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot.2)]
    exact ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right
      ((bigGraphPrior n hn).apply_ne_top e)
  · rintro (he | he)
    · intro h0
      have hr : (bigGraphPrior n hn e).toReal = 0 := by simp [h0]
      rw [bigGraphPrior_toReal, ite_eq_left_iff.mpr (fun h ↦ absurd he h)] at hr
      have hpos : (0 : ℝ) < 1 / (2 * (n : ℝ) ^ 2) := by positivity
      linarith
    · intro h0
      have hr : (bigGraphPrior n hn e).toReal = 0 := by simp [h0]
      have hnot1 : e ∉ bigGraphSmallEdges n :=
        Finset.disjoint_right.mp (disjoint_bigGraphSmallEdges_bigGraphLargeEdges hn) he
      rw [bigGraphPrior_toReal, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
        ite_eq_left_iff.mpr (fun h ↦ absurd he h)] at hr
      have hpos : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
      linarith

/-- Expected number of infected vertices under `bigGraphPrior n hn` is $(n^2 - 1) / 2 = \Theta(n^2)$
(`main.tex:876`). -/
theorem bigGraphPrior_expectedInfected (n : ℕ) (hn : 2 ≤ n) :
    expectedInfected (bigGraphPrior n hn) = ((n : ℝ) ^ 2 - 1) / 2 := by
  have hdisj := disjoint_bigGraphSmallEdges_bigGraphLargeEdges hn
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [eq_mu_double_counting,
    ← Finset.sum_subset (Finset.subset_univ (bigGraphSmallEdges n ∪ bigGraphLargeEdges n))
      fun e _ he ↦ by
        simp only [Finset.mem_union, not_or] at he
        simp [bigGraphPrior_toReal, he.1, he.2]]
  rw [Finset.sum_union hdisj]
  have h1 : ∑ e ∈ bigGraphSmallEdges n, (bigGraphPrior n hn e).toReal * (e.card : ℝ) =
      ((n : ℝ) - 1) / 2 := by
    have hcongr : ∑ e ∈ bigGraphSmallEdges n, (bigGraphPrior n hn e).toReal * (e.card : ℝ) =
        ∑ _e ∈ bigGraphSmallEdges n, (1 / (2 * (n : ℝ) ^ 2)) * ((n - 1 : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he' := he
      rw [bigGraphSmallEdges_def] at he'
      rcases Finset.mem_image.mp he' with ⟨⟨j, k⟩, _, rfl⟩
      simp [he]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_bigGraphSmallEdges hn,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    push_cast
    field_simp [hn_pos]
  have h2 : ∑ e ∈ bigGraphLargeEdges n, (bigGraphPrior n hn e).toReal * (e.card : ℝ) =
      ((n : ℝ) ^ 2 - (n : ℝ)) / 2 := by
    have hcongr : ∑ e ∈ bigGraphLargeEdges n, (bigGraphPrior n hn e).toReal * (e.card : ℝ) =
        ∑ _e ∈ bigGraphLargeEdges n, (1 / (2 * (n : ℝ))) * ((n * n - n : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hnot1 : e ∉ bigGraphSmallEdges n := Finset.disjoint_right.mp hdisj he
      have he' := he
      rw [bigGraphLargeEdges_def] at he'
      rcases Finset.mem_image.mp he' with ⟨i, _, rfl⟩
      simp [he, hnot1]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_bigGraphLargeEdges n,
      Nat.cast_sub (by nlinarith : n ≤ n * n)]
    push_cast
    field_simp [hn_pos]
  rw [h1, h2]
  ring

/-- Base-2 Shannon entropy of `bigGraphPrior n hn` is $1 + \frac{3}{2} \log_2 n = O(\log n)$
(`main.tex:876`). -/
theorem bigGraphPrior_entropy (n : ℕ) (hn : 2 ≤ n) :
    priorEntropy (bigGraphPrior n hn) = 1 + (3 / 2 : ℝ) * Real.logb 2 (n : ℝ) := by
  have hdisj := disjoint_bigGraphSmallEdges_bigGraphLargeEdges hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  change InformationTheory.pmfEntropyBase 2 (bigGraphPrior n hn) = _
  rw [InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat]
  rw [← Finset.sum_subset (Finset.subset_univ (bigGraphSmallEdges n ∪ bigGraphLargeEdges n))
    fun e _ he ↦ by
      simp only [Finset.mem_union, not_or] at he
      simp [bigGraphPrior_toReal, he.1, he.2]]
  rw [Finset.sum_union hdisj, add_div]
  have h1 : (∑ e ∈ bigGraphSmallEdges n,
    Real.negMulLog (bigGraphPrior n hn e).toReal) / Real.log 2 =
      (1 / 2 : ℝ) * (1 + 2 * Real.logb 2 (n : ℝ)) := by
    have hcongr : ∑ e ∈ bigGraphSmallEdges n, Real.negMulLog (bigGraphPrior n hn e).toReal =
        ∑ _e ∈ bigGraphSmallEdges n, Real.negMulLog (1 / (2 * (n : ℝ) ^ 2)) :=
      Finset.sum_congr rfl fun e he ↦ by simp [he]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_bigGraphSmallEdges hn, Real.negMulLog_def]
    dsimp only
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (pow_ne_zero 2 hn_pos.ne'),
      Real.log_pow, Real.logb]
    push_cast
    field_simp [hn_pos.ne', hlog2_pos.ne']
  have h2 : (∑ e ∈ bigGraphLargeEdges n,
    Real.negMulLog (bigGraphPrior n hn e).toReal) / Real.log 2 =
      (1 / 2 : ℝ) * (1 + Real.logb 2 (n : ℝ)) := by
    have hcongr : ∑ e ∈ bigGraphLargeEdges n, Real.negMulLog (bigGraphPrior n hn e).toReal =
        ∑ _e ∈ bigGraphLargeEdges n, Real.negMulLog (1 / (2 * (n : ℝ))) :=
      Finset.sum_congr rfl fun e he ↦ by
        have hnot1 : e ∉ bigGraphSmallEdges n := Finset.disjoint_right.mp hdisj he
        simp [he, hnot1]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_bigGraphLargeEdges n, Real.negMulLog_def]
    dsimp only
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hn_pos.ne', Real.logb]
    field_simp [hn_pos.ne', hlog2_pos.ne']
  rw [h1, h2]
  ring

/-- **Lower bound for Example `ex:biggraph`** (`main.tex:877`): every adaptive algorithm with
success probability $p_s$ requires at least $(n p_s - 1) / 2 = \Omega(n)$ expected tests on
`bigGraphPrior n hn`. -/
theorem bigGraphPrior_lower_bound (n : ℕ) (hn : 2 ≤ n)
    (T : AdaptiveAlgorithm (Fin n × Fin n)) :
    ((n : ℝ) * adaptiveSuccessProb (bigGraphPrior n hn) T - 1) / 2 ≤
      adaptiveExpectedTests (bigGraphPrior n hn) T := by
  have hdisj := disjoint_bigGraphSmallEdges_bigGraphLargeEdges hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsmall : ∀ j : Fin n,
      ((n : ℝ) * (∑ k : Fin n,
          if adaptiveEstimate T (bigGraphSmallEdge n j k) = bigGraphSmallEdge n j k then (1 : ℝ)
          else 0) - (n : ℝ)) / 2 ≤
        ∑ k : Fin n, (adaptiveTests T (bigGraphSmallEdge n j k) : ℝ) := fun j ↦ by
    let B : Fin n → Finset (Fin n × Fin n) := fun k ↦ {(j, k)}
    have hB_ne : ∀ k : Fin n, (B k).Nonempty := fun k ↦ Finset.singleton_nonempty (j, k)
    have hB_sub : ∀ k : Fin n, B k ⊆ bigGraphCommunity n j := fun k ↦
      Finset.singleton_subset_iff.mpr ((mem_bigGraphCommunity j (j, k)).mpr rfl)
    have hB_disj : ∀ k₁ k₂ : Fin n, k₁ ≠ k₂ → Disjoint (B k₁) (B k₂) := fun k₁ k₂ hne ↦
      Finset.disjoint_singleton.mpr fun heq ↦ hne (Prod.ext_iff.mp heq).2
    have hmb := missingBlock_adaptive_lower_bound (bigGraphCommunity n j) B hB_ne hB_sub hB_disj T
    rw [Fintype.card_fin] at hmb
    have h_eq : ∀ k : Fin n, bigGraphCommunity n j \ B k = bigGraphSmallEdge n j k := fun k ↦ by
      rw [bigGraphSmallEdge_def, Finset.erase_eq]
    simpa only [h_eq] using hmb
  have hsmall_sum :
      ((n : ℝ) * (∑ e ∈ bigGraphSmallEdges n,
          if adaptiveEstimate T e = e then (1 : ℝ) else 0) - ((n : ℝ) ^ 2)) / 2 ≤
        ∑ e ∈ bigGraphSmallEdges n, (adaptiveTests T e : ℝ) := by
    have hsum_j := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hsmall j
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_j
    have hsucc_eq : ∑ j : Fin n, ∑ k : Fin n,
        (if adaptiveEstimate T (bigGraphSmallEdge n j k) = bigGraphSmallEdge n j k then (1 : ℝ)
        else 0) =
        ∑ e ∈ bigGraphSmallEdges n, if adaptiveEstimate T e = e then (1 : ℝ) else 0 := by
      rw [bigGraphSmallEdges_def,
        Finset.sum_image fun _ _ _ _ h ↦ bigGraphSmallEdge_injective hn h,
        Fintype.sum_prod_type]
    have hcost_eq : ∑ j : Fin n, ∑ k : Fin n, (adaptiveTests T (bigGraphSmallEdge n j k) : ℝ) =
        ∑ e ∈ bigGraphSmallEdges n, (adaptiveTests T e : ℝ) := by
      rw [bigGraphSmallEdges_def,
        Finset.sum_image fun _ _ _ _ h ↦ bigGraphSmallEdge_injective hn h,
        Fintype.sum_prod_type]
    rw [hsucc_eq, hcost_eq] at hsum_j
    linarith
  have hlarge :
      ((n : ℝ) * (∑ e ∈ bigGraphLargeEdges n,
          if adaptiveEstimate T e = e then (1 : ℝ) else 0) - (n : ℝ)) / 2 ≤
        ∑ e ∈ bigGraphLargeEdges n, (adaptiveTests T e : ℝ) := by
    let B : Fin n → Finset (Fin n × Fin n) := fun i ↦ bigGraphCommunity n i
    have hB_ne : ∀ i : Fin n, (B i).Nonempty := fun i ↦
      Finset.card_pos.mp (by rw [card_bigGraphCommunity]; omega)
    have hB_sub : ∀ i : Fin n, B i ⊆ Finset.univ := fun _ ↦ Finset.subset_univ _
    have hB_disj : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → Disjoint (B i₁) (B i₂) := fun i₁ i₂ hne ↦ by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne (((mem_bigGraphCommunity i₁ p).mp hp1).symm.trans
        ((mem_bigGraphCommunity i₂ p).mp hp2))
    have hmb := missingBlock_adaptive_lower_bound Finset.univ B hB_ne hB_sub hB_disj T
    rw [Fintype.card_fin] at hmb
    have h_eq : ∀ i : Fin n, Finset.univ \ B i = bigGraphLargeEdge n i := fun i ↦ rfl
    have hsucc_eq : ∑ i : Fin n,
        (if adaptiveEstimate T (bigGraphLargeEdge n i) =
          bigGraphLargeEdge n i then (1 : ℝ) else 0) =
        ∑ e ∈ bigGraphLargeEdges n, if adaptiveEstimate T e = e then (1 : ℝ) else 0 := by
      rw [bigGraphLargeEdges_def,
        Finset.sum_image fun _ _ _ _ h ↦ bigGraphLargeEdge_injective n h]
    have hcost_eq : ∑ i : Fin n, (adaptiveTests T (bigGraphLargeEdge n i) : ℝ) =
        ∑ e ∈ bigGraphLargeEdges n, (adaptiveTests T e : ℝ) := by
      rw [bigGraphLargeEdges_def,
        Finset.sum_image fun _ _ _ _ h ↦ bigGraphLargeEdge_injective n h]
    simpa only [h_eq, hsucc_eq, hcost_eq] using hmb
  have h1 : (∑ e ∈ bigGraphSmallEdges n, (bigGraphPrior n hn e).toReal * (adaptiveTests T e : ℝ)) =
      (∑ e ∈ bigGraphSmallEdges n, (adaptiveTests T e : ℝ)) / (2 * (n : ℝ) ^ 2) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    simp [he, div_eq_mul_inv]; ring
  have h2 : (∑ e ∈ bigGraphLargeEdges n, (bigGraphPrior n hn e).toReal * (adaptiveTests T e : ℝ)) =
      (∑ e ∈ bigGraphLargeEdges n, (adaptiveTests T e : ℝ)) / (2 * (n : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hnot1 : e ∉ bigGraphSmallEdges n := Finset.disjoint_right.mp hdisj he
    simp [he, hnot1, div_eq_mul_inv]; ring
  have hcost_total : adaptiveExpectedTests (bigGraphPrior n hn) T =
      (∑ e ∈ bigGraphSmallEdges n, (adaptiveTests T e : ℝ)) / (2 * (n : ℝ) ^ 2) +
        (∑ e ∈ bigGraphLargeEdges n, (adaptiveTests T e : ℝ)) / (2 * (n : ℝ)) := by
    change ProbabilityTheory.hypergraphExpectedCost (bigGraphPrior n hn) T = _
    rw [hypergraphExpectedCost_def,
      ← Finset.sum_subset (Finset.subset_univ (bigGraphSmallEdges n ∪ bigGraphLargeEdges n))
        fun e _ he ↦ by
          simp only [Finset.mem_union, not_or] at he
          simp [bigGraphPrior_toReal, he.1, he.2],
      Finset.sum_union hdisj, h1, h2]
  have hsucc_total : adaptiveSuccessProb (bigGraphPrior n hn) T =
      (∑ e ∈ bigGraphSmallEdges n, if adaptiveEstimate T e = e then (1 : ℝ) else 0) /
          (2 * (n : ℝ) ^ 2) +
        (∑ e ∈ bigGraphLargeEdges n, if adaptiveEstimate T e = e then (1 : ℝ) else 0) /
          (2 * (n : ℝ)) := by
    change ProbabilityTheory.hypergraphSuccessProb (bigGraphPrior n hn) T = _
    rw [hypergraphSuccessProb_def,
      ← Finset.sum_subset (Finset.subset_univ (bigGraphSmallEdges n ∪ bigGraphLargeEdges n))
        fun e _ he ↦ by
          simp only [Finset.mem_union, not_or] at he
          simp [bigGraphPrior_toReal, he.1, he.2],
      Finset.sum_union hdisj]
    congr 1
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      split_ifs <;> simp [he]
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hnot1 : e ∉ bigGraphSmallEdges n := Finset.disjoint_right.mp hdisj he
      split_ifs <;> simp [he, hnot1]
  have hdiv1 := div_le_div_of_nonneg_right hsmall_sum (by positivity : 0 ≤ 2 * (n : ℝ) ^ 2)
  have hdiv2 := div_le_div_of_nonneg_right hlarge (by positivity : 0 ≤ 2 * (n : ℝ))
  rw [hcost_total, hsucc_total]
  have hid1 :
      (((n : ℝ) * (∑ e ∈ bigGraphSmallEdges n, if adaptiveEstimate T e = e then (1 : ℝ) else 0) -
          (n : ℝ) ^ 2) / 2) / (2 * (n : ℝ) ^ 2) =
        ((n : ℝ) * ((∑ e ∈ bigGraphSmallEdges n,
            if adaptiveEstimate T e = e then (1 : ℝ) else 0) / (2 * (n : ℝ) ^ 2)) - 1 / 2) / 2 := by
    field_simp [hn_pos.ne']
  have hid2 :
      (((n : ℝ) * (∑ e ∈ bigGraphLargeEdges n, if adaptiveEstimate T e = e then (1 : ℝ) else 0) -
          (n : ℝ)) / 2) / (2 * (n : ℝ)) =
        ((n : ℝ) * ((∑ e ∈ bigGraphLargeEdges n,
            if adaptiveEstimate T e = e then (1 : ℝ) else 0) / (2 * (n : ℝ))) - 1 / 2) / 2 := by
    field_simp [hn_pos.ne']
  linarith

private def collectPosPools {V α : Type*} [DecidableEq α] (ps : List (α × Finset V))
    (acc : Finset α) (cont : Finset α → AdaptiveAlgorithm V) : AdaptiveAlgorithm V :=
  match ps with
  | [] => cont acc
  | (a, Q) :: rest => .node Q fun b ↦
      if b then collectPosPools rest (insert a acc) cont
      else collectPosPools rest acc cont

private lemma collectPosPools_cost_le {V α : Type*} [DecidableEq V] [DecidableEq α] (B : ℕ)
    (ps : List (α × Finset V)) (acc : Finset α)
    (cont : Finset α → AdaptiveAlgorithm V)
    (hcont : ∀ s e, adaptiveTests (cont s) e ≤ B) (e : Finset V) :
    adaptiveTests (collectPosPools ps acc cont) e ≤ ps.length + B := by
  induction ps generalizing acc with
  | nil => simpa [collectPosPools] using hcont acc e
  | cons p rest ih =>
      rcases p with ⟨a, Q⟩
      dsimp only [collectPosPools]
      change ProbabilityTheory.hypergraphCost _ e ≤ _
      rw [hypergraphCost_node]
      cases groupOracle (edgeIndicator e) Q
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have h := ih acc
        change ProbabilityTheory.hypergraphCost _ e ≤ _ at h
        omega
      · simp only [↓reduceIte, List.length_cons]
        have h := ih (insert a acc)
        change ProbabilityTheory.hypergraphCost _ e ≤ _ at h
        omega

private lemma collectPosPools_eval {V α : Type*} [DecidableEq V] [DecidableEq α]
    (ps : List (α × Finset V)) (acc : Finset α)
    (cont : Finset α → AdaptiveAlgorithm V) (e : Finset V) :
    adaptiveEstimate (collectPosPools ps acc cont) e =
      adaptiveEstimate (cont (acc ∪ ((ps.toFinset.filter fun p ↦
        groupOracle (edgeIndicator e) p.2 = true).image Prod.fst))) e := by
  induction ps generalizing acc with
  | nil => simp [collectPosPools]
  | cons p rest ih =>
      rcases p with ⟨a, Q⟩
      dsimp only [collectPosPools]
      change ProbabilityTheory.hypergraphEval _ e = _
      rw [hypergraphEval_node]
      cases hb : groupOracle (edgeIndicator e) Q
      · simp only [Bool.false_eq_true, ↓reduceIte]
        change adaptiveEstimate (collectPosPools rest acc cont) e = _
        rw [ih acc]
        congr 2
        ext x
        simp only [Finset.mem_union, List.toFinset_cons, Finset.filter_insert, hb,
          Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        change adaptiveEstimate (collectPosPools rest (insert a acc) cont) e = _
        rw [ih (insert a acc)]
        congr 2
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons, Finset.filter_insert,
          hb, ↓reduceIte, Finset.image_insert]
        tauto

/-- Explicit zero-error $O(n)$-test adaptive decision tree for Example `ex:biggraph`
(`main.tex:879`). -/
def bigGraphTree (n : ℕ) (hn : 2 ≤ n) : AdaptiveAlgorithm (Fin n × Fin n) :=
  let ps1 : List (Fin n × Finset (Fin n × Fin n)) :=
    (List.finRange n).map fun i ↦ (i, {(i, ⟨0, by omega⟩)})
  let ps2 : List (Fin n × Finset (Fin n × Fin n)) :=
    (List.finRange n).map fun i ↦
      (i, {(i, ⟨0, by omega⟩), (i, ⟨1, by omega⟩)})
  let ps3 : Fin n → List ((Fin n × Fin n) × Finset (Fin n × Fin n)) := fun j ↦
    (List.finRange n).map fun k ↦ ((j, k), {(j, k)})
  collectPosPools ps1 ∅ fun pos1 ↦
    let neg1 := Finset.univ \ pos1
    if 2 ≤ neg1.card then
      collectPosPools ps2 ∅ fun pos2 ↦
        if hne : pos2.Nonempty then
          let j := pos2.min' hne
          collectPosPools (ps3 j) ∅ fun pos3 ↦ .leaf pos3
        else .leaf ∅
    else if h1 : neg1.card = 1 then
      let i₀ := neg1.min' (Finset.card_pos.mp (by omega))
      let j : Fin n := ⟨(i₀.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
      .node {(j, ⟨1, by omega⟩)} fun b ↦
        if b then .leaf (bigGraphLargeEdge n i₀)
        else .leaf {(j, ⟨0, by omega⟩)}
    else .leaf ∅

/-- Upper bound for Example `ex:biggraph` (`main.tex:879`): `bigGraphTree n hn` achieves zero
error on `bigGraphPrior n hn` using at most $3 n$ tests on every hyperedge in the support, hence
at most $3 n$ tests in expectation. -/
theorem bigGraphPrior_upper_bound (n : ℕ) (hn : 2 ≤ n) :
    adaptiveErrorProb (bigGraphPrior n hn) (bigGraphTree n hn) = 0 ∧
      (∀ e ∈ (bigGraphPrior n hn).support, adaptiveTests (bigGraphTree n hn) e ≤ 3 * n) ∧
      adaptiveExpectedTests (bigGraphPrior n hn) (bigGraphTree n hn) ≤ 3 * (n : ℝ) := by
  let ps1 : List (Fin n × Finset (Fin n × Fin n)) :=
    (List.finRange n).map fun i ↦ (i, {(i, ⟨0, by omega⟩)})
  let ps2 : List (Fin n × Finset (Fin n × Fin n)) :=
    (List.finRange n).map fun i ↦
      (i, {(i, ⟨0, by omega⟩), (i, ⟨1, by omega⟩)})
  let ps3 : Fin n → List ((Fin n × Fin n) × Finset (Fin n × Fin n)) := fun j ↦
    (List.finRange n).map fun k ↦ ((j, k), {(j, k)})
  have hlen1 : ps1.length = n := by simp [ps1]
  have hlen2 : ps2.length = n := by simp [ps2]
  have hlen3 : ∀ j, (ps3 j).length = n := fun j ↦ by simp [ps3]
  have hcost3 : ∀ j s e, adaptiveTests (collectPosPools (ps3 j) s fun p ↦ .leaf p) e ≤ n := by
    intro j s e
    exact (collectPosPools_cost_le 0 (ps3 j) s (fun p ↦ .leaf p)
      (fun _ _ ↦ by simp) e).trans (by rw [hlen3]; omega)
  have hcost2 : ∀ s e, adaptiveTests (collectPosPools ps2 s fun pos2 ↦
      if hne : pos2.Nonempty then collectPosPools (ps3 (pos2.min' hne)) ∅ .leaf
      else .leaf ∅) e ≤ 2 * n := by
    intro s e
    refine (collectPosPools_cost_le n ps2 s _ (fun pos2 e' ↦ ?_) e).trans (by rw [hlen2]; omega)
    split_ifs with hne
    · exact hcost3 (pos2.min' hne) ∅ e'
    · simp
  have hcost : ∀ e : Finset (Fin n × Fin n), adaptiveTests (bigGraphTree n hn) e ≤ 3 * n := by
    intro e
    change adaptiveTests (collectPosPools ps1 ∅ _) e ≤ 3 * n
    refine (collectPosPools_cost_le (2 * n) ps1 ∅ _ (fun pos1 e' ↦ ?_) e).trans
      (by rw [hlen1]; omega)
    dsimp only
    split_ifs with h2 h1
    · exact hcost2 ∅ e'
    · change ProbabilityTheory.hypergraphCost _ e' ≤ _
      rw [hypergraphCost_node]
      cases groupOracle (edgeIndicator e') _ <;> simp <;> omega
    · simp
  have hpos1_eq : ∀ e : Finset (Fin n × Fin n),
      (∅ ∪ ((ps1.toFinset.filter fun p ↦
        groupOracle (edgeIndicator e) p.2 = true).image Prod.fst)) =
        Finset.univ.filter fun i : Fin n ↦ (i, ⟨0, by omega⟩) ∈ e := by
    intro e; ext i
    simp only [Finset.empty_union, Finset.mem_image, Finset.mem_filter, List.mem_toFinset,
      List.mem_map, List.mem_finRange, true_and, Finset.mem_univ, ps1]
    constructor
    · rintro ⟨⟨a, Q⟩, ⟨⟨i', hi'⟩, hor⟩, ha⟩
      have h1 : i' = a := (Prod.ext_iff.mp hi').1
      have h2 : {(i', (⟨0, by omega⟩ : Fin n))} = Q := (Prod.ext_iff.mp hi').2
      dsimp only at ha hor
      rw [← h2, h1, ha] at hor
      simpa [groupOracle_singleton] using hor
    · intro hmem
      refine ⟨(i, {(i, ⟨0, by omega⟩)}), ⟨⟨i, rfl⟩, ?_⟩, rfl⟩
      simpa [groupOracle_singleton] using hmem
  have heval : ∀ e ∈ (bigGraphPrior n hn).support, adaptiveEstimate (bigGraphTree n hn) e = e := by
    intro e he
    rw [bigGraphPrior_support, Finset.mem_coe, Finset.mem_union] at he
    change adaptiveEstimate (collectPosPools ps1 ∅ _) e = e
    rw [collectPosPools_eval, hpos1_eq e]
    dsimp only
    set neg1 := Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ (i, ⟨0, by omega⟩) ∈ e)
    change adaptiveEstimate (if 2 ≤ neg1.card then _ else if h1 : neg1.card = 1 then _ else _) e = e
    rcases he with he1 | he2
    · rw [bigGraphSmallEdges_def] at he1
      rcases Finset.mem_image.mp he1 with ⟨p, _, rfl⟩
      rcases p with ⟨j₀, k₀⟩
      dsimp only at neg1 ⊢
      have hsub_er : Finset.univ.erase j₀ ⊆ neg1 := by
        intro i hi
        simp only [neg1, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
        intro hmem
        rw [bigGraphSmallEdge_def, Finset.mem_erase, mem_bigGraphCommunity] at hmem
        exact (Finset.mem_erase.mp hi).1 hmem.2
      by_cases h2 : 2 ≤ neg1.card
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        have hpos2_eq :
            (∅ ∪ ((ps2.toFinset.filter fun q ↦
              groupOracle (edgeIndicator (bigGraphSmallEdge n j₀ k₀)) q.2 = true).image Prod.fst)) =
              {j₀} := by
          ext i
          simp only [Finset.empty_union, Finset.mem_image, Finset.mem_filter, List.mem_toFinset,
            List.mem_map, List.mem_finRange, true_and, Finset.mem_singleton, ps2]
          constructor
          · rintro ⟨⟨a, Q⟩, ⟨⟨i', hi'⟩, hor⟩, ha⟩
            have h1' : i' = a := (Prod.ext_iff.mp hi').1
            have h2' : {(i', (⟨0, by omega⟩ : Fin n)), (i', (⟨1, by omega⟩ : Fin n))} = Q :=
              (Prod.ext_iff.mp hi').2
            dsimp only at ha hor
            rw [← h2', h1', ha] at hor
            obtain ⟨q, hq⟩ := (groupOracle_edgeIndicator_eq_true_iff _ _).mp hor
            rcases Finset.mem_inter.mp hq with ⟨hqe, hqQ⟩
            rw [bigGraphSmallEdge_def, Finset.mem_erase, mem_bigGraphCommunity] at hqe
            simp only [Finset.mem_insert, Finset.mem_singleton] at hqQ
            rcases hqQ with rfl | rfl <;> exact hqe.2
          · intro hij
            rw [hij]
            refine ⟨(j₀, {(j₀, ⟨0, by omega⟩), (j₀, ⟨1, by omega⟩)}), ⟨⟨j₀, rfl⟩, ?_⟩, rfl⟩
            rw [groupOracle_edgeIndicator_eq_true_iff]
            by_cases hk0 : k₀.1 = 0
            · refine ⟨(j₀, ⟨1, by omega⟩), Finset.mem_inter.mpr ⟨?_,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
              rw [bigGraphSmallEdge_def, Finset.mem_erase, mem_bigGraphCommunity]
              refine ⟨fun h ↦ ?_, rfl⟩
              have hv := congrArg Fin.val (Prod.ext_iff.mp h).2
              dsimp at hv
              omega
            · refine ⟨(j₀, ⟨0, by omega⟩), Finset.mem_inter.mpr ⟨?_, Finset.mem_insert_self _ _⟩⟩
              rw [bigGraphSmallEdge_def, Finset.mem_erase, mem_bigGraphCommunity]
              refine ⟨fun h ↦ ?_, rfl⟩
              have hv := congrArg Fin.val (Prod.ext_iff.mp h).2
              dsimp at hv
              omega
        rw [collectPosPools_eval, hpos2_eq]
        simp only [Finset.singleton_nonempty, ↓reduceDIte, Finset.min'_singleton]
        rw [collectPosPools_eval]
        change ProbabilityTheory.hypergraphEval _ _ = _
        rw [hypergraphEval_leaf]
        ext q
        simp only [Finset.empty_union, Finset.mem_image, Finset.mem_filter, List.mem_toFinset,
          List.mem_map, List.mem_finRange, true_and]
        constructor
        · rintro ⟨⟨a, Q⟩, ⟨⟨k, hk⟩, hor⟩, ha⟩
          have h1' : (j₀, k) = a := (Prod.ext_iff.mp hk).1
          have h2' : {(j₀, k)} = Q := (Prod.ext_iff.mp hk).2
          dsimp only at ha hor
          rw [← h2', h1', ha] at hor
          simpa [groupOracle_singleton] using hor
        · intro hq
          have hq1 : q.1 = j₀ := by
            rw [bigGraphSmallEdge_def, Finset.mem_erase, mem_bigGraphCommunity] at hq
            exact hq.2
          refine ⟨((j₀, q.2), {(j₀, q.2)}), ⟨⟨q.2, rfl⟩, ?_⟩, Prod.ext hq1.symm rfl⟩
          have hqp : (j₀, q.2) = q := Prod.ext hq1.symm rfl
          simpa [groupOracle_singleton, hqp] using hq
      · by_cases h1 : neg1.card = 1
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, dite_eq_left h1]
          have hn_le : n - 1 ≤ 1 := by
            have hcard := Finset.card_le_card hsub_er
            rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
              at hcard
            omega
          have hn2 : n = 2 := by omega
          have hk0 : k₀.1 ≠ 0 := by
            intro hk0
            have hj₀_mem : j₀ ∈ neg1 := by
              simp only [neg1, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]
              rw [bigGraphSmallEdge_def, Finset.mem_erase]
              exact fun h ↦ h.1 (Prod.ext rfl (Fin.ext hk0.symm))
            have hsub_all : Finset.univ ⊆ neg1 := fun i _ ↦ by
              by_cases hij : i = j₀
              · exact hij ▸ hj₀_mem
              · exact hsub_er (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
            have hcard := Finset.card_le_card hsub_all
            rw [Finset.card_univ, Fintype.card_fin] at hcard
            omega
          let i₀ := neg1.min' (Finset.card_pos.mp (by omega))
          have hi₀_mem : i₀ ∈ neg1 := Finset.min'_mem _ _
          have hi₀_ne : i₀ ≠ j₀ := by
            intro heq
            have hj_mem : j₀ ∈ neg1 := heq ▸ hi₀_mem
            simp only [neg1, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
              true_and] at hj_mem
            apply hj_mem
            rw [bigGraphSmallEdge_def, Finset.mem_erase, mem_bigGraphCommunity]
            exact ⟨fun h ↦ hk0 (congrArg Fin.val (Prod.ext_iff.mp h).2).symm, rfl⟩
          have hj_eq : (⟨(i₀.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = j₀ := by
            have hi₀2 : i₀.1 < 2 := hn2 ▸ i₀.isLt
            have hj2 : j₀.1 < 2 := hn2 ▸ j₀.isLt
            have hne_val : i₀.1 ≠ j₀.1 := fun h ↦ hi₀_ne (Fin.ext h)
            apply Fin.ext
            dsimp
            have hcases : i₀.1 = 0 ∨ i₀.1 = 1 := by omega
            rcases hcases with h0 | h1'
            · have hj1 : j₀.1 = 1 := by omega
              rw [h0, hj1, hn2]
            · have hj0 : j₀.1 = 0 := by omega
              rw [h1', hj0, hn2]
          have hk1 : k₀ = ⟨1, by omega⟩ := by
            have hk2 : k₀.1 < 2 := hn2 ▸ k₀.isLt
            exact Fin.ext (by dsimp; omega)
          have hnot_in : (⟨(i₀.1 + 1) % n, Nat.mod_lt _ (by omega)⟩, (⟨1, by omega⟩ : Fin n)) ∉
              bigGraphSmallEdge n j₀ k₀ := by
            rw [hj_eq, ← hk1, bigGraphSmallEdge_def, Finset.mem_erase]
            exact fun h ↦ h.1 rfl
          change ProbabilityTheory.hypergraphEval _ _ = _
          rw [hypergraphEval_node, (groupOracle_edgeIndicator_eq_false_iff _ _).mpr
            (Finset.disjoint_singleton_right.mpr hnot_in)]
          simp only [Bool.false_eq_true, ↓reduceIte, hypergraphEval_leaf]
          change ({(⟨(i₀.1 + 1) % n, Nat.mod_lt _ (by omega)⟩, (⟨0, by omega⟩ : Fin n))} :
            Finset (Fin n × Fin n)) = bigGraphSmallEdge n j₀ k₀
          rw [hj_eq]
          ext q
          simp only [Finset.mem_singleton, bigGraphSmallEdge_def, Finset.mem_erase,
            mem_bigGraphCommunity]
          constructor
          · rintro rfl
            exact ⟨fun h ↦ hk0 (congrArg Fin.val (Prod.ext_iff.mp h).2).symm, rfl⟩
          · rintro ⟨hpne, hp1⟩
            have hp2 : q.2.1 < 2 := hn2 ▸ q.2.isLt
            have hne2 : q.2.1 ≠ k₀.1 := fun h ↦ hpne (Prod.ext hp1 (Fin.ext h))
            have hk2 : k₀.1 < 2 := hn2 ▸ k₀.isLt
            exact Prod.ext hp1 (Fin.ext (by dsimp; omega))
        · exfalso
          have hcard := Finset.card_le_card hsub_er
          rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
            at hcard
          omega
    · rw [bigGraphLargeEdges_def] at he2
      rcases Finset.mem_image.mp he2 with ⟨i₀, _, rfl⟩
      have hnf : neg1 = {i₀} := by
        ext i
        simp only [neg1, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
          bigGraphLargeEdge_def, mem_bigGraphCommunity, not_not, Finset.mem_singleton]
      have h2 : ¬ 2 ≤ neg1.card := by rw [hnf, Finset.card_singleton]; omega
      have h1 : neg1.card = 1 := by rw [hnf, Finset.card_singleton]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, dite_eq_left h1]
      have hmin_eq : ∀ hne : neg1.Nonempty, neg1.min' hne = i₀ := by
        intro hne
        have hmem := Finset.min'_mem _ hne
        exact Finset.mem_singleton.mp ((Finset.ext_iff.mp hnf (neg1.min' hne)).mp hmem)
      change ProbabilityTheory.hypergraphEval _ _ = _
      rw [hypergraphEval_node]
      have hmem : ∀ hne : neg1.Nonempty,
          ((⟨((neg1.min' hne).1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n),
            (⟨1, by omega⟩ : Fin n)) ∈ bigGraphLargeEdge n i₀ := by
        intro hne
        rw [bigGraphLargeEdge_def, Finset.mem_sdiff, mem_bigGraphCommunity]
        refine ⟨Finset.mem_univ _, fun h ↦ ?_⟩
        have hv := congrArg Fin.val h
        dsimp at hv
        rw [hmin_eq hne] at hv
        rcases Nat.lt_or_ge (i₀.1 + 1) n with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have : i₀.1 + 1 = n := by omega
          rw [this, Nat.mod_self] at hv; omega
      rw [(groupOracle_edgeIndicator_eq_true_iff _ _).mpr
        ⟨_, Finset.mem_inter.mpr ⟨hmem _, Finset.mem_singleton_self _⟩⟩]
      simp only [↓reduceIte, hypergraphEval_leaf]
      exact congrArg (bigGraphLargeEdge n) (hmin_eq _)
  have herr : adaptiveErrorProb (bigGraphPrior n hn) (bigGraphTree n hn) = 0 := by
    rw [hypergraphErrorProb_eq_zero_iff]
    intro e he
    exact heval e ((PMF.mem_support_iff (bigGraphPrior n hn) e).mpr he)
  refine ⟨herr, fun e _ ↦ hcost e, ?_⟩
  change ProbabilityTheory.hypergraphExpectedCost (bigGraphPrior n hn) (bigGraphTree n hn) ≤ _
  rw [hypergraphExpectedCost_def]
  calc ∑ e : Finset (Fin n × Fin n),
        (bigGraphPrior n hn e).toReal * (adaptiveTests (bigGraphTree n hn) e : ℝ)
      ≤ ∑ e : Finset (Fin n × Fin n), (bigGraphPrior n hn e).toReal * (3 * (n : ℝ)) :=
        Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left
          (by exact_mod_cast hcost e) ENNReal.toReal_nonneg
    _ = 3 * (n : ℝ) := by
        rw [← Finset.sum_mul, (bigGraphPrior n hn).sum_toReal_eq_one, one_mul]

end Sec62

/-! ### Section 6.3: When $\mu$ is a Lower Bound for Zero Error (`main.tex:883-900`) -/

section Sec63

/-- **Example `ex:muopt` and Claim** (`main.tex:889-900`, full support, deterministic adaptive):
if every subset of vertices has positive probability, any zero-error adaptive algorithm requires at
least $\mu$ expected tests. -/
theorem claim_ex_muopt {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (hfull : ∀ e : Finset V, 𝒟 e ≠ 0)
    (T : AdaptiveAlgorithm V) (h0 : adaptiveErrorProb 𝒟 T = 0) :
    expectedInfected 𝒟 ≤ adaptiveExpectedTests 𝒟 T :=
  expectedInfections_le_hypergraphExpectedCost_of_full_support 𝒟 hfull T h0

/-- **Example `ex:muopt` and Claim** (`main.tex:889-900`, downward-closed support, deterministic
adaptive): whenever `𝒟.support` is closed under removing single vertices, any zero-error adaptive
algorithm requires at least $\mu$ expected tests. -/
theorem claim_ex_muopt_downward_closed {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (hdown : ∀ e ∈ 𝒟.support, ∀ v ∈ e, e.erase v ∈ 𝒟.support)
    (T : AdaptiveAlgorithm V) (h0 : adaptiveErrorProb 𝒟 T = 0) :
    expectedInfected 𝒟 ≤ adaptiveExpectedTests 𝒟 T :=
  expectedInfections_le_hypergraphExpectedCost_of_downward_closed 𝒟 hdown T h0

/-- **Example `ex:muopt` and Claim** (`main.tex:889-900`, full support, randomized adaptive). -/
theorem claim_ex_muopt_randomized {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R]
    (𝒟 : HypergraphPrior V) (hfull : ∀ e : Finset V, 𝒟 e ≠ 0)
    (A : RandomizedAlgorithm V R) (h0 : A.errorProb 𝒟 = 0) :
    expectedInfected 𝒟 ≤ A.expectedCost 𝒟 :=
  expectedInfections_le_randomized_expectedCost_of_full_support 𝒟 hfull A h0

/-- **Example `ex:muopt` and Claim** (`main.tex:889-900`, downward-closed support, randomized
adaptive). -/
theorem claim_ex_muopt_downward_closed_randomized {V R : Type*} [Fintype V] [DecidableEq V]
    [Fintype R] (𝒟 : HypergraphPrior V)
    (hdown : ∀ e ∈ 𝒟.support, ∀ v ∈ e, e.erase v ∈ 𝒟.support)
    (A : RandomizedAlgorithm V R) (h0 : A.errorProb 𝒟 = 0) :
    expectedInfected 𝒟 ≤ A.expectedCost 𝒟 :=
  expectedInfections_le_randomized_expectedCost_of_downward_closed 𝒟 hdown A h0

end Sec63

end Papers.arxiv_2412_17751
