module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hesam Nikpey, Saswati Sarkar, Shirin Saeedi
   Bidokhti, "Group Testing with General Correlation Using Hypergraphs", arXiv:2412.17751 (v1),
   https://arxiv.org/abs/2412.17751. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17751.Part2_Sec8a

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section 8 (Part A, Adaptive): Noisy Individual Testing and Theorem 8.1

Formalizes Stage-2 noisy individual testing and Theorem 8.1 (`theorem:noisyadapt`,
`main.tex:1217-1333`) of Hesam Nikpey, Saswati Sarkar, and Shirin Saeedi Bidokhti,
*"Group Testing with General Correlation Using Hypergraphs"* (`arXiv:2412.17751v1`), building on
the majority-vote repetition and noisy Bayesian posterior library in `Part2_Sec8a.lean`:

- Stage-2 noisy individual testing: `noisyIndivListTree`, `noisyIndivTree`,
  `noisyExpectedCost_noisyIndivTree`, `noisySuccessProb_noisyIndivTree_ge`.
- Noisy adaptive greedy algorithm `noisyAdaptiveGreedyTree` and finite-sample guarantees
  (`theorem_noisyadapt_finite`).
- Tail expectation bound `expectedInfected_le_tail_bound`, asymptotic Theorem 8.1
  (`theorem_noisyadapt`), the $\delta \to (1/2)^-$ Remark (`remark_noisyadapt_limit_half`,
  `remark_noisyadapt_c_tendsto_half`, `remark_noisyadapt_entropy_coeff_tendsto_atTop`,
  `remark_noisyadapt_noise_coeff_tendsto_atTop`, `remark_noisyadapt_coeff_gt_shannon`),
  and a non-vacuity witness on `fig1Prior` (`part2_sec8a_nonvacuity_witness`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_17751

open scoped BigOperators ENNReal Topology

open ProbabilityTheory InformationTheory QueryComplexity

/-! ### Part 3: Stage-2 Noisy Individual Testing and Theorem 8.1 (`theorem:noisyadapt`) -/

/-- Auxiliary Stage-2 noisy individual testing tree querying each vertex in `vs` `ℓ₂` times by
majority vote and accumulating vertices whose majority outcome is positive into `acc`. -/
def noisyIndivListTree {V : Type*} [DecidableEq V] (ℓ₂ : ℕ) :
    List V → Finset V → AdaptiveAlgorithm V
  | [], acc => .leaf acc
  | v :: vs, acc =>
      majorityVoteTree {v} ℓ₂ fun b ↦
        if b then noisyIndivListTree ℓ₂ vs (insert v acc)
        else noisyIndivListTree ℓ₂ vs acc

/-- Stage-2 noisy individual testing tree testing every vertex `v ∈ S` with `ℓ₂` repetitions. -/
noncomputable def noisyIndivTree {V : Type*} [DecidableEq V] (S : Finset V) (ℓ₂ : ℕ) :
    AdaptiveAlgorithm V :=
  noisyIndivListTree ℓ₂ S.toList ∅

lemma noisyIndivTree_def {V : Type*} [DecidableEq V] (S : Finset V) (ℓ₂ : ℕ) :
    noisyIndivTree S ℓ₂ = noisyIndivListTree ℓ₂ S.toList ∅ := by rfl

private lemma noisyExpectedCost_noisyIndivListTree {V : Type*} [DecidableEq V]
    (δ : ℝ) (e : Finset V) {ℓ₂ : ℕ} (hodd : Odd ℓ₂) :
    ∀ (vs : List V) (acc : Finset V),
      noisyExpectedCost δ e (noisyIndivListTree ℓ₂ vs acc) = (ℓ₂ : ℝ) * (vs.length : ℝ)
  | [], _ => by simp [noisyIndivListTree]
  | v :: vs, _ => by
      simp only [noisyIndivListTree, noisyExpectedCost_majorityVoteTree δ e {v} hodd,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      cases testOutcome e {v} <;>
        simp [noisyExpectedCost_noisyIndivListTree δ e hodd vs] <;> ring

/-- Exact noisy expected cost of `noisyIndivTree S ℓ₂`: equals `ℓ₂ * |S|` for every odd `ℓ₂`. -/
theorem noisyExpectedCost_noisyIndivTree {V : Type*} [DecidableEq V]
    (δ : ℝ) (e S : Finset V) {ℓ₂ : ℕ} (hodd : Odd ℓ₂) :
    noisyExpectedCost δ e (noisyIndivTree S ℓ₂) = (ℓ₂ : ℝ) * (S.card : ℝ) := by
  rw [noisyIndivTree_def, noisyExpectedCost_noisyIndivListTree δ e hodd, Finset.length_toList]

private lemma testOutcome_singleton {V : Type*} [DecidableEq V] (e : Finset V) (v : V) :
    testOutcome e {v} = decide (v ∈ e) := by
  change groupOracle (edgeIndicator e) {v} = decide (v ∈ e)
  by_cases hv : v ∈ e <;> simp [hv]

private lemma noisySuccessProb_noisyIndivListTree_ge {V : Type*} [DecidableEq V]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {ℓ₂ : ℕ} (hodd : Odd ℓ₂) (e : Finset V) :
    ∀ (vs : List V) (acc : Finset V),
      vs.Nodup → acc ⊆ e → e ⊆ acc ∪ vs.toFinset → Disjoint acc vs.toFinset →
      1 - (vs.length : ℝ) * majErrorProb δ ℓ₂ ≤
        noisySuccessProb δ e (noisyIndivListTree ℓ₂ vs acc)
  | [], acc, _, hacc, he, _ => by
      have heq : acc = e := Finset.Subset.antisymm hacc (by simpa using he)
      simp [noisyIndivListTree, heq]
  | v :: vs, acc, hnd, hacc, he, hdisj => by
      rw [List.nodup_cons] at hnd
      simp only [noisyIndivListTree, noisySuccessProb_majorityVoteTree δ e {v} hodd,
        testOutcome_singleton, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hp0 := majErrorProb_nonneg hδ0 hδ1 ℓ₂
      have hp1 := majErrorProb_le_one hδ0 hδ1 ℓ₂
      have hdisj_vs : Disjoint acc vs.toFinset := hdisj.mono_right (by intro x hx; simp [hx])
      have h3 : 0 ≤ (vs.length : ℝ) * majErrorProb δ ℓ₂ * majErrorProb δ ℓ₂ :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp0) hp0
      by_cases hv : v ∈ e
      · simp only [hv, decide_true, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        have ih := noisySuccessProb_noisyIndivListTree_ge hδ0 hδ1 hodd e vs (insert v acc)
          hnd.2 (Finset.insert_subset_iff.mpr ⟨hv, hacc⟩)
          (fun x hx ↦ by
            have hx' := he hx
            simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hx' ⊢; tauto)
          (Finset.disjoint_insert_left.mpr ⟨by simpa using hnd.1, hdisj_vs⟩)
        have hnn := noisySuccessProb_nonneg hδ0 hδ1 e (noisyIndivListTree ℓ₂ vs acc)
        have h1 := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - majErrorProb δ ℓ₂)
        have h2 := mul_nonneg hp0 hnn
        linarith
      · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        have ih := noisySuccessProb_noisyIndivListTree_ge hδ0 hδ1 hodd e vs acc hnd.2 hacc
          (fun x hx ↦ by
            have hx' := he hx
            simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hx' ⊢
            rcases hx' with h | rfl | h
            · exact Or.inl h
            · exact absurd hx hv
            · exact Or.inr h)
          hdisj_vs
        have hnn := noisySuccessProb_nonneg hδ0 hδ1 e (noisyIndivListTree ℓ₂ vs (insert v acc))
        have h1 := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - majErrorProb δ ℓ₂)
        have h2 := mul_nonneg hp0 hnn
        linarith

/-- Recovery probability lower bound for `noisyIndivTree S ℓ₂` when `e ⊆ S` and `ℓ₂` is odd. -/
theorem noisySuccessProb_noisyIndivTree_ge {V : Type*} [DecidableEq V]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) {ℓ₂ : ℕ} (hodd : Odd ℓ₂)
    {e S : Finset V} (heS : e ⊆ S) :
    1 - (S.card : ℝ) * majErrorProb δ ℓ₂ ≤ noisySuccessProb δ e (noisyIndivTree S ℓ₂) := by
  rw [noisyIndivTree_def, ← Finset.length_toList S]
  exact noisySuccessProb_noisyIndivListTree_ge hδ0 (by linarith) hodd e S.toList ∅
    (Finset.nodup_toList S) (Finset.empty_subset e)
    (by simpa [Finset.toList_toFinset] using heS) (Finset.disjoint_empty_left _)

/-- Noisy adaptive greedy algorithm of Theorem 8.1 (`main.tex:1247-1255`): performs single noisy
balanced tests in line `alg:linetest` (budget `M`), `ℓ₁`-repeated majority-vote tests in line
`alg:setnotfound` (budget `K` positive returns), and `ℓ₂`-repeated individual tests in line
`alg:finaltest`, maintaining the exact Bayesian posterior via `noisyBayesUpdate`. -/
noncomputable def noisyAdaptiveGreedyTree {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (c : ℝ) (M K ℓ₁ ℓ₂ : ℕ) : AdaptiveAlgorithm V :=
  match M, K with
  | 0, _ => .leaf ∅
  | _, 0 => .leaf ∅
  | M' + 1, K' + 1 => by
      classical
      let S := greedySplitSet 𝒟 c (activeVertices 𝒟)
      let Q := Finset.univ \ S
      exact
        if c ≤ subsetMass 𝒟 S ∧ subsetMass 𝒟 S ≤ 1 - c then
          .node Q fun b ↦
            if hb : 0 < noisyOutcomeProb 𝒟 δ Q b then
              noisyAdaptiveGreedyTree (noisyBayesUpdate 𝒟 δ hδ0 (by linarith) Q b hb)
                δ hδ0 hδ1 c M' (K' + 1) ℓ₁ ℓ₂
            else .leaf ∅
        else
          majorityVoteTree Q ℓ₁ fun b ↦
            if b then
              let δ₁ := majErrorProb δ ℓ₁
              if hb : 0 < noisyOutcomeProb 𝒟 δ₁ Q true then
                noisyAdaptiveGreedyTree
                  (noisyBayesUpdate 𝒟 δ₁ (majErrorProb_nonneg hδ0 (by linarith) ℓ₁)
                    (majErrorProb_le_one hδ0 (by linarith) ℓ₁) Q true hb)
                  δ hδ0 hδ1 c (M' + 1) K' ℓ₁ ℓ₂
              else .leaf ∅
            else
              noisyIndivTree S ℓ₂
termination_by M + K

private lemma noisyAdaptiveExpectedTests_node {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (Q : Finset V) (cont : Bool → AdaptiveAlgorithm V) :
    noisyAdaptiveExpectedTests 𝒟 δ (.node Q cont) =
      1 + bayesBranch 𝒟 δ hδ0 hδ1 Q true (fun q' ↦ noisyAdaptiveExpectedTests q' δ (cont true)) +
        bayesBranch 𝒟 δ hδ0 hδ1 Q false (fun q' ↦ noisyAdaptiveExpectedTests q' δ (cont false))
          := by
  change noisyTreeExpectedCost 𝒟 δ (.node Q cont) = _
  rw [noisyTreeExpectedCost_def]
  have hsplit : ∀ e : Finset V, (𝒟 e).toReal * noisyExpectedCost δ e (.node Q cont) =
      (𝒟 e).toReal + (𝒟 e).toReal * ((1 - δ) * noisyExpectedCost δ e (cont (testOutcome e Q)) +
        δ * noisyExpectedCost δ e (cont (!testOutcome e Q))) := fun e ↦ by
    rw [noisyExpectedCost_node]; ring
  have hfun : ∀ b : Bool,
      (fun q' : HypergraphPrior V ↦ ∑ e : Finset V,
        (q' e).toReal * noisyExpectedCost δ e (cont b)) =
        fun q' ↦ noisyAdaptiveExpectedTests q' δ (cont b) := fun b ↦
    funext fun q' ↦ (noisyTreeExpectedCost_def q' δ (cont b)).symm
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, 𝒟.sum_toReal_eq_one,
    noisy_total_expectation 𝒟 hδ0 hδ1 Q (fun b e ↦ noisyExpectedCost δ e (cont b)),
    hfun true, hfun false, add_assoc]

private lemma noisyAdaptiveExpectedTests_maj {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (Q : Finset V) {ℓ : ℕ} (hodd : Odd ℓ) (cont : Bool → AdaptiveAlgorithm V) :
    noisyAdaptiveExpectedTests 𝒟 δ (majorityVoteTree Q ℓ cont) =
      (ℓ : ℝ) +
        bayesBranch 𝒟 (majErrorProb δ ℓ) (majErrorProb_nonneg hδ0 hδ1 ℓ)
          (majErrorProb_le_one hδ0 hδ1 ℓ) Q true
          (fun q' ↦ noisyAdaptiveExpectedTests q' δ (cont true)) +
        bayesBranch 𝒟 (majErrorProb δ ℓ) (majErrorProb_nonneg hδ0 hδ1 ℓ)
          (majErrorProb_le_one hδ0 hδ1 ℓ) Q false
          (fun q' ↦ noisyAdaptiveExpectedTests q' δ (cont false)) := by
  change noisyTreeExpectedCost 𝒟 δ _ = _
  rw [noisyTreeExpectedCost_def]
  have hsplit : ∀ e : Finset V,
      (𝒟 e).toReal * noisyExpectedCost δ e (majorityVoteTree Q ℓ cont) =
      (𝒟 e).toReal * (ℓ : ℝ) + (𝒟 e).toReal *
        ((1 - majErrorProb δ ℓ) * noisyExpectedCost δ e (cont (testOutcome e Q)) +
          majErrorProb δ ℓ * noisyExpectedCost δ e (cont (!testOutcome e Q))) := fun e ↦ by
    rw [noisyExpectedCost_majorityVoteTree δ e Q hodd]; ring
  have hfun : ∀ b : Bool,
      (fun q' : HypergraphPrior V ↦ ∑ e : Finset V,
        (q' e).toReal * noisyExpectedCost δ e (cont b)) =
        fun q' ↦ noisyAdaptiveExpectedTests q' δ (cont b) := fun b ↦
    funext fun q' ↦ (noisyTreeExpectedCost_def q' δ (cont b)).symm
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, 𝒟.sum_toReal_eq_one, one_mul,
    noisy_total_expectation 𝒟 (majErrorProb_nonneg hδ0 hδ1 ℓ) (majErrorProb_le_one hδ0 hδ1 ℓ) Q
      (fun b e ↦ noisyExpectedCost δ e (cont b)),
    hfun true, hfun false, add_assoc]

private lemma noisyAdaptiveErrorProb_node {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (Q : Finset V) (cont : Bool → AdaptiveAlgorithm V) :
    noisyAdaptiveErrorProb 𝒟 δ (.node Q cont) =
      bayesBranch 𝒟 δ hδ0 hδ1 Q true (fun q' ↦ noisyAdaptiveErrorProb q' δ (cont true)) +
      bayesBranch 𝒟 δ hδ0 hδ1 Q false (fun q' ↦ noisyAdaptiveErrorProb q' δ (cont false)) := by
  have herr_eq : ∀ (q' : HypergraphPrior V) (T : AdaptiveAlgorithm V),
      ∑ e : Finset V, (q' e).toReal * (1 - noisySuccessProb δ e T) =
        noisyAdaptiveErrorProb q' δ T := fun q' T ↦ by
    change _ = noisyTreeErrorProb q' δ T
    rw [noisyTreeErrorProb_def, noisyTreeSuccessProb_def]
    conv_rhs => rw [← q'.sum_toReal_eq_one, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [← herr_eq 𝒟 (.node Q cont)]
  have hsplit : ∀ e : Finset V,
      (𝒟 e).toReal * (1 - noisySuccessProb δ e (.node Q cont)) =
      (𝒟 e).toReal * ((1 - δ) * (1 - noisySuccessProb δ e (cont (testOutcome e Q))) +
        δ * (1 - noisySuccessProb δ e (cont (!testOutcome e Q)))) := fun e ↦ by
    rw [noisySuccessProb_node]; ring
  simp_rw [hsplit]
  rw [noisy_total_expectation 𝒟 hδ0 hδ1 Q (fun b e ↦ 1 - noisySuccessProb δ e (cont b))]
  simp_rw [herr_eq]

private lemma noisyAdaptiveErrorProb_maj {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (Q : Finset V) {ℓ : ℕ} (hodd : Odd ℓ) (cont : Bool → AdaptiveAlgorithm V) :
    noisyAdaptiveErrorProb 𝒟 δ (majorityVoteTree Q ℓ cont) =
      bayesBranch 𝒟 (majErrorProb δ ℓ) (majErrorProb_nonneg hδ0 hδ1 ℓ)
        (majErrorProb_le_one hδ0 hδ1 ℓ) Q true
        (fun q' ↦ noisyAdaptiveErrorProb q' δ (cont true)) +
      ∑ e : Finset V, (𝒟 e).toReal *
        (if testOutcome e Q = false then 1 - majErrorProb δ ℓ else majErrorProb δ ℓ) *
        (1 - noisySuccessProb δ e (cont false)) := by
  have herr_eq : ∀ (q' : HypergraphPrior V) (T : AdaptiveAlgorithm V),
      ∑ e : Finset V, (q' e).toReal * (1 - noisySuccessProb δ e T) =
        noisyAdaptiveErrorProb q' δ T := fun q' T ↦ by
    change _ = noisyTreeErrorProb q' δ T
    rw [noisyTreeErrorProb_def, noisyTreeSuccessProb_def]
    conv_rhs => rw [← q'.sum_toReal_eq_one, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [← herr_eq 𝒟 (majorityVoteTree Q ℓ cont)]
  have hsplit : ∀ e : Finset V,
      (𝒟 e).toReal * (1 - noisySuccessProb δ e (majorityVoteTree Q ℓ cont)) =
      (𝒟 e).toReal * ((1 - majErrorProb δ ℓ) * (1 - noisySuccessProb δ e (cont (testOutcome e Q))) +
        majErrorProb δ ℓ * (1 - noisySuccessProb δ e (cont (!testOutcome e Q)))) := fun e ↦ by
    rw [noisySuccessProb_majorityVoteTree δ e Q hodd]; ring
  simp_rw [hsplit]
  rw [noisy_total_expectation 𝒟 (majErrorProb_nonneg hδ0 hδ1 ℓ) (majErrorProb_le_one hδ0 hδ1 ℓ) Q
    (fun b e ↦ 1 - noisySuccessProb δ e (cont b)),
    bayesBranch_sum_eq (b := false)]
  simp_rw [herr_eq]

private lemma branchB_card_bound {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {c δ₁ : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁half : δ₁ ≤ 1 / 2)
    (hnotbal :
      let S := greedySplitSet 𝒟 c (activeVertices 𝒟)
      ¬ (c ≤ subsetMass 𝒟 S ∧ subsetMass 𝒟 S ≤ 1 - c)) :
    let S := greedySplitSet 𝒟 c (activeVertices 𝒟)
    let Q := Finset.univ \ S
    (noisyOutcomeProb 𝒟 δ₁ Q false * (S.card : ℝ) ≤
      bayesBranch 𝒟 δ₁ hδ₁0 (by linarith) Q false expectedInfected / (1 - 2 * c)) ∧
    ((1 - δ₁) * (S.card : ℝ) ≤
      bayesBranch 𝒟 δ₁ hδ₁0 (by linarith) Q false expectedInfected / (1 - 2 * c)) ∧
    noisyOutcomeProb 𝒟 δ₁ Q true ≤ c + δ₁ := by
  intro S Q
  have h12c : 0 < 1 - 2 * c := by linarith
  have hspec := greedySplitSet_spec 𝒟 c (activeVertices 𝒟) (greedy_hS₀ 𝒟 hc0)
  have ⟨hS, hmin⟩ := hspec.resolve_left hnotbal
  obtain ⟨hw, _, hnode, _⟩ := stage2_weight_properties 𝒟 S hS hmin
  have hw_le : subsetMass 𝒟 S ≤ 1 := by
    rw [subsetMass_def, ← 𝒟.sum_toReal_eq_one]
    exact Finset.sum_le_sum fun e _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  have hpneg_eq := noisyOutcomeProb_compl_false 𝒟 δ₁ S
  have hppos_eq := noisyOutcomeProb_compl_true 𝒟 δ₁ S
  have hppos_le : noisyOutcomeProb 𝒟 δ₁ Q true ≤ c + δ₁ := by nlinarith
  have hpneg_le : noisyOutcomeProb 𝒟 δ₁ Q false ≤ 1 - δ₁ := by nlinarith
  have hS_le : (S.card : ℝ) * (1 - 2 * c) ≤
      ∑ e : Finset V, if e ⊆ S then (𝒟 e).toReal * (e.card : ℝ) else 0 := by
    have hsum_v : (S.card : ℝ) * (1 - 2 * c) ≤
        ∑ v ∈ S, ∑ e : Finset V, if e ⊆ S ∧ v ∈ e then (𝒟 e).toReal else 0 := by
      calc (S.card : ℝ) * (1 - 2 * c) = ∑ _v ∈ S, (1 - 2 * c) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun v hv ↦ (hnode v hv).le
    refine hsum_v.trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases heS : e ⊆ S
    · simp only [heS, true_and, ↓reduceIte]
      have hfil : ∑ v ∈ S, (if v ∈ e then (𝒟 e).toReal else 0) =
          ∑ _v ∈ e, (𝒟 e).toReal := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr heS]
      rw [hfil, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · simp [heS]
  have hmu_neg : (1 - δ₁) * (∑ e : Finset V, if e ⊆ S then (𝒟 e).toReal * (e.card : ℝ) else 0) ≤
      bayesBranch 𝒟 δ₁ hδ₁0 (by linarith) Q false expectedInfected := by
    have hrew : bayesBranch 𝒟 δ₁ hδ₁0 (by linarith) Q false expectedInfected =
        ∑ e : Finset V, (𝒟 e).toReal * (if testOutcome e Q = false then 1 - δ₁ else δ₁) *
          (e.card : ℝ) := by
      have hfun : (fun q' : HypergraphPrior V ↦ ∑ e : Finset V, (q' e).toReal * (e.card : ℝ)) =
          expectedInfected := funext fun q' ↦ (eq_mu_double_counting q').symm
      have h := bayesBranch_sum_eq 𝒟 hδ₁0 (by linarith) Q false (fun e ↦ (e.card : ℝ))
      rwa [hfun] at h
    rw [hrew, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    simp only [Q, groupOracle_compl_eq_false_iff]
    by_cases heS : e ⊆ S
    · simp only [heS, ↓reduceIte]; linarith
    · simp only [heS, ↓reduceIte, mul_zero]
      exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hδ₁0) (Nat.cast_nonneg _)
  have hbound2 : (1 - δ₁) * (S.card : ℝ) ≤
      bayesBranch 𝒟 δ₁ hδ₁0 (by linarith) Q false expectedInfected / (1 - 2 * c) := by
    rw [le_div_iff₀ h12c]
    have h1 := mul_le_mul_of_nonneg_left hS_le (by linarith : 0 ≤ 1 - δ₁)
    linarith
  exact ⟨(mul_le_mul_of_nonneg_right hpneg_le (Nat.cast_nonneg _)).trans hbound2, hbound2, hppos_le⟩

private lemma expectedInfected_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) : 0 ≤ expectedInfected 𝒟 := by
  rw [eq_mu_double_counting]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

private lemma noisyAdaptiveErrorProb_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (T : AdaptiveAlgorithm V) :
    noisyAdaptiveErrorProb 𝒟 δ T ≤ 1 := by
  change noisyTreeErrorProb 𝒟 δ T ≤ 1
  rw [noisyTreeErrorProb_def, noisyTreeSuccessProb_def]
  have hnn : 0 ≤ ∑ e : Finset V, (𝒟 e).toReal * noisySuccessProb δ e T :=
    Finset.sum_nonneg fun e _ ↦
      mul_nonneg ENNReal.toReal_nonneg (noisySuccessProb_nonneg hδ0 hδ1 e T)
  linarith

private lemma noisyAdaptiveGreedyTree_cost_aux {V : Type*} [Fintype V] [DecidableEq V]
    {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hΔ : 0 < Real.logb 2 (1 / (1 - c)) - Real.binEntropy δ / Real.log 2)
    {ℓ₁ ℓ₂ : ℕ} (hodd₁ : Odd ℓ₁) (hodd₂ : Odd ℓ₂)
    (hcδ₁ : c + majErrorProb δ ℓ₁ < 1) :
    ∀ (s M K : ℕ) (_hs : M + K = s) (𝒟 : HypergraphPrior V),
      noisyAdaptiveExpectedTests 𝒟 δ (noisyAdaptiveGreedyTree 𝒟 δ hδ0 hδ1 c M K ℓ₁ ℓ₂) ≤
        priorEntropy 𝒟 / (Real.logb 2 (1 / (1 - c)) - Real.binEntropy δ / Real.log 2) +
          (ℓ₁ : ℝ) / (1 - c - majErrorProb δ ℓ₁) +
          (ℓ₂ : ℝ) * (expectedInfected 𝒟 / (1 - 2 * c)) := by
  set Δ : ℝ := Real.logb 2 (1 / (1 - c)) - Real.binEntropy δ / Real.log 2
  set δ₁ : ℝ := majErrorProb δ ℓ₁
  have h12c : 0 < 1 - 2 * c := by linarith
  have h1cδ₁ : 0 < 1 - c - δ₁ := by linarith
  have hδ₁0 : 0 ≤ δ₁ := majErrorProb_nonneg hδ0 (by linarith) ℓ₁
  have hδ₁1 : δ₁ ≤ 1 := majErrorProb_le_one hδ0 (by linarith) ℓ₁
  have hδ₁half : δ₁ ≤ 1 / 2 := majErrorProb_le_half hδ0 hδ1.le hodd₁
  have hbase : ∀ (𝒟 : HypergraphPrior V),
      0 ≤ priorEntropy 𝒟 / Δ + (ℓ₁ : ℝ) / (1 - c - δ₁) +
        (ℓ₂ : ℝ) * (expectedInfected 𝒟 / (1 - 2 * c)) := fun 𝒟 ↦ by
    have hH := pmfEntropyBase_nonneg 2 𝒟; have hμ := expectedInfected_nonneg 𝒟; positivity
  intro s
  induction s with
  | zero =>
      intro M K hs 𝒟
      have hM : M = 0 := by omega
      subst hM
      have hz : noisyAdaptiveExpectedTests 𝒟 δ (noisyAdaptiveGreedyTree 𝒟 δ hδ0 hδ1 c 0 K ℓ₁ ℓ₂) =
        0 := by
        simp [noisyAdaptiveGreedyTree, noisyTreeExpectedCost_def]
      rw [hz]; exact hbase 𝒟
  | succ s ih =>
      intro M K hs 𝒟
      cases M with
      | zero =>
          have hz : noisyAdaptiveExpectedTests 𝒟 δ
              (noisyAdaptiveGreedyTree 𝒟 δ hδ0 hδ1 c 0 K ℓ₁ ℓ₂) = 0 := by
            simp [noisyAdaptiveGreedyTree, noisyTreeExpectedCost_def]
          rw [hz]; exact hbase 𝒟
      | succ M' =>
          cases K with
          | zero =>
              have hz : noisyAdaptiveExpectedTests 𝒟 δ
                  (noisyAdaptiveGreedyTree 𝒟 δ hδ0 hδ1 c (M' + 1) 0 ℓ₁ ℓ₂) = 0 := by
                simp [noisyAdaptiveGreedyTree, noisyTreeExpectedCost_def]
              rw [hz]; exact hbase 𝒟
          | succ K' =>
              classical
              rw [noisyAdaptiveGreedyTree]
              set S := greedySplitSet 𝒟 c (activeVertices 𝒟)
              set Q := Finset.univ \ S
              by_cases hbal : c ≤ subsetMass 𝒟 S ∧ subsetMass 𝒟 S ≤ 1 - c
              · simp only [hbal, and_self, ↓reduceIte]
                rw [noisyAdaptiveExpectedTests_node 𝒟 hδ0 (by linarith)]
                have hbr : ∀ b : Bool,
                    bayesBranch 𝒟 δ hδ0 (by linarith) Q b
                      (fun q' ↦ noisyAdaptiveExpectedTests q' δ
                        (if hb : 0 < noisyOutcomeProb 𝒟 δ Q b then
                          noisyAdaptiveGreedyTree (noisyBayesUpdate 𝒟 δ hδ0 (by linarith) Q b hb)
                            δ hδ0 hδ1 c M' (K' + 1) ℓ₁ ℓ₂
                        else .leaf ∅)) ≤
                    bayesBranch 𝒟 δ hδ0 (by linarith) Q b priorEntropy / Δ +
                      noisyOutcomeProb 𝒟 δ Q b * ((ℓ₁ : ℝ) / (1 - c - δ₁)) +
                      (ℓ₂ : ℝ) * (bayesBranch 𝒟 δ hδ0 (by linarith) Q b expectedInfected /
                        (1 - 2 * c)) := fun b ↦ by
                  have hstep :
                      bayesBranch 𝒟 δ hδ0 (by linarith) Q b
                        (fun q' ↦ noisyAdaptiveExpectedTests q' δ
                          (if hb : 0 < noisyOutcomeProb 𝒟 δ Q b then
                            noisyAdaptiveGreedyTree (noisyBayesUpdate 𝒟 δ hδ0 (by linarith) Q b hb)
                              δ hδ0 hδ1 c M' (K' + 1) ℓ₁ ℓ₂
                          else .leaf ∅)) ≤
                      bayesBranch 𝒟 δ hδ0 (by linarith) Q b
                        (fun q' ↦ priorEntropy q' / Δ + (ℓ₁ : ℝ) / (1 - c - δ₁) +
                          (ℓ₂ : ℝ) * (expectedInfected q' / (1 - 2 * c))) := by
                    simp only [bayesBranch_def]
                    split_ifs with hb
                    · exact mul_le_mul_of_nonneg_left
                        (ih M' (K' + 1) (by omega) _) hb.le
                    · exact le_rfl
                  refine hstep.trans_eq ?_
                  rw [bayesBranch_add, bayesBranch_add, bayesBranch_div_right, bayesBranch_const,
                    bayesBranch_mul_left, bayesBranch_div_right]
                have hdrop := balanced_noisy_entropy_drop_ge 𝒟 S hδ0 hδ1 hc0 hc1 hbal
                simp only [← bayesBranch_def] at hdrop
                have hmu := expectedInfected_noisyBayes_total 𝒟 hδ0 (by linarith) Q
                have hptf := noisyOutcomeProb_true_add_false 𝒟 δ Q
                have hdiv_drop : 1 + (bayesBranch 𝒟 δ hδ0 (by linarith) Q true priorEntropy +
                    bayesBranch 𝒟 δ hδ0 (by linarith) Q false priorEntropy) / Δ ≤
                    priorEntropy 𝒟 / Δ := by
                  have hdiv := div_le_div_of_nonneg_right (by linarith :
                    bayesBranch 𝒟 δ hδ0 (by linarith) Q true priorEntropy +
                    bayesBranch 𝒟 δ hδ0 (by linarith) Q false priorEntropy ≤
                    priorEntropy 𝒟 - Δ) hΔ.le
                  rw [sub_div, div_self hΔ.ne'] at hdiv; linarith
                have h1 := hbr true; have h2 := hbr false
                have hℓ₁_eq : noisyOutcomeProb 𝒟 δ Q true * ((ℓ₁ : ℝ) / (1 - c - δ₁)) +
                    noisyOutcomeProb 𝒟 δ Q false * ((ℓ₁ : ℝ) / (1 - c - δ₁)) =
                    (ℓ₁ : ℝ) / (1 - c - δ₁) := by rw [← add_mul, hptf, one_mul]
                have hmu_eq :
                    (ℓ₂ : ℝ) * (bayesBranch 𝒟 δ hδ0 (by linarith) Q true expectedInfected /
                      (1 - 2 * c)) + (ℓ₂ : ℝ) * (bayesBranch 𝒟 δ hδ0 (by linarith) Q false
                      expectedInfected / (1 - 2 * c)) =
                    (ℓ₂ : ℝ) * (expectedInfected 𝒟 / (1 - 2 * c)) := by rw [hmu]; ring
                have hH_eq : bayesBranch 𝒟 δ hδ0 (by linarith) Q true priorEntropy / Δ +
                    bayesBranch 𝒟 δ hδ0 (by linarith) Q false priorEntropy / Δ =
                    (bayesBranch 𝒟 δ hδ0 (by linarith) Q true priorEntropy +
                    bayesBranch 𝒟 δ hδ0 (by linarith) Q false priorEntropy) / Δ := by ring
                linarith
              · simp only [hbal, ↓reduceIte]
                rw [noisyAdaptiveExpectedTests_maj 𝒟 hδ0 (by linarith) Q hodd₁]
                have hpos_ih :
                    bayesBranch 𝒟 δ₁ hδ₁0 hδ₁1 Q true
                      (fun q' ↦ noisyAdaptiveExpectedTests q' δ
                        (if hb : 0 < noisyOutcomeProb 𝒟 δ₁ Q true then
                          noisyAdaptiveGreedyTree (noisyBayesUpdate 𝒟 δ₁ hδ₁0 hδ₁1 Q true hb)
                            δ hδ0 hδ1 c (M' + 1) K' ℓ₁ ℓ₂
                        else .leaf ∅)) ≤
                    bayesBranch 𝒟 δ₁ hδ₁0 hδ₁1 Q true priorEntropy / Δ +
                      noisyOutcomeProb 𝒟 δ₁ Q true * ((ℓ₁ : ℝ) / (1 - c - δ₁)) +
                      (ℓ₂ : ℝ) * (bayesBranch 𝒟 δ₁ hδ₁0 hδ₁1 Q true expectedInfected /
                        (1 - 2 * c)) := by
                  have hstep :
                      bayesBranch 𝒟 δ₁ hδ₁0 hδ₁1 Q true
                        (fun q' ↦ noisyAdaptiveExpectedTests q' δ
                          (if hb : 0 < noisyOutcomeProb 𝒟 δ₁ Q true then
                            noisyAdaptiveGreedyTree (noisyBayesUpdate 𝒟 δ₁ hδ₁0 hδ₁1 Q true hb)
                              δ hδ0 hδ1 c (M' + 1) K' ℓ₁ ℓ₂
                          else .leaf ∅)) ≤
                      bayesBranch 𝒟 δ₁ hδ₁0 hδ₁1 Q true
                        (fun q' ↦ priorEntropy q' / Δ + (ℓ₁ : ℝ) / (1 - c - δ₁) +
                          (ℓ₂ : ℝ) * (expectedInfected q' / (1 - 2 * c))) := by
                    simp only [bayesBranch_def]
                    split_ifs with ht
                    · exact mul_le_mul_of_nonneg_left (ih (M' + 1) K' (by omega) _) ht.le
                    · exact le_rfl
                  refine hstep.trans_eq ?_
                  rw [bayesBranch_add, bayesBranch_add, bayesBranch_div_right, bayesBranch_const,
                    bayesBranch_mul_left, bayesBranch_div_right]
                have hneg_eq :
                    bayesBranch 𝒟 δ₁ hδ₁0 hδ₁1 Q false
                      (fun q' ↦ noisyAdaptiveExpectedTests q' δ (noisyIndivTree S ℓ₂)) =
                    (ℓ₂ : ℝ) * (noisyOutcomeProb 𝒟 δ₁ Q false * (S.card : ℝ)) := by
                  have hconst : ∀ q' : HypergraphPrior V,
                      noisyAdaptiveExpectedTests q' δ (noisyIndivTree S ℓ₂) =
                        (ℓ₂ : ℝ) * (S.card : ℝ) := fun q' ↦ by
                    change noisyTreeExpectedCost q' δ _ = _
                    rw [noisyTreeExpectedCost_def]
                    simp_rw [noisyExpectedCost_noisyIndivTree δ _ S hodd₂]
                    rw [← Finset.sum_mul, q'.sum_toReal_eq_one, one_mul]
                  simp_rw [hconst]
                  rw [bayesBranch_const]; ring
                obtain ⟨hneg_card, _, hppos_le⟩ :=
                  branchB_card_bound 𝒟 hc0 hc1 hδ₁0 hδ₁half hbal
                have hdrop := noisyBayesUpdate_entropy_drop_nonneg 𝒟 hδ₁0 hδ₁1 Q
                simp only [← bayesBranch_def] at hdrop
                have hHneg_nn : 0 ≤ bayesBranch 𝒟 δ₁ hδ₁0 hδ₁1 Q false priorEntropy := by
                  rw [bayesBranch_def]; split_ifs with hf
                  · exact mul_nonneg hf.le (pmfEntropyBase_nonneg 2 _)
                  · exact le_rfl
                have hHpos_le : bayesBranch 𝒟 δ₁ hδ₁0 hδ₁1 Q true priorEntropy / Δ ≤
                    priorEntropy 𝒟 / Δ :=
                  div_le_div_of_nonneg_right (by linarith) hΔ.le
                have hgeom : (ℓ₁ : ℝ) + noisyOutcomeProb 𝒟 δ₁ Q true * ((ℓ₁ : ℝ) / (1 - c - δ₁)) ≤
                    (ℓ₁ : ℝ) / (1 - c - δ₁) := by
                  have hstep := mul_le_mul_of_nonneg_right hppos_le
                    (div_nonneg (Nat.cast_nonneg ℓ₁) h1cδ₁.le)
                  have heq : (ℓ₁ : ℝ) + (c + δ₁) * ((ℓ₁ : ℝ) / (1 - c - δ₁)) =
                      (ℓ₁ : ℝ) / (1 - c - δ₁) := by field_simp [h1cδ₁.ne']; ring
                  linarith
                have hneg_ℓ₂ := mul_le_mul_of_nonneg_left hneg_card (Nat.cast_nonneg ℓ₂)
                have hmu := expectedInfected_noisyBayes_total 𝒟 hδ₁0 hδ₁1 Q
                have hmu_eq :
                    (ℓ₂ : ℝ) * (bayesBranch 𝒟 δ₁ hδ₁0 hδ₁1 Q true expectedInfected / (1 - 2 * c)) +
                    (ℓ₂ : ℝ) * (bayesBranch 𝒟 δ₁ hδ₁0 hδ₁1 Q false expectedInfected / (1 - 2 * c)) =
                    (ℓ₂ : ℝ) * (expectedInfected 𝒟 / (1 - 2 * c)) := by rw [hmu]; ring
                simp only [↓reduceIte, Bool.false_eq_true] at hneg_eq ⊢
                linarith

private lemma noisyAdaptiveGreedyTree_err_aux {V : Type*} [Fintype V] [DecidableEq V]
    {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hΔ : 0 < Real.logb 2 (1 / (1 - c)) - Real.binEntropy δ / Real.log 2)
    {ℓ₁ ℓ₂ : ℕ} (hodd₁ : Odd ℓ₁) (hodd₂ : Odd ℓ₂)
    (hcδ₁ : c + majErrorProb δ ℓ₁ < 1) {r : ℝ} (hr0 : 0 ≤ r) :
    ∀ (s M K : ℕ) (_hs : M + K = s) (_hMr : (M : ℝ) * r ≤ 1) (𝒟 : HypergraphPrior V),
      noisyAdaptiveErrorProb 𝒟 δ (noisyAdaptiveGreedyTree 𝒟 δ hδ0 hδ1 c M K ℓ₁ ℓ₂) ≤
        (1 - (M : ℝ) * r) +
          (priorEntropy 𝒟 / (Real.logb 2 (1 / (1 - c)) - Real.binEntropy δ / Real.log 2)) * r +
          (c + majErrorProb δ ℓ₁) ^ K +
          majErrorProb δ ℓ₁ / (1 - c - majErrorProb δ ℓ₁) +
          (expectedInfected 𝒟 / (1 - 2 * c)) * majErrorProb δ ℓ₂ := by
  set Δ : ℝ := Real.logb 2 (1 / (1 - c)) - Real.binEntropy δ / Real.log 2
  set δ₁ : ℝ := majErrorProb δ ℓ₁
  set δ₂ : ℝ := majErrorProb δ ℓ₂
  have h12c : 0 < 1 - 2 * c := by linarith
  have h1cδ₁ : 0 < 1 - c - δ₁ := by linarith
  have hδ₁0 : 0 ≤ δ₁ := majErrorProb_nonneg hδ0 (by linarith) ℓ₁
  have hδ₁1 : δ₁ ≤ 1 := majErrorProb_le_one hδ0 (by linarith) ℓ₁
  have hδ₁half : δ₁ ≤ 1 / 2 := majErrorProb_le_half hδ0 hδ1.le hodd₁
  have hδ₂0 : 0 ≤ δ₂ := majErrorProb_nonneg hδ0 (by linarith) ℓ₂
  have hbase_nn : ∀ (𝒟 : HypergraphPrior V),
      0 ≤ (priorEntropy 𝒟 / Δ) * r ∧ 0 ≤ δ₁ / (1 - c - δ₁) ∧
      0 ≤ (expectedInfected 𝒟 / (1 - 2 * c)) * δ₂ := fun 𝒟 ↦ by
    have hH := pmfEntropyBase_nonneg 2 𝒟; have hμ := expectedInfected_nonneg 𝒟
    exact ⟨by positivity, by positivity, by positivity⟩
  intro s
  induction s with
  | zero =>
      intro M K hs _ 𝒟
      have hM : M = 0 := by omega
      subst hM
      have h1 := noisyAdaptiveErrorProb_le_one 𝒟 hδ0 (by linarith)
        (noisyAdaptiveGreedyTree 𝒟 δ hδ0 hδ1 c 0 K ℓ₁ ℓ₂)
      obtain ⟨ha, hb, hc⟩ := hbase_nn 𝒟
      have hpow : 0 ≤ (c + δ₁) ^ K := pow_nonneg (by linarith) K
      simp only [Nat.cast_zero, zero_mul, sub_zero]; linarith
  | succ s ih =>
      intro M K hs hMr 𝒟
      cases M with
      | zero =>
          have h1 := noisyAdaptiveErrorProb_le_one 𝒟 hδ0 (by linarith)
            (noisyAdaptiveGreedyTree 𝒟 δ hδ0 hδ1 c 0 K ℓ₁ ℓ₂)
          obtain ⟨ha, hb, hc⟩ := hbase_nn 𝒟
          have hpow : 0 ≤ (c + δ₁) ^ K := pow_nonneg (by linarith) K
          simp only [Nat.cast_zero, zero_mul, sub_zero]; linarith
      | succ M' =>
          cases K with
          | zero =>
              have h1 := noisyAdaptiveErrorProb_le_one 𝒟 hδ0 (by linarith)
                (noisyAdaptiveGreedyTree 𝒟 δ hδ0 hδ1 c (M' + 1) 0 ℓ₁ ℓ₂)
              obtain ⟨ha, hb, hc⟩ := hbase_nn 𝒟
              simp only [pow_zero]; linarith
          | succ K' =>
              classical
              rw [noisyAdaptiveGreedyTree]
              set S := greedySplitSet 𝒟 c (activeVertices 𝒟)
              set Q := Finset.univ \ S
              by_cases hbal : c ≤ subsetMass 𝒟 S ∧ subsetMass 𝒟 S ≤ 1 - c
              · simp only [hbal, and_self, ↓reduceIte]
                rw [noisyAdaptiveErrorProb_node 𝒟 hδ0 (by linarith)]
                have hM'r : (M' : ℝ) * r ≤ 1 := by
                  have hle : (M' : ℝ) ≤ ((M' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ M'
                  nlinarith
                have hbr : ∀ b : Bool,
                    bayesBranch 𝒟 δ hδ0 (by linarith) Q b
                      (fun q' ↦ noisyAdaptiveErrorProb q' δ
                        (if hb : 0 < noisyOutcomeProb 𝒟 δ Q b then
                          noisyAdaptiveGreedyTree (noisyBayesUpdate 𝒟 δ hδ0 (by linarith) Q b hb)
                            δ hδ0 hδ1 c M' (K' + 1) ℓ₁ ℓ₂
                        else .leaf ∅)) ≤
                    noisyOutcomeProb 𝒟 δ Q b * (1 - (M' : ℝ) * r) +
                      (bayesBranch 𝒟 δ hδ0 (by linarith) Q b priorEntropy / Δ) * r +
                      noisyOutcomeProb 𝒟 δ Q b * (c + δ₁) ^ (K' + 1) +
                      noisyOutcomeProb 𝒟 δ Q b * (δ₁ / (1 - c - δ₁)) +
                      (bayesBranch 𝒟 δ hδ0 (by linarith) Q b expectedInfected / (1 - 2 * c)) *
                        δ₂ := fun b ↦ by
                  have hstep :
                      bayesBranch 𝒟 δ hδ0 (by linarith) Q b
                        (fun q' ↦ noisyAdaptiveErrorProb q' δ
                          (if hb : 0 < noisyOutcomeProb 𝒟 δ Q b then
                            noisyAdaptiveGreedyTree (noisyBayesUpdate 𝒟 δ hδ0 (by linarith) Q b hb)
                              δ hδ0 hδ1 c M' (K' + 1) ℓ₁ ℓ₂
                          else .leaf ∅)) ≤
                      bayesBranch 𝒟 δ hδ0 (by linarith) Q b
                        (fun q' ↦ (1 - (M' : ℝ) * r) + (priorEntropy q' / Δ) * r +
                          (c + δ₁) ^ (K' + 1) + δ₁ / (1 - c - δ₁) +
                          (expectedInfected q' / (1 - 2 * c)) * δ₂) := by
                    simp only [bayesBranch_def]
                    split_ifs with hb
                    · exact mul_le_mul_of_nonneg_left (ih M' (K' + 1) (by omega) hM'r _) hb.le
                    · exact le_rfl
                  refine hstep.trans_eq ?_
                  simp_rw [mul_comm (_ / _) r, mul_comm (_ / _) δ₂]
                  rw [bayesBranch_add, bayesBranch_add, bayesBranch_add, bayesBranch_add,
                    bayesBranch_const, bayesBranch_const, bayesBranch_const,
                    bayesBranch_mul_left, bayesBranch_div_right,
                    bayesBranch_mul_left, bayesBranch_div_right]
                have hdrop := balanced_noisy_entropy_drop_ge 𝒟 S hδ0 hδ1 hc0 hc1 hbal
                simp only [← bayesBranch_def] at hdrop
                have hmu := expectedInfected_noisyBayes_total 𝒟 hδ0 (by linarith) Q
                have hptf := noisyOutcomeProb_true_add_false 𝒟 δ Q
                have hH_comb :
                    (bayesBranch 𝒟 δ hδ0 (by linarith) Q true priorEntropy / Δ) * r +
                    (bayesBranch 𝒟 δ hδ0 (by linarith) Q false priorEntropy / Δ) * r ≤
                    (priorEntropy 𝒟 / Δ) * r - r := by
                  have hdiv := div_le_div_of_nonneg_right (by linarith :
                    bayesBranch 𝒟 δ hδ0 (by linarith) Q true priorEntropy +
                    bayesBranch 𝒟 δ hδ0 (by linarith) Q false priorEntropy ≤
                    priorEntropy 𝒟 - Δ) hΔ.le
                  rw [sub_div, div_self hΔ.ne'] at hdiv
                  have hmul := mul_le_mul_of_nonneg_right hdiv hr0
                  have hlin :
                      (bayesBranch 𝒟 δ hδ0 (by linarith) Q true priorEntropy +
                        bayesBranch 𝒟 δ hδ0 (by linarith) Q false priorEntropy) / Δ * r =
                      (bayesBranch 𝒟 δ hδ0 (by linarith) Q true priorEntropy / Δ) * r +
                        (bayesBranch 𝒟 δ hδ0 (by linarith) Q false priorEntropy / Δ) * r := by ring
                  linarith only [hmul, hlin]
                have h1 := hbr true; have h2 := hbr false
                have hmu_eq :
                    (bayesBranch 𝒟 δ hδ0 (by linarith) Q true expectedInfected / (1 - 2 * c)) * δ₂ +
                    (bayesBranch 𝒟 δ hδ0 (by linarith) Q false expectedInfected / (1 -
                      2 * c)) * δ₂ =
                    (expectedInfected 𝒟 / (1 - 2 * c)) * δ₂ := by rw [hmu]; ring
                have hc_sum : ∀ x : ℝ, noisyOutcomeProb 𝒟 δ Q true * x +
                    noisyOutcomeProb 𝒟 δ Q false * x = x := fun x ↦ by rw [← add_mul, hptf, one_mul]
                push_cast
                linarith [hc_sum (1 - (M' : ℝ) * r), hc_sum ((c + δ₁) ^ (K' + 1)),
                  hc_sum (δ₁ / (1 - c - δ₁))]
              · simp only [hbal, ↓reduceIte]
                rw [noisyAdaptiveErrorProb_maj 𝒟 hδ0 (by linarith) Q hodd₁]
                have hneg_err :
                    ∑ e : Finset V, (𝒟 e).toReal *
                        (if testOutcome e Q = false then 1 - δ₁ else δ₁) *
                        (1 - noisySuccessProb δ e (noisyIndivTree S ℓ₂)) ≤
                      δ₁ + (1 - δ₁) * (S.card : ℝ) * δ₂ := by
                  calc
                    ∑ e : Finset V, (𝒟 e).toReal *
                        (if testOutcome e Q = false then 1 - δ₁ else δ₁) *
                        (1 - noisySuccessProb δ e (noisyIndivTree S ℓ₂))
                        ≤ ∑ e : Finset V, (𝒟 e).toReal * (δ₁ + (1 - δ₁) * (S.card : ℝ) * δ₂) := by
                          refine Finset.sum_le_sum fun e _ ↦ ?_
                          simp only [Q, groupOracle_compl_eq_false_iff]
                          by_cases heS : e ⊆ S
                          · simp only [heS, ↓reduceIte]
                            have hsucc := noisySuccessProb_noisyIndivTree_ge hδ0 hδ1 hodd₂ heS
                            have h1 : (1 - δ₁) * (1 - noisySuccessProb δ e (noisyIndivTree S ℓ₂)) ≤
                                (1 - δ₁) * ((S.card : ℝ) * δ₂) :=
                              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
                            have h2 := mul_le_mul_of_nonneg_left (by linarith :
                              (1 - δ₁) * (1 - noisySuccessProb δ e (noisyIndivTree S ℓ₂)) ≤
                                δ₁ + (1 - δ₁) * (S.card : ℝ) * δ₂)
                              (ENNReal.toReal_nonneg (a := 𝒟 e))
                            linarith
                          · simp only [heS, ↓reduceIte]
                            have hnn :=
                              noisySuccessProb_nonneg hδ0 (by linarith) e (noisyIndivTree S ℓ₂)
                            have h1 : δ₁ * (1 - noisySuccessProb δ e (noisyIndivTree S ℓ₂)) ≤
                              δ₁ := by
                              nlinarith
                            have h2 : 0 ≤ (1 - δ₁) * (S.card : ℝ) * δ₂ := by positivity
                            have h3 := mul_le_mul_of_nonneg_left (by linarith :
                              δ₁ * (1 - noisySuccessProb δ e (noisyIndivTree S ℓ₂)) ≤
                                δ₁ + (1 - δ₁) * (S.card : ℝ) * δ₂)
                              (ENNReal.toReal_nonneg (a := 𝒟 e))
                            linarith
                    _ = δ₁ + (1 - δ₁) * (S.card : ℝ) * δ₂ := by
                          rw [← Finset.sum_mul, 𝒟.sum_toReal_eq_one, one_mul]
                have hpos_ih :
                    bayesBranch 𝒟 δ₁ hδ₁0 hδ₁1 Q true
                      (fun q' ↦ noisyAdaptiveErrorProb q' δ
                        (if hb : 0 < noisyOutcomeProb 𝒟 δ₁ Q true then
                          noisyAdaptiveGreedyTree (noisyBayesUpdate 𝒟 δ₁ hδ₁0 hδ₁1 Q true hb)
                            δ hδ0 hδ1 c (M' + 1) K' ℓ₁ ℓ₂
                        else .leaf ∅)) ≤
                    noisyOutcomeProb 𝒟 δ₁ Q true * (1 - ((M' + 1 : ℕ) : ℝ) * r) +
                      (bayesBranch 𝒟 δ₁ hδ₁0 hδ₁1 Q true priorEntropy / Δ) * r +
                      noisyOutcomeProb 𝒟 δ₁ Q true * (c + δ₁) ^ K' +
                      noisyOutcomeProb 𝒟 δ₁ Q true * (δ₁ / (1 - c - δ₁)) +
                      (bayesBranch 𝒟 δ₁ hδ₁0 hδ₁1 Q true expectedInfected / (1 - 2 * c)) *
                        δ₂ := by
                  have hstep :
                      bayesBranch 𝒟 δ₁ hδ₁0 hδ₁1 Q true
                        (fun q' ↦ noisyAdaptiveErrorProb q' δ
                          (if hb : 0 < noisyOutcomeProb 𝒟 δ₁ Q true then
                            noisyAdaptiveGreedyTree (noisyBayesUpdate 𝒟 δ₁ hδ₁0 hδ₁1 Q true hb)
                              δ hδ0 hδ1 c (M' + 1) K' ℓ₁ ℓ₂
                          else .leaf ∅)) ≤
                      bayesBranch 𝒟 δ₁ hδ₁0 hδ₁1 Q true
                        (fun q' ↦ (1 - ((M' + 1 : ℕ) : ℝ) * r) + (priorEntropy q' / Δ) * r +
                          (c + δ₁) ^ K' + δ₁ / (1 - c - δ₁) +
                          (expectedInfected q' / (1 - 2 * c)) * δ₂) := by
                    simp only [bayesBranch_def]
                    split_ifs with ht
                    · exact mul_le_mul_of_nonneg_left (ih (M' + 1) K' (by omega) hMr _) ht.le
                    · exact le_rfl
                  refine hstep.trans_eq ?_
                  simp_rw [mul_comm (_ / _) r, mul_comm (_ / _) δ₂]
                  rw [bayesBranch_add, bayesBranch_add, bayesBranch_add, bayesBranch_add,
                    bayesBranch_const, bayesBranch_const, bayesBranch_const,
                    bayesBranch_mul_left, bayesBranch_div_right,
                    bayesBranch_mul_left, bayesBranch_div_right]
                obtain ⟨_, hneg_card2, hppos_le⟩ :=
                  branchB_card_bound 𝒟 hc0 hc1 hδ₁0 hδ₁half hbal
                have ht1 : noisyOutcomeProb 𝒟 δ₁ Q true * (1 - ((M' + 1 : ℕ) : ℝ) * r) ≤
                    1 - ((M' + 1 : ℕ) : ℝ) * r := by
                  nlinarith [noisyOutcomeProb_le_one 𝒟 hδ₁0 hδ₁1 Q true]
                have hdrop := noisyBayesUpdate_entropy_drop_nonneg 𝒟 hδ₁0 hδ₁1 Q
                simp only [← bayesBranch_def] at hdrop
                have hHneg_nn : 0 ≤ bayesBranch 𝒟 δ₁ hδ₁0 hδ₁1 Q false priorEntropy := by
                  rw [bayesBranch_def]; split_ifs with hf
                  · exact mul_nonneg hf.le (pmfEntropyBase_nonneg 2 _)
                  · exact le_rfl
                have ht2 : (bayesBranch 𝒟 δ₁ hδ₁0 hδ₁1 Q true priorEntropy / Δ) * r ≤
                    (priorEntropy 𝒟 / Δ) * r :=
                  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hΔ.le) hr0
                have ht3 : noisyOutcomeProb 𝒟 δ₁ Q true * (c + δ₁) ^ K' ≤ (c + δ₁) ^ (K' + 1) := by
                  rw [pow_succ']
                  exact mul_le_mul_of_nonneg_right hppos_le (pow_nonneg (by linarith) K')
                have ht4 : noisyOutcomeProb 𝒟 δ₁ Q true * (δ₁ / (1 - c - δ₁)) + δ₁ ≤
                    δ₁ / (1 - c - δ₁) := by
                  have hstep := mul_le_mul_of_nonneg_right hppos_le (div_nonneg hδ₁0 h1cδ₁.le)
                  have heq : (c + δ₁) * (δ₁ / (1 - c - δ₁)) + δ₁ = δ₁ / (1 - c - δ₁) := by
                    field_simp [h1cδ₁.ne']; ring
                  linarith
                have hmu := expectedInfected_noisyBayes_total 𝒟 hδ₁0 hδ₁1 Q
                have ht5_neg := mul_le_mul_of_nonneg_right hneg_card2 hδ₂0
                have hsum_mu :
                    (bayesBranch 𝒟 δ₁ hδ₁0 hδ₁1 Q true expectedInfected / (1 - 2 * c)) * δ₂ +
                    (bayesBranch 𝒟 δ₁ hδ₁0 hδ₁1 Q false expectedInfected / (1 - 2 * c)) * δ₂ =
                    (expectedInfected 𝒟 / (1 - 2 * c)) * δ₂ := by rw [hmu]; ring
                simp only [↓reduceIte, Bool.false_eq_true] at hneg_err ⊢
                linarith

private lemma pos_of_one_sub_rpow_lt {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (hc_lo : 1 - (1 - δ) ^ (1 - δ) * δ ^ δ < c) (hc_hi : c < 1 / 2) : 0 < c := by
  have hΔ := (one_sub_rpow_lt_iff_logb_sub_binEntropy_pos hδ0 hδ1 hc_hi).mp hc_lo
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hbin_nn : 0 ≤ Real.binEntropy δ / Real.log 2 :=
    div_nonneg (Real.binEntropy_nonneg hδ0 (by linarith)) hlog2.le
  have hlogb_pos : 0 < Real.logb 2 (1 / (1 - c)) := by linarith
  rw [Real.logb, div_pos_iff_of_pos_right hlog2] at hlogb_pos
  have h1c : 0 < 1 - c := by linarith
  have hgt1 : 1 < 1 / (1 - c) := by
    by_contra hle; push Not at hle; linarith [Real.log_nonpos (by positivity) hle]
  rw [lt_div_iff₀ h1c] at hgt1; linarith

/-- Finite-sample Theorem 8.1 (`theorem:noisyadapt`, `main.tex:1225-1333`): exact finite-sample
expected-test and error-probability guarantees for `noisyAdaptiveGreedyTree`. -/
theorem theorem_noisyadapt_finite {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (hc_lo : 1 - (1 - δ) ^ (1 - δ) * δ ^ δ < c) (hc_hi : c < 1 / 2)
    {M K ℓ₁ ℓ₂ : ℕ} (hM : 0 < M) (hodd₁ : Odd ℓ₁) (hodd₂ : Odd ℓ₂)
    (hcδ₁ : c + majErrorProb δ ℓ₁ < 1) :
    let Δ := Real.logb 2 (1 / (1 - c)) - Real.binEntropy δ / Real.log 2
    let δ₁ := majErrorProb δ ℓ₁
    let δ₂ := majErrorProb δ ℓ₂
    let T := noisyAdaptiveGreedyTree 𝒟 δ hδ0 hδ1 c M K ℓ₁ ℓ₂
    0 < Δ ∧
    noisyAdaptiveExpectedTests 𝒟 δ T ≤
      priorEntropy 𝒟 / Δ + (ℓ₁ : ℝ) / (1 - c - δ₁) +
        (ℓ₂ : ℝ) * (expectedInfected 𝒟 / (1 - 2 * c)) ∧
    noisyAdaptiveErrorProb 𝒟 δ T ≤
      (priorEntropy 𝒟 / Δ) / (M : ℝ) + (c + δ₁) ^ K + δ₁ / (1 - c - δ₁) +
        (expectedInfected 𝒟 / (1 - 2 * c)) * δ₂ := by
  intro Δ δ₁ δ₂ T
  have hΔ : 0 < Δ :=
    (one_sub_rpow_lt_iff_logb_sub_binEntropy_pos hδ0 hδ1 hc_hi).mp hc_lo
  have hc0 : 0 < c := pos_of_one_sub_rpow_lt hδ0 hδ1 hc_lo hc_hi
  refine ⟨hΔ,
    noisyAdaptiveGreedyTree_cost_aux hδ0 hδ1 hc0 hc_hi hΔ hodd₁ hodd₂ hcδ₁ (M + K) M K rfl 𝒟, ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have herr := noisyAdaptiveGreedyTree_err_aux hδ0 hδ1 hc0 hc_hi hΔ hodd₁ hodd₂ hcδ₁
    (r := 1 / (M : ℝ)) (by positivity) (M + K) M K rfl
    (by rw [mul_one_div, div_self hMpos.ne']) 𝒟
  have hcancel : 1 - (M : ℝ) * (1 / (M : ℝ)) = 0 := by
    rw [mul_one_div, div_self hMpos.ne', sub_self]
  rw [hcancel, zero_add, mul_one_div] at herr
  exact herr

/-- Tail expectation bound: $\mu = \mathbb{E}[|e^*|] \le u + |V| \cdot \Pr(|e^*| > u)$ for `u ≥ 0`.
-/
theorem expectedInfected_le_tail_bound {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {u : ℝ} (hu : 0 ≤ u) :
    expectedInfected 𝒟 ≤ u + (Fintype.card V : ℝ) *
      ∑ e : Finset V, if u < (e.card : ℝ) then (𝒟 e).toReal else 0 := by
  rw [eq_mu_double_counting]
  have hrhs : u + (Fintype.card V : ℝ) *
        (∑ e : Finset V, if u < (e.card : ℝ) then (𝒟 e).toReal else 0) =
      ∑ e : Finset V, ((𝒟 e).toReal * u +
        (Fintype.card V : ℝ) * if u < (e.card : ℝ) then (𝒟 e).toReal else 0) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, 𝒟.sum_toReal_eq_one, one_mul, ← Finset.mul_sum]
  rw [hrhs]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases hgt : u < (e.card : ℝ)
  · simp only [hgt, ↓reduceIte]
    have hcard : (e.card : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ e)
    nlinarith [ENNReal.toReal_nonneg (a := 𝒟 e), hu]
  · simp only [hgt, ↓reduceIte, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt hgt) ENNReal.toReal_nonneg

private lemma priorEntropy_le_card {V : Type*} [Fintype V] (𝒟 : HypergraphPrior V) :
    priorEntropy 𝒟 ≤ (Fintype.card V : ℝ) := by
  have hkraft : ∑ _e : Finset V, (1 / (2 : ℝ)) ^ Fintype.card V ≤ 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
  refine (pmfEntropyBase_le_expectedCodeLength (D := 2) le_rfl 𝒟 hkraft).trans_eq ?_
  rw [expectedCodeLength_def, ← Finset.sum_mul, 𝒟.sum_toReal_eq_one, one_mul]

/-- Theorem 8.1 (`theorem:noisyadapt`, `main.tex:1225-1227`): asymptotic noisy adaptive group
testing guarantee under symmetric flip probability $\delta \in [0, 1/2)$ and threshold
$1 - (1 - \delta)^{1-\delta} \delta^\delta < c < 1/2$, with overhead constants `C₁, C₂, C₃`
independent of both $\delta$ and $c$. -/
theorem theorem_noisyadapt
    {V : ℕ → Type*} [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (𝒟 : ∀ m, HypergraphPrior (V m)) (u g : ℕ → ℝ) {C₀ : ℝ}
    (hn : Filter.Tendsto (fun m ↦ (Fintype.card (V m) : ℝ)) Filter.atTop Filter.atTop)
    (hu : ∀ᶠ m in Filter.atTop, 1 ≤ u m)
    (htail : ∀ᶠ m in Filter.atTop,
      (∑ e : Finset (V m), if u m < (e.card : ℝ) then (𝒟 m e).toReal else 0) ≤
        C₀ / (Fintype.card (V m) : ℝ))
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop) :
    ∃ C₁ C₂ C₃ : ℝ,
      0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ {δ c : ℝ}, 0 ≤ δ → δ < 1 / 2 →
        1 - (1 - δ) ^ (1 - δ) * δ ^ δ < c → c < 1 / 2 →
        let Δ := Real.logb 2 (1 / (1 - c)) - Real.binEntropy δ / Real.log 2
        ∃ T : ∀ m, AdaptiveAlgorithm (V m),
          ∀ᶠ m in Filter.atTop,
            noisyAdaptiveExpectedTests (𝒟 m) δ (T m) ≤
              priorEntropy (𝒟 m) / Δ +
                C₁ * (Real.log (g m * u m) / (1 - 2 * δ) ^ 2) * (u m / (1 - 2 * c)) +
                C₂ * (Real.log (Fintype.card (V m) : ℝ)) ^ 2 / (1 - 2 * δ) ^ 2 ∧
            noisyAdaptiveErrorProb (𝒟 m) δ (T m) ≤
              C₃ / min (Fintype.card (V m) : ℝ) (g m) := by
  set A : ℝ := 1 + max C₀ 0
  have hA_pos : 0 < A := by linarith [le_max_right C₀ 0]
  refine ⟨10 * A, 20, 6 + A, by positivity, by positivity, by positivity, ?_⟩
  intro δ c hδ0 hδ1 hc_lo hc_hi Δ
  have hΔ := (one_sub_rpow_lt_iff_logb_sub_binEntropy_pos hδ0 hδ1 hc_hi).mp hc_lo
  have hc0 := pos_of_one_sub_rpow_lt hδ0 hδ1 hc_lo hc_hi
  set γ : ℝ := (1 - 2 * δ) ^ 2
  have hγ_pos : 0 < γ := sq_pos_of_pos (by linarith)
  have hγ_le1 : γ ≤ 1 := by nlinarith
  have h12c : 0 < 1 - 2 * c := by linarith
  have h1c : 0 < 1 - c := by linarith
  let M : ℕ → ℕ := fun m ↦ Nat.ceil ((Fintype.card (V m) : ℝ) ^ 2 / Δ) + 1
  let K : ℕ → ℕ := fun m ↦ Nat.ceil (2 * Real.log (Fintype.card (V m) : ℝ) / (1 - c))
  let ℓ₁ : ℕ → ℕ := fun m ↦ 2 * Nat.ceil (Real.log (Fintype.card (V m) : ℝ) / γ) + 1
  let ℓ₂ : ℕ → ℕ := fun m ↦ 2 * Nat.ceil (Real.log (g m * u m / (1 - 2 * c)) / γ) + 1
  refine ⟨fun m ↦ noisyAdaptiveGreedyTree (𝒟 m) δ hδ0 hδ1 c (M m) (K m) (ℓ₁ m) (ℓ₂ m), ?_⟩
  filter_upwards [hn.eventually_ge_atTop (max (Real.exp 1) (max 3 (2 / (1 - c)))),
    hg.eventually_ge_atTop (max 2 (max (1 / (1 - 2 * c)) (Real.exp (1 / 2)))),
    hu, htail]
    with m hnm hgm hum htailm
  set n : ℝ := (Fintype.card (V m) : ℝ)
  have hne : Real.exp 1 ≤ n := (le_max_left _ _).trans hnm
  have hn3 : 3 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hnm
  have hn_pos : 0 < n := by linarith
  have hn_c : 2 / (1 - c) ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hnm
  have hgm2 : 2 ≤ g m := (le_max_left _ _).trans hgm
  have hgm_c : 1 / (1 - 2 * c) ≤ g m := ((le_max_left _ _).trans (le_max_right _ _)).trans hgm
  have hgme : Real.exp (1 / 2) ≤ g m := ((le_max_right _ _).trans (le_max_right _ _)).trans hgm
  have hlogn_ge1 : 1 ≤ Real.log n := by
    have := Real.log_le_log (Real.exp_pos 1) hne
    rwa [Real.log_exp] at this
  have hodd₁ : Odd (ℓ₁ m) := ⟨Nat.ceil (Real.log n / γ), rfl⟩
  have hodd₂ : Odd (ℓ₂ m) := ⟨Nat.ceil (Real.log (g m * u m / (1 - 2 * c)) / γ), rfl⟩
  have hδ₁_le : majErrorProb δ (ℓ₁ m) ≤ 1 / n := majErrorProb_ceil_le hδ0 hδ1 hn_pos
  have h1n_le : 1 / n ≤ (1 - c) / 2 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith [(div_le_iff₀ h1c).mp hn_c]
  have hcδ₁ : c + majErrorProb δ (ℓ₁ m) < 1 := by linarith
  have h1cδ₁_ge : 1 / 4 ≤ 1 - c - majErrorProb δ (ℓ₁ m) := by linarith
  have hfin := theorem_noisyadapt_finite (𝒟 m) hδ0 hδ1 hc_lo hc_hi
    (M := M m) (K := K m) (Nat.succ_pos _) hodd₁ hodd₂ hcδ₁
  have hgu_ge2 : 2 ≤ g m * u m := by nlinarith
  have hgu_pos : 0 < g m * u m := by linarith
  have hguc_pos : 0 < g m * u m / (1 - 2 * c) := div_pos hgu_pos h12c
  have hguc_ge1 : 1 ≤ g m * u m / (1 - 2 * c) := by
    rw [le_div_iff₀ h12c]; linarith
  have hloggu_ge : 1 / 2 ≤ Real.log (g m * u m) := by
    have hge : Real.exp (1 / 2) ≤ g m * u m := by
      have := mul_le_mul_of_nonneg_left hum (Real.exp_pos (1 / 2)).le
      have := mul_le_mul_of_nonneg_right hgme (by linarith : 0 ≤ u m)
      linarith
    have := Real.log_le_log (Real.exp_pos (1 / 2)) hge
    rwa [Real.log_exp] at this
  have hlogguc_le : Real.log (g m * u m / (1 - 2 * c)) ≤ 2 * Real.log (g m * u m) := by
    have hinv_le : 1 / (1 - 2 * c) ≤ g m * u m := by nlinarith [hgm_c, hum]
    have hsq : g m * u m / (1 - 2 * c) ≤ (g m * u m) ^ 2 := by
      rw [div_eq_mul_one_div, sq]
      exact mul_le_mul_of_nonneg_left hinv_le hgu_pos.le
    calc Real.log (g m * u m / (1 - 2 * c))
        ≤ Real.log ((g m * u m) ^ 2) := Real.log_le_log hguc_pos hsq
      _ = 2 * Real.log (g m * u m) := by rw [Real.log_pow]; norm_num
  have hδ₂_le : majErrorProb δ (ℓ₂ m) ≤ 1 / (g m * u m / (1 - 2 * c)) :=
    majErrorProb_ceil_le hδ0 hδ1 hguc_pos
  have hℓ₂_le : (ℓ₂ m : ℝ) ≤ 10 * (Real.log (g m * u m) / γ) := by
    have hceil := Nat.ceil_lt_add_one
      (div_nonneg (Real.log_nonneg hguc_ge1) hγ_pos.le :
        0 ≤ Real.log (g m * u m / (1 - 2 * c)) / γ)
    have h4 : 2 * (Real.log (g m * u m / (1 - 2 * c)) / γ) ≤ 4 * (Real.log (g m * u m) / γ) := by
      have hdiv := div_le_div_of_nonneg_right hlogguc_le hγ_pos.le
      have hmul : 2 * Real.log (g m * u m) / γ = 2 * (Real.log (g m * u m) / γ) := by ring
      linarith only [hdiv, hmul]
    have h3 : (3 : ℝ) ≤ 6 * (Real.log (g m * u m) / γ) := by
      rw [← mul_div_assoc, le_div_iff₀ hγ_pos]; nlinarith only [hloggu_ge, hγ_le1]
    dsimp only [ℓ₂]; push_cast; linarith only [hceil, h4, h3]
  have hℓ₁_le : (ℓ₁ m : ℝ) ≤ 5 * (Real.log n) ^ 2 / γ := by
    have hceil := Nat.ceil_lt_add_one
      (div_nonneg (by linarith only [hlogn_ge1]) hγ_pos.le : 0 ≤ Real.log n / γ)
    have h3 : (3 : ℝ) ≤ 3 * (Real.log n) ^ 2 / γ := by
      rw [le_div_iff₀ hγ_pos]; nlinarith only [hlogn_ge1, hγ_le1]
    have h2 : 2 * (Real.log n / γ) ≤ 2 * (Real.log n) ^ 2 / γ := by
      have hsq : 2 * Real.log n ≤ 2 * (Real.log n) ^ 2 := by nlinarith only [hlogn_ge1]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hsq hγ_pos.le
    have hadd : 2 * (Real.log n) ^ 2 / γ + 3 * (Real.log n) ^ 2 / γ = 5 * (Real.log n) ^ 2 / γ := by
      ring
    dsimp only [ℓ₁]
    change ((2 * Nat.ceil (Real.log n / γ) + 1 : ℕ) : ℝ) ≤ 5 * (Real.log n) ^ 2 / γ
    push_cast; linarith only [hceil, h3, h2, hadd]
  have hμ_le : expectedInfected (𝒟 m) ≤ A * u m := by
    have htb := expectedInfected_le_tail_bound (𝒟 m) (by linarith only [hum] : 0 ≤ u m)
    have hnt : n * (∑ e : Finset (V m), if u m < (e.card : ℝ) then (𝒟 m e).toReal else 0) ≤
      C₀ := by
      have hmul := mul_le_mul_of_nonneg_left htailm hn_pos.le
      rwa [mul_div_cancel₀ C₀ hn_pos.ne'] at hmul
    dsimp only [A]; nlinarith only [htb, hnt, le_max_left C₀ 0, le_max_right C₀ 0, hum]
  have hcost₁ : (ℓ₁ m : ℝ) / (1 - c - majErrorProb δ (ℓ₁ m)) ≤ 20 * (Real.log n) ^ 2 / γ := by
    calc _ ≤ (5 * (Real.log n) ^ 2 / γ) / (1 / 4) :=
            div_le_div₀ (by positivity) hℓ₁_le (by norm_num) h1cδ₁_ge
      _ = 20 * (Real.log n) ^ 2 / γ := by ring
  have hcost₂ : (ℓ₂ m : ℝ) * (expectedInfected (𝒟 m) / (1 - 2 * c)) ≤
      10 * A * (Real.log (g m * u m) / γ) * (u m / (1 - 2 * c)) := by
    calc _ ≤ (10 * (Real.log (g m * u m) / γ)) * (A * u m / (1 - 2 * c)) :=
            mul_le_mul hℓ₂_le (div_le_div_of_nonneg_right hμ_le h12c.le)
              (div_nonneg (expectedInfected_nonneg _) h12c.le) (by positivity)
      _ = 10 * A * (Real.log (g m * u m) / γ) * (u m / (1 - 2 * c)) := by ring
  have herr_M : (priorEntropy (𝒟 m) / Δ) / (M m : ℝ) ≤ 1 / n := by
    have hM_ge : n ^ 2 / Δ ≤ (M m : ℝ) := by
      have hceil := Nat.le_ceil (n ^ 2 / Δ)
      dsimp only [M]
      change n ^ 2 / Δ ≤ ((Nat.ceil (n ^ 2 / Δ) + 1 : ℕ) : ℝ)
      push_cast; linarith only [hceil]
    calc _ ≤ (n / Δ) / (n ^ 2 / Δ) :=
            div_le_div₀ (by positivity) (div_le_div_of_nonneg_right (priorEntropy_le_card _) hΔ.le)
              (by positivity) hM_ge
      _ = 1 / n := by
            rw [div_div_div_cancel_right₀ hΔ.ne', sq, div_mul_eq_div_div, div_self hn_pos.ne']
  have herr_K : (c + majErrorProb δ (ℓ₁ m)) ^ K m ≤ 1 / n := by
    have hbase_le : c + majErrorProb δ (ℓ₁ m) ≤ Real.exp (-(1 - c) / 2) := by
      linarith only [hδ₁_le, h1n_le, Real.add_one_le_exp (-(1 - c) / 2)]
    have hK_ge : 2 * Real.log n / (1 - c) ≤ (K m : ℝ) := Nat.le_ceil _
    have hexp_le : (K m : ℝ) * (-(1 - c) / 2) ≤ -Real.log n := by
      have hmul := mul_le_mul_of_nonneg_right hK_ge (by linarith only [h1c] : 0 ≤ (1 - c) / 2)
      have hsimp : 2 * Real.log n / (1 - c) * ((1 - c) / 2) = Real.log n := by field_simp [h1c.ne']
      linarith only [hmul, hsimp]
    calc _ ≤ (Real.exp (-(1 - c) / 2)) ^ K m :=
            pow_le_pow_left₀ (by linarith only [hc0, majErrorProb_nonneg hδ0 (by linarith) (ℓ₁ m)])
              hbase_le _
      _ = Real.exp ((K m : ℝ) * (-(1 - c) / 2)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (-Real.log n) := Real.exp_le_exp.mpr hexp_le
      _ = 1 / n := by rw [Real.exp_neg, Real.exp_log hn_pos, one_div]
  have herr_δ₁ : majErrorProb δ (ℓ₁ m) / (1 - c - majErrorProb δ (ℓ₁ m)) ≤ 4 / n := by
    calc _ ≤ (1 / n) / (1 / 4) := div_le_div₀ (by positivity) hδ₁_le (by norm_num) h1cδ₁_ge
      _ = 4 / n := by ring
  have herr_δ₂ : (expectedInfected (𝒟 m) / (1 - 2 * c)) * majErrorProb δ (ℓ₂ m) ≤ A / g m := by
    have hu_pos : 0 < u m := by linarith only [hum]
    have hg_pos : 0 < g m := by linarith only [hgm2]
    calc _ ≤ (A * u m / (1 - 2 * c)) * (1 / (g m * u m / (1 - 2 * c))) :=
            mul_le_mul (div_le_div_of_nonneg_right hμ_le h12c.le) hδ₂_le
              (majErrorProb_nonneg hδ0 (by linarith only [hδ1]) (ℓ₂ m)) (by positivity)
      _ = A / g m := by field_simp [hu_pos.ne', hg_pos.ne', h12c.ne']
  have hmin_pos : 0 < min n (g m) := lt_min hn_pos (by linarith only [hgm2])
  have h1n_min := one_div_le_one_div_of_le hmin_pos (min_le_left n (g m))
  have h1g_min := one_div_le_one_div_of_le hmin_pos (min_le_right n (g m))
  have hsum_err : 1 / n + 1 / n + 4 / n + A / g m ≤ (6 + A) / min n (g m) := by
    have h6 : 1 / n + 1 / n + 4 / n = 6 * (1 / n) := by ring
    have hA_eq : A / g m = A * (1 / g m) := by ring
    have hrhs : (6 + A) / min n (g m) = 6 * (1 / min n (g m)) + A * (1 / min n (g m)) := by ring
    rw [h6, hA_eq, hrhs]
    exact add_le_add (mul_le_mul_of_nonneg_left h1n_min (by norm_num))
      (mul_le_mul_of_nonneg_left h1g_min hA_pos.le)
  refine ⟨?_, ?_⟩
  · exact hfin.2.1.trans (by linarith only [hcost₁, hcost₂])
  · exact hfin.2.2.trans (by linarith only [herr_M, herr_K, herr_δ₁, herr_δ₂, hsum_err])

/-- Remark (`main.tex:1237`): as the flip probability $\delta \to (1/2)^-$, the threshold quantity
$(1 - \delta)^{1-\delta} \delta^\delta$ converges to $1/2$ (forcing $c \to (1/2)^-$ and both
overhead coefficients to diverge). -/
theorem remark_noisyadapt_limit_half :
    Filter.Tendsto (fun δ : ℝ ↦ (1 - δ) ^ (1 - δ) * δ ^ δ) (𝓝[<] (1 / 2)) (𝓝 (1 / 2)) := by
  have hcont1 : ContinuousAt (fun δ : ℝ ↦ (1 - δ) ^ (1 - δ)) (1 / 2) :=
    (continuousAt_const.sub continuousAt_id).rpow (continuousAt_const.sub continuousAt_id)
      (Or.inl (by norm_num))
  have hcont2 : ContinuousAt (fun δ : ℝ ↦ δ ^ δ) (1 / 2) :=
    continuousAt_id.rpow continuousAt_id (Or.inl (by norm_num))
  have hcont : ContinuousAt (fun δ : ℝ ↦ (1 - δ) ^ (1 - δ) * δ ^ δ) (1 / 2) :=
    hcont1.mul hcont2
  have hval : (1 - (1 / 2 : ℝ)) ^ (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [h1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num
  exact (hval ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds

/-- Remark (`main.tex:1237`): any threshold function `c δ` satisfying
$1 - (1 - \delta)^{1-\delta} \delta^\delta < c(\delta) < 1/2$ near $\delta \to (1/2)^-$ is squeezed
to $1/2$. -/
theorem remark_noisyadapt_c_tendsto_half {c : ℝ → ℝ}
    (hc : ∀ᶠ δ in 𝓝[<] (1 / 2 : ℝ),
      1 - (1 - δ) ^ (1 - δ) * δ ^ δ < c δ ∧ c δ < 1 / 2) :
    Filter.Tendsto c (𝓝[<] (1 / 2 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
  have hlo : Filter.Tendsto (fun δ : ℝ ↦ 1 - (1 - δ) ^ (1 - δ) * δ ^ δ)
      (𝓝[<] (1 / 2 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub remark_noisyadapt_limit_half
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hsub
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (hc.mono fun _ h ↦ h.1.le) (hc.mono fun _ h ↦ h.2.le)

/-- Remark (`main.tex:1237`): as $\delta \to (1/2)^-$, the entropy coefficient
$(\log_2(1 / (1 - c(\delta))) - H_2(\delta))^{-1}$ diverges to $+\infty$ for every threshold
function `c δ` satisfying $1 - (1 - \delta)^{1-\delta} \delta^\delta < c(\delta) < 1/2$. -/
theorem remark_noisyadapt_entropy_coeff_tendsto_atTop {c : ℝ → ℝ}
    (hc : ∀ᶠ δ in 𝓝[<] (1 / 2 : ℝ),
      1 - (1 - δ) ^ (1 - δ) * δ ^ δ < c δ ∧ c δ < 1 / 2) :
    Filter.Tendsto
      (fun δ : ℝ ↦ (Real.logb 2 (1 / (1 - c δ)) - Real.binEntropy δ / Real.log 2)⁻¹)
      (𝓝[<] (1 / 2 : ℝ)) Filter.atTop := by
  have hc_lim : Filter.Tendsto c (𝓝[<] (1 / 2 : ℝ)) (𝓝 (1 / 2 : ℝ)) :=
    remark_noisyadapt_c_tendsto_half hc
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have harg : Filter.Tendsto (fun δ : ℝ ↦ 1 / (1 - c δ)) (𝓝[<] (1 / 2 : ℝ)) (𝓝 2) := by
    have hden := (tendsto_const_nhds (x := (1 : ℝ))).sub hc_lim
    have hdiv : Filter.Tendsto (fun δ : ℝ ↦ 1 / (1 - c δ)) (𝓝[<] (1 / 2 : ℝ))
        (𝓝 (1 / (1 - 1 / 2))) := (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)
    rwa [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num] at hdiv
  have hlogb : Filter.Tendsto (fun δ : ℝ ↦ Real.logb 2 (1 / (1 - c δ)))
      (𝓝[<] (1 / 2 : ℝ)) (𝓝 1) := by
    have hlog : Filter.Tendsto (fun δ : ℝ ↦ Real.log (1 / (1 - c δ)))
        (𝓝[<] (1 / 2 : ℝ)) (𝓝 (Real.log 2)) :=
      (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp harg
    simpa only [Real.logb, div_self hlog2_ne] using hlog.div_const (Real.log 2)
  have hent : Filter.Tendsto (fun δ : ℝ ↦ Real.binEntropy δ / Real.log 2)
      (𝓝[<] (1 / 2 : ℝ)) (𝓝 1) := by
    have hbin : Filter.Tendsto Real.binEntropy (𝓝[<] (1 / 2 : ℝ)) (𝓝 (Real.log 2)) := by
      have hhalf : Real.binEntropy (1 / 2 : ℝ) = Real.log 2 := by
        simpa only [one_div] using Real.binEntropy_two_inv
      exact (hhalf ▸ Real.binEntropy_continuous.continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    simpa only [div_self hlog2_ne] using hbin.div_const (Real.log 2)
  have hdiff : Filter.Tendsto
      (fun δ : ℝ ↦ Real.logb 2 (1 / (1 - c δ)) - Real.binEntropy δ / Real.log 2)
      (𝓝[<] (1 / 2 : ℝ)) (𝓝 0) := by
    simpa only [sub_self] using hlogb.sub hent
  have hpos : ∀ᶠ δ in 𝓝[<] (1 / 2 : ℝ),
      0 < Real.logb 2 (1 / (1 - c δ)) - Real.binEntropy δ / Real.log 2 := by
    have hge0 : ∀ᶠ δ in 𝓝[<] (1 / 2 : ℝ), (0 : ℝ) ≤ δ :=
      nhdsWithin_le_nhds (Ici_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hlt_half : ∀ᶠ δ in 𝓝[<] (1 / 2 : ℝ), δ < 1 / 2 := self_mem_nhdsWithin
    filter_upwards [hge0, hlt_half, hc] with δ hδ0 hδ1 hcδ
    exact (one_sub_rpow_lt_iff_logb_sub_binEntropy_pos hδ0 hδ1 hcδ.2).mp hcδ.1
  exact (tendsto_nhdsWithin_iff.mpr ⟨hdiff, hpos⟩).inv_tendsto_nhdsGT_zero

/-- Remark (`main.tex:1237`): as $\delta \to (1/2)^-$, the noise overhead factor
$((1 - 2\delta)^2)^{-1}$ diverges to $+\infty$. -/
theorem remark_noisyadapt_noise_coeff_tendsto_atTop :
    Filter.Tendsto (fun δ : ℝ ↦ ((1 - 2 * δ) ^ 2)⁻¹) (𝓝[<] (1 / 2 : ℝ)) Filter.atTop := by
  have hzero : Filter.Tendsto (fun δ : ℝ ↦ (1 - 2 * δ) ^ 2) (𝓝[<] (1 / 2 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun δ : ℝ ↦ (1 - 2 * δ) ^ 2) := by fun_prop
    have hval : (1 - 2 * (1 / 2 : ℝ)) ^ 2 = 0 := by norm_num
    exact (hval ▸ hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ δ in 𝓝[<] (1 / 2 : ℝ), 0 < (1 - 2 * δ) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : δ < 1 / 2)
    exact sq_pos_of_pos (by linarith)
  exact (tendsto_nhdsWithin_iff.mpr ⟨hzero, hpos⟩).inv_tendsto_nhdsGT_zero

/-- Remark (`main.tex:1237`): for any $x > 1$, $\log x / (1 - 2\delta)^2 \to +\infty$ as
$\delta \to (1/2)^-$. -/
theorem remark_noisyadapt_log_noise_coeff_tendsto_atTop {x : ℝ} (hx : 1 < x) :
    Filter.Tendsto (fun δ : ℝ ↦ Real.log x / (1 - 2 * δ) ^ 2)
      (𝓝[<] (1 / 2 : ℝ)) Filter.atTop := by
  simpa only [div_eq_mul_inv] using
    Filter.Tendsto.const_mul_atTop (Real.log_pos hx) remark_noisyadapt_noise_coeff_tendsto_atTop

/-- Remark (`main.tex:1235`): for $0 \le \delta < 1/2$ and
$1 - (1 - \delta)^{1-\delta} \delta^\delta < c < 1/2$, the adaptive correlation penalty coefficient
$(\log_2(1 / (1 - c)) - H_2(\delta))^{-1}$ strictly exceeds the independent noisy Shannon
coefficient $(1 - H_2(\delta))^{-1}$. -/
theorem remark_noisyadapt_coeff_gt_shannon {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (hc_lo : 1 - (1 - δ) ^ (1 - δ) * δ ^ δ < c) (hc_hi : c < 1 / 2) :
    (1 - Real.binEntropy δ / Real.log 2)⁻¹ <
      (Real.logb 2 (1 / (1 - c)) - Real.binEntropy δ / Real.log 2)⁻¹ := by
  have hΔ : 0 < Real.logb 2 (1 / (1 - c)) - Real.binEntropy δ / Real.log 2 :=
    (one_sub_rpow_lt_iff_logb_sub_binEntropy_pos hδ0 hδ1 hc_hi).mp hc_lo
  have h1c_pos : 0 < 1 - c := by linarith
  have harg_lt2 : 1 / (1 - c) < 2 := by
    rw [div_lt_iff₀ h1c_pos]; linarith
  have hlogb_lt1 : Real.logb 2 (1 / (1 - c)) < 1 := by
    calc Real.logb 2 (1 / (1 - c)) < Real.logb 2 2 :=
          Real.logb_lt_logb (by norm_num) (div_pos one_pos h1c_pos) harg_lt2
      _ = 1 := Real.logb_self_eq_one (by norm_num)
  exact inv_strictAnti₀ hΔ (by linarith)

/-! ### Non-Vacuity Witness -/

/-- Concrete non-degenerate Section 8a witness on Figure 1 (`fig1Prior` over `Fin 5`) at
$\delta = 1/10$, $c = 1/3$: verifies joint satisfiability of the Theorem 8.1 threshold condition
$1 - (1 - \delta)^{1-\delta} \delta^\delta < c < 1/2$, positivity of $\Delta$, and the
finite-sample bounds of `theorem_noisyadapt_finite`. -/
theorem part2_sec8a_nonvacuity_witness :
    let δ : ℝ := 1 / 10
    let c : ℝ := 1 / 3
    let Δ : ℝ := Real.logb 2 (1 / (1 - c)) - Real.binEntropy δ / Real.log 2
    0 ≤ δ ∧ δ < 1 / 2 ∧
    1 - (1 - δ) ^ (1 - δ) * δ ^ δ < c ∧ c < 1 / 2 ∧
    0 < Δ ∧
    c + majErrorProb δ 5 < 1 ∧
    ∃ T : AdaptiveAlgorithm (Fin 5),
      noisyAdaptiveExpectedTests fig1Prior δ T ≤
        priorEntropy fig1Prior / Δ +
          (5 : ℝ) / (1 - c - majErrorProb δ 5) +
          (5 : ℝ) * (expectedInfected fig1Prior / (1 - 2 * c)) ∧
      noisyAdaptiveErrorProb fig1Prior δ T ≤
        (priorEntropy fig1Prior / Δ) / (10 : ℝ) +
          (c + majErrorProb δ 5) ^ 5 +
          majErrorProb δ 5 / (1 - c - majErrorProb δ 5) +
          (expectedInfected fig1Prior / (1 - 2 * c)) * majErrorProb δ 5 := by
  intro δ c Δ
  have hδ0 : 0 ≤ δ := by norm_num [δ]
  have hδ1 : δ < 1 / 2 := by norm_num [δ]
  have hc1 : c < 1 / 2 := by norm_num [c]
  have hc_lo : 1 - (1 - δ) ^ (1 - δ) * δ ^ δ < c := by
    have hrpow_pos : 0 < (1 - δ) ^ (1 - δ) * δ ^ δ :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num [δ]) _)
        (Real.rpow_pos_of_pos (by norm_num [δ]) _)
    have hpow10 : ((2 / 3 : ℝ)) ^ (10 : ℕ) < ((1 - δ) ^ (1 - δ) * δ ^ δ) ^ (10 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((1 - δ) ^ (1 - δ)) 10,
        ← Real.rpow_natCast (δ ^ δ) 10,
        ← Real.rpow_mul (by norm_num [δ] : (0 : ℝ) ≤ 1 - δ),
        ← Real.rpow_mul (by norm_num [δ] : (0 : ℝ) ≤ δ)]
      have h1 : (1 - δ) * (10 : ℕ) = (9 : ℕ) := by norm_num [δ]
      have h2 : δ * (10 : ℕ) = (1 : ℕ) := by norm_num [δ]
      rw [h1, h2, Real.rpow_natCast, Real.rpow_natCast]
      norm_num [δ]
    have hlt : (2 / 3 : ℝ) < (1 - δ) ^ (1 - δ) * δ ^ δ := by
      by_contra hle; push Not at hle
      linarith [pow_le_pow_left₀ hrpow_pos.le hle 10]
    dsimp only [c]; linarith
  have hodd5 : Odd (5 : ℕ) := ⟨2, rfl⟩
  have hcδ₁ : c + majErrorProb δ 5 < 1 := by
    have hhalf := majErrorProb_le_half hδ0 hδ1.le hodd5
    norm_num [c] at hhalf ⊢; linarith
  obtain ⟨hΔ, hcost, herr⟩ :=
    theorem_noisyadapt_finite fig1Prior hδ0 hδ1 hc_lo hc1 (M := 10) (K := 5)
      (by norm_num) hodd5 hodd5 hcδ₁
  refine ⟨hδ0, hδ1, hc_lo, hc1, hΔ, hcδ₁,
    noisyAdaptiveGreedyTree fig1Prior δ hδ0 hδ1 c 10 5 5 5, hcost, herr⟩

end Papers.arxiv_2412_17751
