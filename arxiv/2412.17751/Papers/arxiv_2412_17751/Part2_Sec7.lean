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
public import Papers.arxiv_2412_17751.Part1_Sec6a

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section 7 and Appendix C: Towards Non-Adaptive Group Testing (SNAGT NATAS and Lower Bound)

Formalizes Section 7 (`sec:nonadapt`, `main.tex:1023-1216`) and Appendix C (`app:proof7`,
`main.tex:1464-1508`) of Hesam Nikpey, Saswati Sarkar, and Shirin Saeedi Bidokhti,
*"Group Testing with General Correlation Using Hypergraphs"* (`arXiv:2412.17751v2`):

1. **Claim 7.2 (`main.tex:1188-1211`)**: non-adaptive lower bound on `nestedPrior n hn`
   (`claim_sec7_nested_nonAdaptive_error_ge`, `claim_sec7_nested_nonAdaptive_lower_bound`,
   `claim_sec7_nested_randomized_nonAdaptive_lower_bound`) and the $n / \log n$ adaptive vs.
   non-adaptive separation (`remark_sec7_adaptive_vs_nonAdaptive_gap`).
2. **Theorem 7.1 (`theorem:NATAS`, `main.tex:1040-1120` & Appendix C, `main.tex:1464-1508`)**:
   bucketed SNAGT construction (`snagtBucket`, `snagtBucketAlgo`, `randomTestSeqPMF`,
   `natasRandomizedSNAGT`, `natasRandomizedSNAGT_isSNAGT`), single-test separation and multi-test
   survival bounds (`snagt_single_test_elim_prob`, `snagt_survive_prob_le`,
   `snagt_nontarget_bucket_err_le`, `snagt_target_bucket_condense_err_le`), bucket entropy
   inequality (`snagt_bucket_entropy_le`), and deterministic good-event bound
   (`snagtBucketAlgo_good_eval_cost`). The finite-sample and asymptotic Theorem 7.1 assemblies
   are completed in `Part2_Sec7b`.

All proofs use only standard Lean axioms.
-/

public section

open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2412_17751

open ProbabilityTheory InformationTheory QueryComplexity Filter

/-! ### Section 7: Non-Adaptive Lower Bound on Nested Hyperedges (Claim 7.2) -/

section NestedNonAdaptive

private lemma testOutcome_nestedPrefixEdge_mono {n : ℕ} (T : Finset (Fin n)) {i j : Fin n}
    (hij : i.val ≤ j.val) (hi : testOutcome (nestedPrefixEdge n i) T = true) :
    testOutcome (nestedPrefixEdge n j) T = true := by
  rw [groupOracle_edgeIndicator_eq_true_iff] at hi ⊢
  obtain ⟨v, hv⟩ := hi
  rw [Finset.mem_inter, mem_nestedPrefixEdge] at hv
  exact ⟨v, Finset.mem_inter.mpr ⟨(mem_nestedPrefixEdge j v).mpr (le_trans hv.1 hij), hv.2⟩⟩

private lemma nestedPrefixEdge_injective (n : ℕ) : Function.Injective (nestedPrefixEdge n) := by
  intro i j hij
  have hc := congrArg Finset.card hij
  rw [card_nestedPrefixEdge, card_nestedPrefixEdge] at hc
  exact Fin.ext (by omega)

private lemma card_nested_outcomes_le {n L : ℕ} (hn : 1 ≤ n)
    (N : NonAdaptiveAlgorithm (Fin n) L) :
    (Finset.univ.image (fun i : Fin n ↦ N.outcome (nestedPrefixEdge n i))).card ≤ L + 1 := by
  classical
  let Y : Finset (Fin L → Bool) :=
    Finset.univ.image (fun i : Fin n ↦ N.outcome (nestedPrefixEdge n i))
  let y0 : Fin L → Bool := N.outcome (nestedPrefixEdge n ⟨0, hn⟩)
  let J : Finset (Fin (n - 1)) := Finset.univ.filter fun t : Fin (n - 1) ↦
    N.outcome (nestedPrefixEdge n ⟨t.val, by omega⟩) ≠
      N.outcome (nestedPrefixEdge n ⟨t.val + 1, by omega⟩)
  have hJ_le : J.card ≤ L := by
    by_cases hJne : J.Nonempty
    · have hstep : ∀ t ∈ J, ∃ j : Fin L,
          N.outcome (nestedPrefixEdge n ⟨t.val, by omega⟩) j = false ∧
          N.outcome (nestedPrefixEdge n ⟨t.val + 1, by omega⟩) j = true := by
        intro t ht
        have hne : N.outcome (nestedPrefixEdge n ⟨t.val, by omega⟩) ≠
            N.outcome (nestedPrefixEdge n ⟨t.val + 1, by omega⟩) := (Finset.mem_filter.mp ht).2
        have hex : ∃ j : Fin L, N.outcome (nestedPrefixEdge n ⟨t.val, by omega⟩) j ≠
            N.outcome (nestedPrefixEdge n ⟨t.val + 1, by omega⟩) j := by
          by_contra hall
          push Not at hall
          exact hne (funext hall)
        obtain ⟨j, hj⟩ := hex
        refine ⟨j, ?_⟩
        cases h1 : N.outcome (nestedPrefixEdge n ⟨t.val, by omega⟩) j with
        | false =>
            cases h2 : N.outcome (nestedPrefixEdge n ⟨t.val + 1, by omega⟩) j with
            | false => exact absurd (h1.trans h2.symm) hj
            | true => exact ⟨rfl, rfl⟩
        | true =>
            have h1' := h1
            rw [NonAdaptiveGroupTest.outcome_def] at h1'
            have h2' := testOutcome_nestedPrefixEdge_mono (N.tests j)
              (j := ⟨t.val + 1, by omega⟩) (by dsimp; omega) h1'
            have h2 : N.outcome (nestedPrefixEdge n ⟨t.val + 1, by omega⟩) j = true := by
              rw [NonAdaptiveGroupTest.outcome_def]; exact h2'
            exact absurd (h1.trans h2.symm) hj
      obtain ⟨t0, ht0⟩ := hJne
      obtain ⟨j0, _⟩ := hstep t0 ht0
      choose f hf using hstep
      have hcard : J.card ≤ (Finset.univ : Finset (Fin L)).card := by
        refine Finset.card_le_card_of_injOn (fun t ↦ if ht : t ∈ J then f t ht else j0) ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro t₁ ht₁ t₂ ht₂ heq
          have ht₁' : t₁ ∈ J := Finset.mem_coe.mp ht₁
          have ht₂' : t₂ ∈ J := Finset.mem_coe.mp ht₂
          dsimp only at heq
          rw [dite_eq_left ht₁', dite_eq_left ht₂'] at heq
          by_contra hne
          have hlt : t₁.val < t₂.val ∨ t₂.val < t₁.val := by
            have : t₁.val ≠ t₂.val := fun h ↦ hne (Fin.ext h)
            omega
          rcases hlt with h12 | h21
          · have ht1 := (hf t₁ ht₁').2
            rw [heq, NonAdaptiveGroupTest.outcome_def] at ht1
            have ht2 := testOutcome_nestedPrefixEdge_mono (N.tests (f t₂ ht₂'))
              (j := ⟨t₂.val, by omega⟩) (by dsimp; omega) ht1
            have hf2 := (hf t₂ ht₂').1
            rw [NonAdaptiveGroupTest.outcome_def] at hf2
            exact Bool.false_ne_true (hf2.symm.trans ht2)
          · have ht2 := (hf t₂ ht₂').2
            rw [← heq, NonAdaptiveGroupTest.outcome_def] at ht2
            have ht1 := testOutcome_nestedPrefixEdge_mono (N.tests (f t₁ ht₁'))
              (j := ⟨t₁.val, by omega⟩) (by dsimp; omega) ht2
            have hf1 := (hf t₁ ht₁').1
            rw [NonAdaptiveGroupTest.outcome_def] at hf1
            exact Bool.false_ne_true (hf1.symm.trans ht1)
      simpa using hcard
    · rw [Finset.not_nonempty_iff_eq_empty.mp hJne, Finset.card_empty]
      exact Nat.zero_le L
  have hYe_le : (Y.erase y0).card ≤ J.card := by
    by_cases hne : (Y.erase y0).Nonempty
    · have hmin : ∀ y ∈ Y.erase y0, ∃ t : Fin (n - 1),
          t ∈ J ∧ N.outcome (nestedPrefixEdge n ⟨t.val + 1, by omega⟩) = y := by
        intro y hy
        have hyY : y ∈ Y := Finset.mem_of_mem_erase hy
        have hy_ne : y ≠ y0 := Finset.ne_of_mem_erase hy
        have hne_pre : (Finset.univ.filter fun i : Fin n ↦
            N.outcome (nestedPrefixEdge n i) = y).Nonempty := by
          rcases Finset.mem_image.mp hyY with ⟨i, _, rfl⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
        let S := Finset.univ.filter fun i : Fin n ↦ N.outcome (nestedPrefixEdge n i) = y
        let m : Fin n := S.min' hne_pre
        have hm_mem : m ∈ S := Finset.min'_mem S hne_pre
        have hm_eq : N.outcome (nestedPrefixEdge n m) = y := (Finset.mem_filter.mp hm_mem).2
        have hm_pos : 0 < m.val := by
          by_contra h0
          have hm0 : m = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
          rw [hm0] at hm_eq
          exact hy_ne hm_eq.symm
        have hm_lt : m.val - 1 < n - 1 := by omega
        have hm_succ : (⟨m.val - 1 + 1, by omega⟩ : Fin n) = m := Fin.ext (by dsimp; omega)
        refine ⟨⟨m.val - 1, hm_lt⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          intro heq
          dsimp only at heq
          rw [hm_succ, hm_eq] at heq
          have hprev_mem : (⟨m.val - 1, by omega⟩ : Fin n) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
          have hle := Finset.min'_le S _ hprev_mem
          change m.val ≤ m.val - 1 at hle
          omega
        · dsimp only
          rw [hm_succ]
          exact hm_eq
      obtain ⟨y1, hy1⟩ := hne
      obtain ⟨t1, _, _⟩ := hmin y1 hy1
      choose g hg using hmin
      refine Finset.card_le_card_of_injOn (fun y ↦ if hy : y ∈ Y.erase y0 then g y hy else t1)
        ?_ ?_
      · intro y hy
        have hy' : y ∈ Y.erase y0 := Finset.mem_coe.mp hy
        dsimp only
        rw [dite_eq_left hy']
        exact (hg y hy').1
      · intro y₁ hy₁ y₂ hy₂ heq
        have hy₁' : y₁ ∈ Y.erase y0 := Finset.mem_coe.mp hy₁
        have hy₂' : y₂ ∈ Y.erase y0 := Finset.mem_coe.mp hy₂
        dsimp only at heq
        rw [dite_eq_left hy₁', dite_eq_left hy₂'] at heq
        have h1 := (hg y₁ hy₁').2
        have h2 := (hg y₂ hy₂').2
        rw [heq] at h1
        exact h1.symm.trans h2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hy0_mem : y0 ∈ Y := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hY_card : Y.card = (Y.erase y0).card + 1 := (Finset.card_erase_add_one hy0_mem).symm
  change Y.card ≤ L + 1
  omega

/-- **Claim 7.2** (`main.tex:1188-1209`, error lower bound): for every $n \ge 1$ and every
deterministic non-adaptive algorithm $N$ performing $L$ tests on `nestedPrior n hn`,
$P_e(N) \ge \frac{n - 1 - L}{n}$ and hence $P_e(N) \ge \frac{n - 1 - L}{2n}$. -/
theorem claim_sec7_nested_nonAdaptive_error_ge {n L : ℕ} (hn : 1 ≤ n)
    (N : NonAdaptiveAlgorithm (Fin n) L) :
    ((n : ℝ) - 1 - (L : ℝ)) / (n : ℝ) ≤ N.errorProb (nestedPrior n hn) ∧
      ((n : ℝ) - 1 - (L : ℝ)) / (2 * (n : ℝ)) ≤ N.errorProb (nestedPrior n hn) := by
  classical
  let Good : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ N.eval (nestedPrefixEdge n i) = nestedPrefixEdge n i
  let Y : Finset (Fin L → Bool) :=
    Finset.univ.image (fun i : Fin n ↦ N.outcome (nestedPrefixEdge n i))
  have hGood_le : Good.card ≤ Y.card := by
    refine Finset.card_le_card_of_injOn (fun i : Fin n ↦ N.outcome (nestedPrefixEdge n i)) ?_ ?_
    · intro i _; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · intro i₁ hi₁ i₂ hi₂ heq
      dsimp only at heq
      have h1 : N.eval (nestedPrefixEdge n i₁) = nestedPrefixEdge n i₁ :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).2
      have h2 : N.eval (nestedPrefixEdge n i₂) = nestedPrefixEdge n i₂ :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).2
      rw [NonAdaptiveGroupTest.eval_def] at h1 h2
      rw [heq] at h1
      exact nestedPrefixEdge_injective n (h1.symm.trans h2)
  have hGood_le_L : Good.card ≤ L + 1 := hGood_le.trans (card_nested_outcomes_le hn N)
  have hsucc_eq : N.successProb (nestedPrior n hn) = (Good.card : ℝ) / (n : ℝ) := by
    rw [NonAdaptiveGroupTest.successProb_def,
      ← Finset.sum_subset (Finset.subset_univ (nestedEdges n)) fun e _ he ↦ by
        split_ifs
        · rw [nestedPrior_def, uniformEdgesPMF_toReal, ite_eq_right_iff.mpr fun h ↦ absurd h he]
        · rfl]
    rw [nestedEdges_def, nestedPrefixEdges_def,
      Finset.sum_image fun _ _ _ _ h ↦ nestedPrefixEdge_injective n h]
    have hcongr : ∑ i : Fin n,
        (if N.eval (nestedPrefixEdge n i) = nestedPrefixEdge n i then
          (nestedPrior n hn (nestedPrefixEdge n i)).toReal else 0) =
        ∑ i : Fin n, if N.eval (nestedPrefixEdge n i) = nestedPrefixEdge n i then
          (n : ℝ)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : nestedPrefixEdge n i ∈ nestedEdges n := by
        rw [nestedEdges_def, nestedPrefixEdges_def]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      simp only [nestedPrior_def, uniformEdgesPMF_toReal, hi, ↓reduceIte,
        nestedEdges_def, card_nestedPrefixEdges]
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsucc_le : N.successProb (nestedPrior n hn) ≤ ((L : ℝ) + 1) / (n : ℝ) := by
    rw [hsucc_eq]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    exact_mod_cast hGood_le_L
  have hsum1 : N.successProb (nestedPrior n hn) + N.errorProb (nestedPrior n hn) = 1 := by
    rw [NonAdaptiveGroupTest.successProb_def, NonAdaptiveGroupTest.errorProb_def,
      ← Finset.sum_add_distrib]
    have hadd : ∀ e : Finset (Fin n),
        (if N.eval e = e then (nestedPrior n hn e).toReal else 0) +
        (if N.eval e = e then 0 else (nestedPrior n hn e).toReal) =
        (nestedPrior n hn e).toReal := fun e ↦ by split_ifs <;> ring
    simp_rw [hadd]
    exact (nestedPrior n hn).sum_toReal_eq_one
  have h1 : ((n : ℝ) - 1 - (L : ℝ)) / (n : ℝ) ≤ N.errorProb (nestedPrior n hn) := by
    have hsub : 1 - ((L : ℝ) + 1) / (n : ℝ) = ((n : ℝ) - 1 - (L : ℝ)) / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    linarith
  have herr_nn : 0 ≤ N.errorProb (nestedPrior n hn) := by
    rw [NonAdaptiveGroupTest.errorProb_def]
    exact Finset.sum_nonneg fun e _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]
  refine ⟨h1, ?_⟩
  by_cases hsign : 0 ≤ (n : ℝ) - 1 - (L : ℝ)
  · have hhalf : ((n : ℝ) - 1 - (L : ℝ)) / (2 * (n : ℝ)) ≤ ((n : ℝ) - 1 - (L : ℝ)) / (n : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) hn_pos]
      nlinarith
    exact hhalf.trans h1
  · have hneg : ((n : ℝ) - 1 - (L : ℝ)) / (2 * (n : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    exact hneg.trans herr_nn

/-- **Claim 7.2** (`main.tex:1188-1209`): any deterministic non-adaptive algorithm on
`nestedPrior n hn` with error probability at most $k / (2n)$ requires at least $n - k - 1$ tests. -/
theorem claim_sec7_nested_nonAdaptive_lower_bound {n k L : ℕ} (hn : 1 ≤ n)
    (N : NonAdaptiveAlgorithm (Fin n) L)
    (herr : N.errorProb (nestedPrior n hn) ≤ (k : ℝ) / (2 * (n : ℝ))) :
    n - k - 1 ≤ L := by
  have hge := (claim_sec7_nested_nonAdaptive_error_ge hn N).2
  have hle : ((n : ℝ) - 1 - (L : ℝ)) / (2 * (n : ℝ)) ≤ (k : ℝ) / (2 * (n : ℝ)) :=
    hge.trans herr
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnum : (n : ℝ) - 1 - (L : ℝ) ≤ (k : ℝ) := (div_le_div_iff_of_pos_right h2n_pos).mp hle
  have hnat : n ≤ L + k + 1 := by
    have : (n : ℝ) ≤ ((L + k + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

/-- **Claim 7.2** (`main.tex:1188-1209`, randomized non-adaptive counterpart): any finite
distribution `dist : PMF R` over $L$-test non-adaptive algorithms on `nestedPrior n hn` with
average error probability at most $k / (2n)$ requires at least $n - k - 1$ tests. -/
theorem claim_sec7_nested_randomized_nonAdaptive_lower_bound {R : Type*} [Fintype R]
    {n k L : ℕ} (hn : 1 ≤ n) (dist : PMF R) (N : R → NonAdaptiveAlgorithm (Fin n) L)
    (herr : ∑ r : R, (dist r).toReal * (N r).errorProb (nestedPrior n hn) ≤
      (k : ℝ) / (2 * (n : ℝ))) :
    n - k - 1 ≤ L := by
  have hge : ((n : ℝ) - 1 - (L : ℝ)) / (2 * (n : ℝ)) ≤
      ∑ r : R, (dist r).toReal * (N r).errorProb (nestedPrior n hn) := by
    calc
      ((n : ℝ) - 1 - (L : ℝ)) / (2 * (n : ℝ))
          = (∑ r : R, (dist r).toReal) * (((n : ℝ) - 1 - (L : ℝ)) / (2 * (n : ℝ))) := by
              rw [dist.sum_toReal_eq_one, one_mul]
      _ = ∑ r : R, (dist r).toReal * (((n : ℝ) - 1 - (L : ℝ)) / (2 * (n : ℝ))) := by
              rw [Finset.sum_mul]
      _ ≤ ∑ r : R, (dist r).toReal * (N r).errorProb (nestedPrior n hn) :=
              Finset.sum_le_sum fun r _ ↦
                mul_le_mul_of_nonneg_left (claim_sec7_nested_nonAdaptive_error_ge hn (N r)).2
                  ENNReal.toReal_nonneg
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnum : (n : ℝ) - 1 - (L : ℝ) ≤ (k : ℝ) :=
    (div_le_div_iff_of_pos_right h2n_pos).mp (hge.trans herr)
  have hnat : n ≤ L + k + 1 := by
    have : (n : ℝ) ≤ ((L + k + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

/-- **Adaptive vs. non-adaptive $n / \log n$ gap** (`main.tex:1211`): on `nestedPrior n hn`,
adaptive binary search recovers the target edge with zero error in at most $\lceil \log_2 n \rceil$
tests, whereas every zero-error non-adaptive scheme requires at least $n - 1$ tests. -/
theorem remark_sec7_adaptive_vs_nonAdaptive_gap {n : ℕ} (hn : 1 ≤ n) :
    (∃ T : AdaptiveAlgorithm (Fin n),
      adaptiveErrorProb (nestedPrior n hn) T = 0 ∧
      adaptiveExpectedTests (nestedPrior n hn) T ≤ (Nat.clog 2 n : ℝ)) ∧
    (∀ (L : ℕ) (N : NonAdaptiveAlgorithm (Fin n) L),
      N.errorProb (nestedPrior n hn) = 0 → n - 1 ≤ L) := by
  refine ⟨⟨binarySearchPrefixTree n hn, example_nested_binary_search n hn⟩, ?_⟩
  intro L N h0
  have h := claim_sec7_nested_nonAdaptive_lower_bound (k := 0) hn N (by simp [h0])
  omega

end NestedNonAdaptive

/-! ### Section 7 & Appendix C: Bucketed SNAGT Construction (`theorem:NATAS`) -/

section SNAGTBuckets

variable {V : Type*} [Fintype V]

/-- Dyadic probability bucket $E_i = \{e \subseteq V : |e| < u \text{ and }
2^{-(i+1)} < \mathcal{D}(e) \le 2^{-i}\}$ for `i : Fin K` (`main.tex:1040, 1466`). -/
noncomputable def snagtBucket (𝒟 : HypergraphPrior V) (u K : ℕ) (i : Fin K) :
    Finset (Finset V) :=
  @Finset.filter (Finset V)
    (fun e : Finset V ↦
      e.card < u ∧
        (2 : ℝ) ^ (-(i.val + 1 : ℤ)) < (𝒟 e).toReal ∧
        (𝒟 e).toReal ≤ (2 : ℝ) ^ (-(i.val : ℤ)))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `snagtBucket`. -/
lemma snagtBucket_def (𝒟 : HypergraphPrior V) (u K : ℕ) (i : Fin K) :
    snagtBucket 𝒟 u K i =
      @Finset.filter (Finset V)
        (fun e : Finset V ↦
          e.card < u ∧
            (2 : ℝ) ^ (-(i.val + 1 : ℤ)) < (𝒟 e).toReal ∧
            (𝒟 e).toReal ≤ (2 : ℝ) ^ (-(i.val : ℤ)))
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp] lemma mem_snagtBucket (𝒟 : HypergraphPrior V) (u K : ℕ) (i : Fin K) (e : Finset V) :
    e ∈ snagtBucket 𝒟 u K i ↔
      e.card < u ∧
      (2 : ℝ) ^ (-(i.val + 1 : ℤ)) < (𝒟 e).toReal ∧
      (𝒟 e).toReal ≤ (2 : ℝ) ^ (-(i.val : ℤ)) := by
  rw [snagtBucket_def]
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans (by simp)

/-- Distinct probability buckets `snagtBucket 𝒟 u K i` and `snagtBucket 𝒟 u K j` are disjoint. -/
lemma snagtBucket_disjoint (𝒟 : HypergraphPrior V) (u K : ℕ) {i j : Fin K} (hij : i ≠ j) :
    Disjoint (snagtBucket 𝒟 u K i) (snagtBucket 𝒟 u K j) := by
  rw [Finset.disjoint_left]
  intro e hi hj
  rw [mem_snagtBucket] at hi hj
  have hlt : i.val < j.val ∨ j.val < i.val := by
    have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    omega
  rcases hlt with h1 | h2
  · have hz : (-(j.val : ℤ)) ≤ (-(i.val + 1 : ℤ)) := by omega
    have hpow : (2 : ℝ) ^ (-(j.val : ℤ)) ≤ (2 : ℝ) ^ (-(i.val + 1 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) hz
    linarith
  · have hz : (-(i.val : ℤ)) ≤ (-(j.val + 1 : ℤ)) := by omega
    have hpow : (2 : ℝ) ^ (-(i.val : ℤ)) ≤ (2 : ℝ) ^ (-(j.val + 1 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) hz
    linarith

/-- Every edge `e` with `e.card < u` and `2 ^ (-K) < (𝒟 e).toReal` lies in some bucket
`snagtBucket 𝒟 u K i`. -/
lemma exists_mem_snagtBucket (𝒟 : HypergraphPrior V) (u K : ℕ) {e : Finset V}
    (hcard : e.card < u) (hprob : (2 : ℝ) ^ (-(K : ℤ)) < (𝒟 e).toReal) :
    ∃ i : Fin K, e ∈ snagtBucket 𝒟 u K i := by
  have hle1 : (𝒟 e).toReal ≤ 1 := by
    have h := Finset.single_le_sum (f := fun f : Finset V ↦ (𝒟 f).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ e)
    rwa [𝒟.sum_toReal_eq_one] at h
  suffices ∀ m : ℕ, (2 : ℝ) ^ (-(m : ℤ)) < (𝒟 e).toReal →
      ∃ i : Fin m,
        (2 : ℝ) ^ (-(i.val + 1 : ℤ)) < (𝒟 e).toReal ∧
        (𝒟 e).toReal ≤ (2 : ℝ) ^ (-(i.val : ℤ)) by
    obtain ⟨i, h1, h2⟩ := this K hprob
    exact ⟨i, (mem_snagtBucket 𝒟 u K i e).mpr ⟨hcard, h1, h2⟩⟩
  intro m
  induction m with
  | zero =>
      intro h0
      simp only [Nat.cast_zero, neg_zero, zpow_zero] at h0
      linarith
  | succ m ih =>
      intro hm
      by_cases hprev : (2 : ℝ) ^ (-(m : ℤ)) < (𝒟 e).toReal
      · obtain ⟨i, h1, h2⟩ := ih hprev
        exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, h1, h2⟩
      · refine ⟨⟨m, Nat.lt_succ_self m⟩, ?_, le_of_not_gt hprev⟩
        simpa [Nat.cast_add, Nat.cast_one] using hm

/-- Every bucket `snagtBucket 𝒟 u K i` satisfies $m_i \le 2 / \mathcal{D}(e)$ for all $e \in E_i$
(`main.tex:1040, 1499`). -/
lemma snagtBucket_card_le (𝒟 : HypergraphPrior V) (u K : ℕ) (i : Fin K) {e : Finset V}
    (he : e ∈ snagtBucket 𝒟 u K i) :
    ((snagtBucket 𝒟 u K i).card : ℝ) ≤ 2 / (𝒟 e).toReal := by
  rw [mem_snagtBucket] at he
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(i.val + 1 : ℤ)) := by positivity
  have hde_pos : 0 < (𝒟 e).toReal := lt_trans hpow_pos he.2.1
  have hsum_ge : ((snagtBucket 𝒟 u K i).card : ℝ) * (2 : ℝ) ^ (-(i.val + 1 : ℤ)) ≤ 1 := by
    calc
      ((snagtBucket 𝒟 u K i).card : ℝ) * (2 : ℝ) ^ (-(i.val + 1 : ℤ))
          = ∑ _f ∈ snagtBucket 𝒟 u K i, (2 : ℝ) ^ (-(i.val + 1 : ℤ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ snagtBucket 𝒟 u K i, (𝒟 f).toReal :=
            Finset.sum_le_sum fun f hf ↦ ((mem_snagtBucket 𝒟 u K i f).mp hf).2.1.le
      _ ≤ ∑ f : Finset V, (𝒟 f).toReal :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
      _ = 1 := 𝒟.sum_toReal_eq_one
  have h2pow : (2 : ℝ) ^ (-(i.val + 1 : ℤ)) = (2 : ℝ) ^ (-(i.val : ℤ)) / 2 := by
    have hsplit : (-(i.val + 1 : ℤ)) = (-(i.val : ℤ)) + (-1 : ℤ) := by omega
    rw [hsplit, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, div_eq_mul_inv]
  have hcard_mul : ((snagtBucket 𝒟 u K i).card : ℝ) * (𝒟 e).toReal ≤ 2 := by
    calc
      ((snagtBucket 𝒟 u K i).card : ℝ) * (𝒟 e).toReal
          ≤ ((snagtBucket 𝒟 u K i).card : ℝ) * (2 : ℝ) ^ (-(i.val : ℤ)) :=
            mul_le_mul_of_nonneg_left he.2.2 (Nat.cast_nonneg _)
      _ = 2 * (((snagtBucket 𝒟 u K i).card : ℝ) * (2 : ℝ) ^ (-(i.val + 1 : ℤ))) := by
            rw [h2pow]; ring
      _ ≤ 2 * 1 := by linarith
      _ = 2 := mul_one 2
  exact (le_div_iff₀ hde_pos).mpr hcard_mul

/-- Bucket entropy inequality (Equation `\eqref{eq:proofent}`, `main.tex:1080-1085, 1501-1506`):
$\sum_i \sum_{e \in E_i} \mathcal{D}(e) \ln |E_i| \le \ln 2 \cdot (1 + H_2(\mathcal{D}))$. -/
theorem snagt_bucket_entropy_le (𝒟 : HypergraphPrior V) (u K : ℕ) :
    ∑ i : Fin K, ∑ e ∈ snagtBucket 𝒟 u K i,
        (𝒟 e).toReal * Real.log ((snagtBucket 𝒟 u K i).card : ℝ) ≤
      Real.log 2 * (1 + priorEntropy 𝒟) := by
  classical
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hpoint : ∀ (i : Fin K), ∀ e ∈ snagtBucket 𝒟 u K i,
      (𝒟 e).toReal * Real.log ((snagtBucket 𝒟 u K i).card : ℝ) ≤
        (𝒟 e).toReal * Real.log 2 + Real.negMulLog (𝒟 e).toReal := by
    intro i e he
    have he' := (mem_snagtBucket 𝒟 u K i e).mp he
    have hde_pos : 0 < (𝒟 e).toReal := lt_trans (by positivity) he'.2.1
    have hcard_pos : (0 : ℝ) < ((snagtBucket 𝒟 u K i).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨e, he⟩
    have hlog_le : Real.log ((snagtBucket 𝒟 u K i).card : ℝ) ≤
        Real.log (2 / (𝒟 e).toReal) :=
      Real.log_le_log hcard_pos (snagtBucket_card_le 𝒟 u K i he)
    rw [Real.log_div (by norm_num) hde_pos.ne'] at hlog_le
    have hmul := mul_le_mul_of_nonneg_left hlog_le hde_pos.le
    rw [Real.negMulLog_def]
    linarith
  have hsum_le :
      ∑ i : Fin K, ∑ e ∈ snagtBucket 𝒟 u K i,
          (𝒟 e).toReal * Real.log ((snagtBucket 𝒟 u K i).card : ℝ) ≤
        ∑ i : Fin K, ∑ e ∈ snagtBucket 𝒟 u K i,
          ((𝒟 e).toReal * Real.log 2 + Real.negMulLog (𝒟 e).toReal) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun e he ↦ hpoint i e he
  have hbi :
      ∑ i : Fin K, ∑ e ∈ snagtBucket 𝒟 u K i,
          ((𝒟 e).toReal * Real.log 2 + Real.negMulLog (𝒟 e).toReal) =
        ∑ e ∈ Finset.univ.biUnion (snagtBucket 𝒟 u K),
          ((𝒟 e).toReal * Real.log 2 + Real.negMulLog (𝒟 e).toReal) := by
    rw [Finset.sum_biUnion fun i _ j _ hij ↦ snagtBucket_disjoint 𝒟 u K hij]
  have hnn : ∀ e : Finset V, 0 ≤ (𝒟 e).toReal * Real.log 2 + Real.negMulLog (𝒟 e).toReal := by
    intro e
    have hle1 : (𝒟 e).toReal ≤ 1 := by
      have h := Finset.single_le_sum (f := fun f : Finset V ↦ (𝒟 f).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ e)
      rwa [𝒟.sum_toReal_eq_one] at h
    exact add_nonneg (mul_nonneg ENNReal.toReal_nonneg hlog2_pos.le)
      (Real.negMulLog_nonneg ENNReal.toReal_nonneg hle1)
  have huniv :
      ∑ e ∈ Finset.univ.biUnion (snagtBucket 𝒟 u K),
          ((𝒟 e).toReal * Real.log 2 + Real.negMulLog (𝒟 e).toReal) ≤
        ∑ e : Finset V, ((𝒟 e).toReal * Real.log 2 + Real.negMulLog (𝒟 e).toReal) :=
    Finset.sum_le_univ_sum_of_nonneg hnn
  have htot :
      ∑ e : Finset V, ((𝒟 e).toReal * Real.log 2 + Real.negMulLog (𝒟 e).toReal) =
        Real.log 2 * (1 + priorEntropy 𝒟) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, 𝒟.sum_toReal_eq_one, one_mul]
    change Real.log 2 + ∑ e : Finset V, Real.negMulLog (𝒟 e).toReal =
      Real.log 2 * (1 + InformationTheory.pmfEntropyBase 2 𝒟)
    rw [InformationTheory.pmfEntropyBase_def]
    push_cast
    field_simp [hlog2_pos.ne']
  exact hsum_le.trans (by rw [hbi]; exact huniv.trans htot.le)

/-- Probability mass of oversized hyperedges $\Pr(|e^*| \ge u)$ (`theorem:NATAS`). -/
def largeEdgeTailProb (𝒟 : HypergraphPrior V) (u : ℕ) : ℝ :=
  ∑ e : Finset V, if u ≤ e.card then (𝒟 e).toReal else 0

/-- Definitional unfolding of `largeEdgeTailProb`. -/
lemma largeEdgeTailProb_def (𝒟 : HypergraphPrior V) (u : ℕ) :
    largeEdgeTailProb 𝒟 u = ∑ e : Finset V, if u ≤ e.card then (𝒟 e).toReal else 0 := by rfl

lemma largeEdgeTailProb_nonneg (𝒟 : HypergraphPrior V) (u : ℕ) :
    0 ≤ largeEdgeTailProb 𝒟 u :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]

end SNAGTBuckets

section SNAGTConstruction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edges surviving in bucket `i` after `k` tests with observed history `hist`. -/
noncomputable def snagtSurviving (𝒟 : HypergraphPrior V) (u K : ℕ) (tests : ℕ → Finset V)
    (i : Fin K) (k : ℕ) (hist : Fin k → Bool) : Finset (Finset V) :=
  (snagtBucket 𝒟 u K i).filter fun e ↦ ∀ j : Fin k, testOutcome e (tests j.val) = hist j

/-- Definitional unfolding of `snagtSurviving`. -/
lemma snagtSurviving_def (𝒟 : HypergraphPrior V) (u K : ℕ) (tests : ℕ → Finset V)
    (i : Fin K) (k : ℕ) (hist : Fin k → Bool) :
    snagtSurviving 𝒟 u K tests i k hist =
      (snagtBucket 𝒟 u K i).filter fun e ↦ ∀ j : Fin k, testOutcome e (tests j.val) = hist j := by
  rfl

/-- Bucket `i` has survived `T_s` consecutive sanity-check tests as a singleton candidate by
step `k`. -/
def snagtSurvivedSanity (𝒟 : HypergraphPrior V) (u K T_s : ℕ) (tests : ℕ → Finset V)
    (i : Fin K) (k : ℕ) (hist : Fin k → Bool) : Prop :=
  ∃ hT : T_s ≤ k,
    (snagtSurviving 𝒟 u K tests i k hist).card = 1 ∧
    (snagtSurviving 𝒟 u K tests i (k - T_s) (fun j ↦ hist ⟨j.val, by omega⟩)).card = 1

/-- Definitional unfolding of `snagtSurvivedSanity`. -/
lemma snagtSurvivedSanity_def (𝒟 : HypergraphPrior V) (u K T_s : ℕ) (tests : ℕ → Finset V)
    (i : Fin K) (k : ℕ) (hist : Fin k → Bool) :
    snagtSurvivedSanity 𝒟 u K T_s tests i k hist ↔
      ∃ hT : T_s ≤ k,
        (snagtSurviving 𝒟 u K tests i k hist).card = 1 ∧
        (snagtSurviving 𝒟 u K tests i (k - T_s) (fun j ↦ hist ⟨j.val, by omega⟩)).card = 1 := by
  rfl

/-- `snagtSurvivedSanity` is decidable. -/
noncomputable instance instDecidableSnagtSurvivedSanity (𝒟 : HypergraphPrior V) (u K T_s : ℕ)
    (tests : ℕ → Finset V) (i : Fin K) (k : ℕ) (hist : Fin k → Bool) :
    Decidable (snagtSurvivedSanity 𝒟 u K T_s tests i k hist) :=
  if hT : T_s ≤ k then
    decidable_of_iff
      ((snagtSurviving 𝒟 u K tests i k hist).card = 1 ∧
        (snagtSurviving 𝒟 u K tests i (k - T_s) (fun j ↦ hist ⟨j.val, by omega⟩)).card = 1)
      ⟨fun h ↦ (snagtSurvivedSanity_def 𝒟 u K T_s tests i k hist).mpr ⟨hT, h⟩,
        fun h ↦ ((snagtSurvivedSanity_def 𝒟 u K T_s tests i k hist).mp h).2⟩
  else
    isFalse fun h ↦ hT ((snagtSurvivedSanity_def 𝒟 u K T_s tests i k hist).mp h).1

/-- Bucketed SNAGT scheme (`main.tex:1049-1054, 1466`) on canonical `SNAGTAlgorithm V`. -/
noncomputable def snagtBucketAlgo (𝒟 : HypergraphPrior V) (u K H T_s : ℕ)
    (tests : ℕ → Finset V) : SNAGTAlgorithm V where
  horizon := H
  tests := tests
  stop k hist :=
    decide (∃ i : Fin K, snagtSurvivedSanity 𝒟 u K T_s tests i k hist)
  decode k hist :=
    if h : ∃ i : Fin K, snagtSurvivedSanity 𝒟 u K T_s tests i k hist then
      let hi := Classical.choose_spec h
      Classical.choose (Finset.card_eq_one.mp hi.2.1)
    else
      ∅

/-- Horizon of `snagtBucketAlgo` equals `H`. -/
@[simp] lemma snagtBucketAlgo_horizon (𝒟 : HypergraphPrior V) (u K H T_s : ℕ)
    (tests : ℕ → Finset V) :
    (snagtBucketAlgo 𝒟 u K H T_s tests).horizon = H := by rfl

/-- Predetermined test sequence of `snagtBucketAlgo` equals `tests`. -/
@[simp] lemma snagtBucketAlgo_tests (𝒟 : HypergraphPrior V) (u K H T_s : ℕ)
    (tests : ℕ → Finset V) :
    (snagtBucketAlgo 𝒟 u K H T_s tests).tests = tests := by rfl

end SNAGTConstruction

/-- Product distribution of `H` independent random pools, each sampling every vertex independently
with probability `p ∈ [0, 1]`. -/
noncomputable def randomTestSeqPMF (V : Type*) [Fintype V] [DecidableEq V]
    (H : ℕ) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) : PMF (Fin H → Finset V) :=
  PMF.ofFintype
    (fun seq : Fin H → Finset V ↦
      ∏ t : Fin H, indepInfectionPMF (fun _ : V ↦ p) (fun _ ↦ hp) (seq t))
    (by
      have h := (Fintype.prod_sum (fun (_ : Fin H) (T : Finset V) ↦
        indepInfectionPMF (fun _ : V ↦ p) (fun _ ↦ hp) T)).symm
      rw [h]
      refine Finset.prod_eq_one fun _ _ ↦ ?_
      have h1 := (indepInfectionPMF (fun _ : V ↦ p) (fun _ ↦ hp)).tsum_coe
      rwa [tsum_fintype] at h1)

/-- Sampling probability `1 / u` lies in `[0, 1]` whenever `2 ≤ u`. -/
lemma snagtSamplingProb_bounds {u : ℕ} (hu : 2 ≤ u) :
    0 ≤ (1 : ℝ) / (u : ℝ) ∧ (1 : ℝ) / (u : ℝ) ≤ 1 := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hu_ge1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 1 ≤ u)
  exact ⟨by positivity, (div_le_one hu_pos).mpr hu_ge1⟩

/-- Extend a finite sequence `r : Fin H → Finset V` to `ℕ → Finset V` by `∅` beyond `H`. -/
def extendTestSeq {V : Type*} {H : ℕ} (r : Fin H → Finset V) (k : ℕ) : Finset V :=
  if h : k < H then r ⟨k, h⟩ else ∅

/-- Definitional unfolding of `extendTestSeq`. -/
lemma extendTestSeq_def {V : Type*} {H : ℕ} (r : Fin H → Finset V) (k : ℕ) :
    extendTestSeq r k = if h : k < H then r ⟨k, h⟩ else ∅ := by rfl

section SNAGTRandomized

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Real-valued probability mass formula for `randomTestSeqPMF`. -/
@[simp] lemma randomTestSeqPMF_toReal (H : ℕ) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (seq : Fin H → Finset V) :
    (randomTestSeqPMF V H p hp seq).toReal =
      ∏ t : Fin H, (indepInfectionPMF (fun _ : V ↦ p) (fun _ ↦ hp) (seq t)).toReal := by
  rw [randomTestSeqPMF, PMF.ofFintype_apply, ENNReal.toReal_prod]

/-- Randomized bucketed SNAGT algorithm (`theorem:NATAS`, `main.tex:1049-1054, 1466`) on
canonical `RandomizedAlgorithm V (Fin H → Finset V)`. -/
noncomputable def natasRandomizedSNAGT (𝒟 : HypergraphPrior V) (u K H T_s : ℕ) (hu : 2 ≤ u) :
    RandomizedAlgorithm V (Fin H → Finset V) where
  dist := randomTestSeqPMF V H (1 / (u : ℝ)) (snagtSamplingProb_bounds hu)
  tree r := (snagtBucketAlgo 𝒟 u K H T_s (extendTestSeq r)).toDTree

/-- Definitional unfolding of `natasRandomizedSNAGT`. -/
lemma natasRandomizedSNAGT_def (𝒟 : HypergraphPrior V) (u K H T_s : ℕ) (hu : 2 ≤ u) :
    natasRandomizedSNAGT 𝒟 u K H T_s hu =
      ⟨randomTestSeqPMF V H (1 / (u : ℝ)) (snagtSamplingProb_bounds hu),
        fun r ↦ (snagtBucketAlgo 𝒟 u K H T_s (extendTestSeq r)).toDTree⟩ := by rfl

/-- Every coin realization of `natasRandomizedSNAGT` executes a deterministic `SNAGTAlgorithm V`
of horizon `H`. -/
theorem natasRandomizedSNAGT_isSNAGT (𝒟 : HypergraphPrior V) (u K H T_s : ℕ) (hu : 2 ≤ u) :
    ∃ S : (Fin H → Finset V) → SNAGTAlgorithm V,
      (∀ r, (natasRandomizedSNAGT 𝒟 u K H T_s hu).tree r = (S r).toDTree) ∧
      (∀ r, (S r).horizon = H) :=
  ⟨fun r ↦ snagtBucketAlgo 𝒟 u K H T_s (extendTestSeq r), fun _ ↦ rfl, fun _ ↦ rfl⟩

end SNAGTRandomized

/-! ### Section 7 & Appendix C: Probability and Stopping-Time Analysis -/

section SNAGTProbBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma one_sub_inv_pow_ge_quarter {u : ℕ} (hu : 2 ≤ u) :
    (1 / 4 : ℝ) ≤ (1 - 1 / (u : ℝ)) ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hden_pos : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by nlinarith
      have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / ((k : ℝ) ^ 2 - 1) by
        have : (0 : ℝ) ≤ 1 / ((k : ℝ) ^ 2 - 1) := by positivity
        linarith) k
      have hkm1 : (k : ℝ) - 1 ≠ 0 := by linarith
      have hkp1 : (k : ℝ) + 1 ≠ 0 := by linarith
      have hrat : 1 + 1 / ((k : ℝ) ^ 2 - 1) =
          (1 - 1 / ((k + 1 : ℕ) : ℝ)) / (1 - 1 / (k : ℝ)) := by
        push_cast; field_simp [hk_pos.ne', hkm1, hkp1, hden_pos.ne']; ring
      have hlb : ((k : ℝ) + 1) / (k : ℝ) ≤ 1 + (k : ℝ) * (1 / ((k : ℝ) ^ 2 - 1)) := by
        rw [div_le_iff₀ hk_pos]
        have h1 : (1 + (k : ℝ) * (1 / ((k : ℝ) ^ 2 - 1))) * (k : ℝ) =
            (k : ℝ) + (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) := by ring
        have hge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1) :=
          (one_le_div hden_pos).mpr (by linarith)
        linarith
      have hpow_ge : ((k : ℝ) + 1) / (k : ℝ) ≤
          (1 - 1 / ((k + 1 : ℕ) : ℝ)) ^ k / (1 - 1 / (k : ℝ)) ^ k := by
        rw [← div_pow, ← hrat]; exact hlb.trans hbern
      have hbase_pos : (0 : ℝ) < 1 - 1 / (k : ℝ) := by
        have : 1 / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr (by linarith)
        linarith
      have hmul := (le_div_iff₀ (pow_pos hbase_pos k)).mp hpow_ge
      have hnext_eq : 1 - 1 / ((k + 1 : ℕ) : ℝ) = (k : ℝ) / ((k : ℝ) + 1) := by
        push_cast; field_simp [hkp1]; ring
      have hnext_pos : (0 : ℝ) < 1 - 1 / ((k + 1 : ℕ) : ℝ) := by rw [hnext_eq]; positivity
      have hstep : (1 - 1 / (k : ℝ)) ^ k ≤ (1 - 1 / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) := by
        rw [pow_succ]
        have hmul2 := mul_le_mul_of_nonneg_right hmul hnext_pos.le
        have hcancel : ((k : ℝ) + 1) / (k : ℝ) * (1 - 1 / (k : ℝ)) ^ k *
            (1 - 1 / ((k + 1 : ℕ) : ℝ)) = (1 - 1 / (k : ℝ)) ^ k := by
          rw [hnext_eq]; field_simp [hk_pos.ne', hkp1]
        linarith
      exact ih.trans hstep

omit [Fintype V] in
private lemma sum_powerset_const_prod (U : Finset V) (p : ℝ) :
    ∑ R ∈ U.powerset, (∏ x ∈ U, if x ∈ R then p else 1 - p) = 1 := by
  have h := Finset.prod_add (fun _ : V ↦ p) (fun _ : V ↦ 1 - p) U
  have hcongr : ∑ R ∈ U.powerset, (∏ x ∈ U, if x ∈ R then p else 1 - p) =
      ∑ R ∈ U.powerset, (∏ x ∈ R, p) * ∏ x ∈ U \ R, (1 - p) := by
    refine Finset.sum_congr rfl fun R hR ↦ ?_
    have hRU : R ⊆ U := Finset.mem_powerset.mp hR
    rw [← Finset.prod_filter_mul_prod_filter_not U (· ∈ R) (fun x ↦ if x ∈ R then p else 1 - p)]
    have hf : U.filter (· ∈ R) = R := by
      ext x; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hRU h, h⟩⟩
    have hg : U.filter (· ∉ R) = U \ R := by ext x; simp [Finset.mem_sdiff]
    rw [hf, hg]
    congr 1
    · refine Finset.prod_congr rfl fun x hx ↦ by simp [hx]
    · refine Finset.prod_congr rfl fun x hx ↦ by simp [(Finset.mem_sdiff.mp hx).2]
  rw [hcongr, ← h]; simp [add_sub_cancel]

private lemma indep_event_subset_disjoint_prob (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    {A B : Finset V} (hAB : Disjoint A B) :
    ∑ T : Finset V,
        (if A ⊆ T ∧ Disjoint B T then
          (indepInfectionPMF (fun _ : V ↦ p) (fun _ ↦ hp) T).toReal else 0) =
      p ^ A.card * (1 - p) ^ B.card := by
  let U : Finset V := Finset.univ \ (A ∪ B)
  rw [← Finset.sum_filter]
  have hbij : ∑ T ∈ Finset.univ.filter (fun T : Finset V ↦ A ⊆ T ∧ Disjoint B T),
      (indepInfectionPMF (fun _ : V ↦ p) (fun _ ↦ hp) T).toReal =
      ∑ R ∈ U.powerset,
        p ^ A.card * (1 - p) ^ B.card * (∏ x ∈ U, if x ∈ R then p else 1 - p) := by
    refine Finset.sum_bij (fun T _ ↦ T \ A) ?_ ?_ ?_ ?_
    · intro T hT
      have h := (Finset.mem_filter.mp hT).2
      refine Finset.mem_powerset.mpr fun x hx ↦ ?_
      rw [Finset.mem_sdiff] at hx ⊢
      refine ⟨Finset.mem_univ x, ?_⟩
      rw [Finset.mem_union, not_or]
      exact ⟨hx.2, fun hxB ↦ Finset.disjoint_left.mp h.2 hxB hx.1⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hT₁).2.1,
        ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hT₂).2.1, heq]
    · intro R hR
      have hRU : R ⊆ U := Finset.mem_powerset.mp hR
      have hRA : Disjoint R A := Finset.disjoint_left.mpr fun x hxR hxA ↦
        (Finset.mem_sdiff.mp (hRU hxR)).2 (Finset.mem_union_left B hxA)
      have hRB : Disjoint B R := Finset.disjoint_right.mpr fun x hxR hxB ↦
        (Finset.mem_sdiff.mp (hRU hxR)).2 (Finset.mem_union_right A hxB)
      refine ⟨A ∪ R, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left,
        Finset.disjoint_union_right.mpr ⟨hAB.symm, hRB⟩⟩,
        Finset.union_sdiff_cancel_left hRA.symm⟩
    · intro T hT
      have h := (Finset.mem_filter.mp hT).2
      rw [indepInfectionPMF_toReal]
      have hpart : (Finset.univ : Finset V) = (A ∪ B) ∪ U := by ext x; simp [U]
      rw [hpart, Finset.prod_union Finset.disjoint_sdiff, Finset.prod_union hAB]
      have hA : ∏ x ∈ A, (if x ∈ T then p else 1 - p) = p ^ A.card := by
        rw [Finset.prod_congr rfl (g := fun _ ↦ p) fun x hx ↦ by simp [h.1 hx], Finset.prod_const]
      have hB : ∏ x ∈ B, (if x ∈ T then p else 1 - p) = (1 - p) ^ B.card := by
        rw [Finset.prod_congr rfl (g := fun _ ↦ 1 - p) fun x hx ↦ by
          simp [Finset.disjoint_left.mp h.2 hx], Finset.prod_const]
      have hU : ∏ x ∈ U, (if x ∈ T then p else 1 - p) =
          ∏ x ∈ U, (if x ∈ T \ A then p else 1 - p) := by
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hxA : x ∉ A := fun hA' ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left B hA')
        simp [Finset.mem_sdiff, hxA]
      rw [hA, hB, hU]
  rw [hbij, ← Finset.mul_sum, sum_powerset_const_prod, mul_one]

/-- **Single-test separation bound** (`main.tex:1063, 1473`): for `2 ≤ u`, any distinct edges
`e* ≠ e` with `e*.card ≤ u`, a random pool selecting each vertex independently with probability
$1 / u$ separates `e` from `e*` with probability at least $(1 / u)(1 - 1 / u)^u \ge 1 / (4 u)$. -/
theorem snagt_single_test_elim_prob {u : ℕ} (hu : 2 ≤ u) {eStar e : Finset V}
    (hne : eStar ≠ e) (hcard : eStar.card ≤ u) :
    let p : ℝ := 1 / (u : ℝ)
    let μ := indepInfectionPMF (fun _ : V ↦ p) (fun _ ↦ snagtSamplingProb_bounds hu)
    (1 / (4 * (u : ℝ))) ≤
      ∑ T : Finset V, if testOutcome eStar T ≠ testOutcome e T then (μ T).toReal else 0 := by
  intro p μ
  have hex : ∃ v : V, ∀ T : Finset V,
      v ∈ T → Disjoint (eStar.erase v) T → testOutcome eStar T ≠ testOutcome e T := by
    by_cases hsub : e ⊆ eStar
    · have hex_v : ∃ v ∈ eStar, v ∉ e := by
        by_contra hall; push Not at hall; exact hne (Finset.Subset.antisymm hall hsub)
      obtain ⟨v, hvStar, hve⟩ := hex_v
      refine ⟨v, fun T hvT hdisj ↦ ?_⟩
      have h1 : testOutcome eStar T = true :=
        (groupOracle_edgeIndicator_eq_true_iff eStar T).mpr
          ⟨v, Finset.mem_inter.mpr ⟨hvStar, hvT⟩⟩
      have h2 : testOutcome e T = false := by
        rw [groupOracle_edgeIndicator_eq_false_iff, Finset.disjoint_left]
        intro w hwe
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_erase.mpr ⟨fun h ↦ hve (h ▸ hwe), hsub hwe⟩)
      rw [h1, h2]; decide
    · rw [Finset.not_subset] at hsub
      obtain ⟨v, hve, hvStar⟩ := hsub
      refine ⟨v, fun T hvT hdisj ↦ ?_⟩
      rw [Finset.erase_eq_of_notMem hvStar] at hdisj
      have h1 : testOutcome eStar T = false :=
        (groupOracle_edgeIndicator_eq_false_iff eStar T).mpr hdisj
      have h2 : testOutcome e T = true :=
        (groupOracle_edgeIndicator_eq_true_iff e T).mpr ⟨v, Finset.mem_inter.mpr ⟨hve, hvT⟩⟩
      rw [h1, h2]; decide
  obtain ⟨v, hv⟩ := hex
  have hdisj_v : Disjoint ({v} : Finset V) (eStar.erase v) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v eStar)
  have hge_ev : ∑ T : Finset V,
        (if ({v} : Finset V) ⊆ T ∧ Disjoint (eStar.erase v) T then (μ T).toReal else 0) ≤
      ∑ T : Finset V, if testOutcome eStar T ≠ testOutcome e T then (μ T).toReal else 0 := by
    refine Finset.sum_le_sum fun T _ ↦ ?_
    by_cases hcond : ({v} : Finset V) ⊆ T ∧ Disjoint (eStar.erase v) T
    · simp [hcond, hv T (Finset.singleton_subset_iff.mp hcond.1) hcond.2]
    · simp only [hcond, ↓reduceIte]; split_ifs <;> simp [ENNReal.toReal_nonneg]
  have hev_eq := indep_event_subset_disjoint_prob p (snagtSamplingProb_bounds hu) hdisj_v
  simp only [Finset.card_singleton, pow_one] at hev_eq
  have hp_b := snagtSamplingProb_bounds hu
  have hpow_ge : (1 - p) ^ u ≤ (1 - p) ^ (eStar.erase v).card :=
    pow_le_pow_of_le_one (by linarith [hp_b.2]) (by linarith [hp_b.1])
      ((Finset.card_erase_le).trans hcard)
  have hmul_ge : (1 / (4 * (u : ℝ))) ≤ p * (1 - p) ^ (eStar.erase v).card := by
    calc
      (1 / (4 * (u : ℝ))) = p * (1 / 4) := by simp only [p]; ring
      _ ≤ p * (1 - p) ^ u := mul_le_mul_of_nonneg_left (one_sub_inv_pow_ge_quarter hu) hp_b.1
      _ ≤ p * (1 - p) ^ (eStar.erase v).card := mul_le_mul_of_nonneg_left hpow_ge hp_b.1
  exact hmul_ge.trans (hev_eq ▸ hge_ev)

/-- **$T$-test survival bound** (`main.tex:1063, 1473`): for `2 ≤ u`, `e* ≠ e`, `e*.card ≤ u`,
the probability that `e` agrees with `e*` on `T` independent random pools is at most
$(1 - 1 / (4 u))^T \le \exp(-T / (4 u))$. -/
theorem snagt_survive_prob_le {u : ℕ} (hu : 2 ≤ u) (T : ℕ) {eStar e : Finset V}
    (hne : eStar ≠ e) (hcard : eStar.card ≤ u) :
    let p : ℝ := 1 / (u : ℝ)
    let ν := randomTestSeqPMF V T p (snagtSamplingProb_bounds hu)
    (∑ seq : Fin T → Finset V,
        if (∀ t : Fin T, testOutcome e (seq t) = testOutcome eStar (seq t)) then
          (ν seq).toReal else 0) ≤
      Real.exp (-(T : ℝ) / (4 * (u : ℝ))) := by
  intro p ν
  let μ := indepInfectionPMF (fun _ : V ↦ p) (fun _ ↦ snagtSamplingProb_bounds hu)
  have hprod :
      (∑ seq : Fin T → Finset V,
          if (∀ t : Fin T, testOutcome e (seq t) = testOutcome eStar (seq t)) then
            (ν seq).toReal else 0) =
        (∑ S : Finset V,
          if testOutcome e S = testOutcome eStar S then (μ S).toReal else 0) ^ T := by
    have hite : ∀ seq : Fin T → Finset V,
        (if (∀ t : Fin T, testOutcome e (seq t) = testOutcome eStar (seq t)) then
          (ν seq).toReal else 0) =
        ∏ t : Fin T,
          if testOutcome e (seq t) = testOutcome eStar (seq t) then (μ (seq t)).toReal else 0 := by
      intro seq
      by_cases hall : ∀ t : Fin T, testOutcome e (seq t) = testOutcome eStar (seq t)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h, randomTestSeqPMF_toReal]
        exact Finset.prod_congr rfl fun t _ ↦ by simp [hall t, μ]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
        push Not at hall; obtain ⟨t₀, ht₀⟩ := hall
        exact (Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [ht₀])).symm
    simp_rw [hite]
    rw [← Fintype.prod_sum (fun (_ : Fin T) (S : Finset V) ↦
      if testOutcome e S = testOutcome eStar S then (μ S).toReal else 0),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsingle : (∑ S : Finset V,
        if testOutcome e S = testOutcome eStar S then (μ S).toReal else 0) ≤
      1 - 1 / (4 * (u : ℝ)) := by
    have hsplit :
        (∑ S : Finset V, if testOutcome e S = testOutcome eStar S then (μ S).toReal else 0) +
        (∑ S : Finset V, if testOutcome eStar S ≠ testOutcome e S then (μ S).toReal else 0) =
          1 := by
      rw [← Finset.sum_add_distrib]
      have hadd : ∀ S : Finset V,
          (if testOutcome e S = testOutcome eStar S then (μ S).toReal else 0) +
          (if testOutcome eStar S ≠ testOutcome e S then (μ S).toReal else 0) = (μ S).toReal := by
        intro S; by_cases h : testOutcome e S = testOutcome eStar S
        · simp [h]
        · have h' : testOutcome eStar S ≠ testOutcome e S := fun h2 ↦ h h2.symm
          simp [h, h']
      simp_rw [hadd]; exact μ.sum_toReal_eq_one
    linarith [snagt_single_test_elim_prob hu hne hcard]
  have hsingle_nn : 0 ≤ ∑ S : Finset V,
      if testOutcome e S = testOutcome eStar S then (μ S).toReal else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]
  have hexp_step : 1 - 1 / (4 * (u : ℝ)) ≤ Real.exp (-(1 / (4 * (u : ℝ)))) := by
    linarith [Real.add_one_le_exp (-(1 / (4 * (u : ℝ))))]
  rw [hprod]
  refine (pow_le_pow_left₀ hsingle_nn (hsingle.trans hexp_step) T).trans ?_
  rw [← Real.exp_nat_mul]
  exact le_of_eq (congrArg Real.exp (by ring))

private noncomputable def snagtSurvivingPrefix (𝒟 : HypergraphPrior V) (u K : ℕ) (j : Fin K)
    (eStar : Finset V) (t : ℕ) (pref : Fin t → Finset V) : Finset (Finset V) :=
  (snagtBucket 𝒟 u K j).filter fun e ↦
    ∀ s : Fin t, testOutcome e (pref s) = testOutcome eStar (pref s)

private lemma snagtSurviving_extend_eq_prefix (𝒟 : HypergraphPrior V) (u K H : ℕ) (j : Fin K)
    (eStar : Finset V) (seq : Fin H → Finset V) {k : ℕ} (hk : k ≤ H) :
    snagtSurviving 𝒟 u K (extendTestSeq seq) j k
        (fun s : Fin k ↦ testOutcome eStar (extendTestSeq seq s.val)) =
      snagtSurvivingPrefix 𝒟 u K j eStar k (fun s : Fin k ↦ seq ⟨s.val, by omega⟩) := by
  ext e
  simp only [snagtSurviving_def, snagtSurvivingPrefix, Finset.mem_filter, and_congr_right_iff]
  intro _; refine forall_congr' fun s ↦ ?_
  have hs : s.val < H := by omega
  simp [extendTestSeq_def, hs]

private lemma snagtSurvivingPrefix_mono (𝒟 : HypergraphPrior V) (u K H : ℕ) (j : Fin K)
    (eStar : Finset V) (seq : Fin H → Finset V) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ H) :
    snagtSurvivingPrefix 𝒟 u K j eStar b (fun s : Fin b ↦ seq ⟨s.val, by omega⟩) ⊆
      snagtSurvivingPrefix 𝒟 u K j eStar a (fun s : Fin a ↦ seq ⟨s.val, by omega⟩) := by
  intro e he; rw [snagtSurvivingPrefix, Finset.mem_filter] at he ⊢
  exact ⟨he.1, fun s ↦ he.2 ⟨s.val, by omega⟩⟩

private def finSplit3Equiv {H t m : ℕ} (h : t + m ≤ H) :
    Fin H ≃ (Fin t ⊕ Fin m) ⊕ Fin (H - t - m) where
  toFun k :=
    if h1 : k.val < t then Sum.inl (Sum.inl ⟨k.val, h1⟩)
    else if h2 : k.val < t + m then Sum.inl (Sum.inr ⟨k.val - t, by omega⟩)
    else Sum.inr ⟨k.val - (t + m), by omega⟩
  invFun s := match s with
    | Sum.inl (Sum.inl i) => ⟨i.val, by omega⟩
    | Sum.inl (Sum.inr j) => ⟨t + j.val, by omega⟩
    | Sum.inr k => ⟨t + m + k.val, by omega⟩
  left_inv k := by
    by_cases h1 : k.val < t
    · simp [h1]
    · by_cases h2 : k.val < t + m
      · simp only [h1, ↓reduceDIte, h2]; exact Fin.ext (by dsimp; omega)
      · simp only [h1, h2, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
  right_inv s := by
    rcases s with (i | j) | k
    · simp [i.isLt]
    · have h1 : ¬ t + j.val < t := by omega
      have h2 : t + j.val < t + m := by omega
      simp [h1, h2]
    · have h1 : ¬ t + m + k.val < t := by omega
      have h2 : ¬ t + m + k.val < t + m := by omega
      simp [h1, h2]

/-- Factoring bound for independent product `randomTestSeqPMF`: if prefix event `P` depends only
on the first `t` pools and, conditioned on `P a`, middle-slice event `Q a b` on the next `m` pools
has probability at most `B`, then `Pr[P ∧ Q] ≤ Pr[P] * B`. -/
private lemma randomTestSeqPMF_slice_bound {H t m : ℕ} (ht : t + m ≤ H)
    (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (P : (Fin t → Finset V) → Prop) (Q : (Fin t → Finset V) → (Fin m → Finset V) → Prop)
    [DecidablePred P] [∀ a, DecidablePred (Q a)]
    {B : ℝ} (hB : ∀ a, P a →
      (∑ b : Fin m → Finset V,
        if Q a b then (randomTestSeqPMF V m p hp b).toReal else 0) ≤ B) :
    let ν := randomTestSeqPMF V H p hp
    (∑ seq : Fin H → Finset V,
        if P (fun s : Fin t ↦ seq ⟨s.val, by omega⟩) ∧
            Q (fun s : Fin t ↦ seq ⟨s.val, by omega⟩)
              (fun s : Fin m ↦ seq ⟨t + s.val, by omega⟩) then
          (ν seq).toReal else 0) ≤
      (∑ seq : Fin H → Finset V,
        if P (fun s : Fin t ↦ seq ⟨s.val, by omega⟩) then (ν seq).toReal else 0) * B := by
  intro ν
  let e3 := finSplit3Equiv ht
  let equivPi : (Fin H → Finset V) ≃
      (Fin t → Finset V) × (Fin m → Finset V) × (Fin (H - t - m) → Finset V) :=
    (Equiv.arrowCongr e3 (Equiv.refl (Finset V))).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ _) (Equiv.refl _) |>.trans
          (Equiv.prodAssoc _ _ _)))
  let μ := indepInfectionPMF (fun _ : V ↦ p) (fun _ ↦ hp)
  let νt := randomTestSeqPMF V t p hp
  let νm := randomTestSeqPMF V m p hp
  let νr := randomTestSeqPMF V (H - t - m) p hp
  have hpref : ∀ a b c (s : Fin t), equivPi.symm (a, b, c) ⟨s.val, by omega⟩ = a s := by
    intro a b c s
    have hs : e3.symm (Sum.inl (Sum.inl s)) = ⟨s.val, by omega⟩ := rfl
    rw [← hs]; simp [equivPi, e3, finSplit3Equiv]
  have hmid : ∀ a b c (s : Fin m), equivPi.symm (a, b, c) ⟨t + s.val, by omega⟩ = b s := by
    intro a b c s
    have hs : e3.symm (Sum.inl (Sum.inr s)) = ⟨t + s.val, by omega⟩ := rfl
    rw [← hs]; simp [equivPi, e3, finSplit3Equiv]
  have hsuff : ∀ a b c (s : Fin (H - t - m)),
      equivPi.symm (a, b, c) (e3.symm (Sum.inr s)) = c s := fun a b c s ↦ by
    have h1 : ¬ t + m + s.val < t := by omega
    have h2 : ¬ t + m + s.val < t + m := by omega
    simp [equivPi, e3, finSplit3Equiv, h1, h2]
  have hfac : ∀ a b c,
      (ν (equivPi.symm (a, b, c))).toReal = (νt a).toReal * (νm b).toReal * (νr c).toReal := by
    intro a b c
    simp only [ν, νt, νm, νr, randomTestSeqPMF_toReal]
    have hpe := Fintype.prod_equiv e3
      (fun k ↦ (μ (equivPi.symm (a, b, c) k)).toReal)
      (fun x ↦ (μ (equivPi.symm (a, b, c) (e3.symm x))).toReal)
      (fun k ↦ by simp)
    rw [hpe]
    simp only [Fintype.prod_sum_type]
    congr 1
    · congr 1
      · exact Finset.prod_congr rfl fun s _ ↦ by
          change (μ (equivPi.symm (a, b, c) ⟨s.val, by omega⟩)).toReal = (μ (a s)).toReal
          rw [hpref a b c s]
      · exact Finset.prod_congr rfl fun s _ ↦ by
          change (μ (equivPi.symm (a, b, c) ⟨t + s.val, by omega⟩)).toReal = (μ (b s)).toReal
          rw [hmid a b c s]
    · exact Finset.prod_congr rfl fun s _ ↦ by rw [hsuff a b c s]
  have hsum_lhs :
      (∑ seq : Fin H → Finset V,
          if P (fun s : Fin t ↦ seq ⟨s.val, by omega⟩) ∧
              Q (fun s : Fin t ↦ seq ⟨s.val, by omega⟩)
                (fun s : Fin m ↦ seq ⟨t + s.val, by omega⟩) then
            (ν seq).toReal else 0) =
        ∑ a : Fin t → Finset V,
          if P a then (νt a).toReal *
            (∑ b : Fin m → Finset V, if Q a b then (νm b).toReal else 0) else 0 := by
    rw [← Fintype.sum_equiv equivPi.symm _ _ (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hc : ∀ b c,
        (if P (fun s : Fin t ↦ equivPi.symm (a, b, c) ⟨s.val, by omega⟩) ∧
            Q (fun s : Fin t ↦ equivPi.symm (a, b, c) ⟨s.val, by omega⟩)
              (fun s : Fin m ↦ equivPi.symm (a, b, c) ⟨t + s.val, by omega⟩) then
          (ν (equivPi.symm (a, b, c))).toReal else 0) =
        if P a ∧ Q a b then (νt a).toReal * (νm b).toReal * (νr c).toReal else 0 := fun b c ↦ by
      simp_rw [hpref a b c, hmid a b c, hfac a b c]
    simp_rw [hc]
    by_cases ha : P a
    · simp only [ha, true_and, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb : Q a b
      · simp only [hb, ↓reduceIte, ← Finset.mul_sum, νr.sum_toReal_eq_one, mul_one]
      · simp [hb]
    · simp [ha]
  have hsum_rhs :
      (∑ seq : Fin H → Finset V,
          if P (fun s : Fin t ↦ seq ⟨s.val, by omega⟩) then (ν seq).toReal else 0) =
        ∑ a : Fin t → Finset V, if P a then (νt a).toReal else 0 := by
    rw [← Fintype.sum_equiv equivPi.symm _ _ (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hc : ∀ b c,
        (if P (fun s : Fin t ↦ equivPi.symm (a, b, c) ⟨s.val, by omega⟩) then
          (ν (equivPi.symm (a, b, c))).toReal else 0) =
        if P a then (νt a).toReal * (νm b).toReal * (νr c).toReal else 0 := fun b c ↦ by
      simp_rw [hpref a b c, hfac a b c]
    simp_rw [hc]
    by_cases ha : P a
    · simp only [ha, ↓reduceIte]
      calc
        ∑ b, ∑ c, (νt a).toReal * (νm b).toReal * (νr c).toReal
            = ∑ b, (νt a).toReal * (νm b).toReal * (∑ c, (νr c).toReal) :=
                Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.mul_sum]
        _ = (νt a).toReal * (∑ b, (νm b).toReal) := by
                simp only [νr.sum_toReal_eq_one, mul_one, ← Finset.mul_sum]
        _ = (νt a).toReal := by rw [νm.sum_toReal_eq_one, mul_one]
    · simp [ha]
  rw [hsum_lhs, hsum_rhs, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases ha : P a
  · simp only [ha, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left (hB a ha) ENNReal.toReal_nonneg
  · simp [ha]

/-- **Non-target bucket sanity-check error bound** (`main.tex:1063, 1480-1483`): for any bucket
`j : Fin K` not containing `e*` (with `e*.card ≤ u` and `2 ≤ u`), the probability that bucket `j`
ever survives `T_s` consecutive sanity checks by horizon `H` is at most
$\exp(-T_s / (4 u))$. -/
theorem snagt_nontarget_bucket_err_le (𝒟 : HypergraphPrior V) {u : ℕ} (hu : 2 ≤ u)
    (K H T_s : ℕ) (j : Fin K) {eStar : Finset V}
    (hnot : eStar ∉ snagtBucket 𝒟 u K j) (hcard : eStar.card ≤ u) :
    let p : ℝ := 1 / (u : ℝ)
    let ν := randomTestSeqPMF V H p (snagtSamplingProb_bounds hu)
    (∑ seq : Fin H → Finset V,
        if (∃ k ≤ H, snagtSurvivedSanity 𝒟 u K T_s (extendTestSeq seq) j k
          (fun s : Fin k ↦ testOutcome eStar (extendTestSeq seq s.val))) then
          (ν seq).toReal else 0) ≤
      Real.exp (-(T_s : ℝ) / (4 * (u : ℝ))) := by
  classical
  intro p ν
  let PrefFirst (t : ℕ) (a : Fin t → Finset V) : Prop :=
    (snagtSurvivingPrefix 𝒟 u K j eStar t a).card = 1 ∧
    ∀ t' (ht' : t' < t),
      (snagtSurvivingPrefix 𝒟 u K j eStar t' (fun s : Fin t' ↦ a ⟨s.val, by omega⟩)).card ≠ 1
  let MidSurvive (t : ℕ) (a : Fin t → Finset V) (b : Fin T_s → Finset V) : Prop :=
    ∃ e ∈ snagtSurvivingPrefix 𝒟 u K j eStar t a,
      ∀ s : Fin T_s, testOutcome e (b s) = testOutcome eStar (b s)
  let validT : Finset ℕ := (Finset.range (H + 1)).filter (· + T_s ≤ H)
  have hcover : ∀ seq : Fin H → Finset V,
      (∃ k ≤ H, snagtSurvivedSanity 𝒟 u K T_s (extendTestSeq seq) j k
        (fun s : Fin k ↦ testOutcome eStar (extendTestSeq seq s.val))) →
      ∃ t ∈ validT, ∃ ht : t + T_s ≤ H,
        PrefFirst t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩) ∧
        MidSurvive t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩)
          (fun s : Fin T_s ↦ seq ⟨t + s.val, by omega⟩) := by
    intro seq ⟨k, hkH, hTk, hcard_k, hcard_prev⟩
    have hprev_eq : (snagtSurvivingPrefix 𝒟 u K j eStar (k - T_s)
        (fun s : Fin (k - T_s) ↦ seq ⟨s.val, by omega⟩)).card = 1 := by
      rw [← snagtSurviving_extend_eq_prefix 𝒟 u K H j eStar seq (k := k - T_s) (by omega)]
      exact hcard_prev
    have hk_eq : (snagtSurvivingPrefix 𝒟 u K j eStar k
        (fun s : Fin k ↦ seq ⟨s.val, by omega⟩)).card = 1 := by
      rw [← snagtSurviving_extend_eq_prefix 𝒟 u K H j eStar seq hkH]; exact hcard_k
    let hitSet : Finset ℕ := (Finset.range (H + 1)).filter fun t ↦
      ∃ ht : t ≤ H,
        (snagtSurvivingPrefix 𝒟 u K j eStar t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩)).card = 1
    have hhit_ne : hitSet.Nonempty :=
      ⟨k - T_s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hprev_eq⟩⟩⟩
    let t0 : ℕ := hitSet.min' hhit_ne
    have ht0_spec := (Finset.mem_filter.mp (Finset.min'_mem hitSet hhit_ne)).2
    have ht0_le : t0 ≤ k - T_s := Finset.min'_le hitSet (k - T_s)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hprev_eq⟩⟩)
    have ht0_add : t0 + T_s ≤ H := by omega
    refine ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht0_add⟩, ht0_add, ?_, ?_⟩
    · refine ⟨ht0_spec.2, fun t' ht' hcard' ↦ ?_⟩
      have hle' := Finset.min'_le hitSet t'
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hcard'⟩⟩)
      omega
    · obtain ⟨e', he'⟩ := Finset.card_eq_one.mp hk_eq
      have he'_mem : e' ∈ snagtSurvivingPrefix 𝒟 u K j eStar k
          (fun s : Fin k ↦ seq ⟨s.val, by omega⟩) := by rw [he']; simp
      have he'_t0 := snagtSurvivingPrefix_mono 𝒟 u K H j eStar seq (a := t0) (b := k)
        (by omega) hkH he'_mem
      refine ⟨e', he'_t0, fun s ↦ (Finset.mem_filter.mp he'_mem).2 ⟨t0 + s.val, by omega⟩⟩
  have hsum_le :
      (∑ seq : Fin H → Finset V,
          if (∃ k ≤ H, snagtSurvivedSanity 𝒟 u K T_s (extendTestSeq seq) j k
            (fun s : Fin k ↦ testOutcome eStar (extendTestSeq seq s.val))) then
            (ν seq).toReal else 0) ≤
        ∑ t ∈ validT, ∑ seq : Fin H → Finset V,
          if (∃ ht : t + T_s ≤ H,
              PrefFirst t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩) ∧
              MidSurvive t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩)
                (fun s : Fin T_s ↦ seq ⟨t + s.val, by omega⟩)) then
            (ν seq).toReal else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun seq _ ↦ ?_
    by_cases hex : ∃ k ≤ H, snagtSurvivedSanity 𝒟 u K T_s (extendTestSeq seq) j k
        (fun s : Fin k ↦ testOutcome eStar (extendTestSeq seq s.val))
    · simp only [hex, ↓reduceIte]
      obtain ⟨t, ht_mem, ht_le, hpf, hms⟩ := hcover seq hex
      have h1 : (ν seq).toReal =
          if (∃ ht : t + T_s ≤ H,
              PrefFirst t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩) ∧
              MidSurvive t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩)
                (fun s : Fin T_s ↦ seq ⟨t + s.val, by omega⟩)) then (ν seq).toReal else 0 := by
        simp [ht_le, hpf, hms]
      calc
        (ν seq).toReal =
            if (∃ ht : t + T_s ≤ H,
                PrefFirst t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩) ∧
                MidSurvive t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩)
                  (fun s : Fin T_s ↦ seq ⟨t + s.val, by omega⟩)) then (ν seq).toReal else 0 := h1
        _ ≤ ∑ x ∈ validT,
              if (∃ ht : x + T_s ≤ H,
                  PrefFirst x (fun s : Fin x ↦ seq ⟨s.val, by omega⟩) ∧
                  MidSurvive x (fun s : Fin x ↦ seq ⟨s.val, by omega⟩)
                    (fun s : Fin T_s ↦ seq ⟨x + s.val, by omega⟩)) then (ν seq).toReal else 0 :=
            Finset.single_le_sum
              (f := fun x ↦
                if (∃ ht : x + T_s ≤ H,
                    PrefFirst x (fun s : Fin x ↦ seq ⟨s.val, by omega⟩) ∧
                    MidSurvive x (fun s : Fin x ↦ seq ⟨s.val, by omega⟩)
                      (fun s : Fin T_s ↦ seq ⟨x + s.val, by omega⟩)) then (ν seq).toReal else 0)
              (fun _ _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]) ht_mem
    · simp only [hex, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]
  have hterm_le : ∀ t ∈ validT,
      (∑ seq : Fin H → Finset V,
          if (∃ ht : t + T_s ≤ H,
              PrefFirst t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩) ∧
              MidSurvive t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩)
                (fun s : Fin T_s ↦ seq ⟨t + s.val, by omega⟩)) then
            (ν seq).toReal else 0) ≤
        (∑ seq : Fin H → Finset V,
          if (∃ ht : t ≤ H, PrefFirst t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩)) then
            (ν seq).toReal else 0) * Real.exp (-(T_s : ℝ) / (4 * (u : ℝ))) := by
    intro t ht_mem
    have ht : t + T_s ≤ H := (Finset.mem_filter.mp ht_mem).2
    have hsb := randomTestSeqPMF_slice_bound ht p (snagtSamplingProb_bounds hu)
      (PrefFirst t) (MidSurvive t) (B := Real.exp (-(T_s : ℝ) / (4 * (u : ℝ)))) fun a ha ↦ by
      obtain ⟨e_u, he_u⟩ := Finset.card_eq_one.mp ha.1
      have he_u_mem : e_u ∈ snagtBucket 𝒟 u K j :=
        (Finset.mem_filter.mp
          (by rw [he_u]; simp : e_u ∈ snagtSurvivingPrefix 𝒟 u K j eStar t a)).1
      have he_u_ne : eStar ≠ e_u := fun h ↦ hnot (h ▸ he_u_mem)
      have hcongr : ∑ b : Fin T_s → Finset V,
          (if MidSurvive t a b then
            (randomTestSeqPMF V T_s p (snagtSamplingProb_bounds hu) b).toReal else 0) =
          ∑ b : Fin T_s → Finset V,
            if (∀ s : Fin T_s, testOutcome e_u (b s) = testOutcome eStar (b s)) then
              (randomTestSeqPMF V T_s p (snagtSamplingProb_bounds hu) b).toReal else 0 := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hiff : MidSurvive t a b ↔
            ∀ s : Fin T_s, testOutcome e_u (b s) = testOutcome eStar (b s) := by
          simp [MidSurvive, he_u]
        simp [hiff]
      rw [hcongr]
      exact snagt_survive_prob_le hu T_s he_u_ne hcard
    have h1 : ∀ seq : Fin H → Finset V,
        (if (∃ ht : t + T_s ≤ H, PrefFirst t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩) ∧
            MidSurvive t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩)
              (fun s : Fin T_s ↦ seq ⟨t + s.val, by omega⟩)) then (ν seq).toReal else 0) =
        if PrefFirst t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩) ∧
            MidSurvive t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩)
              (fun s : Fin T_s ↦ seq ⟨t + s.val, by omega⟩) then (ν seq).toReal else 0 := fun seq ↦
      by simp [ht]
    have h2 : ∀ seq : Fin H → Finset V,
        (if (∃ ht : t ≤ H, PrefFirst t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩)) then
          (ν seq).toReal else 0) =
        if PrefFirst t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩) then (ν seq).toReal else 0 := by
      intro seq
      have ht' : t ≤ H := by omega
      by_cases hp : PrefFirst t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩) <;> simp [ht', hp]
    simp_rw [h1, h2]
    exact hsb
  have hdisj_sum :
      (∑ t ∈ validT, ∑ seq : Fin H → Finset V,
          if (∃ ht : t ≤ H, PrefFirst t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩)) then
            (ν seq).toReal else 0) ≤ 1 := by
    rw [Finset.sum_comm, ← ν.sum_toReal_eq_one]
    refine Finset.sum_le_sum fun seq _ ↦ ?_
    by_cases hex : ∃ t ∈ validT, ∃ ht : t ≤ H,
        PrefFirst t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩)
    · obtain ⟨t0, ht0_mem, ht0_le, hpf0⟩ := hex
      have huniq : ∀ t ∈ validT, t ≠ t0 →
          (if (∃ ht : t ≤ H, PrefFirst t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩)) then
            (ν seq).toReal else 0) = 0 := by
        intro t _ hne
        rw [ite_eq_right_iff]
        rintro ⟨_, hpf⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact False.elim (hpf0.2 t hlt hpf.1)
        · exact False.elim (hpf.2 t0 hgt hpf0.1)
      rw [Finset.sum_eq_single t0 huniq (fun h ↦ absurd ht0_mem h)]
      simp [ht0_le, hpf0]
    · push Not at hex
      have h0 : (∑ t ∈ validT,
          if (∃ ht : t ≤ H, PrefFirst t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩)) then
            (ν seq).toReal else 0) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          rw [ite_eq_right_iff]
          rintro ⟨ht', hpf⟩
          exact False.elim (hex t ht ht' hpf)
      rw [h0]; exact ENNReal.toReal_nonneg
  calc
    (∑ seq : Fin H → Finset V,
        if (∃ k ≤ H, snagtSurvivedSanity 𝒟 u K T_s (extendTestSeq seq) j k
          (fun s : Fin k ↦ testOutcome eStar (extendTestSeq seq s.val))) then
          (ν seq).toReal else 0)
        ≤ ∑ t ∈ validT,
            (∑ seq : Fin H → Finset V,
              if (∃ ht : t ≤ H, PrefFirst t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩)) then
                (ν seq).toReal else 0) * Real.exp (-(T_s : ℝ) / (4 * (u : ℝ))) :=
          hsum_le.trans (Finset.sum_le_sum fun t ht ↦ hterm_le t ht)
    _ = (∑ t ∈ validT, ∑ seq : Fin H → Finset V,
          if (∃ ht : t ≤ H, PrefFirst t (fun s : Fin t ↦ seq ⟨s.val, by omega⟩)) then
            (ν seq).toReal else 0) * Real.exp (-(T_s : ℝ) / (4 * (u : ℝ))) := by
          rw [← Finset.sum_mul]
    _ ≤ 1 * Real.exp (-(T_s : ℝ) / (4 * (u : ℝ))) :=
          mul_le_mul_of_nonneg_right hdisj_sum (Real.exp_pos _).le
    _ = Real.exp (-(T_s : ℝ) / (4 * (u : ℝ))) := one_mul _

/-- **Target-bucket condensation bound** (`main.tex:1060, 1475-1476`): if `e* ∈ snagtBucket 𝒟 u K i`
and `T_i ≤ H`, then the probability that bucket `i` has not shrunk to `{e*}` after `T_i` random
tests is at most $(|E_i| - 1) \exp(-T_i / (4 u))$. -/
theorem snagt_target_bucket_condense_err_le (𝒟 : HypergraphPrior V) {u : ℕ} (hu : 2 ≤ u)
    (K H T_i : ℕ) (hTH : T_i ≤ H) (i : Fin K) {eStar : Finset V}
    (heStar : eStar ∈ snagtBucket 𝒟 u K i) :
    let p : ℝ := 1 / (u : ℝ)
    let ν := randomTestSeqPMF V H p (snagtSamplingProb_bounds hu)
    (∑ seq : Fin H → Finset V,
        if (snagtSurviving 𝒟 u K (extendTestSeq seq) i T_i
          (fun s : Fin T_i ↦ testOutcome eStar (extendTestSeq seq s.val))).card ≠ 1 then
          (ν seq).toReal else 0) ≤
      (((snagtBucket 𝒟 u K i).card - 1 : ℕ) : ℝ) * Real.exp (-(T_i : ℝ) / (4 * (u : ℝ))) := by
  classical
  intro p ν
  have hcardStar : eStar.card ≤ u := le_of_lt ((mem_snagtBucket 𝒟 u K i eStar).mp heStar).1
  let others : Finset (Finset V) := (snagtBucket 𝒟 u K i).erase eStar
  have hunion :
      (∑ seq : Fin H → Finset V,
          if (snagtSurviving 𝒟 u K (extendTestSeq seq) i T_i
            (fun s : Fin T_i ↦ testOutcome eStar (extendTestSeq seq s.val))).card ≠ 1 then
            (ν seq).toReal else 0) ≤
        ∑ e ∈ others, ∑ seq : Fin H → Finset V,
          if (∀ s : Fin T_i, testOutcome e (seq ⟨s.val, by omega⟩) =
              testOutcome eStar (seq ⟨s.val, by omega⟩)) then (ν seq).toReal else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun seq _ ↦ ?_
    by_cases hne1 : (snagtSurviving 𝒟 u K (extendTestSeq seq) i T_i
        (fun s : Fin T_i ↦ testOutcome eStar (extendTestSeq seq s.val))).card ≠ 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hne1 h]
      have heStar_in : eStar ∈ snagtSurviving 𝒟 u K (extendTestSeq seq) i T_i
          (fun s : Fin T_i ↦ testOutcome eStar (extendTestSeq seq s.val)) := by
        rw [snagtSurviving_def]; exact Finset.mem_filter.mpr ⟨heStar, fun _ ↦ rfl⟩
      have hgt1 : 1 < (snagtSurviving 𝒟 u K (extendTestSeq seq) i T_i
          (fun s : Fin T_i ↦ testOutcome eStar (extendTestSeq seq s.val))).card := by
        have hpos := Finset.one_le_card.mpr ⟨eStar, heStar_in⟩; omega
      obtain ⟨e, he_in, he_ne⟩ := Finset.exists_mem_ne hgt1 eStar
      rw [snagtSurviving_def, Finset.mem_filter] at he_in
      have he_agree : ∀ s : Fin T_i,
          testOutcome e (seq ⟨s.val, by omega⟩) = testOutcome eStar (seq ⟨s.val, by omega⟩) := by
        intro s; have hlt : s.val < H := by omega
        simpa [extendTestSeq_def, hlt] using he_in.2 s
      have he_mem : e ∈ others := Finset.mem_erase.mpr ⟨he_ne, he_in.1⟩
      calc
        (ν seq).toReal =
            if (∀ s : Fin T_i, testOutcome e (seq ⟨s.val, by omega⟩) =
              testOutcome eStar (seq ⟨s.val, by omega⟩)) then (ν seq).toReal else 0 := by
            simp [he_agree]
        _ ≤ ∑ e' ∈ others,
              if (∀ s : Fin T_i, testOutcome e' (seq ⟨s.val, by omega⟩) =
                testOutcome eStar (seq ⟨s.val, by omega⟩)) then (ν seq).toReal else 0 :=
            Finset.single_le_sum
              (f := fun e' ↦
                if (∀ s : Fin T_i, testOutcome e' (seq ⟨s.val, by omega⟩) =
                  testOutcome eStar (seq ⟨s.val, by omega⟩)) then (ν seq).toReal else 0)
              (fun _ _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]) he_mem
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]
  have hsingle_e : ∀ e ∈ others,
      (∑ seq : Fin H → Finset V,
          if (∀ s : Fin T_i, testOutcome e (seq ⟨s.val, by omega⟩) =
              testOutcome eStar (seq ⟨s.val, by omega⟩)) then (ν seq).toReal else 0) ≤
        Real.exp (-(T_i : ℝ) / (4 * (u : ℝ))) := by
    intro e he
    have hsb := randomTestSeqPMF_slice_bound (H := H) (t := 0) (m := T_i) (by omega)
      p (snagtSamplingProb_bounds hu) (fun _ ↦ True)
      (fun _ b ↦ ∀ s : Fin T_i, testOutcome e (b s) = testOutcome eStar (b s))
      (fun _ _ ↦ snagt_survive_prob_le hu T_i (Finset.mem_erase.mp he).1.symm hcardStar)
    have hsb' : (∑ seq : Fin H → Finset V,
        if (∀ s : Fin T_i, testOutcome e (seq ⟨s.val, by omega⟩) =
            testOutcome eStar (seq ⟨s.val, by omega⟩)) then (ν seq).toReal else 0) ≤
        (∑ seq : Fin H → Finset V, (ν seq).toReal) * Real.exp (-(T_i : ℝ) / (4 * (u : ℝ))) := by
      simpa only [true_and, zero_add, ↓reduceIte] using hsb
    rwa [ν.sum_toReal_eq_one, one_mul] at hsb'
  calc
    (∑ seq : Fin H → Finset V,
        if (snagtSurviving 𝒟 u K (extendTestSeq seq) i T_i
          (fun s : Fin T_i ↦ testOutcome eStar (extendTestSeq seq s.val))).card ≠ 1 then
          (ν seq).toReal else 0)
        ≤ ∑ _e ∈ others, Real.exp (-(T_i : ℝ) / (4 * (u : ℝ))) :=
          hunion.trans (Finset.sum_le_sum fun e he ↦ hsingle_e e he)
    _ = (((snagtBucket 𝒟 u K i).card - 1 : ℕ) : ℝ) * Real.exp (-(T_i : ℝ) / (4 * (u : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem heStar]

omit [Fintype V] [DecidableEq V] in
private lemma snagt_decode_congr (S : SNAGTAlgorithm V) (y : Finset V → Bool) {m n : ℕ}
    (h : m = n) :
    S.decode m (fun s ↦ y (S.tests s.val)) = S.decode n (fun s ↦ y (S.tests s.val)) := by
  subst h; rfl

omit [Fintype V] [DecidableEq V] in
private lemma snagt_stop_congr (S : SNAGTAlgorithm V) (y : Finset V → Bool) {m n : ℕ}
    (h : m = n) :
    S.stop m (fun s ↦ y (S.tests s.val)) = S.stop n (fun s ↦ y (S.tests s.val)) := by
  subst h; rfl

omit [Fintype V] [DecidableEq V] in
private lemma snagt_toDTreeFrom_spec (S : SNAGTAlgorithm V) (y : Finset V → Bool) :
    ∀ (rem k : ℕ),
      let c := (S.toDTreeFrom rem k (fun s ↦ y (S.tests s.val))).cost y
      c ≤ rem ∧
      (S.toDTreeFrom rem k (fun s ↦ y (S.tests s.val))).eval y =
        S.decode (k + c) (fun s ↦ y (S.tests s.val)) ∧
      (∀ t, k ≤ t → t < k + c → S.stop t (fun s ↦ y (S.tests s.val)) = false) ∧
      (c < rem → S.stop (k + c) (fun s ↦ y (S.tests s.val)) = true)
  | 0, k => by
      dsimp only
      rw [SemiNonAdaptiveGroupTest.cost_toDTreeFrom_zero,
        SemiNonAdaptiveGroupTest.eval_toDTreeFrom_zero]
      exact ⟨le_rfl, rfl, fun _ h1 h2 ↦ by omega, fun h ↦ by omega⟩
  | rem + 1, k => by
      dsimp only
      set c := (S.toDTreeFrom (rem + 1) k (fun s ↦ y (S.tests s.val))).cost y
      have hcost := SemiNonAdaptiveGroupTest.cost_toDTreeFrom_succ S rem k
        (fun s ↦ y (S.tests s.val)) y
      have hev := SemiNonAdaptiveGroupTest.eval_toDTreeFrom_succ S rem k
        (fun s ↦ y (S.tests s.val)) y
      have hsnoc : Fin.snoc (fun s : Fin k ↦ y (S.tests s.val)) (y (S.tests k)) =
          fun s : Fin (k + 1) ↦ y (S.tests s.val) := by
        ext s; refine Fin.lastCases ?_ (fun i ↦ ?_) s <;> simp
      by_cases hstop : S.stop k (fun s ↦ y (S.tests s.val)) = true
      · have hc0 : c = 0 := hcost.trans (ite_eq_left_iff.mpr fun h ↦ absurd hstop h)
        have hev0 := hev.trans (ite_eq_left_iff.mpr fun h ↦ absurd hstop h)
        exact ⟨by omega, hev0.trans (snagt_decode_congr S y (by omega)),
          fun _ h1 h2 ↦ by omega, fun _ ↦ (snagt_stop_congr S y (by omega)).trans hstop⟩
      · have hc1 : c = (S.toDTreeFrom rem (k + 1) (fun s ↦ y (S.tests s.val))).cost y + 1 := by
          dsimp only [c]; rw [hcost, ite_eq_right_iff.mpr fun h ↦ absurd h hstop, hsnoc]
        have hev1 : (S.toDTreeFrom (rem + 1) k (fun s ↦ y (S.tests s.val))).eval y =
            (S.toDTreeFrom rem (k + 1) (fun s ↦ y (S.tests s.val))).eval y := by
          rw [hev, ite_eq_right_iff.mpr fun h ↦ absurd h hstop, hsnoc]
        rcases snagt_toDTreeFrom_spec S y rem (k + 1) with ⟨hc_le, heval, hno, hhit⟩
        refine ⟨by omega, (hev1.trans heval).trans (snagt_decode_congr S y (by omega)), ?_,
          fun hlt ↦ (snagt_stop_congr S y (by omega)).trans (hhit (by omega))⟩
        intro t ht1 ht2
        by_cases htk : t = k
        · subst htk; exact Bool.eq_false_iff.mpr hstop
        · exact hno t (by omega) (by omega)

/-- Deterministic good-event guarantee for `snagtBucketAlgo`: if target edge `e*` belongs to
bucket `i`, `T_i + T_s ≤ H`, and bucket `i` has condensed to a singleton after `T_i` tests, then
the algorithm stops within `T_i + T_s` tests and recovers `e*` whenever no non-target bucket
survives `T_s` sanity checks. -/
theorem snagtBucketAlgo_good_eval_cost (𝒟 : HypergraphPrior V) (u K H T_s T_i : ℕ)
    (hTH : T_i + T_s ≤ H) (tests : ℕ → Finset V) (i : Fin K) {eStar : Finset V}
    (heStar : eStar ∈ snagtBucket 𝒟 u K i)
    (hcond : (snagtSurviving 𝒟 u K tests i T_i
      (fun s : Fin T_i ↦ testOutcome eStar (tests s.val))).card = 1) :
    let S := snagtBucketAlgo 𝒟 u K H T_s tests
    hypergraphCost S.toDTree eStar ≤ T_i + T_s ∧
    ((∀ j : Fin K, j ≠ i → ∀ k ≤ H,
        ¬ snagtSurvivedSanity 𝒟 u K T_s tests j k
          (fun s : Fin k ↦ testOutcome eStar (tests s.val))) →
      hypergraphEval S.toDTree eStar = eStar) := by
  intro S
  let y := groupOracle (edgeIndicator eStar)
  rcases snagt_toDTreeFrom_spec S y H 0 with ⟨hc_le, heval, hno, hhit⟩
  set c := hypergraphCost S.toDTree eStar
  have hc_eq : c = (S.toDTreeFrom H 0 (fun s : Fin 0 ↦ y (S.tests s.val))).cost y := by
    dsimp only [c, y]; rw [hypergraphCost_def, SemiNonAdaptiveGroupTest.toDTree_def,
      snagtBucketAlgo_horizon]; congr 1; congr 1; ext s; exact Fin.elim0 s
  have hev_eq : hypergraphEval S.toDTree eStar =
      (S.toDTreeFrom H 0 (fun s : Fin 0 ↦ y (S.tests s.val))).eval y := by
    dsimp only [y]; rw [hypergraphEval_def, SemiNonAdaptiveGroupTest.toDTree_def,
      snagtBucketAlgo_horizon]; congr 1; congr 1; ext s; exact Fin.elim0 s
  let hist : (m : ℕ) → Fin m → Bool := fun m s ↦ testOutcome eStar (tests s.val)
  have hcard_ge : ∀ k ≥ T_i, (snagtSurviving 𝒟 u K tests i k (hist k)).card = 1 := fun k hk ↦ by
    have hsub : snagtSurviving 𝒟 u K tests i k (hist k) ⊆
        snagtSurviving 𝒟 u K tests i T_i (hist T_i) := fun e he ↦ by
      rw [snagtSurviving_def, Finset.mem_filter] at he ⊢
      exact ⟨he.1, fun s ↦ he.2 ⟨s.val, by omega⟩⟩
    have h1 : 1 ≤ (snagtSurviving 𝒟 u K tests i k (hist k)).card :=
      Finset.one_le_card.mpr
        ⟨eStar, by rw [snagtSurviving_def]; exact Finset.mem_filter.mpr ⟨heStar, fun _ ↦ rfl⟩⟩
    have h2 : (snagtSurviving 𝒟 u K tests i k (hist k)).card ≤ 1 :=
      (Finset.card_le_card hsub).trans hcond.le
    omega
  have hsanity_k0 : snagtSurvivedSanity 𝒟 u K T_s tests i (T_i + T_s) (hist (T_i + T_s)) := by
    refine ⟨by omega, hcard_ge (T_i + T_s) (by omega), ?_⟩
    have hset : snagtSurviving 𝒟 u K tests i (T_i + T_s - T_s)
          (fun j ↦ hist (T_i + T_s) ⟨j.val, by omega⟩) =
        snagtSurviving 𝒟 u K tests i T_i (fun s : Fin T_i ↦ testOutcome eStar (tests s.val)) := by
      ext e; simp only [snagtSurviving_def, Finset.mem_filter, and_congr_right_iff]; intro _
      exact ⟨fun h s ↦ h ⟨s.val, by omega⟩, fun h s ↦ h ⟨s.val, by omega⟩⟩
    rw [hset]; exact hcond
  have hstop_k0 : S.stop (T_i + T_s) (hist (T_i + T_s)) = true :=
    decide_eq_true ⟨i, hsanity_k0⟩
  have hc_le_k0 : c ≤ T_i + T_s := by
    by_contra hgt
    have hf := hno (T_i + T_s) (Nat.zero_le _) (by omega)
    change S.stop (T_i + T_s) (hist (T_i + T_s)) = false at hf
    rw [hstop_k0] at hf; exact Bool.false_ne_true hf.symm
  refine ⟨hc_le_k0, fun hother ↦ ?_⟩
  have hstop_c : S.stop c (hist c) = true := by
    by_cases heq_c : c = T_i + T_s
    · rw [heq_c]; exact hstop_k0
    · exact (snagt_stop_congr S y (by omega : c = 0 + _)).trans (hhit (by omega))
  have hex_c : ∃ j : Fin K, snagtSurvivedSanity 𝒟 u K T_s tests j c (hist c) :=
    of_decide_eq_true hstop_c
  rw [hev_eq, heval, snagt_decode_congr S y (by omega : 0 + _ = c)]
  change S.decode c (hist c) = eStar
  dsimp only [S, snagtBucketAlgo]; rw [dite_eq_left hex_c]
  set j := Classical.choose hex_c
  have hj := Classical.choose_spec hex_c
  have hji : j = i := by by_contra hne; exact hother j hne c (by omega) hj
  have he_uniq := Classical.choose_spec (Finset.card_eq_one.mp hj.2.1)
  have hmem_eStar : eStar ∈ snagtSurviving 𝒟 u K tests j c (hist c) := by
    rw [hji, snagtSurviving_def]; exact Finset.mem_filter.mpr ⟨heStar, fun _ ↦ rfl⟩
  rw [he_uniq, Finset.mem_singleton] at hmem_eStar; exact hmem_eStar.symm

end SNAGTProbBounds

end Papers.arxiv_2412_17751
