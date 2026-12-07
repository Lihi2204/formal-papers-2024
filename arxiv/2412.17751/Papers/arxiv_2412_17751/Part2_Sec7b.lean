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

public import Papers.arxiv_2412_17751.Part2_Sec7

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section 7 and Appendix C (Assembly): Theorem 7.1 (NATAS), $d$-Regular Corollary, and Witness

Completes the formalization of Section 7 (`sec:nonadapt`, `main.tex:1049-1121`) and Appendix C
(`app:proof7`, `main.tex:1464-1508`) of Hesam Nikpey, Saswati Sarkar, and Shirin Saeedi Bidokhti,
*"Group Testing with General Correlation Using Hypergraphs"* (`arXiv:2412.17751v2`):

1. **Finite-sample Theorem 7.1** (`theorem_NATAS_finite`): explicit non-asymptotic bounds on both
   error probability and expected test count of `natasRandomizedSNAGT`.
2. **Asymptotic Theorem 7.1** (`theorem_NATAS`, `theorem:NATAS`, `main.tex:1118-1120` &
   `main.tex:1464-1508`): vanishing error probability and $O(u H(X) + u \log n)$ expected tests for
   any hypergraph sequence with $\Pr(|e^*| \ge u) = o(1 / n)$ and $u \ge 2$, using an explicit
   horizon $H \le 4 u n$.
3. **$d$-regular hypergraph corollary** (`theorem_NATAS_regular`, `main.tex:1049-1117`):
   specialization to $d$-regular hypergraphs yielding $O(d H(X) + d \log n)$ expected tests and
   vanishing error probability.
4. **Non-vacuity witness** (`part2_sec7_nonvacuity_witness`): joint concrete instantiation of
   Claim 7.2, the adaptive vs. non-adaptive gap, and finite-sample Theorem 7.1 on `nestedPrior 4`
   and `fig1Prior`.

All proofs use only standard Lean axioms.
-/

public section

open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2412_17751

open ProbabilityTheory InformationTheory QueryComplexity Filter

/-! ### Finite-Sample NATAS Bounds -/

section FiniteNATAS

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_outside_snagtBuckets_le (𝒟 : HypergraphPrior V) (u K : ℕ) :
    ∑ e ∈ Finset.univ \ Finset.univ.biUnion (snagtBucket 𝒟 u K), (𝒟 e).toReal ≤
      largeEdgeTailProb 𝒟 u + (2 : ℝ) ^ (Fintype.card V) / (2 : ℝ) ^ K := by
  have hpoint : ∀ e ∈ Finset.univ \ Finset.univ.biUnion (snagtBucket 𝒟 u K),
      (𝒟 e).toReal ≤ (if u ≤ e.card then (𝒟 e).toReal else 0) + (2 : ℝ) ^ (-(K : ℤ)) := by
    intro e he
    have hnot : e ∉ Finset.univ.biUnion (snagtBucket 𝒟 u K) := (Finset.mem_sdiff.mp he).2
    by_cases hcard : u ≤ e.card
    · simp only [hcard, ↓reduceIte]
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(K : ℤ)) by positivity]
    · simp only [hcard, ↓reduceIte, zero_add]
      by_contra hgt
      push Not at hgt
      obtain ⟨i, hi⟩ := exists_mem_snagtBucket 𝒟 u K (Nat.lt_of_not_le hcard) hgt
      exact hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
  have hnn : ∀ e : Finset V,
      0 ≤ (if u ≤ e.card then (𝒟 e).toReal else 0) + (2 : ℝ) ^ (-(K : ℤ)) := fun e ↦
    add_nonneg (by split_ifs <;> simp [ENNReal.toReal_nonneg]) (by positivity)
  calc
    ∑ e ∈ Finset.univ \ Finset.univ.biUnion (snagtBucket 𝒟 u K), (𝒟 e).toReal
        ≤ ∑ e ∈ Finset.univ \ Finset.univ.biUnion (snagtBucket 𝒟 u K),
            ((if u ≤ e.card then (𝒟 e).toReal else 0) + (2 : ℝ) ^ (-(K : ℤ))) :=
          Finset.sum_le_sum hpoint
    _ ≤ ∑ e : Finset V,
          ((if u ≤ e.card then (𝒟 e).toReal else 0) + (2 : ℝ) ^ (-(K : ℤ))) :=
          Finset.sum_le_univ_sum_of_nonneg hnn
    _ = largeEdgeTailProb 𝒟 u + ∑ _e : Finset V, (2 : ℝ) ^ (-(K : ℤ)) := by
          rw [Finset.sum_add_distrib, largeEdgeTailProb_def]
    _ = largeEdgeTailProb 𝒟 u + (2 : ℝ) ^ (Fintype.card V) / (2 : ℝ) ^ K := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast, div_eq_mul_inv]

omit [DecidableEq V] in
private lemma sum_snagtBuckets_le_one (𝒟 : HypergraphPrior V) (u K : ℕ) :
    ∑ i : Fin K, ∑ e ∈ snagtBucket 𝒟 u K i, (𝒟 e).toReal ≤ 1 := by
  classical
  calc
    ∑ i : Fin K, ∑ e ∈ snagtBucket 𝒟 u K i, (𝒟 e).toReal
        = ∑ e ∈ Finset.univ.biUnion (snagtBucket 𝒟 u K), (𝒟 e).toReal :=
          (Finset.sum_biUnion fun i _ j _ hij ↦ snagtBucket_disjoint 𝒟 u K hij).symm
    _ ≤ ∑ e : Finset V, (𝒟 e).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
    _ = 1 := 𝒟.sum_toReal_eq_one

private lemma natas_bucket_edge_err_le (𝒟 : HypergraphPrior V) {u : ℕ} (hu : 2 ≤ u)
    (K H T_s : ℕ) (T_i : Fin K → ℕ) (hTH : ∀ i, T_i i + T_s ≤ H)
    (i : Fin K) {e : Finset V} (he : e ∈ snagtBucket 𝒟 u K i) :
    let ν := randomTestSeqPMF V H (1 / (u : ℝ)) (snagtSamplingProb_bounds hu)
    (∑ seq : Fin H → Finset V,
        if hypergraphEval (snagtBucketAlgo 𝒟 u K H T_s (extendTestSeq seq)).toDTree e = e then
          0
        else (ν seq).toReal) ≤
      (((snagtBucket 𝒟 u K i).card - 1 : ℕ) : ℝ) * Real.exp (-(T_i i : ℝ) / (4 * (u : ℝ))) +
        (K : ℝ) * Real.exp (-(T_s : ℝ) / (4 * (u : ℝ))) := by
  classical
  intro ν
  have hcard_le : e.card ≤ u := le_of_lt ((mem_snagtBucket 𝒟 u K i e).mp he).1
  have hpoint : ∀ seq : Fin H → Finset V,
      (if hypergraphEval (snagtBucketAlgo 𝒟 u K H T_s (extendTestSeq seq)).toDTree e = e then
          0
        else (ν seq).toReal) ≤
      (if (snagtSurviving 𝒟 u K (extendTestSeq seq) i (T_i i)
          (fun s : Fin (T_i i) ↦ testOutcome e (extendTestSeq seq s.val))).card ≠ 1 then
        (ν seq).toReal else 0) +
      ∑ j : Fin K,
        if j ≠ i ∧ ∃ k ≤ H, snagtSurvivedSanity 𝒟 u K T_s (extendTestSeq seq) j k
            (fun s : Fin k ↦ testOutcome e (extendTestSeq seq s.val)) then
          (ν seq).toReal else 0 := by
    intro seq
    have hnn1 : 0 ≤ if (snagtSurviving 𝒟 u K (extendTestSeq seq) i (T_i i)
        (fun s : Fin (T_i i) ↦ testOutcome e (extendTestSeq seq s.val))).card ≠ 1 then
      (ν seq).toReal else 0 := by split_ifs <;> simp [ENNReal.toReal_nonneg]
    have hnn2 : 0 ≤ ∑ j : Fin K,
        if j ≠ i ∧ ∃ k ≤ H, snagtSurvivedSanity 𝒟 u K T_s (extendTestSeq seq) j k
            (fun s : Fin k ↦ testOutcome e (extendTestSeq seq s.val)) then
          (ν seq).toReal else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]
    by_cases heq : hypergraphEval (snagtBucketAlgo 𝒟 u K H T_s (extendTestSeq seq)).toDTree e = e
    · simp only [heq, ↓reduceIte]; linarith
    · simp only [heq, ↓reduceIte]
      by_cases hcond : (snagtSurviving 𝒟 u K (extendTestSeq seq) i (T_i i)
          (fun s : Fin (T_i i) ↦ testOutcome e (extendTestSeq seq s.val))).card = 1
      · have hgood := (snagtBucketAlgo_good_eval_cost 𝒟 u K H T_s (T_i i) (hTH i)
            (extendTestSeq seq) i he hcond).2
        have hex : ∃ j : Fin K, j ≠ i ∧ ∃ k ≤ H,
            snagtSurvivedSanity 𝒟 u K T_s (extendTestSeq seq) j k
              (fun s : Fin k ↦ testOutcome e (extendTestSeq seq s.val)) := by
          by_contra hall
          push Not at hall
          exact heq (hgood hall)
        obtain ⟨j₀, hj₀_ne, hj₀_ex⟩ := hex
        have hterm : (ν seq).toReal ≤ ∑ j : Fin K,
            if j ≠ i ∧ ∃ k ≤ H, snagtSurvivedSanity 𝒟 u K T_s (extendTestSeq seq) j k
                (fun s : Fin k ↦ testOutcome e (extendTestSeq seq s.val)) then
              (ν seq).toReal else 0 := by
          calc
            (ν seq).toReal =
                if j₀ ≠ i ∧ ∃ k ≤ H, snagtSurvivedSanity 𝒟 u K T_s (extendTestSeq seq) j₀ k
                    (fun s : Fin k ↦ testOutcome e (extendTestSeq seq s.val)) then
                  (ν seq).toReal else 0 :=
              (ite_eq_left_iff.mpr fun h ↦ absurd ⟨hj₀_ne, hj₀_ex⟩ h).symm
            _ ≤ _ := Finset.single_le_sum
                (f := fun j : Fin K ↦
                  if j ≠ i ∧ ∃ k ≤ H, snagtSurvivedSanity 𝒟 u K T_s (extendTestSeq seq) j k
                      (fun s : Fin k ↦ testOutcome e (extendTestSeq seq s.val)) then
                    (ν seq).toReal else 0)
                (fun _ _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]) (Finset.mem_univ j₀)
        linarith
      · have h1 : (if (snagtSurviving 𝒟 u K (extendTestSeq seq) i (T_i i)
            (fun s : Fin (T_i i) ↦ testOutcome e (extendTestSeq seq s.val))).card ≠ 1 then
          (ν seq).toReal else 0) = (ν seq).toReal := by simp [hcond]
        linarith
  have hsum_j :
      (∑ j : Fin K, ∑ seq : Fin H → Finset V,
          if j ≠ i ∧ ∃ k ≤ H, snagtSurvivedSanity 𝒟 u K T_s (extendTestSeq seq) j k
              (fun s : Fin k ↦ testOutcome e (extendTestSeq seq s.val)) then
            (ν seq).toReal else 0) ≤
        (K : ℝ) * Real.exp (-(T_s : ℝ) / (4 * (u : ℝ))) := by
    calc
      (∑ j : Fin K, ∑ seq : Fin H → Finset V,
          if j ≠ i ∧ ∃ k ≤ H, snagtSurvivedSanity 𝒟 u K T_s (extendTestSeq seq) j k
              (fun s : Fin k ↦ testOutcome e (extendTestSeq seq s.val)) then
            (ν seq).toReal else 0)
          ≤ ∑ _j : Fin K, Real.exp (-(T_s : ℝ) / (4 * (u : ℝ))) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hji : j = i
            · subst hji
              simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero]
              exact (Real.exp_pos _).le
            · have hnot : e ∉ snagtBucket 𝒟 u K j :=
                Finset.disjoint_left.mp (snagtBucket_disjoint 𝒟 u K (Ne.symm hji)) he
              have hcongr : (∑ seq : Fin H → Finset V,
                  if j ≠ i ∧ ∃ k ≤ H, snagtSurvivedSanity 𝒟 u K T_s (extendTestSeq seq) j k
                      (fun s : Fin k ↦ testOutcome e (extendTestSeq seq s.val)) then
                    (ν seq).toReal else 0) =
                  ∑ seq : Fin H → Finset V,
                    if (∃ k ≤ H, snagtSurvivedSanity 𝒟 u K T_s (extendTestSeq seq) j k
                        (fun s : Fin k ↦ testOutcome e (extendTestSeq seq s.val))) then
                      (ν seq).toReal else 0 :=
                Finset.sum_congr rfl fun seq _ ↦ by simp [hji]
              rw [hcongr]
              exact snagt_nontarget_bucket_err_le 𝒟 hu K H T_s j hnot hcard_le
      _ = (K : ℝ) * Real.exp (-(T_s : ℝ) / (4 * (u : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    (∑ seq : Fin H → Finset V,
        if hypergraphEval (snagtBucketAlgo 𝒟 u K H T_s (extendTestSeq seq)).toDTree e = e then
          0
        else (ν seq).toReal)
        ≤ (∑ seq : Fin H → Finset V,
            if (snagtSurviving 𝒟 u K (extendTestSeq seq) i (T_i i)
                (fun s : Fin (T_i i) ↦ testOutcome e (extendTestSeq seq s.val))).card ≠ 1 then
              (ν seq).toReal else 0) +
          ∑ j : Fin K, ∑ seq : Fin H → Finset V,
            if j ≠ i ∧ ∃ k ≤ H, snagtSurvivedSanity 𝒟 u K T_s (extendTestSeq seq) j k
                (fun s : Fin k ↦ testOutcome e (extendTestSeq seq s.val)) then
              (ν seq).toReal else 0 := by
          rw [← Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun seq _ ↦ hpoint seq
    _ ≤ (((snagtBucket 𝒟 u K i).card - 1 : ℕ) : ℝ) * Real.exp (-(T_i i : ℝ) / (4 * (u : ℝ))) +
          (K : ℝ) * Real.exp (-(T_s : ℝ) / (4 * (u : ℝ))) :=
          add_le_add (snagt_target_bucket_condense_err_le 𝒟 hu K H (T_i i) (by have := hTH i; omega)
            i he) hsum_j

private lemma natas_bucket_edge_cost_le (𝒟 : HypergraphPrior V) {u : ℕ} (hu : 2 ≤ u)
    (K H T_s : ℕ) (T_i : Fin K → ℕ) (hTH : ∀ i, T_i i + T_s ≤ H)
    (i : Fin K) {e : Finset V} (he : e ∈ snagtBucket 𝒟 u K i) :
    let ν := randomTestSeqPMF V H (1 / (u : ℝ)) (snagtSamplingProb_bounds hu)
    (∑ seq : Fin H → Finset V,
        (ν seq).toReal *
          (hypergraphCost (snagtBucketAlgo 𝒟 u K H T_s (extendTestSeq seq)).toDTree e : ℝ)) ≤
      ((T_i i + T_s : ℕ) : ℝ) +
        (H : ℝ) * (((snagtBucket 𝒟 u K i).card - 1 : ℕ) : ℝ) *
          Real.exp (-(T_i i : ℝ) / (4 * (u : ℝ))) := by
  intro ν
  have hpoint : ∀ seq : Fin H → Finset V,
      (ν seq).toReal *
          (hypergraphCost (snagtBucketAlgo 𝒟 u K H T_s (extendTestSeq seq)).toDTree e : ℝ) ≤
        (ν seq).toReal * ((T_i i + T_s : ℕ) : ℝ) +
        (H : ℝ) * (if (snagtSurviving 𝒟 u K (extendTestSeq seq) i (T_i i)
            (fun s : Fin (T_i i) ↦ testOutcome e (extendTestSeq seq s.val))).card ≠ 1 then
          (ν seq).toReal else 0) := by
    intro seq
    have hcost_H :
        (hypergraphCost (snagtBucketAlgo 𝒟 u K H T_s (extendTestSeq seq)).toDTree e : ℝ) ≤
          (H : ℝ) := by
      have h := SemiNonAdaptiveGroupTest.hypergraphCost_toDTree_le_horizon
        (snagtBucketAlgo 𝒟 u K H T_s (extendTestSeq seq)) e
      rw [snagtBucketAlgo_horizon] at h
      exact_mod_cast h
    by_cases hcond : (snagtSurviving 𝒟 u K (extendTestSeq seq) i (T_i i)
        (fun s : Fin (T_i i) ↦ testOutcome e (extendTestSeq seq s.val))).card = 1
    · have hle :
          (hypergraphCost (snagtBucketAlgo 𝒟 u K H T_s (extendTestSeq seq)).toDTree e : ℝ) ≤
            ((T_i i + T_s : ℕ) : ℝ) := by
        exact_mod_cast (snagtBucketAlgo_good_eval_cost 𝒟 u K H T_s (T_i i) (hTH i)
          (extendTestSeq seq) i he hcond).1
      simp only [ne_eq, hcond, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
    · simp only [ne_eq, hcond, not_false_eq_true, ↓reduceIte]
      have h1 : (ν seq).toReal *
          (hypergraphCost (snagtBucketAlgo 𝒟 u K H T_s (extendTestSeq seq)).toDTree e : ℝ) ≤
          (H : ℝ) * (ν seq).toReal := by
        rw [mul_comm (H : ℝ)]
        exact mul_le_mul_of_nonneg_left hcost_H ENNReal.toReal_nonneg
      have h2 : 0 ≤ (ν seq).toReal * ((T_i i + T_s : ℕ) : ℝ) :=
        mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
      linarith
  calc
    (∑ seq : Fin H → Finset V,
        (ν seq).toReal *
          (hypergraphCost (snagtBucketAlgo 𝒟 u K H T_s (extendTestSeq seq)).toDTree e : ℝ))
        ≤ (∑ seq : Fin H → Finset V, (ν seq).toReal * ((T_i i + T_s : ℕ) : ℝ)) +
          (H : ℝ) * (∑ seq : Fin H → Finset V,
            if (snagtSurviving 𝒟 u K (extendTestSeq seq) i (T_i i)
                (fun s : Fin (T_i i) ↦ testOutcome e (extendTestSeq seq s.val))).card ≠ 1 then
              (ν seq).toReal else 0) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun seq _ ↦ hpoint seq
    _ = ((T_i i + T_s : ℕ) : ℝ) +
          (H : ℝ) * (∑ seq : Fin H → Finset V,
            if (snagtSurviving 𝒟 u K (extendTestSeq seq) i (T_i i)
                (fun s : Fin (T_i i) ↦ testOutcome e (extendTestSeq seq s.val))).card ≠ 1 then
              (ν seq).toReal else 0) := by
          rw [← Finset.sum_mul, ν.sum_toReal_eq_one, one_mul]
    _ ≤ ((T_i i + T_s : ℕ) : ℝ) +
          (H : ℝ) * ((((snagtBucket 𝒟 u K i).card - 1 : ℕ) : ℝ) *
            Real.exp (-(T_i i : ℝ) / (4 * (u : ℝ)))) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg H))
          exact snagt_target_bucket_condense_err_le 𝒟 hu K H (T_i i) (by have := hTH i; omega) i he
    _ = ((T_i i + T_s : ℕ) : ℝ) +
          (H : ℝ) * (((snagtBucket 𝒟 u K i).card - 1 : ℕ) : ℝ) *
            Real.exp (-(T_i i : ℝ) / (4 * (u : ℝ))) := by ring

/-- **Finite-sample Theorem 7.1 (NATAS)** (`theorem:NATAS`, `main.tex:1058-1085, 1466-1508`):
explicit non-asymptotic bounds on both the error probability and expected number of tests of the
bucketed randomized SNAGT algorithm `natasRandomizedSNAGT`. -/
theorem theorem_NATAS_finite (𝒟 : HypergraphPrior V) {u : ℕ} (hu : 2 ≤ u) (K H T_s : ℕ)
    (T_i : Fin K → ℕ) (hTH : ∀ i, T_i i + T_s ≤ H) :
    let alg := natasRandomizedSNAGT 𝒟 u K H T_s hu
    alg.errorProb 𝒟 ≤
      largeEdgeTailProb 𝒟 u + (2 : ℝ) ^ (Fintype.card V) / (2 : ℝ) ^ K +
      (∑ i : Fin K, (∑ e ∈ snagtBucket 𝒟 u K i, (𝒟 e).toReal) *
        (((snagtBucket 𝒟 u K i).card - 1 : ℕ) : ℝ) *
        Real.exp (-(T_i i : ℝ) / (4 * (u : ℝ)))) +
      (K : ℝ) * Real.exp (-(T_s : ℝ) / (4 * (u : ℝ))) ∧
    alg.expectedCost 𝒟 ≤
      (∑ i : Fin K, (∑ e ∈ snagtBucket 𝒟 u K i, (𝒟 e).toReal) *
        (((T_i i + T_s : ℕ) : ℝ) +
          (H : ℝ) * (((snagtBucket 𝒟 u K i).card - 1 : ℕ) : ℝ) *
            Real.exp (-(T_i i : ℝ) / (4 * (u : ℝ))))) +
      (H : ℝ) * (largeEdgeTailProb 𝒟 u + (2 : ℝ) ^ (Fintype.card V) / (2 : ℝ) ^ K) := by
  intro alg
  let ν := randomTestSeqPMF V H (1 / (u : ℝ)) (snagtSamplingProb_bounds hu)
  let B : Finset (Finset V) := Finset.univ.biUnion (snagtBucket 𝒟 u K)
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin K)), ∀ j ∈ (Finset.univ : Finset (Fin K)),
      i ≠ j → Disjoint (snagtBucket 𝒟 u K i) (snagtBucket 𝒟 u K j) :=
    fun i _ j _ hij ↦ snagtBucket_disjoint 𝒟 u K hij
  constructor
  · have herr_swap : alg.errorProb 𝒟 =
        ∑ e : Finset V, (𝒟 e).toReal *
          (∑ seq : Fin H → Finset V,
            if hypergraphEval (snagtBucketAlgo 𝒟 u K H T_s (extendTestSeq seq)).toDTree e = e then
              0
            else (ν seq).toReal) := by
      dsimp only [alg]
      rw [RandomizedGroupTest.errorProb_def, natasRandomizedSNAGT_def]
      simp_rw [hypergraphErrorProb_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      refine Finset.sum_congr rfl fun seq _ ↦ ?_
      split_ifs <;> ring
    rw [herr_swap, ← Finset.sum_sdiff (Finset.subset_univ B), Finset.sum_biUnion hdisj]
    have hout : (∑ e ∈ Finset.univ \ B, (𝒟 e).toReal *
        (∑ seq : Fin H → Finset V,
          if hypergraphEval (snagtBucketAlgo 𝒟 u K H T_s (extendTestSeq seq)).toDTree e = e then
            0
          else (ν seq).toReal)) ≤
        largeEdgeTailProb 𝒟 u + (2 : ℝ) ^ (Fintype.card V) / (2 : ℝ) ^ K := by
      calc
        _ ≤ ∑ e ∈ Finset.univ \ B, (𝒟 e).toReal * 1 := by
              refine Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              rw [← ν.sum_toReal_eq_one]
              exact Finset.sum_le_sum fun seq _ ↦ by split_ifs <;> simp [ENNReal.toReal_nonneg]
        _ = ∑ e ∈ Finset.univ \ B, (𝒟 e).toReal := by simp
        _ ≤ largeEdgeTailProb 𝒟 u + (2 : ℝ) ^ (Fintype.card V) / (2 : ℝ) ^ K :=
              sum_outside_snagtBuckets_le 𝒟 u K
    have hin : (∑ i : Fin K, ∑ e ∈ snagtBucket 𝒟 u K i, (𝒟 e).toReal *
        (∑ seq : Fin H → Finset V,
          if hypergraphEval (snagtBucketAlgo 𝒟 u K H T_s (extendTestSeq seq)).toDTree e = e then
            0
          else (ν seq).toReal)) ≤
        (∑ i : Fin K, (∑ e ∈ snagtBucket 𝒟 u K i, (𝒟 e).toReal) *
          (((snagtBucket 𝒟 u K i).card - 1 : ℕ) : ℝ) *
          Real.exp (-(T_i i : ℝ) / (4 * (u : ℝ)))) +
        (K : ℝ) * Real.exp (-(T_s : ℝ) / (4 * (u : ℝ))) := by
      calc
        _ ≤ ∑ i : Fin K, ∑ e ∈ snagtBucket 𝒟 u K i, (𝒟 e).toReal *
              ((((snagtBucket 𝒟 u K i).card - 1 : ℕ) : ℝ) *
                Real.exp (-(T_i i : ℝ) / (4 * (u : ℝ))) +
              (K : ℝ) * Real.exp (-(T_s : ℝ) / (4 * (u : ℝ)))) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun e he ↦
              mul_le_mul_of_nonneg_left
                (natas_bucket_edge_err_le 𝒟 hu K H T_s T_i hTH i he) ENNReal.toReal_nonneg
        _ = (∑ i : Fin K, (∑ e ∈ snagtBucket 𝒟 u K i, (𝒟 e).toReal) *
              (((snagtBucket 𝒟 u K i).card - 1 : ℕ) : ℝ) *
              Real.exp (-(T_i i : ℝ) / (4 * (u : ℝ)))) +
            (∑ i : Fin K, ∑ e ∈ snagtBucket 𝒟 u K i, (𝒟 e).toReal) *
              ((K : ℝ) * Real.exp (-(T_s : ℝ) / (4 * (u : ℝ)))) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_assoc]
        _ ≤ (∑ i : Fin K, (∑ e ∈ snagtBucket 𝒟 u K i, (𝒟 e).toReal) *
              (((snagtBucket 𝒟 u K i).card - 1 : ℕ) : ℝ) *
              Real.exp (-(T_i i : ℝ) / (4 * (u : ℝ)))) +
            1 * ((K : ℝ) * Real.exp (-(T_s : ℝ) / (4 * (u : ℝ)))) := by
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (sum_snagtBuckets_le_one 𝒟 u K)
              (mul_nonneg (Nat.cast_nonneg K) (Real.exp_pos _).le))
        _ = _ := by rw [one_mul]
    linarith
  · have hcost_swap : alg.expectedCost 𝒟 =
        ∑ e : Finset V, (𝒟 e).toReal *
          (∑ seq : Fin H → Finset V,
            (ν seq).toReal *
              (hypergraphCost (snagtBucketAlgo 𝒟 u K H T_s (extendTestSeq seq)).toDTree e : ℝ))
                := by
      dsimp only [alg]
      rw [RandomizedGroupTest.expectedCost_def, natasRandomizedSNAGT_def]
      simp_rw [hypergraphExpectedCost_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      refine Finset.sum_congr rfl fun seq _ ↦ by ring
    rw [hcost_swap, ← Finset.sum_sdiff (Finset.subset_univ B), Finset.sum_biUnion hdisj]
    have hout : (∑ e ∈ Finset.univ \ B, (𝒟 e).toReal *
        (∑ seq : Fin H → Finset V,
          (ν seq).toReal *
            (hypergraphCost (snagtBucketAlgo 𝒟 u K H T_s (extendTestSeq seq)).toDTree e : ℝ))) ≤
        (H : ℝ) * (largeEdgeTailProb 𝒟 u + (2 : ℝ) ^ (Fintype.card V) / (2 : ℝ) ^ K) := by
      calc
        _ ≤ ∑ e ∈ Finset.univ \ B, (𝒟 e).toReal * (H : ℝ) := by
              refine Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              calc
                (∑ seq : Fin H → Finset V, (ν seq).toReal *
                    (hypergraphCost (snagtBucketAlgo 𝒟 u K H T_s (extendTestSeq seq)).toDTree e :
                      ℝ))
                    ≤ ∑ seq : Fin H → Finset V, (ν seq).toReal * (H : ℝ) := by
                      refine Finset.sum_le_sum fun seq _ ↦
                        mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                      have h := SemiNonAdaptiveGroupTest.hypergraphCost_toDTree_le_horizon
                        (snagtBucketAlgo 𝒟 u K H T_s (extendTestSeq seq)) e
                      rw [snagtBucketAlgo_horizon] at h
                      exact_mod_cast h
                _ = (H : ℝ) := by rw [← Finset.sum_mul, ν.sum_toReal_eq_one, one_mul]
        _ = (H : ℝ) * ∑ e ∈ Finset.univ \ B, (𝒟 e).toReal := by
              rw [← Finset.sum_mul, mul_comm]
        _ ≤ (H : ℝ) * (largeEdgeTailProb 𝒟 u + (2 : ℝ) ^ (Fintype.card V) / (2 : ℝ) ^ K) :=
              mul_le_mul_of_nonneg_left (sum_outside_snagtBuckets_le 𝒟 u K) (Nat.cast_nonneg H)
    have hin : (∑ i : Fin K, ∑ e ∈ snagtBucket 𝒟 u K i, (𝒟 e).toReal *
        (∑ seq : Fin H → Finset V,
          (ν seq).toReal *
            (hypergraphCost (snagtBucketAlgo 𝒟 u K H T_s (extendTestSeq seq)).toDTree e : ℝ))) ≤
        ∑ i : Fin K, (∑ e ∈ snagtBucket 𝒟 u K i, (𝒟 e).toReal) *
          (((T_i i + T_s : ℕ) : ℝ) +
            (H : ℝ) * (((snagtBucket 𝒟 u K i).card - 1 : ℕ) : ℝ) *
              Real.exp (-(T_i i : ℝ) / (4 * (u : ℝ)))) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun e he ↦
        mul_le_mul_of_nonneg_left (natas_bucket_edge_cost_le 𝒟 hu K H T_s T_i hTH i he)
          ENNReal.toReal_nonneg
    linarith

end FiniteNATAS

/-! ### Asymptotic Theorem 7.1 (`theorem:NATAS`) and $d$-Regular Corollary -/

section AsymptoticNATAS

private lemma log_two_lt_three_quarters : Real.log (2 : ℝ) < 3 / 4 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8) := by linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
  have h2 : (9 / 8 : ℝ) ^ 6 ≤ (Real.exp (1 / 8)) ^ 6 :=
    pow_le_pow_left₀ (by norm_num) h1 6
  rw [← Real.exp_nat_mul] at h2
  have h3 : (6 : ℕ) * (1 / 8 : ℝ) = 3 / 4 := by norm_num
  rw [h3] at h2
  have h4 : (2 : ℝ) < (9 / 8 : ℝ) ^ 6 := by norm_num
  linarith

private lemma one_le_log_of_four_le {x : ℝ} (hx : 4 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 2 : ℝ)).le
    rw [← Real.exp_add] at hmul
    simp only [add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have h3 : Real.exp (1 : ℝ) ≤ 4 := by
    have hsq : Real.exp (1 : ℝ) = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [hsq]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  linarith

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsq_pos
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le, Real.log_pow]
    norm_num
  linarith

private lemma nineteen_log_le_self {x : ℝ} (hx : 1500 ≤ x) : 19 * Real.log x ≤ x := by
  have hx_pos : 0 < x := by linarith
  have h1 := log_le_two_sqrt hx_pos
  have hsq_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have h38 : (38 : ℝ) ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 38)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
  nlinarith

private lemma nat_log_nonneg (k : ℕ) : 0 ≤ Real.log (k : ℝ) := by
  cases k with
  | zero => simp
  | succ k => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos k)

private lemma natas_single_instance_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (𝒟 : HypergraphPrior V) {u : ℕ} (hu : 2 ≤ u)
    (hn : 1500 ≤ Fintype.card V)
    (htail : (Fintype.card V : ℝ) * largeEdgeTailProb 𝒟 u ≤ 1) :
    let n := Fintype.card V
    let K := 2 * n
    let H := 4 * u * n
    let T_s := Nat.ceil (10 * (u : ℝ) * Real.log (n : ℝ))
    let alg := natasRandomizedSNAGT 𝒟 u K H T_s hu
    alg.errorProb 𝒟 ≤ (n : ℝ) * largeEdgeTailProb 𝒟 u + 4 / (n : ℝ) ∧
    alg.expectedCost 𝒟 ≤
      35 * ((u : ℝ) * priorEntropy 𝒟 + (u : ℝ) * Real.log (n : ℝ)) := by
  intro n K H T_s alg
  have hn_real : (1500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_four_le (by linarith)
  have hu_ge2 : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith
  have hlog2_lt : Real.log (2 : ℝ) < 3 / 4 := log_two_lt_three_quarters
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let T_i : Fin K → ℕ := fun i ↦
    Nat.ceil (4 * (u : ℝ) * (Real.log ((snagtBucket 𝒟 u K i).card : ℝ) + 2 * Real.log (n : ℝ)))
  have hTi_le : ∀ i : Fin K,
      (T_i i : ℝ) ≤
        4 * (u : ℝ) * (Real.log ((snagtBucket 𝒟 u K i).card : ℝ) + 2 * Real.log (n : ℝ)) + 1 := by
    intro i
    have harg_nn : 0 ≤ 4 * (u : ℝ) *
        (Real.log ((snagtBucket 𝒟 u K i).card : ℝ) + 2 * Real.log (n : ℝ)) := by
      have := nat_log_nonneg (snagtBucket 𝒟 u K i).card
      positivity
    exact (Nat.ceil_lt_add_one harg_nn).le
  have hTs_le : (T_s : ℝ) ≤ 10 * (u : ℝ) * Real.log (n : ℝ) + 1 := by
    have harg_nn : 0 ≤ 10 * (u : ℝ) * Real.log (n : ℝ) := by positivity
    exact (Nat.ceil_lt_add_one harg_nn).le
  have hTi_add_Ts_le : ∀ i : Fin K,
      ((T_i i + T_s : ℕ) : ℝ) ≤
        4 * (u : ℝ) * Real.log ((snagtBucket 𝒟 u K i).card : ℝ) +
          19 * (u : ℝ) * Real.log (n : ℝ) := by
    intro i
    push_cast
    have h1 := hTi_le i
    have h2 := hTs_le
    nlinarith
  have hlog_card_le : ∀ i : Fin K,
      Real.log ((snagtBucket 𝒟 u K i).card : ℝ) ≤ (n : ℝ) * Real.log 2 := by
    intro i
    cases hc : (snagtBucket 𝒟 u K i).card with
    | zero => simp only [CharP.cast_eq_zero, Real.log_zero]; positivity
    | succ k =>
        have hc_le : (k + 1 : ℕ) ≤ 2 ^ n := by
          rw [← hc]
          have hsub := Finset.card_le_univ (snagtBucket 𝒟 u K i)
          simpa [Fintype.card_finset, n] using hsub
        have hcast : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hc_le
        calc
          Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ n) :=
            Real.log_le_log (by positivity) hcast
          _ = (n : ℝ) * Real.log 2 := Real.log_pow 2 n
  have hTH : ∀ i : Fin K, T_i i + T_s ≤ H := by
    intro i
    have hreal : ((T_i i + T_s : ℕ) : ℝ) ≤ (H : ℝ) := by
      have h1 := hTi_add_Ts_le i
      have h2 := hlog_card_le i
      have h3 : 19 * Real.log (n : ℝ) ≤ (n : ℝ) := nineteen_log_le_self hn_real
      have hH_eq : (H : ℝ) = 4 * (u : ℝ) * (n : ℝ) := by simp only [H]; push_cast; ring
      rw [hH_eq]
      nlinarith
    exact_mod_cast hreal
  have hcond_bound : ∀ i : Fin K,
      (((snagtBucket 𝒟 u K i).card - 1 : ℕ) : ℝ) *
          Real.exp (-(T_i i : ℝ) / (4 * (u : ℝ))) ≤ 1 / (n : ℝ) ^ 2 := by
    intro i
    cases hc : (snagtBucket 𝒟 u K i).card with
    | zero => simp
    | succ k =>
        cases k with
        | zero => simp
        | succ k' =>
            have hc_pos : (0 : ℝ) < ((k' + 2 : ℕ) : ℝ) := by positivity
            have hceil : 4 * (u : ℝ) * (Real.log ((k' + 2 : ℕ) : ℝ) + 2 * Real.log (n : ℝ)) ≤
                (T_i i : ℝ) := by
              dsimp only [T_i]
              rw [hc]
              exact Nat.le_ceil _
            have hexp_arg : -(T_i i : ℝ) / (4 * (u : ℝ)) ≤
                -(Real.log ((k' + 2 : ℕ) : ℝ) + 2 * Real.log (n : ℝ)) := by
              rw [div_le_iff₀ (by positivity)]
              nlinarith
            have hexp_le : Real.exp (-(T_i i : ℝ) / (4 * (u : ℝ))) ≤
                (((k' + 2 : ℕ) : ℝ) * (n : ℝ) ^ 2)⁻¹ := by
              calc
                Real.exp (-(T_i i : ℝ) / (4 * (u : ℝ)))
                    ≤ Real.exp (-(Real.log ((k' + 2 : ℕ) : ℝ) + 2 * Real.log (n : ℝ))) :=
                      Real.exp_le_exp.mpr hexp_arg
                _ = (Real.exp (Real.log ((k' + 2 : ℕ) : ℝ)) *
                      Real.exp (2 * Real.log (n : ℝ)))⁻¹ := by
                      rw [Real.exp_neg, Real.exp_add]
                _ = (((k' + 2 : ℕ) : ℝ) * (n : ℝ) ^ 2)⁻¹ := by
                      rw [Real.exp_log hc_pos]
                      have h2log : Real.exp (2 * Real.log (n : ℝ)) = (n : ℝ) ^ 2 := by
                        rw [show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by
                            norm_num,
                          Real.exp_nat_mul, Real.exp_log hn_pos]
                      rw [h2log]
            have hpred : (((k' + 2 - 1 : ℕ) : ℝ)) ≤ ((k' + 2 : ℕ) : ℝ) := by
              exact_mod_cast Nat.sub_le (k' + 2) 1
            calc
              (((k' + 2 - 1 : ℕ) : ℝ)) * Real.exp (-(T_i i : ℝ) / (4 * (u : ℝ)))
                  ≤ ((k' + 2 : ℕ) : ℝ) * (((k' + 2 : ℕ) : ℝ) * (n : ℝ) ^ 2)⁻¹ :=
                    mul_le_mul hpred hexp_le (Real.exp_pos _).le hc_pos.le
              _ = 1 / (n : ℝ) ^ 2 := by field_simp [hc_pos.ne', hn_pos.ne']
  have hTs_exp : (K : ℝ) * Real.exp (-(T_s : ℝ) / (4 * (u : ℝ))) ≤ 2 / (n : ℝ) := by
    have hceil : 10 * (u : ℝ) * Real.log (n : ℝ) ≤ (T_s : ℝ) := Nat.le_ceil _
    have harg : -(T_s : ℝ) / (4 * (u : ℝ)) ≤ -(2 * Real.log (n : ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hexp : Real.exp (-(T_s : ℝ) / (4 * (u : ℝ))) ≤ 1 / (n : ℝ) ^ 2 := by
      calc
        Real.exp (-(T_s : ℝ) / (4 * (u : ℝ)))
            ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (2 * Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
        _ = 1 / (n : ℝ) ^ 2 := by
              rw [show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
                Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
    have hK_eq : (K : ℝ) = 2 * (n : ℝ) := by simp only [K]; push_cast; ring
    rw [hK_eq]
    calc
      2 * (n : ℝ) * Real.exp (-(T_s : ℝ) / (4 * (u : ℝ)))
          ≤ 2 * (n : ℝ) * (1 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 2 / (n : ℝ) := by field_simp [hn_pos.ne']
  have hpow2 : (2 : ℝ) ^ n / (2 : ℝ) ^ K ≤ 1 / (n : ℝ) := by
    have hK_eq : (2 : ℝ) ^ K = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
      rw [show K = n + n by omega, pow_add]
    rw [hK_eq, div_mul_eq_div_div, div_self (by positivity : (2 : ℝ) ^ n ≠ 0)]
    exact one_div_le_one_div_of_le hn_pos (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
  have hfin := theorem_NATAS_finite 𝒟 hu K H T_s T_i hTH
  have hbuckets1 : ∑ i : Fin K, ∑ e ∈ snagtBucket 𝒟 u K i, (𝒟 e).toReal ≤ 1 :=
    sum_snagtBuckets_le_one 𝒟 u K
  constructor
  · have htail_le : largeEdgeTailProb 𝒟 u ≤ (n : ℝ) * largeEdgeTailProb 𝒟 u := by
      nlinarith [largeEdgeTailProb_nonneg 𝒟 u]
    have hcond_sum :
        (∑ i : Fin K, (∑ e ∈ snagtBucket 𝒟 u K i, (𝒟 e).toReal) *
          (((snagtBucket 𝒟 u K i).card - 1 : ℕ) : ℝ) *
          Real.exp (-(T_i i : ℝ) / (4 * (u : ℝ)))) ≤ 1 / (n : ℝ) := by
      calc
        _ ≤ ∑ i : Fin K, (∑ e ∈ snagtBucket 𝒟 u K i, (𝒟 e).toReal) * (1 / (n : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (hcond_bound i)
                (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        _ = (∑ i : Fin K, ∑ e ∈ snagtBucket 𝒟 u K i, (𝒟 e).toReal) * (1 / (n : ℝ) ^ 2) := by
              rw [← Finset.sum_mul]
        _ ≤ 1 * (1 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hbuckets1 (by positivity)
        _ ≤ 1 / (n : ℝ) := by
              rw [one_mul]
              exact one_div_le_one_div_of_le hn_pos (by nlinarith)
    have h4 : 1 / (n : ℝ) + 1 / (n : ℝ) + 2 / (n : ℝ) = 4 / (n : ℝ) := by ring
    linarith [hfin.1]
  · have hH_eq : (H : ℝ) = 4 * (u : ℝ) * (n : ℝ) := by simp only [H]; push_cast; ring
    have hH_cond : ∀ i : Fin K,
        (H : ℝ) * (((snagtBucket 𝒟 u K i).card - 1 : ℕ) : ℝ) *
            Real.exp (-(T_i i : ℝ) / (4 * (u : ℝ))) ≤
          4 * (u : ℝ) * Real.log (n : ℝ) := by
      intro i
      rw [mul_assoc]
      calc
        (H : ℝ) * ((((snagtBucket 𝒟 u K i).card - 1 : ℕ) : ℝ) *
            Real.exp (-(T_i i : ℝ) / (4 * (u : ℝ))))
            ≤ (H : ℝ) * (1 / (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (hcond_bound i) (Nat.cast_nonneg H)
        _ = 4 * (u : ℝ) * (1 / (n : ℝ)) := by rw [hH_eq]; field_simp [hn_pos.ne']
        _ ≤ 4 * (u : ℝ) * Real.log (n : ℝ) := by
              have hinv_le1 : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
              nlinarith
    have hsum_in :
        (∑ i : Fin K, (∑ e ∈ snagtBucket 𝒟 u K i, (𝒟 e).toReal) *
          (((T_i i + T_s : ℕ) : ℝ) +
            (H : ℝ) * (((snagtBucket 𝒟 u K i).card - 1 : ℕ) : ℝ) *
              Real.exp (-(T_i i : ℝ) / (4 * (u : ℝ))))) ≤
          4 * (u : ℝ) * priorEntropy 𝒟 + 27 * (u : ℝ) * Real.log (n : ℝ) := by
      calc
        _ ≤ ∑ i : Fin K, (∑ e ∈ snagtBucket 𝒟 u K i, (𝒟 e).toReal) *
              (4 * (u : ℝ) * Real.log ((snagtBucket 𝒟 u K i).card : ℝ) +
                23 * (u : ℝ) * Real.log (n : ℝ)) := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
                (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
              linarith [hTi_add_Ts_le i, hH_cond i]
        _ = 4 * (u : ℝ) * (∑ i : Fin K, ∑ e ∈ snagtBucket 𝒟 u K i,
              (𝒟 e).toReal * Real.log ((snagtBucket 𝒟 u K i).card : ℝ)) +
            (∑ i : Fin K, ∑ e ∈ snagtBucket 𝒟 u K i, (𝒟 e).toReal) *
              (23 * (u : ℝ) * Real.log (n : ℝ)) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ 4 * (u : ℝ) * (Real.log 2 * (1 + priorEntropy 𝒟)) +
              1 * (23 * (u : ℝ) * Real.log (n : ℝ)) := by
              refine add_le_add
                (mul_le_mul_of_nonneg_left (snagt_bucket_entropy_le 𝒟 u K) (by positivity))
                (mul_le_mul_of_nonneg_right hbuckets1 (by positivity))
        _ ≤ 4 * (u : ℝ) * priorEntropy 𝒟 + 27 * (u : ℝ) * Real.log (n : ℝ) := by
              have hent_nn : 0 ≤ priorEntropy 𝒟 := InformationTheory.pmfEntropyBase_nonneg 2 𝒟
              have hlog_ent : Real.log 2 * (1 + priorEntropy 𝒟) ≤ 1 + priorEntropy 𝒟 := by
                nlinarith
              nlinarith
    have hsum_out :
        (H : ℝ) * (largeEdgeTailProb 𝒟 u + (2 : ℝ) ^ n / (2 : ℝ) ^ K) ≤
          8 * (u : ℝ) * Real.log (n : ℝ) := by
      have h1 : (H : ℝ) * largeEdgeTailProb 𝒟 u =
          4 * (u : ℝ) * ((n : ℝ) * largeEdgeTailProb 𝒟 u) := by rw [hH_eq]; ring
      have h2 : (H : ℝ) * ((2 : ℝ) ^ n / (2 : ℝ) ^ K) ≤ 4 * (u : ℝ) * 1 := by
        calc
          (H : ℝ) * ((2 : ℝ) ^ n / (2 : ℝ) ^ K) ≤ (H : ℝ) * (1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow2 (Nat.cast_nonneg H)
          _ = 4 * (u : ℝ) * 1 := by rw [hH_eq]; field_simp [hn_pos.ne']
      rw [mul_add, h1]
      nlinarith
    have hent_nn : 0 ≤ priorEntropy 𝒟 := InformationTheory.pmfEntropyBase_nonneg 2 𝒟
    nlinarith [hfin.2]

/-- **Theorem 7.1 (`theorem:NATAS`)** (`main.tex:1118-1120` & Appendix C, `main.tex:1464-1508`):
for any sequence of finite hypergraph priors `𝒟 m` with `Fintype.card (V m) → ∞`, `2 ≤ u m`, and
$\Pr(|e^*| \ge u_m) = o(1 / n_m)$, there exists a randomized SNAGT scheme of horizon
$H_m \le 4 u_m n_m$ whose error probability tends to $0$ and whose expected test count is
$O(u_m H(X_m) + u_m \log n_m)$. -/
theorem theorem_NATAS {V : ℕ → Type*} [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (𝒟 : ∀ m, HypergraphPrior (V m)) (u : ℕ → ℕ)
    (hn : Filter.Tendsto (fun m ↦ (Fintype.card (V m) : ℝ)) Filter.atTop Filter.atTop)
    (hu : ∀ m, 2 ≤ u m)
    (htail : Filter.Tendsto (fun m ↦ (Fintype.card (V m) : ℝ) * largeEdgeTailProb (𝒟 m) (u m))
      Filter.atTop (𝓝 0)) :
    ∃ (H : ℕ → ℕ) (ρ : ∀ m, PMF (Fin (H m) → Finset (V m)))
      (S : ∀ m, (Fin (H m) → Finset (V m)) → SNAGTAlgorithm (V m)) (C : ℝ),
      0 < C ∧
      (∀ m r, (S m r).horizon = H m) ∧
      (∀ m, H m ≤ 4 * u m * Fintype.card (V m)) ∧
      let alg : ∀ m, RandomizedAlgorithm (V m) (Fin (H m) → Finset (V m)) :=
        fun m ↦ ⟨ρ m, fun r ↦ (S m r).toDTree⟩
      Filter.Tendsto (fun m ↦ (alg m).errorProb (𝒟 m)) Filter.atTop (𝓝 0) ∧
      (∀ᶠ m in Filter.atTop,
        (alg m).expectedCost (𝒟 m) ≤
          C * ((u m : ℝ) * priorEntropy (𝒟 m) +
            (u m : ℝ) * Real.log (Fintype.card (V m) : ℝ))) := by
  let K : ℕ → ℕ := fun m ↦ 2 * Fintype.card (V m)
  let H : ℕ → ℕ := fun m ↦ 4 * u m * Fintype.card (V m)
  let T_s : ℕ → ℕ := fun m ↦ Nat.ceil (10 * (u m : ℝ) * Real.log (Fintype.card (V m) : ℝ))
  let ρ : ∀ m, PMF (Fin (H m) → Finset (V m)) :=
    fun m ↦ randomTestSeqPMF (V m) (H m) (1 / (u m : ℝ)) (snagtSamplingProb_bounds (hu m))
  let S : ∀ m, (Fin (H m) → Finset (V m)) → SNAGTAlgorithm (V m) :=
    fun m r ↦ snagtBucketAlgo (𝒟 m) (u m) (K m) (H m) (T_s m) (extendTestSeq r)
  have halg : ∀ m,
      (⟨ρ m, fun r ↦ (S m r).toDTree⟩ : RandomizedAlgorithm (V m) (Fin (H m) → Finset (V m))) =
        natasRandomizedSNAGT (𝒟 m) (u m) (K m) (H m) (T_s m) (hu m) := fun m ↦
    (natasRandomizedSNAGT_def (𝒟 m) (u m) (K m) (H m) (T_s m) (hu m)).symm
  refine ⟨H, ρ, S, 35, by norm_num, fun m r ↦ snagtBucketAlgo_horizon _ _ _ _ _ _,
    fun m ↦ le_rfl, ?_, ?_⟩
  · have hev_n : ∀ᶠ m in Filter.atTop, 1500 ≤ Fintype.card (V m) := by
      filter_upwards [hn.eventually_ge_atTop (1500 : ℝ)] with m hm
      exact_mod_cast hm
    have hev_tail : ∀ᶠ m in Filter.atTop,
        (Fintype.card (V m) : ℝ) * largeEdgeTailProb (𝒟 m) (u m) ≤ 1 :=
      htail.eventually (ge_mem_nhds zero_lt_one)
    have herr_le : ∀ᶠ m in Filter.atTop,
        (⟨ρ m, fun r ↦ (S m r).toDTree⟩ : RandomizedAlgorithm (V m) (Fin (H m) →
          Finset (V m))).errorProb
            (𝒟 m) ≤
          (Fintype.card (V m) : ℝ) * largeEdgeTailProb (𝒟 m) (u m) +
            4 / (Fintype.card (V m) : ℝ) := by
      filter_upwards [hev_n, hev_tail] with m hm ht
      rw [halg m]
      exact (natas_single_instance_bounds (𝒟 m) (hu m) hm ht).1
    have hlim : Filter.Tendsto
        (fun m ↦ (Fintype.card (V m) : ℝ) * largeEdgeTailProb (𝒟 m) (u m) +
          4 / (Fintype.card (V m) : ℝ))
        Filter.atTop (𝓝 0) := by
      simpa only [add_zero] using htail.add (tendsto_const_nhds.div_atTop hn)
    exact squeeze_zero'
      (Filter.Eventually.of_forall fun m ↦
        RandomizedGroupTest.errorProb_nonneg
          (⟨ρ m, fun r ↦ (S m r).toDTree⟩ : RandomizedAlgorithm (V m) (Fin (H m) → Finset (V m)))
          (𝒟 m))
      herr_le hlim
  · have hev_n : ∀ᶠ m in Filter.atTop, 1500 ≤ Fintype.card (V m) := by
      filter_upwards [hn.eventually_ge_atTop (1500 : ℝ)] with m hm
      exact_mod_cast hm
    have hev_tail : ∀ᶠ m in Filter.atTop,
        (Fintype.card (V m) : ℝ) * largeEdgeTailProb (𝒟 m) (u m) ≤ 1 :=
      htail.eventually (ge_mem_nhds zero_lt_one)
    filter_upwards [hev_n, hev_tail] with m hm ht
    rw [halg m]
    exact (natas_single_instance_bounds (𝒟 m) (hu m) hm ht).2

/-- **Theorem 7.1 ($d$-regular hypergraph corollary)** (`main.tex:1049-1117`):
for any sequence of $d_m$-regular hypergraphs with $2 \le d_m$ and $n_m \to \infty$, NATAS achieves
vanishing error probability and $O(d_m H(X_m) + d_m \log n_m)$ expected tests using a randomized
SNAGT scheme of horizon $H_m \le 8 d_m n_m$. -/
theorem theorem_NATAS_regular {V : ℕ → Type*} [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (𝒟 : ∀ m, HypergraphPrior (V m)) (d : ℕ → ℕ)
    (hn : Filter.Tendsto (fun m ↦ (Fintype.card (V m) : ℝ)) Filter.atTop Filter.atTop)
    (hd : ∀ m, 2 ≤ d m)
    (hreg : ∀ m e, e ∈ (𝒟 m).support → e.card = d m) :
    ∃ (H : ℕ → ℕ) (ρ : ∀ m, PMF (Fin (H m) → Finset (V m)))
      (S : ∀ m, (Fin (H m) → Finset (V m)) → SNAGTAlgorithm (V m)) (C : ℝ),
      0 < C ∧
      (∀ m r, (S m r).horizon = H m) ∧
      (∀ m, H m ≤ 8 * d m * Fintype.card (V m)) ∧
      let alg : ∀ m, RandomizedAlgorithm (V m) (Fin (H m) → Finset (V m)) :=
        fun m ↦ ⟨ρ m, fun r ↦ (S m r).toDTree⟩
      Filter.Tendsto (fun m ↦ (alg m).errorProb (𝒟 m)) Filter.atTop (𝓝 0) ∧
      (∀ᶠ m in Filter.atTop,
        (alg m).expectedCost (𝒟 m) ≤
          C * ((d m : ℝ) * priorEntropy (𝒟 m) +
            (d m : ℝ) * Real.log (Fintype.card (V m) : ℝ))) := by
  have htail0 : ∀ m, largeEdgeTailProb (𝒟 m) (d m + 1) = 0 := by
    intro m
    rw [largeEdgeTailProb_def]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    split_ifs with hcard
    · have hnot : e ∉ (𝒟 m).support := fun hsupp ↦ by
        have := hreg m e hsupp
        omega
      rw [PMF.mem_support_iff, not_not] at hnot
      simp [hnot]
    · rfl
  have htail : Filter.Tendsto
      (fun m ↦ (Fintype.card (V m) : ℝ) * largeEdgeTailProb (𝒟 m) (d m + 1))
      Filter.atTop (𝓝 0) := by
    simp_rw [htail0, mul_zero]
    exact tendsto_const_nhds
  obtain ⟨H, ρ, S, C, hC, hhor, hH, herr, hcost⟩ :=
    theorem_NATAS 𝒟 (fun m ↦ d m + 1) hn (fun m ↦ by have := hd m; omega) htail
  refine ⟨H, ρ, S, 2 * C, by linarith, hhor, fun m ↦ ?_, herr, ?_⟩
  · have hdm := hd m
    have hHm := hH m
    have hmul : 4 * (d m + 1) ≤ 8 * d m := by omega
    exact hHm.trans (Nat.mul_le_mul_right _ hmul)
  · filter_upwards [hcost, hn.eventually_ge_atTop (1 : ℝ)] with m hm hn1
    have hlog_nn : 0 ≤ Real.log (Fintype.card (V m) : ℝ) := Real.log_nonneg hn1
    have hent_nn : 0 ≤ priorEntropy (𝒟 m) := InformationTheory.pmfEntropyBase_nonneg 2 (𝒟 m)
    have hd_le : ((d m + 1 : ℕ) : ℝ) ≤ 2 * (d m : ℝ) := by
      have := hd m
      push_cast
      have : (2 : ℝ) ≤ (d m : ℝ) := by exact_mod_cast this
      linarith
    have hstep : ((d m + 1 : ℕ) : ℝ) * priorEntropy (𝒟 m) +
        ((d m + 1 : ℕ) : ℝ) * Real.log (Fintype.card (V m) : ℝ) ≤
        2 * ((d m : ℝ) * priorEntropy (𝒟 m) + (d m : ℝ) * Real.log (Fintype.card (V m) : ℝ)) := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hstep hC.le
    linarith

end AsymptoticNATAS

/-! ### Non-Vacuity Witness -/

/-- Joint non-vacuity witness for Section 7: instantiates
`claim_sec7_nested_nonAdaptive_lower_bound` and `remark_sec7_adaptive_vs_nonAdaptive_gap` on
`nestedPrior 4`, and `theorem_NATAS_finite` on `fig1Prior` with `u = 4`, verifying
`largeEdgeTailProb fig1Prior 4 = 0` and non-empty bucket membership. -/
theorem part2_sec7_nonvacuity_witness :
    (∀ (L : ℕ) (N : NonAdaptiveAlgorithm (Fin 4) L),
      N.errorProb (nestedPrior 4 (by decide)) = 0 → 3 ≤ L) ∧
    (∃ T : AdaptiveAlgorithm (Fin 4),
      adaptiveErrorProb (nestedPrior 4 (by decide)) T = 0 ∧
      adaptiveExpectedTests (nestedPrior 4 (by decide)) T ≤ 2) ∧
    largeEdgeTailProb fig1Prior 4 = 0 ∧
    fig1Edge1 ∈ snagtBucket fig1Prior 4 4 ⟨1, by decide⟩ ∧
    let alg := natasRandomizedSNAGT fig1Prior 4 4 8 2 (by decide)
    alg.errorProb fig1Prior ≤
      largeEdgeTailProb fig1Prior 4 + (2 : ℝ) ^ (Fintype.card (Fin 5)) / (2 : ℝ) ^ 4 +
      (∑ i : Fin 4, (∑ e ∈ snagtBucket fig1Prior 4 4 i, (fig1Prior e).toReal) *
        (((snagtBucket fig1Prior 4 4 i).card - 1 : ℕ) : ℝ) *
        Real.exp (-(2 : ℝ) / (4 * (4 : ℝ)))) +
      (4 : ℝ) * Real.exp (-(2 : ℝ) / (4 * (4 : ℝ))) := by
  have hgap := remark_sec7_adaptive_vs_nonAdaptive_gap (n := 4) (by decide)
  have htail : largeEdgeTailProb fig1Prior 4 = 0 := by
    rw [largeEdgeTailProb_def]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    split_ifs with hcard
    · have hnot : e ∉ fig1Prior.support := by
        rw [fig1Prior_support, Finset.mem_coe, fig1Edges_def]
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl <;> exact absurd hcard (by decide)
      rw [PMF.mem_support_iff, not_not] at hnot
      simp [hnot]
    · rfl
  have hmem1 : fig1Edge1 ∈ snagtBucket fig1Prior 4 4 ⟨1, by decide⟩ := by
    rw [mem_snagtBucket]
    refine ⟨by decide, ?_, ?_⟩ <;> simp [fig1Prior_toReal] <;> norm_num
  have hfin := theorem_NATAS_finite fig1Prior (u := 4) (by decide) 4 8 2
    (fun _ ↦ 2) (fun _ ↦ by omega)
  refine ⟨fun L N h0 ↦ hgap.2 L N h0, ?_, htail, hmem1, ?_⟩
  · rcases hgap.1 with ⟨T, h0, hle⟩
    refine ⟨T, h0, ?_⟩
    have hclog : (Nat.clog 2 4 : ℝ) = 2 := by
      rw [show Nat.clog 2 4 = 2 by decide]
      norm_num
    linarith
  · simpa using hfin.1

end Papers.arxiv_2412_17751
