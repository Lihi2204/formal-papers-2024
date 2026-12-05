module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Hao Ling, Jonathan Scarlett, "Exact
   Error Exponents of Concatenated Codes for DNA Storage", arXiv:2409.01223,
   https://arxiv.org/abs/2409.01223, DOI: https://doi.org/10.1109/tit.2025.3581559. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01223.LowRateNoiseless

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Low-Rate Error Exponents Under the Erasure Sequencing Error Model

This module formalizes Section V.A (`thm:erasure_non_asymp`, `cor:erasure_exponent`) of Ling and
Scarlett (`arXiv:2409.01223`) under standard Lean axioms, together with shared finite PMF and
binomial-tail helpers used across the sequencing-error models of Section V (`sec:lowrate_seq`):

1. **Erasure observed-set decoder and non-asymptotic bounds (`thm:erasure_non_asymp`)**:
   - `erasureObservedSet` and `erasureSuperCodewordDecoder`;
   - `quarter_mul_p_pow_le_optErasureErrProb`, `quarter_mul_max_p_div_pow_le_optErasureErrProb`,
     `quarter_mul_max_p_k3_pow_le_optErasureErrProbNoMultiset`,
     `optErasureErrProbNoMultiset_le_choose_mul_add_pow`, and `erasure_nonAsymp_bounds`.
2. **Asymptotic erasure error exponent (`cor:erasure_exponent`)**:
   - `tendsto_lowRate_erasure_exponent` and `tendsto_lowRate_erasureNoMultiset_exponent`
     showing `log (1 / P_e^*) / (N * log (min (1 / p) (M * log M / log J))) → 1` whenever
     `p → 0` (`p > 0` eventually) and `J ≥ exp (M ^ (2 - α + c))`, `log J / log M → ∞`,
     `log J / (M * log M) → 0`, `N = Ω(M)`.

## Main declarations

- `Papers.arxiv_2409_01223.sum_pmf_toReal_eq_one_noisy`,
  `Papers.arxiv_2409_01223.condErrProb_detDecoder_eq_sum_noisy`,
  `Papers.arxiv_2409_01223.binomial_subset_tail_le`,
  `Papers.arxiv_2409_01223.erasureObservedSet`,
  `Papers.arxiv_2409_01223.erasureSuperCodewordDecoder`,
  `Papers.arxiv_2409_01223.quarter_mul_p_pow_le_optErasureErrProb`,
  `Papers.arxiv_2409_01223.quarter_mul_max_p_div_pow_le_optErasureErrProb`,
  `Papers.arxiv_2409_01223.quarter_mul_max_p_k3_pow_le_optErasureErrProbNoMultiset`,
  `Papers.arxiv_2409_01223.optErasureErrProbNoMultiset_le_choose_mul_add_pow`,
  `Papers.arxiv_2409_01223.erasure_nonAsymp_bounds`,
  `Papers.arxiv_2409_01223.tendsto_lowRate_noisy_squeeze`,
  `Papers.arxiv_2409_01223.tendsto_lowRate_erasure_exponent`,
  `Papers.arxiv_2409_01223.tendsto_lowRate_erasureNoMultiset_exponent`.

## Source correspondence (`main.tex`, `arXiv:2409.01223`)

- `\label{thm:erasure_non_asymp}` (`main.tex:663-674`): `erasure_nonAsymp_bounds`,
  `quarter_mul_max_p_div_pow_le_optErasureErrProb`,
  `optErasureErrProbNoMultiset_le_choose_mul_add_pow`.
- `\label{cor:erasure_exponent}` (`main.tex:678-711`): `tendsto_lowRate_erasure_exponent`,
  `tendsto_lowRate_erasureNoMultiset_exponent`.

## Formalization Notes

None in the erasure model subsection.
-/

public section

namespace Papers.arxiv_2409_01223

open Filter unitInterval
open scoped BigOperators ENNReal Finset Topology

/-! ### 1. Common PMF and Counting Helpers -/

section Helpers

/-- Sum of real probabilities of a `PMF` over a finite type equals `1`. -/
theorem sum_pmf_toReal_eq_one_noisy {α : Type*} [Fintype α] (P : PMF α) :
    ∑ a : α, (P a).toReal = 1 := by
  have h1 : ∑ a : α, P a = 1 :=
    (tsum_fintype (L := SummationFilter.unconditional α) (fun a ↦ P a)).symm.trans P.tsum_coe
  rw [← ENNReal.toReal_sum fun a _ ↦ PMF.apply_ne_top P a, h1, ENNReal.toReal_one]

private lemma exists_superset_card_eq_noisy {α : Type*}
    {T S : Finset α} {K : ℕ} (hTS : T ⊆ S) (hTK : T.card ≤ K) (hKS : K ≤ S.card) :
    ∃ U ∈ S.powersetCard K, T ⊆ U := by
  classical
  have hdiff : K - T.card ≤ (S \ T).card := by rw [Finset.card_sdiff_of_subset hTS]; omega
  obtain ⟨W, hWS, hWcard⟩ := Finset.exists_subset_card_eq hdiff
  have hdisj : Disjoint T W :=
    Finset.disjoint_left.mpr fun _ hxT hxW ↦ (Finset.mem_sdiff.mp (hWS hxW)).2 hxT
  refine ⟨T ∪ W, Finset.mem_powersetCard.mpr ⟨Finset.union_subset hTS
    (hWS.trans Finset.sdiff_subset), by rw [Finset.card_union_of_disjoint hdisj, hWcard]; omega⟩,
    Finset.subset_union_left⟩

/-- Conditional error probability of a deterministic decoder equals the `outputLaw` mass on
outputs decoding away from the transmitted message. -/
theorem condErrProb_detDecoder_eq_sum_noisy {β : Type*} [Fintype β] {Q M J N : ℕ}
    (hM : 0 < M) (A : OuterCodeword Q M) (T : Fin Q → PMF β)
    (d : (Fin N → β) → Fin J) (m : Fin J) :
    condErrProb hM A T (detDecoder d) m =
      ∑ y : Fin N → β with d y ≠ m, (outputLaw N A.1 A.2 hM T y).toReal := by
  classical
  let P := outputLaw N A.1 A.2 hM T
  have hbind : ((P.bind (detDecoder d)) m).toReal = ∑ y : Fin N → β with d y = m, (P y).toReal := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun y _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ y) (PMF.apply_ne_top _ m), Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [ENNReal.toReal_mul, detDecoder_apply, PMF.pure_apply]
    by_cases hy : m = d y <;> simp [hy, eq_comm]
  rw [condErrProb_def]
  change 1 - ((P.bind (detDecoder d)) m).toReal = ∑ y : Fin N → β with d y ≠ m, (P y).toReal
  linarith [sum_pmf_toReal_eq_one_noisy P,
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin N → β ↦ d y = m)
      fun y ↦ (P y).toReal]

private lemma sum_sampleLaw_subset_eq_pow {α : Type*} [Fintype α] (N : ℕ) (P : PMF α)
    (p : α → Prop) [DecidablePred p] :
    (∑ s : Fin N → α with ∀ r : Fin N, p (s r), (sampleLaw N P s).toReal) =
      (∑ a : α with p a, (P a).toReal) ^ N := by
  have hterm : ∀ s : Fin N → α,
      (if ∀ r : Fin N, p (s r) then (sampleLaw N P s).toReal else 0) =
        ∏ r : Fin N, if p (s r) then (P (s r)).toReal else 0 := fun s ↦ by
    by_cases hs : ∀ r : Fin N, p (s r)
    · rw [ite_eq_left hs, sampleLaw_apply, ENNReal.toReal_prod]
      exact Finset.prod_congr rfl fun r _ ↦ (ite_eq_left (hs r)).symm
    · rw [ite_eq_right hs]
      push Not at hs; rcases hs with ⟨r, hr⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)).symm
  rw [Finset.sum_filter]; simp_rw [hterm]
  rw [← Fintype.prod_sum fun _ : Fin N ↦ fun a : α ↦ if p a then (P a).toReal else 0,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_filter]

/-- Binomial tail bound under `sampleLaw N P`: the probability that at least `k` coordinates
satisfy `bad` is at most `(N.choose k) * (∑ a with bad a, (P a).toReal) ^ k`. -/
theorem binomial_subset_tail_le {α : Type*} [Fintype α] (N : ℕ) (P : PMF α)
    (bad : α → Prop) [DecidablePred bad] (k : ℕ) :
    (∑ s : Fin N → α with k ≤ #{r : Fin N | bad (s r)}, (sampleLaw N P s).toReal) ≤
      (N.choose k : ℝ) * (∑ a : α with bad a, (P a).toReal) ^ k := by
  classical
  let q : ℝ := ∑ a : α with bad a, (P a).toReal
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  let F : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard k
  have hpt : ∀ s : Fin N → α,
      (if k ≤ #{r : Fin N | bad (s r)} then (sampleLaw N P s).toReal else 0) ≤
        ∑ S ∈ F, if ∀ r ∈ S, bad (s r) then (sampleLaw N P s).toReal else 0 := fun s ↦ by
    by_cases hs : k ≤ #{r : Fin N | bad (s r)}
    · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hs
      have hSmem : S ∈ F := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
      have hSbad : ∀ r ∈ S, bad (s r) := fun r hr ↦ (Finset.mem_filter.mp (hSsub hr)).2
      rw [ite_eq_left hs]
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun J ↦ if ∀ r ∈ J, bad (s r) then (sampleLaw N P s).toReal else 0)
        (fun _ _ ↦ by split_ifs <;> positivity) hSmem)
      rw [ite_eq_left hSbad]
    · rw [ite_eq_right hs]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hsingle : ∀ S ∈ F,
      (∑ s : Fin N → α with ∀ r ∈ S, bad (s r), (sampleLaw N P s).toReal) ≤ q ^ k := fun S hS ↦ by
    have hterm : ∀ s : Fin N → α,
        (if ∀ r ∈ S, bad (s r) then (sampleLaw N P s).toReal else 0) =
          ∏ r : Fin N, if r ∈ S then (if bad (s r) then (P (s r)).toReal else 0)
            else (P (s r)).toReal := fun s ↦ by
      by_cases hs : ∀ r ∈ S, bad (s r)
      · rw [ite_eq_left hs, sampleLaw_apply, ENNReal.toReal_prod]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        by_cases hr : r ∈ S <;> simp [hr, hs]
      · rw [ite_eq_right hs]
        push Not at hs; obtain ⟨r₀, hr₀, hbad⟩ := hs
        exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀, hbad])).symm
    rw [Finset.sum_filter]; simp_rw [hterm]
    rw [← Fintype.prod_sum fun r (a : α) ↦
        if r ∈ S then (if bad a then (P a).toReal else 0) else (P a).toReal]
    have hprod_le : (∏ r : Fin N, ∑ a : α,
        if r ∈ S then (if bad a then (P a).toReal else 0) else (P a).toReal) ≤
        ∏ r : Fin N, if r ∈ S then q else 1 := by
      refine Finset.prod_le_prod₀ (fun r _ ↦ Finset.sum_nonneg fun a _ ↦ ?_) fun r _ ↦ ?_
      · split_ifs <;> positivity
      · by_cases hr : r ∈ S
        · simp [hr, q, Finset.sum_filter]
        · simpa [hr] using (sum_pmf_toReal_eq_one_noisy P).le
    refine hprod_le.trans_eq ?_
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Finset.filter_univ_mem,
      (Finset.mem_powersetCard.mp hS).2]
  calc (∑ s : Fin N → α with k ≤ #{r : Fin N | bad (s r)}, (sampleLaw N P s).toReal)
      = ∑ s : Fin N → α, if k ≤ #{r : Fin N | bad (s r)} then (sampleLaw N P s).toReal else 0 :=
        Finset.sum_filter _ _
    _ ≤ ∑ s : Fin N → α, ∑ S ∈ F,
          if ∀ r ∈ S, bad (s r) then (sampleLaw N P s).toReal else 0 :=
        Finset.sum_le_sum fun s _ ↦ hpt s
    _ = ∑ S ∈ F, ∑ s : Fin N → α with ∀ r ∈ S, bad (s r), (sampleLaw N P s).toReal := by
        rw [Finset.sum_comm]; simp_rw [← Finset.sum_filter]
    _ ≤ ∑ _S ∈ F, q ^ k := Finset.sum_le_sum hsingle
    _ = (N.choose k : ℝ) * q ^ k := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

end Helpers

/-! ### 2. Erasure Sequencing Error Model (`thm:erasure_non_asymp`, `cor:erasure_exponent`) -/

section ErasureModel

/-- Set of non-erased molecules observed in a length-`N` erasure-channel output vector
`y : Fin N → Option (Fin Q)`. -/
def erasureObservedSet {Q N : ℕ} (y : Fin N → Option (Fin Q)) : Finset (Fin Q) :=
  (Finset.univ : Finset (Fin N)).biUnion fun r ↦ Option.toFinset (y r)

theorem erasureObservedSet_def {Q N : ℕ} (y : Fin N → Option (Fin Q)) :
    erasureObservedSet y =
      (Finset.univ : Finset (Fin N)).biUnion fun r ↦ Option.toFinset (y r) := by rfl

@[simp, grind =]
theorem mem_erasureObservedSet_iff {Q N : ℕ} (y : Fin N → Option (Fin Q)) (x : Fin Q) :
    x ∈ erasureObservedSet y ↔ ∃ r : Fin N, y r = some x := by
  simp [erasureObservedSet_def]

/-- Outer decoder for the erasure model: searches for a unique codeword containing all observed
(non-erased) molecules `erasureObservedSet y`. -/
def erasureSuperCodewordDecoder {Q M J N : ℕ} (hJ : 0 < J) (C : OuterCodebook Q M J)
    (y : Fin N → Option (Fin Q)) : Fin J :=
  superCodewordSetDecoder hJ C (erasureObservedSet y)

theorem erasureSuperCodewordDecoder_def {Q M J N : ℕ} (hJ : 0 < J) (C : OuterCodebook Q M J)
    (y : Fin N → Option (Fin Q)) :
    erasureSuperCodewordDecoder hJ C y = superCodewordSetDecoder hJ C (erasureObservedSet y) := by
  rfl

/-- If `i : Fin J` is the unique codeword whose support contains all non-erased observed molecules,
then `erasureSuperCodewordDecoder hJ C y = i`. -/
theorem erasureSuperCodewordDecoder_eq_of_unique {Q M J N : ℕ} (hJ : 0 < J)
    (C : OuterCodebook Q M J) (y : Fin N → Option (Fin Q)) (i : Fin J)
    (hi : erasureObservedSet y ⊆ (C i).1.toFinset)
    (huniq : ∀ j : Fin J, erasureObservedSet y ⊆ (C j).1.toFinset → j = i) :
    erasureSuperCodewordDecoder hJ C y = i :=
  superCodewordSetDecoder_eq_of_unique hJ C (erasureObservedSet y) i hi huniq

/-- Converse half (all-erasure event) of Theorem `thm:erasure_non_asymp` (`main.tex:666, 701`):
for `0 < Q`, `0 < M`, `2 ≤ J`, `N : ℕ`, and `p : unitInterval`,
`(1 / 4 : ℝ) * (p : ℝ) ^ N ≤ optErasureErrProb Q M J N hM p`. -/
theorem quarter_mul_p_pow_le_optErasureErrProb {Q M J N : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hJ2 : 2 ≤ J) (p : I) :
    (1 / 4 : ℝ) * (p : ℝ) ^ N ≤ optErasureErrProb Q M J N hM p := by
  rw [optErasureErrProb_def, le_optErrProb_iff hQ hM (by omega : 0 < J)]
  intro C dec
  let y₀ : Fin N → Option (Fin Q) := fun _ ↦ none
  have hsingle_none : ∀ (A : OuterCodeword Q M),
      (((singleSamplePMF A.1 A.2 hM).bind (erasureChannel Q p)) none).toReal = (p : ℝ) := by
    intro A
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun x _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ x) (PMF.apply_ne_top _ none)]
    have hsum1 : ∑ x : Fin Q, (singleSamplePMF A.1 A.2 hM x).toReal = 1 :=
      sum_pmf_toReal_eq_one_noisy _
    calc ∑ x : Fin Q, ((singleSamplePMF A.1 A.2 hM x) * erasureChannel Q p x none).toReal
        = ∑ x : Fin Q, (singleSamplePMF A.1 A.2 hM x).toReal * (p : ℝ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [ENNReal.toReal_mul, erasureChannel_apply_none, ENNReal.coe_toReal, coe_toNNReal]
      _ = (p : ℝ) := by rw [← Finset.sum_mul, hsum1, one_mul]
  have hy0_prob : ∀ m : Fin J,
      (outputLaw N (C m).1 (C m).2 hM (erasureChannel Q p) y₀).toReal = (p : ℝ) ^ N := fun m ↦ by
    rw [outputLaw_def, sampleLaw_apply, ENNReal.toReal_prod]
    simp only [y₀, hsingle_none, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcond_lb : ∀ m : Fin J,
      (p : ℝ) ^ N * (1 - (dec y₀ m).toReal) ≤
        condErrProb hM (C m) (erasureChannel Q p) dec m := fun m ↦ by
    rw [condErrProb_def]
    have hsum : (((outputLaw N (C m).1 (C m).2 hM (erasureChannel Q p)).bind dec) m).toReal =
        ∑ y : Fin N → Option (Fin Q),
          (outputLaw N (C m).1 (C m).2 hM (erasureChannel Q p) y).toReal * (dec y m).toReal := by
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun y _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ y) (PMF.apply_ne_top _ m)]
      exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
    have h1y0 : 1 - (outputLaw N (C m).1 (C m).2 hM (erasureChannel Q p) y₀).toReal =
        ∑ y ∈ Finset.univ.erase y₀,
          (outputLaw N (C m).1 (C m).2 hM (erasureChannel Q p) y).toReal := by
      have htot := sum_pmf_toReal_eq_one_noisy (outputLaw N (C m).1 (C m).2 hM (erasureChannel Q p))
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y₀)] at htot
      linarith
    have hrest_le : ∑ y ∈ Finset.univ.erase y₀,
          (outputLaw N (C m).1 (C m).2 hM (erasureChannel Q p) y).toReal * (dec y m).toReal ≤
        ∑ y ∈ Finset.univ.erase y₀,
          (outputLaw N (C m).1 (C m).2 hM (erasureChannel Q p) y).toReal := by
      refine Finset.sum_le_sum fun y _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (dec y).coe_le_one m)
    rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y₀), hy0_prob m]
    rw [hy0_prob m] at h1y0
    linarith [h1y0, hrest_le]
  have hsum_dec : ∑ m : Fin J, (dec y₀ m).toReal = 1 := sum_pmf_toReal_eq_one_noisy (dec y₀)
  have hsum_lb : (p : ℝ) ^ N * ((J : ℝ) - 1) ≤
      ∑ m : Fin J, condErrProb hM (C m) (erasureChannel Q p) dec m := by
    calc (p : ℝ) ^ N * ((J : ℝ) - 1)
        = ∑ m : Fin J, (p : ℝ) ^ N * (1 - (dec y₀ m).toReal) := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_dec, mul_one, mul_comm (J : ℝ)]
      _ ≤ ∑ m : Fin J, condErrProb hM (C m) (erasureChannel Q p) dec m :=
          Finset.sum_le_sum fun m _ ↦ hcond_lb m
  rw [avgErrProb_def]
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr (by omega)
  have hpN_nn : (0 : ℝ) ≤ (p : ℝ) ^ N := pow_nonneg p.2.1 N
  have hJ_quarter : (1 / 4 : ℝ) * (J : ℝ) ≤ (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ J := by exact_mod_cast hJ2
    linarith
  calc (1 / 4 : ℝ) * (p : ℝ) ^ N
      = (J : ℝ)⁻¹ * ((p : ℝ) ^ N * ((1 / 4 : ℝ) * (J : ℝ))) := by field_simp [hJpos.ne']
    _ ≤ (J : ℝ)⁻¹ * ((p : ℝ) ^ N * ((J : ℝ) - 1)) := by gcongr
    _ ≤ (J : ℝ)⁻¹ * ∑ m : Fin J, condErrProb hM (C m) (erasureChannel Q p) dec m :=
        mul_le_mul_of_nonneg_left hsum_lb (by positivity)

/-- Converse bound of Theorem `thm:erasure_non_asymp` (`main.tex:666`): for `0 < Q`, `0 < M`,
`4 ≤ J`, `N : ℕ`, and `p : unitInterval`,
`(1 / 4 : ℝ) * (max (p : ℝ) ((separationK2 Q M J : ℝ) / M)) ^ N ≤ optErasureErrProb Q M J N hM p`.
-/
theorem quarter_mul_max_p_div_pow_le_optErasureErrProb {Q M J N : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hJ : 4 ≤ J) (p : I) :
    (1 / 4 : ℝ) * (max (p : ℝ) ((separationK2 Q M J : ℝ) / M)) ^ N ≤
      optErasureErrProb Q M J N hM p := by
  have h1 := quarter_mul_p_pow_le_optErasureErrProb (N := N) hQ hM (by omega : 2 ≤ J) p
  have h2 := (quarter_mul_separationK2_pow_le_optNoiselessErrProb (N := N) hQ hM hJ).trans
    (optNoiselessErrProb_le_optErrProb hQ hM (by omega : 0 < J) (erasureChannel Q p))
  rw [← optErasureErrProb_def] at h2
  rcases le_total (p : ℝ) ((separationK2 Q M J : ℝ) / M) with hle | hle
  · simpa [max_eq_right hle] using h2
  · simpa [max_eq_left hle] using h1

/-- Multiset-free `K_3` converse for the erasure channel: when `M ≤ Q`, `0 < M`, and `4 ≤ J`,
`(1 / 4 : ℝ) * (max (p : ℝ) ((separationK3 Q M J : ℝ) / M)) ^ N ≤ optErasureErrProbNoMultiset`.
-/
theorem quarter_mul_max_p_k3_pow_le_optErasureErrProbNoMultiset {Q M J N : ℕ}
    (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 4 ≤ J) (p : I) :
    (1 / 4 : ℝ) * (max (p : ℝ) ((separationK3 Q M J : ℝ) / M)) ^ N ≤
      optErasureErrProbNoMultiset Q M J N hM p := by
  have hQ : 0 < Q := lt_of_lt_of_le hM hMQ
  have hmono : optErasureErrProb Q M J N hM p ≤ optErasureErrProbNoMultiset Q M J N hM p := by
    rw [optErasureErrProb_def, optErasureErrProbNoMultiset_def]
    exact optErrProb_le_optErrProbNoMultiset hMQ hM (by omega : 0 < J) (erasureChannel Q p)
  have h1 :=
    (quarter_mul_p_pow_le_optErasureErrProb (N := N) hQ hM (by omega : 2 ≤ J) p).trans hmono
  have hT : (fun x : Fin Q ↦ (noiselessChannel Q x).bind (erasureChannel Q p)) =
      erasureChannel Q p := funext fun x ↦ by
    rw [noiselessChannel_apply, PMF.pure_bind]
  have h2_mono : optNoiselessErrProbNoMultiset Q M J N hM ≤
      optErasureErrProbNoMultiset Q M J N hM p := by
    rw [optNoiselessErrProbNoMultiset_def, optErasureErrProbNoMultiset_def]
    simpa [hT] using optErrProbNoMultiset_mono_postprocess hMQ hM (by omega : 0 < J)
      (noiselessChannel Q) (erasureChannel Q p)
  have h2 := (quarter_mul_separationK3_pow_le_optNoiselessErrProbNoMultiset
    (N := N) hMQ hM hJ).trans h2_mono
  rcases le_total (p : ℝ) ((separationK3 Q M J : ℝ) / M) with hle | hle
  · simpa [max_eq_right hle] using h2
  · simpa [max_eq_left hle] using h1

/-- Achievability bound of Theorem `thm:erasure_non_asymp` (`main.tex:666-672`): for `M ≤ Q`,
`0 < M`, `1 ≤ J`, `N : ℕ`, and `p : unitInterval`,
`optErasureErrProbNoMultiset Q M J N hM p ≤ (M.choose K_1 : ℝ) * ((p : ℝ) + K_1 / M) ^ N`. -/
theorem optErasureErrProbNoMultiset_le_choose_mul_add_pow {Q M J N : ℕ}
    (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 1 ≤ J) (p : I) :
    optErasureErrProbNoMultiset Q M J N hM p ≤
      (M.choose (separationK1 Q M J) : ℝ) *
        ((p : ℝ) + (separationK1 Q M J : ℝ) / M) ^ N := by
  classical
  obtain ⟨C, hC_free, hC_inter⟩ := exists_codebook_separationK1 hMQ J
  let K₁ : ℕ := separationK1 Q M J
  let d := erasureSuperCodewordDecoder (N := N) hJ C
  have hKM : K₁ ≤ M := separationK1_le_card hMQ J
  have hcond : ∀ i : Fin J,
      condErrProb hM (C i) (erasureChannel Q p) (detDecoder d) i ≤
        (M.choose K₁ : ℝ) * ((p : ℝ) + (K₁ : ℝ) / M) ^ N := fun i ↦ by
    have hCi_nodup : (C i).1.Nodup := (isMultisetFree_iff _).mp hC_free i
    have hCi_card : (C i).1.toFinset.card = M :=
      (Multiset.toFinset_card_of_nodup hCi_nodup).trans (C i).2
    let P := outputLaw N (C i).1 (C i).2 hM (erasureChannel Q p)
    let Pe := (singleSamplePMF (C i).1 (C i).2 hM).bind (erasureChannel Q p)
    have herr_eq : condErrProb hM (C i) (erasureChannel Q p) (detDecoder d) i =
        ∑ y : Fin N → Option (Fin Q) with d y ≠ i, (P y).toReal :=
      condErrProb_detDecoder_eq_sum_noisy hM (C i) (erasureChannel Q p) d i
    have herr_sub : ∀ y : Fin N → Option (Fin Q), d y ≠ i → (P y).toReal ≠ 0 →
        ∃ U ∈ (C i).1.toFinset.powersetCard K₁,
          ∀ r : Fin N, y r = none ∨ ∃ x ∈ U, y r = some x := fun y hdy hPne ↦ by
      have hsub : erasureObservedSet y ⊆ (C i).1.toFinset := by
        rw [Finset.subset_iff]; intro x hx
        rcases (mem_erasureObservedSet_iff y x).mp hx with ⟨r, hr⟩
        by_contra hxi
        have hPr0 : Pe (some x) = 0 := by
          rw [PMF.bind_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun x' _ ↦ ?_
          by_cases hx' : x = x'
          · simp [singleSamplePMF_apply, Multiset.count_eq_zero.mpr (by simpa [hx'] using hxi)]
          · simp [erasureChannel_apply_some, hx']
        exact hPne (by
          rw [show P = sampleLaw N Pe from outputLaw_def _ _ _ _ _, sampleLaw_apply,
            Finset.prod_eq_zero (Finset.mem_univ r) (hr ▸ hPr0), ENNReal.toReal_zero])
      have hcard_le : (erasureObservedSet y).card ≤ K₁ := by
        by_contra hgt; push Not at hgt; apply hdy
        refine erasureSuperCodewordDecoder_eq_of_unique hJ C y i hsub fun j hj ↦ ?_
        by_contra hji
        have hinter : ((C i).1.toFinset ∩ (C j).1.toFinset).card ≤ K₁ := by
          rw [← codewordInterCard_eq_toFinset_inter_card hCi_nodup]
          exact hC_inter i j (fun h ↦ hji h.symm)
        have := (Finset.card_le_card (Finset.subset_inter hsub hj)).trans hinter
        omega
      obtain ⟨U, hUmem, hTU⟩ :=
        exists_superset_card_eq_noisy hsub hcard_le (le_trans hKM hCi_card.symm.le)
      refine ⟨U, hUmem, fun r ↦ ?_⟩
      cases hyr : y r with
      | none => exact Or.inl rfl
      | some x =>
          exact Or.inr ⟨x, hTU ((mem_erasureObservedSet_iff y x).mpr ⟨r, hyr⟩), rfl⟩
    have hpt : ∀ y : Fin N → Option (Fin Q),
        (if d y ≠ i then (P y).toReal else 0) ≤
          ∑ U ∈ (C i).1.toFinset.powersetCard K₁,
            if (∀ r : Fin N, y r = none ∨ ∃ x ∈ U, y r = some x) then (P y).toReal else 0 :=
      fun y ↦ by
        by_cases hy : d y ≠ i
        · by_cases hP0 : (P y).toReal = 0
          · rw [ite_eq_left hy, hP0]; exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
          · obtain ⟨U, hUmem, hUy⟩ := herr_sub y hy hP0
            rw [ite_eq_left hy]
            exact (by rw [ite_eq_left hUy] : (P y).toReal ≤ _).trans (Finset.single_le_sum
              (f := fun V ↦ if ∀ r : Fin N, y r = none ∨ ∃ x ∈ V, y r = some x then (P y).toReal
                else 0) (fun _ _ ↦ by split_ifs <;> positivity) hUmem)
        · rw [ite_eq_right hy]; exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hsingle : ∀ U ∈ (C i).1.toFinset.powersetCard K₁,
        (∑ y : Fin N → Option (Fin Q) with
            ∀ r : Fin N, y r = none ∨ ∃ x ∈ U, y r = some x, (P y).toReal) ≤
          ((p : ℝ) + (K₁ : ℝ) / M) ^ N := fun U hU ↦ by
      rw [show P = sampleLaw N Pe from outputLaw_def _ _ _ _ _,
        sum_sampleLaw_subset_eq_pow N Pe (fun o ↦ o = none ∨ ∃ x ∈ U, o = some x)]
      have hPe_none : (Pe none).toReal = (p : ℝ) := by
        rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun x _ ↦
          ENNReal.mul_ne_top (PMF.apply_ne_top _ x) (PMF.apply_ne_top _ none)]
        have h1 : ∑ x : Fin Q, (singleSamplePMF (C i).1 (C i).2 hM x).toReal = 1 :=
          sum_pmf_toReal_eq_one_noisy _
        calc ∑ x : Fin Q,
              ((singleSamplePMF (C i).1 (C i).2 hM x) * erasureChannel Q p x none).toReal
            = ∑ x : Fin Q, (singleSamplePMF (C i).1 (C i).2 hM x).toReal * (p : ℝ) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [ENNReal.toReal_mul, erasureChannel_apply_none, ENNReal.coe_toReal, coe_toNNReal]
          _ = (p : ℝ) := by rw [← Finset.sum_mul, h1, one_mul]
      have hPe_some : ∀ x : Fin Q, (Pe (some x)).toReal =
          (1 - (p : ℝ)) * (singleSamplePMF (C i).1 (C i).2 hM x).toReal := fun x ↦ by
        rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun x' _ ↦
          ENNReal.mul_ne_top (PMF.apply_ne_top _ x') (PMF.apply_ne_top _ (some x)),
          Finset.sum_eq_single x]
        · rw [ENNReal.toReal_mul, erasureChannel_apply_some, ite_eq_left rfl, ENNReal.coe_toReal]
          change (singleSamplePMF (C i).1 (C i).2 hM x).toReal * ((σ p : I) : ℝ) = _
          rw [unitInterval.coe_symm_eq]; ring
        · intro x' _ hx'
          have hx_ne : x ≠ x' := fun h ↦ hx' h.symm
          simp [erasureChannel_apply_some, hx_ne]
        · intro hmem; exact absurd (Finset.mem_univ x) hmem
      have hsplit : (∑ o : Option (Fin Q) with o = none ∨ ∃ x ∈ U, o = some x, (Pe o).toReal) ≤
          (p : ℝ) + (K₁ : ℝ) / M := by
        have hpart : ∑ o : Option (Fin Q) with o = none ∨ ∃ x ∈ U, o = some x, (Pe o).toReal ≤
            (Pe none).toReal + ∑ x ∈ U, (Pe (some x)).toReal := by
          rw [Finset.sum_filter, Fintype.sum_option]
          have hsome : (∑ x : Fin Q, if (some x = none ∨ ∃ x' ∈ U, some x = some x') then
              (Pe (some x)).toReal else 0) = ∑ x ∈ U, (Pe (some x)).toReal := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext x; simp [eq_comm]
          rw [hsome]
          simp only [true_or, ↓reduceIte, le_refl]
        have hsum_some : ∑ x ∈ U, (Pe (some x)).toReal ≤ (K₁ : ℝ) / M := by
          calc ∑ x ∈ U, (Pe (some x)).toReal
              = (1 - (p : ℝ)) * ∑ x ∈ U, (singleSamplePMF (C i).1 (C i).2 hM x).toReal := by
                simp_rw [hPe_some, Finset.mul_sum]
            _ ≤ 1 * ∑ x ∈ U, (1 : ℝ) / M := by
                refine mul_le_mul (by linarith [p.2.1]) (Finset.sum_le_sum fun x _ ↦ ?_)
                  (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) zero_le_one
                rw [singleSamplePMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
                  ENNReal.toReal_natCast]
                exact div_le_div_of_nonneg_right
                  (by exact_mod_cast Multiset.nodup_iff_count_le_one.mp hCi_nodup x) (by positivity)
            _ = (K₁ : ℝ) / M := by
                rw [one_mul, Finset.sum_const, (Finset.mem_powersetCard.mp hU).2, nsmul_eq_mul]
                ring
        linarith
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) hsplit N
    rw [herr_eq]
    calc ∑ y : Fin N → Option (Fin Q) with d y ≠ i, (P y).toReal
        = ∑ y : Fin N → Option (Fin Q), if d y ≠ i then (P y).toReal else 0 :=
          Finset.sum_filter _ _
      _ ≤ ∑ y : Fin N → Option (Fin Q), ∑ U ∈ (C i).1.toFinset.powersetCard K₁,
            if (∀ r : Fin N, y r = none ∨ ∃ x ∈ U, y r = some x) then (P y).toReal else 0 :=
          Finset.sum_le_sum fun y _ ↦ hpt y
      _ = ∑ U ∈ (C i).1.toFinset.powersetCard K₁,
            ∑ y : Fin N → Option (Fin Q) with
              ∀ r : Fin N, y r = none ∨ ∃ x ∈ U, y r = some x, (P y).toReal := by
          rw [Finset.sum_comm]; simp_rw [← Finset.sum_filter]
      _ ≤ ∑ _U ∈ (C i).1.toFinset.powersetCard K₁, ((p : ℝ) + (K₁ : ℝ) / M) ^ N :=
          Finset.sum_le_sum hsingle
      _ = (M.choose K₁ : ℝ) * ((p : ℝ) + (K₁ : ℝ) / M) ^ N := by
          rw [Finset.sum_const, Finset.card_powersetCard, hCi_card, nsmul_eq_mul]
  rw [optErasureErrProbNoMultiset_def]
  refine
    (optErrProbNoMultiset_le_avgErrProb hM (erasureChannel Q p) hC_free (detDecoder d)).trans ?_
  rw [avgErrProb_def]
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hsum : ∑ i : Fin J, condErrProb hM (C i) (erasureChannel Q p) (detDecoder d) i ≤
      (J : ℝ) * ((M.choose K₁ : ℝ) * ((p : ℝ) + (K₁ : ℝ) / M) ^ N) :=
    (Finset.sum_le_sum fun i _ ↦ hcond i).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
    (by dsimp only [K₁]; field_simp [hJpos.ne'])

/-- Theorem `thm:erasure_non_asymp` (`main.tex:663-674`): full non-asymptotic bounds under the
erasure sequencing error model for `M ≤ Q`, `0 < M`, `4 ≤ J`, `N : ℕ`, and `p : unitInterval`. -/
theorem erasure_nonAsymp_bounds {Q M J N : ℕ} (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 4 ≤ J) (p : I) :
    (1 / 4 : ℝ) * (max (p : ℝ) ((separationK2 Q M J : ℝ) / M)) ^ N ≤
        optErasureErrProb Q M J N hM p ∧
      optErasureErrProb Q M J N hM p ≤ optErasureErrProbNoMultiset Q M J N hM p ∧
      optErasureErrProbNoMultiset Q M J N hM p ≤
        (M.choose (separationK1 Q M J) : ℝ) *
          ((p : ℝ) + (separationK1 Q M J : ℝ) / M) ^ N :=
  ⟨quarter_mul_max_p_div_pow_le_optErasureErrProb (lt_of_lt_of_le hM hMQ) hM hJ p,
    by
      rw [optErasureErrProb_def, optErasureErrProbNoMultiset_def]
      exact optErrProb_le_optErrProbNoMultiset hMQ hM (by omega : 0 < J) (erasureChannel Q p),
    optErasureErrProbNoMultiset_le_choose_mul_add_pow hMQ hM (by omega) p⟩

end ErasureModel

/-! ### 3. Shared Low-Rate Noisy Squeeze Helper & Corollary `cor:erasure_exponent` -/

section ErasureExponent

private lemma exp_one_lt_four_noisy : Real.exp 1 < 4 := by
  have hneg : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
  have hpos : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    have hmul : Real.exp (1 / 3 : ℝ) * Real.exp (-1 / 3 : ℝ) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    nlinarith [Real.exp_pos (1 / 3 : ℝ)]
  have hcube : Real.exp 1 = (Real.exp (1 / 3 : ℝ)) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  linarith [pow_le_pow_left₀ (Real.exp_pos _).le hpos 3]

private lemma eventually_Q_J_scaling_noisy {α c cN : ℝ} {Q J N : ℕ → ℕ}
    (hα : 1 < α) (hc : 0 < c) (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M) / Real.log M) atTop (𝓝 α))
    (hJ_lo : ∀ᶠ M : ℕ in atTop, Real.exp ((M : ℝ) ^ (2 - α + c)) ≤ J M)
    (hJ_hi : Tendsto (fun M : ℕ ↦ Real.log (J M) / Real.log M) atTop atTop)
    (hJ_sub : Tendsto (fun M : ℕ ↦ Real.log (J M) / ((M : ℝ) * Real.log M)) atTop (𝓝 0)) :
    (∀ᶠ M : ℕ in atTop, 1 ≤ Q M ∧ M ≤ Q M ∧ 4 ≤ J M ∧ 1 < Real.log (J M)) ∧
      (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ M : ℕ in atTop,
        (separationK1 (Q M) M (J M) : ℝ) ≤ C₁ * (Real.log (J M) / Real.log M)) ∧
      (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ M : ℕ in atTop,
        C₂ * (Real.log (J M) / Real.log M) ≤ (separationK2 (Q M) M (J M) : ℝ)) ∧
      Tendsto (fun M : ℕ ↦ (M : ℝ) * Real.log M / Real.log (J M)) atTop atTop := by
  have hlogM : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hQ_rpow_lo : ∀ᶠ M : ℕ in atTop, (M : ℝ) ^ ((1 + α) / 2) ≤ (Q M : ℝ) := by
    filter_upwards [eventually_ge_atTop 2,
      hQ.eventually (Ioi_mem_nhds (by linarith : (1 + α) / 2 < α))] with M hM2 hQM
    have hMpos : (0 : ℝ) < M := by positivity
    have hlogM_pos := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
    have hlt : ((1 + α) / 2) * Real.log M < Real.log (Q M) := (lt_div_iff₀ hlogM_pos).mp hQM
    have hQpos : (0 : ℝ) < Q M := by
      by_contra h0
      have hQ0 : Q M = 0 := by exact_mod_cast le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
      rw [hQ0, Nat.cast_zero, Real.log_zero] at hlt
      nlinarith [show (0 : ℝ) < (1 + α) / 2 by linarith]
    rw [← Real.exp_log hQpos, Real.rpow_def_of_pos hMpos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hMQ_ev : ∀ᶠ M : ℕ in atTop, 1 ≤ Q M ∧ M ≤ Q M := by
    filter_upwards [eventually_ge_atTop 1, hQ_rpow_lo] with M hM1 hpow
    have hM1R : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have hMp : (M : ℝ) ≤ (M : ℝ) ^ ((1 + α) / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hM1R (by linarith : (1 : ℝ) ≤ (1 + α) / 2)
    have hMQ : M ≤ Q M := by exact_mod_cast hMp.trans hpow
    exact ⟨by omega, hMQ⟩
  have hJ_pos_ev : ∀ᶠ M : ℕ in atTop, 4 ≤ J M ∧ 1 < Real.log (J M) := by
    filter_upwards [eventually_ge_atTop 2,
      hJ_hi.eventually_ge_atTop (Real.log 4 / Real.log 2 + 1)] with M hM2 hJM
    have hlogM_pos := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
    have hlog_le : Real.log 4 ≤ (Real.log 4 / Real.log 2) * Real.log M := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num))]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by exact_mod_cast hM2))
        (Real.log_nonneg (by norm_num))
    have hlog4 : Real.log 4 < Real.log (J M) := by nlinarith [(le_div_iff₀ hlogM_pos).mp hJM]
    have h4 : 4 ≤ J M := by
      by_contra hlt
      rcases Nat.eq_zero_or_pos (J M) with h0 | hpos
      · rw [h0, Nat.cast_zero, Real.log_zero] at hlog4
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
      · exact absurd (Real.log_le_log (by exact_mod_cast hpos : (0 : ℝ) < J M)
          (by exact_mod_cast (by omega : J M ≤ 4))) (not_le.mpr hlog4)
    exact ⟨h4, ((Real.log_exp 1).symm.trans_lt
      (Real.log_lt_log (Real.exp_pos 1) exp_one_lt_four_noisy)).trans hlog4⟩
  let δ : ℝ := min ((α - 1) / 2) (c / 2)
  have hQ₁ : ∀ᶠ M : ℕ in atTop, (M : ℝ) ^ (α - δ) ≤ (Q M : ℝ) := by
    have hβ : α - δ < α := by
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      linarith
    filter_upwards [eventually_ge_atTop 2, hQ.eventually (Ioi_mem_nhds hβ)] with M hM2 hQM
    have hMpos : (0 : ℝ) < M := by positivity
    have hlogM_pos := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
    have hlt : (α - δ) * Real.log M < Real.log (Q M) := (lt_div_iff₀ hlogM_pos).mp hQM
    have hαδ_pos : 0 < α - δ := by dsimp [δ]; linarith [min_le_left ((α - 1) / 2) (c / 2)]
    have hQpos : (0 : ℝ) < Q M := by
      by_contra h0
      have hQ0 : Q M = 0 := by exact_mod_cast le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
      rw [hQ0, Nat.cast_zero, Real.log_zero] at hlt; nlinarith
    rw [← Real.exp_log hQpos, Real.rpow_def_of_pos hMpos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hJ_lo₁ : ∀ᶠ M : ℕ in atTop, Real.exp ((M : ℝ) ^ (2 - (α - δ) + (c - δ))) ≤ J M := by
    simpa [show 2 - (α - δ) + (c - δ) = 2 - α + c by ring] using hJ_lo
  have hK1 := eventually_separationK1_le_mul_log_div_log
    (by dsimp [δ]; linarith [min_le_left ((α - 1) / 2) (c / 2)])
    (by dsimp [δ]; linarith [min_le_right ((α - 1) / 2) (c / 2)]) hQ₁ hJ_lo₁ hJ_hi
  have hQ₂ : ∀ᶠ M : ℕ in atTop, (Q M : ℝ) ≤ (1 : ℝ) * (M : ℝ) ^ (α + 1) := by
    filter_upwards [eventually_ge_atTop 2, hQ.eventually (Iio_mem_nhds (by linarith : α < α + 1))]
      with M hM2 hQM
    have hlogM_pos := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
    rcases Nat.eq_zero_or_pos (Q M) with h0 | hQpos
    · rw [h0, Nat.cast_zero, one_mul]; positivity
    · have hlt : Real.log (Q M) < (α + 1) * Real.log M := (div_lt_iff₀ hlogM_pos).mp hQM
      rw [one_mul, ← Real.exp_log (by exact_mod_cast hQpos : (0 : ℝ) < Q M),
        Real.rpow_def_of_pos (by positivity)]
      exact Real.exp_le_exp.mpr (by linarith)
  have hJ_ub₂ : ∀ᶠ M : ℕ in atTop, (J M : ℝ) ≤ 2 * (M : ℝ) ^ ((α + 1) * M) := by
    filter_upwards [eventually_ge_atTop 2,
      hJ_sub.eventually (Iio_mem_nhds (by linarith : 0 < α + 1))] with M hM2 hJM
    have hlogM_pos := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
    have hlt := (div_lt_iff₀ (mul_pos (by positivity) hlogM_pos)).mp hJM
    rcases Nat.eq_zero_or_pos (J M) with h0 | hJpos
    · rw [h0, Nat.cast_zero]; positivity
    · have hle : (J M : ℝ) ≤ (M : ℝ) ^ ((α + 1) * M) := by
        rw [← Real.exp_log (by exact_mod_cast hJpos : (0 : ℝ) < J M),
          Real.rpow_def_of_pos (by positivity)]
        exact Real.exp_le_exp.mpr (by nlinarith)
      linarith [show (0 : ℝ) ≤ (M : ℝ) ^ ((α + 1) * M) by positivity]
  have hK2 := eventually_mul_log_div_log_le_separationK2
    (by linarith : 1 < α + 1) le_rfl (hMQ_ev.mono fun _ h ↦ h.1) hQ₂ hJ_hi hJ_ub₂
  have hinv : Tendsto (fun M : ℕ ↦ (M : ℝ) * Real.log M / Real.log (J M)) atTop atTop := by
    have ht : Tendsto (fun M : ℕ ↦ (Real.log (J M) / ((M : ℝ) * Real.log M))⁻¹) atTop atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hJ_sub, ?_⟩)
      filter_upwards [eventually_ge_atTop 2, hJ_pos_ev] with M hM2 ⟨_, hlogJ⟩
      exact div_pos (by linarith) (mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hM2)))
    exact ht.congr' (Eventually.of_forall fun M ↦ inv_div _ _)
  have _ := hcN
  have _ := hN
  refine ⟨?_, hK1, hK2, hinv⟩
  filter_upwards [hMQ_ev, hJ_pos_ev] with M hMQ hJ
  exact ⟨hMQ.1, hMQ.2, hJ.1, hJ.2⟩

/-- Shared asymptotic squeeze lemma for Section V noisy low-rate models (`cor:erasure_exponent`,
`cor:adv_exponent`, `cor:rand_exponent`): given `P M hM` sandwiched between
`(1 / 4) * (max (convTerm M) (K_2 / M)) ^ (N M)` and
`C_pre ^ M * poly M * C_base ^ (N M) * (max (achTerm M) (K_1 / M)) ^ (N M - slack M)` (with
real power `rpow`, covering `N - 0` and `N - γ` for Random), where `poly M ≤ (N M) ^ 3`,
`eff M → 0`, `log (1 / convTerm M) / log (1 / eff M) → 1`,
`log (1 / achTerm M) / log (1 / eff M) → 1`, and `slack M / N M → 0`, the normalized exponent
against `N M * log (min (1 / eff M) (M * log M / log (J M)))` converges to `1`. -/
theorem tendsto_lowRate_noisy_squeeze {α c cN : ℝ} {Q J N : ℕ → ℕ}
    (hα : 1 < α) (hc : 0 < c) (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M) / Real.log M) atTop (𝓝 α))
    (hJ_lo : ∀ᶠ M : ℕ in atTop, Real.exp ((M : ℝ) ^ (2 - α + c)) ≤ J M)
    (hJ_hi : Tendsto (fun M : ℕ ↦ Real.log (J M) / Real.log M) atTop atTop)
    (hJ_sub : Tendsto (fun M : ℕ ↦ Real.log (J M) / ((M : ℝ) * Real.log M)) atTop (𝓝 0))
    {eff : ℕ → ℝ} (heff_pos : ∀ᶠ M : ℕ in atTop, 0 < eff M)
    (heff_lim : Tendsto eff atTop (𝓝 0))
    {convTerm achTerm slack : ℕ → ℝ} {C_pre C_base : ℝ} {d_poly : ℕ}
    (hC_pre : 0 < C_pre) (hC_base : 0 < C_base)
    (hslack_nn : ∀ᶠ M : ℕ in atTop, 0 ≤ slack M)
    (hslack_div : Tendsto (fun M : ℕ ↦ slack M / (N M : ℝ)) atTop (𝓝 0))
    (hconv_pos : ∀ᶠ M : ℕ in atTop, 0 < convTerm M)
    (hconv_lim : Tendsto (fun M : ℕ ↦ Real.log (1 / convTerm M) / Real.log (1 / eff M)) atTop (𝓝 1))
    (hach_pos : ∀ᶠ M : ℕ in atTop, 0 < achTerm M)
    (hach_lim : Tendsto (fun M : ℕ ↦ Real.log (1 / achTerm M) / Real.log (1 / eff M)) atTop (𝓝 1))
    (P : (M : ℕ) → 0 < M → ℝ)
    (hP_lo : ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      (1 / 4 : ℝ) * (max (convTerm M) ((separationK2 (Q M) M (J M) : ℝ) / M)) ^ (N M) ≤ P M hM)
    (hP_hi : ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      P M hM ≤ (N M : ℝ) ^ d_poly * C_pre ^ M * C_base ^ (N M) *
        (max (achTerm M) ((separationK1 (Q M) M (J M) : ℝ) / M)) ^
          ((N M : ℝ) - slack M)) :
    Tendsto (fun M : ℕ ↦
      if hM : 0 < M then
        Real.log (1 / P M hM) /
          ((N M : ℝ) * Real.log (min (1 / eff M) ((M : ℝ) * Real.log M / Real.log (J M))))
      else 0) atTop (𝓝 1) := by
  obtain ⟨hMJQ_ev, ⟨C₁, hC₁, hK₁_ub⟩, ⟨C₂, hC₂, hK₂_lb⟩, hinv_atTop⟩ :=
    eventually_Q_J_scaling_noisy hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub
  have hlogM_atTop : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hN_atTop : Tendsto (fun M : ℕ ↦ (N M : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hN (tendsto_natCast_atTop_atTop.const_mul_atTop hcN)
  have heff_inv_atTop : Tendsto (fun M : ℕ ↦ 1 / eff M) atTop atTop := by
    have ht : Tendsto (fun M : ℕ ↦ (eff M)⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨heff_lim, heff_pos⟩)
    exact ht.congr' (Eventually.of_forall fun M ↦ (one_div (eff M)).symm)
  let T_J : ℕ → ℝ := fun M ↦ (M : ℝ) * Real.log M / Real.log (J M)
  let D : ℕ → ℝ := fun M ↦ Real.log (min (1 / eff M) (T_J M))
  have hmin_atTop : Tendsto (fun M : ℕ ↦ min (1 / eff M) (T_J M)) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b ↦ by
      filter_upwards [heff_inv_atTop.eventually_ge_atTop b,
        hinv_atTop.eventually_ge_atTop b] with M h1 h2
      exact le_min h1 h2
  have hD_atTop : Tendsto D atTop atTop :=
    Real.tendsto_log_atTop.comp hmin_atTop
  have hlog_eff_atTop : Tendsto (fun M : ℕ ↦ Real.log (1 / eff M)) atTop atTop :=
    Real.tendsto_log_atTop.comp heff_inv_atTop
  have hlog_TJ_atTop : Tendsto (fun M : ℕ ↦ Real.log (T_J M)) atTop atTop :=
    Real.tendsto_log_atTop.comp hinv_atTop
  have hlogN_div_N :
      Tendsto (fun M : ℕ ↦ (d_poly : ℝ) * Real.log (N M) / (N M : ℝ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun M : ℕ ↦
        (d_poly : ℝ) * ((fun x : ℝ ↦ Real.log x / x ^ (1 : ℝ)) (N M)))
        atTop (𝓝 ((d_poly : ℝ) * 0)) :=
      ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp hN_atTop).const_mul _
    rw [mul_zero] at ht
    exact ht.congr' (Eventually.of_forall fun M ↦ by simp only [Real.rpow_one]; ring)
  have hoverhead_div : Tendsto (fun M : ℕ ↦
      ((d_poly : ℝ) * Real.log (N M) / (N M : ℝ) +
        (Real.log (max C_pre 1) / cN + Real.log (max C_base 1))) / D M) atTop (𝓝 0) := by
    have hnum : Tendsto (fun M : ℕ ↦
        (d_poly : ℝ) * Real.log (N M) / (N M : ℝ) +
          (Real.log (max C_pre 1) / cN + Real.log (max C_base 1))) atTop
        (𝓝 (Real.log (max C_pre 1) / cN + Real.log (max C_base 1))) := by
      simpa using hlogN_div_N.add tendsto_const_nhds
    exact hnum.div_atTop hD_atTop
  have hlog4_div : Tendsto (fun M : ℕ ↦ Real.log 4 / ((N M : ℝ) * D M)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hN_atTop.atTop_mul_atTop₀ hD_atTop)
  have hlogC1_div : Tendsto (fun M : ℕ ↦ Real.log (max C₁ 1) / D M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hD_atTop
  have hlogC2_div : Tendsto (fun M : ℕ ↦ Real.log (min C₂ 1) / D M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hD_atTop
  have hslack_sub : Tendsto (fun M : ℕ ↦ 1 - slack M / (N M : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hslack_div
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := min (ε / 6) (1 / 2)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hη_le : η ≤ ε / 6 := min_le_left _ _
  have hη_half : η ≤ 1 / 2 := min_le_right _ _
  have hev : ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      dist (Real.log (1 / P M hM) / ((N M : ℝ) * D M)) 1 < ε := by
    filter_upwards [eventually_ge_atTop 2, hN, hMJQ_ev, hK₁_ub, hK₂_lb, heff_pos, hconv_pos,
      hach_pos, hP_lo, hP_hi, hslack_nn, hD_atTop.eventually_gt_atTop 1,
      hlog_eff_atTop.eventually_gt_atTop 1, hlog_TJ_atTop.eventually_gt_atTop 1,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0,
      hN_atTop.eventually_gt_atTop 1,
      hach_lim.eventually (Ioi_mem_nhds (by linarith : 1 - η < 1)),
      hconv_lim.eventually (Iio_mem_nhds (by linarith : 1 < 1 + η)),
      hslack_sub.eventually (Ioi_mem_nhds (by linarith : 1 - η < 1)),
      hslack_sub.eventually (Iio_mem_nhds (by linarith : 1 < 1 + η)),
      hoverhead_div.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3)),
      hlogC1_div.eventually (Iio_mem_nhds (by linarith : 0 < ε / 6)),
      hlogC2_div.eventually (Ioi_mem_nhds (by linarith : -(ε / 3) < 0)),
      hlog4_div.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3))]
      with M hM2 hNM ⟨hQ1, hMQ, hJ4, hlogJ1⟩ hK₁ hK₂ heffp hconvp hachp hPlo hPhi
        hslack0 hD1 hleff1 hlTJ1 hMR hNR1 hach_gt hconv_lt hslack_gt hslack_lt
        hover_lt hC1_lt hC2_gt hl4_lt hM
    have hMpos : (0 : ℝ) < M := by positivity
    have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
    have hNpos : (0 : ℝ) < N M := lt_of_lt_of_le (mul_pos hcN hMpos) hNM
    have hlogJ_pos : 0 < Real.log (J M) := by linarith
    have hTJ_pos : 0 < T_J M := div_pos (mul_pos hMpos hlogM) hlogJ_pos
    have hDpos : 0 < D M := by linarith
    have hC₁' : 0 < max C₁ 1 := lt_of_lt_of_le zero_lt_one (le_max_right C₁ 1)
    have hC₁_ge : C₁ ≤ max C₁ 1 := le_max_left C₁ 1
    have hC₂' : 0 < min C₂ 1 := lt_min hC₂ one_pos
    have hC₂_le : min C₂ 1 ≤ C₂ := min_le_left C₂ 1
    have hC₂_le1 : min C₂ 1 ≤ 1 := min_le_right C₂ 1
    have hCpre' : 1 ≤ max C_pre 1 := le_max_right C_pre 1
    have hCbase' : 1 ≤ max C_base 1 := le_max_right C_base 1
    have hN1_le : (1 : ℝ) ≤ (N M : ℝ) := by linarith
    let sK₂ : ℝ := (separationK2 (Q M) M (J M) : ℝ) / M
    let sK₁ : ℝ := (separationK1 (Q M) M (J M) : ℝ) / M
    have hD_eq : D M = min (Real.log (1 / eff M)) (Real.log (T_J M)) := by
      dsimp [D]
      rcases le_total (1 / eff M) (T_J M) with h | h
      · rw [min_eq_left h, min_eq_left (Real.log_le_log (by positivity) h)]
      · rw [min_eq_right h, min_eq_right (Real.log_le_log hTJ_pos h)]
    have hK₂_div : min C₂ 1 * (T_J M)⁻¹ ≤ sK₂ := by
      calc min C₂ 1 * (T_J M)⁻¹ = (min C₂ 1 * (Real.log (J M) / Real.log M)) / M := by
            dsimp [T_J]; rw [inv_div]; ring
        _ ≤ (C₂ * (Real.log (J M) / Real.log M)) / M := by gcongr
        _ ≤ sK₂ := div_le_div_of_nonneg_right hK₂ hMpos.le
    have hconv_base_pos : 0 < max (convTerm M) sK₂ := lt_max_of_lt_left hconvp
    have hPlo_pos : 0 < P M hM := lt_of_lt_of_le (by positivity) (hPlo hM)
    have hlog_conv_ub : Real.log (1 / convTerm M) ≤ (1 + η) * Real.log (1 / eff M) :=
      ((div_lt_iff₀ (by linarith : 0 < Real.log (1 / eff M))).mp hconv_lt).le
    have hlog_max_lo_ub :
        Real.log (1 / max (convTerm M) sK₂) ≤ (1 + η) * D M - Real.log (min C₂ 1) := by
      have hlog_C2_nn : 0 ≤ -Real.log (min C₂ 1) :=
        neg_nonneg.mpr (Real.log_nonpos hC₂'.le hC₂_le1)
      have hcase2 : Real.log (T_J M / min C₂ 1) ≤
          (1 + η) * Real.log (T_J M) - Real.log (min C₂ 1) := by
        rw [Real.log_div hTJ_pos.ne' hC₂'.ne', sub_eq_add_neg]
        nlinarith [show (0 : ℝ) ≤ η * Real.log (T_J M) by positivity]
      rcases le_total (1 / eff M) (T_J M) with heff_le | hTJ_le
      · have h1' : 1 / max (convTerm M) sK₂ ≤ 1 / convTerm M :=
          one_div_le_one_div_of_le hconvp (le_max_left _ _)
        have hlog1' := (Real.log_le_log (by positivity) h1').trans hlog_conv_ub
        rw [hD_eq, min_eq_left (Real.log_le_log (by positivity) heff_le)]
        linarith
      · have hle : 1 / max (convTerm M) sK₂ ≤ T_J M / min C₂ 1 := by
          have h2 : min C₂ 1 * (T_J M)⁻¹ ≤ max (convTerm M) sK₂ :=
            hK₂_div.trans (le_max_right _ _)
          rw [div_le_div_iff₀ hconv_base_pos hC₂']
          calc (1 : ℝ) * min C₂ 1 = T_J M * (min C₂ 1 * (T_J M)⁻¹) := by
                field_simp [hTJ_pos.ne']
            _ ≤ T_J M * max (convTerm M) sK₂ := mul_le_mul_of_nonneg_left h2 hTJ_pos.le
        rw [hD_eq, min_eq_right (Real.log_le_log hTJ_pos hTJ_le)]
        exact (Real.log_le_log (by positivity) hle).trans hcase2
    have hP_lo_inv : 1 / P M hM ≤ 4 * (1 / max (convTerm M) sK₂) ^ (N M) := by
      have h1 : 1 / P M hM ≤ 1 / ((1 / 4 : ℝ) * max (convTerm M) sK₂ ^ (N M)) :=
        one_div_le_one_div_of_le (by positivity) (hPlo hM)
      refine h1.trans_eq ?_
      rw [div_pow, one_pow]
      field_simp [hconv_base_pos.ne']
    have hlog_Plo : Real.log (1 / P M hM) ≤
        Real.log 4 + (N M : ℝ) * Real.log (1 / max (convTerm M) sK₂) := by
      have hlog := Real.log_le_log (by positivity) hP_lo_inv
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
      exact hlog
    have hupper : Real.log (1 / P M hM) / ((N M : ℝ) * D M) < 1 + ε := by
      have hmul_max : (N M : ℝ) * Real.log (1 / max (convTerm M) sK₂) ≤
          (N M : ℝ) * ((1 + η) * D M - Real.log (min C₂ 1)) :=
        mul_le_mul_of_nonneg_left hlog_max_lo_ub hNpos.le
      have hnum : Real.log (1 / P M hM) ≤
          Real.log 4 + (1 + η) * ((N M : ℝ) * D M) - (N M : ℝ) * Real.log (min C₂ 1) := by
        linarith
      have hdiv_ub : Real.log (1 / P M hM) / ((N M : ℝ) * D M) ≤
          Real.log 4 / ((N M : ℝ) * D M) + (1 + η) - Real.log (min C₂ 1) / D M := by
        refine (div_le_div_of_nonneg_right hnum (mul_pos hNpos hDpos).le).trans_eq ?_
        field_simp [hNpos.ne', hDpos.ne']
      linarith [hη_le, hl4_lt, hC2_gt]
    have hK₁_div : sK₁ ≤ max C₁ 1 * (T_J M)⁻¹ := by
      calc sK₁ ≤ (C₁ * (Real.log (J M) / Real.log M)) / M :=
            div_le_div_of_nonneg_right hK₁ hMpos.le
        _ ≤ (max C₁ 1 * (Real.log (J M) / Real.log M)) / M := by gcongr
        _ = max C₁ 1 * (T_J M)⁻¹ := by dsimp [T_J]; rw [inv_div]; ring
    have hach_max_le : max (achTerm M) sK₁ ≤ max (achTerm M) (max C₁ 1 * (T_J M)⁻¹) :=
      max_le (le_max_left _ _) (hK₁_div.trans (le_max_right _ _))
    have hach_base_pos : 0 < max (achTerm M) sK₁ := lt_max_of_lt_left hachp
    have hexp_nn : 0 ≤ (N M : ℝ) - slack M := by
      have hlt1 : slack M / (N M : ℝ) < 1 := by
        have hpos : 0 < 1 - slack M / (N M : ℝ) := lt_trans (by linarith) hslack_gt
        linarith
      have hltN : slack M < (N M : ℝ) := (div_lt_one hNpos).mp hlt1
      linarith
    have hPhi_pow : P M hM ≤
        (N M : ℝ) ^ d_poly * (max C_pre 1) ^ M * (max C_base 1) ^ (N M) *
          (max (achTerm M) (max C₁ 1 * (T_J M)⁻¹)) ^ ((N M : ℝ) - slack M) := by
      have h1 : P M hM ≤ (N M : ℝ) ^ d_poly * C_pre ^ M * C_base ^ (N M) *
          max (achTerm M) sK₁ ^ ((N M : ℝ) - slack M) := hPhi hM
      have hCpre_pow : C_pre ^ M ≤ (max C_pre 1) ^ M :=
        pow_le_pow_left₀ hC_pre.le (le_max_left _ _) M
      have hCbase_pow : C_base ^ (N M) ≤ (max C_base 1) ^ (N M) :=
        pow_le_pow_left₀ hC_base.le (le_max_left _ _) (N M)
      have hrpow_le := Real.rpow_le_rpow hach_base_pos.le hach_max_le hexp_nn
      calc P M hM ≤ (N M : ℝ) ^ d_poly * C_pre ^ M * C_base ^ (N M) *
            max (achTerm M) sK₁ ^ ((N M : ℝ) - slack M) := h1
        _ ≤ (N M : ℝ) ^ d_poly * (max C_pre 1) ^ M * (max C_base 1) ^ (N M) *
            (max (achTerm M) (max C₁ 1 * (T_J M)⁻¹)) ^ ((N M : ℝ) - slack M) := by gcongr
    have hlog_ach_lb : (1 - η) * Real.log (1 / eff M) ≤ Real.log (1 / achTerm M) :=
      ((lt_div_iff₀ (by linarith : 0 < Real.log (1 / eff M))).mp hach_gt).le
    have hlog_max_ach_lb :
        (1 - η) * D M - Real.log (max C₁ 1) ≤
          Real.log (1 / max (achTerm M) (max C₁ 1 * (T_J M)⁻¹)) := by
      have hlogC1_nn : 0 ≤ Real.log (max C₁ 1) := Real.log_nonneg (le_max_right C₁ 1)
      rcases le_total (achTerm M) (max C₁ 1 * (T_J M)⁻¹) with h | h
      · rw [max_eq_right h,
          show 1 / (max C₁ 1 * (T_J M)⁻¹) = T_J M / max C₁ 1 by field_simp [hC₁'.ne', hTJ_pos.ne'],
          Real.log_div hTJ_pos.ne' hC₁'.ne']
        have h1 : (1 - η) * D M ≤ (1 - η) * Real.log (T_J M) := by
          rw [hD_eq]
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith only [hη_half])
        have hηTJ : 0 ≤ η * Real.log (T_J M) := by positivity
        linarith only [h1, hηTJ]
      · rw [max_eq_left h]
        have h1 : (1 - η) * D M ≤ (1 - η) * Real.log (1 / eff M) := by
          rw [hD_eq]
          exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith only [hη_half])
        linarith only [h1, hlog_ach_lb, hlogC1_nn]
    have hlog_Phi :
        Real.log (1 / P M hM) ≥
          ((N M : ℝ) - slack M) * ((1 - η) * D M - Real.log (max C₁ 1)) -
            ((d_poly : ℝ) * Real.log (N M) +
              (M : ℝ) * Real.log (max C_pre 1) + (N M : ℝ) * Real.log (max C_base 1)) := by
      have h1 : Real.log (P M hM) ≤
          (d_poly : ℝ) * Real.log (N M) + (M : ℝ) * Real.log (max C_pre 1) +
            (N M : ℝ) * Real.log (max C_base 1) +
            ((N M : ℝ) - slack M) *
              Real.log (max (achTerm M) (max C₁ 1 * (T_J M)⁻¹)) := by
        have hlog := Real.log_le_log hPlo_pos hPhi_pow
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow,
          Real.log_rpow (lt_max_of_lt_left hachp)] at hlog
        linarith only [hlog]
      have hneg_log : Real.log (1 / max (achTerm M) (max C₁ 1 * (T_J M)⁻¹)) =
          -Real.log (max (achTerm M) (max C₁ 1 * (T_J M)⁻¹)) := by
        rw [one_div, Real.log_inv]
      have hinvP : Real.log (1 / P M hM) = -Real.log (P M hM) := by rw [one_div, Real.log_inv]
      have hmul : ((N M : ℝ) - slack M) * ((1 - η) * D M - Real.log (max C₁ 1)) ≤
          ((N M : ℝ) - slack M) * (-Real.log (max (achTerm M) (max C₁ 1 * (T_J M)⁻¹))) := by
        rw [← hneg_log]
        exact mul_le_mul_of_nonneg_left hlog_max_ach_lb hexp_nn
      linarith only [h1, hinvP, hmul]
    have hM_div_N : (M : ℝ) / (N M : ℝ) ≤ 1 / cN := by
      rw [div_le_div_iff₀ hNpos hcN]; linarith only [hNM]
    have hover_bound :
        ((d_poly : ℝ) * Real.log (N M) +
            (M : ℝ) * Real.log (max C_pre 1) + (N M : ℝ) * Real.log (max C_base 1)) /
          ((N M : ℝ) * D M) ≤
        ((d_poly : ℝ) * Real.log (N M) / (N M : ℝ) +
          (Real.log (max C_pre 1) / cN + Real.log (max C_base 1))) / D M := by
      have hlogCpre_nn : 0 ≤ Real.log (max C_pre 1) := Real.log_nonneg hCpre'
      have hsplit : ((d_poly : ℝ) * Real.log (N M) +
            (M : ℝ) * Real.log (max C_pre 1) + (N M : ℝ) * Real.log (max C_base 1)) /
          ((N M : ℝ) * D M) =
          ((d_poly : ℝ) * Real.log (N M) / (N M : ℝ) +
            ((M : ℝ) / (N M : ℝ) * Real.log (max C_pre 1) + Real.log (max C_base 1))) / D M := by
        field_simp [hNpos.ne', hDpos.ne']; ring
      rw [hsplit]
      refine div_le_div_of_nonneg_right ?_ hDpos.le
      have hm := mul_le_mul_of_nonneg_right hM_div_N hlogCpre_nn
      have hdivc : 1 / cN * Real.log (max C_pre 1) = Real.log (max C_pre 1) / cN := by ring
      linarith only [hm, hdivc]
    have hslack_factor_ge :
        (1 - η) ^ 2 ≤ (1 - slack M / (N M : ℝ)) * (1 - η) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hslack_gt.le (by linarith only [hη_half])
    have hlower : 1 - ε < Real.log (1 / P M hM) / ((N M : ℝ) * D M) := by
      have hdiv_ge :
          (1 - slack M / (N M : ℝ)) * (1 - η) -
              (1 - slack M / (N M : ℝ)) * (Real.log (max C₁ 1) / D M) -
              ((d_poly : ℝ) * Real.log (N M) +
                (M : ℝ) * Real.log (max C_pre 1) + (N M : ℝ) * Real.log (max C_base 1)) /
                ((N M : ℝ) * D M) ≤
            Real.log (1 / P M hM) / ((N M : ℝ) * D M) := by
        have hstep := div_le_div_of_nonneg_right hlog_Phi (mul_pos hNpos hDpos).le
        refine le_trans (le_of_eq ?_) hstep
        field_simp [hNpos.ne', hDpos.ne']
      have hC1_bound :
          (1 - slack M / (N M : ℝ)) * (Real.log (max C₁ 1) / D M) ≤
            2 * (Real.log (max C₁ 1) / D M) := by
        have hdiv_nn : 0 ≤ Real.log (max C₁ 1) / D M :=
          div_nonneg (Real.log_nonneg (le_max_right C₁ 1)) hDpos.le
        have hlt2 : 1 - slack M / (N M : ℝ) ≤ 2 := by
          linarith only [hslack_lt, hη_half]
        exact mul_le_mul_of_nonneg_right hlt2 hdiv_nn
      have hquad : 1 - 2 * η ≤ (1 - η) ^ 2 := by nlinarith only [sq_nonneg η]
      linarith only [hdiv_ge, hslack_factor_ge, hquad, hC1_bound, hover_bound,
        hη_le, hC1_lt, hover_lt]
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith only [hupper], by linarith only [hlower]⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
  refine ⟨max M₀ 1, fun M hM ↦ ?_⟩
  have hM1 : 0 < M := lt_of_lt_of_le (by omega) ((le_max_right M₀ 1).trans hM)
  rw [dite_eq_left hM1]
  exact hM₀ M ((le_max_left M₀ 1).trans hM) hM1

/-- Corollary `cor:erasure_exponent` (`main.tex:678-711`) for general outer codes:
when `1 < α`, `0 < c`, `0 < cN` with `cN * M ≤ N M` eventually, `log (Q M) / log M → α`,
`exp (M ^ (2 - α + c)) ≤ J M` eventually, `log (J M) / log M → ∞`,
`log (J M) / (M * log M) → 0`, and `p M → 0` with `0 < (p M : ℝ)` eventually, the normalized
erasure exponent against `N M * log (min (1 / p M) (M * log M / log (J M)))` converges to `1`. -/
theorem tendsto_lowRate_erasure_exponent {α c cN : ℝ} {Q J N : ℕ → ℕ} {p : ℕ → I}
    (hα : 1 < α) (hc : 0 < c) (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M) / Real.log M) atTop (𝓝 α))
    (hJ_lo : ∀ᶠ M : ℕ in atTop, Real.exp ((M : ℝ) ^ (2 - α + c)) ≤ J M)
    (hJ_hi : Tendsto (fun M : ℕ ↦ Real.log (J M) / Real.log M) atTop atTop)
    (hJ_sub : Tendsto (fun M : ℕ ↦ Real.log (J M) / ((M : ℝ) * Real.log M)) atTop (𝓝 0))
    (hp_pos : ∀ᶠ M : ℕ in atTop, 0 < (p M : ℝ))
    (hp_lim : Tendsto (fun M : ℕ ↦ (p M : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ ↦
      if hM : 0 < M then
        Real.log (1 / optErasureErrProb (Q M) M (J M) (N M) hM (p M)) /
          ((N M : ℝ) *
            Real.log (min (1 / (p M : ℝ)) ((M : ℝ) * Real.log M / Real.log (J M))))
      else 0) atTop (𝓝 1) := by
  obtain ⟨hMJQ_ev, _, _, _⟩ := eventually_Q_J_scaling_noisy hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub
  have hconv_lim : Tendsto (fun M : ℕ ↦
      Real.log (1 / (p M : ℝ)) / Real.log (1 / (p M : ℝ))) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    have heff_inv : Tendsto (fun M : ℕ ↦ 1 / (p M : ℝ)) atTop atTop := by
      have ht : Tendsto (fun M : ℕ ↦ ((p M : ℝ))⁻¹) atTop atTop :=
        Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hp_lim, hp_pos⟩)
      exact ht.congr' (Eventually.of_forall fun M ↦ (one_div _).symm)
    filter_upwards [(Real.tendsto_log_atTop.comp heff_inv).eventually_gt_atTop 0] with M hlogp
    exact (div_self hlogp.ne').symm
  refine tendsto_lowRate_noisy_squeeze hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub
    hp_pos hp_lim (C_pre := 2) (C_base := 2) (d_poly := 0) (by norm_num) (by norm_num)
    (Eventually.of_forall fun _ ↦ le_rfl) (by simp)
    hp_pos hconv_lim hp_pos hconv_lim
    (fun M hM ↦ optErasureErrProb (Q M) M (J M) (N M) hM (p M)) ?_ ?_
  · filter_upwards [hMJQ_ev] with M ⟨hQ1, _, hJ4, _⟩ hM
    exact quarter_mul_max_p_div_pow_le_optErasureErrProb hQ1 hM hJ4 (p M)
  · filter_upwards [hMJQ_ev] with M ⟨_, hMQ, hJ4, _⟩ hM
    have hnb := erasure_nonAsymp_bounds (N := N M) hMQ hM hJ4 (p M)
    have hpub : optErasureErrProb (Q M) M (J M) (N M) hM (p M) ≤
        (2 : ℝ) ^ M * (2 : ℝ) ^ (N M) *
          (max (p M : ℝ) ((separationK1 (Q M) M (J M) : ℝ) / M)) ^ (N M) := by
      have hch : (M.choose (separationK1 (Q M) M (J M)) : ℝ) ≤ (2 : ℝ) ^ M := by
        exact_mod_cast Nat.choose_le_two_pow M _
      have hadd : (p M : ℝ) + (separationK1 (Q M) M (J M) : ℝ) / M ≤
          2 * max (p M : ℝ) ((separationK1 (Q M) M (J M) : ℝ) / M) := by
        linarith [le_max_left (p M : ℝ) ((separationK1 (Q M) M (J M) : ℝ) / M),
          le_max_right (p M : ℝ) ((separationK1 (Q M) M (J M) : ℝ) / M)]
      have hpow := pow_le_pow_left₀ (add_nonneg (p M).2.1 (by positivity)) hadd (N M)
      rw [mul_pow] at hpow
      calc optErasureErrProb (Q M) M (J M) (N M) hM (p M)
          ≤ optErasureErrProbNoMultiset (Q M) M (J M) (N M) hM (p M) := hnb.2.1
        _ ≤ (M.choose (separationK1 (Q M) M (J M)) : ℝ) *
              ((p M : ℝ) + (separationK1 (Q M) M (J M) : ℝ) / M) ^ (N M) := hnb.2.2
        _ ≤ (2 : ℝ) ^ M * ((2 : ℝ) ^ (N M) *
              (max (p M : ℝ) ((separationK1 (Q M) M (J M) : ℝ) / M)) ^ (N M)) :=
            mul_le_mul hch hpow
              (pow_nonneg (add_nonneg (p M).2.1 (by positivity)) _) (by positivity)
        _ = (2 : ℝ) ^ M * (2 : ℝ) ^ (N M) *
              (max (p M : ℝ) ((separationK1 (Q M) M (J M) : ℝ) / M)) ^ (N M) := by ring
    refine hpub.trans_eq ?_
    simp only [pow_zero, one_mul, sub_zero, Real.rpow_natCast]

/-- Multiset-free companion to Corollary `cor:erasure_exponent` (`main.tex:678-711`). -/
theorem tendsto_lowRate_erasureNoMultiset_exponent {α c cN : ℝ} {Q J N : ℕ → ℕ} {p : ℕ → I}
    (hα : 1 < α) (hc : 0 < c) (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M) / Real.log M) atTop (𝓝 α))
    (hJ_lo : ∀ᶠ M : ℕ in atTop, Real.exp ((M : ℝ) ^ (2 - α + c)) ≤ J M)
    (hJ_hi : Tendsto (fun M : ℕ ↦ Real.log (J M) / Real.log M) atTop atTop)
    (hJ_sub : Tendsto (fun M : ℕ ↦ Real.log (J M) / ((M : ℝ) * Real.log M)) atTop (𝓝 0))
    (hp_pos : ∀ᶠ M : ℕ in atTop, 0 < (p M : ℝ))
    (hp_lim : Tendsto (fun M : ℕ ↦ (p M : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ ↦
      if hM : 0 < M then
        Real.log (1 / optErasureErrProbNoMultiset (Q M) M (J M) (N M) hM (p M)) /
          ((N M : ℝ) *
            Real.log (min (1 / (p M : ℝ)) ((M : ℝ) * Real.log M / Real.log (J M))))
      else 0) atTop (𝓝 1) := by
  obtain ⟨hMJQ_ev, _, _, _⟩ := eventually_Q_J_scaling_noisy hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub
  have hconv_lim : Tendsto (fun M : ℕ ↦
      Real.log (1 / (p M : ℝ)) / Real.log (1 / (p M : ℝ))) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    have heff_inv : Tendsto (fun M : ℕ ↦ 1 / (p M : ℝ)) atTop atTop := by
      have ht : Tendsto (fun M : ℕ ↦ ((p M : ℝ))⁻¹) atTop atTop :=
        Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hp_lim, hp_pos⟩)
      exact ht.congr' (Eventually.of_forall fun M ↦ (one_div _).symm)
    filter_upwards [(Real.tendsto_log_atTop.comp heff_inv).eventually_gt_atTop 0] with M hlogp
    exact (div_self hlogp.ne').symm
  refine tendsto_lowRate_noisy_squeeze hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub
    hp_pos hp_lim (C_pre := 2) (C_base := 2) (d_poly := 0) (by norm_num) (by norm_num)
    (Eventually.of_forall fun _ ↦ le_rfl) (by simp)
    hp_pos hconv_lim hp_pos hconv_lim
    (fun M hM ↦ optErasureErrProbNoMultiset (Q M) M (J M) (N M) hM (p M)) ?_ ?_
  · filter_upwards [hMJQ_ev] with M ⟨hQ1, hMQ, hJ4, _⟩ hM
    exact (quarter_mul_max_p_div_pow_le_optErasureErrProb hQ1 hM hJ4 (p M)).trans
      (erasure_nonAsymp_bounds hMQ hM hJ4 (p M)).2.1
  · filter_upwards [hMJQ_ev] with M ⟨_, hMQ, hJ4, _⟩ hM
    have hnb := erasure_nonAsymp_bounds (N := N M) hMQ hM hJ4 (p M)
    have hpub : optErasureErrProbNoMultiset (Q M) M (J M) (N M) hM (p M) ≤
        (2 : ℝ) ^ M * (2 : ℝ) ^ (N M) *
          (max (p M : ℝ) ((separationK1 (Q M) M (J M) : ℝ) / M)) ^ (N M) := by
      have hch : (M.choose (separationK1 (Q M) M (J M)) : ℝ) ≤ (2 : ℝ) ^ M := by
        exact_mod_cast Nat.choose_le_two_pow M _
      have hadd : (p M : ℝ) + (separationK1 (Q M) M (J M) : ℝ) / M ≤
          2 * max (p M : ℝ) ((separationK1 (Q M) M (J M) : ℝ) / M) := by
        linarith [le_max_left (p M : ℝ) ((separationK1 (Q M) M (J M) : ℝ) / M),
          le_max_right (p M : ℝ) ((separationK1 (Q M) M (J M) : ℝ) / M)]
      have hpow := pow_le_pow_left₀ (add_nonneg (p M).2.1 (by positivity)) hadd (N M)
      rw [mul_pow] at hpow
      calc optErasureErrProbNoMultiset (Q M) M (J M) (N M) hM (p M)
          ≤ (M.choose (separationK1 (Q M) M (J M)) : ℝ) *
              ((p M : ℝ) + (separationK1 (Q M) M (J M) : ℝ) / M) ^ (N M) := hnb.2.2
        _ ≤ (2 : ℝ) ^ M * ((2 : ℝ) ^ (N M) *
              (max (p M : ℝ) ((separationK1 (Q M) M (J M) : ℝ) / M)) ^ (N M)) :=
            mul_le_mul hch hpow
              (pow_nonneg (add_nonneg (p M).2.1 (by positivity)) _) (by positivity)
        _ = (2 : ℝ) ^ M * (2 : ℝ) ^ (N M) *
              (max (p M : ℝ) ((separationK1 (Q M) M (J M) : ℝ) / M)) ^ (N M) := by ring
    refine hpub.trans_eq ?_
    simp only [pow_zero, one_mul, sub_zero, Real.rpow_natCast]

end ErasureExponent

end Papers.arxiv_2409_01223

