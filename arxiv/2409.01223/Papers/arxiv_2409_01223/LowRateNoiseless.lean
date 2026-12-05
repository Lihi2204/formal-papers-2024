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

public import Papers.arxiv_2409_01223.CodebookBounds
public import Papers.arxiv_2409_01223.MultisetIntersection

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Low-Rate Error Exponents Without Sequencing Errors

This module formalizes Section IV of Ling and Scarlett (`arXiv:2409.01223`) under standard Lean
axioms, establishing non-asymptotic bounds and exact error exponents in the low-rate regime
(`log J = o(M log M)`, `N = Ω(M)`) without sequencing errors:

1. **Super-codeword decoding & non-asymptotic bounds (`thm:main`)**:
   `superCodewordSetDecoder`, `uniqueSuperCodewordDecoder`,
   `avgErrProb_uniqueSuperCodewordDecoder_le`,
   `optNoiselessErrProbNoMultiset_le_choose_mul_div_pow`, discrete-channel indistinguishability
   lemmas (`pairwise_min_outputLaw_le_add_condErrProb`, `sum_min_outputLaw_ge_pow_sum_min`,
   `codewordInterCard_div_eq_sum_min_singleSamplePMF`, `codewordInterCard_div_le_sum_min_bind`,
   `avgErrProb_ge_quarter_of_collision_pairs`),
   `quarter_mul_separationK2_pow_le_optNoiselessErrProb`, `noiseless_nonAsymp_bounds`, and
   `quarter_mul_separationK3_pow_le_optNoiselessErrProbNoMultiset`.
2. **Large-`J` exponent (`thm:main_exponent`, `cor:exp_m_s`)**:
   `tendsto_lowRate_noiseless_large_J`, `tendsto_lowRate_noiselessNoMultiset_large_J`,
   `tendsto_lowRate_noiseless_exp_rpow`, `tendsto_lowRate_noiselessNoMultiset_exp_rpow`.
3. **Small-`J` without multisets (`cor:no_multi`)**:
   `tendsto_lowRate_noiseless_no_multiset`, `tendsto_lowRate_noiseless_no_multiset_floor`.
4. **Small-`J` with multisets (`thm:multi_allowed`)**:
   `optNoiselessErrProb_le_choose_mul_div_pow_repeat`, `tendsto_lowRate_noiseless_multi_allowed`,
   `tendsto_lowRate_noiseless_multi_allowed_floor`.

## Source correspondence (`main.tex`, `arXiv:2409.01223`)

- `\label{thm:main}`: `optNoiselessErrProbNoMultiset_le_choose_mul_div_pow`,
  `quarter_mul_separationK2_pow_le_optNoiselessErrProb`, `noiseless_nonAsymp_bounds`.
- `\label{thm:main_exponent}`: `tendsto_lowRate_noiseless_large_J`,
  `tendsto_lowRate_noiselessNoMultiset_large_J`.
- `\label{cor:exp_m_s}`: `tendsto_lowRate_noiseless_exp_rpow`,
  `tendsto_lowRate_noiselessNoMultiset_exp_rpow`.
- `\label{cor:no_multi}`: `quarter_mul_separationK3_pow_le_optNoiselessErrProbNoMultiset`,
  `tendsto_lowRate_noiseless_no_multiset`, `tendsto_lowRate_noiseless_no_multiset_floor`.
- `\label{thm:multi_allowed}`: `optNoiselessErrProb_le_choose_mul_div_pow_repeat`,
  `tendsto_lowRate_noiseless_multi_allowed`, `tendsto_lowRate_noiseless_multi_allowed_floor`.
-/

public section

namespace Papers.arxiv_2409_01223

open Filter
open scoped BigOperators ENNReal Finset Topology

private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (P : PMF α) :
    ∑ a : α, (P a).toReal = 1 := by
  have h1 : ∑ a : α, P a = 1 :=
    (tsum_fintype (L := SummationFilter.unconditional α) (fun a ↦ P a)).symm.trans P.tsum_coe
  rw [← ENNReal.toReal_sum fun a _ ↦ PMF.apply_ne_top P a, h1, ENNReal.toReal_one]

private lemma outputLaw_noiseless_eq_sampleLaw {Q M : ℕ} (N : ℕ) (A : Multiset (Fin Q))
    (hA : A.card = M) (hM : 0 < M) :
    outputLaw N A hA hM (noiselessChannel Q) = sampleLaw N (singleSamplePMF A hA hM) := by
  rw [outputLaw_def, show noiselessChannel Q = PMF.pure from funext (noiselessChannel_apply Q),
    PMF.bind_pure]

/-! ### 1. Super-Codeword Decoding and Non-Asymptotic Achievability -/

section Achievability

/-- Decode a set of observed molecules `S : Finset (Fin Q)` by selecting a message `i : Fin J`
whose outer codeword support `(C i).1.toFinset` contains `S`, defaulting to `⟨0, hJ⟩` if none
exists. -/
def superCodewordSetDecoder {Q M J : ℕ} (hJ : 0 < J) (C : OuterCodebook Q M J)
    (S : Finset (Fin Q)) : Fin J :=
  let candidates := Finset.univ.filter fun i : Fin J ↦ S ⊆ (C i).1.toFinset
  if h : candidates.Nonempty then candidates.min' h else ⟨0, hJ⟩

/-- Definitional unfolding of `superCodewordSetDecoder`. -/
theorem superCodewordSetDecoder_def {Q M J : ℕ} (hJ : 0 < J) (C : OuterCodebook Q M J)
    (S : Finset (Fin Q)) :
    superCodewordSetDecoder hJ C S =
      let candidates := Finset.univ.filter fun i : Fin J ↦ S ⊆ (C i).1.toFinset
      if h : candidates.Nonempty then candidates.min' h else ⟨0, hJ⟩ := by rfl

/-- If `i : Fin J` is the unique message whose outer codeword support contains `S`, then
`superCodewordSetDecoder` returns `i`. -/
theorem superCodewordSetDecoder_eq_of_unique {Q M J : ℕ} (hJ : 0 < J)
    (C : OuterCodebook Q M J) (S : Finset (Fin Q)) (i : Fin J)
    (hi : S ⊆ (C i).1.toFinset)
    (huniq : ∀ j : Fin J, S ⊆ (C j).1.toFinset → j = i) :
    superCodewordSetDecoder hJ C S = i := by
  rw [superCodewordSetDecoder_def]; dsimp only
  split_ifs with hne
  · exact huniq _ (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  · exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩ hne

/-- Unique-super-subset decoder for noiseless sampling: applies `superCodewordSetDecoder` to the
set of distinct molecules observed in `y : Fin N → Fin Q`. -/
def uniqueSuperCodewordDecoder {Q M J N : ℕ} (hJ : 0 < J) (C : OuterCodebook Q M J)
    (y : Fin N → Fin Q) : Fin J :=
  superCodewordSetDecoder hJ C (Finset.univ.image y)

/-- Definitional unfolding of `uniqueSuperCodewordDecoder`. -/
theorem uniqueSuperCodewordDecoder_def {Q M J N : ℕ} (hJ : 0 < J) (C : OuterCodebook Q M J)
    (y : Fin N → Fin Q) :
    uniqueSuperCodewordDecoder hJ C y = superCodewordSetDecoder hJ C (Finset.univ.image y) := by
  rfl

/-- If `i : Fin J` is the unique message whose codeword support contains all molecules in `y`,
then `uniqueSuperCodewordDecoder` outputs `i`. -/
theorem uniqueSuperCodewordDecoder_eq_of_unique {Q M J N : ℕ} (hJ : 0 < J)
    (C : OuterCodebook Q M J) (y : Fin N → Fin Q) (i : Fin J)
    (hi : Finset.univ.image y ⊆ (C i).1.toFinset)
    (huniq : ∀ j : Fin J, Finset.univ.image y ⊆ (C j).1.toFinset → j = i) :
    uniqueSuperCodewordDecoder hJ C y = i :=
  superCodewordSetDecoder_eq_of_unique hJ C (Finset.univ.image y) i hi huniq

private lemma exists_superset_card_eq_of_subset {α : Type*}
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

private lemma sum_sampleLaw_filter_subset {Q M : ℕ} (N : ℕ) (A : OuterCodeword Q M) (hM : 0 < M)
    (U : Finset (Fin Q)) :
    (∑ y : Fin N → Fin Q with ∀ r : Fin N, y r ∈ U,
      (sampleLaw N (singleSamplePMF A.1 A.2 hM) y).toReal) =
      (∑ x ∈ U, (singleSamplePMF A.1 A.2 hM x).toReal) ^ N := by
  have hterm : ∀ y : Fin N → Fin Q,
      (if ∀ r : Fin N, y r ∈ U then (sampleLaw N (singleSamplePMF A.1 A.2 hM) y).toReal else 0) =
        ∏ r : Fin N,
          if y r ∈ U then (singleSamplePMF A.1 A.2 hM (y r)).toReal else 0 := fun y ↦ by
    by_cases hy : ∀ r : Fin N, y r ∈ U
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h), sampleLaw_apply, ENNReal.toReal_prod]
      exact Finset.prod_congr rfl fun r _ ↦ (ite_eq_left_iff.mpr fun h ↦ absurd (hy r) h).symm
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]
      push Not at hy; rcases hy with ⟨r, hr⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ r)
        (ite_eq_right_iff.mpr fun h ↦ absurd h hr)).symm
  rw [Finset.sum_filter]; simp_rw [hterm]
  rw [← Fintype.prod_sum fun _ : Fin N ↦ fun x : Fin Q ↦
      if x ∈ U then (singleSamplePMF A.1 A.2 hM x).toReal else 0,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Conditional error probability bound for `uniqueSuperCodewordDecoder`: if codeword `i` has
support size `M'`, every molecule occurs in `(C i).1` at most `B` times, and every `j ≠ i`
shares at most `K ≤ M'` distinct molecules with `C i`, then
`condErrProb hM (C i) (noiselessChannel Q) (detDecoder (uniqueSuperCodewordDecoder hJ C)) i ≤`
`(M'.choose K : ℝ) * ((K : ℝ) * B / M) ^ N`. -/
theorem condErrProb_uniqueSuperCodewordDecoder_le {Q M M' J N K B : ℕ}
    (hM : 0 < M) (hJ : 0 < J) (C : OuterCodebook Q M J) (i : Fin J)
    (hcard : (C i).1.toFinset.card = M') (hKM' : K ≤ M')
    (hinter : ∀ j : Fin J, j ≠ i → ((C i).1.toFinset ∩ (C j).1.toFinset).card ≤ K)
    (hcount : ∀ x : Fin Q, (C i).1.count x ≤ B) :
    condErrProb hM (C i) (noiselessChannel Q)
        (detDecoder (uniqueSuperCodewordDecoder (N := N) hJ C)) i ≤
      (M'.choose K : ℝ) * ((K : ℝ) * B / M) ^ N := by
  classical
  let d := uniqueSuperCodewordDecoder (N := N) hJ C
  let P := singleSamplePMF (C i).1 (C i).2 hM
  have herr_eq : condErrProb hM (C i) (noiselessChannel Q) (detDecoder d) i =
      ∑ y : Fin N → Fin Q with d y ≠ i, (sampleLaw N P y).toReal := by
    rw [condErrProb_def, outputLaw_noiseless_eq_sampleLaw]
    have hbind : ((sampleLaw N P).bind (detDecoder d) i).toReal =
        ∑ y : Fin N → Fin Q with d y = i, (sampleLaw N P y).toReal := by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun y _ ↦
          ENNReal.mul_ne_top (PMF.apply_ne_top _ y) (PMF.apply_ne_top _ i),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [ENNReal.toReal_mul, detDecoder_apply, PMF.pure_apply]
      by_cases hy : i = d y <;> simp [hy, eq_comm]
    linarith [sum_pmf_toReal_eq_one (sampleLaw N P),
      Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun y : Fin N → Fin Q ↦ d y = i) (fun y ↦ (sampleLaw N P y).toReal)]
  have herr_sub : ∀ y : Fin N → Fin Q, d y ≠ i → (sampleLaw N P y).toReal ≠ 0 →
      ∃ U ∈ (C i).1.toFinset.powersetCard K, ∀ r : Fin N, y r ∈ U := fun y hdy hPne ↦ by
    have hsub : Finset.univ.image y ⊆ (C i).1.toFinset := by
      rw [Finset.subset_iff]; intro x hx; rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      by_contra hxi
      have hPr0 : P (y r) = 0 := by
        simp [P, singleSamplePMF_apply, Multiset.count_eq_zero.mpr (by simpa using hxi)]
      exact hPne (by
        rw [sampleLaw_apply, Finset.prod_eq_zero (Finset.mem_univ r) hPr0, ENNReal.toReal_zero])
    have hcard_le : (Finset.univ.image y).card ≤ K := by
      by_contra hgt; push Not at hgt; apply hdy
      refine uniqueSuperCodewordDecoder_eq_of_unique hJ C y i hsub fun j hj ↦ ?_
      by_contra hji
      have := (Finset.card_le_card (Finset.subset_inter hsub hj)).trans (hinter j hji); omega
    obtain ⟨U, hUmem, hTU⟩ := exists_superset_card_eq_of_subset hsub hcard_le (hcard ▸ hKM')
    exact ⟨U, hUmem, fun r ↦ hTU (Finset.mem_image_of_mem y (Finset.mem_univ r))⟩
  have hpt : ∀ y : Fin N → Fin Q,
      (if d y ≠ i then (sampleLaw N P y).toReal else 0) ≤
        ∑ U ∈ (C i).1.toFinset.powersetCard K,
          if ∀ r : Fin N, y r ∈ U then (sampleLaw N P y).toReal else 0 := fun y ↦ by
    by_cases hy : d y ≠ i
    · by_cases hP0 : (sampleLaw N P y).toReal = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h), hP0]
        exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      · obtain ⟨U, hUmem, hUy⟩ := herr_sub y hy hP0
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun V ↦ if ∀ r : Fin N, y r ∈ V then (sampleLaw N P y).toReal else 0)
          (fun _ _ ↦ by split_ifs <;> positivity) hUmem)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hUy h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hsingle : ∀ U ∈ (C i).1.toFinset.powersetCard K,
      ∑ y : Fin N → Fin Q with ∀ r : Fin N, y r ∈ U, (sampleLaw N P y).toReal ≤
        ((K : ℝ) * B / M) ^ N := fun U hU ↦ by
    rw [sum_sampleLaw_filter_subset]
    have hPsum : ∑ x ∈ U, (P x).toReal ≤ (K : ℝ) * B / M := by
      have hterm : ∀ x ∈ U, (P x).toReal ≤ (B : ℝ) / M := fun x _ ↦ by
        simp only [P, singleSamplePMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcount x) (by positivity)
      calc ∑ x ∈ U, (P x).toReal ≤ ∑ _x ∈ U, ((B : ℝ) / M) := Finset.sum_le_sum hterm
        _ = (K : ℝ) * B / M := by
            rw [Finset.sum_const, (Finset.mem_powersetCard.mp hU).2, nsmul_eq_mul]; ring
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) hPsum N
  rw [herr_eq]
  calc ∑ y : Fin N → Fin Q with d y ≠ i, (sampleLaw N P y).toReal
      = ∑ y : Fin N → Fin Q, if d y ≠ i then (sampleLaw N P y).toReal else 0 :=
        Finset.sum_filter _ _
    _ ≤ ∑ y : Fin N → Fin Q, ∑ U ∈ (C i).1.toFinset.powersetCard K,
          if ∀ r : Fin N, y r ∈ U then (sampleLaw N P y).toReal else 0 :=
        Finset.sum_le_sum fun y _ ↦ hpt y
    _ = ∑ U ∈ (C i).1.toFinset.powersetCard K,
          ∑ y : Fin N → Fin Q with ∀ r : Fin N, y r ∈ U, (sampleLaw N P y).toReal := by
        rw [Finset.sum_comm]; simp_rw [← Finset.sum_filter]
    _ ≤ ∑ _U ∈ (C i).1.toFinset.powersetCard K, ((K : ℝ) * B / M) ^ N := Finset.sum_le_sum hsingle
    _ = (M'.choose K : ℝ) * ((K : ℝ) * B / M) ^ N := by
        rw [Finset.sum_const, Finset.card_powersetCard, hcard, nsmul_eq_mul]

/-- Average error probability bound for `uniqueSuperCodewordDecoder` across the entire codebook
`C : OuterCodebook Q M J`. -/
theorem avgErrProb_uniqueSuperCodewordDecoder_le {Q M M' J N K B : ℕ}
    (hM : 0 < M) (hJ : 0 < J) (C : OuterCodebook Q M J)
    (hcard : ∀ i : Fin J, (C i).1.toFinset.card = M') (hKM' : K ≤ M')
    (hinter : ∀ i j : Fin J, i ≠ j → ((C i).1.toFinset ∩ (C j).1.toFinset).card ≤ K)
    (hcount : ∀ i : Fin J, ∀ x : Fin Q, (C i).1.count x ≤ B) :
    avgErrProb hM C (noiselessChannel Q)
        (detDecoder (uniqueSuperCodewordDecoder (N := N) hJ C)) ≤
      (M'.choose K : ℝ) * ((K : ℝ) * B / M) ^ N := by
  rw [avgErrProb_def]
  have hsum : ∑ i : Fin J, condErrProb hM (C i) (noiselessChannel Q)
        (detDecoder (uniqueSuperCodewordDecoder (N := N) hJ C)) i ≤
      (J : ℝ) * ((M'.choose K : ℝ) * ((K : ℝ) * B / M) ^ N) := by
    refine (Finset.sum_le_sum fun i _ ↦ condErrProb_uniqueSuperCodewordDecoder_le hM hJ C i
      (hcard i) hKM' (fun j hij ↦ hinter i j hij.symm) (hcount i)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hJpos.ne'])

/-- Achievability bound of Theorem `thm:main` (`main.tex:198-208`): when `M ≤ Q`, `0 < M`, and
`1 ≤ J`, `optNoiselessErrProbNoMultiset Q M J N hM ≤ (M.choose K₁ : ℝ) * (K₁ / M) ^ N`. -/
theorem optNoiselessErrProbNoMultiset_le_choose_mul_div_pow {Q M J N : ℕ}
    (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 1 ≤ J) :
    optNoiselessErrProbNoMultiset Q M J N hM ≤
      (M.choose (separationK1 Q M J) : ℝ) * ((separationK1 Q M J : ℝ) / M) ^ N := by
  obtain ⟨C, hC_free, hC_inter⟩ := exists_codebook_separationK1 hMQ J
  have havg := avgErrProb_uniqueSuperCodewordDecoder_le (N := N) hM hJ C
    (fun i ↦
      (Multiset.toFinset_card_of_nodup ((isMultisetFree_iff _).mp hC_free i)).trans (C i).2)
    (separationK1_le_card hMQ J)
    (fun i j hij ↦ by
      rw [← codewordInterCard_eq_toFinset_inter_card ((isMultisetFree_iff _).mp hC_free i)]
      exact hC_inter i j hij)
    (fun i x ↦ Multiset.nodup_iff_count_le_one.mp ((isMultisetFree_iff _).mp hC_free i) x)
  simp only [Nat.cast_one, mul_one] at havg
  rw [optNoiselessErrProbNoMultiset_def]
  exact (optErrProbNoMultiset_le_avgErrProb hM (noiselessChannel Q) hC_free
    (detDecoder (uniqueSuperCodewordDecoder (N := N) hJ C))).trans havg

end Achievability

/-! ### 2. Genie Indistinguishability Converse and Theorem `thm:main` -/

section Converse

/-- Two-codeword Bayes indistinguishability lemma for arbitrary discrete channels
`T : Fin Q → PMF β`: for distinct messages `i ≠ j`, the sum of pointwise minimum output
likelihoods lower-bounds `condErrProb hM (C i) T dec i + condErrProb hM (C j) T dec j`. -/
theorem pairwise_min_outputLaw_le_add_condErrProb {β : Type*} [Fintype β] {Q M J N : ℕ}
    (hM : 0 < M) (C : OuterCodebook Q M J) (T : Fin Q → PMF β)
    (dec : (Fin N → β) → PMF (Fin J)) {i j : Fin J} (hij : i ≠ j) :
    ∑ y : Fin N → β,
        min ((outputLaw N (C i).1 (C i).2 hM T y).toReal)
          ((outputLaw N (C j).1 (C j).2 hM T y).toReal) ≤
      condErrProb hM (C i) T dec i + condErrProb hM (C j) T dec j := by
  let Pi := outputLaw N (C i).1 (C i).2 hM T
  let Pj := outputLaw N (C j).1 (C j).2 hM T
  have hcond_eq : ∀ m : Fin J, condErrProb hM (C m) T dec m =
      ∑ y : Fin N → β,
        (outputLaw N (C m).1 (C m).2 hM T y).toReal * (1 - (dec y m).toReal) := fun m ↦ by
    rw [condErrProb_def, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun y _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ y) (PMF.apply_ne_top _ m)]
    simp_rw [ENNReal.toReal_mul]
    conv_lhs =>
      rw [← sum_pmf_toReal_eq_one (outputLaw N (C m).1 (C m).2 hM T), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hcond_eq i, hcond_eq j, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hdec_sum : (dec y i).toReal + (dec y j).toReal ≤ 1 := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i, j} : Finset (Fin J)))
      fun m _ _ ↦ ENNReal.toReal_nonneg (a := dec y m)
    rw [Finset.sum_pair hij] at hle
    exact hle.trans_eq (sum_pmf_toReal_eq_one (dec y))
  have h1i : 0 ≤ 1 - (dec y i).toReal := by
    linarith [ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (dec y).coe_le_one i)]
  have h1j : 0 ≤ 1 - (dec y j).toReal := by
    linarith [ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (dec y).coe_le_one j)]
  calc min ((Pi y).toReal) ((Pj y).toReal)
      ≤ min ((Pi y).toReal) ((Pj y).toReal) * ((1 - (dec y i).toReal) + (1 - (dec y j).toReal)) :=
        le_mul_of_one_le_right (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (by linarith)
    _ ≤ (Pi y).toReal * (1 - (dec y i).toReal) + (Pj y).toReal * (1 - (dec y j).toReal) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) h1i)
          (mul_le_mul_of_nonneg_right (min_le_right _ _) h1j)

/-- Product-factorization lower bound on the total variation overlap of `outputLaw`:
`(∑ b, min (P_A b) (P_B b)) ^ N ≤ ∑ y, min (outputLaw A y) (outputLaw B y)`. -/
theorem sum_min_outputLaw_ge_pow_sum_min {β : Type*} [Fintype β] {Q M : ℕ} (N : ℕ)
    (hM : 0 < M) (A B : OuterCodeword Q M) (T : Fin Q → PMF β) :
    (∑ b : β, min (((singleSamplePMF A.1 A.2 hM).bind T b).toReal)
        (((singleSamplePMF B.1 B.2 hM).bind T b).toReal)) ^ N ≤
      ∑ y : Fin N → β,
        min ((outputLaw N A.1 A.2 hM T y).toReal) ((outputLaw N B.1 B.2 hM T y).toReal) := by
  let qA := (singleSamplePMF A.1 A.2 hM).bind T
  let qB := (singleSamplePMF B.1 B.2 hM).bind T
  have hprod_sum : (∑ b : β, min ((qA b).toReal) ((qB b).toReal)) ^ N =
      ∑ y : Fin N → β, ∏ r : Fin N, min ((qA (y r)).toReal) ((qB (y r)).toReal) := by
    calc (∑ b : β, min ((qA b).toReal) ((qB b).toReal)) ^ N
        = ∏ _r : Fin N, ∑ b : β, min ((qA b).toReal) ((qB b).toReal) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∑ y : Fin N → β, ∏ r : Fin N, min ((qA (y r)).toReal) ((qB (y r)).toReal) :=
          Fintype.prod_sum fun _ : Fin N ↦ fun b : β ↦ min ((qA b).toReal) ((qB b).toReal)
  rw [hprod_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [outputLaw_def, outputLaw_def, sampleLaw_apply, sampleLaw_apply,
    ENNReal.toReal_prod, ENNReal.toReal_prod]
  exact le_min
    (Finset.prod_le_prod₀ (fun _ _ ↦ le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      fun _ _ ↦ min_le_left _ _)
    (Finset.prod_le_prod₀ (fun _ _ ↦ le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      fun _ _ ↦ min_le_right _ _)

/-- Exact identity relating `codewordInterCard A B / M` to the `ℓ_1`-overlap of single-draw
sampling distributions `singleSamplePMF`. -/
theorem codewordInterCard_div_eq_sum_min_singleSamplePMF {Q M : ℕ} (hM : 0 < M)
    (A B : OuterCodeword Q M) :
    (codewordInterCard A B : ℝ) / M =
      ∑ x : Fin Q, min ((singleSamplePMF A.1 A.2 hM x).toReal)
        ((singleSamplePMF B.1 B.2 hM x).toReal) := by
  rw [codewordInterCard_eq_sum_min_count, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [singleSamplePMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast]
  rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg M)]

/-- Lower bound on the single-draw output overlap after passing through any discrete channel
`T : Fin Q → PMF β`:
`(codewordInterCard A B : ℝ) / M ≤ ∑ b, min ((P_A ≫= T) b) ((P_B ≫= T) b)`. -/
theorem codewordInterCard_div_le_sum_min_bind {β : Type*} [Fintype β] {Q M : ℕ}
    (hM : 0 < M) (A B : OuterCodeword Q M) (T : Fin Q → PMF β) :
    (codewordInterCard A B : ℝ) / M ≤
      ∑ b : β, min (((singleSamplePMF A.1 A.2 hM).bind T b).toReal)
        (((singleSamplePMF B.1 B.2 hM).bind T b).toReal) := by
  let pA := singleSamplePMF A.1 A.2 hM
  let pB := singleSamplePMF B.1 B.2 hM
  have hbind : ∀ (P : PMF (Fin Q)) (b : β),
      ((P.bind T) b).toReal = ∑ x : Fin Q, (P x).toReal * (T x b).toReal := fun P b ↦ by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun x _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ x) (PMF.apply_ne_top _ b)]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  calc (codewordInterCard A B : ℝ) / M
      = ∑ x : Fin Q, min ((pA x).toReal) ((pB x).toReal) * ∑ b : β, (T x b).toReal := by
        rw [codewordInterCard_div_eq_sum_min_singleSamplePMF hM A B]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [sum_pmf_toReal_eq_one (T x), mul_one]
    _ = ∑ b : β, ∑ x : Fin Q, min ((pA x).toReal) ((pB x).toReal) * (T x b).toReal := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ b : β, min ((pA.bind T b).toReal) ((pB.bind T b).toReal) :=
        Finset.sum_le_sum fun b _ ↦ by
          rw [hbind pA b, hbind pB b]
          exact le_min
            (Finset.sum_le_sum fun _ _ ↦
              mul_le_mul_of_nonneg_right (min_le_left _ _) ENNReal.toReal_nonneg)
            (Finset.sum_le_sum fun _ _ ↦
              mul_le_mul_of_nonneg_right (min_le_right _ _) ENNReal.toReal_nonneg)

/-- Collision-pair averaging lemma for any discrete channel `T : Fin Q → PMF β`: given `r`
pairwise disjoint collision pairs `(u k, v k)` with `J ≤ 4 * r` each satisfying
`b ≤ condErrProb hM (C (u k)) T dec (u k) + condErrProb hM (C (v k)) T dec (v k)` (`0 ≤ b`),
we have `(1 / 4 : ℝ) * b ≤ avgErrProb hM C T dec`. -/
theorem avgErrProb_ge_quarter_of_collision_pairs {β : Type*} [Fintype β] {Q M J N r : ℕ}
    (hM : 0 < M) (hJ : 0 < J) (C : OuterCodebook Q M J) (T : Fin Q → PMF β)
    (dec : (Fin N → β) → PMF (Fin J)) (u v : Fin r ↪ Fin J) (hJr : J ≤ 4 * r)
    (hdisj : Disjoint (Finset.univ.map u) (Finset.univ.map v)) {b : ℝ} (hb0 : 0 ≤ b)
    (hpair : ∀ k : Fin r,
      b ≤ condErrProb hM (C (u k)) T dec (u k) + condErrProb hM (C (v k)) T dec (v k)) :
    (1 / 4 : ℝ) * b ≤ avgErrProb hM C T dec := by
  rw [avgErrProb_def]
  have hsum_pair : (r : ℝ) * b ≤
      ∑ m : Fin J, condErrProb hM (C m) T dec m := by
    calc (r : ℝ) * b = ∑ _k : Fin r, b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (∑ k : Fin r, condErrProb hM (C (u k)) T dec (u k)) +
            (∑ k : Fin r, condErrProb hM (C (v k)) T dec (v k)) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun k _ ↦ hpair k
      _ ≤ ∑ m : Fin J, condErrProb hM (C m) T dec m := by
          rw [← Finset.sum_map Finset.univ u (fun m ↦ condErrProb hM (C m) T dec m),
            ← Finset.sum_map Finset.univ v (fun m ↦ condErrProb hM (C m) T dec m),
            ← Finset.sum_union hdisj]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun m _ _ ↦ condErrProb_nonneg hM (C m) T dec m
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  have hJr_real : (1 / 4 : ℝ) ≤ (r : ℝ) / J := by
    rw [div_le_div_iff₀ (by positivity) hJpos]; exact_mod_cast (by linarith : 1 * J ≤ r * 4)
  calc (1 / 4 : ℝ) * b ≤ ((r : ℝ) / J) * b := mul_le_mul_of_nonneg_right hJr_real hb0
    _ = (J : ℝ)⁻¹ * ((r : ℝ) * b) := by ring
    _ ≤ (J : ℝ)⁻¹ * ∑ m : Fin J, condErrProb hM (C m) T dec m :=
        mul_le_mul_of_nonneg_left hsum_pair (by positivity)

private lemma avgErrProb_noiseless_ge_quarter_of_pairs {Q M J N K r : ℕ}
    (hM : 0 < M) (hJ : 0 < J) (C : OuterCodebook Q M J) (dec : (Fin N → Fin Q) → PMF (Fin J))
    (u v : Fin r ↪ Fin J) (hJr : J ≤ 4 * r)
    (hdisj : Disjoint (Finset.univ.map u) (Finset.univ.map v))
    (hinter : ∀ k : Fin r, K ≤ codewordInterCard (C (u k)) (C (v k))) :
    (1 / 4 : ℝ) * ((K : ℝ) / M) ^ N ≤ avgErrProb hM C (noiselessChannel Q) dec := by
  refine avgErrProb_ge_quarter_of_collision_pairs hM hJ C (noiselessChannel Q) dec u v hJr hdisj
    (by positivity) fun k ↦ ?_
  have hne : u k ≠ v k := fun heq ↦ Finset.disjoint_left.mp hdisj
    (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, heq.symm⟩)
  exact (pow_le_pow_left₀ (by positivity)
    ((div_le_div_of_nonneg_right (by exact_mod_cast hinter k) (by positivity)).trans
      (codewordInterCard_div_le_sum_min_bind hM (C (u k)) (C (v k))
        (noiselessChannel Q))) N).trans
    ((sum_min_outputLaw_ge_pow_sum_min N hM (C (u k)) (C (v k)) (noiselessChannel Q)).trans
      (pairwise_min_outputLaw_le_add_condErrProb hM C (noiselessChannel Q) dec hne))

/-- Converse bound of Theorem `thm:main` (`main.tex:201, 209-242`): for `0 < Q`, `0 < M`, and
`4 ≤ J`, `(1 / 4 : ℝ) * (separationK2 Q M J / M) ^ N ≤ optNoiselessErrProb Q M J N hM`. -/
theorem quarter_mul_separationK2_pow_le_optNoiselessErrProb {Q M J N : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hJ : 4 ≤ J) :
    (1 / 4 : ℝ) * ((separationK2 Q M J : ℝ) / M) ^ N ≤ optNoiselessErrProb Q M J N hM := by
  rw [optNoiselessErrProb_def, le_optErrProb_iff hQ hM (by omega : 0 < J)]
  intro C dec
  obtain ⟨r, u, v, _, hJr, hdisj, hK2⟩ := exists_collision_pairs_separationK2 hQ hJ C
  exact avgErrProb_noiseless_ge_quarter_of_pairs hM (by omega) C dec u v hJr hdisj hK2

/-- Theorem `thm:main` (`main.tex:198-242`): non-asymptotic bounds on the optimal noiseless error
probability whenever `M ≤ Q`, `0 < M`, and `4 ≤ J`. -/
theorem noiseless_nonAsymp_bounds {Q M J N : ℕ} (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 4 ≤ J) :
    (1 / 4 : ℝ) * ((separationK2 Q M J : ℝ) / M) ^ N ≤ optNoiselessErrProb Q M J N hM ∧
      optNoiselessErrProb Q M J N hM ≤ optNoiselessErrProbNoMultiset Q M J N hM ∧
      optNoiselessErrProbNoMultiset Q M J N hM ≤
        (M.choose (separationK1 Q M J) : ℝ) * ((separationK1 Q M J : ℝ) / M) ^ N :=
  ⟨quarter_mul_separationK2_pow_le_optNoiselessErrProb (lt_of_lt_of_le hM hMQ) hM hJ,
    optNoiselessErrProb_le_optNoiselessErrProbNoMultiset hMQ hM (by omega),
    optNoiselessErrProbNoMultiset_le_choose_mul_div_pow hMQ hM (by omega)⟩

/-- Multiset-free converse companion to `thm:main` (`main.tex:417-420`): for `M ≤ Q`, `0 < M`,
and `4 ≤ J`,
`(1 / 4 : ℝ) * (separationK3 Q M J / M) ^ N ≤ optNoiselessErrProbNoMultiset Q M J N hM`. -/
theorem quarter_mul_separationK3_pow_le_optNoiselessErrProbNoMultiset {Q M J N : ℕ}
    (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 4 ≤ J) :
    (1 / 4 : ℝ) * ((separationK3 Q M J : ℝ) / M) ^ N ≤
      optNoiselessErrProbNoMultiset Q M J N hM := by
  rw [optNoiselessErrProbNoMultiset_def, le_optErrProbNoMultiset_iff hMQ hM (by omega)]
  intro C dec hC_free
  obtain ⟨r, u, v, _, hJr, hdisj, hK3⟩ := exists_collision_pairs_separationK3 hMQ hJ hC_free
  exact avgErrProb_noiseless_ge_quarter_of_pairs hM (by omega) C dec u v hJr hdisj hK3

end Converse

section AsympHelpers

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have hneg : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
  have hpos : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    have hmul : Real.exp (1 / 3 : ℝ) * Real.exp (-1 / 3 : ℝ) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    nlinarith [Real.exp_pos (1 / 3 : ℝ)]
  have hcube : Real.exp 1 = (Real.exp (1 / 3 : ℝ)) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  linarith [pow_le_pow_left₀ (Real.exp_pos _).le hpos 3]

private lemma tendsto_log_nat_atTop :
    Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_rpow_nat_atTop {e : ℝ} (he : 0 < e) :
    Tendsto (fun M : ℕ ↦ (M : ℝ) ^ e) atTop atTop :=
  (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop

private lemma tendsto_exp_rpow_nat_atTop {e : ℝ} (he : 0 < e) :
    Tendsto (fun M : ℕ ↦ Real.exp ((M : ℝ) ^ e)) atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_rpow_nat_atTop he)

private lemma tendsto_N_atTop {cN : ℝ} {N : ℕ → ℕ} (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M) :
    Tendsto (fun M : ℕ ↦ (N M : ℝ)) atTop atTop :=
  tendsto_atTop_mono' atTop hN (tendsto_natCast_atTop_atTop.const_mul_atTop hcN)

private lemma tendsto_const_div_log (C : ℝ) :
    Tendsto (fun M : ℕ ↦ C / Real.log M) atTop (𝓝 0) :=
  (tendsto_const_nhds (x := C)).div_atTop tendsto_log_nat_atTop

private lemma tendsto_const_div_N_log {cN : ℝ} {N : ℕ → ℕ} (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M) (C : ℝ) :
    Tendsto (fun M : ℕ ↦ C / ((N M : ℝ) * Real.log M)) atTop (𝓝 0) :=
  (tendsto_const_nhds (x := C)).div_atTop
    ((tendsto_N_atTop hcN hN).atTop_mul_atTop₀ tendsto_log_nat_atTop)

private lemma tendsto_log_log_div_log :
    Tendsto (fun M : ℕ ↦ Real.log (Real.log (M : ℝ)) / Real.log M) atTop (𝓝 0) :=
  (((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero).comp
    tendsto_log_nat_atTop).congr'
    (Eventually.of_forall fun M ↦ by simp [Function.comp, Real.rpow_one])

private lemma ceil_max_le_add_one {a b B : ℝ} (hb0 : 0 ≤ b) (ha : a ≤ B) (hb : b ≤ B) :
    (⌈max a b⌉₊ : ℝ) ≤ B + 1 :=
  (Nat.ceil_lt_add_one (le_max_of_le_right hb0)).le.trans (by linarith [max_le ha hb])

private lemma eventually_rpow_le_of_tendsto_log_div {α β : ℝ} {Q : ℕ → ℕ}
    (hα0 : 0 < α) (hβα : β < α)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M) / Real.log M) atTop (𝓝 α)) :
    ∀ᶠ M : ℕ in atTop, (M : ℝ) ^ β ≤ (Q M : ℝ) := by
  let γ : ℝ := max β (α / 2)
  have hγ0 : 0 < γ := lt_of_lt_of_le (half_pos hα0) (le_max_right _ _)
  filter_upwards [eventually_ge_atTop 2,
    hQ.eventually (Ioi_mem_nhds (max_lt hβα (half_lt_self hα0)))] with M hM2 hQM
  have hMpos : (0 : ℝ) < M := by positivity
  have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
  have hlt : γ * Real.log M < Real.log (Q M) := (lt_div_iff₀ hlogM).mp hQM
  have hQpos : (0 : ℝ) < Q M := by
    by_contra h0
    have hQ0 : Q M = 0 := by exact_mod_cast le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
    rw [hQ0, Nat.cast_zero, Real.log_zero] at hlt; linarith [mul_pos hγ0 hlogM]
  have hpow_γ : (M : ℝ) ^ γ ≤ (Q M : ℝ) := by
    rw [← Real.exp_log hQpos, Real.rpow_def_of_pos hMpos]; exact Real.exp_le_exp.mpr (by linarith)
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ M))
    (le_max_left β (α / 2))).trans hpow_γ

private lemma eventually_le_rpow_of_tendsto_log_div {α γ : ℝ} {Q : ℕ → ℕ} (hαγ : α < γ)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M) / Real.log M) atTop (𝓝 α)) :
    ∀ᶠ M : ℕ in atTop, (Q M : ℝ) ≤ (M : ℝ) ^ γ := by
  filter_upwards [eventually_ge_atTop 2, hQ.eventually (Iio_mem_nhds hαγ)] with M hM2 hQM
  have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
  rcases Nat.eq_zero_or_pos (Q M) with h0 | hQpos
  · rw [h0, Nat.cast_zero]; positivity
  · have hlt : Real.log (Q M) < γ * Real.log M := (div_lt_iff₀ hlogM).mp hQM
    rw [← Real.exp_log (by exact_mod_cast hQpos : (0 : ℝ) < Q M),
      Real.rpow_def_of_pos (by positivity)]
    exact Real.exp_le_exp.mpr (by linarith)

private lemma eventually_nat_le_of_tendsto_log_div {α : ℝ} {Q : ℕ → ℕ} (hα : 1 < α)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M) / Real.log M) atTop (𝓝 α)) :
    ∀ᶠ M : ℕ in atTop, M ≤ Q M := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_rpow_le_of_tendsto_log_div (by linarith) hα hQ] with M _ hpow
  exact_mod_cast (Real.rpow_one (M : ℝ)).symm.le.trans hpow

private lemma eventually_pos_J_of_log_div_atTop {J : ℕ → ℕ}
    (hJ : Tendsto (fun M : ℕ ↦ Real.log (J M) / Real.log M) atTop atTop) :
    ∀ᶠ M : ℕ in atTop, 4 ≤ J M ∧ 1 < Real.log (J M) := by
  filter_upwards [eventually_ge_atTop 2,
    hJ.eventually_ge_atTop (Real.log 4 / Real.log 2 + 1)] with M hM2 hJM
  have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
  have hlog_le : Real.log 4 ≤ (Real.log 4 / Real.log 2) * Real.log M := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num))]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by exact_mod_cast hM2))
      (Real.log_nonneg (by norm_num))
  have hlog4 : Real.log 4 < Real.log (J M) := by nlinarith [(le_div_iff₀ hlogM).mp hJM]
  have h4 : 4 ≤ J M := by
    by_contra hlt
    rcases Nat.eq_zero_or_pos (J M) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero] at hlog4
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
    · exact absurd (Real.log_le_log (by exact_mod_cast hpos : (0 : ℝ) < J M)
        (by exact_mod_cast (by omega : J M ≤ 4))) (not_le.mpr hlog4)
  exact ⟨h4, ((Real.log_exp 1).symm.trans_lt
    (Real.log_lt_log (Real.exp_pos 1) exp_one_lt_four)).trans hlog4⟩

private lemma tendsto_mul_log2_div_N_log {cN : ℝ} {N : ℕ → ℕ} (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M) :
    Tendsto (fun M : ℕ ↦ (M : ℝ) * Real.log 2 / ((N M : ℝ) * Real.log M)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := Real.log 2 / cN)).div_atTop tendsto_log_nat_atTop) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with M hM2
    have := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M); positivity
  · filter_upwards [eventually_ge_atTop 2, hN] with M hM2 hNM
    have hlog_pos := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
    have hNpos : (0 : ℝ) < N M := lt_of_lt_of_le (mul_pos hcN (by positivity)) hNM
    have hratio : (M : ℝ) / (N M : ℝ) ≤ 1 / cN := by rw [div_le_div_iff₀ hNpos hcN]; linarith
    calc (M : ℝ) * Real.log 2 / ((N M : ℝ) * Real.log (M : ℝ))
        = ((M : ℝ) / (N M : ℝ)) * (Real.log 2 / Real.log (M : ℝ)) := by ring
      _ ≤ (1 / cN) * (Real.log 2 / Real.log (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hratio
            (div_nonneg (Real.log_nonneg (by norm_num)) hlog_pos.le)
      _ = (Real.log 2 / cN) / Real.log (M : ℝ) := by ring

private lemma div_N_mul_ge_of_le_two_pow_mul_pow {M N : ℕ} {P base L : ℝ}
    (hNpos : (0 : ℝ) < N) (hLpos : 0 < L) (hPpos : 0 < P) (hbpos : 0 < base)
    (hPub : P ≤ (2 : ℝ) ^ M * base ^ N) :
    (-Real.log base) / L - (M : ℝ) * Real.log 2 / ((N : ℝ) * L) ≤
      Real.log (1 / P) / ((N : ℝ) * L) := by
  have hlog := Real.log_le_log hPpos hPub
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have hlog_inv : Real.log (1 / P) = -Real.log P := by rw [one_div, Real.log_inv]
  refine le_trans (le_of_eq (by field_simp [hNpos.ne', hLpos.ne']))
    (div_le_div_of_nonneg_right
      (by linarith : (N : ℝ) * (-Real.log base) - (M : ℝ) * Real.log 2 ≤ Real.log (1 / P))
      (mul_pos hNpos hLpos).le)

private lemma div_N_mul_le_of_quarter_mul_pow {N : ℕ} {P base L : ℝ}
    (hNpos : (0 : ℝ) < N) (hLpos : 0 < L) (hbpos : 0 < base)
    (hPlb : (1 / 4 : ℝ) * base ^ N ≤ P) :
    Real.log (1 / P) / ((N : ℝ) * L) ≤
      (-Real.log base) / L + Real.log 4 / ((N : ℝ) * L) := by
  have hlog := Real.log_le_log (by positivity) hPlb
  rw [Real.log_mul (by positivity) (by positivity), one_div, Real.log_inv, Real.log_pow] at hlog
  have hlog_inv : Real.log (1 / P) = -Real.log P := by rw [one_div, Real.log_inv]
  refine (div_le_div_of_nonneg_right
    (by linarith : Real.log (1 / P) ≤ Real.log 4 + (N : ℝ) * (-Real.log base))
    (mul_pos hNpos hLpos).le).trans_eq ?_
  field_simp [hNpos.ne', hLpos.ne']; ring

private lemma neg_log_mul_rpow_div {M : ℕ} {A e : ℝ} (hM : 2 ≤ M) (hA : 0 < A) :
    (-Real.log (A * (M : ℝ) ^ e)) / Real.log M = -e - Real.log A / Real.log M := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hlogM := Real.log_pos (by exact_mod_cast hM : (1 : ℝ) < M)
  rw [Real.log_mul hA.ne' (by positivity), Real.log_rpow hMpos]; field_simp [hlogM.ne']; ring

private lemma log_inv_div_N_log_ge_of_rpow_le {M N : ℕ} {P A e : ℝ}
    (hM2 : 2 ≤ M) (hNpos : (0 : ℝ) < N) (hPpos : 0 < P) (hA : 0 < A)
    (hPub : P ≤ (2 : ℝ) ^ M * (A * (M : ℝ) ^ e) ^ N) :
    -e - Real.log A / Real.log M - (M : ℝ) * Real.log 2 / ((N : ℝ) * Real.log M) ≤
      Real.log (1 / P) / ((N : ℝ) * Real.log M) := by
  have hge := div_N_mul_ge_of_le_two_pow_mul_pow hNpos
    (Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)) hPpos (by positivity) hPub
  rw [neg_log_mul_rpow_div hM2 hA] at hge; exact hge

private lemma log_inv_div_N_log_le_of_rpow_ge {M N : ℕ} {P A e : ℝ}
    (hM2 : 2 ≤ M) (hNpos : (0 : ℝ) < N) (hA : 0 < A)
    (hPlb : (1 / 4 : ℝ) * (A * (M : ℝ) ^ e) ^ N ≤ P) :
    Real.log (1 / P) / ((N : ℝ) * Real.log M) ≤
      -e + Real.log 4 / ((N : ℝ) * Real.log M) - Real.log A / Real.log M := by
  have hle := div_N_mul_le_of_quarter_mul_pow hNpos
    (Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)) (by positivity) hPlb
  rw [neg_log_mul_rpow_div hM2 hA] at hle; linarith

private lemma tendsto_log_floor_rpow_div {α : ℝ} (hα : 0 < α) :
    Tendsto (fun M : ℕ ↦ Real.log (⌊(M : ℝ) ^ α⌋₊ : ℝ) / Real.log M) atTop (𝓝 α) := by
  have hPow := tendsto_rpow_nat_atTop hα
  have hlo : Tendsto (fun M : ℕ ↦ α + Real.log (1 / 2) / Real.log M) atTop (𝓝 α) := by
    simpa using (tendsto_const_nhds (x := α)).add (tendsto_const_div_log (Real.log (1 / 2)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, hPow.eventually_ge_atTop 2] with M hM2 _
    have hMpos : (0 : ℝ) < M := by positivity
    have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
    have hhalf : (1 / 2 : ℝ) * (M : ℝ) ^ α ≤ (⌊(M : ℝ) ^ α⌋₊ : ℝ) := by
      linarith [Nat.sub_one_lt_floor ((M : ℝ) ^ α)]
    have hlog := Real.log_le_log (by positivity) hhalf
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hMpos] at hlog
    refine le_trans (le_of_eq (by field_simp [hlogM.ne']; ring))
      (div_le_div_of_nonneg_right hlog hlogM.le)
  · filter_upwards [eventually_ge_atTop 2, hPow.eventually_ge_atTop 1] with M hM2 hMα
    have hMpos : (0 : ℝ) < M := by positivity
    have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
    have _ : (1 : ℝ) ≤ (⌊(M : ℝ) ^ α⌋₊ : ℝ) := by
      exact_mod_cast Nat.le_floor (by simpa using hMα)
    exact (div_le_iff₀ hlogM).mpr ((Real.log_le_log (by positivity)
      (Nat.floor_le (by positivity : 0 ≤ (M : ℝ) ^ α))).trans_eq (Real.log_rpow hMpos α))

end AsympHelpers

/-! ### 3. Large-`J` Regime (`thm:main_exponent`, `cor:exp_m_s`) -/

section LargeJ

private lemma tendsto_lowRate_squeeze_large_J {α c cN : ℝ} {Q J N : ℕ → ℕ}
    (hα : 1 < α) (hc : 0 < c) (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M) / Real.log M) atTop (𝓝 α))
    (hJ_lo : ∀ᶠ M : ℕ in atTop, Real.exp ((M : ℝ) ^ (2 - α + c)) ≤ J M)
    (hJ_hi : Tendsto (fun M : ℕ ↦ Real.log (J M) / Real.log M) atTop atTop)
    (hJ_sub : Tendsto (fun M : ℕ ↦ Real.log (J M) / ((M : ℝ) * Real.log M)) atTop (𝓝 0))
    (P : (M : ℕ) → 0 < M → ℝ)
    (hP_lo : ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      (1 / 4 : ℝ) * ((separationK2 (Q M) M (J M) : ℝ) / M) ^ (N M) ≤ P M hM)
    (hP_hi : ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      P M hM ≤ (M.choose (separationK1 (Q M) M (J M)) : ℝ) *
        ((separationK1 (Q M) M (J M) : ℝ) / M) ^ (N M)) :
    Tendsto (fun M : ℕ ↦
      if hM : 0 < M then
        Real.log (1 / P M hM) /
          ((N M : ℝ) * Real.log ((M : ℝ) * Real.log M / Real.log (J M)))
      else 0) atTop (𝓝 1) := by
  let δ : ℝ := min ((α - 1) / 2) (c / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hQ₁ := eventually_rpow_le_of_tendsto_log_div (by linarith) (by linarith : α - δ < α) hQ
  have hJ_lo₁ : ∀ᶠ M : ℕ in atTop, Real.exp ((M : ℝ) ^ (2 - (α - δ) + (c - δ))) ≤ J M := by
    simpa [show 2 - (α - δ) + (c - δ) = 2 - α + c by ring] using hJ_lo
  obtain ⟨C₁, hC₁, hK₁_ub⟩ := eventually_separationK1_le_mul_log_div_log
    (by dsimp [δ]; linarith [min_le_left ((α - 1) / 2) (c / 2)])
    (by dsimp [δ]; linarith [min_le_right ((α - 1) / 2) (c / 2)]) hQ₁ hJ_lo₁ hJ_hi
  have hQ_pos : ∀ᶠ M : ℕ in atTop, 1 ≤ Q M := by
    filter_upwards [eventually_ge_atTop 1, eventually_nat_le_of_tendsto_log_div hα hQ]
      with M _ hMQ; omega
  have hQ₂ : ∀ᶠ M : ℕ in atTop, (Q M : ℝ) ≤ (1 : ℝ) * (M : ℝ) ^ (α + 1) := by
    simpa [one_mul] using eventually_le_rpow_of_tendsto_log_div (by linarith : α < α + 1) hQ
  have hJ_ub₂ : ∀ᶠ M : ℕ in atTop, (J M : ℝ) ≤ 2 * (M : ℝ) ^ ((α + 1) * M) := by
    filter_upwards [eventually_ge_atTop 2,
      hJ_sub.eventually (Iio_mem_nhds (by linarith : 0 < α + 1))] with M hM2 hJM
    have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
    have hlt := (div_lt_iff₀ (mul_pos (by positivity) hlogM)).mp hJM
    rcases Nat.eq_zero_or_pos (J M) with h0 | hJpos
    · rw [h0, Nat.cast_zero]; positivity
    · have hle : (J M : ℝ) ≤ (M : ℝ) ^ ((α + 1) * M) := by
        rw [← Real.exp_log (by exact_mod_cast hJpos : (0 : ℝ) < J M),
          Real.rpow_def_of_pos (by positivity)]
        exact Real.exp_le_exp.mpr (by nlinarith)
      linarith [show (0 : ℝ) ≤ (M : ℝ) ^ ((α + 1) * M) by positivity]
  obtain ⟨C₂, hC₂, hK₂_lb⟩ := eventually_mul_log_div_log_le_separationK2
    (by linarith : 1 < α + 1) le_rfl hQ_pos hQ₂ hJ_hi hJ_ub₂
  let L : ℕ → ℝ := fun M ↦ Real.log ((M : ℝ) * Real.log M / Real.log (J M))
  have hL_atTop : Tendsto L atTop atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    have hinv :
        Tendsto (fun M : ℕ ↦ (Real.log (J M) / ((M : ℝ) * Real.log M))⁻¹) atTop atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hJ_sub, ?_⟩)
      filter_upwards [eventually_ge_atTop 2, eventually_pos_J_of_log_div_atTop hJ_hi]
        with M hM2 ⟨_, hlogJ⟩
      exact div_pos (by linarith) (mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hM2)))
    exact hinv.congr' (Eventually.of_forall fun M ↦ inv_div _ _)
  let lo : ℕ → ℝ := fun M ↦ 1 - Real.log 2 / (cN * L M) - Real.log C₁ / L M
  let hi : ℕ → ℝ := fun M ↦ 1 + Real.log 4 / ((N M : ℝ) * L M) - Real.log C₂ / L M
  have hlo_lim : Tendsto lo atTop (𝓝 1) := by
    simpa [lo] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := Real.log 2)).div_atTop (hL_atTop.const_mul_atTop hcN))).sub
      ((tendsto_const_nhds (x := Real.log C₁)).div_atTop hL_atTop)
  have hhi_lim : Tendsto hi atTop (𝓝 1) := by
    simpa [hi] using ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := Real.log 4)).div_atTop
        ((tendsto_N_atTop hcN hN).atTop_mul_atTop₀ hL_atTop))).sub
      ((tendsto_const_nhds (x := Real.log C₂)).div_atTop hL_atTop)
  have hboth : ∀ᶠ M : ℕ in atTop,
      lo M ≤ (if hM : 0 < M then Real.log (1 / P M hM) / ((N M : ℝ) * L M) else 0) ∧
        (if hM : 0 < M then Real.log (1 / P M hM) / ((N M : ℝ) * L M) else 0) ≤ hi M := by
    filter_upwards [eventually_ge_atTop 2, hN, hK₁_ub, hK₂_lb, hP_lo, hP_hi,
      eventually_pos_J_of_log_div_atTop hJ_hi, hL_atTop.eventually_gt_atTop 0]
      with M hM2 hNM hK₁ hK₂ hPlo hPhi ⟨_, hlogJ⟩ hLpos
    have hM : 0 < M := by omega
    rw [dite_eq_left hM]
    have hMpos : (0 : ℝ) < M := by positivity
    have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
    have hlogJ_pos : 0 < Real.log (J M) := by linarith
    have hNpos : (0 : ℝ) < N M := lt_of_lt_of_le (mul_pos hcN hMpos) hNM
    have hK₂_pos : (0 : ℝ) < separationK2 (Q M) M (J M) :=
      lt_of_lt_of_le (mul_pos hC₂ (div_pos hlogJ_pos hlogM)) hK₂
    have hPlo_pos : 0 < P M hM := lt_of_lt_of_le (by positivity) (hPlo hM)
    have hlog_b : ∀ C : ℝ, 0 < C →
        (-Real.log (C * (Real.log (J M) / ((M : ℝ) * Real.log M)))) / L M =
          1 - Real.log C / L M := fun C hC ↦ by
      rw [Real.log_mul hC.ne' (div_pos hlogJ_pos (mul_pos hMpos hlogM)).ne',
        show Real.log (Real.log (J M) / ((M : ℝ) * Real.log M)) = -L M by
          dsimp [L]; rw [← Real.log_inv, inv_div]]
      field_simp [hLpos.ne']; ring
    constructor
    · have hK₁_div : (separationK1 (Q M) M (J M) : ℝ) / M ≤
          C₁ * (Real.log (J M) / ((M : ℝ) * Real.log M)) :=
        (div_le_div_of_nonneg_right hK₁ hMpos.le).trans_eq (by ring)
      have hPhi_le : P M hM ≤
          (2 : ℝ) ^ M * (C₁ * (Real.log (J M) / ((M : ℝ) * Real.log M))) ^ (N M) :=
        (hPhi hM).trans (mul_le_mul (by exact_mod_cast Nat.choose_le_two_pow M _)
          (pow_le_pow_left₀ (by positivity) hK₁_div (N M)) (by positivity) (by positivity))
      have hge := div_N_mul_ge_of_le_two_pow_mul_pow hNpos hLpos hPlo_pos
        (mul_pos hC₁ (div_pos hlogJ_pos (mul_pos hMpos hlogM))) hPhi_le
      rw [hlog_b C₁ hC₁] at hge
      have hM_div : (M : ℝ) * Real.log 2 / ((N M : ℝ) * L M) ≤ Real.log 2 / (cN * L M) := by
        have hratio : (M : ℝ) / (N M : ℝ) ≤ 1 / cN := by rw [div_le_div_iff₀ hNpos hcN]; linarith
        calc (M : ℝ) * Real.log 2 / ((N M : ℝ) * L M)
            = ((M : ℝ) / (N M : ℝ)) * (Real.log 2 / L M) := by ring
          _ ≤ (1 / cN) * (Real.log 2 / L M) :=
              mul_le_mul_of_nonneg_right hratio
                (div_nonneg (Real.log_nonneg (by norm_num)) hLpos.le)
          _ = Real.log 2 / (cN * L M) := by ring
      dsimp [lo]; linarith
    · have hK₂_div : C₂ * (Real.log (J M) / ((M : ℝ) * Real.log M)) ≤
          (separationK2 (Q M) M (J M) : ℝ) / M := by
        calc C₂ * (Real.log (J M) / ((M : ℝ) * Real.log M))
            = (C₂ * (Real.log (J M) / Real.log M)) / M := by ring
          _ ≤ (separationK2 (Q M) M (J M) : ℝ) / M := div_le_div_of_nonneg_right hK₂ hMpos.le
      have hPlo_ge : (1 / 4 : ℝ) * (C₂ * (Real.log (J M) / ((M : ℝ) * Real.log M))) ^ (N M) ≤
          P M hM :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hK₂_div (N M))
          (by positivity)).trans (hPlo hM)
      have hle := div_N_mul_le_of_quarter_mul_pow hNpos hLpos
        (mul_pos hC₂ (div_pos hlogJ_pos (mul_pos hMpos hlogM))) hPlo_ge
      rw [hlog_b C₂ hC₂] at hle; dsimp [hi]; linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
    (hboth.mono fun _ h ↦ h.1) (hboth.mono fun _ h ↦ h.2)

/-- Theorem `thm:main_exponent` (`main.tex:308-348`) for general outer codes:
for `1 < α`, `0 < c`, `0 < cN` with `cN * M ≤ N M` eventually, `log (Q M) / log M → α`,
`exp (M ^ (2 - α + c)) ≤ J M` eventually, `log (J M) / log M → ∞`, and
`log (J M) / (M * log M) → 0`, the normalized exponent relative to
`N M * log (M * log M / log (J M))` converges to `1`. -/
theorem tendsto_lowRate_noiseless_large_J {α c cN : ℝ} {Q J N : ℕ → ℕ}
    (hα : 1 < α) (hc : 0 < c) (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M) / Real.log M) atTop (𝓝 α))
    (hJ_lo : ∀ᶠ M : ℕ in atTop, Real.exp ((M : ℝ) ^ (2 - α + c)) ≤ J M)
    (hJ_hi : Tendsto (fun M : ℕ ↦ Real.log (J M) / Real.log M) atTop atTop)
    (hJ_sub : Tendsto (fun M : ℕ ↦ Real.log (J M) / ((M : ℝ) * Real.log M)) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ ↦
      if hM : 0 < M then
        Real.log (1 / optNoiselessErrProb (Q M) M (J M) (N M) hM) /
          ((N M : ℝ) * Real.log ((M : ℝ) * Real.log M / Real.log (J M)))
      else 0) atTop (𝓝 1) := by
  refine tendsto_lowRate_squeeze_large_J hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub
    (fun M hM ↦ optNoiselessErrProb (Q M) M (J M) (N M) hM) ?_ ?_
  · filter_upwards [eventually_nat_le_of_tendsto_log_div hα hQ,
      eventually_pos_J_of_log_div_atTop hJ_hi] with M hMQ ⟨hJ4, _⟩ hM
    exact (noiseless_nonAsymp_bounds hMQ hM hJ4).1
  · filter_upwards [eventually_nat_le_of_tendsto_log_div hα hQ,
      eventually_pos_J_of_log_div_atTop hJ_hi] with M hMQ ⟨hJ4, _⟩ hM
    have hnb := noiseless_nonAsymp_bounds (N := N M) hMQ hM hJ4; exact hnb.2.1.trans hnb.2.2

/-- Multiset-free companion to Theorem `thm:main_exponent` (`main.tex:308-348`). -/
theorem tendsto_lowRate_noiselessNoMultiset_large_J {α c cN : ℝ} {Q J N : ℕ → ℕ}
    (hα : 1 < α) (hc : 0 < c) (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M) / Real.log M) atTop (𝓝 α))
    (hJ_lo : ∀ᶠ M : ℕ in atTop, Real.exp ((M : ℝ) ^ (2 - α + c)) ≤ J M)
    (hJ_hi : Tendsto (fun M : ℕ ↦ Real.log (J M) / Real.log M) atTop atTop)
    (hJ_sub : Tendsto (fun M : ℕ ↦ Real.log (J M) / ((M : ℝ) * Real.log M)) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ ↦
      if hM : 0 < M then
        Real.log (1 / optNoiselessErrProbNoMultiset (Q M) M (J M) (N M) hM) /
          ((N M : ℝ) * Real.log ((M : ℝ) * Real.log M / Real.log (J M)))
      else 0) atTop (𝓝 1) := by
  refine tendsto_lowRate_squeeze_large_J hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub
    (fun M hM ↦ optNoiselessErrProbNoMultiset (Q M) M (J M) (N M) hM) ?_ ?_
  · filter_upwards [eventually_nat_le_of_tendsto_log_div hα hQ,
      eventually_pos_J_of_log_div_atTop hJ_hi] with M hMQ ⟨hJ4, _⟩ hM
    have hnb := noiseless_nonAsymp_bounds (N := N M) hMQ hM hJ4; exact hnb.1.trans hnb.2.1
  · filter_upwards [eventually_nat_le_of_tendsto_log_div hα hQ,
      eventually_pos_J_of_log_div_atTop hJ_hi] with M hMQ ⟨hJ4, _⟩ hM
    exact (noiseless_nonAsymp_bounds (N := N M) hMQ hM hJ4).2.2

private lemma exp_rpow_scaling_hypotheses {α s : ℝ} (hs_lo : max 0 (2 - α) < s) (hs_hi : s < 1) :
    let J : ℕ → ℕ := fun M ↦ ⌊Real.exp ((M : ℝ) ^ s)⌋₊
    let c : ℝ := (s - (2 - α)) / 2
    0 < c ∧
      (∀ᶠ M : ℕ in atTop, Real.exp ((M : ℝ) ^ (2 - α + c)) ≤ (J M : ℝ)) ∧
      Tendsto (fun M : ℕ ↦ Real.log (J M) / Real.log M) atTop atTop ∧
      Tendsto (fun M : ℕ ↦ Real.log (J M) / ((M : ℝ) * Real.log M)) atTop (𝓝 0) ∧
      Tendsto (fun M : ℕ ↦
        Real.log ((M : ℝ) * Real.log M / Real.log (J M)) / Real.log M) atTop (𝓝 (1 - s)) := by
  intro J c
  have hs_pos : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs_lo
  have hs_gt : 2 - α < s := lt_of_le_of_lt (le_max_right _ _) hs_lo
  have hc : 0 < c := by dsimp [c]; linarith
  have hMs_atTop := tendsto_rpow_nat_atTop hs_pos
  have hexp_atTop := tendsto_exp_rpow_nat_atTop hs_pos
  have hJ_half : ∀ᶠ M : ℕ in atTop, (1 / 2 : ℝ) * Real.exp ((M : ℝ) ^ s) ≤ (J M : ℝ) := by
    filter_upwards [hexp_atTop.eventually_ge_atTop 2] with M _
    dsimp [J]; linarith [Nat.sub_one_lt_floor (Real.exp ((M : ℝ) ^ s))]
  have hlogJ_half : ∀ᶠ M : ℕ in atTop, (1 / 2 : ℝ) * (M : ℝ) ^ s ≤ Real.log (J M) := by
    filter_upwards [hJ_half, hMs_atTop.eventually_ge_atTop (2 * Real.log 2)] with M hJ hMs
    have hlog := Real.log_le_log (by positivity) hJ
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv]
      at hlog
    linarith
  have hlogJ_le : ∀ᶠ M : ℕ in atTop, Real.log (J M) ≤ (M : ℝ) ^ s := by
    filter_upwards [hexp_atTop.eventually_ge_atTop 2] with M hM
    have hJ1 : (1 : ℝ) ≤ (J M : ℝ) := by
      dsimp [J]; linarith [Nat.sub_one_lt_floor (Real.exp ((M : ℝ) ^ s))]
    exact (Real.log_le_log (by positivity) (Nat.floor_le (Real.exp_pos _).le)).trans_eq
      (Real.log_exp _)
  have hJ_lo : ∀ᶠ M : ℕ in atTop, Real.exp ((M : ℝ) ^ (2 - α + c)) ≤ (J M : ℝ) := by
    have hpow_neg : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (-(s - (2 - α + c)))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by dsimp [c]; linarith)).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1, hJ_half,
      hMs_atTop.eventually_ge_atTop (2 * Real.log 2),
      hpow_neg.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with M hM1 hJ hMs hratio
    have hpow_le : (M : ℝ) ^ (2 - α + c) ≤ (1 / 2 : ℝ) * (M : ℝ) ^ s := by
      calc (M : ℝ) ^ (2 - α + c)
          = (M : ℝ) ^ (-(s - (2 - α + c))) * (M : ℝ) ^ s := by
            rw [← Real.rpow_add (by positivity), show -(s - (2 - α + c)) + s = 2 - α + c by ring]
        _ ≤ (1 / 2 : ℝ) * (M : ℝ) ^ s := mul_le_mul_of_nonneg_right hratio (by positivity)
    have hexp := Real.exp_le_exp.mpr
      (by linarith : Real.log 2 + (M : ℝ) ^ (2 - α + c) ≤ (M : ℝ) ^ s)
    rw [Real.exp_add, Real.exp_log (by norm_num)] at hexp; linarith
  have hJ_hi : Tendsto (fun M : ℕ ↦ Real.log (J M) / Real.log M) atTop atTop := by
    have hr : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ) / (M : ℝ) ^ s) atTop (𝓝 0) :=
      ((isLittleO_log_rpow_atTop hs_pos).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun M : ℕ ↦ (Real.log (M : ℝ) / (M : ℝ) ^ s)⁻¹) atTop atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hr, ?_⟩)
      filter_upwards [eventually_ge_atTop 2] with M hM2
      exact div_pos (Real.log_pos (by exact_mod_cast hM2)) (by positivity)
    refine tendsto_atTop_mono' atTop ?_ ((hinv.congr'
      (Eventually.of_forall fun M ↦ inv_div _ _)).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [eventually_ge_atTop 2, hlogJ_half] with M hM2 hlogJ
    have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
    exact (div_le_div_of_nonneg_right hlogJ hlogM.le).trans_eq' (by ring)
  have hJ_sub : Tendsto (fun M : ℕ ↦ Real.log (J M) / ((M : ℝ) * Real.log M)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (s - 1)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - s)).comp tendsto_natCast_atTop_atTop).congr'
        (Eventually.of_forall fun M ↦ by simp [Function.comp, neg_sub])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [div_eq_mul_inv] using
        hpow.mul (tendsto_inv_atTop_zero.comp tendsto_log_nat_atTop)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2, hlogJ_half] with M hM2 hlogJ
      have := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
      exact div_nonneg (by linarith [(by positivity : 0 ≤ (1 / 2 : ℝ) * (M : ℝ) ^ s)])
        (by positivity)
    · filter_upwards [eventually_ge_atTop 2, hlogJ_le] with M hM2 hlogJ
      have hMpos : (0 : ℝ) < M := by positivity
      have := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
      exact (div_le_div_of_nonneg_right hlogJ (by positivity)).trans_eq
        (by rw [Real.rpow_sub hMpos, Real.rpow_one]; ring)
  have hloglogJ : Tendsto (fun M : ℕ ↦ Real.log (Real.log (J M)) / Real.log M) atTop (𝓝 s) := by
    have hlo : Tendsto (fun M : ℕ ↦ s - Real.log 2 / Real.log M) atTop (𝓝 s) := by
      simpa using (tendsto_const_nhds (x := s)).sub (tendsto_const_div_log (Real.log 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2, hlogJ_half] with M hM2 hhalf
      have hMpos : (0 : ℝ) < M := by positivity
      have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
      have hlog := Real.log_le_log (by positivity) hhalf
      rw [Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv,
        Real.log_rpow hMpos] at hlog
      refine le_trans (le_of_eq (by field_simp [hlogM.ne']; ring))
        (div_le_div_of_nonneg_right hlog hlogM.le)
    · filter_upwards [eventually_ge_atTop 2, hlogJ_half, hlogJ_le] with M hM2 _ hle
      have hMpos : (0 : ℝ) < M := by positivity
      have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
      have hlogJ_pos : 0 < Real.log (J M) :=
        by linarith [(by positivity : 0 < (1 / 2 : ℝ) * (M : ℝ) ^ s)]
      exact (div_le_iff₀ hlogM).mpr
        ((Real.log_le_log hlogJ_pos hle).trans_eq (Real.log_rpow hMpos s))
  have hscale_lim : Tendsto (fun M : ℕ ↦
      Real.log ((M : ℝ) * Real.log M / Real.log (J M)) / Real.log M) atTop (𝓝 (1 - s)) := by
    have hlim : Tendsto (fun M : ℕ ↦
        1 + Real.log (Real.log (M : ℝ)) / Real.log M -
          Real.log (Real.log (J M)) / Real.log M) atTop (𝓝 (1 - s)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_log_log_div_log).sub hloglogJ
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hlogJ_half] with M hM2 _
    have hMpos : (0 : ℝ) < M := by positivity
    have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
    have hlogJ_pos : 0 < Real.log (J M) :=
      by linarith [(by positivity : 0 < (1 / 2 : ℝ) * (M : ℝ) ^ s)]
    rw [Real.log_div (by positivity) hlogJ_pos.ne', Real.log_mul hMpos.ne' hlogM.ne']
    field_simp [hlogM.ne']
  exact ⟨hc, hJ_lo, hJ_hi, hJ_sub, hscale_lim⟩

private lemma tendsto_exp_rpow_of_large_J {s cN : ℝ} {N : ℕ → ℕ}
    (hs_hi : s < 1) (hcN : 0 < cN) (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M)
    (P : (M : ℕ) → 0 < M → ℝ)
    (hmain : Tendsto (fun M : ℕ ↦
      if hM : 0 < M then
        Real.log (1 / P M hM) /
          ((N M : ℝ) * Real.log ((M : ℝ) * Real.log M / Real.log ⌊Real.exp ((M : ℝ) ^ s)⌋₊))
      else 0) atTop (𝓝 1))
    (hscale : Tendsto (fun M : ℕ ↦
      Real.log ((M : ℝ) * Real.log M / Real.log ⌊Real.exp ((M : ℝ) ^ s)⌋₊) / Real.log M)
      atTop (𝓝 (1 - s))) :
    Tendsto (fun M : ℕ ↦
      if hM : 0 < M then Real.log (1 / P M hM) / ((N M : ℝ) * Real.log M) else 0)
      atTop (𝓝 (1 - s)) := by
  have hmul := hmain.mul hscale; rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hN,
    hscale.eventually (Ioi_mem_nhds (by linarith : (1 - s) / 2 < 1 - s))] with M hM2 hNM hsc
  have hM : 0 < M := by omega
  have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
  have hL_pos :
      0 < Real.log ((M : ℝ) * Real.log M / Real.log (⌊Real.exp ((M : ℝ) ^ s)⌋₊ : ℝ)) :=
    (div_pos_iff_of_pos_right hlogM).mp (lt_trans (by linarith) hsc)
  have hNpos : (0 : ℝ) < N M := lt_of_lt_of_le (mul_pos hcN (by positivity)) hNM
  rw [dite_eq_left hM, dite_eq_left hM]
  field_simp [hNpos.ne', hlogM.ne', hL_pos.ne']

/-- Corollary `cor:exp_m_s` (`main.tex:350-359`) for general outer codes:
when `1 < α`, `max 0 (2 - α) < s < 1`, `N = Ω(M)`, `Q M = ⌊M ^ α⌋₊`, and
`J M = ⌊exp (M ^ s)⌋₊`, the normalized exponent relative to `N M * log M` converges to `1 - s`. -/
theorem tendsto_lowRate_noiseless_exp_rpow {α s cN : ℝ} {N : ℕ → ℕ}
    (hα : 1 < α) (hs_lo : max 0 (2 - α) < s) (hs_hi : s < 1) (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M) :
    Tendsto (fun M : ℕ ↦
      if hM : 0 < M then
        Real.log (1 / optNoiselessErrProb ⌊(M : ℝ) ^ α⌋₊ M
            ⌊Real.exp ((M : ℝ) ^ s)⌋₊ (N M) hM) /
          ((N M : ℝ) * Real.log M)
      else 0) atTop (𝓝 (1 - s)) := by
  obtain ⟨hc, hJ_lo, hJ_hi, hJ_sub, hscale⟩ := exp_rpow_scaling_hypotheses hs_lo hs_hi
  exact tendsto_exp_rpow_of_large_J hs_hi hcN hN _
    (tendsto_lowRate_noiseless_large_J hα hc hcN hN
      (tendsto_log_floor_rpow_div (by linarith)) hJ_lo hJ_hi hJ_sub) hscale

/-- Multiset-free companion to Corollary `cor:exp_m_s` (`main.tex:350-359`). -/
theorem tendsto_lowRate_noiselessNoMultiset_exp_rpow {α s cN : ℝ} {N : ℕ → ℕ}
    (hα : 1 < α) (hs_lo : max 0 (2 - α) < s) (hs_hi : s < 1) (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M) :
    Tendsto (fun M : ℕ ↦
      if hM : 0 < M then
        Real.log (1 / optNoiselessErrProbNoMultiset ⌊(M : ℝ) ^ α⌋₊ M
            ⌊Real.exp ((M : ℝ) ^ s)⌋₊ (N M) hM) /
          ((N M : ℝ) * Real.log M)
      else 0) atTop (𝓝 (1 - s)) := by
  obtain ⟨hc, hJ_lo, hJ_hi, hJ_sub, hscale⟩ := exp_rpow_scaling_hypotheses hs_lo hs_hi
  exact tendsto_exp_rpow_of_large_J hs_hi hcN hN _
    (tendsto_lowRate_noiselessNoMultiset_large_J hα hc hcN hN
      (tendsto_log_floor_rpow_div (by linarith)) hJ_lo hJ_hi hJ_sub) hscale

end LargeJ

/-! ### 4. Small-`J` Regime Without Multisets (`cor:no_multi`) -/

section SmallJNoMultiset

/-- Corollary `cor:no_multi` (`main.tex:409-435`): when multisets are disallowed, `α ∈ (1, 2)`,
`N = Ω(M)`, `log (Q M) / log M → α`, and `2 * M ^ α < J M ≤ exp (M ^ (2 - α))` eventually,
the normalized exponent relative to `N M * log M` converges to `α - 1`. -/
theorem tendsto_lowRate_noiseless_no_multiset {α cN : ℝ} {Q J N : ℕ → ℕ}
    (hα : α ∈ Set.Ioo (1 : ℝ) 2) (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M) / Real.log M) atTop (𝓝 α))
    (hJ_lo : ∀ᶠ M : ℕ in atTop, 2 * (M : ℝ) ^ α < J M)
    (hJ_hi : ∀ᶠ M : ℕ in atTop, (J M : ℝ) ≤ Real.exp ((M : ℝ) ^ (2 - α))) :
    Tendsto (fun M : ℕ ↦
      if hM : 0 < M then
        Real.log (1 / optNoiselessErrProbNoMultiset (Q M) M (J M) (N M) hM) /
          ((N M : ℝ) * Real.log M)
      else 0) atTop (𝓝 (α - 1)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := min (ε / 4) (min ((α - 1) / 4) ((2 - α) / 4))
  have hη : 0 < η := lt_min (by linarith) (lt_min (by linarith [hα.1]) (by linarith [hα.2]))
  have hη_le_ε : η ≤ ε / 4 := min_le_left _ _
  have hη_le_1 : η ≤ (α - 1) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_2 : η ≤ (2 - α) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hα_pos : 0 < α := by linarith [hα.1]
  have hev : ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      dist (Real.log (1 / optNoiselessErrProbNoMultiset (Q M) M (J M) (N M) hM) /
        ((N M : ℝ) * Real.log M)) (α - 1) < ε := by
    filter_upwards [eventually_ge_atTop 2, hN,
      eventually_rpow_le_of_tendsto_log_div hα_pos (by linarith : α - η < α) hQ,
      eventually_le_rpow_of_tendsto_log_div (by linarith : α < α + η) hQ,
      eventually_nat_le_of_tendsto_log_div hα.1 hQ, hJ_lo, hJ_hi,
      (tendsto_rpow_nat_atTop hα_pos).eventually_ge_atTop 4,
      (tendsto_rpow_nat_atTop (by linarith : 0 < 2 - α - η)).eventually_ge_atTop 4,
      (tendsto_rpow_nat_atTop (by linarith : 0 < 2 * η)).eventually_ge_atTop 1,
      (tendsto_log_nat_atTop.const_mul_atTop hη).eventually_ge_atTop 1,
      (tendsto_const_div_log (Real.log 2)).eventually (Iio_mem_nhds (by linarith : 0 < ε / 4)),
      (tendsto_const_div_log (Real.log (Real.exp 1 + 1))).eventually
        (Iio_mem_nhds (by linarith : 0 < ε / 4)),
      (tendsto_const_div_N_log hcN hN (Real.log 4)).eventually
        (Iio_mem_nhds (by linarith : 0 < ε / 4)),
      (tendsto_mul_log2_div_N_log hcN hN).eventually (Iio_mem_nhds (by linarith : 0 < ε / 4))]
      with M hM2 hNM hQlo hQhi hMQ hJlo hJhi hM4 hMs4 hMe1 hlogM1
        hlog2s hlogeps hlog4s hMlog2s hM
    have hMpos : (0 : ℝ) < M := by positivity
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    have hNpos : (0 : ℝ) < N M := lt_of_lt_of_le (mul_pos hcN hMpos) hNM
    have hJ4 : 4 ≤ J M := by exact_mod_cast (by linarith : (4 : ℝ) ≤ J M)
    have hQpos : (0 : ℝ) < Q M := lt_of_lt_of_le hMpos (by exact_mod_cast hMQ)
    have hK3_lb : (1 / 2 : ℝ) * (M : ℝ) ^ (2 - α - η) ≤ (separationK3 (Q M) M (J M) : ℝ) := by
      have hplot := separationK3_ge_plotkin_nat (by omega : 1 ≤ Q M) hMQ hJ4
      have hJ'sub : (0 : ℝ) < ((J M / 2 : ℕ) : ℝ) - 1 := by
        have : (2 : ℝ) ≤ ((J M / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ J M / 2)
        linarith
      have hM2_Q : (M : ℝ) ^ (2 - α - η) ≤ (M : ℝ) ^ 2 / Q M := by
        rw [le_div_iff₀ hQpos]
        exact (mul_le_mul_of_nonneg_left hQhi (by positivity)).trans_eq
          (by rw [← Real.rpow_add hMpos, show (2 - α - η) + (α + η) = 2 by ring, Real.rpow_two])
      have hterm1 : (M : ℝ) ^ (2 - α - η) ≤
          ((M : ℝ) ^ 2 * (J M / 2 : ℕ)) / ((Q M : ℝ) * (((J M / 2 : ℕ) : ℝ) - 1)) := by
        have hJ'ratio : (1 : ℝ) ≤ ((J M / 2 : ℕ) : ℝ) / (((J M / 2 : ℕ) : ℝ) - 1) :=
          (one_le_div hJ'sub).mpr (by linarith)
        have h := mul_le_mul hM2_Q hJ'ratio zero_le_one (by positivity)
        rw [mul_one, div_mul_div_comm] at h; exact h
      have hJ'lb : (1 / 2 : ℝ) * (M : ℝ) ^ α ≤ ((J M / 2 : ℕ) : ℝ) - 1 := by
        have : (J M : ℝ) ≤ 2 * ((J M / 2 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : J M ≤ 2 * (J M / 2) + 1)
        linarith
      have hterm2 : (M : ℝ) / (((J M / 2 : ℕ) : ℝ) - 1) ≤ 2 := by
        have h1 := (Real.rpow_one (M : ℝ)).symm.le.trans
          (Real.rpow_le_rpow_of_exponent_le hM1 hα.1.le)
        refine (div_le_div_of_nonneg_left hMpos.le (by positivity) hJ'lb).trans ?_
        exact (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq
          (by field_simp [(by positivity : (M : ℝ) ^ α ≠ 0)])
      linarith
    have hlb : (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (M : ℝ) ^ (1 - α - η)) ^ (N M) ≤
        optNoiselessErrProbNoMultiset (Q M) M (J M) (N M) hM := by
      have hdiv : (1 / 2 : ℝ) * (M : ℝ) ^ (1 - α - η) ≤
          (separationK3 (Q M) M (J M) : ℝ) / M :=
        (div_le_div_of_nonneg_right hK3_lb hMpos.le).trans_eq'
          (by
            rw [show 1 - α - η = (2 - α - η) - 1 by ring,
              Real.rpow_sub hMpos (2 - α - η) 1, Real.rpow_one]
            ring)
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv (N M))
        (by positivity)).trans
        (quarter_mul_separationK3_pow_le_optNoiselessErrProbNoMultiset hMQ hM hJ4)
    have hP_pos : 0 < optNoiselessErrProbNoMultiset (Q M) M (J M) (N M) hM :=
      lt_of_lt_of_le (by positivity) hlb
    have hhi_bound := log_inv_div_N_log_le_of_rpow_ge hM2 hNpos (by norm_num) hlb
    have hhalf_div : Real.log (1 / 2 : ℝ) / Real.log M = -(Real.log 2 / Real.log M) := by
      rw [one_div, Real.log_inv, neg_div]
    have hK1_le := separationK1_le_ceil_max (Q := Q M) (M := M) (J := J M)
      (by omega) (by linarith) hη hQlo
    have hmax1 : Real.log (J M) / (η * Real.log M) ≤
        Real.exp 1 * (M : ℝ) ^ (2 - α + 2 * η) := by
      have hlogJ_le : Real.log (J M) ≤ (M : ℝ) ^ (2 - α) :=
        (Real.log_le_log (by positivity) hJhi).trans_eq (Real.log_exp _)
      have h1 : Real.log (J M) / (η * Real.log M) ≤ (M : ℝ) ^ (2 - α) :=
        (div_le_iff₀ (by positivity)).mpr
          (hlogJ_le.trans (le_mul_of_one_le_right (by positivity) hlogM1))
      have h2 : (M : ℝ) ^ (2 - α) ≤ (M : ℝ) ^ (2 - α + 2 * η) := by
        rw [Real.rpow_add hMpos]; exact le_mul_of_one_le_right (by positivity) hMe1
      exact h1.trans
        (h2.trans (le_mul_of_one_le_left (by positivity) (Real.one_le_exp zero_le_one)))
    have hK1_ub : (separationK1 (Q M) M (J M) : ℝ) ≤
        (Real.exp 1 + 1) * (M : ℝ) ^ (2 - α + 2 * η) := by
      have hK1_real : (separationK1 (Q M) M (J M) : ℝ) ≤
          (⌈max (Real.log (J M) / (η * Real.log M))
            (Real.exp 1 * (M : ℝ) ^ (2 - (α - η) + η))⌉₊ : ℝ) := by exact_mod_cast hK1_le
      have hceil := hK1_real.trans (ceil_max_le_add_one (by positivity) hmax1
        (by rw [show 2 - (α - η) + η = 2 - α + 2 * η by ring]))
      have hone_le : (1 : ℝ) ≤ (M : ℝ) ^ (2 - α + 2 * η) :=
        Real.one_le_rpow hM1 (by linarith [hα.2])
      linarith
    have hPub : optNoiselessErrProbNoMultiset (Q M) M (J M) (N M) hM ≤
        (2 : ℝ) ^ M * ((Real.exp 1 + 1) * (M : ℝ) ^ (1 - α + 2 * η)) ^ (N M) := by
      have hdiv : (separationK1 (Q M) M (J M) : ℝ) / M ≤
          (Real.exp 1 + 1) * (M : ℝ) ^ (1 - α + 2 * η) :=
        (div_le_div_of_nonneg_right hK1_ub hMpos.le).trans_eq
          (by rw [show 1 - α + 2 * η = (2 - α + 2 * η) - 1 by ring, Real.rpow_sub hMpos,
            Real.rpow_one]; ring)
      exact (optNoiselessErrProbNoMultiset_le_choose_mul_div_pow (J := J M) (N := N M)
        hMQ hM (by omega)).trans (mul_le_mul (by exact_mod_cast Nat.choose_le_two_pow M _)
          (pow_le_pow_left₀ (by positivity) hdiv (N M)) (by positivity) (by positivity))
    have hlo_bound := log_inv_div_N_log_ge_of_rpow_le hM2 hNpos hP_pos (by positivity) hPub
    rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
  refine ⟨max M₀ 1, fun M hM ↦ ?_⟩
  have hM1 : 0 < M := lt_of_lt_of_le (by omega) ((le_max_right M₀ 1).trans hM)
  rw [dite_eq_left hM1]; exact hM₀ M ((le_max_left M₀ 1).trans hM) hM1

/-- Floor specialization of Corollary `cor:no_multi` (`main.tex:409-435`) at `Q M = ⌊M ^ α⌋₊`. -/
theorem tendsto_lowRate_noiseless_no_multiset_floor {α cN : ℝ} {J N : ℕ → ℕ}
    (hα : α ∈ Set.Ioo (1 : ℝ) 2) (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M)
    (hJ_lo : ∀ᶠ M : ℕ in atTop, 2 * (M : ℝ) ^ α < J M)
    (hJ_hi : ∀ᶠ M : ℕ in atTop, (J M : ℝ) ≤ Real.exp ((M : ℝ) ^ (2 - α))) :
    Tendsto (fun M : ℕ ↦
      if hM : 0 < M then
        Real.log (1 / optNoiselessErrProbNoMultiset ⌊(M : ℝ) ^ α⌋₊ M (J M) (N M) hM) /
          ((N M : ℝ) * Real.log M)
      else 0) atTop (𝓝 (α - 1)) :=
  tendsto_lowRate_noiseless_no_multiset hα hcN hN
    (tendsto_log_floor_rpow_div (by linarith [hα.1])) hJ_lo hJ_hi

end SmallJNoMultiset

/-! ### 5. Small-`J` Regime With Multisets (`thm:multi_allowed`) -/

section SmallJMultiset

private lemma injective_of_nodup_map_univ {α β : Type*} [Fintype α] {f : α → β}
    (h : (Finset.univ.val.map f).Nodup) : Function.Injective f := by
  classical
  intro i j hij; by_contra hne
  have hcons : f i ::ₘ (Finset.univ.val.erase i).map f = Finset.univ.val.map f := by
    rw [← Multiset.map_cons, Multiset.cons_erase (Finset.mem_univ i)]
  rw [← hcons, Multiset.nodup_cons] at h
  exact h.1 (hij ▸ Multiset.mem_map_of_mem f
    ((Multiset.mem_erase_of_ne (Ne.symm hne)).mpr (Finset.mem_univ j)))

/-- Code-repetition achievability bound (`main.tex:455-467`): given `1 ≤ M' ≤ M`, `M' ≤ Q`, and
`1 ≤ J`, repeating a multiset-free outer codebook of block size `M'` up to multiplicity
`M / M' + 1` (using exact remainder distribution to achieve exact size `M`) yields
`optNoiselessErrProb Q M J N hM ≤ (M'.choose K₁ : ℝ) * (K₁ * (M / M' + 1) / M) ^ N`, where
`K₁ := separationK1 Q M' J`. -/
theorem optNoiselessErrProb_le_choose_mul_div_pow_repeat {Q M M' J N : ℕ}
    (hM' : 1 ≤ M') (hM'M : M' ≤ M) (hM'Q : M' ≤ Q) (hJ : 1 ≤ J) :
    optNoiselessErrProb Q M J N (lt_of_lt_of_le hM' hM'M) ≤
      (M'.choose (separationK1 Q M' J) : ℝ) *
        ((separationK1 Q M' J : ℝ) * ((M / M' + 1 : ℕ) : ℝ) / M) ^ N := by
  have hM : 0 < M := lt_of_lt_of_le hM' hM'M
  obtain ⟨C', hC'_free, hC'_inter⟩ := exists_codebook_separationK1 hM'Q J
  let q : ℕ := M / M'
  let rem : ℕ := M % M'
  have hq1 : 1 ≤ q := Nat.div_pos hM'M hM'
  have hrem : rem < M' := Nat.mod_lt M hM'
  have hdiv_mod : q * M' + rem = M := by simpa [Nat.mul_comm] using Nat.div_add_mod M M'
  choose ℓ hℓ using fun m : Fin J ↦ exists_listing (C' m).1 (C' m).2
  have hℓ_inj : ∀ m : Fin J, Function.Injective (ℓ m) := fun m ↦
    injective_of_nodup_map_univ (hℓ m ▸ (isMultisetFree_iff _).mp hC'_free m)
  let tail : Fin J → Multiset (Fin Q) := fun m ↦
    Finset.univ.val.map fun k : Fin rem ↦ ℓ m ⟨k.1, k.2.trans hrem⟩
  have htail_nodup : ∀ m : Fin J, (tail m).Nodup := fun m ↦
    (Multiset.nodup_map_iff_of_injective (f := fun k : Fin rem ↦ ℓ m ⟨k.1, k.2.trans hrem⟩)
      fun k₁ k₂ hk ↦ Fin.ext (congrArg (Fin.val : Fin M' → ℕ) (hℓ_inj m hk))).mpr
      Finset.univ.nodup
  have htail_mem : ∀ m : Fin J, ∀ x ∈ tail m, x ∈ (C' m).1 := fun m x hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨k, _, rfl⟩
    rw [← hℓ m]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ (⟨k.1, k.2.trans hrem⟩ : Fin M'))
  let C : OuterCodebook Q M J := fun m ↦
    ⟨q • (C' m).1 + tail m, by
      rw [Multiset.card_add, Multiset.card_nsmul, (C' m).2]; simp [tail, hdiv_mod]⟩
  have htoFinset : ∀ m : Fin J, (C m).1.toFinset = (C' m).1.toFinset := fun m ↦ by
    ext x; simp only [C, Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_nsmul]
    exact ⟨fun h ↦ h.elim (fun ⟨_, hx⟩ ↦ hx) (htail_mem m x), fun hx ↦ Or.inl ⟨by omega, hx⟩⟩
  have hcard : ∀ m : Fin J, (C m).1.toFinset.card = M' := fun m ↦ by
    rw [htoFinset m]
    exact (Multiset.toFinset_card_of_nodup ((isMultisetFree_iff _).mp hC'_free m)).trans (C' m).2
  have hinter : ∀ i j : Fin J, i ≠ j →
      ((C i).1.toFinset ∩ (C j).1.toFinset).card ≤ separationK1 Q M' J := fun i j hij ↦ by
    rw [htoFinset i, htoFinset j,
      ← codewordInterCard_eq_toFinset_inter_card ((isMultisetFree_iff _).mp hC'_free i)]
    exact hC'_inter i j hij
  have hcount : ∀ m : Fin J, ∀ x : Fin Q, (C m).1.count x ≤ q + 1 := fun m x ↦ by
    have h1 := Multiset.nodup_iff_count_le_one.mp ((isMultisetFree_iff _).mp hC'_free m) x
    have h2 := Multiset.nodup_iff_count_le_one.mp (htail_nodup m) x
    change (q • (C' m).1 + tail m).count x ≤ q + 1
    rw [Multiset.count_add, Multiset.count_nsmul]; nlinarith
  rw [optNoiselessErrProb_def]
  exact (optErrProb_le_avgErrProb hM (noiselessChannel Q) C
    (detDecoder (uniqueSuperCodewordDecoder (N := N) hJ C))).trans
    (avgErrProb_uniqueSuperCodewordDecoder_le (N := N) hM hJ C hcard
      (separationK1_le_card hM'Q J) hinter hcount)

/-- Theorem `thm:multi_allowed` (`main.tex:441-635`): when multisets are allowed, `α ∈ (1, 2)`,
`s ∈ (0, 2 - α)`, `N = Ω(M)`, `(Q M : ℝ) ≤ M ^ α` eventually with `log (Q M) / log M → α`, and
`J M = ⌊exp (M ^ s)⌋₊`, the normalized exponent relative to `N M * log M` converges to
`(α - s) / 2`. -/
theorem tendsto_lowRate_noiseless_multi_allowed {α s cN : ℝ} {Q N : ℕ → ℕ}
    (hα : α ∈ Set.Ioo (1 : ℝ) 2) (hs : s ∈ Set.Ioo (0 : ℝ) (2 - α)) (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M)
    (hQ_le : ∀ᶠ M : ℕ in atTop, (Q M : ℝ) ≤ (M : ℝ) ^ α)
    (hQ_lim : Tendsto (fun M : ℕ ↦ Real.log (Q M) / Real.log M) atTop (𝓝 α)) :
    Tendsto (fun M : ℕ ↦
      if hM : 0 < M then
        Real.log (1 / optNoiselessErrProb (Q M) M ⌊Real.exp ((M : ℝ) ^ s)⌋₊ (N M) hM) /
          ((N M : ℝ) * Real.log M)
      else 0) atTop (𝓝 ((α - s) / 2)) := by
  let J : ℕ → ℕ := fun M ↦ ⌊Real.exp ((M : ℝ) ^ s)⌋₊
  have hQ_pos_ev : ∀ᶠ M : ℕ in atTop, 1 ≤ Q M := by
    filter_upwards [eventually_ge_atTop 1, eventually_nat_le_of_tendsto_log_div hα.1 hQ_lim]
      with M _ hMQ; omega
  have hK2_ev := eventually_log_separationK2_div_ge hα ⟨hs.1, hs.2.le⟩
    (hQ_pos_ev.and hQ_le) (Eventually.of_forall fun _ ↦ le_rfl)
  have hMs_atTop := tendsto_rpow_nat_atTop hs.1
  have hJ4_ev : ∀ᶠ M : ℕ in atTop, 4 ≤ J M := by
    filter_upwards [(tendsto_exp_rpow_nat_atTop hs.1).eventually_ge_atTop 5] with M hM
    exact Nat.le_floor (by norm_num; linarith)
  have hP_pos_ev : ∀ᶠ M : ℕ in atTop,
      ∀ hM : 0 < M, 0 < optNoiselessErrProb (Q M) M (J M) (N M) hM := by
    filter_upwards [hQ_pos_ev, hJ4_ev, hK2_ev] with M hQ1 hJ4 ⟨hK2_pos, _⟩ hM
    have hK2R : (0 : ℝ) < separationK2 (Q M) M (J M) := by exact_mod_cast hK2_pos
    exact lt_of_lt_of_le (by positivity)
      (quarter_mul_separationK2_pow_le_optNoiselessErrProb hQ1 hM hJ4)
  have hloglog_div :
      Tendsto (fun M : ℕ ↦ 2 * Real.log (Real.logb 2 M + 1) / Real.log M) atTop (𝓝 0) := by
    have hc0 : Tendsto (fun M : ℕ ↦
        2 * (Real.log (2 / Real.log 2) + Real.log (Real.log (M : ℝ))) / Real.log M)
        atTop (𝓝 0) := by
      have hmul := ((tendsto_const_div_log (Real.log (2 / Real.log 2))).add
        tendsto_log_log_div_log).const_mul 2
      rw [add_zero, mul_zero] at hmul; exact hmul.congr' (Eventually.of_forall fun M ↦ by ring)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc0 ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with M hM2
      have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
      have : 0 ≤ Real.logb 2 (M : ℝ) := div_nonneg hlogM.le (Real.log_pos (by norm_num)).le
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) hlogM.le
    · filter_upwards [eventually_ge_atTop 2] with M hM2
      have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
      have hlogb_ge1 : 1 ≤ Real.logb 2 (M : ℝ) := (one_le_div (Real.log_pos (by norm_num))).mpr
        (Real.log_le_log (by positivity) (by exact_mod_cast hM2))
      rw [Real.logb] at hlogb_ge1 ⊢
      have hle_prod :
          Real.log (M : ℝ) / Real.log 2 + 1 ≤ (2 / Real.log 2) * Real.log (M : ℝ) := by
        linarith [show (2 / Real.log 2) * Real.log (M : ℝ) =
          Real.log (M : ℝ) / Real.log 2 + Real.log (M : ℝ) / Real.log 2 by ring]
      have hlog_le := Real.log_le_log (by positivity) hle_prod
      rw [Real.log_mul (by positivity) hlogM.ne'] at hlog_le
      exact div_le_div_of_nonneg_right (by linarith) hlogM.le
  rw [Metric.tendsto_atTop]
  intro ε hε
  let t_lo : ℝ := max s (α / 2)
  have ht_lo_lt : t_lo < (s + α) / 2 := max_lt (by linarith [hα.1, hs.2]) (by linarith [hs.1])
  let gap : ℝ := min ((s + α) / 2 - t_lo) (ε / 2)
  have hgap : 0 < gap := lt_min (by linarith) (by linarith)
  let t : ℝ := (s + α) / 2 - gap / 2
  have ht_gt : t_lo < t := by dsimp [t, gap]; linarith [min_le_left ((s + α) / 2 - t_lo) (ε / 2)]
  have ht_lt : t < (s + α) / 2 := by dsimp [t]; linarith
  have ht_s : s < t := lt_of_le_of_lt (le_max_left _ _) ht_gt
  have ht_one : t < 1 := by linarith [hs.2, ht_lt]
  have ht_pos : 0 < t := lt_trans hs.1 ht_s
  have ht_gap : (α - s) / 2 - (t - s) < ε / 2 := by
    dsimp [t, gap]; linarith [min_le_right ((s + α) / 2 - t_lo) (ε / 2)]
  let δ : ℝ := min ((α - 1) / 2) ((s + α - 2 * t) / 4)
  let c' : ℝ := (s + α - 2 * t) / 4
  have hδ : 0 < δ := lt_min (by linarith [hα.1]) (by linarith)
  have hc' : 0 < c' := by dsimp [c']; linarith
  let α' : ℝ := (α - δ) / t
  have hα'1 : 1 ≤ α' := (one_le_div ht_pos).mpr (by
    have : δ ≤ (α - 1) / 2 := min_le_left _ _; linarith [hα.1, ht_one])
  have hrem_exp : 0 < 2 - α' + c' := by
    have : α' < 2 := (div_lt_iff₀ ht_pos).mpr
      (by have : α / 2 < t := lt_of_le_of_lt (le_max_right _ _) ht_gt; linarith)
    linarith
  have htot_exp : 2 * t - α + δ + c' * t < s := by
    have h1 : δ ≤ (s + α - 2 * t) / 4 := min_le_right _ _
    have h2 : c' * t ≤ c' := mul_le_of_le_one_right hc'.le ht_one.le
    dsimp [c'] at h1 h2 ⊢; linarith
  let M' : ℕ → ℕ := fun M ↦ ⌊(M : ℝ) ^ t⌋₊
  have hMt_atTop := tendsto_rpow_nat_atTop ht_pos
  have hM'_ge : ∀ᶠ M : ℕ in atTop, (1 / 2 : ℝ) * (M : ℝ) ^ t ≤ (M' M : ℝ) := by
    filter_upwards [hMt_atTop.eventually_ge_atTop 2] with M _
    dsimp [M']; linarith [Nat.sub_one_lt_floor ((M : ℝ) ^ t)]
  have hexp_dom : ∀ᶠ M : ℕ in atTop,
      Real.exp 1 * (M : ℝ) ^ (2 * t - α + δ + c' * t) ≤ (M : ℝ) ^ s := by
    have hpow0 := (tendsto_rpow_nat_atTop
      (by linarith : 0 < s - (2 * t - α + δ + c' * t))).eventually_ge_atTop (Real.exp 1)
    filter_upwards [eventually_ge_atTop 1, hpow0] with M _ hpow
    exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans_eq
      (by rw [← Real.rpow_add (by positivity), sub_add_cancel])
  have hlogM'_atTop : Tendsto (fun M : ℕ ↦ Real.log (M' M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_mono' atTop hM'_ge (hMt_atTop.const_mul_atTop (by norm_num)))
  have hev : ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      dist (Real.log (1 / optNoiselessErrProb (Q M) M (J M) (N M) hM) /
        ((N M : ℝ) * Real.log M)) ((α - s) / 2) < ε := by
    filter_upwards [eventually_ge_atTop 2, hN, hQ_pos_ev, hJ4_ev, hK2_ev, hP_pos_ev,
      eventually_rpow_le_of_tendsto_log_div (by linarith [hα.1])
        (by linarith : α - δ < α) hQ_lim,
      hM'_ge, hMt_atTop.eventually_ge_atTop 2, hMs_atTop.eventually_ge_atTop 1, hexp_dom,
      (hlogM'_atTop.const_mul_atTop hc').eventually_ge_atTop 1,
      (tendsto_const_div_N_log hcN hN (Real.log 4)).eventually
        (Iio_mem_nhds (by linarith : 0 < ε / 3)),
      (tendsto_const_div_log (Real.log 2)).eventually (Iio_mem_nhds (by linarith : 0 < ε / 3)),
      hloglog_div.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3)),
      (tendsto_mul_log2_div_N_log hcN hN).eventually (Iio_mem_nhds (by linarith : 0 < ε / 4)),
      (tendsto_const_div_log (Real.log 8)).eventually (Iio_mem_nhds (by linarith : 0 < ε / 4))]
      with M hM2 hNM hQ1 hJ4 ⟨hK2_pos, hK2_log⟩ hPpos hQlb hM'ge hMt2_M hMs1_M hexp hlogM'1
        hl4 hl2 hll hMlog2s hlog8s hM
    have hMpos : (0 : ℝ) < M := by positivity
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    have hlogM := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
    have hNpos : (0 : ℝ) < N M := lt_of_lt_of_le (mul_pos hcN hMpos) hNM
    have hK2R : (0 : ℝ) < separationK2 (Q M) M (J M) := by exact_mod_cast hK2_pos
    have hconv : Real.log (1 / optNoiselessErrProb (Q M) M (J M) (N M) hM) /
        ((N M : ℝ) * Real.log M) < (α - s) / 2 + ε := by
      have hle := div_N_mul_le_of_quarter_mul_pow hNpos hlogM
        (by positivity : 0 < (separationK2 (Q M) M (J M) : ℝ) / M)
        (quarter_mul_separationK2_pow_le_optNoiselessErrProb (N := N M) hQ1 hM hJ4)
      have hrew : ((α - s) / 2 * Real.log M + Real.log 2 +
            2 * Real.log (Real.logb 2 M + 1)) / Real.log M =
          (α - s) / 2 + Real.log 2 / Real.log M +
            2 * Real.log (Real.logb 2 M + 1) / Real.log M := by
        field_simp [hlogM.ne']
      have hdiv := (div_le_div_of_nonneg_right
        (by linarith : -Real.log ((separationK2 (Q M) M (J M) : ℝ) / M) ≤
          (α - s) / 2 * Real.log M + Real.log 2 + 2 * Real.log (Real.logb 2 M + 1))
        hlogM.le).trans_eq hrew
      linarith
    have hM'_pos : 1 ≤ M' M :=
      Nat.le_floor (by simpa using (by linarith : (1 : ℝ) ≤ (M : ℝ) ^ t))
    have hM'_le_real : (M' M : ℝ) ≤ (M : ℝ) ^ t := Nat.floor_le (by positivity)
    have hM'M : M' M ≤ M := by
      exact_mod_cast hM'_le_real.trans
        ((Real.rpow_le_rpow_of_exponent_le hM1 ht_one.le).trans_eq (Real.rpow_one _))
    have hM'Q : M' M ≤ Q M := by
      exact_mod_cast hM'_le_real.trans ((Real.rpow_le_rpow_of_exponent_le hM1 (by
        have : δ ≤ (α - 1) / 2 := min_le_left _ _; linarith [hα.1, ht_one])).trans hQlb)
    have hQM'_rpow : (M' M : ℝ) ^ α' ≤ (Q M : ℝ) := by
      calc (M' M : ℝ) ^ α' ≤ ((M : ℝ) ^ t) ^ α' :=
            Real.rpow_le_rpow (by positivity) hM'_le_real (by linarith)
        _ = (M : ℝ) ^ (α - δ) := by
            rw [← Real.rpow_mul hMpos.le]; congr 1; dsimp [α']; field_simp [ht_pos.ne']
        _ ≤ (Q M : ℝ) := hQlb
    have hK1_le := separationK1_le_ceil_max (Q := Q M) (M := M' M) (J := J M)
      hM'_pos hα'1 hc' hQM'_rpow
    have hlogJ_le : Real.log (J M) ≤ (M : ℝ) ^ s :=
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < J M))
        (Nat.floor_le (Real.exp_pos _).le)).trans_eq (Real.log_exp _)
    have hterm1 : Real.log (J M) / (c' * Real.log (M' M)) ≤ (M : ℝ) ^ s :=
      (div_le_iff₀ (by positivity)).mpr
        (hlogJ_le.trans (le_mul_of_one_le_right (by positivity) hlogM'1))
    have hterm2 : Real.exp 1 * (M' M : ℝ) ^ (2 - α' + c') ≤ (M : ℝ) ^ s := by
      calc Real.exp 1 * (M' M : ℝ) ^ (2 - α' + c')
          ≤ Real.exp 1 * ((M : ℝ) ^ t) ^ (2 - α' + c') :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hM'_le_real hrem_exp.le) (Real.exp_pos 1).le
        _ = Real.exp 1 * (M : ℝ) ^ (2 * t - α + δ + c' * t) := by
            rw [← Real.rpow_mul hMpos.le]; congr 2; dsimp [α']; field_simp [ht_pos.ne']; ring
        _ ≤ (M : ℝ) ^ s := hexp
    have hK1_ub : (separationK1 (Q M) (M' M) (J M) : ℝ) ≤ 2 * (M : ℝ) ^ s := by
      have hK1_real : (separationK1 (Q M) (M' M) (J M) : ℝ) ≤
          (⌈max (Real.log (J M) / (c' * Real.log (M' M)))
            (Real.exp 1 * (M' M : ℝ) ^ (2 - α' + c'))⌉₊ : ℝ) := by exact_mod_cast hK1_le
      linarith [hK1_real.trans (ceil_max_le_add_one (by positivity) hterm1 hterm2)]
    have hch : ((M' M).choose (separationK1 (Q M) (M' M) (J M)) : ℝ) ≤ (2 : ℝ) ^ M := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hM'M)
    let q : ℕ := M / (M' M)
    have hq_real : (q + 1 : ℝ) / q ≤ 2 := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast Nat.div_pos hM'M hM'_pos
      rw [div_le_iff₀ (by positivity)]; linarith
    have hbase : (separationK1 (Q M) (M' M) (J M) : ℝ) * ((q + 1 : ℕ) : ℝ) / M ≤
        8 * (M : ℝ) ^ (s - t) := by
      have hM'pos : (0 : ℝ) < M' M := by positivity
      have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.div_pos hM'M hM'_pos
      have hq_mul : (q : ℝ) * (M' M : ℝ) ≤ M := by exact_mod_cast Nat.div_mul_le_self M (M' M)
      calc (separationK1 (Q M) (M' M) (J M) : ℝ) * ((q + 1 : ℕ) : ℝ) / M
          ≤ (2 * (M : ℝ) ^ s) * ((q : ℝ) + 1) / ((q : ℝ) * (M' M : ℝ)) := by
            push_cast
            exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hK1_ub (by positivity))
              (mul_pos hqpos hM'pos) hq_mul
        _ = (2 * ((M : ℝ) ^ s / (M' M : ℝ))) * (((q : ℝ) + 1) / q) := by ring
        _ ≤ (2 * ((M : ℝ) ^ s / ((1 / 2 : ℝ) * (M : ℝ) ^ t))) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hM'ge) (by norm_num))
              hq_real (by positivity) (by positivity)
        _ = 8 * (M : ℝ) ^ (s - t) := by rw [Real.rpow_sub hMpos s t]; ring
    have hPub : optNoiselessErrProb (Q M) M (J M) (N M) hM ≤
        (2 : ℝ) ^ M * (8 * (M : ℝ) ^ (s - t)) ^ (N M) :=
      (optNoiselessErrProb_le_choose_mul_div_pow_repeat (N := N M)
        hM'_pos hM'M hM'Q (by omega : 1 ≤ J M)).trans
        (mul_le_mul hch (pow_le_pow_left₀ (by positivity) hbase (N M))
          (by positivity) (by positivity))
    have hach := log_inv_div_N_log_ge_of_rpow_le hM2 hNpos (hPpos hM) (by norm_num) hPub
    rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
  refine ⟨max M₀ 1, fun M hM ↦ ?_⟩
  have hM1 : 0 < M := lt_of_lt_of_le (by omega) ((le_max_right M₀ 1).trans hM)
  rw [dite_eq_left hM1]; exact hM₀ M ((le_max_left M₀ 1).trans hM) hM1

/-- Floor specialization of Theorem `thm:multi_allowed` (`main.tex:441-635`) at `Q M = ⌊M ^ α⌋₊`
and `J M = ⌊exp (M ^ s)⌋₊`. -/
theorem tendsto_lowRate_noiseless_multi_allowed_floor {α s cN : ℝ} {N : ℕ → ℕ}
    (hα : α ∈ Set.Ioo (1 : ℝ) 2) (hs : s ∈ Set.Ioo (0 : ℝ) (2 - α)) (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M) :
    Tendsto (fun M : ℕ ↦
      if hM : 0 < M then
        Real.log (1 / optNoiselessErrProb ⌊(M : ℝ) ^ α⌋₊ M
            ⌊Real.exp ((M : ℝ) ^ s)⌋₊ (N M) hM) /
          ((N M : ℝ) * Real.log M)
      else 0) atTop (𝓝 ((α - s) / 2)) :=
  tendsto_lowRate_noiseless_multi_allowed hα hs hcN hN
    (Eventually.of_forall fun _ ↦ Nat.floor_le (by positivity))
    (tendsto_log_floor_rpow_div (by linarith [hα.1]))

end SmallJMultiset

end Papers.arxiv_2409_01223
