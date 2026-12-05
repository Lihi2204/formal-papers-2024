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

public import Papers.arxiv_2409_01223.LowRateNoisy
public import Papers.arxiv_2409_01223.SuperLinear

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Low-Rate Error Exponents Under the Adversarial Sequencing Error Model

This module formalizes Section V.B (`thm:adversarial_model`, `cor:adv_exponent`) of Ling and
Scarlett (`arXiv:2409.01223`) under standard Lean axioms, together with the parity counterexample
and sharp `(N + 1) / 2` converse repair for odd `N`:

1. **Decoding rule and non-asymptotic achievability (`main.tex:726-748`)**:
   - `topKSampleCount` (`N_1`), `errMaskCount` (`N_2`), and `adversarial_decoding_success`
     showing `maxMultiplicityOverlapDecoder` succeeds whenever `N_1 + 2 * N_2 < N`;
   - `sampleLaw_topKSampleCount_ge_le` and `bernoulliErrorsPMF_errMaskCount_ge_le`;
   - `optAdversarialErrProbNoMultiset_le_adversarial_bound`.
2. **Adversarial split converse, `Even N` / odd-`N` bounds, and Erratum 2 (`main.tex:750-771`)**:
   - `cyclicHalfAdv` and `isAdversarialStrategy_cyclicHalfAdv`;
   - `adversarial_converse_split`, `adversarial_converse_even`,
     `half_mul_even_le_optAdversarialErrProb`, `adversarial_converse_general`,
     `adversarial_nonAsymp_bounds_even`, and `adversarial_nonAsymp_bounds`;
   - `counterexample_adversarial_odd_N` (`(Q, M, J, N) = (8, 2, 4, 1)`, `p = 1 / 100`) and
     `counterexample_adversarial_odd_N_family` (`N = 2 * k + 1` for all `k : ℕ`).
3. **Asymptotic adversarial error exponent (`cor:adv_exponent`, `main.tex:772-796`)**:
   - `tendsto_lowRate_adversarial_exponent` and `tendsto_lowRate_adversarialNoMultiset_exponent`
     via `tendsto_lowRate_noisy_squeeze`.

## Main declarations

- `Papers.arxiv_2409_01223.topKSampleCount`,
  `Papers.arxiv_2409_01223.errMaskCount`,
  `Papers.arxiv_2409_01223.adversarial_decoding_success`,
  `Papers.arxiv_2409_01223.sampleLaw_topKSampleCount_ge_le`,
  `Papers.arxiv_2409_01223.bernoulliErrorsPMF_errMaskCount_ge_le`,
  `Papers.arxiv_2409_01223.optAdversarialErrProbNoMultiset_le_adversarial_bound`.
- `Papers.arxiv_2409_01223.cyclicHalfAdv`,
  `Papers.arxiv_2409_01223.isAdversarialStrategy_cyclicHalfAdv`,
  `Papers.arxiv_2409_01223.adversarial_converse_split`,
  `Papers.arxiv_2409_01223.adversarial_converse_even`,
  `Papers.arxiv_2409_01223.half_mul_even_le_optAdversarialErrProb`,
  `Papers.arxiv_2409_01223.adversarial_converse_general`,
  `Papers.arxiv_2409_01223.adversarial_nonAsymp_bounds_even`,
  `Papers.arxiv_2409_01223.adversarial_nonAsymp_bounds`,
  `Papers.arxiv_2409_01223.counterexample_adversarial_odd_N`,
  `Papers.arxiv_2409_01223.counterexample_adversarial_odd_N_family`.
- `Papers.arxiv_2409_01223.tendsto_lowRate_adversarial_exponent`,
  `Papers.arxiv_2409_01223.tendsto_lowRate_adversarialNoMultiset_exponent`.

## Source correspondence (`main.tex`, `arXiv:2409.01223`)

- `\label{thm:adversarial_model}` (`main.tex:717-771`):
  `optAdversarialErrProbNoMultiset_le_adversarial_bound`, `adversarial_converse_even`,
  `half_mul_even_le_optAdversarialErrProb`, `adversarial_converse_general`,
  `adversarial_nonAsymp_bounds_even`, `adversarial_nonAsymp_bounds`.
- `\label{cor:adv_exponent}` (`main.tex:772-796`):
  `tendsto_lowRate_adversarial_exponent`, `tendsto_lowRate_adversarialNoMultiset_exponent`.

## Formalization Notes

- **Erratum 2 (`thm:adversarial_model`, `main.tex:720, 758-766`)**: the converse lower bound
  `(1 / 2) * (p * (1 - p) / 2) ^ (N / 2) ≤ P_e^*(M)` uses the split `a = N / 2`, `b = N / 2`,
  which requires `N` to be even. For odd `N = 2 * k + 1` (e.g., `(Q, M, J, N) = (8, 2, 4, 1)` at
  `p = 1 / 100` and the full odd-`N` family `N = 2 * k + 1`), a disjoint-codeword codebook
  (`K_1 = 0`) achieves error probability at most `((2 * k + 1).choose (k + 1)) * p ^ (k + 1)`,
  which is strictly smaller than `(1 / 2) * (p * (1 - p) / 2) ^ ((2 * k + 1 : ℝ) / 2)` for
  sufficiently small `p > 0`. The exact repair replaces the exponent `N / 2` (for general `N`) by
  `⌈N / 2⌉ = (N + 1) / 2` (`adversarial_converse_general`, `adversarial_nonAsymp_bounds`).
-/

public section

namespace Papers.arxiv_2409_01223

open Filter unitInterval
open scoped BigOperators ENNReal Finset Topology

/-! ### 1. Multiplicity Decoding Rule and Non-Asymptotic Achievability -/

section AdversarialAchievability

/-- Maximum number of pre-sequencing sampled reads falling in any subset of at most `K`
distinct inner molecules (`N_1` in `main.tex:730`). -/
def topKSampleCount {Q N : ℕ} (x : Fin N → Fin Q) (K : ℕ) : ℕ :=
  (Finset.univ.filter fun U : Finset (Fin Q) ↦ U.card ≤ K).sup fun U ↦ #{r : Fin N | x r ∈ U}

/-- Definitional unfolding of `topKSampleCount`. -/
theorem topKSampleCount_def {Q N : ℕ} (x : Fin N → Fin Q) (K : ℕ) :
    topKSampleCount x K =
      (Finset.univ.filter fun U : Finset (Fin Q) ↦ U.card ≤ K).sup
        fun U ↦ #{r : Fin N | x r ∈ U} := by rfl

/-- Any molecule subset `U` of cardinality at most `K` captures at most `topKSampleCount x K`
sampled reads. -/
theorem card_filter_mem_le_topKSampleCount {Q N : ℕ} (x : Fin N → Fin Q) {K : ℕ}
    {U : Finset (Fin Q)} (hU : U.card ≤ K) :
    #{r : Fin N | x r ∈ U} ≤ topKSampleCount x K := by
  rw [topKSampleCount_def]
  exact Finset.le_sup (f := fun U : Finset (Fin Q) ↦ #{r : Fin N | x r ∈ U})
    (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU⟩)

/-- `topKSampleCount x K` is at most the total number of reads `N`. -/
theorem topKSampleCount_le {Q N : ℕ} (x : Fin N → Fin Q) (K : ℕ) :
    topKSampleCount x K ≤ N := by
  rw [topKSampleCount_def]
  exact Finset.sup_le fun U _ ↦
    (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])

/-- Number of sequencing error positions in a Boolean error mask (`N_2` in `main.tex:730`). -/
def errMaskCount {N : ℕ} (e : Fin N → Bool) : ℕ := #{r : Fin N | e r = true}

/-- Definitional unfolding of `errMaskCount`. -/
theorem errMaskCount_def {N : ℕ} (e : Fin N → Bool) :
    errMaskCount e = #{r : Fin N | e r = true} := by rfl

/-- Pointwise evaluation of `errMaskCount`. -/
@[simp, grind =]
theorem errMaskCount_apply {N : ℕ} (e : Fin N → Bool) :
    errMaskCount e = #{r : Fin N | e r = true} := by rfl

/-- `errMaskCount e` is at most `N`. -/
theorem errMaskCount_le {N : ℕ} (e : Fin N → Bool) : errMaskCount e ≤ N :=
  (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])

private lemma exists_superset_card_eq_adv {α : Type*}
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

private lemma advOutputLaw_toReal {Q M J : ℕ} (N : ℕ) (hM : 0 < M) (A : OuterCodeword Q M)
    (p : I) (adv : Fin J → (Fin N → Fin Q) → (Fin N → Bool) → PMF (Fin N → Fin Q))
    (m : Fin J) (y : Fin N → Fin Q) :
    (advOutputLaw N hM A p adv m y).toReal =
      ∑ x : Fin N → Fin Q, (sampleLaw N (singleSamplePMF A.1 A.2 hM) x).toReal *
        ∑ e : Fin N → Bool, (bernoulliErrorsPMF N p e).toReal * (adv m x e y).toReal := by
  rw [advOutputLaw_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ x) (PMF.apply_ne_top _ y)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.toReal_mul, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun e _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ e) (PMF.apply_ne_top _ y)]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

private lemma adv_detDecoder_condErr_le {Q M J N : ℕ} (hM : 0 < M)
    (A : OuterCodeword Q M) (p : I)
    (adv : Fin J → (Fin N → Fin Q) → (Fin N → Bool) → PMF (Fin N → Fin Q))
    (hadv : IsAdversarialStrategy adv) (d : (Fin N → Fin Q) → Fin J) (i : Fin J)
    (bad : (Fin N → Fin Q) → (Fin N → Bool) → Prop) [∀ x e, Decidable (bad x e)]
    (hgood : ∀ x e y, (∀ r, x r ∈ A.1) → (∀ r, e r = false → y r = x r) → ¬ bad x e → d y = i) :
    1 - ((advOutputLaw N hM A p adv i).bind (detDecoder d) i).toReal ≤
      ∑ x : Fin N → Fin Q, ∑ e : Fin N → Bool,
        if bad x e then
          (sampleLaw N (singleSamplePMF A.1 A.2 hM) x).toReal * (bernoulliErrorsPMF N p e).toReal
        else 0 := by
  classical
  let P := singleSamplePMF A.1 A.2 hM
  have herr_eq :
      1 - ((advOutputLaw N hM A p adv i).bind (detDecoder d) i).toReal =
        ∑ y : Fin N → Fin Q with d y ≠ i, (advOutputLaw N hM A p adv i y).toReal := by
    have hbind : ((advOutputLaw N hM A p adv i).bind (detDecoder d) i).toReal =
        ∑ y : Fin N → Fin Q with d y = i, (advOutputLaw N hM A p adv i y).toReal := by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun y _ ↦
          ENNReal.mul_ne_top (PMF.apply_ne_top _ y) (PMF.apply_ne_top _ i),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [ENNReal.toReal_mul, detDecoder_apply, PMF.pure_apply]
      by_cases hy : d y = i
      · simp [hy]
      · have hne : i ≠ d y := fun h ↦ hy h.symm
        simp [hy, hne]
    linarith [sum_pmf_toReal_eq_one_noisy (advOutputLaw N hM A p adv i),
      Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun y : Fin N → Fin Q ↦ d y = i) fun y ↦ (advOutputLaw N hM A p adv i y).toReal]
  have herr_sum :
      (∑ y : Fin N → Fin Q with d y ≠ i, (advOutputLaw N hM A p adv i y).toReal) =
        ∑ x : Fin N → Fin Q, ∑ e : Fin N → Bool,
          (sampleLaw N P x).toReal * (bernoulliErrorsPMF N p e).toReal *
            ∑ y : Fin N → Fin Q with d y ≠ i, (adv i x e y).toReal := by
    simp_rw [advOutputLaw_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [herr_eq, herr_sum]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun e _ ↦ ?_
  by_cases hbad : bad x e
  · rw [ite_eq_left hbad]
    have hsub1 : (∑ y : Fin N → Fin Q with d y ≠ i, (adv i x e y).toReal) ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ ENNReal.toReal_nonneg).trans_eq (sum_pmf_toReal_eq_one_noisy (adv i x e))
    exact mul_le_of_le_one_right (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hsub1
  · rw [ite_eq_right hbad]
    by_cases hPx0 : (sampleLaw N P x).toReal = 0
    · rw [hPx0, zero_mul, zero_mul]
    · have hx : ∀ r : Fin N, x r ∈ A.1 := fun r ↦ by
        by_contra hr
        have hPr0 : P (x r) = 0 := by
          simp [P, singleSamplePMF_apply, Multiset.count_eq_zero.mpr hr]
        exact hPx0 (by
          rw [sampleLaw_apply, Finset.prod_eq_zero (Finset.mem_univ r) hPr0, ENNReal.toReal_zero])
      have h0 : (∑ y : Fin N → Fin Q with d y ≠ i, (adv i x e y).toReal) = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by
          have hdy : d y ≠ i := (Finset.mem_filter.mp hy).2
          by_contra hadv0
          have hadv_ne : adv i x e y ≠ 0 := fun h ↦ hadv0 (by rw [h, ENNReal.toReal_zero])
          exact hdy (hgood x e y hx ((isAdversarialStrategy_iff adv).mp hadv i x e y hadv_ne) hbad)
      rw [h0, mul_zero]

/-- Sufficient condition for adversarial decoding success (`main.tex:732`): if `C` is
multiset-free with pairwise intersections at most `K_1`, `x` is sampled from `C i`, `y` agrees
with `x` outside error mask `e`, and `topKSampleCount x K_1 + 2 * errMaskCount e < N`, then
`maxMultiplicityOverlapDecoder hJ C y = i`. -/
theorem adversarial_decoding_success {Q M J N K₁ : ℕ} (hJ : 0 < J)
    (C : OuterCodebook Q M J) (hC : IsMultisetFree C)
    (hinter : ∀ i j : Fin J, i ≠ j → codewordInterCard (C i) (C j) ≤ K₁)
    (i : Fin J) (x : Fin N → Fin Q) (hx : ∀ r : Fin N, x r ∈ (C i).1)
    (e : Fin N → Bool) (y : Fin N → Fin Q) (hy : ∀ r : Fin N, e r = false → y r = x r)
    (hlt : topKSampleCount x K₁ + 2 * errMaskCount e < N) :
    maxMultiplicityOverlapDecoder hJ C y = i := by
  classical
  refine maxMultiplicityOverlapDecoder_eq_of_strict_max hJ C y fun j hj ↦ ?_
  have hscore : ∀ m : Fin J,
      (∑ r : Fin N, if y r ∈ (C m).1.toFinset then (1 : ℕ) else 0) =
        #{r : Fin N | y r ∈ (C m).1.toFinset} := fun m ↦ by
    rw [Finset.card_filter]
  rw [hscore j, hscore i]
  let U : Finset (Fin Q) := (C i).1.toFinset ∩ (C j).1.toFinset
  have hUcard : U.card ≤ K₁ := by
    rw [← codewordInterCard_eq_toFinset_inter_card ((isMultisetFree_iff C).mp hC i)]
    exact hinter i j hj.symm
  have hj_sub : (Finset.univ.filter fun r : Fin N ↦ y r ∈ (C j).1.toFinset) ⊆
      (Finset.univ.filter fun r : Fin N ↦ x r ∈ U) ∪
        (Finset.univ.filter fun r : Fin N ↦ e r = true) := by
    intro r hr
    have hrj : y r ∈ (C j).1.toFinset := (Finset.mem_filter.mp hr).2
    by_cases he : e r = true
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, he⟩)
    · have hef : e r = false := Bool.eq_false_iff.mpr he
      have hri : x r ∈ (C i).1.toFinset := Multiset.mem_toFinset.mpr (hx r)
      have hrj' : x r ∈ (C j).1.toFinset := hy r hef ▸ hrj
      exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ r, Finset.mem_inter.mpr ⟨hri, hrj'⟩⟩)
  have hj_le : #{r : Fin N | y r ∈ (C j).1.toFinset} ≤ topKSampleCount x K₁ + errMaskCount e := by
    calc #{r : Fin N | y r ∈ (C j).1.toFinset}
        ≤ (#{r : Fin N | x r ∈ U} + #{r : Fin N | e r = true}) :=
          (Finset.card_le_card hj_sub).trans (Finset.card_union_le _ _)
      _ ≤ topKSampleCount x K₁ + errMaskCount e :=
          add_le_add (card_filter_mem_le_topKSampleCount x hUcard) le_rfl
  have hi_sub : (Finset.univ.filter fun r : Fin N ↦ e r = false) ⊆
      Finset.univ.filter fun r : Fin N ↦ y r ∈ (C i).1.toFinset := by
    intro r hr
    have hef : e r = false := (Finset.mem_filter.mp hr).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r,
      Multiset.mem_toFinset.mpr (by rw [hy r hef]; exact hx r)⟩
  have hpart : #{r : Fin N | e r = true} + #{r : Fin N | e r = false} = N := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    calc ∑ r : Fin N, ((if e r = true then 1 else 0) + (if e r = false then 1 else 0))
        = ∑ _r : Fin N, 1 := Finset.sum_congr rfl fun r _ ↦ by cases e r <;> simp
      _ = N := by simp
  have hi_ge : N ≤ #{r : Fin N | y r ∈ (C i).1.toFinset} + errMaskCount e := by
    have hcard := Finset.card_le_card hi_sub
    rw [errMaskCount_apply]
    omega
  omega

/-- Union bound on `topKSampleCount` (`eq:N1bound` in `main.tex:736`): for any multiset-free
outer codeword `A` (`A.1.Nodup`), `K_1 ≤ M`, and `n_1 : ℕ`, the probability that
`n_1 ≤ topKSampleCount x K_1` is at most `(M.choose K_1) * (N.choose n_1) * (K_1 / M) ^ n_1`. -/
theorem sampleLaw_topKSampleCount_ge_le {Q M : ℕ} (N : ℕ) (hM : 0 < M)
    (A : OuterCodeword Q M) (hA : A.1.Nodup) {K₁ : ℕ} (hKM : K₁ ≤ M) (n₁ : ℕ) :
    (∑ x : Fin N → Fin Q with n₁ ≤ topKSampleCount x K₁,
        (sampleLaw N (singleSamplePMF A.1 A.2 hM) x).toReal) ≤
      (M.choose K₁ : ℝ) * (N.choose n₁ : ℝ) * ((K₁ : ℝ) / M) ^ n₁ := by
  classical
  let P := singleSamplePMF A.1 A.2 hM
  let S := A.1.toFinset
  have hScard : S.card = M := (Multiset.toFinset_card_of_nodup hA).trans A.2
  have hneF : (Finset.univ.filter fun U : Finset (Fin Q) ↦ U.card ≤ K₁).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩⟩
  have hpt : ∀ x : Fin N → Fin Q,
      (if n₁ ≤ topKSampleCount x K₁ then (sampleLaw N P x).toReal else 0) ≤
        ∑ U ∈ S.powersetCard K₁,
          if n₁ ≤ #{r : Fin N | x r ∈ U} then (sampleLaw N P x).toReal else 0 := fun x ↦ by
    by_cases hx : n₁ ≤ topKSampleCount x K₁
    · by_cases hP0 : (sampleLaw N P x).toReal = 0
      · rw [ite_eq_left hx, hP0]
        exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      · have hsup : ∀ r : Fin N, x r ∈ S := fun r ↦ by
          by_contra hrS
          have hPr0 : P (x r) = 0 := by
            simp [P, singleSamplePMF_apply, Multiset.count_eq_zero.mpr (by simpa [S] using hrS)]
          exact hP0 (by
            rw [sampleLaw_apply, Finset.prod_eq_zero (Finset.mem_univ r) hPr0, ENNReal.toReal_zero])
        obtain ⟨U₀, hU₀mem, hU₀eq⟩ := Finset.exists_mem_eq_sup' hneF
          fun U : Finset (Fin Q) ↦ #{r : Fin N | x r ∈ U}
        have hU₀le : U₀.card ≤ K₁ := (Finset.mem_filter.mp hU₀mem).2
        have htop_eq : topKSampleCount x K₁ = #{r : Fin N | x r ∈ U₀} := by
          rw [topKSampleCount_def, ← Finset.sup'_eq_sup hneF]
          exact hU₀eq
        let U₁ := U₀ ∩ S
        have hU₁sub : U₁ ⊆ S := Finset.inter_subset_right
        have hU₁card : U₁.card ≤ K₁ := (Finset.card_le_card Finset.inter_subset_left).trans hU₀le
        obtain ⟨U, hUmem, hU₁U⟩ :=
          exists_superset_card_eq_adv hU₁sub hU₁card (hScard.symm ▸ hKM)
        have hfilt_sub : (Finset.univ.filter fun r : Fin N ↦ x r ∈ U₀) ⊆
            Finset.univ.filter fun r : Fin N ↦ x r ∈ U := by
          intro r hr
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, hU₁U ?_⟩
          exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hr).2, hsup r⟩
        have hn₁U : n₁ ≤ #{r : Fin N | x r ∈ U} := by
          calc n₁ ≤ topKSampleCount x K₁ := hx
            _ = #{r : Fin N | x r ∈ U₀} := htop_eq
            _ ≤ #{r : Fin N | x r ∈ U} := Finset.card_le_card hfilt_sub
        rw [ite_eq_left hx]
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun V ↦ if n₁ ≤ #{r : Fin N | x r ∈ V} then (sampleLaw N P x).toReal else 0)
          (fun _ _ ↦ by split_ifs <;> positivity) hUmem)
        rw [ite_eq_left hn₁U]
    · rw [ite_eq_right hx]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hsingle : ∀ U ∈ S.powersetCard K₁,
      (∑ x : Fin N → Fin Q with n₁ ≤ #{r : Fin N | x r ∈ U}, (sampleLaw N P x).toReal) ≤
        (N.choose n₁ : ℝ) * ((K₁ : ℝ) / M) ^ n₁ := fun U hU ↦ by
    have hbin := binomial_subset_tail_le N P (fun a : Fin Q ↦ a ∈ U) n₁
    have hsumP : ∑ a : Fin Q with a ∈ U, (P a).toReal ≤ (K₁ : ℝ) / M := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      calc ∑ a ∈ U, (P a).toReal
          ≤ ∑ _a ∈ U, (1 : ℝ) / M := Finset.sum_le_sum fun a _ ↦ by
            simp only [P, singleSamplePMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast]
            exact div_le_div_of_nonneg_right
              (by exact_mod_cast Multiset.nodup_iff_count_le_one.mp hA a) (by positivity)
        _ = (K₁ : ℝ) / M := by
            rw [Finset.sum_const, (Finset.mem_powersetCard.mp hU).2, nsmul_eq_mul]; ring
    exact hbin.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) hsumP n₁)
      (by positivity))
  calc (∑ x : Fin N → Fin Q with n₁ ≤ topKSampleCount x K₁, (sampleLaw N P x).toReal)
      = ∑ x : Fin N → Fin Q,
          if n₁ ≤ topKSampleCount x K₁ then (sampleLaw N P x).toReal else 0 :=
        Finset.sum_filter _ _
    _ ≤ ∑ x : Fin N → Fin Q, ∑ U ∈ S.powersetCard K₁,
          if n₁ ≤ #{r : Fin N | x r ∈ U} then (sampleLaw N P x).toReal else 0 :=
        Finset.sum_le_sum fun x _ ↦ hpt x
    _ = ∑ U ∈ S.powersetCard K₁,
          ∑ x : Fin N → Fin Q with n₁ ≤ #{r : Fin N | x r ∈ U}, (sampleLaw N P x).toReal := by
        rw [Finset.sum_comm]; simp_rw [← Finset.sum_filter]
    _ ≤ ∑ _U ∈ S.powersetCard K₁, (N.choose n₁ : ℝ) * ((K₁ : ℝ) / M) ^ n₁ :=
        Finset.sum_le_sum hsingle
    _ = (M.choose K₁ : ℝ) * (N.choose n₁ : ℝ) * ((K₁ : ℝ) / M) ^ n₁ := by
        rw [Finset.sum_const, Finset.card_powersetCard, hScard, nsmul_eq_mul]; ring

/-- Binomial tail bound on the sequencing error count (`eq:N2bound` in `main.tex:740`):
the probability under `bernoulliErrorsPMF N p` that `n_2 ≤ errMaskCount e` is at most
`(N.choose n_2) * p ^ n_2`. -/
theorem bernoulliErrorsPMF_errMaskCount_ge_le (N : ℕ) (p : I) (n₂ : ℕ) :
    (∑ e : Fin N → Bool with n₂ ≤ errMaskCount e, (bernoulliErrorsPMF N p e).toReal) ≤
      (N.choose n₂ : ℝ) * (p : ℝ) ^ n₂ := by
  classical
  have hbin := binomial_subset_tail_le N (bernoulliBoolPMF p) (fun b : Bool ↦ b = true) n₂
  have hsum : ∑ b : Bool with b = true, (bernoulliBoolPMF p b).toReal = (p : ℝ) := by
    rw [Finset.sum_filter, Fintype.sum_bool]
    simp [bernoulliBoolPMF_true]
  simpa only [bernoulliErrorsPMF_def, errMaskCount_apply, hsum] using hbin

/-- Achievability bound of Theorem `thm:adversarial_model` (`main.tex:720-748`): for `M ≤ Q`,
`0 < M`, `1 ≤ J`, `N : ℕ`, and `p : unitInterval`,
`optAdversarialErrProbNoMultiset Q M J N hM p ≤`
`(N + 1) * 4 ^ N * M.choose K_1 * (max (Real.sqrt p) (K_1 / M)) ^ N`. -/
theorem optAdversarialErrProbNoMultiset_le_adversarial_bound {Q M J N : ℕ}
    (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 1 ≤ J) (p : I) :
    optAdversarialErrProbNoMultiset Q M J N hM p ≤
      (N + 1 : ℝ) * 4 ^ N * (M.choose (separationK1 Q M J) : ℝ) *
        (max (Real.sqrt (p : ℝ)) ((separationK1 Q M J : ℝ) / M)) ^ N := by
  classical
  obtain ⟨C, hC_free, hC_inter⟩ := exists_codebook_separationK1 hMQ J
  let K₁ : ℕ := separationK1 Q M J
  let d := maxMultiplicityOverlapDecoder (N := N) hJ C
  have hKM : K₁ ≤ M := separationK1_le_card hMQ J
  let b : ℝ := (N + 1 : ℝ) * 4 ^ N * (M.choose K₁ : ℝ) *
    (max (Real.sqrt (p : ℝ)) ((K₁ : ℝ) / M)) ^ N
  have hbound : ∀ adv, IsAdversarialStrategy adv →
      advErrProb hM C (detDecoder d) p adv ≤ b := fun adv hadv ↦ by
    have hcond : ∀ i : Fin J,
        1 - ((advOutputLaw N hM (C i) p adv i).bind (detDecoder d) i).toReal ≤ b := fun i ↦ by
      let P := singleSamplePMF (C i).1 (C i).2 hM
      have hCi_nodup : (C i).1.Nodup := (isMultisetFree_iff C).mp hC_free i
      have h1 := adv_detDecoder_condErr_le hM (C i) p adv hadv d i
        (fun x e ↦ N ≤ topKSampleCount x K₁ + 2 * errMaskCount e)
        fun x e y hx hy hnot ↦
          adversarial_decoding_success hJ C hC_free hC_inter i x hx e y hy (not_le.mp hnot)
      have hind_split : ∀ (x : Fin N → Fin Q) (e : Fin N → Bool),
          (if N ≤ topKSampleCount x K₁ + 2 * errMaskCount e then
              (sampleLaw N P x).toReal * (bernoulliErrorsPMF N p e).toReal
            else 0) ≤
            ∑ n ∈ Finset.range (N + 1),
              (if n ≤ topKSampleCount x K₁ then (sampleLaw N P x).toReal else 0) *
                (if (N - n + 1) / 2 ≤ errMaskCount e then
                  (bernoulliErrorsPMF N p e).toReal else 0) := fun x e ↦ by
        by_cases hbad : N ≤ topKSampleCount x K₁ + 2 * errMaskCount e
        · rw [ite_eq_left hbad]
          let n₀ : ℕ := topKSampleCount x K₁
          have hn₀mem : n₀ ∈ Finset.range (N + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le (topKSampleCount_le x K₁))
          have hn₀e : (N - n₀ + 1) / 2 ≤ errMaskCount e := by omega
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun n ↦
              (if n ≤ topKSampleCount x K₁ then (sampleLaw N P x).toReal else 0) *
                (if (N - n + 1) / 2 ≤ errMaskCount e then
                  (bernoulliErrorsPMF N p e).toReal else 0))
            (fun _ _ ↦ mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity))
            hn₀mem)
          rw [ite_eq_left (le_refl n₀), ite_eq_left hn₀e]
        · rw [ite_eq_right hbad]
          exact Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
      let Mmax : ℝ := max (Real.sqrt (p : ℝ)) ((K₁ : ℝ) / M)
      have hMmax_nn : 0 ≤ Mmax := le_max_of_le_left (Real.sqrt_nonneg _)
      have hterm_n : ∀ n ∈ Finset.range (N + 1),
          (∑ x : Fin N → Fin Q with n ≤ topKSampleCount x K₁, (sampleLaw N P x).toReal) *
              (∑ e : Fin N → Bool with (N - n + 1) / 2 ≤ errMaskCount e,
                (bernoulliErrorsPMF N p e).toReal) ≤
            4 ^ N * (M.choose K₁ : ℝ) * Mmax ^ N := fun n hn ↦ by
        have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        have h1' := sampleLaw_topKSampleCount_ge_le N hM (C i) hCi_nodup hKM n
        have h2' := bernoulliErrorsPMF_errMaskCount_ge_le N p ((N - n + 1) / 2)
        have hc1 : (N.choose n : ℝ) ≤ (2 : ℝ) ^ N := by
          exact_mod_cast Nat.choose_le_two_pow N n
        have hc2 : (N.choose ((N - n + 1) / 2) : ℝ) ≤ (2 : ℝ) ^ N := by
          exact_mod_cast Nat.choose_le_two_pow N ((N - n + 1) / 2)
        have hp_sq : (p : ℝ) ^ ((N - n + 1) / 2) ≤ (Real.sqrt (p : ℝ)) ^ (N - n) := by
          have hsq : (p : ℝ) = (Real.sqrt (p : ℝ)) ^ 2 := (Real.sq_sqrt p.2.1).symm
          have hexp : N - n ≤ 2 * ((N - n + 1) / 2) := by omega
          calc (p : ℝ) ^ ((N - n + 1) / 2)
              = (Real.sqrt (p : ℝ)) ^ (2 * ((N - n + 1) / 2)) := by
                conv_lhs => rw [hsq, ← pow_mul]
            _ ≤ (Real.sqrt (p : ℝ)) ^ (N - n) :=
                pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr p.2.2) hexp
        have hprod_pows :
            ((K₁ : ℝ) / M) ^ n * (p : ℝ) ^ ((N - n + 1) / 2) ≤ Mmax ^ N := by
          calc ((K₁ : ℝ) / M) ^ n * (p : ℝ) ^ ((N - n + 1) / 2)
              ≤ Mmax ^ n * (Real.sqrt (p : ℝ)) ^ (N - n) :=
                mul_le_mul (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n)
                  hp_sq (pow_nonneg p.2.1 _) (pow_nonneg hMmax_nn _)
            _ ≤ Mmax ^ n * Mmax ^ (N - n) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) (N - n))
                  (pow_nonneg hMmax_nn _)
            _ = Mmax ^ N := by rw [← pow_add, Nat.add_sub_of_le hnN]
        have hmul12 := mul_le_mul h1' h2' (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
          (by positivity)
        calc (∑ x : Fin N → Fin Q with n ≤ topKSampleCount x K₁, (sampleLaw N P x).toReal) *
              (∑ e : Fin N → Bool with (N - n + 1) / 2 ≤ errMaskCount e,
                (bernoulliErrorsPMF N p e).toReal)
            ≤ (M.choose K₁ : ℝ) * ((N.choose n : ℝ) * (N.choose ((N - n + 1) / 2) : ℝ)) *
                (((K₁ : ℝ) / M) ^ n * (p : ℝ) ^ ((N - n + 1) / 2)) :=
              hmul12.trans_eq (by ring)
          _ ≤ (M.choose K₁ : ℝ) * ((2 : ℝ) ^ N * (2 : ℝ) ^ N) * Mmax ^ N :=
              mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hc1 hc2 (by positivity)
                (by positivity)) (by positivity)) hprod_pows
                (mul_nonneg (by positivity) (pow_nonneg p.2.1 _)) (by positivity)
          _ = 4 ^ N * (M.choose K₁ : ℝ) * Mmax ^ N := by
              rw [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num]; ring
      calc 1 - ((advOutputLaw N hM (C i) p adv i).bind (detDecoder d) i).toReal
          ≤ ∑ x : Fin N → Fin Q, ∑ e : Fin N → Bool,
              if N ≤ topKSampleCount x K₁ + 2 * errMaskCount e then
                (sampleLaw N P x).toReal * (bernoulliErrorsPMF N p e).toReal
              else 0 := h1
        _ ≤ ∑ x : Fin N → Fin Q, ∑ e : Fin N → Bool,
              ∑ n ∈ Finset.range (N + 1),
                (if n ≤ topKSampleCount x K₁ then (sampleLaw N P x).toReal else 0) *
                  (if (N - n + 1) / 2 ≤ errMaskCount e then
                    (bernoulliErrorsPMF N p e).toReal else 0) :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun e _ ↦ hind_split x e
        _ = ∑ n ∈ Finset.range (N + 1),
              (∑ x : Fin N → Fin Q with n ≤ topKSampleCount x K₁, (sampleLaw N P x).toReal) *
                (∑ e : Fin N → Bool with (N - n + 1) / 2 ≤ errMaskCount e,
                  (bernoulliErrorsPMF N p e).toReal) := by
            simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N → Bool)))
              (t := Finset.range (N + 1)),
              Finset.sum_comm (s := (Finset.univ : Finset (Fin N → Fin Q)))
              (t := Finset.range (N + 1))]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ _n ∈ Finset.range (N + 1), (4 ^ N * (M.choose K₁ : ℝ) * Mmax ^ N) :=
            Finset.sum_le_sum hterm_n
        _ = b := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            dsimp only [b, Mmax]; push_cast; ring
    rw [advErrProb_def]
    have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
    have hsum : ∑ i : Fin J,
        (1 - ((advOutputLaw N hM (C i) p adv i).bind (detDecoder d) i).toReal) ≤ (J : ℝ) * b :=
      (Finset.sum_le_sum fun i _ ↦ hcond i).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hJpos.ne'])
  exact (optAdversarialErrProbNoMultiset_le_worstCaseAdvErrProb hM p hC_free (detDecoder d)).trans
    (worstCaseAdvErrProb_le_of_forall hM C (detDecoder d) p hbound)

end AdversarialAchievability

/-! ### 2. Adversarial Split Converse, `Even N` / General Repairs, and Erratum 2 -/

section AdversarialConverse

private def finNext {J : ℕ} (m : Fin J) : Fin J :=
  ⟨(m.1 + 1) % J, Nat.mod_lt _ m.pos⟩

private def finPrev {J : ℕ} (m : Fin J) : Fin J :=
  ⟨(m.1 + J - 1) % J, Nat.mod_lt _ m.pos⟩

private lemma finPrev_finNext {J : ℕ} (m : Fin J) : finPrev (finNext m) = m := by
  ext
  dsimp [finPrev, finNext]
  by_cases h : m.1 + 1 < J
  · rw [Nat.mod_eq_of_lt h, show m.1 + 1 + J - 1 = m.1 + J by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt m.2]
  · have hm : m.1 + 1 = J := by omega
    rw [hm, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : J - 1 < J)]
    omega

private lemma finNext_finPrev {J : ℕ} (m : Fin J) : finNext (finPrev m) = m := by
  ext
  dsimp [finNext, finPrev]
  by_cases hm : m.1 = 0
  · rw [hm, Nat.zero_add, Nat.mod_eq_of_lt (by omega : J - 1 < J),
      Nat.sub_add_cancel m.pos, Nat.mod_self]
  · have hmod : (m.1 + J - 1) % J = m.1 - 1 := by
      rw [show m.1 + J - 1 = (m.1 - 1) + J by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hmod, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm), Nat.mod_eq_of_lt m.2]

private lemma finNext_ne_self {J : ℕ} (hJ : 2 ≤ J) (m : Fin J) : finNext m ≠ m := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp [finNext] at hv
  by_cases h : m.1 + 1 < J
  · rw [Nat.mod_eq_of_lt h] at hv; omega
  · have hm : m.1 + 1 = J := by omega
    rw [hm, Nat.mod_self] at hv; omega

private def finNextPerm (J : ℕ) : Equiv.Perm (Fin J) :=
  ⟨finNext, finPrev, finPrev_finNext, finNext_finPrev⟩

/-- Adversarial strategy for the cyclic pair-splitting converse (`main.tex:750-760`): on uncorrupted
coordinates (`e r = false`), preserves `x r`; on errored coordinates (`e r = true`), replaces
reads in `r < a` by a draw from `C (m - 1 mod J)` and reads in `a ≤ r` by a draw from
`C (m + 1 mod J)`. -/
noncomputable def cyclicHalfAdv {Q M J N : ℕ} (hM : 0 < M) (C : OuterCodebook Q M J) (a : ℕ) :
    Fin J → (Fin N → Fin Q) → (Fin N → Bool) → PMF (Fin N → Fin Q) :=
  fun m x e ↦
    prodKernelPMF
      (fun z : Fin N × Fin Q × Bool ↦
        if z.2.2 = false then PMF.pure z.2.1
        else if z.1.1 < a then
          singleSamplePMF (C (finPrev m)).1 (C (finPrev m)).2 hM
        else singleSamplePMF (C (finNext m)).1 (C (finNext m)).2 hM)
      (fun r ↦ (r, x r, e r))

/-- `cyclicHalfAdv hM C a` is a valid adversarial strategy. -/
theorem isAdversarialStrategy_cyclicHalfAdv {Q M J N : ℕ} (hM : 0 < M)
    (C : OuterCodebook Q M J) (a : ℕ) :
    IsAdversarialStrategy (cyclicHalfAdv (N := N) hM C a) := by
  rw [isAdversarialStrategy_iff]
  intro m x e y hy r hr
  by_contra hne
  apply hy
  rw [cyclicHalfAdv, prodKernelPMF_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr, PMF.pure_apply, hne])

private lemma bernoulliErrorsPMF_split_toReal {N : ℕ} (p : I) {a : ℕ} (ha : a ≤ N) :
    (bernoulliErrorsPMF N p (fun r ↦ decide (a ≤ r.1))).toReal =
        (p : ℝ) ^ (N - a) * (1 - (p : ℝ)) ^ a ∧
      (bernoulliErrorsPMF N p (fun r ↦ decide (r.1 < a))).toReal =
        (p : ℝ) ^ a * (1 - (p : ℝ)) ^ (N - a) := by
  have hcard_lt : #{r : Fin N | r.1 < a} = a := by
    let emb : Fin a ↪ Fin N :=
      ⟨fun k ↦ ⟨k.1, k.2.trans_le ha⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    have heq : Finset.univ.filter (fun r : Fin N ↦ r.1 < a) = Finset.univ.map emb := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hpart : #{r : Fin N | a ≤ r.1} + #{r : Fin N | r.1 < a} = N := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    calc ∑ r : Fin N, ((if a ≤ r.1 then 1 else 0) + (if r.1 < a then 1 else 0))
        = ∑ _r : Fin N, 1 := Finset.sum_congr rfl fun r _ ↦ by
            by_cases h : a ≤ r.1 <;> simp [h, not_le.mp, not_lt.mpr]
      _ = N := by simp
  have hcard_ge : #{r : Fin N | a ≤ r.1} = N - a := by omega
  have h1 : (bernoulliErrorsPMF N p (fun r ↦ decide (a ≤ r.1))).toReal =
      (p : ℝ) ^ (N - a) * (1 - (p : ℝ)) ^ a := by
    rw [bernoulliErrorsPMF_def, sampleLaw_apply, ENNReal.toReal_prod]
    have hterm : ∀ r : Fin N,
        (bernoulliBoolPMF p (decide (a ≤ r.1))).toReal =
          if a ≤ r.1 then (p : ℝ) else 1 - (p : ℝ) := fun r ↦ by
      by_cases hr : a ≤ r.1 <;> simp [hr]
    simp_rw [hterm, Finset.prod_ite, Finset.prod_const, Finset.filter_not]
    have hcomp : Finset.univ \ (Finset.univ.filter fun r : Fin N ↦ a ≤ r.1) =
        Finset.univ.filter fun r : Fin N ↦ r.1 < a := by
      ext r; simp [not_le]
    rw [hcomp, hcard_ge, hcard_lt]
  have h2 : (bernoulliErrorsPMF N p (fun r ↦ decide (r.1 < a))).toReal =
      (p : ℝ) ^ a * (1 - (p : ℝ)) ^ (N - a) := by
    rw [bernoulliErrorsPMF_def, sampleLaw_apply, ENNReal.toReal_prod]
    have hterm : ∀ r : Fin N,
        (bernoulliBoolPMF p (decide (r.1 < a))).toReal =
          if r.1 < a then (p : ℝ) else 1 - (p : ℝ) := fun r ↦ by
      by_cases hr : r.1 < a <;> simp [hr]
    simp_rw [hterm, Finset.prod_ite, Finset.filter_not]
    have hcomp : Finset.univ \ (Finset.univ.filter fun r : Fin N ↦ r.1 < a) =
        Finset.univ.filter fun r : Fin N ↦ a ≤ r.1 := by
      ext r; simp [not_lt]
    rw [hcomp, Finset.prod_const, Finset.prod_const, hcard_lt, hcard_ge]
  exact ⟨h1, h2⟩

/-- General split-coordinate adversarial converse (`main.tex:756-770`): for any `0 < Q`, `0 < M`,
`2 ≤ J`, `a ≤ N`, and `p : unitInterval`,
`(1 / 2) * min (p ^ (N - a) * (1 - p) ^ a) (p ^ a * (1 - p) ^ (N - a)) ≤ optAdversarialErrProb`.
-/
theorem adversarial_converse_split {Q M J N a : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hJ : 2 ≤ J) (ha : a ≤ N) (p : I) :
    (1 / 2 : ℝ) * min ((p : ℝ) ^ (N - a) * (1 - (p : ℝ)) ^ a)
        ((p : ℝ) ^ a * (1 - (p : ℝ)) ^ (N - a)) ≤
      optAdversarialErrProb Q M J N hM p := by
  rw [le_optAdversarialErrProb_iff hQ hM (by omega : 0 < J)]
  intro C dec
  let adv := cyclicHalfAdv (N := N) hM C a
  have hadv := isAdversarialStrategy_cyclicHalfAdv (N := N) hM C a
  let b : ℕ := N - a
  let e1 : Fin N → Bool := fun r ↦ decide (a ≤ r.1)
  let e2 : Fin N → Bool := fun r ↦ decide (r.1 < a)
  obtain ⟨he1, he2⟩ := bernoulliErrorsPMF_split_toReal (N := N) p ha
  let P : Fin J → PMF (Fin Q) := fun m ↦ singleSamplePMF (C m).1 (C m).2 hM
  let q : Fin J → (Fin N → Fin Q) → ℝ := fun i y ↦
    ∏ r : Fin N, if r.1 < a then (P i (y r)).toReal else (P (finNext i) (y r)).toReal
  have hq_sum : ∀ i : Fin J, ∑ y : Fin N → Fin Q, q i y = 1 := fun i ↦ by
    dsimp [q]
    rw [← Fintype.prod_sum fun r : Fin N ↦ fun x : Fin Q ↦
      if r.1 < a then (P i x).toReal else (P (finNext i) x).toReal]
    exact Finset.prod_eq_one fun r _ ↦ by
      by_cases hr : r.1 < a <;> simp [hr, sum_pmf_toReal_eq_one_noisy]
  have hq_i : ∀ (i : Fin J) (y : Fin N → Fin Q),
      (p : ℝ) ^ b * (1 - (p : ℝ)) ^ a * q i y ≤
        (advOutputLaw N hM (C i) p adv i y).toReal := fun i y ↦ by
    rw [advOutputLaw_toReal]
    have hpick : ∀ x : Fin N → Fin Q,
        (bernoulliErrorsPMF N p e1).toReal *
            ((sampleLaw N (P i) x).toReal * (adv i x e1 y).toReal) ≤
          (sampleLaw N (P i) x).toReal *
            ∑ e : Fin N → Bool, (bernoulliErrorsPMF N p e).toReal * (adv i x e y).toReal :=
      fun x ↦ by
        calc (bernoulliErrorsPMF N p e1).toReal *
              ((sampleLaw N (P i) x).toReal * (adv i x e1 y).toReal)
            = (sampleLaw N (P i) x).toReal *
                ((bernoulliErrorsPMF N p e1).toReal * (adv i x e1 y).toReal) := by ring
          _ ≤ (sampleLaw N (P i) x).toReal *
                ∑ e : Fin N → Bool, (bernoulliErrorsPMF N p e).toReal * (adv i x e y).toReal :=
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum
                  (f := fun e ↦ (bernoulliErrorsPMF N p e).toReal * (adv i x e y).toReal)
                  (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                  (Finset.mem_univ e1)) ENNReal.toReal_nonneg
    have hsum_x : ∑ x : Fin N → Fin Q, (sampleLaw N (P i) x).toReal * (adv i x e1 y).toReal =
        q i y := by
      have hterm : ∀ x : Fin N → Fin Q,
          (sampleLaw N (P i) x).toReal * (adv i x e1 y).toReal =
            ∏ r : Fin N, (P i (x r)).toReal *
              (if r.1 < a then (PMF.pure (x r) (y r)).toReal
                else (P (finNext i) (y r)).toReal) := fun x ↦ by
        rw [sampleLaw_apply, ENNReal.toReal_prod]
        change (∏ r : Fin N, (P i (x r)).toReal) * (cyclicHalfAdv hM C a i x e1 y).toReal = _
        rw [cyclicHalfAdv, prodKernelPMF_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        by_cases hr : r.1 < a
        · have hf : e1 r = false := by simp [e1, not_le.mpr hr]
          simp [hr, hf]
        · have ht : e1 r = true := by simp [e1, not_lt.mp hr]
          simp [hr, ht, P]
      simp_rw [hterm]
      rw [← Fintype.prod_sum fun r : Fin N ↦ fun xr : Fin Q ↦
        (P i xr).toReal *
          (if r.1 < a then (PMF.pure xr (y r)).toReal else (P (finNext i) (y r)).toReal)]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      by_cases hr : r.1 < a
      · simp only [hr, ↓reduceIte]
        rw [Finset.sum_eq_single (y r)]
        · simp [PMF.pure_apply]
        · intro xr _ hxr; simp [PMF.pure_apply, hxr.symm]
        · intro hmem; exact absurd (Finset.mem_univ (y r)) hmem
      · simp only [hr, ↓reduceIte]
        rw [← Finset.sum_mul, sum_pmf_toReal_eq_one_noisy (P i), one_mul]
    calc (p : ℝ) ^ b * (1 - (p : ℝ)) ^ a * q i y
        = (bernoulliErrorsPMF N p e1).toReal *
            ∑ x : Fin N → Fin Q, (sampleLaw N (P i) x).toReal * (adv i x e1 y).toReal := by
          rw [he1, hsum_x]
      _ = ∑ x : Fin N → Fin Q, (bernoulliErrorsPMF N p e1).toReal *
            ((sampleLaw N (P i) x).toReal * (adv i x e1 y).toReal) := Finset.mul_sum _ _ _
      _ ≤ ∑ x : Fin N → Fin Q, (sampleLaw N (P i) x).toReal *
            ∑ e : Fin N → Bool, (bernoulliErrorsPMF N p e).toReal * (adv i x e y).toReal :=
          Finset.sum_le_sum fun x _ ↦ hpick x
  have hq_next : ∀ (i : Fin J) (y : Fin N → Fin Q),
      (p : ℝ) ^ a * (1 - (p : ℝ)) ^ b * q i y ≤
        (advOutputLaw N hM (C (finNext i)) p adv (finNext i) y).toReal := fun i y ↦ by
    let j := finNext i
    rw [advOutputLaw_toReal]
    have hpick : ∀ x : Fin N → Fin Q,
        (bernoulliErrorsPMF N p e2).toReal *
            ((sampleLaw N (P j) x).toReal * (adv j x e2 y).toReal) ≤
          (sampleLaw N (P j) x).toReal *
            ∑ e : Fin N → Bool, (bernoulliErrorsPMF N p e).toReal * (adv j x e y).toReal :=
      fun x ↦ by
        calc (bernoulliErrorsPMF N p e2).toReal *
              ((sampleLaw N (P j) x).toReal * (adv j x e2 y).toReal)
            = (sampleLaw N (P j) x).toReal *
                ((bernoulliErrorsPMF N p e2).toReal * (adv j x e2 y).toReal) := by ring
          _ ≤ (sampleLaw N (P j) x).toReal *
                ∑ e : Fin N → Bool, (bernoulliErrorsPMF N p e).toReal * (adv j x e y).toReal :=
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum
                  (f := fun e ↦ (bernoulliErrorsPMF N p e).toReal * (adv j x e y).toReal)
                  (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                  (Finset.mem_univ e2)) ENNReal.toReal_nonneg
    have hsum_x : ∑ x : Fin N → Fin Q, (sampleLaw N (P j) x).toReal * (adv j x e2 y).toReal =
        q i y := by
      have hterm : ∀ x : Fin N → Fin Q,
          (sampleLaw N (P j) x).toReal * (adv j x e2 y).toReal =
            ∏ r : Fin N, (P j (x r)).toReal *
              (if r.1 < a then (P i (y r)).toReal else (PMF.pure (x r) (y r)).toReal) :=
        fun x ↦ by
          rw [sampleLaw_apply, ENNReal.toReal_prod]
          change (∏ r : Fin N, (P j (x r)).toReal) * (cyclicHalfAdv hM C a j x e2 y).toReal = _
          rw [cyclicHalfAdv, prodKernelPMF_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          by_cases hr : r.1 < a
          · have ht : e2 r = true := by simp [e2, hr]
            simp [hr, ht, j, finPrev_finNext, P]
          · have hf : e2 r = false := by simp [e2, hr]
            simp [hr, hf]
      simp_rw [hterm]
      rw [← Fintype.prod_sum fun r : Fin N ↦ fun xr : Fin Q ↦
        (P j xr).toReal *
          (if r.1 < a then (P i (y r)).toReal else (PMF.pure xr (y r)).toReal)]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      by_cases hr : r.1 < a
      · simp only [hr, ↓reduceIte]
        rw [← Finset.sum_mul, sum_pmf_toReal_eq_one_noisy (P j), one_mul]
      · simp only [hr, ↓reduceIte]
        rw [Finset.sum_eq_single (y r)]
        · simp [PMF.pure_apply, j]
        · intro xr _ hxr; simp [PMF.pure_apply, hxr.symm]
        · intro hmem; exact absurd (Finset.mem_univ (y r)) hmem
    calc (p : ℝ) ^ a * (1 - (p : ℝ)) ^ b * q i y
        = (bernoulliErrorsPMF N p e2).toReal *
            ∑ x : Fin N → Fin Q, (sampleLaw N (P j) x).toReal * (adv j x e2 y).toReal := by
          rw [he2, hsum_x]
      _ = ∑ x : Fin N → Fin Q, (bernoulliErrorsPMF N p e2).toReal *
            ((sampleLaw N (P j) x).toReal * (adv j x e2 y).toReal) := Finset.mul_sum _ _ _
      _ ≤ ∑ x : Fin N → Fin Q, (sampleLaw N (P j) x).toReal *
            ∑ e : Fin N → Bool, (bernoulliErrorsPMF N p e).toReal * (adv j x e y).toReal :=
          Finset.sum_le_sum fun x _ ↦ hpick x
  have hcond_eq : ∀ m : Fin J,
      1 - ((advOutputLaw N hM (C m) p adv m).bind dec m).toReal =
        ∑ y : Fin N → Fin Q,
          (advOutputLaw N hM (C m) p adv m y).toReal * (1 - (dec y m).toReal) := fun m ↦ by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun y _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ y) (PMF.apply_ne_top _ m)]
    simp_rw [ENNReal.toReal_mul]
    conv_lhs =>
      rw [← sum_pmf_toReal_eq_one_noisy (advOutputLaw N hM (C m) p adv m),
        ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  let mn : ℝ := min ((p : ℝ) ^ b * (1 - (p : ℝ)) ^ a) ((p : ℝ) ^ a * (1 - (p : ℝ)) ^ b)
  have hmn0 : 0 ≤ mn :=
    le_min (mul_nonneg (pow_nonneg p.2.1 b) (pow_nonneg (sub_nonneg.mpr p.2.2) a))
      (mul_nonneg (pow_nonneg p.2.1 a) (pow_nonneg (sub_nonneg.mpr p.2.2) b))
  have hpair : ∀ i : Fin J,
      mn ≤ (1 - ((advOutputLaw N hM (C i) p adv i).bind dec i).toReal) +
        (1 - ((advOutputLaw N hM (C (finNext i)) p adv (finNext i)).bind dec
          (finNext i)).toReal) := fun i ↦ by
    rw [hcond_eq i, hcond_eq (finNext i), ← Finset.sum_add_distrib]
    have hsum_q : mn = ∑ y : Fin N → Fin Q, mn * q i y := by
      rw [← Finset.mul_sum, hq_sum i, mul_one]
    rw [hsum_q]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hne : i ≠ finNext i := (finNext_ne_self hJ i).symm
    have hdec_sum : (dec y i).toReal + (dec y (finNext i)).toReal ≤ 1 := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({i, finNext i} : Finset (Fin J)))
        fun m _ _ ↦ ENNReal.toReal_nonneg (a := dec y m)
      rw [Finset.sum_pair hne] at hle
      exact hle.trans_eq (sum_pmf_toReal_eq_one_noisy (dec y))
    have h1i : 0 ≤ 1 - (dec y i).toReal := by
      linarith [ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (dec y).coe_le_one i)]
    have h1j : 0 ≤ 1 - (dec y (finNext i)).toReal := by
      linarith [ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using (dec y).coe_le_one (finNext i))]
    have hq_nn : 0 ≤ q i y := Finset.prod_nonneg fun _ _ ↦ by
      split_ifs <;> exact ENNReal.toReal_nonneg
    have hA : mn * q i y ≤ (advOutputLaw N hM (C i) p adv i y).toReal :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hq_nn).trans (hq_i i y)
    have hB : mn * q i y ≤ (advOutputLaw N hM (C (finNext i)) p adv (finNext i) y).toReal :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hq_nn).trans (hq_next i y)
    calc mn * q i y
        ≤ (mn * q i y) * ((1 - (dec y i).toReal) + (1 - (dec y (finNext i)).toReal)) :=
          le_mul_of_one_le_right (mul_nonneg hmn0 hq_nn) (by linarith)
      _ ≤ (advOutputLaw N hM (C i) p adv i y).toReal * (1 - (dec y i).toReal) +
            (advOutputLaw N hM (C (finNext i)) p adv (finNext i) y).toReal *
              (1 - (dec y (finNext i)).toReal) := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right hA h1i) (mul_le_mul_of_nonneg_right hB h1j)
  have hshift : ∑ i : Fin J,
      (1 - ((advOutputLaw N hM (C (finNext i)) p adv (finNext i)).bind dec (finNext i)).toReal) =
      ∑ m : Fin J, (1 - ((advOutputLaw N hM (C m) p adv m).bind dec m).toReal) :=
    Equiv.sum_comp (finNextPerm J)
      fun m ↦ 1 - ((advOutputLaw N hM (C m) p adv m).bind dec m).toReal
  have hsum_ge : (J : ℝ) * mn ≤
      2 * ∑ m : Fin J, (1 - ((advOutputLaw N hM (C m) p adv m).bind dec m).toReal) := by
    calc (J : ℝ) * mn = ∑ _i : Fin J, mn := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin J,
            ((1 - ((advOutputLaw N hM (C i) p adv i).bind dec i).toReal) +
              (1 - ((advOutputLaw N hM (C (finNext i)) p adv (finNext i)).bind dec
                (finNext i)).toReal)) :=
          Finset.sum_le_sum fun i _ ↦ hpair i
      _ = 2 * ∑ m : Fin J, (1 - ((advOutputLaw N hM (C m) p adv m).bind dec m).toReal) := by
          rw [Finset.sum_add_distrib, hshift]; ring
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr (by omega)
  have hadv_lb : (1 / 2 : ℝ) * mn ≤ advErrProb hM C dec p adv := by
    rw [advErrProb_def]
    have hdiv := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ (2 * (J : ℝ))⁻¹)
    refine le_trans (le_of_eq ?_) (hdiv.trans_eq ?_)
    · field_simp [hJpos.ne']
    · field_simp [hJpos.ne']
  exact hadv_lb.trans (advErrProb_le_worstCaseAdvErrProb hM C dec p hadv)

/-- Even-`N` adversarial converse (`thm:adversarial_model`, `main.tex:720`):
`(1 / 2) * (p * (1 - p)) ^ (N / 2) ≤ optAdversarialErrProb`. -/
theorem adversarial_converse_even {Q M J N : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hJ : 2 ≤ J) (hN : Even N) (p : I) :
    (1 / 2 : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) ^ (N / 2) ≤
      optAdversarialErrProb Q M J N hM p := by
  have hsub : N - N / 2 = N / 2 := by
    rcases hN with ⟨k, rfl⟩
    omega
  simpa [hsub, mul_pow] using
    adversarial_converse_split (a := N / 2) hQ hM hJ (Nat.div_le_self N 2) p

/-- Paper-exact even-`N` adversarial converse (`thm:adversarial_model`, `main.tex:720`):
`(1 / 2) * (p * (1 - p) / 2) ^ (N / 2) ≤ optAdversarialErrProb`. -/
theorem half_mul_even_le_optAdversarialErrProb {Q M J N : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hJ : 2 ≤ J) (hN : Even N) (p : I) :
    (1 / 2 : ℝ) * (((p : ℝ) * (1 - (p : ℝ))) / 2) ^ (N / 2) ≤
      optAdversarialErrProb Q M J N hM p := by
  have hdiv : ((p : ℝ) * (1 - (p : ℝ))) / 2 ≤ (p : ℝ) * (1 - (p : ℝ)) :=
    half_le_self (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2))
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)) (by norm_num))
      hdiv (N / 2)) (by norm_num)).trans (adversarial_converse_even hQ hM hJ hN p)

/-- Sharp all-`N` adversarial converse repair (`thm:adversarial_model`, Erratum 2): for every
`N : ℕ`, `(1 / 2) * ((p * (1 - p)) / 2) ^ ((N + 1) / 2) ≤ optAdversarialErrProb`. -/
theorem adversarial_converse_general {Q M J N : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hJ : 2 ≤ J) (p : I) :
    (1 / 2 : ℝ) * (((p : ℝ) * (1 - (p : ℝ))) / 2) ^ ((N + 1) / 2) ≤
      optAdversarialErrProb Q M J N hM p := by
  have hsplit := adversarial_converse_split (a := N / 2) hQ hM hJ (Nat.div_le_self N 2) p
  have hsub : N - N / 2 = (N + 1) / 2 := by omega
  have hle : N / 2 ≤ (N + 1) / 2 := by omega
  have hp1 : (1 - (p : ℝ)) ^ ((N + 1) / 2) ≤ (1 - (p : ℝ)) ^ (N / 2) :=
    pow_le_pow_of_le_one (sub_nonneg.mpr p.2.2) (by linarith [p.2.1]) hle
  have hp2 : (p : ℝ) ^ ((N + 1) / 2) ≤ (p : ℝ) ^ (N / 2) :=
    pow_le_pow_of_le_one p.2.1 p.2.2 hle
  have hmin : ((p : ℝ) * (1 - (p : ℝ))) ^ ((N + 1) / 2) ≤
      min ((p : ℝ) ^ (N - N / 2) * (1 - (p : ℝ)) ^ (N / 2))
        ((p : ℝ) ^ (N / 2) * (1 - (p : ℝ)) ^ (N - N / 2)) := by
    rw [hsub, mul_pow]
    exact le_min
      (mul_le_mul_of_nonneg_left hp1 (pow_nonneg p.2.1 _))
      (mul_le_mul_of_nonneg_right hp2 (pow_nonneg (sub_nonneg.mpr p.2.2) _))
  have hdiv : ((p : ℝ) * (1 - (p : ℝ))) / 2 ≤ (p : ℝ) * (1 - (p : ℝ)) :=
    half_le_self (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2))
  have hpow : (((p : ℝ) * (1 - (p : ℝ))) / 2) ^ ((N + 1) / 2) ≤
      ((p : ℝ) * (1 - (p : ℝ))) ^ ((N + 1) / 2) :=
    pow_le_pow_left₀ (div_nonneg (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)) (by norm_num)) hdiv _
  exact (mul_le_mul_of_nonneg_left (hpow.trans hmin) (by norm_num)).trans hsplit

/-- Even-`N` non-asymptotic Theorem `thm:adversarial_model` (`main.tex:717-724`). -/
theorem adversarial_nonAsymp_bounds_even {Q M J N : ℕ}
    (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 4 ≤ J) (hN : Even N) (p : I) :
    max ((1 / 2 : ℝ) * (((p : ℝ) * (1 - (p : ℝ))) / 2) ^ (N / 2))
          ((1 / 4 : ℝ) * ((separationK2 Q M J : ℝ) / M) ^ N) ≤
        optAdversarialErrProb Q M J N hM p ∧
      optAdversarialErrProb Q M J N hM p ≤ optAdversarialErrProbNoMultiset Q M J N hM p ∧
      optAdversarialErrProbNoMultiset Q M J N hM p ≤
        (N + 1 : ℝ) * 4 ^ N * (M.choose (separationK1 Q M J) : ℝ) *
          (max (Real.sqrt (p : ℝ)) ((separationK1 Q M J : ℝ) / M)) ^ N := by
  have hQ : 0 < Q := lt_of_lt_of_le hM hMQ
  refine ⟨max_le (half_mul_even_le_optAdversarialErrProb hQ hM (by omega) hN p) ?_,
    optAdversarialErrProb_le_optAdversarialErrProbNoMultiset hMQ hM (by omega) p,
    optAdversarialErrProbNoMultiset_le_adversarial_bound hMQ hM (by omega) p⟩
  exact (quarter_mul_separationK2_pow_le_optNoiselessErrProb hQ hM hJ).trans
    (optNoiselessErrProb_le_optAdversarialErrProb hQ hM (by omega) p)

/-- Sharp all-`N` non-asymptotic Theorem `thm:adversarial_model` (`main.tex:717-724`, Erratum 2
repair with exponent `(N + 1) / 2`). -/
theorem adversarial_nonAsymp_bounds {Q M J N : ℕ}
    (hMQ : M ≤ Q) (hM : 0 < M) (hJ : 4 ≤ J) (p : I) :
    max ((1 / 2 : ℝ) * (((p : ℝ) * (1 - (p : ℝ))) / 2) ^ ((N + 1) / 2))
          ((1 / 4 : ℝ) * ((separationK2 Q M J : ℝ) / M) ^ N) ≤
        optAdversarialErrProb Q M J N hM p ∧
      optAdversarialErrProb Q M J N hM p ≤ optAdversarialErrProbNoMultiset Q M J N hM p ∧
      optAdversarialErrProbNoMultiset Q M J N hM p ≤
        (N + 1 : ℝ) * 4 ^ N * (M.choose (separationK1 Q M J) : ℝ) *
          (max (Real.sqrt (p : ℝ)) ((separationK1 Q M J : ℝ) / M)) ^ N := by
  have hQ : 0 < Q := lt_of_lt_of_le hM hMQ
  refine ⟨max_le (adversarial_converse_general hQ hM (by omega) p) ?_,
    optAdversarialErrProb_le_optAdversarialErrProbNoMultiset hMQ hM (by omega) p,
    optAdversarialErrProbNoMultiset_le_adversarial_bound hMQ hM (by omega) p⟩
  exact (quarter_mul_separationK2_pow_le_optNoiselessErrProb hQ hM hJ).trans
    (optNoiselessErrProb_le_optAdversarialErrProb hQ hM (by omega) p)

private lemma disjoint_codebook_8_2_4_err_le (k : ℕ) (p : I) :
    optAdversarialErrProb 8 2 4 (2 * k + 1) (by decide) p ≤
      ((2 * k + 1).choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) := by
  classical
  let A : Fin 4 → {s : Finset (Fin 8) // s.card = 2}
    | ⟨0, _⟩ => ⟨{0, 1}, by decide⟩
    | ⟨1, _⟩ => ⟨{2, 3}, by decide⟩
    | ⟨2, _⟩ => ⟨{4, 5}, by decide⟩
    | ⟨3, _⟩ => ⟨{6, 7}, by decide⟩
  let C : OuterCodebook 8 2 4 := outerCodebookOfFinsets A
  have hC_free : IsMultisetFree C := isMultisetFree_outerCodebookOfFinsets A
  have hC_inter : ∀ i j : Fin 4, i ≠ j → codewordInterCard (C i) (C j) ≤ 0 := by
    intro i j hij
    rw [codewordInterCard_outerCodebookOfFinsets]
    fin_cases i <;> fin_cases j <;> simp_all [A]
  let N := 2 * k + 1
  let d := maxMultiplicityOverlapDecoder (N := N) (by decide : 0 < 4) C
  let b : ℝ := (N.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1)
  have hbound : ∀ adv, IsAdversarialStrategy adv →
      advErrProb (by decide : 0 < 2) C (detDecoder d) p adv ≤ b := fun adv hadv ↦ by
    have hcond : ∀ i : Fin 4,
        1 - ((advOutputLaw N (by decide : 0 < 2) (C i) p adv i).bind (detDecoder d) i).toReal ≤
          b := fun i ↦ by
      let P := singleSamplePMF (C i).1 (C i).2 (by decide : 0 < 2)
      have hgood : ∀ (x : Fin N → Fin 8) (e : Fin N → Bool) (y : Fin N → Fin 8),
          (∀ r, x r ∈ (C i).1) → (∀ r, e r = false → y r = x r) →
          ¬ k + 1 ≤ errMaskCount e → d y = i := fun x e y hx hy hnot ↦ by
        have htop0 : topKSampleCount x 0 = 0 := by
          rw [topKSampleCount_def]
          exact Nat.eq_zero_of_le_zero <| Finset.sup_le fun U hU ↦ by
            have hU0 : U = ∅ :=
              Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Finset.mem_filter.mp hU).2)
            simp [hU0]
        exact adversarial_decoding_success (by decide : 0 < 4) C hC_free hC_inter i x hx e y hy
          (by rw [htop0]; dsimp only [N]; omega)
      have h1 := adv_detDecoder_condErr_le (by decide : 0 < 2) (C i) p adv hadv d i
        (fun _ e ↦ k + 1 ≤ errMaskCount e) hgood
      have h2 :
          (∑ x : Fin N → Fin 8, ∑ e : Fin N → Bool,
            if k + 1 ≤ errMaskCount e then
              (sampleLaw N P x).toReal * (bernoulliErrorsPMF N p e).toReal
            else 0) =
            (∑ x : Fin N → Fin 8, (sampleLaw N P x).toReal) *
              (∑ e : Fin N → Bool with k + 1 ≤ errMaskCount e,
                (bernoulliErrorsPMF N p e).toReal) := by
        have hite : ∀ (x : Fin N → Fin 8) (e : Fin N → Bool),
            (if k + 1 ≤ errMaskCount e then
              (sampleLaw N P x).toReal * (bernoulliErrorsPMF N p e).toReal
            else 0) =
              (sampleLaw N P x).toReal *
                (if k + 1 ≤ errMaskCount e then (bernoulliErrorsPMF N p e).toReal else 0) :=
          fun x e ↦ by split_ifs <;> ring
        simp_rw [hite, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_filter]
      calc 1 - ((advOutputLaw N (by decide) (C i) p adv i).bind (detDecoder d) i).toReal
          ≤ (∑ x : Fin N → Fin 8, (sampleLaw N P x).toReal) *
              (∑ e : Fin N → Bool with k + 1 ≤ errMaskCount e,
                (bernoulliErrorsPMF N p e).toReal) := h1.trans_eq h2
        _ = ∑ e : Fin N → Bool with k + 1 ≤ errMaskCount e, (bernoulliErrorsPMF N p e).toReal := by
            rw [sum_pmf_toReal_eq_one_noisy (sampleLaw N P), one_mul]
        _ ≤ b := bernoulliErrorsPMF_errMaskCount_ge_le N p (k + 1)
    rw [advErrProb_def]
    have hsum : ∑ i : Fin 4,
        (1 - ((advOutputLaw N (by decide) (C i) p adv i).bind (detDecoder d) i).toReal) ≤
        (4 : ℝ) * b :=
      (Finset.sum_le_sum fun i _ ↦ hcond i).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num)
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  exact (optAdversarialErrProb_le_worstCaseAdvErrProb (by decide : 0 < 2) p C (detDecoder d)).trans
    (worstCaseAdvErrProb_le_of_forall (by decide) C (detDecoder d) p hbound)

/-- Concrete Erratum 2 counterexample (`thm:adversarial_model`, `main.tex:720`): at
`(Q, M, J, N) = (8, 2, 4, 1)` and `p = 1 / 100`, the unadjusted `N / 2` real-exponent converse
fails strictly: `optAdversarialErrProb < (1 / 2) * (p * (1 - p) / 2) ^ (1 / 2)`. -/
theorem counterexample_adversarial_odd_N :
    let p : I := ⟨1 / 100, by norm_num, by norm_num⟩
    optAdversarialErrProb 8 2 4 1 (by decide) p <
      (1 / 2 : ℝ) * (((p : ℝ) * (1 - (p : ℝ))) / 2) ^ ((1 : ℝ) / 2) := by
  intro p
  have herr : optAdversarialErrProb 8 2 4 1 (by decide) p ≤ (1 / 100 : ℝ) :=
    (disjoint_codebook_8_2_4_err_le 0 p).trans_eq (by simp [p])
  have hrhs : (1 / 100 : ℝ) <
      (1 / 2 : ℝ) * (((p : ℝ) * (1 - (p : ℝ))) / 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : ((1 / 50 : ℝ)) ^ 2 < ((p : ℝ) * (1 - (p : ℝ))) / 2 := by
      change (1 / 50 : ℝ) ^ 2 < ((1 / 100 : ℝ) * (1 - 1 / 100)) / 2
      norm_num
    have hlt := Real.lt_sqrt_of_sq_lt hsq
    linarith
  exact herr.trans_lt hrhs

/-- Infinite odd-`N` Erratum 2 counterexample family (`thm:adversarial_model`, `main.tex:720`):
for every `k : ℕ` (`N = 2 * k + 1`), there exist `Q, M, J, p` (`0 < Q`, `0 < M`, `4 ≤ J`, `M ≤ Q`)
such that `optAdversarialErrProb Q M J (2 * k + 1) hM p` is strictly less than the paper's
unadjusted `(1 / 2) * (p * (1 - p) / 2) ^ ((2 * k + 1 : ℝ) / 2)`. -/
theorem counterexample_adversarial_odd_N_family (k : ℕ) :
    ∃ (Q M J : ℕ) (hM : 0 < M) (p : I),
      0 < Q ∧ 4 ≤ J ∧ M ≤ Q ∧
        optAdversarialErrProb Q M J (2 * k + 1) hM p <
          (1 / 2 : ℝ) * (((p : ℝ) * (1 - (p : ℝ))) / 2) ^ ((2 * k + 1 : ℝ) / 2) := by
  let r : ℝ := (1 : ℝ) / 2 ^ (4 * k + 4)
  have hr_pos : 0 < r := by positivity
  have hr2_le : r ^ 2 ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (8 * k + 8) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp [r]; rw [div_pow, one_pow, ← pow_mul]
    rw [show (4 * k + 4) * 2 = 8 * k + 8 by ring]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  let p : I := ⟨r ^ 2, sq_nonneg r, hr2_le.trans (by norm_num)⟩
  refine ⟨8, 2, 4, by decide, p, by decide, by decide, by decide, ?_⟩
  have herr_le : optAdversarialErrProb 8 2 4 (2 * k + 1) (by decide) p ≤
      (2 : ℝ) ^ (2 * k + 1) * r ^ (2 * k + 2) := by
    have h1 := disjoint_codebook_8_2_4_err_le k p
    have hch : (((2 * k + 1).choose (k + 1)) : ℝ) ≤ (2 : ℝ) ^ (2 * k + 1) := by
      exact_mod_cast Nat.choose_le_two_pow (2 * k + 1) (k + 1)
    have hp_pow : (p : ℝ) ^ (k + 1) = r ^ (2 * k + 2) := by
      change (r ^ 2) ^ (k + 1) = r ^ (2 * k + 2)
      rw [← pow_mul]; ring_nf
    exact h1.trans (mul_le_mul_of_nonneg_right hch (by positivity) |>.trans_eq (by rw [hp_pow]))
  have hrhs_ge : (1 / 2 : ℝ) * (r / 2) ^ (2 * k + 1) ≤
      (1 / 2 : ℝ) * (((p : ℝ) * (1 - (p : ℝ))) / 2) ^ ((2 * k + 1 : ℝ) / 2) := by
    have hbase : (r / 2) ^ 2 ≤ (p : ℝ) * (1 - (p : ℝ)) / 2 := by
      change (r / 2) ^ 2 ≤ r ^ 2 * (1 - r ^ 2) / 2
      have h1m : (1 / 2 : ℝ) ≤ 1 - r ^ 2 := by linarith [hr2_le]
      nlinarith [sq_nonneg r]
    have hlhs : (r / 2) ^ (2 * k + 1) = ((r / 2) ^ 2) ^ ((2 * k + 1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (r / 2) (2 * k + 1), ← Real.rpow_natCast (r / 2) 2,
        ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sq_nonneg _) hbase (by positivity)) (by norm_num)
  have hstrict : (2 : ℝ) ^ (2 * k + 1) * r ^ (2 * k + 2) < (1 / 2 : ℝ) * (r / 2) ^ (2 * k + 1) := by
    have hr_lt : (2 : ℝ) ^ (4 * k + 3) * r < 1 := by
      dsimp [r]
      rw [mul_div_assoc', mul_one, div_lt_one (by positivity)]
      exact pow_lt_pow_right₀ (by norm_num) (by omega)
    have hrew1 : (2 : ℝ) ^ (2 * k + 1) * r ^ (2 * k + 2) =
        ((2 : ℝ) ^ (4 * k + 3) * r) * (r ^ (2 * k + 1) / (2 : ℝ) ^ (2 * k + 2)) := by
      have hpow : (2 : ℝ) ^ (4 * k + 3) / (2 : ℝ) ^ (2 * k + 2) = (2 : ℝ) ^ (2 * k + 1) := by
        rw [div_eq_iff (by positivity), ← pow_add, show 2 * k + 1 + (2 * k + 2) = 4 * k + 3 by ring]
      have hrsucc : r ^ (2 * k + 2) = r * r ^ (2 * k + 1) := by rw [pow_succ']
      calc (2 : ℝ) ^ (2 * k + 1) * r ^ (2 * k + 2)
          = (2 : ℝ) ^ (2 * k + 1) * (r * r ^ (2 * k + 1)) := by rw [hrsucc]
        _ = ((2 : ℝ) ^ (4 * k + 3) / (2 : ℝ) ^ (2 * k + 2)) * (r * r ^ (2 * k + 1)) := by
            rw [hpow]
        _ = ((2 : ℝ) ^ (4 * k + 3) * r) * (r ^ (2 * k + 1) / (2 : ℝ) ^ (2 * k + 2)) := by ring
    have hrew2 : (1 / 2 : ℝ) * (r / 2) ^ (2 * k + 1) = r ^ (2 * k + 1) / (2 : ℝ) ^ (2 * k + 2) := by
      rw [div_pow, pow_succ']; ring
    rw [hrew1, hrew2]
    exact mul_lt_of_lt_one_left (div_pos (pow_pos hr_pos _) (by positivity)) hr_lt
  exact (herr_le.trans_lt hstrict).trans_le hrhs_ge

end AdversarialConverse

/-! ### 3. Asymptotic Adversarial Error Exponent (`cor:adv_exponent`) -/

section AdversarialExponent

private lemma eventually_Q_J_N_scaling_adv {α cN : ℝ} {Q J N : ℕ → ℕ}
    (hα : 1 < α) (hcN : 0 < cN)
    (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M) / Real.log M) atTop (𝓝 α))
    (hJ_hi : Tendsto (fun M : ℕ ↦ Real.log (J M) / Real.log M) atTop atTop) :
    ∀ᶠ M : ℕ in atTop, M ≤ Q M ∧ 4 ≤ J M ∧ 1 ≤ N M := by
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
  have hMQ_ev : ∀ᶠ M : ℕ in atTop, M ≤ Q M := by
    filter_upwards [eventually_ge_atTop 1, hQ_rpow_lo] with M hM1 hpow
    have hM1R : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have hMp : (M : ℝ) ≤ (M : ℝ) ^ ((1 + α) / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hM1R (by linarith : (1 : ℝ) ≤ (1 + α) / 2)
    exact_mod_cast hMp.trans hpow
  have hJ_ev : ∀ᶠ M : ℕ in atTop, 4 ≤ J M := by
    filter_upwards [eventually_ge_atTop 2,
      hJ_hi.eventually_ge_atTop (Real.log 4 / Real.log 2 + 1)] with M hM2 hJM
    have hlogM_pos := Real.log_pos (by exact_mod_cast hM2 : (1 : ℝ) < M)
    have hlog_le : Real.log 4 ≤ (Real.log 4 / Real.log 2) * Real.log M := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num))]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by exact_mod_cast hM2))
        (Real.log_nonneg (by norm_num))
    have hlog4 : Real.log 4 < Real.log (J M) := by nlinarith [(le_div_iff₀ hlogM_pos).mp hJM]
    by_contra hlt
    rcases Nat.eq_zero_or_pos (J M) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero] at hlog4
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
    · exact absurd (Real.log_le_log (by exact_mod_cast hpos : (0 : ℝ) < J M)
        (by exact_mod_cast (by omega : J M ≤ 4))) (not_le.mpr hlog4)
  have hN_ev : ∀ᶠ M : ℕ in atTop, 1 ≤ N M := by
    have hN_atTop : Tendsto (fun M : ℕ ↦ (N M : ℝ)) atTop atTop :=
      tendsto_atTop_mono' atTop hN (tendsto_natCast_atTop_atTop.const_mul_atTop hcN)
    filter_upwards [hN_atTop.eventually_ge_atTop 1] with M hM1
    exact_mod_cast hM1
  filter_upwards [hMQ_ev, hJ_ev, hN_ev] with M hMQ hJ4 hN1
  exact ⟨hMQ, hJ4, hN1⟩

private lemma adversarial_exponent_helpers {cN : ℝ} {N : ℕ → ℕ} {p : ℕ → I}
    (hcN : 0 < cN) (hN : ∀ᶠ M : ℕ in atTop, cN * M ≤ N M)
    (hp_pos : ∀ᶠ M : ℕ in atTop, 0 < (p M : ℝ))
    (hp_lim : Tendsto (fun M : ℕ ↦ (p M : ℝ)) atTop (𝓝 0)) :
    (∀ᶠ M : ℕ in atTop, 0 < Real.sqrt (p M : ℝ)) ∧
      Tendsto (fun M : ℕ ↦ Real.sqrt (p M : ℝ)) atTop (𝓝 0) ∧
      (∀ᶠ M : ℕ in atTop,
        0 < ((p M : ℝ) * (1 - (p M : ℝ)) / 2) ^ ((N M + 1 : ℝ) / (2 * (N M : ℝ)))) ∧
      Tendsto (fun M : ℕ ↦
        Real.log (1 / ((p M : ℝ) * (1 - (p M : ℝ)) / 2) ^ ((N M + 1 : ℝ) / (2 * (N M : ℝ)))) /
          Real.log (1 / Real.sqrt (p M : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun M : ℕ ↦
        Real.log (1 / Real.sqrt (p M : ℝ)) / Real.log (1 / Real.sqrt (p M : ℝ)))
        atTop (𝓝 1) := by
  have hN_atTop : Tendsto (fun M : ℕ ↦ (N M : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hN (tendsto_natCast_atTop_atTop.const_mul_atTop hcN)
  have heff_pos : ∀ᶠ M : ℕ in atTop, 0 < Real.sqrt (p M : ℝ) :=
    hp_pos.mono fun _ hp ↦ Real.sqrt_pos.mpr hp
  have heff_lim : Tendsto (fun M : ℕ ↦ Real.sqrt (p M : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto).comp hp_lim
  have hsqrt_inv : Tendsto (fun M : ℕ ↦ 1 / Real.sqrt (p M : ℝ)) atTop atTop := by
    have ht : Tendsto (fun M : ℕ ↦ (Real.sqrt (p M : ℝ))⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨heff_lim, heff_pos⟩)
    exact ht.congr' (Eventually.of_forall fun M ↦ (one_div _).symm)
  have hp_inv : Tendsto (fun M : ℕ ↦ 1 / (p M : ℝ)) atTop atTop := by
    have ht : Tendsto (fun M : ℕ ↦ ((p M : ℝ))⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hp_lim, hp_pos⟩)
    exact ht.congr' (Eventually.of_forall fun M ↦ (one_div _).symm)
  have hlogp_atTop : Tendsto (fun M : ℕ ↦ Real.log (1 / (p M : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hp_inv
  have hconv_pos : ∀ᶠ M : ℕ in atTop,
      0 < ((p M : ℝ) * (1 - (p M : ℝ)) / 2) ^ ((N M + 1 : ℝ) / (2 * (N M : ℝ))) := by
    filter_upwards [hp_pos, hp_lim.eventually (Iio_mem_nhds one_pos)] with M hpp hplt
    exact Real.rpow_pos_of_pos (div_pos (mul_pos hpp (sub_pos.mpr hplt)) (by norm_num)) _
  have hconv_lim : Tendsto (fun M : ℕ ↦
      Real.log (1 / ((p M : ℝ) * (1 - (p M : ℝ)) / 2) ^ ((N M + 1 : ℝ) / (2 * (N M : ℝ)))) /
        Real.log (1 / Real.sqrt (p M : ℝ))) atTop (𝓝 1) := by
    have hratio_N : Tendsto (fun M : ℕ ↦ (N M + 1 : ℝ) / (N M : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun M : ℕ ↦ (1 : ℝ) + 1 / (N M : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hN_atTop)
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hN_atTop.eventually_gt_atTop 0] with M hNpos
      field_simp [hNpos.ne']
    have hlog2_lim :
        Tendsto (fun M : ℕ ↦ Real.log (2 / (1 - (p M : ℝ)))) atTop (𝓝 (Real.log 2)) := by
      have hdiv : Tendsto (fun M : ℕ ↦ 2 / (1 - (p M : ℝ))) atTop (𝓝 (2 / (1 - 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.sub hp_lim) (by norm_num)
      rw [sub_zero, div_one] at hdiv
      exact (Real.continuousAt_log (by norm_num)).tendsto.comp hdiv
    have hlog2_div : Tendsto (fun M : ℕ ↦
        Real.log (2 / (1 - (p M : ℝ))) / Real.log (1 / (p M : ℝ))) atTop (𝓝 0) :=
      hlog2_lim.div_atTop hlogp_atTop
    have hprod : Tendsto (fun M : ℕ ↦
        ((N M + 1 : ℝ) / (N M : ℝ)) *
          (1 + Real.log (2 / (1 - (p M : ℝ))) / Real.log (1 / (p M : ℝ))))
        atTop (𝓝 (1 * (1 + 0))) :=
      hratio_N.mul (tendsto_const_nhds.add hlog2_div)
    rw [add_zero, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hp_pos, hp_lim.eventually (Iio_mem_nhds one_pos),
      hN_atTop.eventually_gt_atTop 0, hlogp_atTop.eventually_gt_atTop 0]
      with M hpp hplt hNpos hlogp
    have hy : 0 < (p M : ℝ) * (1 - (p M : ℝ)) / 2 :=
      div_pos (mul_pos hpp (sub_pos.mpr hplt)) (by norm_num)
    have hlog_num :
        Real.log (1 / ((p M : ℝ) * (1 - (p M : ℝ)) / 2) ^ ((N M + 1 : ℝ) / (2 * (N M : ℝ)))) =
          ((N M + 1 : ℝ) / (2 * (N M : ℝ))) *
            (Real.log (1 / (p M : ℝ)) + Real.log (2 / (1 - (p M : ℝ)))) := by
      have hinv_eq : ((p M : ℝ) * (1 - (p M : ℝ)) / 2)⁻¹ =
          (1 / (p M : ℝ)) * (2 / (1 - (p M : ℝ))) := by
        field_simp [hpp.ne', (sub_pos.mpr hplt).ne']
      rw [one_div, Real.log_inv, Real.log_rpow hy, ← mul_neg, ← Real.log_inv,
        hinv_eq, Real.log_mul (by positivity) (div_pos (by norm_num) (sub_pos.mpr hplt)).ne']
    have hlog_den :
        Real.log (1 / Real.sqrt (p M : ℝ)) = (1 / 2 : ℝ) * Real.log (1 / (p M : ℝ)) := by
      rw [one_div, Real.log_inv, Real.sqrt_eq_rpow, Real.log_rpow hpp, ← mul_neg,
        ← Real.log_inv, ← one_div]
    rw [hlog_num, hlog_den]
    field_simp [hNpos.ne', hlogp.ne']
  have hach_lim : Tendsto (fun M : ℕ ↦
      Real.log (1 / Real.sqrt (p M : ℝ)) / Real.log (1 / Real.sqrt (p M : ℝ))) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Real.tendsto_log_atTop.comp hsqrt_inv).eventually_gt_atTop 0] with M hlog
    exact (div_self hlog.ne').symm
  exact ⟨heff_pos, heff_lim, hconv_pos, hconv_lim, hach_lim⟩

private lemma adv_conv_squeeze_step {Q M J N : ℕ} {p : I} {P : ℝ}
    (hpp : 0 < (p : ℝ)) (hplt : (p : ℝ) < 1) (hN1 : 1 ≤ N)
    (hlo : max ((1 / 2 : ℝ) * (((p : ℝ) * (1 - (p : ℝ))) / 2) ^ ((N + 1) / 2))
      ((1 / 4 : ℝ) * ((separationK2 Q M J : ℝ) / M) ^ N) ≤ P) :
    (1 / 4 : ℝ) * (max (((p : ℝ) * (1 - (p : ℝ)) / 2) ^ ((N + 1 : ℝ) / (2 * (N : ℝ))))
      ((separationK2 Q M J : ℝ) / M)) ^ N ≤ P := by
  let y : ℝ := (p : ℝ) * (1 - (p : ℝ)) / 2
  let conv : ℝ := y ^ ((N + 1 : ℝ) / (2 * (N : ℝ)))
  have hy0 : 0 < y := div_pos (mul_pos hpp (sub_pos.mpr hplt)) (by norm_num)
  have hy1 : y ≤ 1 := by
    have h1 : (p : ℝ) * (1 - (p : ℝ)) ≤ 1 :=
      (mul_le_mul p.2.2 (sub_le_self 1 p.2.1) (sub_nonneg.mpr p.2.2) zero_le_one).trans_eq
        (one_mul 1)
    dsimp only [y]; linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hconv_pow : conv ^ N ≤ y ^ ((N + 1) / 2) := by
    dsimp [conv]
    rw [← Real.rpow_natCast _ N, ← Real.rpow_mul hy0.le,
      show ((N + 1 : ℝ) / (2 * (N : ℝ))) * (N : ℝ) = (N + 1 : ℝ) / 2 by
        field_simp [hNpos.ne'],
      ← Real.rpow_natCast y ((N + 1) / 2)]
    refine Real.rpow_le_rpow_of_exponent_ge hy0 hy1 ?_
    have h2le : 2 * ((N + 1) / 2) ≤ N + 1 := Nat.mul_div_le (N + 1) 2
    have h2leR : (2 : ℝ) * (((N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast h2le
    linarith
  rcases le_total conv ((separationK2 Q M J : ℝ) / M) with hle | hle
  · rw [max_eq_right hle]
    exact (le_max_right _ _).trans hlo
  · rw [max_eq_left hle]
    have hquarter : (1 / 4 : ℝ) * conv ^ N ≤ (1 / 2 : ℝ) * y ^ ((N + 1) / 2) :=
      mul_le_mul (by norm_num) hconv_pow (by positivity) (by positivity)
    exact hquarter.trans ((le_max_left _ _).trans hlo)

private lemma adv_ach_squeeze_step {Q M J N : ℕ} {p : I} {P : ℝ}
    (hN1 : 1 ≤ N)
    (hP : P ≤ (N + 1 : ℝ) * 4 ^ N * (M.choose (separationK1 Q M J) : ℝ) *
      (max (Real.sqrt (p : ℝ)) ((separationK1 Q M J : ℝ) / M)) ^ N) :
    P ≤ (N : ℝ) ^ 1 * (2 : ℝ) ^ M * (8 : ℝ) ^ N *
      (max (Real.sqrt (p : ℝ)) ((separationK1 Q M J : ℝ) / M)) ^ ((N : ℝ) - 0) := by
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNp1 : (N + 1 : ℝ) ≤ 2 * (N : ℝ) := by linarith
  have hch : (M.choose (separationK1 Q M J) : ℝ) ≤ (2 : ℝ) ^ M := by
    exact_mod_cast Nat.choose_le_two_pow M _
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN1)
  have hbase : 2 * (4 : ℝ) ^ N ≤ (8 : ℝ) ^ N := calc
    2 * (4 : ℝ) ^ N ≤ (2 : ℝ) ^ N * (4 : ℝ) ^ N := mul_le_mul_of_nonneg_right hpow2 (by positivity)
    _ = (8 : ℝ) ^ N := by rw [← mul_pow]; norm_num
  have hpre : (N + 1 : ℝ) * 4 ^ N * (M.choose (separationK1 Q M J) : ℝ) ≤
      (N : ℝ) ^ 1 * (2 : ℝ) ^ M * (8 : ℝ) ^ N := by
    rw [pow_one]
    calc (N + 1 : ℝ) * 4 ^ N * (M.choose (separationK1 Q M J) : ℝ)
        ≤ (2 * (N : ℝ)) * 4 ^ N * (2 : ℝ) ^ M :=
          mul_le_mul (mul_le_mul_of_nonneg_right hNp1 (by positivity)) hch
            (by positivity) (by positivity)
      _ = (N : ℝ) * (2 : ℝ) ^ M * (2 * 4 ^ N) := by ring
      _ ≤ (N : ℝ) * (2 : ℝ) ^ M * (8 : ℝ) ^ N := mul_le_mul_of_nonneg_left hbase (by positivity)
  refine (hP.trans (mul_le_mul_of_nonneg_right hpre (by positivity))).trans_eq ?_
  simp only [sub_zero, Real.rpow_natCast]

/-- Corollary `cor:adv_exponent` (`main.tex:772-796`) for general outer codes:
when `1 < α`, `0 < c`, `0 < cN` with `cN * M ≤ N M` eventually, `log (Q M) / log M → α`,
`exp (M ^ (2 - α + c)) ≤ J M` eventually, `log (J M) / log M → ∞`,
`log (J M) / (M * log M) → 0`, and `p M → 0` with `0 < (p M : ℝ)` eventually, the normalized
adversarial exponent against `N M * log (min (1 / sqrt (p M)) (M * log M / log (J M)))`
converges to `1`. -/
theorem tendsto_lowRate_adversarial_exponent {α c cN : ℝ} {Q J N : ℕ → ℕ} {p : ℕ → I}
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
        Real.log (1 / optAdversarialErrProb (Q M) M (J M) (N M) hM (p M)) /
          ((N M : ℝ) *
            Real.log (min (1 / Real.sqrt (p M : ℝ))
              ((M : ℝ) * Real.log M / Real.log (J M))))
      else 0) atTop (𝓝 1) := by
  have hMJN := eventually_Q_J_N_scaling_adv hα hcN hN hQ hJ_hi
  obtain ⟨heff_pos, heff_lim, hconv_pos, hconv_lim, hach_lim⟩ :=
    adversarial_exponent_helpers hcN hN hp_pos hp_lim
  refine tendsto_lowRate_noisy_squeeze hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub
    heff_pos heff_lim (C_pre := 2) (C_base := 8) (d_poly := 1) (by norm_num) (by norm_num)
    (Eventually.of_forall fun _ ↦ le_rfl) (by simp)
    hconv_pos hconv_lim heff_pos hach_lim
    (fun M hM ↦ optAdversarialErrProb (Q M) M (J M) (N M) hM (p M)) ?_ ?_
  · filter_upwards [hMJN, hp_pos, hp_lim.eventually (Iio_mem_nhds one_pos)]
      with M ⟨hMQ, hJ4, hN1⟩ hpp hplt hM
    exact adv_conv_squeeze_step hpp hplt hN1
      (adversarial_nonAsymp_bounds (N := N M) hMQ hM hJ4 (p M)).1
  · filter_upwards [hMJN] with M ⟨hMQ, hJ4, hN1⟩ hM
    have hnb := adversarial_nonAsymp_bounds (N := N M) hMQ hM hJ4 (p M)
    exact adv_ach_squeeze_step hN1 (hnb.2.1.trans hnb.2.2)

/-- Multiset-free companion to Corollary `cor:adv_exponent` (`main.tex:772-796`). -/
theorem tendsto_lowRate_adversarialNoMultiset_exponent {α c cN : ℝ} {Q J N : ℕ → ℕ} {p : ℕ → I}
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
        Real.log (1 / optAdversarialErrProbNoMultiset (Q M) M (J M) (N M) hM (p M)) /
          ((N M : ℝ) *
            Real.log (min (1 / Real.sqrt (p M : ℝ))
              ((M : ℝ) * Real.log M / Real.log (J M))))
      else 0) atTop (𝓝 1) := by
  have hMJN := eventually_Q_J_N_scaling_adv hα hcN hN hQ hJ_hi
  obtain ⟨heff_pos, heff_lim, hconv_pos, hconv_lim, hach_lim⟩ :=
    adversarial_exponent_helpers hcN hN hp_pos hp_lim
  refine tendsto_lowRate_noisy_squeeze hα hc hcN hN hQ hJ_lo hJ_hi hJ_sub
    heff_pos heff_lim (C_pre := 2) (C_base := 8) (d_poly := 1) (by norm_num) (by norm_num)
    (Eventually.of_forall fun _ ↦ le_rfl) (by simp)
    hconv_pos hconv_lim heff_pos hach_lim
    (fun M hM ↦ optAdversarialErrProbNoMultiset (Q M) M (J M) (N M) hM (p M)) ?_ ?_
  · filter_upwards [hMJN, hp_pos, hp_lim.eventually (Iio_mem_nhds one_pos)]
      with M ⟨hMQ, hJ4, hN1⟩ hpp hplt hM
    have hnb := adversarial_nonAsymp_bounds (N := N M) hMQ hM hJ4 (p M)
    exact adv_conv_squeeze_step hpp hplt hN1 (hnb.1.trans hnb.2.1)
  · filter_upwards [hMJN] with M ⟨hMQ, hJ4, hN1⟩ hM
    exact adv_ach_squeeze_step hN1
      (optAdversarialErrProbNoMultiset_le_adversarial_bound (N := N M) hMQ hM
        (by omega : 1 ≤ J M) (p M))

end AdversarialExponent

end Papers.arxiv_2409_01223
