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
public import Papers.arxiv_2409_01223.GenieConverse
public import PaperLib.Probability.Concentration.ChernoffKL

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Super-Linear Coverage Error Exponent for Concatenated DNA Storage

This module formalizes Section IV (`sec:superlinear`, Theorem `thm:superlinear`) of Ling and
Scarlett (`arXiv:2409.01223`) under standard Lean axioms: when the number of sequencing reads
scales super-linearly as `N = ω(M)` while `L = β log M`, `Q = M ^ α` (`α = β R_in > 1`), and
`J = exp ((α - 1) R₀ M log M)` with `R₀ ∈ (0, 1)`, the exact error exponent normalized by `N`
equals `log (1 / R₀)`.

1. **Multiplicity-counting decoder and undersampled-molecules lemma (`main.tex:100-121`)**:
   - `maxMultiplicityOverlapDecoder`: maximizes
     `∑ r : Fin N, if y r ∈ (C i).1.toFinset then 1 else 0` across `i : Fin J` (preserving read
     multiplicity);
   - `sampleCount`, `isUndersampled`, `undersampledSet`, `seqErrCountSuper`;
   - `undersampled_decoding_success`: if at most `(1 - R₀ - 3 * ε) * M` molecules in `(C i).1` are
     undersampled (`≤ η * N / M` occurrences), fewer than `ε * η * N` sequencing errors occur, and
     all pairwise intersections are below `(R₀ + ε) * M`, then decoding strictly prefers `i`.
2. **Binomial KL Chernoff and sequencing-error bounds (`main.tex:125-145`)**:
   - `sampleLaw_card_mem_le_exp_neg_mul_binaryKLDiv` via `ProbabilityTheory.iIndepFun_pi` and
     `ProbabilityTheory.iIndepFun.measureReal_sum_le_le_exp_neg_card_mul_binaryKLDiv`;
   - `pairLaw_undersampled_prob_le` and `jointSampleOutputLaw_undersampled_prob_le` via union
     bound over `2 ^ M` subsets of size `k`;
   - `sampleOutputPairLaw` (coupled `(x_r, y_r)` law matching `sampleLaw` and `outputLaw`) and
     `sampleOutputPairLaw_seqErrCountSuper_ge_prob_le` via union bound over `2 ^ N` read subsets.
3. **Super-linear converse, achievability, and Theorem `thm:superlinear` (`main.tex:63-161`)**:
   - `superlinear_converse_bound` and `superlinear_converse_concat`;
   - `superlinear_achievability_bound`, `tendsto_superlinear_error_exponent_of_innerCodes`,
     `tendsto_superlinear_error_exponent`, and `tendsto_superlinear_error_exponent_floor`.

## Main declarations

- `Papers.arxiv_2409_01223.maxMultiplicityOverlapDecoder`,
  `Papers.arxiv_2409_01223.sampleCount`, `Papers.arxiv_2409_01223.isUndersampled`,
  `Papers.arxiv_2409_01223.undersampledSet`, `Papers.arxiv_2409_01223.seqErrCountSuper`,
  `Papers.arxiv_2409_01223.undersampled_decoding_success`.
- `Papers.arxiv_2409_01223.sampleLaw_card_mem_le_exp_neg_mul_binaryKLDiv`,
  `Papers.arxiv_2409_01223.pairLaw_undersampled_prob_le`,
  `Papers.arxiv_2409_01223.jointSampleOutputLaw_undersampled_prob_le`,
  `Papers.arxiv_2409_01223.sampleOutputPairLaw`,
  `Papers.arxiv_2409_01223.sampleOutputPairLaw_seqErrCountSuper_ge_prob_le`.
- `Papers.arxiv_2409_01223.superlinear_converse_bound`,
  `Papers.arxiv_2409_01223.superlinear_converse_concat`,
  `Papers.arxiv_2409_01223.superlinear_achievability_bound`,
  `Papers.arxiv_2409_01223.tendsto_superlinear_error_exponent_of_innerCodes`,
  `Papers.arxiv_2409_01223.tendsto_superlinear_error_exponent`,
  `Papers.arxiv_2409_01223.tendsto_superlinear_error_exponent_floor`.

## Source correspondence

- `main.tex` (`arXiv:2409.01223`):
  - `\label{sec:superlinear}`, `\label{thm:superlinear}` (`main.tex:59-161`).

## Formalization Notes

None in this section.
-/

public section

namespace Papers.arxiv_2409_01223

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Finset Topology

/-! ### 1. Multiplicity-Counting Decoder and Undersampled-Molecules Lemma -/

section MultiplicityDecoder

/-- Multiplicity-counting outer decoder selecting `i : Fin J` maximizing the number of decoded
reads `y r` falling inside `(C i).1.toFinset` (counting multiplicity across reads). -/
noncomputable def maxMultiplicityOverlapDecoder {Q M J N : ℕ} (hJ : 0 < J)
    (C : OuterCodebook Q M J) (y : Fin N → Fin Q) : Fin J := by
  classical
  exact Classical.choose (Finset.exists_max_image (Finset.univ : Finset (Fin J))
    (fun i ↦ ∑ r : Fin N, if y r ∈ (C i).1.toFinset then (1 : ℕ) else 0)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hJ)))

/-- Every message `j : Fin J` has decoded multiplicity score at most that of
`maxMultiplicityOverlapDecoder hJ C y`. -/
theorem le_multiplicityOverlap_maxMultiplicityOverlapDecoder {Q M J N : ℕ} (hJ : 0 < J)
    (C : OuterCodebook Q M J) (y : Fin N → Fin Q) (j : Fin J) :
    (∑ r : Fin N, if y r ∈ (C j).1.toFinset then (1 : ℕ) else 0) ≤
      ∑ r : Fin N,
        if y r ∈ (C (maxMultiplicityOverlapDecoder hJ C y)).1.toFinset then (1 : ℕ) else 0 := by
  classical
  have hspec := Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset (Fin J))
    (fun i ↦ ∑ r : Fin N, if y r ∈ (C i).1.toFinset then (1 : ℕ) else 0)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hJ)))
  exact hspec.2 j (Finset.mem_univ j)

/-- If message `i` has strictly larger decoded multiplicity score than every `j ≠ i`, then
`maxMultiplicityOverlapDecoder hJ C y = i`. -/
theorem maxMultiplicityOverlapDecoder_eq_of_strict_max {Q M J N : ℕ} (hJ : 0 < J)
    (C : OuterCodebook Q M J) (y : Fin N → Fin Q) {i : Fin J}
    (hstrict : ∀ j : Fin J, j ≠ i →
      (∑ r : Fin N, if y r ∈ (C j).1.toFinset then (1 : ℕ) else 0) <
        ∑ r : Fin N, if y r ∈ (C i).1.toFinset then (1 : ℕ) else 0) :
    maxMultiplicityOverlapDecoder hJ C y = i := by
  by_contra hne
  exact absurd (le_multiplicityOverlap_maxMultiplicityOverlapDecoder hJ C y i)
    (not_le.mpr (hstrict _ hne))

/-- Number of pre-sequencing sampled reads equal to molecule `x`. -/
def sampleCount {Q N : ℕ} (z : Fin N → Fin Q × Fin Q) (x : Fin Q) : ℕ :=
  #{r : Fin N | (z r).1 = x}

theorem sampleCount_def {Q N : ℕ} (z : Fin N → Fin Q × Fin Q) (x : Fin Q) :
    sampleCount z x = #{r : Fin N | (z r).1 = x} := by rfl

@[simp, grind =]
theorem sampleCount_apply {Q N : ℕ} (z : Fin N → Fin Q × Fin Q) (x : Fin Q) :
    sampleCount z x = #{r : Fin N | (z r).1 = x} := by rfl

/-- Molecule `x` is undersampled at threshold `η` when `sampleCount z x ≤ η * N / M`. -/
def isUndersampled {Q N : ℕ} (z : Fin N → Fin Q × Fin Q) (η : ℝ) (M : ℕ) (x : Fin Q) : Prop :=
  (sampleCount z x : ℝ) ≤ η * (N : ℝ) / (M : ℝ)

theorem isUndersampled_def {Q N : ℕ} (z : Fin N → Fin Q × Fin Q) (η : ℝ) (M : ℕ) (x : Fin Q) :
    isUndersampled z η M x = ((sampleCount z x : ℝ) ≤ η * (N : ℝ) / (M : ℝ)) := by rfl

@[simp, grind =]
theorem isUndersampled_iff {Q N : ℕ} (z : Fin N → Fin Q × Fin Q) (η : ℝ) (M : ℕ) (x : Fin Q) :
    isUndersampled z η M x ↔ (sampleCount z x : ℝ) ≤ η * (N : ℝ) / (M : ℝ) := by rfl

/-- Finset of undersampled molecules belonging to outer codeword `A`. -/
noncomputable def undersampledSet {Q M N : ℕ} (A : OuterCodeword Q M)
    (z : Fin N → Fin Q × Fin Q) (η : ℝ) : Finset (Fin Q) := by
  classical
  exact A.1.toFinset.filter fun x ↦ isUndersampled z η M x

theorem undersampledSet_def {Q M N : ℕ} (A : OuterCodeword Q M)
    (z : Fin N → Fin Q × Fin Q) (η : ℝ) :
    undersampledSet A z η =
      (by classical exact A.1.toFinset.filter fun x ↦ isUndersampled z η M x) := by rfl

@[simp, grind =]
theorem mem_undersampledSet_iff {Q M N : ℕ} (A : OuterCodeword Q M)
    (z : Fin N → Fin Q × Fin Q) (η : ℝ) (x : Fin Q) :
    x ∈ undersampledSet A z η ↔ x ∈ A.1.toFinset ∧ isUndersampled z η M x := by
  classical
  rw [undersampledSet_def]
  exact Finset.mem_filter

/-- Number of sequencing errors among `N` sampled-and-decoded molecule pairs
`z r = (x_r, y_r)`. -/
def seqErrCountSuper {Q N : ℕ} (z : Fin N → Fin Q × Fin Q) : ℕ :=
  #{r : Fin N | (z r).2 ≠ (z r).1}

theorem seqErrCountSuper_def {Q N : ℕ} (z : Fin N → Fin Q × Fin Q) :
    seqErrCountSuper z = #{r : Fin N | (z r).2 ≠ (z r).1} := by rfl

@[simp, grind =]
theorem seqErrCountSuper_apply {Q N : ℕ} (z : Fin N → Fin Q × Fin Q) :
    seqErrCountSuper z = #{r : Fin N | (z r).2 ≠ (z r).1} := by rfl

private lemma card_filter_mem_eq_sum_sampleCount {Q N : ℕ} (z : Fin N → Fin Q × Fin Q)
    (S : Finset (Fin Q)) :
    #{r : Fin N | (z r).1 ∈ S} = ∑ x ∈ S, sampleCount z x := by
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin Q))
      (fun x ↦ Finset.univ.filter fun r : Fin N ↦ (z r).1 = x) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
  have heq : Finset.univ.filter (fun r : Fin N ↦ (z r).1 ∈ S) =
      S.biUnion (fun x ↦ Finset.univ.filter fun r : Fin N ↦ (z r).1 = x) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hr ↦ ⟨(z r).1, hr, rfl⟩, fun ⟨_, hx, hr⟩ ↦ hr ▸ hx⟩
  rw [heq, Finset.card_biUnion hdisj]
  rfl

/-- Sufficient conditions for the multiplicity-counting decoder to succeed (`main.tex:105-121`):
for `ε, η ∈ (0, 1)`, multiset-free `C`, and sample/decoded pairs `z` with `(z r).1 ∈ (C i).1`:
if at most `(1 - R₀ - 3 * ε) * M` molecules in `(C i).1` are undersampled, strictly fewer than
`ε * η * N` sequencing errors occur, and `codewordInterCard (C i) (C j) < (R₀ + ε) * M` for all
`j ≠ i`, then `i` has strictly higher decoded count than every `j ≠ i` and the decoder outputs
`i`. -/
theorem undersampled_decoding_success {Q M J N : ℕ} (hM : 0 < M) (hJ : 0 < J)
    {C : OuterCodebook Q M J} (hC : IsMultisetFree C) {R₀ ε η : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Ioo (0 : ℝ) 1) {i : Fin J}
    {z : Fin N → Fin Q × Fin Q} (hz : ∀ r : Fin N, (z r).1 ∈ (C i).1)
    (h1 : ((undersampledSet (C i) z η).card : ℝ) ≤ (1 - R₀ - 3 * ε) * (M : ℝ))
    (h2 : (seqErrCountSuper z : ℝ) < ε * η * (N : ℝ))
    (h3 : ∀ j : Fin J, j ≠ i → (codewordInterCard (C i) (C j) : ℝ) < (R₀ + ε) * (M : ℝ)) :
    (∀ j : Fin J, j ≠ i →
      ε * η * (N : ℝ) < (#{r : Fin N | (z r).2 ∈ (C i).1.toFinset \ (C j).1.toFinset} : ℝ) ∧
        (#{r : Fin N | (z r).2 ∈ (C j).1.toFinset \ (C i).1.toFinset} : ℝ) < ε * η * (N : ℝ) ∧
        (∑ r : Fin N, if (z r).2 ∈ (C j).1.toFinset then (1 : ℕ) else 0) <
          ∑ r : Fin N, if (z r).2 ∈ (C i).1.toFinset then (1 : ℕ) else 0) ∧
      maxMultiplicityOverlapDecoder hJ C (fun r ↦ (z r).2) = i := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hNpos : (0 : ℝ) < N := by
    have hmul : 0 < ε * η * (N : ℝ) := (Nat.cast_nonneg _).trans_lt h2
    exact (mul_pos_iff.mp hmul).elim (fun h ↦ h.2)
      (fun h ↦ absurd h.1 (not_lt.mpr (mul_pos hε.1 hη.1).le))
  have hpairwise : ∀ j : Fin J, j ≠ i →
      ε * η * (N : ℝ) < (#{r : Fin N | (z r).2 ∈ (C i).1.toFinset \ (C j).1.toFinset} : ℝ) ∧
        (#{r : Fin N | (z r).2 ∈ (C j).1.toFinset \ (C i).1.toFinset} : ℝ) < ε * η * (N : ℝ) ∧
        (∑ r : Fin N, if (z r).2 ∈ (C j).1.toFinset then (1 : ℕ) else 0) <
          ∑ r : Fin N, if (z r).2 ∈ (C i).1.toFinset then (1 : ℕ) else 0 := by
    intro j hji
    set Si := (C i).1.toFinset; set Sj := (C j).1.toFinset
    set U := undersampledSet (C i) z η; set G := (Si \ Sj) \ U
    have hSi_card : Si.card = M :=
      (Multiset.toFinset_card_of_nodup ((isMultisetFree_iff C).mp hC i)).trans (C i).2
    have hdiff_gt : (1 - R₀ - ε) * (M : ℝ) < ((Si \ Sj).card : ℝ) := by
      have hpart : ((Si \ Sj).card : ℝ) + ((Si ∩ Sj).card : ℝ) = M := by
        exact_mod_cast (Finset.card_sdiff_add_card_inter Si Sj).trans hSi_card
      have h3' := h3 j hji
      rw [codewordInterCard_eq_toFinset_inter_card ((isMultisetFree_iff C).mp hC i)] at h3'
      linarith
    have hG_gt : 2 * ε * (M : ℝ) < (G.card : ℝ) := by
      have hsub : Si \ Sj ⊆ G ∪ U := fun x hx ↦
        if hxU : x ∈ U then Finset.mem_union_right _ hxU
        else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxU⟩)
      have hleR : ((Si \ Sj).card : ℝ) ≤ (G.card : ℝ) + (U.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le G U)
      linarith
    have hG_samp_gt : 2 * ε * η * (N : ℝ) < (#{r : Fin N | (z r).1 ∈ Si \ Sj} : ℝ) := by
      have hG_card_le : ∑ x ∈ G, sampleCount z x ≤ #{r : Fin N | (z r).1 ∈ Si \ Sj} := by
        rw [card_filter_mem_eq_sum_sampleCount]
        exact Finset.sum_le_sum_of_subset Finset.sdiff_subset
      have hterm : ∀ x ∈ G, η * (N : ℝ) / (M : ℝ) < (sampleCount z x : ℝ) := fun x hx ↦ by
        by_contra hle
        exact (Finset.mem_sdiff.mp hx).2 ((mem_undersampledSet_iff (C i) z η x).mpr
          ⟨Finset.sdiff_subset (Finset.sdiff_subset hx),
            (isUndersampled_iff z η M x).mpr (not_lt.mp hle)⟩)
      have hsum_gt : (G.card : ℝ) * (η * (N : ℝ) / (M : ℝ)) ≤
          ∑ x ∈ G, (sampleCount z x : ℝ) := by
        calc (G.card : ℝ) * (η * (N : ℝ) / (M : ℝ)) =
              ∑ _x ∈ G, (η * (N : ℝ) / (M : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ G, (sampleCount z x : ℝ) := Finset.sum_le_sum fun x hx ↦ (hterm x hx).le
      have hmul_gt : 2 * ε * η * (N : ℝ) < (G.card : ℝ) * (η * (N : ℝ) / (M : ℝ)) := by
        have hrhs : (2 * ε * (M : ℝ)) * (η * (N : ℝ) / (M : ℝ)) = 2 * ε * η * (N : ℝ) := by
          field_simp [hMpos.ne']
        exact hrhs ▸ mul_lt_mul_of_pos_right hG_gt (div_pos (mul_pos hη.1 hNpos) hMpos)
      have hleR : ∑ x ∈ G, (sampleCount z x : ℝ) ≤ (#{r : Fin N | (z r).1 ∈ Si \ Sj} : ℝ) := by
        exact_mod_cast hG_card_le
      linarith
    have hi_count_gt : ε * η * (N : ℝ) < (#{r : Fin N | (z r).2 ∈ Si \ Sj} : ℝ) := by
      have hsub : Finset.univ.filter (fun r : Fin N ↦ (z r).1 ∈ Si \ Sj) ⊆
          Finset.univ.filter (fun r : Fin N ↦ (z r).2 ∈ Si \ Sj) ∪
            Finset.univ.filter (fun r : Fin N ↦ (z r).2 ≠ (z r).1) := fun r hr ↦ by
        rw [Finset.mem_filter] at hr
        by_cases heq : (z r).2 = (z r).1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq ▸ hr.2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq⟩)
      have hleR : (#{r : Fin N | (z r).1 ∈ Si \ Sj} : ℝ) ≤
          (#{r : Fin N | (z r).2 ∈ Si \ Sj} : ℝ) + (seqErrCountSuper z : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      linarith
    have hj_count_lt : (#{r : Fin N | (z r).2 ∈ Sj \ Si} : ℝ) < ε * η * (N : ℝ) := by
      have hsub : Finset.univ.filter (fun r : Fin N ↦ (z r).2 ∈ Sj \ Si) ⊆
          Finset.univ.filter (fun r : Fin N ↦ (z r).2 ≠ (z r).1) := fun r hr ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, fun heq ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).2).2
            (heq ▸ Multiset.mem_toFinset.mpr (hz r))⟩
      have hleR : (#{r : Fin N | (z r).2 ∈ Sj \ Si} : ℝ) ≤ (seqErrCountSuper z : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      linarith
    have hscore_lt :
        (∑ r : Fin N, if (z r).2 ∈ Sj then (1 : ℕ) else 0) <
          ∑ r : Fin N, if (z r).2 ∈ Si then (1 : ℕ) else 0 := by
      have hdiff_nat : #{r : Fin N | (z r).2 ∈ Sj \ Si} < #{r : Fin N | (z r).2 ∈ Si \ Sj} := by
        exact_mod_cast hj_count_lt.trans hi_count_gt
      have hdecomp : ∀ (A B : Finset (Fin Q)),
          (∑ r : Fin N, if (z r).2 ∈ A then (1 : ℕ) else 0) =
            #{r : Fin N | (z r).2 ∈ A ∩ B} + #{r : Fin N | (z r).2 ∈ A \ B} := fun A B ↦ by
        rw [← Finset.card_filter, ← Finset.card_union_of_disjoint (by
          rw [Finset.disjoint_filter]; intro r _ h1 h2
          exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
        congr 1; ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_inter, Finset.mem_sdiff]
        tauto
      rw [hdecomp Sj Si, hdecomp Si Sj, Finset.inter_comm Sj Si]
      omega
    exact ⟨hi_count_gt, hj_count_lt, hscore_lt⟩
  exact ⟨hpairwise, maxMultiplicityOverlapDecoder_eq_of_strict_max hJ C _ fun j hji ↦
    (hpairwise j hji).2.2⟩

end MultiplicityDecoder

/-! ### 2. Binomial KL Chernoff Bound and Sequencing-Error Binomial Tail -/

section ProbabilityBounds

private lemma sum_pmf_toReal_eq_one' {α : Type*} [Fintype α] (P : PMF α) :
    ∑ a : α, (P a).toReal = 1 := by
  have h1 : ∑ a : α, P a = 1 :=
    (tsum_fintype (L := SummationFilter.unconditional α) fun a ↦ P a).symm.trans P.tsum_coe
  rw [← ENNReal.toReal_sum fun a _ ↦ PMF.apply_ne_top P a, h1, ENNReal.toReal_one]

/-- Binomial KL Chernoff lower-tail bound on the number of sampled reads falling inside a subset
`B ⊆ A.1.toFinset` of cardinality `1 ≤ B.card < M` (`main.tex:131-134`). -/
theorem sampleLaw_card_mem_le_exp_neg_mul_binaryKLDiv {Q M : ℕ} (hM : 0 < M) (N : ℕ)
    (A : OuterCodeword Q M) (hA : A.1.Nodup) {B : Finset (Fin Q)}
    (hB : B ⊆ A.1.toFinset) (hB1 : 1 ≤ B.card) (hBM : B.card < M)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    let p := (B.card : ℝ) / (M : ℝ)
    (sampleLaw N (singleSamplePMF A.1 A.2 hM)).toMeasure.real
        {s : Fin N → Fin Q | (#{r : Fin N | s r ∈ B} : ℝ) ≤ p * η * (N : ℝ)} ≤
      Real.exp (-(N : ℝ) * binaryKLDiv (p * η) p) := by
  intro p
  let P : PMF (Fin Q) := singleSamplePMF A.1 A.2 hM
  let μ : Measure (Fin N → Fin Q) := (sampleLaw N P).toMeasure
  have hPi : μ = Measure.pi fun _ : Fin N ↦ P.toMeasure := sampleLaw_toMeasure N P
  have : ∀ _ : Fin N, IsProbabilityMeasure P.toMeasure := fun _ ↦
    PMF.toMeasure.isProbabilityMeasure P
  let f : Fin Q → ℝ := fun x ↦ if x ∈ B then 1 else 0
  let X : Fin N → (Fin N → Fin Q) → ℝ := fun r s ↦ f (s r)
  have hf_meas : Measurable f := Measurable.of_discrete
  have hIndep : iIndepFun X μ := hPi ▸ ProbabilityTheory.iIndepFun_pi fun _ ↦ hf_meas.aemeasurable
  have hMeas : ∀ r ∈ (Finset.univ : Finset (Fin N)), AEMeasurable (X r) μ := fun r _ ↦
    (hf_meas.comp (measurable_pi_apply r)).aemeasurable
  have hBdd : ∀ r ∈ (Finset.univ : Finset (Fin N)), ∀ᵐ s ∂μ, X r s ∈ Set.Icc (0 : ℝ) 1 :=
    fun r _ ↦ Filter.Eventually.of_forall fun s ↦ by dsimp only [X, f]; split_ifs <;> simp
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hp0 : 0 < p := div_pos (Nat.cast_pos.mpr hB1) hMpos
  have hp1 : p < 1 := (div_lt_one hMpos).mpr (Nat.cast_lt.mpr hBM)
  have hmean_each : ∀ r : Fin N, ∫ s, X r s ∂μ = p := fun r ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ P.toMeasure) r
    have hmap : ∫ s, f (Function.eval r s) ∂(Measure.pi fun _ : Fin N ↦ P.toMeasure) =
        ∫ x, f x ∂P.toMeasure := by
      have him := MeasureTheory.integral_map (measurable_pi_apply r).aemeasurable
        hf_meas.aestronglyMeasurable (μ := Measure.pi fun _ : Fin N ↦ P.toMeasure)
      rw [hmp.map_eq] at him; exact him.symm
    rw [hPi]; change ∫ s, f (Function.eval r s) ∂(Measure.pi fun _ : Fin N ↦ P.toMeasure) = p
    rw [hmap]
    have hf_ind : f = Set.indicator (B : Set (Fin Q)) (fun _ ↦ (1 : ℝ)) := by
      ext x; simp [f, Set.indicator]
    rw [hf_ind, integral_indicator (Finset.measurableSet B), setIntegral_const, smul_eq_mul,
      mul_one, Measure.real, PMF.toMeasure_apply_finset,
      ENNReal.toReal_sum fun x _ ↦ PMF.apply_ne_top P x]
    have hterm : ∀ x ∈ B, (P x).toReal = 1 / (M : ℝ) := fun x hx ↦ by
      have hcount : A.1.count x = 1 :=
        Multiset.count_eq_one_of_mem hA (Multiset.mem_toFinset.mp (hB hx))
      simp [P, singleSamplePMF_apply, hcount, ENNReal.toReal_inv]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, one_div]
    dsimp only [p]; ring
  have hmean : ((Finset.univ : Finset (Fin N)).card : ℝ) * p ≤
      ∑ r ∈ (Finset.univ : Finset (Fin N)), ∫ s, X r s ∂μ := by
    simp only [hmean_each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      le_refl]
  have hsum_eq : ∀ s : Fin N → Fin Q,
      ∑ r ∈ (Finset.univ : Finset (Fin N)), X r s = (#{r : Fin N | s r ∈ B} : ℝ) := fun s ↦ by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [X, f]; split_ifs <;> simp
  have hbound :=
    PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_le_le_exp_neg_card_mul_binaryKLDiv
      hIndep hMeas hBdd hp0 hp1 hmean
      (mul_nonneg hp0.le hη0) (mul_le_of_le_one_right hp0.le hη1)
  simpa only [Finset.card_univ, Fintype.card_fin, hsum_eq, mul_assoc] using hbound

/-- Union bound over `2 ^ M` subsets of size `k` for any joint sample-output distribution whose
first marginal is `sampleLaw N (singleSamplePMF A.1 A.2 hM)` (`main.tex:135-138`). -/
theorem pairLaw_undersampled_prob_le {Q M : ℕ} (hM : 0 < M) (N : ℕ)
    (A : OuterCodeword Q M) (hA : A.1.Nodup) (P : PMF (Fin N → Fin Q × Fin Q))
    (hPfst : P.map (fun z r ↦ (z r).1) = sampleLaw N (singleSamplePMF A.1 A.2 hM))
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : k < M) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    P.toMeasure.real {z : Fin N → Fin Q × Fin Q | k ≤ (undersampledSet A z η).card} ≤
      (2 : ℝ) ^ M *
        Real.exp (-(N : ℝ) * binaryKLDiv (((k : ℝ) / (M : ℝ)) * η) ((k : ℝ) / (M : ℝ))) := by
  classical
  let μ := P.toMeasure
  let ν := (sampleLaw N (singleSamplePMF A.1 A.2 hM)).toMeasure
  let fst : (Fin N → Fin Q × Fin Q) → (Fin N → Fin Q) := fun z r ↦ (z r).1
  let E : Set (Fin N → Fin Q × Fin Q) :=
    {z : Fin N → Fin Q × Fin Q | k ≤ (undersampledSet A z η).card}
  let bad : Finset (Fin Q) → Set (Fin N → Fin Q) := fun B ↦
    {s : Fin N → Fin Q | (#{r : Fin N | s r ∈ B} : ℝ) ≤ ((B.card : ℝ) / (M : ℝ)) * η * (N : ℝ)}
  let F : Finset (Finset (Fin Q)) := A.1.toFinset.powersetCard k
  have hE_sub : E ⊆ ⋃ B ∈ F, fst ⁻¹' bad B := by
    intro z hz
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hz
    refine Set.mem_iUnion₂.mpr ⟨B, Finset.mem_powersetCard.mpr ⟨fun x hx ↦
      (mem_undersampledSet_iff A z η x).mp (hBsub hx) |>.1, hBcard⟩, ?_⟩
    change (#{r : Fin N | (z r).1 ∈ B} : ℝ) ≤ ((B.card : ℝ) / (M : ℝ)) * η * (N : ℝ)
    have hsum_le : ∑ x ∈ B, (sampleCount z x : ℝ) ≤ ∑ _x ∈ B, (η * (N : ℝ) / (M : ℝ)) :=
      Finset.sum_le_sum fun x hx ↦
        (isUndersampled_iff z η M x).mp ((mem_undersampledSet_iff A z η x).mp (hBsub hx)).2
    have hrhs : ∑ _x ∈ B, (η * (N : ℝ) / (M : ℝ)) = ((B.card : ℝ) / (M : ℝ)) * η * (N : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hcast : (#{r : Fin N | (z r).1 ∈ B} : ℝ) = ∑ x ∈ B, (sampleCount z x : ℝ) := by
      exact_mod_cast card_filter_mem_eq_sum_sampleCount z B
    linarith
  have hpush : ∀ B : Finset (Fin Q), μ.real (fst ⁻¹' bad B) = ν.real (bad B) := fun B ↦ by
    rw [Measure.real, Measure.real,
      ← PMF.toMeasure_map_apply fst P (bad B)
        (measurable_of_finite fst) MeasurableSet.of_discrete,
      hPfst]
  have hterm : ∀ B ∈ F, μ.real (fst ⁻¹' bad B) ≤
      Real.exp (-(N : ℝ) * binaryKLDiv (((k : ℝ) / (M : ℝ)) * η) ((k : ℝ) / (M : ℝ))) := by
    intro B hB
    rw [hpush B]
    obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.mp hB
    simpa only [bad, hBcard] using
      sampleLaw_card_mem_le_exp_neg_mul_binaryKLDiv hM N A hA hBsub (hBcard ▸ hk1)
        (hBcard ▸ hkM) hη0 hη1
  have hF_card : F.card ≤ 2 ^ M := by
    rw [Finset.card_powersetCard, (Multiset.toFinset_card_of_nodup hA).trans A.2]
    exact Nat.choose_le_two_pow M k
  calc μ.real E ≤ ∑ B ∈ F, μ.real (fst ⁻¹' bad B) :=
        (measureReal_mono hE_sub (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le F _)
    _ ≤ ∑ _B ∈ F,
          Real.exp (-(N : ℝ) * binaryKLDiv (((k : ℝ) / (M : ℝ)) * η) ((k : ℝ) / (M : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = (F.card : ℝ) *
          Real.exp (-(N : ℝ) * binaryKLDiv (((k : ℝ) / (M : ℝ)) * η) ((k : ℝ) / (M : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ M *
          Real.exp (-(N : ℝ) * binaryKLDiv (((k : ℝ) / (M : ℝ)) * η) ((k : ℝ) / (M : ℝ))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hF_card) (Real.exp_pos _).le

/-- Specialization of `pairLaw_undersampled_prob_le` to `jointSampleOutputLaw`. -/
theorem jointSampleOutputLaw_undersampled_prob_le {Q M : ℕ} (hM : 0 < M) (N : ℕ)
    (A : OuterCodeword Q M) (hA : A.1.Nodup) (T : Fin Q → PMF (Fin Q))
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : k < M) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (jointSampleOutputLaw N A.1 A.2 hM T).toMeasure.real
        {z : Fin N → Fin Q × Fin Q | k ≤ (undersampledSet A z η).card} ≤
      (2 : ℝ) ^ M *
        Real.exp (-(N : ℝ) * binaryKLDiv (((k : ℝ) / (M : ℝ)) * η) ((k : ℝ) / (M : ℝ))) :=
  pairLaw_undersampled_prob_le hM N A hA (jointSampleOutputLaw N A.1 A.2 hM T)
    (jointSampleOutputLaw_map_fst N A.1 A.2 hM T) hk1 hkM hη0 hη1

/-- Coupled joint distribution on `Fin N → Fin Q × β` of the `N` sampled input molecules and
channel outputs, with explicit `sampleLaw` structure for coordinatewise computations. -/
noncomputable def sampleOutputPairLaw {β : Type*} [Fintype β] {Q M : ℕ} (N : ℕ)
    (A : Multiset (Fin Q)) (hA : A.card = M) (hM : 0 < M) (T : Fin Q → PMF β) :
    PMF (Fin N → Fin Q × β) :=
  sampleLaw N ((singleSamplePMF A hA hM).bind fun x ↦ (T x).map fun y ↦ (x, y))

theorem sampleOutputPairLaw_def {β : Type*} [Fintype β] {Q M : ℕ} (N : ℕ)
    (A : Multiset (Fin Q)) (hA : A.card = M) (hM : 0 < M) (T : Fin Q → PMF β) :
    sampleOutputPairLaw N A hA hM T =
      sampleLaw N ((singleSamplePMF A hA hM).bind fun x ↦ (T x).map fun y ↦ (x, y)) := by rfl

theorem sampleOutputPairLaw_map_fst {β : Type*} [Fintype β] {Q M : ℕ} (N : ℕ)
    (A : Multiset (Fin Q)) (hA : A.card = M) (hM : 0 < M) (T : Fin Q → PMF β) :
    (sampleOutputPairLaw N A hA hM T).map (fun z r ↦ (z r).1) =
      sampleLaw N (singleSamplePMF A hA hM) := by
  rw [sampleOutputPairLaw_def, sampleLaw_map]
  congr 1; rw [PMF.map_bind]
  have hfun : (fun a : Fin Q ↦ ((T a).map fun y ↦ (a, y)).map Prod.fst) = PMF.pure := by
    funext a; rw [PMF.map_comp]; exact PMF.map_const (T a) a
  rw [hfun, PMF.bind_pure]

theorem sampleOutputPairLaw_map_snd {β : Type*} [Fintype β] {Q M : ℕ} (N : ℕ)
    (A : Multiset (Fin Q)) (hA : A.card = M) (hM : 0 < M) (T : Fin Q → PMF β) :
    (sampleOutputPairLaw N A hA hM T).map (fun z r ↦ (z r).2) = outputLaw N A hA hM T := by
  rw [sampleOutputPairLaw_def, outputLaw_def, sampleLaw_map]
  congr 1; rw [PMF.map_bind]
  have hfun : (fun a : Fin Q ↦ ((T a).map fun y ↦ (a, y)).map Prod.snd) = T := by
    funext a; rw [PMF.map_comp]; exact PMF.map_id (T a)
  rw [hfun]

private lemma sampleOutputPairLaw_subset_err_le {𝒳 𝒴 : Type*} {L Q M : ℕ} (hM : 0 < M)
    (N : ℕ) (W : (Fin L → 𝒳) → PMF 𝒴) (IC : InnerCode 𝒳 L 𝒴 Q) (A : OuterCodeword Q M)
    (I : Finset (Fin N)) :
    (sampleOutputPairLaw N A.1 A.2 hM (innerTransition W IC)).toMeasure.real
        {z : Fin N → Fin Q × Fin Q | ∀ r ∈ I, (z r).2 ≠ (z r).1} ≤
      (maxInnerErrProb W IC) ^ I.card := by
  classical
  let P0 : PMF (Fin Q × Fin Q) :=
    (singleSamplePMF A.1 A.2 hM).bind fun x ↦ (innerTransition W IC x).map fun y ↦ (x, y)
  have hlaw : sampleOutputPairLaw N A.1 A.2 hM (innerTransition W IC) = sampleLaw N P0 :=
    sampleOutputPairLaw_def N A.1 A.2 hM (innerTransition W IC)
  let S : Finset (Fin N → Fin Q × Fin Q) :=
    Finset.univ.filter fun z ↦ ∀ r ∈ I, (z r).2 ≠ (z r).1
  have hmeas : (sampleOutputPairLaw N A.1 A.2 hM (innerTransition W IC)).toMeasure.real
        {z : Fin N → Fin Q × Fin Q | ∀ r ∈ I, (z r).2 ≠ (z r).1} =
      ∑ z : Fin N → Fin Q × Fin Q, ∏ r : Fin N,
        if r ∈ I then (if (z r).2 ≠ (z r).1 then (P0 (z r)).toReal else 0)
        else (P0 (z r)).toReal := by
    have hset : {z : Fin N → Fin Q × Fin Q | ∀ r ∈ I, (z r).2 ≠ (z r).1} = (S : Set _) := by
      ext z; simp [S]
    rw [Measure.real, hset, PMF.toMeasure_apply_finset,
      ENNReal.toReal_sum fun z _ ↦ PMF.apply_ne_top _ z, hlaw, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [sampleLaw_apply, ENNReal.toReal_prod]
    by_cases hz : ∀ r ∈ I, (z r).2 ≠ (z r).1
    · rw [ite_eq_left hz]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      by_cases hr : r ∈ I <;> simp [hr, hz]
    · rw [ite_eq_right hz]
      push Not at hz; obtain ⟨r₀, hr₀, hne⟩ := hz
      exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀, hne])).symm
  rw [hmeas, ← Fintype.prod_sum fun r (a : Fin Q × Fin Q) ↦
    if r ∈ I then if a.2 ≠ a.1 then (P0 a).toReal else 0 else (P0 a).toReal]
  have hP0_sum_one : ∑ a : Fin Q × Fin Q, (P0 a).toReal = 1 := sum_pmf_toReal_eq_one' P0
  have hP0_err : ∑ a : Fin Q × Fin Q, (if a.2 ≠ a.1 then (P0 a).toReal else 0) ≤
      maxInnerErrProb W IC := by
    have hcompl : (∑ a : Fin Q × Fin Q, if a.2 ≠ a.1 then (P0 a).toReal else 0) =
        1 - ∑ a : Fin Q × Fin Q, if a.2 = a.1 then (P0 a).toReal else 0 := by
      have hadd : (∑ a : Fin Q × Fin Q, if a.2 ≠ a.1 then (P0 a).toReal else 0) +
          (∑ a : Fin Q × Fin Q, if a.2 = a.1 then (P0 a).toReal else 0) = 1 := by
        rw [← Finset.sum_add_distrib]
        calc ∑ a : Fin Q × Fin Q, ((if a.2 ≠ a.1 then (P0 a).toReal else 0) +
                (if a.2 = a.1 then (P0 a).toReal else 0))
            = ∑ a : Fin Q × Fin Q, (P0 a).toReal := Finset.sum_congr rfl fun a _ ↦ by
                by_cases h : a.2 = a.1 <;> simp [h]
          _ = 1 := hP0_sum_one
      linarith
    have hdiag : ∑ a : Fin Q × Fin Q, (if a.2 = a.1 then (P0 a).toReal else 0) =
        ∑ x : Fin Q, (singleSamplePMF A.1 A.2 hM x).toReal *
          (innerTransition W IC x x).toReal := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, P0, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
          fun b _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ b) (PMF.apply_ne_top _ (x, x))]
        rw [Finset.sum_eq_single x]
        · rw [ENNReal.toReal_mul, PMF.map_apply, tsum_eq_single x]
          · simp
          · intro y hy; simp [hy.symm]
        · intro x' _ hx'
          have h0 : ((innerTransition W IC x').map fun y ↦ (x', y)) (x, x) = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_eq_zero fun y _ ↦ ?_
            split_ifs with heq
            · exact absurd (congrArg Prod.fst heq) hx'.symm
            · rfl
          simp [h0]
        · intro hmem; exact absurd (Finset.mem_univ x) hmem
      · intro y _ hy; simp [hy]
      · intro hmem; exact absurd (Finset.mem_univ x) hmem
    have h1_sample : ∑ x : Fin Q, (singleSamplePMF A.1 A.2 hM x).toReal = 1 :=
      sum_pmf_toReal_eq_one' (singleSamplePMF A.1 A.2 hM)
    rw [hcompl, hdiag, ← h1_sample, ← Finset.sum_sub_distrib]
    calc ∑ x : Fin Q, ((singleSamplePMF A.1 A.2 hM x).toReal -
            (singleSamplePMF A.1 A.2 hM x).toReal * (innerTransition W IC x x).toReal)
        = ∑ x : Fin Q, (singleSamplePMF A.1 A.2 hM x).toReal *
            innerCodewordErrProb W IC x := Finset.sum_congr rfl fun x _ ↦ by
            rw [innerCodewordErrProb_def]; ring
      _ ≤ ∑ x : Fin Q, (singleSamplePMF A.1 A.2 hM x).toReal * maxInnerErrProb W IC :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
            (innerCodewordErrProb_le_maxInnerErrProb W IC x) ENNReal.toReal_nonneg
      _ = maxInnerErrProb W IC := by rw [← Finset.sum_mul, h1_sample, one_mul]
  have hprod_le : (∏ r : Fin N, ∑ a : Fin Q × Fin Q,
      if r ∈ I then if a.2 ≠ a.1 then (P0 a).toReal else 0 else (P0 a).toReal) ≤
      ∏ r : Fin N, (if r ∈ I then maxInnerErrProb W IC else 1) := by
    refine Finset.prod_le_prod₀ (fun r _ ↦ Finset.sum_nonneg fun a _ ↦ ?_) fun r _ ↦ ?_
    · split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
      · exact ENNReal.toReal_nonneg
    · by_cases hr : r ∈ I
      · simpa [hr] using hP0_err
      · simpa [hr] using hP0_sum_one.le
  refine hprod_le.trans_eq ?_
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Finset.filter_univ_mem]

/-- Binomial union bound for the number of sequencing errors `seqErrCountSuper z ≥ k`
(`main.tex:125-129`). -/
theorem sampleOutputPairLaw_seqErrCountSuper_ge_prob_le {𝒳 𝒴 : Type*} {L Q M : ℕ}
    (hM : 0 < M) (N : ℕ) (W : (Fin L → 𝒳) → PMF 𝒴) (IC : InnerCode 𝒳 L 𝒴 Q)
    (A : OuterCodeword Q M) (k : ℕ) :
    (sampleOutputPairLaw N A.1 A.2 hM (innerTransition W IC)).toMeasure.real
        {z : Fin N → Fin Q × Fin Q | k ≤ seqErrCountSuper z} ≤
      (2 : ℝ) ^ N * (maxInnerErrProb W IC) ^ k := by
  classical
  let μ := (sampleOutputPairLaw N A.1 A.2 hM (innerTransition W IC)).toMeasure
  let F : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard k
  have hsub : {z : Fin N → Fin Q × Fin Q | k ≤ seqErrCountSuper z} ⊆
      ⋃ I ∈ F, {z : Fin N → Fin Q × Fin Q | ∀ r ∈ I, (z r).2 ≠ (z r).1} := by
    intro z hz
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hz
    refine Set.mem_iUnion₂.mpr ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hIcard⟩,
      fun r hr ↦ (Finset.mem_filter.mp (hIsub hr)).2⟩
  have hF_card : F.card ≤ 2 ^ N := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_two_pow N k
  calc μ.real {z : Fin N → Fin Q × Fin Q | k ≤ seqErrCountSuper z}
      ≤ ∑ I ∈ F, μ.real {z : Fin N → Fin Q × Fin Q | ∀ r ∈ I, (z r).2 ≠ (z r).1} :=
        (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le F _)
    _ ≤ ∑ _I ∈ F, (maxInnerErrProb W IC) ^ k := Finset.sum_le_sum fun I hI ↦ by
        rw [← (Finset.mem_powersetCard.mp hI).2]
        exact sampleOutputPairLaw_subset_err_le hM N W IC A I
    _ = (F.card : ℝ) * (maxInnerErrProb W IC) ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ N * (maxInnerErrProb W IC) ^ k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hF_card)
          (pow_nonneg (maxInnerErrProb_nonneg W IC) k)

end ProbabilityBounds

/-! ### 3. Super-Linear Converse, Achievability, and Main Theorem `thm:superlinear` -/

section MainTheorem

private lemma tendsto_natCast_atTop_of_div_atTop {N : ℕ → ℕ}
    (hN : Tendsto (fun M : ℕ ↦ (N M : ℝ) / (M : ℝ)) atTop atTop) :
    Tendsto (fun M : ℕ ↦ (N M : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop] at hN ⊢
  intro b; obtain ⟨M₀, hM₀⟩ := hN (max b 0)
  refine ⟨max M₀ 1, fun M hM ↦ ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast le_trans (le_max_right M₀ 1) hM
  have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < M)).mp
    (hM₀ M (le_trans (le_max_left M₀ 1) hM))
  nlinarith [le_max_left b 0, le_max_right b 0]

private lemma eventually_Q_J_N_bounds {α R₀ : ℝ} {N Q J : ℕ → ℕ}
    (hα : 1 < α) (hR₀ : R₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hN : Tendsto (fun M : ℕ ↦ (N M : ℝ) / (M : ℝ)) atTop atTop)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M : ℝ) / Real.log (M : ℝ)) atTop (𝓝 α))
    (hJ : Tendsto (fun M : ℕ ↦ Real.log (J M : ℝ) / ((M : ℝ) * Real.log (M : ℝ)))
      atTop (𝓝 ((α - 1) * R₀))) :
    ∀ᶠ M : ℕ in atTop, 2 ≤ M ∧ M ≤ Q M ∧ 0 < Q M ∧ 0 < J M ∧ 0 < N M := by
  have hlogM : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hNtop := tendsto_natCast_atTop_of_div_atTop hN
  filter_upwards [eventually_ge_atTop 2, hlogM.eventually_gt_atTop 0,
    hQ.eventually (Ioi_mem_nhds hα),
    hJ.eventually (Ioi_mem_nhds (mul_pos (sub_pos.mpr hα) hR₀.1)),
    hNtop.eventually_ge_atTop 1] with M hM2 hlogMp hQM hJM hNM
  have hMp : (0 : ℝ) < M := by positivity
  have hlogQ_gt : Real.log (M : ℝ) < Real.log (Q M : ℝ) := by
    simpa only [one_mul] using (lt_div_iff₀ hlogMp).mp hQM
  have hQ_pos : 0 < Q M := by
    by_contra hQ0; have hQe : Q M = 0 := by omega
    rw [hQe, Nat.cast_zero, Real.log_zero] at hlogQ_gt; linarith
  have hMQ : M ≤ Q M := by
    exact_mod_cast ((Real.log_lt_log_iff hMp (Nat.cast_pos.mpr hQ_pos)).mp hlogQ_gt).le
  have hlogJ_gt : 0 < Real.log (J M : ℝ) := by
    simpa only [zero_mul] using (lt_div_iff₀ (mul_pos hMp hlogMp)).mp hJM
  have hJ_pos : 0 < J M := by
    by_contra hJ0; have hJe : J M = 0 := by omega
    rw [hJe, Nat.cast_zero, Real.log_zero] at hlogJ_gt; linarith
  exact ⟨hM2, hMQ, hQ_pos, hJ_pos, by exact_mod_cast hNM⟩

private lemma tendsto_natFloor_mul_div_self' {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (fun M : ℕ ↦ (⌊δ * (M : ℝ)⌋₊ : ℝ) / (M : ℝ)) atTop (𝓝 δ) := by
  have hinv : Tendsto (fun M : ℕ ↦ δ - 1 / (M : ℝ)) atTop (𝓝 δ) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with M hM1
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    rw [show δ - 1 / (M : ℝ) = (δ * (M : ℝ) - 1) / (M : ℝ) by field_simp [hMpos.ne']]
    exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (δ * (M : ℝ))]) hMpos.le
  · filter_upwards [eventually_ge_atTop 1] with M hM1
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    exact (div_le_iff₀ hMpos).mpr (Nat.floor_le (mul_nonneg hδ hMpos.le))

/-- Super-linear genie converse (`main.tex:76-99`) for any discrete sequencing channel family `T`:
for `α > 1`, `R₀ ∈ (0, 1)`, `N = ω(M)`, `log (Q M) / log M → α`, and
`log (J M) / (M log M) → (α - 1) R₀`, `optErrProb` is eventually positive and
`-(1 / N M) * log (optErrProb ...) ≤ log (1 / R₀) + γ` for every `γ > 0`. -/
theorem superlinear_converse_bound {β : ℕ → Type*} [∀ M, Fintype (β M)]
    {α R₀ : ℝ} {N Q J : ℕ → ℕ} (hα : 1 < α) (hR₀ : R₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hN : Tendsto (fun M : ℕ ↦ (N M : ℝ) / (M : ℝ)) atTop atTop)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M : ℝ) / Real.log (M : ℝ)) atTop (𝓝 α))
    (hJ : Tendsto (fun M : ℕ ↦ Real.log (J M : ℝ) / ((M : ℝ) * Real.log (M : ℝ)))
      atTop (𝓝 ((α - 1) * R₀)))
    (T : ∀ M, Fin (Q M) → PMF (β M)) :
    (∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M, 0 < optErrProb (Q M) M (J M) (N M) hM (T M)) ∧
    (∀ γ > 0, ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      -(1 / (N M : ℝ)) * Real.log (optErrProb (Q M) M (J M) (N M) hM (T M)) ≤
        Real.log (1 / R₀) + γ) := by
  have hbds := eventually_Q_J_N_bounds hα hR₀ hN hQ hJ
  have hNtop := tendsto_natCast_atTop_of_div_atTop hN
  have hgenie_delta : ∀ {δ : ℝ}, 0 < δ → δ < R₀ →
      ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
        (1 / 2 : ℝ) * ((⌊δ * (M : ℝ)⌋₊ : ℝ) / (M : ℝ)) ^ N M ≤
          optErrProb (Q M) M (J M) (N M) hM (T M) ∧
        0 < ((⌊δ * (M : ℝ)⌋₊ : ℝ) / (M : ℝ)) := by
    intro δ hδ0 hδR
    have hrat := tendsto_genie_valid_ratio_zero hα hδ0 hδR hQ hJ
    have hdiv := tendsto_natFloor_mul_div_self' hδ0.le
    filter_upwards [hbds, hrat.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hdiv.eventually (Ioi_mem_nhds (half_lt_self hδ0))]
      with M ⟨_, _, hQM, hJM, _⟩ hratM hdivM hM
    have hKM_le : ⌊δ * (M : ℝ)⌋₊ ≤ M := by
      have h1 : (⌊δ * (M : ℝ)⌋₊ : ℝ) ≤ δ * (M : ℝ) := Nat.floor_le (by positivity)
      have h2 : δ * (M : ℝ) ≤ M := mul_le_of_le_one_left (Nat.cast_nonneg M) (by linarith [hR₀.2])
      exact_mod_cast h1.trans h2
    have hdiv_pos : 0 < (⌊δ * (M : ℝ)⌋₊ : ℝ) / (M : ℝ) := (half_pos hδ0).trans hdivM
    have h1 := div_pow_le_ballsBinsLeProb (N := N M) hM hKM_le
    have h2 := genie_converse_optErrProb hQM hM hJM (N M) ⌊δ * (M : ℝ)⌋₊ (T M)
    have hc : (1 / 2 : ℝ) ≤
        1 - ((∑ i ∈ Finset.range (⌊δ * (M : ℝ)⌋₊ + 1), (Q M).choose i) * 2 ^ M : ℝ) /
          (J M : ℝ) := by linarith [hratM]
    have hbb_nonneg : 0 ≤ ballsBinsLeProb (N M) M ⌊δ * (M : ℝ)⌋₊ :=
      (pow_pos hdiv_pos (N M)).le.trans h1
    have hm1 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hm2 := mul_le_mul_of_nonneg_right hc hbb_nonneg
    exact ⟨hm1.trans (hm2.trans h2), hdiv_pos⟩
  have hpos : ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      0 < optErrProb (Q M) M (J M) (N M) hM (T M) := by
    filter_upwards [hgenie_delta (half_pos hR₀.1) (half_lt_self hR₀.1)] with M hM_lb hM
    exact lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos (hM_lb hM).2 (N M))) (hM_lb hM).1
  refine ⟨hpos, fun γ hγ ↦ ?_⟩
  have hcont : ContinuousAt (fun x : ℝ ↦ Real.log (1 / x)) R₀ :=
    ContinuousAt.log (continuousAt_const.div continuousAt_id hR₀.1.ne')
      (div_pos one_pos hR₀.1).ne'
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually (Metric.ball_mem_nhds (Real.log (1 / R₀)) (half_pos hγ)))
  let δ : ℝ := R₀ - min (R₀ / 2) (η / 2)
  have hmin_pos : 0 < min (R₀ / 2) (η / 2) := lt_min (half_pos hR₀.1) (half_pos hη)
  have hδ0 : 0 < δ := by linarith [min_le_left (R₀ / 2) (η / 2), show δ = R₀ - _ from rfl]
  have hδR : δ < R₀ := sub_lt_self R₀ hmin_pos
  have hlogδ : Real.log (1 / δ) < Real.log (1 / R₀) + γ / 2 := by
    have hdist : dist δ R₀ < η := by
      rw [Real.dist_eq, show δ - R₀ = -(min (R₀ / 2) (η / 2)) by dsimp [δ]; ring, abs_neg,
        abs_of_pos hmin_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hη)
    have h := hball hdist; rw [Real.dist_eq, abs_sub_lt_iff] at h; linarith
  have hneg_log : Tendsto (fun M : ℕ ↦ -Real.log ((⌊δ * (M : ℝ)⌋₊ : ℝ) / (M : ℝ)))
      atTop (𝓝 (Real.log (1 / δ))) := by
    have hlim := ((Real.continuousAt_log hδ0.ne').tendsto.comp
      (tendsto_natFloor_mul_div_self' hδ0.le)).neg
    simpa only [Function.comp_def, one_div, Real.log_inv] using hlim
  have hlog2_div : Tendsto (fun M : ℕ ↦ Real.log 2 / (N M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hNtop
  filter_upwards [hbds, hgenie_delta hδ0 hδR,
    hneg_log.eventually (Iio_mem_nhds hlogδ),
    hlog2_div.eventually (Iio_mem_nhds (half_pos hγ))]
    with M ⟨_, _, _, _, hNM⟩ hM_lb hnegM hlog2M hM
  have hNpos : (0 : ℝ) < N M := Nat.cast_pos.mpr hNM
  have hpow_pos : 0 < ((⌊δ * (M : ℝ)⌋₊ : ℝ) / (M : ℝ)) ^ N M := pow_pos (hM_lb hM).2 (N M)
  have hlog_ge := Real.log_le_log (by positivity) (hM_lb hM).1
  rw [Real.log_mul (by norm_num) hpow_pos.ne', Real.log_pow,
    show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]] at hlog_ge
  have hmul := mul_le_mul_of_nonpos_left hlog_ge (by linarith [div_pos one_pos hNpos] :
    -(1 / (N M : ℝ)) ≤ 0)
  have hid : -(1 / (N M : ℝ)) *
      (-Real.log 2 + (N M : ℝ) * Real.log ((⌊δ * (M : ℝ)⌋₊ : ℝ) / (M : ℝ))) =
      Real.log 2 / (N M : ℝ) + (-Real.log ((⌊δ * (M : ℝ)⌋₊ : ℝ) / (M : ℝ))) := by
    field_simp [hNpos.ne']; ring
  linarith

/-- Super-linear converse for both `optConcatErrProb` and `optConcatErrProbIndexBased`. -/
theorem superlinear_converse_concat {𝒳 : Type*} {𝒴 : ℕ → Type*}
    {α R₀ : ℝ} {L N Q J : ℕ → ℕ} (hα : 1 < α) (hR₀ : R₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hN : Tendsto (fun M : ℕ ↦ (N M : ℝ) / (M : ℝ)) atTop atTop)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M : ℝ) / Real.log (M : ℝ)) atTop (𝓝 α))
    (hJ : Tendsto (fun M : ℕ ↦ Real.log (J M : ℝ) / ((M : ℝ) * Real.log (M : ℝ)))
      atTop (𝓝 ((α - 1) * R₀)))
    (W : ∀ l, (Fin l → 𝒳) → PMF (𝒴 l))
    (hIC : ∀ᶠ M : ℕ in atTop, Nonempty (InnerCode 𝒳 (L M) (𝒴 (L M)) (Q M))) :
    (∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      0 < optConcatErrProb (W (L M)) (Q M) M (J M) (N M) hM ∧
        optConcatErrProb (W (L M)) (Q M) M (J M) (N M) hM ≤
          optConcatErrProbIndexBased (W (L M)) (Q M) M (J M) (N M) hM) ∧
    (∀ γ > 0, ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      -(1 / (N M : ℝ)) * Real.log (optConcatErrProb (W (L M)) (Q M) M (J M) (N M) hM) ≤
        Real.log (1 / R₀) + γ) := by
  obtain ⟨hpos0, hrate0⟩ :=
    superlinear_converse_bound hα hR₀ hN hQ hJ (fun M ↦ noiselessChannel (Q M))
  have hbds := eventually_Q_J_N_bounds hα hR₀ hN hQ hJ
  refine ⟨?_, fun γ hγ ↦ ?_⟩
  · filter_upwards [hpos0, hbds, hIC] with M hp ⟨_, hMQ, hQM, hJM, _⟩ hICM hM
    have hle1 : optErrProb (Q M) M (J M) (N M) hM (noiselessChannel (Q M)) ≤
        optConcatErrProb (W (L M)) (Q M) M (J M) (N M) hM := by
      rw [← optNoiselessErrProb_def]
      exact optNoiselessErrProb_le_optConcatErrProb hQM hM hJM (W (L M)) hICM
    exact ⟨(hp hM).trans_le hle1,
      optConcatErrProb_le_optConcatErrProbIndexBased hMQ hM hJM (W (L M)) hICM⟩
  · filter_upwards [hpos0, hrate0 γ hγ, hbds, hIC] with M hp hr ⟨_, _, hQM, hJM, hNM⟩ hICM hM
    have hle1 : optErrProb (Q M) M (J M) (N M) hM (noiselessChannel (Q M)) ≤
        optConcatErrProb (W (L M)) (Q M) M (J M) (N M) hM := by
      rw [← optNoiselessErrProb_def]
      exact optNoiselessErrProb_le_optConcatErrProb hQM hM hJM (W (L M)) hICM
    have hNpos : (0 : ℝ) < N M := Nat.cast_pos.mpr hNM
    have hlog := Real.log_le_log (hp hM) hle1
    have hmul := mul_le_mul_of_nonpos_left hlog (by linarith [div_pos one_pos hNpos] :
      -(1 / (N M : ℝ)) ≤ 0)
    linarith [hr hM]

/-- Super-linear achievability bound (`main.tex:100-161`): under index-based coding with the
multiplicity-counting decoder, for every `γ > 0`, eventually
`log (1 / R₀) - γ ≤ -(1 / N M) * log (optConcatErrProbIndexBased ...)`. -/
theorem superlinear_achievability_bound {𝒳 : Type*} {𝒴 : ℕ → Type*}
    {α R₀ : ℝ} {L N Q J : ℕ → ℕ} (hα : 1 < α) (hR₀ : R₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hN : Tendsto (fun M : ℕ ↦ (N M : ℝ) / (M : ℝ)) atTop atTop)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M : ℝ) / Real.log (M : ℝ)) atTop (𝓝 α))
    (hJ : Tendsto (fun M : ℕ ↦ Real.log (J M : ℝ) / ((M : ℝ) * Real.log (M : ℝ)))
      atTop (𝓝 ((α - 1) * R₀)))
    (W : ∀ l, (Fin l → 𝒳) → PMF (𝒴 l))
    (hIC : ∀ δ > 0, ∀ᶠ M : ℕ in atTop,
      ∃ IC : InnerCode 𝒳 (L M) (𝒴 (L M)) (Q M), maxInnerErrProb (W (L M)) IC ≤ δ) :
    ∀ γ > 0, ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      Real.log (1 / R₀) - γ ≤
        -(1 / (N M : ℝ)) *
          Real.log (optConcatErrProbIndexBased (W (L M)) (Q M) M (J M) (N M) hM) := by
  intro γ hγ
  have hpos_conv := (superlinear_converse_concat hα hR₀ hN hQ hJ W
    ((hIC 1 one_pos).mono fun _ ⟨IC, _⟩ ↦ ⟨IC⟩)).1
  have hcont_eps : Tendsto (fun ε : ℝ ↦ -Real.log (R₀ + 3 * ε)) (𝓝[>] 0)
      (𝓝 (Real.log (1 / R₀))) := by
    have hval : R₀ + 3 * (0 : ℝ) ≠ 0 := by linarith [hR₀.1]
    have hlin : Tendsto (fun ε : ℝ ↦ R₀ + 3 * ε) (𝓝 (0 : ℝ)) (𝓝 (R₀ + 3 * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
    have hlim : Tendsto (fun ε : ℝ ↦ -Real.log (R₀ + 3 * ε)) (𝓝 (0 : ℝ))
        (𝓝 (-Real.log (R₀ + 3 * 0))) := ((Real.continuousAt_log hval).tendsto.comp hlin).neg
    rw [mul_zero, add_zero, show -Real.log R₀ = Real.log (1 / R₀) by
      rw [one_div, Real.log_inv]] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, ⟨hε_pos, hε_small⟩, hε_log⟩ :=
    ((eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds
      (Iio_mem_nhds (show (0 : ℝ) < min ((1 - R₀) / 6) 1 from
        lt_min (by linarith [hR₀.2]) one_pos)))).and
      (hcont_eps.eventually (Ioi_mem_nhds (by linarith : Real.log (1 / R₀) - γ / 4 <
        Real.log (1 / R₀))))).exists
  have hε_Ioo : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε_pos, hε_small.trans_le (min_le_right _ _)⟩
  let p₀ : ℝ := 1 - R₀ - 3 * ε
  have hp₀_pos : 0 < p₀ := by
    dsimp only [p₀]; linarith [hR₀.2, hε_small.trans_le (min_le_left _ _)]
  have hp₀_lt1 : p₀ < 1 := by dsimp only [p₀]; linarith [hR₀.1, Set.mem_Ioi.mp hε_pos]
  have hp₀_Ioo : p₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp₀_pos, hp₀_lt1⟩
  have hcont_eta : Tendsto (fun η : ℝ ↦ binaryKLDiv (p₀ * η) p₀) (𝓝[>] 0)
      (𝓝 (-Real.log (R₀ + 3 * ε))) := by
    have h0 : Tendsto (fun η : ℝ ↦ p₀ * η) (𝓝[>] (0 : ℝ)) (𝓝 (p₀ * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [mul_zero] at h0
    have hkl0 : binaryKLDiv 0 p₀ = -Real.log (R₀ + 3 * ε) := by
      rw [binaryKLDiv_zero_left]
      congr 2; dsimp [p₀]; ring
    rw [← hkl0]
    exact tendsto_binaryKLDiv h0 tendsto_const_nhds hp₀_Ioo
  obtain ⟨η, ⟨hη_pos, hη_lt1⟩, hη_kl⟩ :=
    ((eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))).and
      (hcont_eta.eventually (Ioi_mem_nhds (by linarith : Real.log (1 / R₀) - γ / 2 <
        -Real.log (R₀ + 3 * ε))))).exists
  have hη_Ioo : η ∈ Set.Ioo (0 : ℝ) 1 := ⟨hη_pos, hη_lt1⟩
  let k : ℕ → ℕ := fun M ↦ ⌊p₀ * (M : ℝ)⌋₊ + 1
  have hk_div : Tendsto (fun M : ℕ ↦ (k M : ℝ) / (M : ℝ)) atTop (𝓝 p₀) := by
    simp_rw [show ∀ M : ℕ, (k M : ℝ) / (M : ℝ) = (⌊p₀ * (M : ℝ)⌋₊ : ℝ) / (M : ℝ) + 1 / (M : ℝ)
      from fun M ↦ by simp [k, add_div]]
    simpa only [add_zero] using (tendsto_natFloor_mul_div_self' hp₀_pos.le).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hkl_M : Tendsto (fun M : ℕ ↦
      binaryKLDiv (((k M : ℝ) / (M : ℝ)) * η) ((k M : ℝ) / (M : ℝ)))
      atTop (𝓝 (binaryKLDiv (p₀ * η) p₀)) :=
    tendsto_binaryKLDiv (hk_div.mul tendsto_const_nhds) hk_div hp₀_Ioo
  let B_exp : ℝ := Real.log (1 / R₀) + 1
  let δ_err : ℝ := Real.exp (-(B_exp + Real.log 2 + 1) / (ε * η))
  have hcode := eventually_exists_isIndexBased_inter_lt hα hR₀ hε_pos hQ hJ
  have hbds := eventually_Q_J_N_bounds hα hR₀ hN hQ hJ
  have hNtop := tendsto_natCast_atTop_of_div_atTop hN
  have hM_div_N : Tendsto (fun M : ℕ ↦ (M : ℝ) * Real.log 2 / (N M : ℝ)) atTop (𝓝 0) := by
    refine ((tendsto_const_nhds (x := Real.log 2)).div_atTop hN).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M _
    rw [div_div_eq_mul_div, mul_comm (Real.log 2) (M : ℝ)]
  have hlog2_N : Tendsto (fun M : ℕ ↦ Real.log 2 / (N M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hNtop
  filter_upwards [hpos_conv, hbds, hcode, hIC δ_err (Real.exp_pos _),
    hk_div.eventually (Iio_mem_nhds hp₀_lt1),
    hkl_M.eventually (Ioi_mem_nhds (by linarith : Real.log (1 / R₀) - 3 * γ / 4 <
      binaryKLDiv (p₀ * η) p₀)),
    hM_div_N.eventually (Iio_mem_nhds (by positivity : 0 < γ / 8)),
    hlog2_N.eventually (Iio_mem_nhds (by positivity : 0 < γ / 8)),
    hNtop.eventually_ge_atTop (1 / (ε * η))]
    with M hconvM ⟨_, _, _, hJM, hNM⟩ ⟨C, hC_ib, hC_inter⟩ ⟨IC, hIC_err⟩
      hk_lt1 hkl_gt hMN_small hlog2N _ hM
  have hpos_ib : 0 < optConcatErrProbIndexBased (W (L M)) (Q M) M (J M) (N M) hM :=
    (hconvM hM).1.trans_le (hconvM hM).2
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hNpos : (0 : ℝ) < N M := Nat.cast_pos.mpr hNM
  have hk1 : 1 ≤ k M := Nat.le_add_left 1 _
  have hkM : k M < M := by exact_mod_cast (div_lt_one hMpos).mp hk_lt1
  let d : (Fin (N M) → Fin (Q M)) → Fin (J M) := maxMultiplicityOverlapDecoder hJM C
  let T : Fin (Q M) → PMF (Fin (Q M)) := innerTransition (W (L M)) IC
  let D_M : ℝ := binaryKLDiv (((k M : ℝ) / (M : ℝ)) * η) ((k M : ℝ) / (M : ℝ))
  let P1 : ℝ := (2 : ℝ) ^ M * Real.exp (-(N M : ℝ) * D_M)
  let P2 : ℝ := (2 : ℝ) ^ (N M) * (maxInnerErrProb (W (L M)) IC) ^ ⌈ε * η * (N M : ℝ)⌉₊
  have hC_msf : IsMultisetFree C := hC_ib.isMultisetFree
  have hcond_le : ∀ i : Fin (J M), condErrProb hM (C i) T (detDecoder d) i ≤ P1 + P2 := fun i ↦ by
    rw [condErrProb_detDecoder]
    let μ := (sampleOutputPairLaw (N M) (C i).1 (C i).2 hM T).toMeasure
    have hpush : (outputLaw (N M) (C i).1 (C i).2 hM T).toMeasure.real {y | d y ≠ i} =
        μ.real {z : Fin (N M) → Fin (Q M) × Fin (Q M) | d (fun r ↦ (z r).2) ≠ i} := by
      have hsnd : Measurable (fun z : Fin (N M) → Fin (Q M) × Fin (Q M) ↦ fun r ↦ (z r).2) :=
        measurable_of_finite _
      rw [← sampleOutputPairLaw_map_snd (N M) (C i).1 (C i).2 hM T, Measure.real, Measure.real,
        PMF.toMeasure_map_apply _ _ {y | d y ≠ i} hsnd MeasurableSet.of_discrete]
      rfl
    have hsupp : μ {z : Fin (N M) → Fin (Q M) × Fin (Q M) | ¬ ∀ r, (z r).1 ∈ (C i).1} = 0 := by
      rw [PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete, Set.disjoint_right]
      intro z hz hsupp_z
      rw [PMF.mem_support_iff] at hsupp_z
      apply hsupp_z
      change ¬ ∀ r, (z r).1 ∈ (C i).1 at hz
      obtain ⟨r₀, hr₀⟩ := not_forall.mp hz
      rw [sampleOutputPairLaw_def, sampleLaw_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
      rw [PMF.bind_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx : x = (z r₀).1
      · simp [singleSamplePMF_apply, Multiset.count_eq_zero.mpr (hx ▸ hr₀)]
      · have hmap0 : ((T x).map fun y ↦ (x, y)) (z r₀) = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          exact Finset.sum_eq_zero fun y _ ↦ by
            split_ifs with heq
            · exact absurd (congrArg Prod.fst heq) (fun h ↦ hx h.symm)
            · rfl
        simp [hmap0]
    have hsub : {z : Fin (N M) → Fin (Q M) × Fin (Q M) | d (fun r ↦ (z r).2) ≠ i} ⊆
        {z | ¬ ∀ r, (z r).1 ∈ (C i).1} ∪
          ({z | k M ≤ (undersampledSet (C i) z η).card} ∪
            {z | ⌈ε * η * (N M : ℝ)⌉₊ ≤ seqErrCountSuper z}) := fun z hz ↦ by
      by_cases hzm : ∀ r, (z r).1 ∈ (C i).1
      · right; by_contra hneither
        rw [Set.mem_union, not_or] at hneither
        change ¬ (k M ≤ (undersampledSet (C i) z η).card) ∧
          ¬ (⌈ε * η * (N M : ℝ)⌉₊ ≤ seqErrCountSuper z) at hneither
        have h1' : ((undersampledSet (C i) z η).card : ℝ) ≤ (1 - R₀ - 3 * ε) * (M : ℝ) := by
          have hk_gt : (undersampledSet (C i) z η).card ≤ ⌊p₀ * (M : ℝ)⌋₊ := by
            dsimp only [k] at hneither; omega
          exact (by exact_mod_cast hk_gt : ((undersampledSet (C i) z η).card : ℝ) ≤ _).trans
            (Nat.floor_le (by positivity))
        have h2' : (seqErrCountSuper z : ℝ) < ε * η * (N M : ℝ) := by
          by_contra hge; push Not at hge
          exact absurd (Nat.ceil_le.mpr hge) hneither.2
        exact hz (undersampled_decoding_success hM hJM hC_msf hε_Ioo hη_Ioo hzm h1' h2'
          (fun j hj ↦ hC_inter i j hj.symm)).2
      · exact Or.inl hzm
    have hmeas_union :=
      (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
    have hnull_real : μ.real {z : Fin (N M) → Fin (Q M) × Fin (Q M) |
        ¬ ∀ r, (z r).1 ∈ (C i).1} = 0 := by
      rw [Measure.real, hsupp, ENNReal.toReal_zero]
    have hmeas_union2 := measureReal_union_le (μ := μ)
      {z | k M ≤ (undersampledSet (C i) z η).card}
      {z | ⌈ε * η * (N M : ℝ)⌉₊ ≤ seqErrCountSuper z}
    have hp1 := pairLaw_undersampled_prob_le hM (N M) (C i) ((isMultisetFree_iff C).mp hC_msf i)
      (sampleOutputPairLaw (N M) (C i).1 (C i).2 hM T)
      (sampleOutputPairLaw_map_fst (N M) (C i).1 (C i).2 hM T) hk1 hkM hη_pos.le hη_lt1.le
    have hp2 := sampleOutputPairLaw_seqErrCountSuper_ge_prob_le hM (N M) (W (L M)) IC (C i)
      ⌈ε * η * (N M : ℝ)⌉₊
    rw [hpush]; linarith [hmeas_union, hnull_real, hmeas_union2, hp1, hp2]
  have havg_le : avgErrProb hM C T (detDecoder d) ≤ P1 + P2 := by
    rw [avgErrProb_def]
    have hJpos : (0 : ℝ) < J M := Nat.cast_pos.mpr hJM
    have hsum : ∑ i : Fin (J M), condErrProb hM (C i) T (detDecoder d) i ≤
        (J M : ℝ) * (P1 + P2) :=
      (Finset.sum_le_sum fun i _ ↦ hcond_le i).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    calc (J M : ℝ)⁻¹ * ∑ i : Fin (J M), condErrProb hM (C i) T (detDecoder d) i
        ≤ (J M : ℝ)⁻¹ * ((J M : ℝ) * (P1 + P2)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = P1 + P2 := by field_simp [hJpos.ne']
  have h2pow : ∀ n : ℕ, (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := fun n ↦ by
    conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.exp_nat_mul]
  have hP1_le : P1 ≤ Real.exp (-(Real.log (1 / R₀) - 7 * γ / 8) * (N M : ℝ)) := by
    have hprod : P1 = Real.exp ((M : ℝ) * Real.log 2 - (N M : ℝ) * D_M) := by
      dsimp only [P1]; rw [h2pow M, ← Real.exp_add]; ring_nf
    rw [hprod, Real.exp_le_exp]
    have hMN : (M : ℝ) * Real.log 2 < (γ / 8) * (N M : ℝ) := (div_lt_iff₀ hNpos).mp hMN_small
    nlinarith
  have hP2_le : P2 ≤ Real.exp (-(Real.log (1 / R₀) - 7 * γ / 8) * (N M : ℝ)) := by
    have hpow_le := pow_le_pow_left₀ (maxInnerErrProb_nonneg (W (L M)) IC) hIC_err
      ⌈ε * η * (N M : ℝ)⌉₊
    have hδ_pow : δ_err ^ ⌈ε * η * (N M : ℝ)⌉₊ =
        Real.exp ((-(B_exp + Real.log 2 + 1) / (ε * η)) * (⌈ε * η * (N M : ℝ)⌉₊ : ℝ)) := by
      dsimp only [δ_err]; rw [← Real.exp_nat_mul]; ring_nf
    have hP2_exp : P2 ≤ Real.exp ((N M : ℝ) * Real.log 2 +
        (-(B_exp + Real.log 2 + 1) / (ε * η)) * (⌈ε * η * (N M : ℝ)⌉₊ : ℝ)) := by
      calc P2 ≤ (2 : ℝ) ^ (N M) * δ_err ^ ⌈ε * η * (N M : ℝ)⌉₊ :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = _ := by rw [h2pow (N M), hδ_pow, ← Real.exp_add]
    refine hP2_exp.trans (Real.exp_le_exp.mpr ?_)
    have hB_pos : 0 < B_exp + Real.log 2 + 1 := by
      have : 0 < Real.log (1 / R₀) := Real.log_pos ((one_lt_div hR₀.1).mpr hR₀.2)
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith
    have hterm := mul_le_mul_of_nonneg_left (Nat.le_ceil (ε * η * (N M : ℝ)))
      (div_pos hB_pos (mul_pos hε_pos hη_pos)).le
    have hcancel : ((B_exp + Real.log 2 + 1) / (ε * η)) * (ε * η * (N M : ℝ)) =
        (B_exp + Real.log 2 + 1) * (N M : ℝ) := by field_simp [hε_pos.ne', hη_pos.ne']
    have hneg_term : (-(B_exp + Real.log 2 + 1) / (ε * η)) * (⌈ε * η * (N M : ℝ)⌉₊ : ℝ) ≤
        -((B_exp + Real.log 2 + 1) * (N M : ℝ)) := by
      rw [neg_div, neg_mul, neg_le_neg_iff, ← hcancel]
      exact hterm
    have hle_B : (Real.log (1 / R₀) - 7 * γ / 8) * (N M : ℝ) ≤ B_exp * (N M : ℝ) :=
      mul_le_mul_of_nonneg_right (by dsimp [B_exp]; linarith) hNpos.le
    linarith [hneg_term, hle_B]
  have hopt_le : optConcatErrProbIndexBased (W (L M)) (Q M) M (J M) (N M) hM ≤
      2 * Real.exp (-(Real.log (1 / R₀) - 7 * γ / 8) * (N M : ℝ)) := by
    have h1 := optConcatErrProbIndexBased_le_avgErrProb hM (W (L M)) IC hC_ib (detDecoder d)
    linarith
  have hlog_le := Real.log_le_log hpos_ib hopt_le
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog_le
  have hmul := mul_le_mul_of_nonpos_left hlog_le (by linarith [div_pos one_pos hNpos] :
    -(1 / (N M : ℝ)) ≤ 0)
  have hid : -(1 / (N M : ℝ)) *
      (Real.log 2 + -(Real.log (1 / R₀) - 7 * γ / 8) * (N M : ℝ)) =
      (Real.log (1 / R₀) - 7 * γ / 8) - Real.log 2 / (N M : ℝ) := by
    field_simp [hNpos.ne']; ring
  linarith

/-- Theorem `thm:superlinear` (`main.tex:63-68`), general inner-code sequence form:
for `α > 1`, `R₀ ∈ (0, 1)`, `N = ω(M)`, `log (Q M) / log M → α`,
`log (J M) / (M log M) → (α - 1) R₀`, and vanishing inner error probability at codebook size
`Q M`, both `optConcatErrProb` and `optConcatErrProbIndexBased` have normalized error exponent
converging to `log (1 / R₀)`. -/
theorem tendsto_superlinear_error_exponent_of_innerCodes {𝒳 : Type*} {𝒴 : ℕ → Type*}
    {α R₀ : ℝ} {L N Q J : ℕ → ℕ} (hα : 1 < α) (hR₀ : R₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hN : Tendsto (fun M : ℕ ↦ (N M : ℝ) / (M : ℝ)) atTop atTop)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M : ℝ) / Real.log (M : ℝ)) atTop (𝓝 α))
    (hJ : Tendsto (fun M : ℕ ↦ Real.log (J M : ℝ) / ((M : ℝ) * Real.log (M : ℝ)))
      atTop (𝓝 ((α - 1) * R₀)))
    (W : ∀ l, (Fin l → 𝒳) → PMF (𝒴 l))
    (hIC : ∀ δ > 0, ∀ᶠ M : ℕ in atTop,
      ∃ IC : InnerCode 𝒳 (L M) (𝒴 (L M)) (Q M), maxInnerErrProb (W (L M)) IC ≤ δ) :
    Tendsto (fun M : ℕ ↦
        if hM : 0 < M then
          -(1 / (N M : ℝ)) * Real.log (optConcatErrProb (W (L M)) (Q M) M (J M) (N M) hM)
        else 0) atTop (𝓝 (Real.log (1 / R₀))) ∧
      Tendsto (fun M : ℕ ↦
        if hM : 0 < M then
          -(1 / (N M : ℝ)) *
            Real.log (optConcatErrProbIndexBased (W (L M)) (Q M) M (J M) (N M) hM)
        else 0) atTop (𝓝 (Real.log (1 / R₀))) := by
  have hconv := superlinear_converse_concat hα hR₀ hN hQ hJ W
    ((hIC 1 one_pos).mono fun _ ⟨IC, _⟩ ↦ ⟨IC⟩)
  have hach := superlinear_achievability_bound hα hR₀ hN hQ hJ W hIC
  have hbds := eventually_Q_J_N_bounds hα hR₀ hN hQ hJ
  have hlim : ∀ b : ℕ → ℝ,
      (∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
        -(1 / (N M : ℝ)) *
            Real.log (optConcatErrProbIndexBased (W (L M)) (Q M) M (J M) (N M) hM) ≤ b M ∧
          b M ≤ -(1 / (N M : ℝ)) *
            Real.log (optConcatErrProb (W (L M)) (Q M) M (J M) (N M) hM)) →
      Tendsto b atTop (𝓝 (Real.log (1 / R₀))) := by
    intro b hb
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev : ∀ᶠ M : ℕ in atTop, dist (b M) (Real.log (1 / R₀)) < ε := by
      filter_upwards [hb, hconv.2 (ε / 2) (half_pos hε), hach (ε / 2) (half_pos hε), hbds]
        with M h1 h2 h3 h4
      have hMpos : 0 < M := by omega
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(h1 hMpos).1, h3 hMpos], by linarith [(h1 hMpos).2, h2 hMpos]⟩
    exact eventually_atTop.mp hev
  have hineq : ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      -(1 / (N M : ℝ)) *
          Real.log (optConcatErrProbIndexBased (W (L M)) (Q M) M (J M) (N M) hM) ≤
        -(1 / (N M : ℝ)) * Real.log (optConcatErrProb (W (L M)) (Q M) M (J M) (N M) hM) := by
    filter_upwards [hconv.1, hbds] with M h1 h4 hM
    have hNM : (0 : ℝ) < N M := Nat.cast_pos.mpr h4.2.2.2.2
    have hlog := Real.log_le_log (h1 hM).1 (h1 hM).2
    exact mul_le_mul_of_nonpos_left hlog (by linarith [div_pos one_pos hNM] :
      -(1 / (N M : ℝ)) ≤ 0)
  refine ⟨hlim (fun M ↦ if hM : 0 < M then
        -(1 / (N M : ℝ)) * Real.log (optConcatErrProb (W (L M)) (Q M) M (J M) (N M) hM)
      else 0) (hineq.mono fun M h hM ↦ ?_),
    hlim (fun M ↦ if hM : 0 < M then
        -(1 / (N M : ℝ)) *
          Real.log (optConcatErrProbIndexBased (W (L M)) (Q M) M (J M) (N M) hM)
      else 0) (hineq.mono fun M h hM ↦ ?_)⟩
  · rw [dite_eq_left hM]; exact ⟨h hM, le_rfl⟩
  · rw [dite_eq_left hM]; exact ⟨le_rfl, h hM⟩

private noncomputable def restrictInnerCode {𝒳 𝒴 : Type*} {L Q Q' : ℕ}
    (hQ : 0 < Q) (hQQ' : Q ≤ Q') (C : InnerCode 𝒳 L 𝒴 Q') : InnerCode 𝒳 L 𝒴 Q where
  codebook := (Fin.castLEEmb hQQ').trans C.codebook
  decode := fun y ↦ if h : (C.decode y).1 < Q then ⟨(C.decode y).1, h⟩ else ⟨0, hQ⟩

private lemma maxInnerErrProb_restrictInnerCode_le {𝒳 𝒴 : Type*} {L Q Q' : ℕ}
    (hQ : 0 < Q) (hQQ' : Q ≤ Q') (W : (Fin L → 𝒳) → PMF 𝒴) (C : InnerCode 𝒳 L 𝒴 Q') :
    maxInnerErrProb W (restrictInnerCode hQ hQQ' C) ≤ maxInnerErrProb W C := by
  rw [maxInnerErrProb_le_iff hQ]
  intro x
  let x' : Fin Q' := Fin.castLE hQQ' x
  have hle : innerTransition W C x' x' ≤ innerTransition W (restrictInnerCode hQ hQQ' C) x x := by
    rw [innerTransition_def, innerTransition_def, PMF.map_apply, PMF.map_apply]
    refine tsum_le_tsum fun y ↦ ?_
    by_cases hy : x' = C.decode y
    · have hy_lt : (C.decode y).1 < Q := by rw [← hy]; exact x.2
      have hy_eq : x = (restrictInnerCode hQ hQQ' C).decode y := by
        ext; simp only [restrictInnerCode]; rw [dite_eq_left hy_lt]; simp [← hy, x']
      have hcb : (restrictInnerCode hQ hQQ' C).codebook x = C.codebook x' := rfl
      rw [hcb, ← hy, ← hy_eq]; simp
    · simp [hy]
  have htoReal := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle
  have hc : innerCodewordErrProb W (restrictInnerCode hQ hQQ' C) x ≤
      innerCodewordErrProb W C x' := by
    rw [innerCodewordErrProb_def, innerCodewordErrProb_def]; linarith
  exact hc.trans (innerCodewordErrProb_le_maxInnerErrProb W C x')

/-- Theorem `thm:superlinear` (`main.tex:63-68`), general `IsAchievableInnerRate` form:
for `β > 0`, `α := β * R_in > 1`, `R₀ ∈ (0, 1)`, achievable inner rate `R_in` on `W`,
and scaling sequences `L N Q J : ℕ → ℕ` with `L M / log M → β`, `N M / M → ∞`,
`log (Q M) / log M → α`, `Q M ≤ ⌊exp (R_in * L M)⌋₊` eventually, and
`log (J M) / (M log M) → (α - 1) R₀`, both `optConcatErrProb` and `optConcatErrProbIndexBased`
have `N`-normalized error exponent converging to `log (1 / R₀)`. -/
theorem tendsto_superlinear_error_exponent {𝒳 : Type*} {𝒴 : ℕ → Type*}
    {β R_in R₀ : ℝ} {L N Q J : ℕ → ℕ} (hβ : 0 < β)
    (hα : 1 < β * R_in) (hR₀ : R₀ ∈ Set.Ioo (0 : ℝ) 1)
    (W : ∀ l, (Fin l → 𝒳) → PMF (𝒴 l)) (hW : IsAchievableInnerRate W R_in)
    (hL : Tendsto (fun M : ℕ ↦ (L M : ℝ) / Real.log (M : ℝ)) atTop (𝓝 β))
    (hN : Tendsto (fun M : ℕ ↦ (N M : ℝ) / (M : ℝ)) atTop atTop)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M : ℝ) / Real.log (M : ℝ)) atTop (𝓝 (β * R_in)))
    (hQ_le : ∀ᶠ M : ℕ in atTop, Q M ≤ ⌊Real.exp (R_in * (L M : ℝ))⌋₊)
    (hJ : Tendsto (fun M : ℕ ↦ Real.log (J M : ℝ) / ((M : ℝ) * Real.log (M : ℝ)))
      atTop (𝓝 ((β * R_in - 1) * R₀))) :
    Tendsto (fun M : ℕ ↦
        if hM : 0 < M then
          -(1 / (N M : ℝ)) * Real.log (optConcatErrProb (W (L M)) (Q M) M (J M) (N M) hM)
        else 0) atTop (𝓝 (Real.log (1 / R₀))) ∧
      Tendsto (fun M : ℕ ↦
        if hM : 0 < M then
          -(1 / (N M : ℝ)) *
            Real.log (optConcatErrProbIndexBased (W (L M)) (Q M) M (J M) (N M) hM)
        else 0) atTop (𝓝 (Real.log (1 / R₀))) := by
  obtain ⟨C_in, hC_in⟩ := (isAchievableInnerRate_iff W R_in).mp hW
  have hL_top : Tendsto L atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have hlogM : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hev : ∀ᶠ M : ℕ in atTop, b ≤ L M := by
      filter_upwards [eventually_ge_atTop 2, hlogM.eventually_ge_atTop (2 * (b : ℝ) / β),
        hL.eventually (Ioi_mem_nhds (half_lt_self hβ))] with M hM2 hlogM_big hLM
      have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM2)
      have h1 : (β / 2) * Real.log (M : ℝ) < (L M : ℝ) := (lt_div_iff₀ hlog_pos).mp hLM
      have h2 : (b : ℝ) ≤ (β / 2) * Real.log (M : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlogM_big (half_pos hβ).le
        linarith [show (β / 2) * (2 * (b : ℝ) / β) = (b : ℝ) by field_simp [hβ.ne']]
      exact_mod_cast h2.trans h1.le
    exact eventually_atTop.mp hev
  have herr_M : Tendsto (fun M : ℕ ↦ maxInnerErrProb (W (L M)) (C_in (L M))) atTop (𝓝 0) :=
    ((achievesInnerRate_iff W R_in C_in).mp hC_in).comp hL_top
  have hbds := eventually_Q_J_N_bounds hα hR₀ hN hQ hJ
  have hIC : ∀ δ > 0, ∀ᶠ M : ℕ in atTop,
      ∃ IC : InnerCode 𝒳 (L M) (𝒴 (L M)) (Q M), maxInnerErrProb (W (L M)) IC ≤ δ := by
    intro δ hδ
    filter_upwards [hbds, hQ_le, herr_M.eventually (Iio_mem_nhds hδ)]
      with M ⟨_, _, hQM, _, _⟩ hQleM herrM
    exact ⟨restrictInnerCode hQM hQleM (C_in (L M)),
      (maxInnerErrProb_restrictInnerCode_le hQM hQleM (W (L M)) (C_in (L M))).trans herrM.le⟩
  exact tendsto_superlinear_error_exponent_of_innerCodes hα hR₀ hN hQ hJ W hIC

private lemma tendsto_log_floor_exp_div {f g : ℕ → ℝ} {c : ℝ}
    (hg : Tendsto g atTop atTop) (hf : Tendsto (fun M ↦ f M / g M) atTop (𝓝 c))
    (h2 : ∀ᶠ M : ℕ in atTop, 2 ≤ Real.exp (f M)) :
    Tendsto (fun M : ℕ ↦ Real.log (⌊Real.exp (f M)⌋₊ : ℝ) / g M) atTop (𝓝 c) := by
  have hlo : Tendsto (fun M ↦ f M / g M + Real.log (1 / 2) / g M) atTop (𝓝 c) := by
    simpa only [add_zero] using hf.add (tendsto_const_nhds.div_atTop hg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hf ?_ ?_
  · filter_upwards [hg.eventually_gt_atTop 0, h2] with M hg0 h2M
    have hlog_ge := Real.log_le_log (by positivity)
      (by linarith [Nat.sub_one_lt_floor (Real.exp (f M))] :
        (1 / 2 : ℝ) * Real.exp (f M) ≤ (⌊Real.exp (f M)⌋₊ : ℝ))
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog_ge
    have hdiv := div_le_div_of_nonneg_right hlog_ge hg0.le
    linarith [show (Real.log (1 / 2) + f M) / g M = f M / g M + Real.log (1 / 2) / g M by ring]
  · filter_upwards [hg.eventually_gt_atTop 0, h2] with M hg0 h2M
    have hfl_pos : (0 : ℝ) < (⌊Real.exp (f M)⌋₊ : ℝ) := by
      exact_mod_cast Nat.le_floor (by rw [Nat.cast_one]; linarith)
    exact div_le_div_of_nonneg_right
      ((Real.log_le_log hfl_pos (Nat.floor_le (Real.exp_pos _).le)).trans_eq (Real.log_exp _))
      hg0.le

/-- Concrete floor-sequence specialization of Theorem `thm:superlinear` (`main.tex:63-68`):
with `L M = ⌊β * log M⌋₊`, `Q M = ⌊exp (R_in * L M)⌋₊`, `J M = ⌊exp (R * M * L M)⌋₊`,
`0 < β`, `0 < R_in`, `1 < β * R_in`, `0 < R < R_in - 1 / β`, and `R₀ := R * β / (β * R_in - 1)`,
both `optConcatErrProb` and `optConcatErrProbIndexBased` satisfy normalized error exponent limit
`log (1 / R₀)`. -/
theorem tendsto_superlinear_error_exponent_floor {𝒳 : Type*} {𝒴 : ℕ → Type*}
    {β R_in R : ℝ} {N : ℕ → ℕ} (hβ : 0 < β) (hR_in : 0 < R_in)
    (hα : 1 < β * R_in) (hR_pos : 0 < R) (hR_lt : R < R_in - 1 / β)
    (W : ∀ l, (Fin l → 𝒳) → PMF (𝒴 l)) (hW : IsAchievableInnerRate W R_in)
    (hN : Tendsto (fun M : ℕ ↦ (N M : ℝ) / (M : ℝ)) atTop atTop) :
    let L : ℕ → ℕ := fun M ↦ ⌊β * Real.log (M : ℝ)⌋₊
    let Q : ℕ → ℕ := fun M ↦ ⌊Real.exp (R_in * (L M : ℝ))⌋₊
    let J : ℕ → ℕ := fun M ↦ ⌊Real.exp (R * (M : ℝ) * (L M : ℝ))⌋₊
    let R₀ : ℝ := R * β / (β * R_in - 1)
    Tendsto (fun M : ℕ ↦
        if hM : 0 < M then
          -(1 / (N M : ℝ)) * Real.log (optConcatErrProb (W (L M)) (Q M) M (J M) (N M) hM)
        else 0) atTop (𝓝 (Real.log (1 / R₀))) ∧
      Tendsto (fun M : ℕ ↦
        if hM : 0 < M then
          -(1 / (N M : ℝ)) *
            Real.log (optConcatErrProbIndexBased (W (L M)) (Q M) M (J M) (N M) hM)
        else 0) atTop (𝓝 (Real.log (1 / R₀))) := by
  intro L Q J R₀
  have hR₀_lt1 : R₀ < 1 := by
    rw [div_lt_one (sub_pos.mpr hα)]
    have hmul : R * β < (R_in - 1 / β) * β := mul_lt_mul_of_pos_right hR_lt hβ
    have hid : (R_in - 1 / β) * β = β * R_in - 1 := by field_simp [hβ.ne']
    linarith
  have hR₀ : R₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (mul_pos hR_pos hβ) (sub_pos.mpr hα), hR₀_lt1⟩
  have hlogM : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun M : ℕ ↦ (L M : ℝ) / Real.log (M : ℝ)) atTop (𝓝 β) := by
    have hlow : Tendsto (fun M : ℕ ↦ β - 1 / Real.log (M : ℝ)) atTop (𝓝 β) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlogM)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with M hM2
      have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM2)
      rw [show β - 1 / Real.log (M : ℝ) = (β * Real.log (M : ℝ) - 1) / Real.log (M : ℝ) by
        field_simp [hlog_pos.ne']]
      exact div_le_div_of_nonneg_right
        (by linarith [Nat.lt_floor_add_one (β * Real.log (M : ℝ))]) hlog_pos.le
    · filter_upwards [eventually_ge_atTop 2] with M hM2
      have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM2)
      exact (div_le_iff₀ hlog_pos).mpr (Nat.floor_le (mul_nonneg hβ.le hlog_pos.le))
  have hL_top : Tendsto (fun M : ℕ ↦ (L M : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have hev : ∀ᶠ M : ℕ in atTop, b ≤ (L M : ℝ) := by
      filter_upwards [eventually_ge_atTop 2, hlogM.eventually_ge_atTop ((b + 1) / β)]
        with M _ hMlog
      have h1 : b + 1 ≤ β * Real.log (M : ℝ) := by
        have := mul_le_mul_of_nonneg_left hMlog hβ.le
        linarith [show β * ((b + 1) / β) = b + 1 by field_simp [hβ.ne']]
      linarith [Nat.lt_floor_add_one (β * Real.log (M : ℝ))]
    exact eventually_atTop.mp hev
  have hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M : ℝ) / Real.log (M : ℝ)) atTop (𝓝 (β * R_in)) := by
    refine tendsto_log_floor_exp_div hlogM ?_ ?_
    · have hf : Tendsto (fun M : ℕ ↦ R_in * ((L M : ℝ) / Real.log (M : ℝ)))
          atTop (𝓝 (β * R_in)) := by simpa [mul_comm] using hL.const_mul R_in
      exact hf.congr fun M ↦ by ring
    · filter_upwards [hL_top.eventually_ge_atTop (Real.log 2 / R_in)] with M hLM
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left hLM hR_in.le
      rwa [mul_div_cancel₀ _ hR_in.ne'] at this
  have hJ : Tendsto (fun M : ℕ ↦ Real.log (J M : ℝ) / ((M : ℝ) * Real.log (M : ℝ)))
      atTop (𝓝 ((β * R_in - 1) * R₀)) := by
    have hRβ : (β * R_in - 1) * R₀ = R * β := by
      dsimp only [R₀]; field_simp [(sub_pos.mpr hα).ne']
    rw [hRβ]
    refine tendsto_log_floor_exp_div (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlogM) ?_ ?_
    · refine (hL.const_mul R).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with M hM1
      have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
      field_simp [hMp.ne']
    · filter_upwards [eventually_ge_atTop 1,
        hL_top.eventually_ge_atTop (Real.log 2 / R)] with M hM1 hLM
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
      have h1 : Real.log 2 ≤ R * (L M : ℝ) := by
        have := mul_le_mul_of_nonneg_left hLM hR_pos.le
        rwa [mul_div_cancel₀ _ hR_pos.ne'] at this
      have h2 := le_mul_of_one_le_right (mul_nonneg hR_pos.le (Nat.cast_nonneg (L M)))
        (by exact_mod_cast hM1 : (1 : ℝ) ≤ M)
      linarith
  exact tendsto_superlinear_error_exponent hβ hα hR₀ W hW hL hN hQ
    (Filter.Eventually.of_forall fun _ ↦ le_rfl) hJ

end MainTheorem

end Papers.arxiv_2409_01223
