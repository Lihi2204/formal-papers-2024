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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Constant-Rate Error Exponent for Concatenated DNA Storage Codes

This module formalizes the constant-rate achievability proof and matching error-exponent theorem
(`thm:main_result`) from Ling and Scarlett (`arXiv:2409.01223`) under standard Lean axioms:

1. **Maximum support-overlap decoder (`eq:dec_rule`, `lem:sufficient_decoding_success`)**:
   the outer decoder `maxSupportOverlapDecoder` maximizing `|S ∩ A_i|`, realization observables
   (`sampledSet`, `decodedSet`, `distinctSampledCount`, `seqErrCount`), symmetric-difference
   bounds (`|S₀ \ S| ≤ T`, `|S \ S₀| ≤ T`), and the sufficient decoding condition
   `sufficient_decoding_success`.
2. **Non-asymptotic achievability and converse bounds (`sec:ach`)**:
   super-exponential sequencing-error tail bound `seqErrCount_tail_le`
   (`(2 ^ N) * (maxInnerErrProb W IC) ^ k`), sampling outage identity
   `distinctSampledCount_le_eq`, finite-`M` error-probability upper bound
   `avgErrProb_le_two_pow_mul_maxInnerErrProb_add_ballsBinsLeProb`, and non-asymptotic /
   asymptotic genie converse wrappers (`genie_converse_optConcatErrProb`,
   `constant_rate_converse_optConcatErrProb`).
3. **Constant-rate asymptotic achievability and `thm:main_result`**:
   (`tendsto_constant_rate_error_exponent_of_scaling`, `tendsto_constant_rate_error_exponent`,
   `tendsto_constant_rate_error_exponent_of_rate`), and the positive-exponent rate threshold
   corollary (`positive_exponent_of_rate_lt`, `eq:rate_achieved`).

## Main declarations

- `Papers.arxiv_2409_01223.sampledSet`,
  `Papers.arxiv_2409_01223.decodedSet`,
  `Papers.arxiv_2409_01223.distinctSampledCount`,
  `Papers.arxiv_2409_01223.seqErrCount`,
  `Papers.arxiv_2409_01223.maxSupportOverlapDecoder`,
  `Papers.arxiv_2409_01223.sufficient_decoding_success`.
- `Papers.arxiv_2409_01223.sampleOutputJointLaw`,
  `Papers.arxiv_2409_01223.seqErrCount_tail_le`,
  `Papers.arxiv_2409_01223.distinctSampledCount_le_eq`,
  `Papers.arxiv_2409_01223.avgErrProb_le_two_pow_mul_maxInnerErrProb_add_ballsBinsLeProb`.
- `Papers.arxiv_2409_01223.genie_converse_optConcatErrProb`,
  `Papers.arxiv_2409_01223.constant_rate_converse_optConcatErrProb`,
  `Papers.arxiv_2409_01223.constant_rate_achievability_optConcatErrProbIndexBased`,
  `Papers.arxiv_2409_01223.tendsto_constant_rate_error_exponent_of_scaling`,
  `Papers.arxiv_2409_01223.tendsto_constant_rate_error_exponent`,
  `Papers.arxiv_2409_01223.tendsto_constant_rate_error_exponent_of_rate`,
  `Papers.arxiv_2409_01223.positive_exponent_of_rate_lt`,
  `Papers.arxiv_2409_01223.witness_constant_rate_noiseless_binary`.

## Source correspondence

- `isit_part.tex` (`arXiv:2409.01223`):
  - `\label{eq:dec_rule}`: `maxSupportOverlapDecoder`,
    `card_inter_le_maxSupportOverlapDecoder`, `maxSupportOverlapDecoder_eq_of_strict_max`.
  - `\label{lem:sufficient_decoding_success}`: `sufficient_decoding_success`.
  - `\label{eq:p_super_exp}`: `seqErrCount_tail_le`.
  - `\label{sec:ach}`: `distinctSampledCount_le_eq`,
    `avgErrProb_le_two_pow_mul_maxInnerErrProb_add_ballsBinsLeProb`,
    `constant_rate_achievability_optConcatErrProbIndexBased`.
  - `\label{thm:main_result}`: `tendsto_constant_rate_error_exponent_of_scaling`,
    `tendsto_constant_rate_error_exponent`, `tendsto_constant_rate_error_exponent_of_rate`.
  - `\label{eq:rate_achieved}`: `positive_exponent_of_rate_lt`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2409_01223

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Finset Topology

/-! ### 1. Maximum Support-Overlap Decoder and Sufficient Condition -/

section DecodingRule

/-- Set of distinct molecules sampled before sequencing errors (`S₀`) in realization `z`. -/
def sampledSet {Q N : ℕ} (z : Fin N → Fin Q × Fin Q) : Finset (Fin Q) :=
  Finset.univ.image fun r ↦ (z r).1

theorem sampledSet_def {Q N : ℕ} (z : Fin N → Fin Q × Fin Q) :
    sampledSet z = Finset.univ.image fun r ↦ (z r).1 := by rfl

@[simp, grind =]
theorem mem_sampledSet_iff {Q N : ℕ} (z : Fin N → Fin Q × Fin Q) (x : Fin Q) :
    x ∈ sampledSet z ↔ ∃ r : Fin N, (z r).1 = x := by
  simp [sampledSet_def]

/-- Set of distinct molecules decoded after sequencing errors (`S`) in realization `z`. -/
def decodedSet {Q N : ℕ} (z : Fin N → Fin Q × Fin Q) : Finset (Fin Q) :=
  Finset.univ.image fun r ↦ (z r).2

theorem decodedSet_def {Q N : ℕ} (z : Fin N → Fin Q × Fin Q) :
    decodedSet z = Finset.univ.image fun r ↦ (z r).2 := by rfl

@[simp, grind =]
theorem mem_decodedSet_iff {Q N : ℕ} (z : Fin N → Fin Q × Fin Q) (x : Fin Q) :
    x ∈ decodedSet z ↔ ∃ r : Fin N, (z r).2 = x := by
  simp [decodedSet_def]

/-- Number of distinct molecules sampled before sequencing errors (`K = |S₀|`). -/
def distinctSampledCount {Q N : ℕ} (z : Fin N → Fin Q × Fin Q) : ℕ :=
  (sampledSet z).card

theorem distinctSampledCount_def {Q N : ℕ} (z : Fin N → Fin Q × Fin Q) :
    distinctSampledCount z = (Finset.univ.image fun r ↦ (z r).1).card := by rfl

theorem distinctSampledCount_eq_card_sampledSet {Q N : ℕ} (z : Fin N → Fin Q × Fin Q) :
    distinctSampledCount z = (sampledSet z).card := by rfl

/-- Number of sequencing errors (`T = #{r | (z r).2 ≠ (z r).1}`) in realization `z`. -/
def seqErrCount {Q N : ℕ} (z : Fin N → Fin Q × Fin Q) : ℕ :=
  #{r : Fin N | (z r).2 ≠ (z r).1}

theorem seqErrCount_def {Q N : ℕ} (z : Fin N → Fin Q × Fin Q) :
    seqErrCount z = #{r : Fin N | (z r).2 ≠ (z r).1} := by rfl

/-- Maximum support-overlap outer decoder (`eq:dec_rule`): chooses an index `i : Fin J` maximizing
`|(Finset.univ.image y) ∩ (C i).1.toFinset|` whenever `0 < J`. -/
noncomputable def maxSupportOverlapDecoder {Q M J N : ℕ} (hJ : 0 < J)
    (C : OuterCodebook Q M J) (y : Fin N → Fin Q) : Fin J :=
  have : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp hJ
  Classical.choose <|
    Finset.exists_max_image (Finset.univ : Finset (Fin J))
      (fun i ↦ (Finset.univ.image y ∩ (C i).1.toFinset).card) Finset.univ_nonempty

/-- Every codeword `C j` has support overlap at most that of `maxSupportOverlapDecoder hJ C y`. -/
theorem card_inter_le_maxSupportOverlapDecoder {Q M J N : ℕ} (hJ : 0 < J)
    (C : OuterCodebook Q M J) (y : Fin N → Fin Q) (j : Fin J) :
    (Finset.univ.image y ∩ (C j).1.toFinset).card ≤
      (Finset.univ.image y ∩ (C (maxSupportOverlapDecoder hJ C y)).1.toFinset).card := by
  have : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp hJ
  exact (Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset (Fin J))
    (fun i ↦ (Finset.univ.image y ∩ (C i).1.toFinset).card) Finset.univ_nonempty)).2
    j (Finset.mem_univ j)

/-- If codeword `C i` strictly beats every other codeword `C j` (`j ≠ i`) in support overlap with
`y`, then `maxSupportOverlapDecoder hJ C y = i`. -/
theorem maxSupportOverlapDecoder_eq_of_strict_max {Q M J N : ℕ} (hJ : 0 < J)
    {C : OuterCodebook Q M J} {y : Fin N → Fin Q} {i : Fin J}
    (hlt : ∀ j : Fin J, j ≠ i →
      (Finset.univ.image y ∩ (C j).1.toFinset).card <
        (Finset.univ.image y ∩ (C i).1.toFinset).card) :
    maxSupportOverlapDecoder hJ C y = i := by
  by_contra hne
  have h1 := hlt (maxSupportOverlapDecoder hJ C y) hne
  have h2 := card_inter_le_maxSupportOverlapDecoder hJ C y i
  omega

/-- Each molecule in `S₀ \ S` witnesses at least one sequencing error, so `|S₀ \ S| ≤ T`. -/
theorem card_sampledSet_sdiff_decodedSet_le {Q N : ℕ} (z : Fin N → Fin Q × Fin Q) :
    (sampledSet z \ decodedSet z).card ≤ seqErrCount z := by
  have hsub : sampledSet z \ decodedSet z ⊆
      (Finset.univ.filter fun r : Fin N ↦ (z r).2 ≠ (z r).1).image fun r ↦ (z r).1 := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hx₀, hxS⟩
    obtain ⟨r, hr⟩ := (mem_sampledSet_iff z x).mp hx₀
    have hne : (z r).2 ≠ (z r).1 := fun heq ↦
      hxS ((mem_decodedSet_iff z x).mpr ⟨r, heq.trans hr⟩)
    exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩, hr⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Each molecule in `S \ S₀` witnesses at least one sequencing error, so `|S \ S₀| ≤ T`. -/
theorem card_decodedSet_sdiff_sampledSet_le {Q N : ℕ} (z : Fin N → Fin Q × Fin Q) :
    (decodedSet z \ sampledSet z).card ≤ seqErrCount z := by
  have hsub : decodedSet z \ sampledSet z ⊆
      (Finset.univ.filter fun r : Fin N ↦ (z r).2 ≠ (z r).1).image fun r ↦ (z r).2 := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxS, hx₀⟩
    obtain ⟨r, hr⟩ := (mem_decodedSet_iff z x).mp hxS
    have hne : (z r).2 ≠ (z r).1 := fun heq ↦
      hx₀ ((mem_sampledSet_iff z x).mpr ⟨r, heq.symm.trans hr⟩)
    exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩, hr⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Lemma `lem:sufficient_decoding_success` (`isit_part.tex:367-393`):
if `C` is multiset-free, every sampled molecule belongs to `C i`, `T ≤ ε * M`,
`K ≥ (R₀ + 3 * ε) * M`, and `|A_i ∩ A_j| < (R₀ + ε) * M` for all `j ≠ i`, then
`|S ∩ A_j| < |S ∩ A_i|` for every `j ≠ i` and `maxSupportOverlapDecoder` recovers `i`. -/
theorem sufficient_decoding_success {Q M J N : ℕ} (hJ : 0 < J)
    {C : OuterCodebook Q M J} (hC : IsMultisetFree C) {R₀ ε : ℝ}
    {i : Fin J} {z : Fin N → Fin Q × Fin Q}
    (hz : ∀ r : Fin N, (z r).1 ∈ (C i).1)
    (hT : (seqErrCount z : ℝ) ≤ ε * M)
    (hK : (R₀ + 3 * ε) * M ≤ (distinctSampledCount z : ℝ))
    (hsep : ∀ j : Fin J, j ≠ i → (codewordInterCard (C i) (C j) : ℝ) < (R₀ + ε) * M) :
    (∀ j : Fin J, j ≠ i →
      (decodedSet z ∩ (C j).1.toFinset).card < (decodedSet z ∩ (C i).1.toFinset).card) ∧
      maxSupportOverlapDecoder hJ C (fun r ↦ (z r).2) = i := by
  have hS₀_sub : sampledSet z ⊆ (C i).1.toFinset := by
    intro x hx
    obtain ⟨r, rfl⟩ := (mem_sampledSet_iff z x).mp hx
    exact Multiset.mem_toFinset.mpr (hz r)
  have htrue_nat :
      distinctSampledCount z ≤ (decodedSet z ∩ (C i).1.toFinset).card + seqErrCount z := by
    have hsub : sampledSet z ⊆ (decodedSet z ∩ (C i).1.toFinset) ∪
        (sampledSet z \ decodedSet z) := by
      intro x hx
      by_cases hxS : x ∈ decodedSet z
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxS, hS₀_sub hx⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
    calc
      distinctSampledCount z = (sampledSet z).card := rfl
      _ ≤ ((decodedSet z ∩ (C i).1.toFinset) ∪ (sampledSet z \ decodedSet z)).card :=
          Finset.card_le_card hsub
      _ ≤ (decodedSet z ∩ (C i).1.toFinset).card + (sampledSet z \ decodedSet z).card :=
          Finset.card_union_le _ _
      _ ≤ (decodedSet z ∩ (C i).1.toFinset).card + seqErrCount z :=
          Nat.add_le_add_left (card_sampledSet_sdiff_decodedSet_le z) _
  have htrue_real : (R₀ + 2 * ε) * M ≤ ((decodedSet z ∩ (C i).1.toFinset).card : ℝ) := by
    have hnatR : (distinctSampledCount z : ℝ) ≤
        ((decodedSet z ∩ (C i).1.toFinset).card : ℝ) + (seqErrCount z : ℝ) := by
      exact_mod_cast htrue_nat
    linarith
  have hstrict : ∀ j : Fin J, j ≠ i →
      (decodedSet z ∩ (C j).1.toFinset).card < (decodedSet z ∩ (C i).1.toFinset).card := by
    intro j hj
    have hj_sub : decodedSet z ∩ (C j).1.toFinset ⊆
        ((C i).1.toFinset ∩ (C j).1.toFinset) ∪ (decodedSet z \ sampledSet z) := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxS, hxAj⟩
      by_cases hx₀ : x ∈ sampledSet z
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hS₀_sub hx₀, hxAj⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxS, hx₀⟩)
    have hj_nat : (decodedSet z ∩ (C j).1.toFinset).card ≤
        codewordInterCard (C i) (C j) + seqErrCount z := by
      rw [codewordInterCard_eq_toFinset_inter_card ((isMultisetFree_iff C).mp hC i)]
      calc
        (decodedSet z ∩ (C j).1.toFinset).card
          ≤ (((C i).1.toFinset ∩ (C j).1.toFinset) ∪ (decodedSet z \ sampledSet z)).card :=
            Finset.card_le_card hj_sub
        _ ≤ ((C i).1.toFinset ∩ (C j).1.toFinset).card + (decodedSet z \ sampledSet z).card :=
            Finset.card_union_le _ _
        _ ≤ ((C i).1.toFinset ∩ (C j).1.toFinset).card + seqErrCount z :=
            Nat.add_le_add_left (card_decodedSet_sdiff_sampledSet_le z) _
    have hj_real : ((decodedSet z ∩ (C j).1.toFinset).card : ℝ) < (R₀ + 2 * ε) * M := by
      have hnatR : ((decodedSet z ∩ (C j).1.toFinset).card : ℝ) ≤
          (codewordInterCard (C i) (C j) : ℝ) + (seqErrCount z : ℝ) := by
        exact_mod_cast hj_nat
      linarith [hsep j hj]
    exact Nat.cast_lt.mp (hj_real.trans_le htrue_real)
  refine ⟨hstrict, maxSupportOverlapDecoder_eq_of_strict_max hJ fun j hj ↦ ?_⟩
  simpa [decodedSet_def] using hstrict j hj

end DecodingRule

/-! ### 2. Non-Asymptotic Error Probability Upper Bound -/

section NonAsymptoticAchievability

private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (P : PMF α) :
    ∑ a : α, (P a).toReal = 1 := by
  have h1 : ∑ a : α, P a = 1 :=
    (tsum_fintype (L := SummationFilter.unconditional α) (fun a ↦ P a)).symm.trans P.tsum_coe
  rw [← ENNReal.toReal_sum fun a _ ↦ PMF.apply_ne_top P a, h1, ENNReal.toReal_one]

private lemma sum_toReal_filter_comp_eq_map {α β : Type*} [Fintype α] [Fintype β]
    (P : PMF α) (g : α → β) (p : β → Prop) [DecidablePred p] :
    (∑ a : α with p (g a), (P a).toReal) = ∑ b : β with p b, ((P.map g) b).toReal := by
  classical
  have hterm : ∀ b : β, ((P.map g) b).toReal = ∑ a : α with g a = b, (P a).toReal := fun b ↦ by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦
        (by split_ifs; exacts [PMF.apply_ne_top P a, ENNReal.zero_ne_top]),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : g a = b
    · simp [h]
    · have hne : b ≠ g a := Ne.symm h
      simp [h, hne]
  simp_rw [hterm]
  have hdisj : Set.PairwiseDisjoint (Finset.univ.filter p : Set β)
      (fun b ↦ Finset.univ.filter fun a : α ↦ g a = b) :=
    fun _ _ _ _ hb ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hb (h1.symm.trans h2)
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  exact ⟨fun hp ↦ ⟨g a, hp, rfl⟩, fun ⟨_, hp, hga⟩ ↦ hga ▸ hp⟩

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α]
    (s t : Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s ∪ t, f a ≤ (∑ a ∈ s, f a) + ∑ a ∈ t, f a := by
  rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
  exact add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun a _ _ ↦ hf a)

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      exact (sum_union_le_of_nonneg (t i) (s.biUnion t) f hf).trans (add_le_add le_rfl ih)

/-- Joint distribution on `Fin N → Fin Q × β` of `N` i.i.d. molecules sampled from `A` together
with their outputs through discrete channel `T : Fin Q → PMF β`. -/
noncomputable def sampleOutputJointLaw {β : Type*} [Fintype β] {Q M : ℕ} (N : ℕ)
    (A : Multiset (Fin Q)) (hA : A.card = M) (hM : 0 < M) (T : Fin Q → PMF β) :
    PMF (Fin N → Fin Q × β) :=
  sampleLaw N ((singleSamplePMF A hA hM).bind fun x ↦ (T x).map fun y ↦ (x, y))

theorem sampleOutputJointLaw_def {β : Type*} [Fintype β] {Q M : ℕ} (N : ℕ)
    (A : Multiset (Fin Q)) (hA : A.card = M) (hM : 0 < M) (T : Fin Q → PMF β) :
    sampleOutputJointLaw N A hA hM T =
      sampleLaw N ((singleSamplePMF A hA hM).bind fun x ↦ (T x).map fun y ↦ (x, y)) := by rfl

/-- Explicit coordinatewise product formula for `sampleOutputJointLaw`. -/
@[simp, grind =]
theorem sampleOutputJointLaw_apply {β : Type*} [Fintype β] {Q M : ℕ} (N : ℕ)
    (A : Multiset (Fin Q)) (hA : A.card = M) (hM : 0 < M) (T : Fin Q → PMF β)
    (z : Fin N → Fin Q × β) :
    sampleOutputJointLaw N A hA hM T z =
      ∏ r : Fin N, singleSamplePMF A hA hM (z r).1 * T (z r).1 (z r).2 := by
  classical
  rw [sampleOutputJointLaw_def, sampleLaw_apply]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [PMF.bind_apply, tsum_fintype]
  have hmap : ∀ x : Fin Q,
      ((T x).map fun y ↦ (x, y)) (z r) = if x = (z r).1 then T (z r).1 (z r).2 else 0 := by
    intro x
    rw [PMF.map_apply, tsum_fintype]
    by_cases hx : x = (z r).1
    · subst hx
      rw [ite_eq_left rfl, Finset.sum_eq_single (z r).2]
      · simp
      · intro y _ hy
        simp [Prod.ext_iff, hy.symm]
      · intro hmem
        exact absurd (Finset.mem_univ (z r).2) hmem
    · rw [ite_eq_right hx]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hne : z r ≠ (x, y) := fun heq ↦ hx (congrArg Prod.fst heq).symm
      simp [hne]
  simp_rw [hmap]
  rw [Finset.sum_eq_single (z r).1]
  · simp
  · intro x _ hx
    simp [hx]
  · intro hmem
    exact absurd (Finset.mem_univ (z r).1) hmem

/-- The input-molecule marginal of `sampleOutputJointLaw` is
`sampleLaw N (singleSamplePMF A hA hM)`. -/
theorem sampleOutputJointLaw_map_fst {β : Type*} [Fintype β] {Q M : ℕ} (N : ℕ)
    (A : Multiset (Fin Q)) (hA : A.card = M) (hM : 0 < M) (T : Fin Q → PMF β) :
    (sampleOutputJointLaw N A hA hM T).map (fun z r ↦ (z r).1) =
      sampleLaw N (singleSamplePMF A hA hM) := by
  rw [sampleOutputJointLaw_def, sampleLaw_map]
  congr 1
  rw [PMF.map_bind]
  have hfun : (fun a : Fin Q ↦ ((T a).map fun y ↦ (a, y)).map Prod.fst) = PMF.pure := by
    funext a
    rw [PMF.map_comp]
    exact PMF.map_const (T a) a
  rw [hfun, PMF.bind_pure]

/-- The channel-output marginal of `sampleOutputJointLaw` is `outputLaw N A hA hM T`. -/
theorem sampleOutputJointLaw_map_snd {β : Type*} [Fintype β] {Q M : ℕ} (N : ℕ)
    (A : Multiset (Fin Q)) (hA : A.card = M) (hM : 0 < M) (T : Fin Q → PMF β) :
    (sampleOutputJointLaw N A hA hM T).map (fun z r ↦ (z r).2) = outputLaw N A hA hM T := by
  rw [sampleOutputJointLaw_def, outputLaw_def, sampleLaw_map]
  congr 1
  rw [PMF.map_bind]
  have hfun : (fun a : Fin Q ↦ ((T a).map fun y ↦ (a, y)).map Prod.snd) = T := by
    funext a
    rw [PMF.map_comp]
    exact PMF.map_id (T a)
  rw [hfun]

/-- Every input coordinate in the support of `sampleOutputJointLaw N A hA hM T` belongs to `A`. -/
theorem sampleOutputJointLaw_mem_of_ne_zero {β : Type*} [Fintype β] {Q M N : ℕ}
    {A : Multiset (Fin Q)} {hA : A.card = M} {hM : 0 < M} {T : Fin Q → PMF β}
    {z : Fin N → Fin Q × β} (hz : sampleOutputJointLaw N A hA hM T z ≠ 0) (r : Fin N) :
    (z r).1 ∈ A := by
  rw [sampleOutputJointLaw_apply, Finset.prod_ne_zero_iff] at hz
  have hfac := left_ne_zero_of_mul (hz r (Finset.mem_univ r))
  rw [singleSamplePMF_apply] at hfac
  have hcnt : A.count (z r).1 ≠ 0 := by
    intro h0
    apply hfac
    simp [h0]
  exact Multiset.count_pos.mp (Nat.pos_of_ne_zero hcnt)

private lemma joint_subset_err_prob_le {𝒳 𝒴 : Type*} {L Q M N : ℕ} (hM : 0 < M)
    (A : OuterCodeword Q M) (W : (Fin L → 𝒳) → PMF 𝒴) (IC : InnerCode 𝒳 L 𝒴 Q)
    (I : Finset (Fin N)) :
    (∑ z : Fin N → Fin Q × Fin Q with ∀ r ∈ I, (z r).2 ≠ (z r).1,
      (sampleOutputJointLaw N A.1 A.2 hM (innerTransition W IC) z).toReal) ≤
      (maxInnerErrProb W IC) ^ I.card := by
  classical
  let P : Fin Q × Fin Q → ℝ≥0∞ :=
    fun p ↦ singleSamplePMF A.1 A.2 hM p.1 * innerTransition W IC p.1 p.2
  let w : Fin N → Fin Q × Fin Q → ℝ≥0∞ :=
    fun r p ↦ if r ∈ I → p.2 ≠ p.1 then P p else 0
  have hsumE : (∑ z : Fin N → Fin Q × Fin Q with ∀ r ∈ I, (z r).2 ≠ (z r).1,
      sampleOutputJointLaw N A.1 A.2 hM (innerTransition W IC) z) =
      ∏ r : Fin N, ∑ p : Fin Q × Fin Q, w r p := by
    rw [Fintype.prod_sum w, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : ∀ r ∈ I, (z r).2 ≠ (z r).1
    · rw [ite_eq_left hz, sampleOutputJointLaw_apply]
      exact Finset.prod_congr rfl fun r _ ↦ by
        dsimp [w, P]
        rw [ite_eq_left fun hr ↦ hz r hr]
    · rw [ite_eq_right hz]
      push Not at hz
      rcases hz with ⟨r, hrI, hreq⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ r) (by simp [w, hrI, hreq])).symm
  have hsumR : (∑ z : Fin N → Fin Q × Fin Q with ∀ r ∈ I, (z r).2 ≠ (z r).1,
      (sampleOutputJointLaw N A.1 A.2 hM (innerTransition W IC) z).toReal) =
      ∏ r : Fin N, (∑ p : Fin Q × Fin Q, w r p).toReal := by
    rw [← ENNReal.toReal_sum fun z _ ↦ PMF.apply_ne_top _ z, hsumE,
      ENNReal.toReal_prod]
  have hfac_le : ∀ r : Fin N,
      (∑ p : Fin Q × Fin Q, w r p).toReal ≤ if r ∈ I then maxInnerErrProb W IC else 1 := by
    intro r
    by_cases hr : r ∈ I
    · rw [ite_eq_left hr]
      have hcoord : (∑ p : Fin Q × Fin Q, w r p).toReal =
          ∑ x : Fin Q, (singleSamplePMF A.1 A.2 hM x).toReal * innerCodewordErrProb W IC x := by
        have hE : (∑ p : Fin Q × Fin Q, w r p) =
            ∑ x : Fin Q, singleSamplePMF A.1 A.2 hM x *
              ∑ y : Fin Q, if y ≠ x then innerTransition W IC x y else 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hy : y ≠ x
          · simp [w, P, hr, hy]
          · simp [w, hr, hy]
        rw [hE, ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (ENNReal.sum_ne_top.mpr fun y _ ↦ by
            split_ifs; exacts [PMF.apply_ne_top _ _, ENNReal.zero_ne_top])]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [ENNReal.toReal_mul]
        congr 1
        rw [ENNReal.toReal_sum fun y _ ↦ by
          split_ifs; exacts [PMF.apply_ne_top _ _, ENNReal.zero_ne_top],
          innerCodewordErrProb_def]
        have htot : ∑ y : Fin Q, (innerTransition W IC x y).toReal = 1 :=
          sum_pmf_toReal_eq_one (innerTransition W IC x)
        have hsplit : ∑ y : Fin Q, (if y ≠ x then innerTransition W IC x y else 0).toReal =
            (∑ y : Fin Q, (innerTransition W IC x y).toReal) -
              (innerTransition W IC x x).toReal := by
          rw [← Finset.sum_erase_add (a := x) (s := Finset.univ)
            (f := fun y ↦ (innerTransition W IC x y).toReal) (Finset.mem_univ x),
            add_sub_cancel_right, ← Finset.sum_erase_add (a := x) (s := Finset.univ)
            (f := fun y ↦ (if y ≠ x then innerTransition W IC x y else 0).toReal)
            (Finset.mem_univ x)]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, ENNReal.toReal_zero, add_zero]
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [ite_eq_left (Finset.mem_erase.mp hy).1]
        linarith
      rw [hcoord]
      calc
        ∑ x : Fin Q, (singleSamplePMF A.1 A.2 hM x).toReal * innerCodewordErrProb W IC x
          ≤ ∑ x : Fin Q, (singleSamplePMF A.1 A.2 hM x).toReal * maxInnerErrProb W IC :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
              (innerCodewordErrProb_le_maxInnerErrProb W IC x) ENNReal.toReal_nonneg
        _ = (∑ x : Fin Q, (singleSamplePMF A.1 A.2 hM x).toReal) * maxInnerErrProb W IC :=
            (Finset.sum_mul _ _ _).symm
        _ = maxInnerErrProb W IC := by rw [sum_pmf_toReal_eq_one, one_mul]
    · rw [ite_eq_right hr]
      have h1 : (∑ p : Fin Q × Fin Q, w r p) = 1 := by
        have hw : ∀ p : Fin Q × Fin Q, w r p = P p := fun p ↦ ite_eq_left fun h ↦ absurd h hr
        simp_rw [hw, Fintype.sum_prod_type]
        have hsum_y : ∀ x : Fin Q,
            (∑ y : Fin Q, singleSamplePMF A.1 A.2 hM x * innerTransition W IC x y) =
              singleSamplePMF A.1 A.2 hM x := fun x ↦ by
          rw [← Finset.mul_sum]
          have hy : (∑ y : Fin Q, innerTransition W IC x y) = 1 :=
            (tsum_fintype (L := SummationFilter.unconditional (Fin Q))
              (fun y ↦ innerTransition W IC x y)).symm.trans (innerTransition W IC x).tsum_coe
          rw [hy, mul_one]
        simp_rw [P, hsum_y]
        exact (tsum_fintype (L := SummationFilter.unconditional (Fin Q))
          (fun x ↦ singleSamplePMF A.1 A.2 hM x)).symm.trans (singleSamplePMF A.1 A.2 hM).tsum_coe
      rw [h1, ENNReal.toReal_one]
  rw [hsumR]
  calc
    ∏ r : Fin N, (∑ p : Fin Q × Fin Q, w r p).toReal
      ≤ ∏ r : Fin N, (if r ∈ I then maxInnerErrProb W IC else 1) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun r _ ↦ hfac_le r
    _ = (maxInnerErrProb W IC) ^ I.card := by simp [Finset.prod_ite_mem]

/-- Super-exponential sequencing-error tail bound (`eq:p_super_exp`, `isit_part.tex:442-448`):
`P(k ≤ seqErrCount z) ≤ 2 ^ N * (maxInnerErrProb W IC) ^ k`. -/
theorem seqErrCount_tail_le {𝒳 𝒴 : Type*} {L Q M N : ℕ} (hM : 0 < M)
    (A : OuterCodeword Q M) (W : (Fin L → 𝒳) → PMF 𝒴) (IC : InnerCode 𝒳 L 𝒴 Q) (k : ℕ) :
    (∑ z : Fin N → Fin Q × Fin Q with k ≤ seqErrCount z,
      (sampleOutputJointLaw N A.1 A.2 hM (innerTransition W IC) z).toReal) ≤
      (2 ^ N : ℝ) * (maxInnerErrProb W IC) ^ k := by
  classical
  have hsub : (Finset.univ.filter fun z : Fin N → Fin Q × Fin Q ↦ k ≤ seqErrCount z) ⊆
      ((Finset.univ : Finset (Fin N)).powersetCard k).biUnion fun I ↦
        Finset.univ.filter fun z : Fin N → Fin Q × Fin Q ↦ ∀ r ∈ I, (z r).2 ≠ (z r).1 := by
    intro z hz
    have hcard : k ≤ (Finset.univ.filter fun r : Fin N ↦ (z r).2 ≠ (z r).1).card := by
      simpa [seqErrCount_def] using (Finset.mem_filter.mp hz).2
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hcard
    exact Finset.mem_biUnion.mpr ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hIcard⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun r hr ↦ (Finset.mem_filter.mp (hIsub hr)).2⟩⟩
  have hsum_le :
      (∑ z : Fin N → Fin Q × Fin Q with k ≤ seqErrCount z,
        (sampleOutputJointLaw N A.1 A.2 hM (innerTransition W IC) z).toReal) ≤
        ∑ I ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
          ∑ z : Fin N → Fin Q × Fin Q with ∀ r ∈ I, (z r).2 ≠ (z r).1,
            (sampleOutputJointLaw N A.1 A.2 hM (innerTransition W IC) z).toReal :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg).trans
      (sum_biUnion_le_of_nonneg _ _ _ fun _ ↦ ENNReal.toReal_nonneg)
  calc
    (∑ z : Fin N → Fin Q × Fin Q with k ≤ seqErrCount z,
        (sampleOutputJointLaw N A.1 A.2 hM (innerTransition W IC) z).toReal)
      ≤ ∑ I ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
          ∑ z : Fin N → Fin Q × Fin Q with ∀ r ∈ I, (z r).2 ≠ (z r).1,
            (sampleOutputJointLaw N A.1 A.2 hM (innerTransition W IC) z).toReal := hsum_le
    _ ≤ ∑ _I ∈ (Finset.univ : Finset (Fin N)).powersetCard k, (maxInnerErrProb W IC) ^ k :=
        Finset.sum_le_sum fun I hI ↦
          (joint_subset_err_prob_le hM A W IC I).trans_eq
            (by rw [(Finset.mem_powersetCard.mp hI).2])
    _ = (N.choose k : ℝ) * (maxInnerErrProb W IC) ^ k := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ (2 ^ N : ℝ) * (maxInnerErrProb W IC) ^ k := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (maxInnerErrProb_nonneg W IC) k)
        exact_mod_cast Nat.choose_le_two_pow N k

private lemma distinctSampledCount_le_eq_of_map_fst {Q M N : ℕ} (hM : 0 < M)
    {A : OuterCodeword Q M} (hA : A.1.Nodup) (P : PMF (Fin N → Fin Q × Fin Q))
    (hP : P.map (fun z r ↦ (z r).1) = sampleLaw N (singleSamplePMF A.1 A.2 hM))
    (K_s : ℕ) :
    (∑ z : Fin N → Fin Q × Fin Q with distinctSampledCount z ≤ K_s, (P z).toReal) =
      ballsBinsLeProb N M K_s := by
  classical
  have h1 : (∑ z : Fin N → Fin Q × Fin Q with distinctSampledCount z ≤ K_s, (P z).toReal) =
      ∑ x : Fin N → Fin Q with (Finset.univ.image x).card ≤ K_s,
        (sampleLaw N (singleSamplePMF A.1 A.2 hM) x).toReal := by
    rw [← hP]
    exact sum_toReal_filter_comp_eq_map P (fun z r ↦ (z r).1)
      (fun x ↦ (Finset.univ.image x).card ≤ K_s)
  obtain ⟨ℓ, hℓ⟩ := exists_listing A.1 A.2
  have hℓ_inj : Function.Injective ℓ := by
    have hcard : (Finset.univ.image ℓ).card = (Finset.univ : Finset (Fin M)).card := by
      have himg : Finset.univ.image ℓ = A.1.toFinset := by
        ext q
        simp [← hℓ]
      rw [himg, Multiset.toFinset_card_of_nodup hA, A.2, Finset.card_univ, Fintype.card_fin]
    exact fun i j hij ↦ Finset.card_image_iff.mp hcard (Finset.mem_coe.mpr (Finset.mem_univ i))
      (Finset.mem_coe.mpr (Finset.mem_univ j)) hij
  have hmap : sampleLaw N (singleSamplePMF A.1 A.2 hM) =
      (sampleLaw N (uniformFinPMF hM)).map (fun s r ↦ ℓ (s r)) := by
    rw [singleSamplePMF_eq_map_uniform A.1 A.2 hM hℓ, sampleLaw_map]
  have h2 : (∑ x : Fin N → Fin Q with (Finset.univ.image x).card ≤ K_s,
        (sampleLaw N (singleSamplePMF A.1 A.2 hM) x).toReal) =
      ∑ s : Fin N → Fin M with occupiedBinCount s ≤ K_s,
        (sampleLaw N (uniformFinPMF hM) s).toReal := by
    rw [hmap, ← sum_toReal_filter_comp_eq_map (sampleLaw N (uniformFinPMF hM))
      (fun s r ↦ ℓ (s r)) (fun x ↦ (Finset.univ.image x).card ≤ K_s)]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext s
    have himg : (Finset.univ.image fun r ↦ ℓ (s r)) = (Finset.univ.image s).image ℓ := by
      ext q; simp
    rw [Finset.mem_filter, Finset.mem_filter, himg, Finset.card_image_of_injective _ hℓ_inj,
      occupiedBinCount_def]
  rw [h1, h2, sum_sampleLaw_uniform_occupiedBinCount_le hM N K_s]

/-- Sampling outage probability identity under `jointSampleOutputLaw` for a multiset-free
codeword `A`: `P(distinctSampledCount z ≤ K_s) = ballsBinsLeProb N M K_s`. -/
theorem distinctSampledCount_le_eq {𝒳 𝒴 : Type*} {L Q M N : ℕ} (hM : 0 < M)
    {A : OuterCodeword Q M} (hA : A.1.Nodup) (W : (Fin L → 𝒳) → PMF 𝒴)
    (IC : InnerCode 𝒳 L 𝒴 Q) (K_s : ℕ) :
    (∑ z : Fin N → Fin Q × Fin Q with distinctSampledCount z ≤ K_s,
      (jointSampleOutputLaw N A.1 A.2 hM (innerTransition W IC) z).toReal) =
      ballsBinsLeProb N M K_s :=
  distinctSampledCount_le_eq_of_map_fst hM hA _
    (jointSampleOutputLaw_map_fst N A.1 A.2 hM (innerTransition W IC)) K_s

/-- Sampling outage probability identity under `sampleOutputJointLaw` for a multiset-free
codeword `A`. -/
theorem distinctSampledCount_le_eq_sampleOutputJointLaw {𝒳 𝒴 : Type*} {L Q M N : ℕ} (hM : 0 < M)
    {A : OuterCodeword Q M} (hA : A.1.Nodup) (W : (Fin L → 𝒳) → PMF 𝒴)
    (IC : InnerCode 𝒳 L 𝒴 Q) (K_s : ℕ) :
    (∑ z : Fin N → Fin Q × Fin Q with distinctSampledCount z ≤ K_s,
      (sampleOutputJointLaw N A.1 A.2 hM (innerTransition W IC) z).toReal) =
      ballsBinsLeProb N M K_s :=
  distinctSampledCount_le_eq_of_map_fst hM hA _
    (sampleOutputJointLaw_map_fst N A.1 A.2 hM (innerTransition W IC)) K_s

/-- Non-asymptotic conditional error probability bound for `maxSupportOverlapDecoder`. -/
theorem condErrProb_maxSupportOverlapDecoder_le
    {𝒳 𝒴 : Type*} {L Q M J N : ℕ} (hM : 0 < M) (hJ : 0 < J)
    {C : OuterCodebook Q M J} (hC : IsMultisetFree C)
    (W : (Fin L → 𝒳) → PMF 𝒴) (IC : InnerCode 𝒳 L 𝒴 Q)
    {R₀ ε : ℝ} (hε : 0 < ε) (i : Fin J)
    (hsep : ∀ j : Fin J, j ≠ i → (codewordInterCard (C i) (C j) : ℝ) < (R₀ + ε) * M) :
    condErrProb hM (C i) (innerTransition W IC)
        (detDecoder (maxSupportOverlapDecoder (N := N) hJ C)) i ≤
      (2 ^ N : ℝ) * (maxInnerErrProb W IC) ^ (⌊ε * (M : ℝ)⌋₊ + 1) +
        ballsBinsLeProb N M ⌊(R₀ + 3 * ε) * (M : ℝ)⌋₊ := by
  classical
  set P := sampleOutputJointLaw N (C i).1 (C i).2 hM (innerTransition W IC)
  let dec := maxSupportOverlapDecoder (N := N) hJ C
  have hcond : condErrProb hM (C i) (innerTransition W IC) (detDecoder dec) i =
      ∑ z : Fin N → Fin Q × Fin Q with dec (fun r ↦ (z r).2) ≠ i, (P z).toReal := by
    have hmap : ((outputLaw N (C i).1 (C i).2 hM (innerTransition W IC)).bind
        (detDecoder dec)) = P.map (fun z ↦ dec (fun r ↦ (z r).2)) := by
      have hbind : ∀ μ : PMF (Fin N → Fin Q),
          μ.bind (detDecoder dec) = μ.map dec := fun μ ↦ by
        rw [show detDecoder dec = PMF.pure ∘ dec from funext (detDecoder_apply dec),
          PMF.bind_pure_comp]
      rw [hbind, ← sampleOutputJointLaw_map_snd N (C i).1 (C i).2 hM (innerTransition W IC),
        PMF.map_comp]
      rfl
    rw [condErrProb_def, hmap, ← sum_pmf_toReal_eq_one P]
    have hsum_eq : ((P.map (fun z ↦ dec (fun r ↦ (z r).2))) i).toReal =
        ∑ z : Fin N → Fin Q × Fin Q with dec (fun r ↦ (z r).2) = i, (P z).toReal := by
      have h := (sum_toReal_filter_comp_eq_map P (fun z ↦ dec (fun r ↦ (z r).2))
        (· = i)).symm
      simpa only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton] using h
    rw [hsum_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun z : Fin N → Fin Q × Fin Q ↦ dec (fun r ↦ (z r).2) = i)]
    simp
  let E₁ : Finset (Fin N → Fin Q × Fin Q) :=
    Finset.univ.filter fun z ↦ ⌊ε * (M : ℝ)⌋₊ + 1 ≤ seqErrCount z
  let E₂ : Finset (Fin N → Fin Q × Fin Q) :=
    Finset.univ.filter fun z ↦ distinctSampledCount z ≤ ⌊(R₀ + 3 * ε) * (M : ℝ)⌋₊
  have herr_sub : (Finset.univ.filter fun z : Fin N → Fin Q × Fin Q ↦
      P z ≠ 0 ∧ dec (fun r ↦ (z r).2) ≠ i) ⊆ E₁ ∪ E₂ := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨_, hPz, hdec⟩
    by_contra hnot
    have hnot1 : ¬ ⌊ε * (M : ℝ)⌋₊ + 1 ≤ seqErrCount z :=
      fun h ↦ hnot (Finset.mem_union_left E₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩))
    have hnot2 : ¬ distinctSampledCount z ≤ ⌊(R₀ + 3 * ε) * (M : ℝ)⌋₊ :=
      fun h ↦ hnot (Finset.mem_union_right E₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩))
    have hT : (seqErrCount z : ℝ) ≤ ε * (M : ℝ) := by
      by_contra hgt
      push Not at hgt
      exact hnot1 (Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr hgt))
    have hK : (R₀ + 3 * ε) * (M : ℝ) ≤ (distinctSampledCount z : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hle : distinctSampledCount z ≤ ⌊(R₀ + 3 * ε) * (M : ℝ)⌋₊ := by
        by_contra hgt
        push Not at hgt
        have hfl : (R₀ + 3 * ε) * (M : ℝ) < (distinctSampledCount z : ℝ) :=
          (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt)
        linarith
      exact hnot2 hle
    exact hdec (sufficient_decoding_success hJ hC
      (sampleOutputJointLaw_mem_of_ne_zero hPz) hT hK hsep).2
  have hsum_eq_nz :
      (∑ z : Fin N → Fin Q × Fin Q with dec (fun r ↦ (z r).2) ≠ i, (P z).toReal) =
        ∑ z : Fin N → Fin Q × Fin Q with P z ≠ 0 ∧ dec (fun r ↦ (z r).2) ≠ i, (P z).toReal := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hPz : P z = 0
    · simp [hPz]
    · simp [hPz]
  calc
    condErrProb hM (C i) (innerTransition W IC) (detDecoder dec) i
      = ∑ z : Fin N → Fin Q × Fin Q with P z ≠ 0 ∧ dec (fun r ↦ (z r).2) ≠ i, (P z).toReal :=
          hcond.trans hsum_eq_nz
    _ ≤ ∑ z ∈ E₁ ∪ E₂, (P z).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg herr_sub fun _ _ _ ↦ ENNReal.toReal_nonneg
    _ ≤ (∑ z ∈ E₁, (P z).toReal) + ∑ z ∈ E₂, (P z).toReal :=
          sum_union_le_of_nonneg E₁ E₂ (fun z ↦ (P z).toReal) fun _ ↦ ENNReal.toReal_nonneg
    _ ≤ (2 ^ N : ℝ) * (maxInnerErrProb W IC) ^ (⌊ε * (M : ℝ)⌋₊ + 1) +
          ballsBinsLeProb N M ⌊(R₀ + 3 * ε) * (M : ℝ)⌋₊ := by
        refine add_le_add ?_ ?_
        · exact seqErrCount_tail_le hM (C i) W IC (⌊ε * (M : ℝ)⌋₊ + 1)
        · exact (distinctSampledCount_le_eq_sampleOutputJointLaw hM
            ((isMultisetFree_iff C).mp hC i) W IC ⌊(R₀ + 3 * ε) * (M : ℝ)⌋₊).le

/-- Non-asymptotic average error probability upper bound (`isit_part.tex:462-465`) for any
multiset-free outer codebook with pairwise overlaps `< (R₀ + ε) * M`. -/
theorem avgErrProb_le_two_pow_mul_maxInnerErrProb_add_ballsBinsLeProb
    {𝒳 𝒴 : Type*} {L Q M J N : ℕ} (hM : 0 < M) (hJ : 0 < J)
    {C : OuterCodebook Q M J} (hC : IsMultisetFree C)
    (W : (Fin L → 𝒳) → PMF 𝒴) (IC : InnerCode 𝒳 L 𝒴 Q)
    {R₀ ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ i j : Fin J, i ≠ j → (codewordInterCard (C i) (C j) : ℝ) < (R₀ + ε) * M) :
    avgErrProb hM C (innerTransition W IC)
        (detDecoder (maxSupportOverlapDecoder (N := N) hJ C)) ≤
      (2 ^ N : ℝ) * (maxInnerErrProb W IC) ^ (⌊ε * (M : ℝ)⌋₊ + 1) +
        ballsBinsLeProb N M ⌊(R₀ + 3 * ε) * (M : ℝ)⌋₊ := by
  rw [avgErrProb_def]
  let b : ℝ := (2 ^ N : ℝ) * (maxInnerErrProb W IC) ^ (⌊ε * (M : ℝ)⌋₊ + 1) +
    ballsBinsLeProb N M ⌊(R₀ + 3 * ε) * (M : ℝ)⌋₊
  have hsum : ∑ i : Fin J, condErrProb hM (C i) (innerTransition W IC)
      (detDecoder (maxSupportOverlapDecoder (N := N) hJ C)) i ≤ ∑ _i : Fin J, b :=
    Finset.sum_le_sum fun i _ ↦
      condErrProb_maxSupportOverlapDecoder_le hM hJ hC W IC hε i fun j hj ↦ hsep i j hj.symm
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  calc
    (J : ℝ)⁻¹ * ∑ i : Fin J, condErrProb hM (C i) (innerTransition W IC)
        (detDecoder (maxSupportOverlapDecoder (N := N) hJ C)) i
      ≤ (J : ℝ)⁻¹ * ((J : ℝ) * b) := by
          refine mul_le_mul_of_nonneg_left (hsum.trans_eq ?_) (by positivity)
          simp
    _ = b := by rw [← mul_assoc, inv_mul_cancel₀ hJpos.ne', one_mul]

end NonAsymptoticAchievability

/-! ### 3. Converse Wrappers and Asymptotic Constant-Rate Theorem (`thm:main_result`) -/

section AsymptoticConstantRate

/-- Non-asymptotic genie converse lower bound for `optConcatErrProb`. -/
theorem genie_converse_optConcatErrProb {𝒳 𝒴 : Type*} {L Q M J : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hJ : 0 < J) (N K : ℕ)
    (W : (Fin L → 𝒳) → PMF 𝒴) (hIC : Nonempty (InnerCode 𝒳 L 𝒴 Q)) :
    (1 - ((∑ i ∈ Finset.range (K + 1), Q.choose i) * 2 ^ M : ℝ) / (J : ℝ)) *
        ballsBinsLeProb N M K ≤
      optConcatErrProb W Q M J N hM :=
  (genie_converse_optErrProb hQ hM hJ N K (noiselessChannel Q)).trans <| by
    rw [← optNoiselessErrProb_def]
    exact optNoiselessErrProb_le_optConcatErrProb hQ hM hJ W hIC

private lemma eventually_pos_of_log_scaling_local {α R₀ : ℝ} {Q J : ℕ → ℕ}
    (hα : 1 < α) (hR₀ : 0 < R₀)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M : ℝ) / Real.log (M : ℝ)) atTop (𝓝 α))
    (hJ : Tendsto (fun M : ℕ ↦ Real.log (J M : ℝ) / ((M : ℝ) * Real.log (M : ℝ)))
      atTop (𝓝 ((α - 1) * R₀))) :
    ∀ᶠ M : ℕ in atTop, 0 < Q M ∧ 0 < J M := by
  have hlog : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hQ.eventually (Ioi_mem_nhds (zero_lt_one.trans hα)),
    hJ.eventually (Ioi_mem_nhds (mul_pos (sub_pos.mpr hα) hR₀)),
    hlog.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)]
    with M hQM hJM hlogM hM1
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hlogMp : 0 < Real.log (M : ℝ) := by linarith
  have hlogQp := (lt_div_iff₀ hlogMp).mp hQM
  have hlogJp := (lt_div_iff₀ (mul_pos hMp hlogMp)).mp hJM
  rw [zero_mul] at hlogQp hlogJp
  refine ⟨?_, ?_⟩ <;> (by_contra h0; push Not at h0; have := Nat.le_zero.mp h0; simp_all)

/-- Constant-rate asymptotic genie converse for `optConcatErrProb`. -/
theorem constant_rate_converse_optConcatErrProb {𝒳 : Type*} {𝒴 : ℕ → Type*}
    {c α R₀ : ℝ} {L N Q J : ℕ → ℕ}
    (hc : 0 < c) (hα : 1 < α) (hR₀ : R₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hN : Tendsto (fun M : ℕ ↦ (N M : ℝ) / (M : ℝ)) atTop (𝓝 c))
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M : ℝ) / Real.log (M : ℝ)) atTop (𝓝 α))
    (hJ : Tendsto (fun M : ℕ ↦ Real.log (J M : ℝ) / ((M : ℝ) * Real.log (M : ℝ)))
      atTop (𝓝 ((α - 1) * R₀)))
    (W : ∀ l, (Fin l → 𝒳) → PMF (𝒴 l))
    (hIC : ∀ᶠ M : ℕ in atTop, Nonempty (InnerCode 𝒳 (L M) (𝒴 (L M)) (Q M))) :
    (∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      0 < optConcatErrProb (W (L M)) (Q M) M (J M) (N M) hM) ∧
    (∀ ε > 0, ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      -(1 / (M : ℝ)) * Real.log (optConcatErrProb (W (L M)) (Q M) M (J M) (N M) hM) ≤
        ballsBinsRate c R₀ + ε) := by
  obtain ⟨hpos0, hrate0⟩ := constant_rate_converse_optErrProb hc hα hR₀ hN hQ hJ
    (fun M ↦ noiselessChannel (Q M))
  have hQJ := eventually_pos_of_log_scaling_local hα hR₀.1 hQ hJ
  have hpos : ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      0 < optConcatErrProb (W (L M)) (Q M) M (J M) (N M) hM := by
    filter_upwards [hpos0, hQJ, hIC] with M hp ⟨hQM, hJM⟩ hICM hM
    have hp' : 0 < optNoiselessErrProb (Q M) M (J M) (N M) hM := by
      rw [optNoiselessErrProb_def]
      exact hp hM
    exact hp'.trans_le (optNoiselessErrProb_le_optConcatErrProb hQM hM hJM (W (L M)) hICM)
  refine ⟨hpos, fun ε hε ↦ ?_⟩
  filter_upwards [hpos0, hrate0 ε hε, hQJ, hIC, eventually_ge_atTop (1 : ℕ)]
    with M hp hr ⟨hQM, hJM⟩ hICM _ hM
  have hp' : 0 < optNoiselessErrProb (Q M) M (J M) (N M) hM := by
    rw [optNoiselessErrProb_def]
    exact hp hM
  have hle : optNoiselessErrProb (Q M) M (J M) (N M) hM ≤
      optConcatErrProb (W (L M)) (Q M) M (J M) (N M) hM :=
    optNoiselessErrProb_le_optConcatErrProb hQM hM hJM (W (L M)) hICM
  have hlog := Real.log_le_log hp' hle
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hmul := mul_le_mul_of_nonpos_left hlog
    (by linarith [div_pos one_pos hMpos] : -(1 / (M : ℝ)) ≤ 0)
  have hr' : -(1 / (M : ℝ)) * Real.log (optNoiselessErrProb (Q M) M (J M) (N M) hM) ≤
      ballsBinsRate c R₀ + ε := by
    rw [optNoiselessErrProb_def]
    exact hr hM
  exact hmul.trans hr'

private lemma tendsto_nat_of_div_log_tendsto {β : ℝ} {L : ℕ → ℕ} (hβ : 0 < β)
    (hL : Tendsto (fun M : ℕ ↦ (L M : ℝ) / Real.log M) atTop (𝓝 β)) :
    Tendsto L atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  have hlog : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hprod : Tendsto (fun M : ℕ ↦ (β / 2) * Real.log (M : ℝ)) atTop atTop :=
    hlog.const_mul_atTop (half_pos hβ)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp <|
    (hL.eventually (Ioi_mem_nhds (half_lt_self hβ))).and
      ((hprod.eventually_ge_atTop (b : ℝ)).and
        ((hlog.eventually_gt_atTop 0).and (eventually_ge_atTop 2)))
  refine ⟨M₀, fun M hM ↦ ?_⟩
  rcases hM₀ M hM with ⟨hLM, hprodM, hlogM, _⟩
  have h1 : (β / 2) * Real.log M < (L M : ℝ) := (lt_div_iff₀ hlogM).mp hLM
  exact_mod_cast (hprodM.trans h1.le)

private lemma tendsto_log_floor_exp_div_local {u g : ℕ → ℝ} {A : ℝ}
    (hu : Tendsto u atTop atTop) (hg : Tendsto g atTop atTop)
    (hdiv : Tendsto (fun M ↦ u M / g M) atTop (𝓝 A)) :
    Tendsto (fun M : ℕ ↦ Real.log (⌊Real.exp (u M)⌋₊ : ℝ) / g M) atTop (𝓝 A) := by
  have hlow : Tendsto (fun M : ℕ ↦ u M / g M + Real.log (1 / 2) / g M) atTop (𝓝 A) := by
    simpa using hdiv.add ((tendsto_const_nhds (x := Real.log (1 / 2))).div_atTop hg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hdiv ?_ ?_
  · filter_upwards [(Real.tendsto_exp_atTop.comp hu).eventually_ge_atTop 2,
      hg.eventually_gt_atTop 0] with M hexp2 hg0
    have hfl_ge : (1 / 2 : ℝ) * Real.exp (u M) ≤ (⌊Real.exp (u M)⌋₊ : ℝ) := by
      dsimp at hexp2
      linarith [Nat.sub_one_lt_floor (Real.exp (u M))]
    have hlog_ge := Real.log_le_log (by positivity) hfl_ge
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog_ge
    calc
      u M / g M + Real.log (1 / 2) / g M = (Real.log (1 / 2) + u M) / g M := by
        field_simp [hg0.ne']; ring
      _ ≤ Real.log (⌊Real.exp (u M)⌋₊ : ℝ) / g M := div_le_div_of_nonneg_right hlog_ge hg0.le
  · filter_upwards [(Real.tendsto_exp_atTop.comp hu).eventually_ge_atTop 1,
      hg.eventually_gt_atTop 0] with M hexp1 hg0
    have hfl_pos : (0 : ℝ) < (⌊Real.exp (u M)⌋₊ : ℝ) := by
      exact_mod_cast Nat.le_floor (by simpa using hexp1)
    have hlog_le := (Real.log_le_log hfl_pos (Nat.floor_le (Real.exp_pos _).le)).trans_eq
      (Real.log_exp _)
    exact div_le_div_of_nonneg_right hlog_le hg0.le

private lemma tendsto_log_floor_exp_inner_div_log {β R_in : ℝ} {L : ℕ → ℕ}
    (hβ : 0 < β) (hRin : 0 < R_in)
    (hL : Tendsto (fun M : ℕ ↦ (L M : ℝ) / Real.log M) atTop (𝓝 β)) :
    Tendsto (fun M : ℕ ↦ Real.log (⌊Real.exp (R_in * (L M : ℝ))⌋₊ : ℝ) / Real.log M)
      atTop (𝓝 (β * R_in)) := by
  have hL_top := tendsto_nat_of_div_log_tendsto hβ hL
  have hu : Tendsto (fun M : ℕ ↦ R_in * (L M : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hL_top).const_mul_atTop hRin
  have hg : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun M : ℕ ↦ (R_in * (L M : ℝ)) / Real.log M) atTop (𝓝 (β * R_in)) := by
    simpa [mul_div_assoc, mul_comm] using hL.const_mul R_in
  exact tendsto_log_floor_exp_div_local hu hg hdiv

private lemma tendsto_floor_mul_log_div_log {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun M : ℕ ↦ (⌊β * Real.log (M : ℝ)⌋₊ : ℝ) / Real.log M) atTop (𝓝 β) := by
  have hlog : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun M : ℕ ↦ β - 1 / Real.log (M : ℝ)) atTop (𝓝 β) := by
    simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hlog.eventually_gt_atTop 0] with M hlogM
    rw [show β - 1 / Real.log (M : ℝ) = (β * Real.log M - 1) / Real.log M by
      field_simp [hlogM.ne']]
    exact div_le_div_of_nonneg_right
      (by linarith [Nat.lt_floor_add_one (β * Real.log M)]) hlogM.le
  · filter_upwards [hlog.eventually_gt_atTop 0] with M hlogM
    exact (div_le_iff₀ hlogM).mpr (Nat.floor_le (mul_nonneg hβ.le hlogM.le))

private lemma tendsto_log_floor_exp_outer_div {β R_in R₀ : ℝ} {L : ℕ → ℕ}
    (hβ : 0 < β) (hα : 1 < β * R_in) (hR₀ : 0 < R₀)
    (hL : Tendsto (fun M : ℕ ↦ (L M : ℝ) / Real.log M) atTop (𝓝 β)) :
    let R := R₀ * (R_in - 1 / β)
    Tendsto
      (fun M : ℕ ↦ Real.log (⌊Real.exp (R * (M : ℝ) * (L M : ℝ))⌋₊ : ℝ) /
        ((M : ℝ) * Real.log M))
      atTop (𝓝 ((β * R_in - 1) * R₀)) := by
  intro R
  have hR_pos : 0 < R := mul_pos hR₀ (by rw [sub_pos, div_lt_iff₀ hβ]; linarith)
  have hRβ : R * β = (β * R_in - 1) * R₀ := by dsimp [R]; field_simp [hβ.ne']
  have hL_top := tendsto_nat_of_div_log_tendsto hβ hL
  have hML_top : Tendsto (fun M : ℕ ↦ (M : ℝ) * (L M : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ (tendsto_natCast_atTop_atTop.comp hL_top)
  have hu : Tendsto (fun M : ℕ ↦ R * (M : ℝ) * (L M : ℝ)) atTop atTop := by
    simpa [mul_assoc] using hML_top.const_mul_atTop hR_pos
  have hlog : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun M : ℕ ↦ (M : ℝ) * Real.log M) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlog
  have hdiv : Tendsto (fun M : ℕ ↦ (R * (M : ℝ) * (L M : ℝ)) / ((M : ℝ) * Real.log M)) atTop
      (𝓝 ((β * R_in - 1) * R₀)) := by
    have hupper : Tendsto (fun M : ℕ ↦ R * ((L M : ℝ) / Real.log M)) atTop
        (𝓝 ((β * R_in - 1) * R₀)) := by
      simpa [hRβ] using hL.const_mul R
    refine hupper.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ), hlog.eventually_gt_atTop 0] with M hM1 hlogM
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    field_simp [hMpos.ne', hlogM.ne']
  exact tendsto_log_floor_exp_div_local hu hg hdiv

private lemma tendsto_natFloor_mul_div_self_local {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (fun M : ℕ ↦ (⌊δ * (M : ℝ)⌋₊ : ℝ) / (M : ℝ)) atTop (𝓝 δ) := by
  have hinv : Tendsto (fun M : ℕ ↦ δ - 1 / (M : ℝ)) atTop (𝓝 δ) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM1
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    rw [show δ - 1 / (M : ℝ) = (δ * (M : ℝ) - 1) / (M : ℝ) by field_simp [hMpos.ne']]
    exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (δ * (M : ℝ))]) hMpos.le
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM1
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    exact (div_le_iff₀ hMpos).mpr (by linarith [Nat.floor_le (mul_nonneg hδ hMpos.le)])

private lemma eventually_le_of_log_div_tendsto {α : ℝ} {Q : ℕ → ℕ} (hα : 1 < α)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M : ℝ) / Real.log (M : ℝ)) atTop (𝓝 α)) :
    ∀ᶠ M : ℕ in atTop, M ≤ Q M := by
  have hlog : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hQ.eventually (Ioi_mem_nhds hα), hlog.eventually_gt_atTop 0,
    eventually_ge_atTop (1 : ℕ)] with M hQM hlogM hM1
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hlog_lt : Real.log (M : ℝ) < Real.log (Q M : ℝ) := by
    have h1 := (lt_div_iff₀ hlogM).mp hQM
    nlinarith
  have hQpos : (0 : ℝ) < Q M := by
    by_contra h0
    have hQ0 : Q M = 0 := by exact_mod_cast le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
    rw [hQ0, Nat.cast_zero, Real.log_zero] at hlog_lt
    linarith
  exact_mod_cast ((Real.log_lt_log_iff hMpos hQpos).mp hlog_lt).le

/-- General-sequence constant-rate achievability for index-based codes (`sec:ach`). -/
theorem constant_rate_achievability_optConcatErrProbIndexBased {𝒳 : Type*} {𝒴 : ℕ → Type*}
    {c β R_in R₀ : ℝ} {L N J : ℕ → ℕ}
    (hc : 0 < c) (hβ : 0 < β) (hRin : 0 < R_in) (hα : 1 < β * R_in)
    (hR₀ : R₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hL : Tendsto (fun M : ℕ ↦ (L M : ℝ) / Real.log M) atTop (𝓝 β))
    (hN : Tendsto (fun M : ℕ ↦ (N M : ℝ) / (M : ℝ)) atTop (𝓝 c))
    (hJ : Tendsto (fun M : ℕ ↦ Real.log (J M : ℝ) / ((M : ℝ) * Real.log M))
      atTop (𝓝 ((β * R_in - 1) * R₀)))
    (W : ∀ l, (Fin l → 𝒳) → PMF (𝒴 l))
    {IC : ∀ l, InnerCode 𝒳 l (𝒴 l) ⌊Real.exp (R_in * l)⌋₊}
    (hIC : AchievesInnerRate W R_in IC) :
    let Q : ℕ → ℕ := fun M ↦ ⌊Real.exp (R_in * (L M : ℝ))⌋₊
    (∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      0 < optConcatErrProbIndexBased (W (L M)) (Q M) M (J M) (N M) hM) ∧
    (∀ ε > 0, ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      ballsBinsRate c R₀ - ε ≤
        -(1 / (M : ℝ)) *
          Real.log (optConcatErrProbIndexBased (W (L M)) (Q M) M (J M) (N M) hM)) := by
  intro Q
  have hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M : ℝ) / Real.log M) atTop (𝓝 (β * R_in)) :=
    tendsto_log_floor_exp_inner_div_log hβ hRin hL
  have hQJ := eventually_pos_of_log_scaling_local hα hR₀.1 hQ hJ
  have hMQ := eventually_le_of_log_div_tendsto hα hQ
  have hIC_ev : ∀ᶠ M : ℕ in atTop, Nonempty (InnerCode 𝒳 (L M) (𝒴 (L M)) (Q M)) :=
    Filter.Eventually.of_forall fun M ↦ ⟨IC (L M)⟩
  obtain ⟨hpos_concat, _⟩ :=
    constant_rate_converse_optConcatErrProb hc hα hR₀ hN hQ hJ W hIC_ev
  have hpos : ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      0 < optConcatErrProbIndexBased (W (L M)) (Q M) M (J M) (N M) hM := by
    filter_upwards [hpos_concat, hMQ, hQJ, hIC_ev] with M hp hMQM ⟨_, hJM⟩ hICM hM
    exact (hp hM).trans_le
      (optConcatErrProb_le_optConcatErrProbIndexBased hMQM hM hJM (W (L M)) hICM)
  refine ⟨hpos, fun η hη ↦ ?_⟩
  have hcont : ContinuousAt (ballsBinsRate c) R₀ :=
    (ballsBins_rate_characterization hc hR₀).2.2.1.continuousAt (Ioo_mem_nhds hR₀.1 hR₀.2)
  obtain ⟨δc, hδc, hball⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually (Metric.ball_mem_nhds (ballsBinsRate c R₀) (by positivity : 0 < η / 3)))
  set ε : ℝ := min (δc / 4) ((1 - R₀) / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by linarith [hR₀.2])
  set R₁ : ℝ := R₀ + 3 * ε
  have hR₁_Ioo : R₁ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨by linarith [hR₀.1], ?_⟩
    have hε_le : ε ≤ (1 - R₀) / 4 := min_le_right _ _
    dsimp [R₁]; linarith [hR₀.2]
  have hrate_close : ballsBinsRate c R₀ - η / 3 < ballsBinsRate c R₁ := by
    have hdist : dist R₁ R₀ < δc := by
      have hε_le : ε ≤ δc / 4 := min_le_left _ _
      rw [Real.dist_eq, show R₁ - R₀ = 3 * ε by dsimp [R₁]; ring, abs_of_pos (by positivity)]
      linarith
    have h := hball hdist
    rw [Real.dist_eq, abs_sub_lt_iff] at h
    linarith
  set B_rate : ℝ := ballsBinsRate c R₁
  have hB_nonneg : 0 ≤ B_rate := ballsBinsRate_nonneg hc hR₁_Ioo
  set D : ℝ := B_rate + 1 + 2 * c * Real.log 2
  have hD_pos : 0 < D := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hL_top := tendsto_nat_of_div_log_tendsto hβ hL
  have hinner_tendsto :
      Tendsto (fun M : ℕ ↦ maxInnerErrProb (W (L M)) (IC (L M))) atTop (𝓝 0) :=
    ((achievesInnerRate_iff W R_in IC).mp hIC).comp hL_top
  have hp_lim :
      Tendsto (fun M : ℕ ↦ -(1 / (M : ℝ)) * Real.log (ballsBinsLeProb (N M) M ⌊R₁ * (M : ℝ)⌋₊))
        atTop (𝓝 B_rate) :=
    (ballsBins_rate_characterization hc hR₁_Ioo).2.1 N (fun M ↦ ⌊R₁ * (M : ℝ)⌋₊) hN
      (tendsto_natFloor_mul_div_self_local hR₁_Ioo.1.le)
  have hlog2_lim : Tendsto (fun M : ℕ ↦ Real.log 2 / (M : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := Real.log 2)).div_atTop tendsto_natCast_atTop_atTop
  have hC_ev := eventually_exists_isIndexBased_inter_lt hα hR₀ hε_pos hQ hJ
  have hK1_ev : ∀ᶠ M : ℕ in atTop, 1 ≤ ⌊R₁ * (M : ℝ)⌋₊ := by
    filter_upwards [eventually_ge_atTop (⌈1 / R₁⌉₊ + 1)] with M hM
    have hM1 : 1 / R₁ ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / R₁⌉₊ ≤ M))
    have h1 : (1 : ℝ) ≤ R₁ * (M : ℝ) := calc
      (1 : ℝ) = R₁ * (1 / R₁) := by field_simp [hR₁_Ioo.1.ne']
      _ ≤ R₁ * (M : ℝ) := mul_le_mul_of_nonneg_left hM1 hR₁_Ioo.1.le
    exact Nat.le_floor (by simpa using h1)
  filter_upwards [hpos, hQJ, hC_ev, hK1_ev,
    hinner_tendsto.eventually (Iio_mem_nhds (Real.exp_pos (-D / ε))),
    hN.eventually (Iio_mem_nhds (by linarith : c < 2 * c)),
    hp_lim.eventually (Iio_mem_nhds (by linarith : B_rate < B_rate + 1)),
    hp_lim.eventually (Ioi_mem_nhds (by linarith : B_rate - η / 3 < B_rate)),
    hlog2_lim.eventually (Iio_mem_nhds (by positivity : 0 < η / 3))]
    with M hposM ⟨_, hJM⟩ ⟨C, hC_ib, hC_sep⟩ hK1 hp_small hNM_lt hp_upper hp_lower hlog2M hM
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hB_pos : 0 < ballsBinsLeProb (N M) M ⌊R₁ * (M : ℝ)⌋₊ :=
    ballsBinsLeProb_pos_of_one_le (N := N M) hM hK1
  have havg := avgErrProb_le_two_pow_mul_maxInnerErrProb_add_ballsBinsLeProb (N := N M)
    hM hJM hC_ib.isMultisetFree (W (L M)) (IC (L M)) hε_pos hC_sep
  have hopt_le : optConcatErrProbIndexBased (W (L M)) (Q M) M (J M) (N M) hM ≤
      (2 ^ (N M) : ℝ) * (maxInnerErrProb (W (L M)) (IC (L M))) ^ (⌊ε * (M : ℝ)⌋₊ + 1) +
        ballsBinsLeProb (N M) M ⌊R₁ * (M : ℝ)⌋₊ :=
    (optConcatErrProbIndexBased_le_avgErrProb hM (W (L M)) (IC (L M)) hC_ib
      (detDecoder (maxSupportOverlapDecoder hJM C))).trans havg
  have hBM_ge : Real.exp (-(B_rate + 1) * (M : ℝ)) ≤ ballsBinsLeProb (N M) M ⌊R₁ * (M : ℝ)⌋₊ := by
    have hlog_ge : -(B_rate + 1) * (M : ℝ) ≤
        Real.log (ballsBinsLeProb (N M) M ⌊R₁ * (M : ℝ)⌋₊) := by
      have h1 := mul_le_mul_of_nonpos_left hp_upper.le (by linarith : -(M : ℝ) ≤ 0)
      have h2 : -(M : ℝ) * (-(1 / (M : ℝ)) * Real.log (ballsBinsLeProb (N M) M ⌊R₁ * (M : ℝ)⌋₊)) =
          Real.log (ballsBinsLeProb (N M) M ⌊R₁ * (M : ℝ)⌋₊) := by
        field_simp [hMpos.ne']
      linarith
    calc
      Real.exp (-(B_rate + 1) * (M : ℝ))
        ≤ Real.exp (Real.log (ballsBinsLeProb (N M) M ⌊R₁ * (M : ℝ)⌋₊)) :=
          Real.exp_le_exp.mpr hlog_ge
      _ = ballsBinsLeProb (N M) M ⌊R₁ * (M : ℝ)⌋₊ := Real.exp_log hB_pos
  have hAM_le :
      (2 ^ (N M) : ℝ) * (maxInnerErrProb (W (L M)) (IC (L M))) ^ (⌊ε * (M : ℝ)⌋₊ + 1) ≤
        Real.exp (-(B_rate + 1) * (M : ℝ)) := by
    have hN_le : (N M : ℝ) ≤ 2 * c * (M : ℝ) := by
      have := (div_lt_iff₀ hMpos).mp hNM_lt
      linarith
    have h2N : (2 ^ (N M) : ℝ) ≤ Real.exp (2 * c * Real.log 2 * (M : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right hN_le (Real.log_nonneg (x := (2 : ℝ)) (by norm_num))
      linarith
    have hp_pow :
        (maxInnerErrProb (W (L M)) (IC (L M))) ^ (⌊ε * (M : ℝ)⌋₊ + 1) ≤
          Real.exp (-D * (M : ℝ)) := by
      have hpow1 : (maxInnerErrProb (W (L M)) (IC (L M))) ^ (⌊ε * (M : ℝ)⌋₊ + 1) ≤
          (Real.exp (-D / ε)) ^ (⌊ε * (M : ℝ)⌋₊ + 1) :=
        pow_le_pow_left₀ (maxInnerErrProb_nonneg _ _) hp_small.le _
      have hpow2 : (Real.exp (-D / ε)) ^ (⌊ε * (M : ℝ)⌋₊ + 1) ≤ Real.exp (-D * (M : ℝ)) := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hfl_gt : ε * (M : ℝ) ≤ ((⌊ε * (M : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
          push_cast; exact (Nat.lt_floor_add_one _).le
        have hnonpos : -D / ε ≤ 0 := by
          rw [neg_div]; exact neg_nonpos.mpr (div_nonneg hD_pos.le hε_pos.le)
        have hmul := mul_le_mul_of_nonpos_right hfl_gt hnonpos
        have heq : ε * (M : ℝ) * (-D / ε) = -D * (M : ℝ) := by field_simp [hε_pos.ne']
        linarith
      exact hpow1.trans hpow2
    calc
      (2 ^ (N M) : ℝ) * (maxInnerErrProb (W (L M)) (IC (L M))) ^ (⌊ε * (M : ℝ)⌋₊ + 1)
        ≤ Real.exp (2 * c * Real.log 2 * (M : ℝ)) * Real.exp (-D * (M : ℝ)) :=
          mul_le_mul h2N hp_pow (pow_nonneg (maxInnerErrProb_nonneg _ _) _) (Real.exp_pos _).le
      _ = Real.exp (-(B_rate + 1) * (M : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          dsimp [D]
          ring
  have hle_2B : optConcatErrProbIndexBased (W (L M)) (Q M) M (J M) (N M) hM ≤
      2 * ballsBinsLeProb (N M) M ⌊R₁ * (M : ℝ)⌋₊ :=
    hopt_le.trans (by linarith)
  have hlog_le := Real.log_le_log (hposM hM) hle_2B
  rw [Real.log_mul (by norm_num) hB_pos.ne'] at hlog_le
  have hmul := mul_le_mul_of_nonpos_left hlog_le
    (by linarith [div_pos one_pos hMpos] : -(1 / (M : ℝ)) ≤ 0)
  have hid : -(1 / (M : ℝ)) * (Real.log 2 + Real.log (ballsBinsLeProb (N M) M ⌊R₁ * (M : ℝ)⌋₊)) =
      -(Real.log 2 / (M : ℝ)) +
        (-(1 / (M : ℝ)) * Real.log (ballsBinsLeProb (N M) M ⌊R₁ * (M : ℝ)⌋₊)) := by ring
  linarith

private lemma tendsto_dite_neg_div_log_sandwiched
    (f g : ∀ M : ℕ, 0 < M → ℝ) (B : ℝ)
    (hpos : ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M, 0 < f M hM)
    (hle : ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M, f M hM ≤ g M hM)
    (hlow : ∀ ε > 0, ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      B - ε ≤ -(1 / (M : ℝ)) * Real.log (g M hM))
    (hupp : ∀ ε > 0, ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      -(1 / (M : ℝ)) * Real.log (f M hM) ≤ B + ε) :
    Tendsto (fun M : ℕ ↦ if hM : 0 < M then -(1 / (M : ℝ)) * Real.log (f M hM) else 0)
      atTop (𝓝 B) ∧
    Tendsto (fun M : ℕ ↦ if hM : 0 < M then -(1 / (M : ℝ)) * Real.log (g M hM) else 0)
      atTop (𝓝 B) := by
  have hsand : ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      -(1 / (M : ℝ)) * Real.log (g M hM) ≤ -(1 / (M : ℝ)) * Real.log (f M hM) := by
    filter_upwards [hpos, hle] with M hp hfg hM
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    exact mul_le_mul_of_nonpos_left (Real.log_le_log (hp hM) (hfg hM))
      (by linarith [div_pos one_pos hMpos] : -(1 / (M : ℝ)) ≤ 0)
  have ht : ∀ h : ∀ M : ℕ, 0 < M → ℝ,
      (∀ ε > 0, ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M, B - ε ≤ -(1 / (M : ℝ)) * Real.log (h M hM)) →
      (∀ ε > 0, ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M, -(1 / (M : ℝ)) * Real.log (h M hM) ≤ B + ε) →
      Tendsto (fun M : ℕ ↦ if hM : 0 < M then -(1 / (M : ℝ)) * Real.log (h M hM) else 0)
        atTop (𝓝 B) := by
    intro h hlb hub
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp <|
      (hlb (ε / 2) (half_pos hε)).and ((hub (ε / 2) (half_pos hε)).and (eventually_ge_atTop 1))
    refine ⟨M₀, fun M hM ↦ ?_⟩
    rcases hM₀ M hM with ⟨hlbM, hubM, hM1⟩
    rw [dite_eq_left (by omega : 0 < M), Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hlbM hM1, hubM hM1]
  refine ⟨ht f (fun ε hε ↦ ?_) hupp, ht g hlow (fun ε hε ↦ ?_)⟩
  · filter_upwards [hlow ε hε, hsand] with M hl hs hM; exact (hl hM).trans (hs hM)
  · filter_upwards [hupp ε hε, hsand] with M hu hs hM; exact (hs hM).trans (hu hM)

/-- Theorem `thm:main_result` (`isit_part.tex:170-179`), general scaling form:
under any sequence scaling `L M / log M → β`, `N M / M → c`,
`log (J M) / (M * log M) → (β * R_in - 1) * R₀` with `1 < β * R_in`, `R₀ ∈ (0, 1)`, and
achievable inner rate `R_in`, both `optConcatErrProb` and `optConcatErrProbIndexBased` have exact
normalized negative log-error-probability limit `ballsBinsRate c R₀`. -/
theorem tendsto_constant_rate_error_exponent_of_scaling {𝒳 : Type*} {𝒴 : ℕ → Type*}
    {c β R_in R₀ : ℝ} {L N J : ℕ → ℕ}
    (hc : 0 < c) (hβ : 0 < β) (hRin : 0 < R_in) (hα : 1 < β * R_in)
    (hR₀ : R₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hL : Tendsto (fun M : ℕ ↦ (L M : ℝ) / Real.log M) atTop (𝓝 β))
    (hN : Tendsto (fun M : ℕ ↦ (N M : ℝ) / (M : ℝ)) atTop (𝓝 c))
    (hJ : Tendsto (fun M : ℕ ↦ Real.log (J M : ℝ) / ((M : ℝ) * Real.log M))
      atTop (𝓝 ((β * R_in - 1) * R₀)))
    (W : ∀ l, (Fin l → 𝒳) → PMF (𝒴 l))
    (hW : IsAchievableInnerRate W R_in) :
    let Q : ℕ → ℕ := fun M ↦ ⌊Real.exp (R_in * (L M : ℝ))⌋₊
    (∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      0 < optConcatErrProb (W (L M)) (Q M) M (J M) (N M) hM ∧
      0 < optConcatErrProbIndexBased (W (L M)) (Q M) M (J M) (N M) hM) ∧
    Tendsto (fun M : ℕ ↦ if hM : 0 < M then
      -(1 / (M : ℝ)) * Real.log (optConcatErrProb (W (L M)) (Q M) M (J M) (N M) hM) else 0)
      atTop (𝓝 (ballsBinsRate c R₀)) ∧
    Tendsto (fun M : ℕ ↦ if hM : 0 < M then
      -(1 / (M : ℝ)) * Real.log (optConcatErrProbIndexBased (W (L M)) (Q M) M (J M) (N M) hM)
      else 0) atTop (𝓝 (ballsBinsRate c R₀)) := by
  intro Q
  obtain ⟨IC, hIC⟩ := (isAchievableInnerRate_iff W R_in).mp hW
  have hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M : ℝ) / Real.log M) atTop (𝓝 (β * R_in)) :=
    tendsto_log_floor_exp_inner_div_log hβ hRin hL
  have hQJ := eventually_pos_of_log_scaling_local hα hR₀.1 hQ hJ
  have hMQ := eventually_le_of_log_div_tendsto hα hQ
  have hIC_ev : ∀ᶠ M : ℕ in atTop, Nonempty (InnerCode 𝒳 (L M) (𝒴 (L M)) (Q M)) :=
    Filter.Eventually.of_forall fun M ↦ ⟨IC (L M)⟩
  obtain ⟨hpos_conv, hrate_conv⟩ :=
    constant_rate_converse_optConcatErrProb hc hα hR₀ hN hQ hJ W hIC_ev
  obtain ⟨hpos_ach, hrate_ach⟩ :=
    constant_rate_achievability_optConcatErrProbIndexBased hc hβ hRin hα hR₀ hL hN hJ W hIC
  have hpos_both : ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      0 < optConcatErrProb (W (L M)) (Q M) M (J M) (N M) hM ∧
      0 < optConcatErrProbIndexBased (W (L M)) (Q M) M (J M) (N M) hM := by
    filter_upwards [hpos_conv, hpos_ach] with M hp1 hp2 hM
    exact ⟨hp1 hM, hp2 hM⟩
  have hle_both : ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      optConcatErrProb (W (L M)) (Q M) M (J M) (N M) hM ≤
      optConcatErrProbIndexBased (W (L M)) (Q M) M (J M) (N M) hM := by
    filter_upwards [hMQ, hQJ] with M hMQM ⟨_, hJM⟩ hM
    exact optConcatErrProb_le_optConcatErrProbIndexBased hMQM hM hJM (W (L M)) ⟨IC (L M)⟩
  obtain ⟨hlim1, hlim2⟩ := tendsto_dite_neg_div_log_sandwiched
    (fun M hM ↦ optConcatErrProb (W (L M)) (Q M) M (J M) (N M) hM)
    (fun M hM ↦ optConcatErrProbIndexBased (W (L M)) (Q M) M (J M) (N M) hM)
    (ballsBinsRate c R₀) hpos_conv hle_both hrate_ach hrate_conv
  exact ⟨hpos_both, hlim1, hlim2⟩

/-- Theorem `thm:main_result` (`isit_part.tex:170-179`), canonical floor scaling form:
with `L M = ⌊β * log M⌋₊`, `N M = ⌊c * M⌋₊`, `Q M = ⌊exp (R_in * L M)⌋₊`, and
`J M = ⌊exp (R * M * L M)⌋₊` where `R = R₀ * (R_in - 1 / β)`, both `optConcatErrProb` and
`optConcatErrProbIndexBased` achieve the same error exponent `ballsBinsRate c R₀` as
`ballsBinsLeProb (N M) M ⌊R₀ * M⌋₊`. -/
theorem tendsto_constant_rate_error_exponent {𝒳 : Type*} {𝒴 : ℕ → Type*}
    {c β R_in R₀ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hRin : 0 < R_in) (hα : 1 < β * R_in)
    (hR₀ : R₀ ∈ Set.Ioo (0 : ℝ) 1)
    (W : ∀ l, (Fin l → 𝒳) → PMF (𝒴 l))
    (hW : IsAchievableInnerRate W R_in) :
    let L : ℕ → ℕ := fun M ↦ ⌊β * Real.log (M : ℝ)⌋₊
    let N : ℕ → ℕ := fun M ↦ ⌊c * (M : ℝ)⌋₊
    let Q : ℕ → ℕ := fun M ↦ ⌊Real.exp (R_in * (L M : ℝ))⌋₊
    let R : ℝ := R₀ * (R_in - 1 / β)
    let J : ℕ → ℕ := fun M ↦ ⌊Real.exp (R * (M : ℝ) * (L M : ℝ))⌋₊
    (∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      0 < optConcatErrProb (W (L M)) (Q M) M (J M) (N M) hM ∧
      0 < optConcatErrProbIndexBased (W (L M)) (Q M) M (J M) (N M) hM) ∧
    Tendsto (fun M : ℕ ↦ if hM : 0 < M then
      -(1 / (M : ℝ)) * Real.log (optConcatErrProb (W (L M)) (Q M) M (J M) (N M) hM) else 0)
      atTop (𝓝 (ballsBinsRate c R₀)) ∧
    Tendsto (fun M : ℕ ↦ if hM : 0 < M then
      -(1 / (M : ℝ)) * Real.log (optConcatErrProbIndexBased (W (L M)) (Q M) M (J M) (N M) hM)
      else 0) atTop (𝓝 (ballsBinsRate c R₀)) ∧
    Tendsto (fun M : ℕ ↦ -(1 / (M : ℝ)) * Real.log (ballsBinsLeProb (N M) M ⌊R₀ * (M : ℝ)⌋₊))
      atTop (𝓝 (ballsBinsRate c R₀)) := by
  intro L N Q R J
  have hL : Tendsto (fun M : ℕ ↦ (L M : ℝ) / Real.log M) atTop (𝓝 β) :=
    tendsto_floor_mul_log_div_log hβ
  have hN : Tendsto (fun M : ℕ ↦ (N M : ℝ) / (M : ℝ)) atTop (𝓝 c) :=
    tendsto_natFloor_mul_div_self_local hc.le
  have hJ : Tendsto (fun M : ℕ ↦ Real.log (J M : ℝ) / ((M : ℝ) * Real.log M))
      atTop (𝓝 ((β * R_in - 1) * R₀)) :=
    tendsto_log_floor_exp_outer_div hβ hα hR₀.1 hL
  obtain ⟨hpos, hlim1, hlim2⟩ :=
    tendsto_constant_rate_error_exponent_of_scaling hc hβ hRin hα hR₀ hL hN hJ W hW
  exact ⟨hpos, hlim1, hlim2, (ballsBins_rate_characterization hc hR₀).1⟩

/-- Rate-parameterized version of `tendsto_constant_rate_error_exponent` (`eq:rbar_def`):
given outer rate `0 < R < R_in - 1 / β`, sets `R₀ = R / (R_in - 1 / β) ∈ (0, 1)`. -/
theorem tendsto_constant_rate_error_exponent_of_rate {𝒳 : Type*} {𝒴 : ℕ → Type*}
    {c β R_in R : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hRin : 0 < R_in) (hα : 1 < β * R_in)
    (hR0 : 0 < R) (hR : R < R_in - 1 / β)
    (W : ∀ l, (Fin l → 𝒳) → PMF (𝒴 l))
    (hW : IsAchievableInnerRate W R_in) :
    R / (R_in - 1 / β) ∈ Set.Ioo (0 : ℝ) 1 ∧
    Tendsto (fun M : ℕ ↦ if hM : 0 < M then
      -(1 / (M : ℝ)) * Real.log (optConcatErrProb (W ⌊β * Real.log (M : ℝ)⌋₊)
        ⌊Real.exp (R_in * (⌊β * Real.log (M : ℝ)⌋₊ : ℝ))⌋₊ M
        ⌊Real.exp (R * (M : ℝ) * (⌊β * Real.log (M : ℝ)⌋₊ : ℝ))⌋₊
        ⌊c * (M : ℝ)⌋₊ hM) else 0)
      atTop (𝓝 (ballsBinsRate c (R / (R_in - 1 / β)))) ∧
    Tendsto (fun M : ℕ ↦ if hM : 0 < M then
      -(1 / (M : ℝ)) * Real.log (optConcatErrProbIndexBased (W ⌊β * Real.log (M : ℝ)⌋₊)
        ⌊Real.exp (R_in * (⌊β * Real.log (M : ℝ)⌋₊ : ℝ))⌋₊ M
        ⌊Real.exp (R * (M : ℝ) * (⌊β * Real.log (M : ℝ)⌋₊ : ℝ))⌋₊
        ⌊c * (M : ℝ)⌋₊ hM) else 0)
      atTop (𝓝 (ballsBinsRate c (R / (R_in - 1 / β)))) := by
  have hcap_pos : 0 < R_in - 1 / β := by
    rw [sub_pos, div_lt_iff₀ hβ]
    linarith
  have hR₀_Ioo : R / (R_in - 1 / β) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hR0 hcap_pos, (div_lt_one hcap_pos).mpr hR⟩
  have hR_eq : (R / (R_in - 1 / β)) * (R_in - 1 / β) = R := div_mul_cancel₀ R hcap_pos.ne'
  obtain ⟨_, hlim1, hlim2, _⟩ :=
    tendsto_constant_rate_error_exponent hc hβ hRin hα hR₀_Ioo W hW
  have hJ_eq :
      (fun M : ℕ ↦ ⌊Real.exp ((R / (R_in - 1 / β)) * (R_in - 1 / β) * (M : ℝ) *
        (⌊β * Real.log (M : ℝ)⌋₊ : ℝ))⌋₊) =
      fun M : ℕ ↦ ⌊Real.exp (R * (M : ℝ) * (⌊β * Real.log (M : ℝ)⌋₊ : ℝ))⌋₊ := by
    funext M; rw [hR_eq]
  rw [hJ_eq] at hlim1 hlim2
  exact ⟨hR₀_Ioo, hlim1, hlim2⟩

/-- Positive-exponent rate threshold (`eq:rate_achieved`, `isit_part.tex:237-240`):
if every rate below `C_in` is achievable for `W` and `0 < R < (1 - exp (-c)) * (C_in - 1 / β)`,
then choosing `R_in ∈ (1 / β, C_in)` yields a strictly positive error exponent
`ballsBinsRate c R₀ > 0` achieved by index-based concatenated codes. -/
theorem positive_exponent_of_rate_lt {𝒳 : Type*} {𝒴 : ℕ → Type*}
    {c β C_in R : ℝ}
    (hc : 0 < c) (hβ : 0 < β)
    (hR0 : 0 < R) (hR : R < (1 - Real.exp (-c)) * (C_in - 1 / β))
    (W : ∀ l, (Fin l → 𝒳) → PMF (𝒴 l))
    (hW : ∀ R_in : ℝ, 0 < R_in → R_in < C_in → IsAchievableInnerRate W R_in) :
    ∃ R_in : ℝ, 0 < R_in ∧ 1 < β * R_in ∧ R_in < C_in ∧ IsAchievableInnerRate W R_in ∧
      R < R_in - 1 / β ∧ R / (R_in - 1 / β) ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < ballsBinsRate c (R / (R_in - 1 / β)) ∧
      Tendsto (fun M : ℕ ↦ if hM : 0 < M then
        -(1 / (M : ℝ)) * Real.log (optConcatErrProb (W ⌊β * Real.log (M : ℝ)⌋₊)
          ⌊Real.exp (R_in * (⌊β * Real.log (M : ℝ)⌋₊ : ℝ))⌋₊ M
          ⌊Real.exp (R * (M : ℝ) * (⌊β * Real.log (M : ℝ)⌋₊ : ℝ))⌋₊
          ⌊c * (M : ℝ)⌋₊ hM) else 0)
        atTop (𝓝 (ballsBinsRate c (R / (R_in - 1 / β)))) ∧
      Tendsto (fun M : ℕ ↦ if hM : 0 < M then
        -(1 / (M : ℝ)) * Real.log (optConcatErrProbIndexBased (W ⌊β * Real.log (M : ℝ)⌋₊)
          ⌊Real.exp (R_in * (⌊β * Real.log (M : ℝ)⌋₊ : ℝ))⌋₊ M
          ⌊Real.exp (R * (M : ℝ) * (⌊β * Real.log (M : ℝ)⌋₊ : ℝ))⌋₊
          ⌊c * (M : ℝ)⌋₊ hM) else 0)
        atTop (𝓝 (ballsBinsRate c (R / (R_in - 1 / β)))) := by
  have h1ec_pos : 0 < 1 - Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h1ec_lt1 : 1 - Real.exp (-c) < 1 := by linarith [Real.exp_pos (-c)]
  set R_min : ℝ := R / (1 - Real.exp (-c)) + 1 / β
  have hR_min_lt : R_min < C_in := by
    have : R / (1 - Real.exp (-c)) < C_in - 1 / β := (div_lt_iff₀ h1ec_pos).mpr (by linarith)
    dsimp [R_min]; linarith
  set R_in : ℝ := (R_min + C_in) / 2
  have hR_min_gt : 1 / β < R_min := by
    have : 0 < R / (1 - Real.exp (-c)) := div_pos hR0 h1ec_pos
    dsimp [R_min]; linarith
  have hR_min_lt_in : R_min < R_in := by dsimp [R_in]; linarith
  have hRin_lt : R_in < C_in := by dsimp [R_in]; linarith
  have hRin_gt_invβ : 1 / β < R_in := hR_min_gt.trans hR_min_lt_in
  have hRin_pos : 0 < R_in := lt_trans (by positivity) hRin_gt_invβ
  have hα_in : 1 < β * R_in := by
    calc
      1 = β * (1 / β) := by field_simp [hβ.ne']
      _ < β * R_in := mul_lt_mul_of_pos_left hRin_gt_invβ hβ
  have hcap_in : 0 < R_in - 1 / β := sub_pos.mpr hRin_gt_invβ
  have hR₀_lt_1ec : R / (R_in - 1 / β) < 1 - Real.exp (-c) := by
    rw [div_lt_iff₀ hcap_in]
    have h1 : R / (1 - Real.exp (-c)) < R_in - 1 / β := by
      dsimp [R_min] at hR_min_lt_in; linarith
    have h2 := mul_lt_mul_of_pos_left h1 h1ec_pos
    have h3 : (1 - Real.exp (-c)) * (R / (1 - Real.exp (-c))) = R :=
      mul_div_cancel₀ R h1ec_pos.ne'
    linarith
  have hR_lt_cap : R < R_in - 1 / β := by
    have h1 := mul_lt_mul_of_pos_right hR₀_lt_1ec hcap_in
    rw [div_mul_cancel₀ R hcap_in.ne'] at h1
    nlinarith
  have hW_in : IsAchievableInnerRate W R_in := hW R_in hRin_pos hRin_lt
  obtain ⟨hR₀_Ioo, hlim1, hlim2⟩ :=
    tendsto_constant_rate_error_exponent_of_rate hc hβ hRin_pos hα_in hR0 hR_lt_cap W hW_in
  have hpos_rate : 0 < ballsBinsRate c (R / (R_in - 1 / β)) :=
    (ballsBinsRate_pos_iff_lt hc hR₀_Ioo).mpr hR₀_lt_1ec
  exact ⟨R_in, hRin_pos, hα_in, hRin_lt, hW_in, hR_lt_cap, hR₀_Ioo, hpos_rate, hlim1, hlim2⟩

end AsymptoticConstantRate

/-! ### 4. Non-Vacuity Witness on the Noiseless Binary Channel -/

section Witnesses

/-- Concrete non-vacuity witness on the noiseless binary sequencing channel (`𝒳 = Fin 2`,
`W l = PMF.pure`, `R_in = 1 / 2`, `β = 3`, `c = 1`, `R₀ = 1 / 2`):
all constant-rate hypotheses hold jointly and yield a strictly positive exact error exponent. -/
theorem witness_constant_rate_noiseless_binary :
    let W : ∀ l, (Fin l → Fin 2) → PMF (Fin l → Fin 2) := fun _ ↦ PMF.pure
    let c : ℝ := 1
    let β : ℝ := 3
    let R_in : ℝ := 1 / 2
    let R₀ : ℝ := 1 / 2
    0 < c ∧ 0 < β ∧ 0 < R_in ∧ 1 < β * R_in ∧ R₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsAchievableInnerRate W R_in ∧ 0 < ballsBinsRate c R₀ ∧
      Tendsto (fun M : ℕ ↦ if hM : 0 < M then
        -(1 / (M : ℝ)) * Real.log (optConcatErrProb (W ⌊β * Real.log (M : ℝ)⌋₊)
          ⌊Real.exp (R_in * (⌊β * Real.log (M : ℝ)⌋₊ : ℝ))⌋₊ M
          ⌊Real.exp (R₀ * (R_in - 1 / β) * (M : ℝ) * (⌊β * Real.log (M : ℝ)⌋₊ : ℝ))⌋₊
          ⌊c * (M : ℝ)⌋₊ hM)
        else 0) atTop (𝓝 (ballsBinsRate c R₀)) := by
  intro W c β R_in R₀
  have hc : 0 < c := by dsimp [c]; norm_num
  have hβ : 0 < β := by dsimp [β]; norm_num
  have hRin : 0 < R_in := by dsimp [R_in]; norm_num
  have hα : 1 < β * R_in := by dsimp [β, R_in]; norm_num
  have hR₀ : R₀ ∈ Set.Ioo (0 : ℝ) 1 := by dsimp [R₀]; exact ⟨by norm_num, by norm_num⟩
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      exact Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hW : IsAchievableInnerRate W R_in := by
    rw [isAchievableInnerRate_iff]
    let buildIC : ∀ l : ℕ, InnerCode (Fin 2) l (Fin l → Fin 2) ⌊Real.exp (R_in * l)⌋₊ := fun l ↦
      let Q := ⌊Real.exp (R_in * l)⌋₊
      have hQ_pos : 0 < Q := Nat.floor_pos.mpr (Real.one_le_exp (by dsimp [R_in]; positivity))
      have hQ_le : Q ≤ 2 ^ l := by
        have h1 : Real.exp (R_in * l) ≤ (2 : ℝ) ^ l := by
          calc
            Real.exp (R_in * l) = Real.exp ((l : ℕ) * (1 / 2 : ℝ)) := by
              dsimp [R_in]; ring_nf
            _ = (Real.exp (1 / 2 : ℝ)) ^ l := Real.exp_nat_mul (1 / 2) l
            _ ≤ (2 : ℝ) ^ l := pow_le_pow_left₀ (Real.exp_pos _).le hexp_half.le l
        exact_mod_cast (Nat.floor_le (Real.exp_pos _).le).trans h1
      let e : (Fin l → Fin 2) ≃ Fin (2 ^ l) :=
        Fintype.equivFinOfCardEq (by simp)
      { codebook := (Fin.castLEEmb hQ_le).trans e.symm.toEmbedding
        decode := fun y ↦ if h : (e y).1 < Q then ⟨(e y).1, h⟩ else ⟨0, hQ_pos⟩ }
    refine ⟨buildIC, (achievesInnerRate_iff W R_in buildIC).mpr ?_⟩
    have hzero : ∀ l : ℕ, maxInnerErrProb (W l) (buildIC l) = 0 := fun l ↦ by
      have hQ_pos : 0 < ⌊Real.exp (R_in * l)⌋₊ :=
        Nat.floor_pos.mpr (Real.one_le_exp (by dsimp [R_in]; positivity))
      rw [maxInnerErrProb_def, dite_eq_left hQ_pos]
      refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ ?_) ?_
      · rw [innerCodewordErrProb_def, innerTransition_def]
        have hdec : (buildIC l).decode ((buildIC l).codebook x) = x := by
          dsimp [buildIC]
          simp [x.2]
        have hpmf : ((W l ((buildIC l).codebook x)).map (buildIC l).decode) x = 1 := by
          dsimp [W]
          rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single ((buildIC l).codebook x)]
          · simp [PMF.pure_apply, hdec]
          · intro b _ hb
            simp [PMF.pure_apply, hb]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [hpmf, ENNReal.toReal_one, sub_self]
      · exact (innerCodewordErrProb_nonneg (W l) (buildIC l) ⟨0, hQ_pos⟩).trans
          (Finset.le_sup' (fun x ↦ innerCodewordErrProb (W l) (buildIC l) x)
            (Finset.mem_univ ⟨0, hQ_pos⟩))
    simp_rw [hzero]
    exact tendsto_const_nhds
  obtain ⟨_, hlim1, _, _⟩ := tendsto_constant_rate_error_exponent hc hβ hRin hα hR₀ W hW
  exact ⟨hc, hβ, hRin, hα, hR₀, hW, ballsBinsRate_one_half_pos.2, hlim1⟩

end Witnesses

end Papers.arxiv_2409_01223
