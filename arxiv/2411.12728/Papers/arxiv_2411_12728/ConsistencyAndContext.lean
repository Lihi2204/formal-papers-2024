module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doron Sivan, Misha Tsodyks, "Information
   Theory of Meaningful Communication", arXiv:2411.12728 (v1), https://arxiv.org/abs/2411.12728v1,
   DOI: https://doi.org/10.1073/pnas.2502353122. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12728.SemanticDecomposition

/-!
# Semantic Consistency, Context Conditioning, and Predictability Analysis

Formalization of initial-context entropy reduction, partial vs. complete rephrasing conditioning,
meaning-preserving rephrasing invariance and cross-model deviation bounds, the 15-bin semantic
information partition, predictable-clause filtering chains, a non-degenerate dialect narrative
model witness, and token-level numerical verifications.

## Main declarations

- `initialContext_entropy_reduction`, `initialContext_entropy_le`,
  `initialContext_entropy_eq_iff`: conditional entropy reduction by mutual information with an
  initial guiding context and independence characterization of zero reduction.
- `completeRephrasing_wordingEntropy_eq`, `completeRephrasing_wordingEntropy_le`,
  `completeRephrasing_semanticInfo_ge`: conditioning wording entropy on complete vs. prefix
  rephrasings via conditional mutual information and strong subadditivity.
- `meaningPMF_map_equiv_of_invariant`, `semanticInfo_map_equiv_of_invariant`,
  `wordingInfo_map_equiv_of_invariant`, `semanticDeviation_eq_neg_wordingDeviation`,
  `abs_semanticDeviation_eq`, `abs_crossLLM_semanticDeviation_le`,
  `abs_rel_crossLLM_semanticDeviation_le`: invariance of meaning distributions and clause
  informations under meaning-preserving clause bijections, same-model rephrasing deviation
  identities, and cross-model absolute and relative triangle bounds.
- `semanticBinUpper`, `semanticBinUpper_def`, `strictMono_semanticBinUpper`, `semanticBin`,
  `semanticBin_zero`, `semanticBin_one`, `semanticBin_add_two`, `pairwiseDisjoint_semanticBin`,
  `iUnion_semanticBin_eq_Iio`, `predictable_filter_subset_chain`, `predictable_filter_chain`:
  15-bin semantic information partition of $(-\infty, 200)$ and nested predictable-clause filter
  cardinality bounds.
- `exists_nondegenerate_dialect_narrative_model`, `boyScoutClause7_token_sums`,
  `boyScoutClause8_fig2_sums`: explicit 2-clause dialect narrative witness and exact token-sum
  verifications.

## Source correspondence

In `info_narrative.tex` (`arXiv:2411.12728v1`, Section 3 and
Appendices C–G, together with Section 2 and Appendices A–B examples):
- Section 3, Figure 3B, and Appendix D:
  `initialContext_entropy_reduction`, `initialContext_entropy_le`,
  `initialContext_entropy_eq_iff`.
- Section 3 and Appendix E: `completeRephrasing_wordingEntropy_eq`,
  `completeRephrasing_wordingEntropy_le`, `completeRephrasing_semanticInfo_ge`.
- Section 3, Figure 5, and Appendix F:
  `meaningPMF_map_equiv_of_invariant`, `semanticInfo_map_equiv_of_invariant`,
  `wordingInfo_map_equiv_of_invariant`, `semanticDeviation_eq_neg_wordingDeviation`,
  `abs_semanticDeviation_eq`.
- Section 3, Figure 6, Table 1, and Appendix G:
  `abs_crossLLM_semanticDeviation_le`, `abs_rel_crossLLM_semanticDeviation_le`.
- Section 3, Figure 3A, Figure 4, and Appendix C (`\label{si:predictable}`, Example 4):
  `semanticBinUpper`, `strictMono_semanticBinUpper`, `semanticBin`,
  `pairwiseDisjoint_semanticBin`, `iUnion_semanticBin_eq_Iio`,
  `predictable_filter_subset_chain`, `predictable_filter_chain`.
- Section 2, Figures 1–2, Appendix A (`\label{si:narratives}`, Example 1), and Appendix B
  (`\label{si:sem_info}`, Examples 2–3):
  `exists_nondegenerate_dialect_narrative_model`, `boyScoutClause7_token_sums`,
  `boyScoutClause8_fig2_sums`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Function
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2411_12728

/-! ### 1. Initial context conditioning -/

section InitialContext

variable {Ω Meaning InitCtx : Type*} [MeasurableSpace Ω]
  [Fintype Meaning] [MeasurableSpace Meaning] [MeasurableSingletonClass Meaning]
  [Fintype InitCtx] [MeasurableSpace InitCtx] [MeasurableSingletonClass InitCtx]

/-- Conditioning the opening clause meaning `M₁` on an initial guiding context `Q` reduces its
conditional Shannon entropy by the mutual information between `M₁` and `Q`. -/
theorem initialContext_entropy_reduction {M₁ : Ω → Meaning} {Q : Ω → InitCtx} {P : Measure Ω}
    [IsProbabilityMeasure P] (hM : AEMeasurable M₁ P) (hQ : AEMeasurable Q P) :
    InformationTheory.condEntropyRVReal M₁ Q P =
      InformationTheory.shannonEntropyRVReal M₁ P -
        (InformationTheory.mutualInfoRV M₁ Q P).toReal := by
  linarith [InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hM hQ]

/-- Conditioning the opening clause meaning `M₁` on an initial guiding context `Q` cannot
increase its Shannon entropy. -/
theorem initialContext_entropy_le {M₁ : Ω → Meaning} {Q : Ω → InitCtx} {P : Measure Ω}
    [IsProbabilityMeasure P] (hM : AEMeasurable M₁ P) (hQ : AEMeasurable Q P) :
    InformationTheory.condEntropyRVReal M₁ Q P ≤
      InformationTheory.shannonEntropyRVReal M₁ P :=
  InformationTheory.condEntropyRVReal_le_shannonEntropyRVReal hM hQ

/-- Conditioning on an initial guiding context `Q` leaves the Shannon entropy of `M₁` unchanged
if and only if `M₁` and `Q` are independent under `P`. -/
theorem initialContext_entropy_eq_iff {M₁ : Ω → Meaning} {Q : Ω → InitCtx} {P : Measure Ω}
    [IsProbabilityMeasure P] (hM : AEMeasurable M₁ P) (hQ : AEMeasurable Q P) :
    InformationTheory.condEntropyRVReal M₁ Q P =
      InformationTheory.shannonEntropyRVReal M₁ P ↔ M₁ ⟂ᵢ[P] Q :=
  InformationTheory.condEntropyRVReal_eq_shannonEntropyRVReal_iff hM hQ

end InitialContext

/-! ### 2. Partial vs. complete rephrasing conditioning -/

section PartialRephrasing

variable {Ω Clause PrefixRephrase SuffixRephrase : Type*} [MeasurableSpace Ω]
  [Fintype Clause] [MeasurableSpace Clause] [MeasurableSingletonClass Clause]
  [Fintype PrefixRephrase] [MeasurableSpace PrefixRephrase]
  [MeasurableSingletonClass PrefixRephrase]
  [Fintype SuffixRephrase] [MeasurableSpace SuffixRephrase]
  [MeasurableSingletonClass SuffixRephrase]

/-- Under any finite measure `P` (in particular, any probability measure), conditioning a clause
`C` on both suffix and prefix rephrasings `(R_post, R_pre)` reduces conditional wording entropy
relative to prefix conditioning `R_pre` alone by the conditional mutual information between `C`
and `R_post` given `R_pre`. -/
theorem completeRephrasing_wordingEntropy_eq {C : Ω → Clause} {R_pre : Ω → PrefixRephrase}
    {R_post : Ω → SuffixRephrase} {P : Measure Ω} [IsFiniteMeasure P]
    (hC : AEMeasurable C P) (hPre : AEMeasurable R_pre P) (hPost : AEMeasurable R_post P) :
    InformationTheory.condEntropyRVReal C (fun ω ↦ (R_post ω, R_pre ω)) P =
      InformationTheory.condEntropyRVReal C R_pre P -
        InformationTheory.condMutualInfoRVReal C R_post R_pre P := by
  linarith [InformationTheory.condMutualInfoRVReal_eq_cond_sub hC hPost hPre]

/-- Complete rephrasing conditioning `(R_post, R_pre)` yields conditional wording entropy no
greater than partial prefix rephrasing conditioning `R_pre` alone. -/
theorem completeRephrasing_wordingEntropy_le {C : Ω → Clause} {R_pre : Ω → PrefixRephrase}
    {R_post : Ω → SuffixRephrase} {P : Measure Ω} [IsProbabilityMeasure P]
    (hC : AEMeasurable C P) (hPre : AEMeasurable R_pre P) (hPost : AEMeasurable R_post P) :
    InformationTheory.condEntropyRVReal C (fun ω ↦ (R_post ω, R_pre ω)) P ≤
      InformationTheory.condEntropyRVReal C R_pre P :=
  InformationTheory.condEntropyRVReal_prod_right_le hC hPost hPre

/-- Expected semantic information estimated via complete rephrasing conditioning `(R_post, R_pre)`
is at least as large as that estimated via partial prefix rephrasing conditioning `R_pre`. -/
theorem completeRephrasing_semanticInfo_ge {C : Ω → Clause} {R_pre : Ω → PrefixRephrase}
    {R_post : Ω → SuffixRephrase} {P : Measure Ω} [IsProbabilityMeasure P]
    (hC : AEMeasurable C P) (hPre : AEMeasurable R_pre P) (hPost : AEMeasurable R_post P) :
    InformationTheory.shannonEntropyRVReal C P - InformationTheory.condEntropyRVReal C R_pre P ≤
      InformationTheory.shannonEntropyRVReal C P -
        InformationTheory.condEntropyRVReal C (fun ω ↦ (R_post ω, R_pre ω)) P := by
  linarith [completeRephrasing_wordingEntropy_le hC hPre hPost]

end PartialRephrasing

/-! ### 3. Semantic consistency and cross-model deviation bounds -/

section ConsistencyAndDeviations

private lemma pmf_map_equiv_apply {α : Type*} (p : PMF α) (e : α ≃ α) (a : α) :
    (p.map e) (e a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro x hx
    simp [hx.symm]

/-- Pushing a clause distribution `p` forward along a meaning-preserving bijection `e` on
`Clause` leaves the induced meaning distribution `meaningPMF` unchanged. -/
theorem meaningPMF_map_equiv_of_invariant {Clause Meaning : Type*}
    (p : PMF Clause) (meaningOf : Clause → Meaning) (e : Clause ≃ Clause)
    (he : ∀ C, meaningOf (e C) = meaningOf C) :
    meaningPMF (p.map e) meaningOf = meaningPMF p meaningOf := by
  rw [meaningPMF_def, meaningPMF_def, PMF.map_comp]
  congr 1
  funext C
  exact he C

/-- Semantic information `semanticInfo` is invariant under pushing forward the clause distribution
along any meaning-preserving bijection `e` on `Clause`. -/
theorem semanticInfo_map_equiv_of_invariant {Clause Meaning : Type*}
    (b : ℝ) (p : PMF Clause) (meaningOf : Clause → Meaning) (e : Clause ≃ Clause)
    (he : ∀ C, meaningOf (e C) = meaningOf C) (C : Clause) :
    semanticInfo b (p.map e) meaningOf (e C) = semanticInfo b p meaningOf C := by
  rw [semanticInfo_def, semanticInfo_def,
    meaningPMF_map_equiv_of_invariant p meaningOf e he, he C]

private lemma wordingProb_map_equiv_of_invariant {Clause Meaning : Type*}
    (p : PMF Clause) (meaningOf : Clause → Meaning) (e : Clause ≃ Clause)
    (he : ∀ C, meaningOf (e C) = meaningOf C) (C : Clause) :
    wordingProb (p.map e) meaningOf (meaningOf (e C)) (e C) =
      wordingProb p meaningOf (meaningOf C) C := by
  have hM_eq : meaningPMF (p.map e) meaningOf (meaningOf (e C)) =
      meaningPMF p meaningOf (meaningOf C) := by
    rw [meaningPMF_map_equiv_of_invariant p meaningOf e he, he C]
  by_cases hM : meaningPMF p meaningOf (meaningOf C) = 0
  · have hMe : ¬ (meaningPMF (p.map e) meaningOf (meaningOf (e C)) ≠ 0) := by
      rw [hM_eq]
      exact not_not.mpr hM
    have hM' : ¬ (meaningPMF p meaningOf (meaningOf C) ≠ 0) := not_not.mpr hM
    rw [wordingProb_def, wordingProb_def, dite_eq_right hMe, dite_eq_right hM']
  · have hMe : meaningPMF (p.map e) meaningOf (meaningOf (e C)) ≠ 0 := hM_eq ▸ hM
    rw [wordingProb_apply_of_ne_zero _ _ _ _ hMe, wordingProb_apply_of_ne_zero _ _ _ _ hM,
      wordingPMF_apply, wordingPMF_apply, Set.indicator_of_mem rfl, Set.indicator_of_mem rfl,
      pmf_map_equiv_apply, hM_eq]

/-- Wording information `wordingInfo` is invariant under pushing forward the clause distribution
along any meaning-preserving bijection `e` on `Clause`. -/
theorem wordingInfo_map_equiv_of_invariant {Clause Meaning : Type*}
    (b : ℝ) (p : PMF Clause) (meaningOf : Clause → Meaning) (e : Clause ≃ Clause)
    (he : ∀ C, meaningOf (e C) = meaningOf C) (C : Clause) :
    wordingInfo b (p.map e) meaningOf (e C) = wordingInfo b p meaningOf C := by
  rw [wordingInfo_def, wordingInfo_def, wordingProb_map_equiv_of_invariant p meaningOf e he C]

/-- For two rephrasings evaluated under the same language model with total clause information
`I`, the signed semantic information deviation equals minus the wording information deviation. -/
theorem semanticDeviation_eq_neg_wordingDeviation (I I_W₁ I_W₂ : ℝ) :
    (I - I_W₂) - (I - I_W₁) = -(I_W₂ - I_W₁) := by
  ring

/-- For two rephrasings evaluated under the same language model with total clause information
`I`, the absolute semantic information deviation equals the absolute wording information
deviation. -/
theorem abs_semanticDeviation_eq (I I_W₁ I_W₂ : ℝ) :
    |(I - I_W₂) - (I - I_W₁)| = |I_W₂ - I_W₁| := by
  rw [semanticDeviation_eq_neg_wordingDeviation, abs_neg]

/-- Triangle inequality bound on the absolute semantic information deviation between two language
models with total informations `I₁`, `I₂` and wording informations `I_W₁`, `I_W₂`. -/
theorem abs_crossLLM_semanticDeviation_le (I₁ I₂ I_W₁ I_W₂ : ℝ) :
    |(I₂ - I_W₂) - (I₁ - I_W₁)| ≤ |I₂ - I₁| + |I_W₂ - I_W₁| := by
  rw [show (I₂ - I_W₂) - (I₁ - I_W₁) = (I₂ - I₁) - (I_W₂ - I_W₁) by ring]
  exact abs_sub (I₂ - I₁) (I_W₂ - I_W₁)

/-- Triangle inequality bound on the relative semantic information deviation between two language
models when the baseline semantic information `I₁ - I_W₁` is strictly positive. -/
theorem abs_rel_crossLLM_semanticDeviation_le (I₁ I₂ I_W₁ I_W₂ : ℝ)
    (hpos : 0 < I₁ - I_W₁) :
    |((I₂ - I_W₂) - (I₁ - I_W₁)) / (I₁ - I_W₁)| ≤
      (|I₂ - I₁| + |I_W₂ - I_W₁|) / (I₁ - I_W₁) := by
  rw [abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (abs_crossLLM_semanticDeviation_le I₁ I₂ I_W₁ I_W₂) hpos.le

end ConsistencyAndDeviations

/-! ### 4. 15-bin semantic information partition and predictable-clause hierarchy -/

section BinsAndPredictability

/-- Upper endpoints (in bits) of the 14 non-negative semantic-information sampling bins. -/
def semanticBinUpper : Fin 14 → ℝ :=
  ![2, 4, 6, 8, 10, 12, 14, 16, 20, 25, 30, 40, 60, 200]

/-- Definitional unfolding of `semanticBinUpper`. -/
lemma semanticBinUpper_def :
    semanticBinUpper = ![2, 4, 6, 8, 10, 12, 14, 16, 20, 25, 30, 40, 60, 200] := rfl

/-- The sequence `semanticBinUpper` of positive bin upper endpoints is strictly increasing. -/
theorem strictMono_semanticBinUpper : StrictMono semanticBinUpper := by
  refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
  fin_cases i <;> norm_num [semanticBinUpper]

/-- The 15 semantic-information histogram bins partitioning `(-∞, 200)`: bin `0` is `(-∞, 0)`,
bin `1` is `[0, semanticBinUpper 0)`, and for `j : Fin 13`, bin `⟨j.1 + 2, _⟩` is
`[semanticBinUpper j.castSucc, semanticBinUpper j.succ)`. -/
def semanticBin : Fin 15 → Set ℝ
  | ⟨0, _⟩ => Set.Iio 0
  | ⟨1, _⟩ => Set.Ico 0 (semanticBinUpper 0)
  | ⟨j + 2, hj⟩ =>
    let j' : Fin 13 := ⟨j, by omega⟩
    Set.Ico (semanticBinUpper j'.castSucc) (semanticBinUpper j'.succ)

/-- Bin `0` of `semanticBin` is `(-∞, 0)`. -/
@[simp] lemma semanticBin_zero : semanticBin 0 = Set.Iio 0 := rfl

/-- Bin `1` of `semanticBin` is `[0, semanticBinUpper 0)`. -/
@[simp] lemma semanticBin_one : semanticBin 1 = Set.Ico 0 (semanticBinUpper 0) := rfl

/-- For `j : Fin 13`, bin `⟨j.1 + 2, _⟩` of `semanticBin` is
`[semanticBinUpper j.castSucc, semanticBinUpper j.succ)`. -/
@[simp] lemma semanticBin_add_two (j : Fin 13) :
    semanticBin ⟨j.1 + 2, by omega⟩ =
      Set.Ico (semanticBinUpper j.castSucc) (semanticBinUpper j.succ) := rfl

private lemma semanticBinUpper_zero_pos : (0 : ℝ) < semanticBinUpper 0 := by
  norm_num [semanticBinUpper]

private lemma semanticBinUpper_last_eq : semanticBinUpper ⟨13, by omega⟩ = 200 := by
  norm_num [semanticBinUpper]

private def semanticBinUpperBound : Fin 15 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨k + 1, hk⟩ => semanticBinUpper ⟨k, by omega⟩

private lemma semanticBinUpperBound_mono : Monotone semanticBinUpperBound := by
  intro a b hab
  rcases a with ⟨_ | k, ha⟩ <;> rcases b with ⟨_ | m, hb⟩
  · exact le_rfl
  · exact semanticBinUpper_zero_pos.le.trans
      (strictMono_semanticBinUpper.monotone (Fin.zero_le _))
  · exact absurd hab (by simp)
  · exact strictMono_semanticBinUpper.monotone
      (Fin.mk_le_mk.mpr (Nat.succ_le_succ_iff.mp (Fin.mk_le_mk.mp hab)))

private lemma lt_semanticBinUpperBound_of_mem {i : Fin 15} {x : ℝ}
    (hx : x ∈ semanticBin i) : x < semanticBinUpperBound i := by
  rcases i with ⟨_ | _ | j, hj⟩
  · simpa [semanticBinUpperBound] using hx
  · change x ∈ semanticBin 1 at hx
    rw [semanticBin_one, Set.mem_Ico] at hx
    exact hx.2
  · let j' : Fin 13 := ⟨j, by omega⟩
    have hj_eq : (⟨j + 2, hj⟩ : Fin 15) = ⟨j'.1 + 2, by omega⟩ := rfl
    rw [hj_eq, semanticBin_add_two, Set.mem_Ico] at hx
    exact hx.2

private lemma semanticBinUpperBound_le_of_lt_of_mem {i j : Fin 15} (hij : i < j) {x : ℝ}
    (hx : x ∈ semanticBin j) : semanticBinUpperBound i ≤ x := by
  rcases j with ⟨_ | _ | m, hj⟩
  · exact absurd hij (Fin.not_lt_zero _)
  · have hi0 : i = 0 := Fin.ext (by have : i.1 < 1 := hij; omega)
    subst hi0
    change x ∈ semanticBin 1 at hx
    rw [semanticBin_one, Set.mem_Ico] at hx
    exact hx.1
  · let m' : Fin 13 := ⟨m, by omega⟩
    have hm_eq : (⟨m + 2, hj⟩ : Fin 15) = ⟨m'.1 + 2, by omega⟩ := rfl
    rw [hm_eq, semanticBin_add_two, Set.mem_Ico] at hx
    have him : i ≤ ⟨m + 1, by omega⟩ := Fin.mk_le_mk.mpr (by have : i.1 < m + 2 := hij; omega)
    exact (semanticBinUpperBound_mono him).trans hx.1

/-- The 15 semantic-information bins are pairwise disjoint. -/
theorem pairwiseDisjoint_semanticBin : Pairwise (Disjoint on semanticBin) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (lt_semanticBinUpperBound_of_mem hxi).not_ge
      (semanticBinUpperBound_le_of_lt_of_mem hlt hxj)
  · exact hij rfl
  · exact (lt_semanticBinUpperBound_of_mem hxj).not_ge
      (semanticBinUpperBound_le_of_lt_of_mem hgt hxi)

private lemma mem_iUnion_semanticBin_of_lt_upper :
    ∀ n : ℕ, ∀ hn : n ≤ 13, ∀ x : ℝ,
      x < semanticBinUpper ⟨n, by omega⟩ →
      ∃ k : Fin 15, x ∈ semanticBin k
  | 0, _, x, hx => by
    by_cases hx0 : x < 0
    · exact ⟨0, by simpa using hx0⟩
    · exact ⟨1, by simpa [Set.mem_Ico, not_lt.mp hx0] using hx⟩
  | n + 1, hn, x, hx => by
    by_cases hprev : x < semanticBinUpper ⟨n, by omega⟩
    · exact mem_iUnion_semanticBin_of_lt_upper n (by omega) x hprev
    · let j : Fin 13 := ⟨n, by omega⟩
      refine ⟨⟨j.1 + 2, by omega⟩, ?_⟩
      rw [semanticBin_add_two, Set.mem_Ico]
      exact ⟨not_lt.mp hprev, hx⟩

/-- The union of the 15 semantic-information bins equals `Set.Iio (200 : ℝ)`. -/
theorem iUnion_semanticBin_eq_Iio :
    (⋃ k : Fin 15, semanticBin k) = Set.Iio (200 : ℝ) := by
  ext x
  rw [Set.mem_iUnion, Set.mem_Iio]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hlt := lt_semanticBinUpperBound_of_mem hk
    have hle : semanticBinUpperBound k ≤ semanticBinUpperBound ⟨14, by omega⟩ :=
      semanticBinUpperBound_mono (Fin.mk_le_mk.mpr (by omega))
    have htop : semanticBinUpperBound ⟨14, by omega⟩ = 200 := semanticBinUpper_last_eq
    linarith
  · exact mem_iUnion_semanticBin_of_lt_upper 13 le_rfl x (semanticBinUpper_last_eq.symm ▸ hx)

/-- Nested subset chain along the predictable-clause filtering hierarchy: human-verified
predictable clauses form a subset of author-verified model-predictable clauses, which form a
subset of model-predictable clauses, which form a subset of all sampled clauses `S`. -/
theorem predictable_filter_subset_chain {α : Type*} (S : Finset α)
    (gptPred verified humanPred : α → Prop)
    [DecidablePred gptPred] [DecidablePred verified] [DecidablePred humanPred] :
    (S.filter fun c ↦ gptPred c ∧ verified c ∧ humanPred c) ⊆
      (S.filter fun c ↦ gptPred c ∧ verified c) ∧
    (S.filter fun c ↦ gptPred c ∧ verified c) ⊆ S.filter gptPred ∧
    S.filter gptPred ⊆ S := by
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_, Finset.filter_subset gptPred S⟩
  · simp only [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
  · simp only [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hc.2.1⟩

/-- Monotone cardinality chain along the predictable-clause filtering hierarchy over any finite
sampled clause set `S`. -/
theorem predictable_filter_chain {α : Type*} (S : Finset α)
    (gptPred verified humanPred : α → Prop)
    [DecidablePred gptPred] [DecidablePred verified] [DecidablePred humanPred] :
    (S.filter fun c ↦ gptPred c ∧ verified c ∧ humanPred c).card ≤
      (S.filter fun c ↦ gptPred c ∧ verified c).card ∧
    (S.filter fun c ↦ gptPred c ∧ verified c).card ≤ (S.filter gptPred).card ∧
    (S.filter gptPred).card ≤ S.card := by
  obtain ⟨h1, h2, h3⟩ := predictable_filter_subset_chain S gptPred verified humanPred
  exact ⟨Finset.card_le_card h1, Finset.card_le_card h2, Finset.card_le_card h3⟩

end BinsAndPredictability

/-! ### 5. Non-degenerate dialect narrative model witness and numerical verifications -/

section WitnessAndNumerics

private def dialectMeaningOf : Fin 4 → Fin 2
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1

private def dialectInitWeights : Fin 4 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 4
  | 2 => 1 / 8
  | 3 => 1 / 8

private lemma dialectInitWeights_nonneg (c : Fin 4) : 0 ≤ dialectInitWeights c := by
  fin_cases c <;> norm_num [dialectInitWeights]

private def dialectInitPMF : PMF (Fin 4) :=
  PMF.ofFintype (fun c ↦ ENNReal.ofReal (dialectInitWeights c)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ dialectInitWeights_nonneg c,
      Fin.sum_univ_four]
    norm_num [dialectInitWeights])

private def dialectStep1Weights (h : Fin 1 → Fin 4) : Fin 4 → ℝ :=
  if h 0 = 0 then
    fun c ↦ match c with
      | 0 => 1 / 4
      | 1 => 1 / 4
      | 2 => 3 / 8
      | 3 => 1 / 8
  else
    fun c ↦ match c with
      | 0 => 1 / 8
      | 1 => 3 / 8
      | 2 => 1 / 4
      | 3 => 1 / 4

private lemma dialectStep1Weights_nonneg (h : Fin 1 → Fin 4) (c : Fin 4) :
    0 ≤ dialectStep1Weights h c := by
  dsimp only [dialectStep1Weights]
  split_ifs <;> fin_cases c <;> norm_num

private def dialectStep1PMF (h : Fin 1 → Fin 4) : PMF (Fin 4) :=
  PMF.ofFintype (fun c ↦ ENNReal.ofReal (dialectStep1Weights h c)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ dialectStep1Weights_nonneg h c,
      Fin.sum_univ_four]
    dsimp only [dialectStep1Weights]
    split_ifs <;> norm_num)

private def dialectStepPMF : ∀ i : Fin 2, (Fin i.1 → Fin 4) → PMF (Fin 4)
  | 0, _ => dialectInitPMF
  | 1, h => dialectStep1PMF h

private def dialectMeaningAt : ∀ i : Fin 2, (Fin i.1 → Fin 4) → Fin 4 → Fin 2
  | _, _ => dialectMeaningOf

private def dialectNarrative : Fin 2 → Fin 4
  | 0 => 0
  | 1 => 2

private lemma dialectStepPMF_pos (i : Fin 2) (c : Fin 4) :
    dialectStepPMF i (prefixTuple dialectNarrative i) c ≠ 0 := by
  fin_cases i <;> fin_cases c <;>
    simp [dialectStepPMF, dialectInitPMF, dialectInitWeights,
      dialectStep1PMF, dialectStep1Weights, dialectNarrative]

/-- Explicit 2-clause (`L = 2`) autoregressive narrative model over `Fin 4` phrasings (standard vs.
dialect phrasings `0, 1` sharing meaning `0` and `2, 3` sharing meaning `1` in `Fin 2`) with
context-dependent transition kernels, verifying the autoregressive narrative chain rule,
conditional meaning fiber sum, fiber wording factorization, and strict semantic/wording information
inequalities `0 < semanticInfo < clauseInfo` and `0 < wordingInfo < clauseInfo`. -/
theorem exists_nondegenerate_dialect_narrative_model :
    ∃ (stepPMF : ∀ i : Fin 2, (Fin i.1 → Fin 4) → PMF (Fin 4))
      (meaningAt : ∀ i : Fin 2, (Fin i.1 → Fin 4) → Fin 4 → Fin 2)
      (N : Fin 2 → Fin 4),
      (∀ i h, meaningAt i h 0 = 0 ∧ meaningAt i h 1 = 0 ∧
        meaningAt i h 2 = 1 ∧ meaningAt i h 3 = 1) ∧
      stepPMF 0 Fin.elim0 0 ≠ stepPMF 0 Fin.elim0 1 ∧
      stepPMF 1 (fun _ ↦ 0) ≠ stepPMF 1 (fun _ ↦ 1) ∧
      autoregressiveNarrativePMF stepPMF N ≠ 0 ∧
      narrativeInfo 2 (autoregressiveNarrativePMF stepPMF) N =
        ∑ i : Fin 2, clauseInfo 2 stepPMF N i ∧
      (∀ (i : Fin 2) (M : Fin 2),
        (meaningPMF (stepPMF i (prefixTuple N i)) (meaningAt i (prefixTuple N i)) M).toReal =
          ∑ C' ∈ Finset.univ.filter (fun C' ↦ meaningAt i (prefixTuple N i) C' = M),
            (stepPMF i (prefixTuple N i) C').toReal) ∧
      (∀ (i : Fin 2) (C : Fin 4),
        meaningPMF (stepPMF i (prefixTuple N i)) (meaningAt i (prefixTuple N i))
          (meaningAt i (prefixTuple N i) C) *
          wordingProb (stepPMF i (prefixTuple N i)) (meaningAt i (prefixTuple N i))
            (meaningAt i (prefixTuple N i) C) C =
          stepPMF i (prefixTuple N i) C) ∧
      (∀ i : Fin 2,
        0 < semanticInfo 2 (stepPMF i (prefixTuple N i)) (meaningAt i (prefixTuple N i)) (N i) ∧
        semanticInfo 2 (stepPMF i (prefixTuple N i)) (meaningAt i (prefixTuple N i)) (N i) <
          clauseInfo 2 stepPMF N i ∧
        0 < wordingInfo 2 (stepPMF i (prefixTuple N i)) (meaningAt i (prefixTuple N i)) (N i) ∧
        wordingInfo 2 (stepPMF i (prefixTuple N i)) (meaningAt i (prefixTuple N i)) (N i) <
          clauseInfo 2 stepPMF N i) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  refine ⟨dialectStepPMF, dialectMeaningAt, dialectNarrative, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h
    fin_cases i <;> simp [dialectMeaningAt, dialectMeaningOf]
  · intro heq
    have hval := congrArg ENNReal.toReal heq
    simp [dialectStepPMF, dialectInitPMF, dialectInitWeights] at hval
  · intro heq
    have hval := congrArg (fun p ↦ (p 0).toReal) heq
    simp [dialectStepPMF, dialectStep1PMF, dialectStep1Weights] at hval
  · exact (autoregressiveNarrativePMF_ne_zero_iff dialectStepPMF dialectNarrative).2
      fun i ↦ dialectStepPMF_pos i (dialectNarrative i)
  · exact narrativeInfo_autoregressive_eq_sum hb dialectStepPMF dialectNarrative
      fun i ↦ dialectStepPMF_pos i (dialectNarrative i)
  · intro i M
    exact meaningPMF_toReal_eq_sum_filter
      (dialectStepPMF i (prefixTuple dialectNarrative i))
      (dialectMeaningAt i (prefixTuple dialectNarrative i)) M
  · intro i C
    exact meaningPMF_mul_wordingProb_eq
      (dialectStepPMF i (prefixTuple dialectNarrative i))
      (dialectMeaningAt i (prefixTuple dialectNarrative i)) C
  · intro i
    set p := dialectStepPMF i (prefixTuple dialectNarrative i)
    set m := dialectMeaningAt i (prefixTuple dialectNarrative i)
    have hNi : p (dialectNarrative i) ≠ 0 := dialectStepPMF_pos i (dialectNarrative i)
    have hsyn : ∃ C', C' ≠ dialectNarrative i ∧ m C' = m (dialectNarrative i) ∧ p C' ≠ 0 := by
      fin_cases i
      · exact ⟨1, by decide, rfl, dialectStepPMF_pos 0 1⟩
      · exact ⟨3, by decide, rfl, dialectStepPMF_pos 1 3⟩
    have hdiff : ∃ C', p C' ≠ 0 ∧ m C' ≠ m (dialectNarrative i) := by
      fin_cases i
      · exact ⟨2, dialectStepPMF_pos 0 2, by simp [m, dialectMeaningAt, dialectMeaningOf,
          dialectNarrative]⟩
      · exact ⟨0, dialectStepPMF_pos 1 0, by simp [m, dialectMeaningAt, dialectMeaningOf,
          dialectNarrative]⟩
    have hsem_pos : 0 < semanticInfo 2 p m (dialectNarrative i) := by
      refine lt_of_le_of_ne (semanticInfo_nonneg hb p m hNi) fun h0 ↦ ?_
      obtain ⟨C', hC', hne⟩ := hdiff
      exact hne ((semanticInfo_eq_zero_iff hb p m hNi).1 h0.symm C' hC')
    have hsem_lt : semanticInfo 2 p m (dialectNarrative i) < clauseInfo 2 dialectStepPMF
        dialectNarrative i := by
      rw [clauseInfo_def]
      exact semanticInfo_lt_probInfo_of_synonym hb p m hNi hsyn
    have hword_pos : 0 < wordingInfo 2 p m (dialectNarrative i) :=
      wordingInfo_pos_of_synonym hb p m hNi hsyn
    have hword_lt : wordingInfo 2 p m (dialectNarrative i) < clauseInfo 2 dialectStepPMF
        dialectNarrative i := by
      rw [clauseInfo_def]
      linarith [probInfo_eq_semanticInfo_add_wordingInfo hb p m hNi]
    exact ⟨hsem_pos, hsem_lt, hword_pos, hword_lt⟩

/-- Exact numerical verification of the token-level total information sum (`38.3` bits),
rounded token-level wording information sum (`24.5` bits), and reported semantic information
difference (`38.3 - 24.4 = 13.9` bits) for the Boy Scout narrative swimming-cramps clause. -/
theorem boyScoutClause7_token_sums :
    (1.8 + 11.1 + 0.8 + 3.7 + 4.3 + 0.7 + 2.2 + 7.4 + 5.4 + 0.9 : ℝ) = 38.3 ∧
    (1.9 + 11.2 + 1.6 + 1.0 + 0.1 + 0.4 + 0.9 + 5.8 + 1.5 + 0.1 : ℝ) = 24.5 ∧
    (38.3 - 24.4 : ℝ) = 13.9 := by
  norm_num

/-- Exact numerical verification of the semantic information difference (`25.2 - 14.0 = 11.2`
bits), token-level wording information sum (`14.0` bits), and rounded token-level total
information sum (`25.1` bits) for the Boy Scout narrative call-for-help clause. -/
theorem boyScoutClause8_fig2_sums :
    (25.2 - 14.0 : ℝ) = 11.2 ∧
    (0.7 + 0.4 + 0.9 + 2.2 + 7.0 + 1.9 + 0.9 : ℝ) = 14.0 ∧
    (3.4 + 2.1 + 4.5 + 6.0 + 4.1 + 3.4 + 1.6 : ℝ) = 25.1 := by
  norm_num

end WitnessAndNumerics

end Papers.arxiv_2411_12728

end
