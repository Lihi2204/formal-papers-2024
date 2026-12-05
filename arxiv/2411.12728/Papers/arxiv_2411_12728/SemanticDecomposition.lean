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

public import Papers.arxiv_2411_12728.NarrativeModel

/-!
# Semantic Information and Wording Information Decomposition

Formalization of the single-meaning approximation, conditional meaning distribution,
meaning-conditioned wording distribution, clause-level semantic and wording information
decomposition, cumulative semantic and wording information curves, and the Shannon grouping /
data-processing bridge.

## Main declarations

- `singleMeaningKernel`, `singleMeaningKernel_apply`, `meaningPMF`, `meaningPMF_apply`,
  `meaningPMF_apply_eq_tsum`, `meaningPMF_apply_eq_tsum_subtype`,
  `meaningPMF_toReal_eq_sum_filter`, `meaningPMF_toReal_eq_sum_kernel`, `clause_le_meaningPMF`,
  `meaningPMF_apply_ne_zero_of_ne_zero`: deterministic single-meaning transition kernel,
  conditional meaning distribution, and equivalent kernel / fiber-sum representations.
- `wordingPMF`, `wordingPMF_apply`, `wordingProb`, `wordingProb_apply_of_ne_zero`,
  `wordingProb_le_one`, `wordingProb_ne_top`, `wordingProb_eq_zero_of_ne`,
  `tsum_meaningPMF_mul_wordingProb`, `meaningPMF_mul_wordingProb_eq`,
  `sum_meaningPMF_mul_wordingProb_toReal_eq`, `wordingProb_eq_one_of_unique_wording`,
  `wordingProb_lt_one_of_synonym`: fiber-conditioned wording distribution, clause probability
  factorization over meanings, and unique-wording vs. synonym characterizations.
- `semanticInfo`, `wordingInfo`, `semanticInfo_eq_sub`,
  `probInfo_eq_semanticInfo_add_wordingInfo`, `semanticInfo_nonneg`, `wordingInfo_nonneg`,
  `semanticInfo_le_probInfo`, `wordingInfo_le_probInfo`, `wordingInfo_eq_zero_iff`,
  `semanticInfo_eq_probInfo_iff`, `wordingInfo_pos_of_synonym`,
  `semanticInfo_lt_probInfo_of_synonym`, `semanticInfo_eq_zero_iff`: base-$b$ clause semantic
  and wording information decomposition and rigidity characterizations.
- `stepSemanticInfo`, `stepWordingInfo`, `cumulativeSemanticInfo`, `cumulativeWordingInfo`,
  `cumulativeSemanticInfo_zero`, `cumulativeWordingInfo_zero`, `cumulativeSemanticInfo_succ`,
  `cumulativeWordingInfo_succ`, `cumulativeSemanticInfo_self`, `cumulativeWordingInfo_self`,
  `cumulativeSemanticInfo_eq_sub`, `cumulativeSemanticInfo_nonneg`,
  `cumulativeWordingInfo_nonneg`, `cumulativeSemanticInfo_le_cumulativeInfo`,
  `cumulativeSemanticInfo_mono`: autoregressive cumulative semantic and wording information
  curves.
- `expected_probInfo_eq_pmfShannonEntropyReal`, `expected_semanticInfo_eq_pmfShannonEntropyReal`,
  `expected_semanticInfo_le_expected_probInfo`, `expected_semanticInfo_eq_expected_probInfo_iff`,
  `expected_probInfo_eq_expected_semanticInfo_add_wording`, `expected_wordingInfo_eq_fiber_entropy`,
  `expected_probInfo_eq_expected_semanticInfo_add_wordingInfo`: expected information identities,
  data-processing inequality with support-injectivity equality characterization, and Shannon
  grouping decomposition.
- `exists_nondegenerate_semantic_decomposition`: explicit 3-clause, 2-meaning witness with
  strictly positive semantic and wording informations.

## Source correspondence

In `info_narrative.tex` (`arXiv:2411.12728v1`, Section 2):
- `\label{eq:m_cond_sum}` (Eq. 4): `singleMeaningKernel`, `meaningPMF`,
  `meaningPMF_apply_eq_tsum`, `meaningPMF_apply_eq_tsum_subtype`,
  `meaningPMF_toReal_eq_sum_filter`, `meaningPMF_toReal_eq_sum_kernel`, `clause_le_meaningPMF`,
  `meaningPMF_apply_ne_zero_of_ne_zero`.
- `\label{eq:c_cond_sum}` (Eq. 5): `wordingPMF`, `wordingProb`, `wordingProb_eq_zero_of_ne`,
  `tsum_meaningPMF_mul_wordingProb`, `meaningPMF_mul_wordingProb_eq`,
  `sum_meaningPMF_mul_wordingProb_toReal_eq`, `wordingProb_eq_one_of_unique_wording`,
  `wordingProb_lt_one_of_synonym`.
- `\label{eq:info_sem_clause}` (Eq. 6): `semanticInfo`, `wordingInfo`, `semanticInfo_eq_sub`,
  `probInfo_eq_semanticInfo_add_wordingInfo`, `semanticInfo_nonneg`, `wordingInfo_nonneg`,
  `semanticInfo_le_probInfo`, `wordingInfo_le_probInfo`, `wordingInfo_eq_zero_iff`,
  `semanticInfo_eq_probInfo_iff`, `wordingInfo_pos_of_synonym`,
  `semanticInfo_lt_probInfo_of_synonym`, `semanticInfo_eq_zero_iff`.
- Figure 1A and Shannon grouping bridge: `stepSemanticInfo`, `stepWordingInfo`,
  `cumulativeSemanticInfo`, `cumulativeWordingInfo`, `cumulativeSemanticInfo_eq_sub`,
  `cumulativeSemanticInfo_nonneg`, `cumulativeWordingInfo_nonneg`,
  `cumulativeSemanticInfo_le_cumulativeInfo`, `cumulativeSemanticInfo_mono`,
  `expected_probInfo_eq_pmfShannonEntropyReal`, `expected_semanticInfo_eq_pmfShannonEntropyReal`,
  `expected_semanticInfo_le_expected_probInfo`, `expected_semanticInfo_eq_expected_probInfo_iff`,
  `expected_probInfo_eq_expected_semanticInfo_add_wording`, `expected_wordingInfo_eq_fiber_entropy`,
  `expected_probInfo_eq_expected_semanticInfo_add_wordingInfo`.
- Non-degenerate witness: `exists_nondegenerate_semantic_decomposition`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2411_12728

/-! ### 1. Single-meaning approximation and conditional meaning distribution -/

section MeaningDistribution

variable {Clause Meaning : Type*}

/-- Deterministic conditional meaning kernel $P(M \mid C) = \delta_{M, \mathrm{meaningOf}(C)}$
under the single-meaning approximation. -/
def singleMeaningKernel (meaningOf : Clause → Meaning) (C : Clause) : PMF Meaning :=
  PMF.pure (meaningOf C)

/-- Definitional unfolding of `singleMeaningKernel`. -/
lemma singleMeaningKernel_def (meaningOf : Clause → Meaning) (C : Clause) :
    singleMeaningKernel meaningOf C = PMF.pure (meaningOf C) := rfl

/-- Conditional meaning distribution $P_M = \mathrm{meaningOf}_\# p$ induced by a clause
distribution `p : PMF Clause` and a context-fixed meaning map `meaningOf : Clause → Meaning`. -/
def meaningPMF (p : PMF Clause) (meaningOf : Clause → Meaning) : PMF Meaning :=
  p.map meaningOf

/-- Definitional unfolding of `meaningPMF`. -/
lemma meaningPMF_def (p : PMF Clause) (meaningOf : Clause → Meaning) :
    meaningPMF p meaningOf = p.map meaningOf := rfl

/-- Pointwise evaluation of `singleMeaningKernel meaningOf C` at `M`: equals `1` if
`M = meaningOf C` and `0` otherwise. -/
@[simp, grind =] lemma singleMeaningKernel_apply {Clause Meaning : Type*} [DecidableEq Meaning]
    (meaningOf : Clause → Meaning) (C : Clause) (M : Meaning) :
    singleMeaningKernel meaningOf C M = if M = meaningOf C then 1 else 0 := by
  classical
  rw [singleMeaningKernel_def, PMF.pure_apply]
  split_ifs <;> simp

/-- Pointwise evaluation of `meaningPMF p meaningOf` at `M` as an indicator-weighted sum over
clauses. -/
@[simp, grind =] lemma meaningPMF_apply {Clause Meaning : Type*} [DecidableEq Meaning]
    (p : PMF Clause) (meaningOf : Clause → Meaning) (M : Meaning) :
    meaningPMF p meaningOf M = ∑' C' : Clause, if M = meaningOf C' then p C' else 0 := by
  classical
  rw [meaningPMF_def, PMF.map_apply]
  refine tsum_congr fun C' ↦ ?_
  split_ifs <;> simp

/-- Kernel-sum expansion of the conditional meaning probability:
`meaningPMF p meaningOf M = ∑' C', singleMeaningKernel meaningOf C' M * p C'`. -/
theorem meaningPMF_apply_eq_tsum (p : PMF Clause) (meaningOf : Clause → Meaning) (M : Meaning) :
    (meaningPMF p meaningOf) M =
      ∑' C' : Clause, singleMeaningKernel meaningOf C' M * p C' := by
  classical
  rw [meaningPMF_apply]
  refine tsum_congr fun C' ↦ ?_
  rw [singleMeaningKernel_apply]
  split_ifs <;> simp

/-- Subtype-fiber expansion of the conditional meaning probability over clauses `C'` with
`meaningOf C' = M`. -/
theorem meaningPMF_apply_eq_tsum_subtype (p : PMF Clause) (meaningOf : Clause → Meaning)
    (M : Meaning) :
    (meaningPMF p meaningOf) M =
      ∑' C' : {C' : Clause // meaningOf C' = M}, p C'.1 := by
  classical
  rw [meaningPMF_apply]
  refine (tsum_congr fun C' ↦ ?_).trans
    (tsum_subtype {C' : Clause | meaningOf C' = M} p).symm
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- On a finite clause alphabet `Clause` with decidable meaning equality, the real-valued
meaning probability `((meaningPMF p meaningOf) M).toReal` equals the filtered sum over clauses
mapping to `M`. -/
theorem meaningPMF_toReal_eq_sum_filter [Fintype Clause] [DecidableEq Meaning]
    (p : PMF Clause) (meaningOf : Clause → Meaning) (M : Meaning) :
    ((meaningPMF p meaningOf) M).toReal =
      ∑ C' ∈ Finset.univ.filter (fun C' ↦ meaningOf C' = M), (p C').toReal := by
  rw [meaningPMF_apply, tsum_fintype,
    ENNReal.toReal_sum fun C' _ ↦ by split_ifs <;> simp [p.apply_ne_top]]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun C' _ ↦ ?_
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- On a finite clause alphabet `Clause`, `((meaningPMF p meaningOf) M).toReal` equals the
kernel-weighted sum over all clauses `C'`. -/
theorem meaningPMF_toReal_eq_sum_kernel [Fintype Clause]
    (p : PMF Clause) (meaningOf : Clause → Meaning) (M : Meaning) :
    ((meaningPMF p meaningOf) M).toReal =
      ∑ C' : Clause, (singleMeaningKernel meaningOf C' M).toReal * (p C').toReal := by
  rw [meaningPMF_apply_eq_tsum, tsum_fintype,
    ENNReal.toReal_sum fun C' _ ↦
      ENNReal.mul_ne_top ((singleMeaningKernel meaningOf C').apply_ne_top M) (p.apply_ne_top C')]
  exact Finset.sum_congr rfl fun C' _ ↦ ENNReal.toReal_mul

/-- Every clause `C` has probability at most the probability of its assigned meaning `meaningOf C`.
-/
lemma clause_le_meaningPMF (p : PMF Clause) (meaningOf : Clause → Meaning) (C : Clause) :
    p C ≤ meaningPMF p meaningOf (meaningOf C) := by
  classical
  rw [meaningPMF_apply]
  calc p C = if meaningOf C = meaningOf C then p C else 0 := by simp
    _ ≤ ∑' C' : Clause, if meaningOf C = meaningOf C' then p C' else 0 :=
      le_tsum (fun C' : Clause ↦ if meaningOf C = meaningOf C' then p C' else 0) C

/-- If a clause `C` has nonzero probability `p C ≠ 0`, then its meaning `meaningOf C` has
nonzero probability under `meaningPMF p meaningOf`. -/
lemma meaningPMF_apply_ne_zero_of_ne_zero {p : PMF Clause} (meaningOf : Clause → Meaning)
    {C : Clause} (hC : p C ≠ 0) :
    meaningPMF p meaningOf (meaningOf C) ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hC) (clause_le_meaningPMF p meaningOf C))

end MeaningDistribution

/-! ### 2. Meaning-conditioned wording distribution and clause decomposition -/

section WordingDistribution

variable {Clause Meaning : Type*}

/-- Normalized conditional wording `PMF` over clauses sharing meaning `M`, defined via
`PMF.fiberCond` whenever `meaningPMF p meaningOf M ≠ 0`. -/
def wordingPMF (p : PMF Clause) (meaningOf : Clause → Meaning) (M : Meaning)
    (hM : meaningPMF p meaningOf M ≠ 0) : PMF Clause :=
  p.fiberCond meaningOf M hM

/-- Definitional unfolding of `wordingPMF` in terms of `PMF.fiberCond`. -/
lemma wordingPMF_def (p : PMF Clause) (meaningOf : Clause → Meaning) (M : Meaning)
    (hM : meaningPMF p meaningOf M ≠ 0) :
    wordingPMF p meaningOf M hM = p.fiberCond meaningOf M hM := rfl

/-- Pointwise evaluation of `wordingPMF p meaningOf M hM` at clause `C`. -/
@[simp, grind =] lemma wordingPMF_apply (p : PMF Clause) (meaningOf : Clause → Meaning)
    (M : Meaning) (hM : meaningPMF p meaningOf M ≠ 0) (C : Clause) :
    wordingPMF p meaningOf M hM C =
      (meaningOf ⁻¹' {M}).indicator p C * (meaningPMF p meaningOf M)⁻¹ :=
  PMF.fiberCond_apply p meaningOf M hM C

/-- Totalized conditional wording probability $P(C \mid M)$ in `ℝ≥0∞`, returning `0` on
zero-probability meanings `meaningPMF p meaningOf M = 0`. -/
def wordingProb (p : PMF Clause) (meaningOf : Clause → Meaning) (M : Meaning) (C : Clause) :
    ℝ≥0∞ :=
  if hM : meaningPMF p meaningOf M ≠ 0 then wordingPMF p meaningOf M hM C else 0

/-- Definitional unfolding of `wordingProb`. -/
lemma wordingProb_def (p : PMF Clause) (meaningOf : Clause → Meaning) (M : Meaning) (C : Clause) :
    wordingProb p meaningOf M C =
      if hM : meaningPMF p meaningOf M ≠ 0 then wordingPMF p meaningOf M hM C else 0 := rfl

/-- On any meaning `M` with nonzero probability, `wordingProb p meaningOf M C` coincides with
`wordingPMF p meaningOf M hM C`. -/
@[simp] lemma wordingProb_apply_of_ne_zero (p : PMF Clause) (meaningOf : Clause → Meaning)
    (M : Meaning) (C : Clause) (hM : meaningPMF p meaningOf M ≠ 0) :
    wordingProb p meaningOf M C = wordingPMF p meaningOf M hM C :=
  dite_eq_left hM

/-- Conditional wording probability `wordingProb p meaningOf M C` never exceeds `1`. -/
lemma wordingProb_le_one (p : PMF Clause) (meaningOf : Clause → Meaning) (M : Meaning)
    (C : Clause) :
    wordingProb p meaningOf M C ≤ 1 := by
  rw [wordingProb_def]
  split_ifs with hM
  · exact (wordingPMF p meaningOf M hM).coe_le_one C
  · exact zero_le_one

/-- Conditional wording probability `wordingProb p meaningOf M C` is finite (`≠ ⊤`). -/
lemma wordingProb_ne_top (p : PMF Clause) (meaningOf : Clause → Meaning) (M : Meaning)
    (C : Clause) :
    wordingProb p meaningOf M C ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (wordingProb_le_one p meaningOf M C)

/-- Under the single-meaning approximation, `wordingProb p meaningOf M' C = 0` whenever
`meaningOf C ≠ M'`. -/
lemma wordingProb_eq_zero_of_ne (p : PMF Clause) (meaningOf : Clause → Meaning)
    {M' : Meaning} {C : Clause} (hne : meaningOf C ≠ M') :
    wordingProb p meaningOf M' C = 0 := by
  rw [wordingProb_def]
  split_ifs with hM
  · rw [wordingPMF_apply, Set.indicator_of_notMem (by simp [hne]), zero_mul]
  · rfl

/-- Sum over all meanings `M'` of `meaningPMF p meaningOf M' * wordingProb p meaningOf M' C`
collapses to the single term at `M' = meaningOf C`. -/
theorem tsum_meaningPMF_mul_wordingProb (p : PMF Clause) (meaningOf : Clause → Meaning)
    (C : Clause) :
    ∑' M' : Meaning, meaningPMF p meaningOf M' * wordingProb p meaningOf M' C =
      meaningPMF p meaningOf (meaningOf C) * wordingProb p meaningOf (meaningOf C) C := by
  classical
  refine tsum_eq_single (meaningOf C) fun M' hM' ↦ ?_
  rw [wordingProb_eq_zero_of_ne p meaningOf hM'.symm, mul_zero]

/-- Multiplicative factorization of clause probability into meaning probability and conditional
wording probability: `meaningPMF p meaningOf (meaningOf C) * wordingProb p meaningOf (meaningOf C) C
= p C`. -/
theorem meaningPMF_mul_wordingProb_eq (p : PMF Clause) (meaningOf : Clause → Meaning)
    (C : Clause) :
    meaningPMF p meaningOf (meaningOf C) * wordingProb p meaningOf (meaningOf C) C = p C := by
  by_cases hC : p C = 0
  · have hw0 : wordingProb p meaningOf (meaningOf C) C = 0 := by
      rw [wordingProb_def]
      split_ifs with hM
      · rw [wordingPMF_apply, Set.indicator_of_mem (by simp), hC, zero_mul]
      · rfl
    rw [hC, hw0, mul_zero]
  · have hM : meaningPMF p meaningOf (meaningOf C) ≠ 0 :=
      meaningPMF_apply_ne_zero_of_ne_zero meaningOf hC
    rw [wordingProb_apply_of_ne_zero _ _ _ _ hM, wordingPMF_apply,
      Set.indicator_of_mem (by simp), mul_comm (p C), ← mul_assoc,
      ENNReal.mul_inv_cancel hM ((meaningPMF p meaningOf).apply_ne_top (meaningOf C)), one_mul]

/-- Finite-meaning real-valued law of total probability decomposing `(p C).toReal` across all
meanings `M' : Meaning`. -/
theorem sum_meaningPMF_mul_wordingProb_toReal_eq [Fintype Meaning] (p : PMF Clause)
    (meaningOf : Clause → Meaning) (C : Clause) :
    ∑ M' : Meaning, (meaningPMF p meaningOf M').toReal * (wordingProb p meaningOf M' C).toReal =
      (p C).toReal := by
  have htsum := tsum_meaningPMF_mul_wordingProb p meaningOf C
  rw [tsum_fintype, meaningPMF_mul_wordingProb_eq] at htsum
  have htoReal := congrArg ENNReal.toReal htsum
  rw [ENNReal.toReal_sum fun M' _ ↦
    ENNReal.mul_ne_top ((meaningPMF p meaningOf).apply_ne_top M')
      (wordingProb_ne_top p meaningOf M' C)] at htoReal
  simpa [ENNReal.toReal_mul] using htoReal

/-- Unique-wording reduction: when `C` is the unique positive-probability clause carrying meaning
`meaningOf C`, its conditional wording probability is `1` and `p C` equals its meaning
probability. -/
theorem wordingProb_eq_one_of_unique_wording (p : PMF Clause) (meaningOf : Clause → Meaning)
    {C : Clause} (hC : p C ≠ 0)
    (huniq : ∀ C', meaningOf C' = meaningOf C → p C' ≠ 0 → C' = C) :
    wordingProb p meaningOf (meaningOf C) C = 1 ∧
      p C = meaningPMF p meaningOf (meaningOf C) := by
  classical
  have hM_eq : meaningPMF p meaningOf (meaningOf C) = p C := by
    rw [meaningPMF_apply, tsum_eq_single C]
    · simp
    · intro C' hne
      split_ifs with hmean
      · by_contra hp0
        exact hne (huniq C' hmean.symm hp0)
      · rfl
  refine ⟨?_, hM_eq.symm⟩
  have hM0 : meaningPMF p meaningOf (meaningOf C) ≠ 0 := hM_eq ▸ hC
  rw [wordingProb_apply_of_ne_zero _ _ _ _ hM0, wordingPMF_apply,
    Set.indicator_of_mem (by simp), hM_eq]
  exact ENNReal.mul_inv_cancel hC (p.apply_ne_top C)

/-- Synonym reduction: when another positive-probability clause `C' ≠ C` shares the meaning
`meaningOf C`, the conditional wording probability of `C` is strictly below `1` and
`p C < meaningPMF p meaningOf (meaningOf C)`. -/
theorem wordingProb_lt_one_of_synonym (p : PMF Clause) (meaningOf : Clause → Meaning)
    {C : Clause} (hC : p C ≠ 0)
    (hsyn : ∃ C', C' ≠ C ∧ meaningOf C' = meaningOf C ∧ p C' ≠ 0) :
    wordingProb p meaningOf (meaningOf C) C < 1 ∧
      p C < meaningPMF p meaningOf (meaningOf C) := by
  classical
  obtain ⟨C', hne, hmean, hC'⟩ := hsyn
  have hsum_le : p C + p C' ≤ meaningPMF p meaningOf (meaningOf C) := by
    rw [meaningPMF_apply]
    have hpair : p C + p C' =
        ∑ X ∈ ({C, C'} : Finset Clause), if meaningOf C = meaningOf X then p X else 0 := by
      rw [Finset.sum_pair hne.symm]
      simp [hmean]
    rw [hpair]
    exact sum_le_tsum ({C, C'} : Finset Clause)
  have hlt : p C < meaningPMF p meaningOf (meaningOf C) :=
    lt_of_lt_of_le (ENNReal.lt_add_right (p.apply_ne_top C) hC') hsum_le
  refine ⟨?_, hlt⟩
  have hM0 : meaningPMF p meaningOf (meaningOf C) ≠ 0 :=
    meaningPMF_apply_ne_zero_of_ne_zero meaningOf hC
  have hM_top : meaningPMF p meaningOf (meaningOf C) ≠ ⊤ :=
    (meaningPMF p meaningOf).apply_ne_top (meaningOf C)
  rw [wordingProb_apply_of_ne_zero _ _ _ _ hM0, wordingPMF_apply,
    Set.indicator_of_mem (by simp)]
  calc p C * (meaningPMF p meaningOf (meaningOf C))⁻¹
      < meaningPMF p meaningOf (meaningOf C) * (meaningPMF p meaningOf (meaningOf C))⁻¹ :=
        ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr hM_top) (ENNReal.inv_ne_top.mpr hM0) hlt
    _ = 1 := ENNReal.mul_inv_cancel hM0 hM_top

end WordingDistribution

/-! ### 3. Semantic information and wording information decomposition -/

section ClauseInformationDecomposition

variable {Clause Meaning : Type*}

/-- Base-`b` semantic information $I_M(C) = -\log_b P(\mathrm{meaningOf}(C))$ of a clause `C`
under clause distribution `p`. -/
def semanticInfo (b : ℝ) (p : PMF Clause) (meaningOf : Clause → Meaning) (C : Clause) : ℝ :=
  probInfo b (meaningPMF p meaningOf (meaningOf C))

/-- Definitional unfolding of `semanticInfo`. -/
lemma semanticInfo_def (b : ℝ) (p : PMF Clause) (meaningOf : Clause → Meaning) (C : Clause) :
    semanticInfo b p meaningOf C = probInfo b (meaningPMF p meaningOf (meaningOf C)) := rfl

/-- Base-`b` wording information $I_W(C) = -\log_b P(C \mid \mathrm{meaningOf}(C))$ of a clause `C`
under clause distribution `p`. -/
def wordingInfo (b : ℝ) (p : PMF Clause) (meaningOf : Clause → Meaning) (C : Clause) : ℝ :=
  probInfo b (wordingProb p meaningOf (meaningOf C) C)

/-- Definitional unfolding of `wordingInfo`. -/
lemma wordingInfo_def (b : ℝ) (p : PMF Clause) (meaningOf : Clause → Meaning) (C : Clause) :
    wordingInfo b p meaningOf C = probInfo b (wordingProb p meaningOf (meaningOf C) C) := rfl

private lemma wordingProb_ne_zero_of_ne_zero {p : PMF Clause} (meaningOf : Clause → Meaning)
    {C : Clause} (hC : p C ≠ 0) :
    wordingProb p meaningOf (meaningOf C) C ≠ 0 := by
  have hM : meaningPMF p meaningOf (meaningOf C) ≠ 0 :=
    meaningPMF_apply_ne_zero_of_ne_zero meaningOf hC
  rw [wordingProb_apply_of_ne_zero _ _ _ _ hM, wordingPMF_apply,
    Set.indicator_of_mem (by simp)]
  exact mul_ne_zero hC (ENNReal.inv_ne_zero.mpr ((meaningPMF p meaningOf).apply_ne_top _))

/-- Additive clause information decomposition $I(C) = I_M(C) + I_W(C)$ for base `1 < b` and
positive-probability clause `p C ≠ 0`. -/
theorem probInfo_eq_semanticInfo_add_wordingInfo {b : ℝ} (hb : 1 < b)
    (p : PMF Clause) (meaningOf : Clause → Meaning) {C : Clause} (hC : p C ≠ 0) :
    probInfo b (p C) = semanticInfo b p meaningOf C + wordingInfo b p meaningOf C := by
  have hM0 : meaningPMF p meaningOf (meaningOf C) ≠ 0 :=
    meaningPMF_apply_ne_zero_of_ne_zero meaningOf hC
  have hw0 : wordingProb p meaningOf (meaningOf C) C ≠ 0 :=
    wordingProb_ne_zero_of_ne_zero meaningOf hC
  rw [← meaningPMF_mul_wordingProb_eq p meaningOf C,
    probInfo_mul hb hM0 ((meaningPMF p meaningOf).apply_ne_top _) hw0
      (wordingProb_ne_top p meaningOf (meaningOf C) C),
    semanticInfo_def, wordingInfo_def]

/-- Semantic information subtraction formula $I_M(C) = I(C) - I_W(C)$ for base `1 < b` and
positive-probability clause `p C ≠ 0`. -/
theorem semanticInfo_eq_sub {b : ℝ} (hb : 1 < b)
    (p : PMF Clause) (meaningOf : Clause → Meaning) {C : Clause} (hC : p C ≠ 0) :
    semanticInfo b p meaningOf C = probInfo b (p C) - wordingInfo b p meaningOf C := by
  linarith [probInfo_eq_semanticInfo_add_wordingInfo hb p meaningOf hC]

/-- Semantic information `semanticInfo b p meaningOf C` is nonnegative for `1 < b` and
`p C ≠ 0`. -/
lemma semanticInfo_nonneg {b : ℝ} (hb : 1 < b) (p : PMF Clause) (meaningOf : Clause → Meaning)
    {C : Clause} (hC : p C ≠ 0) :
    0 ≤ semanticInfo b p meaningOf C :=
  probInfo_nonneg hb (meaningPMF_apply_ne_zero_of_ne_zero meaningOf hC)
    ((meaningPMF p meaningOf).coe_le_one (meaningOf C))

/-- Wording information `wordingInfo b p meaningOf C` is nonnegative for `1 < b` and
`p C ≠ 0`. -/
lemma wordingInfo_nonneg {b : ℝ} (hb : 1 < b) (p : PMF Clause) (meaningOf : Clause → Meaning)
    {C : Clause} (hC : p C ≠ 0) :
    0 ≤ wordingInfo b p meaningOf C :=
  probInfo_nonneg hb (wordingProb_ne_zero_of_ne_zero meaningOf hC)
    (wordingProb_le_one p meaningOf (meaningOf C) C)

/-- Semantic information never exceeds total clause information for `1 < b` and `p C ≠ 0`. -/
lemma semanticInfo_le_probInfo {b : ℝ} (hb : 1 < b) (p : PMF Clause)
    (meaningOf : Clause → Meaning) {C : Clause} (hC : p C ≠ 0) :
    semanticInfo b p meaningOf C ≤ probInfo b (p C) := by
  linarith [probInfo_eq_semanticInfo_add_wordingInfo hb p meaningOf hC,
    wordingInfo_nonneg hb p meaningOf hC]

/-- Wording information never exceeds total clause information for `1 < b` and `p C ≠ 0`. -/
lemma wordingInfo_le_probInfo {b : ℝ} (hb : 1 < b) (p : PMF Clause)
    (meaningOf : Clause → Meaning) {C : Clause} (hC : p C ≠ 0) :
    wordingInfo b p meaningOf C ≤ probInfo b (p C) := by
  linarith [probInfo_eq_semanticInfo_add_wordingInfo hb p meaningOf hC,
    semanticInfo_nonneg hb p meaningOf hC]

/-- For `1 < b` and `p C ≠ 0`, wording information vanishes if and only if `C` is the unique
positive-probability clause expressing `meaningOf C`. -/
theorem wordingInfo_eq_zero_iff {b : ℝ} (hb : 1 < b) (p : PMF Clause)
    (meaningOf : Clause → Meaning) {C : Clause} (hC : p C ≠ 0) :
    wordingInfo b p meaningOf C = 0 ↔
      ∀ C', meaningOf C' = meaningOf C → p C' ≠ 0 → C' = C := by
  rw [wordingInfo_def, probInfo_eq_zero_iff hb (wordingProb_ne_zero_of_ne_zero meaningOf hC)
    (wordingProb_le_one p meaningOf (meaningOf C) C)]
  refine ⟨fun hw1 C' hmean hC' ↦ ?_, fun huniq ↦
    (wordingProb_eq_one_of_unique_wording p meaningOf hC huniq).1⟩
  by_contra hne
  exact (wordingProb_lt_one_of_synonym p meaningOf hC ⟨C', hne, hmean, hC'⟩).1.ne hw1

/-- For `1 < b` and `p C ≠ 0`, semantic information equals total clause information if and only if
`C` is the unique positive-probability clause expressing `meaningOf C`. -/
theorem semanticInfo_eq_probInfo_iff {b : ℝ} (hb : 1 < b) (p : PMF Clause)
    (meaningOf : Clause → Meaning) {C : Clause} (hC : p C ≠ 0) :
    semanticInfo b p meaningOf C = probInfo b (p C) ↔
      ∀ C', meaningOf C' = meaningOf C → p C' ≠ 0 → C' = C := by
  rw [semanticInfo_eq_sub hb p meaningOf hC, sub_eq_self,
    wordingInfo_eq_zero_iff hb p meaningOf hC]

/-- Whenever another positive-probability clause `C' ≠ C` shares `meaningOf C`, wording
information is strictly positive for `1 < b`. -/
theorem wordingInfo_pos_of_synonym {b : ℝ} (hb : 1 < b) (p : PMF Clause)
    (meaningOf : Clause → Meaning) {C : Clause} (hC : p C ≠ 0)
    (hsyn : ∃ C', C' ≠ C ∧ meaningOf C' = meaningOf C ∧ p C' ≠ 0) :
    0 < wordingInfo b p meaningOf C := by
  refine lt_of_le_of_ne (wordingInfo_nonneg hb p meaningOf hC) fun h0 ↦ ?_
  obtain ⟨C', hne, hmean, hC'⟩ := hsyn
  exact hne ((wordingInfo_eq_zero_iff hb p meaningOf hC).1 h0.symm C' hmean hC')

/-- Whenever another positive-probability clause `C' ≠ C` shares `meaningOf C`, semantic
information is strictly smaller than total clause information for `1 < b`. -/
theorem semanticInfo_lt_probInfo_of_synonym {b : ℝ} (hb : 1 < b) (p : PMF Clause)
    (meaningOf : Clause → Meaning) {C : Clause} (hC : p C ≠ 0)
    (hsyn : ∃ C', C' ≠ C ∧ meaningOf C' = meaningOf C ∧ p C' ≠ 0) :
    semanticInfo b p meaningOf C < probInfo b (p C) := by
  linarith [probInfo_eq_semanticInfo_add_wordingInfo hb p meaningOf hC,
    wordingInfo_pos_of_synonym hb p meaningOf hC hsyn]

/-- For `1 < b` and `p C ≠ 0`, semantic information vanishes if and only if every
positive-probability clause in `p` maps to the same meaning `meaningOf C`. -/
theorem semanticInfo_eq_zero_iff {b : ℝ} (hb : 1 < b) (p : PMF Clause)
    (meaningOf : Clause → Meaning) {C : Clause} (hC : p C ≠ 0) :
    semanticInfo b p meaningOf C = 0 ↔ ∀ C', p C' ≠ 0 → meaningOf C' = meaningOf C := by
  rw [semanticInfo_def, probInfo_eq_zero_iff hb (meaningPMF_apply_ne_zero_of_ne_zero meaningOf hC)
    ((meaningPMF p meaningOf).coe_le_one (meaningOf C)),
    (meaningPMF p meaningOf).apply_eq_one_iff (meaningOf C)]
  refine ⟨fun hsupp C' hC' ↦ ?_, fun hall ↦ ?_⟩
  · have hmem : meaningOf C' ∈ (meaningPMF p meaningOf).support :=
      ((meaningPMF p meaningOf).mem_support_iff (meaningOf C')).2
        (meaningPMF_apply_ne_zero_of_ne_zero meaningOf hC')
    rw [hsupp] at hmem
    exact Set.mem_singleton_iff.1 hmem
  · ext M
    rw [meaningPMF_def, PMF.support_map, Set.mem_image, Set.mem_singleton_iff]
    refine ⟨fun ⟨C', hC'supp, hCM⟩ ↦ hCM ▸ hall C' ((p.mem_support_iff C').1 hC'supp),
      fun hM ↦ ⟨C, (p.mem_support_iff C).2 hC, hM.symm⟩⟩

end ClauseInformationDecomposition

/-! ### 4. Cumulative semantic and wording information curves and Shannon grouping bridge -/

section CumulativeAndEntropyBridge

variable {Clause Meaning : Type*}

/-- Conditional semantic information $I_{M,i}$ at clause position `i : Fin L` in narrative `N`
under autoregressive clause kernels `stepPMF` and context-dependent meaning maps `meaningAt`. -/
def stepSemanticInfo {L : ℕ} (b : ℝ)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (meaningAt : ∀ i : Fin L, (Fin i.1 → Clause) → Clause → Meaning)
    (N : Fin L → Clause) (i : Fin L) : ℝ :=
  semanticInfo b (stepPMF i (prefixTuple N i)) (meaningAt i (prefixTuple N i)) (N i)

/-- Definitional unfolding of `stepSemanticInfo`. -/
lemma stepSemanticInfo_def {L : ℕ} (b : ℝ)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (meaningAt : ∀ i : Fin L, (Fin i.1 → Clause) → Clause → Meaning)
    (N : Fin L → Clause) (i : Fin L) :
    stepSemanticInfo b stepPMF meaningAt N i =
      semanticInfo b (stepPMF i (prefixTuple N i)) (meaningAt i (prefixTuple N i)) (N i) := rfl

/-- Conditional wording information $I_{W,i}$ at clause position `i : Fin L` in narrative `N`
under autoregressive clause kernels `stepPMF` and context-dependent meaning maps `meaningAt`. -/
def stepWordingInfo {L : ℕ} (b : ℝ)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (meaningAt : ∀ i : Fin L, (Fin i.1 → Clause) → Clause → Meaning)
    (N : Fin L → Clause) (i : Fin L) : ℝ :=
  wordingInfo b (stepPMF i (prefixTuple N i)) (meaningAt i (prefixTuple N i)) (N i)

/-- Definitional unfolding of `stepWordingInfo`. -/
lemma stepWordingInfo_def {L : ℕ} (b : ℝ)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (meaningAt : ∀ i : Fin L, (Fin i.1 → Clause) → Clause → Meaning)
    (N : Fin L → Clause) (i : Fin L) :
    stepWordingInfo b stepPMF meaningAt N i =
      wordingInfo b (stepPMF i (prefixTuple N i)) (meaningAt i (prefixTuple N i)) (N i) := rfl

private lemma stepSemanticInfo_eq_sub {L : ℕ} {b : ℝ} (hb : 1 < b)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (meaningAt : ∀ i : Fin L, (Fin i.1 → Clause) → Clause → Meaning)
    (N : Fin L → Clause) {i : Fin L} (hi : stepPMF i (prefixTuple N i) (N i) ≠ 0) :
    stepSemanticInfo b stepPMF meaningAt N i =
      clauseInfo b stepPMF N i - stepWordingInfo b stepPMF meaningAt N i := by
  rw [stepSemanticInfo_def, clauseInfo_def, stepWordingInfo_def]
  exact semanticInfo_eq_sub hb (stepPMF i (prefixTuple N i)) (meaningAt i (prefixTuple N i)) hi

private lemma stepSemanticInfo_nonneg {L : ℕ} {b : ℝ} (hb : 1 < b)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (meaningAt : ∀ i : Fin L, (Fin i.1 → Clause) → Clause → Meaning)
    (N : Fin L → Clause) {i : Fin L} (hi : stepPMF i (prefixTuple N i) (N i) ≠ 0) :
    0 ≤ stepSemanticInfo b stepPMF meaningAt N i :=
  semanticInfo_nonneg hb (stepPMF i (prefixTuple N i)) (meaningAt i (prefixTuple N i)) hi

private lemma stepWordingInfo_nonneg {L : ℕ} {b : ℝ} (hb : 1 < b)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (meaningAt : ∀ i : Fin L, (Fin i.1 → Clause) → Clause → Meaning)
    (N : Fin L → Clause) {i : Fin L} (hi : stepPMF i (prefixTuple N i) (N i) ≠ 0) :
    0 ≤ stepWordingInfo b stepPMF meaningAt N i :=
  wordingInfo_nonneg hb (stepPMF i (prefixTuple N i)) (meaningAt i (prefixTuple N i)) hi

/-- Cumulative semantic information $\sum_{i < k} I_{M,i}$ up to clause horizon `k : ℕ`. -/
def cumulativeSemanticInfo {L : ℕ} (b : ℝ)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (meaningAt : ∀ i : Fin L, (Fin i.1 → Clause) → Clause → Meaning)
    (N : Fin L → Clause) (k : ℕ) : ℝ :=
  ∑ i : Fin L, if i.1 < k then stepSemanticInfo b stepPMF meaningAt N i else 0

/-- Definitional unfolding of `cumulativeSemanticInfo`. -/
lemma cumulativeSemanticInfo_def {L : ℕ} (b : ℝ)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (meaningAt : ∀ i : Fin L, (Fin i.1 → Clause) → Clause → Meaning)
    (N : Fin L → Clause) (k : ℕ) :
    cumulativeSemanticInfo b stepPMF meaningAt N k =
      ∑ i : Fin L, if i.1 < k then stepSemanticInfo b stepPMF meaningAt N i else 0 := rfl

/-- Cumulative semantic information at `k = 0` vanishes. -/
@[simp] lemma cumulativeSemanticInfo_zero {L : ℕ} (b : ℝ)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (meaningAt : ∀ i : Fin L, (Fin i.1 → Clause) → Clause → Meaning)
    (N : Fin L → Clause) :
    cumulativeSemanticInfo b stepPMF meaningAt N 0 = 0 := by
  simp [cumulativeSemanticInfo_def]

/-- Cumulative wording information $\sum_{i < k} I_{W,i}$ up to clause horizon `k : ℕ`. -/
def cumulativeWordingInfo {L : ℕ} (b : ℝ)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (meaningAt : ∀ i : Fin L, (Fin i.1 → Clause) → Clause → Meaning)
    (N : Fin L → Clause) (k : ℕ) : ℝ :=
  ∑ i : Fin L, if i.1 < k then stepWordingInfo b stepPMF meaningAt N i else 0

/-- Definitional unfolding of `cumulativeWordingInfo`. -/
lemma cumulativeWordingInfo_def {L : ℕ} (b : ℝ)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (meaningAt : ∀ i : Fin L, (Fin i.1 → Clause) → Clause → Meaning)
    (N : Fin L → Clause) (k : ℕ) :
    cumulativeWordingInfo b stepPMF meaningAt N k =
      ∑ i : Fin L, if i.1 < k then stepWordingInfo b stepPMF meaningAt N i else 0 := rfl

/-- Cumulative wording information at `k = 0` vanishes. -/
@[simp] lemma cumulativeWordingInfo_zero {L : ℕ} (b : ℝ)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (meaningAt : ∀ i : Fin L, (Fin i.1 → Clause) → Clause → Meaning)
    (N : Fin L → Clause) :
    cumulativeWordingInfo b stepPMF meaningAt N 0 = 0 := by
  simp [cumulativeWordingInfo_def]

private lemma sum_ite_lt_succ {L : ℕ} (f : Fin L → ℝ) {k : ℕ} (hk : k < L) :
    (∑ i : Fin L, if i.1 < k + 1 then f i else 0) =
      (∑ i : Fin L, if i.1 < k then f i else 0) + f ⟨k, hk⟩ := by
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (⟨k, hk⟩ : Fin L)),
    ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (⟨k, hk⟩ : Fin L))]
  simp only [Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : i.1 ≠ k := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
  split_ifs <;> first | rfl | omega

/-- Recurrence step for cumulative semantic information at `k + 1` when `k < L`. -/
lemma cumulativeSemanticInfo_succ {L : ℕ} (b : ℝ)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (meaningAt : ∀ i : Fin L, (Fin i.1 → Clause) → Clause → Meaning)
    (N : Fin L → Clause) {k : ℕ} (hk : k < L) :
    cumulativeSemanticInfo b stepPMF meaningAt N (k + 1) =
      cumulativeSemanticInfo b stepPMF meaningAt N k +
        stepSemanticInfo b stepPMF meaningAt N ⟨k, hk⟩ :=
  sum_ite_lt_succ (stepSemanticInfo b stepPMF meaningAt N) hk

/-- Recurrence step for cumulative wording information at `k + 1` when `k < L`. -/
lemma cumulativeWordingInfo_succ {L : ℕ} (b : ℝ)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (meaningAt : ∀ i : Fin L, (Fin i.1 → Clause) → Clause → Meaning)
    (N : Fin L → Clause) {k : ℕ} (hk : k < L) :
    cumulativeWordingInfo b stepPMF meaningAt N (k + 1) =
      cumulativeWordingInfo b stepPMF meaningAt N k +
        stepWordingInfo b stepPMF meaningAt N ⟨k, hk⟩ :=
  sum_ite_lt_succ (stepWordingInfo b stepPMF meaningAt N) hk

/-- At `k = L`, cumulative semantic information equals the sum of all conditional semantic
clause informations. -/
@[simp] theorem cumulativeSemanticInfo_self {L : ℕ} (b : ℝ)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (meaningAt : ∀ i : Fin L, (Fin i.1 → Clause) → Clause → Meaning)
    (N : Fin L → Clause) :
    cumulativeSemanticInfo b stepPMF meaningAt N L =
      ∑ i : Fin L, stepSemanticInfo b stepPMF meaningAt N i := by
  rw [cumulativeSemanticInfo_def]
  exact Finset.sum_congr rfl fun i _ ↦ ite_eq_left i.2

/-- At `k = L`, cumulative wording information equals the sum of all conditional wording
clause informations. -/
@[simp] theorem cumulativeWordingInfo_self {L : ℕ} (b : ℝ)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (meaningAt : ∀ i : Fin L, (Fin i.1 → Clause) → Clause → Meaning)
    (N : Fin L → Clause) :
    cumulativeWordingInfo b stepPMF meaningAt N L =
      ∑ i : Fin L, stepWordingInfo b stepPMF meaningAt N i := by
  rw [cumulativeWordingInfo_def]
  exact Finset.sum_congr rfl fun i _ ↦ ite_eq_left i.2

/-- Cumulative semantic information equals total cumulative clause information minus cumulative
wording information for `1 < b` when every conditional step mass is nonzero. -/
theorem cumulativeSemanticInfo_eq_sub {L : ℕ} {b : ℝ} (hb : 1 < b)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (meaningAt : ∀ i : Fin L, (Fin i.1 → Clause) → Clause → Meaning)
    (N : Fin L → Clause) (hN : ∀ i : Fin L, stepPMF i (prefixTuple N i) (N i) ≠ 0) (k : ℕ) :
    cumulativeSemanticInfo b stepPMF meaningAt N k =
      cumulativeInfo b stepPMF N k - cumulativeWordingInfo b stepPMF meaningAt N k := by
  rw [cumulativeSemanticInfo_def, cumulativeInfo_def, cumulativeWordingInfo_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · exact stepSemanticInfo_eq_sub hb stepPMF meaningAt N (hN i)
  · ring

/-- Cumulative semantic information is nonnegative for `1 < b` when every conditional step mass
is nonzero. -/
theorem cumulativeSemanticInfo_nonneg {L : ℕ} {b : ℝ} (hb : 1 < b)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (meaningAt : ∀ i : Fin L, (Fin i.1 → Clause) → Clause → Meaning)
    (N : Fin L → Clause) (hN : ∀ i : Fin L, stepPMF i (prefixTuple N i) (N i) ≠ 0) (k : ℕ) :
    0 ≤ cumulativeSemanticInfo b stepPMF meaningAt N k := by
  rw [cumulativeSemanticInfo_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact stepSemanticInfo_nonneg hb stepPMF meaningAt N (hN i)
  · exact le_rfl

/-- Cumulative wording information is nonnegative for `1 < b` when every conditional step mass
is nonzero. -/
theorem cumulativeWordingInfo_nonneg {L : ℕ} {b : ℝ} (hb : 1 < b)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (meaningAt : ∀ i : Fin L, (Fin i.1 → Clause) → Clause → Meaning)
    (N : Fin L → Clause) (hN : ∀ i : Fin L, stepPMF i (prefixTuple N i) (N i) ≠ 0) (k : ℕ) :
    0 ≤ cumulativeWordingInfo b stepPMF meaningAt N k := by
  rw [cumulativeWordingInfo_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact stepWordingInfo_nonneg hb stepPMF meaningAt N (hN i)
  · exact le_rfl

/-- Cumulative semantic information never exceeds total cumulative information at any horizon
`k : ℕ` for `1 < b` when every conditional step mass is nonzero. -/
theorem cumulativeSemanticInfo_le_cumulativeInfo {L : ℕ} {b : ℝ} (hb : 1 < b)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (meaningAt : ∀ i : Fin L, (Fin i.1 → Clause) → Clause → Meaning)
    (N : Fin L → Clause) (hN : ∀ i : Fin L, stepPMF i (prefixTuple N i) (N i) ≠ 0) (k : ℕ) :
    cumulativeSemanticInfo b stepPMF meaningAt N k ≤ cumulativeInfo b stepPMF N k := by
  linarith [cumulativeSemanticInfo_eq_sub hb stepPMF meaningAt N hN k,
    cumulativeWordingInfo_nonneg hb stepPMF meaningAt N hN k]

/-- Monotonicity of `cumulativeSemanticInfo b stepPMF meaningAt N` in the clause horizon
`k : ℕ` for `1 < b` when every conditional clause mass is nonzero. -/
theorem cumulativeSemanticInfo_mono {L : ℕ} {b : ℝ} (hb : 1 < b)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (meaningAt : ∀ i : Fin L, (Fin i.1 → Clause) → Clause → Meaning)
    (N : Fin L → Clause) (hN : ∀ i : Fin L, stepPMF i (prefixTuple N i) (N i) ≠ 0) :
    Monotone (cumulativeSemanticInfo b stepPMF meaningAt N) := by
  intro k₁ k₂ hk
  rw [cumulativeSemanticInfo_def, cumulativeSemanticInfo_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h1.trans_le hk) h2
  · exact stepSemanticInfo_nonneg hb stepPMF meaningAt N (hN i)
  · exact le_rfl

/-- Expected clause information $\sum_C p(C) I(C)$ over a finite clause alphabet equals the real
Shannon entropy of `p` divided by $\log b$. -/
theorem expected_probInfo_eq_pmfShannonEntropyReal [Fintype Clause]
    (b : ℝ) (p : PMF Clause) :
    ∑ C : Clause, (p C).toReal * probInfo b (p C) =
      InformationTheory.pmfShannonEntropyReal p / Real.log b := by
  rw [InformationTheory.pmfShannonEntropyReal_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [probInfo_def, Real.logb, Real.negMulLog]
  ring

/-- Expected semantic information $\sum_C p(C) I_M(C)$ over finite clause and meaning alphabets
equals the real Shannon entropy of `meaningPMF p meaningOf` divided by $\log b$. -/
theorem expected_semanticInfo_eq_pmfShannonEntropyReal [Fintype Clause] [Fintype Meaning]
    (b : ℝ) (p : PMF Clause) (meaningOf : Clause → Meaning) :
    ∑ C : Clause, (p C).toReal * semanticInfo b p meaningOf C =
      InformationTheory.pmfShannonEntropyReal (meaningPMF p meaningOf) / Real.log b := by
  classical
  rw [← expected_probInfo_eq_pmfShannonEntropyReal b (meaningPMF p meaningOf),
    ← Finset.sum_fiberwise_of_maps_to (g := meaningOf) (fun C _ ↦ Finset.mem_univ (meaningOf C))]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hcongr : ∑ C ∈ Finset.univ.filter (fun C ↦ meaningOf C = M),
      (p C).toReal * semanticInfo b p meaningOf C =
      ∑ C ∈ Finset.univ.filter (fun C ↦ meaningOf C = M),
        (p C).toReal * probInfo b (meaningPMF p meaningOf M) := by
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    rw [semanticInfo_def, (Finset.mem_filter.1 hC).2]
  rw [hcongr, ← Finset.sum_mul, meaningPMF_toReal_eq_sum_filter]

/-- **Expected semantic data-processing inequality**: for `1 < b`, expected semantic information
never exceeds expected clause information. -/
theorem expected_semanticInfo_le_expected_probInfo [Fintype Clause] [Finite Meaning]
    {b : ℝ} (hb : 1 < b) (p : PMF Clause) (meaningOf : Clause → Meaning) :
    ∑ C : Clause, (p C).toReal * semanticInfo b p meaningOf C ≤
      ∑ C : Clause, (p C).toReal * probInfo b (p C) := by
  let _ : Fintype Meaning := Fintype.ofFinite Meaning
  rw [expected_semanticInfo_eq_pmfShannonEntropyReal, expected_probInfo_eq_pmfShannonEntropyReal,
    meaningPMF_def]
  exact div_le_div_of_nonneg_right (InformationTheory.pmfShannonEntropyReal_map_le p meaningOf)
    (Real.log_pos hb).le

/-- **Support-injectivity characterization of expected semantic information equality**: for `1 < b`,
expected semantic information equals expected clause information if and only if `meaningOf` is
injective on `p.support`. -/
theorem expected_semanticInfo_eq_expected_probInfo_iff [Fintype Clause] [Finite Meaning]
    {b : ℝ} (hb : 1 < b) (p : PMF Clause) (meaningOf : Clause → Meaning) :
    ∑ C : Clause, (p C).toReal * semanticInfo b p meaningOf C =
      ∑ C : Clause, (p C).toReal * probInfo b (p C) ↔
      Set.InjOn meaningOf p.support := by
  let _ : Fintype Meaning := Fintype.ofFinite Meaning
  rw [expected_semanticInfo_eq_pmfShannonEntropyReal, expected_probInfo_eq_pmfShannonEntropyReal,
    meaningPMF_def, div_left_inj₀ (Real.log_pos hb).ne']
  exact InformationTheory.pmfShannonEntropyReal_map_eq_iff p meaningOf

/-- **Shannon grouping identity for expected clause information**: expected clause information
decomposes into expected semantic information plus the meaning-weighted average of the fiber
conditional wording entropies. -/
theorem expected_probInfo_eq_expected_semanticInfo_add_wording
    [Fintype Clause] [Fintype Meaning] (b : ℝ) (p : PMF Clause)
    (meaningOf : Clause → Meaning) :
    ∑ C : Clause, (p C).toReal * probInfo b (p C) =
      (∑ C : Clause, (p C).toReal * semanticInfo b p meaningOf C) +
        ∑ M : Meaning, if hM : meaningPMF p meaningOf M ≠ 0 then
          (meaningPMF p meaningOf M).toReal *
            (InformationTheory.pmfShannonEntropyReal (wordingPMF p meaningOf M hM) /
              Real.log b)
        else 0 := by
  rw [expected_probInfo_eq_pmfShannonEntropyReal, expected_semanticInfo_eq_pmfShannonEntropyReal,
    InformationTheory.pmfShannonEntropyReal_grouping p meaningOf, add_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hM : meaningPMF p meaningOf M ≠ 0
  · have hM' : p.map meaningOf M ≠ 0 := hM
    rw [dite_eq_left hM, dite_eq_left hM', wordingPMF_def, mul_div_assoc]
    rfl
  · have hM' : ¬ (p.map meaningOf M ≠ 0) := hM
    rw [dite_eq_right hM, dite_eq_right hM', zero_div]

/-- Expected wording information $\sum_C p(C) I_W(C)$ equals the meaning-weighted average of
the fiber-conditioned wording entropies. -/
theorem expected_wordingInfo_eq_fiber_entropy [Fintype Clause] [Fintype Meaning]
    (b : ℝ) (p : PMF Clause) (meaningOf : Clause → Meaning) :
    ∑ C : Clause, (p C).toReal * wordingInfo b p meaningOf C =
      ∑ M : Meaning, if hM : meaningPMF p meaningOf M ≠ 0 then
        (meaningPMF p meaningOf M).toReal *
          (InformationTheory.pmfShannonEntropyReal (wordingPMF p meaningOf M hM) /
            Real.log b)
      else 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := meaningOf) (fun C _ ↦ Finset.mem_univ (meaningOf C))]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  split_ifs with hM
  · rw [← expected_probInfo_eq_pmfShannonEntropyReal b (wordingPMF p meaningOf M hM),
      Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    by_cases hCM : meaningOf C = M
    · simp only [hCM, ↓reduceIte, wordingInfo_def, wordingProb_apply_of_ne_zero _ _ _ _ hM]
      have hp_eq : p C = meaningPMF p meaningOf M * wordingPMF p meaningOf M hM C := by
        rw [wordingPMF_apply, Set.indicator_of_mem (by simp [hCM]), mul_comm (p C),
          ← mul_assoc, ENNReal.mul_inv_cancel hM ((meaningPMF p meaningOf).apply_ne_top M),
          one_mul]
      rw [hp_eq, ENNReal.toReal_mul, mul_assoc]
    · have hw0 : wordingPMF p meaningOf M hM C = 0 := by
        rw [wordingPMF_apply, Set.indicator_of_notMem (by simp [hCM]), zero_mul]
      simp [hCM, hw0]
  · refine Finset.sum_eq_zero fun C hC ↦ ?_
    have hCM : meaningOf C = M := (Finset.mem_filter.1 hC).2
    have hp0 : p C = 0 := by
      by_contra hne
      exact hM (hCM ▸ meaningPMF_apply_ne_zero_of_ne_zero meaningOf hne)
    simp [hp0]

/-- Expected clause information equals expected semantic information plus expected wording
information. -/
theorem expected_probInfo_eq_expected_semanticInfo_add_wordingInfo
    [Fintype Clause] [Finite Meaning] (b : ℝ) (p : PMF Clause)
    (meaningOf : Clause → Meaning) :
    ∑ C : Clause, (p C).toReal * probInfo b (p C) =
      (∑ C : Clause, (p C).toReal * semanticInfo b p meaningOf C) +
        ∑ C : Clause, (p C).toReal * wordingInfo b p meaningOf C := by
  let _ : Fintype Meaning := Fintype.ofFinite Meaning
  rw [expected_probInfo_eq_expected_semanticInfo_add_wording b p meaningOf,
    expected_wordingInfo_eq_fiber_entropy b p meaningOf]

end CumulativeAndEntropyBridge

/-! ### 5. Non-degenerate intended-domain witness -/

section Witness

private def witnessClauseWeights : Fin 3 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 4
  | 2 => 1 / 4

private lemma witnessClauseWeights_nonneg (c : Fin 3) : 0 ≤ witnessClauseWeights c := by
  fin_cases c <;> norm_num [witnessClauseWeights]

private def witnessClausePMF : PMF (Fin 3) :=
  PMF.ofFintype (fun c ↦ ENNReal.ofReal (witnessClauseWeights c)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ witnessClauseWeights_nonneg c,
      Fin.sum_univ_three]
    norm_num [witnessClauseWeights])

private def witnessMeaningOf : Fin 3 → Fin 2
  | 0 => 0
  | 1 => 0
  | 2 => 1

/-- Explicit non-degenerate 3-clause, 2-meaning witness where distinct phrasings `0` and `1`
share meaning `0` (with probabilities `1 / 2` and `1 / 4`) and phrasing `2` carries meaning `1`
(with probability `1 / 4`), yielding strictly positive semantic and wording informations both
strictly below total clause information. -/
theorem exists_nondegenerate_semantic_decomposition :
    ∃ (p : PMF (Fin 3)) (meaningOf : Fin 3 → Fin 2),
      (p 0).toReal = 1 / 2 ∧ (p 1).toReal = 1 / 4 ∧ (p 2).toReal = 1 / 4 ∧
      meaningOf 0 = 0 ∧ meaningOf 1 = 0 ∧ meaningOf 2 = 1 ∧
      0 < semanticInfo 2 p meaningOf 0 ∧
      semanticInfo 2 p meaningOf 0 < probInfo 2 (p 0) ∧
      0 < wordingInfo 2 p meaningOf 0 ∧
      wordingInfo 2 p meaningOf 0 < probInfo 2 (p 0) ∧
      probInfo 2 (p 0) = semanticInfo 2 p meaningOf 0 + wordingInfo 2 p meaningOf 0 := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hp0_real : (witnessClausePMF 0).toReal = 1 / 2 := by
    simp [witnessClausePMF, witnessClauseWeights]
  have hp1_real : (witnessClausePMF 1).toReal = 1 / 4 := by
    simp [witnessClausePMF, witnessClauseWeights]
  have hp2_real : (witnessClausePMF 2).toReal = 1 / 4 := by
    simp [witnessClausePMF, witnessClauseWeights]
  have hp0 : witnessClausePMF 0 ≠ 0 := fun h ↦ by simp [h] at hp0_real
  have hp1 : witnessClausePMF 1 ≠ 0 := fun h ↦ by simp [h] at hp1_real
  have hp2 : witnessClausePMF 2 ≠ 0 := fun h ↦ by simp [h] at hp2_real
  have hsem_nn : 0 ≤ semanticInfo 2 witnessClausePMF witnessMeaningOf 0 :=
    semanticInfo_nonneg hb witnessClausePMF witnessMeaningOf hp0
  have hsem_pos : 0 < semanticInfo 2 witnessClausePMF witnessMeaningOf 0 := by
    refine lt_of_le_of_ne hsem_nn fun h0 ↦ ?_
    have hall := (semanticInfo_eq_zero_iff hb witnessClausePMF witnessMeaningOf hp0).1 h0.symm
    have heq : witnessMeaningOf 2 = witnessMeaningOf 0 := hall 2 hp2
    simp [witnessMeaningOf] at heq
  have hsyn : ∃ C' : Fin 3, C' ≠ 0 ∧ witnessMeaningOf C' = witnessMeaningOf 0 ∧
      witnessClausePMF C' ≠ 0 :=
    ⟨1, by decide, rfl, hp1⟩
  have hword_pos : 0 < wordingInfo 2 witnessClausePMF witnessMeaningOf 0 :=
    wordingInfo_pos_of_synonym hb witnessClausePMF witnessMeaningOf hp0 hsyn
  have hsem_lt : semanticInfo 2 witnessClausePMF witnessMeaningOf 0 <
      probInfo 2 (witnessClausePMF 0) :=
    semanticInfo_lt_probInfo_of_synonym hb witnessClausePMF witnessMeaningOf hp0 hsyn
  have hdecomp : probInfo 2 (witnessClausePMF 0) =
      semanticInfo 2 witnessClausePMF witnessMeaningOf 0 +
        wordingInfo 2 witnessClausePMF witnessMeaningOf 0 :=
    probInfo_eq_semanticInfo_add_wordingInfo hb witnessClausePMF witnessMeaningOf hp0
  have hword_lt : wordingInfo 2 witnessClausePMF witnessMeaningOf 0 <
      probInfo 2 (witnessClausePMF 0) := by
    linarith
  exact ⟨witnessClausePMF, witnessMeaningOf, hp0_real, hp1_real, hp2_real, rfl, rfl, rfl,
    hsem_pos, hsem_lt, hword_pos, hword_lt, hdecomp⟩

end Witness

end Papers.arxiv_2411_12728

end
