module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Edward D. Weinberger,
"Towards a Theory of Pragmatic Information", arXiv:2403.12324 (v8),
https://arxiv.org/abs/2403.12324. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2403_12324/README.md.
-/

public import Papers.arxiv_2403_12324.SingleMessage
public import PaperLib.InformationTheory.Entropy.DiscreteBits
public import PaperLib.InformationTheory.RateDistortion.InformationBottleneck.SideInformation
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Disinformation Partition, "Free Information," and Efficient Markets

Formalization of Sections 4–7 of Edward D. Weinberger, *Towards a Theory of Pragmatic Information*
(`arXiv:2403.12324v8`) using standard Lean axioms:

- **Section 4**: `subEnsemblePragmaticInfo`, `MessageUtilityPartition`,
  `MessageUtilityPartition.ofValue`, `MessageUtilityPartition.pragmaticNoise`, line-546 union
  discrepancy witnesses, three-way and noise/useful partition additivity, upper bounds, and
  `Fin 3` witnesses.
- **Section 5**: `marginalPosterior`, `ensembleMutualInfo`, `messageShannonEntropy`,
  `condMessageEntropy`, decomposition $\Phi_\Delta = \mathcal{I} + D_\Delta(\mathbf{p} \Vert
  \mathbf{q}) = \mathcal{H} - H(\mathcal{M} \mid \Omega) + D_\Delta(\mathbf{p} \Vert \mathbf{q})$,
  `Bool` unit-equivalence witness, and `ensembleJointPMF` bridges to `entropyRVBits`,
  `condEntropyRVBits`, `mutualInfoRVBase2`, and `klDiv`.
- **Sections 6–7**: `IsParticipantMarketEfficient`, Fama `mono`, `Bool` heterogeneity witness,
  and length-invariant zero-computation limit.

## Main declarations

- Section 4: `subEnsemblePragmaticInfo`, `MessageUtilityPartition`,
  `MessageUtilityPartition.ofValue`, `MessageUtilityPartition.pragmaticNoise`,
  `subEnsemblePragmaticInfo_pragmaticNoise_eq_add`,
  `ensemblePragmaticInfo_eq_add_of_partition`, `ensemblePragmaticInfo_eq_pragmaticNoise_add_useful`,
  `subEnsemblePragmaticInfo_useful_eq_zero_of_ensemblePragmaticInfo_eq_zero`,
  `exists_fin3_messageUtilityPartition_pos_disinformative_and_useful`,
  `exists_fin3_ofValue_partition_and_pragmaticNoise`,
  `irrelevant_union_useful_ne_pragmaticNoise`,
  `exists_fin3_ofValue_irrelevant_union_useful_ne_pragmaticNoise`.
- Section 5: `marginalPosterior`, `ensembleMutualInfo`, `messageShannonEntropy`,
  `condMessageEntropy`,
  `ensemblePragmaticInfo_eq_ensembleMutualInfo_add_pragmaticInfo_marginal`,
  `ensemblePragmaticInfo_eq_messageShannonEntropy_sub_cond_add_pragmaticInfo_marginal`,
  `ensembleMutualInfo_le_ensemblePragmaticInfo`,
  `ensemblePragmaticInfo_eq_ensembleMutualInfo_iff`,
  `ensemblePragmaticInfo_unitDist_equiv_eq_messageShannonEntropy`,
  `exists_bool_unitDist_equiv_eq_messageShannonEntropy`,
  `ensembleJointPMF`,
  `ensemblePragmaticInfo_pmf_eq_mutualInfo_add_klDiv`.
- Sections 6–7: `IsParticipantMarketEfficient`, `IsParticipantMarketEfficient.mono`,
  `isParticipantMarketEfficient_of_forall_eq_prior`,
  `ensemblePragmaticInfo_eq_zero_of_forall_eq_prior_regardless_of_len`,
  `exists_fin3_weak_efficient_not_strong`,
  `exists_bool_market_efficient_for_one_participant_and_not_another`.

## Source correspondence

In `082526_first_prag_info_paper.tex`:
- Section 4, Disinformation, Value-Function Partition, and Pragmatic Noise (lines 497–576;
  `Pragmatic noise` definition, lines 531–533; value-function partition, lines 539–545; union
  discrepancy, line 546; three-way partition additivity & bounds, lines 555–576):
  `subEnsemblePragmaticInfo`, `MessageUtilityPartition`, `MessageUtilityPartition.ofValue`,
  `MessageUtilityPartition.pragmaticNoise`, through
  `exists_fin3_ofValue_irrelevant_union_useful_ne_pragmaticNoise`.
- Section 5, Free Information / Mutual Information (`\label{thm:PragInfoDecomp}`, Theorem and
  Corollary, lines 578–632, specifically lines 592–623): `marginalPosterior` through
  `exists_bool_unitDist_equiv_eq_messageShannonEntropy`, plus `ensembleJointPMF` and the `PMF` /
  `PaperLib` bridges through
  `ensemblePragmaticInfo_pmf_eq_ensembleMutualInfo_add_pragmaticInfo_marginal`.
- Section 6, Hypothesis and Efficient Market Reformulation (lines 634–654; Hypothesis and Fama
  discussion, lines 642–653): `IsParticipantMarketEfficient` through
  `exists_bool_market_efficient_for_one_participant_and_not_another`.
- Section 7, Computational Capacity / Zero-Computation Consequence (lines 655–678, specifically
  lines 658–660): `ensemblePragmaticInfo_eq_zero_of_forall_eq_prior`,
  `isParticipantMarketEfficient_of_forall_eq_prior`,
  `ensemblePragmaticInfo_eq_zero_of_forall_eq_prior_regardless_of_len`.

## Formalization notes

- **Section 4 (`082526_first_prag_info_paper.tex:546`)**: After defining *pragmatic noise* as
  "the set of pragmatically irrelevant or disinformative messages with respect to a given $\Delta$"
  (lines 531–533, $\mathcal{N}_\Delta = \mathcal{I}_\Delta \cup \mathcal{D}_\Delta$, formalized as
  `MessageUtilityPartition.pragmaticNoise`), line 546 (spanning lines 545–546) contains a typo
  writing $\mathcal{N}_\Delta = \mathcal{I}_\Delta \cup \mathcal{U}_\Delta$ instead of
  $\mathcal{I}_\Delta \cup \mathcal{D}_\Delta$. Whenever $\mathcal{D}_\Delta$ or
  $\mathcal{U}_\Delta$ is nonempty, $\mathcal{I}_\Delta \cup \mathcal{U}_\Delta \ne
  \mathcal{N}_\Delta$ (`irrelevant_union_useful_ne_pragmaticNoise`), and on `Fin 3` the two sets
  also carry distinct sub-ensemble pragmatic information
  (`exists_fin3_ofValue_irrelevant_union_useful_ne_pragmaticNoise`).
- None in Sections 5–7.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory PaperLib.InformationTheory MeasureTheory

namespace Papers.arxiv_2403_12324

/-! ### Section 5: Free information, mutual information, and canonical `PMF` bridges -/

section FreeInformationAndMutualInfo

variable {M Ω : Type*}

/-- Marginal outcome distribution $\mathbf{p}$ on $\Omega$ averaged over $\mathcal{M}$:
$p_i = \sum_{m \in \mathcal{M}} \varphi_m p_{i|m}$. -/
def marginalPosterior [Fintype M] (φ : M → ℝ) (p : M → Ω → ℝ) (i : Ω) : ℝ :=
  ∑ m : M, φ m * p m i

/-- Definitional unfolding of `marginalPosterior`. -/
lemma marginalPosterior_def [Fintype M] (φ : M → ℝ) (p : M → Ω → ℝ) :
    marginalPosterior φ p = fun i ↦ ∑ m : M, φ m * p m i := by rfl

/-- Pointwise evaluation of `marginalPosterior`. -/
@[simp, grind =] lemma marginalPosterior_apply [Fintype M] (φ : M → ℝ) (p : M → Ω → ℝ)
    (i : Ω) : marginalPosterior φ p i = ∑ m : M, φ m * p m i := by rfl

/-- Pointwise nonnegativity of `marginalPosterior φ p`. -/
lemma marginalPosterior_nonneg [Fintype M] {φ : M → ℝ} {p : M → Ω → ℝ}
    (hφ : ∀ m, 0 ≤ φ m) (hp : ∀ m i, 0 ≤ p m i) (i : Ω) : 0 ≤ marginalPosterior φ p i :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (hφ m) (hp m i)

/-- Normalization of `marginalPosterior φ p` when `φ` and each `p m` sum to `1`. -/
lemma sum_marginalPosterior [Fintype M] [Fintype Ω] {φ : M → ℝ} {p : M → Ω → ℝ}
    (hφSum : ∑ m : M, φ m = 1) (hpSum : ∀ m, ∑ i : Ω, p m i = 1) :
    ∑ i : Ω, marginalPosterior φ p i = 1 := by
  simp only [marginalPosterior_apply]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hpSum, mul_one, hφSum]

/-- Base-2 mutual information $\mathcal{I}(\mathcal{M}; \Omega) =
\sum_{i \in \Omega} \sum_{m \in \mathcal{M}} \varphi_m p_{i|m} \log_2(p_{i|m} / p_i)$. -/
def ensembleMutualInfo [Fintype M] [Fintype Ω] (φ : M → ℝ) (p : M → Ω → ℝ) : ℝ :=
  ∑ i : Ω, ∑ m : M, φ m * p m i * Real.logb 2 (p m i / marginalPosterior φ p i)

/-- Definitional unfolding of `ensembleMutualInfo`. -/
lemma ensembleMutualInfo_def [Fintype M] [Fintype Ω] (φ : M → ℝ) (p : M → Ω → ℝ) :
    ensembleMutualInfo φ p =
      ∑ i : Ω, ∑ m : M, φ m * p m i * Real.logb 2 (p m i / marginalPosterior φ p i) := by rfl

/-- Direct non-negativity of `ensembleMutualInfo φ p` via Gibbs' inequality for normalized
nonnegative weights `φ` and nonnegative posteriors `p`. -/
theorem ensembleMutualInfo_nonneg [Fintype M] [Fintype Ω] {φ : M → ℝ} {p : M → Ω → ℝ}
    (hφ : ∀ m, 0 ≤ φ m) (hφSum : ∑ m, φ m = 1) (hp : ∀ m i, 0 ≤ p m i) :
    0 ≤ ensembleMutualInfo φ p := by
  classical
  rw [ensembleMutualInfo_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rcases (marginalPosterior_nonneg hφ hp i).eq_or_lt with hm0 | hm_pos
  · have hz : ∀ m : M, φ m * p m i = 0 := fun m ↦ (Finset.sum_eq_zero_iff_of_nonneg fun m' _ ↦
      mul_nonneg (hφ m') (hp m' i)).mp hm0.symm m (Finset.mem_univ m)
    exact (Finset.sum_eq_zero fun m _ ↦ by rw [hz m, zero_mul]).ge
  · let s : Finset M := Finset.univ.filter fun m ↦ 0 < φ m
    have hsub : s ⊆ Finset.univ := Finset.filter_subset _ _
    have hout : ∀ m ∈ Finset.univ, m ∉ s → φ m = 0 := fun m _ hms ↦ le_antisymm
      (not_lt.mp fun hlt ↦ hms (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hlt⟩)) (hφ m)
    have hφs : ∑ m ∈ s, φ m = 1 := (Finset.sum_subset hsub hout).trans hφSum
    have hs : s.Nonempty := Finset.nonempty_of_ne_empty fun he ↦ by simp [he] at hφs
    have hgibbs := sum_mul_log_div_le hs (fun m _ ↦ mul_nonneg (hφ m) (hp m i))
      (fun m hm ↦ mul_pos (Finset.mem_filter.mp hm).2 hm_pos)
    have ha : ∑ m ∈ s, φ m * p m i = marginalPosterior φ p i :=
      Finset.sum_subset hsub fun m hm hms ↦ by rw [hout m hm hms, zero_mul]
    have hb : ∑ m ∈ s, φ m * marginalPosterior φ p i = marginalPosterior φ p i := by
      rw [← Finset.sum_mul, hφs, one_mul]
    rw [ha, hb, div_self hm_pos.ne', Real.log_one, mul_zero] at hgibbs
    have hsum : (∑ m : M, φ m * p m i * Real.logb 2 (p m i / marginalPosterior φ p i)) =
        (∑ m ∈ s, φ m * p m i *
          Real.log (φ m * p m i / (φ m * marginalPosterior φ p i))) / Real.log 2 := by
      rw [Finset.sum_div]
      refine (Finset.sum_subset hsub fun m hm hms ↦ by simp [hout m hm hms]).symm.trans
        (Finset.sum_congr rfl fun m hm ↦ ?_)
      rw [mul_div_mul_left _ _ (Finset.mem_filter.mp hm).2.ne', Real.logb, mul_div_assoc]
    exact hsum ▸ div_nonneg hgibbs (Real.log_pos one_lt_two).le

/-- Base-2 Shannon entropy $\mathcal{H}(\mathcal{M}) =
-\sum_{m \in \mathcal{M}} \varphi_m \log_2 \varphi_m$. -/
def messageShannonEntropy [Fintype M] (φ : M → ℝ) : ℝ := -∑ m : M, φ m * Real.logb 2 (φ m)

/-- Definitional unfolding of `messageShannonEntropy`. -/
lemma messageShannonEntropy_def [Fintype M] (φ : M → ℝ) :
    messageShannonEntropy φ = -∑ m : M, φ m * Real.logb 2 (φ m) := by rfl

/-- Base-2 Shannon entropy $\mathcal{H}(\mathcal{M})$ is nonnegative. -/
theorem messageShannonEntropy_nonneg [Fintype M] {φ : M → ℝ}
    (hφ : ∀ m, 0 ≤ φ m) (hφSum : ∑ m, φ m = 1) : 0 ≤ messageShannonEntropy φ := by
  rw [messageShannonEntropy_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  rcases (hφ m).eq_or_lt with h0 | hpos; · simp [← h0]
  have hle1 : φ m ≤ 1 :=
    (Finset.single_le_sum (fun m' _ ↦ hφ m') (Finset.mem_univ m)).trans_eq hφSum
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hpos.le (div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos hpos.le hle1) (Real.log_pos one_lt_two).le))

/-- Base-2 conditional entropy $H(\mathcal{M} \mid \Omega) = -\sum_{i \in \Omega} \sum_{m \in
\mathcal{M}} \varphi_m p_{i|m} \log_2(\varphi_m p_{i|m} / p_i)$. -/
def condMessageEntropy [Fintype M] [Fintype Ω] (φ : M → ℝ) (p : M → Ω → ℝ) : ℝ :=
  -∑ i : Ω, ∑ m : M, φ m * p m i * Real.logb 2 (φ m * p m i / marginalPosterior φ p i)

/-- Definitional unfolding of `condMessageEntropy`. -/
lemma condMessageEntropy_def [Fintype M] [Fintype Ω] (φ : M → ℝ) (p : M → Ω → ℝ) :
    condMessageEntropy φ p = -∑ i : Ω, ∑ m : M,
      φ m * p m i * Real.logb 2 (φ m * p m i / marginalPosterior φ p i) := by rfl

/-- Base-2 conditional message entropy $H(\mathcal{M} \mid \Omega)$ is nonnegative. -/
theorem condMessageEntropy_nonneg [Fintype M] [Fintype Ω] {φ : M → ℝ} {p : M → Ω → ℝ}
    (hφ : ∀ m, 0 ≤ φ m) (hp : ∀ m i, 0 ≤ p m i) : 0 ≤ condMessageEntropy φ p := by
  rw [condMessageEntropy_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  rcases (mul_nonneg (hφ m) (hp m i)).eq_or_lt with h0 | hpos; · simp [← h0]
  have hle : φ m * p m i ≤ marginalPosterior φ p i :=
    Finset.single_le_sum (fun m' _ ↦ mul_nonneg (hφ m') (hp m' i)) (Finset.mem_univ m)
  have hm_pos : 0 < marginalPosterior φ p i := hpos.trans_le hle
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hpos.le
    (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (div_pos hpos hm_pos).le
      ((div_le_one hm_pos).mpr hle)) (Real.log_pos one_lt_two).le))

/-- **Mutual information as entropy difference**:
$\mathcal{I}(\mathcal{M}; \Omega) = \mathcal{H}(\mathcal{M}) - H(\mathcal{M} \mid \Omega)$. -/
theorem ensembleMutualInfo_eq_messageShannonEntropy_sub_condMessageEntropy
    [Fintype M] [Fintype Ω] {φ : M → ℝ} {p : M → Ω → ℝ}
    (hφ : ∀ m, 0 ≤ φ m) (hp : ∀ m i, 0 ≤ p m i) (hpSum : ∀ m, ∑ i, p m i = 1) :
    ensembleMutualInfo φ p = messageShannonEntropy φ - condMessageEntropy φ p := by
  rw [ensembleMutualInfo_def, messageShannonEntropy_def, condMessageEntropy_def, sub_neg_eq_add]
  have hmsg : -∑ m : M, φ m * Real.logb 2 (φ m) =
      ∑ i : Ω, ∑ m : M, -(φ m * p m i * Real.logb 2 (φ m)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by
      rw [Finset.sum_neg_distrib]; refine congrArg Neg.neg ?_
      simp_rw [mul_right_comm (φ m) (p m _) _, ← Finset.mul_sum, hpSum m, mul_one]
  rw [hmsg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rcases (hφ m).eq_or_lt with hφ0 | hφ_pos; · simp [← hφ0]
  rcases (hp m i).eq_or_lt with hp0 | hp_pos; · simp [← hp0]
  have hm_pos : 0 < marginalPosterior φ p i := (mul_pos hφ_pos hp_pos).trans_le
    (Finset.single_le_sum (fun m' _ ↦ mul_nonneg (hφ m') (hp m' i)) (Finset.mem_univ m))
  rw [mul_div_assoc, Real.logb, Real.logb, Real.logb,
    Real.log_mul hφ_pos.ne' (div_pos hp_pos hm_pos).ne']; ring

/-- **Free Information Decomposition via Mutual Information**: $\Phi_\Delta(\mathcal{M}; \Omega) =
\mathcal{I}(\mathcal{M}; \Omega) + D_\Delta(\mathbf{p} \Vert \mathbf{q})$. -/
theorem ensemblePragmaticInfo_eq_ensembleMutualInfo_add_pragmaticInfo_marginal
    [Fintype M] [Fintype Ω] {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    (hφ : ∀ m, 0 ≤ φ m) (hp : ∀ m i, 0 ≤ p m i) (hq : ∀ i, 0 < q i) :
    ensemblePragmaticInfo φ p q =
      ensembleMutualInfo φ p + pragmaticInfo (marginalPosterior φ p) q := by
  rw [ensemblePragmaticInfo_eq_double_sum, ensembleMutualInfo_def, pragmaticInfo_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [marginalPosterior_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [← marginalPosterior_apply]
  rcases (hφ m).eq_or_lt with hφ0 | hφ_pos; · simp [← hφ0]
  rcases (hp m i).eq_or_lt with hp0 | hp_pos; · simp [← hp0]
  have hm_pos : 0 < marginalPosterior φ p i := (mul_pos hφ_pos hp_pos).trans_le
    (Finset.single_le_sum (fun m' _ ↦ mul_nonneg (hφ m') (hp m' i)) (Finset.mem_univ m))
  rw [show p m i / q i = (p m i / marginalPosterior φ p i) * (marginalPosterior φ p i / q i)
      by rw [div_mul_div_cancel₀ hm_pos.ne'],
    Real.logb, Real.logb, Real.logb,
    Real.log_mul (div_pos hp_pos hm_pos).ne' (div_pos hm_pos (hq i)).ne']; ring

/-- **Free Information Decomposition via Message Entropy**: $\Phi_\Delta(\mathcal{M}; \Omega) =
\mathcal{H}(\mathcal{M}) - H(\mathcal{M} \mid \Omega) + D_\Delta(\mathbf{p} \Vert \mathbf{q})$. -/
theorem ensemblePragmaticInfo_eq_messageShannonEntropy_sub_cond_add_pragmaticInfo_marginal
    [Fintype M] [Fintype Ω] {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    (hφ : ∀ m, 0 ≤ φ m) (hp : ∀ m i, 0 ≤ p m i) (hq : ∀ i, 0 < q i)
    (hpSum : ∀ m, ∑ i, p m i = 1) :
    ensemblePragmaticInfo φ p q =
      messageShannonEntropy φ - condMessageEntropy φ p +
        pragmaticInfo (marginalPosterior φ p) q := by
  rw [ensemblePragmaticInfo_eq_ensembleMutualInfo_add_pragmaticInfo_marginal hφ hp hq,
    ensembleMutualInfo_eq_messageShannonEntropy_sub_condMessageEntropy hφ hp hpSum]

/-- **Mutual Information Lower Bound**:
$\mathcal{I}(\mathcal{M}; \Omega) \le \Phi_\Delta(\mathcal{M}; \Omega)$. -/
theorem ensembleMutualInfo_le_ensemblePragmaticInfo
    [Fintype M] [Fintype Ω] {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    (hφ : ∀ m, 0 ≤ φ m) (hφSum : ∑ m, φ m = 1) (hp : ∀ m i, 0 ≤ p m i) (hq : ∀ i, 0 < q i)
    (hpSum : ∀ m, ∑ i, p m i = 1) (hqSum : ∑ i, q i = 1) :
    ensembleMutualInfo φ p ≤ ensemblePragmaticInfo φ p q := by
  rw [ensemblePragmaticInfo_eq_ensembleMutualInfo_add_pragmaticInfo_marginal hφ hp hq]
  linarith [pragmaticInfo_nonneg (marginalPosterior_nonneg hφ hp) hq
    (sum_marginalPosterior hφSum hpSum) hqSum]

/-- **Equality Criterion**: $\Phi_\Delta(\mathcal{M}; \Omega) = \mathcal{I}(\mathcal{M}; \Omega)$
iff $\mathbf{p} = \mathbf{q}$. -/
theorem ensemblePragmaticInfo_eq_ensembleMutualInfo_iff
    [Fintype M] [Fintype Ω] {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    (hφ : ∀ m, 0 ≤ φ m) (hφSum : ∑ m, φ m = 1) (hp : ∀ m i, 0 ≤ p m i) (hq : ∀ i, 0 < q i)
    (hpSum : ∀ m, ∑ i, p m i = 1) (hqSum : ∑ i, q i = 1) :
    ensemblePragmaticInfo φ p q = ensembleMutualInfo φ p ↔ marginalPosterior φ p = q := by
  rw [ensemblePragmaticInfo_eq_ensembleMutualInfo_add_pragmaticInfo_marginal hφ hp hq,
    add_eq_left, pragmaticInfo_eq_zero_iff (marginalPosterior_nonneg hφ hp) hq
      (sum_marginalPosterior hφSum hpSum) hqSum]

/-- **Unbiased Marginal Free-Information Formula**: when $\mathbf{p} = \mathbf{q}$,
$\Phi_\Delta(\mathcal{M}; \Omega) = \mathcal{H}(\mathcal{M}) - H(\mathcal{M} \mid \Omega)$. -/
theorem ensemblePragmaticInfo_eq_messageShannonEntropy_sub_of_marginal_eq
    [Fintype M] [Fintype Ω] {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    (hφ : ∀ m, 0 ≤ φ m) (hp : ∀ m i, 0 ≤ p m i) (hq : ∀ i, 0 < q i)
    (hpSum : ∀ m, ∑ i, p m i = 1) (hmarg : marginalPosterior φ p = q) :
    ensemblePragmaticInfo φ p q = messageShannonEntropy φ - condMessageEntropy φ p := by
  rw [ensemblePragmaticInfo_eq_messageShannonEntropy_sub_cond_add_pragmaticInfo_marginal hφ hp hq
    hpSum, hmarg, pragmaticInfo_self, add_zero]

/-- Marginal outcome probability under $e : \mathcal{M} \simeq \Omega$ with point-mass posteriors
$p_{i|m} = \delta_{i, e(m)}$. -/
lemma marginalPosterior_unitDist_equiv [Fintype M] [DecidableEq Ω]
    (φ : M → ℝ) (e : M ≃ Ω) (i : Ω) :
    marginalPosterior φ (fun m ↦ unitDist (e m)) i = φ (e.symm i) := by
  rw [marginalPosterior_apply, Finset.sum_eq_single (e.symm i)]
  · simp [unitDist_apply]
  · intro m _ hm
    simp [unitDist_apply, show i ≠ e m from fun h ↦ hm (by rw [h, Equiv.symm_apply_apply])]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- **Vanishing Conditional Message Entropy for a Bijective Correspondence**:
$H(\mathcal{M} \mid \Omega) = 0$ when $p_{i|m} = \delta_{i, e(m)}$. -/
theorem condMessageEntropy_unitDist_equiv_eq_zero
    [Fintype M] [Fintype Ω] [DecidableEq Ω] (φ : M → ℝ) (e : M ≃ Ω) :
    condMessageEntropy φ (fun m ↦ unitDist (e m)) = 0 := by
  rw [condMessageEntropy_def, neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
  rw [marginalPosterior_unitDist_equiv, unitDist_apply]
  split_ifs with h
  · subst h; rw [Equiv.symm_apply_apply, mul_one]; by_cases hφ0 : φ m = 0 <;> simp [hφ0]
  · simp

/-- **Full Message Entropy Capture under a Bijective Correspondence**: when
$p_{i|m} = \delta_{i, e(m)}$ and $\mathbf{p} = \mathbf{q}$,
$\Phi_\Delta(\mathcal{M}; \Omega) = \mathcal{H}(\mathcal{M})$. -/
theorem ensemblePragmaticInfo_unitDist_equiv_eq_messageShannonEntropy
    [Fintype M] [Fintype Ω] [DecidableEq Ω] {φ : M → ℝ} {q : Ω → ℝ} (e : M ≃ Ω)
    (hφ : ∀ m, 0 ≤ φ m) (hq : ∀ i, 0 < q i)
    (hmarg : marginalPosterior φ (fun m ↦ unitDist (e m)) = q) :
    ensemblePragmaticInfo φ (fun m ↦ unitDist (e m)) q = messageShannonEntropy φ := by
  rw [ensemblePragmaticInfo_eq_messageShannonEntropy_sub_of_marginal_eq hφ
    (fun m i ↦ unitDist_nonneg (e m) i) hq (fun m ↦ sum_unitDist (e m)) hmarg,
    condMessageEntropy_unitDist_equiv_eq_zero, sub_zero]

/-- **Non-vacuity witness on `Bool` for full message-entropy capture under a bijection**:
uniform `φ, q` on `Bool` with `e = Equiv.refl Bool` satisfy `hmarg` and achieve strictly positive
ensemble pragmatic information equal to `messageShannonEntropy φ`. -/
theorem exists_bool_unitDist_equiv_eq_messageShannonEntropy :
    ∃ (φ q : Bool → ℝ) (e : Bool ≃ Bool),
      (∀ m, 0 < φ m) ∧ ∑ m, φ m = 1 ∧ (∀ i, 0 < q i) ∧ ∑ i, q i = 1 ∧
      marginalPosterior φ (fun m ↦ unitDist (e m)) = q ∧
      0 < ensemblePragmaticInfo φ (fun m ↦ unitDist (e m)) q ∧
      ensemblePragmaticInfo φ (fun m ↦ unitDist (e m)) q = messageShannonEntropy φ := by
  let φ : Bool → ℝ := fun _ ↦ 1 / 2
  let e : Bool ≃ Bool := Equiv.refl Bool
  have hpos : ∀ b, 0 < φ b := fun _ ↦ by norm_num
  have hsum : ∑ b, φ b = 1 := by rw [Fintype.sum_bool]; norm_num [φ]
  have hmarg : marginalPosterior φ (fun m ↦ unitDist (e m)) = φ := by
    ext i; rw [marginalPosterior_unitDist_equiv]
  have heq : ensemblePragmaticInfo φ (fun m ↦ unitDist (e m)) φ = messageShannonEntropy φ :=
    ensemblePragmaticInfo_unitDist_equiv_eq_messageShannonEntropy e (fun m ↦ (hpos m).le) hpos
      hmarg
  have hmsg_pos : 0 < messageShannonEntropy φ := by
    rw [messageShannonEntropy_def, Fintype.sum_bool]
    dsimp only [φ]
    rw [one_div, Real.logb_inv, Real.logb, div_self (Real.log_pos one_lt_two).ne']
    norm_num
  exact ⟨φ, φ, e, hpos, hsum, hpos, hsum, hmarg, heq ▸ hmsg_pos, heq⟩

/-! ### Canonical `PMF (M × Ω)` and `PaperLib` Bridges -/

/-- Canonical joint probability mass function `φ.bind fun m ↦ (p m).map (m, ·)` on `M × Ω`. -/
def ensembleJointPMF (φ : PMF M) (p : M → PMF Ω) : PMF (M × Ω) :=
  φ.bind fun m ↦ (p m).map (m, ·)

/-- Definitional unfolding of `ensembleJointPMF`. -/
lemma ensembleJointPMF_def (φ : PMF M) (p : M → PMF Ω) :
    ensembleJointPMF φ p = φ.bind fun m ↦ (p m).map (m, ·) := by rfl

/-- Pointwise evaluation of `ensembleJointPMF`. -/
@[simp, grind =] lemma ensembleJointPMF_apply (φ : PMF M) (p : M → PMF Ω) (z : M × Ω) :
    ensembleJointPMF φ p z = φ z.1 * p z.1 z.2 := by
  rw [ensembleJointPMF_def, PMF.bind_apply]
  refine (tsum_eq_single z.1 fun m hm ↦ ?_).trans ?_
  · have hz : ((p m).map (m, ·)) z = 0 := by
      rw [PMF.map_apply]; refine (tsum_congr fun i ↦ ?_).trans tsum_zero
      split_ifs with h <;> [exact (hm (congrArg Prod.fst h).symm).elim; rfl]
    rw [hz, mul_zero]
  · rw [PMF.map_apply]; congr 1
    refine (tsum_eq_single z.2 fun i hi ↦ ?_).trans (by simp)
    split_ifs with h <;> [exact (hi (congrArg Prod.snd h).symm).elim; rfl]

/-- The first marginal of `ensembleJointPMF φ p` is `φ`. -/
@[simp] lemma ensembleJointPMF_map_fst (φ : PMF M) (p : M → PMF Ω) :
    (ensembleJointPMF φ p).map Prod.fst = φ := by
  rw [PMF.map_fst_eq_iff]; exact fun m ↦ by
    simp_rw [ensembleJointPMF_apply, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

/-- The real second marginal of `ensembleJointPMF φ p` equals `marginalPosterior`. -/
lemma ensembleJointPMF_map_snd_toReal [Fintype M] (φ : PMF M) (p : M → PMF Ω) (i : Ω) :
    ((ensembleJointPMF φ p).map Prod.snd i).toReal =
      marginalPosterior (fun m ↦ (φ m).toReal) (fun m j ↦ (p m j).toReal) i := by
  rw [PMF.map_snd_apply_fintype, marginalPosterior_apply, ENNReal.toReal_sum fun m _ ↦ by
    rw [ensembleJointPMF_apply]
    exact ENNReal.mul_ne_top (φ.apply_ne_top m) ((p m).apply_ne_top i)]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [ensembleJointPMF_apply, ENNReal.toReal_mul]

/-- Bridge between `messageShannonEntropy` and `InformationTheory.entropyRVBits`. -/
theorem messageShannonEntropy_eq_entropyRVBits [Fintype M] (φ : PMF M) (p : M → PMF Ω) :
    messageShannonEntropy (fun m ↦ (φ m).toReal) =
      InformationTheory.entropyRVBits (ensembleJointPMF φ p) Prod.fst := by
  rw [messageShannonEntropy_def, entropyRVBits_def, ensembleJointPMF_map_fst,
    pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Real.negMulLog, Real.logb]; ring

/-- Bridge between `condMessageEntropy` and `InformationTheory.condEntropyRVBits`. -/
theorem condMessageEntropy_eq_condEntropyRVBits [Fintype M] [Fintype Ω]
    (φ : PMF M) (p : M → PMF Ω) :
    condMessageEntropy (fun m ↦ (φ m).toReal) (fun m i ↦ (p m i).toReal) =
      InformationTheory.condEntropyRVBits (ensembleJointPMF φ p) Prod.fst Prod.snd := by
  rw [condMessageEntropy_def, condEntropyRVBits_def,
    show ((ensembleJointPMF φ p).map fun z ↦ (z.1, z.2)) = ensembleJointPMF φ p from
      PMF.map_id _, pmfCondEntropyReal_def, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [ensembleJointPMF_apply, ENNReal.toReal_mul, ensembleJointPMF_map_snd_toReal]
  by_cases hφ0 : (φ m).toReal = 0; · simp [hφ0]
  by_cases hp0 : (p m i).toReal = 0; · simp [hp0]
  have hmul_pos : 0 < (φ m).toReal * (p m i).toReal :=
    mul_pos (ENNReal.toReal_nonneg.lt_of_ne' hφ0) (ENNReal.toReal_nonneg.lt_of_ne' hp0)
  have hm_pos : 0 < marginalPosterior (fun m' ↦ (φ m').toReal)
      (fun m' j ↦ (p m' j).toReal) i := hmul_pos.trans_le <| by
    rw [marginalPosterior_apply]
    exact Finset.single_le_sum (f := fun m' ↦ (φ m').toReal * (p m' i).toReal)
      (fun m' _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ m)
  rw [Real.logb, Real.log_div hmul_pos.ne' hm_pos.ne',
    Real.log_div hm_pos.ne' hmul_pos.ne']; ring

/-- Bridge between `ensembleMutualInfo` and `InformationTheory.mutualInfoRVBase2`. -/
theorem ensembleMutualInfo_eq_mutualInfoRVBase2 [Fintype M] [Fintype Ω]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (φ : PMF M) (p : M → PMF Ω) :
    ensembleMutualInfo (fun m ↦ (φ m).toReal) (fun m i ↦ (p m i).toReal) =
      PaperLib.InformationTheory.mutualInfoRVBase2 Prod.fst Prod.snd
        (ensembleJointPMF φ p).toMeasure := by
  rw [ensembleMutualInfo_eq_messageShannonEntropy_sub_condMessageEntropy
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ _ ↦ ENNReal.toReal_nonneg)
      (fun m ↦ (p m).sum_toReal_eq_one),
    messageShannonEntropy_eq_entropyRVBits φ p, condMessageEntropy_eq_condEntropyRVBits φ p,
    entropyRVBits_eq_shannonEntropyRVReal _ _ measurable_fst,
    condEntropyRVBits_eq_condEntropyRVReal _ _ _ measurable_fst measurable_snd, ← sub_div,
    ← toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      measurable_fst.aemeasurable measurable_snd.aemeasurable, mutualInfoRVBase2_def]

private lemma map_snd_ensembleJointPMF_support_subset {φ : PMF M} {p : M → PMF Ω} {q : PMF Ω}
    (hsub : ∀ m, (p m).support ⊆ q.support) :
    ((ensembleJointPMF φ p).map Prod.snd).support ⊆ q.support := by
  intro i hi; rw [PMF.mem_support_iff, PMF.map_snd_apply] at hi; by_contra hqi
  refine hi ((tsum_congr fun m ↦ ?_).trans tsum_zero)
  have hp0 : p m i = 0 := not_not.mp fun hpne ↦ hqi (hsub m (((p m).mem_support_iff i).mpr hpne))
  rw [ensembleJointPMF_apply, hp0, mul_zero]

private lemma pmf_ac_of_support_subset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {r s : PMF α} (hsub : r.support ⊆ s.support) :
    r.toMeasure ≪ s.toMeasure :=
  Measure.AbsolutelyContinuous.mk fun A hA hsA ↦ by
    rw [r.toMeasure_apply hA]; refine (tsum_congr fun a ↦ ?_).trans tsum_zero
    refine Set.indicator_apply_eq_zero.2 fun ha ↦ not_not.mp fun hrne ↦
      hsub ((r.mem_support_iff a).2 hrne) ?_
    simpa [s.toMeasure_apply_singleton a (measurableSet_singleton a)] using
      measure_mono_null (Set.singleton_subset_iff.2 ha) hsA

/-- Bridge between `ensemblePragmaticInfo` and Mathlib's `InformationTheory.klDiv` between
`(ensembleJointPMF φ p).toMeasure` and `(φ.prod q).toMeasure`. -/
theorem ensemblePragmaticInfo_eq_toReal_klDiv_div [Fintype M] [Fintype Ω]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (φ : PMF M) (p : M → PMF Ω) (q : PMF Ω) (hsub : ∀ m, (p m).support ⊆ q.support) :
    ensemblePragmaticInfo (fun m ↦ (φ m).toReal) (fun m i ↦ (p m i).toReal)
        (fun i ↦ (q i).toReal) =
      (InformationTheory.klDiv (ensembleJointPMF φ p).toMeasure
        (φ.prod q).toMeasure).toReal / Real.log 2 := by
  have hsupp : (ensembleJointPMF φ p).support ⊆ (φ.prod q).support := fun ⟨m, i⟩ hm ↦ by
    rw [PMF.mem_support_iff, ensembleJointPMF_apply, ne_eq, mul_eq_zero, not_or] at hm
    rw [PMF.mem_support_iff, PMF.prod_apply]
    exact mul_ne_zero hm.1
      ((q.mem_support_iff i).mp (hsub m (((p m).mem_support_iff i).mpr hm.2)))
  rw [← pmfKLDivBase2_eq_toReal_klDiv_div hsupp, pmfKLDivBase2_def, Fintype.sum_prod_type,
    ensemblePragmaticInfo_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [pragmaticInfo_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ensembleJointPMF_apply, PMF.prod_apply, ENNReal.toReal_mul, ENNReal.toReal_mul]
  by_cases hφ0 : (φ m).toReal = 0; · simp [hφ0]
  rw [mul_div_mul_left _ _ hφ0, mul_assoc]

/-- **Measure-Theoretic Free Information Decomposition** via
`InformationTheory.klDiv_fst_prod_eq_mutualInfo_add`. -/
theorem ensemblePragmaticInfo_pmf_eq_mutualInfo_add_klDiv [Fintype M] [Fintype Ω]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (φ : PMF M) (p : M → PMF Ω) (q : PMF Ω) (hsub : ∀ m, (p m).support ⊆ q.support) :
    ensemblePragmaticInfo (fun m ↦ (φ m).toReal) (fun m i ↦ (p m i).toReal)
        (fun i ↦ (q i).toReal) =
      (InformationTheory.mutualInfo (ensembleJointPMF φ p).toMeasure).toReal / Real.log 2 +
        (InformationTheory.klDiv (ensembleJointPMF φ p).toMeasure.snd
          q.toMeasure).toReal / Real.log 2 := by
  set ρ : Measure (M × Ω) := (ensembleJointPMF φ p).toMeasure
  have hfst : ρ.fst = φ.toMeasure := by
    rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, ensembleJointPMF_map_fst]
  have hprod : (φ.prod q).toMeasure = φ.toMeasure.prod q.toMeasure := by
    rw [Measure.ext_iff_singleton]; rintro ⟨m, i⟩
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.prod_apply,
      ← Set.singleton_prod_singleton, Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hkl_prod : klDiv ρ (φ.prod q).toMeasure = mutualInfo ρ + klDiv ρ.snd q.toMeasure := by
    rw [hprod, ← hfst]; exact klDiv_fst_prod_eq_mutualInfo_add ρ q.toMeasure
  have hkl_fin : klDiv ρ.snd q.toMeasure ≠ ⊤ := by
    rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd]
    exact klDiv_ne_top (pmf_ac_of_support_subset (map_snd_ensembleJointPMF_support_subset hsub))
      Integrable.of_finite
  rw [ensemblePragmaticInfo_eq_toReal_klDiv_div φ p q hsub, hkl_prod,
    ENNReal.toReal_add (mutualInfo_ne_top_of_fintype ρ) hkl_fin, add_div]

/-- **PMF Free Information Decomposition** derived from
`ensemblePragmaticInfo_pmf_eq_mutualInfo_add_klDiv` under support dominance. -/
theorem ensemblePragmaticInfo_pmf_eq_ensembleMutualInfo_add_pragmaticInfo_marginal
    [Fintype M] [Fintype Ω] [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (φ : PMF M) (p : M → PMF Ω) (q : PMF Ω) (hsub : ∀ m, (p m).support ⊆ q.support) :
    ensemblePragmaticInfo (fun m ↦ (φ m).toReal) (fun m i ↦ (p m i).toReal)
        (fun i ↦ (q i).toReal) =
      ensembleMutualInfo (fun m ↦ (φ m).toReal) (fun m i ↦ (p m i).toReal) +
        pragmaticInfo (marginalPosterior (fun m ↦ (φ m).toReal)
          (fun m i ↦ (p m i).toReal)) (fun i ↦ (q i).toReal) := by
  rw [ensemblePragmaticInfo_pmf_eq_mutualInfo_add_klDiv φ p q hsub,
    ensembleMutualInfo_eq_mutualInfoRVBase2 φ p, mutualInfoRVBase2_def, mutualInfoRV_def,
    show ((ensembleJointPMF φ p).toMeasure.map fun z : M × Ω ↦ (z.1, z.2)) =
      (ensembleJointPMF φ p).toMeasure from Measure.map_id,
    Measure.snd, PMF.toMeasure_map _ _ measurable_snd,
    ← pmfKLDivBase2_eq_toReal_klDiv_div (map_snd_ensembleJointPMF_support_subset hsub),
    pmfKLDivBase2_def, pragmaticInfo_def]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [ensembleJointPMF_map_snd_toReal]

end FreeInformationAndMutualInfo

/-! ### Section 4: Disinformation and the three-way partition of pragmatic information -/

section DisinformationAndPartition

variable {M Ω : Type*}

/-- **Sub-ensemble pragmatic information**
$\Phi_\Delta(S; \Omega) = \sum_{m \in S} \varphi_m D_\Delta(\mathbf{p}_m \Vert \mathbf{q})$. -/
def subEnsemblePragmaticInfo [Fintype Ω] (S : Finset M) (φ : M → ℝ) (p : M → Ω → ℝ)
    (q : Ω → ℝ) : ℝ := ∑ m ∈ S, φ m * pragmaticInfo (p m) q

/-- Definitional unfolding of `subEnsemblePragmaticInfo`. -/
lemma subEnsemblePragmaticInfo_def [Fintype Ω] (S : Finset M) (φ : M → ℝ) (p : M → Ω → ℝ)
    (q : Ω → ℝ) :
    subEnsemblePragmaticInfo S φ p q = ∑ m ∈ S, φ m * pragmaticInfo (p m) q := by rfl

/-- Double-sum expansion of `subEnsemblePragmaticInfo`. -/
lemma subEnsemblePragmaticInfo_eq_double_sum [Fintype Ω] (S : Finset M) (φ : M → ℝ)
    (p : M → Ω → ℝ) (q : Ω → ℝ) :
    subEnsemblePragmaticInfo S φ p q =
      ∑ m ∈ S, ∑ i : Ω, φ m * p m i * Real.logb 2 (p m i / q i) := by
  rw [subEnsemblePragmaticInfo_def]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pragmaticInfo_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Sub-ensemble pragmatic information of the empty message set is zero. -/
@[simp, grind =] lemma subEnsemblePragmaticInfo_empty [Fintype Ω] (φ : M → ℝ) (p : M → Ω → ℝ)
    (q : Ω → ℝ) : subEnsemblePragmaticInfo (∅ : Finset M) φ p q = 0 := by
  simp [subEnsemblePragmaticInfo_def]

/-- Sub-ensemble pragmatic information over `Finset.univ` equals `ensemblePragmaticInfo`. -/
@[simp, grind =] lemma subEnsemblePragmaticInfo_univ [Fintype M] [Fintype Ω] (φ : M → ℝ)
    (p : M → Ω → ℝ) (q : Ω → ℝ) :
    subEnsemblePragmaticInfo (Finset.univ : Finset M) φ p q = ensemblePragmaticInfo φ p q := by
  rw [subEnsemblePragmaticInfo_def, ensemblePragmaticInfo_def]

/-- Sub-ensemble pragmatic information is additive over disjoint finite message sets. -/
lemma subEnsemblePragmaticInfo_union_of_disjoint [DecidableEq M] [Fintype Ω] {S T : Finset M}
    (hST : Disjoint S T) (φ : M → ℝ) (p : M → Ω → ℝ) (q : Ω → ℝ) :
    subEnsemblePragmaticInfo (S ∪ T) φ p q =
      subEnsemblePragmaticInfo S φ p q + subEnsemblePragmaticInfo T φ p q := by
  simp only [subEnsemblePragmaticInfo_def]; exact Finset.sum_union hST

/-- Decision-maker-relative partition
$\mathcal{M} = \mathcal{I}_\Delta \cup \mathcal{D}_\Delta \cup \mathcal{U}_\Delta$ into
pragmatically irrelevant, disinformative, and useful messages. -/
structure MessageUtilityPartition (M : Type*) [DecidableEq M] [Fintype M] where
  /-- The subset $\mathcal{I}_\Delta \subseteq \mathcal{M}$ of irrelevant messages. -/
  irrelevant : Finset M
  /-- The subset $\mathcal{D}_\Delta \subseteq \mathcal{M}$ of disinformative messages. -/
  disinformative : Finset M
  /-- The subset $\mathcal{U}_\Delta \subseteq \mathcal{M}$ of useful messages. -/
  useful : Finset M
  /-- Disjointness of `irrelevant` and `disinformative`. -/
  disjoint_irrelevant_disinformative : Disjoint irrelevant disinformative
  /-- Disjointness of `irrelevant` and `useful`. -/
  disjoint_irrelevant_useful : Disjoint irrelevant useful
  /-- Disjointness of `disinformative` and `useful`. -/
  disjoint_disinformative_useful : Disjoint disinformative useful
  /-- Exhaustiveness over `Finset.univ`. -/
  union_eq_univ : irrelevant ∪ disinformative ∪ useful = Finset.univ

/-- Canonical construction of a `MessageUtilityPartition M` from disjoint `disinformative` and
`useful` subsets, taking `(disinformative ∪ useful)ᶜ` as `irrelevant`. -/
def MessageUtilityPartition.ofDisjoint [DecidableEq M] [Fintype M]
    (disinformative useful : Finset M) (h : Disjoint disinformative useful) :
    MessageUtilityPartition M where
  irrelevant := (disinformative ∪ useful)ᶜ
  disinformative := disinformative
  useful := useful
  disjoint_irrelevant_disinformative := disjoint_compl_left.mono_right Finset.subset_union_left
  disjoint_irrelevant_useful := disjoint_compl_left.mono_right Finset.subset_union_right
  disjoint_disinformative_useful := h
  union_eq_univ := by ext x; simp; tauto

/-- **Non-negativity of Sub-Ensemble Pragmatic Information**: $\Phi_\Delta(S; \Omega) \ge 0$. -/
theorem subEnsemblePragmaticInfo_nonneg [Fintype Ω] (S : Finset M)
    {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    (hφ : ∀ m ∈ S, 0 ≤ φ m) (hp : ∀ m ∈ S, ∀ i, 0 ≤ p m i) (hq : ∀ i, 0 < q i)
    (hpSum : ∀ m ∈ S, ∑ i, p m i = 1) (hqSum : ∑ i, q i = 1) :
    0 ≤ subEnsemblePragmaticInfo S φ p q :=
  Finset.sum_nonneg fun m hm ↦
    mul_nonneg (hφ m hm) (pragmaticInfo_nonneg (hp m hm) hq (hpSum m hm) hqSum)

/-- **Three-Way Partition Additivity**: $\Phi_\Delta(\mathcal{M}; \Omega) =
\Phi_\Delta(\mathcal{I}_\Delta; \Omega) + \Phi_\Delta(\mathcal{D}_\Delta; \Omega) +
\Phi_\Delta(\mathcal{U}_\Delta; \Omega)$. -/
theorem ensemblePragmaticInfo_eq_add_of_partition [Fintype M] [DecidableEq M] [Fintype Ω]
    (P : MessageUtilityPartition M) (φ : M → ℝ) (p : M → Ω → ℝ) (q : Ω → ℝ) :
    ensemblePragmaticInfo φ p q =
      subEnsemblePragmaticInfo P.irrelevant φ p q +
        subEnsemblePragmaticInfo P.disinformative φ p q +
        subEnsemblePragmaticInfo P.useful φ p q := by
  rw [← subEnsemblePragmaticInfo_univ, ← P.union_eq_univ,
    subEnsemblePragmaticInfo_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨P.disjoint_irrelevant_useful, P.disjoint_disinformative_useful⟩),
    subEnsemblePragmaticInfo_union_of_disjoint P.disjoint_irrelevant_disinformative]

/-- Upper bound $\Phi_\Delta(S; \Omega) \le \Phi_\Delta(\mathcal{M}; \Omega)$. -/
theorem subEnsemblePragmaticInfo_le_ensemblePragmaticInfo [Fintype M] [Fintype Ω] (S : Finset M)
    {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    (hφ : ∀ m, 0 ≤ φ m) (hp : ∀ m i, 0 ≤ p m i) (hq : ∀ i, 0 < q i)
    (hpSum : ∀ m, ∑ i, p m i = 1) (hqSum : ∑ i, q i = 1) :
    subEnsemblePragmaticInfo S φ p q ≤ ensemblePragmaticInfo φ p q := by
  rw [subEnsemblePragmaticInfo_def, ensemblePragmaticInfo_def]
  exact Finset.sum_le_univ_sum_of_nonneg fun m ↦
    mul_nonneg (hφ m) (pragmaticInfo_nonneg (hp m) hq (hpSum m) hqSum)

/-- Upper bound $\Phi_\Delta(\mathcal{I}_\Delta; \Omega) \le \Phi_\Delta(\mathcal{M}; \Omega)$. -/
theorem subEnsemblePragmaticInfo_irrelevant_le [Fintype M] [DecidableEq M] [Fintype Ω]
    (P : MessageUtilityPartition M) {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    (hφ : ∀ m, 0 ≤ φ m) (hp : ∀ m i, 0 ≤ p m i) (hq : ∀ i, 0 < q i)
    (hpSum : ∀ m, ∑ i, p m i = 1) (hqSum : ∑ i, q i = 1) :
    subEnsemblePragmaticInfo P.irrelevant φ p q ≤ ensemblePragmaticInfo φ p q :=
  subEnsemblePragmaticInfo_le_ensemblePragmaticInfo P.irrelevant hφ hp hq hpSum hqSum

/-- Upper bound $\Phi_\Delta(\mathcal{D}_\Delta; \Omega) \le \Phi_\Delta(\mathcal{M}; \Omega)$. -/
theorem subEnsemblePragmaticInfo_disinformative_le [Fintype M] [DecidableEq M] [Fintype Ω]
    (P : MessageUtilityPartition M) {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    (hφ : ∀ m, 0 ≤ φ m) (hp : ∀ m i, 0 ≤ p m i) (hq : ∀ i, 0 < q i)
    (hpSum : ∀ m, ∑ i, p m i = 1) (hqSum : ∑ i, q i = 1) :
    subEnsemblePragmaticInfo P.disinformative φ p q ≤ ensemblePragmaticInfo φ p q :=
  subEnsemblePragmaticInfo_le_ensemblePragmaticInfo P.disinformative hφ hp hq hpSum hqSum

/-- Upper bound $\Phi_\Delta(\mathcal{U}_\Delta; \Omega) \le \Phi_\Delta(\mathcal{M}; \Omega)$. -/
theorem subEnsemblePragmaticInfo_useful_le [Fintype M] [DecidableEq M] [Fintype Ω]
    (P : MessageUtilityPartition M) {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    (hφ : ∀ m, 0 ≤ φ m) (hp : ∀ m i, 0 ≤ p m i) (hq : ∀ i, 0 < q i)
    (hpSum : ∀ m, ∑ i, p m i = 1) (hqSum : ∑ i, q i = 1) :
    subEnsemblePragmaticInfo P.useful φ p q ≤ ensemblePragmaticInfo φ p q :=
  subEnsemblePragmaticInfo_le_ensemblePragmaticInfo P.useful hφ hp hq hpSum hqSum

/-- **Zero Ensemble Pragmatic Information Implies Zero Useful Information**. -/
theorem subEnsemblePragmaticInfo_useful_eq_zero_of_ensemblePragmaticInfo_eq_zero
    [Fintype M] [DecidableEq M] [Fintype Ω] (P : MessageUtilityPartition M)
    {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    (hφ : ∀ m, 0 ≤ φ m) (hp : ∀ m i, 0 ≤ p m i) (hq : ∀ i, 0 < q i)
    (hpSum : ∀ m, ∑ i, p m i = 1) (hqSum : ∑ i, q i = 1)
    (hzero : ensemblePragmaticInfo φ p q = 0) :
    subEnsemblePragmaticInfo P.useful φ p q = 0 :=
  le_antisymm ((subEnsemblePragmaticInfo_useful_le P hφ hp hq hpSum hqSum).trans_eq hzero)
    (subEnsemblePragmaticInfo_nonneg P.useful (fun m _ ↦ hφ m) (fun m _ ↦ hp m) hq
      (fun m _ ↦ hpSum m) hqSum)

private lemma sum_bool_half : ∑ _ : Bool, (1 / 2 : ℝ) = 1 := by rw [Fintype.sum_bool]; norm_num

private def fin3Post (m : Fin 3) (i : Bool) : ℝ := match m with
  | 0 => 1 / 2 | 1 => if i then 3 / 4 else 1 / 4 | 2 => if i then 1 / 4 else 3 / 4

private lemma fin3Post_nonneg (m : Fin 3) (i : Bool) : 0 ≤ fin3Post m i := by
  fin_cases m <;> cases i <;> dsimp [fin3Post] <;> norm_num

private lemma fin3Post_sum (m : Fin 3) : ∑ i : Bool, fin3Post m i = 1 := by
  fin_cases m <;> (rw [Fintype.sum_bool]; dsimp [fin3Post]; norm_num)

private lemma fin3Post_ne_half {m : Fin 3} (hm : m = 1 ∨ m = 2) :
    fin3Post m ≠ fun _ ↦ 1 / 2 := fun h ↦ by
  have ht := congrFun h true
  rcases hm with rfl | rfl <;> (dsimp [fin3Post] at ht; norm_num at ht)

/-- **Non-degenerate three-way partition witness**: on `Fin 3` and `Bool`, strictly positive
`φ, q`, normalized `p`, and `P` give $\Phi_\Delta(\mathcal{I}_\Delta) = 0$,
$\Phi_\Delta(\mathcal{D}_\Delta) > 0$, and $\Phi_\Delta(\mathcal{U}_\Delta) > 0$. -/
theorem exists_fin3_messageUtilityPartition_pos_disinformative_and_useful :
    ∃ (φ : Fin 3 → ℝ) (q : Bool → ℝ) (p : Fin 3 → Bool → ℝ)
      (P : MessageUtilityPartition (Fin 3)),
      (∀ m, 0 < φ m) ∧ ∑ m, φ m = 1 ∧ (∀ i, 0 < q i) ∧ ∑ i, q i = 1 ∧
      (∀ m i, 0 ≤ p m i) ∧ (∀ m, ∑ i, p m i = 1) ∧
      P.irrelevant = {0} ∧ P.disinformative = {1} ∧ P.useful = {2} ∧
      subEnsemblePragmaticInfo P.irrelevant φ p q = 0 ∧
      0 < subEnsemblePragmaticInfo P.disinformative φ p q ∧
      0 < subEnsemblePragmaticInfo P.useful φ p q := by
  let φ : Fin 3 → ℝ := fun _ ↦ 1 / 3; let q : Bool → ℝ := fun _ ↦ 1 / 2
  let P := MessageUtilityPartition.ofDisjoint ({1} : Finset (Fin 3)) {2} (by decide)
  have hqpos : ∀ i, 0 < q i := fun _ ↦ by norm_num
  have hpos : ∀ m : Fin 3, m = 1 ∨ m = 2 →
      0 < subEnsemblePragmaticInfo {m} φ fin3Post q := fun m hm ↦ by
    rw [subEnsemblePragmaticInfo_def, Finset.sum_singleton]
    exact mul_pos (by norm_num) ((pragmaticInfo_pos_iff_ne (fin3Post_nonneg m) hqpos
      (fin3Post_sum m) sum_bool_half).mpr (fin3Post_ne_half hm))
  refine ⟨φ, q, fin3Post, P, fun _ ↦ by norm_num, by rw [Fin.sum_univ_three]; norm_num,
    hqpos, sum_bool_half, fin3Post_nonneg, fin3Post_sum, by decide, rfl, rfl, ?_,
    hpos 1 (.inl rfl), hpos 2 (.inr rfl)⟩
  rw [show P.irrelevant = ({0} : Finset (Fin 3)) by decide, subEnsemblePragmaticInfo_def,
    Finset.sum_singleton, show fin3Post 0 = q from rfl, pragmaticInfo_self, mul_zero]

section ValuePartition

/-- Decision-maker-relative partition of `M` induced by a value function `V : M → ℝ`:
$\mathcal{D}_\Delta = \{m : V(m) < 0\}$, $\mathcal{I}_\Delta = \{m : V(m) = 0\}$, and
$\mathcal{U}_\Delta = \{m : V(m) > 0\}$. -/
def MessageUtilityPartition.ofValue [DecidableEq M] [Fintype M] (V : M → ℝ) :
    MessageUtilityPartition M := by
  classical
  exact
    { irrelevant := Finset.univ.filter fun m ↦ V m = 0
      disinformative := Finset.univ.filter fun m ↦ V m < 0
      useful := Finset.univ.filter fun m ↦ 0 < V m
      disjoint_irrelevant_disinformative := Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_filter.mp h2).2.ne (Finset.mem_filter.mp h1).2
      disjoint_irrelevant_useful := Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_filter.mp h2).2.ne' (Finset.mem_filter.mp h1).2
      disjoint_disinformative_useful := Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_filter.mp h1).2.asymm (Finset.mem_filter.mp h2).2
      union_eq_univ := by
        ext m
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases lt_trichotomy (V m) 0 with hlt | h0 | hgt
        · exact .inl (.inr hlt)
        · exact .inl (.inl h0)
        · exact .inr hgt }

/-- Membership characterization for `(MessageUtilityPartition.ofValue V).disinformative`. -/
@[simp, grind =] lemma mem_ofValue_disinformative_iff [DecidableEq M] [Fintype M]
    (V : M → ℝ) (m : M) :
    m ∈ (MessageUtilityPartition.ofValue V).disinformative ↔ V m < 0 := by
  classical
  simp [MessageUtilityPartition.ofValue]

/-- Membership characterization for `(MessageUtilityPartition.ofValue V).irrelevant`. -/
@[simp, grind =] lemma mem_ofValue_irrelevant_iff [DecidableEq M] [Fintype M]
    (V : M → ℝ) (m : M) :
    m ∈ (MessageUtilityPartition.ofValue V).irrelevant ↔ V m = 0 := by
  classical
  simp [MessageUtilityPartition.ofValue]

/-- Membership characterization for `(MessageUtilityPartition.ofValue V).useful`. -/
@[simp, grind =] lemma mem_ofValue_useful_iff [DecidableEq M] [Fintype M]
    (V : M → ℝ) (m : M) :
    m ∈ (MessageUtilityPartition.ofValue V).useful ↔ 0 < V m := by
  classical
  simp [MessageUtilityPartition.ofValue]

end ValuePartition

/-- **Pragmatic noise** $\mathcal{N}_\Delta = \mathcal{I}_\Delta \cup \mathcal{D}_\Delta$:
the set of pragmatically irrelevant or disinformative messages with respect to $\Delta$. -/
def MessageUtilityPartition.pragmaticNoise [DecidableEq M] [Fintype M]
    (P : MessageUtilityPartition M) : Finset M :=
  P.irrelevant ∪ P.disinformative

/-- Definitional unfolding of `MessageUtilityPartition.pragmaticNoise`. -/
lemma pragmaticNoise_def [DecidableEq M] [Fintype M] (P : MessageUtilityPartition M) :
    P.pragmaticNoise = P.irrelevant ∪ P.disinformative := by rfl

/-- Membership characterization of `MessageUtilityPartition.pragmaticNoise`. -/
@[simp, grind =] lemma mem_pragmaticNoise_iff [DecidableEq M] [Fintype M]
    (P : MessageUtilityPartition M) (m : M) :
    m ∈ P.pragmaticNoise ↔ m ∈ P.irrelevant ∨ m ∈ P.disinformative := by
  rw [pragmaticNoise_def, Finset.mem_union]

/-- Membership characterization of pragmatic noise for a value-function partition. -/
@[grind =] lemma mem_ofValue_pragmaticNoise_iff [DecidableEq M] [Fintype M]
    (V : M → ℝ) (m : M) :
    m ∈ (MessageUtilityPartition.ofValue V).pragmaticNoise ↔ V m ≤ 0 := by
  rw [mem_pragmaticNoise_iff, mem_ofValue_irrelevant_iff, mem_ofValue_disinformative_iff]
  constructor
  · rintro (h | h) <;> linarith
  · intro h; rcases h.eq_or_lt with h0 | hlt
    · exact .inl h0
    · exact .inr hlt

/-- Pragmatic noise $\mathcal{N}_\Delta$ and useful messages $\mathcal{U}_\Delta$ are disjoint. -/
lemma disjoint_pragmaticNoise_useful [DecidableEq M] [Fintype M]
    (P : MessageUtilityPartition M) : Disjoint P.pragmaticNoise P.useful := by
  rw [pragmaticNoise_def]
  exact Finset.disjoint_union_left.mpr
    ⟨P.disjoint_irrelevant_useful, P.disjoint_disinformative_useful⟩

/-- Pragmatic noise and useful messages partition the ensemble:
$\mathcal{N}_\Delta \cup \mathcal{U}_\Delta = \mathcal{M}$. -/
lemma pragmaticNoise_union_useful [DecidableEq M] [Fintype M]
    (P : MessageUtilityPartition M) : P.pragmaticNoise ∪ P.useful = Finset.univ := by
  rw [pragmaticNoise_def, P.union_eq_univ]

/-- Pragmatic information of pragmatic noise splits additively into irrelevant and disinformative
contributions: $\Phi_\Delta(\mathcal{N}_\Delta; \Omega) =
\Phi_\Delta(\mathcal{I}_\Delta; \Omega) + \Phi_\Delta(\mathcal{D}_\Delta; \Omega)$. -/
theorem subEnsemblePragmaticInfo_pragmaticNoise_eq_add [Fintype M] [DecidableEq M] [Fintype Ω]
    (P : MessageUtilityPartition M) (φ : M → ℝ) (p : M → Ω → ℝ) (q : Ω → ℝ) :
    subEnsemblePragmaticInfo P.pragmaticNoise φ p q =
      subEnsemblePragmaticInfo P.irrelevant φ p q +
        subEnsemblePragmaticInfo P.disinformative φ p q := by
  rw [pragmaticNoise_def]
  exact subEnsemblePragmaticInfo_union_of_disjoint P.disjoint_irrelevant_disinformative φ p q

/-- **Non-negativity of Pragmatic Noise Information**:
$\Phi_\Delta(\mathcal{N}_\Delta; \Omega) \ge 0$. -/
theorem subEnsemblePragmaticInfo_pragmaticNoise_nonneg [Fintype M] [DecidableEq M] [Fintype Ω]
    (P : MessageUtilityPartition M) {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    (hφ : ∀ m ∈ P.pragmaticNoise, 0 ≤ φ m)
    (hp : ∀ m ∈ P.pragmaticNoise, ∀ i, 0 ≤ p m i) (hq : ∀ i, 0 < q i)
    (hpSum : ∀ m ∈ P.pragmaticNoise, ∑ i, p m i = 1) (hqSum : ∑ i, q i = 1) :
    0 ≤ subEnsemblePragmaticInfo P.pragmaticNoise φ p q :=
  subEnsemblePragmaticInfo_nonneg P.pragmaticNoise hφ hp hq hpSum hqSum

/-- Upper bound $\Phi_\Delta(\mathcal{N}_\Delta; \Omega) \le \Phi_\Delta(\mathcal{M}; \Omega)$. -/
theorem subEnsemblePragmaticInfo_pragmaticNoise_le [Fintype M] [DecidableEq M] [Fintype Ω]
    (P : MessageUtilityPartition M) {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    (hφ : ∀ m, 0 ≤ φ m) (hp : ∀ m i, 0 ≤ p m i) (hq : ∀ i, 0 < q i)
    (hpSum : ∀ m, ∑ i, p m i = 1) (hqSum : ∑ i, q i = 1) :
    subEnsemblePragmaticInfo P.pragmaticNoise φ p q ≤ ensemblePragmaticInfo φ p q :=
  subEnsemblePragmaticInfo_le_ensemblePragmaticInfo P.pragmaticNoise hφ hp hq hpSum hqSum

/-- **Noise-plus-Useful Decomposition**: $\Phi_\Delta(\mathcal{M}; \Omega) =
\Phi_\Delta(\mathcal{N}_\Delta; \Omega) + \Phi_\Delta(\mathcal{U}_\Delta; \Omega)$. -/
theorem ensemblePragmaticInfo_eq_pragmaticNoise_add_useful [Fintype M] [DecidableEq M]
    [Fintype Ω] (P : MessageUtilityPartition M) (φ : M → ℝ) (p : M → Ω → ℝ) (q : Ω → ℝ) :
    ensemblePragmaticInfo φ p q =
      subEnsemblePragmaticInfo P.pragmaticNoise φ p q +
        subEnsemblePragmaticInfo P.useful φ p q := by
  rw [← subEnsemblePragmaticInfo_univ, ← pragmaticNoise_union_useful P]
  exact subEnsemblePragmaticInfo_union_of_disjoint (disjoint_pragmaticNoise_useful P) φ p q

private def fin3Value (m : Fin 3) : ℝ := match m with | 0 => 0 | 1 => -1 | 2 => 1

private lemma fin3Value_ofValue_irrelevant :
    (MessageUtilityPartition.ofValue fin3Value).irrelevant = ({0} : Finset (Fin 3)) := by
  ext m
  simp only [mem_ofValue_irrelevant_iff, Finset.mem_singleton]
  fin_cases m <;> norm_num [fin3Value]

private lemma fin3Value_ofValue_disinformative :
    (MessageUtilityPartition.ofValue fin3Value).disinformative = ({1} : Finset (Fin 3)) := by
  ext m
  simp only [mem_ofValue_disinformative_iff, Finset.mem_singleton]
  fin_cases m <;> norm_num [fin3Value]

private lemma fin3Value_ofValue_useful :
    (MessageUtilityPartition.ofValue fin3Value).useful = ({2} : Finset (Fin 3)) := by
  ext m
  simp only [mem_ofValue_useful_iff, Finset.mem_singleton]
  fin_cases m <;> norm_num [fin3Value]

private lemma fin3Value_ofValue_pragmaticNoise :
    (MessageUtilityPartition.ofValue fin3Value).pragmaticNoise = ({0, 1} : Finset (Fin 3)) := by
  rw [pragmaticNoise_def, fin3Value_ofValue_irrelevant, fin3Value_ofValue_disinformative]
  rfl

/-- **Non-degenerate value-function partition and pragmatic-noise witness**: on `Fin 3` and
`Bool`, `MessageUtilityPartition.ofValue V` with `V 0 = 0`, `V 1 = -1`, `V 2 = 1` and strictly
positive `φ, q` realizes `irrelevant = {0}`, `disinformative = {1}`, `useful = {2}`,
`pragmaticNoise = {0, 1}`, vanishing irrelevant sub-info, and strictly positive disinformative,
useful, and pragmatic-noise sub-info. -/
theorem exists_fin3_ofValue_partition_and_pragmaticNoise :
    ∃ (φ : Fin 3 → ℝ) (q : Bool → ℝ) (p : Fin 3 → Bool → ℝ) (V : Fin 3 → ℝ),
      (∀ m, 0 < φ m) ∧ ∑ m, φ m = 1 ∧ (∀ i, 0 < q i) ∧ ∑ i, q i = 1 ∧
      (∀ m i, 0 ≤ p m i) ∧ (∀ m, ∑ i, p m i = 1) ∧
      V 0 = 0 ∧ V 1 = -1 ∧ V 2 = 1 ∧
      (MessageUtilityPartition.ofValue V).irrelevant = {0} ∧
      (MessageUtilityPartition.ofValue V).disinformative = {1} ∧
      (MessageUtilityPartition.ofValue V).useful = {2} ∧
      (MessageUtilityPartition.ofValue V).pragmaticNoise = {0, 1} ∧
      subEnsemblePragmaticInfo (MessageUtilityPartition.ofValue V).irrelevant φ p q = 0 ∧
      0 < subEnsemblePragmaticInfo (MessageUtilityPartition.ofValue V).disinformative φ p q ∧
      0 < subEnsemblePragmaticInfo (MessageUtilityPartition.ofValue V).useful φ p q ∧
      0 < subEnsemblePragmaticInfo (MessageUtilityPartition.ofValue V).pragmaticNoise φ p q := by
  let φ : Fin 3 → ℝ := fun _ ↦ 1 / 3; let q : Bool → ℝ := fun _ ↦ 1 / 2
  have hqpos : ∀ i, 0 < q i := fun _ ↦ by norm_num
  have hpos : ∀ m : Fin 3, m = 1 ∨ m = 2 →
      0 < subEnsemblePragmaticInfo {m} φ fin3Post q := fun m hm ↦ by
    rw [subEnsemblePragmaticInfo_def, Finset.sum_singleton]
    exact mul_pos (by norm_num) ((pragmaticInfo_pos_iff_ne (fin3Post_nonneg m) hqpos
      (fin3Post_sum m) sum_bool_half).mpr (fin3Post_ne_half hm))
  have hirr : subEnsemblePragmaticInfo (MessageUtilityPartition.ofValue fin3Value).irrelevant
      φ fin3Post q = 0 := by
    rw [fin3Value_ofValue_irrelevant, subEnsemblePragmaticInfo_def, Finset.sum_singleton,
      show fin3Post 0 = q from rfl, pragmaticInfo_self, mul_zero]
  have hdis : 0 < subEnsemblePragmaticInfo
      (MessageUtilityPartition.ofValue fin3Value).disinformative φ fin3Post q := by
    rw [fin3Value_ofValue_disinformative]; exact hpos 1 (.inl rfl)
  have huse : 0 < subEnsemblePragmaticInfo (MessageUtilityPartition.ofValue fin3Value).useful
      φ fin3Post q := by
    rw [fin3Value_ofValue_useful]; exact hpos 2 (.inr rfl)
  have hnoise : 0 < subEnsemblePragmaticInfo
      (MessageUtilityPartition.ofValue fin3Value).pragmaticNoise φ fin3Post q := by
    rw [subEnsemblePragmaticInfo_pragmaticNoise_eq_add, hirr, zero_add]
    exact hdis
  exact ⟨φ, q, fin3Post, fin3Value, fun _ ↦ by norm_num, by rw [Fin.sum_univ_three]; norm_num,
    hqpos, sum_bool_half, fin3Post_nonneg, fin3Post_sum, rfl, rfl, rfl,
    fin3Value_ofValue_irrelevant, fin3Value_ofValue_disinformative, fin3Value_ofValue_useful,
    fin3Value_ofValue_pragmaticNoise, hirr, hdis, huse, hnoise⟩

/-- **Refutation of the union formula $\mathcal{N}_\Delta = \mathcal{I}_\Delta \cup
\mathcal{U}_\Delta$**: whenever $\mathcal{D}_\Delta$ or $\mathcal{U}_\Delta$ is nonempty,
$\mathcal{I}_\Delta \cup \mathcal{U}_\Delta \ne \mathcal{N}_\Delta = \mathcal{I}_\Delta \cup
\mathcal{D}_\Delta$. -/
theorem irrelevant_union_useful_ne_pragmaticNoise [DecidableEq M] [Fintype M]
    (P : MessageUtilityPartition M) (h : P.disinformative.Nonempty ∨ P.useful.Nonempty) :
    P.irrelevant ∪ P.useful ≠ P.pragmaticNoise := by
  intro heq
  rcases h with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm' : m ∈ P.irrelevant ∪ P.useful := by
      rw [heq]; exact (mem_pragmaticNoise_iff P m).mpr (.inr hm)
    rcases Finset.mem_union.mp hm' with hirr | huse
    · exact Finset.disjoint_left.mp P.disjoint_irrelevant_disinformative hirr hm
    · exact Finset.disjoint_left.mp P.disjoint_disinformative_useful hm huse
  · have hm' : m ∈ P.pragmaticNoise := by
      rw [← heq]; exact Finset.mem_union_right _ hm
    rcases (mem_pragmaticNoise_iff P m).mp hm' with hirr | hdis
    · exact Finset.disjoint_left.mp P.disjoint_irrelevant_useful hirr hm
    · exact Finset.disjoint_left.mp P.disjoint_disinformative_useful hdis hm

/-- **Concrete `Fin 3` refutation of $\mathcal{N}_\Delta = \mathcal{I}_\Delta \cup
\mathcal{U}_\Delta$**: via `MessageUtilityPartition.ofValue V` with strictly positive `φ, q`
and normalized `p`, both the message sets and their sub-ensemble pragmatic informations differ. -/
theorem exists_fin3_ofValue_irrelevant_union_useful_ne_pragmaticNoise :
    ∃ (φ : Fin 3 → ℝ) (q : Bool → ℝ) (p : Fin 3 → Bool → ℝ) (V : Fin 3 → ℝ),
      (∀ m, 0 < φ m) ∧ ∑ m, φ m = 1 ∧ (∀ i, 0 < q i) ∧ ∑ i, q i = 1 ∧
      (∀ m i, 0 ≤ p m i) ∧ (∀ m, ∑ i, p m i = 1) ∧
      (MessageUtilityPartition.ofValue V).irrelevant ∪
          (MessageUtilityPartition.ofValue V).useful ≠
        (MessageUtilityPartition.ofValue V).pragmaticNoise ∧
      subEnsemblePragmaticInfo
          ((MessageUtilityPartition.ofValue V).irrelevant ∪
            (MessageUtilityPartition.ofValue V).useful) φ p q ≠
        subEnsemblePragmaticInfo (MessageUtilityPartition.ofValue V).pragmaticNoise φ p q := by
  let φ : Fin 3 → ℝ := fun m ↦ match m with | 0 => 1 / 4 | 1 => 1 / 4 | 2 => 1 / 2
  let q : Bool → ℝ := fun _ ↦ 1 / 2
  have hφpos : ∀ m, 0 < φ m := fun m ↦ by fin_cases m <;> norm_num [φ]
  have hφsum : ∑ m, φ m = 1 := by rw [Fin.sum_univ_three]; norm_num [φ]
  have hqpos : ∀ i, 0 < q i := fun _ ↦ by norm_num
  have hset_ne : (MessageUtilityPartition.ofValue fin3Value).irrelevant ∪
      (MessageUtilityPartition.ofValue fin3Value).useful ≠
      (MessageUtilityPartition.ofValue fin3Value).pragmaticNoise :=
    irrelevant_union_useful_ne_pragmaticNoise _
      (.inl ⟨1, by rw [fin3Value_ofValue_disinformative]; exact Finset.mem_singleton_self 1⟩)
  have hd_eq : pragmaticInfo (fin3Post 1) q = pragmaticInfo (fin3Post 2) q := by
    rw [pragmaticInfo_def, Fintype.sum_bool, pragmaticInfo_def, Fintype.sum_bool, add_comm]
    rfl
  have hd_pos : 0 < pragmaticInfo (fin3Post 1) q :=
    (pragmaticInfo_pos_iff_ne (fin3Post_nonneg 1) hqpos (fin3Post_sum 1) sum_bool_half).mpr
      (fin3Post_ne_half (.inl rfl))
  have hL : subEnsemblePragmaticInfo
      ((MessageUtilityPartition.ofValue fin3Value).irrelevant ∪
        (MessageUtilityPartition.ofValue fin3Value).useful) φ fin3Post q =
      (1 / 2 : ℝ) * pragmaticInfo (fin3Post 1) q := by
    rw [fin3Value_ofValue_irrelevant, fin3Value_ofValue_useful,
      show ({0} : Finset (Fin 3)) ∪ {2} = {0, 2} from rfl,
      subEnsemblePragmaticInfo_def, Finset.sum_pair (by decide),
      show fin3Post 0 = q from rfl, pragmaticInfo_self, mul_zero, zero_add, hd_eq]
  have hR : subEnsemblePragmaticInfo
      (MessageUtilityPartition.ofValue fin3Value).pragmaticNoise φ fin3Post q =
      (1 / 4 : ℝ) * pragmaticInfo (fin3Post 1) q := by
    rw [fin3Value_ofValue_pragmaticNoise, subEnsemblePragmaticInfo_def,
      Finset.sum_pair (by decide), show fin3Post 0 = q from rfl, pragmaticInfo_self, mul_zero,
      zero_add]
  have hval_ne : subEnsemblePragmaticInfo
      ((MessageUtilityPartition.ofValue fin3Value).irrelevant ∪
        (MessageUtilityPartition.ofValue fin3Value).useful) φ fin3Post q ≠
      subEnsemblePragmaticInfo
        (MessageUtilityPartition.ofValue fin3Value).pragmaticNoise φ fin3Post q := by
    rw [hL, hR]; linarith
  exact ⟨φ, q, fin3Post, fin3Value, hφpos, hφsum, hqpos, sum_bool_half, fin3Post_nonneg,
    fin3Post_sum, hset_ne, hval_ne⟩

end DisinformationAndPartition

/-! ### Sections 6 & 7: Participant-relative EMH, Fama hierarchy, and zero computation -/

section EfficientMarketHypothesis

variable {M Ω : Type*}

/-- **Participant-Relative Efficient Market Hypothesis**: none of the information in `useful`
available to $\Delta$ is pragmatically useful ($\Phi_\Delta(\mathcal{U}_\Delta; \Omega) = 0$). -/
def IsParticipantMarketEfficient [Fintype Ω] (useful : Finset M) (φ : M → ℝ) (p : M → Ω → ℝ)
    (q : Ω → ℝ) : Prop := subEnsemblePragmaticInfo useful φ p q = 0

/-- Definitional unfolding of `IsParticipantMarketEfficient`. -/
lemma isParticipantMarketEfficient_def [Fintype Ω] (useful : Finset M) (φ : M → ℝ)
    (p : M → Ω → ℝ) (q : Ω → ℝ) : IsParticipantMarketEfficient useful φ p q =
      (subEnsemblePragmaticInfo useful φ p q = 0) := by rfl

/-- Equivalence characterization of `IsParticipantMarketEfficient`. -/
@[simp, grind =] lemma isParticipantMarketEfficient_iff [Fintype Ω] (useful : Finset M)
    (φ : M → ℝ) (p : M → Ω → ℝ) (q : Ω → ℝ) :
    IsParticipantMarketEfficient useful φ p q ↔
      subEnsemblePragmaticInfo useful φ p q = 0 := by rfl

/-- **Fama-Hierarchy Monotonicity**: efficiency on `useful₂` implies efficiency on every subset
`useful₁ ⊆ useful₂`. -/
theorem IsParticipantMarketEfficient.mono [Fintype Ω] {useful₁ useful₂ : Finset M}
    {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    (hsub : useful₁ ⊆ useful₂) (hφ : ∀ m ∈ useful₂, 0 ≤ φ m)
    (hp : ∀ m ∈ useful₂, ∀ i, 0 ≤ p m i) (hq : ∀ i, 0 < q i)
    (hpSum : ∀ m ∈ useful₂, ∑ i, p m i = 1) (hqSum : ∑ i, q i = 1)
    (heff : IsParticipantMarketEfficient useful₂ φ p q) :
    IsParticipantMarketEfficient useful₁ φ p q := by
  rw [isParticipantMarketEfficient_iff] at heff ⊢
  exact le_antisymm ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ ↦ mul_nonneg (hφ m hm)
      (pragmaticInfo_nonneg (hp m hm) hq (hpSum m hm) hqSum)).trans_eq heff)
    (subEnsemblePragmaticInfo_nonneg _ (fun m hm ↦ hφ m (hsub hm)) (fun m hm ↦ hp m (hsub hm))
      hq (fun m hm ↦ hpSum m (hsub hm)) hqSum)

/-- **Zero-Total-Pragmatic-Information Sufficiency**: a market is efficient whenever total
ensemble pragmatic information vanishes. -/
theorem isParticipantMarketEfficient_of_ensemblePragmaticInfo_eq_zero [Fintype M] [Fintype Ω]
    (useful : Finset M) {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    (hφ : ∀ m, 0 ≤ φ m) (hp : ∀ m i, 0 ≤ p m i) (hq : ∀ i, 0 < q i)
    (hpSum : ∀ m, ∑ i, p m i = 1) (hqSum : ∑ i, q i = 1)
    (hzero : ensemblePragmaticInfo φ p q = 0) : IsParticipantMarketEfficient useful φ p q := by
  rw [isParticipantMarketEfficient_iff]
  exact le_antisymm ((subEnsemblePragmaticInfo_le_ensemblePragmaticInfo useful hφ hp hq hpSum
      hqSum).trans_eq hzero) (subEnsemblePragmaticInfo_nonneg useful (fun m _ ↦ hφ m)
      (fun m _ ↦ hp m) hq (fun m _ ↦ hpSum m) hqSum)

/-- **Message-by-Message Characterization of Market Efficiency**: efficiency holds iff every
message $m \in \mathcal{U}_\Delta$ with $\varphi_m \ne 0$ leaves the prior unchanged. -/
theorem isParticipantMarketEfficient_iff_forall_eq_prior [Fintype Ω] (useful : Finset M)
    {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    (hφ : ∀ m ∈ useful, 0 ≤ φ m) (hp : ∀ m ∈ useful, ∀ i, 0 ≤ p m i) (hq : ∀ i, 0 < q i)
    (hpSum : ∀ m ∈ useful, ∑ i, p m i = 1) (hqSum : ∑ i, q i = 1) :
    IsParticipantMarketEfficient useful φ p q ↔ ∀ m ∈ useful, φ m = 0 ∨ p m = q := by
  rw [isParticipantMarketEfficient_iff, subEnsemblePragmaticInfo_def,
    Finset.sum_eq_zero_iff_of_nonneg fun m hm ↦
      mul_nonneg (hφ m hm) (pragmaticInfo_nonneg (hp m hm) hq (hpSum m hm) hqSum)]
  exact forall₂_congr fun m hm ↦ by
    rw [mul_eq_zero, pragmaticInfo_eq_zero_iff (hp m hm) hq (hpSum m hm) hqSum]

/-- **Zero-Computation Consequence**: if $\mathbf{p}_m = \mathbf{q}$ for all $m \in \mathcal{M}$,
then $\Phi_\Delta(\mathcal{M}; \Omega) = 0$. -/
theorem ensemblePragmaticInfo_eq_zero_of_forall_eq_prior [Fintype M] [Fintype Ω] (φ : M → ℝ)
    {p : M → Ω → ℝ} {q : Ω → ℝ} (hignore : ∀ m, p m = q) :
    ensemblePragmaticInfo φ p q = 0 := by
  rw [ensemblePragmaticInfo_def]
  exact Finset.sum_eq_zero fun m _ ↦ by rw [hignore m, pragmaticInfo_self, mul_zero]

/-- **Zero-Computation Efficiency**: if $\mathbf{p}_m = \mathbf{q}$ for all
$m \in \mathcal{U}_\Delta$, the market is efficient with respect to $\Delta$. -/
theorem isParticipantMarketEfficient_of_forall_eq_prior [Fintype Ω] (useful : Finset M)
    (φ : M → ℝ) {p : M → Ω → ℝ} {q : Ω → ℝ} (hignore : ∀ m ∈ useful, p m = q) :
    IsParticipantMarketEfficient useful φ p q := by
  rw [isParticipantMarketEfficient_iff, subEnsemblePragmaticInfo_def]
  exact Finset.sum_eq_zero fun m hm ↦ by rw [hignore m hm, pragmaticInfo_self, mul_zero]

/-- **Length-Invariant Zero-Computation Limit**: if $\mathbf{p}_m = \mathbf{q}$ for all $m$,
$\Phi_\Delta$ and every `len : M → ℕ` stratum vanish regardless of `len`. -/
theorem ensemblePragmaticInfo_eq_zero_of_forall_eq_prior_regardless_of_len [Fintype M] [Fintype Ω]
    (φ : M → ℝ) {p : M → Ω → ℝ} {q : Ω → ℝ} (len : M → ℕ) (hignore : ∀ m, p m = q) :
    ensemblePragmaticInfo φ p q = 0 ∧
      ∀ k : ℕ, subEnsemblePragmaticInfo (Finset.univ.filter fun m ↦ len m = k) φ p q = 0 :=
  ⟨ensemblePragmaticInfo_eq_zero_of_forall_eq_prior φ hignore, fun _ ↦
    isParticipantMarketEfficient_of_forall_eq_prior _ φ fun m _ ↦ hignore m⟩

/-- **Strict Fama-Hierarchy Separation Witness**: on `Fin 3` and `Bool`, weak-form efficiency can
hold on `P₁.useful = {0}` while semi-strong/strong efficiency fails on `P₂.useful ⊃ P₁.useful`. -/
theorem exists_fin3_weak_efficient_not_strong :
    ∃ (φ : Fin 3 → ℝ) (q : Bool → ℝ) (p : Fin 3 → Bool → ℝ)
      (P₁ P₂ : MessageUtilityPartition (Fin 3)),
      (∀ m, 0 < φ m) ∧ ∑ m, φ m = 1 ∧ (∀ i, 0 < q i) ∧ ∑ i, q i = 1 ∧
      (∀ m i, 0 ≤ p m i) ∧ (∀ m, ∑ i, p m i = 1) ∧
      P₁.useful = {0} ∧ P₁.useful ⊂ P₂.useful ∧
      IsParticipantMarketEfficient P₁.useful φ p q ∧
      subEnsemblePragmaticInfo P₁.useful φ p q = 0 ∧
      0 < subEnsemblePragmaticInfo P₂.useful φ p q ∧
      ¬IsParticipantMarketEfficient P₂.useful φ p q := by
  let φ : Fin 3 → ℝ := fun _ ↦ 1 / 3; let q : Bool → ℝ := fun _ ↦ 1 / 2
  let P₁ := MessageUtilityPartition.ofDisjoint ∅ ({0} : Finset (Fin 3)) (by simp)
  let P₂ := MessageUtilityPartition.ofDisjoint ∅ ({0, 1} : Finset (Fin 3)) (by simp)
  have hqpos : ∀ i, 0 < q i := fun _ ↦ by norm_num
  have heff₁ : IsParticipantMarketEfficient P₁.useful φ fin3Post q :=
    isParticipantMarketEfficient_of_forall_eq_prior _ φ fun m hm ↦ by
      rw [show P₁.useful = {0} from rfl, Finset.mem_singleton] at hm; subst hm; rfl
  have hpos₂ : 0 < subEnsemblePragmaticInfo P₂.useful φ fin3Post q := by
    rw [show P₂.useful = ({0, 1} : Finset (Fin 3)) from rfl, subEnsemblePragmaticInfo_def,
      Finset.sum_pair (by decide), show fin3Post 0 = q from rfl, pragmaticInfo_self,
      mul_zero, zero_add]
    exact mul_pos (by norm_num) ((pragmaticInfo_pos_iff_ne (fin3Post_nonneg 1) hqpos
      (fin3Post_sum 1) sum_bool_half).mpr (fin3Post_ne_half (.inl rfl)))
  exact ⟨φ, q, fin3Post, P₁, P₂, fun _ ↦ by norm_num, by rw [Fin.sum_univ_three]; norm_num,
    hqpos, sum_bool_half, fin3Post_nonneg, fin3Post_sum, rfl, by decide, heff₁, heff₁, hpos₂,
    fun h ↦ hpos₂.ne' h⟩

/-- **Multi-Participant Heterogeneity**: on `Bool`, a market can be efficient for one participant
($\Phi_{\Delta_1} = 0$) while another extracts $1$ bit ($\Phi_{\Delta_2} = 1 > 0$). -/
theorem exists_bool_market_efficient_for_one_participant_and_not_another :
    ∃ (φ q : Bool → ℝ) (P : MessageUtilityPartition Bool) (p₁ p₂ : Bool → Bool → ℝ),
      (∀ m, 0 < φ m) ∧ ∑ m, φ m = 1 ∧ (∀ i, 0 < q i) ∧ ∑ i, q i = 1 ∧
      (∀ m i, 0 ≤ p₁ m i) ∧ (∀ m, ∑ i, p₁ m i = 1) ∧
      (∀ m i, 0 ≤ p₂ m i) ∧ (∀ m, ∑ i, p₂ m i = 1) ∧
      IsParticipantMarketEfficient P.useful φ p₁ q ∧
      subEnsemblePragmaticInfo P.useful φ p₂ q = 1 ∧
      0 < subEnsemblePragmaticInfo P.useful φ p₂ q ∧
      ¬IsParticipantMarketEfficient P.useful φ p₂ q := by
  let q : Bool → ℝ := fun _ ↦ 1 / 2
  let P := MessageUtilityPartition.ofDisjoint ∅ (Finset.univ : Finset Bool) (by simp)
  have hqpos : ∀ i, 0 < q i := fun _ ↦ by norm_num
  have hp₂_info : subEnsemblePragmaticInfo P.useful q unitDist q = 1 := by
    rw [show P.useful = Finset.univ from rfl, subEnsemblePragmaticInfo_def, Fintype.sum_bool,
      pragmaticInfo_unitDist true (hqpos true), pragmaticInfo_unitDist false (hqpos false)]
    dsimp only [q]
    rw [one_div, Real.logb_inv, Real.logb, div_self (Real.log_pos one_lt_two).ne']; norm_num
  refine ⟨q, q, P, (fun _ ↦ q), unitDist, hqpos, sum_bool_half, hqpos, sum_bool_half,
    fun _ _ ↦ by norm_num, fun _ ↦ sum_bool_half, unitDist_nonneg, sum_unitDist,
    isParticipantMarketEfficient_of_forall_eq_prior P.useful q fun _ _ ↦ rfl,
    hp₂_info, hp₂_info.symm ▸ zero_lt_one, ?_⟩
  rw [isParticipantMarketEfficient_iff, hp₂_info]; exact one_ne_zero

end EfficientMarketHypothesis

end Papers.arxiv_2403_12324

end
