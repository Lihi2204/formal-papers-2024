module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Khisti, M. Reza Ebrahimi, Hassan
   Dbouk, Arash Behboodi, Roland Memisevic, Christos Louizos, "Multi-Draft Speculative Sampling:
   Canonical Decomposition and Theoretical Limits", arXiv:2410.18234 (v2),
   https://arxiv.org/abs/2410.18234. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.SpeculativeSampling
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution

import Mathlib.Tactic.Ring

/-!
# Multi-Draft Speculative Sampling Definitions and Draft Models (`arXiv:2410.18234v2`)

This module formalizes the foundational token-selection definitions, index-selection
parameterizations, and joint draft models of Ashish Khisti, M. Reza Ebrahimi, Hassan Dbouk, Arash
Behboodi, Roland Memisevic, and Christos Louizos, *Multi-Draft Speculative Sampling: Canonical
Decomposition and Theoretical Limits* (`arXiv:2410.18234v2`):

1. **Single-draft speculative sampling** (Appendix A, Algorithm `\ref{alg}`): exact marginal
   preservation, total-variation acceptance rate `1 - finTvDist p q`, unit-acceptance equivalence
   `p = q`, and maximal diagonal coupling optimality.
2. **Multi-draft token selection and importance-weighted kernels** (Section 3, Problem
   `\ref{prb-1}` and Definition `\ref{def:IWS}`): target-preserving selection kernels
   `IsTargetPreservingKernel`, acceptance functional `selectionAcceptProb`, optimal value
   `optimalSelectionAcceptProb`, support-restricted kernels `IsImportanceWeightedKernel`, induced
   intermediate distribution `importanceMarginal`, two-step objective `importanceAcceptProb`, and
   canonical composition `composedSpeculativeKernel`.
3. **Index-selection correspondence and classical importance weights**: exact equivalence between
   support-restricted token kernels and index distributions over `Fin K`, together with classical
   self-normalized importance weights proportional to `q(x_i) / p(x_i)`.
4. **Joint draft models** (Section 3, Remark `\ref{rem:thm1_gen}`, Appendix B.1): i.i.d. product
   drafts `iidDraftDist` and heterogeneous product drafts `nonIidProductDraftDist` (built on
   `ProbabilityTheory.prodTypeDist`), plus sequential Plackett--Luce without-replacement draft
   sampling `withoutReplacementDraftDist`.

## Main declarations

* `Papers.«arxiv-2410.18234».singleDraftSpeculativeSampling_marginal_eq`,
  `Papers.«arxiv-2410.18234».singleDraftSpeculativeSampling_acceptRate_eq`,
  `Papers.«arxiv-2410.18234».singleDraftSpeculativeSampling_acceptRate_iff`,
  `Papers.«arxiv-2410.18234».singleDraftSpeculativeSampling_optimal_diag`.
* `Papers.«arxiv-2410.18234».IsSelectionKernel`,
  `Papers.«arxiv-2410.18234».IsTargetPreservingKernel`,
  `Papers.«arxiv-2410.18234».importanceMarginal`,
  `Papers.«arxiv-2410.18234».isProbDist_importanceMarginal`,
  `Papers.«arxiv-2410.18234».importanceAcceptProb`,
  `Papers.«arxiv-2410.18234».selectionAcceptProb`,
  `Papers.«arxiv-2410.18234».IsImportanceWeightedKernel`,
  `Papers.«arxiv-2410.18234».composedSpeculativeKernel`,
  `Papers.«arxiv-2410.18234».optimalSelectionAcceptProb`.
* `Papers.«arxiv-2410.18234».indexWeightsToTokenKernel`,
  `Papers.«arxiv-2410.18234».isImportanceWeightedKernel_indexWeights`,
  `Papers.«arxiv-2410.18234».exists_indexWeights_eq_importanceWeighted`,
  `Papers.«arxiv-2410.18234».classicalImportanceIndexWeights`,
  `Papers.«arxiv-2410.18234».isProbDist_classicalImportanceIndexWeights`.
* `Papers.«arxiv-2410.18234».iidDraftDist`,
  `Papers.«arxiv-2410.18234».isProbDist_iidDraftDist`,
  `Papers.«arxiv-2410.18234».sum_iidDraftDist_filter_eq_pow`,
  `Papers.«arxiv-2410.18234».nonIidProductDraftDist`,
  `Papers.«arxiv-2410.18234».isProbDist_nonIidProductDraftDist`,
  `Papers.«arxiv-2410.18234».withoutReplacementDraftDist`,
  `Papers.«arxiv-2410.18234».isProbDist_withoutReplacementDraftDist`.

## Source correspondence

* `appendix/speculative.tex` (`\label{alg}`, lines 13--39):
  single-draft speculative sampling correctness and acceptance rate.
* `iclr2025.tex` (`\label{prb-1}`, `\label{def:IWS}`,
  `\label{rem:thm1_gen}`, lines 171--231) and
  `appendix/thm1_proof.tex` (`\label{thm:scheme-noniid}`,
  lines 1--116): multi-draft selection rules, importance-weighted kernels, and joint draft models.
-/

@[expose] public section

open scoped BigOperators

namespace ProbabilityTheory

section SpeculativeKernelCompat

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Single-draft speculative sampling Markov transition kernel from proposal `p` to target `q`. -/
noncomputable def speculativeKernel (p q : Ω → ℝ) (y z : Ω) : ℝ :=
  (if z = y then speculativeAcceptProb p q y else 0) +
    (1 - speculativeAcceptProb p q y) * speculativeResidualDist p q z

@[simp, grind =]
lemma speculativeKernel_apply (p q : Ω → ℝ) (y z : Ω) :
    speculativeKernel p q y z =
      (if z = y then speculativeAcceptProb p q y else 0) +
        (1 - speculativeAcceptProb p q y) * speculativeResidualDist p q z :=
  rfl

private lemma speculativeKernel_nonneg {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (y z : Ω) : 0 ≤ speculativeKernel p q y z := by
  rw [speculativeKernel_apply]
  refine add_nonneg ?_ (mul_nonneg (sub_nonneg.2 (speculativeAcceptProb_le_one p q y))
    (speculativeResidualDist_nonneg hp hq z))
  split_ifs
  · exact speculativeAcceptProb_nonneg hp.nonneg hq.nonneg y
  · exact le_rfl

/-- On the diagonal `z = y`, `speculativeKernel p q y y` equals `speculativeAcceptProb p q y`. -/
lemma speculativeKernel_diag_eq_speculativeAcceptProb {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (y : Ω) :
    speculativeKernel p q y y = speculativeAcceptProb p q y := by
  rw [speculativeKernel_apply, ite_eq_left rfl]
  rcases le_or_gt (p y) (q y) with hpq | hqp
  · rw [speculativeAcceptProb_eq_one_of_le (hp.nonneg y) hpq]
    ring
  · rw [speculativeResidualDist_eq_zero_of_lt hp hq hqp]
    ring

/-- Every row of `speculativeKernel p q` is a probability distribution on `Ω`. -/
lemma isProbDist_speculativeKernel {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (y : Ω) : IsProbDist (speculativeKernel p q y) := by
  have hres := isProbDist_speculativeResidualDist hp hq
  rw [isProbDist_iff]
  refine ⟨speculativeKernel_nonneg hp hq y, ?_⟩
  simp_rw [speculativeKernel_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← Finset.mul_sum, hres.sum_eq_one, mul_one]
  ring

/-- Pushing proposal `p` forward through `speculativeKernel p q` recovers the target distribution
`q` identically. -/
theorem sum_mul_speculativeKernel_eq {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (z : Ω) : ∑ y : Ω, p y * speculativeKernel p q y z = q z := by
  have hmul : ∀ y : Ω, p y * speculativeKernel p q y z =
      (if y = z then min (p z) (q z) else 0) +
        (p y - min (p y) (q y)) * speculativeResidualDist p q z := fun y ↦ by
    rw [speculativeKernel_apply, mul_add]
    congr 1
    · by_cases hyz : y = z
      · subst hyz
        simp only [ite_true]
        exact mul_speculativeAcceptProb_eq_min (hp.nonneg y) (hq.nonneg y)
      · simp only [Ne.symm hyz, hyz, ite_false, mul_zero]
    · have hsub : p y * (1 - speculativeAcceptProb p q y) = p y - min (p y) (q y) := by
        rw [mul_sub, mul_one, mul_speculativeAcceptProb_eq_min (hp.nonneg y) (hq.nonneg y)]
      rw [← mul_assoc, hsub]
  simp_rw [hmul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.sum_mul, Finset.sum_sub_distrib, hp.sum_eq_one]
  rw [← speculativeResidualMass_apply,
    speculativeResidualMass_mul_speculativeResidualDist p hq z, add_sub_cancel]

private theorem sum_diag_speculativeKernel_eq_speculativeAcceptRate {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    ∑ y : Ω, p y * speculativeKernel p q y y = ∑ y : Ω, p y * speculativeAcceptProb p q y := by
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [speculativeKernel_diag_eq_speculativeAcceptProb hp hq y]

omit [DecidableEq Ω] in
private theorem sum_diag_le_speculativeAcceptRate {p q : Ω → ℝ} (hp : IsProbDist p)
    (hq : IsProbDist q) {M : Ω → Ω → ℝ} (hM_row : ∀ y, IsProbDist (M y))
    (hM_marg : ∀ z, ∑ y : Ω, p y * M y z = q z) :
    ∑ y : Ω, p y * M y y ≤ ∑ y : Ω, p y * speculativeAcceptProb p q y := by
  rw [speculativeAcceptRate_eq_sum_min hp hq]
  refine Finset.sum_le_sum fun y _ ↦ le_min ?_ ?_
  · exact mul_le_of_le_one_right (hp.nonneg y) ((hM_row y).le_one y)
  · rw [← hM_marg y]
    exact Finset.single_le_sum (fun x _ ↦ mul_nonneg (hp.nonneg x) ((hM_row x).nonneg y))
      (Finset.mem_univ y)

end SpeculativeKernelCompat

end ProbabilityTheory

namespace Papers.arxiv_2410_18234

open ProbabilityTheory

/-! ### Single-draft speculative sampling (Appendix A, Algorithm 1) -/

section SingleDraftAlgorithm

variable {Ω : Type*} [Fintype Ω]

/-- Single-draft speculative sampling (`speculativeKernel p q`) produces valid conditional
distributions on `Ω` and preserves the target distribution `q` identically whenever `p` and `q`
are probability distributions. -/
theorem singleDraftSpeculativeSampling_marginal_eq [DecidableEq Ω]
    {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    (∀ x : Ω, IsProbDist (speculativeKernel p q x)) ∧
      (∀ z : Ω, ∑ x : Ω, p x * speculativeKernel p q x z = q z) :=
  ⟨isProbDist_speculativeKernel hp hq, sum_mul_speculativeKernel_eq hp hq⟩

/-- The acceptance probability of single-draft speculative sampling equals both
`∑ x, min (p x) (q x)` and `1 - finTvDist p q`. -/
theorem singleDraftSpeculativeSampling_acceptRate_eq
    {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    (∑ x : Ω, p x * speculativeAcceptProb p q x = ∑ x : Ω, min (p x) (q x)) ∧
      (∑ x : Ω, p x * speculativeAcceptProb p q x = 1 - finTvDist p q) :=
  ⟨speculativeAcceptRate_eq_sum_min hp hq, speculativeAcceptRate_eq_one_sub_finTvDist hp hq⟩

/-- Single-draft speculative sampling achieves acceptance probability `1` if and only if the
proposal and target distributions coincide (`p = q`). -/
theorem singleDraftSpeculativeSampling_acceptRate_iff
    {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    (∑ x : Ω, p x * speculativeAcceptProb p q x = 1) ↔ p = q :=
  speculativeAcceptRate_eq_one_iff hp hq

/-- Among all Markov transition kernels `M` pushing `p` forward to `q`, `speculativeKernel p q`
maximizes the state-retention probability `∑ y, p y * M y y`. -/
theorem singleDraftSpeculativeSampling_optimal_diag [DecidableEq Ω]
    {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {M : Ω → Ω → ℝ} (hM_row : ∀ y, IsProbDist (M y))
    (hM_marg : ∀ z, ∑ y : Ω, p y * M y z = q z) :
    ∑ y : Ω, p y * M y y ≤ ∑ y : Ω, p y * speculativeKernel p q y y := by
  rw [sum_diag_speculativeKernel_eq_speculativeAcceptRate hp hq]
  exact sum_diag_le_speculativeAcceptRate hp hq hM_row hM_marg

end SingleDraftAlgorithm

/-! ### Multi-draft selection rules and importance-weighted kernels -/

section MultiDraftDefs

variable {Ω : Type*} [Fintype Ω]

/-- A multi-draft selection kernel on alphabet `Ω` with `K` drafts assigns a probability
distribution `P x` on `Ω` to every candidate tuple `x : Fin K → Ω`. -/
def IsSelectionKernel {K : ℕ} (P : (Fin K → Ω) → Ω → ℝ) : Prop :=
  ∀ x : Fin K → Ω, IsProbDist (P x)

lemma isSelectionKernel_def {K : ℕ} (P : (Fin K → Ω) → Ω → ℝ) :
    IsSelectionKernel P = (∀ x : Fin K → Ω, IsProbDist (P x)) :=
  rfl

@[simp, grind =]
lemma isSelectionKernel_iff {K : ℕ} (P : (Fin K → Ω) → Ω → ℝ) :
    IsSelectionKernel P ↔ ∀ x : Fin K → Ω, IsProbDist (P x) :=
  Iff.rfl

/-- A selection kernel `P` is target-preserving for joint draft distribution `pJoint` and target
distribution `q` when pushing `pJoint` forward through `P` yields `q`. -/
def IsTargetPreservingKernel {K : ℕ} (pJoint : (Fin K → Ω) → ℝ) (q : Ω → ℝ)
    (P : (Fin K → Ω) → Ω → ℝ) : Prop :=
  IsSelectionKernel P ∧ ∀ z : Ω, ∑ x : Fin K → Ω, pJoint x * P x z = q z

lemma isTargetPreservingKernel_def {K : ℕ} (pJoint : (Fin K → Ω) → ℝ) (q : Ω → ℝ)
    (P : (Fin K → Ω) → Ω → ℝ) :
    IsTargetPreservingKernel pJoint q P =
      (IsSelectionKernel P ∧ ∀ z : Ω, ∑ x : Fin K → Ω, pJoint x * P x z = q z) :=
  rfl

@[simp, grind =]
lemma isTargetPreservingKernel_iff {K : ℕ} (pJoint : (Fin K → Ω) → ℝ) (q : Ω → ℝ)
    (P : (Fin K → Ω) → Ω → ℝ) :
    IsTargetPreservingKernel pJoint q P ↔
      IsSelectionKernel P ∧ ∀ z : Ω, ∑ x : Fin K → Ω, pJoint x * P x z = q z :=
  Iff.rfl

/-- Intermediate token distribution `p_I(y) = ∑ x, pJoint x * β x y` induced by a selection kernel
`β` under `pJoint`. -/
noncomputable def importanceMarginal {K : ℕ}
    (pJoint : (Fin K → Ω) → ℝ) (β : (Fin K → Ω) → Ω → ℝ) (y : Ω) : ℝ :=
  ∑ x : Fin K → Ω, pJoint x * β x y

lemma importanceMarginal_def {K : ℕ} (pJoint : (Fin K → Ω) → ℝ) (β : (Fin K → Ω) → Ω → ℝ) :
    importanceMarginal pJoint β = fun y ↦ ∑ x : Fin K → Ω, pJoint x * β x y :=
  rfl

@[simp, grind =]
lemma importanceMarginal_apply {K : ℕ}
    (pJoint : (Fin K → Ω) → ℝ) (β : (Fin K → Ω) → Ω → ℝ) (y : Ω) :
    importanceMarginal pJoint β y = ∑ x : Fin K → Ω, pJoint x * β x y :=
  rfl

/-- The intermediate distribution `importanceMarginal pJoint β` induced by any selection kernel `β`
under a probability distribution `pJoint` is a probability distribution on `Ω`. -/
lemma isProbDist_importanceMarginal {K : ℕ} {pJoint : (Fin K → Ω) → ℝ}
    (hp : IsProbDist pJoint) {β : (Fin K → Ω) → Ω → ℝ} (hβ : IsSelectionKernel β) :
    IsProbDist (importanceMarginal pJoint β) := by
  rw [isProbDist_iff]
  refine ⟨fun y ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x) ((hβ x).nonneg y), ?_⟩
  simp_rw [importanceMarginal_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, (hβ _).sum_eq_one, mul_one, hp.sum_eq_one]

/-- Two-step speculative acceptance functional `∑ y, min (q y) (importanceMarginal pJoint β y)`
associated with a step-1 selection kernel `β`. -/
noncomputable def importanceAcceptProb {K : ℕ}
    (pJoint : (Fin K → Ω) → ℝ) (q : Ω → ℝ) (β : (Fin K → Ω) → Ω → ℝ) : ℝ :=
  ∑ y : Ω, min (q y) (importanceMarginal pJoint β y)

lemma importanceAcceptProb_def {K : ℕ}
    (pJoint : (Fin K → Ω) → ℝ) (q : Ω → ℝ) (β : (Fin K → Ω) → Ω → ℝ) :
    importanceAcceptProb pJoint q β = ∑ y : Ω, min (q y) (importanceMarginal pJoint β y) :=
  rfl

@[simp, grind =]
lemma importanceAcceptProb_apply {K : ℕ}
    (pJoint : (Fin K → Ω) → ℝ) (q : Ω → ℝ) (β : (Fin K → Ω) → Ω → ℝ) :
    importanceAcceptProb pJoint q β = ∑ y : Ω, min (q y) (importanceMarginal pJoint β y) :=
  rfl

/-- For any target probability distribution `q`, `importanceAcceptProb pJoint q β ≤ 1`. -/
lemma importanceAcceptProb_le_one {K : ℕ} (pJoint : (Fin K → Ω) → ℝ) {q : Ω → ℝ}
    (hq : IsProbDist q) (β : (Fin K → Ω) → Ω → ℝ) :
    importanceAcceptProb pJoint q β ≤ 1 := by
  rw [importanceAcceptProb_apply]
  exact (Finset.sum_le_sum fun y _ ↦ min_le_left _ _).trans_eq hq.sum_eq_one

variable [DecidableEq Ω]

/-- Acceptance probability `Pr(Z ∈ {X_1, ..., X_K})` of a selection kernel `P` under joint draft
distribution `pJoint`. -/
noncomputable def selectionAcceptProb {K : ℕ}
    (pJoint : (Fin K → Ω) → ℝ) (P : (Fin K → Ω) → Ω → ℝ) : ℝ :=
  ∑ x : Fin K → Ω, ∑ y ∈ Finset.univ.image x, pJoint x * P x y

lemma selectionAcceptProb_def {K : ℕ}
    (pJoint : (Fin K → Ω) → ℝ) (P : (Fin K → Ω) → Ω → ℝ) :
    selectionAcceptProb pJoint P =
      ∑ x : Fin K → Ω, ∑ y ∈ Finset.univ.image x, pJoint x * P x y :=
  rfl

@[simp, grind =]
lemma selectionAcceptProb_apply {K : ℕ}
    (pJoint : (Fin K → Ω) → ℝ) (P : (Fin K → Ω) → Ω → ℝ) :
    selectionAcceptProb pJoint P =
      ∑ x : Fin K → Ω, ∑ y ∈ Finset.univ.image x, pJoint x * P x y :=
  rfl

/-- A selection kernel `β : (Fin K → Ω) → Ω → ℝ` is support-restricted (an importance-weighted
sampling kernel) if `β x y = 0` whenever `y ∉ Finset.univ.image x`. -/
def IsImportanceWeightedKernel {K : ℕ} (β : (Fin K → Ω) → Ω → ℝ) : Prop :=
  IsSelectionKernel β ∧ ∀ (x : Fin K → Ω) (y : Ω), y ∉ Finset.univ.image x → β x y = 0

lemma isImportanceWeightedKernel_def {K : ℕ} (β : (Fin K → Ω) → Ω → ℝ) :
    IsImportanceWeightedKernel β =
      (IsSelectionKernel β ∧ ∀ (x : Fin K → Ω) (y : Ω), y ∉ Finset.univ.image x → β x y = 0) :=
  rfl

@[simp, grind =]
lemma isImportanceWeightedKernel_iff {K : ℕ} (β : (Fin K → Ω) → Ω → ℝ) :
    IsImportanceWeightedKernel β ↔
      IsSelectionKernel β ∧ ∀ (x : Fin K → Ω) (y : Ω), y ∉ Finset.univ.image x → β x y = 0 :=
  Iff.rfl

/-- Canonical two-step composition: first select an intermediate token `y` using `β x`, then apply
single-draft speculative sampling from `importanceMarginal pJoint β` toward `q`. -/
noncomputable def composedSpeculativeKernel {K : ℕ}
    (pJoint : (Fin K → Ω) → ℝ) (q : Ω → ℝ) (β : (Fin K → Ω) → Ω → ℝ)
    (x : Fin K → Ω) (z : Ω) : ℝ :=
  ∑ y : Ω, β x y * speculativeKernel (importanceMarginal pJoint β) q y z

lemma composedSpeculativeKernel_def {K : ℕ}
    (pJoint : (Fin K → Ω) → ℝ) (q : Ω → ℝ) (β : (Fin K → Ω) → Ω → ℝ) :
    composedSpeculativeKernel pJoint q β = fun x z ↦
      ∑ y : Ω, β x y * speculativeKernel (importanceMarginal pJoint β) q y z :=
  rfl

@[simp, grind =]
lemma composedSpeculativeKernel_apply {K : ℕ}
    (pJoint : (Fin K → Ω) → ℝ) (q : Ω → ℝ) (β : (Fin K → Ω) → Ω → ℝ)
    (x : Fin K → Ω) (z : Ω) :
    composedSpeculativeKernel pJoint q β x z =
      ∑ y : Ω, β x y * speculativeKernel (importanceMarginal pJoint β) q y z :=
  rfl

/-- Optimal acceptance probability `P⋆(acc)` over all target-preserving multi-draft selection
kernels for `(pJoint, q)`. -/
noncomputable def optimalSelectionAcceptProb {K : ℕ}
    (pJoint : (Fin K → Ω) → ℝ) (q : Ω → ℝ) : ℝ :=
  sSup (selectionAcceptProb pJoint '' {P | IsTargetPreservingKernel pJoint q P})

lemma optimalSelectionAcceptProb_def {K : ℕ}
    (pJoint : (Fin K → Ω) → ℝ) (q : Ω → ℝ) :
    optimalSelectionAcceptProb pJoint q =
      sSup (selectionAcceptProb pJoint '' {P | IsTargetPreservingKernel pJoint q P}) :=
  rfl

end MultiDraftDefs

/-! ### Index-selection parameterization and classical importance weights -/

section IndexParameterization

/-- Token-level selection kernel induced by index-selection weights
`w : (Fin K → Ω) → Fin K → ℝ` via `β(x, y) = ∑ i : Fin K, 1_{x_i = y} w(x, i)`. -/
def indexWeightsToTokenKernel {Ω : Type*} [DecidableEq Ω] {K : ℕ}
    (w : (Fin K → Ω) → Fin K → ℝ) (x : Fin K → Ω) (y : Ω) : ℝ :=
  ∑ i : Fin K, if x i = y then w x i else 0

lemma indexWeightsToTokenKernel_def {Ω : Type*} [DecidableEq Ω] {K : ℕ}
    (w : (Fin K → Ω) → Fin K → ℝ) :
    indexWeightsToTokenKernel w = fun x y ↦ ∑ i : Fin K, if x i = y then w x i else 0 :=
  rfl

@[simp, grind =]
lemma indexWeightsToTokenKernel_apply {Ω : Type*} [DecidableEq Ω] {K : ℕ}
    (w : (Fin K → Ω) → Fin K → ℝ) (x : Fin K → Ω) (y : Ω) :
    indexWeightsToTokenKernel w x y = ∑ i : Fin K, if x i = y then w x i else 0 :=
  rfl

/-- Any index-selection kernel `w` whose rows are probability distributions on `Fin K` induces a
support-restricted (importance-weighted) token-selection kernel `indexWeightsToTokenKernel w`. -/
theorem isImportanceWeightedKernel_indexWeights {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {K : ℕ}
    {w : (Fin K → Ω) → Fin K → ℝ} (hw : ∀ x : Fin K → Ω, IsProbDist (w x)) :
    IsImportanceWeightedKernel (indexWeightsToTokenKernel w) := by
  refine ⟨fun x ↦ isProbDist_iff.mpr ⟨fun y ↦ ?_, ?_⟩, fun x y hy ↦ ?_⟩
  · rw [indexWeightsToTokenKernel_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    split_ifs
    · exact (hw x).nonneg i
    · exact le_rfl
  · simp_rw [indexWeightsToTokenKernel_apply]
    rw [Finset.sum_comm]
    have hsingle : ∀ i : Fin K, (∑ y : Ω, if x i = y then w x i else 0) = w x i := fun i ↦ by
      rw [Finset.sum_eq_single (x i)]
      · simp
      · intro y _ hyi
        exact ite_eq_right hyi.symm
      · intro hi
        exact False.elim (hi (Finset.mem_univ (x i)))
    simp_rw [hsingle]
    exact (hw x).sum_eq_one
  · rw [indexWeightsToTokenKernel_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : x i ≠ y := fun h ↦ hy (h ▸ Finset.mem_image_of_mem x (Finset.mem_univ i))
    exact ite_eq_right hne

/-- Conversely, every support-restricted token-selection kernel `β` arises by pushing forward an
index-selection distribution `w` over `Fin K`. -/
theorem exists_indexWeights_eq_importanceWeighted {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {K : ℕ}
    {β : (Fin K → Ω) → Ω → ℝ} (hβ : IsImportanceWeightedKernel β) :
    ∃ w : (Fin K → Ω) → Fin K → ℝ,
      (∀ x : Fin K → Ω, IsProbDist (w x)) ∧ indexWeightsToTokenKernel w = β := by
  let mult : (Fin K → Ω) → Ω → ℕ := fun x y ↦
    (Finset.univ.filter fun i : Fin K ↦ x i = y).card
  let w : (Fin K → Ω) → Fin K → ℝ := fun x i ↦
    β x (x i) / (mult x (x i) : ℝ)
  have hw_prob : ∀ x : Fin K → Ω, IsProbDist (w x) := fun x ↦ by
    refine isProbDist_iff.mpr ⟨fun i ↦ div_nonneg ((hβ.1 x).nonneg (x i)) (Nat.cast_nonneg _), ?_⟩
    have hfiber :
        (∑ i : Fin K, β x (x i) / (mult x (x i) : ℝ)) =
          ∑ y ∈ Finset.univ.image x,
            ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ x i = y),
              β x (x i) / (mult x (x i) : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i))
        (fun i ↦ β x (x i) / (mult x (x i) : ℝ))).symm
    change (∑ i : Fin K, β x (x i) / (mult x (x i) : ℝ)) = 1
    rw [hfiber]
    have hterm : ∀ y ∈ Finset.univ.image x,
        (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ x i = y),
          β x (x i) / (mult x (x i) : ℝ)) = β x y := by
      intro y hy
      rcases Finset.mem_image.1 hy with ⟨i₀, _, rfl⟩
      have hpos : 0 < mult x (x i₀) :=
        Finset.card_pos.2 ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ i₀, rfl⟩⟩
      have hne : (mult x (x i₀) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
      have hcongr :
          (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ x i = x i₀),
            β x (x i) / (mult x (x i) : ℝ)) =
            ∑ _ ∈ Finset.univ.filter (fun i : Fin K ↦ x i = x i₀),
              β x (x i₀) / (mult x (x i₀) : ℝ) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.1 hi).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      change (mult x (x i₀) : ℝ) * (β x (x i₀) / (mult x (x i₀) : ℝ)) = β x (x i₀)
      exact mul_div_cancel₀ _ hne
    rw [Finset.sum_congr rfl hterm]
    have hsub : ∀ z ∈ Finset.univ, z ∉ Finset.univ.image x → β x z = 0 := fun z _ hz ↦
      hβ.2 x z hz
    rw [Finset.sum_subset (Finset.subset_univ _) hsub]
    exact (hβ.1 x).sum_eq_one
  refine ⟨w, hw_prob, funext fun x ↦ funext fun y ↦ ?_⟩
  rw [indexWeightsToTokenKernel_apply]
  by_cases hy : y ∈ Finset.univ.image x
  · rcases Finset.mem_image.1 hy with ⟨i₀, _, rfl⟩
    have hpos : 0 < mult x (x i₀) :=
      Finset.card_pos.2 ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ i₀, rfl⟩⟩
    have hne : (mult x (x i₀) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
    rw [← Finset.sum_filter]
    have hcongr :
        (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ x i = x i₀), w x i) =
          ∑ _ ∈ Finset.univ.filter (fun i : Fin K ↦ x i = x i₀),
            β x (x i₀) / (mult x (x i₀) : ℝ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      dsimp only [w]
      rw [(Finset.mem_filter.1 hi).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    change (mult x (x i₀) : ℝ) * (β x (x i₀) / (mult x (x i₀) : ℝ)) = β x (x i₀)
    exact mul_div_cancel₀ _ hne
  · rw [hβ.2 x y hy]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : x i ≠ y := fun h ↦ hy (h ▸ Finset.mem_image_of_mem x (Finset.mem_univ i))
    exact ite_eq_right hne

/-- Classical self-normalized importance sampling index weights proportional to `q(x_i) / p(x_i)`
(defaulting to uniform `1 / K` when all candidate weights vanish). -/
noncomputable def classicalImportanceIndexWeights {Ω : Type*} {K : ℕ}
    (p q : Ω → ℝ) (x : Fin K → Ω) (i : Fin K) : ℝ :=
  let denom : ℝ := ∑ j : Fin K, q (x j) / p (x j)
  if denom = 0 then (1 : ℝ) / (K : ℝ) else (q (x i) / p (x i)) / denom

lemma classicalImportanceIndexWeights_def {Ω : Type*} {K : ℕ} (p q : Ω → ℝ) :
    classicalImportanceIndexWeights p q = fun x i ↦
      let denom : ℝ := ∑ j : Fin K, q (x j) / p (x j)
      if denom = 0 then (1 : ℝ) / (K : ℝ) else (q (x i) / p (x i)) / denom :=
  rfl

@[simp, grind =]
lemma classicalImportanceIndexWeights_apply {Ω : Type*} {K : ℕ}
    (p q : Ω → ℝ) (x : Fin K → Ω) (i : Fin K) :
    classicalImportanceIndexWeights p q x i =
      let denom : ℝ := ∑ j : Fin K, q (x j) / p (x j)
      if denom = 0 then (1 : ℝ) / (K : ℝ) else (q (x i) / p (x i)) / denom :=
  rfl

/-- Whenever `p` and `q` are nonnegative and `K ≥ 1`, `classicalImportanceIndexWeights p q` defines
a valid probability distribution on `Fin K` for every draft tuple `x`. -/
theorem isProbDist_classicalImportanceIndexWeights {Ω : Type*} {K : ℕ} [NeZero K]
    {p q : Ω → ℝ} (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y) (x : Fin K → Ω) :
    IsProbDist (classicalImportanceIndexWeights p q x) := by
  let denom : ℝ := ∑ j : Fin K, q (x j) / p (x j)
  have hdenom : 0 ≤ denom := Finset.sum_nonneg fun j _ ↦ div_nonneg (hq (x j)) (hp (x j))
  refine isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · rw [classicalImportanceIndexWeights_apply]
    change 0 ≤ if denom = 0 then (1 : ℝ) / (K : ℝ) else (q (x i) / p (x i)) / denom
    split_ifs
    · positivity
    · exact div_nonneg (div_nonneg (hq (x i)) (hp (x i))) hdenom
  · simp_rw [classicalImportanceIndexWeights_apply]
    change (∑ i : Fin K,
      if denom = 0 then (1 : ℝ) / (K : ℝ) else (q (x i) / p (x i)) / denom) = 1
    split_ifs with h0
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel]
      exact Nat.cast_ne_zero.2 (NeZero.ne K)
    · rw [← Finset.sum_div]
      exact div_self h0

end IndexParameterization

/-! ### Joint draft distributions (i.i.d., independent non-identical, without-replacement) -/

section DraftModels

/-- Independent identically distributed `K`-draft proposal distribution `∏ i : Fin K, p (x i)` on
`Fin K → Ω`, defined via `ProbabilityTheory.prodTypeDist`. -/
def iidDraftDist {Ω : Type*} (K : ℕ) (p : Ω → ℝ) (x : Fin K → Ω) : ℝ :=
  prodTypeDist (fun _ : Fin K ↦ p) x

lemma iidDraftDist_def {Ω : Type*} (K : ℕ) (p : Ω → ℝ) :
    iidDraftDist K p = prodTypeDist (fun _ : Fin K ↦ p) :=
  rfl

@[simp, grind =]
lemma iidDraftDist_apply {Ω : Type*} (K : ℕ) (p : Ω → ℝ) (x : Fin K → Ω) :
    iidDraftDist K p x = ∏ i : Fin K, p (x i) :=
  rfl

/-- When `p` is a probability distribution on `Ω`, `iidDraftDist K p` is a probability distribution
on `Fin K → Ω`. -/
lemma isProbDist_iidDraftDist {Ω : Type*} [Fintype Ω] (K : ℕ) {p : Ω → ℝ} (hp : IsProbDist p) :
    IsProbDist (iidDraftDist K p) :=
  isProbDist_prodTypeDist fun _ ↦ hp

/-- The probability under `iidDraftDist K p` that all `K` draft tokens belong to `S ⊆ Ω` equals
`(∑ s ∈ S, p s) ^ K`. -/
lemma sum_iidDraftDist_filter_eq_pow {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (K : ℕ) (p : Ω → ℝ) (S : Finset Ω) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin K → Ω ↦ ∀ i, x i ∈ S), iidDraftDist K p x =
      (∑ s ∈ S, p s) ^ K := by
  have hS : ∑ s ∈ S, p s = ∑ s : ↥S, p s.1 := (Finset.sum_coe_sort S p).symm
  rw [hS, Fintype.sum_pow (fun s : ↥S ↦ p s.1) K]
  symm
  refine Finset.sum_bij (fun (x : Fin K → ↥S) _ i ↦ (x i).1)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ (x i).2⟩)
    (fun x₁ x₂ _ _ h ↦ funext fun i ↦ Subtype.ext (congr_fun h i))
    (fun y hy ↦ ⟨fun i ↦ ⟨y i, (Finset.mem_filter.mp hy).2 i⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Independent non-identical `K`-draft product distribution `∏ i : Fin K, pVec i (x i)` on
`Fin K → Ω`, defined via `ProbabilityTheory.prodTypeDist`. -/
def nonIidProductDraftDist {Ω : Type*} {K : ℕ} (pVec : Fin K → Ω → ℝ) (x : Fin K → Ω) : ℝ :=
  prodTypeDist pVec x

lemma nonIidProductDraftDist_def {Ω : Type*} {K : ℕ} (pVec : Fin K → Ω → ℝ) :
    nonIidProductDraftDist pVec = prodTypeDist pVec :=
  rfl

@[simp, grind =]
lemma nonIidProductDraftDist_apply {Ω : Type*} {K : ℕ} (pVec : Fin K → Ω → ℝ) (x : Fin K → Ω) :
    nonIidProductDraftDist pVec x = ∏ i : Fin K, pVec i (x i) :=
  rfl

/-- When each coordinate draft distribution `pVec i` is a probability distribution on `Ω`,
`nonIidProductDraftDist pVec` is a probability distribution on `Fin K → Ω`. -/
lemma isProbDist_nonIidProductDraftDist {Ω : Type*} [Fintype Ω] {K : ℕ}
    {pVec : Fin K → Ω → ℝ} (hp : ∀ i : Fin K, IsProbDist (pVec i)) :
    IsProbDist (nonIidProductDraftDist pVec) :=
  isProbDist_prodTypeDist hp

/-- Sequential Plackett--Luce without-replacement `K`-draft distribution from base distribution `p`
on `Ω` (supported on injective tuples `x : Fin K → Ω`). -/
noncomputable def withoutReplacementDraftDist {Ω : Type*} [DecidableEq Ω]
    (K : ℕ) (p : Ω → ℝ) (x : Fin K → Ω) : ℝ :=
  if Function.Injective x then
    ∏ r : Fin K, p (x r) / (1 - ∑ j : Fin K, if j < r then p (x j) else 0)
  else 0

lemma withoutReplacementDraftDist_def {Ω : Type*} [DecidableEq Ω] (K : ℕ) (p : Ω → ℝ) :
    withoutReplacementDraftDist K p = fun x ↦
      if Function.Injective x then
        ∏ r : Fin K, p (x r) / (1 - ∑ j : Fin K, if j < r then p (x j) else 0)
      else 0 :=
  rfl

@[simp, grind =]
lemma withoutReplacementDraftDist_apply {Ω : Type*} [DecidableEq Ω]
    (K : ℕ) (p : Ω → ℝ) (x : Fin K → Ω) :
    withoutReplacementDraftDist K p x =
      if Function.Injective x then
        ∏ r : Fin K, p (x r) / (1 - ∑ j : Fin K, if j < r then p (x j) else 0)
      else 0 :=
  rfl

private lemma withoutReplacementDraftDist_succ_row_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (K : ℕ) (hK : K + 1 ≤ Fintype.card Ω)
    {p : Ω → ℝ} (hp : IsProbDist p) (hp_pos : ∀ y : Ω, 0 < p y) (y : Fin K → Ω) :
    (∑ z : Ω, withoutReplacementDraftDist (K + 1) p (Fin.snoc y z)) =
      withoutReplacementDraftDist K p y := by
  by_cases hy : Function.Injective y
  · have hinj_iff : ∀ z : Ω, Function.Injective (Fin.snoc y z) ↔ z ∉ Finset.univ.image y := by
      intro z
      constructor
      · intro hsnoc him
        rcases Finset.mem_image.1 him with ⟨i, _, rfl⟩
        exact (Fin.castSucc_lt_last i).ne (hsnoc (by simp))
      · intro hz a b hab
        induction a using Fin.lastCases with
        | cast i =>
          induction b using Fin.lastCases with
          | cast j =>
            simp only [Fin.snoc_castSucc] at hab
            exact congrArg Fin.castSucc (hy hab)
          | last =>
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab
            exact False.elim (hz (hab ▸ Finset.mem_image_of_mem y (Finset.mem_univ i)))
        | last =>
          induction b using Fin.lastCases with
          | cast j =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact False.elim (hz (hab.symm ▸ Finset.mem_image_of_mem y (Finset.mem_univ j)))
          | last => rfl
    have hstep : ∀ z : Ω,
        withoutReplacementDraftDist (K + 1) p (Fin.snoc y z) =
          if z ∉ Finset.univ.image y then
            withoutReplacementDraftDist K p y * (p z / (1 - ∑ w ∈ Finset.univ.image y, p w))
          else 0 := by
      intro z
      rw [withoutReplacementDraftDist_apply, withoutReplacementDraftDist_apply, ite_eq_left hy]
      by_cases hz : z ∈ Finset.univ.image y
      · rw [ite_eq_right (fun h ↦ (hinj_iff z).1 h hz), ite_eq_right (not_not.2 hz)]
      · rw [ite_eq_left ((hinj_iff z).2 hz), ite_eq_left hz, Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [Fin.snoc_castSucc, Fin.sum_univ_castSucc,
            ite_eq_right (not_lt_of_gt (Fin.castSucc_lt_last r)), add_zero]
          congr 2
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Fin.castSucc_lt_castSucc_iff, Fin.snoc_castSucc]
        · rw [Fin.snoc_last, Fin.sum_univ_castSucc, ite_eq_right (lt_irrefl _), add_zero]
          have hsum_y :
              (∑ j : Fin K,
                if j.castSucc < Fin.last K then
                  p ((Fin.snoc y z : Fin (K + 1) → Ω) j.castSucc)
                else 0) = ∑ w ∈ Finset.univ.image y, p w := by
            have hcongr :
                (∑ j : Fin K,
                  if j.castSucc < Fin.last K then
                    p ((Fin.snoc y z : Fin (K + 1) → Ω) j.castSucc)
                  else 0) = ∑ j : Fin K, p (y j) :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [ite_eq_left (Fin.castSucc_lt_last j), Fin.snoc_castSucc]
            rw [hcongr]
            exact (Finset.sum_image fun a _ b _ hab ↦ hy hab).symm
          rw [hsum_y]
    simp_rw [hstep, ← Finset.sum_filter, ← Finset.mul_sum, ← Finset.sum_div]
    have hfilt : (Finset.univ.filter fun z : Ω ↦ z ∉ Finset.univ.image y) =
        Finset.univ \ Finset.univ.image y := by ext z; simp
    rw [hfilt]
    have hsub : Finset.univ.image y ⊆ Finset.univ := Finset.subset_univ _
    have hsdiff : (∑ z ∈ Finset.univ \ Finset.univ.image y, p z) =
        1 - ∑ w ∈ Finset.univ.image y, p w := by
      linarith [Finset.sum_sdiff hsub (f := p), hp.sum_eq_one]
    have hne_sdiff : (Finset.univ \ Finset.univ.image y).Nonempty := by
      have hcard_lt : (Finset.univ.image y).card < (Finset.univ : Finset Ω).card := by
        rw [Finset.card_image_of_injective Finset.univ hy, Finset.card_univ, Fintype.card_fin]
        exact Nat.lt_of_succ_le hK
      exact Finset.nonempty_of_ne_empty fun heq ↦ by
        have hle := Finset.card_sdiff_add_card_eq_card hsub
        rw [heq, Finset.card_empty, zero_add] at hle
        omega
    obtain ⟨z₀, hz₀⟩ := hne_sdiff
    have hpos_denom : 0 < 1 - ∑ w ∈ Finset.univ.image y, p w := by
      rw [← hsdiff]
      exact Finset.sum_pos' (fun z _ ↦ hp.nonneg z) ⟨z₀, hz₀, hp_pos z₀⟩
    rw [hsdiff, div_self hpos_denom.ne', mul_one]
  · rw [withoutReplacementDraftDist_apply, ite_eq_right hy]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    have hnot : ¬ Function.Injective (Fin.snoc y z) := fun hsnoc ↦ hy fun a b hab ↦
      Fin.castSucc_injective K (hsnoc (by simpa using hab))
    rw [withoutReplacementDraftDist_apply, ite_eq_right hnot]

/-- Whenever `K ≤ Fintype.card Ω` and `p` is a strictly positive probability distribution on `Ω`,
`withoutReplacementDraftDist K p` is a probability distribution on `Fin K → Ω`. -/
theorem isProbDist_withoutReplacementDraftDist {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (K : ℕ) (hK : K ≤ Fintype.card Ω)
    {p : Ω → ℝ} (hp : IsProbDist p) (hp_pos : ∀ y : Ω, 0 < p y) :
    IsProbDist (withoutReplacementDraftDist K p) := by
  refine isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩
  · rw [withoutReplacementDraftDist_apply]
    split_ifs with hx
    · refine Finset.prod_nonneg fun r _ ↦ div_nonneg (hp.nonneg (x r)) ?_
      let S : Finset Ω := Finset.univ.image (fun j : {j : Fin K // j < r} ↦ x j.1)
      have hxr : x r ∉ S := by
        intro him
        rcases Finset.mem_image.1 him with ⟨⟨j, hjr⟩, _, hjx⟩
        exact absurd (hx hjx) (ne_of_lt hjr)
      have hsumS : (∑ j : Fin K, if j < r then p (x j) else 0) = ∑ y ∈ S, p y := by
        rw [← Finset.sum_filter]
        have heq : (Finset.univ.filter fun j : Fin K ↦ j < r) =
            (Finset.univ : Finset {j : Fin K // j < r}).map
              ⟨Subtype.val, Subtype.coe_injective⟩ := by ext j; simp
        rw [heq, Finset.sum_map]
        exact (Finset.sum_image fun a _ b _ hab ↦ Subtype.ext (hx hab)).symm
      have hle : (∑ y ∈ S, p y) + p (x r) ≤ 1 := by
        rw [add_comm, ← Finset.sum_insert hxr, ← hp.sum_eq_one]
        exact Finset.sum_le_univ_sum_of_nonneg hp.nonneg
      linarith [hp.nonneg (x r)]
    · exact le_rfl
  · induction K with
    | zero =>
      have huniq : ∀ x : Fin 0 → Ω, x = Fin.elim0 := fun x ↦ funext fun i ↦ Fin.elim0 i
      have hinj : Function.Injective (Fin.elim0 : Fin 0 → Ω) := fun i ↦ Fin.elim0 i
      rw [Finset.sum_eq_single Fin.elim0]
      · simp [withoutReplacementDraftDist_apply, hinj]
      · intro x _ hx; exact False.elim (hx (huniq x))
      · intro h; exact False.elim (h (Finset.mem_univ _))
    | succ K ih =>
      let e : (Fin (K + 1) → Ω) ≃ (Fin K → Ω) × Ω :=
        { toFun := fun x ↦ (Fin.init x, x (Fin.last K))
          invFun := fun p ↦ Fin.snoc p.1 p.2
          left_inv := fun x ↦ Fin.snoc_init_self x
          right_inv := fun ⟨a, b⟩ ↦ Prod.ext (by simp) (by simp) }
      rw [Fintype.sum_equiv e (fun x ↦ withoutReplacementDraftDist (K + 1) p x)
        (fun q ↦ withoutReplacementDraftDist (K + 1) p (Fin.snoc q.1 q.2))
        (fun x ↦ by simp [e, Fin.snoc_init_self]), Fintype.sum_prod_type]
      simp_rw [withoutReplacementDraftDist_succ_row_sum K hK hp hp_pos]
      exact ih (Nat.le_of_succ_le hK)

end DraftModels

end Papers.arxiv_2410_18234
