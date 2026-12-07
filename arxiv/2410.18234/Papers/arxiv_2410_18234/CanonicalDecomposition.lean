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

public import Papers.arxiv_2410_18234.Defs

import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Canonical Two-Step Speculative Sampling Decomposition (`arXiv:2410.18234v2`)

This module proves the canonical two-step decomposition of optimal multi-draft token-level
selection rules into support-restricted importance-weighted sampling followed by single-draft
speculative sampling (Section 3 and Appendix B of `arXiv:2410.18234v2`):

1. **Step-2 marginal preservation and acceptance bounds**: composing any selection kernel `β` with
   single-draft speculative sampling preserves `q`; for support-restricted `β`, its acceptance
   probability dominates `importanceAcceptProb pJoint q β`; conversely, normalizing any
   target-preserving kernel onto `{x_1, ..., x_K}` produces an importance-weighted kernel
   dominating its acceptance rate.
2. **Compact attainment and general decomposition**: Tychonoff compactness of selection kernels
   yields maximizers for both problems and proves optimal-value equality and attainment by
   `composedSpeculativeKernel pJoint q β₀`.
3. **Instantiations across draft models**: i.i.d. product drafts, general suboptimal step-1
   choices, arbitrary joint draft distributions, independent heterogeneous product drafts, and
   sequential Plackett--Luce without-replacement draft sampling.
4. **Unit-acceptance intermediate-marginal characterization and binary witness**:
   `optimalSelectionAcceptProb pJoint q = 1` holds iff some importance-weighted kernel `β`
   satisfies `importanceMarginal pJoint β = q` identically (making step 2 the identity), witnessed
   explicitly on `Fin 2` with `p = (1/2, 1/2) ≠ q = (1/4, 3/4)`.

## Main declarations

* `Papers.«arxiv-2410.18234».isTargetPreservingKernel_composedSpeculativeKernel`,
  `Papers.«arxiv-2410.18234».importanceAcceptProb_le_selectionAcceptProb_composed`, and
  `selectionAcceptProb_le_importanceAcceptProb_of_isTargetPreservingKernel`.
* `Papers.«arxiv-2410.18234».exists_isMaxOn_selectionAcceptProb`,
  `Papers.«arxiv-2410.18234».exists_isMaxOn_importanceAcceptProb`,
  `Papers.«arxiv-2410.18234».optimalSelectionAcceptProb_eq_sSup_importanceAcceptProb`,
  `Papers.«arxiv-2410.18234».composedSpeculativeKernel_attains_optimalSelectionAcceptProb`.
* `Papers.«arxiv-2410.18234».optimalAcceptProb_iid_eq_sSup_importance`,
  `Papers.«arxiv-2410.18234».canonicalDecomposition_iid_attains_optimal`,
  `Papers.«arxiv-2410.18234».suboptimalTwoStepScheme_joint_targetPreserving_and_ge`,
  `Papers.«arxiv-2410.18234».suboptimalTwoStepScheme_targetPreserving_and_ge`,
  `Papers.«arxiv-2410.18234».optimalAcceptProb_joint_eq_sSup_importance`,
  `Papers.«arxiv-2410.18234».canonicalDecomposition_joint_attains_optimal`,
  `Papers.«arxiv-2410.18234».canonicalDecomposition_nonIid_attains_optimal`,
  `Papers.«arxiv-2410.18234».canonicalDecomposition_withoutReplacement`.
* `Papers.«arxiv-2410.18234».importanceAcceptProb_eq_one_iff`,
  `Papers.«arxiv-2410.18234».composedSpeculativeKernel_eq_of_importanceMarginal_eq`,
  `Papers.«arxiv-2410.18234».optimalSelectionAcceptProb_eq_one_iff_exists_marginal_eq`,
  `Papers.«arxiv-2410.18234».canonicalDecomposition_nontrivial_witness`.

## Source correspondence

* `iclr2025.tex` (`\label{thm:scheme}`, `\label{fig:opt_scheme}`,
  `\label{rem:thm1_gen}`, lines 197--231 and line 266): Theorem 1, Figure 1 step-2 validity,
  Remark 1 draft-model extensions, and Section 3 unit-acceptance intermediate-marginal identity.
* `appendix/thm1_proof.tex` (`\label{eq:Ind}`--`\label{eq:ub-2}`,
  `\label{thm:scheme-noniid}`, lines 1--116): complete canonical decomposition proof and Theorem 4
  joint-draft generalization (see `README.md#formalization-notes` for the summation-index note on
  lines 33 and 106).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2410_18234

open ProbabilityTheory

/-! ### Step-2 validity and acceptance-probability bounds (`appendix/thm1_proof.tex`) -/

section Bounds

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- For any selection kernel `β` (not necessarily optimal or support-restricted), composing `β`
with single-draft speculative sampling toward `q` produces a target-preserving selection kernel for
`(pJoint, q)`. -/
theorem isTargetPreservingKernel_composedSpeculativeKernel {K : ℕ}
    {pJoint : (Fin K → Ω) → ℝ} (hp : IsProbDist pJoint) {q : Ω → ℝ} (hq : IsProbDist q)
    {β : (Fin K → Ω) → Ω → ℝ} (hβ : IsSelectionKernel β) :
    IsTargetPreservingKernel pJoint q (composedSpeculativeKernel pJoint q β) := by
  have hpI := isProbDist_importanceMarginal hp hβ
  rw [isTargetPreservingKernel_iff, isSelectionKernel_iff]
  refine ⟨fun x ↦ isProbDist_iff.mpr ⟨fun z ↦ ?_, ?_⟩, fun z ↦ ?_⟩
  · rw [composedSpeculativeKernel_apply]
    exact Finset.sum_nonneg fun y _ ↦
      mul_nonneg ((hβ x).nonneg y) ((isProbDist_speculativeKernel hpI hq y).nonneg z)
  · simp_rw [composedSpeculativeKernel_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (isProbDist_speculativeKernel hpI hq _).sum_eq_one, mul_one,
      (hβ x).sum_eq_one]
  · simp_rw [composedSpeculativeKernel_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∀ y : Ω,
        (∑ x : Fin K → Ω,
          pJoint x * (β x y * speculativeKernel (importanceMarginal pJoint β) q y z)) =
          importanceMarginal pJoint β y * speculativeKernel (importanceMarginal pJoint β) q y z :=
      fun y ↦ by
        rw [importanceMarginal_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
    simp_rw [hswap]
    exact sum_mul_speculativeKernel_eq hpI hq z

/-- For any support-restricted kernel `β`, the acceptance probability of the two-step composed
kernel `composedSpeculativeKernel pJoint q β` is at least `importanceAcceptProb pJoint q β`. -/
theorem importanceAcceptProb_le_selectionAcceptProb_composed {K : ℕ}
    {pJoint : (Fin K → Ω) → ℝ} (hp : IsProbDist pJoint) {q : Ω → ℝ} (hq : IsProbDist q)
    {β : (Fin K → Ω) → Ω → ℝ} (hβ : IsImportanceWeightedKernel β) :
    importanceAcceptProb pJoint q β ≤
      selectionAcceptProb pJoint (composedSpeculativeKernel pJoint q β) := by
  rcases (isImportanceWeightedKernel_iff β).mp hβ with ⟨hβ_sel, hβ_supp⟩
  have hpI := isProbDist_importanceMarginal hp hβ_sel
  have hrow : ∀ x : Fin K → Ω,
      ∑ z ∈ Finset.univ.image x, β x z * speculativeAcceptProb (importanceMarginal pJoint β) q z ≤
        ∑ z ∈ Finset.univ.image x, composedSpeculativeKernel pJoint q β x z := fun x ↦ by
    refine Finset.sum_le_sum fun z _ ↦ ?_
    rw [composedSpeculativeKernel_apply, ← speculativeKernel_diag_eq_speculativeAcceptProb hpI hq z]
    exact Finset.single_le_sum (fun y _ ↦
      mul_nonneg ((hβ_sel x).nonneg y) ((isProbDist_speculativeKernel hpI hq y).nonneg z))
      (Finset.mem_univ z)
  calc
    importanceAcceptProb pJoint q β
      = ∑ z : Ω, importanceMarginal pJoint β z *
          speculativeAcceptProb (importanceMarginal pJoint β) q z := by
        rw [importanceAcceptProb_apply]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [min_comm, mul_speculativeAcceptProb_eq_min (hpI.nonneg z) (hq.nonneg z)]
    _ = ∑ x : Fin K → Ω, ∑ z : Ω,
          pJoint x * (β x z * speculativeAcceptProb (importanceMarginal pJoint β) q z) := by
        simp_rw [importanceMarginal_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
    _ = ∑ x : Fin K → Ω, ∑ z ∈ Finset.univ.image x,
          pJoint x * (β x z * speculativeAcceptProb (importanceMarginal pJoint β) q z) := by
        refine Finset.sum_congr rfl fun x _ ↦ (Finset.sum_subset (Finset.subset_univ _) ?_).symm
        intro z _ hz
        rw [hβ_supp x z hz, zero_mul, mul_zero]
    _ ≤ ∑ x : Fin K → Ω, ∑ z ∈ Finset.univ.image x,
          pJoint x * composedSpeculativeKernel pJoint q β x z := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        simp_rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hrow x) (hp.nonneg x)
    _ = selectionAcceptProb pJoint (composedSpeculativeKernel pJoint q β) :=
        (selectionAcceptProb_apply pJoint _).symm

/-- For every target-preserving selection kernel `P` with `K ≥ 1` drafts, normalizing `P` onto the
realized draft set `{x_1, ..., x_K}` (with uniform fallback on `{x_1, ..., x_K}` when the in-set
mass vanishes) yields an importance-weighted kernel `β` whose two-step acceptance functional
dominates `selectionAcceptProb pJoint P`. -/
theorem selectionAcceptProb_le_importanceAcceptProb_of_isTargetPreservingKernel
    {K : ℕ} [NeZero K] {pJoint : (Fin K → Ω) → ℝ} (hp : IsProbDist pJoint)
    {q : Ω → ℝ} {P : (Fin K → Ω) → Ω → ℝ} (hP : IsTargetPreservingKernel pJoint q P) :
    ∃ β : (Fin K → Ω) → Ω → ℝ,
      IsImportanceWeightedKernel β ∧
        selectionAcceptProb pJoint P ≤ importanceAcceptProb pJoint q β := by
  rcases (isTargetPreservingKernel_iff pJoint q P).mp hP with ⟨hP_sel, hP_marg⟩
  rw [isSelectionKernel_iff] at hP_sel
  let D : (Fin K → Ω) → ℝ := fun x ↦ ∑ y ∈ Finset.univ.image x, P x y
  have hD_nonneg : ∀ x, 0 ≤ D x := fun x ↦ Finset.sum_nonneg fun y _ ↦ (hP_sel x).nonneg y
  have hD_le_one : ∀ x, D x ≤ 1 := fun x ↦
    (Finset.sum_le_univ_sum_of_nonneg (hP_sel x).nonneg).trans_eq (hP_sel x).sum_eq_one
  have him_ne : ∀ x : Fin K → Ω, (Finset.univ.image x).Nonempty := fun x ↦
    ⟨x 0, Finset.mem_image_of_mem x (Finset.mem_univ 0)⟩
  let β : (Fin K → Ω) → Ω → ℝ := fun x y ↦
    if y ∈ Finset.univ.image x then
      if D x = 0 then (1 : ℝ) / ((Finset.univ.image x).card : ℝ) else P x y / D x
    else 0
  have hβ_mem : IsImportanceWeightedKernel β := by
    rw [isImportanceWeightedKernel_iff, isSelectionKernel_iff]
    refine ⟨fun x ↦ isProbDist_iff.mpr ⟨fun y ↦ ?_, ?_⟩, fun x y hy ↦ ite_eq_right hy⟩
    · dsimp only [β]
      split_ifs
      · positivity
      · exact div_nonneg ((hP_sel x).nonneg y) (hD_nonneg x)
      · exact le_rfl
    · dsimp only [β]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      split_ifs with hD0
      · rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel]
        exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (him_ne x)).ne'
      · rw [← Finset.sum_div]
        exact div_self hD0
  have hβ_sel : ∀ x, IsProbDist (β x) :=
    (isSelectionKernel_iff β).mp ((isImportanceWeightedKernel_iff β).mp hβ_mem).1
  have hP_le_β : ∀ (x : Fin K → Ω) (y : Ω), y ∈ Finset.univ.image x → P x y ≤ β x y := by
    intro x y hy
    dsimp only [β]
    rw [ite_eq_left hy]
    split_ifs with hD0
    · rw [(Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ (hP_sel x).nonneg z).1 hD0 y hy]
      positivity
    · exact (le_div_iff₀ (lt_of_le_of_ne (hD_nonneg x) (Ne.symm hD0))).2
        (mul_le_of_le_one_right ((hP_sel x).nonneg y) (hD_le_one x))
  refine ⟨β, hβ_mem, ?_⟩
  rw [selectionAcceptProb_apply, importanceAcceptProb_apply]
  have hrow_eq : ∀ x : Fin K → Ω, (∑ y ∈ Finset.univ.image x, pJoint x * P x y) =
      ∑ y : Ω, (if y ∈ Finset.univ.image x then pJoint x * P x y else 0) := fun x ↦ by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext y; simp) fun _ _ ↦ rfl
  simp_rw [hrow_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ le_min ?_ ?_
  · refine (Finset.sum_le_sum fun x _ ↦ ?_).trans_eq (hP_marg y)
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hp.nonneg x) ((hP_sel x).nonneg y)
  · rw [importanceMarginal_apply]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    split_ifs with hy
    · exact mul_le_mul_of_nonneg_left (hP_le_β x y hy) (hp.nonneg x)
    · exact mul_nonneg (hp.nonneg x) ((hβ_sel x).nonneg y)

end Bounds

/-! ### Compact attainment and general canonical two-step decomposition -/

section CompactAttainment

private lemma continuous_sum {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma csSup_eq_of_isMaxOn {α : Type*} {f : α → ℝ} {s : Set α} {x : α}
    (hx : x ∈ s) (hmax : IsMaxOn f s x) : sSup (f '' s) = f x := by
  refine le_antisymm (csSup_le (Set.Nonempty.image f ⟨x, hx⟩) ?_)
    (le_csSup ⟨f x, ?_⟩ (Set.mem_image_of_mem f hx))
  · rintro _ ⟨y, hy, rfl⟩; exact hmax hy
  · rintro _ ⟨y, hy, rfl⟩; exact hmax hy

private lemma isCompact_selectionKernels {Ω : Type*} [Fintype Ω] (K : ℕ) :
    IsCompact {P : (Fin K → Ω) → Ω → ℝ | IsSelectionKernel P} := by
  let box : Set ((Fin K → Ω) → Ω → ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : {P : (Fin K → Ω) → Ω → ℝ | IsSelectionKernel P} ⊆ box := fun P hP x _ y _ ↦
    ((isSelectionKernel_iff P).mp hP x).mem_Icc y
  have hclosed : IsClosed {P : (Fin K → Ω) → Ω → ℝ | IsSelectionKernel P} := by
    have heq : {P : (Fin K → Ω) → Ω → ℝ | IsSelectionKernel P} =
        (⋂ (x : Fin K → Ω) (y : Ω), {P | 0 ≤ P x y}) ∩
          (⋂ (x : Fin K → Ω), {P | ∑ y : Ω, P x y = 1}) := by
      ext P
      simp only [Set.mem_ofPred_eq, isSelectionKernel_iff, isProbDist_iff, Set.mem_inter_iff,
        Set.mem_iInter]
      exact ⟨fun h ↦ ⟨fun x y ↦ (h x).1 y, fun x ↦ (h x).2⟩, fun h x ↦ ⟨h.1 x, h.2 x⟩⟩
    rw [heq]
    refine IsClosed.inter
      (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_le continuous_const ((continuous_apply y).comp (continuous_apply x)))
      (isClosed_iInter fun x ↦
        isClosed_eq (continuous_sum _ _ fun y _ ↦
          (continuous_apply y).comp (continuous_apply x)) continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Whenever `pJoint` and `q` are probability distributions, there exists a target-preserving
selection kernel attaining the maximum of `selectionAcceptProb pJoint` over all target-preserving
selection kernels. -/
theorem exists_isMaxOn_selectionAcceptProb {K : ℕ}
    {pJoint : (Fin K → Ω) → ℝ} (hp : IsProbDist pJoint) {q : Ω → ℝ} (hq : IsProbDist q) :
    ∃ P : (Fin K → Ω) → Ω → ℝ,
      IsTargetPreservingKernel pJoint q P ∧
        IsMaxOn (selectionAcceptProb pJoint) {P' | IsTargetPreservingKernel pJoint q P'} P := by
  let S : Set ((Fin K → Ω) → Ω → ℝ) := {P | IsTargetPreservingKernel pJoint q P}
  have hS_ne : S.Nonempty := ⟨fun _ z ↦ q z, (isTargetPreservingKernel_iff pJoint q _).mpr
    ⟨(isSelectionKernel_iff _).mpr fun _ ↦ hq, fun z ↦ by
      rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]⟩⟩
  have hS_closed : IsClosed S := by
    have heq : S = {P | IsSelectionKernel P} ∩
        (⋂ z : Ω, {P | ∑ x : Fin K → Ω, pJoint x * P x z = q z}) := by
      ext P
      simp only [S, Set.mem_ofPred_eq, isTargetPreservingKernel_iff, Set.mem_inter_iff,
        Set.mem_iInter]
    rw [heq]
    refine IsClosed.inter (isCompact_selectionKernels K).isClosed
      (isClosed_iInter fun z ↦ isClosed_eq (continuous_sum _ _ fun x _ ↦
        continuous_const.mul ((continuous_apply z).comp (continuous_apply x))) continuous_const)
  have hS_compact : IsCompact S :=
    (isCompact_selectionKernels K).of_isClosed_subset hS_closed fun P hP ↦
      ((isTargetPreservingKernel_iff pJoint q P).mp hP).1
  have hcont : Continuous (selectionAcceptProb pJoint) := by
    rw [funext (selectionAcceptProb_apply pJoint)]
    exact continuous_sum _ _ fun x _ ↦ continuous_sum _ _ fun y _ ↦
      continuous_const.mul ((continuous_apply y).comp (continuous_apply x))
  exact hS_compact.exists_isMaxOn hS_ne hcont.continuousOn

/-- For `K ≥ 1` drafts, there exists an importance-weighted selection kernel attaining the maximum
of `importanceAcceptProb pJoint q` over all importance-weighted kernels. -/
theorem exists_isMaxOn_importanceAcceptProb {K : ℕ} [NeZero K]
    (pJoint : (Fin K → Ω) → ℝ) (q : Ω → ℝ) :
    ∃ β : (Fin K → Ω) → Ω → ℝ,
      IsImportanceWeightedKernel β ∧
        IsMaxOn (importanceAcceptProb pJoint q) {β' | IsImportanceWeightedKernel β'} β := by
  let S : Set ((Fin K → Ω) → Ω → ℝ) := {β | IsImportanceWeightedKernel β}
  have hS_ne : S.Nonempty := ⟨fun x y ↦ if y = x 0 then 1 else 0,
    (isImportanceWeightedKernel_iff _).mpr ⟨(isSelectionKernel_iff _).mpr
      fun x ↦ isProbDist_ite_eq (x 0), fun x y hy ↦
        ite_eq_right fun (h : y = x 0) ↦ hy (h ▸ Finset.mem_image_of_mem x (Finset.mem_univ 0))⟩⟩
  have hS_closed : IsClosed S := by
    have heq : S = {β | IsSelectionKernel β} ∩
        (⋂ (x : Fin K → Ω) (y : {y : Ω // y ∉ Finset.univ.image x}), {β | β x y.1 = 0}) := by
      ext β
      simp only [S, Set.mem_ofPred_eq, isImportanceWeightedKernel_iff, Set.mem_inter_iff,
        Set.mem_iInter, Subtype.forall]
    rw [heq]
    refine IsClosed.inter (isCompact_selectionKernels K).isClosed
      (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_eq ((continuous_apply y.1).comp (continuous_apply x)) continuous_const)
  have hS_compact : IsCompact S :=
    (isCompact_selectionKernels K).of_isClosed_subset hS_closed fun β hβ ↦
      ((isImportanceWeightedKernel_iff β).mp hβ).1
  have hcont : Continuous (importanceAcceptProb pJoint q) := by
    have hfun : importanceAcceptProb pJoint q =
        fun β ↦ ∑ y : Ω, min (q y) (∑ x : Fin K → Ω, pJoint x * β x y) := by
      ext β; simp only [importanceAcceptProb_apply, importanceMarginal_apply]
    rw [hfun]
    exact continuous_sum _ _ fun y _ ↦ continuous_const.min
      (continuous_sum _ _ fun x _ ↦
        continuous_const.mul ((continuous_apply y).comp (continuous_apply x)))
  exact hS_compact.exists_isMaxOn hS_ne hcont.continuousOn

/-- For `K ≥ 1` drafts and any joint draft distribution `pJoint` and target distribution `q`, the
optimal acceptance probability `optimalSelectionAcceptProb pJoint q` over target-preserving
selection kernels equals the supremum of `importanceAcceptProb pJoint q` over importance-weighted
kernels. -/
theorem optimalSelectionAcceptProb_eq_sSup_importanceAcceptProb {K : ℕ} [NeZero K]
    {pJoint : (Fin K → Ω) → ℝ} (hp : IsProbDist pJoint) {q : Ω → ℝ} (hq : IsProbDist q) :
    optimalSelectionAcceptProb pJoint q =
      sSup (importanceAcceptProb pJoint q '' {β | IsImportanceWeightedKernel β}) := by
  obtain ⟨P_opt, hP_mem, hP_max⟩ := exists_isMaxOn_selectionAcceptProb hp hq
  obtain ⟨β_opt, hβ_mem, hβ_max⟩ := exists_isMaxOn_importanceAcceptProb pJoint q
  rw [optimalSelectionAcceptProb_def, csSup_eq_of_isMaxOn hP_mem hP_max,
    csSup_eq_of_isMaxOn hβ_mem hβ_max]
  refine le_antisymm ?_ ?_
  · obtain ⟨β', hβ'_mem, hle⟩ :=
      selectionAcceptProb_le_importanceAcceptProb_of_isTargetPreservingKernel hp hP_mem
    exact hle.trans (hβ_max hβ'_mem)
  · exact (importanceAcceptProb_le_selectionAcceptProb_composed hp hq hβ_mem).trans
      (hP_max (isTargetPreservingKernel_composedSpeculativeKernel hp hq
        ((isImportanceWeightedKernel_iff β_opt).mp hβ_mem).1))

/-- Whenever `β₀` maximizes `importanceAcceptProb pJoint q` over importance-weighted kernels
(`K ≥ 1`), composing `β₀` with single-draft speculative sampling yields a target-preserving
selection kernel attaining `optimalSelectionAcceptProb pJoint q`, with exact equality between the
two-step importance objective and the multi-draft selection acceptance probability. -/
theorem composedSpeculativeKernel_attains_optimalSelectionAcceptProb {K : ℕ} [NeZero K]
    {pJoint : (Fin K → Ω) → ℝ} (hp : IsProbDist pJoint) {q : Ω → ℝ} (hq : IsProbDist q)
    {β₀ : (Fin K → Ω) → Ω → ℝ} (hβ₀ : IsImportanceWeightedKernel β₀)
    (hmax : IsMaxOn (importanceAcceptProb pJoint q) {β | IsImportanceWeightedKernel β} β₀) :
    IsTargetPreservingKernel pJoint q (composedSpeculativeKernel pJoint q β₀) ∧
      selectionAcceptProb pJoint (composedSpeculativeKernel pJoint q β₀) =
        optimalSelectionAcceptProb pJoint q ∧
      importanceAcceptProb pJoint q β₀ = optimalSelectionAcceptProb pJoint q := by
  have htp := isTargetPreservingKernel_composedSpeculativeKernel hp hq
    ((isImportanceWeightedKernel_iff β₀).mp hβ₀).1
  have hle1 := importanceAcceptProb_le_selectionAcceptProb_composed hp hq hβ₀
  have hopt : importanceAcceptProb pJoint q β₀ = optimalSelectionAcceptProb pJoint q := by
    rw [optimalSelectionAcceptProb_eq_sSup_importanceAcceptProb hp hq]
    exact (csSup_eq_of_isMaxOn hβ₀ hmax).symm
  have hle2 : selectionAcceptProb pJoint (composedSpeculativeKernel pJoint q β₀) ≤
      optimalSelectionAcceptProb pJoint q := by
    obtain ⟨P_opt, hP_mem, hP_max⟩ := exists_isMaxOn_selectionAcceptProb hp hq
    rw [optimalSelectionAcceptProb_def, csSup_eq_of_isMaxOn hP_mem hP_max]
    exact hP_max htp
  exact ⟨htp, le_antisymm hle2 (hopt ▸ hle1), hopt⟩

end CompactAttainment

/-! ### Canonical decomposition across i.i.d., joint, non-i.i.d., and without-replacement drafts
(`iclr2025.tex` `\label{thm:scheme}`, `\label{fig:opt_scheme}`, `\label{rem:thm1_gen}`;
`appendix/thm1_proof.tex` `\label{thm:scheme-noniid}`) -/

section DraftModelInstantiations

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- For `K ≥ 1` i.i.d. drafts drawn from `p` targeting `q`, the optimal acceptance probability
equals the supremum of `importanceAcceptProb (iidDraftDist K p) q β` over all importance-weighted
kernels `β`. -/
theorem optimalAcceptProb_iid_eq_sSup_importance
    {K : ℕ} [NeZero K] {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    optimalSelectionAcceptProb (iidDraftDist K p) q =
      sSup (importanceAcceptProb (iidDraftDist K p) q '' {β | IsImportanceWeightedKernel β}) :=
  optimalSelectionAcceptProb_eq_sSup_importanceAcceptProb (isProbDist_iidDraftDist K hp) hq

/-- Canonical two-step decomposition for `K ≥ 1` i.i.d. drafts: there exists an optimal
importance-weighted kernel `βStar` maximizing `importanceAcceptProb (iidDraftDist K p) q`, and
composing `βStar` with single-draft speculative sampling produces a target-preserving selection
kernel attaining `optimalSelectionAcceptProb (iidDraftDist K p) q`. -/
theorem canonicalDecomposition_iid_attains_optimal
    {K : ℕ} [NeZero K] {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    ∃ βStar : (Fin K → Ω) → Ω → ℝ,
      IsImportanceWeightedKernel βStar ∧
      IsMaxOn (importanceAcceptProb (iidDraftDist K p) q)
        {β | IsImportanceWeightedKernel β} βStar ∧
      IsTargetPreservingKernel (iidDraftDist K p) q
        (composedSpeculativeKernel (iidDraftDist K p) q βStar) ∧
      selectionAcceptProb (iidDraftDist K p)
        (composedSpeculativeKernel (iidDraftDist K p) q βStar) =
        optimalSelectionAcceptProb (iidDraftDist K p) q ∧
      importanceAcceptProb (iidDraftDist K p) q βStar =
        optimalSelectionAcceptProb (iidDraftDist K p) q := by
  obtain ⟨βStar, hβ_mem, hβ_max⟩ := exists_isMaxOn_importanceAcceptProb (iidDraftDist K p) q
  obtain ⟨htp, hsel, himp⟩ := composedSpeculativeKernel_attains_optimalSelectionAcceptProb
    (isProbDist_iidDraftDist K hp) hq hβ_mem hβ_max
  exact ⟨βStar, hβ_mem, hβ_max, htp, hsel, himp⟩

/-- Under any joint draft distribution `pJoint` and for any support-restricted kernel `β` (not
necessarily optimal), composing `β` with single-draft speculative sampling toward `q` preserves `q`
identically and achieves acceptance probability at least `importanceAcceptProb pJoint q β`. -/
theorem suboptimalTwoStepScheme_joint_targetPreserving_and_ge {K : ℕ}
    {pJoint : (Fin K → Ω) → ℝ} (hp : IsProbDist pJoint) {q : Ω → ℝ} (hq : IsProbDist q)
    {β : (Fin K → Ω) → Ω → ℝ} (hβ : IsImportanceWeightedKernel β) :
    IsTargetPreservingKernel pJoint q (composedSpeculativeKernel pJoint q β) ∧
      importanceAcceptProb pJoint q β ≤
        selectionAcceptProb pJoint (composedSpeculativeKernel pJoint q β) :=
  ⟨isTargetPreservingKernel_composedSpeculativeKernel hp hq
      ((isImportanceWeightedKernel_iff β).mp hβ).1,
    importanceAcceptProb_le_selectionAcceptProb_composed hp hq hβ⟩

/-- Under `K` i.i.d. drafts from `p` and for any support-restricted kernel `β` (not necessarily
optimal), composing `β` with single-draft speculative sampling toward `q` preserves the target
distribution `q` identically and achieves acceptance probability at least
`importanceAcceptProb (iidDraftDist K p) q β`. -/
theorem suboptimalTwoStepScheme_targetPreserving_and_ge
    {K : ℕ} {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {β : (Fin K → Ω) → Ω → ℝ} (hβ : IsImportanceWeightedKernel β) :
    IsTargetPreservingKernel (iidDraftDist K p) q
      (composedSpeculativeKernel (iidDraftDist K p) q β) ∧
      importanceAcceptProb (iidDraftDist K p) q β ≤
        selectionAcceptProb (iidDraftDist K p)
          (composedSpeculativeKernel (iidDraftDist K p) q β) :=
  suboptimalTwoStepScheme_joint_targetPreserving_and_ge (isProbDist_iidDraftDist K hp) hq hβ

/-- For any joint `K`-draft distribution `pJoint` (`K ≥ 1`) and target distribution `q`, the
optimal acceptance probability equals the supremum of `importanceAcceptProb pJoint q β` over all
importance-weighted kernels `β`. -/
theorem optimalAcceptProb_joint_eq_sSup_importance
    {K : ℕ} [NeZero K] {pJoint : (Fin K → Ω) → ℝ} (hp : IsProbDist pJoint)
    {q : Ω → ℝ} (hq : IsProbDist q) :
    optimalSelectionAcceptProb pJoint q =
      sSup (importanceAcceptProb pJoint q '' {β | IsImportanceWeightedKernel β}) :=
  optimalSelectionAcceptProb_eq_sSup_importanceAcceptProb hp hq

/-- For an arbitrary joint draft distribution `pJoint` on `Fin K → Ω` (`K ≥ 1`),
`optimalSelectionAcceptProb pJoint q` equals the supremum of `importanceAcceptProb pJoint q β` over
importance-weighted kernels `β` and is attained by `composedSpeculativeKernel pJoint q βStar`. -/
theorem canonicalDecomposition_joint_attains_optimal
    {K : ℕ} [NeZero K] {pJoint : (Fin K → Ω) → ℝ} (hp : IsProbDist pJoint)
    {q : Ω → ℝ} (hq : IsProbDist q) :
    optimalSelectionAcceptProb pJoint q =
      sSup (importanceAcceptProb pJoint q '' {β | IsImportanceWeightedKernel β}) ∧
    ∃ βStar : (Fin K → Ω) → Ω → ℝ,
      IsImportanceWeightedKernel βStar ∧
      IsTargetPreservingKernel pJoint q (composedSpeculativeKernel pJoint q βStar) ∧
      selectionAcceptProb pJoint (composedSpeculativeKernel pJoint q βStar) =
        optimalSelectionAcceptProb pJoint q := by
  obtain ⟨βStar, hβ_mem, hβ_max⟩ := exists_isMaxOn_importanceAcceptProb pJoint q
  obtain ⟨htp, hsel, _⟩ :=
    composedSpeculativeKernel_attains_optimalSelectionAcceptProb hp hq hβ_mem hβ_max
  exact ⟨optimalAcceptProb_joint_eq_sSup_importance hp hq, βStar, hβ_mem, htp, hsel⟩

/-- Canonical two-step decomposition and attainment when `K ≥ 1` drafts are drawn independently
from heterogeneous distributions `pVec 0, ..., pVec (K - 1)`. -/
theorem canonicalDecomposition_nonIid_attains_optimal
    {K : ℕ} [NeZero K] {pVec : Fin K → Ω → ℝ} (hp : ∀ i : Fin K, IsProbDist (pVec i))
    {q : Ω → ℝ} (hq : IsProbDist q) :
    optimalSelectionAcceptProb (nonIidProductDraftDist pVec) q =
      sSup (importanceAcceptProb (nonIidProductDraftDist pVec) q ''
        {β | IsImportanceWeightedKernel β}) ∧
    ∃ βStar : (Fin K → Ω) → Ω → ℝ,
      IsImportanceWeightedKernel βStar ∧
      IsTargetPreservingKernel (nonIidProductDraftDist pVec) q
        (composedSpeculativeKernel (nonIidProductDraftDist pVec) q βStar) ∧
      selectionAcceptProb (nonIidProductDraftDist pVec)
        (composedSpeculativeKernel (nonIidProductDraftDist pVec) q βStar) =
        optimalSelectionAcceptProb (nonIidProductDraftDist pVec) q :=
  canonicalDecomposition_joint_attains_optimal (isProbDist_nonIidProductDraftDist hp) hq

/-- Canonical two-step decomposition and attainment when `K ≥ 1` candidate tokens (`K ≤ |Ω|`) are
sampled sequentially without replacement from a strictly positive distribution `p`. -/
theorem canonicalDecomposition_withoutReplacement
    {K : ℕ} [NeZero K] (hK : K ≤ Fintype.card Ω)
    {p q : Ω → ℝ} (hp : IsProbDist p) (hp_pos : ∀ y : Ω, 0 < p y) (hq : IsProbDist q) :
    optimalSelectionAcceptProb (withoutReplacementDraftDist K p) q =
      sSup (importanceAcceptProb (withoutReplacementDraftDist K p) q ''
        {β | IsImportanceWeightedKernel β}) ∧
    ∃ βStar : (Fin K → Ω) → Ω → ℝ,
      IsImportanceWeightedKernel βStar ∧
      IsTargetPreservingKernel (withoutReplacementDraftDist K p) q
        (composedSpeculativeKernel (withoutReplacementDraftDist K p) q βStar) ∧
      selectionAcceptProb (withoutReplacementDraftDist K p)
        (composedSpeculativeKernel (withoutReplacementDraftDist K p) q βStar) =
        optimalSelectionAcceptProb (withoutReplacementDraftDist K p) q :=
  canonicalDecomposition_joint_attains_optimal
    (isProbDist_withoutReplacementDraftDist K hK hp hp_pos) hq

end DraftModelInstantiations

/-! ### Unit-acceptance intermediate-marginal characterization and binary witness
(`iclr2025.tex` Section 3, line 266, and Example 1) -/

section UnitAcceptanceAndWitness

/-- For any probability distributions `pJoint` and `q` and selection kernel `β`, the two-step
acceptance functional `importanceAcceptProb pJoint q β` equals `1` if and only if the induced
intermediate marginal `importanceMarginal pJoint β` coincides with `q`. -/
theorem importanceAcceptProb_eq_one_iff {Ω : Type*} [Fintype Ω] {K : ℕ}
    {pJoint : (Fin K → Ω) → ℝ} (hp : IsProbDist pJoint) {q : Ω → ℝ} (hq : IsProbDist q)
    {β : (Fin K → Ω) → Ω → ℝ} (hβ : IsSelectionKernel β) :
    importanceAcceptProb pJoint q β = 1 ↔ importanceMarginal pJoint β = q := by
  have hpI := isProbDist_importanceMarginal hp hβ
  have heq : importanceAcceptProb pJoint q β =
      ∑ y : Ω, importanceMarginal pJoint β y *
        speculativeAcceptProb (importanceMarginal pJoint β) q y := by
    rw [importanceAcceptProb_apply, speculativeAcceptRate_eq_sum_min hpI hq]
    exact Finset.sum_congr rfl fun y _ ↦ min_comm _ _
  rw [heq, speculativeAcceptRate_eq_one_iff hpI hq]

/-- Whenever the intermediate distribution `importanceMarginal pJoint β` matches the target
distribution `q` identically, the second-step speculative sampling kernel acts as the identity and
`composedSpeculativeKernel pJoint q β` equals `β` itself (so step-2 resampling is never triggered).
-/
theorem composedSpeculativeKernel_eq_of_importanceMarginal_eq
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {K : ℕ}
    {pJoint : (Fin K → Ω) → ℝ} {q : Ω → ℝ} (hq : IsProbDist q)
    {β : (Fin K → Ω) → Ω → ℝ} (hmarg : importanceMarginal pJoint β = q) :
    composedSpeculativeKernel pJoint q β = β := by
  ext x z
  rw [composedSpeculativeKernel_apply, hmarg]
  have hker : ∀ y : Ω, speculativeKernel q q y z = if z = y then 1 else 0 := fun y ↦ by
    rw [speculativeKernel_apply, speculativeAcceptProb_eq_one_of_le (hq.nonneg y) le_rfl]
    ring
  simp_rw [hker, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- For `K ≥ 1` drafts, `optimalSelectionAcceptProb pJoint q = 1` holds if and only if there exists
an importance-weighted kernel `β` whose intermediate marginal `importanceMarginal pJoint β` matches
`q` identically. -/
theorem optimalSelectionAcceptProb_eq_one_iff_exists_marginal_eq
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {K : ℕ} [NeZero K]
    {pJoint : (Fin K → Ω) → ℝ} (hp : IsProbDist pJoint) {q : Ω → ℝ} (hq : IsProbDist q) :
    optimalSelectionAcceptProb pJoint q = 1 ↔
      ∃ β : (Fin K → Ω) → Ω → ℝ,
        IsImportanceWeightedKernel β ∧ importanceMarginal pJoint β = q := by
  constructor
  · intro hopt
    obtain ⟨βStar, hβ_mem, hβ_max⟩ := exists_isMaxOn_importanceAcceptProb pJoint q
    obtain ⟨_, _, himp⟩ :=
      composedSpeculativeKernel_attains_optimalSelectionAcceptProb hp hq hβ_mem hβ_max
    exact ⟨βStar, hβ_mem, (importanceAcceptProb_eq_one_iff hp hq
      ((isImportanceWeightedKernel_iff βStar).mp hβ_mem).1).mp (himp.trans hopt)⟩
  · rintro ⟨β, hβ_mem, hmarg⟩
    have himp1 : importanceAcceptProb pJoint q β = 1 :=
      (importanceAcceptProb_eq_one_iff hp hq
        ((isImportanceWeightedKernel_iff β).mp hβ_mem).1).mpr hmarg
    have hmax : IsMaxOn (importanceAcceptProb pJoint q) {β' | IsImportanceWeightedKernel β'} β :=
      fun β' _ ↦ (importanceAcceptProb_le_one pJoint hq β').trans_eq himp1.symm
    obtain ⟨_, _, hopt⟩ :=
      composedSpeculativeKernel_attains_optimalSelectionAcceptProb hp hq hβ_mem hmax
    exact hopt.symm.trans himp1

/-- Explicit binary (`Fin 2`) witness with two i.i.d. drafts from `p = (1/2, 1/2)` and distinct
target `q = (1/4, 3/4)` (`p ≠ q`): the importance-weighted kernel `βStar` sending `(0, 0)` to `0`
and every other pair to `1` satisfies `importanceMarginal (iidDraftDist 2 p) βStar = q`, so its
two-step speculative composition preserves `q` and achieves unit acceptance probability. -/
theorem canonicalDecomposition_nontrivial_witness :
    ∃ (p q : Fin 2 → ℝ) (βStar : (Fin 2 → Fin 2) → Fin 2 → ℝ),
      IsProbDist p ∧ IsProbDist q ∧ p ≠ q ∧
      IsImportanceWeightedKernel βStar ∧
      importanceMarginal (iidDraftDist 2 p) βStar = q ∧
      IsTargetPreservingKernel (iidDraftDist 2 p) q
        (composedSpeculativeKernel (iidDraftDist 2 p) q βStar) ∧
      selectionAcceptProb (iidDraftDist 2 p)
        (composedSpeculativeKernel (iidDraftDist 2 p) q βStar) = 1 := by
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let q : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let βStar : (Fin 2 → Fin 2) → Fin 2 → ℝ :=
    fun x ↦ if x 0 = 0 ∧ x 1 = 0 then ![1, 0] else ![0, 1]
  have hp : IsProbDist p := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [p]⟩
  have hq : IsProbDist q :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> dsimp [q] <;> norm_num, by simp [q]; norm_num⟩
  have hpq : p ≠ q := fun h ↦ by have h0 := congr_fun h 0; simp [p, q] at h0
  have hβ : IsImportanceWeightedKernel βStar := by
    rw [isImportanceWeightedKernel_iff, isSelectionKernel_iff]
    refine ⟨fun x ↦ isProbDist_iff.mpr ⟨fun y ↦ ?_, ?_⟩, fun x y hy ↦ ?_⟩
    · dsimp only [βStar]; split_ifs <;> fin_cases y <;> norm_num
    · dsimp only [βStar]; split_ifs <;> simp
    · dsimp only [βStar]
      have fin2_cases : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z ↦ by fin_cases z <;> simp
      rcases fin2_cases y with rfl | rfl
      · split_ifs with hx0
        · exact False.elim (hy (hx0.1 ▸ Finset.mem_image_of_mem x (Finset.mem_univ 0)))
        · rfl
      · split_ifs with hx0
        · rfl
        · rcases fin2_cases (x 0) with h0 | h0
          · rcases fin2_cases (x 1) with h1 | h1
            · exact False.elim (hx0 ⟨h0, h1⟩)
            · exact False.elim (hy (h1 ▸ Finset.mem_image_of_mem x (Finset.mem_univ 1)))
          · exact False.elim (hy (h0 ▸ Finset.mem_image_of_mem x (Finset.mem_univ 0)))
  have hmarg : importanceMarginal (iidDraftDist 2 p) βStar = q := by
    let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
      { toFun := fun x ↦ (x 0, x 1)
        invFun := fun ab ↦ ![ab.1, ab.2]
        left_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    ext y
    rw [importanceMarginal_apply, Fintype.sum_equiv e (fun x ↦ iidDraftDist 2 p x * βStar x y)
      (fun ab ↦ iidDraftDist 2 p ![ab.1, ab.2] * βStar ![ab.1, ab.2] y)
      (fun x ↦ by
        have hx : (![x 0, x 1] : Fin 2 → Fin 2) = x := e.left_inv x
        simp only [e, Equiv.coe_fn_mk, hx]), Fintype.sum_prod_type]
    fin_cases y <;> simp [Fin.sum_univ_two, iidDraftDist_apply, p, q, βStar] <;> norm_num
  have hpJoint := isProbDist_iidDraftDist 2 hp
  have himp1 : importanceAcceptProb (iidDraftDist 2 p) q βStar = 1 :=
    (importanceAcceptProb_eq_one_iff hpJoint hq
      ((isImportanceWeightedKernel_iff βStar).mp hβ).1).mpr hmarg
  have hmax : IsMaxOn (importanceAcceptProb (iidDraftDist 2 p) q)
      {β | IsImportanceWeightedKernel β} βStar :=
    fun β' _ ↦ (importanceAcceptProb_le_one (iidDraftDist 2 p) hq β').trans_eq himp1.symm
  obtain ⟨htp, hsel, hopt⟩ :=
    composedSpeculativeKernel_attains_optimalSelectionAcceptProb hpJoint hq hβ hmax
  exact ⟨p, q, βStar, hp, hq, hpq, hβ, hmarg, htp, hsel.trans (hopt.symm.trans himp1)⟩

end UnitAcceptanceAndWitness

end Papers.arxiv_2410_18234
