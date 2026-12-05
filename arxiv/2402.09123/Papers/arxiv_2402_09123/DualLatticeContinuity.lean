module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safak Alpay, Svetlana Gorokhova, "On
   limited and almost limited operators between Banach lattices", arXiv:2402.09123,
   https://arxiv.org/abs/2402.09123. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.Operators.C0Embeddings
public import PaperLib.Analysis.Normed.BanachLattice.Operators.Defs
public import PaperLib.Analysis.Normed.BanachLattice.Operators.LozanovskyModulus
public import PaperLib.Analysis.Normed.BanachLattice.Operators.PhillipsLemma
public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuity
public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
public import TauCeti.MeasureTheory.Function.Lp.Order

import PaperLib.Analysis.Normed.BanachLattice.Operators.Disjointness
import PaperLib.Analysis.Normed.BanachLattice.Operators.Duality
import PaperLib.Analysis.Normed.BanachLattice.Operators.GelfandPhillips
import PaperLib.Analysis.Normed.BanachLattice.Operators.OrderWeaklyCompact
import PaperLib.Analysis.Normed.BanachLattice.Operators.PropertyD
import PaperLib.Analysis.Normed.BanachLattice.Operators.SemiCompactness
import PaperLib.Analysis.Normed.BanachLattice.Operators.SolidSeminorm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Dual Lattice Continuity and Semi-Compact, Weakly Compact, and Limited Operators

This module formalizes Section 2 (Part A: Lemma 2.1 through Example 2.10) of
`Limited_aLimited_13feb2025_arX.tex`, proved under standard Lean axioms.

## Main declarations (in `Papers.arxiv_2402_09123`)

- `hasWeakStarSeqContinuousLatticeOps_iff_almostOrderBounded_limited`
- `isLimitedOperator_of_isSemiCompact_of_hasLimitedOrderIntervals`
- `isCompactOperator_of_isSemiCompact_of_compact_Icc`
- `isWeaklyCompact_of_isSemiCompact_of_hasOrderContinuousNorm`
- `isLimitedOperator_of_nonneg_isDunfordPettis_of_isKBSpace_dual`
- `isLimitedOperator_of_nonneg_isWeaklyCompact_of_hasDunfordPettisProperty`
- `id_linfty_isSemiCompact_not_compact_etc`
- `isCompactOperator_of_isSemiCompact_of_hasOrderContinuousNorm`
- `isCompactOperator_of_isOrderBounded_of_isMWeaklyCompact`
- `isCompactOperator_of_isLWeaklyCompact`
- `isCompactOperator_of_isOrderBounded_of_isAlmostDunfordPettis`
- `isCompactOperator_comp_of_isAMCompact_of_isOrderBounded_isAlmostDunfordPettis`
- `id_L2_unitInterval_isWeaklyCompact_not_amc`
- `isOrderLimitedOperator_iff_nonneg`
- `isOrderWeaklyCompactOperator_iff_nonneg`
- `isAMCompactOperator_of_isWeaklyCompact_of_hasLimitedOrderIntervals`
- `isAMCompactOperator_of_isOrderWeaklyCompact_of_hasLimitedOrderIntervals`
- `isAMCompactOperator_of_nonneg_of_hasOrderContinuousNorm_dual_and_codomain`
- `isAMCompactOperator_of_not_containsIsomorphicCopyOfC0`
- `isAMCompactOperator_of_isSemiCompact_of_hasLimitedOrderIntervals`
- `isAMCompactOperator_of_isLWeaklyCompact_of_hasLimitedOrderIntervals`
- `isAMCompactOperator_of_isMWeaklyCompact_of_hasLimitedOrderIntervals`
- `isAMCompactOperator_of_hasOrderContinuousOpNorm_of_hasLimitedOrderIntervals`
- `isCompactOperator_of_nonneg_isWeaklyCompact_of_hasPositiveSchurProperty`
- `isAlmostDunfordPettisOperator_iff_tendsto_zero`
- `hasPositiveSchurProperty_Lp_one`
- `id_L1_unitInterval_aDP_not_DP`
- `isLimitedOperator_of_nonneg_isAlmostDunfordPettis_of_hasWeakStarSeqContinuousLatticeOps`
- `isLimitedOperator_of_isMWeaklyCompact_of_hasWeakStarSeqContinuousLatticeOps`
- `exists_nonneg_compact_limited_not_mwc_of_not_isKBSpace_dual`

## Source correspondence

- `Limited_aLimited_13feb2025_arX.tex`, Section 2, Lemma 2.1:
  `hasWeakStarSeqContinuousLatticeOps_iff_almostOrderBounded_limited`.
- `Limited_aLimited_13feb2025_arX.tex`, Proposition 2.2:
  `isLimitedOperator_of_isSemiCompact_of_hasLimitedOrderIntervals`,
  `isCompactOperator_of_isSemiCompact_of_compact_Icc`,
  `isWeaklyCompact_of_isSemiCompact_of_hasOrderContinuousNorm`.
- `Limited_aLimited_13feb2025_arX.tex`, Corollary 2.3 and Remark
  (L424):
  `isLimitedOperator_of_nonneg_isDunfordPettis_of_isKBSpace_dual`,
  `isLimitedOperator_of_nonneg_isWeaklyCompact_of_hasDunfordPettisProperty`,
  `id_linfty_isSemiCompact_not_compact_etc`.
- `Limited_aLimited_13feb2025_arX.tex`, Corollary 2.4 and Remarks
  (L465–467):
  `isCompactOperator_of_isSemiCompact_of_hasOrderContinuousNorm`,
  `isCompactOperator_of_isOrderBounded_of_isMWeaklyCompact`,
  `isCompactOperator_of_isLWeaklyCompact`,
  `isCompactOperator_of_isOrderBounded_of_isAlmostDunfordPettis`,
  `isCompactOperator_comp_of_isAMCompact_of_isOrderBounded_isAlmostDunfordPettis`,
  `id_L2_unitInterval_isWeaklyCompact_not_amc`.
- `Limited_aLimited_13feb2025_arX.tex`, Definitions (L471–479) and Theorem 2.5:
  `isOrderLimitedOperator_iff_nonneg`, `isOrderWeaklyCompactOperator_iff_nonneg`,
  `isAMCompactOperator_of_isWeaklyCompact_of_hasLimitedOrderIntervals`,
  `isAMCompactOperator_of_isOrderWeaklyCompact_of_hasLimitedOrderIntervals`,
  `isAMCompactOperator_of_nonneg_of_hasOrderContinuousNorm_dual_and_codomain`,
  `isAMCompactOperator_of_not_containsIsomorphicCopyOfC0`.
- `Limited_aLimited_13feb2025_arX.tex`, Corollary 2.6:
  `isAMCompactOperator_of_isSemiCompact_of_hasLimitedOrderIntervals`,
  `isAMCompactOperator_of_isLWeaklyCompact_of_hasLimitedOrderIntervals`,
  `isAMCompactOperator_of_isMWeaklyCompact_of_hasLimitedOrderIntervals`,
  `isAMCompactOperator_of_hasOrderContinuousOpNorm_of_hasLimitedOrderIntervals`.
- `Limited_aLimited_13feb2025_arX.tex`, Corollary 2.7:
  `isCompactOperator_of_nonneg_isWeaklyCompact_of_hasPositiveSchurProperty`.
- `Limited_aLimited_13feb2025_arX.tex`, Definition 2.8 and Remark (L591):
  `isAlmostDunfordPettisOperator_iff_tendsto_zero`, `hasPositiveSchurProperty_Lp_one`,
  `id_L1_unitInterval_aDP_not_DP`.
- `Limited_aLimited_13feb2025_arX.tex`, Theorem 2.9:
  `isLimitedOperator_of_nonneg_isAlmostDunfordPettis_of_hasWeakStarSeqContinuousLatticeOps`,
  `isLimitedOperator_of_isMWeaklyCompact_of_hasWeakStarSeqContinuousLatticeOps`.
- `Limited_aLimited_13feb2025_arX.tex`, Example 2.10:
  `exists_nonneg_compact_limited_not_mwc_of_not_isKBSpace_dual`.
-/

public section

namespace Papers.arxiv_2402_09123

open BanachLattice Bornology Filter MeasureTheory Metric Set Topology
open PaperLib.BanachLattice
open scoped ENNReal NNReal Pointwise BoundedContinuousFunction

/-! ### Lemma 2.1 and Proposition 2.2 -/

section Lemma2_1AndProp2_2

/-- **Lemma 2.1**: For a Banach lattice `E`, the lattice operations of `E*` are weak*-sequentially
continuous if and only if every almost order bounded subset of `E` is limited. -/
theorem hasWeakStarSeqContinuousLatticeOps_iff_almostOrderBounded_limited
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E] :
    HasWeakStarSeqContinuousLatticeOps E ↔
      ∀ ⦃A : Set E⦄, IsAlmostOrderBoundedSet A → IsLimitedSet A :=
  hasWeakStarSeqContinuousLatticeOps_iff_forall_isAlmostOrderBoundedSet

/-- **Proposition 2.2(i)**: Every semi-compact operator `T : X →L[ℝ] F` into a Banach lattice `F`
with limited order intervals is limited. -/
theorem isLimitedOperator_of_isSemiCompact_of_hasLimitedOrderIntervals
    {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [CompleteSpace F] [HasLimitedOrderIntervals F]
    {T : X →L[ℝ] F} (hT : T.IsSemiCompactOperator) : T.IsLimitedOperator := by
  rw [ContinuousLinearMap.isLimitedOperator_iff]
  refine isLimitedSet_of_forall_subset_add_closedBall fun ε hε ↦ ?_
  obtain ⟨u, _, hu⟩ := ContinuousLinearMap.isSemiCompactOperator_iff.mp hT ε hε
  exact ⟨Set.Icc (-u) u, HasLimitedOrderIntervals.isLimitedSet_Icc (-u) u, hu⟩

/-- **Proposition 2.2(ii)**: Every semi-compact operator `T : X →L[ℝ] F` into a Banach lattice `F`
with compact order intervals is compact. -/
theorem isCompactOperator_of_isSemiCompact_of_compact_Icc
    {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [CompleteSpace F]
    (hIcc : ∀ a b : F, IsCompact (Set.Icc a b))
    {T : X →L[ℝ] F} (hT : T.IsSemiCompactOperator) : IsCompactOperator T := by
  refine (isCompactOperator_iff_totallyBounded_image_closedBall (T : X →ₗ[ℝ] F) one_pos).mpr ?_
  refine totallyBounded_of_forall_subset_add_closedBall fun ε hε ↦ ?_
  obtain ⟨u, _, hu⟩ := ContinuousLinearMap.isSemiCompactOperator_iff.mp hT ε hε
  exact ⟨Set.Icc (-u) u, (hIcc (-u) u).totallyBounded, hu⟩

/-- **Proposition 2.2(iii)**: Every semi-compact operator `T : X →L[ℝ] F` into a Banach lattice `F`
with order-continuous norm is weakly compact. -/
theorem isWeaklyCompact_of_isSemiCompact_of_hasOrderContinuousNorm
    {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] [HasOrderContinuousNorm F]
    {T : X →L[ℝ] F} (hT : T.IsSemiCompactOperator) : T.IsWeaklyCompact := by
  rw [← ContinuousLinearMap.isCollectivelyWeaklyCompact_singleton_iff]
  exact (ContinuousLinearMap.isCollectivelySemiCompact_singleton_iff.mpr
    hT).isCollectivelyWeaklyCompact_of_hasOrderContinuousNorm

end Lemma2_1AndProp2_2

/-! ### Corollary 2.3 and Semi-Compactness on `ℓ^∞` -/

section Corollary2_3

/-- **Corollary 2.3(i)**: If `OrderedDual E` is a KB-space and `F` has limited order intervals,
then every positive Dunford–Pettis operator `T : E →L[ℝ] F` is limited. -/
theorem isLimitedOperator_of_nonneg_isDunfordPettis_of_isKBSpace_dual
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [IsKBSpace (OrderedDual E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [HasSolidNorm F] [CompleteSpace F] [HasLimitedOrderIntervals F]
    {T : E →L[ℝ] F} (hT_pos : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) (hDP : T.IsDunfordPettis) :
    T.IsLimitedOperator := by
  have : HasOrderContinuousNorm (OrderedDual E) := IsKBSpace.hasOrderContinuousNorm
  have hreg : T.IsRegularOperator := ⟨T, 0, hT_pos, fun _ _ ↦ le_rfl, (sub_zero T).symm⟩
  have hsc : T.IsSemiCompactOperator :=
    hreg.isOrderBoundedOperator.isSemiCompactOperator_of_isAlmostDunfordPettisOperator
      hDP.isAlmostDunfordPettisOperator
  exact isLimitedOperator_of_isSemiCompact_of_hasLimitedOrderIntervals hsc

/-- **Corollary 2.3(ii)**: If `OrderedDual E` is a KB-space, `E` has the Dunford–Pettis property,
and `F` has limited order intervals, then every positive weakly compact operator `T : E →L[ℝ] F`
is limited. -/
theorem isLimitedOperator_of_nonneg_isWeaklyCompact_of_hasDunfordPettisProperty
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [IsKBSpace (OrderedDual E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [HasSolidNorm F] [CompleteSpace F] [HasLimitedOrderIntervals F]
    (hDPP : TauCeti.HasDunfordPettisProperty ℝ E)
    {T : E →L[ℝ] F} (hT_pos : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) (hW : T.IsWeaklyCompact) :
    T.IsLimitedOperator :=
  isLimitedOperator_of_nonneg_isDunfordPettis_of_isKBSpace_dual hT_pos (hDPP.isDunfordPettis hW)

private noncomputable def bcfSingle (n : ℕ) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun k ↦ if k = n then (1 : ℝ) else 0, continuous_of_discreteTopology⟩ 1
    fun k j ↦ by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      split_ifs <;> norm_num

private lemma bcfSingle_apply (n k : ℕ) : bcfSingle n k = if k = n then (1 : ℝ) else 0 := rfl

private lemma norm_bcfSingle (n : ℕ) : ‖bcfSingle n‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun k ↦ ?_
    rw [bcfSingle_apply, Real.norm_eq_abs]
    split_ifs <;> norm_num
  · have h := BoundedContinuousFunction.norm_coe_le_norm (bcfSingle n) n
    simpa [bcfSingle_apply] using h

private lemma isDisjointSeq_bcfSingle : IsDisjointSeq bcfSingle := by
  intro m n hmn
  ext k
  change min |(bcfSingle m k)| |(bcfSingle n k)| = 0
  rw [bcfSingle_apply, bcfSingle_apply]
  split_ifs with hm hn
  · exact False.elim (hmn (hm.symm.trans hn))
  · simp
  · simp
  · simp

/-- **Remark (L424)**: The identity operator on `ℓ^∞ = (ℕ →ᵇ ℝ)` is semi-compact, yet it is
neither compact, weakly compact, L-weakly compact, nor M-weakly compact. -/
theorem id_linfty_isSemiCompact_not_compact_etc :
    let idL := ContinuousLinearMap.id ℝ (ℕ →ᵇ ℝ)
    idL.IsSemiCompactOperator ∧ ¬ IsCompactOperator idL ∧ ¬ idL.IsWeaklyCompact ∧
      ¬ idL.IsLWeaklyCompactOperator ∧ ¬ idL.IsMWeaklyCompactOperator := by
  intro idL
  have hid_sc : idL.IsSemiCompactOperator := by
    rw [ContinuousLinearMap.isSemiCompactOperator_iff]
    let oneB : ℕ →ᵇ ℝ := BoundedContinuousFunction.const ℕ 1
    refine (isAlmostOrderBoundedSet_Icc (-oneB) oneB).subset ?_
    rintro _ ⟨f, hf, rfl⟩
    have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · have hk := abs_le.mp ((Real.norm_eq_abs (f k)).symm.trans_le
        ((f.norm_coe_le_norm k).trans hf1))
      exact hk.1
    · have hk := abs_le.mp ((Real.norm_eq_abs (f k)).symm.trans_le
        ((f.norm_coe_le_norm k).trans hf1))
      exact hk.2
  have hnot_wc : ¬ idL.IsWeaklyCompact := by
    intro hwc
    have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (ℕ →ᵇ ℝ)) :=
      ContinuousLinearMap.isWeaklyCompact_id_iff.mp hwc
    have hKB : IsKBSpace (ℕ →ᵇ ℝ) := isKBSpace_of_surjective_inclusionInDoubleDual hrefl
    have hOC : HasOrderContinuousNorm (ℕ →ᵇ ℝ) := @IsKBSpace.hasOrderContinuousNorm _ _ _ _ _ hKB
    exact BoundedContinuousFunction.not_hasOrderContinuousNorm_nat hOC
  have hnot_cpt : ¬ IsCompactOperator idL := fun hc ↦ hnot_wc hc.isWeaklyCompact
  have hnot_mwc : ¬ idL.IsMWeaklyCompactOperator := by
    intro hmwc
    have hlim := hmwc isDisjointSeq_bcfSingle (isBounded_iff_forall_norm_le.mpr ⟨1, by
      rintro _ ⟨n, rfl⟩; exact (norm_bcfSingle n).le⟩)
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto' hlim fun n ↦ by
      simp [idL, norm_bcfSingle]
    linarith
  have hnot_lwc : ¬ idL.IsLWeaklyCompactOperator := by
    intro hlwc
    have hmem : ∀ n : ℕ, bcfSingle n ∈ solidHull ((idL : (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ)) ''
        Metric.closedBall 0 1) := fun n ↦
      ⟨bcfSingle n, ⟨bcfSingle n, mem_closedBall_zero_iff.mpr (norm_bcfSingle n).le, rfl⟩,
        le_rfl⟩
    have hlim := hlwc.2 bcfSingle hmem isDisjointSeq_bcfSingle
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto' hlim fun n ↦ by simp [norm_bcfSingle]
    linarith
  exact ⟨hid_sc, hnot_cpt, hnot_wc, hnot_lwc, hnot_mwc⟩

end Corollary2_3

/-! ### Corollary 2.4, Composition Remark, and Non-AM-Compactness of `I_{L^2[0,1]}` -/

section Corollary2_4

/-- **Corollary 2.4(i)**: If `F` has order-continuous norm and limited order intervals, then
every semi-compact operator `T : E →L[ℝ] F` is compact. -/
theorem isCompactOperator_of_isSemiCompact_of_hasOrderContinuousNorm
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    [HasOrderContinuousNorm F] [HasLimitedOrderIntervals F]
    {T : E →L[ℝ] F} (hT : T.IsSemiCompactOperator) : IsCompactOperator T := by
  have : HasGelfandPhillipsProperty F := hasGelfandPhillipsProperty_of_hasOrderContinuousNorm
  have hlim : T.IsLimitedOperator :=
    isLimitedOperator_of_isSemiCompact_of_hasLimitedOrderIntervals hT
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (T : E →ₗ[ℝ] F) one_pos).mpr ?_
  exact hlim.isCompact_closure

/-- **Corollary 2.4(ii)**: If `F` has order-continuous norm and limited order intervals, then
every order-bounded M-weakly compact operator `T : E →L[ℝ] F` is compact. -/
theorem isCompactOperator_of_isOrderBounded_of_isMWeaklyCompact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    [HasOrderContinuousNorm F] [HasLimitedOrderIntervals F]
    {T : E →L[ℝ] F} (hOB : T.IsOrderBoundedOperator) (hMwc : T.IsMWeaklyCompactOperator) :
    IsCompactOperator T :=
  isCompactOperator_of_isSemiCompact_of_hasOrderContinuousNorm
    (hOB.isSemiCompactOperator_of_isMWeaklyCompactOperator hMwc)

/-- **Corollary 2.4(iii)**: If `F` has order-continuous norm and limited order intervals, then
every L-weakly compact operator `T : E →L[ℝ] F` is compact. -/
theorem isCompactOperator_of_isLWeaklyCompact
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    [HasOrderContinuousNorm F] [HasLimitedOrderIntervals F]
    {T : E →L[ℝ] F} (hLwc : T.IsLWeaklyCompactOperator) : IsCompactOperator T :=
  isCompactOperator_of_isSemiCompact_of_hasOrderContinuousNorm hLwc.isSemiCompactOperator

/-- **Corollary 2.4(iv)**: If `OrderedDual E` and `F` have order-continuous norms and `F` has
limited order intervals, then every order-bounded almost Dunford–Pettis operator `T : E →L[ℝ] F`
is compact. -/
theorem isCompactOperator_of_isOrderBounded_of_isAlmostDunfordPettis
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [HasOrderContinuousNorm (OrderedDual E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    [HasOrderContinuousNorm F] [HasLimitedOrderIntervals F]
    {T : E →L[ℝ] F} (hOB : T.IsOrderBoundedOperator) (hADP : T.IsAlmostDunfordPettisOperator) :
    IsCompactOperator T :=
  isCompactOperator_of_isSemiCompact_of_hasOrderContinuousNorm
    (hOB.isSemiCompactOperator_of_isAlmostDunfordPettisOperator hADP)

/-- **Remark (L465)**: If `OrderedDual E` is a KB-space, `T : E →L[ℝ] F` is order-bounded and
almost Dunford–Pettis, and `S : F →L[ℝ] G` is AM-compact into a Banach space `G`, then `S.comp T`
is compact. -/
theorem isCompactOperator_comp_of_isAMCompact_of_isOrderBounded_isAlmostDunfordPettis
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [IsKBSpace (OrderedDual E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [HasSolidNorm F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {T : E →L[ℝ] F} {S : F →L[ℝ] G}
    (hOB : T.IsOrderBoundedOperator) (hADP : T.IsAlmostDunfordPettisOperator)
    (hAM : S.IsAMCompactOperator) : IsCompactOperator (S.comp T) := by
  have : HasOrderContinuousNorm (OrderedDual E) := IsKBSpace.hasOrderContinuousNorm
  have hsc : T.IsSemiCompactOperator :=
    hOB.isSemiCompactOperator_of_isAlmostDunfordPettisOperator hADP
  refine (isCompactOperator_iff_totallyBounded_image_closedBall
    ((S.comp T : E →ₗ[ℝ] G)) one_pos).mpr ?_
  refine totallyBounded_of_forall_subset_add_closedBall fun ε hε ↦ ?_
  let δ : ℝ := ε / (‖S‖ + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨u, _, hu⟩ := ContinuousLinearMap.isSemiCompactOperator_iff.mp hsc δ hδ
  refine ⟨(S : F → G) '' Set.Icc (-u) u, (hAM (-u) u).totallyBounded.subset subset_closure, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hyIcc, w, hwBall, hxyw⟩ := hu ⟨x, hx, rfl⟩
  refine ⟨S y, ⟨y, hyIcc, rfl⟩, S w, mem_closedBall_zero_iff.mpr ?_, ?_⟩
  · have hw : ‖w‖ ≤ δ := mem_closedBall_zero_iff.mp hwBall
    calc ‖S w‖ ≤ ‖S‖ * ‖w‖ := S.le_opNorm w
      _ ≤ ‖S‖ * δ := mul_le_mul_of_nonneg_left hw (norm_nonneg S)
      _ = (‖S‖ / (‖S‖ + 1)) * ε := by dsimp [δ]; ring
      _ ≤ 1 * ε := by
          refine mul_le_mul_of_nonneg_right ?_ hε.le
          rw [div_le_one (by positivity)]
          linarith
      _ = ε := one_mul ε
  · change S y + S w = S (T x)
    rw [← map_add]
    exact congrArg S hxyw

end Corollary2_4

/-! ### Trigonometric `L^p([0, 1])` Helpers for `L²` and `L¹` Counterexamples -/

section TrigLpHelpers

private noncomputable abbrev unitMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma unitMeasure_univ : unitMeasure Set.univ = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private lemma isFiniteMeasure_unitMeasure : IsFiniteMeasure unitMeasure :=
  ⟨by rw [unitMeasure_univ]; exact ENNReal.one_lt_top⟩

private lemma integral_cos_two_pi_int (k : ℤ) :
    (∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * t)) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hkc : (2 * Real.pi * (k : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℝ := fun t ↦ Real.sin (2 * Real.pi * (k : ℝ) * t) / (2 * Real.pi * (k : ℝ))
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Real.cos (2 * Real.pi * (k : ℝ) * x)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t ↦ 2 * Real.pi * (k : ℝ) * t) (2 * Real.pi * (k : ℝ)) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * (k : ℝ))
      have h2 := ((Real.hasDerivAt_sin _).comp x h1).div_const (2 * Real.pi * (k : ℝ))
      refine h2.congr_deriv ?_
      change Real.cos (2 * Real.pi * (k : ℝ) * x) * (2 * Real.pi * (k : ℝ)) /
          (2 * Real.pi * (k : ℝ)) = Real.cos (2 * Real.pi * (k : ℝ) * x)
      exact mul_div_cancel_right₀ _ hkc
    have hint : IntervalIntegrable (fun t ↦ Real.cos (2 * Real.pi * (k : ℝ) * t)) volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsin1 : Real.sin (2 * Real.pi * (k : ℝ) * 1) = 0 := by
      rw [mul_one, show 2 * Real.pi * (k : ℝ) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi (2 * k)
    dsimp [F]
    rw [hsin1, mul_zero, Real.sin_zero, zero_div, sub_self]

private noncomputable def sinFun (n : ℕ) (t : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t)

private lemma continuous_sinFun (n : ℕ) : Continuous (sinFun n) :=
  Real.continuous_sin.comp (continuous_const.mul continuous_id)

private lemma memLp_sinFun (p : ℝ≥0∞) (n : ℕ) : MemLp (sinFun n) p unitMeasure := by
  have : IsFiniteMeasure unitMeasure := isFiniteMeasure_unitMeasure
  exact MemLp.of_bound (continuous_sinFun n).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)

private noncomputable def sinLp (p : ℝ≥0∞) (n : ℕ) : Lp ℝ p unitMeasure :=
  (memLp_sinFun p n).toLp (sinFun n)

private lemma coeFn_sinLp (p : ℝ≥0∞) (n : ℕ) :
    (sinLp p n : ℝ → ℝ) =ᵐ[unitMeasure] sinFun n :=
  (memLp_sinFun p n).coeFn_toLp

private lemma memLp_oneFun (p : ℝ≥0∞) : MemLp (fun _ : ℝ ↦ (1 : ℝ)) p unitMeasure := by
  have : IsFiniteMeasure unitMeasure := isFiniteMeasure_unitMeasure
  exact memLp_const 1

private noncomputable def oneLp (p : ℝ≥0∞) : Lp ℝ p unitMeasure :=
  (memLp_oneFun p).toLp (fun _ ↦ 1)

private lemma sinLp_mem_Icc (p : ℝ≥0∞) (n : ℕ) :
    sinLp p n ∈ Set.Icc (-oneLp p) (oneLp p) := by
  have h1 : (oneLp p : ℝ → ℝ) =ᵐ[unitMeasure] fun _ ↦ (1 : ℝ) := (memLp_oneFun p).coeFn_toLp
  have hneg : ((-oneLp p : Lp ℝ p unitMeasure) : ℝ → ℝ) =ᵐ[unitMeasure] fun _ ↦ (-1 : ℝ) := by
    filter_upwards [Lp.coeFn_neg (oneLp p), h1] with t ht ht1
    rw [ht, Pi.neg_apply, ht1]
  refine ⟨(Lp.coeFn_le (-oneLp p) (sinLp p n)).mp ?_,
    (Lp.coeFn_le (sinLp p n) (oneLp p)).mp ?_⟩
  · filter_upwards [hneg, coeFn_sinLp p n] with t ht hst
    rw [ht, hst]
    exact (abs_le.mp (Real.abs_sin_le_one _)).1
  · filter_upwards [coeFn_sinLp p n, h1] with t hst ht
    rw [hst, ht]
    exact (abs_le.mp (Real.abs_sin_le_one _)).2

private lemma integral_sinFun_mul (n m : ℕ) :
    (∫ t in (0 : ℝ)..1, sinFun n t * sinFun m t) = if n = m then (1 / 2 : ℝ) else 0 := by
  have hprod : ∀ t : ℝ, sinFun n t * sinFun m t =
      (Real.cos (2 * Real.pi * (((n : ℤ) - (m : ℤ)) : ℝ) * t) -
        Real.cos (2 * Real.pi * (((n : ℤ) + (m : ℤ) + 2 : ℤ) : ℝ) * t)) / 2 := fun t ↦ by
    dsimp [sinFun]
    have hsub_arg : 2 * Real.pi * ((n : ℝ) + 1) * t - 2 * Real.pi * ((m : ℝ) + 1) * t =
        2 * Real.pi * (((n : ℤ) - (m : ℤ)) : ℝ) * t := by push_cast; ring
    have hadd_arg : 2 * Real.pi * ((n : ℝ) + 1) * t + 2 * Real.pi * ((m : ℝ) + 1) * t =
        2 * Real.pi * (((n : ℤ) + (m : ℤ) + 2 : ℤ) : ℝ) * t := by push_cast; ring
    have hcs : Real.cos (2 * Real.pi * (((n : ℤ) - (m : ℤ)) : ℝ) * t) =
        Real.cos (2 * Real.pi * ((n : ℝ) + 1) * t) *
          Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t) +
        Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t) *
          Real.sin (2 * Real.pi * ((m : ℝ) + 1) * t) := by
      rw [← hsub_arg]; exact Real.cos_sub _ _
    have hca : Real.cos (2 * Real.pi * (((n : ℤ) + (m : ℤ) + 2 : ℤ) : ℝ) * t) =
        Real.cos (2 * Real.pi * ((n : ℝ) + 1) * t) *
          Real.cos (2 * Real.pi * ((m : ℝ) + 1) * t) -
        Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t) *
          Real.sin (2 * Real.pi * ((m : ℝ) + 1) * t) := by
      rw [← hadd_arg]; exact Real.cos_add _ _
    linarith
  have hint1 : IntervalIntegrable
      (fun t ↦ Real.cos (2 * Real.pi * (((n : ℤ) - (m : ℤ)) : ℝ) * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun t ↦ Real.cos (2 * Real.pi * (((n : ℤ) + (m : ℤ) + 2 : ℤ) : ℝ) * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  simp_rw [hprod]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hint1 hint2]
  have hI1 : (∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * (((n : ℤ) - (m : ℤ)) : ℝ) * t)) =
      if ((n : ℤ) - (m : ℤ)) = 0 then 1 else 0 := by
    simpa [Int.cast_sub] using integral_cos_two_pi_int ((n : ℤ) - (m : ℤ))
  have hI2 :
      (∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * (((n : ℤ) + (m : ℤ) + 2 : ℤ) : ℝ) * t)) =
        0 := by
    have h := integral_cos_two_pi_int ((n : ℤ) + (m : ℤ) + 2)
    have hne : (n : ℤ) + (m : ℤ) + 2 ≠ 0 := by omega
    simpa [hne, Int.cast_add, Int.cast_ofNat] using h
  rw [hI1, hI2, sub_zero]
  by_cases hnm : n = m
  · subst hnm; simp
  · have hsub : ((n : ℤ) - (m : ℤ)) ≠ 0 := by omega
    simp [hnm, hsub]

private lemma inner_sinLp2 (n m : ℕ) :
    inner ℝ (sinLp 2 n) (sinLp 2 m) = if n = m then (1 / 2 : ℝ) else 0 := by
  rw [L2.inner_def]
  have hcongr : (∫ t, inner ℝ ((sinLp 2 n : ℝ → ℝ) t) ((sinLp 2 m : ℝ → ℝ) t) ∂unitMeasure) =
      ∫ t in Set.Icc (0 : ℝ) 1, sinFun n t * sinFun m t := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_sinLp 2 n, coeFn_sinLp 2 m] with t hn hm
    rw [hn, hm, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hcongr, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact integral_sinFun_mul n m

private lemma orthonormal_trigWave :
    Orthonormal ℝ (fun n : ℕ ↦ Real.sqrt 2 • sinLp 2 n) := by
  rw [orthonormal_iff_ite]
  intro n m
  simp only [inner_smul_left, inner_smul_right, conj_trivial, inner_sinLp2]
  split_ifs with h
  · have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
    linarith [show Real.sqrt 2 * (Real.sqrt 2 * (1 / 2 : ℝ)) =
        (Real.sqrt 2 * Real.sqrt 2) * (1 / 2) by ring]
  · simp

/-- **Remark (L467)**: The identity operator on `L²([0, 1])` is weakly compact (since `L²` is
reflexive), yet it is not AM-compact (`(sinLp 2 n)` lies in `[-1, 1]` with pairwise `L²`-distance
`1`). -/
theorem id_L2_unitInterval_isWeaklyCompact_not_amc :
    let idL2 := ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    idL2.IsWeaklyCompact ∧ ¬ idL2.IsAMCompactOperator := by
  intro idL2
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨h12⟩
  have hwc : idL2.IsWeaklyCompact :=
    ContinuousLinearMap.isWeaklyCompact_id_iff.mpr
      (MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := ℝ) (p := 2)
        (μ := unitMeasure) (by norm_num) (by norm_num))
  have hnot_amc : ¬ idL2.IsAMCompactOperator := by
    intro hamc
    have htb : TotallyBounded (Set.Icc (-oneLp 2) (oneLp 2)) := by
      simpa [idL2] using (hamc (-oneLp 2) (oneLp 2)).totallyBounded.subset subset_closure
    obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb (1 / 2) (by positivity)
    have hmem : ∀ n : ℕ, ∃ y ∈ t, sinLp 2 n ∈ Metric.ball y (1 / 2) := fun n ↦ by
      have hin := sinLp_mem_Icc 2 n
      simpa only [mem_iUnion, exists_prop] using ht_cov hin
    choose c hc_mem hc_ball using hmem
    have : Finite ↥t := ht_fin
    obtain ⟨n, m, hnm, hce⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (⟨c k, hc_mem k⟩ : ↥t))
    have hc_eq : c n = c m := congrArg Subtype.val hce
    have hdist_lt : ‖sinLp 2 n - sinLp 2 m‖ < 1 := by
      rw [← dist_eq_norm]
      have hd1 : dist (sinLp 2 n) (c n) < 1 / 2 := mem_ball.mp (hc_ball n)
      have hd2 : dist (c n) (sinLp 2 m) < 1 / 2 := by
        rw [hc_eq, dist_comm]; exact mem_ball.mp (hc_ball m)
      linarith [dist_triangle (sinLp 2 n) (c n) (sinLp 2 m)]
    have hsq_eq : ‖sinLp 2 n - sinLp 2 m‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_sinLp2 n n, inner_sinLp2 n m, inner_sinLp2 m n, inner_sinLp2 m m]
      simp [hnm, hnm.symm]
      norm_num
    have hsq_lt : ‖sinLp 2 n - sinLp 2 m‖ ^ 2 < 1 ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (sinLp 2 n - sinLp 2 m)]) hdist_lt
    linarith
  exact ⟨hwc, hnot_amc⟩

end TrigLpHelpers

/-! ### Definitions (L471–479), Theorem 2.5, Corollaries 2.6 and 2.7 -/

section Theorem2_5AndCorollaries

/-- **Definition (L474)**: `T : E →L[ℝ] Y` is order-limited iff `T '' Set.Icc 0 x` is limited
for every `x ≥ 0`. -/
theorem isOrderLimitedOperator_iff_nonneg
    {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : E →L[ℝ] Y} :
    T.IsOrderLimitedOperator ↔
      ∀ ⦃x : E⦄, 0 ≤ x → IsLimitedSet ((T : E → Y) '' Set.Icc 0 x) := by
  rw [ContinuousLinearMap.isOrderLimitedOperator_iff_symm]
  refine ⟨fun h x hx ↦ (h hx).subset (image_mono fun z hz ↦ ⟨(neg_nonpos.mpr hx).trans hz.1, hz.2⟩),
    fun h u hu ↦ ?_⟩
  have h2u : 0 ≤ u + u := add_nonneg hu hu
  have hlim : IsLimitedSet (((-T u) + ·) '' ((T : E → Y) '' Set.Icc 0 (u + u))) :=
    (h h2u).add_left (-T u)
  refine hlim.subset ?_
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨T (z + u), ⟨z + u, ⟨?_, add_le_add hz.2 le_rfl⟩, rfl⟩, ?_⟩
  · simpa only [neg_add_cancel] using add_le_add hz.1 (le_rfl : u ≤ u)
  · dsimp only
    rw [map_add, add_comm (T z) (T u), ← add_assoc, neg_add_cancel, zero_add]

/-- **Definition (L477)**: `T : E →L[ℝ] Y` is order-weakly compact iff `T '' Set.Icc 0 x` is
relatively weakly compact for every `x ≥ 0`. -/
theorem isOrderWeaklyCompactOperator_iff_nonneg
    {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : E →L[ℝ] Y} :
    T.IsOrderWeaklyCompactOperator ↔
      ∀ ⦃x : E⦄, 0 ≤ x →
        IsCompact (closure (toWeakSpace ℝ Y '' ((T : E → Y) '' Set.Icc 0 x))) := by
  rw [ContinuousLinearMap.isOrderWeaklyCompactOperator_iff_symm]
  refine ⟨fun h x hx ↦ (h hx).of_isClosed_subset isClosed_closure
    (closure_mono (image_mono (image_mono fun z hz ↦
      ⟨(neg_nonpos.mpr hx).trans hz.1, hz.2⟩))), fun h u hu ↦ ?_⟩
  have h2u : 0 ≤ u + u := add_nonneg hu hu
  let τ : WeakSpace ℝ Y ≃ₜ WeakSpace ℝ Y := Homeomorph.addLeft (toWeakSpace ℝ Y (-T u))
  have hcpt : IsCompact (closure (τ '' (toWeakSpace ℝ Y ''
      ((T : E → Y) '' Set.Icc 0 (u + u))))) := by
    rw [← τ.image_closure]
    exact (h h2u).image τ.continuous
  refine hcpt.of_isClosed_subset isClosed_closure (closure_mono ?_)
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨toWeakSpace ℝ Y (T (z + u)), ⟨T (z + u), ⟨z + u, ⟨?_, add_le_add hz.2 le_rfl⟩, rfl⟩,
    rfl⟩, ?_⟩
  · simpa only [neg_add_cancel] using add_le_add hz.1 (le_rfl : u ≤ u)
  · dsimp [τ]
    rw [← map_add]
    congr 1
    rw [map_add, add_comm (T z) (T u), ← add_assoc, neg_add_cancel, zero_add]

/-- **Theorem 2.5(i)**: If `E` has limited order intervals, then every weakly compact operator
`T : E →L[ℝ] Y` is AM-compact. -/
theorem isAMCompactOperator_of_isWeaklyCompact_of_hasLimitedOrderIntervals
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [HasLimitedOrderIntervals E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {T : E →L[ℝ] Y} (hT : T.IsWeaklyCompact) : T.IsAMCompactOperator :=
  hT.isAMCompactOperator_of_hasLimitedOrderIntervals

/-- **Theorem 2.5(ii)**: If `E` has limited order intervals, then every order-weakly compact
operator `T : E →L[ℝ] Y` is AM-compact. -/
theorem isAMCompactOperator_of_isOrderWeaklyCompact_of_hasLimitedOrderIntervals
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [HasLimitedOrderIntervals E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {T : E →L[ℝ] Y} (hT : T.IsOrderWeaklyCompactOperator) : T.IsAMCompactOperator :=
  hT.isAMCompactOperator_of_hasLimitedOrderIntervals

/-- **Theorem 2.5(iii)**: If `E` has limited order intervals and `F` has order-continuous norm,
then every positive operator `T : E →L[ℝ] F` is AM-compact (without even needing
order-continuous norm on `OrderedDual E`). -/
theorem isAMCompactOperator_of_nonneg_of_hasOrderContinuousNorm_dual_and_codomain
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [HasLimitedOrderIntervals E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] [HasOrderContinuousNorm F]
    {T : E →L[ℝ] F} (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) : T.IsAMCompactOperator :=
  ContinuousLinearMap.isAMCompactOperator_of_nonneg_of_hasLimitedOrderIntervals hT

/-- **Theorem 2.5(iv)**: If `E` has limited order intervals and `Y` contains no isomorphic copy
of `c₀`, then every `T : E →L[ℝ] Y` is AM-compact (without even needing `OrderedDual E` to be
a KB-space). -/
theorem isAMCompactOperator_of_not_containsIsomorphicCopyOfC0
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [HasLimitedOrderIntervals E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (hno : ¬ ContainsIsomorphicCopyOfC0 Y) (T : E →L[ℝ] Y) : T.IsAMCompactOperator :=
  (ContinuousLinearMap.IsOrderWeaklyCompactOperator.of_not_containsIsomorphicCopyOfC0
    hno T).isAMCompactOperator_of_hasLimitedOrderIntervals

/-- **Corollary 2.6(i)**: If `E` has limited order intervals and `F` has order-continuous norm,
then every semi-compact (in particular, every positive semi-compact) operator `T : E →L[ℝ] F` is
AM-compact. -/
theorem isAMCompactOperator_of_isSemiCompact_of_hasLimitedOrderIntervals
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [HasLimitedOrderIntervals E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] [HasOrderContinuousNorm F]
    {T : E →L[ℝ] F} (hT : T.IsSemiCompactOperator) : T.IsAMCompactOperator :=
  (isWeaklyCompact_of_isSemiCompact_of_hasOrderContinuousNorm
    hT).isAMCompactOperator_of_hasLimitedOrderIntervals

/-- **Corollary 2.6(ii) (L-weakly compact case)**: If `E` has limited order intervals, then every
L-weakly compact operator `T : E →L[ℝ] F` into a Banach lattice `F` is AM-compact (without even
needing order-continuous norm on `F`). -/
theorem isAMCompactOperator_of_isLWeaklyCompact_of_hasLimitedOrderIntervals
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [HasLimitedOrderIntervals E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    {T : E →L[ℝ] F} (hT : T.IsLWeaklyCompactOperator) : T.IsAMCompactOperator :=
  hT.isWeaklyCompact.isAMCompactOperator_of_hasLimitedOrderIntervals

/-- **Corollary 2.6(ii) (M-weakly compact case)**: If `E` has limited order intervals, then every
M-weakly compact operator `T : E →L[ℝ] F` into a Banach space `F` is AM-compact (without even
needing lattice structure or order-continuous norm on `F`). -/
theorem isAMCompactOperator_of_isMWeaklyCompact_of_hasLimitedOrderIntervals
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [HasLimitedOrderIntervals E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : E →L[ℝ] F} (hT : T.IsMWeaklyCompactOperator) : T.IsAMCompactOperator :=
  hT.isWeaklyCompact.isAMCompactOperator_of_hasLimitedOrderIntervals

/-- **Corollary 2.6(iii)**: If `E` has limited order intervals and `F` has order-continuous norm,
then every operator `T : E →L[ℝ] F` with order-continuous operator norm is AM-compact. -/
theorem isAMCompactOperator_of_hasOrderContinuousOpNorm_of_hasLimitedOrderIntervals
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [HasLimitedOrderIntervals E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] [HasOrderContinuousNorm F]
    {T : E →L[ℝ] F} (hT : T.HasOrderContinuousOpNorm) : T.IsAMCompactOperator :=
  isAMCompactOperator_of_isLWeaklyCompact_of_hasLimitedOrderIntervals
    hT.isLWeaklyCompactOperator_and_isMWeaklyCompactOperator.1

/-- **Corollary 2.7**: If `OrderedDual E` is a KB-space, `E` has limited order intervals, and `F`
has the positive Schur property, then every positive weakly compact operator `T : E →L[ℝ] F` is
compact. -/
theorem isCompactOperator_of_nonneg_isWeaklyCompact_of_hasPositiveSchurProperty
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [IsKBSpace (OrderedDual E)] [HasLimitedOrderIntervals E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [HasSolidNorm F] [CompleteSpace F] [HasPositiveSchurProperty F]
    {T : E →L[ℝ] F} (hT_pos : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) (hT_wc : T.IsWeaklyCompact) :
    IsCompactOperator T := by
  have hAM : T.IsAMCompactOperator :=
    hT_wc.isAMCompactOperator_of_hasLimitedOrderIntervals
  have hMwc : T.IsMWeaklyCompactOperator := by
    rw [ContinuousLinearMap.isMWeaklyCompactOperator_iff]
    intro x hx_disj hx_bdd
    have h_abs_bdd : Bornology.IsBounded (range fun n ↦ |x n|) := by
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
      refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
      rintro _ ⟨n, rfl⟩
      rw [norm_abs_eq_norm]
      exact hC (x n) (mem_range_self n)
    have h_abs_wk : Tendsto (fun n ↦ toWeakSpace ℝ E |x n|) atTop (𝓝 0) :=
      (isKBSpace_orderedDual_iff_forall_isDisjointSeq_tendsto_toWeakSpace.mp inferInstance)
        (fun n ↦ |x n|) h_abs_bdd hx_disj.abs
    have hT_abs_wk : Tendsto (fun n ↦ toWeakSpace ℝ F (T |x n|)) atTop (𝓝 0) := by
      have h0 : (0 : WeakSpace ℝ F) = toWeakSpace ℝ F 0 := rfl
      rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro g
      have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
        (show Tendsto (fun n ↦ toWeakSpace ℝ E |x n|) atTop (𝓝 (toWeakSpace ℝ E 0)) from h_abs_wk))
        (g.comp T)
      simpa using heval
    have hT_abs_norm : Tendsto (fun n ↦ ‖T |x n|‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp
        (HasPositiveSchurProperty.tendsto_zero_of_nonneg_tendsto_toWeakSpace
          (fun n ↦ hT_pos (abs_nonneg (x n))) hT_abs_wk)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hT_abs_norm
    have habs_le : |T (x n)| ≤ T |x n| := by
      change T (x n) ⊔ (-T (x n)) ≤ T |x n|
      refine sup_le ?_ ?_
      · have h2 := hT_pos (sub_nonneg.mpr (le_abs_self (x n)))
        rwa [map_sub, sub_nonneg] at h2
      · have h1 := hT_pos (sub_nonneg.mpr (neg_le_abs (x n)))
        rw [map_sub, map_neg, sub_neg_eq_add] at h1
        exact neg_le_iff_add_nonneg.mpr h1
    exact HasSolidNorm.solid
      (habs_le.trans_eq (abs_of_nonneg (hT_pos (abs_nonneg (x n)))).symm)
  exact hMwc.isCompactOperator_of_isAMCompactOperator hAM

end Theorem2_5AndCorollaries

/-! ### Definition 2.8, Remark (L591), Theorem 2.9, and Example 2.10 -/

section Def2_8ToExample2_10

/-- **Definition 2.8**: An operator `T : E →L[ℝ] Y` is almost Dunford–Pettis iff
it maps disjoint weakly-null sequences in `E` to norm-null sequences in `Y`. -/
theorem isAlmostDunfordPettisOperator_iff_tendsto_zero
    {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {T : E →L[ℝ] Y} :
    T.IsAlmostDunfordPettisOperator ↔
      ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x →
        Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ T (x n)) atTop (𝓝 0) := by
  rw [ContinuousLinearMap.isAlmostDunfordPettisOperator_iff]
  refine ⟨fun h x hx hwk ↦ tendsto_zero_iff_norm_tendsto_zero.mpr (h hx hwk),
    fun h x hx hwk ↦ tendsto_zero_iff_norm_tendsto_zero.mp (h hx hwk)⟩

/-- `Lp ℝ 1 μ` has the positive Schur property for every measure `μ` (`∫ f = ‖f‖` for
nonnegative `f ∈ L¹(μ)`). -/
theorem hasPositiveSchurProperty_Lp_one
    {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    HasPositiveSchurProperty (Lp ℝ 1 μ) := by
  refine ⟨fun x hx_nonneg hx_wk ↦ ?_⟩
  let intCLM : Lp ℝ 1 μ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ t, (f : α → ℝ) t ∂μ
        map_add' := fun f g ↦ by
          have hf : Integrable (f : α → ℝ) μ := L1.integrable_coeFn f
          have hg : Integrable (g : α → ℝ) μ := L1.integrable_coeFn g
          calc ∫ t, ((f + g : Lp ℝ 1 μ) : α → ℝ) t ∂μ
              = ∫ t, ((f : α → ℝ) t + (g : α → ℝ) t) ∂μ :=
                integral_congr_ae (Lp.coeFn_add f g)
            _ = ∫ t, (f : α → ℝ) t ∂μ + ∫ t, (g : α → ℝ) t ∂μ := integral_add hf hg
        map_smul' := fun c f ↦ by
          calc ∫ t, ((c • f : Lp ℝ 1 μ) : α → ℝ) t ∂μ
              = ∫ t, (c • (f : α → ℝ) t) ∂μ := integral_congr_ae (Lp.coeFn_smul c f)
            _ = c * ∫ t, (f : α → ℝ) t ∂μ := integral_smul c _ }
      1
      fun f ↦ by
        rw [one_mul]
        change ‖∫ t, (f : α → ℝ) t ∂μ‖ ≤ ‖f‖
        exact (norm_integral_le_integral_norm _).trans_eq (L1.norm_eq_integral_norm f).symm
  have hlim_int : Tendsto (fun n ↦ intCLM (x n)) atTop (𝓝 0) := by
    have h0 : (0 : WeakSpace ℝ (Lp ℝ 1 μ)) = toWeakSpace ℝ (Lp ℝ 1 μ) 0 := rfl
    have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (h0 ▸ hx_wk)) intCLM
    simpa using heval
  have hnorm_eq : ∀ n : ℕ, ‖x n‖ = intCLM (x n) := fun n ↦ by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.coeFn_nonneg (f := x n)).mpr (hx_nonneg n)] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg ht]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (hlim_int.congr (fun n ↦ (hnorm_eq n).symm))

private lemma bessel_sum_le_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e : ℕ → H} (he : Orthonormal ℝ e) (g : H) (s : Finset ℕ) :
    ∑ k ∈ s, (inner ℝ g (e k)) ^ 2 ≤ ‖g‖ ^ 2 := by
  let proj : H := ∑ k ∈ s, (inner ℝ g (e k)) • e k
  have hnonneg : 0 ≤ ‖g - proj‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right] at hnonneg
  have hgp : inner ℝ g proj = ∑ k ∈ s, (inner ℝ g (e k)) ^ 2 := by
    dsimp [proj]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, sq]
  have hpg : inner ℝ proj g = ∑ k ∈ s, (inner ℝ g (e k)) ^ 2 := by
    rw [real_inner_comm, hgp]
  have hpp : inner ℝ proj proj = ∑ k ∈ s, (inner ℝ g (e k)) ^ 2 := by
    dsimp [proj]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [inner_sum, Finset.sum_eq_single k]
    · rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp he) k k]
      simp [sq]
    · intro j _ hjk
      rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp he) k j]
      simp [hjk.symm]
    · intro hnk; exact absurd hk hnk
  rw [real_inner_self_eq_norm_sq, hgp, hpg, hpp] at hnonneg
  linarith

/-- **Remark (L591)**: The identity operator on `L¹([0, 1])` is almost Dunford–Pettis (via the
positive Schur property of `L¹`), yet it is not Dunford–Pettis (via `(sin (2π (n + 1) t))`). -/
theorem id_L1_unitInterval_aDP_not_DP :
    let idL1 := ContinuousLinearMap.id ℝ (Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    idL1.IsAlmostDunfordPettisOperator ∧ ¬ idL1.IsDunfordPettis := by
  intro idL1
  have : IsFiniteMeasure unitMeasure := isFiniteMeasure_unitMeasure
  have : HasPositiveSchurProperty (Lp ℝ 1 unitMeasure) :=
    hasPositiveSchurProperty_Lp_one unitMeasure
  have hadp : idL1.IsAlmostDunfordPettisOperator := fun x hx_disj hx_wk ↦ by
    have hx0 : Tendsto x atTop (𝓝 0) :=
      tendsto_zero_of_isDisjointSeq_tendsto_toWeakSpace_of_hasPositiveSchurProperty hx_disj hx_wk
    simpa [idL1] using tendsto_zero_iff_norm_tendsto_zero.mp hx0
  have hnot_dp : ¬ idL1.IsDunfordPettis := by
    intro hdp
    have hwk : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 unitMeasure) (sinLp 1 n)) atTop (𝓝 0) := by
      have h0 : (0 : WeakSpace ℝ (Lp ℝ 1 unitMeasure)) =
          toWeakSpace ℝ (Lp ℝ 1 unitMeasure) 0 := rfl
      rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro φ
      simp only [map_zero]
      let gInf : Lp ℝ ∞ unitMeasure := (MeasureTheory.Lp.dualOneEquiv ℝ unitMeasure).symm φ
      have hg2_mem : MemLp (gInf : ℝ → ℝ) 2 unitMeasure :=
        (Lp.memLp gInf).mono_exponent (by norm_num)
      let gTwo : Lp ℝ 2 unitMeasure := hg2_mem.toLp (gInf : ℝ → ℝ)
      have heval_inner : ∀ n : ℕ, Real.sqrt 2 * φ (sinLp 1 n) =
          inner ℝ gTwo (Real.sqrt 2 • sinLp 2 n) := fun n ↦ by
        rw [← MeasureTheory.Lp.integral_dualOneEquiv_symm_mul φ (sinLp 1 n),
          inner_smul_right, L2.inner_def]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [coeFn_sinLp 1 n, coeFn_sinLp 2 n, hg2_mem.coeFn_toLp] with t h1 h2 hg2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, hg2, mul_comm]
      have hsumm : Summable (fun n : ℕ ↦ (inner ℝ gTwo (Real.sqrt 2 • sinLp 2 n)) ^ 2) :=
        summable_of_sum_le (fun _ ↦ sq_nonneg _) (bessel_sum_le_norm_sq orthonormal_trigWave gTwo)
      have hsq_lim : Tendsto (fun n ↦ (inner ℝ gTwo (Real.sqrt 2 • sinLp 2 n)) ^ 2) atTop
          (𝓝 0) := hsumm.tendsto_atTop_zero
      have hnorm_lim : Tendsto (fun n ↦ |inner ℝ gTwo (Real.sqrt 2 • sinLp 2 n)|) atTop (𝓝 0) := by
        have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
        rw [Real.sqrt_zero] at hsqrt
        exact hsqrt.congr fun n ↦ Real.sqrt_sq_eq_abs _
      have hphi_abs : Tendsto (fun n ↦ |φ (sinLp 1 n)|) atTop (𝓝 0) := by
        have hdiv := hnorm_lim.div_const (Real.sqrt 2)
        rw [zero_div] at hdiv
        refine hdiv.congr fun n ↦ ?_
        rw [← heval_inner n, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
          mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (by norm_num)).ne']
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hphi_abs)
    have hnorm0 : Tendsto (fun n ↦ ‖sinLp 1 n‖) atTop (𝓝 0) := by
      have hlim := (ContinuousLinearMap.isDunfordPettis_iff_tendsto_zero.mp hdp) hwk
      simpa [idL1] using tendsto_zero_iff_norm_tendsto_zero.mp hlim
    have hge_half : ∀ n : ℕ, (1 / 2 : ℝ) ≤ ‖sinLp 1 n‖ := fun n ↦ by
      rw [L1.norm_eq_integral_norm]
      have hcongr : (∫ t, ‖(sinLp 1 n : ℝ → ℝ) t‖ ∂unitMeasure) =
          ∫ t in Set.Icc (0 : ℝ) 1, |sinFun n t| := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_sinLp 1 n] with t ht
        rw [ht, Real.norm_eq_abs]
      have hsq_eq : (1 / 2 : ℝ) = ∫ t in Set.Icc (0 : ℝ) 1, sinFun n t * sinFun n t := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
          integral_sinFun_mul n n]
        simp
      have hint_sq : Integrable (fun t ↦ sinFun n t * sinFun n t) unitMeasure :=
        ((continuous_sinFun n).mul (continuous_sinFun n)).continuousOn.integrableOn_Icc
      have hint_abs : Integrable (fun t ↦ |sinFun n t|) unitMeasure :=
        (continuous_sinFun n).abs.continuousOn.integrableOn_Icc
      rw [hcongr, hsq_eq]
      refine integral_mono hint_sq hint_abs fun t ↦ ?_
      have h1 : |sinFun n t| ≤ 1 := Real.abs_sin_le_one _
      calc sinFun n t * sinFun n t
          ≤ |sinFun n t * sinFun n t| := le_abs_self _
        _ = |sinFun n t| * |sinFun n t| := abs_mul _ _
        _ ≤ |sinFun n t| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = |sinFun n t| := mul_one _
    have : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto' hnorm0 hge_half
    linarith
  exact ⟨hadp, hnot_dp⟩

/-- **Theorem 2.9(i)**: If `OrderedDual E` is a KB-space and `OrderedDual F` has weak*-sequentially
continuous lattice operations, then every positive almost Dunford–Pettis operator `T : E →L[ℝ] F`
is limited. -/
theorem isLimitedOperator_of_nonneg_isAlmostDunfordPettis_of_hasWeakStarSeqContinuousLatticeOps
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [IsKBSpace (OrderedDual E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    [HasWeakStarSeqContinuousLatticeOps F]
    {T : E →L[ℝ] F} (hT_pos : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x)
    (hADP : T.IsAlmostDunfordPettisOperator) : T.IsLimitedOperator := by
  have : HasOrderContinuousNorm (OrderedDual E) := IsKBSpace.hasOrderContinuousNorm
  have : HasLimitedOrderIntervals F :=
    hasWeakStarSeqContinuousLatticeOps_iff_hasLimitedOrderIntervals.mp inferInstance
  have hreg : T.IsRegularOperator := ⟨T, 0, hT_pos, fun _ _ ↦ le_rfl, (sub_zero T).symm⟩
  have hsc : T.IsSemiCompactOperator :=
    hreg.isOrderBoundedOperator.isSemiCompactOperator_of_isAlmostDunfordPettisOperator hADP
  exact isLimitedOperator_of_isSemiCompact_of_hasLimitedOrderIntervals hsc

/-- **Theorem 2.9(ii)**: If `OrderedDual E` has weak*-sequentially continuous lattice operations,
then every M-weakly compact operator `T : E →L[ℝ] Y` into a Banach space `Y` is limited. -/
theorem isLimitedOperator_of_isMWeaklyCompact_of_hasWeakStarSeqContinuousLatticeOps
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [HasWeakStarSeqContinuousLatticeOps E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {T : E →L[ℝ] Y} (hMwc : T.IsMWeaklyCompactOperator) : T.IsLimitedOperator := by
  rw [ContinuousLinearMap.isLimitedOperator_iff]
  refine isLimitedSet_of_forall_weakStarNull fun f hf_ws ε hε ↦ ?_
  let g : ℕ → OrderedDual E := fun n ↦
    OrderedDual.dualMap T (OrderedDual.toOrderedDual (f n))
  have hg_ws : OrderedDual.IsWeakStarNullSeq g := fun x ↦ by
    simpa [g] using hf_ws (T x)
  have hg_abs_ws : OrderedDual.IsWeakStarNullSeq (fun n ↦ |g n|) :=
    hasWeakStarSeqContinuousLatticeOps_iff_abs_isWeakStarNullSeq.mp inferInstance hg_ws
  have hnorm_lim : Tendsto (fun n ↦ ‖|g n|‖) atTop (𝓝 0) := by
    by_contra hnot
    rw [Metric.tendsto_nhds] at hnot
    push Not at hnot
    obtain ⟨δ, hδ, hfreq⟩ := hnot
    have hfreq' : ∃ᶠ k in atTop, (δ / 2) < ‖|g k|‖ := hfreq.mono fun k hk ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk
      exact (half_lt_self hδ).trans_le hk
    obtain ⟨ψ, hψ_mono, hψ_gt⟩ := extraction_of_frequently_atTop hfreq'
    let g' : ℕ → OrderedDual E := fun k ↦ |g (ψ k)|
    have hg'_ws : OrderedDual.IsWeakStarNullSeq g' :=
      fun x ↦ (hg_abs_ws x).comp hψ_mono.tendsto_atTop
    obtain ⟨m, u, hm_mono, hu_disj, hu0, hu1, hu_gt⟩ :=
      exists_subseq_isDisjointSeq_nonneg_mem_closedBall_of_not_tendsto_zero
        (fun k ↦ abs_nonneg _) hg'_ws (half_pos hδ) hψ_gt
    have hex_w : ∀ j : ℕ, ∃ w ∈ Set.Icc (-(u j)) (u j),
        (δ / 2) / 2 < OrderedDual.ofOrderedDual (g (ψ (m j))) w := fun j ↦
      OrderedDual.exists_mem_Icc_lt_of_lt_abs_apply (g (ψ (m j))) (hu0 j) (hu_gt j)
    choose w hw_Icc hw_gt using hex_w
    have hw_disj : IsDisjointSeq w := hu_disj.mono_abs fun j ↦
      (sup_le (hw_Icc j).2 (neg_le.mp (hw_Icc j).1)).trans_eq (abs_of_nonneg (hu0 j)).symm
    have hw_bdd : Bornology.IsBounded (range w) := isBounded_iff_forall_norm_le.mpr ⟨1, by
      rintro _ ⟨j, rfl⟩
      exact (HasSolidNorm.solid ((sup_le (hw_Icc j).2 (neg_le.mp (hw_Icc j).1)).trans_eq
        (abs_of_nonneg (hu0 j)).symm)).trans (hu1 j)⟩
    have hTw_lim : Tendsto (fun j ↦ ‖T (w j)‖) atTop (𝓝 0) := hMwc hw_disj hw_bdd
    have hf'_ws : OrderedDual.IsWeakStarNullSeq (fun n ↦ OrderedDual.toOrderedDual (f n)) := hf_ws
    obtain ⟨M, hM0, hM⟩ := hf'_ws.exists_norm_le
    have hprod_lim : Tendsto (fun j ↦ M * ‖T (w j)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hTw_lim.const_mul M
    obtain ⟨J, hJ⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hprod_lim) (δ / 4)
      (by positivity))
    have hge : δ / 4 < M * ‖T (w J)‖ := by
      have h1 : δ / 4 < OrderedDual.ofOrderedDual (g (ψ (m J))) (w J) := by
        linarith [hw_gt J]
      have h2 : OrderedDual.ofOrderedDual (g (ψ (m J))) (w J) ≤
          ‖f (ψ (m J))‖ * ‖T (w J)‖ := by
        have hval : OrderedDual.ofOrderedDual (g (ψ (m J))) (w J) = f (ψ (m J)) (T (w J)) := rfl
        rw [hval]
        exact (le_abs_self _).trans ((f (ψ (m J))).le_opNorm (T (w J)))
      have h3 : ‖f (ψ (m J))‖ ≤ M := hM (ψ (m J))
      exact h1.trans_le (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)))
    have hlt := hJ J le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hM0 (norm_nonneg _))] at hlt
    linarith
  filter_upwards [(Metric.tendsto_nhds.mp hnorm_lim) ε hε] with n hn y hy
  rcases hy with ⟨x, hx, rfl⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_abs_eq_norm] at hn
  have heq : f n (T x) = OrderedDual.ofOrderedDual (g n) x := rfl
  rw [heq]
  calc |OrderedDual.ofOrderedDual (g n) x|
      ≤ ‖OrderedDual.ofOrderedDual (g n)‖ * ‖x‖ :=
        (OrderedDual.ofOrderedDual (g n)).le_opNorm x
    _ = ‖g n‖ * ‖x‖ := by rw [OrderedDual.norm_ofOrderedDual]
    _ ≤ ‖g n‖ * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (norm_nonneg _)
    _ ≤ ε := by linarith

/-- **Example 2.10**: If `OrderedDual E` is not a KB-space and `F` is a nontrivial Banach lattice,
then there exists a positive compact (hence limited) operator `T : E →L[ℝ] F` that is not
M-weakly compact. -/
theorem exists_nonneg_compact_limited_not_mwc_of_not_isKBSpace_dual
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] [Nontrivial F]
    (hnotKB : ¬ IsKBSpace (OrderedDual E)) :
    ∃ T : E →L[ℝ] F, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) ∧ IsCompactOperator T ∧
      T.IsLimitedOperator ∧ ¬ T.IsMWeaklyCompactOperator := by
  obtain ⟨z, hz0⟩ := exists_ne (0 : F)
  let y : F := |z|
  have hy0 : 0 ≤ y := abs_nonneg z
  have hy_norm_pos : 0 < ‖y‖ := by
    dsimp [y]
    rw [norm_abs_eq_norm]
    exact norm_pos_iff.mpr hz0
  have hnot_all : ¬ ∀ x : ℕ → E, Bornology.IsBounded (range x) → IsDisjointSeq x →
      Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) := by
    intro hall
    exact hnotKB (isKBSpace_orderedDual_iff_forall_isDisjointSeq_tendsto_toWeakSpace.mpr hall)
  push Not at hnot_all
  obtain ⟨x, hx_bdd, hx_disj, hx_nwk⟩ := hnot_all
  have hex_phi : ∃ φ : StrongDual ℝ E, ¬ Tendsto (fun n ↦ φ (x n)) atTop (𝓝 0) := by
    by_contra hnone
    push Not at hnone
    apply hx_nwk
    have h0 : (0 : WeakSpace ℝ E) = toWeakSpace ℝ E 0 := rfl
    rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro φ
    rw [map_zero]
    exact hnone φ
  obtain ⟨φ, hφ_nlim⟩ := hex_phi
  let ψ : OrderedDual E := |OrderedDual.toOrderedDual φ|
  let φPos : StrongDual ℝ E := OrderedDual.ofOrderedDual ψ
  have hφPos_pos : ∀ ⦃u : E⦄, 0 ≤ u → 0 ≤ φPos u :=
    fun u hu ↦ OrderedDual.nonneg_iff.mp (abs_nonneg (OrderedDual.toOrderedDual φ)) u hu
  have hφPos_nlim : ¬ Tendsto (fun n ↦ φPos |x n|) atTop (𝓝 0) := by
    intro hlim
    apply hφ_nlim
    refine squeeze_zero_norm (fun n ↦ ?_) hlim
    rw [Real.norm_eq_abs]
    exact OrderedDual.abs_ofOrderedDual_apply_le (OrderedDual.toOrderedDual φ) (x n)
  let T : E →L[ℝ] F := φPos.smulRight y
  refine ⟨T, fun u hu ↦ smul_nonneg (hφPos_pos hu) hy0, ?_, ?_, ?_⟩
  · refine (isCompactOperator_iff_isCompact_closure_image_closedBall
      (T : E →ₗ[ℝ] F) one_pos).mpr ?_
    have hK : IsCompact ((fun t : ℝ ↦ t • y) '' Metric.closedBall (0 : ℝ) ‖φPos‖) :=
      (isCompact_closedBall (0 : ℝ) ‖φPos‖).image (continuous_id.smul continuous_const)
    have hsub : (T : E → F) '' Metric.closedBall 0 1 ⊆
        (fun t : ℝ ↦ t • y) '' Metric.closedBall (0 : ℝ) ‖φPos‖ := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨φPos w, mem_closedBall_zero_iff.mpr ?_, rfl⟩
      exact (φPos.le_opNorm w).trans
        (mul_le_of_le_one_right (norm_nonneg φPos) (mem_closedBall_zero_iff.mp hw))
    exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
  · rw [ContinuousLinearMap.isLimitedOperator_iff]
    have hK : IsCompact ((fun t : ℝ ↦ t • y) '' Metric.closedBall (0 : ℝ) ‖φPos‖) :=
      (isCompact_closedBall (0 : ℝ) ‖φPos‖).image (continuous_id.smul continuous_const)
    have hsub : (T : E → F) '' Metric.closedBall 0 1 ⊆
        (fun t : ℝ ↦ t • y) '' Metric.closedBall (0 : ℝ) ‖φPos‖ := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨φPos w, mem_closedBall_zero_iff.mpr ?_, rfl⟩
      exact (φPos.le_opNorm w).trans
        (mul_le_of_le_one_right (norm_nonneg φPos) (mem_closedBall_zero_iff.mp hw))
    exact hK.isLimitedSet.subset hsub
  · intro hmwc
    have hx_abs_bdd : Bornology.IsBounded (range fun n ↦ |x n|) := by
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
      refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
      rintro _ ⟨n, rfl⟩
      rw [norm_abs_eq_norm]
      exact hC (x n) (mem_range_self n)
    have hT_lim : Tendsto (fun n ↦ ‖T |x n|‖) atTop (𝓝 0) := hmwc hx_disj.abs hx_abs_bdd
    have hdiv : Tendsto (fun n ↦ ‖T |x n|‖ / ‖y‖) atTop (𝓝 0) := by
      simpa using hT_lim.div_const ‖y‖
    apply hφPos_nlim
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (hdiv.congr fun n ↦ ?_)
    have hnorm : ‖T |x n|‖ = ‖φPos |x n|‖ * ‖y‖ := by
      change ‖φPos |x n| • y‖ = _
      exact norm_smul (φPos |x n|) y
    rw [hnorm, mul_div_cancel_right₀ _ hy_norm_pos.ne']

end Def2_8ToExample2_10

end Papers.arxiv_2402_09123

end
