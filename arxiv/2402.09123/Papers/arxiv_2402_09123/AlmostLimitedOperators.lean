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

public import PaperLib.Analysis.Normed.BanachLattice.Operators.AlmostLimited
public import PaperLib.Analysis.Normed.BanachLattice.Operators.Defs
public import PaperLib.Analysis.Normed.BanachLattice.Operators.LozanovskyModulus
public import PaperLib.Analysis.Normed.BanachLattice.Operators.PhillipsLemma
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
public import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import PaperLib.Analysis.Normed.BanachLattice.Operators.C0Embeddings
import PaperLib.Analysis.Normed.BanachLattice.Operators.Disjointness
import PaperLib.Analysis.Normed.BanachLattice.Operators.DualBall
import PaperLib.Analysis.Normed.BanachLattice.Operators.Duality
import PaperLib.Analysis.Normed.BanachLattice.Operators.GelfandPhillips
import PaperLib.Analysis.Normed.BanachLattice.Operators.OrderContinuousPart
import PaperLib.Analysis.Normed.BanachLattice.Operators.OrderWeaklyCompact
import PaperLib.Analysis.Normed.BanachLattice.Operators.PropertyD
import PaperLib.Analysis.Normed.BanachLattice.Operators.SemiCompactness
import PaperLib.Analysis.Normed.BanachLattice.Operators.SolidSeminorm
import PaperLib.Analysis.Normed.BanachLattice.Basic
import PaperLib.Analysis.Normed.BanachLattice.OrderContinuity
import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
import PaperLib.Analysis.Normed.BanachLattice.OrderedDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Papers.arxiv_2402_09123.FourierCounterexamples
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Section 3: Almost Limited Operators

This module formalizes Section 3 of Alpay and Gorokhova (`Limited_aLimited_13feb2025_arX.tex`,
lines 905–1300), proved under standard Lean axioms.

## Main declarations

- Section 3 preamble remarks:
  `isLimitedOperator_of_isAlmostLimitedOperator_of_hasWeakStarSeqContinuousLatticeOps`,
  `isAlmostLimitedOperator_of_isOrderBounded_of_isMWeaklyCompact`.
- Theorem 3.1:
  `isAlmostLimitedOperator_of_isOrderBounded_of_isAlmostLWeaklyCompact`,
  `isAlmostLimitedOperator_of_isAlmostLWeaklyCompact_of_reflexive`.
- Theorem 3.2:
  `isAlmostLimitedOperator_of_mem_span_nonneg_isAlmostMWeaklyCompact`,
  `isAlmostLimitedOperator_of_isMWeaklyCompact_of_orderBounded_or_weakStarSeqContinuous`
  (erratum-repaired),
  `not_forall_isAlmostLimited_of_isLimitedlyLWeaklyCompact_and_isMWeaklyCompact`.
- Theorem 3.3 and Remark (L1070):
  `hasOrderContinuousNorm_tfae_almostLimited_lWeaklyCompact`,
  `id_linfty_aLim_not_Lwc_not_Mwc`.
- Theorem 3.4:
  `exists_modulus_isAlmostLimitedOperator_of_hasALNorm`.
- Theorem 3.5:
  `hasOrderContinuousNorm_dual_and_codomain_of_almostLimited_subset_mWeaklyCompact`.
- Lemma 3.6:
  `isPositivelyLimitedOperator_iff_disjoint_apply_tendsto_zero_paper` (erratum-repaired),
  `not_forall_isPositivelyLimited_iff_disjoint_apply_tendsto_zero`.
- Theorem 3.7 and AM-space remark:
  `isAlmostLimitedOperator_of_isRegularOperator_of_disjoint_bdd_orderBounded`.
- Theorem 3.8:
  `IsInIdealCenter`, `isInIdealCenter_def`, `isInIdealCenter_iff`,
  `isPositivelyLimitedOperator_of_nonneg_of_isInIdealCenter`.
- Proposition 3.9, Assertion 3.10,
  and Corollary 3.11:
  `isPositivelyLimitedOperator_of_tendsto_paper`, `isClosed_positivelyLimitedSubmodule_paper`,
  `completeSpace_regularEnveloping_of_isClosed`,
  `completeSpace_regularEnveloping_positivelyLimited_paper`.
- Theorem 3.12:
  `almostLimited_subset_almostLWeaklyCompact_iff_hasOrderContinuousNorm`.
- Proposition 3.13:
  `isAlmostMWeaklyCompactOperator_of_nonneg_of_isAlmostLimited`.
- Theorem 3.14:
  `isMWeaklyCompactOperator_of_mem_span_nonneg_isAlmostLimited`.
- Proposition 3.15 and Corollary 3.16:
  `isKBSpace_or_hasDunfordPettisProperty_of_weaklyCompact_subset_almostLimited`,
  `hasDunfordPettisProperty_of_weaklyCompact_c0_subset_almostLimited`.

## Source correspondence

- `Limited_aLimited_13feb2025_arX.tex`, Section 3 (lines 905–1300): preamble remarks, Theorems
  3.1–3.5, Lemma 3.6, Theorems 3.7–3.8, Proposition 3.9, Assertion 3.10, Corollary 3.11,
  Theorem 3.12, Proposition 3.13, Theorem 3.14, Proposition 3.15, and Corollary 3.16.

## Formalization Notes

- Theorem 3.2(ii): the unguarded claim
  `l-Lwc(E, F) ∩ Mwc(E, F) ⊆ aLim(E, F)` for `F ∈ (d)` is false without assuming either
  `T.IsOrderBoundedOperator` or `HasWeakStarSeqContinuousLatticeOps E`, as witnessed by
  `exists_counterexample_prop_3_2_ii` in `FourierCounterexamples` (and once either condition is
  assumed, `T.IsMWeaklyCompactOperator` alone implies `T.IsAlmostLimitedOperator`).
- Lemma 3.6: the unguarded equivalence characterizing
  `T.IsPositivelyLimitedOperator` by `(T* y_n*)(x_n) → 0` for disjoint bounded nonnegative `(x_n)`
  and positive weak*-null `(y_n*)` is false without assuming `T.IsOrderBoundedOperator` or
  `HasWeakStarSeqContinuousLatticeOps E`, as witnessed by `exists_counterexample_lemma_3_6` in
  `FourierCounterexamples`.
- Tacit nondegeneracy assumptions: Theorem 3.5 implicitly requires
  `[Nontrivial F]` and Theorem 3.12 implicitly requires
  `[Nontrivial X]`.
-/

public section

namespace Papers.arxiv_2402_09123

open BanachLattice Bornology Filter Metric Set Topology
open PaperLib PaperLib.BanachLattice
open scoped BoundedContinuousFunction Pointwise ZeroAtInfty

/-! ### Section 3 Preamble Remarks -/

section PreambleRemarks

/-- If `OrderedDual E` has weak*-sequentially continuous lattice operations, then every almost
limited operator `T : X →L[ℝ] E` is limited (`[El, Corollary 4]`). -/
theorem isLimitedOperator_of_isAlmostLimitedOperator_of_hasWeakStarSeqContinuousLatticeOps
    {X E : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E] [HasWeakStarSeqContinuousLatticeOps E]
    {T : X →L[ℝ] E} (hT : T.IsAlmostLimitedOperator) : T.IsLimitedOperator :=
  hT.isLimitedOperator_of_hasWeakStarSeqContinuousLatticeOps

/-- Sharp M-weakly compact criterion: if `F` has property `(d)` and either `T : E →L[ℝ] F` is
order-bounded or `OrderedDual E` has weak*-sequentially continuous lattice operations, then
`T.IsMWeaklyCompactOperator` implies `T.IsAlmostLimitedOperator`. -/
private lemma isAlmostLimitedOperator_of_mwc_helper
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    {T : E →L[ℝ] F}
    (h : (T.IsOrderBoundedOperator ∧ HasPropertyD F) ∨ HasWeakStarSeqContinuousLatticeOps E)
    (hMwc : T.IsMWeaklyCompactOperator) : T.IsAlmostLimitedOperator := by
  rw [ContinuousLinearMap.isAlmostLimitedOperator_iff_disjoint_apply_tendsto_zero h]
  intro x hx_disj hx0 hx1 f hf_disj hf_ws
  obtain ⟨M, hM0, hM⟩ := hf_ws.exists_norm_le
  have hx_bdd : Bornology.IsBounded (range x) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨n, rfl⟩; exact hx1 n⟩
  have hTx : Tendsto (fun n ↦ ‖T (x n)‖) atTop (𝓝 0) := hMwc hx_disj hx_bdd
  refine squeeze_zero_norm (fun n ↦ ?_) (by simpa only [mul_zero] using hTx.const_mul M)
  rw [Real.norm_eq_abs]
  calc |OrderedDual.ofOrderedDual (f n) (T (x n))|
      ≤ ‖OrderedDual.ofOrderedDual (f n)‖ * ‖T (x n)‖ :=
        (OrderedDual.ofOrderedDual (f n)).le_opNorm (T (x n))
    _ = ‖f n‖ * ‖T (x n)‖ := by rw [OrderedDual.norm_ofOrderedDual]
    _ ≤ M * ‖T (x n)‖ := mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _)

/-- Every order-bounded M-weakly compact operator `T : E →L[ℝ] F` is almost limited whenever
`F` has property `(d)` or `OrderedDual E` has weak*-sequentially continuous lattice operations
(`[EMM13, Proposition 4.5]`). -/
theorem isAlmostLimitedOperator_of_isOrderBounded_of_isMWeaklyCompact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    {T : E →L[ℝ] F} (h : HasPropertyD F ∨ HasWeakStarSeqContinuousLatticeOps E)
    (hOB : T.IsOrderBoundedOperator) (hMwc : T.IsMWeaklyCompactOperator) :
    T.IsAlmostLimitedOperator :=
  isAlmostLimitedOperator_of_mwc_helper (h.imp (fun hD ↦ ⟨hOB, hD⟩) id) hMwc

end PreambleRemarks

/-! ### 1. Theorem 3.1 -/

section Theorem3_1

/-- **Theorem 3.1(i)**: if `OrderedDual E` is a KB-space and either `F` has property `(d)` or
`OrderedDual E` has weak*-sequentially continuous lattice operations, then every order-bounded
almost L-weakly compact operator `T : E →L[ℝ] F` is almost limited. -/
theorem isAlmostLimitedOperator_of_isOrderBounded_of_isAlmostLWeaklyCompact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E] [IsKBSpace (OrderedDual E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    {T : E →L[ℝ] F} (h : HasPropertyD F ∨ HasWeakStarSeqContinuousLatticeOps E)
    (hOB : T.IsOrderBoundedOperator) (hT : T.IsAlmostLWeaklyCompactOperator) :
    T.IsAlmostLimitedOperator := by
  have : HasOrderContinuousNorm (OrderedDual E) := IsKBSpace.hasOrderContinuousNorm
  rw [ContinuousLinearMap.isAlmostLimitedOperator_iff_disjoint_apply_tendsto_zero
    (h.imp (fun hD ↦ ⟨hOB, hD⟩) id)]
  intro x hx_disj _ hx1 f hf_disj hf_ws
  have hx_bdd : Bornology.IsBounded (range x) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨n, rfl⟩; exact hx1 n⟩
  have hx_wk : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) :=
    tendsto_toWeakSpace_of_isDisjointSeq_of_hasOrderContinuousNorm_orderedDual hx_bdd hx_disj
  obtain ⟨M, _, hM⟩ := hf_ws.exists_norm_le
  have hf_bdd : Bornology.IsBounded (range f) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨n, rfl⟩; exact hM n⟩
  exact (ContinuousLinearMap.isAlmostLWeaklyCompactOperator_iff_weakNull_disjoint.mp hT).2
    x f hx_wk hf_disj hf_bdd

/-- **Theorem 3.1(ii)**: if `E` is reflexive, then every almost L-weakly compact operator
`T : E →L[ℝ] F` is almost limited. -/
theorem isAlmostLimitedOperator_of_isAlmostLWeaklyCompact_of_reflexive
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {T : E →L[ℝ] F} (hT : T.IsAlmostLWeaklyCompactOperator) :
    T.IsAlmostLimitedOperator := by
  have hid_wk : (ContinuousLinearMap.id ℝ E).IsWeaklyCompact :=
    ContinuousLinearMap.isWeaklyCompact_id_iff.mpr hrefl
  have hball_wk : IsCompact (closure (toWeakSpace ℝ E '' Metric.closedBall (0 : E) 1)) := by
    simpa using hid_wk.isCompact_closure_image (isBounded_closedBall : Bornology.IsBounded
      (Metric.closedBall (0 : E) 1))
  have hT_lwc : T.IsLWeaklyCompactOperator := hT hball_wk
  exact hT_lwc.isAlmostLimitedOperator

end Theorem3_1

/-! ### 2. Theorem 3.2 -/

section Theorem3_2

/-- **Theorem 3.2(i)**: if `F` has property `(d)` and the positive Grothendieck property, then
every operator in the linear span of positive almost M-weakly compact operators `E →L[ℝ] F` is
almost limited. -/
theorem isAlmostLimitedOperator_of_mem_span_nonneg_isAlmostMWeaklyCompact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [HasPropertyD F] [HasPositiveGrothendieckProperty F]
    {T : E →L[ℝ] F}
    (hT : T ∈ Submodule.span ℝ {S : E →L[ℝ] F |
      (∀ x : E, 0 ≤ x → 0 ≤ S x) ∧ S.IsAlmostMWeaklyCompactOperator}) :
    T.IsAlmostLimitedOperator := by
  refine Submodule.span_induction (fun S hS ↦ ?_)
    ContinuousLinearMap.isAlmostLimitedOperator_zero
    (fun _ _ _ _ h1 h2 ↦ h1.add h2) (fun c _ _ h1 ↦ h1.smul c) hT
  rcases hS with ⟨hS_pos, hS_amwc⟩
  have hS_reg : S.IsRegularOperator :=
    ⟨S, 0, fun _ hx ↦ hS_pos _ hx, fun _ _ ↦ le_rfl, (sub_zero S).symm⟩
  refine ContinuousLinearMap.isAlmostLimitedOperator_of_nonneg_disjoint_apply_tendsto_zero
    hS_reg.isOrderBoundedOperator fun x hx_disj _ hx1 f _ hf0 hf_ws ↦ ?_
  have hx_bdd : Bornology.IsBounded (range x) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨n, rfl⟩; exact hx1 n⟩
  have hf_wk : Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ F) (OrderedDual.ofOrderedDual (f n)))
      atTop (𝓝 0) :=
    OrderedDual.isWeakNullSeq_iff_ofOrderedDual.mp
      (HasPositiveGrothendieckProperty.isWeakNullSeq_of_nonneg_isWeakStarNullSeq hf0 hf_ws)
  exact hS_amwc hx_disj hx_bdd hf_wk

/-- **Theorem 3.2(ii) (erratum-repaired)**: if `F` has property `(d)` and either `T : E →L[ℝ] F`
is order-bounded or `OrderedDual E` has weak*-sequentially continuous lattice operations, then every
M-weakly compact operator `T` (in particular, every `T ∈ l-Lwc(E, F) ∩ Mwc(E, F)`) is almost
limited. -/
theorem isAlmostLimitedOperator_of_isMWeaklyCompact_of_orderBounded_or_weakStarSeqContinuous
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] [hDF : HasPropertyD F]
    {T : E →L[ℝ] F} (h : T.IsOrderBoundedOperator ∨ HasWeakStarSeqContinuousLatticeOps E)
    (hMwc : T.IsMWeaklyCompactOperator) :
    T.IsAlmostLimitedOperator :=
  isAlmostLimitedOperator_of_mwc_helper (h.imp (fun hOB ↦ ⟨hOB, hDF⟩) id) hMwc

/-- **Erratum refutation for Theorem 3.2(ii)**: without order-boundedness of `T` or weak*-
sequential continuity of lattice operations in `OrderedDual E`, `l-Lwc(E, F) ∩ Mwc(E, F)` is not
contained in `aLim(E, F)` even when `F` has property `(d)` (witnessed by
`exists_counterexample_prop_3_2_ii` in `FourierCounterexamples`). -/
theorem not_forall_isAlmostLimited_of_isLimitedlyLWeaklyCompact_and_isMWeaklyCompact :
    ¬ (∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
      [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
      [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] [HasOrderContinuousNorm F]
      [HasPropertyD F] (T : E →L[ℝ] F),
      T.IsLimitedlyLWeaklyCompactOperator → T.IsMWeaklyCompactOperator →
        T.IsAlmostLimitedOperator) := by
  intro hall
  obtain ⟨E, F, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, T, hlLwc, hMwc, hnot⟩ :=
    exists_counterexample_prop_3_2_ii
  exact hnot (hall E F T hlLwc hMwc)

end Theorem3_2

/-! ### 3. Theorem 3.3 and Remark (L1070) -/

section Theorem3_3

private lemma isCompactOperator_of_finrank_range_eq_one
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] F}
    (hrank : Module.finrank ℝ (LinearMap.range T.toLinearMap) = 1) : IsCompactOperator T := by
  have hfin_pos : 0 < Module.finrank ℝ (LinearMap.range T.toLinearMap) := by
    rw [hrank]; exact one_pos
  have : FiniteDimensional ℝ (LinearMap.range T.toLinearMap) :=
    Module.finite_of_finrank_pos hfin_pos
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (T : E →ₗ[ℝ] F) zero_lt_one).mpr ?_
  let K : Set (LinearMap.range T.toLinearMap) := Metric.closedBall 0 ‖T‖
  have hK_cpt : IsCompact ((Subtype.val : LinearMap.range T.toLinearMap → F) '' K) :=
    (isCompact_closedBall 0 ‖T‖).image continuous_subtype_val
  have hsub : (T : E → F) '' Metric.closedBall 0 1 ⊆
      (Subtype.val : LinearMap.range T.toLinearMap → F) '' K := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨T x, ⟨x, rfl⟩⟩, mem_closedBall_zero_iff.mpr ?_, rfl⟩
    exact (T.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg T)
      (mem_closedBall_zero_iff.mp hx))
  exact hK_cpt.of_isClosed_subset isClosed_closure (closure_minimal hsub hK_cpt.isClosed)

/-- **Theorem 3.3**: for a real Banach lattice `F`, order continuity of the norm on `F`,
inclusion `aLim(X, F) ⊆ Lwc(X, F)` for every Banach space `X`, and L-weak compactness of every
positive rank-one operator `E →L[ℝ] F` from a Banach lattice `E` are equivalent. -/
theorem hasOrderContinuousNorm_tfae_almostLimited_lWeaklyCompact.{u}
    (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] :
    List.TFAE
      [HasOrderContinuousNorm F,
       ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
         (T : X →L[ℝ] F), T.IsAlmostLimitedOperator → T.IsLWeaklyCompactOperator,
       ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
         [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
         (T : E →L[ℝ] F), (∀ x : E, 0 ≤ x → 0 ≤ T x) →
         Module.finrank ℝ (LinearMap.range T.toLinearMap) = 1 → T.IsLWeaklyCompactOperator] := by
  tfae_have 1 → 2 := fun hOC X _ _ _ T hT ↦ by
    have := hOC
    exact ContinuousLinearMap.isAlmostLimitedOperator_iff_isLWeaklyCompactOperator.mp hT
  tfae_have 2 → 3 := fun h E _ _ _ _ _ _ _ T _ hrank ↦ by
    have hcpt : IsCompactOperator T := isCompactOperator_of_finrank_range_eq_one hrank
    have hlim : T.IsLimitedOperator := (hcpt.totallyBounded_image_closedBall 1).isLimitedSet
    exact h E T hlim.isAlmostLimitedOperator
  tfae_have 3 → 1 := fun h ↦ by
    rw [← orderContinuousPart_eq_top_iff, Submodule.eq_top_iff']
    intro x
    rw [← abs_mem_orderContinuousPart_iff]
    let y : F := |x|
    have hy0 : 0 ≤ y := abs_nonneg x
    rcases eq_or_ne y 0 with hy_eq | hy_ne
    · change y ∈ orderContinuousPart F
      rw [hy_eq]; exact (orderContinuousPart F).zero_mem
    · have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      obtain ⟨φ₀, _, hφ₀_eval⟩ := exists_dual_vector ℝ y hy_norm_pos.ne'
      let ψ : OrderedDual F := |OrderedDual.toOrderedDual φ₀|
      let φ : StrongDual ℝ F := OrderedDual.ofOrderedDual ψ
      have hφ_pos : ∀ z : F, 0 ≤ z → 0 ≤ φ z := fun z hz ↦
        OrderedDual.nonneg_iff.mp (abs_nonneg (OrderedDual.toOrderedDual φ₀)) z hz
      have hφ_y : ‖y‖ ≤ φ y := by
        have hle := OrderedDual.le_iff.mp
          (le_abs_self (OrderedDual.toOrderedDual φ₀)) y hy0
        simpa [φ, ψ, hφ₀_eval] using hle
      have hφ_y_pos : 0 < φ y := hy_norm_pos.trans_le hφ_y
      let T : F →L[ℝ] F := φ.smulRight y
      have hT_pos : ∀ z : F, 0 ≤ z → 0 ≤ T z := fun z hz ↦
        smul_nonneg (hφ_pos z hz) hy0
      have hrange : LinearMap.range T.toLinearMap = ℝ ∙ y := by
        refine le_antisymm ?_ ?_
        · rintro _ ⟨z, rfl⟩
          exact Submodule.smul_mem _ (φ z) (Submodule.subset_span (mem_singleton y))
        · rw [Submodule.span_le, singleton_subset_iff]
          refine ⟨(φ y)⁻¹ • y, ?_⟩
          change φ ((φ y)⁻¹ • y) • y = y
          rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hφ_y_pos.ne', one_smul]
      have hrank : Module.finrank ℝ (LinearMap.range T.toLinearMap) = 1 := by
        rw [hrange]
        exact finrank_span_singleton hy_ne
      have hT_lwc : T.IsLWeaklyCompactOperator := h F T hT_pos hrank
      let z : F := ‖y‖⁻¹ • y
      have hz_ball : z ∈ Metric.closedBall (0 : F) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hy_norm_pos), inv_mul_cancel₀ hy_norm_pos.ne']
      have hTz_mem : T z ∈ (orderContinuousPart F : Set F) :=
        hT_lwc.subset_orderContinuousPart ⟨z, hz_ball, rfl⟩
      have hTz_eq : T z = (‖y‖⁻¹ * φ y) • y := by
        change φ (‖y‖⁻¹ • y) • y = _
        rw [map_smul, smul_eq_mul]
      have hc_pos : 0 < ‖y‖⁻¹ * φ y := mul_pos (inv_pos.mpr hy_norm_pos) hφ_y_pos
      rw [hTz_eq] at hTz_mem
      have hy_mem : (‖y‖⁻¹ * φ y)⁻¹ • ((‖y‖⁻¹ * φ y) • y) ∈ orderContinuousPart F :=
        (orderContinuousPart F).smul_mem _ hTz_mem
      rwa [inv_smul_smul₀ hc_pos.ne'] at hy_mem
  tfae_finish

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

/-- **Remark (L1070)**: order continuity of the norm in `F` is essential in Theorem 3.3, as the
identity operator on `ℓ^∞ = (ℕ →ᵇ ℝ)` is almost limited while being neither L-weakly compact nor
M-weakly compact. -/
theorem id_linfty_aLim_not_Lwc_not_Mwc :
    let idL := ContinuousLinearMap.id ℝ (ℕ →ᵇ ℝ)
    idL.IsAlmostLimitedOperator ∧ ¬ idL.IsLWeaklyCompactOperator ∧
      ¬ idL.IsMWeaklyCompactOperator := by
  intro idL
  refine ⟨?_, ?_, ?_⟩
  · rw [ContinuousLinearMap.isAlmostLimitedOperator_iff]
    simpa [idL] using isAlmostLimitedSet_closedBall_bcf_nat
  · intro hlwc
    have hmem : ∀ n : ℕ, bcfSingle n ∈ solidHull ((idL : (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ)) ''
        Metric.closedBall 0 1) := fun n ↦
      ⟨bcfSingle n, ⟨bcfSingle n, mem_closedBall_zero_iff.mpr (norm_bcfSingle n).le, rfl⟩, le_rfl⟩
    have hlim := hlwc.2 bcfSingle hmem isDisjointSeq_bcfSingle
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto' hlim fun n ↦ by simp [norm_bcfSingle]
    linarith
  · intro hmwc
    have hbdd : Bornology.IsBounded (range bcfSingle) :=
      isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨n, rfl⟩; exact (norm_bcfSingle n).le⟩
    have hlim := hmwc isDisjointSeq_bcfSingle hbdd
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto' hlim fun n ↦ by simp [idL, norm_bcfSingle]
    linarith

end Theorem3_3

/-! ### 4. Theorem 3.4 -/

section Theorem3_4

/-- **Theorem 3.4**: if `E` is an AL-space and `F` has order-continuous norm, then every almost
limited operator `T : E →L[ℝ] F` admits a modulus `M : E →L[ℝ] F` that is almost limited. -/
theorem exists_modulus_isAlmostLimitedOperator_of_hasALNorm
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [HasALNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] [HasOrderContinuousNorm F]
    {T : E →L[ℝ] F} (hT : T.IsAlmostLimitedOperator) :
    ∃ M : E →L[ℝ] F, T.IsOperatorModulus M ∧ M.IsAlmostLimitedOperator := by
  have hT_lwc : T.IsLWeaklyCompactOperator :=
    ContinuousLinearMap.isAlmostLimitedOperator_iff_isLWeaklyCompactOperator.mp hT
  obtain ⟨_, M, hMod, _, hM_lwc⟩ :=
    ContinuousLinearMap.exists_modulus_norm_eq_isLWeaklyCompactOperator_of_hasALNorm hT_lwc
  exact ⟨M, hMod, hM_lwc.isAlmostLimitedOperator⟩

end Theorem3_4

/-! ### 5. Theorem 3.5 -/

section Theorem3_5

private lemma isClosed_Icc_solid {L : Type*} [NormedAddCommGroup L] [Lattice L]
    [IsOrderedAddMonoid L] [HasSolidNorm L] (a b : L) : IsClosed (Set.Icc a b) := by
  have h1 : IsClosed {x : L | a ≤ x} := by
    have heq : {x : L | a ≤ x} = (fun x ↦ x - a) ⁻¹' {z : L | 0 ≤ z} := by
      ext x; simp [sub_nonneg]
    rw [heq]
    exact isClosed_nonneg.preimage (continuous_id.sub continuous_const)
  have h2 : IsClosed {x : L | x ≤ b} := by
    have heq : {x : L | x ≤ b} = (fun x ↦ b - x) ⁻¹' {z : L | 0 ≤ z} := by
      ext x; simp [sub_nonneg]
    rw [heq]
    exact isClosed_nonneg.preimage (continuous_const.sub continuous_id)
  exact h1.inter h2

/-- **Theorem 3.5**: if `E` is an infinite-dimensional Banach lattice with order-continuous norm,
`F` is a nontrivial Banach lattice with property `(d)`, and every almost limited operator
`E →L[ℝ] F` is M-weakly compact, then `OrderedDual E` and `F` both have order-continuous norms. -/
theorem hasOrderContinuousNorm_dual_and_codomain_of_almostLimited_subset_mWeaklyCompact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    (hinf : ¬ FiniteDimensional ℝ E) [HasOrderContinuousNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] [Nontrivial F] [HasPropertyD F]
    (hsub : ∀ T : E →L[ℝ] F, T.IsAlmostLimitedOperator → T.IsMWeaklyCompactOperator) :
    HasOrderContinuousNorm (OrderedDual E) ∧ HasOrderContinuousNorm F := by
  have hKB : IsKBSpace (OrderedDual E) :=
    isKBSpace_orderedDual_of_compact_subset_almostMWeaklyCompact (Y := F) fun T hT ↦
      (hsub T (hT.totallyBounded_image_closedBall 1).isLimitedSet.isAlmostLimitedSet)
        |>.isAlmostMWeaklyCompactOperator
  have hOC_dual : HasOrderContinuousNorm (OrderedDual E) := IsKBSpace.hasOrderContinuousNorm
  refine ⟨hOC_dual, ?_⟩
  by_contra hnotOC
  have hnotTop : orderContinuousPart F ≠ ⊤ := fun htop ↦
    hnotOC (orderContinuousPart_eq_top_iff.mp htop)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : F, y₀ ∉ orderContinuousPart F := by
    by_contra hall; push Not at hall
    exact hnotTop (Submodule.eq_top_iff'.mpr hall)
  have hu₀_not : |y₀| ∉ orderContinuousPart F := fun hmem ↦
    hy₀ (abs_mem_orderContinuousPart_iff.mp hmem)
  rw [mem_orderContinuousPart_iff_disjoint_tendsto_zero] at hu₀_not
  push Not at hu₀_not
  obtain ⟨d, hd_Icc, hd_disj, hd_nlim⟩ := hu₀_not
  rw [Metric.tendsto_nhds] at hd_nlim
  push Not at hd_nlim
  obtain ⟨δ₀, hδ₀, hfreq⟩ := hd_nlim
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have hfreq' : ∃ᶠ n in atTop, δ < ‖d n‖ := hfreq.mono fun n hn ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn
    exact (half_lt_self hδ₀).trans_le hn
  obtain ⟨φ, hφ_mono, hφ_gt⟩ := extraction_of_frequently_atTop hfreq'
  let u : F := δ⁻¹ • |y₀|
  have hu0 : 0 ≤ u := smul_nonneg (inv_nonneg.mpr hδ.le) (abs_nonneg y₀)
  let v : ℕ → F := fun k ↦ ‖d (φ k)‖⁻¹ • d (φ k)
  have hv_norm (k : ℕ) : ‖v k‖ = 1 := by
    have hk_pos : 0 < ‖d (φ k)‖ := hδ.trans (hφ_gt k)
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos),
      inv_mul_cancel₀ hk_pos.ne']
  have hv_Icc (k : ℕ) : v k ∈ Set.Icc (-u) u := by
    have hk_pos : 0 < ‖d (φ k)‖ := hδ.trans (hφ_gt k)
    have hv0 : 0 ≤ v k := smul_nonneg (inv_nonneg.mpr hk_pos.le) (hd_Icc (φ k)).1
    have hinv_le : ‖d (φ k)‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (hφ_gt k).le
    have hvu : v k ≤ u :=
      (smul_le_smul_of_nonneg_left ((hd_Icc (φ k)).2.trans_eq (abs_abs y₀))
        (inv_nonneg.mpr hk_pos.le)).trans
        (smul_le_smul_of_nonneg_right hinv_le (abs_nonneg y₀))
    exact ⟨(neg_nonpos.mpr hu0).trans hv0, hvu⟩
  have hv_disj : IsDisjointSeq v := fun i j hij ↦ by
    have hi_pos : 0 < ‖d (φ i)‖ := hδ.trans (hφ_gt i)
    have hj_pos : 0 < ‖d (φ j)‖ := hδ.trans (hφ_gt j)
    let M : ℝ := max ‖d (φ i)‖⁻¹ ‖d (φ j)‖⁻¹
    have hM_pos : 0 < M := lt_of_lt_of_le (inv_pos.mpr hi_pos) (le_max_left _ _)
    have hdisj_ij : |d (φ i)| ⊓ |d (φ j)| = 0 := hd_disj (hφ_mono.injective.ne hij)
    refine le_antisymm ?_ (le_inf (abs_nonneg _) (abs_nonneg _))
    calc |v i| ⊓ |v j|
        = (‖d (φ i)‖⁻¹ • |d (φ i)|) ⊓ (‖d (φ j)‖⁻¹ • |d (φ j)|) := by
          dsimp [v]; rw [abs_smul_real, abs_smul_real, abs_of_pos (inv_pos.mpr hi_pos),
            abs_of_pos (inv_pos.mpr hj_pos)]
      _ ≤ (M • |d (φ i)|) ⊓ (M • |d (φ j)|) :=
          inf_le_inf (smul_le_smul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
            (smul_le_smul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      _ = M • (|d (φ i)| ⊓ |d (φ j)|) :=
          ((OrderIso.smulRight (β := F) hM_pos).map_inf _ _).symm
      _ = 0 := by rw [hdisj_ij, smul_zero]
  obtain ⟨x, hx0, hx_norm, hx_disj⟩ :=
    exists_isDisjointSeq_norm_eq_one_of_not_finiteDimensional hinf
  choose ψ₀ hψ₀_norm hψ₀_eval using fun n ↦
    exists_dual_vector ℝ (x n) (by rw [hx_norm n]; exact one_ne_zero)
  let ψ : ℕ → OrderedDual E := fun n ↦ |OrderedDual.toOrderedDual (ψ₀ n)|
  have hψ0 (n : ℕ) : 0 ≤ ψ n := abs_nonneg _
  have hψ_norm (n : ℕ) : ‖ψ n‖ = 1 := by
    dsimp [ψ]; rw [norm_abs_eq_norm, OrderedDual.norm_toOrderedDual, hψ₀_norm n]
  have hψ_eval (n : ℕ) : OrderedDual.ofOrderedDual (ψ n) (x n) = 1 := by
    refine le_antisymm ?_ ?_
    · calc OrderedDual.ofOrderedDual (ψ n) (x n)
          ≤ ‖OrderedDual.ofOrderedDual (ψ n)‖ * ‖x n‖ :=
            (le_abs_self _).trans ((OrderedDual.ofOrderedDual (ψ n)).le_opNorm (x n))
        _ = ‖ψ n‖ * ‖x n‖ := by rw [OrderedDual.norm_ofOrderedDual]
        _ = 1 := by rw [hψ_norm n, hx_norm n, mul_one]
    · have hle := OrderedDual.le_iff.mp
        (le_abs_self (OrderedDual.toOrderedDual (ψ₀ n))) (x n) (hx0 n)
      simpa [ψ, hψ₀_eval n, hx_norm n] using hle
  let g : ℕ → OrderedDual E := fun n ↦ OrderedDual.carrierProj (x n) (ψ n)
  have hg_norm (n : ℕ) : ‖OrderedDual.ofOrderedDual (g n)‖ ≤ 1 := by
    rw [OrderedDual.norm_ofOrderedDual]
    exact (OrderedDual.norm_carrierProj_le (x n) (ψ n)).trans (hψ_norm n).le
  have hg_disj : IsDisjointSeq g := fun m n hmn ↦ by
    change |g m| ⊓ |g n| = 0
    rw [abs_of_nonneg (OrderedDual.carrierProj_nonneg _ _),
      abs_of_nonneg (OrderedDual.carrierProj_nonneg _ _)]
    have hxm_xn : x m ⊓ x n = 0 := by
      have h : |x m| ⊓ |x n| = 0 := hx_disj hmn
      rwa [abs_of_nonneg (hx0 m), abs_of_nonneg (hx0 n)] at h
    exact OrderedDual.carrierProj_inf_carrierProj_of_inf_eq_zero (hx0 m) (hx0 n) hxm_xn
      (ψ m) (ψ n)
  have hg_bdd : Bornology.IsBounded (range g) := isBounded_iff_forall_norm_le.mpr ⟨1, by
    rintro _ ⟨n, rfl⟩; rw [← OrderedDual.norm_ofOrderedDual]; exact hg_norm n⟩
  have hg_ws : OrderedDual.IsWeakStarNullSeq g :=
    isWeakStarNullSeq_of_isDisjointSeq_isBounded_of_hasOrderContinuousNorm hg_disj hg_bdd
  let R : E →L[ℝ] C₀(ℕ, ℝ) :=
    c0EvalCLM (fun n ↦ OrderedDual.ofOrderedDual (g n))
      ((OrderedDual.isWeakStarNullSeq_def g).mp hg_ws) zero_le_one hg_norm
  have hR_norm : ‖R‖ ≤ 1 := norm_c0EvalCLM_le _ _ _ _
  have hS_bdd : ∀ (s : Finset ℕ) (c : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ k ∈ s, |c k| ≤ B) →
      ‖∑ k ∈ s, c k • v k‖ ≤ ‖u‖ * B := fun s c B hB hc ↦ by
    have hord : |∑ k ∈ s, c k • v k| ≤ B • u :=
      abs_sum_smul_le_of_disjoint_Icc hu0 hv_Icc hv_disj s c hB hc
    have hnorm := HasSolidNorm.solid (hord.trans_eq (abs_of_nonneg (smul_nonneg hB hu0)).symm)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hB] at hnorm
    linarith
  let S : C₀(ℕ, ℝ) →L[ℝ] F := c0SeriesCLM v (norm_nonneg u) hS_bdd
  have hSR_alim : (S.comp R).IsAlmostLimitedOperator := by
    rw [ContinuousLinearMap.isAlmostLimitedOperator_iff]
    refine (hasPropertyD_iff_isAlmostLimitedSet_Icc.mp inferInstance hu0).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    let ξ : C₀(ℕ, ℝ) := R z
    have hξ_norm : ‖ξ‖ ≤ 1 := (R.le_opNorm z).trans
      ((mul_le_of_le_one_right (norm_nonneg R) (mem_closedBall_zero_iff.mp hz)).trans hR_norm)
    have hlim := (summable_c0_smul (norm_nonneg u) hS_bdd ξ).hasSum.tendsto_sum_nat
    rw [← c0SeriesCLM_apply v (norm_nonneg u) hS_bdd ξ] at hlim
    refine (isClosed_Icc_solid (-u) u).mem_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
    have habs_sum : |∑ k ∈ Finset.range N, ξ k • v k| ≤ (1 : ℝ) • u :=
      abs_sum_smul_le_of_disjoint_Icc hu0 hv_Icc hv_disj (Finset.range N) ξ zero_le_one
        fun k _ ↦ (Real.norm_eq_abs (ξ k)).symm.trans_le ((ξ.norm_coe_le_norm k).trans hξ_norm)
    rw [one_smul] at habs_sum
    exact ⟨neg_le.mp ((neg_le_abs _).trans habs_sum), (le_abs_self _).trans habs_sum⟩
  have hSR_mwc : (S.comp R).IsMWeaklyCompactOperator := hsub (S.comp R) hSR_alim
  have hx_bdd : Bornology.IsBounded (range x) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨n, rfl⟩; exact (hx_norm n).le⟩
  have hSR_lim := hSR_mwc hx_disj hx_bdd
  have hSR_xn (n : ℕ) : (S.comp R) (x n) = v n := by
    have hRx : R (x n) = ZeroAtInftyContinuousMap.single n (1 : ℝ) := by
      ext k
      dsimp only [R]
      rw [c0EvalCLM_apply, ZeroAtInftyContinuousMap.single_apply]
      split_ifs with hkn
      · subst hkn
        dsimp only [g]
        rw [OrderedDual.carrierProj_apply_of_mem_Icc (hx0 k) (hψ0 k) (hx0 k) le_rfl,
          hψ_eval k]
      · have hdisj_xn : |x n| ⊓ x k = 0 := by
          have h : |x n| ⊓ |x k| = 0 := hx_disj (Ne.symm hkn)
          rwa [abs_of_nonneg (hx0 k)] at h
        dsimp only [g]
        exact OrderedDual.carrierProj_apply_eq_zero_of_inf_eq_zero (hx0 k) (ψ k) hdisj_xn
    change S (R (x n)) = v n
    rw [hRx, c0SeriesCLM_single, one_smul]
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto' hSR_lim fun n ↦ by
    rw [hSR_xn n, hv_norm n]
  linarith

end Theorem3_5

/-! ### 6. Lemma 3.6 -/

section Lemma3_6

/-- **Lemma 3.6 (erratum-repaired)**: assuming either `T : E →L[ℝ] F` is order-bounded or
`OrderedDual E` has weak*-sequentially continuous lattice operations, `T` is positively limited
iff `(T* f_n)(x_n) → 0` for every disjoint norm-bounded nonnegative sequence `(x_n)` in `E` and
every nonnegative weak*-null sequence `(f_n)` in `OrderedDual F`. -/
theorem isPositivelyLimitedOperator_iff_disjoint_apply_tendsto_zero_paper
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] {T : E →L[ℝ] F}
    (h : T.IsOrderBoundedOperator ∨ HasWeakStarSeqContinuousLatticeOps E) :
    T.IsPositivelyLimitedOperator ↔
      ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → (∀ n, 0 ≤ x n) → Bornology.IsBounded (range x) →
        ∀ ⦃f : ℕ → OrderedDual F⦄, (∀ n, 0 ≤ f n) → OrderedDual.IsWeakStarNullSeq f →
          Tendsto (fun n ↦ OrderedDual.ofOrderedDual (OrderedDual.dualMap T (f n)) (x n))
            atTop (𝓝 0) :=
  ContinuousLinearMap.isPositivelyLimitedOperator_iff_disjoint_apply_tendsto_zero h

/-- **Erratum refutation for Lemma 3.6**: without assuming order-boundedness of `T` or weak*-
sequential continuity of lattice operations in `OrderedDual E`, `(T* f_n)(x_n) → 0` on disjoint
bounded nonnegative `(x_n)` and nonnegative weak*-null `(f_n)` does not imply that `T` is
positively limited (witnessed by `exists_counterexample_lemma_3_6` in `FourierCounterexamples`). -/
theorem not_forall_isPositivelyLimited_iff_disjoint_apply_tendsto_zero :
    ¬ (∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
      [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
      [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] (T : E →L[ℝ] F),
      (∀ (x : ℕ → E) (f : ℕ → OrderedDual F),
        (∀ n, 0 ≤ x n) → Bornology.IsBounded (range x) → IsDisjointSeq x →
        (∀ n, 0 ≤ f n) → OrderedDual.IsWeakStarNullSeq f →
        Tendsto (fun n ↦ OrderedDual.ofOrderedDual (OrderedDual.dualMap T (f n)) (x n))
          atTop (𝓝 0)) → T.IsPositivelyLimitedOperator) := by
  intro hall
  obtain ⟨E, F, _, _, _, _, _, _, _, _, _, _, _, _, _, _, T, hcond, hnot⟩ :=
    exists_counterexample_lemma_3_6
  exact hnot (hall E F T hcond)

end Lemma3_6

/-! ### 7. Theorem 3.7 and AM-Space Remark -/

section Theorem3_7

private lemma isAlmostLimitedOperator_of_nonneg_of_disjoint_bdd_orderBounded
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [HasLimitedOrderIntervals F]
    (hdb : ∀ x : ℕ → E, IsDisjointSeq x → Bornology.IsBounded (range x) →
      BddBelow (range x) ∧ BddAbove (range x))
    {S : E →L[ℝ] F} (hS : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S x) : S.IsAlmostLimitedOperator := by
  have : HasWeakStarSeqContinuousLatticeOps F :=
    hasWeakStarSeqContinuousLatticeOps_iff_hasLimitedOrderIntervals.mpr inferInstance
  have : HasPropertyD F := inferInstance
  have hS_reg : S.IsRegularOperator := ⟨S, 0, hS, fun _ _ ↦ le_rfl, (sub_zero S).symm⟩
  refine ContinuousLinearMap.isAlmostLimitedOperator_of_nonneg_disjoint_apply_tendsto_zero
    hS_reg.isOrderBoundedOperator fun x hx_disj hx0 hx1 f hf_disj hf0 hf_ws ↦ ?_
  have hx_bdd : Bornology.IsBounded (range x) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨n, rfl⟩; exact hx1 n⟩
  obtain ⟨_, ⟨u, hu⟩⟩ := hdb x hx_disj hx_bdd
  have hmono : Monotone S := fun a b hab ↦ by
    have h := hS (sub_nonneg.mpr hab); rwa [map_sub, sub_nonneg] at h
  refine squeeze_zero (fun n ↦ OrderedDual.nonneg_iff.mp (hf0 n) _ (hS (hx0 n)))
    (fun n ↦ ?_) (hf_ws (S u))
  have hsub := OrderedDual.nonneg_iff.mp (hf0 n) (S u - S (x n))
    (sub_nonneg.mpr (hmono (hu (mem_range_self n))))
  rw [map_sub] at hsub
  linarith

/-- **Theorem 3.7**: if `F` has limited order intervals and every disjoint norm-bounded sequence
in `E` is order-bounded, then every regular operator `T : E →L[ℝ] F` is almost limited
(neither `HasOrderContinuousNorm (OrderedDual E)` — nor `HasAMNorm E` per Remark L1157 — nor
`CompleteSpace F` / `HasOrderContinuousNorm F` is needed). -/
theorem isAlmostLimitedOperator_of_isRegularOperator_of_disjoint_bdd_orderBounded
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [HasLimitedOrderIntervals F]
    (hdb : ∀ x : ℕ → E, IsDisjointSeq x → Bornology.IsBounded (range x) →
      BddBelow (range x) ∧ BddAbove (range x))
    {T : E →L[ℝ] F} (hT : T.IsRegularOperator) : T.IsAlmostLimitedOperator := by
  obtain ⟨T₁, T₂, hT₁, hT₂, rfl⟩ := hT
  exact (isAlmostLimitedOperator_of_nonneg_of_disjoint_bdd_orderBounded hdb hT₁).sub
    (isAlmostLimitedOperator_of_nonneg_of_disjoint_bdd_orderBounded hdb hT₂)

end Theorem3_7

/-! ### 8. Theorem 3.8 -/

section Theorem3_8

/-- An operator `T : E →L[ℝ] E` lies in the *ideal center* of `E` if `|T x| ≤ C • |x|` for some
nonnegative real constant `C` and all `x : E`. -/
def IsInIdealCenter {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    (T : E →L[ℝ] E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |T x| ≤ C • |x|

/-- Unfolding lemma for `IsInIdealCenter`. -/
theorem isInIdealCenter_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    (T : E →L[ℝ] E) : IsInIdealCenter T ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |T x| ≤ C • |x| :=
  Iff.rfl

/-- Characterization of `IsInIdealCenter`. -/
@[simp, grind =]
theorem isInIdealCenter_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    {T : E →L[ℝ] E} : IsInIdealCenter T ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |T x| ≤ C • |x| :=
  Iff.rfl

/-- **Theorem 3.8**: if `E` has the dual positive Schur property, then every positive operator
`T : E →L[ℝ] E` in the ideal center of `E` is positively limited. -/
theorem isPositivelyLimitedOperator_of_nonneg_of_isInIdealCenter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [HasDualPositiveSchurProperty E]
    {T : E →L[ℝ] E} (hT_pos : ∀ x : E, 0 ≤ x → 0 ≤ T x) (hT_cent : IsInIdealCenter T) :
    T.IsPositivelyLimitedOperator := by
  obtain ⟨C, hC0, hC⟩ := hT_cent
  rw [ContinuousLinearMap.isPositivelyLimitedOperator_iff]
  intro f hf0 hf_ws
  have hnorm_lim : Tendsto (fun n ↦ C * ‖f n‖) atTop (𝓝 0) := by
    have hf_norm : Tendsto (fun n ↦ ‖f n‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp
        (HasDualPositiveSchurProperty.tendsto_zero_of_nonneg_isWeakStarNullSeq hf0 hf_ws)
    simpa only [mul_zero] using hf_norm.const_mul C
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hnorm_lim
  have heq : (OrderedDual.ofOrderedDual (f n)).comp T =
      OrderedDual.ofOrderedDual (OrderedDual.dualMap T (f n)) := by
    ext x; exact (OrderedDual.dualMap_apply T (f n) x).symm
  rw [heq, OrderedDual.norm_ofOrderedDual]
  have h0_dual : 0 ≤ OrderedDual.dualMap T (f n) :=
    OrderedDual.nonneg_iff.mpr fun x hx ↦ by
      rw [OrderedDual.dualMap_apply]
      exact OrderedDual.nonneg_iff.mp (hf0 n) (T x) (hT_pos x hx)
  have hle_dual : OrderedDual.dualMap T (f n) ≤ C • f n := fun x hx ↦ by
    rw [OrderedDual.dualMap_apply]
    have hTx_le : T x ≤ C • x := (le_abs_self (T x)).trans ((hC x).trans_eq (by
      rw [abs_of_nonneg hx]))
    have hdiff := OrderedDual.nonneg_iff.mp (hf0 n) (C • x - T x) (sub_nonneg.mpr hTx_le)
    rw [map_sub, map_smul, smul_eq_mul] at hdiff
    change OrderedDual.ofOrderedDual (f n) (T x) ≤ C * OrderedDual.ofOrderedDual (f n) x
    linarith
  have hnorm_le := norm_le_norm_of_nonneg_of_le h0_dual hle_dual
  rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC0] at hnorm_le

end Theorem3_8

/-! ### 9–11. Proposition 3.9, Assertion 3.10, and Corollary 3.11 -/

section EnvelopingSpaces

/-- **Proposition 3.9**: operator-norm limits of sequences of positively
limited operators into a Banach lattice are positively limited. -/
theorem isPositivelyLimitedOperator_of_tendsto_paper
    {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F] [CompleteSpace F]
    {S : ℕ → X →L[ℝ] F} {T : X →L[ℝ] F}
    (hS : ∀ n, (S n).IsPositivelyLimitedOperator) (hlim : Tendsto S atTop (𝓝 T)) :
    T.IsPositivelyLimitedOperator :=
  ContinuousLinearMap.isPositivelyLimitedOperator_of_tendsto hS hlim

/-- **Proposition 3.9** (`\label{p-Lim-closed}`, submodule form): `positivelyLimitedSubmodule X F`
is norm-closed in `X →L[ℝ] F` whenever `F` is complete. -/
theorem isClosed_positivelyLimitedSubmodule_paper
    {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F] [CompleteSpace F] :
    IsClosed (ContinuousLinearMap.positivelyLimitedSubmodule X F : Set (X →L[ℝ] F)) :=
  ContinuousLinearMap.isClosed_positivelyLimitedSubmodule

/-- **Assertion 3.10**: if `P` is a norm-closed submodule of
`E →L[ℝ] F` with `F` complete, then `RegularEnveloping P` is a Banach space under the enveloping
norm. -/
theorem completeSpace_regularEnveloping_of_isClosed
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [HasSolidNorm E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    {P : Submodule ℝ (E →L[ℝ] F)} (hP : IsClosed (P : Set (E →L[ℝ] F))) :
    CompleteSpace (ContinuousLinearMap.RegularEnveloping P) :=
  ContinuousLinearMap.completeSpace_regularEnveloping hP

/-- **Corollary 3.11**: `span(p-Lim_+(E, F))` is a Banach space under the
regular positively-limited enveloping norm. -/
theorem completeSpace_regularEnveloping_positivelyLimited_paper
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [HasSolidNorm E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] :
    CompleteSpace
      (ContinuousLinearMap.RegularEnveloping
        (ContinuousLinearMap.positivelyLimitedSubmodule E F)) :=
  ContinuousLinearMap.completeSpace_regularEnveloping_positivelyLimited

end EnvelopingSpaces

/-! ### 12. Theorem 3.12 -/

section Theorem3_12

/-- **Theorem 3.12**: for a nontrivial normed space `X` and a Banach lattice `F`,
`aLim(X, F) ⊆ aLwc(X, F)` if and only if `F` has order-continuous norm. -/
theorem almostLimited_subset_almostLWeaklyCompact_iff_hasOrderContinuousNorm
    (X F : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] :
    (∀ T : X →L[ℝ] F, T.IsAlmostLimitedOperator → T.IsAlmostLWeaklyCompactOperator) ↔
      HasOrderContinuousNorm F := by
  constructor
  · intro h
    by_contra hnotOC
    have hnotTop : orderContinuousPart F ≠ ⊤ := fun htop ↦
      hnotOC (orderContinuousPart_eq_top_iff.mp htop)
    obtain ⟨y₀, hy₀⟩ : ∃ y₀ : F, y₀ ∉ orderContinuousPart F := by
      by_contra hall; push Not at hall
      exact hnotTop (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    obtain ⟨φ, _, hφ_eval⟩ := exists_dual_vector ℝ x₀ hx₀_pos.ne'
    let T : X →L[ℝ] F := φ.smulRight y₀
    have hT_cpt : IsCompactOperator T := by
      refine (isCompactOperator_iff_isCompact_closure_image_closedBall
        (T : X →ₗ[ℝ] F) zero_lt_one).mpr ?_
      have hK : IsCompact ((fun t : ℝ ↦ t • y₀) '' Metric.closedBall (0 : ℝ) ‖φ‖) :=
        (isCompact_closedBall (0 : ℝ) ‖φ‖).image (continuous_id.smul continuous_const)
      have hsub : (T : X → F) '' Metric.closedBall 0 1 ⊆
          (fun t : ℝ ↦ t • y₀) '' Metric.closedBall (0 : ℝ) ‖φ‖ := by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨φ x, mem_closedBall_zero_iff.mpr ?_, rfl⟩
        exact (φ.le_opNorm x).trans
          (mul_le_of_le_one_right (norm_nonneg φ) (mem_closedBall_zero_iff.mp hx))
      exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
    have hT_alim : T.IsAlmostLimitedOperator :=
      (hT_cpt.totallyBounded_image_closedBall 1).isLimitedSet.isAlmostLimitedSet
    have hT_alwc : T.IsAlmostLWeaklyCompactOperator := h T hT_alim
    have hTx₀ : T x₀ ∈ orderContinuousPart F :=
      (ContinuousLinearMap.isAlmostLWeaklyCompactOperator_iff_weakNull_disjoint.mp hT_alwc).1 x₀
    have hTx₀_eq : T x₀ = ‖x₀‖ • y₀ := by
      change φ x₀ • y₀ = ‖x₀‖ • y₀
      rw [hφ_eval, RCLike.ofReal_real_eq_id, id_eq]
    rw [hTx₀_eq] at hTx₀
    have hy₀_mem : ‖x₀‖⁻¹ • (‖x₀‖ • y₀) ∈ orderContinuousPart F :=
      (orderContinuousPart F).smul_mem ‖x₀‖⁻¹ hTx₀
    rw [inv_smul_smul₀ hx₀_pos.ne'] at hy₀_mem
    exact hy₀ hy₀_mem
  · intro hOC T hT
    have := hOC
    rw [ContinuousLinearMap.isAlmostLWeaklyCompactOperator_iff_weakNull_disjoint]
    refine ⟨fun x ↦ ?_, fun x f hx_wk hf_disj hf_bdd ↦ ?_⟩
    · rw [orderContinuousPart_eq_top_iff.mpr hOC]
      exact Submodule.mem_top
    · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx_wk.isBounded_range_of_toWeakSpace
      let R : ℝ := max C 1
      have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
      have hf_ws : OrderedDual.IsWeakStarNullSeq f :=
        isWeakStarNullSeq_of_isDisjointSeq_isBounded_of_hasOrderContinuousNorm hf_disj hf_bdd
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hT.2 f hf_disj hf_ws (ε / (2 * R)) (by positivity)] with n hn
      rw [Real.dist_eq, sub_zero]
      have hx_ball : R⁻¹ • x n ∈ Metric.closedBall (0 : X) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hR), inv_mul_le_iff₀ hR, mul_one]
        exact (hC _ (mem_range_self n)).trans (le_max_left C 1)
      have hbound := hn (T (R⁻¹ • x n)) ⟨R⁻¹ • x n, hx_ball, rfl⟩
      have heq : OrderedDual.ofOrderedDual (f n) (T (x n)) =
          R * OrderedDual.ofOrderedDual (f n) (T (R⁻¹ • x n)) := by
        rw [map_smul, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
      rw [heq, abs_mul, abs_of_pos hR]
      calc R * |OrderedDual.ofOrderedDual (f n) (T (R⁻¹ • x n))|
          ≤ R * (ε / (2 * R)) := mul_le_mul_of_nonneg_left hbound hR.le
        _ = ε / 2 := by field_simp [hR.ne']
        _ < ε := half_lt_self hε

end Theorem3_12

/-! ### 13. Proposition 3.13 -/

section Proposition3_13

/-- **Proposition 3.13**: if `OrderedDual E` is a KB-space, then every positive almost limited
operator `T : E →L[ℝ] F` is almost M-weakly compact. -/
theorem isAlmostMWeaklyCompactOperator_of_nonneg_of_isAlmostLimited
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [IsKBSpace (OrderedDual E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F]
    {T : E →L[ℝ] F} (hT_pos : ∀ x : E, 0 ≤ x → 0 ≤ T x) (hT : T.IsAlmostLimitedOperator) :
    T.IsAlmostMWeaklyCompactOperator :=
  hT.isAlmostMWeaklyCompactOperator_of_nonneg (fun _ hx ↦ hT_pos _ hx)

end Proposition3_13

/-! ### 14. Theorem 3.14 -/

section Theorem3_14

/-- **Theorem 3.14**: if `OrderedDual E` and `F` both have order-continuous norms, then every
operator in the linear span of positive almost limited operators `E →L[ℝ] F` is M-weakly
compact. -/
theorem isMWeaklyCompactOperator_of_mem_span_nonneg_isAlmostLimited
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [HasOrderContinuousNorm (OrderedDual E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] [HasOrderContinuousNorm F]
    {T : E →L[ℝ] F}
    (hT : T ∈ Submodule.span ℝ {S : E →L[ℝ] F |
      (∀ x : E, 0 ≤ x → 0 ≤ S x) ∧ S.IsAlmostLimitedOperator}) :
    T.IsMWeaklyCompactOperator := by
  refine Submodule.span_induction (fun S hS ↦ ?_)
    ContinuousLinearMap.isMWeaklyCompactOperator_zero
    (fun _ _ _ _ h1 h2 ↦ h1.add h2) (fun c _ _ h1 ↦ h1.smul c) hT
  rcases hS with ⟨hS_pos, hS_alim⟩
  have hS_lwc : S.IsLWeaklyCompactOperator :=
    ContinuousLinearMap.isAlmostLimitedOperator_iff_isLWeaklyCompactOperator.mp hS_alim
  have hS_aob : IsAlmostOrderBoundedSet ((S : E → F) '' Metric.closedBall 0 1) :=
    hS_lwc.isAlmostOrderBoundedSet
  intro x hx_disj hx_bdd
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  let R : ℝ := max C 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hx_abs_bdd : Bornology.IsBounded (range fun n ↦ |x n|) :=
    isBounded_iff_forall_norm_le.mpr ⟨C, by
      rintro _ ⟨n, rfl⟩
      rw [norm_abs_eq_norm]
      exact hC _ (mem_range_self n)⟩
  have hx_abs_wk : Tendsto (fun n ↦ toWeakSpace ℝ E |x n|) atTop (𝓝 0) :=
    tendsto_toWeakSpace_of_isDisjointSeq_of_hasOrderContinuousNorm_orderedDual
      hx_abs_bdd hx_disj.abs
  have hS_abs_wk : Tendsto (fun n ↦ toWeakSpace ℝ F (S |x n|)) atTop (𝓝 0) := by
    have h0E : (0 : WeakSpace ℝ E) = toWeakSpace ℝ E 0 := rfl
    have h0F : (0 : WeakSpace ℝ F) = toWeakSpace ℝ F 0 := rfl
    rw [h0F, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro φ
    have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (h0E ▸ hx_abs_wk))
      (φ.comp S)
    simpa using hev
  have hS_abs_le (z : E) : |S z| ≤ S |z| := by
    have hm : Monotone S := fun a b hab ↦ by
      have h := hS_pos (b - a) (sub_nonneg.mpr hab); rwa [map_sub, sub_nonneg] at h
    exact sup_le (hm (le_abs_self z)) (map_neg S z ▸ hm (neg_le_abs z))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u₀, hu₀, hu₀_approx⟩ :=
    isAlmostOrderBoundedSet_iff_norm_sub_posPart.mp hS_aob (ε / (2 * R)) (by positivity)
  let u : F := R • u₀
  have hu0 : 0 ≤ u := smul_nonneg hR.le hu₀
  let w : ℕ → F := fun n ↦ |S (x n)| ⊓ u
  have hw0 (n : ℕ) : 0 ≤ w n := le_inf (abs_nonneg _) hu0
  have hwu (n : ℕ) : w n ≤ u := inf_le_right
  have hw_wk : Tendsto (fun n ↦ toWeakSpace ℝ F (w n)) atTop (𝓝 0) := by
    have h0F : (0 : WeakSpace ℝ F) = toWeakSpace ℝ F 0 := rfl
    rw [h0F, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro φ
    rw [map_zero]
    let ψ : OrderedDual F := OrderedDual.toOrderedDual φ
    have hnonneg_lim : ∀ θ : OrderedDual F, 0 ≤ θ →
        Tendsto (fun n ↦ OrderedDual.ofOrderedDual θ (w n)) atTop (𝓝 0) := fun θ hθ ↦ by
      have hθ_S : Tendsto (fun n ↦ OrderedDual.ofOrderedDual θ (S |x n|)) atTop (𝓝 0) := by
        have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (h0F ▸ hS_abs_wk))
          (OrderedDual.ofOrderedDual θ)
        simpa using hev
      refine squeeze_zero (fun n ↦ OrderedDual.nonneg_iff.mp hθ _ (hw0 n)) (fun n ↦ ?_) hθ_S
      have hle : w n ≤ S |x n| := inf_le_left.trans (hS_abs_le (x n))
      have hsub := OrderedDual.nonneg_iff.mp hθ _ (sub_nonneg.mpr hle)
      rw [map_sub] at hsub
      linarith
    have hdiff := (hnonneg_lim ψ⁺ (posPart_nonneg ψ)).sub
      (hnonneg_lim ψ⁻ (negPart_nonneg ψ))
    rw [sub_self] at hdiff
    refine hdiff.congr fun n ↦ ?_
    rw [← sub_apply, ← map_sub, posPart_sub_negPart,
      OrderedDual.ofOrderedDual_toOrderedDual]
  have hw_norm : Tendsto w atTop (𝓝 0) :=
    tendsto_zero_of_le_of_tendsto_toWeakSpace_zero hw0 hwu hw_wk
  have hrem_le (n : ℕ) : ‖(|S (x n)| - u)⁺‖ ≤ ε / 2 := by
    have hx_ball : R⁻¹ • x n ∈ Metric.closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hR), inv_mul_le_iff₀ hR, mul_one]
      exact (hC _ (mem_range_self n)).trans (le_max_left C 1)
    have hball_est := hu₀_approx (S (R⁻¹ • x n)) ⟨R⁻¹ • x n, hx_ball, rfl⟩
    have hsmul_eq : (|S (x n)| - u)⁺ = R • (|S (R⁻¹ • x n)| - u₀)⁺ := by
      have hS_scale : S (x n) = R • S (R⁻¹ • x n) := by
        rw [← map_smul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      have h1 : |S (x n)| - u = R • (|S (R⁻¹ • x n)| - u₀) := by
        rw [hS_scale, abs_smul_real, abs_of_pos hR]
        dsimp [u]
        rw [smul_sub]
      rw [h1]
      change ((R • (|S (R⁻¹ • x n)| - u₀)) ⊔ 0) = R • ((|S (R⁻¹ • x n)| - u₀) ⊔ 0)
      have hmap := ((OrderIso.smulRight (β := F) hR).map_sup (|S (R⁻¹ • x n)| - u₀) 0).symm
      simpa only [OrderIso.smulRight_apply, smul_zero] using hmap
    rw [hsmul_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    calc R * ‖(|S (R⁻¹ • x n)| - u₀)⁺‖
        ≤ R * (ε / (2 * R)) := mul_le_mul_of_nonneg_left hball_est hR.le
      _ = ε / 2 := by field_simp [hR.ne']
  filter_upwards [(Metric.tendsto_nhds.mp hw_norm) (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  rw [dist_zero_right] at hn
  have hsplit : |S (x n)| = w n + (|S (x n)| - u)⁺ := by
    have hsub : |S (x n)| - w n = (|S (x n)| - u)⁺ := by
      dsimp [w]
      calc |S (x n)| - (|S (x n)| ⊓ u)
          = |S (x n)| + (-(|S (x n)| ⊓ u)) := sub_eq_add_neg _ _
        _ = |S (x n)| + ((-|S (x n)|) ⊔ (-u)) := by rw [neg_inf]
        _ = (|S (x n)| + -|S (x n)|) ⊔ (|S (x n)| + -u) := add_sup _ _ _
        _ = 0 ⊔ (|S (x n)| - u) := by rw [add_neg_cancel, sub_eq_add_neg]
        _ = (|S (x n)| - u)⁺ := sup_comm 0 _
    calc |S (x n)| = w n + (|S (x n)| - w n) := (add_sub_cancel _ _).symm
      _ = w n + (|S (x n)| - u)⁺ := by rw [hsub]
  calc ‖S (x n)‖ = ‖|S (x n)|‖ := (norm_abs_eq_norm _).symm
    _ = ‖w n + (|S (x n)| - u)⁺‖ := by rw [← hsplit]
    _ ≤ ‖w n‖ + ‖(|S (x n)| - u)⁺‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hn (hrem_le n)
    _ = ε := add_halves ε

end Theorem3_14

/-! ### 15. Proposition 3.15 and Corollary 3.16 -/

section Proposition3_15

/-- **Proposition 3.15**: if `E` has order-continuous norm and every weakly compact operator
`X →L[ℝ] E` is almost limited, then either `E` is a KB-space or `X` has the Dunford–Pettis
property. -/
theorem isKBSpace_or_hasDunfordPettisProperty_of_weaklyCompact_subset_almostLimited
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E] [HasOrderContinuousNorm E]
    (hW : ∀ T : X →L[ℝ] E, T.IsWeaklyCompact → T.IsAlmostLimitedOperator) :
    IsKBSpace E ∨ TauCeti.HasDunfordPettisProperty ℝ X := by
  by_cases hKB : IsKBSpace E
  · exact Or.inl hKB
  · right
    obtain ⟨y, d, M, hd, hM0, hy0, hy_disj, hy_norm, hy_sum⟩ :=
      exists_disjoint_c0_copy_of_not_isKBSpace hKB
    have hS_bdd : ∀ (s : Finset ℕ) (c : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ k ∈ s, |c k| ≤ B) →
        ‖∑ k ∈ s, c k • y k‖ ≤ M * B := fun s c B hB hc ↦ by
      have habs : |∑ k ∈ s, c k • y k| ≤ B • ∑ k ∈ s, y k := by
        rw [abs_sum_smul_of_isDisjointSeq hy_disj c s, Finset.smul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [abs_of_nonneg (hy0 k)]
        exact smul_le_smul_of_nonneg_right (hc k hk) (hy0 k)
      have hnorm := HasSolidNorm.solid
        (habs.trans_eq (abs_of_nonneg (smul_nonneg hB (Finset.sum_nonneg fun k _ ↦ hy0 k))).symm)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hB] at hnorm
      exact hnorm.trans ((mul_le_mul_of_nonneg_left (hy_sum s) hB).trans_eq (mul_comm B M))
    let S : C₀(ℕ, ℝ) →L[ℝ] E := c0SeriesCLM y hM0 hS_bdd
    choose φ₀ hφ₀_norm hφ₀_eval using fun n ↦
      exists_dual_vector ℝ (y n) (hd.trans_le (hy_norm n)).ne'
    let φ : ℕ → OrderedDual E := fun n ↦ |OrderedDual.toOrderedDual (φ₀ n)|
    have hφ0 (n : ℕ) : 0 ≤ φ n := abs_nonneg _
    have hφ_norm (n : ℕ) : ‖φ n‖ = 1 := by
      dsimp [φ]; rw [norm_abs_eq_norm, OrderedDual.norm_toOrderedDual, hφ₀_norm n]
    have hφ_ge (n : ℕ) : ‖y n‖ ≤ OrderedDual.ofOrderedDual (φ n) (y n) := by
      have hle := OrderedDual.le_iff.mp
        (le_abs_self (OrderedDual.toOrderedDual (φ₀ n))) (y n) (hy0 n)
      simpa [φ, hφ₀_eval n] using hle
    let f : ℕ → OrderedDual E := fun n ↦ OrderedDual.carrierProj (y n) (φ n)
    have hf_disj : IsDisjointSeq f := fun m n hmn ↦ by
      change |f m| ⊓ |f n| = 0
      rw [abs_of_nonneg (OrderedDual.carrierProj_nonneg _ _),
        abs_of_nonneg (OrderedDual.carrierProj_nonneg _ _)]
      have hym_yn : y m ⊓ y n = 0 := by
        have h : |y m| ⊓ |y n| = 0 := hy_disj hmn
        rwa [abs_of_nonneg (hy0 m), abs_of_nonneg (hy0 n)] at h
      exact OrderedDual.carrierProj_inf_carrierProj_of_inf_eq_zero (hy0 m) (hy0 n) hym_yn
        (φ m) (φ n)
    have hf_bdd : Bornology.IsBounded (range f) := isBounded_iff_forall_norm_le.mpr ⟨1, by
      rintro _ ⟨n, rfl⟩
      exact (OrderedDual.norm_carrierProj_le (y n) (φ n)).trans (hφ_norm n).le⟩
    have hf_ws : OrderedDual.IsWeakStarNullSeq f :=
      isWeakStarNullSeq_of_isDisjointSeq_isBounded_of_hasOrderContinuousNorm hf_disj hf_bdd
    have hf_diag (n : ℕ) : d ≤ OrderedDual.ofOrderedDual (f n) (y n) := by
      dsimp [f]
      rw [OrderedDual.carrierProj_apply_of_mem_Icc (hy0 n) (hφ0 n) (hy0 n) le_rfl]
      exact (hy_norm n).trans (hφ_ge n)
    have hf_off (n k : ℕ) (hkn : k ≠ n) : OrderedDual.ofOrderedDual (f n) (y k) = 0 := by
      have hdisj_yk : |y k| ⊓ y n = 0 := by
        have h : |y k| ⊓ |y n| = 0 := hy_disj hkn
        rwa [abs_of_nonneg (hy0 n)] at h
      exact OrderedDual.carrierProj_apply_eq_zero_of_inf_eq_zero (hy0 n) (φ n) hdisj_yk
    rw [TauCeti.hasDunfordPettisProperty_iff]
    intro x g hx_wk hg_wk
    obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp hx_wk.isBounded_range_of_toWeakSpace
    obtain ⟨Cg, hCg⟩ := isBounded_iff_forall_norm_le.mp hg_wk.isBounded_range_of_toWeakSpace
    let Rx : ℝ := max Cx 1
    have hRx : 0 < Rx := lt_of_lt_of_le zero_lt_one (le_max_right Cx 1)
    let Mg : ℝ := max Cg 0
    have hMg0 : 0 ≤ Mg := le_max_right Cg 0
    have hg_bdd (k : ℕ) : ‖g k‖ ≤ Mg := (hCg _ (mem_range_self k)).trans (le_max_left Cg 0)
    have hg_ws : ∀ z : X, Tendsto (fun k ↦ g k z) atTop (𝓝 0) := fun z ↦ by
      have h0 : (0 : WeakSpace ℝ (StrongDual ℝ X)) = toWeakSpace ℝ (StrongDual ℝ X) 0 := rfl
      have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (h0 ▸ hg_wk))
        (NormedSpace.inclusionInDoubleDual ℝ X z)
      simpa using hev
    let R : X →L[ℝ] C₀(ℕ, ℝ) := c0EvalCLM g hg_ws hMg0 hg_bdd
    have hR_wk : R.IsWeaklyCompact := isWeaklyCompact_c0EvalCLM hg_wk hMg0 hg_bdd
    let T : X →L[ℝ] E := S.comp R
    have hT_alim : T.IsAlmostLimitedOperator := hW T (hR_wk.clm_comp S)
    have hfn_Txn : Tendsto (fun n ↦ |OrderedDual.ofOrderedDual (f n) (T (x n))|)
        atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hT_alim.2 f hf_disj hf_ws (ε / (2 * Rx)) (by positivity)] with n hn
      rw [Real.dist_eq, sub_zero, abs_abs]
      have hx_ball : Rx⁻¹ • x n ∈ Metric.closedBall (0 : X) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hRx), inv_mul_le_iff₀ hRx, mul_one]
        exact (hCx _ (mem_range_self n)).trans (le_max_left Cx 1)
      have hbound := hn (T (Rx⁻¹ • x n)) ⟨Rx⁻¹ • x n, hx_ball, rfl⟩
      have heq : OrderedDual.ofOrderedDual (f n) (T (x n)) =
          Rx * OrderedDual.ofOrderedDual (f n) (T (Rx⁻¹ • x n)) := by
        rw [map_smul, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hRx.ne', one_mul]
      rw [heq, abs_mul, abs_of_pos hRx]
      calc Rx * |OrderedDual.ofOrderedDual (f n) (T (Rx⁻¹ • x n))|
          ≤ Rx * (ε / (2 * Rx)) := mul_le_mul_of_nonneg_left hbound hRx.le
        _ = ε / 2 := by field_simp [hRx.ne']
        _ < ε := half_lt_self hε
    have heval_T (n : ℕ) :
        OrderedDual.ofOrderedDual (f n) (T (x n)) =
          g n (x n) * OrderedDual.ofOrderedDual (f n) (y n) := by
      have hs := (summable_c0_smul hM0 hS_bdd (R (x n))).hasSum
      have hmap := hs.map (OrderedDual.ofOrderedDual (f n))
        (OrderedDual.ofOrderedDual (f n)).continuous
      have hsum_eq : OrderedDual.ofOrderedDual (f n) (T (x n)) =
          ∑' k : ℕ, R (x n) k * OrderedDual.ofOrderedDual (f n) (y k) := by
        change OrderedDual.ofOrderedDual (f n) (S (R (x n))) = _
        rw [c0SeriesCLM_apply]
        simpa [smul_eq_mul] using hmap.tsum_eq.symm
      rw [hsum_eq, tsum_eq_single n fun k hkn ↦ by rw [hf_off n k hkn, mul_zero]]
      rw [c0EvalCLM_apply]
    have hmul_lim : Tendsto (fun n ↦ |g n (x n)| * d) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ mul_nonneg (abs_nonneg _) hd.le) (fun n ↦ ?_) hfn_Txn
      rw [heval_T n, abs_mul]
      exact mul_le_mul_of_nonneg_left ((hf_diag n).trans (le_abs_self _)) (abs_nonneg _)
    have hdiv_lim : Tendsto (fun n ↦ |g n (x n)|) atTop (𝓝 0) := by
      have h1 := hmul_lim.div_const d
      simpa [hd.ne'] using h1
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdiv_lim)

/-- **Corollary 3.16**: if every weakly compact operator `X →L[ℝ] C₀(ℕ, ℝ)` is almost limited,
then `X` has the Dunford–Pettis property. -/
theorem hasDunfordPettisProperty_of_weaklyCompact_c0_subset_almostLimited
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hW : ∀ T : X →L[ℝ] C₀(ℕ, ℝ), T.IsWeaklyCompact → T.IsAlmostLimitedOperator) :
    TauCeti.HasDunfordPettisProperty ℝ X := by
  have : HasOrderContinuousNorm C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.hasOrderContinuousNorm_nat
  rcases isKBSpace_or_hasDunfordPettisProperty_of_weaklyCompact_subset_almostLimited hW with
    hKB | hDPP
  · exact False.elim (ZeroAtInftyContinuousMap.not_isKBSpace_nat hKB)
  · exact hDPP

end Proposition3_15

end Papers.arxiv_2402_09123

end
