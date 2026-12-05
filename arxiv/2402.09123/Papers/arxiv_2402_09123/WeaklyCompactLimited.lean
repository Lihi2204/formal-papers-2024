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

public import PaperLib.Analysis.Normed.BanachLattice.Operators.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_2402_09123.ContinuousUnitInterval
public import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
public import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic

import PaperLib.Analysis.Normed.BanachLattice.Operators.AlmostLimited
import PaperLib.Analysis.Normed.BanachLattice.Operators.C0Embeddings
import PaperLib.Analysis.Normed.BanachLattice.Operators.Disjointness
import PaperLib.Analysis.Normed.BanachLattice.Operators.Duality
import PaperLib.Analysis.Normed.BanachLattice.Operators.GelfandPhillips
import PaperLib.Analysis.Normed.BanachLattice.Operators.OrderContinuousPart
import PaperLib.Analysis.Normed.BanachLattice.Operators.OrderWeaklyCompact
import PaperLib.Analysis.Normed.BanachLattice.Operators.SemiCompactness
import PaperLib.Analysis.Normed.BanachLattice.Operators.SolidSeminorm
import PaperLib.Analysis.Normed.BanachLattice.Basic
import PaperLib.Analysis.Normed.BanachLattice.OrderContinuity
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weakly Compact, Limited, and Semi-Compact Operators Between Banach Lattices

This module formalizes Section 2 (Part B: Theorem 2.11 through Proposition 2.17 and their
accompanying remarks and examples) of `Limited_aLimited_13feb2025_arX.tex`, proved under standard
Lean axioms.

## Main declarations

- Scoped coordinatewise Banach-lattice instances on `lp (fun _ : ι ↦ ℝ) p`:
  `instPartialOrderLpReal`, `instLatticeLpReal`, `instIsOrderedAddMonoidLpReal`,
  `instPosSMulMonoLpReal`, `instHasSolidNormLpReal`.
- Theorem 2.11:
  `isKBSpace_orderedDual_of_nonneg_limited_subset_mWeaklyCompact`,
  `isKBSpace_orderedDual_of_limited_subset_almostMWeaklyCompact`.
- Theorem 2.12 and remarks:
  `isMWeaklyCompactOperator_of_isLimitedOperator_of_hasGelfandPhillipsProperty`,
  `isAlmostMWeaklyCompactOperator_of_nonneg_of_isLimitedOperator`,
  `l1_to_real_limited_not_mwc`, `id_l2_weaklyCompact_not_limited`.
- Theorem 2.13:
  `isKBSpace_orderedDual_or_hasDunfordPettisProperty_of_weaklyCompact_subset_limited`.
- Proposition 2.14 and remarks:
  `isCompactOperator_comp_of_isSemiCompactOperator_of_isDunfordPettis`,
  `isCompactOperator_comp_of_regular_aDP`, `id_c_isSemiCompact_sq_not_compact`.
- Theorem 2.15:
  `isCompactOperator_comp_self_of_nonneg_of_isSemiCompactOperator`,
  `isCompactOperator_comp_self_of_isSemiCompactOperator_of_isWeaklyCompact`.
- Proposition 2.16:
  `isLimitedlyLWeaklyCompactOperator_of_isAlmostLWeaklyCompactOperator`.
- Proposition 2.17 and remark on b-weakly compact operators:
  `isOrderWeaklyCompactOperator_of_isLimitedlyMWeaklyCompactOperator_of_hasSchurProperty`,
  `IsBiBoundedSet`, `IsBWeaklyCompactOperator`,
  `isBWeaklyCompactOperator_of_isLimitedlyMWeaklyCompactOperator_of_hasSchurProperty`,
  `IsBWeaklyCompactOperator.isOrderWeaklyCompactOperator`.

## Source correspondence

- `Limited_aLimited_13feb2025_arX.tex`, Section 2 (lines 654–904): Theorem 2.11,
  Theorem 2.12, remarks on `ℓ¹ → ℝ` and `Id_{ℓ²}`, Theorem 2.13, Proposition 2.14, remarks on
  regular `aDP` operators and `Id_c`, Theorem 2.15, Proposition 2.16, Proposition 2.17, and the
  bi-bounded / b-weakly compact remark.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_09123

open BanachLattice Bornology Filter Metric Set Topology
open PaperLib PaperLib.BanachLattice
open scoped ENNReal Pointwise

/-! ### Scoped Coordinatewise Banach-Lattice Instances on `lp (fun _ : ι ↦ ℝ) p` -/

section LpLatticeInstances

/-- Coordinatewise partial order on `lp (fun _ : ι ↦ ℝ) p`. -/
scoped instance instPartialOrderLpReal {ι : Type*} {p : ℝ≥0∞} :
    PartialOrder (lp (fun _ : ι ↦ ℝ) p) :=
  PartialOrder.lift (fun f : lp (fun _ : ι ↦ ℝ) p ↦ (f : ι → ℝ)) Subtype.coe_injective

/-- Coordinatewise lattice structure on `lp (fun _ : ι ↦ ℝ) p`. -/
scoped instance instLatticeLpReal {ι : Type*} {p : ℝ≥0∞} :
    Lattice (lp (fun _ : ι ↦ ℝ) p) where
  sup f g := ⟨fun i ↦ f i ⊔ g i, Memℓp.mono ((lp.memℓp f).norm.add (lp.memℓp g).norm) fun i ↦ by
    rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total (f i) (g i) with h | h
    · rw [sup_eq_right.mpr h]; exact le_add_of_nonneg_left (abs_nonneg _)
    · rw [sup_eq_left.mpr h]; exact le_add_of_nonneg_right (abs_nonneg _)⟩
  inf f g := ⟨fun i ↦ f i ⊓ g i, Memℓp.mono ((lp.memℓp f).norm.add (lp.memℓp g).norm) fun i ↦ by
    rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total (f i) (g i) with h | h
    · rw [inf_eq_left.mpr h]; exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [inf_eq_right.mpr h]; exact le_add_of_nonneg_left (abs_nonneg _)⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h1 h2 i := sup_le (h1 i) (h2 i)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h1 h2 i := le_inf (h1 i) (h2 i)

/-- Coordinatewise join on `lp (fun _ : ι ↦ ℝ) p`. -/
@[scoped simp]
theorem lp_sup_apply {ι : Type*} {p : ℝ≥0∞} (f g : lp (fun _ : ι ↦ ℝ) p) (i : ι) :
    (f ⊔ g) i = f i ⊔ g i := rfl

/-- Coordinatewise meet on `lp (fun _ : ι ↦ ℝ) p`. -/
@[scoped simp]
theorem lp_inf_apply {ι : Type*} {p : ℝ≥0∞} (f g : lp (fun _ : ι ↦ ℝ) p) (i : ι) :
    (f ⊓ g) i = f i ⊓ g i := rfl

/-- Coordinatewise ordered additive monoid structure on `lp (fun _ : ι ↦ ℝ) p`. -/
scoped instance instIsOrderedAddMonoidLpReal {ι : Type*} {p : ℝ≥0∞} :
    IsOrderedAddMonoid (lp (fun _ : ι ↦ ℝ) p) where
  add_le_add_left _ _ h c i := add_le_add_left (h i) (c i)

/-- Coordinatewise nonnegative scalar monotonicity on `lp (fun _ : ι ↦ ℝ) p`. -/
scoped instance instPosSMulMonoLpReal {ι : Type*} {p : ℝ≥0∞} :
    PosSMulMono ℝ (lp (fun _ : ι ↦ ℝ) p) where
  smul_le_smul_of_nonneg_left _ hc _ _ h i := mul_le_mul_of_nonneg_left (h i) hc

/-- Coordinatewise modulus on `lp (fun _ : ι ↦ ℝ) p`. -/
@[scoped simp]
theorem lp_abs_apply {ι : Type*} {p : ℝ≥0∞} (f : lp (fun _ : ι ↦ ℝ) p) (i : ι) :
    |f| i = |f i| := by
  have heq : |f| = f ⊔ -f := rfl
  rw [heq, lp_sup_apply, lp.coeFn_neg, Pi.neg_apply]
  rfl

/-- Solid norm instance on `lp (fun _ : ι ↦ ℝ) p` (`1 ≤ p`). -/
scoped instance instHasSolidNormLpReal {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    HasSolidNorm (lp (fun _ : ι ↦ ℝ) p) where
  solid x y h := lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun i ↦ by
    have hi : |x| i ≤ |y| i := h i
    rw [lp_abs_apply, lp_abs_apply] at hi
    simpa [Real.norm_eq_abs] using hi

end LpLatticeInstances

/-! ### 1. Theorem 2.11: Dual KB Characterization via Limited Operators -/

section Theorem2_11

private lemma isKBSpace_orderedDual_of_subsingleton {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [Subsingleton E] : IsKBSpace (OrderedDual E) :=
  isKBSpace_of_forall_monotone_norm_bdd fun φ _ _ _ ↦ ⟨0, tendsto_const_nhds.congr fun n ↦ by
    symm; ext x; simp [Subsingleton.elim x 0]⟩

/-- If every positive limited operator `E →L[ℝ] F` is M-weakly compact (for all Banach lattices
`F` in the universe of `E`), then `OrderedDual E` is a KB-space. -/
theorem isKBSpace_orderedDual_of_nonneg_limited_subset_mWeaklyCompact.{u} {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    (hlim : ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
      [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
      (T : E →L[ℝ] F), (∀ x : E, 0 ≤ x → 0 ≤ T x) → T.IsLimitedOperator →
        T.IsMWeaklyCompactOperator) :
    IsKBSpace (OrderedDual E) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · exact isKBSpace_orderedDual_of_subsingleton
  · by_contra hnotKB
    have hnotOC : ¬ HasOrderContinuousNorm (OrderedDual E) := fun hOC ↦
      hnotKB (hasOrderContinuousNorm_orderedDual_iff_isKBSpace.mp hOC)
    have hnotTop : orderContinuousPart (OrderedDual E) ≠ ⊤ := fun htop ↦
      hnotOC (orderContinuousPart_eq_top_iff.mp htop)
    obtain ⟨f₀, hf₀⟩ : ∃ f₀ : OrderedDual E, f₀ ∉ orderContinuousPart (OrderedDual E) := by
      by_contra hall; push Not at hall
      exact hnotTop (Submodule.eq_top_iff'.mpr hall)
    let f : OrderedDual E := |f₀|
    have hf0 : 0 ≤ f := abs_nonneg f₀
    have hf_not : f ∉ orderContinuousPart (OrderedDual E) := fun hmem ↦
      hf₀ (abs_mem_orderContinuousPart_iff.mp hmem)
    rw [mem_orderContinuousPart_iff_disjoint_tendsto_zero] at hf_not
    push Not at hf_not
    obtain ⟨d, hd_Icc, hd_disj, hd_nlim⟩ := hf_not
    obtain ⟨z, hz⟩ := exists_ne (0 : E)
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let y : E := ‖z‖⁻¹ • |z|
    have hy0 : 0 ≤ y := smul_nonneg (inv_nonneg.mpr hz_pos.le) (abs_nonneg z)
    have hy_norm : ‖y‖ = 1 := by
      dsimp [y]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos), norm_abs_eq_norm,
        inv_mul_cancel₀ hz_pos.ne']
    obtain ⟨g₀, hg₀_norm, hg₀_eval⟩ := exists_dual_vector ℝ y (by rw [hy_norm]; exact one_ne_zero)
    let g : OrderedDual E := OrderedDual.toOrderedDual g₀
    have hg_norm : ‖g‖ = 1 := (OrderedDual.norm_toOrderedDual g₀).trans hg₀_norm
    have hg_eval : OrderedDual.ofOrderedDual g y = 1 := by
      change g₀ y = 1; rw [hg₀_eval, hy_norm, RCLike.ofReal_real_eq_id, id_eq]
    let T : E →L[ℝ] E := (OrderedDual.ofOrderedDual f).smulRight y
    have hT_pos : ∀ x : E, 0 ≤ x → 0 ≤ T x := fun x hx ↦
      smul_nonneg (OrderedDual.nonneg_iff.mp hf0 x hx) hy0
    have hT_lim : T.IsLimitedOperator := by
      rw [ContinuousLinearMap.isLimitedOperator_iff]
      have hK : IsCompact ((fun t : ℝ ↦ t • y) '' Metric.closedBall (0 : ℝ) ‖f‖) :=
        (isCompact_closedBall (0 : ℝ) ‖f‖).image (continuous_id.smul continuous_const)
      refine hK.isLimitedSet.subset ?_
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨OrderedDual.ofOrderedDual f x, mem_closedBall_zero_iff.mpr ?_, rfl⟩
      calc ‖OrderedDual.ofOrderedDual f x‖
          ≤ ‖OrderedDual.ofOrderedDual f‖ * ‖x‖ := (OrderedDual.ofOrderedDual f).le_opNorm x
        _ = ‖f‖ * ‖x‖ := by rw [OrderedDual.norm_ofOrderedDual]
        _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (norm_nonneg _)
        _ = ‖f‖ := mul_one _
    have hT_mwc : T.IsMWeaklyCompactOperator := hlim E T hT_pos hT_lim
    have hT_dual_lwc : (OrderedDual.dualMap T).IsLWeaklyCompactOperator :=
      ContinuousLinearMap.isMWeaklyCompactOperator_iff_isLWeaklyCompactOperator_dualMap.mp hT_mwc
    have hTg_eq : OrderedDual.dualMap T g = f := by
      ext x
      change OrderedDual.ofOrderedDual g (OrderedDual.ofOrderedDual f x • y) =
        OrderedDual.ofOrderedDual f x
      rw [map_smul, smul_eq_mul, hg_eval, mul_one]
    have hd_sol : ∀ n, d n ∈ solidHull ((OrderedDual.dualMap T : OrderedDual E → OrderedDual E) ''
        Metric.closedBall 0 1) := fun n ↦ by
      refine ⟨f, ⟨g, mem_closedBall_zero_iff.mpr hg_norm.le, hTg_eq⟩, ?_⟩
      rw [abs_of_nonneg (hd_Icc n).1, abs_of_nonneg hf0]
      exact (hd_Icc n).2.trans (by rw [abs_of_nonneg hf0])
    exact hd_nlim (hT_dual_lwc.2 d hd_sol hd_disj)

/-- If every limited operator `E →L[ℝ] F` (for all Banach lattices `F : Type`) is almost
M-weakly compact, then `OrderedDual E` is a KB-space. -/
theorem isKBSpace_orderedDual_of_limited_subset_almostMWeaklyCompact.{u} {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    (hlim : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
      [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
      (T : E →L[ℝ] F), T.IsLimitedOperator → T.IsAlmostMWeaklyCompactOperator) :
    IsKBSpace (OrderedDual E) :=
  BanachLattice.isKBSpace_orderedDual_of_compact_subset_almostMWeaklyCompact (Y := ℝ) fun T hT ↦
    hlim ℝ T (hT.totallyBounded_image_closedBall 1).isLimitedSet

end Theorem2_11

/-! ### 2. Theorem 2.12 and Remarks L722, L726 -/

section Theorem2_12

/-- If `OrderedDual E` is a KB-space and `F` has the Gelfand–Phillips property, then every
limited operator `T : E →L[ℝ] F` is M-weakly compact. -/
theorem isMWeaklyCompactOperator_of_isLimitedOperator_of_hasGelfandPhillipsProperty
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E] [IsKBSpace (OrderedDual E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [HasGelfandPhillipsProperty F]
    {T : E →L[ℝ] F} (hT : T.IsLimitedOperator) : T.IsMWeaklyCompactOperator := by
  intro x hx_disj hx_bdd
  have hx_wk : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) :=
    isKBSpace_orderedDual_iff_forall_isDisjointSeq_tendsto_toWeakSpace.mp inferInstance
      x hx_bdd hx_disj
  have hTx_wk : Tendsto (fun n ↦ toWeakSpace ℝ F (T (x n))) atTop (𝓝 (toWeakSpace ℝ F 0)) := by
    have h0E : (0 : WeakSpace ℝ E) = toWeakSpace ℝ E 0 := rfl
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro g
    have hg := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (h0E ▸ hx_wk)) (g.comp T)
    simpa using hg
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  let R : ℝ := max C 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hTx_lim : IsLimitedSet (range fun n ↦ T (x n)) := by
    have himg : IsLimitedSet
        ((R • ContinuousLinearMap.id ℝ F : F →L[ℝ] F) '' (T '' Metric.closedBall 0 1)) :=
      IsLimitedSet.image hT (R • ContinuousLinearMap.id ℝ F)
    refine himg.subset ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨T (R⁻¹ • x n), ⟨R⁻¹ • x n, ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
        inv_mul_le_iff₀ hR, mul_one]
      exact (hC (x n) (mem_range_self n)).trans (le_max_left C 1)
    · simp [smul_smul, inv_mul_cancel₀ hR.ne']
  have hK : IsCompact (closure (range fun n ↦ T (x n))) := hTx_lim.isCompact_closure
  have hTx_norm : Tendsto (fun n ↦ T (x n)) atTop (𝓝 0) :=
    TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact hK
      (Eventually.of_forall fun n ↦ subset_closure (mem_range_self n)) hTx_wk
  exact tendsto_zero_iff_norm_tendsto_zero.mp hTx_norm

/-- If `OrderedDual E` is a KB-space, then every positive limited operator `T : E →L[ℝ] F`
between normed Riesz spaces is almost M-weakly compact. -/
theorem isAlmostMWeaklyCompactOperator_of_nonneg_of_isLimitedOperator
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [IsKBSpace (OrderedDual E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F]
    {T : E →L[ℝ] F} (hT_pos : ∀ x : E, 0 ≤ x → 0 ≤ T x) (hT : T.IsLimitedOperator) :
    T.IsAlmostMWeaklyCompactOperator :=
  hT.isAlmostLimitedOperator.isAlmostMWeaklyCompactOperator_of_nonneg (fun _ hx ↦ hT_pos _ hx)

/-- The KB-space assumption on `OrderedDual E` is essential for limited operators into a
Gelfand–Phillips codomain to be M-weakly compact: for the summation functional
`S : ℓ¹(ℕ, ℝ) →L[ℝ] ℝ`, the codomain `ℝ` has the Gelfand–Phillips property and `S` is positive,
compact, and limited, yet `S` is not M-weakly compact and `OrderedDual ℓ¹(ℕ, ℝ)` is not a
KB-space. -/
theorem l1_to_real_limited_not_mwc :
    let S : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] ℝ := lp.tsumCLM (α := ℕ) (𝕜 := ℝ) (E := ℝ)
    HasGelfandPhillipsProperty ℝ ∧ (∀ x : lp (fun _ : ℕ ↦ ℝ) 1, 0 ≤ x → 0 ≤ S x) ∧
      IsCompactOperator S ∧ S.IsLimitedOperator ∧ ¬ S.IsMWeaklyCompactOperator ∧
      ¬ IsKBSpace (OrderedDual (lp (fun _ : ℕ ↦ ℝ) 1)) := by
  intro S
  have hGPP : HasGelfandPhillipsProperty ℝ := ⟨fun _ hA ↦ by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hA.isBounded
    exact (isCompact_closedBall (0 : ℝ) (max C 0)).of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx ↦ mem_closedBall_zero_iff.mpr
        ((hC x hx).trans (le_max_left C 0))) isClosed_closedBall)⟩
  have hS_pos : ∀ x : lp (fun _ : ℕ ↦ ℝ) 1, 0 ≤ x → 0 ≤ S x := fun x hx ↦ by
    change 0 ≤ ∑' i : ℕ, x i
    exact tsum_nonneg fun i ↦ hx i
  have hS_cpt : IsCompactOperator S :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall (S : lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] ℝ)
      zero_lt_one).mpr <|
      (isCompact_closedBall (0 : ℝ) ‖S‖).of_isClosed_subset isClosed_closure
        (closure_minimal (by
          rintro _ ⟨x, hx, rfl⟩
          exact mem_closedBall_zero_iff.mpr <|
            (S.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _)
              (mem_closedBall_zero_iff.mp hx))) isClosed_closedBall)
  have hS_lim : S.IsLimitedOperator := (hS_cpt.totallyBounded_image_closedBall 1).isLimitedSet
  have hS_not_mwc : ¬ S.IsMWeaklyCompactOperator := by
    intro hmwc
    let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 := fun n ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ)
    have he_disj : IsDisjointSeq e := fun m n hmn ↦ Subtype.ext <| funext fun k ↦ by
      rw [lp_inf_apply, lp_abs_apply, lp_abs_apply]
      by_cases hkm : k = m
      · subst hkm
        simp [e, lp.single_apply, hmn.symm]
      · simp [e, lp.single_apply, hkm]
    have he_bdd : Bornology.IsBounded (range e) := isBounded_iff_forall_norm_le.mpr ⟨1, by
      rintro _ ⟨n, rfl⟩
      rw [lp.norm_single one_pos, norm_one]⟩
    have hlim0 : Tendsto (fun n ↦ ‖S (e n)‖) atTop (𝓝 0) := hmwc he_disj he_bdd
    have hconst : ∀ n : ℕ, ‖S (e n)‖ = 1 := fun n ↦ by
      have hSe : S (e n) = 1 := by
        change ∑' k : ℕ, lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ) k = 1
        rw [tsum_eq_single n fun k hk ↦ by simp [lp.single_apply, hk]]
        simp [lp.single_apply]
      rw [hSe, norm_one]
    linarith [ge_of_tendsto' hlim0 fun n ↦ (hconst n).ge]
  have hnotKB : ¬ IsKBSpace (OrderedDual (lp (fun _ : ℕ ↦ ℝ) 1)) := fun hKB ↦
    hS_not_mwc (isMWeaklyCompactOperator_of_isLimitedOperator_of_hasGelfandPhillipsProperty hS_lim)
  exact ⟨hGPP, hS_pos, hS_cpt, hS_lim, hS_not_mwc, hnotKB⟩

/-- A weakly compact operator need not be limited: the identity on `ℓ²(ℕ, ℝ)` is weakly compact
(as `ℓ²` is reflexive) yet not limited (since coordinate functionals `(e_n*)` are weak*-null
while `e_n*(e_n) = 1`). -/
theorem id_l2_weaklyCompact_not_limited :
    let id2 := ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
    id2.IsWeaklyCompact ∧ ¬ id2.IsLimitedOperator := by
  intro id2
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hwk : id2.IsWeaklyCompact :=
    ContinuousLinearMap.isWeaklyCompact_id_iff.mpr
      (lp.surjective_inclusionInDoubleDual (by norm_num) (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
  have hnot_lim : ¬ id2.IsLimitedOperator := by
    intro hlim
    let f : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      fun n ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n
    have hf_ws : ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, Tendsto (fun n ↦ f n x) atTop (𝓝 0) := fun x ↦ by
      have hsumm : Summable (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ)) := by
        simpa using (lp.memℓp x).summable (by norm_num)
      have hsq : Tendsto (fun n : ℕ ↦ (x n) ^ 2) atTop (𝓝 0) := by
        simpa [Real.norm_eq_abs, sq_abs] using hsumm.tendsto_atTop_zero
      have habs : Tendsto (fun n ↦ |x n|) atTop (𝓝 0) := by
        have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
        rw [Real.sqrt_zero] at hsqrt
        exact hsqrt.congr fun n ↦ Real.sqrt_sq_eq_abs (x n)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr <| by
        simpa [f, lp.evalCLM_apply, Real.norm_eq_abs] using habs
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.2 f hf_ws (1 / 2) (by norm_num))
    let eN : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single (E := fun _ : ℕ ↦ ℝ) 2 N (1 : ℝ)
    have heN_mem : eN ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 :=
      mem_closedBall_zero_iff.mpr (by
        rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one])
    have hle := hN N le_rfl (id2 eN) ⟨eN, heN_mem, rfl⟩
    have heval : f N (id2 eN) = 1 := by
      simp [f, id2, eN, lp.evalCLM_apply, lp.single_apply]
    rw [heval, abs_one] at hle
    linarith
  exact ⟨hwk, hnot_lim⟩

end Theorem2_12

/-! ### 3. Theorem 2.13: Weakly Compact ⊆ Limited Dichotomy -/

section Theorem2_13

private lemma sum_carrierProj_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] {u : ℕ → E} (hu0 : ∀ k, 0 ≤ u k)
    (hu_disj : IsDisjointSeq u) {θ : OrderedDual E} (hθ0 : 0 ≤ θ) (s : Finset ℕ) :
    (∑ k ∈ s, OrderedDual.carrierProj (u k) θ) ≤ θ := by
  classical
  let g : ℕ → OrderedDual E := fun k ↦ OrderedDual.carrierProj (u k) θ
  have hg0 (k : ℕ) : 0 ≤ g k := OrderedDual.carrierProj_nonneg _ _
  have hg_disj : ∀ a b : ℕ, a ≠ b → g a ⊓ g b = 0 := fun a b hab ↦ by
    have huab : u a ⊓ u b = 0 := by
      have hd := hu_disj hab
      change |u a| ⊓ |u b| = 0 at hd
      rwa [abs_of_nonneg (hu0 a), abs_of_nonneg (hu0 b)] at hd
    exact OrderedDual.carrierProj_inf_carrierProj_of_inf_eq_zero (hu0 a) (hu0 b) huab θ θ
  induction s using Finset.induction_on with
  | empty => simpa using hθ0
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    have hdisj_sum : g a ⊓ ∑ k ∈ t, g k = 0 :=
      inf_finset_sum_eq_zero_of_disj t (hg0 a) (fun k _ ↦ hg0 k) fun k hk ↦
        hg_disj a k (fun h ↦ hat (h ▸ hk))
    rw [← inf_add_sup (g a) (∑ k ∈ t, g k), hdisj_sum, zero_add]
    exact sup_le (OrderedDual.carrierProj_le_self (u a) hθ0) ih

/-- If every weakly compact operator `E →L[ℝ] Y` between a Banach lattice `E` and a Banach space
`Y` is limited, then either `OrderedDual E` is a KB-space or `Y` has the Dunford–Pettis
property. -/
theorem isKBSpace_orderedDual_or_hasDunfordPettisProperty_of_weaklyCompact_subset_limited
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (hW : ∀ T : E →L[ℝ] Y, T.IsWeaklyCompact → T.IsLimitedOperator) :
    IsKBSpace (OrderedDual E) ∨ TauCeti.HasDunfordPettisProperty ℝ Y := by
  by_contra hneither; push Not at hneither
  obtain ⟨hnotKB, hnotDPP⟩ := hneither
  have hnot_all : ¬ ∀ x : ℕ → E, Bornology.IsBounded (range x) → IsDisjointSeq x →
      Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) := fun hall ↦
    hnotKB (isKBSpace_orderedDual_iff_forall_isDisjointSeq_tendsto_toWeakSpace.mpr hall)
  push Not at hnot_all
  obtain ⟨z, hz_bdd, hz_disj, hz_nwk⟩ := hnot_all
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.mp hz_bdd
  let R : ℝ := max C₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hz_pos_nwk_or : ¬ Tendsto (fun n ↦ toWeakSpace ℝ E (R⁻¹ • (z n)⁺)) atTop (𝓝 0) ∨
      ¬ Tendsto (fun n ↦ toWeakSpace ℝ E (R⁻¹ • (z n)⁻)) atTop (𝓝 0) := by
    by_contra hboth; push Not at hboth
    apply hz_nwk
    have hsub : (fun n ↦ toWeakSpace ℝ E (z n)) =
        fun n ↦ R • (toWeakSpace ℝ E (R⁻¹ • (z n)⁺) - toWeakSpace ℝ E (R⁻¹ • (z n)⁻)) := by
      ext n
      rw [← map_sub, ← map_smul, smul_sub]
      simp only [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, posPart_sub_negPart]
    rw [hsub]
    simpa [smul_zero, sub_self] using (hboth.1.sub hboth.2).const_smul R
  have hex_w : ∃ w : ℕ → E, (∀ n, 0 ≤ w n) ∧ (∀ n, ‖w n‖ ≤ 1) ∧ IsDisjointSeq w ∧
      ¬ Tendsto (fun n ↦ toWeakSpace ℝ E (w n)) atTop (𝓝 0) := by
    have hnorm_scaled : ∀ (s : ℕ → E), (∀ n, |s n| ≤ |z n|) →
        ∀ n, ‖R⁻¹ • s n‖ ≤ 1 := fun s hs n ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_le_iff₀ hR, mul_one]
      exact (HasSolidNorm.solid (hs n)).trans ((hC₀ (z n) (mem_range_self n)).trans
        (le_max_left C₀ 1))
    have hdisj_scaled : ∀ (s : ℕ → E), (∀ n, |s n| ≤ |z n|) →
        IsDisjointSeq (fun n ↦ R⁻¹ • s n) := fun s hs m n hmn ↦ by
      change |R⁻¹ • s m| ⊓ |R⁻¹ • s n| = 0
      rw [abs_smul_real, abs_smul_real, abs_of_pos (inv_pos.mpr hR)]
      have hsub : |s m| ⊓ |s n| = 0 := (hz_disj.mono_abs hs) hmn
      have hmap := ((OrderIso.smulRight (β := E) (inv_pos.mpr hR)).map_inf |s m| |s n|).symm
      simpa only [OrderIso.smulRight_apply, hsub, smul_zero] using hmap
    rcases hz_pos_nwk_or with hpos_nwk | hneg_nwk
    · refine ⟨fun n ↦ R⁻¹ • (z n)⁺, fun n ↦ smul_nonneg (inv_nonneg.mpr hR.le)
        (posPart_nonneg _), hnorm_scaled (fun n ↦ (z n)⁺) fun n ↦ ?_,
        hdisj_scaled (fun n ↦ (z n)⁺) fun n ↦ ?_, hpos_nwk⟩
      all_goals rw [abs_of_nonneg (posPart_nonneg _)]; exact (le_add_of_nonneg_right
        (negPart_nonneg (z n))).trans_eq (posPart_add_negPart (z n))
    · refine ⟨fun n ↦ R⁻¹ • (z n)⁻, fun n ↦ smul_nonneg (inv_nonneg.mpr hR.le)
        (negPart_nonneg _), hnorm_scaled (fun n ↦ (z n)⁻) fun n ↦ ?_,
        hdisj_scaled (fun n ↦ (z n)⁻) fun n ↦ ?_, hneg_nwk⟩
      all_goals rw [abs_of_nonneg (negPart_nonneg _)]; exact (le_add_of_nonneg_left
        (posPart_nonneg (z n))).trans_eq (posPart_add_negPart (z n))
  obtain ⟨w, hw0, hw_norm, hw_disj, hw_nwk⟩ := hex_w
  obtain ⟨φ, hφ_nlim⟩ : ∃ φ : StrongDual ℝ E, ¬ Tendsto (fun n ↦ φ (w n)) atTop (𝓝 0) := by
    by_contra hall; push Not at hall
    apply hw_nwk
    have h0 : (0 : WeakSpace ℝ E) = toWeakSpace ℝ E 0 := rfl
    rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro φ; rw [map_zero]; exact hall φ
  let θ : OrderedDual E := |OrderedDual.toOrderedDual φ|
  have hθ0 : 0 ≤ θ := abs_nonneg _
  have hθ_nlim : ¬ Tendsto (fun n ↦ OrderedDual.ofOrderedDual θ (w n)) atTop (𝓝 0) := by
    intro hlim; apply hφ_nlim
    refine squeeze_zero_norm (fun n ↦ ?_) hlim
    rw [Real.norm_eq_abs]
    have h1 := OrderedDual.le_iff.mp (le_abs_self (OrderedDual.toOrderedDual φ)) (w n) (hw0 n)
    have h2 := OrderedDual.le_iff.mp (neg_le_abs (OrderedDual.toOrderedDual φ)) (w n) (hw0 n)
    rw [OrderedDual.ofOrderedDual_toOrderedDual] at h1
    rw [map_neg, neg_apply, OrderedDual.ofOrderedDual_toOrderedDual] at h2
    exact abs_le.mpr ⟨neg_le.mp h2, h1⟩
  rw [Metric.tendsto_nhds] at hθ_nlim; push Not at hθ_nlim
  obtain ⟨ε₀, hε₀, hfreq⟩ := hθ_nlim
  let ε : ℝ := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  have hfreq' : ∃ᶠ n in atTop, ε < OrderedDual.ofOrderedDual θ (w n) :=
    hfreq.mono fun n hn ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (OrderedDual.nonneg_iff.mp hθ0 (w n) (hw0 n))] at hn
      exact (half_lt_self hε₀).trans_le hn
  obtain ⟨sub, hsub_mono, hsub_gt⟩ := extraction_of_frequently_atTop hfreq'
  let u : ℕ → E := fun k ↦ w (sub k)
  have hu0 (k : ℕ) : 0 ≤ u k := hw0 (sub k)
  have hu_norm (k : ℕ) : ‖u k‖ ≤ 1 := hw_norm (sub k)
  have hu_disj : IsDisjointSeq u := hw_disj.subseq hsub_mono.injective
  have hu_gt (k : ℕ) : ε < OrderedDual.ofOrderedDual θ (u k) := hsub_gt k
  let θ_k : ℕ → OrderedDual E := fun k ↦ OrderedDual.carrierProj (u k) θ
  have hP_summ (x : E) : Summable (fun k : ℕ ↦ ‖OrderedDual.ofOrderedDual (θ_k k) x /
      OrderedDual.ofOrderedDual θ (u k)‖) ∧
      ∑' k : ℕ, ‖OrderedDual.ofOrderedDual (θ_k k) x / OrderedDual.ofOrderedDual θ (u k)‖ ≤
        (‖θ‖ / ε) * ‖x‖ := by
    have hfin : ∀ s : Finset ℕ,
        ∑ k ∈ s, ‖OrderedDual.ofOrderedDual (θ_k k) x / OrderedDual.ofOrderedDual θ (u k)‖ ≤
          (‖θ‖ / ε) * ‖x‖ := fun s ↦ by
      have hterm : ∀ k : ℕ, ‖OrderedDual.ofOrderedDual (θ_k k) x /
          OrderedDual.ofOrderedDual θ (u k)‖ ≤
            OrderedDual.ofOrderedDual (θ_k k) |x| / ε := fun k ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (hε.trans (hu_gt k))]
        refine div_le_div₀ (OrderedDual.nonneg_iff.mp (OrderedDual.carrierProj_nonneg _ _) _
          (abs_nonneg x)) ?_ hε (hu_gt k).le
        have hpos := OrderedDual.nonneg_iff.mp (OrderedDual.carrierProj_nonneg (u k) θ)
        have hm : Monotone (OrderedDual.ofOrderedDual (θ_k k)) := fun a b hab ↦ by
          have h := hpos (b - a) (sub_nonneg.mpr hab); rwa [map_sub, sub_nonneg] at h
        refine abs_le.mpr ⟨neg_le.mp ?_, hm (le_abs_self x)⟩
        rw [← map_neg]
        exact hm (neg_le_abs x)
      calc ∑ k ∈ s, ‖OrderedDual.ofOrderedDual (θ_k k) x / OrderedDual.ofOrderedDual θ (u k)‖
          ≤ ∑ k ∈ s, OrderedDual.ofOrderedDual (θ_k k) |x| / ε :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (∑ k ∈ s, OrderedDual.ofOrderedDual (θ_k k) |x|) / ε := (Finset.sum_div ..).symm
        _ = OrderedDual.ofOrderedDual (∑ k ∈ s, θ_k k) |x| / ε := by
            simp only [map_sum, FunLike.coe_sum, Finset.sum_apply]
        _ ≤ OrderedDual.ofOrderedDual θ |x| / ε := by
            gcongr
            exact sum_carrierProj_le hu0 hu_disj hθ0 s |x| (abs_nonneg x)
        _ ≤ (‖θ‖ * ‖x‖) / ε := by
            gcongr
            calc OrderedDual.ofOrderedDual θ |x|
                ≤ ‖OrderedDual.ofOrderedDual θ |x|‖ := Real.le_norm_self _
              _ ≤ ‖OrderedDual.ofOrderedDual θ‖ * ‖|x|‖ := (OrderedDual.ofOrderedDual θ).le_opNorm _
              _ = ‖θ‖ * ‖x‖ := by
                  rw [OrderedDual.norm_ofOrderedDual, norm_abs_eq_norm x]
        _ = (‖θ‖ / ε) * ‖x‖ := by ring
    have hs : Summable (fun k : ℕ ↦ ‖OrderedDual.ofOrderedDual (θ_k k) x /
        OrderedDual.ofOrderedDual θ (u k)‖) :=
      summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin
    exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩
  let P_fun : E → lp (fun _ : ℕ ↦ ℝ) 1 := fun x ↦
    ⟨fun k ↦ OrderedDual.ofOrderedDual (θ_k k) x / OrderedDual.ofOrderedDual θ (u k),
      (memℓp_gen_iff one_pos).mpr (by simpa using (hP_summ x).1)⟩
  let P : E →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
    LinearMap.mkContinuous
      { toFun := P_fun
        map_add' := fun x₁ x₂ ↦ Subtype.ext <| funext fun k ↦ by
          change OrderedDual.ofOrderedDual (θ_k k) (x₁ + x₂) / OrderedDual.ofOrderedDual θ (u k) =
            OrderedDual.ofOrderedDual (θ_k k) x₁ / OrderedDual.ofOrderedDual θ (u k) +
              OrderedDual.ofOrderedDual (θ_k k) x₂ / OrderedDual.ofOrderedDual θ (u k)
          rw [map_add, add_div]
        map_smul' := fun r x ↦ Subtype.ext <| funext fun k ↦ by
          change OrderedDual.ofOrderedDual (θ_k k) (r • x) / OrderedDual.ofOrderedDual θ (u k) =
            r * (OrderedDual.ofOrderedDual (θ_k k) x / OrderedDual.ofOrderedDual θ (u k))
          rw [map_smul, smul_eq_mul, mul_div_assoc] }
      (‖θ‖ / ε) fun x ↦ by
        refine lp.norm_le_of_tsum_le one_pos (mul_nonneg (div_nonneg (norm_nonneg _) hε.le)
          (norm_nonneg _)) ?_
        simpa [P_fun] using (hP_summ x).2
  have hPu (m : ℕ) : P (u m) = lp.single (E := fun _ : ℕ ↦ ℝ) 1 m (1 : ℝ) := by
    refine Subtype.ext <| funext fun k ↦ ?_
    change OrderedDual.ofOrderedDual (θ_k k) (u m) / OrderedDual.ofOrderedDual θ (u k) =
      lp.single (E := fun _ : ℕ ↦ ℝ) 1 m (1 : ℝ) k
    rw [lp.single_apply]
    by_cases hkm : k = m
    · subst hkm
      rw [Pi.single_eq_same]
      have heq := OrderedDual.carrierProj_apply_of_mem_Icc (hu0 k) hθ0 (hu0 k) le_rfl
      change OrderedDual.ofOrderedDual (OrderedDual.carrierProj (u k) θ) (u k) =
        OrderedDual.ofOrderedDual θ (u k) at heq
      rw [heq, div_self (hε.trans (hu_gt k)).ne']
    · rw [Pi.single_eq_of_ne hkm]
      have hum_disj : |u m| ⊓ u k = 0 := by
        have hd := hu_disj (Ne.symm hkm)
        change |u m| ⊓ |u k| = 0 at hd
        rwa [abs_of_nonneg (hu0 k)] at hd
      have hz := OrderedDual.carrierProj_apply_eq_zero_of_inf_eq_zero (hu0 k) θ hum_disj
      change OrderedDual.ofOrderedDual (θ_k k) (u m) = 0 at hz
      rw [hz, zero_div]
  rw [TauCeti.hasDunfordPettisProperty_iff] at hnotDPP
  push Not at hnotDPP
  obtain ⟨y, f, hy_wk, hf_wk, hfy_nlim⟩ := hnotDPP
  obtain ⟨Cy, hCy⟩ := isBounded_iff_forall_norm_le.mp hy_wk.isBounded_range_of_toWeakSpace
  let C : ℝ := max Cy 0
  have hC0 : 0 ≤ C := le_max_right Cy 0
  have hy_bdd : ∀ k, ‖y k‖ ≤ C := fun k ↦ (hCy (y k) (mem_range_self k)).trans (le_max_left Cy 0)
  rw [Metric.tendsto_nhds] at hfy_nlim; push Not at hfy_nlim
  obtain ⟨δ₀, hδ₀, hfy_freq⟩ := hfy_nlim
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have hfy_freq' : ∃ᶠ n in atTop, δ < |f n (y n)| :=
    hfy_freq.mono fun n hn ↦ by
      rw [Real.dist_eq, sub_zero] at hn
      exact (half_lt_self hδ₀).trans_le hn
  obtain ⟨ψ, hψ_mono, hψ_gt⟩ := extraction_of_frequently_atTop hfy_freq'
  let y' : ℕ → Y := fun k ↦ y (ψ k)
  let f' : ℕ → StrongDual ℝ Y := fun k ↦ f (ψ k)
  have hy'_wk : Tendsto (fun k ↦ toWeakSpace ℝ Y (y' k)) atTop (𝓝 0) :=
    hy_wk.comp hψ_mono.tendsto_atTop
  have hy'_bdd : ∀ k, ‖y' k‖ ≤ C := fun k ↦ hy_bdd (ψ k)
  let S : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] Y := l1SeriesCLM y' hC0 hy'_bdd
  have hS_wk : S.IsWeaklyCompact := isWeaklyCompact_l1SeriesCLM hy'_wk hC0 hy'_bdd
  let T : E →L[ℝ] Y := S.comp P
  have hT_lim : T.IsLimitedOperator := hW T (hS_wk.comp_clm P)
  have hf'_ws : ∀ z : Y, Tendsto (fun k ↦ f' k z) atTop (𝓝 0) := fun z ↦ by
    have h0 : (0 : WeakSpace ℝ (StrongDual ℝ Y)) = toWeakSpace ℝ (StrongDual ℝ Y) 0 := rfl
    have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (h0 ▸ hf_wk))
      (NormedSpace.inclusionInDoubleDual ℝ Y z)
    simpa [f', Function.comp_def] using hev.comp hψ_mono.tendsto_atTop
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hT_lim.2 f' hf'_ws (δ / 2) (half_pos hδ))
  have hTy : T (u K) = y' K := by
    change S (P (u K)) = y' K
    rw [hPu K, l1SeriesCLM_single, one_smul]
  have hmem : y' K ∈ (T : E → Y) '' Metric.closedBall 0 1 :=
    ⟨u K, mem_closedBall_zero_iff.mpr (hu_norm K), hTy⟩
  linarith [hψ_gt K, hK K le_rfl (y' K) hmem]

end Theorem2_13

/-! ### 4. Proposition 2.14 and Remarks L813, L821 -/

section Proposition2_14

/-- If `F` has order-continuous norm, `T : X →L[ℝ] F` is semi-compact, and `S : F →L[ℝ] G` is
Dunford–Pettis, then `S.comp T` is a compact operator. -/
theorem isCompactOperator_comp_of_isSemiCompactOperator_of_isDunfordPettis
    {X F G : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] [HasOrderContinuousNorm F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : X →L[ℝ] F} (hT : T.IsSemiCompactOperator) {S : F →L[ℝ] G} (hS : S.IsDunfordPettis) :
    IsCompactOperator (S.comp T) := by
  have hLwc : IsLWeaklyCompactSet ((T : X → F) '' Metric.closedBall 0 1) :=
    isLWeaklyCompactSet_iff_isAlmostOrderBoundedSet.mpr hT
  have hK_wk : IsCompact (closure (toWeakSpace ℝ F '' ((T : X → F) '' Metric.closedBall 0 1))) :=
    hLwc.isCompact_closure_toWeakSpace
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall ((S.comp T : X →ₗ[ℝ] G))
    zero_lt_one).mpr (isCompact_iff_isSeqCompact.mpr fun w hw ↦ ?_)
  have hex : ∀ n : ℕ, ∃ x ∈ Metric.closedBall (0 : X) 1,
      dist (w n) ((S.comp T) x) < (1 : ℝ) / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨y, ⟨x, hx, rfl⟩, hxy⟩ := Metric.mem_closure_iff.mp (hw n) ((1 : ℝ) / ((n : ℝ) + 1))
      (by positivity)
    exact ⟨x, hx, hxy⟩
  choose u hu_ball hu_dist using hex
  obtain ⟨y, φ, hφ_mono, hφ_wk⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hK_wk
    fun n ↦ ⟨u n, hu_ball n, rfl⟩
  have hS_lim : Tendsto (fun k ↦ (S.comp T) (u (φ k))) atTop (𝓝 (S y)) :=
    (ContinuousLinearMap.isDunfordPettis_def.mp hS) hφ_wk
  have hdist0 : Tendsto (fun k ↦ dist (w (φ k)) ((S.comp T) (u (φ k)))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hu_dist (φ k)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
  have hw_lim : Tendsto (w ∘ φ) atTop (𝓝 (S y)) := by
    rw [Metric.tendsto_nhds] at hS_lim hdist0 ⊢
    intro ε hε
    filter_upwards [hdist0 (ε / 2) (half_pos hε), hS_lim (ε / 2) (half_pos hε)] with k hk1 hk2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hk1
    exact (dist_triangle (w (φ k)) ((S.comp T) (u (φ k))) (S y)).trans_lt (by linarith)
  exact ⟨S y, isClosed_closure.mem_of_tendsto hw_lim (Eventually.of_forall fun k ↦ hw (φ k)),
    φ, hφ_mono, hw_lim⟩

/-- If `OrderedDual E` is a KB-space, `F` has order-continuous norm, `T = T₁ - T₂` is the
difference of two positive almost Dunford–Pettis operators `T₁, T₂ : E →L[ℝ] F`, and
`S : F →L[ℝ] G` is Dunford–Pettis, then `S.comp T` is a compact operator. -/
theorem isCompactOperator_comp_of_regular_aDP
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E] [IsKBSpace (OrderedDual E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] [HasOrderContinuousNorm F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : E →L[ℝ] F}
    (hT : ∃ T₁ T₂ : E →L[ℝ] F, (∀ x : E, 0 ≤ x → 0 ≤ T₁ x) ∧ (∀ x : E, 0 ≤ x → 0 ≤ T₂ x) ∧
      T₁.IsAlmostDunfordPettisOperator ∧ T₂.IsAlmostDunfordPettisOperator ∧ T = T₁ - T₂)
    {S : F →L[ℝ] G} (hS : S.IsDunfordPettis) :
    IsCompactOperator (S.comp T) := by
  have : HasOrderContinuousNorm (OrderedDual E) :=
    hasOrderContinuousNorm_orderedDual_iff_isKBSpace.mpr inferInstance
  obtain ⟨T₁, T₂, hT₁_pos, hT₂_pos, hT₁_aDP, hT₂_aDP, rfl⟩ := hT
  have hT₁_reg : T₁.IsRegularOperator := ⟨T₁, 0, fun _ hx ↦ hT₁_pos _ hx, fun _ _ ↦ le_rfl,
    (sub_zero T₁).symm⟩
  have hT₂_reg : T₂.IsRegularOperator := ⟨T₂, 0, fun _ hx ↦ hT₂_pos _ hx, fun _ _ ↦ le_rfl,
    (sub_zero T₂).symm⟩
  have hT₁_sc : T₁.IsSemiCompactOperator :=
    hT₁_reg.isOrderBoundedOperator.isSemiCompactOperator_of_isAlmostDunfordPettisOperator hT₁_aDP
  have hT₂_sc : T₂.IsSemiCompactOperator :=
    hT₂_reg.isOrderBoundedOperator.isSemiCompactOperator_of_isAlmostDunfordPettisOperator hT₂_aDP
  have hc₁ := isCompactOperator_comp_of_isSemiCompactOperator_of_isDunfordPettis hT₁_sc hS
  have hc₂ := isCompactOperator_comp_of_isSemiCompactOperator_of_isDunfordPettis hT₂_sc hS
  simpa [ContinuousLinearMap.comp_sub] using hc₁.sub hc₂

/-- The square of a semi-compact operator need not be compact: on the Banach lattice
`C(OnePoint ℕ, ℝ)`, the identity operator is semi-compact while `id.comp id` is not compact. -/
theorem id_c_isSemiCompact_sq_not_compact :
    let idc := ContinuousLinearMap.id ℝ C(OnePoint ℕ, ℝ)
    idc.IsSemiCompactOperator ∧ ¬ IsCompactOperator (idc.comp idc) := by
  intro idc
  have hsc : idc.IsSemiCompactOperator := fun ε hε ↦ ⟨1, fun _ ↦ zero_le_one, by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x, ⟨fun p ↦ ?_, fun p ↦ ?_⟩, 0, mem_closedBall_self hε.le, add_zero x⟩
    · exact neg_le.mp ((neg_le_abs (x p)).trans
        ((x.norm_coe_le_norm p).trans (mem_closedBall_zero_iff.mp hx)))
    · exact (le_abs_self (x p)).trans
        ((x.norm_coe_le_norm p).trans (mem_closedBall_zero_iff.mp hx))⟩
  have hnot_cpt : ¬ IsCompactOperator (idc.comp idc) := by
    intro hcpt
    let e : ℕ → C(OnePoint ℕ, ℝ) := fun n ↦
      OnePoint.continuousMapMkNat (fun k : ℕ ↦ if k = n then (1 : ℝ) else 0) 0
        (tendsto_atTop_of_eventually_const (i₀ := n + 1) fun k hk ↦ by
          have hne : k ≠ n := by omega
          simp [hne])
    have hcpt_img : IsCompact (closure (((idc.comp idc : C(OnePoint ℕ, ℝ) → C(OnePoint ℕ, ℝ))) ''
        Metric.closedBall 0 1)) :=
      (isCompactOperator_iff_isCompact_closure_image_closedBall
        ((idc.comp idc : C(OnePoint ℕ, ℝ) →ₗ[ℝ] C(OnePoint ℕ, ℝ))) zero_lt_one).mp hcpt
    have he_mem : ∀ n : ℕ, (idc.comp idc) (e n) ∈
        closure (((idc.comp idc : C(OnePoint ℕ, ℝ) → C(OnePoint ℕ, ℝ))) ''
          Metric.closedBall 0 1) := fun n ↦ subset_closure ⟨e n, mem_closedBall_zero_iff.mpr <| by
      refine (ContinuousMap.norm_le _ zero_le_one).mpr (OnePoint.forall.mpr ⟨?_, fun k ↦ ?_⟩)
      · have hinf : (e n) OnePoint.infty = 0 := rfl
        rw [hinf, norm_zero]
        exact zero_le_one
      · change ‖if k = n then (1 : ℝ) else 0‖ ≤ 1
        split_ifs <;> norm_num, rfl⟩
    obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ := hcpt_img.isSeqCompact he_mem
    have hsep : ∀ {m n : ℕ}, m ≠ n → 1 ≤ dist (e m) (e n) := fun {m n} hmn ↦ by
      rw [dist_eq_norm]
      have hval : |(e m - e n) (m : OnePoint ℕ)| = 1 := by
        change |(if m = m then (1 : ℝ) else 0) - (if m = n then (1 : ℝ) else 0)| = 1
        simp [hmn]
      exact hval.symm.trans_le ((e m - e n).norm_coe_le_norm (m : OnePoint ℕ))
    have hcauchy := hφ_lim.cauchySeq
    rw [Metric.cauchySeq_iff] at hcauchy
    obtain ⟨N, hN⟩ := hcauchy (1 / 2) (by norm_num)
    have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
    have hge := hsep (hφ_mono.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N)))
    have hlt' : dist (e (φ N)) (e (φ (N + 1))) < 1 / 2 := hlt
    linarith
  exact ⟨hsc, hnot_cpt⟩

end Proposition2_14

/-! ### 5. Theorem 2.15: Compactness of Squares of Semi-Compact Operators -/

section Theorem2_15

/-- If `E` has limited order intervals and order-continuous norm, then the square `T.comp T` of
any positive semi-compact operator `T : E →L[ℝ] E` is compact. -/
theorem isCompactOperator_comp_self_of_nonneg_of_isSemiCompactOperator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E] [HasLimitedOrderIntervals E]
    [HasOrderContinuousNorm E] {T : E →L[ℝ] E}
    (hT_pos : ∀ x : E, 0 ≤ x → 0 ≤ T x) (hT_sc : T.IsSemiCompactOperator) :
    IsCompactOperator (T.comp T) := by
  have : HasGelfandPhillipsProperty E := hasGelfandPhillipsProperty_of_hasOrderContinuousNorm
  have hmono : Monotone T := fun a b hab ↦ by
    have h := hT_pos (b - a) (sub_nonneg.mpr hab)
    rwa [map_sub, sub_nonneg] at h
  have hlim : IsLimitedSet ((T.comp T : E → E) '' Metric.closedBall 0 1) := by
    refine isLimitedSet_of_forall_subset_add_closedBall fun ε hε ↦ ?_
    let δ : ℝ := ε / (‖T‖ + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨u, _, hu⟩ := hT_sc δ hδ
    refine ⟨Set.Icc (-T u) (T u), HasLimitedOrderIntervals.isLimitedSet_Icc (-T u) (T u), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy_Icc, w, hw_ball, hyw⟩ := hu ⟨x, hx, rfl⟩
    refine ⟨T y, ⟨(map_neg T u).symm ▸ hmono hy_Icc.1, hmono hy_Icc.2⟩,
      T w, mem_closedBall_zero_iff.mpr ?_, ?_⟩
    · calc ‖T w‖ ≤ ‖T‖ * ‖w‖ := T.le_opNorm w
        _ ≤ ‖T‖ * δ := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw_ball)
            (norm_nonneg T)
        _ = ε * (‖T‖ / (‖T‖ + 1)) := by dsimp [δ]; ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity : 0 < ‖T‖ + 1)).mpr (by linarith)) hε.le
        _ = ε := mul_one ε
    · change y + w = T x at hyw
      change T y + T w = T (T x)
      rw [← map_add, hyw]
  exact (isCompactOperator_iff_isCompact_closure_image_closedBall ((T.comp T : E →ₗ[ℝ] E))
    zero_lt_one).mpr hlim.isCompact_closure

/-- If `E` has limited order intervals and `T : E →L[ℝ] E` is both semi-compact and weakly
compact, then `T.comp T` is compact. -/
theorem isCompactOperator_comp_self_of_isSemiCompactOperator_of_isWeaklyCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E] [HasLimitedOrderIntervals E]
    {T : E →L[ℝ] E} (hT_sc : T.IsSemiCompactOperator) (hT_wk : T.IsWeaklyCompact) :
    IsCompactOperator (T.comp T) := by
  have hT_am : T.IsAMCompactOperator :=
    hT_wk.isAMCompactOperator_of_hasLimitedOrderIntervals
  refine (isCompactOperator_iff_totallyBounded_image_closedBall ((T.comp T : E →ₗ[ℝ] E))
    one_pos).mpr ?_
  refine totallyBounded_of_forall_subset_add_closedBall fun ε hε ↦ ?_
  let δ : ℝ := ε / (‖T‖ + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨u, _, hu⟩ := hT_sc δ hδ
  refine ⟨(T : E → E) '' Set.Icc (-u) u, (hT_am (-u) u).totallyBounded.subset subset_closure, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy_Icc, w, hw_ball, hyw⟩ := hu ⟨x, hx, rfl⟩
  refine ⟨T y, ⟨y, hy_Icc, rfl⟩, T w, mem_closedBall_zero_iff.mpr ?_, ?_⟩
  · calc ‖T w‖ ≤ ‖T‖ * ‖w‖ := T.le_opNorm w
      _ ≤ ‖T‖ * δ := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw_ball)
          (norm_nonneg T)
      _ = ε * (‖T‖ / (‖T‖ + 1)) := by dsimp [δ]; ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity : 0 < ‖T‖ + 1)).mpr (by linarith)) hε.le
      _ = ε := mul_one ε
  · change y + w = T x at hyw
    change T y + T w = T (T x)
    rw [← map_add, hyw]

end Theorem2_15

/-! ### 6. Proposition 2.16: `aLwc ⊆ l-Lwc` -/

section Proposition2_16

/-- Every almost L-weakly compact operator `T : X →L[ℝ] F` from a Banach space `X` into a
Banach lattice `F` is limitedly L-weakly compact. -/
theorem isLimitedlyLWeaklyCompactOperator_of_isAlmostLWeaklyCompactOperator
    {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    {T : X →L[ℝ] F} (hT : T.IsAlmostLWeaklyCompactOperator) :
    T.IsLimitedlyLWeaklyCompactOperator :=
  hT.isLimitedlyLWeaklyCompactOperator

end Proposition2_16

/-! ### 7. Proposition 2.17 and Remark L899 -/

section Proposition2_17

/-- **Proposition 2.17**: if a Banach space `Y` has the Schur
property, then every limitedly M-weakly compact operator `T : E →L[ℝ] Y` from a Banach lattice
`E` is order-weakly compact. -/
theorem isOrderWeaklyCompactOperator_of_isLimitedlyMWeaklyCompactOperator_of_hasSchurProperty
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [HasSchurProperty Y]
    {T : E →L[ℝ] Y} (hT : T.IsLimitedlyMWeaklyCompactOperator) :
    T.IsOrderWeaklyCompactOperator := by
  rw [ContinuousLinearMap.isOrderWeaklyCompactOperator_iff_disjoint_Icc_tendsto_zero]
  intro u _ d hd_Icc hd_disj
  have hd_bdd : Bornology.IsBounded (range d) := isBounded_iff_forall_norm_le.mpr ⟨‖u‖, by
    rintro _ ⟨n, rfl⟩
    exact HasSolidNorm.solid
      ((sup_le (hd_Icc n).2 (neg_le.mp (hd_Icc n).1)).trans (le_abs_self u))⟩
  exact HasSchurProperty.tendsto_zero_of_tendsto_toWeakSpace (hT hd_disj hd_bdd)

/-- Canonical evaluation embedding `E →L[ℝ] OrderedDual (OrderedDual E)` into the ordered
bidual. -/
noncomputable def orderedBidualEval (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →L[ℝ] OrderedDual (OrderedDual E) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ OrderedDual.toOrderedDual <|
        LinearMap.mkContinuous
          { toFun := fun φ ↦ OrderedDual.ofOrderedDual φ x
            map_add' := fun φ ψ ↦ by rw [map_add, add_apply]
            map_smul' := fun r φ ↦ by
              simp only [map_smul, smul_apply, RingHom.id_apply, smul_eq_mul] }
          ‖x‖ fun φ ↦ by
            change ‖OrderedDual.ofOrderedDual φ x‖ ≤ ‖x‖ * ‖φ‖
            rw [mul_comm, ← OrderedDual.norm_ofOrderedDual]
            exact (OrderedDual.ofOrderedDual φ).le_opNorm x
      map_add' := fun x y ↦ OrderedDual.ext fun φ ↦ by
        simp only [map_add, add_apply, OrderedDual.ofOrderedDual_toOrderedDual,
          LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      map_smul' := fun r x ↦ OrderedDual.ext fun φ ↦ by
        simp only [map_smul, smul_apply, OrderedDual.ofOrderedDual_toOrderedDual,
          LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
          smul_eq_mul] }
    1 fun x ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, OrderedDual.norm_toOrderedDual]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg x) _

/-- Evaluation formula for `orderedBidualEval`. -/
@[simp]
theorem orderedBidualEval_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (φ : OrderedDual E) :
    OrderedDual.ofOrderedDual (orderedBidualEval E x) φ = OrderedDual.ofOrderedDual φ x := by
  dsimp [orderedBidualEval]

/-- `orderedBidualEval E` is an isometry (`‖orderedBidualEval E x‖ = ‖x‖`). -/
theorem norm_orderedBidualEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    ‖orderedBidualEval E x‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · rw [← OrderedDual.norm_ofOrderedDual]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun φ ↦ ?_
    rw [orderedBidualEval_apply, mul_comm, ← OrderedDual.norm_ofOrderedDual]
    exact (OrderedDual.ofOrderedDual φ).le_opNorm x
  · by_cases hx : ‖x‖ = 0
    · rw [hx]; exact norm_nonneg _
    · obtain ⟨g, hg_norm, hg_eval⟩ := exists_dual_vector ℝ x hx
      let φ : OrderedDual E := OrderedDual.toOrderedDual g
      have hφ_norm : ‖φ‖ = 1 := (OrderedDual.norm_toOrderedDual g).trans hg_norm
      have heval : OrderedDual.ofOrderedDual (orderedBidualEval E x) φ = g x := by
        rw [orderedBidualEval_apply, OrderedDual.ofOrderedDual_toOrderedDual]
      calc ‖x‖ = ‖g x‖ := by rw [hg_eval, RCLike.ofReal_real_eq_id, id_eq, Real.norm_of_nonneg
            (norm_nonneg x)]
        _ = ‖OrderedDual.ofOrderedDual (orderedBidualEval E x) φ‖ := by rw [heval]
        _ ≤ ‖OrderedDual.ofOrderedDual (orderedBidualEval E x)‖ * ‖φ‖ :=
            (OrderedDual.ofOrderedDual (orderedBidualEval E x)).le_opNorm φ
        _ = ‖orderedBidualEval E x‖ := by rw [OrderedDual.norm_ofOrderedDual, hφ_norm, mul_one]

/-- A subset `A ⊆ E` is *bi-bounded* (`b`-order bounded) if its canonical bidual image is order
bounded in `OrderedDual (OrderedDual E)`. -/
def IsBiBoundedSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
    (A : Set E) : Prop :=
  BddBelow (orderedBidualEval E '' A) ∧ BddAbove (orderedBidualEval E '' A)

/-- Unfolding lemma for `IsBiBoundedSet`. -/
theorem isBiBoundedSet_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
    (A : Set E) :
    IsBiBoundedSet A ↔ BddBelow (orderedBidualEval E '' A) ∧ BddAbove (orderedBidualEval E '' A) :=
  Iff.rfl

/-- Characterization of `IsBiBoundedSet` via canonical bidual order intervals. -/
@[simp, grind =]
theorem isBiBoundedSet_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
    {A : Set E} :
    IsBiBoundedSet A ↔ BddBelow (orderedBidualEval E '' A) ∧ BddAbove (orderedBidualEval E '' A) :=
  Iff.rfl

/-- An operator `T : E →L[ℝ] Y` is *b-weakly compact* if `T '' A` is relatively weakly compact in
`Y` for every bi-bounded subset `A ⊆ E`. -/
def IsBWeaklyCompactOperator {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : E →L[ℝ] Y) : Prop :=
  ∀ ⦃A : Set E⦄, IsBiBoundedSet A → IsCompact (closure (toWeakSpace ℝ Y '' ((T : E → Y) '' A)))

/-- Unfolding lemma for `IsBWeaklyCompactOperator`. -/
theorem isBWeaklyCompactOperator_def {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : E →L[ℝ] Y) :
    IsBWeaklyCompactOperator T ↔
      ∀ ⦃A : Set E⦄, IsBiBoundedSet A →
        IsCompact (closure (toWeakSpace ℝ Y '' ((T : E → Y) '' A))) :=
  Iff.rfl

/-- Characterization of `IsBWeaklyCompactOperator`. -/
@[simp, grind =]
theorem isBWeaklyCompactOperator_iff {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {T : E →L[ℝ] Y} :
    IsBWeaklyCompactOperator T ↔
      ∀ ⦃A : Set E⦄, IsBiBoundedSet A →
        IsCompact (closure (toWeakSpace ℝ Y '' ((T : E → Y) '' A))) :=
  Iff.rfl

/-- Every b-weakly compact operator is order-weakly compact (since order-bounded sets are
bi-bounded). -/
theorem IsBWeaklyCompactOperator.isOrderWeaklyCompactOperator {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E] [IsOrderedAddMonoid E]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : E →L[ℝ] Y} (hT : IsBWeaklyCompactOperator T) : T.IsOrderWeaklyCompactOperator := by
  intro a b
  have hmono : Monotone (orderedBidualEval E) := fun x y hxy φ hφ ↦ by
    rw [orderedBidualEval_apply, orderedBidualEval_apply]
    have h := OrderedDual.nonneg_iff.mp hφ (y - x) (sub_nonneg.mpr hxy)
    rwa [map_sub, sub_nonneg] at h
  refine hT ⟨⟨orderedBidualEval E a, ?_⟩, ⟨orderedBidualEval E b, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hmono hx.1
  · rintro _ ⟨x, hx, rfl⟩; exact hmono hx.2

/-- Under the Schur property on `Y`, every limitedly M-weakly compact operator `T : E →L[ℝ] Y`
into a Banach space `Y` is M-weakly compact, hence weakly compact, and therefore lies in the
narrower class of b-weakly compact operators. -/
theorem isBWeaklyCompactOperator_of_isLimitedlyMWeaklyCompactOperator_of_hasSchurProperty
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [HasSchurProperty Y]
    {T : E →L[ℝ] Y} (hT : T.IsLimitedlyMWeaklyCompactOperator) :
    IsBWeaklyCompactOperator T := by
  have hMwc : T.IsMWeaklyCompactOperator := fun x hx_disj hx_bdd ↦
    tendsto_zero_iff_norm_tendsto_zero.mp
      (HasSchurProperty.tendsto_zero_of_tendsto_toWeakSpace (hT hx_disj hx_bdd))
  have hwk : T.IsWeaklyCompact := hMwc.isWeaklyCompact
  intro A ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  let u : OrderedDual (OrderedDual E) := |a| ⊔ |b|
  have hA_bdd : Bornology.IsBounded A := isBounded_iff_forall_norm_le.mpr ⟨‖u‖, fun x hxA ↦ by
    have hmem : orderedBidualEval E x ∈ orderedBidualEval E '' A := ⟨x, hxA, rfl⟩
    have hle : |orderedBidualEval E x| ≤ u := sup_le ((hb hmem).trans ((le_abs_self b).trans
      le_sup_right)) (neg_le.mp (((neg_le_neg le_sup_left).trans (neg_le.mp (neg_le_abs a))).trans
        (ha hmem)))
    rw [← norm_orderedBidualEval]
    exact HasSolidNorm.solid (hle.trans (le_abs_self u))⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hA_bdd
  let R : ℝ := max C 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hA_sub : A ⊆ (R • ·) '' Metric.closedBall (0 : E) 1 := fun x hxA ↦
    ⟨R⁻¹ • x, mem_closedBall_zero_iff.mpr <| by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_le_iff₀ hR, mul_one]
      exact (hC x hxA).trans (le_max_left C 1), by simp [smul_smul, mul_inv_cancel₀ hR.ne']⟩
  have hTA_sub : toWeakSpace ℝ Y '' ((T : E → Y) '' A) ⊆
      (R • ·) '' (toWeakSpace ℝ Y '' ((T : E → Y) '' Metric.closedBall 0 1)) := by
    rintro _ ⟨_, ⟨x, hxA, rfl⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hA_sub hxA
    exact ⟨toWeakSpace ℝ Y (T z), ⟨T z, ⟨z, hz, rfl⟩, rfl⟩, by simp [map_smul]⟩
  have hK_smul : IsCompact ((R • ·) ''
      closure (toWeakSpace ℝ Y '' ((T : E → Y) '' Metric.closedBall 0 1))) :=
    (ContinuousLinearMap.isWeaklyCompact_def.mp hwk).image (continuous_const_smul R)
  exact hK_smul.of_isClosed_subset isClosed_closure
    (closure_minimal (hTA_sub.trans (image_mono subset_closure)) hK_smul.isClosed)

end Proposition2_17

end Papers.arxiv_2402_09123

end
