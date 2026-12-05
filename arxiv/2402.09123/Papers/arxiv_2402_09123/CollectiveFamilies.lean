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
public import PaperLib.Analysis.Normed.BanachLattice.Operators.SemiCompactness
public import PaperLib.Analysis.Spectral.CollectivelyCompact
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import PaperLib.Analysis.Normed.BanachLattice.Operators.Disjointness
import PaperLib.Analysis.Normed.BanachLattice.Operators.DualBall
import PaperLib.Analysis.Normed.BanachLattice.Operators.Duality
import PaperLib.Analysis.Normed.BanachLattice.Operators.OrderContinuousPart
import PaperLib.Analysis.Normed.BanachLattice.Operators.PhillipsLemma
import PaperLib.Analysis.Normed.BanachLattice.Operators.SolidSeminorm
import PaperLib.Analysis.Normed.BanachLattice.OrderContinuity
import Papers.arxiv_2402_09123.FourierCounterexamples
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Section 4: Collectively Limited and Almost Limited Operator Families

This module formalizes all definitions, examples, propositions, theorems, and corollaries from
Section 4 of Alpay and Gorokhova (`Limited_aLimited_13feb2025_arX.tex`, lines 1301–1483),
proved under standard Lean axioms.

## Main declarations

- Definition 4.1:
  `isBounded_of_isCollectivelyCompact`, `isBounded_of_isCollectivelyLimited`,
  `isBounded_of_isCollectivelyWeaklyCompact`, `isBounded_of_isCollectivelyLWeaklyCompact`,
  `isBounded_of_isCollectivelySemiCompact`, `isBounded_of_isCollectivelyOrderBounded`,
  `exists_not_isBounded_isCollectivelyMWeaklyCompact_and_isCollectivelyAlmostDunfordPettis`,
  `isCollectivelyCompact_iff_paper`, `isCollectivelyLimited_iff_paper`,
  `isCollectivelyWeaklyCompact_iff_paper`, `isCollectivelyLWeaklyCompact_iff_paper`,
  `isCollectivelyMWeaklyCompact_iff_paper`, `isCollectivelyMWeaklyCompact_iff_tendsto_sSup`,
  `isCollectivelySemiCompact_iff_paper`, `isCollectivelyOrderBounded_iff_paper`,
  `isCollectivelyAlmostDunfordPettis_iff_paper`.
- Example 4.2:
  `l2ToLinftyDiagOp`, `l2ToLinftyDiagOp_apply`, `l2ToLinftyDiagOp_eq_smul`,
  `l2ToLinftyDiagOp_isCompactOperator`, `not_isCollectivelyCompact_range_l2ToLinftyDiagOp`,
  `isCollectivelyLimited_range_l2ToLinftyDiagOp`.
- Proposition 4.3 (i)–(vii) and erratum counterexample:
  `isCollectivelyCompact_comp_of_isCompactOperator`,
  `isCollectivelyWeaklyCompact_comp_of_isWeaklyCompact`,
  `isCollectivelyLimited_comp_of_isLimitedOperator`,
  `isCollectivelyAlmostLimited_comp_of_isAlmostLimitedOperator`,
  `isCollectivelyLWeaklyCompact_comp_of_isLWeaklyCompactOperator`,
  `isCollectivelyCompact_comp_of_isCollectivelySemiCompact_of_isAMCompactOperator`,
  `not_forall_isCollectivelyCompact_of_isCollectivelySemiCompact_comp_isLWeaklyCompact`,
  `isCollectivelyWeaklyCompact_comp_of_isCollectivelySemiCompact_of_orderWeaklyCompact`.
- Proposition 4.4:
  `isCollectivelyWeaklyCompact_of_isCollectivelySemiCompact_of_hasOrderContinuousNorm`,
  `isCollectivelyLWeaklyCompact_of_isCollectivelySemiCompact_of_hasOrderContinuousNorm`,
  `isCollectivelyCompact_of_isCollectivelySemiCompact_of_isDiscreteBanachLattice`,
  `isCollectivelyLimited_of_isCollectivelySemiCompact_of_hasLimitedOrderIntervals`.
- Theorem 4.5:
  `exists_pos_forall_norm_posPart_le_of_isCollectivelyMWeaklyCompact`,
  `exists_pos_sSup_norm_posPart_le_of_isCollectivelyMWeaklyCompact`.
- Corollary 4.6:
  `isCollectivelySemiCompact_of_isCollectivelyOrderBounded_of_isCollectivelyMWeaklyCompact`.
- Example 4.7:
  `isBounded_operatorInterval`, `isCollectivelyOrderBounded_operatorInterval`,
  `isCollectivelyAlmostDunfordPettis_operatorInterval`.
- Proposition 4.8:
  `isCollectivelySemiCompact_of_isCollectivelyOrderBounded_of_isCollectivelyAlmostDunfordPettis`.

## Source correspondence

- `Limited_aLimited_13feb2025_arX.tex`, Section 4 (lines 1301–1483): Definition 4.1, Example 4.2,
  Proposition 4.3, Proposition 4.4, Theorem 4.5, Corollary 4.6, Example 4.7, Proposition 4.8.

## Formalization Notes

- Proposition 4.3(vi): the paper claims that if `ℱ` is collectively semi-compact and `S` is
  L-weakly compact then `(fun T ↦ S.comp T) '' ℱ` is collectively compact. This is false
  (`exists_counterexample_prop_4_3_vi` in `FourierCounterexamples`), as witnessed by `ℱ = {id}` on
  `C([0, 1], ℝ)` and the canonical embedding `C([0, 1], ℝ) → L²([0, 1])`. The repaired theorem
  requires `S.IsAMCompactOperator`
  (`isCollectivelyCompact_comp_of_isCollectivelySemiCompact_of_isAMCompactOperator`).
-/

public section

namespace Papers.arxiv_2402_09123

open BanachLattice Bornology Filter Metric Set Topology
open PaperLib.BanachLattice
open scoped BoundedContinuousFunction ENNReal Pointwise ZeroAtInfty

/-! ### 1. Definition 4.1: Collective Classes & Norm-Boundedness -/

section Definition4_1

private lemma isBounded_of_isBounded_biUnion_image_closedBall {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ℱ : Set (X →L[ℝ] Y)}
    (h : Bornology.IsBounded (⋃ T ∈ ℱ, (T : X → Y) '' Metric.closedBall 0 1)) :
    Bornology.IsBounded ℱ := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp h
  refine isBounded_iff_forall_norm_le.mpr ⟨max R 0, fun T hT ↦ ?_⟩
  refine T.opNorm_le_bound (le_max_right R 0) fun x ↦ ?_
  rcases eq_or_ne ‖x‖ 0 with hx0 | hx0
  · exact ((T.le_opNorm x).trans_eq (by rw [hx0, mul_zero])).trans
      (mul_nonneg (le_max_right R 0) (norm_nonneg x))
  · have hxpos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx0
    have hunit : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : X) 1 := mem_closedBall_zero_iff.mpr <| by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hx0]
    have hle : ‖T (‖x‖⁻¹ • x)‖ ≤ max R 0 :=
      (hR _ (mem_biUnion hT ⟨‖x‖⁻¹ • x, hunit, rfl⟩)).trans (le_max_left R 0)
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos),
      inv_mul_le_iff₀ hxpos, mul_comm] at hle
    exact hle

/-- **Definition 4.1(a)** automatic norm-boundedness: every collectively compact operator family
is uniformly operator-norm bounded. -/
theorem isBounded_of_isCollectivelyCompact {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {ℱ : Set (X →L[ℝ] Y)}
    (hℱ : ContinuousLinearMap.IsCollectivelyCompact ℱ) : Bornology.IsBounded ℱ :=
  let ⟨C, _, hC⟩ := hℱ.uniformBounded
  isBounded_iff_forall_norm_le.mpr ⟨C, hC⟩

/-- **Definition 4.1(b)** automatic norm-boundedness: every collectively limited operator family
is uniformly operator-norm bounded. -/
theorem isBounded_of_isCollectivelyLimited {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {ℱ : Set (X →L[ℝ] Y)}
    (hℱ : ContinuousLinearMap.IsCollectivelyLimited ℱ) : Bornology.IsBounded ℱ :=
  isBounded_of_isBounded_biUnion_image_closedBall hℱ.isBounded

/-- **Definition 4.1(c)** automatic norm-boundedness: every collectively weakly compact operator
family is uniformly operator-norm bounded. -/
theorem isBounded_of_isCollectivelyWeaklyCompact {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {ℱ : Set (X →L[ℝ] Y)}
    (hℱ : ContinuousLinearMap.IsCollectivelyWeaklyCompact ℱ) : Bornology.IsBounded ℱ :=
  hℱ.isBounded

/-- **Definition 4.1(d)** automatic norm-boundedness: every collectively L-weakly compact
operator family is uniformly operator-norm bounded. -/
theorem isBounded_of_isCollectivelyLWeaklyCompact {X F : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    {ℱ : Set (X →L[ℝ] F)} (hℱ : ContinuousLinearMap.IsCollectivelyLWeaklyCompact ℱ) :
    Bornology.IsBounded ℱ :=
  isBounded_of_isBounded_biUnion_image_closedBall hℱ.isBounded

/-- **Definition 4.1(f)** automatic norm-boundedness: every collectively semi-compact operator
family is uniformly operator-norm bounded. -/
theorem isBounded_of_isCollectivelySemiCompact {X F : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [HasSolidNorm F] {ℱ : Set (X →L[ℝ] F)}
    (hℱ : ContinuousLinearMap.IsCollectivelySemiCompact ℱ) : Bornology.IsBounded ℱ :=
  isBounded_of_isBounded_biUnion_image_closedBall hℱ.isBounded

/-- **Definition 4.1(g)** automatic norm-boundedness: every collectively order-bounded operator
family on a Banach lattice is uniformly operator-norm bounded. -/
theorem isBounded_of_isCollectivelyOrderBounded {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [HasSolidNorm F] {ℱ : Set (E →L[ℝ] F)}
    (hℱ : ContinuousLinearMap.IsCollectivelyOrderBounded ℱ) : Bornology.IsBounded ℱ :=
  hℱ.uniformBounded

/-- Remark to **Definition 4.1(e),(h)**: unlike the other six classes, collective M-weak
compactness and collective almost Dunford–Pettis do not automatically imply norm-boundedness,
explaining why Definition 4.1 posits norm-boundedness as a standing hypothesis. -/
theorem exists_not_isBounded_isCollectivelyMWeaklyCompact_and_isCollectivelyAlmostDunfordPettis :
    ∃ ℱ : Set (ℝ →L[ℝ] ℝ), ContinuousLinearMap.IsCollectivelyMWeaklyCompact ℱ ∧
      ContinuousLinearMap.IsCollectivelyAlmostDunfordPettis ℱ ∧ ¬ Bornology.IsBounded ℱ := by
  let ℱ : Set (ℝ →L[ℝ] ℝ) := Set.range fun k : ℕ ↦ (k : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hdisj_ev : ∀ {x : ℕ → ℝ}, IsDisjointSeq x → ∀ᶠ n in atTop, x n = 0 := by
    intro x hx
    by_cases h0 : ∀ n, x n = 0
    · exact Filter.Eventually.of_forall h0
    · push Not at h0
      obtain ⟨n₀, hn₀⟩ := h0
      refine Filter.eventually_atTop.mpr ⟨n₀ + 1, fun n hn ↦ ?_⟩
      have hinf : |x n₀| ⊓ |x n| = 0 := hx (by omega)
      rcases min_eq_iff.mp hinf with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact absurd (abs_eq_zero.mp h1) hn₀
      · exact abs_eq_zero.mp h2
  refine ⟨ℱ, ?_, ?_, ?_⟩
  · intro x hx _ ε hε
    filter_upwards [hdisj_ev hx] with n hn T _
    rw [hn, map_zero, norm_zero]
    exact hε.le
  · intro x hx _ ε hε
    filter_upwards [hdisj_ev hx] with n hn T _
    rw [hn, map_zero, norm_zero]
    exact hε.le
  · intro hbdd
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
    obtain ⟨k, hk⟩ := exists_nat_gt C
    have hnorm : ‖((k : ℝ) • ContinuousLinearMap.id ℝ ℝ)‖ ≤ C := hC _ ⟨k, rfl⟩
    have hk_le : (k : ℝ) ≤ ‖((k : ℝ) • ContinuousLinearMap.id ℝ ℝ)‖ := by
      simpa [Real.norm_eq_abs] using ((k : ℝ) • ContinuousLinearMap.id ℝ ℝ).le_opNorm (1 : ℝ)
    linarith

/-- **Definition 4.1(a)**: a family `ℱ ⊆ X →L[ℝ] Y` into a Banach space `Y` is collectively
compact iff the pooled unit-ball image is relatively compact in `Y`. -/
theorem isCollectivelyCompact_iff_paper {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {ℱ : Set (X →L[ℝ] Y)} :
    ContinuousLinearMap.IsCollectivelyCompact ℱ ↔
      IsCompact (closure (⋃ T ∈ ℱ, (T : X → Y) '' Metric.closedBall 0 1)) := by
  rw [ContinuousLinearMap.isCollectivelyCompact_iff]
  exact ⟨fun h ↦ h.closure.isCompact_of_isClosed isClosed_closure,
    fun h ↦ h.totallyBounded.subset subset_closure⟩

/-- **Definition 4.1(b)**: `ℱ` is collectively limited iff the pooled unit-ball image is
limited. -/
theorem isCollectivelyLimited_iff_paper {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {ℱ : Set (X →L[ℝ] Y)} :
    ContinuousLinearMap.IsCollectivelyLimited ℱ ↔
      IsLimitedSet (⋃ T ∈ ℱ, (T : X → Y) '' Metric.closedBall 0 1) :=
  ContinuousLinearMap.isCollectivelyLimited_iff

/-- **Definition 4.1(c)**: `ℱ` is collectively weakly compact iff the pooled unit-ball image is
relatively weakly compact. -/
theorem isCollectivelyWeaklyCompact_iff_paper {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {ℱ : Set (X →L[ℝ] Y)} :
    ContinuousLinearMap.IsCollectivelyWeaklyCompact ℱ ↔
      IsCompact (closure (toWeakSpace ℝ Y ''
        (⋃ T ∈ ℱ, (T : X → Y) '' Metric.closedBall 0 1))) :=
  ContinuousLinearMap.isCollectivelyWeaklyCompact_iff

/-- **Definition 4.1(d)**: `ℱ` is collectively L-weakly compact iff the pooled unit-ball image is
an L-weakly compact set. -/
theorem isCollectivelyLWeaklyCompact_iff_paper {X F : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    {ℱ : Set (X →L[ℝ] F)} :
    ContinuousLinearMap.IsCollectivelyLWeaklyCompact ℱ ↔
      IsLWeaklyCompactSet (⋃ T ∈ ℱ, (T : X → F) '' Metric.closedBall 0 1) :=
  ContinuousLinearMap.isCollectivelyLWeaklyCompact_iff

/-- **Definition 4.1(e)** (unit-ball formulation): `ℱ` is collectively M-weakly compact iff
`‖T (x n)‖ → 0` uniformly over `T ∈ ℱ` for every disjoint sequence `(x n)` in `B_E`. -/
theorem isCollectivelyMWeaklyCompact_iff_paper {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {ℱ : Set (E →L[ℝ] Y)} :
    ContinuousLinearMap.IsCollectivelyMWeaklyCompact ℱ ↔
      ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → (∀ n, x n ∈ Metric.closedBall 0 1) →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ T ∈ ℱ, ‖T (x n)‖ ≤ ε := by
  rw [ContinuousLinearMap.isCollectivelyMWeaklyCompact_iff]
  refine ⟨fun h x hx hball ↦ h hx (isBounded_closedBall.subset (range_subset_iff.mpr hball)),
    fun h x hx hbdd ε hε ↦ ?_⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let M : ℝ := max R 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let y : ℕ → E := fun n ↦ M⁻¹ • x n
  have hy_disj : IsDisjointSeq y := fun m n hmn ↦ by
    dsimp [y]
    rw [abs_smul_real, abs_smul_real, abs_of_pos (inv_pos.mpr hM)]
    have hmap := ((OrderIso.smulRight (β := E) (inv_pos.mpr hM)).map_inf |x m| |x n|).symm
    simpa only [OrderIso.smulRight_apply, hx hmn, smul_zero] using hmap
  have hy_ball (n : ℕ) : y n ∈ Metric.closedBall 0 1 := by
    rw [mem_closedBall_zero_iff]
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM)]
    exact (mul_le_mul_of_nonneg_left ((hR _ (mem_range_self n)).trans (le_max_left R 1))
      (inv_nonneg.mpr hM.le)).trans_eq (inv_mul_cancel₀ hM.ne')
  filter_upwards [h hy_disj hy_ball (ε / M) (div_pos hε hM)] with n hn T hT
  have hle := hn T hT
  have hT_eq : T (x n) = M • T (y n) := by
    dsimp [y]; rw [map_smul, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
  rw [hT_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hM]
  exact (mul_le_mul_of_nonneg_left hle hM.le).trans_eq (mul_div_cancel₀ ε hM.ne')

private lemma tendsto_sSup_norm_iff_eventually {E Y : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {ℱ : Set (E →L[ℝ] Y)}
    (hℱ : Bornology.IsBounded ℱ) (x : ℕ → E) :
    Tendsto (fun n ↦ sSup ((fun T : E →L[ℝ] Y ↦ ‖T (x n)‖) '' ℱ)) atTop (𝓝 0) ↔
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ T ∈ ℱ, ‖T (x n)‖ ≤ ε := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hℱ
  have hbdd (n : ℕ) : BddAbove ((fun T : E →L[ℝ] Y ↦ ‖T (x n)‖) '' ℱ) :=
    ⟨max C 0 * ‖x n‖, by
      rintro _ ⟨T, hT, rfl⟩
      exact (T.le_opNorm (x n)).trans
        (mul_le_mul_of_nonneg_right ((hC T hT).trans (le_max_left C 0)) (norm_nonneg _))⟩
  have hnonneg (n : ℕ) : 0 ≤ sSup ((fun T : E →L[ℝ] Y ↦ ‖T (x n)‖) '' ℱ) := by
    obtain ⟨T₀, hT₀⟩ := hne
    exact (norm_nonneg (T₀ (x n))).trans (le_csSup (hbdd n) ⟨T₀, hT₀, rfl⟩)
  rw [Metric.tendsto_nhds]
  refine ⟨fun h ε hε ↦ (h ε hε).mono fun n hn T hT ↦ ?_, fun h ε hε ↦ ?_⟩
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg n)] at hn
    exact (le_csSup (hbdd n) ⟨T, hT, rfl⟩).trans hn.le
  · filter_upwards [h (ε / 2) (half_pos hε)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg n)]
    refine (csSup_le (hne.image _) ?_).trans_lt (half_lt_self hε)
    rintro _ ⟨T, hT, rfl⟩
    exact hn T hT

/-- **Definition 4.1(e)** (supremum formulation): a norm-bounded family `ℱ` is collectively
M-weakly compact iff `sup_{T ∈ ℱ} ‖T (x n)‖ → 0` for every disjoint sequence `(x n)` in `B_E`. -/
theorem isCollectivelyMWeaklyCompact_iff_tendsto_sSup {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {ℱ : Set (E →L[ℝ] Y)}
    (hℱ : Bornology.IsBounded ℱ) :
    ContinuousLinearMap.IsCollectivelyMWeaklyCompact ℱ ↔
      ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → (∀ n, x n ∈ Metric.closedBall 0 1) →
        Tendsto (fun n ↦ sSup ((fun T : E →L[ℝ] Y ↦ ‖T (x n)‖) '' ℱ)) atTop (𝓝 0) := by
  rw [isCollectivelyMWeaklyCompact_iff_paper]
  exact forall₃_congr fun x _ _ ↦ (tendsto_sSup_norm_iff_eventually hℱ x).symm

/-- **Definition 4.1(f)**: `ℱ` is collectively semi-compact iff for every `ε > 0` there exists
`0 ≤ u` with `⋃ T ∈ ℱ, T '' B_X ⊆ [-u, u] + ε B_F`. -/
theorem isCollectivelySemiCompact_iff_paper {X F : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    {ℱ : Set (X →L[ℝ] F)} :
    ContinuousLinearMap.IsCollectivelySemiCompact ℱ ↔
      ∀ ε > 0, ∃ u : F, 0 ≤ u ∧
        (⋃ T ∈ ℱ, (T : X → F) '' Metric.closedBall 0 1) ⊆
          Set.Icc (-u) u + Metric.closedBall 0 ε :=
  ContinuousLinearMap.isCollectivelySemiCompact_iff

/-- **Definition 4.1(g)**: `ℱ` is collectively order-bounded iff for every `a ≥ 0` in `E`,
there exists `b ≥ 0` in `F` such that `⋃ T ∈ ℱ, T '' [-a, a] ⊆ [-b, b]`. -/
theorem isCollectivelyOrderBounded_iff_paper {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] {ℱ : Set (E →L[ℝ] F)} :
    ContinuousLinearMap.IsCollectivelyOrderBounded ℱ ↔
      ∀ ⦃a : E⦄, 0 ≤ a → ∃ b : F, 0 ≤ b ∧
        (⋃ T ∈ ℱ, (T : E → F) '' Set.Icc (-a) a) ⊆ Set.Icc (-b) b := by
  rw [ContinuousLinearMap.isCollectivelyOrderBounded_iff]
  constructor
  · intro h a _
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := h (-a) a
    let b : F := |c| ⊔ |d|
    refine ⟨b, (abs_nonneg c).trans le_sup_left, fun y hy ↦ ?_⟩
    exact ⟨((neg_le_neg le_sup_left).trans (neg_le.mp (neg_le_abs c))).trans (hc hy),
      (hd hy).trans ((le_abs_self d).trans le_sup_right)⟩
  · intro h a₁ a₂
    let a : E := |a₁| ⊔ |a₂|
    obtain ⟨b, _, hb⟩ := h ((abs_nonneg a₁).trans le_sup_left : 0 ≤ a)
    have hsub : (⋃ T ∈ ℱ, (T : E → F) '' Set.Icc a₁ a₂) ⊆ Set.Icc (-b) b := by
      intro y hy
      obtain ⟨T, hT, x, hx, rfl⟩ := mem_iUnion₂.mp hy
      exact hb (mem_biUnion hT ⟨x,
        ⟨((neg_le_neg le_sup_left).trans (neg_le.mp (neg_le_abs a₁))).trans hx.1,
          hx.2.trans ((le_abs_self a₂).trans le_sup_right)⟩, rfl⟩)
    exact ⟨⟨-b, fun _ hy ↦ (hsub hy).1⟩, ⟨b, fun _ hy ↦ (hsub hy).2⟩⟩

/-- **Definition 4.1(h)**: a norm-bounded family `ℱ` is collectively almost Dunford–Pettis iff
`sup_{T ∈ ℱ} ‖T (x n)‖ → 0` for every disjoint weakly null sequence `(x n)` in `E`. -/
theorem isCollectivelyAlmostDunfordPettis_iff_paper {E Y : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ℱ : Set (E →L[ℝ] Y)} (hℱ : Bornology.IsBounded ℱ) :
    ContinuousLinearMap.IsCollectivelyAlmostDunfordPettis ℱ ↔
      ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ sSup ((fun T : E →L[ℝ] Y ↦ ‖T (x n)‖) '' ℱ)) atTop (𝓝 0) := by
  rw [ContinuousLinearMap.isCollectivelyAlmostDunfordPettis_iff]
  exact forall₃_congr fun x _ _ ↦ (tendsto_sSup_norm_iff_eventually hℱ x).symm

end Definition4_1

/-! ### 2. Example 4.2: Collectively Limited Family of Compact Operators Not Collectively Compact -/

section Example4_2

/-- The diagonal rank-1 operator `Tₙ : ℓ² → ℓ^∞` mapping `x ↦ xₙ • eₙ`. -/
noncomputable def l2ToLinftyDiagOp (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] (ℕ →ᵇ ℝ) :=
  (c0ToLinfty.comp (ZeroAtInftyContinuousMap.singleCLM ℝ n)).comp
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n)

/-- Pointwise coordinate evaluation of `l2ToLinftyDiagOp n x` at `k : ℕ`. -/
theorem l2ToLinftyDiagOp_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    l2ToLinftyDiagOp n x k = if k = n then x n else 0 := by
  dsimp only [l2ToLinftyDiagOp]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, lp.evalCLM_apply,
    ZeroAtInftyContinuousMap.singleCLM_apply, c0ToLinfty_apply]
  exact ZeroAtInftyContinuousMap.single_apply (i := n) (j := k) (b := x n)

/-- Vector identity `l2ToLinftyDiagOp n x = (x n) • eₙ`. -/
theorem l2ToLinftyDiagOp_eq_smul (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2ToLinftyDiagOp n x = (x n) • (ZeroAtInftyContinuousMap.single n (1 : ℝ)).toBCF := by
  ext k
  rw [l2ToLinftyDiagOp_apply, smul_apply, smul_eq_mul]
  change _ = x n * (ZeroAtInftyContinuousMap.single n (1 : ℝ) k)
  rw [ZeroAtInftyContinuousMap.single_apply]
  split_ifs <;> simp

/-- **Example 4.2(i)**: each `l2ToLinftyDiagOp n` is a compact (rank `≤ 1`) operator. -/
theorem l2ToLinftyDiagOp_isCompactOperator (n : ℕ) :
    IsCompactOperator (l2ToLinftyDiagOp n) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (l2ToLinftyDiagOp n : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] (ℕ →ᵇ ℝ)) one_pos).mpr ?_
  let eₙ : ℕ →ᵇ ℝ := (ZeroAtInftyContinuousMap.single n (1 : ℝ)).toBCF
  have hK : IsCompact ((fun t : ℝ ↦ t • eₙ) '' Metric.closedBall (0 : ℝ) 1) :=
    (isCompact_closedBall (0 : ℝ) 1).image (continuous_id.smul continuous_const)
  have hsub : (l2ToLinftyDiagOp n : lp (fun _ : ℕ ↦ ℝ) 2 → (ℕ →ᵇ ℝ)) ''
      Metric.closedBall 0 1 ⊆ (fun t : ℝ ↦ t • eₙ) '' Metric.closedBall (0 : ℝ) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x n, mem_closedBall_zero_iff.mpr ?_, (l2ToLinftyDiagOp_eq_smul n x).symm⟩
    exact (lp.norm_apply_le_norm (by norm_num) x n).trans (mem_closedBall_zero_iff.mp hx)
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)

/-- **Example 4.2(ii)**: `Set.range l2ToLinftyDiagOp` is not collectively compact, as its unit-ball
image contains the standard unit sequence `(eₙ)` with pairwise distance `1`. -/
theorem not_isCollectivelyCompact_range_l2ToLinftyDiagOp :
    ¬ ContinuousLinearMap.IsCollectivelyCompact (Set.range l2ToLinftyDiagOp) := by
  intro hcpt
  rw [ContinuousLinearMap.isCollectivelyCompact_iff, Metric.totallyBounded_iff] at hcpt
  obtain ⟨t, htfin, htcov⟩ := hcpt (1 / 2) (by positivity)
  have hmem : ∀ n : ℕ, ∃ y ∈ t,
      (ZeroAtInftyContinuousMap.single n (1 : ℝ)).toBCF ∈ Metric.ball y (1 / 2) := fun n ↦ by
    let uₙ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 n (1 : ℝ)
    have huₙ : uₙ ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
      rw [mem_closedBall_zero_iff]
      dsimp only [uₙ]
      rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) n (1 : ℝ),
        norm_one]
    have himg : (ZeroAtInftyContinuousMap.single n (1 : ℝ)).toBCF ∈
        ⋃ T ∈ Set.range l2ToLinftyDiagOp,
          (T : lp (fun _ : ℕ ↦ ℝ) 2 → (ℕ →ᵇ ℝ)) '' Metric.closedBall 0 1 := by
      refine mem_biUnion (mem_range_self n) ⟨uₙ, huₙ, ?_⟩
      ext k
      rw [l2ToLinftyDiagOp_apply]
      change (if k = n then (lp.single 2 n (1 : ℝ) : ℕ → ℝ) n else 0) =
        ZeroAtInftyContinuousMap.single n (1 : ℝ) k
      rw [lp.single_apply_self, ZeroAtInftyContinuousMap.single_apply]
    simpa only [mem_iUnion, exists_prop] using htcov himg
  choose c hc_mem hc_ball using hmem
  have : Finite ↥t := htfin
  obtain ⟨n, m, hnm, hce⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (⟨c k, hc_mem k⟩ : ↥t))
  have hc_eq : c n = c m := congrArg Subtype.val hce
  have hdist_lt : dist (ZeroAtInftyContinuousMap.single n (1 : ℝ)).toBCF
      (ZeroAtInftyContinuousMap.single m (1 : ℝ)).toBCF < 1 := by
    have hd1 : dist (ZeroAtInftyContinuousMap.single n (1 : ℝ)).toBCF (c n) < 1 / 2 :=
      mem_ball.mp (hc_ball n)
    have hd2 : dist (c n) (ZeroAtInftyContinuousMap.single m (1 : ℝ)).toBCF < 1 / 2 := by
      rw [hc_eq, dist_comm]; exact mem_ball.mp (hc_ball m)
    linarith [dist_triangle (ZeroAtInftyContinuousMap.single n (1 : ℝ)).toBCF (c n)
      (ZeroAtInftyContinuousMap.single m (1 : ℝ)).toBCF]
  have hdist_ge : (1 : ℝ) ≤ dist (ZeroAtInftyContinuousMap.single n (1 : ℝ)).toBCF
      (ZeroAtInftyContinuousMap.single m (1 : ℝ)).toBCF := by
    rw [dist_eq_norm]
    have hpt := ((ZeroAtInftyContinuousMap.single n (1 : ℝ)).toBCF -
      (ZeroAtInftyContinuousMap.single m (1 : ℝ)).toBCF).norm_coe_le_norm n
    have hval : ((ZeroAtInftyContinuousMap.single n (1 : ℝ)).toBCF -
        (ZeroAtInftyContinuousMap.single m (1 : ℝ)).toBCF) n = 1 := by
      change (ZeroAtInftyContinuousMap.single n (1 : ℝ) n) -
        (ZeroAtInftyContinuousMap.single m (1 : ℝ) n) = 1
      rw [ZeroAtInftyContinuousMap.single_apply, ZeroAtInftyContinuousMap.single_apply,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hnm h).elim), sub_zero]
    rwa [hval, norm_one] at hpt
  linarith

/-- **Example 4.2(iii)**: `Set.range l2ToLinftyDiagOp` is collectively limited by Phillips's lemma,
since the pooled unit-ball image lies inside `c0ToLinfty '' Metric.closedBall (0 : C₀(ℕ, ℝ)) 1`. -/
theorem isCollectivelyLimited_range_l2ToLinftyDiagOp :
    ContinuousLinearMap.IsCollectivelyLimited (Set.range l2ToLinftyDiagOp) := by
  rw [ContinuousLinearMap.isCollectivelyLimited_iff]
  refine isLimitedOperator_c0ToLinfty.subset fun y hy ↦ ?_
  obtain ⟨_, ⟨n, rfl⟩, x, hx, rfl⟩ := mem_iUnion₂.mp hy
  refine ⟨ZeroAtInftyContinuousMap.single n (x n), mem_closedBall_zero_iff.mpr ?_, ?_⟩
  · rw [ZeroAtInftyContinuousMap.norm_single]
    exact (lp.norm_apply_le_norm (by norm_num) x n).trans (mem_closedBall_zero_iff.mp hx)
  · ext k
    rw [c0ToLinfty_apply, l2ToLinftyDiagOp_apply]
    exact ZeroAtInftyContinuousMap.single_apply (i := n) (j := k) (b := x n)

end Example4_2

/-! ### 3. Proposition 4.3: Post-Composition Preserving Collective Classes -/

section Proposition4_3

private lemma biUnion_image_closedBall_subset_closedBall {X F : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {ℱ : Set (X →L[ℝ] F)} {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ T ∈ ℱ, ‖T‖ ≤ R) :
    (⋃ T ∈ ℱ, (T : X → F) '' Metric.closedBall 0 1) ⊆ Metric.closedBall 0 R := by
  intro y hy
  obtain ⟨T, hT, x, hx, rfl⟩ := mem_iUnion₂.mp hy
  rw [mem_closedBall_zero_iff] at hx ⊢
  exact (T.le_opNorm x).trans ((mul_le_mul (hR T hT) hx (norm_nonneg x) hR0).trans_eq (mul_one R))

private lemma biUnion_comp_image_closedBall_subset_smul {X F G : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G] {ℱ : Set (X →L[ℝ] F)} (S : F →L[ℝ] G) {R : ℝ}
    (hR0 : 0 < R) (hR : ∀ T ∈ ℱ, ‖T‖ ≤ R) :
    (⋃ U ∈ ((fun T : X →L[ℝ] F ↦ S.comp T) '' ℱ), (U : X → G) '' Metric.closedBall 0 1) ⊆
      (R • ·) '' ((S : F → G) '' Metric.closedBall 0 1) := by
  intro y hy
  obtain ⟨_, ⟨T, hT, rfl⟩, x, hx, rfl⟩ := mem_iUnion₂.mp hy
  refine ⟨S (R⁻¹ • T x), ⟨R⁻¹ • T x, mem_closedBall_zero_iff.mpr ?_, rfl⟩, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR0)]
    have hTx : ‖T x‖ ≤ R := (T.le_opNorm x).trans
      ((mul_le_mul (hR T hT) (mem_closedBall_zero_iff.mp hx) (norm_nonneg x) hR0.le).trans_eq
        (mul_one R))
    exact (mul_le_mul_of_nonneg_left hTx (inv_nonneg.mpr hR0.le)).trans_eq (inv_mul_cancel₀ hR0.ne')
  · change R • S (R⁻¹ • T x) = S (T x)
    rw [map_smul, smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]

/-- **Proposition 4.3(i)**: post-composing a norm-bounded family `ℱ` by a compact operator `S`
produces a collectively compact family. -/
theorem isCollectivelyCompact_comp_of_isCompactOperator {X F G : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G] {ℱ : Set (X →L[ℝ] F)}
    (hℱ : Bornology.IsBounded ℱ) {S : F →L[ℝ] G} (hS : IsCompactOperator S) :
    ContinuousLinearMap.IsCollectivelyCompact ((fun T : X →L[ℝ] F ↦ S.comp T) '' ℱ) := by
  rw [ContinuousLinearMap.isCollectivelyCompact_iff]
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hℱ
  let R : ℝ := max C 0
  refine (hS.totallyBounded_image_closedBall R).subset fun y hy ↦ ?_
  obtain ⟨_, ⟨T, hT, rfl⟩, x, hx, rfl⟩ := mem_iUnion₂.mp hy
  refine ⟨T x, ?_, rfl⟩
  exact biUnion_image_closedBall_subset_closedBall (le_max_right C 0)
    (fun T hT ↦ (hC T hT).trans (le_max_left C 0)) (mem_biUnion hT ⟨x, hx, rfl⟩)

/-- **Proposition 4.3(ii)**: post-composing a norm-bounded family `ℱ` by a weakly compact operator
`S` produces a collectively weakly compact family. -/
theorem isCollectivelyWeaklyCompact_comp_of_isWeaklyCompact {X F G : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {ℱ : Set (X →L[ℝ] F)}
    (hℱ : Bornology.IsBounded ℱ) {S : F →L[ℝ] G} (hS : S.IsWeaklyCompact) :
    ContinuousLinearMap.IsCollectivelyWeaklyCompact ((fun T : X →L[ℝ] F ↦ S.comp T) '' ℱ) := by
  rw [ContinuousLinearMap.isCollectivelyWeaklyCompact_iff]
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hℱ
  have hsub_union : (⋃ U ∈ ((fun T : X →L[ℝ] F ↦ S.comp T) '' ℱ),
      (U : X → G) '' Metric.closedBall 0 1) ⊆
      (S : F → G) '' (⋃ T ∈ ℱ, (T : X → F) '' Metric.closedBall 0 1) := by
    intro y hy
    obtain ⟨_, ⟨T, hT, rfl⟩, x, hx, rfl⟩ := mem_iUnion₂.mp hy
    exact ⟨T x, mem_biUnion hT ⟨x, hx, rfl⟩, rfl⟩
  have hbdd_set : Bornology.IsBounded (⋃ T ∈ ℱ, (T : X → F) '' Metric.closedBall 0 1) :=
    isBounded_closedBall.subset (biUnion_image_closedBall_subset_closedBall (le_max_right C 0)
      fun T hT ↦ (hC T hT).trans (le_max_left C 0))
  exact (hS.isCompact_closure_image hbdd_set).of_isClosed_subset isClosed_closure
    (closure_mono (image_mono hsub_union))

/-- **Proposition 4.3(iii)**: post-composing a norm-bounded family `ℱ` by a limited operator `S`
produces a collectively limited family. -/
theorem isCollectivelyLimited_comp_of_isLimitedOperator {X F G : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G] {ℱ : Set (X →L[ℝ] F)}
    (hℱ : Bornology.IsBounded ℱ) {S : F →L[ℝ] G} (hS : S.IsLimitedOperator) :
    ContinuousLinearMap.IsCollectivelyLimited ((fun T : X →L[ℝ] F ↦ S.comp T) '' ℱ) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hℱ
  let R : ℝ := max C 1
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hlim_smul : IsLimitedSet ((R • ContinuousLinearMap.id ℝ G) ''
      ((S : F → G) '' Metric.closedBall 0 1)) :=
    (ContinuousLinearMap.isLimitedOperator_iff.mp hS).image (R • ContinuousLinearMap.id ℝ G)
  exact hlim_smul.subset (biUnion_comp_image_closedBall_subset_smul S hR0
    fun T hT ↦ (hC T hT).trans (le_max_left C 1))

/-- **Proposition 4.3(iv)**: post-composing a norm-bounded family `ℱ` by an almost limited operator
`S` produces a collectively almost limited family. -/
theorem isCollectivelyAlmostLimited_comp_of_isAlmostLimitedOperator {X F G : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G] [IsOrderedAddMonoid G] [PosSMulMono ℝ G]
    [HasSolidNorm G] {ℱ : Set (X →L[ℝ] F)} (hℱ : Bornology.IsBounded ℱ) {S : F →L[ℝ] G}
    (hS : S.IsAlmostLimitedOperator) :
    ContinuousLinearMap.IsCollectivelyAlmostLimited ((fun T : X →L[ℝ] F ↦ S.comp T) '' ℱ) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hℱ
  let R : ℝ := max C 1
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hal_smul : IsAlmostLimitedSet (R • ((S : F → G) '' Metric.closedBall 0 1)) :=
    (ContinuousLinearMap.isAlmostLimitedOperator_iff.mp hS).smul R
  exact hal_smul.subset (biUnion_comp_image_closedBall_subset_smul S hR0
    fun T hT ↦ (hC T hT).trans (le_max_left C 1))

/-- **Proposition 4.3(v)**: post-composing a norm-bounded family `ℱ` by an L-weakly compact
operator `S` produces a collectively L-weakly compact family. -/
theorem isCollectivelyLWeaklyCompact_comp_of_isLWeaklyCompactOperator {X F G : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G] [IsOrderedAddMonoid G] [PosSMulMono ℝ G]
    {ℱ : Set (X →L[ℝ] F)} (hℱ : Bornology.IsBounded ℱ) {S : F →L[ℝ] G}
    (hS : S.IsLWeaklyCompactOperator) :
    ContinuousLinearMap.IsCollectivelyLWeaklyCompact ((fun T : X →L[ℝ] F ↦ S.comp T) '' ℱ) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hℱ
  let R : ℝ := max C 1
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hLwc_smul : IsLWeaklyCompactSet ((R • ·) '' ((S : F → G) '' Metric.closedBall 0 1)) := by
    have hbdd_smul :
        Bornology.IsBounded ((R • ·) '' ((S : F → G) '' Metric.closedBall 0 1)) := by
      obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
        (ContinuousLinearMap.isLWeaklyCompactOperator_iff.mp hS).isBounded
      refine isBounded_iff_forall_norm_le.mpr ⟨R * max B 0, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0]
      exact mul_le_mul_of_nonneg_left ((hB y hy).trans (le_max_left B 0)) hR0.le
    refine ⟨hbdd_smul, fun d hd hdisj ↦ ?_⟩
    let d' : ℕ → G := fun n ↦ R⁻¹ • d n
    have hd'_mem (n : ℕ) : d' n ∈ solidHull ((S : F → G) '' Metric.closedBall 0 1) := by
      obtain ⟨_, ⟨z, hz, rfl⟩, hdz⟩ := hd n
      refine ⟨z, hz, ?_⟩
      dsimp [d']
      rw [abs_smul_real, abs_of_pos (inv_pos.mpr hR0)]
      have hle := smul_le_smul_of_nonneg_left hdz (inv_nonneg.mpr hR0.le)
      rwa [abs_smul_real, abs_of_pos hR0, inv_smul_smul₀ hR0.ne'] at hle
    have hd'_disj : IsDisjointSeq d' := fun m n hmn ↦ by
      dsimp [d']
      rw [abs_smul_real, abs_smul_real, abs_of_pos (inv_pos.mpr hR0)]
      have hmap := ((OrderIso.smulRight (β := G) (inv_pos.mpr hR0)).map_inf |d m| |d n|).symm
      simpa only [OrderIso.smulRight_apply, hdisj hmn, smul_zero] using hmap
    have heq (n : ℕ) : ‖d n‖ = R * ‖d' n‖ := by
      dsimp [d']
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR0),
        mul_inv_cancel_left₀ hR0.ne']
    simpa [heq] using
      ((ContinuousLinearMap.isLWeaklyCompactOperator_iff.mp hS).2 d' hd'_mem hd'_disj).const_mul R
  exact hLwc_smul.subset (biUnion_comp_image_closedBall_subset_smul S hR0
    fun T hT ↦ (hC T hT).trans (le_max_left C 1))

/-- **Proposition 4.3(vi) (repaired statement)**: post-composing a collectively semi-compact
family `ℱ` by an AM-compact operator `S` into a Banach space `G` produces a collectively
compact family. (The unrepaired claim assuming `S.IsLWeaklyCompactOperator` is false; see
`not_forall_isCollectivelyCompact_of_isCollectivelySemiCompact_comp_isLWeaklyCompact`.) -/
theorem isCollectivelyCompact_comp_of_isCollectivelySemiCompact_of_isAMCompactOperator
    {X F G : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [SeminormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {ℱ : Set (X →L[ℝ] F)} (hℱ : ContinuousLinearMap.IsCollectivelySemiCompact ℱ)
    {S : F →L[ℝ] G} (hS : S.IsAMCompactOperator) :
    ContinuousLinearMap.IsCollectivelyCompact ((fun T : X →L[ℝ] F ↦ S.comp T) '' ℱ) := by
  rw [ContinuousLinearMap.isCollectivelyCompact_iff]
  have hcpt : IsCompact (closure (⋃ U ∈ ((fun T : X →L[ℝ] F ↦ S.comp T) '' ℱ),
      (U : X → G) '' Metric.closedBall 0 1)) := by
    refine isCompact_closure_of_forall_subset_add_closedBall fun ε hε ↦ ?_
    obtain ⟨u, _, hu⟩ :=
      ContinuousLinearMap.isCollectivelySemiCompact_iff.mp hℱ (ε / (‖S‖ + 1)) (by positivity)
    refine ⟨(S : F → G) '' Set.Icc (-u) u, hS (-u) u, fun y hy ↦ ?_⟩
    obtain ⟨_, ⟨T, hT, rfl⟩, x, hx, rfl⟩ := mem_iUnion₂.mp hy
    obtain ⟨z, hz, w, hw, hTx⟩ := hu (mem_biUnion hT ⟨x, hx, rfl⟩)
    refine ⟨S z, ⟨z, hz, rfl⟩, S w, mem_closedBall_zero_iff.mpr ?_, ?_⟩
    · have hw_le : ‖w‖ ≤ ε / (‖S‖ + 1) := mem_closedBall_zero_iff.mp hw
      calc ‖S w‖ ≤ ‖S‖ * ‖w‖ := S.le_opNorm w
        _ ≤ ‖S‖ * (ε / (‖S‖ + 1)) := mul_le_mul_of_nonneg_left hw_le (norm_nonneg S)
        _ = (‖S‖ / (‖S‖ + 1)) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
            ((div_le_one (by positivity)).mpr (by linarith)) hε.le
        _ = ε := one_mul ε
    · change S z + S w = S (T x)
      rw [← map_add]
      exact congrArg S hTx
  exact hcpt.totallyBounded.subset subset_closure

/-- **Erratum refutation for Proposition 4.3(vi)**: the unguarded claim that composing a
collectively semi-compact family `ℱ` with an L-weakly compact operator `S` yields a collectively
compact family is false (witnessed by `exists_counterexample_prop_4_3_vi`). -/
theorem not_forall_isCollectivelyCompact_of_isCollectivelySemiCompact_comp_isLWeaklyCompact :
    ¬ (∀ (E F G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
      [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
      [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
      [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G] [IsOrderedAddMonoid G]
      [PosSMulMono ℝ G] [HasSolidNorm G] [CompleteSpace G]
      (ℱ : Set (E →L[ℝ] F)) (S : F →L[ℝ] G),
      Bornology.IsBounded ℱ → ContinuousLinearMap.IsCollectivelySemiCompact ℱ →
        S.IsLWeaklyCompactOperator →
        ContinuousLinearMap.IsCollectivelyCompact ((fun T ↦ S.comp T) '' ℱ)) := by
  intro hall
  obtain ⟨E, F, G, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ℱ, S,
    hbdd, hsc, hlwc, hnot⟩ := exists_counterexample_prop_4_3_vi
  exact hnot (hall E F G ℱ S hbdd hsc hlwc)

/-- **Proposition 4.3(vii)**: post-composing a collectively semi-compact family `ℱ` by an
order-weakly compact operator `S` into a Banach space `G` produces a collectively weakly compact
family. -/
theorem isCollectivelyWeaklyCompact_comp_of_isCollectivelySemiCompact_of_orderWeaklyCompact
    {X F G : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {ℱ : Set (X →L[ℝ] F)} (hℱ : ContinuousLinearMap.IsCollectivelySemiCompact ℱ)
    {S : F →L[ℝ] G} (hS : S.IsOrderWeaklyCompactOperator) :
    ContinuousLinearMap.IsCollectivelyWeaklyCompact ((fun T : X →L[ℝ] F ↦ S.comp T) '' ℱ) := by
  rw [ContinuousLinearMap.isCollectivelyWeaklyCompact_iff]
  refine isCompact_closure_toWeakSpace_of_forall_subset_add_closedBall fun ε hε ↦ ?_
  obtain ⟨u, _, hu⟩ :=
    ContinuousLinearMap.isCollectivelySemiCompact_iff.mp hℱ (ε / (‖S‖ + 1)) (by positivity)
  refine ⟨(S : F → G) '' Set.Icc (-u) u, hS (-u) u, fun y hy ↦ ?_⟩
  obtain ⟨_, ⟨T, hT, rfl⟩, x, hx, rfl⟩ := mem_iUnion₂.mp hy
  obtain ⟨z, hz, w, hw, hTx⟩ := hu (mem_biUnion hT ⟨x, hx, rfl⟩)
  refine ⟨S z, ⟨z, hz, rfl⟩, S w, mem_closedBall_zero_iff.mpr ?_, ?_⟩
  · have hw_le : ‖w‖ ≤ ε / (‖S‖ + 1) := mem_closedBall_zero_iff.mp hw
    calc ‖S w‖ ≤ ‖S‖ * ‖w‖ := S.le_opNorm w
      _ ≤ ‖S‖ * (ε / (‖S‖ + 1)) := mul_le_mul_of_nonneg_left hw_le (norm_nonneg S)
      _ = (‖S‖ / (‖S‖ + 1)) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) hε.le
      _ = ε := one_mul ε
  · change S z + S w = S (T x)
    rw [← map_add]
    exact congrArg S hTx

end Proposition4_3

/-! ### 4. Proposition 4.4: Collectively Semi-Compact Codomain Bridges -/

section Proposition4_4

/-- **Proposition 4.4(i)**: if `F` has order-continuous norm, every collectively semi-compact
family `ℱ ⊆ X →L[ℝ] F` is collectively weakly compact. -/
theorem isCollectivelyWeaklyCompact_of_isCollectivelySemiCompact_of_hasOrderContinuousNorm
    {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    [HasOrderContinuousNorm F] [CompleteSpace F] {ℱ : Set (X →L[ℝ] F)}
    (hℱ : ContinuousLinearMap.IsCollectivelySemiCompact ℱ) :
    ContinuousLinearMap.IsCollectivelyWeaklyCompact ℱ :=
  hℱ.isCollectivelyWeaklyCompact_of_hasOrderContinuousNorm

/-- **Proposition 4.4(ii)**: if `F` has order-continuous norm, every collectively semi-compact
family `ℱ ⊆ X →L[ℝ] F` is collectively L-weakly compact. -/
theorem isCollectivelyLWeaklyCompact_of_isCollectivelySemiCompact_of_hasOrderContinuousNorm
    {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    [HasOrderContinuousNorm F] [CompleteSpace F] {ℱ : Set (X →L[ℝ] F)}
    (hℱ : ContinuousLinearMap.IsCollectivelySemiCompact ℱ) :
    ContinuousLinearMap.IsCollectivelyLWeaklyCompact ℱ :=
  isLWeaklyCompactSet_iff_isAlmostOrderBoundedSet.mpr hℱ

/-- **Proposition 4.4(iii)**: if `F` is a discrete Banach lattice with order-continuous norm,
every collectively semi-compact family `ℱ ⊆ X →L[ℝ] F` is collectively compact. -/
theorem isCollectivelyCompact_of_isCollectivelySemiCompact_of_isDiscreteBanachLattice
    {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    [IsDiscreteBanachLattice F] [HasOrderContinuousNorm F] [CompleteSpace F]
    {ℱ : Set (X →L[ℝ] F)} (hℱ : ContinuousLinearMap.IsCollectivelySemiCompact ℱ) :
    ContinuousLinearMap.IsCollectivelyCompact ℱ := by
  rw [ContinuousLinearMap.isCollectivelyCompact_iff]
  refine totallyBounded_of_forall_subset_add_closedBall fun ε hε ↦ ?_
  obtain ⟨u, _, hu⟩ := ContinuousLinearMap.isCollectivelySemiCompact_iff.mp hℱ ε hε
  exact ⟨Set.Icc (-u) u,
    (isCompact_Icc_of_isDiscreteBanachLattice_of_hasOrderContinuousNorm (-u) u).totallyBounded, hu⟩

/-- **Proposition 4.4(iv)**: if `F` has limited order intervals, every collectively semi-compact
family `ℱ ⊆ X →L[ℝ] F` is collectively limited. -/
theorem isCollectivelyLimited_of_isCollectivelySemiCompact_of_hasLimitedOrderIntervals
    {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [HasLimitedOrderIntervals F]
    [CompleteSpace F] {ℱ : Set (X →L[ℝ] F)}
    (hℱ : ContinuousLinearMap.IsCollectivelySemiCompact ℱ) :
    ContinuousLinearMap.IsCollectivelyLimited ℱ := by
  rw [ContinuousLinearMap.isCollectivelyLimited_iff]
  refine isLimitedSet_of_forall_subset_add_closedBall fun ε hε ↦ ?_
  obtain ⟨u, _, hu⟩ := ContinuousLinearMap.isCollectivelySemiCompact_iff.mp hℱ ε hε
  exact ⟨Set.Icc (-u) u, HasLimitedOrderIntervals.isLimitedSet_Icc (-u) u, hu⟩

end Proposition4_4

/-! ### 5. Theorem 4.5 & Corollary 4.6 -/

section Theorem4_5AndCorollary4_6

/-- **Theorem 4.5** (pointwise form): if `ℱ : Set (E →L[ℝ] Y)` is norm-bounded
and collectively M-weakly compact, then for every `ε > 0` there exists `0 ≤ u` in `E` such that
`‖T ((|x| - u)⁺)‖ ≤ ε` for all `x ∈ Metric.closedBall 0 1` and all `T ∈ ℱ`. -/
theorem exists_pos_forall_norm_posPart_le_of_isCollectivelyMWeaklyCompact {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E] [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] {ℱ : Set (E →L[ℝ] Y)} (hℱ_bdd : Bornology.IsBounded ℱ)
    (hℱ_mwc : ContinuousLinearMap.IsCollectivelyMWeaklyCompact ℱ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E, 0 ≤ u ∧ ∀ x ∈ Metric.closedBall (0 : E) 1, ∀ T ∈ ℱ, ‖T ((|x| - u)⁺)‖ ≤ ε :=
  ContinuousLinearMap.exists_pos_sup_norm_posPart_le_of_isCollectivelyMWeaklyCompact
    hℱ_bdd hℱ_mwc hε

/-- **Theorem 4.5** (supremum form): under the hypotheses of Theorem 4.5,
`sup_{T ∈ ℱ} ‖T ((|x| - u)⁺)‖ ≤ ε` for all `x ∈ Metric.closedBall 0 1`. -/
theorem exists_pos_sSup_norm_posPart_le_of_isCollectivelyMWeaklyCompact {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E] [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] {ℱ : Set (E →L[ℝ] Y)} (hℱ_bdd : Bornology.IsBounded ℱ)
    (hℱ_mwc : ContinuousLinearMap.IsCollectivelyMWeaklyCompact ℱ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E, 0 ≤ u ∧ ∀ x ∈ Metric.closedBall (0 : E) 1,
      sSup ((fun T : E →L[ℝ] Y ↦ ‖T ((|x| - u)⁺)‖) '' ℱ) ≤ ε := by
  obtain ⟨u, hu0, hu⟩ :=
    exists_pos_forall_norm_posPart_le_of_isCollectivelyMWeaklyCompact hℱ_bdd hℱ_mwc hε
  refine ⟨u, hu0, fun x hx ↦ ?_⟩
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simpa using hε.le
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨T, hT, rfl⟩
    exact hu x hx T hT

/-- **Corollary 4.6**: every collectively order-bounded and
collectively M-weakly compact family `ℱ ⊆ E →L[ℝ] F` is collectively semi-compact. -/
theorem isCollectivelySemiCompact_of_isCollectivelyOrderBounded_of_isCollectivelyMWeaklyCompact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]
    {ℱ : Set (E →L[ℝ] F)} (hOB : ContinuousLinearMap.IsCollectivelyOrderBounded ℱ)
    (hMwc : ContinuousLinearMap.IsCollectivelyMWeaklyCompact ℱ) :
    ContinuousLinearMap.IsCollectivelySemiCompact ℱ :=
  hMwc.isCollectivelySemiCompact hOB

end Theorem4_5AndCorollary4_6

/-! ### 6. Example 4.7 & Proposition 4.8 -/

section Example4_7AndProposition4_8

private lemma abs_apply_le_of_nonneg_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] {S T : E →L[ℝ] F} (hS0 : ∀ x : E, 0 ≤ x → 0 ≤ S x)
    (hST : ∀ x : E, 0 ≤ x → S x ≤ T x) (x : E) : |S x| ≤ T |x| := by
  have hSp : 0 ≤ S x⁺ := hS0 x⁺ (posPart_nonneg x)
  have hSn : 0 ≤ S x⁻ := hS0 x⁻ (negPart_nonneg x)
  have hSx : S x = S x⁺ - S x⁻ := by rw [← map_sub, posPart_sub_negPart]
  have hSabs : S |x| = S x⁺ + S x⁻ := by rw [← posPart_add_negPart x, map_add]
  have habs_S : |S x| ≤ S |x| := by
    rw [hSx, hSabs, abs]
    exact sup_le (sub_le_self _ hSn |>.trans (le_add_of_nonneg_right hSn))
      (by rw [neg_sub]; exact (sub_le_self _ hSp).trans (le_add_of_nonneg_left hSp))
  exact habs_S.trans (hST |x| (abs_nonneg x))

/-- **Example 4.7** (operator-norm boundedness): every operator order interval `[0, T]` is
norm-bounded by `‖T‖`. -/
theorem isBounded_operatorInterval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F] (T : E →L[ℝ] F) :
    Bornology.IsBounded
      {S : E →L[ℝ] F | (∀ x, 0 ≤ x → 0 ≤ S x) ∧ (∀ x, 0 ≤ x → S x ≤ T x)} := by
  refine isBounded_iff_forall_norm_le.mpr ⟨‖T‖, fun S hS ↦ ?_⟩
  refine S.opNorm_le_bound (norm_nonneg T) fun x ↦ ?_
  have hle : |S x| ≤ |T (|x|)| := (abs_apply_le_of_nonneg_le hS.1 hS.2 x).trans (le_abs_self _)
  exact (HasSolidNorm.solid hle).trans ((T.le_opNorm |x|).trans_eq (by rw [norm_abs_eq_norm]))

/-- **Example 4.7** (collective order-boundedness): every operator order interval `[0, T]` is
collectively order-bounded. -/
theorem isCollectivelyOrderBounded_operatorInterval {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    {T : E →L[ℝ] F} (hT_pos : ∀ x : E, 0 ≤ x → 0 ≤ T x) :
    ContinuousLinearMap.IsCollectivelyOrderBounded
      {S : E →L[ℝ] F | (∀ x, 0 ≤ x → 0 ≤ S x) ∧ (∀ x, 0 ≤ x → S x ≤ T x)} := by
  rw [isCollectivelyOrderBounded_iff_paper]
  refine fun a ha ↦ ⟨T a, hT_pos a ha, fun y hy ↦ ?_⟩
  obtain ⟨S, hS, x, hx, rfl⟩ := mem_iUnion₂.mp hy
  have hx_abs : |x| ≤ a := sup_le hx.2 (neg_le.mp hx.1)
  have hmono : T |x| ≤ T a := by
    have := hT_pos (a - |x|) (sub_nonneg.mpr hx_abs)
    rwa [map_sub, sub_nonneg] at this
  have hle : |S x| ≤ T a := (abs_apply_le_of_nonneg_le hS.1 hS.2 x).trans hmono
  exact ⟨neg_le.mp ((neg_le_abs _).trans hle), (le_abs_self _).trans hle⟩

/-- **Example 4.7**: if `T : E →L[ℝ] F` is positive and almost
Dunford–Pettis, then the operator order interval `[0, T]` is collectively almost
Dunford–Pettis. -/
theorem isCollectivelyAlmostDunfordPettis_operatorInterval {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [HasSolidNorm F] {T : E →L[ℝ] F}
    (hT_pos : ∀ x : E, 0 ≤ x → 0 ≤ T x) (hT_aDP : T.IsAlmostDunfordPettisOperator) :
    ContinuousLinearMap.IsCollectivelyAlmostDunfordPettis
      {S : E →L[ℝ] F | (∀ x, 0 ≤ x → 0 ≤ S x) ∧ (∀ x, 0 ≤ x → S x ≤ T x)} := by
  intro x hx_disj hx_wk ε hε
  have habs_wk : Tendsto (fun n ↦ toWeakSpace ℝ E |x n|) atTop (𝓝 0) :=
    tendsto_toWeakSpace_abs_of_isDisjointSeq_tendsto_toWeakSpace hx_disj hx_wk
  have hT_lim : Tendsto (fun n ↦ ‖T |x n|‖) atTop (𝓝 0) :=
    hT_aDP hx_disj.abs habs_wk
  filter_upwards [(Metric.tendsto_nhds.mp hT_lim) ε hε] with n hn S hS
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn
  have hle : |S (x n)| ≤ |T (|x n|)| :=
    (abs_apply_le_of_nonneg_le hS.1 hS.2 (x n)).trans
      (le_of_eq (abs_of_nonneg (hT_pos |x n| (abs_nonneg _))).symm)
  exact (HasSolidNorm.solid hle).trans hn.le

/-- **Proposition 4.8**: if `OrderedDual E` is a KB-space, then
every collectively order-bounded and collectively almost Dunford–Pettis family `ℱ ⊆ E →L[ℝ] F`
is collectively semi-compact. -/
theorem isCollectivelySemiCompact_of_isCollectivelyOrderBounded_of_isCollectivelyAlmostDunfordPettis
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E] [IsKBSpace (OrderedDual E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [HasSolidNorm F] {ℱ : Set (E →L[ℝ] F)}
    (hOB : ContinuousLinearMap.IsCollectivelyOrderBounded ℱ)
    (hADP : ContinuousLinearMap.IsCollectivelyAlmostDunfordPettis ℱ) :
    ContinuousLinearMap.IsCollectivelySemiCompact ℱ := by
  have : HasOrderContinuousNorm (OrderedDual E) := IsKBSpace.hasOrderContinuousNorm
  have hMwc : ContinuousLinearMap.IsCollectivelyMWeaklyCompact ℱ := fun x hx_disj hx_bdd ↦
    hADP hx_disj
      (tendsto_toWeakSpace_of_isDisjointSeq_of_hasOrderContinuousNorm_orderedDual
        hx_bdd hx_disj)
  exact hMwc.isCollectivelySemiCompact hOB

end Example4_7AndProposition4_8

end Papers.arxiv_2402_09123

end
