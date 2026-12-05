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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered

import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Dual Positive Schur and Positive Grothendieck Properties on `C([0, 1], ℝ)`

This module equips `C(X, ℝ)` over a compact space with its pointwise Banach-lattice instances,
establishes the dual positive Schur and positive Grothendieck properties of
`C(Set.Icc (0 : ℝ) 1, ℝ)`, and constructs the disjoint weak*-null Rademacher-type dyadic dual
sequence `dyadicRademacherDual`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_09123.instIsOrderedAddMonoidContinuousMap`
- `Papers.arxiv_2402_09123.instPosSMulMonoContinuousMap`
- `Papers.arxiv_2402_09123.instHasSolidNormContinuousMap`
- `Papers.arxiv_2402_09123.norm_orderedDual_unitInterval_eq_apply_one`
- `Papers.arxiv_2402_09123.hasDualPositiveSchurProperty_continuousMap_unitInterval`
- `Papers.arxiv_2402_09123.hasPositiveGrothendieckProperty_continuousMap_unitInterval`
- `Papers.arxiv_2402_09123.dyadicRademacherDual`
- `Papers.arxiv_2402_09123.ofOrderedDual_dyadicRademacherDual_apply`
- `Papers.arxiv_2402_09123.norm_dyadicRademacherDual_le_one`
- `Papers.arxiv_2402_09123.isDisjointSeq_dyadicRademacherDual`
- `Papers.arxiv_2402_09123.isWeakStarNullSeq_dyadicRademacherDual`

## Source correspondence

- `Limited_aLimited_13feb2025_arX.tex`, Example 1.8:
  `C([0, 1], ℝ) ∈ (DPSP) ∩ (PGP)` and construction of the disjoint weak*-null dual sequence
  `dyadicRademacherDual`.
-/

public section

namespace Papers.arxiv_2402_09123

open BanachLattice Bornology Filter MeasureTheory Metric Set Topology
open scoped Pointwise

/-! ### Pointwise Banach-Lattice Instances on `C(X, ℝ)` -/

/-- Pointwise ordered additive monoid structure on `C(X, ℝ)`. -/
scoped instance instIsOrderedAddMonoidContinuousMap {X : Type*} [TopologicalSpace X] :
    IsOrderedAddMonoid C(X, ℝ) where
  add_le_add_left _ _ hfg c x := add_le_add_left (hfg x) (c x)

/-- Pointwise nonnegative scalar monotonicity on `C(X, ℝ)`. -/
scoped instance instPosSMulMonoContinuousMap {X : Type*} [TopologicalSpace X] :
    PosSMulMono ℝ C(X, ℝ) where
  smul_le_smul_of_nonneg_left _ hc _ _ hfg x := mul_le_mul_of_nonneg_left (hfg x) hc

/-- Pointwise solid supremum norm on `C(X, ℝ)` over a compact space `X`. -/
scoped instance instHasSolidNormContinuousMap {X : Type*} [TopologicalSpace X]
    [CompactSpace X] : HasSolidNorm C(X, ℝ) where
  solid _ g hfg := (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun x ↦
    (HasSolidNorm.solid (hfg x)).trans (g.norm_coe_le_norm x)

/-! ### Continuous Extension from `Set.Icc (0 : ℝ) 1` to `ℝ` and Integral Helpers -/

private noncomputable def extIcc (h : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(ℝ, ℝ) :=
  ContinuousMap.IccExtend (zero_le_one : (0 : ℝ) ≤ 1) h

private lemma extIcc_apply_of_mem (h : C(Set.Icc (0 : ℝ) 1, ℝ)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : extIcc h t = h ⟨t, ht⟩ :=
  Set.IccExtend_of_mem zero_le_one h ht

private lemma norm_extIcc_le_norm (h : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : ℝ) :
    ‖extIcc h t‖ ≤ ‖h‖ :=
  h.norm_coe_le_norm (Set.projIcc (0 : ℝ) 1 zero_le_one t)

private lemma extIcc_nonneg {h : C(Set.Icc (0 : ℝ) 1, ℝ)} (hh : 0 ≤ h) (t : ℝ) :
    0 ≤ extIcc h t :=
  hh (Set.projIcc (0 : ℝ) 1 zero_le_one t)

private lemma intervalIntegrable_extIcc (h : C(Set.Icc (0 : ℝ) 1, ℝ)) (a b : ℝ) :
    IntervalIntegrable (extIcc h) volume a b :=
  (extIcc h).continuous.intervalIntegrable a b

private lemma integral_le_of_norm_le_const {a b C : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc a b, ‖f t‖ ≤ C) :
    |∫ t in a..b, f t| ≤ C * (b - a) := by
  have h1 : ‖∫ t in a..b, f t‖ ≤ C * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      rw [Set.uIoc_of_le hab] at ht; exact hf t ⟨ht.1.le, ht.2⟩
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h1

private lemma integral_eq_zero_of_eq_zero_on {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc a b, f t = 0) : (∫ t in a..b, f t) = 0 := by
  have hcongr : (∫ t in a..b, f t) = ∫ _ in a..b, (0 : ℝ) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hab] at ht; exact hf t ht
  rw [hcongr, intervalIntegral.integral_zero]

/-! ### Dual Positive Schur and Positive Grothendieck Properties on `C([0, 1], ℝ)` -/

/-- Every nonnegative continuous linear functional on `C([0, 1], ℝ)` attains its norm at the
constant-one function `1`. -/
theorem norm_orderedDual_unitInterval_eq_apply_one
    {φ : OrderedDual C(Set.Icc (0 : ℝ) 1, ℝ)} (hφ : 0 ≤ φ) :
    ‖φ‖ = OrderedDual.ofOrderedDual φ 1 := by
  have hφ1_nonneg : 0 ≤ OrderedDual.ofOrderedDual φ 1 :=
    OrderedDual.nonneg_iff.mp hφ 1 fun _ ↦ zero_le_one
  rw [← OrderedDual.norm_ofOrderedDual]
  refine le_antisymm
    ((OrderedDual.ofOrderedDual φ).opNorm_le_bound hφ1_nonneg fun h ↦ ?_) ?_
  · have hupper : 0 ≤ ‖h‖ • (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) - h := fun x ↦ by
      change 0 ≤ ‖h‖ * 1 - h x; linarith [h.apply_le_norm x]
    have hlower : 0 ≤ ‖h‖ • (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) + h := fun x ↦ by
      change 0 ≤ ‖h‖ * 1 + h x; linarith [h.neg_norm_le_apply x]
    have hp1 := OrderedDual.nonneg_iff.mp hφ _ hupper
    have hp2 := OrderedDual.nonneg_iff.mp hφ _ hlower
    rw [map_sub, map_smul, smul_eq_mul] at hp1
    rw [map_add, map_smul, smul_eq_mul] at hp2
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
  · have hnorm1 : ‖(1 : C(Set.Icc (0 : ℝ) 1, ℝ))‖ ≤ 1 :=
      (ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp
    calc OrderedDual.ofOrderedDual φ 1 ≤ ‖OrderedDual.ofOrderedDual φ 1‖ := le_abs_self _
      _ ≤ ‖OrderedDual.ofOrderedDual φ‖ * ‖(1 : C(Set.Icc (0 : ℝ) 1, ℝ))‖ :=
          (OrderedDual.ofOrderedDual φ).le_opNorm 1
      _ ≤ ‖OrderedDual.ofOrderedDual φ‖ * 1 :=
          mul_le_mul_of_nonneg_left hnorm1 (norm_nonneg _)
      _ = ‖OrderedDual.ofOrderedDual φ‖ := mul_one _

/-- The Banach lattice `C([0, 1], ℝ)` has the dual positive Schur property: every nonnegative
weak*-null sequence in `OrderedDual C([0, 1], ℝ)` converges to `0` in norm. -/
theorem hasDualPositiveSchurProperty_continuousMap_unitInterval :
    HasDualPositiveSchurProperty C(Set.Icc (0 : ℝ) 1, ℝ) := by
  rw [hasDualPositiveSchurProperty_iff]
  intro f hf0 hf_ws
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact (hf_ws 1).congr fun n ↦ (norm_orderedDual_unitInterval_eq_apply_one (hf0 n)).symm

/-- The Banach lattice `C([0, 1], ℝ)` has the positive Grothendieck property: every nonnegative
weak*-null sequence in `OrderedDual C([0, 1], ℝ)` is weakly null. -/
theorem hasPositiveGrothendieckProperty_continuousMap_unitInterval :
    HasPositiveGrothendieckProperty C(Set.Icc (0 : ℝ) 1, ℝ) := by
  rw [hasPositiveGrothendieckProperty_iff]
  intro f hf0 hf_ws
  have hnorm : Tendsto f atTop (𝓝 0) :=
    hasDualPositiveSchurProperty_continuousMap_unitInterval.1 hf0 hf_ws
  rw [OrderedDual.isWeakNullSeq_def]
  change Tendsto (fun n ↦ toWeakSpace ℝ (OrderedDual C(Set.Icc (0 : ℝ) 1, ℝ)) (f n)) atTop
    (𝓝 (toWeakSpace ℝ (OrderedDual C(Set.Icc (0 : ℝ) 1, ℝ)) 0))
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro Ψ; exact (Ψ.continuous.tendsto 0).comp hnorm

/-! ### Dyadic Signed Integral Sequence in `OrderedDual C([0, 1], ℝ)` -/

private noncomputable def dyadicLeft (n : ℕ) : ℝ := (1 : ℝ) / 2 ^ (n + 1)
private noncomputable def dyadicMid (n : ℕ) : ℝ := (3 : ℝ) / 2 ^ (n + 2)
private noncomputable def dyadicRight (n : ℕ) : ℝ := (1 : ℝ) / 2 ^ n

private lemma dyadic_sub_left (n : ℕ) :
    dyadicMid n - dyadicLeft n = (1 : ℝ) / 2 ^ (n + 2) := by
  dsimp [dyadicMid, dyadicLeft]; ring

private lemma dyadic_sub_right (n : ℕ) :
    dyadicRight n - dyadicMid n = (1 : ℝ) / 2 ^ (n + 2) := by
  dsimp [dyadicRight, dyadicMid]; ring

private lemma dyadic_bounds (n : ℕ) :
    0 ≤ dyadicLeft n ∧ dyadicLeft n ≤ dyadicMid n ∧
      dyadicMid n ≤ dyadicRight n ∧ dyadicRight n ≤ 1 := by
  have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨by dsimp [dyadicLeft]; positivity, sub_nonneg.mp ?_, sub_nonneg.mp ?_, ?_⟩
  · rw [dyadic_sub_left]; positivity
  · rw [dyadic_sub_right]; positivity
  · dsimp [dyadicRight]; exact div_le_one_of_le₀ hpow (by positivity)

private noncomputable def dyadicRademacherCLM (n : ℕ) :
    StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦
        (2 : ℝ) ^ (n + 1) *
          ((∫ t in dyadicLeft n..dyadicMid n, extIcc h t) -
            (∫ t in dyadicMid n..dyadicRight n, extIcc h t))
      map_add' := fun h₁ h₂ ↦ by
        change (2 : ℝ) ^ (n + 1) *
          ((∫ t in dyadicLeft n..dyadicMid n, extIcc h₁ t + extIcc h₂ t) -
            (∫ t in dyadicMid n..dyadicRight n, extIcc h₁ t + extIcc h₂ t)) = _
        rw [intervalIntegral.integral_add (intervalIntegrable_extIcc h₁ _ _)
              (intervalIntegrable_extIcc h₂ _ _),
          intervalIntegral.integral_add (intervalIntegrable_extIcc h₁ _ _)
              (intervalIntegrable_extIcc h₂ _ _)]
        ring
      map_smul' := fun c h ↦ by
        change (2 : ℝ) ^ (n + 1) *
          ((∫ t in dyadicLeft n..dyadicMid n, c * extIcc h t) -
            (∫ t in dyadicMid n..dyadicRight n, c * extIcc h t)) = _
        simp only [intervalIntegral.integral_const_mul, RingHom.id_apply, smul_eq_mul]; ring }
    1
    fun h ↦ by
      obtain ⟨_, hlm, hmr, _⟩ := dyadic_bounds n
      have hb1 := integral_le_of_norm_le_const hlm fun t _ ↦ norm_extIcc_le_norm h t
      have hb2 := integral_le_of_norm_le_const hmr fun t _ ↦ norm_extIcc_le_norm h t
      have hpow0 : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by positivity
      change |(2 : ℝ) ^ (n + 1) *
          ((∫ t in dyadicLeft n..dyadicMid n, extIcc h t) -
            (∫ t in dyadicMid n..dyadicRight n, extIcc h t))| ≤ 1 * ‖h‖
      rw [abs_mul, abs_of_nonneg hpow0, one_mul]
      calc (2 : ℝ) ^ (n + 1) *
            |(∫ t in dyadicLeft n..dyadicMid n, extIcc h t) -
              (∫ t in dyadicMid n..dyadicRight n, extIcc h t)|
          ≤ (2 : ℝ) ^ (n + 1) *
              (|∫ t in dyadicLeft n..dyadicMid n, extIcc h t| +
                |∫ t in dyadicMid n..dyadicRight n, extIcc h t|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) hpow0
        _ ≤ (2 : ℝ) ^ (n + 1) *
              (‖h‖ * (dyadicMid n - dyadicLeft n) +
                ‖h‖ * (dyadicRight n - dyadicMid n)) :=
            mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) hpow0
        _ = ‖h‖ := by
            rw [dyadic_sub_left, dyadic_sub_right]
            have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
            field_simp [pow_succ]; ring

/-- Dyadic Rademacher-type signed integral functionals on `C([0, 1], ℝ)`, supported on
`[2^{-(n+1)}, 2^{-n}]` with opposite signs on the two halves. -/
noncomputable def dyadicRademacherDual (n : ℕ) : OrderedDual C(Set.Icc (0 : ℝ) 1, ℝ) :=
  OrderedDual.toOrderedDual (dyadicRademacherCLM n)

/-- Pointwise evaluation formula for `dyadicRademacherDual` on `h ∈ C([0, 1], ℝ)`. -/
@[simp]
theorem ofOrderedDual_dyadicRademacherDual_apply (n : ℕ) (h : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    OrderedDual.ofOrderedDual (dyadicRademacherDual n) h =
      (2 : ℝ) ^ (n + 1) *
        ((∫ t in (1 : ℝ) / 2 ^ (n + 1)..(3 : ℝ) / 2 ^ (n + 2),
            ContinuousMap.IccExtend zero_le_one h t) -
          (∫ t in (3 : ℝ) / 2 ^ (n + 2)..(1 : ℝ) / 2 ^ n,
            ContinuousMap.IccExtend zero_le_one h t)) := by
  dsimp [dyadicRademacherDual, dyadicRademacherCLM, dyadicLeft, dyadicMid, dyadicRight, extIcc]
  rfl

/-- Dual norm upper bound `‖dyadicRademacherDual n‖ ≤ 1`. -/
theorem norm_dyadicRademacherDual_le_one (n : ℕ) : ‖dyadicRademacherDual n‖ ≤ 1 := by
  rw [dyadicRademacherDual, OrderedDual.norm_toOrderedDual]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

private noncomputable def dyadicPosDual (n : ℕ) : OrderedDual C(Set.Icc (0 : ℝ) 1, ℝ) :=
  OrderedDual.toOrderedDual <|
    LinearMap.mkContinuous
      { toFun := fun h ↦ (2 : ℝ) ^ (n + 1) * ∫ t in dyadicLeft n..dyadicRight n, extIcc h t
        map_add' := fun h₁ h₂ ↦ by
          change (2 : ℝ) ^ (n + 1) *
            ∫ t in dyadicLeft n..dyadicRight n, extIcc h₁ t + extIcc h₂ t = _
          rw [intervalIntegral.integral_add (intervalIntegrable_extIcc h₁ _ _)
                (intervalIntegrable_extIcc h₂ _ _)]
          ring
        map_smul' := fun c h ↦ by
          change (2 : ℝ) ^ (n + 1) *
            ∫ t in dyadicLeft n..dyadicRight n, c * extIcc h t = _
          simp only [intervalIntegral.integral_const_mul, RingHom.id_apply, smul_eq_mul]; ring }
      1
      fun h ↦ by
        obtain ⟨_, hlm, hmr, _⟩ := dyadic_bounds n
        have hb := integral_le_of_norm_le_const (hlm.trans hmr) fun t _ ↦ norm_extIcc_le_norm h t
        have hpow0 : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by positivity
        change |(2 : ℝ) ^ (n + 1) * ∫ t in dyadicLeft n..dyadicRight n, extIcc h t| ≤ 1 * ‖h‖
        rw [abs_mul, abs_of_nonneg hpow0, one_mul]
        calc (2 : ℝ) ^ (n + 1) * |∫ t in dyadicLeft n..dyadicRight n, extIcc h t|
            ≤ (2 : ℝ) ^ (n + 1) * (‖h‖ * (dyadicRight n - dyadicLeft n)) :=
              mul_le_mul_of_nonneg_left hb hpow0
          _ = ‖h‖ := by
              dsimp [dyadicRight, dyadicLeft]
              have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
              field_simp [pow_succ]; ring

private lemma dyadicPosDual_nonneg (n : ℕ) : 0 ≤ dyadicPosDual n := by
  rw [OrderedDual.nonneg_iff]
  intro h hh
  obtain ⟨_, hlm, hmr, _⟩ := dyadic_bounds n
  change 0 ≤ (2 : ℝ) ^ (n + 1) * ∫ t in dyadicLeft n..dyadicRight n, extIcc h t
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (hlm.trans hmr) fun t _ ↦ extIcc_nonneg hh t)

private lemma abs_dyadicRademacherDual_le_dyadicPosDual (n : ℕ) :
    |dyadicRademacherDual n| ≤ dyadicPosDual n := by
  refine sup_le ?_ ?_ <;> intro h hh <;> obtain ⟨_, hlm, hmr, _⟩ := dyadic_bounds n <;>
    have hI1 := intervalIntegral.integral_nonneg (μ := volume) hlm
      (fun t _ ↦ extIcc_nonneg hh t) <;>
    have hI2 := intervalIntegral.integral_nonneg (μ := volume) hmr
      (fun t _ ↦ extIcc_nonneg hh t) <;>
    have hsplit : (∫ t in dyadicLeft n..dyadicRight n, extIcc h t) =
        (∫ t in dyadicLeft n..dyadicMid n, extIcc h t) +
          (∫ t in dyadicMid n..dyadicRight n, extIcc h t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_extIcc h _ _) (intervalIntegrable_extIcc h _ _)).symm
  · change (2 : ℝ) ^ (n + 1) *
        ((∫ t in dyadicLeft n..dyadicMid n, extIcc h t) -
          (∫ t in dyadicMid n..dyadicRight n, extIcc h t)) ≤
      (2 : ℝ) ^ (n + 1) * ∫ t in dyadicLeft n..dyadicRight n, extIcc h t
    rw [hsplit]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · simp only [map_neg, neg_apply]
    change -((2 : ℝ) ^ (n + 1) *
        ((∫ t in dyadicLeft n..dyadicMid n, extIcc h t) -
          (∫ t in dyadicMid n..dyadicRight n, extIcc h t))) ≤
      (2 : ℝ) ^ (n + 1) * ∫ t in dyadicLeft n..dyadicRight n, extIcc h t
    rw [hsplit]
    have hpow0 : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by positivity
    nlinarith

private noncomputable def cutoffLeft (c η : ℝ) : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun x := min 1 (max 0 ((c - x.1) / η))
  continuous_toFun := continuous_const.min
    (continuous_const.max ((continuous_const.sub continuous_subtype_val).div_const η))

private lemma cutoffLeft_nonneg (c η : ℝ) (x : Set.Icc (0 : ℝ) 1) : 0 ≤ cutoffLeft c η x :=
  le_min zero_le_one (le_max_left _ _)

private lemma cutoffLeft_le_one (c η : ℝ) (x : Set.Icc (0 : ℝ) 1) : cutoffLeft c η x ≤ 1 :=
  min_le_left _ _

private lemma cutoffLeft_eq_one {c η : ℝ} (hη : 0 < η) {x : Set.Icc (0 : ℝ) 1}
    (hx : x.1 ≤ c - η) : cutoffLeft c η x = 1 := by
  dsimp [cutoffLeft]
  have h1 : 1 ≤ (c - x.1) / η := (one_le_div hη).mpr (by linarith)
  rw [max_eq_right (zero_le_one.trans h1), min_eq_left h1]

private lemma cutoffLeft_eq_zero {c η : ℝ} (hη : 0 < η) {x : Set.Icc (0 : ℝ) 1}
    (hx : c ≤ x.1) : cutoffLeft c η x = 0 := by
  dsimp [cutoffLeft]
  have h0 : (c - x.1) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
  rw [max_eq_left h0, min_eq_right zero_le_one]

private lemma dyadicPosDual_inf_eq_zero_of_lt {m n : ℕ} (hmn : m < n) :
    dyadicPosDual m ⊓ dyadicPosDual n = 0 := by
  refine le_antisymm (fun u hu ↦ ?_) (le_inf (dyadicPosDual_nonneg m) (dyadicPosDual_nonneg n))
  simp only [map_zero, zero_apply]
  by_contra hpos; push Not at hpos
  let ε : ℝ := OrderedDual.ofOrderedDual (dyadicPosDual m ⊓ dyadicPosDual n) u
  have hε : 0 < ε := hpos
  obtain ⟨hl_n, hlm_n, hmr_n, hr_n⟩ := dyadic_bounds n
  obtain ⟨hl_m, hlm_m, hmr_m, hr_m⟩ := dyadic_bounds m
  have hsep : dyadicRight n ≤ dyadicLeft m := by
    dsimp [dyadicRight, dyadicLeft]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hmn))
  have hlen_pos : 0 < dyadicRight n - dyadicLeft n := by
    have hsum : dyadicRight n - dyadicLeft n =
        (dyadicMid n - dyadicLeft n) + (dyadicRight n - dyadicMid n) := by ring
    rw [hsum, dyadic_sub_left, dyadic_sub_right]; positivity
  let η : ℝ := min ((dyadicRight n - dyadicLeft n) / 2)
    (ε / (2 * (2 : ℝ) ^ (n + 1) * (‖u‖ + 1)))
  have hη_pos : 0 < η := lt_min (half_pos hlen_pos) (by positivity)
  have hη_len : η ≤ (dyadicRight n - dyadicLeft n) / 2 := min_le_left _ _
  have hη_eps : η ≤ ε / (2 * (2 : ℝ) ^ (n + 1) * (‖u‖ + 1)) := min_le_right _ _
  let ψ : C(Set.Icc (0 : ℝ) 1, ℝ) := cutoffLeft (dyadicRight n) η
  let y : C(Set.Icc (0 : ℝ) 1, ℝ) := ψ * u
  have hy0 : 0 ≤ y := fun x ↦ mul_nonneg (cutoffLeft_nonneg _ _ x) (hu x)
  have huy0 : 0 ≤ u - y := fun x ↦ by
    have h1 := mul_le_mul_of_nonneg_right (cutoffLeft_le_one (dyadicRight n) η x) (hu x)
    rw [one_mul] at h1
    change ψ x * u x ≤ u x at h1
    change 0 ≤ u x - ψ x * u x
    linarith
  have hm_zero : OrderedDual.ofOrderedDual (dyadicPosDual m) y = 0 := by
    change (2 : ℝ) ^ (m + 1) * (∫ t in dyadicLeft m..dyadicRight m, extIcc y t) = 0
    rw [integral_eq_zero_of_eq_zero_on (hlm_m.trans hmr_m) fun t ht ↦ ?_, mul_zero]
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hl_m.trans ht.1, ht.2.trans hr_m⟩
    rw [extIcc_apply_of_mem y htIcc]
    change cutoffLeft (dyadicRight n) η ⟨t, htIcc⟩ * u ⟨t, htIcc⟩ = 0
    rw [cutoffLeft_eq_zero hη_pos (hsep.trans ht.1), zero_mul]
  have hn_lt : OrderedDual.ofOrderedDual (dyadicPosDual n) (u - y) < ε := by
    have hc_mem : dyadicRight n - η ∈ Set.Icc (dyadicLeft n) (dyadicRight n) :=
      ⟨by linarith, by linarith⟩
    have hsplit : (∫ t in dyadicLeft n..dyadicRight n, extIcc (u - y) t) =
        (∫ t in dyadicLeft n..(dyadicRight n - η), extIcc (u - y) t) +
          (∫ t in (dyadicRight n - η)..dyadicRight n, extIcc (u - y) t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_extIcc (u - y) _ _)
        (intervalIntegrable_extIcc (u - y) _ _)).symm
    have hleft0 : (∫ t in dyadicLeft n..(dyadicRight n - η), extIcc (u - y) t) = 0 :=
      integral_eq_zero_of_eq_zero_on hc_mem.1 fun t ht ↦ by
        have htIcc : t ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨hl_n.trans ht.1, (ht.2.trans hc_mem.2).trans hr_n⟩
        rw [extIcc_apply_of_mem (u - y) htIcc]
        change u ⟨t, htIcc⟩ - cutoffLeft (dyadicRight n) η ⟨t, htIcc⟩ * u ⟨t, htIcc⟩ = 0
        rw [cutoffLeft_eq_one hη_pos ht.2, one_mul, sub_self]
    have hnorm_uy : ∀ t : ℝ, ‖extIcc (u - y) t‖ ≤ ‖u‖ := fun t ↦ by
      let p := Set.projIcc (0 : ℝ) 1 zero_le_one t
      have hprod0 : 0 ≤ ψ p * u p := mul_nonneg (cutoffLeft_nonneg _ _ p) (hu p)
      have hval0 : 0 ≤ (u - y) p := huy0 p
      change ‖(u - y) p‖ ≤ ‖u‖
      rw [Real.norm_eq_abs ((u - y) p), abs_of_nonneg hval0]
      exact (show (u - y) p ≤ u p by change u p - ψ p * u p ≤ u p; linarith).trans
        (u.apply_le_norm p)
    have hright_le :
        (∫ t in (dyadicRight n - η)..dyadicRight n, extIcc (u - y) t) ≤ ‖u‖ * η :=
      (le_abs_self _).trans ((integral_le_of_norm_le_const hc_mem.2 fun t _ ↦
        hnorm_uy t).trans_eq (by ring))
    change (2 : ℝ) ^ (n + 1) * (∫ t in dyadicLeft n..dyadicRight n, extIcc (u - y) t) < ε
    rw [hsplit, hleft0, zero_add]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    have hmul_eps : (2 : ℝ) ^ (n + 1) * ((‖u‖ + 1) * η) ≤ ε / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hη_eps
        (show (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) * (‖u‖ + 1) by positivity)
      calc (2 : ℝ) ^ (n + 1) * ((‖u‖ + 1) * η)
          = ((2 : ℝ) ^ (n + 1) * (‖u‖ + 1)) * η := by ring
        _ ≤ ((2 : ℝ) ^ (n + 1) * (‖u‖ + 1)) *
              (ε / (2 * (2 : ℝ) ^ (n + 1) * (‖u‖ + 1))) := h1
        _ = ε / 2 := by field_simp [hpow_pos.ne']
    calc (2 : ℝ) ^ (n + 1) * (∫ t in (dyadicRight n - η)..dyadicRight n, extIcc (u - y) t)
        ≤ (2 : ℝ) ^ (n + 1) * (‖u‖ * η) := mul_le_mul_of_nonneg_left hright_le hpow_pos.le
      _ < (2 : ℝ) ^ (n + 1) * ((‖u‖ + 1) * η) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (lt_add_one ‖u‖) hη_pos) hpow_pos
      _ ≤ ε / 2 := hmul_eps
      _ < ε := half_lt_self hε
  have hΦ_y := (inf_le_left : dyadicPosDual m ⊓ dyadicPosDual n ≤ dyadicPosDual m) y hy0
  have hΦ_uy := (inf_le_right : dyadicPosDual m ⊓ dyadicPosDual n ≤ dyadicPosDual n) (u - y) huy0
  have hsum : ε = OrderedDual.ofOrderedDual (dyadicPosDual m ⊓ dyadicPosDual n) y +
      OrderedDual.ofOrderedDual (dyadicPosDual m ⊓ dyadicPosDual n) (u - y) := by
    dsimp [ε]; rw [← map_add, add_sub_cancel]
  linarith

/-- The dyadic signed integral sequence `dyadicRademacherDual` is pairwise disjoint in
`OrderedDual C([0, 1], ℝ)`. -/
theorem isDisjointSeq_dyadicRademacherDual :
    IsDisjointSeq dyadicRademacherDual := by
  rw [isDisjointSeq_iff]
  intro m n hmn
  have hpos_disj : dyadicPosDual m ⊓ dyadicPosDual n = 0 := by
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact dyadicPosDual_inf_eq_zero_of_lt hlt
    · rw [inf_comm]; exact dyadicPosDual_inf_eq_zero_of_lt hgt
  refine le_antisymm ?_ (le_inf (abs_nonneg _) (abs_nonneg _))
  calc |dyadicRademacherDual m| ⊓ |dyadicRademacherDual n|
      ≤ dyadicPosDual m ⊓ dyadicPosDual n :=
        inf_le_inf (abs_dyadicRademacherDual_le_dyadicPosDual m)
          (abs_dyadicRademacherDual_le_dyadicPosDual n)
    _ = 0 := hpos_disj

/-- The dyadic signed integral sequence `dyadicRademacherDual` is weak*-null on `C([0, 1], ℝ)`. -/
theorem isWeakStarNullSeq_dyadicRademacherDual :
    OrderedDual.IsWeakStarNullSeq dyadicRademacherDual := by
  rw [OrderedDual.isWeakStarNullSeq_def]
  intro h; rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousAt_iff.mp (extIcc h).continuous.continuousAt (ε / 2) (half_pos hε)
  have hlim_pow : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 2 ^ n) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))).congr fun _ ↦
      (one_div _).symm
  filter_upwards [((Metric.tendsto_nhds.mp hlim_pow) δ hδ)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hn
  obtain ⟨hl, hlm, hmr, _⟩ := dyadic_bounds n
  let g : ℝ → ℝ := fun t ↦ extIcc h t - extIcc h 0
  have hg_bound : ∀ t ∈ Set.Icc (dyadicLeft n) (dyadicRight n), ‖g t‖ ≤ ε / 2 := fun t ht ↦ by
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hl.trans ht.1)]; exact ht.2.trans_lt hn
    rw [Real.norm_eq_abs]; exact Real.dist_eq (extIcc h t) (extIcc h 0) ▸ (hclose hdist).le
  have hcancel :
      (∫ t in dyadicLeft n..dyadicMid n, extIcc h t) -
        (∫ t in dyadicMid n..dyadicRight n, extIcc h t) =
      (∫ t in dyadicLeft n..dyadicMid n, g t) -
        (∫ t in dyadicMid n..dyadicRight n, g t) := by
    dsimp [g]
    rw [intervalIntegral.integral_sub (intervalIntegrable_extIcc h _ _) intervalIntegrable_const,
      intervalIntegral.integral_sub (intervalIntegrable_extIcc h _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      dyadic_sub_left, dyadic_sub_right]
    simp only [smul_eq_mul]; ring
  have hb1 := integral_le_of_norm_le_const hlm fun t ht ↦ hg_bound t ⟨ht.1, ht.2.trans hmr⟩
  have hb2 := integral_le_of_norm_le_const hmr fun t ht ↦ hg_bound t ⟨hlm.trans ht.1, ht.2⟩
  rw [Real.dist_eq, sub_zero]
  change |(2 : ℝ) ^ (n + 1) *
      ((∫ t in dyadicLeft n..dyadicMid n, extIcc h t) -
        (∫ t in dyadicMid n..dyadicRight n, extIcc h t))| < ε
  have hpow0 : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by positivity
  rw [hcancel, abs_mul, abs_of_nonneg hpow0]
  have hle :
      (2 : ℝ) ^ (n + 1) *
        |(∫ t in dyadicLeft n..dyadicMid n, g t) -
          (∫ t in dyadicMid n..dyadicRight n, g t)| ≤ ε / 2 := by
    calc (2 : ℝ) ^ (n + 1) *
          |(∫ t in dyadicLeft n..dyadicMid n, g t) -
            (∫ t in dyadicMid n..dyadicRight n, g t)|
        ≤ (2 : ℝ) ^ (n + 1) *
            (|∫ t in dyadicLeft n..dyadicMid n, g t| +
              |∫ t in dyadicMid n..dyadicRight n, g t|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) hpow0
      _ ≤ (2 : ℝ) ^ (n + 1) *
            ((ε / 2) * (dyadicMid n - dyadicLeft n) +
              (ε / 2) * (dyadicRight n - dyadicMid n)) :=
          mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) hpow0
      _ = ε / 2 := by
          rw [dyadic_sub_left, dyadic_sub_right]
          have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [pow_succ]; ring
  exact hle.trans_lt (half_lt_self hε)

end Papers.arxiv_2402_09123

end
