module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, Nazife Erkursun-Ozcan,
   Svetlana Gorokhova, "Collective order boundedness of sets of operators between ordered vector
   spaces", arXiv:2410.17030 (v4), https://arxiv.org/abs/2410.17030v4. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17030.MeanErgodic
public import PaperLib.Analysis.Normed.BanachLattice.DisjointSequence
public import PaperLib.Analysis.Normed.BanachLattice.WeakCompactness
public import PaperLib.Analysis.SequenceSpace.Basic

import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Mean Ergodicity on Order-Continuous Banach Lattices and Counterexample on `c`

This module formalizes `Corollary 3.3` and `Example 3.4` of `arXiv:2410.17030v4`: mean ergodicity
of collectively almost order bounded one-parameter semigroups and groups over all four index sets
`J = ℕ, ℤ, ℝ≥0, ℝ` on order-continuous Banach lattices, together with the counterexample on `c`
(`SequenceSpace.ConvergentSeq ℝ`) showing that order continuity of the norm is essential. All
results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `tendsto_cesaro_of_isCollAlmostOrderBounded_of_hasOrderContinuousNorm`: discrete (`J = ℕ`)
  mean ergodicity on order-continuous Banach lattices.
- `tendsto_cesaro_int_of_isCollAlmostOrderBounded_of_hasOrderContinuousNorm`: discrete group
  (`J = ℤ`) mean ergodicity (forward, backward, and two-sided Cesàro averages) on
  order-continuous Banach lattices.
- `tendsto_cesaroAverage_of_isCollAlmostOrderBounded_of_hasOrderContinuousNorm`: `C₀`-semigroup
  (`J = ℝ≥0`) mean ergodicity on order-continuous Banach lattices.
- `tendsto_cesaroAverage_group_of_isCollAlmostOrderBounded_of_hasOrderContinuousNorm`: `C₀`-group
  (`J = ℝ`) mean ergodicity (forward, backward, and two-sided Cesàro averages) on
  order-continuous Banach lattices.
- `cShiftRatio`, `cShiftRatio_def`, `cShiftRatio_apply`: the diagonal multiplication operator
  `a ↦ (n ↦ ((n + 1) / (n + 2)) * a n)` on `SequenceSpace.ConvergentSeq ℝ`.
- `instPartialOrderConvergentSeq`, `instIsOrderedAddMonoidConvergentSeq`,
  `instPosSMulMonoConvergentSeq`: scoped coordinatewise ordered vector space instances on
  `SequenceSpace.ConvergentSeq ℝ`.
- `isCollOrderBounded_pow_cShiftRatio`, `isCollOrderBounded_pow_pos_cShiftRatio`: collective
  order boundedness of `{cShiftRatio ^ n | n : ℕ}` and `{cShiftRatio ^ n | 1 ≤ n}` on
  `SequenceSpace.ConvergentSeq ℝ`.
- `not_tendsto_cesaro_cShiftRatio`: divergence of the Cesàro averages of `cShiftRatio` at
  `SequenceSpace.cConstOne ℝ`.

## Source correspondence

- `Corollary 3.3` (`arXiv:2410.17030v4`, lines 487–491):
  `tendsto_cesaro_of_isCollAlmostOrderBounded_of_hasOrderContinuousNorm`,
  `tendsto_cesaro_int_of_isCollAlmostOrderBounded_of_hasOrderContinuousNorm`,
  `tendsto_cesaroAverage_of_isCollAlmostOrderBounded_of_hasOrderContinuousNorm`,
  `tendsto_cesaroAverage_group_of_isCollAlmostOrderBounded_of_hasOrderContinuousNorm`.
- `Example 3.4` (`arXiv:2410.17030v4`, lines 493–501): `cShiftRatio`, `cShiftRatio_def`,
  `cShiftRatio_apply`, `isCollOrderBounded_pow_cShiftRatio`,
  `isCollOrderBounded_pow_pos_cShiftRatio`, `not_tendsto_cesaro_cShiftRatio`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2410_17030

/-! ### Mean Ergodicity on Order-Continuous Banach Lattices -/

section OrderContinuousBanachLattice

/-- If `T : E →L[ℝ] E` is a bounded linear operator on an order-continuous Banach lattice `E`
whose powers `{T ^ n | n : ℕ}` are collectively almost order bounded, then `T` is mean ergodic. -/
theorem tendsto_cesaro_of_isCollAlmostOrderBounded_of_hasOrderContinuousNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasOrderContinuousNorm E] {T : E →L[ℝ] E}
    (haob : IsCollAlmostOrderBounded
      (Set.range fun n : ℕ ↦ ((T ^ n : E →L[ℝ] E) : E →ₗ[ℝ] E))) :
    ∃ P : E →L[ℝ] E,
      P.comp P = P ∧
      T.comp P = P ∧
      P.comp T = P ∧
      ∀ x : E, Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, (T ^ j) x)
        atTop (𝓝 (P x)) :=
  tendsto_cesaro_of_isCollAlmostOrderBounded
    isClosed_Ici (IsGeneratingCone.of_lattice E)
    isCompact_toWeakSpace_Icc_of_hasOrderContinuousNorm haob

/-- If `(T k)_{k ∈ ℤ}` is a one-parameter discrete group of operators on an order-continuous
Banach lattice `E` such that `{T k | k : ℤ}` is collectively almost order bounded, then `(T k)`
is mean ergodic (forward, backward, and two-sided symmetric Cesàro averages converge). -/
theorem tendsto_cesaro_int_of_isCollAlmostOrderBounded_of_hasOrderContinuousNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasOrderContinuousNorm E] {T : ℤ → E →L[ℝ] E} (hT0 : T 0 = 1)
    (hTadd : ∀ m n : ℤ, T (m + n) = (T m).comp (T n))
    (haob : IsCollAlmostOrderBounded
      (Set.range fun k : ℤ ↦ ((T k : E →L[ℝ] E) : E →ₗ[ℝ] E))) :
    ∃ P : E →L[ℝ] E,
      P.comp P = P ∧
      (∀ k : ℤ, (T k).comp P = P ∧ P.comp (T k) = P) ∧
      ∀ x : E,
        Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, T (j : ℤ) x)
          atTop (𝓝 (P x)) ∧
        Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, T (-(j : ℤ)) x)
          atTop (𝓝 (P x)) ∧
        Tendsto
          (fun n : ℕ ↦
            ((2 * (n : ℝ) + 1)⁻¹) • ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), T j x)
          atTop (𝓝 (P x)) :=
  tendsto_cesaro_int_of_isCollAlmostOrderBounded
    isClosed_Ici (IsGeneratingCone.of_lattice E)
    isCompact_toWeakSpace_Icc_of_hasOrderContinuousNorm hT0 hTadd haob

/-- If `S` is a strongly continuous semigroup (`J = ℝ≥0`) on an order-continuous Banach lattice
`E` such that `{S t | t : ℝ≥0}` is collectively almost order bounded, then `S` is mean ergodic.
-/
theorem tendsto_cesaroAverage_of_isCollAlmostOrderBounded_of_hasOrderContinuousNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasOrderContinuousNorm E] (S : TauCeti.Semigroups.StronglyContinuousSemigroup E)
    (haob : IsCollAlmostOrderBounded
      (Set.range fun t : ℝ≥0 ↦ ((S t : E →L[ℝ] E) : E →ₗ[ℝ] E))) :
    ∃ P : E →L[ℝ] E,
      P.comp P = P ∧
      (∀ t : ℝ≥0, (S t).comp P = P ∧ P.comp (S t) = P) ∧
      ∀ x : E, Tendsto (fun t : ℝ ↦ S.cesaroAverage t x) atTop (𝓝 (P x)) :=
  tendsto_cesaroAverage_of_isCollAlmostOrderBounded
    isClosed_Ici (IsGeneratingCone.of_lattice E)
    isCompact_toWeakSpace_Icc_of_hasOrderContinuousNorm S haob

/-- If `U` is a strongly continuous group (`J = ℝ`) on an order-continuous Banach lattice `E`
such that `{U t | t : ℝ}` is collectively almost order bounded, then `U` is mean ergodic
(forward, backward, and two-sided Cesàro averages converge to `P x`). -/
theorem tendsto_cesaroAverage_group_of_isCollAlmostOrderBounded_of_hasOrderContinuousNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasOrderContinuousNorm E] (U : TauCeti.Semigroups.StronglyContinuousGroup E)
    (haob : IsCollAlmostOrderBounded
      (Set.range fun t : ℝ ↦ ((U t : E →L[ℝ] E) : E →ₗ[ℝ] E))) :
    ∃ P : E →L[ℝ] E,
      P.comp P = P ∧
      (∀ t : ℝ, (U t).comp P = P ∧ P.comp (U t) = P) ∧
      ∀ x : E,
        Tendsto (fun t : ℝ ↦ U.toSemigroup.cesaroAverage t x) atTop (𝓝 (P x)) ∧
        Tendsto (fun t : ℝ ↦ U.reflect.toSemigroup.cesaroAverage t x) atTop (𝓝 (P x)) ∧
        Tendsto (fun t : ℝ ↦ (2 * t)⁻¹ • ∫ s in (-t)..t, U s x) atTop (𝓝 (P x)) :=
  tendsto_cesaroAverage_group_of_isCollAlmostOrderBounded
    isClosed_Ici (IsGeneratingCone.of_lattice E)
    isCompact_toWeakSpace_Icc_of_hasOrderContinuousNorm U haob

end OrderContinuousBanachLattice

/-! ### Failure of Mean Ergodicity on `c` Without Order-Continuous Norm -/

section ConvergentSeqCounterexample

private lemma tendsto_nat_add_one_div_add_two :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
  have hsub : (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) =
      fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2) := by
    ext n
    have hne : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hne]; ring
  rw [hsub]
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      dsimp only [Function.comp_def]; push_cast; ring_nf
  simpa using tendsto_const_nhds.sub h0

private def mkConvergentSeq {f : ℕ → ℝ} (hf : SequenceSpace.MemConvergentSeq f) :
    SequenceSpace.ConvergentSeq ℝ :=
  ⟨⟨f, memℓp_infty ((SequenceSpace.memLInftySeq_def f).mp hf.memLInftySeq)⟩,
    (SequenceSpace.mem_convergentSeq_iff ℝ _).mpr hf⟩

private lemma mkConvergentSeq_apply {f : ℕ → ℝ} (hf : SequenceSpace.MemConvergentSeq f)
    (n : ℕ) : (mkConvergentSeq hf).1 n = f n :=
  rfl

private lemma cShiftRatio_mem (a : SequenceSpace.ConvergentSeq ℝ) :
    SequenceSpace.MemConvergentSeq
      (fun n : ℕ ↦ (((n : ℝ) + 1) / ((n : ℝ) + 2)) * a.1 n) := by
  rw [SequenceSpace.memConvergentSeq_def]
  exact ⟨1 * SequenceSpace.cLimCLM ℝ a,
    tendsto_nat_add_one_div_add_two.mul (SequenceSpace.tendsto_cLimCLM ℝ a)⟩

/-- The diagonal multiplication operator `T : c →L[ℝ] c` defined coordinatewise by
`(T a)_n = ((n + 1) / (n + 2)) * a_n` on `SequenceSpace.ConvergentSeq ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def cShiftRatio :
    SequenceSpace.ConvergentSeq ℝ →L[ℝ] SequenceSpace.ConvergentSeq ℝ :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ mkConvergentSeq (cShiftRatio_mem a)
      map_add' := fun a b ↦ Subtype.ext (lp.ext (funext fun n ↦ by
        simp [mkConvergentSeq_apply, Submodule.coe_add, mul_add]))
      map_smul' := fun r a ↦ Subtype.ext (lp.ext (funext fun n ↦ by
        simp [mkConvergentSeq_apply, lp.coeFn_smul, mul_left_comm])) }
    1
    (fun a ↦ by
      rw [one_mul]
      change ‖(mkConvergentSeq (cShiftRatio_mem a)).1‖ ≤ ‖a.1‖
      refine lp.norm_le_of_forall_le (norm_nonneg a.1) fun n ↦ ?_
      rw [mkConvergentSeq_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      have hle1 : ((n : ℝ) + 1) / ((n : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc (((n : ℝ) + 1) / ((n : ℝ) + 2)) * |a.1 n|
          ≤ 1 * |a.1 n| := mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
        _ = ‖a.1 n‖ := by rw [one_mul, Real.norm_eq_abs]
        _ ≤ ‖a.1‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero a.1 n)

/-- Coordinatewise action of `cShiftRatio` on `SequenceSpace.ConvergentSeq ℝ`. -/
@[simp]
theorem cShiftRatio_apply (a : SequenceSpace.ConvergentSeq ℝ) (n : ℕ) :
    (cShiftRatio a).1 n = (((n : ℝ) + 1) / ((n : ℝ) + 2)) * a.1 n := by
  simp [cShiftRatio, mkConvergentSeq_apply]

/-- Definitional sequence formula for `cShiftRatio` applied to a convergent sequence. -/
theorem cShiftRatio_def (a : SequenceSpace.ConvergentSeq ℝ) :
    ((cShiftRatio a).1 : ℕ → ℝ) = fun n : ℕ ↦ (((n : ℝ) + 1) / ((n : ℝ) + 2)) * a.1 n :=
  funext (cShiftRatio_apply a)

private lemma cShiftRatio_pow_apply (j : ℕ) (a : SequenceSpace.ConvergentSeq ℝ) (n : ℕ) :
    ((cShiftRatio ^ j) a).1 n = ((((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ j) * a.1 n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      cShiftRatio_apply, ih, pow_succ']
    ring

private lemma absConvergentSeq_mem (a : SequenceSpace.ConvergentSeq ℝ) :
    SequenceSpace.MemConvergentSeq (fun n : ℕ ↦ |a.1 n|) := by
  rw [SequenceSpace.memConvergentSeq_def]
  exact ⟨|SequenceSpace.cLimCLM ℝ a|, (SequenceSpace.tendsto_cLimCLM ℝ a).abs⟩

private def absConvergentSeq (a : SequenceSpace.ConvergentSeq ℝ) :
    SequenceSpace.ConvergentSeq ℝ :=
  mkConvergentSeq (absConvergentSeq_mem a)

private lemma absConvergentSeq_apply (a : SequenceSpace.ConvergentSeq ℝ) (n : ℕ) :
    (absConvergentSeq a).1 n = |a.1 n| :=
  rfl

/-- Coordinatewise partial order on `SequenceSpace.ConvergentSeq ℝ` (`c`). -/
@[nolint defsWithUnderscore]
noncomputable scoped instance instPartialOrderConvergentSeq :
    PartialOrder (SequenceSpace.ConvergentSeq ℝ) :=
  Subtype.partialOrder _

/-- Ordered additive monoid structure on `SequenceSpace.ConvergentSeq ℝ`. -/
scoped instance instIsOrderedAddMonoidConvergentSeq :
    IsOrderedAddMonoid (SequenceSpace.ConvergentSeq ℝ) where
  add_le_add_left _ _ h c := add_le_add_left (α := lp (fun _ : ℕ ↦ ℝ) ∞) h c.1

/-- Monotonicity of nonnegative scalar multiplication on `SequenceSpace.ConvergentSeq ℝ`. -/
scoped instance instPosSMulMonoConvergentSeq :
    PosSMulMono ℝ (SequenceSpace.ConvergentSeq ℝ) where
  smul_le_smul_of_nonneg_left _ hr _ _ h :=
    smul_le_smul_of_nonneg_left (α := ℝ) (β := lp (fun _ : ℕ ↦ ℝ) ∞) h hr

/-- The family `{cShiftRatio ^ n | n : ℕ}` of all nonnegative powers of `cShiftRatio` on
`SequenceSpace.ConvergentSeq ℝ` is collectively order bounded. -/
theorem isCollOrderBounded_pow_cShiftRatio :
    IsCollOrderBounded
      (Set.range fun n : ℕ ↦
        ((cShiftRatio ^ n :
          SequenceSpace.ConvergentSeq ℝ →L[ℝ] SequenceSpace.ConvergentSeq ℝ) :
          SequenceSpace.ConvergentSeq ℝ →ₗ[ℝ] SequenceSpace.ConvergentSeq ℝ)) := by
  intro a b
  let w : SequenceSpace.ConvergentSeq ℝ := absConvergentSeq a + absConvergentSeq b
  refine ⟨-w, w, ?_⟩
  rintro _ ⟨j, rfl⟩ x ⟨hax, hxb⟩
  refine ⟨lp.le_def.mpr fun n ↦ ?_, lp.le_def.mpr fun n ↦ ?_⟩
  · have hlow : (-w).1 n = -(|a.1 n| + |b.1 n|) := by
      simp [w, absConvergentSeq_apply]
    dsimp only
    rw [ContinuousLinearMap.coe_coe, hlow, cShiftRatio_pow_apply]
    have hr0 : 0 ≤ (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ j := by positivity
    have hr1 : (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ j ≤ 1 := by
      refine pow_le_one₀ (by positivity) ?_
      rw [div_le_one (by positivity)]; linarith
    have hxn : -(|a.1 n| + |b.1 n|) ≤ x.1 n := by
      have ha : -|a.1 n| ≤ a.1 n := neg_abs_le (a.1 n)
      have hb : 0 ≤ |b.1 n| := abs_nonneg (b.1 n)
      have haxn : a.1 n ≤ x.1 n := lp.le_def.mp hax n
      linarith
    have hneg_nonpos : -(|a.1 n| + |b.1 n|) ≤ 0 := by
      linarith [abs_nonneg (a.1 n), abs_nonneg (b.1 n)]
    calc -(|a.1 n| + |b.1 n|)
        ≤ (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ j * (-(|a.1 n| + |b.1 n|)) := by
          nlinarith
      _ ≤ (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ j * x.1 n :=
          mul_le_mul_of_nonneg_left hxn hr0
  · have hhigh : w.1 n = |a.1 n| + |b.1 n| := by
      simp [w, absConvergentSeq_apply]
    dsimp only
    rw [ContinuousLinearMap.coe_coe, hhigh, cShiftRatio_pow_apply]
    have hr0 : 0 ≤ (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ j := by positivity
    have hr1 : (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ j ≤ 1 := by
      refine pow_le_one₀ (by positivity) ?_
      rw [div_le_one (by positivity)]; linarith
    have hxn : x.1 n ≤ |a.1 n| + |b.1 n| := by
      have ha : 0 ≤ |a.1 n| := abs_nonneg (a.1 n)
      have hb : b.1 n ≤ |b.1 n| := le_abs_self (b.1 n)
      have hxbn : x.1 n ≤ b.1 n := lp.le_def.mp hxb n
      linarith
    have hpos_nonneg : 0 ≤ |a.1 n| + |b.1 n| := by
      linarith [abs_nonneg (a.1 n), abs_nonneg (b.1 n)]
    calc (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ j * x.1 n
        ≤ (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ j * (|a.1 n| + |b.1 n|) :=
          mul_le_mul_of_nonneg_left hxn hr0
      _ ≤ 1 * (|a.1 n| + |b.1 n|) :=
          mul_le_mul_of_nonneg_right hr1 hpos_nonneg
      _ = |a.1 n| + |b.1 n| := one_mul _

/-- The family `{cShiftRatio ^ n | 1 ≤ n}` of positive powers of `cShiftRatio` on
`SequenceSpace.ConvergentSeq ℝ` is collectively order bounded. -/
theorem isCollOrderBounded_pow_pos_cShiftRatio :
    IsCollOrderBounded
      ((fun n : ℕ ↦
        ((cShiftRatio ^ n :
          SequenceSpace.ConvergentSeq ℝ →L[ℝ] SequenceSpace.ConvergentSeq ℝ) :
          SequenceSpace.ConvergentSeq ℝ →ₗ[ℝ] SequenceSpace.ConvergentSeq ℝ)) ''
        {n : ℕ | 1 ≤ n}) :=
  isCollOrderBounded_pow_cShiftRatio.mono (Set.image_subset_range _ _)

/-- The Cesàro averages of `cShiftRatio` evaluated at the constant-one sequence
`SequenceSpace.cConstOne ℝ` do not converge in norm in `SequenceSpace.ConvergentSeq ℝ`. -/
theorem not_tendsto_cesaro_cShiftRatio :
    ¬ ∃ y : SequenceSpace.ConvergentSeq ℝ,
      Tendsto
        (fun n : ℕ ↦
          ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n,
            (cShiftRatio ^ j) (SequenceSpace.cConstOne ℝ))
        atTop (𝓝 y) := by
  rintro ⟨y, hy⟩
  let avg : ℕ → SequenceSpace.ConvergentSeq ℝ := fun n ↦
    ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, (cShiftRatio ^ j) (SequenceSpace.cConstOne ℝ)
  have hcoord : ∀ (n k : ℕ),
      (avg n).1 k =
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ((((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ j) := by
    intro n k
    dsimp only [avg]
    change (n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, (cShiftRatio ^ j) (SequenceSpace.cConstOne ℝ)).1 k =
      _
    congr 1
    have hsum : ∀ s : Finset ℕ,
        (∑ j ∈ s, (cShiftRatio ^ j) (SequenceSpace.cConstOne ℝ)).1 k =
          ∑ j ∈ s, (((cShiftRatio ^ j) (SequenceSpace.cConstOne ℝ)).1 k) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change ((cShiftRatio ^ a) (SequenceSpace.cConstOne ℝ)).1 k +
          (∑ j ∈ s, (cShiftRatio ^ j) (SequenceSpace.cConstOne ℝ)).1 k = _
        rw [ih]
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cShiftRatio_pow_apply, SequenceSpace.cConstOne_apply, mul_one]
  have hy_zero : y = 0 := by
    refine Subtype.ext (lp.ext (funext fun k ↦ ?_))
    change y.1 k = 0
    have hlim1 : Tendsto (fun n : ℕ ↦ (avg n).1 k) atTop (𝓝 (y.1 k)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (tendsto_iff_norm_sub_tendsto_zero.mp hy)
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero (avg n - y).1 k
    have hlim2 : Tendsto (fun n : ℕ ↦ (avg n).1 k) atTop (𝓝 0) := by
      refine squeeze_zero' (g := fun n : ℕ ↦ ((k : ℝ) + 2) / (n : ℝ))
        (Filter.Eventually.of_forall fun n ↦ ?_)
        (Filter.Eventually.of_forall fun n ↦ ?_)
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      · rw [hcoord]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ by positivity)
      · rw [hcoord]
        let r : ℝ := ((k : ℝ) + 1) / ((k : ℝ) + 2)
        have hr0 : 0 ≤ r := by positivity
        have hr_lt : r < 1 := by
          dsimp only [r]; rw [div_lt_one (by positivity)]; linarith
        have hgeom : ∑ j ∈ Finset.range n, r ^ j ≤ (k : ℝ) + 2 := by
          have hsub : 0 < 1 - r := sub_pos.mpr hr_lt
          have h1 : (∑ j ∈ Finset.range n, r ^ j) * (1 - r) = 1 - r ^ n := by
            induction n with
            | zero => simp
            | succ m ih =>
              rw [Finset.sum_range_succ, add_mul, ih]
              ring
          have h2 : ∑ j ∈ Finset.range n, r ^ j ≤ 1 / (1 - r) := by
            rw [le_div_iff₀ hsub, h1]
            linarith [pow_nonneg hr0 n]
          have h3 : (1 : ℝ) / (1 - r) = (k : ℝ) + 2 := by
            dsimp only [r]
            have hne : (k : ℝ) + 2 ≠ 0 := by positivity
            field_simp [hne]; ring
          linarith
        calc (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, r ^ j
            ≤ (n : ℝ)⁻¹ * ((k : ℝ) + 2) :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = ((k : ℝ) + 2) / (n : ℝ) := by ring
    exact tendsto_nhds_unique hlim1 hlim2
  have hlim_zero : Tendsto (fun n : ℕ ↦ SequenceSpace.cLimCLM ℝ (avg n)) atTop (𝓝 0) := by
    have h1 := ((SequenceSpace.cLimCLM ℝ).continuous.tendsto y).comp hy
    rw [hy_zero, map_zero] at h1
    exact h1
  have hlim_one : Tendsto (fun n : ℕ ↦ SequenceSpace.cLimCLM ℝ (avg n)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    symm
    refine SequenceSpace.cLimCLM_eq_of_tendsto ℝ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hfun : ((avg n).1 : ℕ → ℝ) = fun k : ℕ ↦
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ((((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ j) :=
      funext (hcoord n)
    rw [hfun]
    have hsum_lim : Tendsto
        (fun k : ℕ ↦ ∑ j ∈ Finset.range n, ((((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ j))
        atTop (𝓝 (n : ℝ)) := by
      clear hn hn_pos hfun
      induction n with
      | zero => simp
      | succ m ih =>
        have hterm : Tendsto
            (fun k : ℕ ↦ ((((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ m)) atTop (𝓝 1) := by
          simpa using tendsto_nat_add_one_div_add_two.pow m
        simpa [Finset.sum_range_succ, Nat.cast_succ] using ih.add hterm
    have hprod := hsum_lim.const_mul (n : ℝ)⁻¹
    rw [inv_mul_cancel₀ hn_pos.ne'] at hprod
    exact hprod
  exact zero_ne_one (tendsto_nhds_unique hlim_zero hlim_one)

end ConvergentSeqCounterexample

end Papers.arxiv_2410_17030

end
