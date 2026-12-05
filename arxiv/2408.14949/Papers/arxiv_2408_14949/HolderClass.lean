module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin W Cripps, "The Asymptotic Cost of
   Complexity", arXiv:2408.14949 (v1), https://arxiv.org/abs/2408.14949. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hölder Density Classes and $L^2([0, 1])$ Covering Upper Bound

Formalizes the nonparametric Hölder-smooth density class on $[0, 1]$ from Section 4.4
(Definition 4) of Martin W. Cripps, *"The Asymptotic Cost of Complexity"* (`arXiv:2408.14949v1`),
together with $L^2([0, 1])$ distance, internal covering and packing numbers, Taylor remainder
bounds, and the dyadic piecewise-polynomial $L^2([0, 1])$ covering number upper bound
$\log N_2(\varepsilon) \le G \varepsilon^{-1 / (n + \alpha)}$.

## Main declarations

- **Hölder density class**: `Papers.arxiv_2408_14949.IsHolderSmoothOn`,
  `Papers.arxiv_2408_14949.IsHolderDensityFn`, `Papers.arxiv_2408_14949.holderDensityFnSet`,
  `Papers.arxiv_2408_14949.isHolderDensityFn_uniform`,
  `Papers.arxiv_2408_14949.holderDensityFnSet_nonempty`,
  `Papers.arxiv_2408_14949.holderDensityFnSet_convex`,
  `Papers.arxiv_2408_14949.eq_uniform_of_isHolderDensityFn_of_M_le_one`,
  `Papers.arxiv_2408_14949.eq_uniform_of_isHolderDensityFn_of_lam_le_zero`,
  `Papers.arxiv_2408_14949.isHolderDensityFn_lipschitz_of_one_le`,
  `Papers.arxiv_2408_14949.memLp_of_isHolderDensityFn`.
- **$L^2([0, 1])$ distance, covering, and packing**: `Papers.arxiv_2408_14949.l2IntervalDist`,
  `Papers.arxiv_2408_14949.l2CoveringNumber`,
  `Papers.arxiv_2408_14949.l2PackingNumber`,
  `Papers.arxiv_2408_14949.l2CoveringEntropy`,
  `Papers.arxiv_2408_14949.l2PackingEntropy`,
  `Papers.arxiv_2408_14949.l2IntervalDist_nonneg`,
  `Papers.arxiv_2408_14949.l2IntervalDist_self`,
  `Papers.arxiv_2408_14949.l2IntervalDist_comm`,
  `Papers.arxiv_2408_14949.l2IntervalDist_triangle`,
  `Papers.arxiv_2408_14949.l2IntervalDist_le_sup`,
  `Papers.arxiv_2408_14949.l2PackingNumber_le_l2CoveringNumber_of_two_mul_lt`,
  `Papers.arxiv_2408_14949.l2PackingNumber_three_mul_le_l2CoveringNumber`,
  `Papers.arxiv_2408_14949.l2CoveringNumber_two_mul_le_external`.
- **Taylor remainder and upper entropy bound**:
  `Papers.arxiv_2408_14949.isHolderSmoothOn_taylor_remainder`,
  `Papers.arxiv_2408_14949.l2CoveringNumber_holder_ne_top`,
  `Papers.arxiv_2408_14949.l2CoveringNumber_holder_upper`.

## Source correspondence
From `PreciseInformation.tex` (`arXiv:2408.14949v1`):
- Section 4.4 (Definition 4, lines 574–580): `IsHolderSmoothOn`, `IsHolderDensityFn`,
  `holderDensityFnSet`, `isHolderDensityFn_uniform`, `holderDensityFnSet_nonempty`,
  `holderDensityFnSet_convex`, `eq_uniform_of_isHolderDensityFn_of_M_le_one`,
  `eq_uniform_of_isHolderDensityFn_of_lam_le_zero`.
- Section 4.4 (lines 591–601) and Section 5.2 (lines 1434–1437):
  `isHolderDensityFn_lipschitz_of_one_le`, `l2IntervalDist`, `l2CoveringNumber`,
  `l2PackingNumber`, `l2CoveringEntropy`, `l2PackingEntropy`, `l2CoveringNumber_holder_upper`.
-/

public section
open Filter Function MeasureTheory Real Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2408_14949

/-! ### 1. Hölder Density Class on `[0, 1]` -/

section HolderClass

/-- A real function `f : ℝ → ℝ` is `n`-times continuously differentiable on `[0, 1]` with
derivatives of orders `1 ≤ k ≤ n` bounded by `lam` and `n`-th derivative `α`-Hölder continuous
with constant `lam`. -/
@[expose] def IsHolderSmoothOn (α lam : ℝ) (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ n f (Set.Icc 0 1) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin k f (Set.Icc 0 1) x| ≤ lam) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin n f (Set.Icc 0 1) x -
        iteratedDerivWithin n f (Set.Icc 0 1) y| ≤ lam * |x - y| ^ α)

/-- A function `f : ℝ → ℝ` belongs to the Hölder density class with envelope `M`, smoothness
order `n`, Hölder exponent `α`, and Hölder/derivative bound `lam`. -/
@[expose] def IsHolderDensityFn (M α lam : ℝ) (n : ℕ) (f : ℝ → ℝ) : Prop :=
  (∀ x ∉ Set.Icc (0 : ℝ) 1, f x = 0) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, M⁻¹ ≤ f x ∧ f x ≤ M) ∧
    (∫ x in Set.Icc (0 : ℝ) 1, f x = 1) ∧
    IsHolderSmoothOn α lam n f

/-- The set of all Hölder density functions on `[0, 1]` with parameters `(M, α, lam, n)`. -/
@[expose] def holderDensityFnSet (M α lam : ℝ) (n : ℕ) : Set (ℝ → ℝ) :=
  {f | IsHolderDensityFn M α lam n f}

theorem isHolderSmoothOn_iff (α lam : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    IsHolderSmoothOn α lam n f ↔
      ContDiffOn ℝ n f (Set.Icc 0 1) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
          |iteratedDerivWithin k f (Set.Icc 0 1) x| ≤ lam) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          |iteratedDerivWithin n f (Set.Icc 0 1) x -
            iteratedDerivWithin n f (Set.Icc 0 1) y| ≤ lam * |x - y| ^ α) := Iff.rfl

theorem isHolderDensityFn_iff (M α lam : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    IsHolderDensityFn M α lam n f ↔
      (∀ x ∉ Set.Icc (0 : ℝ) 1, f x = 0) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, M⁻¹ ≤ f x ∧ f x ≤ M) ∧
        (∫ x in Set.Icc (0 : ℝ) 1, f x = 1) ∧
        IsHolderSmoothOn α lam n f := Iff.rfl

theorem holderDensityFnSet_def (M α lam : ℝ) (n : ℕ) :
    holderDensityFnSet M α lam n = {f | IsHolderDensityFn M α lam n f} := rfl

@[simp, grind =]
theorem mem_holderDensityFnSet_iff (M α lam : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    f ∈ holderDensityFnSet M α lam n ↔ IsHolderDensityFn M α lam n f := Iff.rfl

/-- Every Hölder density function belongs to $L^2([0, 1])$. -/
theorem memLp_of_isHolderDensityFn {M α lam : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hf : IsHolderDensityFn M α lam n f) :
    MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine MemLp.of_bound
    (hf.2.2.2.1.continuousOn.aestronglyMeasurable measurableSet_Icc) (max |M| 1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hM_pos : 0 < M := by
    by_contra! hM0
    have hint : ∫ t in Set.Icc (0 : ℝ) 1, f t ≤ 0 :=
      setIntegral_nonpos measurableSet_Icc (fun t ht ↦ (hf.2.1 t ht).2.trans hM0)
    linarith [hf.2.2.1]
  rw [Real.norm_eq_abs, abs_of_nonneg ((inv_nonneg.mpr hM_pos.le).trans (hf.2.1 x hx).1)]
  exact (hf.2.1 x hx).2.trans ((le_abs_self M).trans (le_max_left _ _))

/-- The uniform density `Set.indicator (Set.Icc 0 1) 1` belongs to `IsHolderDensityFn M α lam n`
whenever `1 ≤ M`, `0 < α`, and `0 ≤ lam`. -/
theorem isHolderDensityFn_uniform {M α lam : ℝ} (hM : 1 ≤ M) (hα : 0 < α) (hlam : 0 ≤ lam)
    (n : ℕ) : IsHolderDensityFn M α lam n (Set.indicator (Set.Icc 0 1) 1) := by
  have heq : Set.EqOn (Set.indicator (Set.Icc (0 : ℝ) 1) (1 : ℝ → ℝ)) (fun _ ↦ 1) (Set.Icc 0 1) :=
    fun _ hx ↦ Set.indicator_of_mem hx 1
  have hderiv : ∀ k : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin k (Set.indicator (Set.Icc (0 : ℝ) 1) (1 : ℝ → ℝ)) (Set.Icc 0 1) x =
        if k = 0 then 1 else 0 := by
    intro k x hx; rw [iteratedDerivWithin_congr heq hx]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr (g := fun _ ↦ (0 : ℝ))
        (fun y _ ↦ by simp) hx]
      exact iteratedDerivWithin_const_zero
  refine ⟨fun _ hx ↦ Set.indicator_of_notMem hx 1, ?_, ?_, contDiffOn_const.congr heq, ?_, ?_⟩
  · intro x hx; rw [Set.indicator_of_mem hx 1, Pi.one_apply]; exact ⟨inv_le_one_of_one_le₀ hM, hM⟩
  · rw [setIntegral_congr_fun measurableSet_Icc (fun _ hx ↦ Set.indicator_of_mem hx 1)]; simp
  · intro k hk1 _ x hx
    rw [hderiv k x hx, ite_eq_right (fun hk0 ↦ absurd hk0 (by omega)), abs_zero]; exact hlam
  · intro x hx y hy; rw [hderiv n x hx, hderiv n y hy]
    have hpow : 0 ≤ |x - y| ^ α := by
      rcases eq_or_ne x y with rfl | hxy
      · simp [hα.ne']
      · exact (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) α).le
    split_ifs <;> simp only [sub_self, abs_zero] <;> exact mul_nonneg hlam hpow

/-- The Hölder density class `holderDensityFnSet M α lam n` is nonempty whenever `1 ≤ M`,
`0 < α`, and `0 ≤ lam`. -/
theorem holderDensityFnSet_nonempty {M α lam : ℝ} (hM : 1 ≤ M) (hα : 0 < α) (hlam : 0 ≤ lam)
    (n : ℕ) : (holderDensityFnSet M α lam n).Nonempty :=
  ⟨Set.indicator (Set.Icc 0 1) 1, isHolderDensityFn_uniform hM hα hlam n⟩

/-- The Hölder density class `holderDensityFnSet M α lam n` is convex. -/
theorem holderDensityFnSet_convex (M α lam : ℝ) (n : ℕ) :
    Convex ℝ (holderDensityFnSet M α lam n) := by
  intro f hf g hg a b ha hb hab; rw [mem_holderDensityFnSet_iff] at hf hg ⊢
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hlin : ∀ k : ℕ, k ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin k (a • f + b • g) (Set.Icc 0 1) x =
        a * iteratedDerivWithin k f (Set.Icc 0 1) x +
          b * iteratedDerivWithin k g (Set.Icc 0 1) x := by
    intro k hk x hx
    have hcf := (hf.2.2.2.1.of_le (Nat.cast_le.mpr hk)).contDiffWithinAt hx
    have hcg := (hg.2.2.2.1.of_le (Nat.cast_le.mpr hk)).contDiffWithinAt hx
    rw [show (a • f + b • g) = fun y ↦ a • f y + b • g y from rfl,
      iteratedDerivWithin_fun_add hx hu (hcf.const_smul a) (hcg.const_smul b),
      iteratedDerivWithin_fun_const_smul hx hu a hcf,
      iteratedDerivWithin_fun_const_smul hx hu b hcg, smul_eq_mul, smul_eq_mul]
  refine ⟨fun x hx ↦ by simp [hf.1 x hx, hg.1 x hx], ?_, ?_,
    (hf.2.2.2.1.const_smul a).add (hg.2.2.2.1.const_smul b), ?_, ?_⟩
  · intro x hx; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hf1 := (hf.2.1 x hx).1; have hf2 := (hf.2.1 x hx).2
    have hg1 := (hg.2.1 x hx).1; have hg2 := (hg.2.1 x hx).2
    refine ⟨?_, ?_⟩
    · calc
        M⁻¹ = a * M⁻¹ + b * M⁻¹ := by linear_combination M⁻¹ * hab.symm
        _ ≤ a * f x + b * g x :=
          add_le_add (mul_le_mul_of_nonneg_left hf1 ha) (mul_le_mul_of_nonneg_left hg1 hb)
    · calc
        a * f x + b * g x ≤ a * M + b * M :=
          add_le_add (mul_le_mul_of_nonneg_left hf2 ha) (mul_le_mul_of_nonneg_left hg2 hb)
        _ = M := by linear_combination M * hab
  · rw [show (fun x ↦ (a • f + b • g) x) = fun x ↦ a * f x + b * g x from rfl,
      integral_add (hf.2.2.2.1.continuousOn.integrableOn_Icc.const_mul a)
        (hg.2.2.2.1.continuousOn.integrableOn_Icc.const_mul b),
      integral_const_mul, integral_const_mul, hf.2.2.1, hg.2.2.1]; linarith
  · intro k hk1 hkn x hx; rw [hlin k hkn x hx]
    have htri := abs_add_le (a * iteratedDerivWithin k f (Set.Icc 0 1) x)
      (b * iteratedDerivWithin k g (Set.Icc 0 1) x)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
    have hf_b := hf.2.2.2.2.1 k hk1 hkn x hx; have hg_b := hg.2.2.2.2.1 k hk1 hkn x hx
    refine htri.trans (by
      calc
        a * |iteratedDerivWithin k f (Set.Icc 0 1) x| +
            b * |iteratedDerivWithin k g (Set.Icc 0 1) x|
          ≤ a * lam + b * lam :=
            add_le_add (mul_le_mul_of_nonneg_left hf_b ha) (mul_le_mul_of_nonneg_left hg_b hb)
        _ = lam := by linear_combination lam * hab)
  · intro x hx y hy; rw [hlin n le_rfl x hx, hlin n le_rfl y hy]
    rw [show a * iteratedDerivWithin n f (Set.Icc 0 1) x +
        b * iteratedDerivWithin n g (Set.Icc 0 1) x -
        (a * iteratedDerivWithin n f (Set.Icc 0 1) y +
          b * iteratedDerivWithin n g (Set.Icc 0 1) y) =
      a * (iteratedDerivWithin n f (Set.Icc 0 1) x -
        iteratedDerivWithin n f (Set.Icc 0 1) y) +
        b * (iteratedDerivWithin n g (Set.Icc 0 1) x -
          iteratedDerivWithin n g (Set.Icc 0 1) y) by ring]
    have htri := abs_add_le (a * (iteratedDerivWithin n f (Set.Icc 0 1) x -
      iteratedDerivWithin n f (Set.Icc 0 1) y))
      (b * (iteratedDerivWithin n g (Set.Icc 0 1) x - iteratedDerivWithin n g (Set.Icc 0 1) y))
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
    have hf_h := hf.2.2.2.2.2 x hx y hy; have hg_h := hg.2.2.2.2.2 x hx y hy
    refine htri.trans (by
      calc
        a * |iteratedDerivWithin n f (Set.Icc 0 1) x -
              iteratedDerivWithin n f (Set.Icc 0 1) y| +
            b * |iteratedDerivWithin n g (Set.Icc 0 1) x -
              iteratedDerivWithin n g (Set.Icc 0 1) y|
          ≤ a * (lam * |x - y| ^ α) + b * (lam * |x - y| ^ α) :=
            add_le_add (mul_le_mul_of_nonneg_left hf_h ha) (mul_le_mul_of_nonneg_left hg_h hb)
        _ = lam * |x - y| ^ α := by linear_combination (lam * |x - y| ^ α) * hab)

/-- When `M ≤ 1`, the only Hölder density function is the uniform density on `[0, 1]`. -/
theorem eq_uniform_of_isHolderDensityFn_of_M_le_one {M α lam : ℝ} {n : ℕ} (hM : M ≤ 1)
    {f : ℝ → ℝ} (hf : IsHolderDensityFn M α lam n f) :
    f = Set.indicator (Set.Icc 0 1) 1 := by
  have hM_pos : 0 < M := by
    by_contra! hM0
    have hint : ∫ x in Set.Icc (0 : ℝ) 1, f x ≤ 0 :=
      setIntegral_nonpos measurableSet_Icc (fun x hx ↦ (hf.2.1 x hx).2.trans hM0)
    linarith [hf.2.2.1]
  have hinv : 1 ≤ M⁻¹ := one_le_inv₀ hM_pos |>.mpr hM
  ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx 1, Pi.one_apply]; linarith [(hf.2.1 x hx).1, (hf.2.1 x hx).2]
  · rw [Set.indicator_of_notMem hx 1, hf.1 x hx]

/-- When `lam ≤ 0`, the only Hölder density function is the uniform density on `[0, 1]`. -/
theorem eq_uniform_of_isHolderDensityFn_of_lam_le_zero {M α lam : ℝ} {n : ℕ}
    (hlam : lam ≤ 0) {f : ℝ → ℝ} (hf : IsHolderDensityFn M α lam n f) :
    f = Set.indicator (Set.Icc 0 1) 1 := by
  have hconst : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = f 0 := by
    cases n with
    | zero =>
      intro x hx; have h0 := hf.2.2.2.2.2 x hx 0 ⟨le_rfl, zero_le_one⟩
      simp only [iteratedDerivWithin_zero] at h0
      exact sub_eq_zero.mp (abs_nonpos_iff.mp (h0.trans
        (mul_nonpos_of_nonpos_of_nonneg hlam (Real.rpow_nonneg (abs_nonneg _) _))))
    | succ m =>
      intro x hx; have hd := hf.2.2.2.1.differentiableOn (by simp)
      have hlip := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz ↦ (hd z hz).hasDerivWithinAt) (fun z hz ↦ by
          rw [Real.norm_eq_abs, ← iteratedDerivWithin_one]
          exact (hf.2.2.2.2.1 1 le_rfl (Nat.succ_pos m) z hz).trans hlam)
        ⟨le_rfl, zero_le_one⟩ hx
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hlip; exact hlip
  have hf0 : f 0 = 1 := by
    have hint : ∫ x in Set.Icc (0 : ℝ) 1, f x = ∫ _ in Set.Icc (0 : ℝ) 1, f 0 :=
      setIntegral_congr_fun measurableSet_Icc hconst
    rw [hf.2.2.1, setIntegral_const, smul_eq_mul] at hint; simpa using hint.symm
  ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx 1, Pi.one_apply, hconst x hx, hf0]
  · rw [Set.indicator_of_notMem hx 1, hf.1 x hx]

/-- Every Hölder density function of order `1 ≤ n` is `lam`-Lipschitz on `[0, 1]`. -/
theorem isHolderDensityFn_lipschitz_of_one_le {M α lam : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hf : IsHolderDensityFn M α lam n f) (hn : 1 ≤ n) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |f x - f y| ≤ lam * |x - y| := by
  have hd := hf.2.2.2.1.differentiableOn (Nat.cast_ne_zero.mpr (by omega))
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ (hd z hz).hasDerivWithinAt)
      (fun z hz ↦ by
        rw [Real.norm_eq_abs, ← iteratedDerivWithin_one]
        exact hf.2.2.2.2.1 1 le_rfl hn z hz) hy hx

end HolderClass

/-! ### 2. $L^2([0, 1])$ Distance, Covering Numbers, and Packing Numbers -/

section L2MetricEntropy

/-- The $L^2([0, 1])$ distance $\left(\int_{[0, 1]} (f(x) - g(x))^2 \, dx\right)^{1/2}$ between
real functions `f, g : ℝ → ℝ`. -/
@[expose] noncomputable def l2IntervalDist (f g : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, (f x - g x) ^ 2)

/-- The internal `ε`-covering number of `S : Set (ℝ → ℝ)` with respect to `l2IntervalDist`. -/
@[expose] noncomputable def l2CoveringNumber (ε : ℝ) (S : Set (ℝ → ℝ)) : ℕ∞ :=
  ⨅ (C : Set (ℝ → ℝ)) (_ : C ⊆ S) (_ : ∀ f ∈ S, ∃ c ∈ C, l2IntervalDist f c ≤ ε), C.encard

/-- The `ε`-packing number of `S : Set (ℝ → ℝ)` with respect to `l2IntervalDist`. -/
@[expose] noncomputable def l2PackingNumber (ε : ℝ) (S : Set (ℝ → ℝ)) : ℕ∞ :=
  ⨆ (C : Set (ℝ → ℝ)) (_ : C ⊆ S) (_ : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → ε ≤ l2IntervalDist c₁ c₂),
    C.encard

theorem l2IntervalDist_def (f g : ℝ → ℝ) :
    l2IntervalDist f g = Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, (f x - g x) ^ 2) := rfl

theorem l2CoveringNumber_def (ε : ℝ) (S : Set (ℝ → ℝ)) :
    l2CoveringNumber ε S =
      ⨅ (C : Set (ℝ → ℝ)) (_ : C ⊆ S) (_ : ∀ f ∈ S, ∃ c ∈ C, l2IntervalDist f c ≤ ε), C.encard :=
  rfl

theorem l2PackingNumber_def (ε : ℝ) (S : Set (ℝ → ℝ)) :
    l2PackingNumber ε S =
      ⨆ (C : Set (ℝ → ℝ)) (_ : C ⊆ S)
        (_ : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → ε ≤ l2IntervalDist c₁ c₂), C.encard := rfl

/-- The $L^2([0, 1])$ covering entropy $\log N_2(\varepsilon)$ of `S` (Definition 3). -/
@[expose] noncomputable def l2CoveringEntropy (ε : ℝ) (S : Set (ℝ → ℝ)) : ℝ :=
  Real.log ((l2CoveringNumber ε S).toNat : ℝ)

/-- The $L^2([0, 1])$ packing entropy $\log D_2(\varepsilon)$ of `S` (Definition 3). -/
@[expose] noncomputable def l2PackingEntropy (ε : ℝ) (S : Set (ℝ → ℝ)) : ℝ :=
  Real.log ((l2PackingNumber ε S).toNat : ℝ)

theorem l2CoveringEntropy_def (ε : ℝ) (S : Set (ℝ → ℝ)) :
    l2CoveringEntropy ε S = Real.log ((l2CoveringNumber ε S).toNat : ℝ) := rfl

theorem l2PackingEntropy_def (ε : ℝ) (S : Set (ℝ → ℝ)) :
    l2PackingEntropy ε S = Real.log ((l2PackingNumber ε S).toNat : ℝ) := rfl

theorem l2IntervalDist_nonneg (f g : ℝ → ℝ) : 0 ≤ l2IntervalDist f g := Real.sqrt_nonneg _

@[simp]
theorem l2IntervalDist_self (f : ℝ → ℝ) : l2IntervalDist f f = 0 := by simp [l2IntervalDist_def]

theorem l2IntervalDist_comm (f g : ℝ → ℝ) : l2IntervalDist f g = l2IntervalDist g f := by
  simp only [l2IntervalDist_def]; congr 2 with x; ring

private lemma l2IntervalDist_triangle_of_integrableOn {f g h : ℝ → ℝ}
    (hfg : IntegrableOn (fun x ↦ (f x - g x) ^ 2) (Set.Icc (0 : ℝ) 1))
    (hgh : IntegrableOn (fun x ↦ (g x - h x) ^ 2) (Set.Icc (0 : ℝ) 1)) :
    l2IntervalDist f h ≤ l2IntervalDist f g + l2IntervalDist g h := by
  let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let u : ℝ → ℝ := fun x ↦ f x - g x; let v : ℝ → ℝ := fun x ↦ g x - h x
  have hu2 : Integrable (fun x ↦ u x ^ 2) μ := hfg
  have hv2 : Integrable (fun x ↦ v x ^ 2) μ := hgh
  have hfh_eq : (fun x ↦ (f x - h x) ^ 2) = fun x ↦ (u x + v x) ^ 2 := by
    ext x; dsimp [u, v]; ring
  by_cases hfh : Integrable (fun x ↦ (u x + v x) ^ 2) μ
  · have huv : Integrable (fun x ↦ u x * v x) μ := by
      have heq : (fun x ↦ u x * v x) =
          fun x ↦ ((u x + v x) ^ 2 - u x ^ 2 - v x ^ 2) * (1 / 2 : ℝ) := by ext x; ring
      rw [heq]; exact ((hfh.sub hu2).sub hv2).mul_const _
    have habs_uv : Integrable (fun x ↦ |u x| * |v x|) μ := by
      have haes_u : AEStronglyMeasurable (fun x ↦ |u x|) μ := by
        simpa only [Real.sqrt_sq_eq_abs] using
          Real.continuous_sqrt.comp_aestronglyMeasurable hu2.aestronglyMeasurable
      have haes_v : AEStronglyMeasurable (fun x ↦ |v x|) μ := by
        simpa only [Real.sqrt_sq_eq_abs] using
          Real.continuous_sqrt.comp_aestronglyMeasurable hv2.aestronglyMeasurable
      refine Integrable.mono' ((hu2.add hv2).mul_const (1 / 2 : ℝ)) (haes_u.mul haes_v) ?_
      filter_upwards with x
      simp only [Real.norm_eq_abs, abs_mul, abs_abs, Pi.add_apply]
      nlinarith [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x)]
    set A := Real.sqrt (∫ x, u x ^ 2 ∂μ); set B := Real.sqrt (∫ x, v x ^ 2 ∂μ)
    have hA_nn : 0 ≤ A := Real.sqrt_nonneg _; have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
    have hA_sq : A ^ 2 = ∫ x, u x ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _))
    have hB_sq : B ^ 2 = ∫ x, v x ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _))
    have hcs : ∫ x, |u x| * |v x| ∂μ ≤ A * B := by
      rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
      · have hu0 : ∀ᵐ x ∂μ, u x ^ 2 = 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hu2).mp
            (by rw [← hA_sq, ← hA0]; ring)
        rw [integral_congr_ae (hu0.mono (fun x hx ↦ by simp [sq_eq_zero_iff.mp hx]) :
          (fun x ↦ |u x| * |v x|) =ᵐ[μ] (fun _ ↦ (0 : ℝ)))]; simp [← hA0]
      · rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
        · have hv0 : ∀ᵐ x ∂μ, v x ^ 2 = 0 :=
            (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hv2).mp
              (by rw [← hB_sq, ← hB0]; ring)
          rw [integral_congr_ae (hv0.mono (fun x hx ↦ by simp [sq_eq_zero_iff.mp hx]) :
            (fun x ↦ |u x| * |v x|) =ᵐ[μ] (fun _ ↦ (0 : ℝ)))]; simp [← hB0]
        · have hint_le : 2 * A * B * (∫ x, |u x| * |v x| ∂μ) ≤ 2 * A * B * (A * B) := by
            calc 2 * A * B * (∫ x, |u x| * |v x| ∂μ)
                = ∫ x, 2 * A * B * (|u x| * |v x|) ∂μ := (integral_const_mul _ _).symm
              _ ≤ ∫ x, (B ^ 2 * u x ^ 2 + A ^ 2 * v x ^ 2) ∂μ :=
                  integral_mono (habs_uv.const_mul _) ((hu2.const_mul _).add (hv2.const_mul _))
                    (fun x ↦ by
                      nlinarith [sq_nonneg (B * |u x| - A * |v x|), sq_abs (u x), sq_abs (v x)])
              _ = B ^ 2 * (∫ x, u x ^ 2 ∂μ) + A ^ 2 * (∫ x, v x ^ 2 ∂μ) := by
                  rw [integral_add (hu2.const_mul _) (hv2.const_mul _),
                    integral_const_mul, integral_const_mul]
              _ = 2 * A * B * (A * B) := by rw [← hA_sq, ← hB_sq]; ring
          exact le_of_mul_le_mul_left hint_le (by positivity)
    have hsum_le : ∫ x, (u x + v x) ^ 2 ∂μ ≤ (A + B) ^ 2 := by
      have h12 : Integrable (fun x ↦ u x ^ 2 + 2 * (u x * v x)) μ := hu2.add (huv.const_mul 2)
      rw [show (fun x ↦ (u x + v x) ^ 2) = fun x ↦ (u x ^ 2 + 2 * (u x * v x)) + v x ^ 2 from
        by ext x; ring, integral_add h12 hv2,
        integral_add hu2 (huv.const_mul 2), integral_const_mul]
      have huv_le := integral_mono huv habs_uv (fun x ↦ (le_abs_self _).trans_eq (abs_mul _ _))
      linarith [hA_sq, hB_sq]
    rw [l2IntervalDist_def, l2IntervalDist_def, l2IntervalDist_def, hfh_eq]
    exact (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq (add_nonneg hA_nn hB_nn))
  · rw [l2IntervalDist_def, hfh_eq, integral_undef hfh, Real.sqrt_zero]
    exact add_nonneg (l2IntervalDist_nonneg f g) (l2IntervalDist_nonneg g h)

/-- Triangle inequality for `l2IntervalDist` on $L^2([0, 1])$ functions. -/
theorem l2IntervalDist_triangle {f g h : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hh : MemLp h 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    l2IntervalDist f h ≤ l2IntervalDist f g + l2IntervalDist g h :=
  l2IntervalDist_triangle_of_integrableOn (hf.sub hg).integrable_sq (hg.sub hh).integrable_sq

private lemma l2IntervalDist_le_of_integrableOn {f g : ℝ → ℝ} {B : ℝ}
    (hint : IntegrableOn (fun x ↦ (f x - g x) ^ 2) (Set.Icc (0 : ℝ) 1))
    (hbound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - g x| ≤ B) :
    l2IntervalDist f g ≤ B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbound 0 ⟨le_rfl, zero_le_one⟩)
  rw [l2IntervalDist_def]
  have hle : ∫ x in Set.Icc (0 : ℝ) 1, (f x - g x) ^ 2 ≤ B ^ 2 := by
    calc ∫ x in Set.Icc (0 : ℝ) 1, (f x - g x) ^ 2
        ≤ ∫ _ in Set.Icc (0 : ℝ) 1, B ^ 2 :=
          setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Icc
            (fun x hx ↦ by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound x hx) 2)
      _ = B ^ 2 := by simp
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hB)

/-- Uniform supremum bound implies the corresponding `l2IntervalDist` bound for functions
continuous on `[0, 1]`. -/
theorem l2IntervalDist_le_sup {f g : ℝ → ℝ} {B : ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hbound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - g x| ≤ B) :
    l2IntervalDist f g ≤ B :=
  l2IntervalDist_le_of_integrableOn ((hf.sub hg).pow 2 |>.integrableOn_Icc) hbound

/-- Any `δ`-separated subset of an $L^2([0, 1])$ set `S` has cardinality at most the `ε`-covering
number of `S` whenever `2 * ε < δ`. -/
theorem l2PackingNumber_le_l2CoveringNumber_of_two_mul_lt {S : Set (ℝ → ℝ)}
    (hS : ∀ f ∈ S, MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) {ε δ : ℝ}
    (hδ : 2 * ε < δ) :
    l2PackingNumber δ S ≤ l2CoveringNumber ε S := by
  classical
  simp only [l2PackingNumber_def, l2CoveringNumber_def, le_iInf_iff, iSup_le_iff]
  intro C hCS hC_cov P hPS hP_sep
  let φ : (ℝ → ℝ) → (ℝ → ℝ) := fun p ↦ if hp : p ∈ S then (hC_cov p hp).choose else p
  have hφ_maps : Set.MapsTo φ P C := fun p hp ↦ by
    dsimp [φ]; rw [dite_eq_left (hPS hp)]; exact (hC_cov p (hPS hp)).choose_spec.1
  have hφ_dist : ∀ p ∈ P, l2IntervalDist p (φ p) ≤ ε := fun p hp ↦ by
    dsimp [φ]; rw [dite_eq_left (hPS hp)]; exact (hC_cov p (hPS hp)).choose_spec.2
  have hφ_inj : Set.InjOn φ P := by
    intro p₁ hp₁ p₂ hp₂ h_eq; by_contra hne
    have htri := l2IntervalDist_triangle (hS p₁ (hPS hp₁))
      (hS (φ p₁) (hCS (hφ_maps hp₁))) (hS p₂ (hPS hp₂))
    have h1 := hφ_dist p₁ hp₁; have h2 := hφ_dist p₂ hp₂
    have hsep := hP_sep p₁ hp₁ p₂ hp₂ hne
    rw [h_eq] at htri h1
    rw [l2IntervalDist_comm (φ p₂) p₂] at htri
    linarith
  exact hφ_inj.encard_image.symm.trans_le (Set.encard_le_encard hφ_maps.image_subset)

/-- For `0 < ε`, the `(3 * ε)`-packing number of an $L^2([0, 1])$ set `S` is at most its
`ε`-covering number. -/
theorem l2PackingNumber_three_mul_le_l2CoveringNumber {S : Set (ℝ → ℝ)}
    (hS : ∀ f ∈ S, MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) {ε : ℝ} (hε : 0 < ε) :
    l2PackingNumber (3 * ε) S ≤ l2CoveringNumber ε S :=
  l2PackingNumber_le_l2CoveringNumber_of_two_mul_lt hS (by linarith)

/-- An external finite `ε`-cover `C` of `S` in `l2IntervalDist` yields an internal `(2 * ε)`-cover
of cardinality at most `C.card`. -/
theorem l2CoveringNumber_two_mul_le_external {S : Set (ℝ → ℝ)}
    (hS : ∀ f ∈ S, MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    {C : Finset (ℝ → ℝ)} (hC : ∀ c ∈ C, MemLp c 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    {ε : ℝ} (hcov : ∀ f ∈ S, ∃ c ∈ C, l2IntervalDist f c ≤ ε) :
    l2CoveringNumber (2 * ε) S ≤ C.card := by
  classical
  let hit : (ℝ → ℝ) → Prop := fun c ↦ ∃ f ∈ S, l2IntervalDist f c ≤ ε
  let C_hit : Finset (ℝ → ℝ) := C.filter hit
  let lift : (ℝ → ℝ) → (ℝ → ℝ) := fun c ↦ if h : hit c then h.choose else c
  let C' : Finset (ℝ → ℝ) := C_hit.image lift
  have hC'_sub : (C' : Set (ℝ → ℝ)) ⊆ S := by
    intro g hg; rcases Finset.mem_image.mp (Finset.mem_coe.mp hg) with ⟨c, hc, rfl⟩
    have hhit := (Finset.mem_filter.mp hc).2
    dsimp [lift]; rw [dite_eq_left hhit]; exact hhit.choose_spec.1
  have hC'_cov : ∀ f ∈ S, ∃ g ∈ (C' : Set (ℝ → ℝ)), l2IntervalDist f g ≤ 2 * ε := by
    intro f hfS; obtain ⟨c, hcC, hfc⟩ := hcov f hfS
    have hhit : hit c := ⟨f, hfS, hfc⟩
    refine ⟨lift c, Finset.mem_coe.mpr (Finset.mem_image_of_mem lift
      (Finset.mem_filter.mpr ⟨hcC, hhit⟩)), ?_⟩
    have h1 : lift c ∈ S := by dsimp [lift]; rw [dite_eq_left hhit]; exact hhit.choose_spec.1
    have h2 : l2IntervalDist (lift c) c ≤ ε := by
      dsimp [lift]; rw [dite_eq_left hhit]; exact hhit.choose_spec.2
    have htri := l2IntervalDist_triangle (hS f hfS) (hC c hcC) (hS (lift c) h1)
    rw [l2IntervalDist_comm c (lift c)] at htri; linarith
  calc l2CoveringNumber (2 * ε) S
      ≤ (C' : Set (ℝ → ℝ)).encard := (iInf₂_le (C' : Set (ℝ → ℝ)) hC'_sub).trans (iInf_le _ hC'_cov)
    _ = C'.card := Set.encard_coe_eq_coe_finsetCard C'
    _ ≤ C.card := Nat.cast_le.mpr (Finset.card_image_le.trans (Finset.card_filter_le _ _))

end L2MetricEntropy

/-! ### 3. Hölder Taylor Remainder and $L^2([0, 1])$ Metric Entropy Upper Bound -/

section UpperBound

private lemma contDiffOn_iteratedDerivWithin_Icc {n j : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (Set.Icc (0 : ℝ) 1)) (hj : j ≤ n) :
    ContDiffOn ℝ ((n - j : ℕ) : WithTop ℕ∞)
      (iteratedDerivWithin j f (Set.Icc 0 1)) (Set.Icc 0 1) := by
  induction j with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDerivWithin_succ]
    have hle : ((n - (k + 1) : ℕ) : WithTop ℕ∞) + 1 ≤ ((n - k : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (by omega : n - (k + 1) + 1 ≤ n - k)
    exact (ih (by omega)).derivWithin (uniqueDiffOn_Icc zero_lt_one) hle

private lemma iteratedDerivWithin_iteratedDerivWithin_eq (j m : ℕ) (f : ℝ → ℝ) (s : Set ℝ) :
    iteratedDerivWithin m (iteratedDerivWithin j f s) s = iteratedDerivWithin (j + m) f s := by
  induction m with
  | zero => ext y; simp
  | succ k ih => ext y; rw [iteratedDerivWithin_succ, ih, Nat.add_succ, iteratedDerivWithin_succ]

private lemma iteratedDerivWithin_Icc_eq_of_subset {a b : ℝ} (hab : a < b)
    (hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1) {m : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ m g (Set.Icc 0 1)) :
    ∀ k ≤ m, Set.EqOn (iteratedDerivWithin k g (Set.Icc a b))
      (iteratedDerivWithin k g (Set.Icc 0 1)) (Set.Icc a b) := by
  intro k; induction k with
  | zero => intro _ y _; simp
  | succ r ih =>
    intro hr y hy
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ,
      derivWithin_congr (ih (by omega)) (ih (by omega) hy)]
    have hlt : ((r : ℕ) : WithTop ℕ∞) < ((m : ℕ) : WithTop ℕ∞) :=
      Nat.cast_lt.mpr (by omega : r < m)
    have hd := hg.differentiableOn_iteratedDerivWithin hlt (uniqueDiffOn_Icc zero_lt_one)
    exact ((hd _ (hsub hy)).hasDerivWithinAt.mono hsub).derivWithin
      ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt hy)

/-- Lagrange-Hölder Taylor remainder bound on `[0, 1]` for functions in `IsHolderSmoothOn`. -/
theorem isHolderSmoothOn_taylor_remainder {α lam : ℝ} {n j : ℕ} {f : ℝ → ℝ}
    (hf : IsHolderSmoothOn α lam n f) (hα : 0 < α) (hlam : 0 ≤ lam) (hj : j ≤ n)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |iteratedDerivWithin j f (Set.Icc 0 1) x -
      (∑ m ∈ Finset.range (n - j + 1),
        iteratedDerivWithin (j + m) f (Set.Icc 0 1) x₀ * (x - x₀) ^ m / (Nat.factorial m : ℝ))| ≤
      lam * |x - x₀| ^ ((n - j : ℝ) + α) / (Nat.factorial (n - j) : ℝ) := by
  rcases eq_or_ne x x₀ with rfl | hne
  · have hsum : (∑ m ∈ Finset.range (n - j + 1),
        iteratedDerivWithin (j + m) f (Set.Icc 0 1) x * (x - x) ^ m / (Nat.factorial m : ℝ)) =
        iteratedDerivWithin j f (Set.Icc 0 1) x := by
      rw [Finset.sum_eq_single 0] <;> simp (config := { contextual := true }) [zero_pow]
    rw [hsum, sub_self, abs_zero]; positivity
  · rcases eq_or_lt_of_le hj with rfl | hjlt
    · simpa [Nat.sub_self, Finset.range_one] using hf.2.2 x hx x₀ hx₀
    · set k : ℕ := n - j - 1; have hk_eq : k + 1 = n - j := by omega
      have hjk_eq : j + (k + 1) = n := by omega
      let g : ℝ → ℝ := iteratedDerivWithin j f (Set.Icc (0 : ℝ) 1)
      have hg_cd : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g (Set.Icc 0 1) := by
        simpa [hk_eq, g] using contDiffOn_iteratedDerivWithin_Icc hf.1 hj
      have hsub : uIcc x₀ x ⊆ Set.Icc (0 : ℝ) 1 := uIcc_subset_Icc hx₀ hx
      have hg_uIcc : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g (uIcc x₀ x) := hg_cd.mono hsub
      have huIoo_sub : uIoo x₀ x ⊆ uIcc x₀ x := Set.Ioo_subset_Icc_self
      obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange hne.symm
        (hg_uIcc.of_le (by exact_mod_cast Nat.le_succ k))
        ((hg_uIcc.differentiableOn_iteratedDerivWithin
          (by exact_mod_cast Nat.lt_succ_self k) (uniqueDiffOn_uIcc hne.symm)).mono huIoo_sub)
      have hcongr : ∀ m ≤ k + 1, Set.EqOn (iteratedDerivWithin m g (uIcc x₀ x))
          (iteratedDerivWithin m g (Set.Icc 0 1)) (uIcc x₀ x) :=
        iteratedDerivWithin_Icc_eq_of_subset (inf_lt_sup.mpr hne.symm) hsub hg_cd
      have hpoly : taylorWithinEval g k (uIcc x₀ x) x₀ x =
          ∑ m ∈ Finset.range (k + 1),
            iteratedDerivWithin (j + m) f (Set.Icc 0 1) x₀ * (x - x₀) ^ m /
              (Nat.factorial m : ℝ) := by
        rw [taylor_within_apply]; refine Finset.sum_congr rfl (fun m hm ↦ ?_)
        have hm_le : m ≤ k + 1 := by simp only [Finset.mem_range] at hm; omega
        rw [hcongr m hm_le left_mem_uIcc,
          congrFun (iteratedDerivWithin_iteratedDerivWithin_eq j m f (Set.Icc 0 1)) x₀,
          smul_eq_mul]; ring
      have hx'_deriv : iteratedDerivWithin (k + 1) g (uIcc x₀ x) x' =
          iteratedDerivWithin n f (Set.Icc 0 1) x' := by
        rw [hcongr (k + 1) le_rfl (huIoo_sub hx'),
          congrFun (iteratedDerivWithin_iteratedDerivWithin_eq j (k + 1) f (Set.Icc 0 1)) x',
          hjk_eq]
      have hdiff_eq : iteratedDerivWithin j f (Set.Icc 0 1) x -
            (∑ m ∈ Finset.range (n - j + 1),
              iteratedDerivWithin (j + m) f (Set.Icc 0 1) x₀ * (x - x₀) ^ m /
                (Nat.factorial m : ℝ)) =
          (iteratedDerivWithin n f (Set.Icc 0 1) x' -
            iteratedDerivWithin n f (Set.Icc 0 1) x₀) * (x - x₀) ^ (k + 1) /
            (Nat.factorial (k + 1) : ℝ) := by
        change g x - _ = _
        rw [← hk_eq, Finset.sum_range_succ, ← hpoly, ← sub_sub, hrem, hx'_deriv, hjk_eq]; ring
      rw [hdiff_eq, ← hk_eq, abs_div, abs_mul, abs_pow, Nat.abs_cast]
      have hx'_dist : |x' - x₀| ≤ |x - x₀| := by
        rcases lt_trichotomy x₀ x with hlt | rfl | hgt
        · rw [uIoo_of_lt hlt] at hx'
          rw [abs_of_pos (sub_pos.mpr hx'.1), abs_of_pos (sub_pos.mpr hlt)]; linarith [hx'.2]
        · exact absurd rfl hne.symm
        · rw [uIoo_of_gt hgt] at hx'
          rw [abs_of_neg (sub_neg.mpr hx'.2), abs_of_neg (sub_neg.mpr hgt)]; linarith [hx'.1]
      have hhol := (hf.2.2 x' (hsub (huIoo_sub hx')) x₀ hx₀).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hx'_dist hα.le) hlam)
      have hk_cast : ((k + 1 : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by
        rw [hk_eq, Nat.cast_sub hj]
      have hpow_eq : |x - x₀| ^ α * |x - x₀| ^ (k + 1) =
          |x - x₀| ^ (((k + 1 : ℕ) : ℝ) + α) := by
        rw [add_comm ((k + 1 : ℕ) : ℝ) α,
          Real.rpow_add (abs_pos.mpr (sub_ne_zero.mpr hne)), Real.rpow_natCast]
      calc _ ≤ (lam * |x - x₀| ^ α) * |x - x₀| ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hhol (pow_nonneg (abs_nonneg _) _)) (by positivity)
        _ = lam * |x - x₀| ^ (((k + 1 : ℕ) : ℝ) + α) / (Nat.factorial (k + 1) : ℝ) := by
            rw [mul_assoc, hpow_eq]
        _ = lam * |x - x₀| ^ ((n - j : ℝ) + α) / (Nat.factorial (k + 1) : ℝ) := by
            rw [hk_cast]

private noncomputable def dyadicStep (α : ℝ) (n s j : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(s : ℝ) * ((n - j : ℝ) + α))

private lemma dyadicStep_pos (α : ℝ) (n s j : ℕ) : 0 < dyadicStep α n s j :=
  Real.rpow_pos_of_pos zero_lt_two _

private noncomputable def dyadicPred (α : ℝ) (n s : ℕ)
    (st : Fin (2 ^ s) → Fin (n + 1) → ℤ) (k' : Fin (2 ^ (s + 1))) (j : Fin (n + 1)) : ℝ :=
  let k : Fin (2 ^ s) := ⟨k'.1 / 2, by
    have hk_lt : k'.1 < 2 ^ s * 2 := by simpa only [pow_succ] using k'.2
    omega⟩
  let xp : ℝ := (k.1 : ℝ) / (2 : ℝ) ^ s
  let xc : ℝ := (k'.1 : ℝ) / (2 : ℝ) ^ (s + 1)
  ∑ m ∈ (Finset.range (n - j.1 + 1)).attach,
    ((st k ⟨j.1 + m.1, by have := Finset.mem_range.mp m.2; omega⟩ : ℝ) *
      dyadicStep α n s (j.1 + m.1)) / (Nat.factorial m.1 : ℝ) * (xc - xp) ^ m.1

private noncomputable def dyadicStepState (α : ℝ) (n s : ℕ)
    (st : Fin (2 ^ s) → Fin (n + 1) → ℤ) (off : Fin (2 ^ (s + 1)) → Fin (n + 1) → ℤ) :
    Fin (2 ^ (s + 1)) → Fin (n + 1) → ℤ :=
  fun k' j ↦ round (dyadicPred α n s st k' j / dyadicStep α n (s + 1) j.1) + off k' j

private noncomputable def dyadicStateSet (α : ℝ) (n D₀ D : ℕ) :
    (s : ℕ) → Finset (Fin (2 ^ s) → Fin (n + 1) → ℤ)
  | 0 => Fintype.piFinset fun _ : Fin 1 ↦
      Fintype.piFinset fun _ : Fin (n + 1) ↦ Finset.Icc (-(D₀ : ℤ)) (D₀ : ℤ)
  | s + 1 =>
    let validOff : Finset (Fin (2 ^ (s + 1)) → Fin (n + 1) → ℤ) :=
      Fintype.piFinset fun _ : Fin (2 ^ (s + 1)) ↦
        Fintype.piFinset fun _ : Fin (n + 1) ↦ Finset.Icc (-(D : ℤ)) (D : ℤ)
    (dyadicStateSet α n D₀ D s ×ˢ validOff).image (fun p ↦ dyadicStepState α n s p.1 p.2)

private lemma dyadicStateSet_card_le (α : ℝ) (n D₀ D : ℕ) (s : ℕ) :
    (dyadicStateSet α n D₀ D s).card ≤
      (2 * D₀ + 1) ^ (n + 1) * (2 * D + 1) ^ (2 ^ (s + 1) * (n + 1)) := by
  have hIcc : ∀ B : ℕ, (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2 * B + 1 := fun B ↦ by
    rw [Int.card_Icc]; omega
  induction s with
  | zero =>
    simp only [dyadicStateSet, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hIcc, pow_zero, pow_one]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos (2 * D)))
  | succ s ih =>
    simp only [dyadicStateSet]
    have hoff : (Fintype.piFinset fun _ : Fin (2 ^ (s + 1)) ↦
        Fintype.piFinset fun _ : Fin (n + 1) ↦ Finset.Icc (-(D : ℤ)) (D : ℤ)).card =
        (2 * D + 1) ^ (2 ^ (s + 1) * (n + 1)) := by
      simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hIcc, ← pow_mul]; rw [mul_comm (n + 1)]
    calc ((dyadicStateSet α n D₀ D s ×ˢ _).image _).card
        ≤ (dyadicStateSet α n D₀ D s).card * (2 * D + 1) ^ (2 ^ (s + 1) * (n + 1)) :=
          Finset.card_image_le.trans_eq (by rw [Finset.card_product, hoff])
      _ ≤ ((2 * D₀ + 1) ^ (n + 1) * (2 * D + 1) ^ (2 ^ (s + 1) * (n + 1))) *
            (2 * D + 1) ^ (2 ^ (s + 1) * (n + 1)) := Nat.mul_le_mul_right _ ih
      _ = (2 * D₀ + 1) ^ (n + 1) * (2 * D + 1) ^ (2 ^ (s + 2) * (n + 1)) := by
          rw [mul_assoc, ← pow_add]; congr 2; ring_nf

private noncomputable def dyadicIdx (L : ℕ) (x : ℝ) : Fin (2 ^ L) :=
  ⟨min (Nat.floor (x * (2 : ℝ) ^ L)) (2 ^ L - 1), by
    have hpow : 1 ≤ 2 ^ L := Nat.one_le_two_pow; omega⟩

private lemma dyadicIdx_dist_le (L : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |x - ((dyadicIdx L x).1 : ℝ) / (2 : ℝ) ^ L| ≤ (2 : ℝ) ^ (-(L : ℝ)) := by
  have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hpow1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  dsimp only [dyadicIdx]
  by_cases hle : Nat.floor (x * (2 : ℝ) ^ L) ≤ 2 ^ L - 1
  · rw [min_eq_left hle]
    have h1 : (Nat.floor (x * (2 : ℝ) ^ L) : ℝ) / (2 : ℝ) ^ L ≤ x :=
      (div_le_iff₀ h2L).mpr (Nat.floor_le (mul_nonneg hx.1 h2L.le))
    have h2 : x - (Nat.floor (x * (2 : ℝ) ^ L) : ℝ) / (2 : ℝ) ^ L ≤ 1 / (2 : ℝ) ^ L := by
      calc x - (Nat.floor (x * (2 : ℝ) ^ L) : ℝ) / (2 : ℝ) ^ L
          = x * (2 : ℝ) ^ L / (2 : ℝ) ^ L - (Nat.floor (x * (2 : ℝ) ^ L) : ℝ) / (2 : ℝ) ^ L := by
            rw [mul_div_cancel_right₀ x h2L.ne']
        _ = (x * (2 : ℝ) ^ L - (Nat.floor (x * (2 : ℝ) ^ L) : ℝ)) / (2 : ℝ) ^ L :=
            div_sub_div_same _ _ _
        _ ≤ 1 / (2 : ℝ) ^ L := (div_le_div_iff_of_pos_right h2L).mpr
            (by linarith [Nat.lt_floor_add_one (x * (2 : ℝ) ^ L)])
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]; simpa [Real.rpow_neg] using h2
  · rw [min_eq_right (by omega : 2 ^ L - 1 ≤ Nat.floor (x * (2 : ℝ) ^ L))]
    have hgeR : (2 : ℝ) ^ L ≤ x * (2 : ℝ) ^ L := by
      exact_mod_cast (Nat.cast_le.mpr (by omega : 2 ^ L ≤ Nat.floor (x * (2 : ℝ) ^ L))).trans
        (Nat.floor_le (mul_nonneg hx.1 h2L.le))
    have hx1 : x = 1 := le_antisymm hx.2 ((le_mul_iff_one_le_left h2L).mp hgeR)
    have hcast : ((2 ^ L - 1 : ℕ) : ℝ) = (2 : ℝ) ^ L - 1 := by
      rw [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hx1, hcast]
    have heq : (1 : ℝ) - ((2 : ℝ) ^ L - 1) / (2 : ℝ) ^ L = 1 / (2 : ℝ) ^ L := by field_simp; ring
    rw [heq, abs_of_nonneg (by positivity)]; simp [Real.rpow_neg]

private noncomputable def dyadicEvalTaylor (α : ℝ) (n L : ℕ)
    (st : Fin (2 ^ L) → Fin (n + 1) → ℤ) (k : Fin (2 ^ L)) (x : ℝ) : ℝ :=
  ∑ j : Fin (n + 1),
    ((st k j : ℝ) * dyadicStep α n L j.1) / (Nat.factorial j.1 : ℝ) *
      (x - (k.1 : ℝ) / (2 : ℝ) ^ L) ^ j.1

private noncomputable def dyadicApproxFn (α : ℝ) (n L : ℕ)
    (st : Fin (2 ^ L) → Fin (n + 1) → ℤ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) 1 then
    ∑ k : Fin (2 ^ L), if dyadicIdx L x = k then dyadicEvalTaylor α n L st k x else 0
  else 0

private lemma measurable_dyadicIdx (L : ℕ) : Measurable (dyadicIdx L) := by
  refine measurable_to_countable' fun k ↦ ?_
  have heq : dyadicIdx L ⁻¹' {k} =
      (fun x : ℝ ↦ min (Nat.floor (x * (2 : ℝ) ^ L)) (2 ^ L - 1)) ⁻¹' {k.1} := by
    ext x; simp [dyadicIdx, Fin.ext_iff]
  rw [heq]
  exact ((measurable_of_countable (fun m : ℕ ↦ min m (2 ^ L - 1))).comp
    (Nat.measurable_floor.comp (measurable_id.mul_const ((2 : ℝ) ^ L))))
    (measurableSet_singleton k.1)

private lemma memLp_dyadicApproxFn (α : ℝ) (n L : ℕ)
    (st : Fin (2 ^ L) → Fin (n + 1) → ℤ) :
    MemLp (dyadicApproxFn α n L st) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hmeas : Measurable (dyadicApproxFn α n L st) := by
    refine Measurable.ite measurableSet_Icc ?_ measurable_const
    refine Finset.measurable_sum _ (fun k _ ↦ ?_)
    refine Measurable.ite ((measurable_dyadicIdx L) (measurableSet_singleton k)) ?_ measurable_const
    refine Finset.measurable_sum _ (fun j _ ↦ ?_)
    exact ((measurable_id.sub_const ((k.1 : ℝ) / (2 : ℝ) ^ L)).pow_const j.1).const_mul _
  refine MemLp.of_bound hmeas.aestronglyMeasurable (∑ k : Fin (2 ^ L), ∑ j : Fin (n + 1),
    |(st k j : ℝ) * dyadicStep α n L j.1| / (Nat.factorial j.1 : ℝ)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs, dyadicApproxFn, ite_eq_left hx]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ ↦ ?_))
  split_ifs
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ ↦ ?_))
    rw [abs_mul, abs_div, Nat.abs_cast, abs_pow]
    have hxk : |x - (k.1 : ℝ) / (2 : ℝ) ^ L| ≤ 1 := by
      have hk1 : (k.1 : ℝ) / (2 : ℝ) ^ L ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast k.2.le)
      rw [abs_le]; constructor <;>
        linarith [hx.1, hx.2, (by positivity : (0 : ℝ) ≤ (k.1 : ℝ) / (2 : ℝ) ^ L)]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hxk)
  · rw [abs_zero]; exact Finset.sum_nonneg (fun j _ ↦ by positivity)

private lemma round_int_le_ceil {x M : ℝ} (hx : |x| ≤ M) :
    (-(Nat.ceil (M + 1) : ℤ) ≤ round x) ∧ (round x ≤ (Nat.ceil (M + 1) : ℤ)) := by
  have hr := abs_sub_round x; rw [abs_sub_comm] at hr
  have habs : |(round x : ℝ)| ≤ M + 1 := by linarith [abs_sub_abs_le_abs_sub (round x : ℝ) x]
  have hceil : M + 1 ≤ (Nat.ceil (M + 1) : ℝ) := Nat.le_ceil _
  rw [abs_le] at habs
  exact ⟨by exact_mod_cast (by linarith : -(Nat.ceil (M + 1) : ℝ) ≤ (round x : ℝ)),
    by exact_mod_cast (by linarith : (round x : ℝ) ≤ (Nat.ceil (M + 1) : ℝ))⟩

private lemma dyadic_taylor_main_err {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) {n j : ℕ}
    (hj : j ≤ n) {f : ℝ → ℝ} (hf : IsHolderSmoothOn α lam n f) {x₀ x : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) {d_exp : ℝ}
    (hdist : |x - x₀| ≤ (2 : ℝ) ^ (-d_exp)) :
    |iteratedDerivWithin j f (Set.Icc 0 1) x -
      (∑ m ∈ Finset.range (n - j + 1),
        iteratedDerivWithin (j + m) f (Set.Icc 0 1) x₀ * (x - x₀) ^ m /
          (Nat.factorial m : ℝ))| ≤
      lam * (2 : ℝ) ^ (-d_exp * ((n - j : ℝ) + α)) := by
  have htay := isHolderSmoothOn_taylor_remainder hf hα hlam hj hx₀ hx
  have hexp_nn : 0 ≤ (n - j : ℝ) + α :=
    add_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj)) hα.le
  have hpow : |x - x₀| ^ ((n - j : ℝ) + α) ≤ (2 : ℝ) ^ (-d_exp * ((n - j : ℝ) + α)) :=
    (Real.rpow_le_rpow (abs_nonneg _) hdist hexp_nn).trans_eq
      (by rw [← Real.rpow_mul zero_le_two])
  have hfac : (1 : ℝ) ≤ (Nat.factorial (n - j) : ℝ) := by exact_mod_cast Nat.factorial_pos (n - j)
  have hnn : 0 ≤ lam * |x - x₀| ^ ((n - j : ℝ) + α) :=
    mul_nonneg hlam (Real.rpow_nonneg (abs_nonneg _) _)
  calc _ ≤ lam * |x - x₀| ^ ((n - j : ℝ) + α) / (Nat.factorial (n - j) : ℝ) := htay
    _ ≤ lam * |x - x₀| ^ ((n - j : ℝ) + α) / 1 := div_le_div_of_nonneg_left hnn zero_lt_one hfac
    _ ≤ lam * (2 : ℝ) ^ (-d_exp * ((n - j : ℝ) + α)) := by
        rw [div_one]; exact mul_le_mul_of_nonneg_left hpow hlam

private lemma dyadic_taylor_quant_err {α : ℝ} {n s j : ℕ}
    (dq q : ℕ → ℝ) (hq : ∀ m ≤ n - j, |dq m - q m| ≤ dyadicStep α n s (j + m))
    {dx d_exp E : ℝ} (hdist : |dx| ≤ (2 : ℝ) ^ (-d_exp))
    (hE : ∀ m ≤ n - j, -(s : ℝ) * ((n - (j + m) : ℝ) + α) + (-d_exp) * (m : ℝ) ≤ E) :
    |(∑ m ∈ Finset.range (n - j + 1), dq m * dx ^ m / (Nat.factorial m : ℝ)) -
      (∑ m ∈ Finset.range (n - j + 1), q m / (Nat.factorial m : ℝ) * dx ^ m)| ≤
      ((n : ℝ) + 1) * (2 : ℝ) ^ E := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ m ∈ Finset.range (n - j + 1),
          |dq m * dx ^ m / (Nat.factorial m : ℝ) - q m / (Nat.factorial m : ℝ) * dx ^ m|
      ≤ ∑ _ ∈ Finset.range (n - j + 1), (2 : ℝ) ^ E := by
        refine Finset.sum_le_sum (fun m hm ↦ ?_)
        have hm_le : m ≤ n - j := by simp only [Finset.mem_range] at hm; omega
        rw [show dq m * dx ^ m / (Nat.factorial m : ℝ) - q m / (Nat.factorial m : ℝ) * dx ^ m =
            (dq m - q m) * dx ^ m / (Nat.factorial m : ℝ) by ring,
          abs_div, abs_mul, abs_pow, Nat.abs_cast]
        have hfac : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
        have hprod_le : dyadicStep α n s (j + m) * ((2 : ℝ) ^ (-d_exp)) ^ m ≤ (2 : ℝ) ^ E := by
          dsimp only [dyadicStep]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-d_exp)) m, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_add zero_lt_two]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two
            (by simpa only [Nat.cast_add] using hE m hm_le)
        calc |dq m - q m| * |dx| ^ m / (Nat.factorial m : ℝ)
            ≤ |dq m - q m| * |dx| ^ m / 1 :=
              div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac
          _ = |dq m - q m| * |dx| ^ m := div_one _
          _ ≤ dyadicStep α n s (j + m) * ((2 : ℝ) ^ (-d_exp)) ^ m :=
              mul_le_mul (hq m hm_le) (pow_le_pow_left₀ (abs_nonneg _) hdist m)
                (pow_nonneg (abs_nonneg _) _) (dyadicStep_pos _ _ _ _).le
          _ ≤ (2 : ℝ) ^ E := hprod_le
    _ ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ E := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by omega : n - j + 1 ≤ n + 1)) (by positivity)

private lemma dyadic_quantization_exists {M α lam : ℝ} (hM : 1 ≤ M) (hα : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 ≤ lam) (n : ℕ) :
    ∃ (D₀ D : ℕ), ∀ (L : ℕ) {f : ℝ → ℝ}, f ∈ holderDensityFnSet M α lam n →
      ∃ st ∈ dyadicStateSet α n D₀ D L,
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          |f x - dyadicApproxFn α n L st x| ≤
            (lam + (n : ℝ) + 1) * (2 : ℝ) ^ (-(L : ℝ) * ((n : ℝ) + α)) := by
  let K : ℝ := max M lam; let B : ℝ := lam + ((n : ℝ) + 1) * (2 : ℝ) ^ (n + 1)
  refine ⟨Nat.ceil (K + 1), Nat.ceil (B + 1), ?_⟩
  intro L f hf; rw [mem_holderDensityFnSet_iff] at hf
  let trueSt : (s : ℕ) → Fin (2 ^ s) → Fin (n + 1) → ℤ := fun s k j ↦
    round (iteratedDerivWithin j.1 f (Set.Icc 0 1) ((k.1 : ℝ) / (2 : ℝ) ^ s) /
      dyadicStep α n s j.1)
  have hgrid_mem : ∀ (s : ℕ) (k : Fin (2 ^ s)),
      ((k.1 : ℝ) / (2 : ℝ) ^ s) ∈ Set.Icc (0 : ℝ) 1 := fun s k ↦
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast k.2.le)⟩
  have hquant : ∀ (s : ℕ) (k : Fin (2 ^ s)) (j : Fin (n + 1)),
      |iteratedDerivWithin j.1 f (Set.Icc 0 1) ((k.1 : ℝ) / (2 : ℝ) ^ s) -
        (trueSt s k j : ℝ) * dyadicStep α n s j.1| ≤ dyadicStep α n s j.1 := by
    intro s k j; have hstep := dyadicStep_pos α n s j.1
    have hmul := mul_le_mul_of_nonneg_right (abs_sub_round
      (iteratedDerivWithin j.1 f (Set.Icc 0 1) ((k.1 : ℝ) / (2 : ℝ) ^ s) / dyadicStep α n s j.1))
      hstep.le
    rw [show |iteratedDerivWithin j.1 f (Set.Icc 0 1) ((k.1 : ℝ) / (2 : ℝ) ^ s) /
          dyadicStep α n s j.1 - (trueSt s k j : ℝ)| * dyadicStep α n s j.1 =
        |(iteratedDerivWithin j.1 f (Set.Icc 0 1) ((k.1 : ℝ) / (2 : ℝ) ^ s) /
          dyadicStep α n s j.1 - (trueSt s k j : ℝ)) * dyadicStep α n s j.1| by
        rw [abs_mul, abs_of_pos hstep], sub_mul, div_mul_cancel₀ _ hstep.ne'] at hmul
    exact hmul.trans (by linarith)
  have hmem : ∀ s : ℕ, trueSt s ∈ dyadicStateSet α n (Nat.ceil (K + 1)) (Nat.ceil (B + 1)) s := by
    intro s; induction s with
    | zero =>
      simp only [dyadicStateSet, Fintype.mem_piFinset, Finset.mem_Icc]; intro k j
      have hk1 : k.1 = 0 := by omega
      have hk0 : ((k.1 : ℝ) / (2 : ℝ) ^ (0 : ℕ)) = 0 := by simp
      have hderiv_le : |iteratedDerivWithin j.1 f (Set.Icc 0 1) 0| ≤ K := by
        cases h0 : j.1 with
        | zero =>
          simp only [iteratedDerivWithin_zero]; have hf0 := hf.2.1 0 ⟨le_rfl, zero_le_one⟩
          rw [abs_of_nonneg ((inv_nonneg.mpr (by linarith)).trans hf0.1)]
          exact hf0.2.trans (le_max_left M lam)
        | succ m =>
          exact (hf.2.2.2.2.1 (m + 1) (by omega) (by omega) 0 ⟨le_rfl, zero_le_one⟩).trans
            (le_max_right M lam)
      dsimp only [trueSt]; rw [hk0, show dyadicStep α n 0 j.1 = 1 by simp [dyadicStep], div_one]
      exact round_int_le_ceil hderiv_le
    | succ s ih =>
      simp only [dyadicStateSet, Finset.mem_image, Finset.mem_product]
      let off : Fin (2 ^ (s + 1)) → Fin (n + 1) → ℤ := fun k' j ↦
        trueSt (s + 1) k' j - round (dyadicPred α n s (trueSt s) k' j / dyadicStep α n (s + 1) j.1)
      refine ⟨(trueSt s, off), ⟨ih, ?_⟩, ?_⟩
      · simp only [Fintype.mem_piFinset, Finset.mem_Icc]; intro k' j
        let k : Fin (2 ^ s) := ⟨k'.1 / 2, by
          have hk_lt : k'.1 < 2 ^ s * 2 := by simpa only [pow_succ] using k'.2
          omega⟩
        let xp : ℝ := (k.1 : ℝ) / (2 : ℝ) ^ s; let xc : ℝ := (k'.1 : ℝ) / (2 : ℝ) ^ (s + 1)
        have hstep_pos := dyadicStep_pos α n (s + 1) j.1
        have hdist : |xc - xp| ≤ (2 : ℝ) ^ (-((s + 1 : ℕ) : ℝ)) := by
          have hxc : xc =
              (2 * ((k'.1 / 2 : ℕ) : ℝ) + ((k'.1 % 2 : ℕ) : ℝ)) / (2 : ℝ) ^ (s + 1) := by
            dsimp [xc]; congr 1; exact_mod_cast (Nat.div_add_mod k'.1 2).symm
          have heq : xc - xp = ((k'.1 % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (s + 1) := by
            rw [hxc]; dsimp [xp, k]; rw [pow_succ' (2 : ℝ) s]; field_simp; ring
          rw [heq, abs_of_nonneg (by positivity), Real.rpow_neg zero_le_two,
            Real.rpow_natCast, ← one_div]
          exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k'.1 % 2 ≤ 1))
            (by positivity)
        have h1 : |iteratedDerivWithin j.1 f (Set.Icc 0 1) xc -
              (∑ m ∈ Finset.range (n - j.1 + 1),
                iteratedDerivWithin (j.1 + m) f (Set.Icc 0 1) xp * (xc - xp) ^ m /
                  (Nat.factorial m : ℝ))| ≤ lam * dyadicStep α n (s + 1) j.1 :=
          (dyadic_taylor_main_err hα hlam (by omega : j.1 ≤ n) hf.2.2.2
            (hgrid_mem s k) (hgrid_mem (s + 1) k') hdist).trans_eq (by dsimp [dyadicStep])
        have hj_le : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
        have h2 := dyadic_taylor_quant_err (α := α) (n := n) (s := s) (j := j.1)
          (dq := fun m ↦ iteratedDerivWithin (j.1 + m) f (Set.Icc 0 1) xp)
          (q := fun m ↦ if hm : j.1 + m < n + 1 then
            (trueSt s k ⟨j.1 + m, hm⟩ : ℝ) * dyadicStep α n s (j.1 + m) else 0)
          (fun m hm ↦ by
            have hjm : j.1 + m ≤ n := by omega
            have hm' : j.1 + m < n + 1 := Nat.lt_succ_of_le hjm
            rw [dite_eq_left hm']; exact hquant s k ⟨j.1 + m, hm'⟩)
          hdist (E := (n + 1 : ℝ) - ((s + 1 : ℕ) : ℝ) * ((n - j.1 : ℝ) + α))
          (fun m hm ↦ by
            have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            have hj_nn : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
            push_cast
            ring_nf
            linarith [hα1, hm_nn, hj_nn])
        have hq_eq : (∑ m ∈ Finset.range (n - j.1 + 1),
              (if hm : j.1 + m < n + 1 then
                (trueSt s k ⟨j.1 + m, hm⟩ : ℝ) * dyadicStep α n s (j.1 + m) else 0) /
                (Nat.factorial m : ℝ) * (xc - xp) ^ m) = dyadicPred α n s (trueSt s) k' j := by
          dsimp only [dyadicPred]; rw [← Finset.sum_attach]
          refine Finset.sum_congr rfl (fun m _ ↦ ?_)
          have hm' : j.1 + m.1 < n + 1 := by have := Finset.mem_range.mp m.2; omega
          rw [dite_eq_left hm']
        rw [hq_eq, Real.rpow_sub zero_lt_two, Real.rpow_add zero_lt_two,
          Real.rpow_natCast, Real.rpow_one] at h2
        have hpred_err : |iteratedDerivWithin j.1 f (Set.Icc 0 1) xc -
            dyadicPred α n s (trueSt s) k' j| ≤ B * dyadicStep α n (s + 1) j.1 := by
          have h2' : |∑ m ∈ Finset.range (n - j.1 + 1),
                iteratedDerivWithin (j.1 + m) f (Set.Icc 0 1) xp * (xc - xp) ^ m /
                  (Nat.factorial m : ℝ) - dyadicPred α n s (trueSt s) k' j| ≤
              ((n : ℝ) + 1) * ((2 : ℝ) ^ (n + 1) * dyadicStep α n (s + 1) j.1) := by
            refine h2.trans_eq ?_; dsimp [dyadicStep]
            rw [div_eq_mul_inv, ← Real.rpow_neg zero_le_two, ← pow_succ, neg_mul]
          calc _ ≤ _ := abs_sub_le _ _ _
            _ ≤ lam * dyadicStep α n (s + 1) j.1 +
                  ((n : ℝ) + 1) * ((2 : ℝ) ^ (n + 1) * dyadicStep α n (s + 1) j.1) :=
                add_le_add h1 h2'
            _ = B * dyadicStep α n (s + 1) j.1 := by dsimp [B]; ring
        have hdiv : |iteratedDerivWithin j.1 f (Set.Icc 0 1) xc / dyadicStep α n (s + 1) j.1 -
            dyadicPred α n s (trueSt s) k' j / dyadicStep α n (s + 1) j.1| ≤ B := by
          rw [← sub_div, abs_div, abs_of_pos hstep_pos]; exact (div_le_iff₀ hstep_pos).mpr hpred_err
        have hr1 := abs_sub_round
          (iteratedDerivWithin j.1 f (Set.Icc 0 1) xc / dyadicStep α n (s + 1) j.1)
        have hr2 := abs_sub_round (dyadicPred α n s (trueSt s) k' j / dyadicStep α n (s + 1) j.1)
        rw [abs_sub_comm] at hr1
        have hoff_abs : |(off k' j : ℝ)| ≤ B + 1 := by
          dsimp only [off, trueSt]; rw [Int.cast_sub]
          have h12 := abs_sub_le
            (round (iteratedDerivWithin j.1 f (Set.Icc 0 1) xc / dyadicStep α n (s + 1) j.1) : ℝ)
            (iteratedDerivWithin j.1 f (Set.Icc 0 1) xc / dyadicStep α n (s + 1) j.1)
            (round (dyadicPred α n s (trueSt s) k' j / dyadicStep α n (s + 1) j.1) : ℝ)
          have h23 := abs_sub_le
            (iteratedDerivWithin j.1 f (Set.Icc 0 1) xc / dyadicStep α n (s + 1) j.1)
            (dyadicPred α n s (trueSt s) k' j / dyadicStep α n (s + 1) j.1)
            (round (dyadicPred α n s (trueSt s) k' j / dyadicStep α n (s + 1) j.1) : ℝ)
          linarith
        have hceil : B + 1 ≤ (Nat.ceil (B + 1) : ℝ) := Nat.le_ceil _
        rw [abs_le] at hoff_abs
        exact ⟨by exact_mod_cast (by linarith : -(Nat.ceil (B + 1) : ℝ) ≤ (off k' j : ℝ)),
          by exact_mod_cast (by linarith : (off k' j : ℝ) ≤ (Nat.ceil (B + 1) : ℝ))⟩
      · ext k' j; dsimp only [dyadicStepState, off]; exact add_sub_cancel _ _
  refine ⟨trueSt L, hmem L, ?_⟩; intro x hx
  let k : Fin (2 ^ L) := dyadicIdx L x; let xk : ℝ := (k.1 : ℝ) / (2 : ℝ) ^ L
  have happ : dyadicApproxFn α n L (trueSt L) x = dyadicEvalTaylor α n L (trueSt L) k x := by
    rw [dyadicApproxFn, ite_eq_left hx, Finset.sum_eq_single k]
    · simp [k]
    · intro k' _ hk'; simp [k, Ne.symm hk']
    · simp
  rw [happ]; have hdist := dyadicIdx_dist_le L hx
  have h1 := dyadic_taylor_main_err hα hlam (Nat.zero_le n) hf.2.2.2 (hgrid_mem L k) hx hdist
  simp only [iteratedDerivWithin_zero, Nat.sub_zero, CharP.cast_eq_zero, sub_zero, zero_add] at h1
  have h2 := dyadic_taylor_quant_err (j := 0) (s := L)
    (dq := fun m ↦ iteratedDerivWithin m f (Set.Icc 0 1) xk)
    (q := fun m ↦ if hm : m < n + 1 then (trueSt L k ⟨m, hm⟩ : ℝ) * dyadicStep α n L m else 0)
    (fun m hm ↦ by
      have hm' : m < n + 1 := Nat.lt_succ_of_le (Nat.sub_zero n ▸ hm)
      rw [dite_eq_left hm']; simpa using hquant L k ⟨m, hm'⟩)
    hdist (E := -(L : ℝ) * ((n : ℝ) + α))
    (fun m hm ↦ by
      have hm_le : (m : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.sub_zero n ▸ hm : m ≤ n)
      push_cast
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      nlinarith)
  simp only [Nat.sub_zero] at h2
  have hq_eq : (∑ m ∈ Finset.range (n + 1),
        (if hm : m < n + 1 then (trueSt L k ⟨m, hm⟩ : ℝ) * dyadicStep α n L m else 0) /
          (Nat.factorial m : ℝ) * (x - xk) ^ m) = dyadicEvalTaylor α n L (trueSt L) k x := by
    dsimp only [dyadicEvalTaylor]
    rw [Finset.sum_fin_eq_sum_range (c := fun j : Fin (n + 1) ↦
      ((trueSt L k j : ℝ) * dyadicStep α n L j.1) / (Nat.factorial j.1 : ℝ) *
        (x - (k.1 : ℝ) / (2 : ℝ) ^ L) ^ j.1)]
    refine Finset.sum_congr rfl (fun m _ ↦ ?_)
    dsimp only [xk]; split_ifs <;> ring
  rw [hq_eq] at h2
  calc _ ≤ _ := abs_sub_le _ _ _
    _ ≤ lam * (2 : ℝ) ^ (-(L : ℝ) * ((n : ℝ) + α)) +
          ((n : ℝ) + 1) * (2 : ℝ) ^ (-(L : ℝ) * ((n : ℝ) + α)) := add_le_add h1 h2
    _ = (lam + (n : ℝ) + 1) * (2 : ℝ) ^ (-(L : ℝ) * ((n : ℝ) + α)) := by ring

private lemma dyadic_cover_card_bound {M α lam : ℝ} (hM : 1 ≤ M) (hα : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 ≤ lam) (n : ℕ) :
    ∃ (D₀ D : ℕ), ∀ {ε : ℝ} (_hε : 0 < ε) (L : ℕ),
      (2 * (lam + (n : ℝ) + 1) / ε) ^ (1 / ((n : ℝ) + α)) ≤ (2 : ℝ) ^ L →
      l2CoveringNumber ε (holderDensityFnSet M α lam n) ≤
        ((2 * D₀ + 1) ^ (n + 1) * (2 * D + 1) ^ (2 ^ (L + 1) * (n + 1)) : ℕ) := by
  classical
  obtain ⟨D₀, D, hquant⟩ := dyadic_quantization_exists hM hα hα1 hlam n
  refine ⟨D₀, D, ?_⟩; intro ε _hε L h2L
  let C₁ : ℝ := lam + (n : ℝ) + 1; have hC₁ : 0 < C₁ := by positivity
  let r : ℝ := (n : ℝ) + α; have hr : 0 < r := by positivity
  let C_L : Finset (ℝ → ℝ) := (dyadicStateSet α n D₀ D L).image (dyadicApproxFn α n L)
  have hcov : ∀ f ∈ holderDensityFnSet M α lam n, ∃ c ∈ C_L, l2IntervalDist f c ≤ ε / 2 := by
    intro f hf; obtain ⟨st, hst, hbound⟩ := hquant L hf
    refine ⟨dyadicApproxFn α n L st, Finset.mem_image_of_mem (dyadicApproxFn α n L) hst, ?_⟩
    refine (l2IntervalDist_le_of_integrableOn
      (((memLp_of_isHolderDensityFn hf).sub (memLp_dyadicApproxFn α n L st)).integrable_sq)
      hbound).trans ?_
    have hpow_le : (2 * C₁ / ε) ≤ (2 : ℝ) ^ ((L : ℝ) * r) := by
      calc (2 * C₁ / ε) = ((2 * C₁ / ε) ^ (1 / r)) ^ r := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one]
        _ ≤ ((2 : ℝ) ^ L) ^ r := Real.rpow_le_rpow (by positivity) h2L hr.le
        _ = (2 : ℝ) ^ ((L : ℝ) * r) := by
            rw [← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul zero_le_two]
    rw [neg_mul, Real.rpow_neg zero_le_two]
    calc C₁ * ((2 : ℝ) ^ ((L : ℝ) * r))⁻¹
        ≤ C₁ * (2 * C₁ / ε)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow_le) hC₁.le
      _ = ε / 2 := by field_simp
  have hle : l2CoveringNumber ε (holderDensityFnSet M α lam n) ≤ C_L.card := by
    simpa [two_mul] using l2CoveringNumber_two_mul_le_external
      (fun _ hf ↦ memLp_of_isHolderDensityFn hf)
      (fun c hc ↦ by
        dsimp only [C_L] at hc
        rcases Finset.mem_image.mp hc with ⟨st, _, rfl⟩
        exact memLp_dyadicApproxFn α n L st)
      hcov
  have hcard : C_L.card ≤ (2 * D₀ + 1) ^ (n + 1) * (2 * D + 1) ^ (2 ^ (L + 1) * (n + 1)) := by
    dsimp only [C_L]; exact Finset.card_image_le.trans (dyadicStateSet_card_le α n D₀ D L)
  exact hle.trans (Nat.cast_le.mpr hcard)

/-- For every `ε > 0`, the `ε`-covering number of `holderDensityFnSet M α lam n` is finite. -/
theorem l2CoveringNumber_holder_ne_top {M α lam : ℝ} (hM : 1 ≤ M) (hα : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 ≤ lam) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    l2CoveringNumber ε (holderDensityFnSet M α lam n) ≠ ⊤ := by
  obtain ⟨D₀, D, hbound⟩ := dyadic_cover_card_bound hM hα hα1 hlam n
  let Y : ℝ := max 1 ((2 * (lam + (n : ℝ) + 1) / ε) ^ (1 / ((n : ℝ) + α)))
  let L : ℕ := Nat.clog 2 (Nat.ceil Y)
  have h2L : (2 * (lam + (n : ℝ) + 1) / ε) ^ (1 / ((n : ℝ) + α)) ≤ (2 : ℝ) ^ L := by
    calc _ ≤ Y := le_max_right _ _
      _ ≤ (Nat.ceil Y : ℝ) := Nat.le_ceil Y
      _ ≤ ((2 ^ L : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_pow_clog one_lt_two _)
      _ = (2 : ℝ) ^ L := by simp
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hbound hε L h2L)

/-- Constructive Kolmogorov–Tikhomirov / Lorentz $L^2([0, 1])$ metric entropy upper bound:
for `1 ≤ M`, `0 < α ≤ 1`, `0 ≤ lam`, and `n : ℕ`, there exist `G > 0` and `ε₀ > 0` such that
$\log N_2(\varepsilon) \le G \varepsilon^{-1 / (n + \alpha)}$ for all `0 < ε < ε₀`. -/
theorem l2CoveringNumber_holder_upper {M α lam : ℝ} (hM : 1 ≤ M) (hα : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 ≤ lam) (n : ℕ) :
    ∃ G > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      l2CoveringNumber ε (holderDensityFnSet M α lam n) ≠ ⊤ ∧
        Real.log ((l2CoveringNumber ε (holderDensityFnSet M α lam n)).toNat : ℝ) ≤
          G * ε ^ (-(1 / ((n : ℝ) + α))) := by
  obtain ⟨D₀, D, hbound⟩ := dyadic_cover_card_bound hM hα hα1 hlam n
  let C₁ : ℝ := lam + (n : ℝ) + 1; have hC₁ : 0 < C₁ := by positivity
  let r : ℝ := (n : ℝ) + α; have hr : 0 < r := by positivity
  let Q₀ : ℕ := (2 * D₀ + 1) ^ (n + 1); let Q : ℕ := 2 * D + 1
  have hQ₀_pos : 1 ≤ Q₀ := Nat.one_le_pow _ _ (by omega); have hQ_pos : 1 ≤ Q := by omega
  let A : ℝ := (2 * C₁) ^ (1 / r); have hA_pos : 0 < A := by positivity
  let G : ℝ := (Real.log (Q₀ : ℝ) + 8 * ((n : ℝ) + 1) * Real.log (Q : ℝ)) * A + 1
  have hlog0 : 0 ≤ Real.log (Q₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hQ₀_pos)
  have hlogQ : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ_pos)
  refine ⟨G, by positivity, 2 * C₁, by positivity, ?_⟩
  intro ε hε hε₀; refine ⟨l2CoveringNumber_holder_ne_top hM hα hα1 hlam n hε, ?_⟩
  classical
  let Y : ℝ := (2 * C₁ / ε) ^ (1 / r)
  have hY_gt : 1 < Y := Real.one_lt_rpow ((one_lt_div hε).mpr hε₀) (by positivity)
  have hY_ex : ∃ k : ℕ, Y ≤ (2 : ℝ) ^ k := by
    refine ⟨Nat.clog 2 (Nat.ceil Y), ?_⟩
    calc Y ≤ (Nat.ceil Y : ℝ) := Nat.le_ceil Y
      _ ≤ ((2 ^ Nat.clog 2 (Nat.ceil Y) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.le_pow_clog one_lt_two _)
      _ = (2 : ℝ) ^ Nat.clog 2 (Nat.ceil Y) := by simp
  let L : ℕ := Nat.find hY_ex
  have h2L_ge : Y ≤ (2 : ℝ) ^ L := Nat.find_spec hY_ex
  have h2L_le : (2 : ℝ) ^ L ≤ 4 * Y := by
    rcases eq_or_ne L 0 with hL0 | hL0
    · rw [hL0, pow_zero]; linarith
    · obtain ⟨L', hL'⟩ := Nat.exists_eq_succ_of_ne_zero hL0
      have hlt : (2 : ℝ) ^ L' < Y := by
        by_contra! hge
        exact Nat.find_min hY_ex (by omega : L' < L) hge
      rw [hL', pow_succ']; linarith
  have hne_top := l2CoveringNumber_holder_ne_top hM hα hα1 hlam n hε
  set N : ℕ := (l2CoveringNumber ε (holderDensityFnSet M α lam n)).toNat
  rcases eq_or_ne N 0 with hN0 | hN0
  · simp only [hN0, Nat.cast_zero, Real.log_zero]; positivity
  · have hN_le_enat : (N : ℕ∞) ≤ ((Q₀ * Q ^ (2 ^ (L + 1) * (n + 1)) : ℕ) : ℕ∞) := by
      dsimp only [N, Q₀, Q]; rw [ENat.natCast_toNat hne_top]; exact hbound hε L h2L_ge
    have hN_real : (N : ℝ) ≤ (Q₀ : ℝ) * (Q : ℝ) ^ (2 ^ (L + 1) * (n + 1)) := by
      exact_mod_cast Nat.cast_le.mp hN_le_enat
    have hlog_le : Real.log (N : ℝ) ≤
        Real.log (Q₀ : ℝ) + ((2 ^ (L + 1) * (n + 1) : ℕ) : ℝ) * Real.log (Q : ℝ) :=
      (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hN0) hN_real).trans_eq
        (by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow])
    have hY_eq : Y = A * ε ^ (-(1 / r)) := by
      dsimp only [Y, A]; rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hε.le),
        Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]
    have hpow_bound : ((2 ^ (L + 1) * (n + 1) : ℕ) : ℝ) ≤ 8 * ((n : ℝ) + 1) * Y := by
      push_cast; rw [pow_succ']
      calc (2 * (2 : ℝ) ^ L) * ((n : ℝ) + 1) ≤ (8 * Y) * ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 8 * ((n : ℝ) + 1) * Y := by ring
    calc Real.log (N : ℝ)
        ≤ Real.log (Q₀ : ℝ) + ((2 ^ (L + 1) * (n + 1) : ℕ) : ℝ) * Real.log (Q : ℝ) := hlog_le
      _ ≤ Real.log (Q₀ : ℝ) * (A * ε ^ (-(1 / r))) +
            (8 * ((n : ℝ) + 1) * (A * ε ^ (-(1 / r)))) * Real.log (Q : ℝ) :=
          add_le_add (le_mul_of_one_le_right hlog0 (by rw [← hY_eq]; exact hY_gt.le))
            (mul_le_mul_of_nonneg_right (by rw [← hY_eq]; exact hpow_bound) hlogQ)
      _ = (Real.log (Q₀ : ℝ) + 8 * ((n : ℝ) + 1) * Real.log (Q : ℝ)) * A * ε ^ (-(1 / r)) := by ring
      _ ≤ G * ε ^ (-(1 / r)) := by
          dsimp [G]; have : 0 ≤ ε ^ (-(1 / r)) := Real.rpow_nonneg hε.le _; nlinarith

end UpperBound


end Papers.arxiv_2408_14949
