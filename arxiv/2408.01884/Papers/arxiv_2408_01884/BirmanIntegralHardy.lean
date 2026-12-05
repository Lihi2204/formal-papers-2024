module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Michael M. H. Pang,
   "Optimal power‐weighted Birman–Hardy–Rellich‐type inequalities on finite intervals and
   annuli", arXiv:2408.01884, https://arxiv.org/abs/2408.01884, DOI:
   https://doi.org/10.1112/blms.70063. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2408_01884.IntegralHardy
public import Papers.arxiv_2408_01884.TranscendentalRoot

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Iterated and Reflected Power-Weighted Birman--Hardy Integral Inequalities

This module formalizes Theorem 2.4 (`\lb{t2.4}`) and Remark 2.5 (`\lb{r2.5}`) from Section 2 of
Fritz Gesztesy and Michael M. H. Pang, *Optimal Power-Weighted Birman--Hardy--Rellich-type
Inequalities on Finite Intervals and Annuli* (`arXiv:2408.01884`), together with their unified
all-`α` extensions valid across all four parameter regimes of `optimalIntegralHardyConst`, under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2408.01884».iteratedIntegralAbs`,
  `Papers.«arxiv-2408.01884».iteratedIntegralAbs_zero`,
  `Papers.«arxiv-2408.01884».iteratedIntegralAbs_succ`,
  `Papers.«arxiv-2408.01884».iteratedIntegralAbs_nonneg`,
  `Papers.«arxiv-2408.01884».continuousOn_iteratedIntegralAbs`,
  `Papers.«arxiv-2408.01884».iteratedIntegralAbs_mem_Linfty`,
  `Papers.«arxiv-2408.01884».iteratedIntegralAbs_mem_L2`:
  iterated lower-limit Hardy integrals and their continuity, `L^∞`, and `L^2` regularity on
  `(a, b)`.
* `Papers.«arxiv-2408.01884».birmanHardy_integral_ineq_allAlpha`,
  `Papers.«arxiv-2408.01884».birmanHardy_integral_ineq`:
  higher-order power-weighted Birman--Hardy integral inequalities on `(a, b)`.
* `Papers.«arxiv-2408.01884».iteratedIntegralUpperAbs`,
  `Papers.«arxiv-2408.01884».iteratedIntegralUpperAbs_zero`,
  `Papers.«arxiv-2408.01884».iteratedIntegralUpperAbs_succ`,
  `Papers.«arxiv-2408.01884».iteratedIntegralAbs_comp_sub_left`:
  iterated upper-limit Hardy integrals and their reflection identity.
* `Papers.«arxiv-2408.01884».integralHardy_upper_ineq_allAlpha`,
  `Papers.«arxiv-2408.01884».integralHardy_upper_ineq`,
  `Papers.«arxiv-2408.01884».birmanHardy_integral_upper_ineq_allAlpha`,
  `Papers.«arxiv-2408.01884».birmanHardy_integral_upper_ineq`:
  reflected upper-limit integral Hardy and Birman--Hardy inequalities on `(a, b)`.

## Source correspondence

* Theorem `\lb{t2.4}` (eqs. `\lb{1.9}`, `\lb{2.24}`--`\lb{2.29}`): `iteratedIntegralAbs`,
  `continuousOn_iteratedIntegralAbs`, `iteratedIntegralAbs_mem_Linfty`,
  `iteratedIntegralAbs_mem_L2`, `birmanHardy_integral_ineq`, `birmanHardy_integral_ineq_allAlpha`.
* Remark `\lb{r2.5}` (eqs. `\lb{2.30}`--`\lb{2.33}`): `iteratedIntegralUpperAbs`,
  `iteratedIntegralAbs_comp_sub_left`, `integralHardy_upper_ineq`,
  `birmanHardy_integral_upper_ineq`, and all-`α` versions.

## Formalization Notes

* Consistent with `TranscendentalRoot.lean`, the shifted trigonometric root equation `\lb{2.26}`
  admits a unique solution if and only if `(α - (2 * j - 1)) * log (b / a) < 2`. The exact
  trigonometric formulas of Theorem `\lb{t2.4}` and Remark `\lb{r2.5}` hold under these sharp
  thresholds for `1 ≤ j ≤ m`, and the `_allAlpha` counterparts extend every inequality
  unconditionally to all `α : ℝ` using `optimalIntegralHardyConst`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2408_01884

/-! ### Private measure-theoretic helpers -/

private lemma integral_Ioo_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ x in Ioo a b, g x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma integrableOn_Ioo_comp_sub_left {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo a b) volume) :
    IntegrableOn (fun x ↦ g (a + b - x)) (Ioo a b) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
  have hint : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hg
  have hcomp := (hint.comp_sub_left (a + b)).symm
  simpa only [add_sub_cancel_right, add_sub_cancel_left] using hcomp

/-! ### Iterated Birman--Hardy integral inequalities -/

/-- Iterated lower-limit Hardy integral `h_j`: `h_0(x) = ‖h x‖` and
`h_{j+1}(x) = ∫ t in a..x, h_j(t)`. -/
noncomputable def iteratedIntegralAbs {𝕜 : Type*} [RCLike 𝕜] (a : ℝ) (h : ℝ → 𝕜) :
    ℕ → ℝ → ℝ
  | 0, x => ‖h x‖
  | j + 1, x => ∫ t in a..x, iteratedIntegralAbs a h j t

/-- Base case `j = 0` of `iteratedIntegralAbs`. -/
@[simp]
theorem iteratedIntegralAbs_zero {𝕜 : Type*} [RCLike 𝕜] (a : ℝ) (h : ℝ → 𝕜) (x : ℝ) :
    iteratedIntegralAbs a h 0 x = ‖h x‖ := by
  rw [iteratedIntegralAbs]

/-- Inductive step `j + 1` of `iteratedIntegralAbs`. -/
@[simp]
theorem iteratedIntegralAbs_succ {𝕜 : Type*} [RCLike 𝕜] (a : ℝ) (h : ℝ → 𝕜) (j : ℕ) (x : ℝ) :
    iteratedIntegralAbs a h (j + 1) x = ∫ t in a..x, iteratedIntegralAbs a h j t := by
  rw [iteratedIntegralAbs]

/-- Nonnegativity of `iteratedIntegralAbs a h j x` for every `j : ℕ` and `a ≤ x`. -/
theorem iteratedIntegralAbs_nonneg {𝕜 : Type*} [RCLike 𝕜] {a x : ℝ} (hax : a ≤ x)
    (h : ℝ → 𝕜) : ∀ j : ℕ, 0 ≤ iteratedIntegralAbs a h j x
  | 0 => by
      rw [iteratedIntegralAbs_zero]
      exact norm_nonneg (h x)
  | j + 1 => by
      rw [iteratedIntegralAbs_succ]
      exact intervalIntegral.integral_nonneg hax fun _ ht ↦
        iteratedIntegralAbs_nonneg ht.1 h j

/-- Continuity of `iteratedIntegralAbs a h j` on `[a, b]` for every `1 ≤ j` whenever
`h ∈ L²((a, b); 𝕜)`. -/
theorem continuousOn_iteratedIntegralAbs {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ} (hab : a ≤ b)
    {h : ℝ → 𝕜} (hh : IntegrableOn (fun x ↦ ‖h x‖ ^ 2) (Ioo a b) volume) :
    ∀ {j : ℕ}, 1 ≤ j → ContinuousOn (iteratedIntegralAbs a h j) (Icc a b)
  | 0, hj => absurd hj (by decide)
  | 1, _ => by
      have hint := intervalIntegrable_norm_of_integrableOn_sq hab hh
      have hfn : iteratedIntegralAbs a h 1 = fun x ↦ ∫ t in a..x, ‖h t‖ :=
        funext fun x ↦ by rw [iteratedIntegralAbs_succ]; simp only [iteratedIntegralAbs_zero]
      rw [hfn]
      simpa only [uIcc_of_le hab] using
        intervalIntegral.continuousOn_primitive_interval' hint
          (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)
  | j + 2, _ => by
      have hprev : ContinuousOn (iteratedIntegralAbs a h (j + 1)) (Icc a b) :=
        continuousOn_iteratedIntegralAbs hab hh (Nat.succ_le_succ (Nat.zero_le j))
      have hfn : iteratedIntegralAbs a h (j + 2) =
          fun x ↦ ∫ t in a..x, iteratedIntegralAbs a h (j + 1) t :=
        funext fun x ↦ iteratedIntegralAbs_succ a h (j + 1) x
      rw [hfn]
      simpa only [uIcc_of_le hab] using
        intervalIntegral.continuousOn_primitive_interval' (hprev.intervalIntegrable_of_Icc hab)
          (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)

/-- Essential boundedness `iteratedIntegralAbs a h j ∈ L^∞((a, b))` for every `1 ≤ j` whenever
`h ∈ L²((a, b); 𝕜)`. -/
theorem iteratedIntegralAbs_mem_Linfty {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ} (hab : a ≤ b)
    {h : ℝ → 𝕜} (hh : IntegrableOn (fun x ↦ ‖h x‖ ^ 2) (Ioo a b) volume) {j : ℕ}
    (hj : 1 ≤ j) :
    MemLp (iteratedIntegralAbs a h j) ⊤ (volume.restrict (Ioo a b)) := by
  have hcont := continuousOn_iteratedIntegralAbs hab hh hj
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine MeasureTheory.memLp_top_of_bound
    ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Ioo_subset_Icc_self hx)

/-- Square-integrability of `iteratedIntegralAbs a h j` on `(a, b)` for every `j : ℕ` whenever
`h ∈ L²((a, b); 𝕜)`. -/
theorem iteratedIntegralAbs_mem_L2 {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ} (hab : a ≤ b)
    {h : ℝ → 𝕜} (hh : IntegrableOn (fun x ↦ ‖h x‖ ^ 2) (Ioo a b) volume) (j : ℕ) :
    IntegrableOn (fun x ↦ (iteratedIntegralAbs a h j x) ^ 2) (Ioo a b) volume := by
  cases j with
  | zero => simpa only [iteratedIntegralAbs_zero] using hh
  | succ k =>
      have hcont := continuousOn_iteratedIntegralAbs hab hh (Nat.succ_le_succ (Nat.zero_le k))
      exact (hcont.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- Unified higher-order power-weighted Birman--Hardy integral inequality on `(a, b)` valid for
every `0 < a < b`, every `α : ℝ`, every `m : ℕ`, and every `h ∈ L²((a, b); 𝕜)`. -/
theorem birmanHardy_integral_ineq_allAlpha {𝕜 : Type*} [RCLike 𝕜] {α a b : ℝ} (ha : 0 < a)
    (hab : a < b) (m : ℕ) {h : ℝ → 𝕜}
    (hh : IntegrableOn (fun x ↦ ‖h x‖ ^ 2) (Ioo a b) volume) :
    (∏ j ∈ Finset.Icc 1 m, optimalIntegralHardyConst (α - 2 * ((j : ℝ) - 1)) a b) *
      ∫ x in Ioo a b, x ^ (α - 2 * (m : ℝ)) * (iteratedIntegralAbs a h m x) ^ 2 ≤
        ∫ x in Ioo a b, x ^ α * ‖h x‖ ^ 2 := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      have hprod_nn :
          0 ≤ ∏ j ∈ Finset.Icc 1 m, optimalIntegralHardyConst (α - 2 * ((j : ℝ) - 1)) a b :=
        Finset.prod_nonneg fun j _ ↦ (optimalIntegralHardyConst_pos ha hab).le
      have hmem : IntegrableOn (fun x ↦ ‖iteratedIntegralAbs a h m x‖ ^ 2) (Ioo a b) volume := by
        simpa only [Real.norm_eq_abs, sq_abs] using iteratedIntegralAbs_mem_L2 hab.le hh m
      have hstep := integralHardy_ineq_allAlpha (α := α - 2 * (m : ℝ)) ha hab hmem
      have hnorm_rhs :
          ∫ x in Ioo a b, x ^ (α - 2 * (m : ℝ)) * ‖iteratedIntegralAbs a h m x‖ ^ 2 =
          ∫ x in Ioo a b, x ^ (α - 2 * (m : ℝ)) * (iteratedIntegralAbs a h m x) ^ 2 := by
        simp only [Real.norm_eq_abs, sq_abs]
      have hnorm_lhs :
          ∫ x in Ioo a b, x ^ (α - 2 * (m : ℝ) - 2) *
            (∫ t in a..x, ‖iteratedIntegralAbs a h m t‖) ^ 2 =
          ∫ x in Ioo a b, x ^ (α - 2 * ((m + 1 : ℕ) : ℝ)) *
            (iteratedIntegralAbs a h (m + 1) x) ^ 2 := by
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        have hexp : α - 2 * (m : ℝ) - 2 = α - 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        have hinner : ∫ t in a..x, ‖iteratedIntegralAbs a h m t‖ =
            iteratedIntegralAbs a h (m + 1) x := by
          rw [iteratedIntegralAbs_succ]
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le hx.1.le] at ht
          rw [Real.norm_of_nonneg (iteratedIntegralAbs_nonneg ht.1 h m)]
        rw [hexp, hinner]
      rw [hnorm_lhs, hnorm_rhs] at hstep
      have hprod_step :
          ∏ j ∈ Finset.Icc 1 (m + 1), optimalIntegralHardyConst (α - 2 * ((j : ℝ) - 1)) a b =
          (∏ j ∈ Finset.Icc 1 m, optimalIntegralHardyConst (α - 2 * ((j : ℝ) - 1)) a b) *
            optimalIntegralHardyConst (α - 2 * (m : ℝ)) a b := by
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hIcc, Finset.prod_insert hnotmem, mul_comm]
        congr 2
        push_cast
        ring
      rw [hprod_step, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hstep hprod_nn).trans ih

/-- Higher-order power-weighted Birman--Hardy integral inequality on `(a, b)` in the subcritical
trigonometric regime for all `j ∈ {1, ..., m}`. -/
theorem birmanHardy_integral_ineq {𝕜 : Type*} [RCLike 𝕜] {α a b : ℝ} (ha : 0 < a) (hab : a < b)
    (m : ℕ)
    (hcond : ∀ j ∈ Finset.Icc 1 m,
      α ≠ 2 * (j : ℝ) - 1 ∧ (α - (2 * (j : ℝ) - 1)) * Real.log (b / a) < 2)
    {h : ℝ → 𝕜} (hh : IntegrableOn (fun x ↦ ‖h x‖ ^ 2) (Ioo a b) volume) :
    (∏ j ∈ Finset.Icc 1 m,
      ((2 * (j : ℝ) - 1 - α) ^ 2 / 4 +
        tanHardyRoot (α - 2 * ((j : ℝ) - 1)) a b ^ 2)) *
      ∫ x in Ioo a b, x ^ (α - 2 * (m : ℝ)) * (iteratedIntegralAbs a h m x) ^ 2 ≤
        ∫ x in Ioo a b, x ^ α * ‖h x‖ ^ 2 := by
  have hprod :
      ∏ j ∈ Finset.Icc 1 m,
        ((2 * (j : ℝ) - 1 - α) ^ 2 / 4 + tanHardyRoot (α - 2 * ((j : ℝ) - 1)) a b ^ 2) =
      ∏ j ∈ Finset.Icc 1 m, optimalIntegralHardyConst (α - 2 * ((j : ℝ) - 1)) a b := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    obtain ⟨hne, hlt⟩ := hcond j hj
    have hαj : α - 2 * ((j : ℝ) - 1) ≠ 1 := fun heq ↦ hne (by linarith)
    have hcondj : (α - 2 * ((j : ℝ) - 1) - 1) * Real.log (b / a) < 2 := by
      simpa [show α - 2 * ((j : ℝ) - 1) - 1 = α - (2 * (j : ℝ) - 1) by ring] using hlt
    rw [optimalIntegralHardyConst_eq_tan hαj hcondj,
      show 1 - (α - 2 * ((j : ℝ) - 1)) = 2 * (j : ℝ) - 1 - α by ring]
  rw [hprod]
  exact birmanHardy_integral_ineq_allAlpha ha hab m hh

/-! ### Reflected upper-limit integral Hardy and Birman--Hardy inequalities -/

/-- Iterated upper-limit Hardy integral: `u_0(x) = ‖h x‖` and
`u_{j+1}(x) = ∫ t in x..b, u_j(t)`. -/
noncomputable def iteratedIntegralUpperAbs {𝕜 : Type*} [RCLike 𝕜] (b : ℝ) (h : ℝ → 𝕜) :
    ℕ → ℝ → ℝ
  | 0, x => ‖h x‖
  | j + 1, x => ∫ t in x..b, iteratedIntegralUpperAbs b h j t

/-- Base case `j = 0` of `iteratedIntegralUpperAbs`. -/
@[simp]
theorem iteratedIntegralUpperAbs_zero {𝕜 : Type*} [RCLike 𝕜] (b : ℝ) (h : ℝ → 𝕜) (x : ℝ) :
    iteratedIntegralUpperAbs b h 0 x = ‖h x‖ := by
  rw [iteratedIntegralUpperAbs]

/-- Inductive step `j + 1` of `iteratedIntegralUpperAbs`. -/
@[simp]
theorem iteratedIntegralUpperAbs_succ {𝕜 : Type*} [RCLike 𝕜] (b : ℝ) (h : ℝ → 𝕜) (j : ℕ)
    (x : ℝ) :
    iteratedIntegralUpperAbs b h (j + 1) x = ∫ t in x..b, iteratedIntegralUpperAbs b h j t := by
  rw [iteratedIntegralUpperAbs]

/-- Reflection identity relating `iteratedIntegralAbs` of `t ↦ h (a + b - t)` to
`iteratedIntegralUpperAbs` of `h`. -/
theorem iteratedIntegralAbs_comp_sub_left {𝕜 : Type*} [RCLike 𝕜] (a b : ℝ) (h : ℝ → 𝕜) :
    ∀ (j : ℕ) (x : ℝ),
      iteratedIntegralAbs a (fun t ↦ h (a + b - t)) j x =
        iteratedIntegralUpperAbs b h j (a + b - x)
  | 0, _ => by simp only [iteratedIntegralAbs_zero, iteratedIntegralUpperAbs_zero]
  | j + 1, x => by
      simp only [iteratedIntegralAbs_succ, iteratedIntegralUpperAbs_succ]
      simp_rw [iteratedIntegralAbs_comp_sub_left a b h j]
      have hsub := intervalIntegral.integral_comp_sub_left
        (f := iteratedIntegralUpperAbs b h j) (d := a + b) (a := a) (b := x)
      simpa only [add_sub_cancel_left] using hsub

/-- Unified reflected power-weighted integral Hardy inequality on `(a, b)` for upper-limit
integrals `∫ t in x..b, ‖h t‖`, valid for all `α : ℝ`. -/
theorem integralHardy_upper_ineq_allAlpha {𝕜 : Type*} [RCLike 𝕜] {α a b : ℝ} (ha : 0 < a)
    (hab : a < b) {h : ℝ → 𝕜} (hh : IntegrableOn (fun x ↦ ‖h x‖ ^ 2) (Ioo a b) volume) :
    optimalIntegralHardyConst α a b *
      ∫ x in Ioo a b, (a + b - x) ^ (α - 2) * (∫ t in x..b, ‖h t‖) ^ 2 ≤
        ∫ x in Ioo a b, (a + b - x) ^ α * ‖h x‖ ^ 2 := by
  have htilde : IntegrableOn (fun x ↦ ‖h (a + b - x)‖ ^ 2) (Ioo a b) volume :=
    integrableOn_Ioo_comp_sub_left hab hh
  have hineq := integralHardy_ineq_allAlpha (α := α) ha hab htilde
  rw [integral_Ioo_eq_intervalIntegral hab.le, integral_Ioo_eq_intervalIntegral hab.le] at hineq ⊢
  have hlhs : ∫ x in a..b, x ^ (α - 2) * (∫ t in a..x, ‖h (a + b - t)‖) ^ 2 =
      ∫ x in a..b, (a + b - x) ^ (α - 2) * (∫ t in x..b, ‖h t‖) ^ 2 := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun y ↦ (a + b - y) ^ (α - 2) * (∫ t in y..b, ‖h t‖) ^ 2)
      (d := a + b) (a := a) (b := b)
    have h1 : a + b - b = a := by ring
    have h2 : a + b - a = b := by ring
    rw [h1, h2] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hinner := iteratedIntegralAbs_comp_sub_left a b h 1 x
    simp only [iteratedIntegralAbs_succ, iteratedIntegralAbs_zero,
      iteratedIntegralUpperAbs_succ, iteratedIntegralUpperAbs_zero] at hinner
    rw [hinner, sub_sub_cancel]
  have hrhs : ∫ x in a..b, x ^ α * ‖h (a + b - x)‖ ^ 2 =
      ∫ x in a..b, (a + b - x) ^ α * ‖h x‖ ^ 2 := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun y ↦ (a + b - y) ^ α * ‖h y‖ ^ 2) (d := a + b) (a := a) (b := b)
    have h1 : a + b - b = a := by ring
    have h2 : a + b - a = b := by ring
    rw [h1, h2] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [sub_sub_cancel]
  rwa [hlhs, hrhs] at hineq

/-- Reflected power-weighted integral Hardy inequality on `(a, b)` in the subcritical
trigonometric regime `α ≠ 1`, `IsTanHardyRoot α a b β`. -/
theorem integralHardy_upper_ineq {𝕜 : Type*} [RCLike 𝕜] {α a b β : ℝ} (ha : 0 < a) (hab : a < b)
    (hα : α ≠ 1) (hβ : IsTanHardyRoot α a b β) {h : ℝ → 𝕜}
    (hh : IntegrableOn (fun x ↦ ‖h x‖ ^ 2) (Ioo a b) volume) :
    ((1 - α) ^ 2 / 4 + β ^ 2) *
      ∫ x in Ioo a b, (a + b - x) ^ (α - 2) * (∫ t in x..b, ‖h t‖) ^ 2 ≤
        ∫ x in Ioo a b, (a + b - x) ^ α * ‖h x‖ ^ 2 := by
  have hcond : (α - 1) * Real.log (b / a) < 2 :=
    (exists_isTanHardyRoot_iff ha hab hα).mp ⟨β, hβ⟩
  have hroot : tanHardyRoot α a b = β := tanHardyRoot_eq_of_isTanHardyRoot ha hab hα hβ
  rw [← hroot, ← optimalIntegralHardyConst_eq_tan hα hcond]
  exact integralHardy_upper_ineq_allAlpha ha hab hh

/-- Unified reflected higher-order power-weighted Birman--Hardy integral inequality on `(a, b)`
for upper-limit iterated integrals, valid for all `α : ℝ`. -/
theorem birmanHardy_integral_upper_ineq_allAlpha {𝕜 : Type*} [RCLike 𝕜] {α a b : ℝ} (ha : 0 < a)
    (hab : a < b) (m : ℕ) {h : ℝ → 𝕜}
    (hh : IntegrableOn (fun x ↦ ‖h x‖ ^ 2) (Ioo a b) volume) :
    (∏ j ∈ Finset.Icc 1 m, optimalIntegralHardyConst (α - 2 * ((j : ℝ) - 1)) a b) *
      ∫ x in Ioo a b, (a + b - x) ^ (α - 2 * (m : ℝ)) * (iteratedIntegralUpperAbs b h m x) ^ 2 ≤
        ∫ x in Ioo a b, (a + b - x) ^ α * ‖h x‖ ^ 2 := by
  have htilde : IntegrableOn (fun x ↦ ‖h (a + b - x)‖ ^ 2) (Ioo a b) volume :=
    integrableOn_Ioo_comp_sub_left hab hh
  have hineq := birmanHardy_integral_ineq_allAlpha (α := α) ha hab m htilde
  rw [integral_Ioo_eq_intervalIntegral hab.le, integral_Ioo_eq_intervalIntegral hab.le] at hineq ⊢
  have hlhs : ∫ x in a..b, x ^ (α - 2 * (m : ℝ)) *
        (iteratedIntegralAbs a (fun t ↦ h (a + b - t)) m x) ^ 2 =
      ∫ x in a..b, (a + b - x) ^ (α - 2 * (m : ℝ)) * (iteratedIntegralUpperAbs b h m x) ^ 2 := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun y ↦ (a + b - y) ^ (α - 2 * (m : ℝ)) * (iteratedIntegralUpperAbs b h m y) ^ 2)
      (d := a + b) (a := a) (b := b)
    have h1 : a + b - b = a := by ring
    have h2 : a + b - a = b := by ring
    rw [h1, h2] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [iteratedIntegralAbs_comp_sub_left, sub_sub_cancel]
  have hrhs : ∫ x in a..b, x ^ α * ‖h (a + b - x)‖ ^ 2 =
      ∫ x in a..b, (a + b - x) ^ α * ‖h x‖ ^ 2 := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun y ↦ (a + b - y) ^ α * ‖h y‖ ^ 2) (d := a + b) (a := a) (b := b)
    have h1 : a + b - b = a := by ring
    have h2 : a + b - a = b := by ring
    rw [h1, h2] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [sub_sub_cancel]
  rwa [hlhs, hrhs] at hineq

/-- Reflected higher-order power-weighted Birman--Hardy integral inequality on `(a, b)` in the
subcritical trigonometric regime for all `j ∈ {1, ..., m}`. -/
theorem birmanHardy_integral_upper_ineq {𝕜 : Type*} [RCLike 𝕜] {α a b : ℝ} (ha : 0 < a)
    (hab : a < b) (m : ℕ)
    (hcond : ∀ j ∈ Finset.Icc 1 m,
      α ≠ 2 * (j : ℝ) - 1 ∧ (α - (2 * (j : ℝ) - 1)) * Real.log (b / a) < 2)
    {h : ℝ → 𝕜} (hh : IntegrableOn (fun x ↦ ‖h x‖ ^ 2) (Ioo a b) volume) :
    (∏ j ∈ Finset.Icc 1 m,
      ((2 * (j : ℝ) - 1 - α) ^ 2 / 4 +
        tanHardyRoot (α - 2 * ((j : ℝ) - 1)) a b ^ 2)) *
      ∫ x in Ioo a b, (a + b - x) ^ (α - 2 * (m : ℝ)) * (iteratedIntegralUpperAbs b h m x) ^ 2 ≤
        ∫ x in Ioo a b, (a + b - x) ^ α * ‖h x‖ ^ 2 := by
  have hprod :
      ∏ j ∈ Finset.Icc 1 m,
        ((2 * (j : ℝ) - 1 - α) ^ 2 / 4 + tanHardyRoot (α - 2 * ((j : ℝ) - 1)) a b ^ 2) =
      ∏ j ∈ Finset.Icc 1 m, optimalIntegralHardyConst (α - 2 * ((j : ℝ) - 1)) a b := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    obtain ⟨hne, hlt⟩ := hcond j hj
    have hαj : α - 2 * ((j : ℝ) - 1) ≠ 1 := fun heq ↦ hne (by linarith)
    have hcondj : (α - 2 * ((j : ℝ) - 1) - 1) * Real.log (b / a) < 2 := by
      simpa [show α - 2 * ((j : ℝ) - 1) - 1 = α - (2 * (j : ℝ) - 1) by ring] using hlt
    rw [optimalIntegralHardyConst_eq_tan hαj hcondj,
      show 1 - (α - 2 * ((j : ℝ) - 1)) = 2 * (j : ℝ) - 1 - α by ring]
  rw [hprod]
  exact birmanHardy_integral_upper_ineq_allAlpha ha hab m hh

end Papers.arxiv_2408_01884
